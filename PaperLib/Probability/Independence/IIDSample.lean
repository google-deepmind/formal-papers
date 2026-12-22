module

public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Independence.DisjointBlocks

import TauCeti.Probability.Independence.InfinitePi

/-!
# Independent Identically Distributed Families, Disjoint Windows, and Block Recurrence

This module develops index-polymorphic independent and identically distributed (i.i.d.) random
variable families (`ProbabilityTheory.IsIIDSample`) together with finite-tuple and contiguous-block
extractions (`ProbabilityTheory.indexedTuple`, `ProbabilityTheory.indexedTupleSample`,
`ProbabilityTheory.contiguousBlock`, `ProbabilityTheory.blockSample`) on top of Mathlib's product
measures (`MeasureTheory.Measure.pi`, `MeasureTheory.Measure.infinitePi`) and TauCeti's disjoint
block σ-algebras (`TauCeti.Probability.blockSigma`) and unit Rademacher distribution
(`TauCeti.Probability.rademacherMeasure`).

First, we establish probability normalization of both the sample-space measure and (when the index
type is nonempty) the common marginal law, bridges to `ProbabilityTheory.HasLaw` and
`ProbabilityTheory.IdentDistrib`, invariance under injective index precomposition and measurable
postcomposition, finite-intersection preimage factorization, prefix hit and miss formulas in
`ℝ≥0∞` and `ℝ`, canonical realization on `Measure.infinitePi`, and nontrivial positive and negative
Rademacher witnesses.

Second, we prove single-region polynomial and exponential sample-miss bounds
`μ.real (⋂ k < r, X k ⁻¹' Uᶜ) ≤ (1 - p) ^ r ≤ Real.exp (-(r : ℝ) * p)`, finite-family union miss
and simultaneous random-cover hitting estimates, deterministic simultaneous hit existence whenever
`(I.card : ℝ) * Real.exp (-(r : ℝ) * p) < 1`, almost-sure eventual hitting of positive-measure
targets, and comonotonic Rademacher sharpness counterexamples showing that independence is
essential.

Third, we connect `indexedTupleSample` and `blockSample` to `TauCeti.Probability.blockSigma`, prove
invariance of `IsIIDSample` under pairwise-disjoint injective finite tuple extractions and
non-overlapping window schedules, and deduce Feller's infinite tuple and contiguous-word recurrence
theorems across scheduled and unscheduled windows and countable positive-mass alphabets.

## Main declarations

* `ProbabilityTheory.IsIIDSample`, `ProbabilityTheory.isIIDSample_def`,
  `ProbabilityTheory.isIIDSample_iff`: index-polymorphic independent and identically distributed
  families of random variables.
* `ProbabilityTheory.indexedTuple`, `ProbabilityTheory.indexedTupleSample`,
  `ProbabilityTheory.contiguousBlock`, `ProbabilityTheory.blockSample`: trajectory-level and
  sample-level finite tuple and contiguous word extractions.
* `ProbabilityTheory.IsIIDSample.isProbabilityMeasure_left`,
  `ProbabilityTheory.IsIIDSample.isProbabilityMeasure_right`,
  `ProbabilityTheory.IsIIDSample.comp_injective`,
  `ProbabilityTheory.IsIIDSample.comp_measurable`,
  `ProbabilityTheory.IsIIDSample.measure_biInter_preimage_eq_prod`,
  `ProbabilityTheory.isIIDSample_eval_infinitePi`: normalization, functoriality, finite
  intersection factorization, and infinite-product realization.
* `ProbabilityTheory.IsIIDSample.measureReal_iInter_preimage_compl_le_pow`,
  `ProbabilityTheory.IsIIDSample.measureReal_iInter_preimage_compl_le_exp_of_le`,
  `ProbabilityTheory.IsIIDSample.measureReal_biUnion_iInter_preimage_compl_le_exp`,
  `ProbabilityTheory.IsIIDSample.one_sub_card_mul_exp_le_measureReal_hit`,
  `ProbabilityTheory.IsIIDSample.exists_sample_hit_of_card_mul_exp_lt_one`,
  `ProbabilityTheory.IsIIDSample.ae_exists_mem_of_measure_ne_zero`: exponential sample-miss bounds,
  finite-cover hitting, and almost-sure eventual hitting.
* `ProbabilityTheory.measurable_blockSigma_indexedTupleSample`,
  `ProbabilityTheory.IsIIDSample.indexedTupleSample`,
  `ProbabilityTheory.IsIIDSample.blockSample_of_nonoverlapping`,
  `ProbabilityTheory.IsIIDSample.blockSample_of_step_le`,
  `ProbabilityTheory.IsIIDSample.ae_frequently_indexedTupleSample_mem`,
  `ProbabilityTheory.IsIIDSample.ae_frequently_blockSample_eq`,
  `ProbabilityTheory.IsIIDSample.ae_frequently_blockSample_eq_atTop`,
  `ProbabilityTheory.IsIIDSample.ae_forall_length_frequently_blockSample_eq`: disjoint-window
  i.i.d. invariance and Feller's infinite tuple and word recurrence.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ProbabilityTheory

section Definitions

/-- An indexed family of maps `X : ι → Ω → E` is an **independent and identically distributed
family** on `(Ω, μ)` with common marginal law `ν` on `E` if `X` is mutually independent under `μ`
(`ProbabilityTheory.iIndepFun`), every coordinate `X i` is measurable, and every pushforward
measure `Measure.map (X i) μ` equals `ν`. -/
def IsIIDSample {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ι → Ω → E) (ν : Measure E) (μ : Measure Ω := by volume_tac) : Prop :=
  iIndepFun X μ ∧ (∀ i : ι, Measurable (X i)) ∧ ∀ i : ι, Measure.map (X i) μ = ν

/-- Definitional unfolding of `ProbabilityTheory.IsIIDSample`. -/
lemma isIIDSample_def {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ι → Ω → E) (ν : Measure E) (μ : Measure Ω) :
    IsIIDSample X ν μ =
      (iIndepFun X μ ∧ (∀ i : ι, Measurable (X i)) ∧ ∀ i : ι, Measure.map (X i) μ = ν) := by
  rfl

/-- Logical equivalence characterizing `ProbabilityTheory.IsIIDSample`. -/
@[simp, grind =]
lemma isIIDSample_iff {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ι → Ω → E} {ν : Measure E} {μ : Measure Ω} :
    IsIIDSample X ν μ ↔
      iIndepFun X μ ∧ (∀ i : ι, Measurable (X i)) ∧ ∀ i : ι, Measure.map (X i) μ = ν := by
  rfl

/-- Mutual-independence projection from `ProbabilityTheory.IsIIDSample`. -/
lemma IsIIDSample.iIndepFun {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ι → Ω → E} {ν : Measure E} {μ : Measure Ω} (h : IsIIDSample X ν μ) :
    ProbabilityTheory.iIndepFun X μ :=
  h.1

/-- Coordinatewise measurability projection from `ProbabilityTheory.IsIIDSample`. -/
lemma IsIIDSample.measurable {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ι → Ω → E} {ν : Measure E} {μ : Measure Ω} (h : IsIIDSample X ν μ) (i : ι) :
    Measurable (X i) :=
  h.2.1 i

/-- Marginal pushforward law `Measure.map (X i) μ = ν` from `ProbabilityTheory.IsIIDSample`. -/
lemma IsIIDSample.map_eq {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ι → Ω → E} {ν : Measure E} {μ : Measure Ω} (h : IsIIDSample X ν μ) (i : ι) :
    Measure.map (X i) μ = ν :=
  h.2.2 i

/-- Any two coordinates of an `IsIIDSample` family have identical pushforward laws under `μ`. -/
lemma IsIIDSample.map_eq_map {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ι → Ω → E} {ν : Measure E} {μ : Measure Ω} (h : IsIIDSample X ν μ) (i j : ι) :
    Measure.map (X i) μ = Measure.map (X j) μ :=
  (h.map_eq i).trans (h.map_eq j).symm

/-- Extracted tuple along an index map `g : γ → ℕ` from a trajectory `ω : ℕ → E`, sending `c : γ`
to `ω (g c)`. -/
def indexedTuple {E γ : Type*} (g : γ → ℕ) (ω : ℕ → E) : γ → E :=
  fun c ↦ ω (g c)

/-- Definitional unfolding of `ProbabilityTheory.indexedTuple`. -/
lemma indexedTuple_def {E γ : Type*} (g : γ → ℕ) (ω : ℕ → E) :
    indexedTuple g ω = fun c ↦ ω (g c) := by
  rfl

/-- Coordinate evaluation of `ProbabilityTheory.indexedTuple`. -/
@[simp, grind =]
lemma indexedTuple_apply {E γ : Type*} (g : γ → ℕ) (ω : ℕ → E) (c : γ) :
    indexedTuple g ω c = ω (g c) := by
  rfl

/-- Extracted tuple sample along an index map `g : γ → ℕ` from a sequence `X : ℕ → Ω → E`, sending
`ω : Ω` and `c : γ` to `X (g c) ω`. -/
def indexedTupleSample {Ω E γ : Type*} (X : ℕ → Ω → E) (g : γ → ℕ) (ω : Ω) : γ → E :=
  fun c ↦ X (g c) ω

/-- Definitional unfolding of `ProbabilityTheory.indexedTupleSample`. -/
lemma indexedTupleSample_def {Ω E γ : Type*} (X : ℕ → Ω → E) (g : γ → ℕ) (ω : Ω) :
    indexedTupleSample X g ω = fun c ↦ X (g c) ω := by
  rfl

/-- Coordinate evaluation of `ProbabilityTheory.indexedTupleSample`. -/
@[simp, grind =]
lemma indexedTupleSample_apply {Ω E γ : Type*} (X : ℕ → Ω → E) (g : γ → ℕ) (ω : Ω) (c : γ) :
    indexedTupleSample X g ω c = X (g c) ω := by
  rfl

/-- Contiguous block (finite word) of length `L` starting at offset `s` extracted from a trajectory
`ω : ℕ → E`, sending `j : Fin L` to `ω (s + j)`. -/
def contiguousBlock {E : Type*} (L s : ℕ) (ω : ℕ → E) : Fin L → E :=
  fun j ↦ ω (s + j)

/-- Definitional unfolding of `ProbabilityTheory.contiguousBlock`. -/
lemma contiguousBlock_def {E : Type*} (L s : ℕ) (ω : ℕ → E) :
    contiguousBlock L s ω = fun j : Fin L ↦ ω (s + j) := by
  rfl

/-- Coordinate evaluation of `ProbabilityTheory.contiguousBlock`. -/
@[simp, grind =]
lemma contiguousBlock_apply {E : Type*} (L s : ℕ) (ω : ℕ → E) (j : Fin L) :
    contiguousBlock L s ω j = ω (s + j) := by
  rfl

/-- Contiguous block sample of length `L` starting at offset `s` extracted from a sequence
`X : ℕ → Ω → E`, sending `ω : Ω` and `j : Fin L` to `X (s + j) ω`. -/
def blockSample {Ω E : Type*} (X : ℕ → Ω → E) (L s : ℕ) (ω : Ω) : Fin L → E :=
  fun j ↦ X (s + j) ω

/-- Definitional unfolding of `ProbabilityTheory.blockSample`. -/
lemma blockSample_def {Ω E : Type*} (X : ℕ → Ω → E) (L s : ℕ) (ω : Ω) :
    blockSample X L s ω = fun j : Fin L ↦ X (s + j) ω := by
  rfl

/-- Coordinate evaluation of `ProbabilityTheory.blockSample`. -/
@[simp, grind =]
lemma blockSample_apply {Ω E : Type*} (X : ℕ → Ω → E) (L s : ℕ) (ω : Ω) (j : Fin L) :
    blockSample X L s ω j = X (s + j) ω := by
  rfl

/-- `indexedTupleSample` agrees with `indexedTuple` applied to the sample path `n ↦ X n ω`. -/
lemma indexedTupleSample_eq_indexedTuple {Ω E γ : Type*} (X : ℕ → Ω → E) (g : γ → ℕ) (ω : Ω) :
    indexedTupleSample X g ω = indexedTuple g (fun n ↦ X n ω) := by
  rfl

/-- `contiguousBlock` is `indexedTuple` along the affine embedding `j ↦ s + j`. -/
lemma contiguousBlock_eq_indexedTuple {E : Type*} (L s : ℕ) (ω : ℕ → E) :
    contiguousBlock L s ω = indexedTuple (fun j : Fin L ↦ s + j) ω := by
  rfl

/-- `blockSample` agrees with `contiguousBlock` applied to the sample path `n ↦ X n ω`. -/
lemma blockSample_eq_contiguousBlock {Ω E : Type*} (X : ℕ → Ω → E) (L s : ℕ) (ω : Ω) :
    blockSample X L s ω = contiguousBlock L s (fun n ↦ X n ω) := by
  rfl

/-- `blockSample` is `indexedTupleSample` along the affine embedding `j ↦ s + j`. -/
lemma blockSample_eq_indexedTupleSample {Ω E : Type*} (X : ℕ → Ω → E) (L s : ℕ) :
    blockSample X L s = indexedTupleSample X (fun j : Fin L ↦ s + j) := by
  rfl

/-- Extracting a tuple along the identity map `id : ℕ → ℕ` returns the trajectory unchanged. -/
@[simp, grind =]
lemma indexedTuple_id {E : Type*} (ω : ℕ → E) :
    indexedTuple id ω = ω := by
  rfl

/-- Extracting a tuple along a constant index map `Function.const γ n` yields a constant tuple. -/
lemma indexedTuple_const {E γ : Type*} (n : ℕ) (ω : ℕ → E) :
    indexedTuple (Function.const γ n) ω = Function.const γ (ω n) := by
  rfl

/-- Contravariant functoriality of `ProbabilityTheory.indexedTuple` under index composition. -/
lemma indexedTuple_comp {E γ δ : Type*} (f : δ → γ) (g : γ → ℕ) (ω : ℕ → E) :
    indexedTuple (g ∘ f) ω = indexedTuple g ω ∘ f := by
  rfl

/-- Extracting a contiguous block at offset `s₁ + s₂` agrees with extracting at offset `s₂` from
the shifted trajectory `n ↦ ω (s₁ + n)`. -/
lemma contiguousBlock_add {E : Type*} (L s₁ s₂ : ℕ) (ω : ℕ → E) :
    contiguousBlock L (s₁ + s₂) ω = contiguousBlock L s₂ (fun n ↦ ω (s₁ + n)) := by
  ext j
  simp [Nat.add_assoc]

/-- If a window schedule `s : ℕ → ℕ` satisfies `s r + L ≤ s (r + 1)` for all `r : ℕ`, then
`s r₁ + L ≤ s r₂` whenever `r₁ < r₂`. -/
theorem add_le_of_step_le {L : ℕ} {s : ℕ → ℕ} (hstep : ∀ r : ℕ, s r + L ≤ s (r + 1))
    {r₁ r₂ : ℕ} (hlt : r₁ < r₂) :
    s r₁ + L ≤ s r₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  induction d with
  | zero => simpa only [Nat.add_zero] using hstep r₁
  | succ d ih =>
    have hnext := hstep (r₁ + d + 1)
    have heq : r₁ + (d + 1) + 1 = r₁ + d + 1 + 1 := by omega
    rw [heq]
    omega

end Definitions

section NormalizationAndFactorization

/-- Any `IsIIDSample` family forces the underlying sample-space measure `μ` to be a probability
measure, via mutual independence evaluated on the empty index subset. -/
theorem IsIIDSample.isProbabilityMeasure_left {Ω ι E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ι → Ω → E} {ν : Measure E} {μ : Measure Ω}
    (h : IsIIDSample X ν μ) : IsProbabilityMeasure μ :=
  h.iIndepFun.isProbabilityMeasure

/-- When the index type `ι` is nonempty, any `IsIIDSample` family forces the common marginal law
`ν` to be a probability measure. -/
theorem IsIIDSample.isProbabilityMeasure_right {Ω ι E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [Nonempty ι] {X : ι → Ω → E} {ν : Measure E} {μ : Measure Ω}
    (h : IsIIDSample X ν μ) : IsProbabilityMeasure ν := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure_left
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨?_⟩
  rw [← h.map_eq i₀, Measure.map_apply (h.measurable i₀) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Every coordinate `X i` of an `IsIIDSample` family has law `ν` under `μ` via
`ProbabilityTheory.HasLaw`. -/
theorem IsIIDSample.hasLaw {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ι → Ω → E} {ν : Measure E} {μ : Measure Ω} (h : IsIIDSample X ν μ) (i : ι) :
    HasLaw (X i) ν μ where
  aemeasurable := (h.measurable i).aemeasurable
  map_eq := h.map_eq i

/-- Any two coordinates `X i` and `X j` of an `IsIIDSample` family are identically distributed
under `μ` via `ProbabilityTheory.IdentDistrib`. -/
theorem IsIIDSample.identDistrib {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ι → Ω → E} {ν : Measure E} {μ : Measure Ω} (h : IsIIDSample X ν μ) (i j : ι) :
    IdentDistrib (X i) (X j) μ μ where
  aemeasurable_fst := (h.measurable i).aemeasurable
  aemeasurable_snd := (h.measurable j).aemeasurable
  map_eq := h.map_eq_map i j

/-- Reindexing an `IsIIDSample` family along an injective map `e : κ → ι` preserves `IsIIDSample`
with the same common marginal law `ν`. -/
theorem IsIIDSample.comp_injective {Ω ι κ E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ι → Ω → E} {ν : Measure E} {μ : Measure Ω} (h : IsIIDSample X ν μ)
    {e : κ → ι} (he : Function.Injective e) :
    IsIIDSample (fun k ↦ X (e k)) ν μ :=
  ⟨h.iIndepFun.precomp he, fun k ↦ h.measurable (e k), fun k ↦ h.map_eq (e k)⟩

/-- Postcomposing every coordinate of an `IsIIDSample` family with a measurable map `φ : E → F`
yields an `IsIIDSample` family with common marginal law `Measure.map φ ν`. -/
theorem IsIIDSample.comp_measurable {Ω ι E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace F] {X : ι → Ω → E} {ν : Measure E} {μ : Measure Ω}
    (h : IsIIDSample X ν μ) {φ : E → F} (hφ : Measurable φ) :
    IsIIDSample (fun i ↦ φ ∘ X i) (Measure.map φ ν) μ :=
  ⟨h.iIndepFun.comp (fun _ ↦ φ) (fun _ ↦ hφ), fun i ↦ hφ.comp (h.measurable i),
    fun i ↦ by rw [← Measure.map_map hφ (h.measurable i), h.map_eq i]⟩

/-- Finite-intersection preimage factorization for an `IsIIDSample` family: for every finite index
set `s : Finset ι` and measurable sets `A i ⊆ E` (`i ∈ s`),
`μ (⋂ i ∈ s, X i ⁻¹' A i) = ∏ i ∈ s, ν (A i)`. -/
theorem IsIIDSample.measure_biInter_preimage_eq_prod {Ω ι E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ι → Ω → E} {ν : Measure E} {μ : Measure Ω}
    (h : IsIIDSample X ν μ) (s : Finset ι) {A : ι → Set E}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    μ (⋂ i ∈ s, X i ⁻¹' A i) = ∏ i ∈ s, ν (A i) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul.mp h.iIndepFun s hA]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← Measure.map_apply (h.measurable i) (hA i hi), h.map_eq i]

/-- Prefix joint-hit probability formula for an `ℕ`-indexed `IsIIDSample` sequence: for any
measurable set `U ⊆ E` and `r : ℕ`, `μ (⋂ k < r, X k ⁻¹' U) = ν U ^ r`. -/
theorem IsIIDSample.measure_iInter_preimage_eq {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℕ → Ω → E} {ν : Measure E} {μ : Measure Ω}
    (h : IsIIDSample X ν μ) {U : Set E} (hU : MeasurableSet U) (r : ℕ) :
    μ (⋂ k < r, X k ⁻¹' U) = ν U ^ r := by
  have hrange : (⋂ k < r, X k ⁻¹' U) = ⋂ k ∈ Finset.range r, X k ⁻¹' U := by
    ext ω
    simp [Finset.mem_range]
  rw [hrange, h.measure_biInter_preimage_eq_prod (Finset.range r) (fun _ _ ↦ hU),
    Finset.prod_const, Finset.card_range]

/-- Prefix joint-miss probability formula in `ℝ≥0∞` for an `ℕ`-indexed `IsIIDSample` sequence: for
any measurable set `U ⊆ E` and `r : ℕ`, `μ (⋂ k < r, X k ⁻¹' Uᶜ) = (1 - ν U) ^ r`. -/
theorem IsIIDSample.measure_iInter_preimage_compl_eq {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℕ → Ω → E} {ν : Measure E} {μ : Measure Ω}
    (h : IsIIDSample X ν μ) {U : Set E} (hU : MeasurableSet U) (r : ℕ) :
    μ (⋂ k < r, X k ⁻¹' Uᶜ) = (1 - ν U) ^ r := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
  rw [h.measure_iInter_preimage_eq hU.compl r, prob_compl_eq_one_sub hU]

/-- Prefix joint-miss probability formula in `ℝ` (`Measure.real`) for an `ℕ`-indexed `IsIIDSample`
sequence: for any measurable set `U ⊆ E` and `r : ℕ`,
`μ.real (⋂ k < r, X k ⁻¹' Uᶜ) = (1 - ν.real U) ^ r`. -/
theorem IsIIDSample.measureReal_iInter_preimage_compl_eq {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℕ → Ω → E} {ν : Measure E} {μ : Measure Ω}
    (h : IsIIDSample X ν μ) {U : Set E} (hU : MeasurableSet U) (r : ℕ) :
    μ.real (⋂ k < r, X k ⁻¹' Uᶜ) = (1 - ν.real U) ^ r := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
  rw [measureReal_def, h.measure_iInter_preimage_compl_eq hU r, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le (prob_le_one (μ := ν)) ENNReal.one_ne_top, ENNReal.toReal_one,
    measureReal_def]

/-- Prefix union-hit probability formula in `ℝ` (`Measure.real`) for an `ℕ`-indexed `IsIIDSample`
sequence: for any measurable set `U ⊆ E` and `r : ℕ`,
`μ.real (⋃ k < r, X k ⁻¹' U) = 1 - (1 - ν.real U) ^ r`. -/
theorem IsIIDSample.measureReal_biUnion_preimage_eq {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℕ → Ω → E} {ν : Measure E} {μ : Measure Ω}
    (h : IsIIDSample X ν μ) {U : Set E} (hU : MeasurableSet U) (r : ℕ) :
    μ.real (⋃ k < r, X k ⁻¹' U) = 1 - (1 - ν.real U) ^ r := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure_left
  have hcompl : (⋃ k < r, X k ⁻¹' U) = (⋂ k < r, X k ⁻¹' Uᶜ)ᶜ := by
    ext ω
    simp
  have hmeas : MeasurableSet (⋂ k < r, X k ⁻¹' Uᶜ) :=
    MeasurableSet.biInter (Set.to_countable _) fun k _ ↦ (h.measurable k) hU.compl
  rw [hcompl, measureReal_compl hmeas, probReal_univ,
    h.measureReal_iInter_preimage_compl_eq hU r]

end NormalizationAndFactorization

section InfiniteProductAndRademacher

/-- Canonical infinite-product realization of `IsIIDSample`: for any index type `ι` and probability
measure `ν` on `E`, the coordinate projections `i ↦ (ω ↦ ω i)` on `(ι → E)` form an `IsIIDSample`
family under `Measure.infinitePi (Function.const ι ν)` with common marginal law `ν`. -/
theorem isIIDSample_eval_infinitePi {ι E : Type*} [MeasurableSpace E] (ν : Measure E)
    [hν : IsProbabilityMeasure ν] :
    IsIIDSample (fun (i : ι) (ω : ι → E) ↦ ω i) ν (Measure.infinitePi (Function.const ι ν)) := by
  have : ∀ i : ι, IsProbabilityMeasure (Function.const ι ν i) := fun _ ↦ hν
  exact ⟨TauCeti.Probability.iIndepFun_eval_infinitePi (Function.const ι ν),
    fun i ↦ measurable_pi_apply i,
    fun i ↦ Measure.infinitePi_map_eval (Function.const ι ν) i⟩

/-- On a nontrivial carrier `E`, distinct indices `i₀ ≠ i₁` yield distinct coordinate projections
on `ι → E`. -/
theorem eval_ne_eval_of_ne {ι E : Type*} [Nontrivial E] {i₀ i₁ : ι} (hne : i₀ ≠ i₁) :
    (fun ω : ι → E ↦ ω i₀) ≠ (fun ω : ι → E ↦ ω i₁) := by
  classical
  obtain ⟨e₀, e₁, he⟩ := exists_pair_ne E
  intro h
  have hval : (if i₀ = i₀ then e₀ else e₁) = (if i₁ = i₀ then e₀ else e₁) :=
    congrFun h (fun i ↦ if i = i₀ then e₀ else e₁)
  simp only [↓reduceIte, hne.symm] at hval
  exact he hval

/-- Any constant family `Function.const ι (Function.const Ω e₀)` is an `IsIIDSample` family with
respect to Dirac measures `Measure.dirac e₀` and `Measure.dirac ω₀`. -/
theorem isIIDSample_dirac_const {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (ω₀ : Ω) (e₀ : E) :
    IsIIDSample (Function.const ι (Function.const Ω e₀)) (Measure.dirac e₀) (Measure.dirac ω₀) := by
  refine ⟨iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun s sets _ ↦ ?_,
    fun _ ↦ measurable_const,
    fun _ ↦ (Measure.map_const (Measure.dirac ω₀) e₀).trans (by simp)⟩
  by_cases hmem : ∀ i ∈ s, e₀ ∈ sets i
  · have hleft : (⋂ i ∈ s, Function.const ι (Function.const Ω e₀) i ⁻¹' sets i) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun _ ↦ Set.mem_iInter₂.mpr fun i hi ↦ hmem i hi
    have hright :
        ∀ i ∈ s, Measure.dirac ω₀ (Function.const ι (Function.const Ω e₀) i ⁻¹' sets i) = 1 := by
      intro i hi
      have hset : Function.const ι (Function.const Ω e₀) i ⁻¹' sets i = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun _ ↦ hmem i hi
      rw [hset, Measure.dirac_apply_of_mem (Set.mem_univ ω₀)]
    rw [hleft, Measure.dirac_apply_of_mem (Set.mem_univ ω₀), Finset.prod_congr rfl hright,
      Finset.prod_const_one]
  · push Not at hmem
    obtain ⟨i₀, hi₀, hni₀⟩ := hmem
    have hleft : (⋂ i ∈ s, Function.const ι (Function.const Ω e₀) i ⁻¹' sets i) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Function.const_apply, Set.mem_empty_iff_false,
        iff_false, not_forall]
      exact ⟨i₀, hi₀, hni₀⟩
    have hzero : Measure.dirac ω₀ (Function.const ι (Function.const Ω e₀) i₀ ⁻¹' sets i₀) = 0 := by
      have hset : Function.const ι (Function.const Ω e₀) i₀ ⁻¹' sets i₀ = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ↦ hni₀
      rw [hset, measure_empty]
    rw [hleft, measure_empty, Finset.prod_eq_zero hi₀ hzero]

/-- The unit Rademacher law `TauCeti.Probability.rademacherMeasure` assigns extended measure
`1 / 2` to `{1}`. -/
theorem rademacherMeasure_singleton_one :
    TauCeti.Probability.rademacherMeasure {(1 : ℝ)} = 1 / 2 := by
  simp [TauCeti.Probability.rademacherMeasure_singleton]

/-- The unit Rademacher law `TauCeti.Probability.rademacherMeasure` assigns extended measure
`1 / 2` to `{-1}`. -/
theorem rademacherMeasure_singleton_neg_one :
    TauCeti.Probability.rademacherMeasure {(-1 : ℝ)} = 1 / 2 := by
  simp [TauCeti.Probability.rademacherMeasure_singleton]

/-- The complement `ℝ \ {1}` has extended measure `1 / 2` under
`TauCeti.Probability.rademacherMeasure`. -/
theorem rademacherMeasure_compl_singleton_one :
    TauCeti.Probability.rademacherMeasure {(1 : ℝ)}ᶜ = 1 / 2 := by
  rw [prob_compl_eq_one_sub (measurableSet_singleton (1 : ℝ)), rademacherMeasure_singleton_one,
    one_div, ENNReal.one_sub_inv_two]

/-- The unit Rademacher law `TauCeti.Probability.rademacherMeasure` assigns real probability
`1 / 2` to `{1}`. -/
theorem rademacherMeasure_real_singleton_one :
    TauCeti.Probability.rademacherMeasure.real {(1 : ℝ)} = 1 / 2 := by
  rw [measureReal_def, rademacherMeasure_singleton_one, one_div, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  norm_num

/-- The complement `ℝ \ {1}` has real probability `1 / 2` under
`TauCeti.Probability.rademacherMeasure`. -/
theorem rademacherMeasure_real_compl_singleton_one :
    TauCeti.Probability.rademacherMeasure.real {(1 : ℝ)}ᶜ = 1 / 2 := by
  rw [measureReal_def, rademacherMeasure_compl_singleton_one, one_div, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  norm_num

private lemma not_ae_eq_zero_of_map_singleton_one_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : Measurable f)
    (h1 : (Measure.map f μ) {(1 : ℝ)} ≠ 0) :
    ¬ (f =ᵐ[μ] (0 : Ω → ℝ)) := by
  intro hae
  have hsub : f ⁻¹' {(1 : ℝ)} ⊆ {ω : Ω | f ω ≠ 0} := fun ω hω h0 ↦ by
    have h10 : (1 : ℝ) = 0 := hω.symm.trans h0
    norm_num at h10
  have hzero : μ (f ⁻¹' {(1 : ℝ)}) = 0 := measure_mono_null hsub (ae_iff.mp hae)
  rw [Measure.map_apply hf (measurableSet_singleton (1 : ℝ)), hzero] at h1
  exact h1 rfl

/-- Coordinate projections on `(ℕ → ℝ)` under the infinite-product Rademacher probability measure
form an `IsIIDSample` sequence with common marginal law `TauCeti.Probability.rademacherMeasure`. -/
theorem isIIDSample_eval_rademacherMeasure :
    IsIIDSample (fun (k : ℕ) (ω : ℕ → ℝ) ↦ ω k) TauCeti.Probability.rademacherMeasure
      (Measure.infinitePi (Function.const ℕ TauCeti.Probability.rademacherMeasure)) :=
  isIIDSample_eval_infinitePi TauCeti.Probability.rademacherMeasure

/-- The comonotonic sequence `Y k x = x` on `(ℝ, rademacherMeasure)` has common marginal law
`rademacherMeasure` at every coordinate yet fails `IsIIDSample`. -/
theorem not_isIIDSample_comonotonic_rademacherMeasure :
    (∀ k : ℕ, Measure.map (Function.const ℕ (id : ℝ → ℝ) k) TauCeti.Probability.rademacherMeasure =
        TauCeti.Probability.rademacherMeasure) ∧
      ¬ IsIIDSample (Function.const ℕ (id : ℝ → ℝ)) TauCeti.Probability.rademacherMeasure
          TauCeti.Probability.rademacherMeasure := by
  refine ⟨fun _ ↦ Measure.map_id, fun hiid ↦ ?_⟩
  have hhit := hiid.measure_iInter_preimage_eq (measurableSet_singleton (1 : ℝ)) 2
  have hinter :
      (⋂ k < 2, Function.const ℕ (id : ℝ → ℝ) k ⁻¹' ({(1 : ℝ)} : Set ℝ)) = {(1 : ℝ)} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage, Function.const_apply, id_eq,
      Set.mem_singleton_iff]
    exact ⟨fun hx ↦ hx 0 (by omega), fun hx _ _ ↦ hx⟩
  rw [hinter] at hhit
  have hreal :
      TauCeti.Probability.rademacherMeasure.real {(1 : ℝ)} =
        TauCeti.Probability.rademacherMeasure.real {(1 : ℝ)} ^ 2 := by
    simpa only [measureReal_def, ENNReal.toReal_pow] using congrArg ENNReal.toReal hhit
  rw [rademacherMeasure_real_singleton_one] at hreal
  norm_num at hreal

/-- Non-vacuity witness for `ProbabilityTheory.IsIIDSample` on nontrivial probability spaces,
realized by the coordinate process on `(ℕ → ℝ, rademacherMeasure^⊗ℕ)` with distinct coordinates
that do not vanish almost everywhere. -/
theorem exists_isIIDSample :
    ∃ (μ : Measure (ℕ → ℝ)) (ν : Measure ℝ) (X : ℕ → (ℕ → ℝ) → ℝ),
      Nontrivial (ℕ → ℝ) ∧ Nontrivial ℝ ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        X 0 ≠ X 1 ∧ ¬ (X 0 =ᵐ[μ] 0) ∧ IsIIDSample X ν μ := by
  let ν : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi (Function.const ℕ ν)
  have hiid : IsIIDSample (fun (k : ℕ) (ω : ℕ → ℝ) ↦ ω k) ν μ :=
    isIIDSample_eval_rademacherMeasure
  have hμ : IsProbabilityMeasure μ := hiid.isProbabilityMeasure_left
  have hnz : ¬ ((fun ω : ℕ → ℝ ↦ ω 0) =ᵐ[μ] 0) :=
    not_ae_eq_zero_of_map_singleton_one_ne_zero (hiid.measurable 0)
      (by rw [hiid.map_eq 0, rademacherMeasure_singleton_one]; norm_num)
  exact ⟨μ, ν, fun k ω ↦ ω k, inferInstance, inferInstance, hμ, inferInstance,
    eval_ne_eval_of_ne Nat.zero_ne_one, hnz, hiid⟩

/-- Non-tautology witness for `ProbabilityTheory.IsIIDSample`: on `(ℝ, rademacherMeasure)`, the
comonotonic sequence `Y k x = x` is measurable, has common marginal law `rademacherMeasure`, and is
not almost everywhere zero, yet fails `IsIIDSample`. -/
theorem exists_not_isIIDSample :
    ∃ (μ : Measure ℝ) (ν : Measure ℝ) (Y : ℕ → ℝ → ℝ),
      Nontrivial ℝ ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        (∀ k : ℕ, Measurable (Y k)) ∧ (∀ k : ℕ, Measure.map (Y k) μ = ν) ∧
        ¬ (Y 0 =ᵐ[μ] 0) ∧ ¬ IsIIDSample Y ν μ := by
  let ν : Measure ℝ := TauCeti.Probability.rademacherMeasure
  have hcom := not_isIIDSample_comonotonic_rademacherMeasure
  have hnz : ¬ (Function.const ℕ (id : ℝ → ℝ) 0 =ᵐ[ν] 0) :=
    not_ae_eq_zero_of_map_singleton_one_ne_zero measurable_id
      (by rw [Function.const_apply, Measure.map_id, rademacherMeasure_singleton_one]; norm_num)
  exact ⟨ν, ν, Function.const ℕ (id : ℝ → ℝ), inferInstance, inferInstance, inferInstance,
    fun _ ↦ measurable_id, hcom.1, hnz, hcom.2⟩

end InfiniteProductAndRademacher

section SampleMissAndCover

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- Polynomial upper bound on the `r`-sample miss probability when `p ≤ ν.real U`:
`μ.real (⋂ k < r, X k ⁻¹' Uᶜ) ≤ (1 - p) ^ r`. -/
theorem IsIIDSample.measureReal_iInter_preimage_compl_le_pow {X : ℕ → Ω → E} {ν : Measure E}
    {μ : Measure Ω} (h : IsIIDSample X ν μ) {U : Set E} (hU : MeasurableSet U) {p : ℝ}
    (hp : p ≤ ν.real U) (r : ℕ) :
    μ.real (⋂ k < r, X k ⁻¹' Uᶜ) ≤ (1 - p) ^ r := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
  rw [h.measureReal_iInter_preimage_compl_eq hU r]
  have hle1 : ν.real U ≤ 1 := measureReal_le_one
  exact pow_le_pow_left₀ (by linarith) (by linarith) r

/-- Exponential comparison `(1 - p) ^ r ≤ Real.exp (-(r : ℝ) * p)` whenever `p ≤ ν.real U` for the
common marginal law `ν` of an `ℕ`-indexed `IsIIDSample` sequence. -/
theorem IsIIDSample.pow_one_sub_le_exp_of_le {X : ℕ → Ω → E} {ν : Measure E} {μ : Measure Ω}
    (h : IsIIDSample X ν μ) {U : Set E} {p : ℝ} (hp : p ≤ ν.real U) (r : ℕ) :
    (1 - p) ^ r ≤ Real.exp (-(r : ℝ) * p) := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
  have hle1 : ν.real U ≤ 1 := measureReal_le_one
  have hexp : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  calc (1 - p) ^ r
    _ ≤ (Real.exp (-p)) ^ r := pow_le_pow_left₀ (by linarith) hexp r
    _ = Real.exp (-(r : ℝ) * p) := by
        rw [← Real.exp_natCast_mul]
        exact congrArg Real.exp (by ring)

/-- Exponential upper bound on the `r`-sample miss probability under `p ≤ ν.real U`:
`μ.real (⋂ k < r, X k ⁻¹' Uᶜ) ≤ Real.exp (-(r : ℝ) * p)`. -/
theorem IsIIDSample.measureReal_iInter_preimage_compl_le_exp_of_le {X : ℕ → Ω → E}
    {ν : Measure E} {μ : Measure Ω} (h : IsIIDSample X ν μ) {U : Set E} (hU : MeasurableSet U)
    {p : ℝ} (hp : p ≤ ν.real U) (r : ℕ) :
    μ.real (⋂ k < r, X k ⁻¹' Uᶜ) ≤ Real.exp (-(r : ℝ) * p) :=
  (h.measureReal_iInter_preimage_compl_le_pow hU hp r).trans (h.pow_one_sub_le_exp_of_le hp r)

/-- Direct exponential upper bound on the `r`-sample miss probability:
`μ.real (⋂ k < r, X k ⁻¹' Uᶜ) ≤ Real.exp (-(r : ℝ) * ν.real U)`. -/
theorem IsIIDSample.measureReal_iInter_preimage_compl_le_exp {X : ℕ → Ω → E} {ν : Measure E}
    {μ : Measure Ω} (h : IsIIDSample X ν μ) {U : Set E} (hU : MeasurableSet U) (r : ℕ) :
    μ.real (⋂ k < r, X k ⁻¹' Uᶜ) ≤ Real.exp (-(r : ℝ) * ν.real U) :=
  h.measureReal_iInter_preimage_compl_le_exp_of_le hU le_rfl r

/-- Finite-family union miss polynomial bound: for a finite index set `I : Finset α` and measurable
subsets `U a ⊆ E` satisfying `p ≤ ν.real (U a)` for all `a ∈ I`,
`μ.real (⋃ a ∈ I, ⋂ k < r, X k ⁻¹' (U a)ᶜ) ≤ (I.card : ℝ) * (1 - p) ^ r`. -/
theorem IsIIDSample.measureReal_biUnion_iInter_preimage_compl_le_pow {α : Type*}
    {X : ℕ → Ω → E} {ν : Measure E} {μ : Measure Ω} (h : IsIIDSample X ν μ) (I : Finset α)
    {U : α → Set E} (hU : ∀ a ∈ I, MeasurableSet (U a)) {p : ℝ}
    (hp : ∀ a ∈ I, p ≤ ν.real (U a)) (r : ℕ) :
    μ.real (⋃ a ∈ I, ⋂ k < r, X k ⁻¹' (U a)ᶜ) ≤ (I.card : ℝ) * (1 - p) ^ r := by
  calc μ.real (⋃ a ∈ I, ⋂ k < r, X k ⁻¹' (U a)ᶜ)
    _ ≤ ∑ a ∈ I, μ.real (⋂ k < r, X k ⁻¹' (U a)ᶜ) := measureReal_biUnion_finset_le I _
    _ ≤ ∑ _a ∈ I, (1 - p) ^ r := Finset.sum_le_sum fun a ha ↦
        h.measureReal_iInter_preimage_compl_le_pow (hU a ha) (hp a ha) r
    _ = (I.card : ℝ) * (1 - p) ^ r := by simp

/-- Finite-family polynomial-to-exponential comparison
`(I.card : ℝ) * (1 - p) ^ r ≤ (I.card : ℝ) * Real.exp (-(r : ℝ) * p)` whenever `p ≤ ν.real (U a)`
for all `a ∈ I`. -/
theorem IsIIDSample.card_mul_pow_one_sub_le_card_mul_exp {α : Type*} {X : ℕ → Ω → E}
    {ν : Measure E} {μ : Measure Ω} (h : IsIIDSample X ν μ) (I : Finset α) {U : α → Set E}
    {p : ℝ} (hp : ∀ a ∈ I, p ≤ ν.real (U a)) (r : ℕ) :
    (I.card : ℝ) * (1 - p) ^ r ≤ (I.card : ℝ) * Real.exp (-(r : ℝ) * p) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  · exact mul_le_mul_of_nonneg_left (h.pow_one_sub_le_exp_of_le (hp a₀ ha₀) r)
      (Nat.cast_nonneg I.card)

/-- Finite-family union miss exponential bound: for a finite index set `I : Finset α` and
measurable subsets `U a ⊆ E` satisfying `p ≤ ν.real (U a)` for all `a ∈ I`,
`μ.real (⋃ a ∈ I, ⋂ k < r, X k ⁻¹' (U a)ᶜ) ≤ (I.card : ℝ) * Real.exp (-(r : ℝ) * p)`. -/
theorem IsIIDSample.measureReal_biUnion_iInter_preimage_compl_le_exp {α : Type*}
    {X : ℕ → Ω → E} {ν : Measure E} {μ : Measure Ω} (h : IsIIDSample X ν μ) (I : Finset α)
    {U : α → Set E} (hU : ∀ a ∈ I, MeasurableSet (U a)) {p : ℝ}
    (hp : ∀ a ∈ I, p ≤ ν.real (U a)) (r : ℕ) :
    μ.real (⋃ a ∈ I, ⋂ k < r, X k ⁻¹' (U a)ᶜ) ≤
      (I.card : ℝ) * Real.exp (-(r : ℝ) * p) :=
  (h.measureReal_biUnion_iInter_preimage_compl_le_pow I hU hp r).trans
    (h.card_mul_pow_one_sub_le_card_mul_exp I hp r)

/-- Simultaneous random-cover hitting probability lower bound: for a finite index set
`I : Finset α` and measurable subsets `U a ⊆ E` satisfying `p ≤ ν.real (U a)` for all `a ∈ I`,
`1 - (I.card : ℝ) * Real.exp (-(r : ℝ) * p) ≤ μ.real (⋂ a ∈ I, ⋃ k < r, X k ⁻¹' U a)`. -/
theorem IsIIDSample.one_sub_card_mul_exp_le_measureReal_hit {α : Type*} {X : ℕ → Ω → E}
    {ν : Measure E} {μ : Measure Ω} (h : IsIIDSample X ν μ) (I : Finset α) {U : α → Set E}
    (hU : ∀ a ∈ I, MeasurableSet (U a)) {p : ℝ} (hp : ∀ a ∈ I, p ≤ ν.real (U a)) (r : ℕ) :
    1 - (I.card : ℝ) * Real.exp (-(r : ℝ) * p) ≤
      μ.real (⋂ a ∈ I, ⋃ k < r, X k ⁻¹' U a) := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure_left
  have hcompl : (⋂ a ∈ I, ⋃ k < r, X k ⁻¹' U a) = (⋃ a ∈ I, ⋂ k < r, X k ⁻¹' (U a)ᶜ)ᶜ := by
    ext ω
    simp
  have hmeas : MeasurableSet (⋃ a ∈ I, ⋂ k < r, X k ⁻¹' (U a)ᶜ) :=
    I.measurableSet_biUnion fun a ha ↦
      MeasurableSet.biInter (Set.to_countable _) fun k _ ↦ (h.measurable k) (hU a ha).compl
  have hub := h.measureReal_biUnion_iInter_preimage_compl_le_exp I hU hp r
  rw [hcompl, measureReal_compl hmeas, probReal_univ]
  linarith

/-- Deterministic simultaneous sample-hit existence: whenever
`(I.card : ℝ) * Real.exp (-(r : ℝ) * p) < 1` and `p ≤ ν.real (U a)` for every `a ∈ I`, there
exists `ω : Ω` such that for every `a ∈ I` there is `k < r` with `X k ω ∈ U a`. -/
theorem IsIIDSample.exists_sample_hit_of_card_mul_exp_lt_one {α : Type*} {X : ℕ → Ω → E}
    {ν : Measure E} {μ : Measure Ω} (h : IsIIDSample X ν μ) {I : Finset α} {U : α → Set E}
    (hU : ∀ a ∈ I, MeasurableSet (U a)) {p : ℝ} (hp : ∀ a ∈ I, p ≤ ν.real (U a)) {r : ℕ}
    (hlt : (I.card : ℝ) * Real.exp (-(r : ℝ) * p) < 1) :
    ∃ ω : Ω, ∀ a ∈ I, ∃ k < r, X k ω ∈ U a := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure_left
  by_contra! hmiss
  have huniv : (⋃ a ∈ I, ⋂ k < r, X k ⁻¹' (U a)ᶜ) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun ω ↦ ?_
    obtain ⟨a, ha, hk⟩ := hmiss ω
    exact Set.mem_biUnion ha (Set.mem_iInter₂.mpr fun k hkr ↦ hk k hkr)
  have hle := h.measureReal_biUnion_iInter_preimage_compl_le_exp I hU hp r
  rw [huniv, probReal_univ] at hle
  linarith

/-- Almost-sure eventual hitting for an `ℕ`-indexed `IsIIDSample` sequence: for every measurable
set `U ⊆ E` with `ν U ≠ 0`, `μ`-almost every `ω` satisfies `∃ k : ℕ, X k ω ∈ U`. -/
theorem IsIIDSample.ae_exists_mem_of_measure_ne_zero {X : ℕ → Ω → E} {ν : Measure E}
    {μ : Measure Ω} (h : IsIIDSample X ν μ) {U : Set E} (hU : MeasurableSet U) (hνU : ν U ≠ 0) :
    ∀ᵐ ω ∂μ, ∃ k : ℕ, X k ω ∈ U := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
  rw [ae_iff]
  have hsub : ∀ r : ℕ, {ω : Ω | ¬ ∃ k : ℕ, X k ω ∈ U} ⊆ ⋂ k < r, X k ⁻¹' Uᶜ := by
    intro r ω hω
    simp only [Set.mem_ofPred_eq, not_exists] at hω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
    intro k _
    exact hω k
  have hreal_pos : 0 < ν.real U := ENNReal.toReal_pos hνU (measure_ne_top ν U)
  have hle1 : ν.real U ≤ 1 := measureReal_le_one
  have htend : Tendsto (fun r : ℕ ↦ (1 - ν.real U) ^ r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hreal_le : ∀ r : ℕ, μ.real {ω : Ω | ¬ ∃ k : ℕ, X k ω ∈ U} ≤ (1 - ν.real U) ^ r := by
    intro r
    rw [← h.measureReal_iInter_preimage_compl_eq hU r]
    exact measureReal_mono (hsub r) (measure_ne_top μ _)
  have hreal_zero : μ.real {ω : Ω | ¬ ∃ k : ℕ, X k ω ∈ U} = 0 :=
    le_antisymm (ge_of_tendsto' htend hreal_le) measureReal_nonneg
  exact (measureReal_eq_zero_iff (h := measure_ne_top μ _)).mp hreal_zero

/-- Almost-sure eventual hitting under `0 < ν U` for an `ℕ`-indexed `IsIIDSample` sequence. -/
theorem IsIIDSample.ae_exists_mem_of_measure_pos {X : ℕ → Ω → E} {ν : Measure E}
    {μ : Measure Ω} (h : IsIIDSample X ν μ) {U : Set E} (hU : MeasurableSet U) (hpos : 0 < ν U) :
    ∀ᵐ ω ∂μ, ∃ k : ℕ, X k ω ∈ U :=
  h.ae_exists_mem_of_measure_ne_zero hU hpos.ne'

/-- Simultaneous almost-sure eventual hitting across a finite family `(U a)_{a ∈ I}` of measurable
sets with `ν (U a) ≠ 0`. -/
theorem IsIIDSample.ae_forall_exists_mem_of_measure_ne_zero {α : Type*} {X : ℕ → Ω → E}
    {ν : Measure E} {μ : Measure Ω} (h : IsIIDSample X ν μ) (I : Finset α) {U : α → Set E}
    (hU : ∀ a ∈ I, MeasurableSet (U a)) (hνU : ∀ a ∈ I, ν (U a) ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ a ∈ I, ∃ k : ℕ, X k ω ∈ U a :=
  (ae_ball_iff I.countable_toSet).mpr fun a ha ↦
    h.ae_exists_mem_of_measure_ne_zero (hU a ha) (hνU a ha)

end SampleMissAndCover

section RademacherMissSharpness

/-- For the comonotonic Rademacher sequence `Y k x = x` on `(ℝ, rademacherMeasure)` and `U = {1}`,
the two-sample miss probability equals `1 / 2` and strictly exceeds `Real.exp (-1)`. -/
theorem comonotonic_rademacherMeasure_two_miss_gt_exp :
    TauCeti.Probability.rademacherMeasure.real
        (⋂ k < 2, Function.const ℕ (id : ℝ → ℝ) k ⁻¹' ({(1 : ℝ)} : Set ℝ)ᶜ) = 1 / 2 ∧
      Real.exp (-1) < 1 / 2 := by
  have hinter :
      (⋂ k < 2, Function.const ℕ (id : ℝ → ℝ) k ⁻¹' ({(1 : ℝ)} : Set ℝ)ᶜ) = {(1 : ℝ)}ᶜ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage, Function.const_apply, id_eq, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    exact ⟨fun hx ↦ hx 0 (by omega), fun hx _ _ ↦ hx⟩
  refine ⟨by rw [hinter, rademacherMeasure_real_compl_singleton_one], ?_⟩
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  rw [Real.exp_neg, one_div]
  exact (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).mpr hexp1

/-- For the comonotonic Rademacher sequence `Y k x = x` on `(ℝ, rademacherMeasure)` and `U = {1}`,
the perpetual-miss set `{x : ℝ | ∀ k : ℕ, Y k x ∉ {1}}` has measure `1 / 2 ≠ 0`. -/
theorem comonotonic_rademacherMeasure_forall_notMem_eq_half :
    TauCeti.Probability.rademacherMeasure
        {x : ℝ | ∀ k : ℕ, Function.const ℕ (id : ℝ → ℝ) k x ∉ ({(1 : ℝ)} : Set ℝ)} = 1 / 2 ∧
      (1 / 2 : ℝ≥0∞) ≠ 0 := by
  have hset :
      {x : ℝ | ∀ k : ℕ, Function.const ℕ (id : ℝ → ℝ) k x ∉ ({(1 : ℝ)} : Set ℝ)} = {(1 : ℝ)}ᶜ := by
    ext x
    simp
  exact ⟨by rw [hset, rademacherMeasure_compl_singleton_one], by norm_num⟩

/-- Sharpness witness showing that the exponential sample-miss bound fails when mutual independence
is dropped from an identically distributed sequence on a nontrivial probability space. -/
theorem exists_identDistrib_not_exp_miss_bound :
    ∃ (μ : Measure ℝ) (ν : Measure ℝ) (Y : ℕ → ℝ → ℝ) (U : Set ℝ),
      Nontrivial ℝ ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        MeasurableSet U ∧ (∀ k : ℕ, Measurable (Y k)) ∧ (∀ k : ℕ, Measure.map (Y k) μ = ν) ∧
        ¬ (Y 0 =ᵐ[μ] 0) ∧ 0 < ν.real U ∧ ν.real U < 1 ∧
        ¬ (μ.real (⋂ k < 2, Y k ⁻¹' Uᶜ) ≤ Real.exp (-(2 : ℝ) * ν.real U)) := by
  let ν : Measure ℝ := TauCeti.Probability.rademacherMeasure
  have hnz : ¬ (Function.const ℕ (id : ℝ → ℝ) 0 =ᵐ[ν] 0) :=
    not_ae_eq_zero_of_map_singleton_one_ne_zero measurable_id
      (by rw [Function.const_apply, Measure.map_id, rademacherMeasure_singleton_one]; norm_num)
  have hmiss := comonotonic_rademacherMeasure_two_miss_gt_exp
  refine ⟨ν, ν, Function.const ℕ (id : ℝ → ℝ), {(1 : ℝ)},
    inferInstance, inferInstance, inferInstance,
    measurableSet_singleton (1 : ℝ), fun _ ↦ measurable_id, fun _ ↦ Measure.map_id, hnz,
    ?_, ?_, ?_⟩
  · rw [rademacherMeasure_real_singleton_one]; norm_num
  · rw [rademacherMeasure_real_singleton_one]; norm_num
  · rw [hmiss.1, rademacherMeasure_real_singleton_one]
    have heq : -(2 : ℝ) * (1 / 2) = -1 := by norm_num
    rw [heq]
    linarith [hmiss.2]

/-- Sharpness witness showing that almost-sure eventual hitting of a positive-measure target fails
when mutual independence is dropped from an identically distributed sequence. -/
theorem exists_identDistrib_not_ae_exists_mem :
    ∃ (μ : Measure ℝ) (ν : Measure ℝ) (Y : ℕ → ℝ → ℝ) (U : Set ℝ),
      Nontrivial ℝ ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        MeasurableSet U ∧ (∀ k : ℕ, Measurable (Y k)) ∧ (∀ k : ℕ, Measure.map (Y k) μ = ν) ∧
        ¬ (Y 0 =ᵐ[μ] 0) ∧ ν U ≠ 0 ∧ ¬ (∀ᵐ ω ∂μ, ∃ k : ℕ, Y k ω ∈ U) := by
  let ν : Measure ℝ := TauCeti.Probability.rademacherMeasure
  have hnz : ¬ (Function.const ℕ (id : ℝ → ℝ) 0 =ᵐ[ν] 0) :=
    not_ae_eq_zero_of_map_singleton_one_ne_zero measurable_id
      (by rw [Function.const_apply, Measure.map_id, rademacherMeasure_singleton_one]; norm_num)
  have hperp := comonotonic_rademacherMeasure_forall_notMem_eq_half
  refine ⟨ν, ν, Function.const ℕ (id : ℝ → ℝ), {(1 : ℝ)},
    inferInstance, inferInstance, inferInstance,
    measurableSet_singleton (1 : ℝ), fun _ ↦ measurable_id, fun _ ↦ Measure.map_id, hnz,
    by rw [rademacherMeasure_singleton_one]; norm_num, fun hae ↦ ?_⟩
  have hzero := ae_iff.mp hae
  have hset :
      {x : ℝ | ¬ ∃ k : ℕ, Function.const ℕ (id : ℝ → ℝ) k x ∈ ({(1 : ℝ)} : Set ℝ)} =
        {x : ℝ | ∀ k : ℕ, Function.const ℕ (id : ℝ → ℝ) k x ∉ ({(1 : ℝ)} : Set ℝ)} := by
    ext x
    simp
  rw [hset, hperp.1] at hzero
  exact hperp.2 hzero

end RademacherMissSharpness

section ExtractionMeasurability

/-- For any sequence `X : ℕ → Ω → E` and index map `g : γ → ℕ`, the extracted tuple sample
`indexedTupleSample X g` is measurable with respect to the block σ-algebra
`TauCeti.Probability.blockSigma X (Set.range g)` generated by the coordinates read by `g`. -/
theorem measurable_blockSigma_indexedTupleSample {Ω E γ : Type*} [MeasurableSpace E]
    (X : ℕ → Ω → E) (g : γ → ℕ) :
    Measurable[TauCeti.Probability.blockSigma X (Set.range g)] (indexedTupleSample X g) :=
  @measurable_pi_iff Ω γ (fun _ ↦ E) (TauCeti.Probability.blockSigma X (Set.range g)) _ _ |>.2
    fun c ↦ TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) (Set.mem_range_self c)

/-- For any sequence `X : ℕ → Ω → E` and `L s : ℕ`, `blockSample X L s` is measurable with respect
to `TauCeti.Probability.blockSigma X (Set.range fun j : Fin L ↦ s + j)`. -/
theorem measurable_blockSigma_blockSample {Ω E : Type*} [MeasurableSpace E]
    (X : ℕ → Ω → E) (L s : ℕ) :
    Measurable[TauCeti.Probability.blockSigma X (Set.range fun j : Fin L ↦ s + j)]
      (blockSample X L s) :=
  measurable_blockSigma_indexedTupleSample X (fun j : Fin L ↦ s + j)

/-- For any index map `g : γ → ℕ`, `indexedTuple g` is measurable for the product σ-algebras on
`ℕ → E` and `γ → E`. -/
@[fun_prop]
theorem measurable_indexedTuple {E γ : Type*} [MeasurableSpace E] (g : γ → ℕ) :
    Measurable (indexedTuple g : (ℕ → E) → (γ → E)) :=
  Measurable.of_eval fun c ↦ measurable_pi_apply (g c)

/-- For every length `L : ℕ` and offset `s : ℕ`, `contiguousBlock L s` is measurable. -/
@[fun_prop]
theorem measurable_contiguousBlock {E : Type*} [MeasurableSpace E] (L s : ℕ) :
    Measurable (contiguousBlock L s : (ℕ → E) → (Fin L → E)) :=
  measurable_indexedTuple (fun j : Fin L ↦ s + j)

/-- If every coordinate `X k : Ω → E` is measurable, then `indexedTupleSample X g` is measurable
for every index map `g : γ → ℕ`. -/
theorem measurable_indexedTupleSample {Ω E γ : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} (hX : ∀ k : ℕ, Measurable (X k)) (g : γ → ℕ) :
    Measurable (indexedTupleSample X g) :=
  (measurable_blockSigma_indexedTupleSample X g).mono
    (TauCeti.Probability.blockSigma_le (Set.range g) fun _ ⟨c, hc⟩ ↦ hc ▸ hX (g c)) le_rfl

/-- If every coordinate `X k : Ω → E` is measurable, then `blockSample X L s` is measurable for
every `L s : ℕ`. -/
theorem measurable_blockSample {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} (hX : ∀ k : ℕ, Measurable (X k)) (L s : ℕ) :
    Measurable (blockSample X L s) :=
  measurable_indexedTupleSample hX (fun j : Fin L ↦ s + j)

end ExtractionMeasurability

section DisjointBlocksAndFeller

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

private lemma prod_index_injective {κ γ : Type*} {idx : κ → γ → ℕ}
    (hinj : ∀ r : κ, Function.Injective (idx r))
    (hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (Set.range (idx r₁)) (Set.range (idx r₂))) :
    Function.Injective (fun p : κ × γ ↦ idx p.1 p.2) := by
  rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ heq
  dsimp only at heq
  by_cases hr : r₁ = r₂
  · subst hr
    exact Prod.ext rfl (hinj r₁ heq)
  · exfalso
    exact Set.disjoint_left.mp (hdisj hr) ⟨c₁, rfl⟩ ⟨c₂, heq.symm⟩

private lemma iIndepFun_prod_tuple {κ γ : Type*} [Finite γ] {μ : Measure Ω}
    {Y : κ × γ → Ω → E} (hY_meas : ∀ p : κ × γ, Measurable (Y p))
    (hY_ind : iIndepFun Y μ) :
    iIndepFun (fun r ω (c : γ) ↦ Y (r, c) ω) μ := by
  cases nonempty_fintype γ
  rw [iIndepFun_iff_iIndep]
  let π : κ → Set (Set Ω) := fun r ↦
    (fun s ↦ (fun ω (c : γ) ↦ Y (r, c) ω) ⁻¹' s) ''
      (Set.univ.pi '' Set.univ.pi fun _ : γ ↦ {t : Set E | MeasurableSet t})
  refine iIndepSets.iIndep (fun r ↦ (Measurable.of_eval fun c ↦ hY_meas (r, c)).comap_le)
    π (fun _ ↦ IsPiSystem.comap isPiSystem_pi _)
    (fun _ ↦ by rw [← generateFrom_pi, MeasurableSpace.comap_generateFrom]) ?_
  rw [iIndepSets_iff]
  intro S f hf
  have h_choice : ∀ r ∈ S, ∃ t : γ → Set E, (∀ c, MeasurableSet (t c)) ∧
      f r = ⋂ c ∈ (Finset.univ : Finset γ), Y (r, c) ⁻¹' t c := by
    intro r hr
    rcases hf r hr with ⟨_, ⟨t, ht, rfl⟩, hfr⟩
    exact ⟨t, fun c ↦ ht c trivial, by rw [← hfr]; ext ω; simp⟩
  choose! t ht_meas hfr using h_choice
  classical
  have h_inter : (⋂ r ∈ S, f r) =
      ⋂ p ∈ S ×ˢ (Finset.univ : Finset γ), Y p ⁻¹' t p.1 p.2 := by
    ext ω
    simp only [Set.mem_iInter, Finset.mem_product, Finset.mem_univ, and_true, Prod.forall]
    refine ⟨fun h r c hr ↦ ?_, fun h r hr ↦ ?_⟩
    · have hω := h r hr
      rw [hfr r hr] at hω
      exact Set.mem_iInter₂.mp hω c (Finset.mem_univ c)
    · rw [hfr r hr]
      exact Set.mem_iInter₂.mpr fun c _ ↦ h r c hr
  rw [h_inter, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hY_ind _
    (fun p hp ↦ ht_meas p.1 (Finset.mem_product.mp hp).1 p.2), Finset.prod_product]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  rw [hfr r hr]
  exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
    (hY_ind.precomp (Prod.mk_right_injective r)) Finset.univ (fun c _ ↦ ht_meas r hr c)).symm

/-- Disjoint-tuple invariance of `IsIIDSample`: if `X : ℕ → Ω → E` is an `IsIIDSample` sequence on
`(Ω, μ)` with marginal law `ν`, `γ` is a `Fintype`, each `idx r : γ → ℕ` is injective, and the
ranges `Set.range (idx r)` are pairwise disjoint across `r : κ`, then
`r ↦ indexedTupleSample X (idx r)` is an `IsIIDSample` family with common marginal law
`Measure.pi (Function.const γ ν)`. -/
theorem IsIIDSample.indexedTupleSample {κ γ : Type*} [Fintype γ] {X : ℕ → Ω → E}
    {ν : Measure E} {μ : Measure Ω} (h : IsIIDSample X ν μ) {idx : κ → γ → ℕ}
    (hinj : ∀ r : κ, Function.Injective (idx r))
    (hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (Set.range (idx r₁)) (Set.range (idx r₂))) :
    IsIIDSample (fun r ↦ ProbabilityTheory.indexedTupleSample X (idx r))
      (Measure.pi (Function.const γ ν)) μ := by
  have hsub : ProbabilityTheory.iIndepFun (fun p : κ × γ ↦ X (idx p.1 p.2)) μ :=
    h.iIndepFun.precomp (prod_index_injective hinj hdisj)
  refine ⟨iIndepFun_prod_tuple (fun p ↦ h.measurable (idx p.1 p.2)) hsub,
    fun r ↦ measurable_indexedTupleSample h.measurable (idx r), fun r ↦ ?_⟩
  have hrow : ProbabilityTheory.iIndepFun (fun c : γ ↦ X (idx r c)) μ :=
    h.iIndepFun.precomp (hinj r)
  have hmap := hrow.map_fun_eq_pi_map (fun c ↦ (h.measurable (idx r c)).aemeasurable)
  simp only [h.map_eq] at hmap
  exact hmap

/-- Non-overlapping window invariance of `IsIIDSample`: if `s r₁ + L ≤ s r₂` whenever `r₁ < r₂`,
then the contiguous block sequence `r ↦ blockSample X L (s r)` is an `IsIIDSample` sequence with
common marginal law `Measure.pi (Function.const (Fin L) ν)`. -/
theorem IsIIDSample.blockSample_of_nonoverlapping {X : ℕ → Ω → E} {ν : Measure E}
    {μ : Measure Ω} (h : IsIIDSample X ν μ) (L : ℕ) {s : ℕ → ℕ}
    (hs : ∀ r₁ r₂ : ℕ, r₁ < r₂ → s r₁ + L ≤ s r₂) :
    IsIIDSample (fun r ↦ blockSample X L (s r)) (Measure.pi (Function.const (Fin L) ν)) μ := by
  simp only [blockSample_eq_indexedTupleSample]
  refine h.indexedTupleSample (fun _ j₁ j₂ heq ↦ Fin.ext (Nat.add_left_cancel heq)) ?_
  intro r₁ r₂ hne
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨j₁, rfl⟩ ⟨j₂, hj₂⟩
  have hj₂' : s r₂ + j₂.val = s r₁ + j₁.val := hj₂
  have hj₁_lt : j₁.val < L := j₁.isLt
  have hj₂_lt : j₂.val < L := j₂.isLt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := hs r₁ r₂ hlt
    omega
  · have hle := hs r₂ r₁ hgt
    omega

/-- Stepwise non-overlapping window invariance of `IsIIDSample`: if `s r + L ≤ s (r + 1)` for all
`r : ℕ`, then `r ↦ blockSample X L (s r)` is an `IsIIDSample` sequence with common marginal law
`Measure.pi (Function.const (Fin L) ν)`. -/
theorem IsIIDSample.blockSample_of_step_le {X : ℕ → Ω → E} {ν : Measure E} {μ : Measure Ω}
    (h : IsIIDSample X ν μ) (L : ℕ) {s : ℕ → ℕ} (hs : ∀ r : ℕ, s r + L ≤ s (r + 1)) :
    IsIIDSample (fun r ↦ blockSample X L (s r)) (Measure.pi (Function.const (Fin L) ν)) μ :=
  h.blockSample_of_nonoverlapping L fun _ _ hlt ↦ add_le_of_step_le hs hlt

/-- Strided block invariance of `IsIIDSample`: for any offset `s₀ : ℕ` and stride `M ≥ L`,
`r ↦ blockSample X L (s₀ + r * M)` is an `IsIIDSample` sequence with common marginal law
`Measure.pi (Function.const (Fin L) ν)`. -/
theorem IsIIDSample.blockSample_stride {X : ℕ → Ω → E} {ν : Measure E} {μ : Measure Ω}
    (h : IsIIDSample X ν μ) {L M : ℕ} (hLM : L ≤ M) (s₀ : ℕ) :
    IsIIDSample (fun r ↦ blockSample X L (s₀ + r * M))
      (Measure.pi (Function.const (Fin L) ν)) μ :=
  h.blockSample_of_step_le L fun r ↦ by
    calc s₀ + r * M + L ≤ s₀ + r * M + M := Nat.add_le_add_left hLM _
      _ = s₀ + (r + 1) * M := by ring

/-- Infinite-recurrence strengthening of `ae_exists_mem_of_measure_ne_zero`: for any measurable set
`U ⊆ E` with `ν U ≠ 0`, `μ`-almost every `ω` visits `U` infinitely often along `Filter.atTop`. -/
theorem IsIIDSample.ae_frequently_mem_of_measure_ne_zero {X : ℕ → Ω → E} {ν : Measure E}
    {μ : Measure Ω} (h : IsIIDSample X ν μ) {U : Set E} (hU : MeasurableSet U) (hνU : ν U ≠ 0) :
    ∀ᵐ ω ∂μ, ∃ᶠ k in atTop, X k ω ∈ U := by
  have hshift : ∀ m : ℕ, IsIIDSample (fun d ↦ X (m + d)) ν μ :=
    fun m ↦ h.comp_injective (add_right_injective m)
  have hae : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∃ d : ℕ, X (m + d) ω ∈ U :=
    ae_all_iff.mpr fun m ↦ (hshift m).ae_exists_mem_of_measure_ne_zero hU hνU
  filter_upwards [hae] with ω hω
  rw [frequently_atTop]
  intro m
  obtain ⟨d, hd⟩ := hω m
  exact ⟨m + d, Nat.le_add_right m d, hd⟩

/-- Feller's infinite tuple recurrence: along pairwise-disjoint injective finite index maps
`idx r : γ → ℕ`, every measurable event `U ⊆ (γ → E)` with `Measure.pi (Function.const γ ν) U ≠ 0`
occurs infinitely often `μ`-almost surely. -/
theorem IsIIDSample.ae_frequently_indexedTupleSample_mem {γ : Type*} [Fintype γ]
    {X : ℕ → Ω → E} {ν : Measure E} {μ : Measure Ω} (h : IsIIDSample X ν μ) {idx : ℕ → γ → ℕ}
    (hinj : ∀ r : ℕ, Function.Injective (idx r))
    (hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (Set.range (idx r₁)) (Set.range (idx r₂)))
    {U : Set (γ → E)} (hU : MeasurableSet U)
    (hpos : Measure.pi (Function.const γ ν) U ≠ 0) :
    ∀ᵐ ω ∂μ, ∃ᶠ r in atTop, ProbabilityTheory.indexedTupleSample X (idx r) ω ∈ U :=
  (h.indexedTupleSample hinj hdisj).ae_frequently_mem_of_measure_ne_zero hU hpos

/-- Singleton tuple recurrence along pairwise-disjoint injective index maps `idx r : γ → ℕ` when
`E` has measurable singletons and `ν {w c} ≠ 0` for every `c : γ`. -/
theorem IsIIDSample.ae_frequently_indexedTupleSample_eq {γ : Type*} [Finite γ]
    [MeasurableSingletonClass E] {X : ℕ → Ω → E} {ν : Measure E} {μ : Measure Ω}
    (h : IsIIDSample X ν μ) {idx : ℕ → γ → ℕ} (hinj : ∀ r : ℕ, Function.Injective (idx r))
    (hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (Set.range (idx r₁)) (Set.range (idx r₂)))
    (w : γ → E) (hw : ∀ c : γ, ν {w c} ≠ 0) :
    ∀ᵐ ω ∂μ, ∃ᶠ r in atTop, ProbabilityTheory.indexedTupleSample X (idx r) ω = w := by
  cases nonempty_fintype γ
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
  have hpi : (Measure.pi fun _ : γ ↦ ν) {w} ≠ 0 := by
    rw [Measure.pi_singleton]
    exact Finset.prod_ne_zero_iff.mpr fun c _ ↦ hw c
  simpa only [Set.mem_singleton_iff] using
    h.ae_frequently_indexedTupleSample_mem hinj hdisj (measurableSet_singleton w) hpi

/-- Simultaneous infinite tuple recurrence over all `w : γ → E` when `E` is countable with
measurable singletons and `ν {a} ≠ 0` for every `a : E`. -/
theorem IsIIDSample.ae_forall_frequently_indexedTupleSample_eq {γ : Type*} [Finite γ]
    [Countable E] [MeasurableSingletonClass E] {X : ℕ → Ω → E} {ν : Measure E} {μ : Measure Ω}
    (h : IsIIDSample X ν μ) (hpos : ∀ a : E, ν {a} ≠ 0) {idx : ℕ → γ → ℕ}
    (hinj : ∀ r : ℕ, Function.Injective (idx r))
    (hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (Set.range (idx r₁)) (Set.range (idx r₂))) :
    ∀ᵐ ω ∂μ, ∀ w : γ → E, ∃ᶠ r in atTop, ProbabilityTheory.indexedTupleSample X (idx r) ω = w :=
  ae_all_iff.mpr fun w ↦ h.ae_frequently_indexedTupleSample_eq hinj hdisj w fun c ↦ hpos (w c)

/-- Positive-measure contiguous-block recurrence along any pairwise non-overlapping window schedule
`r₁ < r₂ → s r₁ + L ≤ s r₂`. -/
theorem IsIIDSample.ae_frequently_blockSample_mem_of_nonoverlapping {X : ℕ → Ω → E}
    {ν : Measure E} {μ : Measure Ω} (h : IsIIDSample X ν μ) {L : ℕ} {s : ℕ → ℕ}
    (hs : ∀ r₁ r₂ : ℕ, r₁ < r₂ → s r₁ + L ≤ s r₂) {U : Set (Fin L → E)} (hU : MeasurableSet U)
    (hpos : Measure.pi (Function.const (Fin L) ν) U ≠ 0) :
    ∀ᵐ ω ∂μ, ∃ᶠ r in atTop, blockSample X L (s r) ω ∈ U :=
  (h.blockSample_of_nonoverlapping L hs).ae_frequently_mem_of_measure_ne_zero hU hpos

/-- Positive-measure contiguous-block recurrence along any stepwise non-overlapping schedule
`s r + L ≤ s (r + 1)`. -/
theorem IsIIDSample.ae_frequently_blockSample_mem {X : ℕ → Ω → E} {ν : Measure E}
    {μ : Measure Ω} (h : IsIIDSample X ν μ) {L : ℕ} {s : ℕ → ℕ}
    (hs : ∀ r : ℕ, s r + L ≤ s (r + 1)) {U : Set (Fin L → E)} (hU : MeasurableSet U)
    (hpos : Measure.pi (Function.const (Fin L) ν) U ≠ 0) :
    ∀ᵐ ω ∂μ, ∃ᶠ r in atTop, blockSample X L (s r) ω ∈ U :=
  (h.blockSample_of_step_le L hs).ae_frequently_mem_of_measure_ne_zero hU hpos

/-- Feller's scheduled contiguous-word recurrence: if singletons in `E` are measurable and
`ν {w j} ≠ 0` for all `j : Fin L`, then along every schedule satisfying `s r + L ≤ s (r + 1)`,
`blockSample X L (s r) ω = w` holds for infinitely many `r : ℕ` `μ`-almost surely. -/
theorem IsIIDSample.ae_frequently_blockSample_eq [MeasurableSingletonClass E] {X : ℕ → Ω → E}
    {ν : Measure E} {μ : Measure Ω} (h : IsIIDSample X ν μ) {L : ℕ} {s : ℕ → ℕ}
    (hs : ∀ r : ℕ, s r + L ≤ s (r + 1)) (w : Fin L → E) (hw : ∀ j : Fin L, ν {w j} ≠ 0) :
    ∀ᵐ ω ∂μ, ∃ᶠ r in atTop, blockSample X L (s r) ω = w := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
  have hpi : (Measure.pi fun _ : Fin L ↦ ν) {w} ≠ 0 := by
    rw [Measure.pi_singleton]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hw j
  simpa only [Set.mem_singleton_iff] using
    h.ae_frequently_blockSample_mem hs (measurableSet_singleton w) hpi

/-- Feller's unscheduled contiguous-word recurrence: if singletons in `E` are measurable and
`ν {w j} ≠ 0` for all `j : Fin L`, then `blockSample X L n ω = w` holds for infinitely many
`n : ℕ` `μ`-almost surely (including at `L = 0`). -/
theorem IsIIDSample.ae_frequently_blockSample_eq_atTop [MeasurableSingletonClass E]
    {X : ℕ → Ω → E} {ν : Measure E} {μ : Measure Ω} (h : IsIIDSample X ν μ) {L : ℕ}
    (w : Fin L → E) (hw : ∀ j : Fin L, ν {w j} ≠ 0) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, blockSample X L n ω = w := by
  by_cases hL : L = 0
  · subst hL
    exact ae_of_all μ fun _ ↦ Frequently.of_forall fun _ ↦ Subsingleton.elim _ _
  · have hposL : 0 < L := Nat.pos_of_ne_zero hL
    have hstride : ∀ r : ℕ, r * L + L ≤ (r + 1) * L := fun r ↦ by rw [Nat.succ_mul]
    filter_upwards [h.ae_frequently_blockSample_eq hstride w hw] with ω hω
    rw [frequently_atTop] at hω ⊢
    intro m
    obtain ⟨r, hrm, heq⟩ := hω m
    refine ⟨r * L, ?_, heq⟩
    calc m = m * 1 := (Nat.mul_one m).symm
      _ ≤ r * L := Nat.mul_le_mul hrm hposL

/-- Simultaneous scheduled recurrence over all words `w : Fin L → E` of fixed length `L` on a
countable state space `E` with measurable singletons and `∀ a : E, ν {a} ≠ 0`. -/
theorem IsIIDSample.ae_forall_frequently_blockSample_eq [Countable E]
    [MeasurableSingletonClass E] {X : ℕ → Ω → E} {ν : Measure E} {μ : Measure Ω}
    (h : IsIIDSample X ν μ) (hpos : ∀ a : E, ν {a} ≠ 0) {L : ℕ} {s : ℕ → ℕ}
    (hs : ∀ r : ℕ, s r + L ≤ s (r + 1)) :
    ∀ᵐ ω ∂μ, ∀ w : Fin L → E, ∃ᶠ r in atTop, blockSample X L (s r) ω = w :=
  ae_all_iff.mpr fun w ↦ h.ae_frequently_blockSample_eq hs w fun j ↦ hpos (w j)

/-- Simultaneous unscheduled recurrence over all lengths `L : ℕ` and all finite words
`w : Fin L → E` on a countable state space `E` with measurable singletons and
`∀ a : E, ν {a} ≠ 0`. -/
theorem IsIIDSample.ae_forall_length_frequently_blockSample_eq [Countable E]
    [MeasurableSingletonClass E] {X : ℕ → Ω → E} {ν : Measure E} {μ : Measure Ω}
    (h : IsIIDSample X ν μ) (hpos : ∀ a : E, ν {a} ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ (L : ℕ) (w : Fin L → E), ∃ᶠ n in atTop, blockSample X L n ω = w :=
  ae_all_iff.mpr fun L ↦ ae_all_iff.mpr fun (w : Fin L → E) ↦
    h.ae_frequently_blockSample_eq_atTop w fun j ↦ hpos (w j)

/-- Under the infinite-product Rademacher law on `ℕ → ℝ`, every sign word `w : Fin L → ℝ` valued
in `{-1, 1}` occurs infinitely often along `n ↦ contiguousBlock L n ω` almost surely. -/
theorem ae_frequently_contiguousBlock_rademacherMeasure {L : ℕ} (w : Fin L → ℝ)
    (hw : ∀ j : Fin L, w j = -1 ∨ w j = 1) :
    ∀ᵐ ω ∂Measure.infinitePi (Function.const ℕ TauCeti.Probability.rademacherMeasure),
      ∃ᶠ n in atTop, contiguousBlock L n ω = w := by
  refine isIIDSample_eval_rademacherMeasure.ae_frequently_blockSample_eq_atTop w fun j ↦ ?_
  simp [TauCeti.Probability.rademacherMeasure_singleton, hw j]

/-- For the comonotonic Rademacher sequence `Y k x = x` on `(ℝ, rademacherMeasure)`, the mixed
length-`2` sign word `(1, -1)` never occurs, disproving block recurrence without independence. -/
theorem not_ae_frequently_blockSample_comonotonic_rademacherMeasure :
    ¬ (∀ᵐ x ∂TauCeti.Probability.rademacherMeasure,
      ∃ᶠ n in atTop,
        blockSample (Function.const ℕ (id : ℝ → ℝ)) 2 n x =
          fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else -1) := by
  intro hae
  have huniv :
      {x : ℝ | ¬ ∃ᶠ n in atTop,
        blockSample (Function.const ℕ (id : ℝ → ℝ)) 2 n x =
          fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else -1} = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x hfreq ↦ ?_
    obtain ⟨n, _, heq⟩ := frequently_atTop.mp hfreq 0
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    simp only [blockSample_apply, Function.const_apply, id_eq, Fin.isValue, ↓reduceIte,
      one_ne_zero] at h0 h1
    linarith
  have hzero := ae_iff.mp hae
  rw [huniv, measure_univ] at hzero
  exact one_ne_zero hzero

end DisjointBlocksAndFeller

end ProbabilityTheory
