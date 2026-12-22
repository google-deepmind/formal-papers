module

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.Instances.ENat
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

import PaperLib.Probability.BranchingProcess.Martingale
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Multitype Galton–Watson Total Progeny, Generating Functions, and Poisson Threshold

This module formalizes multitype Galton–Watson branching processes on the canonical product space
`ℕ × ι × ℕ → (ι → ℕ)`, their finite-horizon and asymptotic total progeny distributions,
multivariate probability generating functions (Good's implicit functional equation), and the
Perron–Frobenius extinction/criticality threshold for independent Poisson offspring laws.

## Main declarations

- `ProbabilityTheory.MultitypeProgenySample`, `ProbabilityTheory.multitypeProgenyMeasure`:
  canonical infinite-product probability space for multitype Galton–Watson branching processes.
- `ProbabilityTheory.multitypeGenVecFrom`, `ProbabilityTheory.multitypeGenVec`: generation
  population vectors starting from an arbitrary initial vector `z₀ : ι → ℕ` or a single ancestor
  of type `i₀ : ι`.
- `ProbabilityTheory.multitypeTotalProgeny`, `ProbabilityTheory.IsMultitypeExtinct`,
  `ProbabilityTheory.isMultitypeExtinct_iff_exists_genVec_eq_zero`,
  `ProbabilityTheory.multitypeFiniteProgeny`: total progeny vector and equivalence between
  finiteness of total progeny and eventual extinction.
- `ProbabilityTheory.multitypeProgenyProb`, `ProbabilityTheory.multitypeExtinctionProb`,
  `ProbabilityTheory.multitypeOffspringPGF`, `ProbabilityTheory.multitypeProgenyPGF`: total
  progeny probabilities, extinction probabilities, and multivariate probability generating
  functions.
- `ProbabilityTheory.tsum_multitypeProgenyProb_eq_extinctionProb`,
  `ProbabilityTheory.multitypeProgenyPGF_one`, `ProbabilityTheory.summable_multitypeProgenyPGF`,
  `ProbabilityTheory.multitypeProgenyPGF_eq_mul_offspringPGF`,
  `ProbabilityTheory.multitypeExtinctionProb_eq_offspringPGF`: normalization, summability, Good's
  functional equation `G_k(s) = s_k F_k(G(s))`, and the extinction fixed-point equation.
- `ProbabilityTheory.poissonOffspringPMF`, `ProbabilityTheory.poissonOffspringPMF_apply`,
  `ProbabilityTheory.multitypeOffspringPGF_poissonOffspringPMF`,
  `ProbabilityTheory.multitypeExtinctionProb_poissonOffspringPMF_eq_one_iff`,
  `ProbabilityTheory.multitypeExtinctionProb_poissonOffspringPMF_lt_one`: independent Poisson
  offspring specialization and the Perron–Frobenius criticality threshold `ρ(M) ≤ 1` vs
  `ρ(M) > 1`.

## References

* Jochem Hoogendijk, Ivan Kryven, Camillo Schenone, *Gelation and localization in multicomponent
  coagulation with multiplicative kernel through branching processes*, arXiv:2401.12844 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal Nat Topology

namespace ProbabilityTheory

/-! ### 1. Canonical product space and generation vectors -/

section GenerationVectors

/-- Sample space for a multitype Galton–Watson branching process indexed by `ι`: for each triple
`(t, i, r) : ℕ × ι × ℕ`, `ω (t, i, r) : ι → ℕ` records the offspring vector produced by the
`r`-th individual of type `i` in generation `t`. -/
abbrev MultitypeProgenySample (ι : Type*) :=
  ℕ × ι × ℕ → (ι → ℕ)

/-- Canonical infinite-product probability measure on `MultitypeProgenySample ι` under which the
offspring vectors `ω (t, i, r)` are independent with marginal law `offspring i`. -/
@[expose]
noncomputable def multitypeProgenyMeasure {ι : Type*} (offspring : ι → PMF (ι → ℕ)) :
    Measure (MultitypeProgenySample ι) :=
  Measure.infinitePi (fun u : ℕ × ι × ℕ ↦ (offspring u.2.1).toMeasure)

/-- Definitional unfolding of `ProbabilityTheory.multitypeProgenyMeasure`. -/
theorem multitypeProgenyMeasure_def {ι : Type*} (offspring : ι → PMF (ι → ℕ)) :
    multitypeProgenyMeasure offspring =
      Measure.infinitePi (fun u : ℕ × ι × ℕ ↦ (offspring u.2.1).toMeasure) := rfl

/-- The canonical multitype progeny measure `multitypeProgenyMeasure offspring` is a probability
measure. -/
instance instIsProbabilityMeasureMultitypeProgenyMeasure {ι : Type*}
    (offspring : ι → PMF (ι → ℕ)) :
    IsProbabilityMeasure (multitypeProgenyMeasure offspring) := by
  rw [multitypeProgenyMeasure_def]
  infer_instance

/-- Population vector at generation `t` starting from initial population vector `z₀ : ι → ℕ` on
sample `ω : MultitypeProgenySample ι`. -/
@[expose]
def multitypeGenVecFrom {ι : Type*} [Fintype ι] (z₀ : ι → ℕ) :
    ℕ → MultitypeProgenySample ι → (ι → ℕ)
  | 0, _ => z₀
  | t + 1, ω => ∑ i : ι, ∑ r ∈ Finset.range (multitypeGenVecFrom z₀ t ω i), ω (t, i, r)

/-- Initial generation vector `multitypeGenVecFrom z₀ 0 ω = z₀`. -/
@[simp, grind =]
theorem multitypeGenVecFrom_zero {ι : Type*} [Fintype ι] (z₀ : ι → ℕ)
    (ω : MultitypeProgenySample ι) :
    multitypeGenVecFrom z₀ 0 ω = z₀ := rfl

/-- Recursive generation update `multitypeGenVecFrom z₀ (t + 1) ω`. -/
@[simp, grind =]
theorem multitypeGenVecFrom_succ {ι : Type*} [Fintype ι] (z₀ : ι → ℕ) (t : ℕ)
    (ω : MultitypeProgenySample ι) :
    multitypeGenVecFrom z₀ (t + 1) ω =
      ∑ i : ι, ∑ r ∈ Finset.range (multitypeGenVecFrom z₀ t ω i), ω (t, i, r) := rfl

/-- Population vector at generation `t` starting from a single ancestor of type `i₀ : ι`. -/
@[expose]
def multitypeGenVec {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    ℕ → MultitypeProgenySample ι → (ι → ℕ) :=
  multitypeGenVecFrom (Pi.single i₀ 1)

/-- Definitional unfolding of `ProbabilityTheory.multitypeGenVec`. -/
theorem multitypeGenVec_def {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    multitypeGenVec i₀ = multitypeGenVecFrom (Pi.single i₀ 1) := rfl

/-- Initial generation vector `multitypeGenVec i₀ 0 ω = Pi.single i₀ 1`. -/
@[simp, grind =]
theorem multitypeGenVec_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (ω : MultitypeProgenySample ι) :
    multitypeGenVec i₀ 0 ω = Pi.single i₀ 1 := rfl

/-- Recursive generation update `multitypeGenVec i₀ (t + 1) ω`. -/
@[simp, grind =]
theorem multitypeGenVec_succ {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) (t : ℕ)
    (ω : MultitypeProgenySample ι) :
    multitypeGenVec i₀ (t + 1) ω =
      ∑ i : ι, ∑ r ∈ Finset.range (multitypeGenVec i₀ t ω i), ω (t, i, r) := rfl

private lemma multitypeGenVecFrom_zero_init {ι : Type*} [Fintype ι] (n : ℕ)
    (ω : MultitypeProgenySample ι) :
    multitypeGenVecFrom 0 n ω = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

private lemma multitypeGenVecFrom_eq_zero_of_le {ι : Type*} [Fintype ι] {z₀ : ι → ℕ}
    {ω : MultitypeProgenySample ι} {N n : ℕ} (hN : multitypeGenVecFrom z₀ N ω = 0)
    (hNn : N ≤ n) :
    multitypeGenVecFrom z₀ n ω = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNn
  induction k with
  | zero => simpa using hN
  | succ k ih =>
    rw [← add_assoc, multitypeGenVecFrom_succ, ih (Nat.le_add_right N k)]
    simp

private lemma measurable_pi_nat_of_singleton {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {f : Ω → (ι → ℕ)} (hf : ∀ y : ι → ℕ, MeasurableSet (f ⁻¹' {y})) : Measurable f := by
  intro s _
  rw [show f ⁻¹' s = ⋃ y ∈ s, f ⁻¹' {y} by ext ω; simp]
  exact MeasurableSet.biUnion (Set.to_countable s) fun y _ ↦ hf y

private lemma measurable_multitypeGenVecFrom {ι : Type*} [Fintype ι] (z₀ : ι → ℕ) (n : ℕ) :
    Measurable (multitypeGenVecFrom z₀ n) := by
  classical
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine measurable_pi_nat_of_singleton fun y ↦ ?_
    rw [show multitypeGenVecFrom z₀ (n + 1) ⁻¹' {y} =
        ⋃ z : ι → ℕ, ({ω | multitypeGenVecFrom z₀ n ω = z} ∩
          {ω | (∑ i : ι, ∑ r ∈ Finset.range (z i), ω (n, i, r)) = y}) by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, multitypeGenVecFrom_succ,
        Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, hz, hy⟩ ↦ hz ▸ hy⟩]
    exact MeasurableSet.iUnion fun z ↦
      (ih (measurableSet_singleton z)).inter
        ((Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun r _ ↦
          measurable_pi_apply (n, i, r)) (measurableSet_singleton y))

private lemma measurable_multitypeGenVec {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (n : ℕ) :
    Measurable (multitypeGenVec i₀ n) :=
  measurable_multitypeGenVecFrom (Pi.single i₀ 1) n

end GenerationVectors

/-! ### 2. Total progeny, extinction event, and progeny probabilities -/

section TotalProgeny

/-- Total progeny of type `j` (valued in `ℕ∞`) across all generations starting from a single
ancestor of type `i₀`. -/
@[expose]
noncomputable def multitypeTotalProgeny {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (ω : MultitypeProgenySample ι) (j : ι) : ℕ∞ :=
  ∑' n : ℕ, (multitypeGenVec i₀ n ω j : ℕ∞)

/-- Definitional unfolding of `ProbabilityTheory.multitypeTotalProgeny`. -/
theorem multitypeTotalProgeny_def {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (ω : MultitypeProgenySample ι) :
    multitypeTotalProgeny i₀ ω = fun j ↦ ∑' n : ℕ, (multitypeGenVec i₀ n ω j : ℕ∞) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.multitypeTotalProgeny`. -/
@[grind =]
theorem multitypeTotalProgeny_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (ω : MultitypeProgenySample ι) (j : ι) :
    multitypeTotalProgeny i₀ ω j = ∑' n : ℕ, (multitypeGenVec i₀ n ω j : ℕ∞) := rfl

/-- Extinction predicate for a multitype Galton–Watson process starting from a single ancestor
of type `i₀`: the total progeny of every type `j : ι` is finite. -/
@[expose]
def IsMultitypeExtinct {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (ω : MultitypeProgenySample ι) : Prop :=
  ∀ j : ι, multitypeTotalProgeny i₀ ω j < ⊤

/-- Characterization of `ProbabilityTheory.IsMultitypeExtinct`. -/
theorem isMultitypeExtinct_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (ω : MultitypeProgenySample ι) :
    IsMultitypeExtinct i₀ ω ↔ ∀ j : ι, multitypeTotalProgeny i₀ ω j < ⊤ := Iff.rfl

/-- A multitype Galton–Watson realization is extinct if and only if some generation vector
vanishes identically. -/
theorem isMultitypeExtinct_iff_exists_genVec_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₀ : ι} {ω : MultitypeProgenySample ι} :
    IsMultitypeExtinct i₀ ω ↔ ∃ N : ℕ, multitypeGenVec i₀ N ω = 0 := by
  constructor
  · intro hext
    by_contra hne
    push Not at hne
    have hpos : ∀ N : ℕ, ∃ j : ι, 1 ≤ multitypeGenVec i₀ N ω j := fun N ↦ by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp (hne N)
      exact ⟨j, Nat.one_le_iff_ne_zero.mpr hj⟩
    choose f hf using hpos
    obtain ⟨j₀, hj₀⟩ := Finite.exists_infinite_fiber f
    have hj₀_set : (f ⁻¹' {j₀}).Infinite := Set.infinite_coe_iff.mp hj₀
    set K : ℕ := (multitypeTotalProgeny i₀ ω j₀).toNat + 1
    obtain ⟨s, hs_sub, hs_card⟩ := hj₀_set.exists_subset_card_eq K
    have hsum : Summable (fun n : ℕ ↦ (multitypeGenVec i₀ n ω j₀ : ℕ∞)) :=
      (hasSum_of_isLUB _ isLUB_iSup).summable
    have hle : (K : ℕ∞) ≤ multitypeTotalProgeny i₀ ω j₀ := by
      calc (K : ℕ∞) = ∑ _ ∈ s, (1 : ℕ∞) := by simp [hs_card]
        _ ≤ ∑ n ∈ s, (multitypeGenVec i₀ n ω j₀ : ℕ∞) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hfn : f n = j₀ := hs_sub hn
          exact_mod_cast (hfn ▸ hf n)
        _ ≤ ∑' n : ℕ, (multitypeGenVec i₀ n ω j₀ : ℕ∞) :=
          Summable.sum_le_tsum s (fun _ _ ↦ bot_le) hsum
    rw [← ENat.natCast_toNat (hext j₀).ne, Nat.cast_le] at hle
    omega
  · rintro ⟨N, hN⟩ j
    have hzero : ∀ n ∉ Finset.range N, (multitypeGenVec i₀ n ω j : ℕ∞) = 0 := fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      have := multitypeGenVecFrom_eq_zero_of_le (z₀ := Pi.single i₀ 1) hN hn
      simp [multitypeGenVec_def, this]
    rw [multitypeTotalProgeny_apply, tsum_eq_sum hzero]
    norm_cast
    exact WithTop.coe_lt_top _

/-- Finite-valued total progeny vector `(multitypeTotalProgeny i₀ ω j).toNat`. -/
@[expose]
noncomputable def multitypeFiniteProgeny {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (ω : MultitypeProgenySample ι) (j : ι) : ℕ :=
  (multitypeTotalProgeny i₀ ω j).toNat

/-- Definitional unfolding of `ProbabilityTheory.multitypeFiniteProgeny`. -/
theorem multitypeFiniteProgeny_def {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (ω : MultitypeProgenySample ι) :
    multitypeFiniteProgeny i₀ ω = fun j ↦ (multitypeTotalProgeny i₀ ω j).toNat := rfl

/-- Pointwise evaluation of `ProbabilityTheory.multitypeFiniteProgeny`. -/
@[grind =]
theorem multitypeFiniteProgeny_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (ω : MultitypeProgenySample ι) (j : ι) :
    multitypeFiniteProgeny i₀ ω j = (multitypeTotalProgeny i₀ ω j).toNat := rfl

private lemma multitypeFiniteProgeny_eq_sum_range {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₀ : ι} {ω : MultitypeProgenySample ι} {N : ℕ} (hN : multitypeGenVec i₀ N ω = 0) (j : ι) :
    multitypeFiniteProgeny i₀ ω j = ∑ n ∈ Finset.range N, multitypeGenVec i₀ n ω j := by
  have hzero : ∀ n ∉ Finset.range N, (multitypeGenVec i₀ n ω j : ℕ∞) = 0 := fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    have := multitypeGenVecFrom_eq_zero_of_le (z₀ := Pi.single i₀ 1) hN hn
    simp [multitypeGenVec_def, this]
  rw [multitypeFiniteProgeny_apply, multitypeTotalProgeny_apply, tsum_eq_sum hzero]
  norm_cast

private lemma measurableSet_multitypeFiniteProgeny_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (j : ι) (m : ℕ) :
    MeasurableSet {ω : MultitypeProgenySample ι | multitypeFiniteProgeny i₀ ω j = m} := by
  have hsucc : ∀ k : ℕ,
      MeasurableSet {ω : MultitypeProgenySample ι | multitypeFiniteProgeny i₀ ω j = k + 1} := by
    intro k
    have heq : {ω : MultitypeProgenySample ι | multitypeFiniteProgeny i₀ ω j = k + 1} =
        ⋃ M : ℕ, ⋂ M' : ℕ, ⋂ (_ : M ≤ M'),
          {ω : MultitypeProgenySample ι |
            ∑ t ∈ Finset.range M', multitypeGenVec i₀ t ω j = k + 1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, multitypeFiniteProgeny_apply,
        ENat.toNat_eq_iff (Nat.succ_ne_zero k), Set.mem_iUnion, Set.mem_iInter]
      let S : ℕ → ℕ := fun M ↦ ∑ t ∈ Finset.range M, multitypeGenVec i₀ t ω j
      have hS_mono : Monotone S := fun a b hab ↦
        Finset.sum_le_sum_of_subset (Finset.range_mono hab)
      have hsum : Summable (fun t : ℕ ↦ (multitypeGenVec i₀ t ω j : ℕ∞)) :=
        (hasSum_of_isLUB _ isLUB_iSup).summable
      constructor
      · intro htot
        have hS_le : ∀ M : ℕ, S M ≤ k + 1 := fun M ↦ by
          have h1 : (S M : ℕ∞) ≤ multitypeTotalProgeny i₀ ω j := by
            simpa [S, multitypeTotalProgeny_apply] using
              Summable.sum_le_tsum (Finset.range M) (fun _ _ ↦ bot_le) hsum
          rw [htot, Nat.cast_le] at h1
          exact h1
        have hnot_le : ¬ ∀ M : ℕ, S M ≤ k := by
          intro hle
          have hiSup : (⨆ s : Finset ℕ, ∑ t ∈ s, (multitypeGenVec i₀ t ω j : ℕ∞)) ≤ (k : ℕ∞) := by
            refine iSup_le fun s ↦ ?_
            have hsub : s ⊆ Finset.range (s.sup id + 1) := Finset.subset_range_sup_succ s
            calc ∑ t ∈ s, (multitypeGenVec i₀ t ω j : ℕ∞)
                ≤ ∑ t ∈ Finset.range (s.sup id + 1), (multitypeGenVec i₀ t ω j : ℕ∞) :=
                  Finset.sum_le_sum_of_subset hsub
              _ = (S (s.sup id + 1) : ℕ∞) := by simp [S]
              _ ≤ (k : ℕ∞) := Nat.cast_le.mpr (hle _)
          have htsum_le : multitypeTotalProgeny i₀ ω j ≤ (k : ℕ∞) := by
            rw [multitypeTotalProgeny_apply, (hasSum_of_isLUB _ isLUB_iSup).tsum_eq]
            exact hiSup
          rw [htot, Nat.cast_le] at htsum_le
          omega
        push Not at hnot_le
        obtain ⟨M, hM⟩ := hnot_le
        refine ⟨M, fun M' hMM' ↦ ?_⟩
        exact le_antisymm (hS_le M') (le_trans hM (hS_mono hMM'))
      · rintro ⟨M, hM⟩
        have hzero : ∀ t ∉ Finset.range M, (multitypeGenVec i₀ t ω j : ℕ∞) = 0 := fun t ht ↦ by
          rw [Finset.mem_range, not_lt] at ht
          have h1 : S (t + 1) = k + 1 := hM (t + 1) (by omega)
          have h2 : S t = k + 1 := hM t ht
          have h3 : S (t + 1) = S t + multitypeGenVec i₀ t ω j :=
            Finset.sum_range_succ _ t
          have h4 : multitypeGenVec i₀ t ω j = 0 := by omega
          simp [h4]
        rw [multitypeTotalProgeny_apply, tsum_eq_sum hzero]
        have hSM : S M = k + 1 := hM M le_rfl
        simpa [S] using congrArg (Nat.cast : ℕ → ℕ∞) hSM
    rw [heq]
    refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun M' ↦
      MeasurableSet.iInter fun _ ↦ ?_
    exact (Finset.measurable_sum _ fun t _ ↦
      (measurable_pi_apply j).comp (measurable_multitypeGenVec i₀ t)) (measurableSet_singleton _)
  cases m with
  | zero =>
    have hcomp : {ω : MultitypeProgenySample ι | multitypeFiniteProgeny i₀ ω j = 0} =
        (⋃ k : ℕ, {ω : MultitypeProgenySample ι | multitypeFiniteProgeny i₀ ω j = k + 1})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
      constructor
      · intro h ⟨k, hk⟩
        omega
      · intro h
        by_contra hne
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
        exact h ⟨k, hk⟩
    rw [hcomp]
    exact (MeasurableSet.iUnion hsucc).compl
  | succ k => exact hsucc k

private lemma measurable_multitypeFiniteProgeny {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) :
    Measurable (multitypeFiniteProgeny i₀) := by
  refine measurable_pi_nat_of_singleton fun n ↦ ?_
  rw [show multitypeFiniteProgeny i₀ ⁻¹' {n} =
      ⋂ j : ι, {ω : MultitypeProgenySample ι | multitypeFiniteProgeny i₀ ω j = n j} by
    ext ω
    simp [funext_iff]]
  exact MeasurableSet.iInter fun j ↦ measurableSet_multitypeFiniteProgeny_coord i₀ j (n j)

private lemma measurableSet_isMultitypeExtinct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) :
    MeasurableSet {ω : MultitypeProgenySample ι | IsMultitypeExtinct i₀ ω} := by
  rw [show {ω : MultitypeProgenySample ι | IsMultitypeExtinct i₀ ω} =
      ⋃ N : ℕ, {ω | multitypeGenVec i₀ N ω = 0} by
    ext ω
    simp [isMultitypeExtinct_iff_exists_genVec_eq_zero]]
  exact MeasurableSet.iUnion fun N ↦
    (measurable_multitypeGenVec i₀ N) (measurableSet_singleton 0)

private lemma measurableSet_isMultitypeExtinct_and_finiteProgeny {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i₀ : ι) (n : ι → ℕ) :
    MeasurableSet {ω : MultitypeProgenySample ι |
      IsMultitypeExtinct i₀ ω ∧ multitypeFiniteProgeny i₀ ω = n} := by
  rw [show {ω : MultitypeProgenySample ι |
      IsMultitypeExtinct i₀ ω ∧ multitypeFiniteProgeny i₀ ω = n} =
      ⋃ N : ℕ, ({ω | multitypeGenVec i₀ N ω = 0} ∩
        {ω | (∑ k ∈ Finset.range N, multitypeGenVec i₀ k ω) = n}) by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      isMultitypeExtinct_iff_exists_genVec_eq_zero]
    constructor
    · rintro ⟨⟨N, hN⟩, rfl⟩
      refine ⟨N, hN, ?_⟩
      ext j
      simp [multitypeFiniteProgeny_eq_sum_range hN j]
    · rintro ⟨N, hN, hsum⟩
      refine ⟨⟨N, hN⟩, ?_⟩
      ext j
      rw [multitypeFiniteProgeny_eq_sum_range hN j, ← Finset.sum_apply]
      exact congrFun hsum j]
  exact MeasurableSet.iUnion fun N ↦
    ((measurable_multitypeGenVec i₀ N) (measurableSet_singleton 0)).inter
      ((Finset.measurable_sum _ fun k _ ↦ measurable_multitypeGenVec i₀ k)
        (measurableSet_singleton n))

/-- Probability that a multitype Galton–Watson process starting from one individual of type `i₀`
goes extinct with finite total progeny vector `n : ι → ℕ`. -/
@[expose]
noncomputable def multitypeProgenyProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (offspring : ι → PMF (ι → ℕ)) (i₀ : ι) (n : ι → ℕ) : ℝ :=
  (multitypeProgenyMeasure offspring).real
    {ω | IsMultitypeExtinct i₀ ω ∧ multitypeFiniteProgeny i₀ ω = n}

/-- Definitional unfolding of `ProbabilityTheory.multitypeProgenyProb`. -/
theorem multitypeProgenyProb_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (offspring : ι → PMF (ι → ℕ)) (i₀ : ι) (n : ι → ℕ) :
    multitypeProgenyProb offspring i₀ n =
      (multitypeProgenyMeasure offspring).real
        {ω | IsMultitypeExtinct i₀ ω ∧ multitypeFiniteProgeny i₀ ω = n} := rfl

/-- Extinction probability starting from a single ancestor of type `i₀`. -/
@[expose]
noncomputable def multitypeExtinctionProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (offspring : ι → PMF (ι → ℕ)) (i₀ : ι) : ℝ :=
  (multitypeProgenyMeasure offspring).real {ω | IsMultitypeExtinct i₀ ω}

/-- Definitional unfolding of `ProbabilityTheory.multitypeExtinctionProb`. -/
theorem multitypeExtinctionProb_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (offspring : ι → PMF (ι → ℕ)) (i₀ : ι) :
    multitypeExtinctionProb offspring i₀ =
      (multitypeProgenyMeasure offspring).real {ω | IsMultitypeExtinct i₀ ω} := rfl

private lemma multitypeProgenyProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (offspring : ι → PMF (ι → ℕ)) (i₀ : ι) (n : ι → ℕ) :
    0 ≤ multitypeProgenyProb offspring i₀ n :=
  measureReal_nonneg

private lemma multitypeExtinctionProb_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (offspring : ι → PMF (ι → ℕ)) (i₀ : ι) :
    multitypeExtinctionProb offspring i₀ ≤ 1 :=
  measureReal_le_one

private lemma summable_multitypeProgenyProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (offspring : ι → PMF (ι → ℕ)) (i₀ : ι) :
    Summable (fun n : ι → ℕ ↦ multitypeProgenyProb offspring i₀ n) := by
  let μ := multitypeProgenyMeasure offspring
  let A : (ι → ℕ) → Set (MultitypeProgenySample ι) :=
    fun n ↦ {ω | IsMultitypeExtinct i₀ ω ∧ multitypeFiniteProgeny i₀ ω = n}
  have hdisj : Pairwise (onFun Disjoint A) := fun m n hmn ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hmn (h1.2.symm.trans h2.2)
  have hunion : {ω | IsMultitypeExtinct i₀ ω} = ⋃ n : ι → ℕ, A n := by
    ext ω
    simp [A]
  have hm : ∀ n, MeasurableSet (A n) :=
    measurableSet_isMultitypeExtinct_and_finiteProgeny i₀
  have hmeas_union : μ {ω | IsMultitypeExtinct i₀ ω} = ∑' n : ι → ℕ, μ (A n) := by
    rw [hunion, measure_iUnion hdisj hm]
  have hsum_top : ∑' n : ι → ℕ, μ (A n) ≠ ⊤ := hmeas_union ▸ measure_ne_top μ _
  simpa [multitypeProgenyProb_def, measureReal_def] using ENNReal.summable_toReal hsum_top

/-- The total progeny probabilities sum over `n : ι → ℕ` to the extinction probability. -/
theorem tsum_multitypeProgenyProb_eq_extinctionProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (offspring : ι → PMF (ι → ℕ)) (i₀ : ι) :
    ∑' n : ι → ℕ, multitypeProgenyProb offspring i₀ n = multitypeExtinctionProb offspring i₀ := by
  let μ := multitypeProgenyMeasure offspring
  let A : (ι → ℕ) → Set (MultitypeProgenySample ι) :=
    fun n ↦ {ω | IsMultitypeExtinct i₀ ω ∧ multitypeFiniteProgeny i₀ ω = n}
  have hdisj : Pairwise (onFun Disjoint A) := fun m n hmn ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hmn (h1.2.symm.trans h2.2)
  have hunion : {ω | IsMultitypeExtinct i₀ ω} = ⋃ n : ι → ℕ, A n := by
    ext ω
    simp [A]
  have hm : ∀ n, MeasurableSet (A n) :=
    measurableSet_isMultitypeExtinct_and_finiteProgeny i₀
  have hmeas_union : μ {ω | IsMultitypeExtinct i₀ ω} = ∑' n : ι → ℕ, μ (A n) := by
    rw [hunion, measure_iUnion hdisj hm]
  have hne_top : ∀ n : ι → ℕ, μ (A n) ≠ ⊤ := fun n ↦ measure_ne_top μ (A n)
  rw [multitypeExtinctionProb_def, measureReal_def, hmeas_union, ENNReal.tsum_toReal_eq hne_top]
  rfl

end TotalProgeny

/-! ### 3. Multivariate probability generating functions and Good's functional equation -/

section GeneratingFunctions

/-- Multivariate probability generating function of the offspring distribution `offspring i`. -/
@[expose]
noncomputable def multitypeOffspringPGF {ι : Type*} [Fintype ι]
    (offspring : ι → PMF (ι → ℕ)) (i : ι) (s : ι → ℝ) : ℝ :=
  ∑' y : ι → ℕ, (offspring i y).toReal * ∏ j : ι, s j ^ y j

/-- Definitional unfolding of `ProbabilityTheory.multitypeOffspringPGF`. -/
theorem multitypeOffspringPGF_def {ι : Type*} [Fintype ι]
    (offspring : ι → PMF (ι → ℕ)) (i : ι) (s : ι → ℝ) :
    multitypeOffspringPGF offspring i s =
      ∑' y : ι → ℕ, (offspring i y).toReal * ∏ j : ι, s j ^ y j := rfl

/-- Multivariate probability generating function of the total progeny vector starting from one
ancestor of type `i₀`, restricted to the extinction event. -/
@[expose]
noncomputable def multitypeProgenyPGF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (offspring : ι → PMF (ι → ℕ)) (i₀ : ι) (s : ι → ℝ) : ℝ :=
  ∑' n : ι → ℕ, multitypeProgenyProb offspring i₀ n * ∏ j : ι, s j ^ n j

/-- Definitional unfolding of `ProbabilityTheory.multitypeProgenyPGF`. -/
theorem multitypeProgenyPGF_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (offspring : ι → PMF (ι → ℕ)) (i₀ : ι) (s : ι → ℝ) :
    multitypeProgenyPGF offspring i₀ s =
      ∑' n : ι → ℕ, multitypeProgenyProb offspring i₀ n * ∏ j : ι, s j ^ n j := rfl

/-- Evaluating the total progeny PGF at `s = 1` recovers the extinction probability. -/
theorem multitypeProgenyPGF_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (offspring : ι → PMF (ι → ℕ)) (i₀ : ι) :
    multitypeProgenyPGF offspring i₀ (fun _ ↦ 1) = multitypeExtinctionProb offspring i₀ := by
  simp [multitypeProgenyPGF_def, tsum_multitypeProgenyProb_eq_extinctionProb]

/-- Summability of the total progeny PGF series whenever `|s j| ≤ 1` for all `j : ι`. -/
theorem summable_multitypeProgenyPGF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (offspring : ι → PMF (ι → ℕ)) (i₀ : ι) {s : ι → ℝ} (hs : ∀ j, |s j| ≤ 1) :
    Summable (fun n : ι → ℕ ↦ multitypeProgenyProb offspring i₀ n * ∏ j : ι, s j ^ n j) := by
  refine Summable.of_norm_bounded (summable_multitypeProgenyProb offspring i₀) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (multitypeProgenyProb_nonneg offspring i₀ n),
    Finset.abs_prod]
  refine mul_le_of_le_one_right (multitypeProgenyProb_nonneg offspring i₀ n) ?_
  refine Finset.prod_le_one₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg (s j)) (hs j)

private noncomputable def finiteHorizonPGF {ι : Type*} [Fintype ι]
    (offspring : ι → PMF (ι → ℕ)) (N : ℕ) (z₀ : ι → ℕ) (s : ι → ℝ) : ℝ :=
  ∫ ω in {ω : MultitypeProgenySample ι | multitypeGenVecFrom z₀ N ω = 0},
    ∏ j : ι, s j ^ (∑ n ∈ Finset.range N, multitypeGenVecFrom z₀ n ω j)
      ∂multitypeProgenyMeasure offspring

private lemma finiteHorizonPGF_eq_integral {ι : Type*} [Fintype ι]
    (offspring : ι → PMF (ι → ℕ)) (N : ℕ) (z₀ : ι → ℕ) (s : ι → ℝ) :
    finiteHorizonPGF offspring N z₀ s =
      ∫ ω, (if multitypeGenVecFrom z₀ N ω = 0 then
        ∏ j : ι, s j ^ (∑ n ∈ Finset.range N, multitypeGenVecFrom z₀ n ω j) else 0)
        ∂multitypeProgenyMeasure offspring := by
  rw [finiteHorizonPGF]
  change ∫ ω in (multitypeGenVecFrom z₀ N ⁻¹' {0}), _ ∂multitypeProgenyMeasure offspring = _
  rw [← integral_indicator ((measurable_multitypeGenVecFrom z₀ N) (measurableSet_singleton 0))]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  by_cases h : multitypeGenVecFrom z₀ N ω = 0 <;> simp [h]

private lemma finiteHorizonPGF_zero_horizon {ι : Type*} [Fintype ι]
    (offspring : ι → PMF (ι → ℕ)) (z₀ : ι → ℕ) (s : ι → ℝ) :
    finiteHorizonPGF offspring 0 z₀ s = if z₀ = 0 then 1 else 0 := by
  rw [finiteHorizonPGF_eq_integral]
  by_cases hz : z₀ = 0 <;> simp [hz]

private lemma finiteHorizonPGF_nonneg_and_le_one {ι : Type*} [Fintype ι]
    (offspring : ι → PMF (ι → ℕ)) (N : ℕ) (z₀ : ι → ℕ) {s : ι → ℝ}
    (hs : ∀ j, s j ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ finiteHorizonPGF offspring N z₀ s ∧ finiteHorizonPGF offspring N z₀ s ≤ 1 := by
  rw [finiteHorizonPGF_eq_integral]
  let f : MultitypeProgenySample ι → ℝ := fun ω ↦
    if multitypeGenVecFrom z₀ N ω = 0 then
      ∏ j : ι, s j ^ (∑ n ∈ Finset.range N, multitypeGenVecFrom z₀ n ω j) else 0
  have hf_nonneg : ∀ ω, 0 ≤ f ω := fun ω ↦ by
    dsimp only [f]
    split_ifs
    · exact Finset.prod_nonneg fun j _ ↦ pow_nonneg (hs j).1 _
    · exact le_rfl
  have hf_le_one : ∀ ω, f ω ≤ 1 := fun ω ↦ by
    dsimp only [f]
    split_ifs
    · exact Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (hs j).1 _) fun j _ ↦
        pow_le_one₀ (hs j).1 (hs j).2
    · exact zero_le_one
  have hf_meas : Measurable f := by
    refine Measurable.ite ((measurable_multitypeGenVecFrom z₀ N) (measurableSet_singleton 0))
      ?_ measurable_const
    exact Finset.measurable_prod _ fun j _ ↦
      (Finset.measurable_sum _ fun n _ ↦ (measurable_pi_apply j).comp
        (measurable_multitypeGenVecFrom z₀ n)).const_pow (s j)
  have hf_int : Integrable f (multitypeProgenyMeasure offspring) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hf_nonneg ω)]
      exact hf_le_one ω)
  refine ⟨integral_nonneg hf_nonneg, ?_⟩
  calc ∫ ω, f ω ∂multitypeProgenyMeasure offspring
      ≤ ∫ _ : MultitypeProgenySample ι, (1 : ℝ) ∂multitypeProgenyMeasure offspring :=
        integral_mono hf_int (integrable_const 1) hf_le_one
    _ = 1 := by simp

private def shiftGen {ι : Type*} (ω : MultitypeProgenySample ι) : MultitypeProgenySample ι :=
  fun u ↦ ω (u.1 + 1, u.2.1, u.2.2)

private lemma multitypeGenVecFrom_add_one {ι : Type*} [Fintype ι] (z₀ : ι → ℕ) (m : ℕ)
    (ω : MultitypeProgenySample ι) :
    multitypeGenVecFrom z₀ (m + 1) ω =
      multitypeGenVecFrom (multitypeGenVecFrom z₀ 1 ω) m (shiftGen ω) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [multitypeGenVecFrom_succ, ih, multitypeGenVecFrom_succ]
    rfl

private lemma indepFun_genVecOne_shiftGen {ι : Type*} [Fintype ι]
    (offspring : ι → PMF (ι → ℕ)) (z₀ : ι → ℕ) :
    IndepFun (multitypeGenVecFrom z₀ 1) shiftGen (multitypeProgenyMeasure offspring) := by
  let P : ℕ × ι × ℕ → Measure (ι → ℕ) := fun u ↦ (offspring u.2.1).toMeasure
  let α : Bool → Type _
    | true => ι × ℕ
    | false => ℕ × ι × ℕ
  let ψ : ∀ b : Bool, α b → ℕ × ι × ℕ := fun b ↦
    match b with
    | true => fun x ↦ (0, x.1, x.2)
    | false => fun x ↦ (x.1 + 1, x.2.1, x.2.2)
  have hψ_inj : ∀ b, Function.Injective (ψ b) := by
    intro b a₁ a₂ h
    cases b with
    | true =>
      rcases a₁ with ⟨i₁, r₁⟩
      rcases a₂ with ⟨i₂, r₂⟩
      simp only [ψ, Prod.mk.injEq, true_and] at h
      exact Prod.ext h.1 h.2
    | false =>
      rcases a₁ with ⟨t₁, i₁, r₁⟩
      rcases a₂ with ⟨t₂, i₂, r₂⟩
      simp only [ψ, Prod.mk.injEq] at h
      exact Prod.ext (Nat.succ.inj h.1) (Prod.ext h.2.1 h.2.2)
  have hψ_disj : Pairwise fun b₁ b₂ ↦ Disjoint (Set.range (ψ b₁)) (Set.range (ψ b₂)) := by
    intro b₁ b₂ hne
    rw [Set.disjoint_left]
    rintro u ⟨a₁, rfl⟩ ⟨a₂, ha₂⟩
    cases b₁ <;> cases b₂
    · exact hne rfl
    · rcases a₁ with ⟨t₁, i₁, r₁⟩
      rcases a₂ with ⟨i₂, r₂⟩
      simp [ψ] at ha₂
    · rcases a₁ with ⟨i₁, r₁⟩
      rcases a₂ with ⟨t₂, i₂, r₂⟩
      simp [ψ] at ha₂
    · exact hne rfl
  have hind := (iIndepFun_infinitePi_comp_of_pairwiseDisjoint P ψ hψ_inj hψ_disj).indepFun
    (show true ≠ false by decide)
  rw [← multitypeProgenyMeasure_def] at hind
  let g₁ : (ι × ℕ → (ι → ℕ)) → (ι → ℕ) :=
    fun f ↦ ∑ i : ι, ∑ r ∈ Finset.range (z₀ i), f (i, r)
  have hg₁ : Measurable g₁ :=
    Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun r _ ↦ measurable_pi_apply (i, r)
  have hcomp₁ : multitypeGenVecFrom z₀ 1 = g₁ ∘ (fun x (a : ι × ℕ) ↦ x (ψ true a)) := by
    ext ω j
    simp [g₁, ψ, multitypeGenVecFrom_succ]
  have hcomp₂ : shiftGen = (id : MultitypeProgenySample ι → MultitypeProgenySample ι) ∘
      (fun x (a : ℕ × ι × ℕ) ↦ x (ψ false a)) := rfl
  rw [hcomp₁, hcomp₂]
  exact hind.comp hg₁ measurable_id

private lemma map_shiftGen_eq {ι : Type*} (offspring : ι → PMF (ι → ℕ)) :
    (multitypeProgenyMeasure offspring).map shiftGen = multitypeProgenyMeasure offspring := by
  rw [multitypeProgenyMeasure_def]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun u : ℕ × ι × ℕ ↦ (offspring u.2.1).toMeasure)
    (f := fun u : ℕ × ι × ℕ ↦ (u.1 + 1, u.2.1, u.2.2))
    fun ⟨t₁, i₁, r₁⟩ ⟨t₂, i₂, r₂⟩ h ↦ by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Nat.succ.inj h.1) (Prod.ext h.2.1 h.2.2)

private lemma measurable_uncurry_of_countable {α Ω E : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace Ω] [MeasurableSpace E]
    {Φ : α → Ω → E} (hΦ : ∀ a, Measurable (Φ a)) :
    Measurable (fun p : α × Ω ↦ Φ p.1 p.2) := by
  intro B hB
  rw [show (fun p : α × Ω ↦ Φ p.1 p.2) ⁻¹' B = ⋃ a : α, ({a} : Set α) ×ˢ (Φ a ⁻¹' B) by
    ext ⟨a, ω⟩
    simp]
  exact MeasurableSet.iUnion fun a ↦
    (measurableSet_singleton a).prod (hΦ a hB)

private lemma finiteHorizonPGF_succ {ι : Type*} [Fintype ι]
    (offspring : ι → PMF (ι → ℕ)) (N : ℕ) (z₀ : ι → ℕ) {s : ι → ℝ}
    (hs : ∀ j, s j ∈ Set.Icc (0 : ℝ) 1) :
    finiteHorizonPGF offspring (N + 1) z₀ s =
      (∏ j : ι, s j ^ z₀ j) *
        ∫ y, finiteHorizonPGF offspring N y s
          ∂((multitypeProgenyMeasure offspring).map (multitypeGenVecFrom z₀ 1)) := by
  let μ := multitypeProgenyMeasure offspring
  let Z₁ : MultitypeProgenySample ι → (ι → ℕ) := multitypeGenVecFrom z₀ 1
  let Φ : (ι → ℕ) → MultitypeProgenySample ι → ℝ := fun y ω' ↦
    if multitypeGenVecFrom y N ω' = 0 then
      ∏ j : ι, s j ^ (∑ m ∈ Finset.range N, multitypeGenVecFrom y m ω' j) else 0
  have hΦ_meas : ∀ y, Measurable (Φ y) := fun y ↦
    Measurable.ite ((measurable_multitypeGenVecFrom y N) (measurableSet_singleton 0))
      (Finset.measurable_prod _ fun j _ ↦
        (Finset.measurable_sum _ fun m _ ↦ (measurable_pi_apply j).comp
          (measurable_multitypeGenVecFrom y m)).const_pow (s j))
      measurable_const
  have hΦ_bdd : ∀ y ω', ‖Φ y ω'‖ ≤ 1 := fun y ω' ↦ by
    dsimp only [Φ]
    split_ifs
    · rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hs j).1 _)]
      exact Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (hs j).1 _) fun j _ ↦
        pow_le_one₀ (hs j).1 (hs j).2
    · simp
  have h_eq : ∀ ω, (if multitypeGenVecFrom z₀ (N + 1) ω = 0 then
      ∏ j : ι, s j ^ (∑ n ∈ Finset.range (N + 1), multitypeGenVecFrom z₀ n ω j) else 0) =
      (∏ j : ι, s j ^ z₀ j) * Φ (Z₁ ω) (shiftGen ω) := fun ω ↦ by
    have hgen : multitypeGenVecFrom z₀ (N + 1) ω = multitypeGenVecFrom (Z₁ ω) N (shiftGen ω) :=
      multitypeGenVecFrom_add_one z₀ N ω
    have hexp : ∀ j : ι, ∑ n ∈ Finset.range (N + 1), multitypeGenVecFrom z₀ n ω j =
        z₀ j + ∑ m ∈ Finset.range N, multitypeGenVecFrom (Z₁ ω) m (shiftGen ω) j := fun j ↦ by
      rw [Finset.sum_range_succ', multitypeGenVecFrom_zero, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun m _ ↦ congrFun (multitypeGenVecFrom_add_one z₀ m ω) j
    dsimp only [Φ]
    rw [hgen]
    split_ifs
    · simp_rw [hexp, pow_add, Finset.prod_mul_distrib]
    · simp
  rw [finiteHorizonPGF_eq_integral]
  simp_rw [h_eq, integral_const_mul]
  congr 1
  have hZ₁_meas : Measurable Z₁ := measurable_multitypeGenVecFrom z₀ 1
  have hshift_meas : Measurable (shiftGen (ι := ι)) :=
    measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (u.1 + 1, u.2.1, u.2.2)
  have hind := indepFun_genVecOne_shiftGen offspring z₀
  have hprod_map : μ.map (fun ω ↦ (Z₁ ω, shiftGen ω)) = (μ.map Z₁).prod μ := by
    dsimp only [μ, Z₁]
    rw [hind.map_prod_eq_prod_map_map hZ₁_meas.aemeasurable hshift_meas.aemeasurable,
      map_shiftGen_eq]
  have huncurry_meas : Measurable (fun p : (ι → ℕ) × MultitypeProgenySample ι ↦ Φ p.1 p.2) :=
    measurable_uncurry_of_countable hΦ_meas
  have hint_prod : Integrable (fun p : (ι → ℕ) × MultitypeProgenySample ι ↦ Φ p.1 p.2)
      ((μ.map Z₁).prod μ) :=
    Integrable.of_bound huncurry_meas.aestronglyMeasurable 1
      (ae_of_all _ fun ⟨y, ω'⟩ ↦ hΦ_bdd y ω')
  change ∫ ω, Φ (Z₁ ω) (shiftGen ω) ∂μ = ∫ y, finiteHorizonPGF offspring N y s ∂(μ.map Z₁)
  calc ∫ ω, Φ (Z₁ ω) (shiftGen ω) ∂μ
      = ∫ p, Φ p.1 p.2 ∂(μ.map (fun ω ↦ (Z₁ ω, shiftGen ω))) :=
        (integral_map (hZ₁_meas.prodMk hshift_meas).aemeasurable
          huncurry_meas.aestronglyMeasurable).symm
    _ = ∫ p, Φ p.1 p.2 ∂((μ.map Z₁).prod μ) := by rw [hprod_map]
    _ = ∫ y, (∫ ω', Φ y ω' ∂μ) ∂(μ.map Z₁) := integral_prod _ hint_prod
    _ = ∫ y, finiteHorizonPGF offspring N y s ∂(μ.map Z₁) := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        exact (finiteHorizonPGF_eq_integral offspring N y s).symm

private lemma indepFun_genVecOne_add {ι : Type*} [Fintype ι]
    (offspring : ι → PMF (ι → ℕ)) (z₁ z₂ : ι → ℕ) :
    let μ := multitypeProgenyMeasure offspring
    let U : MultitypeProgenySample ι → (ι → ℕ) := multitypeGenVecFrom z₁ 1
    let V : MultitypeProgenySample ι → (ι → ℕ) :=
      fun ω ↦ ∑ i : ι, ∑ r ∈ Finset.range (z₂ i), ω (0, i, z₁ i + r)
    IndepFun U V μ ∧ μ.map V = μ.map (multitypeGenVecFrom z₂ 1) := by
  intro μ U V
  let P : ℕ × ι × ℕ → Measure (ι → ℕ) := fun u ↦ (offspring u.2.1).toMeasure
  let α : Bool → Type _
    | true => Σ i : ι, Fin (z₁ i)
    | false => ℕ × ι × ℕ
  let ψ : ∀ b : Bool, α b → ℕ × ι × ℕ := fun b ↦
    match b with
    | true => fun x ↦ (0, x.1, x.2.val)
    | false => fun x ↦ if x.1 = 0 then (0, x.2.1, z₁ x.2.1 + x.2.2) else x
  have hψ_inj : ∀ b, Function.Injective (ψ b) := by
    intro b a₁ a₂ h
    cases b with
    | true =>
      rcases a₁ with ⟨i₁, r₁⟩
      rcases a₂ with ⟨i₂, r₂⟩
      simp only [ψ, Prod.mk.injEq, true_and] at h
      rcases h with ⟨rfl, hr⟩
      exact congrArg (Sigma.mk i₁) (Fin.ext hr)
    | false =>
      rcases a₁ with ⟨t₁, i₁, r₁⟩
      rcases a₂ with ⟨t₂, i₂, r₂⟩
      rcases eq_or_ne t₁ 0 with rfl | ht₁ <;> rcases eq_or_ne t₂ 0 with rfl | ht₂
      · simp only [ψ, ↓reduceIte, Prod.mk.injEq, true_and] at h
        rcases h with ⟨rfl, hr⟩
        exact Prod.ext rfl (Prod.ext rfl (Nat.add_left_cancel hr))
      · simp only [ψ, ht₂, ↓reduceIte, Prod.mk.injEq] at h
        exact False.elim (ht₂ h.1.symm)
      · simp only [ψ, ht₁, ↓reduceIte, Prod.mk.injEq] at h
        exact False.elim h.1
      · simp only [ψ, ht₁, ↓reduceIte, ht₂, Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  have hψ_disj : Pairwise fun b₁ b₂ ↦ Disjoint (Set.range (ψ b₁)) (Set.range (ψ b₂)) := by
    intro b₁ b₂ hne
    rw [Set.disjoint_left]
    rintro u ⟨a₁, rfl⟩ ⟨a₂, ha₂⟩
    match b₁, b₂ with
    | true, true => exact hne rfl
    | false, false => exact hne rfl
    | true, false =>
      rcases a₁ with ⟨i₁, r₁⟩
      rcases a₂ with ⟨t₂, i₂, r₂⟩
      rcases eq_or_ne t₂ 0 with rfl | ht₂
      · simp only [ψ, ↓reduceIte, Prod.mk.injEq, true_and] at ha₂
        rcases ha₂ with ⟨rfl, hr⟩
        omega
      · simp only [ψ, ht₂, ↓reduceIte, Prod.mk.injEq] at ha₂
        exact False.elim ha₂.1
    | false, true =>
      rcases a₁ with ⟨t₁, i₁, r₁⟩
      rcases a₂ with ⟨i₂, r₂⟩
      rcases eq_or_ne t₁ 0 with rfl | ht₁
      · simp only [ψ, ↓reduceIte, Prod.mk.injEq, true_and] at ha₂
        rcases ha₂ with ⟨rfl, hr⟩
        omega
      · simp only [ψ, ht₁, ↓reduceIte, Prod.mk.injEq] at ha₂
        exact False.elim (ht₁ ha₂.1.symm)
  have hind := (iIndepFun_infinitePi_comp_of_pairwiseDisjoint P ψ hψ_inj hψ_disj).indepFun
    (show true ≠ false by decide)
  rw [← multitypeProgenyMeasure_def] at hind
  let g₁ : ((Σ i : ι, Fin (z₁ i)) → (ι → ℕ)) → (ι → ℕ) :=
    fun f ↦ ∑ i : ι, ∑ r : Fin (z₁ i), f ⟨i, r⟩
  let g₂ : MultitypeProgenySample ι → (ι → ℕ) := multitypeGenVecFrom z₂ 1
  have hg₁ : Measurable g₁ :=
    Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun r _ ↦
      measurable_pi_apply (⟨i, r⟩ : Σ i : ι, Fin (z₁ i))
  have hg₂ : Measurable g₂ := measurable_multitypeGenVecFrom z₂ 1
  have hU : U = g₁ ∘ (fun x (a : Σ i : ι, Fin (z₁ i)) ↦ x (ψ true a)) := by
    ext ω j
    simp only [U, Function.comp_apply, g₁, ψ, Finset.sum_apply, multitypeGenVecFrom_succ,
      multitypeGenVecFrom_zero]
    congr 1 with i
    rw [← Fin.sum_univ_eq_sum_range (fun r ↦ ω (0, i, r) j) (z₁ i)]
  have hV : V = g₂ ∘ (fun x (a : ℕ × ι × ℕ) ↦ x (ψ false a)) := by
    ext ω j
    simp [V, g₂, ψ, multitypeGenVecFrom_succ]
  refine ⟨?_, ?_⟩
  · rw [hU, hV]
    exact hind.comp hg₁ hg₂
  · have hshift : μ.map (fun x (a : ℕ × ι × ℕ) ↦ x (ψ false a)) = μ := by
      dsimp only [μ]
      rw [multitypeProgenyMeasure_def, Measure.map_infinitePi_infinitePi_of_inj
        (P := fun u : ℕ × ι × ℕ ↦ (offspring u.2.1).toMeasure) (f := ψ false) (hψ_inj false)]
      congr 1
      ext ⟨t, i, r⟩
      by_cases ht : t = 0 <;> simp [ψ, ht]
    rw [hV, ← Measure.map_map hg₂ (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (ψ false a)),
      hshift]

private lemma finiteHorizonPGF_add {ι : Type*} [Fintype ι]
    (offspring : ι → PMF (ι → ℕ)) (N : ℕ) (z₁ z₂ : ι → ℕ) {s : ι → ℝ}
    (hs : ∀ j, s j ∈ Set.Icc (0 : ℝ) 1) :
    finiteHorizonPGF offspring N (z₁ + z₂) s =
      finiteHorizonPGF offspring N z₁ s * finiteHorizonPGF offspring N z₂ s := by
  induction N generalizing z₁ z₂ with
  | zero =>
    rw [finiteHorizonPGF_zero_horizon, finiteHorizonPGF_zero_horizon,
      finiteHorizonPGF_zero_horizon]
    by_cases h1 : z₁ = 0 <;> by_cases h2 : z₂ = 0
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · have h12 : z₁ + z₂ ≠ 0 := fun h ↦ h1 (by ext i; have := congrFun h i; simp_all)
      simp [h1, h2, h12]
  | succ N ih =>
    let μ := multitypeProgenyMeasure offspring
    let U : MultitypeProgenySample ι → (ι → ℕ) := multitypeGenVecFrom z₁ 1
    let V : MultitypeProgenySample ι → (ι → ℕ) :=
      fun ω ↦ ∑ i : ι, ∑ r ∈ Finset.range (z₂ i), ω (0, i, z₁ i + r)
    obtain ⟨hUV, hmapV⟩ := indepFun_genVecOne_add offspring z₁ z₂
    have hZ_eq : multitypeGenVecFrom (z₁ + z₂) 1 = fun ω ↦ U ω + V ω := by
      ext ω j
      simp only [multitypeGenVecFrom_succ, multitypeGenVecFrom_zero, Pi.add_apply, U, V,
        Finset.sum_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_range_add]
    have hU_meas : Measurable U := measurable_multitypeGenVecFrom z₁ 1
    have hV_meas : Measurable V :=
      Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun r _ ↦
        measurable_pi_apply (0, i, z₁ i + r)
    have hUV_meas : Measurable (fun ω ↦ U ω + V ω) := hU_meas.add hV_meas
    have hF_meas : Measurable (fun y : ι → ℕ ↦ finiteHorizonPGF offspring N y s) :=
      .of_discrete
    have hF_bdd : ∀ y : ι → ℕ, ‖finiteHorizonPGF offspring N y s‖ ≤ 1 := fun y ↦ by
      obtain ⟨h0, h1⟩ := finiteHorizonPGF_nonneg_and_le_one offspring N y hs
      rw [Real.norm_of_nonneg h0]
      exact h1
    have hintU : Integrable (fun ω ↦ finiteHorizonPGF offspring N (U ω) s) μ :=
      Integrable.of_bound (hF_meas.comp hU_meas).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ hF_bdd (U ω))
    have hintV : Integrable (fun ω ↦ finiteHorizonPGF offspring N (V ω) s) μ :=
      Integrable.of_bound (hF_meas.comp hV_meas).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ hF_bdd (V ω))
    have hind_comp : IndepFun (fun ω ↦ finiteHorizonPGF offspring N (U ω) s)
        (fun ω ↦ finiteHorizonPGF offspring N (V ω) s) μ :=
      hUV.comp hF_meas hF_meas
    have hint_eq : ∫ y, finiteHorizonPGF offspring N y s
          ∂(μ.map (multitypeGenVecFrom (z₁ + z₂) 1)) =
        (∫ y, finiteHorizonPGF offspring N y s ∂(μ.map (multitypeGenVecFrom z₁ 1))) *
          (∫ y, finiteHorizonPGF offspring N y s ∂(μ.map (multitypeGenVecFrom z₂ 1))) := by
      rw [hZ_eq, integral_map hUV_meas.aemeasurable hF_meas.aestronglyMeasurable]
      simp_rw [ih]
      change ∫ ω, ((fun ω' ↦ finiteHorizonPGF offspring N (U ω') s) *
        (fun ω' ↦ finiteHorizonPGF offspring N (V ω') s)) ω ∂μ = _
      rw [hind_comp.integral_mul_eq_mul_integral hintU.aestronglyMeasurable
        hintV.aestronglyMeasurable,
        ← integral_map hU_meas.aemeasurable hF_meas.aestronglyMeasurable,
        ← integral_map hV_meas.aemeasurable hF_meas.aestronglyMeasurable, hmapV]
    rw [finiteHorizonPGF_succ offspring N (z₁ + z₂) hs,
      finiteHorizonPGF_succ offspring N z₁ hs,
      finiteHorizonPGF_succ offspring N z₂ hs, hint_eq]
    have hpow : ∏ j : ι, s j ^ (z₁ + z₂) j =
        (∏ j : ι, s j ^ z₁ j) * (∏ j : ι, s j ^ z₂ j) := by
      simp_rw [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [hpow]
    ring

private lemma finiteHorizonPGF_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (offspring : ι → PMF (ι → ℕ)) (N : ℕ) (y : ι → ℕ) {s : ι → ℝ}
    (hs : ∀ j, s j ∈ Set.Icc (0 : ℝ) 1) :
    finiteHorizonPGF offspring N y s =
      ∏ l : ι, (finiteHorizonPGF offspring N (Pi.single l 1) s) ^ (y l) := by
  have hzero : finiteHorizonPGF offspring N 0 s = 1 := by
    rw [finiteHorizonPGF_eq_integral]
    simp [multitypeGenVecFrom_zero_init]
  have hy : y = ∑ l : ι, y l • Pi.single l 1 := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  nth_rw 1 [hy]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [hzero]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, finiteHorizonPGF_add offspring N _ _ hs, ih]
    congr 1
    induction y a with
    | zero => simpa using hzero
    | succ m ihm =>
      rw [add_smul, one_smul, finiteHorizonPGF_add offspring N _ _ hs, ihm, pow_succ]

private lemma finiteHorizonPGF_single_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (offspring : ι → PMF (ι → ℕ)) (N : ℕ) (k : ι) {s : ι → ℝ}
    (hs : ∀ j, s j ∈ Set.Icc (0 : ℝ) 1) :
    finiteHorizonPGF offspring (N + 1) (Pi.single k 1) s =
      s k * multitypeOffspringPGF offspring k
        (fun l ↦ finiteHorizonPGF offspring N (Pi.single l 1) s) := by
  have hmap : (multitypeProgenyMeasure offspring).map (multitypeGenVecFrom (Pi.single k 1) 1) =
      (offspring k).toMeasure := by
    have heval : multitypeGenVecFrom (Pi.single k 1) 1 = fun ω ↦ ω (0, k, 0) := by
      ext ω j
      simp only [multitypeGenVecFrom_succ, multitypeGenVecFrom_zero, Pi.single_apply,
        Finset.sum_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro x _ hx
        simp [hx]
      · simp
    rw [heval, multitypeProgenyMeasure_def]
    exact Measure.infinitePi_map_eval
      (fun u : ℕ × ι × ℕ ↦ (offspring u.2.1).toMeasure) (0, k, 0)
  rw [finiteHorizonPGF_succ offspring N (Pi.single k 1) hs, hmap]
  have hprod : ∏ j : ι, s j ^ (Pi.single k (1 : ℕ) j) = s k := by
    simp [Pi.single_apply]
  rw [hprod]
  congr 1
  have hint_bdd : Integrable (fun y ↦ finiteHorizonPGF offspring N y s) (offspring k).toMeasure :=
    Integrable.of_bound (.of_discrete) 1 (ae_of_all _ fun y ↦ by
      obtain ⟨h0, h1⟩ := finiteHorizonPGF_nonneg_and_le_one offspring N y hs
      rw [Real.norm_of_nonneg h0]
      exact h1)
  have hint : ∫ y, finiteHorizonPGF offspring N y s ∂(offspring k).toMeasure =
      ∑' y : ι → ℕ, (offspring k y).toReal * finiteHorizonPGF offspring N y s := by
    rw [integral_countable hint_bdd]
    refine tsum_congr fun y ↦ ?_
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), smul_eq_mul]
  rw [hint, multitypeOffspringPGF_def]
  refine tsum_congr fun y ↦ ?_
  rw [finiteHorizonPGF_eq_prod offspring N y hs]

private lemma tendsto_finiteHorizonPGF_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (offspring : ι → PMF (ι → ℕ)) (k : ι) {s : ι → ℝ} (hs : ∀ j, s j ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun N ↦ finiteHorizonPGF offspring N (Pi.single k 1) s) atTop
      (𝓝 (multitypeProgenyPGF offspring k s)) := by
  classical
  let μ := multitypeProgenyMeasure offspring
  let g : ℕ → MultitypeProgenySample ι → ℝ := fun N ω ↦
    if multitypeGenVec k N ω = 0 then
      ∏ j : ι, s j ^ (∑ n ∈ Finset.range N, multitypeGenVec k n ω j) else 0
  have hg_eq : ∀ N, finiteHorizonPGF offspring N (Pi.single k 1) s = ∫ ω, g N ω ∂μ := fun N ↦
    finiteHorizonPGF_eq_integral offspring N (Pi.single k 1) s
  have hg_meas : ∀ N, AEStronglyMeasurable (g N) μ := fun N ↦ by
    refine (Measurable.ite ((measurable_multitypeGenVec k N) (measurableSet_singleton 0))
      ?_ measurable_const).aestronglyMeasurable
    exact Finset.measurable_prod _ fun j _ ↦
      (Finset.measurable_sum _ fun n _ ↦ (measurable_pi_apply j).comp
        (measurable_multitypeGenVec k n)).const_pow (s j)
  have hg_bound : ∀ N, ∀ᵐ ω ∂μ, ‖g N ω‖ ≤ (1 : ℝ) := fun N ↦ ae_of_all _ fun ω ↦ by
    dsimp only [g]
    split_ifs
    · rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hs j).1 _)]
      exact Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (hs j).1 _) fun j _ ↦
        pow_le_one₀ (hs j).1 (hs j).2
    · simp
  let lim : MultitypeProgenySample ι → ℝ := fun ω ↦
    if IsMultitypeExtinct k ω then
      ∏ j : ι, s j ^ (multitypeFiniteProgeny k ω j) else 0
  have hg_lim : ∀ᵐ ω ∂μ, Tendsto (fun N ↦ g N ω) atTop (𝓝 (lim ω)) := ae_of_all _ fun ω ↦ by
    by_cases hext : IsMultitypeExtinct k ω
    · obtain ⟨N₀, hN₀⟩ := isMultitypeExtinct_iff_exists_genVec_eq_zero.mp hext
      have hev : ∀ᶠ N in atTop, g N ω = lim ω :=
        eventually_atTop.mpr ⟨N₀, fun N hN ↦ by
          have hzero : multitypeGenVec k N ω = 0 :=
            multitypeGenVecFrom_eq_zero_of_le (z₀ := Pi.single k 1) hN₀ hN
          simp only [g, lim, hzero, ↓reduceIte, hext]
          congr 1
          ext j
          rw [multitypeFiniteProgeny_eq_sum_range hzero j]⟩
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have hne : ∀ N, multitypeGenVec k N ω ≠ 0 := fun N hN ↦
        hext (isMultitypeExtinct_iff_exists_genVec_eq_zero.mpr ⟨N, hN⟩)
      have hev : ∀ N, g N ω = lim ω := fun N ↦ by simp [g, lim, hne N, hext]
      simp_rw [hev]
      exact tendsto_const_nhds
  have htend := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hg_meas
    (integrable_const 1) hg_bound hg_lim
  simp_rw [← hg_eq] at htend
  have hlim_eq : ∫ ω, lim ω ∂μ = multitypeProgenyPGF offspring k s := by
    let A : (ι → ℕ) → Set (MultitypeProgenySample ι) :=
      fun n ↦ {ω | IsMultitypeExtinct k ω ∧ multitypeFiniteProgeny k ω = n}
    have hmA : ∀ n, MeasurableSet (A n) :=
      measurableSet_isMultitypeExtinct_and_finiteProgeny k
    have hdisjA : Pairwise (onFun Disjoint A) := fun m n hmn ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hmn (h1.2.symm.trans h2.2)
    have hunionA : {ω | IsMultitypeExtinct k ω} = ⋃ n : ι → ℕ, A n := by
      ext ω
      simp [A]
    have hlim_ind : lim = {ω | IsMultitypeExtinct k ω}.indicator
        (fun ω ↦ ∏ j : ι, s j ^ (multitypeFiniteProgeny k ω j)) := by
      ext ω
      by_cases hext : IsMultitypeExtinct k ω <;> simp [lim, hext]
    have hint_on : IntegrableOn (fun ω ↦ ∏ j : ι, s j ^ (multitypeFiniteProgeny k ω j))
        (⋃ n : ι → ℕ, A n) μ := by
      rw [← hunionA]
      refine IntegrableOn.of_bound (measure_lt_top μ _) ?_ 1 (ae_of_all _ fun ω ↦ ?_)
      · exact (Finset.measurable_prod _ fun j _ ↦
          ((measurable_pi_apply j).comp (measurable_multitypeFiniteProgeny k)).const_pow
            (s j)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hs j).1 _)]
        exact Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (hs j).1 _) fun j _ ↦
          pow_le_one₀ (hs j).1 (hs j).2
    rw [hlim_ind, integral_indicator (measurableSet_isMultitypeExtinct k), hunionA,
      integral_iUnion hmA hdisjA hint_on, multitypeProgenyPGF_def]
    refine tsum_congr fun n ↦ ?_
    have hcongr : Set.EqOn (fun ω ↦ ∏ j : ι, s j ^ (multitypeFiniteProgeny k ω j))
        (fun _ ↦ ∏ j : ι, s j ^ (n j)) (A n) := fun ω ⟨_, hω⟩ ↦ by
      simp [hω]
    rw [setIntegral_congr_fun (hmA n) hcongr, setIntegral_const, smul_eq_mul,
      multitypeProgenyProb_def, measureReal_def]
  exact hlim_eq ▸ htend

/-- Good's implicit functional equation for the total progeny PGF: for every `k : ι` and
`s : ι → ℝ` with `s j ∈ [0, 1]`,
`multitypeProgenyPGF offspring k s =`
`s k * multitypeOffspringPGF offspring k (fun l ↦ multitypeProgenyPGF offspring l s)`. -/
theorem multitypeProgenyPGF_eq_mul_offspringPGF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (offspring : ι → PMF (ι → ℕ)) (k : ι) {s : ι → ℝ} (hs : ∀ j, s j ∈ Set.Icc (0 : ℝ) 1) :
    multitypeProgenyPGF offspring k s =
      s k * multitypeOffspringPGF offspring k (fun l ↦ multitypeProgenyPGF offspring l s) := by
  have h_lhs : Tendsto (fun N ↦ finiteHorizonPGF offspring (N + 1) (Pi.single k 1) s) atTop
      (𝓝 (multitypeProgenyPGF offspring k s)) :=
    (tendsto_finiteHorizonPGF_single offspring k hs).comp (tendsto_add_atTop_nat 1)
  have h_prod : ∀ y : ι → ℕ, Tendsto
      (fun N ↦ ∏ l : ι, (finiteHorizonPGF offspring N (Pi.single l 1) s) ^ (y l))
      atTop (𝓝 (∏ l : ι, (multitypeProgenyPGF offspring l s) ^ (y l))) := fun y ↦ by
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact ((tendsto_finiteHorizonPGF_single offspring a hs).pow (y a)).mul ih
  have h_term : ∀ y : ι → ℕ, Tendsto
      (fun N ↦ (offspring k y).toReal *
        ∏ l : ι, (finiteHorizonPGF offspring N (Pi.single l 1) s) ^ (y l))
      atTop (𝓝 ((offspring k y).toReal *
        ∏ l : ι, (multitypeProgenyPGF offspring l s) ^ (y l))) := fun y ↦
    tendsto_const_nhds.mul (h_prod y)
  have h_dom : Summable (fun y : ι → ℕ ↦ (offspring k y).toReal) :=
    ENNReal.summable_toReal (offspring k).tsum_coe_ne_top
  have h_bound : ∀ (N : ℕ) (y : ι → ℕ),
      ‖(offspring k y).toReal *
        ∏ l : ι, (finiteHorizonPGF offspring N (Pi.single l 1) s) ^ (y l)‖ ≤
      (offspring k y).toReal := fun N y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, Finset.abs_prod]
    refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
    refine Finset.prod_le_one₀ (fun l _ ↦ by positivity) fun l _ ↦ ?_
    obtain ⟨h0, h1⟩ := finiteHorizonPGF_nonneg_and_le_one offspring N (Pi.single l 1) hs
    rw [abs_pow, abs_of_nonneg h0]
    exact pow_le_one₀ h0 h1
  have h_pgf_mem : ∀ l, multitypeProgenyPGF offspring l s ∈ Set.Icc (0 : ℝ) 1 := fun l ↦
    ⟨ge_of_tendsto (tendsto_finiteHorizonPGF_single offspring l hs)
      (Eventually.of_forall fun N ↦ (finiteHorizonPGF_nonneg_and_le_one offspring N _ hs).1),
     le_of_tendsto (tendsto_finiteHorizonPGF_single offspring l hs)
      (Eventually.of_forall fun N ↦ (finiteHorizonPGF_nonneg_and_le_one offspring N _ hs).2)⟩
  let F : ℕ → (ι → ℕ) → ℝ := fun N y ↦
    (offspring k y).toReal * ∏ l : ι, (finiteHorizonPGF offspring N (Pi.single l 1) s) ^ (y l)
  let Flim : (ι → ℕ) → ℝ := fun y ↦
    (offspring k y).toReal * ∏ l : ι, (multitypeProgenyPGF offspring l s) ^ (y l)
  have h_int_dom : Integrable (fun y : ι → ℕ ↦ (offspring k y).toReal) Measure.count :=
    integrable_count_iff.mpr (by simpa [Real.norm_of_nonneg ENNReal.toReal_nonneg] using h_dom)
  have h_int_F : ∀ N, Integrable (F N) Measure.count := fun N ↦
    h_int_dom.mono' (.of_discrete) (ae_of_all _ (h_bound N))
  have h_int_lim : Integrable Flim Measure.count := by
    refine h_int_dom.mono' (.of_discrete) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, Finset.abs_prod]
    refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
    refine Finset.prod_le_one₀ (fun l _ ↦ by positivity) fun l _ ↦ ?_
    obtain ⟨h0, h1⟩ := h_pgf_mem l
    rw [abs_pow, abs_of_nonneg h0]
    exact pow_le_one₀ h0 h1
  have h_count_eq : ∀ (h : (ι → ℕ) → ℝ), Integrable h Measure.count →
      ∫ y, h y ∂Measure.count = ∑' y : ι → ℕ, h y := fun h hh ↦ by
    rw [integral_countable hh]
    refine tsum_congr fun y ↦ ?_
    rw [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  have h_tsum : Tendsto
      (fun N ↦ multitypeOffspringPGF offspring k
        (fun l ↦ finiteHorizonPGF offspring N (Pi.single l 1) s))
      atTop (𝓝 (multitypeOffspringPGF offspring k
        (fun l ↦ multitypeProgenyPGF offspring l s))) := by
    have h_int_tend := tendsto_integral_of_dominated_convergence
      (fun y : ι → ℕ ↦ (offspring k y).toReal)
      (fun N ↦ (h_int_F N).aestronglyMeasurable) h_int_dom
      (fun N ↦ ae_of_all _ (h_bound N)) (ae_of_all _ h_term)
    simp_rw [fun N ↦ h_count_eq (F N) (h_int_F N)] at h_int_tend
    rw [h_count_eq Flim h_int_lim] at h_int_tend
    exact h_int_tend
  have h_rhs : Tendsto (fun N ↦ finiteHorizonPGF offspring (N + 1) (Pi.single k 1) s) atTop
      (𝓝 (s k * multitypeOffspringPGF offspring k
        (fun l ↦ multitypeProgenyPGF offspring l s))) := by
    simp_rw [finiteHorizonPGF_single_succ offspring _ k hs]
    exact tendsto_const_nhds.mul h_tsum
  exact tendsto_nhds_unique h_lhs h_rhs

/-- Fixed-point characterization of multitype extinction probabilities:
`multitypeExtinctionProb offspring k =`
`multitypeOffspringPGF offspring k (multitypeExtinctionProb offspring)`. -/
theorem multitypeExtinctionProb_eq_offspringPGF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (offspring : ι → PMF (ι → ℕ)) (k : ι) :
    multitypeExtinctionProb offspring k =
      multitypeOffspringPGF offspring k (multitypeExtinctionProb offspring) := by
  have hs : ∀ j : ι, (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨zero_le_one, le_rfl⟩
  have h := multitypeProgenyPGF_eq_mul_offspringPGF offspring k hs
  simp only [multitypeProgenyPGF_one, one_mul] at h
  exact h

end GeneratingFunctions

/-! ### 4. Independent Poisson offspring specialization and Perron–Frobenius threshold -/

section PoissonThreshold

/-- Offspring PMF on `ι → ℕ` whose coordinates are independent Poisson distributions with rates
`rate i j : ℝ≥0`. -/
@[expose]
noncomputable def poissonOffspringPMF {ι : Type*} [Fintype ι]
    (rate : ι → ι → ℝ≥0) (i : ι) : PMF (ι → ℕ) :=
  (Measure.pi (fun j ↦ poissonMeasure (rate i j))).toPMF

/-- Definitional unfolding of `ProbabilityTheory.poissonOffspringPMF`. -/
theorem poissonOffspringPMF_def {ι : Type*} [Fintype ι]
    (rate : ι → ι → ℝ≥0) (i : ι) :
    poissonOffspringPMF rate i = (Measure.pi (fun j ↦ poissonMeasure (rate i j))).toPMF := rfl

/-- Pointwise mass formula for `ProbabilityTheory.poissonOffspringPMF`. -/
@[simp, grind =]
theorem poissonOffspringPMF_apply {ι : Type*} [Fintype ι]
    (rate : ι → ι → ℝ≥0) (i : ι) (y : ι → ℕ) :
    ((poissonOffspringPMF rate i) y).toReal =
      ∏ j : ι, Real.exp (-(rate i j : ℝ)) * (rate i j : ℝ) ^ (y j) / (y j)! := by
  rw [poissonOffspringPMF_def, Measure.toPMF_apply, ← Set.univ_pi_singleton,
    Measure.pi_pi (fun j ↦ poissonMeasure (rate i j)) (fun j ↦ ({y j} : Set ℕ)),
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity)]

private lemma hasSum_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (hf : ∀ j ∈ s, HasSum (f j) (a j)) (hfn : ∀ j ∈ s, Summable (fun k ↦ ‖f j k‖)) :
    HasSum (fun y : ↥s → ℕ ↦ ∏ j : ↥s, f j.val (y j)) (∏ j ∈ s, a j) ∧
      Summable (fun y : ↥s → ℕ ↦ ‖∏ j : ↥s, f j.val (y j)‖) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have huniq : (fun _ : ↥(∅ : Finset ι) → ℕ ↦ (1 : ℝ)) =
        fun y ↦ ∏ j : ↥(∅ : Finset ι), f j.val (y j) := by
      ext y
      simp
    rw [← huniq]
    exact ⟨hasSum_unique _, (hasSum_unique _).summable.norm⟩
  | @insert j₀ s hj₀ ih =>
    rw [Finset.prod_insert hj₀]
    have hf₀ := hf j₀ (Finset.mem_insert_self j₀ s)
    have hfn₀ := hfn j₀ (Finset.mem_insert_self j₀ s)
    obtain ⟨ih_sum, ih_norm⟩ := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hfn j (Finset.mem_insert_of_mem hj))
    let e : ℕ × (↥s → ℕ) ≃ (↥(insert j₀ s) → ℕ) :=
      { toFun := fun ⟨k, y⟩ j ↦ if h : j.val = j₀ then k else
          y ⟨j.val, (Finset.mem_insert.mp j.property).resolve_left h⟩
        invFun := fun y ↦ (y ⟨j₀, Finset.mem_insert_self j₀ s⟩,
          fun j ↦ y ⟨j.val, Finset.mem_insert_of_mem j.property⟩)
        left_inv := fun ⟨k, y⟩ ↦ by
          refine Prod.ext (by simp) ?_
          ext ⟨j, hj⟩
          have hne : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hj)
          simp [hne]
        right_inv := fun y ↦ by
          ext ⟨j, hj⟩
          by_cases h : j = j₀
          · subst h
            simp
          · simp [h] }
    have hprod : (fun p : ℕ × (↥s → ℕ) ↦ ∏ j : ↥(insert j₀ s), f j.val (e p j)) =
        fun p : ℕ × (↥s → ℕ) ↦ f j₀ p.1 * ∏ j : ↥s, f j.val (p.2 j) := by
      ext ⟨k, y⟩
      let eSub : Option ↥s ≃ ↥(insert j₀ s) :=
        { toFun := fun
            | none => ⟨j₀, Finset.mem_insert_self j₀ s⟩
            | some j => ⟨j.val, Finset.mem_insert_of_mem j.property⟩
          invFun := fun j ↦ if h : j.val = j₀ then none else
            some ⟨j.val, (Finset.mem_insert.mp j.property).resolve_left h⟩
          left_inv := fun
            | none => by simp
            | some ⟨j, hj⟩ => by
              have hne : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hj)
              simp [hne]
          right_inv := fun ⟨j, hj⟩ ↦ by
            by_cases h : j = j₀
            · subst h
              simp
            · simp [h] }
      rw [← Fintype.prod_equiv eSub (fun x : Option ↥s ↦ f (eSub x).val (e (k, y) (eSub x)))
        (fun j : ↥(insert j₀ s) ↦ f j.val (e (k, y) j)) (fun _ ↦ rfl), Fintype.prod_option]
      congr 1
      · simp [e, eSub]
      · refine Fintype.prod_congr _ _ fun ⟨j, hj⟩ ↦ ?_
        have hne : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hj)
        simp [e, eSub, hne]
    have hnorm_prod : Summable (fun p : ℕ × (↥s → ℕ) ↦ ‖f j₀ p.1 * ∏ j : ↥s, f j.val (p.2 j)‖) := by
      simp_rw [norm_mul]
      exact hfn₀.mul_of_nonneg ih_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine ⟨?_, ?_⟩
    · have h1 : HasSum (fun p : ℕ × (↥s → ℕ) ↦ ∏ j : ↥(insert j₀ s), f j.val (e p j))
          (a j₀ * ∏ x ∈ s, a x) := by
        rw [hprod]
        exact hf₀.mul ih_sum hnorm_prod.of_norm
      exact e.hasSum_iff.mp h1
    · have h2 : Summable (fun p : ℕ × (↥s → ℕ) ↦ ‖∏ j : ↥(insert j₀ s), f j.val (e p j)‖) := by
        simp_rw [congrFun hprod]
        exact hnorm_prod
      exact e.summable_iff.mp h2

/-- Multivariate probability generating function of `poissonOffspringPMF rate i` on all of
`ι → ℝ`. -/
theorem multitypeOffspringPGF_poissonOffspringPMF {ι : Type*} [Fintype ι]
    (rate : ι → ι → ℝ≥0) (i : ι) (s : ι → ℝ) :
    multitypeOffspringPGF (poissonOffspringPMF rate) i s =
      Real.exp (∑ j : ι, (rate i j : ℝ) * (s j - 1)) := by
  rw [multitypeOffspringPGF_def]
  let f : ι → ℕ → ℝ := fun j k ↦ Real.exp (-(rate i j : ℝ)) * (rate i j : ℝ) ^ k / k ! * s j ^ k
  have hterm : (fun y : ι → ℕ ↦ ((poissonOffspringPMF rate i) y).toReal * ∏ j : ι, s j ^ y j) =
      fun y : ι → ℕ ↦ ∏ j : ι, f j (y j) := by
    ext y
    rw [poissonOffspringPMF_apply, ← Finset.prod_mul_distrib]
  rw [hterm]
  have hf_sum : ∀ j : ι, HasSum (f j) (Real.exp ((rate i j : ℝ) * (s j - 1))) := fun j ↦ by
    simpa [f, mul_comm (s j - 1)] using
      TauCeti.Probability.hasSum_pow_poissonMeasure (rate i j) (s j)
  have hf_norm : ∀ j : ι, Summable (fun k ↦ ‖f j k‖) := fun j ↦ by
    have hnorm : (fun k ↦ ‖f j k‖) =
        fun k ↦ Real.exp (-(rate i j : ℝ)) * (rate i j : ℝ) ^ k / k ! * |s j| ^ k := by
      ext k
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
    rw [hnorm]
    exact (TauCeti.Probability.hasSum_pow_poissonMeasure (rate i j) |s j|).summable
  let e : (↥(Finset.univ : Finset ι) → ℕ) ≃ (ι → ℕ) :=
    { toFun := fun y j ↦ y ⟨j, Finset.mem_univ j⟩
      invFun := fun y j ↦ y j.val
      left_inv := fun y ↦ rfl
      right_inv := fun y ↦ rfl }
  have hhas := (hasSum_finset_prod Finset.univ f (fun j ↦ Real.exp ((rate i j : ℝ) * (s j - 1)))
    (fun j _ ↦ hf_sum j) (fun j _ ↦ hf_norm j)).1
  rw [Real.exp_sum, ← hhas.tsum_eq, ← e.tsum_eq]
  refine tsum_congr fun y ↦ ?_
  exact (Finset.prod_coe_sort Finset.univ (fun j ↦ f j (y ⟨j, Finset.mem_univ j⟩))).symm

private lemma exp_neg_le_one_sub_add_half_sq {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (x - 1 + Real.exp (-x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t + t ^ 2 / 2) (-1 + x) x := by
      simpa using ((hasDerivAt_const x 1).fun_sub (hasDerivAt_id x)).fun_add
        ((hasDerivAt_pow 2 x).div_const 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    convert h1.fun_sub h2 using 1
    ring
  have hg_mono : Monotone g := monotone_of_deriv_nonneg (fun x ↦ (hg_deriv x).differentiableAt)
    fun x ↦ by
      rw [(hg_deriv x).deriv]
      have := Real.add_one_le_exp (-x)
      linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hgy := hg_mono hy
  rw [hg0] at hgy
  dsimp only [g] at hgy
  linarith

/-- Supercritical Poisson multitype branching processes (`1 < perronRoot M`) have strictly
sub-unit extinction probability from every starting type `i : ι`. -/
theorem multitypeExtinctionProb_poissonOffspringPMF_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsIrreducible) (hsup : 1 < Matrix.perronRoot M)
    (i : ι) :
    multitypeExtinctionProb (poissonOffspringPMF (fun a b ↦ Real.toNNReal (M a b))) i < 1 := by
  let rate : ι → ι → ℝ≥0 := fun a b ↦ Real.toNNReal (M a b)
  let offspring := poissonOffspringPMF rate
  have hrate : ∀ a b : ι, (rate a b : ℝ) = M a b :=
    fun a b ↦ Real.coe_toNNReal (M a b) (hM.nonneg a b)
  obtain ⟨r, hr, v, hv, hMv⟩ := hM.exists_mulVec_eq_smul
  have hr_eq : Matrix.perronRoot M = r :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hM hr.le hv hMv
  rw [hr_eq] at hsup
  let vmax : ℝ := Finset.univ.sup' Finset.univ_nonempty v
  have hvmax_pos : 0 < vmax := by
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    exact lt_of_lt_of_le (hv j₀) (Finset.le_sup' v (Finset.mem_univ j₀))
  let ε : ℝ := min (1 / vmax) (2 * (r - 1) / (r ^ 2 * vmax))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  let s : ι → ℝ := fun j ↦ 1 - ε * v j
  have hs_le : ∀ j : ι, ε * v j ≤ 1 := fun j ↦ by
    calc ε * v j ≤ (1 / vmax) * vmax :=
        mul_le_mul (min_le_left _ _) (Finset.le_sup' v (Finset.mem_univ j))
          (hv j).le (by positivity)
      _ = 1 := one_div_mul_cancel hvmax_pos.ne'
  have hs_quad : ∀ j : ι, ε * v j ≤ 2 * (r - 1) / r ^ 2 := fun j ↦ by
    calc ε * v j ≤ (2 * (r - 1) / (r ^ 2 * vmax)) * vmax :=
        mul_le_mul (min_le_right _ _) (Finset.le_sup' v (Finset.mem_univ j)) (hv j).le
          (by positivity)
      _ = 2 * (r - 1) / r ^ 2 := by
        field_simp [hvmax_pos.ne', hr.ne']
  have hs_mem : ∀ j : ι, s j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨sub_nonneg.mpr (hs_le j), sub_le_self 1 (mul_pos hε_pos (hv j)).le⟩
  have hs_lt_one : ∀ j : ι, s j < 1 := fun j ↦ sub_lt_self 1 (mul_pos hε_pos (hv j))
  have hs_subinv : ∀ j : ι,
      multitypeOffspringPGF offspring j s ≤ s j := fun j ↦ by
    rw [multitypeOffspringPGF_poissonOffspringPMF]
    have hsum : ∑ l : ι, (rate j l : ℝ) * (s l - 1) = -(r * (ε * v j)) := by
      have hMvj := congrFun hMv j
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hMvj
      calc ∑ l : ι, (rate j l : ℝ) * (s l - 1)
          = ∑ l : ι, M j l * (-(ε * v l)) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hrate j l]
            simp [s]
        _ = -ε * ∑ l : ι, M j l * v l := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            ring
        _ = -ε * (r * v j) := by rw [hMvj]
        _ = -(r * (ε * v j)) := by ring
    rw [hsum]
    set x := ε * v j
    have hx_pos : 0 < x := mul_pos hε_pos (hv j)
    have hquad := exp_neg_le_one_sub_add_half_sq (mul_pos hr hx_pos).le
    have hx_le : r ^ 2 * x ≤ 2 * (r - 1) := by
      linarith [(le_div_iff₀ (sq_pos_of_pos hr)).mp (hs_quad j)]
    have hpoly : 1 - r * x + (r * x) ^ 2 / 2 ≤ 1 - x := by
      have hdiff : (1 - x) - (1 - r * x + (r * x) ^ 2 / 2) =
          x * (2 * (r - 1) - r ^ 2 * x) / 2 := by ring
      linarith [div_nonneg (mul_nonneg hx_pos.le (sub_nonneg.mpr hx_le)) zero_le_two]
    exact hquad.trans hpoly
  let qN : ℕ → ι → ℝ := fun N j ↦ finiteHorizonPGF offspring N (Pi.single j 1) (fun _ ↦ 1)
  have hqN_le : ∀ N : ℕ, ∀ j : ι, qN N j ≤ s j := fun N ↦ by
    induction N with
    | zero =>
      intro j
      rw [show qN 0 j = finiteHorizonPGF offspring 0 (Pi.single j 1) (fun _ ↦ 1) from rfl,
        finiteHorizonPGF_zero_horizon]
      have hne : (Pi.single j 1 : ι → ℕ) ≠ 0 := fun h ↦ by
        have := congrFun h j
        simp at this
      simp [hne, (hs_mem j).1]
    | succ N ih =>
      intro j
      dsimp only [qN]
      rw [finiteHorizonPGF_single_succ offspring N j (fun _ ↦ ⟨zero_le_one, le_rfl⟩), one_mul]
      refine le_trans ?_ (hs_subinv j)
      rw [multitypeOffspringPGF_poissonOffspringPMF, multitypeOffspringPGF_poissonOffspringPMF]
      refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun l _ ↦ ?_)
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (ih l) 1) (rate j l).coe_nonneg
  have htend : Tendsto (fun N ↦ qN N i) atTop
      (𝓝 (multitypeExtinctionProb offspring i)) := by
    have h := tendsto_finiteHorizonPGF_single offspring i (s := fun _ ↦ 1)
      (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    rwa [multitypeProgenyPGF_one] at h
  exact (le_of_tendsto htend (Eventually.of_forall fun N ↦ hqN_le N i)).trans_lt (hs_lt_one i)

/-- Criticality threshold for irreducible Poisson multitype branching processes: almost sure
extinction from all starting types holds if and only if `Matrix.perronRoot M ≤ 1`. -/
theorem multitypeExtinctionProb_poissonOffspringPMF_eq_one_iff {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsIrreducible) :
    (∀ i, multitypeExtinctionProb (poissonOffspringPMF (fun a b ↦ Real.toNNReal (M a b))) i = 1) ↔
      Matrix.perronRoot M ≤ 1 := by
  let rate : ι → ι → ℝ≥0 := fun a b ↦ Real.toNNReal (M a b)
  let offspring := poissonOffspringPMF rate
  have hrate : ∀ a b : ι, (rate a b : ℝ) = M a b :=
    fun a b ↦ Real.coe_toNNReal (M a b) (hM.nonneg a b)
  constructor
  · intro hall
    by_contra hlt
    push Not at hlt
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hlt1 := multitypeExtinctionProb_poissonOffspringPMF_lt_one hM hlt i₀
    exact hlt1.ne (hall i₀)
  · intro hρ
    let q : ι → ℝ := multitypeExtinctionProb offspring
    let u : ι → ℝ := fun i ↦ 1 - q i
    have hu_nonneg : ∀ i, 0 ≤ u i := fun i ↦
      sub_nonneg.mpr (multitypeExtinctionProb_le_one offspring i)
    have hq_eq : ∀ i, q i = Real.exp (-(M *ᵥ u) i) := fun i ↦ by
      have hfp := multitypeExtinctionProb_eq_offspringPGF offspring i
      rw [multitypeOffspringPGF_poissonOffspringPMF] at hfp
      refine hfp.trans (congrArg Real.exp ?_)
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hrate i j]
      simp [u, q]
      ring
    have hu_le_Mu : ∀ i, u i ≤ (M *ᵥ u) i := fun i ↦ by
      have hexp := Real.add_one_le_exp (-(M *ᵥ u) i)
      rw [← hq_eq i] at hexp
      dsimp only [u]
      linarith
    obtain ⟨r, hr, v, hv, hMv⟩ := hM.exists_mulVec_eq_smul
    have hr_eq : Matrix.perronRoot M = r :=
      Matrix.perronRoot_eq_of_isIrreducible_mulVec hM hr.le hv hMv
    obtain ⟨s, hs, w, hw, hMw⟩ := hM.transpose.exists_mulVec_eq_smul
    have hsr : s = r := by
      have hdot : w ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ w) ⬝ᵥ v := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose M w]
      rw [hMv, hMw, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hdot
      have hwv : 0 < w ⬝ᵥ v :=
        Finset.sum_pos (fun i _ ↦ mul_pos (hw i) (hv i)) Finset.univ_nonempty
      exact mul_right_cancel₀ hwv.ne' hdot.symm
    rw [hsr] at hMw
    have hdot_le : w ⬝ᵥ (M *ᵥ u) ≤ w ⬝ᵥ u := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose M w, hMw, smul_dotProduct,
        smul_eq_mul]
      have hw_nonneg : 0 ≤ w ⬝ᵥ u :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (hu_nonneg i)
      exact mul_le_of_le_one_left hw_nonneg (hr_eq ▸ hρ)
    have hdot_ge : w ⬝ᵥ u ≤ w ⬝ᵥ (M *ᵥ u) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hu_le_Mu i) (hw i).le
    have hdot_eq : w ⬝ᵥ (M *ᵥ u - u) = 0 := by
      rw [dotProduct_sub]
      linarith
    have hMu_eq : ∀ i, (M *ᵥ u) i = u i := fun i ↦ by
      have hterm : w i * ((M *ᵥ u) i - u i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          mul_nonneg (hw j).le (sub_nonneg.mpr (hu_le_Mu j))).mp hdot_eq i (Finset.mem_univ i)
      have hdiff : (M *ᵥ u) i - u i = 0 := (mul_eq_zero.mp hterm).resolve_left (hw i).ne'
      linarith
    intro i
    have hself : -u i + 1 = Real.exp (-u i) := by
      have hqi := hq_eq i
      rw [hMu_eq i] at hqi
      dsimp only [u] at hqi ⊢
      linarith
    have hui : -u i = 0 := by
      by_contra hne
      exact (Real.add_one_lt_exp hne).ne hself
    dsimp only [u, q] at hui
    linarith

end PoissonThreshold

end ProbabilityTheory
