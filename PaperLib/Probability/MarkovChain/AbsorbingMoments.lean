module

public import PaperLib.Probability.MarkovChain.AbsorbingMarkovChain.Moments
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Absorbing Chain Equivariance, Cramer Ratios, Initial Mixtures, and Hitting Moments

This module extends `PaperLib.Probability.MarkovChain.AbsorbingMarkovChain.Basic` and
`PaperLib.Probability.MarkovChain.AbsorbingMarkovChain.Moments` with:

1. **Block reachability equivalence and kernel facade**:
   `Matrix.isAbsorbingBlock_iff_exists_pos_pow` characterizing `PaperLib.Matrix.IsAbsorbingBlock`
   via positive finite-step absorption probabilities in `Matrix.fromBlocks Q S 0 1`, plus
   `Matrix.IsAbsorbingBlock.toKernel`, singleton/power formulas, and identification of the
   absorbing locus with `Set.range Sum.inr`.
2. **Transient initial distributions and hitting-time moments (`Matrix.transientInitMeasure`)**:
   probability measures on `τ ⊕ α` supported on transient states `τ` with weights `π : τ → ℝ`
   satisfying `IsProbDist π`, eventual absorption probability formulas
   `markovChainLaw_eventually_eq_inr`, `markovChainLaw_eventually_eq_inr_real`, and
   `markovChainLaw_eventually_eq_inr_real_of_probDist`, and real moments/variance of
   `Function.hittingAfter ω (Set.range Sum.inr) 0` both from deterministic transient starts
   and under `transientInitMeasure π hπ`.
3. **Relabeling equivariance, Cramer ratios, and four-state witnesses**: state-space equivalence
   formulas `Matrix.inv_one_sub_equiv` and `Matrix.inv_one_sub_mul_equiv`, adjugate-determinant
   ratios `Matrix.inv_one_sub_eq_adjugate_div_det` and `Matrix.inv_one_sub_mul_eq_adjugate_div_det`
   under arbitrary ring homomorphisms `φ : R →+* ℝ`, and `Fin 2 ⊕ Fin 2` positive/negative
   witnesses (`gamblerRuinQ`, `gamblerRuinS`, `isAbsorbingBlock_gamblerRuin`,
   `gamblerRuin_absorption_variance`, `not_isAbsorbingBlock_trapped`).

## Main declarations

* `Matrix.isAbsorbingBlock_iff_exists_pos_pow`.
* `Matrix.transientInitMeasure`, `Matrix.transientInitMeasure_def`,
  `Matrix.instIsProbabilityMeasureTransientInit`, `Matrix.transientInitMeasure_apply_inl`,
  `Matrix.transientInitMeasure_apply_inr`.
* `Matrix.IsAbsorbingBlock.toKernel`, `Matrix.IsAbsorbingBlock.toKernel_def`,
  `Matrix.IsAbsorbingBlock.instIsMarkovKernelToKernel`,
  `Matrix.IsAbsorbingBlock.toKernel_apply_singleton`, `Matrix.IsAbsorbingBlock.toKernel_inr`,
  `Matrix.IsAbsorbingBlock.toKernel_pow_apply_singleton`,
  `Matrix.IsAbsorbingBlock.setOf_isAbsorbingState_toKernel`,
  `Matrix.IsAbsorbingBlock.absorptionTimeReal_eq_hittingAfter_inr`.
* `Matrix.IsAbsorbingBlock.markovChainLaw_eventually_eq_inr`,
  `Matrix.IsAbsorbingBlock.markovChainLaw_eventually_eq_inr_real`,
  `Matrix.IsAbsorbingBlock.markovChainLaw_eventually_eq_inr_real_of_probDist`,
  `Matrix.IsAbsorbingBlock.meanSetHittingTime_inl`,
  `Matrix.IsAbsorbingBlock.ae_hittingAfter_ne_top_of_probDist`,
  `Matrix.IsAbsorbingBlock.memLp_hittingAfter_toReal_two`,
  `Matrix.IsAbsorbingBlock.integral_hittingAfter_toReal`,
  `Matrix.IsAbsorbingBlock.integral_hittingAfter_toReal_sq`,
  `Matrix.IsAbsorbingBlock.variance_hittingAfter_toReal`,
  `Matrix.IsAbsorbingBlock.memLp_hittingAfter_toReal_two_of_probDist`,
  `Matrix.IsAbsorbingBlock.integral_hittingAfter_toReal_of_probDist`,
  `Matrix.IsAbsorbingBlock.integral_hittingAfter_toReal_sq_of_probDist`,
  `Matrix.IsAbsorbingBlock.variance_hittingAfter_toReal_of_probDist`.
* `Matrix.inv_one_sub_equiv`, `Matrix.inv_one_sub_mul_equiv`,
  `Matrix.inv_one_sub_eq_adjugate_div_det`, `Matrix.inv_one_sub_mul_eq_adjugate_div_det`.
* `Matrix.gamblerRuinQ`, `Matrix.gamblerRuinQ_def`, `Matrix.gamblerRuinQ_apply`,
  `Matrix.gamblerRuinS`, `Matrix.gamblerRuinS_def`, `Matrix.gamblerRuinS_apply`,
  `Matrix.isAbsorbingBlock_gamblerRuin`, `Matrix.gamblerRuin_absorption_variance`,
  `Matrix.fromBlocks_trapped_eq_one`, `Matrix.isStochasticMatrix_fromBlocks_trapped`,
  `Matrix.not_isAbsorbingBlock_trapped`.

## References

* Daryl R. DeFord, Stewart N. Ethier, *Does the first-serving team have a structural advantage
  in pickleball?*, arXiv:2303.02942 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Matrix

section ReachabilityEquiv

/-- Characterization of `Matrix.IsAbsorbingBlock Q S` in terms of row-stochasticity of
`Matrix.fromBlocks Q S 0 1` and positive finite-step absorption from every transient state. -/
theorem isAbsorbingBlock_iff_exists_pos_pow {τ α : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype α] [DecidableEq α] (Q : Matrix τ τ ℝ) (S : Matrix τ α ℝ) :
    PaperLib.Matrix.IsAbsorbingBlock Q S ↔
      IsStochasticMatrix (Matrix.fromBlocks Q S (0 : Matrix α τ ℝ) (1 : Matrix α α ℝ)) ∧
        ∀ i : τ, ∃ m : ℕ, 0 < m ∧ ∃ a : α,
          0 < ((Matrix.fromBlocks Q S (0 : Matrix α τ ℝ) (1 : Matrix α α ℝ)) ^ m)
            (Sum.inl i) (Sum.inr a) := by
  rw [PaperLib.Matrix.isAbsorbingBlock_iff]
  refine and_congr_right fun hStoch ↦ forall_congr' fun i ↦ ?_
  constructor
  · rintro ⟨t, ht⟩
    have ht_pos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · simp [Matrix.one_apply] at ht
      · exact hpos
    have hPt := PaperLib.Matrix.isStochasticMatrix_pow hStoch t
    have hrow := hPt.row_sum (Sum.inl i)
    rw [PaperLib.Matrix.fromBlocks_pow, Fintype.sum_sum_type] at hrow
    have hR_pos :
        0 < ∑ a : α,
          ((Matrix.fromBlocks Q S (0 : Matrix α τ ℝ) (1 : Matrix α α ℝ)) ^ t)
            (Sum.inl i) (Sum.inr a) := by
      simp only [PaperLib.Matrix.fromBlocks_pow, Matrix.fromBlocks_apply₁₂]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂] at hrow
      linarith
    have hnn : ∀ a ∈ (Finset.univ : Finset α),
        0 ≤ ((Matrix.fromBlocks Q S (0 : Matrix α τ ℝ) (1 : Matrix α α ℝ)) ^ t)
          (Sum.inl i) (Sum.inr a) := fun a _ ↦ hPt.nonneg (Sum.inl i) (Sum.inr a)
    obtain ⟨a, _, ha⟩ := (Finset.sum_pos_iff_of_nonneg hnn).mp hR_pos
    exact ⟨t, ht_pos, a, ha⟩
  · rintro ⟨m, _, a, ha⟩
    have hPm := PaperLib.Matrix.isStochasticMatrix_pow hStoch m
    have hrow := hPm.row_sum (Sum.inl i)
    rw [PaperLib.Matrix.fromBlocks_pow, Fintype.sum_sum_type] at hrow
    have ha' : 0 < ((∑ s ∈ Finset.range m, Q ^ s) * S) i a := by
      simpa [PaperLib.Matrix.fromBlocks_pow] using ha
    have hnn : ∀ b : α, 0 ≤ ((∑ s ∈ Finset.range m, Q ^ s) * S) i b := fun b ↦ by
      simpa [PaperLib.Matrix.fromBlocks_pow] using hPm.nonneg (Sum.inl i) (Sum.inr b)
    have hS_pos : 0 < ∑ b : α, ((∑ s ∈ Finset.range m, Q ^ s) * S) i b :=
      lt_of_lt_of_le ha' (Finset.single_le_sum (fun b _ ↦ hnn b) (Finset.mem_univ a))
    have hsum_q : ∑ j : τ, (Q ^ m) i j + ∑ b : α, ((∑ s ∈ Finset.range m, Q ^ s) * S) i b =
        1 := by
      simpa [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂] using hrow
    exact ⟨m, by linarith⟩

end ReachabilityEquiv

section TransientInitMeasure

variable {τ α : Type*} [Fintype τ] [Fintype α] [MeasurableSpace (τ ⊕ α)]

/-- Probability measure on `τ ⊕ α` supported on the transient states `τ` with weights `π`. -/
@[expose] noncomputable def transientInitMeasure (π : τ → ℝ) (hπ : IsProbDist π) :
    Measure (τ ⊕ α) :=
  (isProbDist_iff.mpr ⟨fun x ↦ match x with | Sum.inl i => hπ.nonneg i | Sum.inr _ => le_rfl,
    by simp [Fintype.sum_sum_type, hπ.sum_eq_one]⟩ :
      IsProbDist (Sum.elim π (0 : α → ℝ))).toPMF.toMeasure

/-- Definitional equality for `Matrix.transientInitMeasure`. -/
theorem transientInitMeasure_def (π : τ → ℝ) (hπ : IsProbDist π) :
    transientInitMeasure (α := α) π hπ =
      (isProbDist_iff.mpr ⟨fun x ↦ match x with | Sum.inl i => hπ.nonneg i | Sum.inr _ => le_rfl,
        by simp [Fintype.sum_sum_type, hπ.sum_eq_one]⟩ :
          IsProbDist (Sum.elim π (0 : α → ℝ))).toPMF.toMeasure :=
  rfl

/-- `IsProbabilityMeasure` instance for `Matrix.transientInitMeasure`. -/
instance instIsProbabilityMeasureTransientInit (π : τ → ℝ) (hπ : IsProbDist π) :
    IsProbabilityMeasure (transientInitMeasure (α := α) π hπ) :=
  inferInstanceAs (IsProbabilityMeasure (IsProbDist.toPMF _).toMeasure)

section TransientInitSingleton

variable [MeasurableSingletonClass (τ ⊕ α)]

/-- Mass assigned by `transientInitMeasure π hπ` to a transient singleton `{Sum.inl i}`. -/
@[simp, grind =]
theorem transientInitMeasure_apply_inl (π : τ → ℝ) (hπ : IsProbDist π) (i : τ) :
    transientInitMeasure (α := α) π hπ {Sum.inl i} = ENNReal.ofReal (π i) := by
  rw [transientInitMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [IsProbDist.toPMF_apply]

/-- Mass assigned by `transientInitMeasure π hπ` to an absorbing singleton `{Sum.inr a}`. -/
@[simp, grind =]
theorem transientInitMeasure_apply_inr (π : τ → ℝ) (hπ : IsProbDist π) (a : α) :
    transientInitMeasure (α := α) π hπ {Sum.inr a} = 0 := by
  rw [transientInitMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [IsProbDist.toPMF_apply]

end TransientInitSingleton

end TransientInitMeasure

namespace IsAbsorbingBlock

section KernelFacade

variable {τ α : Type*} [Fintype τ] [DecidableEq τ] [Fintype α] [DecidableEq α]
variable [MeasurableSpace (τ ⊕ α)] [MeasurableSingletonClass (τ ⊕ α)]
variable {Q : Matrix τ τ ℝ} {S : Matrix τ α ℝ} (h : PaperLib.Matrix.IsAbsorbingBlock Q S)

/-- Induced Markov transition kernel on `τ ⊕ α` for an absorbing block pair `(Q, S)`. -/
@[expose] noncomputable def toKernel : Kernel (τ ⊕ α) (τ ⊕ α) :=
  rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic h.isStochasticMatrix)

/-- Definitional equality for `Matrix.IsAbsorbingBlock.toKernel`. -/
theorem toKernel_def :
    toKernel h = rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic h.isStochasticMatrix) :=
  rfl

/-- `IsMarkovKernel` instance for `Matrix.IsAbsorbingBlock.toKernel`. -/
instance instIsMarkovKernelToKernel : IsMarkovKernel (toKernel h) := by
  rw [toKernel_def]
  infer_instance

/-- One-step singleton transition mass for `Matrix.IsAbsorbingBlock.toKernel`. -/
theorem toKernel_apply_singleton (x y : τ ⊕ α) :
    toKernel h x {y} =
      ENNReal.ofReal
        ((Matrix.fromBlocks Q S (0 : Matrix α τ ℝ) (1 : Matrix α α ℝ)) x y) := by
  rw [toKernel_def, rowStochastic.toKernel_apply_singleton, ← ENNReal.ofReal_coe_nnreal,
    IsStochasticMatrix.coe_toRowStochastic_apply]

/-- Every absorbing state `Sum.inr a` is absorbing for `toKernel h`. -/
theorem toKernel_inr (a : α) : toKernel h (Sum.inr a) = Measure.dirac (Sum.inr a) :=
  (PaperLib.Matrix.isAbsorbingState_iff_toKernel h.isStochasticMatrix (Sum.inr a)).mp
    (by simp [PaperLib.Matrix.isAbsorbingState_iff])

/-- `n`-step singleton transition mass for `Matrix.IsAbsorbingBlock.toKernel`. -/
theorem toKernel_pow_apply_singleton (n : ℕ) (x y : τ ⊕ α) :
    (toKernel h ^ n) x {y} =
      ENNReal.ofReal
        (((Matrix.fromBlocks Q S (0 : Matrix α τ ℝ) (1 : Matrix α α ℝ)) ^ n) x y) := by
  rw [toKernel_def, ← rowStochastic.toKernel_pow, rowStochastic.toKernel_apply_singleton,
    SubmonoidClass.coe_pow, ← ENNReal.ofReal_coe_nnreal,
    IsStochasticMatrix.coe_toRowStochastic_pow_apply]

/-- The set of absorbing states of `toKernel h` coincides with `Set.range Sum.inr`. -/
theorem setOf_isAbsorbingState_toKernel :
    {y : τ ⊕ α | PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState (toKernel h) y} =
      Set.range Sum.inr := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  rw [toKernel_def, ← PaperLib.Matrix.isAbsorbingState_iff_toKernel h.isStochasticMatrix y]
  exact (h.isAbsorbingState_fromBlocks_iff y).trans (exists_congr fun a ↦ eq_comm)

/-- Real-valued absorption time `absorptionTimeReal (toKernel h)` equals the `toReal` hitting time
of `Set.range Sum.inr`. -/
theorem absorptionTimeReal_eq_hittingAfter_inr (ω : ℕ → τ ⊕ α) :
    PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal (toKernel h) ω =
      (ENat.toENNReal (Function.hittingAfter ω (Set.range Sum.inr) 0)).toReal := by
  rw [PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal_def,
    setOf_isAbsorbingState_toKernel h]

end KernelFacade

section Helpers

private lemma measurableSet_inr_range {τ α : Type*} [Countable τ] [Countable α]
    [MeasurableSpace (τ ⊕ α)] [MeasurableSingletonClass (τ ⊕ α)] :
    MeasurableSet (Set.range (Sum.inr : α → τ ⊕ α)) :=
  (Set.to_countable _).measurableSet

private lemma measurable_hitting_toENNReal {τ α : Type*} [Countable τ] [Countable α]
    [MeasurableSpace (τ ⊕ α)] [MeasurableSingletonClass (τ ⊕ α)] :
    Measurable fun ω : ℕ → τ ⊕ α ↦
      ENat.toENNReal (Function.hittingAfter ω (Set.range Sum.inr) 0) :=
  (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
      measurableSet_inr_range).measurable'

private lemma measurable_hitting_toReal {τ α : Type*} [Countable τ] [Countable α]
    [MeasurableSpace (τ ⊕ α)] [MeasurableSingletonClass (τ ⊕ α)] :
    Measurable fun ω : ℕ → τ ⊕ α ↦
      (ENat.toENNReal (Function.hittingAfter ω (Set.range Sum.inr) 0)).toReal :=
  ENNReal.measurable_toReal.comp measurable_hitting_toENNReal

private lemma inv_one_sub_mulVec_nonneg {τ α : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype α] [DecidableEq α] {Q : Matrix τ τ ℝ} {S : Matrix τ α ℝ}
    (h : PaperLib.Matrix.IsAbsorbingBlock Q S) (i : τ) :
    0 ≤ ((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ)) i :=
  Finset.sum_nonneg fun j _ ↦ by simpa [Matrix.mulVec, dotProduct] using h.inv_one_sub_nonneg i j

private lemma markovChainLaw_transientInit_decomp {τ α : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype α] [DecidableEq α] [MeasurableSpace (τ ⊕ α)] [MeasurableSingletonClass (τ ⊕ α)]
    {Q : Matrix τ τ ℝ} {S : Matrix τ α ℝ} (h : PaperLib.Matrix.IsAbsorbingBlock Q S)
    (π : τ → ℝ) (hπ : IsProbDist π) :
    markovChainLaw (transientInitMeasure π hπ) (toKernel h) =
      Measure.sum fun i : τ ↦
        ENNReal.ofReal (π i) • markovChainLaw (Measure.dirac (Sum.inl i)) (toKernel h) := by
  let ν : Measure (τ ⊕ α) := transientInitMeasure π hπ
  have hν : ν = Measure.sum fun i : τ ↦ ENNReal.ofReal (π i) • Measure.dirac (Sum.inl i) := by
    conv_lhs => rw [← Measure.sum_smul_dirac ν]
    ext E hE
    rw [Measure.sum_apply _ hE, Measure.sum_apply _ hE, tsum_fintype, tsum_fintype,
      Fintype.sum_sum_type]
    have hinr : ∑ a : α, (ν {Sum.inr a} • Measure.dirac (Sum.inr a)) E = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by simp [ν]
    rw [hinr, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ν]
  rw [Measure.markovChainLaw_eq_comp]
  change ν.bind (toKernel h).markovChainKernel = _
  rw [hν, Measure.bind_sum _ _ (toKernel h).markovChainKernel.aemeasurable]
  refine congrArg Measure.sum (funext fun i ↦ ?_)
  rw [Measure.bind_smul (ENNReal.ofReal (π i)) (Measure.dirac (Sum.inl i))
      (toKernel h).markovChainKernel.aemeasurable,
    Measure.dirac_bind (toKernel h).markovChainKernel.measurable, Kernel.markovChainKernel_apply,
    Measure.markovChainLaw_eq_comp, Measure.dirac_bind (toKernel h).markovChainKernel.measurable]

end Helpers

section MomentsAndAbsorption

variable {τ α : Type*} [Fintype τ] [DecidableEq τ] [Fintype α] [DecidableEq α]
variable [MeasurableSpace (τ ⊕ α)] [MeasurableSingletonClass (τ ⊕ α)]
variable {Q : Matrix τ τ ℝ} {S : Matrix τ α ℝ} (h : PaperLib.Matrix.IsAbsorbingBlock Q S)

include h

/-- Eventual absorption probability `ENNReal.ofReal (((1 - Q)⁻¹ * S) i a)` from a transient
state `i`. -/
theorem markovChainLaw_eventually_eq_inr (i : τ) (a : α) :
    markovChainLaw (Measure.dirac (Sum.inl i)) (toKernel h)
        {ω : ℕ → τ ⊕ α | ∃ N : ℕ, ∀ n ≥ N, ω n = Sum.inr a} =
      ENNReal.ofReal (((1 - Q)⁻¹ * S) i a) := by
  let μ := markovChainLaw (Measure.dirac (Sum.inl i)) (toKernel h)
  have ha_abs : PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState (toKernel h) (Sum.inr a) :=
    toKernel_inr h a
  have hae :
      {ω : ℕ → τ ⊕ α | ∃ N : ℕ, ∀ n ≥ N, ω n = Sum.inr a} =ᵐ[μ]
        {ω : ℕ → τ ⊕ α | Function.hittingAfter ω {Sum.inr a} 0 ≠ ⊤} := by
    filter_upwards [(toKernel h).ae_forall_reaches (Measure.dirac (Sum.inl i))] with ω hreach
    constructor
    · rintro ⟨N, hN⟩ htop
      exact absurd (hN N le_rfl) (Function.hittingAfter_eq_top_iff.mp htop N (Nat.zero_le N))
    · intro hne
      have hex : ∃ N : ℕ, ω N = Sum.inr a := by
        simpa only [ne_eq, Function.hittingAfter_eq_top_iff, zero_le, forall_const,
          Set.mem_singleton_iff, not_forall, not_not] using hne
      obtain ⟨N, hN⟩ := hex
      refine ⟨N, fun n hn ↦ ?_⟩
      have hr : (toKernel h).Reaches (Sum.inr a) (ω n) := by
        rw [← hN]
        exact hreach N n hn
      exact ha_abs.eq_of_reaches hr
  rw [measure_congr hae]
  exact h.markovChainLaw_hittingAfter_inr_eq i a

/-- Real-valued eventual absorption probability starting from a transient state `i`. -/
theorem markovChainLaw_eventually_eq_inr_real (i : τ) (a : α) :
    (markovChainLaw (Measure.dirac (Sum.inl i)) (toKernel h)).real
      {ω : ℕ → τ ⊕ α | ∃ N : ℕ, ∀ n ≥ N, ω n = Sum.inr a} = ((1 - Q)⁻¹ * S) i a := by
  rw [Measure.real_def, markovChainLaw_eventually_eq_inr h i a,
    ENNReal.toReal_ofReal (h.inv_one_sub_mul_nonneg i a)]

/-- Eventual absorption probability under a transient initial distribution `π`. -/
theorem markovChainLaw_eventually_eq_inr_real_of_probDist (π : τ → ℝ) (hπ : IsProbDist π)
    (a : α) :
    (markovChainLaw (transientInitMeasure π hπ) (toKernel h)).real
      {ω : ℕ → τ ⊕ α | ∃ N : ℕ, ∀ n ≥ N, ω n = Sum.inr a} =
        ∑ i : τ, π i * ((1 - Q)⁻¹ * S) i a := by
  let E : Set (ℕ → τ ⊕ α) := {ω | ∃ N : ℕ, ∀ n ≥ N, ω n = Sum.inr a}
  have hE : MeasurableSet E := by
    have heq : E = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        (fun ω : ℕ → τ ⊕ α ↦ ω n) ⁻¹' {Sum.inr a} := by
      ext ω; simp [E]
    rw [heq]
    exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ (measurableSet_singleton _).preimage (measurable_pi_apply n)
  have hbind : markovChainLaw (transientInitMeasure π hπ) (toKernel h) E =
      ∑ i : τ, ENNReal.ofReal (π i) * ENNReal.ofReal (((1 - Q)⁻¹ * S) i a) := by
    rw [markovChainLaw_transientInit_decomp h π hπ, Measure.sum_apply _ hE, tsum_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, smul_eq_mul, markovChainLaw_eventually_eq_inr h i a]
  rw [Measure.real_def, hbind]
  simp_rw [← ENNReal.ofReal_mul (hπ.nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun i _ ↦ mul_nonneg (hπ.nonneg i) (h.inv_one_sub_mul_nonneg i a)),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hπ.nonneg i) (h.inv_one_sub_mul_nonneg i a))]

/-- Extended mean absorption time `meanSetHittingTime (Set.range Sum.inr) (Sum.inl i)`. -/
theorem meanSetHittingTime_inl (i : τ) :
    (toKernel h).meanSetHittingTime (Set.range Sum.inr) (Sum.inl i) =
      ENNReal.ofReal (((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ)) i) := by
  rw [← setOf_isAbsorbingState_toKernel h]
  exact h.meanSetHittingTime_inl_eq i

/-- `L^2` integrability of the absorption time starting from any transient state `i`. -/
theorem memLp_hittingAfter_toReal_two (i : τ) :
    MemLp (fun ω : ℕ → τ ⊕ α ↦
        (ENat.toENNReal (Function.hittingAfter ω (Set.range Sum.inr) 0)).toReal) 2
      (markovChainLaw (Measure.dirac (Sum.inl i)) (toKernel h)) := by
  have hfn :
      (fun ω : ℕ → τ ⊕ α ↦
        (ENat.toENNReal (Function.hittingAfter ω (Set.range Sum.inr) 0)).toReal) =
        PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal (toKernel h) :=
    funext fun ω ↦ (absorptionTimeReal_eq_hittingAfter_inr h ω).symm
  rw [hfn]
  exact h.memLp_absorptionTimeReal (Sum.inl i)

/-- **Mean absorption time**: `E_i[T] = ((1 - Q)⁻¹ *ᵥ 1) i`. -/
theorem integral_hittingAfter_toReal (i : τ) :
    ∫ ω, (ENat.toENNReal (Function.hittingAfter ω (Set.range Sum.inr) 0)).toReal
        ∂markovChainLaw (Measure.dirac (Sum.inl i)) (toKernel h) =
      ((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ)) i := by
  have hfn :
      (fun ω : ℕ → τ ⊕ α ↦
        (ENat.toENNReal (Function.hittingAfter ω (Set.range Sum.inr) 0)).toReal) =
        PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal (toKernel h) :=
    funext fun ω ↦ (absorptionTimeReal_eq_hittingAfter_inr h ω).symm
  rw [hfn]
  simpa [toKernel_def, PaperLib.Matrix.absorbingFundamental_def] using
    h.integral_absorptionTimeReal_inl i

/-- **Second moment of absorption time**:
`E_i[T ^ 2] = ((2 • (1 - Q)⁻¹ - 1) *ᵥ ((1 - Q)⁻¹ *ᵥ 1)) i`. -/
theorem integral_hittingAfter_toReal_sq (i : τ) :
    ∫ ω, (ENat.toENNReal (Function.hittingAfter ω (Set.range Sum.inr) 0)).toReal ^ 2
        ∂markovChainLaw (Measure.dirac (Sum.inl i)) (toKernel h) =
      (((2 : ℝ) • (1 - Q)⁻¹ - 1) *ᵥ ((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ))) i := by
  have hfn2 :
      (fun ω : ℕ → τ ⊕ α ↦
        (ENat.toENNReal (Function.hittingAfter ω (Set.range Sum.inr) 0)).toReal ^ 2) =
        fun ω ↦ PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal (toKernel h) ω ^ 2 :=
    funext fun ω ↦ congrArg (· ^ 2) (absorptionTimeReal_eq_hittingAfter_inr h ω).symm
  rw [hfn2]
  simpa [toKernel_def, PaperLib.Matrix.absorbingFundamental_def, two_smul] using
    h.integral_absorptionTimeReal_sq_eq i

/-- **Variance of absorption time**: `Var_i(T) = E_i[T ^ 2] - E_i[T] ^ 2`. -/
theorem variance_hittingAfter_toReal (i : τ) :
    Var[fun ω : ℕ → τ ⊕ α ↦
        (ENat.toENNReal (Function.hittingAfter ω (Set.range Sum.inr) 0)).toReal;
        markovChainLaw (Measure.dirac (Sum.inl i)) (toKernel h)] =
      (((2 : ℝ) • (1 - Q)⁻¹ - 1) *ᵥ ((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ))) i -
        (((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ)) i) ^ 2 := by
  have hfn :
      (fun ω : ℕ → τ ⊕ α ↦
        (ENat.toENNReal (Function.hittingAfter ω (Set.range Sum.inr) 0)).toReal) =
        PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal (toKernel h) :=
    funext fun ω ↦ (absorptionTimeReal_eq_hittingAfter_inr h ω).symm
  rw [hfn]
  simpa [toKernel_def, PaperLib.Matrix.absorbingFundamental_def, two_smul] using
    h.variance_absorptionTimeReal_eq i

/-- Almost-sure absorption from any initial distribution `π` supported on transient states. -/
theorem ae_hittingAfter_ne_top_of_probDist (π : τ → ℝ) (hπ : IsProbDist π) :
    ∀ᵐ ω ∂markovChainLaw (transientInitMeasure π hπ) (toKernel h),
      Function.hittingAfter ω (Set.range Sum.inr) 0 ≠ ⊤ := by
  rw [← setOf_isAbsorbingState_toKernel h]
  exact PaperLib.ProbabilityTheory.Kernel.ae_hittingAfter_ne_top_of_isAbsorbingChain
    h.isAbsorbingChain.isAbsorbingChain_toKernel (transientInitMeasure π hπ)

/-- `L^2` integrability of the absorption time under an initial transient distribution `π`. -/
theorem memLp_hittingAfter_toReal_two_of_probDist (π : τ → ℝ) (hπ : IsProbDist π) :
    MemLp (fun ω : ℕ → τ ⊕ α ↦
        (ENat.toENNReal (Function.hittingAfter ω (Set.range Sum.inr) 0)).toReal) 2
      (markovChainLaw (transientInitMeasure π hπ) (toKernel h)) := by
  let X : (ℕ → τ ⊕ α) → ℝ :=
    fun ω ↦ (ENat.toENNReal (Function.hittingAfter ω (Set.range Sum.inr) 0)).toReal
  have hX_meas : Measurable X := measurable_hitting_toReal
  rw [memLp_two_iff_integrable_sq hX_meas.aestronglyMeasurable,
    markovChainLaw_transientInit_decomp h π hπ]
  refine integrable_sum_measure ?_ (hasSum_fintype _).summable
  intro i
  exact ((memLp_hittingAfter_toReal_two h i).integrable_sq).smul_measure ENNReal.ofReal_ne_top

/-- Mean absorption time under an initial transient distribution `π`. -/
theorem integral_hittingAfter_toReal_of_probDist (π : τ → ℝ) (hπ : IsProbDist π) :
    ∫ ω, (ENat.toENNReal (Function.hittingAfter ω (Set.range Sum.inr) 0)).toReal
        ∂markovChainLaw (transientInitMeasure π hπ) (toKernel h) =
      ∑ i : τ, π i * ((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ)) i := by
  let X : (ℕ → τ ⊕ α) → ℝ :=
    fun ω ↦ (ENat.toENNReal (Function.hittingAfter ω (Set.range Sum.inr) 0)).toReal
  have hint : Integrable X (markovChainLaw (transientInitMeasure π hπ) (toKernel h)) :=
    (memLp_hittingAfter_toReal_two_of_probDist h π hπ).integrable one_le_two
  rw [markovChainLaw_transientInit_decomp h π hπ] at hint ⊢
  rw [integral_sum_measure hint, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hπ.nonneg i), smul_eq_mul,
    integral_hittingAfter_toReal h i]

/-- Second moment of absorption time under an initial transient distribution `π`. -/
theorem integral_hittingAfter_toReal_sq_of_probDist (π : τ → ℝ) (hπ : IsProbDist π) :
    ∫ ω, (ENat.toENNReal (Function.hittingAfter ω (Set.range Sum.inr) 0)).toReal ^ 2
        ∂markovChainLaw (transientInitMeasure π hπ) (toKernel h) =
      ∑ i : τ, π i * (((2 : ℝ) • (1 - Q)⁻¹ - 1) *ᵥ ((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ))) i := by
  let X2 : (ℕ → τ ⊕ α) → ℝ :=
    fun ω ↦ (ENat.toENNReal (Function.hittingAfter ω (Set.range Sum.inr) 0)).toReal ^ 2
  have hint : Integrable X2 (markovChainLaw (transientInitMeasure π hπ) (toKernel h)) :=
    (memLp_hittingAfter_toReal_two_of_probDist h π hπ).integrable_sq
  rw [markovChainLaw_transientInit_decomp h π hπ] at hint ⊢
  rw [integral_sum_measure hint, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hπ.nonneg i), smul_eq_mul,
    integral_hittingAfter_toReal_sq h i]

/-- Variance of absorption time under an initial transient distribution `π`. -/
theorem variance_hittingAfter_toReal_of_probDist (π : τ → ℝ) (hπ : IsProbDist π) :
    Var[fun ω : ℕ → τ ⊕ α ↦
        (ENat.toENNReal (Function.hittingAfter ω (Set.range Sum.inr) 0)).toReal;
        markovChainLaw (transientInitMeasure π hπ) (toKernel h)] =
      (∑ i : τ, π i * (((2 : ℝ) • (1 - Q)⁻¹ - 1) *ᵥ ((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ))) i) -
        (∑ i : τ, π i * ((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ)) i) ^ 2 := by
  let X : (ℕ → τ ⊕ α) → ℝ :=
    fun ω ↦ (ENat.toENNReal (Function.hittingAfter ω (Set.range Sum.inr) 0)).toReal
  let μ := markovChainLaw (transientInitMeasure π hπ) (toKernel h)
  have hmem : MemLp X 2 μ := memLp_hittingAfter_toReal_two_of_probDist h π hπ
  have h1 : ∫ ω, X ω ∂μ = ∑ i : τ, π i * ((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ)) i :=
    integral_hittingAfter_toReal_of_probDist h π hπ
  have h2 : ∫ ω, (X ^ 2) ω ∂μ =
      ∑ i : τ, π i * (((2 : ℝ) • (1 - Q)⁻¹ - 1) *ᵥ ((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ))) i := by
    simp only [Pi.pow_apply]
    exact integral_hittingAfter_toReal_sq_of_probDist h π hπ
  exact (variance_eq_sub hmem).trans (by rw [h1, h2])

end MomentsAndAbsorption

end IsAbsorbingBlock

section EquivAndCramer

/-- Equivalence equivariance of the fundamental matrix `(1 - Q)⁻¹`. -/
theorem inv_one_sub_equiv {τ τ' : Type*} [Fintype τ] [DecidableEq τ] [Fintype τ'] [DecidableEq τ']
    (e : τ' ≃ τ) {Q : Matrix τ τ ℝ} (hQ : IsUnit (1 - Q)) :
    (1 - Q.submatrix e e)⁻¹ = (1 - Q)⁻¹.submatrix e e := by
  have h1 : 1 - Q.submatrix e e = (1 - Q).submatrix e e := by
    ext x y
    simp [Matrix.one_apply]
  rw [h1]
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.submatrix_mul _ _ _ _ _ e.bijective]
  have hdet : IsUnit (1 - Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hQ
  rw [Matrix.mul_nonsing_inv _ hdet, Matrix.submatrix_one_equiv]

/-- Equivalence equivariance of the absorption probability matrix `(1 - Q)⁻¹ * S`. -/
theorem inv_one_sub_mul_equiv {τ τ' α α' : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype τ'] [DecidableEq τ']
    (e : τ' ≃ τ) (f : α' ≃ α) {Q : Matrix τ τ ℝ} {S : Matrix τ α ℝ}
    (hQ : IsUnit (1 - Q)) :
    ((1 - Q.submatrix e e)⁻¹ * S.submatrix e f) = ((1 - Q)⁻¹ * S).submatrix e f := by
  rw [inv_one_sub_equiv e hQ, ← Matrix.submatrix_mul _ _ _ _ _ e.bijective]

/-- Cramer/adjugate ratio formula for entries of the fundamental matrix `(1 - Q.map φ)⁻¹` under
any ring homomorphism `φ : R →+* ℝ`. -/
theorem inv_one_sub_eq_adjugate_div_det {τ α R : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype α] [DecidableEq α] [CommRing R] (φ : R →+* ℝ)
    (Q : Matrix τ τ R) (S : Matrix τ α R)
    (h : PaperLib.Matrix.IsAbsorbingBlock (Q.map φ) (S.map φ)) (i j : τ) :
    φ (1 - Q).det ≠ 0 ∧
      (1 - Q.map φ)⁻¹ i j = φ ((1 - Q).adjugate i j) / φ (1 - Q).det := by
  have hmap : (1 - Q).map φ = 1 - Q.map φ := by
    ext x y
    simp [Matrix.one_apply, map_sub]
  have hdet_unit : IsUnit (1 - Q.map φ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit_one_sub
  have hdet_map : φ (1 - Q).det = (1 - Q.map φ).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap]
  have hdet_ne : φ (1 - Q).det ≠ 0 := hdet_map ▸ hdet_unit.ne_zero
  refine ⟨hdet_ne, ?_⟩
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    ← hdet_map, inv_mul_eq_div, ← hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate,
    RingHom.mapMatrix_apply, Matrix.map_apply]

/-- Cramer/adjugate ratio formula for entries of the absorption matrix `(1 - Q.map φ)⁻¹ * S.map φ`
under any ring homomorphism `φ : R →+* ℝ`. -/
theorem inv_one_sub_mul_eq_adjugate_div_det {τ α R : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype α] [DecidableEq α] [CommRing R] (φ : R →+* ℝ)
    (Q : Matrix τ τ R) (S : Matrix τ α R)
    (h : PaperLib.Matrix.IsAbsorbingBlock (Q.map φ) (S.map φ)) (i : τ) (a : α) :
    φ (1 - Q).det ≠ 0 ∧
      ((1 - Q.map φ)⁻¹ * S.map φ) i a =
        φ (((1 - Q).adjugate * S) i a) / φ (1 - Q).det := by
  have hdet := (inv_one_sub_eq_adjugate_div_det φ Q S h i i).1
  refine ⟨hdet, ?_⟩
  rw [Matrix.mul_apply]
  have hterm (k : τ) :
      (1 - Q.map φ)⁻¹ i k * (S.map φ) k a =
        φ ((1 - Q).adjugate i k * S k a) / φ (1 - Q).det := by
    rw [(inv_one_sub_eq_adjugate_div_det φ Q S h i k).2,
      Matrix.map_apply, map_mul, div_mul_eq_mul_div]
  simp_rw [hterm, ← Finset.sum_div, ← map_sum, Matrix.mul_apply]

end EquivAndCramer

section Witnesses

open scoped PaperLib.Matrix

/-- Symmetric `Fin 2` transient transition matrix for the `4`-state gambler's ruin witness. -/
@[expose] noncomputable def gamblerRuinQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 1 then 1 / 2 else 0) else if j = 0 then 1 / 2 else 0

/-- Definitional equality for `Matrix.gamblerRuinQ`. -/
theorem gamblerRuinQ_def :
    gamblerRuinQ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 1 then 1 / 2 else 0) else if j = 0 then 1 / 2 else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.gamblerRuinQ`. -/
@[simp, grind =]
theorem gamblerRuinQ_apply (i j : Fin 2) :
    gamblerRuinQ i j =
      if i = 0 then (if j = 1 then 1 / 2 else 0) else if j = 0 then 1 / 2 else 0 :=
  rfl

/-- Symmetric `Fin 2` transient-to-absorbing transition matrix for the `4`-state gambler's ruin
witness. -/
@[expose] noncomputable def gamblerRuinS : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 / 2 else 0) else if j = 1 then 1 / 2 else 0

/-- Definitional equality for `Matrix.gamblerRuinS`. -/
theorem gamblerRuinS_def :
    gamblerRuinS =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 1 / 2 else 0) else if j = 1 then 1 / 2 else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.gamblerRuinS`. -/
@[simp, grind =]
theorem gamblerRuinS_apply (i j : Fin 2) :
    gamblerRuinS i j =
      if i = 0 then (if j = 0 then 1 / 2 else 0) else if j = 1 then 1 / 2 else 0 :=
  rfl

/-- Concrete positive witness: `(gamblerRuinQ, gamblerRuinS)` is an absorbing block chain. -/
theorem isAbsorbingBlock_gamblerRuin :
    PaperLib.Matrix.IsAbsorbingBlock gamblerRuinQ gamblerRuinS := by
  rw [PaperLib.Matrix.isAbsorbingBlock_iff, PaperLib.Matrix.isStochasticMatrix_fromBlocks_iff]
  refine ⟨⟨fun i j ↦ ?_, fun i a ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ⟨1, ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases a <;> simp
  · fin_cases i <;> norm_num [Fin.sum_univ_two]
  · fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- Non-vacuous absorption-probability and variance witness for the `4`-state gambler's ruin chain
under the uniform transient distribution `π = (1/2, 1/2)`. -/
theorem gamblerRuin_absorption_variance :
    let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let hπ : IsProbDist π := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by norm_num⟩
    (markovChainLaw (transientInitMeasure π hπ)
        (IsAbsorbingBlock.toKernel isAbsorbingBlock_gamblerRuin)).real
        {ω : ℕ → Fin 2 ⊕ Fin 2 | ∃ N : ℕ, ∀ n ≥ N, ω n = Sum.inr 0} = 1 / 2 ∧
      (∫ ω, (ENat.toENNReal (Function.hittingAfter ω (Set.range Sum.inr) 0)).toReal
          ∂markovChainLaw (transientInitMeasure π hπ)
            (IsAbsorbingBlock.toKernel isAbsorbingBlock_gamblerRuin)) = 2 ∧
      Var[fun ω : ℕ → Fin 2 ⊕ Fin 2 ↦
          (ENat.toENNReal (Function.hittingAfter ω (Set.range Sum.inr) 0)).toReal;
          markovChainLaw (transientInitMeasure π hπ)
            (IsAbsorbingBlock.toKernel isAbsorbingBlock_gamblerRuin)] = 2 := by
  intro π hπ
  have hinv : (1 - gamblerRuinQ)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (4 / 3 : ℝ) else 2 / 3 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have h1 := IsAbsorbingBlock.markovChainLaw_eventually_eq_inr_real_of_probDist
    isAbsorbingBlock_gamblerRuin π hπ 0
  have h2 := IsAbsorbingBlock.integral_hittingAfter_toReal_of_probDist
    isAbsorbingBlock_gamblerRuin π hπ
  have h3 := IsAbsorbingBlock.variance_hittingAfter_toReal_of_probDist
    isAbsorbingBlock_gamblerRuin π hπ
  rw [hinv] at h1 h2 h3
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩ <;>
    · simp only [Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, Fin.isValue]
      norm_num [π]

/-- The block matrix associated with the trapped pair `(1, 0)` on `Fin 2` equals `1`. -/
theorem fromBlocks_trapped_eq_one :
    Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
  Matrix.fromBlocks_one

/-- The block matrix associated with the trapped pair `(1, 0)` on `Fin 2` is row-stochastic. -/
theorem isStochasticMatrix_fromBlocks_trapped :
    IsStochasticMatrix
      (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)
        (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [fromBlocks_trapped_eq_one]
  exact isStochasticMatrix_one

/-- Concrete negative witness: `(1, 0)` on `Fin 2` is stochastic (`fromBlocks 1 0 0 1 = 1`) but
not an absorbing block pair. -/
theorem not_isAbsorbingBlock_trapped :
    ¬ PaperLib.Matrix.IsAbsorbingBlock
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) :=
  fun h ↦ h.diag_ne_one 0 rfl

end Witnesses

end Matrix
