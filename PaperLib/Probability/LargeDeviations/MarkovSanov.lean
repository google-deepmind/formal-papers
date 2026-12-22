module

public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Probability.LargeDeviations.Basic
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import TauCeti.InformationTheory.KullbackLeibler.Finite
public import TauCeti.InformationTheory.KullbackLeibler.Variational
public import TauCeti.Probability.Kernel.Matrix.Invariance
public import TauCeti.Probability.LargeDeviations.Contraction
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-!
# Markovian Sanov Rate Functional and Empirical Pair Measures

This module develops the finite-state Markovian Sanov rate functional and empirical pair measure
infrastructure on top of `TauCeti.Probability`:

1. **Empirical pair measures**: `empiricalPairMeasure` (on paths `ℕ → α`) and
   `seqEmpiricalPairMeasure` (on finite prefixes `Fin (n + 2) → α`), with `@[simp]` evaluation,
   measurability, and continuity APIs.
2. **Shift-invariance, Markov KL divergence, and rate functional**: `IsShiftInvariantPair`,
   `markovPairMeasure`, `markovKLDiv`, `markovSanovRate`, and `markovSanovRateMatrix`, with exact
   singleton-sum evaluations, zero/infinity characterizations, stationary pair representations,
   convexity on the effective domain, and `IsGoodRateFunction`.
3. **Matrix Markov kernel bridge and exponential pair-sum identity**: `markovKernelOfMatrix`,
   `markovChainLaw_prefix_singleton_eq_ofReal`, `tiltedMatrix`, `isIrreducible_tiltedMatrix`,
   and `integral_exp_pairSum_markovChainLaw`.

## Main declarations

* `ProbabilityTheory.empiricalPairMeasure`, `ProbabilityTheory.seqEmpiricalPairMeasure`,
  `ProbabilityTheory.empiricalPairMeasure_eq_seqEmpiricalPairMeasure`
* `ProbabilityTheory.IsShiftInvariantPair`, `ProbabilityTheory.isShiftInvariantPair_iff`,
  `ProbabilityTheory.isClosed_setOf_isShiftInvariantPair`
* `ProbabilityTheory.markovPairMeasure`, `ProbabilityTheory.markovKLDiv`,
  `ProbabilityTheory.markovKLDiv_eq_ofReal_sum`, `ProbabilityTheory.markovKLDiv_self`,
  `ProbabilityTheory.markovKLDiv_eq_zero_iff`
* `ProbabilityTheory.markovKernelOfMatrix`,
  `ProbabilityTheory.markovChainLaw_prefix_singleton_eq_ofReal`
* `ProbabilityTheory.markovSanovRate`, `ProbabilityTheory.markovSanovRateMatrix`,
  `ProbabilityTheory.isGoodRateFunction_markovSanovRate`,
  `ProbabilityTheory.exists_stationary_of_isShiftInvariantPair`,
  `ProbabilityTheory.markovSanovRateMatrix_eq_markovKLDiv`,
  `ProbabilityTheory.convex_markovSanovRate_toReal`
* `ProbabilityTheory.tiltedMatrix`, `ProbabilityTheory.isIrreducible_tiltedMatrix`,
  `ProbabilityTheory.integral_exp_pairSum_markovChainLaw`

## References

* Haricharan Balasundaram, V. Arvind Rameshwar, *The Asymptotics of Language Model Alignment
  with Memory*, arXiv:2610.01828 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory InformationTheory Set Topology
open TauCeti.Probability
open scoped ENNReal Matrix NNReal

namespace ProbabilityTheory

private lemma sum_measure_singleton_eq {γ : Type*} [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (μ : Measure γ) (s : Finset γ) : ∑ x ∈ s, μ {x} = μ s := by
  simp

/-! ### 1. Empirical pair measures of Markov trajectories and finite prefixes -/

section EmpiricalPair

variable {α : Type*} [MeasurableSpace α]

/-- The empirical pair measure `(n + 1)⁻¹ ∑_{k=0}^n δ_{(ω k, ω (k + 1))}` of a trajectory
`ω : ℕ → α` over `n + 1` transitions. -/
noncomputable def empiricalPairMeasure (ω : ℕ → α) (n : ℕ) : ProbabilityMeasure (α × α) :=
  empiricalMeasureOfFintype (fun k : Fin (n + 1) ↦ (ω k.val, ω (k.val + 1)))

/-- Definitional expansion of `empiricalPairMeasure`. -/
theorem empiricalPairMeasure_def (ω : ℕ → α) (n : ℕ) :
    empiricalPairMeasure ω n =
      empiricalMeasureOfFintype (fun k : Fin (n + 1) ↦ (ω k.val, ω (k.val + 1))) := rfl

/-- The empirical pair measure of a finite trajectory prefix `y : Fin (n + 2) → α`. -/
noncomputable def seqEmpiricalPairMeasure {n : ℕ} (y : Fin (n + 2) → α) :
    ProbabilityMeasure (α × α) :=
  empiricalMeasureOfFintype (fun k : Fin (n + 1) ↦ (y k.castSucc, y k.succ))

/-- Definitional expansion of `seqEmpiricalPairMeasure`. -/
theorem seqEmpiricalPairMeasure_def {n : ℕ} (y : Fin (n + 2) → α) :
    seqEmpiricalPairMeasure y =
      empiricalMeasureOfFintype (fun k : Fin (n + 1) ↦ (y k.castSucc, y k.succ)) := rfl

/-- Factoring `empiricalPairMeasure` through the finite prefix projection `Fin (n + 2) → α`. -/
theorem empiricalPairMeasure_eq_seqEmpiricalPairMeasure (ω : ℕ → α) (n : ℕ) :
    empiricalPairMeasure ω n = seqEmpiricalPairMeasure (fun i : Fin (n + 2) ↦ ω i.val) := rfl

/-- Real singleton evaluation of `empiricalPairMeasure`. -/
@[simp, grind =]
theorem empiricalPairMeasure_real_singleton [MeasurableSingletonClass α] [DecidableEq α]
    (ω : ℕ → α) (n : ℕ) (a b : α) :
    (empiricalPairMeasure ω n {(a, b)} : ℝ) =
      ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ k : Fin (n + 1), if ω k.val = a ∧ ω (k.val + 1) = b then (1 : ℝ) else 0 := by
  rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn, empiricalPairMeasure_def, Measure.real,
    empiricalMeasureOfFintype_apply (measurableSet_singleton (a, b)), Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum]
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : ω k.val = a ∧ ω (k.val + 1) = b
    · simp [hk]
    · have hp : (ω k.val, ω (k.val + 1)) ≠ (a, b) :=
        fun h ↦ hk ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      simp [hk, hp]
  · intro k _
    by_cases hp : (ω k.val, ω (k.val + 1)) = (a, b) <;> simp [hp]

/-- Real singleton evaluation of `seqEmpiricalPairMeasure`. -/
@[simp, grind =]
theorem seqEmpiricalPairMeasure_real_singleton [MeasurableSingletonClass α] [DecidableEq α]
    {n : ℕ} (y : Fin (n + 2) → α) (a b : α) :
    (seqEmpiricalPairMeasure y {(a, b)} : ℝ) =
      ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ k : Fin (n + 1), if y k.castSucc = a ∧ y k.succ = b then (1 : ℝ) else 0 := by
  rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn, seqEmpiricalPairMeasure_def, Measure.real,
    empiricalMeasureOfFintype_apply (measurableSet_singleton (a, b)), Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum]
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : y k.castSucc = a ∧ y k.succ = b
    · simp [hk]
    · have hp : (y k.castSucc, y k.succ) ≠ (a, b) :=
        fun h ↦ hk ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      simp [hk, hp]
  · intro k _
    by_cases hp : (y k.castSucc, y k.succ) = (a, b) <;> simp [hp]

/-- `empiricalPairMeasure · n` is measurable on trajectory space `ℕ → α`. -/
@[fun_prop]
theorem measurable_empiricalPairMeasure (n : ℕ) :
    Measurable fun ω : ℕ → α ↦ empiricalPairMeasure ω n := by
  unfold empiricalPairMeasure
  exact measurable_empiricalMeasureOfFintype.comp <|
    .of_eval fun k : Fin (n +
        1) ↦ (measurable_pi_apply k.val).prodMk (measurable_pi_apply (k.val + 1))

/-- `seqEmpiricalPairMeasure` is continuous on `Fin (n + 2) → α` for any topology on `α`. -/
@[fun_prop]
theorem continuous_seqEmpiricalPairMeasure [TopologicalSpace α] [OpensMeasurableSpace (α × α)]
    (n : ℕ) :
    Continuous (seqEmpiricalPairMeasure : (Fin (n + 2) → α) → ProbabilityMeasure (α × α)) := by
  unfold seqEmpiricalPairMeasure
  exact continuous_empiricalMeasureOfFintype.comp <|
    continuous_pi fun k : Fin (n + 1) ↦
      (continuous_apply k.castSucc).prodMk (continuous_apply k.succ)

end EmpiricalPair

/-! ### 2. Shift-invariance, Markov KL divergence, and rate functional -/

section DiscreteTopologyHelpers

/-- Singleton evaluation `μ ↦ μ.real {b}` is continuous on `ProbabilityMeasure β` for discrete
Borel spaces. -/
theorem continuous_measureReal_singleton {β : Type*} [TopologicalSpace β]
    [DiscreteTopology β] [MeasurableSpace β] [BorelSpace β] (b : β) :
    Continuous fun μ : ProbabilityMeasure β ↦ (μ : Measure β).real {b} :=
  ProbabilityMeasure.continuous_measureReal_of_isClopen ⟨isClosed_singleton, isOpen_discrete {b}⟩

/-- Weak convergence on a finite discrete Borel space is implied by singleton convergence. -/
theorem tendsto_probabilityMeasure_of_forall_singleton {β : Type*} [Finite β]
    [TopologicalSpace β] [DiscreteTopology β] [MeasurableSpace β] [BorelSpace β]
    {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure β} {ν : ProbabilityMeasure β}
    (h : ∀ b : β, Tendsto (fun i ↦ (μ i : Measure β).real {b}) l (𝓝 ((ν : Measure β).real {b}))) :
    Tendsto μ l (𝓝 ν) := by
  have := Fintype.ofFinite β
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hint : ∀ ρ : ProbabilityMeasure β,
      ∫ x, f x ∂(ρ : Measure β) = ∑ b : β, (ρ : Measure β).real {b} * f b := fun ρ ↦ by
    simpa [smul_eq_mul] using integral_fintype (μ := (ρ : Measure β)) (f := f) Integrable.of_finite
  simp_rw [hint]
  exact tendsto_finsetSum Finset.univ fun b _ ↦ (h b).mul_const (f b)

end DiscreteTopologyHelpers

section ShiftInvariantAndKL

variable {α : Type*} [Fintype α]

/-- A pair probability measure `θ` on `α × α` is shift-invariant (flow-balanced) if its column
marginal equals its row marginal at every state `j : α`. -/
def IsShiftInvariantPair [MeasurableSpace α] (θ : ProbabilityMeasure (α × α)) : Prop :=
  ∀ j : α, ∑ i : α, (θ : Measure (α × α)).real {(i, j)} =
    ∑ k : α, (θ : Measure (α × α)).real {(j, k)}

/-- Definitional expansion of `IsShiftInvariantPair`. -/
theorem isShiftInvariantPair_def [MeasurableSpace α] (θ : ProbabilityMeasure (α × α)) :
    IsShiftInvariantPair θ =
      (∀ j : α, ∑ i : α, (θ : Measure (α × α)).real {(i, j)} =
        ∑ k : α, (θ : Measure (α × α)).real {(j, k)}) := rfl

/-- Characterization of `IsShiftInvariantPair`. -/
theorem isShiftInvariantPair_iff [MeasurableSpace α] (θ : ProbabilityMeasure (α × α)) :
    IsShiftInvariantPair θ ↔
      ∀ j : α, ∑ i : α, (θ : Measure (α × α)).real {(i, j)} =
        ∑ k : α, (θ : Measure (α × α)).real {(j, k)} := Iff.rfl

/-- Shift-invariance in terms of `Prod.fst` and `Prod.snd` marginals. -/
theorem isShiftInvariantPair_iff_map_fst_eq_map_snd [MeasurableSpace α]
    [MeasurableSingletonClass α] (θ : ProbabilityMeasure (α × α)) :
    IsShiftInvariantPair θ ↔ (θ : Measure (α × α)).map Prod.fst =
      (θ : Measure (α × α)).map Prod.snd := by
  classical
  have hfst : ∀ j : α, ((θ : Measure (α × α)).map Prod.fst).real {j} =
      ∑ k : α, (θ : Measure (α × α)).real {(j, k)} := by
    intro j
    rw [Measure.real, Measure.map_apply measurable_fst (measurableSet_singleton j)]
    have hpre : Prod.fst ⁻¹' ({j} : Set α) =
        ((Finset.univ.image fun k : α ↦ (j, k) : Finset (α × α)) : Set (α × α)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hpre, ← sum_measure_singleton_eq]
    rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    exact Finset.sum_image (fun k₁ _ k₂ _ h ↦ congrArg Prod.snd h)
  have hsnd : ∀ j : α, ((θ : Measure (α × α)).map Prod.snd).real {j} =
      ∑ i : α, (θ : Measure (α × α)).real {(i, j)} := by
    intro j
    rw [Measure.real, Measure.map_apply measurable_snd (measurableSet_singleton j)]
    have hpre : Prod.snd ⁻¹' ({j} : Set α) =
        ((Finset.univ.image fun i : α ↦ (i, j) : Finset (α × α)) : Set (α × α)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hpre, ← sum_measure_singleton_eq]
    rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    exact Finset.sum_image (fun i₁ _ i₂ _ h ↦ congrArg Prod.fst h)
  constructor
  · intro h
    apply Measure.ext_iff_singleton.mpr
    intro j
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change ((θ : Measure (α × α)).map Prod.fst).real {j} =
      ((θ : Measure (α × α)).map Prod.snd).real {j}
    rw [hfst j, hsnd j, h j]
  · intro h j
    rw [← hfst j, ← hsnd j, h]

/-- The set of shift-invariant pair probability measures is closed in `ProbabilityMeasure (α × α)`.
-/
theorem isClosed_setOf_isShiftInvariantPair [TopologicalSpace α] [DiscreteTopology α]
    [MeasurableSpace α] [BorelSpace α] :
    IsClosed {θ : ProbabilityMeasure (α × α) | IsShiftInvariantPair θ} := by
  have heq : {θ : ProbabilityMeasure (α × α) | IsShiftInvariantPair θ} =
      ⋂ j : α, {θ : ProbabilityMeasure (α × α) |
        ∑ i : α, (θ : Measure (α × α)).real {(i, j)} =
          ∑ k : α, (θ : Measure (α × α)).real {(j, k)}} := by
    ext θ; simp [IsShiftInvariantPair]
  rw [heq]
  refine isClosed_iInter fun j ↦ isClosed_eq ?_ ?_
  · exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_measureReal_singleton (i, j)
  · exact continuous_finsetSum Finset.univ fun k _ ↦ continuous_measureReal_singleton (j, k)

/-- The finite pair measure on `α × α` induced by state weights `μ` and transition matrix `p`. -/
noncomputable def markovPairMeasure [MeasurableSpace α] (μ : α → ℝ) (p : Matrix α α ℝ) :
    Measure (α × α) :=
  ∑ i : α, ∑ j : α, ENNReal.ofReal (μ i * p i j) • Measure.dirac (i, j)

/-- Definitional expansion of `markovPairMeasure`. -/
theorem markovPairMeasure_def [MeasurableSpace α] (μ : α → ℝ) (p : Matrix α α ℝ) :
    markovPairMeasure μ p =
      ∑ i : α, ∑ j : α, ENNReal.ofReal (μ i * p i j) • Measure.dirac (i, j) := rfl

/-- Singleton mass of `markovPairMeasure μ p` at `(i, j)`. -/
@[simp, grind =]
theorem markovPairMeasure_singleton [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : α → ℝ) (p : Matrix α α ℝ) (i j : α) :
    markovPairMeasure μ p {(i, j)} = ENNReal.ofReal (μ i * p i j) := by
  classical
  rw [markovPairMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  · rw [FunLike.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single j (fun j' _ hj' ↦ ?_) (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    · rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
    · have hne : (i, j') ≠ (i, j) := fun h ↦ hj' (congrArg Prod.snd h)
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne), mul_zero]
  · rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have hne : (i', j') ≠ (i, j) := fun h ↦ hi' (congrArg Prod.fst h)
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne), mul_zero]

/-- `markovPairMeasure μ p` is a probability measure whenever `IsProbDist μ` and
`IsStochasticMatrix p`. -/
theorem isProbabilityMeasure_markovPairMeasure [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : α → ℝ} {p : Matrix α α ℝ} (hμ : IsProbDist μ) (hp : IsStochasticMatrix p) :
    IsProbabilityMeasure (markovPairMeasure μ p) := by
  refine ⟨?_⟩
  classical
  have huniv : (Set.univ : Set (α × α)) =
      ((Finset.univ : Finset (α × α)) : Set (α × α)) := by simp
  rw [huniv, ← sum_measure_singleton_eq, Fintype.sum_prod_type]
  calc ∑ x : α, ∑ y : α, markovPairMeasure μ p {(x, y)}
      = ∑ x : α, ∑ y : α, ENNReal.ofReal (μ x * p x y) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
            markovPairMeasure_singleton μ p x y
    _ = ∑ x : α, ENNReal.ofReal (∑ y : α, μ x * p x y) := by
          refine Finset.sum_congr rfl fun x _ ↦
            (ENNReal.ofReal_sum_of_nonneg fun y _ ↦
              mul_nonneg (hμ.nonneg x) (hp.nonneg x y)).symm
    _ = ENNReal.ofReal (∑ x : α, ∑ y : α, μ x * p x y) :=
          (ENNReal.ofReal_sum_of_nonneg fun x _ ↦
            Finset.sum_nonneg fun y _ ↦ mul_nonneg (hμ.nonneg x) (hp.nonneg x y)).symm
    _ = 1 := by
          have hsum : ∑ x : α, ∑ y : α, μ x * p x y = 1 := by
            simp_rw [← Finset.mul_sum, hp.row_sum, mul_one, hμ.sum_eq_one]
          rw [hsum, ENNReal.ofReal_one]

/-- Markov Kullback–Leibler divergence `d_KL(p, P)` under stationary/initial weights `μ` on `α × α`,
taking values in `ℝ≥0∞` so unsupported transitions evaluate to `∞`. -/
noncomputable def markovKLDiv [MeasurableSpace α] (μ : α → ℝ) (p P : Matrix α α ℝ) : ℝ≥0∞ :=
  klDiv (markovPairMeasure μ p) (markovPairMeasure μ P)

/-- Definitional expansion of `markovKLDiv`. -/
theorem markovKLDiv_def [MeasurableSpace α] (μ : α → ℝ) (p P : Matrix α α ℝ) :
    markovKLDiv μ p P = klDiv (markovPairMeasure μ p) (markovPairMeasure μ P) := rfl

/-- `markovKLDiv μ P P = 0` for any `μ` and `P`. -/
@[simp]
theorem markovKLDiv_self [MeasurableSpace α] (μ : α → ℝ) (P : Matrix α α ℝ) :
    markovKLDiv μ P P = 0 := by
  have : IsFiniteMeasure (markovPairMeasure μ P) := by
    refine ⟨?_⟩
    rw [markovPairMeasure_def, FunLike.coe_sum, Finset.sum_apply]
    refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine ENNReal.sum_lt_top.mpr fun j _ ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.ofReal_lt_top
  exact klDiv_self _

/-- If `P i j ≤ 0` while `0 < μ i * p i j`, then `markovKLDiv μ p P = ∞`. -/
theorem markovKLDiv_eq_top_of_pos_of_nonpos [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : α → ℝ} {p P : Matrix α α ℝ} {i j : α}
    (hP : P i j ≤ 0) (hμ : 0 ≤ μ i) (hp : 0 < μ i * p i j) :
    markovKLDiv μ p P = ∞ := by
  refine klDiv_of_not_ac fun hac ↦ ?_
  have h0 : markovPairMeasure μ P {(i, j)} = 0 := by
    rw [markovPairMeasure_singleton]
    exact ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos hμ hP)
  have h1 := hac h0
  rw [markovPairMeasure_singleton, ENNReal.ofReal_eq_zero] at h1
  linarith

/-- Explicit finite sum formula for `markovKLDiv μ p P` when `μ i * p i j = 0` wherever
`P i j = 0`. -/
theorem markovKLDiv_eq_ofReal_sum [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : α → ℝ} {p P : Matrix α α ℝ} (hμ : IsProbDist μ) (hp : IsStochasticMatrix p)
    (hP : IsStochasticMatrix P) (hsupp : ∀ i j, P i j = 0 → μ i * p i j = 0) :
    markovKLDiv μ p P = ENNReal.ofReal
      (∑ i : α, ∑ j : α, μ i * p i j * Real.log (p i j / P i j)) := by
  have : IsProbabilityMeasure (markovPairMeasure μ p) :=
    isProbabilityMeasure_markovPairMeasure hμ hp
  have : IsProbabilityMeasure (markovPairMeasure μ P) :=
    isProbabilityMeasure_markovPairMeasure hμ hP
  have hreal : ∀ (q : Matrix α α ℝ), IsStochasticMatrix q → ∀ i j : α,
      (markovPairMeasure μ q).real {(i, j)} = μ i * q i j := fun q hq i j ↦ by
    rw [Measure.real, markovPairMeasure_singleton,
      ENNReal.toReal_ofReal (mul_nonneg (hμ.nonneg i) (hq.nonneg i j))]
  rw [markovKLDiv_def,
    Measure.klDiv_eq_ofReal_relEntropy_add_mass_correction_of_real_singleton
      (markovPairMeasure μ p) (markovPairMeasure μ P)
      (Matrix.of fun i j ↦ μ i * p i j) (Matrix.of fun i j ↦ μ i * P i j)
      (hreal p hp) (hreal P hP) (fun i j h0 ↦ by
        simp only [Matrix.of_apply, mul_eq_zero] at h0 ⊢
        rcases h0 with hμ0 | hP0
        · exact Or.inl hμ0
        · exact mul_eq_zero.mp (hsupp i j hP0))]
  simp only [probReal_univ, add_sub_cancel_right, Matrix.relEntropy_def, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h0 : μ i * p i j = 0
  · simp [h0]
  · have hμ_pos : 0 < μ i := lt_of_le_of_ne (hμ.nonneg i) (fun h ↦ h0 (by simp [← h]))
    have hp_pos : 0 < p i j := lt_of_le_of_ne (hp.nonneg i j) (fun h ↦ h0 (by simp [← h]))
    have hP_pos : 0 < P i j :=
      lt_of_le_of_ne (hP.nonneg i j) (fun h ↦ h0 (hsupp i j h.symm))
    rw [Real.log_mul hμ_pos.ne' hp_pos.ne', Real.log_mul hμ_pos.ne' hP_pos.ne',
      Real.log_div hp_pos.ne' hP_pos.ne']
    ring

/-- Zero characterization for `markovKLDiv μ p P`: `markovKLDiv μ p P = 0` iff
`μ i * p i j = μ i * P i j` for all `i, j : α`. -/
theorem markovKLDiv_eq_zero_iff [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : α → ℝ} {p P : Matrix α α ℝ} (hμ : IsProbDist μ) (hp : IsStochasticMatrix p)
    (hP : IsStochasticMatrix P) :
    markovKLDiv μ p P = 0 ↔ ∀ i j, μ i * p i j = μ i * P i j := by
  have : IsProbabilityMeasure (markovPairMeasure μ p) :=
    isProbabilityMeasure_markovPairMeasure hμ hp
  have : IsProbabilityMeasure (markovPairMeasure μ P) :=
    isProbabilityMeasure_markovPairMeasure hμ hP
  rw [markovKLDiv_def, klDiv_eq_zero_iff, Measure.ext_iff_singleton]
  simp only [Prod.forall, markovPairMeasure_singleton]
  refine forall₂_congr fun i j ↦ ?_
  exact ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (hμ.nonneg i) (hp.nonneg i j))
    (mul_nonneg (hμ.nonneg i) (hP.nonneg i j))

end ShiftInvariantAndKL

/-! ### 3. Matrix Markov kernel bridge and finite-path product law -/

section MatrixKernelBridge

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Canonical Markov kernel associated with a real row-stochastic matrix `P`. -/
noncomputable def markovKernelOfMatrix (P : Matrix α α ℝ) (hP : IsStochasticMatrix P) :
    Kernel α α :=
  Matrix.rowStochastic.toKernel hP.toRowStochastic

instance instIsMarkovKernel_markovKernelOfMatrix (P : Matrix α α ℝ) (hP : IsStochasticMatrix P) :
    IsMarkovKernel (markovKernelOfMatrix P hP) :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel hP.toRowStochastic))

@[simp]
theorem markovKernelOfMatrix_apply_singleton (P : Matrix α α ℝ) (hP : IsStochasticMatrix P)
    (a b : α) :
    markovKernelOfMatrix P hP a {b} = ENNReal.ofReal (P a b) := by
  rw [markovKernelOfMatrix, Matrix.rowStochastic.toKernel_apply_singleton,
    ← ENNReal.ofReal_coe_nnreal]
  exact congrArg ENNReal.ofReal (IsStochasticMatrix.coe_toRowStochastic_apply hP a b)

@[simp]
theorem markovKernelOfMatrix_real_singleton (P : Matrix α α ℝ) (hP : IsStochasticMatrix P)
    (a b : α) :
    (markovKernelOfMatrix P hP a).real {b} = P a b := by
  rw [Measure.real, markovKernelOfMatrix_apply_singleton, ENNReal.toReal_ofReal (hP.nonneg a b)]

/-- Finite-prefix singleton probability of `markovChainLaw` equals the Markov product formula. -/
theorem markovChainLaw_prefix_singleton_eq_ofReal
    (ν : α → ℝ) (hν : IsProbDist ν) (P : Matrix α α ℝ) (hP : IsStochasticMatrix P)
    (m : ℕ) (y : Fin (m + 1) → α) :
    ((markovChainLaw hν.toPMF.toMeasure (markovKernelOfMatrix P hP)).map
      (fun x (i : Fin (m + 1)) ↦ x i.val)) {y} =
      ENNReal.ofReal (ν (y 0) * ∏ i : Fin m, P (y i.castSucc) (y i.succ)) := by
  rw [markovChainLaw_map_prefix_apply_singleton]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    IsProbDist.toPMF_apply, markovKernelOfMatrix_apply_singleton]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hP.nonneg _ _),
    ← ENNReal.ofReal_mul (hν.nonneg _)]

end MatrixKernelBridge

/-! ### 4. The Markovian Sanov rate functional `markovSanovRate` -/

section RateFunctionalFinite

variable {α : Type*} [MeasurableSpace α]

private noncomputable def markovCompProdProb (κ : Kernel α α) [IsMarkovKernel κ]
    (θ : ProbabilityMeasure (α × α)) : ProbabilityMeasure (α × α) :=
  ⟨((θ : Measure (α × α)).map Prod.fst ⊗ₘ κ), ⟨by simp⟩⟩

private lemma markovCompProdProb_real_singleton [Fintype α] [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ]
    (θ : ProbabilityMeasure (α × α)) (i j : α) :
    (markovCompProdProb κ θ : Measure (α × α)).real {(i, j)} =
      (∑ k : α, (θ : Measure (α × α)).real {(i, k)}) * (κ i).real {j} := by
  classical
  have hmeas : ((θ : Measure (α × α)).map Prod.fst ⊗ₘ κ) {(i, j)} =
      ((θ : Measure (α × α)).map Prod.fst) {i} * κ i {j} := by
    rw [← Set.singleton_prod_singleton,
      Measure.compProd_apply_prod (measurableSet_singleton i) (measurableSet_singleton j),
      Measure.restrict_singleton, lintegral_smul_measure,
      lintegral_dirac' _ (Kernel.measurable_coe κ (measurableSet_singleton j)),
      smul_eq_mul, mul_comm]
  have hfst : ((θ : Measure (α × α)).map Prod.fst).real {i} =
      ∑ k : α, (θ : Measure (α × α)).real {(i, k)} := by
    rw [Measure.real, Measure.map_apply measurable_fst (measurableSet_singleton i)]
    have hpre : Prod.fst ⁻¹' ({i} : Set α) =
        ((Finset.univ.image fun k : α ↦ (i, k) : Finset (α × α)) : Set (α × α)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hpre, ← sum_measure_singleton_eq,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    exact Finset.sum_image (fun k₁ _ k₂ _ h ↦ congrArg Prod.snd h)
  have hcoe : (markovCompProdProb κ θ : Measure (α × α)) =
      ((θ : Measure (α × α)).map Prod.fst ⊗ₘ κ) := rfl
  rw [Measure.real, hcoe, hmeas, ENNReal.toReal_mul, ← hfst]
  rfl

private lemma continuous_markovCompProdProb [Finite α] [MeasurableSingletonClass α]
    [TopologicalSpace α] [DiscreteTopology α] [BorelSpace α]
    (κ : Kernel α α) [IsMarkovKernel κ] :
    Continuous (markovCompProdProb κ) := by
  have : Fintype α := Fintype.ofFinite α
  rw [continuous_iff_continuousAt]
  intro θ
  refine tendsto_probabilityMeasure_of_forall_singleton fun ⟨i, j⟩ ↦ ?_
  simp_rw [markovCompProdProb_real_singleton]
  exact ((tendsto_finsetSum Finset.univ fun k _ ↦
    (continuous_measureReal_singleton (i, k)).tendsto θ).mul_const _)

private lemma lowerSemicontinuous_compl_indicator_top {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsClosed s) :
    LowerSemicontinuous (Set.indicator sᶜ (fun _ : X ↦ (∞ : ℝ≥0∞))) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  by_cases hy : y = ∞
  · subst hy
    have heq : Set.indicator sᶜ (fun _ : X ↦ (∞ : ℝ≥0∞)) ⁻¹' Set.Ioi ∞ = ∅ := by
      ext x; simp
    rw [heq]; exact isOpen_empty
  · have heq : Set.indicator sᶜ (fun _ : X ↦ (∞ : ℝ≥0∞)) ⁻¹' Set.Ioi y = sᶜ := by
      ext x
      by_cases hx : x ∈ s
      · simp [hx]
      · simp [hx, lt_top_iff_ne_top.mpr hy]
    rw [heq]; exact hs.isOpen_compl

end RateFunctionalFinite

section RateFunctionalFintype

variable {α : Type*} [Fintype α] [MeasurableSpace α]

/-- The Markovian Sanov rate functional on `ProbabilityMeasure (α × α)`:
`J(θ) = klDiv θ ((θ.map Prod.fst) ⊗ₘ κ)` when `θ` is shift-invariant, and `∞` otherwise. -/
noncomputable def markovSanovRate (κ : Kernel α α)
    (θ : ProbabilityMeasure (α × α)) : ℝ≥0∞ :=
  have := Classical.propDecidable (IsShiftInvariantPair θ)
  if IsShiftInvariantPair θ then
    klDiv (θ : Measure (α × α)) ((θ : Measure (α × α)).map Prod.fst ⊗ₘ κ)
  else ∞

/-- Definitional expansion of `markovSanovRate`. -/
theorem markovSanovRate_def (κ : Kernel α α)
    (θ : ProbabilityMeasure (α × α)) :
    markovSanovRate κ θ =
      have := Classical.propDecidable (IsShiftInvariantPair θ)
      if IsShiftInvariantPair θ then
        klDiv (θ : Measure (α × α)) ((θ : Measure (α × α)).map Prod.fst ⊗ₘ κ)
      else ∞ := rfl

@[simp]
theorem markovSanovRate_of_isShiftInvariantPair (κ : Kernel α α)
    {θ : ProbabilityMeasure (α × α)} (hθ : IsShiftInvariantPair θ) :
    markovSanovRate κ θ =
      klDiv (θ : Measure (α × α)) ((θ : Measure (α × α)).map Prod.fst ⊗ₘ κ) := by
  rw [markovSanovRate_def]
  exact ite_eq_left_of_eq_true _ _ (eq_true hθ)

@[simp]
theorem markovSanovRate_of_not_isShiftInvariantPair (κ : Kernel α α)
    {θ : ProbabilityMeasure (α × α)} (hθ : ¬ IsShiftInvariantPair θ) :
    markovSanovRate κ θ = ∞ := by
  rw [markovSanovRate_def]
  exact ite_eq_right_of_eq_false _ _ (eq_false hθ)

/-- Matrix-parameterized Markovian Sanov rate functional. -/
noncomputable def markovSanovRateMatrix [DecidableEq α] [MeasurableSingletonClass α]
    (P : Matrix α α ℝ) (hP : IsStochasticMatrix P) (θ : ProbabilityMeasure (α × α)) : ℝ≥0∞ :=
  markovSanovRate (markovKernelOfMatrix P hP) θ

/-- Definitional expansion of `markovSanovRateMatrix`. -/
theorem markovSanovRateMatrix_def [DecidableEq α] [MeasurableSingletonClass α]
    (P : Matrix α α ℝ) (hP : IsStochasticMatrix P) (θ : ProbabilityMeasure (α × α)) :
    markovSanovRateMatrix P hP θ = markovSanovRate (markovKernelOfMatrix P hP) θ := rfl

/-- **Goodness of `markovSanovRate`**: on a finite discrete Borel space `α`, `markovSanovRate κ`
is lower semicontinuous and a good rate function on `ProbabilityMeasure (α × α)`. -/
theorem isGoodRateFunction_markovSanovRate [MeasurableSingletonClass α] [TopologicalSpace α]
    [DiscreteTopology α] [BorelSpace α] (κ : Kernel α α) [IsMarkovKernel κ] :
    IsGoodRateFunction (markovSanovRate κ) := by
  refine isGoodRateFunction_of_lowerSemicontinuous ?_
  have hsplit : markovSanovRate κ = fun θ : ProbabilityMeasure (α × α) ↦
      klDiv (θ : Measure (α × α)) (markovCompProdProb κ θ : Measure (α × α)) +
        Set.indicator {τ : ProbabilityMeasure (α × α) | IsShiftInvariantPair τ}ᶜ
          (fun _ ↦ (∞ : ℝ≥0∞)) θ := by
    ext θ
    by_cases hθ : IsShiftInvariantPair θ
    · rw [markovSanovRate_of_isShiftInvariantPair κ hθ,
        Set.indicator_of_notMem (by simpa using hθ), add_zero]
      rfl
    · rw [markovSanovRate_of_not_isShiftInvariantPair κ hθ,
        Set.indicator_of_mem (by simpa using hθ), add_top]
  rw [hsplit]
  refine LowerSemicontinuous.add ?_ ?_
  · exact TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
      (continuous_id.prodMk (continuous_markovCompProdProb κ))
  · exact lowerSemicontinuous_compl_indicator_top (isClosed_setOf_isShiftInvariantPair (α := α))

/-- Every shift-invariant pair measure `θ` admits a stationary pair `(μ, p)` realizing
`θ {(i, j)} = μ i * p i j`. -/
theorem exists_stationary_of_isShiftInvariantPair [MeasurableSingletonClass α]
    (P : Matrix α α ℝ) (hP : IsStochasticMatrix P)
    {θ : ProbabilityMeasure (α × α)} (hθ : IsShiftInvariantPair θ) :
    ∃ (μ : α → ℝ) (p : Matrix α α ℝ),
      IsProbDist μ ∧ IsStochasticMatrix p ∧ IsStationaryMeasure p μ ∧
      (∀ i j, (θ : Measure (α × α)).real {(i, j)} = μ i * p i j) := by
  classical
  let μ : α → ℝ := fun i ↦ ∑ j : α, (θ : Measure (α × α)).real {(i, j)}
  let p : Matrix α α ℝ := Matrix.of fun i j ↦
    if μ i = 0 then P i j else (θ : Measure (α × α)).real {(i, j)} / μ i
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ Finset.sum_nonneg fun j _ ↦ measureReal_nonneg
  have hμ_sum : ∑ i : α, μ i = 1 := by
    have huniv : (Set.univ : Set (α × α)) =
        ((Finset.univ : Finset (α × α)) : Set (α × α)) := by simp
    have hprob : (θ : Measure (α × α)).real Set.univ = 1 := by
      rw [Measure.real, measure_univ, ENNReal.toReal_one]
    rw [← hprob, huniv, Measure.real_def, ← sum_measure_singleton_eq, Fintype.sum_prod_type,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)).symm
  have hμ : IsProbDist μ := ⟨hμ_nn, hμ_sum⟩
  have hp_nn : ∀ i j, 0 ≤ p i j := fun i j ↦ by
    by_cases hi : μ i = 0
    · simp [p, hi, hP.nonneg i j]
    · simp only [p, Matrix.of_apply, hi, ↓reduceIte]
      exact div_nonneg measureReal_nonneg (hμ_nn i)
  have hp_row : ∀ i, ∑ j : α, p i j = 1 := fun i ↦ by
    by_cases hi : μ i = 0
    · simp [p, hi, hP.row_sum i]
    · simp only [p, Matrix.of_apply, hi, ↓reduceIte, ← Finset.sum_div]
      exact div_self hi
  have hp : IsStochasticMatrix p := ⟨hp_nn, hp_row⟩
  have hmul : ∀ i j, (θ : Measure (α × α)).real {(i, j)} = μ i * p i j := fun i j ↦ by
    by_cases hi : μ i = 0
    · have hle : (θ : Measure (α × α)).real {(i, j)} ≤ μ i :=
        Finset.single_le_sum (f := fun k : α ↦ (θ : Measure (α × α)).real {(i, k)})
          (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ j)
      have h0 : (θ : Measure (α × α)).real {(i, j)} = 0 :=
        le_antisymm (hle.trans_eq hi) measureReal_nonneg
      simp [hi, h0]
    · simp [p, hi, mul_div_cancel₀ _ hi]
  have hstat : IsStationaryMeasure p μ := by
    rw [isStationaryMeasure_iff]
    ext j
    simp only [vecMul, dotProduct]
    have hsum_eq : ∑ i : α, μ i * p i j = ∑ i : α, (θ : Measure (α × α)).real {(i, j)} :=
      Finset.sum_congr rfl fun i _ ↦ (hmul i j).symm
    rw [hsum_eq, hθ j]
  exact ⟨μ, p, hμ, hp, hstat, hmul⟩

/-- Identifying `markovSanovRateMatrix P hP θ` with `markovKLDiv μ p P` whenever `θ` is realized
by `(μ, p)`. -/
theorem markovSanovRateMatrix_eq_markovKLDiv [DecidableEq α] [MeasurableSingletonClass α]
    (P : Matrix α α ℝ) (hP : IsStochasticMatrix P)
    {θ : ProbabilityMeasure (α × α)} (hθ : IsShiftInvariantPair θ)
    {μ : α → ℝ} (_hμ : IsProbDist μ) {p : Matrix α α ℝ} (hp : IsStochasticMatrix p)
    (hmul : ∀ i j, (θ : Measure (α × α)).real {(i, j)} = μ i * p i j) :
    markovSanovRateMatrix P hP θ = markovKLDiv μ p P := by
  classical
  rw [markovSanovRateMatrix_def, markovSanovRate_of_isShiftInvariantPair _ hθ, markovKLDiv_def]
  have h1 : (θ : Measure (α × α)) = markovPairMeasure μ p := by
    apply Measure.ext_iff_singleton.mpr
    rintro ⟨i, j⟩
    rw [markovPairMeasure_singleton, ← hmul i j, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h2 : ((θ : Measure (α × α)).map Prod.fst ⊗ₘ markovKernelOfMatrix P hP) =
      markovPairMeasure μ P := by
    apply Measure.ext_iff_singleton.mpr
    rintro ⟨i, j⟩
    change (markovCompProdProb (markovKernelOfMatrix P hP) θ : Measure (α × α)) {(i, j)} =
      markovPairMeasure μ P {(i, j)}
    rw [markovPairMeasure_singleton,
      ← ENNReal.ofReal_toReal (measure_ne_top
        (markovCompProdProb (markovKernelOfMatrix P hP) θ : Measure (α × α)) {(i, j)})]
    congr 1
    rw [← Measure.real_def, markovCompProdProb_real_singleton,
      markovKernelOfMatrix_real_singleton]
    have hrow : ∑ k : α, (θ : Measure (α × α)).real {(i, k)} = μ i := by
      simp_rw [hmul, ← Finset.mul_sum, hp.row_sum, mul_one]
    rw [hrow]
  rw [h2, h1]

/-- Convexity of `θ ↦ (markovSanovRate κ θ).toReal` on its effective domain. -/
theorem convex_markovSanovRate_toReal [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ] :
    ∀ ⦃θ₁ θ₂ : ProbabilityMeasure (α × α)⦄,
      markovSanovRate κ θ₁ ≠ ∞ → markovSanovRate κ θ₂ ≠ ∞ →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ ⦃θ : ProbabilityMeasure (α × α)⦄,
        (∀ i j, (θ : Measure (α × α)).real {(i, j)} =
          a * (θ₁ : Measure (α × α)).real {(i, j)} +
            b * (θ₂ : Measure (α × α)).real {(i, j)}) →
        (markovSanovRate κ θ).toReal ≤
          a * (markovSanovRate κ θ₁).toReal + b * (markovSanovRate κ θ₂).toReal := by
  classical
  intro θ₁ θ₂ h₁ h₂ a b ha hb hab θ hmix
  have hinv₁ : IsShiftInvariantPair θ₁ := by
    by_contra hc
    exact h₁ (markovSanovRate_of_not_isShiftInvariantPair κ hc)
  have hinv₂ : IsShiftInvariantPair θ₂ := by
    by_contra hc
    exact h₂ (markovSanovRate_of_not_isShiftInvariantPair κ hc)
  have hinv : IsShiftInvariantPair θ := fun j ↦ by
    simp_rw [hmix, Finset.sum_add_distrib, ← Finset.mul_sum, hinv₁ j, hinv₂ j]
  let P : α → α → ℝ := fun i j ↦ (κ i).real {j}
  have hP : IsStochasticMatrix P := by
    refine ⟨fun _ _ ↦ measureReal_nonneg, fun i ↦ ?_⟩
    have huniv : (Set.univ : Set α) = ((Finset.univ : Finset α) : Set α) := by simp
    have h1 : (κ i).real Set.univ = 1 := by rw [Measure.real, measure_univ, ENNReal.toReal_one]
    rw [← h1, huniv, Measure.real_def, ← sum_measure_singleton_eq,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    rfl
  let μ₁ : α → ℝ := fun i ↦ ∑ j : α, (θ₁ : Measure (α × α)).real {(i, j)}
  let μ₂ : α → ℝ := fun i ↦ ∑ j : α, (θ₂ : Measure (α × α)).real {(i, j)}
  let μ : α → ℝ := fun i ↦ a * μ₁ i + b * μ₂ i
  have hμ_eq : ∀ i, ∑ j : α, (θ : Measure (α × α)).real {(i, j)} = μ i := fun i ↦ by
    simp_rw [hmix, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have hsupp₁ : ∀ i j, P i j = 0 → (θ₁ : Measure (α × α)).real {(i, j)} = 0 := by
    intro i j hP0
    by_contra hne
    have hrate1 : klDiv (θ₁ : Measure (α × α)) ((θ₁ : Measure (α × α)).map Prod.fst ⊗ₘ κ) ≠ ∞ := by
      rwa [← markovSanovRate_of_isShiftInvariantPair κ hinv₁]
    have hac : (θ₁ : Measure (α × α)) ≪ ((θ₁ : Measure (α × α)).map Prod.fst ⊗ₘ κ) :=
      (klDiv_ne_top_iff.1 hrate1).1
    have hzero : ((θ₁ : Measure (α × α)).map Prod.fst ⊗ₘ κ) {(i, j)} = 0 := by
      have hcomp := markovCompProdProb_real_singleton κ θ₁ i j
      have hcoe : (markovCompProdProb κ θ₁ : Measure (α × α)) =
          ((θ₁ : Measure (α × α)).map Prod.fst ⊗ₘ κ) := rfl
      rw [hcoe, show (κ i).real {j} = P i j from rfl, hP0, mul_zero, Measure.real,
        ENNReal.toReal_eq_zero_iff] at hcomp
      exact hcomp.resolve_right (measure_ne_top _ _)
    have h1_zero := hac hzero
    exact hne (by simp [Measure.real, h1_zero])
  have hsupp₂ : ∀ i j, P i j = 0 → (θ₂ : Measure (α × α)).real {(i, j)} = 0 := by
    intro i j hP0
    by_contra hne
    have hrate2 : klDiv (θ₂ : Measure (α × α)) ((θ₂ : Measure (α × α)).map Prod.fst ⊗ₘ κ) ≠ ∞ := by
      rwa [← markovSanovRate_of_isShiftInvariantPair κ hinv₂]
    have hac : (θ₂ : Measure (α × α)) ≪ ((θ₂ : Measure (α × α)).map Prod.fst ⊗ₘ κ) :=
      (klDiv_ne_top_iff.1 hrate2).1
    have hzero : ((θ₂ : Measure (α × α)).map Prod.fst ⊗ₘ κ) {(i, j)} = 0 := by
      have hcomp := markovCompProdProb_real_singleton κ θ₂ i j
      have hcoe : (markovCompProdProb κ θ₂ : Measure (α × α)) =
          ((θ₂ : Measure (α × α)).map Prod.fst ⊗ₘ κ) := rfl
      rw [hcoe, show (κ i).real {j} = P i j from rfl, hP0, mul_zero, Measure.real,
        ENNReal.toReal_eq_zero_iff] at hcomp
      exact hcomp.resolve_right (measure_ne_top _ _)
    have h2_zero := hac hzero
    exact hne (by simp [Measure.real, h2_zero])
  have hrate_klFun : ∀ (τ : ProbabilityMeasure (α × α)) (m : α → ℝ),
      IsShiftInvariantPair τ →
      (∀ i, ∑ j : α, (τ : Measure (α × α)).real {(i, j)} = m i) →
      (∀ i j, P i j = 0 → (τ : Measure (α × α)).real {(i, j)} = 0) →
      (markovSanovRate κ τ).toReal =
        ∑ i : α, ∑ j : α, (m i * P i j) *
          klFun ((τ : Measure (α × α)).real {(i, j)} / (m i * P i j)) := by
    intro τ m hinvτ hmτ hsuppτ
    rw [markovSanovRate_of_isShiftInvariantPair κ hinvτ]
    have hcomp_nz : ∀ x : α × α,
        ((τ : Measure (α × α)).map Prod.fst ⊗ₘ κ) {x} = 0 →
          (τ : Measure (α × α)) {x} = 0 := by
      rintro ⟨i, j⟩ hx
      have hreal : (markovCompProdProb κ τ : Measure (α × α)).real {(i, j)} = 0 := by
        rw [Measure.real, show (markovCompProdProb κ τ : Measure (α × α)) =
          ((τ : Measure (α × α)).map Prod.fst ⊗ₘ κ) from rfl, hx, ENNReal.toReal_zero]
      rw [markovCompProdProb_real_singleton, hmτ i, show (κ i).real {j} = P i j from rfl,
        mul_eq_zero] at hreal
      rcases hreal with hm0 | hP0
      · have hle : (τ : Measure (α × α)).real {(i, j)} ≤ m i :=
          (hmτ i) ▸ Finset.single_le_sum (f := fun k : α ↦ (τ : Measure (α × α)).real {(i, k)})
            (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ j)
        have h0 : (τ : Measure (α × α)).real {(i, j)} = 0 :=
          le_antisymm (hle.trans_eq hm0) measureReal_nonneg
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0
        exact h0.resolve_right (measure_ne_top _ _)
      · have h0 := hsuppτ i j hP0
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0
        exact h0.resolve_right (measure_ne_top _ _)
    have hac : (τ : Measure (α × α)) ≪ ((τ : Measure (α × α)).map Prod.fst ⊗ₘ κ) := by
      intro s hs0
      have hs_eq : s =
          ((Finset.univ.filter (fun x : α × α ↦ x ∈ s) : Finset (α × α)) : Set (α × α)) := by
        ext x; simp
      rw [hs_eq, ← sum_measure_singleton_eq]
      refine Finset.sum_eq_zero fun x hx ↦ hcomp_nz x ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact measure_mono_null (Set.singleton_subset_iff.mpr hx) hs0
    rw [klDiv_eq_lintegral_klFun_of_ac hac, lintegral_fintype, Fintype.sum_prod_type]
    rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.sum_ne_top.mpr fun j _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.toReal_sum
      (fun j _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomp_real : (((τ : Measure (α × α)).map Prod.fst ⊗ₘ κ) {(i, j)}).toReal =
        m i * P i j := by
      change (markovCompProdProb κ τ : Measure (α × α)).real {(i, j)} = m i * P i j
      rw [markovCompProdProb_real_singleton, hmτ i]
    by_cases h0 : ((τ : Measure (α × α)).map Prod.fst ⊗ₘ κ) {(i, j)} = 0
    · have hτ0 := hcomp_nz (i, j) h0
      have hmP0 : m i * P i j = 0 := by rw [← hcomp_real, h0, ENNReal.toReal_zero]
      simp [h0, hmP0]
    · have hm_nn : 0 ≤ m i :=
        (hmτ i) ▸ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      have hkl : 0 ≤ klFun ((τ : Measure (α × α)).real {(i, j)} / (m i * P i j)) :=
        klFun_nonneg (div_nonneg measureReal_nonneg (mul_nonneg hm_nn (hP.nonneg i j)))
      rw [Measure.rnDeriv_eq_measure_singleton_div h0 (measure_ne_top _ _),
        ENNReal.toReal_mul, ENNReal.toReal_div, hcomp_real, ← Measure.real_def,
        ENNReal.toReal_ofReal hkl, mul_comm]
  rw [hrate_klFun θ μ hinv hμ_eq (fun i j hP0 ↦ by
      rw [hmix i j, hsupp₁ i j hP0, hsupp₂ i j hP0, mul_zero, mul_zero, add_zero]),
    hrate_klFun θ₁ μ₁ hinv₁ (fun _ ↦ rfl) hsupp₁,
    hrate_klFun θ₂ μ₂ hinv₂ (fun _ ↦ rfl) hsupp₂]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set u₁ := μ₁ i * P i j
  set u₂ := μ₂ i * P i j
  set v₁ := (θ₁ : Measure (α × α)).real {(i, j)}
  set v₂ := (θ₂ : Measure (α × α)).real {(i, j)}
  have hu₁ : 0 ≤ u₁ := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (hP.nonneg i j)
  have hu₂ : 0 ≤ u₂ := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (hP.nonneg i j)
  have hv₁ : 0 ≤ v₁ := measureReal_nonneg
  have hv₂ : 0 ≤ v₂ := measureReal_nonneg
  have hum : μ i * P i j = a * u₁ + b * u₂ := by simp only [μ, u₁, u₂]; ring
  have hvm : (θ : Measure (α × α)).real {(i, j)} = a * v₁ + b * v₂ := hmix i j
  rw [hum, hvm]
  have huv₁ : u₁ = 0 → v₁ = 0 := fun hu ↦ by
    rcases mul_eq_zero.mp hu with hμ0 | hP0
    · have hle : v₁ ≤ μ₁ i :=
        Finset.single_le_sum (f := fun k : α ↦ (θ₁ : Measure (α × α)).real {(i, k)})
          (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ j)
      exact le_antisymm (hle.trans_eq hμ0) measureReal_nonneg
    · exact hsupp₁ i j hP0
  have huv₂ : u₂ = 0 → v₂ = 0 := fun hu ↦ by
    rcases mul_eq_zero.mp hu with hμ0 | hP0
    · have hle : v₂ ≤ μ₂ i :=
        Finset.single_le_sum (f := fun k : α ↦ (θ₂ : Measure (α × α)).real {(i, k)})
          (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ j)
      exact le_antisymm (hle.trans_eq hμ0) measureReal_nonneg
    · exact hsupp₂ i j hP0
  by_cases ha0 : a = 0
  · subst ha0; rw [zero_add] at hab; subst hab; simp
  by_cases hb0 : b = 0
  · subst hb0; rw [add_zero] at hab; subst hab; simp
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  rcases hu₁.eq_or_lt with hu₁0 | hu₁_pos <;> rcases hu₂.eq_or_lt with hu₂0 | hu₂_pos
  · have hu₁' : u₁ = 0 := hu₁0.symm
    have hu₂' : u₂ = 0 := hu₂0.symm
    simp [hu₁', hu₂', huv₁ hu₁', huv₂ hu₂']
  · have hu₁' : u₁ = 0 := hu₁0.symm
    have hv₁0 : v₁ = 0 := huv₁ hu₁'
    simp only [hu₁', hv₁0, mul_zero, zero_add]
    rw [mul_div_mul_left _ _ hb_pos.ne']
    ring_nf; exact le_rfl
  · have hu₂' : u₂ = 0 := hu₂0.symm
    have hv₂0 : v₂ = 0 := huv₂ hu₂'
    simp only [hu₂', hv₂0, mul_zero, add_zero]
    rw [mul_div_mul_left _ _ ha_pos.ne']
    ring_nf; exact le_rfl
  · have hden_pos : 0 < a * u₁ + b * u₂ := by positivity
    let t₁ := (a * u₁) / (a * u₁ + b * u₂)
    let t₂ := (b * u₂) / (a * u₁ + b * u₂)
    have ht₁ : 0 ≤ t₁ := by positivity
    have ht₂ : 0 ≤ t₂ := by positivity
    have ht12 : t₁ + t₂ = 1 := by
      simp only [t₁, t₂, ← add_div]
      exact div_self hden_pos.ne'
    have harg : (a * v₁ + b * v₂) / (a * u₁ + b * u₂) = t₁ * (v₁ / u₁) + t₂ * (v₂ / u₂) := by
      simp only [t₁, t₂]
      field_simp [hu₁_pos.ne', hu₂_pos.ne', hden_pos.ne']
    have hconv := convexOn_klFun.2 (Set.mem_Ici.mpr (div_nonneg hv₁ hu₁))
      (Set.mem_Ici.mpr (div_nonneg hv₂ hu₂)) ht₁ ht₂ ht12
    rw [smul_eq_mul, smul_eq_mul, ← harg] at hconv
    have hmul_le := mul_le_mul_of_nonneg_left hconv hden_pos.le
    have h1 : (a * u₁ + b * u₂) * t₁ = a * u₁ := mul_div_cancel₀ _ hden_pos.ne'
    have h2 : (a * u₁ + b * u₂) * t₂ = b * u₂ := mul_div_cancel₀ _ hden_pos.ne'
    calc (a * u₁ + b * u₂) * klFun ((a * v₁ + b * v₂) / (a * u₁ + b * u₂))
        ≤ (a * u₁ + b * u₂) * (t₁ * klFun (v₁ / u₁) + t₂ * klFun (v₂ / u₂)) := hmul_le
      _ = ((a * u₁ + b * u₂) * t₁) * klFun (v₁ / u₁) +
            ((a * u₁ + b * u₂) * t₂) * klFun (v₂ / u₂) := by ring
      _ = a * (u₁ * klFun (v₁ / u₁)) + b * (u₂ * klFun (v₂ / u₂)) := by
          rw [h1, h2]; ring

/-- Finiteness of `markovSanovRate κ` is closed under convex mixtures of pair measures. -/
theorem markovSanovRate_ne_top_of_mix [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ] :
    ∀ ⦃θ₁ θ₂ : ProbabilityMeasure (α × α)⦄,
      markovSanovRate κ θ₁ ≠ ∞ → markovSanovRate κ θ₂ ≠ ∞ →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ ⦃θ : ProbabilityMeasure (α × α)⦄,
        (∀ i j, (θ : Measure (α × α)).real {(i, j)} =
          a * (θ₁ : Measure (α × α)).real {(i, j)} +
            b * (θ₂ : Measure (α × α)).real {(i, j)}) →
        markovSanovRate κ θ ≠ ∞ := by
  classical
  intro θ₁ θ₂ h₁ h₂ a b ha hb _ θ hmix
  have hinv₁ : IsShiftInvariantPair θ₁ := by
    by_contra hc; exact h₁ (markovSanovRate_of_not_isShiftInvariantPair κ hc)
  have hinv₂ : IsShiftInvariantPair θ₂ := by
    by_contra hc; exact h₂ (markovSanovRate_of_not_isShiftInvariantPair κ hc)
  have hinv : IsShiftInvariantPair θ := fun j ↦ by
    simp_rw [hmix, Finset.sum_add_distrib, ← Finset.mul_sum, hinv₁ j, hinv₂ j]
  rw [markovSanovRate_of_isShiftInvariantPair κ hinv]
  have hac₁ : (θ₁ : Measure (α × α)) ≪ ((θ₁ : Measure (α × α)).map Prod.fst ⊗ₘ κ) :=
    (klDiv_ne_top_iff.1 (by rwa [← markovSanovRate_of_isShiftInvariantPair κ hinv₁])).1
  have hac₂ : (θ₂ : Measure (α × α)) ≪ ((θ₂ : Measure (α × α)).map Prod.fst ⊗ₘ κ) :=
    (klDiv_ne_top_iff.1 (by rwa [← markovSanovRate_of_isShiftInvariantPair κ hinv₂])).1
  have hcomp_nz : ∀ x : α × α,
      ((θ : Measure (α × α)).map Prod.fst ⊗ₘ κ) {x} = 0 →
        (θ : Measure (α × α)) {x} = 0 := by
    rintro ⟨i, j⟩ hx
    have hreal : (markovCompProdProb κ θ : Measure (α × α)).real {(i, j)} = 0 := by
      rw [Measure.real, show (markovCompProdProb κ θ : Measure (α × α)) =
        ((θ : Measure (α × α)).map Prod.fst ⊗ₘ κ) from rfl, hx, ENNReal.toReal_zero]
    rw [markovCompProdProb_real_singleton] at hreal
    have hfst : ∑ k : α, (θ : Measure (α × α)).real {(i, k)} =
        a * (∑ k : α, (θ₁ : Measure (α × α)).real {(i, k)}) +
          b * (∑ k : α, (θ₂ : Measure (α × α)).real {(i, k)}) := by
      simp_rw [hmix, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hfst, add_mul, mul_assoc, mul_assoc] at hreal
    have hkill : ∀ (c : ℝ) (τ : ProbabilityMeasure (α × α)),
        0 ≤ c → (τ : Measure (α × α)) ≪ ((τ : Measure (α × α)).map Prod.fst ⊗ₘ κ) →
        c * ((∑ k : α, (τ : Measure (α × α)).real {(i, k)}) * (κ i).real {j}) = 0 →
        c * (τ : Measure (α × α)).real {(i, j)} = 0 := by
      intro c τ hc hac hmul0
      rcases eq_or_lt_of_le hc with rfl | hcpos
      · simp
      · have hmul' : (∑ k : α, (τ : Measure (α × α)).real {(i, k)}) * (κ i).real {j} = 0 :=
          (mul_eq_zero.mp hmul0).resolve_left hcpos.ne'
        have hcomp0 : ((τ : Measure (α × α)).map Prod.fst ⊗ₘ κ) {(i, j)} = 0 := by
          have hc0 := markovCompProdProb_real_singleton κ τ i j
          rw [hmul', Measure.real, ENNReal.toReal_eq_zero_iff] at hc0
          exact hc0.resolve_right (measure_ne_top _ _)
        have hτ0 : (τ : Measure (α × α)).real {(i, j)} = 0 := by
          simp [Measure.real, hac hcomp0]
        rw [hτ0, mul_zero]
    have hp₁ : 0 ≤ a * ((∑ k : α, (θ₁ : Measure (α × α)).real {(i, k)}) * (κ i).real {j}) := by
      positivity
    have hp₂ : 0 ≤ b * ((∑ k : α, (θ₂ : Measure (α × α)).real {(i, k)}) * (κ i).real {j}) := by
      positivity
    have h10 : a * (θ₁ : Measure (α × α)).real {(i, j)} = 0 :=
      hkill a θ₁ ha hac₁ (by linarith)
    have h20 : b * (θ₂ : Measure (α × α)).real {(i, j)} = 0 :=
      hkill b θ₂ hb hac₂ (by linarith)
    have hθ0 : (θ : Measure (α × α)).real {(i, j)} = 0 := by linarith [hmix i j]
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hθ0
    exact hθ0.resolve_right (measure_ne_top _ _)
  have hac : (θ : Measure (α × α)) ≪ ((θ : Measure (α × α)).map Prod.fst ⊗ₘ κ) := by
    intro s hs0
    have hs_eq : s =
        ((Finset.univ.filter (fun x : α × α ↦ x ∈ s) : Finset (α × α)) : Set (α × α)) := by
      ext x; simp
    rw [hs_eq, ← sum_measure_singleton_eq]
    refine Finset.sum_eq_zero fun x hx ↦ hcomp_nz x ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact measure_mono_null (Set.singleton_subset_iff.mpr hx) hs0
  rw [klDiv_eq_lintegral_klFun_of_ac hac, lintegral_fintype]
  exact ENNReal.sum_ne_top.mpr fun x _ ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

/-- Convexity of `markovSanovRate κ` in `ℝ≥0∞`. -/
theorem convex_markovSanovRate [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ] :
    ∀ ⦃θ₁ θ₂ : ProbabilityMeasure (α × α)⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ ⦃θ : ProbabilityMeasure (α × α)⦄,
        (∀ i j, (θ : Measure (α × α)).real {(i, j)} =
          a * (θ₁ : Measure (α × α)).real {(i, j)} +
            b * (θ₂ : Measure (α × α)).real {(i, j)}) →
        markovSanovRate κ θ ≤
          ENNReal.ofReal a * markovSanovRate κ θ₁ + ENNReal.ofReal b * markovSanovRate κ θ₂ := by
  intro θ₁ θ₂ a b ha hb hab θ hmix
  by_cases ha0 : a = 0
  · subst ha0; rw [zero_add] at hab; subst hab
    have heq : θ = θ₂ := ProbabilityMeasure.toMeasure_injective <| by
      apply Measure.ext_iff_singleton.mpr
      rintro ⟨i, j⟩
      have h := hmix i j
      simp only [zero_mul, one_mul, zero_add, Measure.real] at h
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h
    simp [heq]
  by_cases hb0 : b = 0
  · subst hb0; rw [add_zero] at hab; subst hab
    have heq : θ = θ₁ := ProbabilityMeasure.toMeasure_injective <| by
      apply Measure.ext_iff_singleton.mpr
      rintro ⟨i, j⟩
      have h := hmix i j
      simp only [zero_mul, one_mul, add_zero, Measure.real] at h
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h
    simp [heq]
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  by_cases h₁ : markovSanovRate κ θ₁ = ∞
  · rw [h₁, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha_pos).ne', top_add]
    exact le_top
  by_cases h₂ : markovSanovRate κ θ₂ = ∞
  · rw [h₂, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hb_pos).ne', add_top]
    exact le_top
  have hfin := markovSanovRate_ne_top_of_mix κ h₁ h₂ ha hb hab hmix
  have hreal := convex_markovSanovRate_toReal κ h₁ h₂ ha hb hab hmix
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal h₁, ← ENNReal.ofReal_toReal h₂,
    ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_add (mul_nonneg ha ENNReal.toReal_nonneg)
      (mul_nonneg hb ENNReal.toReal_nonneg)]
  exact ENNReal.ofReal_le_ofReal hreal

end RateFunctionalFintype

/-! ### 5. Tilted matrix and finite-horizon exponential pair-sum identity -/

section TiltedMatrix

variable {α : Type*}

/-- Exponentially tilted transition matrix `(P i j) * exp (f (i, j))` for pair potential `f`. -/
noncomputable def tiltedMatrix (P : Matrix α α ℝ) (f : α × α → ℝ) : Matrix α α ℝ :=
  fun i j ↦ P i j * Real.exp (f (i, j))

/-- Definitional expansion of `tiltedMatrix`. -/
theorem tiltedMatrix_def (P : Matrix α α ℝ) (f : α × α → ℝ) :
    tiltedMatrix P f = fun i j ↦ P i j * Real.exp (f (i, j)) := rfl

/-- Entrywise evaluation of `tiltedMatrix`. -/
@[simp, grind =]
theorem tiltedMatrix_apply (P : Matrix α α ℝ) (f : α × α → ℝ) (i j : α) :
    tiltedMatrix P f i j = P i j * Real.exp (f (i, j)) := rfl

/-- Nonnegativity of `tiltedMatrix` whenever `P` has nonnegative entries. -/
theorem tiltedMatrix_nonneg {P : Matrix α α ℝ} (hP : ∀ i j, 0 ≤ P i j) (f : α × α → ℝ)
    (i j : α) : 0 ≤ tiltedMatrix P f i j :=
  mul_nonneg (hP i j) (Real.exp_pos _).le

/-- Exponential tilting preserves irreducibility of a nonnegative matrix. -/
theorem isIrreducible_tiltedMatrix [Finite α] [Nonempty α] {P : Matrix α α ℝ}
    (hP : P.IsIrreducible) (f : α × α → ℝ) : (tiltedMatrix P f).IsIrreducible := by
  classical
  have := Fintype.ofFinite α
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty f
  have hc_pos : 0 < Real.exp m := Real.exp_pos m
  have hdom : ∀ i j, Real.exp m * P i j ≤ tiltedMatrix P f i j := fun i j ↦ by
    rw [tiltedMatrix_apply, mul_comm (Real.exp m)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (Finset.inf'_le f (Finset.mem_univ (i, j)))) (hP.nonneg i j)
  have hpow_dom : ∀ k : ℕ, ∀ i j,
      Real.exp m ^ k * (P ^ k) i j ≤ (tiltedMatrix P f ^ k) i j := by
    intro k
    induction k with
    | zero =>
      intro i j
      simp [Matrix.one_apply]
    | succ k ih =>
      intro i j
      rw [pow_succ P k, pow_succ (tiltedMatrix P f) k, Matrix.mul_apply, Matrix.mul_apply,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      calc Real.exp m ^ (k + 1) * ((P ^ k) i l * P l j)
          = (Real.exp m ^ k * (P ^ k) i l) * (Real.exp m * P l j) := by ring
        _ ≤ (tiltedMatrix P f ^ k) i l * tiltedMatrix P f l j :=
            mul_le_mul (ih i l) (hdom l j) (mul_nonneg hc_pos.le (hP.nonneg l j))
              (pow_apply_nonneg (tiltedMatrix_nonneg hP.nonneg f) k i l)
  rw [Matrix.isIrreducible_iff_exists_pow_pos (tiltedMatrix_nonneg hP.nonneg f)]
  intro i j
  obtain ⟨k, hk, hPk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hP.nonneg).mp hP i j
  exact ⟨k, hk, lt_of_lt_of_le (mul_pos (pow_pos hc_pos k) hPk) (hpow_dom k i j)⟩

private def matPow [Fintype α] [DecidableEq α] (M : α → α → ℝ) (k : ℕ) (i j : α) : ℝ :=
  (Matrix.of M ^ k) i j

private lemma sum_fin_prod_matrix_eq [Fintype α] [DecidableEq α] (M : α → α → ℝ)
    (hM : ∀ a b, 0 ≤ M a b) : ∀ (n : ℕ) (w₀ : α → ℝ≥0∞),
    (∑ u : Fin (n + 2) → α,
      w₀ (u 0) * ∏ k : Fin (n + 1), ENNReal.ofReal (M (u k.castSucc) (u k.succ))) =
      ∑ i : α, w₀ i * ∑ j : α, ENNReal.ofReal (matPow M (n + 1) i j)
  | 0, w₀ => by
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 2 ↦ α))
      (fun p : α × (Fin 1 → α) ↦ w₀ p.1 * ENNReal.ofReal (M p.1 (p.2 0)))
      (fun u ↦ w₀ (u 0) * ∏ k : Fin 1, ENNReal.ofReal (M (u k.castSucc) (u k.succ)))
      (fun ⟨i, v⟩ ↦ by simp)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) α)
      (fun v : Fin 1 → α ↦ ENNReal.ofReal (M i (v 0)))
      (fun j : α ↦ ENNReal.ofReal (matPow M 1 i j))
      (fun v ↦ by simp [matPow])
  | n + 1, w₀ => by
    have hcons : ∀ (i : α) (v : Fin (n + 2) → α),
        (∏ k : Fin (n + 2),
          ENNReal.ofReal (M ((Fin.cons i v : Fin (n + 3) → α) k.castSucc)
            ((Fin.cons i v : Fin (n + 3) → α) k.succ))) =
          ENNReal.ofReal (M i (v 0)) *
            ∏ k : Fin (n + 1), ENNReal.ofReal (M (v k.castSucc) (v k.succ)) := by
      intro i v
      rw [Fin.prod_univ_succ]
      simp [Fin.castSucc_succ]
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 3) ↦ α))
      (fun p : α × (Fin (n + 2) → α) ↦ w₀ p.1 *
        (ENNReal.ofReal (M p.1 (p.2 0)) *
          ∏ k : Fin (n + 1), ENNReal.ofReal (M (p.2 k.castSucc) (p.2 k.succ))))
      (fun u ↦ w₀ (u 0) * ∏ k : Fin (n + 2), ENNReal.ofReal (M (u k.castSucc) (u k.succ)))
      (fun ⟨i, v⟩ ↦ by simp only [Fin.consEquiv_apply, Fin.cons_zero, hcons i v])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [← Finset.mul_sum, sum_fin_prod_matrix_eq M hM n (fun j ↦ ENNReal.ofReal (M i j))]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hpow_l : matPow M (n + 2) i l = ∑ j : α, M i j * matPow M (n + 1) j l := by
      rw [matPow, pow_succ', Matrix.mul_apply]
      rfl
    have hpow_nn : ∀ j : α, 0 ≤ matPow M (n + 1) j l := fun j ↦
      pow_apply_nonneg (A := Matrix.of M) hM (n + 1) j l
    rw [hpow_l, ENNReal.ofReal_sum_of_nonneg
      (fun j _ ↦ mul_nonneg (hM i j) (hpow_nn j))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (ENNReal.ofReal_mul (hM i j)).symm

/-- Exact finite-horizon exponential moment of empirical pair sums under `markovChainLaw`. -/
theorem integral_exp_pairSum_markovChainLaw [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ] (ν : Measure α)
    (f : α × α → ℝ) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k : Fin (n + 1), f (ω k.val, ω (k.val + 1))))
      ∂markovChainLaw ν κ =
      ∑ i : α, ν {i} *
        ∑ j : α,
          ENNReal.ofReal ((tiltedMatrix (Matrix.of fun a b ↦ (κ a).real {b}) f ^ (n + 1)) i j) := by
  let P : α → α → ℝ := fun a b ↦ (κ a).real {b}
  let M : α → α → ℝ := fun a b ↦ P a b * Real.exp (f (a, b))
  have hP_nonneg : ∀ a b, 0 ≤ P a b := fun _ _ ↦ measureReal_nonneg
  have hM_nonneg : ∀ a b, 0 ≤ M a b := fun a b ↦ mul_nonneg (hP_nonneg a b) (Real.exp_pos _).le
  let proj : (ℕ → α) → (Fin (n + 2) → α) := fun ω i ↦ ω i.val
  have hproj_meas : Measurable proj := by fun_prop
  let g : (Fin (n + 2) → α) → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal (Real.exp (∑ k : Fin (n + 1), f (w k.castSucc, w k.succ)))
  have hterm : ∀ w : Fin (n + 2) → α,
      g w * ((markovChainLaw ν κ).map proj) {w} =
        ν {w 0} * ∏ k : Fin (n + 1), ENNReal.ofReal (M (w k.castSucc) (w k.succ)) := by
    intro w
    rw [markovChainLaw_map_prefix_apply_singleton]
    have hprod_exp : Real.exp (∑ k : Fin (n + 1), f (w k.castSucc, w k.succ)) =
        ∏ k : Fin (n + 1), Real.exp (f (w k.castSucc, w k.succ)) := Real.exp_sum _ _
    simp only [g, hprod_exp, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
    have hprod_M : ∏ k : Fin (n + 1), ENNReal.ofReal (M (w k.castSucc) (w k.succ)) =
        (∏ k : Fin (n + 1), ENNReal.ofReal (Real.exp (f (w k.castSucc, w k.succ)))) *
          ∏ k : Fin (n + 1), κ (w k.castSucc) {w k.succ} := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [mul_comm, ← ENNReal.ofReal_toReal (measure_ne_top (κ (w k.castSucc)) {w k.succ}),
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      rfl
    rw [hprod_M]
    ring
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k : Fin (n + 1), f (ω k.val, ω (k.val + 1))))
        ∂markovChainLaw ν κ
      = ∫⁻ ω, g (proj ω) ∂markovChainLaw ν κ := rfl
    _ = ∫⁻ w, g w ∂((markovChainLaw ν κ).map proj) :=
          (lintegral_map (measurable_of_finite g) hproj_meas).symm
    _ = ∑ w : Fin (n + 2) → α, g w * ((markovChainLaw ν κ).map proj) {w} := lintegral_fintype _
    _ = ∑ w : Fin (n + 2) → α,
          ν {w 0} * ∏ k : Fin (n + 1), ENNReal.ofReal (M (w k.castSucc) (w k.succ)) :=
          Finset.sum_congr rfl fun w _ ↦ hterm w
    _ = ∑ i : α, ν {i} * ∑ j : α, ENNReal.ofReal (matPow M (n + 1) i j) :=
          sum_fin_prod_matrix_eq M hM_nonneg n (fun i ↦ ν {i})
    _ = ∑ i : α, ν {i} *
          ∑ j : α,
            ENNReal.ofReal
              ((tiltedMatrix (Matrix.of fun a b ↦ (κ a).real {b}) f ^ (n + 1)) i j) := rfl

end TiltedMatrix

end ProbabilityTheory
