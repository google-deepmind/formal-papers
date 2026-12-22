/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.CycleFluxChain
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.MarkovChain.ClosedClass
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Renewal.StrongLaw
public import TauCeti.Probability.StrongLaw
import TauCeti.Probability.Kernel.ClosedClass.Invariance
import TauCeti.Probability.Kernel.Matrix.Invariance
import TauCeti.Probability.MarkovChain.Invariant
import TauCeti.Probability.MarkovChain.Occupation
import Mathlib.Data.Nat.Nth

/-!
# Sample-Path Ergodic Cycle Fluxes for Finite-State Continuous-Time Markov Chains

Sample-path probabilistic theory connecting the Qian--Qian--Qian algebraic cycle flux
`Matrix.cycleFlux` to almost-sure long-run cycle-completion frequencies along jump-hold
trajectories of a finite-state irreducible continuous-time Markov chain:
* Markov kernels `Matrix.jumpKernel` and `Matrix.derivedPairKernel` constructed from
  `Matrix.jumpMatrix` and `Matrix.derivedPairProb` via `Matrix.rowStochastic.toKernel`;
* Closedness and irreducibility of the reachable derived-pair class
  `Matrix.reachableDerivedPairSet`, coupling of the embedded jump chain with the derived-pair
  chain `SimplePath.derivedPairSeq`, and discrete-time almost-sure cycle-popping frequency
  convergence `Matrix.ae_tendsto_pathCycleCount_div_jumpKernel`;
* Jump-hold CTMC sample-path specification (`Matrix.ctmcHoldIncrement`, `Matrix.ctmcJumpCount`,
  `Matrix.ctmcSampleCycleCount`, `Matrix.IsCTMCJumpHold`, `Matrix.canonicalCTMCLaw`), holding-time
  ergodic theorem, renewal inversion, and the Qian--Qian--Qian sample-path cycle-flux ergodic
  theorem `Matrix.ae_tendsto_ctmcSampleCycleCount_div`.

## Main declarations

* `Matrix.jumpKernel`, `Matrix.derivedPairKernel`, `Matrix.reachableDerivedPairSet`,
  `Matrix.isClosedSet_reachableDerivedPairSet`, `Matrix.isIrreducible_derivedPairKernel_subtype`,
  `SimplePath.derivedPairSeq`, `Matrix.ae_tendsto_pathCycleCount_div_jumpKernel`.
* `Matrix.ctmcHoldIncrement`, `Matrix.ctmcJumpCount`, `Matrix.ctmcSampleCycleCount`,
  `Matrix.IsCTMCJumpHold`, `Matrix.canonicalCTMCLaw`,
  `Matrix.ae_tendsto_ctmcJumpCount_div_canonical`,
  `Matrix.ae_tendsto_ctmcSampleCycleCount_div`,
  `Matrix.witness_ctmcSampleCycleCount_fin_three`.

## References

* Yong Chen, Wu-Jun Gao, Lu-Yao Qiao, Ying Sheng, *The limit of mesoscopic one-way fluxes in a
  nonequilibrium chemical reaction with complex mechanism*, arXiv:2111.07497 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open TauCeti TauCeti.Probability
open scoped BigOperators Matrix ENNReal NNReal

/-! ### 1. Derived-pair sequence and finite-state derived-pair ergodic theorem -/

namespace SimplePath

variable {S : Type*} [DecidableEq S]

/-- Derived-pair sequence `n ↦ (η_n, X_{n+1})` associated with a discrete trajectory `X : ℕ → S`. -/
def derivedPairSeq (X : ℕ → S) (n : ℕ) : SimplePath S × S :=
  (derivedPath X n, X (n + 1))

theorem derivedPairSeq_def (X : ℕ → S) (n : ℕ) :
    derivedPairSeq X n = (derivedPath X n, X (n + 1)) := rfl

@[simp] theorem derivedPairSeq_zero (X : ℕ → S) :
    derivedPairSeq X 0 = (singleton (X 0), X 1) := rfl

@[simp] theorem derivedPairSeq_succ (X : ℕ → S) (n : ℕ) :
    derivedPairSeq X (n + 1) =
      ((derivedPairSeq X n).1.loopEraseStep (derivedPairSeq X n).2, X (n + 2)) := rfl

/-- Sample-path cycle count up to `m` jumps equals the sum of visit counts to derived pairs
`(γ, x)` popping cycle `c`. -/
theorem pathCycleCount_eq_sum_visitCount [Fintype S] (c : Cycle S) (X : ℕ → S) (m : ℕ) :
    pathCycleCount c X m =
      ∑ p : SimplePath S × S,
        if p.1.poppedCycle? p.2 = some c then visitCount (derivedPairSeq X) p m else 0 := by
  classical
  have hvc : ∀ p : SimplePath S × S,
      (if p.1.poppedCycle? p.2 = some c then visitCount (derivedPairSeq X) p m else 0) =
        ∑ l ∈ Finset.range m,
          if p.1.poppedCycle? p.2 = some c ∧ derivedPairSeq X l = p then 1 else 0 := fun p ↦ by
    rw [visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.card_filter]
    by_cases hp : p.1.poppedCycle? p.2 = some c <;> simp [hp]
  simp_rw [hvc, pathCycleCount_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_eq_single (derivedPairSeq X l)]
  · simp [derivedPairSeq_def]
  · intro p _ hne
    simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

end SimplePath

namespace Matrix

section DerivedChainErgodic

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma invariant_toKernel_of_vecMul_eq {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Matrix α α ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    {M : Matrix.rowStochastic ℝ≥0 α} (hM : M.val = P.map Real.toNNReal)
    {v : α → ℝ} (hnn : ∀ a, 0 ≤ v a) (hsum : ∑ a, ENNReal.ofReal (v a) = 1)
    (hstat : v ᵥ* P = v) :
    (Matrix.rowStochastic.toKernel M).Invariant
      (PMF.ofFintype (fun a ↦ ENNReal.ofReal (v a)) hsum).toMeasure := by
  rw [Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  ext b
  have htoR : ∀ x, ((ENNReal.ofReal (v x)).toNNReal : ℝ) = v x := fun x ↦
    ENNReal.toReal_ofReal (hnn x)
  simp only [Matrix.vecMul, dotProduct, hM, Matrix.map_apply, PMF.ofFintype_apply,
    NNReal.coe_sum, NNReal.coe_mul, htoR]
  simpa [Matrix.vecMul, dotProduct, Real.coe_toNNReal _ (hP.nonneg _ _)] using congrFun hstat b

private lemma ae_tendsto_visitCount_of_invariant {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {κ : Kernel α α} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure α} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (ν : Measure α) :
    ∀ᵐ ω ∂markovChainLaw ν κ, ∀ y : α,
      Tendsto (fun n : ℕ ↦ (visitCount ω y n : ℝ) / n) atTop (𝓝 (π.real {y})) := by
  have := Kernel.countable_of_isIrreducible_count (κ := κ)
  refine ae_all_iff.mpr fun y ↦ ?_
  filter_upwards [Measure.ae_tendsto_visitCount_div_markovChainLaw ν κ y,
    (hπ.isPositiveRecurrent y).isRecurrent.ae_hittingAfter_ne_top_of_isIrreducible ν y]
    with ω hω hhit
  simp only [ne_eq, hhit, not_false_eq_true, ↓reduceIte] at hω
  rw [← hπ.apply_singleton_eq_inv_meanReturnTime y, ← measureReal_def,
    ← funext (shift_apply ω), ← Function.iterate_one (shift α)] at hω
  exact (tendsto_visitCount_shift_iterate_div_iff ω y 1 _).mp hω

/-- Embedded jump-chain Markov kernel on `S` associated with a Markov generator `Q`. -/
def jumpKernel {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) : Kernel S S :=
  Matrix.rowStochastic.toKernel ⟨Q.jumpMatrix.map Real.toNNReal,
    Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun i ↦ by
      have hJ := isStochasticMatrix_jumpMatrix hQ
      apply NNReal.coe_injective
      simp only [NNReal.coe_sum, Matrix.map_apply, NNReal.coe_one]
      rw [Finset.sum_congr rfl fun j _ ↦ Real.coe_toNNReal _ (hJ.nonneg i j)]
      exact hJ.row_sum i⟩⟩

instance isMarkovKernel_jumpKernel {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    IsMarkovKernel (jumpKernel hQ) := by
  unfold jumpKernel; infer_instance

@[simp] theorem jumpKernel_apply_singleton {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (i j : S) : jumpKernel hQ i {j} = ENNReal.ofReal (Q.jumpMatrix i j) := by
  rw [jumpKernel, Matrix.rowStochastic.toKernel_apply_singleton]
  rfl

/-- Derived-pair Markov kernel on `SimplePath S × S` associated with a Markov generator `Q`. -/
def derivedPairKernel {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    Kernel (SimplePath S × S) (SimplePath S × S) :=
  Matrix.rowStochastic.toKernel ⟨Q.derivedPairProb.map Real.toNNReal,
    Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun p ↦ by
      have hD := isStochasticMatrix_derivedPairProb hQ
      apply NNReal.coe_injective
      simp only [NNReal.coe_sum, Matrix.map_apply, NNReal.coe_one]
      rw [Finset.sum_congr rfl fun q _ ↦ Real.coe_toNNReal _ (hD.nonneg p q)]
      exact hD.row_sum p⟩⟩

instance isMarkovKernel_derivedPairKernel {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    IsMarkovKernel (derivedPairKernel hQ) := by
  unfold derivedPairKernel; infer_instance

@[simp] theorem derivedPairKernel_apply_singleton {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (p q : SimplePath S × S) :
    derivedPairKernel hQ p {q} = ENNReal.ofReal (Q.derivedPairProb p q) := by
  rw [derivedPairKernel, Matrix.rowStochastic.toKernel_apply_singleton]
  rfl

/-- Stationary probability measure on `S` for `jumpKernel hQ`, given by
`Q.stationaryWeight j * Q.departureSum j / (∑ k, Q.stationaryWeight k * Q.departureSum k)`. -/
def jumpStationaryMeasure [Nontrivial S] {Q : Matrix S S ℝ} (hQ : Q.IsIrreducibleGenerator) :
    Measure S :=
  let Z := ∑ k : S, Q.stationaryWeight k * Q.departureSum k
  have hZ : 0 < Z := Finset.sum_pos (fun k _ ↦
    mul_pos (stationaryWeight_pos hQ k) (departureSum_pos_of_isIrreducibleGenerator hQ k))
    Finset.univ_nonempty
  (PMF.ofFintype (fun j ↦ ENNReal.ofReal (Q.stationaryWeight j * Q.departureSum j / Z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (mul_nonneg
      (stationaryWeight_pos hQ j).le (departureSum_pos_of_isIrreducibleGenerator hQ j).le) hZ.le,
      ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one])).toMeasure

instance isProbabilityMeasure_jumpStationaryMeasure [Nontrivial S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) : IsProbabilityMeasure (jumpStationaryMeasure hQ) := by
  unfold jumpStationaryMeasure; infer_instance

theorem jumpStationaryMeasure_real_singleton [Nontrivial S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (j : S) :
    (jumpStationaryMeasure hQ).real {j} =
      Q.stationaryWeight j * Q.departureSum j /
        (∑ k : S, Q.stationaryWeight k * Q.departureSum k) := by
  have hZ : 0 < ∑ k : S, Q.stationaryWeight k * Q.departureSum k := Finset.sum_pos (fun k _ ↦
    mul_pos (stationaryWeight_pos hQ k) (departureSum_pos_of_isIrreducibleGenerator hQ k))
    Finset.univ_nonempty
  rw [jumpStationaryMeasure, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j), PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (stationaryWeight_pos hQ j).le
      (departureSum_pos_of_isIrreducibleGenerator hQ j).le) hZ.le)]

/-- `jumpKernel hQ.isMarkovGenerator` is irreducible whenever `Q` is an irreducible generator on a
nontrivial finite state space. -/
theorem isIrreducible_jumpKernel [Nontrivial S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) :
    Kernel.IsIrreducible Measure.count (jumpKernel hQ.isMarkovGenerator) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro u v
  induction hQ.reachable u v using Relation.ReflTransGen.head_induction_on with
  | refl => exact Kernel.Reaches.refl _
  | @head a b hab _ ih =>
    refine Kernel.Reaches.trans (Kernel.reaches_of_pos ?_) ih
    rw [jumpKernel_apply_singleton, ENNReal.ofReal_pos,
      jumpMatrix_apply_of_ne (departureSum_pos_of_isIrreducibleGenerator hQ a).ne' hab.1]
    exact div_pos hab.2 (departureSum_pos_of_isIrreducibleGenerator hQ a)

/-- `jumpStationaryMeasure hQ` is invariant for `jumpKernel hQ.isMarkovGenerator`. -/
theorem invariant_jumpStationaryMeasure [Nontrivial S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) :
    (jumpKernel hQ.isMarkovGenerator).Invariant (jumpStationaryMeasure hQ) := by
  have hZ : 0 < ∑ k : S, Q.stationaryWeight k * Q.departureSum k := Finset.sum_pos (fun k _ ↦
    mul_pos (stationaryWeight_pos hQ k) (departureSum_pos_of_isIrreducibleGenerator hQ k))
    Finset.univ_nonempty
  unfold jumpKernel jumpStationaryMeasure
  refine invariant_toKernel_of_vecMul_eq (isStochasticMatrix_jumpMatrix hQ.isMarkovGenerator) rfl
    (fun j ↦ div_nonneg (mul_nonneg (stationaryWeight_pos hQ j).le
      (departureSum_pos_of_isIrreducibleGenerator hQ j).le) hZ.le) _ ?_
  ext j
  simp only [Matrix.vecMul, dotProduct, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  have hbal := congrFun (stationaryWeight_vecMul_eq_zero hQ) j
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hbal
  have hterm : ∀ i : S,
      Q.stationaryWeight i * Q.departureSum i * Q.jumpMatrix i j =
        if i = j then 0 else Q.stationaryWeight i * Q i j := fun i ↦ by
    have hdep := (departureSum_pos_of_isIrreducibleGenerator hQ i).ne'
    by_cases hij : i = j
    · subst hij; simp [jumpMatrix_apply, hdep]
    · rw [ite_eq_right hij, jumpMatrix_apply_of_ne hdep hij]; field_simp
  simp_rw [hterm]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl, zero_add]
  have hsum_er : (∑ i ∈ Finset.univ.erase j, if i = j then 0 else Q.stationaryWeight i * Q i j) =
      ∑ i ∈ Finset.univ.erase j, Q.stationaryWeight i * Q i j :=
    Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.ne_of_mem_erase hi)
  rw [hsum_er]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hbal
  have hdiag : Q j j = -Q.departureSum j := by
    have h0 := hQ.isMarkovGenerator.row_sum j
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), ← departureSum_def] at h0
    linarith
  rw [hdiag] at hbal; linarith

/-- Under `markovChainLaw (Measure.dirac z₀) (jumpKernel hQ.isMarkovGenerator)`, the derived-pair
sequence `SimplePath.derivedPairSeq` has law `markovChainLaw ν₀ (derivedPairKernel hQ)` where
`ν₀` is the initial pair law `(singleton z₀, X₁)` induced by `jumpKernel hQ z₀`. -/
theorem hasLaw_derivedPairSeq_jumpKernel {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (z₀ : S) :
    HasLaw (fun X : ℕ → S ↦ SimplePath.derivedPairSeq X)
      (markovChainLaw ((jumpKernel hQ z₀).map (fun x ↦ (SimplePath.singleton z₀, x)))
        (derivedPairKernel hQ))
      (markovChainLaw (Measure.dirac z₀) (jumpKernel hQ)) := by
  set P := markovChainLaw (Measure.dirac z₀) (jumpKernel hQ)
  set ν₀ : Measure (SimplePath S × S) :=
    (jumpKernel hQ z₀).map (fun x ↦ (SimplePath.singleton z₀, x))
  have hmeas_d : ∀ n, Measurable (fun X : ℕ → S ↦ SimplePath.derivedPairSeq X n) := fun n ↦ by
    have h1 : ∀ m, Measurable (fun X : ℕ → S ↦ SimplePath.derivedPath X m) := fun m ↦ by
      induction m with
      | zero => exact (measurable_of_countable SimplePath.singleton).comp (measurable_pi_apply 0)
      | succ m ih =>
        exact (measurable_of_countable (fun p : SimplePath S × S ↦ p.1.loopEraseStep p.2)).comp
          (ih.prodMk (measurable_pi_apply (m + 1)))
    exact (h1 n).prodMk (measurable_pi_apply (n + 1))
  rw [hasLaw_markovChainLaw_iff_prefixLaw_singleton ν₀ (derivedPairKernel hQ)
    (fun n ↦ (hmeas_d n).aemeasurable)]
  intro n w
  have hpref : prefixLaw P (fun n X ↦ SimplePath.derivedPairSeq X n) (n + 1) {w} =
      P {X | ∀ i : Fin (n + 1), SimplePath.derivedPairSeq X i.val = w i} :=
    prefixLaw_singleton_eq_measure (fun i ↦ (hmeas_d i).aemeasurable) w
  rw [hpref]
  let xs : Fin (n + 2) → S := fun k ↦ if hk : k.val = 0 then z₀ else (w ⟨k.val - 1, by omega⟩).2
  have hxs0 : xs 0 = z₀ := by simp [xs]
  have hxs_succ : ∀ i : Fin (n + 1), xs i.succ = (w i).2 := fun i ↦ by simp [xs]
  by_cases hcompat : (w 0).1 = SimplePath.singleton z₀ ∧
      ∀ i : Fin n, (w i.succ).1 = (w i.castSucc).1.loopEraseStep (w i.castSucc).2
  · have hset_eq : {X : ℕ → S | ∀ i : Fin (n + 1), SimplePath.derivedPairSeq X i.val = w i} =
        {X : ℕ → S | ∀ k : Fin (n + 2), X k.val = xs k} := by
      ext X; simp only [Set.mem_ofPred_eq]; constructor
      · intro hX k
        by_cases hk : k.val = 0
        · have hk0 : k = 0 := Fin.ext hk
          subst hk0; rw [hxs0]
          have h0 := congrArg (fun p : SimplePath S × S ↦ p.1.head) (hX 0)
          simpa [SimplePath.derivedPairSeq_zero, hcompat.1] using h0
        · have hprev := congrArg Prod.snd (hX ⟨k.val - 1, by omega⟩)
          have hidx : k.val - 1 + 1 = k.val := by omega
          have hxs_k : xs k = (w ⟨k.val - 1, by omega⟩).2 := by
            dsimp only [xs]; exact dite_eq_right hk
          rw [hxs_k]
          simpa [SimplePath.derivedPairSeq_def, hidx] using hprev
      · intro hX i
        have hpath : ∀ m (hm : m < n + 1), SimplePath.derivedPath X m = (w ⟨m, hm⟩).1 := fun m ↦ by
          induction m with
          | zero =>
            intro hm
            have h0 : (⟨0, hm⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
            have hX0 : X 0 = z₀ := by simpa [hxs0] using hX 0
            rw [h0, SimplePath.derivedPath_zero, hcompat.1, hX0]
          | succ m ih =>
            intro hm
            have hm' : m < n := by omega
            have hstep := hcompat.2 ⟨m, hm'⟩
            have hXm1 : X (m + 1) = (w ⟨m, by omega⟩).2 := by
              have h1 := hX ⟨m + 1, by omega⟩
              simpa [xs] using h1
            have hcs : (⟨m, hm'⟩ : Fin n).castSucc = ⟨m, by omega⟩ := Fin.ext rfl
            have hsc : (⟨m, hm'⟩ : Fin n).succ = ⟨m + 1, hm⟩ := Fin.ext rfl
            rw [hcs, hsc] at hstep
            rw [SimplePath.derivedPath_succ, ih (by omega), hXm1, ← hstep]
        refine Prod.ext (hpath i.val i.isLt) ?_
        have h1 := hX i.succ
        rw [hxs_succ] at h1
        exact h1
    rw [hset_eq,
      ← prefixLaw_singleton_eq_measure (X := fun k (X : ℕ → S) ↦ X k)
        (fun k ↦ (measurable_pi_apply k.val).aemeasurable) xs,
      Measure.markovChainLaw_prefixLaw_singleton, Measure.dirac_apply_of_mem (by simp [hxs0]),
      one_mul, Fin.prod_univ_succ]
    have hν₀ : ν₀ {w 0} = jumpKernel hQ z₀ {(w 0).2} := by
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
      have hpre : (fun x : S ↦ (SimplePath.singleton z₀, x)) ⁻¹' {w 0} = {(w 0).2} := by
        ext x; simp [Prod.ext_iff, hcompat.1]
      rw [hpre]
    have h0cs : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    have h0sc : (0 : Fin (n + 1)).succ = (0 : Fin (n + 1)).succ := rfl
    rw [hν₀, h0cs, hxs0, hxs_succ 0]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hics : i.succ.castSucc = i.castSucc.succ := rfl
    rw [hics, derivedPairKernel_apply_singleton, derivedPairProb_apply, ite_eq_left (hcompat.2 i),
      jumpKernel_apply_singleton, hxs_succ i.castSucc, hxs_succ i.succ]
  · have hLHS : P {X : ℕ → S | ∀ i : Fin (n + 1), SimplePath.derivedPairSeq X i.val = w i} = 0 := by
      have hsub : {X : ℕ → S | ∀ i : Fin (n + 1), SimplePath.derivedPairSeq X i.val = w i} ⊆
          {X : ℕ → S | X 0 ≠ z₀} := by
        intro X hX hX0
        apply hcompat; refine ⟨?_, fun i ↦ ?_⟩
        · have h0 := congrArg Prod.fst (hX 0)
          simpa [SimplePath.derivedPairSeq_zero, hX0] using h0.symm
        · have h1 := congrArg Prod.fst (hX i.succ)
          have h0 := hX i.castSucc
          have h1' : (SimplePath.derivedPairSeq X i.val).1.loopEraseStep
              (SimplePath.derivedPairSeq X i.val).2 = (w i.succ).1 := by
            simpa [SimplePath.derivedPairSeq_succ] using h1
          have h0' : SimplePath.derivedPairSeq X i.val = w i.castSucc := h0
          rw [h0'] at h1'
          exact h1'.symm
      exact measure_mono_null hsub (by
        have h0 := markovChainLaw_dirac_ae_apply_zero (jumpKernel hQ) z₀
        simpa [ae_iff] using h0)
    rw [hLHS]
    symm
    by_cases h0 : (w 0).1 = SimplePath.singleton z₀
    · push Not at hcompat
      obtain ⟨i, hi⟩ := hcompat h0
      have hfactor : derivedPairKernel hQ (w i.castSucc) {w i.succ} = 0 := by
        rw [derivedPairKernel_apply_singleton, derivedPairProb_apply, ite_eq_right hi,
          ENNReal.ofReal_zero]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hfactor, mul_zero]
    · have hν₀ : ν₀ {w 0} = 0 := by
        rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
        have hpre : (fun x : S ↦ (SimplePath.singleton z₀, x)) ⁻¹' {w 0} = ∅ := by
          ext x; simp [Prod.ext_iff, Ne.symm h0]
        rw [hpre, measure_empty]
      rw [hν₀, zero_mul]

/-- The support `{p | 0 < Q.derivedPairDist z₀ p}` of the derived-pair stationary distribution
rooted at `z₀`. -/
def reachableDerivedPairSet (Q : Matrix S S ℝ) (z₀ : S) : Set (SimplePath S × S) :=
  {p | 0 < Q.derivedPairDist z₀ p}

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem mem_reachableDerivedPairSet_iff [Nontrivial S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (z₀ : S) (p : SimplePath S × S) :
    p ∈ reachableDerivedPairSet Q z₀ ↔
      p.1.head = z₀ ∧ p.2 ≠ p.1.last ∧ 0 < Q.pathEdgeProd p.1.vertices ∧ 0 < Q p.1.last p.2 := by
  have hnorm := derivedPairNorm_pos hQ
  have hminor : 0 < (-1 : ℝ) ^ (Fintype.card S - p.1.vertices.length) *
      Q.complPrincipalMinor p.1.toFinset := by
    rw [← p.1.card_toFinset_eq_length]
    exact neg_one_pow_mul_complPrincipalMinor_pos_of_isIrreducibleGenerator hQ p.1.nonempty_toFinset
  have hpe_nn : 0 ≤ Q.pathEdgeProd p.1.vertices := by
    suffices key : ∀ l : List S, l.Nodup → 0 ≤ Q.pathEdgeProd l from key p.1.vertices p.1.nodup
    intro l; induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hnd; cases t with
      | nil => simp
      | cons b u =>
        rw [pathEdgeProd_cons_cons]
        exact mul_nonneg (hQ.isMarkovGenerator.offDiag fun h ↦
          (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)) (ih (List.nodup_cons.mp hnd).2)
  rw [reachableDerivedPairSet, Set.mem_ofPred_eq, derivedPairDist_def,
    div_pos_iff_of_pos_right hnorm, derivedPairWeight_def]
  constructor
  · intro hpos
    by_cases hcond : p.1.head = z₀ ∧ p.2 ≠ p.1.last
    · rw [ite_eq_left hcond, derivedStepWeight_def] at hpos
      have hq_nn : 0 ≤ Q p.1.last p.2 := hQ.isMarkovGenerator.offDiag hcond.2.symm
      have h1 : 0 < Q.pathEdgeProd p.1.vertices := lt_of_le_of_ne hpe_nn fun heq ↦ by
        rw [← heq, zero_mul, zero_mul] at hpos; exact lt_irrefl 0 hpos
      have h2 : 0 < Q p.1.last p.2 := lt_of_le_of_ne hq_nn fun heq ↦ by
        rw [← heq, mul_zero] at hpos; exact lt_irrefl 0 hpos
      exact ⟨hcond.1, hcond.2, h1, h2⟩
    · rw [ite_eq_right hcond] at hpos; exact absurd hpos (lt_irrefl 0)
  · rintro ⟨hh, hne, hpe, hq⟩
    rw [ite_eq_left ⟨hh, hne⟩, derivedStepWeight_def]
    exact mul_pos (mul_pos hpe hminor) hq

omit [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma pathEdgeProd_take_pos {Q : Matrix S S ℝ} {l : List S} (hnd : l.Nodup)
    (hQ : Q.IsMarkovGenerator) (hpos : 0 < Q.pathEdgeProd l) (k : ℕ) :
    0 < Q.pathEdgeProd (l.take k) := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k =>
      cases t with
      | nil => simp
      | cons b u =>
        cases k with
        | zero => simp
        | succ k =>
          rw [pathEdgeProd_cons_cons] at hpos
          have hab : a ≠ b := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
          have hq_nn : 0 ≤ Q a b := hQ.offDiag hab
          have htail_nn : 0 ≤ Q.pathEdgeProd (b :: u) := by
            suffices key : ∀ xs : List S, xs.Nodup → 0 ≤ Q.pathEdgeProd xs from
              key (b :: u) (List.nodup_cons.mp hnd).2
            intro xs; induction xs with
            | nil => intro _; simp
            | cons x ys ihys =>
              intro hxnd; cases ys with
              | nil => simp
              | cons y zs =>
                rw [pathEdgeProd_cons_cons]
                exact mul_nonneg (hQ.offDiag fun h ↦
                  (List.nodup_cons.mp hxnd).1 (h ▸ List.mem_cons_self))
                  (ihys (List.nodup_cons.mp hxnd).2)
          have hq_pos : 0 < Q a b := lt_of_le_of_ne hq_nn fun h ↦ by
            rw [← h, zero_mul] at hpos; exact lt_irrefl 0 hpos
          have ht_pos : 0 < Q.pathEdgeProd (b :: u) := lt_of_le_of_ne htail_nn fun h ↦ by
            rw [← h, mul_zero] at hpos; exact lt_irrefl 0 hpos
          simpa [List.take_succ_cons, pathEdgeProd_cons_cons] using
            mul_pos hq_pos (ih (List.nodup_cons.mp hnd).2 ht_pos (k + 1))

/-- The support `reachableDerivedPairSet Q z₀` is closed under `derivedPairKernel`. -/
theorem isClosedSet_reachableDerivedPairSet [Nontrivial S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (z₀ : S) :
    (derivedPairKernel hQ.isMarkovGenerator).IsClosedSet (reachableDerivedPairSet Q z₀) := by
  rw [Kernel.isClosedSet_def]
  intro p hp
  refine (measure_null_iff_singleton (Set.to_countable _)).mpr fun q hq ↦ ?_
  rw [derivedPairKernel_apply_singleton, ENNReal.ofReal_eq_zero, derivedPairProb_apply]
  split_ifs with hstep
  · have ⟨hp_h, hp_ne, hp_pe, hp_q⟩ := (mem_reachableDerivedPairSet_iff hQ z₀ p).mp hp
    have hdep := (departureSum_pos_of_isIrreducibleGenerator hQ p.2).ne'
    by_cases hqy : p.2 = q.2
    · rw [jumpMatrix_apply, ite_eq_right hdep, ite_eq_left hqy]
    · rw [jumpMatrix_apply_of_ne hdep hqy]
      by_contra hgt; push Not at hgt
      have hq_pos : 0 < Q p.2 q.2 :=
        (div_pos_iff_of_pos_right (departureSum_pos_of_isIrreducibleGenerator hQ p.2)).mp hgt
      have hq_pe : 0 < Q.pathEdgeProd q.1.vertices := by
        rw [hstep]; by_cases hmem : p.2 ∈ p.1.vertices
        · rw [SimplePath.loopEraseStep_of_mem hmem]
          exact pathEdgeProd_take_pos p.1.nodup hQ.isMarkovGenerator hp_pe _
        · rw [SimplePath.loopEraseStep_of_notMem hmem,
            Q.pathEdgeProd_append_singleton p.1.vertices p.2 p.1.nonempty]
          exact mul_pos hp_pe hp_q
      have hq_in : q ∈ reachableDerivedPairSet Q z₀ :=
        (mem_reachableDerivedPairSet_iff hQ z₀ q).mpr ⟨by rw [hstep, SimplePath.head_loopEraseStep,
          hp_h], by rw [hstep, SimplePath.last_loopEraseStep]; exact Ne.symm hqy, hq_pe, by
          rw [hstep, SimplePath.last_loopEraseStep]; exact hq_pos⟩
      exact hq hq_in
  · exact le_rfl

private lemma derivedPairKernel_reaches_of_edge [Nontrivial S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) {γ : SimplePath S} {x y : S} (hxy : x ≠ y)
    (hq : 0 < Q x y) :
    (derivedPairKernel hQ.isMarkovGenerator).Reaches (γ, x) (γ.loopEraseStep x, y) := by
  refine Kernel.reaches_of_pos ?_
  have hdep := departureSum_pos_of_isIrreducibleGenerator hQ x
  rw [derivedPairKernel_apply_singleton, ENNReal.ofReal_pos, derivedPairProb_apply,
    ite_eq_left rfl, jumpMatrix_apply_of_ne hdep.ne' hxy]
  exact div_pos hq hdep

/-- Any pair `(γ, x)` with `γ.head = z₀` can reach `(singleton z₀, y)` for some `y` with
`0 < Q z₀ y`. -/
private lemma derivedPairKernel_reaches_singleton [Nontrivial S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (z₀ : S) (p : SimplePath S × S)
    (hh : p.1.head = z₀) {y : S} (hy_ne : z₀ ≠ y) (hy_q : 0 < Q z₀ y) :
    (derivedPairKernel hQ.isMarkovGenerator).Reaches p (SimplePath.singleton z₀, y) := by
  suffices key : ∀ (a : S) (γ : SimplePath S), γ.head = z₀ →
      Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ 0 < Q u v) a z₀ →
      (derivedPairKernel hQ.isMarkovGenerator).Reaches (γ, a) (SimplePath.singleton z₀, y) from
    key p.2 p.1 hh (hQ.reachable p.2 z₀)
  intro a γ hγ hpath
  induction hpath using Relation.ReflTransGen.head_induction_on generalizing γ with
  | refl =>
    have hstep : γ.loopEraseStep z₀ = SimplePath.singleton z₀ := by
      rw [← hγ]; exact γ.loopEraseStep_head
    have hreach := derivedPairKernel_reaches_of_edge (γ := γ) hQ hy_ne hy_q
    rwa [hstep] at hreach
  | @head u v huv _ ih =>
    exact (derivedPairKernel_reaches_of_edge hQ huv.1 huv.2).trans
      (ih (γ.loopEraseStep u) (by rw [SimplePath.head_loopEraseStep, hγ]))

/-- From `(singleton z₀, x)` any pair `p ∈ reachableDerivedPairSet Q z₀` is reachable under
`derivedPairKernel`. -/
private lemma derivedPairKernel_singleton_reaches [Nontrivial S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (z₀ : S) (p : SimplePath S × S)
    (hp : p ∈ reachableDerivedPairSet Q z₀) {x₀ : S} (hx₀ : x₀ ≠ z₀) (hx₀_q : 0 < Q z₀ x₀) :
    (derivedPairKernel hQ.isMarkovGenerator).Reaches (SimplePath.singleton z₀, x₀) p := by
  have ⟨hh, hne, hpe, hq⟩ := (mem_reachableDerivedPairSet_iff hQ z₀ p).mp hp
  suffices key : ∀ (l : List S) (hne_l : l ≠ []) (hnd : l.Nodup),
      l.head hne_l = z₀ → 0 < Q.pathEdgeProd l → ∀ y : S, y ≠ l.getLast hne_l →
      0 < Q (l.getLast hne_l) y →
      (derivedPairKernel hQ.isMarkovGenerator).Reaches (SimplePath.singleton z₀, x₀)
        (⟨l, hne_l, hnd⟩, y) from
    key p.1.vertices p.1.nonempty p.1.nodup hh hpe p.2 hne hq
  intro l
  induction l using List.reverseRecOn with
  | nil => intro h; exact absurd rfl h
  | append_singleton pref a ih =>
    intro hne_l hnd hhead hprod y hy_ne hy_q
    cases pref with
    | nil =>
      have haz : a = z₀ := by simpa using hhead
      subst haz
      have hlast : (([] : List S) ++ [a]).getLast hne_l = a := rfl
      rw [hlast] at hy_ne hy_q
      have hγ : (⟨([] : List S) ++ [a], hne_l, hnd⟩ : SimplePath S) = SimplePath.singleton a := rfl
      rw [hγ]
      exact derivedPairKernel_reaches_singleton hQ a (SimplePath.singleton a, x₀) rfl
        (Ne.symm hy_ne) hy_q
    | cons b bs =>
      have hne_p : b :: bs ≠ [] := List.cons_ne_nil b bs
      have hnd_p : (b :: bs).Nodup := (List.nodup_append.mp hnd).1
      have ha_not : a ∉ b :: bs := fun ha ↦
        (List.nodup_append.mp hnd).2.2 a ha a (List.mem_singleton_self a) rfl
      have hhead_p : (b :: bs).head hne_p = z₀ := by
        simpa [List.head_append_of_ne_nil hne_p] using hhead
      rw [Q.pathEdgeProd_append_singleton (b :: bs) a hne_p] at hprod
      have hlast_eq : ((b :: bs) ++ [a]).getLast hne_l = a := List.getLast_append_singleton _
      rw [hlast_eq] at hy_ne hy_q
      have ha_ne_last : a ≠ (b :: bs).getLast hne_p := fun heq ↦
        ha_not (heq ▸ List.getLast_mem hne_p)
      have hpe_nn : 0 ≤ Q.pathEdgeProd (b :: bs) := by
        suffices h0 : ∀ xs : List S, xs.Nodup → 0 ≤ Q.pathEdgeProd xs from h0 _ hnd_p
        intro xs; induction xs with
        | nil => intro _; simp
        | cons u vs ihv =>
          intro hxu; cases vs with
          | nil => simp
          | cons v ws =>
            rw [pathEdgeProd_cons_cons]
            exact mul_nonneg (hQ.isMarkovGenerator.offDiag fun h ↦
              (List.nodup_cons.mp hxu).1 (h ▸ List.mem_cons_self))
              (ihv (List.nodup_cons.mp hxu).2)
      have hqa_nn : 0 ≤ Q ((b :: bs).getLast hne_p) a :=
        hQ.isMarkovGenerator.offDiag (Ne.symm ha_ne_last)
      have hpe_pos : 0 < Q.pathEdgeProd (b :: bs) := lt_of_le_of_ne hpe_nn fun h ↦ by
        rw [← h, zero_mul] at hprod; exact lt_irrefl 0 hprod
      have hqa_pos : 0 < Q ((b :: bs).getLast hne_p) a := lt_of_le_of_ne hqa_nn fun h ↦ by
        rw [← h, mul_zero] at hprod; exact lt_irrefl 0 hprod
      have hreach_pref := ih hne_p hnd_p hhead_p hpe_pos a ha_ne_last hqa_pos
      let γp : SimplePath S := ⟨b :: bs, hne_p, hnd_p⟩
      have hstep_eq : γp.loopEraseStep a = ⟨(b :: bs) ++ [a], hne_l, hnd⟩ := by
        ext1; exact SimplePath.loopEraseStep_of_notMem ha_not
      have hedge := derivedPairKernel_reaches_of_edge (γ := γp) hQ (Ne.symm hy_ne) hy_q
      rw [hstep_eq] at hedge
      exact hreach_pref.trans hedge

/-- The restriction of `derivedPairKernel` to `reachableDerivedPairSet Q z₀` is irreducible. -/
theorem isIrreducible_derivedPairKernel_subtype [Nontrivial S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (z₀ : S) :
    Kernel.IsIrreducible Measure.count
      ((derivedPairKernel hQ.isMarkovGenerator).subtype
        (Set.to_countable (reachableDerivedPairSet Q z₀)).measurableSet) := by
  have hclosed := isClosedSet_reachableDerivedPairSet hQ z₀
  rw [Kernel.isIrreducible_subtype_iff _ hclosed]
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, x₀ ≠ z₀ ∧ 0 < Q z₀ x₀ := by
    have hdep := departureSum_pos_of_isIrreducibleGenerator hQ z₀
    rw [departureSum_def] at hdep
    by_contra hnone; push Not at hnone
    have hle : ∑ x ∈ Finset.univ.erase z₀, Q z₀ x ≤ 0 :=
      Finset.sum_nonpos fun x hx ↦ hnone x (Finset.ne_of_mem_erase hx)
    linarith
  intro p hp q hq
  have hp_h := ((mem_reachableDerivedPairSet_iff hQ z₀ p).mp hp).1
  have hq_h := ((mem_reachableDerivedPairSet_iff hQ z₀ q).mp hq).1
  rw [Kernel.communicates_def]
  exact ⟨(derivedPairKernel_reaches_singleton hQ z₀ p hp_h (Ne.symm hx₀.1) hx₀.2).trans
      (derivedPairKernel_singleton_reaches hQ z₀ q hq hx₀.1 hx₀.2),
    (derivedPairKernel_reaches_singleton hQ z₀ q hq_h (Ne.symm hx₀.1) hx₀.2).trans
      (derivedPairKernel_singleton_reaches hQ z₀ p hp hx₀.1 hx₀.2)⟩

/-- **Discrete-Time Sample-Path Cycle-Flux Ergodic Theorem**: along the embedded jump chain of an
irreducible generator `Q` starting from any state `z₀`, for every simple directed cycle `c`, the
number of times `c` is popped in the first `n` jumps divided by `n` converges almost surely to
`Q.cycleFlux c / (∑ j : S, Q.stationaryWeight j * Q.departureSum j)`. -/
theorem ae_tendsto_pathCycleCount_div_jumpKernel [Nontrivial S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (z₀ : S) {c : Cycle S} (hc : c.IsSimpleCycle) :
    ∀ᵐ X ∂markovChainLaw (Measure.dirac z₀) (jumpKernel hQ.isMarkovGenerator),
      Tendsto (fun n : ℕ ↦ (SimplePath.pathCycleCount c X n : ℝ) / n) atTop
        (𝓝 (Q.cycleFlux c / (∑ j : S, Q.stationaryWeight j * Q.departureSum j))) := by
  set κ := derivedPairKernel hQ.isMarkovGenerator
  set R := reachableDerivedPairSet Q z₀
  have hR_meas : MeasurableSet R := (Set.to_countable R).measurableSet
  have hclosed : κ.IsClosedSet R := isClosedSet_reachableDerivedPairSet hQ z₀
  have : IsMarkovKernel (κ.subtype hR_meas) :=
    (Kernel.isMarkovKernel_subtype_iff_isClosedSet hR_meas).mpr hclosed
  have : Kernel.IsIrreducible Measure.count (κ.subtype hR_meas) :=
    isIrreducible_derivedPairKernel_subtype hQ z₀
  have hprob := isProbDist_derivedPairDist hQ z₀
  have hsum_enn : ∑ p : SimplePath S × S, ENNReal.ofReal (Q.derivedPairDist z₀ p) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ ↦ hprob.1 p, hprob.2, ENNReal.ofReal_one]
  let π : Measure (SimplePath S × S) :=
    (PMF.ofFintype (fun p ↦ ENNReal.ofReal (Q.derivedPairDist z₀ p)) hsum_enn).toMeasure
  have hπ_inv : κ.Invariant π := by
    change (derivedPairKernel hQ.isMarkovGenerator).Invariant π
    unfold derivedPairKernel
    exact invariant_toKernel_of_vecMul_eq (isStochasticMatrix_derivedPairProb hQ.isMarkovGenerator)
      rfl hprob.1 hsum_enn (derivedPairDist_vecMul_derivedPairProb hQ z₀)
  have hπ_compl : π Rᶜ = 0 := by
    refine (measure_null_iff_singleton (Set.to_countable Rᶜ)).mpr fun p hp ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p), PMF.ofFintype_apply,
      ENNReal.ofReal_eq_zero]
    exact le_of_not_gt hp
  let πR : Measure R := π.comap Subtype.val
  have hπR_map : πR.map Subtype.val = π := by
    rw [map_comap_subtypeVal hR_meas]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hπ_compl)
  have : IsProbabilityMeasure πR := ⟨by
    have h1 : (πR.map Subtype.val) univ = 1 := by rw [hπR_map, measure_univ]
    rwa [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, Set.preimage_univ] at h1⟩
  have hπR_inv : (κ.subtype hR_meas).Invariant πR :=
    (Kernel.invariant_comap_subtype_iff κ hR_meas hclosed π hπ_compl).mpr hπ_inv
  set ν₀ : Measure (SimplePath S × S) :=
    (jumpKernel hQ.isMarkovGenerator z₀).map (fun x ↦ (SimplePath.singleton z₀, x))
  have hν₀_compl : ν₀ Rᶜ = 0 := by
    refine (measure_null_iff_singleton (Set.to_countable Rᶜ)).mpr fun p hp ↦ ?_
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton p)]
    by_cases h1 : p.1 = SimplePath.singleton z₀
    · have hpre : (fun x : S ↦ (SimplePath.singleton z₀, x)) ⁻¹' {p} = {p.2} := by
        ext x; simp [Prod.ext_iff, h1]
      rw [hpre, jumpKernel_apply_singleton, ENNReal.ofReal_eq_zero]
      have hdep := (departureSum_pos_of_isIrreducibleGenerator hQ z₀).ne'
      by_cases h2 : z₀ = p.2
      · rw [jumpMatrix_apply, ite_eq_right hdep, ite_eq_left h2]
      · rw [jumpMatrix_apply_of_ne hdep h2]
        by_contra hpos; push Not at hpos
        have hq_pos : 0 < Q z₀ p.2 :=
          (div_pos_iff_of_pos_right (departureSum_pos_of_isIrreducibleGenerator hQ z₀)).mp hpos
        have hmem : p ∈ R := (mem_reachableDerivedPairSet_iff hQ z₀ p).mpr
          ⟨by simp [h1], by simp [h1, Ne.symm h2], by simp [h1], by simp [h1, hq_pos]⟩
        exact hp hmem
    · have hpre : (fun x : S ↦ (SimplePath.singleton z₀, x)) ⁻¹' {p} = ∅ := by
        ext x; simp [Prod.ext_iff, Ne.symm h1]
      rw [hpre, measure_empty]
  let ν₀R : Measure R := ν₀.comap Subtype.val
  have hν₀R_map : ν₀R.map Subtype.val = ν₀ := by
    rw [map_comap_subtypeVal hR_meas]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν₀_compl)
  have : IsFiniteMeasure ν₀R := ⟨by
    have h1 : (ν₀R.map Subtype.val) univ < ⊤ := by rw [hν₀R_map]; exact measure_lt_top ν₀ univ
    rwa [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, Set.preimage_univ] at h1⟩
  have hae_R := ae_tendsto_visitCount_of_invariant hπR_inv ν₀R
  have hae_amb : ∀ᵐ Y ∂markovChainLaw ν₀ κ,
      ∀ p : SimplePath S × S, Tendsto (fun n : ℕ ↦ (visitCount Y p n : ℝ) / n) atTop
        (𝓝 (Q.derivedPairDist z₀ p)) := by
    have hpush := Kernel.markovChainLaw_map_subtype κ hR_meas ν₀R
    rw [hν₀R_map] at hpush
    rw [← hpush]
    have hmeas_inc : Measurable (fun ω : ℕ → R ↦ fun n ↦ (ω n).val) :=
      measurable_pi_iff.mpr fun n ↦ measurable_subtypeVal.comp (measurable_pi_apply n)
    have hset_meas : MeasurableSet {Y : ℕ → SimplePath S × S |
        ∀ p : SimplePath S × S, Tendsto (fun n : ℕ ↦ (visitCount Y p n : ℝ) / n) atTop
          (𝓝 (Q.derivedPairDist z₀ p))} := by
      rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun p ↦ measurableSet_tendsto (𝓝 (Q.derivedPairDist z₀ p)) fun n ↦
        ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp
          (measurable_visitCount_comp p n (measurableSet_singleton p)
            (fun i _ ↦ measurable_pi_apply i))).div_const (n : ℝ)
    rw [ae_map_iff hmeas_inc.aemeasurable hset_meas]
    filter_upwards [hae_R] with ω hω p
    by_cases hp : p ∈ R
    · have hvc : ∀ n, visitCount (fun n ↦ (ω n).val) p n = visitCount ω ⟨p, hp⟩ n := fun n ↦ by
        simp only [visitCount_eq_count, Subtype.ext_iff]
      simp_rw [hvc]
      have hreal : πR.real {⟨p, hp⟩} = Q.derivedPairDist z₀ p := by
        rw [Measure.real, (MeasurableEmbedding.subtypeVal hR_meas).comap_apply,
          Set.image_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p),
          PMF.ofFintype_apply, ENNReal.toReal_ofReal (hprob.1 p)]
      simpa [hreal] using hω ⟨p, hp⟩
    · have hzero : Q.derivedPairDist z₀ p = 0 := le_antisymm (le_of_not_gt hp) (hprob.1 p)
      have hvc : ∀ n, visitCount (fun n ↦ (ω n).val) p n = 0 := fun n ↦ by
        rw [visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro k _ heq; exact hp (heq ▸ (ω k).property)
      simp [hvc, hzero]
  have hlaw := hasLaw_derivedPairSeq_jumpKernel hQ.isMarkovGenerator z₀
  have hae_X : ∀ᵐ X ∂markovChainLaw (Measure.dirac z₀) (jumpKernel hQ.isMarkovGenerator),
      ∀ p : SimplePath S × S,
        Tendsto (fun n : ℕ ↦ (visitCount (SimplePath.derivedPairSeq X) p n : ℝ) / n) atTop
          (𝓝 (Q.derivedPairDist z₀ p)) := by
    rw [← hlaw.map_eq] at hae_amb
    exact ae_of_ae_map hlaw.aemeasurable hae_amb
  filter_upwards [hae_X] with X hX
  have heq_fun : (fun n : ℕ ↦ (SimplePath.pathCycleCount c X n : ℝ) / n) =
      fun n : ℕ ↦ ∑ p : SimplePath S × S,
        if p.1.poppedCycle? p.2 = some c then
          (visitCount (SimplePath.derivedPairSeq X) p n : ℝ) / n else 0 := by
    ext n; rw [SimplePath.pathCycleCount_eq_sum_visitCount, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
  rw [heq_fun, ← sum_poppedCycle_derivedPairDist hQ z₀ hc]
  refine tendsto_finsetSum Finset.univ fun p _ ↦ ?_
  by_cases hp : p.1.poppedCycle? p.2 = some c
  · simpa [hp] using hX p
  · simp [hp]

end DerivedChainErgodic

/-! ### 2. Jump-hold CTMC sample paths and Qian--Qian--Qian ergodic theorem -/

section CTMCJumpHold

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `k`-th exponential holding-time increment `E k / Q.departureSum (X k)` along an embedded jump
sequence `X` and unit-rate exponential clocks `E`. -/
def ctmcHoldIncrement (Q : Matrix S S ℝ) (X : ℕ → S) (E : ℕ → ℝ≥0) (k : ℕ) : ℝ≥0 :=
  E k / Real.toNNReal (Q.departureSum (X k))

theorem ctmcHoldIncrement_def (Q : Matrix S S ℝ) (X : ℕ → S) (E : ℕ → ℝ≥0) (k : ℕ) :
    ctmcHoldIncrement Q X E k = E k / Real.toNNReal (Q.departureSum (X k)) := rfl

/-- Number of jumps completed by time `t : ℝ≥0` along `(X, E)`. -/
def ctmcJumpCount (Q : Matrix S S ℝ) (X : ℕ → S) (E : ℕ → ℝ≥0) (t : ℝ≥0) : ℕ :=
  renewalCountNat (fun k (p : (ℕ → S) × (ℕ → ℝ≥0)) ↦ ctmcHoldIncrement Q p.1 p.2 k) t (X, E)

theorem ctmcJumpCount_def (Q : Matrix S S ℝ) (X : ℕ → S) (E : ℕ → ℝ≥0) (t : ℝ≥0) :
    ctmcJumpCount Q X E t =
      renewalCountNat (fun k (p : (ℕ → S) × (ℕ → ℝ≥0)) ↦ ctmcHoldIncrement Q p.1 p.2 k) t
        (X, E) := rfl

/-- Sample-path cycle count `w_{c, t}` of directed cycle `c` up to continuous time `t : ℝ≥0`. -/
def ctmcSampleCycleCount (Q : Matrix S S ℝ) (c : Cycle S) (X : ℕ → S) (E : ℕ → ℝ≥0)
    (t : ℝ≥0) : ℕ :=
  SimplePath.pathCycleCount c X (ctmcJumpCount Q X E t)

theorem ctmcSampleCycleCount_def (Q : Matrix S S ℝ) (c : Cycle S) (X : ℕ → S) (E : ℕ → ℝ≥0)
    (t : ℝ≥0) :
    ctmcSampleCycleCount Q c X E t = SimplePath.pathCycleCount c X (ctmcJumpCount Q X E t) := rfl

variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Canonical product probability law on `(ℕ → S) × (ℕ → ℝ≥0)` of a jump-hold CTMC with generator
`Q` started at `z₀`: independent embedded jump chain and i.i.d. unit-rate exponential clocks. -/
def canonicalCTMCLaw {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (z₀ : S) :
    Measure ((ℕ → S) × (ℕ → ℝ≥0)) :=
  (markovChainLaw (Measure.dirac z₀) (jumpKernel hQ)).prod
    (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1)

instance isProbabilityMeasure_canonicalCTMCLaw {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (z₀ : S) : IsProbabilityMeasure (canonicalCTMCLaw hQ z₀) := by
  have : IsProbabilityMeasure (nnrealExpMeasure 1) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  unfold canonicalCTMCLaw; infer_instance

/-- Realization of a jump-hold CTMC with generator `Q` started at `z₀` on a probability space
`(Ω, P)`: the pair `(X, E)` of embedded jump chain and unit-rate exponential clocks has law
`canonicalCTMCLaw hQ z₀`. -/
def IsCTMCJumpHold {Ω : Type*} [MeasurableSpace Ω] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (z₀ : S) (P : Measure Ω) (X : Ω → ℕ → S) (E : Ω → ℕ → ℝ≥0) : Prop :=
  HasLaw (fun ω ↦ (X ω, E ω)) (canonicalCTMCLaw hQ z₀) P

theorem isCTMCJumpHold_def {Ω : Type*} [MeasurableSpace Ω] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (z₀ : S) (P : Measure Ω) (X : Ω → ℕ → S) (E : Ω → ℕ → ℝ≥0) :
    IsCTMCJumpHold hQ z₀ P X E ↔ HasLaw (fun ω ↦ (X ω, E ω)) (canonicalCTMCLaw hQ z₀) P := Iff.rfl

private lemma integrable_coe_nnrealExpMeasure_one :
    Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) (nnrealExpMeasure 1) := by
  rw [nnrealExpMeasure_def]
  have hint : Integrable (fun y : ℝ ↦ (Real.toNNReal y : ℝ)) (expMeasure 1) := by
    have h1 : Integrable (fun y : ℝ ↦ y ^ 1) (expMeasure 1) :=
      integrable_pow_expMeasure zero_lt_one 1
    refine h1.congr ?_
    filter_upwards [ae_pos_expMeasure 1] with y hy
    simp [Real.coe_toNNReal y hy.le]
  exact (integrable_map_measure (measurable_coe_nnreal_real.aestronglyMeasurable)
    measurable_real_toNNReal.aemeasurable).mpr hint

private lemma integral_coe_nnrealExpMeasure_one :
    ∫ x : ℝ≥0, (x : ℝ) ∂nnrealExpMeasure 1 = 1 := by
  rw [nnrealExpMeasure_def, integral_map measurable_real_toNNReal.aemeasurable
    measurable_coe_nnreal_real.aestronglyMeasurable]
  have hcongr : (fun y : ℝ ↦ (Real.toNNReal y : ℝ)) =ᵐ[expMeasure 1] fun y ↦ y := by
    filter_upwards [ae_pos_expMeasure 1] with y hy
    exact Real.coe_toNNReal y hy.le
  rw [integral_congr_ae hcongr, integral_id_expMeasure zero_lt_one, inv_one]

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Helper identity splitting a sum over `k < n` with `X k = j` into the first `visitCount X j n`
indices `Nat.nth (fun k ↦ X k = j) m`. -/
private lemma sum_filter_eq_sum_nth {X : ℕ → S} {j : S} (hinf : {k | X k = j}.Infinite)
    (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ (Finset.range n).filter (fun k ↦ X k = j), f k) =
      ∑ m ∈ Finset.range (visitCount X j n), f (Nat.nth (fun k ↦ X k = j) m) := by
  symm
  refine Finset.sum_bij (fun m _ ↦ Nat.nth (fun k ↦ X k = j) m) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro m hm
    rw [Finset.mem_range, visitCount_eq_count] at hm
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨(Nat.nth_lt_of_lt_count hm), Nat.nth_mem_of_infinite hinf m⟩
  · intro m₁ _ m₂ _ heq
    exact Nat.nth_injective hinf heq
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨Nat.count (fun i ↦ X i = j) k, ?_, Nat.nth_count hk.2⟩
    rw [Finset.mem_range, visitCount_eq_count]
    exact Nat.count_strict_mono hk.2 hk.1

private lemma measurable_ctmcHoldIncrement (Q : Matrix S S ℝ) (k : ℕ) :
    Measurable (fun p : (ℕ → S) × (ℕ → ℝ≥0) ↦ ctmcHoldIncrement Q p.1 p.2 k) := by
  have h1 : Measurable (fun p : (ℕ → S) × (ℕ → ℝ≥0) ↦ p.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  have h2 : Measurable (fun p : (ℕ → S) × (ℕ → ℝ≥0) ↦
      Real.toNNReal (Q.departureSum (p.1 k))) :=
    (measurable_of_countable (fun s : S ↦ Real.toNNReal (Q.departureSum s))).comp
      ((measurable_pi_apply k).comp measurable_fst)
  exact h1.div h2

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma meanDepartureRate_pos [Nontrivial S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) :
    0 < ∑ j : S, Q.stationaryWeight j * Q.departureSum j :=
  Finset.sum_pos (fun j _ ↦
    mul_pos (stationaryWeight_pos hQ j) (departureSum_pos_of_isIrreducibleGenerator hQ j))
    Finset.univ_nonempty

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma tendsto_ctmcJumpCount_of_arrival {Q : Matrix S S ℝ} {X : ℕ → S} {E : ℕ → ℝ≥0}
    {Z : ℝ} (hZ : 0 < Z)
    (harr : Tendsto (fun n : ℕ ↦
      (arrival (fun k (q : (ℕ → S) × (ℕ → ℝ≥0)) ↦ ctmcHoldIncrement Q q.1 q.2 k) n (X, E) : ℝ) /
        n) atTop (𝓝 Z⁻¹)) :
    Tendsto (fun t : ℝ≥0 ↦ ctmcJumpCount Q X E t) atTop atTop ∧
      Tendsto (fun t : ℝ≥0 ↦ (ctmcJumpCount Q X E t : ℝ) / (t : ℝ)) atTop (𝓝 Z) := by
  set T : ℕ → (ℕ → S) × (ℕ → ℝ≥0) → ℝ≥0 := fun k p ↦ ctmcHoldIncrement Q p.1 p.2 k
  have hnonexp : Tendsto (fun n : ℕ ↦ arrival T n (X, E)) atTop atTop := by
    apply NNReal.tendsto_coe_atTop.mp
    have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((arrival T n (X, E) : ℝ) / n)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_pos (inv_pos.mpr hZ) harr
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ) / (arrival T n (X, E) : ℝ)) atTop (𝓝 Z) := by
    have h1 := harr.inv₀ (inv_ne_zero hZ.ne')
    simpa [inv_div] using h1
  exact ⟨tendsto_renewalCountNat_atTop hnonexp, tendsto_renewalCountNat_div_of_tendsto hinv⟩

/-- **Holding-Time SLLN (Canonical Space)**: under `canonicalCTMCLaw hQ.isMarkovGenerator z₀`, the
average holding time per jump `arrival T n / n` converges almost surely to
`(∑ j, Q.stationaryWeight j * Q.departureSum j)⁻¹`. -/
theorem ae_tendsto_ctmcArrival_div_canonical [Nontrivial S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (z₀ : S) :
    ∀ᵐ p ∂canonicalCTMCLaw hQ.isMarkovGenerator z₀,
      Tendsto (fun n : ℕ ↦
        (arrival (fun k (q : (ℕ → S) × (ℕ → ℝ≥0)) ↦ ctmcHoldIncrement Q q.1 q.2 k) n p : ℝ) / n)
        atTop (𝓝 (∑ j : S, Q.stationaryWeight j * Q.departureSum j)⁻¹) := by
  have : IsProbabilityMeasure (nnrealExpMeasure 1) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have : Kernel.IsIrreducible Measure.count (jumpKernel hQ.isMarkovGenerator) :=
    isIrreducible_jumpKernel hQ
  set Z : ℝ := ∑ j : S, Q.stationaryWeight j * Q.departureSum j
  set T : ℕ → (ℕ → S) × (ℕ → ℝ≥0) → ℝ≥0 := fun k p ↦ ctmcHoldIncrement Q p.1 p.2 k
  have hArr_meas : ∀ n, Measurable (fun p : (ℕ → S) × (ℕ → ℝ≥0) ↦ (arrival T n p : ℝ)) := fun n ↦
    measurable_coe_nnreal_real.comp (measurable_arrival (measurable_ctmcHoldIncrement Q) n)
  have hE_meas : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ≥0) |
      Tendsto (fun n : ℕ ↦ (arrival T n p : ℝ) / n) atTop (𝓝 Z⁻¹)} :=
    measurableSet_tendsto (𝓝 Z⁻¹) fun n ↦ (hArr_meas n).div_const (n : ℝ)
  have hP_occ : ∀ᵐ X ∂markovChainLaw (Measure.dirac z₀) (jumpKernel hQ.isMarkovGenerator),
      (∀ j : S, {k | X k = j}.Infinite) ∧
      (∀ j : S, Tendsto (fun n : ℕ ↦ (visitCount X j n : ℝ) / n) atTop
        (𝓝 (Q.stationaryWeight j * Q.departureSum j / Z))) := by
    have hinv := invariant_jumpStationaryMeasure hQ
    have hrec : (jumpKernel hQ.isMarkovGenerator).IsRecurrent z₀ :=
      Kernel.isRecurrent_of_finite z₀
    filter_upwards [hrec.ae_forall_infinite_setOf_eq (Measure.dirac z₀),
      ae_tendsto_visitCount_of_invariant hinv (Measure.dirac z₀)] with X hinf hocc
    refine ⟨hinf, fun j ↦ ?_⟩
    simpa [jumpStationaryMeasure_real_singleton] using hocc j
  refine (Measure.ae_prod_iff_ae_ae hE_meas).mpr ?_
  filter_upwards [hP_occ] with X ⟨hinf, hocc⟩
  have hSLLN_j : ∀ j : S, ∀ᵐ E ∂(Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1),
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ *
        ∑ i ∈ Finset.range m, (E (Nat.nth (fun k ↦ X k = j) i) : ℝ)) atTop (𝓝 1) := fun j ↦ by
    have hsel := Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ ↦ nnrealExpMeasure 1) (Nat.nth_injective (hinf j))
    have hsl := strong_law_ae_infinitePi (nnrealExpMeasure 1) integrable_coe_nnrealExpMeasure_one
    rw [integral_coe_nnrealExpMeasure_one] at hsl
    have hm_sel : Measurable (fun E : ℕ → ℝ≥0 ↦ fun i ↦ E (Nat.nth (fun k ↦ X k = j) i)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    have hm_ev : MeasurableSet {F : ℕ → ℝ≥0 |
        Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (F i : ℝ)) atTop (𝓝 1)} :=
      measurableSet_tendsto (𝓝 1) fun m ↦
        (Finset.measurable_sum (Finset.range m) fun i _ ↦
          measurable_coe_nnreal_real.comp (measurable_pi_apply i)).const_smul ((m : ℝ)⁻¹)
    rw [← hsel, ae_map_iff hm_sel.aemeasurable hm_ev] at hsl
    simpa only [smul_eq_mul] using hsl
  filter_upwards [ae_all_iff.mpr hSLLN_j] with E hE
  have hsplit : ∀ n : ℕ, (arrival T n (X, E) : ℝ) / n =
      ∑ j : S, ((visitCount X j n : ℝ) / n) *
        (((visitCount X j n : ℝ)⁻¹ *
            ∑ m ∈ Finset.range (visitCount X j n), (E (Nat.nth (fun k ↦ X k = j) m) : ℝ)) /
          Q.departureSum j) := fun n ↦ by
    rw [arrival_def, NNReal.coe_sum]
    have hdep_pos : ∀ j : S, 0 < Q.departureSum j :=
      departureSum_pos_of_isIrreducibleGenerator hQ
    have hpart : (∑ k ∈ Finset.range n, (T k (X, E) : ℝ)) =
        ∑ j : S, (∑ k ∈ (Finset.range n).filter (fun k ↦ X k = j), (E k : ℝ)) /
          Q.departureSum j := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun k ↦ X k) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : X k = j := (Finset.mem_filter.mp hk).2
      simp [T, ctmcHoldIncrement_def, hkj, Real.coe_toNNReal _ (hdep_pos j).le]
    rw [hpart, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_filter_eq_sum_nth (hinf j)]
    by_cases hvc : visitCount X j n = 0
    · simp [hvc]
    · have hne : (visitCount X j n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hvc
      field_simp
  have hZ_inv : Z⁻¹ = ∑ j : S, (Q.stationaryWeight j * Q.departureSum j / Z) *
      (1 / Q.departureSum j) := by
    have hterm : ∀ j : S,
        (Q.stationaryWeight j * Q.departureSum j / Z) * (1 / Q.departureSum j) =
          Q.stationaryWeight j / Z := fun j ↦ by
      have hdep := (departureSum_pos_of_isIrreducibleGenerator hQ j).ne'
      field_simp
    simp_rw [hterm, ← Finset.sum_div, sum_stationaryWeight_eq_one hQ, one_div]
  simp_rw [hsplit]
  rw [hZ_inv]
  refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  have hvc_inf : Tendsto (fun n ↦ visitCount X j n) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨Nat.nth (fun k ↦ X k = j) M + 1, fun n hn ↦ ?_⟩
    rw [visitCount_eq_count]
    have hle := Nat.count_monotone (fun k ↦ X k = j) hn
    rw [Nat.count_nth_succ_of_infinite (hinf j)] at hle
    omega
  exact (hocc j).mul (((hE j).comp hvc_inf).div_const (Q.departureSum j))

/-- **Jump-Rate Ergodic Theorem (Canonical Space)**: under `canonicalCTMCLaw hQ.isMarkovGenerator
z₀`, the jump count per unit time `ctmcJumpCount / t` converges almost surely to
`∑ j, Q.stationaryWeight j * Q.departureSum j`. -/
theorem ae_tendsto_ctmcJumpCount_div_canonical [Nontrivial S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (z₀ : S) :
    ∀ᵐ p ∂canonicalCTMCLaw hQ.isMarkovGenerator z₀,
      Tendsto (fun t : ℝ≥0 ↦ (ctmcJumpCount Q p.1 p.2 t : ℝ) / (t : ℝ)) atTop
        (𝓝 (∑ j : S, Q.stationaryWeight j * Q.departureSum j)) := by
  filter_upwards [ae_tendsto_ctmcArrival_div_canonical hQ z₀] with p hp
  exact (tendsto_ctmcJumpCount_of_arrival (meanDepartureRate_pos hQ) hp).2

/-- **Qian--Qian--Qian Sample-Path Cycle-Flux Ergodic Theorem**: for any jump-hold realization
`(X, E)` of an irreducible finite-state continuous-time Markov chain with generator `Q` started at
`z₀`, and any simple directed cycle `c`, the long-run sample-path cycle frequency
`w_{c, t} / t` converges almost surely to `Q.cycleFlux c`. -/
theorem ae_tendsto_ctmcSampleCycleCount_div {Ω : Type*} [MeasurableSpace Ω] [Nontrivial S]
    {Q : Matrix S S ℝ} (hQ : Q.IsIrreducibleGenerator) (z₀ : S) {P : Measure Ω}
    {X : Ω → ℕ → S} {E : Ω → ℕ → ℝ≥0} (hCTMC : IsCTMCJumpHold hQ.isMarkovGenerator z₀ P X E)
    {c : Cycle S} (hc : c.IsSimpleCycle) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ (ctmcSampleCycleCount Q c (X ω) (E ω) t : ℝ) / (t : ℝ))
      atTop (𝓝 (Q.cycleFlux c)) := by
  have : IsProbabilityMeasure (nnrealExpMeasure 1) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hZ_pos := meanDepartureRate_pos hQ
  set Z : ℝ := ∑ j : S, Q.stationaryWeight j * Q.departureSum j
  set T : ℕ → (ℕ → S) × (ℕ → ℝ≥0) → ℝ≥0 := fun k p ↦ ctmcHoldIncrement Q p.1 p.2 k
  have hC_meas : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ≥0) |
      Tendsto (fun n : ℕ ↦ (SimplePath.pathCycleCount c p.1 n : ℝ) / n) atTop
        (𝓝 (Q.cycleFlux c / Z))} :=
    measurableSet_tendsto (𝓝 (Q.cycleFlux c / Z)) fun n ↦
      ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp (by
        have hdp : ∀ m, Measurable (fun X : ℕ → S ↦ SimplePath.derivedPath X m) := fun m ↦ by
          induction m with
          | zero =>
            exact (measurable_of_countable SimplePath.singleton).comp (measurable_pi_apply 0)
          | succ m ih =>
            exact (measurable_of_countable (fun p : SimplePath S × S ↦
              p.1.loopEraseStep p.2)).comp (ih.prodMk (measurable_pi_apply (m + 1)))
        have hstep : ∀ l, Measurable (fun X : ℕ → S ↦
            if (SimplePath.derivedPath X l).poppedCycle? (X (l + 1)) = some c then (1 : ℕ)
            else 0) :=
          fun l ↦
            (measurable_of_countable (fun p : SimplePath S × S ↦
              if p.1.poppedCycle? p.2 = some c then (1 : ℕ) else 0)).comp
              ((hdp l).prodMk (measurable_pi_apply (l + 1)))
        have hm : Measurable (fun X : ℕ → S ↦ SimplePath.pathCycleCount c X n) := by
          simpa [SimplePath.pathCycleCount_def] using
            Finset.measurable_sum (Finset.range n) fun l _ ↦ hstep l
        exact hm.comp measurable_fst)).div_const (n : ℝ)
  have hae_cycle : ∀ᵐ p ∂canonicalCTMCLaw hQ.isMarkovGenerator z₀,
      Tendsto (fun n : ℕ ↦ (SimplePath.pathCycleCount c p.1 n : ℝ) / n) atTop
        (𝓝 (Q.cycleFlux c / Z)) := by
    refine (Measure.ae_prod_iff_ae_ae hC_meas).mpr ?_
    filter_upwards [ae_tendsto_pathCycleCount_div_jumpKernel hQ z₀ hc] with X hX
    exact Eventually.of_forall fun _ ↦ hX
  have hae_both_can : ∀ᵐ p ∂canonicalCTMCLaw hQ.isMarkovGenerator z₀,
      Tendsto (fun n : ℕ ↦ (SimplePath.pathCycleCount c p.1 n : ℝ) / n) atTop
        (𝓝 (Q.cycleFlux c / Z)) ∧
      Tendsto (fun n : ℕ ↦ (arrival T n p : ℝ) / n) atTop (𝓝 Z⁻¹) :=
    hae_cycle.and (ae_tendsto_ctmcArrival_div_canonical hQ z₀)
  have hae_both : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (SimplePath.pathCycleCount c (X ω) n : ℝ) / n) atTop
        (𝓝 (Q.cycleFlux c / Z)) ∧
      Tendsto (fun n : ℕ ↦ (arrival T n (X ω, E ω) : ℝ) / n) atTop (𝓝 Z⁻¹) := by
    rw [← hCTMC.map_eq] at hae_both_can
    exact ae_of_ae_map hCTMC.aemeasurable hae_both_can
  filter_upwards [hae_both] with ω ⟨hcyc, harr⟩
  have ⟨hm_top, hcnt⟩ := tendsto_ctmcJumpCount_of_arrival hZ_pos harr
  have hprod : Tendsto (fun t : ℝ≥0 ↦
      ((SimplePath.pathCycleCount c (X ω) (ctmcJumpCount Q (X ω) (E ω) t) : ℝ) /
        (ctmcJumpCount Q (X ω) (E ω) t : ℝ)) *
      ((ctmcJumpCount Q (X ω) (E ω) t : ℝ) / (t : ℝ))) atTop (𝓝 (Q.cycleFlux c / Z * Z)) :=
    (hcyc.comp hm_top).mul hcnt
  rw [div_mul_cancel₀ _ hZ_pos.ne'] at hprod
  refine hprod.congr' ?_
  filter_upwards [hm_top.eventually_gt_atTop 0] with t ht
  have hne : (ctmcJumpCount Q (X ω) (E ω) t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  rw [ctmcSampleCycleCount_def, div_mul_div_cancel₀ hne]

/-- Concrete `Fin 3` witness verifying the Qian--Qian--Qian sample-path ergodic theorem on the
canonical jump-hold CTMC for `Matrix.asymCycleGeneratorFinThree`. -/
theorem witness_ctmcSampleCycleCount_fin_three :
    let Q := asymCycleGeneratorFinThree
    let hQ := witness_asymCycleGeneratorFinThree.1
    let c : Cycle (Fin 3) := (([0, 1, 2] : List (Fin 3)) : Cycle (Fin 3))
    ∀ᵐ p ∂canonicalCTMCLaw hQ.isMarkovGenerator 0,
      Tendsto (fun t : ℝ≥0 ↦ (ctmcSampleCycleCount Q c p.1 p.2 t : ℝ) / (t : ℝ)) atTop
        (𝓝 (3 / 10 : ℝ)) := by
  intro Q hQ c
  have hsc : c.IsSimpleCycle :=
    ⟨Cycle.nodup_coe_iff.mpr (by decide),
      (Cycle.nontrivial_coe_nodup_iff (by decide)).mpr (by simp)⟩
  have hflux : Q.cycleFlux c = 3 / 10 := witness_asymCycleGeneratorFinThree.2.2.2.2.1
  rw [← hflux]
  have hlaw : IsCTMCJumpHold hQ.isMarkovGenerator 0 (canonicalCTMCLaw hQ.isMarkovGenerator 0)
      Prod.fst Prod.snd := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  exact ae_tendsto_ctmcSampleCycleCount_div hQ 0 hlaw hsc

end CTMCJumpHold

end Matrix
