/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.BlockChernoff
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.MixingMcDiarmid
public import PaperLib.Probability.MarkovChain.ReversibleBernstein
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Kernel.Matrix.Basic

/-!
# Non-Reversible Finite Markov Chain Multiplicative Chernoff Bounds and Typical Sets

Empirical types, strongly typical sequences, the Typical Averaging Lemma, non-reversible
$L^2(\mu)$ Schur contraction from total-variation mixing, multiplicative Chernoff bounds for
finite-state (not necessarily reversible) Markov chains, and geometric tail bounds for typical-set
concentration, all under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.empiricalType`, `ProbabilityTheory.IsTypicalSeq`,
  `ProbabilityTheory.sum_empiricalType_eq_one`, `ProbabilityTheory.sum_empiricalType_mul`,
  `ProbabilityTheory.abs_typical_averaging_sub_le`, `ProbabilityTheory.typical_averaging_le`,
  `ProbabilityTheory.typical_averaging_ge_le`: empirical types and Typical Averaging.
- `ProbabilityTheory.mixingDist_eq_maxTvDist`, `ProbabilityTheory.mixingTime_eq_matrix_mixingTime`,
  `ProbabilityTheory.mixingDist_antitone`, `ProbabilityTheory.mixingDist_max_one_mixingTime_le`,
  `ProbabilityTheory.weightedL2Norm_sub_stationaryProj_mulVec_le`,
  `ProbabilityTheory.weightedL2Norm_sub_stationaryProj_mulVec_le_one_div_sqrt_two`: mixing-time
  compatibility and non-reversible $L^2(\mu)$ Schur contraction.
- `ProbabilityTheory.markovChainLaw_chernoff_ge_le`, `ProbabilityTheory.markovChain_chernoff_le`,
  `ProbabilityTheory.stationary_markovChain_chernoff_le`,
  `ProbabilityTheory.markovChain_chernoff_le_of_isPrimitive`: multiplicative Markov Chernoff bounds.
- `ProbabilityTheory.markovChainLaw_not_isTypicalSeq_le`,
  `ProbabilityTheory.markovChainLaw_typical_tail_le`,
  `ProbabilityTheory.markovChainLaw_typical_tail_le_of_isPrimitive`: typical-set concentration.
- `ProbabilityTheory.mixingTime_flipChainFinTwo_one_eighth`,
  `ProbabilityTheory.exists_flipChainFinTwo_chernoff_witness`,
  `ProbabilityTheory.lazyDirectedCycleFinThree`,
  `ProbabilityTheory.exists_nonreversible_fin_three_chernoff_witness`: reversible `Fin 2` and
  genuinely non-reversible primitive `Fin 3` witnesses.

## References

* Parikshit Hegde, Gustavo de Veciana, Aryan Mokhtari, *Network Adaptive Federated Learning:
  Congestion and Lossy Compression*, arXiv:2301.04430 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section
open Finset MeasureTheory Matrix ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators
namespace ProbabilityTheory

/-! ### 1. Empirical Types, Typical Sequences, and the Typical Averaging Lemma -/
section EmpiricalTypes
variable {V : Type*}
/-- Empirical distribution (type) of a finite sequence `x : Fin r → V`:
`empiricalType x v = (|{i : Fin r | x i = v}| : ℝ) / r`.
Note that `r = 0` yields `0 / 0 = 0`; guard normalization lemmas with `0 < r`. -/
def empiricalType [DecidableEq V] {r : ℕ} (x : Fin r → V) (v : V) : ℝ :=
  ((Finset.univ.filter fun i : Fin r ↦ x i = v).card : ℝ) / (r : ℝ)
lemma empiricalType_def [DecidableEq V] {r : ℕ} (x : Fin r → V) :
    empiricalType x = fun v : V ↦
      ((Finset.univ.filter fun i : Fin r ↦ x i = v).card : ℝ) / (r : ℝ) := rfl
@[simp, grind =]
lemma empiricalType_apply [DecidableEq V] {r : ℕ} (x : Fin r → V) (v : V) :
    empiricalType x v = ((Finset.univ.filter fun i : Fin r ↦ x i = v).card : ℝ) / (r : ℝ) := rfl
lemma empiricalType_nonneg [DecidableEq V] {r : ℕ} (x : Fin r → V) (v : V) :
    0 ≤ empiricalType x v := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
lemma empiricalType_le_one [DecidableEq V] {r : ℕ} (x : Fin r → V) (v : V) :
    empiricalType x v ≤ 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [empiricalType_apply]
  · rw [empiricalType_apply, div_le_one (Nat.cast_pos.2 hr)]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
/-- Empirical type of a nonempty finite sequence sums to `1` over a finite alphabet `V`. -/
lemma sum_empiricalType_eq_one [Fintype V] [DecidableEq V] {r : ℕ} (hr : 0 < r) (x : Fin r → V) :
    ∑ v : V, empiricalType x v = 1 := by
  simp_rw [empiricalType_apply, ← Finset.sum_div, ← Nat.cast_sum]
  have hcard : (∑ v : V, (Finset.univ.filter fun i : Fin r ↦ x i = v).card) = r := by
    simpa using (Finset.card_eq_sum_card_fiberwise (f := x)
      (s := (Finset.univ : Finset (Fin r))) (t := (Finset.univ : Finset V))
      (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [hcard, div_self (Nat.cast_ne_zero.2 hr.ne')]
/-- Empirical expectation with respect to `empiricalType x` equals the sample average along `x`. -/
lemma sum_empiricalType_mul [Fintype V] [DecidableEq V] {r : ℕ} (x : Fin r → V) (g : V → ℝ) :
    ∑ v : V, empiricalType x v * g v = (∑ i : Fin r, g (x i)) / (r : ℝ) := by
  rcases Nat.eq_zero_or_pos r with rfl | _hr
  · simp [empiricalType_apply]
  · simp_rw [empiricalType_apply, div_mul_eq_mul_div, ← Finset.sum_div]; congr 1
    calc ∑ v : V, ((Finset.univ.filter fun i : Fin r ↦ x i = v).card : ℝ) * g v
        = ∑ v : V, ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ x i = v), g (x i) :=
          Finset.sum_congr rfl fun v _ ↦ by
            rw [Finset.sum_congr rfl fun i hi ↦ congrArg g (Finset.mem_filter.1 hi).2,
              Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i : Fin r, g (x i) := Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
/-- A finite sequence `x : Fin r → V` is `ν`-strongly typical with respect to `p : V → ℝ` when
`|empiricalType x v - p v| ≤ ν * p v` for every `v : V`. -/
def IsTypicalSeq [DecidableEq V] (p : V → ℝ) (ν : ℝ) {r : ℕ} (x : Fin r → V) : Prop :=
  ∀ v : V, |empiricalType x v - p v| ≤ ν * p v
lemma isTypicalSeq_def [DecidableEq V] (p : V → ℝ) (ν : ℝ) {r : ℕ} (x : Fin r → V) :
    IsTypicalSeq p ν x = ∀ v : V, |empiricalType x v - p v| ≤ ν * p v := rfl
@[simp, grind =]
lemma isTypicalSeq_iff [DecidableEq V] (p : V → ℝ) (ν : ℝ) {r : ℕ} (x : Fin r → V) :
    IsTypicalSeq p ν x ↔ ∀ v : V, |empiricalType x v - p v| ≤ ν * p v := Iff.rfl
lemma IsTypicalSeq.mono [DecidableEq V] {p : V → ℝ} {ν₁ ν₂ : ℝ} {r : ℕ} {x : Fin r → V}
    (hp : ∀ v, 0 ≤ p v) (hν : ν₁ ≤ ν₂) (hx : IsTypicalSeq p ν₁ x) : IsTypicalSeq p ν₂ x :=
  fun v ↦ (hx v).trans (mul_le_mul_of_nonneg_right hν (hp v))
/-- Two-sided deviation bound for sample averages of nonnegative functions on typical sequences. -/
theorem abs_typical_averaging_sub_le [Fintype V] [DecidableEq V] {p g : V → ℝ} {ν : ℝ} {r : ℕ}
    {x : Fin r → V} (hg : ∀ v, 0 ≤ g v) (hx : IsTypicalSeq p ν x) :
    |(∑ i : Fin r, g (x i)) / (r : ℝ) - ∑ v : V, p v * g v| ≤ ν * ∑ v : V, p v * g v := by
  rw [← sum_empiricalType_mul x g, ← Finset.sum_sub_distrib, Finset.mul_sum]
  calc |∑ v : V, (empiricalType x v * g v - p v * g v)|
      ≤ ∑ v : V, |empiricalType x v * g v - p v * g v| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ v : V, |empiricalType x v - p v| * g v :=
        Finset.sum_congr rfl fun v _ ↦ by rw [← sub_mul, abs_mul, abs_of_nonneg (hg v)]
    _ ≤ ∑ v : V, ν * p v * g v :=
        Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hx v) (hg v)
    _ = ∑ v : V, ν * (p v * g v) := Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Upper bound of the **Typical Averaging Lemma**: for a `ν`-typical sequence `x : Fin r → V`
and any nonnegative `g : V → ℝ`, `(∑ i, g (x i)) / r ≤ (1 + ν) * ∑ v, p v * g v`. -/
theorem typical_averaging_le [Fintype V] [DecidableEq V] {p g : V → ℝ} {ν : ℝ} {r : ℕ}
    {x : Fin r → V} (hg : ∀ v, 0 ≤ g v) (hx : IsTypicalSeq p ν x) :
    (∑ i : Fin r, g (x i)) / (r : ℝ) ≤ (1 + ν) * ∑ v : V, p v * g v := by
  have h := (abs_le.1 (abs_typical_averaging_sub_le hg hx)).2; linarith
/-- Lower bound of the **Typical Averaging Lemma**: for a `ν`-typical sequence `x : Fin r → V`
and any nonnegative `g : V → ℝ`, `(1 - ν) * ∑ v, p v * g v ≤ (∑ i, g (x i)) / r`. -/
theorem typical_averaging_ge_le [Fintype V] [DecidableEq V] {p g : V → ℝ} {ν : ℝ} {r : ℕ}
    {x : Fin r → V} (hg : ∀ v, 0 ≤ g v) (hx : IsTypicalSeq p ν x) :
    (1 - ν) * ∑ v : V, p v * g v ≤ (∑ i : Fin r, g (x i)) / (r : ℝ) := by
  have h := (abs_le.1 (abs_typical_averaging_sub_le hg hx)).1; linarith
end EmpiricalTypes

/-! ### 2. Mixing-Distance Bridges and Non-Reversible $L^2(\mu)$ Schur Contraction -/
section MixingAndSchur
variable {V : Type*} [Fintype V]
/-- Row-supremum `ProbabilityTheory.mixingDist` coincides with distribution-supremum
`Matrix.maxTvDist` on every finite state space. -/
theorem mixingDist_eq_maxTvDist [DecidableEq V] (A : Matrix V V ℝ) (μ : V → ℝ) (t : ℕ) :
    mixingDist A μ t = A.maxTvDist μ t := by
  by_cases hE : IsEmpty V
  · rw [mixingDist_of_isEmpty]
    exact (le_antisymm (Matrix.maxTvDist_le_of_forall le_rfl fun ν hν ↦
      (hE.false hν.nonempty.some).elim) (A.maxTvDist_nonneg μ t)).symm
  · have : Nonempty V := not_isEmpty_iff.mp hE
    rw [Matrix.maxTvDist_eq_sup']
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun x _ ↦ tvDistVec_pow_le_mixingDist A μ t x)
    rw [mixingDist_le_iff (le_trans (tvDistVec_nonneg _ _) (Finset.le_sup'
      (f := fun x : V ↦ tvDistVec ((A ^ t) x) μ) (Finset.mem_univ (Classical.arbitrary V))))]
    exact fun x ↦ Finset.le_sup' (f := fun y : V ↦ tvDistVec ((A ^ t) y) μ) (Finset.mem_univ x)
/-- `ProbabilityTheory.mixingTime` coincides with `Matrix.mixingTime`. -/
theorem mixingTime_eq_matrix_mixingTime [DecidableEq V] (A : Matrix V V ℝ) (μ : V → ℝ) (ε : ℝ) :
    mixingTime A μ ε = A.mixingTime μ ε := by
  simp only [mixingTime_def, Matrix.mixingTime_def, mixingDist_eq_maxTvDist]
/-- For a row-stochastic matrix `A` with stationary distribution `μ`, `mixingDist A μ` is
antitone in the step count `t`. -/
theorem mixingDist_antitone [DecidableEq V] {A : Matrix V V ℝ} {μ : V → ℝ}
    (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v, A u v = 1)
    (hstat : ∀ v, ∑ u, μ u * A u v = μ v) : Antitone (mixingDist A μ) := by
  have hπ : IsStationaryMeasure A μ := by
    rw [isStationaryMeasure_iff]; ext v; simpa [Matrix.vecMul, dotProduct] using hstat v
  intro s t hst; rw [mixingDist_eq_maxTvDist, mixingDist_eq_maxTvDist]
  exact Matrix.maxTvDist_antitone ⟨hA_nonneg, hA_row⟩ hπ hst
/-- At step `max 1 (mixingTime A μ ε)`, the mixing distance remains at most `ε` whenever `A` is
row-stochastic with stationary `μ` and hits `ε` in some finite time. -/
theorem mixingDist_max_one_mixingTime_le [DecidableEq V] {A : Matrix V V ℝ} {μ : V → ℝ} {ε : ℝ}
    (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v, A u v = 1)
    (hstat : ∀ v, ∑ u, μ u * A u v = μ v) (hmix : ∃ t : ℕ, mixingDist A μ t ≤ ε) :
    mixingDist A μ (max 1 (mixingTime A μ ε)) ≤ ε :=
  (mixingDist_antitone hA_nonneg hA_row hstat (le_max_right 1 _)).trans
    (mixingDist_mixingTime_le hmix)
private lemma weighted_sq_sum_le {ι : Type*} (s : Finset ι) {w a : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * (a i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (w i))
    (fun i ↦ Real.sqrt (w i) * a i)
  rwa [show ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * a i) = ∑ i ∈ s, w i * a i from
      Finset.sum_congr rfl fun i hi ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)],
    show ∑ i ∈ s, (Real.sqrt (w i)) ^ 2 = ∑ i ∈ s, w i from
      Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hw i hi),
    show ∑ i ∈ s, (Real.sqrt (w i) * a i) ^ 2 = ∑ i ∈ s, w i * (a i) ^ 2 from
      Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi)]] at hcs
/-- **Non-reversible Schur contraction in $L^2(\mu)$.**
If `B` is entrywise nonnegative with stationary probability distribution `μ` and satisfies
`∀ x, tvDistVec (B x) μ ≤ ε` (`0 ≤ ε`), then
`weightedL2Norm μ ((B - stationaryProj μ) *ᵥ g) ≤ Real.sqrt (4 * ε) * weightedL2Norm μ g`. -/
theorem weightedL2Norm_sub_stationaryProj_mulVec_le {B : Matrix V V ℝ} {μ : V → ℝ} {ε : ℝ}
    (hB_nonneg : ∀ u v, 0 ≤ B u v) (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1)
    (hstat : ∀ v, ∑ u, μ u * B u v = μ v) (hε : 0 ≤ ε)
    (htv : ∀ x : V, tvDistVec (B x) μ ≤ ε) (g : V → ℝ) :
    weightedL2Norm μ ((B - stationaryProj μ) *ᵥ g) ≤ Real.sqrt (4 * ε) * weightedL2Norm μ g := by
  have hrow_abs (x : V) : ∑ y : V, |B x y - μ y| ≤ 2 * ε := by
    have hx := htv x; rw [tvDistVec_apply] at hx; linarith
  have hcol_abs (y : V) : ∑ x : V, μ x * |B x y - μ y| ≤ 2 * μ y := calc
    ∑ x : V, μ x * |B x y - μ y|
        ≤ ∑ x : V, μ x * (B x y + μ y) := Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq
            (by rw [abs_of_nonneg (hB_nonneg x y), abs_of_nonneg (hμ_nonneg y)])) (hμ_nonneg x)
    _ = (∑ x : V, μ x * B x y) + (∑ x : V, μ x) * μ y := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = 2 * μ y := by rw [hstat y, hμ_sum, one_mul]; ring
  have hpt (x : V) :
      (((B - stationaryProj μ) *ᵥ g) x) ^ 2 ≤ (2 * ε) * ∑ y : V, |B x y - μ y| * (g y) ^ 2 := by
    rw [show ((B - stationaryProj μ) *ᵥ g) x = ∑ y : V, (B x y - μ y) * g y by
      simp [Matrix.mulVec, dotProduct, stationaryProj_apply, sub_mul]]
    have h1 : (∑ y : V, (B x y - μ y) * g y) ^ 2 ≤ (∑ y : V, |B x y - μ y| * |g y|) ^ 2 := by
      rw [← sq_abs (∑ y : V, (B x y - μ y) * g y)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)) 2
    have hcs := weighted_sq_sum_le Finset.univ (w := fun y : V ↦ |B x y - μ y|)
      (a := fun y ↦ |g y|) (fun _ _ ↦ abs_nonneg _)
    simp_rw [sq_abs] at hcs
    exact (h1.trans hcs).trans (mul_le_mul_of_nonneg_right (hrow_abs x)
      (Finset.sum_nonneg fun y _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  rw [weightedL2Norm_def, weightedL2Norm_def, ← Real.sqrt_mul (by linarith : 0 ≤ 4 * ε)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ x : V, μ x * (((B - stationaryProj μ) *ᵥ g) x) ^ 2
      ≤ ∑ x : V, μ x * ((2 * ε) * ∑ y : V, |B x y - μ y| * (g y) ^ 2) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x) (hμ_nonneg x)
    _ = ∑ x : V, ∑ y : V, (2 * ε) * (μ x * |B x y - μ y| * (g y) ^ 2) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ y : V, ∑ x : V, (2 * ε) * (μ x * |B x y - μ y| * (g y) ^ 2) := Finset.sum_comm
    _ = (2 * ε) * ∑ y : V, (∑ x : V, μ x * |B x y - μ y|) * (g y) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [Finset.sum_mul, Finset.mul_sum]
    _ ≤ (2 * ε) * ∑ y : V, (2 * μ y) * (g y) ^ 2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hcol_abs y) (sq_nonneg _))
        (by linarith)
    _ = (4 * ε) * ∑ y : V, μ y * (g y) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Specialization of `weightedL2Norm_sub_stationaryProj_mulVec_le` at `ε = 1 / 8`:
`weightedL2Norm μ ((B - stationaryProj μ) *ᵥ g) ≤ (1 / √2) * weightedL2Norm μ g`. -/
theorem weightedL2Norm_sub_stationaryProj_mulVec_le_one_div_sqrt_two {B : Matrix V V ℝ} {μ : V → ℝ}
    (hB_nonneg : ∀ u v, 0 ≤ B u v) (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1)
    (hstat : ∀ v, ∑ u, μ u * B u v = μ v)
    (htv : ∀ x : V, tvDistVec (B x) μ ≤ 1 / 8) (g : V → ℝ) :
    weightedL2Norm μ ((B - stationaryProj μ) *ᵥ g) ≤ (1 / Real.sqrt 2) * weightedL2Norm μ g := by
  have h := weightedL2Norm_sub_stationaryProj_mulVec_le hB_nonneg hμ_nonneg hμ_sum hstat
    (by norm_num : (0 : ℝ) ≤ 1 / 8) htv g
  rwa [show Real.sqrt (4 * (1 / 8 : ℝ)) = 1 / Real.sqrt 2 by
    rw [show (4 : ℝ) * (1 / 8 : ℝ) = 1 / 2 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one]]
    at h
end MixingAndSchur

/-! ### 3. Two-Dimensional Block Contraction and Stride-$T$ MGF Bounds -/
section NonReversibleChernoffProof
private lemma inv_sqrt_two_le : (1 : ℝ) / Real.sqrt 2 ≤ 71 / 100 := by
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  have hsq : (1 : ℝ) ^ 2 ≤ (71 / 100 * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
private lemma symm_two_by_two_norm_sq_le {α11 α12 α22 R a b : ℝ}
    (hα11 : 0 ≤ α11) (hα22 : 0 ≤ α22) (hR1 : α11 ≤ R) (hR2 : α22 ≤ R)
    (hdet : α12 ^ 2 ≤ (R - α11) * (R - α22)) :
    (α11 * a + α12 * b) ^ 2 + (α12 * a + α22 * b) ^ 2 ≤ R ^ 2 * (a ^ 2 + b ^ 2) := by
  have hA : 0 ≤ R ^ 2 - α11 ^ 2 - α12 ^ 2 := by nlinarith
  have hB : 0 ≤ R ^ 2 - α22 ^ 2 - α12 ^ 2 := by nlinarith
  have hdisc : (α12 * (α11 + α22)) ^ 2 ≤
      (R ^ 2 - α11 ^ 2 - α12 ^ 2) * (R ^ 2 - α22 ^ 2 - α12 ^ 2) := by
    have hid : (R ^ 2 - α11 ^ 2 - α12 ^ 2) * (R ^ 2 - α22 ^ 2 - α12 ^ 2) -
        (α12 * (α11 + α22)) ^ 2 =
        ((R - α11) * (R - α22) - α12 ^ 2) * ((R + α11) * (R + α22) - α12 ^ 2) := by ring
    linarith [mul_nonneg (show 0 ≤ (R - α11) * (R - α22) - α12 ^ 2 by linarith)
      (show 0 ≤ (R + α11) * (R + α22) - α12 ^ 2 by nlinarith)]
  have hquad : 0 ≤ (R ^ 2 - α11 ^ 2 - α12 ^ 2) * a ^ 2 - 2 * (α12 * (α11 + α22)) * a * b +
      (R ^ 2 - α22 ^ 2 - α12 ^ 2) * b ^ 2 := by
    by_cases hA0 : R ^ 2 - α11 ^ 2 - α12 ^ 2 = 0
    · rw [hA0, zero_mul] at hdisc
      have hmid : α12 * (α11 + α22) = 0 := by nlinarith [sq_nonneg (α12 * (α11 + α22))]
      rw [hA0, hmid]; nlinarith [sq_nonneg b]
    · have hcs : ((R ^ 2 - α11 ^ 2 - α12 ^ 2) * a - (α12 * (α11 + α22)) * b) ^ 2 +
          ((R ^ 2 - α11 ^ 2 - α12 ^ 2) * (R ^ 2 - α22 ^ 2 - α12 ^ 2) -
            (α12 * (α11 + α22)) ^ 2) * b ^ 2 =
          (R ^ 2 - α11 ^ 2 - α12 ^ 2) *
            ((R ^ 2 - α11 ^ 2 - α12 ^ 2) * a ^ 2 - 2 * (α12 * (α11 + α22)) * a * b +
              (R ^ 2 - α22 ^ 2 - α12 ^ 2) * b ^ 2) := by ring
      exact nonneg_of_mul_nonneg_right
        (hcs ▸ add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.2 hdisc) (sq_nonneg b)))
        (lt_of_le_of_ne hA (Ne.symm hA0))
  linarith [show R ^ 2 * (a ^ 2 + b ^ 2) - ((α11 * a + α12 * b) ^ 2 + (α12 * a + α22 * b) ^ 2) =
    (R ^ 2 - α11 ^ 2 - α12 ^ 2) * a ^ 2 - 2 * (α12 * (α11 + α22)) * a * b +
      (R ^ 2 - α22 ^ 2 - α12 ^ 2) * b ^ 2 by ring]
private lemma two_by_two_quad_of_bounds {m11 m12 m22 lam R a b : ℝ} (hlam : 0 ≤ lam)
    (hR1 : m11 ^ 2 + m12 ^ 2 * lam ≤ R) (hR2 : m12 ^ 2 + m22 ^ 2 * lam ≤ R)
    (hdet : (m12 * (m11 + m22 * lam)) ^ 2 ≤
      (R - (m11 ^ 2 + m12 ^ 2 * lam)) * (R - (m12 ^ 2 + m22 ^ 2 * lam))) :
    let c1 := m11 * a + m12 * b
    let c2 := m12 * a + m22 * b
    (m11 * c1 + m12 * lam * c2) ^ 2 + (m12 * c1 + m22 * lam * c2) ^ 2 ≤
      R ^ 2 * (a ^ 2 + b ^ 2) := by
  intro c1 c2
  rw [show m11 * c1 + m12 * lam * c2 =
        (m11 ^ 2 + m12 ^ 2 * lam) * a + (m12 * (m11 + m22 * lam)) * b by dsimp only [c1, c2]; ring,
      show m12 * c1 + m22 * lam * c2 =
        (m12 * (m11 + m22 * lam)) * a + (m12 ^ 2 + m22 ^ 2 * lam) * b by dsimp only [c1, c2]; ring]
  exact symm_two_by_two_norm_sq_le
    (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hlam))
    (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hlam)) hR1 hR2 hdet
private lemma quad_pos_tilt_bound {t p a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 9)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let eps := Real.exp (t / 2) - 1; let lam := 1 / Real.sqrt 2
    let c1 := (1 + eps * p) * a + eps * Real.sqrt p * b
    let c2 := eps * Real.sqrt p * a + (1 + eps) * b
    ((1 + eps * p) * c1 + eps * Real.sqrt p * lam * c2) ^ 2 +
        (eps * Real.sqrt p * c1 + (1 + eps) * lam * c2) ^ 2 ≤
      (1 + t * p + 6 * t ^ 2 * p) ^ 2 * (a ^ 2 + b ^ 2) := by
  intro eps lam c1 c2; set s : ℝ := Real.sqrt p; set R : ℝ := 1 + t * p + 6 * t ^ 2 * p
  have hs0 : 0 ≤ s := Real.sqrt_nonneg p; have hs2 : s ^ 2 = p := Real.sq_sqrt hp0
  have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (Real.sqrt_nonneg 2)
  have hlam1 : lam ≤ 71 / 100 := inv_sqrt_two_le
  have heps_lo : t / 2 ≤ eps := by dsimp only [eps]; linarith [Real.add_one_le_exp (t / 2)]
  have heps_hi : eps ≤ t / 2 + t ^ 2 / 4 := by
    have := Real.exp_sub_one_le_add_sq (show t / 2 ≤ 1 by linarith)
    dsimp only [eps]; linarith [show (t / 2) ^ 2 = t ^ 2 / 4 by ring]
  have heps0 : 0 ≤ eps := by linarith
  have heps_le_t : eps ≤ 19 / 36 * t := by nlinarith
  have heps_small : eps ≤ 19 / 324 := by linarith
  have hm12_sq : (eps * s) ^ 2 = eps ^ 2 * p := by rw [mul_pow, hs2]
  have hp2 : p ^ 2 ≤ p := by nlinarith
  have heps2 : eps ^ 2 ≤ 361 / 1296 * t ^ 2 := by nlinarith
  have ht2p : 0 ≤ t ^ 2 * p := mul_nonneg (sq_nonneg t) hp0
  have htp : 0 ≤ t * p := mul_nonneg ht0 hp0
  have hα11_le : (1 + eps * p) ^ 2 + (eps * s) ^ 2 * lam ≤ 1 + t * p + t ^ 2 * p := by
    rw [hm12_sq]
    have h1 : 2 * eps * p ≤ t * p + (1 / 2) * (t ^ 2 * p) := by
      have := mul_le_mul_of_nonneg_right heps_hi hp0; linarith
    have h2 : eps ^ 2 * p ^ 2 ≤ eps ^ 2 * p := mul_le_mul_of_nonneg_left hp2 (sq_nonneg eps)
    have h3 : eps ^ 2 * p * lam ≤ eps ^ 2 * p * (71 / 100) :=
      mul_le_mul_of_nonneg_left hlam1 (mul_nonneg (sq_nonneg eps) hp0)
    have h4 : eps ^ 2 * p ≤ 361 / 1296 * (t ^ 2 * p) := by
      have := mul_le_mul_of_nonneg_right heps2 hp0
      linarith [show 361 / 1296 * t ^ 2 * p = 361 / 1296 * (t ^ 2 * p) by ring]
    linarith [show (1 + eps * p) ^ 2 = 1 + 2 * eps * p + eps ^ 2 * p ^ 2 by ring]
  have hα22_le : (eps * s) ^ 2 + (1 + eps) ^ 2 * lam ≤ 8 / 10 := by
    rw [hm12_sq]
    have := mul_le_mul_of_nonneg_left hlam1 (sq_nonneg (1 + eps))
    have : eps ^ 2 * p ≤ eps ^ 2 := by simpa using mul_le_mul_of_nonneg_left hp1 (sq_nonneg eps)
    have := pow_le_pow_left₀ heps0 heps_small 2
    have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + eps) (by linarith : 1 + eps ≤ 1 + 19 / 324) 2
    linarith
  have hα12_sq : (eps * s * (1 + eps * p + (1 + eps) * lam)) ^ 2 ≤ t ^ 2 * p := by
    have := mul_le_mul_of_nonneg_left hlam1 (by linarith : 0 ≤ 1 + eps)
    have : eps * p ≤ eps := by simpa using mul_le_mul_of_nonneg_left hp1 heps0
    have hnn3 : 0 ≤ 1 + eps * p + (1 + eps) * lam :=
      add_nonneg (add_nonneg zero_le_one (mul_nonneg heps0 hp0)) (mul_nonneg (by linarith) hlam0)
    have h4 : eps * (1 + eps * p + (1 + eps) * lam) ≤ t :=
      (mul_le_mul heps_le_t (by linarith : 1 + eps * p + (1 + eps) * lam ≤ 182 / 100)
        hnn3 (by linarith)).trans (by linarith)
    have h5 : eps * s * (1 + eps * p + (1 + eps) * lam) ≤ t * s := by
      simpa [mul_assoc, mul_comm s] using mul_le_mul_of_nonneg_right h4 hs0
    exact (pow_le_pow_left₀ (mul_nonneg (mul_nonneg heps0 hs0) hnn3) h5 2).trans_eq
      (by rw [mul_pow, hs2])
  have hprod := mul_le_mul
    (show 5 * (t ^ 2 * p) ≤ R - ((1 + eps * p) ^ 2 + (eps * s) ^ 2 * lam) by
      dsimp only [R]; linarith)
    (show (1 / 5 : ℝ) ≤ R - ((eps * s) ^ 2 + (1 + eps) ^ 2 * lam) by dsimp only [R]; linarith)
    (by norm_num) (by linarith)
  exact two_by_two_quad_of_bounds hlam0 (by dsimp only [R]; linarith)
    (by dsimp only [R]; linarith) (by linarith)
private lemma quad_neg_tilt_bound {t p a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 9)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q := t / 2 - t ^ 2 / 8; let lam := 1 / Real.sqrt 2
    let c1 := (1 - q * p) * a + (t / 2) * Real.sqrt p * b
    let c2 := (t / 2) * Real.sqrt p * a + 1 * b
    ((1 - q * p) * c1 + (t / 2) * Real.sqrt p * lam * c2) ^ 2 +
        ((t / 2) * Real.sqrt p * c1 + 1 * lam * c2) ^ 2 ≤
      (1 - t * p + 6 * t ^ 2 * p) ^ 2 * (a ^ 2 + b ^ 2) := by
  intro q lam c1 c2; set s : ℝ := Real.sqrt p; set R : ℝ := 1 - t * p + 6 * t ^ 2 * p
  have hs0 : 0 ≤ s := Real.sqrt_nonneg p; have hs2 : s ^ 2 = p := Real.sq_sqrt hp0
  have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (Real.sqrt_nonneg 2)
  have hlam1 : lam ≤ 71 / 100 := inv_sqrt_two_le
  have hq0 : 0 ≤ q := by dsimp only [q]; nlinarith
  have hq_le : q ≤ t / 2 := by dsimp only [q]; nlinarith
  have h1qp : 0 ≤ 1 - q * p := by nlinarith
  have hp2 : p ^ 2 ≤ p := by nlinarith
  have ht2p : 0 ≤ t ^ 2 * p := mul_nonneg (sq_nonneg t) hp0
  have htp_le : t * p ≤ 1 / 9 := by nlinarith
  have hm12_sq : ((t / 2) * s) ^ 2 = (t / 2) ^ 2 * p := by rw [mul_pow, hs2]
  have hα11_le : (1 - q * p) ^ 2 + ((t / 2) * s) ^ 2 * lam ≤ 1 - t * p + t ^ 2 * p := by
    rw [hm12_sq]
    have := mul_le_mul_of_nonneg_left hlam1 (mul_nonneg (sq_nonneg (t / 2)) hp0)
    have h2 : q ^ 2 * p ^ 2 ≤ (t / 2) ^ 2 * p :=
      (mul_le_mul_of_nonneg_left hp2 (sq_nonneg q)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hq_le 2) hp0)
    linarith [show (1 - q * p) ^ 2 = 1 - t * p + (1 / 4) * (t ^ 2 * p) + q ^ 2 * p ^ 2 by
      dsimp only [q]; ring, show (t / 2) ^ 2 * p = (1 / 4) * (t ^ 2 * p) by ring]
  have hα22_le : ((t / 2) * s) ^ 2 + 1 ^ 2 * lam ≤ 72 / 100 := by
    rw [hm12_sq, one_pow, one_mul]
    have : (t / 2) ^ 2 * p ≤ (t / 2) ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left hp1 (sq_nonneg (t / 2))
    have := pow_le_pow_left₀ (by linarith : 0 ≤ t / 2) (by linarith : t / 2 ≤ 1 / 18) 2
    linarith
  have hα12_sq : ((t / 2) * s * (1 - q * p + 1 * lam)) ^ 2 ≤ 75 / 100 * (t ^ 2 * p) := by
    have h1 : 1 - q * p + 1 * lam ≤ 171 / 100 := by linarith [mul_nonneg hq0 hp0]
    have h2 : (t / 2) * (1 - q * p + 1 * lam) ≤ 86 / 100 * t := by nlinarith
    have h3 : (t / 2) * s * (1 - q * p + 1 * lam) ≤ 86 / 100 * (t * s) := by
      simpa [mul_assoc, mul_comm s] using mul_le_mul_of_nonneg_right h2 hs0
    have h4 := (pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (by linarith) hs0) (add_nonneg h1qp (by linarith))) h3 2).trans_eq
      (show (86 / 100 * (t * s)) ^ 2 = (86 / 100) ^ 2 * (t ^ 2 * p) by rw [mul_pow, mul_pow, hs2])
    linarith
  have hprod := mul_le_mul
    (show 5 * (t ^ 2 * p) ≤ R - ((1 - q * p) ^ 2 + ((t / 2) * s) ^ 2 * lam) by
      dsimp only [R]; linarith)
    (show (16 / 100 : ℝ) ≤ R - (((t / 2) * s) ^ 2 + 1 ^ 2 * lam) by dsimp only [R]; linarith)
    (by norm_num) (by linarith)
  exact two_by_two_quad_of_bounds hlam0 (by dsimp only [R]; linarith)
    (by dsimp only [R]; linarith) (by linarith)
private lemma sum_range_eq_sum_stride {T : ℕ} (hT : 0 < T) (r : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range r, g k =
      ∑ j : Fin T, ∑ l ∈ Finset.range ((r + T - 1 - j.val) / T), g (j.val + l * T) := by
  have hmem (j : Fin T) (l : ℕ) : l < (r + T - 1 - j.val) / T ↔ j.val + l * T < r := by
    rw [Nat.lt_div_iff_mul_lt hT]; have hj := j.isLt; omega
  symm
  rw [← Finset.sum_sigma (s := (Finset.univ : Finset (Fin T)))
    (t := fun j : Fin T ↦ Finset.range ((r + T - 1 - j.val) / T)) (f :=
        fun p ↦ g (p.1.val + p.2 * T))]
  refine Finset.sum_bij (fun p _ ↦ p.1.val + p.2 * T) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp; rw [Finset.mem_sigma] at hp
    exact Finset.mem_range.2 ((hmem p.1 p.2).1 (Finset.mem_range.1 hp.2))
  · intro p₁ _ p₂ _ heq
    have hmod : p₁.1.val = p₂.1.val := by
      have h1 := congrArg (· % T) heq
      rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt p₁.1.isLt, Nat.mod_eq_of_lt p₂.1.isLt] at h1
    exact Sigma.ext (Fin.ext hmod) (heq_of_eq (Nat.eq_of_mul_eq_mul_right hT (by omega)))
  · intro k hk; rw [Finset.mem_range] at hk
    refine ⟨⟨⟨k % T, Nat.mod_lt k hT⟩, k / T⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _,
      Finset.mem_range.2 ((hmem _ _).2 (by linarith [Nat.div_add_mod k T, mul_comm (k / T) T]))⟩,
      by linarith [Nat.div_add_mod k T, mul_comm (k / T) T]⟩
private lemma integrable_exp_sum_of_mem_Icc {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (ν_meas : Measure V) [IsFiniteMeasure ν_meas] (κ : Kernel V V) [IsMarkovKernel κ]
    {f : V → ℝ} (hf : ∀ v, f v ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) (φ : ℕ → ℕ) (n : ℕ) :
    Integrable (fun ω : ℕ → V ↦ Real.exp (s * ∑ l ∈ Finset.range n, f (ω (φ l))))
      (TauCeti.Probability.markovChainLaw ν_meas κ) :=
  ProbabilityTheory.integrable_exp_mul_of_mem_Icc (a := 0) (b := (n : ℝ))
    (Finset.measurable_sum _ fun l _ ↦
      (measurable_of_countable f).comp (measurable_pi_apply _)).aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ ⟨Finset.sum_nonneg fun l _ ↦ (hf (ω (φ l))).1,
      (Finset.sum_le_sum fun l _ ↦ (hf (ω (φ l))).2).trans_eq (by simp)⟩)
private lemma integral_exp_sum_le_of_stride_mgf {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (ν_meas : Measure V) [IsProbabilityMeasure ν_meas] (κ : Kernel V V) [IsMarkovKernel κ]
    {T : ℕ} (hT : 0 < T) (r : ℕ) {f : V → ℝ} (hf : ∀ v, f v ∈ Set.Icc (0 : ℝ) 1) {s α K : ℝ}
    (hK : 0 < K)
    (hstride : ∀ j : Fin T,
      let m_j := (r + T - 1 - j.val) / T
      ∫ ω, Real.exp (s * ∑ l ∈ Finset.range m_j, f (ω (j.val + l * T)))
          ∂TauCeti.Probability.markovChainLaw ν_meas κ ≤ K * Real.exp (α * (m_j : ℝ))) :
    ∫ ω, Real.exp ((s / (T : ℝ)) * ∑ k ∈ Finset.range r, f (ω k))
        ∂TauCeti.Probability.markovChainLaw ν_meas κ ≤ K * Real.exp (α * (r : ℝ) / (T : ℝ)) := by
  set P := TauCeti.Probability.markovChainLaw ν_meas κ
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  set m : Fin T → ℕ := fun j ↦ (r + T - 1 - j.val) / T
  set B : Fin T → ℝ := fun j ↦ K * Real.exp (α * (m j : ℝ))
  have hB_pos (j : Fin T) : 0 < B j := mul_pos hK (Real.exp_pos _)
  set Z : Fin T → (ℕ → V) → ℝ := fun j ω ↦
    Real.exp (s * ∑ l ∈ Finset.range (m j), f (ω (j.val + l * T)))
  have hsum_m : ∑ j : Fin T, (m j : ℝ) = (r : ℝ) := by
    simpa [m] using (sum_range_eq_sum_stride hT r (fun _ ↦ (1 : ℝ))).symm
  have hpt (ω : ℕ → V) :
      Real.exp ((s / (T : ℝ)) * ∑ k ∈ Finset.range r, f (ω k)) /
          (K * Real.exp (α * (r : ℝ) / (T : ℝ))) ≤
        ∑ j : Fin T, (1 / (T : ℝ)) * (Z j ω / B j) := by
    have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin T))
      (fun _ ↦ (1 : ℝ) / (T : ℝ)) (fun j ↦ Z j ω / B j) (fun _ _ ↦ by positivity)
      (by simp [hT_pos.ne']) (fun j _ ↦ div_nonneg (Real.exp_pos _).le (hB_pos j).le)
    refine le_trans (le_of_eq ?_) hamgm
    rw [show ∏ j : Fin T, (Z j ω / B j) ^ ((1 : ℝ) / (T : ℝ)) =
        (∏ j : Fin T, Z j ω ^ ((1 : ℝ) / (T : ℝ))) /
          (∏ j : Fin T, B j ^ ((1 : ℝ) / (T : ℝ))) by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ Real.div_rpow (Real.exp_pos _).le (hB_pos j).le _]
    congr 1
    · calc Real.exp ((s / (T : ℝ)) * ∑ k ∈ Finset.range r, f (ω k))
          = Real.exp (∑ j : Fin T, (s * ∑ l ∈ Finset.range (m j), f (ω (j.val + l * T))) *
              ((1 : ℝ) / (T : ℝ))) := by
            rw [sum_range_eq_sum_stride hT r (fun k ↦ f (ω k)), Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∏ j : Fin T, Real.exp ((s * ∑ l ∈ Finset.range (m j), f (ω (j.val + l * T))) *
              ((1 : ℝ) / (T : ℝ))) := Real.exp_sum _ _
        _ = ∏ j : Fin T, Z j ω ^ ((1 : ℝ) / (T : ℝ)) :=
            Finset.prod_congr rfl fun j _ ↦ by dsimp only [Z]; exact Real.exp_mul _ _
    · calc K * Real.exp (α * (r : ℝ) / (T : ℝ))
          = K ^ ((T : ℝ) * ((1 : ℝ) / (T : ℝ))) *
              Real.exp (∑ j : Fin T, (α * (m j : ℝ)) * ((1 : ℝ) / (T : ℝ))) := by
            rw [mul_one_div_cancel hT_pos.ne', Real.rpow_one, ← Finset.sum_mul, ← Finset.mul_sum,
              hsum_m]; congr 2; ring
        _ = (∏ _j : Fin T, K ^ ((1 : ℝ) / (T : ℝ))) *
              ∏ j : Fin T, Real.exp ((α * (m j : ℝ)) * ((1 : ℝ) / (T : ℝ))) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
              ← Real.rpow_mul hK.le, Real.exp_sum, mul_comm ((1 : ℝ) / (T : ℝ))]
        _ = ∏ j : Fin T, B j ^ ((1 : ℝ) / (T : ℝ)) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun j _ ↦ by
              rw [Real.exp_mul, ← Real.mul_rpow hK.le (Real.exp_pos _).le]
  have hint_lhs := integrable_exp_sum_of_mem_Icc ν_meas κ hf (s / (T : ℝ)) (fun l ↦ l) r
  have hint_term (j : Fin T) : Integrable (fun ω ↦ (1 / (T : ℝ)) * (Z j ω / B j)) P :=
    ((integrable_exp_sum_of_mem_Icc ν_meas κ hf s (fun l ↦ j.val + l * T) (m j)).div_const
      (B j)).const_mul _
  refine (div_le_one (mul_pos hK (Real.exp_pos _))).1 ?_
  calc (∫ ω, Real.exp ((s / (T : ℝ)) * ∑ k ∈ Finset.range r, f (ω k)) ∂P) /
          (K * Real.exp (α * (r : ℝ) / (T : ℝ)))
      = ∫ ω, Real.exp ((s / (T : ℝ)) * ∑ k ∈ Finset.range r, f (ω k)) /
          (K * Real.exp (α * (r : ℝ) / (T : ℝ))) ∂P := (integral_div _ _).symm
    _ ≤ ∫ ω, (∑ j : Fin T, (1 / (T : ℝ)) * (Z j ω / B j)) ∂P :=
        integral_mono (hint_lhs.div_const _)
          (MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint_term j) hpt
    _ = ∑ j : Fin T, (1 / (T : ℝ)) * ((∫ ω, Z j ω ∂P) / B j) := by
        rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_term j]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, integral_div]
    _ ≤ ∑ _j : Fin T, (1 / (T : ℝ)) * 1 := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left ((div_le_one (hB_pos j)).2 (hstride j)) (by positivity)
    _ = 1 := by simp [hT_pos.ne']
variable {V : Type*} [Fintype V]
private lemma weightedL2Norm_sq_decomp {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v)
    (hμ_sum : ∑ v, μ v = 1) (u : V → ℝ) :
    let α := ∑ v : V, μ v * u v
    (weightedL2Norm μ u) ^ 2 = α ^ 2 + (weightedL2Norm μ (fun v ↦ u v - α)) ^ 2 := by
  intro α; rw [weightedL2Norm_sq hμ_nonneg, weightedL2Norm_sq hμ_nonneg]
  have h : ∑ v : V, μ v * (u v - α) ^ 2 =
      (∑ v : V, μ v * (u v) ^ 2) - 2 * α * (∑ v : V, μ v * u v) + α ^ 2 * ∑ v : V, μ v := by
    simp_rw [show ∀ v : V, μ v * (u v - α) ^ 2 =
        μ v * (u v) ^ 2 - 2 * α * (μ v * u v) + α ^ 2 * μ v from fun v ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h, hμ_sum, mul_one]
  change ∑ v, μ v * (u v) ^ 2 = α ^ 2 + (∑ v, μ v * (u v) ^ 2 - 2 * α * α + α ^ 2); ring
private lemma diag_mul_decomp {μ d : V → ℝ} {a11 a12 a22 : ℝ}
    (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1)
    (hd_nonneg : ∀ v, 0 ≤ d v) (hd_le : ∀ v, d v ≤ a22)
    (hmean_d : ∑ v, μ v * d v ≤ a11) (hdiff_l2 : weightedL2Norm μ (fun v ↦ d v - 1) ≤ a12)
    (u : V → ℝ) :
    let v_out : V → ℝ := fun v ↦ d v * u v
    let α_in := ∑ v : V, μ v * u v; let β_in := weightedL2Norm μ (fun v ↦ u v - α_in)
    let α_out := ∑ v : V, μ v * v_out v; let β_out := weightedL2Norm μ (fun v ↦ v_out v - α_out)
    |α_out| ≤ a11 * |α_in| + a12 * β_in ∧ β_out ≤ a12 * |α_in| + a22 * β_in := by
  intro v_out α_in β_in α_out β_out; set w : V → ℝ := fun v ↦ u v - α_in
  have hw_mean : ∑ v : V, μ v * w v = 0 := by
    simp only [w, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ_sum, one_mul, α_in,
      sub_self]
  have hα_out : |α_out| ≤ a11 * |α_in| + a12 * β_in := by
    have hdecomp : α_out = α_in * (∑ v : V, μ v * d v) + weightedL2Inner μ (fun v ↦ d v - 1) w := by
      rw [weightedL2Inner_def]; dsimp only [α_out, v_out, w]; rw [Finset.mul_sum]
      calc ∑ v : V, μ v * (d v * u v)
          = ∑ v : V, (α_in * (μ v * d v) + μ v * (d v - 1) * (u v - α_in) +
              μ v * (u v - α_in)) := Finset.sum_congr rfl fun v _ ↦ by ring
        _ = (∑ v : V, α_in * (μ v * d v)) + (∑ v : V, μ v * (d v - 1) * (u v - α_in)) := by
              simp_rw [Finset.sum_add_distrib, show ∑ v : V, μ v * (u v - α_in) = 0 from hw_mean,
                add_zero]
    rw [hdecomp]
    calc |α_in * (∑ v : V, μ v * d v) + weightedL2Inner μ (fun v ↦ d v - 1) w|
        ≤ |α_in * (∑ v : V, μ v * d v)| + |weightedL2Inner μ (fun v ↦ d v - 1) w| := abs_add_le _ _
      _ ≤ a11 * |α_in| + weightedL2Norm μ (fun v ↦ d v - 1) * β_in := by
          refine add_le_add ?_ (abs_weightedL2Inner_le hμ_nonneg _ _)
          rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun v _ ↦
            mul_nonneg (hμ_nonneg v) (hd_nonneg v)), mul_comm]
          exact mul_le_mul_of_nonneg_right hmean_d (abs_nonneg _)
      _ ≤ a11 * |α_in| + a12 * β_in :=
          add_le_add_right (mul_le_mul_of_nonneg_right hdiff_l2 (weightedL2Norm_nonneg _ _)) _
  refine ⟨hα_out, ?_⟩
  let g1 : V → ℝ := fun v ↦ α_in * (d v - 1); let g2 : V → ℝ := fun v ↦ d v * w v
  have ha22 : 0 ≤ a22 := by
    by_cases hE : IsEmpty V
    · have : ∑ v : V, μ v = 0 := by simp
      linarith
    · obtain ⟨v₀⟩ := not_isEmpty_iff.mp hE; exact (hd_nonneg v₀).trans (hd_le v₀)
  have hproj_le (h : V → ℝ) :
      weightedL2Norm μ (fun v ↦ h v - ∑ y, μ y * h y) ≤ weightedL2Norm μ h := by
    have := weightedL2Norm_sq_decomp hμ_nonneg hμ_sum h
    exact le_of_sq_le_sq (by nlinarith [sq_nonneg (∑ y, μ y * h y)]) (weightedL2Norm_nonneg μ h)
  have htri (h₁ h₂ : V → ℝ) :
      weightedL2Norm μ (fun v ↦ h₁ v + h₂ v) ≤ weightedL2Norm μ h₁ + weightedL2Norm μ h₂ := by
    refine le_of_sq_le_sq ?_ (add_nonneg (weightedL2Norm_nonneg _ _) (weightedL2Norm_nonneg _ _))
    rw [weightedL2Norm_sq hμ_nonneg, add_sq, weightedL2Norm_sq hμ_nonneg,
      weightedL2Norm_sq hμ_nonneg]
    have hexp : ∑ v : V, μ v * (h₁ v + h₂ v) ^ 2 = (∑ v : V, μ v * (h₁ v) ^ 2) +
        2 * weightedL2Inner μ h₁ h₂ + ∑ v : V, μ v * (h₂ v) ^ 2 := by
      simp_rw [show ∀ v : V, μ v * (h₁ v + h₂ v) ^ 2 =
          μ v * (h₁ v) ^ 2 + 2 * (μ v * h₁ v * h₂ v) + μ v * (h₂ v) ^ 2 from fun v ↦ by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, weightedL2Inner_def]
    rw [hexp]; linarith [(abs_le.1 (abs_weightedL2Inner_le hμ_nonneg h₁ h₂)).2]
  have hshift : (fun v ↦ v_out v - α_out) = fun v ↦ (g1 v + g2 v) - ∑ y, μ y * (g1 y + g2 y) := by
    funext v
    have hpt (y : V) : v_out y = α_in + (g1 y + g2 y) := by dsimp only [v_out, g1, g2, w]; ring
    have hsum : α_out = α_in + ∑ y, μ y * (g1 y + g2 y) := by
      dsimp only [α_out]
      simp_rw [hpt, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ_sum, one_mul]
    rw [hpt v, hsum]; ring
  have hg1_norm : weightedL2Norm μ g1 ≤ a12 * |α_in| := by
    rw [show g1 = α_in • (fun v ↦ d v - 1) from rfl, weightedL2Norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right hdiff_l2 (abs_nonneg _)
  have hg2_norm : weightedL2Norm μ g2 ≤ a22 * β_in := by
    dsimp only [β_in]
    rw [weightedL2Norm_def, weightedL2Norm_def, show a22 * Real.sqrt (∑ v, μ v * (u v - α_in) ^ 2) =
      Real.sqrt (a22 ^ 2 * ∑ v, μ v * (u v - α_in) ^ 2) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha22]]
    refine Real.sqrt_le_sqrt ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    calc μ v * (g2 v) ^ 2 = (d v) ^ 2 * (μ v * (u v - α_in) ^ 2) := by dsimp only [g2, w]; ring
      _ ≤ a22 ^ 2 * (μ v * (u v - α_in) ^ 2) := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hd_nonneg v) (hd_le v) 2) (mul_nonneg (hμ_nonneg v) (sq_nonneg _))
  calc β_out = weightedL2Norm μ (fun v ↦ (g1 v + g2 v) - ∑ y, μ y * (g1 y + g2 y)) := by
          rw [← hshift]
    _ ≤ weightedL2Norm μ (fun v ↦ g1 v + g2 v) := hproj_le _
    _ ≤ weightedL2Norm μ g1 + weightedL2Norm μ g2 := htri g1 g2
    _ ≤ a12 * |α_in| + a22 * β_in := add_le_add hg1_norm hg2_norm
private lemma one_step_diag_mulVec_diag_norm_le {B : Matrix V V ℝ} {μ d : V → ℝ}
    {m11 m12 m22 R : ℝ}
    (hB_nonneg : ∀ u v, 0 ≤ B u v) (hB_row : ∀ u, ∑ v, B u v = 1)
    (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1)
    (hstat : ∀ v, ∑ u, μ u * B u v = μ v) (htv : ∀ x : V, tvDistVec (B x) μ ≤ 1 / 8)
    (hd_nonneg : ∀ v, 0 ≤ d v) (hd_le : ∀ v, d v ≤ m22)
    (hmean_d : ∑ v, μ v * d v ≤ m11) (hdiff_l2 : weightedL2Norm μ (fun v ↦ d v - 1) ≤ m12)
    (hm11 : 0 ≤ m11) (hm12 : 0 ≤ m12) (hm22 : 0 ≤ m22) (hR0 : 0 ≤ R)
    (hquad : ∀ a b : ℝ, let lam := 1 / Real.sqrt 2; let c1 := m11 * a + m12 * b
      let c2 := m12 * a + m22 * b
      (m11 * c1 + m12 * lam * c2) ^ 2 + (m12 * c1 + m22 * lam * c2) ^ 2 ≤ R ^ 2 * (a ^ 2 + b ^ 2))
    (u : V → ℝ) :
    weightedL2Norm μ (fun x ↦ d x * (B *ᵥ (fun y ↦ d y * u y)) x) ≤ R * weightedL2Norm μ u := by
  set u1 : V → ℝ := fun y ↦ d y * u y; set u2 : V → ℝ := B *ᵥ u1
  set u3 : V → ℝ := fun x ↦ d x * u2 x; set lam : ℝ := 1 / Real.sqrt 2
  have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (Real.sqrt_nonneg 2)
  obtain ⟨hα1, hβ1⟩ := diag_mul_decomp hμ_nonneg hμ_sum hd_nonneg hd_le hmean_d hdiff_l2 u
  obtain ⟨hα3, hβ3⟩ := diag_mul_decomp hμ_nonneg hμ_sum hd_nonneg hd_le hmean_d hdiff_l2 u2
  have hα2_eq : ∑ v, μ v * u2 v = ∑ v, μ v * u1 v := by
    dsimp only [u2]; simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← hstat y, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hβ2_le : weightedL2Norm μ (fun x ↦ u2 x - ∑ v, μ v * u2 v) ≤
      lam * weightedL2Norm μ (fun y ↦ u1 y - ∑ v, μ v * u1 v) := by
    set α1 := ∑ v, μ v * u1 v
    rw [show (fun x ↦ u2 x - ∑ v, μ v * u2 v) =
        (B - stationaryProj μ) *ᵥ (fun y ↦ u1 y - α1) by
      funext x; rw [hα2_eq]
      have h1 : ((B - stationaryProj μ) *ᵥ (fun y ↦ u1 y - α1)) x =
          (∑ y, B x y * (u1 y - α1)) - ∑ y, μ y * (u1 y - α1) := by
        simp [Matrix.mulVec, dotProduct, stationaryProj_apply, sub_mul, Finset.sum_sub_distrib]
      have h2 : ∑ y, B x y * (u1 y - α1) = u2 x - α1 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hB_row x, one_mul]; rfl
      have h3 : ∑ y, μ y * (u1 y - α1) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ_sum, one_mul, α1, sub_self]
      rw [h1, h2, h3, sub_zero]]
    exact weightedL2Norm_sub_stationaryProj_mulVec_le_one_div_sqrt_two hB_nonneg hμ_nonneg hμ_sum
      hstat htv (fun y ↦ u1 y - α1)
  set α0 := ∑ v, μ v * u v; set β0 := weightedL2Norm μ (fun v ↦ u v - α0)
  set α3 := ∑ v, μ v * u3 v; set β3 := weightedL2Norm μ (fun v ↦ u3 v - α3)
  set c1 := m11 * |α0| + m12 * β0; set c2 := m12 * |α0| + m22 * β0
  have hα2_c1 : |∑ v, μ v * u2 v| ≤ c1 := by rw [hα2_eq]; exact hα1
  have hβ2_c2 : weightedL2Norm μ (fun x ↦ u2 x - ∑ v, μ v * u2 v) ≤ lam * c2 :=
    hβ2_le.trans (mul_le_mul_of_nonneg_left hβ1 hlam0)
  have hα3_le : |α3| ≤ m11 * c1 + m12 * lam * c2 := by
    have := mul_le_mul_of_nonneg_left hα2_c1 hm11; have := mul_le_mul_of_nonneg_left hβ2_c2 hm12
    linarith [hα3, show m12 * (lam * c2) = m12 * lam * c2 by ring]
  have hβ3_le : β3 ≤ m12 * c1 + m22 * lam * c2 := by
    have := mul_le_mul_of_nonneg_left hα2_c1 hm12; have := mul_le_mul_of_nonneg_left hβ2_c2 hm22
    linarith [hβ3, show m22 * (lam * c2) = m22 * lam * c2 by ring]
  refine le_of_sq_le_sq ?_ (mul_nonneg hR0 (weightedL2Norm_nonneg μ u))
  rw [mul_pow, weightedL2Norm_sq_decomp hμ_nonneg hμ_sum u3,
    weightedL2Norm_sq_decomp hμ_nonneg hμ_sum u]
  have hsq1 : α3 ^ 2 ≤ (m11 * c1 + m12 * lam * c2) ^ 2 := by
    rw [← sq_abs α3]; exact pow_le_pow_left₀ (abs_nonneg _) hα3_le 2
  have hsq2 : β3 ^ 2 ≤ (m12 * c1 + m22 * lam * c2) ^ 2 :=
    pow_le_pow_left₀ (weightedL2Norm_nonneg _ _) hβ3_le 2
  have hq := hquad |α0| β0; rw [sq_abs] at hq
  change α3 ^ 2 + β3 ^ 2 ≤ R ^ 2 * (α0 ^ 2 + β0 ^ 2); linarith
private lemma one_step_pos_tilt_norm_le {B : Matrix V V ℝ} {μ f : V → ℝ} {t : ℝ}
    (hB_nonneg : ∀ u v, 0 ≤ B u v) (hB_row : ∀ u, ∑ v, B u v = 1)
    (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1)
    (hstat : ∀ v, ∑ u, μ u * B u v = μ v) (htv : ∀ x : V, tvDistVec (B x) μ ≤ 1 / 8)
    (hf : ∀ v, f v ∈ Set.Icc (0 : ℝ) 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 9) (u : V → ℝ) :
    let d : V → ℝ := fun v ↦ Real.exp ((t / 2) * f v); let p : ℝ := ∑ v : V, μ v * f v
    weightedL2Norm μ (fun x ↦ d x * (B *ᵥ (fun y ↦ d y * u y)) x) ≤
      Real.exp (t * p + 6 * t ^ 2 * p) * weightedL2Norm μ u := by
  intro d p; set eps := Real.exp (t / 2) - 1
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun v _ ↦ mul_nonneg (hμ_nonneg v) (hf v).1
  have hp1 : p ≤ 1 :=
    (Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hf v).2 (hμ_nonneg v)).trans_eq
      (by simp [hμ_sum])
  have heps0 : 0 ≤ eps := by dsimp only [eps]; linarith [Real.add_one_le_exp (t / 2)]
  have hchord (v : V) : 0 ≤ d v - 1 ∧ d v - 1 ≤ eps * f v :=
    ⟨sub_nonneg.2 (Real.one_le_exp (mul_nonneg (by linarith) (hf v).1)), by
      have h := exp_mul_le_one_add_mul_of_mem_Icc (t := t / 2) (hf v)
      dsimp only [d, eps]; linarith⟩
  have hdiff_l2 : weightedL2Norm μ (fun v ↦ d v - 1) ≤ eps * Real.sqrt p := by
    rw [weightedL2Norm_def, show eps * Real.sqrt p = Real.sqrt (eps ^ 2 * p) by
      rw [Real.sqrt_mul (sq_nonneg eps), Real.sqrt_sq heps0]]
    refine Real.sqrt_le_sqrt ?_
    rw [show eps ^ 2 * p = ∑ v : V, μ v * (eps ^ 2 * f v) by
      dsimp only [p]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (hμ_nonneg v)
    have := pow_le_pow_left₀ (hchord v).1 (hchord v).2 2
    have : (f v) ^ 2 ≤ f v := by nlinarith [(hf v).1, (hf v).2]
    nlinarith [sq_nonneg eps]
  have hmean_d : ∑ v : V, μ v * d v ≤ 1 + eps * p := calc
    ∑ v : V, μ v * d v ≤ ∑ v : V, μ v * (1 + eps * f v) := Finset.sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_left (by linarith [(hchord v).2]) (hμ_nonneg v)
    _ = 1 + eps * p := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hμ_sum, p, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hd_le (v : V) : d v ≤ 1 + eps := by
    have h1 := (hchord v).2
    have h2 : eps * f v ≤ eps := by nlinarith [(hf v).2]
    linarith
  exact (one_step_diag_mulVec_diag_norm_le hB_nonneg hB_row hμ_nonneg hμ_sum hstat htv
    (fun _ ↦ (Real.exp_pos _).le) hd_le hmean_d hdiff_l2 (by positivity) (by positivity)
    (by positivity) (by positivity : 0 ≤ 1 + t * p + 6 * t ^ 2 * p)
    (fun a b ↦ quad_pos_tilt_bound (a := a) (b := b) ht0 ht1 hp0 hp1) u).trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (t * p + 6 * t ^ 2 * p)])
      (weightedL2Norm_nonneg μ u))
private lemma one_step_neg_tilt_norm_le {B : Matrix V V ℝ} {μ f : V → ℝ} {t : ℝ}
    (hB_nonneg : ∀ u v, 0 ≤ B u v) (hB_row : ∀ u, ∑ v, B u v = 1)
    (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1)
    (hstat : ∀ v, ∑ u, μ u * B u v = μ v) (htv : ∀ x : V, tvDistVec (B x) μ ≤ 1 / 8)
    (hf : ∀ v, f v ∈ Set.Icc (0 : ℝ) 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 9) (u : V → ℝ) :
    let d : V → ℝ := fun v ↦ Real.exp (-(t / 2) * f v); let p : ℝ := ∑ v : V, μ v * f v
    weightedL2Norm μ (fun x ↦ d x * (B *ᵥ (fun y ↦ d y * u y)) x) ≤
      Real.exp (-t * p + 6 * t ^ 2 * p) * weightedL2Norm μ u := by
  intro d p; set q := t / 2 - t ^ 2 / 8
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun v _ ↦ mul_nonneg (hμ_nonneg v) (hf v).1
  have hp1 : p ≤ 1 :=
    (Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hf v).2 (hμ_nonneg v)).trans_eq
      (by simp [hμ_sum])
  have h1_sub_d (v : V) : 0 ≤ 1 - d v ∧ 1 - d v ≤ (t / 2) * f v :=
    ⟨sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [(hf v).1])),
      by dsimp only [d]; linarith [Real.add_one_le_exp (-(t / 2) * f v)]⟩
  have hd_upper (v : V) : d v ≤ 1 - q * f v := by
    have := Real.exp_neg_sub_one_le (mul_nonneg (by linarith : 0 ≤ t / 2) (hf v).1)
    have : (f v) ^ 2 ≤ f v := by nlinarith [(hf v).1, (hf v).2]
    dsimp only [d, q]; rw [neg_mul]; nlinarith [sq_nonneg t]
  have hdiff_l2 : weightedL2Norm μ (fun v ↦ d v - 1) ≤ (t / 2) * Real.sqrt p := by
    rw [weightedL2Norm_def, show (t / 2) * Real.sqrt p = Real.sqrt ((t / 2) ^ 2 * p) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]]
    refine Real.sqrt_le_sqrt ?_
    rw [show (t / 2) ^ 2 * p = ∑ v : V, μ v * ((t / 2) ^ 2 * f v) by
      dsimp only [p]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (hμ_nonneg v)
    rw [show (d v - 1) ^ 2 = (1 - d v) ^ 2 by ring]
    have := pow_le_pow_left₀ (h1_sub_d v).1 (h1_sub_d v).2 2
    have : (f v) ^ 2 ≤ f v := by nlinarith [(hf v).1, (hf v).2]
    nlinarith [sq_nonneg (t / 2)]
  have hmean_d : ∑ v : V, μ v * d v ≤ 1 - q * p := calc
    ∑ v : V, μ v * d v ≤ ∑ v : V, μ v * (1 - q * f v) :=
        Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hd_upper v) (hμ_nonneg v)
    _ = 1 - q * p := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hμ_sum, p, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact (one_step_diag_mulVec_diag_norm_le hB_nonneg hB_row hμ_nonneg hμ_sum hstat htv
    (fun _ ↦ (Real.exp_pos _).le) (fun v ↦ by linarith [(h1_sub_d v).1]) hmean_d hdiff_l2
    (by dsimp only [q]; nlinarith) (by positivity) zero_le_one (by nlinarith)
    (fun a b ↦ quad_neg_tilt_bound (a := a) (b := b) ht0 ht1 hp0 hp1) u).trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-t * p + 6 * t ^ 2 * p)])
      (weightedL2Norm_nonneg μ u))
private lemma vecMul_eq_zero_of_mu_eq_zero {A : Matrix V V ℝ} {μ ρ : V → ℝ}
    (hA_nonneg : ∀ u v, 0 ≤ A u v) (hμ_nonneg : ∀ v, 0 ≤ μ v)
    (hstat : ∀ v, ∑ u, μ u * A u v = μ v) (habs : ∀ v, μ v = 0 → ρ v = 0)
    {v : V} (hv : μ v = 0) : (ρ ᵥ* A) v = 0 := by
  have hterm0 : ∀ u : V, μ u * A u v = 0 := fun u ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ mul_nonneg (hμ_nonneg w) (hA_nonneg w v)).1
      ((hstat v).trans hv) u (Finset.mem_univ u)
  simp only [Matrix.vecMul, dotProduct]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rcases mul_eq_zero.1 (hterm0 u) with hμu | hAuv
  · rw [habs u hμu, zero_mul]
  · rw [hAuv, mul_zero]
private lemma weightedL2Norm_density_vecMul_le {A : Matrix V V ℝ} {μ ρ : V → ℝ}
    (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v, A u v = 1)
    (hμ_nonneg : ∀ v, 0 ≤ μ v) (hstat : ∀ v, ∑ u, μ u * A u v = μ v)
    (habs : ∀ v, μ v = 0 → ρ v = 0) :
    weightedL2Norm μ (fun v ↦ (ρ ᵥ* A) v / μ v) ≤ weightedL2Norm μ (fun v ↦ ρ v / μ v) := by
  rw [weightedL2Norm_def, weightedL2Norm_def]; refine Real.sqrt_le_sqrt ?_
  have hpt (v : V) : μ v * ((ρ ᵥ* A) v / μ v) ^ 2 ≤ ∑ u : V, (μ u * A u v) * (ρ u / μ u) ^ 2 := by
    by_cases hμv : μ v = 0
    · simp only [hμv, zero_mul]
      exact Finset.sum_nonneg fun u _ ↦
        mul_nonneg (mul_nonneg (hμ_nonneg u) (hA_nonneg u v)) (sq_nonneg _)
    · have hrep : (ρ ᵥ* A) v = ∑ u : V, (μ u * A u v) * (ρ u / μ u) := by
        simp only [Matrix.vecMul, dotProduct]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hμu : μ u = 0
        · simp [hμu, habs u hμu]
        · field_simp [hμu]
      have hcs := weighted_sq_sum_le Finset.univ (w := fun u : V ↦ μ u * A u v)
        (a := fun u ↦ ρ u / μ u) (fun u _ ↦ mul_nonneg (hμ_nonneg u) (hA_nonneg u v))
      rw [← hrep, hstat v] at hcs
      rw [show μ v * ((ρ ᵥ* A) v / μ v) ^ 2 = ((ρ ᵥ* A) v) ^ 2 / μ v by field_simp [hμv],
        div_le_iff₀ (lt_of_le_of_ne (hμ_nonneg v) (Ne.symm hμv))]; linarith
  calc ∑ v : V, μ v * ((ρ ᵥ* A) v / μ v) ^ 2
      ≤ ∑ v : V, ∑ u : V, (μ u * A u v) * (ρ u / μ u) ^ 2 := Finset.sum_le_sum fun v _ ↦ hpt v
    _ = ∑ u : V, (∑ v : V, A u v) * (μ u * (ρ u / μ u) ^ 2) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ u : V, μ u * (ρ u / μ u) ^ 2 :=
          Finset.sum_congr rfl fun u _ ↦ by rw [hA_row u, one_mul]
private lemma weightedL2Norm_density_vecMul_pow_le [DecidableEq V] {A : Matrix V V ℝ} {μ ρ : V → ℝ}
    (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v, A u v = 1)
    (hμ_nonneg : ∀ v, 0 ≤ μ v) (hstat : ∀ v, ∑ u, μ u * A u v = μ v)
    (habs : ∀ v, μ v = 0 → ρ v = 0) (j : ℕ) :
    (∀ v, μ v = 0 → (ρ ᵥ* A ^ j) v = 0) ∧
      weightedL2Norm μ (fun v ↦ (ρ ᵥ* A ^ j) v / μ v) ≤ weightedL2Norm μ (fun v ↦ ρ v / μ v) := by
  induction j with
  | zero => simpa using habs
  | succ j ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    exact ⟨fun v hv ↦ vecMul_eq_zero_of_mu_eq_zero hA_nonneg hμ_nonneg hstat ih.1 hv,
      (weightedL2Norm_density_vecMul_le hA_nonneg hA_row hμ_nonneg hstat ih.1).trans ih.2⟩
private lemma one_le_weightedL2Norm_density {μ ρ : V → ℝ}
    (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1) (hρ_sum : ∑ v, ρ v = 1)
    (habs : ∀ v, μ v = 0 → ρ v = 0) : 1 ≤ weightedL2Norm μ (fun v ↦ ρ v / μ v) := by
  have h1 : (1 : ℝ) = weightedL2Inner μ (fun _ ↦ 1) (fun v ↦ ρ v / μ v) := by
    rw [weightedL2Inner_def]; simp only [mul_one]; rw [← hρ_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hμv : μ v = 0
    · simp [hμv, habs v hμv]
    · field_simp [hμv]
  have hcs := abs_weightedL2Inner_le hμ_nonneg (fun _ ↦ 1) (fun v ↦ ρ v / μ v)
  rw [← h1, abs_of_pos zero_lt_one, weightedL2Norm_def,
    show ∑ v : V, μ v * (1 : ℝ) ^ 2 = 1 by simpa using hμ_sum, Real.sqrt_one, one_mul] at hcs
  exact hcs
private lemma probVec_sum_eq_one [MeasurableSpace V] [MeasurableSingletonClass V]
    (ν_meas : Measure V) [IsProbabilityMeasure ν_meas] : ∑ v : V, (ν_meas {v}).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun v _ ↦ measure_ne_top _ _),
    ← measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.2 h)
      (fun v _ ↦ measurableSet_singleton v),
    show (⋃ v ∈ (Finset.univ : Finset V), ({v} : Set V)) = Set.univ by ext v; simp,
    measure_univ, ENNReal.toReal_one]
private def tiltedIter (B : Matrix V V ℝ) (s : ℝ) (f : V → ℝ) : ℕ → V → ℝ
  | 0 => fun x ↦ Real.exp (s * f x)
  | k + 1 => fun x ↦ Real.exp (s * f x) * (B *ᵥ tiltedIter B s f k) x
private def symTiltedIter (B : Matrix V V ℝ) (s : ℝ) (f : V → ℝ) : ℕ → V → ℝ
  | 0 => fun x ↦ Real.exp ((s / 2) * f x)
  | k + 1 => fun x ↦ Real.exp ((s / 2) * f x) *
      (B *ᵥ (fun y ↦ Real.exp ((s / 2) * f y) * symTiltedIter B s f k y)) x
private lemma tiltedIter_eq_mul_symTiltedIter (B : Matrix V V ℝ) (s : ℝ) (f : V → ℝ) (k : ℕ) :
    tiltedIter B s f k = fun x ↦ Real.exp ((s / 2) * f x) * symTiltedIter B s f k x := by
  induction k with
  | zero => funext x; simp only [tiltedIter, symTiltedIter, ← Real.exp_add]; congr 1; ring
  | succ k ih =>
    funext x; simp only [tiltedIter, symTiltedIter, ih]
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
private lemma sum_mul_tiltedIter_le {B : Matrix V V ℝ} {μ ρ f : V → ℝ} {s C : ℝ}
    (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1) (habs : ∀ v, μ v = 0 → ρ v = 0)
    (hf : ∀ v, f v ∈ Set.Icc (0 : ℝ) 1) (hC : 0 ≤ C)
    (hstep : ∀ u : V → ℝ, weightedL2Norm μ (fun x ↦ Real.exp ((s / 2) * f x) *
      (B *ᵥ (fun y ↦ Real.exp ((s / 2) * f y) * u y)) x) ≤ C * weightedL2Norm μ u) (k : ℕ) :
    ∑ x : V, ρ x * tiltedIter B s f k x ≤
      Real.exp (|s|) * weightedL2Norm μ (fun v ↦ ρ v / μ v) * C ^ k := by
  have hexp_le (x : V) : Real.exp ((s / 2) * f x) ≤ Real.exp (|s| / 2) :=
    Real.exp_le_exp.2 (by nlinarith [le_abs_self s, (hf x).1, (hf x).2, abs_nonneg s])
  have hsym_norm (n : ℕ) : weightedL2Norm μ (symTiltedIter B s f n) ≤
      Real.exp (|s| / 2) * C ^ n := by
    induction n with
    | zero =>
      rw [pow_zero, mul_one, weightedL2Norm_def]
      refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (Real.exp_pos _).le)
      calc ∑ x : V, μ x * (symTiltedIter B s f 0 x) ^ 2
          ≤ ∑ x : V, μ x * (Real.exp (|s| / 2)) ^ 2 := Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le (hexp_le x) 2)
              (hμ_nonneg x)
        _ = (Real.exp (|s| / 2)) ^ 2 := by rw [← Finset.sum_mul, hμ_sum, one_mul]
    | succ n ih =>
      calc weightedL2Norm μ (symTiltedIter B s f (n + 1))
          ≤ C * weightedL2Norm μ (symTiltedIter B s f n) := hstep _
        _ ≤ C * (Real.exp (|s| / 2) * C ^ n) := mul_le_mul_of_nonneg_left ih hC
        _ = Real.exp (|s| / 2) * C ^ (n + 1) := by rw [pow_succ]; ring
  have hinner : ∑ x : V, ρ x * tiltedIter B s f k x = weightedL2Inner μ
      (fun x ↦ (ρ x / μ x) * Real.exp ((s / 2) * f x)) (symTiltedIter B s f k) := by
    rw [weightedL2Inner_def, tiltedIter_eq_mul_symTiltedIter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hμx : μ x = 0
    · simp [hμx, habs x hμx]
    · field_simp [hμx]
  have hleft_norm : weightedL2Norm μ (fun x ↦ (ρ x / μ x) * Real.exp ((s / 2) * f x)) ≤
      Real.exp (|s| / 2) * weightedL2Norm μ (fun x ↦ ρ x / μ x) := by
    rw [weightedL2Norm_def, weightedL2Norm_def, show Real.exp (|s| / 2) *
        Real.sqrt (∑ x, μ x * (ρ x / μ x) ^ 2) =
        Real.sqrt ((Real.exp (|s| / 2)) ^ 2 * ∑ x, μ x * (ρ x / μ x) ^ 2) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]]
    refine Real.sqrt_le_sqrt ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [mul_pow, ← mul_assoc, mul_comm (Real.exp (|s| / 2) ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le (hexp_le x) 2)
      (mul_nonneg (hμ_nonneg x) (sq_nonneg _))
  calc ∑ x : V, ρ x * tiltedIter B s f k x
      ≤ |∑ x : V, ρ x * tiltedIter B s f k x| := le_abs_self _
    _ ≤ weightedL2Norm μ (fun x ↦ (ρ x / μ x) * Real.exp ((s / 2) * f x)) *
          weightedL2Norm μ (symTiltedIter B s f k) := by
        rw [hinner]; exact abs_weightedL2Inner_le hμ_nonneg _ _
    _ ≤ (Real.exp (|s| / 2) * weightedL2Norm μ (fun x ↦ ρ x / μ x)) *
          (Real.exp (|s| / 2) * C ^ k) :=
        mul_le_mul hleft_norm (hsym_norm k) (weightedL2Norm_nonneg _ _)
          (mul_nonneg (Real.exp_pos _).le (weightedL2Norm_nonneg _ _))
    _ = Real.exp (|s|) * weightedL2Norm μ (fun x ↦ ρ x / μ x) * C ^ k := by
        rw [show (Real.exp (|s| / 2) * weightedL2Norm μ (fun x ↦ ρ x / μ x)) *
            (Real.exp (|s| / 2) * C ^ k) = (Real.exp (|s| / 2) * Real.exp (|s| / 2)) *
            weightedL2Norm μ (fun x ↦ ρ x / μ x) * C ^ k by ring, ← Real.exp_add, add_halves]
private lemma integral_exp_stride_eq_sum_tiltedIter [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (ν_meas : Measure V) [IsProbabilityMeasure ν_meas]
    (κ : Kernel V V) [IsMarkovKernel κ] {A : Matrix V V ℝ} (hκ : ∀ u v, (κ u {v}).toReal = A u v)
    (T : ℕ) (s : ℝ) {f : V → ℝ} (hf : ∀ v, f v ∈ Set.Icc (0 : ℝ) 1) : ∀ (m j : ℕ),
      ∫ ω, Real.exp (s * ∑ l ∈ Finset.range (m + 1), f (ω (j + l * T)))
          ∂TauCeti.Probability.markovChainLaw ν_meas κ =
        ∑ x : V, ((fun v ↦ (ν_meas {v}).toReal) ᵥ* A ^ j) x * tiltedIter (A ^ T) s f m x := by
  have hmat : NNReal.toRealHom.mapMatrix κ.toMatrix = A := by
    ext u v; simpa [RingHom.mapMatrix_apply, Kernel.toMatrix_apply, ENNReal.toReal] using hκ u v
  have hpow_toReal (k : ℕ) (u v : V) : ((κ ^ k : Kernel V V) u {v}).toReal = (A ^ k) u v := by
    rw [← hmat, ← map_pow, RingHom.mapMatrix_apply, Matrix.map_apply, ← Kernel.toMatrix_pow,
      Kernel.toMatrix_apply]; simp [ENNReal.toReal]
  have hcomp_toReal (j : ℕ) (x : V) :
      (((κ ^ j : Kernel V V) ∘ₘ ν_meas) {x}).toReal =
        ((fun v ↦ (ν_meas {v}).toReal) ᵥ* A ^ j) x := by
    simpa [ENNReal.toReal, Matrix.vecMul, dotProduct, Kernel.toMatrix_apply, ← hpow_toReal j] using
      congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) (Kernel.comp_apply_singleton_eq_vecMul (κ ^ j) ν_meas x)
  have hint_comp (ρ : Measure V) [IsFiniteMeasure ρ] (g : (ℕ → V) → ℝ)
      (hg : Integrable g (TauCeti.Probability.markovChainLaw ρ κ)) :
      ∫ ω, g ω ∂TauCeti.Probability.markovChainLaw ρ κ = ∑ x : V, (ρ {x}).toReal *
        ∫ ω, g ω ∂TauCeti.Probability.markovChainLaw (Measure.dirac x) κ := by
    have hcomp : ∫ ω, g ω ∂(κ.markovChainKernel ∘ₘ ρ) =
        ∫ x, ∫ ω, g ω ∂κ.markovChainKernel x ∂ρ := by
      rw [Measure.comp_eq_comp_const_apply, ProbabilityTheory.Kernel.integral_comp (a := ()) (by
        rwa [← Measure.comp_eq_comp_const_apply, ← Measure.markovChainLaw_eq_comp])]; simp
    rw [Measure.markovChainLaw_eq_comp, hcomp]
    simp only [Kernel.markovChainKernel_apply, integral_fintype Integrable.of_finite, smul_eq_mul,
      Measure.real]
  have hmeas_g (m : ℕ) : Measurable (fun ω : ℕ → V ↦
      Real.exp (s * ∑ l ∈ Finset.range (m + 1), f (ω (l * T)))) :=
    ((Finset.measurable_sum _ fun l _ ↦
      (measurable_of_countable f).comp (measurable_pi_apply _)).const_mul s).exp
  have hdirac : ∀ (m : ℕ) (x : V), ∫ ω, Real.exp (s * ∑ l ∈ Finset.range (m + 1), f (ω (l * T)))
      ∂TauCeti.Probability.markovChainLaw (Measure.dirac x) κ = tiltedIter (A ^ T) s f m x := by
    intro m; induction m with
    | zero =>
      intro x
      rw [integral_congr_ae (g := fun _ ↦ Real.exp (s * f x))
        ((TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ x).mono fun ω hω ↦ by simp [hω]),
        integral_const]; simp [tiltedIter]
    | succ m ih =>
      intro x
      have hsplit : (fun ω : ℕ → V ↦ Real.exp (s * ∑ l ∈ Finset.range (m + 2), f (ω (l * T)))) =ᵐ[
          TauCeti.Probability.markovChainLaw (Measure.dirac x) κ] fun ω ↦ Real.exp (s * f x) *
            Real.exp (s * ∑ l ∈ Finset.range (m + 1),
              f (((TauCeti.Probability.shift V)^[T] ω) (l * T))) := by
        filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ x] with ω hω
        rw [Finset.sum_range_succ', mul_add, Real.exp_add, mul_comm (Real.exp _)]
        simp only [zero_mul, hω, TauCeti.Probability.shift_iterate_apply]
        congr 3; exact Finset.sum_congr rfl fun l _ ↦ congrArg f (congrArg ω (by ring))
      rw [integral_congr_ae hsplit, integral_const_mul,
        ← integral_map (TauCeti.Probability.measurable_shift_iterate T).aemeasurable
          (hmeas_g m).aestronglyMeasurable,
        Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) κ T,
        Measure.dirac_bind (Kernel.measurable _), hint_comp _ _
          (integrable_exp_sum_of_mem_Icc ((κ ^ T : Kernel V V) x) κ hf s (fun l ↦ l * T) (m + 1))]
      simp only [ih, hpow_toReal T x]; rfl
  intro m j
  rw [show (fun ω : ℕ → V ↦ Real.exp (s * ∑ l ∈ Finset.range (m + 1), f (ω (j + l * T)))) =
      fun ω ↦ Real.exp (s * ∑ l ∈ Finset.range (m + 1),
        f (((TauCeti.Probability.shift V)^[j] ω) (l * T))) by
      funext ω; congr 2; exact Finset.sum_congr rfl fun l _ ↦ by
        simp [TauCeti.Probability.shift_iterate_apply, add_comm],
    ← integral_map (TauCeti.Probability.measurable_shift_iterate j).aemeasurable
      (hmeas_g m).aestronglyMeasurable, Measure.markovChainLaw_map_shift_iterate ν_meas κ j,
    hint_comp _ _ (integrable_exp_sum_of_mem_Icc (((κ ^ j : Kernel V V) ∘ₘ ν_meas)) κ hf s
      (fun l ↦ l * T) (m + 1))]
  simp only [hdirac m, hcomp_toReal j]
private lemma integral_exp_sum_markov_le [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (ν_meas : Measure V) [IsProbabilityMeasure ν_meas]
    (κ : Kernel V V) [IsMarkovKernel κ] {A : Matrix V V ℝ} (hκ : ∀ u v, (κ u {v}).toReal = A u v)
    {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1)
    (hstat : ∀ v, ∑ u, μ u * A u v = μ v) (habs : ∀ v, μ v = 0 → (ν_meas {v}).toReal = 0)
    {T : ℕ} (hT : 0 < T) (hmix : mixingDist A μ T ≤ 1 / 8)
    {f : V → ℝ} (hf : ∀ v, f v ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 9) (r : ℕ) :
    let P := TauCeti.Probability.markovChainLaw ν_meas κ; let p := ∑ v : V, μ v * f v
    let K := Real.exp 1 * weightedL2Norm μ (fun v ↦ (ν_meas {v}).toReal / μ v)
    (∫ ω, Real.exp ((t / (T : ℝ)) * ∑ k ∈ Finset.range r, f (ω k)) ∂P ≤
        K * Real.exp ((t * p + 6 * t ^ 2 * p) * (r : ℝ) / (T : ℝ))) ∧
      (∫ ω, Real.exp ((-t / (T : ℝ)) * ∑ k ∈ Finset.range r, f (ω k)) ∂P ≤
        K * Real.exp ((-t * p + 6 * t ^ 2 * p) * (r : ℝ) / (T : ℝ))) := by
  intro P p K; set ν_vec : V → ℝ := fun v ↦ (ν_meas {v}).toReal
  have hA_nonneg : ∀ u v, 0 ≤ A u v := fun u v ↦ by rw [← hκ u v]; exact ENNReal.toReal_nonneg
  have hA_row : ∀ u, ∑ v, A u v = 1 := fun u ↦ by simp_rw [← hκ u]; exact probVec_sum_eq_one (κ u)
  set L := weightedL2Norm μ (fun v ↦ ν_vec v / μ v)
  have hL2_ge_one : 1 ≤ L :=
    one_le_weightedL2Norm_density hμ_nonneg hμ_sum (probVec_sum_eq_one ν_meas) habs
  have hK_pos : 0 < K := mul_pos (Real.exp_pos 1) (lt_of_lt_of_le zero_lt_one hL2_ge_one)
  have hBT_sto : IsStochasticMatrix (A ^ T) := IsStochasticMatrix.pow ⟨hA_nonneg, hA_row⟩ T
  have hBT_stat : ∀ v, ∑ u, μ u * (A ^ T) u v = μ v := fun v ↦ by
    have hπ : IsStationaryMeasure A μ := (isStationaryMeasure_iff _ _).2 <|
      funext fun w ↦ by simpa [Matrix.vecMul, dotProduct] using hstat w
    simpa [Matrix.vecMul, dotProduct] using
      congrFun ((isStationaryMeasure_iff _ _).1 (IsStationaryMeasure.pow hπ T)) v
  have hBT_tv : ∀ x : V, tvDistVec ((A ^ T) x) μ ≤ 1 / 8 := (mixingDist_le_iff (by norm_num)).1 hmix
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun v _ ↦ mul_nonneg (hμ_nonneg v) (hf v).1
  have hp1 : p ≤ 1 := (Finset.sum_le_sum fun v _ ↦
    mul_le_mul_of_nonneg_left (hf v).2 (hμ_nonneg v)).trans_eq (by simp [hμ_sum])
  have hbound_common (s α : ℝ) (hs_α : |s| - α ≤ 1)
      (hstep : ∀ u : V → ℝ, weightedL2Norm μ (fun x ↦ Real.exp ((s / 2) * f x) *
          ((A ^ T) *ᵥ (fun y ↦ Real.exp ((s / 2) * f y) * u y)) x) ≤
        Real.exp α * weightedL2Norm μ u) :
      ∫ ω, Real.exp ((s / (T : ℝ)) * ∑ k ∈ Finset.range r, f (ω k)) ∂P ≤
        K * Real.exp (α * (r : ℝ) / (T : ℝ)) := by
    refine integral_exp_sum_le_of_stride_mgf ν_meas κ hT r hf hK_pos fun j ↦ ?_
    dsimp only; set m_j := (r + T - 1 - j.val) / T
    rcases Nat.eq_zero_or_pos m_j with hm0 | hm_pos
    · rw [hm0]; simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Real.exp_zero,
        integral_const, smul_eq_mul, mul_one, Nat.cast_zero]
      have : P.real Set.univ = 1 := by simp [Measure.real]
      rw [this]; dsimp only [K]; nlinarith [Real.one_le_exp zero_le_one]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      rw [hk, integral_exp_stride_eq_sum_tiltedIter ν_meas κ hκ T s hf k j.val]
      obtain ⟨habs_j, hnorm_j⟩ :=
        weightedL2Norm_density_vecMul_pow_le hA_nonneg hA_row hμ_nonneg hstat habs j.val
      calc ∑ x : V, (ν_vec ᵥ* A ^ j.val) x * tiltedIter (A ^ T) s f k x
          ≤ Real.exp (|s|) * weightedL2Norm μ (fun v ↦ (ν_vec ᵥ* A ^ j.val) v / μ v) *
              Real.exp α ^ k :=
            sum_mul_tiltedIter_le hμ_nonneg hμ_sum habs_j hf (Real.exp_pos _).le hstep k
        _ ≤ Real.exp (|s|) * L * Real.exp (α * (k : ℝ)) := by
            rw [show Real.exp α ^ k = Real.exp (α * (k : ℝ)) by
              rw [← exp_natCast_mul]; congr 1; ring]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hnorm_j (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = L * (Real.exp (|s|) * Real.exp (α * (k : ℝ))) := by ring
        _ ≤ L * (Real.exp 1 * Real.exp (α * ((k + 1 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left
            (by rw [← exp_add, ← exp_add]; refine exp_le_exp.2 ?_; push_cast; linarith)
            (weightedL2Norm_nonneg _ _)
        _ = K * Real.exp (α * ((k + 1 : ℕ) : ℝ)) := by dsimp only [K, L]; ring
  refine ⟨hbound_common t (t * p + 6 * t ^ 2 * p) (by rw [abs_of_nonneg ht0]; nlinarith)
      (one_step_pos_tilt_norm_le hBT_sto.nonneg hBT_sto.row_sum hμ_nonneg hμ_sum
        hBT_stat hBT_tv hf ht0 ht1),
    hbound_common (-t) (-t * p + 6 * t ^ 2 * p) (by rw [abs_neg, abs_of_nonneg ht0]; nlinarith)
      (fun u ↦ by
        simpa only [neg_div] using one_step_neg_tilt_norm_le hBT_sto.nonneg hBT_sto.row_sum
          hμ_nonneg hμ_sum hBT_stat hBT_tv hf ht0 ht1 u)⟩
end NonReversibleChernoffProof

/-! ### 4. Multiplicative Chernoff Bounds for Non-Reversible Finite Markov Chains -/
section MultiplicativeChernoff
variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
/-- **Non-reversible Markov chain multiplicative Chernoff bound** (general explicit step `T > 0`
with `mixingDist A μ T ≤ 1 / 8`).
For any finite-state row-stochastic transition matrix `A` with stationary distribution `μ`,
initial probability measure `ν_meas` absolutely continuous with respect to `μ`, observable
`f : V → [0, 1]` with stationary mean `μ_f = ∑ v, μ v * f v`, relative error `ν ∈ [0, 1]`, and
sample size `r : ℕ`,
`P(|(1/r) ∑_{k<r} f(ω k) - μ_f| ≥ ν * μ_f) ≤`
`2 * e * ‖ν_meas / μ‖_{L²(μ)} * exp(-ν² μ_f r / (72 T))`.
Holds unconditionally for `r = 0` and `μ_f = 0` as well, since `2 * e * ‖ν/μ‖ ≥ 2`. -/
theorem markovChainLaw_chernoff_ge_le
    (ν_meas : Measure V) [IsProbabilityMeasure ν_meas] (κ : Kernel V V) [IsMarkovKernel κ]
    {A : Matrix V V ℝ} (hκ : ∀ u v, (κ u {v}).toReal = A u v)
    {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1)
    (hstat : ∀ v, ∑ u, μ u * A u v = μ v) (habs : ∀ v, μ v = 0 → (ν_meas {v}).toReal = 0)
    {T : ℕ} (hT : 0 < T) (hmix : mixingDist A μ T ≤ 1 / 8)
    {f : V → ℝ} (hf : ∀ v, f v ∈ Set.Icc (0 : ℝ) 1)
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (r : ℕ) :
    let P := TauCeti.Probability.markovChainLaw ν_meas κ; let μ_f := ∑ v : V, μ v * f v
    P.real {ω | ν * μ_f ≤ |(∑ k ∈ Finset.range r, f (ω k)) / (r : ℝ) - μ_f|} ≤
      2 * Real.exp 1 * weightedL2Norm μ (fun v ↦ (ν_meas {v}).toReal / μ v) *
        Real.exp (-ν ^ 2 * μ_f * (r : ℝ) / (72 * (T : ℝ))) := by
  intro P μ_f
  have hL2_ge_one := one_le_weightedL2Norm_density hμ_nonneg hμ_sum (probVec_sum_eq_one ν_meas) habs
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, mul_one]
    have : P.real {ω | ν * μ_f ≤ |(∑ k ∈ Finset.range 0, f (ω k)) / (0 : ℝ) - μ_f|} ≤ 1 := by
      simpa [Measure.real] using measureReal_mono (μ := P) (Set.subset_univ _)
    nlinarith [Real.one_le_exp zero_le_one]
  have hr_real : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr_pos
  have hT_real : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hμf0 : 0 ≤ μ_f := Finset.sum_nonneg fun v _ ↦ mul_nonneg (hμ_nonneg v) (hf v).1
  set t : ℝ := ν / 12
  set K : ℝ := Real.exp 1 * weightedL2Norm μ (fun v ↦ (ν_meas {v}).toReal / μ v)
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have hK0 : 0 ≤ K := mul_nonneg (Real.exp_pos 1).le (weightedL2Norm_nonneg _ _)
  obtain ⟨hmgf_pos, hmgf_neg⟩ := integral_exp_sum_markov_le ν_meas κ hκ hμ_nonneg hμ_sum hstat habs
    hT hmix hf ht0 (by dsimp only [t]; linarith) r
  set S : (ℕ → V) → ℝ := fun ω ↦ ∑ k ∈ Finset.range r, f (ω k)
  have h24_le_72 : -ν ^ 2 * μ_f * (r : ℝ) / (24 * (T : ℝ)) ≤
      -ν ^ 2 * μ_f * (r : ℝ) / (72 * (T : ℝ)) := by
    have := div_le_div_of_nonneg_left (by positivity : 0 ≤ ν ^ 2 * μ_f * (r : ℝ))
      (by positivity : 0 < 24 * (T : ℝ)) (by linarith : 24 * (T : ℝ) ≤ 72 * (T : ℝ))
    linarith [show -ν ^ 2 * μ_f * (r : ℝ) / (24 * (T : ℝ)) =
        -(ν ^ 2 * μ_f * (r : ℝ) / (24 * (T : ℝ))) by ring,
      show -ν ^ 2 * μ_f * (r : ℝ) / (72 * (T : ℝ)) =
        -(ν ^ 2 * μ_f * (r : ℝ) / (72 * (T : ℝ))) by ring]
  have hupper : P.real {ω | ν * μ_f ≤ S ω / (r : ℝ) - μ_f} ≤
      K * Real.exp (-ν ^ 2 * μ_f * (r : ℝ) / (72 * (T : ℝ))) := by
    rw [show {ω | ν * μ_f ≤ S ω / (r : ℝ) - μ_f} = {ω | (1 + ν) * μ_f * (r : ℝ) ≤ S ω} by
      ext ω; simp only [Set.mem_ofPred_eq]; rw [le_sub_iff_add_le, le_div_iff₀ hr_real]
      constructor <;> intro h <;> linarith]
    refine (ProbabilityTheory.measureReal_ge_le_mul_exp_neg (div_nonneg ht0 hT_real.le)
      (integrable_exp_sum_of_mem_Icc ν_meas κ hf (t / (T : ℝ)) (fun l ↦ l) r) hmgf_pos
      (a := (1 + ν) * μ_f * (r : ℝ))).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by rwa [show (t * μ_f + 6 * t ^ 2 * μ_f) *
      (r : ℝ) / (T : ℝ) + -(t / (T : ℝ)) * ((1 + ν) * μ_f * (r : ℝ)) =
      -ν ^ 2 * μ_f * (r : ℝ) / (24 * (T : ℝ)) by dsimp only [t]; field_simp [hT_real.ne']; ring]))
      hK0
  have hlower : P.real {ω | ν * μ_f ≤ -(S ω / (r : ℝ) - μ_f)} ≤
      K * Real.exp (-ν ^ 2 * μ_f * (r : ℝ) / (72 * (T : ℝ))) := by
    rw [show {ω | ν * μ_f ≤ -(S ω / (r : ℝ) - μ_f)} = {ω | S ω ≤ (1 - ν) * μ_f * (r : ℝ)} by
      ext ω; simp only [Set.mem_ofPred_eq]
      rw [neg_sub, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hr_real]
      constructor <;> intro h <;> linarith]
    refine (ProbabilityTheory.measureReal_le_le_mul_exp (div_nonneg ht0 hT_real.le)
      (integrable_exp_sum_of_mem_Icc ν_meas κ hf (-(t / (T : ℝ))) (fun l ↦ l) r)
      (by simpa only [neg_div] using hmgf_neg) (a := (1 - ν) * μ_f * (r : ℝ))).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by rwa [show (-t * μ_f + 6 * t ^ 2 * μ_f) *
      (r : ℝ) / (T : ℝ) + (t / (T : ℝ)) * ((1 - ν) * μ_f * (r : ℝ)) =
      -ν ^ 2 * μ_f * (r : ℝ) / (24 * (T : ℝ)) by dsimp only [t]; field_simp [hT_real.ne']; ring]))
      hK0
  calc P.real {ω | ν * μ_f ≤ |S ω / (r : ℝ) - μ_f|}
      ≤ P.real {ω | ν * μ_f ≤ S ω / (r : ℝ) - μ_f} +
          P.real {ω | ν * μ_f ≤ -(S ω / (r : ℝ) - μ_f)} := TauCeti.measureReal_le_abs_le_add
    _ ≤ 2 * Real.exp 1 * weightedL2Norm μ (fun v ↦ (ν_meas {v}).toReal / μ v) *
          Real.exp (-ν ^ 2 * μ_f * (r : ℝ) / (72 * (T : ℝ))) := by
        have := add_le_add hupper hlower; dsimp only [K] at this; linarith
/-- **Non-reversible Markov chain multiplicative Chernoff bound** expressed directly in terms of
`max 1 (mixingTime A μ (1 / 8))`. -/
theorem markovChain_chernoff_le
    (ν_meas : Measure V) [IsProbabilityMeasure ν_meas] (κ : Kernel V V) [IsMarkovKernel κ]
    {A : Matrix V V ℝ} (hκ : ∀ u v, (κ u {v}).toReal = A u v)
    {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1)
    (hstat : ∀ v, ∑ u, μ u * A u v = μ v) (habs : ∀ v, μ v = 0 → (ν_meas {v}).toReal = 0)
    (hmix : ∃ t : ℕ, mixingDist A μ t ≤ 1 / 8)
    {f : V → ℝ} (hf : ∀ v, f v ∈ Set.Icc (0 : ℝ) 1)
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (r : ℕ) :
    let P := TauCeti.Probability.markovChainLaw ν_meas κ
    let μ_f := ∑ v : V, μ v * f v; let T := max 1 (mixingTime A μ (1 / 8))
    P.real {ω | ν * μ_f ≤ |(∑ k ∈ Finset.range r, f (ω k)) / (r : ℝ) - μ_f|} ≤
      2 * Real.exp 1 * weightedL2Norm μ (fun v ↦ (ν_meas {v}).toReal / μ v) *
        Real.exp (-ν ^ 2 * μ_f * (r : ℝ) / (72 * (T : ℝ))) :=
  markovChainLaw_chernoff_ge_le ν_meas κ hκ hμ_nonneg hμ_sum hstat habs
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
    (mixingDist_max_one_mixingTime_le (fun u v ↦ by rw [← hκ u v]; exact ENNReal.toReal_nonneg)
      (fun u ↦ by simp_rw [← hκ u]; exact probVec_sum_eq_one (κ u)) hstat hmix)
    hf hν0 hν1 r
/-- **Stationary multiplicative Chernoff bound** for non-reversible finite Markov chains: when the
chain starts at `μ`, `‖μ / μ‖_{L²(μ)} ≤ 1`, giving the clean prefactor `2 * Real.exp 1`. -/
theorem stationary_markovChain_chernoff_le
    (μ_meas : Measure V) [IsProbabilityMeasure μ_meas] (κ : Kernel V V) [IsMarkovKernel κ]
    {A : Matrix V V ℝ} (hκ : ∀ u v, (κ u {v}).toReal = A u v)
    {μ : V → ℝ} (hμ_meas : ∀ v, (μ_meas {v}).toReal = μ v)
    (hstat : ∀ v, ∑ u, μ u * A u v = μ v) (hmix : ∃ t : ℕ, mixingDist A μ t ≤ 1 / 8)
    {f : V → ℝ} (hf : ∀ v, f v ∈ Set.Icc (0 : ℝ) 1)
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (r : ℕ) :
    let P := TauCeti.Probability.markovChainLaw μ_meas κ
    let μ_f := ∑ v : V, μ v * f v; let T := max 1 (mixingTime A μ (1 / 8))
    P.real {ω | ν * μ_f ≤ |(∑ k ∈ Finset.range r, f (ω k)) / (r : ℝ) - μ_f|} ≤
      2 * Real.exp 1 * Real.exp (-ν ^ 2 * μ_f * (r : ℝ) / (72 * (T : ℝ))) := by
  have hμ_nonneg : ∀ v, 0 ≤ μ v := fun v ↦ by rw [← hμ_meas v]; exact ENNReal.toReal_nonneg
  have hμ_sum : ∑ v : V, μ v = 1 := by simp_rw [← hμ_meas]; exact probVec_sum_eq_one μ_meas
  have hnorm_le : weightedL2Norm μ (fun v ↦ (μ_meas {v}).toReal / μ v) ≤ 1 := by
    rw [weightedL2Norm_def, ← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun v _ ↦ by
      rw [hμ_meas v]; by_cases h0 : μ v = 0 <;> simp [h0]).trans_eq hμ_sum)
  refine (markovChain_chernoff_le μ_meas κ hκ hμ_nonneg hμ_sum hstat
    (fun v hv ↦ by rw [hμ_meas v, hv]) hmix hf hν0 hν1 r).trans ?_
  simpa only [mul_one] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hnorm_le (by positivity : 0 ≤ 2 * Real.exp 1)) (Real.exp_pos _).le
private lemma primitive_pos_and_mix (κ : Kernel V V) [IsMarkovKernel κ]
    {A : Matrix V V ℝ} (hκ : ∀ u v, (κ u {v}).toReal = A u v) (hPrim : A.IsPrimitive)
    {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1)
    (hstat : ∀ v, ∑ u, μ u * A u v = μ v) :
    (∀ v, 0 < μ v) ∧ (∃ t : ℕ, mixingDist A μ t ≤ 1 / 8) := by
  have hP : IsStochasticMatrix A :=
    ⟨fun u v ↦ by rw [← hκ u v]; exact ENNReal.toReal_nonneg,
     fun u ↦ by simp_rw [← hκ u]; exact probVec_sum_eq_one (κ u)⟩
  have hπ : IsStationaryMeasure A μ := by
    rw [isStationaryMeasure_iff]; ext v; simpa [Matrix.vecMul, dotProduct] using hstat v
  exact ⟨hPrim.isIrreducible.transpose.pos_of_mulVec_eq_smul hμ_nonneg
      (fun h0 ↦ by simp [h0] at hμ_sum) (by rw [Matrix.mulVec_transpose, one_smul]; exact hπ),
    ⟨A.mixingTime μ (1 / 8), by
      rw [mixingDist_eq_maxTvDist]
      exact hPrim.maxTvDist_mixingTime_le hP hπ ⟨hμ_nonneg, hμ_sum⟩ (by norm_num)⟩⟩
/-- **Primitive-chain multiplicative Chernoff bound**: for any primitive row-stochastic matrix `A`
with stationary probability distribution `μ`, both strict positivity `∀ v, 0 < μ v` and finite
`(1 / 8)`-mixing time follow automatically from primitivity. -/
theorem markovChain_chernoff_le_of_isPrimitive
    (ν_meas : Measure V) [IsProbabilityMeasure ν_meas] (κ : Kernel V V) [IsMarkovKernel κ]
    {A : Matrix V V ℝ} (hκ : ∀ u v, (κ u {v}).toReal = A u v) (hPrim : A.IsPrimitive)
    {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1)
    (hstat : ∀ v, ∑ u, μ u * A u v = μ v)
    {f : V → ℝ} (hf : ∀ v, f v ∈ Set.Icc (0 : ℝ) 1)
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (r : ℕ) :
    let P := TauCeti.Probability.markovChainLaw ν_meas κ
    let μ_f := ∑ v : V, μ v * f v; let T := max 1 (mixingTime A μ (1 / 8))
    P.real {ω | ν * μ_f ≤ |(∑ k ∈ Finset.range r, f (ω k)) / (r : ℝ) - μ_f|} ≤
      2 * Real.exp 1 * weightedL2Norm μ (fun v ↦ (ν_meas {v}).toReal / μ v) *
        Real.exp (-ν ^ 2 * μ_f * (r : ℝ) / (72 * (T : ℝ))) := by
  obtain ⟨hμ_pos, hmix⟩ := primitive_pos_and_mix κ hκ hPrim hμ_nonneg hμ_sum hstat
  exact markovChain_chernoff_le ν_meas κ hκ hμ_nonneg hμ_sum hstat
    (fun v hv ↦ absurd hv (hμ_pos v).ne') hmix hf hν0 hν1 r
end MultiplicativeChernoff

/-! ### 5. Typical-Set Concentration and Geometric All-Suffix Tail Bounds -/
section TypicalSetConcentration
variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
/-- **Single-length typical-set concentration** for finite non-reversible Markov chains:
for any lower bound `μ_min ≤ μ v` (`∀ v`) and `ν ∈ [0, 1]`,
`P(¬ IsTypicalSeq μ ν (ω 0, ..., ω (r - 1))) ≤`
`|V| * 2e * ‖ν_meas / μ‖_{L²(μ)} * exp(-ν² μ_min r / (72 T))`. -/
theorem markovChainLaw_not_isTypicalSeq_le
    (ν_meas : Measure V) [IsProbabilityMeasure ν_meas] (κ : Kernel V V) [IsMarkovKernel κ]
    {A : Matrix V V ℝ} (hκ : ∀ u v, (κ u {v}).toReal = A u v)
    {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1)
    (hstat : ∀ v, ∑ u, μ u * A u v = μ v) (habs : ∀ v, μ v = 0 → (ν_meas {v}).toReal = 0)
    (hmix : ∃ t : ℕ, mixingDist A μ t ≤ 1 / 8) {μ_min : ℝ} (hμ_min : ∀ v : V, μ_min ≤ μ v)
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (r : ℕ) :
    let P := TauCeti.Probability.markovChainLaw ν_meas κ; let T := max 1 (mixingTime A μ (1 / 8))
    P.real {ω | ¬ IsTypicalSeq μ ν (fun i : Fin r ↦ ω i.val)} ≤
      (Fintype.card V : ℝ) *
        (2 * Real.exp 1 * weightedL2Norm μ (fun v ↦ (ν_meas {v}).toReal / μ v)) *
        Real.exp (-ν ^ 2 * μ_min * (r : ℝ) / (72 * (T : ℝ))) := by
  intro P T; set C0 : ℝ := 2 * Real.exp 1 * weightedL2Norm μ (fun v ↦ (ν_meas {v}).toReal / μ v)
  have hC0 : 0 ≤ C0 := mul_nonneg (by positivity) (weightedL2Norm_nonneg _ _)
  have hT_pos : (0 : ℝ) < (T : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
  have hsub : {ω : ℕ → V | ¬ IsTypicalSeq μ ν (fun i : Fin r ↦ ω i.val)} ⊆
      ⋃ v : V, {ω : ℕ → V | ν * μ v ≤ |empiricalType (fun i : Fin r ↦ ω i.val) v - μ v|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, isTypicalSeq_iff, not_forall, not_le] at hω
    obtain ⟨v, hv⟩ := hω; exact Set.mem_iUnion.2 ⟨v, hv.le⟩
  have hch_v (v : V) : P.real {ω | ν * μ v ≤ |empiricalType (fun i : Fin r ↦ ω i.val) v - μ v|} ≤
      C0 * Real.exp (-ν ^ 2 * μ_min * (r : ℝ) / (72 * (T : ℝ))) := by
    let f_v : V → ℝ := fun w ↦ if w = v then 1 else 0
    have hf_v : ∀ w, f_v w ∈ Set.Icc (0 : ℝ) 1 := fun w ↦ by
      dsimp only [f_v]; split_ifs <;> norm_num
    have hmean_v : ∑ w : V, μ w * f_v w = μ v := by simp [f_v]
    have hemp_eq (ω : ℕ → V) :
        empiricalType (fun i : Fin r ↦ ω i.val) v =
            (∑ k ∈ Finset.range r, f_v (ω k)) / (r : ℝ) := by
      rw [empiricalType_apply]; congr 1
      rw [show ((Finset.univ.filter fun i : Fin r ↦ ω i.val = v).card : ℝ) =
        ∑ i : Fin r, f_v (ω i.val) by simp [f_v], Fin.sum_univ_eq_sum_range (fun k ↦ f_v (ω k)) r]
    rw [show {ω : ℕ → V | ν * μ v ≤ |empiricalType (fun i : Fin r ↦ ω i.val) v - μ v|} =
        {ω : ℕ → V | ν * (∑ w : V, μ w * f_v w) ≤
          |(∑ k ∈ Finset.range r, f_v (ω k)) / (r : ℝ) - ∑ w : V, μ w * f_v w|} by
      ext ω; simp only [Set.mem_ofPred_eq, hmean_v, hemp_eq]]
    refine (markovChain_chernoff_le ν_meas κ hκ hμ_nonneg hμ_sum hstat habs hmix hf_v
      hν0 hν1 r).trans ?_
    rw [hmean_v]
    refine mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by linarith))) hC0
    have : ν ^ 2 * μ_min * (r : ℝ) ≤ ν ^ 2 * μ v * (r : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hμ_min v) (sq_nonneg ν))
        (Nat.cast_nonneg r)
    linarith
  calc P.real {ω | ¬ IsTypicalSeq μ ν (fun i : Fin r ↦ ω i.val)}
      ≤ P.real (⋃ v : V, {ω | ν * μ v ≤ |empiricalType (fun i : Fin r ↦ ω i.val) v - μ v|}) :=
        measureReal_mono hsub
    _ ≤ ∑ v : V, P.real {ω | ν * μ v ≤ |empiricalType (fun i : Fin r ↦ ω i.val) v - μ v|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _v : V, C0 * Real.exp (-ν ^ 2 * μ_min * (r : ℝ) / (72 * (T : ℝ))) :=
        Finset.sum_le_sum fun v _ ↦ hch_v v
    _ = (Fintype.card V : ℝ) * C0 * Real.exp (-ν ^ 2 * μ_min * (r : ℝ) / (72 * (T : ℝ))) := by
        simp [mul_assoc]
/-- **All-suffix typical-set tail bound** via geometric series over `r' ≥ r`:
for `0 < μ_min ≤ μ v`, `0 < ν ≤ 1`, and any `r : ℕ`, with rate
`κ₂ = μ_min / (72 * max 1 (mixingTime A μ (1 / 8)))`,
`P(∃ r' ≥ r, ¬ IsTypicalSeq μ ν (ω 0, ..., ω (r' - 1))) ≤
  (|V| * 2e * ‖ν_meas / μ‖_{L²(μ)} / (1 - exp(-κ₂ ν²))) * exp(-κ₂ ν² r)`. -/
theorem markovChainLaw_typical_tail_le
    (ν_meas : Measure V) [IsProbabilityMeasure ν_meas] (κ : Kernel V V) [IsMarkovKernel κ]
    {A : Matrix V V ℝ} (hκ : ∀ u v, (κ u {v}).toReal = A u v)
    {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1)
    (hstat : ∀ v, ∑ u, μ u * A u v = μ v) (habs : ∀ v, μ v = 0 → (ν_meas {v}).toReal = 0)
    (hmix : ∃ t : ℕ, mixingDist A μ t ≤ 1 / 8)
    {μ_min : ℝ} (hμ_min_pos : 0 < μ_min) (hμ_min : ∀ v : V, μ_min ≤ μ v)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (r : ℕ) :
    let P := TauCeti.Probability.markovChainLaw ν_meas κ
    let T := max 1 (mixingTime A μ (1 / 8)); let rate := μ_min / (72 * (T : ℝ))
    P.real {ω | ∃ r' : ℕ, r ≤ r' ∧ ¬ IsTypicalSeq μ ν (fun i : Fin r' ↦ ω i.val)} ≤
      ((Fintype.card V : ℝ) *
        (2 * Real.exp 1 * weightedL2Norm μ (fun v ↦ (ν_meas {v}).toReal / μ v)) /
        (1 - Real.exp (-rate * ν ^ 2))) *
        Real.exp (-rate * ν ^ 2 * (r : ℝ)) := by
  intro P T rate
  set C : ℝ := (Fintype.card V : ℝ) *
    (2 * Real.exp 1 * weightedL2Norm μ (fun v ↦ (ν_meas {v}).toReal / μ v))
  have hC0 : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (by positivity) (weightedL2Norm_nonneg _ _))
  have hT_pos : (0 : ℝ) < (T : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
  have hrate_pos : 0 < rate := div_pos hμ_min_pos (by linarith)
  set q : ℝ := Real.exp (-rate * ν ^ 2)
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by nlinarith [sq_pos_of_pos hν0])
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  let E : ℕ → Set (ℕ → V) := fun k ↦ {ω | ¬ IsTypicalSeq μ ν (fun i : Fin (r + k) ↦ ω i.val)}
  have hEk_bound (k : ℕ) : P.real (E k) ≤ C * Real.exp (-rate * ν ^ 2 * (r : ℝ)) * q ^ k := by
    refine (markovChainLaw_not_isTypicalSeq_le ν_meas κ hκ hμ_nonneg hμ_sum hstat habs hmix
      hμ_min hν0.le hν1 (r + k)).trans_eq ?_
    rw [show -ν ^ 2 * μ_min * ((r + k : ℕ) : ℝ) / (72 * (T : ℝ)) =
        -rate * ν ^ 2 * (r : ℝ) + (k : ℝ) * (-rate * ν ^ 2) by
      dsimp only [rate]; push_cast; field_simp [hT_pos.ne']; ring, Real.exp_add,
      show Real.exp ((k : ℝ) * (-rate * ν ^ 2)) = q ^ k by
        dsimp only [q]; rw [← exp_natCast_mul]]; ring
  have hgeo := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hq1).mul_left
    (C * Real.exp (-rate * ν ^ 2 * (r : ℝ)))
  have hsum_enn : ∑' k : ℕ, P (E k) ≤
      ENNReal.ofReal ((C / (1 - q)) * Real.exp (-rate * ν ^ 2 * (r : ℝ))) := calc
    ∑' k : ℕ, P (E k)
        ≤ ∑' k : ℕ, ENNReal.ofReal (C * Real.exp (-rate * ν ^ 2 * (r : ℝ)) * q ^ k) :=
          tsum_le_tsum fun k ↦ (ENNReal.ofReal_toReal (measure_ne_top P (E k))) ▸
            ENNReal.ofReal_le_ofReal (hEk_bound k)
    _ = ENNReal.ofReal (∑' k : ℕ, C * Real.exp (-rate * ν ^ 2 * (r : ℝ)) * q ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeo.summable).symm
    _ = ENNReal.ofReal ((C / (1 - q)) * Real.exp (-rate * ν ^ 2 * (r : ℝ))) := by
          rw [hgeo.tsum_eq]; congr 1; ring
  rw [show {ω : ℕ → V | ∃ r' : ℕ, r ≤ r' ∧ ¬ IsTypicalSeq μ ν (fun i : Fin r' ↦ ω i.val)} =
      ⋃ k : ℕ, E k by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    exact ⟨fun ⟨r', hr', hnot⟩ ↦ ⟨r' - r, by rwa [Nat.add_sub_cancel' hr']⟩,
      fun ⟨k, hk⟩ ↦ ⟨r + k, Nat.le_add_right r k, hk⟩⟩, Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_iUnion_le E).trans hsum_enn)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
/-- **Primitive-chain all-suffix typical-set tail bound**: for any primitive row-stochastic matrix
`A` on a nonempty finite state space `V` with stationary probability distribution `μ`, the minimum
stationary weight `μ_min := Finset.univ.inf' Finset.univ_nonempty μ` is strictly positive and the
`(1 / 8)`-mixing time is finite, yielding the all-suffix concentration bound directly. -/
theorem markovChainLaw_typical_tail_le_of_isPrimitive [Nonempty V]
    (ν_meas : Measure V) [IsProbabilityMeasure ν_meas] (κ : Kernel V V) [IsMarkovKernel κ]
    {A : Matrix V V ℝ} (hκ : ∀ u v, (κ u {v}).toReal = A u v) (hPrim : A.IsPrimitive)
    {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1)
    (hstat : ∀ v, ∑ u, μ u * A u v = μ v) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (r : ℕ) :
    let P := TauCeti.Probability.markovChainLaw ν_meas κ
    let T := max 1 (mixingTime A μ (1 / 8))
    let μ_min := Finset.univ.inf' Finset.univ_nonempty μ; let rate := μ_min / (72 * (T : ℝ))
    0 < μ_min ∧
      P.real {ω | ∃ r' : ℕ, r ≤ r' ∧ ¬ IsTypicalSeq μ ν (fun i : Fin r' ↦ ω i.val)} ≤
        ((Fintype.card V : ℝ) *
          (2 * Real.exp 1 * weightedL2Norm μ (fun v ↦ (ν_meas {v}).toReal / μ v)) /
          (1 - Real.exp (-rate * ν ^ 2))) *
          Real.exp (-rate * ν ^ 2 * (r : ℝ)) := by
  obtain ⟨hμ_pos, hmix⟩ := primitive_pos_and_mix κ hκ hPrim hμ_nonneg hμ_sum hstat
  have hμ_min_pos : 0 < Finset.univ.inf' Finset.univ_nonempty μ :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun v _ ↦ hμ_pos v
  exact ⟨hμ_min_pos, markovChainLaw_typical_tail_le ν_meas κ hκ hμ_nonneg hμ_sum hstat
    (fun v hv ↦ absurd hv (hμ_pos v).ne') hmix hμ_min_pos
    (fun v ↦ Finset.inf'_le μ (Finset.mem_univ v)) hν0 hν1 r⟩
end TypicalSetConcentration

/-! ### 6. Concrete Nontrivial Reversible (`Fin 2`) and Non-Reversible (`Fin 3`) Witnesses -/
section Witnesses
/-- Exact `(1 / 8)`-mixing time of `Matrix.flipChainFinTwo` with respect to uniform `(1/2, 1/2)`:
`mixingTime flipChainFinTwo (fun _ ↦ 1 / 2) (1 / 8) = 2`. -/
theorem mixingTime_flipChainFinTwo_one_eighth :
    mixingTime Matrix.flipChainFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 8) = 2 := by
  let A := Matrix.flipChainFinTwo; let μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hA2 : A ^ 2 = Matrix.of (fun i j : Fin 2 ↦ if i = j then (5 / 8 : ℝ) else (3 / 8 : ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.flipChainFinTwo_apply]
  have hd2 : mixingDist A μ 2 ≤ 1 / 8 := by
    rw [mixingDist_le_iff (by norm_num)]; intro x; rw [hA2]
    fin_cases x <;> norm_num [tvDistVec_apply, Fin.sum_univ_two, μ]
  have hd0 : (1 / 8 : ℝ) < mixingDist A μ 0 := by
    linarith [tvDistVec_pow_le_mixingDist A μ 0 0, show (1 / 2 : ℝ) =
      tvDistVec (fun y ↦ (A ^ 0) 0 y) μ by
        norm_num [tvDistVec_apply, Fin.sum_univ_two, Matrix.one_apply, μ]]
  have hd1 : (1 / 8 : ℝ) < mixingDist A μ 1 := by
    linarith [tvDistVec_pow_le_mixingDist A μ 1 0, show (1 / 4 : ℝ) =
      tvDistVec (fun y ↦ (A ^ 1) 0 y) μ by
        norm_num [A, tvDistVec_apply, Fin.sum_univ_two, Matrix.flipChainFinTwo_apply, μ]]
  have hle : mixingTime A μ (1 / 8) ≤ 2 := mixingTime_le hd2
  have hmem := mixingDist_mixingTime_le ⟨2, hd2⟩
  have : mixingTime A μ (1 / 8) ≠ 0 := fun h ↦ by rw [h] at hmem; linarith
  have : mixingTime A μ (1 / 8) ≠ 1 := fun h ↦ by rw [h] at hmem; linarith
  change mixingTime A μ (1 / 8) = 2; omega
/-- Positive witness on `Fin 2`: `Matrix.flipChainFinTwo` started at the Dirac mass on `0` satisfies
the explicit multiplicative Chernoff bound with `mixingTime = 2` and `‖δ₀ / μ‖_{L²(μ)} = √2`. -/
theorem exists_flipChainFinTwo_chernoff_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (μ : Fin 2 → ℝ)
      (ν_meas : Measure (Fin 2)) (_ : IsProbabilityMeasure ν_meas)
      (κ : Kernel (Fin 2) (Fin 2)) (_ : IsMarkovKernel κ),
      A.IsPrimitive ∧ (∀ u v, (κ u {v}).toReal = A u v) ∧
      mixingTime A μ (1 / 8) = 2 ∧
      weightedL2Norm μ (fun v ↦ (ν_meas {v}).toReal / μ v) = Real.sqrt 2 ∧
      ∀ (f : Fin 2 → ℝ), (∀ v, f v ∈ Set.Icc (0 : ℝ) 1) →
        ∀ {ν : ℝ}, 0 ≤ ν → ν ≤ 1 → ∀ r : ℕ,
          let P := TauCeti.Probability.markovChainLaw ν_meas κ; let μ_f := ∑ v : Fin 2, μ v * f v
          P.real {ω | ν * μ_f ≤ |(∑ k ∈ Finset.range r, f (ω k)) / (r : ℝ) - μ_f|} ≤
            2 * Real.exp 1 * Real.sqrt 2 * Real.exp (-ν ^ 2 * μ_f * (r : ℝ) / 144) := by
  let A := Matrix.flipChainFinTwo; let μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hA_sto := Matrix.isStochasticMatrix_flipChainFinTwo
  have hA_prim : A.IsPrimitive := ⟨hA_sto.nonneg, 1, Nat.zero_lt_one, fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.flipChainFinTwo_apply]⟩
  let ν_meas : Measure (Fin 2) := Measure.dirac (0 : Fin 2)
  let κ : Kernel (Fin 2) (Fin 2) := stochasticMatrixKernel A hA_sto.nonneg hA_sto.row_sum
  have hκ : ∀ u v, (κ u {v}).toReal = A u v := fun u v ↦ by
    rw [stochasticMatrixKernel_apply_singleton, ENNReal.toReal_ofReal (hA_sto.nonneg u v)]
  have hnorm : weightedL2Norm μ (fun v ↦ (ν_meas {v}).toReal / μ v) = Real.sqrt 2 := by
    rw [weightedL2Norm_def]; congr 1; simp [Fin.sum_univ_two, ν_meas, μ]; norm_num
  refine ⟨A, μ, ν_meas, inferInstance, κ, inferInstance, hA_prim, hκ,
    mixingTime_flipChainFinTwo_one_eighth, hnorm, fun f hf ν hν0 hν1 r ↦ ?_⟩
  have h := markovChain_chernoff_le_of_isPrimitive (μ := μ) ν_meas κ hκ hA_prim
    (fun _ ↦ by norm_num [μ]) (by norm_num [Fin.sum_univ_two, μ])
    (fun v ↦ by fin_cases v <;> norm_num [Fin.sum_univ_two, A, μ, Matrix.flipChainFinTwo_apply])
    hf hν0 hν1 r
  rw [mixingTime_flipChainFinTwo_one_eighth, hnorm, show (max 1 2 : ℕ) = 2 by decide] at h
  norm_num at h ⊢; exact h
/-- A genuinely non-reversible primitive Markov transition matrix on `Fin 3`:
stay with probability `1 / 2` and step forward `i ↦ i + 1 (mod 3)` with probability `1 / 2`. -/
def lazyDirectedCycleFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ if i = j then (1 / 2 : ℝ) else if j = i + 1 then (1 / 2 : ℝ) else 0
lemma lazyDirectedCycleFinThree_def : lazyDirectedCycleFinThree =
    Matrix.of (fun i j : Fin 3 ↦
      if i = j then (1 / 2 : ℝ) else if j = i + 1 then (1 / 2 : ℝ) else 0) := rfl
@[simp, grind =]
lemma lazyDirectedCycleFinThree_apply (i j : Fin 3) : lazyDirectedCycleFinThree i j =
    if i = j then (1 / 2 : ℝ) else if j = i + 1 then (1 / 2 : ℝ) else 0 := rfl
/-- Genuine non-reversible witness on `Fin 3`: `lazyDirectedCycleFinThree` is primitive with uniform
stationary distribution `(1/3, 1/3, 1/3)`, fails detailed balance for EVERY strictly positive
measure `p`, mixes to `≤ 1 / 8` in at most `3` steps, and obeys the stationary multiplicative
Markov Chernoff inequality. -/
theorem exists_nonreversible_fin_three_chernoff_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (μ : Fin 3 → ℝ)
      (μ_meas : Measure (Fin 3)) (_ : IsProbabilityMeasure μ_meas)
      (κ : Kernel (Fin 3) (Fin 3)) (_ : IsMarkovKernel κ),
      A.IsPrimitive ∧ (∀ p : Fin 3 → ℝ, (∀ v, 0 < p v) → ¬ IsReversibleMeasure A p) ∧
      (∀ u v, (κ u {v}).toReal = A u v) ∧ mixingTime A μ (1 / 8) ≤ 3 ∧
      ∀ (f : Fin 3 → ℝ), (∀ v, f v ∈ Set.Icc (0 : ℝ) 1) →
        ∀ {ν : ℝ}, 0 ≤ ν → ν ≤ 1 → ∀ r : ℕ,
          let P := TauCeti.Probability.markovChainLaw μ_meas κ; let μ_f := ∑ v : Fin 3, μ v * f v
          P.real {ω | ν * μ_f ≤ |(∑ k ∈ Finset.range r, f (ω k)) / (r : ℝ) - μ_f|} ≤
            2 * Real.exp 1 * Real.exp (-ν ^ 2 * μ_f * (r : ℝ) / 216) := by
  let A := lazyDirectedCycleFinThree; let μ : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hA_nonneg : ∀ u v : Fin 3, 0 ≤ A u v := fun u v ↦ by
    fin_cases u <;> fin_cases v <;> norm_num [A, lazyDirectedCycleFinThree_apply]
  have hA_row : ∀ u : Fin 3, ∑ v : Fin 3, A u v = 1 := fun u ↦ by
    fin_cases u <;> norm_num [Fin.sum_univ_three, A, lazyDirectedCycleFinThree_apply]
  have hμ_nonneg : ∀ v : Fin 3, 0 ≤ μ v := fun _ ↦ by norm_num [μ]
  have hμ_sum : ∑ v : Fin 3, μ v = 1 := by norm_num [Fin.sum_univ_three, μ]
  have hA2 : A ^ 2 = Matrix.of (fun i j : Fin 3 ↦
      if i = j then (1 / 4 : ℝ) else if j = i + 1 then (1 / 2 : ℝ) else (1 / 4 : ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, pow_two, Matrix.mul_apply, Fin.sum_univ_three, lazyDirectedCycleFinThree_apply]
  have hA3 : A ^ 3 = Matrix.of (fun i j : Fin 3 ↦ if i = j then (1 / 4 : ℝ) else (3 / 8 : ℝ)) := by
    ext i j; rw [pow_succ, hA2]; fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_three, lazyDirectedCycleFinThree_apply]
  have hd3 : mixingDist A μ 3 ≤ 1 / 8 := by
    rw [mixingDist_le_iff (by norm_num)]; intro x; rw [hA3]
    fin_cases x <;> norm_num [tvDistVec_apply, Fin.sum_univ_three, μ]
  have htmix_le : mixingTime A μ (1 / 8) ≤ 3 := mixingTime_le hd3
  let μ_meas := probVecMeasure μ hμ_nonneg hμ_sum
  let κ := stochasticMatrixKernel A hA_nonneg hA_row
  have hκ : ∀ u v, (κ u {v}).toReal = A u v := fun u v ↦ by
    rw [stochasticMatrixKernel_apply_singleton, ENNReal.toReal_ofReal (hA_nonneg u v)]
  refine ⟨A, μ, μ_meas, inferInstance, κ, inferInstance,
    ⟨hA_nonneg, 2, by decide, fun i j ↦ by rw [hA2]; fin_cases i <;> fin_cases j <;> norm_num⟩,
    fun p hp hrev ↦ by
      have h01 := hrev 0 1
      rw [show A 0 1 = 1 / 2 by norm_num [A, lazyDirectedCycleFinThree_apply],
        show A 1 0 = 0 by norm_num [A, lazyDirectedCycleFinThree_apply]] at h01; linarith [hp 0],
    hκ, htmix_le, fun f hf ν hν0 hν1 r ↦ ?_⟩
  refine (stationary_markovChain_chernoff_le μ_meas κ hκ
    (fun v ↦ by simpa only [Measure.real] using probVecMeasure_real_singleton μ hμ_nonneg hμ_sum v)
    (fun v ↦ by fin_cases v <;> norm_num [Fin.sum_univ_three, A, μ,
      lazyDirectedCycleFinThree_apply]) ⟨3, hd3⟩ hf hν0 hν1 r).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  have hμf0 : 0 ≤ ∑ v : Fin 3, μ v * f v :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (hμ_nonneg v) (hf v).1
  set T := max 1 (mixingTime A μ (1 / 8))
  have hT_pos : (0 : ℝ) < (T : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
  have hT_le : (T : ℝ) ≤ 3 := by exact_mod_cast max_le (by decide) htmix_le
  have := div_le_div_of_nonneg_left
    (by positivity : 0 ≤ ν ^ 2 * (∑ v : Fin 3, μ v * f v) * (r : ℝ))
    (by positivity : 0 < 72 * (T : ℝ)) (by linarith : 72 * (T : ℝ) ≤ 216)
  linarith [show -ν ^ 2 * (∑ v : Fin 3, μ v * f v) * (r : ℝ) / (72 * (T : ℝ)) =
      -(ν ^ 2 * (∑ v : Fin 3, μ v * f v) * (r : ℝ) / (72 * (T : ℝ))) by ring,
    show -ν ^ 2 * (∑ v : Fin 3, μ v * f v) * (r : ℝ) / 216 =
      -(ν ^ 2 * (∑ v : Fin 3, μ v * f v) * (r : ℝ) / 216) by ring]
end Witnesses

end ProbabilityTheory
