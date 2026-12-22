/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Coupling.MaximalCoupling
public import PaperLib.Probability.MarkovChain.MixingMcDiarmid
public import PaperLib.Probability.MarkovChain.Unichain
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Dyadic Mixing-Time Decay and Subsampled Markov Trajectory Coupling

This module develops total-variation mixing monotonicity, dyadic mixing-time decay, and
$K$-subsampled stationary Markov-to-i.i.d. trajectory coupling on finite state spaces:

1. **Matrix mixing monotonicity and dyadic decay**: for a row-stochastic matrix `A` with
   stationary distribution `μ`, `mixingDist A μ (s + t) ≤ mixingDist A μ s * pairwiseMixingDist A t`
   (`ProbabilityTheory.mixingDist_add_le`), monotonicity `mixingDist A μ t ≤ mixingDist A μ s` for
   `s ≤ t` (`ProbabilityTheory.mixingDist_mono`), dyadic mixing-time decay
   `mixingDist A μ (ℓ * mixingTime A μ (1 / 4)) ≤ (1 / 2 : ℝ) ^ ℓ`
   (`ProbabilityTheory.mixingDist_mul_mixingTime_le_two_pow`), and finite-time $1/4$-mixing for
   irreducible aperiodic stochastic matrices
   (`ProbabilityTheory.exists_mixingDist_le_quarter_of_isIrreducible_isAperiodic`).
2. **Kernel mixing distance and subsampled trajectory coupling**: for a finite Markov kernel `κ`
   and probability measure `ρ`, `ProbabilityTheory.kernelMixingDist` matches `mixingDist` under the
   matrix-kernel bridge (`ProbabilityTheory.kernelMixingDist_eq_mixingDist`). Subsampling at
   multiples of `K` via `ProbabilityTheory.subsampledPath` satisfies the hybrid telescoping bound
   `(1 / 2) * tvDist μ_sub μ_iid ≤ (n - 1) * kernelMixingDist κ ρ K`
   (`ProbabilityTheory.tvDist_subsampledMarkov_iid_le`), yielding a Dobrushin maximal coupling
   (`ProbabilityTheory.exists_subsampledMarkov_iid_coupling`), eventwise probability domination
   (`ProbabilityTheory.measureReal_subsampledMarkov_le_iid_add`), and exponential block-length
   coupling (`ProbabilityTheory.exists_subsampledMarkov_iid_coupling_of_mixingTime`).
3. **Concrete `Fin 2` witnesses**: the lazy two-state flip chain (`Matrix.flipChainFinTwo`)
   witnessing `mixingTime = 1`, exact dyadic decay, and subsampled coupling, contrasted with the
   periodic two-cycle `ProbabilityTheory.swapMatrixFinTwo`, where `mixingDist = 1 / 2` and
   `pairwiseMixingDist = 1` for all `t`, so `∃ t, mixingDist ≤ 1 / 4` fails without aperiodicity.

## Main declarations

- `ProbabilityTheory.mixingDist_add_le`, `ProbabilityTheory.mixingDist_mono`,
  `ProbabilityTheory.mixingDist_succ_mul_mixingTime_le`,
  `ProbabilityTheory.mixingDist_mul_mixingTime_le_two_pow`,
  `ProbabilityTheory.exists_mixingDist_le_quarter_of_isUnichain_isAperiodic`,
  `ProbabilityTheory.exists_mixingDist_le_quarter_of_isIrreducible_isAperiodic`: matrix mixing
  submultiplicativity, monotonicity, dyadic mixing-time decay, and $1/4$-mixing existence.
- `ProbabilityTheory.kernelMixingDist`, `ProbabilityTheory.kernelMixingDist_eq_mixingDist`,
  `ProbabilityTheory.subsampledPath`, `ProbabilityTheory.measurable_subsampledPath`,
  `ProbabilityTheory.markovChainLaw_map_subsampledPath_apply_singleton`: kernel mixing distance
  and $K$-subsampled finite-dimensional trajectory laws.
- `ProbabilityTheory.tvDist_subsampledMarkov_iid_le`,
  `ProbabilityTheory.exists_subsampledMarkov_iid_coupling`,
  `ProbabilityTheory.measureReal_subsampledMarkov_le_iid_add`,
  `ProbabilityTheory.exists_subsampledMarkov_iid_coupling_of_isIrreducible_isAperiodic`,
  `ProbabilityTheory.exists_subsampledMarkov_iid_coupling_of_mixingTime`: total-variation and
  Dobrushin maximal coupling theorems for $K$-subsampled Markov trajectories.
- `ProbabilityTheory.witness_flipChainFinTwo_dyadic_coupling`,
  `ProbabilityTheory.not_exists_mixingDist_swapMatrixFinTwo_le_quarter`: concrete `Fin 2`
  positive and periodic counterexample witnesses.

## References

* Sreejeet Maity, Aritra Mitra, *Corruption-Tolerant Asynchronous Q-Learning with Near-Optimal
  Rates*, arXiv:2509.08933 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix NNReal Topology

universe u

namespace ProbabilityTheory

/-! ### 1. Matrix Mixing Monotonicity and Dyadic Mixing-Time Decay -/

section MatrixMixingDecay

variable {V : Type*} [Fintype V]

private lemma vecMul_pow_stationary [DecidableEq V] {A : Matrix V V ℝ} {μ : V → ℝ}
    (hstat : ∀ v, ∑ u, μ u * A u v = μ v) (t : ℕ) (v : V) :
    ∑ u, μ u * (A ^ t) u v = μ v := by
  induction t generalizing v with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ]
    simp_rw [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, ih]
    exact hstat v

private lemma tvDistVec_vecMul_le_of_sum_eq {p q : V → ℝ} {B : Matrix V V ℝ} {δ : ℝ}
    (hp_sum : ∑ v, p v = 1) (hq_sum : ∑ v, q v = 1)
    (hδ : ∀ u v : V, tvDistVec (fun z ↦ B u z) (fun z ↦ B v z) ≤ δ) :
    tvDistVec (p ᵥ* B) (q ᵥ* B) ≤ tvDistVec p q * δ := by
  let m : V → ℝ := fun u ↦ min (p u) (q u)
  let p' : V → ℝ := fun u ↦ p u - m u
  let q' : V → ℝ := fun v ↦ q v - m v
  let d : ℝ := tvDistVec p q
  have hp'_nonneg : ∀ u, 0 ≤ p' u := fun u ↦ sub_nonneg.2 (min_le_left _ _)
  have hq'_nonneg : ∀ v, 0 ≤ q' v := fun v ↦ sub_nonneg.2 (min_le_right _ _)
  have hm_sum : ∑ u, m u = 1 - d := by
    have hmin := tvDistVec_eq_one_sub_sum_min hp_sum hq_sum
    change d = 1 - ∑ u, m u at hmin
    linarith
  have hp'_sum : ∑ u, p' u = d := by
    simp only [p', Finset.sum_sub_distrib, hp_sum, hm_sum]
    ring
  have hq'_sum : ∑ v, q' v = d := by
    simp only [q', Finset.sum_sub_distrib, hq_sum, hm_sum]
    ring
  rcases eq_or_lt_of_le (tvDistVec_nonneg p q) with hd0 | hdp
  · have hd0' : d = 0 := hd0.symm
    have hp'_zero : ∀ u, p' u = 0 := fun u ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hp'_nonneg x).1
        (hp'_sum.trans hd0') u (Finset.mem_univ u)
    have hq'_zero : ∀ v, q' v = 0 := fun v ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hq'_nonneg x).1
        (hq'_sum.trans hd0') v (Finset.mem_univ v)
    have hpq : p = q := funext fun u ↦ by
      have h1 : p u = m u := sub_eq_zero.1 (hp'_zero u)
      have h2 : q u = m u := sub_eq_zero.1 (hq'_zero u)
      exact h1.trans h2.symm
    rw [← hd0, zero_mul, hpq, tvDistVec_self]
  · have hrep (z : V) :
        (p ᵥ* B) z - (q ᵥ* B) z =
          d⁻¹ * ∑ u : V, ∑ v : V, p' u * q' v * (B u z - B v z) := by
      have hdiff (u : V) : p u - q u = p' u - q' u := by simp only [p', q']; ring
      have h1 : (p ᵥ* B) z - (q ᵥ* B) z = ∑ u : V, p' u * B u z - ∑ v : V, q' v * B v z := by
        calc (p ᵥ* B) z - (q ᵥ* B) z
            = ∑ u : V, (p u - q u) * B u z := by
              simp only [Matrix.vecMul, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
          _ = ∑ u : V, (p' u - q' u) * B u z := by simp_rw [hdiff]
          _ = ∑ u : V, p' u * B u z - ∑ v : V, q' v * B v z := by
              simp_rw [sub_mul, Finset.sum_sub_distrib]
      have h2 : (∑ u : V, ∑ v : V, p' u * q' v * (B u z - B v z)) =
          d * (∑ u : V, p' u * B u z - ∑ v : V, q' v * B v z) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hL : (∑ u : V, ∑ v : V, p' u * q' v * B u z) = d * ∑ u : V, p' u * B u z := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hterm (v : V) : p' u * q' v * B u z = q' v * (p' u * B u z) := by ring
          simp_rw [hterm, ← Finset.sum_mul, hq'_sum]
        have hR : (∑ u : V, ∑ v : V, p' u * q' v * B v z) = d * ∑ v : V, q' v * B v z := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hterm (u : V) : p' u * q' v * B v z = p' u * (q' v * B v z) := by ring
          simp_rw [hterm, ← Finset.sum_mul, hp'_sum]
        rw [hL, hR, ← mul_sub]
      rw [h1, h2, ← mul_assoc, inv_mul_cancel₀ hdp.ne', one_mul]
    rw [tvDistVec_apply]
    calc (1 / 2 : ℝ) * ∑ z : V, |(p ᵥ* B) z - (q ᵥ* B) z|
        = (1 / 2 : ℝ) * ∑ z : V, |d⁻¹ * ∑ u : V, ∑ v : V, p' u * q' v * (B u z - B v z)| := by
          simp_rw [hrep]
      _ ≤ (1 / 2 : ℝ) * ∑ z : V,
            d⁻¹ * ∑ u : V, ∑ v : V, p' u * q' v * |B u z - B v z| := by
          gcongr with z
          rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hdp.le)]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hdp.le)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hp'_nonneg u) (hq'_nonneg v))]
      _ = d⁻¹ * ∑ u : V, ∑ v : V,
            p' u * q' v * tvDistVec (fun z ↦ B u z) (fun z ↦ B v z) := by
          simp_rw [← Finset.mul_sum]
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset V))
            (t := (Finset.univ : Finset V)) (f := fun z v ↦ p' _ * q' v * |B _ z - B v z|)]
          rw [← mul_assoc, mul_comm (1 / 2 : ℝ) d⁻¹, mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [tvDistVec_apply, ← Finset.mul_sum]
          ring
      _ ≤ d⁻¹ * ∑ u : V, ∑ v : V, p' u * q' v * δ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦
            Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hδ u v)
              (mul_nonneg (hp'_nonneg u) (hq'_nonneg v))) (inv_nonneg.2 hdp.le)
      _ = d * δ := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hq'_sum, ← Finset.sum_mul, hp'_sum]
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hdp.ne', one_mul]

variable [DecidableEq V]

/-- **Submultiplicativity of total-variation mixing distance**: for a row-stochastic matrix `A` with
stationary distribution `μ`, `mixingDist A μ (s + t) ≤ mixingDist A μ s * pairwiseMixingDist A t`.
-/
theorem mixingDist_add_le {A : Matrix V V ℝ} {μ : V → ℝ}
    (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v, A u v = 1)
    (hμ_sum : ∑ v, μ v = 1)
    (hstat : ∀ v, ∑ u, μ u * A u v = μ v) (s t : ℕ) :
    mixingDist A μ (s + t) ≤ mixingDist A μ s * pairwiseMixingDist A t := by
  have hAs : IsStochasticMatrix (A ^ s) :=
    (IsStochasticMatrix.pow ⟨hA_nonneg, hA_row⟩ s)
  rw [mixingDist_le_iff
    (mul_nonneg (mixingDist_nonneg A μ s) (pairwiseMixingDist_nonneg A t))]
  intro x
  have hrow : (fun z ↦ (A ^ (s + t)) x z) = (fun w ↦ (A ^ s) x w) ᵥ* (A ^ t) := by
    funext z
    rw [pow_add, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hμt : μ = μ ᵥ* (A ^ t) := funext fun z ↦ (vecMul_pow_stationary hstat t z).symm
  rw [hrow]
  nth_rw 1 [hμt]
  exact (tvDistVec_vecMul_le_of_sum_eq (hAs.row_sum x) hμ_sum
    (fun u v ↦ tvDistVec_pow_le_pairwiseMixingDist A t u v)).trans
    (mul_le_mul_of_nonneg_right (tvDistVec_pow_le_mixingDist A μ s x)
      (pairwiseMixingDist_nonneg A t))

/-- **Monotonicity of total-variation mixing distance**: for any row-stochastic matrix `A` and
vector `μ : V → ℝ`, `s ≤ t` implies `mixingDist A μ t ≤ mixingDist A μ s`. -/
theorem mixingDist_mono {A : Matrix V V ℝ} {μ : V → ℝ}
    (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v, A u v = 1)
    {s t : ℕ} (hst : s ≤ t) :
    mixingDist A μ t ≤ mixingDist A μ s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  have hAk : IsStochasticMatrix (A ^ k) := IsStochasticMatrix.pow ⟨hA_nonneg, hA_row⟩ k
  rw [mixingDist_le_iff (mixingDist_nonneg A μ s)]
  intro x
  have hrow : (fun y ↦ (A ^ (s + k)) x y) = (fun w ↦ (A ^ k) x w) ᵥ* (A ^ s) := by
    funext y
    rw [add_comm s k, pow_add, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  rw [hrow]
  refine (Matrix.tvDistVec_vecMul_le_sum (A ^ s) μ ⟨hAk.nonneg x, hAk.row_sum x⟩).trans ?_
  calc ∑ w : V, (A ^ k) x w * tvDistVec ((A ^ s) w) μ
      ≤ ∑ w : V, (A ^ k) x w * mixingDist A μ s :=
        Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
          (tvDistVec_pow_le_mixingDist A μ s w) (hAk.nonneg x w)
    _ = mixingDist A μ s := by rw [← Finset.sum_mul, hAk.row_sum x, one_mul]

/-- **Sharp positive-block dyadic mixing decay**: when `∃ t, mixingDist A μ t ≤ 1 / 4`, for every
`k : ℕ`, `mixingDist A μ ((k + 1) * mixingTime A μ (1 / 4)) ≤ (1 / 2 : ℝ) ^ (k + 2)`. -/
theorem mixingDist_succ_mul_mixingTime_le {A : Matrix V V ℝ} {μ : V → ℝ}
    (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v, A u v = 1)
    (hμ_sum : ∑ v, μ v = 1)
    (hstat : ∀ v, ∑ u, μ u * A u v = μ v)
    (hex : ∃ t : ℕ, mixingDist A μ t ≤ 1 / 4) (k : ℕ) :
    mixingDist A μ ((k + 1) * mixingTime A μ (1 / 4)) ≤ (1 / 2 : ℝ) ^ (k + 2) := by
  set τbar : ℕ := mixingTime A μ (1 / 4)
  have hτ : mixingDist A μ τbar ≤ 1 / 4 := mixingDist_mixingTime_le hex
  have hdbar : pairwiseMixingDist A τbar ≤ 1 / 2 :=
    (pairwiseMixingDist_le_two_mul_mixingDist A μ τbar).trans (by linarith)
  have hmul_eq : (k + 1) * τbar = τbar + k * τbar := by ring
  rw [hmul_eq]
  calc mixingDist A μ (τbar + k * τbar)
      ≤ mixingDist A μ τbar * pairwiseMixingDist A (k * τbar) :=
        mixingDist_add_le hA_nonneg hA_row hμ_sum hstat τbar (k * τbar)
    _ ≤ mixingDist A μ τbar * pairwiseMixingDist A τbar ^ k :=
        mul_le_mul_of_nonneg_left (pairwiseMixingDist_mul_le_pow hA_nonneg hA_row k τbar)
          (mixingDist_nonneg A μ τbar)
    _ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k :=
        mul_le_mul hτ
          (pow_le_pow_left₀ (pairwiseMixingDist_nonneg A τbar) hdbar k)
          (pow_nonneg (pairwiseMixingDist_nonneg A τbar) k) (by norm_num)
    _ = (1 / 2 : ℝ) ^ (k + 2) := by ring

/-- **Dyadic mixing-time decay**: whenever `∃ t, mixingDist A μ t ≤ 1 / 4`, for every `ℓ : ℕ`,
`mixingDist A μ (ℓ * mixingTime A μ (1 / 4)) ≤ (1 / 2 : ℝ) ^ ℓ`. -/
theorem mixingDist_mul_mixingTime_le_two_pow {A : Matrix V V ℝ} {μ : V → ℝ}
    (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v, A u v = 1)
    (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1)
    (hstat : ∀ v, ∑ u, μ u * A u v = μ v)
    (hex : ∃ t : ℕ, mixingDist A μ t ≤ 1 / 4) (ℓ : ℕ) :
    mixingDist A μ (ℓ * mixingTime A μ (1 / 4)) ≤ (1 / 2 : ℝ) ^ ℓ := by
  cases ℓ with
  | zero =>
    rw [zero_mul, pow_zero, mixingDist_le_iff zero_le_one]
    intro x
    have hA0 : IsStochasticMatrix (A ^ 0) := IsStochasticMatrix.pow ⟨hA_nonneg, hA_row⟩ 0
    exact tvDistVec_le_one ⟨hA0.nonneg x, hA0.row_sum x⟩ ⟨hμ_nonneg, hμ_sum⟩
  | succ k =>
    refine (mixingDist_succ_mul_mixingTime_le hA_nonneg hA_row hμ_sum hstat hex k).trans ?_
    rw [pow_succ']
    have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
    linarith

/-- Any globally aperiodic finite unichain matrix reaches `mixingDist ≤ 1 / 4` in finite time. -/
theorem exists_mixingDist_le_quarter_of_isUnichain_isAperiodic
    {A : Matrix V V ℝ} (hU : A.IsUnichain) (hAp : A.IsAperiodic) :
    ∃ t : ℕ, mixingDist A hU.stationary t ≤ 1 / 4 := by
  have hrow : ∀ i : V, Tendsto (fun n : ℕ ↦ tvDistVec (fun j ↦ (A ^ n) i j) hU.stationary)
      atTop (𝓝 0) := fun i ↦ by
    have hsum : Tendsto (fun n : ℕ ↦ ∑ j : V, |(A ^ n) i j - hU.stationary j|)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ ↦
        ((hU.tendsto_pow_of_isAperiodic hAp i j).sub
          (tendsto_const_nhds (x := hU.stationary j))).abs
    simpa [tvDistVec_apply] using hsum.const_mul (1 / 2 : ℝ)
  have hpick : ∀ i : V, ∃ N : ℕ, ∀ n ≥ N,
      tvDistVec (fun j ↦ (A ^ n) i j) hU.stationary ≤ 1 / 4 := fun i ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hrow i) (1 / 4) (by norm_num)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := (hN n hn).le
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tvDistVec_nonneg _ _)] at hdist
  let N : V → ℕ := fun i ↦ (hpick i).choose
  refine ⟨Finset.univ.sup N, (mixingDist_le_iff (by norm_num)).2 fun i ↦ ?_⟩
  exact (hpick i).choose_spec (Finset.univ.sup N) (Finset.le_sup (f := N) (Finset.mem_univ i))

/-- Any irreducible, globally aperiodic row-stochastic matrix on a nonempty finite state space
reaches `mixingDist ≤ 1 / 4` in finite time. -/
theorem exists_mixingDist_le_quarter_of_isIrreducible_isAperiodic
    [Nonempty V] {A : Matrix V V ℝ} (hStoch : IsStochasticMatrix A)
    (hIrr : A.IsIrreducible) (hAp : A.IsAperiodic) :
    ∃ t : ℕ, mixingDist A (hIrr.isUnichain hStoch).stationary t ≤ 1 / 4 :=
  exists_mixingDist_le_quarter_of_isUnichain_isAperiodic (hIrr.isUnichain hStoch) hAp

end MatrixMixingDecay

/-! ### 2. Kernel Mixing Distance and Matrix-Kernel Bridge -/

section KernelMixing

variable {V : Type*} [MeasurableSpace V]

/-- Normalized total-variation mixing distance of a Markov kernel `κ` to a reference measure `ρ`
at step `t`: `(1 / 2) * sup_{x ∈ V} d_TV(κ^t(x, ·), ρ)`. -/
noncomputable def kernelMixingDist (κ : Kernel V V) (ρ : Measure V) (t : ℕ) : ℝ :=
  (1 / 2 : ℝ) * sSup (insert (0 : ℝ) {r | ∃ x : V, r = tvDist ((κ ^ t) x) ρ})

/-- Definitional equality for `ProbabilityTheory.kernelMixingDist`. -/
theorem kernelMixingDist_def (κ : Kernel V V) (ρ : Measure V) (t : ℕ) :
    kernelMixingDist κ ρ t =
      (1 / 2 : ℝ) * sSup (insert (0 : ℝ) {r | ∃ x : V, r = tvDist ((κ ^ t) x) ρ}) :=
  rfl

private lemma kernelMixingDist_set_finite [Finite V] (κ : Kernel V V) (ρ : Measure V) (t : ℕ) :
    (insert (0 : ℝ) {r | ∃ x : V, r = tvDist ((κ ^ t) x) ρ}).Finite := by
  rw [show {r | ∃ x : V, r = tvDist ((κ ^ t) x) ρ} =
      Set.range (fun x : V ↦ tvDist ((κ ^ t) x) ρ) by ext; simp [eq_comm]]
  exact (Set.finite_range _).insert 0

/-- `kernelMixingDist κ ρ t` is nonnegative. -/
theorem kernelMixingDist_nonneg [Finite V] (κ : Kernel V V) (ρ : Measure V) (t : ℕ) :
    0 ≤ kernelMixingDist κ ρ t :=
  mul_nonneg (by norm_num)
    (le_csSup (kernelMixingDist_set_finite κ ρ t).bddAbove (Set.mem_insert 0 _))

/-- Each initial state's half total-variation distance to `ρ` at step `t` is bounded by
`kernelMixingDist κ ρ t`. -/
theorem half_tvDist_pow_le_kernelMixingDist [Finite V] (κ : Kernel V V) (ρ : Measure V)
    (t : ℕ) (x : V) :
    (1 / 2 : ℝ) * tvDist ((κ ^ t) x) ρ ≤ kernelMixingDist κ ρ t :=
  mul_le_mul_of_nonneg_left
    (le_csSup (kernelMixingDist_set_finite κ ρ t).bddAbove (Set.mem_insert_of_mem _ ⟨x, rfl⟩))
    (by norm_num)

/-- Characterization of upper bounds `kernelMixingDist κ ρ t ≤ c` for `0 ≤ c`. -/
theorem kernelMixingDist_le_iff [Finite V] {κ : Kernel V V} {ρ : Measure V} {t : ℕ} {c : ℝ}
    (hc : 0 ≤ c) :
    kernelMixingDist κ ρ t ≤ c ↔ ∀ x : V, (1 / 2 : ℝ) * tvDist ((κ ^ t) x) ρ ≤ c := by
  refine ⟨fun h x ↦ (half_tvDist_pow_le_kernelMixingDist κ ρ t x).trans h, fun h ↦ ?_⟩
  rw [kernelMixingDist_def, show c = (1 / 2 : ℝ) * (2 * c) by ring]
  refine mul_le_mul_of_nonneg_left (csSup_le (Set.insert_nonempty 0 _) ?_) (by norm_num)
  rintro r (rfl | ⟨x, rfl⟩)
  · linarith
  · linarith [h x]

private lemma coe_toMatrix_pow_eq [Fintype V] [DecidableEq V] [MeasurableSingletonClass V]
    (κ : Kernel V V) [IsMarkovKernel κ] {A : Matrix V V ℝ}
    (hκ : ∀ u v, (κ u {v}).toReal = A u v) (t : ℕ) (x y : V) :
    (((κ ^ t) x) {y}).toReal = (A ^ t) x y := by
  have hcoe (k : ℕ) (u v : V) :
      ((((κ ^ k).toMatrix u v : ℝ≥0) : ℝ)) = (((κ ^ k) u) {v}).toReal := by
    rw [← ENNReal.coe_toReal, Kernel.coe_toMatrix_apply]
  rw [← hcoe t x y, Kernel.toMatrix_pow]
  induction t generalizing x y with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  | succ t ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, NNReal.coe_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [NNReal.coe_mul, ih x z, Kernel.toMatrix_apply,
      ← ENNReal.coe_toReal, ENNReal.coe_toNNReal (measure_ne_top _ _), hκ z y]

/-- Exact equality `kernelMixingDist κ ρ t = mixingDist A μ t` when `κ` has transition matrix `A`
and `ρ` has singleton masses `μ`. -/
theorem kernelMixingDist_eq_mixingDist [Fintype V] [DecidableEq V] [MeasurableSingletonClass V]
    (κ : Kernel V V) [IsMarkovKernel κ] (ρ : Measure V) [IsProbabilityMeasure ρ]
    {A : Matrix V V ℝ} {μ : V → ℝ}
    (hκ : ∀ u v, (κ u {v}).toReal = A u v) (hρ : ∀ v, (ρ {v}).toReal = μ v) (t : ℕ) :
    kernelMixingDist κ ρ t = mixingDist A μ t := by
  have htv (x : V) : (1 / 2 : ℝ) * tvDist ((κ ^ t) x) ρ =
      tvDistVec (fun y ↦ (A ^ t) x y) μ := by
    rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, tvDistVec_apply]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Measure.real_def, Measure.real_def, coe_toMatrix_pow_eq κ hκ t x y, hρ y]
  refine le_antisymm
    ((kernelMixingDist_le_iff (mixingDist_nonneg A μ t)).2 fun x ↦ by
      rw [htv x]; exact tvDistVec_pow_le_mixingDist A μ t x)
    ((mixingDist_le_iff (kernelMixingDist_nonneg κ ρ t)).2 fun x ↦ by
      rw [← htv x]; exact half_tvDist_pow_le_kernelMixingDist κ ρ t x)

/-- Specialization of `kernelMixingDist_eq_mixingDist` to `Matrix.rowStochastic.toKernel` and
`IsProbDist.toPMF.toMeasure`. -/
theorem kernelMixingDist_toKernel_eq_mixingDist [Fintype V] [DecidableEq V]
    [MeasurableSingletonClass V] {A : Matrix V V ℝ} (hStoch : IsStochasticMatrix A)
    {μ : V → ℝ} (hμ : IsProbDist μ) (t : ℕ) :
    kernelMixingDist (Matrix.rowStochastic.toKernel hStoch.toRowStochastic)
      hμ.toPMF.toMeasure t = mixingDist A μ t := by
  refine kernelMixingDist_eq_mixingDist _ _ (fun u v ↦ ?_) (fun v ↦ ?_) t
  · rw [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal,
      IsStochasticMatrix.coe_toRowStochastic_apply]
  · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hμ.nonneg v)]

end KernelMixing

/-! ### 3. $K$-Subsampled Trajectory Law and Hybrid Telescoping Coupling -/

section SubsampledCoupling

/-- The $K$-subsampled trajectory map on path space `ℕ → V`, extracting coordinates at times
`0, K, 2K, …, (n - 1)K`. -/
def subsampledPath {V : Type*} (K n : ℕ) (ω : ℕ → V) : Fin n → V :=
  fun i ↦ ω (i.val * K)

/-- Definitional equality for `ProbabilityTheory.subsampledPath`. -/
theorem subsampledPath_def {V : Type*} (K n : ℕ) :
    subsampledPath (V := V) K n = fun ω i ↦ ω (i.val * K) :=
  rfl

/-- Coordinate evaluation of `ProbabilityTheory.subsampledPath`. -/
@[simp, grind =]
theorem subsampledPath_apply {V : Type*} (K n : ℕ) (ω : ℕ → V) (i : Fin n) :
    subsampledPath K n ω i = ω (i.val * K) :=
  rfl

/-- `subsampledPath K n` is measurable for any measurable space `V`. -/
theorem measurable_subsampledPath {V : Type*} [MeasurableSpace V] (K n : ℕ) :
    Measurable (subsampledPath (V := V) K n) :=
  measurable_pi_iff.2 fun i ↦ measurable_pi_apply (i.val * K)

private lemma markovChainLaw_dirac_map_subsampledPath_singleton {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] (x : V) (κ : Kernel V V) [IsMarkovKernel κ]
    (K m : ℕ) (w : Fin (m + 1) → V) :
    ((TauCeti.Probability.markovChainLaw (Measure.dirac x) κ).map
        (subsampledPath K (m + 1))) {w} =
      (Measure.dirac x) {w 0} * ∏ i : Fin m, (κ ^ K) (w i.castSucc) {w i.succ} := by
  induction m generalizing x with
  | zero =>
    have hcomp : subsampledPath (V := V) K 1 =
        (fun (a : V) (_ : Fin 1) ↦ a) ∘ (fun ω : ℕ → V ↦ ω 0) := by
      funext ω i
      simp [Fin.fin_one_eq_zero i]
    have hpre : (fun (a : V) (_ : Fin 1) ↦ a) ⁻¹' {w} = {w 0} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
      exact ⟨fun h ↦ h 0, fun h i ↦ by rw [h, Subsingleton.elim (0 : Fin 1) i]⟩
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      TauCeti.Probability.markovChainLaw_map_eval_zero,
      Measure.map_apply (by fun_prop) (measurableSet_singleton w), hpre]
    simp
  | succ m ih =>
    let Px := TauCeti.Probability.markovChainLaw (Measure.dirac x) κ
    have hae0 : ∀ᵐ ω ∂Px, ω 0 = x :=
      TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ x
    have hae_sub : subsampledPath K (m + 2) =ᵐ[Px] fun ω ↦
        Fin.cons (α := fun _ ↦ V) x
          (subsampledPath K (m + 1) ((TauCeti.Probability.shift V)^[K] ω)) := by
      filter_upwards [hae0] with ω hω0
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [hω0]
      · simp [TauCeti.Probability.shift_iterate_apply, Nat.add_mul, Nat.add_comm]
    have hcons_meas :
        Measurable (Fin.cons (α := fun _ ↦ V) x : (Fin (m + 1) → V) → Fin (m + 2) → V) :=
      measurable_pi_iff.2 fun i ↦ Fin.cases (by simp) (fun j ↦ measurable_pi_apply j) i
    have hmap_eq : Px.map (subsampledPath K (m + 2)) =
        ((TauCeti.Probability.markovChainLaw ((κ ^ K) x) κ).map
          (subsampledPath K (m + 1))).map (Fin.cons (α := fun _ ↦ V) x) := by
      rw [Measure.map_congr hae_sub]
      have hcomp1 : (fun ω : ℕ → V ↦
          Fin.cons (α := fun _ ↦ V) x
            (subsampledPath K (m + 1) ((TauCeti.Probability.shift V)^[K] ω))) =
          Fin.cons (α := fun _ ↦ V) x ∘ subsampledPath K (m + 1) ∘
            (TauCeti.Probability.shift V)^[K] := rfl
      rw [hcomp1, ← Measure.map_map hcons_meas
          ((measurable_subsampledPath K (m + 1)).comp
            (TauCeti.Probability.measurable_shift_iterate K)),
        ← Measure.map_map (measurable_subsampledPath K (m + 1))
          (TauCeti.Probability.measurable_shift_iterate K),
        Measure.markovChainLaw_map_shift_iterate]
      have hdir : ((κ ^ K : Kernel V V) ∘ₘ Measure.dirac x) = (κ ^ K) x :=
        Measure.dirac_bind (Kernel.measurable (κ ^ K)) x
      rw [hdir]
    rw [hmap_eq, Measure.map_apply hcons_meas (measurableSet_singleton w)]
    rcases eq_or_ne (w 0) x with hwx | hx
    · have hpre :
          (Fin.cons (α := fun _ ↦ V) x : (Fin (m + 1) → V) → Fin (m + 2) → V) ⁻¹' {w} =
            {fun j : Fin (m + 1) ↦ w j.succ} := by
        ext u
        simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
        refine ⟨fun h j ↦ by simpa using h j.succ,
          fun h i ↦ Fin.cases hwx.symm (fun j ↦ h j) i⟩
      rw [hpre, Measure.map_apply (measurable_subsampledPath K (m + 1)) (measurableSet_singleton _),
        Measure.markovChainLaw_eq_comp,
        Measure.bind_apply
          ((measurableSet_singleton _).preimage (measurable_subsampledPath K (m + 1)))
          (Kernel.aemeasurable _)]
      have hker (y : V) :
          (κ.markovChainKernel y)
              (subsampledPath K (m + 1) ⁻¹' {fun j : Fin (m + 1) ↦ w j.succ}) =
            (Measure.dirac y) {w 1} *
              ∏ i : Fin m, (κ ^ K) (w i.succ.castSucc) {w i.succ.succ} := by
        rw [← Measure.map_apply (measurable_subsampledPath K (m + 1)) (measurableSet_singleton _),
          Kernel.markovChainKernel_apply]
        exact ih y (fun j : Fin (m + 1) ↦ w j.succ)
      have h_ind (y : V) :
          (Measure.dirac y) {w 1} *
              ∏ i : Fin m, (κ ^ K) (w i.succ.castSucc) {w i.succ.succ} =
            ({w 1} : Set V).indicator
              (fun _ ↦ ∏ i : Fin m, (κ ^ K) (w i.succ.castSucc) {w i.succ.succ}) y := by
        by_cases hy : y = w 1 <;> simp [hy]
      simp_rw [hker, h_ind]
      rw [lintegral_indicator (measurableSet_singleton _), setLIntegral_const, hwx,
        Measure.dirac_apply' x (measurableSet_singleton x), Set.indicator_of_mem rfl,
        Pi.one_apply, one_mul, Fin.prod_univ_succ]
      simp [hwx, mul_comm]
    · have hpre :
          (Fin.cons (α := fun _ ↦ V) x : (Fin (m + 1) → V) → Fin (m + 2) → V) ⁻¹' {w} = ∅ := by
        ext u
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hx (by simpa using (congrFun h 0).symm)
      rw [hpre, measure_empty, Measure.dirac_apply' x (measurableSet_singleton (w 0)),
        Set.indicator_of_notMem hx.symm, zero_mul]

/-- **Finite-dimensional singleton masses of a $K$-subsampled Markov chain**: for any initial
measure `ν`, Markov kernel `κ`, subsampling step `K`, and trajectory `w : Fin (m + 1) → V`,
the subsampled marginal assigns mass `ν {w 0} * ∏ i : Fin m, (κ ^ K) (w i.castSucc) {w i.succ}`.
-/
theorem markovChainLaw_map_subsampledPath_apply_singleton {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] (ν : Measure V) (κ : Kernel V V) [IsMarkovKernel κ]
    (K m : ℕ) (w : Fin (m + 1) → V) :
    ((TauCeti.Probability.markovChainLaw ν κ).map (subsampledPath K (m + 1))) {w} =
      ν {w 0} * ∏ i : Fin m, (κ ^ K) (w i.castSucc) {w i.succ} := by
  rw [Measure.markovChainLaw_eq_comp,
    Measure.map_comp _ _ (measurable_subsampledPath K (m + 1)),
    Measure.bind_apply (measurableSet_singleton w) (Kernel.aemeasurable _)]
  have hx (x : V) :
      (κ.markovChainKernel.map (subsampledPath K (m + 1))) x {w} =
        ({w 0} : Set V).indicator
          (fun _ ↦ ∏ i : Fin m, (κ ^ K) (w i.castSucc) {w i.succ}) x := by
    rw [Kernel.map_apply _ (measurable_subsampledPath K (m + 1)),
      Kernel.markovChainKernel_apply,
      markovChainLaw_dirac_map_subsampledPath_singleton x κ K m w,
      Measure.dirac_apply' x (measurableSet_singleton (w 0))]
    by_cases h : x = w 0 <;> simp [h]
  rw [lintegral_congr hx, lintegral_indicator (measurableSet_singleton _), setLIntegral_const,
    mul_comm]

private lemma sum_measureReal_singleton_eq_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ x : α, μ.real {x} = 1 := by
  classical
  simp_rw [Measure.real_def]
  rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
    ← measure_biUnion_finset (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.2 hxy)
      (fun x _ ↦ measurableSet_singleton x),
    show (⋃ x ∈ (Finset.univ : Finset α), ({x} : Set α)) = Set.univ by ext x; simp,
    measure_univ, ENNReal.toReal_one]

private lemma tvDist_subsampledMarkov_succ_le_aux {V : Type*} [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (κ : Kernel V V) [IsMarkovKernel κ]
    (ρ : Measure V) [IsProbabilityMeasure ρ] (K : ℕ) :
    ∀ (m : ℕ) (ν : Measure V) [IsProbabilityMeasure ν],
      (1 / 2 : ℝ) * tvDist
          ((TauCeti.Probability.markovChainLaw ν κ).map (subsampledPath K (m + 1)))
          (Measure.pi fun _ : Fin (m + 1) ↦ ρ) ≤
        (1 / 2 : ℝ) * tvDist ν ρ + (m : ℝ) * kernelMixingDist κ ρ K
  | 0, ν, _ => by
    classical
    have : Fintype V := Fintype.ofFinite V
    let μ_sub := (TauCeti.Probability.markovChainLaw ν κ).map (subsampledPath K 1)
    let μ_iid := Measure.pi fun _ : Fin 1 ↦ ρ
    have hsub_mass (w : Fin 1 → V) : μ_sub.real {w} = ν.real {w 0} := by
      rw [Measure.real_def, markovChainLaw_map_subsampledPath_apply_singleton ν κ K 0 w]
      simp [Measure.real_def]
    have hiid_mass (w : Fin 1 → V) : μ_iid.real {w} = ρ.real {w 0} := by
      rw [Measure.real_def, Measure.pi_singleton, Finset.univ_unique, Finset.prod_singleton]
      rfl
    let e1 : (Fin 1 → V) ≃ V :=
      { toFun := fun w ↦ w 0
        invFun := fun x _ ↦ x
        left_inv := fun w ↦ funext fun i ↦ by rw [Fin.fin_one_eq_zero i]
        right_inv := fun _ ↦ rfl }
    have htv : tvDist μ_sub μ_iid = tvDist ν ρ := by
      rw [tvDist_eq_tsum_abs_singleton, tsum_fintype,
        tvDist_eq_tsum_abs_singleton, tsum_fintype]
      simp_rw [hsub_mass, hiid_mass]
      exact Fintype.sum_equiv e1 (fun w ↦ |ν.real {w 0} - ρ.real {w 0}|)
        (fun x ↦ |ν.real {x} - ρ.real {x}|) (fun _ ↦ rfl)
    rw [htv, Nat.cast_zero, zero_mul, add_zero]
  | m + 1, ν, _ => by
    classical
    have : Fintype V := Fintype.ofFinite V
    let μ_sub := (TauCeti.Probability.markovChainLaw ν κ).map (subsampledPath K (m + 2))
    let μ_iid := Measure.pi fun _ : Fin (m + 2) ↦ ρ
    let P_iid := Measure.pi fun _ : Fin (m + 1) ↦ ρ
    let S_sub (ν' : Measure V) : Measure (Fin (m + 1) → V) :=
      (TauCeti.Probability.markovChainLaw ν' κ).map (subsampledPath K (m + 1))
    have hsub_cons (x : V) (u : Fin (m + 1) → V) :
        μ_sub.real {Fin.cons (α := fun _ ↦ V) x u} =
          ν.real {x} * (S_sub ((κ ^ K) x)).real {u} := by
      rw [Measure.real_def, markovChainLaw_map_subsampledPath_apply_singleton ν κ K (m + 1)
          (Fin.cons (α := fun _ ↦ V) x u),
        Fin.prod_univ_succ, ENNReal.toReal_mul]
      congr 1
      rw [Measure.real_def, markovChainLaw_map_subsampledPath_apply_singleton ((κ ^ K) x) κ K m u]
      rfl
    have hiid_cons (x : V) (u : Fin (m + 1) → V) :
        μ_iid.real {Fin.cons (α := fun _ ↦ V) x u} = ρ.real {x} * P_iid.real {u} := by
      rw [Measure.real_def, Measure.pi_singleton, Fin.prod_univ_succ, ENNReal.toReal_mul]
      congr 1
      rw [Measure.real_def, Measure.pi_singleton]
      rfl
    let eCons : (Fin (m + 2) → V) ≃ V × (Fin (m + 1) → V) :=
      { toFun := fun w ↦ (w 0, fun i ↦ w i.succ)
        invFun := fun p ↦ Fin.cons (α := fun _ ↦ V) p.1 p.2
        left_inv := fun w ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun p ↦ by ext <;> simp }
    have hsum_P : ∑ u : Fin (m + 1) → V, P_iid.real {u} = 1 :=
      sum_measureReal_singleton_eq_one P_iid
    have hsum_ν : ∑ x : V, ν.real {x} = 1 :=
      sum_measureReal_singleton_eq_one ν
    have htv_split : tvDist μ_sub μ_iid ≤
        tvDist ν ρ + ∑ x : V, ν.real {x} * tvDist (S_sub ((κ ^ K) x)) P_iid := by
      rw [tvDist_eq_tsum_abs_singleton, tsum_fintype,
        Fintype.sum_equiv eCons (fun w ↦ |μ_sub.real {w} - μ_iid.real {w}|)
          (fun p ↦ |μ_sub.real {Fin.cons (α := fun _ ↦ V) p.1 p.2} -
            μ_iid.real {Fin.cons (α := fun _ ↦ V) p.1 p.2}|)
          (fun w ↦ congrArg (fun z ↦ |μ_sub.real {z} - μ_iid.real {z}|)
            (eCons.left_inv w).symm),
        Fintype.sum_prod_type]
      have hterm (x : V) (u : Fin (m + 1) → V) :
          |μ_sub.real {Fin.cons (α := fun _ ↦ V) x u} -
              μ_iid.real {Fin.cons (α := fun _ ↦ V) x u}| ≤
            |ν.real {x} - ρ.real {x}| * P_iid.real {u} +
              ν.real {x} * |(S_sub ((κ ^ K) x)).real {u} - P_iid.real {u}| := by
        rw [hsub_cons, hiid_cons,
          show ν.real {x} * (S_sub ((κ ^ K) x)).real {u} - ρ.real {x} * P_iid.real {u} =
            (ν.real {x} - ρ.real {x}) * P_iid.real {u} +
              ν.real {x} * ((S_sub ((κ ^ K) x)).real {u} - P_iid.real {u}) by ring]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_of_nonneg measureReal_nonneg, abs_mul, abs_of_nonneg measureReal_nonneg]
      refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun u _ ↦ hterm x u).trans
        (le_of_eq ?_)
      simp only [Finset.sum_add_distrib, hsum_P, mul_one, ← Finset.mul_sum]
      rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]
    have hih (x : V) :
        (1 / 2 : ℝ) * tvDist (S_sub ((κ ^ K) x)) P_iid ≤
          ((m + 1 : ℕ) : ℝ) * kernelMixingDist κ ρ K := by
      have ih_x := tvDist_subsampledMarkov_succ_le_aux κ ρ K m ((κ ^ K) x)
      have hmix_x := half_tvDist_pow_le_kernelMixingDist κ ρ K x
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    calc (1 / 2 : ℝ) * tvDist μ_sub μ_iid
        ≤ (1 / 2 : ℝ) * (tvDist ν ρ + ∑ x : V, ν.real {x} * tvDist (S_sub ((κ ^ K) x)) P_iid) :=
          mul_le_mul_of_nonneg_left htv_split (by norm_num)
      _ = (1 / 2 : ℝ) * tvDist ν ρ +
            ∑ x : V, ν.real {x} * ((1 / 2 : ℝ) * tvDist (S_sub ((κ ^ K) x)) P_iid) := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ ≤ (1 / 2 : ℝ) * tvDist ν ρ +
            ∑ x : V, ν.real {x} * (((m + 1 : ℕ) : ℝ) * kernelMixingDist κ ρ K) :=
          add_le_add_right (Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (hih x) measureReal_nonneg) _
      _ = (1 / 2 : ℝ) * tvDist ν ρ + ((m + 1 : ℕ) : ℝ) * kernelMixingDist κ ρ K := by
          rw [← Finset.sum_mul, hsum_ν, one_mul]

/-- **Total-variation bound for $K$-subsampled Markov trajectories**: for any Markov kernel `κ`
and probability measure `ρ` on a finite state space `V`, the $K$-subsampled trajectory law
`μ_sub := (markovChainLaw ρ κ).map (subsampledPath K n)` and the i.i.d. product law
`μ_iid := Measure.pi (fun _ : Fin n ↦ ρ)` satisfy
`(1 / 2 : ℝ) * tvDist μ_sub μ_iid ≤ ((n - 1 : ℕ) : ℝ) * kernelMixingDist κ ρ K`. -/
theorem tvDist_subsampledMarkov_iid_le {V : Type*} [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (κ : Kernel V V) [IsMarkovKernel κ]
    (ρ : Measure V) [IsProbabilityMeasure ρ] (K n : ℕ) :
    (1 / 2 : ℝ) * tvDist
        ((TauCeti.Probability.markovChainLaw ρ κ).map (subsampledPath K n))
        (Measure.pi fun _ : Fin n ↦ ρ) ≤
      ((n - 1 : ℕ) : ℝ) * kernelMixingDist κ ρ K := by
  cases n with
  | zero =>
    have h0 : tvDist ((TauCeti.Probability.markovChainLaw ρ κ).map (subsampledPath K 0))
        (Measure.pi fun _ : Fin 0 ↦ ρ) = 0 := by
      have heq : (TauCeti.Probability.markovChainLaw ρ κ).map (subsampledPath K 0) =
          Measure.pi fun _ : Fin 0 ↦ ρ := by
        refine Measure.ext_iff_singleton.mpr fun w ↦ ?_
        have hw : ({w} : Set (Fin 0 → V)) = Set.univ := by
          ext u
          simp [Subsingleton.elim u w]
        rw [hw, measure_univ, measure_univ]
      rw [heq, tvDist_self]
    simp [h0]
  | succ m =>
    have h := tvDist_subsampledMarkov_succ_le_aux κ ρ K m ρ
    simpa [tvDist_self] using h

/-- **Subsampled stationary Markov-to-i.i.d. trajectory coupling**: for any Markov kernel `κ` and
probability measure `ρ` on a finite state space `V`, Dobrushin's maximal coupling yields a
probability space `(Ω, mΩ, P)` and measurable processes `Z, ZTilde : Ω → (Fin n → V)` with
`HasLaw Z ((markovChainLaw ρ κ).map (subsampledPath K n)) P`,
`HasLaw ZTilde (Measure.pi fun _ : Fin n ↦ ρ) P`, and
`P.real {ω | Z ω ≠ ZTilde ω} ≤ ((n - 1 : ℕ) : ℝ) * kernelMixingDist κ ρ K`. -/
theorem exists_subsampledMarkov_iid_coupling {V : Type u} [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (κ : Kernel V V) [IsMarkovKernel κ]
    (ρ : Measure V) [IsProbabilityMeasure ρ] (K n : ℕ) :
    let μ_sub := (TauCeti.Probability.markovChainLaw ρ κ).map (subsampledPath K n)
    let μ_iid := Measure.pi (fun _ : Fin n ↦ ρ)
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z ZTilde : Ω → (Fin n → V)),
      Measurable Z ∧ Measurable ZTilde ∧ HasLaw Z μ_sub P ∧ HasLaw ZTilde μ_iid P ∧
        P.real {ω | Z ω ≠ ZTilde ω} ≤ ((n - 1 : ℕ) : ℝ) * kernelMixingDist κ ρ K := by
  intro μ_sub μ_iid
  have hmeas_sub : Measurable (subsampledPath (V := V) K n) := measurable_subsampledPath K n
  have : IsProbabilityMeasure μ_sub :=
    ⟨by rw [Measure.map_apply hmeas_sub MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let P : Measure ((Fin n → V) × (Fin n → V)) := dobrushinCoupling μ_sub μ_iid
  have hP : IsProbabilityMeasure P := instIsProbabilityMeasureDobrushinCoupling μ_sub μ_iid
  have hcoup : TauCeti.IsCoupling P μ_sub μ_iid := isCoupling_dobrushinCoupling (by simp)
  have hZ : HasLaw (Prod.fst : (Fin n → V) × (Fin n → V) → Fin n → V) μ_sub P :=
    ⟨measurable_fst.aemeasurable, hcoup.fst_eq⟩
  have hZT : HasLaw (Prod.snd : (Fin n → V) × (Fin n → V) → Fin n → V) μ_iid P :=
    ⟨measurable_snd.aemeasurable, hcoup.snd_eq⟩
  have : MeasurableSingletonClass (Fin n → V) := inferInstance
  have : MeasurableEq (Fin n → V) := inferInstance
  have hcompl : {ω : (Fin n → V) × (Fin n → V) | ω.1 ≠ ω.2} = (Set.diagonal (Fin n → V))ᶜ := by
    ext ω
    simp [Set.mem_diagonal_iff]
  have hdiag : P.real {ω | ω.1 ≠ ω.2} = (1 / 2 : ℝ) * tvDist μ_sub μ_iid := by
    rw [hcompl]
    linarith [two_mul_dobrushinCoupling_real_compl_diagonal (μ := μ_sub) (ν := μ_iid) (by simp)]
  exact ⟨(Fin n → V) × (Fin n → V), inferInstance, P, hP, Prod.fst, Prod.snd,
    measurable_fst, measurable_snd, hZ, hZT,
    hdiag.symm ▸ tvDist_subsampledMarkov_iid_le κ ρ K n⟩

/-- **Eventwise probability domination for $K$-subsampled trajectories**: for any measurable event
`E : Set (Fin n → V)`,
`μ_sub.real E ≤ μ_iid.real E + ((n - 1 : ℕ) : ℝ) * kernelMixingDist κ ρ K`. -/
theorem measureReal_subsampledMarkov_le_iid_add {V : Type*} [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (κ : Kernel V V) [IsMarkovKernel κ]
    (ρ : Measure V) [IsProbabilityMeasure ρ] (K n : ℕ)
    {E : Set (Fin n → V)} (hE : MeasurableSet E) :
    ((TauCeti.Probability.markovChainLaw ρ κ).map (subsampledPath K n)).real E ≤
      (Measure.pi fun _ : Fin n ↦ ρ).real E +
        ((n - 1 : ℕ) : ℝ) * kernelMixingDist κ ρ K := by
  let μ_sub := (TauCeti.Probability.markovChainLaw ρ κ).map (subsampledPath K n)
  let μ_iid := Measure.pi fun _ : Fin n ↦ ρ
  have hmeas_sub : Measurable (subsampledPath (V := V) K n) := measurable_subsampledPath K n
  have : IsProbabilityMeasure μ_sub :=
    ⟨by rw [Measure.map_apply hmeas_sub MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have htv_le : etvDist μ_sub μ_iid ≤ 2 * ENNReal.ofReal ((1 / 2 : ℝ) * tvDist μ_sub μ_iid) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      show (2 : ℝ) * ((1 / 2 : ℝ) * tvDist μ_sub μ_iid) = tvDist μ_sub μ_iid by ring,
      ofReal_tvDist]
  have hsub_le := (etvDist_le_two_mul_iff (μ := μ_sub) (ν := μ_iid) (by simp)).1 htv_le E hE
  have hreal_le : μ_sub.real E ≤ μ_iid.real E + (1 / 2 : ℝ) * tvDist μ_sub μ_iid := by
    have hr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hsub_le
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) tvDist_nonneg),
      ← Measure.real_def, ← Measure.real_def] at hr
  exact hreal_le.trans (add_le_add_right (tvDist_subsampledMarkov_iid_le κ ρ K n) (μ_iid.real E))

/-- **Mixing-time specialization of subsampled trajectory coupling (general kernel/measure form)**:
when `κ` and `ρ` match an irreducible, globally aperiodic stochastic matrix `A` and its unique
stationary distribution `μ`, subsampling with block length `τ = ℓ * mixingTime A μ (1 / 4)` yields
disagreement probability at most `(n : ℝ) * (1 / 2 : ℝ) ^ ℓ`. -/
theorem exists_subsampledMarkov_iid_coupling_of_isIrreducible_isAperiodic {V : Type u} [Fintype V]
    [DecidableEq V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {A : Matrix V V ℝ} (hStoch : IsStochasticMatrix A)
    (hIrr : A.IsIrreducible) (hAp : A.IsAperiodic)
    (κ : Kernel V V) [IsMarkovKernel κ] (ρ : Measure V) [IsProbabilityMeasure ρ]
    (hκ : ∀ u v, (κ u {v}).toReal = A u v)
    (hρ : ∀ v, (ρ {v}).toReal = (hIrr.isUnichain hStoch).stationary v) (ℓ n : ℕ) :
    let μ := (hIrr.isUnichain hStoch).stationary
    let τ := ℓ * mixingTime A μ (1 / 4)
    let μ_sub := (TauCeti.Probability.markovChainLaw ρ κ).map (subsampledPath τ n)
    let μ_iid := Measure.pi (fun _ : Fin n ↦ ρ)
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z ZTilde : Ω → (Fin n → V)),
      Measurable Z ∧ Measurable ZTilde ∧ HasLaw Z μ_sub P ∧ HasLaw ZTilde μ_iid P ∧
        P.real {ω | Z ω ≠ ZTilde ω} ≤ (n : ℝ) * (1 / 2 : ℝ) ^ ℓ := by
  intro μ τ μ_sub μ_iid
  have hU : A.IsUnichain := hIrr.isUnichain hStoch
  have hex : ∃ t : ℕ, mixingDist A μ t ≤ 1 / 4 :=
    exists_mixingDist_le_quarter_of_isIrreducible_isAperiodic hStoch hIrr hAp
  obtain ⟨Ω, mΩ, P, hP, Z, ZTilde, hZm, hZTm, hZ, hZT, hdis⟩ :=
    exists_subsampledMarkov_iid_coupling κ ρ τ n
  refine ⟨Ω, mΩ, P, hP, Z, ZTilde, hZm, hZTm, hZ, hZT, hdis.trans ?_⟩
  rw [kernelMixingDist_eq_mixingDist κ ρ hκ hρ τ]
  have hdecay : mixingDist A μ τ ≤ (1 / 2 : ℝ) ^ ℓ :=
    mixingDist_mul_mixingTime_le_two_pow hStoch.nonneg hStoch.row_sum
      hU.isProbDist_stationary.nonneg hU.isProbDist_stationary.sum_eq_one
      (fun v ↦ congrFun hU.isStationaryMeasure_stationary v) hex ℓ
  calc ((n - 1 : ℕ) : ℝ) * mixingDist A μ τ
      ≤ ((n - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ ℓ :=
        mul_le_mul_of_nonneg_left hdecay (Nat.cast_nonneg _)
    _ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ ℓ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le n 1)) (by positivity)

/-- **Mixing-time specialization of subsampled trajectory coupling**: for the canonical Markov
kernel `κ` and stationary measure `ρ` induced by an irreducible, globally aperiodic stochastic
matrix `A`, subsampling at block size `τ = ℓ * mixingTime A μ (1 / 4)` gives disagreement
probability at most `(n : ℝ) * (1 / 2 : ℝ) ^ ℓ`. -/
theorem exists_subsampledMarkov_iid_coupling_of_mixingTime {V : Type u} [Fintype V]
    [DecidableEq V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {A : Matrix V V ℝ} (hStoch : IsStochasticMatrix A)
    (hIrr : A.IsIrreducible) (hAp : A.IsAperiodic) (ℓ n : ℕ) :
    let μ := (hIrr.isUnichain hStoch).stationary
    let κ := Matrix.rowStochastic.toKernel hStoch.toRowStochastic
    let ρ := (hIrr.isUnichain hStoch).isProbDist_stationary.toPMF.toMeasure
    let τ := ℓ * mixingTime A μ (1 / 4)
    let μ_sub := (TauCeti.Probability.markovChainLaw ρ κ).map (subsampledPath τ n)
    let μ_iid := Measure.pi (fun _ : Fin n ↦ ρ)
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z ZTilde : Ω → (Fin n → V)),
      Measurable Z ∧ Measurable ZTilde ∧ HasLaw Z μ_sub P ∧ HasLaw ZTilde μ_iid P ∧
        P.real {ω | Z ω ≠ ZTilde ω} ≤ (n : ℝ) * (1 / 2 : ℝ) ^ ℓ := by
  intro μ κ ρ
  refine exists_subsampledMarkov_iid_coupling_of_isIrreducible_isAperiodic hStoch hIrr hAp κ ρ
    (fun u v ↦ ?_) (fun v ↦ ?_) ℓ n
  · rw [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal,
      IsStochasticMatrix.coe_toRowStochastic_apply]
  · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v),
      IsProbDist.toPMF_apply,
      ENNReal.toReal_ofReal ((hIrr.isUnichain hStoch).isProbDist_stationary.nonneg v)]

end SubsampledCoupling

/-! ### 4. Concrete `Fin 2` Positive and Sharpness Witnesses -/

section Witnesses

private lemma flipChainFinTwo_pow_apply (t : ℕ) (i j : Fin 2) :
    (Matrix.flipChainFinTwo ^ t) i j =
      if i = j then (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (t + 1)
      else (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (t + 1) := by
  induction t generalizing i j with
  | zero =>
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [ih, Matrix.flipChainFinTwo_apply] <;> ring

/-- `Matrix.flipChainFinTwo` is irreducible on `Fin 2`. -/
theorem isIrreducible_flipChainFinTwo : Matrix.flipChainFinTwo.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos Matrix.isStochasticMatrix_flipChainFinTwo.nonneg]
  intro i j
  refine ⟨1, by decide, ?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.flipChainFinTwo_apply]

/-- `Matrix.flipChainFinTwo` is globally aperiodic on `Fin 2`. -/
theorem isAperiodic_flipChainFinTwo : Matrix.flipChainFinTwo.IsAperiodic := by
  rw [Matrix.isAperiodic_iff]
  intro x
  refine ⟨1, fun k hk ↦ ?_⟩
  rw [flipChainFinTwo_pow_apply]
  simp only [↓reduceIte]
  positivity

/-- The unique stationary distribution of `Matrix.flipChainFinTwo` is uniform on `Fin 2`. -/
theorem stationary_flipChainFinTwo :
    (isIrreducible_flipChainFinTwo.isUnichain
      Matrix.isStochasticMatrix_flipChainFinTwo).stationary =
      fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
  symm
  refine (isIrreducible_flipChainFinTwo.isUnichain
    Matrix.isStochasticMatrix_flipChainFinTwo).eq_stationary ?_ ?_
  · rw [isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩
  · ext j
    fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.flipChainFinTwo_apply]

/-- Exact mixing distance of `Matrix.flipChainFinTwo` at step `t`: `(1 / 2 : ℝ) ^ (t + 1)`. -/
theorem mixingDist_flipChainFinTwo (t : ℕ) :
    mixingDist Matrix.flipChainFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) t =
      (1 / 2 : ℝ) ^ (t + 1) := by
  have hrow (x : Fin 2) :
      tvDistVec (fun y ↦ (Matrix.flipChainFinTwo ^ t) x y) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) =
        (1 / 2 : ℝ) ^ (t + 1) := by
    rw [tvDistVec_apply, Fin.sum_univ_two]
    fin_cases x <;> · simp [flipChainFinTwo_pow_apply]; ring
  refine le_antisymm ((mixingDist_le_iff (by positivity)).2 fun x ↦ (hrow x).le) ?_
  rw [← hrow 0]
  exact tvDistVec_pow_le_mixingDist Matrix.flipChainFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) t 0

/-- **Positive `Fin 2` dyadic mixing and subsampled coupling witness**: on the nontrivial two-state
space `Fin 2`, `Matrix.flipChainFinTwo` is irreducible and aperiodic with uniform stationary
distribution `μ = (1/2, 1/2)`, satisfies `mixingTime A μ (1 / 4) = 1`, attains exact dyadic decay
`mixingDist A μ (ℓ * 1) = (1 / 2) ^ (ℓ + 1) ≤ (1 / 2) ^ ℓ`, and admits a `τ`-subsampled
Dobrushin coupling to the i.i.d. product law with disagreement probability at most
`n * (1 / 2) ^ ℓ`. -/
theorem witness_flipChainFinTwo_dyadic_coupling (ℓ n : ℕ) :
    let A := Matrix.flipChainFinTwo
    let μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let hStoch := Matrix.isStochasticMatrix_flipChainFinTwo
    let hIrr := isIrreducible_flipChainFinTwo
    let κ := Matrix.rowStochastic.toKernel hStoch.toRowStochastic
    let ρ := (hIrr.isUnichain hStoch).isProbDist_stationary.toPMF.toMeasure
    Nontrivial (Fin 2) ∧
      A.IsIrreducible ∧
      A.IsAperiodic ∧
      mixingTime A μ (1 / 4) = 1 ∧
      mixingDist A μ (ℓ * mixingTime A μ (1 / 4)) ≤ (1 / 2 : ℝ) ^ ℓ ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Z ZTilde : Ω → (Fin n → Fin 2)),
        Measurable Z ∧ Measurable ZTilde ∧
          HasLaw Z ((TauCeti.Probability.markovChainLaw ρ κ).map
            (subsampledPath (ℓ * mixingTime A μ (1 / 4)) n)) P ∧
          HasLaw ZTilde (Measure.pi fun _ : Fin n ↦ ρ) P ∧
          P.real {ω | Z ω ≠ ZTilde ω} ≤ (n : ℝ) * (1 / 2 : ℝ) ^ ℓ := by
  intro A μ hStoch hIrr κ ρ
  have hAp : A.IsAperiodic := isAperiodic_flipChainFinTwo
  have hd1 : mixingDist A μ 1 ≤ 1 / 4 := by
    rw [mixingDist_flipChainFinTwo 1]
    norm_num
  have htmix : mixingTime A μ (1 / 4) = 1 := by
    have hle1 := mixingTime_le hd1
    have hne0 : mixingTime A μ (1 / 4) ≠ 0 := fun h0 ↦ by
      have hmem := mixingDist_mixingTime_le ⟨1, hd1⟩
      rw [h0, mixingDist_flipChainFinTwo 0] at hmem
      norm_num at hmem
    omega
  have hdyadic : mixingDist A μ (ℓ * mixingTime A μ (1 / 4)) ≤ (1 / 2 : ℝ) ^ ℓ := by
    rw [htmix, mul_one, mixingDist_flipChainFinTwo ℓ, pow_succ']
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ℓ := by positivity
    linarith
  obtain ⟨Ω, mΩ, P, hP, Z, ZTilde, hZm, hZTm, hZ, hZT, hdis⟩ :=
    exists_subsampledMarkov_iid_coupling κ ρ (ℓ * mixingTime A μ (1 / 4)) n
  refine ⟨inferInstance, hIrr, hAp, htmix, hdyadic, Ω, mΩ, P, hP, Z, ZTilde, hZm, hZTm, hZ, hZT, ?_⟩
  refine hdis.trans ?_
  rw [kernelMixingDist_toKernel_eq_mixingDist hStoch (hIrr.isUnichain hStoch).isProbDist_stationary,
    stationary_flipChainFinTwo]
  calc ((n - 1 : ℕ) : ℝ) * mixingDist A μ (ℓ * mixingTime A μ (1 / 4))
      ≤ ((n - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ ℓ :=
        mul_le_mul_of_nonneg_left hdyadic (Nat.cast_nonneg _)
    _ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ ℓ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le n 1)) (by positivity)

private lemma swapMatrixFinTwo_pow_apply (t : ℕ) (i j : Fin 2) :
    (swapMatrixFinTwo ^ t) i j =
      if Even t then (if i = j then 1 else 0) else (if i ≠ j then 1 else 0) := by
  induction t generalizing i j with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    by_cases ht : Even t <;> fin_cases i <;> fin_cases j <;>
      simp [ih, swapMatrixFinTwo_apply, Nat.even_add_one, ht]

/-- **Periodic non-mixing counterexample on `Fin 2`**: the irreducible periodic swap matrix
`swapMatrixFinTwo` fails `Matrix.IsAperiodic` and satisfies `mixingDist = 1 / 2` and
`pairwiseMixingDist = 1` for every `t : ℕ`, so `∃ t : ℕ, mixingDist ≤ 1 / 4` fails without
aperiodicity. -/
theorem not_exists_mixingDist_swapMatrixFinTwo_le_quarter :
    let μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    Nontrivial (Fin 2) ∧
      swapMatrixFinTwo.IsIrreducible ∧
      ¬ swapMatrixFinTwo.IsAperiodic ∧
      (∀ t : ℕ, mixingDist swapMatrixFinTwo μ t = 1 / 2) ∧
      (∀ t : ℕ, pairwiseMixingDist swapMatrixFinTwo t = 1) ∧
      ¬ ∃ t : ℕ, mixingDist swapMatrixFinTwo μ t ≤ 1 / 4 := by
  intro μ
  have hmix (t : ℕ) : mixingDist swapMatrixFinTwo μ t = 1 / 2 := by
    have hrow (x : Fin 2) :
        tvDistVec (fun y ↦ (swapMatrixFinTwo ^ t) x y) μ = 1 / 2 := by
      rw [tvDistVec_apply, Fin.sum_univ_two]
      by_cases ht : Even t <;> fin_cases x <;>
        norm_num [swapMatrixFinTwo_pow_apply, ht, μ]
    refine le_antisymm ((mixingDist_le_iff (by norm_num)).2 fun x ↦ (hrow x).le) ?_
    rw [← hrow 0]
    exact tvDistVec_pow_le_mixingDist swapMatrixFinTwo μ t 0
  have hpair (t : ℕ) : pairwiseMixingDist swapMatrixFinTwo t = 1 := by
    have h01 : tvDistVec (fun z ↦ (swapMatrixFinTwo ^ t) 0 z)
        (fun z ↦ (swapMatrixFinTwo ^ t) 1 z) = 1 := by
      rw [tvDistVec_apply, Fin.sum_univ_two]
      by_cases ht : Even t <;> norm_num [swapMatrixFinTwo_pow_apply, ht]
    refine le_antisymm
      (pairwiseMixingDist_le_one isStochasticMatrix_swapMatrixFinTwo.nonneg
        isStochasticMatrix_swapMatrixFinTwo.row_sum t) ?_
    rw [← h01]
    exact tvDistVec_pow_le_pairwiseMixingDist swapMatrixFinTwo t 0 1
  refine ⟨inferInstance, Matrix.isIrreducible_swapMatrixFinTwo,
    Matrix.not_isAperiodic_swapMatrixFinTwo, hmix, hpair, ?_⟩
  rintro ⟨t, ht⟩
  rw [hmix t] at ht
  norm_num at ht

end Witnesses

end ProbabilityTheory

end
