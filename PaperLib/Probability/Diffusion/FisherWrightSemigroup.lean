module

public import PaperLib.Analysis.OperatorSemigroup.CoreChernoff
public import PaperLib.Probability.Diffusion.FisherWrightMoments
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Polynomial

import PaperLib.Probability.Diffusion.BoundaryLayer
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Fisher–Wright Diffusion Semigroup, Moran Approximation, and Polynomial Core

This module constructs the one-dimensional Fisher–Wright transition probability kernel and Feller
contraction semigroup on the unit interval $[0, 1]$ with diffusion parameter $D \ge 0$
(infinitesimal generator $(L_D f)(s) = D\,s(1 - s)\,f''(s)$), starting from the polynomial moment
semigroup in `PaperLib.Probability.Diffusion.FisherWrightMoments`:

1. **Standard constant-rate Moran chain and exact Fisher–Wright transition kernel**:
   `ProbabilityTheory.stdMoranGenerator`, uniform $O(M^{-1})$ convergence of time-$t$ Moran
   polynomial moments to `ProbabilityTheory.fwPolyMoment`, and Prokhorov + Weierstrass
   construction of the unique transition probability kernel `ProbabilityTheory.fwKernel` with
   moment identification, joint weak continuity, identity at $t = 0$, and the Chapman–Kolmogorov
   identity.
2. **Fisher–Wright Feller contraction semigroup, polynomial core, and $C^2$/$C^3$ generator**:
   `ProbabilityTheory.fwOp`, `ProbabilityTheory.fwSemigroup`,
   `ProbabilityTheory.unitIntervalPolySubmodule`, Watanabe's invariant-core theorem
   `ProbabilityTheory.hasCore_fwSemigroup_poly`, and explicit action of the closed generator on
   all $C^2(\mathbb{R})$ and $C^3(\mathbb{R})$ observables restricted to $[0, 1]$.
3. **Parameter-separation and negative-rate sharpness witnesses**:
   `ProbabilityTheory.fwKernel_ne_of_param_ne`,
   `ProbabilityTheory.fwKernel_ne_of_param_ne_witness`, and
   `ProbabilityTheory.not_isMarkovGenerator_stdMoranGenerator_neg`.

Every result in this module is proved under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `ProbabilityTheory.stdMoranGenerator`, `ProbabilityTheory.stdMoranGenerator_mulVec`,
  `ProbabilityTheory.isMarkovGenerator_stdMoranGenerator`, `ProbabilityTheory.moranIndex`,
  `ProbabilityTheory.abs_moranIndex_div_sub_le`, `ProbabilityTheory.moranPolyMoment`,
  `ProbabilityTheory.tendsto_moranPolyMoment`.
* `ProbabilityTheory.probabilityMeasure_unitInterval_ext_of_integral_pow`,
  `ProbabilityTheory.fwKernel`, `ProbabilityTheory.integral_pow_fwKernel`,
  `ProbabilityTheory.fwKernel_ext_of_integral_pow`, `ProbabilityTheory.fwKernel_zero`,
  `ProbabilityTheory.continuous_integral_fwKernel`, `ProbabilityTheory.continuous_fwKernel`,
  `ProbabilityTheory.integral_fwKernel_add`.
* `ProbabilityTheory.fwOp`, `ProbabilityTheory.fwSemigroup`,
  `ProbabilityTheory.unitIntervalPolySubmodule`,
  `ProbabilityTheory.dense_unitIntervalPolySubmodule`,
  `ProbabilityTheory.fwSemigroup_poly_mem`, `ProbabilityTheory.generator_fwSemigroup_poly`,
  `ProbabilityTheory.hasCore_fwSemigroup_poly`,
  `ProbabilityTheory.mem_domain_fwSemigroup_of_contDiff_two`,
  `ProbabilityTheory.generator_fwSemigroup_of_contDiff_two`,
  `ProbabilityTheory.mem_domain_fwSemigroup_of_contDiff_three`,
  `ProbabilityTheory.generator_fwSemigroup_of_contDiff_three`.
* `ProbabilityTheory.fwKernel_ne_of_param_ne`,
  `ProbabilityTheory.fwKernel_ne_of_param_ne_witness`,
  `ProbabilityTheory.not_isMarkovGenerator_stdMoranGenerator_neg`.

## References

* Siva Athreya, Frank den Hollander, Adrian Röllin, *The Moran model with random resampling
  rates*, arXiv:2402.01333 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Matrix NNReal ENNReal Topology unitInterval

namespace ProbabilityTheory

/-! ### 1. Standard constant-rate Moran chain and exact Fisher–Wright transition kernel -/

section MoranAndKernel

/-- **Standard constant-rate Moran generator** on `Fin (M + 1)` with diffusion parameter `D : ℝ`:
from state `k`, jump to `k + 1` and `k - 1` each at rate `D * k * (M - k)`, with `0` and `M`
absorbing. -/
def stdMoranGenerator (D : ℝ) (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun k l ↦
    if l.val = k.val + 1 then D * (k.val : ℝ) * ((M : ℝ) - (k.val : ℝ))
    else if k.val = l.val + 1 then D * (k.val : ℝ) * ((M : ℝ) - (k.val : ℝ))
    else if l = k then -(2 * D * (k.val : ℝ) * ((M : ℝ) - (k.val : ℝ)))
    else 0

/-- Definitional expansion of `ProbabilityTheory.stdMoranGenerator`. -/
theorem stdMoranGenerator_def (D : ℝ) (M : ℕ) :
    stdMoranGenerator D M = Matrix.of fun k l : Fin (M + 1) ↦
      if l.val = k.val + 1 then D * (k.val : ℝ) * ((M : ℝ) - (k.val : ℝ))
      else if k.val = l.val + 1 then D * (k.val : ℝ) * ((M : ℝ) - (k.val : ℝ))
      else if l = k then -(2 * D * (k.val : ℝ) * ((M : ℝ) - (k.val : ℝ)))
      else 0 := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.stdMoranGenerator`. -/
@[simp, grind =]
theorem stdMoranGenerator_apply (D : ℝ) (M : ℕ) (k l : Fin (M + 1)) :
    stdMoranGenerator D M k l =
      if l.val = k.val + 1 then D * (k.val : ℝ) * ((M : ℝ) - (k.val : ℝ))
      else if k.val = l.val + 1 then D * (k.val : ℝ) * ((M : ℝ) - (k.val : ℝ))
      else if l = k then -(2 * D * (k.val : ℝ) * ((M : ℝ) - (k.val : ℝ)))
      else 0 := by rfl

/-- Action of `stdMoranGenerator D M` on any column vector `f : Fin (M + 1) → ℝ`:
at `k = 0` or `k = M`, the row vanishes; at `0 < k < M`, it equals
`D * k * (M - k) * (f (k + 1) - 2 * f k + f (k - 1))`. -/
theorem stdMoranGenerator_mulVec (D : ℝ) (M : ℕ) (f : Fin (M + 1) → ℝ) (k : Fin (M + 1)) :
    (stdMoranGenerator D M *ᵥ f) k =
      if h : 0 < k.val ∧ k.val < M then
        D * (k.val : ℝ) * ((M : ℝ) - (k.val : ℝ)) *
          (f ⟨k.val + 1, by omega⟩ - 2 * f k + f ⟨k.val - 1, by omega⟩)
      else 0 := by
  simp only [Matrix.mulVec, dotProduct]
  split_ifs with hk
  · let up : Fin (M + 1) := ⟨k.val + 1, by omega⟩
    let dn : Fin (M + 1) := ⟨k.val - 1, by omega⟩
    have hup_ne_k : up ≠ k := fun h ↦ by have := congrArg Fin.val h; dsimp [up] at this; omega
    have hdn_ne_k : dn ≠ k := fun h ↦ by have := congrArg Fin.val h; dsimp [dn] at this; omega
    have hup_ne_dn : up ≠ dn := fun h ↦ by
      have := congrArg Fin.val h; dsimp [up, dn] at this; omega
    have hpair_ne : dn ∉ ({up, k} : Finset (Fin (M + 1))) := by simp [hup_ne_dn.symm, hdn_ne_k]
    have hsum : ∑ l : Fin (M + 1), stdMoranGenerator D M k l * f l =
        stdMoranGenerator D M k dn * f dn +
          (stdMoranGenerator D M k up * f up + stdMoranGenerator D M k k * f k) := by
      have h3 : ∑ l ∈ insert dn ({up, k} : Finset (Fin (M + 1))),
          stdMoranGenerator D M k l * f l = stdMoranGenerator D M k dn * f dn +
            (stdMoranGenerator D M k up * f up + stdMoranGenerator D M k k * f k) := by
        rw [Finset.sum_insert hpair_ne, Finset.sum_pair hup_ne_k]
      rw [← h3]
      refine (Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      have hl_up : l.val ≠ k.val + 1 := fun heq ↦ hl.2.1 (Fin.ext (by dsimp [up]; omega))
      have hl_dn : k.val ≠ l.val + 1 := fun heq ↦ hl.1 (Fin.ext (by dsimp [dn]; omega))
      simp [stdMoranGenerator_apply, hl_up, hl_dn, hl.2.2]
    rw [hsum, stdMoranGenerator_apply, stdMoranGenerator_apply, stdMoranGenerator_apply,
      ite_eq_right (by dsimp [dn]; omega), ite_eq_left (by dsimp [dn]; omega), ite_eq_left rfl,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    ring
  · refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hk0M : k.val = 0 ∨ k.val = M := by have := k.isLt; omega
    rw [stdMoranGenerator_apply]
    rcases hk0M with hk0 | hkM
    · split_ifs <;> simp [hk0]
    · split_ifs with h1 <;> [omega; simp [hkM]; simp [hkM]; exact zero_mul _]

/-- For every `0 ≤ D` and `M : ℕ`, `stdMoranGenerator D M` is a Markov generator. -/
theorem isMarkovGenerator_stdMoranGenerator {D : ℝ} (hD : 0 ≤ D) (M : ℕ) :
    (stdMoranGenerator D M).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun k l hkl ↦ ?_, fun k ↦ ?_⟩
  · have hkm : (0 : ℝ) ≤ (M : ℝ) - (k.val : ℝ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt))
    rw [stdMoranGenerator_apply]
    split_ifs with h1 h2 h3
    · exact mul_nonneg (mul_nonneg hD (Nat.cast_nonneg _)) hkm
    · exact mul_nonneg (mul_nonneg hD (Nat.cast_nonneg _)) hkm
    · exact absurd h3.symm hkl
    · exact le_rfl
  · have hmul := stdMoranGenerator_mulVec D M (fun _ ↦ (1 : ℝ)) k
    simp only [Matrix.mulVec, dotProduct, mul_one] at hmul
    rw [hmul]; split_ifs <;> ring

/-- Scaled frequency state index `k_M = min M ⌊M * s⌋₊` in `Fin (M + 1)` for `s : ℝ`. -/
def moranIndex (M : ℕ) (s : ℝ) : Fin (M + 1) :=
  ⟨min M ⌊(M : ℝ) * s⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

/-- Definitional expansion of `ProbabilityTheory.moranIndex`. -/
theorem moranIndex_def (M : ℕ) (s : ℝ) :
    moranIndex M s = ⟨min M ⌊(M : ℝ) * s⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩ := by rfl

/-- Integer coordinate of `ProbabilityTheory.moranIndex`. -/
@[simp, grind =]
theorem val_moranIndex (M : ℕ) (s : ℝ) :
    (moranIndex M s).val = min M ⌊(M : ℝ) * s⌋₊ := by rfl

/-- For `1 ≤ M` and `s ∈ [0, 1]`, `|(moranIndex M s : ℝ) / M - s| ≤ 1 / M`. -/
theorem abs_moranIndex_div_sub_le {M : ℕ} (hM : 1 ≤ M) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |((moranIndex M s).val : ℝ) / (M : ℝ) - s| ≤ 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hfl_le : ⌊(M : ℝ) * s⌋₊ ≤ M := Nat.floor_le_of_le (by nlinarith [hs.2])
  rw [val_moranIndex, min_eq_right hfl_le]
  have h1 : ((⌊(M : ℝ) * s⌋₊ : ℕ) : ℝ) ≤ (M : ℝ) * s := Nat.floor_le (mul_nonneg hM_pos.le hs.1)
  have h2 : (M : ℝ) * s - 1 < ((⌊(M : ℝ) * s⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one ((M : ℝ) * s); linarith
  rw [abs_le]
  constructor
  · have hdiv : ((M : ℝ) * s - 1) / (M : ℝ) < ((⌊(M : ℝ) * s⌋₊ : ℕ) : ℝ) / (M : ℝ) :=
      (div_lt_div_iff_of_pos_right hM_pos).mpr h2
    have heq : ((M : ℝ) * s - 1) / (M : ℝ) = s - 1 / (M : ℝ) := by field_simp
    linarith
  · have hdiv : ((⌊(M : ℝ) * s⌋₊ : ℕ) : ℝ) / (M : ℝ) ≤ s := by
      rw [div_le_iff₀ hM_pos]; linarith
    linarith [show 0 ≤ 1 / (M : ℝ) by positivity]

/-- Time-`t` Moran `n`-th frequency moment starting from `k : Fin (M + 1)`:
`∑ l : Fin (M + 1), exp ((t : ℝ) • stdMoranGenerator D M) k l * (l.val / M) ^ n`. -/
def moranPolyMoment (D : ℝ) (M : ℕ) (t : ℝ≥0) (n : ℕ) (k : Fin (M + 1)) : ℝ :=
  ∑ l : Fin (M + 1),
    NormedSpace.exp ((t : ℝ) • stdMoranGenerator D M) k l * ((l.val : ℝ) / (M : ℝ)) ^ n

/-- Definitional expansion of `ProbabilityTheory.moranPolyMoment`. -/
theorem moranPolyMoment_def (D : ℝ) (M : ℕ) (t : ℝ≥0) (n : ℕ) (k : Fin (M + 1)) :
    moranPolyMoment D M t n k =
      ∑ l : Fin (M + 1),
        NormedSpace.exp ((t : ℝ) • stdMoranGenerator D M) k l * ((l.val : ℝ) / (M : ℝ)) ^ n := by
  rfl

private def moranPolyMomentReal (D : ℝ) (M : ℕ) (u : ℝ) (n : ℕ) (k : Fin (M + 1)) : ℝ :=
  ∑ l : Fin (M + 1),
    NormedSpace.exp (u • stdMoranGenerator D M) k l * ((l.val : ℝ) / (M : ℝ)) ^ n

@[simp, grind =]
private theorem moranPolyMomentReal_coe (D : ℝ) (M : ℕ) (t : ℝ≥0) (n : ℕ) (k : Fin (M + 1)) :
    moranPolyMomentReal D M (t : ℝ) n k = moranPolyMoment D M t n k := rfl

private lemma moran_second_diff_pow (k : ℤ) (n : ℕ) :
    ((k : ℝ) + 1) ^ n - 2 * (k : ℝ) ^ n + ((k : ℝ) - 1) ^ n =
      ∑ j ∈ Finset.range n,
        (n.choose j : ℝ) * (1 + (-1 : ℝ) ^ (n - j)) * (k : ℝ) ^ j := by
  have hplus : ((k : ℝ) + 1) ^ n = ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * (k : ℝ) ^ j := by
    rw [add_pow]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [mul_comm]
  have hminus : ((k : ℝ) - 1) ^ n = ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) * (k : ℝ) ^ j := by
    rw [sub_eq_add_neg, add_pow]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hplus, hminus, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero]
  ring_nf; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma moran_gen_pow_bound (D : ℝ) (hD : 0 ≤ D) {M : ℕ} (hM : 1 ≤ M) (n : ℕ)
    (k : Fin (M + 1)) :
    |(stdMoranGenerator D M *ᵥ (fun l : Fin (M + 1) ↦ ((l.val : ℝ) / (M : ℝ)) ^ n)) k -
      (if 2 ≤ n then
        D * (n : ℝ) * ((n : ℝ) - 1) *
          (((k.val : ℝ) / (M : ℝ)) ^ (n - 1) - ((k.val : ℝ) / (M : ℝ)) ^ n)
      else 0)| ≤
      (if 2 ≤ n then D * (2 ^ (n + 1) : ℝ) / (M : ℝ) ^ 2 else 0) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hk_le_M : (k.val : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)
  have hk_nn : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
  have hkm_nn : (0 : ℝ) ≤ (M : ℝ) - (k.val : ℝ) := by linarith
  have hkm_le : (k.val : ℝ) * ((M : ℝ) - (k.val : ℝ)) ≤ (M : ℝ) ^ 2 := by nlinarith
  rw [stdMoranGenerator_mulVec]
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    simp only [Nat.reduceLeDiff, ↓reduceIte, pow_zero]
    split_ifs <;> norm_num
  · simp only [Nat.reduceLeDiff, ↓reduceIte, pow_one]
    split_ifs with hk
    · have hzero : ((k.val + 1 : ℕ) : ℝ) / (M : ℝ) - 2 * ((k.val : ℝ) / (M : ℝ)) +
          ((k.val - 1 : ℕ) : ℝ) / (M : ℝ) = 0 := by
        have hk1 : 1 ≤ k.val := hk.1
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hk1, Nat.cast_one]; ring
      rw [hzero]; simp
    · simp
  · have hn_ge2 : 2 ≤ n := hn2
    simp only [ite_eq_left hn_ge2]
    by_cases hk : 0 < k.val ∧ k.val < M
    · rw [dite_eq_left hk]
      have hk1 : 1 ≤ k.val := hk.1
      have hdiff : ((k.val + 1 : ℕ) : ℝ) ^ n - 2 * (k.val : ℝ) ^ n + ((k.val - 1 : ℕ) : ℝ) ^ n =
          ∑ j ∈ Finset.range n, (n.choose j : ℝ) * (1 + (-1 : ℝ) ^ (n - j)) * (k.val : ℝ) ^ j := by
        have h := moran_second_diff_pow (k.val : ℤ) n
        push_cast at h; rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hk1, Nat.cast_one]; exact h
      have hpow_div :
          (((k.val + 1 : ℕ) : ℝ) / (M : ℝ)) ^ n - 2 * ((k.val : ℝ) / (M : ℝ)) ^ n +
            (((k.val - 1 : ℕ) : ℝ) / (M : ℝ)) ^ n =
          (((k.val + 1 : ℕ) : ℝ) ^ n - 2 * (k.val : ℝ) ^ n + ((k.val - 1 : ℕ) : ℝ) ^ n) /
            (M : ℝ) ^ n := by rw [div_pow, div_pow, div_pow]; ring
      rw [hpow_div, hdiff]
      have hsplit_range :
          Finset.range n = insert (n - 1) (insert (n - 2) (Finset.range (n - 2))) := by
        ext j; simp only [Finset.mem_insert, Finset.mem_range]; omega
      have hj1 : n - 1 ∉ insert (n - 2) (Finset.range (n - 2)) := by
        simp only [Finset.mem_insert, Finset.mem_range]; omega
      rw [hsplit_range, Finset.sum_insert hj1, Finset.sum_insert Finset.notMem_range_self]
      have hterm1 : (n.choose (n - 1) : ℝ) * (1 + (-1 : ℝ) ^ (n - (n - 1))) *
          (k.val : ℝ) ^ (n - 1) = 0 := by rw [show n - (n - 1) = 1 by omega]; norm_num
      have hterm2 : (n.choose (n - 2) : ℝ) * (1 + (-1 : ℝ) ^ (n - (n - 2))) *
          (k.val : ℝ) ^ (n - 2) = (n : ℝ) * ((n : ℝ) - 1) * (k.val : ℝ) ^ (n - 2) := by
        rw [show n - (n - 2) = 2 by omega, Nat.choose_symm (by omega), Nat.choose_two_right,
          Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num), Nat.cast_mul,
          Nat.cast_sub (by omega)]
        ring
      rw [hterm1, hterm2, zero_add]
      have hmain :
          D * (k.val : ℝ) * ((M : ℝ) - (k.val : ℝ)) *
              (((n : ℝ) * ((n : ℝ) - 1) * (k.val : ℝ) ^ (n - 2)) / (M : ℝ) ^ n) =
            D * (n : ℝ) * ((n : ℝ) - 1) *
              (((k.val : ℝ) / (M : ℝ)) ^ (n - 1) - ((k.val : ℝ) / (M : ℝ)) ^ n) := by
        have hpow_n : (M : ℝ) ^ n = (M : ℝ) ^ (n - 1) * (M : ℝ) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        have hk_n1 : (k.val : ℝ) ^ (n - 1) = (k.val : ℝ) ^ (n - 2) * (k.val : ℝ) := by
          conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
        have hk_nn' : (k.val : ℝ) ^ n = (k.val : ℝ) ^ (n - 2) * (k.val : ℝ) ^ 2 := by
          rw [← pow_add]; congr 1; omega
        rw [div_pow, div_pow, hpow_n, hk_n1, hk_nn']; field_simp
      have hrem_eq :
          D * (k.val : ℝ) * ((M : ℝ) - (k.val : ℝ)) *
              (((n : ℝ) * ((n : ℝ) - 1) * (k.val : ℝ) ^ (n - 2) +
                ∑ j ∈ Finset.range (n - 2),
                  (n.choose j : ℝ) * (1 + (-1 : ℝ) ^ (n - j)) * (k.val : ℝ) ^ j) / (M : ℝ) ^ n) -
            D * (n : ℝ) * ((n : ℝ) - 1) *
              (((k.val : ℝ) / (M : ℝ)) ^ (n - 1) - ((k.val : ℝ) / (M : ℝ)) ^ n) =
          D * (k.val : ℝ) * ((M : ℝ) - (k.val : ℝ)) *
            ((∑ j ∈ Finset.range (n - 2),
              (n.choose j : ℝ) * (1 + (-1 : ℝ) ^ (n - j)) * (k.val : ℝ) ^ j) / (M : ℝ) ^ n) := by
        linear_combination hmain
      rw [hrem_eq]
      have hterm_nn : ∀ j ∈ Finset.range (n - 2),
          0 ≤ (n.choose j : ℝ) * (1 + (-1 : ℝ) ^ (n - j)) * (k.val : ℝ) ^ j := fun j _ ↦ by
        have hneg1 : 0 ≤ 1 + (-1 : ℝ) ^ (n - j) := by
          rcases neg_one_pow_eq_or ℝ (n - j) with h | h <;> rw [h] <;> norm_num
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hneg1) (pow_nonneg hk_nn _)
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hD hk_nn) hkm_nn)
        (div_nonneg (Finset.sum_nonneg hterm_nn) (pow_nonneg hM_pos.le _)))]
      have hrem_le :
          (∑ j ∈ Finset.range (n - 2),
              (n.choose j : ℝ) * (1 + (-1 : ℝ) ^ (n - j)) * (k.val : ℝ) ^ j) / (M : ℝ) ^ n ≤
            (2 ^ (n + 1) : ℝ) / (M : ℝ) ^ 4 := by
        by_cases hn4 : 4 ≤ n
        · have hsum_le : ∑ j ∈ Finset.range (n - 2),
              (n.choose j : ℝ) * (1 + (-1 : ℝ) ^ (n - j)) * (k.val : ℝ) ^ j ≤
                (2 ^ (n + 1) : ℝ) * (M : ℝ) ^ (n - 4) := by
            calc ∑ j ∈ Finset.range (n - 2),
                  (n.choose j : ℝ) * (1 + (-1 : ℝ) ^ (n - j)) * (k.val : ℝ) ^ j
                ≤ ∑ j ∈ Finset.range (n - 2), (n.choose j : ℝ) * 2 * (M : ℝ) ^ (n - 4) := by
                  refine Finset.sum_le_sum fun j hj ↦ ?_
                  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)) with
                    rfl | hj_lt
                  · rw [show n - (n - 2 - 1) = 3 by omega]; norm_num; positivity
                  · have h1 : 1 + (-1 : ℝ) ^ (n - j) ≤ 2 := by
                      rcases neg_one_pow_eq_or ℝ (n - j) with h | h <;> rw [h] <;> norm_num
                    have hk_pow : (k.val : ℝ) ^ j ≤ (M : ℝ) ^ (n - 4) :=
                      (pow_le_pow_left₀ hk_nn hk_le_M j).trans
                        (pow_le_pow_right₀ (by exact_mod_cast hM) (by omega))
                    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) hk_pow
                      (pow_nonneg hk_nn _) (by positivity)
              _ = 2 * (∑ j ∈ Finset.range (n - 2), (n.choose j : ℝ)) * (M : ℝ) ^ (n - 4) := by
                  rw [← Finset.sum_mul, Finset.mul_sum]
                  congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
              _ ≤ 2 * (2 ^ n : ℝ) * (M : ℝ) ^ (n - 4) := by
                  gcongr
                  exact_mod_cast (Finset.sum_le_sum_of_subset
                    (Finset.range_mono (by omega))).trans_eq (Nat.sum_range_choose n)
              _ = (2 ^ (n + 1) : ℝ) * (M : ℝ) ^ (n - 4) := by rw [pow_succ]; ring
          have hpow_n4 : (M : ℝ) ^ n = (M : ℝ) ^ (n - 4) * (M : ℝ) ^ 4 := by
            rw [← pow_add]; congr 1; omega
          exact (div_le_div_of_nonneg_right hsum_le (pow_nonneg hM_pos.le _)).trans_eq
            (by rw [hpow_n4]; field_simp)
        · have hzero : ∑ j ∈ Finset.range (n - 2),
              (n.choose j : ℝ) * (1 + (-1 : ℝ) ^ (n - j)) * (k.val : ℝ) ^ j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have : n = 3 ∧ j = 0 := by have := Finset.mem_range.mp hj; omega
            rw [this.1, this.2]; norm_num
          rw [hzero, zero_div]; positivity
      calc D * (k.val : ℝ) * ((M : ℝ) - (k.val : ℝ)) *
            ((∑ j ∈ Finset.range (n - 2),
              (n.choose j : ℝ) * (1 + (-1 : ℝ) ^ (n - j)) * (k.val : ℝ) ^ j) / (M : ℝ) ^ n)
          ≤ D * (M : ℝ) ^ 2 * ((2 ^ (n + 1) : ℝ) / (M : ℝ) ^ 4) := by
            rw [mul_assoc D (k.val : ℝ)]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hkm_le hD) hrem_le
              (div_nonneg (Finset.sum_nonneg hterm_nn) (pow_nonneg hM_pos.le _)) (by positivity)
        _ = D * (2 ^ (n + 1) : ℝ) / (M : ℝ) ^ 2 := by field_simp
    · rw [dite_eq_right hk]
      have hboundary : ((k.val : ℝ) / (M : ℝ)) ^ (n - 1) - ((k.val : ℝ) / (M : ℝ)) ^ n = 0 := by
        have hk0M : k.val = 0 ∨ k.val = M := by have := k.isLt; omega
        rcases hk0M with hk0 | hkM
        · rw [hk0]; simp [show n - 1 ≠ 0 by omega, show n ≠ 0 by omega]
        · rw [hkM, div_self hM_ne, one_pow, one_pow, sub_self]
      rw [hboundary, mul_zero, sub_zero, abs_zero]; positivity

private lemma hasDerivAt_moranPolyMomentReal (D : ℝ) (M : ℕ) (u : ℝ) (n : ℕ)
    (k : Fin (M + 1)) :
    HasDerivAt (fun r : ℝ ↦ moranPolyMomentReal D M r n k)
      (∑ l : Fin (M + 1), NormedSpace.exp (u • stdMoranGenerator D M) k l *
        (stdMoranGenerator D M *ᵥ (fun j : Fin (M + 1) ↦ ((j.val : ℝ) / (M : ℝ)) ^ n)) l) u := by
  let Q := stdMoranGenerator D M
  have hterm (l : Fin (M + 1)) :
      HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • Q) k l * ((l.val : ℝ) / (M : ℝ)) ^ n)
        (((NormedSpace.exp (u • Q) * Q) k l) * ((l.val : ℝ) / (M : ℝ)) ^ n) u :=
    (Matrix.hasDerivAt_exp_smul_apply Q k l u).mul_const _
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ hterm l).congr_deriv ?_
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma moran_backward_fw_deriv (D : ℝ) (M : ℕ) {n : ℕ}
    (hn : 2 ≤ n) (t r : ℝ) (k : Fin (M + 1)) :
    HasDerivAt
      (fun u : ℝ ↦ ∑ l : Fin (M + 1),
        NormedSpace.exp (u • stdMoranGenerator D M) k l *
          fwPolyMomentReal D (t - u) n ((l.val : ℝ) / (M : ℝ)))
      (∑ l : Fin (M + 1),
        NormedSpace.exp (r • stdMoranGenerator D M) k l *
          ((stdMoranGenerator D M *ᵥ (fun j : Fin (M + 1) ↦
            fwPolyMomentReal D (t - r) n ((j.val : ℝ) / (M : ℝ)))) l -
            D * (n : ℝ) * ((n : ℝ) - 1) *
              (fwPolyMomentReal D (t - r) (n - 1) ((l.val : ℝ) / (M : ℝ)) -
                fwPolyMomentReal D (t - r) n ((l.val : ℝ) / (M : ℝ))))) r := by
  let Q := stdMoranGenerator D M
  have hterm (l : Fin (M + 1)) :
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Q) k l *
          fwPolyMomentReal D (t - u) n ((l.val : ℝ) / (M : ℝ)))
        (((NormedSpace.exp (r • Q) * Q) k l) *
            fwPolyMomentReal D (t - r) n ((l.val : ℝ) / (M : ℝ)) +
          NormedSpace.exp (r • Q) k l *
            (-(D * (n : ℝ) * ((n : ℝ) - 1) *
              (fwPolyMomentReal D (t - r) (n - 1) ((l.val : ℝ) / (M : ℝ)) -
                fwPolyMomentReal D (t - r) n ((l.val : ℝ) / (M : ℝ)))))) r := by
    have h1 := Matrix.hasDerivAt_exp_smul_apply Q k l r
    have h2_raw := hasDerivAt_fwPolyMomentReal D (t - r) n ((l.val : ℝ) / (M : ℝ))
    simp only [hn, ↓reduceIte] at h2_raw
    have h2 : HasDerivAt (fun u : ℝ ↦ fwPolyMomentReal D (t - u) n ((l.val : ℝ) / (M : ℝ)))
        (-(D * (n : ℝ) * ((n : ℝ) - 1) *
          (fwPolyMomentReal D (t - r) (n - 1) ((l.val : ℝ) / (M : ℝ)) -
            fwPolyMomentReal D (t - r) n ((l.val : ℝ) / (M : ℝ))))) r := by
      simpa [Function.comp_def] using h2_raw.comp r ((hasDerivAt_id r).const_sub t)
    exact h1.mul h2
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ hterm l).congr_deriv ?_
  have hrearr :
      ∑ l : Fin (M + 1), (NormedSpace.exp (r • Q) * Q) k l *
          fwPolyMomentReal D (t - r) n ((l.val : ℝ) / (M : ℝ)) =
        ∑ l : Fin (M + 1), NormedSpace.exp (r • Q) k l *
          (Q *ᵥ (fun j : Fin (M + 1) ↦
            fwPolyMomentReal D (t - r) n ((j.val : ℝ) / (M : ℝ)))) l := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    exact Finset.sum_comm
  rw [Finset.sum_add_distrib, hrearr, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma moran_duhamel_identity (D : ℝ) (M : ℕ) {n : ℕ}
    (hn : 2 ≤ n) (t : ℝ) (k : Fin (M + 1)) :
    moranPolyMomentReal D M t n k - fwPolyMomentReal D t n ((k.val : ℝ) / (M : ℝ)) =
      ∫ r in (0 : ℝ)..t,
        ∑ l : Fin (M + 1),
          NormedSpace.exp (r • stdMoranGenerator D M) k l *
            ((stdMoranGenerator D M *ᵥ (fun j : Fin (M + 1) ↦
              fwPolyMomentReal D (t - r) n ((j.val : ℝ) / (M : ℝ)))) l -
              D * (n : ℝ) * ((n : ℝ) - 1) *
                (fwPolyMomentReal D (t - r) (n - 1) ((l.val : ℝ) / (M : ℝ)) -
                  fwPolyMomentReal D (t - r) n ((l.val : ℝ) / (M : ℝ)))) := by
  let Q := stdMoranGenerator D M
  let F : ℝ → ℝ := fun u ↦ ∑ l : Fin (M + 1),
    NormedSpace.exp (u • Q) k l * fwPolyMomentReal D (t - u) n ((l.val : ℝ) / (M : ℝ))
  let F' : ℝ → ℝ := fun r ↦ ∑ l : Fin (M + 1),
    NormedSpace.exp (r • Q) k l *
      ((Q *ᵥ (fun j : Fin (M + 1) ↦
        fwPolyMomentReal D (t - r) n ((j.val : ℝ) / (M : ℝ)))) l -
        D * (n : ℝ) * ((n : ℝ) - 1) *
          (fwPolyMomentReal D (t - r) (n - 1) ((l.val : ℝ) / (M : ℝ)) -
            fwPolyMomentReal D (t - r) n ((l.val : ℝ) / (M : ℝ))))
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F (F' r) r := fun r _ ↦
    moran_backward_fw_deriv D M hn t r k
  have hcont : Continuous F' := by
    refine continuous_finsetSum Finset.univ fun l _ ↦ ?_
    have hE : Continuous (fun r : ℝ ↦ NormedSpace.exp (r • Q) k l) :=
      (continuous_apply l).comp ((continuous_apply k).comp (Matrix.continuous_exp_smul Q))
    have hM (m : ℕ) (x : ℝ) : Continuous (fun r : ℝ ↦ fwPolyMomentReal D (t - r) m x) :=
      (continuous_fwPolyMomentReal D m).comp
        ((continuous_const.sub continuous_id).prodMk continuous_const)
    have hM1 : Continuous (fun r : ℝ ↦ (Q *ᵥ (fun j : Fin (M + 1) ↦
        fwPolyMomentReal D (t - r) n ((j.val : ℝ) / (M : ℝ)))) l) := by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (hM n _)
    exact hE.mul (hM1.sub (continuous_const.mul ((hM (n - 1) _).sub (hM n _))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)
  have hFt : F t = moranPolyMomentReal D M t n k := by
    dsimp only [F]; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [sub_self, fwPolyMomentReal_zero]
  have hF0 : F 0 = fwPolyMomentReal D t n ((k.val : ℝ) / (M : ℝ)) := by
    dsimp only [F]; simp [Matrix.one_apply]
  rw [← hFt, ← hF0]; exact hftc.symm

private lemma moran_gen_fw_error {D : ℝ} (hD : 0 ≤ D) {M : ℕ} (hM : 1 ≤ M) {n : ℕ}
    (hn : 2 ≤ n) (u : ℝ) (hu : 0 ≤ u) (l : Fin (M + 1)) :
    |(stdMoranGenerator D M *ᵥ (fun j : Fin (M + 1) ↦
        fwPolyMomentReal D u n ((j.val : ℝ) / (M : ℝ)))) l -
      D * (n : ℝ) * ((n : ℝ) - 1) *
        (fwPolyMomentReal D u (n - 1) ((l.val : ℝ) / (M : ℝ)) -
          fwPolyMomentReal D u n ((l.val : ℝ) / (M : ℝ)))| ≤
      D * (2 ^ (n + 1) : ℝ) / (M : ℝ) ^ 2 := by
  let Qcoal := coalescentDeathGenerator D n
  let Ecoal := NormedSpace.exp (u • Qcoal)
  have hstoch_coal := Matrix.isStochasticMatrix_exp_smul
    (isMarkovGenerator_coalescentDeathGenerator hD n) hu
  have hexpand : ∀ j : Fin (M + 1), fwPolyMomentReal D u n ((j.val : ℝ) / (M : ℝ)) =
      ∑ m : Fin (n + 1), Ecoal (Fin.last n) m * ((j.val : ℝ) / (M : ℝ)) ^ m.val :=
    fun j ↦ fwPolyMomentReal_def D u n ((j.val : ℝ) / (M : ℝ))
  have hmul_swap :
      (stdMoranGenerator D M *ᵥ (fun j : Fin (M + 1) ↦
        fwPolyMomentReal D u n ((j.val : ℝ) / (M : ℝ)))) l =
      ∑ m : Fin (n + 1), Ecoal (Fin.last n) m *
        (stdMoranGenerator D M *ᵥ
          (fun j : Fin (M + 1) ↦ ((j.val : ℝ) / (M : ℝ)) ^ m.val)) l := by
    simp only [Matrix.mulVec, dotProduct, hexpand]
    trans ∑ j : Fin (M + 1), ∑ m : Fin (n + 1),
        stdMoranGenerator D M l j * (Ecoal (Fin.last n) m * ((j.val : ℝ) / (M : ℝ)) ^ m.val)
    · exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  let b : Fin (n + 1) → ℝ := fun m ↦ if 2 ≤ m.val then D * (m.val : ℝ) * ((m.val : ℝ) - 1) *
    (((l.val : ℝ) / (M : ℝ)) ^ (m.val - 1) - ((l.val : ℝ) / (M : ℝ)) ^ m.val) else 0
  have hcoal_swap :
      D * (n : ℝ) * ((n : ℝ) - 1) *
        (fwPolyMomentReal D u (n - 1) ((l.val : ℝ) / (M : ℝ)) -
          fwPolyMomentReal D u n ((l.val : ℝ) / (M : ℝ))) =
      ∑ m : Fin (n + 1), Ecoal (Fin.last n) m * b m := by
    have hQ :
        (Qcoal *ᵥ (fun k : Fin (n + 1) ↦
          ∑ m : Fin (n + 1), Ecoal k m * ((l.val : ℝ) / (M : ℝ)) ^ m.val)) (Fin.last n) =
        D * (n : ℝ) * ((n : ℝ) - 1) *
          (fwPolyMomentReal D u (n - 1) ((l.val : ℝ) / (M : ℝ)) -
            fwPolyMomentReal D u n ((l.val : ℝ) / (M : ℝ))) := by
      rw [coalescentDeathGenerator_mulVec, dite_eq_left (by simpa using hn)]
      dsimp only [Fin.val_last]
      congr 1
      rw [fwPolyMomentReal_eq_sum_of_le D u (show n - 1 ≤ n by omega) ((l.val : ℝ) / (M : ℝ)),
        ← fwPolyMomentReal_def D u n ((l.val : ℝ) / (M : ℝ))]
    rw [← hQ]
    have hcomm :
        (Qcoal *ᵥ (fun k : Fin (n + 1) ↦
          ∑ m : Fin (n + 1), Ecoal k m * ((l.val : ℝ) / (M : ℝ)) ^ m.val)) (Fin.last n) =
        ∑ m : Fin (n + 1), (Qcoal * Ecoal) (Fin.last n) m * ((l.val : ℝ) / (M : ℝ)) ^ m.val := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
        mul_assoc]
      exact Finset.sum_comm
    rw [hcomm, ← Matrix.exp_smul_mul_self Qcoal u]
    have hcomm2 :
        ∑ m : Fin (n + 1), (Ecoal * Qcoal) (Fin.last n) m * ((l.val : ℝ) / (M : ℝ)) ^ m.val =
        ∑ m : Fin (n + 1), Ecoal (Fin.last n) m *
          (Qcoal *ᵥ (fun j : Fin (n + 1) ↦ ((l.val : ℝ) / (M : ℝ)) ^ j.val)) m := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
        mul_assoc]
      exact Finset.sum_comm
    rw [hcomm2]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coalescentDeathGenerator_mulVec]; dsimp only [b]; split_ifs <;> rfl
  let a : Fin (n + 1) → ℝ := fun m ↦
    (stdMoranGenerator D M *ᵥ (fun j : Fin (M + 1) ↦ ((j.val : ℝ) / (M : ℝ)) ^ m.val)) l
  rw [hmul_swap, hcoal_swap, ← Finset.sum_sub_distrib, show
      ∑ m : Fin (n + 1), (Ecoal (Fin.last n) m * a m - Ecoal (Fin.last n) m * b m) =
        ∑ m : Fin (n + 1), Ecoal (Fin.last n) m * (a m - b m) from
    Finset.sum_congr rfl fun m _ ↦ by ring]
  calc |∑ m : Fin (n + 1), Ecoal (Fin.last n) m * (a m - b m)|
      ≤ ∑ m : Fin (n + 1), |Ecoal (Fin.last n) m * (a m - b m)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ m : Fin (n + 1), Ecoal (Fin.last n) m * |a m - b m| :=
        Finset.sum_congr rfl fun m _ ↦ by rw [abs_mul, abs_of_nonneg (hstoch_coal.nonneg _ _)]
    _ ≤ ∑ m : Fin (n + 1), Ecoal (Fin.last n) m * (D * (2 ^ (n + 1) : ℝ) / (M : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (hstoch_coal.nonneg _ _)
        refine (moran_gen_pow_bound D hD hM m.val l).trans ?_
        split_ifs
        · have hpow : (2 ^ (m.val + 1) : ℝ) ≤ 2 ^ (n + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.le_of_lt_succ m.isLt))
          gcongr
        · positivity
    _ = D * (2 ^ (n + 1) : ℝ) / (M : ℝ) ^ 2 := by
        rw [← Finset.sum_mul, hstoch_coal.row_sum (Fin.last n), one_mul]

private theorem moranPolyMoment_sub_fwPolyMoment_le {D : ℝ} (hD : 0 ≤ D) {M : ℕ} (hM : 1 ≤ M)
    (n : ℕ) (t : ℝ≥0) (k : Fin (M + 1)) :
    |moranPolyMoment D M t n k - fwPolyMoment D t n ((k.val : ℝ) / (M : ℝ))| ≤
      (t : ℝ) * D * (2 ^ (n + 1) : ℝ) / (M : ℝ) ^ 2 := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    have hstoch := Matrix.isStochasticMatrix_exp_smul
      (isMarkovGenerator_stdMoranGenerator hD M) t.coe_nonneg
    simp only [moranPolyMoment_def, pow_zero, mul_one, hstoch.row_sum, fwPolyMoment_deg_zero,
      sub_self, abs_zero]
    positivity
  · have hderiv : ∀ r : ℝ, HasDerivAt (fun r : ℝ ↦ moranPolyMomentReal D M r 1 k) 0 r := fun r ↦ by
      have hvec : ∀ l : Fin (M + 1),
          (stdMoranGenerator D M *ᵥ (fun j : Fin (M + 1) ↦ ((j.val : ℝ) / (M : ℝ)) ^ 1)) l = 0 :=
        fun l ↦ by simpa using moran_gen_pow_bound D hD hM 1 l
      exact (hasDerivAt_moranPolyMomentReal D M r 1 k).congr_deriv
        (Finset.sum_eq_zero fun l _ ↦ by rw [hvec l, mul_zero])
    have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
      (fun r ↦ (hderiv r).deriv) (t : ℝ) 0
    have h0 : moranPolyMomentReal D M 0 1 k = (k.val : ℝ) / (M : ℝ) := by
      simp [moranPolyMomentReal, Matrix.one_apply]
    rw [moranPolyMomentReal_coe] at hconst
    rw [hconst, h0, fwPolyMoment_deg_one, sub_self, abs_zero]; positivity
  · have hn2' : 2 ≤ n := hn2
    rw [← moranPolyMomentReal_coe, ← fwPolyMomentReal_coe,
      moran_duhamel_identity D M hn2' (t : ℝ) k]
    let g : ℝ → ℝ := fun r ↦
      ∑ l : Fin (M + 1), NormedSpace.exp (r • stdMoranGenerator D M) k l *
        ((stdMoranGenerator D M *ᵥ (fun j : Fin (M + 1) ↦
          fwPolyMomentReal D ((t : ℝ) - r) n ((j.val : ℝ) / (M : ℝ)))) l -
          D * (n : ℝ) * ((n : ℝ) - 1) *
            (fwPolyMomentReal D ((t : ℝ) - r) (n - 1) ((l.val : ℝ) / (M : ℝ)) -
              fwPolyMomentReal D ((t : ℝ) - r) n ((l.val : ℝ) / (M : ℝ))))
    have hbound : ∀ r ∈ Set.Icc (0 : ℝ) (t : ℝ),
        ‖g r‖ ≤ D * (2 ^ (n + 1) : ℝ) / (M : ℝ) ^ 2 := fun r hr ↦ by
      rw [Real.norm_eq_abs]
      have hstoch := Matrix.isStochasticMatrix_exp_smul
        (isMarkovGenerator_stdMoranGenerator hD M) hr.1
      calc |g r| ≤ ∑ l : Fin (M + 1), |NormedSpace.exp (r • stdMoranGenerator D M) k l * _| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l : Fin (M + 1), NormedSpace.exp (r • stdMoranGenerator D M) k l * |_| :=
            Finset.sum_congr rfl fun l _ ↦ by rw [abs_mul, abs_of_nonneg (hstoch.nonneg _ _)]
        _ ≤ ∑ l : Fin (M + 1), NormedSpace.exp (r • stdMoranGenerator D M) k l *
              (D * (2 ^ (n + 1) : ℝ) / (M : ℝ) ^ 2) :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
              (moran_gen_fw_error hD hM hn2' ((t : ℝ) - r) (sub_nonneg.mpr hr.2) l)
              (hstoch.nonneg _ _)
        _ = D * (2 ^ (n + 1) : ℝ) / (M : ℝ) ^ 2 := by
            rw [← Finset.sum_mul, hstoch.row_sum k, one_mul]
    rw [← Real.norm_eq_abs]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
      (f := g) (C := D * (2 ^ (n + 1) : ℝ) / (M : ℝ) ^ 2) fun r hr ↦ by
        rw [Set.uIoc_of_le t.coe_nonneg] at hr; exact hbound r ⟨hr.1.le, hr.2⟩
    exact hint.trans_eq (by rw [sub_zero, abs_of_nonneg t.coe_nonneg]; ring)

/-- **Uniform Moran-to-Fisher–Wright moment convergence**: for every `0 ≤ D`, `t : ℝ≥0`, `n : ℕ`,
and `s : unitInterval`, the time-`t` Moran `n`-th moment starting from `moranIndex M (s : ℝ)`
converges to `fwPolyMoment D t n (s : ℝ)` as `M → ∞`. -/
theorem tendsto_moranPolyMoment {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0) (n : ℕ) (s : unitInterval) :
    Tendsto (fun M : ℕ ↦ moranPolyMoment D M t n (moranIndex M (s : ℝ))) atTop
      (𝓝 (fwPolyMoment D t n (s : ℝ))) := by
  have h1 : Tendsto (fun M : ℕ ↦
      moranPolyMoment D M t n (moranIndex M (s : ℝ)) -
        fwPolyMoment D t n (((moranIndex M (s : ℝ)).val : ℝ) / (M : ℝ))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hpow2 : Tendsto (fun M : ℕ ↦ ((M : ℝ) ^ 2)) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (t : ℝ) * D * (2 ^ (n + 1) : ℝ))).div_atTop hpow2)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    rw [Real.norm_eq_abs]
    exact moranPolyMoment_sub_fwPolyMoment_le hD hM n t (moranIndex M (s : ℝ))
  have h2_arg : Tendsto (fun M : ℕ ↦ ((moranIndex M (s : ℝ)).val : ℝ) / (M : ℝ)) atTop
      (𝓝 (s : ℝ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_atTop_nhds_zero_nat (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    rw [Real.norm_eq_abs]; exact abs_moranIndex_div_sub_le hM s.property
  have hcont : Continuous (fun r : ℝ ↦ fwPolyMoment D t n r) := by
    simpa only [Function.comp_def, id_eq, fwPolyMomentReal_coe] using
      (continuous_fwPolyMomentReal D n).comp
        ((continuous_const (y := (t : ℝ))).prodMk continuous_id)
  simpa using h1.add ((hcont.tendsto (s : ℝ)).comp h2_arg)

private lemma integrable_unitInterval_of_continuous {f : unitInterval → ℝ} (hf : Continuous f)
    (μ : Measure unitInterval) [IsFiniteMeasure μ] : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_eq_of_integral_pow_eq {μ₁ μ₂ : ProbabilityMeasure unitInterval}
    (h : ∀ n : ℕ, ∫ x, (x : ℝ) ^ n ∂(μ₁ : Measure unitInterval) =
      ∫ x, (x : ℝ) ^ n ∂(μ₂ : Measure unitInterval)) (f : C(unitInterval, ℝ)) :
    ∫ x, f x ∂(μ₁ : Measure unitInterval) = ∫ x, f x ∂(μ₂ : Measure unitInterval) := by
  have hpoly : ∀ p : Polynomial ℝ,
      ∫ x, p.eval (x : ℝ) ∂(μ₁ : Measure unitInterval) =
        ∫ x, p.eval (x : ℝ) ∂(μ₂ : Measure unitInterval) := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add]
      have hp1 (ρ : ProbabilityMeasure unitInterval) :
          Integrable (fun x : unitInterval ↦ p.eval (x : ℝ)) (ρ : Measure unitInterval) :=
        integrable_unitInterval_of_continuous (p.continuous.comp continuous_subtypeVal) _
      have hq1 (ρ : ProbabilityMeasure unitInterval) :
          Integrable (fun x : unitInterval ↦ q.eval (x : ℝ)) (ρ : Measure unitInterval) :=
        integrable_unitInterval_of_continuous (q.continuous.comp continuous_subtypeVal) _
      rw [integral_add (hp1 μ₁) (hq1 μ₁), integral_add (hp1 μ₂) (hq1 μ₂), hp, hq]
    | monomial n a => simp only [Polynomial.eval_monomial, integral_const_mul, h n]
  have hf : f ∈ (polynomialFunctions unitInterval).topologicalClosure := by
    rw [polynomialFunctions.topologicalClosure unitInterval]; trivial
  rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe,
    polynomialFunctions_coe, mem_closure_iff_seq_limit] at hf
  obtain ⟨g, hg_mem, hg_tend⟩ := hf
  have hint_g (k : ℕ) :
      ∫ x, g k x ∂(μ₁ : Measure unitInterval) = ∫ x, g k x ∂(μ₂ : Measure unitInterval) := by
    obtain ⟨p, hp⟩ := hg_mem k; simpa [← hp] using hpoly p
  have h_int_tend (ρ : ProbabilityMeasure unitInterval) :
      Tendsto (fun k : ℕ ↦ ∫ x, g k x ∂(ρ : Measure unitInterval)) atTop
        (𝓝 (∫ x, f x ∂(ρ : Measure unitInterval))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_iff_norm_sub_tendsto_zero.mp hg_tend)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (Filter.Eventually.of_forall fun k ↦ ?_)
    have hg_int := integrable_unitInterval_of_continuous (g k).continuous (ρ : Measure unitInterval)
    have hf_int := integrable_unitInterval_of_continuous f.continuous (ρ : Measure unitInterval)
    rw [← integral_sub hg_int hf_int]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (hg_int.sub hf_int).norm
      (integrable_const _) fun x ↦ (g k - f).norm_coe_le_norm x).trans_eq ?_)
    rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  exact tendsto_nhds_unique (h_int_tend μ₁)
    ((h_int_tend μ₂).congr' (Filter.Eventually.of_forall fun k ↦ (hint_g k).symm))

/-- **Uniqueness by moments on `unitInterval`**: two probability measures on `unitInterval` with
the same integrals on all monomials `x ↦ (x : ℝ) ^ n` are equal. -/
theorem probabilityMeasure_unitInterval_ext_of_integral_pow
    {μ ν : ProbabilityMeasure unitInterval}
    (h : ∀ n : ℕ, ∫ x, (x : ℝ) ^ n ∂(μ : Measure unitInterval) =
      ∫ x, (x : ℝ) ^ n ∂(ν : Measure unitInterval)) : μ = ν := by
  have hrmk : (μ : Measure unitInterval) = (ν : Measure unitInterval) := by
    have : (μ : Measure unitInterval).Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    have : (ν : Measure unitInterval).Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    exact Measure.ext_of_integral_eq_on_compactlySupported fun g ↦
      integral_eq_of_integral_pow_eq h g.toContinuousMap
  exact Subtype.ext hrmk

private def moranGridPoint (M : ℕ) (l : Fin (M + 1)) : unitInterval :=
  ⟨(l.val : ℝ) / (M : ℝ), by
    rcases Nat.eq_zero_or_pos M with rfl | _
    · simp
    · exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.le_of_lt_succ l.isLt)) (Nat.cast_nonneg _)⟩⟩

private noncomputable def moranLawMeasure {D : ℝ} (hD : 0 ≤ D) (M : ℕ) (t : ℝ≥0)
    (s : unitInterval) : ProbabilityMeasure unitInterval :=
  let P := NormedSpace.exp ((t : ℝ) • stdMoranGenerator D M)
  let k := moranIndex M (s : ℝ)
  let μ : Measure unitInterval :=
    ∑ l : Fin (M + 1), ENNReal.ofReal (P k l) • Measure.dirac (moranGridPoint M l)
  have hstoch := Matrix.isStochasticMatrix_exp_smul
    (isMarkovGenerator_stdMoranGenerator hD M) t.coe_nonneg
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have houter (s : Finset (Fin (M + 1))) :
        (∑ l ∈ s, ENNReal.ofReal (P k l) • Measure.dirac (moranGridPoint M l)) Set.univ =
          ∑ l ∈ s, (ENNReal.ofReal (P k l) • Measure.dirac (moranGridPoint M l)) Set.univ := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    dsimp only [μ]
    rw [houter Finset.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ hstoch.nonneg k l), hstoch.row_sum k,
      ENNReal.ofReal_one]
  ⟨μ, hprob⟩

private lemma integral_moranLawMeasure {D : ℝ} (hD : 0 ≤ D) (M : ℕ) (t : ℝ≥0)
    (s : unitInterval) (f : unitInterval → ℝ) :
    ∫ x, f x ∂(moranLawMeasure hD M t s : Measure unitInterval) =
      ∑ l : Fin (M + 1),
        NormedSpace.exp ((t : ℝ) • stdMoranGenerator D M) (moranIndex M (s : ℝ)) l *
          f (moranGridPoint M l) := by
  have hstoch := Matrix.isStochasticMatrix_exp_smul
    (isMarkovGenerator_stdMoranGenerator hD M) t.coe_nonneg
  let k := moranIndex M (s : ℝ)
  let P := NormedSpace.exp ((t : ℝ) • stdMoranGenerator D M)
  have hint_term : ∀ l ∈ (Finset.univ : Finset (Fin (M + 1))),
      Integrable f (ENNReal.ofReal (P k l) • Measure.dirac (moranGridPoint M l)) := fun l _ ↦
    (integrable_dirac (by simp : ‖f (moranGridPoint M l)‖ₑ < ∞)).smul_measure (by simp)
  change ∫ x, f x ∂(∑ l : Fin (M + 1),
    ENNReal.ofReal (P k l) • Measure.dirac (moranGridPoint M l)) = _
  rw [integral_finsetSum_measure hint_term]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hstoch.nonneg k l), smul_eq_mul]

private lemma exists_fwKernel_at {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0) (s : unitInterval) :
    ∃ μ : ProbabilityMeasure unitInterval,
      ∀ n : ℕ, ∫ x, (x : ℝ) ^ n ∂(μ : Measure unitInterval) = fwPolyMoment D t n (s : ℝ) := by
  let seq : ℕ → ProbabilityMeasure unitInterval := fun M ↦ moranLawMeasure hD M t s
  have : FirstCountableTopology (ProbabilityMeasure unitInterval) := inferInstance
  obtain ⟨μ, -, φ, hφ_mono, hφ_tend⟩ := IsCompact.tendsto_subseq
    (isCompact_univ : IsCompact (Set.univ : Set (ProbabilityMeasure unitInterval)))
    (fun M ↦ Set.mem_univ (seq M))
  refine ⟨μ, fun n ↦ ?_⟩
  let fn : C(unitInterval, ℝ) := ⟨fun x : unitInterval ↦ (x : ℝ) ^ n, by fun_prop⟩
  have hlim_int : Tendsto (fun j : ℕ ↦ ∫ x, fn x ∂(seq (φ j) : Measure unitInterval)) atTop
      (𝓝 (∫ x, fn x ∂(μ : Measure unitInterval))) :=
    ((ProbabilityMeasure.continuous_integral_of_compactSpace fn).continuousAt.tendsto).comp hφ_tend
  have hlim_seq : Tendsto (fun j : ℕ ↦ ∫ x, fn x ∂(seq (φ j) : Measure unitInterval)) atTop
      (𝓝 (fwPolyMoment D t n (s : ℝ))) := by
    refine ((tendsto_moranPolyMoment hD t n s).comp hφ_mono.tendsto_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j _
    dsimp only [Function.comp_def, seq]
    rw [integral_moranLawMeasure hD (φ j) t s fn]; rfl
  exact tendsto_nhds_unique hlim_int hlim_seq

/-- **Exact Fisher–Wright transition probability measure** on `unitInterval` at time `t : ℝ≥0`
starting from allele frequency `s : unitInterval` with diffusion parameter `D ≥ 0`. -/
def fwKernel {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0) (s : unitInterval) :
    ProbabilityMeasure unitInterval :=
  Classical.choose (exists_fwKernel_at hD t s)

/-- Moments of `fwKernel`: `∫ x, (x : ℝ) ^ n ∂fwKernel hD t s = fwPolyMoment D t n (s : ℝ)`. -/
theorem integral_pow_fwKernel {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0) (s : unitInterval) (n : ℕ) :
    ∫ x, (x : ℝ) ^ n ∂(fwKernel hD t s : Measure unitInterval) = fwPolyMoment D t n (s : ℝ) :=
  Classical.choose_spec (exists_fwKernel_at hD t s) n

/-- Uniqueness of `fwKernel` from its monomial moments. -/
theorem fwKernel_ext_of_integral_pow {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0) (s : unitInterval)
    {μ : ProbabilityMeasure unitInterval}
    (h : ∀ n : ℕ, ∫ x, (x : ℝ) ^ n ∂(μ : Measure unitInterval) = fwPolyMoment D t n (s : ℝ)) :
    μ = fwKernel hD t s :=
  probabilityMeasure_unitInterval_ext_of_integral_pow fun n ↦
    (h n).trans (integral_pow_fwKernel hD t s n).symm

/-- At time `t = 0`, `fwKernel hD 0 s` is the Dirac probability measure at `s`. -/
@[simp]
theorem fwKernel_zero {D : ℝ} (hD : 0 ≤ D) (s : unitInterval) :
    fwKernel hD 0 s = ⟨Measure.dirac s, Measure.dirac.isProbabilityMeasure⟩ := by
  symm; refine fwKernel_ext_of_integral_pow hD 0 s fun n ↦ ?_
  rw [ProbabilityMeasure.coe_mk, integral_dirac, fwPolyMoment_zero]

/-- Expectation of any continuous observable `f : C(unitInterval, ℝ)` against `fwKernel hD t s`
depends jointly continuously on `(t, s) : ℝ≥0 × unitInterval`. -/
theorem continuous_integral_fwKernel {D : ℝ} (hD : 0 ≤ D) (f : C(unitInterval, ℝ)) :
    Continuous (fun p : ℝ≥0 × unitInterval ↦
      ∫ x, f x ∂(fwKernel hD p.1 p.2 : Measure unitInterval)) := by
  have hpoly (pol : Polynomial ℝ) : Continuous (fun q : ℝ≥0 × unitInterval ↦
      ∫ x, pol.eval (x : ℝ) ∂(fwKernel hD q.1 q.2 : Measure unitInterval)) := by
    induction pol using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      refine (hp₁.add hp₂).congr fun q ↦ ?_
      have h1 := integrable_unitInterval_of_continuous
        (p₁.continuous.comp continuous_subtypeVal) (fwKernel hD q.1 q.2 : Measure unitInterval)
      have h2 := integrable_unitInterval_of_continuous
        (p₂.continuous.comp continuous_subtypeVal) (fwKernel hD q.1 q.2 : Measure unitInterval)
      simp only [Polynomial.eval_add]; exact (integral_add h1 h2).symm
    | monomial n a =>
      refine ((continuous_const (y := a)).mul (continuous_fwPolyMoment D n)).congr fun q ↦ ?_
      simp [Polynomial.eval_monomial, integral_const_mul, integral_pow_fwKernel]
  rw [Metric.continuous_iff]; intro q₀ ε hε
  have hf_mem : f ∈ (polynomialFunctions unitInterval).topologicalClosure := by
    rw [polynomialFunctions.topologicalClosure unitInterval]; trivial
  rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, polynomialFunctions_coe,
    Metric.mem_closure_iff] at hf_mem
  obtain ⟨g, ⟨pol, hpol⟩, hdist⟩ := hf_mem (ε / 3) (by positivity)
  have hpol_cont : Continuous (fun q : ℝ≥0 × unitInterval ↦
      ∫ x, g x ∂(fwKernel hD q.1 q.2 : Measure unitInterval)) :=
    (hpoly pol).congr fun q ↦ by congr 1; ext x; exact congrArg (· x) hpol
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuous_iff.mp hpol_cont q₀ (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  have hdiff (r : ℝ≥0 × unitInterval) :
      |∫ x, f x ∂(fwKernel hD r.1 r.2 : Measure unitInterval) -
        ∫ x, g x ∂(fwKernel hD r.1 r.2 : Measure unitInterval)| ≤ dist f g := by
    have hf_int := integrable_unitInterval_of_continuous f.continuous
      (fwKernel hD r.1 r.2 : Measure unitInterval)
    have hg_int := integrable_unitInterval_of_continuous g.continuous
      (fwKernel hD r.1 r.2 : Measure unitInterval)
    rw [← integral_sub hf_int hg_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (hf_int.sub hg_int).norm
      (integrable_const (dist f g)) fun x ↦ by
        rw [Pi.sub_apply, ← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist x).trans_eq ?_)
    rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have h1 := hdiff q; have h2 := hδ_bound q hq; have h3 := hdiff q₀
  rw [Real.dist_eq] at h2 ⊢
  linarith [abs_sub_le (∫ x, f x ∂(fwKernel hD q.1 q.2 : Measure unitInterval))
      (∫ x, g x ∂(fwKernel hD q.1 q.2 : Measure unitInterval))
      (∫ x, f x ∂(fwKernel hD q₀.1 q₀.2 : Measure unitInterval)),
    abs_sub_le (∫ x, g x ∂(fwKernel hD q.1 q.2 : Measure unitInterval))
      (∫ x, g x ∂(fwKernel hD q₀.1 q₀.2 : Measure unitInterval))
      (∫ x, f x ∂(fwKernel hD q₀.1 q₀.2 : Measure unitInterval)),
    abs_sub_comm (∫ x, f x ∂(fwKernel hD q₀.1 q₀.2 : Measure unitInterval))
      (∫ x, g x ∂(fwKernel hD q₀.1 q₀.2 : Measure unitInterval))]

/-- Joint weak continuity of `(t, s) ↦ fwKernel hD t s` into `ProbabilityMeasure unitInterval`. -/
@[fun_prop]
theorem continuous_fwKernel {D : ℝ} (hD : 0 ≤ D) :
    Continuous (fun p : ℝ≥0 × unitInterval ↦ fwKernel hD p.1 p.2) :=
  ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
    (continuous_integral_fwKernel hD)

/-- **Chapman–Kolmogorov identity** for `fwKernel`: integrating any continuous observable
`f : C(unitInterval, ℝ)` against `fwKernel hD (t₁ + t₂) s` equals iterating `fwKernel hD t₁`
followed by `fwKernel hD t₂`. -/
theorem integral_fwKernel_add {D : ℝ} (hD : 0 ≤ D) (t₁ t₂ : ℝ≥0) (s : unitInterval)
    (f : C(unitInterval, ℝ)) :
    ∫ z, f z ∂(fwKernel hD (t₁ + t₂) s : Measure unitInterval) =
      ∫ y, (∫ z, f z ∂(fwKernel hD t₂ y : Measure unitInterval))
        ∂(fwKernel hD t₁ s : Measure unitInterval) := by
  let pushFun : C(unitInterval, ℝ) → ℝ := fun φ ↦
    ∫ y, (∫ z, φ z ∂(fwKernel hD t₂ y : Measure unitInterval))
      ∂(fwKernel hD t₁ s : Measure unitInterval)
  let Λ : C(unitInterval, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := pushFun
      map_add' := fun φ₁ φ₂ ↦ by
        have h_inner (y : unitInterval) :
            ∫ z, (φ₁ + φ₂) z ∂(fwKernel hD t₂ y : Measure unitInterval) =
              (∫ z, φ₁ z ∂(fwKernel hD t₂ y : Measure unitInterval)) +
              (∫ z, φ₂ z ∂(fwKernel hD t₂ y : Measure unitInterval)) :=
          integral_add (integrable_unitInterval_of_continuous φ₁.continuous _)
            (integrable_unitInterval_of_continuous φ₂.continuous _)
        dsimp only [pushFun]; simp_rw [h_inner]
        exact integral_add
          (integrable_unitInterval_of_continuous ((continuous_integral_fwKernel hD φ₁).comp
            (continuous_const.prodMk continuous_id)) _)
          (integrable_unitInterval_of_continuous ((continuous_integral_fwKernel hD φ₂).comp
            (continuous_const.prodMk continuous_id)) _)
      map_smul' := fun c φ ↦ by
        have h_inner (y : unitInterval) :
            ∫ z, (c • φ) z ∂(fwKernel hD t₂ y : Measure unitInterval) =
              c * ∫ z, φ z ∂(fwKernel hD t₂ y : Measure unitInterval) :=
          integral_const_mul c _
        dsimp only [pushFun]; simp_rw [h_inner, integral_const_mul, smul_eq_mul]; rfl }
  have hpos : ∀ φ : C(unitInterval, ℝ), (∀ z, 0 ≤ φ z) → 0 ≤ Λ φ := fun φ hφ ↦
    integral_nonneg fun y ↦ integral_nonneg fun z ↦ hφ z
  have hone : Λ 1 = 1 := by
    change ∫ y, (∫ _ : unitInterval, (1 : ℝ) ∂(fwKernel hD t₂ y : Measure unitInterval))
      ∂(fwKernel hD t₁ s : Measure unitInterval) = 1; simp
  obtain ⟨ν, ⟨hν_prob, hν_int⟩, -⟩ :=
    PaperLib.ProbabilityTheory.existsUnique_probMeasure_of_positive_functional Λ hpos hone
  let νp : ProbabilityMeasure unitInterval := ⟨ν, hν_prob⟩
  have hν_eq : νp = fwKernel hD (t₁ + t₂) s := by
    refine fwKernel_ext_of_integral_pow hD (t₁ + t₂) s fun n ↦ ?_
    let fn : C(unitInterval, ℝ) := ⟨fun x : unitInterval ↦ (x : ℝ) ^ n, by fun_prop⟩
    rw [show (∫ x, (x : ℝ) ^ n ∂(νp : Measure unitInterval)) = ∫ x, fn x ∂ν from rfl,
      (hν_int fn).symm]
    change ∫ y, (∫ z, (z : ℝ) ^ n ∂(fwKernel hD t₂ y : Measure unitInterval))
      ∂(fwKernel hD t₁ s : Measure unitInterval) = fwPolyMoment D (t₁ + t₂) n (s : ℝ)
    simp_rw [integral_pow_fwKernel hD t₂ _ n, fwPolyMoment_def D t₂ n]
    rw [integral_finsetSum _ fun j _ ↦ integrable_unitInterval_of_continuous
      (continuous_const.mul (continuous_subtypeVal.pow j.val)) _]
    simp_rw [integral_const_mul, integral_pow_fwKernel hD t₁ s _]
    rw [add_comm t₁ t₂, fwPolyMoment_add D t₂ t₁ n (s : ℝ)]
  rw [← hν_eq]; exact (hν_int f).symm

end MoranAndKernel

/-! ### 2. Fisher–Wright Feller contraction semigroup, polynomial core, and $C^3$ generator -/

section FellerSemigroupAndCore

private def fwOpLinear {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0) :
    C(unitInterval, ℝ) →ₗ[ℝ] C(unitInterval, ℝ) where
  toFun f := ⟨fun s ↦ ∫ z, f z ∂(fwKernel hD t s : Measure unitInterval),
    (continuous_integral_fwKernel hD f).comp (continuous_const.prodMk continuous_id)⟩
  map_add' f g := by
    ext s
    exact integral_add (integrable_unitInterval_of_continuous f.continuous _)
      (integrable_unitInterval_of_continuous g.continuous _)
  map_smul' c f := by
    ext s
    change ∫ z, c * f z ∂(fwKernel hD t s : Measure unitInterval) =
      c * ∫ z, f z ∂(fwKernel hD t s : Measure unitInterval)
    exact integral_const_mul c _

private lemma norm_fwOpLinear_apply_le {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0)
    (f : C(unitInterval, ℝ)) : ‖fwOpLinear hD t f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  refine ContinuousMap.norm_le _ (norm_nonneg f) |>.mpr fun s ↦ ?_
  have hf_int := integrable_unitInterval_of_continuous f.continuous
    (fwKernel hD t s : Measure unitInterval)
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : ∫ z : unitInterval, ‖f z‖ ∂(fwKernel hD t s : Measure unitInterval) ≤
      ∫ _ : unitInterval, ‖f‖ ∂(fwKernel hD t s : Measure unitInterval) :=
    integral_mono hf_int.norm (integrable_const _) fun z ↦ f.norm_coe_le_norm z
  refine hle.trans_eq ?_
  rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

/-- **Fisher–Wright Markov transition operator** at time `t : ℝ≥0` on `C(unitInterval, ℝ)` for
`0 ≤ D`: `(fwOp hD t f) s = ∫ z, f z ∂(fwKernel hD t s : Measure unitInterval)`. -/
def fwOp {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0) : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  LinearMap.mkContinuous (fwOpLinear hD t) 1 (norm_fwOpLinear_apply_le hD t)

/-- Pointwise evaluation of `ProbabilityTheory.fwOp`. -/
@[simp, grind =]
theorem fwOp_apply {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0) (f : C(unitInterval, ℝ)) (s : unitInterval) :
    fwOp hD t f s = ∫ z, f z ∂(fwKernel hD t s : Measure unitInterval) := by rfl

/-- Contraction bound `‖fwOp hD t‖ ≤ 1` on `C(unitInterval, ℝ)`. -/
theorem norm_fwOp_le {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0) : ‖fwOp hD t‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le (fwOpLinear hD t) zero_le_one (norm_fwOpLinear_apply_le hD t)

/-- Positivity preservation of `fwOp`. -/
theorem fwOp_nonneg {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0) {f : C(unitInterval, ℝ)}
    (hf : ∀ s, 0 ≤ f s) (s : unitInterval) : 0 ≤ fwOp hD t f s := by
  rw [fwOp_apply]
  exact integral_nonneg hf

/-- Conservation of constants: `fwOp hD t 1 = 1`. -/
@[simp]
theorem fwOp_one {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0) : fwOp hD t 1 = 1 := by
  ext s
  rw [fwOp_apply, one_apply]
  simp

/-- At time `t = 0`, `fwOp hD 0` is the identity continuous linear map. -/
@[simp]
theorem fwOp_zero {D : ℝ} (hD : 0 ≤ D) :
    fwOp hD 0 = ContinuousLinearMap.id ℝ C(unitInterval, ℝ) := by
  ext f s
  rw [fwOp_apply, fwKernel_zero]
  simp

/-- Semigroup property `fwOp hD (t₁ + t₂) = (fwOp hD t₁).comp (fwOp hD t₂)`. -/
theorem fwOp_add {D : ℝ} (hD : 0 ≤ D) (t₁ t₂ : ℝ≥0) :
    fwOp hD (t₁ + t₂) = (fwOp hD t₁).comp (fwOp hD t₂) := by
  ext f s
  simp only [ContinuousLinearMap.comp_apply, fwOp_apply]
  exact integral_fwKernel_add hD t₁ t₂ s f

/-- Strong continuity of `t ↦ fwOp hD t f` in `C(unitInterval, ℝ)`. -/
@[fun_prop]
theorem continuous_fwOp_apply {D : ℝ} (hD : 0 ≤ D) (f : C(unitInterval, ℝ)) :
    Continuous (fun t : ℝ≥0 ↦ fwOp hD t f) := by
  refine ContinuousMap.continuous_of_continuous_uncurry (fun t : ℝ≥0 ↦ fwOp hD t f) ?_
  simpa only [Function.uncurry_def, fwOp_apply] using continuous_integral_fwKernel hD f

/-- **Fisher–Wright Feller contraction semigroup** on `C(unitInterval, ℝ)` for `0 ≤ D`. -/
def fwSemigroup {D : ℝ} (hD : 0 ≤ D) :
    TauCeti.Semigroups.ContractionSemigroup C(unitInterval, ℝ) where
  toFun := fwOp hD
  map_zero' := fwOp_zero hD
  map_add' := fwOp_add hD
  continuousAt_zero' f := (continuous_fwOp_apply hD f).continuousAt
  contracting := norm_fwOp_le hD

/-- Operator evaluation of `ProbabilityTheory.fwSemigroup` at time `t : ℝ≥0`. -/
@[simp, grind =]
theorem fwSemigroup_apply {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0) :
    fwSemigroup hD t = fwOp hD t := by rfl

/-- Submodule of polynomial observables on `unitInterval` inside `C(unitInterval, ℝ)`. -/
def unitIntervalPolySubmodule : Submodule ℝ C(unitInterval, ℝ) :=
  (polynomialFunctions unitInterval).toSubmodule

/-- Characterization of membership in `unitIntervalPolySubmodule`. -/
theorem mem_unitIntervalPolySubmodule_iff (f : C(unitInterval, ℝ)) :
    f ∈ unitIntervalPolySubmodule ↔ ∃ p : Polynomial ℝ, p.toContinuousMapOn unitInterval = f := by
  change f ∈ (polynomialFunctions unitInterval : Set C(unitInterval, ℝ)) ↔ _
  rw [polynomialFunctions_coe]; rfl

/-- Every `p.toContinuousMapOn unitInterval` lies in `unitIntervalPolySubmodule`. -/
theorem toContinuousMapOn_mem_unitIntervalPolySubmodule (p : Polynomial ℝ) :
    p.toContinuousMapOn unitInterval ∈ unitIntervalPolySubmodule :=
  (mem_unitIntervalPolySubmodule_iff _).mpr ⟨p, rfl⟩

/-- The polynomial submodule `unitIntervalPolySubmodule` is norm-dense in `C(unitInterval, ℝ)`. -/
theorem dense_unitIntervalPolySubmodule :
    Dense (unitIntervalPolySubmodule : Set C(unitInterval, ℝ)) := by
  rw [dense_iff_closure_eq]
  have hcoe : ((polynomialFunctions unitInterval).topologicalClosure : Set C(unitInterval, ℝ)) =
      Set.univ := by rw [polynomialFunctions.topologicalClosure unitInterval]; rfl
  rwa [Subalgebra.topologicalClosure_coe] at hcoe

/-- Exact action of `fwOp hD t` on a polynomial observable `p.toContinuousMapOn unitInterval`. -/
theorem fwOp_toContinuousMapOn {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0) (p : Polynomial ℝ)
    (s : unitInterval) :
    fwOp hD t (p.toContinuousMapOn unitInterval) s =
      (p.sum fun n a ↦ ∑ j : Fin (n + 1), Polynomial.monomial j.val
        (a * NormedSpace.exp ((t : ℝ) • coalescentDeathGenerator D n)
          (Fin.last n) j)).eval (s : ℝ) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    have hmap : (p₁ + p₂).toContinuousMapOn unitInterval =
        p₁.toContinuousMapOn unitInterval + p₂.toContinuousMapOn unitInterval := by
      ext x; simp [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply]
    rw [hmap, map_add, add_apply, hp₁, hp₂,
      Polynomial.sum_add_index p₁ p₂ _ (fun _ ↦ by simp) (fun n a₁ a₂ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [add_mul, map_add]),
      Polynomial.eval_add]
  | monomial n a =>
    rw [fwOp_apply]
    have hint : ∫ z : unitInterval, (Polynomial.monomial n a).toContinuousMapOn unitInterval z
        ∂(fwKernel hD t s : Measure unitInterval) = a * fwPolyMoment D t n (s : ℝ) := by
      simp [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
        integral_const_mul, integral_pow_fwKernel]
    rw [hint, fwPolyMoment_def, Finset.mul_sum]
    by_cases ha : a = 0
    · subst ha; simp
    · rw [Polynomial.sum_monomial_index a _ (by simp), Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Polynomial.eval_monomial, mul_assoc]

/-- The polynomial submodule `unitIntervalPolySubmodule` is invariant under `fwSemigroup hD t` for
every `t : ℝ≥0`. -/
theorem fwSemigroup_poly_mem {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0) {f : C(unitInterval, ℝ)}
    (hf : f ∈ unitIntervalPolySubmodule) :
    fwSemigroup hD t f ∈ unitIntervalPolySubmodule := by
  obtain ⟨p, rfl⟩ := (mem_unitIntervalPolySubmodule_iff f).mp hf
  rw [fwSemigroup_apply, mem_unitIntervalPolySubmodule_iff]
  refine ⟨p.sum fun n a ↦ ∑ j : Fin (n + 1), Polynomial.monomial j.val
    (a * NormedSpace.exp ((t : ℝ) • coalescentDeathGenerator D n) (Fin.last n) j), ?_⟩
  ext s
  rw [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
    fwOp_toContinuousMapOn hD t p s]

private def fwPolyGenTarget (D : ℝ) (p : Polynomial ℝ) : C(unitInterval, ℝ) :=
  ⟨fun s : unitInterval ↦ D * (s : ℝ) * (1 - (s : ℝ)) * p.derivative.derivative.eval (s : ℝ),
    by fun_prop⟩

private lemma tendsto_fwSemigroup_poly_diffQuotient {D : ℝ} (hD : 0 ≤ D) (p : Polynomial ℝ) :
    Tendsto
      (fun t : ℝ ↦ (1 / t) •
        ((fwSemigroup hD).toStronglyContinuousSemigroup.realOperator t
          (p.toContinuousMapOn unitInterval) - p.toContinuousMapOn unitInterval))
      (𝓝[>] (0 : ℝ)) (𝓝 (fwPolyGenTarget D p)) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    have hmap : (p₁ + p₂).toContinuousMapOn unitInterval =
        p₁.toContinuousMapOn unitInterval + p₂.toContinuousMapOn unitInterval := by
      ext x; simp [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply]
    have htarg : fwPolyGenTarget D (p₁ + p₂) = fwPolyGenTarget D p₁ + fwPolyGenTarget D p₂ := by
      ext s; simp only [fwPolyGenTarget, ContinuousMap.coe_mk, add_apply,
        Polynomial.derivative_add, Polynomial.eval_add]; ring
    rw [hmap, htarg]
    exact (ih₁.add ih₂).congr fun t ↦ by rw [map_add, add_sub_add_comm, smul_add]
  | monomial n a =>
    let monoVec (j : Fin (n + 1)) : C(unitInterval, ℝ) :=
      (Polynomial.monomial j.val (1 : ℝ)).toContinuousMapOn unitInterval
    have hlim_sum : Tendsto
        (fun t : ℝ ↦ ∑ j : Fin (n + 1),
          (a * (t⁻¹ * (NormedSpace.exp (t • coalescentDeathGenerator D n) (Fin.last n) j -
            NormedSpace.exp ((0 : ℝ) • coalescentDeathGenerator D n) (Fin.last n) j))) • monoVec j)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑ j : Fin (n + 1),
          (a * coalescentDeathGenerator D n (Fin.last n) j) • monoVec j)) := by
      refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      have hd : HasDerivAt (fun t : ℝ ↦
          NormedSpace.exp (t • coalescentDeathGenerator D n) (Fin.last n) j)
          (coalescentDeathGenerator D n (Fin.last n) j) 0 := by
        simpa using Matrix.hasDerivAt_exp_smul_apply
          (coalescentDeathGenerator D n) (Fin.last n) j (0 : ℝ)
      have hslope : Tendsto
          (fun t : ℝ ↦ t⁻¹ * (NormedSpace.exp (t • coalescentDeathGenerator D n) (Fin.last n) j -
            NormedSpace.exp ((0 : ℝ) • coalescentDeathGenerator D n) (Fin.last n) j))
          (𝓝[≠] (0 : ℝ)) (𝓝 (coalescentDeathGenerator D n (Fin.last n) j)) := by
        simpa [zero_add, smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd
      have hslope_pos := hslope.mono_left (nhdsWithin_mono 0 fun x hx ↦ (Set.mem_Ioi.mp hx).ne')
      exact (tendsto_const_nhds.mul hslope_pos).smul_const (monoVec j)
    have hsum_eq_target :
        (∑ j : Fin (n + 1), (a * coalescentDeathGenerator D n (Fin.last n) j) • monoVec j) =
          fwPolyGenTarget D (Polynomial.monomial n a) := by
      ext s
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        monoVec, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
        Polynomial.eval_monomial, one_mul, fwPolyGenTarget, ContinuousMap.coe_mk]
      have hrearr :
          ∑ j : Fin (n + 1), a * coalescentDeathGenerator D n (Fin.last n) j * (s : ℝ) ^ j.val =
            a * (coalescentDeathGenerator D n *ᵥ
              (fun j : Fin (n + 1) ↦ (s : ℝ) ^ j.val)) (Fin.last n) := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [hrearr, coalescentDeathGenerator_mulVec]
      rcases n with _ | _ | m
      · simp
      · simp
      · rw [dite_eq_left (by dsimp; omega)]
        dsimp only [Fin.val_last]
        simp only [Polynomial.derivative_monomial, Nat.add_sub_cancel, Polynomial.eval_monomial]
        push_cast
        rw [show (s : ℝ) ^ (m + 1) = (s : ℝ) ^ m * (s : ℝ) from pow_succ _ _,
          show (s : ℝ) ^ (m + 2) = (s : ℝ) ^ m * (s : ℝ) ^ 2 by rw [← pow_add]]
        ring
    rw [← hsum_eq_target]
    refine hlim_sum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    ext s
    have ht_coe : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.le
    have hrealOp : (fwSemigroup hD).toStronglyContinuousSemigroup.realOperator t
        ((Polynomial.monomial n a).toContinuousMapOn unitInterval) s =
        a * ∑ j : Fin (n + 1),
          NormedSpace.exp (t • coalescentDeathGenerator D n) (Fin.last n) j * (s : ℝ) ^ j.val := by
      rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
      change fwOp hD t.toNNReal ((Polynomial.monomial n a).toContinuousMapOn unitInterval) s = _
      rw [fwOp_apply]
      have hint : ∫ z : unitInterval, (Polynomial.monomial n a).toContinuousMapOn unitInterval z
          ∂(fwKernel hD t.toNNReal s : Measure unitInterval) =
          a * fwPolyMoment D t.toNNReal n (s : ℝ) := by
        simp [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
          integral_const_mul, integral_pow_fwKernel]
      rw [hint, fwPolyMoment_def, ht_coe]
    have h0 : ((Polynomial.monomial n a).toContinuousMapOn unitInterval) s =
        a * ∑ j : Fin (n + 1), NormedSpace.exp ((0 : ℝ) • coalescentDeathGenerator D n)
          (Fin.last n) j * (s : ℝ) ^ j.val := by
      simp [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply, Matrix.one_apply]
    rw [smul_apply, sub_apply, hrealOp, h0, smul_eq_mul, one_div]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      monoVec, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
      Polynomial.eval_monomial, one_mul]
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Every polynomial observable `p.toContinuousMapOn unitInterval` lies in the generator domain of
`fwSemigroup hD`. -/
theorem poly_mem_domain_fwSemigroup {D : ℝ} (hD : 0 ≤ D) (p : Polynomial ℝ) :
    p.toContinuousMapOn unitInterval ∈
      (fwSemigroup hD).toStronglyContinuousSemigroup.generator.domain := by
  rw [(fwSemigroup hD).toStronglyContinuousSemigroup.generator_domain,
    (fwSemigroup hD).toStronglyContinuousSemigroup.mem_domain_iff_tendsto]
  exact ⟨fwPolyGenTarget D p, tendsto_fwSemigroup_poly_diffQuotient hD p⟩

/-- `unitIntervalPolySubmodule` is contained in the generator domain of `fwSemigroup hD`. -/
theorem unitIntervalPolySubmodule_le_domain {D : ℝ} (hD : 0 ≤ D) :
    unitIntervalPolySubmodule ≤ (fwSemigroup hD).toStronglyContinuousSemigroup.domain := by
  intro f hf
  obtain ⟨p, rfl⟩ := (mem_unitIntervalPolySubmodule_iff f).mp hf
  rw [← (fwSemigroup hD).toStronglyContinuousSemigroup.generator_domain]
  exact poly_mem_domain_fwSemigroup hD p

/-- **Explicit generator of `fwSemigroup` on polynomials**: for every `p : Polynomial ℝ` and
`s : unitInterval`, the generator of `fwSemigroup hD` evaluates to
`D * s * (1 - s) * p.derivative.derivative.eval s`. -/
theorem generator_fwSemigroup_poly {D : ℝ} (hD : 0 ≤ D) (p : Polynomial ℝ) (s : unitInterval) :
    (fwSemigroup hD).toStronglyContinuousSemigroup.generator
        ⟨p.toContinuousMapOn unitInterval, poly_mem_domain_fwSemigroup hD p⟩ s =
      D * (s : ℝ) * (1 - (s : ℝ)) * p.derivative.derivative.eval (s : ℝ) := by
  let S := (fwSemigroup hD).toStronglyContinuousSemigroup
  have hdom : p.toContinuousMapOn unitInterval ∈ S.domain := by
    rw [← S.generator_domain]; exact poly_mem_domain_fwSemigroup hD p
  exact congrArg (· s) (S.generator_eq_of_tendsto hdom (tendsto_fwSemigroup_poly_diffQuotient hD p))

/-- **Watanabe's polynomial core theorem for the Fisher–Wright semigroup**: the submodule
`unitIntervalPolySubmodule` of polynomial observables on `[0, 1]` is an operator core for the
infinitesimal generator of `fwSemigroup hD`. -/
theorem hasCore_fwSemigroup_poly {D : ℝ} (hD : 0 ≤ D) :
    (fwSemigroup hD).toStronglyContinuousSemigroup.generator.HasCore
      unitIntervalPolySubmodule :=
  (fwSemigroup hD).toStronglyContinuousSemigroup.hasCore_generator_of_dense_invariant
    (unitIntervalPolySubmodule_le_domain hD) dense_unitIntervalPolySubmodule
    (fun t _ hf ↦ fwSemigroup_poly_mem hD t hf)

private noncomputable def polyAntideriv (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ p.support, Polynomial.monomial (i + 1) (p.coeff i / ((i + 1 : ℕ) : ℝ))

private lemma polyAntideriv_eval_zero (p : Polynomial ℝ) : (polyAntideriv p).eval 0 = 0 := by
  simp [polyAntideriv, Polynomial.eval_finsetSum]

private lemma derivative_polyAntideriv (p : Polynomial ℝ) :
    (polyAntideriv p).derivative = p := by
  unfold polyAntideriv; rw [map_sum]
  have hterm : ∀ i ∈ p.support,
      (Polynomial.monomial (i + 1) (p.coeff i / ((i + 1 : ℕ) : ℝ))).derivative =
        Polynomial.monomial i (p.coeff i) := fun i _ ↦ by
    rw [Polynomial.derivative_monomial]; simp only [Nat.add_sub_cancel]
    exact congrArg _ (div_mul_cancel₀ (p.coeff i) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)))
  rw [Finset.sum_congr rfl hterm]; exact p.as_sum_support.symm

private lemma exists_mem_domain_and_generator_eq_of_contDiff_two {D : ℝ} (hD : 0 ≤ D)
    {f : C(unitInterval, ℝ)} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hfg : ∀ s : unitInterval, f s = g (s : ℝ)) :
    ∃ hf : f ∈ (fwSemigroup hD).toStronglyContinuousSemigroup.generator.domain,
      ∀ s : unitInterval,
        (fwSemigroup hD).toStronglyContinuousSemigroup.generator ⟨f, hf⟩ s =
          D * (s : ℝ) * (1 - (s : ℝ)) * deriv (deriv g) (s : ℝ) := by
  have hg2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) g := by norm_num; exact hg
  have hg_diff : Differentiable ℝ g := (contDiff_succ_iff_deriv.mp hg2).1
  have hg1 : ContDiff ℝ ((0 : WithTop ℕ∞) + 1) (deriv g) := by
    simpa using (contDiff_succ_iff_deriv.mp hg2).2.2
  have hg1_diff : Differentiable ℝ (deriv g) := (contDiff_succ_iff_deriv.mp hg1).1
  have hg2_cont : Continuous (deriv (deriv g)) :=
    (contDiff_succ_iff_deriv.mp hg1).2.2.continuous
  let g2 : C(unitInterval, ℝ) :=
    ⟨fun s : unitInterval ↦ deriv (deriv g) (s : ℝ), hg2_cont.comp continuous_subtypeVal⟩
  have hg2_mem : g2 ∈ (polynomialFunctions unitInterval).topologicalClosure := by
    rw [polynomialFunctions.topologicalClosure unitInterval]; trivial
  rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, polynomialFunctions_coe,
    mem_closure_iff_seq_limit] at hg2_mem
  obtain ⟨qMap, hq_mem, hq_tend⟩ := hg2_mem
  choose q hq using hq_mem
  let p₁ : ℕ → Polynomial ℝ := fun k ↦ Polynomial.C (deriv g 0) + polyAntideriv (q k)
  let p : ℕ → Polynomial ℝ := fun k ↦ Polynomial.C (g 0) + polyAntideriv (p₁ k)
  have hp₁_deriv (k : ℕ) : (p₁ k).derivative = q k := by simp [p₁, derivative_polyAntideriv]
  have hp_deriv (k : ℕ) : (p k).derivative = p₁ k := by simp [p, derivative_polyAntideriv]
  have hp_deriv2 (k : ℕ) : (p k).derivative.derivative = q k := by rw [hp_deriv, hp₁_deriv]
  have hp₁_zero (k : ℕ) : (p₁ k).eval 0 = deriv g 0 := by simp [p₁, polyAntideriv_eval_zero]
  have hp_zero (k : ℕ) : (p k).eval 0 = g 0 := by simp [p, polyAntideriv_eval_zero]
  let ε : ℕ → ℝ := fun k ↦ ‖qMap k - g2‖
  have hε_tend : Tendsto ε atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hq_tend
  have hq_bound (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      ‖(q k).eval x - deriv (deriv g) x‖ ≤ ε k := by
    let sx : unitInterval := ⟨x, hx⟩
    have hqx : (q k).eval x = qMap k sx := by
      have := congrArg (· sx) (hq k)
      simpa [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply, sx] using this
    rw [hqx]; exact (qMap k - g2).norm_coe_le_norm sx
  have hp₁_bound (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      ‖(p₁ k).eval x - deriv g x‖ ≤ ε k := by
    let φ₁ : ℝ → ℝ := fun y ↦ (p₁ k).eval y - deriv g y
    have hdiff : ∀ y ∈ Set.Icc (0 : ℝ) x, DifferentiableAt ℝ φ₁ y := fun y _ ↦
      ((p₁ k).differentiableAt).sub (hg1_diff y)
    have hdb : ∀ y ∈ Set.Icc (0 : ℝ) x, ‖deriv φ₁ y‖ ≤ ε k := fun y hy ↦ by
      have h1 : HasDerivAt (fun z ↦ (p₁ k).eval z) ((q k).eval y) y := by
        rw [← hp₁_deriv k]; exact (p₁ k).hasDerivAt y
      have hd : HasDerivAt φ₁ ((q k).eval y - deriv (deriv g) y) y := h1.sub (hg1_diff y).hasDerivAt
      rw [hd.deriv]; exact hq_bound k ⟨hy.1, hy.2.trans hx.2⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hdb (convex_Icc 0 x)
      ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩
    have h0 : φ₁ 0 = 0 := by simp [φ₁, hp₁_zero]
    rw [h0, sub_zero, sub_zero, Real.norm_of_nonneg hx.1] at hmvt
    exact hmvt.trans (mul_le_of_le_one_right (norm_nonneg _) hx.2)
  have hp_bound (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      ‖(p k).eval x - g x‖ ≤ ε k := by
    let φ₀ : ℝ → ℝ := fun y ↦ (p k).eval y - g y
    have hdiff : ∀ y ∈ Set.Icc (0 : ℝ) x, DifferentiableAt ℝ φ₀ y := fun y _ ↦
      ((p k).differentiableAt).sub (hg_diff y)
    have hdb : ∀ y ∈ Set.Icc (0 : ℝ) x, ‖deriv φ₀ y‖ ≤ ε k := fun y hy ↦ by
      have h1 : HasDerivAt (fun z ↦ (p k).eval z) ((p₁ k).eval y) y := by
        rw [← hp_deriv k]; exact (p k).hasDerivAt y
      have hd : HasDerivAt φ₀ ((p₁ k).eval y - deriv g y) y := h1.sub (hg_diff y).hasDerivAt
      rw [hd.deriv]; exact hp₁_bound k ⟨hy.1, hy.2.trans hx.2⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hdb (convex_Icc 0 x)
      ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩
    have h0 : φ₀ 0 = 0 := by simp [φ₀, hp_zero]
    rw [h0, sub_zero, sub_zero, Real.norm_of_nonneg hx.1] at hmvt
    exact hmvt.trans (mul_le_of_le_one_right (norm_nonneg _) hx.2)
  let S := (fwSemigroup hD).toStronglyContinuousSemigroup
  let u : ℕ → C(unitInterval, ℝ) := fun k ↦ (p k).toContinuousMapOn unitInterval
  let target : C(unitInterval, ℝ) :=
    ⟨fun s : unitInterval ↦ D * (s : ℝ) * (1 - (s : ℝ)) * deriv (deriv g) (s : ℝ),
      ((continuous_const.mul continuous_subtypeVal).mul
        (continuous_const.sub continuous_subtypeVal)).mul (hg2_cont.comp continuous_subtypeVal)⟩
  have hu_tend : Tendsto u atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε_tend
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (Filter.Eventually.of_forall fun k ↦ ?_)
    refine (ContinuousMap.norm_le _ (norm_nonneg (qMap k - g2))).mpr fun s ↦ ?_
    simpa [u, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply, hfg s] using
      hp_bound k s.property
  have hAu_tend : Tendsto
      (fun k ↦ S.generator ⟨u k, poly_mem_domain_fwSemigroup hD (p k)⟩) atTop (𝓝 target) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hε_tend.const_mul D)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (Filter.Eventually.of_forall fun k ↦ ?_)
    refine (ContinuousMap.norm_le _ (mul_nonneg hD (norm_nonneg _))).mpr fun s ↦ ?_
    rw [sub_apply, generator_fwSemigroup_poly hD (p k) s, hp_deriv2]
    change ‖D * (s : ℝ) * (1 - (s : ℝ)) * (q k).eval (s : ℝ) -
      D * (s : ℝ) * (1 - (s : ℝ)) * deriv (deriv g) (s : ℝ)‖ ≤ D * ε k
    rw [← mul_sub, norm_mul]
    have hcoeff : ‖D * (s : ℝ) * (1 - (s : ℝ))‖ ≤ D := by
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hD s.property.1)
        (sub_nonneg.mpr s.property.2)), mul_assoc]
      exact mul_le_of_le_one_right hD (by nlinarith [s.property.1, s.property.2])
    exact mul_le_mul hcoeff (hq_bound k s.property) (norm_nonneg _) hD
  obtain ⟨hf_dom, hf_eq⟩ := LinearPMap.IsClosed.mem_domain_of_tendsto S.isClosed_generator
    (fun k ↦ poly_mem_domain_fwSemigroup hD (p k)) hu_tend hAu_tend
  exact ⟨hf_dom, fun s ↦ congrArg (· s) hf_eq⟩

/-- Every `f : C(unitInterval, ℝ)` agreeing on `[0, 1]` with a `C^2` function `g : ℝ → ℝ` lies in
the generator domain of `fwSemigroup hD`. -/
theorem mem_domain_fwSemigroup_of_contDiff_two {D : ℝ} (hD : 0 ≤ D) {f : C(unitInterval, ℝ)}
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hfg : ∀ s : unitInterval, f s = g (s : ℝ)) :
    f ∈ (fwSemigroup hD).toStronglyContinuousSemigroup.generator.domain :=
  (exists_mem_domain_and_generator_eq_of_contDiff_two hD hg hfg).1

/-- **Explicit Fisher–Wright generator on $C^2$ observables**: if `f : C(unitInterval, ℝ)` agrees
on `[0, 1]` with `g : ℝ → ℝ` satisfying `ContDiff ℝ 2 g`, then the generator of `fwSemigroup hD`
at `f` evaluates to `s ↦ D * s * (1 - s) * deriv (deriv g) s`. -/
theorem generator_fwSemigroup_of_contDiff_two {D : ℝ} (hD : 0 ≤ D) {f : C(unitInterval, ℝ)}
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hfg : ∀ s : unitInterval, f s = g (s : ℝ))
    (s : unitInterval) :
    (fwSemigroup hD).toStronglyContinuousSemigroup.generator
        ⟨f, mem_domain_fwSemigroup_of_contDiff_two hD hg hfg⟩ s =
      D * (s : ℝ) * (1 - (s : ℝ)) * deriv (deriv g) (s : ℝ) :=
  (exists_mem_domain_and_generator_eq_of_contDiff_two hD hg hfg).2 s

/-- Every `f : C(unitInterval, ℝ)` agreeing on `[0, 1]` with a `C^3` function `g : ℝ → ℝ` lies in
the generator domain of `fwSemigroup hD`. -/
theorem mem_domain_fwSemigroup_of_contDiff_three {D : ℝ} (hD : 0 ≤ D) {f : C(unitInterval, ℝ)}
    {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (hfg : ∀ s : unitInterval, f s = g (s : ℝ)) :
    f ∈ (fwSemigroup hD).toStronglyContinuousSemigroup.generator.domain :=
  mem_domain_fwSemigroup_of_contDiff_two hD (hg.of_le (by norm_num)) hfg

/-- **Explicit Fisher–Wright generator on $C^3$ observables**: if `f : C(unitInterval, ℝ)` agrees
on `[0, 1]` with `g : ℝ → ℝ` satisfying `ContDiff ℝ 3 g`, then the generator of `fwSemigroup hD`
at `f` evaluates to `s ↦ D * s * (1 - s) * deriv (deriv g) s`. -/
theorem generator_fwSemigroup_of_contDiff_three {D : ℝ} (hD : 0 ≤ D) {f : C(unitInterval, ℝ)}
    {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (hfg : ∀ s : unitInterval, f s = g (s : ℝ))
    (s : unitInterval) :
    (fwSemigroup hD).toStronglyContinuousSemigroup.generator
        ⟨f, mem_domain_fwSemigroup_of_contDiff_three hD hg hfg⟩ s =
      D * (s : ℝ) * (1 - (s : ℝ)) * deriv (deriv g) (s : ℝ) :=
  generator_fwSemigroup_of_contDiff_two hD (hg.of_le (by norm_num)) hfg s

/-! ### 3. Parameter-separation and negative-rate sharpness witnesses -/

/-- Parameter identifiability of `fwKernel` at positive time and strictly interior initial state:
distinct diffusion rates `D₁ ≠ D₂` produce distinct transition probability laws. -/
theorem fwKernel_ne_of_param_ne {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hne : D₁ ≠ D₂)
    {t : ℝ≥0} (ht : 0 < t) {s : unitInterval} (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) :
    fwKernel hD₁ t s ≠ fwKernel hD₂ t s := by
  intro heq
  have hm2 : ∫ x, (x : ℝ) ^ 2 ∂(fwKernel hD₁ t s : Measure unitInterval) =
      ∫ x, (x : ℝ) ^ 2 ∂(fwKernel hD₂ t s : Measure unitInterval) := by rw [heq]
  rw [integral_pow_fwKernel, integral_pow_fwKernel, fwPolyMoment_deg_two,
    fwPolyMoment_deg_two] at hm2
  have hs_prod_ne : (s : ℝ) * (1 - (s : ℝ)) ≠ 0 := mul_ne_zero hs0.ne' (sub_pos.mpr hs1).ne'
  have hexp_eq : Real.exp (-2 * D₁ * (t : ℝ)) = Real.exp (-2 * D₂ * (t : ℝ)) :=
    mul_left_cancel₀ hs_prod_ne (by linarith)
  have harg := Real.exp_injective hexp_eq
  have ht_pos : (0 : ℝ) < (t : ℝ) := ht
  exact hne (by nlinarith)

/-- Concrete parameter-separation witness: at `t = 1` and `s = 1 / 2`, the `D = 0` and `D = 1`
Fisher–Wright transition laws are distinct probability measures on `unitInterval`. -/
theorem fwKernel_ne_of_param_ne_witness :
    fwKernel (le_refl (0 : ℝ)) 1 ⟨1 / 2, by norm_num⟩ ≠
      fwKernel zero_le_one 1 ⟨1 / 2, by norm_num⟩ :=
  fwKernel_ne_of_param_ne (le_refl 0) zero_le_one zero_ne_one zero_lt_one
    (by norm_num) (by norm_num)

/-- Negative-rate sharpness witness for the standard Moran chain: for every `D < 0` and `2 ≤ M`,
`stdMoranGenerator D M` is not a Markov generator. -/
theorem not_isMarkovGenerator_stdMoranGenerator_neg {D : ℝ} (hD : D < 0) {M : ℕ}
    (hM : 2 ≤ M) : ¬ (stdMoranGenerator D M).IsMarkovGenerator := by
  intro hgen
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff] at hgen
  let k : Fin (M + 1) := ⟨1, by omega⟩
  let l : Fin (M + 1) := ⟨2, by omega⟩
  have hkl : k ≠ l := fun h ↦ by have := congrArg Fin.val h; dsimp [k, l] at this; omega
  have hnonneg := hgen.1 k l hkl
  have heval : stdMoranGenerator D M k l = D * ((M : ℝ) - 1) := by
    rw [stdMoranGenerator_apply, ite_eq_left (by simp [k, l])]; simp [k]
  have hM1 : (1 : ℝ) ≤ (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  nlinarith

end FellerSemigroupAndCore

end ProbabilityTheory
