module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.ChannelCapacity.DeletionChannel.PatternCount
public import Mathlib.Analysis.Subadditive
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.InformationTheory.ChannelCapacity.Converse
import PaperLib.InformationTheory.Entropy.Conditional
import Mathlib.Tactic.FinCases
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Deletion Channel: Operational Model, Uniform Output Entropy, and Asymptotic Capacity

This module develops the probabilistic $n$-block deletion channel and establishes the existence of
its asymptotic per-symbol capacity:

1. **Binomial laws and binary/binomial entropies (`PaperLib.InformationTheory.binomialPMF`,
   `PaperLib.InformationTheory.binEntropyBase2`,
   `PaperLib.InformationTheory.binomialEntropyBase2`)**: constructs the binomial distribution on
   `Fin (n + 1)` with its measure bridge to `ProbabilityTheory.binomial`, and defines base-$2$
   binary entropy $h_2(p)$ and binomial entropy $H_{\mathrm{Bin}}(n, p)$.
2. **Operational deletion channel (`PaperLib.InformationTheory.wordDeletionChannel`)**: models
   i.i.d.\ symbol deletion with parameter $d \in [0, 1]$ via Bernoulli deletion masks
   `deletionBernoulliPMF` and `wordDeletionMaskPMF`, pushing forward along `deleteMask`.
3. **Pattern-count factorization and uniform output entropy**: proves the transition formula
   $W_{n,d}(y \mid x) = N_n(x, y) d^{n - |y|}(1 - d)^{|y|}$, establishes the binomial output-length
   marginal $\mathrm{Bin}(n, 1 - d)$, computes the uniform-input output law, and derives the exact
   base-$2$ uniform output entropy
   $H_2(u_{\Sigma^n} W_{n,d}) = n(1 - d)\log_2|\Sigma| + H_{\mathrm{Bin}}(n, 1 - d)$.
4. **Product-channel subadditivity and Fekete limit**: defines the independent product channel
   `PaperLib.InformationTheory.channelProd`, proves mutual-information and capacity subadditivity,
   deduces $C(W_{m+n, d}) \le C(W_{m, d}) + C(W_{n, d})$ via prefix-suffix splitting and
   concatenation post-processing, establishes existence of
   `PaperLib.InformationTheory.deletionAsymptoticCapacity` in $[0, \log_2|\Sigma|]$ via Fekete's
   subadditive lemma, and provides an exact benchmark at $\Sigma = \mathrm{Fin}\,2$, $n = 1$,
   $d = 1/2$.

## Main declarations

* `PaperLib.InformationTheory.binomialPMF`, `PaperLib.InformationTheory.binomialPMF_def`,
  `PaperLib.InformationTheory.binomialPMF_apply`,
  `PaperLib.InformationTheory.toReal_binomialPMF_apply`,
  `PaperLib.InformationTheory.toMeasure_map_val_binomialPMF`:
  binomial probability mass function on `Fin (n + 1)` and measure bridge.
* `PaperLib.InformationTheory.binEntropyBase2`, `PaperLib.InformationTheory.binEntropyBase2_def`,
  `PaperLib.InformationTheory.binEntropyBase2_eq_qaryEntropyBase`,
  `PaperLib.InformationTheory.binEntropyBase2_eq_logb`,
  `PaperLib.InformationTheory.binEntropyBase2_zero`,
  `PaperLib.InformationTheory.binEntropyBase2_one`,
  `PaperLib.InformationTheory.binEntropyBase2_one_sub`,
  `PaperLib.InformationTheory.binEntropyBase2_nonneg`,
  `PaperLib.InformationTheory.binEntropyBase2_pos`,
  `PaperLib.InformationTheory.binEntropyBase2_le_one`:
  base-$2$ binary entropy.
* `PaperLib.InformationTheory.binomialEntropyBase2`,
  `PaperLib.InformationTheory.binomialEntropyBase2_def`,
  `PaperLib.InformationTheory.binomialEntropyBase2_eq_sum_logb`,
  `PaperLib.InformationTheory.binomialEntropyBase2_eq_pmfEntropyBase`,
  `PaperLib.InformationTheory.binomialEntropyBase2_one_sub`,
  `PaperLib.InformationTheory.binomialEntropyBase2_nonneg`,
  `PaperLib.InformationTheory.binomialEntropyBase2_zero_left`,
  `PaperLib.InformationTheory.binomialEntropyBase2_zero_right`,
  `PaperLib.InformationTheory.binomialEntropyBase2_one_right`:
  base-$2$ binomial entropy.
* `PaperLib.InformationTheory.deletionBernoulliPMF`,
  `PaperLib.InformationTheory.deletionBernoulliPMF_def`,
  `PaperLib.InformationTheory.deletionBernoulliPMF_apply`,
  `PaperLib.InformationTheory.toReal_deletionBernoulliPMF_true`,
  `PaperLib.InformationTheory.toReal_deletionBernoulliPMF_false`,
  `PaperLib.InformationTheory.pmfEntropyBase_two_deletionBernoulliPMF`,
  `PaperLib.InformationTheory.wordDeletionMaskPMF`,
  `PaperLib.InformationTheory.wordDeletionMaskPMF_def`,
  `PaperLib.InformationTheory.wordDeletionMaskPMF_apply`,
  `PaperLib.InformationTheory.toReal_wordDeletionMaskPMF_apply`,
  `PaperLib.InformationTheory.pmfEntropyBase_two_wordDeletionMaskPMF`,
  `PaperLib.InformationTheory.wordDeletionChannel`,
  `PaperLib.InformationTheory.wordDeletionChannel_def`,
  `PaperLib.InformationTheory.wordDeletionChannel_map_eq`:
  operational deletion-mask laws and $n$-block deletion channel.
* `PaperLib.InformationTheory.wordDeletionChannel_apply`,
  `PaperLib.InformationTheory.toReal_wordDeletionChannel_apply`,
  `PaperLib.InformationTheory.wordDeletionChannel_map_length`,
  `PaperLib.InformationTheory.channelOutputPMF_uniformFintype_wordDeletionChannel_apply`,
  `PaperLib.InformationTheory.pmfEntropyBase_two_channelOutputPMF_uniform_wordDeletionChannel`:
  pattern-count transition formula, binomial length marginal, and uniform output entropy.
* `PaperLib.InformationTheory.channelProd`, `PaperLib.InformationTheory.channelProd_def`,
  `PaperLib.InformationTheory.channelProd_apply`,
  `PaperLib.InformationTheory.pmfShannonEntropyReal_prod`,
  `PaperLib.InformationTheory.channelMutualInfo_channelProd_le`,
  `PaperLib.InformationTheory.infoCapacity_channelProd_le`,
  `PaperLib.InformationTheory.infoCapacity_wordDeletionChannel_add_le`,
  `PaperLib.InformationTheory.subadditive_infoCapacity_wordDeletionChannel`,
  `PaperLib.InformationTheory.deletionPerSymbolCapacity`,
  `PaperLib.InformationTheory.deletionAsymptoticCapacity`,
  `PaperLib.InformationTheory.tendsto_deletionPerSymbolCapacity`,
  `PaperLib.InformationTheory.deletionAsymptoticCapacity_le_deletionPerSymbolCapacity`,
  `PaperLib.InformationTheory.deletionPerSymbolCapacity_nonneg`,
  `PaperLib.InformationTheory.deletionPerSymbolCapacity_le_logb_card`,
  `PaperLib.InformationTheory.deletionAsymptoticCapacity_nonneg`,
  `PaperLib.InformationTheory.deletionAsymptoticCapacity_le_logb_card`,
  `PaperLib.InformationTheory.infoCapacity_wordDeletionChannel_one_fin_two`,
  `PaperLib.InformationTheory.wordDeletionChannel_fin_two_one_half_capacity`,
  `PaperLib.InformationTheory.exists_wordDeletionChannel_capacity_pos_lt`:
  product-channel subadditivity, Fekete limit, and binary single-use benchmark.

## References

* Imre Csiszár and János Körner, *Information Theory: Coding Theorems for Discrete Memoryless
  Systems*, Cambridge University Press, 2011, ISBN `978-0-521-19681-9`, Zbl `1256.94002`.
* Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory*, Wiley, 2006,
  ISBN `978-0-471-24195-9`, Zbl `1140.94001`.
* R. L. Dobrushin, "The Shannon's theorems for channels with synchronization errors",
  *Problems of Information Transmission*, 1967, Zbl `0272.94010`.
* Michael Mitzenmacher, "A survey of results for deletion channels and related synchronization
  channels", *Probability Surveys*, 2009, `doi:10.1214/08-ps141`.
* Hassan Tavakoli, Thinh Nguyen, Bella Bose, *Combinatorial Capacity Bounds for the $q$-ary
  Deletion Channel*, arXiv:2607.19559 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set _root_.InformationTheory

namespace PaperLib.InformationTheory

/-! ### 1. Binomial PMF, base-2 binary entropy, and base-2 binomial entropy -/

section BinomialAndEntropy

private lemma sum_binom_weights (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) = 1 := by
  have h := (add_pow p (1 - p) n).symm
  rw [add_sub_cancel, one_pow] at h
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h
  ring

private lemma binom_weight_nonneg (n k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
    (pow_nonneg (sub_nonneg.mpr hp1) _)

/-- Binomial probability mass function $\mathrm{Bin}(n, p)$ on `Fin (n + 1)` for `p ∈ [0, 1]`. -/
def binomialPMF (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin (n + 1)) :=
  PMF.ofFintype
    (fun k : Fin (n + 1) ↦
      ENNReal.ofReal ((n.choose k.val : ℝ) * p ^ k.val * (1 - p) ^ (n - k.val)))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ binom_weight_nonneg n k.val hp0 hp1,
        Fin.sum_univ_eq_sum_range (fun k ↦ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) (n + 1),
        sum_binom_weights, ENNReal.ofReal_one])

/-- Definitional unfolding of `binomialPMF`. -/
lemma binomialPMF_def (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomialPMF n p hp0 hp1 = PMF.ofFintype
      (fun k : Fin (n + 1) ↦
        ENNReal.ofReal ((n.choose k.val : ℝ) * p ^ k.val * (1 - p) ^ (n - k.val)))
      (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ binom_weight_nonneg n k.val hp0 hp1,
          Fin.sum_univ_eq_sum_range (fun k ↦ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k))
            (n + 1),
          sum_binom_weights, ENNReal.ofReal_one]) := by
  rfl

/-- Pointwise evaluation of `binomialPMF n p hp0 hp1` at `k : Fin (n + 1)`. -/
@[simp, grind =]
theorem binomialPMF_apply (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : Fin (n + 1)) :
    binomialPMF n p hp0 hp1 k =
      ENNReal.ofReal ((n.choose k.val : ℝ) * p ^ k.val * (1 - p) ^ (n - k.val)) := by
  rfl

/-- Real-valued pointwise evaluation of `binomialPMF n p hp0 hp1`. -/
theorem toReal_binomialPMF_apply (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : Fin (n + 1)) :
    (binomialPMF n p hp0 hp1 k).toReal =
      (n.choose k.val : ℝ) * p ^ k.val * (1 - p) ^ (n - k.val) := by
  rw [binomialPMF_apply, ENNReal.toReal_ofReal (binom_weight_nonneg n k.val hp0 hp1)]

/-- Pushing `binomialPMF n p hp0 hp1` forward along `Fin.val : Fin (n + 1) → ℕ` recovers
`ProbabilityTheory.binomial n ⟨p, hp0, hp1⟩`. -/
theorem toMeasure_map_val_binomialPMF (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (binomialPMF n p hp0 hp1).toMeasure.map Fin.val =
      ProbabilityTheory.binomial n ⟨p, hp0, hp1⟩ := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k), binomial_singleton]
  by_cases hk : k < n + 1
  · have hpre : Fin.val ⁻¹' ({k} : Set ℕ) = ({⟨k, hk⟩} : Set (Fin (n + 1))) := by
      ext i
      simp [Fin.ext_iff]
    rw [hpre, (binomialPMF n p hp0 hp1).toMeasure_apply_singleton _ (measurableSet_singleton _),
      binomialPMF_apply]
  · have hpre : (Fin.val : Fin (n + 1) → ℕ) ⁻¹' ({k} : Set ℕ) = ∅ := by
      ext i
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hik
      exact hk (hik ▸ i.isLt)
    rw [hpre, measure_empty, Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- Base-$2$ binary entropy $h_2(p) = \mathrm{binEntropy}(p) / \log 2$. -/
def binEntropyBase2 (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Definitional unfolding of `binEntropyBase2`. -/
lemma binEntropyBase2_def (p : ℝ) :
    binEntropyBase2 p = Real.binEntropy p / Real.log 2 := by
  rfl

/-- `binEntropyBase2 p` coincides with `Real.qaryEntropyBase 2 p`. -/
theorem binEntropyBase2_eq_qaryEntropyBase (p : ℝ) :
    binEntropyBase2 p = Real.qaryEntropyBase 2 p := by
  simp [binEntropyBase2_def, Real.qaryEntropyBase_def, Real.qaryEntropy_two]

/-- Base-$2$ logarithmic expansion of `binEntropyBase2`:
`binEntropyBase2 p = -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p)`. -/
theorem binEntropyBase2_eq_logb (p : ℝ) :
    binEntropyBase2 p = -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) := by
  rw [binEntropyBase2_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def, Real.logb]
  ring

/-- `binEntropyBase2 0 = 0`. -/
@[simp, grind =]
theorem binEntropyBase2_zero : binEntropyBase2 0 = 0 := by
  simp [binEntropyBase2_def]

/-- `binEntropyBase2 1 = 0`. -/
@[simp, grind =]
theorem binEntropyBase2_one : binEntropyBase2 1 = 0 := by
  simp [binEntropyBase2_def]

/-- Symmetry of `binEntropyBase2`: `binEntropyBase2 (1 - p) = binEntropyBase2 p`. -/
@[simp, grind =]
theorem binEntropyBase2_one_sub (p : ℝ) : binEntropyBase2 (1 - p) = binEntropyBase2 p := by
  simp [binEntropyBase2_def]

/-- `binEntropyBase2 p` is nonnegative for `p ∈ [0, 1]`. -/
theorem binEntropyBase2_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropyBase2 p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_pos (by norm_num)).le

/-- `binEntropyBase2 p` is strictly positive for `p ∈ (0, 1)`. -/
theorem binEntropyBase2_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < binEntropyBase2 p :=
  div_pos (Real.binEntropy_pos hp0 hp1) (Real.log_pos (by norm_num))

/-- `binEntropyBase2 p ≤ 1` for every real `p`. -/
theorem binEntropyBase2_le_one (p : ℝ) : binEntropyBase2 p ≤ 1 :=
  div_le_one_of_le₀ Real.binEntropy_le_log_two (Real.log_pos (by norm_num)).le

/-- Base-$2$ binomial entropy $H_{\mathrm{Bin}}(n, p)$ of the binomial distribution with
parameters `n` and `p`. -/
def binomialEntropyBase2 (n : ℕ) (p : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1),
    Real.negMulLog ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k))) / Real.log 2

/-- Definitional unfolding of `binomialEntropyBase2`. -/
lemma binomialEntropyBase2_def (n : ℕ) (p : ℝ) :
    binomialEntropyBase2 n p =
      (∑ k ∈ Finset.range (n + 1),
        Real.negMulLog ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k))) / Real.log 2 := by
  rfl

/-- Base-$2$ logarithmic sum formula for `binomialEntropyBase2`. -/
theorem binomialEntropyBase2_eq_sum_logb (n : ℕ) (p : ℝ) :
    binomialEntropyBase2 n p =
      -∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) *
          Real.logb 2 ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
  rw [binomialEntropyBase2_def, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.negMulLog_def, Real.logb]
  ring

/-- `pmfEntropyBase 2 (binomialPMF n p hp0 hp1)` equals `binomialEntropyBase2 n p`. -/
theorem binomialEntropyBase2_eq_pmfEntropyBase (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    pmfEntropyBase 2 (binomialPMF n p hp0 hp1) = binomialEntropyBase2 n p := by
  rw [pmfEntropyBase_def, Nat.cast_ofNat, binomialEntropyBase2_def]
  congr 1
  simp_rw [toReal_binomialPMF_apply]
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ Real.negMulLog ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k))) (n + 1)

/-- Symmetry of `binomialEntropyBase2`: `binomialEntropyBase2 n (1 - p) = binomialEntropyBase2 n p`.
-/
theorem binomialEntropyBase2_one_sub (n : ℕ) (p : ℝ) :
    binomialEntropyBase2 n (1 - p) = binomialEntropyBase2 n p := by
  rw [binomialEntropyBase2_def, binomialEntropyBase2_def]
  congr 1
  rw [← Finset.sum_range_reflect
    (fun k ↦ Real.negMulLog ((n.choose k : ℝ) * (1 - p) ^ k * (1 - (1 - p)) ^ (n - k))) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : n + 1 - 1 - k = n - k := by omega
  have h2 : n - (n - k) = k := Nat.sub_sub_self hkn
  rw [h1, Nat.choose_symm hkn, h2, sub_sub_cancel]
  congr 1
  ring

/-- `binomialEntropyBase2 n p` is nonnegative for `p ∈ [0, 1]`. -/
theorem binomialEntropyBase2_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomialEntropyBase2 n p := by
  rw [← binomialEntropyBase2_eq_pmfEntropyBase n p hp0 hp1]
  exact pmfEntropyBase_nonneg 2 _

/-- At `n = 0`, `binomialEntropyBase2 0 p = 0`. -/
@[simp]
theorem binomialEntropyBase2_zero_left (p : ℝ) : binomialEntropyBase2 0 p = 0 := by
  simp [binomialEntropyBase2_def]

/-- At `p = 0`, `binomialEntropyBase2 n 0 = 0`. -/
@[simp]
theorem binomialEntropyBase2_zero_right (n : ℕ) : binomialEntropyBase2 n 0 = 0 := by
  rw [binomialEntropyBase2_def, Finset.sum_eq_zero, zero_div]
  intro k _
  cases k with
  | zero => simp
  | succ k => simp

/-- At `p = 1`, `binomialEntropyBase2 n 1 = 0`. -/
@[simp]
theorem binomialEntropyBase2_one_right (n : ℕ) : binomialEntropyBase2 n 1 = 0 := by
  rw [← binomialEntropyBase2_one_sub n 1, sub_self, binomialEntropyBase2_zero_right]

end BinomialAndEntropy

/-! ### 2. Operational deletion channel -/

section OperationalChannel

/-- Bernoulli deletion probability mass function on `Bool`, assigning probability `d` to `true`
(deleted) and `1 - d` to `false` (retained). -/
def deletionBernoulliPMF (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then d else 1 - d)) (by
    rw [Fintype.sum_bool]
    simp [← ENNReal.ofReal_add, hd0, sub_nonneg.mpr hd1])

/-- Definitional unfolding of `deletionBernoulliPMF`. -/
lemma deletionBernoulliPMF_def (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    deletionBernoulliPMF d hd0 hd1 =
      PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then d else 1 - d)) (by
        rw [Fintype.sum_bool]
        simp [← ENNReal.ofReal_add, hd0, sub_nonneg.mpr hd1]) := by
  rfl

/-- Pointwise evaluation of `deletionBernoulliPMF`. -/
@[simp, grind =]
theorem deletionBernoulliPMF_apply (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (b : Bool) :
    deletionBernoulliPMF d hd0 hd1 b = ENNReal.ofReal (if b then d else 1 - d) := by
  rfl

/-- Real-valued probability of deletion (`true`) under `deletionBernoulliPMF`. -/
theorem toReal_deletionBernoulliPMF_true (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    (deletionBernoulliPMF d hd0 hd1 true).toReal = d := by
  simp [hd0]

/-- Real-valued probability of retention (`false`) under `deletionBernoulliPMF`. -/
theorem toReal_deletionBernoulliPMF_false (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    (deletionBernoulliPMF d hd0 hd1 false).toReal = 1 - d := by
  simp [sub_nonneg.mpr hd1]

/-- Base-$2$ Shannon entropy of `deletionBernoulliPMF d hd0 hd1` equals `binEntropyBase2 d`. -/
theorem pmfEntropyBase_two_deletionBernoulliPMF (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    pmfEntropyBase 2 (deletionBernoulliPMF d hd0 hd1) = binEntropyBase2 d := by
  rw [pmfEntropyBase_def, Fintype.sum_bool, toReal_deletionBernoulliPMF_true,
    toReal_deletionBernoulliPMF_false, Nat.cast_ofNat, binEntropyBase2_def,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- Independent `n`-fold Boolean deletion-mask probability mass function on `Fin n → Bool`. -/
def wordDeletionMaskPMF (n : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) : PMF (Fin n → Bool) :=
  PMF.pi fun _ ↦ deletionBernoulliPMF d hd0 hd1

/-- Definitional unfolding of `wordDeletionMaskPMF`. -/
lemma wordDeletionMaskPMF_def (n : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    wordDeletionMaskPMF n d hd0 hd1 = PMF.pi fun _ ↦ deletionBernoulliPMF d hd0 hd1 := by
  rfl

/-- Pointwise evaluation of `wordDeletionMaskPMF`. -/
@[simp, grind =]
theorem wordDeletionMaskPMF_apply (n : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (D : Fin n → Bool) :
    wordDeletionMaskPMF n d hd0 hd1 D = ∏ i : Fin n, deletionBernoulliPMF d hd0 hd1 (D i) := by
  rfl

/-- Real-valued pointwise evaluation of `wordDeletionMaskPMF`. -/
theorem toReal_wordDeletionMaskPMF_apply (n : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (D : Fin n → Bool) :
    (wordDeletionMaskPMF n d hd0 hd1 D).toReal = ∏ i : Fin n, if D i then d else 1 - d := by
  rw [wordDeletionMaskPMF_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases D i
  · exact toReal_deletionBernoulliPMF_false d hd0 hd1
  · exact toReal_deletionBernoulliPMF_true d hd0 hd1

private lemma toReal_wordDeletionMaskPMF_eq_pow (n : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (D : Fin n → Bool) :
    (wordDeletionMaskPMF n d hd0 hd1 D).toReal =
      d ^ (Finset.univ.filter fun i : Fin n ↦ D i = true).card *
        (1 - d) ^ (n - (Finset.univ.filter fun i : Fin n ↦ D i = true).card) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ D i = true
  rw [toReal_wordDeletionMaskPMF_apply,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ D i = true)
      (fun i : Fin n ↦ if D i then d else 1 - d)]
  have h1 : (∏ i ∈ S, if D i then d else 1 - d) = d ^ S.card := by
    calc (∏ i ∈ S, if D i then d else 1 - d)
        = ∏ _i ∈ S, d := Finset.prod_congr rfl fun i hi ↦ by
            simp [(Finset.mem_filter.mp hi).2]
      _ = d ^ S.card := Finset.prod_const d
  have hcompl : (Finset.univ.filter fun i : Fin n ↦ ¬(D i = true)) = Sᶜ := by
    ext i
    simp [S]
  have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬(D i = true)),
      if D i then d else 1 - d) = (1 - d) ^ (n - S.card) := by
    calc (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬(D i = true)),
            if D i then d else 1 - d)
        = ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬(D i = true)), (1 - d) :=
            Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      _ = (1 - d) ^ (Finset.univ.filter fun i : Fin n ↦ ¬(D i = true)).card :=
            Finset.prod_const (1 - d)
      _ = (1 - d) ^ (n - S.card) := by
            rw [hcompl, Finset.card_compl, Fintype.card_fin]
  rw [h1, h2]

/-- Base-$2$ Shannon entropy of `wordDeletionMaskPMF n d hd0 hd1` equals `n * binEntropyBase2 d`. -/
theorem pmfEntropyBase_two_wordDeletionMaskPMF (n : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    pmfEntropyBase 2 (wordDeletionMaskPMF n d hd0 hd1) = (n : ℝ) * binEntropyBase2 d := by
  rw [wordDeletionMaskPMF_def, pmfEntropyBase_pi_const, pmfEntropyBase_two_deletionBernoulliPMF]

/-- The $n$-block i.i.d.\ deletion channel over alphabet `α` with deletion probability
`d ∈ [0, 1]`, mapping each input word `x : Fin n → α` to the pushforward of `wordDeletionMaskPMF`
along `deleteMask x`. -/
def wordDeletionChannel (α : Type*) (n : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    DiscreteChannel (Fin n → α) (BoundedWord α n) :=
  fun x ↦ (wordDeletionMaskPMF n d hd0 hd1).map (deleteMask x)

/-- Definitional unfolding of `wordDeletionChannel`. -/
lemma wordDeletionChannel_def (α : Type*) (n : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    wordDeletionChannel α n d hd0 hd1 =
      fun x ↦ (wordDeletionMaskPMF n d hd0 hd1).map (deleteMask x) := by
  rfl

/-- Row-wise pushforward formula for `wordDeletionChannel` at input `x : Fin n → α`. -/
theorem wordDeletionChannel_map_eq (α : Type*) (n : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (x : Fin n → α) :
    wordDeletionChannel α n d hd0 hd1 x = (wordDeletionMaskPMF n d hd0 hd1).map (deleteMask x) := by
  rfl

end OperationalChannel

/-! ### 3. Pattern-count factorization and uniform output entropy -/

section FactorizationAndUniform

private def maskEquivFinset (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun D := Finset.univ.filter fun i ↦ D i = true
  invFun S := fun i ↦ decide (i ∈ S)
  left_inv D := by
    ext i
    simp
  right_inv S := by
    ext i
    simp

private lemma wordDeletionMaskPMF_apply_eq_ofReal (n : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (D : Fin n → Bool) :
    wordDeletionMaskPMF n d hd0 hd1 D =
      ENNReal.ofReal
        (d ^ (Finset.univ.filter fun i : Fin n ↦ D i = true).card *
          (1 - d) ^ (n - (Finset.univ.filter fun i : Fin n ↦ D i = true).card)) := by
  rw [← ENNReal.ofReal_toReal ((wordDeletionMaskPMF n d hd0 hd1).apply_ne_top D),
    toReal_wordDeletionMaskPMF_eq_pow]

/-- Pattern-count transition formula for the $n$-block deletion channel:
`wordDeletionChannel α n d hd0 hd1 x y =`
`ENNReal.ofReal (N_n(x, y) * d ^ (n - |y|) * (1 - d) ^ |y|)`. -/
theorem wordDeletionChannel_apply (α : Type*) [DecidableEq α] (n : ℕ) (d : ℝ) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) (x : Fin n → α) (y : BoundedWord α n) :
    wordDeletionChannel α n d hd0 hd1 x y =
      ENNReal.ofReal
        ((deletionPatternCount x y.val : ℝ) * d ^ (n - y.val.length) * (1 - d) ^ y.val.length) := by
  classical
  rw [wordDeletionChannel_map_eq, PMF.map_apply, tsum_fintype]
  trans ∑ D : Fin n → Bool,
      if (deleteMask x D).val = y.val then
        ENNReal.ofReal (d ^ (n - y.val.length) * (1 - d) ^ y.val.length)
      else 0
  · refine Finset.sum_congr rfl fun D _ ↦ ?_
    by_cases h1 : y = deleteMask x D
    · have h2 : (deleteMask x D).val = y.val := (congrArg BoundedWord.val h1).symm
      have hlen : y.val.length =
          n - (Finset.univ.filter fun i : Fin n ↦ D i = true).card := by
        rw [← h2, val_deleteMask, length_deletePositions]
      have hcard_le : (Finset.univ.filter fun i : Fin n ↦ D i = true).card ≤ n := by
        simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ D i = true)
      have hcard : (Finset.univ.filter fun i : Fin n ↦ D i = true).card = n - y.val.length := by
        omega
      simp only [h1, h2, ↓reduceIte]
      rw [wordDeletionMaskPMF_apply_eq_ofReal, hcard, Nat.sub_sub_self y.length_le]
    · have h2 : (deleteMask x D).val ≠ y.val := fun h ↦ h1 (BoundedWord.ext h.symm)
      simp only [h1, h2, ↓reduceIte]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    ← deletionPatternCount_eq_card_filter_mask, mul_assoc,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- Real-valued pattern-count transition formula for the $n$-block deletion channel. -/
theorem toReal_wordDeletionChannel_apply (α : Type*) [DecidableEq α] (n : ℕ) (d : ℝ) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) (x : Fin n → α) (y : BoundedWord α n) :
    (wordDeletionChannel α n d hd0 hd1 x y).toReal =
      (deletionPatternCount x y.val : ℝ) * d ^ (n - y.val.length) * (1 - d) ^ y.val.length := by
  rw [wordDeletionChannel_apply, ENNReal.toReal_ofReal]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hd0 _))
    (pow_nonneg (sub_nonneg.mpr hd1) _)

/-- The output-length marginal of `wordDeletionChannel α n d hd0 hd1 x` is
`binomialPMF n (1 - d)`. -/
theorem wordDeletionChannel_map_length (α : Type*) (n : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (x : Fin n → α) :
    (wordDeletionChannel α n d hd0 hd1 x).map
        (fun y : BoundedWord α n ↦ (⟨y.val.length, Nat.lt_succ_of_le y.length_le⟩ : Fin (n + 1))) =
      binomialPMF n (1 - d) (sub_nonneg.mpr hd1) (sub_le_self 1 hd0) := by
  classical
  ext k
  rw [wordDeletionChannel_map_eq, PMF.map_comp, PMF.map_apply, tsum_fintype, binomialPMF_apply]
  dsimp only [Function.comp_def]
  trans ∑ D : Fin n → Bool,
      if (Finset.univ.filter fun i : Fin n ↦ D i = true).card = n - k.val then
        ENNReal.ofReal (d ^ (n - k.val) * (1 - d) ^ k.val)
      else 0
  · refine Finset.sum_congr rfl fun D _ ↦ ?_
    have hcard_le : (Finset.univ.filter fun i : Fin n ↦ D i = true).card ≤ n := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ D i = true)
    have hlen : (deleteMask x D).val.length =
        n - (Finset.univ.filter fun i : Fin n ↦ D i = true).card := by
      rw [val_deleteMask, length_deletePositions]
    have hiff :
        k = ⟨(deleteMask x D).val.length, Nat.lt_succ_of_le (deleteMask x D).length_le⟩ ↔
          (Finset.univ.filter fun i : Fin n ↦ D i = true).card = n - k.val := by
      rw [Fin.ext_iff]
      change k.val = (deleteMask x D).val.length ↔ _
      rw [hlen]
      have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
      omega
    by_cases h1 : k = ⟨(deleteMask x D).val.length, Nat.lt_succ_of_le (deleteMask x D).length_le⟩
    · have h2 : (Finset.univ.filter fun i : Fin n ↦ D i = true).card = n - k.val := hiff.mp h1
      have hk_len : k.val = (deleteMask x D).val.length := congrArg Fin.val h1
      simp only [h1, h2, ↓reduceIte]
      rw [wordDeletionMaskPMF_apply_eq_ofReal, h2,
        Nat.sub_sub_self (Nat.le_of_lt_succ k.isLt), hk_len]
    · have h2 : (Finset.univ.filter fun i : Fin n ↦ D i = true).card ≠ n - k.val := mt hiff.mpr h1
      simp only [h1, h2, ↓reduceIte]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard :
      (Finset.univ.filter fun D : Fin n → Bool ↦
          (Finset.univ.filter fun i : Fin n ↦ D i = true).card = n - k.val).card =
        n.choose k.val := by
    calc (Finset.univ.filter fun D : Fin n → Bool ↦
            (Finset.univ.filter fun i : Fin n ↦ D i = true).card = n - k.val).card
        = (Finset.univ.powersetCard (n - k.val) : Finset (Finset (Fin n))).card := by
            refine Finset.card_bij (fun D _ ↦ maskEquivFinset n D) ?_ ?_ ?_
            · intro D hD
              rw [Finset.mem_filter] at hD
              simp [maskEquivFinset, hD.2]
            · intro D₁ _ D₂ _ h
              exact (maskEquivFinset n).injective h
            · intro S hS
              rw [Finset.mem_powersetCard] at hS
              refine ⟨(maskEquivFinset n).symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                (maskEquivFinset n).apply_symm_apply S⟩
              change (maskEquivFinset n ((maskEquivFinset n).symm S)).card = n - k.val
              rw [(maskEquivFinset n).apply_symm_apply S]
              exact hS.2
      _ = n.choose (n - k.val) := by simp
      _ = n.choose k.val := Nat.choose_symm (Nat.le_of_lt_succ k.isLt)
  rw [hcard, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), sub_sub_cancel]
  congr 1
  ring

/-- Uniform-input output law for the $n$-block deletion channel: for `y : BoundedWord α n`,
`(channelOutputPMF (PMF.uniformFintype (Fin n → α)) (wordDeletionChannel α n d hd0 hd1) y).toReal =
  n.choose y.val.length * d ^ (n - y.val.length) * (1 - d) ^ y.val.length / |α| ^ y.val.length`.
-/
theorem channelOutputPMF_uniformFintype_wordDeletionChannel_apply (α : Type*) [Fintype α]
    [Nonempty α] (n : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (y : BoundedWord α n) :
    (channelOutputPMF (PMF.uniformFintype (Fin n → α))
        (wordDeletionChannel α n d hd0 hd1) y).toReal =
      (n.choose y.val.length : ℝ) * d ^ (n - y.val.length) * (1 - d) ^ y.val.length /
        (Fintype.card α : ℝ) ^ y.val.length := by
  classical
  have hq_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : Fintype.card (Fin n → α) = (Fintype.card α) ^ n := by
    simp [Fintype.card_fin]
  have hunif : ∀ x : Fin n → α,
      (PMF.uniformFintype (Fin n → α) x).toReal = ((Fintype.card α : ℝ) ^ n)⁻¹ := fun x ↦ by
    rw [PMF.uniformFintype_apply, hcard, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow]
  rw [toReal_channelOutputPMF_apply]
  simp_rw [hunif, toReal_wordDeletionChannel_apply]
  have hsum : ∑ x : Fin n → α,
      ((Fintype.card α : ℝ) ^ n)⁻¹ *
        ((deletionPatternCount x y.val : ℝ) * d ^ (n - y.val.length) * (1 - d) ^ y.val.length) =
      ((Fintype.card α : ℝ) ^ n)⁻¹ *
        (d ^ (n - y.val.length) * (1 - d) ^ y.val.length) *
        ∑ x : Fin n → α, (deletionPatternCount x y.val : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  have hcol : ∑ x : Fin n → α, (deletionPatternCount x y.val : ℝ) =
      (Fintype.card α : ℝ) ^ (n - y.val.length) * (n.choose y.val.length : ℝ) := by
    exact_mod_cast sum_deletionPatternCount_col y.val y.length_le
  rw [hsum, hcol]
  have hpow : (Fintype.card α : ℝ) ^ n =
      (Fintype.card α : ℝ) ^ (n - y.val.length) * (Fintype.card α : ℝ) ^ y.val.length := by
    rw [← pow_add, Nat.sub_add_cancel y.length_le]
  rw [hpow]
  have h1 : (Fintype.card α : ℝ) ^ (n - y.val.length) ≠ 0 := pow_ne_zero _ hq_pos.ne'
  have h2 : (Fintype.card α : ℝ) ^ y.val.length ≠ 0 := pow_ne_zero _ hq_pos.ne'
  field_simp [h1, h2]

private lemma sum_range_mul_binom_weight (n : ℕ) (d : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
        (k : ℝ) * ((n.choose k : ℝ) * d ^ (n - k) * (1 - d) ^ k) =
      (n : ℝ) * (1 - d) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ((j + 1 : ℕ) : ℝ) *
            (((m + 1).choose (j + 1) : ℝ) * d ^ (m + 1 - (j + 1)) * (1 - d) ^ (j + 1)) =
          ((m + 1 : ℕ) : ℝ) * (1 - d) *
            ((m.choose j : ℝ) * d ^ (m - j) * (1 - d) ^ j) := fun j _ ↦ by
      have hchoose : ((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
        exact_mod_cast (mul_comm _ _).trans (Nat.add_one_mul_choose_eq m j).symm
      have hsub : m + 1 - (j + 1) = m - j := by omega
      rw [hsub, pow_succ (1 - d)]
      calc ((j + 1 : ℕ) : ℝ) *
              (((m + 1).choose (j + 1) : ℝ) * d ^ (m - j) * ((1 - d) ^ j * (1 - d)))
          = (((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ)) *
              (d ^ (m - j) * (1 - d) ^ j * (1 - d)) := by ring
        _ = ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) *
              (d ^ (m - j) * (1 - d) ^ j * (1 - d)) := by rw [hchoose]
        _ = ((m + 1 : ℕ) : ℝ) * (1 - d) *
              ((m.choose j : ℝ) * d ^ (m - j) * (1 - d) ^ j) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin : ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * d ^ (m - j) * (1 - d) ^ j = 1 := by
      have h := (add_pow (1 - d) d m).symm
      rw [sub_add_cancel, one_pow] at h
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
      ring
    rw [hbin, mul_one]

/-- Exact base-$2$ uniform-input output entropy for the $n$-block deletion channel:
`pmfEntropyBase 2 (channelOutputPMF (PMF.uniformFintype (Fin n → α))`
`  (wordDeletionChannel α n d hd0 hd1)) =`
`n * (1 - d) * logb 2 |α| + binomialEntropyBase2 n (1 - d)`. -/
theorem pmfEntropyBase_two_channelOutputPMF_uniform_wordDeletionChannel (α : Type*) [Fintype α]
    [Nonempty α] (n : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    pmfEntropyBase 2
        (channelOutputPMF (PMF.uniformFintype (Fin n → α)) (wordDeletionChannel α n d hd0 hd1)) =
      (n : ℝ) * (1 - d) * Real.logb 2 (Fintype.card α) + binomialEntropyBase2 n (1 - d) := by
  let q : ℝ := Fintype.card α
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let w : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) * d ^ (n - k) * (1 - d) ^ k
  have hterm : ∀ y : BoundedWord α n,
      Real.negMulLog
          ((channelOutputPMF (PMF.uniformFintype (Fin n → α))
            (wordDeletionChannel α n d hd0 hd1) y).toReal) =
        (q ^ y.val.length)⁻¹ * Real.negMulLog (w y.val.length) +
          w y.val.length * ((q ^ y.val.length)⁻¹ * ((y.val.length : ℝ) * Real.log q)) := fun y ↦ by
    rw [channelOutputPMF_uniformFintype_wordDeletionChannel_apply, div_eq_mul_inv,
      Real.negMulLog_mul]
    have hinv : Real.negMulLog ((q ^ y.val.length)⁻¹) =
        (q ^ y.val.length)⁻¹ * ((y.val.length : ℝ) * Real.log q) := by
      simp only [Real.negMulLog_def, Real.log_inv, Real.log_pow]
      ring
    rw [hinv]
  rw [pmfEntropyBase_def, Nat.cast_ofNat]
  simp_rw [hterm]
  have hgroup :
      (∑ y : BoundedWord α n,
          ((q ^ y.val.length)⁻¹ * Real.negMulLog (w y.val.length) +
            w y.val.length * ((q ^ y.val.length)⁻¹ * ((y.val.length : ℝ) * Real.log q)))) =
        ∑ k ∈ Finset.range (n + 1),
          (Real.negMulLog (w k) + (k : ℝ) * w k * Real.log q) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.range (n + 1)) (g := fun y : BoundedWord α n ↦ y.val.length)
      (fun y _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le y.length_le))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hconst :
        ∑ y ∈ Finset.univ.filter (fun y : BoundedWord α n ↦ y.val.length = k),
            ((q ^ y.val.length)⁻¹ * Real.negMulLog (w y.val.length) +
              w y.val.length * ((q ^ y.val.length)⁻¹ * ((y.val.length : ℝ) * Real.log q))) =
          ∑ _y ∈ Finset.univ.filter (fun y : BoundedWord α n ↦ y.val.length = k),
            ((q ^ k)⁻¹ * Real.negMulLog (w k) +
              w k * ((q ^ k)⁻¹ * ((k : ℝ) * Real.log q))) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [(Finset.mem_filter.mp hy).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, BoundedWord.card_length_eq hkn, Nat.cast_pow]
    have hqk : q ^ k ≠ 0 := pow_ne_zero _ hq_pos.ne'
    change q ^ k * ((q ^ k)⁻¹ * Real.negMulLog (w k) +
      w k * ((q ^ k)⁻¹ * ((k : ℝ) * Real.log q))) = _
    field_simp [hqk]
  rw [hgroup, Finset.sum_add_distrib, add_div]
  have hbinom_ent :
      (∑ k ∈ Finset.range (n + 1), Real.negMulLog (w k)) / Real.log 2 =
        binomialEntropyBase2 n (1 - d) := by
    rw [binomialEntropyBase2_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [w]
    rw [sub_sub_cancel]
    congr 1
    ring
  have hmean :
      (∑ k ∈ Finset.range (n + 1), (k : ℝ) * w k * Real.log q) / Real.log 2 =
        (n : ℝ) * (1 - d) * Real.logb 2 (Fintype.card α) := by
    rw [← Finset.sum_mul, sum_range_mul_binom_weight, mul_div_assoc]
    rfl
  rw [hbinom_ent, hmean, add_comm]

end FactorizationAndUniform

/-! ### 4. Product-channel subadditivity and Fekete limit -/

section SubadditivityAndLimit

section ProductChannel

variable {X₁ X₂ Y₁ Y₂ : Type*}

/-- Independent product channel `W₁ ⊗ W₂ : (X₁ × X₂) → PMF (Y₁ × Y₂)` acting independently on
the two coordinates. -/
def channelProd (W₁ : DiscreteChannel X₁ Y₁) (W₂ : DiscreteChannel X₂ Y₂) :
    DiscreteChannel (X₁ × X₂) (Y₁ × Y₂) :=
  fun x ↦ (W₁ x.1).prod (W₂ x.2)

/-- Definitional unfolding of `channelProd`. -/
lemma channelProd_def (W₁ : DiscreteChannel X₁ Y₁) (W₂ : DiscreteChannel X₂ Y₂) :
    channelProd W₁ W₂ = fun x ↦ (W₁ x.1).prod (W₂ x.2) := by
  rfl

/-- Pointwise evaluation of `channelProd` at an input pair `x : X₁ × X₂`. -/
@[simp, grind =]
theorem channelProd_apply (W₁ : DiscreteChannel X₁ Y₁) (W₂ : DiscreteChannel X₂ Y₂)
    (x : X₁ × X₂) :
    channelProd W₁ W₂ x = (W₁ x.1).prod (W₂ x.2) := by
  rfl

/-- Real-valued Shannon entropy is additive on independent products `p.prod q`. -/
theorem pmfShannonEntropyReal_prod [Fintype X₁] [Fintype X₂] (p : PMF X₁) (q : PMF X₂) :
    pmfShannonEntropyReal (p.prod q) = pmfShannonEntropyReal p + pmfShannonEntropyReal q := by
  have h := pmfRenyiEntropy_prod 1 p q
  simp only [pmfRenyiEntropy_one, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal] at h
  rw [← ENNReal.ofReal_add (pmfShannonEntropyReal_nonneg p) (pmfShannonEntropyReal_nonneg q)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (pmfShannonEntropyReal_nonneg _)
    (add_nonneg (pmfShannonEntropyReal_nonneg p) (pmfShannonEntropyReal_nonneg q))).mp h

private lemma map_fst_prod_pmf (p : PMF Y₁) (q : PMF Y₂) : (p.prod q).map Prod.fst = p := by
  classical
  ext y₁
  rw [PMF.map_apply, _root_.tsum_prod']
  have hrow : ∀ z₁ : Y₁,
      (∑' z₂ : Y₂, if y₁ = z₁ then p.prod q (z₁, z₂) else 0) = if y₁ = z₁ then p z₁ else 0 := by
    intro z₁
    by_cases h : y₁ = z₁
    · simp only [h, ite_true, PMF.prod_apply, ENNReal.tsum_mul_left, q.tsum_coe, mul_one]
    · simp [h]
  simp_rw [hrow]
  rw [tsum_eq_single y₁]
  · simp
  · intro z₁ hz₁
    simp [hz₁.symm]

private lemma map_snd_prod_pmf (p : PMF Y₁) (q : PMF Y₂) : (p.prod q).map Prod.snd = q := by
  classical
  ext y₂
  rw [PMF.map_apply, _root_.tsum_prod']
  simp_rw [PMF.prod_apply]
  have hrow : ∀ z₁ : Y₁,
      (∑' z₂ : Y₂, if y₂ = z₂ then p z₁ * q z₂ else 0) = p z₁ * q y₂ := fun z₁ ↦ by
    rw [tsum_eq_single y₂]
    · simp
    · intro z₂ hz₂
      simp [hz₂.symm]
  simp_rw [hrow, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private lemma channelOutputPMF_channelProd_map_fst (q : PMF (X₁ × X₂))
    (W₁ : DiscreteChannel X₁ Y₁) (W₂ : DiscreteChannel X₂ Y₂) :
    (channelOutputPMF q (channelProd W₁ W₂)).map Prod.fst =
      channelOutputPMF (q.map Prod.fst) W₁ := by
  rw [channelOutputPMF_def, channelOutputPMF_def, PMF.map_bind, PMF.bind_map]
  congr 1
  funext x
  rw [channelProd_apply, map_fst_prod_pmf]
  rfl

private lemma channelOutputPMF_channelProd_map_snd (q : PMF (X₁ × X₂))
    (W₁ : DiscreteChannel X₁ Y₁) (W₂ : DiscreteChannel X₂ Y₂) :
    (channelOutputPMF q (channelProd W₁ W₂)).map Prod.snd =
      channelOutputPMF (q.map Prod.snd) W₂ := by
  rw [channelOutputPMF_def, channelOutputPMF_def, PMF.map_bind, PMF.bind_map]
  congr 1
  funext x
  rw [channelProd_apply, map_snd_prod_pmf]
  rfl

private lemma pmfShannonEntropyReal_le_map_fst_add_map_snd [Fintype Y₁] [Fintype Y₂]
    (r : PMF (Y₁ × Y₂)) :
    pmfShannonEntropyReal r ≤
      pmfShannonEntropyReal (r.map Prod.fst) + pmfShannonEntropyReal (r.map Prod.snd) := by
  let _ : MeasurableSpace Y₁ := ⊤
  let _ : MeasurableSpace Y₂ := ⊤
  have _ : MeasurableSingletonClass Y₁ := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y₂ := ⟨fun _ ↦ trivial⟩
  have hsub := shannonEntropyRVReal_prod_le_add (U := Prod.fst) (V := Prod.snd)
    (P := r.toMeasure) measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hlhs : shannonEntropyRVReal (fun ω : Y₁ × Y₂ ↦ (ω.1, ω.2)) r.toMeasure =
      pmfShannonEntropyReal r := by
    rw [shannonEntropyRVReal_def, show (fun ω : Y₁ × Y₂ ↦ (ω.1, ω.2)) = id from rfl,
      Measure.map_id, shannonEntropyReal_toMeasure]
  have h1 : shannonEntropyRVReal Prod.fst r.toMeasure =
      pmfShannonEntropyReal (r.map Prod.fst) := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ measurable_fst,
      shannonEntropyReal_toMeasure]
  have h2 : shannonEntropyRVReal Prod.snd r.toMeasure =
      pmfShannonEntropyReal (r.map Prod.snd) := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ measurable_snd,
      shannonEntropyReal_toMeasure]
  rw [hlhs, h1, h2] at hsub
  exact hsub

/-- **Product-channel mutual-information subadditivity**: for every joint input law
`q : PMF (X₁ × X₂)`,
`channelMutualInfo q (channelProd W₁ W₂) ≤`
`channelMutualInfo (q.map Prod.fst) W₁ + channelMutualInfo (q.map Prod.snd) W₂`. -/
theorem channelMutualInfo_channelProd_le [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (q : PMF (X₁ × X₂)) (W₁ : DiscreteChannel X₁ Y₁) (W₂ : DiscreteChannel X₂ Y₂) :
    channelMutualInfo q (channelProd W₁ W₂) ≤
      channelMutualInfo (q.map Prod.fst) W₁ + channelMutualInfo (q.map Prod.snd) W₂ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hout :
      pmfShannonEntropyReal (channelOutputPMF q (channelProd W₁ W₂)) ≤
        pmfShannonEntropyReal (channelOutputPMF (q.map Prod.fst) W₁) +
          pmfShannonEntropyReal (channelOutputPMF (q.map Prod.snd) W₂) := by
    refine (pmfShannonEntropyReal_le_map_fst_add_map_snd _).trans_eq ?_
    rw [channelOutputPMF_channelProd_map_fst, channelOutputPMF_channelProd_map_snd]
  have hfst : ∀ x₁ : X₁, (q.map Prod.fst x₁).toReal = ∑ x₂ : X₂, (q (x₁, x₂)).toReal := by
    intro x₁
    rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun x₂ _ ↦ q.apply_ne_top (x₁, x₂)]
  have hsnd : ∀ x₂ : X₂, (q.map Prod.snd x₂).toReal = ∑ x₁ : X₁, (q (x₁, x₂)).toReal := by
    intro x₂
    rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun x₁ _ ↦ q.apply_ne_top (x₁, x₂)]
  have hcond :
      (∑ x : X₁ × X₂, (q x).toReal * pmfShannonEntropyReal (channelProd W₁ W₂ x)) =
        (∑ x₁ : X₁, (q.map Prod.fst x₁).toReal * pmfShannonEntropyReal (W₁ x₁)) +
          (∑ x₂ : X₂, (q.map Prod.snd x₂).toReal * pmfShannonEntropyReal (W₂ x₂)) := by
    simp_rw [channelProd_apply, pmfShannonEntropyReal_prod, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      dsimp only
      rw [← Finset.sum_mul, hfst]
    · rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      dsimp only
      rw [← Finset.sum_mul, hsnd]
  simp_rw [channelMutualInfo_def]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hlog2_pos.le

/-- **Product-channel capacity subadditivity**: on nonempty finite input alphabets `X₁, X₂`,
`infoCapacity (channelProd W₁ W₂) ≤ infoCapacity W₁ + infoCapacity W₂`. -/
theorem infoCapacity_channelProd_le [Fintype X₁] [Nonempty X₁] [Fintype X₂] [Nonempty X₂]
    [Fintype Y₁] [Fintype Y₂] (W₁ : DiscreteChannel X₁ Y₁) (W₂ : DiscreteChannel X₂ Y₂) :
    infoCapacity (channelProd W₁ W₂) ≤ infoCapacity W₁ + infoCapacity W₂ := by
  rw [infoCapacity_def]
  refine csSup_le ⟨_, ⟨PMF.uniformFintype (X₁ × X₂), rfl⟩⟩ ?_
  rintro _ ⟨q, rfl⟩
  exact (channelMutualInfo_channelProd_le q W₁ W₂).trans
    (add_le_add (channelMutualInfo_le_infoCapacity _ W₁) (channelMutualInfo_le_infoCapacity _ W₂))

end ProductChannel

section FeketeLimit

private lemma pmf_map_appendEquiv_wordDeletionMaskPMF (m n : ℕ) (d : ℝ) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) :
    ((wordDeletionMaskPMF m d hd0 hd1).prod (wordDeletionMaskPMF n d hd0 hd1)).map
        (Fin.appendEquiv m n) =
      wordDeletionMaskPMF (m + n) d hd0 hd1 := by
  classical
  let e := Fin.appendEquiv (α := Bool) m n
  ext D
  rw [PMF.map_apply, tsum_eq_single (e.symm D)]
  · rw [e.apply_symm_apply D]
    simp only [↓reduceIte]
    rw [PMF.prod_apply, wordDeletionMaskPMF_apply, wordDeletionMaskPMF_apply,
      wordDeletionMaskPMF_apply]
    conv_rhs => rw [← e.apply_symm_apply D]
    change (∏ i : Fin m, deletionBernoulliPMF d hd0 hd1 ((e.symm D).1 i)) *
        (∏ j : Fin n, deletionBernoulliPMF d hd0 hd1 ((e.symm D).2 j)) =
      ∏ k : Fin (m + n), deletionBernoulliPMF d hd0 hd1 (Fin.append (e.symm D).1 (e.symm D).2 k)
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp
  · intro Dp hDp
    have hne : D ≠ e Dp := fun h ↦ hDp (e.symm_apply_eq.mpr h).symm
    split_ifs with h
    · exact absurd h hne
    · rfl

private lemma pmf_map_prodMap {A₁ A₂ B₁ B₂ : Type*} (p₁ : PMF A₁) (p₂ : PMF A₂)
    (f₁ : A₁ → B₁) (f₂ : A₂ → B₂) :
    (p₁.prod p₂).map (Prod.map f₁ f₂) = (p₁.map f₁).prod (p₂.map f₂) := by
  classical
  ext ⟨b₁, b₂⟩
  rw [PMF.prod_apply, PMF.map_apply, PMF.map_apply, PMF.map_apply, _root_.tsum_prod']
  dsimp only
  refine (tsum_congr fun a₁ ↦ ?_).trans ENNReal.tsum_mul_right
  refine (tsum_congr fun a₂ ↦ ?_).trans ENNReal.tsum_mul_left
  by_cases h1 : b₁ = f₁ a₁ <;> by_cases h2 : b₂ = f₂ a₂ <;> simp [h1, h2]

private def concatBoundedWord {α : Type*} {m n : ℕ}
    (y : BoundedWord α m × BoundedWord α n) : BoundedWord α (m + n) :=
  ⟨y.1.val ++ y.2.val, by
    simpa only [List.length_append] using Nat.add_le_add y.1.length_le y.2.length_le⟩

private lemma wordDeletionChannel_comp_appendEquiv (α : Type*) (m n : ℕ) (d : ℝ) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) :
    wordDeletionChannel α (m + n) d hd0 hd1 ∘ Fin.appendEquiv m n =
      fun z ↦ (channelProd (wordDeletionChannel α m d hd0 hd1)
        (wordDeletionChannel α n d hd0 hd1) z).map concatBoundedWord := by
  funext ⟨x₁, x₂⟩
  change wordDeletionChannel α (m + n) d hd0 hd1 (Fin.append x₁ x₂) = _
  rw [wordDeletionChannel_map_eq, ← pmf_map_appendEquiv_wordDeletionMaskPMF m n d hd0 hd1,
    PMF.map_comp, channelProd_apply, wordDeletionChannel_map_eq, wordDeletionChannel_map_eq,
    ← pmf_map_prodMap, PMF.map_comp]
  congr 1
  funext ⟨D₁, D₂⟩
  exact deleteMask_append x₁ x₂ D₁ D₂

/-- **Subadditivity of deletion-channel information capacity**: for every nonempty finite alphabet
`α` and `d ∈ [0, 1]`,
`infoCapacity (wordDeletionChannel α (m + n) d hd0 hd1) ≤`
`infoCapacity (wordDeletionChannel α m d hd0 hd1) +`
`infoCapacity (wordDeletionChannel α n d hd0 hd1)`. -/
theorem infoCapacity_wordDeletionChannel_add_le (α : Type*) [Fintype α] [Nonempty α] (m n : ℕ)
    (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    infoCapacity (wordDeletionChannel α (m + n) d hd0 hd1) ≤
      infoCapacity (wordDeletionChannel α m d hd0 hd1) +
        infoCapacity (wordDeletionChannel α n d hd0 hd1) := by
  let Wmn := wordDeletionChannel α (m + n) d hd0 hd1
  let Wm := wordDeletionChannel α m d hd0 hd1
  let Wn := wordDeletionChannel α n d hd0 hd1
  let e := Fin.appendEquiv (α := α) m n
  rw [infoCapacity_def]
  refine csSup_le ⟨_, ⟨PMF.uniformFintype (Fin (m + n) → α), rfl⟩⟩ ?_
  rintro _ ⟨p, rfl⟩
  let q : PMF ((Fin m → α) × (Fin n → α)) := p.map e.symm
  have hqp : q.map e = p := by
    dsimp [q]
    rw [PMF.map_comp, show e ∘ e.symm = id from funext e.apply_symm_apply, PMF.map_id]
  calc channelMutualInfo p Wmn
      = channelMutualInfo (q.map e) Wmn := by rw [hqp]
    _ = channelMutualInfo q (Wmn ∘ e) := (channelMutualInfo_comp_left q Wmn e).symm
    _ = channelMutualInfo q (fun z ↦ (channelProd Wm Wn z).map concatBoundedWord) := by
          rw [wordDeletionChannel_comp_appendEquiv]
    _ ≤ channelMutualInfo q (channelProd Wm Wn) :=
          channelMutualInfo_map_le q (channelProd Wm Wn) concatBoundedWord
    _ ≤ infoCapacity (channelProd Wm Wn) :=
          channelMutualInfo_le_infoCapacity q (channelProd Wm Wn)
    _ ≤ infoCapacity Wm + infoCapacity Wn :=
          infoCapacity_channelProd_le Wm Wn

/-- Subadditivity predicate for `n ↦ infoCapacity (wordDeletionChannel α n d hd0 hd1)`. -/
theorem subadditive_infoCapacity_wordDeletionChannel (α : Type*) [Fintype α] [Nonempty α]
    (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    Subadditive fun n ↦ infoCapacity (wordDeletionChannel α n d hd0 hd1) :=
  fun m n ↦ infoCapacity_wordDeletionChannel_add_le α m n d hd0 hd1

/-- Per-symbol information capacity $C(W_{n, d}) / n$ of the $n$-block deletion channel over `α`
(with `0 / 0 = 0` at `n = 0`). -/
def deletionPerSymbolCapacity (α : Type*) [Fintype α] (n : ℕ) (d : ℝ) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) : ℝ :=
  infoCapacity (wordDeletionChannel α n d hd0 hd1) / (n : ℝ)

/-- Asymptotic per-symbol deletion capacity $C(\alpha, d) = \lim_{n \to \infty} C(W_{n, d}) / n$
defined as the Fekete limit of the subadditive sequence
`n ↦ infoCapacity (wordDeletionChannel α n d hd0 hd1)`. -/
def deletionAsymptoticCapacity (α : Type*) [Fintype α] [Nonempty α] (d : ℝ) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) : ℝ :=
  (subadditive_infoCapacity_wordDeletionChannel α d hd0 hd1).lim

/-- Every per-symbol deletion capacity `deletionPerSymbolCapacity α n d hd0 hd1` is nonnegative.
-/
theorem deletionPerSymbolCapacity_nonneg (α : Type*) [Fintype α] [Nonempty α] (n : ℕ) (d : ℝ)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    0 ≤ deletionPerSymbolCapacity α n d hd0 hd1 :=
  div_nonneg (infoCapacity_nonneg _) (Nat.cast_nonneg n)

private lemma bddBelow_deletionPerSymbolCapacity (α : Type*) [Fintype α] [Nonempty α] (d : ℝ)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    BddBelow (Set.range fun n : ℕ ↦ infoCapacity (wordDeletionChannel α n d hd0 hd1) / (n : ℝ)) :=
  ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact deletionPerSymbolCapacity_nonneg α n d hd0 hd1⟩

/-- Every per-symbol deletion capacity is bounded above by `Real.logb 2 (Fintype.card α)`. -/
theorem deletionPerSymbolCapacity_le_logb_card (α : Type*) [Fintype α] [Nonempty α] (n : ℕ)
    (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    deletionPerSymbolCapacity α n d hd0 hd1 ≤ Real.logb 2 (Fintype.card α) := by
  rw [deletionPerSymbolCapacity]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, div_zero]
    exact Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr Fintype.card_pos)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hcap := infoCapacity_le_logb_card_left (wordDeletionChannel α n d hd0 hd1)
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow] at hcap
    exact (div_le_iff₀ hn_pos).mpr (by linarith)

/-- **Existence of asymptotic per-symbol deletion capacity (Fekete's lemma)**:
`deletionPerSymbolCapacity α n d hd0 hd1 → deletionAsymptoticCapacity α d hd0 hd1` as `n → ∞`. -/
theorem tendsto_deletionPerSymbolCapacity (α : Type*) [Fintype α] [Nonempty α] (d : ℝ)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    Filter.Tendsto (fun n ↦ deletionPerSymbolCapacity α n d hd0 hd1) Filter.atTop
      (nhds (deletionAsymptoticCapacity α d hd0 hd1)) :=
  (subadditive_infoCapacity_wordDeletionChannel α d hd0 hd1).tendsto_lim
    (bddBelow_deletionPerSymbolCapacity α d hd0 hd1)

/-- Infimum property from Fekete's lemma: for every `n ≠ 0`,
`deletionAsymptoticCapacity α d hd0 hd1 ≤ deletionPerSymbolCapacity α n d hd0 hd1`. -/
theorem deletionAsymptoticCapacity_le_deletionPerSymbolCapacity (α : Type*) [Fintype α]
    [Nonempty α] (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {n : ℕ} (hn : n ≠ 0) :
    deletionAsymptoticCapacity α d hd0 hd1 ≤ deletionPerSymbolCapacity α n d hd0 hd1 :=
  (subadditive_infoCapacity_wordDeletionChannel α d hd0 hd1).lim_le_div
    (bddBelow_deletionPerSymbolCapacity α d hd0 hd1) hn

/-- Asymptotic per-symbol deletion capacity is nonnegative. -/
theorem deletionAsymptoticCapacity_nonneg (α : Type*) [Fintype α] [Nonempty α] (d : ℝ)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    0 ≤ deletionAsymptoticCapacity α d hd0 hd1 :=
  ge_of_tendsto (tendsto_deletionPerSymbolCapacity α d hd0 hd1)
    (Eventually.of_forall fun n ↦ deletionPerSymbolCapacity_nonneg α n d hd0 hd1)

/-- Asymptotic per-symbol deletion capacity is at most `Real.logb 2 (Fintype.card α)`. -/
theorem deletionAsymptoticCapacity_le_logb_card (α : Type*) [Fintype α] [Nonempty α] (d : ℝ)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    deletionAsymptoticCapacity α d hd0 hd1 ≤ Real.logb 2 (Fintype.card α) :=
  (deletionAsymptoticCapacity_le_deletionPerSymbolCapacity α d hd0 hd1 one_ne_zero).trans
    (deletionPerSymbolCapacity_le_logb_card α 1 d hd0 hd1)

end FeketeLimit

end SubadditivityAndLimit

/-! ### 5. Binary single-use benchmark witness -/

section BenchmarkWitness

private lemma sum_boundedWord_one {α β : Type*} [Fintype α] [AddCommMonoid β]
    (f : BoundedWord α 1 → β) :
    ∑ y : BoundedWord α 1, f y =
      f ⟨[], Nat.zero_le 1⟩ + ∑ a : α, f ⟨[a], le_rfl⟩ := by
  have h1 :
      (∑ y : BoundedWord α 1, f y) =
        ∑ p : Σ k : Fin 2, (Fin k.val → α), f ((BoundedWord.equivSigma α 1).symm p) :=
    (BoundedWord.equivSigma α 1).symm.sum_comp (fun y ↦ f y) |>.symm
  rw [h1, Fintype.sum_sigma, Fin.sum_univ_two]
  change (∑ y : Fin 0 → α, f ((BoundedWord.equivSigma α 1).symm ⟨0, y⟩)) +
      (∑ y : Fin 1 → α, f ((BoundedWord.equivSigma α 1).symm ⟨1, y⟩)) =
    f ⟨[], Nat.zero_le 1⟩ + ∑ a : α, f ⟨[a], le_rfl⟩
  congr 1
  · rw [Fintype.sum_subsingleton (fun g : Fin 0 → α ↦
        f ((BoundedWord.equivSigma α 1).symm ⟨0, g⟩)) Fin.elim0]
    congr 1
    exact BoundedWord.ext (by simp [BoundedWord.equivSigma_symm_apply])
  · let e1 : α ≃ (Fin 1 → α) :=
      { toFun := fun a _ ↦ a
        invFun := fun g ↦ g 0
        left_inv := fun _ ↦ rfl
        right_inv := fun g ↦ funext fun i ↦ by
          rw [Fin.eq_zero i] }
    rw [← e1.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    exact BoundedWord.ext (by
      simp [BoundedWord.equivSigma_symm_apply, e1, List.ofFn_succ])

private lemma deletionPatternCount_one_singleton {α : Type*} [DecidableEq α]
    (x : Fin 1 → α) (a : α) :
    deletionPatternCount x [a] = if x 0 = a then 1 else 0 := by
  have hof : List.ofFn x = [x 0] := by simp [List.ofFn_succ]
  rw [deletionPatternCount_of_length_eq x (by simp), hof]
  simp

private lemma channelMutualInfo_wordDeletionChannel_one_fin_two (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (p : PMF (Fin 1 → Fin 2)) :
    channelMutualInfo p (wordDeletionChannel (Fin 2) 1 d hd0 hd1) =
      (1 - d) * pmfEntropyBase 2 p := by
  let x₀ : Fin 1 → Fin 2 := fun _ ↦ 0
  let x₁ : Fin 1 → Fin 2 := fun _ ↦ 1
  let e : Fin 2 ≃ (Fin 1 → Fin 2) :=
    { toFun := fun a _ ↦ a
      invFun := fun x ↦ x 0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
  have hsum_x : ∀ φ : (Fin 1 → Fin 2) → ℝ, ∑ x : Fin 1 → Fin 2, φ x = φ x₀ + φ x₁ := fun φ ↦ by
    rw [← e.sum_comp, Fin.sum_univ_two]
    rfl
  have hcond_row : ∀ x : Fin 1 → Fin 2,
      pmfShannonEntropyReal (wordDeletionChannel (Fin 2) 1 d hd0 hd1 x) = Real.binEntropy d := by
    intro x
    rw [pmfShannonEntropyReal_def, sum_boundedWord_one, Fin.sum_univ_two]
    simp_rw [toReal_wordDeletionChannel_apply]
    have h0 : deletionPatternCount x [0] = if x 0 = 0 then 1 else 0 :=
      deletionPatternCount_one_singleton x 0
    have h1 : deletionPatternCount x [1] = if x 0 = 1 then 1 else 0 :=
      deletionPatternCount_one_singleton x 1
    simp only [List.length_nil, Nat.sub_zero, pow_one, pow_zero, mul_one,
      deletionPatternCount_nil, Nat.cast_one, one_mul, List.length_singleton, Nat.sub_self,
      h0, h1]
    generalize ha : x 0 = a
    fin_cases a <;> simp [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hcond :
      (∑ x : Fin 1 → Fin 2,
          (p x).toReal * pmfShannonEntropyReal (wordDeletionChannel (Fin 2) 1 d hd0 hd1 x)) =
        Real.binEntropy d := by
    simp_rw [hcond_row, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
  have hout_nil :
      (channelOutputPMF p (wordDeletionChannel (Fin 2) 1 d hd0 hd1) ⟨[], Nat.zero_le 1⟩).toReal =
        d := by
    rw [toReal_channelOutputPMF_apply]
    simp_rw [toReal_wordDeletionChannel_apply, List.length_nil, Nat.sub_zero, pow_one, pow_zero,
      mul_one, deletionPatternCount_nil, Nat.cast_one, one_mul, ← Finset.sum_mul,
      p.sum_toReal_eq_one, one_mul]
  have hout_sing : ∀ a : Fin 2,
      (channelOutputPMF p (wordDeletionChannel (Fin 2) 1 d hd0 hd1) ⟨[a], le_rfl⟩).toReal =
        (p (e a)).toReal * (1 - d) := by
    intro a
    rw [toReal_channelOutputPMF_apply, hsum_x]
    simp_rw [toReal_wordDeletionChannel_apply, List.length_singleton, Nat.sub_self,
      pow_zero, mul_one, pow_one, deletionPatternCount_one_singleton]
    fin_cases a
    · have hx0 : x₀ 0 = 0 := rfl
      have hx1 : x₁ 0 = 1 := rfl
      simp [hx0, hx1, e, x₀]
    · have hx0 : x₀ 0 = 0 := rfl
      have hx1 : x₁ 0 = 1 := rfl
      simp [hx0, hx1, e, x₁]
  have hp_sum : (p (e 0)).toReal + (p (e 1)).toReal = 1 := by
    have h := p.sum_toReal_eq_one
    rw [hsum_x] at h
    exact h
  have hout :
      pmfShannonEntropyReal (channelOutputPMF p (wordDeletionChannel (Fin 2) 1 d hd0 hd1)) =
        Real.binEntropy d + (1 - d) * pmfShannonEntropyReal p := by
    rw [pmfShannonEntropyReal_def, sum_boundedWord_one, Fin.sum_univ_two, hout_nil,
      hout_sing 0, hout_sing 1, Real.negMulLog_mul, Real.negMulLog_mul]
    have hp_ent : pmfShannonEntropyReal p =
        Real.negMulLog (p (e 0)).toReal + Real.negMulLog (p (e 1)).toReal := by
      rw [pmfShannonEntropyReal_def, hsum_x]
      rfl
    rw [hp_ent, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    calc Real.negMulLog d +
            ((1 - d) * Real.negMulLog (p (e 0)).toReal + (p (e 0)).toReal * Real.negMulLog (1 - d) +
              ((1 - d) * Real.negMulLog (p (e 1)).toReal +
                (p (e 1)).toReal * Real.negMulLog (1 - d)))
        = Real.negMulLog d +
            ((p (e 0)).toReal + (p (e 1)).toReal) * Real.negMulLog (1 - d) +
            (1 - d) * (Real.negMulLog (p (e 0)).toReal + Real.negMulLog (p (e 1)).toReal) := by
          ring
      _ = Real.negMulLog d + Real.negMulLog (1 - d) +
            (1 - d) * (Real.negMulLog (p (e 0)).toReal + Real.negMulLog (p (e 1)).toReal) := by
          rw [hp_sum, one_mul]
  rw [channelMutualInfo_def, hout, hcond, add_sub_cancel_left, mul_div_assoc,
    pmfEntropyBase_def, Nat.cast_ofNat, pmfShannonEntropyReal_def]

/-- Exact single-use binary deletion capacity:
`infoCapacity (wordDeletionChannel (Fin 2) 1 d hd0 hd1) = 1 - d`. -/
theorem infoCapacity_wordDeletionChannel_one_fin_two (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    infoCapacity (wordDeletionChannel (Fin 2) 1 d hd0 hd1) = 1 - d := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : Fintype.card (Fin 1 → Fin 2) = 2 := by simp
  refine le_antisymm ?_ ?_
  · rw [infoCapacity_def]
    refine csSup_le ⟨_, ⟨PMF.uniformFintype (Fin 1 → Fin 2), rfl⟩⟩ ?_
    rintro _ ⟨p, rfl⟩
    dsimp only
    rw [channelMutualInfo_wordDeletionChannel_one_fin_two d hd0 hd1 p]
    have hent_le : pmfEntropyBase 2 p ≤ 1 := by
      rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def]
      exact div_le_one_of_le₀
        ((pmfShannonEntropyReal_le_log_card p).trans_eq (by rw [hcard, Nat.cast_ofNat]))
        hlog2_pos.le
    exact mul_le_of_le_one_right (sub_nonneg.mpr hd1) hent_le
  · have hunif :
        channelMutualInfo (PMF.uniformFintype (Fin 1 → Fin 2))
            (wordDeletionChannel (Fin 2) 1 d hd0 hd1) =
          1 - d := by
      rw [channelMutualInfo_wordDeletionChannel_one_fin_two d hd0 hd1]
      have hent_eq : pmfEntropyBase 2 (PMF.uniformFintype (Fin 1 → Fin 2)) = 1 := by
        rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
          (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin 1 → Fin 2))).mpr rfl,
          hcard, Nat.cast_ofNat, div_self hlog2_pos.ne']
      rw [hent_eq, mul_one]
    rw [← hunif]
    exact channelMutualInfo_le_infoCapacity (PMF.uniformFintype (Fin 1 → Fin 2)) _

/-- Non-vacuity benchmark witness on `Fin 2`: at `n = 1` and `d = 1 / 2`, the per-symbol
capacity satisfies `0 < deletionPerSymbolCapacity (Fin 2) 1 (1 / 2) _ _ ≤ 1 / 2`. -/
theorem wordDeletionChannel_fin_two_one_half_capacity :
    0 < deletionPerSymbolCapacity (Fin 2) 1 (1 / 2) (by norm_num) (by norm_num) ∧
      deletionPerSymbolCapacity (Fin 2) 1 (1 / 2) (by norm_num) (by norm_num) ≤ 1 / 2 := by
  have hval :
      deletionPerSymbolCapacity (Fin 2) 1 (1 / 2) (by norm_num) (by norm_num) = 1 / 2 := by
    rw [deletionPerSymbolCapacity, infoCapacity_wordDeletionChannel_one_fin_two]
    norm_num
  rw [hval]
  constructor <;> norm_num

/-- Non-vacuity witness on `Fin 2`: at `n = 1` and `d = 1 / 2`, the per-symbol deletion capacity
lies strictly in `(0, 1)`. -/
theorem exists_wordDeletionChannel_capacity_pos_lt :
    0 < deletionPerSymbolCapacity (Fin 2) 1 (1 / 2) (by norm_num) (by norm_num) ∧
      deletionPerSymbolCapacity (Fin 2) 1 (1 / 2) (by norm_num) (by norm_num) < 1 := by
  have hval :
      deletionPerSymbolCapacity (Fin 2) 1 (1 / 2) (by norm_num) (by norm_num) = 1 / 2 := by
    rw [deletionPerSymbolCapacity, infoCapacity_wordDeletionChannel_one_fin_two]
    norm_num
  rw [hval]
  constructor <;> norm_num

end BenchmarkWitness

end PaperLib.InformationTheory

end
