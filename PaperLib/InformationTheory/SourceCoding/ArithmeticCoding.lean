module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Data.List.OfFn
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Base-$b$ Softmax, Shannon–Fano–Elias Interval Coding, and Causal Source Duality

This module develops base-$b$ log-sum-exp and softmax probability distributions, complete binary
prefix codes and their sequential context-dependent compositions, Shannon–Fano–Elias dyadic
interval coding, and the prediction–compression duality for causal sequential probability
processes:

1. **Base-$b$ log-sum-exp, softmax, and finite softmax `PMF`s**: `PaperLib.Finset.logSumExpBase`
   and `PaperLib.Finset.softmaxBase` with base-$b$ shift, ratio, and monotonicity properties,
   together with the normalized finite probability mass functions `PaperLib.PMF.ofSoftmax` and
   `PaperLib.PMF.ofSoftmaxBase`.
2. **Complete binary prefix codes and sequential composition**: Kraft-equality prefix codes
   (`PaperLib.InformationTheory.IsCompletePrefixCode`), stateless block concatenation
   (`PaperLib.InformationTheory.iterEncode`), and context-dependent sequential prefix encoding
   (`PaperLib.InformationTheory.seqIterEncodeAux`, `PaperLib.InformationTheory.seqIterEncode`)
   with global injectivity over nontrivial alphabets.
3. **Shannon–Fano–Elias dyadic interval coding**: dyadic ceiling lengths
   `PaperLib.InformationTheory.shannonFanoEliasLength`, Kraft half-sum bound, dyadic subinterval
   containment (`PaperLib.InformationTheory.dyadicInterval_subset_Ico`), and binary prefix-free /
   uniquely decodable existence with pointwise and expected $H_2(p) + 2$ redundancy bounds.
4. **Causal sequential sources and prediction–compression duality**: causal conditional kernels
   `PaperLib.InformationTheory.CausalSource`, sequence prefixes
   `PaperLib.InformationTheory.seqPrefix`, joint trajectory laws
   `PaperLib.InformationTheory.CausalSource.seqPMF`, empirical cross-entropy rates in nats and
   bits (`crossEntropyRate`, `crossEntropyRateBits`), induced softmax sources from complete prefix
   codes (`ofCompletePrefixCode`), and sequential block-code achievability within $2 / n$ bits per
   symbol.
5. **Concrete positive and negative witnesses**: complete ternary Huffman-tree prefix code on
   `Fin 3`, strict $> H_2(p) + 1$ Shannon–Fano–Elias redundancy on `Bool`, and an incomplete
   prefix-free binary code on `Bool`.

## Main declarations

- `PaperLib.Finset.logSumExpBase`, `PaperLib.Finset.logSumExpBase_def`,
  `PaperLib.Finset.logSumExpBase_empty`, `PaperLib.Finset.logSumExpBase_singleton`,
  `PaperLib.Finset.logSumExpBase_add_const`, `PaperLib.Finset.le_logSumExpBase`:
  base-$b$ finite log-sum-exp functional and its basic shift and lower-bound properties.
- `PaperLib.Finset.softmaxBase`, `PaperLib.Finset.softmaxBase_def`,
  `PaperLib.Finset.softmaxBase_apply`, `PaperLib.Finset.softmaxBase_empty`,
  `PaperLib.Finset.softmaxBase_nonneg`, `PaperLib.Finset.softmaxBase_pos`,
  `PaperLib.Finset.softmaxBase_le_one`, `PaperLib.Finset.sum_softmaxBase`,
  `PaperLib.Finset.logb_softmaxBase`, `PaperLib.Finset.softmaxBase_add_const`,
  `PaperLib.Finset.softmaxBase_eq_softmax`, `PaperLib.Finset.softmaxBase_ratio_eq`,
  `PaperLib.Finset.softmaxBase_ratio_lt_of_lt`: base-$b$ softmax weights and pairwise ratio
  identities.
- `PaperLib.PMF.ofSoftmax`, `PaperLib.PMF.ofSoftmax_def`, `PaperLib.PMF.ofSoftmax_apply`,
  `PaperLib.PMF.ofSoftmax_ne_zero`, `PaperLib.PMF.toReal_ofSoftmax_apply`,
  `PaperLib.PMF.ofSoftmax_add_const`, `PaperLib.PMF.ofSoftmaxBase`,
  `PaperLib.PMF.ofSoftmaxBase_def`, `PaperLib.PMF.ofSoftmaxBase_apply`,
  `PaperLib.PMF.ofSoftmaxBase_ne_zero`, `PaperLib.PMF.toReal_ofSoftmaxBase_apply`,
  `PaperLib.PMF.ofSoftmaxBase_add_const`, `PaperLib.PMF.ofSoftmaxBase_exp_one`:
  finite softmax probability mass functions in natural and arbitrary positive bases.
- `PaperLib.InformationTheory.IsCompletePrefixCode`,
  `PaperLib.InformationTheory.isCompletePrefixCode_def`,
  `PaperLib.InformationTheory.isCompletePrefixCode_iff`,
  `PaperLib.InformationTheory.IsCompletePrefixCode.isPrefixFreeCode`,
  `PaperLib.InformationTheory.IsCompletePrefixCode.sum_pow_length_eq_one`,
  `PaperLib.InformationTheory.iterEncode`, `PaperLib.InformationTheory.iterEncode_def`,
  `PaperLib.InformationTheory.iterEncode_nil`, `PaperLib.InformationTheory.iterEncode_cons`,
  `PaperLib.InformationTheory.iterEncode_append`, `PaperLib.InformationTheory.length_iterEncode`,
  `PaperLib.InformationTheory.IsPrefixFreeCode.iterEncode_injective`,
  `PaperLib.InformationTheory.seqIterEncodeAux`, `PaperLib.InformationTheory.seqIterEncode`,
  `PaperLib.InformationTheory.seqIterEncode_def`, `PaperLib.InformationTheory.seqIterEncode_nil`,
  `PaperLib.InformationTheory.seqIterEncode_append_singleton`,
  `PaperLib.InformationTheory.length_seqIterEncode_append_singleton`,
  `PaperLib.InformationTheory.seqIterEncode_injective`: complete binary prefix codes and
  sequential concatenation encoders.
- `PaperLib.InformationTheory.shannonFanoEliasLength`,
  `PaperLib.InformationTheory.shannonFanoEliasLength_def`,
  `PaperLib.InformationTheory.shannonFanoEliasLength_of_eq_zero`,
  `PaperLib.InformationTheory.shannonFanoEliasLength_of_ne_zero`,
  `PaperLib.InformationTheory.one_le_shannonFanoEliasLength_of_ne_zero`,
  `PaperLib.InformationTheory.shannonFanoEliasLength_lt_neg_logb_add_two`,
  `PaperLib.InformationTheory.sum_one_div_two_pow_shannonFanoEliasLength_le_half`,
  `PaperLib.InformationTheory.dyadicInterval_subset_Ico`,
  `PaperLib.InformationTheory.exists_isPrefixFreeCode_dyadic_bounds`,
  `PaperLib.InformationTheory.exists_isUniquelyDecodableCode_dyadic_bounds`: Shannon–Fano–Elias
  dyadic interval coding and redundancy bounds.
- `PaperLib.InformationTheory.CausalSource`, `PaperLib.InformationTheory.seqPrefix`,
  `PaperLib.InformationTheory.seqPrefix_def`, `PaperLib.InformationTheory.seqPrefix_zero`,
  `PaperLib.InformationTheory.length_seqPrefix`, `PaperLib.InformationTheory.seqPrefix_snoc`,
  `PaperLib.InformationTheory.CausalSource.seqPMF`,
  `PaperLib.InformationTheory.CausalSource.seqPMF_zero`,
  `PaperLib.InformationTheory.CausalSource.seqPMF_succ`,
  `PaperLib.InformationTheory.CausalSource.toReal_seqPMF_apply`,
  `PaperLib.InformationTheory.CausalSource.seqPMF_ne_zero_iff`,
  `PaperLib.InformationTheory.CausalSource.crossEntropyRate`,
  `PaperLib.InformationTheory.CausalSource.crossEntropyRate_def`,
  `PaperLib.InformationTheory.CausalSource.crossEntropyRateBits`,
  `PaperLib.InformationTheory.CausalSource.crossEntropyRateBits_def`,
  `PaperLib.InformationTheory.CausalSource.crossEntropyRateBits_eq_div_log_two`,
  `PaperLib.InformationTheory.CausalSource.crossEntropyRate_nonneg`,
  `PaperLib.InformationTheory.CausalSource.crossEntropyRateBits_nonneg`,
  `PaperLib.InformationTheory.CausalSource.neg_logb_seqPMF_div_eq_crossEntropyRateBits`,
  `PaperLib.InformationTheory.CausalSource.ofCompletePrefixCode`,
  `PaperLib.InformationTheory.CausalSource.toReal_ofCompletePrefixCode_apply`,
  `PaperLib.InformationTheory.CausalSource.crossEntropyRateBits_ofCompletePrefixCode`,
  `PaperLib.InformationTheory.CausalSource.exists_isPrefixFreeCode_rate_le_add_two_div`: causal
  sources, cross-entropy rates, and prediction–compression duality.
- `PaperLib.InformationTheory.exists_fin_three_isCompletePrefixCode`,
  `PaperLib.InformationTheory.exists_bool_shannonFanoElias_strict_gt_one`,
  `PaperLib.InformationTheory.exists_bool_not_isCompletePrefixCode`: concrete positive and negative
  witnesses.

## References

* Antonio A. Ginart, Naveen Kodali, Jason Lee, Caiming Xiong, Silvio Savarese, et al., *LZ
  Penalty: An information-theoretic repetition penalty for autoregressive language models*,
  arXiv:2504.20131 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal

namespace PaperLib.Finset

section BaseLogSumExp

open _root_.Finset

variable {ι : Type*}

/-- The base-$b$ finite log-sum-exp functional $\log_b \sum_{i \in s} b^{f(i)}$ of `f : ι → ℝ`
over a finite set `s : Finset ι`. On `s = ∅` it evaluates to `Real.logb b 0 = 0`; shift and
lower-bound statements guard against this boundary with `s.Nonempty` or `i ∈ s`. -/
noncomputable def logSumExpBase (b : ℝ) (s : Finset ι) (f : ι → ℝ) : ℝ :=
  Real.logb b (∑ i ∈ s, b ^ f i)

/-- The base-$b$ softmax weight $b^{f(i)} / \sum_{j \in s} b^{f(j)}$ associated with potential
`f : ι → ℝ` on `s : Finset ι`. On `s = ∅` it evaluates to `0`. -/
noncomputable def softmaxBase (b : ℝ) (s : Finset ι) (f : ι → ℝ) (i : ι) : ℝ :=
  b ^ f i / ∑ j ∈ s, b ^ f j

/-- Definitional expansion of `PaperLib.Finset.logSumExpBase`. -/
lemma logSumExpBase_def (b : ℝ) (s : Finset ι) (f : ι → ℝ) :
    logSumExpBase b s f = Real.logb b (∑ i ∈ s, b ^ f i) := by
  rw [logSumExpBase]

/-- On the empty `Finset`, `PaperLib.Finset.logSumExpBase` evaluates to `0`. -/
@[simp, grind =]
lemma logSumExpBase_empty (b : ℝ) (f : ι → ℝ) : logSumExpBase b ∅ f = 0 := by
  simp [logSumExpBase_def]

/-- On a singleton `{a}`, `PaperLib.Finset.logSumExpBase b {a} f` evaluates to `f a` when
`1 < b`. -/
theorem logSumExpBase_singleton {b : ℝ} (hb : 1 < b) (a : ι) (f : ι → ℝ) :
    logSumExpBase b {a} f = f a := by
  simp [logSumExpBase_def, Real.logb_rpow (zero_lt_one.trans hb) hb.ne']

/-- Adding a constant `c` to every value of `f` shifts `logSumExpBase b s` by `c` when `1 < b`
and `s` is nonempty. -/
theorem logSumExpBase_add_const {b : ℝ} (hb : 1 < b) {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) (c : ℝ) :
    logSumExpBase b s (fun i ↦ f i + c) = logSumExpBase b s f + c := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hsum_pos : 0 < ∑ i ∈ s, b ^ f i := sum_pos (fun i _ ↦ Real.rpow_pos_of_pos hb_pos (f i)) hs
  have hfac : ∑ i ∈ s, b ^ (f i + c) = (∑ i ∈ s, b ^ f i) * b ^ c := by
    simp_rw [Real.rpow_add hb_pos, ← sum_mul]
  rw [logSumExpBase_def, hfac, Real.logb_mul hsum_pos.ne' (Real.rpow_pos_of_pos hb_pos c).ne',
    Real.logb_rpow hb_pos hb.ne', ← logSumExpBase_def]

/-- Every value `f i` at a member `i ∈ s` is bounded above by `logSumExpBase b s f` for `1 < b`. -/
theorem le_logSumExpBase {b : ℝ} (hb : 1 < b) {s : Finset ι} (f : ι → ℝ) {i : ι} (hi : i ∈ s) :
    f i ≤ logSumExpBase b s f := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  rw [logSumExpBase_def, ← Real.logb_rpow hb_pos hb.ne' (x := f i)]
  exact Real.logb_le_logb_of_le hb (Real.rpow_pos_of_pos hb_pos (f i))
    (single_le_sum (fun j _ ↦ Real.rpow_nonneg hb_pos.le (f j)) hi)

/-- Function-level definitional expansion of `PaperLib.Finset.softmaxBase`. -/
lemma softmaxBase_def (b : ℝ) (s : Finset ι) (f : ι → ℝ) :
    softmaxBase b s f = fun i ↦ b ^ f i / ∑ j ∈ s, b ^ f j := by
  funext i
  rw [softmaxBase]

/-- Pointwise evaluation formula for `PaperLib.Finset.softmaxBase`. -/
lemma softmaxBase_apply (b : ℝ) (s : Finset ι) (f : ι → ℝ) (i : ι) :
    softmaxBase b s f i = b ^ f i / ∑ j ∈ s, b ^ f j := by
  rw [softmaxBase]

/-- On the empty `Finset`, `PaperLib.Finset.softmaxBase` is identically `0`. -/
@[simp, grind =]
lemma softmaxBase_empty (b : ℝ) (f : ι → ℝ) : softmaxBase b ∅ f = 0 := by
  ext i
  simp [softmaxBase_apply]

/-- Base-$b$ softmax weights are nonnegative whenever `0 ≤ b`. -/
theorem softmaxBase_nonneg {b : ℝ} (hb : 0 ≤ b) (s : Finset ι) (f : ι → ℝ) (i : ι) :
    0 ≤ softmaxBase b s f i :=
  div_nonneg (Real.rpow_nonneg hb (f i)) (sum_nonneg fun j _ ↦ Real.rpow_nonneg hb (f j))

/-- On a nonempty finite set `s` with `0 < b`, every base-$b$ softmax weight is strictly
positive. -/
theorem softmaxBase_pos {b : ℝ} (hb : 0 < b) {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ)
    (i : ι) :
    0 < softmaxBase b s f i :=
  div_pos (Real.rpow_pos_of_pos hb (f i)) (sum_pos (fun j _ ↦ Real.rpow_pos_of_pos hb (f j)) hs)

/-- At every member `i ∈ s`, the base-$b$ softmax weight is at most `1` when `0 ≤ b`. -/
theorem softmaxBase_le_one {b : ℝ} (hb : 0 ≤ b) {s : Finset ι} (f : ι → ℝ) {i : ι} (hi : i ∈ s) :
    softmaxBase b s f i ≤ 1 :=
  div_le_one_of_le₀ (single_le_sum (fun j _ ↦ Real.rpow_nonneg hb (f j)) hi)
    (sum_nonneg fun j _ ↦ Real.rpow_nonneg hb (f j))

/-- Base-$b$ softmax weights sum to `1` over any nonempty finite set `s` when `0 < b`. -/
@[simp, grind =]
theorem sum_softmaxBase {b : ℝ} (hb : 0 < b) {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    ∑ i ∈ s, softmaxBase b s f i = 1 := by
  simp_rw [softmaxBase_apply, ← sum_div]
  exact div_self (sum_pos (fun j _ ↦ Real.rpow_pos_of_pos hb (f j)) hs).ne'

/-- On a nonempty finite set `s` with `1 < b`, `Real.logb b (softmaxBase b s f i)` equals
`f i - logSumExpBase b s f`. -/
theorem logb_softmaxBase {b : ℝ} (hb : 1 < b) {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ)
    (i : ι) :
    Real.logb b (softmaxBase b s f i) = f i - logSumExpBase b s f := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  rw [softmaxBase_apply, logSumExpBase_def,
    Real.logb_div (Real.rpow_pos_of_pos hb_pos (f i)).ne'
      (sum_pos (fun j _ ↦ Real.rpow_pos_of_pos hb_pos (f j)) hs).ne',
    Real.logb_rpow hb_pos hb.ne']

/-- For `0 < b`, `PaperLib.Finset.softmaxBase b s` is invariant under adding a constant shift
`c`. -/
@[simp]
theorem softmaxBase_add_const {b : ℝ} (hb : 0 < b) (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    softmaxBase b s (fun j ↦ f j + c) = softmaxBase b s f := by
  ext i
  simp only [softmaxBase_apply, Real.rpow_add hb, ← sum_mul]
  exact mul_div_mul_right _ _ (Real.rpow_pos_of_pos hb c).ne'

/-- For `0 < b`, `PaperLib.Finset.softmaxBase b s f` coincides with `s.softmax` at potential
`fun j ↦ Real.log b * f j`. -/
theorem softmaxBase_eq_softmax {b : ℝ} (hb : 0 < b) (s : Finset ι) (f : ι → ℝ) :
    softmaxBase b s f = s.softmax (fun j ↦ Real.log b * f j) := by
  ext i
  simp only [softmaxBase_apply, softmax_apply, Real.rpow_def_of_pos hb]

/-- Pairwise ratio identity for base-$b$ softmax weights on a nonempty finite set `s` with
`0 < b`: `softmaxBase b s f i / softmaxBase b s f j = b ^ (f i - f j)`. -/
theorem softmaxBase_ratio_eq {b : ℝ} (hb : 0 < b) {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) (i j : ι) :
    softmaxBase b s f i / softmaxBase b s f j = b ^ (f i - f j) := by
  have hZ : (∑ k ∈ s, b ^ f k) ≠ 0 := (sum_pos (fun k _ ↦ Real.rpow_pos_of_pos hb (f k)) hs).ne'
  rw [softmaxBase_apply, softmaxBase_apply, div_div_div_cancel_right₀ hZ, ← Real.rpow_sub hb]

/-- Strict monotonicity of pairwise base-$b$ softmax ratios when `1 < b` and `s` is nonempty:
`f i < f j` implies `softmaxBase b s f i / softmaxBase b s f j < 1`. -/
theorem softmaxBase_ratio_lt_of_lt {b : ℝ} (hb : 1 < b) {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} {i j : ι} (hij : f i < f j) :
    softmaxBase b s f i / softmaxBase b s f j < 1 := by
  rw [softmaxBase_ratio_eq (zero_lt_one.trans hb) hs]
  exact Real.rpow_lt_one_of_one_lt_of_neg hb (sub_neg.mpr hij)

end BaseLogSumExp

end PaperLib.Finset

namespace PaperLib.PMF

section SoftmaxPMF

open _root_.PMF

variable {V : Type*}

/-- Finite softmax probability mass function on a nonempty finite type `V` induced by log-potentials
`ℓ : V → ℝ`. -/
noncomputable def ofSoftmax [Fintype V] [Nonempty V] (ℓ : V → ℝ) : PMF V :=
  _root_.PMF.ofFintype (fun i ↦ ENNReal.ofReal (_root_.Finset.univ.softmax ℓ i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        _root_.Finset.softmax_nonneg _root_.Finset.univ ℓ i,
      _root_.Finset.sum_softmax _root_.Finset.univ_nonempty ℓ, ENNReal.ofReal_one])

/-- Definitional unfolding of `PaperLib.PMF.ofSoftmax`. -/
lemma ofSoftmax_def [Fintype V] [Nonempty V] (ℓ : V → ℝ) :
    ofSoftmax ℓ = _root_.PMF.ofFintype (fun i ↦ ENNReal.ofReal (_root_.Finset.univ.softmax ℓ i)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
          _root_.Finset.softmax_nonneg _root_.Finset.univ ℓ i,
        _root_.Finset.sum_softmax _root_.Finset.univ_nonempty ℓ, ENNReal.ofReal_one]) := by
  rw [ofSoftmax]

/-- Pointwise evaluation of `PaperLib.PMF.ofSoftmax ℓ` at `i : V`. -/
@[simp, grind =]
lemma ofSoftmax_apply [Fintype V] [Nonempty V] (ℓ : V → ℝ) (i : V) :
    ofSoftmax ℓ i = ENNReal.ofReal (_root_.Finset.univ.softmax ℓ i) := by
  rw [ofSoftmax_def]
  rfl

/-- Every atom `i : V` has strictly nonzero mass under `PaperLib.PMF.ofSoftmax ℓ`. -/
theorem ofSoftmax_ne_zero [Fintype V] [Nonempty V] (ℓ : V → ℝ) (i : V) :
    ofSoftmax ℓ i ≠ 0 := by
  rw [ofSoftmax_apply]
  exact (ENNReal.ofReal_pos.mpr (_root_.Finset.softmax_pos _root_.Finset.univ_nonempty ℓ i)).ne'

/-- Real probability mass `(PaperLib.PMF.ofSoftmax ℓ i).toReal` equals `Finset.univ.softmax ℓ i`. -/
theorem toReal_ofSoftmax_apply [Fintype V] [Nonempty V] (ℓ : V → ℝ) (i : V) :
    (ofSoftmax ℓ i).toReal = _root_.Finset.univ.softmax ℓ i := by
  rw [ofSoftmax_apply, ENNReal.toReal_ofReal (_root_.Finset.softmax_nonneg _root_.Finset.univ ℓ i)]

/-- `PaperLib.PMF.ofSoftmax` is invariant under adding a constant `c` to every log-potential. -/
@[simp]
theorem ofSoftmax_add_const [Fintype V] [Nonempty V] (ℓ : V → ℝ) (c : ℝ) :
    ofSoftmax (fun i ↦ ℓ i + c) = ofSoftmax ℓ := by
  ext i
  simp [_root_.Finset.softmax_add_const]

/-- Finite base-$b$ softmax probability mass function on a nonempty finite type `V` induced by
base-$b$ log-potentials `ℓ : V → ℝ` for `0 < b`. -/
noncomputable def ofSoftmaxBase [Fintype V] [Nonempty V] (b : ℝ) (hb : 0 < b) (ℓ : V → ℝ) :
    PMF V :=
  _root_.PMF.ofFintype (fun i ↦ ENNReal.ofReal (Finset.softmaxBase b _root_.Finset.univ ℓ i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        Finset.softmaxBase_nonneg hb.le _root_.Finset.univ ℓ i,
      Finset.sum_softmaxBase hb _root_.Finset.univ_nonempty ℓ, ENNReal.ofReal_one])

/-- Definitional unfolding of `PaperLib.PMF.ofSoftmaxBase`. -/
lemma ofSoftmaxBase_def [Fintype V] [Nonempty V] (b : ℝ) (hb : 0 < b) (ℓ : V → ℝ) :
    ofSoftmaxBase b hb ℓ =
      _root_.PMF.ofFintype (fun i ↦ ENNReal.ofReal (Finset.softmaxBase b _root_.Finset.univ ℓ i))
        (by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
              Finset.softmaxBase_nonneg hb.le _root_.Finset.univ ℓ i,
            Finset.sum_softmaxBase hb _root_.Finset.univ_nonempty ℓ, ENNReal.ofReal_one]) := by
  rw [ofSoftmaxBase]

/-- Pointwise evaluation of `PaperLib.PMF.ofSoftmaxBase b hb ℓ` at `i : V`. -/
@[simp, grind =]
lemma ofSoftmaxBase_apply [Fintype V] [Nonempty V] (b : ℝ) (hb : 0 < b) (ℓ : V → ℝ) (i : V) :
    ofSoftmaxBase b hb ℓ i = ENNReal.ofReal (Finset.softmaxBase b _root_.Finset.univ ℓ i) := by
  rw [ofSoftmaxBase_def]
  rfl

/-- Every atom `i : V` has strictly nonzero mass under `PaperLib.PMF.ofSoftmaxBase b hb ℓ`. -/
theorem ofSoftmaxBase_ne_zero [Fintype V] [Nonempty V] {b : ℝ} (hb : 0 < b) (ℓ : V → ℝ) (i : V) :
    ofSoftmaxBase b hb ℓ i ≠ 0 := by
  rw [ofSoftmaxBase_apply]
  exact (ENNReal.ofReal_pos.mpr
    (Finset.softmaxBase_pos hb _root_.Finset.univ_nonempty ℓ i)).ne'

/-- Real probability mass `(PaperLib.PMF.ofSoftmaxBase b hb ℓ i).toReal` equals
`PaperLib.Finset.softmaxBase b Finset.univ ℓ i`. -/
theorem toReal_ofSoftmaxBase_apply [Fintype V] [Nonempty V] {b : ℝ} (hb : 0 < b) (ℓ : V → ℝ)
    (i : V) :
    (ofSoftmaxBase b hb ℓ i).toReal = Finset.softmaxBase b _root_.Finset.univ ℓ i := by
  rw [ofSoftmaxBase_apply,
    ENNReal.toReal_ofReal (Finset.softmaxBase_nonneg hb.le _root_.Finset.univ ℓ i)]

/-- `PaperLib.PMF.ofSoftmaxBase` is invariant under adding a constant `c` to every
log-potential. -/
@[simp]
theorem ofSoftmaxBase_add_const [Fintype V] [Nonempty V] {b : ℝ} (hb : 0 < b) (ℓ : V → ℝ)
    (c : ℝ) :
    ofSoftmaxBase b hb (fun i ↦ ℓ i + c) = ofSoftmaxBase b hb ℓ := by
  ext i
  simp [Finset.softmaxBase_add_const hb]

/-- In base `Real.exp 1`, `PaperLib.PMF.ofSoftmaxBase` coincides with
`PaperLib.PMF.ofSoftmax`. -/
theorem ofSoftmaxBase_exp_one [Fintype V] [Nonempty V] (ℓ : V → ℝ) :
    ofSoftmaxBase (Real.exp 1) (Real.exp_pos 1) ℓ = ofSoftmax ℓ := by
  ext i
  simp [Finset.softmaxBase_apply, _root_.Finset.softmax_apply, Real.exp_one_rpow]

end SoftmaxPMF

end PaperLib.PMF

namespace PaperLib.InformationTheory

open _root_.InformationTheory

/-! ### Complete binary prefix codes and sequential composition -/

section CompletePrefixCodes

/-- A binary code `c : X → List Bool` is a complete prefix code if it is an injective prefix-free
code (`IsPrefixFreeCode c`) satisfying Kraft's equality $\sum_{x \in X} 2^{-|c(x)|} = 1$. -/
def IsCompletePrefixCode {X : Type*} [Fintype X] (c : X → List Bool) : Prop :=
  IsPrefixFreeCode c ∧ ∑ x : X, (1 / 2 : ℝ) ^ (c x).length = 1

/-- Definitional unfolding of `PaperLib.InformationTheory.IsCompletePrefixCode`. -/
lemma isCompletePrefixCode_def {X : Type*} [Fintype X] (c : X → List Bool) :
    IsCompletePrefixCode c =
      (IsPrefixFreeCode c ∧ ∑ x : X, (1 / 2 : ℝ) ^ (c x).length = 1) := by
  rw [IsCompletePrefixCode]

/-- Equivalence characterization of `PaperLib.InformationTheory.IsCompletePrefixCode`. -/
@[simp, grind =]
lemma isCompletePrefixCode_iff {X : Type*} [Fintype X] {c : X → List Bool} :
    IsCompletePrefixCode c ↔
      IsPrefixFreeCode c ∧ ∑ x : X, (1 / 2 : ℝ) ^ (c x).length = 1 := by
  rw [isCompletePrefixCode_def]

/-- Every complete prefix code is an injective prefix-free code. -/
lemma IsCompletePrefixCode.isPrefixFreeCode {X : Type*} [Fintype X] {c : X → List Bool}
    (hc : IsCompletePrefixCode c) : IsPrefixFreeCode c :=
  hc.1

/-- Every complete prefix code satisfies Kraft's equality $\sum_{x \in X} 2^{-|c(x)|} = 1$. -/
lemma IsCompletePrefixCode.sum_pow_length_eq_one {X : Type*} [Fintype X] {c : X → List Bool}
    (hc : IsCompletePrefixCode c) : ∑ x : X, (1 / 2 : ℝ) ^ (c x).length = 1 :=
  hc.2

/-- Stateless block concatenation encoder `iterEncode c xs = (xs.map c).flatten`. -/
def iterEncode {X : Type*} (c : X → List Bool) (xs : List X) : List Bool :=
  (xs.map c).flatten

/-- Definitional unfolding of `PaperLib.InformationTheory.iterEncode`. -/
lemma iterEncode_def {X : Type*} (c : X → List Bool) (xs : List X) :
    iterEncode c xs = (xs.map c).flatten := by
  rw [iterEncode]

/-- Encoding the empty symbol list yields the empty bit string. -/
@[simp, grind =]
lemma iterEncode_nil {X : Type*} (c : X → List Bool) : iterEncode c [] = [] := by
  simp [iterEncode_def]

/-- Encoding `x :: xs` prepends `c x` to `iterEncode c xs`. -/
@[simp, grind =]
lemma iterEncode_cons {X : Type*} (c : X → List Bool) (x : X) (xs : List X) :
    iterEncode c (x :: xs) = c x ++ iterEncode c xs := by
  simp [iterEncode_def]

/-- `iterEncode c` distributes over list concatenation `++`. -/
@[simp]
theorem iterEncode_append {X : Type*} (c : X → List Bool) (xs ys : List X) :
    iterEncode c (xs ++ ys) = iterEncode c xs ++ iterEncode c ys := by
  simp [iterEncode_def]

/-- The bit length of `iterEncode c xs` is the sum of codeword lengths `(c x).length` along
`xs`. -/
theorem length_iterEncode {X : Type*} (c : X → List Bool) (xs : List X) :
    (iterEncode c xs).length = (xs.map fun x ↦ (c x).length).sum := by
  simp [iterEncode_def, List.length_flatten, List.map_map, Function.comp_def]

/-- On a nontrivial source alphabet `X`, `iterEncode c` is injective for every injective
prefix-free code `c`. -/
theorem IsPrefixFreeCode.iterEncode_injective {X : Type*} [Nontrivial X]
    {c : X → List Bool} (hc : IsPrefixFreeCode c) :
    Function.Injective (iterEncode c) := by
  intro xs ys hxy
  have hud : IsUniquelyDecodable (Set.range c) :=
    hc.isUniquelyDecodableCode.isUniquelyDecodable_range
  have hmap : xs.map c = ys.map c :=
    hud (xs.map c) (ys.map c)
      (fun w hw ↦ by rcases List.mem_map.mp hw with ⟨x, _, rfl⟩; exact ⟨x, rfl⟩)
      (fun w hw ↦ by rcases List.mem_map.mp hw with ⟨y, _, rfl⟩; exact ⟨y, rfl⟩)
      hxy
  exact List.map_injective_iff.mpr hc.injective hmap

/-- Auxiliary context-accumulating sequential encoder for a history-dependent family of binary
codes `dc : List X → X → List Bool`. -/
def seqIterEncodeAux {X : Type*} (dc : List X → X → List Bool) :
    List X → List X → List Bool
  | _, [] => []
  | ctx, x :: xs => dc ctx x ++ seqIterEncodeAux dc (ctx ++ [x]) xs

/-- Context-dependent sequential binary encoder starting from the empty context `[]`. -/
def seqIterEncode {X : Type*} (dc : List X → X → List Bool) (xs : List X) : List Bool :=
  seqIterEncodeAux dc [] xs

/-- Definitional unfolding of `PaperLib.InformationTheory.seqIterEncode`. -/
lemma seqIterEncode_def {X : Type*} (dc : List X → X → List Bool) (xs : List X) :
    seqIterEncode dc xs = seqIterEncodeAux dc [] xs := by
  rw [seqIterEncode]

/-- Sequential encoding of the empty symbol list yields the empty bit string. -/
@[simp, grind =]
lemma seqIterEncode_nil {X : Type*} (dc : List X → X → List Bool) :
    seqIterEncode dc [] = [] := by
  simp [seqIterEncode_def, seqIterEncodeAux]

private lemma seqIterEncodeAux_append_singleton {X : Type*} (dc : List X → X → List Bool)
    (ctx xs : List X) (x : X) :
    seqIterEncodeAux dc ctx (xs ++ [x]) = seqIterEncodeAux dc ctx xs ++ dc (ctx ++ xs) x := by
  induction xs generalizing ctx with
  | nil => simp [seqIterEncodeAux]
  | cons y ys ih =>
    simp [seqIterEncodeAux, ih (ctx ++ [y])]

/-- Appending a symbol `x` to `xs` appends `dc xs x` to `seqIterEncode dc xs`. -/
@[simp, grind =]
theorem seqIterEncode_append_singleton {X : Type*} (dc : List X → X → List Bool)
    (xs : List X) (x : X) :
    seqIterEncode dc (xs ++ [x]) = seqIterEncode dc xs ++ dc xs x := by
  simpa [seqIterEncode_def] using seqIterEncodeAux_append_singleton dc [] xs x

/-- Bit-length recurrence for `seqIterEncode dc (xs ++ [x])`. -/
theorem length_seqIterEncode_append_singleton {X : Type*} (dc : List X → X → List Bool)
    (xs : List X) (x : X) :
    (seqIterEncode dc (xs ++ [x])).length = (seqIterEncode dc xs).length + (dc xs x).length := by
  simp

private lemma seqIterEncodeAux_injective {X : Type*} [Nontrivial X]
    {dc : List X → X → List Bool} (hdc : ∀ ctx : List X, IsPrefixFreeCode (dc ctx)) :
    ∀ (ctx xs ys : List X), seqIterEncodeAux dc ctx xs = seqIterEncodeAux dc ctx ys → xs = ys
  | _, [], [], _ => rfl
  | ctx, [], y :: ys, h => by
    simp only [seqIterEncodeAux, List.nil_eq, List.append_eq_nil_iff] at h
    exact False.elim ((hdc ctx).ne_nil y h.1)
  | ctx, x :: xs, [], h => by
    simp only [seqIterEncodeAux, List.append_eq_nil_iff] at h
    exact False.elim ((hdc ctx).ne_nil x h.1)
  | ctx, x :: xs, y :: ys, h => by
    simp only [seqIterEncodeAux] at h
    have hxy : x = y := by
      rcases List.append_eq_append_iff.mp h with ⟨t, ht, -⟩ | ⟨t, ht, -⟩
      · exact isPrefixFreeCode_iff_forall_prefix.mp (hdc ctx) x y ⟨t, ht.symm⟩
      · exact (isPrefixFreeCode_iff_forall_prefix.mp (hdc ctx) y x ⟨t, ht.symm⟩).symm
    subst hxy
    have htl := List.append_cancel_left h
    exact congrArg (x :: ·) (seqIterEncodeAux_injective hdc (ctx ++ [x]) xs ys htl)

/-- On a nontrivial source alphabet `X`, `seqIterEncode dc` is globally injective whenever `dc ctx`
is an injective prefix-free code in every context `ctx`. -/
theorem seqIterEncode_injective {X : Type*} [Nontrivial X] {dc : List X → X → List Bool}
    (hdc : ∀ ctx : List X, IsPrefixFreeCode (dc ctx)) :
    Function.Injective (seqIterEncode dc) :=
  fun xs ys h ↦ seqIterEncodeAux_injective hdc [] xs ys h

end CompletePrefixCodes

/-! ### Shannon–Fano–Elias dyadic interval coding -/

section ShannonFanoElias

variable {Ω : Type*}

/-- Shannon–Fano–Elias dyadic codeword length $\lceil -\log_2 p(x) \rceil + 1$ for $p(x) > 0$
(and $0$ at $p(x) = 0$). -/
noncomputable def shannonFanoEliasLength (p : PMF Ω) (x : Ω) : ℕ := by
  classical exact if p x = 0 then 0 else ⌈-Real.logb 2 (p x).toReal⌉₊ + 1

/-- Definitional unfolding of `PaperLib.InformationTheory.shannonFanoEliasLength`. -/
lemma shannonFanoEliasLength_def (p : PMF Ω) (x : Ω) :
    shannonFanoEliasLength p x =
      by classical exact if p x = 0 then 0 else ⌈-Real.logb 2 (p x).toReal⌉₊ + 1 := by
  rw [shannonFanoEliasLength]

/-- At zero-probability atoms `p x = 0`, `shannonFanoEliasLength p x = 0`. -/
@[simp]
lemma shannonFanoEliasLength_of_eq_zero {p : PMF Ω} {x : Ω} (hx : p x = 0) :
    shannonFanoEliasLength p x = 0 := by
  simp [shannonFanoEliasLength, hx]

/-- At positive-probability atoms `p x ≠ 0`, `shannonFanoEliasLength p x` equals
`⌈-Real.logb 2 (p x).toReal⌉₊ + 1`. -/
lemma shannonFanoEliasLength_of_ne_zero {p : PMF Ω} {x : Ω} (hx : p x ≠ 0) :
    shannonFanoEliasLength p x = ⌈-Real.logb 2 (p x).toReal⌉₊ + 1 := by
  simp [shannonFanoEliasLength, hx]

/-- At positive-probability atoms `p x ≠ 0`, `1 ≤ shannonFanoEliasLength p x`. -/
theorem one_le_shannonFanoEliasLength_of_ne_zero {p : PMF Ω} {x : Ω} (hx : p x ≠ 0) :
    1 ≤ shannonFanoEliasLength p x := by
  rw [shannonFanoEliasLength_of_ne_zero hx]
  omega

/-- Pointwise Shannon–Fano–Elias length upper bound: for `p x ≠ 0`,
`shannonFanoEliasLength p x < -Real.logb 2 (p x).toReal + 2`. -/
theorem shannonFanoEliasLength_lt_neg_logb_add_two {p : PMF Ω} {x : Ω} (hx : p x ≠ 0) :
    (shannonFanoEliasLength p x : ℝ) < -Real.logb 2 (p x).toReal + 2 := by
  have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hx (p.apply_ne_top x)
  have hpx_le1 : (p x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)
  have hnn : 0 ≤ -Real.logb 2 (p x).toReal :=
    neg_nonneg.mpr (Real.logb_nonpos (by norm_num) hpx_pos.le hpx_le1)
  rw [shannonFanoEliasLength_of_ne_zero hx, Nat.cast_add, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one hnn]

private lemma one_div_two_pow_shannonFanoEliasLength_le {p : PMF Ω} {x : Ω} (hx : p x ≠ 0) :
    (1 / 2 : ℝ) ^ shannonFanoEliasLength p x ≤ (p x).toReal / 2 := by
  have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hx (p.apply_ne_top x)
  rw [shannonFanoEliasLength_of_ne_zero hx]
  set k := ⌈-Real.logb 2 (p x).toReal⌉₊
  have hk : -Real.logb 2 (p x).toReal ≤ (k : ℝ) := Nat.le_ceil _
  have hrpow : (2 : ℝ) ^ (-(k : ℝ)) ≤ (p x).toReal := by
    calc
      (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ Real.logb 2 (p x).toReal :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (p x).toReal := Real.rpow_logb (by norm_num) (by norm_num) hpx_pos
  have hpow : (1 / 2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (-(k : ℝ)) / 2 := by
    rw [pow_succ, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow, div_eq_mul_inv]
  linarith

/-- On a finite alphabet with full support `∀ x, p x ≠ 0`, the binary Kraft sum of
`shannonFanoEliasLength p` is at most `1 / 2`. -/
theorem sum_one_div_two_pow_shannonFanoEliasLength_le_half [Fintype Ω] {p : PMF Ω}
    (hp : ∀ x : Ω, p x ≠ 0) :
    ∑ x : Ω, (1 / 2 : ℝ) ^ shannonFanoEliasLength p x ≤ 1 / 2 := by
  calc
    ∑ x : Ω, (1 / 2 : ℝ) ^ shannonFanoEliasLength p x
      ≤ ∑ x : Ω, (p x).toReal / 2 :=
        Finset.sum_le_sum fun x _ ↦ one_div_two_pow_shannonFanoEliasLength_le (hp x)
    _ = (∑ x : Ω, (p x).toReal) / 2 := (Finset.sum_div _ _ _).symm
    _ = 1 / 2 := by rw [p.sum_toReal_eq_one]

/-- Dyadic interval containment inside `[F, F + w)`: for `0 ≤ F`, `0 < w`, `ℓ : ℕ` with
`(1 / 2 : ℝ) ^ ℓ ≤ w / 2`, and `m := ⌈F * (2 : ℝ) ^ ℓ⌉₊`, the dyadic interval
`[m / 2 ^ ℓ, (m + 1) / 2 ^ ℓ]` lies in `[F, F + w)`. -/
theorem dyadicInterval_subset_Ico {F w : ℝ} (hF : 0 ≤ F) (hw : 0 < w) {ℓ : ℕ}
    (hℓ : (1 / 2 : ℝ) ^ ℓ ≤ w / 2) :
    let m := ⌈F * (2 : ℝ) ^ ℓ⌉₊
    F ≤ (m : ℝ) / (2 : ℝ) ^ ℓ ∧ ((m : ℝ) + 1) / (2 : ℝ) ^ ℓ < F + w := by
  dsimp only
  set m := ⌈F * (2 : ℝ) ^ ℓ⌉₊
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ ℓ := pow_pos (by norm_num) ℓ
  have hprod_nn : 0 ≤ F * (2 : ℝ) ^ ℓ := mul_nonneg hF h2pow.le
  refine ⟨(le_div_iff₀ h2pow).mpr (Nat.le_ceil _), ?_⟩
  have hceil_lt : (m : ℝ) < F * (2 : ℝ) ^ ℓ + 1 := Nat.ceil_lt_add_one hprod_nn
  have hsub : ((m : ℝ) + 1) / (2 : ℝ) ^ ℓ - F < 2 * (1 / 2 : ℝ) ^ ℓ := by
    rw [sub_lt_iff_lt_add', div_lt_iff₀ h2pow]
    have hcancel : (F + 2 * (1 / 2 : ℝ) ^ ℓ) * (2 : ℝ) ^ ℓ = F * (2 : ℝ) ^ ℓ + 2 := by
      rw [add_mul, mul_assoc, ← mul_pow, one_div_mul_cancel (by norm_num), one_pow, mul_one]
    linarith
  have hdiv : (((m : ℝ) + 1) / (2 : ℝ) ^ ℓ - F) / w < 1 := by
    calc
      (((m : ℝ) + 1) / (2 : ℝ) ^ ℓ - F) / w < (2 * (1 / 2 : ℝ) ^ ℓ) / w :=
        div_lt_div_of_pos_right hsub hw
      _ ≤ w / w := div_le_div_of_nonneg_right (by linarith) hw.le
      _ = 1 := div_self hw.ne'
  linarith [(div_lt_one hw).mp hdiv]

private def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | L + 1, n => natToBits L (n / 2) ++ [decide (n % 2 = 1)]

private lemma natToBits_length (L n : ℕ) : (natToBits L n).length = L := by
  induction L generalizing n with
  | zero => rfl
  | succ L ih => simp [natToBits, ih]

private lemma natToBits_eq_iff :
    ∀ {L n₁ n₂ : ℕ}, n₁ < 2 ^ L → n₂ < 2 ^ L →
      (natToBits L n₁ = natToBits L n₂ ↔ n₁ = n₂)
  | 0, n₁, n₂, hn₁, hn₂ => by
    simp only [pow_zero, Nat.lt_one_iff] at hn₁ hn₂
    subst hn₁
    subst hn₂
    simp [natToBits]
  | L + 1, n₁, n₂, hn₁, hn₂ => by
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
    have hd₁ : n₁ / 2 < 2 ^ L := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hn₁)
    have hd₂ : n₂ / 2 < 2 ^ L := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hn₂)
    obtain ⟨hpref, hlast⟩ := List.append_inj h (by simp [natToBits_length])
    have hq : n₁ / 2 = n₂ / 2 := (natToBits_eq_iff hd₁ hd₂).mp hpref
    have hr : decide (n₁ % 2 = 1) = decide (n₂ % 2 = 1) := by simpa using hlast
    have hmod : n₁ % 2 = n₂ % 2 := by
      by_cases h1 : n₁ % 2 = 1 <;> by_cases h2 : n₂ % 2 = 1 <;> simp [h1, h2] at hr <;> omega
    omega

private lemma natToBits_prefix_add (L : ℕ) :
    ∀ (k n : ℕ), natToBits L (n / 2 ^ k) <+: natToBits (L + k) n
  | 0, _ => by simp
  | k + 1, n => by
    have h1 : natToBits L (n / 2 ^ (k + 1)) <+: natToBits (L + k) (n / 2) := by
      simpa [Nat.div_div_eq_div_mul, pow_succ'] using natToBits_prefix_add L k (n / 2)
    exact h1.trans ⟨[decide (n % 2 = 1)], rfl⟩

private lemma natToBits_prefix_iff {L₁ L₂ n₁ n₂ : ℕ} (hn₁ : n₁ < 2 ^ L₁) (hn₂ : n₂ < 2 ^ L₂) :
    natToBits L₁ n₁ <+: natToBits L₂ n₂ ↔ L₁ ≤ L₂ ∧ n₂ / 2 ^ (L₂ - L₁) = n₁ := by
  constructor
  · intro hp
    have hle : L₁ ≤ L₂ := by simpa [natToBits_length] using hp.length_le
    have hp2 : natToBits L₁ (n₂ / 2 ^ (L₂ - L₁)) <+: natToBits L₂ n₂ := by
      simpa [Nat.add_sub_of_le hle] using natToBits_prefix_add L₁ (L₂ - L₁) n₂
    rcases hp with ⟨t₁, ht₁⟩
    rcases hp2 with ⟨t₂, ht₂⟩
    have heq_words := (List.append_inj (ht₂.trans ht₁.symm) (by simp [natToBits_length])).1
    have hlt_div : n₂ / 2 ^ (L₂ - L₁) < 2 ^ L₁ :=
      Nat.div_lt_of_lt_mul (by simpa [← pow_add, Nat.sub_add_cancel hle] using hn₂)
    exact ⟨hle, (natToBits_eq_iff hlt_div hn₁).mp heq_words⟩
  · rintro ⟨hle, rfl⟩
    simpa [Nat.add_sub_of_le hle] using natToBits_prefix_add L₁ (L₂ - L₁) n₂

private lemma dyadic_endpoints_le_of_prefix {L₁ L₂ n₁ n₂ : ℕ} (hn₁ : n₁ < 2 ^ L₁)
    (hn₂ : n₂ < 2 ^ L₂) (hp : natToBits L₁ n₁ <+: natToBits L₂ n₂) :
    (n₁ : ℝ) / (2 : ℝ) ^ L₁ ≤ (n₂ : ℝ) / (2 : ℝ) ^ L₂ ∧
      ((n₂ : ℝ) + 1) / (2 : ℝ) ^ L₂ ≤ ((n₁ : ℝ) + 1) / (2 : ℝ) ^ L₁ := by
  obtain ⟨hle, hdiv⟩ := (natToBits_prefix_iff hn₁ hn₂).mp hp
  set d := L₂ - L₁
  have hL₂ : L₁ + d = L₂ := Nat.add_sub_of_le hle
  have hnat_lo : n₁ * 2 ^ d ≤ n₂ := by
    rw [← hdiv, mul_comm]
    exact Nat.mul_div_le n₂ (2 ^ d)
  have hnat_hi : n₂ + 1 ≤ (n₁ + 1) * 2 ^ d := by
    have hlt : n₂ < (n₁ + 1) * 2 ^ d := (Nat.div_lt_iff_lt_mul (pow_pos (by omega) d)).mp (by omega)
    omega
  have hpow₁ : (0 : ℝ) < (2 : ℝ) ^ L₁ := pow_pos (by norm_num) L₁
  have hpow₂ : (0 : ℝ) < (2 : ℝ) ^ L₂ := pow_pos (by norm_num) L₂
  have hpow_split : (2 : ℝ) ^ L₂ = (2 : ℝ) ^ L₁ * (2 : ℝ) ^ d := by
    rw [← hL₂, pow_add]
  have hreal_lo : (n₁ : ℝ) * (2 : ℝ) ^ d ≤ (n₂ : ℝ) := by exact_mod_cast hnat_lo
  have hreal_hi : (n₂ : ℝ) + 1 ≤ ((n₁ : ℝ) + 1) * (2 : ℝ) ^ d := by exact_mod_cast hnat_hi
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hpow₁ hpow₂, hpow_split]
    calc
      (n₁ : ℝ) * ((2 : ℝ) ^ L₁ * (2 : ℝ) ^ d) = ((n₁ : ℝ) * (2 : ℝ) ^ d) * (2 : ℝ) ^ L₁ := by ring
      _ ≤ (n₂ : ℝ) * (2 : ℝ) ^ L₁ := mul_le_mul_of_nonneg_right hreal_lo hpow₁.le
  · rw [div_le_div_iff₀ hpow₂ hpow₁, hpow_split]
    calc
      ((n₂ : ℝ) + 1) * (2 : ℝ) ^ L₁ ≤ (((n₁ : ℝ) + 1) * (2 : ℝ) ^ d) * (2 : ℝ) ^ L₁ :=
        mul_le_mul_of_nonneg_right hreal_hi hpow₁.le
      _ = ((n₁ : ℝ) + 1) * ((2 : ℝ) ^ L₁ * (2 : ℝ) ^ d) := by ring

/-- **Shannon–Fano–Elias dyadic coding theorem (prefix-free)**: for any full-support `p : PMF Ω`
on a finite alphabet `Ω`, the dyadic interval construction produces an injective binary prefix-free
code `c : Ω → List Bool` realizing `shannonFanoEliasLength p` with pointwise length
`< -Real.logb 2 (p x).toReal + 2` and expected length in `[H_2(p), H_2(p) + 2)`. -/
theorem exists_isPrefixFreeCode_dyadic_bounds [Fintype Ω] {p : PMF Ω} (hp : ∀ x : Ω, p x ≠ 0) :
    ∃ c : Ω → List Bool, IsPrefixFreeCode c ∧
      (∀ x : Ω, (c x).length = shannonFanoEliasLength p x) ∧
      (∀ x : Ω, ((c x).length : ℝ) < -Real.logb 2 (p x).toReal + 2) ∧
      pmfEntropyBase 2 p ≤ expectedCodeLength p (fun x ↦ (c x).length) ∧
      expectedCodeLength p (fun x ↦ (c x).length) < pmfEntropyBase 2 p + 2 := by
  classical
  let N := Fintype.card Ω
  let e : Ω ≃ Fin N := Fintype.equivFin Ω
  let w : Fin N → ℝ := fun k ↦ (p (e.symm k)).toReal
  have hw_pos : ∀ k : Fin N, 0 < w k :=
    fun k ↦ ENNReal.toReal_pos (hp (e.symm k)) (p.apply_ne_top (e.symm k))
  have hw_sum : ∑ k : Fin N, w k = 1 :=
    (e.symm.sum_comp fun x ↦ (p x).toReal).trans p.sum_toReal_eq_one
  let F : Fin N → ℝ := fun k ↦ ∑ j ∈ Finset.Iio k, w j
  have hF_nn : ∀ k : Fin N, 0 ≤ F k := fun k ↦ Finset.sum_nonneg fun j _ ↦ (hw_pos j).le
  have hF_add_le : ∀ k : Fin N, F k + w k ≤ 1 := fun k ↦ by
    have hins : insert k (Finset.Iio k) = Finset.Iic k := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_Iio, Finset.mem_Iic, le_iff_eq_or_lt]
    have hsum : F k + w k = ∑ j ∈ Finset.Iic k, w j := by
      rw [← hins, Finset.sum_insert (by simp), add_comm]
    rw [hsum, ← hw_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ (hw_pos j).le
  have hF_step : ∀ {j k : Fin N}, j < k → F j + w j ≤ F k := fun {j k} hjk ↦ by
    have hins : insert j (Finset.Iio j) = Finset.Iic j := by
      ext r
      simp only [Finset.mem_insert, Finset.mem_Iio, Finset.mem_Iic, le_iff_eq_or_lt]
    have hsum : F j + w j = ∑ r ∈ Finset.Iic j, w r := by
      rw [← hins, Finset.sum_insert (by simp), add_comm]
    have hsub : Finset.Iic j ⊆ Finset.Iio k :=
      fun r hr ↦ Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hr).trans_lt hjk)
    rw [hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ (hw_pos r).le
  let ℓ : Fin N → ℕ := fun k ↦ shannonFanoEliasLength p (e.symm k)
  let m : Fin N → ℕ := fun k ↦ ⌈F k * (2 : ℝ) ^ ℓ k⌉₊
  have hintv : ∀ k : Fin N,
      F k ≤ (m k : ℝ) / (2 : ℝ) ^ ℓ k ∧ ((m k : ℝ) + 1) / (2 : ℝ) ^ ℓ k < F k + w k :=
    fun k ↦ dyadicInterval_subset_Ico (hF_nn k) (hw_pos k)
      (one_div_two_pow_shannonFanoEliasLength_le (hp (e.symm k)))
  have hm_lt : ∀ k : Fin N, m k < 2 ^ ℓ k := fun k ↦ by
    have hlt1 : ((m k : ℝ) + 1) / (2 : ℝ) ^ ℓ k < 1 := (hintv k).2.trans_le (hF_add_le k)
    have h2 : (0 : ℝ) < (2 : ℝ) ^ ℓ k := pow_pos (by norm_num) (ℓ k)
    have hlt2 : (m k : ℝ) + 1 < (2 : ℝ) ^ ℓ k := (div_lt_one h2).mp hlt1
    have hnat : m k + 1 ≤ 2 ^ ℓ k := by exact_mod_cast hlt2.le
    omega
  let c : Ω → List Bool := fun x ↦ natToBits (ℓ (e x)) (m (e x))
  have hpf : IsPrefixFreeCode c := isPrefixFreeCode_iff_forall_prefix.mpr fun x₁ x₂ hpref ↦ by
    obtain ⟨hlo, hhi⟩ := dyadic_endpoints_le_of_prefix (hm_lt (e x₁)) (hm_lt (e x₂)) hpref
    have hlt_mid : ∀ k : Fin N, (m k : ℝ) / (2 : ℝ) ^ ℓ k < ((m k : ℝ) + 1) / (2 : ℝ) ^ ℓ k :=
      fun k ↦ div_lt_div_of_pos_right (by linarith) (pow_pos (by norm_num) (ℓ k))
    have h1_lo := (hintv (e x₁)).1
    have h1_hi := (hintv (e x₁)).2
    have h2_lo := (hintv (e x₂)).1
    have h2_hi := (hintv (e x₂)).2
    have h2_mid := hlt_mid (e x₂)
    rcases lt_trichotomy (e x₁) (e x₂) with h12 | heq | h21
    · have hstep := hF_step h12
      exfalso
      linarith
    · exact e.injective heq
    · have hstep := hF_step h21
      exfalso
      linarith
  have hlen : ∀ x : Ω, (c x).length = shannonFanoEliasLength p x := fun x ↦ by
    simp [c, ℓ, natToBits_length]
  have hpt : ∀ x : Ω, ((c x).length : ℝ) < -Real.logb 2 (p x).toReal + 2 := fun x ↦ by
    rw [hlen x]
    exact shannonFanoEliasLength_lt_neg_logb_add_two (hp x)
  have hlo : pmfEntropyBase 2 p ≤ expectedCodeLength p (fun x ↦ (c x).length) := by
    simpa [Fintype.card_bool] using hpf.pmfEntropyBase_le_expectedCodeLength (by simp) p
  have hhi : expectedCodeLength p (fun x ↦ (c x).length) < pmfEntropyBase 2 p + 2 := by
    obtain ⟨x₀, _⟩ := p.support_nonempty
    have hsum_lt : ∑ x : Ω, (p x).toReal * ((c x).length : ℝ) <
        ∑ x : Ω, (p x).toReal * (-Real.logb 2 (p x).toReal + 2) :=
      Finset.sum_lt_sum_of_nonempty ⟨x₀, Finset.mem_univ x₀⟩ fun x _ ↦
        mul_lt_mul_of_pos_left (hpt x) (ENNReal.toReal_pos (hp x) (p.apply_ne_top x))
    have hrhs : ∑ x : Ω, (p x).toReal * (-Real.logb 2 (p x).toReal + 2) =
        pmfEntropyBase 2 p + 2 := by
      have hterm : ∀ x : Ω, (p x).toReal * (-Real.logb 2 (p x).toReal + 2) =
          Real.negMulLog (p x).toReal / Real.log 2 + 2 * (p x).toReal := fun x ↦ by
        rw [Real.logb, Real.negMulLog_def]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
        p.sum_toReal_eq_one, pmfEntropyBase_def, mul_one]
      norm_num
    rw [expectedCodeLength_def]
    exact hsum_lt.trans_eq hrhs
  exact ⟨c, hpf, hlen, hpt, hlo, hhi⟩

/-- **Shannon–Fano–Elias dyadic coding theorem (uniquely decodable)**: on a nontrivial finite
alphabet `Ω`, the dyadic interval code is also uniquely decodable. -/
theorem exists_isUniquelyDecodableCode_dyadic_bounds [Fintype Ω] [Nontrivial Ω]
    {p : PMF Ω} (hp : ∀ x : Ω, p x ≠ 0) :
    ∃ c : Ω → List Bool, IsUniquelyDecodableCode c ∧
      (∀ x : Ω, (c x).length = shannonFanoEliasLength p x) ∧
      (∀ x : Ω, ((c x).length : ℝ) < -Real.logb 2 (p x).toReal + 2) ∧
      pmfEntropyBase 2 p ≤ expectedCodeLength p (fun x ↦ (c x).length) ∧
      expectedCodeLength p (fun x ↦ (c x).length) < pmfEntropyBase 2 p + 2 := by
  obtain ⟨c, hpf, hlen, hpt, hlo, hhi⟩ := exists_isPrefixFreeCode_dyadic_bounds hp
  exact ⟨c, hpf.isUniquelyDecodableCode, hlen, hpt, hlo, hhi⟩

end ShannonFanoElias

/-! ### Causal sequential probability processes and prediction–compression duality -/

section CausalSources

/-- A causal sequential probability source over alphabet `V` assigns a next-symbol distribution
`PMF V` to every past context `List V`. -/
abbrev CausalSource (V : Type*) := List V → PMF V

/-- Strict length-`i` prefix `[x 0, ..., x (i - 1)]` preceding index `i : Fin n` in a finite
sequence `x : Fin n → V`. -/
def seqPrefix {V : Type*} {n : ℕ} (x : Fin n → V) (i : Fin n) : List V :=
  List.ofFn (fun j : Fin i.val ↦ x ⟨j.val, j.isLt.trans i.isLt⟩)

/-- Definitional unfolding of `PaperLib.InformationTheory.seqPrefix`. -/
lemma seqPrefix_def {V : Type*} {n : ℕ} (x : Fin n → V) (i : Fin n) :
    seqPrefix x i = List.ofFn (fun j : Fin i.val ↦ x ⟨j.val, j.isLt.trans i.isLt⟩) := by
  rw [seqPrefix]

/-- At index `0 : Fin n` (`[NeZero n]`), `seqPrefix x 0` is the empty history `[]`. -/
@[simp]
lemma seqPrefix_zero {V : Type*} {n : ℕ} [NeZero n] (x : Fin n → V) :
    seqPrefix x 0 = [] := by
  simp [seqPrefix_def]

/-- The length of `seqPrefix x i` equals the index value `i.1`. -/
@[simp, grind =]
lemma length_seqPrefix {V : Type*} {n : ℕ} (x : Fin n → V) (i : Fin n) :
    (seqPrefix x i).length = i.val := by
  simp [seqPrefix_def]

/-- Evaluation of `seqPrefix` on an appended tuple `Fin.snoc x a` via `Fin.lastCases`. -/
theorem seqPrefix_snoc {V : Type*} {n : ℕ} (x : Fin n → V) (a : V) (i : Fin (n + 1)) :
    seqPrefix (Fin.snoc x a) i = Fin.lastCases (List.ofFn x) (seqPrefix x) i := by
  refine Fin.lastCases ?_ ?_ i
  · rw [Fin.lastCases_last, seqPrefix_def]
    congr 1
    funext j
    simp [Fin.snoc]
  · intro j
    rw [Fin.lastCases_castSucc, seqPrefix_def, seqPrefix_def]
    congr 1
    funext k
    simp [Fin.snoc, k.isLt.trans j.isLt]

/-- Joint trajectory probability mass function on `Fin n → V` generated inductively from a causal
source `src : CausalSource V`. -/
noncomputable def CausalSource.seqPMF {V : Type*} [Fintype V] (src : CausalSource V) :
    (n : ℕ) → PMF (Fin n → V)
  | 0 => PMF.pure Fin.elim0
  | n + 1 =>
    (seqPMF src n).bind fun x ↦
      (src (List.ofFn x)).map fun a ↦ Fin.snocEquiv (fun _ ↦ V) (a, x)

/-- At horizon `n = 0`, `src.seqPMF 0` is the point mass `PMF.pure Fin.elim0`. -/
theorem CausalSource.seqPMF_zero {V : Type*} [Fintype V] (src : CausalSource V) :
    src.seqPMF 0 = PMF.pure Fin.elim0 := by
  rw [CausalSource.seqPMF]

/-- Inductive step for `src.seqPMF (n + 1)` via `PMF.bind` and `Fin.snocEquiv`. -/
theorem CausalSource.seqPMF_succ {V : Type*} [Fintype V] (src : CausalSource V) (n : ℕ) :
    src.seqPMF (n + 1) =
      (src.seqPMF n).bind fun x ↦
        (src (List.ofFn x)).map fun a ↦ Fin.snocEquiv (fun _ ↦ V) (a, x) := by
  rw [CausalSource.seqPMF]

private lemma seqPMF_succ_apply {V : Type*} [Fintype V] (src : CausalSource V) (n : ℕ)
    (y : Fin (n + 1) → V) :
    src.seqPMF (n + 1) y =
      src.seqPMF n (Fin.init y) * src (List.ofFn (Fin.init y)) (y (Fin.last n)) := by
  classical
  rw [CausalSource.seqPMF_succ, PMF.bind_apply]
  have hinner : ∀ x : Fin n → V,
      ((src (List.ofFn x)).map fun a ↦ Fin.snocEquiv (fun _ ↦ V) (a, x)) y =
        if x = Fin.init y then src (List.ofFn (Fin.init y)) (y (Fin.last n)) else 0 := by
    intro x
    rw [PMF.map_apply]
    by_cases hx : x = Fin.init y
    · subst hx
      rw [ite_eq_left rfl, tsum_eq_single (y (Fin.last n))]
      · simp
      · intro a ha
        rw [ite_eq_right]
        intro heq
        apply ha
        have hlast := congrArg (fun f : Fin (n + 1) → V ↦ f (Fin.last n)) heq
        simpa using hlast.symm
    · rw [ite_eq_right hx]
      refine (tsum_congr fun a ↦ ?_).trans tsum_zero
      rw [ite_eq_right]
      intro heq
      apply hx
      have hinit := congrArg Fin.init heq
      simpa using hinit.symm
  simp_rw [hinner]
  rw [tsum_eq_single (Fin.init y)]
  · simp
  · intro x hx
    simp [hx]

/-- Chain-rule factorization of the real trajectory probability `(src.seqPMF n x).toReal` into
conditional next-symbol probabilities along `seqPrefix x i`. -/
theorem CausalSource.toReal_seqPMF_apply {V : Type*} [Fintype V] (src : CausalSource V) (n : ℕ)
    (x : Fin n → V) :
    (src.seqPMF n x).toReal = ∏ i : Fin n, (src (seqPrefix x i) (x i)).toReal := by
  induction n with
  | zero =>
    have hx : x = Fin.elim0 := Subsingleton.elim x Fin.elim0
    subst hx
    simp [CausalSource.seqPMF_zero]
  | succ n ih =>
    rw [seqPMF_succ_apply, ENNReal.toReal_mul, ih (Fin.init x), Fin.prod_univ_castSucc]
    rfl

private lemma pmf_apply_ne_zero_iff {α : Type*} (q : PMF α) (a : α) :
    q a ≠ 0 ↔ (q a).toReal ≠ 0 := by
  simp only [ne_eq, ENNReal.toReal_eq_zero_iff, q.apply_ne_top a, or_false]

/-- Support characterization for `src.seqPMF n`: a trajectory `x` has nonzero joint probability
iff every conditional transition `src (seqPrefix x i) (x i)` is nonzero. -/
theorem CausalSource.seqPMF_ne_zero_iff {V : Type*} [Fintype V] (src : CausalSource V) (n : ℕ)
    (x : Fin n → V) :
    src.seqPMF n x ≠ 0 ↔ ∀ i : Fin n, src (seqPrefix x i) (x i) ≠ 0 := by
  rw [pmf_apply_ne_zero_iff, src.toReal_seqPMF_apply, Finset.prod_ne_zero_iff]
  exact ⟨fun h i ↦ (pmf_apply_ne_zero_iff _ _).mpr (h i (Finset.mem_univ i)),
    fun h i _ ↦ (pmf_apply_ne_zero_iff _ _).mp (h i)⟩

/-- Empirical sequential cross-entropy rate (in nats per symbol) of `src : CausalSource V` along
a trajectory `x : Fin n → V`. -/
noncomputable def CausalSource.crossEntropyRate {V : Type*} (src : CausalSource V) {n : ℕ}
    (x : Fin n → V) : ℝ :=
  (∑ i : Fin n, -Real.log (src (seqPrefix x i) (x i)).toReal) / (n : ℝ)

/-- Definitional unfolding of `PaperLib.InformationTheory.CausalSource.crossEntropyRate`. -/
lemma CausalSource.crossEntropyRate_def {V : Type*} (src : CausalSource V) {n : ℕ}
    (x : Fin n → V) :
    src.crossEntropyRate x =
      (∑ i : Fin n, -Real.log (src (seqPrefix x i) (x i)).toReal) / (n : ℝ) := by
  rw [CausalSource.crossEntropyRate]

/-- Empirical sequential cross-entropy rate (in bits per symbol) of `src : CausalSource V` along
a trajectory `x : Fin n → V`. -/
noncomputable def CausalSource.crossEntropyRateBits {V : Type*} (src : CausalSource V) {n : ℕ}
    (x : Fin n → V) : ℝ :=
  (∑ i : Fin n, -Real.logb 2 (src (seqPrefix x i) (x i)).toReal) / (n : ℝ)

/-- Definitional unfolding of `PaperLib.InformationTheory.CausalSource.crossEntropyRateBits`. -/
lemma CausalSource.crossEntropyRateBits_def {V : Type*} (src : CausalSource V) {n : ℕ}
    (x : Fin n → V) :
    src.crossEntropyRateBits x =
      (∑ i : Fin n, -Real.logb 2 (src (seqPrefix x i) (x i)).toReal) / (n : ℝ) := by
  rw [CausalSource.crossEntropyRateBits]

/-- Base conversion between bit-rate and nat-rate sequential cross-entropy. -/
theorem CausalSource.crossEntropyRateBits_eq_div_log_two {V : Type*} (src : CausalSource V)
    {n : ℕ} (x : Fin n → V) :
    src.crossEntropyRateBits x = src.crossEntropyRate x / Real.log 2 := by
  rw [crossEntropyRateBits_def, crossEntropyRate_def]
  have hterm : ∀ i : Fin n, -Real.logb 2 (src (seqPrefix x i) (x i)).toReal =
      (-Real.log (src (seqPrefix x i) (x i)).toReal) / Real.log 2 := fun i ↦ by
    rw [Real.logb, neg_div]
  simp_rw [hterm, ← Finset.sum_div]
  exact div_right_comm _ _ _

/-- Sequential cross-entropy rate in nats is nonnegative on every trajectory `x : Fin n → V`. -/
theorem CausalSource.crossEntropyRate_nonneg {V : Type*} (src : CausalSource V)
    {n : ℕ} (x : Fin n → V) :
    0 ≤ src.crossEntropyRate x := by
  rw [crossEntropyRate_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Nat.cast_nonneg n)
  exact neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg
    (ENNReal.toReal_mono ENNReal.one_ne_top ((src (seqPrefix x i)).coe_le_one (x i))))

/-- Sequential cross-entropy rate in bits is nonnegative on every trajectory `x : Fin n → V`. -/
theorem CausalSource.crossEntropyRateBits_nonneg {V : Type*} (src : CausalSource V)
    {n : ℕ} (x : Fin n → V) :
    0 ≤ src.crossEntropyRateBits x := by
  rw [src.crossEntropyRateBits_eq_div_log_two]
  exact div_nonneg (src.crossEntropyRate_nonneg x) (Real.log_nonneg (by norm_num))

/-- Normalized negative base-2 log joint trajectory probability equals `src.crossEntropyRateBits`
on any trajectory `x` with `src.seqPMF n x ≠ 0`. -/
theorem CausalSource.neg_logb_seqPMF_div_eq_crossEntropyRateBits {V : Type*} [Fintype V]
    (src : CausalSource V) {n : ℕ} {x : Fin n → V} (hx : src.seqPMF n x ≠ 0) :
    -Real.logb 2 (src.seqPMF n x).toReal / (n : ℝ) = src.crossEntropyRateBits x := by
  have hpos : ∀ i : Fin n, 0 < (src (seqPrefix x i) (x i)).toReal := fun i ↦
    ENNReal.toReal_pos ((src.seqPMF_ne_zero_iff n x).mp hx i)
      ((src (seqPrefix x i)).apply_ne_top (x i))
  rw [crossEntropyRateBits_def, toReal_seqPMF_apply,
    Real.logb_prod _ _ fun i _ ↦ (hpos i).ne', Finset.sum_neg_distrib]

/-- Causal sequential probability source induced by a context-dependent family of binary codes
`dc : List V → V → List Bool` via base-2 softmax of negative codeword lengths. -/
noncomputable def CausalSource.ofCompletePrefixCode {V : Type*} [Fintype V] [Nonempty V]
    (dc : List V → V → List Bool) : CausalSource V :=
  fun ctx ↦ PMF.ofSoftmaxBase 2 (by norm_num) (fun a ↦ -((dc ctx a).length : ℝ))

/-- When `dc ctx` is a complete binary prefix code, `CausalSource.ofCompletePrefixCode dc ctx`
assigns exact dyadic mass `2 ^ (-(dc ctx a).length)` to each symbol `a : V`. -/
theorem CausalSource.toReal_ofCompletePrefixCode_apply {V : Type*} [Fintype V] [Nonempty V]
    {dc : List V → V → List Bool} {ctx : List V} (hdc : IsCompletePrefixCode (dc ctx)) (a : V) :
    (CausalSource.ofCompletePrefixCode dc ctx a).toReal = (1 / 2 : ℝ) ^ (dc ctx a).length := by
  rw [ofCompletePrefixCode, PMF.toReal_ofSoftmaxBase_apply, Finset.softmaxBase_apply]
  have hpow : ∀ b : V, (2 : ℝ) ^ (-((dc ctx b).length : ℝ)) = (1 / 2 : ℝ) ^ (dc ctx b).length :=
    fun b ↦ by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  simp_rw [hpow]
  rw [hdc.sum_pow_length_eq_one, div_one]

/-- **Prediction–compression duality (forward direction)**: for any family of complete binary
prefix codes `dc`, the induced causal source `CausalSource.ofCompletePrefixCode dc` has bit-rate
cross-entropy equal to the average sequential codeword length along every trajectory `x`. -/
theorem CausalSource.crossEntropyRateBits_ofCompletePrefixCode {V : Type*} [Fintype V]
    [Nonempty V] (dc : List V → V → List Bool) {n : ℕ} (hn : 1 ≤ n)
    (hdc : ∀ ctx, IsCompletePrefixCode (dc ctx)) (x : Fin n → V) :
    (CausalSource.ofCompletePrefixCode dc).crossEntropyRateBits x =
      (∑ i : Fin n, ((dc (seqPrefix x i) (x i)).length : ℝ)) / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [crossEntropyRateBits_def, div_left_inj₀ hn_ne]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toReal_ofCompletePrefixCode_apply (hdc (seqPrefix x i)) (x i)]
  have hpow : (1 / 2 : ℝ) ^ (dc (seqPrefix x i) (x i)).length =
      (2 : ℝ) ^ (-((dc (seqPrefix x i) (x i)).length : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  rw [hpow, Real.logb_rpow (by norm_num) (by norm_num), neg_neg]

/-- **Prediction–compression duality (converse direction)**: every full-support causal source
`src` on a finite alphabet `V` admits an injective binary prefix-free block code on `Fin n → V`
whose per-symbol code length is strictly below `src.crossEntropyRateBits x + 2 / n`. -/
theorem CausalSource.exists_isPrefixFreeCode_rate_le_add_two_div {V : Type*} [Finite V]
    {n : ℕ} (hn : 1 ≤ n) (src : CausalSource V) (hsrc : ∀ ctx a, src ctx a ≠ 0) :
    ∃ c : (Fin n → V) → List Bool, IsPrefixFreeCode c ∧
      ∀ x : Fin n → V,
        ((c x).length : ℝ) / (n : ℝ) < src.crossEntropyRateBits x + 2 / (n : ℝ) := by
  have : Fintype V := Fintype.ofFinite V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp : ∀ x : Fin n → V, src.seqPMF n x ≠ 0 :=
    fun x ↦ (src.seqPMF_ne_zero_iff n x).mpr fun i ↦ hsrc _ _
  obtain ⟨c, hpf, _, hpt, _, _⟩ := exists_isPrefixFreeCode_dyadic_bounds hp
  refine ⟨c, hpf, fun x ↦ ?_⟩
  have hdiv : ((c x).length : ℝ) / (n : ℝ) <
      (-Real.logb 2 (src.seqPMF n x).toReal + 2) / (n : ℝ) :=
    div_lt_div_of_pos_right (hpt x) hn_pos
  rwa [add_div, src.neg_logb_seqPMF_div_eq_crossEntropyRateBits (hp x)] at hdiv

end CausalSources

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- Positive witness on `Fin 3`: `([false], [true, false], [true, true])` is an injective
complete binary prefix code (`IsCompletePrefixCode`). -/
theorem exists_fin_three_isCompletePrefixCode :
    ∃ c : Fin 3 → List Bool, IsCompletePrefixCode c := by
  let c : Fin 3 → List Bool := ![[false], [true, false], [true, true]]
  refine ⟨c, isPrefixFreeCode_iff_forall_prefix.mpr fun i j ⟨t, ht⟩ ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [c] at ht ⊢
  · rw [Fin.sum_univ_three]
    simp [c]
    norm_num

/-- Sharpness witness on `Bool`: for `(3/4, 1/4)`, the expected Shannon–Fano–Elias codeword
length strictly exceeds $H_2(p) + 1$. -/
theorem exists_bool_shannonFanoElias_strict_gt_one :
    ∃ p : PMF Bool, (∀ b : Bool, p b ≠ 0) ∧
      pmfEntropyBase 2 p + 1 < expectedCodeLength p (shannonFanoEliasLength p) := by
  let w : Bool → ℝ≥0∞ := fun b ↦ if b then 3 / 4 else 1 / 4
  have hw_sum : ∑ b : Bool, w b = 1 := by
    rw [Fintype.sum_bool]
    dsimp [w]
    rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by simp)]
  let p : PMF Bool := PMF.ofFintype w hw_sum
  have hp_ne : ∀ b : Bool, p b ≠ 0 := fun b ↦ by
    cases b <;> simp [p, w]
  have hpt : (p true).toReal = 3 / 4 := by
    change ((3 : ℝ≥0∞) / 4).toReal = 3 / 4
    rw [ENNReal.toReal_div]
    norm_num
  have hpf : (p false).toReal = 1 / 4 := by
    change ((1 : ℝ≥0∞) / 4).toReal = 1 / 4
    rw [ENNReal.toReal_div]
    norm_num
  have hceil_t : ⌈-Real.logb 2 (p true).toReal⌉₊ = 1 := by
    rw [hpt, Nat.ceil_eq_iff (by norm_num)]
    refine ⟨?_, ?_⟩
    · norm_num
      exact Real.logb_neg (by norm_num) (by norm_num) (by norm_num)
    · rw [Nat.cast_one, neg_le]
      exact (Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)).mpr (by norm_num)
  have hceil_f : ⌈-Real.logb 2 (p false).toReal⌉₊ = 2 := by
    rw [hpf]
    have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
    rw [h4, Real.logb_rpow (by norm_num) (by norm_num), neg_neg]
    exact Nat.ceil_natCast 2
  have hexp_len : expectedCodeLength p (shannonFanoEliasLength p) = 9 / 4 := by
    rw [expectedCodeLength_def, Fintype.sum_bool,
      shannonFanoEliasLength_of_ne_zero (hp_ne true),
      shannonFanoEliasLength_of_ne_zero (hp_ne false),
      hceil_t, hceil_f, hpt, hpf]
    norm_num
  have hent_le : pmfEntropyBase 2 p ≤ 1 := by
    have hKraft : ∑ b : Bool, (1 / (2 : ℝ)) ^ (1 : ℕ) ≤ 1 := by simp
    have h := pmfEntropyBase_le_expectedCodeLength (by norm_num : 2 ≤ 2) p hKraft
    simpa using h
  refine ⟨p, hp_ne, ?_⟩
  linarith

/-- Negative witness on `Bool`: `false ↦ [false]`, `true ↦ [true, false]` is an injective
prefix-free binary code (`IsPrefixFreeCode`) that fails `IsCompletePrefixCode`. -/
theorem exists_bool_not_isCompletePrefixCode :
    ∃ c : Bool → List Bool, IsPrefixFreeCode c ∧ ¬ IsCompletePrefixCode c := by
  let c : Bool → List Bool := fun b ↦ if b then [true, false] else [false]
  refine ⟨c, isPrefixFreeCode_iff_forall_prefix.mpr fun b₁ b₂ ⟨t, ht⟩ ↦ ?_, fun hc ↦ ?_⟩
  · cases b₁ <;> cases b₂ <;> simp [c] at ht ⊢
  · have hsum := hc.sum_pow_length_eq_one
    rw [Fintype.sum_bool] at hsum
    simp [c] at hsum
    norm_num at hsum

end Witnesses

end PaperLib.InformationTheory
