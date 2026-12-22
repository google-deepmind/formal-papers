module

public import PaperLib.InformationTheory.Renyi.Hellinger
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Memoryless Channels, Error Exponents, and Bhattacharyya Bounds

Foundational infrastructure for finite-alphabet channel coding: the bridge from discrete channels
$W : \alpha \to \mathrm{PMF}(\beta)$ to Markov kernels on discrete measurable spaces, codebooks
and maximum-likelihood / general decoders with exact error-probability APIs, the extended base-2
error exponent taking values in $\mathrm{WithTop}\,\mathbb{R}$, the Bhattacharyya coefficient
$Z(x, x')$ with its identification with extended Hellinger affinity $H_{1/2}$ and pairwise /
concave power-subadditive union bounds on decoding error probabilities, and symmetric $q$-ary
channels with binary symmetric channel (BSC) and ML-decoder comparison witnesses.

## Main declarations

* `InformationTheory.discreteChannelToKernel`,
  `InformationTheory.discreteChannelToKernel_def`,
  `InformationTheory.discreteChannelToKernel_apply`,
  `InformationTheory.instIsMarkovKernelDiscreteChannelToKernel`: conversion from discrete
  channels $W : \alpha \to \mathrm{PMF}(\beta)$ on discrete measurable spaces to Markov kernels.
* `InformationTheory.IsMLDecoder`, `InformationTheory.decoderErrProb`,
  `InformationTheory.avgDecoderErrProb`, `InformationTheory.mlErrProb`,
  `InformationTheory.avgMlErrProb`, `InformationTheory.mlErrProb_eq_one_of_exists_ne_eq`,
  `InformationTheory.IsMLDecoder.decoderErrProb_le_mlErrProb`,
  `InformationTheory.IsMLDecoder.avgDecoderErrProb_le_avgMlErrProb`: maximum-likelihood decoders,
  per-message and average error probabilities, collision degeneracy, and ML optimality.
* `InformationTheory.errExponent`, `InformationTheory.errExponent_zero`,
  `InformationTheory.errExponent_of_pos`, `InformationTheory.errExponent_nonneg_of_le_one`,
  `InformationTheory.errExponent_antitone`, `InformationTheory.lt_errExponent_iff`: extended
  base-2 error exponent in $\mathrm{WithTop}\,\mathbb{R}$ and its threshold equivalence.
* `InformationTheory.bhattacharyyaCoeff`, `InformationTheory.bhattacharyyaCoeff_self`,
  `InformationTheory.bhattacharyyaCoeff_comm`, `InformationTheory.bhattacharyyaCoeff_le_one`,
  `InformationTheory.bhattacharyyaCoeff_eq_toReal_ehellingerAffinity`,
  `InformationTheory.pairwiseMLBound`, `InformationTheory.pairwiseMLBound_le_bhattacharyyaCoeff`,
  `InformationTheory.mlErrProb_le_sum_pairwiseMLBound`,
  `InformationTheory.mlErrProb_le_sum_bhattacharyyaCoeff`,
  `InformationTheory.rpow_sum_le_sum_rpow`,
  `InformationTheory.mlErrProb_rpow_le_sum_bhattacharyyaCoeff_rpow`,
  `InformationTheory.decoderErrProb_rpow_le_sum_bhattacharyyaCoeff_rpow`: Bhattacharyya
  coefficient, equivalence with finite-space Hellinger affinity, pairwise ML bound, concave
  power subadditivity, and Gallager-style power union bounds.
* `InformationTheory.symChannel`, `InformationTheory.symChannel_apply_self`,
  `InformationTheory.symChannel_apply_ne`, `InformationTheory.bhattacharyyaCoeff_symChannel_ne`,
  `InformationTheory.bhattacharyyaCoeff_symChannel_two_ne`,
  `InformationTheory.exists_symChannel_bool_bhattacharyyaCoeff_four_fifths`,
  `InformationTheory.exists_symChannel_bool_mlDecoder_comparison`: $q$-ary symmetric channels,
  closed-form Bhattacharyya coefficients, BSC($1/5$) witness
  $Z(\mathrm{true}, \mathrm{false}) = 4/5$, and ML vs. suboptimal decoder comparison witness.

## References

* Giuseppe Cocco, Albert Guillén i Fàbregas, Josep Font-Segura, *A Refinement of Expurgation*,
  arXiv:2307.12162 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Finset

namespace InformationTheory

/-! ### Discrete channels as Markov kernels -/

section DiscreteChannel

variable {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β]

/-- Convert a discrete channel `W : α → PMF β` on a discrete measurable input alphabet `α` into
a Markov kernel `Kernel α β` via `PMF.toMeasure`. -/
noncomputable def discreteChannelToKernel (W : α → PMF β) : ProbabilityTheory.Kernel α β where
  toFun x := (W x).toMeasure
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `discreteChannelToKernel`. -/
theorem discreteChannelToKernel_def (W : α → PMF β) :
    discreteChannelToKernel W = ⟨fun x ↦ (W x).toMeasure, Measurable.of_discrete⟩ :=
  rfl

/-- Pointwise evaluation of `discreteChannelToKernel W` at input `x` yields `(W x).toMeasure`. -/
@[simp, grind =]
theorem discreteChannelToKernel_apply (W : α → PMF β) (x : α) :
    discreteChannelToKernel W x = (W x).toMeasure :=
  rfl

/-- Every kernel induced by a discrete channel `W : α → PMF β` is a Markov kernel. -/
instance instIsMarkovKernelDiscreteChannelToKernel (W : α → PMF β) :
    IsMarkovKernel (discreteChannelToKernel W) :=
  ⟨fun x ↦ by rw [discreteChannelToKernel_apply]; infer_instance⟩

/-- When singletons in `β` are measurable, the singleton mass of `discreteChannelToKernel W x`
at `{y}` equals `W x y`. -/
theorem discreteChannelToKernel_apply_singleton [MeasurableSingletonClass β]
    (W : α → PMF β) (x : α) (y : β) :
    discreteChannelToKernel W x {y} = W x y := by
  rw [discreteChannelToKernel_apply,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]

end DiscreteChannel

/-! ### Decoders and error probabilities -/

section Decoders

variable {α β : Type*} {M : ℕ}

/-- A decoder `g : β → Fin M` is a **maximum-likelihood (ML) decoder** for channel `W` and
codebook `c : Fin M → α` if for every received symbol `y` and every message `k`, the likelihood
`W (c k) y` does not exceed `W (c (g y)) y`. -/
def IsMLDecoder (W : α → PMF β) (c : Fin M → α) (g : β → Fin M) : Prop :=
  ∀ (y : β) (k : Fin M), W (c k) y ≤ W (c (g y)) y

/-- Definitional unfolding of `IsMLDecoder`. -/
theorem isMLDecoder_def (W : α → PMF β) (c : Fin M → α) (g : β → Fin M) :
    IsMLDecoder W c g = ∀ (y : β) (k : Fin M), W (c k) y ≤ W (c (g y)) y :=
  rfl

/-- Pointwise likelihood-maximality characterization of `IsMLDecoder`. -/
@[simp, grind =]
theorem isMLDecoder_iff (W : α → PMF β) (c : Fin M → α) (g : β → Fin M) :
    IsMLDecoder W c g ↔ ∀ (y : β) (k : Fin M), W (c k) y ≤ W (c (g y)) y :=
  Iff.rfl

end Decoders

section ErrorProbabilities

variable {α β : Type*} [Fintype β] {M : ℕ}

/-- The decoding error probability of decoder `g : β → Fin M` on transmitted message `m` over a
finite output alphabet `β`: `∑ y, if g y = m then 0 else (W (c m) y).toReal`. -/
noncomputable def decoderErrProb (W : α → PMF β) (c : Fin M → α) (g : β → Fin M)
    (m : Fin M) : ℝ :=
  ∑ y : β, if g y = m then 0 else (W (c m) y).toReal

/-- Definitional unfolding of `decoderErrProb`. -/
theorem decoderErrProb_def (W : α → PMF β) (c : Fin M → α) (g : β → Fin M) (m : Fin M) :
    decoderErrProb W c g m = ∑ y : β, if g y = m then 0 else (W (c m) y).toReal :=
  rfl

/-- Every decoder error probability `decoderErrProb W c g m` is nonnegative. -/
theorem decoderErrProb_nonneg (W : α → PMF β) (c : Fin M → α) (g : β → Fin M) (m : Fin M) :
    0 ≤ decoderErrProb W c g m := by
  rw [decoderErrProb_def]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

/-- Every decoder error probability `decoderErrProb W c g m` is at most `1`. -/
theorem decoderErrProb_le_one (W : α → PMF β) (c : Fin M → α) (g : β → Fin M) (m : Fin M) :
    decoderErrProb W c g m ≤ 1 := by
  rw [decoderErrProb_def, ← PMF.sum_toReal_eq_one (W (c m))]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- The pessimistic maximum-likelihood error probability on message `m`: the total `W (c m)`-mass
of outputs `y` for which some competing codeword `k ≠ m` satisfies `W (c m) y ≤ W (c k) y`. -/
noncomputable def mlErrProb (W : α → PMF β) (c : Fin M → α) (m : Fin M) : ℝ :=
  ∑ y : β, @ite ℝ (∃ k : Fin M, k ≠ m ∧ W (c m) y ≤ W (c k) y)
    (Classical.propDecidable _) (W (c m) y).toReal 0

/-- Definitional unfolding of `mlErrProb`. -/
theorem mlErrProb_def (W : α → PMF β) (c : Fin M → α) (m : Fin M) :
    mlErrProb W c m =
      ∑ y : β, @ite ℝ (∃ k : Fin M, k ≠ m ∧ W (c m) y ≤ W (c k) y)
        (Classical.propDecidable _) (W (c m) y).toReal 0 :=
  rfl

/-- Every ML error probability `mlErrProb W c m` is nonnegative. -/
theorem mlErrProb_nonneg (W : α → PMF β) (c : Fin M → α) (m : Fin M) :
    0 ≤ mlErrProb W c m := by
  classical
  rw [mlErrProb_def]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Every ML error probability `mlErrProb W c m` is at most `1`. -/
theorem mlErrProb_le_one (W : α → PMF β) (c : Fin M → α) (m : Fin M) :
    mlErrProb W c m ≤ 1 := by
  classical
  rw [mlErrProb_def, ← PMF.sum_toReal_eq_one (W (c m))]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

/-- If another message `k ≠ m` shares the same codeword `c k = c m`, then the pessimistic ML error
probability at `m` equals `1`. -/
theorem mlErrProb_eq_one_of_exists_ne_eq (W : α → PMF β) (c : Fin M → α) (m : Fin M)
    (hcol : ∃ k : Fin M, k ≠ m ∧ c k = c m) :
    mlErrProb W c m = 1 := by
  classical
  obtain ⟨k, hkm, hck⟩ := hcol
  rw [mlErrProb_def, ← PMF.sum_toReal_eq_one (W (c m))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [ite_eq_left ⟨k, hkm, by rw [hck]⟩]

/-- Any ML decoder `g` has per-message error probability bounded above by `mlErrProb W c m`. -/
theorem IsMLDecoder.decoderErrProb_le_mlErrProb {W : α → PMF β} {c : Fin M → α} {g : β → Fin M}
    (hg : IsMLDecoder W c g) (m : Fin M) :
    decoderErrProb W c g m ≤ mlErrProb W c m := by
  classical
  rw [decoderErrProb_def, mlErrProb_def]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hgm : g y = m
  · simp only [ite_eq_left hgm]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  · have hex : ∃ k : Fin M, k ≠ m ∧ W (c m) y ≤ W (c k) y := ⟨g y, hgm, hg y m⟩
    rw [ite_eq_right hgm, ite_eq_left hex]

/-- The average ML error probability across the `M` messages of codebook `c` (returning `0` when
`M = 0`). -/
noncomputable def avgMlErrProb (W : α → PMF β) (c : Fin M → α) : ℝ :=
  (∑ m : Fin M, mlErrProb W c m) / (M : ℝ)

/-- Definitional unfolding of `avgMlErrProb`. -/
theorem avgMlErrProb_def (W : α → PMF β) (c : Fin M → α) :
    avgMlErrProb W c = (∑ m : Fin M, mlErrProb W c m) / (M : ℝ) :=
  rfl

/-- The average ML error probability `avgMlErrProb W c` is nonnegative. -/
theorem avgMlErrProb_nonneg (W : α → PMF β) (c : Fin M → α) :
    0 ≤ avgMlErrProb W c := by
  rw [avgMlErrProb_def]
  exact div_nonneg (Finset.sum_nonneg fun m _ ↦ mlErrProb_nonneg W c m) (Nat.cast_nonneg M)

/-- The average ML error probability `avgMlErrProb W c` is at most `1`. -/
theorem avgMlErrProb_le_one (W : α → PMF β) (c : Fin M → α) :
    avgMlErrProb W c ≤ 1 := by
  rw [avgMlErrProb_def]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg M)
  calc
    ∑ m : Fin M, mlErrProb W c m ≤ ∑ _m : Fin M, (1 : ℝ) :=
      Finset.sum_le_sum fun m _ ↦ mlErrProb_le_one W c m
    _ = (M : ℝ) := by simp

/-- The average decoding error probability of decoder `g : β → Fin M` across the `M` messages of
codebook `c` (returning `0` when `M = 0`). -/
noncomputable def avgDecoderErrProb (W : α → PMF β) (c : Fin M → α) (g : β → Fin M) : ℝ :=
  (∑ m : Fin M, decoderErrProb W c g m) / (M : ℝ)

/-- Definitional unfolding of `avgDecoderErrProb`. -/
theorem avgDecoderErrProb_def (W : α → PMF β) (c : Fin M → α) (g : β → Fin M) :
    avgDecoderErrProb W c g = (∑ m : Fin M, decoderErrProb W c g m) / (M : ℝ) :=
  rfl

/-- The average decoder error probability `avgDecoderErrProb W c g` is nonnegative. -/
theorem avgDecoderErrProb_nonneg (W : α → PMF β) (c : Fin M → α) (g : β → Fin M) :
    0 ≤ avgDecoderErrProb W c g := by
  rw [avgDecoderErrProb_def]
  exact div_nonneg (Finset.sum_nonneg fun m _ ↦ decoderErrProb_nonneg W c g m) (Nat.cast_nonneg M)

/-- The average decoder error probability `avgDecoderErrProb W c g` is at most `1`. -/
theorem avgDecoderErrProb_le_one (W : α → PMF β) (c : Fin M → α) (g : β → Fin M) :
    avgDecoderErrProb W c g ≤ 1 := by
  rw [avgDecoderErrProb_def]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg M)
  calc
    ∑ m : Fin M, decoderErrProb W c g m ≤ ∑ _m : Fin M, (1 : ℝ) :=
      Finset.sum_le_sum fun m _ ↦ decoderErrProb_le_one W c g m
    _ = (M : ℝ) := by simp

/-- Any ML decoder `g` has average error probability at most `avgMlErrProb W c`. -/
theorem IsMLDecoder.avgDecoderErrProb_le_avgMlErrProb {W : α → PMF β} {c : Fin M → α}
    {g : β → Fin M} (hg : IsMLDecoder W c g) :
    avgDecoderErrProb W c g ≤ avgMlErrProb W c := by
  rw [avgDecoderErrProb_def, avgMlErrProb_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun m _ ↦ hg.decoderErrProb_le_mlErrProb m) (Nat.cast_nonneg M)

end ErrorProbabilities

/-! ### Extended base-2 error exponent -/

section ErrorExponent

/-- The extended base-2 **error exponent** $-\frac{1}{n} \log_2 p \in \mathrm{WithTop}\,\mathbb{R}$
at blocklength `n` and error probability `p`, returning `⊤` for `p ≤ 0`. -/
noncomputable def errExponent (n : ℕ) (p : ℝ) : WithTop ℝ :=
  @ite (WithTop ℝ) (p ≤ 0) (Classical.propDecidable _) ⊤
    (((-Real.logb 2 p / (n : ℝ) : ℝ) : WithTop ℝ))

/-- Definitional unfolding of `errExponent`. -/
theorem errExponent_def (n : ℕ) (p : ℝ) :
    errExponent n p =
      @ite (WithTop ℝ) (p ≤ 0) (Classical.propDecidable _) ⊤
        (((-Real.logb 2 p / (n : ℝ) : ℝ) : WithTop ℝ)) :=
  rfl

/-- For `p ≤ 0`, the extended error exponent `errExponent n p` equals `⊤`. -/
theorem errExponent_of_nonpos (n : ℕ) {p : ℝ} (hp : p ≤ 0) :
    errExponent n p = ⊤ := by
  rw [errExponent_def, ite_eq_left hp]

/-- At `p = 0`, the extended error exponent `errExponent n 0` equals `⊤`. -/
@[simp, grind =]
theorem errExponent_zero (n : ℕ) : errExponent n 0 = ⊤ :=
  errExponent_of_nonpos n le_rfl

/-- For strictly positive `p > 0`, `errExponent n p` equals the finite real value
`-Real.logb 2 p / (n : ℝ)` embedded in `WithTop ℝ`. -/
theorem errExponent_of_pos (n : ℕ) {p : ℝ} (hp : 0 < p) :
    errExponent n p = ((-Real.logb 2 p / (n : ℝ) : ℝ) : WithTop ℝ) := by
  rw [errExponent_def, ite_eq_right (not_le.mpr hp)]

/-- At blocklength `n = 0` and strictly positive `p > 0`, the totalized division in
`errExponent 0 p` evaluates to `0`. -/
theorem errExponent_zero_of_pos {p : ℝ} (hp : 0 < p) :
    errExponent 0 p = 0 := by
  rw [errExponent_of_pos 0 hp]
  simp

/-- For any `p ≤ 1`, the extended error exponent `errExponent n p` is nonnegative. -/
theorem errExponent_nonneg_of_le_one (n : ℕ) {p : ℝ} (hp : p ≤ 1) :
    0 ≤ errExponent n p := by
  rcases le_or_gt p 0 with hp0 | hp0
  · rw [errExponent_of_nonpos n hp0]
    exact le_top
  · rw [errExponent_of_pos n hp0]
    change ((0 : ℝ) : WithTop ℝ) ≤ ((-Real.logb 2 p / (n : ℝ) : ℝ) : WithTop ℝ)
    rw [WithTop.coe_le_coe]
    have hlog : Real.logb 2 p ≤ 0 := Real.logb_nonpos one_lt_two hp0.le hp
    exact div_nonneg (neg_nonneg.mpr hlog) (Nat.cast_nonneg n)

/-- For `0 < n` and `p < 1`, the extended error exponent `errExponent n p` is strictly positive. -/
theorem errExponent_pos_of_lt_one {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : p < 1) :
    0 < errExponent n p := by
  rcases le_or_gt p 0 with hp0 | hp0
  · rw [errExponent_of_nonpos n hp0]
    exact WithTop.coe_lt_top 0
  · rw [errExponent_of_pos n hp0]
    change ((0 : ℝ) : WithTop ℝ) < ((-Real.logb 2 p / (n : ℝ) : ℝ) : WithTop ℝ)
    rw [WithTop.coe_lt_coe]
    have hlog : Real.logb 2 p < 0 := Real.logb_neg one_lt_two hp0 hp
    exact div_pos (neg_pos.mpr hlog) (Nat.cast_pos.mpr hn)

/-- For every blocklength `n`, `errExponent n` is antitone on `ℝ`. -/
theorem errExponent_antitone (n : ℕ) : Antitone (errExponent n) := by
  intro p₁ p₂ hp
  rcases le_or_gt p₁ 0 with hp₁ | hp₁
  · rw [errExponent_of_nonpos n hp₁]
    exact le_top
  · have hp₂ : 0 < p₂ := hp₁.trans_le hp
    rw [errExponent_of_pos n hp₁, errExponent_of_pos n hp₂, WithTop.coe_le_coe]
    have hlog : Real.logb 2 p₁ ≤ Real.logb 2 p₂ := Real.logb_le_logb_of_le one_lt_two hp₁ hp
    exact div_le_div_of_nonneg_right (neg_le_neg hlog) (Nat.cast_nonneg n)

/-- Exact threshold characterization of the extended error exponent for `0 < n` and `0 ≤ p`:
`(a : WithTop ℝ) < errExponent n p ↔ p < (2 : ℝ) ^ (-(n : ℝ) * a)`. -/
theorem lt_errExponent_iff {n : ℕ} (hn : 0 < n) {p a : ℝ} (hp : 0 ≤ p) :
    (a : WithTop ℝ) < errExponent n p ↔ p < (2 : ℝ) ^ (-(n : ℝ) * a) := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp [WithTop.coe_lt_top, Real.rpow_pos_of_pos zero_lt_two]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [errExponent_of_pos n hp_pos, WithTop.coe_lt_coe, lt_div_iff₀ hn_pos, mul_comm a (n : ℝ),
      lt_neg, neg_mul, ← Real.logb_lt_iff_lt_rpow one_lt_two hp_pos]

/-- Non-strict threshold characterization of the extended error exponent for `0 < n` and `0 ≤ p`:
`(a : WithTop ℝ) ≤ errExponent n p ↔ p ≤ (2 : ℝ) ^ (-(n : ℝ) * a)`. -/
theorem le_errExponent_iff {n : ℕ} (hn : 0 < n) {p a : ℝ} (hp : 0 ≤ p) :
    (a : WithTop ℝ) ≤ errExponent n p ↔ p ≤ (2 : ℝ) ^ (-(n : ℝ) * a) := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp [Real.rpow_nonneg zero_le_two]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [errExponent_of_pos n hp_pos, WithTop.coe_le_coe, le_div_iff₀ hn_pos, mul_comm a (n : ℝ),
      le_neg, neg_mul, ← Real.logb_le_iff_le_rpow one_lt_two hp_pos]

end ErrorExponent

/-! ### Bhattacharyya coefficient and pairwise ML bounds -/

section Bhattacharyya

variable {α β : Type*} [Fintype β]

/-- The **Bhattacharyya coefficient** between input symbols `x, x' : α` under discrete channel
`W : α → PMF β`: $Z(x, x') = \sum_{y \in \beta} \sqrt{W(y \mid x) W(y \mid x')}$. -/
noncomputable def bhattacharyyaCoeff (W : α → PMF β) (x x' : α) : ℝ :=
  ∑ y : β, Real.sqrt ((W x y).toReal * (W x' y).toReal)

/-- Definitional unfolding of `bhattacharyyaCoeff`. -/
theorem bhattacharyyaCoeff_def (W : α → PMF β) (x x' : α) :
    bhattacharyyaCoeff W x x' = ∑ y : β, Real.sqrt ((W x y).toReal * (W x' y).toReal) :=
  rfl

/-- The Bhattacharyya coefficient of an input symbol with itself equals `1`. -/
@[simp, grind =]
theorem bhattacharyyaCoeff_self (W : α → PMF β) (x : α) :
    bhattacharyyaCoeff W x x = 1 := by
  rw [bhattacharyyaCoeff_def]
  simp_rw [Real.sqrt_mul_self ENNReal.toReal_nonneg]
  exact PMF.sum_toReal_eq_one (W x)

/-- Symmetry of the Bhattacharyya coefficient in its two input symbols. -/
theorem bhattacharyyaCoeff_comm (W : α → PMF β) (x x' : α) :
    bhattacharyyaCoeff W x x' = bhattacharyyaCoeff W x' x := by
  simp_rw [bhattacharyyaCoeff_def, mul_comm]

/-- Every Bhattacharyya coefficient `bhattacharyyaCoeff W x x'` is nonnegative. -/
theorem bhattacharyyaCoeff_nonneg (W : α → PMF β) (x x' : α) :
    0 ≤ bhattacharyyaCoeff W x x' :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- Every Bhattacharyya coefficient `bhattacharyyaCoeff W x x'` is at most `1`. -/
theorem bhattacharyyaCoeff_le_one (W : α → PMF β) (x x' : α) :
    bhattacharyyaCoeff W x x' ≤ 1 := by
  rw [bhattacharyyaCoeff_def]
  have hle : ∀ y : β,
      Real.sqrt ((W x y).toReal * (W x' y).toReal) ≤
        ((W x y).toReal + (W x' y).toReal) / 2 := fun y ↦ by
    have hsq : 0 ≤ (Real.sqrt (W x y).toReal - Real.sqrt (W x' y).toReal) ^ 2 := sq_nonneg _
    rw [Real.sqrt_mul ENNReal.toReal_nonneg]
    nlinarith [Real.sq_sqrt (ENNReal.toReal_nonneg (a := W x y)),
      Real.sq_sqrt (ENNReal.toReal_nonneg (a := W x' y))]
  calc
    ∑ y : β, Real.sqrt ((W x y).toReal * (W x' y).toReal)
      ≤ ∑ y : β, ((W x y).toReal + (W x' y).toReal) / 2 :=
        Finset.sum_le_sum fun y _ ↦ hle y
    _ = ((∑ y : β, (W x y).toReal) + ∑ y : β, (W x' y).toReal) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = 1 := by rw [PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one]; norm_num

/-- On a finite measurable output space with measurable singletons, `bhattacharyyaCoeff W x x'`
equals the real value of the extended Hellinger affinity `ehellingerAffinity` between the
output laws `(W x).toMeasure` and `(W x').toMeasure`. -/
theorem bhattacharyyaCoeff_eq_toReal_ehellingerAffinity [MeasurableSpace β]
    [MeasurableSingletonClass β] (W : α → PMF β) (x x' : α) :
    bhattacharyyaCoeff W x x' = (ehellingerAffinity (W x).toMeasure (W x').toMeasure).toReal := by
  rw [bhattacharyyaCoeff_def, ehellingerAffinity_def,
    hellingerIntegral_fintype (W x).toMeasure (by norm_num) (by norm_num)]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hne : ∀ y ∈ (Finset.univ : Finset β),
      (W x).toMeasure {y} ^ (1 / 2 : ℝ) * (W x').toMeasure {y} ^ (1 - 1 / 2 : ℝ) ≠ ∞ := by
    intro y _
    rw [h12, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (PMF.apply_ne_top _ _))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (PMF.apply_ne_top _ _))
  rw [ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [h12, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

/-- The pairwise maximum-likelihood error bound between transmitted symbol `x` and competing
symbol `x'`: the `W x`-probability of outputs `y` satisfying `W x y ≤ W x' y`. -/
noncomputable def pairwiseMLBound (W : α → PMF β) (x x' : α) : ℝ :=
  ∑ y : β, @ite ℝ (W x y ≤ W x' y) (Classical.propDecidable _) (W x y).toReal 0

/-- Definitional unfolding of `pairwiseMLBound`. -/
theorem pairwiseMLBound_def (W : α → PMF β) (x x' : α) :
    pairwiseMLBound W x x' =
      ∑ y : β, @ite ℝ (W x y ≤ W x' y) (Classical.propDecidable _) (W x y).toReal 0 :=
  rfl

/-- Every pairwise ML bound `pairwiseMLBound W x x'` is nonnegative. -/
theorem pairwiseMLBound_nonneg (W : α → PMF β) (x x' : α) :
    0 ≤ pairwiseMLBound W x x' := by
  classical
  rw [pairwiseMLBound_def]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Every pairwise ML bound `pairwiseMLBound W x x'` is at most `1`. -/
theorem pairwiseMLBound_le_one (W : α → PMF β) (x x' : α) :
    pairwiseMLBound W x x' ≤ 1 := by
  classical
  rw [pairwiseMLBound_def, ← PMF.sum_toReal_eq_one (W x)]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

/-- Pointwise comparison `pairwiseMLBound W x x' ≤ bhattacharyyaCoeff W x x'`. -/
theorem pairwiseMLBound_le_bhattacharyyaCoeff (W : α → PMF β) (x x' : α) :
    pairwiseMLBound W x x' ≤ bhattacharyyaCoeff W x x' := by
  classical
  rw [pairwiseMLBound_def, bhattacharyyaCoeff_def]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs with hxy
  · have hle : (W x y).toReal ≤ (W x' y).toReal :=
      ENNReal.toReal_mono (PMF.apply_ne_top _ _) hxy
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
  · exact Real.sqrt_nonneg _

/-- Union bound on `mlErrProb W c m` in terms of the pairwise ML bounds over `k ≠ m`. -/
theorem mlErrProb_le_sum_pairwiseMLBound {M : ℕ} (W : α → PMF β) (c : Fin M → α) (m : Fin M) :
    mlErrProb W c m ≤ ∑ k ∈ Finset.univ.erase m, pairwiseMLBound W (c m) (c k) := by
  classical
  rw [mlErrProb_def]
  simp_rw [pairwiseMLBound_def]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs with hex
  · obtain ⟨k₀, hk₀m, hk₀le⟩ := hex
    have hk₀_mem : k₀ ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hk₀m, Finset.mem_univ k₀⟩
    have hnonneg : ∀ k ∈ Finset.univ.erase m,
        0 ≤ @ite ℝ (W (c m) y ≤ W (c k) y) (Classical.propDecidable _) (W (c m) y).toReal 0 := by
      intro k _
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    refine le_trans ?_ (Finset.single_le_sum hnonneg hk₀_mem)
    rw [ite_eq_left hk₀le]
  · refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

/-- Pairwise Bhattacharyya union bound on `mlErrProb W c m`. -/
theorem mlErrProb_le_sum_bhattacharyyaCoeff {M : ℕ} (W : α → PMF β) (c : Fin M → α)
    (m : Fin M) :
    mlErrProb W c m ≤ ∑ k ∈ Finset.univ.erase m, bhattacharyyaCoeff W (c m) (c k) :=
  (mlErrProb_le_sum_pairwiseMLBound W c m).trans
    (Finset.sum_le_sum fun k _ ↦ pairwiseMLBound_le_bhattacharyyaCoeff W (c m) (c k))

end Bhattacharyya

section ConcavePowerSubadditivity

/-- Concave power subadditivity for finite nonnegative sums: for `0 < s ≤ 1` and `f i ≥ 0` on
`S`, `(∑ i ∈ S, f i) ^ s ≤ ∑ i ∈ S, (f i) ^ s`. -/
theorem rpow_sum_le_sum_rpow {ι : Type*} (S : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ S, 0 ≤ f i) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    (∑ i ∈ S, f i) ^ s ≤ ∑ i ∈ S, f i ^ s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [Real.zero_rpow hs₀.ne']
  | insert a S ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a S)
    have hfS : ∀ i ∈ S, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ S, f i := Finset.sum_nonneg hfS
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.rpow_add_le_add_rpow hfa hsum_nn hs₀.le hs₁).trans
      (add_le_add le_rfl (ih hfS))

variable {α β : Type*} [Fintype β]

/-- Power-subadditive Bhattacharyya union bound on `(mlErrProb W c m) ^ s` for `0 < s ≤ 1`. -/
theorem mlErrProb_rpow_le_sum_bhattacharyyaCoeff_rpow {M : ℕ} (W : α → PMF β)
    (c : Fin M → α) (m : Fin M) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    mlErrProb W c m ^ s ≤
      ∑ k ∈ Finset.univ.erase m, bhattacharyyaCoeff W (c m) (c k) ^ s := by
  calc
    mlErrProb W c m ^ s
      ≤ (∑ k ∈ Finset.univ.erase m, bhattacharyyaCoeff W (c m) (c k)) ^ s :=
        Real.rpow_le_rpow (mlErrProb_nonneg W c m) (mlErrProb_le_sum_bhattacharyyaCoeff W c m)
          hs₀.le
    _ ≤ ∑ k ∈ Finset.univ.erase m, bhattacharyyaCoeff W (c m) (c k) ^ s :=
        rpow_sum_le_sum_rpow (Finset.univ.erase m)
          (fun k _ ↦ bhattacharyyaCoeff_nonneg W (c m) (c k)) hs₀ hs₁

/-- Power-subadditive Bhattacharyya union bound on `(decoderErrProb W c g m) ^ s` for any ML
decoder `g` and `0 < s ≤ 1`. -/
theorem decoderErrProb_rpow_le_sum_bhattacharyyaCoeff_rpow {M : ℕ} (W : α → PMF β)
    (c : Fin M → α) {g : β → Fin M} (hg : IsMLDecoder W c g) (m : Fin M) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    decoderErrProb W c g m ^ s ≤
      ∑ k ∈ Finset.univ.erase m, bhattacharyyaCoeff W (c m) (c k) ^ s := by
  calc
    decoderErrProb W c g m ^ s ≤ mlErrProb W c m ^ s :=
      Real.rpow_le_rpow (decoderErrProb_nonneg W c g m) (hg.decoderErrProb_le_mlErrProb m) hs₀.le
    _ ≤ ∑ k ∈ Finset.univ.erase m, bhattacharyyaCoeff W (c m) (c k) ^ s :=
      mlErrProb_rpow_le_sum_bhattacharyyaCoeff_rpow W c m hs₀ hs₁

/-- Gallager-style `s`-power Bhattacharyya bound on `mlErrProb W c m` for `0 < s ≤ 1`. -/
theorem mlErrProb_le_sum_bhattacharyyaCoeff_rpow {M : ℕ} (W : α → PMF β)
    (c : Fin M → α) (m : Fin M) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    mlErrProb W c m ≤
      ∑ k ∈ Finset.univ.erase m, bhattacharyyaCoeff W (c m) (c k) ^ s := by
  have hpow : mlErrProb W c m ≤ mlErrProb W c m ^ s := by
    rcases (mlErrProb_nonneg W c m).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hs₀.ne']
    · simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hpos (mlErrProb_le_one W c m) hs₁
  exact hpow.trans (mlErrProb_rpow_le_sum_bhattacharyyaCoeff_rpow W c m hs₀ hs₁)

/-- Gallager-style `s`-power Bhattacharyya bound on `decoderErrProb W c g m` for any ML decoder
`g` and `0 < s ≤ 1`. -/
theorem decoderErrProb_le_sum_bhattacharyyaCoeff_rpow {M : ℕ} (W : α → PMF β)
    (c : Fin M → α) {g : β → Fin M} (hg : IsMLDecoder W c g) (m : Fin M) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    decoderErrProb W c g m ≤
      ∑ k ∈ Finset.univ.erase m, bhattacharyyaCoeff W (c m) (c k) ^ s :=
  (hg.decoderErrProb_le_mlErrProb m).trans
    (mlErrProb_le_sum_bhattacharyyaCoeff_rpow W c m hs₀ hs₁)

end ConcavePowerSubadditivity

/-! ### Symmetric $q$-ary channels and non-vacuity witnesses -/

section SymmetricChannelAndWitnesses

/-- The **symmetric $q$-ary channel** on finite alphabet `α` with `2 ≤ Fintype.card α` and
total crossover probability `p ∈ [0, 1]`, retaining symbol `x` with probability `1 - p` and
mapping to each `y ≠ x` with probability `p / (Fintype.card α - 1)`. -/
noncomputable def symChannel (α : Type*) [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : α → PMF α :=
  fun x ↦ PMF.ofFintype
    (fun y ↦ if y = x then ENNReal.ofReal (1 - p)
      else ENNReal.ofReal (p / ((Fintype.card α - 1 : ℕ) : ℝ)))
    (by
      have hq1_pos : (0 : ℝ) < ((Fintype.card α - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < Fintype.card α - 1)
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun y : α ↦ if y = x then ENNReal.ofReal (1 - p)
          else ENNReal.ofReal (p / ((Fintype.card α - 1 : ℕ) : ℝ)))
        (Finset.mem_univ x)
      rw [← hsplit, ite_eq_left rfl]
      have herase : ∑ y ∈ Finset.univ.erase x,
          (if y = x then ENNReal.ofReal (1 - p)
            else ENNReal.ofReal (p / ((Fintype.card α - 1 : ℕ) : ℝ))) =
          ENNReal.ofReal p := by
        have hcongr : ∑ y ∈ Finset.univ.erase x,
            (if y = x then ENNReal.ofReal (1 - p)
              else ENNReal.ofReal (p / ((Fintype.card α - 1 : ℕ) : ℝ))) =
            ∑ _y ∈ Finset.univ.erase x, ENNReal.ofReal (p / ((Fintype.card α - 1 : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun y hy ↦ ite_eq_right (Finset.ne_of_mem_erase hy)
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hq1_pos.ne']
      rw [herase, ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel,
        ENNReal.ofReal_one])

/-- Definitional unfolding of `symChannel` at input `x` as a `PMF` weight function. -/
theorem symChannel_def {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : α) :
    (symChannel α hcard p hp0 hp1 x : α → ℝ≥0∞) =
      fun y ↦ if y = x then ENNReal.ofReal (1 - p)
        else ENNReal.ofReal (p / ((Fintype.card α - 1 : ℕ) : ℝ)) :=
  rfl

/-- Pointwise evaluation of `symChannel`. -/
theorem symChannel_apply {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : α) :
    symChannel α hcard p hp0 hp1 x y =
      if y = x then ENNReal.ofReal (1 - p)
      else ENNReal.ofReal (p / ((Fintype.card α - 1 : ℕ) : ℝ)) :=
  rfl

/-- Diagonal output mass of `symChannel` equals `ENNReal.ofReal (1 - p)`. -/
@[simp, grind =]
theorem symChannel_apply_self {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : α) :
    symChannel α hcard p hp0 hp1 x x = ENNReal.ofReal (1 - p) := by
  rw [symChannel_apply, ite_eq_left rfl]

/-- Off-diagonal output mass of `symChannel` for `y ≠ x` equals
`ENNReal.ofReal (p / (Fintype.card α - 1 : ℕ))`. -/
theorem symChannel_apply_ne {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {x y : α} (hyx : y ≠ x) :
    symChannel α hcard p hp0 hp1 x y = ENNReal.ofReal (p / ((Fintype.card α - 1 : ℕ) : ℝ)) := by
  rw [symChannel_apply, ite_eq_right hyx]

/-- Real diagonal transition probability of `symChannel`. -/
theorem toReal_symChannel_apply_self {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : α) :
    (symChannel α hcard p hp0 hp1 x x).toReal = 1 - p := by
  rw [symChannel_apply_self, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Real off-diagonal transition probability of `symChannel` for `y ≠ x`. -/
theorem toReal_symChannel_apply_ne {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {x y : α} (hyx : y ≠ x) :
    (symChannel α hcard p hp0 hp1 x y).toReal = p / ((Fintype.card α - 1 : ℕ) : ℝ) := by
  rw [symChannel_apply_ne hcard p hp0 hp1 hyx,
    ENNReal.toReal_ofReal (div_nonneg hp0 (Nat.cast_nonneg _))]

/-- Closed-form Bhattacharyya coefficient between distinct input symbols `x ≠ x'` for the
$q$-ary symmetric channel `symChannel`. -/
theorem bhattacharyyaCoeff_symChannel_ne {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {x x' : α} (hxx' : x ≠ x') :
    bhattacharyyaCoeff (symChannel α hcard p hp0 hp1) x x' =
      2 * Real.sqrt ((1 - p) * (p / ((Fintype.card α - 1 : ℕ) : ℝ))) +
        ((Fintype.card α - 2 : ℕ) : ℝ) * (p / ((Fintype.card α - 1 : ℕ) : ℝ)) := by
  let W := symChannel α hcard p hp0 hp1
  let r : ℝ := p / ((Fintype.card α - 1 : ℕ) : ℝ)
  have hr0 : 0 ≤ r := div_nonneg hp0 (Nat.cast_nonneg _)
  rw [bhattacharyyaCoeff_def]
  have h1 := Finset.add_sum_erase Finset.univ
    (fun y : α ↦ Real.sqrt ((W x y).toReal * (W x' y).toReal)) (Finset.mem_univ x)
  have hx'_mem : x' ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxx'.symm, Finset.mem_univ x'⟩
  have h2 := Finset.add_sum_erase (Finset.univ.erase x)
    (fun y : α ↦ Real.sqrt ((W x y).toReal * (W x' y).toReal)) hx'_mem
  rw [← h1, ← h2]
  have hterm_x : Real.sqrt ((W x x).toReal * (W x' x).toReal) = Real.sqrt ((1 - p) * r) := by
    rw [toReal_symChannel_apply_self, toReal_symChannel_apply_ne hcard p hp0 hp1 hxx']
  have hterm_x' : Real.sqrt ((W x x').toReal * (W x' x').toReal) = Real.sqrt ((1 - p) * r) := by
    rw [toReal_symChannel_apply_ne hcard p hp0 hp1 hxx'.symm,
      toReal_symChannel_apply_self, mul_comm]
  have hrest : ∑ y ∈ (Finset.univ.erase x).erase x',
      Real.sqrt ((W x y).toReal * (W x' y).toReal) =
      ((Fintype.card α - 2 : ℕ) : ℝ) * r := by
    have hcongr : ∑ y ∈ (Finset.univ.erase x).erase x',
        Real.sqrt ((W x y).toReal * (W x' y).toReal) =
        ∑ _y ∈ (Finset.univ.erase x).erase x', r := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyx' : y ≠ x' := Finset.ne_of_mem_erase hy
      have hyx : y ≠ x := Finset.ne_of_mem_erase (Finset.erase_subset x' _ hy)
      rw [toReal_symChannel_apply_ne hcard p hp0 hp1 hyx,
        toReal_symChannel_apply_ne hcard p hp0 hp1 hyx', Real.sqrt_mul_self hr0]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hx'_mem,
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, nsmul_eq_mul]
    rfl
  rw [hterm_x, hterm_x', hrest]
  ring

/-- Binary specialization of `bhattacharyyaCoeff_symChannel_ne`: when `Fintype.card α = 2` and
`x ≠ x'`, the Bhattacharyya coefficient equals `2 * Real.sqrt (p * (1 - p))`. -/
theorem bhattacharyyaCoeff_symChannel_two_ne {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (hcard2 : Fintype.card α = 2)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {x x' : α} (hxx' : x ≠ x') :
    bhattacharyyaCoeff (symChannel α hcard p hp0 hp1) x x' =
      2 * Real.sqrt (p * (1 - p)) := by
  rw [bhattacharyyaCoeff_symChannel_ne hcard p hp0 hp1 hxx', hcard2]
  norm_num [mul_comm]

/-- Concrete binary symmetric channel witness at crossover probability `p = 1 / 5`, where the
Bhattacharyya coefficient between `true` and `false` equals `4 / 5`. -/
theorem exists_symChannel_bool_bhattacharyyaCoeff_four_fifths :
    ∃ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      p = 1 / 5 ∧
        bhattacharyyaCoeff (symChannel Bool (by decide) p hp0 hp1) true false = 4 / 5 := by
  refine ⟨1 / 5, by norm_num, by norm_num, rfl, ?_⟩
  rw [bhattacharyyaCoeff_symChannel_two_ne (by decide) (by decide) (1 / 5)
    (by norm_num) (by norm_num) Bool.false_ne_true.symm]
  have hsqrt : Real.sqrt ((1 / 5 : ℝ) * (1 - 1 / 5)) = 2 / 5 := by
    rw [show (1 / 5 : ℝ) * (1 - 1 / 5) = (2 / 5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

/-- Non-vacuity and sharpness witness on the BSC(`1/5`): for the repetition-free binary codebook
`c : Fin 2 → Bool`, the identity decoder `gML` satisfies `IsMLDecoder`, achieves exact error
probability `1 / 5` (strictly below the Bhattacharyya bound `4 / 5`), and strictly outperforms the
inverted non-ML decoder `gFlip`. -/
theorem exists_symChannel_bool_mlDecoder_comparison :
    ∃ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : Fin 2 → Bool) (gML gFlip : Bool → Fin 2),
      let W := symChannel Bool (by decide) p hp0 hp1
      IsMLDecoder W c gML ∧ ¬ IsMLDecoder W c gFlip ∧
        (∀ m : Fin 2, decoderErrProb W c gML m = 1 / 5 ∧ mlErrProb W c m = 1 / 5) ∧
        avgMlErrProb W c = 1 / 5 ∧
        (∀ m : Fin 2, mlErrProb W c m < decoderErrProb W c gFlip m) ∧
        avgMlErrProb W c < bhattacharyyaCoeff W true false := by
  refine ⟨1 / 5, by norm_num, by norm_num, fun i ↦ decide (i = 1),
    fun y ↦ if y then 1 else 0, fun y ↦ if y then 0 else 1, ?_⟩
  dsimp only
  set p : ℝ := 1 / 5
  have hp0 : 0 ≤ p := by norm_num
  have hp1 : p ≤ 1 := by norm_num
  let W := symChannel Bool (by decide) p hp0 hp1
  let c : Fin 2 → Bool := fun i ↦ decide (i = 1)
  let gML : Bool → Fin 2 := fun y ↦ if y then 1 else 0
  let gFlip : Bool → Fin 2 := fun y ↦ if y then 0 else 1
  have hW_self : ∀ x : Bool, W x x = ENNReal.ofReal (4 / 5) := fun x ↦ by
    rw [symChannel_apply_self]; norm_num [p]
  have hW_ne : ∀ {x y : Bool}, y ≠ x → W x y = ENNReal.ofReal (1 / 5) := fun {x y} hyx ↦ by
    rw [symChannel_apply_ne (by decide) p hp0 hp1 hyx]; norm_num [p]
  have hW_self_r : ∀ x : Bool, (W x x).toReal = 4 / 5 := fun x ↦ by
    rw [hW_self, ENNReal.toReal_ofReal (by norm_num)]
  have hW_ne_r : ∀ {x y : Bool}, y ≠ x → (W x y).toReal = 1 / 5 := fun {x y} hyx ↦ by
    rw [hW_ne hyx, ENNReal.toReal_ofReal (by norm_num)]
  have hlt : ENNReal.ofReal (1 / 5) < ENNReal.ofReal (4 / 5) :=
    ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  have hc0 : c 0 = false := rfl
  have hc1 : c 1 = true := rfl
  have hgML0 : gML false = 0 := rfl
  have hgML1 : gML true = 1 := rfl
  have hgFlip0 : gFlip false = 1 := rfl
  have hgFlip1 : gFlip true = 0 := rfl
  have hgML : IsMLDecoder W c gML := fun y ↦ Fin.forall_fin_two.2 <| by
    cases y
    · refine ⟨?_, ?_⟩
      · rw [hgML0, hc0]
      · rw [hgML0, hc0, hc1, hW_ne Bool.false_ne_true, hW_self]; exact hlt.le
    · refine ⟨?_, ?_⟩
      · rw [hgML1, hc0, hc1, hW_ne Bool.false_ne_true.symm, hW_self]; exact hlt.le
      · rw [hgML1, hc1]
  have hnot_gFlip : ¬ IsMLDecoder W c gFlip := fun h ↦ by
    have h0 := h true 1
    rw [hgFlip1, hc1, hc0, hW_self, hW_ne Bool.false_ne_true.symm] at h0
    exact hlt.not_ge h0
  have herr_ML : ∀ m : Fin 2, decoderErrProb W c gML m = 1 / 5 ∧ mlErrProb W c m = 1 / 5 :=
    Fin.forall_fin_two.2 ⟨by
      constructor
      · rw [decoderErrProb_def, Fintype.sum_bool, hc0, hgML1, hgML0,
          ite_eq_right (by decide), ite_eq_left rfl, add_zero]
        exact hW_ne_r Bool.false_ne_true.symm
      · classical
        rw [mlErrProb_def, Fintype.sum_bool, hc0]
        have hno : ¬ ∃ k : Fin 2, k ≠ 0 ∧ W false false ≤ W (c k) false := by
          rw [Fin.exists_fin_two]
          rintro (⟨h0, _⟩ | ⟨_, hle⟩)
          · exact h0 rfl
          · rw [hc1, hW_self, hW_ne Bool.false_ne_true] at hle
            exact hlt.not_ge hle
        have hyes : ∃ k : Fin 2, k ≠ 0 ∧ W false true ≤ W (c k) true :=
          ⟨1, by decide, by rw [hc1, hW_self, hW_ne Bool.false_ne_true.symm]; exact hlt.le⟩
        rw [ite_eq_left hyes, ite_eq_right hno, add_zero]
        exact hW_ne_r Bool.false_ne_true.symm, by
      constructor
      · rw [decoderErrProb_def, Fintype.sum_bool, hc1, hgML1, hgML0,
          ite_eq_left rfl, ite_eq_right (by decide), zero_add]
        exact hW_ne_r Bool.false_ne_true
      · classical
        rw [mlErrProb_def, Fintype.sum_bool, hc1]
        have hno : ¬ ∃ k : Fin 2, k ≠ 1 ∧ W true true ≤ W (c k) true := by
          rw [Fin.exists_fin_two]
          rintro (⟨_, hle⟩ | ⟨h1, _⟩)
          · rw [hc0, hW_self, hW_ne Bool.false_ne_true.symm] at hle
            exact hlt.not_ge hle
          · exact h1 rfl
        have hyes : ∃ k : Fin 2, k ≠ 1 ∧ W true false ≤ W (c k) false :=
          ⟨0, by decide, by rw [hc0, hW_self, hW_ne Bool.false_ne_true]; exact hlt.le⟩
        rw [ite_eq_right hno, ite_eq_left hyes, zero_add]
        exact hW_ne_r Bool.false_ne_true⟩
  have havg : avgMlErrProb W c = 1 / 5 := by
    rw [avgMlErrProb_def, Fin.sum_univ_two, (herr_ML 0).2, (herr_ML 1).2]
    norm_num
  have hflip_gt : ∀ m : Fin 2, mlErrProb W c m < decoderErrProb W c gFlip m :=
    Fin.forall_fin_two.2 ⟨by
      rw [(herr_ML 0).2, decoderErrProb_def, Fintype.sum_bool, hc0, hgFlip1, hgFlip0,
        ite_eq_left rfl, ite_eq_right (by decide), zero_add, hW_self_r]
      norm_num, by
      rw [(herr_ML 1).2, decoderErrProb_def, Fintype.sum_bool, hc1, hgFlip1, hgFlip0,
        ite_eq_right (by decide), ite_eq_left rfl, add_zero, hW_self_r]
      norm_num⟩
  have hlt_Z : avgMlErrProb W c < bhattacharyyaCoeff W true false := by
    obtain ⟨q, hq0, hq1, hq, hZ⟩ := exists_symChannel_bool_bhattacharyyaCoeff_four_fifths
    have hW_eq : W = symChannel Bool (by decide) q hq0 hq1 := by subst hq; rfl
    rw [havg, hW_eq, hZ]
    norm_num
  exact ⟨hgML, hnot_gFlip, herr_ML, havg, hflip_gt, hlt_Z⟩

end SymmetricChannelAndWitnesses

end InformationTheory
