module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Conditional

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Rate-Distortion Theory

Single-letter discrete rate-distortion theory for finite-alphabet memoryless sources, covering
natural-base channel mutual information $I_{\mathrm{nat}}(p, W)$, expected single-letter
distortion $D(p, W, d)$, the distortion-constrained feasible channel set $\mathcal{W}(p, d, D)$,
the information rate-distortion function $R(p, d, D) = \inf_{W \in \mathcal{W}(p, d, D)}
I_{\mathrm{nat}}(p, W)$, nonnegativity, monotonicity, convexity of $R(p, d, \cdot)$, zero-distortion
entropy upper bounds, and binary Hamming distortion benchmarks.

## Main declarations

- `InformationTheory.channelMutualInfoNat`, `InformationTheory.channelMutualInfoNat_def`,
  `InformationTheory.channelMutualInfoNat_eq_log_two_mul_channelMutualInfo`,
  `InformationTheory.toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat`,
  `InformationTheory.channelMutualInfoNat_eq_sub_entropy`,
  `InformationTheory.channelMutualInfoNat_nonneg`, `InformationTheory.channelMutualInfoNat_pure`,
  `InformationTheory.channelMutualInfoNat_channelMix_le`,
  `InformationTheory.add_mul_channelMutualInfoNat_le_mix`.
- `InformationTheory.expectedDistortion`, `InformationTheory.expectedDistortion_def`,
  `InformationTheory.expectedDistortion_pure`, `InformationTheory.expectedDistortion_nonneg`,
  `InformationTheory.expectedDistortion_channelMix`,
  `InformationTheory.expectedDistortion_mix_left`,
  `InformationTheory.expectedDistortion_eq_integral`.
- `InformationTheory.rdFeasibleChannels`, `InformationTheory.rdFeasibleChannels_def`,
  `InformationTheory.mem_rdFeasibleChannels_iff`, `InformationTheory.rdFeasibleChannels_mono`,
  `InformationTheory.channelMix_mem_rdFeasibleChannels`,
  `InformationTheory.convex_rdFeasibleChannels`.
- `InformationTheory.rateDistortion`, `InformationTheory.rateDistortion_def`,
  `InformationTheory.rateDistortion_le_of_mem_rdFeasibleChannels`,
  `InformationTheory.rateDistortion_nonneg`, `InformationTheory.rateDistortion_anti`,
  `InformationTheory.rateDistortion_mix_le`, `InformationTheory.convexOn_rateDistortion`,
  `InformationTheory.rateDistortion_le_rateDistortion_zero`,
  `InformationTheory.rateDistortion_zero_le`,
  `InformationTheory.rateDistortion_zero_le_shannonEntropyReal`,
  `InformationTheory.rateDistortion_le_shannonEntropyReal_of_zero_feasible`.
- `InformationTheory.hammingDistortion`, `InformationTheory.hammingDistortion_def`,
  `InformationTheory.expectedDistortion_binarySymmetricChannel_hamming`,
  `InformationTheory.rateDistortion_hamming_fin2_zero_eq`,
  `InformationTheory.rateDistortion_hamming_fin2_eq_zero_of_one_le`.

## References

* Dilip Arumugam, Benjamin Van Roy, *Deciding What to Learn: A Rate-Distortion Approach*,
  arXiv:2101.06197 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Natural-base channel mutual information -/

section NaturalMutualInfo

variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma log_two_pos_rd : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma mix_toReal_apply_rd {α : Type*} {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF α)
    (x : α) :
    (p.mix hab q x).toReal = (a : ℝ) * (p x).toReal + (b : ℝ) * (q x).toReal := by
  rw [PMF.mix_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top x))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (q.apply_ne_top x)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

/-- Natural-base channel mutual information (in nats)
$I_{\mathrm{nat}}(p, W) = \sum_{x \in X} \sum_{y \in Y} p(x) W(y \mid x)
\log(W(y \mid x) / (p W)(y))$ on finite alphabets `X` and `Y`. -/
def channelMutualInfoNat (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  ∑ x : X, ∑ y : Y,
    (p x).toReal * (W x y).toReal * Real.log ((W x y).toReal / (channelOutputPMF p W y).toReal)

/-- Definitional unfolding of `channelMutualInfoNat`. -/
lemma channelMutualInfoNat_def (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W =
      ∑ x : X, ∑ y : Y,
        (p x).toReal * (W x y).toReal *
          Real.log ((W x y).toReal / (channelOutputPMF p W y).toReal) := rfl

/-- Natural-base channel mutual information equals `Real.log 2 * channelMutualInfo p W`. -/
theorem channelMutualInfoNat_eq_log_two_mul_channelMutualInfo (p : PMF X)
    (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W = Real.log 2 * channelMutualInfo p W := by
  rw [channelMutualInfoNat_def, channelMutualInfo_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Real.logb, mul_left_comm, mul_div_cancel₀ _ log_two_pos_rd.ne']

/-- Bridge between measure-theoretic `mutualInfo` of `(channelJointPMF p W).toMeasure` and
natural-base `channelMutualInfoNat` on finite measurable singleton spaces. -/
theorem toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    (mutualInfo (channelJointPMF p W).toMeasure).toReal = channelMutualInfoNat p W := by
  rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
    ← toReal_mutualInfo_channelJointPMF p W, mul_div_cancel₀ _ log_two_pos_rd.ne']

/-- Entropy-difference identity for `channelMutualInfoNat` in terms of `pmfShannonEntropyReal`. -/
theorem channelMutualInfoNat_eq_sub_pmfShannonEntropyReal (p : PMF X)
    (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W =
      pmfShannonEntropyReal (channelOutputPMF p W) -
        ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x) := by
  rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo, channelMutualInfo_def,
    mul_div_cancel₀ _ log_two_pos_rd.ne']

/-- Entropy-difference identity for `channelMutualInfoNat`:
$I_{\mathrm{nat}}(p, W) = H_{\mathbb{R}}((p W)_{\#}) - \sum_{x \in X} p(x)\,
H_{\mathbb{R}}(W(\cdot \mid x)_{\#})$. -/
theorem channelMutualInfoNat_eq_sub_entropy
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W =
      shannonEntropyReal (channelOutputPMF p W).toMeasure -
        ∑ x : X, (p x).toReal * shannonEntropyReal (W x).toMeasure := by
  simp only [shannonEntropyReal_toMeasure, channelMutualInfoNat_eq_sub_pmfShannonEntropyReal]

/-- Conditional Kullback–Leibler divergence expectation formula for `channelMutualInfoNat`:
$I_{\mathrm{nat}}(p, W) = \sum_{x \in X} p(x)\, D_{\mathrm{KL}}(W(\cdot \mid x) \Vert p W)$. -/
theorem channelMutualInfoNat_eq_sum_discreteKLDiv (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W =
      ∑ x : X, (p x).toReal *
        discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p W y).toReal) := by
  rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
    channelMutualInfo_eq_sum_discreteKLDiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_assoc, mul_comm (Real.log 2), mul_assoc, mul_div_cancel₀ _ log_two_pos_rd.ne']

/-- Natural-base channel mutual information is always nonnegative:
`0 ≤ channelMutualInfoNat p W`. -/
theorem channelMutualInfoNat_nonneg (p : PMF X) (W : DiscreteChannel X Y) :
    0 ≤ channelMutualInfoNat p W := by
  rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]
  exact mul_nonneg log_two_pos_rd.le (channelMutualInfo_nonneg p W)

/-- Natural-base channel mutual information never exceeds `pmfShannonEntropyReal p`. -/
theorem channelMutualInfoNat_le_pmfShannonEntropyReal (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W ≤ pmfShannonEntropyReal p := by
  rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]
  have h := mul_le_mul_of_nonneg_left (channelMutualInfo_le_pmfEntropyBase_two p W)
    log_two_pos_rd.le
  rwa [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
    mul_div_cancel₀ _ log_two_pos_rd.ne'] at h

/-- Natural-base channel mutual information never exceeds `shannonEntropyReal p.toMeasure`. -/
theorem channelMutualInfoNat_le_shannonEntropyReal
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W ≤ shannonEntropyReal p.toMeasure := by
  rw [shannonEntropyReal_toMeasure]
  exact channelMutualInfoNat_le_pmfShannonEntropyReal p W

/-- Input-alphabet cardinality bound: `channelMutualInfoNat p W ≤ Real.log (Fintype.card X)`. -/
theorem channelMutualInfoNat_le_log_card_left (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W ≤ Real.log (Fintype.card X) :=
  (channelMutualInfoNat_le_pmfShannonEntropyReal p W).trans (pmfShannonEntropyReal_le_log_card p)

/-- Output-alphabet cardinality bound: `channelMutualInfoNat p W ≤ Real.log (Fintype.card Y)`. -/
theorem channelMutualInfoNat_le_log_card_right (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W ≤ Real.log (Fintype.card Y) := by
  rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]
  have h := mul_le_mul_of_nonneg_left (channelMutualInfo_le_logb_card_right p W)
    log_two_pos_rd.le
  rwa [Real.logb, mul_div_cancel₀ _ log_two_pos_rd.ne'] at h

/-- Natural-base channel mutual information under a Dirac input `PMF.pure x₀` vanishes. -/
@[simp, grind =]
theorem channelMutualInfoNat_pure (x₀ : X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat (PMF.pure x₀) W = 0 := by
  rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo, channelMutualInfo_pure, mul_zero]

/-- When the input alphabet `X` has at most one element, `channelMutualInfoNat p W = 0`. -/
@[simp]
theorem channelMutualInfoNat_eq_zero_of_subsingleton_left [Subsingleton X] (p : PMF X)
    (W : DiscreteChannel X Y) : channelMutualInfoNat p W = 0 := by
  rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
    channelMutualInfo_eq_zero_of_subsingleton_left, mul_zero]

/-- When the output alphabet `Y` has at most one element, `channelMutualInfoNat p W = 0`. -/
@[simp]
theorem channelMutualInfoNat_eq_zero_of_subsingleton_right [Subsingleton Y] (p : PMF X)
    (W : DiscreteChannel X Y) : channelMutualInfoNat p W = 0 := by
  rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
    channelMutualInfo_eq_zero_of_subsingleton_right, mul_zero]

/-- **Convexity of natural-base channel mutual information in the channel kernel `W`**:
$I_{\mathrm{nat}}(p, a W_1 + b W_2) \le a\, I_{\mathrm{nat}}(p, W_1) + b\, I_{\mathrm{nat}}(p, W_2)$
for `a + b = 1`. -/
theorem channelMutualInfoNat_channelMix_le {a b : ℝ≥0} (hab : a + b = 1) (p : PMF X)
    (W₁ W₂ : DiscreteChannel X Y) :
    channelMutualInfoNat p (channelMix hab W₁ W₂) ≤
      (a : ℝ) * channelMutualInfoNat p W₁ + (b : ℝ) * channelMutualInfoNat p W₂ := by
  simp only [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]
  have h := mul_le_mul_of_nonneg_left (channelMutualInfo_channelMix_le hab p W₁ W₂)
    log_two_pos_rd.le
  linarith

/-- **Concavity of natural-base channel mutual information in the input distribution `p`**:
$a\, I_{\mathrm{nat}}(p_1, W) + b\, I_{\mathrm{nat}}(p_2, W) \le
I_{\mathrm{nat}}(a p_1 + b p_2, W)$ for `a + b = 1`. -/
theorem add_mul_channelMutualInfoNat_le_mix {a b : ℝ≥0} (hab : a + b = 1) (p₁ p₂ : PMF X)
    (W : DiscreteChannel X Y) :
    (a : ℝ) * channelMutualInfoNat p₁ W + (b : ℝ) * channelMutualInfoNat p₂ W ≤
      channelMutualInfoNat (p₁.mix hab p₂) W := by
  simp only [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]
  have h := mul_le_mul_of_nonneg_left (add_mul_channelMutualInfo_le_mix hab p₁ p₂ W)
    log_two_pos_rd.le
  linarith

end NaturalMutualInfo

/-! ### Expected single-letter distortion -/

section ExpectedDistortion

variable {Ω X Y : Type*}

/-- Expected single-letter distortion
$D(p, W, d) = \sum_{x \in X} \sum_{y \in Y} p(x) W(y \mid x)\, d(x, y)$
for input source `p : PMF X`, test channel `W : DiscreteChannel X Y`, and distortion function
`d : X → Y → ℝ`. -/
def expectedDistortion [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y)
    (d : X → Y → ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y, (p x).toReal * (W x y).toReal * d x y

/-- Definitional unfolding of `expectedDistortion`. -/
lemma expectedDistortion_def [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y)
    (d : X → Y → ℝ) :
    expectedDistortion p W d = ∑ x : X, ∑ y : Y, (p x).toReal * (W x y).toReal * d x y := rfl

/-- Joint-PMF sum expression for `expectedDistortion`. -/
theorem expectedDistortion_eq_sum_channelJointPMF [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) (d : X → Y → ℝ) :
    expectedDistortion p W d = ∑ z : X × Y, (channelJointPMF p W z).toReal * d z.1 z.2 := by
  rw [expectedDistortion_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [channelJointPMF_apply, ENNReal.toReal_mul]

/-- Expected distortion under a Dirac source `PMF.pure x₀` reduces to the row sum at `x₀`. -/
@[simp, grind =]
theorem expectedDistortion_pure [Fintype X] [Fintype Y] (x₀ : X) (W : DiscreteChannel X Y)
    (d : X → Y → ℝ) :
    expectedDistortion (PMF.pure x₀) W d = ∑ y : Y, (W x₀ y).toReal * d x₀ y := by
  classical
  rw [expectedDistortion_def, Finset.sum_eq_single x₀]
  · simp [PMF.pure_apply]
  · intro x _ hx; simp [PMF.pure_apply, hx]
  · intro hx₀; exact False.elim (hx₀ (Finset.mem_univ x₀))

/-- Expected distortion is nonnegative whenever the distortion function `d` is pointwise
nonnegative. -/
theorem expectedDistortion_nonneg [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y)
    {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) :
    0 ≤ expectedDistortion p W d :=
  Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hd x y)

/-- Monotonicity of `expectedDistortion` in the distortion function `d`. -/
theorem expectedDistortion_le_of_le [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y)
    {d₁ d₂ : X → Y → ℝ} (hd : ∀ x y, d₁ x y ≤ d₂ x y) :
    expectedDistortion p W d₁ ≤ expectedDistortion p W d₂ :=
  Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_left (hd x y) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- If `d x y ≤ M` pointwise, then `expectedDistortion p W d ≤ M`. -/
theorem expectedDistortion_le_const [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y)
    {d : X → Y → ℝ} {M : ℝ} (hd : ∀ x y, d x y ≤ M) :
    expectedDistortion p W d ≤ M := by
  calc expectedDistortion p W d
      ≤ ∑ x : X, ∑ y : Y, (p x).toReal * (W x y).toReal * M :=
        expectedDistortion_le_of_le p W hd
    _ = ∑ x : X, (p x).toReal * ((∑ y : Y, (W x y).toReal) * M) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
    _ = (∑ x : X, (p x).toReal) * M := by
        simp_rw [(W _).sum_toReal_eq_one, one_mul, ← Finset.sum_mul]
    _ = M := by rw [p.sum_toReal_eq_one, one_mul]

/-- Affine linearity of `expectedDistortion` in convex mixtures of test channels. -/
theorem expectedDistortion_channelMix [Fintype X] [Fintype Y] {a b : ℝ≥0} (hab : a + b = 1)
    (p : PMF X) (W₁ W₂ : DiscreteChannel X Y) (d : X → Y → ℝ) :
    expectedDistortion p (channelMix hab W₁ W₂) d =
      (a : ℝ) * expectedDistortion p W₁ d + (b : ℝ) * expectedDistortion p W₂ d := by
  simp only [expectedDistortion_def, channelMix_apply, mix_toReal_apply_rd hab,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Affine linearity of `expectedDistortion` in convex mixtures of input distributions. -/
theorem expectedDistortion_mix_left [Fintype X] [Fintype Y] {a b : ℝ≥0} (hab : a + b = 1)
    (p₁ p₂ : PMF X) (W : DiscreteChannel X Y) (d : X → Y → ℝ) :
    expectedDistortion (p₁.mix hab p₂) W d =
      (a : ℝ) * expectedDistortion p₁ W d + (b : ℝ) * expectedDistortion p₂ W d := by
  simp only [expectedDistortion_def, mix_toReal_apply_rd hab,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Random-variable expectation bridge: whenever `(U, V)_\# P = (p \ltimes W)_\#`,
`expectedDistortion p W d` equals the Bochner integral `∫ ω, d (U ω) (V ω) ∂P`. -/
theorem expectedDistortion_eq_integral [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} {U : Ω → X} {V : Ω → Y}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {p : PMF X} {W : DiscreteChannel X Y}
    (hUV : P.map (fun ω ↦ (U ω, V ω)) = (channelJointPMF p W).toMeasure)
    (d : X → Y → ℝ) :
    expectedDistortion p W d = ∫ ω, d (U ω) (V ω) ∂P := by
  have hmeas : AEStronglyMeasurable (fun z : X × Y ↦ d z.1 z.2)
      (P.map fun ω ↦ (U ω, V ω)) :=
    (Measurable.of_discrete (f := fun z : X × Y ↦ d z.1 z.2)).aestronglyMeasurable
  have hint : ∫ z : X × Y, d z.1 z.2 ∂(channelJointPMF p W).toMeasure =
      ∑ z : X × Y, (channelJointPMF p W z).toReal * d z.1 z.2 := by
    rw [PMF.integral_eq_sum]
    exact Finset.sum_congr rfl fun z _ ↦ smul_eq_mul _ _
  rw [expectedDistortion_eq_sum_channelJointPMF, ← hint, ← hUV,
    integral_map (hU.prodMk hV) hmeas]

end ExpectedDistortion

/-! ### Feasible test channels and the rate-distortion function -/

section RateDistortionFunction

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Set of distortion-`D`-feasible discrete test channels
$\mathcal{W}(p, d, D) = \{W : X \to \mathrm{PMF}\,Y \mid D(p, W, d) \le D\}$. -/
def rdFeasibleChannels (p : PMF X) (d : X → Y → ℝ) (D : ℝ) : Set (DiscreteChannel X Y) :=
  {W | expectedDistortion p W d ≤ D}

/-- Definitional unfolding of `rdFeasibleChannels`. -/
lemma rdFeasibleChannels_def (p : PMF X) (d : X → Y → ℝ) (D : ℝ) :
    rdFeasibleChannels p d D = {W | expectedDistortion p W d ≤ D} := rfl

/-- Membership characterization for `rdFeasibleChannels`. -/
@[simp, grind =]
theorem mem_rdFeasibleChannels_iff {p : PMF X} {d : X → Y → ℝ} {D : ℝ}
    {W : DiscreteChannel X Y} :
    W ∈ rdFeasibleChannels p d D ↔ expectedDistortion p W d ≤ D := Iff.rfl

/-- Monotonicity of `rdFeasibleChannels` in the distortion threshold `D`. -/
theorem rdFeasibleChannels_mono (p : PMF X) (d : X → Y → ℝ) {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) :
    rdFeasibleChannels p d D₁ ⊆ rdFeasibleChannels p d D₂ :=
  fun _ hW ↦ le_trans hW hD

/-- A convex mixture `channelMix hab W₁ W₂` of test channels feasible at distortions `D₁` and `D₂`
is feasible at distortion `a * D₁ + b * D₂`. -/
theorem channelMix_mem_rdFeasibleChannels {p : PMF X} {d : X → Y → ℝ} {D₁ D₂ : ℝ}
    {a b : ℝ≥0} (hab : a + b = 1) {W₁ W₂ : DiscreteChannel X Y}
    (hW₁ : W₁ ∈ rdFeasibleChannels p d D₁) (hW₂ : W₂ ∈ rdFeasibleChannels p d D₂) :
    channelMix hab W₁ W₂ ∈ rdFeasibleChannels p d ((a : ℝ) * D₁ + (b : ℝ) * D₂) := by
  rw [mem_rdFeasibleChannels_iff] at hW₁ hW₂ ⊢
  rw [expectedDistortion_channelMix]
  exact add_le_add (mul_le_mul_of_nonneg_left hW₁ a.coe_nonneg)
    (mul_le_mul_of_nonneg_left hW₂ b.coe_nonneg)

/-- Convexity of the feasible channel set `rdFeasibleChannels p d D` under `channelMix`. -/
theorem convex_rdFeasibleChannels (p : PMF X) (d : X → Y → ℝ) (D : ℝ)
    {a b : ℝ≥0} (hab : a + b = 1) {W₁ W₂ : DiscreteChannel X Y}
    (hW₁ : W₁ ∈ rdFeasibleChannels p d D) (hW₂ : W₂ ∈ rdFeasibleChannels p d D) :
    channelMix hab W₁ W₂ ∈ rdFeasibleChannels p d D := by
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hmix := channelMix_mem_rdFeasibleChannels hab hW₁ hW₂
  rwa [← add_mul, hab_r, one_mul] at hmix

/-- Single-letter information rate-distortion function (in nats)
$R(p, d, D) = \inf_{W \in \mathcal{W}(p, d, D)} I_{\mathrm{nat}}(p, W)$. -/
def rateDistortion (p : PMF X) (d : X → Y → ℝ) (D : ℝ) : ℝ :=
  sInf (channelMutualInfoNat p '' rdFeasibleChannels p d D)

/-- Definitional unfolding of `rateDistortion`. -/
lemma rateDistortion_def (p : PMF X) (d : X → Y → ℝ) (D : ℝ) :
    rateDistortion p d D = sInf (channelMutualInfoNat p '' rdFeasibleChannels p d D) := rfl

/-- The image of any set of discrete channels under `channelMutualInfoNat p` is bounded below by
`0`. -/
theorem bddBelow_image_channelMutualInfoNat (p : PMF X) (S : Set (DiscreteChannel X Y)) :
    BddBelow (channelMutualInfoNat p '' S) :=
  ⟨0, by rintro _ ⟨W, _, rfl⟩; exact channelMutualInfoNat_nonneg p W⟩

/-- Every feasible test channel `W ∈ rdFeasibleChannels p d D` bounds `rateDistortion p d D` from
above: `rateDistortion p d D ≤ channelMutualInfoNat p W`. -/
theorem rateDistortion_le_of_mem_rdFeasibleChannels {p : PMF X} {d : X → Y → ℝ} {D : ℝ}
    {W : DiscreteChannel X Y} (hW : W ∈ rdFeasibleChannels p d D) :
    rateDistortion p d D ≤ channelMutualInfoNat p W :=
  csInf_le (bddBelow_image_channelMutualInfoNat p _) ⟨W, hW, rfl⟩

/-- Nonnegativity of `rateDistortion p d D` whenever `rdFeasibleChannels p d D` is nonempty. -/
theorem rateDistortion_nonneg {p : PMF X} {d : X → Y → ℝ} {D : ℝ}
    (hne : (rdFeasibleChannels p d D).Nonempty) :
    0 ≤ rateDistortion p d D :=
  le_csInf (hne.image _) (by rintro _ ⟨W, _, rfl⟩; exact channelMutualInfoNat_nonneg p W)

/-- Antitonicity (nonincreasing monotonicity) of `rateDistortion p d` in the distortion threshold
`D` on its feasible domain. -/
theorem rateDistortion_anti (p : PMF X) (d : X → Y → ℝ) {D₁ D₂ : ℝ}
    (hne : (rdFeasibleChannels p d D₁).Nonempty) (hD : D₁ ≤ D₂) :
    rateDistortion p d D₂ ≤ rateDistortion p d D₁ :=
  csInf_le_csInf (bddBelow_image_channelMutualInfoNat p _) (hne.image _)
    (Set.image_mono (rdFeasibleChannels_mono p d hD))

/-- **Mixture convexity inequality for `rateDistortion`**: for `a, b : ℝ≥0` with `a + b = 1` and
feasible distortion levels `D₁, D₂`,
$R(p, d, a D_1 + b D_2) \le a\, R(p, d, D_1) + b\, R(p, d, D_2)$. -/
theorem rateDistortion_mix_le (p : PMF X) (d : X → Y → ℝ) {D₁ D₂ : ℝ}
    (hne₁ : (rdFeasibleChannels p d D₁).Nonempty)
    (hne₂ : (rdFeasibleChannels p d D₂).Nonempty)
    {a b : ℝ≥0} (hab : a + b = 1) :
    rateDistortion p d ((a : ℝ) * D₁ + (b : ℝ) * D₂) ≤
      (a : ℝ) * rateDistortion p d D₁ + (b : ℝ) * rateDistortion p d D₂ := by
  have hpair : ∀ (W₁ W₂ : DiscreteChannel X Y),
      W₁ ∈ rdFeasibleChannels p d D₁ → W₂ ∈ rdFeasibleChannels p d D₂ →
        rateDistortion p d ((a : ℝ) * D₁ + (b : ℝ) * D₂) ≤
          (a : ℝ) * channelMutualInfoNat p W₁ + (b : ℝ) * channelMutualInfoNat p W₂ :=
    fun W₁ W₂ hW₁ hW₂ ↦
      (rateDistortion_le_of_mem_rdFeasibleChannels
        (channelMix_mem_rdFeasibleChannels hab hW₁ hW₂)).trans
        (channelMutualInfoNat_channelMix_le hab p W₁ W₂)
  rcases eq_or_lt_of_le a.coe_nonneg with ha0 | ha_pos
  · have hb1 : (b : ℝ) = 1 := by
      have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
      linarith
    have hD : (a : ℝ) * D₁ + (b : ℝ) * D₂ = D₂ := by rw [← ha0, hb1]; ring
    rw [hD, ← ha0, zero_mul, zero_add, hb1, one_mul]
  rcases eq_or_lt_of_le b.coe_nonneg with hb0 | hb_pos
  · have ha1 : (a : ℝ) = 1 := by
      have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
      linarith
    have hD : (a : ℝ) * D₁ + (b : ℝ) * D₂ = D₁ := by rw [← hb0, ha1]; ring
    rw [hD, ← hb0, zero_mul, add_zero, ha1, one_mul]
  have hstep1 : ∀ (W₂ : DiscreteChannel X Y), W₂ ∈ rdFeasibleChannels p d D₂ →
      rateDistortion p d ((a : ℝ) * D₁ + (b : ℝ) * D₂) ≤
        (a : ℝ) * rateDistortion p d D₁ + (b : ℝ) * channelMutualInfoNat p W₂ := by
    intro W₂ hW₂
    have hdiv :
        (rateDistortion p d ((a : ℝ) * D₁ + (b : ℝ) * D₂) -
            (b : ℝ) * channelMutualInfoNat p W₂) / (a : ℝ) ≤
          rateDistortion p d D₁ := by
      rw [rateDistortion_def]
      refine le_csInf (hne₁.image _) ?_
      rintro _ ⟨W₁, hW₁, rfl⟩
      rw [div_le_iff₀ ha_pos]
      have hp := hpair W₁ W₂ hW₁ hW₂
      rw [rateDistortion_def] at hp
      linarith [show channelMutualInfoNat p W₁ * (a : ℝ) =
        (a : ℝ) * channelMutualInfoNat p W₁ from mul_comm _ _]
    rw [div_le_iff₀ ha_pos] at hdiv
    linarith [show rateDistortion p d D₁ * (a : ℝ) =
      (a : ℝ) * rateDistortion p d D₁ from mul_comm _ _]
  have hstep2 :
      (rateDistortion p d ((a : ℝ) * D₁ + (b : ℝ) * D₂) -
          (a : ℝ) * rateDistortion p d D₁) / (b : ℝ) ≤
        rateDistortion p d D₂ := by
    rw [rateDistortion_def]
    refine le_csInf (hne₂.image _) ?_
    rintro _ ⟨W₂, hW₂, rfl⟩
    rw [div_le_iff₀ hb_pos]
    have hp := hstep1 W₂ hW₂
    rw [rateDistortion_def] at hp
    linarith [show channelMutualInfoNat p W₂ * (b : ℝ) =
      (b : ℝ) * channelMutualInfoNat p W₂ from mul_comm _ _]
  rw [div_le_iff₀ hb_pos] at hstep2
  linarith [show rateDistortion p d D₂ * (b : ℝ) =
    (b : ℝ) * rateDistortion p d D₂ from mul_comm _ _]

/-- **Convexity of the rate-distortion function** `rateDistortion p d` on its feasible distortion
domain `{D : ℝ | (rdFeasibleChannels p d D).Nonempty}`. -/
theorem convexOn_rateDistortion (p : PMF X) (d : X → Y → ℝ) :
    ConvexOn ℝ {D : ℝ | (rdFeasibleChannels p d D).Nonempty} (rateDistortion p d) := by
  refine ⟨?_, ?_⟩
  · rintro D₁ ⟨W₁, hW₁⟩ D₂ ⟨W₂, hW₂⟩ a b ha hb hab
    let a' : ℝ≥0 := ⟨a, ha⟩
    let b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := Nonneg.ext hab
    exact ⟨channelMix hab' W₁ W₂, channelMix_mem_rdFeasibleChannels hab' hW₁ hW₂⟩
  · rintro D₁ hne₁ D₂ hne₂ a b ha hb hab
    let a' : ℝ≥0 := ⟨a, ha⟩
    let b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := Nonneg.ext hab
    exact rateDistortion_mix_le p d hne₁ hne₂ hab'

end RateDistortionFunction

/-! ### Zero-distortion bounds and binary Hamming distortion benchmarks -/

section ZeroDistortionAndBenchmarks

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Expected distortion of the identity channel `fun x ↦ PMF.pure x` equals
`∑ x : X, (p x).toReal * d x x`. -/
theorem expectedDistortion_idChannel (p : PMF X) (d : X → X → ℝ) :
    expectedDistortion p (fun x ↦ PMF.pure x) d = ∑ x : X, (p x).toReal * d x x := by
  classical
  rw [expectedDistortion_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single x]
  · simp [PMF.pure_apply]
  · intro y _ hy; simp [PMF.pure_apply, hy]
  · intro hx; exact False.elim (hx (Finset.mem_univ x))

/-- Natural-base channel mutual information of the identity channel `fun x ↦ PMF.pure x` equals
`pmfShannonEntropyReal p`. -/
theorem channelMutualInfoNat_idChannel (p : PMF X) :
    channelMutualInfoNat p (fun x ↦ PMF.pure x) = pmfShannonEntropyReal p := by
  have hout : channelOutputPMF p (fun x ↦ PMF.pure x) = p := PMF.bind_pure p
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hout]
  simp [pmfShannonEntropyReal_pure]

/-- If zero distortion is feasible (`(rdFeasibleChannels p d 0).Nonempty`) and `0 ≤ D`, then
`rateDistortion p d D ≤ rateDistortion p d 0`. -/
theorem rateDistortion_le_rateDistortion_zero {p : PMF X} {d : X → Y → ℝ}
    {W₀ : DiscreteChannel X Y} (hW : W₀ ∈ rdFeasibleChannels p d 0) {D : ℝ} (hD : 0 ≤ D) :
    rateDistortion p d D ≤ rateDistortion p d 0 :=
  rateDistortion_anti p d ⟨W₀, hW⟩ hD

/-- Any zero-distortion feasible test channel `W₀ ∈ rdFeasibleChannels p d 0` bounds
`rateDistortion p d 0` from above: `rateDistortion p d 0 ≤ channelMutualInfoNat p W₀`. -/
theorem rateDistortion_zero_le {p : PMF X} {d : X → Y → ℝ}
    {W₀ : DiscreteChannel X Y} (hW : W₀ ∈ rdFeasibleChannels p d 0) :
    rateDistortion p d 0 ≤ channelMutualInfoNat p W₀ :=
  rateDistortion_le_of_mem_rdFeasibleChannels hW

/-- When zero distortion is feasible, `rateDistortion p d 0 ≤ shannonEntropyReal p.toMeasure`. -/
theorem rateDistortion_zero_le_shannonEntropyReal
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {p : PMF X} {d : X → Y → ℝ}
    {W₀ : DiscreteChannel X Y} (hW : W₀ ∈ rdFeasibleChannels p d 0) :
    rateDistortion p d 0 ≤ shannonEntropyReal p.toMeasure :=
  (rateDistortion_zero_le hW).trans (channelMutualInfoNat_le_shannonEntropyReal p W₀)

/-- Combined zero-distortion and source-entropy upper bound chain: if
`W₀ ∈ rdFeasibleChannels p d 0` and `0 ≤ D`, then
`rateDistortion p d D ≤ rateDistortion p d 0 ≤ channelMutualInfoNat p W₀ ≤
shannonEntropyReal p.toMeasure`. -/
theorem rateDistortion_le_shannonEntropyReal_of_zero_feasible
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {p : PMF X} {d : X → Y → ℝ}
    {W₀ : DiscreteChannel X Y} (hW : W₀ ∈ rdFeasibleChannels p d 0) {D : ℝ} (hD : 0 ≤ D) :
    rateDistortion p d D ≤ rateDistortion p d 0 ∧
      rateDistortion p d 0 ≤ channelMutualInfoNat p W₀ ∧
      channelMutualInfoNat p W₀ ≤ shannonEntropyReal p.toMeasure :=
  ⟨rateDistortion_le_rateDistortion_zero hW hD,
    rateDistortion_zero_le hW,
    channelMutualInfoNat_le_shannonEntropyReal p W₀⟩

/-- Single-letter Hamming distortion `hammingDistortion α x y = if x = y then 0 else 1`. -/
def hammingDistortion (α : Type*) [DecidableEq α] (x y : α) : ℝ :=
  if x = y then 0 else 1

/-- Definitional unfolding of `hammingDistortion`. -/
lemma hammingDistortion_def (α : Type*) [DecidableEq α] (x y : α) :
    hammingDistortion α x y = if x = y then 0 else 1 := rfl

/-- Hamming distortion vanishes on identical symbols. -/
@[simp, grind =]
theorem hammingDistortion_self (α : Type*) [DecidableEq α] (x : α) :
    hammingDistortion α x x = 0 := by
  simp [hammingDistortion_def]

/-- Hamming distortion equals `1` on distinct symbols. -/
@[simp]
theorem hammingDistortion_of_ne {α : Type*} [DecidableEq α] {x y : α} (hxy : x ≠ y) :
    hammingDistortion α x y = 1 := by
  simp [hammingDistortion_def, hxy]

/-- Hamming distortion is always nonnegative. -/
theorem hammingDistortion_nonneg (α : Type*) [DecidableEq α] (x y : α) :
    0 ≤ hammingDistortion α x y := by
  rw [hammingDistortion_def]; split_ifs <;> norm_num

/-- Hamming distortion is always at most `1`. -/
theorem hammingDistortion_le_one (α : Type*) [DecidableEq α] (x y : α) :
    hammingDistortion α x y ≤ 1 := by
  rw [hammingDistortion_def]; split_ifs <;> norm_num

/-- For any Boolean source `p : PMF Bool` and crossover probability `ε ∈ [0, 1]`, the expected
Hamming distortion across `binarySymmetricChannel ε hε0 hε1` equals `ε`. -/
@[simp]
theorem expectedDistortion_binarySymmetricChannel_hamming (p : PMF Bool) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    expectedDistortion p (binarySymmetricChannel ε hε0 hε1) (hammingDistortion Bool) = ε := by
  rw [expectedDistortion_def]
  have hrow : ∀ x : Bool,
      (∑ y : Bool, (binarySymmetricChannel ε hε0 hε1 x y).toReal * hammingDistortion Bool x y) =
        ε := fun x ↦ by
    simp_rw [toReal_binarySymmetricChannel_apply, hammingDistortion_def]
    cases x <;> simp
  simp_rw [mul_assoc (p _).toReal, ← Finset.mul_sum, hrow, ← Finset.sum_mul, p.sum_toReal_eq_one,
    one_mul]

/-- **Binary zero-distortion benchmark**: for every binary source `p : PMF (Fin 2)` under Hamming
distortion, the zero-distortion rate-distortion value equals the natural-base source entropy
$R(p, d_H, 0) = H_{\mathrm{nat}}(p)$. -/
theorem rateDistortion_hamming_fin2_zero_eq (p : PMF (Fin 2)) :
    rateDistortion p (hammingDistortion (Fin 2)) 0 = pmfShannonEntropyReal p := by
  let d := hammingDistortion (Fin 2)
  let W₀ : DiscreteChannel (Fin 2) (Fin 2) := fun x ↦ PMF.pure x
  have hW₀_feas : W₀ ∈ rdFeasibleChannels p d 0 := by
    rw [mem_rdFeasibleChannels_iff, expectedDistortion_idChannel]
    simp [d]
  have hne₀ : (rdFeasibleChannels p d 0).Nonempty := ⟨W₀, hW₀_feas⟩
  refine le_antisymm ?_ ?_
  · exact (rateDistortion_zero_le hW₀_feas).trans_eq (channelMutualInfoNat_idChannel p)
  · rw [rateDistortion_def]
    refine le_csInf (hne₀.image _) ?_
    rintro _ ⟨W, hW, rfl⟩
    rw [mem_rdFeasibleChannels_iff, expectedDistortion_def] at hW
    have hterm_nn : ∀ x y : Fin 2,
        0 ≤ (p x).toReal * (W x y).toReal * d x y := fun x y ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (hammingDistortion_nonneg (Fin 2) x y)
    have hzero_off : ∀ x y : Fin 2, x ≠ y → (p x).toReal * (W x y).toReal = 0 := by
      intro x y hxy
      have hle1 : (p x).toReal * (W x y).toReal * d x y ≤
          ∑ y' : Fin 2, (p x).toReal * (W x y').toReal * d x y' :=
        Finset.single_le_sum (fun y' _ ↦ hterm_nn x y') (Finset.mem_univ y)
      have hle2 : ∑ y' : Fin 2, (p x).toReal * (W x y').toReal * d x y' ≤ 0 :=
        (Finset.single_le_sum
          (fun x' _ ↦ Finset.sum_nonneg fun y' _ ↦ hterm_nn x' y')
          (Finset.mem_univ x)).trans hW
      have heq0 : (p x).toReal * (W x y).toReal * d x y = 0 :=
        le_antisymm (hle1.trans hle2) (hterm_nn x y)
      simpa [d, hxy] using heq0
    have hdiag : ∀ x : Fin 2, (p x).toReal ≠ 0 → (W x x).toReal = 1 := by
      intro x hpx
      have hsumW := (W x).sum_toReal_eq_one
      rw [Fin.sum_univ_two] at hsumW
      fin_cases x <;> dsimp at hpx hsumW ⊢
      · have h01 : (W 0 1).toReal = 0 :=
          (mul_eq_zero.mp (hzero_off 0 1 (by decide))).resolve_left hpx
        linarith
      · have h10 : (W 1 0).toReal = 0 :=
          (mul_eq_zero.mp (hzero_off 1 0 (by decide))).resolve_left hpx
        linarith
    have hout : ∀ y : Fin 2, (channelOutputPMF p W y).toReal = (p y).toReal := by
      intro y
      rw [toReal_channelOutputPMF_apply, Fin.sum_univ_two]
      fin_cases y <;> dsimp
      · have h10 : (p 1).toReal * (W 1 0).toReal = 0 := hzero_off 1 0 (by decide)
        by_cases hp0 : (p 0).toReal = 0
        · simp [hp0, h10]
        · simp [hdiag 0 hp0, h10]
      · have h01 : (p 0).toReal * (W 0 1).toReal = 0 := hzero_off 0 1 (by decide)
        by_cases hp1 : (p 1).toReal = 0
        · simp [hp1, h01]
        · simp [hdiag 1 hp1, h01]
    have hcond : ∀ x : Fin 2, (p x).toReal * pmfShannonEntropyReal (W x) = 0 := by
      intro x
      by_cases hpx : (p x).toReal = 0
      · simp [hpx]
      · have hxx := hdiag x hpx
        have hsumW := (W x).sum_toReal_eq_one
        rw [pmfShannonEntropyReal_def, Fin.sum_univ_two]
        rw [Fin.sum_univ_two] at hsumW
        fin_cases x <;> dsimp at hxx hsumW ⊢
        · have h01 : (W 0 1).toReal = 0 := by linarith
          simp [hxx, h01]
        · have h10 : (W 1 0).toReal = 0 := by linarith
          simp [hxx, h10]
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, pmfShannonEntropyReal_def,
      pmfShannonEntropyReal_def]
    simp_rw [hout, hcond]
    simp

/-- For distortion budgets `1 ≤ D`, the rate-distortion function of any binary source
`p : PMF (Fin 2)` under Hamming distortion vanishes:
`rateDistortion p (hammingDistortion (Fin 2)) D = 0`. -/
theorem rateDistortion_hamming_fin2_eq_zero_of_one_le (p : PMF (Fin 2)) {D : ℝ} (hD : 1 ≤ D) :
    rateDistortion p (hammingDistortion (Fin 2)) D = 0 := by
  let Wconst : DiscreteChannel (Fin 2) (Fin 2) := fun _ ↦ PMF.pure 0
  have hfeas : Wconst ∈ rdFeasibleChannels p (hammingDistortion (Fin 2)) D := by
    rw [mem_rdFeasibleChannels_iff]
    exact (expectedDistortion_le_const p Wconst
      (fun x y ↦ hammingDistortion_le_one (Fin 2) x y)).trans hD
  have hmi0 : channelMutualInfoNat p Wconst = 0 := by
    have hout : channelOutputPMF p Wconst = PMF.pure 0 := by
      ext y
      simp only [channelOutputPMF_def, Wconst, PMF.bind_const]
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hout]
    simp [Wconst, pmfShannonEntropyReal_pure]
  refine le_antisymm ?_ (rateDistortion_nonneg ⟨Wconst, hfeas⟩)
  rw [← hmi0]
  exact rateDistortion_le_of_mem_rdFeasibleChannels hfeas

end ZeroDistortionAndBenchmarks

end InformationTheory

end
