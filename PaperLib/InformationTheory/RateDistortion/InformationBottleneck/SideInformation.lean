module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.RateDistortion.BitMeasures
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Base-2 Information Measures, Side-Information Gain, and Conditional Data Processing

Discrete base-2 Kullback–Leibler divergence, base-2 mutual and conditional mutual information
(factored onto `InformationTheory.bitMutualInfoRV` and `InformationTheory.bitCondMutualInfoRV` via
`.toReal`), side-information chain-rule decompositions, strict side-information gain, and the
conditional data processing inequality.

## Main declarations

- `PaperLib.InformationTheory.pmfKLDivBase2`, `PaperLib.InformationTheory.pmfKLDivBase2_def`,
  `PaperLib.InformationTheory.pmfKLDivBase2_self`,
  `PaperLib.InformationTheory.toReal_klDiv_pmf_eq_sum_log`,
  `PaperLib.InformationTheory.pmfKLDivBase2_eq_toReal_klDiv_div`,
  `PaperLib.InformationTheory.pmfKLDivBase2_nonneg`,
  `PaperLib.InformationTheory.pmfKLDivBase2_eq_zero_iff`.
- `PaperLib.InformationTheory.mutualInfoRVBase2`,
  `PaperLib.InformationTheory.mutualInfoRVBase2_eq_toReal_bitMutualInfoRV`,
  `PaperLib.InformationTheory.mutualInfoRVBase2_def`,
  `PaperLib.InformationTheory.mutualInfoRVBase2_nonneg`,
  `PaperLib.InformationTheory.mutualInfoRVBase2_comm`,
  `PaperLib.InformationTheory.condMutualInfoRVBase2`,
  `PaperLib.InformationTheory.condMutualInfoRVBase2_def`,
  `PaperLib.InformationTheory.condMutualInfoRVBase2_eq_div`,
  `PaperLib.InformationTheory.condMutualInfoRVBase2_nonneg`,
  `PaperLib.InformationTheory.condMutualInfoRVBase2_comm`.
- `PaperLib.InformationTheory.toReal_mutualInfoRV_prod_eq_add`,
  `PaperLib.InformationTheory.toReal_mutualInfoRV_prod_eq_add_swap`,
  `PaperLib.InformationTheory.mutualInfoRVBase2_prod_eq_add`,
  `PaperLib.InformationTheory.mutualInfoRVBase2_prod_eq_add_swap`,
  `PaperLib.InformationTheory.toReal_mutualInfoRV_lt_prod_of_pos`,
  `PaperLib.InformationTheory.mutualInfoRVBase2_lt_prod_of_pos`,
  `PaperLib.InformationTheory.toReal_mutualInfoRV_le_prod`,
  `PaperLib.InformationTheory.mutualInfoRVBase2_le_prod`,
  `PaperLib.InformationTheory.condMutualInfoRVReal_comp_le`,
  `PaperLib.InformationTheory.condMutualInfoRVBase2_comp_le`.

## References

* Philipp Mohr, Gerhard Bauch, *Memory-Assisted Quantized LDPC Decoding*, arXiv:2408.07437
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace PaperLib.InformationTheory

/-! ### Base-2 Kullback–Leibler divergence and conditional mutual information -/

section Base2DivergenceAndMutualInfo

variable {α Ω X Y Z : Type*}

/-- Base-2 Kullback–Leibler divergence
$D_{\mathrm{KL},2}(p \Vert q) = \sum_{a \in \alpha} p(a) \log_2(p(a) / q(a))$
between probability mass functions `p` and `q` on a finite type `α`. -/
@[expose]
def pmfKLDivBase2 [Fintype α] (p q : PMF α) : ℝ :=
  ∑ a : α, (p a).toReal * Real.logb 2 ((p a).toReal / (q a).toReal)

/-- Definitional unfolding of `pmfKLDivBase2`. -/
lemma pmfKLDivBase2_def [Fintype α] (p q : PMF α) :
    pmfKLDivBase2 p q = ∑ a : α, (p a).toReal * Real.logb 2 ((p a).toReal / (q a).toReal) := rfl

/-- The base-2 Kullback–Leibler divergence from any `PMF` to itself vanishes. -/
@[simp, grind =]
theorem pmfKLDivBase2_self [Fintype α] (p : PMF α) : pmfKLDivBase2 p p = 0 :=
  pmfKLDivBase2_def p p ▸
    Finset.sum_eq_zero fun a _ ↦ by by_cases ha : (p a).toReal = 0 <;> simp [ha]

private lemma pmf_absolutelyContinuous_of_support_subset [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : PMF α} (hsub : p.support ⊆ q.support) :
    p.toMeasure ≪ q.toMeasure :=
  Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ by
    rw [p.toMeasure_apply hs]
    have hind : ∀ a : α, s.indicator p a = 0 := fun a ↦ by
      by_cases ha : a ∈ s
      · have hq0 : q.toMeasure {a} = 0 := measure_mono_null (Set.singleton_subset_iff.2 ha) hqs
        rw [q.toMeasure_apply_singleton a (measurableSet_singleton a)] at hq0
        have hp0 : p a = 0 := by by_contra hne; exact hsub ((p.mem_support_iff a).2 hne) hq0
        simp [ha, hp0]
      · simp [ha]
    simp [hind]

/-- Finite-sum logarithmic formula for `(klDiv p.toMeasure q.toMeasure).toReal` when
`p.support ⊆ q.support`. -/
theorem toReal_klDiv_pmf_eq_sum_log [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : PMF α} (hsub : p.support ⊆ q.support) :
    (klDiv p.toMeasure q.toMeasure).toReal =
      ∑ a : α, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
  rw [toReal_klDiv_of_measure_eq (pmf_absolutelyContinuous_of_support_subset hsub) (by simp),
    integral_fintype (f := llr p.toMeasure q.toMeasure) (μ := p.toMeasure) Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [smul_eq_mul, measureReal_def,
    p.toMeasure_apply_singleton a (measurableSet_singleton a)]
  by_cases hpa : p a = 0
  · simp [hpa]
  · have hq_meas : q.toMeasure {a} ≠ 0 := by
      rw [q.toMeasure_apply_singleton a (measurableSet_singleton a)]
      exact hsub ((p.mem_support_iff a).2 hpa)
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ a hq_meas (measure_ne_top _ _),
      measureReal_def, measureReal_def, p.toMeasure_apply_singleton a (measurableSet_singleton a),
      q.toMeasure_apply_singleton a (measurableSet_singleton a)]

/-- Bridge between `pmfKLDivBase2 p q` and `(klDiv p.toMeasure q.toMeasure).toReal / Real.log 2`
whenever `p.support ⊆ q.support`. -/
theorem pmfKLDivBase2_eq_toReal_klDiv_div [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : PMF α} (hsub : p.support ⊆ q.support) :
    pmfKLDivBase2 p q = (klDiv p.toMeasure q.toMeasure).toReal / Real.log 2 := by
  rw [pmfKLDivBase2_def, toReal_klDiv_pmf_eq_sum_log hsub, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [Real.logb, mul_div_assoc]

/-- **Gibbs' inequality in base 2**: when `p.support ⊆ q.support`, `0 ≤ pmfKLDivBase2 p q`. -/
theorem pmfKLDivBase2_nonneg [Fintype α] {p q : PMF α} (hsub : p.support ⊆ q.support) :
    0 ≤ pmfKLDivBase2 p q := by
  let _ : MeasurableSpace α := ⊤; have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  rw [pmfKLDivBase2_eq_toReal_klDiv_div hsub]
  exact div_nonneg ENNReal.toReal_nonneg (Real.log_pos (by norm_num)).le

/-- **Positive definiteness of base-2 KL divergence**: when `p.support ⊆ q.support`,
`pmfKLDivBase2 p q = 0` if and only if `p = q`. -/
theorem pmfKLDivBase2_eq_zero_iff [Fintype α] {p q : PMF α} (hsub : p.support ⊆ q.support) :
    pmfKLDivBase2 p q = 0 ↔ p = q := by
  let _ : MeasurableSpace α := ⊤; have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hne_top : klDiv p.toMeasure q.toMeasure ≠ ∞ :=
    klDiv_ne_top (pmf_absolutelyContinuous_of_support_subset hsub) Integrable.of_finite
  rw [pmfKLDivBase2_eq_toReal_klDiv_div hsub, div_eq_zero_iff,
    or_iff_left (Real.log_pos (by norm_num)).ne', ENNReal.toReal_eq_zero_iff,
    or_iff_left hne_top, klDiv_eq_zero_iff, PMF.toMeasure_inj]

section MutualInfoBase2

variable [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- Base-2 mutual information $I_{P,2}(U; V) = I_{P,\mathrm{bits}}(U; V)_{\mathbb{R}}$ of two random
variables `U` and `V` under `P`. -/
@[expose]
def mutualInfoRVBase2 (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  (bitMutualInfoRV U V P).toReal

/-- Bridge between `mutualInfoRVBase2` and `(bitMutualInfoRV U V P).toReal`. -/
lemma mutualInfoRVBase2_eq_toReal_bitMutualInfoRV (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    mutualInfoRVBase2 U V P = (bitMutualInfoRV U V P).toReal := rfl

/-- Definitional unfolding of `mutualInfoRVBase2` in terms of `mutualInfoRV`. -/
lemma mutualInfoRVBase2_def (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    mutualInfoRVBase2 U V P = (mutualInfoRV U V P).toReal / Real.log 2 :=
  toReal_bitMutualInfoRV U V P

/-- Base-2 mutual information under the zero measure vanishes. -/
@[simp, grind =]
theorem mutualInfoRVBase2_zero (U : Ω → X) (V : Ω → Y) :
    mutualInfoRVBase2 U V (0 : Measure Ω) = 0 := by
  rw [mutualInfoRVBase2_eq_toReal_bitMutualInfoRV, bitMutualInfoRV_zero, ENNReal.toReal_zero]

/-- Base-2 mutual information of a constant random variable on the left vanishes. -/
@[simp]
theorem mutualInfoRVBase2_const_left [Finite X] [Finite Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (c : X) {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P] (hV : AEMeasurable V P) :
    mutualInfoRVBase2 (fun _ : Ω ↦ c) V P = 0 := by
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  rw [mutualInfoRVBase2_def, toReal_mutualInfoRV_eq_sub_condEntropyRVReal aemeasurable_const hV,
    shannonEntropyRVReal_const, condEntropyRVReal_const_left c hV, sub_zero, zero_div]

/-- Base-2 mutual information of a constant random variable on the right vanishes. -/
@[simp]
theorem mutualInfoRVBase2_const_right [Finite X] [Finite Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {U : Ω → X} (c : Y) {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) :
    mutualInfoRVBase2 U (fun _ : Ω ↦ c) P = 0 := by
  rw [mutualInfoRVBase2_def, mutualInfoRV_comm hU aemeasurable_const, ← mutualInfoRVBase2_def,
    mutualInfoRVBase2_const_left c hU]

/-- Base-2 mutual information is nonnegative. -/
theorem mutualInfoRVBase2_nonneg (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    0 ≤ mutualInfoRVBase2 U V P :=
  ENNReal.toReal_nonneg

/-- Base-2 mutual information is symmetric in its two random-variable arguments. -/
theorem mutualInfoRVBase2_comm {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRVBase2 U V P = mutualInfoRVBase2 V U P := by
  rw [mutualInfoRVBase2_eq_toReal_bitMutualInfoRV, mutualInfoRVBase2_eq_toReal_bitMutualInfoRV,
    bitMutualInfoRV_comm hU hV]

/-- Base-2 conditional mutual information
$I_{P,2}(U; V \mid W) = I_{P,\mathrm{bits}}(U; V \mid W)_{\mathbb{R}}$. -/
@[expose]
def condMutualInfoRVBase2 [Fintype Z]
    (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) : ℝ :=
  (bitCondMutualInfoRV U V W P).toReal

/-- Definitional unfolding of `condMutualInfoRVBase2`. -/
lemma condMutualInfoRVBase2_def [Fintype Z]
    (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) :
    condMutualInfoRVBase2 U V W P = (bitCondMutualInfoRV U V W P).toReal := rfl

/-- Bridge between `condMutualInfoRVBase2` and `condMutualInfoRVReal / Real.log 2`. -/
theorem condMutualInfoRVBase2_eq_div [MeasurableSpace Z] [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRVBase2 U V W P = condMutualInfoRVReal U V W P / Real.log 2 :=
  toReal_bitCondMutualInfoRV_eq_div hU hV hW

/-- Base-2 conditional mutual information under the zero measure vanishes. -/
@[simp, grind =]
theorem condMutualInfoRVBase2_zero [Fintype Z]
    (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    condMutualInfoRVBase2 U V W (0 : Measure Ω) = 0 := by
  rw [condMutualInfoRVBase2_def, bitCondMutualInfoRV_zero, ENNReal.toReal_zero]

section CondMutualInfoBase2Props

variable [MeasurableSpace Z] [Finite X] [Finite Y] [Fintype Z]

/-- Base-2 conditional mutual information with a constant first argument vanishes. -/
@[simp]
theorem condMutualInfoRVBase2_const_left [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] (c : X) {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRVBase2 (fun _ : Ω ↦ c) V W P = 0 := by
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  rw [condMutualInfoRVBase2_eq_div aemeasurable_const hV hW,
    condMutualInfoRVReal_eq_cond_sub aemeasurable_const hV hW,
    condEntropyRVReal_const_left c hW, condEntropyRVReal_const_left c (hV.prodMk hW),
    sub_zero, zero_div]

/-- Base-2 conditional mutual information with a constant second argument vanishes. -/
@[simp]
theorem condMutualInfoRVBase2_const_right [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] {U : Ω → X} (c : Y) {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hW : AEMeasurable W P) :
    condMutualInfoRVBase2 U (fun _ : Ω ↦ c) W P = 0 := by
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  rw [condMutualInfoRVBase2_eq_div hU aemeasurable_const hW,
    condMutualInfoRVReal_comm hU aemeasurable_const hW,
    ← condMutualInfoRVBase2_eq_div aemeasurable_const hU hW,
    condMutualInfoRVBase2_const_left c hU hW]

/-- Base-2 conditional mutual information is nonnegative. -/
theorem condMutualInfoRVBase2_nonneg [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) : 0 ≤ condMutualInfoRVBase2 U V W P := by
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  rw [condMutualInfoRVBase2_eq_div hU hV hW]
  exact div_nonneg (condMutualInfoRVReal_nonneg hU hV hW) (Real.log_pos (by norm_num)).le

/-- Base-2 conditional mutual information is symmetric in its first two random-variable
arguments. -/
theorem condMutualInfoRVBase2_comm [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRVBase2 U V W P = condMutualInfoRVBase2 V U W P := by
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  by_cases hfin : IsFiniteMeasure P
  · rw [condMutualInfoRVBase2_eq_div hU hV hW, condMutualInfoRVReal_comm hU hV hW,
      condMutualInfoRVBase2_eq_div hV hU hW]
  · rw [condMutualInfoRVBase2_def, condMutualInfoRVBase2_def,
      bitCondMutualInfoRV_comm_of_aemeasurable hU hV]

end CondMutualInfoBase2Props

end MutualInfoBase2

end Base2DivergenceAndMutualInfo

/-! ### Side-information chain rule, strict gain, and conditional data processing -/

section SideInformationAndDPI

variable {Ω X T S Y : Type*} [MeasurableSpace Ω]
  [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace T] [MeasurableSingletonClass T]
  [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Y] [MeasurableSingletonClass Y]

private lemma condEntropyRVReal_prod_comm [Fintype X] [Fintype T] [Fintype S]
    {U : Ω → X} {V : Ω → T} {W : Ω → S} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condEntropyRVReal U (fun ω ↦ (W ω, V ω)) P = condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P := by
  have hfn : (fun ω ↦ (W ω, V ω)) =
      (MeasurableEquiv.prodComm : T × S ≃ᵐ S × T) ∘ fun ω ↦ (V ω, W ω) := by
    ext ω <;> rfl
  rw [hfn]
  exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hU (hV.prodMk hW)

section FintypeSideInfo

variable [Fintype X] [Fintype T] [Fintype S]

/-- **Side-information chain rule for mutual information**:
$I_P(X; T, S)_{\mathbb{R}} = I_P(X; T)_{\mathbb{R}} + I_{P,\mathbb{R}}(X; S \mid T)$. -/
theorem toReal_mutualInfoRV_prod_eq_add {U : Ω → X} {V : Ω → T} {W : Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    (mutualInfoRV U (fun ω ↦ (V ω, W ω)) P).toReal =
      (mutualInfoRV U V P).toReal + condMutualInfoRVReal U W V P := by
  have hswap := condEntropyRVReal_prod_comm hU hV hW
  linarith [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU (hV.prodMk hW),
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV, condMutualInfoRVReal_eq_cond_sub hU hW hV]

/-- **Swapped side-information chain rule**:
$I_P(X; T, S)_{\mathbb{R}} = I_P(X; S)_{\mathbb{R}} + I_{P,\mathbb{R}}(X; T \mid S)$. -/
theorem toReal_mutualInfoRV_prod_eq_add_swap {U : Ω → X} {V : Ω → T} {W : Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    (mutualInfoRV U (fun ω ↦ (V ω, W ω)) P).toReal =
      (mutualInfoRV U W P).toReal + condMutualInfoRVReal U V W P := by
  have hswap := condEntropyRVReal_prod_comm hU hV hW
  linarith [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU (hV.prodMk hW),
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hW, condMutualInfoRVReal_eq_cond_sub hU hV hW]

/-- **Strict side-information gain**: if $0 < I_{P,\mathbb{R}}(X; S \mid T)$, then
$I_P(X; T)_{\mathbb{R}} < I_P(X; T, S)_{\mathbb{R}}$. -/
theorem toReal_mutualInfoRV_lt_prod_of_pos {U : Ω → X} {V : Ω → T} {W : Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) (hpos : 0 < condMutualInfoRVReal U W V P) :
    (mutualInfoRV U V P).toReal < (mutualInfoRV U (fun ω ↦ (V ω, W ω)) P).toReal := by
  linarith [toReal_mutualInfoRV_prod_eq_add hU hV hW]

end FintypeSideInfo

/-- **Base-2 side-information chain rule**:
$I_{P,2}(X; T, S) = I_{P,2}(X; T) + I_{P,2}(X; S \mid T)$. -/
theorem mutualInfoRVBase2_prod_eq_add [Finite X] [Fintype T] [Finite S]
    {U : Ω → X} {V : Ω → T} {W : Ω → S} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    mutualInfoRVBase2 U (fun ω ↦ (V ω, W ω)) P =
      mutualInfoRVBase2 U V P + condMutualInfoRVBase2 U W V P := by
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype S := Fintype.ofFinite S
  rw [mutualInfoRVBase2_def, mutualInfoRVBase2_def, condMutualInfoRVBase2_eq_div hU hW hV,
    toReal_mutualInfoRV_prod_eq_add hU hV hW, add_div]

/-- **Swapped base-2 side-information chain rule**:
$I_{P,2}(X; T, S) = I_{P,2}(X; S) + I_{P,2}(X; T \mid S)$. -/
theorem mutualInfoRVBase2_prod_eq_add_swap [Finite X] [Finite T] [Fintype S]
    {U : Ω → X} {V : Ω → T} {W : Ω → S} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    mutualInfoRVBase2 U (fun ω ↦ (V ω, W ω)) P =
      mutualInfoRVBase2 U W P + condMutualInfoRVBase2 U V W P := by
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype T := Fintype.ofFinite T
  rw [mutualInfoRVBase2_def, mutualInfoRVBase2_def, condMutualInfoRVBase2_eq_div hU hV hW,
    toReal_mutualInfoRV_prod_eq_add_swap hU hV hW, add_div]

/-- **Base-2 strict side-information gain**: if $0 < I_{P,2}(X; S \mid T)$, then
$I_{P,2}(X; T) < I_{P,2}(X; T, S)$. -/
theorem mutualInfoRVBase2_lt_prod_of_pos [Finite X] [Fintype T] [Finite S]
    {U : Ω → X} {V : Ω → T} {W : Ω → S} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P)
    (hpos : 0 < condMutualInfoRVBase2 U W V P) :
    mutualInfoRVBase2 U V P < mutualInfoRVBase2 U (fun ω ↦ (V ω, W ω)) P := by
  linarith [mutualInfoRVBase2_prod_eq_add hU hV hW]

/-- **Side-information monotonicity**: adding side information $S$ cannot decrease mutual
information about $X$: $I_P(X; T)_{\mathbb{R}} \le I_P(X; T, S)_{\mathbb{R}}$. -/
theorem toReal_mutualInfoRV_le_prod [Finite X] [Finite T] [Finite S]
    {U : Ω → X} {V : Ω → T} {W : Ω → S} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    (mutualInfoRV U V P).toReal ≤ (mutualInfoRV U (fun ω ↦ (V ω, W ω)) P).toReal := by
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype T := Fintype.ofFinite T
  let _ : Fintype S := Fintype.ofFinite S
  linarith [toReal_mutualInfoRV_prod_eq_add hU hV hW, condMutualInfoRVReal_nonneg hU hW hV]

/-- **Base-2 side-information monotonicity**: $I_{P,2}(X; T) \le I_{P,2}(X; T, S)$. -/
theorem mutualInfoRVBase2_le_prod [Finite X] [Finite T] [Finite S]
    {U : Ω → X} {V : Ω → T} {W : Ω → S} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    mutualInfoRVBase2 U V P ≤ mutualInfoRVBase2 U (fun ω ↦ (V ω, W ω)) P := by
  rw [mutualInfoRVBase2_def, mutualInfoRVBase2_def]
  exact div_le_div_of_nonneg_right (toReal_mutualInfoRV_le_prod hU hV hW)
    (Real.log_pos (by norm_num)).le

/-- **Conditional data processing inequality**: post-processing the second variable by any
measurable map $f : Y \to T$ cannot increase conditional mutual information given $S$:
$I_{P,\mathbb{R}}(X; f(Y) \mid S) \le I_{P,\mathbb{R}}(X; Y \mid S)$. -/
theorem condMutualInfoRVReal_comp_le [Fintype X] [Fintype Y] [Fintype T] [Fintype S]
    {U : Ω → X} {V : Ω → Y} {W : Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) {f : Y → T} (hf : Measurable f) :
    condMutualInfoRVReal U (f ∘ V) W P ≤ condMutualInfoRVReal U V W P := by
  rw [condMutualInfoRVReal_eq_cond_sub hU (hf.comp_aemeasurable hV) hW,
    condMutualInfoRVReal_eq_cond_sub hU hV hW]
  exact sub_le_sub_left (condEntropyRVReal_le_comp_right hU (hV.prodMk hW)
    (hf.prodMap measurable_id)) _

/-- **Base-2 conditional data processing inequality**:
$I_{P,2}(X; f(Y) \mid S) \le I_{P,2}(X; Y \mid S)$. -/
theorem condMutualInfoRVBase2_comp_le [Finite X] [Finite Y] [Finite T] [Fintype S]
    {U : Ω → X} {V : Ω → Y} {W : Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) {f : Y → T} (hf : Measurable f) :
    condMutualInfoRVBase2 U (f ∘ V) W P ≤ condMutualInfoRVBase2 U V W P := by
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  let _ : Fintype T := Fintype.ofFinite T
  rw [condMutualInfoRVBase2_eq_div hU (hf.comp_aemeasurable hV) hW,
    condMutualInfoRVBase2_eq_div hU hV hW]
  exact div_le_div_of_nonneg_right (condMutualInfoRVReal_comp_le hU hV hW hf)
    (Real.log_pos (by norm_num)).le

end SideInformationAndDPI

end PaperLib.InformationTheory
end
