module

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Base-2 Discrete Entropy, Mutual Information, and Boltzmann–Gibbs Canonical Ensembles

Base-2 (bit-unit) discrete Shannon entropy, conditional entropy, and mutual information on finite
alphabets, together with the discrete Boltzmann–Gibbs canonical ensemble, partition and
log-partition differential identities, the bit-entropy Legendre formula
$H_2(p_\beta) = \log_2 Z(\beta) - \beta \frac{d}{d\beta}\log_2 Z(\beta)$, and the discrete Gibbs
variational principle.

## Main declarations

- `InformationTheory.pmfShannonEntropyBitsReal`, `InformationTheory.shannonEntropyBitsReal`,
  `InformationTheory.shannonEntropyRVBitsReal`, `InformationTheory.condEntropyRVBitsReal`,
  `InformationTheory.mutualInfoRVBitsReal`: base-2 real-valued discrete entropy, conditional
  entropy, and mutual information measured in bits.
- `InformationTheory.pmfShannonEntropyBitsReal_nonneg`,
  `InformationTheory.pmfShannonEntropyBitsReal_le_logb_card`,
  `InformationTheory.pmfShannonEntropyBitsReal_uniformFintype`,
  `InformationTheory.pmfShannonEntropyBitsReal_eq_zero_iff`,
  `InformationTheory.shannonEntropyRVBitsReal_toMeasure`,
  `InformationTheory.shannonEntropyRVBitsReal_prod_eq_right`,
  `InformationTheory.shannonEntropyRVBitsReal_prod_eq_left`,
  `InformationTheory.condEntropyRVBitsReal_nonneg`,
  `InformationTheory.condEntropyRVBitsReal_le_shannonEntropyRVBitsReal`,
  `InformationTheory.condEntropyRVBitsReal_eq_zero_iff`,
  `InformationTheory.condEntropyRVBitsReal_le_comp_right`,
  `InformationTheory.toReal_mutualInfoRVBitsReal_eq_sub_condEntropyRVBitsReal`,
  `InformationTheory.toReal_mutualInfoRVBitsReal_eq_add_sub_joint`,
  `InformationTheory.mutualInfoRVBitsReal_comm`,
  `InformationTheory.mutualInfoRVBitsReal_nonneg`,
  `InformationTheory.mutualInfoRVBitsReal_le_min`,
  `InformationTheory.mutualInfoRVBitsReal_comp_right_le`: bit-unit nonnegativity, maximum entropy,
  chain rules, conditioning bounds, and data processing inequalities.
- `InformationTheory.partitionFn`, `InformationTheory.logPartitionFn`,
  `InformationTheory.boltzmannPMF`, `InformationTheory.partitionFn_pos`,
  `InformationTheory.boltzmannPMF_apply`, `InformationTheory.boltzmannPMF_toReal_apply`,
  `InformationTheory.boltzmannPMF_apply_pos`, `InformationTheory.boltzmannPMF_zero`,
  `InformationTheory.pmfShannonEntropyBitsReal_boltzmannPMF_pos`,
  `InformationTheory.hasDerivAt_partitionFn`, `InformationTheory.hasDerivAt_logPartitionFn`,
  `InformationTheory.pmfShannonEntropyBitsReal_boltzmannPMF_eq_sub_deriv`: discrete
  Boltzmann–Gibbs canonical ensemble and its differential entropy identity.
- `InformationTheory.pmfShannonEntropyReal_le_logPartitionFn_add_mul_energy`,
  `InformationTheory.pmfShannonEntropyReal_eq_logPartitionFn_add_mul_energy_iff`,
  `InformationTheory.exists_bool_boltzmannPMF_strict_entropy`: discrete Gibbs free-energy bound,
  unique canonical maximizer characterization, and non-degenerate two-state witness.

## References

* Vudtiwat Ngampruetikorn, David J. Schwab, *Random-Energy Secret Sharing via Extreme Synergy*,
  arXiv:2309.14047 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section BitsEntropyDefinitions

variable {α Ω X Y : Type*}

/-- Real-valued discrete Shannon entropy in bits
$H_2(p) = H_{\mathbb{R}}(p) / \log 2$ of a probability mass function $p$ on a finite type
$\alpha$. -/
@[expose] def pmfShannonEntropyBitsReal [Fintype α] (p : PMF α) : ℝ :=
  pmfShannonEntropyReal p / Real.log 2

/-- Definitional unfolding of `pmfShannonEntropyBitsReal`. -/
lemma pmfShannonEntropyBitsReal_def [Fintype α] (p : PMF α) :
    pmfShannonEntropyBitsReal p = pmfShannonEntropyReal p / Real.log 2 := rfl

/-- Real-valued discrete Shannon entropy in bits
$H_2(\mu) = H_{\mathbb{R}}(\mu) / \log 2$ of a measure $\mu$ on a finite measurable space
$\alpha$. -/
@[expose] def shannonEntropyBitsReal [Fintype α] [MeasurableSpace α] (μ : Measure α) : ℝ :=
  shannonEntropyReal μ / Real.log 2

/-- Definitional unfolding of `shannonEntropyBitsReal`. -/
lemma shannonEntropyBitsReal_def [Fintype α] [MeasurableSpace α] (μ : Measure α) :
    shannonEntropyBitsReal μ = shannonEntropyReal μ / Real.log 2 := rfl

/-- Real-valued discrete Shannon entropy in bits
$H_{P,2}(U) = H_{P,\mathbb{R}}(U) / \log 2$ of a random variable $U : \Omega \to X$ into a finite
measurable space $X$ under a measure $P$ on $\Omega$. -/
@[expose] def shannonEntropyRVBitsReal [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal U P / Real.log 2

/-- Definitional unfolding of `shannonEntropyRVBitsReal`. -/
lemma shannonEntropyRVBitsReal_def [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) :
    shannonEntropyRVBitsReal U P = shannonEntropyRVReal U P / Real.log 2 := rfl

/-- Conditional discrete Shannon entropy in bits
$H_{P,2}(U \mid V) = H_{P,\mathbb{R}}(U \mid V) / \log 2$ of $U : \Omega \to X$ given
$V : \Omega \to Y$ under a measure $P$ on $\Omega$. -/
@[expose] def condEntropyRVBitsReal [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  condEntropyRVReal U V P / Real.log 2

/-- Definitional unfolding of `condEntropyRVBitsReal`. -/
lemma condEntropyRVBitsReal_def [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    condEntropyRVBitsReal U V P = condEntropyRVReal U V P / Real.log 2 := rfl

/-- Real-valued mutual information in bits
$I_{P,2}(U; V) = (I_P(U; V))_{\mathbb{R}} / \log 2$ of $U : \Omega \to X$ and
$V : \Omega \to Y$ under a measure $P$ on $\Omega$. -/
@[expose] def mutualInfoRVBitsReal [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  (mutualInfoRV U V P).toReal / Real.log 2

/-- Definitional unfolding of `mutualInfoRVBitsReal`. -/
lemma mutualInfoRVBitsReal_def [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    mutualInfoRVBitsReal U V P = (mutualInfoRV U V P).toReal / Real.log 2 := rfl

end BitsEntropyDefinitions

section BitsEntropyProperties

variable {α Ω X Y Z : Type*}

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos one_lt_two

/-- Real-valued discrete Shannon entropy in bits of a `PMF` on a finite type is nonnegative. -/
theorem pmfShannonEntropyBitsReal_nonneg [Fintype α] (p : PMF α) :
    0 ≤ pmfShannonEntropyBitsReal p :=
  div_nonneg (pmfShannonEntropyReal_nonneg p) log_two_pos.le

/-- Real-valued discrete Shannon entropy in bits never exceeds $\log_2 |\alpha|$. -/
theorem pmfShannonEntropyBitsReal_le_logb_card [Fintype α] (p : PMF α) :
    pmfShannonEntropyBitsReal p ≤ Real.logb 2 (Fintype.card α) :=
  div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card p) log_two_pos.le

/-- The uniform distribution on a finite nonempty type $\alpha$ has entropy $\log_2 |\alpha|$
bits. -/
@[simp, grind =]
theorem pmfShannonEntropyBitsReal_uniformFintype [Fintype α] [Nonempty α] :
    pmfShannonEntropyBitsReal (PMF.uniformFintype α) = Real.logb 2 (Fintype.card α) := by
  rw [pmfShannonEntropyBitsReal_def, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl, Real.logb]

/-- Real-valued discrete Shannon entropy in bits of a point mass `PMF.pure a` vanishes. -/
@[simp, grind =]
theorem pmfShannonEntropyBitsReal_pure [Fintype α] (a : α) :
    pmfShannonEntropyBitsReal (PMF.pure a) = 0 := by
  simp [pmfShannonEntropyBitsReal_def]

/-- Real-valued discrete Shannon entropy in bits vanishes if and only if $p$ is a Dirac mass. -/
@[simp, grind =]
theorem pmfShannonEntropyBitsReal_eq_zero_iff [Fintype α] (p : PMF α) :
    pmfShannonEntropyBitsReal p = 0 ↔ ∃ a : α, p = PMF.pure a := by
  rw [pmfShannonEntropyBitsReal_def, div_eq_zero_iff, or_iff_left log_two_pos.ne',
    pmfShannonEntropyReal_eq_zero_iff]

/-- On a finite measurable singleton space, `shannonEntropyBitsReal p.toMeasure` agrees with
`pmfShannonEntropyBitsReal p`. -/
@[simp]
theorem shannonEntropyBitsReal_toMeasure [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) :
    shannonEntropyBitsReal p.toMeasure = pmfShannonEntropyBitsReal p := by
  rw [shannonEntropyBitsReal_def, pmfShannonEntropyBitsReal_def, shannonEntropyReal_toMeasure]

/-- Pushing `p.toMeasure` forward along `id` yields `pmfShannonEntropyBitsReal p`. -/
@[simp]
theorem shannonEntropyRVBitsReal_toMeasure [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) :
    shannonEntropyRVBitsReal id p.toMeasure = pmfShannonEntropyBitsReal p := by
  rw [shannonEntropyRVBitsReal_def, shannonEntropyRVReal_def, Measure.map_id,
    shannonEntropyReal_toMeasure, pmfShannonEntropyBitsReal_def]

/-- **Binary chain rule in bits** conditioning on the second variable. -/
theorem shannonEntropyRVBitsReal_prod_eq_right [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    shannonEntropyRVBitsReal (fun ω ↦ (U ω, V ω)) P =
      shannonEntropyRVBitsReal V P + condEntropyRVBitsReal U V P := by
  rw [shannonEntropyRVBitsReal_def, shannonEntropyRVBitsReal_def, condEntropyRVBitsReal_def,
    shannonEntropyRVReal_prod_eq_right hU hV, add_div]

/-- **Binary chain rule in bits** conditioning on the first variable. -/
theorem shannonEntropyRVBitsReal_prod_eq_left [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    shannonEntropyRVBitsReal (fun ω ↦ (U ω, V ω)) P =
      shannonEntropyRVBitsReal U P + condEntropyRVBitsReal V U P := by
  rw [shannonEntropyRVBitsReal_def, shannonEntropyRVBitsReal_def, condEntropyRVBitsReal_def,
    shannonEntropyRVReal_prod_eq_left hU hV, add_div]

/-- Conditional Shannon entropy in bits $H_{P,2}(U \mid V)$ is nonnegative. -/
theorem condEntropyRVBitsReal_nonneg [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ condEntropyRVBitsReal U V P :=
  div_nonneg (condEntropyRVReal_nonneg U V P) log_two_pos.le

/-- **Conditioning reduces entropy in bits**: $H_{P,2}(U \mid V) \le H_{P,2}(U)$. -/
theorem condEntropyRVBitsReal_le_shannonEntropyRVBitsReal [MeasurableSpace Ω] [Fintype X]
    [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVBitsReal U V P ≤ shannonEntropyRVBitsReal U P :=
  div_le_div_of_nonneg_right (condEntropyRVReal_le_shannonEntropyRVReal hU hV) log_two_pos.le

/-- **Deterministic vanishing of conditional entropy in bits**: $H_{P,2}(U \mid V) = 0$ if and
only if $U$ is a deterministic function of $V$ on every atom of $V_\# P$. -/
theorem condEntropyRVBitsReal_eq_zero_iff [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVBitsReal U V P = 0 ↔ ∀ y : Y, P.map V {y} ≠ 0 →
      ∃ x : X, P.map (fun ω ↦ (U ω, V ω)) {(x, y)} = P.map V {y} := by
  rw [condEntropyRVBitsReal_def, div_eq_zero_iff, or_iff_left log_two_pos.ne',
    condEntropyRVReal_eq_zero_iff hU hV]

/-- **Conditional data-processing inequality in bits**: applying a measurable function $h$ to the
conditioning variable cannot decrease conditional entropy. -/
theorem condEntropyRVBitsReal_le_comp_right [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [Fintype Z] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {h : Y → Z} (hh : Measurable h) :
    condEntropyRVBitsReal U V P ≤ condEntropyRVBitsReal U (h ∘ V) P :=
  div_le_div_of_nonneg_right (condEntropyRVReal_le_comp_right hU hV hh) log_two_pos.le

/-- **Entropy-reduction mutual information identity in bits**:
$I_{P,2}(U; V) = H_{P,2}(U) - H_{P,2}(U \mid V)$. -/
theorem toReal_mutualInfoRVBitsReal_eq_sub_condEntropyRVBitsReal [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRVBitsReal U V P = shannonEntropyRVBitsReal U P - condEntropyRVBitsReal U V P := by
  rw [mutualInfoRVBitsReal_def, shannonEntropyRVBitsReal_def, condEntropyRVBitsReal_def,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV, sub_div]

/-- **Joint-entropy mutual information identity in bits**:
$I_{P,2}(U; V) = H_{P,2}(U) + H_{P,2}(V) - H_{P,2}(U, V)$. -/
theorem toReal_mutualInfoRVBitsReal_eq_add_sub_joint [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRVBitsReal U V P =
      shannonEntropyRVBitsReal U P + shannonEntropyRVBitsReal V P -
        shannonEntropyRVBitsReal (fun ω ↦ (U ω, V ω)) P := by
  rw [mutualInfoRVBitsReal_def, shannonEntropyRVBitsReal_def, shannonEntropyRVBitsReal_def,
    shannonEntropyRVBitsReal_def, toReal_mutualInfoRV_eq_add_sub_joint hU hV, sub_div, add_div]

/-- Mutual information in bits is symmetric in its two random-variable arguments. -/
theorem mutualInfoRVBitsReal_comm [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRVBitsReal U V P = mutualInfoRVBitsReal V U P := by
  rw [mutualInfoRVBitsReal_def, mutualInfoRVBitsReal_def, mutualInfoRV_comm hU hV]

/-- Mutual information in bits is nonnegative. -/
theorem mutualInfoRVBitsReal_nonneg [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    0 ≤ mutualInfoRVBitsReal U V P :=
  div_nonneg ENNReal.toReal_nonneg log_two_pos.le

/-- Mutual information in bits never exceeds either marginal Shannon entropy in bits. -/
theorem mutualInfoRVBitsReal_le_min [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRVBitsReal U V P ≤
      min (shannonEntropyRVBitsReal U P) (shannonEntropyRVBitsReal V P) := by
  refine le_min ?_ ?_
  · linarith [toReal_mutualInfoRVBitsReal_eq_sub_condEntropyRVBitsReal hU hV,
      condEntropyRVBitsReal_nonneg U V P]
  · rw [mutualInfoRVBitsReal_comm hU hV]
    linarith [toReal_mutualInfoRVBitsReal_eq_sub_condEntropyRVBitsReal hV hU,
      condEntropyRVBitsReal_nonneg V U P]

/-- **Data-processing inequality in bits**: post-processing $V$ by a measurable map $h : Y \to Z$
cannot increase mutual information $I_{P,2}(U; V)$. -/
theorem mutualInfoRVBitsReal_comp_right_le [MeasurableSpace Ω] [Finite X] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {h : Y → Z} (hh : Measurable h) :
    mutualInfoRVBitsReal U (h ∘ V) P ≤ mutualInfoRVBitsReal U V P := by
  rw [mutualInfoRVBitsReal_def, mutualInfoRVBitsReal_def]
  have hle : mutualInfoRV U (h ∘ V) P ≤ mutualInfoRV U V P := by
    simpa only [Function.id_comp] using
      mutualInfoRV_comp_le (f := id) (g := h) hU hV measurable_id hh
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype U V P) hle) log_two_pos.le

end BitsEntropyProperties

section BoltzmannGibbsEnsemble

variable {α : Type*}

/-- Canonical partition function $Z(\beta) = \sum_{x \in \alpha} e^{-\beta E(x)}$ of an energy
observable $E : \alpha \to \mathbb{R}$ at inverse temperature $\beta \in \mathbb{R}$. -/
@[expose] def partitionFn [Fintype α] (E : α → ℝ) (β : ℝ) : ℝ :=
  ∑ x : α, Real.exp (-β * E x)

/-- Definitional unfolding of `partitionFn`. -/
lemma partitionFn_def [Fintype α] (E : α → ℝ) (β : ℝ) :
    partitionFn E β = ∑ x : α, Real.exp (-β * E x) := rfl

/-- On a nonempty finite state space $\alpha$, the partition function $Z(\beta)$ is strictly
positive. -/
theorem partitionFn_pos [Fintype α] [Nonempty α] (E : α → ℝ) (β : ℝ) :
    0 < partitionFn E β :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Log-partition function $\log Z(\beta)$ of an energy observable $E : \alpha \to \mathbb{R}$
at inverse temperature $\beta \in \mathbb{R}$. -/
@[expose] def logPartitionFn [Fintype α] (E : α → ℝ) (β : ℝ) : ℝ :=
  Real.log (partitionFn E β)

/-- Definitional unfolding of `logPartitionFn`. -/
lemma logPartitionFn_def [Fintype α] (E : α → ℝ) (β : ℝ) :
    logPartitionFn E β = Real.log (partitionFn E β) := rfl

/-- The discrete Boltzmann–Gibbs canonical ensemble $p_\beta(x) = e^{-\beta E(x)} / Z(\beta)$ on
a finite nonempty state space $\alpha$. -/
@[expose] def boltzmannPMF [Fintype α] [Nonempty α] (E : α → ℝ) (β : ℝ) : PMF α :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (Real.exp (-β * E x) / partitionFn E β)) (by
    have hnn : ∀ x : α, 0 ≤ Real.exp (-β * E x) / partitionFn E β := fun x ↦
      div_nonneg (Real.exp_nonneg _) (partitionFn_pos E β).le
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x, ← Finset.sum_div, ← partitionFn_def,
      div_self (partitionFn_pos E β).ne', ENNReal.ofReal_one])

/-- Definitional unfolding of `boltzmannPMF`. -/
lemma boltzmannPMF_def [Fintype α] [Nonempty α] (E : α → ℝ) (β : ℝ) :
    (boltzmannPMF E β : α → ℝ≥0∞) =
      fun x ↦ ENNReal.ofReal (Real.exp (-β * E x) / partitionFn E β) := rfl

/-- Pointwise extended-real mass $p_\beta(x)$ of `boltzmannPMF E β`. -/
@[simp, grind =]
theorem boltzmannPMF_apply [Fintype α] [Nonempty α] (E : α → ℝ) (β : ℝ) (x : α) :
    boltzmannPMF E β x = ENNReal.ofReal (Real.exp (-β * E x) / partitionFn E β) := rfl

/-- Pointwise real-valued probability $p_\beta(x) = e^{-\beta E(x)} / Z(\beta)$ of
`boltzmannPMF E β`. -/
theorem boltzmannPMF_toReal_apply [Fintype α] [Nonempty α] (E : α → ℝ) (β : ℝ) (x : α) :
    (boltzmannPMF E β x).toReal = Real.exp (-β * E x) / partitionFn E β := by
  rw [boltzmannPMF_apply, ENNReal.toReal_ofReal
    (div_nonneg (Real.exp_nonneg _) (partitionFn_pos E β).le)]

/-- Every state $x \in \alpha$ receives strictly positive probability under `boltzmannPMF E β`. -/
theorem boltzmannPMF_apply_pos [Fintype α] [Nonempty α] (E : α → ℝ) (β : ℝ) (x : α) :
    0 < boltzmannPMF E β x := by
  rw [boltzmannPMF_apply, ENNReal.ofReal_pos]
  exact div_pos (Real.exp_pos _) (partitionFn_pos E β)

/-- At infinite temperature $\beta = 0$, the Boltzmann–Gibbs ensemble reduces to the uniform
distribution on $\alpha$. -/
@[simp, grind =]
theorem boltzmannPMF_zero [Fintype α] [Nonempty α] (E : α → ℝ) :
    boltzmannPMF E 0 = PMF.uniformFintype α := by
  ext x
  rw [boltzmannPMF_apply, PMF.uniformFintype_apply, partitionFn_def]
  simp only [neg_zero, zero_mul, Real.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, one_div]
  rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]

/-- On a state space with at least two states, the Boltzmann–Gibbs canonical ensemble has strictly
positive Shannon entropy in bits at every inverse temperature $\beta \in \mathbb{R}$. -/
theorem pmfShannonEntropyBitsReal_boltzmannPMF_pos [Fintype α] [Nonempty α]
    (hcard : 2 ≤ Fintype.card α) (E : α → ℝ) (β : ℝ) :
    0 < pmfShannonEntropyBitsReal (boltzmannPMF E β) := by
  classical
  refine lt_of_le_of_ne (pmfShannonEntropyBitsReal_nonneg _) (Ne.symm fun h0 ↦ ?_)
  obtain ⟨a, ha⟩ := (pmfShannonEntropyBitsReal_eq_zero_iff _).1 h0
  obtain ⟨b, hba⟩ := Fintype.exists_ne_of_one_lt_card (by omega) a
  have hzero : boltzmannPMF E β b = 0 := by
    rw [ha, PMF.pure_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hba]
  exact (boltzmannPMF_apply_pos E β b).ne' hzero

/-- Derivative of the partition function $Z(\beta) = \sum_{x \in \alpha} e^{-\beta E(x)}$ with
respect to $\beta$: $Z'(\beta) = -\sum_{x \in \alpha} E(x) e^{-\beta E(x)}$. -/
theorem hasDerivAt_partitionFn [Fintype α] (E : α → ℝ) (β : ℝ) :
    HasDerivAt (partitionFn E) (-(∑ x : α, E x * Real.exp (-β * E x))) β := by
  have hterm : ∀ x ∈ (Finset.univ : Finset α),
      HasDerivAt (fun b : ℝ ↦ Real.exp (-b * E x))
        (-(E x * Real.exp (-β * E x))) β := fun x _ ↦ by
    have hlin : HasDerivAt (fun b : ℝ ↦ -b * E x) (-E x) β := by
      simpa using ((hasDerivAt_id β).neg.mul_const (E x))
    convert hlin.exp using 1
    ring
  have hsum := HasDerivAt.sum hterm
  convert hsum using 1
  · ext b
    simp [partitionFn_def]
  · simp [Finset.sum_neg_distrib]

/-- Derivative of the log-partition function $\log Z(\beta)$ with respect to $\beta$:
$(\log Z)'(\beta) = -\bigl(\sum_{x \in \alpha} E(x) e^{-\beta E(x)}\bigr) / Z(\beta)$. -/
theorem hasDerivAt_logPartitionFn [Fintype α] [Nonempty α] (E : α → ℝ) (β : ℝ) :
    HasDerivAt (logPartitionFn E)
      (-(∑ x : α, E x * Real.exp (-β * E x)) / partitionFn E β) β := by
  have hlog : HasDerivAt (fun b : ℝ ↦ Real.log (partitionFn E b))
      ((-(∑ x : α, E x * Real.exp (-β * E x))) / partitionFn E β) β :=
    (hasDerivAt_partitionFn E β).log (partitionFn_pos E β).ne'
  convert hlog using 1
  ext b
  exact logPartitionFn_def E b

/-- **Boltzmann–Gibbs bit-entropy Legendre identity**:
$H_2(p_\beta) = \log_2 Z(\beta) - \beta \frac{d}{d\beta} \log_2 Z(\beta)$. -/
theorem pmfShannonEntropyBitsReal_boltzmannPMF_eq_sub_deriv [Fintype α] [Nonempty α]
    (E : α → ℝ) (β : ℝ) :
    pmfShannonEntropyBitsReal (boltzmannPMF E β) =
      logPartitionFn E β / Real.log 2 -
        β * deriv (fun b ↦ logPartitionFn E b / Real.log 2) β := by
  have hZ_pos : 0 < partitionFn E β := partitionFn_pos E β
  have hderiv_bits : deriv (fun b ↦ logPartitionFn E b / Real.log 2) β =
      (-(∑ x : α, E x * Real.exp (-β * E x)) / partitionFn E β) / Real.log 2 :=
    ((hasDerivAt_logPartitionFn E β).div_const (Real.log 2)).deriv
  have hent_real : pmfShannonEntropyReal (boltzmannPMF E β) =
      logPartitionFn E β -
        β * (-(∑ x : α, E x * Real.exp (-β * E x)) / partitionFn E β) := by
    rw [pmfShannonEntropyReal_def]
    have hterm : ∀ x : α, Real.negMulLog ((boltzmannPMF E β x).toReal) =
        (Real.exp (-β * E x) / partitionFn E β) * (β * E x + logPartitionFn E β) := fun x ↦ by
      rw [boltzmannPMF_toReal_apply, Real.negMulLog, logPartitionFn_def,
        Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
      ring
    simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      ← partitionFn_def, div_self hZ_pos.ne', one_mul]
    have hE_sum : (∑ x : α, Real.exp (-β * E x) / partitionFn E β * (β * E x)) =
        β * ((∑ x : α, E x * Real.exp (-β * E x)) / partitionFn E β) := by
      rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hE_sum]
    ring
  rw [pmfShannonEntropyBitsReal_def, hent_real, hderiv_bits, sub_div, mul_div_assoc']
  ring

end BoltzmannGibbsEnsemble

section GibbsVariationalPrinciple

variable {α : Type*}

private lemma sum_neg_mul_log_boltzmannPMF_eq [Fintype α] [Nonempty α]
    (q : PMF α) (E : α → ℝ) (β : ℝ) :
    (∑ x : α, -(q x).toReal * Real.log ((boltzmannPMF E β x).toReal)) =
      logPartitionFn E β + β * ∑ x : α, (q x).toReal * E x := by
  have hZ_pos : 0 < partitionFn E β := partitionFn_pos E β
  have hterm : ∀ x : α, -(q x).toReal * Real.log ((boltzmannPMF E β x).toReal) =
      (q x).toReal * logPartitionFn E β + β * ((q x).toReal * E x) := fun x ↦ by
    rw [boltzmannPMF_toReal_apply, logPartitionFn_def,
      Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [PMF.sum_toReal_eq_one q, one_mul]

private lemma pmfCrossEntropy_boltzmannPMF_eq [Fintype α] [Nonempty α]
    (q : PMF α) (E : α → ℝ) (β : ℝ) :
    pmfCrossEntropy q (boltzmannPMF E β) =
      ENNReal.ofReal (logPartitionFn E β + β * ∑ x : α, (q x).toReal * E x) := by
  have hsub : q.support ⊆ (boltzmannPMF E β).support := fun x _ ↦
    ((boltzmannPMF E β).mem_support_iff x).2 (boltzmannPMF_apply_pos E β x).ne'
  rw [pmfCrossEntropy_fintype hsub, sum_neg_mul_log_boltzmannPMF_eq]

private lemma logPartitionFn_add_mul_energy_nonneg [Fintype α] [Nonempty α]
    (q : PMF α) (E : α → ℝ) (β : ℝ) :
    0 ≤ logPartitionFn E β + β * ∑ x : α, (q x).toReal * E x := by
  rw [← sum_neg_mul_log_boltzmannPMF_eq]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  have hp_pos : 0 < (boltzmannPMF E β x).toReal :=
    ENNReal.toReal_pos (boltzmannPMF_apply_pos E β x).ne' ((boltzmannPMF E β).apply_ne_top x)
  have hp_le1 : (boltzmannPMF E β x).toReal ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top ((boltzmannPMF E β).coe_le_one x)
  nlinarith [ENNReal.toReal_nonneg (a := q x), Real.log_nonpos hp_pos.le hp_le1]

/-- **Discrete Gibbs free-energy upper bound**: for any probability distribution $q$ on a finite
nonempty state space $\alpha$, $H_{\mathbb{R}}(q) \le \log Z(\beta) + \beta\,\mathbb{E}_q[E]$. -/
theorem pmfShannonEntropyReal_le_logPartitionFn_add_mul_energy [Fintype α] [Nonempty α]
    (q : PMF α) (E : α → ℝ) (β : ℝ) :
    pmfShannonEntropyReal q ≤ logPartitionFn E β + β * ∑ x : α, (q x).toReal * E x := by
  have hle : ENNReal.ofReal (pmfShannonEntropyReal q) ≤
      ENNReal.ofReal (logPartitionFn E β + β * ∑ x : α, (q x).toReal * E x) := by
    rw [← pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal q, ← pmfCrossEntropy_boltzmannPMF_eq]
    exact pmfShannonEntropy_le_pmfCrossEntropy q (boltzmannPMF E β)
  exact (ENNReal.ofReal_le_ofReal_iff (logPartitionFn_add_mul_energy_nonneg q E β)).1 hle

/-- **Discrete Gibbs maximum-entropy characterization**: equality
$H_{\mathbb{R}}(q) = \log Z(\beta) + \beta\,\mathbb{E}_q[E]$ holds if and only if
$q = \mathrm{boltzmannPMF}\,E\,\beta$. -/
theorem pmfShannonEntropyReal_eq_logPartitionFn_add_mul_energy_iff [Fintype α] [Nonempty α]
    (q : PMF α) (E : α → ℝ) (β : ℝ) :
    pmfShannonEntropyReal q = logPartitionFn E β + β * ∑ x : α, (q x).toReal * E x ↔
      q = boltzmannPMF E β := by
  have hq_fin : pmfShannonEntropy q ≠ ∞ :=
    pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal q ▸ ENNReal.ofReal_ne_top
  rw [← pmfCrossEntropy_eq_pmfShannonEntropy_iff hq_fin,
    pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal q, pmfCrossEntropy_boltzmannPMF_eq,
    eq_comm]
  exact (ENNReal.ofReal_eq_ofReal_iff (logPartitionFn_add_mul_energy_nonneg q E β)
    (pmfShannonEntropyReal_nonneg q)).symm

/-- Non-degenerate two-state witness on `Bool`: with energies $E(\mathrm{false}) = 0$ and
$E(\mathrm{true}) = 1$ at $\beta = 1$, the canonical Boltzmann–Gibbs distribution has bit-entropy
strictly between $0$ and $1$. -/
theorem exists_bool_boltzmannPMF_strict_entropy :
    ∃ (E : Bool → ℝ) (β : ℝ),
      0 < pmfShannonEntropyBitsReal (boltzmannPMF E β) ∧
      pmfShannonEntropyBitsReal (boltzmannPMF E β) < 1 := by
  let E : Bool → ℝ := fun b ↦ if b then 1 else 0
  refine ⟨E, 1, ?_, ?_⟩
  · exact pmfShannonEntropyBitsReal_boltzmannPMF_pos (by simp) E 1
  · refine lt_of_le_of_ne ?_ ?_
    · simpa [Real.logb_self_eq_one one_lt_two] using
        pmfShannonEntropyBitsReal_le_logb_card (boltzmannPMF E 1)
    · intro h1
      have hreal : pmfShannonEntropyReal (boltzmannPMF E 1) = Real.log (Fintype.card Bool) := by
        rw [pmfShannonEntropyBitsReal_def, div_eq_one_iff_eq log_two_pos.ne'] at h1
        simpa using h1
      have hunif : boltzmannPMF E 1 = PMF.uniformFintype Bool :=
        (pmfShannonEntropyReal_eq_log_card_iff (boltzmannPMF E 1)).1 hreal
      have hfalse : (boltzmannPMF E 1 false).toReal = (boltzmannPMF E 1 true).toReal := by
        rw [hunif]
        simp
      rw [boltzmannPMF_toReal_apply, boltzmannPMF_toReal_apply,
        div_eq_div_iff (partitionFn_pos E 1).ne' (partitionFn_pos E 1).ne'] at hfalse
      have hexp : Real.exp (-1 * E false) = Real.exp (-1 * E true) :=
        mul_right_cancel₀ (partitionFn_pos E 1).ne' hfalse
      have harg : -1 * E false = -1 * E true := Real.exp_injective hexp
      simp [E] at harg

end GibbsVariationalPrinciple

end InformationTheory

end
