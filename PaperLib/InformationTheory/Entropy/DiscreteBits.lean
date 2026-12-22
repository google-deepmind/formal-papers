module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Base-2 Discrete Random-Variable Entropy and Mutual Information

This module develops base-$2$ discrete Shannon entropy, conditional Shannon entropy, and
conditional mutual information (measured in bits) for finite-valued random variables defined on an
arbitrary sample space $\Omega$ equipped with a probability mass function `P : PMF Ω`. Defining
the functionals directly via pushforward `PMF`s avoids requiring a measurable-space structure on
$\Omega$ or the finite codomains, while measure-theoretic bridge theorems connect each functional
to the natural-logarithm measure-space API (`shannonEntropyRVReal`, `condEntropyRVReal`,
`condMutualInfoRVReal`) whenever measurable singleton spaces are present.

## Main declarations

- `pmfCondEntropyReal`, `condEntropyReal_toMeasure_eq_pmf`, `entropyRVBits`,
  `condEntropyRVBits`, `condMutualInfoRVBits`.
- `entropyRVBits_eq_shannonEntropyRVReal`, `condEntropyRVBits_eq_condEntropyRVReal`,
  `condMutualInfoRVBits_eq_condMutualInfoRVReal`.
- `entropyRVBits_nonneg`, `entropyRVBits_le_logb_card`, `condEntropyRVBits_nonneg`,
  `condMutualInfoRVBits_nonneg`.
- `entropyRVBits_prod_eq_right`, `entropyRVBits_prod_eq_left`, `condEntropyRVBits_prod_left`,
  `condMutualInfoRVBits_eq_cond_sub`, `condEntropyRVBits_prod_right_le`,
  `condEntropyRVBits_comp_self`, `condEntropyRVBits_le_comp_right`,
  `condEntropyRVBits_le_entropyRVBits`.
- `entropyRVBits_of_subsingleton`, `condEntropyRVBits_of_subsingleton_left`,
  `condEntropyRVBits_of_subsingleton_right`, `condMutualInfoRVBits_of_subsingleton_left`,
  `condMutualInfoRVBits_of_subsingleton_right`, `entropyRVBits_comp_equiv`,
  `condEntropyRVBits_comp_equiv_left`, `condEntropyRVBits_comp_equiv_right`,
  `condMutualInfoRVBits_comm`, `condMutualInfoRVBits_comp_equiv_left`,
  `condMutualInfoRVBits_comp_equiv_right`, `entropyRVBits_equiv`,
  `condEntropyRVBits_equiv_left`, `condEntropyRVBits_equiv_right`.
- `condMutualInfoRVBits_eq_zero_iff`, `condEntropyRVBits_eq_entropyRVBits_iff`,
  `entropyRVBits_eq_logb_card_iff`, `entropyRVBits_uniformFintype`,
  `entropyRVBits_uniformFintype_bool`, `condMutualInfoRVBits_uniformFintype_bool_xor`.

## References

* Jonathan Ponniah, *Compress-Forward Schemes for General Networks*, arXiv:2209.10017 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Conditional `PMF` entropy and base-2 random-variable functionals -/

section DefinitionsAndBridges

variable {Ω α β γ : Type*}

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private abbrev TopMeas (α : Type*) := α

private instance instMeasurableSpaceTopMeas (α : Type*) : MeasurableSpace (TopMeas α) := ⊤

private instance instMeasurableSingletonClassTopMeas (α : Type*) :
    MeasurableSingletonClass (TopMeas α) := ⟨fun _ ↦ trivial⟩

private abbrev toTopPMF (P : PMF Ω) : PMF (TopMeas Ω) := P

private abbrev toTopRV (U : Ω → α) : TopMeas Ω → TopMeas α := U

/-- Real-valued conditional Shannon entropy (in nats) of a joint `PMF` on `α × β`, conditioned on
the second coordinate. -/
def pmfCondEntropyReal [Fintype α] [Fintype β] (q : PMF (α × β)) : ℝ :=
  ∑ b : β, ∑ a : α, (q (a, b)).toReal * Real.log ((q.map Prod.snd b).toReal / (q (a, b)).toReal)

/-- Definitional unfolding of `pmfCondEntropyReal`. -/
lemma pmfCondEntropyReal_def [Fintype α] [Fintype β] (q : PMF (α × β)) :
    pmfCondEntropyReal q = ∑ b : β, ∑ a : α,
      (q (a, b)).toReal * Real.log ((q.map Prod.snd b).toReal / (q (a, b)).toReal) := by rfl

/-- Bridge between `condEntropyReal q.toMeasure` and `pmfCondEntropyReal q` on measurable
singleton spaces. -/
theorem condEntropyReal_toMeasure_eq_pmf [Fintype α] [Fintype β] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (q : PMF (α × β)) : condEntropyReal q.toMeasure = pmfCondEntropyReal q := by
  rw [condEntropyReal_def, pmfCondEntropyReal_def]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have hs : q.toMeasure.real {(a, b)} = (q (a, b)).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hm : q.toMeasure.snd.real {b} = (q.map Prod.snd b).toReal := by
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, Measure.real,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [hs, hm]

/-- The conditional Shannon entropy of a point-mass `PMF.pure z` vanishes. -/
@[simp] theorem pmfCondEntropyReal_pure [Fintype α] [Fintype β] (z : α × β) :
    pmfCondEntropyReal (PMF.pure z) = 0 := by
  let z' : TopMeas α × TopMeas β := z
  rw [show pmfCondEntropyReal (PMF.pure z) = pmfCondEntropyReal (PMF.pure z') from rfl,
    ← condEntropyReal_toMeasure_eq_pmf, PMF.toMeasure_pure, condEntropyReal_dirac]

/-- Nonnegativity of `pmfCondEntropyReal`. -/
theorem pmfCondEntropyReal_nonneg [Fintype α] [Fintype β] (q : PMF (α × β)) :
    0 ≤ pmfCondEntropyReal q := by
  let q' : PMF (TopMeas α × TopMeas β) := q
  rw [show pmfCondEntropyReal q = pmfCondEntropyReal q' from rfl,
    ← condEntropyReal_toMeasure_eq_pmf]
  exact condEntropyReal_nonneg q'.toMeasure

/-- Base-$2$ discrete Shannon entropy $H(U)$ (in bits) of a finite-valued random variable
`U : Ω → α` under a probability mass function `P : PMF Ω`. -/
def entropyRVBits [Fintype α] (P : PMF Ω) (U : Ω → α) : ℝ :=
  pmfShannonEntropyReal (P.map U) / Real.log 2

/-- Definitional unfolding of `entropyRVBits`. -/
lemma entropyRVBits_def [Fintype α] (P : PMF Ω) (U : Ω → α) :
    entropyRVBits P U = pmfShannonEntropyReal (P.map U) / Real.log 2 := by rfl

/-- Base-$2$ conditional Shannon entropy $H(U \mid V)$ (in bits) of finite-valued random variables
`U : Ω → α` and `V : Ω → β` under `P : PMF Ω`. -/
def condEntropyRVBits [Fintype α] [Fintype β] (P : PMF Ω) (U : Ω → α) (V : Ω → β) : ℝ :=
  pmfCondEntropyReal (P.map fun ω ↦ (U ω, V ω)) / Real.log 2

/-- Definitional unfolding of `condEntropyRVBits`. -/
lemma condEntropyRVBits_def [Fintype α] [Fintype β] (P : PMF Ω) (U : Ω → α) (V : Ω → β) :
    condEntropyRVBits P U V = pmfCondEntropyReal (P.map fun ω ↦ (U ω, V ω)) / Real.log 2 := by rfl

/-- Base-$2$ conditional mutual information $I(U; V \mid W)$ (in bits) of finite-valued random
variables `U : Ω → α`, `V : Ω → β`, and `W : Ω → γ` under `P : PMF Ω`. -/
def condMutualInfoRVBits [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω) (U : Ω → α) (V : Ω → β)
    (W : Ω → γ) : ℝ :=
  condEntropyRVBits P U W + condEntropyRVBits P V W -
    condEntropyRVBits P (fun ω ↦ (U ω, V ω)) W

/-- Definitional unfolding of `condMutualInfoRVBits`. -/
lemma condMutualInfoRVBits_def [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω) (U : Ω → α)
    (V : Ω → β) (W : Ω → γ) :
    condMutualInfoRVBits P U V W = condEntropyRVBits P U W + condEntropyRVBits P V W -
      condEntropyRVBits P (fun ω ↦ (U ω, V ω)) W := by rfl

/-- Measure-theoretic representation of `entropyRVBits P U` on measurable singleton spaces. -/
theorem entropyRVBits_eq_shannonEntropyRVReal [Fintype α] [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : PMF Ω) (U : Ω → α) (hU : Measurable U) :
    entropyRVBits P U = shannonEntropyRVReal U P.toMeasure / Real.log 2 := by
  rw [entropyRVBits_def, shannonEntropyRVReal_def, PMF.toMeasure_map _ _ hU,
    shannonEntropyReal_toMeasure]

/-- Measure-theoretic representation of `condEntropyRVBits P U V` on measurable singleton
spaces. -/
theorem condEntropyRVBits_eq_condEntropyRVReal [Fintype α] [Fintype β] [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (P : PMF Ω) (U : Ω → α) (V : Ω → β)
    (hU : Measurable U) (hV : Measurable V) :
    condEntropyRVBits P U V = condEntropyRVReal U V P.toMeasure / Real.log 2 := by
  rw [condEntropyRVBits_def, condEntropyRVReal_def, PMF.toMeasure_map _ _ (hU.prodMk hV),
    condEntropyReal_toMeasure_eq_pmf]

/-- Measure-theoretic representation of `condMutualInfoRVBits P U V W` on measurable singleton
spaces. -/
theorem condMutualInfoRVBits_eq_condMutualInfoRVReal [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (P : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ)
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    condMutualInfoRVBits P U V W = condMutualInfoRVReal U V W P.toMeasure / Real.log 2 := by
  rw [condMutualInfoRVBits_def, condMutualInfoRVReal_def,
    condEntropyRVBits_eq_condEntropyRVReal P U W hU hW,
    condEntropyRVBits_eq_condEntropyRVReal P V W hV hW,
    condEntropyRVBits_eq_condEntropyRVReal P (fun ω ↦ (U ω, V ω)) W (hU.prodMk hV) hW]
  ring

private lemma entropyRVBits_eq_top [Fintype α] (P : PMF Ω) (U : Ω → α) :
    entropyRVBits P U = shannonEntropyRVReal (toTopRV U) (toTopPMF P).toMeasure / Real.log 2 :=
  entropyRVBits_eq_shannonEntropyRVReal (toTopPMF P) (toTopRV U) measurable_from_top

private lemma condEntropyRVBits_eq_top [Fintype α] [Fintype β] (P : PMF Ω) (U : Ω → α)
    (V : Ω → β) :
    condEntropyRVBits P U V =
      condEntropyRVReal (toTopRV U) (toTopRV V) (toTopPMF P).toMeasure / Real.log 2 :=
  condEntropyRVBits_eq_condEntropyRVReal (toTopPMF P) (toTopRV U) (toTopRV V)
    measurable_from_top measurable_from_top

private lemma condMutualInfoRVBits_eq_top [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    condMutualInfoRVBits P U V W =
      condMutualInfoRVReal (toTopRV U) (toTopRV V) (toTopRV W) (toTopPMF P).toMeasure /
        Real.log 2 :=
  condMutualInfoRVBits_eq_condMutualInfoRVReal (toTopPMF P) (toTopRV U) (toTopRV V) (toTopRV W)
    measurable_from_top measurable_from_top measurable_from_top

/-- Nonnegativity of `entropyRVBits`. -/
theorem entropyRVBits_nonneg [Fintype α] (P : PMF Ω) (U : Ω → α) :
    0 ≤ entropyRVBits P U := by
  rw [entropyRVBits_def]
  exact div_nonneg (pmfShannonEntropyReal_nonneg _) log_two_pos.le

/-- Base-$2$ cardinality upper bound: $H(U) \le \log_2 \lvert \alpha \rvert$. -/
theorem entropyRVBits_le_logb_card [Fintype α] (P : PMF Ω) (U : Ω → α) :
    entropyRVBits P U ≤ Real.logb 2 (Fintype.card α) := by
  rw [entropyRVBits_def, Real.logb]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card (P.map U)) log_two_pos.le

/-- Nonnegativity of `condEntropyRVBits`. -/
theorem condEntropyRVBits_nonneg [Fintype α] [Fintype β] (P : PMF Ω) (U : Ω → α) (V : Ω → β) :
    0 ≤ condEntropyRVBits P U V := by
  rw [condEntropyRVBits_def]
  exact div_nonneg (pmfCondEntropyReal_nonneg _) log_two_pos.le

/-- Nonnegativity of `condMutualInfoRVBits`. -/
theorem condMutualInfoRVBits_nonneg [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    0 ≤ condMutualInfoRVBits P U V W := by
  rw [condMutualInfoRVBits_eq_top]
  exact div_nonneg
    (condMutualInfoRVReal_nonneg measurable_from_top.aemeasurable measurable_from_top.aemeasurable
      measurable_from_top.aemeasurable)
    log_two_pos.le

/-! ### Chain rules, conditioning monotonicity, and deterministic coarsening -/

/-- Binary chain rule in bits (conditioning on the second variable):
$H(U, V) = H(V) + H(U \mid V)$. -/
theorem entropyRVBits_prod_eq_right [Fintype α] [Fintype β] (P : PMF Ω) (U : Ω → α) (V : Ω → β) :
    entropyRVBits P (fun ω ↦ (U ω, V ω)) = entropyRVBits P V + condEntropyRVBits P U V := by
  let U' := toTopRV U; let V' := toTopRV V
  rw [show entropyRVBits P (fun ω ↦ (U ω, V ω)) =
        shannonEntropyRVReal (fun ω ↦ (U' ω, V' ω)) (toTopPMF P).toMeasure / Real.log 2 from
      entropyRVBits_eq_shannonEntropyRVReal (toTopPMF P) _ measurable_from_top,
    entropyRVBits_eq_top P V, condEntropyRVBits_eq_top P U V,
    shannonEntropyRVReal_prod_eq_right measurable_from_top.aemeasurable
      measurable_from_top.aemeasurable,
    add_div]

/-- Binary chain rule in bits (conditioning on the first variable):
$H(U, V) = H(U) + H(V \mid U)$. -/
theorem entropyRVBits_prod_eq_left [Fintype α] [Fintype β] (P : PMF Ω) (U : Ω → α) (V : Ω → β) :
    entropyRVBits P (fun ω ↦ (U ω, V ω)) = entropyRVBits P U + condEntropyRVBits P V U := by
  let U' := toTopRV U; let V' := toTopRV V
  rw [show entropyRVBits P (fun ω ↦ (U ω, V ω)) =
        shannonEntropyRVReal (fun ω ↦ (U' ω, V' ω)) (toTopPMF P).toMeasure / Real.log 2 from
      entropyRVBits_eq_shannonEntropyRVReal (toTopPMF P) _ measurable_from_top,
    entropyRVBits_eq_top P U, condEntropyRVBits_eq_top P V U,
    shannonEntropyRVReal_prod_eq_left measurable_from_top.aemeasurable
      measurable_from_top.aemeasurable,
    add_div]

/-- Conditional chain rule in bits: $H(U, V \mid W) = H(V \mid W) + H(U \mid V, W)$. -/
theorem condEntropyRVBits_prod_left [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    condEntropyRVBits P (fun ω ↦ (U ω, V ω)) W =
      condEntropyRVBits P V W + condEntropyRVBits P U (fun ω ↦ (V ω, W ω)) := by
  let U' := toTopRV U; let V' := toTopRV V; let W' := toTopRV W
  rw [show condEntropyRVBits P (fun ω ↦ (U ω, V ω)) W =
        condEntropyRVReal (fun ω ↦ (U' ω, V' ω)) W' (toTopPMF P).toMeasure / Real.log 2 from
      condEntropyRVBits_eq_condEntropyRVReal (toTopPMF P) _ W'
        measurable_from_top measurable_from_top,
    condEntropyRVBits_eq_top P V W,
    show condEntropyRVBits P U (fun ω ↦ (V ω, W ω)) =
        condEntropyRVReal U' (fun ω ↦ (V' ω, W' ω)) (toTopPMF P).toMeasure / Real.log 2 from
      condEntropyRVBits_eq_condEntropyRVReal (toTopPMF P) U' _
        measurable_from_top measurable_from_top,
    condEntropyRVReal_prod_left measurable_from_top.aemeasurable measurable_from_top.aemeasurable
      measurable_from_top.aemeasurable,
    add_div]

/-- Conditional mutual information identity in bits:
$I(U; V \mid W) = H(U \mid W) - H(U \mid V, W)$. -/
theorem condMutualInfoRVBits_eq_cond_sub [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    condMutualInfoRVBits P U V W =
      condEntropyRVBits P U W - condEntropyRVBits P U (fun ω ↦ (V ω, W ω)) := by
  rw [condMutualInfoRVBits_def, condEntropyRVBits_prod_left P U V W]; ring

/-- Conditioning reduces conditional entropy in bits: $H(U \mid V, W) \le H(U \mid W)$. -/
theorem condEntropyRVBits_prod_right_le [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    condEntropyRVBits P U (fun ω ↦ (V ω, W ω)) ≤ condEntropyRVBits P U W := by
  linarith [condMutualInfoRVBits_eq_cond_sub P U V W, condMutualInfoRVBits_nonneg P U V W]

/-- A deterministic function of the conditioning variable has zero conditional entropy in bits. -/
@[simp] theorem condEntropyRVBits_comp_self [Fintype α] [Fintype β] (P : PMF Ω) (g : β → α)
    (V : Ω → β) : condEntropyRVBits P (g ∘ V) V = 0 := by
  let g' : TopMeas β → TopMeas α := g
  rw [show condEntropyRVBits P (g ∘ V) V =
        condEntropyRVReal (g' ∘ toTopRV V) (toTopRV V) (toTopPMF P).toMeasure / Real.log 2 from
      condEntropyRVBits_eq_condEntropyRVReal (toTopPMF P) _ _
        measurable_from_top measurable_from_top,
    condEntropyRVReal_comp_self measurable_from_top measurable_from_top.aemeasurable, zero_div]

/-- Deterministic post-processing contracts unconditional entropy in bits:
$H(g \circ U) \le H(U)$. -/
theorem entropyRVBits_comp_le [Fintype α] [Fintype β] (P : PMF Ω) (g : α → β) (U : Ω → α) :
    entropyRVBits P (g ∘ U) ≤ entropyRVBits P U := by
  rw [entropyRVBits_def, entropyRVBits_def, ← PMF.map_comp]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_map_le (P.map U) g) log_two_pos.le

/-- Data processing / coarsening inequality on the conditioning variable in bits:
$H(U \mid V) \le H(U \mid g \circ V)$. -/
theorem condEntropyRVBits_le_comp_right [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (U : Ω → α) (V : Ω → β) (g : β → γ) :
    condEntropyRVBits P U V ≤ condEntropyRVBits P U (g ∘ V) := by
  let g' : TopMeas β → TopMeas γ := g
  rw [condEntropyRVBits_eq_top P U V,
    show condEntropyRVBits P U (g ∘ V) =
        condEntropyRVReal (toTopRV U) (g' ∘ toTopRV V) (toTopPMF P).toMeasure / Real.log 2 from
      condEntropyRVBits_eq_condEntropyRVReal (toTopPMF P) _ _
        measurable_from_top measurable_from_top]
  exact div_le_div_of_nonneg_right
    (condEntropyRVReal_le_comp_right measurable_from_top.aemeasurable
      measurable_from_top.aemeasurable measurable_from_top)
    log_two_pos.le

/-- Invariance of `entropyRVBits` under equivalences on the codomain. -/
theorem entropyRVBits_comp_equiv [Fintype α] [Fintype β] (P : PMF Ω) (e : α ≃ β) (U : Ω → α) :
    entropyRVBits P (e ∘ U) = entropyRVBits P U := by
  rw [entropyRVBits_def, entropyRVBits_def, ← PMF.map_comp,
    pmfShannonEntropyReal_map_of_injective (P.map U) e.injective]

/-- Invariance of `condEntropyRVBits` under equivalences on the first random variable. -/
theorem condEntropyRVBits_comp_equiv_left [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (e : α ≃ γ) (U : Ω → α) (V : Ω → β) :
    condEntropyRVBits P (e ∘ U) V = condEntropyRVBits P U V := by
  let me : TopMeas α ≃ᵐ TopMeas γ :=
    { toEquiv := e, measurable_toFun := measurable_from_top,
      measurable_invFun := measurable_from_top }
  rw [show condEntropyRVBits P (e ∘ U) V =
        condEntropyRVReal (me ∘ toTopRV U) (toTopRV V) (toTopPMF P).toMeasure / Real.log 2 from
      condEntropyRVBits_eq_condEntropyRVReal (toTopPMF P) _ _
        measurable_from_top measurable_from_top,
    condEntropyRVBits_eq_top P U V]
  exact congrArg (· / Real.log 2)
    (condEntropyRVReal_comp_equiv_left me measurable_from_top.aemeasurable
      measurable_from_top.aemeasurable)

/-- Invariance of `condEntropyRVBits` under equivalences on the conditioning random variable. -/
theorem condEntropyRVBits_comp_equiv_right [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (e : β ≃ γ) (U : Ω → α) (V : Ω → β) :
    condEntropyRVBits P U (e ∘ V) = condEntropyRVBits P U V := by
  let me : TopMeas β ≃ᵐ TopMeas γ :=
    { toEquiv := e, measurable_toFun := measurable_from_top,
      measurable_invFun := measurable_from_top }
  rw [show condEntropyRVBits P U (e ∘ V) =
        condEntropyRVReal (toTopRV U) (me ∘ toTopRV V) (toTopPMF P).toMeasure / Real.log 2 from
      condEntropyRVBits_eq_condEntropyRVReal (toTopPMF P) _ _
        measurable_from_top measurable_from_top,
    condEntropyRVBits_eq_top P U V]
  exact congrArg (· / Real.log 2)
    (condEntropyRVReal_comp_equiv_right me measurable_from_top.aemeasurable
      measurable_from_top.aemeasurable)

/-- Conditioning on a trivial `Unit`-valued random variable leaves `condEntropyRVBits` equal to
`entropyRVBits`. -/
theorem condEntropyRVBits_unit_right [Fintype α] (P : PMF Ω) (U : Ω → α) :
    condEntropyRVBits P U (fun _ : Ω ↦ ()) = entropyRVBits P U := by
  have h1 := entropyRVBits_prod_eq_right P U (fun _ : Ω ↦ ())
  have hu : entropyRVBits P (fun _ : Ω ↦ ()) = 0 := by
    rw [entropyRVBits_def, PMF.map_const P (), pmfShannonEntropyReal_pure, zero_div]
  have hp : entropyRVBits P (fun ω ↦ (U ω, ())) = entropyRVBits P U := by
    simpa [Function.comp_def] using entropyRVBits_comp_equiv P (Equiv.prodPUnit α).symm U
  linarith

/-- Conditioning never increases entropy in bits: $H(U \mid V) \le H(U)$. -/
theorem condEntropyRVBits_le_entropyRVBits [Fintype α] [Fintype β] (P : PMF Ω)
    (U : Ω → α) (V : Ω → β) :
    condEntropyRVBits P U V ≤ entropyRVBits P U := by
  calc condEntropyRVBits P U V
      ≤ condEntropyRVBits P U ((fun _ : β ↦ ()) ∘ V) :=
        condEntropyRVBits_le_comp_right P U V (fun _ : β ↦ ())
    _ = entropyRVBits P U := condEntropyRVBits_unit_right P U

/-- Subadditivity of joint entropy in bits: $H(U, V) \le H(U) + H(V)$. -/
theorem entropyRVBits_prod_le_add [Fintype α] [Fintype β] (P : PMF Ω) (U : Ω → α) (V : Ω → β) :
    entropyRVBits P (fun ω ↦ (U ω, V ω)) ≤ entropyRVBits P U + entropyRVBits P V := by
  linarith [entropyRVBits_prod_eq_right P U V, condEntropyRVBits_le_entropyRVBits P U V]

end DefinitionsAndBridges

/-! ### Subsingleton degeneracy, symmetry, and pointwise equivalence invariance -/

section SubsingletonAndEquiv

variable {Ω α β γ δ : Type*}

/-- Conditional entropy vanishes in bits when the target variable takes values in a
`Subsingleton`. -/
theorem condEntropyRVBits_of_subsingleton_left [Fintype α] [Fintype β] [Subsingleton α]
    (P : PMF Ω) (U : Ω → α) (V : Ω → β) :
    condEntropyRVBits P U V = 0 := by
  obtain ⟨ω₀, _⟩ := P.support_nonempty
  have hU : U = (fun _ : β ↦ U ω₀) ∘ V := funext fun _ ↦ Subsingleton.elim _ _
  rw [hU]
  exact condEntropyRVBits_comp_self P _ V

/-- Unconditional entropy vanishes in bits when the random variable takes values in a
`Subsingleton`. -/
theorem entropyRVBits_of_subsingleton [Fintype α] [Subsingleton α] (P : PMF Ω) (U : Ω → α) :
    entropyRVBits P U = 0 := by
  rw [← condEntropyRVBits_unit_right]
  exact condEntropyRVBits_of_subsingleton_left P U (fun _ : Ω ↦ ())

/-- Conditioning on a `Subsingleton`-valued random variable leaves `condEntropyRVBits` equal to
`entropyRVBits`. -/
theorem condEntropyRVBits_of_subsingleton_right [Fintype α] [Fintype β] [Subsingleton β]
    (P : PMF Ω) (U : Ω → α) (V : Ω → β) :
    condEntropyRVBits P U V = entropyRVBits P U := by
  obtain ⟨ω₀, _⟩ := P.support_nonempty
  have h1 := entropyRVBits_prod_eq_right P U V
  have hV : entropyRVBits P V = 0 := entropyRVBits_of_subsingleton P V
  let _ : Unique β := ⟨⟨V ω₀⟩, fun b ↦ Subsingleton.elim b (V ω₀)⟩
  have hprod : entropyRVBits P (fun ω ↦ (U ω, V ω)) = entropyRVBits P U := by
    have heq : U = Equiv.prodUnique α β ∘ fun ω ↦ (U ω, V ω) := funext fun _ ↦ rfl
    have hc := entropyRVBits_comp_equiv P (Equiv.prodUnique α β) (fun ω ↦ (U ω, V ω))
    rw [← heq] at hc
    exact hc.symm
  linarith

/-- Symmetry of `condMutualInfoRVBits` in its first two random-variable arguments. -/
theorem condMutualInfoRVBits_comm [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    condMutualInfoRVBits P U V W = condMutualInfoRVBits P V U W := by
  have hswap : condEntropyRVBits P (fun ω ↦ (V ω, U ω)) W =
      condEntropyRVBits P (fun ω ↦ (U ω, V ω)) W := by
    change condEntropyRVBits P (Equiv.prodComm α β ∘ fun ω ↦ (U ω, V ω)) W = _
    exact condEntropyRVBits_comp_equiv_left P (Equiv.prodComm α β) (fun ω ↦ (U ω, V ω)) W
  rw [condMutualInfoRVBits_def, condMutualInfoRVBits_def, hswap]
  ring

/-- Conditional mutual information vanishes when the first random variable takes values in a
`Subsingleton`. -/
theorem condMutualInfoRVBits_of_subsingleton_left [Fintype α] [Fintype β] [Fintype γ]
    [Subsingleton α] (P : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    condMutualInfoRVBits P U V W = 0 := by
  rw [condMutualInfoRVBits_eq_cond_sub, condEntropyRVBits_of_subsingleton_left,
    condEntropyRVBits_of_subsingleton_left, sub_self]

/-- Conditional mutual information vanishes when the second random variable takes values in a
`Subsingleton`. -/
theorem condMutualInfoRVBits_of_subsingleton_right [Fintype α] [Fintype β] [Fintype γ]
    [Subsingleton β] (P : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    condMutualInfoRVBits P U V W = 0 := by
  rw [condMutualInfoRVBits_comm, condMutualInfoRVBits_of_subsingleton_left]

/-- When the conditioning variable takes values in a `Subsingleton`, `condMutualInfoRVBits`
reduces to the unconditional mutual-information difference $H(U) + H(V) - H(U, V)$. -/
theorem condMutualInfoRVBits_of_subsingleton_cond [Fintype α] [Fintype β] [Fintype γ]
    [Subsingleton γ] (P : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    condMutualInfoRVBits P U V W =
      entropyRVBits P U + entropyRVBits P V - entropyRVBits P (fun ω ↦ (U ω, V ω)) := by
  rw [condMutualInfoRVBits_def, condEntropyRVBits_of_subsingleton_right,
    condEntropyRVBits_of_subsingleton_right, condEntropyRVBits_of_subsingleton_right]

/-- Invariance of `condMutualInfoRVBits` under equivalences on the first random variable. -/
theorem condMutualInfoRVBits_comp_equiv_left [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : PMF Ω) (e : α ≃ δ) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    condMutualInfoRVBits P (e ∘ U) V W = condMutualInfoRVBits P U V W := by
  rw [condMutualInfoRVBits_eq_cond_sub, condMutualInfoRVBits_eq_cond_sub,
    condEntropyRVBits_comp_equiv_left P e U W,
    condEntropyRVBits_comp_equiv_left P e U (fun ω ↦ (V ω, W ω))]

/-- Invariance of `condMutualInfoRVBits` under equivalences on the second random variable. -/
theorem condMutualInfoRVBits_comp_equiv_snd [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : PMF Ω) (e : β ≃ δ) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    condMutualInfoRVBits P U (e ∘ V) W = condMutualInfoRVBits P U V W := by
  rw [condMutualInfoRVBits_comm P U (e ∘ V) W, condMutualInfoRVBits_comp_equiv_left P e V U W,
    condMutualInfoRVBits_comm P V U W]

/-- Invariance of `condMutualInfoRVBits` under equivalences on the conditioning variable. -/
theorem condMutualInfoRVBits_comp_equiv_right [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : PMF Ω) (e : γ ≃ δ) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    condMutualInfoRVBits P U V (e ∘ W) = condMutualInfoRVBits P U V W := by
  rw [condMutualInfoRVBits_def, condMutualInfoRVBits_def,
    condEntropyRVBits_comp_equiv_right P e U W,
    condEntropyRVBits_comp_equiv_right P e V W,
    condEntropyRVBits_comp_equiv_right P e (fun ω ↦ (U ω, V ω)) W]

/-- Pointwise equivalence invariance for `entropyRVBits`. -/
lemma entropyRVBits_equiv [Fintype α] [Fintype β] (P : PMF Ω) (e : α ≃ β)
    (U : Ω → α) (U' : Ω → β) (h : ∀ ω, e (U ω) = U' ω) :
    entropyRVBits P U = entropyRVBits P U' := by
  have heq : U' = e ∘ U := funext fun ω ↦ (h ω).symm
  rw [heq]
  exact (entropyRVBits_comp_equiv P e U).symm

/-- Pointwise equivalence invariance for `condEntropyRVBits` in the first argument. -/
lemma condEntropyRVBits_equiv_left [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω) (e : α ≃ γ)
    (U : Ω → α) (U' : Ω → γ) (h : ∀ ω, e (U ω) = U' ω) (V : Ω → β) :
    condEntropyRVBits P U V = condEntropyRVBits P U' V := by
  have heq : U' = e ∘ U := funext fun ω ↦ (h ω).symm
  rw [heq]
  exact (condEntropyRVBits_comp_equiv_left P e U V).symm

/-- Pointwise equivalence invariance for `condEntropyRVBits` in the conditioning argument. -/
lemma condEntropyRVBits_equiv_right [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω) (e : β ≃ γ)
    (U : Ω → α) (V : Ω → β) (V' : Ω → γ) (h : ∀ ω, e (V ω) = V' ω) :
    condEntropyRVBits P U V = condEntropyRVBits P U V' := by
  have heq : V' = e ∘ V := funext fun ω ↦ (h ω).symm
  rw [heq]
  exact (condEntropyRVBits_comp_equiv_right P e U V).symm

end SubsingletonAndEquiv

/-! ### Factorization characterizations and uniform benchmarks -/

section FactorizationAndBenchmarks

variable {Ω α β γ : Type*}

private lemma toMeasure_real_preimage_singleton {Ω' α' : Type*} [MeasurableSpace Ω']
    [MeasurableSpace α'] [MeasurableSingletonClass α'] (P : PMF Ω') (f : Ω' → α')
    (hf : Measurable f) (a : α') :
    P.toMeasure.real (f ⁻¹' {a}) = (P.map f a).toReal := by
  rw [Measure.real, ← Measure.map_apply hf (measurableSet_singleton a),
    PMF.toMeasure_map f P hf, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]

/-- Characterization of vanishing `condMutualInfoRVBits` via conditional product factorization of
the pushforward `PMF`s: $I(U; V \mid W) = 0$ if and only if
$P_{U,V,W}(x, y, w)\, P_W(w) = P_{U,W}(x, w)\, P_{V,W}(y, w)$ for all $(x, y, w)$. -/
theorem condMutualInfoRVBits_eq_zero_iff [Fintype α] [Fintype β] [Fintype γ]
    (P : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    condMutualInfoRVBits P U V W = 0 ↔
      ∀ (x : α) (y : β) (w : γ),
        (P.map fun ω ↦ (U ω, V ω, W ω)) (x, y, w) * (P.map W) w =
          (P.map fun ω ↦ (U ω, W ω)) (x, w) * (P.map fun ω ↦ (V ω, W ω)) (y, w) := by
  let P' := toTopPMF P; let U' := toTopRV U; let V' := toTopRV V; let W' := toTopRV W
  rw [condMutualInfoRVBits_eq_top P U V W, div_eq_zero_iff, or_iff_left log_two_pos.ne',
    condMutualInfoRVReal_eq_zero_iff measurable_from_top.aemeasurable
      measurable_from_top.aemeasurable measurable_from_top.aemeasurable]
  refine forall₃_congr fun x y w ↦ ?_
  have h1 : P'.toMeasure.real (U' ⁻¹' {x} ∩ (V' ⁻¹' {y} ∩ W' ⁻¹' {w})) =
      ((P'.map fun ω ↦ (U' ω, V' ω, W' ω)) (x, y, w)).toReal := by
    rw [← toMeasure_real_preimage_singleton P' (fun ω ↦ (U' ω, V' ω, W' ω))
      measurable_from_top (x, y, w)]
    congr 1; ext ω; simp
  have h2 : P'.toMeasure.real (W' ⁻¹' {w}) = ((P'.map W') w).toReal :=
    toMeasure_real_preimage_singleton P' W' measurable_from_top w
  have h3 : P'.toMeasure.real (U' ⁻¹' {x} ∩ W' ⁻¹' {w}) =
      ((P'.map fun ω ↦ (U' ω, W' ω)) (x, w)).toReal := by
    rw [← toMeasure_real_preimage_singleton P' (fun ω ↦ (U' ω, W' ω))
      measurable_from_top (x, w)]
    congr 1; ext ω; simp
  have h4 : P'.toMeasure.real (V' ⁻¹' {y} ∩ W' ⁻¹' {w}) =
      ((P'.map fun ω ↦ (V' ω, W' ω)) (y, w)).toReal := by
    rw [← toMeasure_real_preimage_singleton P' (fun ω ↦ (V' ω, W' ω))
      measurable_from_top (y, w)]
    congr 1; ext ω; simp
  rw [h1, h2, h3, h4, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul,
    ENNReal.toReal_eq_toReal_iff'
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]

/-- Characterization of $H(U \mid V) = H(U)$ via product factorization of the pushforward `PMF`s:
$P_{U,V}(x, y) = P_U(x)\, P_V(y)$ for all $(x, y)$. -/
theorem condEntropyRVBits_eq_entropyRVBits_iff [Fintype α] [Fintype β]
    (P : PMF Ω) (U : Ω → α) (V : Ω → β) :
    condEntropyRVBits P U V = entropyRVBits P U ↔
      ∀ (x : α) (y : β), (P.map fun ω ↦ (U ω, V ω)) (x, y) = (P.map U) x * (P.map V) y := by
  classical
  have hmi : condMutualInfoRVBits P U V (fun _ : Ω ↦ ()) =
      entropyRVBits P U - condEntropyRVBits P U V := by
    rw [condMutualInfoRVBits_eq_cond_sub, condEntropyRVBits_unit_right]
    have heq : (fun ω ↦ (V ω, ())) = (Equiv.prodPUnit β).symm ∘ V := rfl
    rw [heq, condEntropyRVBits_comp_equiv_right]
  rw [eq_comm, ← sub_eq_zero, ← hmi, condMutualInfoRVBits_eq_zero_iff]
  have hunit : (P.map fun _ : Ω ↦ ()) () = 1 := by simp
  have hmapU : ∀ x : α, (P.map fun ω ↦ (U ω, ())) (x, ()) = (P.map U) x := fun x ↦ by
    rw [PMF.map_apply, PMF.map_apply]; exact tsum_congr fun _ ↦ by simp
  have hmapV : ∀ y : β, (P.map fun ω ↦ (V ω, ())) (y, ()) = (P.map V) y := fun y ↦ by
    rw [PMF.map_apply, PMF.map_apply]; exact tsum_congr fun _ ↦ by simp
  have hmapUV : ∀ (x : α) (y : β),
      (P.map fun ω ↦ (U ω, V ω, ())) (x, y, ()) = (P.map fun ω ↦ (U ω, V ω)) (x, y) :=
    fun x y ↦ by rw [PMF.map_apply, PMF.map_apply]; exact tsum_congr fun _ ↦ by simp
  simp only [hunit, mul_one, hmapU, hmapV, hmapUV]
  exact ⟨fun h x y ↦ h x y (), fun h x y _ ↦ h x y⟩

/-- Characterization of maximum base-$2$ entropy: $H(U) = \log_2 \lvert \alpha \rvert$ if and only
if the pushforward law `P.map U` is the uniform distribution `PMF.uniformFintype α`. -/
theorem entropyRVBits_eq_logb_card_iff [Fintype α] [Nonempty α] (P : PMF Ω) (U : Ω → α) :
    entropyRVBits P U = Real.logb 2 (Fintype.card α) ↔ P.map U = PMF.uniformFintype α := by
  rw [entropyRVBits_def, Real.logb, div_left_inj₀ log_two_pos.ne',
    pmfShannonEntropyReal_eq_log_card_iff]

/-- Under the uniform distribution on a finite nonempty sample space `Ω`, any bijection
`e : Ω ≃ α` has base-$2$ entropy $\log_2 \lvert \alpha \rvert$. -/
theorem entropyRVBits_uniformFintype [Fintype Ω] [Nonempty Ω] [Fintype α] (e : Ω ≃ α) :
    entropyRVBits (PMF.uniformFintype Ω) e = Real.logb 2 (Fintype.card α) := by
  have he : (e : Ω → α) = e ∘ id := rfl
  rw [he, entropyRVBits_comp_equiv, ← Fintype.card_congr e]
  exact (entropyRVBits_eq_logb_card_iff (PMF.uniformFintype Ω) id).mpr (PMF.map_id _)

/-- The identity random variable under `PMF.uniformFintype α` has base-$2$ entropy
$\log_2 \lvert \alpha \rvert$. -/
theorem entropyRVBits_uniformFintype_id [Fintype α] [Nonempty α] :
    entropyRVBits (PMF.uniformFintype α) id = Real.logb 2 (Fintype.card α) :=
  entropyRVBits_uniformFintype (Equiv.refl α)

/-- A uniformly distributed bit has base-$2$ entropy equal to $1$ bit. -/
theorem entropyRVBits_uniformFintype_bool :
    entropyRVBits (PMF.uniformFintype Bool) id = 1 := by
  rw [entropyRVBits_uniformFintype_id, Fintype.card_bool, Nat.cast_ofNat]
  exact Real.logb_self_eq_one (by norm_num)

/-- Synergy witness on `Bool × Bool`: two independent uniform bits `Prod.fst` and `Prod.snd`
acquire $1$ bit of conditional mutual information when conditioned on their parity
`bne p.1 p.2`. -/
theorem condMutualInfoRVBits_uniformFintype_bool_xor :
    condMutualInfoRVBits (PMF.uniformFintype (Bool × Bool))
      Prod.fst Prod.snd (fun p ↦ bne p.1 p.2) = 1 := by
  let P : PMF (Bool × Bool) := PMF.uniformFintype (Bool × Bool)
  let W : Bool × Bool → Bool := fun p ↦ bne p.1 p.2
  let e : Bool × Bool ≃ Bool × Bool :=
    { toFun := fun p ↦ (p.1, bne p.1 p.2)
      invFun := fun p ↦ (p.1, bne p.1 p.2)
      left_inv := fun ⟨b₁, b₂⟩ ↦ by cases b₁ <;> cases b₂ <;> rfl
      right_inv := fun ⟨b₁, b₂⟩ ↦ by cases b₁ <;> cases b₂ <;> rfl }
  have hdet : condEntropyRVBits P Prod.fst (fun p : Bool × Bool ↦ (p.2, W p)) = 0 := by
    have hfst : (Prod.fst : Bool × Bool → Bool) =
        (fun q : Bool × Bool ↦ bne q.1 q.2) ∘ fun p : Bool × Bool ↦ (p.2, W p) := by
      funext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> rfl
    rw [hfst]
    exact condEntropyRVBits_comp_self P _ _
  have hmapW : P.map W = PMF.uniformFintype Bool := by
    ext b
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]),
      Fintype.sum_prod_type]
    cases b <;> simp [P, W, PMF.uniformFintype_apply, ENNReal.toReal_inv] <;> norm_num
  have hHW : entropyRVBits P W = 1 := by
    rw [← entropyRVBits_uniformFintype_bool, entropyRVBits_def, entropyRVBits_def, hmapW,
      PMF.map_id]
  have hHe : entropyRVBits P e = 2 := by
    rw [entropyRVBits_uniformFintype e]
    have hcard : (Fintype.card (Bool × Bool) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hchain : entropyRVBits P e = entropyRVBits P W + condEntropyRVBits P Prod.fst W :=
    entropyRVBits_prod_eq_right P Prod.fst W
  rw [condMutualInfoRVBits_eq_cond_sub P Prod.fst Prod.snd W, hdet]
  linarith

end FactorizationAndBenchmarks

end InformationTheory
