module

public import PaperLib.InformationTheory.DifferentialPrivacy.Defs

import PaperLib.InformationTheory.DifferentialPrivacy.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max

/-!
# Pointwise Maximal Leakage for Finite Privacy Mechanisms

This module develops the foundational theory of Pointwise Maximal Leakage (PML) for finite
random variables and discrete Markov transition kernels `P : X → Y → ℝ`, providing:

- **Marginal output distribution and prior support**: `InformationTheory.outputMarginal`,
  `InformationTheory.minPriorProb`, and `InformationTheory.maxPMLLeakage`.
- **Simplified PML and operational guessing formulations**:
  `InformationTheory.pointwiseMaximalLeakage` ($\ell(X \to y)$), the randomized-function guessing
  supremum `InformationTheory.pmlRandFuncRatio`, the generalized gain-function guessing supremum
  `InformationTheory.pmlGainFuncRatio`, and proofs of their exact equivalence with $\ell(X \to y)$
  over finite alphabets (Saeidian et al., 2023, Theorem 1).
- **The $\varepsilon$-PML privacy guarantee and structural laws**: `InformationTheory.IsEpsPML`,
  the equivalent linear constraint characterization `InformationTheory.isEpsPML_iff_linear`,
  nonnegativity `InformationTheory.pointwiseMaximalLeakage_nonneg`, the universal prior-dependent
  upper bound `InformationTheory.pointwiseMaximalLeakage_le_max` and
  `InformationTheory.isEpsPML_max`, post-processing invariance
  `InformationTheory.IsEpsPML.compKernel`, and domination of $\varepsilon$-PML by
  $\varepsilon$-pure local differential privacy `InformationTheory.IsPureDP.isEpsPML`.

## Main declarations

- `InformationTheory.outputMarginal`, `InformationTheory.minPriorProb`,
  `InformationTheory.maxPMLLeakage`, `InformationTheory.pmlLikelihoodSup`,
  `InformationTheory.pointwiseMaximalLeakage`, `InformationTheory.IsEpsPML`
- `InformationTheory.pmlRandFuncRatio`, `InformationTheory.pmlGainFuncRatio`,
  `InformationTheory.pointwiseMaximalLeakage_eq_log_iSup_randFunc`,
  `InformationTheory.pointwiseMaximalLeakage_eq_log_iSup_gainFunc`
- `InformationTheory.pointwiseMaximalLeakage_nonneg`,
  `InformationTheory.pointwiseMaximalLeakage_le_max`,
  `InformationTheory.isEpsPML_iff_linear`, `InformationTheory.isEpsPML_max`,
  `InformationTheory.IsEpsPML.compKernel`, `InformationTheory.IsPureDP.isEpsPML`,
  `InformationTheory.exists_bool_isEpsPML_not_pureDP`,
  `InformationTheory.not_isEpsPML_identity_small`

## References

* Leonhard Grosse, Sara Saeidian, Tobias Oechtering, *Extremal Mechanisms for Pointwise Maximal
  Leakage*, arXiv:2310.07381 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace InformationTheory

open ProbabilityTheory Real

section Definitions

variable {X Y : Type*}

/-- Output marginal distribution $P_Y(y) = \sum_{x \in X} P_X(x)\, P(x, y)$ induced by a prior
distribution `pX : X → ℝ` and a transition kernel `P : X → Y → ℝ`. -/
@[expose]
def outputMarginal [Fintype X] (pX : X → ℝ) (P : X → Y → ℝ) (y : Y) : ℝ :=
  ∑ x : X, pX x * P x y

/-- Definitional unfolding of `outputMarginal`. -/
lemma outputMarginal_def [Fintype X] (pX : X → ℝ) (P : X → Y → ℝ) (y : Y) :
    outputMarginal pX P y = ∑ x : X, pX x * P x y :=
  rfl

/-- Coordinatewise evaluation of `outputMarginal`. -/
@[simp, grind =]
lemma outputMarginal_apply [Fintype X] (pX : X → ℝ) (P : X → Y → ℝ) (y : Y) :
    outputMarginal pX P y = ∑ x : X, pX x * P x y :=
  rfl

/-- Pointwise nonnegativity of `outputMarginal` when `pX` and `P` are nonnegative. -/
lemma outputMarginal_nonneg [Fintype X] {pX : X → ℝ} {P : X → Y → ℝ}
    (hpX : ∀ x, 0 ≤ pX x) (hP : ∀ x y, 0 ≤ P x y) (y : Y) :
    0 ≤ outputMarginal pX P y :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hpX x) (hP x y)

/-- `outputMarginal pX P` is a discrete probability distribution on `Y` whenever `pX` is a
probability distribution and `P` is a discrete Markov kernel. -/
lemma isProbDist_outputMarginal [Fintype X] [Fintype Y] {pX : X → ℝ} {P : X → Y → ℝ}
    (hpX : IsProbDist pX) (hP : IsDiscreteMarkovKernel P) :
    IsProbDist (outputMarginal pX P) := by
  refine ⟨outputMarginal_nonneg hpX.nonneg hP.nonneg, ?_⟩
  simp only [outputMarginal_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hP.sum_eq_one, mul_one, hpX.sum_eq_one]

/-- Minimum prior probability on the support `{x : X | 0 < pX x}` (totalized to `0` when the
support is empty). -/
noncomputable def minPriorProb [Fintype X] (pX : X → ℝ) : ℝ :=
  by classical exact
    if h : (Finset.univ.filter fun x : X ↦ 0 < pX x).Nonempty then
      (Finset.univ.filter fun x : X ↦ 0 < pX x).inf' h pX
    else 0

private lemma minPriorProb_eq_inf' [Fintype X] {pX : X → ℝ}
    (h : @Finset.Nonempty X
      (@Finset.filter X (fun x ↦ 0 < pX x) (fun _ ↦ Classical.propDecidable _) Finset.univ)) :
    minPriorProb pX =
      (@Finset.filter X (fun x ↦ 0 < pX x) (fun _ ↦ Classical.propDecidable _) Finset.univ).inf'
        h pX := by
  unfold minPriorProb
  simp only [eq_true h, ↓reduceDIte]

/-- `minPriorProb pX ≤ pX x` for every `x` with `0 < pX x`. -/
lemma minPriorProb_le [Fintype X] {pX : X → ℝ} {x : X} (hx : 0 < pX x) :
    minPriorProb pX ≤ pX x := by
  classical
  have hmem : x ∈ Finset.univ.filter fun z : X ↦ 0 < pX z :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  rw [minPriorProb_eq_inf' ⟨x, hmem⟩]
  exact Finset.inf'_le pX hmem

/-- For any probability distribution `pX`, `minPriorProb pX` is strictly positive. -/
lemma minPriorProb_pos [Fintype X] {pX : X → ℝ} (hpX : IsProbDist pX) :
    0 < minPriorProb pX := by
  classical
  obtain ⟨x₀, hx₀⟩ := hpX.exists_pos
  have hne : (Finset.univ.filter fun x : X ↦ 0 < pX x).Nonempty :=
    ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
  rw [minPriorProb_eq_inf' hne, Finset.lt_inf'_iff]
  intro x hx
  exact (Finset.mem_filter.mp hx).2

/-- There exists a support element `x` attaining `pX x = minPriorProb pX`. -/
lemma exists_eq_minPriorProb [Fintype X] {pX : X → ℝ} (hpX : IsProbDist pX) :
    ∃ x : X, 0 < pX x ∧ pX x = minPriorProb pX := by
  classical
  obtain ⟨x₀, hx₀⟩ := hpX.exists_pos
  have hne : (Finset.univ.filter fun x : X ↦ 0 < pX x).Nonempty :=
    ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
  obtain ⟨x, hx_mem, hx_eq⟩ := Finset.exists_mem_eq_inf' hne pX
  refine ⟨x, (Finset.mem_filter.mp hx_mem).2, ?_⟩
  rw [minPriorProb_eq_inf' hne, hx_eq]

/-- `minPriorProb pX ≤ 1` for every probability distribution `pX`. -/
lemma minPriorProb_le_one [Fintype X] {pX : X → ℝ} (hpX : IsProbDist pX) :
    minPriorProb pX ≤ 1 := by
  obtain ⟨x₀, hx₀⟩ := hpX.exists_pos
  exact (minPriorProb_le hx₀).trans (hpX.le_one x₀)

/-- Universal upper bound $\varepsilon_{\max}(P_X) = -\log(\min_{x \in \mathrm{supp}(P_X)} P_X(x))$
on pointwise maximal leakage for a finite prior distribution `pX`. -/
@[expose]
noncomputable def maxPMLLeakage [Fintype X] (pX : X → ℝ) : ℝ :=
  -Real.log (minPriorProb pX)

/-- Unfolding formula for `maxPMLLeakage`. -/
lemma maxPMLLeakage_def [Fintype X] (pX : X → ℝ) :
    maxPMLLeakage pX = -Real.log (minPriorProb pX) :=
  rfl

/-- `maxPMLLeakage pX ≥ 0` for every probability distribution `pX`. -/
lemma maxPMLLeakage_nonneg [Fintype X] {pX : X → ℝ} (hpX : IsProbDist pX) :
    0 ≤ maxPMLLeakage pX := by
  rw [maxPMLLeakage_def, neg_nonneg]
  exact Real.log_nonpos (minPriorProb_pos hpX).le (minPriorProb_le_one hpX)

/-- `Real.exp (maxPMLLeakage pX) = (minPriorProb pX)⁻¹`. -/
lemma exp_maxPMLLeakage [Fintype X] {pX : X → ℝ} (hpX : IsProbDist pX) :
    Real.exp (maxPMLLeakage pX) = (minPriorProb pX)⁻¹ := by
  rw [maxPMLLeakage_def, Real.exp_neg, Real.exp_log (minPriorProb_pos hpX)]

/-- Maximum value of $P(\cdot, y) / P_Y(y)$ over the positive support of `pX` (totalized to `1`
when $P_Y(y) \le 0$ or the support is empty). -/
noncomputable def pmlLikelihoodSup [Fintype X] (pX : X → ℝ) (P : X → Y → ℝ) (y : Y) : ℝ :=
  by classical exact
    if 0 < outputMarginal pX P y then
      if hs : (Finset.univ.filter fun x : X ↦ 0 < pX x).Nonempty then
        ((Finset.univ.filter fun x : X ↦ 0 < pX x).sup' hs fun x ↦ P x y) /
          outputMarginal pX P y
      else 1
    else 1

private lemma pmlLikelihoodSup_eq_sup'_div [Fintype X] {pX : X → ℝ} {P : X → Y → ℝ} {y : Y}
    (hy : 0 < outputMarginal pX P y)
    (hs : @Finset.Nonempty X
      (@Finset.filter X (fun x ↦ 0 < pX x) (fun _ ↦ Classical.propDecidable _) Finset.univ)) :
    pmlLikelihoodSup pX P y =
      ((@Finset.filter X (fun x ↦ 0 < pX x)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).sup' hs fun x ↦ P x y) /
        outputMarginal pX P y := by
  unfold pmlLikelihoodSup
  simp only [eq_true hy, ↓reduceIte, eq_true hs, ↓reduceDIte]

/-- Lower bound `P x y / outputMarginal pX P y ≤ pmlLikelihoodSup pX P y` for support `x`. -/
lemma div_le_pmlLikelihoodSup [Fintype X] {pX : X → ℝ} {P : X → Y → ℝ} {y : Y}
    (hy : 0 < outputMarginal pX P y) {x : X} (hx : 0 < pX x) :
    P x y / outputMarginal pX P y ≤ pmlLikelihoodSup pX P y := by
  classical
  have hxS : x ∈ Finset.univ.filter fun z : X ↦ 0 < pX z :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  rw [pmlLikelihoodSup_eq_sup'_div hy ⟨x, hxS⟩]
  exact div_le_div_of_nonneg_right (Finset.le_sup' (fun z ↦ P z y) hxS) hy.le

/-- Characterization of `pmlLikelihoodSup pX P y ≤ c` when `0 < outputMarginal pX P y`. -/
lemma pmlLikelihoodSup_le_iff [Fintype X] {pX : X → ℝ} {P : X → Y → ℝ} {y : Y}
    (hpX : IsProbDist pX) (hy : 0 < outputMarginal pX P y) {c : ℝ} :
    pmlLikelihoodSup pX P y ≤ c ↔ ∀ x : X, 0 < pX x → P x y / outputMarginal pX P y ≤ c := by
  classical
  obtain ⟨x₀, hx₀⟩ := hpX.exists_pos
  have hs : (Finset.univ.filter fun x : X ↦ 0 < pX x).Nonempty :=
    ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
  rw [pmlLikelihoodSup_eq_sup'_div hy hs, div_le_iff₀ hy]
  simp_rw [div_le_iff₀ hy]
  constructor
  · intro h x hx
    exact (Finset.le_sup' (fun z ↦ P z y)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)).trans h
  · intro h
    rw [Finset.sup'_le_iff]
    intro x hx
    exact h x (Finset.mem_filter.mp hx).2

/-- Attainment of `pmlLikelihoodSup pX P y` at some support element `x`. -/
lemma exists_eq_pmlLikelihoodSup [Fintype X] {pX : X → ℝ} {P : X → Y → ℝ} {y : Y}
    (hpX : IsProbDist pX) (hy : 0 < outputMarginal pX P y) :
    ∃ x : X, 0 < pX x ∧ pmlLikelihoodSup pX P y = P x y / outputMarginal pX P y := by
  classical
  obtain ⟨x₀, hx₀⟩ := hpX.exists_pos
  have hs : (Finset.univ.filter fun x : X ↦ 0 < pX x).Nonempty :=
    ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
  obtain ⟨x, hx_mem, hx_eq⟩ := Finset.exists_mem_eq_sup' hs fun z ↦ P z y
  refine ⟨x, (Finset.mem_filter.mp hx_mem).2, ?_⟩
  rw [pmlLikelihoodSup_eq_sup'_div hy hs, hx_eq]

/-- Pointwise maximal leakage $\ell(X \to y) = \log \max_{x \in \mathrm{supp}(P_X)}
\frac{P(x, y)}{P_Y(y)}$ from a private source with prior `pX` through kernel `P` to outcome `y`
(totalized to `0` when $P_Y(y) = 0$ or the support is empty). -/
@[expose]
noncomputable def pointwiseMaximalLeakage [Fintype X] (pX : X → ℝ) (P : X → Y → ℝ) (y : Y) : ℝ :=
  Real.log (pmlLikelihoodSup pX P y)

/-- Unfolding of `pointwiseMaximalLeakage` as `Real.log (pmlLikelihoodSup pX P y)`. -/
lemma pointwiseMaximalLeakage_def [Fintype X] (pX : X → ℝ) (P : X → Y → ℝ) (y : Y) :
    pointwiseMaximalLeakage pX P y = Real.log (pmlLikelihoodSup pX P y) :=
  rfl

/-- When `outputMarginal pX P y ≤ 0`, `pointwiseMaximalLeakage pX P y = 0`. -/
lemma pointwiseMaximalLeakage_eq_zero_of_marginal_nonpos [Fintype X] {pX : X → ℝ}
    {P : X → Y → ℝ} {y : Y} (hy : outputMarginal pX P y ≤ 0) :
    pointwiseMaximalLeakage pX P y = 0 := by
  classical
  rw [pointwiseMaximalLeakage_def, pmlLikelihoodSup,
    ite_eq_right (fun hlt ↦ absurd hlt (not_lt.mpr hy)), Real.log_one]

/-- A discrete mechanism `P : X → Y → ℝ` satisfies $\varepsilon$-pointwise maximal leakage
($\varepsilon$-PML) with respect to prior `pX` if $\ell(X \to y) \le \varepsilon$ almost surely
under the output marginal $P_Y$, i.e., for every $y$ with $P_Y(y) > 0$. -/
@[expose]
def IsEpsPML [Fintype X] (pX : X → ℝ) (P : X → Y → ℝ) (ε : ℝ) : Prop :=
  ∀ y : Y, 0 < outputMarginal pX P y → pointwiseMaximalLeakage pX P y ≤ ε

/-- Definitional unfolding of `IsEpsPML`. -/
lemma isEpsPML_def [Fintype X] (pX : X → ℝ) (P : X → Y → ℝ) (ε : ℝ) :
    IsEpsPML pX P ε = (∀ y : Y, 0 < outputMarginal pX P y → pointwiseMaximalLeakage pX P y ≤ ε) :=
  rfl

/-- Characterization of `IsEpsPML`. -/
lemma isEpsPML_iff [Fintype X] {pX : X → ℝ} {P : X → Y → ℝ} {ε : ℝ} :
    IsEpsPML pX P ε ↔
      ∀ y : Y, 0 < outputMarginal pX P y → pointwiseMaximalLeakage pX P y ≤ ε :=
  Iff.rfl

end Definitions

section BasicProperties

variable {X Y Z : Type*}

private lemma exists_pos_of_outputMarginal_pos [Fintype X] {pX : X → ℝ} {P : X → Y → ℝ}
    {y : Y} (hpX : ∀ x, 0 ≤ pX x) (hy : 0 < outputMarginal pX P y) :
    ∃ x : X, 0 < pX x ∧ 0 < P x y := by
  by_contra hnone
  push Not at hnone
  have hzero : outputMarginal pX P y ≤ 0 := by
    refine Finset.sum_nonpos fun x _ ↦ ?_
    by_cases hx : 0 < pX x
    · exact mul_nonpos_of_nonneg_of_nonpos hx.le (hnone x hx)
    · have hx0 : pX x = 0 := le_antisymm (not_lt.mp hx) (hpX x)
      simp [hx0]
  linarith

/-- Lower bound `1 ≤ pmlLikelihoodSup pX P y` when `0 < outputMarginal pX P y`. -/
lemma one_le_pmlLikelihoodSup [Fintype X] {pX : X → ℝ} {P : X → Y → ℝ} {y : Y}
    (hpX : IsProbDist pX) (hy : 0 < outputMarginal pX P y) :
    1 ≤ pmlLikelihoodSup pX P y := by
  classical
  obtain ⟨x_star, _, hx_star_eq⟩ := exists_eq_pmlLikelihoodSup hpX hy
  rw [hx_star_eq, one_le_div hy]
  set S := Finset.univ.filter fun x : X ↦ 0 < pX x
  have hsum_le : outputMarginal pX P y ≤ ∑ x ∈ S, pX x * P x_star y := by
    calc
      outputMarginal pX P y
          = ∑ x ∈ S, pX x * P x y := by
            rw [outputMarginal_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun x : X ↦ 0 < pX x) (fun x ↦ pX x * P x y)]
            have hrem : ∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ 0 < pX x), pX x * P x y = 0 := by
              refine Finset.sum_eq_zero fun x hx ↦ ?_
              have hx0 : pX x = 0 :=
                le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) (hpX.nonneg x)
              simp [hx0]
            rw [hrem, add_zero]
      _ ≤ ∑ x ∈ S, pX x * P x_star y := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            have hle : P x y / outputMarginal pX P y ≤ pmlLikelihoodSup pX P y :=
              div_le_pmlLikelihoodSup hy (Finset.mem_filter.mp hx).2
            rw [hx_star_eq, div_le_div_iff_of_pos_right hy] at hle
            exact mul_le_mul_of_nonneg_left hle (hpX.nonneg x)
  have hsumS : ∑ x ∈ S, pX x = 1 := by
    rw [← hpX.sum_eq_one, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : X ↦ 0 < pX x) pX]
    have hrem : ∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ 0 < pX x), pX x = 0 :=
      Finset.sum_eq_zero fun x hx ↦
        le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) (hpX.nonneg x)
    rw [hrem, add_zero]
  rw [← Finset.sum_mul, hsumS, one_mul] at hsum_le
  exact hsum_le

/-- Nonnegativity of pointwise maximal leakage: $0 \le \ell(X \to y)$ for any probability
distribution `pX` and output `y`. -/
theorem pointwiseMaximalLeakage_nonneg [Fintype X] {pX : X → ℝ} {P : X → Y → ℝ}
    (hpX : IsProbDist pX) (y : Y) :
    0 ≤ pointwiseMaximalLeakage pX P y := by
  by_cases hy : 0 < outputMarginal pX P y
  · rw [pointwiseMaximalLeakage_def]
    exact Real.log_nonneg (one_le_pmlLikelihoodSup hpX hy)
  · rw [pointwiseMaximalLeakage_eq_zero_of_marginal_nonpos (not_lt.mp hy)]

/-- Universal upper bound on pointwise maximal leakage:
$\ell(X \to y) \le \varepsilon_{\max}(P_X)$. -/
theorem pointwiseMaximalLeakage_le_max [Fintype X] {pX : X → ℝ} {P : X → Y → ℝ}
    (hpX : IsProbDist pX) (hP : ∀ x y, 0 ≤ P x y) (y : Y) :
    pointwiseMaximalLeakage pX P y ≤ maxPMLLeakage pX := by
  by_cases hy : 0 < outputMarginal pX P y
  · rw [pointwiseMaximalLeakage_def, maxPMLLeakage_def, ← Real.log_inv]
    have hsup_pos : 0 < pmlLikelihoodSup pX P y :=
      lt_of_lt_of_le zero_lt_one (one_le_pmlLikelihoodSup hpX hy)
    refine Real.log_le_log hsup_pos ?_
    rw [pmlLikelihoodSup_le_iff hpX hy]
    intro x hx
    rw [div_le_iff₀ hy, ← inv_mul_le_iff₀ (inv_pos.mpr (minPriorProb_pos hpX)), inv_inv]
    have hterm : minPriorProb pX * P x y ≤ pX x * P x y :=
      mul_le_mul_of_nonneg_right (minPriorProb_le hx) (hP x y)
    have hsingle : pX x * P x y ≤ outputMarginal pX P y := by
      rw [outputMarginal_apply]
      exact Finset.single_le_sum (fun z _ ↦ mul_nonneg (hpX.nonneg z) (hP z y))
        (Finset.mem_univ x)
    exact hterm.trans hsingle
  · rw [pointwiseMaximalLeakage_eq_zero_of_marginal_nonpos (not_lt.mp hy)]
    exact maxPMLLeakage_nonneg hpX

/-- Linear constraint characterization of $\varepsilon$-PML: when $0 \le \varepsilon$, `P`
satisfies $\varepsilon$-PML under `pX` if and only if $P(x, y) \le e^\varepsilon P_Y(y)$ for all
$x \in \mathrm{supp}(P_X)$ and all $y \in Y$. -/
theorem isEpsPML_iff_linear [Fintype X] {pX : X → ℝ} {P : X → Y → ℝ} {ε : ℝ}
    (hpX : ∀ x, 0 ≤ pX x) (hP : ∀ x y, 0 ≤ P x y) (hε : 0 ≤ ε) :
    IsEpsPML pX P ε ↔
      ∀ x : X, 0 < pX x → ∀ y : Y, P x y ≤ Real.exp ε * outputMarginal pX P y := by
  classical
  constructor
  · intro hPML x hx y
    by_cases hy : 0 < outputMarginal pX P y
    · have hle := hPML y hy
      rw [pointwiseMaximalLeakage_def] at hle
      have hsup_pos : 0 < pmlLikelihoodSup pX P y := by
        obtain ⟨x₁, hx₁p, hx₁P⟩ := exists_pos_of_outputMarginal_pos hpX hy
        exact lt_of_lt_of_le (div_pos hx₁P hy) (div_le_pmlLikelihoodSup hy hx₁p)
      have hexp := Real.exp_le_exp.mpr hle
      rw [Real.exp_log hsup_pos] at hexp
      have hdiv := (div_le_pmlLikelihoodSup hy hx).trans hexp
      rwa [div_le_iff₀ hy] at hdiv
    · have hy0 : outputMarginal pX P y = 0 :=
        le_antisymm (not_lt.mp hy) (outputMarginal_nonneg hpX hP y)
      have hprod0 : pX x * P x y = 0 := by
        have hle : pX x * P x y ≤ outputMarginal pX P y := by
          rw [outputMarginal_apply]
          exact Finset.single_le_sum (fun z _ ↦ mul_nonneg (hpX z) (hP z y)) (Finset.mem_univ x)
        exact le_antisymm (hle.trans hy0.le) (mul_nonneg (hpX x) (hP x y))
      rcases mul_eq_zero.mp hprod0 with hpx0 | hPxy0
      · exact False.elim (hx.ne' hpx0)
      · rw [hPxy0, hy0, mul_zero]
  · intro hlin y hy
    by_cases hs : (Finset.univ.filter fun x : X ↦ 0 < pX x).Nonempty
    · obtain ⟨x₁, hx₁p, hx₁P⟩ := exists_pos_of_outputMarginal_pos hpX hy
      have hsup_pos : 0 < pmlLikelihoodSup pX P y :=
        lt_of_lt_of_le (div_pos hx₁P hy) (div_le_pmlLikelihoodSup hy hx₁p)
      rw [pointwiseMaximalLeakage_def, Real.log_le_iff_le_exp hsup_pos,
        pmlLikelihoodSup_eq_sup'_div hy hs, div_le_iff₀ hy, Finset.sup'_le_iff]
      intro x hx
      exact hlin x (Finset.mem_filter.mp hx).2 y
    · rw [pointwiseMaximalLeakage_def, pmlLikelihoodSup]
      simp only [eq_true hy, ↓reduceIte, eq_false hs, ↓reduceDIte, Real.log_one]
      exact hε

/-- Every discrete Markov kernel satisfies $\varepsilon_{\max}(P_X)$-PML. -/
theorem isEpsPML_max [Fintype X] {pX : X → ℝ} {P : X → Y → ℝ}
    (hpX : IsProbDist pX) (hP : ∀ x y, 0 ≤ P x y) :
    IsEpsPML pX P (maxPMLLeakage pX) :=
  fun y _ ↦ pointwiseMaximalLeakage_le_max hpX hP y

/-- Monotonicity of `IsEpsPML` in the privacy budget `ε`. -/
lemma IsEpsPML.mono [Fintype X] {pX : X → ℝ} {P : X → Y → ℝ} {ε₁ ε₂ : ℝ}
    (h : IsEpsPML pX P ε₁) (hε : ε₁ ≤ ε₂) : IsEpsPML pX P ε₂ :=
  fun y hy ↦ (h y hy).trans hε

/-- Data-processing / post-processing inequality for $\varepsilon$-PML: applying a discrete Markov
kernel `W : Y → Z → ℝ` to the output of an $\varepsilon$-PML mechanism `P : X → Y → ℝ` preserves
$\varepsilon$-PML (for $0 \le \varepsilon$). -/
theorem IsEpsPML.compKernel [Fintype X] [Fintype Y] {pX : X → ℝ} {P : X → Y → ℝ}
    {W : Y → Z → ℝ} {ε : ℝ} (hpX : ∀ x, 0 ≤ pX x) (hP : ∀ x y, 0 ≤ P x y)
    (hW : ∀ y z, 0 ≤ W y z) (hε : 0 ≤ ε) (hPML : IsEpsPML pX P ε) :
    IsEpsPML pX (InformationTheory.compKernel P W) ε := by
  have hcomp_nn : ∀ x z, 0 ≤ InformationTheory.compKernel P W x z := by
    intro x z
    rw [compKernel_apply]
    exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (hP x y) (hW y z)
  rw [isEpsPML_iff_linear hpX hcomp_nn hε]
  have hlin := (isEpsPML_iff_linear hpX hP hε).mp hPML
  intro x hx z
  have hm_eq : outputMarginal pX (InformationTheory.compKernel P W) z =
      ∑ y : Y, outputMarginal pX P y * W y z := by
    simp only [outputMarginal_apply, compKernel_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
    ring
  rw [compKernel_apply, hm_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  calc
    P x y * W y z ≤ (Real.exp ε * outputMarginal pX P y) * W y z :=
      mul_le_mul_of_nonneg_right (hlin x hx y) (hW y z)
    _ = Real.exp ε * (outputMarginal pX P y * W y z) := by ring

/-- Pure local differential privacy implies $\varepsilon$-PML for every prior distribution `pX`:
if `P` is $\varepsilon$-pure DP with respect to all pairs `(· ≠ ·)`, then `P` satisfies
$\varepsilon$-PML under every prior `pX`. -/
theorem IsPureDP.isEpsPML [Fintype X] {pX : X → ℝ} {P : X → Y → ℝ} {ε : ℝ}
    (hpX : IsProbDist pX) (hP : ∀ x y, 0 ≤ P x y) (hε : 0 ≤ ε)
    (hDP : IsPureDP (fun x x' : X ↦ x ≠ x') P ε) :
    IsEpsPML pX P ε := by
  rw [isEpsPML_iff_linear hpX.nonneg hP hε]
  rw [isPureDP_iff_pointwise] at hDP
  intro x _ y
  have hle : ∀ x' : X, P x y ≤ Real.exp ε * P x' y := by
    intro x'
    by_cases hne : x = x'
    · subst hne
      exact le_mul_of_one_le_left (hP x y) (Real.one_le_exp hε)
    · exact hDP hne y
  calc
    P x y = ∑ x' : X, pX x' * P x y := by rw [← Finset.sum_mul, hpX.sum_eq_one, one_mul]
    _ ≤ ∑ x' : X, pX x' * (Real.exp ε * P x' y) :=
      Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_left (hle x') (hpX.nonneg x')
    _ = Real.exp ε * outputMarginal pX P y := by
      rw [outputMarginal_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x' _ ↦ by ring

end BasicProperties

section OperationalEquivalence

variable {X Y : Type*}

/-- Guessing-probability ratio for the randomized-function threat model: for a finite attribute
alphabet `U` and transition kernel `K : X → U → ℝ`, the ratio of the maximum posterior guessing
probability given `Y = y` to the maximum prior guessing probability $\max_u P_U(u)$. -/
@[expose]
noncomputable def pmlRandFuncRatio [Fintype X] {U : Type*} [Fintype U] [Nonempty U]
    (pX : X → ℝ) (P : X → Y → ℝ) (y : Y) (K : X → U → ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun u : U ↦
    (∑ x : X, pX x * P x y * K x u) / outputMarginal pX P y) /
  (Finset.univ.sup' Finset.univ_nonempty fun u : U ↦ ∑ x : X, pX x * K x u)

/-- Expected-gain ratio for the generalized gain-function threat model: for a finite guess set `G`
and nonnegative gain `g : X → G → ℝ`, the ratio of the maximum posterior expected gain given
`Y = y` to the maximum prior expected gain. -/
@[expose]
noncomputable def pmlGainFuncRatio [Fintype X] {G : Type*} [Fintype G] [Nonempty G]
    (pX : X → ℝ) (P : X → Y → ℝ) (y : Y) (g : X → G → ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun xhat : G ↦
    (∑ x : X, pX x * P x y * g x xhat) / outputMarginal pX P y) /
  (Finset.univ.sup' Finset.univ_nonempty fun xhat : G ↦ ∑ x : X, pX x * g x xhat)

/-- Definitional unfolding of `pmlRandFuncRatio`. -/
lemma pmlRandFuncRatio_def [Fintype X] {U : Type*} [Fintype U] [Nonempty U]
    (pX : X → ℝ) (P : X → Y → ℝ) (y : Y) (K : X → U → ℝ) :
    pmlRandFuncRatio pX P y K =
      (Finset.univ.sup' Finset.univ_nonempty fun u : U ↦
        (∑ x : X, pX x * P x y * K x u) / outputMarginal pX P y) /
      (Finset.univ.sup' Finset.univ_nonempty fun u : U ↦ ∑ x : X, pX x * K x u) :=
  rfl

/-- Definitional unfolding of `pmlGainFuncRatio`. -/
lemma pmlGainFuncRatio_def [Fintype X] {G : Type*} [Fintype G] [Nonempty G]
    (pX : X → ℝ) (P : X → Y → ℝ) (y : Y) (g : X → G → ℝ) :
    pmlGainFuncRatio pX P y g =
      (Finset.univ.sup' Finset.univ_nonempty fun xhat : G ↦
        (∑ x : X, pX x * P x y * g x xhat) / outputMarginal pX P y) /
      (Finset.univ.sup' Finset.univ_nonempty fun xhat : G ↦ ∑ x : X, pX x * g x xhat) :=
  rfl

/-- Upper bound for `pmlGainFuncRatio` by `pmlLikelihoodSup pX P y`. -/
lemma pmlGainFuncRatio_le [Fintype X] {G : Type*} [Fintype G] [Nonempty G]
    {pX : X → ℝ} {P : X → Y → ℝ} {y : Y} (hpX : IsProbDist pX) (hP : ∀ x y, 0 ≤ P x y)
    (hy : 0 < outputMarginal pX P y) {g : X → G → ℝ} (hg : ∀ x xhat, 0 ≤ g x xhat)
    (hg_pos : ∃ xhat : G, 0 < ∑ x : X, pX x * g x xhat) :
    pmlGainFuncRatio pX P y g ≤ pmlLikelihoodSup pX P y := by
  classical
  obtain ⟨x₀, hx₀⟩ := hpX.exists_pos
  have hs : (Finset.univ.filter fun x : X ↦ 0 < pX x).Nonempty :=
    ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
  rw [pmlLikelihoodSup_eq_sup'_div hy hs]
  set S := Finset.univ.filter fun x : X ↦ 0 < pX x
  set M := (S.sup' hs fun x ↦ P x y) / outputMarginal pX P y
  have hsup_nn : 0 ≤ S.sup' hs fun z ↦ P z y :=
    le_trans (hP x₀ y) (Finset.le_sup' (fun z ↦ P z y)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩))
  obtain ⟨xh₀, hxh₀⟩ := hg_pos
  have hden_pos : 0 < Finset.univ.sup' Finset.univ_nonempty
      fun xhat : G ↦ ∑ x : X, pX x * g x xhat :=
    lt_of_lt_of_le hxh₀ (Finset.le_sup' (fun xhat : G ↦ ∑ x : X, pX x * g x xhat)
      (Finset.mem_univ xh₀))
  rw [pmlGainFuncRatio, div_le_iff₀ hden_pos, Finset.sup'_le_iff]
  intro xhat _
  have hnum_le : (∑ x : X, pX x * P x y * g x xhat) / outputMarginal pX P y ≤
      M * (∑ x : X, pX x * g x xhat) := by
    rw [div_le_iff₀ hy]
    calc
      ∑ x : X, pX x * P x y * g x xhat
          = ∑ x ∈ S, pX x * P x y * g x xhat := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ 0 < pX x)
              (fun x ↦ pX x * P x y * g x xhat)]
            have hrem : ∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ 0 < pX x),
                pX x * P x y * g x xhat = 0 := Finset.sum_eq_zero fun x hx ↦ by
              have hx0 : pX x = 0 :=
                le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) (hpX.nonneg x)
              simp [hx0]
            rw [hrem, add_zero]
      _ ≤ ∑ x ∈ S, (S.sup' hs fun z ↦ P z y) * (pX x * g x xhat) := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            have hleP : P x y ≤ S.sup' hs fun z ↦ P z y := Finset.le_sup' (fun z ↦ P z y) hx
            have hnn : 0 ≤ pX x * g x xhat := mul_nonneg (hpX.nonneg x) (hg x xhat)
            calc
              pX x * P x y * g x xhat = P x y * (pX x * g x xhat) := by ring
              _ ≤ (S.sup' hs fun z ↦ P z y) * (pX x * g x xhat) :=
                mul_le_mul_of_nonneg_right hleP hnn
      _ ≤ ∑ x : X, (S.sup' hs fun z ↦ P z y) * (pX x * g x xhat) :=
            Finset.sum_le_univ_sum_of_nonneg fun x ↦
              mul_nonneg hsup_nn (mul_nonneg (hpX.nonneg x) (hg x xhat))
      _ = (S.sup' hs fun z ↦ P z y) * ∑ x : X, pX x * g x xhat := by rw [← Finset.mul_sum]
      _ = M * (∑ x : X, pX x * g x xhat) * outputMarginal pX P y := by
            simp only [M]; field_simp [hy.ne']
  have hM_nn : 0 ≤ M := div_nonneg hsup_nn hy.le
  exact hnum_le.trans (mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun xhat' : G ↦ ∑ x : X, pX x * g x xhat') (Finset.mem_univ xhat)) hM_nn)

/-- Upper bound for `pmlRandFuncRatio` by `pmlLikelihoodSup pX P y` for any finite nonempty
attribute space `U` and discrete Markov kernel `K : X → U → ℝ`. -/
lemma pmlRandFuncRatio_le [Fintype X] {U : Type*} [Fintype U] [Nonempty U]
    {pX : X → ℝ} {P : X → Y → ℝ} {y : Y} (hpX : IsProbDist pX) (hP : ∀ x y, 0 ≤ P x y)
    (hy : 0 < outputMarginal pX P y) {K : X → U → ℝ} (hK : IsDiscreteMarkovKernel K) :
    pmlRandFuncRatio pX P y K ≤ pmlLikelihoodSup pX P y := by
  refine pmlGainFuncRatio_le hpX hP hy (fun x u ↦ hK.nonneg x u) ?_
  have hsumK : ∑ u : U, (∑ x : X, pX x * K x u) = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hK.sum_eq_one, mul_one, hpX.sum_eq_one]
  by_contra hnone
  push Not at hnone
  have hle0 : ∑ u : U, (∑ x : X, pX x * K x u) ≤ 0 := Finset.sum_nonpos fun u _ ↦ hnone u
  linarith

/-- Attainment of `pmlLikelihoodSup pX P y` by a finite randomized function $U$ with $m + 1$
outcomes where $m$ is chosen so that $(1 - P_X(x^*)) / m \le P_X(x^*)$ for a maximizing symbol
$x^* \in \mathrm{supp}(P_X)$. -/
lemma exists_pmlRandFuncRatio_eq [Fintype X]
    {pX : X → ℝ} {P : X → Y → ℝ} {y : Y} (hpX : IsProbDist pX) (hP : ∀ x y, 0 ≤ P x y)
    (hy : 0 < outputMarginal pX P y) :
    ∃ (m : ℕ) (K : X → Fin (m + 1) → ℝ),
      IsDiscreteMarkovKernel K ∧
        pmlRandFuncRatio pX P y K = pmlLikelihoodSup pX P y := by
  classical
  obtain ⟨x₀, hx₀⟩ := hpX.exists_pos
  set S := Finset.univ.filter fun x : X ↦ 0 < pX x
  have hs : S.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
  rw [pmlLikelihoodSup_eq_sup'_div hy hs]
  obtain ⟨x_star, hx_star_mem, hx_star_eq⟩ := Finset.exists_mem_eq_sup' hs fun x ↦ P x y
  have hx_star_pos : 0 < pX x_star := (Finset.mem_filter.mp hx_star_mem).2
  obtain ⟨m_nat, hm_lt⟩ := exists_nat_gt ((1 - pX x_star) / pX x_star)
  set m : ℕ := max m_nat 1
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right m_nat 1)
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_bound : (1 - pX x_star) / (m : ℝ) ≤ pX x_star := by
    rw [div_le_iff₀ hm_real_pos]
    have hlt : (1 - pX x_star) / pX x_star < (m : ℝ) :=
      lt_of_lt_of_le hm_lt (Nat.cast_le.mpr (le_max_left m_nat 1))
    rw [div_lt_iff₀ hx_star_pos] at hlt
    linarith
  let K : X → Fin (m + 1) → ℝ := fun x u ↦
    if x = x_star then (if u = 0 then 1 else 0)
    else (if u = 0 then 0 else (m : ℝ)⁻¹)
  have hK : IsDiscreteMarkovKernel K := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x u ↦ ?_, fun x ↦ ?_⟩
    · by_cases hx : x = x_star <;> by_cases hu : u = 0 <;> simp [K, hx, hu, hm_real_pos.le]
    · rw [Fin.sum_univ_succ]
      by_cases hx : x = x_star
      · simp [K, hx, Fin.succ_ne_zero]
      · simp [K, hx, Fin.succ_ne_zero, mul_inv_cancel₀ hm_real_pos.ne']
  refine ⟨m, K, hK, ?_⟩
  have hnum0 : ∑ x : X, pX x * P x y * K x 0 = pX x_star * P x_star y := by
    refine (Finset.sum_eq_single x_star (fun x _ hne ↦ by simp [K, hne])
      (fun h ↦ False.elim (h (Finset.mem_univ x_star)))).trans ?_
    simp [K]
  have hden0 : ∑ x : X, pX x * K x 0 = pX x_star := by
    refine (Finset.sum_eq_single x_star (fun x _ hne ↦ by simp [K, hne])
      (fun h ↦ False.elim (h (Finset.mem_univ x_star)))).trans ?_
    simp [K]
  have hden_succ : ∀ j : Fin m, ∑ x : X, pX x * K x j.succ = (1 - pX x_star) / (m : ℝ) := by
    intro j
    calc
      ∑ x : X, pX x * K x j.succ
          = ∑ x ∈ Finset.univ.erase x_star, pX x * (m : ℝ)⁻¹ := by
            rw [← Finset.add_sum_erase Finset.univ (fun x ↦ pX x * K x j.succ)
              (Finset.mem_univ x_star)]
            have hx0 : pX x_star * K x_star j.succ = 0 := by
              simp [K, Fin.succ_ne_zero]
            rw [hx0, zero_add]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hne : x ≠ x_star := (Finset.mem_erase.mp hx).1
            simp [K, hne, Fin.succ_ne_zero]
      _ = (∑ x ∈ Finset.univ.erase x_star, pX x) * (m : ℝ)⁻¹ := by rw [Finset.sum_mul]
      _ = (1 - pX x_star) / (m : ℝ) := by
            have hsum_er : ∑ x ∈ Finset.univ.erase x_star, pX x = 1 - pX x_star := by
              have h := Finset.add_sum_erase Finset.univ pX (Finset.mem_univ x_star)
              linarith [hpX.sum_eq_one]
            rw [hsum_er, div_eq_mul_inv]
  have hden_eq : Finset.univ.sup' Finset.univ_nonempty
      (fun u : Fin (m + 1) ↦ ∑ x : X, pX x * K x u) = pX x_star := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro u _
      cases u using Fin.cases with
      | zero => rw [hden0]
      | succ j => rw [hden_succ j]; exact hm_bound
    · rw [← hden0]
      exact Finset.le_sup' (fun u : Fin (m + 1) ↦ ∑ x : X, pX x * K x u) (Finset.mem_univ 0)
  have hnum_eq : Finset.univ.sup' Finset.univ_nonempty
      (fun u : Fin (m + 1) ↦ (∑ x : X, pX x * P x y * K x u) / outputMarginal pX P y) =
      pX x_star * P x_star y / outputMarginal pX P y := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro u _
      cases u using Fin.cases with
      | zero => rw [hnum0]
      | succ j =>
        refine div_le_div_of_nonneg_right ?_ hy.le
        have hsum_succ : ∑ x : X, pX x * P x y * K x j.succ =
            (∑ x ∈ Finset.univ.erase x_star, pX x * P x y) / (m : ℝ) := by
          rw [← Finset.add_sum_erase Finset.univ (fun x ↦ pX x * P x y * K x j.succ)
            (Finset.mem_univ x_star)]
          have hx0 : pX x_star * P x_star y * K x_star j.succ = 0 := by
            simp [K, Fin.succ_ne_zero]
          rw [hx0, zero_add, div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hne : x ≠ x_star := (Finset.mem_erase.mp hx).1
          simp [K, hne, Fin.succ_ne_zero]
        rw [hsum_succ, div_le_iff₀ hm_real_pos]
        calc
          ∑ x ∈ Finset.univ.erase x_star, pX x * P x y
              = ∑ x ∈ (Finset.univ.erase x_star).filter (fun x ↦ 0 < pX x), pX x * P x y := by
                rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase x_star)
                  (fun x : X ↦ 0 < pX x) (fun x ↦ pX x * P x y)]
                have hrem : ∑ x ∈ (Finset.univ.erase x_star).filter (fun x ↦ ¬ 0 < pX x),
                    pX x * P x y = 0 := Finset.sum_eq_zero fun x hx ↦ by
                  have hx0 : pX x = 0 :=
                    le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) (hpX.nonneg x)
                  simp [hx0]
                rw [hrem, add_zero]
          _ ≤ ∑ x ∈ (Finset.univ.erase x_star).filter (fun x ↦ 0 < pX x), pX x * P x_star y := by
                refine Finset.sum_le_sum fun x hx ↦ ?_
                have hxS : x ∈ S := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
                exact mul_le_mul_of_nonneg_left
                  (hx_star_eq.symm ▸ Finset.le_sup' (fun z ↦ P z y) hxS) (hpX.nonneg x)
          _ ≤ ∑ x ∈ Finset.univ.erase x_star, pX x * P x_star y :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ ↦
                  mul_nonneg (hpX.nonneg x) (hP x_star y)
          _ = (1 - pX x_star) * P x_star y := by
                rw [← Finset.sum_mul]
                have hsum_er : ∑ x ∈ Finset.univ.erase x_star, pX x = 1 - pX x_star := by
                  have h := Finset.add_sum_erase Finset.univ pX (Finset.mem_univ x_star)
                  linarith [hpX.sum_eq_one]
                rw [hsum_er]
          _ ≤ ((m : ℝ) * pX x_star) * P x_star y := by
                have hle_m : 1 - pX x_star ≤ (m : ℝ) * pX x_star :=
                  ((div_le_iff₀ hm_real_pos).mp hm_bound).trans_eq (mul_comm _ _)
                exact mul_le_mul_of_nonneg_right hle_m (hP x_star y)
          _ = (pX x_star * P x_star y) * (m : ℝ) := by ring
    · rw [← hnum0]
      exact Finset.le_sup'
        (fun u : Fin (m + 1) ↦ (∑ x : X, pX x * P x y * K x u) / outputMarginal pX P y)
        (Finset.mem_univ 0)
  rw [pmlRandFuncRatio, hnum_eq, hden_eq, hx_star_eq]
  have hcancel : (pX x_star * P x_star y / outputMarginal pX P y) / pX x_star =
      P x_star y / outputMarginal pX P y := by
    field_simp [hx_star_pos.ne', hy.ne']
  exact hcancel

/-- Operational equivalence (randomized-function view, Saeidian et al. 2023, Eq. (1) & Theorem 1):
for any finite prior `pX`, nonnegative kernel `P`, and outcome `y` with $P_Y(y) > 0$,
`pointwiseMaximalLeakage pX P y` equals the logarithm of the supremum of `pmlRandFuncRatio` over
all finite-alphabet randomized functions of $X$. -/
theorem pointwiseMaximalLeakage_eq_log_iSup_randFunc [Fintype X]
    {pX : X → ℝ} {P : X → Y → ℝ} {y : Y} (hpX : IsProbDist pX) (hP : ∀ x y, 0 ≤ P x y)
    (hy : 0 < outputMarginal pX P y) :
    pointwiseMaximalLeakage pX P y =
      Real.log (⨆ (p : Σ k : ℕ, {K : X → Fin (k + 1) → ℝ // IsDiscreteMarkovKernel K}),
        pmlRandFuncRatio pX P y p.2.val) := by
  obtain ⟨m, K, hK, hK_eq⟩ := exists_pmlRandFuncRatio_eq hpX hP hy
  let _ : Nonempty (Σ k : ℕ, {K : X → Fin (k + 1) → ℝ // IsDiscreteMarkovKernel K}) :=
    ⟨⟨m, ⟨K, hK⟩⟩⟩
  have hbdd : BddAbove (Set.range fun p : Σ k : ℕ,
      {K : X → Fin (k + 1) → ℝ // IsDiscreteMarkovKernel K} ↦
      pmlRandFuncRatio pX P y p.2.val) :=
    ⟨pmlLikelihoodSup pX P y, by
      rintro _ ⟨⟨k, K', hK'⟩, rfl⟩; exact pmlRandFuncRatio_le hpX hP hy hK'⟩
  have hsup_le : ⨆ p : Σ k : ℕ, {K : X → Fin (k + 1) → ℝ // IsDiscreteMarkovKernel K},
      pmlRandFuncRatio pX P y p.2.val ≤ pmlLikelihoodSup pX P y :=
    ciSup_le fun ⟨_, K', hK'⟩ ↦ pmlRandFuncRatio_le hpX hP hy hK'
  have hle_sup : pmlLikelihoodSup pX P y ≤ ⨆ p : Σ k : ℕ,
      {K : X → Fin (k + 1) → ℝ // IsDiscreteMarkovKernel K},
      pmlRandFuncRatio pX P y p.2.val := by
    rw [← hK_eq]
    exact le_ciSup hbdd ⟨m, ⟨K, hK⟩⟩
  rw [pointwiseMaximalLeakage_def, le_antisymm hsup_le hle_sup]

/-- Operational equivalence (generalized gain-function view, Saeidian et al. 2023, Eq. (2)):
for any finite prior `pX`, finite nonempty guess space `G`, nonnegative kernel `P`, and outcome `y`
with $P_Y(y) > 0$, `pointwiseMaximalLeakage pX P y` equals the logarithm of the supremum of
`pmlGainFuncRatio` over all admissible nonnegative gain functions
$g : X \to G \to \mathbb{R}_{\ge 0}$ with positive prior denominator. -/
theorem pointwiseMaximalLeakage_eq_log_iSup_gainFunc {G : Type*} [Fintype X] [Fintype G]
    [Nonempty G] {pX : X → ℝ} {P : X → Y → ℝ} {y : Y} (hpX : IsProbDist pX)
    (hP : ∀ x y, 0 ≤ P x y) (hy : 0 < outputMarginal pX P y) :
    pointwiseMaximalLeakage pX P y =
      Real.log (⨆ (g : {g : X → G → ℝ // (∀ x xhat, 0 ≤ g x xhat) ∧
        ∃ xhat, 0 < ∑ x : X, pX x * g x xhat}), pmlGainFuncRatio pX P y g.val) := by
  classical
  obtain ⟨g₀⟩ := (inferInstance : Nonempty G)
  obtain ⟨x₀, hx₀⟩ := hpX.exists_pos
  set S := Finset.univ.filter fun x : X ↦ 0 < pX x
  have hs : S.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
  obtain ⟨x_star, hx_star_mem, hx_star_eq⟩ := Finset.exists_mem_eq_sup' hs fun x ↦ P x y
  have hx_star_pos : 0 < pX x_star := (Finset.mem_filter.mp hx_star_mem).2
  let g_star : X → G → ℝ := fun x _ ↦ if x = x_star then 1 else 0
  have hg_star : (∀ x xhat, 0 ≤ g_star x xhat) ∧ ∃ xhat, 0 < ∑ x : X, pX x * g_star x xhat := by
    refine ⟨fun x _ ↦ by by_cases hx : x = x_star <;> simp [g_star, hx], g₀, ?_⟩
    have hsum : ∑ x : X, pX x * g_star x g₀ = pX x_star := by
      refine (Finset.sum_eq_single x_star (fun x _ hne ↦ by simp [g_star, hne])
        (fun h ↦ False.elim (h (Finset.mem_univ x_star)))).trans ?_
      simp [g_star]
    rw [hsum]
    exact hx_star_pos
  let _ : Nonempty {g : X → G → ℝ // (∀ x xhat, 0 ≤ g x xhat) ∧
      ∃ xhat, 0 < ∑ x : X, pX x * g x xhat} := ⟨⟨g_star, hg_star⟩⟩
  have hbdd : BddAbove (Set.range fun g : {g : X → G → ℝ // (∀ x xhat, 0 ≤ g x xhat) ∧
      ∃ xhat, 0 < ∑ x : X, pX x * g x xhat} ↦ pmlGainFuncRatio pX P y g.val) :=
    ⟨pmlLikelihoodSup pX P y, by
      rintro _ ⟨⟨g, hg⟩, rfl⟩; exact pmlGainFuncRatio_le hpX hP hy hg.1 hg.2⟩
  have hsup_le : ⨆ g : {g : X → G → ℝ // (∀ x xhat, 0 ≤ g x xhat) ∧
      ∃ xhat, 0 < ∑ x : X, pX x * g x xhat}, pmlGainFuncRatio pX P y g.val ≤
      pmlLikelihoodSup pX P y :=
    ciSup_le fun ⟨g, hg⟩ ↦ pmlGainFuncRatio_le hpX hP hy hg.1 hg.2
  have hg_eq : pmlGainFuncRatio pX P y g_star = pmlLikelihoodSup pX P y := by
    have hnum : ∀ xhat : G, (∑ x : X, pX x * P x y * g_star x xhat) / outputMarginal pX P y =
        pX x_star * P x_star y / outputMarginal pX P y := by
      intro xhat
      congr 1
      refine (Finset.sum_eq_single x_star (fun x _ hne ↦ by simp [g_star, hne])
        (fun h ↦ False.elim (h (Finset.mem_univ x_star)))).trans ?_
      simp [g_star]
    have hden : ∀ xhat : G, ∑ x : X, pX x * g_star x xhat = pX x_star := by
      intro xhat
      refine (Finset.sum_eq_single x_star (fun x _ hne ↦ by simp [g_star, hne])
        (fun h ↦ False.elim (h (Finset.mem_univ x_star)))).trans ?_
      simp [g_star]
    have hsup1 : Finset.univ.sup' Finset.univ_nonempty
        (fun xhat : G ↦ (∑ x : X, pX x * P x y * g_star x xhat) / outputMarginal pX P y) =
        pX x_star * P x_star y / outputMarginal pX P y := by
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]; intro xhat _; rw [hnum xhat]
      · rw [← hnum g₀]
        exact Finset.le_sup'
          (fun xhat : G ↦ (∑ x : X, pX x * P x y * g_star x xhat) / outputMarginal pX P y)
          (Finset.mem_univ g₀)
    have hsup2 : Finset.univ.sup' Finset.univ_nonempty
        (fun xhat : G ↦ ∑ x : X, pX x * g_star x xhat) = pX x_star := by
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]; intro xhat _; rw [hden xhat]
      · rw [← hden g₀]
        exact Finset.le_sup' (fun xhat : G ↦ ∑ x : X, pX x * g_star x xhat) (Finset.mem_univ g₀)
    rw [pmlGainFuncRatio, hsup1, hsup2, pmlLikelihoodSup_eq_sup'_div hy hs, hx_star_eq]
    have hcancel : (pX x_star * P x_star y / outputMarginal pX P y) / pX x_star =
        P x_star y / outputMarginal pX P y := by
      field_simp [hx_star_pos.ne', hy.ne']
    exact hcancel
  have hle_sup : pmlLikelihoodSup pX P y ≤ ⨆ g : {g : X → G → ℝ // (∀ x xhat, 0 ≤ g x xhat) ∧
      ∃ xhat, 0 < ∑ x : X, pX x * g x xhat}, pmlGainFuncRatio pX P y g.val := by
    rw [← hg_eq]
    exact le_ciSup hbdd ⟨g_star, hg_star⟩
  rw [pointwiseMaximalLeakage_def, le_antisymm hsup_le hle_sup]

end OperationalEquivalence

section Witnesses

/-- Separation witness between $\varepsilon$-PML and $\varepsilon$-pure local differential privacy:
for prior `(4/5, 1/5)` on `Bool`, the Z-channel `[[5/12, 7/12], [0, 1]]` is `(log (3/2))`-PML
yet fails `(log (3/2))`-pure DP. -/
theorem exists_bool_isEpsPML_not_pureDP :
    ∃ (pX : Bool → ℝ) (P : Bool → Bool → ℝ),
      IsProbDist pX ∧ IsDiscreteMarkovKernel P ∧
        IsEpsPML pX P (Real.log (3 / 2)) ∧
          ¬ IsPureDP (fun x x' : Bool ↦ x ≠ x') P (Real.log (3 / 2)) := by
  let pX : Bool → ℝ := fun b ↦ if b then (4 / 5 : ℝ) else 1 / 5
  let P : Bool → Bool → ℝ := fun x y ↦
    if x then (if y then 5 / 12 else 7 / 12) else (if y then 0 else 1)
  have hpX : IsProbDist pX := by
    rw [isProbDist_iff, Fintype.sum_bool]
    refine ⟨fun x ↦ ?_, ?_⟩
    · cases x <;> norm_num [pX]
    · norm_num [pX]
  have hP : IsDiscreteMarkovKernel P := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · cases x <;> cases y <;> norm_num [P]
    · rw [Fintype.sum_bool]; cases x <;> norm_num [P]
  have hPML : IsEpsPML pX P (Real.log (3 / 2)) := by
    rw [isEpsPML_iff_linear hpX.nonneg hP.nonneg (Real.log_nonneg (by norm_num)),
      Real.exp_log (by norm_num)]
    have hm1 : outputMarginal pX P true = 1 / 3 := by
      simp [outputMarginal_apply, pX, P]; norm_num
    have hm0 : outputMarginal pX P false = 2 / 3 := by
      simp [outputMarginal_apply, pX, P]; norm_num
    intro x _ y
    cases x <;> cases y
    · simp only [P, hm0]; norm_num
    · simp only [P, hm1]; norm_num
    · simp only [P, hm0]; norm_num
    · simp only [P, hm1]; norm_num
  have hnotDP : ¬ IsPureDP (fun x x' : Bool ↦ x ≠ x') P (Real.log (3 / 2)) := by
    rw [isPureDP_iff_pointwise]
    push Not
    refine ⟨true, false, by decide, true, ?_⟩
    rw [Real.exp_log (by norm_num)]
    norm_num [P]
  exact ⟨pX, P, hpX, hP, hPML, hnotDP⟩

/-- Negative witness for $\varepsilon$-PML: the identity kernel on `Bool` under the uniform prior
fails $\varepsilon$-PML for every $\varepsilon < \log 2$ (in particular, $\varepsilon = 0$). -/
theorem not_isEpsPML_identity_small :
    ¬ IsEpsPML (fun _ : Bool ↦ (1 / 2 : ℝ)) (idKernel : Bool → Bool → ℝ) 0 := by
  have hpX : ∀ x : Bool, (0 : ℝ) ≤ 1 / 2 := fun _ ↦ by norm_num
  have hid : ∀ x y : Bool, 0 ≤ idKernel x y := fun x y ↦ by
    by_cases h : x = y <;> simp [idKernel_eq_ite, h]
  rw [isEpsPML_iff_linear hpX hid le_rfl, Real.exp_zero]
  push Not
  refine ⟨true, by norm_num, true, ?_⟩
  have hm : outputMarginal (fun _ : Bool ↦ (1 / 2 : ℝ)) idKernel true = 1 / 2 := by
    simp [outputMarginal_apply, idKernel_eq_ite]
  rw [hm, idKernel_self, one_mul]
  norm_num

end Witnesses

end InformationTheory
