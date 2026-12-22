module

public import PaperLib.InformationTheory.ChannelCoding.Basic
public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.Probability.Coupling.DoeblinMinorization
public import Mathlib.Combinatorics.SimpleGraph.Basic

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Monotonicity

/-!
# Channel Contraction Coefficients and Confusion Graphs

This module develops contraction coefficients for Markov transition kernels and discrete channels
across Rényi divergences $D_\alpha$, Csiszár $f$-divergences $D_f$, and total variation distance
$\mathrm{TV}$, establishes data-processing upper bounds, defines the channel confusion graph,
and proves the disjoint-support no-contraction theorem ($\eta_\alpha(W, \mathcal{P}_X) = 1$
for every $\alpha \in (0, \infty]$ whenever two input symbols have disjoint output supports).

## Main declarations

* `PaperLib.InformationTheory.renyiContractionCoeffAt`,
  `PaperLib.InformationTheory.renyiContractionCoeff`,
  `PaperLib.InformationTheory.fDivContractionCoeff`,
  `PaperLib.InformationTheory.tvContractionCoeff`: Rényi, $f$-divergence, and total-variation
  contraction coefficients relative to a family $\mathcal{P}$ of input measures, with `_def`
  unfolding lemmas.
* `PaperLib.InformationTheory.renyiContractionCoeffAt_le_one`,
  `PaperLib.InformationTheory.renyiContractionCoeff_le_one`,
  `PaperLib.InformationTheory.fDivContractionCoeff_le_one`,
  `PaperLib.InformationTheory.tvContractionCoeff_nonneg`,
  `PaperLib.InformationTheory.tvContractionCoeff_le_one`,
  `PaperLib.InformationTheory.tvDist_comp_le_tvContractionCoeff_mul`,
  `PaperLib.InformationTheory.tvContractionCoeff_mono`,
  `PaperLib.InformationTheory.tvContractionCoeff_le_dobrushinCoeff`: data-processing upper bounds,
  monotonicity in the credal family $\mathcal{P}$, and comparison with Dobrushin's ergodic
  coefficient.
* `PaperLib.InformationTheory.channelInputSupport`,
  `PaperLib.InformationTheory.confusionGraph`,
  `PaperLib.InformationTheory.confusionGraph_adj_iff`,
  `PaperLib.InformationTheory.not_isComplete_confusionGraph_iff_exists_disjoint_support`: input
  support fibers $\mathcal{X}^{(y)}$, the channel confusion graph on the input alphabet, and
  equivalence between graph incompleteness and existence of disjoint output supports.
* `PaperLib.InformationTheory.renyiContractionCoeff_eq_one_of_disjoint_support`,
  `PaperLib.InformationTheory.renyiContractionCoeff_eq_one_of_incomplete_confusionGraph`: the
  disjoint-support no-contraction theorem across all orders $\alpha \in (0, \infty]$.
* `PaperLib.InformationTheory.symChannel_bool_quarter_tvContractionCoeff_le`,
  `PaperLib.InformationTheory.exists_bool_channel_confusionGraph_complete_and_tvContraction_lt_one`:
  strict total-variation contraction witness on `Bool` with a complete confusion graph.

## References

* Leonhard Grosse, Sara Saeidian, Tobias J. Oechtering, Mikael Skoglund, *Bounds on the privacy
  amplification of arbitrary channels via the contraction of $f_α$-divergence*, arXiv:2501.11473
  (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped BigOperators ENNReal NNReal

namespace PaperLib.InformationTheory

/-! ### Contraction coefficients for Rényi, $f$-, and total-variation divergences -/

section ContractionDefinitions

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The **pointwise Rényi contraction coefficient** of kernel `κ` at input measure `P` relative
to an input family `Pset`, defined as the supremum of
`renyiDiv α (κ ∘ₘ P) (κ ∘ₘ Q) / renyiDiv α P Q` over `Q ∈ Pset` with `renyiDiv α P Q ≠ 0`. -/
@[expose]
noncomputable def renyiContractionCoeffAt (α : ℝ≥0∞) (κ : ProbabilityTheory.Kernel X Y)
    (Pset : Set (Measure X)) (P : Measure X) : ℝ≥0∞ :=
  ⨆ Q : {Q : Measure X // Q ∈ Pset ∧ renyiDiv α P Q ≠ 0},
    renyiDiv α (κ ∘ₘ P) (κ ∘ₘ Q.val) / renyiDiv α P Q.val

/-- Definitional unfolding of `renyiContractionCoeffAt`. -/
theorem renyiContractionCoeffAt_def (α : ℝ≥0∞) (κ : ProbabilityTheory.Kernel X Y)
    (Pset : Set (Measure X)) (P : Measure X) :
    renyiContractionCoeffAt α κ Pset P =
      ⨆ Q : {Q : Measure X // Q ∈ Pset ∧ renyiDiv α P Q ≠ 0},
        renyiDiv α (κ ∘ₘ P) (κ ∘ₘ Q.val) / renyiDiv α P Q.val :=
  rfl

/-- The **Rényi contraction coefficient** of kernel `κ` relative to an input family `Pset`,
defined as the supremum of `renyiContractionCoeffAt α κ Pset P` over `P ∈ Pset`. -/
@[expose]
noncomputable def renyiContractionCoeff (α : ℝ≥0∞) (κ : ProbabilityTheory.Kernel X Y)
    (Pset : Set (Measure X)) : ℝ≥0∞ :=
  ⨆ P : {P : Measure X // P ∈ Pset}, renyiContractionCoeffAt α κ Pset P.val

/-- Definitional unfolding of `renyiContractionCoeff`. -/
theorem renyiContractionCoeff_def (α : ℝ≥0∞) (κ : ProbabilityTheory.Kernel X Y)
    (Pset : Set (Measure X)) :
    renyiContractionCoeff α κ Pset =
      ⨆ P : {P : Measure X // P ∈ Pset}, renyiContractionCoeffAt α κ Pset P.val :=
  rfl

/-- The **$f$-divergence contraction coefficient** of kernel `κ` relative to an input family
`Pset`, defined as the supremum of `fDiv f (κ ∘ₘ P) (κ ∘ₘ Q) / fDiv f P Q` over `P, Q ∈ Pset`
with `fDiv f P Q ≠ 0`. -/
@[expose]
noncomputable def fDivContractionCoeff (f : ℝ → ℝ) (κ : ProbabilityTheory.Kernel X Y)
    (Pset : Set (Measure X)) : ℝ≥0∞ :=
  ⨆ P : {P : Measure X // P ∈ Pset},
    ⨆ Q : {Q : Measure X // Q ∈ Pset ∧ fDiv f P.val Q ≠ 0},
      fDiv f (κ ∘ₘ P.val) (κ ∘ₘ Q.val) / fDiv f P.val Q.val

/-- Definitional unfolding of `fDivContractionCoeff`. -/
theorem fDivContractionCoeff_def (f : ℝ → ℝ) (κ : ProbabilityTheory.Kernel X Y)
    (Pset : Set (Measure X)) :
    fDivContractionCoeff f κ Pset =
      ⨆ P : {P : Measure X // P ∈ Pset},
        ⨆ Q : {Q : Measure X // Q ∈ Pset ∧ fDiv f P.val Q ≠ 0},
          fDiv f (κ ∘ₘ P.val) (κ ∘ₘ Q.val) / fDiv f P.val Q.val :=
  rfl

/-- The **total-variation contraction coefficient** of kernel `κ` relative to an input family
`Pset`, defined as the real supremum of `insert 0` over the ratios
`tvDist (κ ∘ₘ P) (κ ∘ₘ Q) / tvDist P Q` for `P, Q ∈ Pset` with `tvDist P Q ≠ 0`. -/
@[expose]
noncomputable def tvContractionCoeff (κ : ProbabilityTheory.Kernel X Y)
    (Pset : Set (Measure X)) : ℝ :=
  sSup (insert 0 {r : ℝ | ∃ P ∈ Pset, ∃ Q ∈ Pset, tvDist P Q ≠ 0 ∧
    r = tvDist (κ ∘ₘ P) (κ ∘ₘ Q) / tvDist P Q})

/-- Definitional unfolding of `tvContractionCoeff`. -/
theorem tvContractionCoeff_def (κ : ProbabilityTheory.Kernel X Y) (Pset : Set (Measure X)) :
    tvContractionCoeff κ Pset =
      sSup (insert 0 {r : ℝ | ∃ P ∈ Pset, ∃ Q ∈ Pset, tvDist P Q ≠ 0 ∧
        r = tvDist (κ ∘ₘ P) (κ ∘ₘ Q) / tvDist P Q}) :=
  rfl

/-- Every ratio `renyiDiv α (κ ∘ₘ P) (κ ∘ₘ Q) / renyiDiv α P Q` for `Q ∈ Pset` with
`renyiDiv α P Q ≠ 0` is bounded above by `renyiContractionCoeffAt α κ Pset P`. -/
theorem div_le_renyiContractionCoeffAt (α : ℝ≥0∞) (κ : ProbabilityTheory.Kernel X Y)
    {Pset : Set (Measure X)} {P Q : Measure X} (hQ : Q ∈ Pset) (hne : renyiDiv α P Q ≠ 0) :
    renyiDiv α (κ ∘ₘ P) (κ ∘ₘ Q) / renyiDiv α P Q ≤ renyiContractionCoeffAt α κ Pset P := by
  rw [renyiContractionCoeffAt_def]
  exact le_iSup (fun Q' : {Q' : Measure X // Q' ∈ Pset ∧ renyiDiv α P Q' ≠ 0} ↦
    renyiDiv α (κ ∘ₘ P) (κ ∘ₘ Q'.val) / renyiDiv α P Q'.val) ⟨Q, hQ, hne⟩

/-- For any `P ∈ Pset`, `renyiContractionCoeffAt α κ Pset P ≤ renyiContractionCoeff α κ Pset`. -/
theorem renyiContractionCoeffAt_le_renyiContractionCoeff (α : ℝ≥0∞)
    (κ : ProbabilityTheory.Kernel X Y) {Pset : Set (Measure X)} {P : Measure X}
    (hP : P ∈ Pset) :
    renyiContractionCoeffAt α κ Pset P ≤ renyiContractionCoeff α κ Pset := by
  rw [renyiContractionCoeff_def]
  exact le_iSup (fun P' : {P' : Measure X // P' ∈ Pset} ↦ renyiContractionCoeffAt α κ Pset P'.val)
    ⟨P, hP⟩

/-- Every ratio `renyiDiv α (κ ∘ₘ P) (κ ∘ₘ Q) / renyiDiv α P Q` for `P, Q ∈ Pset` with
`renyiDiv α P Q ≠ 0` is bounded above by `renyiContractionCoeff α κ Pset`. -/
theorem div_le_renyiContractionCoeff (α : ℝ≥0∞) (κ : ProbabilityTheory.Kernel X Y)
    {Pset : Set (Measure X)} {P Q : Measure X} (hP : P ∈ Pset) (hQ : Q ∈ Pset)
    (hne : renyiDiv α P Q ≠ 0) :
    renyiDiv α (κ ∘ₘ P) (κ ∘ₘ Q) / renyiDiv α P Q ≤ renyiContractionCoeff α κ Pset :=
  (div_le_renyiContractionCoeffAt α κ hQ hne).trans
    (renyiContractionCoeffAt_le_renyiContractionCoeff α κ hP)

end ContractionDefinitions

/-! ### Data-processing upper bounds and credal monotonicity -/

section DataProcessingBounds

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Data-processing upper bound for pointwise Rényi contraction**: for a Markov kernel `κ`
and a family `Pset` of probability measures, `renyiContractionCoeffAt α κ Pset P ≤ 1` for every
probability measure `P`. -/
theorem renyiContractionCoeffAt_le_one (α : ℝ≥0∞) (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] {Pset : Set (Measure X)}
    (hPset : ∀ Q ∈ Pset, IsProbabilityMeasure Q) (P : Measure X) [IsProbabilityMeasure P] :
    renyiContractionCoeffAt α κ Pset P ≤ 1 := by
  rw [renyiContractionCoeffAt_def]
  refine iSup_le fun Q ↦ ?_
  have hQ : IsProbabilityMeasure Q.val := hPset Q.val Q.property.1
  exact ENNReal.div_le_of_le_mul'
    ((renyiDiv_comp_right_le α κ).trans_eq (mul_one _).symm)

/-- **Data-processing upper bound for pointwise Rényi contraction at `P ∈ Pset`**. -/
theorem renyiContractionCoeffAt_le_one_of_mem (α : ℝ≥0∞) (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] {Pset : Set (Measure X)}
    (hPset : ∀ P ∈ Pset, IsProbabilityMeasure P) {P : Measure X} (hP : P ∈ Pset) :
    renyiContractionCoeffAt α κ Pset P ≤ 1 :=
  have : IsProbabilityMeasure P := hPset P hP
  renyiContractionCoeffAt_le_one α κ hPset P

/-- **Data-processing upper bound for Rényi contraction**: for a Markov kernel `κ` and a family
`Pset` of probability measures, `renyiContractionCoeff α κ Pset ≤ 1`. -/
theorem renyiContractionCoeff_le_one (α : ℝ≥0∞) (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] {Pset : Set (Measure X)}
    (hPset : ∀ P ∈ Pset, IsProbabilityMeasure P) :
    renyiContractionCoeff α κ Pset ≤ 1 := by
  rw [renyiContractionCoeff_def]
  exact iSup_le fun P ↦ renyiContractionCoeffAt_le_one_of_mem α κ hPset P.property

/-- **Data-processing upper bound for $f$-divergence contraction**: for any convex generator `f`
on `(0, ∞)` with `f 1 = 0`, any Markov kernel `κ`, and any family `Pset` of probability measures,
`fDivContractionCoeff f κ Pset ≤ 1`. -/
theorem fDivContractionCoeff_le_one {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    {Pset : Set (Measure X)} (hPset : ∀ P ∈ Pset, IsProbabilityMeasure P) :
    fDivContractionCoeff f κ Pset ≤ 1 := by
  rw [fDivContractionCoeff_def]
  refine iSup_le fun P ↦ iSup_le fun Q ↦ ?_
  have hP : IsProbabilityMeasure P.val := hPset P.val P.property
  have hQ : IsProbabilityMeasure Q.val := hPset Q.val Q.property.1
  exact ENNReal.div_le_of_le_mul'
    ((fDiv_comp_right_le hf hf1 P.val Q.val κ).trans_eq (mul_one _).symm)

private lemma tvContractionSet_le_one (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] {Pset : Set (Measure X)}
    (hPset : ∀ P ∈ Pset, IsProbabilityMeasure P) :
    ∀ r ∈ insert 0 {r : ℝ | ∃ P ∈ Pset, ∃ Q ∈ Pset, tvDist P Q ≠ 0 ∧
      r = tvDist (κ ∘ₘ P) (κ ∘ₘ Q) / tvDist P Q}, r ≤ 1 := by
  rintro r (rfl | ⟨P, hP, Q, hQ, _, rfl⟩)
  · norm_num
  · have hP_prob : IsProbabilityMeasure P := hPset P hP
    have hQ_prob : IsProbabilityMeasure Q := hPset Q hQ
    have hle := ProbabilityTheory.tvDist_comp_le κ (μ := P) (μ' := Q)
      (measure_univ.trans measure_univ.symm)
    exact div_le_one_of_le₀ hle tvDist_nonneg

/-- The total-variation contraction coefficient is always nonnegative. -/
@[simp]
theorem tvContractionCoeff_nonneg (κ : ProbabilityTheory.Kernel X Y) (Pset : Set (Measure X)) :
    0 ≤ tvContractionCoeff κ Pset := by
  rw [tvContractionCoeff_def]
  by_cases hbdd : BddAbove (insert 0 {r : ℝ | ∃ P ∈ Pset, ∃ Q ∈ Pset, tvDist P Q ≠ 0 ∧
      r = tvDist (κ ∘ₘ P) (κ ∘ₘ Q) / tvDist P Q})
  · exact le_csSup hbdd (Set.mem_insert 0 _)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- **Data-processing upper bound for total-variation contraction**: for a Markov kernel `κ`
and a family `Pset` of probability measures, `tvContractionCoeff κ Pset ≤ 1`. -/
theorem tvContractionCoeff_le_one (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] {Pset : Set (Measure X)}
    (hPset : ∀ P ∈ Pset, IsProbabilityMeasure P) :
    tvContractionCoeff κ Pset ≤ 1 := by
  rw [tvContractionCoeff_def]
  exact csSup_le (Set.insert_nonempty 0 _) (tvContractionSet_le_one κ hPset)

/-- **Total-variation contraction inequality**: for a Markov kernel `κ`, a family `Pset` of
probability measures, and `P, Q ∈ Pset`,
`tvDist (κ ∘ₘ P) (κ ∘ₘ Q) ≤ tvContractionCoeff κ Pset * tvDist P Q`. -/
theorem tvDist_comp_le_tvContractionCoeff_mul (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] {Pset : Set (Measure X)}
    (hPset : ∀ P ∈ Pset, IsProbabilityMeasure P) {P Q : Measure X} (hP : P ∈ Pset)
    (hQ : Q ∈ Pset) :
    tvDist (κ ∘ₘ P) (κ ∘ₘ Q) ≤ tvContractionCoeff κ Pset * tvDist P Q := by
  have hP_prob : IsProbabilityMeasure P := hPset P hP
  have hQ_prob : IsProbabilityMeasure Q := hPset Q hQ
  by_cases h0 : tvDist P Q = 0
  · have hle := ProbabilityTheory.tvDist_comp_le κ (μ := P) (μ' := Q)
      (measure_univ.trans measure_univ.symm)
    rw [h0, mul_zero]
    exact hle.trans_eq h0
  · have hpos : 0 < tvDist P Q := lt_of_le_of_ne tvDist_nonneg (Ne.symm h0)
    have hmem : tvDist (κ ∘ₘ P) (κ ∘ₘ Q) / tvDist P Q ∈
        insert 0 {r : ℝ | ∃ P' ∈ Pset, ∃ Q' ∈ Pset, tvDist P' Q' ≠ 0 ∧
          r = tvDist (κ ∘ₘ P') (κ ∘ₘ Q') / tvDist P' Q'} :=
      Set.mem_insert_of_mem 0 ⟨P, hP, Q, hQ, h0, rfl⟩
    have hle : tvDist (κ ∘ₘ P) (κ ∘ₘ Q) / tvDist P Q ≤ tvContractionCoeff κ Pset := by
      rw [tvContractionCoeff_def]
      exact le_csSup ⟨1, tvContractionSet_le_one κ hPset⟩ hmem
    exact (div_le_iff₀ hpos).1 hle

/-- **Credal monotonicity of total-variation contraction**: if `Pset₁ ⊆ Pset₂` and all measures
in `Pset₂` are probability measures, then
`tvContractionCoeff κ Pset₁ ≤ tvContractionCoeff κ Pset₂`. -/
theorem tvContractionCoeff_mono (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] {Pset₁ Pset₂ : Set (Measure X)} (hsub : Pset₁ ⊆ Pset₂)
    (hPset₂ : ∀ P ∈ Pset₂, IsProbabilityMeasure P) :
    tvContractionCoeff κ Pset₁ ≤ tvContractionCoeff κ Pset₂ := by
  rw [tvContractionCoeff_def, tvContractionCoeff_def]
  refine csSup_le_csSup ⟨1, tvContractionSet_le_one κ hPset₂⟩ (Set.insert_nonempty 0 _) ?_
  refine Set.insert_subset_insert ?_
  rintro r ⟨P, hP, Q, hQ, hne, rfl⟩
  exact ⟨P, hsub hP, Q, hsub hQ, hne, rfl⟩

/-- **Dobrushin upper bound on total-variation contraction**: for any Markov kernel `κ` and any
family `Pset` of probability measures,
`tvContractionCoeff κ Pset ≤ ProbabilityTheory.dobrushinCoeff κ`. -/
theorem tvContractionCoeff_le_dobrushinCoeff (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] {Pset : Set (Measure X)}
    (hPset : ∀ P ∈ Pset, IsProbabilityMeasure P) :
    tvContractionCoeff κ Pset ≤ ProbabilityTheory.dobrushinCoeff κ := by
  rw [tvContractionCoeff_def]
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro r (rfl | ⟨P, hP, Q, hQ, hne, rfl⟩)
  · exact ProbabilityTheory.dobrushinCoeff_nonneg κ
  · have hP_prob : IsProbabilityMeasure P := hPset P hP
    have hQ_prob : IsProbabilityMeasure Q := hPset Q hQ
    have hpos : 0 < tvDist P Q := lt_of_le_of_ne tvDist_nonneg (Ne.symm hne)
    have hle := ProbabilityTheory.tvDist_comp_le_mul_dobrushinCoeff κ (μ := P) (μ' := Q)
      (measure_univ.trans measure_univ.symm)
    exact (div_le_iff₀ hpos).2 hle

end DataProcessingBounds

/-! ### Channel confusion graph -/

section ConfusionGraph

/-- The **input support fiber** of a discrete channel `W : X → PMF Y` at output symbol `y : Y`,
consisting of all input symbols `x : X` with `0 < W x y`. -/
@[expose]
def channelInputSupport {X Y : Type*} (W : X → PMF Y) (y : Y) : Set X :=
  {x : X | 0 < W x y}

/-- Definitional unfolding of `channelInputSupport`. -/
theorem channelInputSupport_def {X Y : Type*} (W : X → PMF Y) (y : Y) :
    channelInputSupport W y = {x : X | 0 < W x y} :=
  rfl

/-- Membership characterization for `channelInputSupport`. -/
@[simp, grind =]
theorem mem_channelInputSupport_iff {X Y : Type*} (W : X → PMF Y) (y : Y) (x : X) :
    x ∈ channelInputSupport W y ↔ 0 < W x y :=
  Iff.rfl

/-- The **channel confusion graph** of a discrete channel `W : X → PMF Y`, whose vertices are
input symbols `X` and where distinct inputs `x₁ ≠ x₂` are adjacent iff they share a common
output symbol `y : Y` with `0 < W x₁ y` and `0 < W x₂ y`. -/
@[expose]
def confusionGraph {X Y : Type*} (W : X → PMF Y) : SimpleGraph X where
  Adj x₁ x₂ := x₁ ≠ x₂ ∧ ∃ y : Y, 0 < W x₁ y ∧ 0 < W x₂ y
  symm := ⟨by intro _ _ ⟨hne, y, h₁, h₂⟩; exact ⟨hne.symm, y, h₂, h₁⟩⟩
  loopless := ⟨by intro _ ⟨hne, _⟩; exact hne rfl⟩

/-- Definitional unfolding of `confusionGraph`. -/
theorem confusionGraph_def {X Y : Type*} (W : X → PMF Y) :
    confusionGraph W =
      { Adj := fun x₁ x₂ ↦ x₁ ≠ x₂ ∧ ∃ y : Y, 0 < W x₁ y ∧ 0 < W x₂ y
        symm := ⟨by intro _ _ ⟨hne, y, h₁, h₂⟩; exact ⟨hne.symm, y, h₂, h₁⟩⟩
        loopless := ⟨by intro _ ⟨hne, _⟩; exact hne rfl⟩ } :=
  rfl

/-- Adjacency in `confusionGraph W` expressed via input support fibers `channelInputSupport`. -/
@[grind =]
theorem confusionGraph_adj_iff {X Y : Type*} (W : X → PMF Y) (x₁ x₂ : X) :
    (confusionGraph W).Adj x₁ x₂ ↔
      x₁ ≠ x₂ ∧ ∃ y : Y, x₁ ∈ channelInputSupport W y ∧ x₂ ∈ channelInputSupport W y :=
  Iff.rfl

/-- **Incompleteness of the confusion graph**: the confusion graph of `W : X → PMF Y` fails to
be complete if and only if there exist two input symbols `x₁, x₂ : X` whose output distributions
`W x₁` and `W x₂` have disjoint supports. -/
theorem not_isComplete_confusionGraph_iff_exists_disjoint_support
    {X Y : Type*} (W : X → PMF Y) :
    (¬ ∀ x₁ x₂ : X, x₁ ≠ x₂ → (confusionGraph W).Adj x₁ x₂) ↔
      ∃ x₁ x₂ : X, Disjoint (W x₁).support (W x₂).support := by
  simp only [confusionGraph_adj_iff, mem_channelInputSupport_iff]
  push Not
  constructor
  · rintro ⟨x₁, x₂, hne, h⟩
    refine ⟨x₁, x₂, Set.disjoint_left.2 fun y hy₁ hy₂ ↦ ?_⟩
    have hle : W x₂ y ≤ 0 :=
      h hne y (pos_iff_ne_zero.2 ((PMF.mem_support_iff (W x₁) y).1 hy₁))
    exact (PMF.mem_support_iff (W x₂) y).1 hy₂ (le_antisymm hle zero_le)
  · rintro ⟨x₁, x₂, hdisj⟩
    have hne : x₁ ≠ x₂ := by
      rintro rfl
      exact (W x₁).support_nonempty.ne_empty (_root_.disjoint_self.1 hdisj)
    refine ⟨x₁, x₂, hne, fun _ y hy₁ ↦ ?_⟩
    have hnot : y ∉ (W x₂).support :=
      Set.disjoint_left.1 hdisj ((PMF.mem_support_iff (W x₁) y).2 hy₁.ne')
    exact le_of_eq (not_ne_iff.1 ((PMF.mem_support_iff (W x₂) y).not.1 hnot))

end ConfusionGraph

/-! ### Disjoint-support no-contraction theorem and strict-contraction witness -/

section DisjointSupportNoContraction

private lemma isProbabilityMeasure_ofReal_add_dirac {X : Type*} [MeasurableSpace X]
    (x₁ x₂ : X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal a • Measure.dirac x₁ + ENNReal.ofReal b • Measure.dirac x₂) :=
  ⟨by
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩

private lemma map_toMeasure_eq_dirac_of_forall_mem {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (p : PMF Y) {g : Y → X} (hg : Measurable g) (x : X)
    (hsupp : ∀ y ∈ p.support, g y = x) :
    p.toMeasure.map g = Measure.dirac x := by
  ext s hs
  rw [Measure.map_apply hg hs, PMF.toMeasure_apply p (hg hs), Measure.dirac_apply' _ hs]
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs, Pi.one_apply]
    have hcongr : (fun y : Y ↦ (g ⁻¹' s).indicator p y) = p := by
      ext y
      by_cases hy : y ∈ p.support
      · rw [Set.indicator_of_mem (by simpa [hsupp y hy] using hxs)]
      · have hpy0 : p y = 0 := not_ne_iff.1 ((PMF.mem_support_iff p y).not.1 hy)
        rw [Set.indicator_apply_eq_zero.mpr fun _ ↦ hpy0, hpy0]
    rw [hcongr, p.tsum_coe]
  · rw [Set.indicator_of_notMem hxs]
    have hcongr : (fun y : Y ↦ (g ⁻¹' s).indicator p y) = fun _ ↦ 0 := by
      ext y
      by_cases hy : y ∈ p.support
      · rw [Set.indicator_of_notMem (by simpa [hsupp y hy] using hxs)]
      · have hpy0 : p y = 0 := not_ne_iff.1 ((PMF.mem_support_iff p y).not.1 hy)
        exact Set.indicator_apply_eq_zero.mpr fun _ ↦ hpy0
    rw [hcongr, tsum_zero]

/-- **Disjoint-support no-contraction theorem**: for any discrete channel `W : X → PMF Y` and
every extended order `α ∈ (0, ∞]`, if there exist two input symbols `x₁, x₂ : X` whose output
distributions `W x₁` and `W x₂` have disjoint supports, then the unconstrained Rényi contraction
coefficient of `W` equals `1`. -/
theorem renyiContractionCoeff_eq_one_of_disjoint_support
    {X Y : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {α : ℝ≥0∞} (hα : 0 < α) (W : X → PMF Y)
    (hdisj : ∃ x₁ x₂ : X, Disjoint (W x₁).support (W x₂).support) :
    renyiContractionCoeff α (discreteChannelToKernel W)
      {P : Measure X | IsProbabilityMeasure P} = 1 := by
  obtain ⟨x₁, x₂, hdisj⟩ := hdisj
  have hx_ne : x₁ ≠ x₂ := by
    rintro rfl
    exact (W x₁).support_nonempty.ne_empty (_root_.disjoint_self.1 hdisj)
  let κ := discreteChannelToKernel W
  let Pset : Set (Measure X) := {P : Measure X | IsProbabilityMeasure P}
  have hPset : ∀ P ∈ Pset, IsProbabilityMeasure P := fun _ hP ↦ hP
  refine le_antisymm (renyiContractionCoeff_le_one α κ hPset) ?_
  let P₀ : Measure X :=
    ENNReal.ofReal (3 / 4) • Measure.dirac x₁ + ENNReal.ofReal (1 / 4) • Measure.dirac x₂
  let Q₀ : Measure X :=
    ENNReal.ofReal (1 / 2) • Measure.dirac x₁ + ENNReal.ofReal (1 / 2) • Measure.dirac x₂
  have hP₀ : IsProbabilityMeasure P₀ :=
    isProbabilityMeasure_ofReal_add_dirac x₁ x₂ (by norm_num) (by norm_num) (by norm_num)
  have hQ₀ : IsProbabilityMeasure Q₀ :=
    isProbabilityMeasure_ofReal_add_dirac x₁ x₂ (by norm_num) (by norm_num) (by norm_num)
  have hne_PQ : P₀ ≠ Q₀ := by
    intro heq
    have hval := congrArg (fun μ : Measure X ↦ μ {x₁}) heq
    simp only [P₀, Q₀, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (MeasurableSet.singleton x₁)] at hval
    rw [Set.indicator_of_mem (Set.mem_singleton x₁),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hx_ne.symm),
      Pi.one_apply, mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero] at hval
    have h34 : (3 / 4 : ℝ) = 1 / 2 :=
      (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).1 hval
    norm_num at h34
  have hdiv_ne0 : renyiDiv α P₀ Q₀ ≠ 0 :=
    mt (renyiDiv_eq_zero_iff hα.ne').1 hne_PQ
  have hP₀_le : P₀ ≤ ENNReal.ofReal (Real.exp (Real.log 2)) • Q₀ := by
    rw [Real.exp_log (by norm_num)]
    refine Measure.le_iff.2 fun s _ ↦ ?_
    simp only [P₀, Q₀, _root_.smul_apply, _root_.add_apply, smul_eq_mul, mul_add]
    refine add_le_add ?_ ?_
    · rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by norm_num)) zero_le
    · rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by norm_num)) zero_le
  have hdiv_le_log2 : renyiDiv α P₀ Q₀ ≤ ENNReal.ofReal (Real.log 2) := by
    calc renyiDiv α P₀ Q₀
      _ ≤ renyiDiv ∞ P₀ Q₀ := renyiDiv_mono le_top
      _ = maxDiv P₀ Q₀ := renyiDiv_top P₀ Q₀
      _ ≤ ENNReal.ofReal (Real.log 2) :=
        (maxDiv_le_ofReal_iff (Real.log_nonneg (by norm_num))).2 hP₀_le
  have hdiv_ne_top : renyiDiv α P₀ Q₀ ≠ ∞ :=
    (hdiv_le_log2.trans_lt ENNReal.ofReal_lt_top).ne
  classical
  let g : Y → X := fun y ↦ if y ∈ (W x₁).support then x₁ else x₂
  have hg : Measurable g := by
    intro s _
    by_cases hx1 : x₁ ∈ s <;> by_cases hx2 : x₂ ∈ s
    · have hpre : g ⁻¹' s = Set.univ := by
        ext y
        simp only [g, Set.mem_preimage, Set.mem_univ, iff_true]
        split_ifs <;> assumption
      rw [hpre]
      exact MeasurableSet.univ
    · have hpre : g ⁻¹' s = (W x₁).support := by
        ext y
        simp only [g, Set.mem_preimage]
        split_ifs with hy <;> simp [hy, hx1, hx2]
      rw [hpre]
      exact (W x₁).support_countable.measurableSet
    · have hpre : g ⁻¹' s = (W x₁).supportᶜ := by
        ext y
        simp only [g, Set.mem_preimage, Set.mem_compl_iff]
        split_ifs with hy <;> simp [hy, hx1, hx2]
      rw [hpre]
      exact (W x₁).support_countable.measurableSet.compl
    · have hpre : g ⁻¹' s = ∅ := by
        ext y
        simp only [g, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        split_ifs <;> assumption
      rw [hpre]
      exact MeasurableSet.empty
  have hmap₁ : (W x₁).toMeasure.map g = Measure.dirac x₁ :=
    map_toMeasure_eq_dirac_of_forall_mem (W x₁) hg x₁ fun _ hy ↦ ite_eq_left hy
  have hmap₂ : (W x₂).toMeasure.map g = Measure.dirac x₂ :=
    map_toMeasure_eq_dirac_of_forall_mem (W x₂) hg x₂ fun _ hy ↦
      ite_eq_right (Set.disjoint_right.1 hdisj hy)
  have hcomp_P₀ : κ ∘ₘ P₀ =
      ENNReal.ofReal (3 / 4) • (W x₁).toMeasure + ENNReal.ofReal (1 / 4) • (W x₂).toMeasure := by
    simp [P₀, κ, Measure.comp_add, Measure.comp_smul, Measure.dirac_bind κ.measurable]
  have hcomp_Q₀ : κ ∘ₘ Q₀ =
      ENNReal.ofReal (1 / 2) • (W x₁).toMeasure + ENNReal.ofReal (1 / 2) • (W x₂).toMeasure := by
    simp [Q₀, κ, Measure.comp_add, Measure.comp_smul, Measure.dirac_bind κ.measurable]
  have hmap_P₀ : (κ ∘ₘ P₀).map g = P₀ := by
    rw [hcomp_P₀, Measure.map_add _ _ hg, Measure.map_smul _ hg.aemeasurable,
      Measure.map_smul _ hg.aemeasurable, hmap₁, hmap₂]
  have hmap_Q₀ : (κ ∘ₘ Q₀).map g = Q₀ := by
    rw [hcomp_Q₀, Measure.map_add _ _ hg, Measure.map_smul _ hg.aemeasurable,
      Measure.map_smul _ hg.aemeasurable, hmap₁, hmap₂]
  have hdiv_eq : renyiDiv α (κ ∘ₘ P₀) (κ ∘ₘ Q₀) = renyiDiv α P₀ Q₀ := by
    refine le_antisymm (renyiDiv_comp_right_le α κ) ?_
    calc renyiDiv α P₀ Q₀
      _ = renyiDiv α ((κ ∘ₘ P₀).map g) ((κ ∘ₘ Q₀).map g) := by rw [hmap_P₀, hmap_Q₀]
      _ ≤ renyiDiv α (κ ∘ₘ P₀) (κ ∘ₘ Q₀) := renyiDiv_map_le α hg
  have hratio_le : renyiDiv α (κ ∘ₘ P₀) (κ ∘ₘ Q₀) / renyiDiv α P₀ Q₀ ≤
      renyiContractionCoeff α κ Pset :=
    div_le_renyiContractionCoeff α κ hP₀ hQ₀ hdiv_ne0
  rwa [hdiv_eq, ENNReal.div_self hdiv_ne0 hdiv_ne_top] at hratio_le

/-- **Incomplete confusion graph implies no Rényi contraction**: if the confusion graph of
`W : X → PMF Y` is not complete, then `renyiContractionCoeff α (discreteChannelToKernel W)
{P : Measure X | IsProbabilityMeasure P} = 1` for every `α ∈ (0, ∞]`. -/
theorem renyiContractionCoeff_eq_one_of_incomplete_confusionGraph
    {X Y : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {α : ℝ≥0∞} (hα : 0 < α) (W : X → PMF Y)
    (hincomp : ¬ ∀ x₁ x₂ : X, x₁ ≠ x₂ → (confusionGraph W).Adj x₁ x₂) :
    renyiContractionCoeff α (discreteChannelToKernel W)
      {P : Measure X | IsProbabilityMeasure P} = 1 :=
  renyiContractionCoeff_eq_one_of_disjoint_support hα W
    ((not_isComplete_confusionGraph_iff_exists_disjoint_support W).1 hincomp)

private lemma symChannel_bool_quarter_apply (x y : Bool) :
    symChannel Bool (by decide) (1 / 4) (by norm_num) (by norm_num) x y =
      if y = x then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 4) := by
  rw [symChannel_apply]
  split_ifs
  · norm_num
  · have hcard : Fintype.card Bool - 1 = 1 := by decide
    rw [hcard, Nat.cast_one, div_one]

/-- The binary symmetric channel with crossover probability `1 / 4` has total-variation
contraction coefficient at most `1 / 2` over all input probability measures. -/
theorem symChannel_bool_quarter_tvContractionCoeff_le :
    let W := symChannel Bool (by decide) (1 / 4) (by norm_num) (by norm_num)
    tvContractionCoeff (discreteChannelToKernel W)
      {P : Measure Bool | IsProbabilityMeasure P} ≤ 1 / 2 := by
  let W := symChannel Bool (by decide) (1 / 4) (by norm_num) (by norm_num)
  let κ := discreteChannelToKernel W
  let ν : Measure Bool :=
    ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false
  have hν : IsProbabilityMeasure ν :=
    isProbabilityMeasure_ofReal_add_dirac true false (by norm_num) (by norm_num) (by norm_num)
  have hdoeblin : ProbabilityTheory.IsDoeblinMinorized κ (1 / 2) ν := by
    rw [ProbabilityTheory.isDoeblinMinorized_iff]
    refine ⟨by norm_num, hν, fun x B _ ↦ ?_⟩
    have hpt : ∀ b : Bool, (ENNReal.ofReal (1 / 2) • ν) {b} ≤ κ x {b} := by
      intro b
      rw [_root_.smul_apply, smul_eq_mul, discreteChannelToKernel_apply_singleton]
      have hνb : ν {b} = ENNReal.ofReal (1 / 2) := by
        simp only [ν, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (MeasurableSet.singleton b)]
        cases b <;> simp
      rw [hνb, ← ENNReal.ofReal_mul (by norm_num)]
      change ENNReal.ofReal (1 / 2 * (1 / 2)) ≤ W x b
      rw [symChannel_bool_quarter_apply]
      split_ifs
      · exact ENNReal.ofReal_le_ofReal (by norm_num)
      · exact ENNReal.ofReal_le_ofReal (by norm_num)
    have hle : ENNReal.ofReal (1 / 2) • ν ≤ κ x := by
      refine Measure.le_iff.2 fun s _ ↦ ?_
      rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton,
        ← sum_measure_singleton]
      exact Finset.sum_le_sum fun b _ ↦ hpt b
    simpa [_root_.smul_apply, smul_eq_mul] using Measure.measure_mono_left hle B
  calc tvContractionCoeff κ {P : Measure Bool | IsProbabilityMeasure P}
    _ ≤ ProbabilityTheory.dobrushinCoeff κ :=
      tvContractionCoeff_le_dobrushinCoeff κ fun _ hP ↦ hP
    _ ≤ 1 - 1 / 2 := hdoeblin.dobrushinCoeff_le
    _ = 1 / 2 := by norm_num

/-- **Strict-contraction witness on `Bool`**: the binary symmetric channel with crossover
probability `1 / 4` has a complete confusion graph and strict total-variation contraction
(`tvContractionCoeff < 1`). -/
theorem exists_bool_channel_confusionGraph_complete_and_tvContraction_lt_one :
    ∃ W : Bool → PMF Bool,
      (∀ x₁ x₂ : Bool, x₁ ≠ x₂ → (confusionGraph W).Adj x₁ x₂) ∧
        tvContractionCoeff (discreteChannelToKernel W)
          {P : Measure Bool | IsProbabilityMeasure P} < 1 := by
  let W := symChannel Bool (by decide) (1 / 4) (by norm_num) (by norm_num)
  refine ⟨W, fun x₁ x₂ hne ↦ ?_, ?_⟩
  · rw [confusionGraph_adj_iff]
    refine ⟨hne, true, ?_, ?_⟩
    · rw [mem_channelInputSupport_iff, symChannel_bool_quarter_apply]
      split_ifs <;> exact ENNReal.ofReal_pos.2 (by norm_num)
    · rw [mem_channelInputSupport_iff, symChannel_bool_quarter_apply]
      split_ifs <;> exact ENNReal.ofReal_pos.2 (by norm_num)
  · exact symChannel_bool_quarter_tvContractionCoeff_le.trans_lt (by norm_num)

end DisjointSupportNoContraction

end PaperLib.InformationTheory
