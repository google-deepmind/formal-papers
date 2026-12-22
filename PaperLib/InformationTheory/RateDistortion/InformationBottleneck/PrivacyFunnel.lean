module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.RateDistortion.Defs
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Privacy Funnel and the Markov Chain $S \to X \to Y$

Measure-theoretic and finite-alphabet discrete foundations for the privacy funnel model of
Makhdoumi, Salamatian, Fawaz, and Médard (2014) along a Markov chain $S \to X \to Y$, under
standard Lean axioms.

Given sensitive variables $S$, correlated observable data $X$, and a randomized privacy mechanism
$P_{Y \mid X}$ (represented either by a Markov kernel `κ : Kernel X Y` or a discrete channel
`W : DiscreteChannel X Y`), the Markov condition $S \to X \to Y$ induces joint distributions on
$(S, Y)$ and $(X, Y)$, data-processing bounds $I(S; Y) \le I(S; X)$ and $I(S; Y) \le I(X; Y)$,
and the primal privacy funnel minimizing privacy leakage $I(S; Y)$ subject to an expected
distortion constraint $\mathbb{E}[d(X, Y)] \le D$.

## Main declarations

* **Measure-theoretic Markov chain $S \to X \to Y$**:
  `PaperLib.InformationTheory.privacyMechanismJointSY`,
  `PaperLib.InformationTheory.privacyMechanismJointXY`,
  `PaperLib.InformationTheory.mutualInfo_privacyMechanismJointXY_eq_klDiv`,
  `PaperLib.InformationTheory.mutualInfo_privacyMechanismJointSY_le_source`,
  `PaperLib.InformationTheory.privacyMechanismJointSY_map_swap_compProd`,
  `PaperLib.InformationTheory.mutualInfo_privacyMechanismJointSY_le_utility`,
  `PaperLib.InformationTheory.mutualInfo_privacyMechanismJointSY_le_utility_of_standardBorel`,
  `PaperLib.InformationTheory.privacyMechanismJointSY_const`,
  `PaperLib.InformationTheory.mutualInfo_privacyMechanismJointSY_const`.
* **Measure-theoretic primal privacy funnel**:
  `PaperLib.InformationTheory.distortionFeasibleKernels`,
  `PaperLib.InformationTheory.distortionFeasibleKernels_mono`,
  `PaperLib.InformationTheory.measurePrimalPrivacyFunnel`,
  `PaperLib.InformationTheory.measurePrimalPrivacyFunnel_anti`,
  `PaperLib.InformationTheory.measurePrimalPrivacyFunnel_le_source`.
* **Discrete Markov chain, leakage, utility, and primal privacy funnel**:
  `PaperLib.InformationTheory.discretePrivacyJointSY`,
  `PaperLib.InformationTheory.discretePrivacyJointSY_channelMix`,
  `PaperLib.InformationTheory.discretePrivacyLeakageNat`,
  `PaperLib.InformationTheory.discretePrivacyLeakageBit`,
  `PaperLib.InformationTheory.discretePrivacyLeakageNat_channelMix_le`,
  `PaperLib.InformationTheory.discreteDataUtilityNat`,
  `PaperLib.InformationTheory.discreteDataUtilityBit`,
  `PaperLib.InformationTheory.discreteDataUtilityNat_channelMix_le`,
  `PaperLib.InformationTheory.primalPrivacyFunnel`,
  `PaperLib.InformationTheory.primalPrivacyFunnel_nonneg`,
  `PaperLib.InformationTheory.primalPrivacyFunnel_anti`,
  `PaperLib.InformationTheory.primalPrivacyFunnel_diag_eq_rateDistortion`,
  `PaperLib.InformationTheory.primalPrivacyFunnel_mix_le`,
  `PaperLib.InformationTheory.convexOn_primalPrivacyFunnel`,
  `PaperLib.InformationTheory.exists_primalPrivacyFunnel_pos_and_zero`.

## References

* Qihong Wu, Jinchuan Tang, Shuping Dang, Gaojie Chen, *Data Privacy and Utility Trade-Off Based
  on Mutual Information Neural Estimator*, arXiv:2112.09651 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace PaperLib.InformationTheory

/-! ### Measure-Theoretic Markov Chain $S \to X \to Y$ -/

section MeasureMarkovChain

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]

/-- Induced joint distribution of sensitive data $S$ and published data $Y$ under $S \to X \to Y$
for prior `ρ : Measure (S × X)` and privacy mechanism `κ : Kernel X Y`. -/
def privacyMechanismJointSY (ρ : Measure (S × X)) (κ : Kernel X Y) : Measure (S × Y) :=
  (Kernel.id ∥ₖ κ) ∘ₘ ρ

/-- Definitional unfolding of `privacyMechanismJointSY`. -/
lemma privacyMechanismJointSY_def (ρ : Measure (S × X)) (κ : Kernel X Y) :
    privacyMechanismJointSY ρ κ = (Kernel.id ∥ₖ κ) ∘ₘ ρ := by rfl

/-- When `ρ` is a probability measure and `κ` is a Markov kernel, `privacyMechanismJointSY ρ κ` is
a probability measure on `S × Y`. -/
instance isProbabilityMeasure_privacyMechanismJointSY (ρ : Measure (S × X)) (κ : Kernel X Y)
    [IsProbabilityMeasure ρ] [IsMarkovKernel κ] :
    IsProbabilityMeasure (privacyMechanismJointSY ρ κ) := by
  rw [privacyMechanismJointSY_def]; infer_instance

/-- First marginal of `privacyMechanismJointSY ρ κ` on $S$ equals `ρ.fst`. -/
@[simp, grind =]
theorem fst_privacyMechanismJointSY (ρ : Measure (S × X)) (κ : Kernel X Y) [IsMarkovKernel κ] :
    (privacyMechanismJointSY ρ κ).fst = ρ.fst := by
  rw [privacyMechanismJointSY_def, Measure.fst, Measure.map_comp _ _ measurable_fst]
  have hmap : (Kernel.id ∥ₖ κ).map Prod.fst =
      Kernel.deterministic (Prod.fst : S × X → S) measurable_fst := by
    ext sx : 1
    rw [Kernel.map_apply _ measurable_fst, Kernel.parallelComp_apply, Kernel.id_apply,
      ← Measure.fst, Measure.fst_prod, Kernel.deterministic_apply]
  rw [hmap, Measure.deterministic_comp_eq_map, ← Measure.fst]

/-- Second marginal of `privacyMechanismJointSY ρ κ` on $Y$ equals `κ ∘ₘ ρ.snd`. -/
@[simp, grind =]
theorem snd_privacyMechanismJointSY (ρ : Measure (S × X)) (κ : Kernel X Y) [IsSFiniteKernel κ] :
    (privacyMechanismJointSY ρ κ).snd = κ ∘ₘ ρ.snd := by
  rw [privacyMechanismJointSY_def, Measure.snd, Measure.map_comp _ _ measurable_snd]
  have hmap : ((Kernel.id : Kernel S S) ∥ₖ κ).map Prod.snd =
      κ ∘ₖ Kernel.deterministic (Prod.snd : S × X → X) measurable_snd := by
    rw [Kernel.comp_deterministic_eq_comap]; ext sx : 1
    rw [Kernel.map_apply _ measurable_snd, Kernel.parallelComp_apply, Kernel.id_apply,
      ← Measure.snd, Measure.snd_prod, Kernel.comap_apply]
  rw [hmap, ← Measure.comp_assoc, Measure.deterministic_comp_eq_map, ← Measure.snd]

/-- Induced joint distribution of $(X, Y)$ under privacy mechanism `κ` applied to `ρ.snd`. -/
def privacyMechanismJointXY (ρ : Measure (S × X)) (κ : Kernel X Y) : Measure (X × Y) :=
  ρ.snd ⊗ₘ κ

/-- Definitional unfolding of `privacyMechanismJointXY`. -/
lemma privacyMechanismJointXY_def (ρ : Measure (S × X)) (κ : Kernel X Y) :
    privacyMechanismJointXY ρ κ = ρ.snd ⊗ₘ κ := by rfl

/-- When `ρ` is a probability measure and `κ` is a Markov kernel, `privacyMechanismJointXY ρ κ` is
a probability measure on `X × Y`. -/
instance isProbabilityMeasure_privacyMechanismJointXY (ρ : Measure (S × X)) (κ : Kernel X Y)
    [IsProbabilityMeasure ρ] [IsMarkovKernel κ] :
    IsProbabilityMeasure (privacyMechanismJointXY ρ κ) := by
  rw [privacyMechanismJointXY_def]; infer_instance

/-- First marginal of `privacyMechanismJointXY ρ κ` recovers `ρ.snd`. -/
@[simp, grind =]
theorem fst_privacyMechanismJointXY (ρ : Measure (S × X)) (κ : Kernel X Y)
    [SFinite ρ] [IsMarkovKernel κ] : (privacyMechanismJointXY ρ κ).fst = ρ.snd := by
  rw [privacyMechanismJointXY_def, Measure.fst_compProd]

/-- Second marginal of `privacyMechanismJointXY ρ κ` equals `κ ∘ₘ ρ.snd`. -/
@[simp, grind =]
theorem snd_privacyMechanismJointXY (ρ : Measure (S × X)) (κ : Kernel X Y)
    [SFinite ρ] [IsSFiniteKernel κ] : (privacyMechanismJointXY ρ κ).snd = κ ∘ₘ ρ.snd := by
  rw [privacyMechanismJointXY_def, Measure.snd_compProd]

/-- Mutual information $I(X; Y)$ of `privacyMechanismJointXY ρ κ` equals `mutualInfo (ρ.snd ⊗ₘ κ)`.
-/
theorem mutualInfo_privacyMechanismJointXY (ρ : Measure (S × X)) (κ : Kernel X Y) :
    mutualInfo (privacyMechanismJointXY ρ κ) = mutualInfo (ρ.snd ⊗ₘ κ) := by
  rw [privacyMechanismJointXY_def]

/-- Relative-entropy representation of the data utility $I(X; Y)$ of `privacyMechanismJointXY ρ κ`.
-/
theorem mutualInfo_privacyMechanismJointXY_eq_klDiv (ρ : Measure (S × X)) (κ : Kernel X Y)
    [IsProbabilityMeasure ρ] [IsMarkovKernel κ] :
    mutualInfo (privacyMechanismJointXY ρ κ) = klDiv (ρ.snd ⊗ₘ κ) (ρ.snd.prod (κ ∘ₘ ρ.snd)) := by
  rw [mutualInfo_def, fst_privacyMechanismJointXY, snd_privacyMechanismJointXY,
    privacyMechanismJointXY_def]

/-- **Data processing inequality along $S \to X \to Y$ (source leakage bound)**:
`mutualInfo (privacyMechanismJointSY ρ κ) ≤ mutualInfo ρ` ($I(S; Y) \le I(S; X)$). -/
theorem mutualInfo_privacyMechanismJointSY_le_source (ρ : Measure (S × X)) (κ : Kernel X Y)
    [IsProbabilityMeasure ρ] [IsMarkovKernel κ] :
    mutualInfo (privacyMechanismJointSY ρ κ) ≤ mutualInfo ρ := by
  rw [mutualInfo_def, fst_privacyMechanismJointSY, snd_privacyMechanismJointSY,
    Measure.prod_comp_right, privacyMechanismJointSY_def, mutualInfo_def]
  exact klDiv_comp_right_le ρ (ρ.fst.prod ρ.snd) (Kernel.id ∥ₖ κ)

/-- When `ρ = (μX ⊗ₘ η).map Prod.swap`, `privacyMechanismJointSY ρ κ` equals
`(η ∥ₖ Kernel.id) ∘ₘ (μX ⊗ₘ κ)`. -/
theorem privacyMechanismJointSY_map_swap_compProd (μX : Measure X) (η : Kernel X S)
    (κ : Kernel X Y) [SFinite μX] [IsSFiniteKernel η] [IsSFiniteKernel κ] :
    privacyMechanismJointSY ((μX ⊗ₘ η).map Prod.swap) κ = (η ∥ₖ Kernel.id) ∘ₘ (μX ⊗ₘ κ) := by
  rw [privacyMechanismJointSY_def, Measure.compProd_eq_comp_prod μX η,
    Measure.compProd_eq_comp_prod μX κ, ← Measure.deterministic_comp_eq_map measurable_swap,
    ← Kernel.swap, Measure.comp_assoc (κ := Kernel.id ×ₖ η), Kernel.swap_prod,
    Measure.comp_assoc, Kernel.parallelComp_comp_prod, Kernel.id_comp, Kernel.comp_id,
    Measure.comp_assoc, Kernel.parallelComp_comp_prod, Kernel.comp_id, Kernel.id_comp]

/-- **Data processing inequality along $S \to X \to Y$ (utility upper bound on privacy leakage)**:
when $(S, X)$ has law `(μX ⊗ₘ η).map Prod.swap`, privacy leakage $I(S; Y)$ never exceeds retained
data utility $I(X; Y) = I(\mu_X \otimes_m \kappa)$. -/
theorem mutualInfo_privacyMechanismJointSY_le_utility (μX : Measure X) (η : Kernel X S)
    (κ : Kernel X Y) [IsProbabilityMeasure μX] [IsMarkovKernel η] [IsMarkovKernel κ] :
    mutualInfo (privacyMechanismJointSY ((μX ⊗ₘ η).map Prod.swap) κ) ≤
      mutualInfo (μX ⊗ₘ κ) := by
  have hfst : ((μX ⊗ₘ η).map Prod.swap).fst = η ∘ₘ (μX ⊗ₘ κ).fst := by
    rw [Measure.fst_map_swap, Measure.snd_compProd, Measure.fst_compProd]
  have hsnd : κ ∘ₘ ((μX ⊗ₘ η).map Prod.swap).snd = (μX ⊗ₘ κ).snd := by
    rw [Measure.snd_map_swap, Measure.fst_compProd, Measure.snd_compProd]
  rw [mutualInfo_def, fst_privacyMechanismJointSY, snd_privacyMechanismJointSY,
    hfst, hsnd, Measure.prod_comp_left, privacyMechanismJointSY_map_swap_compProd, mutualInfo_def]
  exact klDiv_comp_right_le (μX ⊗ₘ κ) ((μX ⊗ₘ κ).fst.prod (μX ⊗ₘ κ).snd) (η ∥ₖ Kernel.id)

/-- **Data processing inequality along $S \to X \to Y$ (general Standard Borel utility bound)**:
for any probability measure `ρ : Measure (S × X)` on a nonempty Standard Borel space `S` and any
Markov kernel `κ : Kernel X Y`, privacy leakage $I(S; Y)$ never exceeds retained utility $I(X; Y)$.
-/
theorem mutualInfo_privacyMechanismJointSY_le_utility_of_standardBorel [StandardBorelSpace S]
    [Nonempty S] (ρ : Measure (S × X)) (κ : Kernel X Y) [IsProbabilityMeasure ρ]
    [IsMarkovKernel κ] :
    mutualInfo (privacyMechanismJointSY ρ κ) ≤ mutualInfo (privacyMechanismJointXY ρ κ) := by
  have hdis : ((ρ.map Prod.swap).fst ⊗ₘ (ρ.map Prod.swap).condKernel).map Prod.swap = ρ := by
    rw [Measure.disintegrate, Measure.map_map measurable_swap measurable_swap]
    simp
  have hfst_swap : (ρ.map Prod.swap).fst = ρ.snd := Measure.fst_map_swap
  rw [privacyMechanismJointXY_def, ← hfst_swap]
  conv_lhs => rw [← hdis]
  exact mutualInfo_privacyMechanismJointSY_le_utility
    (ρ.map Prod.swap).fst (ρ.map Prod.swap).condKernel κ

/-- Under a constant kernel `Kernel.const X ν`, `privacyMechanismJointSY` factors as
`ρ.fst.prod ν`. -/
@[simp, grind =]
theorem privacyMechanismJointSY_const (ρ : Measure (S × X)) (ν : Measure Y)
    [SFinite ρ] [SFinite ν] :
    privacyMechanismJointSY ρ (Kernel.const X ν) = ρ.fst.prod ν := by
  have hker : (Kernel.id ∥ₖ Kernel.const X ν : Kernel (S × X) (S × Y)) =
      (Kernel.id ×ₖ Kernel.const S ν) ∘ₖ
        Kernel.deterministic (Prod.fst : S × X → S) measurable_fst := by
    rw [Kernel.comp_deterministic_eq_comap]; ext sx : 1
    rw [Kernel.parallelComp_apply, Kernel.comap_apply, Kernel.prod_apply, Kernel.const_apply,
      Kernel.const_apply]
  rw [privacyMechanismJointSY_def, hker, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map, ← Measure.fst, ← Measure.compProd_eq_comp_prod,
    Measure.compProd_const]

/-- An input-independent constant privacy mechanism `Kernel.const X ν` yields zero privacy leakage
$I(S; Y) = 0$. -/
theorem mutualInfo_privacyMechanismJointSY_const (ρ : Measure (S × X)) (ν : Measure Y)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] :
    mutualInfo (privacyMechanismJointSY ρ (Kernel.const X ν)) = 0 := by
  rw [privacyMechanismJointSY_const, mutualInfo_prod]

end MeasureMarkovChain

/-! ### Measure-Theoretic Primal Privacy Funnel -/

section MeasurePrimalPrivacyFunnel

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]

/-- Set of Markov privacy kernels `κ : Kernel X Y` meeting distortion budget
$\mathbb{E}_{P_{X,Y}}[d(X, Y)] \le D$. -/
def distortionFeasibleKernels (ρ : Measure (S × X)) (d : X → Y → ℝ≥0∞) (D : ℝ≥0∞) :
    Set (Kernel X Y) :=
  {κ : Kernel X Y | IsMarkovKernel κ ∧ ∫⁻ z, d z.1 z.2 ∂(privacyMechanismJointXY ρ κ) ≤ D}

/-- Definitional unfolding of `distortionFeasibleKernels`. -/
lemma distortionFeasibleKernels_def (ρ : Measure (S × X)) (d : X → Y → ℝ≥0∞) (D : ℝ≥0∞) :
    distortionFeasibleKernels ρ d D =
      {κ : Kernel X Y | IsMarkovKernel κ ∧ ∫⁻ z, d z.1 z.2 ∂(privacyMechanismJointXY ρ κ) ≤ D} :=
  by rfl

/-- Increasing the distortion budget `D₁ ≤ D₂` enlarges `distortionFeasibleKernels`. -/
theorem distortionFeasibleKernels_mono (ρ : Measure (S × X)) (d : X → Y → ℝ≥0∞) {D₁ D₂ : ℝ≥0∞}
    (hD : D₁ ≤ D₂) : distortionFeasibleKernels ρ d D₁ ⊆ distortionFeasibleKernels ρ d D₂ :=
  fun _ hκ ↦ ⟨hκ.1, hκ.2.trans hD⟩

/-- **Measure-theoretic Primal Privacy Funnel**:
$\inf_{P_{Y \mid X} : \mathbb{E}_{P_{X,Y}}[d(X, Y)] \le D} I(S; Y) \in [0, \infty]$. -/
def measurePrimalPrivacyFunnel (ρ : Measure (S × X)) (d : X → Y → ℝ≥0∞) (D : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ κ ∈ distortionFeasibleKernels ρ d D, mutualInfo (privacyMechanismJointSY ρ κ)

/-- Definitional unfolding of `measurePrimalPrivacyFunnel`. -/
lemma measurePrimalPrivacyFunnel_def (ρ : Measure (S × X)) (d : X → Y → ℝ≥0∞) (D : ℝ≥0∞) :
    measurePrimalPrivacyFunnel ρ d D =
      ⨅ κ ∈ distortionFeasibleKernels ρ d D, mutualInfo (privacyMechanismJointSY ρ κ) := by rfl

/-- **Distortion antitonicity of the measure-theoretic primal privacy funnel** for `D₁ ≤ D₂`. -/
theorem measurePrimalPrivacyFunnel_anti (ρ : Measure (S × X)) (d : X → Y → ℝ≥0∞) {D₁ D₂ : ℝ≥0∞}
    (hD : D₁ ≤ D₂) :
    measurePrimalPrivacyFunnel ρ d D₂ ≤ measurePrimalPrivacyFunnel ρ d D₁ := by
  rw [measurePrimalPrivacyFunnel_def, measurePrimalPrivacyFunnel_def]
  exact biInf_mono (distortionFeasibleKernels_mono ρ d hD)

/-- **Source mutual information upper bound on the measure-theoretic primal privacy funnel**:
whenever `distortionFeasibleKernels ρ d D` is nonempty, `measurePrimalPrivacyFunnel ρ d D` never
exceeds the source mutual information `mutualInfo ρ`. -/
theorem measurePrimalPrivacyFunnel_le_source (ρ : Measure (S × X)) (d : X → Y → ℝ≥0∞)
    (D : ℝ≥0∞) [IsProbabilityMeasure ρ]
    (hne : (distortionFeasibleKernels ρ d D).Nonempty) :
    measurePrimalPrivacyFunnel ρ d D ≤ mutualInfo ρ := by
  obtain ⟨κ, hκ⟩ := hne
  have : IsMarkovKernel κ := hκ.1
  rw [measurePrimalPrivacyFunnel_def]
  exact (biInf_le _ hκ).trans (mutualInfo_privacyMechanismJointSY_le_source ρ κ)

end MeasurePrimalPrivacyFunnel

/-! ### Discrete Markov Chain $S \to X \to Y$ and Primal Privacy Funnel -/

section DiscreteMarkovChainAndPrivacyFunnel

variable {S X Y : Type*}

/-- Induced discrete joint PMF of $(S, Y)$ under $S \to X \to Y$ generated by `pSX : PMF (S × X)`
and `W : DiscreteChannel X Y`. -/
def discretePrivacyJointSY (pSX : PMF (S × X)) (W : DiscreteChannel X Y) : PMF (S × Y) :=
  pSX.bind fun sx ↦ (W sx.2).map (Prod.mk sx.1)

/-- Definitional unfolding of `discretePrivacyJointSY`. -/
lemma discretePrivacyJointSY_def (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    discretePrivacyJointSY pSX W = pSX.bind fun sx ↦ (W sx.2).map (Prod.mk sx.1) := by rfl

/-- On a finite alphabet `X`, `discretePrivacyJointSY pSX W (s, y) = ∑ x : X, pSX (s, x) * W x y`.
-/
@[simp, grind =]
theorem discretePrivacyJointSY_apply [Fintype X] (pSX : PMF (S × X)) (W : DiscreteChannel X Y)
    (s : S) (y : Y) :
    discretePrivacyJointSY pSX W (s, y) = ∑ x : X, pSX (s, x) * W x y := by
  classical
  rw [discretePrivacyJointSY_def, PMF.bind_apply, tsum_prod', tsum_eq_single s]
  · rw [tsum_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1; rw [PMF.map_apply, tsum_eq_single y] <;> [simp; (intro y' hy'; simp [hy'.symm])]
  · intro s' hs'
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hs'.symm], mul_zero]

/-- Product-element evaluation of `discretePrivacyJointSY pSX W` at `z : S × Y`. -/
theorem discretePrivacyJointSY_apply_prod [Fintype X] (pSX : PMF (S × X))
    (W : DiscreteChannel X Y) (z : S × Y) :
    discretePrivacyJointSY pSX W z = ∑ x : X, pSX (z.1, x) * W x z.2 :=
  discretePrivacyJointSY_apply pSX W z.1 z.2

/-- First marginal of `discretePrivacyJointSY pSX W` on $S$ equals `pSX.map Prod.fst`. -/
@[simp, grind =]
theorem map_fst_discretePrivacyJointSY (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    (discretePrivacyJointSY pSX W).map Prod.fst = pSX.map Prod.fst := by
  rw [discretePrivacyJointSY_def, PMF.map_bind]
  have hrow : (fun sx : S × X ↦ ((W sx.2).map (Prod.mk sx.1)).map Prod.fst) =
      (PMF.pure ∘ Prod.fst) := funext fun sx ↦ by
    rw [PMF.map_comp, show Prod.fst ∘ Prod.mk sx.1 = Function.const Y sx.1 from rfl,
      PMF.map_const, Function.comp_apply]
  rw [hrow, ← PMF.bind_map, PMF.bind_pure]

/-- Second marginal of `discretePrivacyJointSY pSX W` on $Y$ equals
`channelOutputPMF (pSX.map Prod.snd) W`. -/
@[simp, grind =]
theorem map_snd_discretePrivacyJointSY (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    (discretePrivacyJointSY pSX W).map Prod.snd = channelOutputPMF (pSX.map Prod.snd) W := by
  rw [discretePrivacyJointSY_def, PMF.map_bind, channelOutputPMF_def, PMF.bind_map]
  congr 1; funext sx
  rw [PMF.map_comp, show Prod.snd ∘ Prod.mk sx.1 = (id : Y → Y) from rfl, PMF.map_id,
    Function.comp_apply]

/-- Linearity of `discretePrivacyJointSY` in convex mixtures of discrete privacy channels. -/
theorem discretePrivacyJointSY_channelMix {a b : ℝ≥0} (hab : a + b = 1)
    (pSX : PMF (S × X)) (W₁ W₂ : DiscreteChannel X Y) :
    discretePrivacyJointSY pSX (channelMix hab W₁ W₂) =
      (discretePrivacyJointSY pSX W₁).mix hab (discretePrivacyJointSY pSX W₂) := by
  classical
  ext z
  have hmap : ∀ sx : S × X,
      ((W₁ sx.2).mix hab (W₂ sx.2)).map (Prod.mk sx.1) z =
        (a : ℝ≥0∞) * (W₁ sx.2).map (Prod.mk sx.1) z +
          (b : ℝ≥0∞) * (W₂ sx.2).map (Prod.mk sx.1) z := fun sx ↦ by
    rw [PMF.map_apply, PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_left, ← tsum_add]
    exact tsum_congr fun y ↦ by split_ifs <;> simp [PMF.mix_apply]
  simp only [discretePrivacyJointSY_def, PMF.bind_apply, channelMix_apply, hmap, PMF.mix_apply,
    mul_add, mul_left_comm (pSX _), tsum_add, ENNReal.tsum_mul_left]

/-- When $S = X$ with diagonal joint prior `pX.map (fun x ↦ (x, x))`, `discretePrivacyJointSY`
reduces to `channelJointPMF pX W`. -/
@[simp, grind =]
theorem discretePrivacyJointSY_diag (pX : PMF X) (W : DiscreteChannel X Y) :
    discretePrivacyJointSY (pX.map fun x ↦ (x, x)) W = channelJointPMF pX W := by
  rw [discretePrivacyJointSY_def, PMF.bind_map, channelJointPMF_def]; rfl

private lemma fst_toMeasure_discretePrivacyJointSY [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    (discretePrivacyJointSY pSX W).toMeasure.fst = (pSX.map Prod.fst).toMeasure := by
  rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_discretePrivacyJointSY]

private lemma snd_toMeasure_discretePrivacyJointSY [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    (discretePrivacyJointSY pSX W).toMeasure.snd =
      (channelOutputPMF (pSX.map Prod.snd) W).toMeasure := by
  rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, map_snd_discretePrivacyJointSY]

private lemma map_snd_diag (pX : PMF X) : (pX.map fun x ↦ (x, x)).map Prod.snd = pX := by
  rw [PMF.map_comp, show (Prod.snd ∘ fun x : X ↦ (x, x)) = id from rfl, PMF.map_id]

private lemma log_two_pos_pf : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Discrete privacy leakage $I(S; Y)$ (in nats) on measurable spaces `S` and `Y`. -/
def discretePrivacyLeakageNat [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) : ℝ :=
  (mutualInfo (discretePrivacyJointSY pSX W).toMeasure).toReal

/-- Definitional unfolding of `discretePrivacyLeakageNat`. -/
lemma discretePrivacyLeakageNat_def [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    discretePrivacyLeakageNat pSX W =
      (mutualInfo (discretePrivacyJointSY pSX W).toMeasure).toReal := by rfl

/-- Base-$2$ discrete privacy leakage $I(S; Y)$ (in bits) induced by `pSX` and `W`. -/
def discretePrivacyLeakageBit [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) : ℝ :=
  discretePrivacyLeakageNat pSX W / Real.log 2

/-- Definitional unfolding of `discretePrivacyLeakageBit`. -/
lemma discretePrivacyLeakageBit_def [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    discretePrivacyLeakageBit pSX W = discretePrivacyLeakageNat pSX W / Real.log 2 := by rfl

/-- Conversion `discretePrivacyLeakageNat pSX W = Real.log 2 * discretePrivacyLeakageBit pSX W`. -/
theorem discretePrivacyLeakageNat_eq_log_two_mul_bit [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    discretePrivacyLeakageNat pSX W = Real.log 2 * discretePrivacyLeakageBit pSX W := by
  rw [discretePrivacyLeakageBit_def, mul_div_cancel₀ _ log_two_pos_pf.ne']

/-- Discrete privacy leakage is always nonnegative: `0 ≤ discretePrivacyLeakageNat pSX W`. -/
theorem discretePrivacyLeakageNat_nonneg [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    0 ≤ discretePrivacyLeakageNat pSX W := by
  rw [discretePrivacyLeakageNat_def]; exact ENNReal.toReal_nonneg

/-- Discrete privacy leakage never exceeds `pmfShannonEntropyReal (pSX.map Prod.fst)`. -/
theorem discretePrivacyLeakageNat_le_pmfShannonEntropyReal_fst [Fintype S] [Finite Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    discretePrivacyLeakageNat pSX W ≤ pmfShannonEntropyReal (pSX.map Prod.fst) := by
  let _ : Fintype Y := Fintype.ofFinite Y
  let ρ := (discretePrivacyJointSY pSX W).toMeasure
  have hfst : ρ.fst = (pSX.map Prod.fst).toMeasure := fst_toMeasure_discretePrivacyJointSY pSX W
  rw [discretePrivacyLeakageNat_def]
  linarith [toReal_mutualInfo_eq ρ, shannonEntropyReal_eq_snd_add_condEntropyReal ρ,
    condEntropyReal_nonneg ρ, hfst ▸ shannonEntropyReal_toMeasure (pSX.map Prod.fst)]

/-- Discrete privacy leakage never exceeds
`pmfShannonEntropyReal (channelOutputPMF (pSX.map Prod.snd) W)`. -/
theorem discretePrivacyLeakageNat_le_pmfShannonEntropyReal_snd [Finite S] [Fintype Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    discretePrivacyLeakageNat pSX W ≤
      pmfShannonEntropyReal (channelOutputPMF (pSX.map Prod.snd) W) := by
  let _ : Fintype S := Fintype.ofFinite S
  let ρ := (discretePrivacyJointSY pSX W).toMeasure
  have hsnd : ρ.snd = (channelOutputPMF (pSX.map Prod.snd) W).toMeasure :=
    snd_toMeasure_discretePrivacyJointSY pSX W
  rw [discretePrivacyLeakageNat_def]
  linarith [toReal_mutualInfo_eq ρ, shannonEntropyReal_eq_fst_add_condEntropyReal_swap ρ,
    condEntropyReal_nonneg (ρ.map Prod.swap),
    hsnd ▸ shannonEntropyReal_toMeasure (channelOutputPMF (pSX.map Prod.snd) W)]

/-- A constant deterministic privacy mechanism `fun _ ↦ PMF.pure y₀` leaks zero information. -/
@[simp]
theorem discretePrivacyLeakageNat_const_pure [Finite S] [Finite Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pSX : PMF (S × X)) (y₀ : Y) :
    discretePrivacyLeakageNat pSX (fun _ ↦ PMF.pure y₀) = 0 := by
  let _ : Fintype Y := Fintype.ofFinite Y
  refine le_antisymm ?_ (discretePrivacyLeakageNat_nonneg pSX _)
  refine (discretePrivacyLeakageNat_le_pmfShannonEntropyReal_snd pSX _).trans_eq ?_
  have hout : channelOutputPMF (pSX.map Prod.snd) (fun _ ↦ PMF.pure y₀) = PMF.pure y₀ := by
    ext y; simp only [channelOutputPMF_def, PMF.bind_const]
  rw [hout, pmfShannonEntropyReal_pure]

/-- **Convexity of discrete privacy leakage in the privacy mechanism `W`** under `channelMix`. -/
theorem discretePrivacyLeakageNat_channelMix_le [Finite S] [Finite Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {a b : ℝ≥0} (hab : a + b = 1) (pSX : PMF (S × X)) (W₁ W₂ : DiscreteChannel X Y) :
    discretePrivacyLeakageNat pSX (channelMix hab W₁ W₂) ≤
      (a : ℝ) * discretePrivacyLeakageNat pSX W₁ +
        (b : ℝ) * discretePrivacyLeakageNat pSX W₂ := by
  let ρ₁ := (discretePrivacyJointSY pSX W₁).toMeasure
  let ρ₂ := (discretePrivacyJointSY pSX W₂).toMeasure
  let ρ := (discretePrivacyJointSY pSX (channelMix hab W₁ W₂)).toMeasure
  have hρ : ρ = a • ρ₁ + b • ρ₂ := by
    dsimp only [ρ, ρ₁, ρ₂]; rw [discretePrivacyJointSY_channelMix, PMF.toMeasure_mix]
  have hprod : ρ.fst.prod ρ.snd = a • (ρ₁.fst.prod ρ₁.snd) + b • (ρ₂.fst.prod ρ₂.snd) := by
    dsimp only [ρ, ρ₁, ρ₂]
    rw [fst_toMeasure_discretePrivacyJointSY, fst_toMeasure_discretePrivacyJointSY,
      fst_toMeasure_discretePrivacyJointSY, snd_toMeasure_discretePrivacyJointSY,
      snd_toMeasure_discretePrivacyJointSY, snd_toMeasure_discretePrivacyJointSY,
      channelOutputPMF_channelMix, PMF.toMeasure_mix, Measure.prod_add, Measure.prod_smul_right,
      Measure.prod_smul_right]
  have hkl : mutualInfo ρ ≤ a * mutualInfo ρ₁ + b * mutualInfo ρ₂ := by
    rw [mutualInfo_def, mutualInfo_def, mutualInfo_def, hprod, hρ]
    exact klDiv_smul_add_smul_le_add hab
  have hfin₁ : mutualInfo ρ₁ ≠ ∞ := mutualInfo_ne_top_of_fintype ρ₁
  have hfin₂ : mutualInfo ρ₂ ≠ ∞ := mutualInfo_ne_top_of_fintype ρ₂
  have htop : (a : ℝ≥0∞) * mutualInfo ρ₁ + (b : ℝ≥0∞) * mutualInfo ρ₂ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₁,
      ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₂⟩
  have hle := ENNReal.toReal_mono htop hkl
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₁)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₂), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.coe_toReal] at hle

/-- Under diagonal correlation $S = X$, `discretePrivacyLeakageNat` equals
`channelMutualInfoNat pX W`. -/
@[simp, grind =]
theorem discretePrivacyLeakageNat_diag [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pX : PMF X) (W : DiscreteChannel X Y) :
    discretePrivacyLeakageNat (pX.map fun x ↦ (x, x)) W = channelMutualInfoNat pX W := by
  rw [discretePrivacyLeakageNat_def, discretePrivacyJointSY_diag,
    toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat]

/-- Discrete data utility $I(X; Y)$ (in nats) retained by `W` under `pSX`. -/
def discreteDataUtilityNat [Fintype X] [Fintype Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) : ℝ :=
  channelMutualInfoNat (pSX.map Prod.snd) W

/-- Definitional unfolding of `discreteDataUtilityNat`. -/
lemma discreteDataUtilityNat_def [Fintype X] [Fintype Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    discreteDataUtilityNat pSX W = channelMutualInfoNat (pSX.map Prod.snd) W := by rfl

/-- Base-$2$ discrete data utility $I(X; Y)$ (in bits) retained by `W` under `pSX`. -/
def discreteDataUtilityBit [Fintype X] [Fintype Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) : ℝ :=
  channelMutualInfo (pSX.map Prod.snd) W

/-- Definitional unfolding of `discreteDataUtilityBit`. -/
lemma discreteDataUtilityBit_def [Fintype X] [Fintype Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    discreteDataUtilityBit pSX W = channelMutualInfo (pSX.map Prod.snd) W := by rfl

/-- Conversion `discreteDataUtilityNat pSX W = Real.log 2 * discreteDataUtilityBit pSX W`. -/
theorem discreteDataUtilityNat_eq_log_two_mul_bit [Fintype X] [Fintype Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    discreteDataUtilityNat pSX W = Real.log 2 * discreteDataUtilityBit pSX W := by
  rw [discreteDataUtilityNat_def, discreteDataUtilityBit_def]
  exact channelMutualInfoNat_eq_log_two_mul_channelMutualInfo (pSX.map Prod.snd) W

/-- Discrete data utility is always nonnegative: `0 ≤ discreteDataUtilityNat pSX W`. -/
theorem discreteDataUtilityNat_nonneg [Fintype X] [Fintype Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    0 ≤ discreteDataUtilityNat pSX W := by
  rw [discreteDataUtilityNat_def]
  exact channelMutualInfoNat_nonneg (pSX.map Prod.snd) W

/-- Discrete data utility never exceeds `pmfShannonEntropyReal (pSX.map Prod.snd)`. -/
theorem discreteDataUtilityNat_le_pmfShannonEntropyReal [Fintype X] [Fintype Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    discreteDataUtilityNat pSX W ≤ pmfShannonEntropyReal (pSX.map Prod.snd) := by
  rw [discreteDataUtilityNat_def]
  exact channelMutualInfoNat_le_pmfShannonEntropyReal (pSX.map Prod.snd) W

/-- A constant deterministic privacy mechanism `fun _ ↦ PMF.pure y₀` retains zero data utility. -/
@[simp]
theorem discreteDataUtilityNat_const_pure [Fintype X] [Fintype Y]
    (pSX : PMF (S × X)) (y₀ : Y) :
    discreteDataUtilityNat pSX (fun _ ↦ PMF.pure y₀) = 0 := by
  have hout : channelOutputPMF (pSX.map Prod.snd) (fun _ ↦ PMF.pure y₀) = PMF.pure y₀ := by
    ext y; simp only [channelOutputPMF_def, PMF.bind_const]
  rw [discreteDataUtilityNat_def, channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hout]
  simp [pmfShannonEntropyReal_pure]

/-- Convexity of discrete data utility in the privacy mechanism `W` under `channelMix`. -/
theorem discreteDataUtilityNat_channelMix_le [Fintype X] [Fintype Y] {a b : ℝ≥0} (hab : a + b = 1)
    (pSX : PMF (S × X)) (W₁ W₂ : DiscreteChannel X Y) :
    discreteDataUtilityNat pSX (channelMix hab W₁ W₂) ≤
      (a : ℝ) * discreteDataUtilityNat pSX W₁ + (b : ℝ) * discreteDataUtilityNat pSX W₂ := by
  rw [discreteDataUtilityNat_def, discreteDataUtilityNat_def, discreteDataUtilityNat_def]
  exact channelMutualInfoNat_channelMix_le hab (pSX.map Prod.snd) W₁ W₂

/-- Under diagonal correlation $S = X$, `discreteDataUtilityNat` equals
`channelMutualInfoNat pX W`. -/
@[simp, grind =]
theorem discreteDataUtilityNat_diag [Fintype X] [Fintype Y]
    (pX : PMF X) (W : DiscreteChannel X Y) :
    discreteDataUtilityNat (pX.map fun x ↦ (x, x)) W = channelMutualInfoNat pX W := by
  rw [discreteDataUtilityNat_def, map_snd_diag]

/-- **Discrete Primal Privacy Funnel**: minimum privacy leakage
$\inf_{P_{Y \mid X} : \mathbb{E}_{P_{X,Y}}[d(X,Y)] \le D} I(S; Y)$ over distortion-`D`-feasible
discrete privacy channels. -/
def primalPrivacyFunnel [Fintype X] [Fintype Y] [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (d : X → Y → ℝ) (D : ℝ) : ℝ :=
  sInf (discretePrivacyLeakageNat pSX '' rdFeasibleChannels (pSX.map Prod.snd) d D)

/-- Definitional unfolding of `primalPrivacyFunnel`. -/
lemma primalPrivacyFunnel_def [Fintype X] [Fintype Y] [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (d : X → Y → ℝ) (D : ℝ) :
    primalPrivacyFunnel pSX d D =
      sInf (discretePrivacyLeakageNat pSX '' rdFeasibleChannels (pSX.map Prod.snd) d D) := by rfl

/-- The image of any set of discrete channels under `discretePrivacyLeakageNat pSX` is bounded
below by `0`. -/
theorem bddBelow_image_discretePrivacyLeakageNat [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (𝓐 : Set (DiscreteChannel X Y)) :
    BddBelow (discretePrivacyLeakageNat pSX '' 𝓐) :=
  ⟨0, by rintro _ ⟨W, _, rfl⟩; exact discretePrivacyLeakageNat_nonneg pSX W⟩

/-- Every distortion-`D`-feasible privacy mapping bounds `primalPrivacyFunnel pSX d D` from above.
-/
theorem primalPrivacyFunnel_le_of_mem_rdFeasibleChannels [Fintype X] [Fintype Y]
    [MeasurableSpace S] [MeasurableSpace Y] {pSX : PMF (S × X)} {d : X → Y → ℝ}
    {D : ℝ} {W : DiscreteChannel X Y} (hW : W ∈ rdFeasibleChannels (pSX.map Prod.snd) d D) :
    primalPrivacyFunnel pSX d D ≤ discretePrivacyLeakageNat pSX W := by
  rw [primalPrivacyFunnel_def]
  exact csInf_le (bddBelow_image_discretePrivacyLeakageNat pSX _) ⟨W, hW, rfl⟩

/-- Nonnegativity of `primalPrivacyFunnel pSX d D`. -/
theorem primalPrivacyFunnel_nonneg [Fintype X] [Fintype Y] [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (d : X → Y → ℝ) (D : ℝ) :
    0 ≤ primalPrivacyFunnel pSX d D := by
  rw [primalPrivacyFunnel_def]
  rcases Set.eq_empty_or_nonempty (rdFeasibleChannels (pSX.map Prod.snd) d D) with hemp | hne
  · simp [hemp]
  · exact le_csInf (hne.image _)
      (by rintro _ ⟨W, _, rfl⟩; exact discretePrivacyLeakageNat_nonneg pSX W)

/-- **Distortion antitonicity of the discrete primal privacy funnel** for `D₁ ≤ D₂`. -/
theorem primalPrivacyFunnel_anti [Fintype X] [Fintype Y] [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (d : X → Y → ℝ) {D₁ D₂ : ℝ}
    (hne : (rdFeasibleChannels (pSX.map Prod.snd) d D₁).Nonempty) (hD : D₁ ≤ D₂) :
    primalPrivacyFunnel pSX d D₂ ≤ primalPrivacyFunnel pSX d D₁ := by
  rw [primalPrivacyFunnel_def, primalPrivacyFunnel_def]
  exact csInf_le_csInf (bddBelow_image_discretePrivacyLeakageNat pSX _) (hne.image _)
    (Set.image_mono (rdFeasibleChannels_mono (pSX.map Prod.snd) d hD))

/-- **Reduction of the primal privacy funnel to Shannon's rate-distortion function** when $S = X$.
-/
@[simp, grind =]
theorem primalPrivacyFunnel_diag_eq_rateDistortion [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pX : PMF X) (d : X → Y → ℝ) (D : ℝ) :
    primalPrivacyFunnel (pX.map fun x ↦ (x, x)) d D = rateDistortion pX d D := by
  have hfun : discretePrivacyLeakageNat (Y := Y) (pX.map fun x ↦ (x, x)) =
      channelMutualInfoNat pX := funext fun W ↦ discretePrivacyLeakageNat_diag pX W
  rw [primalPrivacyFunnel_def, map_snd_diag, hfun, rateDistortion_def]

/-- **Mixture convexity inequality for `primalPrivacyFunnel`**: for `a, b : ℝ≥0` with `a + b = 1`
and feasible distortion budgets `D₁, D₂`,
$P(p_{S,X}, d, a D_1 + b D_2) \le a\, P(p_{S,X}, d, D_1) + b\, P(p_{S,X}, d, D_2)$. -/
theorem primalPrivacyFunnel_mix_le [Finite S] [Fintype X] [Fintype Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pSX : PMF (S × X)) (d : X → Y → ℝ) {D₁ D₂ : ℝ}
    (hne₁ : (rdFeasibleChannels (pSX.map Prod.snd) d D₁).Nonempty)
    (hne₂ : (rdFeasibleChannels (pSX.map Prod.snd) d D₂).Nonempty)
    {a b : ℝ≥0} (hab : a + b = 1) :
    primalPrivacyFunnel pSX d ((a : ℝ) * D₁ + (b : ℝ) * D₂) ≤
      (a : ℝ) * primalPrivacyFunnel pSX d D₁ + (b : ℝ) * primalPrivacyFunnel pSX d D₂ := by
  have hpair : ∀ (W₁ W₂ : DiscreteChannel X Y),
      W₁ ∈ rdFeasibleChannels (pSX.map Prod.snd) d D₁ →
      W₂ ∈ rdFeasibleChannels (pSX.map Prod.snd) d D₂ →
        primalPrivacyFunnel pSX d ((a : ℝ) * D₁ + (b : ℝ) * D₂) ≤
          (a : ℝ) * discretePrivacyLeakageNat pSX W₁ +
            (b : ℝ) * discretePrivacyLeakageNat pSX W₂ :=
    fun W₁ W₂ hW₁ hW₂ ↦
      (primalPrivacyFunnel_le_of_mem_rdFeasibleChannels
        (channelMix_mem_rdFeasibleChannels hab hW₁ hW₂)).trans
        (discretePrivacyLeakageNat_channelMix_le hab pSX W₁ W₂)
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
  have hstep1 : ∀ (W₂ : DiscreteChannel X Y), W₂ ∈ rdFeasibleChannels (pSX.map Prod.snd) d D₂ →
      primalPrivacyFunnel pSX d ((a : ℝ) * D₁ + (b : ℝ) * D₂) ≤
        (a : ℝ) * primalPrivacyFunnel pSX d D₁ +
          (b : ℝ) * discretePrivacyLeakageNat pSX W₂ := by
    intro W₂ hW₂
    have hdiv :
        (primalPrivacyFunnel pSX d ((a : ℝ) * D₁ + (b : ℝ) * D₂) -
            (b : ℝ) * discretePrivacyLeakageNat pSX W₂) / (a : ℝ) ≤
          primalPrivacyFunnel pSX d D₁ := by
      rw [primalPrivacyFunnel_def]
      refine le_csInf (hne₁.image _) ?_
      rintro _ ⟨W₁, hW₁, rfl⟩
      rw [div_le_iff₀ ha_pos]
      have hp := hpair W₁ W₂ hW₁ hW₂
      rw [primalPrivacyFunnel_def] at hp
      linarith [show discretePrivacyLeakageNat pSX W₁ * (a : ℝ) =
        (a : ℝ) * discretePrivacyLeakageNat pSX W₁ from mul_comm _ _]
    rw [div_le_iff₀ ha_pos] at hdiv
    linarith [show primalPrivacyFunnel pSX d D₁ * (a : ℝ) =
      (a : ℝ) * primalPrivacyFunnel pSX d D₁ from mul_comm _ _]
  have hstep2 :
      (primalPrivacyFunnel pSX d ((a : ℝ) * D₁ + (b : ℝ) * D₂) -
          (a : ℝ) * primalPrivacyFunnel pSX d D₁) / (b : ℝ) ≤
        primalPrivacyFunnel pSX d D₂ := by
    rw [primalPrivacyFunnel_def]
    refine le_csInf (hne₂.image _) ?_
    rintro _ ⟨W₂, hW₂, rfl⟩
    rw [div_le_iff₀ hb_pos]
    have hp := hstep1 W₂ hW₂
    rw [primalPrivacyFunnel_def] at hp
    linarith [show discretePrivacyLeakageNat pSX W₂ * (b : ℝ) =
      (b : ℝ) * discretePrivacyLeakageNat pSX W₂ from mul_comm _ _]
  rw [div_le_iff₀ hb_pos] at hstep2
  linarith [show primalPrivacyFunnel pSX d D₂ * (b : ℝ) =
    (b : ℝ) * primalPrivacyFunnel pSX d D₂ from mul_comm _ _]

/-- **Convexity of the discrete primal privacy funnel** `primalPrivacyFunnel pSX d` on its
feasible distortion domain `{D : ℝ | (rdFeasibleChannels (pSX.map Prod.snd) d D).Nonempty}`. -/
theorem convexOn_primalPrivacyFunnel [Finite S] [Fintype X] [Fintype Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pSX : PMF (S × X)) (d : X → Y → ℝ) :
    ConvexOn ℝ {D : ℝ | (rdFeasibleChannels (pSX.map Prod.snd) d D).Nonempty}
      (primalPrivacyFunnel pSX d) := by
  refine ⟨?_, ?_⟩
  · rintro D₁ ⟨W₁, hW₁⟩ D₂ ⟨W₂, hW₂⟩ a b ha hb hab
    let a' : ℝ≥0 := ⟨a, ha⟩
    let b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := NNReal.eq hab
    exact ⟨channelMix hab' W₁ W₂, channelMix_mem_rdFeasibleChannels hab' hW₁ hW₂⟩
  · rintro D₁ hne₁ D₂ hne₂ a b ha hb hab
    let a' : ℝ≥0 := ⟨a, ha⟩
    let b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := NNReal.eq hab
    exact primalPrivacyFunnel_mix_le pSX d hne₁ hne₂ hab'

private theorem rateDistortion_hamming_bool_zero_eq (p : PMF Bool) :
    rateDistortion p (hammingDistortion Bool) 0 = pmfShannonEntropyReal p := by
  let W₀ : DiscreteChannel Bool Bool := fun x ↦ PMF.pure x
  have hW₀_feas : W₀ ∈ rdFeasibleChannels p (hammingDistortion Bool) 0 := by
    rw [mem_rdFeasibleChannels_iff, expectedDistortion_idChannel]
    simp
  refine le_antisymm ?_ ?_
  · exact (rateDistortion_zero_le hW₀_feas).trans_eq (channelMutualInfoNat_idChannel p)
  · rw [rateDistortion_def]
    refine le_csInf ⟨_, ⟨W₀, hW₀_feas, rfl⟩⟩ ?_
    rintro _ ⟨W, hW, rfl⟩
    rw [mem_rdFeasibleChannels_iff, expectedDistortion_def, Fintype.sum_bool] at hW
    simp only [Fintype.sum_bool, hammingDistortion_self, hammingDistortion_of_ne, ne_eq,
      Bool.true_eq_false, not_false_eq_true, Bool.false_eq_true, mul_zero, mul_one,
      zero_add, add_zero] at hW
    have h1 : 0 ≤ (p true).toReal * (W true false).toReal :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have h2 : 0 ≤ (p false).toReal * (W false true).toReal :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have htf : (p true).toReal * (W true false).toReal = 0 := by linarith
    have hft : (p false).toReal * (W false true).toReal = 0 := by linarith
    have hsum_one : ∀ x : Bool, ((W x) true).toReal + ((W x) false).toReal = 1 := by
      intro x
      have hsum : ∑ y : Bool, ((W x) y).toReal = 1 := by
        rw [← ENNReal.toReal_sum (fun y _ ↦ (W x).apply_ne_top y),
          ← tsum_fintype (L := SummationFilter.unconditional Bool), (W x).tsum_coe]
        simp
      rwa [Fintype.sum_bool] at hsum
    have hdiag : ∀ x : Bool, (p x).toReal ≠ 0 → (W x x).toReal = 1 := by
      intro x hpx
      have hsumW := hsum_one x
      cases x
      · have h01 : (W false true).toReal = 0 := (mul_eq_zero.mp hft).resolve_left hpx
        linarith
      · have h10 : (W true false).toReal = 0 := (mul_eq_zero.mp htf).resolve_left hpx
        linarith
    have hout : ∀ y : Bool, (channelOutputPMF p W y).toReal = (p y).toReal := by
      intro y
      rw [toReal_channelOutputPMF_apply, Fintype.sum_bool]
      cases y
      · by_cases hpf : (p false).toReal = 0
        · simp [hpf, htf]
        · simp [hdiag false hpf, htf]
      · by_cases hpt : (p true).toReal = 0
        · simp [hpt, hft]
        · simp [hdiag true hpt, hft]
    have hcond : ∀ x : Bool, (p x).toReal * pmfShannonEntropyReal (W x) = 0 := by
      intro x
      by_cases hpx : (p x).toReal = 0
      · simp [hpx]
      · have hxx := hdiag x hpx
        have hsumW := hsum_one x
        rw [pmfShannonEntropyReal_def, Fintype.sum_bool]
        cases x
        · have h01 : (W false true).toReal = 0 := by linarith
          simp [hxx, h01]
        · have h10 : (W true false).toReal = 0 := by linarith
          simp [hxx, h10]
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, pmfShannonEntropyReal_def,
      pmfShannonEntropyReal_def, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp_rw [hout, hcond]
    linarith

/-- **Intended-domain non-vacuity of the discrete primal privacy funnel**: on `Bool` under the
diagonal uniform binary prior and Hamming distortion, the primal privacy funnel equals
`Real.log 2 > 0` at zero distortion budget `D = 0` and vanishes at `D = 1`. -/
theorem exists_primalPrivacyFunnel_pos_and_zero :
    ∃ (pSX : PMF (Bool × Bool)) (d : Bool → Bool → ℝ),
      (∀ x y, 0 ≤ d x y) ∧
      primalPrivacyFunnel (Y := Bool) pSX d 0 = Real.log 2 ∧
      0 < primalPrivacyFunnel (Y := Bool) pSX d 0 ∧
      primalPrivacyFunnel (Y := Bool) pSX d 1 = 0 := by
  let pX : PMF Bool := PMF.uniformFintype Bool
  let pSX : PMF (Bool × Bool) := pX.map fun x ↦ (x, x)
  let d : Bool → Bool → ℝ := hammingDistortion Bool
  have hent : pmfShannonEntropyReal pX = Real.log 2 := by
    have hcard := (pmfShannonEntropyReal_eq_log_card_iff pX).mpr rfl
    simpa using hcard
  have hzero : primalPrivacyFunnel (Y := Bool) pSX d 0 = Real.log 2 := by
    rw [primalPrivacyFunnel_diag_eq_rateDistortion, rateDistortion_hamming_bool_zero_eq, hent]
  let Wconst : DiscreteChannel Bool Bool := fun _ ↦ PMF.pure false
  have hfeas1 : Wconst ∈ rdFeasibleChannels (pSX.map Prod.snd) d 1 := by
    rw [mem_rdFeasibleChannels_iff, map_snd_diag]
    exact (expectedDistortion_le_const pX Wconst
      (fun x y ↦ hammingDistortion_le_one Bool x y)).trans le_rfl
  refine ⟨pSX, d, fun x y ↦ hammingDistortion_nonneg Bool x y, hzero,
    hzero.symm ▸ log_two_pos_pf, ?_⟩
  refine le_antisymm ?_ (primalPrivacyFunnel_nonneg pSX d 1)
  rw [← discretePrivacyLeakageNat_const_pure pSX false]
  exact primalPrivacyFunnel_le_of_mem_rdFeasibleChannels hfeas1

end DiscreteMarkovChainAndPrivacyFunnel

end PaperLib.InformationTheory

end
