module

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import Mathlib.Probability.Independence.Conditional

import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Convexity of Mutual Information in the Channel Kernel and Markov Characterization

This module develops convex mixtures of Markov kernels, convexity of channel mutual information
$I(\mu, \kappa)$ in the transition kernel $\kappa$ on general measurable spaces, the
source-channel Markov extension $\mu \otimes_m (\kappa \circ \mathrm{snd})$, and Cover–Thomas's
general kernel convexity inequalities for unconditional and conditional mutual information. All
results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.InformationTheory.kernelMix`: pointwise convex mixture of two kernels with weights
  `a, b : ℝ≥0` satisfying `a + b = 1`.
* `PaperLib.InformationTheory.sourceChannelLaw`: source-channel Markov extension
  `μ ⊗ₘ (κ.comap Prod.snd measurable_snd)` of a source-input measure along a channel kernel.

## Main results

* `PaperLib.InformationTheory.instIsMarkovKernelKernelMix`,
  `PaperLib.InformationTheory.instIsFiniteKernelKernelMix`,
  `PaperLib.InformationTheory.instIsSFiniteKernelKernelMix`,
  `PaperLib.InformationTheory.comp_kernelMix`, `PaperLib.InformationTheory.compProd_kernelMix`,
  `PaperLib.InformationTheory.kernelMix_comap`: preservation of Markov, finite, and s-finite
  kernels and compatibility with measure composition, semi-direct products, and pullback.
* `PaperLib.InformationTheory.channelMutualInfo_kernelMix_le`,
  `PaperLib.InformationTheory.toReal_channelMutualInfo_kernelMix_le`: convexity of $I(\mu, \kappa)$
  in $\kappa$ on arbitrary measurable spaces (with finite real-valued version).
* `PaperLib.InformationTheory.condMutualInfoRV_sourceChannelLaw_eq_zero`,
  `PaperLib.InformationTheory.condIndepFun_sourceChannelLaw`: Markov-chain conditional
  independence under the source-channel extension.
* `PaperLib.InformationTheory.mutualInfoRV_sourceChannelLaw_kernelMix_le`,
  `PaperLib.InformationTheory.toReal_mutualInfoRV_sourceChannelLaw_kernelMix_le`,
  `PaperLib.InformationTheory.condMutualInfoRV_sourceChannelLaw_kernelMix_le`,
  `PaperLib.InformationTheory.toReal_condMutualInfoRV_sourceChannelLaw_kernelMix_le`: general
  Cover–Thomas convexity inequalities in the channel kernel for unconditional and conditional mutual
  information.
* `PaperLib.InformationTheory.exists_bool_channelMutualInfo_strict_convex`: strict convexity
  example on `Bool` comparing `Kernel.id` and `Kernel.deterministic Bool.not` at their midpoint.

## References

* Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory*, 2nd ed.,
  Wiley-Interscience, 2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* Imre Csiszár and János Körner, *Information Theory: Coding Theorems for Discrete Memoryless
  Systems*, 2nd ed., Cambridge University Press, 2011, ISBN 978-0-521-19681-9.
* Borja Rodríguez-Gálvez, Ragnar Thobaben, Mikael Skoglund, *A Variational Approach to Privacy
  and Fairness*, arXiv:2006.06332 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace PaperLib.InformationTheory

/-! ### Convex combinations of kernels -/

section KernelMix

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- Pointwise convex combination `(a : ℝ≥0∞) • κ₁ x + (b : ℝ≥0∞) • κ₂ x` of two kernels
`κ₁, κ₂ : Kernel α β` with weights `a, b : ℝ≥0` satisfying `a + b = 1`. -/
@[expose] def kernelMix {a b : ℝ≥0} (_hab : a + b = 1) (κ₁ κ₂ : Kernel α β) : Kernel α β where
  toFun x := (a : ℝ≥0∞) • κ₁ x + (b : ℝ≥0∞) • κ₂ x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact ((Kernel.measurable_coe κ₁ hs).const_mul _).add
      ((Kernel.measurable_coe κ₂ hs).const_mul _)

/-- Definitional unfolding of `kernelMix` as a pointwise function `α → Measure β`. -/
theorem kernelMix_def {a b : ℝ≥0} (hab : a + b = 1) (κ₁ κ₂ : Kernel α β) :
    (kernelMix hab κ₁ κ₂ : α → Measure β) =
      fun x ↦ (a : ℝ≥0∞) • κ₁ x + (b : ℝ≥0∞) • κ₂ x :=
  rfl

/-- Evaluating `kernelMix hab κ₁ κ₂` at `x` yields `(a : ℝ≥0∞) • κ₁ x + (b : ℝ≥0∞) • κ₂ x`. -/
@[simp]
theorem kernelMix_apply {a b : ℝ≥0} (hab : a + b = 1) (κ₁ κ₂ : Kernel α β) (x : α) :
    kernelMix hab κ₁ κ₂ x = (a : ℝ≥0∞) • κ₁ x + (b : ℝ≥0∞) • κ₂ x :=
  rfl

/-- A convex combination of two Markov kernels is a Markov kernel. -/
instance instIsMarkovKernelKernelMix {a b : ℝ≥0} (hab : a + b = 1) (κ₁ κ₂ : Kernel α β)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    IsMarkovKernel (kernelMix hab κ₁ κ₂) where
  isProbabilityMeasure x := ⟨by
    rw [kernelMix_apply, add_apply, smul_apply, smul_apply,
      measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩

/-- A convex combination of two finite kernels is a finite kernel. -/
instance instIsFiniteKernelKernelMix {a b : ℝ≥0} (hab : a + b = 1) (κ₁ κ₂ : Kernel α β)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] :
    IsFiniteKernel (kernelMix hab κ₁ κ₂) := by
  refine ⟨⟨(a : ℝ≥0∞) * κ₁.bound + (b : ℝ≥0∞) * κ₂.bound, ?_, fun x ↦ ?_⟩⟩
  · exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top κ₁.bound_lt_top,
        ENNReal.mul_lt_top ENNReal.coe_lt_top κ₂.bound_lt_top⟩
  · rw [kernelMix_apply, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
    exact add_le_add (mul_le_mul_right (Kernel.measure_le_bound _ _ _) _)
      (mul_le_mul_right (Kernel.measure_le_bound _ _ _) _)

/-- A convex combination of two s-finite kernels is an s-finite kernel. -/
instance instIsSFiniteKernelKernelMix {a b : ℝ≥0} (hab : a + b = 1) (κ₁ κ₂ : Kernel α β)
    [IsSFiniteKernel κ₁] [IsSFiniteKernel κ₂] :
    IsSFiniteKernel (kernelMix hab κ₁ κ₂) := by
  refine ⟨⟨fun n ↦ kernelMix hab (Kernel.seq κ₁ n) (Kernel.seq κ₂ n),
    fun _ ↦ inferInstance, ?_⟩⟩
  ext x s hs
  have hk1 : κ₁ x s = ∑' n, Kernel.seq κ₁ n x s := by
    conv_lhs => rw [← Kernel.kernel_sum_seq κ₁]
    exact Kernel.sum_apply' _ _ hs
  have hk2 : κ₂ x s = ∑' n, Kernel.seq κ₂ n x s := by
    conv_lhs => rw [← Kernel.kernel_sum_seq κ₂]
    exact Kernel.sum_apply' _ _ hs
  rw [Kernel.sum_apply' _ _ hs, kernelMix_apply, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, hk1, hk2]
  simp_rw [kernelMix_apply, add_apply, smul_apply, smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  rw [tsum_add]

/-- Composition of a measure with `kernelMix hab κ₁ κ₂` distributes linearly. -/
theorem comp_kernelMix (μ : Measure α) {a b : ℝ≥0} (hab : a + b = 1) (κ₁ κ₂ : Kernel α β) :
    kernelMix hab κ₁ κ₂ ∘ₘ μ = (a : ℝ≥0∞) • (κ₁ ∘ₘ μ) + (b : ℝ≥0∞) • (κ₂ ∘ₘ μ) := by
  ext s hs
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _)]
  simp_rw [kernelMix_apply, add_apply, smul_apply, smul_eq_mul]
  rw [lintegral_add_left ((Kernel.measurable_coe κ₁ hs).const_mul _),
    lintegral_const_mul _ (Kernel.measurable_coe κ₁ hs),
    lintegral_const_mul _ (Kernel.measurable_coe κ₂ hs)]

/-- Semi-direct product with `kernelMix hab κ₁ κ₂` distributes linearly. -/
theorem compProd_kernelMix (μ : Measure α) [SFinite μ] {a b : ℝ≥0} (hab : a + b = 1)
    (κ₁ κ₂ : Kernel α β) [IsSFiniteKernel κ₁] [IsSFiniteKernel κ₂] :
    μ ⊗ₘ kernelMix hab κ₁ κ₂ = (a : ℝ≥0∞) • (μ ⊗ₘ κ₁) + (b : ℝ≥0∞) • (μ ⊗ₘ κ₂) := by
  ext s hs
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.compProd_apply hs, Measure.compProd_apply hs, Measure.compProd_apply hs]
  simp_rw [kernelMix_apply, add_apply, smul_apply, smul_eq_mul]
  rw [lintegral_add_left ((Kernel.measurable_kernel_prodMk_left hs).const_mul _),
    lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hs),
    lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hs)]

/-- Pullback of `kernelMix hab κ₁ κ₂` along a measurable map `g` commutes with mixing. -/
theorem kernelMix_comap {a b : ℝ≥0} (hab : a + b = 1) (κ₁ κ₂ : Kernel α β)
    {g : γ → α} (hg : Measurable g) :
    (kernelMix hab κ₁ κ₂).comap g hg = kernelMix hab (κ₁.comap g hg) (κ₂.comap g hg) := by
  ext x
  simp [Kernel.comap_apply, kernelMix_apply]

end KernelMix

/-! ### Channel-kernel convexity of `channelMutualInfo` -/

section ChannelConvexity

private lemma mutualInfo_smul_add_smul_le_of_fst_eq {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {a b : ℝ≥0} (hab : a + b = 1)
    {ρ₁ ρ₂ : Measure (α × β)} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (hfst : ρ₁.fst = ρ₂.fst) :
    mutualInfo ((a : ℝ≥0∞) • ρ₁ + (b : ℝ≥0∞) • ρ₂) ≤
      (a : ℝ≥0∞) * mutualInfo ρ₁ + (b : ℝ≥0∞) * mutualInfo ρ₂ := by
  let ρ : Measure (α × β) := (a : ℝ≥0∞) • ρ₁ + (b : ℝ≥0∞) • ρ₂
  have hρ_fst : ρ.fst = ρ₁.fst := by
    dsimp only [ρ]
    change ((a : ℝ≥0∞) • ρ₁ + (b : ℝ≥0∞) • ρ₂).map Prod.fst = ρ₁.fst
    rw [Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable, ← Measure.fst, ← Measure.fst,
      ← hfst, ← add_smul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_smul]
  have hρ_snd : ρ.snd = (a : ℝ≥0∞) • ρ₁.snd + (b : ℝ≥0∞) • ρ₂.snd := by
    dsimp only [ρ]
    change ((a : ℝ≥0∞) • ρ₁ + (b : ℝ≥0∞) • ρ₂).map Prod.snd = _
    rw [Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable]
    rfl
  have hprod : ρ.fst.prod ρ.snd =
      a • (ρ₁.fst.prod ρ₁.snd) + b • (ρ₂.fst.prod ρ₂.snd) := by
    rw [hρ_fst, hρ_snd, Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right,
      Measure.coe_nnreal_smul, Measure.coe_nnreal_smul]
    nth_rw 2 [hfst]
  have hjoint : (a : ℝ≥0∞) • ρ₁ + (b : ℝ≥0∞) • ρ₂ = a • ρ₁ + b • ρ₂ := by
    simp only [Measure.coe_nnreal_smul]
  change mutualInfo ρ ≤ (a : ℝ≥0∞) * mutualInfo ρ₁ + (b : ℝ≥0∞) * mutualInfo ρ₂
  rw [mutualInfo_def, hprod]
  rw [show ρ = a • ρ₁ + b • ρ₂ from hjoint]
  simpa only [mutualInfo_def] using
    klDiv_smul_add_smul_le_add (μ₁ := ρ₁) (μ₂ := ρ₂)
      (ν₁ := ρ₁.fst.prod ρ₁.snd) (ν₂ := ρ₂.fst.prod ρ₂.snd) hab

private lemma toReal_le_coe_mul_add_coe_mul {x y₁ y₂ : ℝ≥0∞} {a b : ℝ≥0}
    (hle : x ≤ (a : ℝ≥0∞) * y₁ + (b : ℝ≥0∞) * y₂) (hy₁ : y₁ ≠ ∞) (hy₂ : y₂ ≠ ∞) :
    x.toReal ≤ (a : ℝ) * y₁.toReal + (b : ℝ) * y₂.toReal := by
  have htop : (a : ℝ≥0∞) * y₁ + (b : ℝ≥0∞) * y₂ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hy₁,
      ENNReal.mul_ne_top ENNReal.coe_ne_top hy₂⟩
  refine (ENNReal.toReal_mono htop hle).trans_eq ?_
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hy₁)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hy₂),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

/-- **Convexity of channel mutual information in the transition kernel** on arbitrary measurable
spaces: for any finite input measure $\mu$ on $\alpha$, Markov kernels $\kappa_1, \kappa_2 : \alpha
\leadsto \beta$, and weights $a, b \ge 0$ with $a + b = 1$,
$I(\mu, a\kappa_1 + b\kappa_2) \le a\,I(\mu, \kappa_1) + b\,I(\mu, \kappa_2)$. -/
theorem channelMutualInfo_kernelMix_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] {a b : ℝ≥0} (hab : a + b = 1)
    (κ₁ κ₂ : Kernel α β) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    channelMutualInfo μ (kernelMix hab κ₁ κ₂) ≤
      (a : ℝ≥0∞) * channelMutualInfo μ κ₁ + (b : ℝ≥0∞) * channelMutualInfo μ κ₂ := by
  rw [channelMutualInfo_def, channelMutualInfo_def, channelMutualInfo_def,
    compProd_kernelMix]
  exact mutualInfo_smul_add_smul_le_of_fst_eq hab
    (by rw [Measure.fst_compProd, Measure.fst_compProd])

/-- Real-valued **convexity of channel mutual information in the transition kernel**, assuming
finite mutual information at both component kernels. -/
theorem toReal_channelMutualInfo_kernelMix_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] {a b : ℝ≥0} (hab : a + b = 1)
    (κ₁ κ₂ : Kernel α β) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (h₁ : channelMutualInfo μ κ₁ ≠ ∞) (h₂ : channelMutualInfo μ κ₂ ≠ ∞) :
    (channelMutualInfo μ (kernelMix hab κ₁ κ₂)).toReal ≤
      (a : ℝ) * (channelMutualInfo μ κ₁).toReal +
        (b : ℝ) * (channelMutualInfo μ κ₂).toReal :=
  toReal_le_coe_mul_add_coe_mul (channelMutualInfo_kernelMix_le μ hab κ₁ κ₂) h₁ h₂

end ChannelConvexity

private lemma measurable_mutualInfo_kernel {α β γ : Type*}
    [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] [MeasurableSpace γ]
    {κ : Kernel γ (α × β)} [IsFiniteKernel κ] :
    Measurable fun z ↦ mutualInfo (κ z) := by
  have heq : (fun z ↦ mutualInfo (κ z)) =
      fun z ↦ klDiv (κ z) (Kernel.prod (Kernel.fst κ) (Kernel.snd κ) z) := by
    ext z
    rw [mutualInfo_def, Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply]
    rfl
  rw [heq]
  exact Kernel.measurable_klDiv κ (Kernel.prod (Kernel.fst κ) (Kernel.snd κ))

/-! ### Source-channel Markov extension and Cover–Thomas convexity -/

section SourceChannel

variable {α β γ δ η : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ] [MeasurableSpace η]

/-- The **source-channel Markov extension** of a joint source-input measure `μ` on `α × γ` along
a channel kernel `κ : Kernel γ β`, defined as `μ ⊗ₘ (κ.comap Prod.snd measurable_snd)` on
`(α × γ) × β`. -/
@[expose] def sourceChannelLaw (μ : Measure (α × γ)) (κ : Kernel γ β) :
    Measure ((α × γ) × β) :=
  μ ⊗ₘ (κ.comap Prod.snd measurable_snd)

/-- Definitional unfolding of `sourceChannelLaw`. -/
theorem sourceChannelLaw_def (μ : Measure (α × γ)) (κ : Kernel γ β) :
    sourceChannelLaw μ κ = μ ⊗ₘ (κ.comap Prod.snd measurable_snd) :=
  rfl

/-- `sourceChannelLaw μ κ` is a finite measure whenever `μ` is finite and `κ` is finite. -/
instance isFiniteMeasure_sourceChannelLaw (μ : Measure (α × γ)) (κ : Kernel γ β)
    [IsFiniteMeasure μ] [IsFiniteKernel κ] :
    IsFiniteMeasure (sourceChannelLaw μ κ) := by
  rw [sourceChannelLaw_def]
  infer_instance

/-- `sourceChannelLaw μ κ` is a probability measure whenever `μ` is a probability measure and `κ`
is a Markov kernel. -/
instance isProbabilityMeasure_sourceChannelLaw (μ : Measure (α × γ)) (κ : Kernel γ β)
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] :
    IsProbabilityMeasure (sourceChannelLaw μ κ) := by
  rw [sourceChannelLaw_def]
  infer_instance

/-- The first marginal of `sourceChannelLaw μ κ` recovers `μ`. -/
@[simp]
theorem fst_sourceChannelLaw (μ : Measure (α × γ)) [SFinite μ] (κ : Kernel γ β)
    [IsMarkovKernel κ] :
    (sourceChannelLaw μ κ).fst = μ := by
  rw [sourceChannelLaw_def, Measure.fst_compProd]

/-- `sourceChannelLaw` distributes linearly over convex combinations of kernels. -/
theorem sourceChannelLaw_kernelMix (μ : Measure (α × γ)) [SFinite μ]
    {a b : ℝ≥0} (hab : a + b = 1) (κ₁ κ₂ : Kernel γ β)
    [IsSFiniteKernel κ₁] [IsSFiniteKernel κ₂] :
    sourceChannelLaw μ (kernelMix hab κ₁ κ₂) =
      (a : ℝ≥0∞) • sourceChannelLaw μ κ₁ + (b : ℝ≥0∞) • sourceChannelLaw μ κ₂ := by
  rw [sourceChannelLaw_def, kernelMix_comap, compProd_kernelMix]
  rfl

private lemma map_comp_fst_sourceChannelLaw (μ : Measure (α × γ)) [SFinite μ]
    (κ : Kernel γ β) [IsMarkovKernel κ] {g : α × γ → δ} (hg : Measurable g) :
    (sourceChannelLaw μ κ).map (fun q ↦ g q.1) = μ.map g := by
  change (sourceChannelLaw μ κ).map (g ∘ Prod.fst) = μ.map g
  rw [← Measure.map_map hg measurable_fst, ← Measure.fst, fst_sourceChannelLaw]

/-- Under `sourceChannelLaw μ κ`, any measurable function `f q.1.1` of the auxiliary coordinate and
the channel output `q.2` have zero conditional mutual information given the channel input `q.1.2`.
-/
theorem condMutualInfoRV_sourceChannelLaw_eq_zero
    [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace δ] [Nonempty δ]
    (μ : Measure (α × γ)) [IsFiniteMeasure μ] (κ : Kernel γ β) [IsMarkovKernel κ]
    {f : α → δ} (hf : Measurable f) :
    condMutualInfoRV (fun q : (α × γ) × β ↦ f q.1.1) Prod.snd
      (fun q : (α × γ) × β ↦ q.1.2) (sourceChannelLaw μ κ) = 0 := by
  let P := sourceChannelLaw μ κ
  let ρ : Measure (γ × (δ × β)) := P.map fun q ↦ (q.1.2, (f q.1.1, q.2))
  let ρ_XA : Measure (γ × δ) := μ.map fun p ↦ (p.2, f p.1)
  have hm_ρ : Measurable (fun q : (α × γ) × β ↦ (q.1.2, (f q.1.1, q.2))) :=
    measurable_fst.snd.prodMk ((hf.comp measurable_fst.fst).prodMk measurable_snd)
  have hm_XA : Measurable (fun p : α × γ ↦ (p.2, f p.1)) :=
    measurable_snd.prodMk (hf.comp measurable_fst)
  have hρ_fst : ρ.fst = μ.map Prod.snd := by
    dsimp only [ρ]
    rw [Measure.fst, Measure.map_map measurable_fst hm_ρ]
    exact map_comp_fst_sourceChannelLaw μ κ measurable_snd
  have hρXA_fst : ρ_XA.fst = ρ.fst := by
    dsimp only [ρ_XA]
    rw [hρ_fst, Measure.fst, Measure.map_map measurable_fst hm_XA]
    rfl
  let η : Kernel γ (δ × β) := Kernel.prod ρ_XA.condKernel κ
  have hcomp : ρ = ρ.fst ⊗ₘ η := by
    ext s hs
    have hmap_P : ρ s =
        ∫⁻ p : α × γ, κ p.2 {y : β | (p.2, (f p.1, y)) ∈ s} ∂μ := by
      dsimp only [ρ, P]
      rw [Measure.map_apply hm_ρ hs, sourceChannelLaw_def, Measure.compProd_apply (hm_ρ hs)]
      refine lintegral_congr fun p ↦ ?_
      rw [Kernel.comap_apply]
      rfl
    have hmeas_q : Measurable fun q : γ × δ ↦ κ q.1 {y : β | (q.1, (q.2, y)) ∈ s} := by
      have hset : MeasurableSet
          ((fun r : (γ × δ) × β ↦ (r.1.1, (r.1.2, r.2))) ⁻¹' s) :=
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)) hs
      exact (κ.comap Prod.fst measurable_fst).measurable_kernel_prodMk_left hset
    rw [hmap_P]
    trans ∫⁻ q, κ q.1 {y : β | (q.1, (q.2, y)) ∈ s} ∂ρ_XA
    · dsimp only [ρ_XA]
      rw [lintegral_map hmeas_q hm_XA]
    conv_lhs => rw [← ρ_XA.disintegrate ρ_XA.condKernel]
    rw [Measure.lintegral_compProd hmeas_q, hρXA_fst, Measure.compProd_apply hs]
    refine lintegral_congr fun x ↦ ?_
    rw [Kernel.prod_apply, Measure.prod_apply (measurable_prodMk_left hs)]
    rfl
  have hae := eq_condKernel_of_measure_eq_compProd η hcomp
  rw [condMutualInfoRV_def]
  refine (lintegral_congr_ae (hae.mono fun x hx ↦ ?_)).trans lintegral_zero
  rw [← hx, Kernel.prod_apply, mutualInfo_prod]

/-- Under `sourceChannelLaw μ κ`, the auxiliary coordinate `q.1.1` and the channel output `q.2`
are conditionally independent given the channel input `q.1.2` on standard Borel spaces. -/
theorem condIndepFun_sourceChannelLaw
    [StandardBorelSpace α] [StandardBorelSpace γ] [StandardBorelSpace β]
    (μ : Measure (α × γ)) [IsFiniteMeasure μ] (κ : Kernel γ β) [IsMarkovKernel κ] :
    (fun q : (α × γ) × β ↦ q.1.1) ⟂ᵢ[(fun q : (α × γ) × β ↦ q.1.2),
      measurable_fst.snd; sourceChannelLaw μ κ] Prod.snd := by
  by_cases hα : Nonempty α
  · by_cases hβ : Nonempty β
    · exact (condMutualInfoRV_eq_zero_iff_condIndepFun
        measurable_fst.fst measurable_snd measurable_fst.snd).1
        (condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_id)
    · have hempty : IsEmpty ((α × γ) × β) := ⟨fun q ↦ hβ ⟨q.2⟩⟩
      rw [condIndepFun_iff_condExp_inter_preimage_eq_mul measurable_fst.fst measurable_snd]
      intro _ _ _ _
      exact Filter.Eventually.of_forall fun q ↦ hempty.elim q
  · have hempty : IsEmpty ((α × γ) × β) := ⟨fun q ↦ hα ⟨q.1.1⟩⟩
    rw [condIndepFun_iff_condExp_inter_preimage_eq_mul measurable_fst.fst measurable_snd]
    intro _ _ _ _
    exact Filter.Eventually.of_forall fun q ↦ hempty.elim q

/-- **Cover–Thomas kernel convexity of mutual information**: for any finite measure `μ` on
`α × γ`, measurable map `u : α × γ → δ`, Markov kernels `κ₁, κ₂ : Kernel γ β`, and weights
`a, b : ℝ≥0` with `a + b = 1`,
$I_{P_{\mathrm{mix}}}(u(A, X); Y) \le a\,I_{P_1}(u(A, X); Y) + b\,I_{P_2}(u(A, X); Y)$. -/
theorem mutualInfoRV_sourceChannelLaw_kernelMix_le
    (μ : Measure (α × γ)) [IsFiniteMeasure μ]
    {a b : ℝ≥0} (hab : a + b = 1) (κ₁ κ₂ : Kernel γ β)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {u : α × γ → δ} (hu : Measurable u) :
    mutualInfoRV (fun q : (α × γ) × β ↦ u q.1) Prod.snd
        (sourceChannelLaw μ (kernelMix hab κ₁ κ₂)) ≤
      (a : ℝ≥0∞) * mutualInfoRV (fun q : (α × γ) × β ↦ u q.1) Prod.snd
          (sourceChannelLaw μ κ₁) +
        (b : ℝ≥0∞) * mutualInfoRV (fun q : (α × γ) × β ↦ u q.1) Prod.snd
          (sourceChannelLaw μ κ₂) := by
  let φ : (α × γ) × β → δ × β := fun q ↦ (u q.1, q.2)
  have hφ : Measurable φ := (hu.comp measurable_fst).prodMk measurable_snd
  have hmap : (sourceChannelLaw μ (kernelMix hab κ₁ κ₂)).map φ =
      (a : ℝ≥0∞) • (sourceChannelLaw μ κ₁).map φ +
        (b : ℝ≥0∞) • (sourceChannelLaw μ κ₂).map φ := by
    rw [sourceChannelLaw_kernelMix, Measure.map_add _ _ hφ,
      Measure.map_smul _ hφ.aemeasurable, Measure.map_smul _ hφ.aemeasurable]
  have hfst : ((sourceChannelLaw μ κ₁).map φ).fst = ((sourceChannelLaw μ κ₂).map φ).fst := by
    rw [Measure.fst, Measure.map_map measurable_fst hφ,
      Measure.fst, Measure.map_map measurable_fst hφ]
    change (sourceChannelLaw μ κ₁).map (fun q ↦ u q.1) =
      (sourceChannelLaw μ κ₂).map (fun q ↦ u q.1)
    rw [map_comp_fst_sourceChannelLaw μ κ₁ hu, map_comp_fst_sourceChannelLaw μ κ₂ hu]
  rw [mutualInfoRV_def, mutualInfoRV_def, mutualInfoRV_def]
  change mutualInfo ((sourceChannelLaw μ (kernelMix hab κ₁ κ₂)).map φ) ≤
    (a : ℝ≥0∞) * mutualInfo ((sourceChannelLaw μ κ₁).map φ) +
      (b : ℝ≥0∞) * mutualInfo ((sourceChannelLaw μ κ₂).map φ)
  rw [hmap]
  exact mutualInfo_smul_add_smul_le_of_fst_eq hab hfst

/-- Real-valued **Cover–Thomas kernel convexity of mutual information**, assuming finiteness at
both component kernels. -/
theorem toReal_mutualInfoRV_sourceChannelLaw_kernelMix_le
    (μ : Measure (α × γ)) [IsFiniteMeasure μ]
    {a b : ℝ≥0} (hab : a + b = 1) (κ₁ κ₂ : Kernel γ β)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {u : α × γ → δ} (hu : Measurable u)
    (h₁ : mutualInfoRV (fun q : (α × γ) × β ↦ u q.1) Prod.snd
      (sourceChannelLaw μ κ₁) ≠ ∞)
    (h₂ : mutualInfoRV (fun q : (α × γ) × β ↦ u q.1) Prod.snd
      (sourceChannelLaw μ κ₂) ≠ ∞) :
    (mutualInfoRV (fun q : (α × γ) × β ↦ u q.1) Prod.snd
        (sourceChannelLaw μ (kernelMix hab κ₁ κ₂))).toReal ≤
      (a : ℝ) * (mutualInfoRV (fun q : (α × γ) × β ↦ u q.1) Prod.snd
          (sourceChannelLaw μ κ₁)).toReal +
        (b : ℝ) * (mutualInfoRV (fun q : (α × γ) × β ↦ u q.1) Prod.snd
          (sourceChannelLaw μ κ₂)).toReal :=
  toReal_le_coe_mul_add_coe_mul (mutualInfoRV_sourceChannelLaw_kernelMix_le μ hab κ₁ κ₂ hu) h₁ h₂

/-- **Cover–Thomas kernel convexity of conditional mutual information**: for any finite measure `μ`
on `α × γ`, measurable maps `u : α × γ → δ` (`[StandardBorelSpace δ] [Nonempty δ]`) and
`w : α × γ → η`, Markov kernels `κ₁, κ₂ : Kernel γ β` (`[StandardBorelSpace β] [Nonempty β]`),
and weights `a, b : ℝ≥0` with `a + b = 1`,
$I_{P_{\mathrm{mix}}}(u(A, X); Y \mid w(A, X)) \le
a\,I_{P_1}(u(A, X); Y \mid w(A, X)) + b\,I_{P_2}(u(A, X); Y \mid w(A, X))$. -/
theorem condMutualInfoRV_sourceChannelLaw_kernelMix_le
    [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace δ] [Nonempty δ]
    (μ : Measure (α × γ)) [IsFiniteMeasure μ]
    {a b : ℝ≥0} (hab : a + b = 1) (κ₁ κ₂ : Kernel γ β)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {u : α × γ → δ} (hu : Measurable u) {w : α × γ → η} (hw : Measurable w) :
    condMutualInfoRV (fun q : (α × γ) × β ↦ u q.1) Prod.snd
        (fun q : (α × γ) × β ↦ w q.1) (sourceChannelLaw μ (kernelMix hab κ₁ κ₂)) ≤
      (a : ℝ≥0∞) * condMutualInfoRV (fun q : (α × γ) × β ↦ u q.1) Prod.snd
          (fun q : (α × γ) × β ↦ w q.1) (sourceChannelLaw μ κ₁) +
        (b : ℝ≥0∞) * condMutualInfoRV (fun q : (α × γ) × β ↦ u q.1) Prod.snd
          (fun q : (α × γ) × β ↦ w q.1) (sourceChannelLaw μ κ₂) := by
  -- Step 1: Push the three source-channel laws forward to `η × (δ × β)` with common first marginal
  -- `mW = μ.map w`.
  let ψ : (α × γ) × β → η × (δ × β) := fun q ↦ (w q.1, (u q.1, q.2))
  have hψ : Measurable ψ :=
    (hw.comp measurable_fst).prodMk ((hu.comp measurable_fst).prodMk measurable_snd)
  let ρ₁ : Measure (η × (δ × β)) := (sourceChannelLaw μ κ₁).map ψ
  let ρ₂ : Measure (η × (δ × β)) := (sourceChannelLaw μ κ₂).map ψ
  let ρm : Measure (η × (δ × β)) := (sourceChannelLaw μ (kernelMix hab κ₁ κ₂)).map ψ
  let mW : Measure η := μ.map w
  have hfst_eq (κ : Kernel γ β) [IsMarkovKernel κ] :
      ((sourceChannelLaw μ κ).map ψ).fst = mW := by
    rw [Measure.fst, Measure.map_map measurable_fst hψ]
    exact map_comp_fst_sourceChannelLaw μ κ hw
  have hfst₁ : ρ₁.fst = mW := hfst_eq κ₁
  have hfst₂ : ρ₂.fst = mW := hfst_eq κ₂
  have hfstm : ρm.fst = mW := hfst_eq (kernelMix hab κ₁ κ₂)
  -- Step 2: Identify the conditional kernel of `ρm` `mW`-a.e. with the kernel mixture of
  -- `ρ₁.condKernel` and `ρ₂.condKernel`.
  have hρm_mix : ρm = mW ⊗ₘ kernelMix hab ρ₁.condKernel ρ₂.condKernel := by
    have hadd : ρm = a • ρ₁ + b • ρ₂ := by
      dsimp only [ρm, ρ₁, ρ₂]
      rw [sourceChannelLaw_kernelMix, Measure.map_add _ _ hψ,
        Measure.map_smul _ hψ.aemeasurable, Measure.map_smul _ hψ.aemeasurable,
        Measure.coe_nnreal_smul, Measure.coe_nnreal_smul]
    rw [hadd]
    conv_lhs =>
      arg 1; arg 2; rw [← ρ₁.disintegrate ρ₁.condKernel, hfst₁]
    conv_lhs =>
      arg 2; arg 2; rw [← ρ₂.disintegrate ρ₂.condKernel, hfst₂]
    rw [compProd_kernelMix, Measure.coe_nnreal_smul, Measure.coe_nnreal_smul]
  have hae_cond : ∀ᵐ z ∂mW,
      kernelMix hab ρ₁.condKernel ρ₂.condKernel z = ρm.condKernel z := by
    rw [← hfstm]
    exact eq_condKernel_of_measure_eq_compProd _ (hρm_mix.trans (by rw [hfstm]))
  -- Step 3: Show `ρ₁.condKernel z` and `ρ₂.condKernel z` share the same first marginal `mW`-a.e.
  let σ : Measure (η × δ) := μ.map fun p ↦ (w p, u p)
  have hσ_fst : σ.fst = mW := by
    rw [Measure.fst, Measure.map_map measurable_fst (hw.prodMk hu)]
    rfl
  have hae_marginal (κ : Kernel γ β) [IsMarkovKernel κ] :
      ∀ᵐ z ∂mW, (((sourceChannelLaw μ κ).map ψ).condKernel z).fst = σ.condKernel z := by
    let ρ : Measure (η × (δ × β)) := (sourceChannelLaw μ κ).map ψ
    have hcomp_σ : σ = σ.fst ⊗ₘ Kernel.fst ρ.condKernel := by
      have hmap_σ : σ = ρ.map (Prod.map id Prod.fst) := by
        dsimp only [σ, ρ]
        rw [Measure.map_map (measurable_id.prodMap measurable_fst) hψ]
        exact (map_comp_fst_sourceChannelLaw μ κ (hw.prodMk hu)).symm
      rw [hmap_σ]
      conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
      rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq]
      have hfst_rho : ρ.fst = (ρ.map (Prod.map id Prod.fst)).fst := by
        rw [← hmap_σ, hσ_fst, hfst_eq κ]
      rw [hfst_rho]
    have h1 := eq_condKernel_of_measure_eq_compProd (Kernel.fst ρ.condKernel) hcomp_σ
    rw [hσ_fst] at h1
    filter_upwards [h1] with z hz
    change Kernel.fst ρ.condKernel z = σ.condKernel z
    exact hz
  have hae_fst : ∀ᵐ z ∂mW, (ρ₁.condKernel z).fst = (ρ₂.condKernel z).fst := by
    filter_upwards [hae_marginal κ₁, hae_marginal κ₂] with z hz₁ hz₂
    rw [hz₁, hz₂]
  -- Step 4: Apply equal-first-marginal mutual-information convexity fiberwise and integrate.
  have hae_mi : ∀ᵐ z ∂mW,
      mutualInfo (ρm.condKernel z) ≤
        (a : ℝ≥0∞) * mutualInfo (ρ₁.condKernel z) +
          (b : ℝ≥0∞) * mutualInfo (ρ₂.condKernel z) := by
    filter_upwards [hae_cond, hae_fst] with z hzc hzf
    rw [← hzc, kernelMix_apply]
    exact mutualInfo_smul_add_smul_le_of_fst_eq hab hzf
  rw [condMutualInfoRV_def, condMutualInfoRV_def, condMutualInfoRV_def]
  change ∫⁻ z, mutualInfo (ρm.condKernel z) ∂ρm.fst ≤
    (a : ℝ≥0∞) * ∫⁻ z, mutualInfo (ρ₁.condKernel z) ∂ρ₁.fst +
      (b : ℝ≥0∞) * ∫⁻ z, mutualInfo (ρ₂.condKernel z) ∂ρ₂.fst
  rw [hfstm, hfst₁, hfst₂]
  refine (lintegral_mono_ae hae_mi).trans_eq ?_
  rw [lintegral_add_left (measurable_mutualInfo_kernel.const_mul _),
    lintegral_const_mul _ measurable_mutualInfo_kernel,
    lintegral_const_mul _ measurable_mutualInfo_kernel]

/-- Real-valued **Cover–Thomas kernel convexity of conditional mutual information**, assuming
finiteness at both component kernels. -/
theorem toReal_condMutualInfoRV_sourceChannelLaw_kernelMix_le
    [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace δ] [Nonempty δ]
    (μ : Measure (α × γ)) [IsFiniteMeasure μ]
    {a b : ℝ≥0} (hab : a + b = 1) (κ₁ κ₂ : Kernel γ β)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {u : α × γ → δ} (hu : Measurable u) {w : α × γ → η} (hw : Measurable w)
    (h₁ : condMutualInfoRV (fun q : (α × γ) × β ↦ u q.1) Prod.snd
      (fun q : (α × γ) × β ↦ w q.1) (sourceChannelLaw μ κ₁) ≠ ∞)
    (h₂ : condMutualInfoRV (fun q : (α × γ) × β ↦ u q.1) Prod.snd
      (fun q : (α × γ) × β ↦ w q.1) (sourceChannelLaw μ κ₂) ≠ ∞) :
    (condMutualInfoRV (fun q : (α × γ) × β ↦ u q.1) Prod.snd
        (fun q : (α × γ) × β ↦ w q.1)
        (sourceChannelLaw μ (kernelMix hab κ₁ κ₂))).toReal ≤
      (a : ℝ) * (condMutualInfoRV (fun q : (α × γ) × β ↦ u q.1) Prod.snd
          (fun q : (α × γ) × β ↦ w q.1) (sourceChannelLaw μ κ₁)).toReal +
        (b : ℝ) * (condMutualInfoRV (fun q : (α × γ) × β ↦ u q.1) Prod.snd
          (fun q : (α × γ) × β ↦ w q.1) (sourceChannelLaw μ κ₂)).toReal :=
  toReal_le_coe_mul_add_coe_mul (condMutualInfoRV_sourceChannelLaw_kernelMix_le μ hab κ₁ κ₂ hu hw)
    h₁ h₂

end SourceChannel

/-! ### Non-vacuity and strict convexity witness -/

section Witnesses

/-- **Strict convexity witness on `Bool`**: under `uniformBoolMeasure`, the midpoint
`(2⁻¹ : ℝ≥0) + 2⁻¹ = 1` of the identity channel `Kernel.id` and bit-flip channel
`Kernel.deterministic Bool.not` is the constant `uniformBoolMeasure` channel with mutual
information `0`, strictly below the midpoint mutual information `Real.log 2`. -/
theorem exists_bool_channelMutualInfo_strict_convex :
    ∃ (κ₁ κ₂ : Kernel Bool Bool) (_ : IsMarkovKernel κ₁) (_ : IsMarkovKernel κ₂)
      (a b : ℝ≥0) (hab : a + b = 1),
      channelMutualInfo uniformBoolMeasure κ₁ = ENNReal.ofReal (Real.log 2) ∧
        channelMutualInfo uniformBoolMeasure κ₂ = ENNReal.ofReal (Real.log 2) ∧
        channelMutualInfo uniformBoolMeasure (kernelMix hab κ₁ κ₂) = 0 ∧
        (channelMutualInfo uniformBoolMeasure (kernelMix hab κ₁ κ₂)).toReal <
          (a : ℝ) * (channelMutualInfo uniformBoolMeasure κ₁).toReal +
            (b : ℝ) * (channelMutualInfo uniformBoolMeasure κ₂).toReal ∧
        (a : ℝ) * (channelMutualInfo uniformBoolMeasure κ₁).toReal +
            (b : ℝ) * (channelMutualInfo uniformBoolMeasure κ₂).toReal = Real.log 2 := by
  have hnot_meas : Measurable Bool.not := measurable_of_countable Bool.not
  let κ₁ : Kernel Bool Bool := Kernel.id
  let κ₂ : Kernel Bool Bool := Kernel.deterministic Bool.not hnot_meas
  have hab : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
  have hκ₁ : channelMutualInfo uniformBoolMeasure κ₁ = ENNReal.ofReal (Real.log 2) :=
    channelMutualInfo_uniformBoolMeasure_id
  have hκ₂ : channelMutualInfo uniformBoolMeasure κ₂ = ENNReal.ofReal (Real.log 2) := by
    have hcomp₁ : uniformBoolMeasure ⊗ₘ κ₁ =
        uniformBoolMeasure.map Function.diag := Measure.compProd_id
    have hcomp₂ : uniformBoolMeasure ⊗ₘ κ₂ =
        (uniformBoolMeasure ⊗ₘ κ₁).map (Prod.map id Bool.not) := by
      rw [Measure.compProd_deterministic hnot_meas, hcomp₁,
        Measure.map_map (measurable_id.prodMap hnot_meas)
          (measurable_id.prod measurable_id)]
      rfl
    have hinv : uniformBoolMeasure ⊗ₘ κ₁ =
        (uniformBoolMeasure ⊗ₘ κ₂).map (Prod.map id Bool.not) := by
      rw [hcomp₂, Measure.map_map (measurable_id.prodMap hnot_meas)
        (measurable_id.prodMap hnot_meas)]
      have hcomp_id : (Prod.map id Bool.not ∘ Prod.map id Bool.not :
          Bool × Bool → Bool × Bool) = id := by
        ext ⟨x, y⟩ <;> simp
      rw [hcomp_id, Measure.map_id]
    rw [channelMutualInfo_def]
    refine le_antisymm ?_ ?_
    · rw [hcomp₂, ← hκ₁, channelMutualInfo_def]
      exact mutualInfo_map_prodMap_le _ measurable_id hnot_meas
    · rw [← hκ₁, channelMutualInfo_def, hinv]
      exact mutualInfo_map_prodMap_le _ measurable_id hnot_meas
  have hmix_const : kernelMix hab κ₁ κ₂ = Kernel.const Bool uniformBoolMeasure := by
    ext b
    rw [kernelMix_apply, Kernel.const_apply, Kernel.id_apply,
      Kernel.deterministic_apply hnot_meas, uniformBoolMeasure_eq_smul_dirac]
    cases b <;> simp [add_comm]
  have hmix : channelMutualInfo uniformBoolMeasure (kernelMix hab κ₁ κ₂) = 0 := by
    rw [hmix_const, channelMutualInfo_const]
  refine ⟨κ₁, κ₂, inferInstance, inferInstance, 2⁻¹, 2⁻¹, hab, hκ₁, hκ₂, hmix, ?_, ?_⟩
  · rw [hmix, hκ₁, hκ₂, ENNReal.toReal_zero, ENNReal.toReal_ofReal (Real.log_pos one_lt_two).le]
    norm_num
    exact Real.log_pos one_lt_two
  · rw [hκ₁, hκ₂, ENNReal.toReal_ofReal (Real.log_pos one_lt_two).le]
    norm_num
    ring

end Witnesses

end PaperLib.InformationTheory
end
