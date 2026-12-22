module

public import PaperLib.Probability.Coupling.MarkovianCoupling
public import PaperLib.Probability.Coupling.MaximalCoupling

import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Conditional Couplings and Multivariate Gaussian Reflection Maximal Couplings

General theory for two-target and four-target conditional couplings of Markov transitions,
Householder reflection maximal couplings of nondegenerate multivariate Gaussian laws, four-way
synchronous pairwise reflection kernels driven by one shared Gaussian–uniform draw, and nontrivial
positive and negative separation witnesses.

## Main declarations

* `ProbabilityTheory.condCouplingMeasure`, `ProbabilityTheory.isCoupling_condCouplingMeasure`,
  `ProbabilityTheory.isCoupling_map_snd_condCouplingMeasure`,
  `ProbabilityTheory.condCouplingMeasure_setOf_snd_eq`,
  `ProbabilityTheory.condCouplingMeasure_setOf_snd_eq_of_forall_isMaximalCoupling`,
  `ProbabilityTheory.condCouplingMeasure_setOf_snd_eq_pos`: two-target conditional coupling, joint
  and fiber marginals, fiber-meeting integral, maximal overlap formula, and strict positivity.
* `ProbabilityTheory.condPairwiseCouplingMeasure`,
  `ProbabilityTheory.fst_condPairwiseCouplingMeasure`,
  `ProbabilityTheory.snd_condPairwiseCouplingMeasure`,
  `ProbabilityTheory.isCoupling_condPairwiseCouplingMeasure`: four-target pairwise conditional
  coupling preserving both two-target conditional couplings and all four single-chain joint
  marginals.
* `ProbabilityTheory.unitReflectionPartner`, `ProbabilityTheory.reflectionCouplingPair`,
  `ProbabilityTheory.reflectionAuxMeasure`, `ProbabilityTheory.reflectionMaximalMeasure`,
  `ProbabilityTheory.reflectionMaximalKernel`, `ProbabilityTheory.reflectionMaximalKernel_self`,
  `ProbabilityTheory.isCoupling_reflectionMaximalKernel`,
  `ProbabilityTheory.isMaximalCoupling_reflectionMaximalKernel`,
  `ProbabilityTheory.reflectionMaximalKernel_diagonal_pos`: multivariate Gaussian reflection maximal
  coupling, Markov property, faithfulness, exact Gaussian marginals, maximal coupling optimality,
  and universal strict positivity of meeting probability.
* `ProbabilityTheory.syncPairwiseReflectionMap`, `ProbabilityTheory.syncPairwiseReflectionMeasure`,
  `ProbabilityTheory.syncPairwiseReflectionKernel`,
  `ProbabilityTheory.fst_syncPairwiseReflectionKernel`,
  `ProbabilityTheory.snd_syncPairwiseReflectionKernel`,
  `ProbabilityTheory.fst_syncPairwiseReflectionKernel_of_eq`,
  `ProbabilityTheory.snd_syncPairwiseReflectionKernel_of_eq`: synchronous pairwise reflection
  kernel, exact pairwise reflection marginals, and independent componentwise faithfulness.
* `ProbabilityTheory.isCoupling_commonNoiseGaussian`,
  `ProbabilityTheory.commonNoiseGaussian_diagonal_eq_zero`,
  `ProbabilityTheory.not_isMaximalCoupling_commonNoiseGaussian`,
  `ProbabilityTheory.exists_reflection_vs_commonNoise_fin2`,
  `ProbabilityTheory.exists_reflection_vs_commonNoise_fin1`: separation witnesses contrasting
  reflection maximal coupling with common-noise synchronous Gaussian coupling.

## References

* Hamza Ruzayqat, Neil K. Chada, Ajay Jasra, *Unbiased Estimation Using Underdamped Langevin
  Dynamics*, arXiv:2206.07202 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped ENNReal MatrixOrder ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Part 1: Two-Target and Four-Target Conditional Couplings -/

section InternalHelpers

private lemma measurable_prodProdProdComm {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] :
    Measurable (Equiv.prodProdProdComm α β γ δ) := by
  change Measurable fun w : (α × β) × (γ × δ) ↦ ((w.1.1, w.2.1), (w.1.2, w.2.2))
  exact (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd)

private lemma measurable_map_param {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    [MeasurableSpace Y] (ν : Measure Ω) [SFinite ν] {F : X × Ω → Y} (hF : Measurable F) :
    Measurable fun x : X ↦ ν.map (fun ω ↦ F (x, ω)) := by
  have heq : (⇑(((Kernel.id : Kernel X X) ×ₖ Kernel.const X ν).map F) : X → Measure Y) =
      fun x ↦ ν.map (fun ω ↦ F (x, ω)) := by
    ext x s hs
    rw [Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hF measurable_prodMk_left]; rfl
  exact heq ▸ (((Kernel.id : Kernel X X) ×ₖ Kernel.const X ν).map F).measurable

end InternalHelpers

section TwoTargetConditionalCoupling
variable {X₁ X₂ Y₁ Y₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
  [MeasurableSpace Y₁] [MeasurableSpace Y₂]

/-- **Two-target conditional coupling measure** formed by composing `μCheck : Measure (X₁ × X₂)`
with `κBar : Kernel (X₁ × X₂) (Y₁ × Y₂)` and rearranging coordinates via
`Equiv.prodProdProdComm X₁ X₂ Y₁ Y₂`. -/
def condCouplingMeasure (μCheck : Measure (X₁ × X₂)) (κBar : Kernel (X₁ × X₂) (Y₁ × Y₂)) :
    Measure ((X₁ × Y₁) × (X₂ × Y₂)) :=
  (μCheck ⊗ₘ κBar).map (Equiv.prodProdProdComm X₁ X₂ Y₁ Y₂)

theorem condCouplingMeasure_def (μCheck : Measure (X₁ × X₂)) (κBar : Kernel (X₁ × X₂) (Y₁ × Y₂)) :
    condCouplingMeasure μCheck κBar =
      (μCheck ⊗ₘ κBar).map (Equiv.prodProdProdComm X₁ X₂ Y₁ Y₂) := by rfl

/-- Disintegration of `condCouplingMeasure` on any measurable set `s`. -/
theorem condCouplingMeasure_apply (μCheck : Measure (X₁ × X₂)) [SFinite μCheck]
    (κBar : Kernel (X₁ × X₂) (Y₁ × Y₂)) [IsSFiniteKernel κBar]
    {s : Set ((X₁ × Y₁) × (X₂ × Y₂))} (hs : MeasurableSet s) :
    condCouplingMeasure μCheck κBar s =
      ∫⁻ p, κBar p {q | ((p.1, q.1), (p.2, q.2)) ∈ s} ∂μCheck := by
  rw [condCouplingMeasure, Measure.map_apply measurable_prodProdProdComm hs,
    Measure.compProd_apply (measurable_prodProdProdComm hs)]; rfl

@[simp, grind =] theorem condCouplingMeasure_zero_left (κBar : Kernel (X₁ × X₂) (Y₁ × Y₂)) :
    condCouplingMeasure (0 : Measure (X₁ × X₂)) κBar = 0 := by simp [condCouplingMeasure]

@[simp, grind =] theorem condCouplingMeasure_zero_right (μCheck : Measure (X₁ × X₂)) :
    condCouplingMeasure μCheck (0 : Kernel (X₁ × X₂) (Y₁ × Y₂)) = 0 := by simp [condCouplingMeasure]

/-- `condCouplingMeasure μCheck κBar` is always s-finite. -/
instance instSFiniteCondCouplingMeasure (μCheck : Measure (X₁ × X₂))
    (κBar : Kernel (X₁ × X₂) (Y₁ × Y₂)) : SFinite (condCouplingMeasure μCheck κBar) := by
  rw [condCouplingMeasure]; infer_instance

/-- `condCouplingMeasure μCheck κBar` is finite when `μCheck` and `κBar` are finite. -/
instance instIsFiniteMeasureCondCouplingMeasure (μCheck : Measure (X₁ × X₂))
    [IsFiniteMeasure μCheck] (κBar : Kernel (X₁ × X₂) (Y₁ × Y₂)) [IsFiniteKernel κBar] :
    IsFiniteMeasure (condCouplingMeasure μCheck κBar) := by
  rw [condCouplingMeasure]; infer_instance

/-- `condCouplingMeasure μCheck κBar` is a probability measure when `μCheck` is a probability
measure and `κBar` is a Markov kernel. -/
instance instIsProbabilityMeasureCondCouplingMeasure (μCheck : Measure (X₁ × X₂))
    [IsProbabilityMeasure μCheck] (κBar : Kernel (X₁ × X₂) (Y₁ × Y₂)) [IsMarkovKernel κBar] :
    IsProbabilityMeasure (condCouplingMeasure μCheck κBar) := by
  rw [condCouplingMeasure]; infer_instance

@[simp, grind =] theorem condCouplingMeasure_univ (μCheck : Measure (X₁ × X₂)) [SFinite μCheck]
    (κBar : Kernel (X₁ × X₂) (Y₁ × Y₂)) [IsMarkovKernel κBar] :
    condCouplingMeasure μCheck κBar univ = μCheck univ := by
  rw [condCouplingMeasure, Measure.map_apply measurable_prodProdProdComm .univ, preimage_univ,
    Measure.compProd_apply_univ]

/-- Projecting `condCouplingMeasure μCheck κBar` onto `(X₁ × X₂)` recovers `μCheck` when `κBar` is
Markov. -/
@[simp, grind =] theorem map_fst_condCouplingMeasure (μCheck : Measure (X₁ × X₂)) [SFinite μCheck]
    (κBar : Kernel (X₁ × X₂) (Y₁ × Y₂)) [IsMarkovKernel κBar] :
    (condCouplingMeasure μCheck κBar).map (Prod.map Prod.fst Prod.fst) = μCheck := by
  rw [condCouplingMeasure,
    Measure.map_map (measurable_fst.prodMap measurable_fst) measurable_prodProdProdComm]
  exact Measure.fst_compProd μCheck κBar

/-- **Fiber projection identity**: projecting `condCouplingMeasure μCheck κBar` onto `(Y₁ × Y₂)`
yields `κBar ∘ₘ μCheck`. -/
@[simp, grind =] theorem map_snd_condCouplingMeasure (μCheck : Measure (X₁ × X₂)) [SFinite μCheck]
    (κBar : Kernel (X₁ × X₂) (Y₁ × Y₂)) [IsSFiniteKernel κBar] :
    (condCouplingMeasure μCheck κBar).map (Prod.map Prod.snd Prod.snd) = κBar ∘ₘ μCheck := by
  rw [condCouplingMeasure,
    Measure.map_map (measurable_snd.prodMap measurable_snd) measurable_prodProdProdComm]
  exact Measure.snd_compProd μCheck κBar

/-- First joint marginal of `condCouplingMeasure μCheck κBar` when `(κBar p).fst = κ₁ p.1`. -/
theorem fst_condCouplingMeasure {μCheck : Measure (X₁ × X₂)} [SFinite μCheck]
    {κBar : Kernel (X₁ × X₂) (Y₁ × Y₂)} [IsSFiniteKernel κBar]
    {κ₁ : Kernel X₁ Y₁} [IsSFiniteKernel κ₁] (hκ₁ : ∀ p, (κBar p).fst = κ₁ p.1) :
    (condCouplingMeasure μCheck κBar).fst = μCheck.fst ⊗ₘ κ₁ := by
  ext s hs
  rw [Measure.fst_apply hs, condCouplingMeasure_apply μCheck κBar (measurable_fst hs),
    Measure.compProd_apply hs, Measure.fst,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_fst]
  refine lintegral_congr fun p ↦ ?_
  have hpre : {q : Y₁ × Y₂ | ((p.1, q.1), (p.2, q.2)) ∈ Prod.fst ⁻¹' s} =
      Prod.fst ⁻¹' (Prod.mk p.1 ⁻¹' s) := rfl
  rw [hpre, ← Measure.fst_apply (measurable_prodMk_left hs), hκ₁ p]

/-- Second joint marginal of `condCouplingMeasure μCheck κBar` when `(κBar p).snd = κ₂ p.2`. -/
theorem snd_condCouplingMeasure {μCheck : Measure (X₁ × X₂)} [SFinite μCheck]
    {κBar : Kernel (X₁ × X₂) (Y₁ × Y₂)} [IsSFiniteKernel κBar]
    {κ₂ : Kernel X₂ Y₂} [IsSFiniteKernel κ₂] (hκ₂ : ∀ p, (κBar p).snd = κ₂ p.2) :
    (condCouplingMeasure μCheck κBar).snd = μCheck.snd ⊗ₘ κ₂ := by
  ext s hs
  rw [Measure.snd_apply hs, condCouplingMeasure_apply μCheck κBar (measurable_snd hs),
    Measure.compProd_apply hs, Measure.snd,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]
  refine lintegral_congr fun p ↦ ?_
  have hpre : {q : Y₁ × Y₂ | ((p.1, q.1), (p.2, q.2)) ∈ Prod.snd ⁻¹' s} =
      Prod.snd ⁻¹' (Prod.mk p.2 ⁻¹' s) := rfl
  rw [hpre, ← Measure.snd_apply (measurable_prodMk_left hs), hκ₂ p]

/-- First joint marginal of `condCouplingMeasure` under `μCheck.fst = μ₁` and
`(κBar p).fst = κ₁ p.1`. -/
theorem fst_condCouplingMeasure_of_fst_eq {μCheck : Measure (X₁ × X₂)} [SFinite μCheck]
    {μ₁ : Measure X₁} {κBar : Kernel (X₁ × X₂) (Y₁ × Y₂)} [IsSFiniteKernel κBar]
    {κ₁ : Kernel X₁ Y₁} [IsSFiniteKernel κ₁]
    (hμ₁ : μCheck.fst = μ₁) (hκ₁ : ∀ p, (κBar p).fst = κ₁ p.1) :
    (condCouplingMeasure μCheck κBar).fst = μ₁ ⊗ₘ κ₁ := by rw [fst_condCouplingMeasure hκ₁, hμ₁]

/-- Second joint marginal of `condCouplingMeasure` under `μCheck.snd = μ₂` and
`(κBar p).snd = κ₂ p.2`. -/
theorem snd_condCouplingMeasure_of_snd_eq {μCheck : Measure (X₁ × X₂)} [SFinite μCheck]
    {μ₂ : Measure X₂} {κBar : Kernel (X₁ × X₂) (Y₁ × Y₂)} [IsSFiniteKernel κBar]
    {κ₂ : Kernel X₂ Y₂} [IsSFiniteKernel κ₂]
    (hμ₂ : μCheck.snd = μ₂) (hκ₂ : ∀ p, (κBar p).snd = κ₂ p.2) :
    (condCouplingMeasure μCheck κBar).snd = μ₂ ⊗ₘ κ₂ := by rw [snd_condCouplingMeasure hκ₂, hμ₂]

/-- Any kernel `κBar` coupling a Markov kernel `κ₁` fiberwise with `κ₂` is a Markov kernel. -/
theorem isMarkovKernel_of_forall_isCoupling {κBar : Kernel (X₁ × X₂) (Y₁ × Y₂)}
    {κ₁ : Kernel X₁ Y₁} [IsMarkovKernel κ₁] {κ₂ : Kernel X₂ Y₂}
    (hκ : ∀ p, IsCoupling (κBar p) (κ₁ p.1) (κ₂ p.2)) : IsMarkovKernel κBar :=
  ⟨fun p ↦ (hκ p).isProbabilityMeasure⟩

/-- **Exact joint marginals of two-target conditional couplings**: `condCouplingMeasure μCheck κBar`
couples `μ₁ ⊗ₘ κ₁` and `μ₂ ⊗ₘ κ₂`. -/
theorem isCoupling_condCouplingMeasure {μCheck : Measure (X₁ × X₂)} [SFinite μCheck]
    {μ₁ : Measure X₁} {μ₂ : Measure X₂}
    {κ₁ : Kernel X₁ Y₁} [IsSFiniteKernel κ₁] {κ₂ : Kernel X₂ Y₂} [IsSFiniteKernel κ₂]
    {κBar : Kernel (X₁ × X₂) (Y₁ × Y₂)} [IsSFiniteKernel κBar]
    (hμ : IsCoupling μCheck μ₁ μ₂) (hκ : ∀ p, IsCoupling (κBar p) (κ₁ p.1) (κ₂ p.2)) :
    IsCoupling (condCouplingMeasure μCheck κBar) (μ₁ ⊗ₘ κ₁) (μ₂ ⊗ₘ κ₂) :=
  ⟨fst_condCouplingMeasure_of_fst_eq hμ.fst_eq fun p ↦ (hκ p).fst_eq,
    snd_condCouplingMeasure_of_snd_eq hμ.snd_eq fun p ↦ (hκ p).snd_eq⟩

/-- **Kernel-bind marginal coupling**: `κBar ∘ₘ μCheck` couples `κ₁ ∘ₘ μ₁` and `κ₂ ∘ₘ μ₂` without
any s-finiteness assumption. -/
theorem isCoupling_comp_of_forall_isCoupling {μCheck : Measure (X₁ × X₂)}
    {μ₁ : Measure X₁} {μ₂ : Measure X₂}
    {κ₁ : Kernel X₁ Y₁} {κ₂ : Kernel X₂ Y₂} {κBar : Kernel (X₁ × X₂) (Y₁ × Y₂)}
    (hμ : IsCoupling μCheck μ₁ μ₂) (hκ : ∀ p, IsCoupling (κBar p) (κ₁ p.1) (κ₂ p.2)) :
    IsCoupling (κBar ∘ₘ μCheck) (κ₁ ∘ₘ μ₁) (κ₂ ∘ₘ μ₂) := by
  refine ⟨?_, ?_⟩ <;> ext A hA
  · rw [Measure.fst_apply hA, Measure.bind_apply (measurable_fst hA) κBar.aemeasurable,
      Measure.bind_apply hA κ₁.aemeasurable]
    have hfun : (fun p : X₁ × X₂ ↦ κBar p (Prod.fst ⁻¹' A)) = fun p ↦ κ₁ p.1 A :=
      funext fun p ↦ by rw [← Measure.fst_apply hA, (hκ p).fst_eq]
    rw [hfun, hμ.lintegral_comp_fst (κ₁.measurable_coe hA).aemeasurable]
  · rw [Measure.snd_apply hA, Measure.bind_apply (measurable_snd hA) κBar.aemeasurable,
      Measure.bind_apply hA κ₂.aemeasurable]
    have hfun : (fun p : X₁ × X₂ ↦ κBar p (Prod.snd ⁻¹' A)) = fun p ↦ κ₂ p.2 A :=
      funext fun p ↦ by rw [← Measure.snd_apply hA, (hκ p).snd_eq]
    rw [hfun, hμ.lintegral_comp_snd (κ₂.measurable_coe hA).aemeasurable]

/-- **Exact fiber-marginal coupling**: the `(Y₁ × Y₂)` projection of
`condCouplingMeasure μCheck κBar` couples `κ₁ ∘ₘ μ₁` and `κ₂ ∘ₘ μ₂`. -/
theorem isCoupling_map_snd_condCouplingMeasure {μCheck : Measure (X₁ × X₂)} [SFinite μCheck]
    {μ₁ : Measure X₁} {μ₂ : Measure X₂} {κ₁ : Kernel X₁ Y₁} {κ₂ : Kernel X₂ Y₂}
    {κBar : Kernel (X₁ × X₂) (Y₁ × Y₂)} [IsSFiniteKernel κBar]
    (hμ : IsCoupling μCheck μ₁ μ₂) (hκ : ∀ p, IsCoupling (κBar p) (κ₁ p.1) (κ₂ p.2)) :
    IsCoupling ((condCouplingMeasure μCheck κBar).map (Prod.map Prod.snd Prod.snd))
      (κ₁ ∘ₘ μ₁) (κ₂ ∘ₘ μ₂) := by
  rw [map_snd_condCouplingMeasure]; exact isCoupling_comp_of_forall_isCoupling hμ hκ

end TwoTargetConditionalCoupling

section FiberMeeting
variable {X₁ X₂ Y : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
  [MeasurableSpace Y] [MeasurableEq Y]

/-- **Exact fiber-meeting identity**: on a fiber space `Y` with measurable diagonal,
`condCouplingMeasure μCheck κBar {q | q.1.2 = q.2.2} = ∫⁻ p, κBar p (Set.diagonal Y) ∂μCheck`. -/
theorem condCouplingMeasure_setOf_snd_eq (μCheck : Measure (X₁ × X₂)) [SFinite μCheck]
    (κBar : Kernel (X₁ × X₂) (Y × Y)) [IsSFiniteKernel κBar] :
    condCouplingMeasure μCheck κBar {q | q.1.2 = q.2.2} =
      ∫⁻ p, κBar p (diagonal Y) ∂μCheck := by
  have hmeas : MeasurableSet {q : (X₁ × Y) × (X₂ × Y) | q.1.2 = q.2.2} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
  rw [condCouplingMeasure_apply μCheck κBar hmeas]; rfl

/-- Diagonal mass of the `Y × Y` fiber pushforward of `condCouplingMeasure μCheck κBar`. -/
theorem map_snd_condCouplingMeasure_diagonal (μCheck : Measure (X₁ × X₂)) [SFinite μCheck]
    (κBar : Kernel (X₁ × X₂) (Y × Y)) [IsSFiniteKernel κBar] :
    ((condCouplingMeasure μCheck κBar).map (Prod.map Prod.snd Prod.snd)) (diagonal Y) =
      ∫⁻ p, κBar p (diagonal Y) ∂μCheck := by
  rw [map_snd_condCouplingMeasure, Measure.bind_apply measurableSet_diagonal κBar.aemeasurable]

/-- **Conditional maximal-coupling meeting identity**: when `κBar p` is a maximal coupling of
`κ₁ p.1` and `κ₂ p.2` for all `p`, the fiber-meeting probability equals
`∫⁻ p, (κ₁ p.1 ⊓ κ₂ p.2) Set.univ ∂μCheck`. -/
theorem condCouplingMeasure_setOf_snd_eq_of_forall_isMaximalCoupling
    {μCheck : Measure (X₁ × X₂)} [SFinite μCheck] {κ₁ : Kernel X₁ Y} {κ₂ : Kernel X₂ Y}
    {κBar : Kernel (X₁ × X₂) (Y × Y)} [IsSFiniteKernel κBar]
    (hκ : ∀ p, IsMaximalCoupling (κBar p) (κ₁ p.1) (κ₂ p.2)) :
    condCouplingMeasure μCheck κBar {q | q.1.2 = q.2.2} =
      ∫⁻ p, (κ₁ p.1 ⊓ κ₂ p.2) univ ∂μCheck := by
  rw [condCouplingMeasure_setOf_snd_eq]; exact lintegral_congr fun p ↦ (hκ p).measure_diagonal

/-- Diagonal mass of the `Y × Y` fiber projection when `κBar` is fiberwise maximal. -/
theorem map_snd_condCouplingMeasure_diagonal_of_forall_isMaximalCoupling
    {μCheck : Measure (X₁ × X₂)} [SFinite μCheck] {κ₁ : Kernel X₁ Y} {κ₂ : Kernel X₂ Y}
    {κBar : Kernel (X₁ × X₂) (Y × Y)} [IsSFiniteKernel κBar]
    (hκ : ∀ p, IsMaximalCoupling (κBar p) (κ₁ p.1) (κ₂ p.2)) :
    ((condCouplingMeasure μCheck κBar).map (Prod.map Prod.snd Prod.snd)) (diagonal Y) =
      ∫⁻ p, (κ₁ p.1 ⊓ κ₂ p.2) univ ∂μCheck := by
  rw [map_snd_condCouplingMeasure_diagonal]; exact lintegral_congr fun p ↦ (hκ p).measure_diagonal

/-- **Strict positivity of fiber-meeting mass**: whenever `μCheck ≠ 0` and
`∀ p, 0 < κBar p (Set.diagonal Y)`, `0 < condCouplingMeasure μCheck κBar {q | q.1.2 = q.2.2}`. -/
theorem condCouplingMeasure_setOf_snd_eq_pos {μCheck : Measure (X₁ × X₂)} [SFinite μCheck]
    {κBar : Kernel (X₁ × X₂) (Y × Y)} [IsSFiniteKernel κBar]
    (hμ : μCheck ≠ 0) (hpos : ∀ p, 0 < κBar p (diagonal Y)) :
    0 < condCouplingMeasure μCheck κBar {q | q.1.2 = q.2.2} := by
  rw [condCouplingMeasure_setOf_snd_eq,
    lintegral_pos_iff_support (κBar.measurable_coe measurableSet_diagonal)]
  have hsupp : (Function.support fun p ↦ κBar p (diagonal Y)) = univ :=
    eq_univ_iff_forall.mpr fun p ↦ (hpos p).ne'
  rw [hsupp]; exact pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr hμ)

/-- Strict positivity of diagonal mass on the `Y × Y` fiber pushforward when `μCheck ≠ 0` and
`∀ p, 0 < κBar p (Set.diagonal Y)`. -/
theorem map_snd_condCouplingMeasure_diagonal_pos {μCheck : Measure (X₁ × X₂)} [SFinite μCheck]
    {κBar : Kernel (X₁ × X₂) (Y × Y)} [IsSFiniteKernel κBar]
    (hμ : μCheck ≠ 0) (hpos : ∀ p, 0 < κBar p (diagonal Y)) :
    0 < ((condCouplingMeasure μCheck κBar).map (Prod.map Prod.snd Prod.snd)) (diagonal Y) := by
  rw [map_snd_condCouplingMeasure_diagonal, ← condCouplingMeasure_setOf_snd_eq]
  exact condCouplingMeasure_setOf_snd_eq_pos hμ hpos

/-- Total-variation disagreement bound for fiber marginals under `condCouplingMeasure`. -/
theorem etvDist_comp_le_two_mul_condCouplingMeasure_ne
    {μCheck : Measure (X₁ × X₂)} [IsFiniteMeasure μCheck] {μ₁ : Measure X₁} {μ₂ : Measure X₂}
    {κ₁ : Kernel X₁ Y} [IsFiniteKernel κ₁] {κ₂ : Kernel X₂ Y}
    {κBar : Kernel (X₁ × X₂) (Y × Y)} [IsSFiniteKernel κBar]
    (hμ : IsCoupling μCheck μ₁ μ₂) (hκ : ∀ p, IsCoupling (κBar p) (κ₁ p.1) (κ₂ p.2)) :
    etvDist (κ₁ ∘ₘ μ₁) (κ₂ ∘ₘ μ₂) ≤ 2 * condCouplingMeasure μCheck κBar {q | q.1.2 ≠ q.2.2} := by
  have : IsFiniteMeasure μ₁ := hμ.fst_eq ▸ inferInstance
  refine (etvDist_le_two_mul_measure_compl_diagonal
    (isCoupling_map_snd_condCouplingMeasure hμ hκ)).trans_eq ?_
  rw [Measure.map_apply (measurable_snd.prodMap measurable_snd) measurableSet_diagonal.compl]; rfl

end FiberMeeting

section FourTargetConditionalCoupling
variable {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : Type*}
  [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃] [MeasurableSpace X₄]
  [MeasurableSpace Y₁] [MeasurableSpace Y₂] [MeasurableSpace Y₃] [MeasurableSpace Y₄]

/-- **Four-target pairwise conditional coupling measure** rearranging `μCheck ⊗ₘ κBar` into a
measure on `((X₁ × Y₁) × (X₂ × Y₂)) × ((X₃ × Y₃) × (X₄ × Y₄))` whose two outer components are the
first-pair and second-pair two-target conditional couplings. -/
def condPairwiseCouplingMeasure (μCheck : Measure ((X₁ × X₂) × (X₃ × X₄)))
    (κBar : Kernel ((X₁ × X₂) × (X₃ × X₄)) ((Y₁ × Y₂) × (Y₃ × Y₄))) :
    Measure (((X₁ × Y₁) × (X₂ × Y₂)) × ((X₃ × Y₃) × (X₄ × Y₄))) :=
  (condCouplingMeasure μCheck κBar).map
    (Prod.map (Equiv.prodProdProdComm X₁ X₂ Y₁ Y₂) (Equiv.prodProdProdComm X₃ X₄ Y₃ Y₄))

theorem condPairwiseCouplingMeasure_def (μCheck : Measure ((X₁ × X₂) × (X₃ × X₄)))
    (κBar : Kernel ((X₁ × X₂) × (X₃ × X₄)) ((Y₁ × Y₂) × (Y₃ × Y₄))) :
    condPairwiseCouplingMeasure μCheck κBar =
      (condCouplingMeasure μCheck κBar).map
        (Prod.map (Equiv.prodProdProdComm X₁ X₂ Y₁ Y₂) (Equiv.prodProdProdComm X₃ X₄ Y₃ Y₄)) := by
  rfl

/-- Single-pushforward representation of `condPairwiseCouplingMeasure` from `μCheck ⊗ₘ κBar`. -/
theorem condPairwiseCouplingMeasure_eq_map_compProd (μCheck : Measure ((X₁ × X₂) × (X₃ × X₄)))
    (κBar : Kernel ((X₁ × X₂) × (X₃ × X₄)) ((Y₁ × Y₂) × (Y₃ × Y₄))) :
    condPairwiseCouplingMeasure μCheck κBar =
      (μCheck ⊗ₘ κBar).map (fun w ↦ (((w.1.1.1, w.2.1.1), (w.1.1.2, w.2.1.2)),
        ((w.1.2.1, w.2.2.1), (w.1.2.2, w.2.2.2)))) := by
  rw [condPairwiseCouplingMeasure, condCouplingMeasure,
    Measure.map_map (measurable_prodProdProdComm.prodMap measurable_prodProdProdComm)
      measurable_prodProdProdComm]; rfl

@[simp, grind =] theorem condPairwiseCouplingMeasure_zero_left
    (κBar : Kernel ((X₁ × X₂) × (X₃ × X₄)) ((Y₁ × Y₂) × (Y₃ × Y₄))) :
    condPairwiseCouplingMeasure (0 : Measure ((X₁ × X₂) × (X₃ × X₄))) κBar = 0 := by
  simp [condPairwiseCouplingMeasure]

@[simp, grind =] theorem condPairwiseCouplingMeasure_zero_right
    (μCheck : Measure ((X₁ × X₂) × (X₃ × X₄))) :
    condPairwiseCouplingMeasure μCheck
      (0 : Kernel ((X₁ × X₂) × (X₃ × X₄)) ((Y₁ × Y₂) × (Y₃ × Y₄))) = 0 := by
  simp [condPairwiseCouplingMeasure]

/-- `condPairwiseCouplingMeasure μCheck κBar` is always s-finite. -/
instance instSFiniteCondPairwiseCouplingMeasure (μCheck : Measure ((X₁ × X₂) × (X₃ × X₄)))
    (κBar : Kernel ((X₁ × X₂) × (X₃ × X₄)) ((Y₁ × Y₂) × (Y₃ × Y₄))) :
    SFinite (condPairwiseCouplingMeasure μCheck κBar) := by
  rw [condPairwiseCouplingMeasure]; infer_instance

/-- `condPairwiseCouplingMeasure μCheck κBar` is finite when `μCheck` and `κBar` are finite. -/
instance instIsFiniteMeasureCondPairwiseCouplingMeasure
    (μCheck : Measure ((X₁ × X₂) × (X₃ × X₄))) [IsFiniteMeasure μCheck]
    (κBar : Kernel ((X₁ × X₂) × (X₃ × X₄)) ((Y₁ × Y₂) × (Y₃ × Y₄))) [IsFiniteKernel κBar] :
    IsFiniteMeasure (condPairwiseCouplingMeasure μCheck κBar) := by
  rw [condPairwiseCouplingMeasure]; infer_instance

/-- `condPairwiseCouplingMeasure μCheck κBar` is a probability measure when `μCheck` is a
probability measure and `κBar` is a Markov kernel. -/
instance instIsProbabilityMeasureCondPairwiseCouplingMeasure
    (μCheck : Measure ((X₁ × X₂) × (X₃ × X₄))) [IsProbabilityMeasure μCheck]
    (κBar : Kernel ((X₁ × X₂) × (X₃ × X₄)) ((Y₁ × Y₂) × (Y₃ × Y₄))) [IsMarkovKernel κBar] :
    IsProbabilityMeasure (condPairwiseCouplingMeasure μCheck κBar) := by
  rw [condPairwiseCouplingMeasure]; infer_instance

@[simp, grind =] theorem condPairwiseCouplingMeasure_univ
    (μCheck : Measure ((X₁ × X₂) × (X₃ × X₄))) [SFinite μCheck]
    (κBar : Kernel ((X₁ × X₂) × (X₃ × X₄)) ((Y₁ × Y₂) × (Y₃ × Y₄))) [IsMarkovKernel κBar] :
    condPairwiseCouplingMeasure μCheck κBar univ = μCheck univ := by
  rw [condPairwiseCouplingMeasure,
    Measure.map_apply (measurable_prodProdProdComm.prodMap measurable_prodProdProdComm) .univ,
    preimage_univ, condCouplingMeasure_univ]

section PairwiseMarginals
variable {μCheck : Measure ((X₁ × X₂) × (X₃ × X₄))} [SFinite μCheck]
  {μCheckF : Measure (X₁ × X₂)} {μCheckC : Measure (X₃ × X₄)}
  {κBar : Kernel ((X₁ × X₂) × (X₃ × X₄)) ((Y₁ × Y₂) × (Y₃ × Y₄))} [IsSFiniteKernel κBar]
  {κBarF : Kernel (X₁ × X₂) (Y₁ × Y₂)} {κBarC : Kernel (X₃ × X₄) (Y₃ × Y₄)}

/-- **First-pair marginal of four-target conditional coupling**: when `μCheck.fst = μCheckF` and
`(κBar z).fst = κBarF z.1`, `(condPairwiseCouplingMeasure μCheck κBar).fst` equals
`condCouplingMeasure μCheckF κBarF`. -/
theorem fst_condPairwiseCouplingMeasure [IsSFiniteKernel κBarF]
    (hμF : μCheck.fst = μCheckF) (hκF : ∀ z, (κBar z).fst = κBarF z.1) :
    (condPairwiseCouplingMeasure μCheck κBar).fst = condCouplingMeasure μCheckF κBarF := by
  rw [condPairwiseCouplingMeasure, Measure.fst,
    Measure.map_map measurable_fst
      (measurable_prodProdProdComm.prodMap measurable_prodProdProdComm)]
  have hcomp : Prod.fst ∘ Prod.map (Equiv.prodProdProdComm X₁ X₂ Y₁ Y₂)
      (Equiv.prodProdProdComm X₃ X₄ Y₃ Y₄) =
      Equiv.prodProdProdComm X₁ X₂ Y₁ Y₂ ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map measurable_prodProdProdComm measurable_fst, ← Measure.fst,
    fst_condCouplingMeasure_of_fst_eq hμF hκF, condCouplingMeasure]

/-- **Second-pair marginal of four-target conditional coupling**: when `μCheck.snd = μCheckC` and
`(κBar z).snd = κBarC z.2`, `(condPairwiseCouplingMeasure μCheck κBar).snd` equals
`condCouplingMeasure μCheckC κBarC`. -/
theorem snd_condPairwiseCouplingMeasure [IsSFiniteKernel κBarC]
    (hμC : μCheck.snd = μCheckC) (hκC : ∀ z, (κBar z).snd = κBarC z.2) :
    (condPairwiseCouplingMeasure μCheck κBar).snd = condCouplingMeasure μCheckC κBarC := by
  rw [condPairwiseCouplingMeasure, Measure.snd,
    Measure.map_map measurable_snd
      (measurable_prodProdProdComm.prodMap measurable_prodProdProdComm)]
  have hcomp : Prod.snd ∘ Prod.map (Equiv.prodProdProdComm X₁ X₂ Y₁ Y₂)
      (Equiv.prodProdProdComm X₃ X₄ Y₃ Y₄) =
      Equiv.prodProdProdComm X₃ X₄ Y₃ Y₄ ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map measurable_prodProdProdComm measurable_snd, ← Measure.snd,
    snd_condCouplingMeasure_of_snd_eq hμC hκC, condCouplingMeasure]

/-- **Four-target pairwise conditional coupling theorem**: `condPairwiseCouplingMeasure μCheck κBar`
couples `condCouplingMeasure μCheckF κBarF` and `condCouplingMeasure μCheckC κBarC`. -/
theorem isCoupling_condPairwiseCouplingMeasure [IsSFiniteKernel κBarF] [IsSFiniteKernel κBarC]
    (hμ : IsCoupling μCheck μCheckF μCheckC)
    (hκ : ∀ z, IsCoupling (κBar z) (κBarF z.1) (κBarC z.2)) :
    IsCoupling (condPairwiseCouplingMeasure μCheck κBar)
      (condCouplingMeasure μCheckF κBarF) (condCouplingMeasure μCheckC κBarC) :=
  ⟨fst_condPairwiseCouplingMeasure hμ.fst_eq fun z ↦ (hκ z).fst_eq,
    snd_condPairwiseCouplingMeasure hμ.snd_eq fun z ↦ (hκ z).snd_eq⟩

/-- First single-chain joint marginal `μ₁ ⊗ₘ κ₁` of `condPairwiseCouplingMeasure`. -/
theorem fst_fst_condPairwiseCouplingMeasure [IsSFiniteKernel κBarF]
    {μ₁ : Measure X₁} {κ₁ : Kernel X₁ Y₁} [IsSFiniteKernel κ₁]
    (hμF : μCheck.fst = μCheckF) (hμ₁ : μCheckF.fst = μ₁)
    (hκF : ∀ z, (κBar z).fst = κBarF z.1) (hκ₁ : ∀ p, (κBarF p).fst = κ₁ p.1) :
    (condPairwiseCouplingMeasure μCheck κBar).fst.fst = μ₁ ⊗ₘ κ₁ := by
  have : SFinite μCheckF := hμF ▸ inferInstance
  rw [fst_condPairwiseCouplingMeasure hμF hκF, fst_condCouplingMeasure_of_fst_eq hμ₁ hκ₁]

/-- Second single-chain joint marginal `μ₂ ⊗ₘ κ₂` of `condPairwiseCouplingMeasure`. -/
theorem snd_fst_condPairwiseCouplingMeasure [IsSFiniteKernel κBarF]
    {μ₂ : Measure X₂} {κ₂ : Kernel X₂ Y₂} [IsSFiniteKernel κ₂]
    (hμF : μCheck.fst = μCheckF) (hμ₂ : μCheckF.snd = μ₂)
    (hκF : ∀ z, (κBar z).fst = κBarF z.1) (hκ₂ : ∀ p, (κBarF p).snd = κ₂ p.2) :
    (condPairwiseCouplingMeasure μCheck κBar).fst.snd = μ₂ ⊗ₘ κ₂ := by
  have : SFinite μCheckF := hμF ▸ inferInstance
  rw [fst_condPairwiseCouplingMeasure hμF hκF, snd_condCouplingMeasure_of_snd_eq hμ₂ hκ₂]

/-- Third single-chain joint marginal `μ₃ ⊗ₘ κ₃` of `condPairwiseCouplingMeasure`. -/
theorem fst_snd_condPairwiseCouplingMeasure [IsSFiniteKernel κBarC]
    {μ₃ : Measure X₃} {κ₃ : Kernel X₃ Y₃} [IsSFiniteKernel κ₃]
    (hμC : μCheck.snd = μCheckC) (hμ₃ : μCheckC.fst = μ₃)
    (hκC : ∀ z, (κBar z).snd = κBarC z.2) (hκ₃ : ∀ q, (κBarC q).fst = κ₃ q.1) :
    (condPairwiseCouplingMeasure μCheck κBar).snd.fst = μ₃ ⊗ₘ κ₃ := by
  have : SFinite μCheckC := hμC ▸ inferInstance
  rw [snd_condPairwiseCouplingMeasure hμC hκC, fst_condCouplingMeasure_of_fst_eq hμ₃ hκ₃]

/-- Fourth single-chain joint marginal `μ₄ ⊗ₘ κ₄` of `condPairwiseCouplingMeasure`. -/
theorem snd_snd_condPairwiseCouplingMeasure [IsSFiniteKernel κBarC]
    {μ₄ : Measure X₄} {κ₄ : Kernel X₄ Y₄} [IsSFiniteKernel κ₄]
    (hμC : μCheck.snd = μCheckC) (hμ₄ : μCheckC.snd = μ₄)
    (hκC : ∀ z, (κBar z).snd = κBarC z.2) (hκ₄ : ∀ q, (κBarC q).snd = κ₄ q.2) :
    (condPairwiseCouplingMeasure μCheck κBar).snd.snd = μ₄ ⊗ₘ κ₄ := by
  have : SFinite μCheckC := hμC ▸ inferInstance
  rw [snd_condPairwiseCouplingMeasure hμC hκC, snd_condCouplingMeasure_of_snd_eq hμ₄ hκ₄]

/-- First-pair joint marginal coupling `(μ₁ ⊗ₘ κ₁, μ₂ ⊗ₘ κ₂)` preserved by
`condPairwiseCouplingMeasure`. -/
theorem isCoupling_fst_condPairwiseCouplingMeasure [IsSFiniteKernel κBarF]
    {μ₁ : Measure X₁} {μ₂ : Measure X₂}
    {κ₁ : Kernel X₁ Y₁} [IsSFiniteKernel κ₁] {κ₂ : Kernel X₂ Y₂} [IsSFiniteKernel κ₂]
    (hμF : μCheck.fst = μCheckF) (hF : IsCoupling μCheckF μ₁ μ₂)
    (hκF : ∀ z, (κBar z).fst = κBarF z.1) (hκ₁₂ : ∀ p, IsCoupling (κBarF p) (κ₁ p.1) (κ₂ p.2)) :
    IsCoupling (condPairwiseCouplingMeasure μCheck κBar).fst (μ₁ ⊗ₘ κ₁) (μ₂ ⊗ₘ κ₂) := by
  have : SFinite μCheckF := hμF ▸ inferInstance
  rw [fst_condPairwiseCouplingMeasure hμF hκF]; exact isCoupling_condCouplingMeasure hF hκ₁₂

/-- Second-pair joint marginal coupling `(μ₃ ⊗ₘ κ₃, μ₄ ⊗ₘ κ₄)` preserved by
`condPairwiseCouplingMeasure`. -/
theorem isCoupling_snd_condPairwiseCouplingMeasure [IsSFiniteKernel κBarC]
    {μ₃ : Measure X₃} {μ₄ : Measure X₄}
    {κ₃ : Kernel X₃ Y₃} [IsSFiniteKernel κ₃] {κ₄ : Kernel X₄ Y₄} [IsSFiniteKernel κ₄]
    (hμC : μCheck.snd = μCheckC) (hC : IsCoupling μCheckC μ₃ μ₄)
    (hκC : ∀ z, (κBar z).snd = κBarC z.2) (hκ₃₄ : ∀ q, IsCoupling (κBarC q) (κ₃ q.1) (κ₄ q.2)) :
    IsCoupling (condPairwiseCouplingMeasure μCheck κBar).snd (μ₃ ⊗ₘ κ₃) (μ₄ ⊗ₘ κ₄) := by
  have : SFinite μCheckC := hμC ▸ inferInstance
  rw [snd_condPairwiseCouplingMeasure hμC hκC]; exact isCoupling_condCouplingMeasure hC hκ₃₄

end PairwiseMarginals
end FourTargetConditionalCoupling

/-! ### Part 2: Multivariate Gaussian Reflection Maximal Coupling -/

section ReflectionMaps
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Unit-covariance reflection second-draw map**: given standardized mean displacement `z : E`,
Gaussian draw `ξ : E`, and uniform draw `u : ℝ`, returns `ξ` when `z = 0`, accepts the coalescent
shift `ξ + z` when `u ≤ exp (-⟪ξ, z⟫ - ‖z‖² / 2)`, and otherwise reflects `ξ` across `(ℝ ∙ z)ᗮ`. -/
def unitReflectionPartner (z ξ : E) (u : ℝ) : E := by
  classical
  exact if z = 0 then ξ
    else if u ≤ Real.exp (-inner ℝ ξ z - ‖z‖ ^ 2 / 2) then ξ + z
    else mirrorMap LinearIsometry.id z ξ

theorem unitReflectionPartner_def (z ξ : E) (u : ℝ) [Decidable (z = 0)] :
    unitReflectionPartner z ξ u =
      if z = 0 then ξ
      else if u ≤ Real.exp (-inner ℝ ξ z - ‖z‖ ^ 2 / 2) then ξ + z
      else mirrorMap LinearIsometry.id z ξ := by
  unfold unitReflectionPartner; congr 1

@[simp, grind =] theorem unitReflectionPartner_zero (ξ : E) (u : ℝ) :
    unitReflectionPartner (0 : E) ξ u = ξ := by classical simp [unitReflectionPartner_def]

/-- Formula for `unitReflectionPartner` when `z ≠ 0`. -/
theorem unitReflectionPartner_of_ne_zero {z : E} (hz : z ≠ 0) (ξ : E) (u : ℝ) :
    unitReflectionPartner z ξ u =
      if u ≤ Real.exp (-inner ℝ ξ z - ‖z‖ ^ 2 / 2) then ξ + z
      else mirrorMap LinearIsometry.id z ξ := by classical simp [unitReflectionPartner_def, hz]

/-- When `u ≤ exp (-⟪ξ, z⟫ - ‖z‖² / 2)`, `unitReflectionPartner z ξ u` equals `ξ + z`. -/
theorem unitReflectionPartner_of_le {z ξ : E} {u : ℝ}
    (hu : u ≤ Real.exp (-inner ℝ ξ z - ‖z‖ ^ 2 / 2)) :
    unitReflectionPartner z ξ u = ξ + z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [unitReflectionPartner_of_ne_zero hz]; simp [hu]

/-- When `z ≠ 0` and `exp (-⟪ξ, z⟫ - ‖z‖² / 2) < u`, `unitReflectionPartner` reflects `ξ`. -/
theorem unitReflectionPartner_of_gt {z ξ : E} {u : ℝ} (hz : z ≠ 0)
    (hu : Real.exp (-inner ℝ ξ z - ‖z‖ ^ 2 / 2) < u) :
    unitReflectionPartner z ξ u = mirrorMap LinearIsometry.id z ξ := by
  rw [unitReflectionPartner_of_ne_zero hz]; simp [not_le.mpr hu]

/-- Householder shift identity: `mirrorMap LinearIsometry.id z (y - z)` equals
`mirrorMap LinearIsometry.id z y + z`. -/
theorem mirrorMap_id_sub_self (z y : E) :
    mirrorMap LinearIsometry.id z (y - z) = mirrorMap LinearIsometry.id z y + z := by
  rw [map_sub, mirrorMap_eq_neg_of_apply (P := LinearIsometry.id) (u := z) (v := z) rfl,
    sub_neg_eq_add]

/-- Householder shift-norm identity: `‖mirrorMap LinearIsometry.id z y + z‖ = ‖y - z‖`. -/
theorem norm_mirrorMap_id_add_self (z y : E) :
    ‖mirrorMap LinearIsometry.id z y + z‖ = ‖y - z‖ := by
  rw [← mirrorMap_id_sub_self, norm_mirrorMap]

/-- **Invertible-scale reflection coupling pair** for Gaussian means `m₁, m₂ : E` and continuous
linear equivalence `A : E ≃L[ℝ] E`. -/
def reflectionCouplingPair (m₁ m₂ : E) (A : E ≃L[ℝ] E) (ξ : E) (u : ℝ) : E × E := by
  classical
  exact (m₁ + A ξ, if m₁ = m₂ then m₁ + A ξ
    else m₂ + A (unitReflectionPartner (A.symm (m₁ - m₂)) ξ u))

theorem reflectionCouplingPair_def (m₁ m₂ : E) (A : E ≃L[ℝ] E) (ξ : E) (u : ℝ)
    [Decidable (m₁ = m₂)] :
    reflectionCouplingPair m₁ m₂ A ξ u =
      (m₁ + A ξ, if m₁ = m₂ then m₁ + A ξ
        else m₂ + A (unitReflectionPartner (A.symm (m₁ - m₂)) ξ u)) := by
  unfold reflectionCouplingPair; congr 2

@[simp, grind =] theorem reflectionCouplingPair_self (m : E) (A : E ≃L[ℝ] E) (ξ : E) (u : ℝ) :
    reflectionCouplingPair m m A ξ u = (m + A ξ, m + A ξ) := by
  classical simp [reflectionCouplingPair_def]

/-- Uniform affine factorization of `reflectionCouplingPair` valid whether `m₁ = m₂` or `m₁ ≠ m₂`.
-/
theorem reflectionCouplingPair_eq_prodMk (m₁ m₂ : E) (A : E ≃L[ℝ] E) (ξ : E) (u : ℝ) :
    reflectionCouplingPair m₁ m₂ A ξ u =
      (m₁ + A ξ, m₂ + A (unitReflectionPartner (A.symm (m₁ - m₂)) ξ u)) := by
  classical
  by_cases h : m₁ = m₂
  · subst h; simp
  · rw [reflectionCouplingPair_def]; simp [h]

section Measurability
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private lemma measurable_unitReflectionPartner_uncurry :
    Measurable fun q : (E × E) × ℝ ↦ unitReflectionPartner q.1.1 q.1.2 q.2 := by
  classical
  have hz0 : MeasurableSet {q : (E × E) × ℝ | q.1.1 = 0} :=
    isClosed_eq (continuous_fst.comp continuous_fst) continuous_const |>.measurableSet
  have hle : MeasurableSet {q : (E × E) × ℝ |
      q.2 ≤ Real.exp (-inner ℝ q.1.2 q.1.1 - ‖q.1.1‖ ^ 2 / 2)} :=
    (isClosed_le continuous_snd (by fun_prop)).measurableSet
  have hmir : Measurable fun q : (E × E) × ℝ ↦ mirrorMap LinearIsometry.id q.1.1 q.1.2 := by
    have heq : (fun q : (E × E) × ℝ ↦ mirrorMap LinearIsometry.id q.1.1 q.1.2) =
        fun q ↦ q.1.2 - (2 * inner ℝ q.1.1 q.1.2 / ‖q.1.1‖ ^ 2) • q.1.1 :=
      funext fun q ↦ mirrorMap_apply_eq LinearIsometry.id q.1.1 q.1.2
    rw [heq]; fun_prop
  have hbody : (fun q : (E × E) × ℝ ↦ unitReflectionPartner q.1.1 q.1.2 q.2) =
      fun q ↦ if q.1.1 = 0 then q.1.2
        else if q.2 ≤ Real.exp (-inner ℝ q.1.2 q.1.1 - ‖q.1.1‖ ^ 2 / 2) then q.1.2 + q.1.1
        else mirrorMap LinearIsometry.id q.1.1 q.1.2 :=
    funext fun q ↦ unitReflectionPartner_def q.1.1 q.1.2 q.2
  rw [hbody]
  exact Measurable.ite hz0 (by fun_prop) (Measurable.ite hle (by fun_prop) hmir)

private lemma measurable_unitReflectionPartner (z : E) :
    Measurable fun p : E × ℝ ↦ unitReflectionPartner z p.1 p.2 :=
  measurable_unitReflectionPartner_uncurry.comp
    (by fun_prop : Measurable fun p : E × ℝ ↦ ((z, p.1), p.2))

private lemma measurable_reflectionCouplingPair_uncurry (A : E ≃L[ℝ] E) :
    Measurable fun q : (E × E) × (E × ℝ) ↦ reflectionCouplingPair q.1.1 q.1.2 A q.2.1 q.2.2 := by
  have heq : (fun q : (E × E) × (E × ℝ) ↦ reflectionCouplingPair q.1.1 q.1.2 A q.2.1 q.2.2) =
      fun q ↦ (q.1.1 + A q.2.1,
        q.1.2 + A (unitReflectionPartner (A.symm (q.1.1 - q.1.2)) q.2.1 q.2.2)) :=
    funext fun q ↦ reflectionCouplingPair_eq_prodMk q.1.1 q.1.2 A q.2.1 q.2.2
  rw [heq]
  have harg : Measurable fun q : (E × E) × (E × ℝ) ↦
      ((A.symm (q.1.1 - q.1.2), q.2.1), q.2.2) := by fun_prop
  exact (by fun_prop : Measurable fun q : (E × E) × (E × ℝ) ↦ q.1.1 + A q.2.1).prodMk
    ((measurable_snd.comp measurable_fst).add
      (A.continuous.measurable.comp (measurable_unitReflectionPartner_uncurry.comp harg)))

private lemma measurable_reflectionCouplingPair (m₁ m₂ : E) (A : E ≃L[ℝ] E) :
    Measurable fun p : E × ℝ ↦ reflectionCouplingPair m₁ m₂ A p.1 p.2 :=
  (measurable_reflectionCouplingPair_uncurry A).comp
    (by fun_prop : Measurable fun p : E × ℝ ↦ ((m₁, m₂), p))

end Measurability
end ReflectionMaps

section GaussianReflectionCoupling

private instance instIsProbabilityMeasureVolumeRestrictIcc :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

private lemma volume_restrict_Icc_Iic (r : ℝ) :
    (volume.restrict (Icc (0 : ℝ) 1)) {u : ℝ | u ≤ r} = ENNReal.ofReal (min r 1) := by
  change (volume.restrict (Icc (0 : ℝ) 1)) (Iic r) = ENNReal.ofReal (min r 1)
  rw [Measure.restrict_apply measurableSet_Iic]
  have hset : Iic r ∩ Icc (0 : ℝ) 1 = Icc 0 (min r 1) := by
    ext u; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto
  rw [hset, Real.volume_Icc, sub_zero]

private lemma volume_restrict_Icc_not_le {r : ℝ} (hr : 0 ≤ r) :
    (volume.restrict (Icc (0 : ℝ) 1)) {u : ℝ | ¬ u ≤ r} = ENNReal.ofReal (1 - min r 1) := by
  have h1 : (volume.restrict (Icc (0 : ℝ) 1)) (Iic r)ᶜ =
      ENNReal.ofReal 1 - ENNReal.ofReal (min r 1) := by
    rw [measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, ← ENNReal.ofReal_one]
    exact congrArg (ENNReal.ofReal 1 - ·) (volume_restrict_Icc_Iic r)
  exact h1.trans (ENNReal.ofReal_sub 1 (le_min hr zero_le_one)).symm

/-- **Auxiliary Gaussian–uniform driving measure** `(stdGaussian (EuclideanSpace ℝ ι)).prod
(volume.restrict (Set.Icc 0 1))` on `EuclideanSpace ℝ ι × ℝ`. -/
def reflectionAuxMeasure (ι : Type*) [Fintype ι] : Measure (EuclideanSpace ℝ ι × ℝ) :=
  (stdGaussian (EuclideanSpace ℝ ι)).prod (volume.restrict (Icc (0 : ℝ) 1))

theorem reflectionAuxMeasure_def (ι : Type*) [Fintype ι] :
    reflectionAuxMeasure ι =
      (stdGaussian (EuclideanSpace ℝ ι)).prod (volume.restrict (Icc (0 : ℝ) 1)) := by rfl

variable {ι : Type*} [Fintype ι]

/-- `reflectionAuxMeasure ι` is a probability measure. -/
instance instIsProbabilityMeasureReflectionAuxMeasure :
    IsProbabilityMeasure (reflectionAuxMeasure ι) := by
  rw [reflectionAuxMeasure]; infer_instance

@[simp, grind =] theorem fst_reflectionAuxMeasure :
    (reflectionAuxMeasure ι).fst = stdGaussian (EuclideanSpace ℝ ι) := by
  rw [reflectionAuxMeasure, Measure.fst_prod]

private def stdGaussianDensityReal (x : EuclideanSpace ℝ ι) : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)

private lemma stdGaussianDensityReal_nonneg (x : EuclideanSpace ℝ ι) :
    0 ≤ stdGaussianDensityReal x := by dsimp [stdGaussianDensityReal]; positivity

private lemma measurable_stdGaussianDensityReal :
    Measurable (stdGaussianDensityReal (ι := ι)) := by unfold stdGaussianDensityReal; fun_prop

private lemma stdGaussianDensityReal_mul_exp (ξ z : EuclideanSpace ℝ ι) :
    stdGaussianDensityReal ξ * Real.exp (-inner ℝ ξ z - ‖z‖ ^ 2 / 2) =
      stdGaussianDensityReal (ξ + z) := by
  dsimp [stdGaussianDensityReal]
  rw [mul_assoc, ← Real.exp_add]; congr 2; rw [norm_add_sq_real]; ring

private lemma stdGaussianDensityReal_mirrorMap (z y : EuclideanSpace ℝ ι) :
    stdGaussianDensityReal (mirrorMap LinearIsometry.id z y) = stdGaussianDensityReal y := by
  simp only [stdGaussianDensityReal, norm_mirrorMap]

/-- **Exact standard Gaussian law of `unitReflectionPartner`**: pushing `reflectionAuxMeasure ι`
forward along `(ξ, u) ↦ unitReflectionPartner z ξ u` recovers `stdGaussian (EuclideanSpace ℝ ι)`.
-/
theorem map_unitReflectionPartner_reflectionAuxMeasure (z : EuclideanSpace ℝ ι) :
    (reflectionAuxMeasure ι).map (fun p ↦ unitReflectionPartner z p.1 p.2) =
      stdGaussian (EuclideanSpace ℝ ι) := by
  have hmeas_part := measurable_unitReflectionPartner z
  by_cases hz : z = 0
  · subst hz
    have hfun : (fun p : EuclideanSpace ℝ ι × ℝ ↦ unitReflectionPartner 0 p.1 p.2) = Prod.fst :=
      funext fun p ↦ unitReflectionPartner_zero p.1 p.2
    rw [hfun, ← Measure.fst, fst_reflectionAuxMeasure]
  · ext s hs
    rw [Measure.map_apply hmeas_part hs, reflectionAuxMeasure, Measure.prod_apply (hmeas_part hs)]
    let r : EuclideanSpace ℝ ι → ℝ := fun ξ ↦ Real.exp (-inner ℝ ξ z - ‖z‖ ^ 2 / 2)
    let R : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
      mirrorMapEquiv (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ ι)) z
    have hR_apply : ∀ ξ, R ξ = mirrorMap LinearIsometry.id z ξ := fun ξ ↦ by simp [R]
    have hR_inv : ∀ y, R (R y) = y := fun y ↦ by rw [hR_apply, hR_apply, mirrorMap_id_involutive]
    have hslice : ∀ ξ : EuclideanSpace ℝ ι,
        (volume.restrict (Icc (0 : ℝ) 1)) (Prod.mk ξ ⁻¹'
          ((fun p : EuclideanSpace ℝ ι × ℝ ↦ unitReflectionPartner z p.1 p.2) ⁻¹' s)) =
          s.indicator (fun _ ↦ ENNReal.ofReal (min (r ξ) 1)) (ξ + z) +
            s.indicator (fun _ ↦ ENNReal.ofReal (1 - min (r ξ) 1)) (R ξ) := fun ξ ↦ by
      have hr0 : 0 ≤ r ξ := (Real.exp_pos _).le
      have hset : Prod.mk ξ ⁻¹'
          ((fun p : EuclideanSpace ℝ ι × ℝ ↦ unitReflectionPartner z p.1 p.2) ⁻¹' s) =
          {u : ℝ | (if u ≤ r ξ then ξ + z else R ξ) ∈ s} := by
        ext u; simp [unitReflectionPartner_of_ne_zero hz, r, hR_apply]
      rw [hset]
      by_cases h1 : ξ + z ∈ s <;> by_cases h2 : R ξ ∈ s
      · have hu : {u : ℝ | (if u ≤ r ξ then ξ + z else R ξ) ∈ s} = univ := by
          ext u; by_cases hle : u ≤ r ξ <;> simp [hle, h1, h2]
        rw [hu, measure_univ, Set.indicator_of_mem h1, Set.indicator_of_mem h2,
          ← ENNReal.ofReal_add (le_min hr0 zero_le_one) (sub_nonneg.mpr (min_le_right _ _)),
          add_sub_cancel, ENNReal.ofReal_one]
      · have hu : {u : ℝ | (if u ≤ r ξ then ξ + z else R ξ) ∈ s} = {u : ℝ | u ≤ r ξ} := by
          ext u; by_cases hle : u ≤ r ξ <;> simp [hle, h1, h2]
        rw [hu, volume_restrict_Icc_Iic, Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
          add_zero]
      · have hu : {u : ℝ | (if u ≤ r ξ then ξ + z else R ξ) ∈ s} = {u : ℝ | ¬ u ≤ r ξ} := by
          ext u
          by_cases hle : u ≤ r ξ
          · simp [hle, h1]
          · simp [hle, lt_of_not_ge hle, h2]
        rw [hu, volume_restrict_Icc_not_le hr0, Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          zero_add]
      · have hu : {u : ℝ | (if u ≤ r ξ then ξ + z else R ξ) ∈ s} = ∅ := by
          ext u; by_cases hle : u ≤ r ξ <;> simp [hle, h1, h2]
        rw [hu, measure_empty, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
    simp_rw [hslice]
    have hdens : stdGaussian (EuclideanSpace ℝ ι) =
        volume.withDensity (fun ξ ↦ ENNReal.ofReal (stdGaussianDensityReal ξ)) :=
      TauCeti.Probability.stdGaussian_eq_withDensity
    have hm1 : Measurable fun ξ : EuclideanSpace ℝ ι ↦
        s.indicator (fun _ ↦ ENNReal.ofReal (min (r ξ) 1)) (ξ + z) := by
      change Measurable (((fun ξ ↦ ξ + z) ⁻¹' s).indicator fun ξ ↦ ENNReal.ofReal (min (r ξ) 1))
      exact (Measurable.ennreal_ofReal (by fun_prop)).indicator (measurable_add_const z hs)
    have hm2 : Measurable fun ξ : EuclideanSpace ℝ ι ↦
        s.indicator (fun _ ↦ ENNReal.ofReal (1 - min (r ξ) 1)) (R ξ) := by
      change Measurable ((R ⁻¹' s).indicator fun ξ ↦ ENNReal.ofReal (1 - min (r ξ) 1))
      exact (Measurable.ennreal_ofReal (by fun_prop)).indicator (R.continuous.measurable hs)
    rw [lintegral_add_left hm1, hdens,
      lintegral_withDensity_eq_lintegral_mul _ measurable_stdGaussianDensityReal.ennreal_ofReal hm1,
      lintegral_withDensity_eq_lintegral_mul _ measurable_stdGaussianDensityReal.ennreal_ofReal hm2]
    simp_rw [Pi.mul_apply]
    let g₁ : EuclideanSpace ℝ ι → ℝ≥0∞ := fun y ↦ s.indicator (fun y ↦ ENNReal.ofReal
      (min (stdGaussianDensityReal y) (stdGaussianDensityReal (y - z)))) y
    have hI₁ : (∫⁻ ξ, ENNReal.ofReal (stdGaussianDensityReal ξ) *
        s.indicator (fun _ ↦ ENNReal.ofReal (min (r ξ) 1)) (ξ + z) ∂volume) =
        ∫⁻ y, g₁ y ∂volume := by
      rw [← lintegral_add_right_eq_self g₁ z]
      refine lintegral_congr fun ξ ↦ ?_
      by_cases hmem : ξ + z ∈ s
      · simp only [g₁, Set.indicator_of_mem hmem, add_sub_cancel_right]
        rw [← ENNReal.ofReal_mul (stdGaussianDensityReal_nonneg ξ),
          mul_min_of_nonneg _ _ (stdGaussianDensityReal_nonneg ξ), mul_one,
          stdGaussianDensityReal_mul_exp]
      · simp [g₁, Set.indicator_of_notMem hmem]
    let g₂ : EuclideanSpace ℝ ι → ℝ≥0∞ := fun y ↦ s.indicator (fun y ↦ ENNReal.ofReal
      (stdGaussianDensityReal y -
        min (stdGaussianDensityReal y) (stdGaussianDensityReal (y - z)))) y
    have hI₂ : (∫⁻ ξ, ENNReal.ofReal (stdGaussianDensityReal ξ) *
        s.indicator (fun _ ↦ ENNReal.ofReal (1 - min (r ξ) 1)) (R ξ) ∂volume) =
        ∫⁻ y, g₂ y ∂volume := by
      rw [← R.measurePreserving.lintegral_comp_emb R.toMeasurableEquiv.measurableEmbedding]
      refine lintegral_congr fun ξ ↦ ?_
      rw [hR_inv ξ]
      by_cases hmem : ξ ∈ s
      · simp only [g₂, Set.indicator_of_mem hmem]
        have hφR : stdGaussianDensityReal (R ξ) = stdGaussianDensityReal ξ := by
          rw [hR_apply]; exact stdGaussianDensityReal_mirrorMap z ξ
        have hrR : stdGaussianDensityReal (R ξ) * r (R ξ) = stdGaussianDensityReal (ξ - z) := by
          rw [stdGaussianDensityReal_mul_exp, hR_apply]
          simp only [stdGaussianDensityReal, norm_mirrorMap_id_add_self]
        rw [← ENNReal.ofReal_mul (stdGaussianDensityReal_nonneg (R ξ)), mul_sub, mul_one,
          mul_min_of_nonneg _ _ (stdGaussianDensityReal_nonneg (R ξ)), mul_one, hrR, hφR, min_comm]
      · simp [g₂, Set.indicator_of_notMem hmem]
    have hg₁_meas : Measurable g₁ :=
      ((measurable_stdGaussianDensityReal.min
        (measurable_stdGaussianDensityReal.comp (measurable_sub_const z))).ennreal_ofReal).indicator
        hs
    rw [hI₁, hI₂, ← lintegral_add_left hg₁_meas, withDensity_apply _ hs, ← lintegral_indicator hs]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ s
    · simp only [g₁, g₂, Set.indicator_of_mem hy]
      rw [← ENNReal.ofReal_add
        (le_min (stdGaussianDensityReal_nonneg y) (stdGaussianDensityReal_nonneg (y - z)))
        (sub_nonneg.mpr (min_le_left _ _)), add_sub_cancel]
    · simp [g₁, g₂, Set.indicator_of_notMem hy]

/-- **Multivariate Gaussian reflection maximal coupling measure** for means `m₁, m₂` and invertible
scale operator `A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι`. -/
def reflectionMaximalMeasure (m₁ m₂ : EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  (reflectionAuxMeasure ι).map (fun p ↦ reflectionCouplingPair m₁ m₂ A p.1 p.2)

theorem reflectionMaximalMeasure_def (m₁ m₂ : EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    reflectionMaximalMeasure m₁ m₂ A =
      (reflectionAuxMeasure ι).map (fun p ↦ reflectionCouplingPair m₁ m₂ A p.1 p.2) := by rfl

/-- `reflectionMaximalMeasure m₁ m₂ A` is a probability measure. -/
instance instIsProbabilityMeasureReflectionMaximalMeasure (m₁ m₂ : EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (reflectionMaximalMeasure m₁ m₂ A) := by
  rw [reflectionMaximalMeasure]; infer_instance

/-- **Multivariate Gaussian reflection maximal coupling kernel** mapping `(m₁, m₂)` to
`reflectionMaximalMeasure m₁ m₂ A`. -/
def reflectionMaximalKernel (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    Kernel (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) where
  toFun m := reflectionMaximalMeasure m.1 m.2 A
  measurable' := measurable_map_param (reflectionAuxMeasure ι)
    (measurable_reflectionCouplingPair_uncurry A)

@[simp, grind =] theorem reflectionMaximalKernel_apply
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    (m : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    reflectionMaximalKernel A m = reflectionMaximalMeasure m.1 m.2 A := by rfl

/-- `reflectionMaximalKernel A` is a Markov kernel. -/
instance instIsMarkovKernelReflectionMaximalKernel
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    IsMarkovKernel (reflectionMaximalKernel A) :=
  ⟨fun m ↦ by rw [reflectionMaximalKernel_apply]; infer_instance⟩

/-- Explicit theorem form of the Markov property for `reflectionMaximalKernel A`. -/
theorem isMarkovKernel_reflectionMaximalKernel
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    IsMarkovKernel (reflectionMaximalKernel A) := inferInstance

/-- **Faithfulness at equal means (measure form)**: `reflectionMaximalMeasure m m A` equals the
diagonal coupling of `(stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ m + A ξ)`. -/
@[simp] theorem reflectionMaximalMeasure_self (m : EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    reflectionMaximalMeasure m m A =
      ((stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ m + A ξ)).diagonalCoupling := by
  have hmeas_aff : Measurable (fun ξ : EuclideanSpace ℝ ι ↦ m + A ξ) := by fun_prop
  rw [reflectionMaximalMeasure, ← ((stdGaussian (EuclideanSpace ℝ ι)).map
      (fun ξ ↦ m + A ξ)).measurePreserving_diagonal.map_eq,
    Measure.map_map (measurable_id'.prodMk measurable_id') hmeas_aff,
    ← fst_reflectionAuxMeasure, Measure.fst,
    Measure.map_map ((measurable_id'.prodMk measurable_id').comp hmeas_aff) measurable_fst]
  exact congrArg (Measure.map · (reflectionAuxMeasure ι))
    (funext fun p ↦ reflectionCouplingPair_self m A p.1 p.2)

/-- **Faithfulness at equal means (kernel form)**: `reflectionMaximalKernel A (m, m)` reduces to
the diagonal coupling of `(stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ m + A ξ)`. -/
theorem reflectionMaximalKernel_self (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    (m : EuclideanSpace ℝ ι) :
    reflectionMaximalKernel A (m, m) =
      ((stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ m + A ξ)).diagonalCoupling := by
  rw [reflectionMaximalKernel_apply, reflectionMaximalMeasure_self]

/-- **Exact Gaussian marginals (measure form)**: `reflectionMaximalMeasure m₁ m₂ A` couples
`(stdGaussian E).map (fun ξ ↦ m₁ + A ξ)` and `(stdGaussian E).map (fun ξ ↦ m₂ + A ξ)`. -/
theorem isCoupling_reflectionMaximalMeasure (m₁ m₂ : EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    IsCoupling (reflectionMaximalMeasure m₁ m₂ A)
      ((stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ m₁ + A ξ))
      ((stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ m₂ + A ξ)) := by
  let z := A.symm (m₁ - m₂)
  have hf_meas : Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦ m₁ + A p.1) := by fun_prop
  have hpart_meas := measurable_unitReflectionPartner z
  have hg_meas : Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦
      m₂ + A (unitReflectionPartner z p.1 p.2)) :=
    ((by fun_prop : Measurable fun y : EuclideanSpace ℝ ι ↦ m₂ + A y)).comp hpart_meas
  have hpair : (fun p : EuclideanSpace ℝ ι × ℝ ↦ reflectionCouplingPair m₁ m₂ A p.1 p.2) =
      fun p ↦ (m₁ + A p.1, m₂ + A (unitReflectionPartner z p.1 p.2)) :=
    funext fun p ↦ reflectionCouplingPair_eq_prodMk m₁ m₂ A p.1 p.2
  rw [reflectionMaximalMeasure, hpair]
  refine isCoupling_map_prodMk_of_aemeasurable hf_meas.aemeasurable hg_meas.aemeasurable ?_ ?_
  · rw [← fst_reflectionAuxMeasure, Measure.fst,
      Measure.map_map (by fun_prop : Measurable fun ξ ↦ m₁ + A ξ) measurable_fst]; rfl
  · rw [← map_unitReflectionPartner_reflectionAuxMeasure z,
      Measure.map_map (by fun_prop : Measurable fun y ↦ m₂ + A y) hpart_meas]; rfl

/-- **Exact Gaussian marginals (kernel form)**: `reflectionMaximalKernel A (m₁, m₂)` couples
`(stdGaussian E).map (fun ξ ↦ m₁ + A ξ)` and `(stdGaussian E).map (fun ξ ↦ m₂ + A ξ)`. -/
theorem isCoupling_reflectionMaximalKernel
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (m₁ m₂ : EuclideanSpace ℝ ι) :
    IsCoupling (reflectionMaximalKernel A (m₁, m₂))
      ((stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ m₁ + A ξ))
      ((stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ m₂ + A ξ)) :=
  isCoupling_reflectionMaximalMeasure m₁ m₂ A

private lemma reflectionMaximalMeasure_diagonal_and_overlap (m₁ m₂ : EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    reflectionMaximalMeasure m₁ m₂ A (diagonal (EuclideanSpace ℝ ι)) =
        (((stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ m₁ + A ξ)) ⊓
          ((stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ m₂ + A ξ))) univ ∧
      reflectionMaximalMeasure m₁ m₂ A (diagonal (EuclideanSpace ℝ ι)) =
        ∫⁻ ξ, ENNReal.ofReal
          (min (Real.exp (-inner ℝ ξ (A.symm (m₁ - m₂)) - ‖A.symm (m₁ - m₂)‖ ^ 2 / 2)) 1)
          ∂stdGaussian (EuclideanSpace ℝ ι) := by
  let z : EuclideanSpace ℝ ι := A.symm (m₁ - m₂)
  let r : EuclideanSpace ℝ ι → ℝ := fun ξ ↦ Real.exp (-inner ℝ ξ z - ‖z‖ ^ 2 / 2)
  let μ₁ := (stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ m₁ + A ξ)
  let μ₂ := (stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ m₂ + A ξ)
  let I : ℝ≥0∞ := ∫⁻ ξ, ENNReal.ofReal (min (r ξ) 1) ∂stdGaussian (EuclideanSpace ℝ ι)
  have hdiag_le_inf :
      reflectionMaximalMeasure m₁ m₂ A (diagonal (EuclideanSpace ℝ ι)) ≤ (μ₁ ⊓ μ₂) univ :=
    measure_diagonal_le_inf_univ (isCoupling_reflectionMaximalMeasure m₁ m₂ A)
  have hI_le_diag : I ≤ reflectionMaximalMeasure m₁ m₂ A (diagonal (EuclideanSpace ℝ ι)) := by
    have hpair_meas := measurable_reflectionCouplingPair m₁ m₂ A
    have hacc_meas : MeasurableSet {p : EuclideanSpace ℝ ι × ℝ | p.2 ≤ r p.1} :=
      (isClosed_le continuous_snd (by fun_prop)).measurableSet
    have hsub : {p : EuclideanSpace ℝ ι × ℝ | p.2 ≤ r p.1} ⊆
        (fun p ↦ reflectionCouplingPair m₁ m₂ A p.1 p.2) ⁻¹' diagonal (EuclideanSpace ℝ ι) := by
      intro p hp
      rw [mem_preimage, mem_diagonal_iff, reflectionCouplingPair_eq_prodMk,
        unitReflectionPartner_of_le hp, map_add, ContinuousLinearEquiv.apply_symm_apply]
      abel_nf
    calc I
      _ = ∫⁻ ξ, (volume.restrict (Icc (0 : ℝ) 1)) {u : ℝ | u ≤ r ξ}
            ∂stdGaussian (EuclideanSpace ℝ ι) :=
          lintegral_congr fun ξ ↦ (volume_restrict_Icc_Iic (r ξ)).symm
      _ = (reflectionAuxMeasure ι) {p | p.2 ≤ r p.1} := (Measure.prod_apply hacc_meas).symm
      _ ≤ (reflectionAuxMeasure ι)
            ((fun p ↦ reflectionCouplingPair m₁ m₂ A p.1 p.2) ⁻¹'
              diagonal (EuclideanSpace ℝ ι)) := measure_mono hsub
      _ = reflectionMaximalMeasure m₁ m₂ A (diagonal (EuclideanSpace ℝ ι)) :=
          (Measure.map_apply hpair_meas measurableSet_diagonal).symm
  let T : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι :=
    (A.toHomeomorph.trans (Homeomorph.addLeft m₁)).toMeasurableEquiv
  let ν₁ := stdGaussian (EuclideanSpace ℝ ι)
  let ν₂ := (stdGaussian (EuclideanSpace ℝ ι)).map (fun η ↦ η + (-z))
  have hμ₁_eq : μ₁ = ν₁.map T := rfl
  have hμ₂_eq : μ₂ = ν₂.map T := by
    dsimp only [μ₂, ν₂]
    rw [Measure.map_map T.measurable (measurable_add_const (-z))]
    refine congrArg (Measure.map · (stdGaussian (EuclideanSpace ℝ ι))) (funext fun η ↦ ?_)
    change m₂ + A η = m₁ + A (η + -A.symm (m₁ - m₂))
    rw [map_add, map_neg, ContinuousLinearEquiv.apply_symm_apply]; abel_nf
  have hinf_le_std : (μ₁ ⊓ μ₂) univ ≤ (ν₁ ⊓ ν₂) univ := by
    have hle₁ : (μ₁ ⊓ μ₂).map T.symm ≤ ν₁ :=
      (Measure.map_mono inf_le_left T.symm.measurable).trans_eq (by rw [hμ₁_eq, T.map_symm_map])
    have hle₂ : (μ₁ ⊓ μ₂).map T.symm ≤ ν₂ :=
      (Measure.map_mono inf_le_right T.symm.measurable).trans_eq (by rw [hμ₂_eq, T.map_symm_map])
    calc (μ₁ ⊓ μ₂) univ = ((μ₁ ⊓ μ₂).map T.symm) univ := by
          rw [Measure.map_apply T.symm.measurable .univ, preimage_univ]
      _ ≤ (ν₁ ⊓ ν₂) univ := Measure.measure_mono_left (le_inf hle₁ hle₂) univ
  have hstd_le_I : (ν₁ ⊓ ν₂) univ ≤ I := by
    have hdens : stdGaussian (EuclideanSpace ℝ ι) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (stdGaussianDensityReal x)) :=
      TauCeti.Probability.stdGaussian_eq_withDensity
    have hν₂ : ν₂ =
        volume.withDensity (fun x ↦ ENNReal.ofReal (stdGaussianDensityReal (x + z))) := by
      change (stdGaussian (EuclideanSpace ℝ ι)).map (· + (-z)) = _
      rw [hdens, Measure.map_add_right_withDensity]; simp only [sub_neg_eq_add]
    let S : Set (EuclideanSpace ℝ ι) :=
      {x | stdGaussianDensityReal (x + z) ≤ stdGaussianDensityReal x}
    have hS : MeasurableSet S := by
      refine (isClosed_le ?_ ?_).measurableSet <;> (unfold stdGaussianDensityReal; fun_prop)
    have hpart : (ν₁ ⊓ ν₂) univ ≤ ν₂ S + ν₁ Sᶜ := by
      rw [← measure_add_measure_compl hS]
      exact add_le_add (Measure.measure_mono_left inf_le_right S)
        (Measure.measure_mono_left inf_le_left Sᶜ)
    let fmin : EuclideanSpace ℝ ι → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal (min (stdGaussianDensityReal (x + z)) (stdGaussianDensityReal x))
    have hS_eq : ν₂ S = ∫⁻ x in S, fmin x ∂volume := by
      rw [hν₂, withDensity_apply _ hS]
      refine setLIntegral_congr_fun hS fun x hx ↦ ?_
      have hx' : stdGaussianDensityReal (x + z) ≤ stdGaussianDensityReal x := hx
      simp only [fmin, min_eq_left hx']
    have hSc_eq : ν₁ Sᶜ = ∫⁻ x in Sᶜ, fmin x ∂volume := by
      change (stdGaussian (EuclideanSpace ℝ ι)) Sᶜ = _
      rw [hdens, withDensity_apply _ hS.compl]
      refine setLIntegral_congr_fun hS.compl fun x hx ↦ ?_
      have hle : stdGaussianDensityReal x ≤ stdGaussianDensityReal (x + z) := le_of_not_ge hx
      simp only [fmin, min_eq_right hle]
    have hsum_eq : ν₂ S + ν₁ Sᶜ = I := by
      rw [hS_eq, hSc_eq, lintegral_add_compl fmin hS]
      change _ = ∫⁻ ξ, ENNReal.ofReal (min (r ξ) 1) ∂stdGaussian (EuclideanSpace ℝ ι)
      rw [hdens, lintegral_withDensity_eq_lintegral_mul _
        measurable_stdGaussianDensityReal.ennreal_ofReal
        (Measurable.ennreal_ofReal (by fun_prop))]
      refine lintegral_congr fun x ↦ ?_
      dsimp only [Pi.mul_apply, fmin]
      rw [← ENNReal.ofReal_mul (stdGaussianDensityReal_nonneg x),
        mul_min_of_nonneg _ _ (stdGaussianDensityReal_nonneg x), mul_one,
        stdGaussianDensityReal_mul_exp]
    exact hpart.trans_eq hsum_eq
  exact ⟨le_antisymm hdiag_le_inf (hinf_le_std.trans (hstd_le_I.trans hI_le_diag)),
    le_antisymm (hdiag_le_inf.trans (hinf_le_std.trans hstd_le_I)) hI_le_diag⟩

/-- Explicit Gaussian integral formula for `reflectionMaximalMeasure m₁ m₂ A (Set.diagonal E)`. -/
theorem reflectionMaximalMeasure_diagonal (m₁ m₂ : EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    reflectionMaximalMeasure m₁ m₂ A (diagonal (EuclideanSpace ℝ ι)) =
      ∫⁻ ξ, ENNReal.ofReal
        (min (Real.exp (-inner ℝ ξ (A.symm (m₁ - m₂)) - ‖A.symm (m₁ - m₂)‖ ^ 2 / 2)) 1)
        ∂stdGaussian (EuclideanSpace ℝ ι) :=
  (reflectionMaximalMeasure_diagonal_and_overlap m₁ m₂ A).2

/-- Explicit Gaussian integral formula for `reflectionMaximalKernel A (m₁, m₂) (Set.diagonal E)`.
-/
theorem reflectionMaximalKernel_diagonal (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    (m₁ m₂ : EuclideanSpace ℝ ι) :
    reflectionMaximalKernel A (m₁, m₂) (diagonal (EuclideanSpace ℝ ι)) =
      ∫⁻ ξ, ENNReal.ofReal
        (min (Real.exp (-inner ℝ ξ (A.symm (m₁ - m₂)) - ‖A.symm (m₁ - m₂)‖ ^ 2 / 2)) 1)
        ∂stdGaussian (EuclideanSpace ℝ ι) :=
  reflectionMaximalMeasure_diagonal m₁ m₂ A

/-- **Maximal coupling optimality (measure form)**: `reflectionMaximalMeasure m₁ m₂ A` is a maximal
coupling of `(stdGaussian E).map (fun ξ ↦ m₁ + A ξ)` and `(stdGaussian E).map (fun ξ ↦ m₂ + A ξ)`.
-/
theorem isMaximalCoupling_reflectionMaximalMeasure (m₁ m₂ : EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    IsMaximalCoupling (reflectionMaximalMeasure m₁ m₂ A)
      ((stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ m₁ + A ξ))
      ((stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ m₂ + A ξ)) :=
  isMaximalCoupling_iff.mpr ⟨isCoupling_reflectionMaximalMeasure m₁ m₂ A,
    (reflectionMaximalMeasure_diagonal_and_overlap m₁ m₂ A).1⟩

/-- **Maximal coupling optimality (kernel form)**: `reflectionMaximalKernel A (m₁, m₂)` is a
maximal coupling of `(stdGaussian E).map (fun ξ ↦ m₁ + A ξ)` and
`(stdGaussian E).map (fun ξ ↦ m₂ + A ξ)`. -/
theorem isMaximalCoupling_reflectionMaximalKernel
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (m₁ m₂ : EuclideanSpace ℝ ι) :
    IsMaximalCoupling (reflectionMaximalKernel A (m₁, m₂))
      ((stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ m₁ + A ξ))
      ((stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ m₂ + A ξ)) :=
  isMaximalCoupling_reflectionMaximalMeasure m₁ m₂ A

/-- **Universal strict positivity of meeting probability (measure form)**: for all `m₁, m₂` and
`A`, `0 < reflectionMaximalMeasure m₁ m₂ A (Set.diagonal (EuclideanSpace ℝ ι))`. -/
theorem reflectionMaximalMeasure_diagonal_pos (m₁ m₂ : EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    0 < reflectionMaximalMeasure m₁ m₂ A (diagonal (EuclideanSpace ℝ ι)) := by
  rw [reflectionMaximalMeasure_diagonal]
  have hf_meas : Measurable fun ξ : EuclideanSpace ℝ ι ↦ ENNReal.ofReal
      (min (Real.exp (-inner ℝ ξ (A.symm (m₁ - m₂)) - ‖A.symm (m₁ - m₂)‖ ^ 2 / 2)) 1) :=
    Measurable.ennreal_ofReal (by fun_prop)
  rw [lintegral_pos_iff_support hf_meas]
  have hsupp : (Function.support fun ξ : EuclideanSpace ℝ ι ↦ ENNReal.ofReal
      (min (Real.exp (-inner ℝ ξ (A.symm (m₁ - m₂)) - ‖A.symm (m₁ - m₂)‖ ^ 2 / 2)) 1)) = univ :=
    eq_univ_iff_forall.mpr fun ξ ↦
      (ENNReal.ofReal_pos.mpr (lt_min (Real.exp_pos _) zero_lt_one)).ne'
  rw [hsupp, measure_univ]; exact zero_lt_one

/-- **Universal strict positivity of meeting probability (kernel form)**: for all `m₁, m₂` and `A`,
`0 < reflectionMaximalKernel A (m₁, m₂) (Set.diagonal (EuclideanSpace ℝ ι))`. -/
theorem reflectionMaximalKernel_diagonal_pos
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (m₁ m₂ : EuclideanSpace ℝ ι) :
    0 < reflectionMaximalKernel A (m₁, m₂) (diagonal (EuclideanSpace ℝ ι)) :=
  reflectionMaximalMeasure_diagonal_pos m₁ m₂ A

/-- Composing any nonzero s-finite base measure `μCheck` with a conditional Gaussian reflection
kernel yields strictly positive fiber-meeting probability. -/
theorem condCouplingMeasure_comap_reflectionMaximalKernel_pos
    {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    {μCheck : Measure (X₁ × X₂)} [SFinite μCheck] (hμ : μCheck ≠ 0)
    {m₁ : X₁ → EuclideanSpace ℝ ι} {m₂ : X₂ → EuclideanSpace ℝ ι}
    (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    0 < condCouplingMeasure μCheck
      ((reflectionMaximalKernel A).comap (Prod.map m₁ m₂) (hm₁.prodMap hm₂))
      {q | q.1.2 = q.2.2} :=
  condCouplingMeasure_setOf_snd_eq_pos hμ fun p ↦ by
    rw [Kernel.comap_apply]; exact reflectionMaximalKernel_diagonal_pos A (m₁ p.1) (m₂ p.2)

/-- Positive-definite covariance matrix specialization: every `S : Matrix ι ι ℝ` with `S.PosDef`
admits `A : E ≃L[ℝ] E` such that `reflectionMaximalKernel A (m₁, m₂)` is a maximal coupling of
`multivariateGaussian m₁ S` and `multivariateGaussian m₂ S`. -/
theorem exists_cle_multivariateGaussian_isMaximalCoupling [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∃ A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι,
      (∀ m, multivariateGaussian m S =
        (stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ m + A ξ)) ∧
      ∀ m₁ m₂, IsMaximalCoupling (reflectionMaximalKernel A (m₁, m₂))
        (multivariateGaussian m₁ S) (multivariateGaussian m₂ S) := by
  have hdetR : (CFC.sqrt S).det = √S.det := by simpa using hS.posSemidef.det_sqrt
  have hRunit : (CFC.sqrt S).det ≠ 0 := by rw [hdetR]; exact (Real.sqrt_pos.mpr hS.det_pos).ne'
  let A := Matrix.toEuclideanCLE (CFC.sqrt S) hRunit
  have hmap : ∀ m, multivariateGaussian m S =
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ m + A ξ) := fun m ↦ by
    rw [multivariateGaussian]
    refine congrArg (Measure.map · (stdGaussian (EuclideanSpace ℝ ι))) (funext fun ξ ↦ ?_)
    rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLE_apply]
  refine ⟨A, hmap, fun m₁ m₂ ↦ ?_⟩
  rw [hmap m₁, hmap m₂]; exact isMaximalCoupling_reflectionMaximalKernel A m₁ m₂

end GaussianReflectionCoupling

/-! ### Part 3: Synchronous Pairwise Reflection Maximal Coupling Kernel -/

section SynchronousPairwiseReflection

/-- **Four-way synchronous pairwise reflection map** driving both a fine Gaussian pair
`(m₁F, m₂F, AF)` and a coarse Gaussian pair `(m₁C, m₂C, AC)` by one shared draw `p = (ξ, u)`. -/
def syncPairwiseReflectionMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m₁F m₂F : E) (AF : E ≃L[ℝ] E) (m₁C m₂C : E) (AC : E ≃L[ℝ] E) (p : E × ℝ) :
    (E × E) × (E × E) :=
  (reflectionCouplingPair m₁F m₂F AF p.1 p.2, reflectionCouplingPair m₁C m₂C AC p.1 p.2)

theorem syncPairwiseReflectionMap_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m₁F m₂F : E) (AF : E ≃L[ℝ] E) (m₁C m₂C : E) (AC : E ≃L[ℝ] E) (p : E × ℝ) :
    syncPairwiseReflectionMap m₁F m₂F AF m₁C m₂C AC p =
      (reflectionCouplingPair m₁F m₂F AF p.1 p.2, reflectionCouplingPair m₁C m₂C AC p.1 p.2) := by
  rfl

@[simp, grind =] theorem syncPairwiseReflectionMap_apply
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m₁F m₂F : E) (AF : E ≃L[ℝ] E) (m₁C m₂C : E) (AC : E ≃L[ℝ] E) (ξ : E) (u : ℝ) :
    syncPairwiseReflectionMap m₁F m₂F AF m₁C m₂C AC (ξ, u) =
      (reflectionCouplingPair m₁F m₂F AF ξ u, reflectionCouplingPair m₁C m₂C AC ξ u) := by rfl

private lemma measurable_syncPairwiseReflectionMap_uncurry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (AF AC : E ≃L[ℝ] E) :
    Measurable fun q : ((E × E) × (E × E)) × (E × ℝ) ↦
      syncPairwiseReflectionMap q.1.1.1 q.1.1.2 AF q.1.2.1 q.1.2.2 AC q.2 :=
  ((measurable_reflectionCouplingPair_uncurry AF).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    ((measurable_reflectionCouplingPair_uncurry AC).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

private lemma measurable_syncPairwiseReflectionMap
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (m₁F m₂F : E) (AF : E ≃L[ℝ] E) (m₁C m₂C : E) (AC : E ≃L[ℝ] E) :
    Measurable (syncPairwiseReflectionMap m₁F m₂F AF m₁C m₂C AC) :=
  (measurable_reflectionCouplingPair m₁F m₂F AF).prodMk
    (measurable_reflectionCouplingPair m₁C m₂C AC)

variable {ι : Type*} [Fintype ι]

/-- **Four-way synchronous pairwise reflection measure** pushing `reflectionAuxMeasure ι` forward
along `syncPairwiseReflectionMap m₁F m₂F AF m₁C m₂C AC`. -/
def syncPairwiseReflectionMeasure (m₁F m₂F : EuclideanSpace ℝ ι)
    (AF : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (m₁C m₂C : EuclideanSpace ℝ ι)
    (AC : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    Measure ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ×
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :=
  (reflectionAuxMeasure ι).map (syncPairwiseReflectionMap m₁F m₂F AF m₁C m₂C AC)

theorem syncPairwiseReflectionMeasure_def (m₁F m₂F : EuclideanSpace ℝ ι)
    (AF : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (m₁C m₂C : EuclideanSpace ℝ ι)
    (AC : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    syncPairwiseReflectionMeasure m₁F m₂F AF m₁C m₂C AC =
      (reflectionAuxMeasure ι).map (syncPairwiseReflectionMap m₁F m₂F AF m₁C m₂C AC) := by rfl

/-- `syncPairwiseReflectionMeasure` is a probability measure. -/
instance instIsProbabilityMeasureSyncPairwiseReflectionMeasure (m₁F m₂F : EuclideanSpace ℝ ι)
    (AF : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (m₁C m₂C : EuclideanSpace ℝ ι)
    (AC : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (syncPairwiseReflectionMeasure m₁F m₂F AF m₁C m₂C AC) := by
  rw [syncPairwiseReflectionMeasure]; infer_instance

/-- **Synchronous pairwise reflection maximal coupling kernel** on `(E × E) × (E × E)` for
`E = EuclideanSpace ℝ ι`, coupling the fine and coarse reflection pairs via one common noise sample
`(ξ, u) ~ reflectionAuxMeasure ι`. -/
def syncPairwiseReflectionKernel (AF AC : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    Kernel
      ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
      ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) where
  toFun z := syncPairwiseReflectionMeasure z.1.1 z.1.2 AF z.2.1 z.2.2 AC
  measurable' := measurable_map_param (reflectionAuxMeasure ι)
    (measurable_syncPairwiseReflectionMap_uncurry AF AC)

@[simp, grind =] theorem syncPairwiseReflectionKernel_apply
    (AF AC : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    (z : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    syncPairwiseReflectionKernel AF AC z =
      syncPairwiseReflectionMeasure z.1.1 z.1.2 AF z.2.1 z.2.2 AC := by rfl

/-- `syncPairwiseReflectionKernel AF AC` is a Markov kernel. -/
instance instIsMarkovKernelSyncPairwiseReflectionKernel
    (AF AC : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    IsMarkovKernel (syncPairwiseReflectionKernel AF AC) :=
  ⟨fun z ↦ by rw [syncPairwiseReflectionKernel_apply]; infer_instance⟩

/-- Explicit theorem form of the Markov property for `syncPairwiseReflectionKernel AF AC`. -/
theorem isMarkovKernel_syncPairwiseReflectionKernel
    (AF AC : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    IsMarkovKernel (syncPairwiseReflectionKernel AF AC) := inferInstance

@[simp, grind =] theorem fst_syncPairwiseReflectionMeasure (m₁F m₂F : EuclideanSpace ℝ ι)
    (AF : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (m₁C m₂C : EuclideanSpace ℝ ι)
    (AC : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    (syncPairwiseReflectionMeasure m₁F m₂F AF m₁C m₂C AC).fst =
      reflectionMaximalMeasure m₁F m₂F AF := by
  rw [Measure.fst, syncPairwiseReflectionMeasure,
    Measure.map_map measurable_fst (measurable_syncPairwiseReflectionMap m₁F m₂F AF m₁C m₂C AC)]
  rfl

@[simp, grind =] theorem snd_syncPairwiseReflectionMeasure (m₁F m₂F : EuclideanSpace ℝ ι)
    (AF : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (m₁C m₂C : EuclideanSpace ℝ ι)
    (AC : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    (syncPairwiseReflectionMeasure m₁F m₂F AF m₁C m₂C AC).snd =
      reflectionMaximalMeasure m₁C m₂C AC := by
  rw [Measure.snd, syncPairwiseReflectionMeasure,
    Measure.map_map measurable_snd (measurable_syncPairwiseReflectionMap m₁F m₂F AF m₁C m₂C AC)]
  rfl

/-- **Exact fine-pair marginal**: `(syncPairwiseReflectionKernel AF AC z).fst` equals
`reflectionMaximalKernel AF z.1`. -/
@[grind =] theorem fst_syncPairwiseReflectionKernel
    (AF AC : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    (z : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    (syncPairwiseReflectionKernel AF AC z).fst = reflectionMaximalKernel AF z.1 := by
  rw [syncPairwiseReflectionKernel_apply, fst_syncPairwiseReflectionMeasure,
    reflectionMaximalKernel_apply]

/-- **Exact coarse-pair marginal**: `(syncPairwiseReflectionKernel AF AC z).snd` equals
`reflectionMaximalKernel AC z.2`. -/
@[grind =] theorem snd_syncPairwiseReflectionKernel
    (AF AC : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    (z : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    (syncPairwiseReflectionKernel AF AC z).snd = reflectionMaximalKernel AC z.2 := by
  rw [syncPairwiseReflectionKernel_apply, snd_syncPairwiseReflectionMeasure,
    reflectionMaximalKernel_apply]

/-- `syncPairwiseReflectionKernel AF AC z` couples `reflectionMaximalKernel AF z.1` and
`reflectionMaximalKernel AC z.2`. -/
theorem isCoupling_syncPairwiseReflectionKernel
    (AF AC : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    (z : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    IsCoupling (syncPairwiseReflectionKernel AF AC z)
      (reflectionMaximalKernel AF z.1) (reflectionMaximalKernel AC z.2) :=
  ⟨fst_syncPairwiseReflectionKernel AF AC z, snd_syncPairwiseReflectionKernel AF AC z⟩

/-- **Independent fine-level faithfulness**: if `z.1.1 = z.1.2`, then
`(syncPairwiseReflectionKernel AF AC z).fst` is the diagonal coupling of
`(stdGaussian E).map (fun ξ ↦ z.1.1 + AF ξ)`. -/
theorem fst_syncPairwiseReflectionKernel_of_eq (AF AC : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    {z : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (h : z.1.1 = z.1.2) :
    (syncPairwiseReflectionKernel AF AC z).fst =
      ((stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ z.1.1 + AF ξ)).diagonalCoupling := by
  rcases z with ⟨⟨m₁F, m₂F⟩, zC⟩; dsimp only at h ⊢; subst h
  rw [fst_syncPairwiseReflectionKernel, reflectionMaximalKernel_self]

/-- **Independent coarse-level faithfulness**: if `z.2.1 = z.2.2`, then
`(syncPairwiseReflectionKernel AF AC z).snd` is the diagonal coupling of
`(stdGaussian E).map (fun ξ ↦ z.2.1 + AC ξ)`. -/
theorem snd_syncPairwiseReflectionKernel_of_eq (AF AC : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    {z : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (h : z.2.1 = z.2.2) :
    (syncPairwiseReflectionKernel AF AC z).snd =
      ((stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ z.2.1 + AC ξ)).diagonalCoupling := by
  rcases z with ⟨zF, ⟨m₁C, m₂C⟩⟩; dsimp only at h ⊢; subst h
  rw [snd_syncPairwiseReflectionKernel, reflectionMaximalKernel_self]

/-- **Four-target conditional synchronous reflection composition**: pulling
`syncPairwiseReflectionKernel AF AC` back along measurable mean maps `(m₁, m₂, m₃, m₄)` inside
`condPairwiseCouplingMeasure` couples the fine and coarse two-target reflection conditional
couplings simultaneously. -/
theorem isCoupling_condPairwise_comap_syncPairwiseReflectionKernel
    {X₁ X₂ X₃ X₄ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    [MeasurableSpace X₃] [MeasurableSpace X₄]
    {μCheck : Measure ((X₁ × X₂) × (X₃ × X₄))} [SFinite μCheck]
    {μCheckF : Measure (X₁ × X₂)} {μCheckC : Measure (X₃ × X₄)}
    (hμ : IsCoupling μCheck μCheckF μCheckC)
    {m₁ : X₁ → EuclideanSpace ℝ ι} {m₂ : X₂ → EuclideanSpace ℝ ι}
    {m₃ : X₃ → EuclideanSpace ℝ ι} {m₄ : X₄ → EuclideanSpace ℝ ι}
    (hm₁ : Measurable m₁) (hm₂ : Measurable m₂) (hm₃ : Measurable m₃) (hm₄ : Measurable m₄)
    (AF AC : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    IsCoupling
      (condPairwiseCouplingMeasure μCheck
        ((syncPairwiseReflectionKernel AF AC).comap
          (Prod.map (Prod.map m₁ m₂) (Prod.map m₃ m₄))
          ((hm₁.prodMap hm₂).prodMap (hm₃.prodMap hm₄))))
      (condCouplingMeasure μCheckF
        ((reflectionMaximalKernel AF).comap (Prod.map m₁ m₂) (hm₁.prodMap hm₂)))
      (condCouplingMeasure μCheckC
        ((reflectionMaximalKernel AC).comap (Prod.map m₃ m₄) (hm₃.prodMap hm₄))) :=
  isCoupling_condPairwiseCouplingMeasure hμ fun z ↦ by
    simp only [Kernel.comap_apply]; exact isCoupling_syncPairwiseReflectionKernel AF AC _

end SynchronousPairwiseReflection

/-! ### Part 4: Nontrivial Positive and Negative Separation Witnesses -/

section SeparationWitnesses
variable {ι : Type*} [Fintype ι]

/-- Common-noise synchronous Gaussian coupling `(stdGaussian E).map (fun ξ ↦ (ξ, v + ξ))` is a
valid coupling of `stdGaussian E` and `(stdGaussian E).map (fun ξ ↦ v + ξ)`. -/
theorem isCoupling_commonNoiseGaussian (v : EuclideanSpace ℝ ι) :
    IsCoupling ((stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ (ξ, v + ξ)))
      (stdGaussian (EuclideanSpace ℝ ι))
      ((stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ v + ξ)) :=
  isCoupling_map_prodMk_of_aemeasurable measurable_id.aemeasurable
    (measurable_const_add v).aemeasurable Measure.map_id rfl

/-- For any nonzero mean shift `v ≠ 0`, common-noise synchronous Gaussian coupling assigns zero
mass to `Set.diagonal (EuclideanSpace ℝ ι)`. -/
theorem commonNoiseGaussian_diagonal_eq_zero {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    ((stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ (ξ, v + ξ)))
      (diagonal (EuclideanSpace ℝ ι)) = 0 := by
  rw [Measure.map_apply (by fun_prop : Measurable fun ξ : EuclideanSpace ℝ ι ↦ (ξ, v + ξ))
      measurableSet_diagonal]
  have hempty : (fun ξ : EuclideanSpace ℝ ι ↦ (ξ, v + ξ)) ⁻¹'
      diagonal (EuclideanSpace ℝ ι) = ∅ := by
    ext ξ; simp only [mem_preimage, mem_diagonal_iff, mem_empty_iff_false, iff_false]
    exact fun heq ↦ hv (by simpa using sub_eq_zero.mpr heq.symm)
  rw [hempty, measure_empty]

/-- At unit covariance, `reflectionMaximalKernel` at `(0, v)` is a maximal coupling of
`stdGaussian E` and `(stdGaussian E).map (fun ξ ↦ v + ξ)`. -/
theorem isMaximalCoupling_reflection_zero_shift (v : EuclideanSpace ℝ ι) :
    IsMaximalCoupling
      (reflectionMaximalKernel (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ ι)) (0, v))
      (stdGaussian (EuclideanSpace ℝ ι))
      ((stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ v + ξ)) := by
  simpa using isMaximalCoupling_reflectionMaximalKernel
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ ι)) 0 v

/-- At unit covariance, `reflectionMaximalKernel` at `(0, v)` assigns strictly positive mass to the
diagonal. -/
theorem reflection_zero_shift_diagonal_pos (v : EuclideanSpace ℝ ι) :
    0 < reflectionMaximalKernel (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ ι)) (0, v)
      (diagonal (EuclideanSpace ℝ ι)) :=
  reflectionMaximalKernel_diagonal_pos (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ ι)) 0 v

/-- **Separation theorem**: for any nonzero shift `v ≠ 0`, common-noise synchronous Gaussian
coupling `(stdGaussian E).map (fun ξ ↦ (ξ, v + ξ))` fails `IsMaximalCoupling`. -/
theorem not_isMaximalCoupling_commonNoiseGaussian {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    ¬ IsMaximalCoupling ((stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ (ξ, v + ξ)))
      (stdGaussian (EuclideanSpace ℝ ι))
      ((stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ ↦ v + ξ)) := by
  intro hmax
  have hzero := hmax.measure_diagonal.symm.trans (commonNoiseGaussian_diagonal_eq_zero hv)
  have hrefl := (isMaximalCoupling_reflection_zero_shift v).measure_diagonal
  have hpos := reflection_zero_shift_diagonal_pos v
  rw [hrefl, hzero] at hpos; exact lt_irrefl 0 hpos

/-- Concrete `[Nontrivial]` separation witness on `EuclideanSpace ℝ (Fin 2)` at `0 ≠ e₀`:
`reflectionMaximalKernel` is `IsMaximalCoupling` with strictly positive diagonal mass, whereas
common-noise synchronous Gaussian coupling couples the same Gaussian marginals with zero diagonal
mass and fails `IsMaximalCoupling`. -/
theorem exists_reflection_vs_commonNoise_fin2 :
    ∃ e₀ : EuclideanSpace ℝ (Fin 2), e₀ ≠ 0 ∧
      IsMaximalCoupling
        (reflectionMaximalKernel (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) (0, e₀))
        (stdGaussian (EuclideanSpace ℝ (Fin 2)))
        ((stdGaussian (EuclideanSpace ℝ (Fin 2))).map (fun ξ ↦ e₀ + ξ)) ∧
      0 < reflectionMaximalKernel (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) (0, e₀)
        (diagonal (EuclideanSpace ℝ (Fin 2))) ∧
      IsCoupling ((stdGaussian (EuclideanSpace ℝ (Fin 2))).map (fun ξ ↦ (ξ, e₀ + ξ)))
        (stdGaussian (EuclideanSpace ℝ (Fin 2)))
        ((stdGaussian (EuclideanSpace ℝ (Fin 2))).map (fun ξ ↦ e₀ + ξ)) ∧
      ((stdGaussian (EuclideanSpace ℝ (Fin 2))).map (fun ξ ↦ (ξ, e₀ + ξ)))
        (diagonal (EuclideanSpace ℝ (Fin 2))) = 0 ∧
      ¬ IsMaximalCoupling ((stdGaussian (EuclideanSpace ℝ (Fin 2))).map (fun ξ ↦ (ξ, e₀ + ξ)))
        (stdGaussian (EuclideanSpace ℝ (Fin 2)))
        ((stdGaussian (EuclideanSpace ℝ (Fin 2))).map (fun ξ ↦ e₀ + ξ)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [e₀] at h0
  exact ⟨e₀, he₀, isMaximalCoupling_reflection_zero_shift e₀,
    reflection_zero_shift_diagonal_pos e₀, isCoupling_commonNoiseGaussian e₀,
    commonNoiseGaussian_diagonal_eq_zero he₀, not_isMaximalCoupling_commonNoiseGaussian he₀⟩

/-- Concrete `[Nontrivial]` separation witness on `EuclideanSpace ℝ (Fin 1)` at `0 ≠ e₀`. -/
theorem exists_reflection_vs_commonNoise_fin1 :
    ∃ e₀ : EuclideanSpace ℝ (Fin 1), e₀ ≠ 0 ∧
      IsMaximalCoupling
        (reflectionMaximalKernel (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1))) (0, e₀))
        (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        ((stdGaussian (EuclideanSpace ℝ (Fin 1))).map (fun ξ ↦ e₀ + ξ)) ∧
      0 < reflectionMaximalKernel (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1))) (0, e₀)
        (diagonal (EuclideanSpace ℝ (Fin 1))) ∧
      IsCoupling ((stdGaussian (EuclideanSpace ℝ (Fin 1))).map (fun ξ ↦ (ξ, e₀ + ξ)))
        (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        ((stdGaussian (EuclideanSpace ℝ (Fin 1))).map (fun ξ ↦ e₀ + ξ)) ∧
      ((stdGaussian (EuclideanSpace ℝ (Fin 1))).map (fun ξ ↦ (ξ, e₀ + ξ)))
        (diagonal (EuclideanSpace ℝ (Fin 1))) = 0 ∧
      ¬ IsMaximalCoupling ((stdGaussian (EuclideanSpace ℝ (Fin 1))).map (fun ξ ↦ (ξ, e₀ + ξ)))
        (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        ((stdGaussian (EuclideanSpace ℝ (Fin 1))).map (fun ξ ↦ e₀ + ξ)) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h; simp [e₀] at h0
  exact ⟨e₀, he₀, isMaximalCoupling_reflection_zero_shift e₀,
    reflection_zero_shift_diagonal_pos e₀, isCoupling_commonNoiseGaussian e₀,
    commonNoiseGaussian_diagonal_eq_zero he₀, not_isMaximalCoupling_commonNoiseGaussian he₀⟩

end SeparationWitnesses

end ProbabilityTheory
