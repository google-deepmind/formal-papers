module

public import PaperLib.InformationTheory.FDivergence.Basic
public import Mathlib.Probability.Kernel.RadonNikodym

import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# Kernel Disintegration and Randomized Data Processing for $f$-Divergences

This module develops randomized-kernel data-processing inequalities, Radon–Nikodym measurability,
and right-hand composition-product disintegration for Csiszár / Ali–Silvey $f$-divergences.

## Main declarations

* `ProbabilityTheory.Kernel.randomized`, `ProbabilityTheory.Kernel.randomized_def`,
  `ProbabilityTheory.Kernel.randomized_apply`, `ProbabilityTheory.Kernel.randomized_compMeasure`,
  `InformationTheory.fDiv_randomized_comp_le`, `InformationTheory.fDiv_map_prod_le`:
  randomized Markov kernels induced by an auxiliary measure `ν` and a measurable map
  `Φ : X × U → Y`, pushforward representation, and randomized data-processing inequalities.
* `ProbabilityTheory.Kernel.fDiv_eq_lintegral_of_ac`,
  `ProbabilityTheory.Kernel.measurable_fDiv`, `InformationTheory.fDiv_compProd_right`,
  `InformationTheory.fDiv_compProd_prod_const`: Radon–Nikodym integral representation, kernel
  measurability under `CountableOrCountablyGenerated`, and right-hand composition-product
  disintegration for `fDiv`.

## References

* Raghav Bongole, Tobias J. Oechtering, Mikael Skoglund, *Generalizing the Fano inequality
  further*, arXiv:2601.12027 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### Randomized kernels and randomized data-processing inequalities -/

namespace ProbabilityTheory.Kernel

/-- Randomized kernel induced by an auxiliary measure `ν` on `U` and a measurable map
`Φ : X × U → Y`, defined as `(Kernel.deterministic Φ hΦ) ∘ₖ (Kernel.id ×ₖ Kernel.const X ν)`. -/
noncomputable def randomized {X U Y : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace Y] (ν : Measure U) (Φ : X × U → Y) (hΦ : Measurable Φ) : Kernel X Y :=
  (Kernel.deterministic Φ hΦ) ∘ₖ (Kernel.id ×ₖ Kernel.const X ν)

/-- Definitional unfolding of `ProbabilityTheory.Kernel.randomized`. -/
theorem randomized_def {X U Y : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace Y] (ν : Measure U) (Φ : X × U → Y) (hΦ : Measurable Φ) :
    randomized ν Φ hΦ = (Kernel.deterministic Φ hΦ) ∘ₖ (Kernel.id ×ₖ Kernel.const X ν) := by
  rfl

/-- `ProbabilityTheory.Kernel.randomized ν Φ hΦ` is always `s`-finite. -/
instance {X U Y : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Y]
    (ν : Measure U) (Φ : X × U → Y) (hΦ : Measurable Φ) :
    IsSFiniteKernel (randomized ν Φ hΦ) := by
  rw [randomized_def]; infer_instance

/-- When `ν` is a finite measure, `ProbabilityTheory.Kernel.randomized ν Φ hΦ` is a finite
kernel. -/
instance {X U Y : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Y]
    (ν : Measure U) [IsFiniteMeasure ν] (Φ : X × U → Y) (hΦ : Measurable Φ) :
    IsFiniteKernel (randomized ν Φ hΦ) := by
  rw [randomized_def]; infer_instance

/-- When `ν` is a probability measure, `ProbabilityTheory.Kernel.randomized ν Φ hΦ` is a Markov
kernel. -/
instance {X U Y : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Y]
    (ν : Measure U) [IsProbabilityMeasure ν] (Φ : X × U → Y) (hΦ : Measurable Φ) :
    IsMarkovKernel (randomized ν Φ hΦ) := by
  rw [randomized_def]; infer_instance

/-- Pointwise evaluation of `ProbabilityTheory.Kernel.randomized`: for an `s`-finite auxiliary
measure `ν`, `randomized ν Φ hΦ x` is the pushforward of `ν` along `u ↦ Φ (x, u)`. -/
@[simp, grind =]
theorem randomized_apply {X U Y : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace Y] (ν : Measure U) [SFinite ν] (Φ : X × U → Y) (hΦ : Measurable Φ)
    (x : X) :
    randomized ν Φ hΦ x = ν.map (fun u ↦ Φ (x, u)) := by
  rw [randomized_def, Kernel.deterministic_comp_eq_map hΦ, Kernel.map_apply _ hΦ,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hΦ measurable_prodMk_left]
  rfl

/-- Composition of a randomized kernel with an `s`-finite input measure `P` equals the pushforward
of the product measure `P.prod ν` along `Φ`. -/
theorem randomized_compMeasure {X U Y : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace Y] (ν : Measure U) [SFinite ν] (Φ : X × U → Y) (hΦ : Measurable Φ)
    (P : Measure X) [SFinite P] :
    randomized ν Φ hΦ ∘ₘ P = (P.prod ν).map Φ := by
  rw [randomized_def, Kernel.deterministic_comp_eq_map hΦ, ← Measure.map_comp _ _ hΦ,
    ← Measure.compProd_eq_comp_prod, Measure.compProd_const]

end ProbabilityTheory.Kernel

namespace InformationTheory

/-- **Data-processing inequality for randomized kernels**: for `f` convex on `(0, ∞)` with
`f 1 = 0`, probability measures `P, Q` on `X`, auxiliary probability measure `ν` on `U`, and
measurable `Φ : X × U → Y`,
`fDiv f (Kernel.randomized ν Φ hΦ ∘ₘ P) (Kernel.randomized ν Φ hΦ ∘ₘ Q) ≤ fDiv f P Q`. -/
theorem fDiv_randomized_comp_le {X U Y : Type*}
    [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Y]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ν : Measure U) [IsProbabilityMeasure ν] {Φ : X × U → Y} (hΦ : Measurable Φ) :
    fDiv f (Kernel.randomized ν Φ hΦ ∘ₘ P) (Kernel.randomized ν Φ hΦ ∘ₘ Q) ≤ fDiv f P Q :=
  fDiv_comp_right_le hf hf1 P Q (Kernel.randomized ν Φ hΦ)

/-- **Randomized pushforward data-processing inequality**: for `f` convex on `(0, ∞)` with
`f 1 = 0`, probability measures `P, Q` on `X`, auxiliary probability measure `ν` on `U`, and
measurable `Φ : X × U → Y`,
`fDiv f ((P.prod ν).map Φ) ((Q.prod ν).map Φ) ≤ fDiv f P Q`. -/
theorem fDiv_map_prod_le {X U Y : Type*}
    [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Y]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ν : Measure U) [IsProbabilityMeasure ν] {Φ : X × U → Y} (hΦ : Measurable Φ) :
    fDiv f ((P.prod ν).map Φ) ((Q.prod ν).map Φ) ≤ fDiv f P Q := by
  rw [← Kernel.randomized_compMeasure ν Φ hΦ P, ← Kernel.randomized_compMeasure ν Φ hΦ Q]
  exact fDiv_randomized_comp_le hf hf1 P Q ν hΦ

end InformationTheory

/-! ### Kernel measurability and composition-product right disintegration for $f$-divergences -/

namespace ProbabilityTheory.Kernel

/-- When `κ a ≪ η a` for finite kernels `κ, η` into a countably generated target (or from a
countable source), `fDiv f (κ a) (η a)` equals the Lebesgue integral of
`fDivIntegrand f (κ.rnDeriv η a b).toReal` against `η a`. -/
theorem fDiv_eq_lintegral_of_ac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (f : ℝ → ℝ) {κ η : Kernel α β} [IsFiniteKernel κ] [IsFiniteKernel η]
    {a : α} (h : κ a ≪ η a) :
    fDiv f (κ a) (η a) = ∫⁻ b, fDivIntegrand f (κ.rnDeriv η a b).toReal ∂η a := by
  rw [fDiv_of_ac f h]
  refine lintegral_congr_ae ?_
  filter_upwards [rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
  rw [hb]

/-- For `f` convex on `(0, ∞)` and finite kernels `κ, η` under `CountableOrCountablyGenerated`,
the fiberwise $f$-divergence `a ↦ fDiv f (κ a) (η a)` is measurable. -/
@[fun_prop]
theorem measurable_fDiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Measurable fun a ↦ fDiv f (κ a) (η a) := by
  classical
  have h : (fun a ↦ fDiv f (κ a) (η a)) = fun a ↦
      if κ a ≪ η a then ∫⁻ b, fDivIntegrand f (κ.rnDeriv η a b).toReal ∂η a else ⊤ := by
    ext a
    split_ifs with ha
    · exact fDiv_eq_lintegral_of_ac f ha
    · exact fDiv_of_not_ac f ha
  rw [h]
  refine Measurable.ite (measurableSet_absolutelyContinuous κ η) ?_ measurable_const
  exact Measurable.lintegral_kernel_prod_right
    ((measurable_fDivIntegrand hf).comp (measurable_rnDeriv κ η).ennreal_toReal)

end ProbabilityTheory.Kernel

namespace InformationTheory

/-- **Right-hand composition-product disintegration for $f$-divergences**: for `f` convex on
`(0, ∞)` with `f 1 = 0`, probability measure `μ`, and Markov kernels `κ, η` under
`CountableOrCountablyGenerated`, `fDiv f (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, fDiv f (κ a) (η a) ∂μ`. -/
private theorem fDiv_compProd_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure α) [IsProbabilityMeasure μ]
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η] :
    fDiv f (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, fDiv f (κ a) (η a) ∂μ := by
  by_cases h : ∀ᵐ a ∂μ, κ a ≪ η a
  · rw [fDiv_eq_lintegral_of_subgrad hf hf1 (fun t ht ↦ fDivSubgrad_spec hf hf1 ht)
      (Measure.absolutelyContinuous_compProd_right_iff.2 h)]
    simp_rw [← fDivIntegrand_def f]
    calc ∫⁻ p, fDivIntegrand f ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p).toReal ∂(μ ⊗ₘ η)
        = ∫⁻ p, fDivIntegrand f (κ.rnDeriv η p.1 p.2).toReal ∂(μ ⊗ₘ η) := by
          refine lintegral_congr_ae ?_
          filter_upwards [rnDeriv_measure_compProd_right μ κ η] with p hp
          rw [hp]
      _ = ∫⁻ a, ∫⁻ b, fDivIntegrand f (κ.rnDeriv η a b).toReal ∂η a ∂μ :=
          Measure.lintegral_compProd
            ((measurable_fDivIntegrand hf).comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal)
      _ = ∫⁻ a, fDiv f (κ a) (η a) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [h] with a ha
          rw [Kernel.fDiv_eq_lintegral_of_ac f ha]
  · rw [fDiv_of_not_ac f (mt Measure.absolutelyContinuous_compProd_right_iff.1 h), eq_comm]
    exact lintegral_eq_top_of_measure_eq_top_ne_zero
      (Kernel.measurable_fDiv hf κ η).aemeasurable
      fun h0 ↦ h (ae_iff.2 (measure_mono_null (fun a ha ↦ fDiv_of_not_ac f ha) h0))

/-- **Product-reference composition-product disintegration for $f$-divergences**: for `f` convex
on `(0, ∞)` with `f 1 = 0`, probability measure `μ` on `α`, Markov kernel `κ : Kernel α β`, and
probability measure `Q` on `β` under `CountableOrCountablyGenerated`,
`fDiv f (μ ⊗ₘ κ) (μ.prod Q) = ∫⁻ a, fDiv f (κ a) Q ∂μ`. -/
theorem fDiv_compProd_prod_const {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ]
    (Q : Measure β) [IsProbabilityMeasure Q] :
    fDiv f (μ ⊗ₘ κ) (μ.prod Q) = ∫⁻ a, fDiv f (κ a) Q ∂μ := by
  rw [← Measure.compProd_const (μ := μ) (ν := Q),
    fDiv_compProd_right hf hf1 μ κ (Kernel.const α Q)]
  simp_rw [Kernel.const_apply]

end InformationTheory
