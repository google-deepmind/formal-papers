module

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Csiszár $f$-Mutual Information, Data Processing, and Diagonal Extrema

This module develops measure-theoretic $f$-mutual information
`InformationTheory.fMutualInfo` and `InformationTheory.fMutualInfoRV` as the Csiszár
$f$-divergence $D_f(\rho \Vert \rho_1 \otimes \rho_2)$ between a joint probability measure and the
product of its marginals. It establishes coordinate-swap symmetry, exact bridges to Shannon mutual
information, total variation, Pearson $\chi^2$, and squared Hellinger distance, measurable-map and
Markov-kernel data-processing inequalities, conditional-kernel reduction on countable spaces
to the diagonal coupling, explicit finite-sum representations, an unconditional atom-mass ceiling,
sharp diagonal maximization under $\varphi$-concavity on $(0, 1]$, full-support $\chi^2$ diagonal
invariance, and a convex non-$\varphi$-concave cubic witness exceeding the uniform diagonal value.

## Main declarations

* `InformationTheory.fMutualInfo`, `InformationTheory.fMutualInfoRV`,
  `InformationTheory.fMutualInfo_zero`, `InformationTheory.fMutualInfo_prod`,
  `InformationTheory.fMutualInfo_swap`, `InformationTheory.fMutualInfoRV_comm`:
  definitions, zero/product vanishing, and coordinate-swap symmetry.
* `InformationTheory.fMutualInfo_mul_log`, `InformationTheory.fMutualInfo_abs_sub_one_div_two`,
  `InformationTheory.fMutualInfo_sub_one_sq`, `InformationTheory.fMutualInfo_sqrt_sub_one_sq`:
  canonical specialization bridges to `mutualInfo`, `probTvDist`, `chiSqDiv`, and `hellingerSq`.
* `InformationTheory.fMutualInfo_parallelComp_le`, `InformationTheory.fMutualInfo_kernel_fst_le`,
  `InformationTheory.fMutualInfo_kernel_snd_le`, `InformationTheory.fMutualInfo_map_prodMap_le`,
  `InformationTheory.fMutualInfoRV_comp_le`:
  Markov-kernel and measurable-map data-processing inequalities.
* `InformationTheory.absolutelyContinuous_fst_prod_snd`,
  `InformationTheory.fMutualInfo_le_self_fst`, `InformationTheory.fMutualInfo_eq_sum_of_support`,
  `InformationTheory.fMutualInfo_eq_sum_of_fintype`,
  `InformationTheory.fMutualInfo_map_diag_eq_sum`:
  countable/finite product absolute continuity, conditional-kernel diagonal dominance, and
  explicit finite-sum identities.
* `InformationTheory.secant_sub_zero_div_mono`,
  `InformationTheory.fMutualInfo_le_of_forall_fst_singleton_ge`,
  `InformationTheory.fMutualInfo_uniformOn_diag`,
  `InformationTheory.fMutualInfo_diag_le_of_concaveOn`,
  `InformationTheory.fMutualInfo_le_of_concaveOn_fin`:
  secant monotonicity, unconditional atom-mass ceiling, and sharp uniform diagonal bound under
  concavity of $\varphi(p) = p^2 (f(1/p) - f(0))$.
* `InformationTheory.probTvDist_fst_prod_snd_le_of_fin`,
  `InformationTheory.mutualInfo_le_ofReal_log_of_fin`,
  `InformationTheory.chiSqDiv_fst_prod_snd_le_of_fin`,
  `InformationTheory.chiSqDiv_diag_eq_of_forall_singleton_pos`,
  `InformationTheory.chiSqDiv_diag_dirac_finTwo`,
  `InformationTheory.fMutualInfo_cubic_finTwo_counterexample`:
  specializations to total variation, KL mutual information, Pearson $\chi^2$ invariance, and the
  non-concave cubic counterexample on `Fin 2`.

## References

* Zachary Robertson, Sanmi Koyejo, *Let's Measure Information Step-by-Step: AI-Based Evaluation
  Beyond Vibes*, arXiv:2508.05469 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

namespace InformationTheory

/-! ### Definition, vanishing, and coordinate-swap symmetry -/

section Definition

variable {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]

/-- The Csiszár **$f$-mutual information** of a joint measure $\rho$ on $\alpha \times \beta$,
defined as $D_f(\rho \Vert \rho_1 \otimes \rho_2)$ against the product of its marginals. -/
noncomputable def fMutualInfo (f : ℝ → ℝ) (ρ : Measure (α × β)) : ℝ≥0∞ :=
  fDiv f ρ (ρ.fst.prod ρ.snd)

/-- Definitional unfolding of `fMutualInfo` as `fDiv f ρ (ρ.fst.prod ρ.snd)`. -/
theorem fMutualInfo_def (f : ℝ → ℝ) (ρ : Measure (α × β)) :
    fMutualInfo f ρ = fDiv f ρ (ρ.fst.prod ρ.snd) :=
  (rfl)

/-- The **$f$-mutual information of two random variables** $X : \Omega \to \alpha$ and
$Y : \Omega \to \beta$ under a measure $P$ on $\Omega$, defined as the $f$-mutual information of
their joint pushforward law. -/
noncomputable def fMutualInfoRV (f : ℝ → ℝ) (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ≥0∞ :=
  fMutualInfo f (P.map fun ω ↦ (X ω, Y ω))

/-- Definitional unfolding of `fMutualInfoRV` as `fMutualInfo` of the joint pushforward law
`P.map fun ω ↦ (X ω, Y ω)`. -/
theorem fMutualInfoRV_def (f : ℝ → ℝ) (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    fMutualInfoRV f X Y P = fMutualInfo f (P.map fun ω ↦ (X ω, Y ω)) :=
  (rfl)

/-- The $f$-mutual information of the zero measure on `α × β` is zero. -/
@[simp, grind =]
theorem fMutualInfo_zero (f : ℝ → ℝ) : fMutualInfo f (0 : Measure (α × β)) = 0 := by
  rw [fMutualInfo_def, Measure.fst_zero, Measure.snd_zero, Measure.zero_prod,
    fDiv_of_ac f Measure.AbsolutelyContinuous.rfl, lintegral_zero_measure]

/-- The $f$-mutual information of an independent product of two probability measures vanishes when
`f 1 = 0`. -/
@[simp, grind =]
theorem fMutualInfo_prod {f : ℝ → ℝ} (hf1 : f 1 = 0) (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    fMutualInfo f (μ.prod ν) = 0 := by
  rw [fMutualInfo_def, Measure.fst_prod, Measure.snd_prod, fDiv_self hf1]

private lemma fDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    fDiv f (μ.map e) (ν.map e) = fDiv f μ ν := by
  by_cases hμν : μ ≪ ν
  · have hμν' : μ.map e ≪ ν.map e := hμν.map e.measurable
    have hwd : (ν.map e).withDensity (fun y ↦ μ.rnDeriv ν (e.symm y)) = μ.map e := by
      ext s hs
      have hint : (fun x ↦ s.indicator (fun y ↦ μ.rnDeriv ν (e.symm y)) (e x)) =
          (e ⁻¹' s).indicator (μ.rnDeriv ν) := by
        ext x
        by_cases hx : e x ∈ s <;> simp [hx]
      have hmf : Measurable (s.indicator (fun y ↦ μ.rnDeriv ν (e.symm y))) :=
        ((μ.measurable_rnDeriv ν).comp e.symm.measurable).indicator hs
      rw [withDensity_apply _ hs, ← lintegral_indicator hs,
        MeasureTheory.lintegral_map hmf e.measurable,
        hint, lintegral_indicator (e.measurable hs), Measure.setLIntegral_rnDeriv hμν,
        Measure.map_apply e.measurable hs]
    have hrn : (μ.map e).rnDeriv (ν.map e) =ᵐ[ν.map e] (μ.rnDeriv ν) ∘ e.symm := by
      rw [← hwd]
      exact (ν.map e).rnDeriv_withDensity ((μ.measurable_rnDeriv ν).comp e.symm.measurable)
    exact fDiv_eq_of_rnDeriv_comp_ae hf hμν hμν' e.symm.measurable e.map_symm_map hrn
  · have hμν' : ¬ μ.map e ≪ ν.map e := fun h ↦
      hμν (by simpa [e.map_symm_map] using h.map e.symm.measurable)
    rw [fDiv_of_not_ac f hμν', fDiv_of_not_ac f hμν]

/-- $f$-mutual information is invariant under swapping the two coordinates of a finite measure. -/
theorem fMutualInfo_swap {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (ρ : Measure (α × β)) [IsFiniteMeasure ρ] :
    fMutualInfo f (ρ.map Prod.swap) = fMutualInfo f ρ := by
  rw [fMutualInfo_def, fMutualInfo_def, Measure.fst_map_swap, Measure.snd_map_swap,
    ← Measure.prod_swap]
  exact fDiv_map_measurableEquiv hf ρ (ρ.fst.prod ρ.snd) MeasurableEquiv.prodComm

/-- $f$-mutual information of two almost-everywhere measurable random variables is symmetric. -/
theorem fMutualInfoRV_comm {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    fMutualInfoRV f X Y P = fMutualInfoRV f Y X P := by
  have hswap : (P.map fun ω ↦ (Y ω, X ω)) = (P.map fun ω ↦ (X ω, Y ω)).map Prod.swap := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hX.prodMk hY)]
    rfl
  rw [fMutualInfoRV_def, fMutualInfoRV_def, hswap, fMutualInfo_swap hf]

end Definition

/-! ### Canonical specialization bridges -/

section Bridges

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Kullback–Leibler mutual-information bridge**: for any probability measure $\rho$ on
$\alpha \times \beta$, $f$-mutual information with generator $t \mapsto t \log t$ coincides
unconditionally with `InformationTheory.mutualInfo`. -/
theorem fMutualInfo_mul_log (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    fMutualInfo (fun t : ℝ ↦ t * Real.log t) ρ = mutualInfo ρ := by
  rw [fMutualInfo_def, mutualInfo_def, fDiv_mul_log]

/-- **Total-variation mutual-information bridge**: when $\rho \ll \rho_1 \otimes \rho_2$,
$f$-mutual information with generator $t \mapsto |t - 1| / 2$ equals
`ENNReal.ofReal (probTvDist ρ (ρ.fst.prod ρ.snd))`. -/
theorem fMutualInfo_abs_sub_one_div_two {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    (hρ : ρ ≪ ρ.fst.prod ρ.snd) :
    fMutualInfo (fun t : ℝ ↦ |t - 1| / 2) ρ =
      ENNReal.ofReal (probTvDist ρ (ρ.fst.prod ρ.snd)) := by
  rw [fMutualInfo_def, fDiv_abs_sub_one_div_two hρ, probTvDist_def, div_eq_inv_mul, one_div]

/-- **Pearson $\chi^2$ mutual-information bridge**: for any probability measure $\rho$ on
$\alpha \times \beta$, $f$-mutual information with generator $t \mapsto (t - 1)^2$ coincides
unconditionally with `chiSqDiv ρ (ρ.fst.prod ρ.snd)`. -/
theorem fMutualInfo_sub_one_sq (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    fMutualInfo (fun t : ℝ ↦ (t - 1) ^ 2) ρ = chiSqDiv ρ (ρ.fst.prod ρ.snd) := by
  rw [fMutualInfo_def, fDiv_sub_one_sq]

/-- **Squared Hellinger mutual-information bridge**: when $\rho \ll \rho_1 \otimes \rho_2$,
$f$-mutual information with generator $t \mapsto (\sqrt{t} - 1)^2$ equals
`ENNReal.ofReal (hellingerSq ρ (ρ.fst.prod ρ.snd))`. -/
theorem fMutualInfo_sqrt_sub_one_sq {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    (hρ : ρ ≪ ρ.fst.prod ρ.snd) :
    fMutualInfo (fun t : ℝ ↦ (√t - 1) ^ 2) ρ =
      ENNReal.ofReal (hellingerSq ρ (ρ.fst.prod ρ.snd)) := by
  rw [fMutualInfo_def, fDiv_sqrt_sub_one_sq hρ]

end Bridges

/-! ### Data-processing inequalities for Markov kernels and measurable maps -/

section DataProcessing

variable {α β γ δ Ω : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
  [MeasurableSpace Ω]

/-- First marginal of pushing a joint measure forward through a parallel Markov kernel
`κ₁ ∥ₖ κ₂`. -/
theorem fst_parallelComp_comp {κ₁ : Kernel α γ} {κ₂ : Kernel β δ}
    [IsSFiniteKernel κ₁] [IsMarkovKernel κ₂] (ρ : Measure (α × β)) :
    ((κ₁ ∥ₖ κ₂) ∘ₘ ρ).fst = κ₁ ∘ₘ ρ.fst := by
  ext s hs
  rw [Measure.fst_apply hs, Measure.bind_apply (measurable_fst hs) (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _), Measure.fst,
    MeasureTheory.lintegral_map (Kernel.measurable_coe κ₁ hs) measurable_fst]
  refine lintegral_congr fun p ↦ ?_
  rw [Kernel.parallelComp_apply, ← Measure.fst_apply hs, Measure.fst_prod]

/-- Second marginal of pushing a joint measure forward through a parallel Markov kernel
`κ₁ ∥ₖ κ₂`. -/
theorem snd_parallelComp_comp {κ₁ : Kernel α γ} {κ₂ : Kernel β δ}
    [IsMarkovKernel κ₁] [IsSFiniteKernel κ₂] (ρ : Measure (α × β)) :
    ((κ₁ ∥ₖ κ₂) ∘ₘ ρ).snd = κ₂ ∘ₘ ρ.snd := by
  ext t ht
  rw [Measure.snd_apply ht, Measure.bind_apply (measurable_snd ht) (Kernel.aemeasurable _),
    Measure.bind_apply ht (Kernel.aemeasurable _), Measure.snd,
    MeasureTheory.lintegral_map (Kernel.measurable_coe κ₂ ht) measurable_snd]
  refine lintegral_congr fun p ↦ ?_
  rw [Kernel.parallelComp_apply, ← Measure.snd_apply ht, Measure.snd_prod]

/-- Pushing a product measure `μ.prod ν` through a parallel kernel `κ₁ ∥ₖ κ₂` yields the product
of the pushed-forward marginals `(κ₁ ∘ₘ μ).prod (κ₂ ∘ₘ ν)`. -/
theorem parallelComp_comp_prod {κ₁ : Kernel α γ} {κ₂ : Kernel β δ}
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (κ₁ ∥ₖ κ₂) ∘ₘ (μ.prod ν) = (κ₁ ∘ₘ μ).prod (κ₂ ∘ₘ ν) := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.bind_apply (MeasurableSet.prod hs ht) (Kernel.aemeasurable _),
    MeasureTheory.lintegral_prod _
      (Kernel.measurable_coe _ (MeasurableSet.prod hs ht)).aemeasurable]
  simp_rw [Kernel.parallelComp_apply_prod, lintegral_const_mul _ (Kernel.measurable_coe κ₂ ht),
    lintegral_mul_const _ (Kernel.measurable_coe κ₁ hs),
    ← Measure.bind_apply hs (Kernel.aemeasurable _),
    ← Measure.bind_apply ht (Kernel.aemeasurable _)]

/-- **Two-sided Markov-kernel data-processing inequality** for $f$-mutual information. -/
theorem fMutualInfo_parallelComp_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (κ₁ : Kernel α γ) [IsMarkovKernel κ₁] (κ₂ : Kernel β δ) [IsMarkovKernel κ₂] :
    fMutualInfo f ((κ₁ ∥ₖ κ₂) ∘ₘ ρ) ≤ fMutualInfo f ρ := by
  rw [fMutualInfo_def, fst_parallelComp_comp, snd_parallelComp_comp, ← parallelComp_comp_prod]
  exact fDiv_comp_right_le hf hf1 ρ (ρ.fst.prod ρ.snd) (κ₁ ∥ₖ κ₂)

/-- **Left-coordinate Markov-kernel data-processing inequality** for $f$-mutual information. -/
theorem fMutualInfo_kernel_fst_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (κ : Kernel α γ) [IsMarkovKernel κ] :
    fMutualInfo f ((κ ∥ₖ Kernel.id) ∘ₘ ρ) ≤ fMutualInfo f ρ :=
  fMutualInfo_parallelComp_le hf hf1 ρ κ Kernel.id

/-- **Right-coordinate Markov-kernel data-processing inequality** for $f$-mutual information. -/
theorem fMutualInfo_kernel_snd_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (κ : Kernel β δ) [IsMarkovKernel κ] :
    fMutualInfo f ((Kernel.id ∥ₖ κ) ∘ₘ ρ) ≤ fMutualInfo f ρ :=
  fMutualInfo_parallelComp_le hf hf1 ρ Kernel.id κ

/-- **Two-sided measurable-map data-processing inequality** for $f$-mutual information. -/
theorem fMutualInfo_map_prodMap_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {g : α → γ} {h : β → δ} (hg : Measurable g) (hh : Measurable h) :
    fMutualInfo f (ρ.map (Prod.map g h)) ≤ fMutualInfo f ρ := by
  rw [← Measure.deterministic_comp_eq_map (hg.prodMap hh),
    ← Kernel.deterministic_parallelComp_deterministic hg hh]
  exact fMutualInfo_parallelComp_le hf hf1 ρ (Kernel.deterministic g hg)
    (Kernel.deterministic h hh)

/-- **Two-sided data-processing inequality** for random-variable $f$-mutual information. -/
theorem fMutualInfoRV_comp_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : α → γ} {h : β → δ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hg : Measurable g) (hh : Measurable h) :
    fMutualInfoRV f (g ∘ X) (h ∘ Y) P ≤ fMutualInfoRV f X Y P := by
  have hmap : (P.map fun ω ↦ (g (X ω), h (Y ω))) =
      (P.map fun ω ↦ (X ω, Y ω)).map (Prod.map g h) := by
    rw [AEMeasurable.map_map_of_aemeasurable (hg.prodMap hh).aemeasurable (hX.prodMk hY)]
    rfl
  rw [fMutualInfoRV_def, fMutualInfoRV_def]
  change fMutualInfo f (P.map fun ω ↦ (g (X ω), h (Y ω))) ≤ _
  rw [hmap]
  exact fMutualInfo_map_prodMap_le hf hf1 _ hg hh

end DataProcessing

/-! ### Countable discrete spaces, diagonal reduction, and finite sum formulas -/

section CountableAndFinite

/-- On countable measurable spaces with measurable singletons, every joint measure is
absolutely continuous with respect to the product of its marginals. -/
theorem absolutelyContinuous_fst_prod_snd
    {α β : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) :
    ρ ≪ ρ.fst.prod ρ.snd := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
  rw [← Measure.sum_smul_dirac ρ, Measure.sum_apply _ hs, tsum_eq_zero_iff]
  intro p
  by_cases hp : p ∈ s
  · have hprod0 : (ρ.fst.prod ρ.snd) {p} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hp) hzero
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, mul_eq_zero] at hprod0
    rcases hprod0 with hfst | hsnd
    · have hp0 : ρ {p} = 0 := measure_mono_null
        (Set.singleton_subset_iff.mpr (by simp))
        ((Measure.fst_apply (measurableSet_singleton p.1)).symm.trans hfst)
      simp [hp0]
    · have hp0 : ρ {p} = 0 := measure_mono_null
        (Set.singleton_subset_iff.mpr (by simp))
        ((Measure.snd_apply (measurableSet_singleton p.2)).symm.trans hsnd)
      simp [hp0]
  · simp [Measure.dirac_apply' _ hs, hp]

/-- **Diagonal self-information dominance**: on countable spaces with measurable singletons, the
$f$-mutual information of any probability measure $\rho$ on $\alpha \times \beta$ is bounded above
by the $f$-mutual information of the diagonal coupling `(x ↦ (x, x))_\# \rho_1` of its first
marginal. -/
theorem fMutualInfo_le_self_fst
    {α β : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    fMutualInfo f ρ ≤ fMutualInfo f (ρ.fst.map fun x ↦ (x, x)) := by
  let κFun : α → Measure β := fun x ↦
    if ρ.fst {x} = 0 then ρ.snd
    else Measure.sum fun y : β ↦ (ρ {(x, y)} / ρ.fst {x}) • Measure.dirac y
  have hκ_prob : ∀ x : α, IsProbabilityMeasure (κFun x) := by
    intro x
    by_cases hx : ρ.fst {x} = 0
    · dsimp [κFun]
      rw [ite_eq_left hx]
      infer_instance
    · refine ⟨?_⟩
      dsimp [κFun]
      rw [ite_eq_right hx, Measure.sum_apply _ MeasurableSet.univ]
      simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, mul_one, div_eq_mul_inv, ENNReal.tsum_mul_right]
      have hrow : (∑' y : β, ρ {(x, y)}) = ρ.fst {x} := by
        have hunion : Prod.fst ⁻¹' {x} = ⋃ y : β, {(x, y)} := by
          ext ⟨a, b⟩
          simp [eq_comm]
        rw [Measure.fst_apply (measurableSet_singleton x), hunion, measure_iUnion]
        · intro y₁ y₂ hy
          simp [hy]
        · exact fun _ ↦ measurableSet_singleton _
      rw [hrow, ← div_eq_mul_inv, ENNReal.div_self hx (measure_ne_top _ _)]
  let κ : Kernel α β := Kernel.ofFunOfCountable κFun
  have hκ_markov : IsMarkovKernel κ := ⟨hκ_prob⟩
  have hcomp : ((Kernel.id : Kernel α α) ∥ₖ κ) ∘ₘ (ρ.fst.map fun x ↦ (x, x)) = ρ := by
    refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
    rw [Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _),
      MeasureTheory.lintegral_map (Kernel.measurable_coe _ (measurableSet_singleton _))
        (by fun_prop)]
    have hint : (fun x : α ↦ ((Kernel.id : Kernel α α) ∥ₖ κ) (x, x) {(a, b)}) =
        ({a} : Set α).indicator (fun x ↦ κ x {b}) := by
      ext x
      rw [Kernel.parallelComp_apply, ← Set.singleton_prod_singleton, Measure.prod_prod,
        Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton a)]
      by_cases hxa : x = a <;> simp [hxa]
    rw [hint, lintegral_indicator (measurableSet_singleton a), lintegral_singleton]
    by_cases ha : ρ.fst {a} = 0
    · rw [ha, mul_zero]
      exact (measure_mono_null (Set.singleton_subset_iff.mpr (by simp))
        ((Measure.fst_apply (measurableSet_singleton a)).symm.trans ha)).symm
    · have hκab : κ a {b} = ρ {(a, b)} / ρ.fst {a} := by
        change κFun a {b} = _
        dsimp [κFun]
        rw [ite_eq_right ha, Measure.sum_smul_dirac_singleton]
      rw [hκab, ENNReal.div_mul_cancel ha (measure_ne_top _ _)]
  calc
    fMutualInfo f ρ = fMutualInfo f ((Kernel.id ∥ₖ κ) ∘ₘ (ρ.fst.map fun x ↦ (x, x))) := by
        rw [hcomp]
    _ ≤ fMutualInfo f (ρ.fst.map fun x ↦ (x, x)) :=
        fMutualInfo_kernel_snd_le hf hf1 _ κ

private lemma fDivIntegrand_eq_ofReal_sub_of_tendsto_zero {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {t : ℝ} (ht : 0 ≤ t) :
    fDivIntegrand f t = ENNReal.ofReal (f t - fDivSubgrad f * (t - 1)) ∧
      0 ≤ f t - fDivSubgrad f * (t - 1) := by
  set a := fDivSubgrad f
  have ha : ∀ s > 0, a * (s - 1) ≤ f s := fun s hs ↦ fDivSubgrad_spec hf hf1 hs
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have htend_real : Tendsto (fun s : ℝ ↦ f s - a * (s - 1)) (𝓝[>] 0) (𝓝 (f 0 - a * (0 - 1))) :=
      hcont0.sub (((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt
        (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    have hnn0 : 0 ≤ f 0 - a * (0 - 1) :=
      ge_of_tendsto htend_real (eventually_nhdsWithin_of_forall fun s hs ↦ sub_nonneg.mpr (ha s hs))
    have htend1 : Tendsto (fDivShifted f a) (𝓝[>] 0) (𝓝 (fDivShifted f a 0)) :=
      ((continuousOn_fDivShifted hf hf1 ha) 0 (by simp)).tendsto.mono_left
        (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
    have htend2 : Tendsto (fDivShifted f a) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (f 0 - a * (0 - 1)))) :=
      ((ENNReal.continuous_ofReal.tendsto _).comp htend_real).congr'
        (eventually_nhdsWithin_of_forall fun s hs ↦ (fDivShifted_of_pos f a hs).symm)
    exact ⟨by rw [fDivIntegrand_def]; exact tendsto_nhds_unique htend1 htend2, hnn0⟩
  · exact ⟨by rw [fDivIntegrand_def, fDivShifted_of_pos f a ht_pos], sub_nonneg.mpr (ha t ht_pos)⟩

/-- Explicit finite-sum formula for $f$-mutual information on countable spaces when the marginals
are supported on finite sets `S : Finset α` and `T : Finset β`. -/
theorem fMutualInfo_eq_sum_of_support
    {α β : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {S : Finset α} {T : Finset β}
    (hS : ∀ x ∉ S, ρ.fst {x} = 0) (hT : ∀ y ∉ T, ρ.snd {y} = 0) :
    fMutualInfo f ρ = ENNReal.ofReal
      (∑ x ∈ S, ∑ y ∈ T, (ρ.fst.real {x} * ρ.snd.real {y}) *
        f (ρ.real {(x, y)} / (ρ.fst.real {x} * ρ.snd.real {y}))) := by
  let ν := ρ.fst.prod ρ.snd
  have hac : ρ ≪ ν := absolutelyContinuous_fst_prod_snd ρ
  set a := fDivSubgrad f
  have hν_sing (x : α) (y : β) : ν.real {(x, y)} = ρ.fst.real {x} * ρ.snd.real {y} := by
    rw [measureReal_def, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  have hν_out (p : α × β) (hp : p ∉ S ×ˢ T) : ν {p} = 0 := by
    rw [Finset.mem_product, not_and_or] at hp
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    rcases hp with hx | hy
    · simp [hS p.1 hx]
    · simp [hT p.2 hy]
  have hρ_out (p : α × β) (hp : p ∉ S ×ˢ T) : ρ {p} = 0 := hac (hν_out p hp)
  have hsum_ρ : ∑ p ∈ S ×ˢ T, ρ.real {p} = 1 := by
    have hts : ∑' p : α × β, ρ {p} = 1 := by
      have hu := measure_univ (μ := ρ)
      rw [← Measure.sum_smul_dirac ρ, Measure.sum_apply _ MeasurableSet.univ] at hu
      simpa [Measure.dirac_apply' _ MeasurableSet.univ] using hu
    have hts_real : ∑' p : α × β, ρ.real {p} = 1 := by
      have hne : ∀ p : α × β, ρ {p} ≠ ∞ := fun p ↦ measure_ne_top ρ {p}
      calc
        ∑' p : α × β, ρ.real {p} = (∑' p : α × β, ρ {p}).toReal :=
          (ENNReal.tsum_toReal_eq hne).symm
        _ = 1 := by rw [hts, ENNReal.toReal_one]
    rw [← hts_real]
    exact (tsum_eq_sum fun p hp ↦ by simp [measureReal_def, hρ_out p hp]).symm
  have hsum_ν : ∑ p ∈ S ×ˢ T, ν.real {p} = 1 := by
    have hts : ∑' p : α × β, ν {p} = 1 := by
      have hu := measure_univ (μ := ν)
      rw [← Measure.sum_smul_dirac ν, Measure.sum_apply _ MeasurableSet.univ] at hu
      simpa [Measure.dirac_apply' _ MeasurableSet.univ] using hu
    have hts_real : ∑' p : α × β, ν.real {p} = 1 := by
      have hne : ∀ p : α × β, ν {p} ≠ ∞ := fun p ↦ measure_ne_top ν {p}
      calc
        ∑' p : α × β, ν.real {p} = (∑' p : α × β, ν {p}).toReal :=
          (ENNReal.tsum_toReal_eq hne).symm
        _ = 1 := by rw [hts, ENNReal.toReal_one]
    rw [← hts_real]
    exact (tsum_eq_sum fun p hp ↦ by simp [measureReal_def, hν_out p hp]).symm
  let g : α × β → ℝ := fun p ↦
    if ν {p} = 0 then 0
    else ν.real {p} * (f (ρ.real {p} / ν.real {p}) - a * (ρ.real {p} / ν.real {p} - 1))
  have hsub_nn (p : α × β) :
      0 ≤ f (ρ.real {p} / ν.real {p}) - a * (ρ.real {p} / ν.real {p} - 1) :=
    (fDivIntegrand_eq_ofReal_sub_of_tendsto_zero hf hf1 hcont0
      (div_nonneg measureReal_nonneg measureReal_nonneg)).2
  have hg_nn : ∀ p, 0 ≤ g p := fun p ↦ by
    dsimp [g]
    split_ifs with h0
    · exact le_rfl
    · exact mul_nonneg measureReal_nonneg (hsub_nn p)
  have hterm (p : α × β) :
      fDivIntegrand f (ρ.rnDeriv ν p).toReal * ν {p} = ENNReal.ofReal (g p) := by
    dsimp [g]
    by_cases h0 : ν {p} = 0
    · simp [h0]
    · rw [ite_eq_right h0, Measure.rnDeriv_eq_measure_singleton_div h0 (measure_ne_top ν {p}),
        ENNReal.toReal_div]
      change fDivIntegrand f (ρ.real {p} / ν.real {p}) * ν {p} = _
      rw [(fDivIntegrand_eq_ofReal_sub_of_tendsto_zero hf hf1 hcont0
          (div_nonneg measureReal_nonneg measureReal_nonneg)).1,
        ← ofReal_measureReal (μ := ν) (s := {p})]
      change ENNReal.ofReal (f (ρ.real {p} / ν.real {p}) - a * (ρ.real {p} / ν.real {p} - 1)) *
          ENNReal.ofReal (ν.real {p}) = _
      rw [← ENNReal.ofReal_mul (hsub_nn p), mul_comm]
  have hfmi_eq : fMutualInfo f ρ = ENNReal.ofReal (∑ p ∈ S ×ˢ T, g p) := by
    rw [fMutualInfo_def, fDiv_of_ac f hac, lintegral_countable']
    have htsum : ∑' p : α × β, fDivIntegrand f (ρ.rnDeriv ν p).toReal * ν {p} =
        ∑ p ∈ S ×ˢ T, fDivIntegrand f (ρ.rnDeriv ν p).toReal * ν {p} :=
      tsum_eq_sum fun p hp ↦ by simp [hν_out p hp]
    rw [htsum]
    simp_rw [hterm]
    exact (ENNReal.ofReal_sum_of_nonneg fun p _ ↦ hg_nn p).symm
  rw [hfmi_eq]
  congr 1
  have hpt : ∀ p ∈ S ×ˢ T,
      g p = ν.real {p} * f (ρ.real {p} / ν.real {p}) - a * (ρ.real {p} - ν.real {p}) := by
    intro p _
    dsimp [g]
    by_cases h0 : ν {p} = 0
    · have hp0 : ρ {p} = 0 := hac h0
      simp [h0, measureReal_def, hp0]
    · have hνpos : 0 < ν.real {p} :=
        ENNReal.toReal_pos h0 (measure_ne_top ν {p})
      rw [ite_eq_right h0]
      field_simp [hνpos.ne']
  calc
    ∑ p ∈ S ×ˢ T, g p
        = ∑ p ∈ S ×ˢ T, (ν.real {p} * f (ρ.real {p} / ν.real {p}) -
            a * (ρ.real {p} - ν.real {p})) := Finset.sum_congr rfl hpt
    _ = (∑ p ∈ S ×ˢ T, ν.real {p} * f (ρ.real {p} / ν.real {p})) -
          a * ((∑ p ∈ S ×ˢ T, ρ.real {p}) - ∑ p ∈ S ×ˢ T, ν.real {p}) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    _ = ∑ p ∈ S ×ˢ T, ν.real {p} * f (ρ.real {p} / ν.real {p}) := by
        rw [hsum_ρ, hsum_ν, sub_self, mul_zero, sub_zero]
    _ = ∑ x ∈ S, ∑ y ∈ T, (ρ.fst.real {x} * ρ.snd.real {y}) *
          f (ρ.real {(x, y)} / (ρ.fst.real {x} * ρ.snd.real {y})) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hν_sing]

/-- Explicit finite-sum formula for $f$-mutual information on finite spaces with measurable
singletons. -/
theorem fMutualInfo_eq_sum_of_fintype
    {α β : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    fMutualInfo f ρ = ENNReal.ofReal
      (∑ x : α, ∑ y : β, (ρ.fst.real {x} * ρ.snd.real {y}) *
        f (ρ.real {(x, y)} / (ρ.fst.real {x} * ρ.snd.real {y}))) :=
  fMutualInfo_eq_sum_of_support (hf.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)) hf1 hcont0 ρ
    (fun _ hx ↦ False.elim (hx (Finset.mem_univ _)))
    (fun _ hy ↦ False.elim (hy (Finset.mem_univ _)))

/-- Explicit finite-sum formula for the $f$-mutual information of the diagonal coupling
`(x ↦ (x, x))_\# \mu` when $\mu$ is supported on a finite set `S : Finset α`. -/
theorem fMutualInfo_map_diag_eq_sum_of_support
    {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (μ : Measure α) [IsProbabilityMeasure μ]
    {S : Finset α} (hS : ∀ x ∉ S, μ {x} = 0) :
    fMutualInfo f (μ.map fun x ↦ (x, x)) = ENNReal.ofReal
      (f 0 + ∑ x ∈ S, μ.real {x} ^ 2 * (f (1 / μ.real {x}) - f 0)) := by
  classical
  let δ : Measure (α × α) := μ.map fun x ↦ (x, x)
  have hδ_fst : δ.fst = μ :=
    (Measure.fst_map_prodMk (X := id) (Y := id) measurable_id measurable_id).trans Measure.map_id
  have hδ_snd : δ.snd = μ :=
    (Measure.snd_map_prodMk (X := id) (Y := id) measurable_id measurable_id).trans Measure.map_id
  have hδ_sing (x y : α) : δ.real {(x, y)} = if x = y then μ.real {x} else 0 := by
    dsimp only [δ]
    rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_singleton (x, y))]
    by_cases hxy : x = y
    · subst hxy
      have hpre : (fun z : α ↦ (z, z)) ⁻¹' {(x, x)} = {x} := by ext z; simp
      rw [ite_eq_left rfl, hpre, measureReal_def]
    · have hpre : (fun z : α ↦ (z, z)) ⁻¹' {(x, y)} = ∅ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
          Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hxy (h.1.symm.trans h.2)
      rw [ite_eq_right hxy, hpre, measure_empty, ENNReal.toReal_zero]
  have hsum_μ : ∑ x ∈ S, μ.real {x} = 1 := by
    have hts : ∑' x : α, μ {x} = 1 := by
      have hu := measure_univ (μ := μ)
      rw [← Measure.sum_smul_dirac μ, Measure.sum_apply _ MeasurableSet.univ] at hu
      simpa [Measure.dirac_apply' _ MeasurableSet.univ] using hu
    have hts_real : ∑' x : α, μ.real {x} = 1 := by
      have hne : ∀ x : α, μ {x} ≠ ∞ := fun x ↦ measure_ne_top μ {x}
      calc
        ∑' x : α, μ.real {x} = (∑' x : α, μ {x}).toReal := (ENNReal.tsum_toReal_eq hne).symm
        _ = 1 := by rw [hts, ENNReal.toReal_one]
    rw [← hts_real]
    exact (tsum_eq_sum fun x hx ↦ by simp [measureReal_def, hS x hx]).symm
  rw [show fMutualInfo f (μ.map fun x ↦ (x, x)) = fMutualInfo f δ from rfl,
    fMutualInfo_eq_sum_of_support hf hf1 hcont0 δ (fun x hx ↦ by rw [hδ_fst]; exact hS x hx)
      (fun y hy ↦ by rw [hδ_snd]; exact hS y hy)]
  congr 1
  simp_rw [hδ_fst, hδ_snd, hδ_sing]
  have hrow (x : α) (hx : x ∈ S) :
      (∑ y ∈ S, (μ.real {x} * μ.real {y}) *
        f ((if x = y then μ.real {x} else 0) / (μ.real {x} * μ.real {y}))) =
      μ.real {x} ^ 2 * (f (1 / μ.real {x}) - f 0) + μ.real {x} * f 0 := by
    have hsplit : (∑ y ∈ S, (μ.real {x} * μ.real {y}) *
          f ((if x = y then μ.real {x} else 0) / (μ.real {x} * μ.real {y}))) =
        (μ.real {x} * μ.real {x}) * f (μ.real {x} / (μ.real {x} * μ.real {x})) +
          ∑ y ∈ S.erase x, (μ.real {x} * μ.real {y}) * f 0 := by
      rw [← Finset.add_sum_erase S _ hx]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
        simp [hxy]
    have hoff : ∑ y ∈ S.erase x, (μ.real {x} * μ.real {y}) * f 0 =
        μ.real {x} * (1 - μ.real {x}) * f 0 := by
      have hrest : ∑ y ∈ S.erase x, μ.real {y} = 1 - μ.real {x} := by
        have h := Finset.add_sum_erase S (fun y ↦ μ.real {y}) hx
        linarith [hsum_μ]
      calc
        ∑ y ∈ S.erase x, (μ.real {x} * μ.real {y}) * f 0
            = (μ.real {x} * ∑ y ∈ S.erase x, μ.real {y}) * f 0 := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = μ.real {x} * (1 - μ.real {x}) * f 0 := by rw [hrest]
    rw [hsplit, hoff]
    by_cases hx0 : μ.real {x} = 0
    · simp [hx0]
    · rw [show μ.real {x} / (μ.real {x} * μ.real {x}) = 1 / μ.real {x} by field_simp [hx0]]
      ring
  calc
    ∑ x ∈ S, ∑ y ∈ S, (μ.real {x} * μ.real {y}) *
        f ((if x = y then μ.real {x} else 0) / (μ.real {x} * μ.real {y}))
        = ∑ x ∈ S, (μ.real {x} ^ 2 * (f (1 / μ.real {x}) - f 0) + μ.real {x} * f 0) :=
          Finset.sum_congr rfl hrow
    _ = (∑ x ∈ S, μ.real {x} ^ 2 * (f (1 / μ.real {x}) - f 0)) +
          (∑ x ∈ S, μ.real {x}) * f 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = f 0 + ∑ x ∈ S, μ.real {x} ^ 2 * (f (1 / μ.real {x}) - f 0) := by
          rw [hsum_μ, one_mul, add_comm]

/-- Explicit finite-sum formula for the $f$-mutual information of the diagonal coupling
`(x ↦ (x, x))_\# \mu` on a finite space with measurable singletons. -/
theorem fMutualInfo_map_diag_eq_sum
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (μ : Measure α) [IsProbabilityMeasure μ] :
    fMutualInfo f (μ.map fun x ↦ (x, x)) = ENNReal.ofReal
      (f 0 + ∑ x : α, μ.real {x} ^ 2 * (f (1 / μ.real {x}) - f 0)) :=
  fMutualInfo_map_diag_eq_sum_of_support (hf.subset Set.Ioi_subset_Ici_self (convex_Ioi 0))
    hf1 hcont0 μ (fun _ hx ↦ False.elim (hx (Finset.mem_univ _)))

/-- Alternative finite-sum form of `fMutualInfo_map_diag_eq_sum` separating diagonal and
off-diagonal weights. -/
theorem fMutualInfo_map_diag_eq_sum'
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (μ : Measure α) [IsProbabilityMeasure μ] :
    fMutualInfo f (μ.map fun x ↦ (x, x)) = ENNReal.ofReal
      ((∑ x : α, μ.real {x} ^ 2 * f (1 / μ.real {x})) +
        (1 - ∑ x : α, μ.real {x} ^ 2) * f 0) := by
  rw [fMutualInfo_map_diag_eq_sum hf hf1 hcont0 μ]
  congr 1
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

end CountableAndFinite

/-! ### Unconditional atom-mass ceiling and sharp diagonal extrema -/

section DiagonalExtrema

/-- For any function convex on `[0, ∞)`, the secant slope `(f t - f 0) / t` is nondecreasing for
`t > 0`. -/
theorem secant_sub_zero_div_mono {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (f s - f 0) / s ≤ (f t - f 0) / t := by
  have ht : 0 < t := hs.trans_le hst
  simpa only [sub_zero] using
    hf.secant_mono (a := 0) (x := s) (y := t) (by simp) hs.le ht.le hs.ne' ht.ne' hst

/-- **Unconditional atom-mass ceiling**: on countable spaces with measurable singletons, if
`f` is convex on `[0, ∞)` with `f 1 = 0` and `Tendsto f (𝓝[>] 0) (𝓝 (f 0))`, and every nonzero
atom of `ρ.fst` has mass at least `1 / M` (`0 < M`), then
`fMutualInfo f ρ ≤ ENNReal.ofReal ((1 / M) * f M + (1 - 1 / M) * f 0)`. -/
theorem fMutualInfo_le_of_forall_fst_singleton_ge
    {α β : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {M : ℕ} (hM : 0 < M) (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (hmin : ∀ x : α, ρ.fst {x} ≠ 0 → (1 : ℝ) / M ≤ ρ.fst.real {x}) :
    fMutualInfo f ρ ≤ ENNReal.ofReal ((1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0) := by
  have hf_oi : ConvexOn ℝ (Set.Ioi 0) f := hf.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hts_sum : ∑' x : α, ρ.fst {x} = 1 := by
    have hu := measure_univ (μ := ρ.fst)
    rw [← Measure.sum_smul_dirac ρ.fst, Measure.sum_apply _ MeasurableSet.univ] at hu
    simpa [Measure.dirac_apply' _ MeasurableSet.univ] using hu
  have hsum_real : Summable (fun x : α ↦ ρ.fst.real {x}) :=
    ENNReal.summable_toReal (by rw [hts_sum]; exact ENNReal.one_ne_top)
  have hev_lt : ∀ᶠ x in Filter.cofinite, ρ.fst.real {x} < (1 : ℝ) / M :=
    hsum_real.tendsto_cofinite_zero.eventually (Iio_mem_nhds (one_div_pos.mpr hM_pos))
  have hsupp_fin : {x : α | ρ.fst {x} ≠ 0}.Finite := by
    refine Set.Finite.subset hev_lt ?_
    intro x hx
    change ¬ ρ.fst.real {x} < (1 : ℝ) / M
    exact not_lt.mpr (hmin x hx)
  let S : Finset α := hsupp_fin.toFinset
  have hS : ∀ x ∉ S, ρ.fst {x} = 0 := by
    intro x hx
    by_contra hne
    exact hx (hsupp_fin.mem_toFinset.mpr hne)
  have hsum_S : ∑ x ∈ S, ρ.fst.real {x} = 1 := by
    have hts_real : ∑' x : α, ρ.fst.real {x} = 1 := by
      have hne : ∀ x : α, ρ.fst {x} ≠ ∞ := fun x ↦ measure_ne_top ρ.fst {x}
      calc
        ∑' x : α, ρ.fst.real {x} = (∑' x : α, ρ.fst {x}).toReal :=
          (ENNReal.tsum_toReal_eq hne).symm
        _ = 1 := by rw [hts_sum, ENNReal.toReal_one]
    rw [← hts_real]
    exact (tsum_eq_sum fun x hx ↦ by simp [measureReal_def, hS x hx]).symm
  have hdiag_le : f 0 + ∑ x ∈ S, ρ.fst.real {x} ^ 2 * (f (1 / ρ.fst.real {x}) - f 0) ≤
      (1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0 := by
    have hterm : ∀ x ∈ S,
        ρ.fst.real {x} ^ 2 * (f (1 / ρ.fst.real {x}) - f 0) ≤
          ρ.fst.real {x} * ((f M - f 0) / M) := by
      intro x hx
      have hx0 : ρ.fst {x} ≠ 0 := hsupp_fin.mem_toFinset.mp hx
      have hpx_pos : 0 < ρ.fst.real {x} := ENNReal.toReal_pos hx0 (measure_ne_top _ _)
      have hinv_le : 1 / ρ.fst.real {x} ≤ M :=
        (div_le_iff₀ hpx_pos).mpr <| by
          have := mul_le_mul_of_nonneg_left (hmin x hx0) hM_pos.le
          rwa [mul_one_div_cancel hM_pos.ne'] at this
      have hsl := secant_sub_zero_div_mono hf (one_div_pos.mpr hpx_pos) hinv_le
      have hrewrite : ρ.fst.real {x} ^ 2 * (f (1 / ρ.fst.real {x}) - f 0) =
          ρ.fst.real {x} * ((f (1 / ρ.fst.real {x}) - f 0) / (1 / ρ.fst.real {x})) := by
        field_simp [hpx_pos.ne']
      rw [hrewrite]
      exact mul_le_mul_of_nonneg_left hsl hpx_pos.le
    calc
      f 0 + ∑ x ∈ S, ρ.fst.real {x} ^ 2 * (f (1 / ρ.fst.real {x}) - f 0)
          ≤ f 0 + ∑ x ∈ S, ρ.fst.real {x} * ((f M - f 0) / M) :=
            add_le_add le_rfl (Finset.sum_le_sum hterm)
      _ = f 0 + (∑ x ∈ S, ρ.fst.real {x}) * ((f M - f 0) / M) := by rw [Finset.sum_mul]
      _ = (1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0 := by
            rw [hsum_S]
            field_simp [hM_pos.ne']
            ring
  calc
    fMutualInfo f ρ ≤ fMutualInfo f (ρ.fst.map fun x ↦ (x, x)) :=
        fMutualInfo_le_self_fst hf_oi hf1 ρ
    _ = ENNReal.ofReal (f 0 + ∑ x ∈ S, ρ.fst.real {x} ^ 2 * (f (1 / ρ.fst.real {x}) - f 0)) :=
        fMutualInfo_map_diag_eq_sum_of_support hf_oi hf1 hcont0 ρ.fst hS
    _ ≤ ENNReal.ofReal ((1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0) :=
        ENNReal.ofReal_le_ofReal hdiag_le

/-- Exact value of the $f$-mutual information of the diagonal uniform law on `Fin M` (`0 < M`). -/
theorem fMutualInfo_uniformOn_diag {M : ℕ} (hM : 0 < M) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) :
    fMutualInfo f ((uniformOn (Set.univ : Set (Fin M))).map fun i ↦ (i, i)) =
      ENNReal.ofReal ((1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let μ₀ : Measure (Fin M) := uniformOn Set.univ
  have hμ₀_sing (i : Fin M) : μ₀.real {i} = 1 / (M : ℝ) := by
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
  rw [fMutualInfo_map_diag_eq_sum hf hf1 hcont0 μ₀]
  congr 1
  simp_rw [hμ₀_sing, one_div_one_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hM_pos.ne']
  ring

/-- **Sharp diagonal maximum under $\varphi$-concavity**: if `f` is convex on `[0, ∞)` with
`f 1 = 0` and `Tendsto f (𝓝[>] 0) (𝓝 (f 0))`, and `p ↦ p ^ 2 * (f (1 / p) - f 0)` is concave on
`(0, 1]`, then for every probability measure `μ` on `Fin M` (`0 < M`),
`fMutualInfo f (μ.map fun i ↦ (i, i)) ≤ ENNReal.ofReal ((1 / M) * f M + (1 - 1 / M) * f 0)`. -/
theorem fMutualInfo_diag_le_of_concaveOn {M : ℕ} (hM : 0 < M) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hφ : ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1) (fun p ↦ p ^ 2 * (f (1 / p) - f 0)))
    (μ : Measure (Fin M)) [IsProbabilityMeasure μ] :
    fMutualInfo f (μ.map fun i ↦ (i, i)) ≤
      ENNReal.ofReal ((1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0) := by
  classical
  let φ : ℝ → ℝ := fun p ↦ p ^ 2 * (f (1 / p) - f 0)
  let S : Finset (Fin M) := Finset.univ.filter (fun i : Fin M ↦ μ.real {i} ≠ 0)
  have hsum_μ : ∑ i : Fin M, μ.real {i} = 1 := by simp
  have hsum_S : ∑ i ∈ S, μ.real {i} = 1 := by
    rw [← hsum_μ]
    exact Finset.sum_filter_ne_zero (Finset.univ : Finset (Fin M))
  have hS_ne : S.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    simp [hE] at hsum_S
  let k : ℕ := S.card
  have hk_pos : 0 < k := Finset.card_pos.mpr hS_ne
  have hk_le : k ≤ M := (Finset.card_le_univ S).trans_eq (Fintype.card_fin M)
  have hkR_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hjensen := hφ.le_map_sum
    (t := S) (w := fun _ ↦ (1 : ℝ) / k) (p := fun i ↦ μ.real {i})
    (fun _ _ ↦ by positivity)
    (by simp [k, hkR_pos.ne'])
    (fun i hi ↦ ⟨lt_of_le_of_ne measureReal_nonneg (Ne.symm (Finset.mem_filter.mp hi).2), by
      simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top
        (prob_le_one (μ := μ) (s := {i}))⟩)
  simp only [smul_eq_mul] at hjensen
  have havg_p : ∑ i ∈ S, (1 : ℝ) / k * μ.real {i} = 1 / k := by
    rw [← Finset.mul_sum, hsum_S, mul_one]
  have havg_φ : ∑ i ∈ S, (1 : ℝ) / k * φ (μ.real {i}) = (1 / k) * ∑ i ∈ S, φ (μ.real {i}) := by
    rw [← Finset.mul_sum]
  rw [havg_p, havg_φ] at hjensen
  have hsum_φ_S : ∑ i ∈ S, φ (μ.real {i}) ≤ (f k - f 0) / k := by
    have hmul := mul_le_mul_of_nonneg_left hjensen hkR_pos.le
    rw [← mul_assoc, mul_one_div_cancel hkR_pos.ne', one_mul] at hmul
    refine hmul.trans_eq ?_
    rw [one_div_one_div]
    field_simp [hkR_pos.ne']
  have hsum_φ_univ : ∑ i : Fin M, φ (μ.real {i}) = ∑ i ∈ S, φ (μ.real {i}) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    have hi0 : μ.real {i} = 0 := by simpa [S] using hi
    simp [φ, hi0]
  have hsec := secant_sub_zero_div_mono hf hkR_pos (Nat.cast_le.mpr hk_le)
  rw [fMutualInfo_map_diag_eq_sum hf hf1 hcont0 μ]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle : f 0 + ∑ i : Fin M, φ (μ.real {i}) ≤
      (1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0 := by
    calc
      f 0 + ∑ i : Fin M, φ (μ.real {i}) = f 0 + ∑ i ∈ S, φ (μ.real {i}) := by rw [hsum_φ_univ]
      _ ≤ f 0 + (f k - f 0) / k := add_le_add le_rfl hsum_φ_S
      _ ≤ f 0 + (f M - f 0) / M := add_le_add le_rfl hsec
      _ = (1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0 := by
          field_simp [hM_pos.ne']
          ring
  exact hle

/-- Comparison form of `fMutualInfo_diag_le_of_concaveOn` directly against the uniform diagonal
coupling on `Fin M`. -/
theorem fMutualInfo_diag_le_uniformOn {M : ℕ} (hM : 0 < M) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hφ : ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1) (fun p ↦ p ^ 2 * (f (1 / p) - f 0)))
    (μ : Measure (Fin M)) [IsProbabilityMeasure μ] :
    fMutualInfo f (μ.map fun i ↦ (i, i)) ≤
      fMutualInfo f ((uniformOn (Set.univ : Set (Fin M))).map fun i ↦ (i, i)) :=
  (fMutualInfo_diag_le_of_concaveOn hM hf hf1 hcont0 hφ μ).trans_eq
    (fMutualInfo_uniformOn_diag hM hf hf1 hcont0).symm

/-- **Global $\varphi$-concave $f$-mutual information bound on `Fin M × β`**: combining
conditional-kernel diagonal dominance (`fMutualInfo_le_self_fst`) with
`fMutualInfo_diag_le_of_concaveOn` bounds `fMutualInfo f ρ` for every joint probability measure on
`Fin M × β` (`0 < M`) by the uniform diagonal value. -/
theorem fMutualInfo_le_of_concaveOn_fin {M : ℕ} {β : Type*}
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (hM : 0 < M) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hφ : ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1) (fun p ↦ p ^ 2 * (f (1 / p) - f 0)))
    (ρ : Measure (Fin M × β)) [IsProbabilityMeasure ρ] :
    fMutualInfo f ρ ≤ ENNReal.ofReal ((1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0) :=
  (fMutualInfo_le_self_fst (hf.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)) hf1 ρ).trans
    (fMutualInfo_diag_le_of_concaveOn hM hf hf1 hcont0 hφ ρ.fst)

end DiagonalExtrema

/-! ### Canonical corollaries and non-concave cubic counterexample -/

section Corollaries

private lemma convexOn_tvGen : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ |t - 1| / 2) := by
  refine ⟨convex_Ici 0, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : |u * x + v * y - 1| ≤ u * |x - 1| + v * |y - 1| := by
    rw [show u * x + v * y - 1 = u * (x - 1) + v * (y - 1) by linarith]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv])
  linarith

private lemma concaveOn_phi_tvGen :
    ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1)
      (fun p : ℝ ↦ p ^ 2 * (|1 / p - 1| / 2 - |0 - 1| / 2)) := by
  have hlin : ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1) (fun p : ℝ ↦ p / 2 - p ^ 2) := by
    have h1 : ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1) (fun p : ℝ ↦ p / 2) :=
      ⟨convex_Ioc 0 1, fun x _ y _ u v _ _ _ ↦ by
        simp only [smul_eq_mul]
        exact le_of_eq (by ring)⟩
    have h2 : ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1) (fun p : ℝ ↦ -p ^ 2) :=
      ((Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun p : ℝ ↦ p ^ 2)).subset
        (Set.subset_univ _) (convex_Ioc 0 1)).neg
    exact (h1.add h2).congr fun p _ ↦ by dsimp; ring
  refine hlin.congr fun p hp ↦ ?_
  have hp_pos : 0 < p := hp.1
  have hp_ge : 0 ≤ 1 / p - 1 := sub_nonneg.mpr ((one_le_div hp_pos).mpr hp.2)
  rw [abs_of_nonneg hp_ge, zero_sub, abs_neg, abs_one]
  field_simp [hp_pos.ne']
  ring

/-- **Total-variation $f$-mutual information ceiling** on `Fin M × β`:
`fMutualInfo (fun t ↦ |t - 1| / 2) ρ ≤ ENNReal.ofReal (1 - 1 / M)`. -/
theorem fMutualInfo_abs_sub_one_div_two_le {M : ℕ} {β : Type*}
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (hM : 0 < M) (ρ : Measure (Fin M × β)) [IsProbabilityMeasure ρ] :
    fMutualInfo (fun t : ℝ ↦ |t - 1| / 2) ρ ≤ ENNReal.ofReal (1 - 1 / (M : ℝ)) := by
  have hcont : Continuous (fun t : ℝ ↦ |t - 1| / 2) := by fun_prop
  have hbd := fMutualInfo_le_of_concaveOn_fin hM convexOn_tvGen (by simp)
    ((hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) concaveOn_phi_tvGen ρ
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  refine hbd.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [abs_of_nonneg (sub_nonneg.mpr hM1), zero_sub, abs_neg, abs_one]
  field_simp [hM0]
  ring

/-- **Normalized total-variation dependence ceiling** on `Fin M × β`: for every probability measure
`ρ` on `Fin M × β` (`0 < M`), `probTvDist ρ (ρ.fst.prod ρ.snd) ≤ 1 - 1 / M`. -/
theorem probTvDist_fst_prod_snd_le_of_fin {M : ℕ} {β : Type*}
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (hM : 0 < M) (ρ : Measure (Fin M × β)) [IsProbabilityMeasure ρ] :
    probTvDist ρ (ρ.fst.prod ρ.snd) ≤ 1 - 1 / (M : ℝ) := by
  have hle := fMutualInfo_abs_sub_one_div_two_le hM ρ
  rw [fMutualInfo_abs_sub_one_div_two (absolutelyContinuous_fst_prod_snd ρ)] at hle
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hnn : 0 ≤ 1 - 1 / (M : ℝ) := sub_nonneg.mpr ((div_le_one hM0).mpr hM1)
  exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hle

/-- Exact attainment of the total-variation mutual-information bound `1 - 1 / M` at the uniform
diagonal coupling on `Fin M`. -/
theorem probTvDist_uniformOn_diag {M : ℕ} (hM : 0 < M) :
    let δ := (uniformOn (Set.univ : Set (Fin M))).map fun i ↦ (i, i)
    probTvDist δ (δ.fst.prod δ.snd) = 1 - 1 / (M : ℝ) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let δ : Measure (Fin M × Fin M) := (uniformOn Set.univ).map fun i ↦ (i, i)
  have hcont : Continuous (fun t : ℝ ↦ |t - 1| / 2) := by fun_prop
  have heq := fMutualInfo_uniformOn_diag hM convexOn_tvGen (by simp)
    ((hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  rw [fMutualInfo_abs_sub_one_div_two (absolutelyContinuous_fst_prod_snd δ)] at heq
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hrhs : (1 / (M : ℝ)) * (|(M : ℝ) - 1| / 2) + (1 - 1 / (M : ℝ)) * (|(0 : ℝ) - 1| / 2) =
      1 - 1 / (M : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hM1), zero_sub, abs_neg, abs_one]
    field_simp [hM0.ne']
    ring
  rw [hrhs] at heq
  exact (ENNReal.ofReal_eq_ofReal_iff (probTvDist_nonneg _ _)
    (sub_nonneg.mpr ((div_le_one hM0).mpr hM1))).mp heq

private lemma concaveOn_phi_klGen :
    ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1)
      (fun p : ℝ ↦ p ^ 2 * ((1 / p) * Real.log (1 / p) - 0 * Real.log 0)) := by
  have hneg : ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1) (fun p : ℝ ↦ -(p * Real.log p)) :=
    (Real.convexOn_mul_log.subset (fun _ (hx : _ ∈ Set.Ioc (0 : ℝ) 1) ↦ hx.1.le)
      (convex_Ioc 0 1)).neg
  refine hneg.congr fun p hp ↦ ?_
  have hp_pos : 0 < p := hp.1
  rw [zero_mul, sub_zero, one_div, Real.log_inv]
  field_simp [hp_pos.ne']

/-- **Kullback–Leibler mutual-information ceiling** on `Fin M × β`: for any probability measure `ρ`
on `Fin M × β` (`0 < M`), `mutualInfo ρ ≤ ENNReal.ofReal (Real.log M)`. -/
theorem mutualInfo_le_ofReal_log_of_fin {M : ℕ} {β : Type*}
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (hM : 0 < M) (ρ : Measure (Fin M × β)) [IsProbabilityMeasure ρ] :
    mutualInfo ρ ≤ ENNReal.ofReal (Real.log M) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hbd := fMutualInfo_le_of_concaveOn_fin hM Real.convexOn_mul_log (by simp)
    ((Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    concaveOn_phi_klGen ρ
  rw [fMutualInfo_mul_log] at hbd
  refine hbd.trans_eq (congrArg ENNReal.ofReal ?_)
  simp [hM_pos.ne']

/-- Exact attainment of `mutualInfo` at the uniform diagonal coupling on `Fin M`:
`mutualInfo ((uniformOn Set.univ).map fun i ↦ (i, i)) = ENNReal.ofReal (Real.log M)`. -/
theorem mutualInfo_uniformOn_diag {M : ℕ} (hM : 0 < M) :
    mutualInfo ((uniformOn (Set.univ : Set (Fin M))).map fun i ↦ (i, i)) =
      ENNReal.ofReal (Real.log M) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have heq := fMutualInfo_uniformOn_diag hM Real.convexOn_mul_log (by simp)
    ((Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  rw [fMutualInfo_mul_log] at heq
  refine heq.trans (congrArg ENNReal.ofReal ?_)
  simp [hM_pos.ne']

private lemma convexOn_chiSqGen : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2) := by
  refine ⟨convex_Ici 0, fun x _ y _ u v hu hv huv ↦ ?_⟩
  have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
    (Set.mem_univ (x - 1)) (Set.mem_univ (y - 1)) hu hv huv
  simp only [smul_eq_mul] at h ⊢
  rwa [show u * (x - 1) + v * (y - 1) = u * x + v * y - 1 by linarith] at h

private lemma concaveOn_phi_chiSqGen :
    ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1)
      (fun p : ℝ ↦ p ^ 2 * ((1 / p - 1) ^ 2 - (0 - 1) ^ 2)) := by
  have haff : ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1) (fun p : ℝ ↦ 1 - 2 * p) :=
    ⟨convex_Ioc 0 1, fun x _ y _ u v _ _ huv ↦ by
      simp only [smul_eq_mul]
      exact le_of_eq (by linear_combination huv)⟩
  refine haff.congr fun p hp ↦ ?_
  field_simp [hp.1.ne']
  ring

/-- **Pearson $\chi^2$ mutual-information ceiling** on `Fin M × β`: for any probability measure `ρ`
on `Fin M × β` (`0 < M`), `chiSqDiv ρ (ρ.fst.prod ρ.snd) ≤ ENNReal.ofReal (M - 1)`. -/
theorem chiSqDiv_fst_prod_snd_le_of_fin {M : ℕ} {β : Type*}
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (hM : 0 < M) (ρ : Measure (Fin M × β)) [IsProbabilityMeasure ρ] :
    chiSqDiv ρ (ρ.fst.prod ρ.snd) ≤ ENNReal.ofReal ((M : ℝ) - 1) := by
  have hcont : Continuous (fun t : ℝ ↦ (t - 1) ^ 2) := by fun_prop
  have hbd := fMutualInfo_le_of_concaveOn_fin hM convexOn_chiSqGen (by simp)
    ((hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) concaveOn_phi_chiSqGen ρ
  rw [fMutualInfo_sub_one_sq] at hbd
  have hM0 : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  refine hbd.trans_eq (congrArg ENNReal.ofReal ?_)
  field_simp [hM0]
  ring

/-- **Full-support Pearson $\chi^2$ diagonal invariance**: for every probability measure `μ` on
`Fin M` charging every singleton (`∀ i, 0 < μ {i}`), the diagonal coupling `μ.map fun i ↦ (i, i)`
achieves the exact constant `M - 1` regardless of the atom weights. -/
theorem chiSqDiv_diag_eq_of_forall_singleton_pos {M : ℕ} (μ : Measure (Fin M))
    [IsProbabilityMeasure μ] (hμ : ∀ i : Fin M, 0 < μ {i}) :
    let δ := μ.map fun i ↦ (i, i)
    chiSqDiv δ (δ.fst.prod δ.snd) = ENNReal.ofReal ((M : ℝ) - 1) := by
  have hcont : Continuous (fun t : ℝ ↦ (t - 1) ^ 2) := by fun_prop
  let δ := μ.map fun i ↦ (i, i)
  dsimp only [δ]
  rw [← fMutualInfo_sub_one_sq δ,
    fMutualInfo_map_diag_eq_sum convexOn_chiSqGen (by simp)
      ((hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) μ]
  congr 1
  have hterm (i : Fin M) : μ.real {i} ^ 2 * ((1 / μ.real {i} - 1) ^ 2 - (0 - 1) ^ 2) =
      1 - 2 * μ.real {i} := by
    have hi : μ.real {i} ≠ 0 := (ENNReal.toReal_pos (hμ i).ne' (measure_ne_top μ {i})).ne'
    field_simp [hi]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, show ∑ i : Fin M, μ.real {i} = 1 by simp]
  ring

/-- On `Fin 2`, the diagonal coupling of a Dirac mass has zero Pearson $\chi^2$ mutual information,
demonstrating that full support is essential in `chiSqDiv_diag_eq_of_forall_singleton_pos`. -/
theorem chiSqDiv_diag_dirac_finTwo :
    let δ := (Measure.dirac (0 : Fin 2)).map fun i ↦ (i, i)
    chiSqDiv δ (δ.fst.prod δ.snd) = 0 := by
  let δ := (Measure.dirac (0 : Fin 2)).map fun i ↦ (i, i)
  have hδ_eq : δ = (Measure.dirac (0 : Fin 2)).prod (Measure.dirac (0 : Fin 2)) := by
    dsimp only [δ]
    rw [Measure.map_dirac' (by fun_prop), Measure.dirac_prod_dirac]
  dsimp only [δ]
  rw [← fMutualInfo_sub_one_sq δ, show δ = _ from hδ_eq, fMutualInfo_prod (by simp)]

/-- Combined witness on `Fin 2`: a full-support diagonal law achieves Pearson $\chi^2$ mutual
information `1` (`2 - 1`), whereas the Dirac diagonal law achieves `0`. -/
theorem exists_finTwo_chiSqDiv_diag_fullSupport_and_dirac :
    (∃ μ : Measure (Fin 2), IsProbabilityMeasure μ ∧ (∀ i, 0 < μ {i}) ∧
      chiSqDiv (μ.map fun i ↦ (i, i))
        ((μ.map fun i ↦ (i, i)).fst.prod (μ.map fun i ↦ (i, i)).snd) = 1) ∧
    (∃ ν : Measure (Fin 2), IsProbabilityMeasure ν ∧
      chiSqDiv (ν.map fun i ↦ (i, i))
        ((ν.map fun i ↦ (i, i)).fst.prod (ν.map fun i ↦ (i, i)).snd) = 0) := by
  refine ⟨⟨uniformOn Set.univ, inferInstance, fun i ↦ ?_, ?_⟩,
    ⟨Measure.dirac 0, inferInstance, chiSqDiv_diag_dirac_finTwo⟩⟩
  · rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
    exact ENNReal.div_pos one_ne_zero (by norm_num)
  · have h : ∀ i : Fin 2, 0 < (uniformOn (Set.univ : Set (Fin 2))) {i} := fun i ↦ by
      rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
      exact ENNReal.div_pos one_ne_zero (by norm_num)
    have heq := chiSqDiv_diag_eq_of_forall_singleton_pos (M := 2) (uniformOn Set.univ) h
    rw [heq]
    norm_num

/-- **Non-concave cubic counterexample on `Fin 2`**: for the convex normalized generator
`f(t) = t ^ 3 - 3 * t + 2` on `[0, ∞)`, the induced function `p ↦ p ^ 2 * (f (1 / p) - f 0)` is
not concave on `(0, 1]`, and the diagonal law with weights `(3 / 4, 1 / 4)` on `Fin 2` has
$f$-mutual information `13 / 3 > 3`, strictly exceeding the uniform diagonal value `3`. -/
theorem fMutualInfo_cubic_finTwo_counterexample :
    let f : ℝ → ℝ := fun t ↦ t ^ 3 - 3 * t + 2
    let μ : Measure (Fin 2) := (3 / 4 : ℝ≥0) • Measure.dirac 0 + (1 / 4 : ℝ≥0) • Measure.dirac 1
    ConvexOn ℝ (Set.Ici 0) f ∧ f 1 = 0 ∧ Tendsto f (𝓝[>] 0) (𝓝 (f 0)) ∧
      ¬ ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1) (fun p ↦ p ^ 2 * (f (1 / p) - f 0)) ∧
      IsProbabilityMeasure μ ∧
      fMutualInfo f (μ.map fun i ↦ (i, i)) = 13 / 3 ∧
      fMutualInfo f ((uniformOn (Set.univ : Set (Fin 2))).map fun i ↦ (i, i)) = 3 ∧
      fMutualInfo f ((uniformOn (Set.univ : Set (Fin 2))).map fun i ↦ (i, i)) <
        fMutualInfo f (μ.map fun i ↦ (i, i)) := by
  let f : ℝ → ℝ := fun t ↦ t ^ 3 - 3 * t + 2
  have hcvx : ConvexOn ℝ (Set.Ici 0) f := by
    have hpow : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ 3) := convexOn_pow 3
    have haff : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ -3 * t + 2) :=
      ⟨convex_Ici 0, fun x _ y _ u v _ _ huv ↦ by
        simp only [smul_eq_mul]
        exact le_of_eq (by linear_combination -2 * huv)⟩
    exact (hpow.add haff).congr fun t _ ↦ by dsimp [f]; ring
  have hf1 : f 1 = 0 := by norm_num [f]
  have hcont : Continuous f := by fun_prop
  have hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  let μ : Measure (Fin 2) := (3 / 4 : ℝ≥0) • Measure.dirac 0 + (1 / 4 : ℝ≥0) • Measure.dirac 1
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
    norm_cast
    norm_num⟩
  have hμ0 : μ.real {0} = 3 / 4 := by
    simp [μ, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton (0 : Fin 2))]
  have hμ1 : μ.real {1} = 1 / 4 := by
    simp [μ, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton (1 : Fin 2))]
  have hf_μ : fMutualInfo f (μ.map fun i ↦ (i, i)) = 13 / 3 := by
    rw [fMutualInfo_map_diag_eq_sum hcvx hf1 hcont0 μ, Fin.sum_univ_two, hμ0, hμ1]
    norm_num [f, ENNReal.ofReal_div_of_pos]
  have hf_unif : fMutualInfo f ((uniformOn (Set.univ : Set (Fin 2))).map fun i ↦ (i, i)) = 3 := by
    rw [fMutualInfo_uniformOn_diag (M := 2) (by decide) hcvx hf1 hcont0]
    norm_num [f]
  have hlt : fMutualInfo f ((uniformOn (Set.univ : Set (Fin 2))).map fun i ↦ (i, i)) <
      fMutualInfo f (μ.map fun i ↦ (i, i)) := by
    rw [hf_unif, hf_μ]
    refine lt_of_not_ge fun hge ↦ ?_
    have hmul : ((13 : ℝ≥0∞) / 3) * 3 ≤ 3 * 3 := by gcongr
    rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num)] at hmul
    norm_num at hmul
  have hnot_conc : ¬ ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1) (fun p ↦ p ^ 2 * (f (1 / p) - f 0)) := by
    intro hφ
    have hle := fMutualInfo_diag_le_of_concaveOn (M := 2) (by decide) hcvx hf1 hcont0 hφ μ
    rw [hf_μ] at hle
    norm_num [f] at hle
    have hmul : ((13 : ℝ≥0∞) / 3) * 3 ≤ 3 * 3 := by gcongr
    rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num)] at hmul
    norm_num at hmul
  exact ⟨hcvx, hf1, hcont0, hnot_conc, hμ_prob, hf_μ, hf_unif, hlt⟩

/-- Existence of a convex normalized generator `f` and a diagonal probability law on `Fin 2` whose
$f$-mutual information strictly exceeds the uniform diagonal value. -/
theorem exists_convex_not_concaveOn_diag_gt_uniformOn :
    ∃ (f : ℝ → ℝ) (μ : Measure (Fin 2)),
      ConvexOn ℝ (Set.Ici 0) f ∧ f 1 = 0 ∧ Tendsto f (𝓝[>] 0) (𝓝 (f 0)) ∧
      ¬ ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1) (fun p ↦ p ^ 2 * (f (1 / p) - f 0)) ∧
      IsProbabilityMeasure μ ∧
      fMutualInfo f ((uniformOn (Set.univ : Set (Fin 2))).map fun i ↦ (i, i)) <
        fMutualInfo f (μ.map fun i ↦ (i, i)) := by
  obtain ⟨hcvx, hf1, hcont0, hnot, hprob, _, _, hlt⟩ := fMutualInfo_cubic_finTwo_counterexample
  exact ⟨_, _, hcvx, hf1, hcont0, hnot, hprob, hlt⟩

end Corollaries

end InformationTheory
