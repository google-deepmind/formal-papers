module

public import PaperLib.Topology.FixedPoint.Kakutani
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

import PaperLib.Topology.FixedPoint.FanGlicksberg

/-!
# Kakutani–Fan–Glicksberg and Tychonoff Theorems on Probability Measures

This module embeds the space $\mathcal{P}(\Omega)$ of Borel probability measures
(`MeasureTheory.ProbabilityMeasure`, equipped with the topology of weak convergence) into the
weak-$*$ dual $(C_b(\Omega; \mathbb{R})^*, w^*)$ (`WeakDual ℝ (Ω →ᵇ ℝ)`) via bounded continuous
integration, proves continuity, injectivity, and convexity preservation of the embedding, and
deduces the set-valued Kakutani–Fan–Glicksberg and single-valued Tychonoff fixed-point theorems on
weakly compact convex sets of probability measures.

## Main declarations

- `MeasureTheory.ProbabilityMeasure.toWeakDualBCF`,
  `MeasureTheory.ProbabilityMeasure.toWeakDualBCF_apply`: canonical weak-$*$ integration functional
  mapping $\mu \in \mathcal{P}(\Omega)$ to $f \mapsto \int_\Omega f\,\mathrm{d}\mu$ in
  `WeakDual ℝ (Ω →ᵇ ℝ)`.
- `weakDual_locallyConvexSpace`, `continuous_toWeakDualBCF`, `injective_toWeakDualBCF`,
  `convex_image_toWeakDualBCF_of_convex_toMeasure`, `convex_image_toWeakDualBCF_iff`: Hausdorff
  local convexity of `WeakDual`, weak continuity, injectivity on Borel spaces with outer
  approximation of closed sets, and characterization of $\mathbb{R}_{\ge 0}$-convexity of underlying
  measures.
- `exists_isKakutaniFixedPtOn_probabilityMeasure`,
  `exists_isKakutaniFixedPtOn_probabilityMeasure_of_upperHemicontinuousOn`,
  `exists_isFixedPt_probabilityMeasure`: set-valued Kakutani–Fan–Glicksberg and single-valued
  Tychonoff fixed-point theorems on `MeasureTheory.ProbabilityMeasure`.

## References

* Eduardo Garibaldi, Irene Inoquio-Renteria, *A Ruelle–Perron–Frobenius theorem for expanding
  circle maps with an indifferent fixed point*, arXiv:2111.12882 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

section WeakDualEmbedding

open Filter MeasureTheory Topology
open scoped BoundedContinuousFunction NNReal ENNReal

/-- For any topological real module $V$, the weak-$*$ dual $(V^*, w^*)$ defined by `WeakDual` is a
locally convex real topological vector space. -/
lemma weakDual_locallyConvexSpace (V : Type*) [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] : LocallyConvexSpace ℝ (WeakDual ℝ V) :=
  inferInstanceAs <| LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ V))

/-- Canonical integration pairing mapping a Borel probability measure $\mu \in \mathcal{P}(\Omega)$
in `MeasureTheory.ProbabilityMeasure` to the continuous linear functional
$f \mapsto \int_\Omega f\,\mathrm{d}\mu$ in the weak-$*$ dual $(C_b(\Omega; \mathbb{R})^*, w^*)$
(`WeakDual` of `BoundedContinuousFunction`). -/
noncomputable def MeasureTheory.ProbabilityMeasure.toWeakDualBCF {Ω : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) : WeakDual ℝ (Ω →ᵇ ℝ) :=
  StrongDual.toWeakDual <| LinearMap.mkContinuous
    { toFun := fun f : Ω →ᵇ ℝ ↦ ∫ ω, f ω ∂(μ : Measure Ω)
      map_add' := fun f g ↦ integral_add
        (BoundedContinuousFunction.integrable (μ : Measure Ω) f)
        (BoundedContinuousFunction.integrable (μ : Measure Ω) g)
      map_smul' := fun c f ↦ by simp [integral_const_mul] }
    1 fun f ↦ by
      have hbound : ‖∫ ω, f ω ∂(μ : Measure Ω)‖ ≤
          ‖f‖ * (μ : Measure Ω).real Set.univ :=
        norm_integral_le_of_norm_le_const
          (Eventually.of_forall fun ω ↦ BoundedContinuousFunction.norm_coe_le_norm f ω)
      simpa using hbound

/-- Definitional unfolding of `MeasureTheory.ProbabilityMeasure.toWeakDualBCF`. -/
lemma MeasureTheory.ProbabilityMeasure.toWeakDualBCF_def {Ω : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) :
    μ.toWeakDualBCF = StrongDual.toWeakDual (LinearMap.mkContinuous
      { toFun := fun f : Ω →ᵇ ℝ ↦ ∫ ω, f ω ∂(μ : Measure Ω)
        map_add' := fun f g ↦ integral_add
          (BoundedContinuousFunction.integrable (μ : Measure Ω) f)
          (BoundedContinuousFunction.integrable (μ : Measure Ω) g)
        map_smul' := fun c f ↦ by simp [integral_const_mul] }
      1 fun f ↦ by
        have hbound : ‖∫ ω, f ω ∂(μ : Measure Ω)‖ ≤
            ‖f‖ * (μ : Measure Ω).real Set.univ :=
          norm_integral_le_of_norm_le_const
            (Eventually.of_forall fun ω ↦ BoundedContinuousFunction.norm_coe_le_norm f ω)
        simpa using hbound) :=
  rfl

/-- Evaluating `MeasureTheory.ProbabilityMeasure.toWeakDualBCF` at a bounded continuous function
$f : \Omega \to_b \mathbb{R}$ computes the Bochner integral $\int_\Omega f\,\mathrm{d}\mu$. -/
@[simp, grind =]
lemma MeasureTheory.ProbabilityMeasure.toWeakDualBCF_apply {Ω : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (f : Ω →ᵇ ℝ) :
    μ.toWeakDualBCF f = ∫ ω, f ω ∂(μ : Measure Ω) :=
  rfl

/-- The canonical integration map `MeasureTheory.ProbabilityMeasure.toWeakDualBCF` from
$\mathcal{P}(\Omega)$ (`MeasureTheory.ProbabilityMeasure`, equipped with the topology of weak
convergence) into $(C_b(\Omega; \mathbb{R})^*, w^*)$ (`WeakDual`, equipped with the weak-$*$
topology) is continuous. -/
theorem continuous_toWeakDualBCF {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] :
    Continuous (ProbabilityMeasure.toWeakDualBCF (Ω := Ω)) :=
  WeakDual.continuous_of_continuous_eval fun f ↦
    ProbabilityMeasure.continuous_integral f

/-- On any Borel space $\Omega$ satisfying `HasOuterApproxClosed` (in particular, on
every pseudometrizable or Polish space), `MeasureTheory.ProbabilityMeasure.toWeakDualBCF` is
injective. -/
theorem injective_toWeakDualBCF {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [HasOuterApproxClosed Ω] [BorelSpace Ω] :
    Function.Injective (ProbabilityMeasure.toWeakDualBCF (Ω := Ω)) := by
  intro μ ν h
  have hfin : μ.toFiniteMeasure = ν.toFiniteMeasure :=
    FiniteMeasure.ext_of_forall_integral_eq fun f ↦ DFunLike.congr_fun h f
  exact (ProbabilityMeasure.toFiniteMeasure_isEmbedding Ω).injective hfin

/-- On any topological measurable space $\Omega$ with measurable open sets, if the underlying
`MeasureTheory.Measure` image of $S \subseteq \mathcal{P}(\Omega)$ is convex over
$\mathbb{R}_{\ge 0}$, then its image under `MeasureTheory.ProbabilityMeasure.toWeakDualBCF` is
convex over $\mathbb{R}$ in $(C_b(\Omega; \mathbb{R})^*, w^*)$. -/
lemma convex_image_toWeakDualBCF_of_convex_toMeasure {Ω : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Ω] [OpensMeasurableSpace Ω] {S : Set (ProbabilityMeasure Ω)}
    (hS : Convex ℝ≥0 (((↑) : ProbabilityMeasure Ω → Measure Ω) '' S)) :
    Convex ℝ (ProbabilityMeasure.toWeakDualBCF '' S) := by
  rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ a b ha hb hab
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := NNReal.eq hab
  have hmem : a' • (μ₁ : Measure Ω) + b' • (μ₂ : Measure Ω) ∈
      ((↑) : ProbabilityMeasure Ω → Measure Ω) '' S :=
    hS ⟨μ₁, hμ₁, rfl⟩ ⟨μ₂, hμ₂, rfl⟩ zero_le zero_le hab'
  rcases hmem with ⟨ν, hνS, hν_eq⟩
  refine ⟨ν, hνS, WeakDual.toStrongDual.injective ?_⟩
  ext f
  simp only [map_add, map_smul, add_apply, smul_apply, WeakDual.toStrongDual_apply,
    ProbabilityMeasure.toWeakDualBCF_apply, smul_eq_mul]
  rw [hν_eq]
  have hint₁ : Integrable f (a' • (μ₁ : Measure Ω)) :=
    (BoundedContinuousFunction.integrable (μ₁ : Measure Ω) f).smul_measure ENNReal.coe_ne_top
  have hint₂ : Integrable f (b' • (μ₂ : Measure Ω)) :=
    (BoundedContinuousFunction.integrable (μ₂ : Measure Ω) f).smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure hint₁ hint₂, integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  rfl

/-- On a Borel space $\Omega$ satisfying `HasOuterApproxClosed`, a subset
$S \subseteq \mathcal{P}(\Omega)$ has $\mathbb{R}$-convex image under
`MeasureTheory.ProbabilityMeasure.toWeakDualBCF` in $(C_b(\Omega; \mathbb{R})^*, w^*)$ if and only
if its underlying image in `MeasureTheory.Measure` is convex over $\mathbb{R}_{\ge 0}$. -/
theorem convex_image_toWeakDualBCF_iff {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [HasOuterApproxClosed Ω] [BorelSpace Ω] {S : Set (ProbabilityMeasure Ω)} :
    Convex ℝ (ProbabilityMeasure.toWeakDualBCF '' S) ↔
      Convex ℝ≥0 (((↑) : ProbabilityMeasure Ω → Measure Ω) '' S) := by
  refine ⟨fun hS ↦ ?_, convex_image_toWeakDualBCF_of_convex_toMeasure⟩
  rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ a' b' _ _ hab'
  have hprob : IsProbabilityMeasure (a' • (μ₁ : Measure Ω) + b' • (μ₂ : Measure Ω)) := ⟨by
    simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
      ← ENNReal.coe_add, hab', ENNReal.coe_one]⟩
  let μMix : ProbabilityMeasure Ω := ⟨a' • (μ₁ : Measure Ω) + b' • (μ₂ : Measure Ω), hprob⟩
  have hhab : (a' : ℝ) + (b' : ℝ) = 1 := by exact_mod_cast hab'
  have hdual_eq : μMix.toWeakDualBCF =
      (a' : ℝ) • μ₁.toWeakDualBCF + (b' : ℝ) • μ₂.toWeakDualBCF := by
    refine WeakDual.toStrongDual.injective ?_
    ext f
    simp only [map_add, map_smul, add_apply, smul_apply, WeakDual.toStrongDual_apply,
      ProbabilityMeasure.toWeakDualBCF_apply, smul_eq_mul]
    have hμMix_coe : (μMix : Measure Ω) = a' • (μ₁ : Measure Ω) + b' • (μ₂ : Measure Ω) := rfl
    rw [hμMix_coe]
    have hint₁ : Integrable f (a' • (μ₁ : Measure Ω)) :=
      (BoundedContinuousFunction.integrable (μ₁ : Measure Ω) f).smul_measure ENNReal.coe_ne_top
    have hint₂ : Integrable f (b' • (μ₂ : Measure Ω)) :=
      (BoundedContinuousFunction.integrable (μ₂ : Measure Ω) f).smul_measure ENNReal.coe_ne_top
    rw [integral_add_measure hint₁ hint₂, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure]
    simp [NNReal.smul_def]
  have hmem_img : μMix.toWeakDualBCF ∈ ProbabilityMeasure.toWeakDualBCF '' S := by
    rw [hdual_eq]
    exact hS ⟨μ₁, hμ₁, rfl⟩ ⟨μ₂, hμ₂, rfl⟩ a'.coe_nonneg b'.coe_nonneg hhab
  rcases hmem_img with ⟨ν, hνS, hνeq⟩
  have hμ_eq : μMix = ν := injective_toWeakDualBCF hνeq.symm
  exact ⟨ν, hνS, congrArg Subtype.val hμ_eq.symm⟩

/-- The Kakutani–Fan–Glicksberg fixed-point theorem on spaces of probability measures
(closed-graph form): let $\Omega$ be a Borel space satisfying `HasOuterApproxClosed`
(such as any Polish or metrizable space), let $K \subseteq \mathcal{P}(\Omega)$ be nonempty,
compact (in the topology of weak convergence), and convex over $\mathbb{R}_{\ge 0}$ in
`MeasureTheory.Measure`, and let $\Phi : \mathcal{P}(\Omega) \to \mathcal{P}(\mathcal{P}(\Omega))$
satisfy `HasClosedGraphOn` on $K$ with nonempty convex values contained in $K$. Then there exists
$\mu^* \in K$ with $\mu^* \in \Phi(\mu^*)$. -/
theorem exists_isKakutaniFixedPtOn_probabilityMeasure {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [HasOuterApproxClosed Ω] [BorelSpace Ω]
    {K : Set (ProbabilityMeasure Ω)} {Φ : ProbabilityMeasure Ω → Set (ProbabilityMeasure Ω)}
    (hne : K.Nonempty) (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ≥0 (((↑) : ProbabilityMeasure Ω → Measure Ω) '' K))
    (hΦ_closed : HasClosedGraphOn K Φ) (hΦ_ne : ∀ μ ∈ K, (Φ μ).Nonempty)
    (hΦ_convex : ∀ μ ∈ K, Convex ℝ≥0 (((↑) : ProbabilityMeasure Ω → Measure Ω) '' Φ μ))
    (hΦ_sub : ∀ μ ∈ K, Φ μ ⊆ K) :
    ∃ μStar : ProbabilityMeasure Ω, IsKakutaniFixedPtOn K Φ μStar := by
  have : LocallyConvexSpace ℝ (WeakDual ℝ (Ω →ᵇ ℝ)) := weakDual_locallyConvexSpace (Ω →ᵇ ℝ)
  exact exists_isKakutaniFixedPtOn_of_continuousOn_injOn hne hK_compact
    continuous_toWeakDualBCF.continuousOn injective_toWeakDualBCF.injOn
    (convex_image_toWeakDualBCF_of_convex_toMeasure hK_convex) hΦ_closed hΦ_ne hΦ_sub
    fun μ hμ ↦ convex_image_toWeakDualBCF_of_convex_toMeasure (hΦ_convex μ hμ)

/-- The Kakutani–Fan–Glicksberg fixed-point theorem on spaces of probability measures
(upper-hemicontinuous form): on a Borel space $\Omega$ satisfying `HasOuterApproxClosed`, let
$K \subseteq \mathcal{P}(\Omega)$ be nonempty, weakly compact, and convex over $\mathbb{R}_{\ge 0}$
in `MeasureTheory.Measure`, and let
$\Phi : \mathcal{P}(\Omega) \to \mathcal{P}(\mathcal{P}(\Omega))$ satisfy `UpperHemicontinuousOn`
on $K$ with nonempty, weakly closed, convex values $\Phi(\mu) \subseteq K$ for every $\mu \in K$.
Then there exists $\mu^* \in K$ satisfying $\mu^* \in \Phi(\mu^*)$. -/
theorem exists_isKakutaniFixedPtOn_probabilityMeasure_of_upperHemicontinuousOn {Ω : Type*}
    [TopologicalSpace Ω] [MeasurableSpace Ω] [HasOuterApproxClosed Ω] [BorelSpace Ω]
    {K : Set (ProbabilityMeasure Ω)} {Φ : ProbabilityMeasure Ω → Set (ProbabilityMeasure Ω)}
    (hne : K.Nonempty) (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ≥0 (((↑) : ProbabilityMeasure Ω → Measure Ω) '' K))
    (hΦ_uhc : UpperHemicontinuousOn Φ K) (hΦ_isClosed : ∀ μ ∈ K, IsClosed (Φ μ))
    (hΦ_ne : ∀ μ ∈ K, (Φ μ).Nonempty)
    (hΦ_convex : ∀ μ ∈ K, Convex ℝ≥0 (((↑) : ProbabilityMeasure Ω → Measure Ω) '' Φ μ))
    (hΦ_sub : ∀ μ ∈ K, Φ μ ⊆ K) :
    ∃ μStar : ProbabilityMeasure Ω, IsKakutaniFixedPtOn K Φ μStar :=
  exists_isKakutaniFixedPtOn_probabilityMeasure hne hK_compact hK_convex
    ((hasClosedGraphOn_iff_upperHemicontinuousOn hK_compact hΦ_sub).mpr ⟨hΦ_uhc, hΦ_isClosed⟩)
    hΦ_ne hΦ_convex hΦ_sub

/-- Single-valued Tychonoff fixed-point theorem on spaces of probability measures: every map
$f : \mathcal{P}(\Omega) \to \mathcal{P}(\Omega)$ weakly continuous on a nonempty, weakly compact,
$\mathbb{R}_{\ge 0}$-convex subset $K \subseteq \mathcal{P}(\Omega)$ with $f(K) \subseteq K$ on a
Borel space $\Omega$ satisfying `HasOuterApproxClosed` admits a fixed point $\mu^* \in K$ with
$f(\mu^*) = \mu^*$. -/
theorem exists_isFixedPt_probabilityMeasure {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [HasOuterApproxClosed Ω] [BorelSpace Ω]
    {K : Set (ProbabilityMeasure Ω)} {f : ProbabilityMeasure Ω → ProbabilityMeasure Ω}
    (hne : K.Nonempty) (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ≥0 (((↑) : ProbabilityMeasure Ω → Measure Ω) '' K))
    (hf_cont : ContinuousOn f K) (hf_maps : Set.MapsTo f K K) :
    ∃ μStar ∈ K, Function.IsFixedPt f μStar := by
  have : LocallyConvexSpace ℝ (WeakDual ℝ (Ω →ᵇ ℝ)) := weakDual_locallyConvexSpace (Ω →ᵇ ℝ)
  exact exists_isFixedPt_of_continuousOn_injOn hne hK_compact
    continuous_toWeakDualBCF.continuousOn injective_toWeakDualBCF.injOn
    (convex_image_toWeakDualBCF_of_convex_toMeasure hK_convex) hf_cont hf_maps

end WeakDualEmbedding
