module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Separating and Convergence-Determining Families for Probability Measures

This module develops separating, convergence-determining, and strongly separating families of real
bounded continuous functions for Borel probability measures (`MeasureTheory.ProbabilityMeasure`),
proved in Lean under standard Lean axioms:

1. **Core predicates (`IsSeparating`, `IsConvergenceDetermining`, `IsStronglySeparating`)**:
   characterizations, monotonicity, `Set.univ` instances, point separation on metric spaces, and
   `isSeparating_of_isConvergenceDetermining` under `HasOuterApproxClosed`.
2. **Borel generation (`borel_eq_generateFrom_of_isStronglySeparating`,
   `borel_eq_biSup_comap_of_isStronglySeparating`)**: open preimages under strongly separating
   families generate `borel E` on separable pseudometric spaces.
3. **Separating & convergence-determining criteria (`isSeparating_of_separatesPoints`,
   `tendsto_of_isStronglySeparating`, `isConvergenceDetermining_of_isStronglySeparating`)**:
   multiplicative point-separating families separate Borel probability measures on Polish spaces,
   and multiplicative strongly separating families determine weak convergence along countably
   generated filters on separable pseudometric Borel spaces without requiring `1 ∈ ℱ` or
   completeness.
4. **Witnesses and sharpness on `ℝ` (`arctanPowFamily`, `isConvergenceDetermining_arctanPowFamily`,
   `exists_isSeparating_not_isConvergenceDetermining`)**: positive powers of $\arctan$ form a
   countable non-unital convergence-determining family on `ℝ`, whereas
   `{f : ℝ →ᵇ ℝ | Tendsto f atTop (𝓝 (f 0))}` separates measures without determining convergence.

## Main declarations

* `MeasureTheory.ProbabilityMeasure.IsSeparating`,
  `MeasureTheory.ProbabilityMeasure.IsConvergenceDetermining`,
  `MeasureTheory.ProbabilityMeasure.IsStronglySeparating`,
  `MeasureTheory.ProbabilityMeasure.isSeparating_of_isConvergenceDetermining`.
* `MeasureTheory.ProbabilityMeasure.borel_eq_generateFrom_of_isStronglySeparating`,
  `MeasureTheory.ProbabilityMeasure.borel_eq_biSup_comap_of_isStronglySeparating`.
* `MeasureTheory.ProbabilityMeasure.isSeparating_of_separatesPoints`,
  `MeasureTheory.ProbabilityMeasure.isSeparating_subalgebra_of_separatesPoints`,
  `MeasureTheory.ProbabilityMeasure.tendsto_of_isStronglySeparating`,
  `MeasureTheory.ProbabilityMeasure.isConvergenceDetermining_of_isStronglySeparating`.
* `MeasureTheory.ProbabilityMeasure.arctanBCF`, `MeasureTheory.ProbabilityMeasure.arctanPowFamily`,
  `MeasureTheory.ProbabilityMeasure.isStronglySeparating_arctanPowFamily`,
  `MeasureTheory.ProbabilityMeasure.isConvergenceDetermining_arctanPowFamily`,
  `MeasureTheory.ProbabilityMeasure.exists_isSeparating_not_isConvergenceDetermining`.

## References

* Dominika Jasinska, Yuri Kozitsky, *A Markov process for an infinite age-structured
  population*, arXiv:2112.04992 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set TopologicalSpace BoundedContinuousFunction
open scoped Topology NNReal ENNReal Polynomial

namespace MeasureTheory.ProbabilityMeasure

section Predicates

variable {E : Type*}

/-- A family `ℱ` of real-valued bounded continuous functions on `E` is *separating* for
probability measures if equality of integrals over `ℱ` implies equality of measures. -/
def IsSeparating [TopologicalSpace E] [MeasurableSpace E] (ℱ : Set (E →ᵇ ℝ)) : Prop :=
  ∀ ⦃μ₁ μ₂ : ProbabilityMeasure E⦄,
    (∀ f ∈ ℱ, ∫ x, f x ∂(μ₁ : Measure E) = ∫ x, f x ∂(μ₂ : Measure E)) → μ₁ = μ₂

theorem isSeparating_def [TopologicalSpace E] [MeasurableSpace E] (ℱ : Set (E →ᵇ ℝ)) :
    IsSeparating ℱ = ∀ ⦃μ₁ μ₂ : ProbabilityMeasure E⦄,
      (∀ f ∈ ℱ, ∫ x, f x ∂(μ₁ : Measure E) = ∫ x, f x ∂(μ₂ : Measure E)) → μ₁ = μ₂ := by rfl

@[simp, grind =]
theorem isSeparating_iff [TopologicalSpace E] [MeasurableSpace E] {ℱ : Set (E →ᵇ ℝ)} :
    IsSeparating ℱ ↔ ∀ ⦃μ₁ μ₂ : ProbabilityMeasure E⦄,
      (∀ f ∈ ℱ, ∫ x, f x ∂(μ₁ : Measure E) = ∫ x, f x ∂(μ₂ : Measure E)) → μ₁ = μ₂ := by rfl

/-- Any superset of a separating family is separating. -/
theorem IsSeparating.mono [TopologicalSpace E] [MeasurableSpace E] {ℱ 𝒢 : Set (E →ᵇ ℝ)}
    (hℱ : IsSeparating ℱ) (hsub : ℱ ⊆ 𝒢) : IsSeparating 𝒢 :=
  fun _ _ h ↦ hℱ fun f hf ↦ h f (hsub hf)

/-- On any Borel space with `HasOuterApproxClosed`, `Set.univ` separates probability measures. -/
theorem isSeparating_univ [TopologicalSpace E] [HasOuterApproxClosed E] [MeasurableSpace E]
    [BorelSpace E] : IsSeparating (Set.univ : Set (E →ᵇ ℝ)) := fun _ _ h ↦
  toMeasure_injective <|
    MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ h f (mem_univ f)

/-- A family `ℱ` of real-valued bounded continuous functions on `E` is *convergence-determining*
if sequential convergence of integrals over `ℱ` implies weak convergence of measures. -/
def IsConvergenceDetermining [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (ℱ : Set (E →ᵇ ℝ)) : Prop :=
  ∀ ⦃μs : ℕ → ProbabilityMeasure E⦄ ⦃μ : ProbabilityMeasure E⦄,
    (∀ f ∈ ℱ,
      Tendsto (fun n ↦ ∫ x, f x ∂(μs n : Measure E)) atTop (𝓝 (∫ x, f x ∂(μ : Measure E)))) →
      Tendsto μs atTop (𝓝 μ)

theorem isConvergenceDetermining_def [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (ℱ : Set (E →ᵇ ℝ)) :
    IsConvergenceDetermining ℱ = ∀ ⦃μs : ℕ → ProbabilityMeasure E⦄ ⦃μ : ProbabilityMeasure E⦄,
      (∀ f ∈ ℱ,
        Tendsto (fun n ↦ ∫ x, f x ∂(μs n : Measure E)) atTop (𝓝 (∫ x, f x ∂(μ : Measure E)))) →
        Tendsto μs atTop (𝓝 μ) := by rfl

@[simp, grind =]
theorem isConvergenceDetermining_iff [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ℱ : Set (E →ᵇ ℝ)} :
    IsConvergenceDetermining ℱ ↔ ∀ ⦃μs : ℕ → ProbabilityMeasure E⦄ ⦃μ : ProbabilityMeasure E⦄,
      (∀ f ∈ ℱ,
        Tendsto (fun n ↦ ∫ x, f x ∂(μs n : Measure E)) atTop (𝓝 (∫ x, f x ∂(μ : Measure E)))) →
        Tendsto μs atTop (𝓝 μ) := by rfl

/-- Any superset of a convergence-determining family is convergence-determining. -/
theorem IsConvergenceDetermining.mono [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ℱ 𝒢 : Set (E →ᵇ ℝ)} (hℱ : IsConvergenceDetermining ℱ)
    (hsub : ℱ ⊆ 𝒢) : IsConvergenceDetermining 𝒢 := fun _ _ h ↦ hℱ fun f hf ↦ h f (hsub hf)

/-- The full space `Set.univ : Set (E →ᵇ ℝ)` is always convergence-determining. -/
theorem isConvergenceDetermining_univ [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] : IsConvergenceDetermining (Set.univ : Set (E →ᵇ ℝ)) :=
  fun _ _ h ↦ tendsto_iff_forall_integral_tendsto.mpr fun f ↦ h f (mem_univ f)

/-- Every convergence-determining family on a Borel space with `HasOuterApproxClosed` separates
probability measures. -/
theorem isSeparating_of_isConvergenceDetermining [TopologicalSpace E] [HasOuterApproxClosed E]
    [MeasurableSpace E] [BorelSpace E] {ℱ : Set (E →ᵇ ℝ)} (hℱ : IsConvergenceDetermining ℱ) :
    IsSeparating ℱ := fun μ₁ _ h ↦
  tendsto_nhds_unique (f := fun _ : ℕ ↦ μ₁) tendsto_const_nhds
    (hℱ fun f hf ↦ by simpa only [h f hf] using tendsto_const_nhds)

/-- A family `ℱ` of real-valued bounded continuous functions on a pseudometric space `E` *strongly
separates points* if outside every ball `Metric.ball x ε` (`ε > 0`) a finite subfamily `S ⊆ ℱ`
achieves a uniform separation margin `δ > 0` from `x`. -/
def IsStronglySeparating [PseudoMetricSpace E] (ℱ : Set (E →ᵇ ℝ)) : Prop :=
  ∀ (x : E) {ε : ℝ}, 0 < ε → ∃ S : Finset (E →ᵇ ℝ), (↑S : Set (E →ᵇ ℝ)) ⊆ ℱ ∧
    ∃ δ > 0, ∀ y ∉ Metric.ball x ε, ∃ f ∈ S, δ ≤ |f y - f x|

theorem isStronglySeparating_def [PseudoMetricSpace E] (ℱ : Set (E →ᵇ ℝ)) :
    IsStronglySeparating ℱ = ∀ (x : E) {ε : ℝ}, 0 < ε →
      ∃ S : Finset (E →ᵇ ℝ), (↑S : Set (E →ᵇ ℝ)) ⊆ ℱ ∧
        ∃ δ > 0, ∀ y ∉ Metric.ball x ε, ∃ f ∈ S, δ ≤ |f y - f x| := by rfl

@[simp, grind =]
theorem isStronglySeparating_iff [PseudoMetricSpace E] {ℱ : Set (E →ᵇ ℝ)} :
    IsStronglySeparating ℱ ↔ ∀ (x : E) {ε : ℝ}, 0 < ε →
      ∃ S : Finset (E →ᵇ ℝ), (↑S : Set (E →ᵇ ℝ)) ⊆ ℱ ∧
        ∃ δ > 0, ∀ y ∉ Metric.ball x ε, ∃ f ∈ S, δ ≤ |f y - f x| := by rfl

/-- Any superset of a strongly separating family is strongly separating. -/
theorem IsStronglySeparating.mono [PseudoMetricSpace E] {ℱ 𝒢 : Set (E →ᵇ ℝ)}
    (hℱ : IsStronglySeparating ℱ) (hsub : ℱ ⊆ 𝒢) : IsStronglySeparating 𝒢 := fun x _ hε ↦
  let ⟨S, hS, δ, hδ, hsep⟩ := hℱ x hε; ⟨S, hS.trans hsub, δ, hδ, hsep⟩

/-- On any pseudometric space `E`, `Set.univ : Set (E →ᵇ ℝ)` strongly separates points. -/
theorem isStronglySeparating_univ [PseudoMetricSpace E] :
    IsStronglySeparating (Set.univ : Set (E →ᵇ ℝ)) := by
  intro x ε hε
  let f : E →ᵇ ℝ := ofNormedAddCommGroup (fun y ↦ min ε (dist y x))
    (continuous_const.min (continuous_id.dist continuous_const)) ε fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hε.le dist_nonneg)]; exact min_le_left _ _
  refine ⟨{f}, subset_univ _, ε, hε, fun y hy ↦ ⟨f, Finset.mem_singleton_self f, ?_⟩⟩
  have hy_ge : ε ≤ dist y x := not_lt.mp (by simpa only [Metric.mem_ball] using hy)
  change ε ≤ |min ε (dist y x) - min ε (dist x x)|
  rw [dist_self, min_eq_right hε.le, min_eq_left hy_ge, sub_zero, abs_of_pos hε]

/-- On a metric space `E`, any strongly separating family separates distinct points. -/
theorem IsStronglySeparating.separatesPoints [MetricSpace E] {ℱ : Set (E →ᵇ ℝ)}
    (hℱ : IsStronglySeparating ℱ) :
    Set.SeparatesPoints ((fun f : E →ᵇ ℝ ↦ (f : E → ℝ)) '' ℱ) := fun x y hxy ↦ by
  obtain ⟨S, hS, δ, hδ, hsep⟩ := hℱ x (dist_pos.mpr hxy.symm)
  obtain ⟨f, hfS, hle⟩ := hsep y (by simp)
  exact ⟨(f : E → ℝ), ⟨f, hS hfS, rfl⟩, fun heq ↦ by linarith [show |f y - f x| = 0 by simp [heq]]⟩

end Predicates

section MainTheorems

/-- On a separable pseudometric space `E`, open preimages under any strongly separating family
`ℱ : Set (E →ᵇ ℝ)` generate `borel E`. -/
theorem borel_eq_generateFrom_of_isStronglySeparating {E : Type*} [PseudoMetricSpace E]
    [SeparableSpace E] {ℱ : Set (E →ᵇ ℝ)} (hℱ : IsStronglySeparating ℱ) :
    borel E = MeasurableSpace.generateFrom
      {s : Set E | ∃ f ∈ ℱ, ∃ U : Set ℝ, IsOpen U ∧ s = (f : E → ℝ) ⁻¹' U} := by
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  let m₀ : MeasurableSpace E := MeasurableSpace.generateFrom
    {s : Set E | ∃ f ∈ ℱ, ∃ U : Set ℝ, IsOpen U ∧ s = (f : E → ℝ) ⁻¹' U}
  refine le_antisymm (MeasurableSpace.generateFrom_le fun G hG ↦ ?_)
    (MeasurableSpace.generateFrom_le ?_)
  · choose ε hε_pos hε_sub using fun x : G ↦ Metric.isOpen_iff.mp hG x.val x.property
    choose S hS_sub δ hδ_pos hsep using fun x : G ↦ hℱ x.val (hε_pos x)
    let V : G → Set E := fun x ↦ ⋂ f ∈ S x, (f : E → ℝ) ⁻¹' Metric.ball (f x.val) (δ x)
    have hV_open : ∀ x : G, IsOpen (V x) := fun x ↦
      isOpen_biInter_finset fun f _ ↦ Metric.isOpen_ball.preimage f.continuous
    have hxV : ∀ x : G, (x : E) ∈ V x := fun x ↦ by
      simp only [V, mem_iInter, Metric.mem_ball, mem_preimage, dist_self]; exact fun _ _ ↦ hδ_pos x
    have hVG : ∀ x : G, V x ⊆ G := fun x y hy ↦ hε_sub x <| by
      by_contra hy_ball
      obtain ⟨f, hfS, hle⟩ := hsep x y hy_ball
      have hy_lt : dist (f y) (f x.val) < δ x := mem_iInter₂.mp hy f hfS
      linarith [Real.dist_eq (f y) (f x.val)]
    obtain ⟨T₀, hT₀_count, hT₀_eq⟩ := isOpen_iUnion_countable V hV_open
    rw [show G = ⋃ x ∈ T₀, V x from hT₀_eq ▸
      Subset.antisymm (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩) (iUnion_subset hVG)]
    let _ : MeasurableSpace E := m₀
    exact MeasurableSet.biUnion hT₀_count fun x _ ↦
      Finset.measurableSet_biInter (S x) fun f hfS ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨f, hS_sub x hfS, Metric.ball (f x.val) (δ x), Metric.isOpen_ball, rfl⟩
  · rintro s ⟨f, _, U, hU, rfl⟩
    let _ : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
    exact f.continuous.measurable hU.measurableSet

/-- On a separable pseudometric space `E`, `borel E` equals the supremum of pullback Borel
$\sigma$-algebras over any strongly separating family `ℱ : Set (E →ᵇ ℝ)`. -/
theorem borel_eq_biSup_comap_of_isStronglySeparating {E : Type*} [PseudoMetricSpace E]
    [SeparableSpace E] {ℱ : Set (E →ᵇ ℝ)} (hℱ : IsStronglySeparating ℱ) :
    borel E = ⨆ f ∈ ℱ, MeasurableSpace.comap (f : E → ℝ) inferInstance := by
  refine le_antisymm ?_ (iSup₂_le fun f _ ↦ ?_)
  · rw [borel_eq_generateFrom_of_isStronglySeparating hℱ]
    refine MeasurableSpace.generateFrom_le ?_; rintro s ⟨f, hf, U, hU, rfl⟩
    exact le_iSup₂ (f := fun g (_ : g ∈ ℱ) ↦ MeasurableSpace.comap (g : E → ℝ) inferInstance)
      f hf _ ⟨U, hU.measurableSet, rfl⟩
  · let _ : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
    exact f.continuous.measurable.comap_le

private noncomputable def spanInsertSubalgebra {E : Type*} [TopologicalSpace E]
    {ℱ : Set (E →ᵇ ℝ)} (hmul : ∀ f ∈ ℱ, ∀ g ∈ ℱ, f * g ∈ ℱ) : Subalgebra ℝ (E →ᵇ ℝ) :=
  let M : Submodule ℝ (E →ᵇ ℝ) := Submodule.span ℝ (insert (1 : E →ᵇ ℝ) ℱ)
  { __ := M, one_mem' := Submodule.subset_span (mem_insert 1 ℱ),
    algebraMap_mem' := fun r ↦ Algebra.algebraMap_eq_smul_one (A := E →ᵇ ℝ) r ▸
      M.smul_mem r (Submodule.subset_span (mem_insert 1 ℱ)),
    mul_mem' := fun {a b} ha hb ↦ by
      have hmul_ins : ∀ f ∈ insert (1 : E →ᵇ ℝ) ℱ, ∀ g ∈ insert (1 : E →ᵇ ℝ) ℱ,
          f * g ∈ insert (1 : E →ᵇ ℝ) ℱ := by
        rintro f (rfl | hf) g (rfl | hg)
        · simp
        · simpa using Or.inr hg
        · simpa using Or.inr hf
        · exact Or.inr (hmul f hf g hg)
      induction ha using Submodule.span_induction with
      | mem x hx =>
        induction hb using Submodule.span_induction with
        | mem y hy => exact Submodule.subset_span (hmul_ins x hx y hy)
        | zero => simp
        | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact M.add_mem ih₁ ih₂
        | smul r _ _ ih => rw [mul_smul_comm]; exact M.smul_mem r ih
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact M.add_mem ih₁ ih₂
      | smul r _ _ ih => rw [smul_mul_assoc]; exact M.smul_mem r ih }

private lemma subset_spanInsertSubalgebra {E : Type*} [TopologicalSpace E] {ℱ : Set (E →ᵇ ℝ)}
    (hmul : ∀ f ∈ ℱ, ∀ g ∈ ℱ, f * g ∈ ℱ) : ℱ ⊆ (spanInsertSubalgebra hmul : Set (E →ᵇ ℝ)) :=
  fun _ hf ↦ Submodule.subset_span (mem_insert_of_mem 1 hf)

/-- On a Polish space `E`, if `ℱ : Set (E →ᵇ ℝ)` separates points and is closed under pointwise
multiplication (without requiring `1 ∈ ℱ`), then `ℱ` separates Borel probability measures. -/
theorem isSeparating_of_separatesPoints {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] {ℱ : Set (E →ᵇ ℝ)}
    (hsep : Set.SeparatesPoints ((fun f : E →ᵇ ℝ ↦ (f : E → ℝ)) '' ℱ))
    (hmul : ∀ f ∈ ℱ, ∀ g ∈ ℱ, f * g ∈ ℱ) : IsSeparating ℱ := by
  intro μ₁ μ₂ hint
  have hstar : ∀ g : E →ᵇ ℝ, star g = g := fun g ↦ by ext x; simp
  let Astar : StarSubalgebra ℝ (E →ᵇ ℝ) :=
    { spanInsertSubalgebra hmul with star_mem' := fun {g} hg ↦ by rwa [hstar] }
  have hAsep : (Astar.map (toContinuousMapStarₐ ℝ)).SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨_, ⟨f, hf, rfl⟩, hfxy⟩ := hsep hxy
    exact ⟨(f.toContinuousMap : E → ℝ),
      ⟨f.toContinuousMap, ⟨f, subset_spanInsertSubalgebra hmul hf, rfl⟩, rfl⟩, hfxy⟩
  have hAint : ∀ g ∈ Astar, ∫ x, g x ∂(μ₁ : Measure E) = ∫ x, g x ∂(μ₂ : Measure E) := by
    intro g hg; change g ∈ Submodule.span ℝ (insert (1 : E →ᵇ ℝ) ℱ) at hg
    induction hg using Submodule.span_induction with
    | mem f hf =>
      rcases hf with rfl | hf
      · simp
      · exact hint f hf
    | zero => simp
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      rw [FunLike.coe_add, Pi.add_def, integral_add (g₁.integrable _) (g₂.integrable _),
        integral_add (g₁.integrable _) (g₂.integrable _), ih₁, ih₂]
    | smul r g₀ _ ih => rw [FunLike.coe_smul, Pi.smul_def, integral_smul, integral_smul, ih]
  exact toMeasure_injective <|
    MeasureTheory.ext_of_forall_mem_subalgebra_integral_eq_of_polish hAsep hAint

/-- Any unital subalgebra `A : Subalgebra ℝ (E →ᵇ ℝ)` separating points on a Polish space `E`
separates Borel probability measures. -/
theorem isSeparating_subalgebra_of_separatesPoints {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (A : Subalgebra ℝ (E →ᵇ ℝ))
    (hsep : (A.map (toContinuousMapₐ ℝ)).SeparatesPoints) : IsSeparating (A : Set (E →ᵇ ℝ)) := by
  refine isSeparating_of_separatesPoints (fun x y hxy ↦ ?_) fun _ hf _ hg ↦ A.mul_mem hf hg
  obtain ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, hfxy⟩ := hsep hxy
  exact ⟨(f : E → ℝ), ⟨f, hf, rfl⟩, hfxy⟩

private lemma dist_integral_le_norm {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (ν : ProbabilityMeasure E) (g₁ g₂ : E →ᵇ ℝ) :
    dist (∫ x, g₁ x ∂(ν : Measure E)) (∫ x, g₂ x ∂(ν : Measure E)) ≤ ‖g₁ - g₂‖ := by
  rw [dist_eq_norm, ← integral_sub (g₁.integrable _) (g₂.integrable _)]
  refine (norm_integral_le_integral_norm _).trans <|
    (integral_mono (g := fun _ ↦ ‖g₁ - g₂‖) ((g₁ - g₂).integrable _).norm (integrable_const _)
      fun x ↦ ?_).trans_eq (by simp)
  simpa only [FunLike.coe_sub, Pi.sub_apply] using norm_coe_le_norm (g₁ - g₂) x

private lemma tendsto_integral_of_mem_topologicalClosure {E ι : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {L : Filter ι}
    {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E} {ℱ : Set (E →ᵇ ℝ)}
    (hmul : ∀ f ∈ ℱ, ∀ g ∈ ℱ, f * g ∈ ℱ)
    (hint : ∀ f ∈ ℱ,
      Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure E)) L (𝓝 (∫ x, f x ∂(μ : Measure E))))
    {g : E →ᵇ ℝ} (hg : g ∈ (spanInsertSubalgebra hmul).topologicalClosure) :
    Tendsto (fun i ↦ ∫ x, g x ∂(μs i : Measure E)) L (𝓝 (∫ x, g x ∂(μ : Measure E))) := by
  have hA : ∀ g₀ ∈ spanInsertSubalgebra hmul,
      Tendsto (fun i ↦ ∫ x, g₀ x ∂(μs i : Measure E)) L (𝓝 (∫ x, g₀ x ∂(μ : Measure E))) := by
    intro g₀ hg₀; change g₀ ∈ Submodule.span ℝ (insert (1 : E →ᵇ ℝ) ℱ) at hg₀
    induction hg₀ using Submodule.span_induction with
    | mem f hf =>
      rcases hf with rfl | hf
      · simp only [FunLike.coe_one, Pi.one_apply, MeasureTheory.integral_const, smul_eq_mul,
          mul_one, measureReal_eq_coe_coeFn, coeFn_univ, NNReal.coe_one]
        exact tendsto_const_nhds
      · exact hint f hf
    | zero => simp only [FunLike.coe_zero, Pi.zero_apply, integral_zero, tendsto_const_nhds]
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      simp_rw [FunLike.coe_add, Pi.add_apply, integral_add (g₁.integrable _) (g₂.integrable _)]
      exact ih₁.add ih₂
    | smul r g₁ _ ih =>
      simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul]
      exact ih.const_mul r
  rw [Metric.tendsto_nhds]; intro ε hε
  rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hg
  obtain ⟨g₀, hg₀A, hdist⟩ := hg (ε / 3) (by positivity)
  rw [dist_eq_norm] at hdist
  filter_upwards [(Metric.tendsto_nhds.mp (hA g₀ hg₀A)) (ε / 3) (by positivity)] with i hi
  refine (dist_triangle4 _ (∫ x, g₀ x ∂(μs i : Measure E)) (∫ x, g₀ x ∂(μ : Measure E)) _).trans_lt
    ?_
  rw [dist_comm (∫ x, g₀ x ∂(μ : Measure E))]
  linarith [dist_integral_le_norm (μs i) g g₀, dist_integral_le_norm μ g g₀]

private lemma compContinuous_mem_topologicalClosure {E : Type*} [TopologicalSpace E]
    {A : Subalgebra ℝ (E →ᵇ ℝ)} {g : E →ᵇ ℝ} (hg : g ∈ A) (ψ : ℝ →ᵇ ℝ) :
    ψ.compContinuous g.toContinuousMap ∈ A.topologicalClosure := by
  rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-‖g‖) ‖g‖ ψ
    ψ.continuous.continuousOn (ε / 2) (half_pos hε)
  let pg : E →ᵇ ℝ := Polynomial.aeval g p
  have hpg : pg ∈ A := by
    rw [show pg = A.val (Polynomial.aeval (⟨g, hg⟩ : A) p) from
      Polynomial.aeval_algHom_apply A.val (⟨g, hg⟩ : A) p]
    exact (Polynomial.aeval (⟨g, hg⟩ : A) p).property
  refine ⟨pg, hpg, lt_of_le_of_lt ((dist_le (half_pos hε).le).mpr fun x ↦ ?_) (half_lt_self hε)⟩
  let evx : (E →ᵇ ℝ) →ₐ[ℝ] ℝ :=
    { toFun := fun f ↦ f x, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl,
      commutes' := fun r ↦ by
        change algebraMap ℝ (E →ᵇ ℝ) r x = r; rw [Algebra.algebraMap_eq_smul_one]; simp }
  have hevx : pg x = p.eval (g x) := (Polynomial.aeval_algHom_apply evx g p).symm
  have hgx : g x ∈ Icc (-‖g‖) ‖g‖ :=
    mem_Icc.mpr <| abs_le.mp <| Real.norm_eq_abs (g x) ▸ norm_coe_le_norm g x
  change dist (ψ (g x)) (pg x) ≤ ε / 2
  rw [hevx, Real.dist_eq, abs_sub_comm]; exact (hp (g x) hgx).le

private lemma exists_bump_mem_topologicalClosure {E : Type*} [PseudoMetricSpace E]
    {ℱ : Set (E →ᵇ ℝ)} (hsep : IsStronglySeparating ℱ) (hmul : ∀ f ∈ ℱ, ∀ g ∈ ℱ, f * g ∈ ℱ)
    {G : Set E} (hG : IsOpen G) {x : E} (hx : x ∈ G) :
    ∃ (U : Set E) (h : E →ᵇ ℝ),
      IsOpen U ∧ x ∈ U ∧ U ⊆ G ∧ h ∈ (spanInsertSubalgebra hmul).topologicalClosure ∧
        (∀ y, 0 ≤ h y) ∧ (∀ y, h y ≤ 1) ∧ (∀ y ∈ U, h y = 1) ∧ (∀ y ∉ G, h y = 0) := by
  let A := spanInsertSubalgebra hmul
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hG x hx
  obtain ⟨S, hS, δ, hδ, hS_sep⟩ := hsep x hε
  let q : E →ᵇ ℝ := ∑ f ∈ S, (f - BoundedContinuousFunction.const E (f x)) ^ 2
  have hqA : q ∈ A := sum_mem fun f hfS ↦ pow_mem (sub_mem (subset_spanInsertSubalgebra hmul
    (hS hfS)) (by convert A.algebraMap_mem (f x); ext; rw [Algebra.algebraMap_eq_smul_one]; simp)) 2
  have hq_out : ∀ y ∉ Metric.ball x ε, δ ^ 2 ≤ q y := fun y hy ↦ by
    obtain ⟨f₀, hf₀S, hf₀⟩ := hS_sep y hy
    have hsq : δ ^ 2 ≤ (f₀ y - f₀ x) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hδ.le hf₀ 2
    linarith [Finset.single_le_sum (fun f _ ↦ sq_nonneg (f y - f x)) hf₀S,
      show q y = ∑ f ∈ S, (f y - f x) ^ 2 by simp [q]]
  let U : Set E := {y : E | q y < δ ^ 2 / 2}
  have hxU : x ∈ U := by change q x < δ ^ 2 / 2; simp [q, sq_pos_of_pos hδ]
  have hUG : U ⊆ G := fun y hy ↦ hball <| by
    by_contra hy_b; linarith [hq_out y hy_b, show q y < δ ^ 2 / 2 from hy, sq_pos_of_pos hδ]
  let ψ : ℝ →ᵇ ℝ := ofNormedAddCommGroup (fun t ↦ max 0 (min 1 (2 - 2 * t / δ ^ 2)))
    (by fun_prop) 1 fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
      exact max_le zero_le_one (min_le_left 1 _)
  refine ⟨U, ψ.compContinuous q.toContinuousMap, isOpen_lt q.continuous continuous_const, hxU, hUG,
    compContinuous_mem_topologicalClosure hqA ψ, fun _ ↦ le_max_left 0 _,
    fun _ ↦ max_le zero_le_one (min_le_left 1 _), fun y hy ↦ ?_, fun y hyG ↦ ?_⟩
  · change max 0 (min 1 (2 - 2 * q y / δ ^ 2)) = 1
    have hle1 : 2 * q y / δ ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos hδ)).mpr (by linarith [show q y < δ ^ 2 / 2 from hy])
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · change max 0 (min 1 (2 - 2 * q y / δ ^ 2)) = 0
    have hge2 : 2 ≤ 2 * q y / δ ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hδ)).mpr (by linarith [hq_out y (mt (hball ·) hyG)])
    have hle0 : 2 - 2 * q y / δ ^ 2 ≤ 0 := by linarith
    rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]

/-- On a separable pseudometric Borel space `E`, if `ℱ : Set (E →ᵇ ℝ)` strongly separates points
and is closed under pointwise multiplication (without requiring `1 ∈ ℱ` or completeness of `E`),
then convergence of integrals over `ℱ` along any countably generated filter `L` implies weak
convergence `μs i → μ` in `ProbabilityMeasure E`. -/
theorem tendsto_of_isStronglySeparating {E ι : Type*} [PseudoMetricSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] {L : Filter ι} [L.IsCountablyGenerated]
    {ℱ : Set (E →ᵇ ℝ)} (hsep : IsStronglySeparating ℱ) (hmul : ∀ f ∈ ℱ, ∀ g ∈ ℱ, f * g ∈ ℱ)
    {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (hint : ∀ f ∈ ℱ,
      Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure E)) L (𝓝 (∫ x, f x ∂(μ : Measure E)))) :
    Tendsto μs L (𝓝 μ) := by
  rcases L.eq_or_neBot with rfl | hL
  · simp
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  refine MeasureTheory.tendsto_of_forall_isOpen_le_liminf fun G hG ↦
    le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  choose U h hU_open hxU hUG hh_mem hh_nn hh_le hh_one hh_zero using
    fun x : G ↦ exists_bump_mem_topologicalClosure hsep hmul hG x.property
  obtain ⟨T₀, hT₀_count, hT₀_eq⟩ := isOpen_iUnion_countable U hU_open
  have hG_eq : G = ⋃ x ∈ T₀, U x := hT₀_eq ▸
    Subset.antisymm (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hxU ⟨y, hy⟩⟩) (iUnion_subset hUG)
  have hT₀_ne : T₀.Nonempty := by
    by_contra h_emp; rw [not_nonempty_iff_eq_empty] at h_emp; subst h_emp
    simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty] at hG_eq; subst hG_eq; simp at hr
  obtain ⟨seq, rfl⟩ := hT₀_count.exists_eq_range hT₀_ne
  have hacc : Tendsto (fun n ↦ μ (Set.accumulate (fun k ↦ U (seq k)) n)) atTop (𝓝 (μ G)) := by
    refine (ENNReal.tendsto_toNNReal (measure_ne_top (μ : Measure E) G)).comp ?_
    rw [show G = ⋃ n : ℕ, U (seq n) by simpa only [biUnion_range] using hG_eq]
    exact MeasureTheory.tendsto_measure_iUnion_accumulate
  obtain ⟨N, hN⟩ := ((tendsto_order.mp hacc).1 r hr).exists
  let W : Set E := ⋃ k ∈ Finset.range (N + 1), U (seq k)
  rw [show Set.accumulate (fun k ↦ U (seq k)) N = W by ext; simp [W, Set.accumulate]] at hN
  have hW_meas : MeasurableSet W :=
    Finset.measurableSet_biUnion _ fun k _ ↦ (hU_open (seq k)).measurableSet
  let H : E →ᵇ ℝ := 1 - ∏ k ∈ Finset.range (N + 1), (1 - h (seq k))
  have hH_mem : H ∈ (spanInsertSubalgebra hmul).topologicalClosure :=
    sub_mem (one_mem _) (prod_mem fun k _ ↦ sub_mem (one_mem _) (hh_mem (seq k)))
  have hH_eval : ∀ y, H y = 1 - ∏ k ∈ Finset.range (N + 1), (1 - h (seq k) y) := fun y ↦ by
    change 1 - (∏ k ∈ Finset.range (N + 1), (1 - h (seq k))) y = _
    rw [FunLike.coe_prod, Finset.prod_apply]; rfl
  have hH_nn : ∀ y, 0 ≤ H y := fun y ↦ hH_eval y ▸ sub_nonneg.mpr
    (Finset.prod_le_one₀ (fun k _ ↦ sub_nonneg.mpr (hh_le (seq k) y))
      fun k _ ↦ sub_le_self 1 (hh_nn (seq k) y))
  have hH_le : ∀ y, H y ≤ 1 := fun y ↦ hH_eval y ▸
    sub_le_self 1 (Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (hh_le (seq k) y))
  have hr_lt_int : (r : ℝ) < ∫ y, H y ∂(μ : Measure E) := by
    refine lt_of_lt_of_le (NNReal.coe_lt_coe.mpr hN) ?_
    rw [← measureReal_eq_coe_coeFn, ← integral_indicator_one hW_meas]
    refine integral_mono ((integrable_indicator_iff hW_meas).mpr (integrable_const _).integrableOn)
      (H.integrable _) fun y ↦ ?_
    by_cases hyW : y ∈ W
    · obtain ⟨k₀, hk₀, hyk₀⟩ := mem_iUnion₂.mp hyW
      have hz := Finset.prod_eq_zero (f := fun k ↦ 1 - (h (seq k)) y) hk₀
        (by rw [hh_one (seq k₀) y hyk₀, sub_self])
      simp [hyW, hH_eval y, hz]
    · simp [hyW, hH_nn y]
  have hH_int_le : ∀ i, ∫ y, H y ∂(μs i : Measure E) ≤ (μs i G : ℝ) := fun i ↦ by
    rw [← measureReal_eq_coe_coeFn, ← integral_indicator_one hG.measurableSet]
    refine integral_mono (H.integrable _)
      ((integrable_indicator_iff hG.measurableSet).mpr (integrable_const _).integrableOn) fun y ↦ ?_
    by_cases hyG : y ∈ G
    · simp [hyG, hH_le y]
    · have h1 := Finset.prod_eq_one (s := Finset.range (N + 1)) (f := fun k ↦ 1 - (h (seq k)) y)
        fun k _ ↦ by rw [hh_zero (seq k) y hyG, sub_zero]
      simp [hyG, hH_eval y, h1]
  refine le_liminf_of_le (isBoundedUnder_of ⟨1, fun i ↦ coeFn_univ (μs i) ▸
    ProbabilityMeasure.apply_mono (μs i) (subset_univ G)⟩ |>.isCoboundedUnder_ge) ?_
  filter_upwards [(tendsto_order.mp
    (tendsto_integral_of_mem_topologicalClosure hmul hint hH_mem)).1 (r : ℝ) hr_lt_int] with i hi
  exact (NNReal.coe_lt_coe.mp (lt_of_lt_of_le hi (hH_int_le i))).le

/-- On a separable pseudometric Borel space `E`, any strongly separating family `ℱ : Set (E →ᵇ ℝ)`
closed under pointwise multiplication is convergence-determining. -/
theorem isConvergenceDetermining_of_isStronglySeparating {E : Type*} [PseudoMetricSpace E]
    [SeparableSpace E] [MeasurableSpace E] [BorelSpace E] {ℱ : Set (E →ᵇ ℝ)}
    (hsep : IsStronglySeparating ℱ) (hmul : ∀ f ∈ ℱ, ∀ g ∈ ℱ, f * g ∈ ℱ) :
    IsConvergenceDetermining ℱ :=
  fun _ _ hint ↦ tendsto_of_isStronglySeparating hsep hmul hint

end MainTheorems

section RealWitnesses

/-- `Real.arctan` bundled as a bounded continuous function `ℝ →ᵇ ℝ`. -/
noncomputable def arctanBCF : ℝ →ᵇ ℝ :=
  ofNormedAddCommGroup Real.arctan Real.continuous_arctan (Real.pi / 2) fun x ↦ by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩

theorem arctanBCF_def :
    arctanBCF = ofNormedAddCommGroup Real.arctan Real.continuous_arctan (Real.pi / 2) fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr
        ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩ := by rfl

@[simp, grind =]
theorem arctanBCF_apply (x : ℝ) : arctanBCF x = Real.arctan x := by rfl

/-- The countable non-unital multiplicative family `{arctan^{n + 1} | n : ℕ}` in `ℝ →ᵇ ℝ`. -/
noncomputable def arctanPowFamily : Set (ℝ →ᵇ ℝ) := Set.range fun n : ℕ ↦ arctanBCF ^ (n + 1)

theorem arctanPowFamily_def : arctanPowFamily = Set.range fun n : ℕ ↦ arctanBCF ^ (n + 1) := by
  rfl

@[simp, grind =]
theorem mem_arctanPowFamily_iff {f : ℝ →ᵇ ℝ} :
    f ∈ arctanPowFamily ↔ ∃ n : ℕ, arctanBCF ^ (n + 1) = f := by rfl

/-- The countable non-unital family `arctanPowFamily` strongly separates points of `ℝ`. -/
theorem isStronglySeparating_arctanPowFamily : IsStronglySeparating arctanPowFamily := by
  intro x ε hε
  let δ : ℝ := min (Real.arctan (x + ε) - Real.arctan x) (Real.arctan x - Real.arctan (x - ε))
  have hδ : 0 < δ := lt_min (sub_pos.mpr (Real.arctan_strictMono (by linarith)))
    (sub_pos.mpr (Real.arctan_strictMono (by linarith)))
  refine ⟨{arctanBCF}, Finset.singleton_subset_set_iff.mpr ⟨0, pow_one arctanBCF⟩, δ, hδ,
    fun y hy ↦ ⟨arctanBCF, Finset.mem_singleton_self _, ?_⟩⟩
  simp only [Metric.mem_ball, Real.dist_eq, not_lt] at hy; rw [arctanBCF_apply, arctanBCF_apply]
  rcases le_or_gt x y with hxy | hxy
  · have hmono := Real.arctan_mono (show x + ε ≤ y by linarith [abs_of_nonneg (sub_nonneg.mpr hxy)])
    exact (min_le_left _ _).trans <| (sub_le_sub_right hmono _).trans (le_abs_self _)
  · have hmono := Real.arctan_mono (show y ≤ x - ε by linarith [abs_of_neg (sub_neg.mpr hxy)])
    rw [abs_sub_comm]
    exact (min_le_right _ _).trans <| (sub_le_sub_left hmono _).trans (le_abs_self _)

/-- The countable non-unital family `arctanPowFamily` is convergence-determining on `ℝ`. -/
theorem isConvergenceDetermining_arctanPowFamily :
    IsConvergenceDetermining arctanPowFamily := by
  refine isConvergenceDetermining_of_isStronglySeparating isStronglySeparating_arctanPowFamily ?_
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  have hk : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
  exact ⟨m + n + 1, by dsimp only; rw [hk, pow_add]⟩

private noncomputable def hatBump (x r : ℝ) (hr : 0 < r) : ℝ →ᵇ ℝ :=
  ofNormedAddCommGroup (fun t ↦ max 0 (r - 2 * |t - x|)) (by fun_prop) r fun t ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
    exact max_le hr.le (by linarith [abs_nonneg (t - x)])

private lemma hatBump_mem_limitZero {x y : ℝ} (hx : x ≠ 0) (hxy : x ≠ y) :
    ∃ f : ℝ →ᵇ ℝ, Tendsto (f : ℝ → ℝ) atTop (𝓝 (f 0)) ∧ f x ≠ f y := by
  let r : ℝ := min |x| |y - x|
  have hr : 0 < r := lt_min (abs_pos.mpr hx) (abs_pos.mpr (sub_ne_zero.mpr hxy.symm))
  let f := hatBump x r hr
  have hf0 : f 0 = 0 := by
    change max 0 (r - 2 * |0 - x|) = 0
    rw [zero_sub, abs_neg, max_eq_left (by linarith [min_le_left |x| |y - x|])]
  have hfatTop : Tendsto (f : ℝ → ℝ) atTop (𝓝 (f 0)) := by
    rw [hf0]; refine tendsto_atTop_of_eventually_const (i₀ := |x| + r) fun t ht ↦ ?_
    change max 0 (r - 2 * |t - x|) = 0
    exact max_eq_left (by linarith [le_abs_self (t - x), le_abs_self x])
  have hfx : f x = r := by change max 0 (r - 2 * |x - x|) = r; simp [hr.le]
  have hfy : f y = 0 := by
    change max 0 (r - 2 * |y - x|) = 0; exact max_eq_left (by linarith [min_le_right |x| |y - x|])
  exact ⟨f, hfatTop, by rw [hfx, hfy]; exact hr.ne'⟩

/-- Sharpness of strong separation on `ℝ`: there exists a multiplicatively closed family
`ℱ : Set (ℝ →ᵇ ℝ)` that separates all Borel probability measures on `ℝ`, yet fails to be
convergence-determining (and hence fails to be strongly separating). -/
theorem exists_isSeparating_not_isConvergenceDetermining :
    ∃ ℱ : Set (ℝ →ᵇ ℝ),
      (∀ f ∈ ℱ, ∀ g ∈ ℱ, f * g ∈ ℱ) ∧ IsSeparating ℱ ∧ ¬ IsConvergenceDetermining ℱ := by
  let ℱ : Set (ℝ →ᵇ ℝ) := {f : ℝ →ᵇ ℝ | Tendsto (f : ℝ → ℝ) atTop (𝓝 (f 0))}
  have hmul : ∀ f ∈ ℱ, ∀ g ∈ ℱ, f * g ∈ ℱ := fun _ hf _ hg ↦ hf.mul hg
  have hsep_pts : Set.SeparatesPoints ((fun f : ℝ →ᵇ ℝ ↦ (f : ℝ → ℝ)) '' ℱ) := fun x y hxy ↦ by
    by_cases hx : x = 0
    · subst hx; obtain ⟨f, hfℱ, hfy0⟩ := hatBump_mem_limitZero hxy.symm hxy.symm
      exact ⟨(f : ℝ → ℝ), ⟨f, hfℱ, rfl⟩, hfy0.symm⟩
    · obtain ⟨f, hfℱ, hfxy⟩ := hatBump_mem_limitZero hx hxy
      exact ⟨(f : ℝ → ℝ), ⟨f, hfℱ, rfl⟩, hfxy⟩
  refine ⟨ℱ, hmul, isSeparating_of_separatesPoints hsep_pts hmul, fun hcd ↦ ?_⟩
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨Measure.dirac (n : ℝ), inferInstance⟩
  let μ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac (0 : ℝ), inferInstance⟩
  have hweak : Tendsto μs atTop (𝓝 μ₀) := hcd fun f hf ↦ by
    have hn : ∀ n : ℕ, ∫ x, f x ∂(μs n : Measure ℝ) = f (n : ℝ) :=
      fun n ↦ integral_dirac (f : ℝ → ℝ) (n : ℝ)
    have h0 : ∫ x, f x ∂(μ₀ : Measure ℝ) = f 0 := integral_dirac (f : ℝ → ℝ) 0
    simp_rw [hn, h0]; exact hf.comp tendsto_natCast_atTop_atTop
  have harctan := (tendsto_iff_forall_integral_tendsto.mp hweak) arctanBCF
  have h1 : ∀ n : ℕ, ∫ x, arctanBCF x ∂(μs n : Measure ℝ) = Real.arctan (n : ℝ) :=
    fun n ↦ by simp [μs]
  have h0 : ∫ x, arctanBCF x ∂(μ₀ : Measure ℝ) = 0 := by simp [μ₀]
  simp_rw [h1, h0] at harctan
  have hpos : 0 < Real.arctan 1 := by rw [Real.arctan_one]; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp harctan).2 (Real.arctan 1) hpos)
  have hge := Real.arctan_mono (show (1 : ℝ) ≤ (N + 1 : ℕ) by exact_mod_cast Nat.le_add_left 1 N)
  linarith [hN (N + 1) (Nat.le_succ N)]

end RealWitnesses

end MeasureTheory.ProbabilityMeasure
