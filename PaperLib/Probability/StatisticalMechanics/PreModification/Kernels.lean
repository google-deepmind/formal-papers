module

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import PaperLib.Probability.StatisticalMechanics.PreModification.Defs
public import Mathlib.Probability.Kernel.WithDensity

import PaperLib.Probability.StatisticalMechanics.DobrushinUniqueness

/-!
# Pre-Modification Reference, Gibbs Specification, and Boundary-Conditioned Kernels

Splicing operations (`patchFinset`, `spliceSet`), independent reference kernels
`preModRefKernel`, normalizing partition functions `preModPartition`, pre-modification Gibbs
specification kernels `preModKernel`, and boundary-conditioned specifications
`boundarySpecKernel` on locally finite hypergraphs, together with specification consistency
`preModKernel_bind_eq` and exterior vertex-boundary dependence.

## Main declarations

* `ProbabilityTheory.patchFinset`, `ProbabilityTheory.spliceSet`.
* `ProbabilityTheory.preModRefKernel`, `ProbabilityTheory.preModRefKernel_bind_eq`.
* `ProbabilityTheory.preModPartition`, `ProbabilityTheory.prod_m_le_preModPartition`,
  `ProbabilityTheory.preModPartition_le_prod_M`, `ProbabilityTheory.preModPartition_pos`,
  `ProbabilityTheory.preModPartition_lt_top`,
  `ProbabilityTheory.preModPartition_eq_of_eqOn_vertexBoundary`.
* `ProbabilityTheory.preModKernel`, `ProbabilityTheory.isMarkovKernel_preModKernel`,
  `ProbabilityTheory.isBoundaryOnlyVolKernel_preModKernel`,
  `ProbabilityTheory.preModKernel_apply_eq_of_eqOn_vertexBoundary`,
  `ProbabilityTheory.preModKernel_map_domRestrict_eq_of_eqOn_vertexBoundary`,
  `ProbabilityTheory.inducedSiteKernel_preModKernel_eq_of_eqOn_vertexBoundary`,
  `ProbabilityTheory.integral_preModKernel`, `ProbabilityTheory.preModKernel_bind_eq`.
* `ProbabilityTheory.boundarySpecKernel`,
  `ProbabilityTheory.isBoundaryOnlyVolKernel_boundarySpecKernel`.

## References

* Dorota Kepa-Maksymowicz, Yuri Kozitsky, *Uniqueness of Markov random fields with higher-order
  dependencies*, arXiv:2304.11369 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MeasureTheory Hypergraph

namespace ProbabilityTheory

/-! ### Splicing, reference kernels, partition functions, and specification kernels -/

section SplicingAndKernels

variable {V S : Type*}

/-- Splices a local `↥Λ`-configuration `ξ` into a full background `η : V → S`. -/
@[expose]
noncomputable def patchFinset (Λ : Finset V) (ξ : ↥Λ → S) (η : V → S) : V → S :=
  fun k ↦ @dite S (k ∈ Λ) (Classical.propDecidable (k ∈ Λ)) (fun hk ↦ ξ ⟨k, hk⟩) (fun _ ↦ η k)

/-- Definitional unfolding of `patchFinset`. -/
lemma patchFinset_def (Λ : Finset V) (ξ : ↥Λ → S) (η : V → S) :
    patchFinset Λ ξ η =
      fun k ↦ @dite S (k ∈ Λ) (Classical.propDecidable (k ∈ Λ))
        (fun hk ↦ ξ ⟨k, hk⟩) (fun _ ↦ η k) := rfl

/-- Evaluation of `patchFinset Λ ξ η` on `k ∈ Λ`. -/
@[simp, grind =]
theorem patchFinset_of_mem {Λ : Finset V} (ξ : ↥Λ → S) (η : V → S) {k : V} (hk : k ∈ Λ) :
    patchFinset Λ ξ η k = ξ ⟨k, hk⟩ := dite_eq_left hk

/-- Evaluation of `patchFinset Λ ξ η` on `k ∉ Λ`. -/
@[simp, grind =]
theorem patchFinset_of_notMem {Λ : Finset V} (ξ : ↥Λ → S) (η : V → S) {k : V} (hk : k ∉ Λ) :
    patchFinset Λ ξ η k = η k := dite_eq_right hk

/-- On the empty finset, `patchFinset` returns `η`. -/
@[simp, grind =]
theorem patchFinset_empty (ξ : ↥(∅ : Finset V) → S) (η : V → S) :
    patchFinset ∅ ξ η = η := by ext k; exact patchFinset_of_notMem ξ η (Finset.notMem_empty k)

/-- `patchFinset Λ (fun k ↦ σ k.1) η` agrees with `spliceConfig Λ σ η`. -/
theorem patchFinset_eq_spliceConfig (Λ : Finset V) (σ η : V → S) :
    patchFinset Λ (fun k : ↥Λ ↦ σ k.val) η = spliceConfig Λ σ η := by
  ext k; by_cases hk : k ∈ Λ <;> simp [hk]

/-- `spliceConfig Λ (patchFinset Λ ξ η) η` simplifies to `patchFinset Λ ξ η`. -/
@[simp]
theorem spliceConfig_patchFinset (Λ : Finset V) (ξ : ↥Λ → S) (η : V → S) :
    spliceConfig Λ (patchFinset Λ ξ η) η = patchFinset Λ ξ η := by
  ext k; by_cases hk : k ∈ Λ <;> simp [hk]

/-- Joint measurability of `patchFinset Λ`. -/
theorem measurable_uncurry_patchFinset [MeasurableSpace S] (Λ : Finset V) :
    Measurable (fun p : (↥Λ → S) × (V → S) ↦ patchFinset Λ p.1 p.2) := by
  rw [measurable_pi_iff]
  intro k; by_cases hk : k ∈ Λ
  · simp_rw [patchFinset_of_mem _ _ hk]
    exact (measurable_pi_apply (⟨k, hk⟩ : ↥Λ)).comp measurable_fst
  · simp_rw [patchFinset_of_notMem _ _ hk]
    exact (measurable_pi_apply k).comp measurable_snd

/-- Measurability of `patchFinset Λ · η` in the interior configuration. -/
@[fun_prop]
theorem measurable_patchFinset_left [MeasurableSpace S] (Λ : Finset V) (η : V → S) :
    Measurable (fun ξ : ↥Λ → S ↦ patchFinset Λ ξ η) :=
  (measurable_uncurry_patchFinset Λ).comp (measurable_id.prodMk measurable_const)

/-- Measurability of `patchFinset Λ ξ ·` in the exterior configuration. -/
@[fun_prop]
theorem measurable_patchFinset_right [MeasurableSpace S] (Λ : Finset V) (ξ : ↥Λ → S) :
    Measurable (patchFinset Λ ξ) :=
  (measurable_uncurry_patchFinset Λ).comp (measurable_const.prodMk measurable_id)

/-- Splices `σΔ : ↥Δ → S` on `Δ : Set V` with a fixed exterior configuration `ω : V → S`. -/
@[expose]
noncomputable def spliceSet (Δ : Set V) (σΔ : ↥Δ → S) (ω : V → S) : V → S :=
  fun k ↦ @dite S (k ∈ Δ) (Classical.propDecidable (k ∈ Δ)) (fun hk ↦ σΔ ⟨k, hk⟩) (fun _ ↦ ω k)

/-- Definitional unfolding of `spliceSet`. -/
lemma spliceSet_def (Δ : Set V) (σΔ : ↥Δ → S) (ω : V → S) :
    spliceSet Δ σΔ ω =
      fun k ↦ @dite S (k ∈ Δ) (Classical.propDecidable (k ∈ Δ))
        (fun hk ↦ σΔ ⟨k, hk⟩) (fun _ ↦ ω k) := rfl

/-- Evaluation of `spliceSet Δ σΔ ω` on `k ∈ Δ`. -/
@[simp, grind =]
theorem spliceSet_of_mem {Δ : Set V} (σΔ : ↥Δ → S) (ω : V → S) {k : V} (hk : k ∈ Δ) :
    spliceSet Δ σΔ ω k = σΔ ⟨k, hk⟩ := dite_eq_left hk

/-- Evaluation of `spliceSet Δ σΔ ω` on `k ∉ Δ`. -/
@[simp, grind =]
theorem spliceSet_of_notMem {Δ : Set V} (σΔ : ↥Δ → S) (ω : V → S) {k : V} (hk : k ∉ Δ) :
    spliceSet Δ σΔ ω k = ω k := dite_eq_right hk

/-- Restricting `spliceSet Δ σΔ ω` back to `Δ` recovers `σΔ`. -/
@[simp, grind =]
theorem spliceSet_restrict (Δ : Set V) (σΔ : ↥Δ → S) (ω : V → S) :
    Δ.domRestrict (spliceSet Δ σΔ ω) = σΔ := by ext d; exact spliceSet_of_mem σΔ ω d.property

/-- Joint measurability of `spliceSet Δ`. -/
theorem measurable_uncurry_spliceSet [MeasurableSpace S] (Δ : Set V) :
    Measurable (fun p : (↥Δ → S) × (V → S) ↦ spliceSet Δ p.1 p.2) := by
  rw [measurable_pi_iff]
  intro k; by_cases hk : k ∈ Δ
  · simp_rw [spliceSet_of_mem _ _ hk]
    exact (measurable_pi_apply (⟨k, hk⟩ : ↥Δ)).comp measurable_fst
  · simp_rw [spliceSet_of_notMem _ _ hk]
    exact (measurable_pi_apply k).comp measurable_snd

/-- Measurability of `spliceSet Δ · ω` in the `Δ`-configuration. -/
@[fun_prop]
theorem measurable_spliceSet_left [MeasurableSpace S] (Δ : Set V) (ω : V → S) :
    Measurable (fun σΔ : ↥Δ → S ↦ spliceSet Δ σΔ ω) :=
  (measurable_uncurry_spliceSet Δ).comp (measurable_id.prodMk measurable_const)

/-- Measurability of `spliceSet Δ σΔ ·` in the exterior configuration. -/
@[fun_prop]
theorem measurable_spliceSet_right [MeasurableSpace S] (Δ : Set V) (σΔ : ↥Δ → S) :
    Measurable (spliceSet Δ σΔ) :=
  (measurable_uncurry_spliceSet Δ).comp (measurable_const.prodMk measurable_id)

variable [MeasurableSpace S]

/-- Independent reference kernel `χ_Λ(· | η) = (χ^Λ × δ_{η_{Λᶜ}})`. -/
@[expose]
noncomputable def preModRefKernel (χ : Measure S) [IsProbabilityMeasure χ] (Λ : Finset V) :
    Kernel (V → S) (V → S) where
  toFun η := (Measure.pi fun _ : ↥Λ ↦ χ).map (fun ξ ↦ patchFinset Λ ξ η)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have hpre : ∀ η, (Measure.pi fun _ : ↥Λ ↦ χ).map (fun ξ ↦ patchFinset Λ ξ η) A =
        (Measure.pi fun _ : ↥Λ ↦ χ)
          (Prod.mk η ⁻¹' {p : (V → S) × (↥Λ → S) | patchFinset Λ p.2 p.1 ∈ A}) := fun η ↦ by
      rw [Measure.map_apply (measurable_patchFinset_left Λ η) hA]; rfl
    simp_rw [hpre]
    exact measurable_measure_prodMk_left
      (hA.preimage ((measurable_uncurry_patchFinset Λ).comp measurable_swap))

/-- Pointwise measure formula for `preModRefKernel`. -/
theorem preModRefKernel_apply (χ : Measure S) [IsProbabilityMeasure χ] (Λ : Finset V)
    (η : V → S) :
    preModRefKernel (V := V) χ Λ η =
      (Measure.pi fun _ : ↥Λ ↦ χ).map (fun ξ ↦ patchFinset Λ ξ η) := rfl

/-- `preModRefKernel χ Λ` is a Markov kernel. -/
instance instIsMarkovKernelPreModRefKernel (χ : Measure S) [IsProbabilityMeasure χ]
    (Λ : Finset V) : IsMarkovKernel (preModRefKernel (V := V) χ Λ) :=
  ⟨fun η ↦ by rw [preModRefKernel_apply]; infer_instance⟩

/-- `lintegral` against `preModRefKernel χ Λ η`. -/
theorem lintegral_preModRefKernel (χ : Measure S) [IsProbabilityMeasure χ] (Λ : Finset V)
    (η : V → S) {f : (V → S) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ σ, f σ ∂(preModRefKernel χ Λ η) =
      ∫⁻ ξ : ↥Λ → S, f (patchFinset Λ ξ η) ∂(Measure.pi fun _ : ↥Λ ↦ χ) :=
  lintegral_map hf (measurable_patchFinset_left Λ η)

/-- Bochner `integral` against `preModRefKernel χ Λ η`. -/
theorem integral_preModRefKernel (χ : Measure S) [IsProbabilityMeasure χ] (Λ : Finset V)
    (η : V → S) {f : (V → S) → ℝ} (hf : Measurable f) :
    ∫ σ, f σ ∂(preModRefKernel χ Λ η) =
      ∫ ξ : ↥Λ → S, f (patchFinset Λ ξ η) ∂(Measure.pi fun _ : ↥Λ ↦ χ) :=
  integral_map (measurable_patchFinset_left Λ η).aemeasurable hf.aestronglyMeasurable

/-- `preModRefKernel χ` is boundary-only. -/
theorem isBoundaryOnlyVolKernel_preModRefKernel (χ : Measure S) [IsProbabilityMeasure χ] :
    IsBoundaryOnlyVolKernel (preModRefKernel (V := V) χ) := by
  rw [isBoundaryOnlyVolKernel_iff]
  intro Λ η ζ heq
  have hpatch : ∀ ξ : ↥Λ → S, patchFinset Λ ξ η = patchFinset Λ ξ ζ := fun ξ ↦ by
    ext k; by_cases hk : k ∈ Λ <;> simp [hk, fun h ↦ heq k h]
  simp_rw [preModRefKernel_apply, hpatch]

/-- Splicing `η` outside `Λ` does not alter `lintegral` against `preModRefKernel χ Λ η`. -/
theorem lintegral_spliceConfig_preModRefKernel (χ : Measure S) [IsProbabilityMeasure χ]
    (Λ : Finset V) (η : V → S) {f : (V → S) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ σ, f (spliceConfig Λ σ η) ∂(preModRefKernel χ Λ η) =
      ∫⁻ σ, f σ ∂(preModRefKernel χ Λ η) := by
  have hm : Measurable (fun σ : V → S ↦ spliceConfig Λ σ η) :=
    (measurable_uncurry_spliceConfig Λ).comp (measurable_id.prodMk measurable_const)
  rw [show (fun σ ↦ f (spliceConfig Λ σ η)) = f ∘ fun σ ↦ spliceConfig Λ σ η from rfl,
    lintegral_preModRefKernel χ Λ η (hf.comp hm), lintegral_preModRefKernel χ Λ η hf]
  simp_rw [Function.comp_apply, spliceConfig_patchFinset]

/-- Consistency of `preModRefKernel`: for `Λ₁ ⊆ Λ₂`,
`(preModRefKernel χ Λ₂ η).bind (preModRefKernel χ Λ₁) = preModRefKernel χ Λ₂ η`. -/
theorem preModRefKernel_bind_eq (χ : Measure S) [IsProbabilityMeasure χ]
    {Λ₁ Λ₂ : Finset V} (hΛ : Λ₁ ⊆ Λ₂) (η : V → S) :
    (preModRefKernel (V := V) χ Λ₂ η).bind (preModRefKernel (V := V) χ Λ₁) =
      preModRefKernel (V := V) χ Λ₂ η := by
  let π₁ : Measure (↥Λ₁ → S) := Measure.pi fun _ ↦ χ
  let π₂ : Measure (↥Λ₂ → S) := Measure.pi fun _ ↦ χ
  let merge : (↥Λ₂ → S) × (↥Λ₁ → S) → (↥Λ₂ → S) := fun p k ↦
    @dite S (k.val ∈ Λ₁) (Classical.propDecidable _) (fun hk ↦ p.2 ⟨k.val, hk⟩) (fun _ ↦ p.1 k)
  have hmerge_m : Measurable merge := by
    rw [measurable_pi_iff]; intro k; by_cases hk : k.val ∈ Λ₁
    · simp_rw [merge, dite_eq_left hk]
      exact (measurable_pi_apply (⟨k.val, hk⟩ : ↥Λ₁)).comp measurable_snd
    · simp_rw [merge, dite_eq_right hk]; exact (measurable_pi_apply k).comp measurable_fst
  have hmap_pi : (π₂.prod π₁).map merge = π₂ := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    classical
    let t₂ : ↥Λ₂ → Set S := fun k ↦ if k.val ∈ Λ₁ then Set.univ else s k
    let t₁ : ↥Λ₁ → Set S := fun j ↦ s ⟨j.val, hΛ j.property⟩
    have hpre : merge ⁻¹' (Set.univ.pi s) = (Set.univ.pi t₂) ×ˢ (Set.univ.pi t₁) := by
      ext ⟨ξ₂, ξ₁⟩; simp only [mem_preimage, mem_univ_pi, mem_prod, merge, t₂, t₁]
      refine ⟨fun h ↦ ⟨fun k ↦ ?_, fun j ↦ ?_⟩, fun ⟨h2, h1⟩ k ↦ ?_⟩
      · by_cases hk : k.val ∈ Λ₁ <;> [simp [hk]; simpa [hk] using h k]
      · simpa [j.property] using h ⟨j.val, hΛ j.property⟩
      · by_cases hk : k.val ∈ Λ₁ <;> [simpa [hk] using h1 ⟨k.val, hk⟩; simpa [hk] using h2 k]
    rw [Measure.map_apply hmerge_m (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod,
      Measure.pi_pi, Measure.pi_pi]
    have hp2 : ∏ k : ↥Λ₂, χ (t₂ k) =
        ∏ k ∈ Finset.univ.filter (fun k : ↥Λ₂ ↦ k.val ∉ Λ₁), χ (s k) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : ↥Λ₂ ↦ k.val ∉ Λ₁)]
      have h1 : ∏ k ∈ Finset.univ.filter (fun k : ↥Λ₂ ↦ ¬k.val ∉ Λ₁), χ (t₂ k) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by simp [t₂, not_not.mp (Finset.mem_filter.mp hk).2]
      rw [h1, mul_one]
      exact Finset.prod_congr rfl fun k hk ↦ by simp [t₂, (Finset.mem_filter.mp hk).2]
    have hp1 : ∏ j : ↥Λ₁, χ (t₁ j) =
        ∏ k ∈ Finset.univ.filter (fun k : ↥Λ₂ ↦ k.val ∈ Λ₁), χ (s k) :=
      Finset.prod_bij (fun j _ ↦ ⟨j.val, hΛ j.property⟩)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩)
        (fun _ _ _ _ heq ↦ Subtype.ext (congrArg (Subtype.val : ↥Λ₂ → V) heq))
        (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hp2, hp1, mul_comm]
    simpa [not_not] using Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun k : ↥Λ₂ ↦ k.val ∈ Λ₁) (fun k ↦ χ (s k))
  have hpatch : ∀ (ξ₂ : ↥Λ₂ → S) (ξ₁ : ↥Λ₁ → S),
      patchFinset Λ₁ ξ₁ (patchFinset Λ₂ ξ₂ η) = patchFinset Λ₂ (merge (ξ₂, ξ₁)) η := by
    intro ξ₂ ξ₁; ext k
    by_cases hk1 : k ∈ Λ₁
    · simp [hk1, hΛ hk1, merge]
    · by_cases hk2 : k ∈ Λ₂ <;> simp [hk1, hk2, merge]
  ext A hA
  rw [Measure.bind_apply hA (preModRefKernel χ Λ₁).measurable.aemeasurable,
    lintegral_preModRefKernel χ Λ₂ η ((preModRefKernel χ Λ₁).measurable_coe hA),
    preModRefKernel_apply, Measure.map_apply (measurable_patchFinset_left Λ₂ η) hA]
  have hinner : ∀ ξ₂ : ↥Λ₂ → S, preModRefKernel χ Λ₁ (patchFinset Λ₂ ξ₂ η) A =
      ∫⁻ ξ₁ : ↥Λ₁ → S, A.indicator 1 (patchFinset Λ₂ (merge (ξ₂, ξ₁)) η) ∂π₁ := fun ξ₂ ↦ by
    rw [preModRefKernel_apply, Measure.map_apply (measurable_patchFinset_left Λ₁ _) hA,
      ← lintegral_indicator_one (measurable_patchFinset_left Λ₁ _ hA)]
    refine lintegral_congr fun ξ₁ ↦ ?_
    rw [← hpatch ξ₂ ξ₁]
    by_cases hmem : patchFinset Λ₁ ξ₁ (patchFinset Λ₂ ξ₂ η) ∈ A <;> simp [hmem]
  simp_rw [hinner]
  have hm_ind : Measurable fun p : (↥Λ₂ → S) × (↥Λ₁ → S) ↦
      A.indicator (1 : (V → S) → ℝ≥0∞) (patchFinset Λ₂ (merge p) η) :=
    (measurable_one.indicator hA).comp ((measurable_patchFinset_left Λ₂ η).comp hmerge_m)
  rw [← lintegral_prod _ hm_ind.aemeasurable]
  change ∫⁻ p, (A.indicator (1 : (V → S) → ℝ≥0∞) ∘ fun ξ ↦ patchFinset Λ₂ ξ η) (merge p)
    ∂(π₂.prod π₁) = π₂ ((fun ξ ↦ patchFinset Λ₂ ξ η) ⁻¹' A)
  rw [← lintegral_map ((measurable_one.indicator hA).comp (measurable_patchFinset_left Λ₂ η))
    hmerge_m, hmap_pi, ← lintegral_indicator_one (measurable_patchFinset_left Λ₂ η hA)]
  refine lintegral_congr fun ξ ↦ ?_
  by_cases hmem : patchFinset Λ₂ ξ η ∈ A <;> simp [hmem]

/-- Pre-modification partition function `Z_Λ(η) = ∫ h_Λ(ξ_Λ × η_{Λᶜ}) dχ^Λ`. -/
@[expose]
noncomputable def preModPartition (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (h : ↥E(H) → (V → S) → ℝ≥0) (χ : Measure S) (Λ : Finset V) (η : V → S) : ℝ≥0∞ :=
  ∫⁻ ξ : ↥Λ → S, (preModProdWeight H hH h Λ (patchFinset Λ ξ η) : ℝ≥0∞)
    ∂(Measure.pi fun _ : ↥Λ ↦ χ)

/-- Definitional unfolding of `preModPartition`. -/
lemma preModPartition_def (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (h : ↥E(H) → (V → S) → ℝ≥0) (χ : Measure S) (Λ : Finset V) (η : V → S) :
    preModPartition H hH h χ Λ η =
      ∫⁻ ξ : ↥Λ → S, (preModProdWeight H hH h Λ (patchFinset Λ ξ η) : ℝ≥0∞)
        ∂(Measure.pi fun _ : ↥Λ ↦ χ) := rfl

/-- `preModPartition` as a `lintegral` against `preModRefKernel`. -/
theorem preModPartition_eq_lintegral_preModRefKernel {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [IsProbabilityMeasure χ] (Λ : Finset V) (η : V → S) :
    preModPartition H hH h χ Λ η =
      ∫⁻ σ, (preModProdWeight H hH h Λ σ : ℝ≥0∞) ∂(preModRefKernel χ Λ η) :=
  (lintegral_preModRefKernel χ Λ η
    (measurable_coe_nnreal_ennreal.comp (measurable_preModProdWeight hH hw Λ))).symm

/-- `preModPartition H hH h χ Λ` is measurable in `η`. -/
theorem measurable_preModPartition {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [SigmaFinite χ] (Λ : Finset V) :
    Measurable (preModPartition H hH h χ Λ) := by
  change Measurable fun η ↦ ∫⁻ ξ : ↥Λ → S,
    (preModProdWeight H hH h Λ (patchFinset Λ ξ η) : ℝ≥0∞) ∂(Measure.pi fun _ : ↥Λ ↦ χ)
  exact Measurable.lintegral_prod_left
    ((measurable_coe_nnreal_ennreal.comp (measurable_preModProdWeight hH hw Λ)).comp
      (measurable_uncurry_patchFinset Λ))

/-- Uniform lower product bound on `preModPartition` under `IsPreModWeights`. -/
theorem prod_m_le_preModPartition {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [IsProbabilityMeasure χ] (Λ : Finset V) (η : V → S) :
    ((∏ e ∈ H.edgesTouchingFinset hH Λ, m e : ℝ≥0) : ℝ≥0∞) ≤
      preModPartition H hH h χ Λ η := by
  calc ((∏ e ∈ H.edgesTouchingFinset hH Λ, m e : ℝ≥0) : ℝ≥0∞)
      = ∫⁻ _ : ↥Λ → S, ((∏ e ∈ H.edgesTouchingFinset hH Λ, m e : ℝ≥0) : ℝ≥0∞)
          ∂(Measure.pi fun _ : ↥Λ ↦ χ) := by
          rw [lintegral_const, measure_univ, mul_one]
    _ ≤ preModPartition H hH h χ Λ η :=
          lintegral_mono fun _ ↦ ENNReal.coe_le_coe.mpr (prod_m_le_preModProdWeight hH hw Λ _)

/-- Uniform upper product bound on `preModPartition` under `IsPreModWeights`. -/
theorem preModPartition_le_prod_M {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [IsProbabilityMeasure χ] (Λ : Finset V) (η : V → S) :
    preModPartition H hH h χ Λ η ≤
      ((∏ e ∈ H.edgesTouchingFinset hH Λ, M e : ℝ≥0) : ℝ≥0∞) := by
  calc preModPartition H hH h χ Λ η
      ≤ ∫⁻ _ : ↥Λ → S, ((∏ e ∈ H.edgesTouchingFinset hH Λ, M e : ℝ≥0) : ℝ≥0∞)
          ∂(Measure.pi fun _ : ↥Λ ↦ χ) :=
          lintegral_mono fun _ ↦ ENNReal.coe_le_coe.mpr (preModProdWeight_le_prod_M hH hw Λ _)
    _ = ((∏ e ∈ H.edgesTouchingFinset hH Λ, M e : ℝ≥0) : ℝ≥0∞) := by
          rw [lintegral_const, measure_univ, mul_one]

/-- Strict positivity `0 < preModPartition H hH h χ Λ η` under `IsPreModWeights`. -/
theorem preModPartition_pos {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [IsProbabilityMeasure χ] (Λ : Finset V) (η : V → S) :
    0 < preModPartition H hH h χ Λ η := by
  refine lt_of_lt_of_le ?_ (prod_m_le_preModPartition hH hw χ Λ η)
  exact ENNReal.coe_pos.mpr (Finset.prod_pos fun e _ ↦ hw.m_pos e)

/-- Finiteness `preModPartition H hH h χ Λ η < ⊤` under `IsPreModWeights`. -/
theorem preModPartition_lt_top {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [IsProbabilityMeasure χ] (Λ : Finset V) (η : V → S) :
    preModPartition H hH h χ Λ η < ⊤ :=
  lt_of_le_of_lt (preModPartition_le_prod_M hH hw χ Λ η) ENNReal.coe_lt_top

/-- `preModPartition` depends only on `η` outside `Λ`. -/
theorem preModPartition_eq_of_eqOn_outside (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (h : ↥E(H) → (V → S) → ℝ≥0) (χ : Measure S) (Λ : Finset V)
    {η ζ : V → S} (heq : ∀ k ∉ Λ, η k = ζ k) :
    preModPartition H hH h χ Λ η = preModPartition H hH h χ Λ ζ := by
  have hp : ∀ ξ : ↥Λ → S, patchFinset Λ ξ η = patchFinset Λ ξ ζ := fun ξ ↦ by
    ext k; by_cases hk : k ∈ Λ <;> simp [hk, fun h ↦ heq k h]
  simp_rw [preModPartition_def, hp]

/-- Under `IsPreModWeights`, `preModPartition ... Λ η` depends only on `η` on
`H.vertexBoundary Λ`. -/
theorem preModPartition_eq_of_eqOn_vertexBoundary {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) (Λ : Finset V) {η ζ : V → S}
    (heq : ∀ k ∈ H.vertexBoundary (Λ : Set V), η k = ζ k) :
    preModPartition H hH h χ Λ η = preModPartition H hH h χ Λ ζ :=
  lintegral_congr fun _ ↦ congrArg ((↑) : ℝ≥0 → ℝ≥0∞) <|
    preModProdWeight_eq_of_eqOn hH hw fun v hv ↦ by
      rcases hv with hvΛ | hvB
      · simp [Finset.mem_coe.mp hvΛ]
      · have hnv : v ∉ Λ := H.vertexBoundary_subset_compl _ hvB
        rw [patchFinset_of_notMem _ _ hnv, patchFinset_of_notMem _ _ hnv, heq v hvB]

/-- Pre-modification specification kernel `γ_Λ(· | η) = (h_Λ / Z_Λ(η)) · χ_Λ(· | η)`.
Returns `0` if the density is not jointly measurable. -/
@[expose]
noncomputable def preModKernel (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (h : ↥E(H) → (V → S) → ℝ≥0) (χ : Measure S) [IsProbabilityMeasure χ] (Λ : Finset V) :
    Kernel (V → S) (V → S) :=
  Kernel.withDensity (preModRefKernel χ Λ)
    (fun η σ ↦ (preModProdWeight H hH h Λ σ : ℝ≥0∞) / preModPartition H hH h χ Λ η)

private lemma measurable_uncurry_preModDensity {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [IsProbabilityMeasure χ] (Λ : Finset V) :
    Measurable (Function.uncurry
      fun η σ ↦ (preModProdWeight H hH h Λ σ : ℝ≥0∞) / preModPartition H hH h χ Λ η) :=
  ((measurable_coe_nnreal_ennreal.comp (measurable_preModProdWeight hH hw Λ)).comp
    measurable_snd).div ((measurable_preModPartition hH hw χ Λ).comp measurable_fst)

/-- Pointwise density formula for `preModKernel` under `IsPreModWeights`. -/
theorem preModKernel_apply {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [IsProbabilityMeasure χ] (Λ : Finset V) (η : V → S) :
    preModKernel H hH h χ Λ η =
      (preModRefKernel χ Λ η).withDensity
        (fun σ ↦ (preModProdWeight H hH h Λ σ : ℝ≥0∞) / preModPartition H hH h χ Λ η) :=
  Kernel.withDensity_apply _ (measurable_uncurry_preModDensity hH hw χ Λ) η

/-- `lintegral` against `preModKernel H hH h χ Λ η` under `IsPreModWeights`. -/
theorem lintegral_preModKernel {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [IsProbabilityMeasure χ] (Λ : Finset V) (η : V → S)
    {f : (V → S) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ σ, f σ ∂(preModKernel H hH h χ Λ η) =
      (∫⁻ σ, (preModProdWeight H hH h Λ σ : ℝ≥0∞) * f σ ∂(preModRefKernel χ Λ η)) /
        preModPartition H hH h χ Λ η := by
  have hm_w : Measurable fun σ ↦ (preModProdWeight H hH h Λ σ : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (measurable_preModProdWeight hH hw Λ)
  rw [preModKernel_apply hH hw, lintegral_withDensity_eq_lintegral_mul _ (hm_w.div_const _) hf]
  simp_rw [Pi.mul_apply, div_eq_mul_inv, mul_right_comm _ (preModPartition H hH h χ Λ η)⁻¹]
  exact lintegral_mul_const _ (hm_w.mul hf)

/-- `preModKernel H hH h χ Λ` is a Markov kernel under `IsPreModWeights`. -/
theorem isMarkovKernel_preModKernel {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [IsProbabilityMeasure χ] (Λ : Finset V) :
    IsMarkovKernel (preModKernel H hH h χ Λ) := by
  refine ⟨fun η ↦ ⟨?_⟩⟩
  rw [← lintegral_one (μ := preModKernel H hH h χ Λ η)]
  have h1 := lintegral_preModKernel hH hw χ Λ η measurable_one
  simp only [Pi.one_apply, mul_one] at h1
  rw [← preModPartition_eq_lintegral_preModRefKernel hH hw] at h1
  exact h1.trans (ENNReal.div_self (preModPartition_pos hH hw χ Λ η).ne'
    (preModPartition_lt_top hH hw χ Λ η).ne)

/-- `preModKernel H hH h χ` is boundary-only (`IsBoundaryOnlyVolKernel`). -/
theorem isBoundaryOnlyVolKernel_preModKernel (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (h : ↥E(H) → (V → S) → ℝ≥0) (χ : Measure S) [IsProbabilityMeasure χ] :
    IsBoundaryOnlyVolKernel (preModKernel H hH h χ) := by
  rw [isBoundaryOnlyVolKernel_iff]
  intro Λ η ζ heq
  by_cases hm : Measurable (Function.uncurry
      fun η σ ↦ (preModProdWeight H hH h Λ σ : ℝ≥0∞) / preModPartition H hH h χ Λ η)
  · simp_rw [preModKernel, Kernel.withDensity_apply _ hm]
    rw [isBoundaryOnlyVolKernel_iff.mp (isBoundaryOnlyVolKernel_preModRefKernel χ) Λ η ζ heq,
      preModPartition_eq_of_eqOn_outside H hH h χ Λ heq]
  · rw [preModKernel, Kernel.withDensity_of_not_measurable _ hm]; rfl

/-- Vertex-boundary dependence on `cylinderEvents (Λ : Set V)`: if `η` and `ζ` agree on
`H.vertexBoundary (Λ : Set V)`, then `preModKernel ... Λ η A = preModKernel ... Λ ζ A` for every
`cylinderEvents (Λ : Set V)`-measurable set `A`. -/
theorem preModKernel_apply_eq_of_eqOn_vertexBoundary {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [IsProbabilityMeasure χ] (Λ : Finset V) {η ζ : V → S}
    (heq : ∀ k ∈ H.vertexBoundary (Λ : Set V), η k = ζ k) {A : Set (V → S)}
    (hA : MeasurableSet[cylinderEvents (X := fun _ : V ↦ S) (Λ : Set V)] A) :
    preModKernel H hH h χ Λ η A = preModKernel H hH h χ Λ ζ A := by
  have hA_pi : MeasurableSet A := cylinderEvents_le_pi A hA
  have hA_eq : ∀ ξ : ↥Λ → S, patchFinset Λ ξ η ∈ A ↔ patchFinset Λ ξ ζ ∈ A := by
    intro ξ
    have hcm : MeasurableSet[MeasurableSpace.comap (fun (σ : V → S) (k : (Λ : Set V)) ↦ σ k.val)
        inferInstance] A := cylinderEvents_eq_comap_restrict (Ξ := fun _ : V ↦ S) (Λ : Set V) ▸ hA
    rcases hcm with ⟨B, _, hB⟩
    have hr : (fun k : (Λ : Set V) ↦ patchFinset Λ ξ η k.val) =
        (fun k : (Λ : Set V) ↦ patchFinset Λ ξ ζ k.val) := by
      ext k; simp [Finset.mem_coe.mp k.property]
    change patchFinset Λ ξ η ∈ A ↔ patchFinset Λ ξ ζ ∈ A
    rw [← hB, mem_preimage, mem_preimage, hr]
  have hm_prod : Measurable fun σ ↦
      (preModProdWeight H hH h Λ σ : ℝ≥0∞) * A.indicator 1 σ :=
    (measurable_coe_nnreal_ennreal.comp (measurable_preModProdWeight hH hw Λ)).mul
      (measurable_one.indicator hA_pi)
  have hnum :
      ∫⁻ σ, (preModProdWeight H hH h Λ σ : ℝ≥0∞) * A.indicator 1 σ ∂(preModRefKernel χ Λ η) =
        ∫⁻ σ, (preModProdWeight H hH h Λ σ : ℝ≥0∞) * A.indicator 1 σ
          ∂(preModRefKernel χ Λ ζ) := by
    rw [lintegral_preModRefKernel χ Λ η hm_prod, lintegral_preModRefKernel χ Λ ζ hm_prod]
    refine lintegral_congr fun ξ ↦ ?_
    have hw_eq := preModProdWeight_eq_of_eqOn hH hw (Λ := Λ) (σ := patchFinset Λ ξ η)
      (σ' := patchFinset Λ ξ ζ) fun v hv ↦ by
        rcases hv with hvΛ | hvB
        · simp [Finset.mem_coe.mp hvΛ]
        · have hnv : v ∉ Λ := H.vertexBoundary_subset_compl _ hvB
          simp [hnv, heq v hvB]
    have hind : A.indicator (1 : (V → S) → ℝ≥0∞) (patchFinset Λ ξ η) =
        A.indicator 1 (patchFinset Λ ξ ζ) := by
      by_cases hmem : patchFinset Λ ξ η ∈ A
      · simp [hmem, (hA_eq ξ).mp hmem]
      · simp [hmem, mt (hA_eq ξ).mpr hmem]
    rw [hw_eq, hind]
  rw [← lintegral_indicator_one hA_pi, ← lintegral_indicator_one hA_pi,
    lintegral_preModKernel hH hw χ Λ η (measurable_one.indicator hA_pi),
    lintegral_preModKernel hH hw χ Λ ζ (measurable_one.indicator hA_pi),
    hnum, preModPartition_eq_of_eqOn_vertexBoundary hH hw χ Λ heq]

/-- Vertex-boundary dependence for the `Λ`-marginal of `preModKernel`. -/
theorem preModKernel_map_domRestrict_eq_of_eqOn_vertexBoundary {H : Hypergraph V}
    (hH : H.IsLocallyFinite) {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) (χ : Measure S) [IsProbabilityMeasure χ] (Λ : Finset V)
    {η ζ : V → S} (heq : ∀ k ∈ H.vertexBoundary (Λ : Set V), η k = ζ k) :
    (preModKernel H hH h χ Λ η).map ((Λ : Set V).domRestrict) =
      (preModKernel H hH h χ Λ ζ).map ((Λ : Set V).domRestrict) := by
  have hr : Measurable ((Λ : Set V).domRestrict : (V → S) → (↥(Λ : Set V) → S)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val
  ext B hB
  rw [Measure.map_apply hr hB, Measure.map_apply hr hB]
  refine preModKernel_apply_eq_of_eqOn_vertexBoundary hH hw χ Λ heq ?_
  have hcm : Measurable[cylinderEvents (X := fun _ : V ↦ S) (Λ : Set V), inferInstance]
      ((Λ : Set V).domRestrict : (V → S) → (↥(Λ : Set V) → S)) := by
    rw [cylinderEvents_eq_comap_restrict]; exact Measurable.of_comap_le le_rfl
  exact hcm hB

/-- Vertex-boundary dependence for the induced single-site kernels of `preModKernel`. -/
theorem inducedSiteKernel_preModKernel_eq_of_eqOn_vertexBoundary {H : Hypergraph V}
    (hH : H.IsLocallyFinite) {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) (χ : Measure S) [IsProbabilityMeasure χ] (v : V)
    {η ζ : V → S} (heq : ∀ k ∈ H.vertexBoundary ({v} : Set V), η k = ζ k) :
    inducedSiteKernel (preModKernel H hH h χ) v η =
      inducedSiteKernel (preModKernel H hH h χ) v ζ := by
  ext B hB
  rw [inducedSiteKernel_apply (Ξ := fun _ : V ↦ S), inducedSiteKernel_apply (Ξ := fun _ : V ↦ S)]
  have hm : Measurable (fun f : V → S ↦ f v) := measurable_pi_apply v
  rw [Measure.map_apply hm hB, Measure.map_apply hm hB]
  have hB_cyl : MeasurableSet[cylinderEvents (X := fun _ : V ↦ S) (({v} : Finset V) : Set V)]
      ((fun f : V → S ↦ f v) ⁻¹' B) :=
    (measurable_cylinderEvent_apply (by simp : v ∈ (({v} : Finset V) : Set V))) hB
  exact preModKernel_apply_eq_of_eqOn_vertexBoundary hH hw χ {v}
    (fun k hk ↦ heq k (by rwa [Finset.coe_singleton] at hk)) hB_cyl

/-- `spliceConfig Λ σ' η` integration against `preModKernel H hH h χ Λ η` leaves `f` invariant. -/
theorem lintegral_spliceConfig_preModKernel {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [IsProbabilityMeasure χ] (Λ : Finset V) (η : V → S)
    {f : (V → S) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ σ, f (spliceConfig Λ σ η) ∂(preModKernel H hH h χ Λ η) =
      ∫⁻ σ, f σ ∂(preModKernel H hH h χ Λ η) := by
  have hm_sp : Measurable (fun σ : V → S ↦ spliceConfig Λ σ η) :=
    (measurable_uncurry_spliceConfig Λ).comp (measurable_id.prodMk measurable_const)
  have hm_w : Measurable fun σ ↦ (preModProdWeight H hH h Λ σ : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (measurable_preModProdWeight hH hw Λ)
  rw [show (fun σ ↦ f (spliceConfig Λ σ η)) = f ∘ fun σ ↦ spliceConfig Λ σ η from rfl,
    lintegral_preModKernel hH hw χ Λ η (hf.comp hm_sp), lintegral_preModKernel hH hw χ Λ η hf]
  congr 1
  have hL := lintegral_preModRefKernel χ Λ η (hm_w.mul (hf.comp hm_sp))
  have hR := lintegral_preModRefKernel χ Λ η (hm_w.mul hf)
  dsimp only [Pi.mul_apply, Function.comp_apply] at hL hR ⊢
  rw [hL, hR]
  simp_rw [spliceConfig_patchFinset]

/-- Bochner integral form of `lintegral_preModKernel`. -/
theorem integral_preModKernel {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [IsProbabilityMeasure χ] (Λ : Finset V) (η : V → S)
    {f : (V → S) → ℝ} (_ : Measurable f) :
    ∫ σ, f σ ∂(preModKernel H hH h χ Λ η) =
      (∫ σ, (preModProdWeight H hH h Λ σ : ℝ) * f σ ∂(preModRefKernel χ Λ η)) /
        (preModPartition H hH h χ Λ η).toReal := by
  rw [preModKernel_apply hH hw]
  have hz0 := (preModPartition_pos hH hw χ Λ η).ne'
  have hzT := (preModPartition_lt_top hH hw χ Λ η).ne
  have hzr : ((preModPartition H hH h χ Λ η).toNNReal : ℝ) =
      (preModPartition H hH h χ Λ η).toReal := by
    rw [← ENNReal.coe_toReal, ENNReal.coe_toNNReal hzT]
  have hd : (fun σ ↦ (preModProdWeight H hH h Λ σ : ℝ≥0∞) / preModPartition H hH h χ Λ η) =
      fun σ ↦ (((preModProdWeight H hH h Λ σ /
        (preModPartition H hH h χ Λ η).toNNReal : ℝ≥0) : ℝ≥0∞)) := by
    ext σ; rw [ENNReal.coe_div (ENNReal.toNNReal_ne_zero.mpr ⟨hz0, hzT⟩), ENNReal.coe_toNNReal hzT]
  rw [hd, integral_withDensity_eq_integral_smul ((measurable_preModProdWeight hH hw Λ).div_const _)]
  calc ∫ x, (preModProdWeight H hH h Λ x / (preModPartition H hH h χ Λ η).toNNReal : ℝ≥0) • f x
        ∂(preModRefKernel χ Λ η)
      = ∫ x, (preModPartition H hH h χ Λ η).toReal⁻¹ *
          ((preModProdWeight H hH h Λ x : ℝ) * f x) ∂(preModRefKernel χ Λ η) :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          simp [NNReal.smul_def, hzr]; ring)
    _ = (preModPartition H hH h χ Λ η).toReal⁻¹ *
          ∫ σ, (preModProdWeight H hH h Λ σ : ℝ) * f σ ∂(preModRefKernel χ Λ η) :=
        integral_const_mul _ _
    _ = _ := by ring

/-- **Specification consistency** for `preModKernel`: for `Λ₁ ⊆ Λ₂`,
`(preModKernel H hH h χ Λ₂ η).bind (preModKernel H hH h χ Λ₁) = preModKernel H hH h χ Λ₂ η`. -/
theorem preModKernel_bind_eq {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [IsProbabilityMeasure χ] {Λ₁ Λ₂ : Finset V} (hΛ : Λ₁ ⊆ Λ₂) (η : V → S) :
    (preModKernel H hH h χ Λ₂ η).bind (preModKernel H hH h χ Λ₁) =
      preModKernel H hH h χ Λ₂ η := by
  have hm_w1 : Measurable fun σ ↦ (preModProdWeight H hH h Λ₁ σ : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (measurable_preModProdWeight hH hw Λ₁)
  have hm_w2 : Measurable fun σ ↦ (preModProdWeight H hH h Λ₂ σ : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (measurable_preModProdWeight hH hw Λ₂)
  have hm_z1 := measurable_preModPartition hH hw χ Λ₁
  ext A hA
  have h_ind : Measurable (A.indicator (1 : (V → S) → ℝ≥0∞)) := measurable_one.indicator hA
  let F : (V → S) → ℝ≥0∞ := fun ζ ↦
    ∫⁻ τ, (preModProdWeight H hH h Λ₂ τ : ℝ≥0∞) * A.indicator 1 τ ∂(preModRefKernel χ Λ₁ ζ)
  have hF_m : Measurable F :=
    Measurable.lintegral_kernel_prod_right ((hm_w2.mul h_ind).comp measurable_snd)
  have hF_bdry : ∀ ζ (ξ : ↥Λ₁ → S), F (patchFinset Λ₁ ξ ζ) = F ζ := fun ζ ξ ↦ by
    simp only [F]; rw [isBoundaryOnlyVolKernel_iff.mp (isBoundaryOnlyVolKernel_preModRefKernel χ)
      Λ₁ _ ζ fun k hk ↦ patchFinset_of_notMem _ _ hk]
  have hZ1_bdry : ∀ ζ (ξ : ↥Λ₁ → S),
      preModPartition H hH h χ Λ₁ (patchFinset Λ₁ ξ ζ) = preModPartition H hH h χ Λ₁ ζ := fun ζ ξ ↦
    preModPartition_eq_of_eqOn_outside H hH h χ Λ₁ fun k hk ↦ patchFinset_of_notMem _ _ hk
  have h_inner : ∀ ζ : V → S,
      (preModProdWeight H hH h Λ₂ ζ : ℝ≥0∞) * preModKernel H hH h χ Λ₁ ζ A =
        ((preModProdWeight H hH h Λ₁ ζ : ℝ≥0∞) / preModPartition H hH h χ Λ₁ ζ) * F ζ := by
    intro ζ
    rw [← lintegral_indicator_one hA, lintegral_preModKernel hH hw χ Λ₁ ζ h_ind,
      div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc,
      mul_assoc (preModProdWeight H hH h Λ₁ ζ : ℝ≥0∞),
      mul_comm (preModPartition H hH h χ Λ₁ ζ)⁻¹ (F ζ), ← mul_assoc]
    congr 1
    have hm1 : Measurable fun σ ↦ (preModProdWeight H hH h Λ₁ σ : ℝ≥0∞) * A.indicator 1 σ :=
      hm_w1.mul h_ind
    have hm2 : Measurable fun σ ↦ (preModProdWeight H hH h Λ₂ σ : ℝ≥0∞) * A.indicator 1 σ :=
      hm_w2.mul h_ind
    simp only [F]
    rw [lintegral_preModRefKernel χ Λ₁ ζ hm1, lintegral_preModRefKernel χ Λ₁ ζ hm2]
    have hL := lintegral_const_mul (μ := Measure.pi fun _ : ↥Λ₁ ↦ χ)
      (preModProdWeight H hH h Λ₂ ζ : ℝ≥0∞) (hm1.comp (measurable_patchFinset_left Λ₁ ζ))
    have hR := lintegral_const_mul (μ := Measure.pi fun _ : ↥Λ₁ ↦ χ)
      (preModProdWeight H hH h Λ₁ ζ : ℝ≥0∞) (hm2.comp (measurable_patchFinset_left Λ₁ ζ))
    dsimp only [Function.comp_apply] at hL hR
    rw [← hL, ← hR]
    refine lintegral_congr fun ξ ↦ ?_
    have hcons : (preModProdWeight H hH h Λ₂ ζ : ℝ≥0∞) *
        (preModProdWeight H hH h Λ₁ (patchFinset Λ₁ ξ ζ) : ℝ≥0∞) =
        (preModProdWeight H hH h Λ₁ ζ : ℝ≥0∞) *
          (preModProdWeight H hH h Λ₂ (patchFinset Λ₁ ξ ζ) : ℝ≥0∞) := by
      exact_mod_cast (by
        calc (preModProdWeight H hH h Λ₂ ζ) * (preModProdWeight H hH h Λ₁ (patchFinset Λ₁ ξ ζ))
            = (preModProdWeight H hH h Λ₁ (patchFinset Λ₁ ξ ζ)) * (preModProdWeight H hH h Λ₂ ζ) :=
              mul_comm _ _
          _ = (preModProdWeight H hH h Λ₁ ζ) * (preModProdWeight H hH h Λ₂ (patchFinset Λ₁ ξ ζ)) :=
              preModProdWeight_consistency hH hw hΛ
                (σ := patchFinset Λ₁ ξ ζ) (σ' := ζ) fun k hk ↦ patchFinset_of_notMem _ _ hk)
    calc (preModProdWeight H hH h Λ₂ ζ : ℝ≥0∞) *
          ((preModProdWeight H hH h Λ₁ (patchFinset Λ₁ ξ ζ) : ℝ≥0∞) *
            A.indicator 1 (patchFinset Λ₁ ξ ζ))
        = ((preModProdWeight H hH h Λ₂ ζ : ℝ≥0∞) *
            (preModProdWeight H hH h Λ₁ (patchFinset Λ₁ ξ ζ) : ℝ≥0∞)) *
            A.indicator 1 (patchFinset Λ₁ ξ ζ) := by ring
      _ = _ := by rw [hcons]; ring
  rw [Measure.bind_apply hA (preModKernel H hH h χ Λ₁).measurable.aemeasurable,
    ← lintegral_indicator_one hA,
    lintegral_preModKernel hH hw χ Λ₂ η ((preModKernel H hH h χ Λ₁).measurable_coe hA),
    lintegral_preModKernel hH hw χ Λ₂ η h_ind]
  congr 1
  simp_rw [h_inner]
  let phi : (V → S) → ℝ≥0∞ := fun ζ ↦
    ((preModProdWeight H hH h Λ₁ ζ : ℝ≥0∞) / preModPartition H hH h χ Λ₁ ζ) * F ζ
  have hm_phi : Measurable phi := (hm_w1.div hm_z1).mul hF_m
  let psi : (V → S) → ℝ≥0∞ := fun σ ↦ (preModProdWeight H hH h Λ₂ σ : ℝ≥0∞) * A.indicator 1 σ
  have hm_psi : Measurable psi := hm_w2.mul h_ind
  change ∫⁻ σ, phi σ ∂(preModRefKernel χ Λ₂ η) = ∫⁻ σ, psi σ ∂(preModRefKernel χ Λ₂ η)
  rw [← preModRefKernel_bind_eq χ hΛ η,
    Measure.lintegral_bind (preModRefKernel χ Λ₁).measurable.aemeasurable hm_phi.aemeasurable,
    Measure.lintegral_bind (preModRefKernel χ Λ₁).measurable.aemeasurable hm_psi.aemeasurable]
  refine lintegral_congr fun ζ ↦ ?_
  rw [lintegral_preModRefKernel χ Λ₁ ζ hm_phi]
  calc ∫⁻ ξ : ↥Λ₁ → S,
        ((preModProdWeight H hH h Λ₁ (patchFinset Λ₁ ξ ζ) : ℝ≥0∞) /
          preModPartition H hH h χ Λ₁ (patchFinset Λ₁ ξ ζ)) * F (patchFinset Λ₁ ξ ζ)
        ∂(Measure.pi fun _ : ↥Λ₁ ↦ χ)
      = ∫⁻ ξ : ↥Λ₁ → S, (F ζ / preModPartition H hH h χ Λ₁ ζ) *
          (preModProdWeight H hH h Λ₁ (patchFinset Λ₁ ξ ζ) : ℝ≥0∞)
          ∂(Measure.pi fun _ : ↥Λ₁ ↦ χ) := lintegral_congr fun ξ ↦ by
            simp_rw [hF_bdry, hZ1_bdry, div_eq_mul_inv]; ring
    _ = (F ζ / preModPartition H hH h χ Λ₁ ζ) * preModPartition H hH h χ Λ₁ ζ :=
          lintegral_const_mul _ (hm_w1.comp (measurable_patchFinset_left Λ₁ ζ))
    _ = F ζ := ENNReal.div_mul_cancel (preModPartition_pos hH hw χ Λ₁ ζ).ne'
          (preModPartition_lt_top hH hw χ Λ₁ ζ).ne

/-- Boundary-conditioned specification kernel `γ^{Δ, ω}_Λ`. -/
@[expose]
noncomputable def boundarySpecKernel (γ : Finset V → Kernel (V → S) (V → S))
    (Δ : Set V) (ω : V → S) (Λ : Finset ↥Δ) : Kernel (↥Δ → S) (↥Δ → S) :=
  ((γ (Λ.map ⟨Subtype.val, Subtype.val_injective⟩)).comap
    (fun σΔ ↦ spliceSet Δ σΔ ω) (measurable_spliceSet_left Δ ω)).map Δ.domRestrict

/-- Definitional unfolding of `boundarySpecKernel`. -/
lemma boundarySpecKernel_def (γ : Finset V → Kernel (V → S) (V → S))
    (Δ : Set V) (ω : V → S) (Λ : Finset ↥Δ) :
    boundarySpecKernel γ Δ ω Λ =
      ((γ (Λ.map ⟨Subtype.val, Subtype.val_injective⟩)).comap
        (fun σΔ ↦ spliceSet Δ σΔ ω) (measurable_spliceSet_left Δ ω)).map Δ.domRestrict := rfl

/-- Pointwise evaluation formula for `boundarySpecKernel`. -/
theorem boundarySpecKernel_apply (γ : Finset V → Kernel (V → S) (V → S))
    (Δ : Set V) (ω : V → S) (Λ : Finset ↥Δ) (σΔ : ↥Δ → S) :
    boundarySpecKernel γ Δ ω Λ σΔ =
      (γ (Λ.map ⟨Subtype.val, Subtype.val_injective⟩) (spliceSet Δ σΔ ω)).map Δ.domRestrict := by
  rw [boundarySpecKernel_def,
    Kernel.map_apply _ (measurable_pi_iff.mpr fun d ↦ measurable_pi_apply d.val),
        Kernel.comap_apply]

/-- `boundarySpecKernel γ Δ ω Λ` is a Markov kernel whenever `γ (Λ.map ...)` is. -/
instance instIsMarkovKernelBoundarySpecKernel (γ : Finset V → Kernel (V → S) (V → S))
    (Δ : Set V) (ω : V → S) (Λ : Finset ↥Δ)
    [IsMarkovKernel (γ (Λ.map ⟨Subtype.val, Subtype.val_injective⟩))] :
    IsMarkovKernel (boundarySpecKernel γ Δ ω Λ) :=
  Kernel.IsMarkovKernel.map _ (measurable_pi_iff.mpr fun d ↦ measurable_pi_apply d.val)

/-- `boundarySpecKernel γ Δ ω` is boundary-only whenever `γ` is boundary-only. -/
theorem isBoundaryOnlyVolKernel_boundarySpecKernel
    {γ : Finset V → Kernel (V → S) (V → S)} (hγ : IsBoundaryOnlyVolKernel γ)
    (Δ : Set V) (ω : V → S) : IsBoundaryOnlyVolKernel (boundarySpecKernel γ Δ ω) := by
  rw [isBoundaryOnlyVolKernel_iff]
  intro Λ ηΔ ζΔ heq
  rw [boundarySpecKernel_apply, boundarySpecKernel_apply]
  congr 1
  refine isBoundaryOnlyVolKernel_iff.mp hγ _ _ _ fun k hk ↦ ?_
  by_cases hkΔ : k ∈ Δ
  · have hkΛ : (⟨k, hkΔ⟩ : ↥Δ) ∉ Λ := fun hmem ↦ hk (Finset.mem_map.mpr ⟨⟨k, hkΔ⟩, hmem, rfl⟩)
    simp [hkΔ, heq ⟨k, hkΔ⟩ hkΛ]
  · simp [hkΔ]

end SplicingAndKernels

end ProbabilityTheory
