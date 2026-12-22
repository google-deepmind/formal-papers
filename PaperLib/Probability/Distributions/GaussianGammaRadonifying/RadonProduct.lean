/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.CovarianceRKHS
public import Mathlib.MeasureTheory.Measure.Regular

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Radon Concentration on Separable Subspaces and Canonical Borel Radon Products

Radon concentration of finite inner-regular Borel measures on separable closed linear subspaces of
arbitrary real normed spaces, Fernique moments and Cameron–Martin separability for Radon Gaussian
measures on non-separable real Banach spaces, and canonical Borel Radon $i$-fold product measures
`radonPi ν i` on `Fin i → X` equipped with their Borel $\sigma$-algebras.

## Main declarations

* `ProbabilityTheory.exists_separable_closed_submodule_ae_mem`: every finite inner-regular Borel
  measure on a real normed space concentrates on a separable closed linear subspace.
* `ProbabilityTheory.IsGaussian.memLp_id_of_innerRegular`,
  `ProbabilityTheory.IsGaussian.integrable_id_of_innerRegular`,
  `ProbabilityTheory.IsGaussian.memLp_two_id_of_innerRegular`,
  `ProbabilityTheory.IsGaussian.integral_dual_of_innerRegular`,
  `ProbabilityTheory.covarianceRKHSComapEquiv`,
  `ProbabilityTheory.subtypeL_comp_covarianceRKHSEmb_comapEquiv`,
  `ProbabilityTheory.IsGaussian.separableSpace_covarianceRKHS_of_innerRegular`: finite moments of
  all orders, dual-integral commutation, subspace Cameron–Martin equivalence, and Cameron–Martin
  separability for Radon Gaussian measures on arbitrary real Banach spaces.
* `ProbabilityTheory.radonPi`, `ProbabilityTheory.radonPi_eq_map_pi_of_ae_mem`,
  `ProbabilityTheory.instIsFiniteMeasureRadonPi`,
  `ProbabilityTheory.instIsProbabilityMeasureRadonPi`,
  `ProbabilityTheory.instInnerRegularRadonPi`, `ProbabilityTheory.radonPi_eq_measurePi`,
  `ProbabilityTheory.radonPi_zero`, `ProbabilityTheory.lintegral_radonPi_succ`,
  `ProbabilityTheory.integral_radonPi_succ`, `ProbabilityTheory.integrable_integral_radonPi_succ`,
  `ProbabilityTheory.integrable_prod_norm_pow_radonPi`,
  `ProbabilityTheory.integrable_prod_norm_rpow_radonPi`,
  `ProbabilityTheory.memLp_multilinear_radonPi`: canonical Borel Radon $i$-fold product measures
  on `Fin i → X` without second-countability assumptions.

## References

* Filippo de Feo, *$L^p_μ$-Normed Spaces of Bounded Multilinear Operator*, arXiv:2610.19151
  (2026) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory InnerProductSpace
open scoped BigOperators ENNReal NNReal Real RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Section 1: Radon Concentration on Separable Subspaces -/

private lemma measure_inter_eq_of_compl_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (ht : μ tᶜ = 0) : μ (s ∩ t) = μ s := by
  classical
  refine le_antisymm (measure_mono Set.inter_subset_left) ?_
  have hsub : s ⊆ s ∩ t ∪ tᶜ := fun x hx ↦
    if h : x ∈ t then Or.inl ⟨hx, h⟩ else Or.inr h
  have hle : μ s ≤ μ (s ∩ t) + μ tᶜ :=
    (measure_mono (μ := μ) hsub).trans (measure_union_le (s ∩ t) tᶜ)
  rwa [ht, add_zero] at hle

section RadonConcentration

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma isSeparable_topologicalClosure_span {S : Set X}
    (hS : TopologicalSpace.IsSeparable S) :
    TopologicalSpace.IsSeparable ((Submodule.span ℝ S).topologicalClosure : Set X) := by
  obtain ⟨D, hD_count, hSD⟩ := hS
  have _ : Countable D := hD_count.to_subtype
  let eval : List (D × ℚ) → X := List.foldr (fun p acc ↦ (p.2 : ℝ) • (p.1 : X) + acc) 0
  have heval_append (l₁ l₂ : List (D × ℚ)) : eval (l₁ ++ l₂) = eval l₁ + eval l₂ := by
    induction l₁ with
    | nil => simp [eval]
    | cons a l₁ ih => simp [eval, ih, add_assoc]
  have heval_smul (q : ℚ) (l : List (D × ℚ)) :
      eval (l.map fun p ↦ (p.1, q * p.2)) = (q : ℝ) • eval l := by
    induction l with
    | nil => simp [eval]
    | cons a l ih => simp [eval, ih, smul_add, mul_smul]
  let qSpan : Set X := Set.range eval
  have hadd_sub : (fun p : X × X ↦ p.1 + p.2) '' (qSpan ×ˢ qSpan) ⊆ qSpan := by
    rintro _ ⟨⟨_, _⟩, ⟨⟨l₁, rfl⟩, ⟨l₂, rfl⟩⟩, rfl⟩; exact ⟨l₁ ++ l₂, heval_append l₁ l₂⟩
  have hsmul_sub : (fun p : ℝ × X ↦ p.1 • p.2) ''
      ((Set.range ((↑) : ℚ → ℝ)) ×ˢ qSpan) ⊆ qSpan := by
    rintro _ ⟨⟨_, _⟩, ⟨⟨q, rfl⟩, ⟨l, rfl⟩⟩, rfl⟩
    exact ⟨l.map fun p ↦ (p.1, q * p.2), heval_smul q l⟩
  let Msub : Submodule ℝ X :=
    { carrier := closure qSpan
      zero_mem' := subset_closure ⟨[], rfl⟩
      add_mem' := fun {x y} hx hy ↦ closure_mono hadd_sub
        (image_closure_subset_closure_image continuous_add
          ⟨(x, y), by rw [closure_prod_eq]; exact ⟨hx, hy⟩, rfl⟩)
      smul_mem' := fun c {x} hx ↦ closure_mono hsmul_sub
        (image_closure_subset_closure_image continuous_smul
          ⟨(c, x), by rw [closure_prod_eq]; exact ⟨Rat.denseRange_cast c, hx⟩, rfl⟩) }
  have hS_sub : S ⊆ (Msub : Set X) := hSD.trans <| closure_mono fun d hd ↦
    ⟨[(⟨d, hd⟩, 1)], by simp [eval]⟩
  exact ⟨qSpan, Set.countable_range eval,
    closure_minimal (Submodule.span_le.mpr hS_sub) isClosed_closure⟩

/-- Every finite inner-regular Borel measure on a real normed space concentrates on a separable
closed linear subspace. -/
theorem exists_separable_closed_submodule_ae_mem [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegular] :
    ∃ X₀ : Submodule ℝ X, IsClosed (X₀ : Set X) ∧
      TopologicalSpace.SeparableSpace X₀ ∧ μ (X₀ : Set X)ᶜ = 0 := by
  have hex : ∀ n : ℕ, ∃ K : Set X, IsCompact K ∧ μ Kᶜ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦ by
    obtain ⟨K, _, hKc, hKlt⟩ := Measure.InnerRegular.innerRegular.exists_subset_lt_add
      isCompact_empty MeasurableSet.univ (measure_ne_top μ _)
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    refine ⟨K, hKc, (ENNReal.add_le_add_iff_right (measure_ne_top μ K)).mp ?_⟩
    rw [add_comm (μ Kᶜ), measure_add_measure_compl hKc.isClosed.measurableSet, add_comm]
    exact hKlt.le
  choose K hKc hKnull using hex
  let X₀ : Submodule ℝ X := (Submodule.span ℝ (⋃ n : ℕ, K n)).topologicalClosure
  refine ⟨X₀, Submodule.isClosed_topologicalClosure _,
    (isSeparable_topologicalClosure_span
      (TopologicalSpace.isSeparable_iUnion.mpr fun n ↦ (hKc n).isSeparable)).separableSpace,
    le_antisymm (ge_of_tendsto' (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
      fun n ↦ (measure_mono <| Set.compl_subset_compl.mpr <| (Set.subset_iUnion K n).trans <|
        (Submodule.subset_span (R := ℝ)).trans (Submodule.le_topologicalClosure _)).trans
        (hKnull n)) zero_le⟩

/-- Pushing forward the subspace restriction `μ.comap Subtype.val` along `Subtype.val` recovers
`μ` whenever `μ` concentrates on a closed linear subspace `X₀`. -/
theorem map_comap_subtypeVal_eq [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {X₀ : Submodule ℝ X} (hclosed : IsClosed (X₀ : Set X))
    (hnull : μ (X₀ : Set X)ᶜ = 0) :
    (μ.comap (Subtype.val : X₀ → X)).map Subtype.val = μ := by
  have hemb : MeasurableEmbedding (Subtype.val : X₀ → X) :=
    MeasurableEmbedding.subtypeVal hclosed.measurableSet
  ext s hs
  rw [Measure.map_apply hemb.measurable hs, hemb.comap_apply, Set.image_preimage_eq_inter_range,
    Subtype.range_coe]
  exact measure_inter_eq_of_compl_null hnull

/-- The subspace restriction `μ.comap Subtype.val` of a finite Borel measure to a closed linear
subspace is finite. -/
theorem isFiniteMeasure_comap_subtypeVal [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {X₀ : Submodule ℝ X} (hclosed : IsClosed (X₀ : Set X)) :
    IsFiniteMeasure (μ.comap (Subtype.val : X₀ → X)) := by
  have hemb : MeasurableEmbedding (Subtype.val : X₀ → X) :=
    MeasurableEmbedding.subtypeVal hclosed.measurableSet
  refine ⟨?_⟩
  rw [hemb.comap_apply]
  exact measure_lt_top μ _

/-- The subspace restriction `μ.comap Subtype.val` of a Borel probability measure concentrating on a
closed linear subspace `X₀` is a probability measure. -/
theorem isProbabilityMeasure_comap_subtypeVal [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {X₀ : Submodule ℝ X} (hclosed : IsClosed (X₀ : Set X))
    (hnull : μ (X₀ : Set X)ᶜ = 0) :
    IsProbabilityMeasure (μ.comap (Subtype.val : X₀ → X)) := by
  have hemb : MeasurableEmbedding (Subtype.val : X₀ → X) :=
    MeasurableEmbedding.subtypeVal hclosed.measurableSet
  refine ⟨?_⟩
  rw [hemb.comap_apply, Set.image_univ, Subtype.range_coe, ← Set.univ_inter (X₀ : Set X),
    measure_inter_eq_of_compl_null hnull, measure_univ]

/-- The subspace restriction `γ.comap Subtype.val` of a Gaussian Borel measure concentrating on a
closed linear subspace `X₀` is Gaussian. -/
theorem isGaussian_comap_subtypeVal [MeasurableSpace X] [BorelSpace X]
    (γ : Measure X) [IsGaussian γ] {X₀ : Submodule ℝ X} (hclosed : IsClosed (X₀ : Set X))
    (hnull : γ (X₀ : Set X)ᶜ = 0) :
    IsGaussian (γ.comap (Subtype.val : X₀ → X)) := by
  have hemb : MeasurableEmbedding (Subtype.val : X₀ → X) :=
    MeasurableEmbedding.subtypeVal hclosed.measurableSet
  refine isGaussian_of_isGaussian_map fun L₀ ↦ ?_
  obtain ⟨L, hLext, -⟩ := exists_extension_norm_eq X₀ L₀
  have hmap_eq : (γ.comap (Subtype.val : X₀ → X)).map L₀ = γ.map L := by
    have hcomp : (L₀ : X₀ → ℝ) = (L : X → ℝ) ∘ (Subtype.val : X₀ → X) :=
      funext fun x ↦ (hLext x).symm
    rw [hcomp, ← Measure.map_map L.continuous.measurable hemb.measurable,
      map_comap_subtypeVal_eq hclosed hnull]
  rw [hmap_eq]
  infer_instance

private lemma memLp_id_iff_comap [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} {X₀ : Submodule ℝ X} (hclosed : IsClosed (X₀ : Set X))
    (hnull : ν (X₀ : Set X)ᶜ = 0) {p : ℝ≥0∞} :
    MemLp (id : X → X) p ν ↔ MemLp (id : X₀ → X₀) p (ν.comap (Subtype.val : X₀ → X)) := by
  let ν₀ := ν.comap (Subtype.val : X₀ → X)
  have hemb : MeasurableEmbedding (Subtype.val : X₀ → X) :=
    MeasurableEmbedding.subtypeVal hclosed.measurableSet
  have h1 : MemLp (id : X → X) p ν ↔ MemLp ((id : X → X) ∘ (Subtype.val : X₀ → X)) p ν₀ := by
    conv_lhs => rw [← map_comap_subtypeVal_eq hclosed hnull]
    exact hemb.memLp_map_measure_iff
  rw [h1]
  refine ⟨fun h ↦ ?_, fun h ↦ X₀.subtypeL.comp_memLp' h⟩
  have hae : AEStronglyMeasurable (id : X₀ → X₀) ν₀ :=
    Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp h.aestronglyMeasurable
  exact h.mono hae (ae_of_all _ fun _ ↦ le_rfl)

/-- **Fernique moments for Radon Gaussian measures on arbitrary Banach spaces**: every inner-regular
Gaussian measure on a real Banach space has finite moments of all orders `p ≠ ∞`, without assuming
second countability of `X`. -/
theorem IsGaussian.memLp_id_of_innerRegular [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    (γ : Measure X) [IsGaussian γ] [γ.InnerRegular] (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (id : X → X) p γ := by
  obtain ⟨X₀, hclosed, hsep, hnull⟩ := exists_separable_closed_submodule_ae_mem γ
  have _ : CompleteSpace X₀ := hclosed.completeSpace_coe
  have _ : TopologicalSpace.SeparableSpace X₀ := hsep
  have _ : SecondCountableTopology X₀ := UniformSpace.secondCountable_of_separable X₀
  have _ : IsGaussian (γ.comap (Subtype.val : X₀ → X)) :=
    isGaussian_comap_subtypeVal γ hclosed hnull
  exact (memLp_id_iff_comap hclosed hnull).mpr (IsGaussian.memLp_id _ p hp)

/-- Every inner-regular Gaussian measure on a real Banach space has Bochner-integrable identity. -/
theorem IsGaussian.integrable_id_of_innerRegular [CompleteSpace X] [MeasurableSpace X]
    [BorelSpace X] (γ : Measure X) [IsGaussian γ] [γ.InnerRegular] :
    Integrable (id : X → X) γ :=
  memLp_one_iff_integrable.mp (IsGaussian.memLp_id_of_innerRegular γ 1 ENNReal.one_ne_top)

/-- Every inner-regular Gaussian measure on a real Banach space has square-integrable identity. -/
theorem IsGaussian.memLp_two_id_of_innerRegular [CompleteSpace X] [MeasurableSpace X]
    [BorelSpace X] (γ : Measure X) [IsGaussian γ] [γ.InnerRegular] :
    MemLp (id : X → X) 2 γ :=
  IsGaussian.memLp_id_of_innerRegular γ 2 ENNReal.ofNat_ne_top

/-- Continuous linear functionals commute with the Bochner integral of an inner-regular Gaussian
measure on an arbitrary real Banach space. -/
theorem IsGaussian.integral_dual_of_innerRegular [CompleteSpace X] [MeasurableSpace X]
    [BorelSpace X] (γ : Measure X) [IsGaussian γ] [γ.InnerRegular] (xStar : StrongDual ℝ X) :
    ∫ h, xStar h ∂γ = xStar (∫ h, h ∂γ) :=
  xStar.integral_comp_comm (IsGaussian.integrable_id_of_innerRegular γ)

private lemma lpComapEquivAux [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) {X₀ : Submodule ℝ X} (hclosed : IsClosed (X₀ : Set X))
    (hnull : ν (X₀ : Set X)ᶜ = 0) :
    ∃ Φ : Lp ℝ 2 ν ≃ₗᵢ[ℝ] Lp ℝ 2 (ν.comap (Subtype.val : X₀ → X)),
      ∀ f : Lp ℝ 2 ν, (Φ f : X₀ → ℝ) =ᵐ[ν.comap (Subtype.val : X₀ → X)]
        fun x ↦ (f : X → ℝ) (x : X) := by
  let ν₀ := ν.comap (Subtype.val : X₀ → X)
  have hemb : MeasurableEmbedding (Subtype.val : X₀ → X) :=
    MeasurableEmbedding.subtypeVal hclosed.measurableSet
  have hmp : MeasurePreserving (Subtype.val : X₀ → X) ν₀ ν :=
    ⟨hemb.measurable, map_comap_subtypeVal_eq hclosed hnull⟩
  let toL : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 ν₀ := Lp.compMeasurePreservingₗᵢ ℝ Subtype.val hmp
  have hto_ae : ∀ f : Lp ℝ 2 ν, (toL f : X₀ → ℝ) =ᵐ[ν₀] fun x ↦ (f : X → ℝ) (x : X) :=
    fun f ↦ Lp.coeFn_compMeasurePreserving f hmp
  refine ⟨LinearIsometryEquiv.ofSurjective toL fun g ↦ ?_, hto_ae⟩
  let gext : X → ℝ := Function.extend (Subtype.val : X₀ → X) (g : X₀ → ℝ) 0
  have hcomp : gext ∘ (Subtype.val : X₀ → X) = (g : X₀ → ℝ) :=
    funext fun x ↦ Subtype.val_injective.extend_apply _ _ x
  have hgext : MemLp gext 2 ν := by
    rw [← map_comap_subtypeVal_eq hclosed hnull, hemb.memLp_map_measure_iff, hcomp]
    exact Lp.memLp g
  refine ⟨hgext.toLp gext, Lp.ext ?_⟩
  filter_upwards [hto_ae (hgext.toLp gext),
    hmp.quasiMeasurePreserving.ae hgext.coeFn_toLp] with x h1 h2
  rw [h1, h2]; exact congrFun hcomp x

/-- Linear isometry equivalence between `CovarianceRKHS ν` and
`CovarianceRKHS (ν.comap Subtype.val)` whenever `ν` concentrates on a closed linear subspace
`X₀`. -/
noncomputable def covarianceRKHSComapEquiv [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) {X₀ : Submodule ℝ X} (hclosed : IsClosed (X₀ : Set X))
    (hnull : ν (X₀ : Set X)ᶜ = 0) :
    CovarianceRKHS ν ≃ₗᵢ[ℝ] CovarianceRKHS (ν.comap (Subtype.val : X₀ → X)) := by
  let ν₀ := ν.comap (Subtype.val : X₀ → X)
  have hemb : MeasurableEmbedding (Subtype.val : X₀ → X) :=
    MeasurableEmbedding.subtypeVal hclosed.measurableSet
  have hmp : MeasurePreserving (Subtype.val : X₀ → X) ν₀ ν :=
    ⟨hemb.measurable, map_comap_subtypeVal_eq hclosed hnull⟩
  let Φ := (lpComapEquivAux ν hclosed hnull).choose
  have hΦ_ae := (lpComapEquivAux ν hclosed hnull).choose_spec
  have hΦ_dual : ∀ xStar : StrongDual ℝ X,
      Φ (StrongDual.toLp ν 2 xStar) = StrongDual.toLp ν₀ 2 (xStar.comp X₀.subtypeL) :=
    fun xStar ↦ by
      by_cases hν : MemLp (id : X → X) 2 ν
      · have hν₀ := (memLp_id_iff_comap hclosed hnull).mp hν
        refine Lp.ext ?_
        filter_upwards [hΦ_ae (StrongDual.toLp ν 2 xStar),
          hmp.quasiMeasurePreserving.ae (xStar.comp_memLp' hν).coeFn_toLp,
          ((xStar.comp X₀.subtypeL).comp_memLp' hν₀).coeFn_toLp] with x h1 h2 h3
        rw [h1, StrongDual.toLp_apply hν, StrongDual.toLp_apply hν₀]
        exact h2.trans h3.symm
      · have hν₀ : ¬ MemLp (id : X₀ → X₀) 2 ν₀ := mt (memLp_id_iff_comap hclosed hnull).mpr hν
        rw [StrongDual.toLp_of_not_memLp hν, StrongDual.toLp_of_not_memLp hν₀, map_zero]
  have hrange : (LinearMap.range (StrongDual.toLp ν 2).toLinearMap).map Φ.toLinearMap =
      LinearMap.range (StrongDual.toLp ν₀ 2).toLinearMap := by
    ext g; simp only [Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨_, ⟨xStar, rfl⟩, rfl⟩; exact ⟨xStar.comp X₀.subtypeL, (hΦ_dual xStar).symm⟩
    · rintro ⟨xStar₀, rfl⟩
      obtain ⟨xStar, hExt, -⟩ := exists_extension_norm_eq X₀ xStar₀
      have hcomp : xStar.comp X₀.subtypeL = xStar₀ := by ext x; exact hExt x
      exact ⟨StrongDual.toLp ν 2 xStar, ⟨xStar, rfl⟩, by change Φ _ = _; rw [hΦ_dual, hcomp]⟩
  have hsub_eq : (CovarianceRKHS ν).map Φ.toLinearMap = CovarianceRKHS ν₀ := by
    rw [covarianceRKHS_def, covarianceRKHS_def, ← hrange]
    ext g; constructor
    · rintro ⟨f, hf, rfl⟩; exact image_closure_subset_closure_image Φ.continuous ⟨f, hf, rfl⟩
    · intro hg
      refine ⟨Φ.symm g, closure_mono (by rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu)
        (image_closure_subset_closure_image Φ.symm.continuous ⟨g, hg, rfl⟩),
        Φ.apply_symm_apply g⟩
  exact
    { toFun := fun f ↦ ⟨Φ f.val, by rw [← hsub_eq]; exact ⟨f.val, f.property, rfl⟩⟩
      invFun := fun g ↦ ⟨Φ.symm g.val, by
        have hg : g.val ∈ (CovarianceRKHS ν).map Φ.toLinearMap := by rw [hsub_eq]; exact g.property
        rcases hg with ⟨f, hf, hfg⟩; simpa [← hfg] using hf⟩
      map_add' := fun f g ↦ Subtype.ext (map_add Φ f.val g.val)
      map_smul' := fun c f ↦ Subtype.ext (map_smul Φ c f.val)
      left_inv := fun f ↦ Subtype.ext (Φ.symm_apply_apply f.val)
      right_inv := fun g ↦ Subtype.ext (Φ.apply_symm_apply g.val)
      norm_map' := fun f ↦ Φ.norm_map f.val }

/-- `covarianceRKHSComapEquiv` intertwines the canonical RKHS embeddings via `X₀.subtypeL`. -/
theorem subtypeL_comp_covarianceRKHSEmb_comapEquiv [CompleteSpace X] [MeasurableSpace X]
    [BorelSpace X] (ν : Measure X) {X₀ : Submodule ℝ X} (hclosed : IsClosed (X₀ : Set X))
    (hnull : ν (X₀ : Set X)ᶜ = 0) (f : CovarianceRKHS ν) :
    X₀.subtypeL (covarianceRKHSEmb (ν.comap (Subtype.val : X₀ → X))
      (covarianceRKHSComapEquiv ν hclosed hnull f)) = covarianceRKHSEmb ν f := by
  let ν₀ := ν.comap (Subtype.val : X₀ → X)
  by_cases hν : MemLp (id : X → X) 2 ν
  · have hν₀ : MemLp (id : X₀ → X₀) 2 ν₀ := (memLp_id_iff_comap hclosed hnull).mp hν
    have hemb : MeasurableEmbedding (Subtype.val : X₀ → X) :=
      MeasurableEmbedding.subtypeVal hclosed.measurableSet
    have hΦ_ae : ((covarianceRKHSComapEquiv ν hclosed hnull f : CovarianceRKHS ν₀) : Lp ℝ 2 ν₀)
        =ᵐ[ν₀] fun x ↦ (f : Lp ℝ 2 ν) (x : X) :=
      (lpComapEquivAux ν hclosed hnull).choose_spec f.val
    have hint₀ : Integrable (fun x : X₀ ↦
        ((covarianceRKHSComapEquiv ν hclosed hnull f : CovarianceRKHS ν₀) : Lp ℝ 2 ν₀) x • x)
        ν₀ :=
      memLp_one_iff_integrable.mp
        ((Lp.memLp ((covarianceRKHSComapEquiv ν hclosed hnull f : CovarianceRKHS ν₀) :
          Lp ℝ 2 ν₀)).smul hν₀)
    have hmp : MeasurePreserving (Subtype.val : X₀ → X) ν₀ ν :=
      ⟨hemb.measurable, map_comap_subtypeVal_eq hclosed hnull⟩
    have hrhs : ∫ h : X, (f : Lp ℝ 2 ν) h • h ∂ν =
        ∫ x : X₀, (f : Lp ℝ 2 ν) (x : X) • (x : X) ∂ν₀ :=
      (hmp.integral_comp hemb fun h ↦ (f : Lp ℝ 2 ν) h • h).symm
    rw [covarianceRKHSEmb_apply hν₀, covarianceRKHSEmb_apply hν,
      ← X₀.subtypeL.integral_comp_comm hint₀, hrhs]
    refine integral_congr_ae ?_
    filter_upwards [hΦ_ae] with x hx
    simp only [map_smul, Submodule.coe_subtypeL, Submodule.coe_subtype, hx]
  · have hν₀ : ¬ MemLp (id : X₀ → X₀) 2 ν₀ := mt (memLp_id_iff_comap hclosed hnull).mpr hν
    rw [covarianceRKHSEmb_of_not_memLp hν, covarianceRKHSEmb_of_not_memLp hν₀]; simp

/-- The Cameron–Martin space `CovarianceRKHS γ` of any inner-regular Gaussian measure on an
arbitrary real normed space is separable. -/
theorem IsGaussian.separableSpace_covarianceRKHS_of_innerRegular
    [MeasurableSpace X] [BorelSpace X] (γ : Measure X) [IsGaussian γ] [γ.InnerRegular] :
    TopologicalSpace.SeparableSpace (CovarianceRKHS γ) := by
  obtain ⟨X₀, hclosed, hsep, hnull⟩ := exists_separable_closed_submodule_ae_mem γ
  have _ : TopologicalSpace.SeparableSpace X₀ := hsep
  have _ : SecondCountableTopology X₀ := UniformSpace.secondCountable_of_separable X₀
  have _ : IsFiniteMeasure (γ.comap (Subtype.val : X₀ → X)) :=
    isFiniteMeasure_comap_subtypeVal γ hclosed
  let e := covarianceRKHSComapEquiv γ hclosed hnull
  exact e.symm.surjective.denseRange.separableSpace e.symm.continuous

end RadonConcentration

/-! ### Section 2: Canonical Borel Radon Product Measures -/

private lemma piFinSuccAbove_zero_coe {X Y : Type*} [MeasurableSpace Y] {i : ℕ}
    (p : Y × (Fin i → Y)) (f : Y → X) :
    (fun t : Fin (i + 1) ↦
        f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (i + 1) ↦ Y) 0).symm p t)) =
      Fin.cons (f p.1) (fun t ↦ f (p.2 t)) := by
  ext t
  refine Fin.cases ?_ ?_ t
  · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  · intro j; simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

section RadonPi

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]

private lemma measurableEmbedding_pi_subtypeVal (i : ℕ)
    [MeasurableSpace (Fin i → X)] [BorelSpace (Fin i → X)]
    {X₀ : Submodule ℝ X} (hclosed : IsClosed (X₀ : Set X)) [SecondCountableTopology X₀] :
    MeasurableEmbedding (fun (g : Fin i → X₀) (t : Fin i) ↦ (g t : X)) :=
  (Topology.IsClosedEmbedding.piMap fun _ : Fin i ↦
    Topology.IsClosedEmbedding.subtypeVal hclosed).measurableEmbedding

private lemma pi_subtypeVal_map_eq (ν : Measure X) [IsFiniteMeasure ν] (i : ℕ)
    [MeasurableSpace (Fin i → X)] [BorelSpace (Fin i → X)]
    {X₀ X₁ : Submodule ℝ X} (h0 : IsClosed (X₀ : Set X)) (hs0 : TopologicalSpace.SeparableSpace X₀)
    (hn0 : ν (X₀ : Set X)ᶜ = 0)
    (h1 : IsClosed (X₁ : Set X)) (hs1 : TopologicalSpace.SeparableSpace X₁)
    (hn1 : ν (X₁ : Set X)ᶜ = 0) :
    (Measure.pi (fun _ : Fin i ↦ ν.comap (Subtype.val : X₀ → X))).map (fun f t ↦ (f t : X)) =
      (Measure.pi (fun _ : Fin i ↦ ν.comap (Subtype.val : X₁ → X))).map (fun f t ↦ (f t : X)) := by
  let X₂ : Submodule ℝ X := X₀ ⊓ X₁
  have h2 : IsClosed (X₂ : Set X) := h0.inter h1
  have hn2 : ν (X₂ : Set X)ᶜ = 0 := by
    change ν ((X₀ : Set X) ∩ (X₁ : Set X))ᶜ = 0
    rw [Set.compl_inter]; exact measure_union_null hn0 hn1
  have _ : TopologicalSpace.SeparableSpace X₀ := hs0
  have _ : TopologicalSpace.SeparableSpace X₁ := hs1
  have _ : SecondCountableTopology X₀ := UniformSpace.secondCountable_of_separable X₀
  have _ : SecondCountableTopology X₁ := UniformSpace.secondCountable_of_separable X₁
  have _ : SecondCountableTopology X₂ :=
    (Topology.IsInducing.of_comp (f := fun x : X₂ ↦ (⟨x.val, x.property.1⟩ : X₀))
      (g := Subtype.val) (continuous_subtypeVal.subtype_mk _) continuous_subtypeVal
      Topology.IsInducing.subtypeVal).secondCountableTopology
  have step : ∀ (Y : Submodule ℝ X) (hY : IsClosed (Y : Set X))
      [SecondCountableTopology Y] (hXY : X₂ ≤ Y),
      (Measure.pi (fun _ : Fin i ↦ ν.comap (Subtype.val : X₂ → X))).map (fun f t ↦ (f t : X)) =
        (Measure.pi (fun _ : Fin i ↦ ν.comap (Subtype.val : Y → X))).map (fun f t ↦ (f t : X)) := by
    intro Y hY _ hXY
    let ι : X₂ → Y := fun x ↦ ⟨x.val, hXY x.property⟩
    have hι_cont : Continuous ι := continuous_subtypeVal.subtype_mk _
    have hemb₂ : MeasurableEmbedding (Subtype.val : X₂ → X) :=
      MeasurableEmbedding.subtypeVal h2.measurableSet
    have hembY : MeasurableEmbedding (Subtype.val : Y → X) :=
      MeasurableEmbedding.subtypeVal hY.measurableSet
    have hι_map : (ν.comap (Subtype.val : X₂ → X)).map ι = ν.comap (Subtype.val : Y → X) := by
      ext s hs
      rw [Measure.map_apply hι_cont.measurable hs, hemb₂.comap_apply, hembY.comap_apply]
      have himg : Subtype.val '' (ι ⁻¹' s) = (Subtype.val '' s) ∩ (X₂ : Set X) := by
        ext x; constructor
        · rintro ⟨⟨a, ha⟩, hm, rfl⟩; exact ⟨⟨⟨a, hXY ha⟩, hm, rfl⟩, ha⟩
        · rintro ⟨⟨⟨a, _⟩, hm, rfl⟩, ha⟩; exact ⟨⟨a, ha⟩, hm, rfl⟩
      rw [himg]; exact measure_inter_eq_of_compl_null hn2
    have _ : IsFiniteMeasure (ν.comap (Subtype.val : X₂ → X)) :=
      isFiniteMeasure_comap_subtypeVal ν h2
    have hpi : (Measure.pi (fun _ : Fin i ↦ ν.comap (Subtype.val : X₂ → X))).map
        (fun x t ↦ ι (x t)) = Measure.pi (fun _ : Fin i ↦ ν.comap (Subtype.val : Y → X)) := by
      rw [Measure.pi_map_pi fun _ ↦ hι_cont.measurable.aemeasurable]; simp_rw [hι_map]
    have hcontY : Continuous (fun (f : Fin i → Y) (t : Fin i) ↦ (f t : X)) :=
      continuous_pi fun t ↦ continuous_subtypeVal.comp (continuous_apply t)
    have hcontι : Continuous (fun (x : Fin i → X₂) (t : Fin i) ↦ ι (x t)) :=
      continuous_pi fun t ↦ hι_cont.comp (continuous_apply t)
    rw [← hpi, Measure.map_map hcontY.measurable hcontι.measurable]; rfl
  exact (step X₀ h0 inf_le_left).symm.trans (step X₁ h1 inf_le_right)

/-- Canonical Borel Radon `i`-fold product measure on `Fin i → X` associated with a finite
inner-regular Borel measure `ν` on a real normed space `X`. -/
noncomputable def radonPi (ν : Measure X) [IsFiniteMeasure ν] [ν.InnerRegular] (i : ℕ)
    [MeasurableSpace (Fin i → X)] : Measure (Fin i → X) :=
  let X₀ := (exists_separable_closed_submodule_ae_mem ν).choose
  (Measure.pi (fun _ : Fin i ↦ ν.comap (Subtype.val : X₀ → X))).map (fun f t ↦ (f t : X))

/-- `radonPi ν i` equals the pushforward of `Measure.pi` from any separable closed linear subspace
carrying `ν`. -/
theorem radonPi_eq_map_pi_of_ae_mem (ν : Measure X) [IsFiniteMeasure ν] [ν.InnerRegular] (i : ℕ)
    [MeasurableSpace (Fin i → X)] [BorelSpace (Fin i → X)]
    {X₀ : Submodule ℝ X} (hclosed : IsClosed (X₀ : Set X))
    (hsep : TopologicalSpace.SeparableSpace X₀) (hnull : ν (X₀ : Set X)ᶜ = 0) :
    radonPi ν i =
      (Measure.pi (fun _ : Fin i ↦ ν.comap (Subtype.val : X₀ → X))).map (fun f t ↦ (f t : X)) :=
  let h := (exists_separable_closed_submodule_ae_mem ν).choose_spec
  pi_subtypeVal_map_eq ν i h.1 h.2.1 h.2.2 hclosed hsep hnull

/-- `radonPi ν i` is a finite measure whenever `ν` is finite and inner regular. -/
instance instIsFiniteMeasureRadonPi (ν : Measure X) [IsFiniteMeasure ν] [ν.InnerRegular] (i : ℕ)
    [MeasurableSpace (Fin i → X)] [BorelSpace (Fin i → X)] : IsFiniteMeasure (radonPi ν i) := by
  obtain ⟨X₀, hclosed, hsep, hnull⟩ := exists_separable_closed_submodule_ae_mem ν
  rw [radonPi_eq_map_pi_of_ae_mem ν i hclosed hsep hnull]
  have _ := isFiniteMeasure_comap_subtypeVal ν hclosed
  exact Measure.isFiniteMeasure_map _ _

/-- `radonPi ν i` is a probability measure whenever `ν` is an inner-regular probability measure. -/
instance instIsProbabilityMeasureRadonPi (ν : Measure X) [IsProbabilityMeasure ν] [ν.InnerRegular]
    (i : ℕ) [MeasurableSpace (Fin i → X)] [BorelSpace (Fin i → X)] :
    IsProbabilityMeasure (radonPi ν i) := by
  obtain ⟨X₀, hclosed, hsep, hnull⟩ := exists_separable_closed_submodule_ae_mem ν
  rw [radonPi_eq_map_pi_of_ae_mem ν i hclosed hsep hnull]
  have _ := isProbabilityMeasure_comap_subtypeVal ν hclosed hnull
  have hcont : Continuous (fun (f : Fin i → X₀) (t : Fin i) ↦ (f t : X)) :=
    continuous_pi fun t ↦ continuous_subtypeVal.comp (continuous_apply t)
  exact Measure.isProbabilityMeasure_map_iff hcont.measurable.aemeasurable |>.mpr inferInstance

/-- On a Banach space `X`, `radonPi ν i` is inner regular (Radon). -/
instance instInnerRegularRadonPi [CompleteSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    [ν.InnerRegular] (i : ℕ) [MeasurableSpace (Fin i → X)] [BorelSpace (Fin i → X)] :
    (radonPi ν i).InnerRegular := by
  obtain ⟨X₀, hclosed, hsep, hnull⟩ := exists_separable_closed_submodule_ae_mem ν
  rw [radonPi_eq_map_pi_of_ae_mem ν i hclosed hsep hnull]
  have _ : CompleteSpace X₀ := hclosed.completeSpace_coe
  have _ : TopologicalSpace.SeparableSpace X₀ := hsep
  have _ : SecondCountableTopology X₀ := UniformSpace.secondCountable_of_separable X₀
  have _ := isFiniteMeasure_comap_subtypeVal ν hclosed
  exact Measure.InnerRegular.map_of_continuous
    (continuous_pi fun t ↦ continuous_subtypeVal.comp (continuous_apply t))

/-- When `X` is second-countable, `radonPi ν i` coincides with Mathlib's `Measure.pi`. -/
theorem radonPi_eq_measurePi [SecondCountableTopology X] (ν : Measure X) [IsFiniteMeasure ν]
    [ν.InnerRegular] (i : ℕ) :
    radonPi ν i = Measure.pi (fun _ : Fin i ↦ ν) := by
  have htop_closed : IsClosed ((⊤ : Submodule ℝ X) : Set X) := isClosed_univ
  have hind : Topology.IsInducing (Subtype.val : (⊤ : Submodule ℝ X) → X) :=
    Topology.IsInducing.subtypeVal
  have _ : SecondCountableTopology (⊤ : Submodule ℝ X) := hind.secondCountableTopology
  have htop_sep : TopologicalSpace.SeparableSpace (⊤ : Submodule ℝ X) := inferInstance
  have htop_null : ν ((⊤ : Submodule ℝ X) : Set X)ᶜ = 0 := by simp
  rw [radonPi_eq_map_pi_of_ae_mem ν i htop_closed htop_sep htop_null]
  have _ := isFiniteMeasure_comap_subtypeVal ν htop_closed
  rw [Measure.pi_map_pi fun _ ↦ continuous_subtypeVal.measurable.aemeasurable]
  simp_rw [map_comap_subtypeVal_eq htop_closed htop_null]

/-- At order `0`, `radonPi ν 0` is the Dirac measure at `Fin.elim0`. -/
theorem radonPi_zero (ν : Measure X) [IsFiniteMeasure ν] [ν.InnerRegular]
    [MeasurableSpace (Fin 0 → X)] [BorelSpace (Fin 0 → X)] :
    radonPi ν 0 = Measure.dirac Fin.elim0 := by
  obtain ⟨X₀, hclosed, hsep, hnull⟩ := exists_separable_closed_submodule_ae_mem ν
  rw [radonPi_eq_map_pi_of_ae_mem ν 0 hclosed hsep hnull]
  have _ := isFiniteMeasure_comap_subtypeVal ν hclosed
  have hcont : Continuous (fun (f : Fin 0 → X₀) (t : Fin 0) ↦ (f t : X)) :=
    continuous_pi fun t ↦ Fin.elim0 t
  ext s hs
  rw [Measure.map_apply hcont.measurable hs, Measure.dirac_apply' _ hs]
  have heq : ∀ f : Fin 0 → X₀, (fun t : Fin 0 ↦ (f t : X)) = Fin.elim0 :=
    fun _ ↦ funext fun t ↦ Fin.elim0 t
  by_cases h0 : Fin.elim0 ∈ s
  · have hpre : (fun (f : Fin 0 → X₀) (t : Fin 0) ↦ (f t : X)) ⁻¹' s = Set.univ :=
      Set.eq_univ_of_forall fun f ↦ by rw [Set.mem_preimage, heq f]; exact h0
    rw [hpre, Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty,
      Set.indicator_of_mem h0, Pi.one_apply]
  · have hpre : (fun (f : Fin 0 → X₀) (t : Fin 0) ↦ (f t : X)) ⁻¹' s = ∅ :=
      Set.eq_empty_of_forall_notMem fun f hf ↦ h0 (by rwa [Set.mem_preimage, heq f] at hf)
    rw [hpre, measure_empty, Set.indicator_of_notMem h0]

/-- Tonelli splitting of `radonPi ν (i + 1)` via `Fin.cons` for measurable `ℝ≥0∞`-valued
functions. -/
theorem lintegral_radonPi_succ (ν : Measure X) [IsFiniteMeasure ν] [ν.InnerRegular] (i : ℕ)
    [MeasurableSpace (Fin i → X)] [BorelSpace (Fin i → X)]
    [MeasurableSpace (Fin (i + 1) → X)] [BorelSpace (Fin (i + 1) → X)]
    {f : (Fin (i + 1) → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂radonPi ν (i + 1) = ∫⁻ y, (∫⁻ z, f (Fin.cons y z) ∂radonPi ν i) ∂ν := by
  obtain ⟨X₀, hclosed, hsep, hnull⟩ := exists_separable_closed_submodule_ae_mem ν
  have _ := isFiniteMeasure_comap_subtypeVal ν hclosed
  have _ : TopologicalSpace.SeparableSpace X₀ := hsep
  have _ : SecondCountableTopology X₀ := UniformSpace.secondCountable_of_separable X₀
  have hci : Continuous (fun (g : Fin i → X₀) (t : Fin i) ↦ (g t : X)) :=
    continuous_pi fun t ↦ continuous_subtypeVal.comp (continuous_apply t)
  have hcs : Continuous (fun (g : Fin (i + 1) → X₀) (t : Fin (i + 1)) ↦ (g t : X)) :=
    continuous_pi fun t ↦ continuous_subtypeVal.comp (continuous_apply t)
  have hmp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (i + 1) ↦ ν.comap (Subtype.val : X₀ → X)) 0).symm
  rw [radonPi_eq_map_pi_of_ae_mem ν (i + 1) hclosed hsep hnull, lintegral_map hf hcs.measurable,
    ← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [show ∀ a : X₀ × (Fin i → X₀),
      (fun t : Fin (i + 1) ↦
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (i + 1) ↦ X₀) 0).symm a t : X)) =
        Fin.cons (a.1 : X) (fun t ↦ (a.2 t : X)) from
      fun a ↦ piFinSuccAbove_zero_coe a (Subtype.val : X₀ → X)]
  have hmp_prod : Measurable (fun p : X × (Fin i → X₀) ↦
      f (Fin.cons p.1 (fun t ↦ (p.2 t : X)))) :=
    hf.comp (continuous_pi fun t ↦ Fin.cases continuous_fst
      (fun j ↦ continuous_subtypeVal.comp ((continuous_apply j).comp continuous_snd)) t).measurable
  have hme_prod :
      Measurable (fun p : X₀ × (Fin i → X₀) ↦ f (Fin.cons (p.1 : X) (fun t ↦ (p.2 t : X)))) :=
    hmp_prod.comp (continuous_subtypeVal.prodMap continuous_id).measurable
  rw [lintegral_prod _ hme_prod.aemeasurable]
  have hinner : ∀ y : X,
      ∫⁻ z : Fin i → X₀, f (Fin.cons y (fun t ↦ (z t : X)))
        ∂Measure.pi (fun _ ↦ ν.comap (Subtype.val : X₀ → X)) =
        ∫⁻ z : Fin i → X, f (Fin.cons y z) ∂radonPi ν i := fun y ↦ by
    rw [radonPi_eq_map_pi_of_ae_mem ν i hclosed hsep hnull]
    exact (lintegral_map (hf.comp (continuous_pi fun t ↦
      Fin.cases continuous_const (fun j ↦ continuous_apply j) t).measurable) hci.measurable).symm
  have hemb : MeasurableEmbedding (Subtype.val : X₀ → X) :=
    MeasurableEmbedding.subtypeVal hclosed.measurableSet
  have h_eq := lintegral_map (μ := ν.comap (Subtype.val : X₀ → X))
    (Measurable.lintegral_prod_right'
      (ν := Measure.pi fun _ : Fin i ↦ ν.comap (Subtype.val : X₀ → X)) hmp_prod)
    hemb.measurable
  rw [map_comap_subtypeVal_eq hclosed hnull] at h_eq
  simpa only [hinner] using h_eq.symm

private lemma integral_radonPi_succ_and_integrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ν : Measure X) [IsFiniteMeasure ν] [ν.InnerRegular] (i : ℕ)
    [MeasurableSpace (Fin i → X)] [BorelSpace (Fin i → X)]
    [MeasurableSpace (Fin (i + 1) → X)] [BorelSpace (Fin (i + 1) → X)]
    {f : (Fin (i + 1) → X) → E} (hf : Integrable f (radonPi ν (i + 1))) :
    (∫ x, f x ∂radonPi ν (i + 1) = ∫ y, (∫ z, f (Fin.cons y z) ∂radonPi ν i) ∂ν) ∧
      Integrable (fun y : X ↦ ∫ z : Fin i → X, f (Fin.cons y z) ∂radonPi ν i) ν := by
  obtain ⟨X₀, hclosed, hsep, hnull⟩ := exists_separable_closed_submodule_ae_mem ν
  let ν₀ := ν.comap (Subtype.val : X₀ → X)
  have _ := isFiniteMeasure_comap_subtypeVal ν hclosed
  have _ : TopologicalSpace.SeparableSpace X₀ := hsep
  have _ : SecondCountableTopology X₀ := UniformSpace.secondCountable_of_separable X₀
  have hci : Continuous (fun (g : Fin i → X₀) (t : Fin i) ↦ (g t : X)) :=
    continuous_pi fun t ↦ continuous_subtypeVal.comp (continuous_apply t)
  have hcs : Continuous (fun (g : Fin (i + 1) → X₀) (t : Fin (i + 1)) ↦ (g t : X)) :=
    continuous_pi fun t ↦ continuous_subtypeVal.comp (continuous_apply t)
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (i + 1) ↦ ν₀) 0).symm
  rw [radonPi_eq_map_pi_of_ae_mem ν (i + 1) hclosed hsep hnull] at hf ⊢
  have hcons : ∀ a : X₀ × (Fin i → X₀),
      (fun t : Fin (i + 1) ↦
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (i + 1) ↦ X₀) 0).symm a t : X)) =
        Fin.cons (a.1 : X) (fun t ↦ (a.2 t : X)) :=
    fun a ↦ piFinSuccAbove_zero_coe a (Subtype.val : X₀ → X)
  have hf_comp : Integrable (fun p : X₀ × (Fin i → X₀) ↦
      f (Fin.cons (p.1 : X) (fun t ↦ (p.2 t : X)))) (ν₀.prod (Measure.pi (fun _ ↦ ν₀))) := by
    have hf₀ := (integrable_map_measure hf.aestronglyMeasurable hcs.measurable.aemeasurable).mp hf
    exact (hmp.integrable_comp_of_integrable hf₀).congr (ae_of_all _ fun a ↦ congrArg f (hcons a))
  have hemb_i := measurableEmbedding_pi_subtypeVal i hclosed
  have hinner_ae : ∀ᵐ y : X₀ ∂ν₀,
      ∫ z : Fin i → X₀, f (Fin.cons (y : X) (fun t ↦ (z t : X))) ∂Measure.pi (fun _ ↦ ν₀) =
        ∫ z : Fin i → X, f (Fin.cons (y : X) z) ∂radonPi ν i := by
    filter_upwards [hf_comp.prod_right_ae] with y hy
    rw [radonPi_eq_map_pi_of_ae_mem ν i hclosed hsep hnull]
    have hme_y : AEStronglyMeasurable
        (fun z : Fin i → X ↦ f (Fin.cons (y : X) z))
        (Measure.map (fun (g : Fin i → X₀) (t : Fin i) ↦ (g t : X)) (Measure.pi fun _ ↦ ν₀)) :=
      hemb_i.aestronglyMeasurable_map_iff.mpr hy.aestronglyMeasurable
    exact (integral_map hci.measurable.aemeasurable hme_y).symm
  have hemb : MeasurableEmbedding (Subtype.val : X₀ → X) :=
    MeasurableEmbedding.subtypeVal hclosed.measurableSet
  have h_int_map : Integrable (fun y : X ↦ ∫ z : Fin i → X, f (Fin.cons y z) ∂radonPi ν i)
      (Measure.map (Subtype.val : X₀ → X) ν₀) :=
    hemb.integrable_map_iff.mpr (hf_comp.integral_prod_left.congr hinner_ae)
  refine ⟨?_, by rwa [map_comap_subtypeVal_eq hclosed hnull] at h_int_map⟩
  rw [integral_map hcs.measurable.aemeasurable hf.aestronglyMeasurable, ← hmp.integral_comp']
  simp_rw [hcons]
  rw [integral_prod _ hf_comp, integral_congr_ae hinner_ae]
  have h_eq := integral_map hemb.measurable.aemeasurable h_int_map.aestronglyMeasurable
  rw [map_comap_subtypeVal_eq hclosed hnull] at h_eq
  exact h_eq.symm

/-- Fubini splitting of `radonPi ν (i + 1)` via `Fin.cons` for Bochner-integrable functions. -/
theorem integral_radonPi_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure X) [IsFiniteMeasure ν] [ν.InnerRegular] (i : ℕ)
    [MeasurableSpace (Fin i → X)] [BorelSpace (Fin i → X)]
    [MeasurableSpace (Fin (i + 1) → X)] [BorelSpace (Fin (i + 1) → X)]
    {f : (Fin (i + 1) → X) → E} (hf : Integrable f (radonPi ν (i + 1))) :
    ∫ x, f x ∂radonPi ν (i + 1) = ∫ y, (∫ z, f (Fin.cons y z) ∂radonPi ν i) ∂ν :=
  (integral_radonPi_succ_and_integrable ν i hf).1

/-- Integrability of the inner slice integral `y ↦ ∫ z, f (Fin.cons y z) ∂radonPi ν i` for any
Bochner-integrable function `f` on `radonPi ν (i + 1)`. -/
theorem integrable_integral_radonPi_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure X) [IsFiniteMeasure ν] [ν.InnerRegular] (i : ℕ)
    [MeasurableSpace (Fin i → X)] [BorelSpace (Fin i → X)]
    [MeasurableSpace (Fin (i + 1) → X)] [BorelSpace (Fin (i + 1) → X)]
    {f : (Fin (i + 1) → X) → E} (hf : Integrable f (radonPi ν (i + 1))) :
    Integrable (fun y : X ↦ ∫ z : Fin i → X, f (Fin.cons y z) ∂radonPi ν i) ν :=
  (integral_radonPi_succ_and_integrable ν i hf).2

private lemma integrable_radonPi_of_continuous
    (ν : Measure X) [IsFiniteMeasure ν] [ν.InnerRegular] (i : ℕ)
    [MeasurableSpace (Fin i → X)] [BorelSpace (Fin i → X)]
    {f : (Fin i → X) → ℝ} (hf : Continuous f)
    (h : ∀ X₀ : Submodule ℝ X, IsClosed (X₀ : Set X) → ν (X₀ : Set X)ᶜ = 0 →
      ∀ [TopologicalSpace.SeparableSpace X₀] [SecondCountableTopology X₀]
        [IsFiniteMeasure (ν.comap (Subtype.val : X₀ → X))],
      Integrable (fun g : Fin i → X₀ ↦ f (fun t ↦ (g t : X)))
        (Measure.pi fun _ : Fin i ↦ ν.comap (Subtype.val : X₀ → X))) :
    Integrable f (radonPi ν i) := by
  obtain ⟨X₀, hclosed, hsep, hnull⟩ := exists_separable_closed_submodule_ae_mem ν
  have _ := isFiniteMeasure_comap_subtypeVal ν hclosed
  have _ : TopologicalSpace.SeparableSpace X₀ := hsep
  have _ : SecondCountableTopology X₀ := UniformSpace.secondCountable_of_separable X₀
  have hcont : Continuous (fun (g : Fin i → X₀) (t : Fin i) ↦ (g t : X)) :=
    continuous_pi fun t ↦ continuous_subtypeVal.comp (continuous_apply t)
  rw [radonPi_eq_map_pi_of_ae_mem ν i hclosed hsep hnull,
    integrable_map_measure hf.aestronglyMeasurable hcont.measurable.aemeasurable]
  exact h X₀ hclosed hnull

/-- Mixed-moment integrability on `radonPi ν i`: if each factor `‖·‖ ^ (k t)` is `ν`-integrable,
then the product `∏ t, ‖x t‖ ^ (k t)` is integrable with respect to `radonPi ν i`. -/
theorem integrable_prod_norm_pow_radonPi (ν : Measure X) [IsFiniteMeasure ν] [ν.InnerRegular]
    (i : ℕ) [MeasurableSpace (Fin i → X)] [BorelSpace (Fin i → X)]
    (k : Fin i → ℕ) (hk : ∀ t : Fin i, Integrable (fun h : X ↦ ‖h‖ ^ k t) ν) :
    Integrable (fun x : Fin i → X ↦ ∏ t : Fin i, ‖x t‖ ^ k t) (radonPi ν i) := by
  refine integrable_radonPi_of_continuous ν i (by fun_prop) fun X₀ hclosed hnull _ _ _ ↦ ?_
  refine Integrable.fintype_prod (f := fun (t : Fin i) (x : X₀) ↦ ‖(x : X)‖ ^ k t) fun t ↦ ?_
  have hkt := hk t
  rw [← map_comap_subtypeVal_eq hclosed hnull] at hkt
  exact (integrable_map_measure (continuous_norm.pow (k t)).aestronglyMeasurable
    (MeasurableEmbedding.subtypeVal hclosed.measurableSet).measurable.aemeasurable).mp hkt

/-- Real-exponent product-norm integrability on `radonPi ν i`: if `MemLp id (ENNReal.ofReal p) ν`
for `0 < p`, then `(∏ t, ‖x t‖) ^ p` is integrable with respect to `radonPi ν i`. -/
theorem integrable_prod_norm_rpow_radonPi (ν : Measure X) [IsFiniteMeasure ν] [ν.InnerRegular]
    (i : ℕ) [MeasurableSpace (Fin i → X)] [BorelSpace (Fin i → X)]
    {p : ℝ} (hp : 0 < p) (hν : MemLp (id : X → X) (ENNReal.ofReal p) ν) :
    Integrable (fun x : Fin i → X ↦ (∏ t : Fin i, ‖x t‖) ^ p) (radonPi ν i) := by
  have hprod_cont : Continuous (fun x : Fin i → X ↦ (∏ t : Fin i, ‖x t‖) ^ p) :=
    (continuous_finsetProd Finset.univ fun t _ ↦
      continuous_norm.comp (continuous_apply t)).rpow_const fun _ ↦ Or.inr hp.le
  refine integrable_radonPi_of_continuous ν i hprod_cont fun X₀ hclosed hnull _ _ _ ↦ ?_
  have hν₀ : MemLp (X₀.subtypeL : X₀ → X) (ENNReal.ofReal p)
      (ν.comap (Subtype.val : X₀ → X)) := by
    rw [← map_comap_subtypeVal_eq hclosed hnull] at hν
    exact (MeasurableEmbedding.subtypeVal hclosed.measurableSet).memLp_map_measure_iff.mp hν
  have hfac : ∀ _ : Fin i,
      Integrable (fun x : X₀ ↦ ‖(x : X)‖ ^ p) (ν.comap (Subtype.val : X₀ → X)) := fun _ ↦
    (hν₀.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).congr
      (ae_of_all _ fun x ↦ by rw [ENNReal.toReal_ofReal hp.le]; rfl)
  refine (Integrable.fintype_prod hfac).congr (ae_of_all _ fun g ↦ ?_)
  exact Real.finsetProd_rpow Finset.univ (fun t ↦ ‖(g t : X)‖) (fun _ _ ↦ norm_nonneg _) p

/-- Any continuous multilinear map `L : ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ X) Y` belongs
to `MemLp L p (radonPi ν i)` whenever `MemLp id p ν` (`p ≠ ∞`). -/
theorem memLp_multilinear_radonPi {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ν : Measure X) [IsFiniteMeasure ν] [ν.InnerRegular] (i : ℕ)
    [MeasurableSpace (Fin i → X)] [BorelSpace (Fin i → X)]
    {p : ℝ≥0∞} (hp : p ≠ ∞) (hν : MemLp (id : X → X) p ν)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ X) Y) :
    MemLp (fun x : Fin i → X ↦ L x) p (radonPi ν i) := by
  obtain ⟨X₀, hclosed, hsep, hnull⟩ := exists_separable_closed_submodule_ae_mem ν
  let ν₀ := ν.comap (Subtype.val : X₀ → X)
  have _ := isFiniteMeasure_comap_subtypeVal ν hclosed
  have _ : TopologicalSpace.SeparableSpace X₀ := hsep
  have _ : SecondCountableTopology X₀ := UniformSpace.secondCountable_of_separable X₀
  have hcont : Continuous (fun (g : Fin i → X₀) (t : Fin i) ↦ (g t : X)) :=
    continuous_pi fun t ↦ continuous_subtypeVal.comp (continuous_apply t)
  have hL_cont : Continuous (fun g : Fin i → X₀ ↦ L (fun t ↦ (g t : X))) := L.cont.comp hcont
  rw [radonPi_eq_map_pi_of_ae_mem ν i hclosed hsep hnull,
    (measurableEmbedding_pi_subtypeVal i hclosed).memLp_map_measure_iff]
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff.mpr ⟨hL_cont.aestronglyMeasurable, measure_lt_top _ _⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  change MemLp (fun g : Fin i → X₀ ↦ L (fun t ↦ (g t : X))) p (Measure.pi fun _ ↦ ν₀)
  rw [← memLp_norm_rpow_iff (q := p) hL_cont.aestronglyMeasurable hp0 hp,
    ENNReal.div_self hp0 hp, memLp_one_iff_integrable]
  have hν₀ : MemLp (X₀.subtypeL : X₀ → X) p ν₀ := by
    rw [← map_comap_subtypeVal_eq hclosed hnull] at hν
    exact (MeasurableEmbedding.subtypeVal hclosed.measurableSet).memLp_map_measure_iff.mp hν
  have hfac : ∀ _ : Fin i, Integrable (fun x : X₀ ↦ ‖(x : X)‖ ^ p.toReal) ν₀ :=
    fun _ ↦ hν₀.integrable_norm_rpow hp0 hp
  have hprod : Integrable (fun g : Fin i → X₀ ↦
      ‖L‖ ^ p.toReal * ∏ t : Fin i, ‖(g t : X)‖ ^ p.toReal) (Measure.pi fun _ ↦ ν₀) :=
    (Integrable.fintype_prod hfac).const_mul (‖L‖ ^ p.toReal)
  refine hprod.mono' (hL_cont.norm.rpow_const fun _ ↦ Or.inr hp_pos.le).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  have hprod_eq : ∀ s : Finset (Fin i),
      ∏ t ∈ s, ‖(g t : X)‖ ^ p.toReal = (∏ t ∈ s, ‖(g t : X)‖) ^ p.toReal := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [Real.one_rpow]
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, ih,
        ← Real.mul_rpow (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hprod_eq Finset.univ,
    ← Real.mul_rpow (norm_nonneg L) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (L.le_opNorm _) hp_pos.le

end RadonPi

end ProbabilityTheory
