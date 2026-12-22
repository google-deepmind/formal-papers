/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Compact-Interval Antisymmetric Bogovskii Kernel

Core kernel definitions, smoothness, compact support, and exact divergence identity for the
antisymmetric Bogovskii integral operator on domains star-shaped with respect to an open ball:
```
  A(f, g)(x) = ∫_{s ∈ [0,1]} (1 + s)^{d-1} ∫ g(z) • (f((1 + s)•x - s•z) • (z - x)) dz ds
  B_ω f(x)   = A(f, ω)(x) - A(ω, f)(x).
```

## Main declarations

* `TauCeti.PDE.IsStarShapedWrtBall`: star-shapedness of a domain with respect to an open ball.
* `TauCeti.PDE.denseRange_testFunctionLpₗ`: density of test functions in `L²(U)`.
* `TauCeti.PDE.bogovskiiA`, `TauCeti.PDE.bogovskiiOp`, `TauCeti.PDE.bogovskiiT`: kernel operators.
* `TauCeti.PDE.trace_fderiv_bogovskiiOp`: exact divergence identity
  `div (B_ω f) = f * (∫ ω) - ω * (∫ f)`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Interval NNReal Real

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- A set `U ⊆ ℝ^d` is **star-shaped with respect to the open ball** `ball x₀ r₀` if `0 < r₀`,
`ball x₀ r₀ ⊆ U`, and every closed line segment from a point of `U` to a point of `ball x₀ r₀`
lies in `U`. -/
def IsStarShapedWrtBall {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (r₀ : ℝ) : Prop :=
  0 < r₀ ∧ ball x₀ r₀ ⊆ U ∧
    ∀ y ∈ U, ∀ z ∈ ball x₀ r₀, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • y + t • z ∈ U

lemma isStarShapedWrtBall_iff {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ} :
    IsStarShapedWrtBall U x₀ r₀ ↔
      0 < r₀ ∧ ball x₀ r₀ ⊆ U ∧
        ∀ y ∈ U, ∀ z ∈ ball x₀ r₀, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • y + t • z ∈ U :=
  Iff.rfl

lemma IsStarShapedWrtBall.pos {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ} (h : IsStarShapedWrtBall U x₀ r₀) : 0 < r₀ :=
  h.1

lemma IsStarShapedWrtBall.ball_subset {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ} (h : IsStarShapedWrtBall U x₀ r₀) :
    ball x₀ r₀ ⊆ U :=
  h.2.1

lemma IsStarShapedWrtBall.seg_mem {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ} (h : IsStarShapedWrtBall U x₀ r₀)
    {y z : EuclideanSpace ℝ (Fin d)} (hy : y ∈ U) (hz : z ∈ ball x₀ r₀)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • y + t • z ∈ U :=
  h.2.2 y hy z hz t ht

/-- Smooth compactly supported test functions are dense in `L²(U)` on any open `U ⊆ ℝ^d`. -/
theorem denseRange_testFunctionLpₗ {d : ℕ} (U : Opens (EuclideanSpace ℝ (Fin d))) :
    DenseRange (testFunctionLpₗ (volume : Measure (EuclideanSpace ℝ (Fin d))) U 2) := by
  have hval : DenseRange (W1p0.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (Omega := U) (p := 2)) := W1p0.denseRange_valueL_two
  have hcomp : DenseRange ((W1p0.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (Omega := U) (p := 2)) ∘
      fun φ : 𝓓(U, ℝ) ↦
        (⟨W1p.ofTestFunctionₗ volume U 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ :
          W1p0 volume U 2)) := by
    have hrange : DenseRange (fun φ : 𝓓(U, ℝ) ↦
        (⟨W1p.ofTestFunctionₗ volume U 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ :
          W1p0 volume U 2)) := by
      intro u
      rw [closure_subtype]
      have hu : (u : W1p volume U 2) ∈ (w1p0Submodule volume U 2 : Set (W1p volume U 2)) :=
          u.property
      rw [coe_w1p0Submodule] at hu
      simpa [← Set.range_comp, Function.comp_def] using hu
    exact hval.comp hrange W1p0.valueL.continuous
  refine hcomp.mono ?_
  rintro _ ⟨φ, rfl⟩
  exact ⟨φ, by simp [Function.comp_apply, W1p.value_ofTestFunctionₗ]⟩

/-! ### 1. Compact-parameter integral smoothness and differentiation -/

section ParametricHelpers

variable {E P G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma integral_eq_subtype_comap {K : Set P} (hK : IsCompact K) (μ : Measure P)
    {H : P → G} (hsupp : ∀ z ∉ K, H z = 0) :
    ∫ z, H z ∂μ = ∫ y : K, H (y : P) ∂(Measure.comap (Subtype.val : K → P) μ) := by
  have hemb : MeasurableEmbedding (Subtype.val : K → P) :=
    MeasurableEmbedding.subtypeVal hK.measurableSet
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← map_comap_subtypeVal hK.measurableSet μ, hemb.integral_map]

lemma isFiniteMeasure_comap_compact {K : Set P} (hK : IsCompact K)
    (μ : Measure P) [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasure (Measure.comap (Subtype.val : K → P) μ) := by
  constructor
  have h1 : (Measure.comap (Subtype.val : K → P) μ) univ =
      (Measure.map (Subtype.val : K → P) (Measure.comap (Subtype.val : K → P) μ)) univ := by
    rw [Measure.map_apply (MeasurableEmbedding.subtypeVal hK.measurableSet).measurable
      MeasurableSet.univ, preimage_univ]
  rw [h1, map_comap_subtypeVal hK.measurableSet, Measure.restrict_apply_univ]
  exact hK.measure_lt_top

private lemma integrable_comap_tsupport {μ : Measure P} [IsFiniteMeasureOnCompacts μ]
    {g : P → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Integrable (fun y : tsupport g ↦ g y) (Measure.comap (Subtype.val : tsupport g → P) μ) := by
  have : CompactSpace (tsupport g) := isCompact_iff_compactSpace.mp hg_supp
  have : IsFiniteMeasure (Measure.comap (Subtype.val : tsupport g → P) μ) :=
    isFiniteMeasure_comap_compact hg_supp μ
  exact (hg_cont.comp continuous_subtypeVal).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integral_compact_smul_eq_comap {μ : Measure P}
    {g : P → ℝ} (hg_supp : HasCompactSupport g) (H : P → G) :
    ∫ z, g z • H z ∂μ =
      ∫ y : tsupport g, g y • H (y : P) ∂(Measure.comap (Subtype.val : tsupport g → P) μ) :=
  integral_eq_subtype_comap hg_supp μ fun z hz ↦ by
    rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]

variable [NormedSpace ℝ P]

lemma contDiff_integral_compact_smul {μ : Measure P} [IsFiniteMeasureOnCompacts μ]
    {g : P → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    {F : E × P → G} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x ↦ ∫ z, g z • F (x, z) ∂μ) := by
  have : CompactSpace (tsupport g) := isCompact_iff_compactSpace.mp hg_supp
  rw [show (fun x ↦ ∫ z, g z • F (x, z) ∂μ) = fun x ↦
        ∫ y : tsupport g, g y • F (x, (y : P))
          ∂(Measure.comap (Subtype.val : tsupport g → P) μ) from
      funext fun x ↦ integral_compact_smul_eq_comap hg_supp (fun z ↦ F (x, z))]
  exact contDiffOn_univ.mp (TauCeti.contDiffOn_integral_smul_of_contDiffOn (W := univ) (U := univ)
    (integrable_comap_tsupport hg_cont hg_supp) continuous_subtypeVal isOpen_univ hF.contDiffOn
    (fun _ _ _ ↦ trivial))

lemma hasFDerivAt_integral_compact_smul {μ : Measure P} [IsFiniteMeasureOnCompacts μ]
    {g : P → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    {F : E × P → G} (hF : ContDiff ℝ ∞ F) (x₀ : E) :
    HasFDerivAt (fun x ↦ ∫ z, g z • F (x, z) ∂μ)
      (∫ z, g z • fderiv ℝ (fun x ↦ F (x, z)) x₀ ∂μ) x₀ := by
  have : CompactSpace (tsupport g) := isCompact_iff_compactSpace.mp hg_supp
  rw [show (fun x ↦ ∫ z, g z • F (x, z) ∂μ) = fun x ↦
        ∫ y : tsupport g, g y • F (x, (y : P))
          ∂(Measure.comap (Subtype.val : tsupport g → P) μ) from
      funext fun x ↦ integral_compact_smul_eq_comap hg_supp (fun z ↦ F (x, z)),
    integral_compact_smul_eq_comap hg_supp (fun z ↦ fderiv ℝ (fun x ↦ F (x, z)) x₀)]
  exact TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (W := univ)
    (integrable_comap_tsupport hg_cont hg_supp) continuous_subtypeVal isOpen_univ
    (hF.of_le (by simp)).contDiffOn (fun _ ↦ trivial)

private lemma intervalIntegral_unit_eq_subtype (H : ℝ → G) :
    ∫ s in (0 : ℝ)..1, H s =
      ∫ y : Icc (0 : ℝ) 1, (1 : ℝ) • H (y : ℝ)
        ∂(Measure.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ) volume) := by
  have hemb : MeasurableEmbedding (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Icc
  simp_rw [one_smul]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← map_comap_subtypeVal measurableSet_Icc volume, hemb.integral_map]

lemma contDiff_intervalIntegral_unit {F : E × ℝ → G} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x ↦ ∫ s in (0 : ℝ)..1, F (x, s)) := by
  have hK : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp hK
  have : IsFiniteMeasure (Measure.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ) volume) :=
    isFiniteMeasure_comap_compact hK volume
  have heq : (fun x ↦ ∫ s in (0 : ℝ)..1, F (x, s)) =
      fun x ↦ ∫ y : Icc (0 : ℝ) 1, (1 : ℝ) • F (x, (y : ℝ))
        ∂(Measure.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ) volume) :=
    funext fun x ↦ intervalIntegral_unit_eq_subtype (fun s ↦ F (x, s))
  rw [heq]
  exact contDiffOn_univ.mp (TauCeti.contDiffOn_integral_smul_of_contDiffOn (W := univ) (U := univ)
    (integrable_const (1 : ℝ)) continuous_subtypeVal isOpen_univ hF.contDiffOn
    (fun _ _ _ ↦ trivial))

lemma hasFDerivAt_intervalIntegral_unit {F : E × ℝ → G} (hF : ContDiff ℝ ∞ F) (x₀ : E) :
    HasFDerivAt (fun x ↦ ∫ s in (0 : ℝ)..1, F (x, s))
      (∫ s in (0 : ℝ)..1, fderiv ℝ (fun x ↦ F (x, s)) x₀) x₀ := by
  have hK : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp hK
  have : IsFiniteMeasure (Measure.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ) volume) :=
    isFiniteMeasure_comap_compact hK volume
  have heq₁ : (fun x ↦ ∫ s in (0 : ℝ)..1, F (x, s)) =
      fun x ↦ ∫ y : Icc (0 : ℝ) 1, (1 : ℝ) • F (x, (y : ℝ))
        ∂(Measure.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ) volume) :=
    funext fun x ↦ intervalIntegral_unit_eq_subtype (fun s ↦ F (x, s))
  have heq₂ : (∫ s in (0 : ℝ)..1, fderiv ℝ (fun x ↦ F (x, s)) x₀) =
      ∫ y : Icc (0 : ℝ) 1, (1 : ℝ) • fderiv ℝ (fun x ↦ F (x, (y : ℝ))) x₀
        ∂(Measure.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ) volume) :=
    intervalIntegral_unit_eq_subtype (fun s ↦ fderiv ℝ (fun x ↦ F (x, s)) x₀)
  rw [heq₁, heq₂]
  exact TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (W := univ)
    (integrable_const (1 : ℝ)) continuous_subtypeVal isOpen_univ
    (hF.of_le (by simp)).contDiffOn (fun _ ↦ trivial)

lemma iteratedFDeriv_integral_compact_smul {μ : Measure P} [IsFiniteMeasureOnCompacts μ]
    {g : P → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    {F : E × P → G} (hF : ContDiff ℝ ∞ F) (j : ℕ) (x : E) :
    iteratedFDeriv ℝ j (fun x' ↦ ∫ z, g z • F (x', z) ∂μ) x =
      ∫ z, g z • iteratedFDeriv ℝ j (fun x' ↦ F (x', z)) x ∂μ := by
  have : CompactSpace (tsupport g) := isCompact_iff_compactSpace.mp hg_supp
  have : IsFiniteMeasure (Measure.comap (Subtype.val : tsupport g → P) μ) :=
    isFiniteMeasure_comap_compact hg_supp μ
  let f : tsupport g → E → G := fun y x' ↦ g y • F (x', (y : P))
  have hf_smooth : ∀ y : tsupport g, ContDiffOn ℝ ∞ (f y) univ := fun y ↦
    (contDiff_const.smul (hF.comp (contDiff_id.prodMk contDiff_const))).contDiffOn
  have hsmul_it (k : ℕ) (y : tsupport g) (x' : E) :
      iteratedFDeriv ℝ k (f y) x' = g y • iteratedFDeriv ℝ k (fun z ↦ F (z, (y : P))) x' := by
    have hcd : ContDiffAt ℝ k (fun z ↦ F (z, (y : P))) x' :=
      ((hF.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)).contDiffAt
    exact iteratedFDeriv_const_smul_apply (f := fun z ↦ F (z, (y : P))) hcd
  have hjets : ∀ k : ℕ, ContinuousOn (fun p : tsupport g × E ↦ iteratedFDeriv ℝ k (f p.1) p.2)
      (univ ×ˢ univ) := by
    intro k
    have heq : (fun p : tsupport g × E ↦ iteratedFDeriv ℝ k (f p.1) p.2) =
        fun p : tsupport g × E ↦ g p.1 •
          ((iteratedFDeriv ℝ k F (p.2, (p.1 : P))).compContinuousLinearMap
            (fun _ ↦ ContinuousLinearMap.inl ℝ E P)) := by
      funext ⟨y, x'⟩
      rw [hsmul_it k y x',
        (hF.contDiffAt (x := (x', (y : P)))).iteratedFDeriv_prod_left k (by simp)]
    rw [heq]
    have hc1 : Continuous (fun p : tsupport g × E ↦ g p.1) :=
      hg_cont.comp (continuous_subtypeVal.comp continuous_fst)
    have hc2 : Continuous (fun p : tsupport g × E ↦
        (iteratedFDeriv ℝ k F (p.2, (p.1 : P))).compContinuousLinearMap
          (fun _ ↦ ContinuousLinearMap.inl ℝ E P)) :=
      (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin k ↦ ContinuousLinearMap.inl ℝ E P)).continuous.comp
        ((hF.continuous_iteratedFDeriv (by simp)).comp
          (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst)))
    exact (hc1.smul hc2).continuousOn
  have h1 : (fun x' ↦ ∫ z, g z • F (x', z) ∂μ) =
      fun x' ↦ ∫ y : tsupport g, f y x' ∂(Measure.comap (Subtype.val : tsupport g → P) μ) :=
    funext fun x' ↦ integral_compact_smul_eq_comap hg_supp (fun z ↦ F (x', z))
  have h2 := TauCeti.iteratedFDeriv_integral_of_continuous_jets (μ := Measure.comap
      (Subtype.val : tsupport g → P) μ) isOpen_univ hf_smooth hjets j (mem_univ x)
  rw [h1, h2]
  have h3 : (∫ y : tsupport g, iteratedFDeriv ℝ j (f y) x
        ∂(Measure.comap (Subtype.val : tsupport g → P) μ)) =
      ∫ y : tsupport g, g y • iteratedFDeriv ℝ j (fun x' ↦ F (x', (y : P))) x
        ∂(Measure.comap (Subtype.val : tsupport g → P) μ) := by
    congr 1; funext y; exact hsmul_it j y x
  rw [h3]
  exact (integral_compact_smul_eq_comap hg_supp
    (fun z ↦ iteratedFDeriv ℝ j (fun x' ↦ F (x', z)) x)).symm

end ParametricHelpers

/-! ### 2. The compact-interval antisymmetric Bogovskii operator -/

section CoreOperator

variable {d : ℕ}

/-- The union of all closed line segments joining points of `K₁` to points of `K₂`. -/
def segJoin (K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ ↦
    (1 - p.2) • p.1.1 + p.2 • p.1.2) '' ((K₁ ×ˢ K₂) ×ˢ Icc (0 : ℝ) 1)

lemma isCompact_segJoin {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h₁ : IsCompact K₁) (h₂ : IsCompact K₂) :
    IsCompact (segJoin K₁ K₂) :=
  ((h₁.prod h₂).prod isCompact_Icc).image (by fun_prop)

lemma segJoin_comm (K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))) :
    segJoin K₁ K₂ = segJoin K₂ K₁ := by
  ext x
  constructor <;> rintro ⟨⟨⟨y, z⟩, t⟩, ⟨⟨hy, hz⟩, ht⟩, rfl⟩
  · refine ⟨⟨⟨z, y⟩, 1 - t⟩, ⟨⟨hz, hy⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩, ?_⟩
    simp only [sub_sub_cancel]; abel
  · refine ⟨⟨⟨z, y⟩, 1 - t⟩, ⟨⟨hz, hy⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩, ?_⟩
    simp only [sub_sub_cancel]; abel

lemma segJoin_subset_of_isStarShapedWrtBall {U K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hstar : IsStarShapedWrtBall U x₀ r₀) (h₁ : K₁ ⊆ U) (h₂ : K₂ ⊆ ball x₀ r₀) :
    segJoin K₁ K₂ ⊆ U := by
  rintro x ⟨⟨⟨y, z⟩, t⟩, ⟨⟨hy, hz⟩, ht⟩, rfl⟩
  exact hstar.seg_mem (h₁ hy) (h₂ hz) ht

lemma mem_segJoin_of_affine {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    {x z : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hy : (1 + s) • x - s • z ∈ K₁) (hz : z ∈ K₂) :
    x ∈ segJoin K₁ K₂ := by
  have h1s : 0 < 1 + s := by linarith [hs.1]
  have ht0 : 0 ≤ s / (1 + s) := div_nonneg hs.1 h1s.le
  have ht1 : s / (1 + s) ≤ 1 := (div_le_one h1s).2 (by linarith [hs.1])
  refine ⟨⟨⟨(1 + s) • x - s • z, z⟩, s / (1 + s)⟩, ⟨⟨hy, hz⟩, ⟨ht0, ht1⟩⟩, ?_⟩
  dsimp only
  have h1t : 1 - s / (1 + s) = (1 + s)⁻¹ := by field_simp [h1s.ne']; ring
  rw [h1t, smul_sub, smul_smul, inv_mul_cancel₀ h1s.ne', one_smul, smul_smul,
    show (1 + s)⁻¹ * s = s / (1 + s) by ring, sub_add_cancel]

/-- Bilinear compact-interval kernel `A(f, g)` underlying the antisymmetric Bogovskii operator. -/
def bogovskiiA (f g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ s in (0 : ℝ)..1, (1 + s) ^ (d - 1) •
    (∫ z : EuclideanSpace ℝ (Fin d), g z • (f ((1 + s) • x - s • z) • (z - x)))

lemma bogovskiiA_apply (f g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bogovskiiA f g x =
      ∫ s in (0 : ℝ)..1, (1 + s) ^ (d - 1) •
        (∫ z : EuclideanSpace ℝ (Fin d), g z • (f ((1 + s) • x - s • z) • (z - x))) := by
  rfl

/-- Antisymmetric compact-interval Bogovskii operator `B_w f = A(f, w) - A(w, f)`. -/
def bogovskiiOp (w f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  bogovskiiA f w x - bogovskiiA w f x

@[simp]
lemma bogovskiiOp_apply (w f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bogovskiiOp w f x = bogovskiiA f w x - bogovskiiA w f x := by
  rfl

/-- Scalar compact-interval operator `T_ϕ f` occurring in each coordinate of `A(f, w)`. -/
def bogovskiiT (ϕ f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ s in (0 : ℝ)..1, (1 + s) ^ (d - 1) *
    (∫ z : EuclideanSpace ℝ (Fin d), ϕ z * f ((1 + s) • x - s • z))

lemma bogovskiiT_apply (ϕ f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bogovskiiT ϕ f x =
      ∫ s in (0 : ℝ)..1, (1 + s) ^ (d - 1) *
        (∫ z : EuclideanSpace ℝ (Fin d), ϕ z * f ((1 + s) • x - s • z)) := by
  rfl

private lemma contDiff_bogovskiiAffine :
    ContDiff ℝ ∞ (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      (1 + p.1.2) • p.1.1 - p.1.2 • p.2) :=
  ((contDiff_const.add (contDiff_snd.comp contDiff_fst)).smul
    (contDiff_fst.comp contDiff_fst)).sub
    ((contDiff_snd.comp contDiff_fst).smul contDiff_snd)

lemma contDiff_bogovskiiA {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    ContDiff ℝ ∞ (bogovskiiA f g) := by
  have hF : ContDiff ℝ ∞ (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      (1 + p.1.2) ^ (d - 1) • (f ((1 + p.1.2) • p.1.1 - p.1.2 • p.2) • (p.2 - p.1.1))) :=
    ((contDiff_const.add (contDiff_snd.comp contDiff_fst)).pow (d - 1)).smul
      ((hf.comp contDiff_bogovskiiAffine).smul (contDiff_snd.sub (contDiff_fst.comp contDiff_fst)))
  have hinner : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ∫ z : EuclideanSpace ℝ (Fin d), g z • ((1 + p.2) ^ (d - 1) •
        (f ((1 + p.2) • p.1 - p.2 • z) • (z - p.1)))) :=
    contDiff_integral_compact_smul hg_cont hg_supp hF
  have heq : bogovskiiA f g = fun x ↦ ∫ s in (0 : ℝ)..1,
      ∫ z : EuclideanSpace ℝ (Fin d), g z • ((1 + s) ^ (d - 1) •
        (f ((1 + s) • x - s • z) • (z - x))) := by
    funext x
    rw [bogovskiiA_apply]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← integral_smul]
    congr 1; funext z
    rw [smul_comm]
  rw [heq]
  exact contDiff_intervalIntegral_unit hinner

lemma contDiff_bogovskiiT {ϕ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_cont : Continuous ϕ) (hϕ_supp : HasCompactSupport ϕ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (bogovskiiT ϕ f) := by
  have hF : ContDiff ℝ ∞ (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      (1 + p.1.2) ^ (d - 1) * f ((1 + p.1.2) • p.1.1 - p.1.2 • p.2)) :=
    ((contDiff_const.add (contDiff_snd.comp contDiff_fst)).pow (d - 1)).mul
      (hf.comp contDiff_bogovskiiAffine)
  have hinner : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ∫ z : EuclideanSpace ℝ (Fin d),
        ϕ z • ((1 + p.2) ^ (d - 1) * f ((1 + p.2) • p.1 - p.2 • z))) :=
    contDiff_integral_compact_smul hϕ_cont hϕ_supp hF
  have heq : bogovskiiT ϕ f = fun x ↦ ∫ s in (0 : ℝ)..1,
      ∫ z : EuclideanSpace ℝ (Fin d), ϕ z • ((1 + s) ^ (d - 1) * f ((1 + s) • x - s • z)) := by
    funext x
    rw [bogovskiiT_apply]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← integral_const_mul]
    congr 1; funext z
    simp only [smul_eq_mul]; ring
  rw [heq]
  exact contDiff_intervalIntegral_unit hinner

lemma support_bogovskiiA_subset (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    Function.support (bogovskiiA f g) ⊆ segJoin (tsupport f) (tsupport g) := by
  intro x hx
  by_contra hnot
  apply hx
  rw [bogovskiiA_apply, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have hzero : ∀ z : EuclideanSpace ℝ (Fin d),
      g z • (f ((1 + s) • x - s • z) • (z - x)) = 0 := fun z ↦ by
    by_cases hgz : g z = 0
    · rw [hgz, zero_smul]
    · by_cases hfy : f ((1 + s) • x - s • z) = 0
      · rw [hfy, zero_smul, smul_zero]
      · exact (hnot (mem_segJoin_of_affine hs' (subset_tsupport f hfy)
          (subset_tsupport g hgz))).elim
  simp [hzero]

lemma support_bogovskiiT_subset (ϕ f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Function.support (bogovskiiT ϕ f) ⊆ segJoin (tsupport f) (tsupport ϕ) := by
  intro x hx
  by_contra hnot
  apply hx
  rw [bogovskiiT_apply, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have hzero : ∀ z : EuclideanSpace ℝ (Fin d), ϕ z * f ((1 + s) • x - s • z) = 0 := fun z ↦ by
    by_cases hϕz : ϕ z = 0
    · rw [hϕz, zero_mul]
    · by_cases hfy : f ((1 + s) • x - s • z) = 0
      · rw [hfy, mul_zero]
      · exact (hnot (mem_segJoin_of_affine hs' (subset_tsupport f hfy)
          (subset_tsupport ϕ hϕz))).elim
  simp [hzero]

lemma tsupport_bogovskiiA_subset {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_supp : HasCompactSupport f) (hg_supp : HasCompactSupport g) :
    tsupport (bogovskiiA f g) ⊆ segJoin (tsupport f) (tsupport g) :=
  closure_minimal (support_bogovskiiA_subset f g) (isCompact_segJoin hf_supp hg_supp).isClosed

lemma tsupport_bogovskiiT_subset {ϕ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_supp : HasCompactSupport ϕ) (hf_supp : HasCompactSupport f) :
    tsupport (bogovskiiT ϕ f) ⊆ segJoin (tsupport f) (tsupport ϕ) :=
  closure_minimal (support_bogovskiiT_subset ϕ f) (isCompact_segJoin hf_supp hϕ_supp).isClosed

lemma continuous_bogovskiiT_slice {ϕ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_cont : Continuous ϕ) (hϕ_supp : HasCompactSupport ϕ) (hf : Continuous f)
    (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun s : ℝ ↦ (1 + s) ^ (d - 1) *
      ∫ z : EuclideanSpace ℝ (Fin d), ϕ z * f ((1 + s) • x - s • z)) := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := tsupport ϕ
  have : CompactSpace K := isCompact_iff_compactSpace.mp hϕ_supp
  have : IsFiniteMeasure (Measure.comap (Subtype.val : K → EuclideanSpace ℝ (Fin d)) volume) :=
    isFiniteMeasure_comap_compact hϕ_supp volume
  have hϕ_int : Integrable (fun y : K ↦ ϕ y)
      (Measure.comap (Subtype.val : K → EuclideanSpace ℝ (Fin d)) volume) :=
    (hϕ_cont.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (1 + p.1) ^ (d - 1) * f ((1 + p.1) • x - p.1 • p.2)) := by fun_prop
  have heq : (fun s : ℝ ↦ (1 + s) ^ (d - 1) *
        ∫ z : EuclideanSpace ℝ (Fin d), ϕ z * f ((1 + s) • x - s • z)) =
      fun s : ℝ ↦ ∫ y : K, ϕ y • ((1 + s) ^ (d - 1) *
        f ((1 + s) • x - s • (y : EuclideanSpace ℝ (Fin d))))
        ∂(Measure.comap (Subtype.val : K → EuclideanSpace ℝ (Fin d)) volume) := by
    funext s
    rw [← integral_const_mul]
    trans ∫ z : EuclideanSpace ℝ (Fin d), ϕ z • ((1 + s) ^ (d - 1) * f ((1 + s) • x - s • z))
    · congr 1 with z; simp only [smul_eq_mul]; ring
    · exact integral_eq_subtype_comap hϕ_supp volume fun z hz ↦ by
        rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  rw [heq]
  exact continuous_iff_continuousAt.2 fun _ ↦
    TauCeti.continuousAt_integral_smul_of_continuousOn hϕ_int continuous_subtypeVal isOpen_univ
      hF.continuousOn (fun _ ↦ trivial)

lemma continuous_bogovskiiA_slice {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun s : ℝ ↦ (1 + s) ^ (d - 1) •
      ∫ z : EuclideanSpace ℝ (Fin d), g z • (f ((1 + s) • x - s • z) • (z - x))) := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := tsupport g
  have : CompactSpace K := isCompact_iff_compactSpace.mp hg_supp
  have : IsFiniteMeasure (Measure.comap (Subtype.val : K → EuclideanSpace ℝ (Fin d)) volume) :=
    isFiniteMeasure_comap_compact hg_supp volume
  have hg_int : Integrable (fun y : K ↦ g y)
      (Measure.comap (Subtype.val : K → EuclideanSpace ℝ (Fin d)) volume) :=
    (hg_cont.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (1 + p.1) ^ (d - 1) • (f ((1 + p.1) • x - p.1 • p.2) • (p.2 - x))) := by fun_prop
  have heq : (fun s : ℝ ↦ (1 + s) ^ (d - 1) •
      ∫ z : EuclideanSpace ℝ (Fin d), g z • (f ((1 + s) • x - s • z) • (z - x))) =
      fun s : ℝ ↦ ∫ y : K, g y • ((1 + s) ^ (d - 1) •
        (f ((1 + s) • x - s • (y : EuclideanSpace ℝ (Fin d))) •
          ((y : EuclideanSpace ℝ (Fin d)) - x)))
        ∂(Measure.comap (Subtype.val : K → EuclideanSpace ℝ (Fin d)) volume) := by
    funext s
    rw [← integral_smul]
    trans ∫ z : EuclideanSpace ℝ (Fin d),
      g z • ((1 + s) ^ (d - 1) • (f ((1 + s) • x - s • z) • (z - x)))
    · congr 1; funext z; rw [smul_comm]
    · exact integral_eq_subtype_comap hg_supp volume fun z hz ↦ by
        rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  rw [heq]
  exact continuous_iff_continuousAt.2 fun _ ↦
    TauCeti.continuousAt_integral_smul_of_continuousOn hg_int continuous_subtypeVal isOpen_univ
      hF.continuousOn (fun _ ↦ trivial)

lemma bogovskiiA_add_left {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (x : EuclideanSpace ℝ (Fin d)) :
    bogovskiiA (fun y ↦ f₁ y + f₂ y) g x = bogovskiiA f₁ g x + bogovskiiA f₂ g x := by
  have hint (h : EuclideanSpace ℝ (Fin d) → ℝ) (hh : Continuous h) (s : ℝ) :
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        g z • (h ((1 + s) • x - s • z) • (z - x))) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hg_supp.mono fun z hz hgz ↦ hz (by simp [hgz]))
  rw [bogovskiiA_apply, bogovskiiA_apply, bogovskiiA_apply, ← intervalIntegral.integral_add
    ((continuous_bogovskiiA_slice hf₁ hg_cont hg_supp x).intervalIntegrable 0 1)
    ((continuous_bogovskiiA_slice hf₂ hg_cont hg_supp x).intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← smul_add, ← integral_add (hint f₁ hf₁ s) (hint f₂ hf₂ s)]
  congr 2; funext z
  simp only [add_smul, smul_add]

lemma bogovskiiA_smul_left (c : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    bogovskiiA (fun y ↦ c * f y) g x = c • bogovskiiA f g x := by
  rw [bogovskiiA_apply, bogovskiiA_apply, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [smul_comm c ((1 + s) ^ (d - 1))]
  congr 1
  rw [← integral_smul]
  congr 1; funext z
  rw [mul_smul, smul_comm]

lemma bogovskiiA_add_right {f g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hg₁_cont : Continuous g₁) (hg₁_supp : HasCompactSupport g₁)
    (hg₂_cont : Continuous g₂) (hg₂_supp : HasCompactSupport g₂) (x : EuclideanSpace ℝ (Fin d)) :
    bogovskiiA f (fun z ↦ g₁ z + g₂ z) x = bogovskiiA f g₁ x + bogovskiiA f g₂ x := by
  have hint (h : EuclideanSpace ℝ (Fin d) → ℝ) (hh_cont : Continuous h)
      (hh_supp : HasCompactSupport h) (s : ℝ) :
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        h z • (f ((1 + s) • x - s • z) • (z - x))) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hh_supp.mono fun z hz hhz ↦ hz (by simp [hhz]))
  rw [bogovskiiA_apply, bogovskiiA_apply, bogovskiiA_apply, ← intervalIntegral.integral_add
    ((continuous_bogovskiiA_slice hf hg₁_cont hg₁_supp x).intervalIntegrable 0 1)
    ((continuous_bogovskiiA_slice hf hg₂_cont hg₂_supp x).intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← smul_add, ← integral_add (hint g₁ hg₁_cont hg₁_supp s) (hint g₂ hg₂_cont hg₂_supp s)]
  congr 2; funext z
  rw [add_smul]

lemma bogovskiiA_smul_right (c : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    bogovskiiA f (fun z ↦ c * g z) x = c • bogovskiiA f g x := by
  rw [bogovskiiA_apply, bogovskiiA_apply, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [smul_comm c ((1 + s) ^ (d - 1))]
  congr 1
  rw [← integral_smul]
  congr 1; funext z
  rw [mul_smul]

lemma bogovskiiA_coord_eq_sub_bogovskiiT {f w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hw_cont : Continuous w) (hw_supp : HasCompactSupport w)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    bogovskiiA f w x i =
      bogovskiiT (fun z ↦ z i * w z) f x - x i * bogovskiiT w f x := by
  have hint_z (s : ℝ) :
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        w z • (f ((1 + s) • x - s • z) • (z - x))) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hw_supp.mono fun z hz hwz ↦ hz (by simp [hwz]))
  have hint_s : IntervalIntegrable (fun s : ℝ ↦ (1 + s) ^ (d - 1) •
      ∫ z : EuclideanSpace ℝ (Fin d), w z • (f ((1 + s) • x - s • z) • (z - x))) volume 0 1 :=
    (continuous_bogovskiiA_slice hf hw_cont hw_supp x).intervalIntegrable 0 1
  have hproj : bogovskiiA f w x i =
      ∫ s in (0 : ℝ)..1, (1 + s) ^ (d - 1) *
        ∫ z : EuclideanSpace ℝ (Fin d), w z * (f ((1 + s) • x - s • z) * (z i - x i)) := by
    change EuclideanSpace.proj i (bogovskiiA f w x) = _
    rw [bogovskiiA_apply, ← (EuclideanSpace.proj i).intervalIntegral_comp_comm hint_s]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← (EuclideanSpace.proj i).integral_comp_comm (hint_z s)]
    rfl
  have hϕ₁_cont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ z i * w z) :=
    (EuclideanSpace.proj i).continuous.mul hw_cont
  have hϕ₁_supp : HasCompactSupport (fun z : EuclideanSpace ℝ (Fin d) ↦ z i * w z) :=
    hw_supp.mul_left
  rw [hproj, bogovskiiT_apply, bogovskiiT_apply, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub
      ((continuous_bogovskiiT_slice hϕ₁_cont hϕ₁_supp hf x).intervalIntegrable 0 1)
      (((continuous_bogovskiiT_slice hw_cont hw_supp hf x).const_mul (x i)).intervalIntegrable
        0 1)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hint₁ : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      (z i * w z) * f ((1 + s) • x - s • z)) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (hϕ₁_supp.mul_right)
  have hint₂ : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      x i * (w z * f ((1 + s) • x - s • z))) :=
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (hw_supp.mul_right)).const_mul _
  rw [← mul_assoc, mul_comm (x i), mul_assoc, ← mul_sub]
  congr 1
  rw [← integral_const_mul, ← integral_sub hint₁ hint₂]
  congr 1; funext z
  ring

/-! ### 3. Exact divergence identity -/

private lemma trace_fderiv_bogovskiiA_integrand (hd : 0 < d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (x z : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    let h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦
      (1 + s) ^ (d - 1) • (f ((1 + s) • y - s • z) • (z - y))
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ h x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (1 + s) ^ d * fderiv ℝ f ((1 + s) • x - s • z) (z - x) -
        (d : ℝ) * (1 + s) ^ (d - 1) * f ((1 + s) • x - s • z) := by
  intro h
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 + s) • y - s • z)
      ((1 + s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := by
    simpa using ((hasFDerivAt_id x).const_smul (1 + s)).sub_const (s • z)
  have hf_diff : HasFDerivAt f (fderiv ℝ f ((1 + s) • x - s • z)) ((1 + s) • x - s • z) :=
    (hf.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ f ((1 + s) • y - s • z))
      ((fderiv ℝ f ((1 + s) • x - s • z)).comp
        ((1 + s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    hf_diff.comp x h1
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ z - y)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    ((hasFDerivAt_const z x).sub (hasFDerivAt_id x)).congr_fderiv (by simp)
  have hh : HasFDerivAt h
      ((1 + s) ^ (d - 1) • (f ((1 + s) • x - s • z) •
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) +
        ((fderiv ℝ f ((1 + s) • x - s • z)).comp
          ((1 + s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))).smulRight (z - x))) x :=
    (hcomp.smul hsub).const_smul ((1 + s) ^ (d - 1))
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_neg, map_smul, map_add, map_neg, smul_neg]
  have htr_id : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = (d : ℝ) := by
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) LinearMap.id = (d : ℝ)
    rw [LinearMap.trace_id, finrank_euclideanSpace_fin]
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      ((((fderiv ℝ f ((1 + s) • x - s • z)).comp
        ((1 + s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))).smulRight (z - x) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (1 + s) * fderiv ℝ f ((1 + s) • x - s • z) (z - x) := by
    have hsm : ((((fderiv ℝ f ((1 + s) • x - s • z)).comp
        ((1 + s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))).smulRight (z - x) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        (((fderiv ℝ f ((1 + s) • x - s • z)).comp
          ((1 + s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) :
            EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
              EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ).smulRight (z - x) := rfl
    rw [hsm, LinearMap.trace_smulRight]
    simp [smul_eq_mul]
  rw [htr_id, htr]
  have hpow : (1 + s) ^ (d - 1) * (1 + s) = (1 + s) ^ d := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  simp only [smul_eq_mul]
  linear_combination fderiv ℝ f ((1 + s) • x - s • z) (z - x) * hpow

private lemma hasDerivAt_bogovskii_potential {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (x z : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + t) ^ d * f ((1 + t) • x - t • z))
      ((d : ℝ) * (1 + s) ^ (d - 1) * f ((1 + s) • x - s • z) -
        (1 + s) ^ d * fderiv ℝ f ((1 + s) • x - s • z) (z - x)) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s := (hasDerivAt_id s).const_add 1
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ d) ((d : ℝ) * (1 + s) ^ (d - 1)) s :=
    (hlin.pow d).congr_deriv (by ring)
  have haff : HasDerivAt (fun t : ℝ ↦ (1 + t) • x - t • z) (x - z) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) • x) x s := by
      simpa using hlin.smul_const x
    have h2 : HasDerivAt (fun t : ℝ ↦ t • z) z s := by
      simpa using (hasDerivAt_id s).smul_const z
    exact h1.sub h2
  have hf_comp : HasDerivAt (fun t : ℝ ↦ f ((1 + t) • x - t • z))
      (fderiv ℝ f ((1 + s) • x - s • z) (x - z)) s :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s haff
  refine (hpow.mul hf_comp).congr_deriv ?_
  have hneg : x - z = -(z - x) := by abel
  rw [hneg, map_neg]; ring

private lemma continuous_partial_fderiv {E P G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H : E × P → G} (hH : ContDiff ℝ ∞ H) (x : E) :
    Continuous (fun p : P ↦ fderiv ℝ (fun y ↦ H (y, p)) x) := by
  have heq : (fun p : P ↦ fderiv ℝ (fun y ↦ H (y, p)) x) =
      fun p : P ↦ (fderiv ℝ H (x, p)).comp (ContinuousLinearMap.inl ℝ E P) := by
    funext p
    have h1 : HasFDerivAt (fun y : E ↦ (y, p)) (ContinuousLinearMap.inl ℝ E P) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const p x)
    exact ((hH.differentiable (by simp) (x, p)).hasFDerivAt.comp x h1).fderiv
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ E (E × P) G).flip
    (ContinuousLinearMap.inl ℝ E P)).continuous.comp
    ((hH.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id))

private lemma trace_fderiv_bogovskiiA (hd : 0 < d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (x : EuclideanSpace ℝ (Fin d)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (bogovskiiA f g) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      f x * (∫ z, g z) - (2 : ℝ) ^ d * ∫ z, g z * f ((2 : ℝ) • x - z) := by
  let F : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (1 + p.1.2) ^ (d - 1) • (f ((1 + p.1.2) • p.1.1 - p.1.2 • p.2) • (p.2 - p.1.1))
  have hF : ContDiff ℝ ∞ F :=
    ((contDiff_const.add (contDiff_snd.comp contDiff_fst)).pow (d - 1)).smul
      ((hf.comp contDiff_bogovskiiAffine).smul (contDiff_snd.sub (contDiff_fst.comp contDiff_fst)))
  let H : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ ∫ z : EuclideanSpace ℝ (Fin d), g z • F (p, z)
  have hH : ContDiff ℝ ∞ H := contDiff_integral_compact_smul hg_cont hg_supp hF
  have hA_eq : bogovskiiA f g = fun y ↦ ∫ s in (0 : ℝ)..1, H (y, s) := by
    funext y
    rw [bogovskiiA_apply]
    dsimp only [H, F]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← integral_smul]
    congr 1; funext z
    rw [smul_comm]
  have hderiv_outer : HasFDerivAt (bogovskiiA f g)
      (∫ s in (0 : ℝ)..1, fderiv ℝ (fun y ↦ H (y, s)) x) x := by
    rw [hA_eq]
    exact hasFDerivAt_intervalIntegral_unit hH x
  have hderiv_inner (s : ℝ) :
      fderiv ℝ (fun y ↦ H (y, s)) x =
        ∫ z : EuclideanSpace ℝ (Fin d), g z • fderiv ℝ (fun y ↦ F ((y, s), z)) x := by
    have hFs : ContDiff ℝ ∞
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F ((p.1, s), p.2)) :=
      hF.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
    exact (hasFDerivAt_integral_compact_smul hg_cont hg_supp hFs x).fderiv
  have htr_outer : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (bogovskiiA f g) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∫ s in (0 : ℝ)..1, TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (fun y ↦ H (y, s)) x) := by
    rw [hderiv_outer.fderiv, ← TauCeti.traceCLM_apply]
    exact (ContinuousLinearMap.intervalIntegral_comp_comm
      (TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin d)))
      ((continuous_partial_fderiv hH x).intervalIntegrable 0 1)).symm
  rw [htr_outer]
  have htr_inner (s : ℝ) :
      TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (fun y ↦ H (y, s)) x) =
        ∫ z : EuclideanSpace ℝ (Fin d), g z * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (fun y ↦ F ((y, s), z)) x :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    rw [hderiv_inner s]
    have hFs : ContDiff ℝ ∞
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F ((p.1, s), p.2)) :=
      hF.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
    have hpart : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun y ↦ F ((y, s), z)) x) :=
      continuous_partial_fderiv hFs x
    have hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        g z • fderiv ℝ (fun y ↦ F ((y, s), z)) x) :=
      (hg_cont.smul hpart).integrable_of_hasCompactSupport
        (hg_supp.mono fun z hz hgz ↦ hz (by simp [hgz]))
    rw [← ContinuousLinearMap.integral_comp_comm
      (TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin d))) hint_z]
    congr 1; funext z
    rw [map_smul, smul_eq_mul, TauCeti.traceCLM_apply]
  simp_rw [htr_inner]
  let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    g p.2 * ((1 + p.1) ^ d * fderiv ℝ f ((1 + p.1) • x - p.1 • p.2) (p.2 - x) -
      (d : ℝ) * (1 + p.1) ^ (d - 1) * f ((1 + p.1) • x - p.1 • p.2))
  have hψ_eq (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
      g z * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (fun y ↦ F ((y, s), z)) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = ψ (s, z) := by
    dsimp only [ψ, F]
    rw [trace_fderiv_bogovskiiA_integrand hd hf x z s]
  simp_rw [hψ_eq]
  have hψ_cont : Continuous ψ := by
    have haff : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (1 + p.1) • x - p.1 • p.2) := by fun_prop
    have hfd : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ f ((1 + p.1) • x - p.1 • p.2) (p.2 - x)) :=
      ((hf.continuous_fderiv (by simp)).comp haff).clm_apply (continuous_snd.sub continuous_const)
    exact (hg_cont.comp continuous_snd).mul
      ((((continuous_const.add continuous_fst).pow d).mul hfd).sub
        (((continuous_const.mul ((continuous_const.add continuous_fst).pow (d - 1))).mul
          (hf.continuous.comp haff))))
  have hψ_zero (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) (hz : z ∉ tsupport g) : ψ (s, z) = 0 := by
    dsimp only [ψ]
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have hrestrict_z (s : ℝ) : (∫ z : EuclideanSpace ℝ (Fin d), ψ (s, z)) =
      ∫ z in tsupport g, ψ (s, z) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ hψ_zero s z hz).symm
  simp_rw [hrestrict_z]
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hψ_int : Integrable ψ
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (tsupport g))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hψ_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod hg_supp)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
  rw [integral_integral_swap hψ_int]
  have hftc (z : EuclideanSpace ℝ (Fin d)) :
      (∫ s in Ioc (0 : ℝ) 1, ψ (s, z)) =
        g z * (f x - (2 : ℝ) ^ d * f ((2 : ℝ) • x - z)) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hψz : (fun s : ℝ ↦ ψ (s, z)) = fun s ↦ g z *
        (-((d : ℝ) * (1 + s) ^ (d - 1) * f ((1 + s) • x - s • z) -
          (1 + s) ^ d * fderiv ℝ f ((1 + s) • x - s • z) (z - x))) := by
      funext s; dsimp only [ψ]; ring
    rw [hψz, intervalIntegral.integral_const_mul, intervalIntegral.integral_neg]
    have hderiv_s : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (1 + t) ^ d * f ((1 + t) • x - t • z))
          ((d : ℝ) * (1 + s) ^ (d - 1) * f ((1 + s) • x - s • z) -
            (1 + s) ^ d * fderiv ℝ f ((1 + s) • x - s • z) (z - x)) s :=
      fun s _ ↦ hasDerivAt_bogovskii_potential hf x z s
    have hcont_s : Continuous (fun s : ℝ ↦
        (d : ℝ) * (1 + s) ^ (d - 1) * f ((1 + s) • x - s • z) -
          (1 + s) ^ d * fderiv ℝ f ((1 + s) • x - s • z) (z - x)) := by
      have haff : Continuous (fun s : ℝ ↦ (1 + s) • x - s • z) := by fun_prop
      have hfd : Continuous (fun s : ℝ ↦ fderiv ℝ f ((1 + s) • x - s • z) (z - x)) :=
        ((hf.continuous_fderiv (by simp)).comp haff).clm_apply continuous_const
      exact ((continuous_const.mul ((continuous_const.add continuous_id).pow (d - 1))).mul
        (hf.continuous.comp haff)).sub (((continuous_const.add continuous_id).pow d).mul hfd)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s (hcont_s.intervalIntegrable 0 1)]
    norm_num
  simp_rw [hftc]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])]
  have hint₁ : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ g z * f x) :=
    (hg_cont.integrable_of_hasCompactSupport hg_supp).mul_const (f x)
  have hint₂ : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      g z * ((2 : ℝ) ^ d * f ((2 : ℝ) • x - z))) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (hg_supp.mul_right)
  have hsplit : (fun z : EuclideanSpace ℝ (Fin d) ↦
        g z * (f x - (2 : ℝ) ^ d * f ((2 : ℝ) • x - z))) =
      fun z ↦ g z * f x - g z * ((2 : ℝ) ^ d * f ((2 : ℝ) • x - z)) := by
    funext z; ring
  rw [hsplit, integral_sub hint₁ hint₂, integral_mul_const, mul_comm (∫ z, g z)]
  congr 1
  rw [← integral_const_mul]
  congr 1; funext z; ring

/-- Exact divergence identity for the antisymmetric compact-interval Bogovskii operator:
`div (B_w f)(x) = f(x) * ∫ w - w(x) * ∫ f`. -/
theorem trace_fderiv_bogovskiiOp (hd : 0 < d) {w f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w)
    (hf : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (x : EuclideanSpace ℝ (Fin d)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (bogovskiiOp w f) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      f x * (∫ z, w z) - w x * (∫ z, f z) := by
  have hOp : bogovskiiOp w f = fun y ↦ bogovskiiA f w y - bogovskiiA w f y :=
    funext (bogovskiiOp_apply w f)
  have hA1 : DifferentiableAt ℝ (bogovskiiA f w) x :=
    (contDiff_bogovskiiA hf hw.continuous hw_supp).differentiable (by simp) x
  have hA2 : DifferentiableAt ℝ (bogovskiiA w f) x :=
    (contDiff_bogovskiiA hw hf.continuous hf_supp).differentiable (by simp) x
  have hsub : fderiv ℝ (bogovskiiOp w f) x =
      fderiv ℝ (bogovskiiA f w) x - fderiv ℝ (bogovskiiA w f) x := by
    rw [hOp]; exact fderiv_sub hA1 hA2
  rw [hsub]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      ((fderiv ℝ (bogovskiiA f w) x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) -
        (fderiv ℝ (bogovskiiA w f) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) = _
  rw [map_sub, trace_fderiv_bogovskiiA hd hf hw.continuous hw_supp x,
    trace_fderiv_bogovskiiA hd hw hf.continuous hf_supp x]
  have hcancel : (∫ z : EuclideanSpace ℝ (Fin d), f z * w ((2 : ℝ) • x - z)) =
      ∫ z : EuclideanSpace ℝ (Fin d), w z * f ((2 : ℝ) • x - z) := by
    rw [← integral_sub_left_eq_self (fun z ↦ w z * f ((2 : ℝ) • x - z))
      volume ((2 : ℝ) • x)]
    congr 1; funext z
    rw [sub_sub_cancel, mul_comm]
  rw [hcancel]; ring

end CoreOperator

end TauCeti.PDE
