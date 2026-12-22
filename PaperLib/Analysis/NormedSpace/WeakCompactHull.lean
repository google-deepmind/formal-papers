module

public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.LocallyConvex.WeakSpace.RestrictScalars
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# The Krein–Šmulian Weak Compactness Theorem

This module proves the Krein–Šmulian theorem on weak compactness of convex, closed convex, and
closed absolutely convex hulls in real and complex Banach spaces, together with real-scalar
invariance of the weak topology, weak compactness of balanced hulls, and the sharpness
counterexample showing that completeness of the ambient normed space cannot be omitted.

## Proof overview

1. **Real-scalar invariance (`NormedSpace.isCompact_closure_toWeakSpace_iff_real`)**: Using
   `WeakSpace.restrictScalars`, relative weak compactness over `𝕜 ∈ {ℝ, ℂ}` coincides with relative
   weak compactness over `ℝ`. Moreover, multiplication by the compact unit disk
   `closedBall (0 : 𝕜) 1` preserves weak compactness and relative weak compactness
   (`balancedHull 𝕜 A`).
2. **Separable Eberlein–Šmulian reduction and Bochner barycenters**: In a real Banach space `E`,
   any sequence in `convexHull ℝ A` lies in `convexHull ℝ A₀` for a countable subset `A₀ ⊆ A`.
   Passing to the separable closed span `E₀ = (Submodule.span ℝ A₀).topologicalClosure` produces a
   separable Banach space in which `A₀` has weakly compact weak closure `K`. Writing open subsets
   of `E₀` as countable unions of norm-closed (hence weakly closed) balls shows that the inclusion
   `K → E₀` is Borel strongly measurable and bounded, so the Bochner barycenter map
   `ProbabilityMeasure K → WeakSpace ℝ E₀` is continuous on the compact space `ProbabilityMeasure K`
   and has compact convex range containing `K`.
3. **Incompleteness counterexample**: In the incomplete subspace `finitelySupportedLpTwo` of
   `ℓ²(ℕ; ℝ)` spanned by the standard basis vectors `lp.single 2 n 1`, the norm-compact set
   `harmonicBasisSet = {0} ∪ {(n + 1)⁻¹ • e_n | n : ℕ}` has a convex hull whose weak closure in
   `finitelySupportedLpTwo` is not weakly compact.

## Main declarations

* `NormedSpace.isCompact_closure_toWeakSpace_iff_real`: real-scalar invariance of relative weak
  compactness.
* `NormedSpace.isCompact_toWeakSpace_balancedHull`,
  `NormedSpace.isCompact_closure_toWeakSpace_balancedHull`: preservation of weak compactness and
  relative weak compactness under `balancedHull 𝕜`.
* `NormedSpace.isCompact_closure_toWeakSpace_convexHull`,
  `NormedSpace.isCompact_toWeakSpace_closure_convexHull`,
  `NormedSpace.isCompact_closure_toWeakSpace_convexHull_of_isCompact`,
  `NormedSpace.isCompact_toWeakSpace_closure_convexHull_of_isCompact`: the Krein–Šmulian weak
  compactness theorem for `convexHull ℝ A` and `closure (convexHull ℝ A)`.
* `NormedSpace.isCompact_closure_toWeakSpace_absConvexHull`,
  `NormedSpace.isCompact_toWeakSpace_closedAbsConvexHull`,
  `NormedSpace.isCompact_closure_toWeakSpace_closedAbsConvexHull`,
  `NormedSpace.isCompact_toWeakSpace_closedAbsConvexHull_of_isCompact`: the Krein–Šmulian weak
  compactness theorem for `absConvexHull 𝕜 A` and `closedAbsConvexHull 𝕜 A`.
* `NormedSpace.finitelySupportedLpTwo`, `NormedSpace.harmonicBasisSeq`,
  `NormedSpace.harmonicBasisSet`, `NormedSpace.not_completeSpace_finitelySupportedLpTwo`,
  `NormedSpace.isCompact_harmonicBasisSet`, `NormedSpace.isCompact_toWeakSpace_harmonicBasisSet`,
  `NormedSpace.not_isCompact_closure_toWeakSpace_convexHull_harmonicBasisSet`: explicit incomplete
  normed space counterexample in `ℓ²(ℕ; ℝ)`.

## References

* Pradipta Bandyopadhyay, Deepak Gothwal, *The Generalised (Uniform) Mazur Intersection
  Property*, arXiv:2301.01974 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise

namespace NormedSpace

/-! ### Real-scalar invariance of the weak topology and balanced hulls -/

section WeakSpaceReal

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

variable (𝕜) in
/-- Relative weak compactness of a subset `A ⊆ E` over `𝕜 ∈ {ℝ, ℂ}` coincides with relative weak
compactness over `ℝ`. -/
theorem isCompact_closure_toWeakSpace_iff_real {A : Set E} :
    IsCompact (closure (toWeakSpace 𝕜 E '' A)) ↔ IsCompact (closure (toWeakSpace ℝ E '' A)) := by
  have h := (WeakSpace.restrictScalars (𝕜 := 𝕜) (E := E)).toHomeomorph.isCompact_image
    (s := closure (toWeakSpace 𝕜 E '' A))
  rw [(WeakSpace.restrictScalars (𝕜 := 𝕜) (E := E)).toHomeomorph.image_closure,
    ContinuousLinearEquiv.coe_toHomeomorph, WeakSpace.restrictScalars_image] at h
  exact h.symm

end WeakSpaceReal

section BalancedHull

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma image_toWeakSpace_balancedHull_eq (A : Set E) :
    toWeakSpace 𝕜 E '' balancedHull 𝕜 A =
      (fun p : 𝕜 × WeakSpace 𝕜 E ↦ p.1 • p.2) ''
        (closedBall (0 : 𝕜) 1 ×ˢ (toWeakSpace 𝕜 E '' A)) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨r, hr, a, ha, rfl⟩ := mem_balancedHull_iff.mp hy
    exact ⟨(r, toWeakSpace 𝕜 E a), ⟨mem_closedBall_zero_iff.mpr hr, ⟨a, ha, rfl⟩⟩,
      ((toWeakSpace 𝕜 E).map_smul r a).symm⟩
  · rintro ⟨⟨r, -⟩, ⟨hr, ⟨a, ha, rfl⟩⟩, rfl⟩
    exact ⟨r • a, mem_balancedHull_iff.mpr ⟨r, mem_closedBall_zero_iff.mp hr, a, ha, rfl⟩,
      (toWeakSpace 𝕜 E).map_smul r a⟩

/-- If `A ⊆ E` is weakly compact in a normed space over `𝕜 ∈ {ℝ, ℂ}`, then its `𝕜`-balanced hull
`balancedHull 𝕜 A` is weakly compact. -/
theorem isCompact_toWeakSpace_balancedHull {A : Set E}
    (hA : IsCompact (toWeakSpace 𝕜 E '' A)) :
    IsCompact (toWeakSpace 𝕜 E '' balancedHull 𝕜 A) := by
  rw [image_toWeakSpace_balancedHull_eq]
  exact ((isCompact_closedBall (0 : 𝕜) 1).prod hA).image continuous_smul

/-- If `A ⊆ E` has weakly compact weak closure in a normed space over `𝕜 ∈ {ℝ, ℂ}`, then its
`𝕜`-balanced hull `balancedHull 𝕜 A` also has weakly compact weak closure. -/
theorem isCompact_closure_toWeakSpace_balancedHull {A : Set E}
    (hA : IsCompact (closure (toWeakSpace 𝕜 E '' A))) :
    IsCompact (closure (toWeakSpace 𝕜 E '' balancedHull 𝕜 A)) := by
  have hcomp : IsCompact ((fun p : 𝕜 × WeakSpace 𝕜 E ↦ p.1 • p.2) ''
      (closedBall (0 : 𝕜) 1 ×ˢ closure (toWeakSpace 𝕜 E '' A))) :=
    ((isCompact_closedBall (0 : 𝕜) 1).prod hA).image continuous_smul
  refine hcomp.closure_of_subset ?_
  rw [image_toWeakSpace_balancedHull_eq]
  exact image_mono (prod_mono_right subset_closure)

end BalancedHull

/-! ### Separable Borel measurability and Bochner barycenters -/

section RealBanachCore

private lemma exists_finset_subset_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} {x : E} (hx : x ∈ convexHull ℝ A) :
    ∃ F : Finset E, (F : Set E) ⊆ A ∧ x ∈ convexHull ℝ (F : Set E) := by
  classical
  obtain ⟨ι, _, w, z, hw0, hw1, hzA, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
  refine ⟨Finset.univ.image z, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact hzA i
  · exact mem_convexHull_of_exists_fintype w z hw0 hw1
      (fun i ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem z (Finset.mem_univ i))) rfl

private lemma isCompact_closure_toWeakSpace_submodule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {E₀ : Submodule ℝ E} (hE₀ : IsClosed (E₀ : Set E))
    {A₀' : Set E₀} {A : Set E} (hsub : Subtype.val '' A₀' ⊆ A)
    (hA : IsCompact (closure (toWeakSpace ℝ E '' A))) :
    IsCompact (closure (toWeakSpace ℝ E₀ '' A₀')) := by
  rw [TauCeti.isCompact_closure_toWeakSpace_iff]
  intro v hv
  have hvA : ∀ n, (v n : E) ∈ A := fun n ↦ hsub ⟨v n, hv n, rfl⟩
  obtain ⟨x, φ, hφ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hA hvA
  have hxE₀ : x ∈ E₀ :=
    E₀.convex.mem_of_tendsto_weak hE₀ (fun n ↦ (v (φ n)).property) hlim
  refine ⟨⟨x, hxE₀⟩, φ, hφ, ?_⟩
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hlim ⊢
  intro g
  obtain ⟨G, hG, -⟩ := exists_extension_norm_eq E₀ g
  have hGv : (fun n ↦ g (v (φ n))) = fun n ↦ G (v (φ n)) := by
    ext n
    exact (hG (v (φ n))).symm
  rw [hGv, ← hG ⟨x, hxE₀⟩]
  exact hlim G

private lemma measurable_toWeakSpace_symm_subtype {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace.SeparableSpace F] {K : Set (WeakSpace ℝ F)}
    {mF : MeasurableSpace F} [BorelSpace F] {mK : MeasurableSpace K} [BorelSpace K] :
    Measurable (fun z : K ↦ (toWeakSpace ℝ F).symm z.val) := by
  let ι : K → F := fun z ↦ (toWeakSpace ℝ F).symm z.val
  let d : ℕ → F := TopologicalSpace.denseSeq F
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq F
  rw [(BorelSpace.measurable_eq (α := F))]
  refine measurable_generateFrom fun U hU ↦ ?_
  let Idx := {p : ℕ × ℚ // (0 : ℝ) < p.2 ∧ closedBall (d p.1) (p.2 : ℝ) ⊆ U}
  have hU_eq : U = ⋃ p : Idx, closedBall (d p.val.1) (p.val.2 : ℝ) := by
    refine Subset.antisymm (fun y hy ↦ ?_) (iUnion_subset fun p ↦ p.property.2)
    obtain ⟨ε, hε, hyε⟩ := Metric.isOpen_iff.mp hU y hy
    obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn (by positivity : (0 : ℝ) < ε / 3)
    obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hd y q hq0
    have hball_sub : closedBall (d m) (q : ℝ) ⊆ U := by
      intro w hw
      apply hyε
      rw [mem_ball]
      have hw' : dist w (d m) ≤ q := mem_closedBall.mp hw
      have hm' : dist (d m) y < q := by rwa [dist_comm]
      linarith [dist_triangle w (d m) y]
    refine mem_iUnion.mpr ⟨⟨(m, q), hq0, hball_sub⟩, ?_⟩
    exact mem_closedBall.mpr hm.le
  rw [hU_eq, preimage_iUnion]
  refine MeasurableSet.iUnion fun p ↦ ?_
  have hclosed_weak : IsClosed (toWeakSpace ℝ F '' closedBall (d p.val.1) (p.val.2 : ℝ)) := by
    rw [← isClosed_closedBall.closure_eq, (convex_closedBall _ _).toWeakSpace_closure ℝ]
    exact isClosed_closure
  have hpre : ι ⁻¹' closedBall (d p.val.1) (p.val.2 : ℝ) =
      Subtype.val ⁻¹' (toWeakSpace ℝ F '' closedBall (d p.val.1) (p.val.2 : ℝ)) := by
    ext z
    simp [ι, (toWeakSpace ℝ F).image_eq_preimage_symm]
  rw [hpre]
  exact (hclosed_weak.preimage continuous_subtypeVal).measurableSet

private lemma exists_isCompact_convex_superset_of_separable {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace.SeparableSpace F] [CompleteSpace F]
    {K : Set (WeakSpace ℝ F)} (hK : IsCompact K) :
    ∃ B : Set (WeakSpace ℝ F), IsCompact B ∧ Convex ℝ B ∧ K ⊆ B := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ι : K → F := fun z ↦ (toWeakSpace ℝ F).symm z.val
  have hι_sm : StronglyMeasurable ι :=
    measurable_toWeakSpace_symm_subtype.stronglyMeasurable
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded_toWeakSpace_preimage
  have hι_bound : ∀ z : K, ‖ι z‖ ≤ R := fun z ↦ hR (ι z) (by simp [ι, z.property])
  have hι_int : ∀ ν : Measure K, [IsFiniteMeasure ν] → Integrable ι ν := fun ν _ ↦
    (integrable_const R).mono' hι_sm.aestronglyMeasurable (Eventually.of_forall hι_bound)
  let bary : ProbabilityMeasure K → WeakSpace ℝ F :=
    fun μ ↦ toWeakSpace ℝ F (∫ z : K, ι z ∂(μ : Measure K))
  have hbary_cont : Continuous bary := by
    refine WeakSpace.continuous_of_continuous_eval fun g ↦ ?_
    let fg : C(K, ℝ) :=
      ⟨fun z : K ↦ g (ι z),
        (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ F) g).comp continuous_subtypeVal⟩
    have heval : (fun μ : ProbabilityMeasure K ↦ WeakSpace.pairing ℝ F (bary μ) g) =
        fun μ : ProbabilityMeasure K ↦ ∫ z : K, fg z ∂(μ : Measure K) := by
      ext μ
      exact (g.integral_comp_comm (hι_int (μ : Measure K))).symm
    rw [heval]
    exact ProbabilityMeasure.continuous_integral_of_compactSpace fg
  refine ⟨range bary, isCompact_range hbary_cont, ?_, ?_⟩
  · rintro _ ⟨μ₁, rfl⟩ _ ⟨μ₂, rfl⟩ a b ha hb hab
    let ν : Measure K := ENNReal.ofReal a • (μ₁ : Measure K) + ENNReal.ofReal b • (μ₂ : Measure K)
    have hprob : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      simp only [ν, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
        ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
    refine ⟨⟨ν, hprob⟩, ?_⟩
    have h₁ : Integrable ι (ENNReal.ofReal a • (μ₁ : Measure K)) :=
      (hι_int (μ₁ : Measure K)).smul_measure ENNReal.ofReal_ne_top
    have h₂ : Integrable ι (ENNReal.ofReal b • (μ₂ : Measure K)) :=
      (hι_int (μ₂ : Measure K)).smul_measure ENNReal.ofReal_ne_top
    simp only [bary, ProbabilityMeasure.coe_mk, ν, integral_add_measure h₁ h₂,
      integral_smul_measure, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, map_add,
      LinearEquiv.map_smulₛₗ, RingHom.id_apply]
  · intro z hz
    let δ : ProbabilityMeasure K := ⟨Measure.dirac ⟨z, hz⟩, Measure.dirac.isProbabilityMeasure⟩
    refine ⟨δ, ?_⟩
    simp [bary, δ, ι]

private lemma isCompact_closure_toWeakSpace_convexHull_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : Set E}
    (hA : IsCompact (closure (toWeakSpace ℝ E '' A))) :
    IsCompact (closure (toWeakSpace ℝ E '' convexHull ℝ A)) := by
  rw [TauCeti.isCompact_closure_toWeakSpace_iff]
  intro u hu
  choose F hFA huF using fun n ↦ exists_finset_subset_mem_convexHull (hu n)
  let A₀ : Set E := ⋃ n : ℕ, (F n : Set E)
  have hA₀_sub : A₀ ⊆ A := iUnion_subset hFA
  have hA₀_count : A₀.Countable := countable_iUnion fun n ↦ (F n).countable_toSet
  have huA₀ : ∀ n, u n ∈ convexHull ℝ A₀ :=
    fun n ↦ convexHull_mono (subset_iUnion (fun m ↦ (F m : Set E)) n) (huF n)
  let E₀ : Submodule ℝ E := (Submodule.span ℝ A₀).topologicalClosure
  have hE₀_closed : IsClosed (E₀ : Set E) := (Submodule.span ℝ A₀).isClosed_topologicalClosure
  have : CompleteSpace E₀ := hE₀_closed.completeSpace_coe
  have hE₀_sep : TopologicalSpace.IsSeparable (E₀ : Set E) := by
    rw [Submodule.topologicalClosure_coe]
    exact hA₀_count.isSeparable.span.closure
  have : TopologicalSpace.SeparableSpace E₀ := hE₀_sep.separableSpace
  have hA₀_le : A₀ ⊆ (E₀ : Set E) :=
    (Submodule.subset_span (R := ℝ)).trans (Submodule.le_topologicalClosure _)
  let A₀' : Set E₀ := Subtype.val ⁻¹' A₀
  have himg_A₀' : Subtype.val '' A₀' = A₀ := by
    ext x
    simp only [A₀', mem_image, mem_preimage, Subtype.exists]
    exact ⟨fun ⟨y, hy, hy0, hxy⟩ ↦ hxy ▸ hy0, fun hx ↦ ⟨x, hA₀_le hx, hx, rfl⟩⟩
  have hK : IsCompact (closure (toWeakSpace ℝ E₀ '' A₀')) :=
    isCompact_closure_toWeakSpace_submodule hE₀_closed (himg_A₀'.trans_subset hA₀_sub) hA
  obtain ⟨B, hB_comp, hB_conv, hKB⟩ := exists_isCompact_convex_superset_of_separable hK
  have hconv_sub : toWeakSpace ℝ E₀ '' convexHull ℝ A₀' ⊆ B :=
    image_subset_iff.mpr <| convexHull_min
      (fun x hx ↦ hKB (subset_closure (mem_image_of_mem _ hx)))
      (hB_conv.linear_preimage (toWeakSpace ℝ E₀).toLinearMap)
  let M : Set E := E₀.subtype '' ((toWeakSpace ℝ E₀).symm '' B)
  have hM_eq : toWeakSpace ℝ E '' M = WeakSpace.map E₀.subtypeL '' B := by
    ext w
    simp only [M, mem_image]
    constructor
    · rintro ⟨-, ⟨y, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨E₀.subtype ((toWeakSpace ℝ E₀).symm z),
        ⟨(toWeakSpace ℝ E₀).symm z, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
  have hM_comp : IsCompact (toWeakSpace ℝ E '' M) := by
    rw [hM_eq]
    exact hB_comp.image (WeakSpace.map E₀.subtypeL).continuous
  have huM : ∀ n, toWeakSpace ℝ E (u n) ∈ toWeakSpace ℝ E '' M := by
    intro n
    have hun' : u n ∈ E₀.subtype '' convexHull ℝ A₀' := by
      have hconv : Convex ℝ (E₀.subtype '' convexHull ℝ A₀') :=
        (convex_convexHull ℝ A₀').linear_image E₀.subtype
      refine convexHull_min ?_ hconv (huA₀ n)
      intro a ha
      exact ⟨⟨a, hA₀_le ha⟩, subset_convexHull ℝ A₀' ha, rfl⟩
    obtain ⟨v, hv, hv_eq⟩ := hun'
    rw [hM_eq]
    exact ⟨toWeakSpace ℝ E₀ v, hconv_sub (mem_image_of_mem _ hv), by rw [← hv_eq]; rfl⟩
  obtain ⟨-, ⟨x, -, rfl⟩, σ, hσ, hlim⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hM_comp huM
  exact ⟨x, σ, hσ, hlim⟩

end RealBanachCore

/-! ### Main Krein–Šmulian weak compactness theorems -/

section ConvexHull

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-- **Krein–Šmulian weak compactness theorem** (relative form for convex hulls): in a Banach space
`E` over `𝕜 ∈ {ℝ, ℂ}`, if `A ⊆ E` has weakly compact weak closure, then `convexHull ℝ A` also has
weakly compact weak closure. -/
theorem isCompact_closure_toWeakSpace_convexHull {A : Set E}
    (hA : IsCompact (closure (toWeakSpace 𝕜 E '' A))) :
    IsCompact (closure (toWeakSpace 𝕜 E '' convexHull ℝ A)) := by
  rw [isCompact_closure_toWeakSpace_iff_real 𝕜] at hA ⊢
  exact isCompact_closure_toWeakSpace_convexHull_real hA

/-- **Krein–Šmulian weak compactness theorem** (closed convex hull form): in a Banach space `E`
over `𝕜 ∈ {ℝ, ℂ}`, if `A ⊆ E` has weakly compact weak closure, then the norm-closed convex hull
`closure (convexHull ℝ A)` is weakly compact. -/
theorem isCompact_toWeakSpace_closure_convexHull {A : Set E}
    (hA : IsCompact (closure (toWeakSpace 𝕜 E '' A))) :
    IsCompact (toWeakSpace 𝕜 E '' closure (convexHull ℝ A)) := by
  rw [(convex_convexHull ℝ A).toWeakSpace_closure 𝕜]
  exact isCompact_closure_toWeakSpace_convexHull hA

/-- In a Banach space `E` over `𝕜 ∈ {ℝ, ℂ}`, if `A ⊆ E` is weakly compact, then `convexHull ℝ A`
has weakly compact weak closure. -/
theorem isCompact_closure_toWeakSpace_convexHull_of_isCompact {A : Set E}
    (hA : IsCompact (toWeakSpace 𝕜 E '' A)) :
    IsCompact (closure (toWeakSpace 𝕜 E '' convexHull ℝ A)) :=
  isCompact_closure_toWeakSpace_convexHull (by rwa [hA.isClosed.closure_eq])

/-- **Krein–Šmulian weak compactness theorem**: in a Banach space `E` over `𝕜 ∈ {ℝ, ℂ}`, the
norm-closed convex hull `closure (convexHull ℝ A)` of any weakly compact subset `A ⊆ E` is weakly
compact. -/
theorem isCompact_toWeakSpace_closure_convexHull_of_isCompact {A : Set E}
    (hA : IsCompact (toWeakSpace 𝕜 E '' A)) :
    IsCompact (toWeakSpace 𝕜 E '' closure (convexHull ℝ A)) :=
  isCompact_toWeakSpace_closure_convexHull (by rwa [hA.isClosed.closure_eq])

end ConvexHull

section AbsConvexHull

open scoped ComplexOrder

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma absConvexHull_eq_convexHull_real_balancedHull [NormedSpace ℝ E]
    [IsScalarTower ℝ 𝕜 E] (A : Set E) :
    absConvexHull 𝕜 A = convexHull ℝ (balancedHull 𝕜 A) := by
  rw [absConvexHull_eq_convexHull_balancedHull]
  refine Subset.antisymm
    (convexHull_min (subset_convexHull ℝ _)
      (convex_RCLike_iff_convex_real.mpr (convex_convexHull ℝ _)))
    (convexHull_min (subset_convexHull 𝕜 _)
      (convex_RCLike_iff_convex_real.mp (convex_convexHull 𝕜 _)))

/-- **Krein–Šmulian weak compactness theorem** (absolutely convex hull): in a Banach space `E` over
`𝕜 ∈ {ℝ, ℂ}`, if `A ⊆ E` has weakly compact weak closure, then `absConvexHull 𝕜 A` has weakly
compact weak closure. -/
theorem isCompact_closure_toWeakSpace_absConvexHull {A : Set E}
    (hA : IsCompact (closure (toWeakSpace 𝕜 E '' A))) :
    IsCompact (closure (toWeakSpace 𝕜 E '' absConvexHull 𝕜 A)) := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  rw [absConvexHull_eq_convexHull_real_balancedHull]
  exact isCompact_closure_toWeakSpace_convexHull (isCompact_closure_toWeakSpace_balancedHull hA)

/-- **Krein–Šmulian weak compactness theorem** (closed absolutely convex hull): in a Banach space
`E` over `𝕜 ∈ {ℝ, ℂ}`, if `A ⊆ E` has weakly compact weak closure, then `closedAbsConvexHull 𝕜 A`
is weakly compact. -/
theorem isCompact_toWeakSpace_closedAbsConvexHull {A : Set E}
    (hA : IsCompact (closure (toWeakSpace 𝕜 E '' A))) :
    IsCompact (toWeakSpace 𝕜 E '' closedAbsConvexHull 𝕜 A) := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  rw [closedAbsConvexHull_eq_closure_absConvexHull, absConvexHull_eq_convexHull_real_balancedHull]
  exact isCompact_toWeakSpace_closure_convexHull (isCompact_closure_toWeakSpace_balancedHull hA)

/-- In a Banach space `E` over `𝕜 ∈ {ℝ, ℂ}`, if `A ⊆ E` has weakly compact weak closure, then
`closedAbsConvexHull 𝕜 A` also has weakly compact weak closure. -/
theorem isCompact_closure_toWeakSpace_closedAbsConvexHull {A : Set E}
    (hA : IsCompact (closure (toWeakSpace 𝕜 E '' A))) :
    IsCompact (closure (toWeakSpace 𝕜 E '' closedAbsConvexHull 𝕜 A)) := by
  have hcpt := isCompact_toWeakSpace_closedAbsConvexHull hA
  rwa [hcpt.isClosed.closure_eq]

/-- In a Banach space `E` over `𝕜 ∈ {ℝ, ℂ}`, the closed absolutely convex hull
`closedAbsConvexHull 𝕜 A` of any weakly compact subset `A ⊆ E` is weakly compact. -/
theorem isCompact_toWeakSpace_closedAbsConvexHull_of_isCompact {A : Set E}
    (hA : IsCompact (toWeakSpace 𝕜 E '' A)) :
    IsCompact (toWeakSpace 𝕜 E '' closedAbsConvexHull 𝕜 A) :=
  isCompact_toWeakSpace_closedAbsConvexHull (by rwa [hA.isClosed.closure_eq])

end AbsConvexHull

/-! ### Sharpness counterexample: failure without completeness -/

section IncompleteCounterexample

/-- The incomplete normed subspace `E₀ ⊆ ℓ²(ℕ; ℝ)` spanned by the standard unit basis vectors
`lp.single 2 n 1`, consisting of finitely supported real sequences equipped with the `ℓ²`-norm. -/
noncomputable def finitelySupportedLpTwo : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Submodule.span ℝ (range fun n : ℕ ↦ lp.single 2 n (1 : ℝ))

theorem finitelySupportedLpTwo_def :
    finitelySupportedLpTwo = Submodule.span ℝ (range fun n : ℕ ↦ lp.single 2 n (1 : ℝ)) :=
  rfl

/-- Every element of `finitelySupportedLpTwo` vanishes at all sufficiently large indices. -/
theorem exists_forall_ge_eq_zero_of_mem_finitelySupportedLpTwo
    {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : x ∈ finitelySupportedLpTwo) :
    ∃ N : ℕ, ∀ n ≥ N, x n = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨k, rfl⟩
    refine ⟨k + 1, fun n hn ↦ ?_⟩
    have hnk : n ≠ k := by omega
    simp [lp.single_apply, Pi.single_eq_of_ne hnk]
  · exact ⟨0, fun n _ ↦ rfl⟩
  · rintro y z - - ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    simp [hN₁ n ((le_max_left _ _).trans hn), hN₂ n ((le_max_right _ _).trans hn)]
  · rintro c y - ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    simp [hN n hn]

/-- The harmonic-scaled basis sequence `a_n = (n + 1)⁻¹ • e_n` inside `finitelySupportedLpTwo`. -/
noncomputable def harmonicBasisSeq (n : ℕ) : finitelySupportedLpTwo :=
  ⟨((n : ℝ) + 1)⁻¹ • lp.single 2 n (1 : ℝ),
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self n))⟩

theorem harmonicBasisSeq_def (n : ℕ) :
    harmonicBasisSeq n =
      ⟨((n : ℝ) + 1)⁻¹ • lp.single 2 n (1 : ℝ),
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self n))⟩ :=
  rfl

@[simp, grind =]
theorem coe_harmonicBasisSeq (n : ℕ) :
    (harmonicBasisSeq n : lp (fun _ : ℕ ↦ ℝ) 2) = ((n : ℝ) + 1)⁻¹ • lp.single 2 n (1 : ℝ) :=
  rfl

theorem norm_harmonicBasisSeq (n : ℕ) :
    ‖harmonicBasisSeq n‖ = ((n : ℝ) + 1)⁻¹ := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← Submodule.norm_coe, coe_harmonicBasisSeq, norm_smul, lp.norm_single (by simp), norm_one,
    mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]

/-- The norm-compact subset `{0} ∪ {(n + 1)⁻¹ • e_n | n : ℕ}` of `finitelySupportedLpTwo`. -/
noncomputable def harmonicBasisSet : Set finitelySupportedLpTwo :=
  insert 0 (range harmonicBasisSeq)

theorem harmonicBasisSet_def :
    harmonicBasisSet = insert 0 (range harmonicBasisSeq) :=
  rfl

@[simp, grind =]
theorem mem_harmonicBasisSet_iff {x : finitelySupportedLpTwo} :
    x ∈ harmonicBasisSet ↔ x = 0 ∨ ∃ n : ℕ, harmonicBasisSeq n = x :=
  Iff.rfl

private noncomputable def dyadicHarmonicPartialSum (m : ℕ) : finitelySupportedLpTwo :=
  ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) • harmonicBasisSeq k

private noncomputable def coordDualFinitelySupported (N : ℕ) :
    StrongDual ℝ finitelySupportedLpTwo :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ (y : lp (fun _ : ℕ ↦ ℝ) 2) N
      map_add' := fun y z ↦ rfl
      map_smul' := fun c y ↦ rfl }
    1
    fun y ↦ by
      rw [← Submodule.norm_coe, Real.norm_eq_abs, one_mul]
      exact lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) (y : lp (fun _ : ℕ ↦ ℝ) 2) N

private lemma coordDualFinitelySupported_apply (N : ℕ) (y : finitelySupportedLpTwo) :
    coordDualFinitelySupported N y = (y : lp (fun _ : ℕ ↦ ℝ) 2) N :=
  rfl

private lemma coordDualFinitelySupported_dyadicHarmonicPartialSum {N m : ℕ} (hm : N < m) :
    coordDualFinitelySupported N (dyadicHarmonicPartialSum m) =
      (1 / 2 : ℝ) ^ (N + 1) * ((N : ℝ) + 1)⁻¹ := by
  have hmem : N ∈ Finset.range m := Finset.mem_range.mpr hm
  rw [dyadicHarmonicPartialSum, map_sum, Finset.sum_eq_single N]
  · rw [map_smul, smul_eq_mul, coordDualFinitelySupported_apply, coe_harmonicBasisSeq]
    simp
  · intro k _ hkN
    have hNk : N ≠ k := hkN.symm
    rw [map_smul, smul_eq_mul, coordDualFinitelySupported_apply, coe_harmonicBasisSeq]
    simp [Pi.single_eq_of_ne hNk]
  · intro hN
    exact absurd hmem hN

private lemma sum_half_pow_range (m : ℕ) :
    (1 / 2 : ℝ) ^ m + ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
  have htel : ∑ k ∈ Finset.range m, ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1)) =
      (1 / 2 : ℝ) ^ 0 - (1 / 2 : ℝ) ^ m :=
    Finset.sum_range_sub' (fun k ↦ (1 / 2 : ℝ) ^ k) m
  have hterm : ∀ k : ℕ, (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    ring
  simp only [hterm, pow_zero] at htel
  linarith

private lemma dyadicHarmonicPartialSum_mem_convexHull (m : ℕ) :
    dyadicHarmonicPartialSum m ∈ convexHull ℝ harmonicBasisSet := by
  let w : Option ℕ → ℝ := Option.elim' ((1 / 2 : ℝ) ^ m) (fun k ↦ (1 / 2 : ℝ) ^ (k + 1))
  let z : Option ℕ → finitelySupportedLpTwo := Option.elim' 0 harmonicBasisSeq
  let t : Finset (Option ℕ) := insert none ((Finset.range m).map ⟨some, Option.some_injective ℕ⟩)
  have hnone : none ∉ (Finset.range m).map ⟨some, Option.some_injective ℕ⟩ := by simp
  have hw_nonneg : ∀ i ∈ t, 0 ≤ w i := by
    rintro (_ | k) _ <;> simp [w]
  have hw_sum : ∑ i ∈ t, w i = 1 := by
    rw [Finset.sum_insert hnone, Finset.sum_map]
    exact sum_half_pow_range m
  have hz_mem : ∀ i ∈ t, z i ∈ harmonicBasisSet := by
    rintro (_ | k) _
    · exact Or.inl rfl
    · exact Or.inr ⟨k, rfl⟩
  have hsum_eq : ∑ i ∈ t, w i • z i = dyadicHarmonicPartialSum m := by
    rw [Finset.sum_insert hnone, Finset.sum_map]
    simp [w, z, dyadicHarmonicPartialSum]
  rw [← hsum_eq]
  exact (convex_convexHull ℝ harmonicBasisSet).sum_mem hw_nonneg hw_sum
    fun i hi ↦ subset_convexHull ℝ harmonicBasisSet (hz_mem i hi)

private lemma cauchySeq_dyadicHarmonicPartialSum : CauchySeq dyadicHarmonicPartialSum := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hlim : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  obtain ⟨M, hM⟩ := (hlim.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨M, fun n hn ↦ ?_⟩
  have hdiff : dyadicHarmonicPartialSum n - dyadicHarmonicPartialSum M =
      ∑ k ∈ Finset.Ico M n, (1 / 2 : ℝ) ^ (k + 1) • harmonicBasisSeq k := by
    simp only [dyadicHarmonicPartialSum]
    exact (Finset.sum_Ico_eq_sub _ hn).symm
  rw [dist_eq_norm, hdiff]
  have hterm : ∀ k : ℕ, (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1) :=
    fun k ↦ by ring
  have htel : ∑ k ∈ Finset.Ico M n, ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1)) =
      (1 / 2 : ℝ) ^ M - (1 / 2 : ℝ) ^ n := by
    have h1 := sum_half_pow_range n
    have h2 := sum_half_pow_range M
    have h3 : ∑ k ∈ Finset.Ico M n, (1 / 2 : ℝ) ^ (k + 1) =
        (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1)) -
          ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) :=
      Finset.sum_Ico_eq_sub (fun k ↦ (1 / 2 : ℝ) ^ (k + 1)) hn
    simp only [hterm]
    linarith
  calc
    ‖∑ k ∈ Finset.Ico M n, (1 / 2 : ℝ) ^ (k + 1) • harmonicBasisSeq k‖
      ≤ ∑ k ∈ Finset.Ico M n, ‖(1 / 2 : ℝ) ^ (k + 1) • harmonicBasisSeq k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Ico M n, ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [hterm k, norm_smul, norm_harmonicBasisSeq,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1))]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hk1)
    _ = (1 / 2 : ℝ) ^ M - (1 / 2 : ℝ) ^ n := htel
    _ ≤ (1 / 2 : ℝ) ^ M := sub_le_self _ (by positivity)
    _ < ε := hM M le_rfl

/-- The normed subspace `finitelySupportedLpTwo` of finitely supported sequences in `ℓ²(ℕ; ℝ)` is
not complete. -/
theorem not_completeSpace_finitelySupportedLpTwo :
    ¬ CompleteSpace finitelySupportedLpTwo := by
  intro hcomp
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete cauchySeq_dyadicHarmonicPartialSum
  obtain ⟨N, hN⟩ := exists_forall_ge_eq_zero_of_mem_finitelySupportedLpTwo x.property
  have hcoord : Tendsto (fun m ↦ coordDualFinitelySupported N (dyadicHarmonicPartialSum m))
      atTop (𝓝 (coordDualFinitelySupported N x)) :=
    ((coordDualFinitelySupported N).continuous.tendsto x).comp hx
  have hev : (fun m ↦ coordDualFinitelySupported N (dyadicHarmonicPartialSum m)) =ᶠ[atTop]
      fun _ ↦ (1 / 2 : ℝ) ^ (N + 1) * ((N : ℝ) + 1)⁻¹ := by
    filter_upwards [eventually_gt_atTop N] with m hm
    exact coordDualFinitelySupported_dyadicHarmonicPartialSum hm
  have heq : coordDualFinitelySupported N x = (1 / 2 : ℝ) ^ (N + 1) * ((N : ℝ) + 1)⁻¹ :=
    tendsto_nhds_unique hcoord
      ((tendsto_const_nhds (x := (1 / 2 : ℝ) ^ (N + 1) * ((N : ℝ) + 1)⁻¹)).congr' hev.symm)
  have hxN : coordDualFinitelySupported N x = 0 := hN N le_rfl
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (N + 1) * ((N : ℝ) + 1)⁻¹ := by positivity
  linarith

/-- The set `harmonicBasisSet = {0} ∪ {(n + 1)⁻¹ • e_n | n : ℕ}` is norm-compact in
`finitelySupportedLpTwo`. -/
theorem isCompact_harmonicBasisSet : IsCompact harmonicBasisSet := by
  have htend : Tendsto harmonicBasisSeq atTop (𝓝 (0 : finitelySupportedLpTwo)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_harmonicBasisSeq, one_div] using
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact htend.isCompact_insert_range

/-- The set `harmonicBasisSet` is weakly compact in `finitelySupportedLpTwo`. -/
theorem isCompact_toWeakSpace_harmonicBasisSet :
    IsCompact (toWeakSpace ℝ finitelySupportedLpTwo '' harmonicBasisSet) :=
  isCompact_harmonicBasisSet.image (toWeakSpaceCLM ℝ finitelySupportedLpTwo).continuous

/-- **Failure of Krein–Šmulian weak compactness without completeness**: in the incomplete normed
space `finitelySupportedLpTwo ⊆ ℓ²(ℕ; ℝ)`, the norm-compact (hence weakly compact) set
`harmonicBasisSet` has a convex hull whose weak closure is not weakly compact. -/
theorem not_isCompact_closure_toWeakSpace_convexHull_harmonicBasisSet :
    ¬ IsCompact
      (closure (toWeakSpace ℝ finitelySupportedLpTwo '' convexHull ℝ harmonicBasisSet)) := by
  intro hcomp
  obtain ⟨x, σ, hσ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
    dyadicHarmonicPartialSum_mem_convexHull
  obtain ⟨N, hN⟩ := exists_forall_ge_eq_zero_of_mem_finitelySupportedLpTwo x.property
  have hcoord : Tendsto
      (fun j ↦ coordDualFinitelySupported N (dyadicHarmonicPartialSum (σ j)))
      atTop (𝓝 (coordDualFinitelySupported N x)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim (coordDualFinitelySupported N)
  have hev : (fun j ↦ coordDualFinitelySupported N (dyadicHarmonicPartialSum (σ j))) =ᶠ[atTop]
      fun _ ↦ (1 / 2 : ℝ) ^ (N + 1) * ((N : ℝ) + 1)⁻¹ := by
    filter_upwards [eventually_gt_atTop N] with j hj
    exact coordDualFinitelySupported_dyadicHarmonicPartialSum (hj.trans_le (hσ.id_le j))
  have heq : coordDualFinitelySupported N x = (1 / 2 : ℝ) ^ (N + 1) * ((N : ℝ) + 1)⁻¹ :=
    tendsto_nhds_unique hcoord
      ((tendsto_const_nhds (x := (1 / 2 : ℝ) ^ (N + 1) * ((N : ℝ) + 1)⁻¹)).congr' hev.symm)
  have hxN : coordDualFinitelySupported N x = 0 := hN N le_rfl
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (N + 1) * ((N : ℝ) + 1)⁻¹ := by positivity
  linarith

end IncompleteCounterexample

end NormedSpace
