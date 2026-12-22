/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.DavisFigiel
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecificLimits.Basic
import PaperLib.Analysis.LocallyConvex.GrothendieckPietsch
import PaperLib.Analysis.LocallyConvex.HomomorphismDuality
import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule

/-!
# Multi-Hilbert, Multi-Reflexive, Schwartz, and Strongly Nuclear Locally Convex Spaces

Structural theory, factorizations, permanence, and witnesses for multi-Hilbert (`IsMultiHilbert`),
multi-reflexive (`IsMultiReflexive`), Schwartz (`IsSchwartzSpace`), nuclear (`IsNuclearSpace`), and
strongly nuclear (`IsStronglyNuclearSpace`) locally convex spaces over `ℝ`.

## Main declarations

- Multi-Hilbert / multi-reflexive: `IsMultiHilbert`, `IsMultiReflexive`,
  `isMultiHilbert_of_embedding`, `isMultiReflexive_of_embedding`,
  `isMultiHilbert_iff_exists_withSeminorms_isHilbert`, `IsMultiHilbert.toIsMultiReflexive`,
  `IsMultiHilbert.exists_factor_hilbert`, `IsMultiReflexive.exists_factor_reflexive`,
  `IsMultiReflexive.surjective_inclusionInDoubleDual_of_banach`, `IsMultiHilbert.of_isEmbedding`,
  `IsMultiReflexive.of_isEmbedding`, `IsMultiHilbert.of_continuousLinearEquiv`,
  `IsMultiReflexive.of_continuousLinearEquiv`, `IsMultiHilbert.pi`, `IsMultiReflexive.pi`,
  `IsMultiHilbert.of_isOpenMap_surjective`.
- Schwartz: `IsSchwartzSpace.exists_factor_isCompactOperator`,
  `IsSchwartzSpace.isCompactOperator_of_clm`, `isSchwartzSpace_iff_forall_clm_isCompactOperator`,
  `isSchwartzSpace_iff_precompact_nhds`, `IsSchwartzSpace.toIsMultiReflexive`,
  `IsSchwartzSpace.of_isEmbedding`, `IsSchwartzSpace.of_isOpenMap_surjective`,
  `IsSchwartzSpace.pi`, `IsSchwartzSpace.of_finalLocallyConvexTopology_nat`.
- Strongly nuclear / nuclear & witnesses: `IsRapidlyDecreasing`, `IsStronglyNuclearSpace`,
  `IsStronglyNuclearSpace.toIsNuclearSpace`, `IsNuclearSpace.toIsMultiHilbert`,
  `IsNuclearSpace.isSeparable_range_clm`, `IsStronglyNuclearSpace.of_isInducing`,
  `IsStronglyNuclearSpace.of_continuousLinearEquiv`, `IsStronglyNuclearSpace.pi`,
  `isStronglyNuclearSpace_of_countable_basis`,
  `isStronglyNuclearSpace_of_finest_countable_spanning`,
  `IsStronglyNuclearSpace.of_finiteDimensional`, `euclideanSpace_fin_two_multiclass_witness`,
  `lp_two_multiHilbert_not_schwartz_witness`, `not_isMultiReflexive_lp_one`.

## References

* Arkady Leiderman, Vladimir Uspenskij, *Is the free locally convex space $L(X)$ nuclear?*,
  arXiv:2106.13413 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Function Metric NormedSpace Set Topology
open scoped ENNReal NNReal Pointwise

universe u

/-! ### Multi-Hilbert and multi-reflexive locally convex spaces -/

section MultiHilbertAndReflexive

/-- A real topological vector space `E : Type u` is **multi-Hilbert** (`IsMultiHilbert E`) if
it embeds linearly and topologically into a product `∀ i : ι, H i` of real Hilbert spaces. -/
@[mk_iff]
class IsMultiHilbert (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] : Prop where
  /-- There exists a linear topological embedding into a product of real Hilbert spaces. -/
  exists_embedding :
    ∃ (ι : Type u) (H : ι → Type u)
      (_ : ∀ i, NormedAddCommGroup (H i)) (_ : ∀ i, InnerProductSpace ℝ (H i))
      (_ : ∀ i, CompleteSpace (H i)) (Φ : E →L[ℝ] ∀ i, H i),
      Topology.IsEmbedding Φ

/-- A real topological vector space `E : Type u` is **multi-reflexive** (`IsMultiReflexive E`)
if it embeds linearly and topologically into a product `∀ i : ι, F i` of reflexive real Banach
spaces. -/
@[mk_iff]
class IsMultiReflexive (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] : Prop where
  /-- There exists a linear topological embedding into a product of reflexive real Banach spaces. -/
  exists_embedding :
    ∃ (ι : Type u) (F : ι → Type u)
      (_ : ∀ i, NormedAddCommGroup (F i)) (_ : ∀ i, NormedSpace ℝ (F i))
      (_ : ∀ i, CompleteSpace (F i))
      (_ : ∀ i, Function.Surjective (inclusionInDoubleDual ℝ (F i)))
      (Φ : E →L[ℝ] ∀ i, F i),
      Topology.IsEmbedding Φ

section BasicConsequences

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

private theorem isHilbert_normSeminorm_comp_clm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : E →L[ℝ] H) :
    ((normSeminorm ℝ H).comp f.toLinearMap).IsHilbert := fun x y ↦ by
  change ‖f (x + y)‖ * ‖f (x + y)‖ + ‖f (x - y)‖ * ‖f (x - y)‖ =
    2 * (‖f x‖ * ‖f x‖ + ‖f y‖ * ‖f y‖)
  rw [map_add, map_sub]; exact parallelogram_law_with_norm_mul ℝ (f x) (f y)

private theorem withSeminorms_of_isInducing_pi {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)] {Φ : E →L[ℝ] ∀ i, G i}
    (hΦ : Topology.IsInducing Φ) : WithSeminorms (fun i : ι ↦
      (normSeminorm ℝ (G i)).comp ((LinearMap.proj i).comp Φ.toLinearMap)) := by
  have h1 := hΦ.withSeminorms ((withSeminorms_pi (𝕜 := ℝ) (E := G) fun i ↦
    norm_withSeminorms ℝ (G i)).congr_equiv (Equiv.sigmaPUnit ι).symm)
  convert h1 using 1; ext i x; rfl

/-- Every multi-Hilbert space is Hausdorff. -/
theorem IsMultiHilbert.t2Space [h : IsMultiHilbert E] : T2Space E :=
  let ⟨_, _, _, _, _, _, hΦ⟩ := h.exists_embedding; hΦ.t2Space

/-- Every multi-reflexive space is Hausdorff. -/
theorem IsMultiReflexive.t2Space [h : IsMultiReflexive E] : T2Space E :=
  let ⟨_, _, _, _, _, _, _, hΦ⟩ := h.exists_embedding; hΦ.t2Space

/-- Every multi-reflexive space is locally convex (and a topological vector space). -/
theorem IsMultiReflexive.locallyConvexSpace [h : IsMultiReflexive E] :
    IsTopologicalAddGroup E ∧ ContinuousSMul ℝ E ∧ LocallyConvexSpace ℝ E :=
  let ⟨_, _, _, _, _, _, _, hΦ⟩ := h.exists_embedding
  let hw := withSeminorms_of_isInducing_pi hΦ.isInducing
  ⟨hw.isTopologicalAddGroup, hw.continuousSMul, hw.toLocallyConvexSpace⟩

/-- Every multi-Hilbert space is locally convex (and a topological vector space). -/
theorem IsMultiHilbert.locallyConvexSpace [h : IsMultiHilbert E] :
    IsTopologicalAddGroup E ∧ ContinuousSMul ℝ E ∧ LocallyConvexSpace ℝ E :=
  let ⟨_, _, _, _, _, _, hΦ⟩ := h.exists_embedding
  let hw := withSeminorms_of_isInducing_pi hΦ.isInducing
  ⟨hw.isTopologicalAddGroup, hw.continuousSMul, hw.toLocallyConvexSpace⟩

end BasicConsequences

section UniverseIndependence

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

private theorem isEmbedding_toLocalCompletion_of_withSeminorms {ι : Type*}
    {p : SeminormFamily ℝ E ι} (hp : WithSeminorms p) (hsep : ∀ x : E, x ≠ 0 → ∃ i, p i x ≠ 0) :
    Topology.IsEmbedding (ContinuousLinearMap.pi fun i : ι ↦
      ({ toFun := (p i).toLocalCompletion, map_add' := (p i).toLocalCompletion.map_add
         map_smul' := (p i).toLocalCompletion.map_smul
         cont := let : IsTopologicalAddGroup E := hp.isTopologicalAddGroup
           (p i).continuous_toLocalCompletion (hp.continuous_seminorm i) } :
        E →L[ℝ] (p i).LocalCompletion)) := by
  let Φ := ContinuousLinearMap.pi fun i : ι ↦
    ({ toFun := (p i).toLocalCompletion, map_add' := (p i).toLocalCompletion.map_add
       map_smul' := (p i).toLocalCompletion.map_smul
       cont := let : IsTopologicalAddGroup E := hp.isTopologicalAddGroup
         (p i).continuous_toLocalCompletion (hp.continuous_seminorm i) } :
      E →L[ℝ] (p i).LocalCompletion)
  refine ⟨⟨?_⟩, ?_⟩
  · have hind : WithSeminorms (topology := TopologicalSpace.induced Φ inferInstance) p := by
      have h1 := Φ.toLinearMap.withSeminorms_induced ((withSeminorms_pi (𝕜 := ℝ)
        (E := fun i ↦ (p i).LocalCompletion) fun i ↦
          norm_withSeminorms ℝ (p i).LocalCompletion).congr_equiv (Equiv.sigmaPUnit ι).symm)
      convert h1 using 1; ext i x
      exact (Seminorm.norm_toLocalCompletion (p i) x).symm
    exact hp.withSeminorms_eq.trans
      (WithSeminorms.withSeminorms_eq (t := TopologicalSpace.induced Φ inferInstance) hind).symm
  · rw [injective_iff_map_eq_zero]; intro x hx; by_contra hx0
    obtain ⟨i, hi⟩ := hsep x hx0
    have h0 := congrArg (fun f : ∀ j : ι, (p j).LocalCompletion ↦ ‖f i‖) hx
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, Seminorm.norm_toLocalCompletion, Pi.zero_apply, norm_zero] at h0
    exact hi h0

private theorem withSeminorms_range_coord {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    (Φ : E →L[ℝ] ∀ i, G i) (hΦ : Topology.IsEmbedding Φ) :
    let p_coord : ι → Seminorm ℝ E := fun i ↦
      (normSeminorm ℝ (G i)).comp ((LinearMap.proj i).comp Φ.toLinearMap)
    let ι₀ : Type u := {p : Seminorm ℝ E // p ∈ Set.range p_coord}
    WithSeminorms (Subtype.val : SeminormFamily ℝ E ι₀) ∧
      ∀ x : E, x ≠ 0 → ∃ q : ι₀, q.val x ≠ 0 := by
  intro p_coord ι₀
  refine ⟨(withSeminorms_of_isInducing_pi hΦ.isInducing).congr
    (fun ⟨_, i, rfl⟩ ↦ ⟨{i}, 1, by simp [p_coord]⟩)
    (fun i ↦ ⟨{⟨p_coord i, i, rfl⟩}, 1, by simp [p_coord]⟩), fun x hx0 ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (fun h ↦ hx0 (hΦ.injective (h.trans (map_zero Φ).symm)))
  exact ⟨⟨p_coord i, i, rfl⟩, by simpa [p_coord] using norm_ne_zero_iff.2 hi⟩

/-- Universe-independence of `IsMultiHilbert`: any linear topological embedding of `E : Type u` into
a product of real Hilbert spaces in arbitrary universes implies `IsMultiHilbert E`. -/
theorem isMultiHilbert_of_embedding {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    (Φ : E →L[ℝ] ∀ i, H i) (hΦ : Topology.IsEmbedding Φ) :
    IsMultiHilbert E := by
  let p_coord : ι → Seminorm ℝ E := fun i ↦
    (normSeminorm ℝ (H i)).comp ((LinearMap.proj i).comp Φ.toLinearMap)
  let ι₀ : Type u := {p : Seminorm ℝ E // p ∈ Set.range p_coord}
  obtain ⟨hw₀, hsep⟩ := withSeminorms_range_coord Φ hΦ
  have hp₀_hilb : ∀ q : ι₀, q.val.IsHilbert := fun ⟨_, i, h⟩ ↦
    h ▸ isHilbert_normSeminorm_comp_clm ((ContinuousLinearMap.proj i).comp Φ)
  exact ⟨⟨ι₀, fun q ↦ q.val.LocalCompletion, fun _ ↦ inferInstance,
    fun q ↦ Seminorm.LocalCompletion.innerProductSpace (hp₀_hilb q),
    fun _ ↦ inferInstance, _, isEmbedding_toLocalCompletion_of_withSeminorms hw₀ hsep⟩⟩

/-- Universe-independence of `IsMultiReflexive`: any linear topological embedding of `E : Type u`
into a product of reflexive real Banach spaces in arbitrary universes implies
`IsMultiReflexive E`. -/
theorem isMultiReflexive_of_embedding {ι : Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, CompleteSpace (F i)]
    (hF_refl : ∀ i, Function.Surjective (inclusionInDoubleDual ℝ (F i)))
    (Φ : E →L[ℝ] ∀ i, F i) (hΦ : Topology.IsEmbedding Φ) :
    IsMultiReflexive E := by
  let p_coord : ι → Seminorm ℝ E := fun i ↦
    (normSeminorm ℝ (F i)).comp ((LinearMap.proj i).comp Φ.toLinearMap)
  let ι₀ : Type u := {p : Seminorm ℝ E // p ∈ Set.range p_coord}
  obtain ⟨hw₀, hsep⟩ := withSeminorms_range_coord Φ hΦ
  have hp₀_refl : ∀ q : ι₀,
      Function.Surjective (inclusionInDoubleDual ℝ q.val.LocalCompletion) := by
    rintro ⟨q, i, rfl⟩
    let L : E →ₗ[ℝ] F i := (LinearMap.proj i).comp Φ.toLinearMap
    let hL_bound : ∀ x : E, ‖L x‖ ≤ 1 * p_coord i x := fun x ↦ by simp [p_coord, L]
    let f := (p_coord i).localCompletionLift L 1 hL_bound
    let ιL : (p_coord i).LocalCompletion →ₗᵢ[ℝ] F i :=
      { toLinearMap := f.toLinearMap, norm_map' := fun z ↦ by
          induction z using (p_coord i).localCompletionInduction with
          | hclosed => exact isClosed_eq (continuous_norm.comp f.continuous) continuous_norm
          | ih a =>
            have hf := (p_coord i).localCompletionLift_apply_toLocalCompletion L 1 hL_bound a
            change ‖f ((p_coord i).toLocalCompletion a)‖ = ‖(p_coord i).toLocalCompletion a‖
            rw [show f ((p_coord i).toLocalCompletion a) = L a from hf,
              Seminorm.norm_toLocalCompletion]; rfl }
    let S : Submodule ℝ (F i) := LinearMap.range ιL.toLinearMap
    let e : (p_coord i).LocalCompletion ≃ₗᵢ[ℝ] S := LinearIsometryEquiv.ofSurjective
      { toLinearMap := ιL.toLinearMap.codRestrict S fun z ↦ LinearMap.mem_range_self _ z
        norm_map' := fun z ↦ ιL.norm_map z } fun ⟨_, z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩
    exact (ContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff
      e.toContinuousLinearEquiv).2 (S.surjective_inclusionInDoubleDual
        ιL.isometry.isClosedEmbedding.isClosed_range (hF_refl i))
  refine ⟨⟨ι₀, fun q ↦ q.val.LocalCompletion, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, hp₀_refl, _, isEmbedding_toLocalCompletion_of_withSeminorms hw₀ hsep⟩⟩

/-- A Hausdorff space whose topology is generated by a family of Hilbert seminorms is
multi-Hilbert. -/
theorem IsMultiHilbert.of_withSeminorms_isHilbert [T2Space E] {ι : Type*}
    {p : SeminormFamily ℝ E ι} (hp : WithSeminorms p) (hhilb : ∀ i, (p i).IsHilbert) :
    IsMultiHilbert E :=
  have : IsTopologicalAddGroup E := hp.isTopologicalAddGroup
  let : ∀ i, InnerProductSpace ℝ (p i).LocalCompletion :=
    fun i ↦ Seminorm.LocalCompletion.innerProductSpace (hhilb i)
  isMultiHilbert_of_embedding
    (ContinuousLinearMap.pi fun i ↦
      ({ toFun := (p i).toLocalCompletion, map_add' := (p i).toLocalCompletion.map_add
         map_smul' := (p i).toLocalCompletion.map_smul
         cont := (p i).continuous_toLocalCompletion (hp.continuous_seminorm i) } :
        E →L[ℝ] (p i).LocalCompletion))
    (isEmbedding_toLocalCompletion_of_withSeminorms hp fun x hx ↦ hp.separating_of_T1 x hx)

/-- A Hausdorff locally convex space is multi-Hilbert if and only if its topology is generated by
a family of Hilbert seminorms. -/
theorem isMultiHilbert_iff_exists_withSeminorms_isHilbert [T2Space E] :
    IsMultiHilbert E ↔
      ∃ (ι : Type u) (p : SeminormFamily ℝ E ι), WithSeminorms p ∧ ∀ i, (p i).IsHilbert := by
  refine ⟨fun h ↦ ?_, fun ⟨_, p, hp, hhilb⟩ ↦ IsMultiHilbert.of_withSeminorms_isHilbert hp hhilb⟩
  obtain ⟨ι, H, _, _, _, Φ, hΦ⟩ := h.exists_embedding
  exact ⟨ι, fun i ↦ (normSeminorm ℝ (H i)).comp ((LinearMap.proj i).comp Φ.toLinearMap),
    withSeminorms_of_isInducing_pi hΦ.isInducing,
    fun i ↦ isHilbert_normSeminorm_comp_clm ((ContinuousLinearMap.proj i).comp Φ)⟩

end UniverseIndependence

section ImplicationAndFactorization

/-- Every multi-Hilbert locally convex space is multi-reflexive (since Hilbert spaces are
uniformly convex and hence reflexive by Milman–Pettis). -/
theorem IsMultiHilbert.toIsMultiReflexive {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [h : IsMultiHilbert E] : IsMultiReflexive E := by
  obtain ⟨ι, H, _, _, _, Φ, hΦ⟩ := h.exists_embedding
  exact ⟨⟨ι, H, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace, Φ, hΦ⟩⟩

private theorem piLp_two_surjective_inclusionInDoubleDual {κ : Type*} [Fintype κ]
    {G : κ → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    (hG : ∀ i, Function.Surjective (inclusionInDoubleDual ℝ (G i))) :
    Function.Surjective (inclusionInDoubleDual ℝ (PiLp 2 G)) := by
  classical
  intro Ψ
  let proj : ∀ i : κ, PiLp 2 G →L[ℝ] G i := fun i ↦
    { toFun := fun v ↦ v i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      cont := PiLp.continuous_apply 2 G i }
  let incl : ∀ i : κ, G i →L[ℝ] PiLp 2 G := fun i ↦
    ({ toFun := PiLp.single 2 i, map_add' := fun _ _ ↦ PiLp.single_add 2 i
       map_smul' := fun _ _ ↦ by
         ext j; by_cases hj : j = i
         · subst hj; simp
         · simp [hj] } : G i →ₗ[ℝ] PiLp 2 G).mkContinuous 1 fun a ↦ by
      simp [PiLp.norm_single]
  have hsum_id : ∀ v : PiLp 2 G, (∑ i : κ, incl i (proj i v)) = v := fun v ↦ by
    ext j
    change (WithLp.ofLp (∑ i : κ, incl i (proj i v))) j = v j
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [incl, proj, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.coe_mk']
    rw [Finset.sum_eq_single j (fun _ _ hij ↦ by simp [hij])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp; rfl
  choose x hx using fun i : κ ↦
    hG i (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.precomp ℝ (proj i)) Ψ)
  refine ⟨WithLp.toLp 2 x, ContinuousLinearMap.ext fun φ ↦ ?_⟩
  have hφ : φ = ∑ i : κ, (φ.comp (incl i)).comp (proj i) := by
    ext v; simpa [map_sum] using (congrArg φ (hsum_id v)).symm
  rw [dual_def]; conv_lhs => rw [hφ]
  conv_rhs => rw [hφ]
  rw [FunLike.coe_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hxi := congrArg (fun Φ : StrongDual ℝ (StrongDual ℝ (G i)) ↦ Φ (φ.comp (incl i))) (hx i)
  change φ (PiLp.single 2 i (x i)) = Ψ ((φ.comp (incl i)).comp (proj i))
  simpa [dual_def, incl, proj] using hxi

private theorem factor_through_embedding_piLp_two {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    (Φ : E →L[ℝ] ∀ i, G i) (hΦ : Topology.IsEmbedding Φ)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (f : E →L[ℝ] B) :
    ∃ (s : Finset ι) (F : Submodule ℝ (PiLp 2 (fun i : s ↦ G i)))
      (_ : IsClosed (F : Set (PiLp 2 (fun i : s ↦ G i))))
      (g : E →L[ℝ] F) (p : F →L[ℝ] B), f = p.comp g := by
  have hp := withSeminorms_of_isInducing_pi hΦ.isInducing
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous hp ((normSeminorm ℝ B).comp f.toLinearMap)
    (continuous_norm.comp f.continuous)
  let G_s := PiLp 2 (fun i : s ↦ G i)
  let g₀ : E →L[ℝ] G_s :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : s ↦ Φ x i)
      map_add' := fun x y ↦ by
        rw [← WithLp.toLp_add]; congr 1; ext i; exact congrFun (map_add Φ x y) i.val
      map_smul' := fun c x ↦ by
        rw [← WithLp.toLp_smul]; congr 1; ext i; exact congrFun (map_smul Φ c x) i.val
      cont := (PiLp.continuous_toLp 2 (fun i : s ↦ G i)).comp
        (continuous_pi fun i ↦ (continuous_apply i.val).comp Φ.continuous) }
  let F : Submodule ℝ G_s := (LinearMap.range g₀.toLinearMap).topologicalClosure
  let g : E →L[ℝ] F := g₀.codRestrict F fun x ↦ subset_closure (LinearMap.mem_range_self _ x)
  have hg_dense : DenseRange g := by
    rw [denseRange_iff_closure_range, ← Set.univ_subset_iff]; intro y _
    have hrange : ((↑) : F → G_s) '' Set.range g = LinearMap.range g₀.toLinearMap := by
      ext z; constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩; exact ⟨g x, ⟨x, rfl⟩, rfl⟩
    have hy_cl : (y : G_s) ∈ closure (((↑) : F → G_s) '' Set.range g) := by
      rw [hrange, ← Submodule.topologicalClosure_coe]; exact y.property
    rwa [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  have hbound : ∀ x : E, ‖f x‖ ≤ (C : ℝ) * ‖g x‖ := fun x ↦ (hC x).trans (by
    rw [smul_apply, NNReal.smul_def, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le (norm_nonneg (g x))
      fun i hi ↦ ?_) C.coe_nonneg
    change ‖Φ x i‖ ≤ ‖g₀ x‖; simpa [g₀] using PiLp.norm_apply_le (g₀ x) ⟨i, hi⟩)
  refine ⟨s, F, (LinearMap.range g₀.toLinearMap).isClosed_topologicalClosure, g,
    f.toLinearMap.extendOfNorm g.toLinearMap, ?_⟩
  ext x; exact (LinearMap.extendOfNorm_eq hg_dense ⟨(C : ℝ), hbound⟩ x).symm

/-- **Hilbert factorization**: if `E` is multi-Hilbert and `B` is a real Banach space, then every
continuous linear map `f : E →L[ℝ] B` factors as `f = p.comp g` through a real Hilbert space
`H`. -/
theorem IsMultiHilbert.exists_factor_hilbert {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [h : IsMultiHilbert E]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (f : E →L[ℝ] B) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (g : E →L[ℝ] H) (p : H →L[ℝ] B), f = p.comp g := by
  obtain ⟨_, _, _, _, _, Φ, hΦ⟩ := h.exists_embedding
  obtain ⟨_, F, hF_closed, g, p, hfac⟩ := factor_through_embedding_piLp_two Φ hΦ f
  have : CompleteSpace F := hF_closed.completeSpace_coe
  exact ⟨F, inferInstance, inferInstance, inferInstance, g, p, hfac⟩

/-- **Reflexive factorization**: if `E` is multi-reflexive and `B` is a real Banach space, then
every continuous linear map `f : E →L[ℝ] B` factors as `f = p.comp g` through a reflexive real
Banach space `F`. -/
theorem IsMultiReflexive.exists_factor_reflexive {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [h : IsMultiReflexive E]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (f : E →L[ℝ] B) :
    ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : CompleteSpace F)
      (_ : Function.Surjective (inclusionInDoubleDual ℝ F))
      (g : E →L[ℝ] F) (p : F →L[ℝ] B), f = p.comp g := by
  obtain ⟨_, F₀, _, _, _, hF₀_refl, Φ, hΦ⟩ := h.exists_embedding
  obtain ⟨s, F, hF_closed, g, p, hfac⟩ := factor_through_embedding_piLp_two Φ hΦ f
  have : CompleteSpace F := hF_closed.completeSpace_coe
  have hpi_refl :=
    piLp_two_surjective_inclusionInDoubleDual (G := fun i : s ↦ F₀ i) fun i ↦ hF₀_refl i
  exact ⟨F, inferInstance, inferInstance, inferInstance,
    F.surjective_inclusionInDoubleDual hF_closed hpi_refl, g, p, hfac⟩

/-- A real Banach space that is multi-reflexive is reflexive. -/
theorem IsMultiReflexive.surjective_inclusionInDoubleDual_of_banach {B : Type u}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] [IsMultiReflexive B] :
    Function.Surjective (inclusionInDoubleDual ℝ B) := by
  obtain ⟨F, _, _, _, hF_refl, g, p, hfac⟩ :=
    IsMultiReflexive.exists_factor_reflexive (ContinuousLinearMap.id ℝ B)
  have hid : ∀ x : B, p (g x) = x := fun x ↦ congrArg (fun T : B →L[ℝ] B ↦ T x) hfac.symm
  let S : Submodule ℝ F := LinearMap.range g.toLinearMap
  have hS_closed : IsClosed (S : Set F) := by
    have heq : (S : Set F) = (g.comp p - ContinuousLinearMap.id ℝ F) ⁻¹' {0} := by
      ext y; simp only [SetLike.mem_coe, Set.mem_preimage, sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Set.mem_singleton_iff,
        sub_eq_zero]
      exact ⟨fun ⟨x, hx⟩ ↦ by change g.toLinearMap x = y at hx; rw [← hx]; exact congrArg g (hid x),
        fun hy ↦ ⟨p y, hy⟩⟩
    rw [heq]; exact isClosed_singleton.preimage ((g.comp p).continuous.sub continuous_id)
  let e : B ≃L[ℝ] S :=
    { toFun := fun x ↦ ⟨g x, LinearMap.mem_range_self g.toLinearMap x⟩, invFun := fun y ↦ p y
      left_inv := hid
      right_inv := fun y ↦ Subtype.ext (by
        obtain ⟨x, hx⟩ :=
            y.property; change g (p y.val) = y.val; rw [← hx]; exact congrArg g (hid x))
      map_add' := fun _ _ ↦ Subtype.ext (map_add g _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul g _ _)
      continuous_toFun := g.continuous.subtype_mk _
      continuous_invFun := p.continuous.comp continuous_subtypeVal }
  exact (ContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff e).2
    (S.surjective_inclusionInDoubleDual hS_closed hF_refl)

end ImplicationAndFactorization

section Permanence

/-- Multi-Hilbertness transfers backwards along any continuous linear topological embedding. -/
theorem IsMultiHilbert.of_isEmbedding {E : Type u} {F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [hF : IsMultiHilbert F]
    (ι : E →L[ℝ] F) (hι : Topology.IsEmbedding ι) : IsMultiHilbert E :=
  let ⟨_, _, _, _, _, Φ, hΦ⟩ := hF.exists_embedding
  isMultiHilbert_of_embedding (Φ.comp ι) (hΦ.comp hι)

/-- Multi-reflexivity transfers backwards along any continuous linear topological embedding. -/
theorem IsMultiReflexive.of_isEmbedding {E : Type u} {F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [hF : IsMultiReflexive F] (ι : E →L[ℝ] F) (hι : Topology.IsEmbedding ι) : IsMultiReflexive E :=
  let ⟨_, _, _, _, _, hG_refl, Φ, hΦ⟩ := hF.exists_embedding
  isMultiReflexive_of_embedding hG_refl (Φ.comp ι) (hΦ.comp hι)

/-- Multi-Hilbertness transfers along a continuous linear equivalence. -/
theorem IsMultiHilbert.of_continuousLinearEquiv {E : Type u} {F : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsMultiHilbert F] (e : E ≃L[ℝ] F) : IsMultiHilbert E :=
  IsMultiHilbert.of_isEmbedding e.toContinuousLinearMap e.toHomeomorph.isEmbedding

/-- Multi-reflexivity transfers along a continuous linear equivalence. -/
theorem IsMultiReflexive.of_continuousLinearEquiv {E : Type u} {F : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsMultiReflexive F] (e : E ≃L[ℝ] F) : IsMultiReflexive E :=
  IsMultiReflexive.of_isEmbedding e.toContinuousLinearMap e.toHomeomorph.isEmbedding

private theorem isEmbedding_pi_embedding {κ : Type*} {E : κ → Type*} {ι : κ → Type*}
    {G : ∀ k, ι k → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℝ (E k)] [∀ k, TopologicalSpace (E k)]
    [∀ k i, NormedAddCommGroup (G k i)] [∀ k i, NormedSpace ℝ (G k i)]
    (Φ : ∀ k, E k →L[ℝ] ∀ i, G k i) (hΦ : ∀ k, Topology.IsEmbedding (Φ k)) :
    Topology.IsEmbedding
      ({ toFun := fun (x : ∀ k, E k) (p : Σ k : κ, ι k) ↦ Φ p.1 (x p.1) p.2
         map_add' := fun _ _ ↦ by ext; simp
         map_smul' := fun _ _ ↦ by ext; simp
         cont := continuous_pi fun p ↦
           (continuous_apply p.2).comp ((Φ p.1).continuous.comp (continuous_apply p.1)) } :
        (∀ k, E k) →L[ℝ] ∀ p : Σ k : κ, ι k, G p.1 p.2) := by
  let Ψ : (∀ k, E k) →L[ℝ] ∀ p : Σ k : κ, ι k, G p.1 p.2 :=
    { toFun := fun x p ↦ Φ p.1 (x p.1) p.2, map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      cont := continuous_pi fun p ↦
        (continuous_apply p.2).comp ((Φ p.1).continuous.comp (continuous_apply p.1)) }
  refine ⟨⟨le_antisymm Ψ.continuous.le_induced ?_⟩, fun x y hxy ↦ ?_⟩
  · change TopologicalSpace.induced Ψ inferInstance ≤
      ⨅ k : κ, TopologicalSpace.induced (fun x : ∀ j, E j ↦ x k) inferInstance
    refine le_iInf fun k ↦ ?_
    rw [(hΦ k).isInducing.eq_induced, induced_compose]
    have hcomp : ((Φ k) ∘ fun x : ∀ j, E j ↦ x k) =
        (fun f : ∀ p : Σ j, ι j, G p.1 p.2 ↦ fun i ↦ f ⟨k, i⟩) ∘ Ψ := rfl
    rw [hcomp, ← induced_compose]
    exact induced_mono (continuous_pi fun i ↦
      continuous_apply (i := (⟨k, i⟩ : Σ j, ι j))).le_induced
  · funext k; apply (hΦ k).injective; funext i
    exact congrArg (fun f : ∀ p : Σ k : κ, ι k, G p.1 p.2 ↦ f ⟨k, i⟩) hxy

/-- Arbitrary products of multi-Hilbert spaces are multi-Hilbert. -/
theorem IsMultiHilbert.pi {κ : Type*} {E : κ → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℝ (E k)] [∀ k, TopologicalSpace (E k)]
    [hE : ∀ k, IsMultiHilbert (E k)] : IsMultiHilbert (∀ k, E k) := by
  choose ι H instN instI instC Φ hΦ using fun k ↦ (hE k).exists_embedding
  exact isMultiHilbert_of_embedding _ (isEmbedding_pi_embedding Φ hΦ)

/-- Arbitrary products of multi-reflexive spaces are multi-reflexive. -/
theorem IsMultiReflexive.pi {κ : Type*} {E : κ → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℝ (E k)] [∀ k, TopologicalSpace (E k)]
    [hE : ∀ k, IsMultiReflexive (E k)] : IsMultiReflexive (∀ k, E k) := by
  choose ι F instN instS instC hF_refl Φ hΦ using fun k ↦ (hE k).exists_embedding
  exact isMultiReflexive_of_embedding (fun p ↦ hF_refl p.1 p.2) _
    (isEmbedding_pi_embedding Φ hΦ)

/-- **Hausdorff quotients of multi-Hilbert spaces**: if `E` is multi-Hilbert and `π : E →L[ℝ] F`
is continuous, open, and surjective onto a Hausdorff real topological vector space `F`, then `F`
is multi-Hilbert. -/
theorem IsMultiHilbert.of_isOpenMap_surjective {E : Type u} {F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [hE : IsMultiHilbert E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [T2Space F]
    (π : E →L[ℝ] F) (hsurj : Function.Surjective π) (hopen : IsOpenMap π) :
    IsMultiHilbert F := by
  have := hE.locallyConvexSpace.1; have : T2Space E := hE.t2Space
  obtain ⟨ι, p, hp, hhilb⟩ := (isMultiHilbert_iff_exists_withSeminorms_isHilbert (E := E)).1 hE
  let H_fin (s : Finset ι) := PiLp 2 fun i : s ↦ (p i.val).LocalCompletion
  let L_fin (s : Finset ι) : E →ₗ[ℝ] H_fin s :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i : s ↦ (p i.val).toLocalCompletion x
      map_add' := fun x y ↦ by
        rw [← WithLp.toLp_add]; congr 1; ext i; exact map_add (p i.val).toLocalCompletion x y
      map_smul' := fun c x ↦ by
        rw [← WithLp.toLp_smul]; congr 1; ext i; exact map_smul (p i.val).toLocalCompletion c x }
  let q : SeminormFamily ℝ E (Finset ι) := fun s ↦ (normSeminorm ℝ (H_fin s)).comp (L_fin s)
  have hq_hilb : ∀ s : Finset ι, (q s).IsHilbert := fun s x y ↦ by
    let : ∀ i : s, InnerProductSpace ℝ (p i.val).LocalCompletion :=
      fun i ↦ Seminorm.LocalCompletion.innerProductSpace (hhilb i.val)
    change ‖L_fin s (x + y)‖ * ‖L_fin s (x + y)‖ + ‖L_fin s (x - y)‖ * ‖L_fin s (x - y)‖ =
      2 * (‖L_fin s x‖ * ‖L_fin s x‖ + ‖L_fin s y‖ * ‖L_fin s y‖)
    rw [map_add, map_sub]; exact parallelogram_law_with_norm_mul ℝ (L_fin s x) (L_fin s y)
  have hq_mono : Monotone q := fun s t hst x ↦ (pow_le_pow_iff_left₀ (apply_nonneg (q s) x)
    (apply_nonneg (q t) x) two_ne_zero).1 (by
      change ‖L_fin s x‖ ^ 2 ≤ ‖L_fin t x‖ ^ 2
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [L_fin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
        Seminorm.norm_toLocalCompletion]
      rw [Finset.sum_coe_sort s (fun i ↦ p i x ^ 2), Finset.sum_coe_sort t (fun i ↦ p i x ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hst fun _ _ _ ↦ sq_nonneg _)
  have hq_ws : WithSeminorms q := hp.congr (fun s ↦ ⟨s, (s.card : ℝ≥0), fun x ↦ by
    have hsum : q s x ≤ ∑ i ∈ s, p i x := (pow_le_pow_iff_left₀ (apply_nonneg (q s) x)
      (Finset.sum_nonneg fun i _ ↦ apply_nonneg (p i) x) two_ne_zero).1 (by
        change ‖L_fin s x‖ ^ 2 ≤ (∑ i ∈ s, p i x) ^ 2
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [L_fin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
          Seminorm.norm_toLocalCompletion]
        rw [Finset.sum_coe_sort s (fun i ↦ p i x ^ 2)]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ apply_nonneg (p i) x)
    calc q s x ≤ ∑ i ∈ s, p i x := hsum
      _ ≤ ∑ _i ∈ s, (s.sup p) x := Finset.sum_le_sum fun i hi ↦ Finset.le_sup (f := p) hi x
      _ = ((s.card : ℝ≥0) • s.sup p) x := by simp [NNReal.smul_def]⟩)
    (fun i ↦ ⟨{{i}}, 1, fun x ↦ by
      simp only [Finset.sup_singleton, one_smul, q, Seminorm.comp_apply, coe_normSeminorm]
      simpa [L_fin] using PiLp.norm_apply_le (L_fin {i} x) ⟨i, Finset.mem_singleton_self i⟩⟩)
  let N := LinearMap.ker π.toLinearMap; let e_lin := π.toLinearMap.quotKerEquivOfSurjective hsurj
  have he_mk : ∀ x : E, e_lin (N.mkQ x) = π x := fun x ↦
    LinearMap.quotKerEquivOfSurjective_apply_mk π.toLinearMap hsurj x
  let e : (E ⧸ N) ≃L[ℝ] F :=
    { __ := e_lin
      continuous_toFun := (Submodule.isQuotientMap_mkQ N).continuous_iff.2 (by
        convert π.continuous using 1; ext x; exact he_mk x)
      continuous_invFun := (hopen.isQuotientMap π.continuous hsurj).continuous_iff.2 (by
        change Continuous (e_lin.symm ∘ π)
        have hcomp : (e_lin.symm ∘ π) = N.mkQ := by
          ext x; change e_lin.symm (π x) = N.mkQ x; rw [← he_mk x]; exact e_lin.symm_apply_apply _
        rw [hcomp]; exact continuous_quot_mk) }
  have : T2Space (E ⧸ N) := e.symm.toHomeomorph.t2Space
  have hQ_mh : IsMultiHilbert (E ⧸ N) :=
    IsMultiHilbert.of_withSeminorms_isHilbert (hq_ws.quotient hq_mono.directed_le N)
      fun s ↦ (hq_hilb s).quotient N
  exact IsMultiHilbert.of_continuousLinearEquiv e.symm
end Permanence
end MultiHilbertAndReflexive

/-! ### Schwartz space characterizations, factorization, multi-reflexivity, and permanence -/
section SchwartzTheory
section Equivalences

/-- **Compact factorization for Schwartz spaces**: every continuous linear map `T : E →L[ℝ] B`
from a Schwartz locally convex space into a real Banach space factors as `T = S.comp R` through
a real Banach space `B₁` with `S : B₁ →L[ℝ] B` compact. -/
theorem IsSchwartzSpace.exists_factor_isCompactOperator {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [h : IsSchwartzSpace ℝ E]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (T : E →L[ℝ] B) :
    ∃ (B₁ : Type u) (_ : NormedAddCommGroup B₁) (_ : NormedSpace ℝ B₁) (_ : CompleteSpace B₁)
      (R : E →L[ℝ] B₁) (S : B₁ →L[ℝ] B), IsCompactOperator S ∧ T = S.comp R := by
  let p : Seminorm ℝ E := (normSeminorm ℝ B).comp T.toLinearMap
  obtain ⟨q, hq_cont, hpq, hcomp⟩ :=
    h.exists_le_isCompactOperator p (continuous_norm.comp T.continuous)
  let ι_p : p.LocalCompletion →L[ℝ] B :=
    p.localCompletionLift T.toLinearMap 1 fun x ↦ by simp [p]
  let R : E →L[ℝ] q.LocalCompletion :=
    { toFun := q.toLocalCompletion, map_add' := q.toLocalCompletion.map_add
      map_smul' := q.toLocalCompletion.map_smul, cont := q.continuous_toLocalCompletion hq_cont }
  refine ⟨q.LocalCompletion, inferInstance, inferInstance, inferInstance, R,
    ι_p.comp (Seminorm.localLinkingOfLe hpq), hcomp.clm_comp ι_p, ?_⟩
  ext x; simp [R, ι_p]

/-- Every continuous linear operator from a Schwartz space into any real Banach space is compact. -/
theorem IsSchwartzSpace.isCompactOperator_of_clm {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [h : IsSchwartzSpace ℝ E]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (T : E →L[ℝ] B) : IsCompactOperator T := by
  obtain ⟨_, _, _, _, R, S, hS, rfl⟩ := h.exists_factor_isCompactOperator T
  exact hS.comp_clm R

private theorem precompact_nhds_of_forall_clm_isCompactOperator {E : Type u}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (h : ∀ (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
      (T : E →L[ℝ] B), IsCompactOperator T) :
    ∀ U ∈ 𝓝 (0 : E),
      ∃ V ∈ 𝓝 (0 : E), ∀ r : ℝ, 0 < r → ∃ F : Finset E, V ⊆ (F : Set E) + r • U := by
  intro U hU
  obtain ⟨W, ⟨hW0, hW_open, hW_abs⟩, hWU⟩ := (nhds_hasBasis_absConvex_open ℝ E).mem_iff.1 hU
  have hW_nhds : W ∈ 𝓝 (0 : E) := hW_open.mem_nhds hW0
  let p : Seminorm ℝ E := gaugeSeminorm hW_abs.1 hW_abs.2 (absorbent_nhds_zero hW_nhds)
  have hp_ball : p.ball 0 1 = W := gaugeSeminorm_ball_one hW_open
  let T : E →L[ℝ] p.LocalCompletion :=
    { toFun := p.toLocalCompletion, map_add' := p.toLocalCompletion.map_add
      map_smul' := p.toLocalCompletion.map_smul
      cont := p.continuous_toLocalCompletion (continuous_gauge hW_abs.2 hW_nhds) }
  obtain ⟨V, hV, K, hK_comp, hVK⟩ :=
    (isCompactOperator_iff_exists_mem_nhds_image_subset_compact T).1 (h p.LocalCompletion T)
  refine ⟨V, hV, fun r hr ↦ ?_⟩
  classical
  obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover
    (fun z : K ↦ Metric.ball (z : p.LocalCompletion) (r / 2)) (fun _ ↦ Metric.isOpen_ball)
    fun z hz ↦ Set.mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos hr)⟩
  choose e he using fun z : K ↦
    Metric.denseRange_iff.1 p.denseRange_toLocalCompletion z.val (r / 2) (half_pos hr)
  refine ⟨s.image e, fun x hxV ↦ ?_⟩
  obtain ⟨z, hzs, hxz⟩ := Set.mem_iUnion₂.1 (hs (hVK ⟨x, hxV, rfl⟩))
  have hdist : p (x - e z) < r := by
    rw [← Seminorm.norm_toLocalCompletion, map_sub, ← dist_eq_norm]
    change dist (p.toLocalCompletion x) z.val < r / 2 at hxz
    exact (dist_triangle _ z.val _).trans_lt
      ((add_lt_add hxz (by simpa [dist_comm] using he z)).trans_eq (add_halves r))
  have hmem_W : r⁻¹ • (x - e z) ∈ W := by
    rw [← hp_ball, Seminorm.mem_ball_zero, map_smul_eq_mul,
      Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_lt_iff₀ hr, mul_one]; exact hdist
  exact ⟨e z, Finset.mem_coe.2 (Finset.mem_image_of_mem e hzs), x - e z,
    ⟨r⁻¹ • (x - e z), hWU hmem_W, by simp [hr.ne']⟩, by abel_nf⟩

private theorem isSchwartzSpace_of_precompact_nhds {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (h : ∀ U ∈ 𝓝 (0 : E),
      ∃ V ∈ 𝓝 (0 : E), ∀ r : ℝ, 0 < r → ∃ F : Finset E, V ⊆ (F : Set E) + r • U) :
    IsSchwartzSpace ℝ E := by
  refine ⟨fun p hp ↦ ?_⟩
  obtain ⟨V, hV, hcov⟩ := h (p.ball 0 1) (p.ball_mem_nhds hp zero_lt_one)
  obtain ⟨W, ⟨hW0, hW_open, hW_abs⟩, hWV⟩ :=
    (nhds_hasBasis_absConvex_open ℝ E).mem_iff.1
      (Filter.inter_mem hV (p.ball_mem_nhds hp zero_lt_one))
  have hW_nhds : W ∈ 𝓝 (0 : E) := hW_open.mem_nhds hW0
  let q : Seminorm ℝ E := gaugeSeminorm hW_abs.1 hW_abs.2 (absorbent_nhds_zero hW_nhds)
  have hq_ball : q.ball 0 1 = W := gaugeSeminorm_ball_one hW_open
  have hpq : p ≤ q := fun x ↦ le_of_forall_pos_lt_add fun ε hε ↦ by
    have hq_pos : 0 < q x + ε := add_pos_of_nonneg_of_pos (apply_nonneg q x) hε
    have hmem : (q x + ε)⁻¹ • x ∈ q.ball 0 1 := by
      rw [Seminorm.mem_ball_zero, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hq_pos.le),
        inv_mul_lt_iff₀ hq_pos, mul_one]; exact lt_add_of_pos_right _ hε
    have hp_lt := p.mem_ball_zero.1 (hWV (hq_ball ▸ hmem)).2
    rwa [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hq_pos.le),
      inv_mul_lt_iff₀ hq_pos, mul_one] at hp_lt
  refine ⟨q, continuous_gauge hW_abs.2 hW_nhds, hpq, ?_⟩
  let J := Seminorm.localLinkingOfLe hpq
  refine (isCompactOperator_iff_isCompact_closure_image_ball J.toLinearMap zero_lt_one).2
    (isCompact_iff_totallyBounded_isComplete.2 ⟨TotallyBounded.closure ?_,
      isClosed_closure.isComplete⟩)
  rw [Metric.totallyBounded_iff]; intro ε hε
  obtain ⟨F, hF⟩ := hcov (ε / 2) (half_pos hε)
  classical
  refine ⟨(F.image p.toLocalCompletion : Set p.LocalCompletion), Finset.finite_toSet _, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [Metric.mem_ball, dist_zero_right] at hz
  obtain ⟨x, hx⟩ := Metric.denseRange_iff.1 q.denseRange_toLocalCompletion z _
    (lt_min (sub_pos.2 hz) (half_pos hε))
  rw [dist_comm] at hx
  have hqx : q x < 1 := by
    rw [← Seminorm.norm_toLocalCompletion q]
    have hx1 : ‖q.toLocalCompletion x - z‖ < 1 - ‖z‖ :=
      lt_of_lt_of_le (by simpa [dist_eq_norm] using hx) (min_le_left _ _)
    linarith [norm_le_norm_sub_add (q.toLocalCompletion x) z]
  obtain ⟨f, hfF, y, ⟨u, huU, rfl⟩, hxy⟩ := hF (hWV (hq_ball ▸ q.mem_ball_zero.2 hqx)).1
  refine Set.mem_iUnion₂.2
    ⟨p.toLocalCompletion f, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hfF), ?_⟩
  have h1 : dist (J z) (p.toLocalCompletion x) < ε / 2 := by
    rw [← Seminorm.localLinkingOfLe_apply_toLocalCompletion hpq x, dist_eq_norm, ← map_sub]
    calc ‖J (z - q.toLocalCompletion x)‖ ≤ ‖z - q.toLocalCompletion x‖ :=
          Seminorm.norm_localLinkingOfLe_apply_le hpq _
      _ = dist (q.toLocalCompletion x) z := by rw [dist_eq_norm, norm_sub_rev]
      _ < ε / 2 := lt_of_lt_of_le hx (min_le_right _ _)
  have h2 : dist (p.toLocalCompletion x) (p.toLocalCompletion f) < ε / 2 := by
    have hxy' : f + (ε / 2) • u = x := hxy
    rw [dist_eq_norm, ← map_sub, Seminorm.norm_toLocalCompletion,
      show x - f = (ε / 2) • u by rw [← hxy']; abel_nf, map_smul_eq_mul,
      Real.norm_of_nonneg (half_pos hε).le]
    simpa only [mul_one] using mul_lt_mul_of_pos_left (p.mem_ball_zero.1 huU) (half_pos hε)
  exact (dist_triangle _ _ _).trans_lt (by simpa [add_halves] using add_lt_add h1 h2)

/-- **Schwartz operator characterization**: a locally convex space `E : Type u` is a Schwartz space
if and only if every continuous linear map from `E` into a real Banach space `B : Type u` is a
compact operator. -/
theorem isSchwartzSpace_iff_forall_clm_isCompactOperator {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] :
    IsSchwartzSpace ℝ E ↔
      ∀ (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
        (T : E →L[ℝ] B), IsCompactOperator T :=
  ⟨fun h _ _ _ _ T ↦ h.isCompactOperator_of_clm T,
    fun h ↦ isSchwartzSpace_of_precompact_nhds (precompact_nhds_of_forall_clm_isCompactOperator h)⟩

/-- **Precompact-neighborhood characterization of Schwartz spaces**: a locally convex space `E` is
Schwartz if and only if for every `0`-neighborhood `U` there exists a `0`-neighborhood `V` such
that for every `r > 0`, `V` is covered by finitely many translates of `r • U`. -/
theorem isSchwartzSpace_iff_precompact_nhds {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] :
    IsSchwartzSpace ℝ E ↔
      ∀ U ∈ 𝓝 (0 : E),
        ∃ V ∈ 𝓝 (0 : E), ∀ r : ℝ, 0 < r → ∃ F : Finset E, V ⊆ (F : Set E) + r • U :=
  ⟨fun h ↦ precompact_nhds_of_forall_clm_isCompactOperator
      (isSchwartzSpace_iff_forall_clm_isCompactOperator.1 h),
    isSchwartzSpace_of_precompact_nhds⟩

end Equivalences

section MultiReflexivityOfSchwartz

/-- Every Hausdorff Schwartz locally convex space over `ℝ` is multi-reflexive. -/
theorem IsSchwartzSpace.toIsMultiReflexive {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [T2Space E] [h : IsSchwartzSpace ℝ E] : IsMultiReflexive E := by
  let ι : Type u := {p : Seminorm ℝ E // Continuous p}
  have hfac : ∀ p : ι, ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
      (_ : CompleteSpace Y) (_ : Function.Surjective (inclusionInDoubleDual ℝ Y))
      (Φ : E →L[ℝ] Y) (J : Y →L[ℝ] p.val.LocalCompletion),
      (∀ x : E, J (Φ x) = p.val.toLocalCompletion x) := fun p ↦ by
    let T : E →L[ℝ] p.val.LocalCompletion :=
      { toFun := p.val.toLocalCompletion, map_add' := p.val.toLocalCompletion.map_add
        map_smul' := p.val.toLocalCompletion.map_smul
        cont := p.val.continuous_toLocalCompletion p.property }
    obtain ⟨_, _, _, _, R, S, hS_comp, hTR⟩ := IsSchwartzSpace.exists_factor_isCompactOperator T
    obtain ⟨Y, _, _, _, J, A, hY_refl, _, hSA⟩ :=
      davisFigiel_factorization_of_isCompactOperator hS_comp
    have hcomp : T = J.comp (A.comp R) := by rw [hTR, hSA, ContinuousLinearMap.comp_assoc]
    exact ⟨Y, inferInstance, inferInstance, inferInstance, hY_refl, A.comp R, J,
      fun x ↦ congrArg (fun f : E →L[ℝ] p.val.LocalCompletion ↦ f x) hcomp.symm⟩
  choose Y instN instS instC hY_refl Φp Jp hJp using hfac
  let Φ : E →L[ℝ] ∀ p : ι, Y p := ContinuousLinearMap.pi Φp
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx; by_contra hx0
    obtain ⟨p, hp_ne⟩ := (PolynormableSpace.withSeminorms ℝ E).separating_of_T1 x hx0
    have h0 := congrArg (fun f : ∀ q : ι, Y q ↦ f p) hx
    simp only [Φ, ContinuousLinearMap.pi_apply, Pi.zero_apply] at h0
    have h1 := congrArg (Jp p) h0; rw [hJp p x, map_zero] at h1
    exact hp_ne (p.val.toLocalCompletion_eq_zero_iff.1 h1)
  have hΦ_ind : Topology.IsInducing Φ := by
    refine ⟨le_antisymm Φ.continuous.le_induced ?_⟩
    rw [le_iff_nhds]; intro x U hU
    rw [← map_add_left_nhds_zero] at hU
    obtain ⟨⟨s, r⟩, hr, hball⟩ :=
      (PolynormableSpace.withSeminorms ℝ E).hasBasis_zero_ball.mem_iff.1 hU
    let p : ι := ⟨s.sup Subtype.val, Seminorm.continuous_finsetSup fun q _ ↦ q.property⟩
    let ε : ℝ := r / (‖Jp p‖ + 1)
    have hε : 0 < ε := by positivity
    rw [nhds_induced]
    refine Filter.mem_comap.2 ⟨{f | f p ∈ Metric.ball (Φ x p) ε},
      (continuous_apply p).continuousAt (Metric.ball_mem_nhds (Φ x p) hε), fun z hz ↦ ?_⟩
    have hz_ball : ‖Φp p (z - x)‖ < ε := by
      change dist (Φp p z) (Φp p x) < ε at hz; rwa [dist_eq_norm, ← map_sub] at hz
    have hpz : p.val (z - x) < r := by
      rw [← Seminorm.norm_toLocalCompletion, ← hJp p (z - x)]
      have hmul : ‖Jp p‖ * ‖Φp p (z - x)‖ < (‖Jp p‖ + 1) * ε := by
        nlinarith [norm_nonneg (Jp p), norm_nonneg (Φp p (z - x))]
      exact ((Jp p).le_opNorm _).trans_lt (hmul.trans_eq (mul_div_cancel₀ r (by positivity)))
    have hzU : (x + (z - x)) ∈ U := hball ((s.sup Subtype.val).mem_ball_zero.2 hpz)
    simpa [add_sub_cancel] using hzU
  exact ⟨⟨ι, Y, instN, instS, instC, hY_refl, Φ, ⟨hΦ_ind, hΦ_inj⟩⟩⟩

end MultiReflexivityOfSchwartz

section SchwartzPermanence

private theorem exists_absConvex_add_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {U : Set E} (hU : U ∈ 𝓝 (0 : E)) : ∃ W ∈ 𝓝 (0 : E), Balanced ℝ W ∧ W + W ⊆ U := by
  obtain ⟨V, hV_open, hV0, hVV⟩ := exists_open_nhds_zero_add_subset hU
  obtain ⟨W, ⟨hW0, hW_open, hW_abs⟩, hWV⟩ :=
    (nhds_hasBasis_absConvex_open ℝ E).mem_iff.1 (hV_open.mem_nhds hV0)
  exact ⟨W, hW_open.mem_nhds hW0, hW_abs.1, (add_subset_add hWV hWV).trans hVV⟩

/-- **Subspace permanence for Schwartz spaces**: if `ι : E →L[ℝ] F` is a continuous linear
topological embedding and `F` is Schwartz, then `E` is Schwartz. -/
theorem IsSchwartzSpace.of_isEmbedding {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [hF : IsSchwartzSpace ℝ F] (ι : E →L[ℝ] F)
    (hι : Topology.IsEmbedding ι) : IsSchwartzSpace ℝ E := by
  rw [isSchwartzSpace_iff_precompact_nhds]; intro U hU
  have hnhds : 𝓝 (0 : E) = Filter.comap ι (𝓝 (0 : F)) := by
    rw [hι.isInducing.nhds_eq_comap, map_zero]
  obtain ⟨U', hU', hU'U⟩ := Filter.mem_comap.1 (hnhds ▸ hU)
  obtain ⟨W', hW', hW'_bal, hW'add⟩ := exists_absConvex_add_subset hU'
  obtain ⟨V', hV', hcov⟩ := (isSchwartzSpace_iff_precompact_nhds (E := F)).1 hF W' hW'
  refine ⟨ι ⁻¹' V', ι.continuous.continuousAt (by simpa using hV'), fun r hr ↦ ?_⟩
  obtain ⟨G', hG'⟩ := hcov r hr
  classical
  let G₀ := G'.filter fun y : F ↦ ∃ x ∈ ι ⁻¹' V', ι x - y ∈ r • W'
  choose x_of _ hx_near using fun y (hy : y ∈ G₀) ↦ (Finset.mem_filter.1 hy).2
  refine ⟨G₀.attach.image fun y ↦ x_of y.val y.property, fun x hxV ↦ ?_⟩
  obtain ⟨y, hyG, _, ⟨a, haW, rfl⟩, hxy⟩ := hG' hxV
  have hxy' : y + r • a = ι x := hxy
  have hsub_mem : ι x - y ∈ r • W' := ⟨a, haW, by change r • a = ι x - y; rw [← hxy']; abel_nf⟩
  have hyG₀ : y ∈ G₀ := Finset.mem_filter.2 ⟨hyG, x, hxV, hsub_mem⟩
  obtain ⟨b, hbW, hb_eq⟩ := hx_near y hyG₀
  have hb_eq' : r • b = ι (x_of y hyG₀) - y := hb_eq
  have hdiff_F : ι (x - x_of y hyG₀) ∈ r • U' := by
    refine ⟨a + -b, hW'add (add_mem_add haW (by
      simpa using hW'_bal.smul_mem (by norm_num : ‖(-1 : ℝ)‖ ≤ 1) hbW)), ?_⟩
    change r • (a + -b) = ι (x - x_of y hyG₀)
    rw [smul_add, smul_neg, map_sub, hb_eq', ← hxy']; abel_nf
  obtain ⟨u, hu, hu_eq⟩ := hdiff_F
  refine ⟨x_of y hyG₀, Finset.mem_coe.2 (Finset.mem_image_of_mem _
    (Finset.mem_attach G₀ ⟨y, hyG₀⟩)), x - x_of y hyG₀, ⟨r⁻¹ • (x - x_of y hyG₀),
      hU'U (by rw [Set.mem_preimage, map_smul, ← hu_eq, inv_smul_smul₀ hr.ne']; exact hu),
      by simp [hr.ne']⟩, by abel_nf⟩

/-- **Quotient permanence for Schwartz spaces**: if `π : E →L[ℝ] F` is continuous, open, and
surjective and `E` is Schwartz, then `F` is Schwartz. -/
theorem IsSchwartzSpace.of_isOpenMap_surjective {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [hE : IsSchwartzSpace ℝ E] (π : E →L[ℝ] F)
    (hopen : IsOpenMap π) : IsSchwartzSpace ℝ F := by
  rw [isSchwartzSpace_iff_precompact_nhds]; intro U hU
  obtain ⟨V', hV', hcov⟩ := (isSchwartzSpace_iff_precompact_nhds (E := E)).1 hE (π ⁻¹' U)
    (π.continuous.continuousAt (by simpa using hU))
  obtain ⟨W', hW'V, hW'_open, hW'0⟩ := mem_nhds_iff.1 hV'
  refine ⟨π '' V', Filter.mem_of_superset ((hopen W' hW'_open).mem_nhds ⟨0, hW'0, map_zero π⟩)
    (Set.image_mono hW'V), fun r hr ↦ ?_⟩
  obtain ⟨G', hG'⟩ := hcov r hr; classical
  refine ⟨G'.image π, ?_⟩
  rintro _ ⟨x, hxV, rfl⟩
  obtain ⟨g, hgG, u, ⟨w, hwU, rfl⟩, hxg⟩ := hG' hxV
  have hxg' : g + r • w = x := hxg
  refine ⟨π g, Finset.mem_coe.2 (Finset.mem_image_of_mem π hgG), π (r • w),
    ⟨π w, hwU, (map_smul π r w).symm⟩, ?_⟩
  change π g + π (r • w) = π x; rw [← map_add, hxg']

/-- **Product permanence for Schwartz spaces**: arbitrary products of Schwartz locally convex spaces
are Schwartz. -/
theorem IsSchwartzSpace.pi {κ : Type*} {E : κ → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℝ (E k)] [∀ k, TopologicalSpace (E k)]
    [∀ k, IsTopologicalAddGroup (E k)] [∀ k, ContinuousSMul ℝ (E k)]
    [∀ k, LocallyConvexSpace ℝ (E k)] [hE : ∀ k, IsSchwartzSpace ℝ (E k)] :
    IsSchwartzSpace ℝ (∀ k, E k) := by
  rw [isSchwartzSpace_iff_precompact_nhds]; intro U hU
  rw [nhds_pi, Filter.mem_pi'] at hU; obtain ⟨s, U_k, hU_k, hsU⟩ := hU
  choose V_k hV_nhds hcov_k using fun k : κ ↦
    (isSchwartzSpace_iff_precompact_nhds (E := E k)).1 (hE k) (U_k k) (hU_k k)
  refine ⟨Set.pi (s : Set κ) V_k, set_pi_mem_nhds s.finite_toSet fun k _ ↦ hV_nhds k,
    fun r hr ↦ ?_⟩
  classical
  choose F_k hFk using fun k : κ ↦ hcov_k k r hr
  let embed : (∀ k ∈ s, E k) → ∀ k, E k := fun g k ↦ if hk : k ∈ s then g k hk else 0
  refine ⟨(s.pi F_k).image embed, fun x hxV ↦ ?_⟩
  have hpick : ∀ k ∈ s, ∃ f ∈ F_k k, ∃ u ∈ U_k k, x k = f + r • u := fun k hk ↦ by
    obtain ⟨f, hf, w, ⟨u, hu, rfl⟩, hxf⟩ := hFk k (hxV k hk); exact ⟨f, hf, u, hu, hxf.symm⟩
  choose f hf u hu hxf using hpick
  refine ⟨embed (fun k hk ↦ f k hk), Finset.mem_coe.2 (Finset.mem_image_of_mem embed
    (Finset.mem_pi.2 fun k hk ↦ hf k hk)),
    r • (fun k ↦ if hk : k ∈ s then u k hk else r⁻¹ • x k),
    Set.smul_mem_smul_set (hsU fun k hk ↦ by
      simp only [show k ∈ s from hk, ↓reduceDIte]; exact hu k hk), ?_⟩
  ext k; by_cases hk : k ∈ s
  · simp [embed, hk, hxf k hk]
  · simp [embed, hk, smul_inv_smul₀ hr.ne']

/-- **Countable locally convex inductive limit / direct sum of Schwartz spaces**: if each `E n`
(`n : ℕ`) is a Schwartz locally convex space and `f : ∀ n, E n →ₗ[ℝ] F` has jointly spanning
ranges (`⨆ n, LinearMap.range (f n) = ⊤`), then `F` equipped with
`TauCeti.finalLocallyConvexTopology f` is a Schwartz space. -/
theorem IsSchwartzSpace.of_finalLocallyConvexTopology_nat {E : ℕ → Type*} {F : Type u}
    [∀ n, AddCommGroup (E n)] [∀ n, Module ℝ (E n)] [∀ n, TopologicalSpace (E n)]
    [∀ n, IsTopologicalAddGroup (E n)] [∀ n, ContinuousSMul ℝ (E n)]
    [∀ n, LocallyConvexSpace ℝ (E n)] [∀ n, IsSchwartzSpace ℝ (E n)]
    [AddCommGroup F] [Module ℝ F] (f : ∀ n, E n →ₗ[ℝ] F)
    (hspan : (⨆ n : ℕ, LinearMap.range (f n)) = ⊤) :
    @IsSchwartzSpace ℝ F _ _ _ (TauCeti.finalLocallyConvexTopology f) := by
  let : TopologicalSpace F := TauCeti.finalLocallyConvexTopology f
  have : ContinuousSMul ℝ F :=
    TauCeti.FinalLocallyConvexTopology.instContinuousSMulReal_tauCeti f
  have : LocallyConvexSpace ℝ F := TauCeti.FinalLocallyConvexTopology.locallyConvexSpace f
  rw [isSchwartzSpace_iff_forall_clm_isCompactOperator]; intro B _ _ _ T
  have hstep : ∀ n : ℕ, ∃ (U : Set (E n)) (K : Set B),
      U ∈ 𝓝 (0 : E n) ∧ AbsConvex ℝ U ∧ IsCompact K ∧
        (T ∘ f n) '' U ⊆ K ∧ ∀ y ∈ (T ∘ f n) '' U, ‖y‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) := fun n ↦ by
    let fn : E n →L[ℝ] F := ⟨f n, TauCeti.FinalLocallyConvexTopology.continuous f n⟩
    obtain ⟨U₀, hU₀, K₀, hK₀, hUK⟩ := (isCompactOperator_iff_exists_mem_nhds_image_subset_compact
      (T.comp fn)).1 (IsSchwartzSpace.isCompactOperator_of_clm (T.comp fn))
    obtain ⟨W, ⟨hW_nhds, hW_abs⟩, hWU⟩ := (nhds_hasBasis_absConvex ℝ (E n)).mem_iff.1 hU₀
    obtain ⟨R, hR⟩ := hK₀.isBounded.subset_closedBall 0
    let R' := max R 0 + 1; let δ : ℝ := (2 : ℝ) ^ (-(n : ℤ)) / R'
    have hδ : 0 < δ := div_pos (by positivity) (by positivity)
    refine ⟨δ • W, δ • K₀, (set_smul_mem_nhds_zero_iff hδ.ne').2 hW_nhds,
      ⟨hW_abs.1.smul δ, hW_abs.2.smul δ⟩, hK₀.image (continuous_const_smul δ), ?_, ?_⟩
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨(T.comp fn) w, hUK ⟨w, hWU hw, rfl⟩, by
        change δ • T (f n w) = T (f n (δ • w)); rw [map_smul, map_smul]⟩
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have hTw := mem_closedBall_zero_iff.1 (hR (hUK ⟨w, hWU hw, rfl⟩))
      change ‖T (f n (δ • w))‖ ≤ (2 : ℝ) ^ (-(n : ℤ))
      rw [map_smul, map_smul, norm_smul, Real.norm_of_nonneg hδ.le]
      calc δ * ‖T (f n w)‖ ≤ ((2 : ℝ) ^ (-(n : ℤ)) / R') * R' :=
            mul_le_mul_of_nonneg_left (hTw.trans ((le_max_left R 0).trans (lt_add_one _).le))
              hδ.le
        _ = (2 : ℝ) ^ (-(n : ℤ)) := div_mul_cancel₀ _ (by positivity)
  choose U K hU_nhds hU_abs hK_comp hUK hU_norm using hstep
  let S : Set F := ⋃ n : ℕ, f n '' U n; let W : Set F := convexHull ℝ S
  have hW_bal : Balanced ℝ W := (balanced_iUnion (f := fun n ↦ f n '' U n) fun n ↦
    balanced_iff_smul_mem.mpr fun c hc _ hy ↦ by
      obtain ⟨u, hu, rfl⟩ := hy
      exact ⟨c • u, (hU_abs n).1.smul_mem hc hu, map_smul (f n) c u⟩).convexHull
  have hW_conv : Convex ℝ W := convex_convexHull ℝ S
  have h0_mem : (0 : F) ∈ W :=
    subset_convexHull ℝ S (Set.mem_iUnion.2 ⟨0, 0, mem_of_mem_nhds (hU_nhds 0), map_zero (f 0)⟩)
  have hW_abs : Absorbent ℝ W := by
    intro x
    have hx : x ∈ ⨆ n : ℕ, LinearMap.range (f n) := hspan ▸ Submodule.mem_top
    refine Submodule.iSup_induction (p := fun n : ℕ ↦ LinearMap.range (f n))
      (motive := fun y ↦ Absorbs ℝ W {y}) hx ?_ ?_ ?_
    · intro n y hy; obtain ⟨u, rfl⟩ := hy
      obtain ⟨r, hr, hrU⟩ := ((absorbent_nhds_zero (𝕜 := ℝ) (hU_nhds n)) u).exists_pos
      refine Absorbs.of_norm ⟨r, fun c hc ↦ singleton_subset_iff.2 ?_⟩
      have hc0 : c ≠ 0 := norm_pos_iff.1 (hr.trans_le hc)
      have hcu := hrU c hc
      rw [Set.singleton_subset_iff, Set.mem_smul_set_iff_inv_smul_mem₀ hc0] at hcu
      refine ⟨f n (c⁻¹ • u), subset_convexHull ℝ S (Set.mem_iUnion.2 ⟨n, c⁻¹ • u, hcu, rfl⟩), ?_⟩
      change c • f n (c⁻¹ • u) = f n u; rw [map_smul, smul_inv_smul₀ hc0]
    · exact Absorbs.of_norm ⟨1, fun c _ ↦ singleton_subset_iff.2 ⟨0, h0_mem, smul_zero c⟩⟩
    · intro x₁ x₂ hx₁ hx₂
      obtain ⟨r₁, _, h₁⟩ := hx₁.exists_pos; obtain ⟨r₂, _, h₂⟩ := hx₂.exists_pos
      refine Absorbs.of_norm ⟨2 * (r₁ + r₂), fun c hc ↦ singleton_subset_iff.2 ?_⟩
      obtain ⟨w₁, hw₁, hw₁_eq⟩ := h₁ (c / 2)
        (by rw [norm_div, Real.norm_of_nonneg zero_le_two]; linarith) rfl
      obtain ⟨w₂, hw₂, hw₂_eq⟩ := h₂ (c / 2)
        (by rw [norm_div, Real.norm_of_nonneg zero_le_two]; linarith) rfl
      refine ⟨(1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂,
        hW_conv hw₁ hw₂ (by norm_num) (by norm_num) (by norm_num), ?_⟩
      dsimp only at hw₁_eq hw₂_eq
      change c • ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) = x₁ + x₂
      rw [smul_add, smul_smul, smul_smul, show c * (1 / 2 : ℝ) = c / 2 by ring, hw₁_eq, hw₂_eq]
  let p_W : Seminorm ℝ F := gaugeSeminorm hW_bal hW_conv hW_abs
  have hp_W_cont : Continuous p_W :=
    (TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff f p_W).2 fun n ↦
      (p_W.comp (f n)).continuous' (r := 1) (Filter.mem_of_superset (hU_nhds n) fun u hu ↦ by
        rw [Seminorm.mem_closedBall_zero, Seminorm.comp_apply]
        exact gauge_le_one_of_mem (subset_convexHull ℝ S (Set.mem_iUnion.2 ⟨n, u, hu, rfl⟩)))
  refine (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image T.toLinearMap).2
    ⟨p_W.ball 0 1, p_W.ball_mem_nhds hp_W_cont zero_lt_one, ?_⟩
  have hW_tb : TotallyBounded (T '' W) := by
    rw [Metric.totallyBounded_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    let K_fin : Set B := insert 0 (⋃ n ∈ Finset.range N, K n)
    have hK_fin : IsCompact K_fin :=
      ((Finset.range N).isCompact_biUnion fun n _ ↦ hK_comp n).insert 0
    obtain ⟨F_B, hF_B_fin, hF_B_cov⟩ :=
      (Metric.totallyBounded_iff.1 hK_fin.totallyBounded.convexHull) (ε / 2) (half_pos hε)
    have hsub : T '' W ⊆
        convexHull ℝ K_fin + Metric.closedBall (0 : B) ((2 : ℝ) ^ (-(N : ℤ))) := by
      change T.toLinearMap '' convexHull ℝ S ⊆ _
      rw [LinearMap.image_convexHull T.toLinearMap S]
      refine convexHull_min ?_ ((convex_convexHull ℝ K_fin).add (convex_closedBall 0 _))
      rintro _ ⟨y, hyS, rfl⟩
      obtain ⟨n, u, hu, rfl⟩ := Set.mem_iUnion.1 hyS
      by_cases hn : n < N
      · exact ⟨T (f n u), subset_convexHull ℝ K_fin (Set.mem_insert_of_mem 0
          (Set.mem_biUnion (Finset.mem_range.2 hn) (hUK n ⟨u, hu, rfl⟩))),
          0, mem_closedBall_self (by positivity), add_zero _⟩
      · exact ⟨0, subset_convexHull ℝ K_fin (Set.mem_insert 0 _), T (f n u),
          mem_closedBall_zero_iff.2 ((hU_norm n (T (f n u)) ⟨u, hu, rfl⟩).trans
            (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
              (Int.neg_le_neg (Int.ofNat_le.2 (not_lt.1 hn))))), zero_add _⟩
    refine ⟨F_B, hF_B_fin, fun y hy ↦ ?_⟩
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hsub hy
    obtain ⟨b, hbF, hy₁b⟩ := Set.mem_iUnion₂.1 (hF_B_cov hy₁)
    refine Set.mem_iUnion₂.2 ⟨b, hbF, (dist_triangle (y₁ + y₂) y₁ b).trans_lt ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left]
    have h2N : ((2 : ℝ) ^ (-(N : ℤ))) = (1 / 2 : ℝ) ^ N := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    exact (add_lt_add ((mem_closedBall_zero_iff.1 hy₂).trans_lt (h2N ▸ hN)) hy₁b).trans_eq
      (add_halves ε)
  have hball_sub : p_W.ball 0 1 ⊆ W := fun x hx ↦
    setOfPred_gauge_lt_one_subset_self hW_conv h0_mem hW_abs (p_W.mem_ball_zero.1 hx)
  exact isCompact_iff_totallyBounded_isComplete.2 ⟨hW_tb.closure.subset
    (closure_mono (Set.image_mono hball_sub)), isClosed_closure.isComplete⟩
end SchwartzPermanence
end SchwartzTheory

/-! ### Strongly nuclear spaces and nuclear space properties -/
section StronglyNuclear

/-- A real sequence `a : ℕ → ℝ` is **rapidly decreasing** (`IsRapidlyDecreasing a`) if
`∑' n, n^k * |a n| < ∞` for every `k : ℕ`. -/
def IsRapidlyDecreasing (a : ℕ → ℝ) : Prop := ∀ k : ℕ, Summable fun n : ℕ ↦ (n : ℝ) ^ k * |a n|

/-- Definitional unfolding of `IsRapidlyDecreasing`. -/
theorem isRapidlyDecreasing_def (a : ℕ → ℝ) :
    IsRapidlyDecreasing a = ∀ k : ℕ, Summable fun n : ℕ ↦ (n : ℝ) ^ k * |a n| := rfl

/-- Equivalence characterization of `IsRapidlyDecreasing`. -/
@[simp, grind =]
theorem isRapidlyDecreasing_iff {a : ℕ → ℝ} :
    IsRapidlyDecreasing a ↔ ∀ k : ℕ, Summable fun n : ℕ ↦ (n : ℝ) ^ k * |a n| := Iff.rfl

/-- A rapidly decreasing sequence is absolutely summable (`k = 0`). -/
theorem IsRapidlyDecreasing.summable_abs {a : ℕ → ℝ} (ha : IsRapidlyDecreasing a) :
    Summable fun n : ℕ ↦ |a n| := by simpa only [pow_zero, one_mul] using ha 0

/-- If `a` is rapidly decreasing, then `n ↦ (n + 1)^k * |a n|` is summable for every `k : ℕ`. -/
theorem IsRapidlyDecreasing.summable_add_one_pow {a : ℕ → ℝ} (ha : IsRapidlyDecreasing a)
    (k : ℕ) : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * |a n| := by
  refine (((ha k).add ha.summable_abs).mul_left ((2 : ℝ) ^ k)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ ?_
  have hpow : ((n : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * ((n : ℝ) ^ k + 1) := by
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_add, one_pow]
      nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k), pow_nonneg (le_refl (0 : ℝ)) k]
    | succ m =>
      have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have h1 := pow_le_pow_left₀ (by positivity)
        (show ((m + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((m + 1 : ℕ) : ℝ) by linarith) k
      rw [mul_pow] at h1; exact h1.trans (by gcongr; linarith)
  calc ((n : ℝ) + 1) ^ k * |a n| ≤ ((2 : ℝ) ^ k * ((n : ℝ) ^ k + 1)) * |a n| :=
        mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
    _ = (2 : ℝ) ^ k * ((n : ℝ) ^ k * |a n| + |a n|) := by ring

/-- A real topological vector space `E` is **strongly nuclear** (`IsStronglyNuclearSpace E`)
if every continuous seminorm `q` on `E` is dominated by a rapidly decreasing linear combination
`∑' n, |a n| * |f n x|` of an equicontinuous sequence `(f n)` of continuous linear functionals on
`E` (`∀ n x, |f n x| ≤ p x` for some continuous seminorm `p`). -/
@[mk_iff]
class IsStronglyNuclearSpace (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] : Prop where
  /-- Every continuous seminorm is bounded by a rapidly decreasing sum of equicontinuous dual
  functionals. -/
  exists_rapidlyDecreasing :
    ∀ q : Seminorm ℝ E, Continuous q →
      ∃ (a : ℕ → ℝ) (p : Seminorm ℝ E) (f : ℕ → StrongDual ℝ E),
        IsRapidlyDecreasing a ∧ Continuous p ∧ (∀ n x, |f n x| ≤ p x) ∧
        ∀ x, q x ≤ ∑' n, |a n| * |f n x|

/-- Every strongly nuclear locally convex space is nuclear. -/
theorem IsStronglyNuclearSpace.toIsNuclearSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [h : IsStronglyNuclearSpace E] :
    IsNuclearSpace ℝ E := by
  let L := lp (fun _ : ℕ ↦ ℝ) 1; let M := rapidlyDecreasingMatrix; let S := KoetheSpace ℝ L M
  have hS_nuc : IsNuclearSpace ℝ S := (KoetheSpace.isNuclearSpace_rapidlyDecreasing ℝ L).2.1
  refine ⟨fun q hq ↦ ?_⟩
  obtain ⟨a, p, f, ha, hp_cont, hf_le, hq_le⟩ := h.exists_rapidlyDecreasing q hq
  have hmem_L : ∀ (x : E) (k : ℕ), ∃ y : L, ∀ n : ℕ, y n = M n k * (a n * f n x) := fun x k ↦ by
    have hsum : Summable fun n : ℕ ↦ ‖M n k * (a n * f n x)‖ :=
      ((ha.summable_add_one_pow k).mul_right (p x)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
        by dsimp only [M]; rw [Real.norm_eq_abs, rapidlyDecreasingMatrix_apply, abs_mul, abs_mul,
             abs_of_nonneg (pow_nonneg (by positivity) k)]
           simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hf_le n x)
             (mul_nonneg (pow_nonneg (by positivity) k) (abs_nonneg _))
    exact ⟨⟨fun n ↦ M n k * (a n * f n x),
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).2
        (by simpa only [ENNReal.toReal_one, Real.rpow_one] using hsum)⟩, fun _ ↦ rfl⟩
  let T : E →ₗ[ℝ] S :=
    { toFun := fun x ↦ ⟨fun n ↦ a n * f n x, fun k ↦ hmem_L x k⟩
      map_add' := fun x y ↦ KoetheSpace.ext_of_forall fun n ↦ by
        change a n * f n (x + y) = a n * f n x + a n * f n y; rw [map_add, mul_add]
      map_smul' := fun c x ↦ KoetheSpace.ext_of_forall fun n ↦ by
        change a n * f n (c • x) = c * (a n * f n x); rw [map_smul, smul_eq_mul, mul_left_comm] }
  have hT_sem : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : E, KoetheSpace.seminorm ℝ L M k (T x) ≤ C * p x := fun k ↦ by
    refine ⟨∑' n : ℕ, ((n : ℝ) + 1) ^ k * |a n|, tsum_nonneg fun _ ↦ by positivity, fun x ↦ ?_⟩
    have hhas := lp.hasSum_norm_one (KoetheSpace.weightMapLM ℝ L M k (T x))
    have hcoord : ∀ n : ℕ, ‖KoetheSpace.weightMapLM ℝ L M k (T x) n‖ =
        ((n : ℝ) + 1) ^ k * |a n| * |f n x| := fun n ↦ by
      have hw := KoetheSpace.weightMapLM_apply_coord ℝ L M k (T x) n
      change (KoetheSpace.weightMapLM ℝ L M k (T x) : ℕ → ℝ) n = _ at hw
      rw [Real.norm_eq_abs, hw]
      change |((n : ℝ) + 1) ^ k * (a n * f n x)| = _
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (by positivity) k)]; ring
    rw [KoetheSpace.seminorm_apply, ← hhas.tsum_eq, tsum_congr hcoord, ← tsum_mul_right]
    exact (hhas.summable.congr hcoord).tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left (hf_le n x) (by positivity))
      ((ha.summable_add_one_pow k).mul_right (p x))
  have hT_cont : ∀ r : Seminorm ℝ S, Continuous r → Continuous (r.comp T) := fun r hr ↦ by
    obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (KoetheSpace.withSeminorms ℝ L M) r hr
    choose Ck hCk0 hCk using hT_sem
    let Ctot : ℝ≥0 := C * ⟨∑ k ∈ s, Ck k, Finset.sum_nonneg fun k _ ↦ hCk0 k⟩
    have hCp : Continuous (Ctot • p : Seminorm ℝ E) := by
      change Continuous fun x : E ↦ (Ctot : ℝ) * p x; exact continuous_const.mul hp_cont
    refine Seminorm.continuous_of_le hCp fun x ↦ ?_
    change r (T x) ≤ (Ctot : ℝ) * p x
    calc r (T x) ≤ (C : ℝ) * (s.sup (KoetheSpace.seminorm ℝ L M)) (T x) := hC (T x)
      _ ≤ (C : ℝ) * ∑ k ∈ s, KoetheSpace.seminorm ℝ L M k (T x) :=
          mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ ↦
            apply_nonneg _ _) fun k hk ↦ Finset.single_le_sum (fun _ _ ↦ apply_nonneg _ _) hk)
            C.coe_nonneg
      _ ≤ (C : ℝ) * ∑ k ∈ s, Ck k * p x := by gcongr with k _; exact hCk k x
      _ = (Ctot : ℝ) * p x := by rw [← Finset.sum_mul, ← mul_assoc]; rfl
  let p₀ : Seminorm ℝ S := KoetheSpace.seminorm ℝ L M 0
  have hq_le_p₀ : q ≤ p₀.comp T := fun x ↦ (hq_le x).trans_eq (by
    have hhas := lp.hasSum_norm_one (KoetheSpace.weightMapLM ℝ L M 0 (T x))
    change _ = KoetheSpace.seminorm ℝ L M 0 (T x)
    rw [KoetheSpace.seminorm_apply, ← hhas.tsum_eq]
    exact tsum_congr fun n ↦ by
      have hw := KoetheSpace.weightMapLM_apply_coord ℝ L M 0 (T x) n
      change (KoetheSpace.weightMapLM ℝ L M 0 (T x) : ℕ → ℝ) n = _ at hw
      rw [Real.norm_eq_abs, hw]; change |a n| * |f n x| = |((n : ℝ) + 1) ^ 0 * (a n * f n x)|
      rw [pow_zero, one_mul, abs_mul])
  obtain ⟨h₀, hh₀_cont, hh₀_hilb, hp₀_le_h₀⟩ := IsNuclearSpace.exists_isHilbert_between
    ((KoetheSpace.withSeminorms ℝ L M).continuous_seminorm 0)
  obtain ⟨p₁, hp₁_cont, hh₀_le_p₁, hnuc⟩ := hS_nuc.exists_le_mem_nuclearOperators h₀ hh₀_cont
  let hE : Seminorm ℝ E := h₀.comp T; let rE : Seminorm ℝ E := p₁.comp T
  have hq_le_hE : q ≤ hE := hq_le_p₀.trans (fun x ↦ hp₀_le_h₀ (T x))
  have hhE_le_rE : hE ≤ rE := fun x ↦ hh₀_le_p₁ (T x)
  refine ⟨rE, hT_cont p₁ hp₁_cont, hq_le_hE.trans hhE_le_rE, ?_⟩
  let : InnerProductSpace ℝ h₀.LocalCompletion :=
    Seminorm.LocalCompletion.innerProductSpace hh₀_hilb
  let ιR := rE.localCompletionLift (p₁.toLocalCompletion.comp T) 1 fun x ↦ by simp [rE]
  let gH := hE.localCompletionLift (h₀.toLocalCompletion.comp T) 1 fun x ↦ by simp [hE]
  let ιH : hE.LocalCompletion →ₗᵢ[ℝ] h₀.LocalCompletion :=
    { toLinearMap := gH.toLinearMap, norm_map' := fun x ↦ by
        induction x using hE.localCompletionInduction with
        | hclosed => exact isClosed_eq (continuous_norm.comp gH.continuous) continuous_norm
        | ih a => simp [gH, hE] }
  let K : Submodule ℝ h₀.LocalCompletion := LinearMap.range ιH.toLinearMap
  have : CompleteSpace K := ιH.isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  let eK : hE.LocalCompletion ≃ₗᵢ[ℝ] K := LinearIsometryEquiv.ofSurjective
    { toLinearMap := ιH.toLinearMap.codRestrict K fun x ↦ LinearMap.mem_range_self _ x
      norm_map' := fun x ↦ ιH.norm_map x } fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  let rH := eK.symm.toLinearIsometry.toContinuousLinearMap.comp K.orthogonalProjectionOnto
  have hfac : Seminorm.localLinkingOfLe (hq_le_hE.trans hhE_le_rE) =
      ((Seminorm.localLinkingOfLe hq_le_hE).comp rH).comp
        ((Seminorm.localLinkingOfLe hh₀_le_p₁).comp ιR) := by
    ext x; induction x using rE.localCompletionInduction with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a =>
      have hιHa : ιH (hE.toLocalCompletion a) = h₀.toLocalCompletion (T a) := by simp [ιH, gH]
      have hmem : h₀.toLocalCompletion (T a) ∈ K := ⟨hE.toLocalCompletion a, hιHa⟩
      have heK : eK (hE.toLocalCompletion a) = ⟨h₀.toLocalCompletion (T a), hmem⟩ := by
        ext; exact hιHa
      have hrH : rH (h₀.toLocalCompletion (T a)) = hE.toLocalCompletion a := by
        change eK.symm.toLinearIsometry.toContinuousLinearMap
            (K.orthogonalProjectionOnto (h₀.toLocalCompletion (T a))) = hE.toLocalCompletion a
        rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := K) ⟨_, hmem⟩, ← heK,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
          LinearIsometryEquiv.symm_apply_apply]
      simp only [Seminorm.localLinkingOfLe_apply_toLocalCompletion, ContinuousLinearMap.comp_apply,
        ιR, Seminorm.localCompletionLift_apply_toLocalCompletion, LinearMap.comp_apply, hrH]
  rw [hfac]
  exact TauCeti.comp_left_mem_nuclearOperators _ (TauCeti.comp_right_mem_nuclearOperators hnuc _)

/-- Every Hausdorff locally convex nuclear space over `ℝ` is multi-Hilbert. -/
theorem IsNuclearSpace.toIsMultiHilbert {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [T2Space E] [IsNuclearSpace ℝ E] : IsMultiHilbert E := by
  let ι : Type u := {q : Seminorm ℝ E // Continuous q ∧ q.IsHilbert}
  have hw : WithSeminorms (Subtype.val : SeminormFamily ℝ E ι) :=
    (PolynormableSpace.withSeminorms ℝ E).congr (fun q ↦ ⟨{⟨q.val, q.property.1⟩}, 1, by simp⟩)
      fun ⟨_, hq_cont⟩ ↦ let ⟨h₀, hh₀_cont, hh₀_hilb, hle⟩ :=
        IsNuclearSpace.exists_isHilbert_between hq_cont
        ⟨{⟨h₀, hh₀_cont, hh₀_hilb⟩}, 1, by simpa using hle⟩
  exact IsMultiHilbert.of_withSeminorms_isHilbert hw fun q ↦ q.property.2

/-- Every continuous linear map from a nuclear space into a real Banach space has separable
range. -/
theorem IsNuclearSpace.isSeparable_range_clm {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [h : IsNuclearSpace ℝ E]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (T : E →L[ℝ] B) : TopologicalSpace.IsSeparable (Set.range T) := by
  let p : Seminorm ℝ E := (normSeminorm ℝ B).comp T.toLinearMap
  obtain ⟨q, -, hpq, hnuc⟩ := h.exists_le_mem_nuclearOperators p (continuous_norm.comp T.continuous)
  let ι_p := p.localCompletionLift T.toLinearMap 1 fun x ↦ by simp [p]
  obtain ⟨_, y, -, hsum⟩ := TauCeti.mem_nuclearOperators_iff_exists_hasSum.1
    (TauCeti.comp_left_mem_nuclearOperators ι_p hnuc)
  refine ((Set.countable_range y).isSeparable.span (R := ℝ)).closure.mono ?_
  rintro _ ⟨x, rfl⟩
  rw [show T x = (ι_p.comp (Seminorm.localLinkingOfLe hpq)) (q.toLocalCompletion x) by simp [ι_p]]
  exact mem_closure_of_tendsto (hsum (q.toLocalCompletion x)).tendsto_sum_nat
    (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun n _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))

section StronglyNuclearPermanence

/-- Strong nuclearity transfers backwards along any continuous linear inducing map into a
polynormable space. -/
theorem IsStronglyNuclearSpace.of_isInducing {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [PolynormableSpace ℝ F]
    [hF : IsStronglyNuclearSpace F] (ι : E →L[ℝ] F) (hι : Topology.IsInducing ι) :
    IsStronglyNuclearSpace E := ⟨fun q hq ↦ by
  obtain ⟨qF, hqF_cont, hqqF⟩ := Seminorm.exists_le_comp_of_isInducing hq hι
  obtain ⟨a, pF, fF, ha, hpF_cont, hfF_le, hqF_le⟩ := hF.exists_rapidlyDecreasing qF hqF_cont
  exact ⟨a, pF.comp ι.toLinearMap, fun n ↦ (fF n).comp ι, ha, hpF_cont.comp ι.continuous,
    fun n x ↦ hfF_le n (ι x), fun x ↦ (hqqF x).trans (hqF_le (ι x))⟩⟩

/-- Strong nuclearity transfers along a continuous linear equivalence. -/
theorem IsStronglyNuclearSpace.of_continuousLinearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [hF : IsStronglyNuclearSpace F] (e : E ≃L[ℝ] F) : IsStronglyNuclearSpace E := ⟨fun q hq ↦ by
  obtain ⟨a, pF, fF, ha, hpF_cont, hfF_le, hqF_le⟩ :=
    hF.exists_rapidlyDecreasing (q.comp e.symm.toLinearMap) (hq.comp e.symm.continuous)
  exact ⟨a, pF.comp e.toLinearMap, fun n ↦ (fF n).comp e.toContinuousLinearMap, ha,
    hpF_cont.comp e.continuous, fun n x ↦ hfF_le n (e x), fun x ↦ by simpa using hqF_le (e x)⟩⟩

private def natModEquiv (m : ℕ) (hm : 0 < m) : ℕ ≃ ℕ × Fin m where
  toFun n := (n / m, ⟨n % m, Nat.mod_lt n hm⟩)
  invFun p := p.2.val + p.1 * m
  left_inv n := by dsimp only; rw [add_comm]; exact Nat.div_add_mod' n m
  right_inv := fun ⟨q, r, hr⟩ ↦ by
    ext <;> dsimp only
    · rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hr, zero_add]
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

private theorem isRapidlyDecreasing_interleave {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ → ℝ)
    (ha : ∀ j : Fin m, IsRapidlyDecreasing (a j)) (C : ℝ) :
    IsRapidlyDecreasing fun n : ℕ ↦ C * a ⟨n % m, Nat.mod_lt n hm⟩ (n / m) := by
  intro k; rw [← (natModEquiv m hm).symm.summable_iff]
  have hprod : Summable fun p : ℕ × Fin m ↦ (((m : ℝ) * (p.1 + 1)) ^ k * (|C| * |a p.2 p.1|)) :=
    (summable_prod_of_nonneg (fun _ ↦ by positivity)).2 ⟨fun _ ↦ (hasSum_fintype _).summable, by
      refine (summable_sum fun j (_ : j ∈ Finset.univ) ↦
        ((ha j).summable_add_one_pow k).mul_left (|C| * (m : ℝ) ^ k)).congr fun q ↦ ?_
      rw [tsum_fintype]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [mul_pow]; ring⟩
  refine hprod.of_nonneg_of_le (fun _ ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (abs_nonneg _)) fun ⟨q, j⟩ ↦ ?_
  have hle : ((j.val + q * m : ℕ) : ℝ) ≤ (m : ℝ) * (q + 1) := by
    have : j.val + q * m ≤ m * (q + 1) := by nlinarith [j.isLt]
    exact_mod_cast this
  have hdiv : (j.val + q * m) / m = q := by
    rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.isLt, zero_add]
  have heq : (⟨(j.val + q * m) % m, Nat.mod_lt _ hm⟩ : Fin m) = j :=
    Fin.ext ((Nat.add_mul_mod_self_right j.val q m).trans (Nat.mod_eq_of_lt j.isLt))
  change ((j.val + q * m : ℕ) : ℝ) ^ k *
    |C * a ⟨(j.val + q * m) % m, Nat.mod_lt _ hm⟩ ((j.val + q * m) / m)| ≤ _
  rw [hdiv, heq, abs_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle k) (by positivity)

/-- Arbitrary products of strongly nuclear locally convex spaces are strongly nuclear. -/
theorem IsStronglyNuclearSpace.pi {κ : Type*} {E : κ → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℝ (E k)] [∀ k, TopologicalSpace (E k)]
    [∀ k, IsTopologicalAddGroup (E k)] [∀ k, ContinuousSMul ℝ (E k)]
    [∀ k, LocallyConvexSpace ℝ (E k)] [hE : ∀ k, IsStronglyNuclearSpace (E k)] :
    IsStronglyNuclearSpace (∀ k, E k) := by
  refine ⟨fun q hq ↦ ?_⟩
  have hpi := withSeminorms_pi (𝕜 := ℝ) (E := E) fun k ↦ PolynormableSpace.withSeminorms ℝ (E k)
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous hpi q hq
  classical
  let S : Finset κ := s.image Sigma.fst
  by_cases hS : S = ∅
  · have hq0 : q = 0 := by
      ext x; have hle := hC x
      rw [Finset.image_eq_empty.1 hS, Finset.sup_empty, Seminorm.bot_eq_zero, smul_zero] at hle
      exact le_antisymm hle (apply_nonneg q x)
    exact ⟨0, 0, 0, fun _ ↦ by simp [summable_zero], continuous_zero,
      fun _ _ ↦ by simp, fun x ↦ by simp [hq0]⟩
  have hS_ne : S.Nonempty := Finset.ne_empty_iff_nonempty.1 hS
  let q_k (k : κ) : Seminorm ℝ (E k) :=
    (s.filter (fun p ↦ p.1 = k)).sup fun p ↦ if h : p.1 = k then h ▸ p.2.val else 0
  have hq_k_cont : ∀ k : κ, Continuous (q_k k) := fun k ↦ Seminorm.continuous_finsetSup fun p _ ↦ by
    split_ifs with hp <;> [subst hp; skip] <;> [exact p.2.property; exact continuous_zero]
  have hq_le_sum : ∀ x : ∀ k, E k, q x ≤ (C : ℝ) * ∑ k ∈ S, q_k k (x k) := fun x ↦
    (hC x).trans (mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le
      (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _) fun p hp ↦ by
        have hle1 : p.2.val (x p.1) ≤ q_k p.1 (x p.1) := by
          dsimp only [q_k]
          have hp_mem : p ∈ s.filter (fun r ↦ r.1 = p.1) := Finset.mem_filter.2 ⟨hp, rfl⟩
          have hsup := Seminorm.le_def.1 (Finset.le_sup (f := fun r :
            Σ k, {p : Seminorm ℝ (E k) // Continuous p} ↦ if h : r.1 = p.1 then h ▸ r.2.val else 0)
            hp_mem) (x p.1)
          simpa only [↓reduceDIte] using hsup
        exact hle1.trans (Finset.single_le_sum (fun k _ ↦ apply_nonneg (q_k k) (x k))
          (Finset.mem_image_of_mem _ hp))) C.coe_nonneg)
  let m := S.card; have hm : 0 < m := hS_ne.card_pos
  let eS : S ≃ Fin m := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
  choose a_j p_j f_j ha_j hp_j hfle_j hqle_j using fun j : Fin m ↦
    (hE (eS.symm j).val).exists_rapidlyDecreasing (q_k (eS.symm j).val) (hq_k_cont _)
  let a : ℕ → ℝ := fun n ↦ (C : ℝ) * a_j ⟨n % m, Nat.mod_lt n hm⟩ (n / m)
  let p : Seminorm ℝ (∀ k, E k) := ∑ j : Fin m, (p_j j).comp (LinearMap.proj (eS.symm j).val)
  let f : ℕ → StrongDual ℝ (∀ k, E k) := fun n ↦
    (f_j ⟨n % m, Nat.mod_lt n hm⟩ (n / m)).comp
      (ContinuousLinearMap.proj (eS.symm ⟨n % m, Nat.mod_lt n hm⟩).val)
  refine ⟨a, p, f, isRapidlyDecreasing_interleave hm a_j ha_j C,
    Seminorm.continuous_finsetSum fun j _ ↦ (hp_j j).comp (continuous_apply _),
    fun n x ↦ by
      have h1 : |f n x| ≤ p_j ⟨n % m, Nat.mod_lt n hm⟩ (x (eS.symm ⟨n % m, Nat.mod_lt n hm⟩).val) :=
        hfle_j ⟨n % m, Nat.mod_lt n hm⟩ (n / m) _
      refine h1.trans ?_
      rw [show p x = ∑ j' : Fin m, p_j j' (x (eS.symm j').val) by simp [p]]
      exact Finset.single_le_sum (f := fun j' ↦ p_j j' (x (eS.symm j').val))
        (fun j' _ ↦ apply_nonneg (p_j j') _) (Finset.mem_univ _), fun x ↦ ?_⟩
  let eN := natModEquiv m hm
  have hsum_term : ∀ j : Fin m, Summable fun n : ℕ ↦ |a_j j n| * |f_j j n (x (eS.symm j).val)| :=
    fun j ↦ ((ha_j j).summable_abs.mul_right (p_j j (x (eS.symm j).val))).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ mul_le_mul_of_nonneg_left (hfle_j j n _) (abs_nonneg _)
  have hsum_prod : Summable fun r : ℕ × Fin m ↦
      |(C : ℝ)| * (|a_j r.2 r.1| * |f_j r.2 r.1 (x (eS.symm r.2).val)|) :=
    (summable_prod_of_nonneg (fun _ ↦ by positivity)).2 ⟨fun _ ↦ (hasSum_fintype _).summable, by
      refine (summable_sum fun j (_ : j ∈ Finset.univ) ↦ (hsum_term j).mul_left _).congr
        fun q₀ ↦ by rw [tsum_fintype]⟩
  have hsum_eq : ∑' n : ℕ, |a n| * |f n x| =
      (C : ℝ) * ∑ j : Fin m, ∑' k : ℕ, |a_j j k| * |f_j j k (x (eS.symm j).val)| := by
    rw [← eN.symm.tsum_eq]
    have hcongr : (fun r : ℕ × Fin m ↦ |a (eN.symm r)| * |f (eN.symm r) x|) =
        fun r : ℕ × Fin m ↦ |(C : ℝ)| * (|a_j r.2 r.1| * |f_j r.2 r.1 (x (eS.symm r.2).val)|) := by
      ext ⟨q₀, r, hr⟩
      have hdiv : (r + q₀ * m) / m = q₀ := by
        rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hr, zero_add]
      have heq : (⟨(r + q₀ * m) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨r, hr⟩ :=
        Fin.ext ((Nat.add_mul_mod_self_right r q₀ m).trans (Nat.mod_eq_of_lt hr))
      change |(C : ℝ) * a_j ⟨(r + q₀ * m) % m, Nat.mod_lt _ hm⟩ ((r + q₀ * m) / m)| *
        |f_j ⟨(r + q₀ * m) % m, Nat.mod_lt _ hm⟩ ((r + q₀ * m) / m)
          (x (eS.symm ⟨(r + q₀ * m) % m, Nat.mod_lt _ hm⟩).val)| = _
      rw [hdiv, heq, abs_mul]; ring
    rw [hcongr, hsum_prod.tsum_prod' fun _ ↦ (hasSum_fintype _).summable]
    simp_rw [tsum_fintype]
    rw [(hasSum_sum fun j _ ↦ ((hsum_term j).mul_left |(C : ℝ)|).hasSum).tsum_eq,
      abs_of_nonneg C.coe_nonneg]; simp_rw [tsum_mul_left]; rw [← Finset.mul_sum]
  have hqx := hq_le_sum x
  rw [show ∑ k ∈ S, q_k k (x k) = ∑ j : Fin m, q_k (eS.symm j).val (x (eS.symm j).val) from
    (Finset.sum_coe_sort S fun k ↦ q_k k (x k)).symm.trans
      (Equiv.sum_comp eS.symm fun k : S ↦ q_k k.val (x k.val)).symm] at hqx
  rw [hsum_eq]
  exact hqx.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hqle_j j _) C.coe_nonneg)

end StronglyNuclearPermanence

section CountableBasisAndFiniteDim

private theorem isRapidlyDecreasing_half_pow : IsRapidlyDecreasing fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
  fun k ↦ (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) k
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).congr fun n ↦ by
      rw [abs_of_nonneg (pow_nonneg (by norm_num) n)]

/-- Any real topological additive group with a countable algebraic basis on which every seminorm
is continuous is strongly nuclear. -/
theorem isStronglyNuclearSpace_of_countable_basis {κ E : Type*} [Countable κ]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (b : Module.Basis κ ℝ E) (hp_cont : ∀ p : Seminorm ℝ E, Continuous p) :
    IsStronglyNuclearSpace E := by
  classical
  let _ : Encodable κ := Encodable.ofCountable κ
  have hclm : ∀ φ : E →ₗ[ℝ] ℝ, Continuous φ := fun φ ↦ continuous_of_continuousAt_zero φ (by
    have hnorm : Continuous fun x : E ↦ ‖φ x‖ := hp_cont ((normSeminorm ℝ ℝ).comp φ)
    rw [ContinuousAt, map_zero]
    exact tendsto_zero_iff_norm_tendsto_zero.2
      (by simpa using (hnorm.continuousAt (x := 0)).tendsto))
  refine ⟨fun q _ ↦ ?_⟩
  let a : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  let w : κ → ℝ := fun i ↦ (2 : ℝ) ^ (Encodable.encode i) * (q (b i) + 1)
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by positivity
  let p_fun : E → ℝ := fun x ↦ ∑ i ∈ (b.repr x).support, w i * |b.coord i x|
  let p : Seminorm ℝ E :=
    { toFun := p_fun, map_zero' := by simp [p_fun]
      add_le' := fun x y ↦ by
        let S := (b.repr x).support ∪ (b.repr y).support ∪ (b.repr (x + y)).support
        have hs : ∀ z : E, (b.repr z).support ⊆ S → p_fun z = ∑ i ∈ S, w i * |b.coord i z| :=
          fun z hz ↦ Finset.sum_subset hz fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.1 hi]
        change p_fun (x + y) ≤ p_fun x + p_fun y
        rw [hs (x + y) Finset.subset_union_right,
          hs x (Finset.subset_union_left.trans Finset.subset_union_left),
          hs y (Finset.subset_union_right.trans Finset.subset_union_left), ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [map_add, ← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hw_pos i).le
      neg' := fun x ↦ by simp [p_fun]
      smul' := fun c x ↦ by
        by_cases hc : c = 0
        · subst hc; simp [p_fun]
        · have hsupp : (b.repr (c • x)).support = (b.repr x).support := by ext i; simp [hc]
          dsimp only [p_fun]; rw [hsupp]
          simp only [map_smul, smul_eq_mul, abs_mul, Real.norm_eq_abs, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  let f : ℕ → StrongDual ℝ E := fun n ↦
    match Encodable.decode (α := κ) n with
    | none => 0
    | some i => ⟨w i • b.coord i, hclm _⟩
  have hfle : ∀ n x, |f n x| ≤ p x := fun n x ↦ by
    dsimp only [f]; cases Encodable.decode (α := κ) n with
    | none => simp only [zero_apply, abs_zero]; exact apply_nonneg p x
    | some i =>
      change |w i * b.coord i x| ≤ ∑ j ∈ (b.repr x).support, w j * |b.coord j x|
      rw [abs_mul, abs_of_pos (hw_pos i)]
      by_cases hi : i ∈ (b.repr x).support
      · exact Finset.single_le_sum (f := fun j ↦ w j * |b.coord j x|) (fun _ _ ↦ by positivity) hi
      · have h0 : b.coord i x = 0 := Finsupp.notMem_support_iff.1 hi
        rw [h0, abs_zero, mul_zero]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨a, p, f, isRapidlyDecreasing_half_pow, hp_cont p, hfle, fun x ↦ ?_⟩
  have hq_le : q x ≤ ∑ i ∈ (b.repr x).support, |b.coord i x| * q (b i) := by
    conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    change q (∑ i ∈ (b.repr x).support, b.coord i x • b i) ≤ _
    exact (Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) _ _).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs])
  have hterm_le : ∀ i : κ, |b.coord i x| * q (b i) ≤
      |a (Encodable.encode i)| * |f (Encodable.encode i) x| := fun i ↦ by
    have hf_eq : f (Encodable.encode i) x = w i * b.coord i x := by simp [f, Encodable.encodek]
    have ha_eq : |a (Encodable.encode i)| * w i = q (b i) + 1 := by
      dsimp only [a, w]; rw [abs_of_nonneg (pow_nonneg (by norm_num) _), one_div, inv_pow,
        ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hf_eq, abs_mul, abs_of_pos (hw_pos i)]
    calc |b.coord i x| * q (b i) ≤ |b.coord i x| * (q (b i) + 1) := by gcongr; linarith
      _ = |a (Encodable.encode i)| * (w i * |b.coord i x|) := by rw [← ha_eq]; ring
  have hsumm : Summable fun n : ℕ ↦ |a n| * |f n x| :=
    (isRapidlyDecreasing_half_pow.summable_abs.mul_right (p x)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ mul_le_mul_of_nonneg_left (hfle n x) (abs_nonneg _)
  calc q x ≤ ∑ i ∈ (b.repr x).support, |b.coord i x| * q (b i) := hq_le
    _ ≤ ∑ i ∈ (b.repr x).support, |a (Encodable.encode i)| * |f (Encodable.encode i) x| :=
        Finset.sum_le_sum fun i _ ↦ hterm_le i
    _ ≤ ∑' n : ℕ, |a n| * |f n x| := by
        rw [← Finset.sum_image (f := fun n ↦ |a n| * |f n x|)
          (fun i _ j _ h ↦ Encodable.encode_injective h)]
        exact hsumm.sum_le_tsum _ fun _ _ ↦ by positivity

/-- Any real topological additive group with a countable spanning set on which every seminorm
is continuous is strongly nuclear. -/
theorem isStronglyNuclearSpace_of_finest_countable_spanning {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (e : ℕ → E) (hspan : Submodule.span ℝ (Set.range e) = ⊤)
    (hp_cont : ∀ p : Seminorm ℝ E, Continuous p) : IsStronglyNuclearSpace E := by
  classical
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range e)
  have hcount : Countable s := (Set.countable_range e).mono hs_sub |>.to_subtype
  have hs_top : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : s → E)) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span, hspan]
  exact isStronglyNuclearSpace_of_countable_basis (Module.Basis.mk hs_li hs_top) hp_cont

/-- Every finite-dimensional Hausdorff real locally convex topological vector space is strongly
nuclear. -/
theorem IsStronglyNuclearSpace.of_finiteDimensional {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] : IsStronglyNuclearSpace E :=
  isStronglyNuclearSpace_of_countable_basis (Module.finBasis ℝ E) fun q ↦ by
    let b := Module.finBasis ℝ E
    let r : Seminorm ℝ E :=
      ∑ i, (Real.toNNReal (q (b i))) • ((normSeminorm ℝ ℝ).comp (b.coord i))
    have hr_eq : (r : E → ℝ) = fun x ↦ ∑ i, (Real.toNNReal (q (b i)) : ℝ) * |b.coord i x| :=
      funext fun x ↦ by simp [r, NNReal.smul_def]
    have hr_cont : Continuous r := by
      rw [hr_eq]; exact continuous_finsetSum _ fun i _ ↦
        continuous_const.mul (continuous_abs.comp (b.coord i).continuous_of_finiteDimensional)
    refine Seminorm.continuous_of_le hr_cont fun x ↦ ?_
    conv_lhs => rw [← b.sum_repr x]
    calc q (∑ i, b.repr x i • b i) ≤ ∑ i, q (b.repr x i • b i) :=
          Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) _ _
      _ = r x := by
          rw [congrFun hr_eq x]; exact Finset.sum_congr rfl fun i _ ↦ by
            change q (b.coord i x • b i) = (Real.toNNReal (q (b i)) : ℝ) * |b.coord i x|
            rw [map_smul_eq_mul, Real.norm_eq_abs, Real.coe_toNNReal _ (apply_nonneg q _), mul_comm]

end CountableBasisAndFiniteDim

section Witnesses

/-- Positive multi-class witness: `EuclideanSpace ℝ (Fin 2)` is nontrivial, strongly nuclear,
nuclear, Schwartz, multi-Hilbert, and multi-reflexive. -/
theorem euclideanSpace_fin_two_multiclass_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ IsStronglyNuclearSpace (EuclideanSpace ℝ (Fin 2)) ∧
      IsNuclearSpace ℝ (EuclideanSpace ℝ (Fin 2)) ∧ IsSchwartzSpace ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      IsMultiHilbert (EuclideanSpace ℝ (Fin 2)) ∧ IsMultiReflexive (EuclideanSpace ℝ (Fin 2)) :=
  let : IsStronglyNuclearSpace (EuclideanSpace ℝ (Fin 2)) :=
    IsStronglyNuclearSpace.of_finiteDimensional
  let : IsNuclearSpace ℝ (EuclideanSpace ℝ (Fin 2)) := IsStronglyNuclearSpace.toIsNuclearSpace
  let : IsMultiHilbert (EuclideanSpace ℝ (Fin 2)) := IsNuclearSpace.toIsMultiHilbert
  ⟨inferInstance, inferInstance, inferInstance, IsNuclearSpace.toIsSchwartzSpace, inferInstance,
    IsMultiHilbert.toIsMultiReflexive⟩

/-- Separation witness between `IsMultiHilbert` / `IsMultiReflexive` and `IsSchwartzSpace`:
`lp (fun _ : ℕ ↦ ℝ) 2` is nontrivial, multi-Hilbert, and multi-reflexive, yet not Schwartz. -/
theorem lp_two_multiHilbert_not_schwartz_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    Nontrivial H ∧ IsMultiHilbert H ∧ IsMultiReflexive H ∧ ¬ IsSchwartzSpace ℝ H := by
  intro H
  let Φ : H →L[ℝ] (∀ _ : Unit, H) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ H
  have hΦ_ind : Topology.IsInducing Φ := ⟨le_antisymm Φ.continuous.le_induced (by
    have h : (fun f : ∀ _ : Unit, H ↦ f ()) ∘ Φ = id := rfl
    have hle : TopologicalSpace.induced Φ Pi.topologicalSpace ≤
        TopologicalSpace.induced (id : H → H) inferInstance := by
      rw [← h, ← induced_compose]; exact induced_mono (continuous_apply ()).le_induced
    rwa [induced_id] at hle)⟩
  have hmh := isMultiHilbert_of_embedding Φ
    ⟨hΦ_ind, fun _ _ hxy ↦ congrArg (fun f : ∀ _ : Unit, H ↦ f ()) hxy⟩
  exact ⟨(not_isSchwartzSpace_lp_two ℝ).1, hmh, IsMultiHilbert.toIsMultiReflexive,
    (not_isSchwartzSpace_lp_two ℝ).2⟩

/-- Negative witness for multi-reflexivity: `lp (fun _ : ℕ ↦ ℝ) 1` is nontrivial and not
multi-reflexive. -/
theorem not_isMultiReflexive_lp_one :
    Nontrivial (lp (fun _ : ℕ ↦ ℝ) 1) ∧ ¬ IsMultiReflexive (lp (fun _ : ℕ ↦ ℝ) 1) := by
  refine ⟨⟨⟨lp.single 1 0 1, 0, fun h ↦ ?_⟩⟩, fun h ↦ ?_⟩
  · have h0 := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 1 ↦ z 0) h; simp [lp.single_apply] at h0
  · exact lp.not_surjective_inclusionInDoubleDual_one
      (@IsMultiReflexive.surjective_inclusionInDoubleDual_of_banach (lp (fun _ : ℕ ↦ ℝ) 1) _ _ _ h)
end Witnesses
end StronglyNuclear
