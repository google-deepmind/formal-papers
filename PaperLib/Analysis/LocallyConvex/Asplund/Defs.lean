/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P1.WeakDifferentiability
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.GDelta.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Bornological Differentiability, Differentiability Classes of TVSs, and Sharp's Theorem

This module develops bornological Fréchet differentiability and generic convex differentiability
classes for real topological vector spaces (not necessarily locally convex or Hausdorff), descent
along open bound-covering linear surjections, Liouville constancy for bounded convex functions, and
Sharp's theorem for separable Baire real topological vector spaces.

## Main declarations

- `HasBornFDerivAt`, `BornDifferentiableAt`, `HasBornFDerivAt.hasTVSGateauxDerivAt`,
  `HasBornFDerivAt.unique`, `hasBornFDerivAt_real_iff`, `hasBornFDerivAt_real_iff_csSup`,
  `hasTVSGateauxDerivAt_real_iff`, `HasBornFDerivAt.congr_of_isOpen`,
  `hasBornFDerivAt_iff_hasFDerivAt`, `bornDifferentiableAt_iff_differentiableAt`.
- `ContinuousLinearMap.IsBoundCovering`, `ContinuousLinearEquiv.isBoundCovering`,
  `ContinuousLinearMap.isBoundCovering_fst`, `ContinuousLinearMap.isBoundCovering_snd`,
  `ContinuousLinearMap.isBoundCovering_proj`, `tvsGateauxDifferentiableAt_comp_iff_of_isOpenMap`,
  `bornDifferentiableAt_comp_iff_of_isBoundCovering`.
- `IsAsplundTVS`, `IsWeakAsplundTVS`, `IsFrechetDiffTVS`, `IsGateauxDiffTVS`, hierarchy instances,
  `ContinuousLinearEquiv.isAsplundTVS_iff`, `IsGateauxDiffTVS.of_isOpenMap_surjective`,
  `IsFrechetDiffTVS.of_isOpenMap_surjective_isBoundCovering`, and `[Subsingleton E]` instances.
- `ConvexOn.eq_const_of_bddAbove`, `ConvexOn.eq_const_of_isBounded`,
  `IsWeakAsplundTVS.of_separableSpace_baireSpace`, `Real.instIsAsplundTVS`,
  `Real.instIsWeakAsplundTVS`, `not_bornDifferentiableAt_abs_zero`,
  `not_tvsGateauxDifferentiableAt_abs_zero`.

## References

* Jerzy Kakol, Arkady Leiderman, *On the product of Weak Asplund locally convex spaces*,
  arXiv:2412.10221 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Asymptotics Set Metric ContinuousLinearMap Topology
open scoped Pointwise NNReal

/-! ### Section 1: Bornological Fréchet differentiability on topological vector spaces -/

section BornFDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- `f : E → F` has bornological Fréchet derivative `f' : E →L[𝕜] F` at `x₀ : E` if
`t⁻¹ • (f (x₀ + t • x) - f x₀) - f' x` converges to `0` in `F` as `t → 0` (`t ≠ 0`), uniformly on
every von Neumann bounded subset `B ⊆ E`. -/
def HasBornFDerivAt (f : E → F) (f' : E →L[𝕜] F) (x₀ : E) : Prop :=
  ∀ B : Set E, Bornology.IsVonNBounded 𝕜 B → ∀ V ∈ 𝓝 (0 : F),
    ∀ᶠ t in 𝓝[≠] (0 : 𝕜), ∀ x ∈ B, t⁻¹ • (f (x₀ + t • x) - f x₀) - f' x ∈ V

variable (𝕜) in
/-- `f : E → F` is bornologically Fréchet differentiable at `x₀ : E` over `𝕜` if it admits a
bornological Fréchet derivative `f' : E →L[𝕜] F` at `x₀`. -/
def BornDifferentiableAt (f : E → F) (x₀ : E) : Prop :=
  ∃ f' : E →L[𝕜] F, HasBornFDerivAt f f' x₀

/-- Definitional unfolding of `HasBornFDerivAt`. -/
theorem hasBornFDerivAt_def (f : E → F) (f' : E →L[𝕜] F) (x₀ : E) :
    HasBornFDerivAt f f' x₀ = (∀ B : Set E, Bornology.IsVonNBounded 𝕜 B → ∀ V ∈ 𝓝 (0 : F),
      ∀ᶠ t in 𝓝[≠] (0 : 𝕜), ∀ x ∈ B, t⁻¹ • (f (x₀ + t • x) - f x₀) - f' x ∈ V) := rfl
/-- Characterization of `HasBornFDerivAt`. -/
theorem hasBornFDerivAt_iff {f : E → F} {f' : E →L[𝕜] F} {x₀ : E} :
    HasBornFDerivAt f f' x₀ ↔ ∀ B : Set E, Bornology.IsVonNBounded 𝕜 B → ∀ V ∈ 𝓝 (0 : F),
      ∀ᶠ t in 𝓝[≠] (0 : 𝕜), ∀ x ∈ B, t⁻¹ • (f (x₀ + t • x) - f x₀) - f' x ∈ V := Iff.rfl
/-- Definitional unfolding of `BornDifferentiableAt`. -/
theorem bornDifferentiableAt_def (f : E → F) (x₀ : E) :
    BornDifferentiableAt 𝕜 f x₀ = ∃ f' : E →L[𝕜] F, HasBornFDerivAt f f' x₀ := rfl
/-- Characterization of `BornDifferentiableAt`. -/
theorem bornDifferentiableAt_iff {f : E → F} {x₀ : E} :
    BornDifferentiableAt 𝕜 f x₀ ↔ ∃ f' : E →L[𝕜] F, HasBornFDerivAt f f' x₀ := Iff.rfl
/-- Every bornological Fréchet derivative witnesses `BornDifferentiableAt`. -/
theorem HasBornFDerivAt.bornDifferentiableAt {f : E → F} {f' : E →L[𝕜] F} {x₀ : E}
    (hf : HasBornFDerivAt f f' x₀) : BornDifferentiableAt 𝕜 f x₀ := ⟨f', hf⟩

/-- Every bornological Fréchet derivative is a TVS Gâteaux derivative. -/
theorem HasBornFDerivAt.hasTVSGateauxDerivAt [ContinuousSMul 𝕜 E] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] {f : E → F} {f' : E →L[𝕜] F} {x₀ : E}
    (hf : HasBornFDerivAt f f' x₀) : HasTVSGateauxDerivAt f f' x₀ := fun v ↦ by
  rw [hasTVSDirDerivAt_iff_tendsto_inv_smul_sub]
  have h0 : Tendsto (fun t : 𝕜 ↦ t⁻¹ • (f (x₀ + t • v) - f x₀) - f' v) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_iff_forall_eventually_mem.mpr fun V hV ↦
      (hf {v} (Bornology.isVonNBounded_singleton v) V hV).mono fun _ ht ↦ ht v (mem_singleton v)
  simpa using h0.add_const (f' v)
/-- Bornological Fréchet differentiability implies TVS Gâteaux differentiability. -/
theorem BornDifferentiableAt.tvsGateauxDifferentiableAt [ContinuousSMul 𝕜 E]
    [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] {f : E → F} {x₀ : E}
    (hf : BornDifferentiableAt 𝕜 f x₀) : TVSGateauxDifferentiableAt 𝕜 f x₀ :=
  let ⟨f', hf'⟩ := hf; ⟨f', hf'.hasTVSGateauxDerivAt⟩
/-- Uniqueness of the bornological Fréchet derivative in a Hausdorff topological vector space. -/
theorem HasBornFDerivAt.unique [ContinuousSMul 𝕜 E] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
    [T2Space F] {f : E → F} {f₀' f₁' : E →L[𝕜] F} {x₀ : E}
    (h₀ : HasBornFDerivAt f f₀' x₀) (h₁ : HasBornFDerivAt f f₁' x₀) : f₀' = f₁' :=
  h₀.hasTVSGateauxDerivAt.unique h₁.hasTVSGateauxDerivAt

/-- Locality of `HasBornFDerivAt` under eventual equality at `x₀`. -/
theorem HasBornFDerivAt.congr_of_eventuallyEq [ContinuousAdd E]
    {f₁ f₂ : E → F} {f' : E →L[𝕜] F} {x₀ : E} (hf : HasBornFDerivAt f₁ f' x₀)
    (heq : f₁ =ᶠ[𝓝 x₀] f₂) : HasBornFDerivAt f₂ f' x₀ := by
  have hx₀ : f₁ x₀ = f₂ x₀ := heq.eq_of_nhds
  have h1 : {z : E | f₁ z = f₂ z} ∈ 𝓝 x₀ := Filter.eventually_iff.mp heq
  have hU : (fun y : E ↦ x₀ + y) ⁻¹' {z : E | f₁ z = f₂ z} ∈ 𝓝 (0 : E) :=
    (show ContinuousAt (fun y : E ↦ x₀ + y) 0 by fun_prop).preimage_mem_nhds (by simpa using h1)
  intro B hB V hV
  have habs := (Bornology.isVonNBounded_iff_tendsto_smallSets_nhds.mp hB).eventually
    (eventually_smallSets.mpr ⟨_, hU, fun _ hsub ↦ hsub⟩)
  filter_upwards [hf B hB V hV, habs.filter_mono nhdsWithin_le_nhds] with t ht₁ ht₂ x hx
  have htx : f₁ (x₀ + t • x) = f₂ (x₀ + t • x) := mem_ofPred.mp (mem_preimage.mp
    (ht₂ (smul_mem_smul_set hx)))
  rw [← htx, ← hx₀]; exact ht₁ x hx
/-- Locality of `HasBornFDerivAt` on an open set `D` containing `x₀`. -/
theorem HasBornFDerivAt.congr_of_isOpen [ContinuousAdd E]
    {f₁ f₂ : E → F} {f' : E →L[𝕜] F} {D : Set E} {x₀ : E} (hf : HasBornFDerivAt f₁ f' x₀)
    (heq : EqOn f₁ f₂ D) (hD : IsOpen D) (hx₀ : x₀ ∈ D) : HasBornFDerivAt f₂ f' x₀ :=
  hf.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (hD.mem_nhds hx₀))
/-- Equivalence of `HasBornFDerivAt` for maps agreeing on an open neighborhood `D` of `x₀`. -/
theorem hasBornFDerivAt_congr_of_isOpen [ContinuousAdd E]
    {f₁ f₂ : E → F} {f' : E →L[𝕜] F} {D : Set E} {x₀ : E} (heq : EqOn f₁ f₂ D) (hD : IsOpen D)
    (hx₀ : x₀ ∈ D) : HasBornFDerivAt f₁ f' x₀ ↔ HasBornFDerivAt f₂ f' x₀ :=
  ⟨fun h ↦ h.congr_of_isOpen heq hD hx₀, fun h ↦ h.congr_of_isOpen heq.symm hD hx₀⟩
/-- Locality of `BornDifferentiableAt` on an open set `D` containing `x₀`. -/
theorem BornDifferentiableAt.congr_of_isOpen [ContinuousAdd E]
    {f₁ f₂ : E → F} {D : Set E} {x₀ : E} (hf : BornDifferentiableAt 𝕜 f₁ x₀)
    (heq : EqOn f₁ f₂ D) (hD : IsOpen D) (hx₀ : x₀ ∈ D) : BornDifferentiableAt 𝕜 f₂ x₀ :=
  let ⟨f', hf'⟩ := hf; ⟨f', hf'.congr_of_isOpen heq hD hx₀⟩

/-- Locality of `HasTVSGateauxDerivAt` under eventual equality at `x₀`. -/
theorem HasTVSGateauxDerivAt.congr_of_eventuallyEq [ContinuousAdd E] [ContinuousSMul 𝕜 E]
    [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] {f₁ f₂ : E → F} {f' : E →L[𝕜] F} {x₀ : E}
    (hf : HasTVSGateauxDerivAt f₁ f' x₀) (heq : f₁ =ᶠ[𝓝 x₀] f₂) :
    HasTVSGateauxDerivAt f₂ f' x₀ := fun v ↦ by
  rw [hasTVSDirDerivAt_iff_tendsto_inv_smul_sub]
  have h1 : {z : E | f₁ z = f₂ z} ∈ 𝓝 x₀ := Filter.eventually_iff.mp heq
  have h2 : (fun t : 𝕜 ↦ x₀ + t • v) ⁻¹' {z : E | f₁ z = f₂ z} ∈ 𝓝[≠] (0 : 𝕜) :=
    nhdsWithin_le_nhds <| (show ContinuousAt (fun t : 𝕜 ↦ x₀ + t • v) 0 by fun_prop)
      |>.preimage_mem_nhds (by simpa using h1)
  refine (hasTVSDirDerivAt_iff_tendsto_inv_smul_sub.mp (hf v)).congr'
    (Filter.eventually_of_mem h2 fun t ht ↦ ?_)
  have ht' : f₁ (x₀ + t • v) = f₂ (x₀ + t • v) := mem_ofPred.mp (mem_preimage.mp ht)
  simp [ht', heq.eq_of_nhds]
/-- Locality of `HasTVSGateauxDerivAt` on an open set `D` containing `x₀`. -/
theorem HasTVSGateauxDerivAt.congr_of_isOpen [ContinuousAdd E] [ContinuousSMul 𝕜 E]
    [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] {f₁ f₂ : E → F} {f' : E →L[𝕜] F} {D : Set E}
    {x₀ : E} (hf : HasTVSGateauxDerivAt f₁ f' x₀) (heq : EqOn f₁ f₂ D) (hD : IsOpen D)
    (hx₀ : x₀ ∈ D) : HasTVSGateauxDerivAt f₂ f' x₀ :=
  hf.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (hD.mem_nhds hx₀))
/-- Locality of `TVSGateauxDifferentiableAt` on an open set `D` containing `x₀`. -/
theorem TVSGateauxDifferentiableAt.congr_of_isOpen [ContinuousAdd E] [ContinuousSMul 𝕜 E]
    [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] {f₁ f₂ : E → F} {D : Set E} {x₀ : E}
    (hf : TVSGateauxDifferentiableAt 𝕜 f₁ x₀) (heq : EqOn f₁ f₂ D) (hD : IsOpen D)
    (hx₀ : x₀ ∈ D) : TVSGateauxDifferentiableAt 𝕜 f₂ x₀ :=
  let ⟨f', hf'⟩ := hf; ⟨f', hf'.congr_of_isOpen heq hD hx₀⟩

/-- Every continuous linear map `L : E →L[𝕜] F` has bornological Fréchet derivative `L` at `x₀`. -/
theorem ContinuousLinearMap.hasBornFDerivAt (L : E →L[𝕜] F) (x₀ : E) : HasBornFDerivAt L L x₀ :=
  fun _ _ _ hV ↦ Filter.eventually_of_mem self_mem_nhdsWithin fun _ (ht : _ ≠ 0) _ _ ↦ by
    simp [map_add, map_smul, inv_smul_smul₀ ht, mem_of_mem_nhds hV]
/-- Every continuous linear map is bornologically Fréchet differentiable at `x₀`. -/
theorem ContinuousLinearMap.bornDifferentiableAt (L : E →L[𝕜] F) (x₀ : E) :
    BornDifferentiableAt 𝕜 L x₀ := ⟨L, L.hasBornFDerivAt x₀⟩
/-- The identity map has bornological Fréchet derivative `ContinuousLinearMap.id 𝕜 E`. -/
theorem hasBornFDerivAt_id (x₀ : E) :
    HasBornFDerivAt (id : E → E) (ContinuousLinearMap.id 𝕜 E) x₀ :=
  (ContinuousLinearMap.id 𝕜 E).hasBornFDerivAt x₀
/-- Any constant map has bornological Fréchet derivative `0` at every point. -/
theorem hasBornFDerivAt_const (c : F) (x₀ : E) :
    HasBornFDerivAt (fun _ : E ↦ c) (0 : E →L[𝕜] F) x₀ :=
  fun _ _ _ hV ↦ Eventually.of_forall fun _ _ _ ↦ by simp [mem_of_mem_nhds hV]
/-- Any constant map is bornologically Fréchet differentiable at every point. -/
theorem bornDifferentiableAt_const (c : F) (x₀ : E) :
    BornDifferentiableAt 𝕜 (fun _ : E ↦ c) x₀ := ⟨0, hasBornFDerivAt_const c x₀⟩

/-- Addition of bornological Fréchet derivatives. -/
theorem HasBornFDerivAt.add [ContinuousAdd F] {f g : E → F} {f' g' : E →L[𝕜] F} {x₀ : E}
    (hf : HasBornFDerivAt f f' x₀) (hg : HasBornFDerivAt g g' x₀) :
    HasBornFDerivAt (fun x ↦ f x + g x) (f' + g') x₀ := by
  intro B hB V hV
  have hadd := continuous_add.tendsto' ((0 : F), (0 : F)) 0 (zero_add 0) hV
  rw [nhds_prod_eq] at hadd
  rcases Filter.mem_prod_iff.mp hadd with ⟨V₁, hV₁, V₂, hV₂, hsub⟩
  filter_upwards [hf B hB V₁ hV₁, hg B hB V₂ hV₂] with t ht₁ ht₂ x hx
  have heq : (t⁻¹ • (f (x₀ + t • x) - f x₀) - f' x) + (t⁻¹ • (g (x₀ + t • x) - g x₀) - g' x) =
      t⁻¹ • ((f (x₀ + t • x) + g (x₀ + t • x)) - (f x₀ + g x₀)) - (f' + g') x := by
    rw [add_apply, add_sub_add_comm, smul_add, add_sub_add_comm]
  exact heq ▸ mem_preimage.mp (hsub (mk_mem_prod (ht₁ x hx) (ht₂ x hx)))
/-- Addition preserves `BornDifferentiableAt`. -/
theorem BornDifferentiableAt.add [ContinuousAdd F] {f g : E → F} {x₀ : E}
    (hf : BornDifferentiableAt 𝕜 f x₀) (hg : BornDifferentiableAt 𝕜 g x₀) :
    BornDifferentiableAt 𝕜 (fun x ↦ f x + g x) x₀ :=
  let ⟨f', hf'⟩ := hf; let ⟨g', hg'⟩ := hg; ⟨f' + g', hf'.add hg'⟩
/-- Negation of a bornological Fréchet derivative. -/
theorem HasBornFDerivAt.neg [IsTopologicalAddGroup F] {f : E → F} {f' : E →L[𝕜] F} {x₀ : E}
    (hf : HasBornFDerivAt f f' x₀) : HasBornFDerivAt (fun x ↦ -f x) (-f') x₀ := by
  intro B hB V hV
  filter_upwards [hf B hB _ (continuous_neg.tendsto' 0 0 neg_zero hV)] with t ht x hx
  have heq : -(t⁻¹ • (f (x₀ + t • x) - f x₀) - f' x) =
      t⁻¹ • (-f (x₀ + t • x) - -f x₀) - (-f') x := by
    simp [sub_eq_add_neg, add_comm]
  simpa only [mem_preimage, heq] using ht x hx
/-- Negation preserves `BornDifferentiableAt`. -/
theorem BornDifferentiableAt.neg [IsTopologicalAddGroup F] {f : E → F} {x₀ : E}
    (hf : BornDifferentiableAt 𝕜 f x₀) : BornDifferentiableAt 𝕜 (fun x ↦ -f x) x₀ :=
  let ⟨f', hf'⟩ := hf; ⟨-f', hf'.neg⟩
/-- Subtraction of bornological Fréchet derivatives. -/
theorem HasBornFDerivAt.sub [IsTopologicalAddGroup F] {f g : E → F} {f' g' : E →L[𝕜] F} {x₀ : E}
    (hf : HasBornFDerivAt f f' x₀) (hg : HasBornFDerivAt g g' x₀) :
    HasBornFDerivAt (fun x ↦ f x - g x) (f' - g') x₀ := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
/-- Subtraction preserves `BornDifferentiableAt`. -/
theorem BornDifferentiableAt.sub [IsTopologicalAddGroup F] {f g : E → F} {x₀ : E}
    (hf : BornDifferentiableAt 𝕜 f x₀) (hg : BornDifferentiableAt 𝕜 g x₀) :
    BornDifferentiableAt 𝕜 (fun x ↦ f x - g x) x₀ :=
  let ⟨f', hf'⟩ := hf; let ⟨g', hg'⟩ := hg; ⟨f' - g', hf'.sub hg'⟩
/-- Scalar multiplication of a bornological Fréchet derivative by `c : 𝕜`. -/
theorem HasBornFDerivAt.const_smul [ContinuousSMul 𝕜 F] {f : E → F} {f' : E →L[𝕜] F} {x₀ : E}
    (c : 𝕜) (hf : HasBornFDerivAt f f' x₀) : HasBornFDerivAt (fun x ↦ c • f x) (c • f') x₀ := by
  intro B hB V hV
  filter_upwards [hf B hB _ ((continuous_const_smul c).tendsto' 0 0 (smul_zero c) hV)] with
    t ht x hx
  have heq : c • (t⁻¹ • (f (x₀ + t • x) - f x₀) - f' x) =
      t⁻¹ • (c • f (x₀ + t • x) - c • f x₀) - (c • f') x := by
    rw [smul_sub, smul_comm c t⁻¹, ← smul_sub, smul_apply]
  simpa only [mem_preimage, heq] using ht x hx
/-- Scalar multiplication preserves `BornDifferentiableAt`. -/
theorem BornDifferentiableAt.const_smul [ContinuousSMul 𝕜 F] {f : E → F} {x₀ : E} (c : 𝕜)
    (hf : BornDifferentiableAt 𝕜 f x₀) : BornDifferentiableAt 𝕜 (fun x ↦ c • f x) x₀ :=
  let ⟨f', hf'⟩ := hf; ⟨c • f', hf'.const_smul c⟩

/-- Pre-composition of `HasBornFDerivAt` with a continuous linear map `T : E₁ →L[𝕜] E`. -/
theorem HasBornFDerivAt.comp_continuousLinearMap {E₁ : Type*} [AddCommGroup E₁] [Module 𝕜 E₁]
    [TopologicalSpace E₁] {f : E → F} {f' : E →L[𝕜] F} {x₀ : E₁} (T : E₁ →L[𝕜] E)
    (hf : HasBornFDerivAt f f' (T x₀)) : HasBornFDerivAt (fun x ↦ f (T x)) (f'.comp T) x₀ :=
  fun B hB V hV ↦ (hf (T '' B) (hB.image T) V hV).mono fun _ ht x hx ↦ by
    simpa only [map_add, map_smul, ContinuousLinearMap.comp_apply] using
      ht (T x) (mem_image_of_mem T hx)
/-- Pre-composition with a continuous linear map preserves `BornDifferentiableAt`. -/
theorem BornDifferentiableAt.comp_continuousLinearMap {E₁ : Type*} [AddCommGroup E₁] [Module 𝕜 E₁]
    [TopologicalSpace E₁] {f : E → F} {x₀ : E₁} (T : E₁ →L[𝕜] E)
    (hf : BornDifferentiableAt 𝕜 f (T x₀)) : BornDifferentiableAt 𝕜 (fun x ↦ f (T x)) x₀ :=
  let ⟨f', hf'⟩ := hf; ⟨f'.comp T, hf'.comp_continuousLinearMap T⟩
/-- Post-composition of `HasBornFDerivAt` with a continuous linear map `S : F →L[𝕜] G`. -/
theorem ContinuousLinearMap.comp_hasBornFDerivAt {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    [TopologicalSpace G] (S : F →L[𝕜] G) {f : E → F} {f' : E →L[𝕜] F} {x₀ : E}
    (hf : HasBornFDerivAt f f' x₀) : HasBornFDerivAt (fun x ↦ S (f x)) (S.comp f') x₀ :=
  fun B hB _ hW ↦ (hf B hB _ (S.continuous.tendsto' 0 0 (map_zero S) hW)).mono fun _ ht x hx ↦ by
    simpa only [mem_preimage, map_sub, map_smul, ContinuousLinearMap.comp_apply] using ht x hx
/-- Right translation invariance of `HasBornFDerivAt`. -/
theorem HasBornFDerivAt.comp_add_right {f : E → F} {f' : E →L[𝕜] F} {x₀ : E} (a : E)
    (hf : HasBornFDerivAt f f' (x₀ + a)) : HasBornFDerivAt (fun x ↦ f (x + a)) f' x₀ :=
  fun B hB V hV ↦ (hf B hB V hV).mono fun t ht x hx ↦ by
    simpa only [add_right_comm x₀ (t • x) a] using ht x hx
/-- Right translation preserves `BornDifferentiableAt`. -/
theorem BornDifferentiableAt.comp_add_right {f : E → F} {x₀ : E} (a : E)
    (hf : BornDifferentiableAt 𝕜 f (x₀ + a)) : BornDifferentiableAt 𝕜 (fun x ↦ f (x + a)) x₀ :=
  let ⟨f', hf'⟩ := hf; ⟨f', hf'.comp_add_right a⟩
/-- Left translation invariance of `HasBornFDerivAt`. -/
theorem HasBornFDerivAt.comp_add_left {f : E → F} {f' : E →L[𝕜] F} {x₀ : E} (a : E)
    (hf : HasBornFDerivAt f f' (a + x₀)) : HasBornFDerivAt (fun x ↦ f (a + x)) f' x₀ :=
  fun B hB V hV ↦ (hf B hB V hV).mono fun _ ht x hx ↦ by simpa only [add_assoc] using ht x hx
/-- Scalar dilation rule for `HasBornFDerivAt`. -/
theorem HasBornFDerivAt.comp_const_smul [ContinuousSMul 𝕜 E] [ContinuousSMul 𝕜 F] {f : E → F}
    {f' : E →L[𝕜] F} {x₀ : E} (c : 𝕜) (hf : HasBornFDerivAt f f' (c • x₀)) :
    HasBornFDerivAt (fun x ↦ f (c • x)) (c • f') x₀ := by
  have hcomp := hf.comp_continuousLinearMap (c • ContinuousLinearMap.id 𝕜 E)
  have heq : f'.comp (c • ContinuousLinearMap.id 𝕜 E) = c • f' := by ext x; simp
  rwa [heq] at hcomp
/-- Scalar dilation preserves `BornDifferentiableAt`. -/
theorem BornDifferentiableAt.comp_const_smul [ContinuousSMul 𝕜 E] [ContinuousSMul 𝕜 F] {f : E → F}
    {x₀ : E} (c : 𝕜) (hf : BornDifferentiableAt 𝕜 f (c • x₀)) :
    BornDifferentiableAt 𝕜 (fun x ↦ f (c • x)) x₀ :=
  let ⟨f', hf'⟩ := hf; ⟨c • f', hf'.comp_const_smul c⟩
/-- Pre-composition of `HasTVSGateauxDerivAt` with a continuous linear map `T : E₁ →L[𝕜] E`. -/
theorem HasTVSGateauxDerivAt.comp_continuousLinearMap {E₁ : Type*} [AddCommGroup E₁] [Module 𝕜 E₁]
    [TopologicalSpace E₁] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] {f : E → F}
    {f' : E →L[𝕜] F} {x₀ : E₁} (T : E₁ →L[𝕜] E) (hf : HasTVSGateauxDerivAt f f' (T x₀)) :
    HasTVSGateauxDerivAt (fun x ↦ f (T x)) (f'.comp T) x₀ := fun v ↦
  hasTVSDirDerivAt_iff_tendsto_inv_smul_sub.mpr <|
    (hasTVSDirDerivAt_iff_tendsto_inv_smul_sub.mp (hf (T v))).congr fun _ ↦ by
      simp [map_add, map_smul]
/-- Pre-composition with a continuous linear map preserves `TVSGateauxDifferentiableAt`. -/
theorem TVSGateauxDifferentiableAt.comp_continuousLinearMap {E₁ : Type*} [AddCommGroup E₁]
    [Module 𝕜 E₁] [TopologicalSpace E₁] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] {f : E → F}
    {x₀ : E₁} (T : E₁ →L[𝕜] E) (hf : TVSGateauxDifferentiableAt 𝕜 f (T x₀)) :
    TVSGateauxDifferentiableAt 𝕜 (fun x ↦ f (T x)) x₀ :=
  let ⟨f', hf'⟩ := hf; ⟨f'.comp T, hf'.comp_continuousLinearMap T⟩

end BornFDeriv

/-! ### Section 2: Real scalar characterizations and normed-space equivalence -/

section RealAndNormed

/-- Real $\varepsilon$-$\delta$ characterization of `HasBornFDerivAt` for `f : E → ℝ`. -/
theorem hasBornFDerivAt_real_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x₀ : E} : HasBornFDerivAt f f' x₀ ↔
      ∀ B : Set E, Bornology.IsVonNBounded ℝ B → ∀ ε > 0, ∃ δ > 0,
        ∀ t : ℝ, 0 < |t| → |t| < δ → ∀ x ∈ B, |(f (x₀ + t • x) - f x₀) / t - f' x| < ε := by
  refine ⟨fun hf B hB ε hε ↦ ?_, fun h B hB V hV ↦ ?_⟩
  · rcases (eventually_nhdsWithin_iff.trans Metric.eventually_nhds_iff).mp
      (hf B hB _ (Metric.ball_mem_nhds 0 hε)) with ⟨δ, hδ, hs⟩
    exact ⟨δ, hδ, fun t h1 h2 x hx ↦ by
      simpa [Real.dist_eq, div_eq_inv_mul] using
        hs (by simpa [Real.dist_eq] using h2) (abs_pos.mp h1) x hx⟩
  · rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hball⟩
    rcases h B hB ε hε with ⟨δ, hδ, hs⟩
    exact (eventually_nhdsWithin_iff.trans Metric.eventually_nhds_iff).mpr
      ⟨δ, hδ, fun {t} h2 h1 x hx ↦ hball <| by
        simpa [Real.dist_eq, div_eq_inv_mul] using
          hs t (abs_pos.mpr h1) (by simpa [Real.dist_eq] using h2) x hx⟩

/-- Bounded-set supremum characterization of `HasBornFDerivAt` for `f : E → ℝ`, guarding `sSup`
with both `B.Nonempty` and `BddAbove`. -/
theorem hasBornFDerivAt_real_iff_csSup {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x₀ : E} : HasBornFDerivAt f f' x₀ ↔
      ∀ B : Set E, B.Nonempty → Bornology.IsVonNBounded ℝ B → ∀ ε > 0, ∃ δ > 0,
        ∀ t : ℝ, 0 < |t| → |t| < δ →
          BddAbove ((fun x ↦ |(f (x₀ + t • x) - f x₀) / t - f' x|) '' B) ∧
            sSup ((fun x ↦ |(f (x₀ + t • x) - f x₀) / t - f' x|) '' B) < ε := by
  rw [hasBornFDerivAt_real_iff]
  refine ⟨fun h B hBne hB ε hε ↦ ?_, fun h B hB ε hε ↦ ?_⟩
  · rcases h B hB (ε / 2) (half_pos hε) with ⟨δ, hδ, hs⟩
    exact ⟨δ, hδ, fun t h1 h2 ↦ ⟨⟨ε / 2, forall_mem_image.mpr fun x hx ↦ (hs t h1 h2 x hx).le⟩,
      (csSup_le (hBne.image _) (forall_mem_image.mpr fun x hx ↦ (hs t h1 h2 x hx).le)).trans_lt
        (half_lt_self hε)⟩⟩
  · rcases B.eq_empty_or_nonempty with rfl | hBne
    · exact ⟨1, zero_lt_one, fun _ _ _ _ hx ↦ False.elim hx⟩
    · rcases h B hBne hB ε hε with ⟨δ, hδ, hs⟩
      exact ⟨δ, hδ, fun t h1 h2 x hx ↦
        (le_csSup (hs t h1 h2).1 (mem_image_of_mem _ hx)).trans_lt (hs t h1 h2).2⟩

/-- Real $\varepsilon$-$\delta$ characterization of `HasTVSGateauxDerivAt` for `f : E → ℝ`. -/
theorem hasTVSGateauxDerivAt_real_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x₀ : E} : HasTVSGateauxDerivAt f f' x₀ ↔
      ∀ x : E, ∀ ε > 0, ∃ δ > 0,
        ∀ t : ℝ, 0 < |t| → |t| < δ → |(f (x₀ + t • x) - f x₀) / t - f' x| < ε := by
  refine forall_congr' fun x ↦ ?_
  rw [hasTVSDirDerivAt_iff_tendsto_inv_smul_sub, Metric.tendsto_nhdsWithin_nhds]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨δ, hδ, hs⟩
    exact ⟨δ, hδ, fun t h1 h2 ↦ by
      simpa [Real.dist_eq, div_eq_inv_mul] using
        hs (abs_pos.mp h1) (by simpa [Real.dist_eq] using h2)⟩
  · rcases h ε hε with ⟨δ, hδ, hs⟩
    exact ⟨δ, hδ, fun {t} h1 h2 ↦ by
      simpa [Real.dist_eq, div_eq_inv_mul] using
        hs t (abs_pos.mpr h1) (by simpa [Real.dist_eq] using h2)⟩

/-- From a seminormed space `E` into a normed space `F` over `𝕜`, `HasBornFDerivAt` coincides with
norm Fréchet differentiability `HasFDerivAt`. -/
theorem hasBornFDerivAt_iff_hasFDerivAt {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {f' : E →L[𝕜] F} {x₀ : E} :
    HasBornFDerivAt f f' x₀ ↔ HasFDerivAt f f' x₀ := by
  rw [hasFDerivAt_iff_isLittleO]
  constructor
  · intro hf
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
    have hc_pos : 0 < ‖c‖ := zero_lt_one.trans hc
    let U : Set E := Metric.closedBall (0 : E) 1
    have hU_bdd : Bornology.IsVonNBounded 𝕜 U := NormedSpace.isVonNBounded_closedBall 𝕜 E 1
    have hev := hf U hU_bdd (Metric.ball 0 (ε / (2 * ‖c‖)))
      (Metric.ball_mem_nhds 0 (div_pos hε (by positivity)))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ₀, hδ₀, hδ₀_spec⟩
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ₀ / ‖c‖, div_pos hδ₀ hc_pos, fun {y} hy ↦ ?_⟩
    let h : E := y - x₀
    have hy_eq : y = x₀ + h := (add_sub_cancel x₀ y).symm
    have hh : ‖h‖ < δ₀ / ‖c‖ := by simpa [h, dist_eq_norm] using hy
    rw [hy_eq, add_sub_cancel_left]
    by_cases hh0 : ‖h‖ = 0
    · have hzero : ‖f (x₀ + h) - f x₀ - f' h‖ = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (norm_nonneg _)
        rw [zero_add]
        have hevη := hf U hU_bdd (Metric.ball 0 η) (Metric.ball_mem_nhds 0 hη)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hevη
        rcases hevη with ⟨δ₁, hδ₁, hδ₁_spec⟩
        obtain ⟨t, ht_pos, ht_lt⟩ := NormedField.exists_norm_lt 𝕜 (lt_min hδ₁ zero_lt_one)
        have ht_ne : t ≠ 0 := norm_pos_iff.mp ht_pos
        have ht_δ₁ : dist t 0 < δ₁ := by
          simpa [dist_zero_right] using ht_lt.trans_le (min_le_left _ _)
        have ht_one : ‖t‖ ≤ 1 := (ht_lt.trans_le (min_le_right _ _)).le
        have hu : t⁻¹ • h ∈ U := by simp [U, norm_smul, hh0]
        have hmem := hδ₁_spec ht_δ₁ ht_ne (t⁻¹ • h) hu
        simp only [mem_ball_zero_iff, smul_inv_smul₀ ht_ne, map_smul] at hmem
        have hrew : f (x₀ + h) - f x₀ - f' h =
            t • (t⁻¹ • (f (x₀ + h) - f x₀) - t⁻¹ • f' h) := by
          rw [smul_sub, smul_inv_smul₀ ht_ne, smul_inv_smul₀ ht_ne]
        rw [hrew, norm_smul]
        exact (mul_le_mul_of_nonneg_left hmem.le (norm_nonneg t)).trans
          (by nlinarith [norm_nonneg t, ht_one])
      simp [hzero, hh0]
    · obtain ⟨d, hd_ne, hdh_lt, -, hd_inv⟩ := rescale_to_shell_semi_normed hc zero_lt_one hh0
      let u : E := d • h
      let t : 𝕜 := d⁻¹
      have ht_ne : t ≠ 0 := inv_ne_zero hd_ne
      have hu : u ∈ U := by simpa [U, mem_closedBall_zero_iff] using hdh_lt.le
      have ht_norm : ‖t‖ ≤ ‖c‖ * ‖h‖ := by simpa [t] using hd_inv
      have ht_lt : dist t 0 < δ₀ := by
        rw [dist_zero_right]; exact ht_norm.trans_lt ((lt_div_iff₀' hc_pos).mp hh)
      have hmem := mem_ball_zero_iff.mp (hδ₀_spec ht_lt ht_ne u hu)
      have htu : t • u = h := inv_smul_smul₀ hd_ne h
      have hrew : f (x₀ + h) - f x₀ - f' h = t • (t⁻¹ • (f (x₀ + t • u) - f x₀) - f' u) := by
        rw [htu, smul_sub, smul_inv_smul₀ ht_ne, ← map_smul f' t u, htu]
      rw [hrew, norm_smul]
      calc
        ‖t‖ * ‖t⁻¹ • (f (x₀ + t • u) - f x₀) - f' u‖
            ≤ (‖c‖ * ‖h‖) * (ε / (2 * ‖c‖)) := by gcongr
        _ = (ε / 2) * ‖h‖ := by field_simp [hc_pos.ne']
        _ ≤ ε * ‖h‖ := by gcongr; linarith
  · intro hf B hB V hV
    rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hball⟩
    rcases (NormedSpace.isVonNBounded_iff' 𝕜).mp hB with ⟨R, hR⟩
    let M : ℝ := max R 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hf' := hf.def (div_pos hε (by positivity : (0 : ℝ) < 2 * M))
    rw [Metric.eventually_nhds_iff] at hf'
    rcases hf' with ⟨δ, hδ, hδ_spec⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ / M, div_pos hδ hM_pos, fun {t} ht_lt ht_ne x hx ↦ hball ?_⟩
    simp only [dist_zero_right] at ht_lt
    have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht_ne
    have hxM : ‖x‖ ≤ M := (hR x hx).trans (le_max_left R 1)
    have htx : dist (x₀ + t • x) x₀ < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
      calc
        ‖t‖ * ‖x‖ ≤ ‖t‖ * M := by gcongr
        _ < (δ / M) * M := by gcongr
        _ = δ := div_mul_cancel₀ δ hM_pos.ne'
    have hbound := hδ_spec htx
    simp only [add_sub_cancel_left] at hbound
    rw [mem_ball_zero_iff]
    have hrew : t⁻¹ • (f (x₀ + t • x) - f x₀) - f' x =
        t⁻¹ • (f (x₀ + t • x) - f x₀ - f' (t • x)) := by
      symm; rw [smul_sub, map_smul, inv_smul_smul₀ (ht_ne : t ≠ 0)]
    rw [hrew, norm_smul, norm_inv]
    calc
      ‖t‖⁻¹ * ‖f (x₀ + t • x) - f x₀ - f' (t • x)‖
          ≤ ‖t‖⁻¹ * ((ε / (2 * M)) * ‖t • x‖) := by gcongr
      _ = (ε / (2 * M)) * ‖x‖ := by rw [norm_smul]; field_simp [ht_pos.ne']
      _ ≤ (ε / (2 * M)) * M := by gcongr
      _ = ε / 2 := by field_simp [hM_pos.ne']
      _ < ε := half_lt_self hε

/-- From a seminormed space `E` into a normed space `F` over `𝕜`, `BornDifferentiableAt` coincides
with `DifferentiableAt`. -/
theorem bornDifferentiableAt_iff_differentiableAt {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {x₀ : E} :
    BornDifferentiableAt 𝕜 f x₀ ↔ DifferentiableAt 𝕜 f x₀ :=
  ⟨fun ⟨_, hf'⟩ ↦ (hasBornFDerivAt_iff_hasFDerivAt.mp hf').differentiableAt,
    fun hf ↦ ⟨fderiv 𝕜 f x₀, hasBornFDerivAt_iff_hasFDerivAt.mpr hf.hasFDerivAt⟩⟩

/-- On `ℝ`, `TVSGateauxDifferentiableAt` into a normed space `F` coincides with `DifferentiableAt`.
-/
theorem tvsGateauxDifferentiableAt_real_dom_iff_differentiableAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {x₀ : ℝ} :
    TVSGateauxDifferentiableAt ℝ f x₀ ↔ DifferentiableAt ℝ f x₀ := by
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, fun hf ↦ ⟨fderiv ℝ f x₀, hf.hasFDerivAt.hasTVSGateauxDerivAt⟩⟩
  have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x₀ + t) - f x₀)) (𝓝[≠] 0) (𝓝 (L 1)) := by
    simpa [one_smul] using hasTVSDirDerivAt_iff_tendsto_inv_smul_sub.mp (hL 1)
  exact (hasDerivAt_iff_tendsto_slope_zero.mpr h1).differentiableAt

/-- On `ℝ`, `TVSGateauxDifferentiableAt` into a normed space `F` coincides with
`BornDifferentiableAt`. -/
theorem tvsGateauxDifferentiableAt_real_dom_iff_bornDifferentiableAt {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {x₀ : ℝ} :
    TVSGateauxDifferentiableAt ℝ f x₀ ↔ BornDifferentiableAt ℝ f x₀ :=
  tvsGateauxDifferentiableAt_real_dom_iff_differentiableAt.trans
    bornDifferentiableAt_iff_differentiableAt.symm

end RealAndNormed

/-! ### Section 3: Bound-covering continuous linear maps and descent of derivatives -/

section BoundCovering

namespace ContinuousLinearMap

/-- A continuous linear map `T : E →L[𝕜] F` is *bound-covering* if every von Neumann bounded subset
`B ⊆ F` is contained in `T '' C` for some von Neumann bounded subset `C ⊆ E`. -/
def IsBoundCovering {𝕜 E F : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (T : E →L[𝕜] F) :
    Prop :=
  ∀ B : Set F, Bornology.IsVonNBounded 𝕜 B → ∃ C : Set E, Bornology.IsVonNBounded 𝕜 C ∧ B ⊆ T '' C
/-- Definitional unfolding of `ContinuousLinearMap.IsBoundCovering`. -/
theorem isBoundCovering_def {𝕜 E F : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (T : E →L[𝕜] F) :
    T.IsBoundCovering = (∀ B : Set F, Bornology.IsVonNBounded 𝕜 B →
      ∃ C : Set E, Bornology.IsVonNBounded 𝕜 C ∧ B ⊆ T '' C) := rfl
/-- Characterization of `ContinuousLinearMap.IsBoundCovering`. -/
@[simp, grind =]
theorem isBoundCovering_iff {𝕜 E F : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {T : E →L[𝕜] F} :
    T.IsBoundCovering ↔ ∀ B : Set F, Bornology.IsVonNBounded 𝕜 B →
      ∃ C : Set E, Bornology.IsVonNBounded 𝕜 C ∧ B ⊆ T '' C := Iff.rfl
/-- The identity continuous linear map is bound-covering. -/
theorem isBoundCovering_id (𝕜 E : Type*) [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : (ContinuousLinearMap.id 𝕜 E).IsBoundCovering :=
  fun B hB ↦ ⟨B, hB, by simp⟩
/-- Composition of bound-covering continuous linear maps is bound-covering. -/
theorem IsBoundCovering.comp {𝕜 E F G : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [AddCommGroup G]
    [Module 𝕜 G] [TopologicalSpace G] {S : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hS : S.IsBoundCovering) (hT : T.IsBoundCovering) : (S.comp T).IsBoundCovering := fun B hB ↦ by
  rcases hS B hB with ⟨C₁, hC₁, h₁⟩; rcases hT C₁ hC₁ with ⟨C₂, hC₂, h₂⟩
  refine ⟨C₂, hC₂, fun _ hz ↦ ?_⟩
  rcases h₁ hz with ⟨_, hy, rfl⟩; rcases h₂ hy with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
/-- The first projection `ContinuousLinearMap.fst 𝕜 E F` is bound-covering. -/
theorem isBoundCovering_fst (𝕜 E F : Type*) [NormedDivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :
    (ContinuousLinearMap.fst 𝕜 E F).IsBoundCovering := fun B hB ↦
  ⟨ContinuousLinearMap.inl 𝕜 E F '' B, hB.image (ContinuousLinearMap.inl 𝕜 E F),
    fun x hx ↦ ⟨(x, 0), ⟨x, hx, rfl⟩, rfl⟩⟩
/-- The second projection `ContinuousLinearMap.snd 𝕜 E F` is bound-covering. -/
theorem isBoundCovering_snd (𝕜 E F : Type*) [NormedDivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :
    (ContinuousLinearMap.snd 𝕜 E F).IsBoundCovering := fun B hB ↦
  ⟨ContinuousLinearMap.inr 𝕜 E F '' B, hB.image (ContinuousLinearMap.inr 𝕜 E F),
    fun y hy ↦ ⟨(0, y), ⟨y, hy, rfl⟩, rfl⟩⟩

/-- Every coordinate projection `ContinuousLinearMap.proj i` of a Cartesian product is
bound-covering. -/
theorem isBoundCovering_proj {𝕜 ι : Type*} [NormedDivisionRing 𝕜] (G : ι → Type*)
    [∀ j, AddCommGroup (G j)] [∀ j, Module 𝕜 (G j)] [∀ j, TopologicalSpace (G j)] (i : ι) :
    (ContinuousLinearMap.proj (R := 𝕜) (φ := G) i).IsBoundCovering := fun B hB ↦ by
  classical
  let singleCLM : G i →L[𝕜] ∀ j, G j :=
    { toFun y := Pi.single i y
      map_add' := Pi.single_add i
      map_smul' := Pi.single_smul i
      cont := continuous_pi fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa only [Pi.single_eq_same] using continuous_id'
        · simpa [Pi.single_eq_of_ne hj] using continuous_const }
  exact ⟨singleCLM '' B, hB.image singleCLM,
    fun y hy ↦ ⟨singleCLM y, mem_image_of_mem singleCLM hy, Pi.single_eq_same i y⟩⟩

/-- Every open continuous linear map between seminormed spaces over a nontrivially normed field is
bound-covering. -/
theorem isBoundCovering_of_isOpenMap_seminormed {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : E →L[𝕜] F} (hT : IsOpenMap T) : T.IsBoundCovering := by
  intro B hB
  have h0 : (0 : F) ∈ T '' Metric.ball (0 : E) 1 :=
    ⟨0, Metric.mem_ball_self zero_lt_one, map_zero T⟩
  rcases Metric.isOpen_iff.mp (hT _ Metric.isOpen_ball) 0 h0 with ⟨r, hr_pos, hr_sub⟩
  rcases (hB (Metric.ball_mem_nhds (0 : F) hr_pos)).exists_pos with ⟨ρ, _, hρ_spec⟩
  rcases NormedField.exists_lt_norm 𝕜 ρ with ⟨a, ha⟩
  refine ⟨a • Metric.ball (0 : E) 1,
    ((NormedSpace.isVonNBounded_ball 𝕜 E 1).image (a • ContinuousLinearMap.id 𝕜 E)).subset
      (by rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw, by simp⟩), (hρ_spec a ha.le).trans ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rcases hr_sub hy with ⟨x, hx, rfl⟩
  exact ⟨a • x, smul_mem_smul_set hx, map_smul T a x⟩

end ContinuousLinearMap

/-- Every continuous linear equivalence `e : E ≃L[𝕜] F` is bound-covering. -/
theorem ContinuousLinearEquiv.isBoundCovering {𝕜 E F : Type*} [NormedDivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (e : E ≃L[𝕜] F) :
    (e : E →L[𝕜] F).IsBoundCovering := fun B hB ↦
  ⟨(e.symm : F →L[𝕜] E) '' B, hB.image (e.symm : F →L[𝕜] E),
    fun y hy ↦ ⟨e.symm y, mem_image_of_mem _ hy, e.apply_symm_apply y⟩⟩

section Descent

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousSMul 𝕜 G] [T2Space G]

private theorem descend_gateaux_clm {T : E →L[𝕜] F} (hopen : IsOpenMap T)
    (hsurj : Function.Surjective T) {f : F → G} {M : E →L[𝕜] G} {x₀ : E}
    (hM : HasTVSGateauxDerivAt (f ∘ T) M x₀) :
    ∃ L : F →L[𝕜] G, L.comp T = M ∧ HasTVSGateauxDerivAt f L (T x₀) := by
  have hker : LinearMap.ker T.toLinearMap ≤ LinearMap.ker M.toLinearMap := fun u hu ↦
    (hM u).unique <| hasTVSDirDerivAt_iff_tendsto_inv_smul_sub.mpr <|
      (tendsto_const_nhds : Tendsto (fun _ : 𝕜 ↦ (0 : G)) (𝓝[≠] 0) (𝓝 0)).congr fun t ↦ by
        have hTu : T u = 0 := hu
        simp [map_add, map_smul, hTu]
  let qEquiv := LinearMap.quotKerEquivOfSurjective T.toLinearMap hsurj
  let L₀ : F →ₗ[𝕜] G :=
    (Submodule.liftQ (LinearMap.ker T.toLinearMap) M.toLinearMap hker).comp qEquiv.symm.toLinearMap
  have hL₀_comp : ∀ x : E, L₀ (T x) = M x := fun x ↦ by
    simp [L₀, (qEquiv.symm_apply_eq.mpr rfl : qEquiv.symm (T x) = Submodule.Quotient.mk x)]
  let L : F →L[𝕜] G := ⟨L₀, (hopen.isQuotientMap T.continuous hsurj).continuous_iff.mpr
    ((funext hL₀_comp : L₀ ∘ T = M) ▸ M.continuous)⟩
  refine ⟨L, ContinuousLinearMap.ext hL₀_comp, fun w ↦ ?_⟩
  rcases hsurj w with ⟨v, rfl⟩
  have hLv : L (T v) = M v := hL₀_comp v
  rw [hasTVSDirDerivAt_iff_tendsto_inv_smul_sub, hLv]
  exact (hasTVSDirDerivAt_iff_tendsto_inv_smul_sub.mp (hM v)).congr fun _ ↦ by
    simp [map_add, map_smul]
/-- Exact descent of `TVSGateauxDifferentiableAt` along an open surjective continuous linear map. -/
theorem tvsGateauxDifferentiableAt_comp_iff_of_isOpenMap {T : E →L[𝕜] F} (hopen : IsOpenMap T)
    (hsurj : Function.Surjective T) {f : F → G} {x₀ : E} :
    TVSGateauxDifferentiableAt 𝕜 (f ∘ T) x₀ ↔ TVSGateauxDifferentiableAt 𝕜 f (T x₀) :=
  ⟨fun ⟨_, hM⟩ ↦ let ⟨L, _, hL⟩ := descend_gateaux_clm hopen hsurj hM; ⟨L, hL⟩,
    fun hf ↦ hf.comp_continuousLinearMap T⟩
/-- Exact descent of `BornDifferentiableAt` along an open, surjective, bound-covering CLM. -/
theorem bornDifferentiableAt_comp_iff_of_isBoundCovering [ContinuousSMul 𝕜 E] {T : E →L[𝕜] F}
    (hopen : IsOpenMap T) (hsurj : Function.Surjective T) (hcov : T.IsBoundCovering)
    {f : F → G} {x₀ : E} :
    BornDifferentiableAt 𝕜 (f ∘ T) x₀ ↔ BornDifferentiableAt 𝕜 f (T x₀) := by
  refine ⟨fun ⟨M, hM⟩ ↦ ?_, fun hf ↦ hf.comp_continuousLinearMap T⟩
  rcases descend_gateaux_clm hopen hsurj hM.hasTVSGateauxDerivAt with ⟨L, hLT, _⟩
  refine ⟨L, fun B hB V hV ↦ ?_⟩
  rcases hcov B hB with ⟨C, hC, hBC⟩
  filter_upwards [hM C hC V hV] with t ht y hy
  rcases hBC hy with ⟨x, hxC, rfl⟩
  simpa [Function.comp_def, map_add, map_smul, (by rw [← hLT]; rfl : M x = L (T x))] using ht x hxC

end Descent

end BoundCovering

/-! ### Section 4: Differentiability classes of real topological vector spaces -/

section DifferentiabilityClasses

/-- A real topological vector space `E` is an *Asplund space* (`IsAsplundTVS E`, $\mathrm{ASP}$) if
every continuous convex `f : E → ℝ` on any nonempty open convex `D ⊆ E` is bornologically Fréchet
differentiable on a dense $G_\delta$ subset of `D`. -/
class IsAsplundTVS (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] : Prop where
  /-- Existence of a dense $G_\delta$ subset of bornological Fréchet differentiability points. -/
  exists_dense_isGδ_bornDifferentiableAt : ∀ ⦃D : Set E⦄, IsOpen D → D.Nonempty → Convex ℝ D →
    ∀ ⦃f : E → ℝ⦄, ContinuousOn f D → ConvexOn ℝ D f →
      ∃ G : Set D, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, BornDifferentiableAt ℝ f x.val

/-- A real topological vector space `E` is a *weak Asplund space* (`IsWeakAsplundTVS E`,
$\mathrm{WASP}$) if every continuous convex `f : E → ℝ` on any nonempty open convex `D ⊆ E` is TVS
Gâteaux differentiable on a dense $G_\delta$ subset of `D`. -/
class IsWeakAsplundTVS (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] : Prop where
  /-- Existence of a dense $G_\delta$ subset of TVS Gâteaux differentiability points. -/
  exists_dense_isGδ_tvsGateauxDifferentiableAt : ∀ ⦃D : Set E⦄, IsOpen D → D.Nonempty → Convex ℝ D →
    ∀ ⦃f : E → ℝ⦄, ContinuousOn f D → ConvexOn ℝ D f →
      ∃ G : Set D, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, TVSGateauxDifferentiableAt ℝ f x.val

/-- A real topological vector space `E` is a *Fréchet differentiability space*
(`IsFrechetDiffTVS E`, $\mathrm{FDS}$) if bornological Fréchet differentiability points are dense in
every nonempty open convex `D ⊆ E` for every continuous convex `f : E → ℝ` on `D`. -/
class IsFrechetDiffTVS (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] : Prop where
  /-- Density of bornological Fréchet differentiability points on every nonempty open convex set. -/
  dense_bornDifferentiableAt : ∀ ⦃D : Set E⦄, IsOpen D → D.Nonempty → Convex ℝ D →
    ∀ ⦃f : E → ℝ⦄, ContinuousOn f D → ConvexOn ℝ D f →
      Dense {x : D | BornDifferentiableAt ℝ f x.val}

/-- A real topological vector space `E` is a *Gâteaux differentiability space*
(`IsGateauxDiffTVS E`, $\mathrm{GDS}$) if TVS Gâteaux differentiability points are dense in every
nonempty open convex `D ⊆ E` for every continuous convex `f : E → ℝ` on `D`. -/
class IsGateauxDiffTVS (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] : Prop where
  /-- Density of TVS Gâteaux differentiability points on every nonempty open convex set. -/
  dense_tvsGateauxDifferentiableAt : ∀ ⦃D : Set E⦄, IsOpen D → D.Nonempty → Convex ℝ D →
    ∀ ⦃f : E → ℝ⦄, ContinuousOn f D → ConvexOn ℝ D f →
      Dense {x : D | TVSGateauxDifferentiableAt ℝ f x.val}

section ClassAPI

variable (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Ambient characterization of `IsAsplundTVS E`. -/
theorem isAsplundTVS_iff : IsAsplundTVS E ↔
    ∀ ⦃D : Set E⦄, IsOpen D → D.Nonempty → Convex ℝ D → ∀ ⦃f : E → ℝ⦄, ContinuousOn f D →
      ConvexOn ℝ D f → ∃ G : Set D, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, BornDifferentiableAt ℝ f x.val :=
  ⟨fun h ↦ h.exists_dense_isGδ_bornDifferentiableAt, fun h ↦ ⟨h⟩⟩
/-- Ambient characterization of `IsWeakAsplundTVS E`. -/
theorem isWeakAsplundTVS_iff : IsWeakAsplundTVS E ↔
    ∀ ⦃D : Set E⦄, IsOpen D → D.Nonempty → Convex ℝ D → ∀ ⦃f : E → ℝ⦄, ContinuousOn f D →
      ConvexOn ℝ D f →
        ∃ G : Set D, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, TVSGateauxDifferentiableAt ℝ f x.val :=
  ⟨fun h ↦ h.exists_dense_isGδ_tvsGateauxDifferentiableAt, fun h ↦ ⟨h⟩⟩
/-- Ambient characterization of `IsFrechetDiffTVS E`. -/
theorem isFrechetDiffTVS_iff : IsFrechetDiffTVS E ↔
    ∀ ⦃D : Set E⦄, IsOpen D → D.Nonempty → Convex ℝ D → ∀ ⦃f : E → ℝ⦄, ContinuousOn f D →
      ConvexOn ℝ D f → Dense {x : D | BornDifferentiableAt ℝ f x.val} :=
  ⟨fun h ↦ h.dense_bornDifferentiableAt, fun h ↦ ⟨h⟩⟩
/-- Ambient characterization of `IsGateauxDiffTVS E`. -/
theorem isGateauxDiffTVS_iff : IsGateauxDiffTVS E ↔
    ∀ ⦃D : Set E⦄, IsOpen D → D.Nonempty → Convex ℝ D → ∀ ⦃f : E → ℝ⦄, ContinuousOn f D →
      ConvexOn ℝ D f → Dense {x : D | TVSGateauxDifferentiableAt ℝ f x.val} :=
  ⟨fun h ↦ h.dense_tvsGateauxDifferentiableAt, fun h ↦ ⟨h⟩⟩

omit [AddCommGroup E] [Module ℝ E] in
private lemma extend_subtype_continuousOn {D : Set E} {g : D → ℝ} (hg : Continuous g) :
    ContinuousOn (Function.extend Subtype.val g 0) D := by
  have heq : D.domRestrict (Function.extend Subtype.val g 0) = g :=
    funext fun x ↦ Subtype.val_injective.extend_apply g 0 x
  exact continuousOn_iff_continuous_domRestrict.mpr (heq.symm ▸ hg)
omit [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] in
private lemma extend_domRestrict_eqOn (D : Set E) (f : E → ℝ) :
    EqOn (Function.extend Subtype.val (D.domRestrict f) 0) f D :=
  fun y hy ↦ Subtype.val_injective.extend_apply (D.domRestrict f) 0 ⟨y, hy⟩

/-- Intrinsic subtype characterization of `IsAsplundTVS E`. -/
theorem isAsplundTVS_iff_subtype [ContinuousAdd E] : IsAsplundTVS E ↔
    ∀ ⦃D : Set E⦄, IsOpen D → D.Nonempty → Convex ℝ D → ∀ g : D → ℝ, Continuous g →
      ConvexOn ℝ D (Function.extend Subtype.val g 0) → ∃ G : Set D, IsGδ G ∧ Dense G ∧
        ∀ x ∈ G, BornDifferentiableAt ℝ (Function.extend Subtype.val g 0) x.val := by
  rw [isAsplundTVS_iff]
  refine ⟨fun h D hDo hDne hDc g hg hc ↦ h hDo hDne hDc (extend_subtype_continuousOn E hg) hc,
    fun h D hDo hDne hDc f hf_cont hf_conv ↦ ?_⟩
  have heq := extend_domRestrict_eqOn E D f
  rcases h hDo hDne hDc (D.domRestrict f) (continuousOn_iff_continuous_domRestrict.mp hf_cont)
    (hf_conv.congr heq.symm) with ⟨G, hGδ, hGdense, hG⟩
  exact ⟨G, hGδ, hGdense, fun x hx ↦ (hG x hx).congr_of_isOpen heq hDo x.property⟩
/-- Intrinsic subtype characterization of `IsWeakAsplundTVS E`. -/
theorem isWeakAsplundTVS_iff_subtype [ContinuousAdd E] [ContinuousSMul ℝ E] : IsWeakAsplundTVS E ↔
    ∀ ⦃D : Set E⦄, IsOpen D → D.Nonempty → Convex ℝ D → ∀ g : D → ℝ, Continuous g →
      ConvexOn ℝ D (Function.extend Subtype.val g 0) → ∃ G : Set D, IsGδ G ∧ Dense G ∧
        ∀ x ∈ G, TVSGateauxDifferentiableAt ℝ (Function.extend Subtype.val g 0) x.val := by
  rw [isWeakAsplundTVS_iff]
  refine ⟨fun h D hDo hDne hDc g hg hc ↦ h hDo hDne hDc (extend_subtype_continuousOn E hg) hc,
    fun h D hDo hDne hDc f hf_cont hf_conv ↦ ?_⟩
  have heq := extend_domRestrict_eqOn E D f
  rcases h hDo hDne hDc (D.domRestrict f) (continuousOn_iff_continuous_domRestrict.mp hf_cont)
    (hf_conv.congr heq.symm) with ⟨G, hGδ, hGdense, hG⟩
  exact ⟨G, hGδ, hGdense, fun x hx ↦ (hG x hx).congr_of_isOpen heq hDo x.property⟩
/-- Intrinsic subtype characterization of `IsFrechetDiffTVS E`. -/
theorem isFrechetDiffTVS_iff_subtype [ContinuousAdd E] : IsFrechetDiffTVS E ↔
    ∀ ⦃D : Set E⦄, IsOpen D → D.Nonempty → Convex ℝ D → ∀ g : D → ℝ, Continuous g →
      ConvexOn ℝ D (Function.extend Subtype.val g 0) →
        Dense {x : D | BornDifferentiableAt ℝ (Function.extend Subtype.val g 0) x.val} := by
  rw [isFrechetDiffTVS_iff]
  refine ⟨fun h D hDo hDne hDc g hg hc ↦ h hDo hDne hDc (extend_subtype_continuousOn E hg) hc,
    fun h D hDo hDne hDc f hf_cont hf_conv ↦ ?_⟩
  have heq := extend_domRestrict_eqOn E D f
  exact (h hDo hDne hDc (D.domRestrict f) (continuousOn_iff_continuous_domRestrict.mp hf_cont)
    (hf_conv.congr heq.symm)).mono fun x hx ↦
      (hx : BornDifferentiableAt ℝ _ x.val).congr_of_isOpen heq hDo x.property
/-- Intrinsic subtype characterization of `IsGateauxDiffTVS E`. -/
theorem isGateauxDiffTVS_iff_subtype [ContinuousAdd E] [ContinuousSMul ℝ E] : IsGateauxDiffTVS E ↔
    ∀ ⦃D : Set E⦄, IsOpen D → D.Nonempty → Convex ℝ D → ∀ g : D → ℝ, Continuous g →
      ConvexOn ℝ D (Function.extend Subtype.val g 0) →
        Dense {x : D | TVSGateauxDifferentiableAt ℝ (Function.extend Subtype.val g 0) x.val} := by
  rw [isGateauxDiffTVS_iff]
  refine ⟨fun h D hDo hDne hDc g hg hc ↦ h hDo hDne hDc (extend_subtype_continuousOn E hg) hc,
    fun h D hDo hDne hDc f hf_cont hf_conv ↦ ?_⟩
  have heq := extend_domRestrict_eqOn E D f
  exact (h hDo hDne hDc (D.domRestrict f) (continuousOn_iff_continuous_domRestrict.mp hf_cont)
    (hf_conv.congr heq.symm)).mono fun x hx ↦
      (hx : TVSGateauxDifferentiableAt ℝ _ x.val).congr_of_isOpen heq hDo x.property

end ClassAPI

section HierarchyAndPermanence

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- Every Asplund TVS is a weak Asplund TVS ($\mathrm{ASP} \implies \mathrm{WASP}$). -/
instance IsAsplundTVS.toIsWeakAsplundTVS [ContinuousSMul ℝ E] [IsAsplundTVS E] :
    IsWeakAsplundTVS E where
  exists_dense_isGδ_tvsGateauxDifferentiableAt _ hDo hDne hDc _ hf_cont hf_conv :=
    let ⟨G, hGδ, hGdense, hG⟩ :=
      IsAsplundTVS.exists_dense_isGδ_bornDifferentiableAt hDo hDne hDc hf_cont hf_conv
    ⟨G, hGδ, hGdense, fun x hx ↦ (hG x hx).tvsGateauxDifferentiableAt⟩
/-- Every Asplund TVS is a Fréchet differentiability space ($\mathrm{ASP} \implies \mathrm{FDS}$).
-/
instance IsAsplundTVS.toIsFrechetDiffTVS [IsAsplundTVS E] : IsFrechetDiffTVS E where
  dense_bornDifferentiableAt _ hDo hDne hDc _ hf_cont hf_conv :=
    let ⟨_, _, hGdense, hG⟩ :=
      IsAsplundTVS.exists_dense_isGδ_bornDifferentiableAt hDo hDne hDc hf_cont hf_conv
    hGdense.mono hG
/-- Every weak Asplund TVS is a Gâteaux differentiability space
($\mathrm{WASP} \implies \mathrm{GDS}$). -/
instance IsWeakAsplundTVS.toIsGateauxDiffTVS [IsWeakAsplundTVS E] : IsGateauxDiffTVS E where
  dense_tvsGateauxDifferentiableAt _ hDo hDne hDc _ hf_cont hf_conv :=
    let ⟨_, _, hGdense, hG⟩ :=
      IsWeakAsplundTVS.exists_dense_isGδ_tvsGateauxDifferentiableAt hDo hDne hDc hf_cont hf_conv
    hGdense.mono hG
/-- Every Fréchet differentiability space is a Gâteaux differentiability space
($\mathrm{FDS} \implies \mathrm{GDS}$). -/
instance IsFrechetDiffTVS.toIsGateauxDiffTVS [ContinuousSMul ℝ E] [IsFrechetDiffTVS E] :
    IsGateauxDiffTVS E where
  dense_tvsGateauxDifferentiableAt _ hDo hDne hDc _ hf_cont hf_conv :=
    (IsFrechetDiffTVS.dense_bornDifferentiableAt hDo hDne hDc hf_cont hf_conv).mono
      fun x hx ↦ (hx : BornDifferentiableAt ℝ _ x.val).tvsGateauxDifferentiableAt

private def preimageDomainHomeomorph (e : E ≃L[ℝ] F) (D : Set F) : (e ⁻¹' D) ≃ₜ D :=
  { toFun x := ⟨e x.val, x.property⟩
    invFun y :=
      ⟨e.symm y.val, show e (e.symm y.val) ∈ D from (e.apply_symm_apply y.val).symm ▸ y.property⟩
    left_inv x := Subtype.ext (e.symm_apply_apply x.val)
    right_inv y := Subtype.ext (e.apply_symm_apply y.val)
    continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
    continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk _ }
private lemma surj_dense_image_domain (T : E →L[ℝ] F) (hsurj : Function.Surjective T) {D : Set F}
    {S : Set (T ⁻¹' D)} (hd : Dense S) {Q : F → Prop} (hQ : ∀ x ∈ S, Q (T x.val)) :
    Dense {y : D | Q y.val} := by
  let p : (T ⁻¹' D) → D := fun x ↦ ⟨T x.val, x.property⟩
  have hp_surj : Function.Surjective p := fun y ↦
    let ⟨x, hx⟩ := hsurj y.val; ⟨⟨x, by simp [hx, y.property]⟩, Subtype.ext hx⟩
  refine (hp_surj.denseRange.dense_image
    ((T.continuous.comp continuous_subtypeVal).subtype_mk _) hd).mono ?_
  rintro _ ⟨x, hx, rfl⟩; exact hQ x hx

/-- Transfer of `IsAsplundTVS` along a continuous linear equivalence `e : E ≃L[ℝ] F`. -/
theorem ContinuousLinearEquiv.isAsplundTVS (e : E ≃L[ℝ] F) [IsAsplundTVS E] : IsAsplundTVS F where
  exists_dense_isGδ_bornDifferentiableAt D hDo hDne hDc f hf_cont hf_conv := by
    rcases hDne with ⟨y₀, hy₀⟩
    rcases IsAsplundTVS.exists_dense_isGδ_bornDifferentiableAt (e.continuous.isOpen_preimage D hDo)
      ⟨e.symm y₀, by simp [hy₀]⟩ (hDc.linear_preimage e.toLinearMap)
      (hf_cont.comp e.continuous.continuousOn (mapsTo_preimage e D))
      (hf_conv.comp_linearMap e.toLinearMap) with ⟨G', hG'δ, hG'd, hG'⟩
    let h := preimageDomainHomeomorph e D
    refine ⟨h.symm ⁻¹' G', hG'δ.preimage h.symm.continuous, hG'd.preimage h.symm.isOpenMap,
      fun y hy ↦ ?_⟩
    have hcomp := (hG' (h.symm y) hy).comp_continuousLinearMap (e.symm : F →L[ℝ] E)
    have hfe : (fun z : F ↦ (f ∘ e) ((e.symm : F →L[ℝ] E) z)) = f := funext fun z ↦ by simp
    exact hfe ▸ hcomp
/-- Equivalence of `IsAsplundTVS` across `e : E ≃L[ℝ] F`. -/
theorem ContinuousLinearEquiv.isAsplundTVS_iff (e : E ≃L[ℝ] F) : IsAsplundTVS E ↔ IsAsplundTVS F :=
  ⟨fun _ ↦ e.isAsplundTVS, fun _ ↦ e.symm.isAsplundTVS⟩
/-- Transfer of `IsWeakAsplundTVS` along a continuous linear equivalence `e : E ≃L[ℝ] F`. -/
theorem ContinuousLinearEquiv.isWeakAsplundTVS (e : E ≃L[ℝ] F) [IsWeakAsplundTVS E] :
    IsWeakAsplundTVS F where
  exists_dense_isGδ_tvsGateauxDifferentiableAt D hDo hDne hDc f hf_cont hf_conv := by
    rcases hDne with ⟨y₀, hy₀⟩
    rcases IsWeakAsplundTVS.exists_dense_isGδ_tvsGateauxDifferentiableAt
      (e.continuous.isOpen_preimage D hDo) ⟨e.symm y₀, by simp [hy₀]⟩
      (hDc.linear_preimage e.toLinearMap)
      (hf_cont.comp e.continuous.continuousOn (mapsTo_preimage e D))
      (hf_conv.comp_linearMap e.toLinearMap) with ⟨G', hG'δ, hG'd, hG'⟩
    let h := preimageDomainHomeomorph e D
    refine ⟨h.symm ⁻¹' G', hG'δ.preimage h.symm.continuous, hG'd.preimage h.symm.isOpenMap,
      fun y hy ↦ ?_⟩
    have hcomp := (hG' (h.symm y) hy).comp_continuousLinearMap (e.symm : F →L[ℝ] E)
    have hfe : (fun z : F ↦ (f ∘ e) ((e.symm : F →L[ℝ] E) z)) = f := funext fun z ↦ by simp
    exact hfe ▸ hcomp
/-- Equivalence of `IsWeakAsplundTVS` across `e : E ≃L[ℝ] F`. -/
theorem ContinuousLinearEquiv.isWeakAsplundTVS_iff (e : E ≃L[ℝ] F) :
    IsWeakAsplundTVS E ↔ IsWeakAsplundTVS F :=
  ⟨fun _ ↦ e.isWeakAsplundTVS, fun _ ↦ e.symm.isWeakAsplundTVS⟩
/-- Descent of `IsGateauxDiffTVS` along an open surjective continuous linear map `T : E →L[ℝ] F`. -/
theorem IsGateauxDiffTVS.of_isOpenMap_surjective [IsGateauxDiffTVS E] (T : E →L[ℝ] F)
    (hopen : IsOpenMap T) (hsurj : Function.Surjective T) : IsGateauxDiffTVS F where
  dense_tvsGateauxDifferentiableAt D hDo hDne hDc f hf_cont hf_conv := by
    rcases hDne with ⟨y₀, hy₀⟩; rcases hsurj y₀ with ⟨x₀, rfl⟩
    exact surj_dense_image_domain T hsurj (IsGateauxDiffTVS.dense_tvsGateauxDifferentiableAt
      (T.continuous.isOpen_preimage D hDo) ⟨x₀, hy₀⟩ (hDc.linear_preimage T.toLinearMap)
      (hf_cont.comp T.continuous.continuousOn (mapsTo_preimage T D))
      (hf_conv.comp_linearMap T.toLinearMap)) fun _ hx ↦
        (tvsGateauxDifferentiableAt_comp_iff_of_isOpenMap hopen hsurj).mp hx
/-- Descent of `IsFrechetDiffTVS` along an open, surjective, bound-covering continuous linear map
`T : E →L[ℝ] F`. -/
theorem IsFrechetDiffTVS.of_isOpenMap_surjective_isBoundCovering [ContinuousSMul ℝ E]
    [IsFrechetDiffTVS E] (T : E →L[ℝ] F) (hopen : IsOpenMap T) (hsurj : Function.Surjective T)
    (hcov : T.IsBoundCovering) : IsFrechetDiffTVS F where
  dense_bornDifferentiableAt D hDo hDne hDc f hf_cont hf_conv := by
    rcases hDne with ⟨y₀, hy₀⟩; rcases hsurj y₀ with ⟨x₀, rfl⟩
    exact surj_dense_image_domain T hsurj (IsFrechetDiffTVS.dense_bornDifferentiableAt
      (T.continuous.isOpen_preimage D hDo) ⟨x₀, hy₀⟩ (hDc.linear_preimage T.toLinearMap)
      (hf_cont.comp T.continuous.continuousOn (mapsTo_preimage T D))
      (hf_conv.comp_linearMap T.toLinearMap)) fun _ hx ↦
        (bornDifferentiableAt_comp_iff_of_isBoundCovering hopen hsurj hcov).mp hx
/-- Transfer of `IsFrechetDiffTVS` along a continuous linear equivalence `e : E ≃L[ℝ] F`. -/
theorem ContinuousLinearEquiv.isFrechetDiffTVS (e : E ≃L[ℝ] F) [IsFrechetDiffTVS E] :
    IsFrechetDiffTVS F where
  dense_bornDifferentiableAt D hDo hDne hDc f hf_cont hf_conv := by
    rcases hDne with ⟨y₀, hy₀⟩
    have hd := IsFrechetDiffTVS.dense_bornDifferentiableAt (e.continuous.isOpen_preimage D hDo)
      ⟨e.symm y₀, by simp [hy₀]⟩ (hDc.linear_preimage e.toLinearMap)
      (hf_cont.comp e.continuous.continuousOn (mapsTo_preimage e D))
      (hf_conv.comp_linearMap e.toLinearMap)
    let h := preimageDomainHomeomorph e D
    refine (hd.preimage h.symm.isOpenMap).mono fun y hy ↦ mem_ofPred.mpr ?_
    have hcomp := (mem_ofPred.mp (mem_preimage.mp hy)).comp_continuousLinearMap (e.symm : F →L[ℝ] E)
    have hfe : (fun z : F ↦ (f ∘ e) ((e.symm : F →L[ℝ] E) z)) = f := funext fun z ↦ by simp
    exact hfe ▸ hcomp
/-- Equivalence of `IsFrechetDiffTVS` across `e : E ≃L[ℝ] F`. -/
theorem ContinuousLinearEquiv.isFrechetDiffTVS_iff (e : E ≃L[ℝ] F) :
    IsFrechetDiffTVS E ↔ IsFrechetDiffTVS F :=
  ⟨fun _ ↦ e.isFrechetDiffTVS, fun _ ↦ e.symm.isFrechetDiffTVS⟩
/-- Transfer of `IsGateauxDiffTVS` along a continuous linear equivalence `e : E ≃L[ℝ] F`. -/
theorem ContinuousLinearEquiv.isGateauxDiffTVS (e : E ≃L[ℝ] F) [IsGateauxDiffTVS E] :
    IsGateauxDiffTVS F :=
  IsGateauxDiffTVS.of_isOpenMap_surjective (e : E →L[ℝ] F) e.toHomeomorph.isOpenMap e.surjective
/-- Equivalence of `IsGateauxDiffTVS` across `e : E ≃L[ℝ] F`. -/
theorem ContinuousLinearEquiv.isGateauxDiffTVS_iff (e : E ≃L[ℝ] F) :
    IsGateauxDiffTVS E ↔ IsGateauxDiffTVS F :=
  ⟨fun _ ↦ e.isGateauxDiffTVS, fun _ ↦ e.symm.isGateauxDiffTVS⟩

/-- Every subsingleton real topological vector space is an Asplund space. -/
instance Subsingleton.instIsAsplundTVS [Subsingleton E] : IsAsplundTVS E where
  exists_dense_isGδ_bornDifferentiableAt _ _ _ _ f _ _ :=
    ⟨univ, IsGδ.univ, dense_univ, fun x _ ↦ by
      have hconst : f = fun _ ↦ f x.val :=
        funext fun y ↦ congr_arg f (Subsingleton.elim y x.val)
      exact hconst ▸ bornDifferentiableAt_const (f x.val) x.val⟩

end HierarchyAndPermanence

end DifferentiabilityClasses

/-! ### Section 5: Liouville's theorem for bounded convex functions and Sharp's theorem -/

section LiouvilleAndSharp

/-- Liouville property for convex functions bounded above: every `f : E → ℝ` convex on `Set.univ`
in a real module `E` with `BddAbove (Set.range f)` is constant. -/
theorem ConvexOn.eq_const_of_bddAbove {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hbdd : BddAbove (Set.range f)) (x y : E) : f x = f y := by
  rcases hbdd with ⟨M, hM⟩
  suffices hle : ∀ a b : E, f a ≤ f b from le_antisymm (hle x y) (hle y x)
  intro x y
  by_contra! hlt
  have hδ : 0 < f x - f y := sub_pos.mpr hlt
  let lam : ℝ := max 2 ((M - f y) / (f x - f y) + 1)
  have hlam_gt_one : 1 < lam := one_lt_two.trans_le (le_max_left _ _)
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt_one
  have ha : 0 ≤ 1 - lam⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hlam_gt_one.le)
  have hb : 0 ≤ lam⁻¹ := inv_nonneg.mpr hlam_pos.le
  have hab : (1 - lam⁻¹) + lam⁻¹ = 1 := sub_add_cancel 1 lam⁻¹
  have hcomb : (1 - lam⁻¹) • y + lam⁻¹ • (y + lam • (x - y)) = x := by
    rw [smul_add, inv_smul_smul₀ hlam_pos.ne', sub_smul, one_smul]; abel
  have hconv := hf.2 (mem_univ y) (mem_univ (y + lam • (x - y))) ha hb hab
  rw [hcomb] at hconv; simp only [smul_eq_mul] at hconv
  have hmul : lam * f x ≤ (lam - 1) * f y + f (y + lam • (x - y)) := by
    have h1 := mul_le_mul_of_nonneg_left hconv hlam_pos.le
    have h2 : lam * ((1 - lam⁻¹) * f y + lam⁻¹ * f (y + lam • (x - y))) =
        (lam - 1) * f y + f (y + lam • (x - y)) := by field_simp [hlam_pos.ne']
    rwa [h2] at h1
  have hbound : f (y + lam • (x - y)) ≤ M := hM (mem_range_self _)
  have hlam_ge : (M - f y) / (f x - f y) + 1 ≤ lam := le_max_right _ _
  have h3 : M - f y < lam * (f x - f y) := by
    calc
      M - f y = ((M - f y) / (f x - f y)) * (f x - f y) := by field_simp [hδ.ne']
      _ < (((M - f y) / (f x - f y)) + 1) * (f x - f y) := by nlinarith
      _ ≤ lam * (f x - f y) := by gcongr
  linarith

/-- Any globally convex function `f : E → ℝ` with metric-bounded range is constant. -/
theorem ConvexOn.eq_const_of_isBounded {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hbdd : Bornology.IsBounded (Set.range f)) (x y : E) :
    f x = f y :=
  hf.eq_const_of_bddAbove hbdd.bddAbove x y

private lemma not_countable_Ioo_real {a b : ℝ} (hab : a < b) : ¬ Countable (Ioo a b) := by
  intro hcnt
  have : BaireSpace (Ioo a b) := isOpen_Ioo.baireSpace
  let U : Ioo a b → Set (Ioo a b) := fun y ↦ {y}ᶜ
  have hUd : ∀ y, Dense (U y) := fun y ↦ by
    rw [dense_iff_inter_open]
    intro W hWo ⟨z, hzW⟩
    by_cases hzy : z = y
    · subst hzy
      rcases Metric.isOpen_iff.mp hWo z hzW with ⟨ε, hε, hball⟩
      let δ : ℝ := min (ε / 2) (min ((z.val - a) / 2) ((b - z.val) / 2))
      have hδ : 0 < δ := lt_min (half_pos hε)
        (lt_min (half_pos (sub_pos.mpr z.property.1)) (half_pos (sub_pos.mpr z.property.2)))
      let w : Ioo a b := ⟨z.val + δ, ⟨by linarith [z.property.1], by
        have : δ ≤ (b - z.val) / 2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith [z.property.2]⟩⟩
      have hw_ball : w ∈ Metric.ball z ε := by
        change |w.val - z.val| < ε
        have h2 : δ ≤ ε / 2 := min_le_left _ _
        rw [add_sub_cancel_left, abs_of_pos hδ]; linarith
      exact ⟨w, hball hw_ball, fun h ↦ hδ.ne' (by simpa [w] using congr_arg Subtype.val h)⟩
    · exact ⟨z, hzW, hzy⟩
  have hdense_inter : Dense (⋂ y : Ioo a b, U y) :=
    dense_iInter_of_isOpen (fun _ ↦ isOpen_compl_singleton) hUd
  have hempty : (⋂ y : Ioo a b, U y) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx ↦ mem_compl_singleton_iff.mp (mem_iInter.mp hx x) rfl
  rw [hempty] at hdense_inter
  have hmem := hdense_inter ⟨(a + b) / 2, by linarith, by linarith⟩
  simp at hmem

private lemma exists_hasDerivAt_of_convexOn_Ioo {r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ (Ioo (-r) r) φ) :
    ∃ s₀ ∈ Ioo (-r / 2) (r / 2), ∃ α : ℝ, HasDerivAt φ α s₀ := by
  have hsub : Ioo (-r / 2) (r / 2) ⊆ interior (Ioo (-r) r) := by
    rw [isOpen_Ioo.interior_eq]; exact fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  by_cases hex : ∃ s₀ ∈ Ioo (-r / 2) (r / 2),
      derivWithin φ (Iio s₀) s₀ = derivWithin φ (Ioi s₀) s₀
  · rcases hex with ⟨s₀, hs₀, heq⟩
    have hs₀_int := hsub hs₀
    have hR := hφ.hasDerivWithinAt_rightDeriv_of_mem_interior hs₀_int
    have hL := hφ.hasDerivWithinAt_leftDeriv_of_mem_interior hs₀_int
    rw [heq] at hL
    have hunion := hR.Ici_of_Ioi.union hL.Iic_of_Iio
    rw [Ici_union_Iic, hasDerivWithinAt_univ] at hunion
    exact ⟨s₀, hs₀, _, hunion⟩
  · push Not at hex
    have hlt : ∀ s : Ioo (-r / 2) (r / 2),
        derivWithin φ (Iio s.val) s.val < derivWithin φ (Ioi s.val) s.val := fun s ↦
      lt_of_le_of_ne (hφ.leftDeriv_le_rightDeriv_of_mem_interior (hsub s.property))
        (hex s.val s.property)
    choose q hq using fun s : Ioo (-r / 2) (r / 2) ↦ exists_rat_btwn (hlt s)
    have hq_inj : Function.Injective q := by
      intro s₁ s₂ hq_eq
      by_contra hne
      have hord_of_lt : ∀ {a b : Ioo (-r / 2) (r / 2)},
          a.val < b.val → (q a : ℝ) < (q b : ℝ) := by
        intro a b hab
        have hm1 := hφ.rightDeriv_le_slope_of_mem_interior (hsub a.property)
          (interior_subset (hsub b.property)) hab
        have hm2 := hφ.slope_le_leftDeriv_of_mem_interior
          (interior_subset (hsub a.property)) (hsub b.property) hab
        exact (hq a).2.trans_le (hm1.trans (hm2.trans (hq b).1.le))
      rcases lt_or_gt_of_ne (fun h ↦ hne (Subtype.ext h)) with h12 | h21
      · exact (hord_of_lt h12).ne (congr_arg (Rat.cast : ℚ → ℝ) hq_eq)
      · exact (hord_of_lt h21).ne (congr_arg (Rat.cast : ℚ → ℝ) hq_eq.symm)
    exact False.elim (not_countable_Ioo_real (by linarith : -r / 2 < r / 2) hq_inj.countable)

private lemma convex_lip_one_side {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D V : Set E} {f : E → ℝ} {x₀ : E} (hf_conv : ConvexOn ℝ D f) (hV_bal : Balanced ℝ V)
    (hV0 : (0 : E) ∈ V) (hW : ∀ u ∈ V + V + V, x₀ + u ∈ D ∧ |f (x₀ + u) - f x₀| ≤ 1)
    {a b : E} {k t : ℝ} (hk : 1 ≤ k) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hta : t • a ∈ V + V) (htb : t • b ∈ V + V) (hkba : k • (b - a) ∈ V) :
    f (x₀ + t • a) - f (x₀ + t • b) ≤ (2 / k) * t := by
  let k' : ℝ := k / t
  have hk' : 1 ≤ k' := (one_le_div ht0).mpr (ht1.trans hk)
  have hk'_pos : 0 < k' + 1 := by linarith
  have hnk : -(k • (b - a)) ∈ V :=
    neg_one_smul ℝ (k • (b - a)) ▸ hV_bal (-1) (by simp) (smul_mem_smul_set hkba)
  rcases hW (t • a) (by simpa using add_mem_add hta hV0) with ⟨hD_ta, hb_ta⟩
  rcases hW (t • b) (by simpa using add_mem_add htb hV0) with ⟨hD_tb, _⟩
  rcases hW (t • a - k • (b - a)) (by rw [sub_eq_add_neg]; exact add_mem_add hta hnk)
    with ⟨hD_m, hb_m⟩
  have ha : 0 ≤ k' / (k' + 1) := div_nonneg (zero_le_one.trans hk') hk'_pos.le
  have hb : 0 ≤ 1 / (k' + 1) := div_nonneg zero_le_one hk'_pos.le
  have hab : k' / (k' + 1) + 1 / (k' + 1) = 1 := by field_simp [hk'_pos.ne']
  have hcomb : (k' / (k' + 1)) • (x₀ + t • b) +
      (1 / (k' + 1)) • (x₀ + (t • a - k • (b - a))) = x₀ + t • a := by
    have hc1 : k' / (k' + 1) * t - 1 / (k' + 1) * k = 0 := by
      simp only [k']; field_simp [hk'_pos.ne', ht0.ne']; ring
    have heq_b : t • b = t • a + t • (b - a) := by rw [smul_sub, add_sub_cancel]
    rw [heq_b, smul_add, smul_add, smul_add, smul_sub (1 / (k' + 1)),
      smul_smul, smul_smul, smul_smul, smul_smul]
    have h1 : (k' / (k' + 1)) • x₀ + (1 / (k' + 1)) • x₀ = x₀ := by rw [← add_smul, hab, one_smul]
    have h2 : (k' / (k' + 1) * t) • a + (1 / (k' + 1) * t) • a = t • a := by
      rw [← add_smul, ← add_mul, hab, one_mul]
    have h3 : (k' / (k' + 1) * t) • (b - a) - (1 / (k' + 1) * k) • (b - a) = 0 := by
      rw [← sub_smul, hc1, zero_smul]
    calc
      (k' / (k' + 1)) • x₀ + ((k' / (k' + 1) * t) • a + (k' / (k' + 1) * t) • (b - a)) +
          ((1 / (k' + 1)) • x₀ + ((1 / (k' + 1) * t) • a - (1 / (k' + 1) * k) • (b - a)))
          = ((k' / (k' + 1)) • x₀ + (1 / (k' + 1)) • x₀) +
              ((k' / (k' + 1) * t) • a + (1 / (k' + 1) * t) • a) +
              ((k' / (k' + 1) * t) • (b - a) - (1 / (k' + 1) * k) • (b - a)) := by abel
      _ = x₀ + t • a := by rw [h1, h2, h3, add_zero]
  have hc := hf_conv.2 hD_tb hD_m ha hb hab
  rw [hcomb] at hc; simp only [smul_eq_mul] at hc
  have hmul := mul_le_mul_of_nonneg_left hc hk'_pos.le
  have hsimp : (k' + 1) * (k' / (k' + 1) * f (x₀ + t • b) +
      1 / (k' + 1) * f (x₀ + (t • a - k • (b - a)))) =
      k' * f (x₀ + t • b) + f (x₀ + (t • a - k • (b - a))) := by field_simp [hk'_pos.ne']
  rw [hsimp] at hmul
  have hk'ineq : k' * (f (x₀ + t • a) - f (x₀ + t • b)) ≤ 2 := by
    linarith [(abs_le.mp hb_m).2, (abs_le.mp hb_ta).1]
  have hdiv := (le_div_iff₀' (zero_lt_one.trans_le hk')).mpr hk'ineq
  have h2k : 2 / k' = (2 / k) * t := by simp only [k']; field_simp [ht0.ne']
  linarith

private lemma line_convexOn {E : Type*} [AddCommGroup E] [Module ℝ E] {D : Set E} {S : Set ℝ}
    {f : E → ℝ} (hf_conv : ConvexOn ℝ D f) (hSc : Convex ℝ S) (x₀ w : E)
    (hSD : ∀ s ∈ S, x₀ + s • w ∈ D) : ConvexOn ℝ S (fun s ↦ f (x₀ + s • w)) :=
  ⟨hSc, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ by
    have hcomb : x₀ + (a * s₁ + b * s₂) • w = a • (x₀ + s₁ • w) + b • (x₀ + s₂ • w) := by
      rw [smul_add, smul_add, ← add_assoc, add_right_comm (a • x₀), ← add_smul, hab,
        one_smul, add_smul, smul_smul, smul_smul, add_assoc]
    simpa only [smul_eq_mul, hcomb] using hf_conv.2 (hSD s₁ hs₁) (hSD s₂ hs₂) ha hb hab⟩

/-- **Sharp's theorem** (Sharp 1990): every separable Baire real topological vector space `E`
(without assuming local convexity or Hausdorffness) is a weak Asplund space (`IsWeakAsplundTVS E`).
-/
theorem IsWeakAsplundTVS.of_separableSpace_baireSpace (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace.SeparableSpace E] [BaireSpace E] : IsWeakAsplundTVS E where
  exists_dense_isGδ_tvsGateauxDifferentiableAt D hDo hDne hDc f hf_cont hf_conv := by
    have : Nonempty E := hDne.nonempty
    obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq E
    let U : ℕ → ℕ → Set D := fun n m ↦
      {x : D | ∃ t : ℝ, 0 < t ∧ x.val + t • d n ∈ D ∧ x.val - t • d n ∈ D ∧
        (f (x.val + t • d n) + f (x.val - t • d n) - 2 * f x.val) / t < 1 / ((m : ℝ) + 1)}
    have hUo : ∀ n m, IsOpen (U n m) := fun n m ↦ by
      have heq : U n m = ⋃ t : {t : ℝ // 0 < t},
          {x : D | x.val + t.val • d n ∈ D ∧ x.val - t.val • d n ∈ D ∧
            (f (x.val + t.val • d n) + f (x.val - t.val • d n) - 2 * f x.val) / t.val <
              1 / ((m : ℝ) + 1)} := by
        ext x
        exact ⟨fun ⟨t, ht, h⟩ ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, h⟩,
          fun h ↦ let ⟨⟨t, ht⟩, hx⟩ := mem_iUnion.mp h; ⟨t, ht, hx⟩⟩
      rw [heq]
      refine isOpen_iUnion fun t ↦ ?_
      let S : Set D := {x : D | x.val + t.val • d n ∈ D ∧ x.val - t.val • d n ∈ D}
      have hSo : IsOpen S := (hDo.preimage (by fun_prop)).inter (hDo.preimage (by fun_prop))
      let g : S → ℝ := fun z ↦
        (f (z.val.val + t.val • d n) + f (z.val.val - t.val • d n) - 2 * f z.val.val) / t.val
      have hg_cont : Continuous g := by
        have hc1 := hf_cont.comp_continuous (by fun_prop) fun z : S ↦ z.property.1
        have hc2 := hf_cont.comp_continuous (by fun_prop) fun z : S ↦ z.property.2
        have hc0 := hf_cont.comp_continuous (by fun_prop) fun z : S ↦ z.val.property
        exact ((hc1.add hc2).sub (continuous_const.mul hc0)).div_const t.val
      have hset : {x : D | x.val + t.val • d n ∈ D ∧ x.val - t.val • d n ∈ D ∧
          (f (x.val + t.val • d n) + f (x.val - t.val • d n) - 2 * f x.val) / t.val <
            1 / ((m : ℝ) + 1)} =
          Subtype.val '' (g ⁻¹' Iio (1 / ((m : ℝ) + 1))) := Set.ext fun x ↦
        ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨x, h1, h2⟩, h3, rfl⟩, fun ⟨⟨_, h1, h2⟩, h3, rfl⟩ ↦ ⟨h1, h2, h3⟩⟩
      exact hset ▸ hSo.isOpenEmbedding_subtypeVal.isOpenMap _ (isOpen_Iio.preimage hg_cont)
    have hUd : ∀ n m, Dense (U n m) := fun n m ↦ by
      rw [dense_iff_inter_open]
      intro W hWo ⟨x₀, hx₀W⟩
      have hWE_open := hDo.isOpenEmbedding_subtypeVal.isOpenMap W hWo
      have h0_mem : (0 : ℝ) ∈ (fun s : ℝ ↦ x₀.val + s • d n) ⁻¹' (Subtype.val '' W) := by
        simpa using mem_image_of_mem Subtype.val hx₀W
      rcases Metric.isOpen_iff.mp (hWE_open.preimage (by fun_prop)) 0 h0_mem with ⟨r, hr, hr_sub⟩
      have hIoo_W : ∀ s ∈ Ioo (-r) r, x₀.val + s • d n ∈ Subtype.val '' W := fun s hs ↦
        hr_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hs)
      have hIoo_D : ∀ s ∈ Ioo (-r) r, x₀.val + s • d n ∈ D := fun s hs ↦
        let ⟨y, _, hy⟩ := hIoo_W s hs; hy ▸ y.property
      let φ : ℝ → ℝ := fun s ↦ f (x₀.val + s • d n)
      have hφ_conv := line_convexOn hf_conv (convex_Ioo (-r) r) x₀.val (d n) hIoo_D
      rcases exists_hasDerivAt_of_convexOn_Ioo hr hφ_conv with ⟨s₀, hs₀, α, hα⟩
      rcases hIoo_W s₀ ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩ with ⟨y₀, hy₀W, hy₀_eq⟩
      have hsum : Tendsto (fun t : ℝ ↦ (φ (s₀ + t) + φ (s₀ - t) - 2 * φ s₀) / t)
          (𝓝[>] 0) (𝓝 0) := by
        have hpos : Tendsto (fun t : ℝ ↦ (φ (s₀ + t) - φ s₀) / t) (𝓝[>] 0) (𝓝 α) :=
          hα.tendsto_slope_zero_right.congr fun t ↦ by simp [φ, div_eq_inv_mul]
        have hn0 : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
          simpa using continuous_neg.tendsto (0 : ℝ)
        have hneg_map : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (0 : ℝ)) (𝓝[<] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (hn0.mono_left nhdsWithin_le_nhds)
            (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦
              mem_Iio.mpr (neg_lt_zero.mpr ht))
        have hneg : Tendsto (fun t : ℝ ↦ (φ (s₀ - t) - φ s₀) / t) (𝓝[>] 0) (𝓝 (-α)) :=
          ((hα.tendsto_slope_zero_left.comp hneg_map).neg).congr fun t ↦ by
            simp only [Function.comp_apply, φ, smul_eq_mul, sub_eq_add_neg]; ring
        simpa [add_neg_cancel] using (hpos.add hneg).congr fun _ ↦ by ring
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
          (φ (s₀ + t) + φ (s₀ - t) - 2 * φ s₀) / t < 1 / ((m : ℝ) + 1) ∧ t < r / 2 :=
        (hsum.eventually (gt_mem_nhds (by positivity))).and
          (nhdsWithin_le_nhds (eventually_lt_nhds (half_pos hr)))
      obtain ⟨t, ⟨ht_lt, ht_r2⟩, ht_mem⟩ := (hev.and self_mem_nhdsWithin).exists
      have ht_pos : 0 < t := mem_Ioi.mp ht_mem
      have hp_eq : y₀.val + t • d n = x₀.val + (s₀ + t) • d n := by
        rw [hy₀_eq, add_assoc, ← add_smul]
      have hm_eq : y₀.val - t • d n = x₀.val + (s₀ - t) • d n := by
        rw [hy₀_eq, sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul, ← sub_eq_add_neg]
      have hp_D : y₀.val + t • d n ∈ D :=
        hp_eq ▸ hIoo_D (s₀ + t) ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
      have hm_D : y₀.val - t • d n ∈ D :=
        hm_eq ▸ hIoo_D (s₀ - t) ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
      exact ⟨y₀, mem_inter hy₀W
        ⟨t, ht_pos, hp_D, hm_D, by rw [hp_eq, hm_eq, hy₀_eq]; exact ht_lt⟩⟩
    have : BaireSpace D := hDo.baireSpace
    let G : Set D := ⋂ p : ℕ × ℕ, U p.1 p.2
    refine ⟨G, IsGδ.iInter_of_isOpen (fun p ↦ hUo p.1 p.2),
      dense_iInter_of_isOpen (fun p ↦ hUo p.1 p.2) (fun p ↦ hUd p.1 p.2), fun x hxG ↦ ?_⟩
    let x₀ : E := x.val
    have hx₀D : x₀ ∈ D := x.property
    let W₀ : Set E := {u : E | x₀ + u ∈ D ∧ |f (x₀ + u) - f x₀| ≤ 1}
    have hW₀ : W₀ ∈ 𝓝 (0 : E) := by
      have h1 : {y : E | y ∈ D ∧ |f y - f x₀| ≤ 1} ∈ 𝓝 x₀ :=
        Filter.inter_mem (hDo.mem_nhds hx₀D)
          ((hf_cont.continuousAt (hDo.mem_nhds hx₀D)).eventually
            (closedBall_mem_nhds (f x₀) zero_lt_one))
      exact (show ContinuousAt (fun u : E ↦ x₀ + u) 0 by fun_prop).preimage_mem_nhds
        (by simpa using h1)
    have hnhds3 : (fun q : E × E × E ↦ q.1 + q.2.1 + q.2.2) ⁻¹' W₀ ∈ 𝓝 (0, 0, 0) :=
      (show Continuous fun q : E × E × E ↦ q.1 + q.2.1 + q.2.2 by fun_prop).continuousAt
        |>.preimage_mem_nhds (by simpa [W₀, hx₀D] using hW₀)
    rw [nhds_prod_eq, nhds_prod_eq] at hnhds3
    rcases Filter.mem_prod_iff.mp hnhds3 with ⟨A₁, hA₁, B₁, hB₁, hAB⟩
    rcases Filter.mem_prod_iff.mp hB₁ with ⟨A₂, hA₂, A₃, hA₃, hA₂₃⟩
    rcases (nhds_basis_balanced ℝ E).mem_iff.mp (Filter.inter_mem hA₁ (Filter.inter_mem hA₂ hA₃))
      with ⟨V, ⟨hV_nhds, hV_bal⟩, hV_sub⟩
    have hV0 : (0 : E) ∈ V := mem_of_mem_nhds hV_nhds
    have hV_neg : ∀ {u : E}, u ∈ V → -u ∈ V := fun {u} hu ↦
      neg_one_smul ℝ u ▸ hV_bal (-1) (by simp) (smul_mem_smul_set hu)
    have hVVV : ∀ u ∈ V + V + V, x₀ + u ∈ D ∧ |f (x₀ + u) - f x₀| ≤ 1 := by
      rintro _ ⟨_, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, u₃, hu₃, rfl⟩
      have h123 := fun {w : E} (hw : w ∈ V) ↦ (hV_sub hw : w ∈ A₁ ∩ (A₂ ∩ A₃))
      exact mem_preimage.mp (hAB (mk_mem_prod (h123 hu₁).1
        (hA₂₃ (mk_mem_prod (h123 hu₂).2.1 (h123 hu₃).2.2))))
    let ψ : E → ℝ → ℝ := fun v s ↦ f (x₀ + s • v)
    let S_dom : E → Set ℝ := fun v ↦ {s : ℝ | x₀ + s • v ∈ D}
    have h0_int : ∀ v, (0 : ℝ) ∈ interior (S_dom v) := fun v ↦ by
      change (0 : ℝ) ∈ interior ((fun s : ℝ ↦ x₀ + s • v) ⁻¹' D)
      rw [(hDo.preimage (by fun_prop : Continuous fun s : ℝ ↦ x₀ + s • v)).interior_eq]
      simpa using hx₀D
    have hψ_conv : ∀ v, ConvexOn ℝ (S_dom v) (ψ v) := fun v ↦ by
      have hSc : Convex ℝ (S_dom v) := fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ by
        have hcomb : x₀ + (a • s₁ + b • s₂) • v = a • (x₀ + s₁ • v) + b • (x₀ + s₂ • v) := by
          simp only [smul_eq_mul]
          rw [smul_add, smul_add, ← add_assoc, add_right_comm (a • x₀), ← add_smul, hab,
            one_smul, add_smul, smul_smul, smul_smul, add_assoc]
        exact mem_ofPred.mpr (hcomb.symm ▸ hDc (mem_ofPred.mp hs₁) (mem_ofPred.mp hs₂) ha hb hab)
      exact line_convexOn hf_conv hSc x₀ v fun _ hs ↦ mem_ofPred.mp hs
    let R : E → ℝ := fun v ↦ derivWithin (ψ v) (Ioi 0) 0
    have hR_right : ∀ v, HasDerivWithinAt (ψ v) (R v) (Ioi 0) 0 :=
      fun v ↦ (hψ_conv v).hasDerivWithinAt_rightDeriv_of_mem_interior (h0_int v)
    have hR_tendsto : ∀ v, Tendsto (fun t : ℝ ↦ (f (x₀ + t • v) - f x₀) / t)
        (𝓝[>] 0) (𝓝 (R v)) := fun v ↦
      ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (hR_right v)).congr
        fun t ↦ by simp [ψ, slope_def_field]
    have hsum_tendsto : ∀ v, Tendsto (fun t : ℝ ↦ (f (x₀ + t • v) + f (x₀ - t • v) - 2 * f x₀) / t)
        (𝓝[>] 0) (𝓝 (R v + R (-v))) := fun v ↦ by
      have h2 : Tendsto (fun t : ℝ ↦ (f (x₀ - t • v) - f x₀) / t) (𝓝[>] 0) (𝓝 (R (-v))) := by
        simpa [sub_eq_add_neg, smul_neg] using hR_tendsto (-v)
      exact ((hR_tendsto v).add h2).congr fun _ ↦ by ring
    have hR_odd : ∀ v : E, R v + R (-v) = 0 := fun v ↦ by
      have hle_zero : R v + R (-v) ≤ 0 := by
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        rw [zero_add]
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
        let k : ℝ := max 1 (16 / ε)
        have hk1 : 1 ≤ k := le_max_left _ _
        have hk_pos : 0 < k := zero_lt_one.trans_le hk1
        have h4k : 4 / k ≤ ε / 4 := by
          rw [div_le_iff₀ hk_pos]
          exact (by field_simp [hε.ne']; norm_num : (4 : ℝ) ≤ (ε / 4) * (16 / ε)).trans
            (mul_le_mul_of_nonneg_left (le_max_right 1 (16 / ε)) (by positivity))
        rcases Metric.mem_nhds_iff.mp
          ((show ContinuousAt (fun t : ℝ ↦ t • v) 0 by fun_prop).preimage_mem_nhds
            (by simpa using hV_nhds)) with ⟨δ₀, hδ₀_pos, hδ₀_V⟩
        let δ₁ : ℝ := min 1 (δ₀ / 2)
        have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (half_pos hδ₀_pos)
        have hmem_v : {u : E | k • (u - v) ∈ V} ∈ 𝓝 v :=
          (show ContinuousAt (fun u : E ↦ k • (u - v)) v by fun_prop).preimage_mem_nhds
            (by simpa using hV_nhds)
        obtain ⟨n, hn_int⟩ :=
          hd_dense.exists_mem_open isOpen_interior ⟨v, mem_interior_iff_mem_nhds.mpr hmem_v⟩
        have hd_mem : d n ∈ {u : E | k • (u - v) ∈ V} := interior_subset hn_int
        have hnV : k • (d n - v) ∈ V := mem_ofPred.mp hd_mem
        have hev_lim := (hsum_tendsto v).eventually
          (Ioo_mem_nhds (by linarith : R v + R (-v) - ε / 8 < R v + R (-v))
            (by linarith : R v + R (-v) < R v + R (-v) + ε / 8))
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_lim
        rcases hev_lim with ⟨δ₂, hδ₂_pos, hδ₂_spec⟩
        rcases mem_iInter.mp hxG (n, m) with ⟨t₀, ht₀_pos, hD_p, hD_m, ht₀_lt⟩
        change (f (x₀ + t₀ • d n) + f (x₀ - t₀ • d n) - 2 * f x₀) / t₀ <
          1 / ((m : ℝ) + 1) at ht₀_lt
        let t : ℝ := min t₀ (min δ₁ (δ₂ / 2))
        have ht_pos : 0 < t := lt_min ht₀_pos (lt_min hδ₁_pos (half_pos hδ₂_pos))
        have ht_le_t₀ : t ≤ t₀ := min_le_left _ _
        have ht_le_δ₁ : t ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
        have ht_le_one : t ≤ 1 := ht_le_δ₁.trans (min_le_left _ _)
        have ht_lt_δ₂ : t < δ₂ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
          (half_lt_self hδ₂_pos)
        have hsym_dn : (f (x₀ + t • d n) + f (x₀ - t • d n) - 2 * f x₀) / t ≤
            (f (x₀ + t₀ • d n) + f (x₀ - t₀ • d n) - 2 * f x₀) / t₀ := by
          have ha : 0 ≤ t / t₀ := div_nonneg ht_pos.le ht₀_pos.le
          have hb : 0 ≤ 1 - t / t₀ := sub_nonneg.mpr ((div_le_one ht₀_pos).mpr ht_le_t₀)
          have hab : t / t₀ + (1 - t / t₀) = 1 := add_sub_cancel _ _
          have hx_sum : (t / t₀) • x₀ + (1 - t / t₀) • x₀ = x₀ := by rw [← add_smul, hab, one_smul]
          have hc1 := hf_conv.2 hD_p hx₀D ha hb hab
          have hc2 := hf_conv.2 hD_m hx₀D ha hb hab
          have hcomb1 : (t / t₀) • (x₀ + t₀ • d n) + (1 - t / t₀) • x₀ = x₀ + t • d n := by
            rw [smul_add, smul_smul, div_mul_cancel₀ _ ht₀_pos.ne',
              add_right_comm ((t / t₀) • x₀), hx_sum]
          have hcomb2 : (t / t₀) • (x₀ - t₀ • d n) + (1 - t / t₀) • x₀ = x₀ - t • d n := by
            rw [sub_eq_add_neg, smul_add, smul_neg, smul_smul, div_mul_cancel₀ _ ht₀_pos.ne',
              add_right_comm ((t / t₀) • x₀), hx_sum, ← sub_eq_add_neg]
          rw [hcomb1] at hc1; rw [hcomb2] at hc2; simp only [smul_eq_mul] at hc1 hc2
          rw [div_le_iff₀ ht_pos]
          have hrew : (t / t₀ * f (x₀ + t₀ • d n) + (1 - t / t₀) * f x₀) +
              (t / t₀ * f (x₀ - t₀ • d n) + (1 - t / t₀) * f x₀) - 2 * f x₀ =
              (f (x₀ + t₀ • d n) + f (x₀ - t₀ • d n) - 2 * f x₀) / t₀ * t := by
            field_simp [ht₀_pos.ne']; ring
          linarith
        have htv : t • v ∈ V := mem_preimage.mp <| hδ₀_V (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
          exact (ht_le_δ₁.trans (min_le_right _ _)).trans_lt (half_lt_self hδ₀_pos))
        have htz : t • (d n - v) ∈ V := by
          have htk : ‖t / k‖ ≤ 1 := by
            rw [Real.norm_eq_abs, abs_of_pos (div_pos ht_pos hk_pos), div_le_one hk_pos]
            exact ht_le_one.trans hk1
          have : (t / k) • (k • (d n - v)) = t • (d n - v) := by
            rw [smul_smul, div_mul_cancel₀ _ hk_pos.ne']
          exact this ▸ hV_bal (t / k) htk (smul_mem_smul_set hnV)
        have htdn_VV : t • d n ∈ V + V := by
          have : t • v + t • (d n - v) = t • d n := by rw [← smul_add, add_sub_cancel]
          exact this ▸ add_mem_add htv htz
        have htndn_VV : t • (-d n) ∈ V + V := by
          have heq : -(t • v) + -(t • (d n - v)) = t • (-d n) := by
            rw [← neg_add, ← smul_add, add_sub_cancel, smul_neg]
          exact heq ▸ add_mem_add (hV_neg htv) (hV_neg htz)
        have hkn : k • (-d n - -v) ∈ V := by
          have heq : -(k • (d n - v)) = k • (-d n - -v) := by rw [← smul_neg]; congr 1; abel
          exact heq ▸ hV_neg hnV
        have hlip1 := convex_lip_one_side hf_conv hV_bal hV0 hVVV hk1 ht_pos ht_le_one
          (by simpa using add_mem_add htv hV0) htdn_VV hnV
        have hlip2 := convex_lip_one_side hf_conv hV_bal hV0 hVVV hk1 ht_pos ht_le_one
          (by simpa [smul_neg] using add_mem_add (hV_neg htv) hV0) htndn_VV hkn
        simp only [smul_neg, ← sub_eq_add_neg] at hlip2
        have hquot_v : (f (x₀ + t • v) + f (x₀ - t • v) - 2 * f x₀) / t ≤
            (f (x₀ + t • d n) + f (x₀ - t • d n) - 2 * f x₀) / t + 4 / k := by
          rw [div_le_iff₀ ht_pos]
          have hrew : ((f (x₀ + t • d n) + f (x₀ - t • d n) - 2 * f x₀) / t + 4 / k) * t =
              (f (x₀ + t • d n) + f (x₀ - t • d n) - 2 * f x₀) + (2 / k * t + 2 / k * t) := by
            field_simp [ht_pos.ne']; ring
          linarith
        have hnear := (hδ₂_spec (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_lt_δ₂)
          ht_pos).1
        linarith
      have hge_zero : 0 ≤ R v + R (-v) := by
        have hev_p : ∀ᶠ t : ℝ in 𝓝[>] 0, x₀ + t • v ∈ D :=
          Filter.eventually_of_mem (nhdsWithin_le_nhds
            ((show ContinuousAt (fun t : ℝ ↦ x₀ + t • v) 0 by fun_prop).preimage_mem_nhds
              (by simpa using hDo.mem_nhds hx₀D))) fun _ ht ↦ mem_preimage.mp ht
        have hev_m : ∀ᶠ t : ℝ in 𝓝[>] 0, x₀ - t • v ∈ D :=
          Filter.eventually_of_mem (nhdsWithin_le_nhds
            ((show ContinuousAt (fun t : ℝ ↦ x₀ - t • v) 0 by fun_prop).preimage_mem_nhds
              (by simpa using hDo.mem_nhds hx₀D))) fun _ ht ↦ mem_preimage.mp ht
        refine ge_of_tendsto (hsum_tendsto v) ?_
        filter_upwards [self_mem_nhdsWithin, hev_p, hev_m] with t (ht : 0 < t) hpD hmD
        have hmid := hf_conv.2 hpD hmD (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have hcomb : (1 / 2 : ℝ) • (x₀ + t • v) + (1 / 2 : ℝ) • (x₀ - t • v) = x₀ := by
          rw [sub_eq_add_neg, smul_add, smul_add, smul_neg]
          have hx1 : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x₀ = x₀ := by rw [← add_smul]; norm_num
          calc
            (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • t • v + ((1 / 2 : ℝ) • x₀ + -((1 / 2 : ℝ) • t • v))
                = (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x₀ := by abel
            _ = x₀ := hx1
        rw [hcomb] at hmid; simp only [smul_eq_mul] at hmid
        exact div_nonneg (by linarith) ht.le
      exact le_antisymm hle_zero hge_zero
    have hR_neg : ∀ v : E, R (-v) = -R v := fun v ↦ by linarith [hR_odd v]
    have hψ_deriv : ∀ v : E, HasDerivAt (ψ v) (R v) 0 := fun v ↦ by
      rw [hasDerivAt_iff_tendsto_slope_left_right]
      refine ⟨?_, (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (hR_right v)⟩
      have hneg_lt : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] (0 : ℝ)) (𝓝[>] 0) := by
        have hn0 : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
          simpa using continuous_neg.tendsto (0 : ℝ)
        exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hn0.mono_left nhdsWithin_le_nhds)
          (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : t < 0) ↦
            mem_Ioi.mpr (neg_pos.mpr ht))
      have hleft : Tendsto (slope (ψ v) 0) (𝓝[<] 0) (𝓝 (-R (-v))) :=
        (((hR_tendsto (-v)).comp hneg_lt).neg).congr fun t ↦ by
          simp only [Function.comp_apply, slope_def_field, ψ, neg_smul, smul_neg,
            neg_neg, zero_smul, add_zero]; ring
      rwa [hR_neg v, neg_neg] at hleft
    have hR_smul_nonneg : ∀ (c : ℝ) (v : E), 0 ≤ c → R (c • v) = c * R v := fun c v hc ↦ by
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · have h0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
        have h0' : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 (R 0)) :=
          (hR_tendsto 0).congr fun t ↦ by simp
        simp [tendsto_nhds_unique h0' h0]
      · have hc0 : Tendsto (fun t : ℝ ↦ c * t) (𝓝 0) (𝓝 0) := by
          simpa using (continuous_id.const_mul c).tendsto (0 : ℝ)
        have hcmap : Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (hc0.mono_left nhdsWithin_le_nhds)
            (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦
              mem_Ioi.mpr (mul_pos hc_pos ht))
        have hlim : Tendsto (fun t : ℝ ↦ (f (x₀ + t • (c • v)) - f x₀) / t)
            (𝓝[>] 0) (𝓝 (c * R v)) :=
          (((hR_tendsto v).comp hcmap).const_mul c).congr fun t ↦ by
            simp only [Function.comp_apply, smul_smul, mul_comm t c]
            field_simp [hc_pos.ne']
        exact tendsto_nhds_unique (hR_tendsto (c • v)) hlim
    have hR_smul : ∀ (c : ℝ) (v : E), R (c • v) = c * R v := fun c v ↦ by
      rcases le_or_gt 0 c with hc | hc
      · exact hR_smul_nonneg c v hc
      · have h1 := hR_smul_nonneg (-c) (-v) (by linarith)
        rw [neg_smul_neg, hR_neg] at h1; linarith
    have hR_subadd : ∀ u v : E, R (u + v) ≤ R u + R v := fun u v ↦ by
      have h2_tendsto : ∀ w, Tendsto (fun t : ℝ ↦ (f (x₀ + (2 * t) • w) - f x₀) / (2 * t))
          (𝓝[>] 0) (𝓝 (R w)) := fun w ↦ by
        have hm2 : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝 0) (𝓝 0) := by
          simpa using (continuous_id.const_mul (2 : ℝ)).tendsto (0 : ℝ)
        have hmap : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (hm2.mono_left nhdsWithin_le_nhds)
            (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦
              mem_Ioi.mpr (by linarith))
        exact (hR_tendsto w).comp hmap
      have hev_D : ∀ w, ∀ᶠ t : ℝ in 𝓝[>] 0, x₀ + (2 * t) • w ∈ D := fun w ↦
        Filter.eventually_of_mem
          (nhdsWithin_le_nhds ((show ContinuousAt (fun t : ℝ ↦ x₀ + (2 * t) • w) 0 by fun_prop)
            |>.preimage_mem_nhds (by simpa using hDo.mem_nhds hx₀D)))
          fun _ ht ↦ mem_preimage.mp ht
      refine le_of_tendsto_of_tendsto (hR_tendsto (u + v)) ((h2_tendsto u).add (h2_tendsto v)) ?_
      filter_upwards [self_mem_nhdsWithin, hev_D u, hev_D v] with t (ht : 0 < t) huD hvD
      have hmid := hf_conv.2 huD hvD (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hcomb : (1 / 2 : ℝ) • (x₀ + (2 * t) • u) + (1 / 2 : ℝ) • (x₀ + (2 * t) • v) =
          x₀ + t • (u + v) := by
        have hx1 : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x₀ = x₀ := by rw [← add_smul]; norm_num
        have hc2 : (1 / 2 : ℝ) * (2 * t) = t := by ring
        calc
          (1 / 2 : ℝ) • (x₀ + (2 * t) • u) + (1 / 2 : ℝ) • (x₀ + (2 * t) • v)
              = ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x₀) +
                  (((1 / 2 : ℝ) * (2 * t)) • u + ((1 / 2 : ℝ) * (2 * t)) • v) := by
                rw [smul_add, smul_add, smul_smul, smul_smul]; abel
          _ = x₀ + t • (u + v) := by rw [hx1, hc2, smul_add]
      rw [hcomb] at hmid; simp only [smul_eq_mul] at hmid
      rw [div_le_iff₀ ht]
      have hrew : ((f (x₀ + (2 * t) • u) - f x₀) / (2 * t) +
          (f (x₀ + (2 * t) • v) - f x₀) / (2 * t)) * t =
          (1 / 2) * f (x₀ + (2 * t) • u) + (1 / 2) * f (x₀ + (2 * t) • v) - f x₀ := by
        field_simp [ht.ne']; ring
      linarith
    have hR_add : ∀ u v : E, R (u + v) = R u + R v := fun u v ↦ le_antisymm (hR_subadd u v) (by
      have h1 := hR_subadd (-u) (-v)
      have hneg_uv : -u + -v = -(u + v) := by abel
      rw [hneg_uv, hR_neg, hR_neg, hR_neg] at h1; linarith)
    let R_lin : E →ₗ[ℝ] ℝ :=
      { toFun := R, map_add' := hR_add, map_smul' c v := by simp [hR_smul c v] }
    have hR_bound : ∀ v ∈ V, |R v| ≤ 1 := fun v hvV ↦ by
      have hv_bound : ∀ w ∈ V, R w ≤ 1 := fun w hwV ↦ by
        rcases hVVV w (by simpa using add_mem_add (add_mem_add hwV hV0) hV0) with ⟨hwD, hfw⟩
        have hle := (hψ_conv w).le_slope_of_hasDerivAt (mem_ofPred.mpr (by simpa using hx₀D))
          (mem_ofPred.mpr (by simpa using hwD)) zero_lt_one (hψ_deriv w)
        have hsl : slope (ψ w) 0 1 = f (x₀ + w) - f x₀ := by simp [slope_def_field, ψ]
        linarith [(abs_le.mp hfw).2]
      exact abs_le.mpr ⟨by linarith [hv_bound (-v) (hV_neg hvV), hR_neg v], hv_bound v hvV⟩
    have hR_cont : Continuous R_lin := by
      refine continuous_of_continuousAt_zero R_lin ?_
      rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(set_smul_mem_nhds_zero_iff (half_pos hε).ne').mpr hV_nhds] with w hw
      rcases hw with ⟨v, hv, rfl⟩
      rw [Real.dist_eq, sub_zero]
      change |R ((ε / 2) • v)| < ε
      rw [hR_smul, abs_mul, abs_of_pos (half_pos hε)]
      linarith [mul_le_mul_of_nonneg_left (hR_bound v hv) (half_pos hε).le]
    exact ⟨⟨R_lin, hR_cont⟩, fun v ↦ hψ_deriv v⟩

/-- `ℝ` is a weak Asplund space by Sharp's theorem. -/
instance Real.instIsWeakAsplundTVS : IsWeakAsplundTVS ℝ :=
  IsWeakAsplundTVS.of_separableSpace_baireSpace ℝ
/-- `ℝ` is an Asplund space (`IsAsplundTVS ℝ`). -/
instance Real.instIsAsplundTVS : IsAsplundTVS ℝ where
  exists_dense_isGδ_bornDifferentiableAt _ hDo hDne hDc _ hf_cont hf_conv := by
    rcases IsWeakAsplundTVS.exists_dense_isGδ_tvsGateauxDifferentiableAt hDo hDne hDc
      hf_cont hf_conv with ⟨G, hGδ, hGdense, hG⟩
    exact ⟨G, hGδ, hGdense, fun x hx ↦
      tvsGateauxDifferentiableAt_real_dom_iff_bornDifferentiableAt.mp (hG x hx)⟩

private lemma not_differentiableAt_abs_zero_real : ¬ DifferentiableAt ℝ (fun x : ℝ ↦ |x|) 0 := by
  intro h
  have hd := h.hasDerivAt
  have hpos : HasDerivWithinAt (fun x : ℝ ↦ |x|) 1 (Ioi 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun _ hx ↦ abs_of_pos (mem_Ioi.mp hx)) abs_zero
  have hneg : HasDerivWithinAt (fun x : ℝ ↦ |x|) (-1) (Iio 0) 0 :=
    (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt.congr (fun _ hx ↦ abs_of_neg (mem_Iio.mp hx))
      (by simp)
  linarith [hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0) |>.symm.trans
    (hpos.derivWithin (uniqueDiffWithinAt_Ioi 0)),
    hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0) |>.symm.trans
    (hneg.derivWithin (uniqueDiffWithinAt_Iio 0))]

/-- The continuous convex function `x ↦ |x|` on `ℝ` is not TVS Gâteaux differentiable at `0`. -/
theorem not_tvsGateauxDifferentiableAt_abs_zero :
    ¬ TVSGateauxDifferentiableAt ℝ (fun x : ℝ ↦ |x|) 0 :=
  mt tvsGateauxDifferentiableAt_real_dom_iff_differentiableAt.mp not_differentiableAt_abs_zero_real
/-- The continuous convex function `x ↦ |x|` on `ℝ` is not bornologically Fréchet differentiable at
`0`. -/
theorem not_bornDifferentiableAt_abs_zero :
    ¬ BornDifferentiableAt ℝ (fun x : ℝ ↦ |x|) 0 :=
  mt bornDifferentiableAt_iff_differentiableAt.mp not_differentiableAt_abs_zero_real

end LiouvilleAndSharp
