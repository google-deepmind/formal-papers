/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.KreinRutman.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.PiecewisePath

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Segment
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.AddCircle

/-!
# Conal Manifolds, Cone Fields, Conal Curves, and Conal Orders

This module develops the differential-geometric foundations of conal manifolds, cone fields,
semicontinuity, conal and strictly conal curves, the induced conal and strict conal orders,
openness of the strict conal order, global orderability, and quasi-closedness.

## Main declarations

* Cones: `IsClosedConvexPointedCone`, `IsClosedConvexPointedSolidCone`, and bridges
  `isClosedConvexPointedCone_iff_isProperConvexCone`,
  `isClosedConvexPointedSolidCone_iff_isSolidCone` to `PaperLib.Analysis.Normed.KreinRutman`.
* Cone fields & sections: `Manifold.ConeField`, `IsPointedSolid`, `IsUpperSemicontinuous`,
  `IsLowerSemicontinuous`, `IsContinuous`, `IsSmoothSection`, `IsNowhereVanishingSection`,
  `IsStrictSection`.
* Conal curves & orders: `Manifold.IsConalCurveOn`, `Manifold.IsStrictlyConalCurveOn`,
  `Manifold.ConalLe`, `Manifold.ConalLt`, `Manifold.ConalSLe`, `exists_conalSLe_mem_nhds_right`,
  `exists_conalSLe_mem_nhds_left`, `isOpen_conalSLe`, `exists_nhds_conalSLe_of_conalSLe`,
  `IsGloballyOrderable`, `IsLocallyOrderConvex`, `IsClosedConalOrder`, `IsQuasiClosedConalOrder`.
* Witnesses: `Manifold.nonnegOrthantConeField` (positive) and `Manifold.nonnegHalfSpaceConeField`,
  `Manifold.circleForwardConeField` (negative).
-/

@[expose] public section

open Bundle Filter Metric Set Topology
open scoped ContDiff Manifold Pointwise Topology

/-! ### Part 1: Topological closed convex pointed solid cones -/

section TopologicalCones

variable {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]

/-- A subset `K` of a real topological vector space `F` is a *closed convex pointed cone* if it is
closed, convex over `ℝ`, contains `0`, is positively homogeneous, and is pointed. -/
def IsClosedConvexPointedCone (K : Set F) : Prop :=
  IsClosed K ∧ Convex ℝ K ∧ (0 : F) ∈ K ∧ (∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) ∧
    (∀ x ∈ K, -x ∈ K → x = 0)

@[simp, grind =] theorem isClosedConvexPointedCone_iff {K : Set F} :
    IsClosedConvexPointedCone K ↔
      IsClosed K ∧ Convex ℝ K ∧ (0 : F) ∈ K ∧ (∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) ∧
        (∀ x ∈ K, -x ∈ K → x = 0) := Iff.rfl

namespace IsClosedConvexPointedCone

theorem isClosed {K : Set F} (hK : IsClosedConvexPointedCone K) : IsClosed K := hK.1
theorem convex {K : Set F} (hK : IsClosedConvexPointedCone K) : Convex ℝ K := hK.2.1
theorem zero_mem {K : Set F} (hK : IsClosedConvexPointedCone K) : (0 : F) ∈ K := hK.2.2.1
theorem smul_mem {K : Set F} (hK : IsClosedConvexPointedCone K) {c : ℝ} (hc : 0 ≤ c) {x : F}
    (hx : x ∈ K) : c • x ∈ K := hK.2.2.2.1 c hc x hx
theorem eq_zero_of_neg_mem {K : Set F} (hK : IsClosedConvexPointedCone K) {x : F} (hx : x ∈ K)
    (hnx : -x ∈ K) : x = 0 := hK.2.2.2.2 x hx hnx

/-- Addition preserves a closed convex pointed cone. -/
theorem add_mem {K : Set F} (hK : IsClosedConvexPointedCone K) {x y : F} (hx : x ∈ K)
    (hy : y ∈ K) : x + y ∈ K := by
  have hscale := hK.smul_mem (by norm_num : (0 : ℝ) ≤ 2)
    (hK.convex hx hy (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num))
  rwa [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, one_smul] at hscale

/-- Pointedness identity `K ∩ (-K) = {0}` for a closed convex pointed cone. -/
theorem inter_neg_eq_singleton_zero {K : Set F} (hK : IsClosedConvexPointedCone K) :
    K ∩ -K = {(0 : F)} := by
  ext x; simp only [mem_inter_iff, Set.mem_neg, mem_singleton_iff]
  exact ⟨fun ⟨hx, hnx⟩ ↦ hK.eq_zero_of_neg_mem hx hnx,
    by rintro rfl; exact ⟨hK.zero_mem, by rw [neg_zero]; exact hK.zero_mem⟩⟩

/-- In a nontrivial real topological vector space, `0 ∉ interior K` for a closed convex pointed
cone `K`. -/
theorem zero_notMem_interior [ContinuousSMul ℝ F] [Nontrivial F] {K : Set F}
    (hK : IsClosedConvexPointedCone K) : (0 : F) ∉ interior K := by
  intro h0; obtain ⟨w, hw0⟩ := exists_ne (0 : F)
  have htend : Tendsto (fun t : ℝ ↦ t • w) (𝓝 (0 : ℝ)) (𝓝 (0 : F)) := by
    simpa using (Continuous.tendsto (by fun_prop) 0 : Tendsto (fun t : ℝ ↦ t • w) (𝓝 0) (𝓝 _))
  have htend_neg : Tendsto (fun t : ℝ ↦ (-t) • w) (𝓝 (0 : ℝ)) (𝓝 (0 : F)) := by
    simpa using (Continuous.tendsto (by fun_prop) 0 : Tendsto (fun t : ℝ ↦ (-t) • w) (𝓝 0) (𝓝 _))
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t • w ∈ interior K :=
    nhdsWithin_le_nhds (htend (isOpen_interior.mem_nhds h0))
  have hmem_neg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (-t) • w ∈ interior K :=
    nhdsWithin_le_nhds (htend_neg (isOpen_interior.mem_nhds h0))
  have hself : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨t, ht0, hpos, hneg⟩ := (hself.and (hmem.and hmem_neg)).exists
  exact hw0 ((smul_eq_zero.mp (hK.eq_zero_of_neg_mem (interior_subset hpos)
    (by simpa [neg_smul] using interior_subset hneg))).resolve_left ht0.ne')

end IsClosedConvexPointedCone

/-- A subset `K` of a real topological vector space `F` is a *closed convex pointed solid cone* if
it is a closed convex pointed cone with nonempty interior. -/
def IsClosedConvexPointedSolidCone (K : Set F) : Prop :=
  IsClosedConvexPointedCone K ∧ (interior K).Nonempty
@[simp, grind =] theorem isClosedConvexPointedSolidCone_iff {K : Set F} :
    IsClosedConvexPointedSolidCone K ↔
      IsClosedConvexPointedCone K ∧ (interior K).Nonempty := Iff.rfl

namespace IsClosedConvexPointedSolidCone

theorem isClosedConvexPointedCone {K : Set F} (hK : IsClosedConvexPointedSolidCone K) :
    IsClosedConvexPointedCone K := hK.1
theorem nonempty_interior {K : Set F} (hK : IsClosedConvexPointedSolidCone K) :
    (interior K).Nonempty := hK.2

/-- Positive scalar multiplication preserves the interior of a closed convex pointed solid cone. -/
theorem smul_mem_interior [ContinuousSMul ℝ F] {K : Set F}
    (hK : IsClosedConvexPointedSolidCone K) {c : ℝ} (hc : 0 < c) {u : F}
    (hu : u ∈ interior K) : c • u ∈ interior K := by
  refine mem_interior.mpr ⟨(fun y : F ↦ c⁻¹ • y) ⁻¹' interior K, fun y hy ↦ ?_,
    isOpen_interior.preimage (continuous_const.smul continuous_id),
    by simpa [inv_smul_smul₀ hc.ne'] using hu⟩
  simpa [smul_inv_smul₀ hc.ne'] using hK.1.smul_mem hc.le (interior_subset hy)

/-- Adding an element of `K` to an interior point of `K` stays in `interior K`. -/
theorem add_mem_interior [IsTopologicalAddGroup F] {K : Set F}
    (hK : IsClosedConvexPointedSolidCone K) {x u : F} (hx : x ∈ K) (hu : u ∈ interior K) :
    x + u ∈ interior K := by
  refine mem_interior.mpr ⟨(fun y : F ↦ y - x) ⁻¹' interior K, fun y hy ↦ ?_,
    isOpen_interior.preimage (continuous_id.sub continuous_const), by simpa using hu⟩
  simpa [add_sub_cancel] using hK.1.add_mem hx (interior_subset hy)

/-- If `u ∈ interior K`, then for every `x : F` there exists `t > 0` with `u - t • x ∈ K`. -/
theorem exists_pos_smul_sub_mem_of_mem_interior [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {K : Set F} {u : F} (hu : u ∈ interior K) (x : F) :
    ∃ t : ℝ, 0 < t ∧ u - t • x ∈ K := by
  have htend : Tendsto (fun t : ℝ ↦ u - t • x) (𝓝 (0 : ℝ)) (𝓝 u) := by
    simpa using (Continuous.tendsto (by fun_prop) 0 : Tendsto (fun t : ℝ ↦ u - t • x) (𝓝 0) (𝓝 _))
  have hself : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), u - t • x ∈ interior K :=
    nhdsWithin_le_nhds (htend (isOpen_interior.mem_nhds hu))
  obtain ⟨t, ht, htu⟩ := (hself.and hmem).exists; exact ⟨t, ht, interior_subset htu⟩

end IsClosedConvexPointedSolidCone

section NormedBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a real normed space, `IsClosedConvexPointedCone` is equivalent to `IsProperConvexCone`. -/
theorem isClosedConvexPointedCone_iff_isProperConvexCone {K : Set E} :
    IsClosedConvexPointedCone K ↔ IsProperConvexCone K := by
  rw [isClosedConvexPointedCone_iff, isProperConvexCone_iff]

/-- On a real normed space, `IsClosedConvexPointedSolidCone` is equivalent to `IsSolidCone`. -/
theorem isClosedConvexPointedSolidCone_iff_isSolidCone {K : Set E} :
    IsClosedConvexPointedSolidCone K ↔ IsSolidCone K := by
  rw [isClosedConvexPointedSolidCone_iff, isSolidCone_iff,
    isClosedConvexPointedCone_iff_isProperConvexCone]

end NormedBridge

end TopologicalCones

namespace Manifold

/-! ### Part 2: Cone fields, semicontinuity, and smooth cone sections -/

section ConeField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- A *cone field* on a charted space `M` assigns to each point `x : M` a subset `C.cone x` of
the tangent space `TangentSpace I x`. -/
@[ext]
structure ConeField (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] where
  /-- The fibre cone at each point `x : M`. -/
  cone : ∀ x : M, Set (TangentSpace I x)

namespace ConeField

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A constant cone field on the model normed space `E`, assigning `K ⊆ E` to every point. -/
def const (K : Set E) : ConeField 𝓘(ℝ, E) E where cone _ := K
@[simp] theorem const_cone (K : Set E) (x : E) : (const K).cone x = K := rfl

/-- The total cone set `{(x, v) ∈ TM | v ∈ C.cone x}` inside `TangentBundle I M`. -/
def totalSet (C : ConeField I M) : Set (TangentBundle I M) :=
  {p : TangentBundle I M | p.snd ∈ C.cone p.proj}
/-- Definitional unfolding of `ConeField.totalSet`. -/
theorem totalSet_def (C : ConeField I M) :
    C.totalSet = {p : TangentBundle I M | p.snd ∈ C.cone p.proj} := rfl
@[simp, grind =] theorem mem_totalSet_iff (C : ConeField I M) (p : TangentBundle I M) :
    p ∈ C.totalSet ↔ p.snd ∈ C.cone p.proj := Iff.rfl

/-- The total interior cone set `{(x, v) ∈ TM | v ∈ interior (C.cone x)}` inside
`TangentBundle I M`. -/
def interiorTotalSet (C : ConeField I M) : Set (TangentBundle I M) :=
  {p : TangentBundle I M | p.snd ∈ interior (C.cone p.proj)}
/-- Definitional unfolding of `ConeField.interiorTotalSet`. -/
theorem interiorTotalSet_def (C : ConeField I M) :
    C.interiorTotalSet = {p : TangentBundle I M | p.snd ∈ interior (C.cone p.proj)} := rfl
@[simp, grind =] theorem mem_interiorTotalSet_iff (C : ConeField I M) (p : TangentBundle I M) :
    p ∈ C.interiorTotalSet ↔ p.snd ∈ interior (C.cone p.proj) := Iff.rfl

/-- A cone field `C` is *pointed and solid* if every fibre `C.cone x` is a closed convex pointed
solid cone in `TangentSpace I x`. -/
def IsPointedSolid (C : ConeField I M) : Prop :=
  ∀ x : M, IsClosedConvexPointedSolidCone (C.cone x)
@[simp, grind =] theorem isPointedSolid_iff {C : ConeField I M} :
    C.IsPointedSolid ↔ ∀ x : M, IsClosedConvexPointedSolidCone (C.cone x) := Iff.rfl
theorem IsPointedSolid.cone_isClosedConvexPointedSolidCone {C : ConeField I M}
    (hC : C.IsPointedSolid) (x : M) : IsClosedConvexPointedSolidCone (C.cone x) := hC x

section Topology

variable [IsManifold I 1 M]

/-- A cone field `C` is *upper semicontinuous* if `C.totalSet` is closed in `TangentBundle I M`. -/
def IsUpperSemicontinuous (C : ConeField I M) : Prop := IsClosed C.totalSet
@[simp, grind =] theorem isUpperSemicontinuous_iff {C : ConeField I M} :
    C.IsUpperSemicontinuous ↔ IsClosed C.totalSet := Iff.rfl

/-- A cone field `C` is *lower semicontinuous* if `C.interiorTotalSet` is open in
`TangentBundle I M`. -/
def IsLowerSemicontinuous (C : ConeField I M) : Prop := IsOpen C.interiorTotalSet
@[simp, grind =] theorem isLowerSemicontinuous_iff {C : ConeField I M} :
    C.IsLowerSemicontinuous ↔ IsOpen C.interiorTotalSet := Iff.rfl

/-- A cone field `C` is *continuous* if it is both upper and lower semicontinuous. -/
def IsContinuous (C : ConeField I M) : Prop := C.IsUpperSemicontinuous ∧ C.IsLowerSemicontinuous
@[simp, grind =] theorem isContinuous_iff {C : ConeField I M} :
    C.IsContinuous ↔ C.IsUpperSemicontinuous ∧ C.IsLowerSemicontinuous := Iff.rfl
theorem IsContinuous.isUpperSemicontinuous {C : ConeField I M} (hC : C.IsContinuous) :
    C.IsUpperSemicontinuous := hC.1
theorem IsContinuous.isLowerSemicontinuous {C : ConeField I M} (hC : C.IsContinuous) :
    C.IsLowerSemicontinuous := hC.2

/-- Upper semicontinuity in trivialization coordinates: if `x_i → x₀`, `v_i → v₀`, and
`symmL ℝ (x_i) (v_i) ∈ C.cone (x_i)` eventually, then `symmL ℝ x₀ v₀ ∈ C.cone x₀`. -/
theorem IsUpperSemicontinuous.tendsto_mem {C : ConeField I M} (hC : C.IsUpperSemicontinuous)
    {ι : Type*} {l : Filter ι} [l.NeBot] {x₀ : M} {v₀ : E} {x : ι → M} {v : ι → E}
    (hx : Tendsto x l (𝓝 x₀)) (hv : Tendsto v l (𝓝 v₀))
    (hmem : ∀ᶠ i in l,
      (trivializationAt E (TangentSpace I) x₀).symmL ℝ (x i) (v i) ∈ C.cone (x i)) :
    (trivializationAt E (TangentSpace I) x₀).symmL ℝ x₀ v₀ ∈ C.cone x₀ := by
  let t := trivializationAt E (TangentSpace I) x₀
  have hx_mem : ∀ᶠ i in l, x i ∈ t.baseSet :=
    hx (by simpa [t] using (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))
  have hsymm : Tendsto (fun i ↦ (⟨x i, t.symm (x i) (v i)⟩ : TangentBundle I M)) l
      (𝓝 (⟨x₀, t.symm x₀ v₀⟩ : TangentBundle I M)) :=
    (t.continuousOn_symm.continuousAt (t.open_target.mem_nhds (by simp [t]))).tendsto.comp
      (hx.prodMk_nhds hv)
  have htotal : ∀ᶠ i in l, (⟨x i, t.symm (x i) (v i)⟩ : TangentBundle I M) ∈ C.totalSet := by
    filter_upwards [hx_mem, hmem] with i hbi hmi
    rwa [mem_totalSet_iff, ← t.symmL_apply (R := ℝ) hbi]
  have hlim := hC.mem_of_tendsto hsymm htotal
  rwa [mem_totalSet_iff, ← t.symmL_apply (R := ℝ) (by simp [t] : x₀ ∈ t.baseSet)] at hlim

/-- Lower semicontinuity in trivialization coordinates: around `(x₀, v₀)` with
`symmL ℝ x₀ v₀ ∈ interior (C.cone x₀)`, there is a product open neighborhood `U ×ˢ V` mapped into
`interior (C.cone x)`. -/
theorem IsLowerSemicontinuous.exists_isOpen_prod_subset {C : ConeField I M}
    (hC : C.IsLowerSemicontinuous) {x₀ : M} {v₀ : E}
    (hv₀ : (trivializationAt E (TangentSpace I) x₀).symmL ℝ x₀ v₀ ∈ interior (C.cone x₀)) :
    ∃ (U : Set M) (V : Set E), IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ v₀ ∈ V ∧
      U ⊆ (chartAt H x₀).source ∧
      ∀ x ∈ U, ∀ v ∈ V,
        (trivializationAt E (TangentSpace I) x₀).symmL ℝ x v ∈ interior (C.cone x) := by
  let t := trivializationAt E (TangentSpace I) x₀
  have hcont : ContinuousAt (fun z : M × E ↦ (⟨z.1, t.symm z.1 z.2⟩ : TangentBundle I M))
      (x₀, v₀) := t.continuousOn_symm.continuousAt (t.open_target.mem_nhds (by simp [t]))
  have hmem₀ : (⟨x₀, t.symm x₀ v₀⟩ : TangentBundle I M) ∈ C.interiorTotalSet := by
    rwa [mem_interiorTotalSet_iff, ← t.symmL_apply (R := ℝ) (by simp [t] : x₀ ∈ t.baseSet)]
  have hpre := hcont.preimage_mem_nhds (hC.mem_nhds hmem₀)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨U₁, hU₁, V₁, hV₁, hsub⟩ := hpre
  obtain ⟨U, hUsub, hUopen, hx₀U⟩ := _root_.mem_nhds_iff.mp hU₁
  obtain ⟨V, hVsub, hVopen, hv₀V⟩ := _root_.mem_nhds_iff.mp hV₁
  refine ⟨U ∩ (chartAt H x₀).source, V, hUopen.inter (chartAt H x₀).open_source, hVopen,
    ⟨hx₀U, mem_chart_source H x₀⟩, hv₀V, inter_subset_right, fun x hx v hv ↦ ?_⟩
  have htotal : (⟨x, t.symm x v⟩ : TangentBundle I M) ∈ C.interiorTotalSet :=
    hsub (mk_mem_prod (hUsub hx.1) (hVsub hv))
  rwa [mem_interiorTotalSet_iff, ← t.symmL_apply (R := ℝ) (by simpa [t] using hx.2)] at htotal

/-- If `C` is pointed solid and lower semicontinuous, then every open set `N ⊆ E` meeting the
cone at `x₀` in trivialization coordinates meets the cone at all nearby `y`. -/
theorem IsLowerSemicontinuous.exists_nhds_inter_nonempty {C : ConeField I M}
    (hsolid : C.IsPointedSolid) (hC : C.IsLowerSemicontinuous) {x₀ : M} {N : Set E}
    (hN : IsOpen N)
    (hinter : (N ∩ ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x₀ ''
      C.cone x₀)).Nonempty) :
    ∃ W ∈ 𝓝 x₀, ∀ y ∈ W,
      (N ∩ ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ y ''
        C.cone y)).Nonempty := by
  let tr := trivializationAt E (TangentSpace I) x₀
  obtain ⟨_, hwN, w', hw'C, rfl⟩ := hinter; obtain ⟨u, hu⟩ := (hsolid x₀).nonempty_interior
  let uE : E := tr.continuousLinearMapAt ℝ x₀ u
  have htend : Tendsto (fun t : ℝ ↦ tr.continuousLinearMapAt ℝ x₀ w' + t • uE)
      (𝓝 (0 : ℝ)) (𝓝 (tr.continuousLinearMapAt ℝ x₀ w')) := by
    simpa using (Continuous.tendsto (by fun_prop) 0 :
      Tendsto (fun t : ℝ ↦ tr.continuousLinearMapAt ℝ x₀ w' + t • uE) (𝓝 0) (𝓝 _))
  have hself : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), tr.continuousLinearMapAt ℝ x₀ w' + t • uE ∈ N :=
    nhdsWithin_le_nhds (htend (hN.mem_nhds hwN))
  obtain ⟨t, ht, htw⟩ := (hself.and hmem).exists
  let v₀ : E := tr.continuousLinearMapAt ℝ x₀ w' + t • uE
  have hbase₀ : x₀ ∈ tr.baseSet := by simp [tr]
  have hv₀_int : tr.symmL ℝ x₀ v₀ ∈ interior (C.cone x₀) := by
    dsimp only [v₀, uE]
    rw [map_add, map_smul, tr.symmL_continuousLinearMapAt hbase₀,
      tr.symmL_continuousLinearMapAt hbase₀]
    exact (hsolid x₀).add_mem_interior hw'C ((hsolid x₀).smul_mem_interior ht hu)
  obtain ⟨U, _, hUopen, -, hx₀U, hv₀V, hUsrc, hsub⟩ := hC.exists_isOpen_prod_subset hv₀_int
  refine ⟨U, hUopen.mem_nhds hx₀U, fun y hy ↦ ⟨v₀, htw, ⟨tr.symmL ℝ y v₀,
    interior_subset (hsub y hy v₀ hv₀V),
    tr.continuousLinearMapAt_symmL (by simpa [tr] using hUsrc hy) v₀⟩⟩⟩

/-- Trivialization characterization of upper semicontinuity. -/
theorem isUpperSemicontinuous_iff_trivialization {C : ConeField I M} :
    C.IsUpperSemicontinuous ↔
      ∀ x₀ : M, IsClosed
        {p : (trivializationAt E (TangentSpace I) x₀).target |
          (trivializationAt E (TangentSpace I) x₀).symmL ℝ p.val.1 p.val.2 ∈ C.cone p.val.1} := by
  constructor
  · intro hC x₀; let t := trivializationAt E (TangentSpace I) x₀
    have hcont : Continuous (fun p : t.target ↦ t.toOpenPartialHomeomorph.symm p.val) :=
      continuousOn_iff_continuous_domRestrict.mp t.toOpenPartialHomeomorph.continuousOn_symm
    convert hC.preimage hcont using 1; ext ⟨⟨x, v⟩, hx⟩
    have hbase : x ∈ t.baseSet := t.mem_target.mp hx
    simp only [mem_preimage, mem_totalSet_iff, Set.mem_ofPred_eq]
    rw [← t.mk_symm hbase v, ← t.symmL_apply (R := ℝ) hbase]
  · intro hC; rw [isUpperSemicontinuous_iff, ← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro p hp; let t := trivializationAt E (TangentSpace I) p.proj
    have hpsrc : p ∈ t.source := by simp [t]
    obtain ⟨W, hWopen, hWeq⟩ := isOpen_induced_iff.mp (hC p.proj).isOpen_compl
    have ht_mem : ∀ {q : TangentBundle I M} (hq : q ∈ t.source),
        ((⟨t q, t.map_source hq⟩ : t.target) ∈ Subtype.val ⁻¹' W ↔ q.snd ∉ C.cone q.proj) := by
      intro q hq; have hqb : q.proj ∈ t.baseSet := t.mem_source.mp hq; rw [hWeq]
      change t.symmL ℝ (t q).1 (t q).2 ∉ C.cone (t q).1 ↔ q.snd ∉ C.cone q.proj
      rw [TangentBundle.trivializationAt_fst p.proj q, t.symmL_apply hqb, t.symm_proj_apply q hqb]
    exact ⟨t.source ∩ t.toOpenPartialHomeomorph ⁻¹' (W ∩ t.target),
      fun _ hq ↦ (ht_mem hq.1).mp hq.2.1,
      t.continuousOn.isOpen_inter_preimage t.open_source (hWopen.inter t.open_target),
      ⟨hpsrc, ((ht_mem hpsrc).mpr hp), t.map_source hpsrc⟩⟩

end Topology

section Sections

variable [IsManifold I 1 M]

/-- A vector field `X : ∀ x : M, TangentSpace I x` is a *smooth cone section* of `C` if `X` is
`C^∞` and `X x ∈ C.cone x` for all `x : M`. -/
def IsSmoothSection (C : ConeField I M) (X : ∀ x : M, TangentSpace I x) : Prop :=
  ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) ∧ ∀ x : M, X x ∈ C.cone x
@[simp, grind =] theorem isSmoothSection_iff {C : ConeField I M} {X : ∀ x : M, TangentSpace I x} :
    C.IsSmoothSection X ↔
      ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) ∧
        ∀ x : M, X x ∈ C.cone x := Iff.rfl

/-- A vector field `X` is a *nowhere-vanishing smooth cone section* of `C` if it is a smooth cone
section with `X x ≠ 0` for all `x : M`. -/
def IsNowhereVanishingSection (C : ConeField I M) (X : ∀ x : M, TangentSpace I x) : Prop :=
  C.IsSmoothSection X ∧ ∀ x : M, X x ≠ 0
@[simp, grind =] theorem isNowhereVanishingSection_iff {C : ConeField I M}
    {X : ∀ x : M, TangentSpace I x} :
    C.IsNowhereVanishingSection X ↔ C.IsSmoothSection X ∧ ∀ x : M, X x ≠ 0 := Iff.rfl

/-- A vector field `X` is a *strict smooth cone section* of `C` if it is `C^∞` and
`X x ∈ interior (C.cone x)` for all `x : M`. -/
def IsStrictSection (C : ConeField I M) (X : ∀ x : M, TangentSpace I x) : Prop :=
  ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) ∧
    ∀ x : M, X x ∈ interior (C.cone x)
@[simp, grind =] theorem isStrictSection_iff {C : ConeField I M} {X : ∀ x : M, TangentSpace I x} :
    C.IsStrictSection X ↔
      ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) ∧
        ∀ x : M, X x ∈ interior (C.cone x) := Iff.rfl

theorem IsNowhereVanishingSection.isSmoothSection {C : ConeField I M}
    {X : ∀ x : M, TangentSpace I x} (hX : C.IsNowhereVanishingSection X) :
    C.IsSmoothSection X := hX.1
theorem IsStrictSection.isSmoothSection {C : ConeField I M}
    {X : ∀ x : M, TangentSpace I x} (hX : C.IsStrictSection X) :
    C.IsSmoothSection X := ⟨hX.1, fun x ↦ interior_subset (hX.2 x)⟩

/-- Every strict smooth cone section on a nontrivial model space is nowhere vanishing. -/
theorem IsStrictSection.isNowhereVanishingSection [Nontrivial E] {C : ConeField I M}
    (hC : C.IsPointedSolid) {X : ∀ x : M, TangentSpace I x} (hX : C.IsStrictSection X) :
    C.IsNowhereVanishingSection X := by
  refine ⟨hX.isSmoothSection, fun x hx0 ↦ ?_⟩
  have : Nontrivial (TangentSpace I x) := (tangentSpaceCastModel I x).symm.injective.nontrivial
  exact (hC x).1.zero_notMem_interior (hx0 ▸ hX.2 x)

end Sections

end ConeField

end ConeField

/-! ### Part 3: Conal and strictly conal curves -/

section ConalCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

open TauCeti.Manifold

/-- A curve `γ : ℝ → M` is a *piecewise `C^1` tangent-subset curve* on `[a, b]` with respect to a
family `S : ∀ x : M, Set (TangentSpace I x)` if it admits a finite strict partition on each closed
piece of which `γ` is `C^1` with one-sided velocity in `S (γ t)`. -/
def IsConeCurveOn (I : ModelWithCorners ℝ E H)
    (S : ∀ x : M, Set (TangentSpace I x)) (γ : ℝ → M) (a b : ℝ) : Prop :=
  ∃ (k : ℕ) (τ : Fin (k + 2) → ℝ), τ 0 = a ∧ τ (Fin.last (k + 1)) = b ∧
    (∀ i : Fin (k + 1), τ i.castSucc < τ i.succ) ∧ ∀ i : Fin (k + 1),
      ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc (τ i.castSucc) (τ i.succ)) ∧
      ∀ t ∈ Icc (τ i.castSucc) (τ i.succ),
        curveVelocityWithin I γ (Icc (τ i.castSucc) (τ i.succ)) t ∈ S (γ t)

private theorem isConeCurveOn_of_contMDiffOn {S : ∀ x : M, Set (TangentSpace I x)} {γ : ℝ → M}
    {a b : ℝ} (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hvel : ∀ t ∈ Icc a b, curveVelocityWithin I γ (Icc a b) t ∈ S (γ t)) :
    IsConeCurveOn I S γ a b :=
  ⟨0, ![a, b], rfl, rfl, Fin.forall_fin_one.2 (by simpa),
    Fin.forall_fin_one.2 ⟨by simpa using hγ, by simpa using hvel⟩⟩

private theorem isConeCurveOn_induction_on {S : ∀ x : M, Set (TangentSpace I x)} {γ : ℝ → M}
    {a b : ℝ} {P : ℝ → ℝ → Prop} (h : IsConeCurveOn I S γ a b)
    (single : ∀ u v, u < v → ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc u v) →
      (∀ t ∈ Icc u v, curveVelocityWithin I γ (Icc u v) t ∈ S (γ t)) → P u v)
    (join : ∀ u v w, u < v → v < w → P u v → P v w → P u w) : P a b := by
  obtain ⟨k, τ, rfl, rfl, hτ, hγ⟩ := h
  induction k with
  | zero => exact single _ _ (hτ 0) (hγ 0).1 (hγ 0).2
  | succ k ih =>
    rw [← Fin.succ_last]
    refine join _ (τ (Fin.last (k + 1)).castSucc) _
      (Fin.strictMono_iff_lt_succ.mpr hτ (Fin.castSucc_pos Fin.last_pos'))
      (hτ (Fin.last (k + 1))) ?_
      (single _ _ (hτ (Fin.last (k + 1))) (hγ (Fin.last (k + 1))).1 (hγ (Fin.last (k + 1))).2)
    exact ih (fun i ↦ τ i.castSucc)
      (fun i ↦ by simpa only [Fin.succ_castSucc] using hτ i.castSucc)
      fun i ↦ by simpa only [Fin.succ_castSucc] using hγ i.castSucc

private theorem isConeCurveOn_trans_contMDiffOn {S : ∀ x : M, Set (TangentSpace I x)}
    {γ : ℝ → M} {a b c : ℝ} (h : IsConeCurveOn I S γ a b) (hbc : b < c)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc b c))
    (hvel : ∀ t ∈ Icc b c, curveVelocityWithin I γ (Icc b c) t ∈ S (γ t)) :
    IsConeCurveOn I S γ a c := by
  obtain ⟨k, τ, hτa, hτb, hτ, hpieces⟩ := h
  refine ⟨k + 1, Fin.snoc τ c, ?_, Fin.snoc_last _ _, fun i ↦ ?_, fun i ↦ ?_⟩
  · simpa only [← Fin.castSucc_zero, Fin.snoc_castSucc] using hτa
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, hτb] using hbc
    · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hτ j
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, hτb] using ⟨hγ, hvel⟩
    · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hpieces j

private theorem isConeCurveOn_trans {S : ∀ x : M, Set (TangentSpace I x)} {γ : ℝ → M}
    {a b c : ℝ} (h : IsConeCurveOn I S γ a b) (h' : IsConeCurveOn I S γ b c) :
    IsConeCurveOn I S γ a c :=
  isConeCurveOn_induction_on h'
    (P := fun u v ↦ IsConeCurveOn I S γ a u → IsConeCurveOn I S γ a v)
    (fun _ _ huv hγ hvel h0 ↦ isConeCurveOn_trans_contMDiffOn h0 huv hγ hvel)
    (fun _ _ _ _ _ ih₁ ih₂ h0 ↦ ih₂ (ih₁ h0)) h

private theorem isConeCurveOn_mono {S : ∀ x : M, Set (TangentSpace I x)} {γ : ℝ → M}
    {a b s t : ℝ} (h : IsConeCurveOn I S γ a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    IsConeCurveOn I S γ s t :=
  isConeCurveOn_induction_on h
    (P := fun u v ↦ ∀ s t, u ≤ s → s < t → t ≤ v → IsConeCurveOn I S γ s t)
    (fun _ _ _ hγ hvel s t hus hst htv ↦ isConeCurveOn_of_contMDiffOn hst
      (hγ.mono (Icc_subset_Icc hus htv)) fun r hr ↦ by
        rw [curveVelocityWithin_subset (Icc_subset_Icc hus htv) (uniqueDiffOn_Icc hst r hr)
          (hγ.mdifferentiableOn one_ne_zero r (Icc_subset_Icc hus htv hr))]
        exact hvel r (Icc_subset_Icc hus htv hr))
    (fun _ v _ _ _ ih₁ ih₂ s t hus hst htw ↦ by
      rcases le_or_gt t v with htv | hvt
      · exact ih₁ s t hus hst htv
      rcases le_or_gt v s with hvs | hsv
      · exact ih₂ s t hvs hst htw
      · exact isConeCurveOn_trans (ih₁ s v hus hsv le_rfl) (ih₂ v t le_rfl hvt htw))
    s t has hst htb

private lemma mem_cone_of_eqOn {S : ∀ x : M, Set (TangentSpace I x)} {δ γ : ℝ → M} {u v t : ℝ}
    (he : EqOn δ γ (Icc u v)) (ht : t ∈ Icc u v)
    (hmem : curveVelocityWithin I γ (Icc u v) t ∈ S (γ t)) :
    curveVelocityWithin I δ (Icc u v) t ∈ S (δ t) := by
  have hcast : ∀ (x y : M), x = y → ∀ w : TangentSpace I y, w ∈ S y →
      tangentSpaceCast I y x w ∈ S x := by
    rintro x _ rfl w hw; simpa [tangentSpaceCast] using hw
  have hvel : curveVelocityWithin I δ (Icc u v) t =
      tangentSpaceCast I (γ t) (δ t) (curveVelocityWithin I γ (Icc u v) t) := by
    simp only [curveVelocityWithin_apply]
    rw [mfderivWithin_congr_of_mem (fun _ hr ↦ he hr) ht]; rfl
  rw [hvel]; exact hcast (δ t) (γ t) (he ht) _ hmem

private theorem isConeCurveOn_congr {S : ∀ x : M, Set (TangentSpace I x)} {δ γ : ℝ → M}
    {a b : ℝ} (h : IsConeCurveOn I S γ a b) (he : EqOn δ γ (Icc a b)) :
    IsConeCurveOn I S δ a b :=
  isConeCurveOn_induction_on h (P := fun u v ↦ EqOn δ γ (Icc u v) → IsConeCurveOn I S δ u v)
    (fun _ _ huv hγ hvel he' ↦ isConeCurveOn_of_contMDiffOn huv (hγ.congr fun _ hr ↦ he' hr)
      fun t ht ↦ mem_cone_of_eqOn he' ht (hvel t ht))
    (fun _ _ _ huv hvw ih₁ ih₂ he' ↦ isConeCurveOn_trans
      (ih₁ (he'.mono (Icc_subset_Icc le_rfl hvw.le)))
      (ih₂ (he'.mono (Icc_subset_Icc huv.le le_rfl)))) he

private theorem isConeCurveOn_comp_affine {S : ∀ x : M, Set (TangentSpace I x)}
    (hpos : ∀ x : M, ∀ c : ℝ, 0 < c → ∀ v ∈ S x, c • v ∈ S x)
    {γ : ℝ → M} {a b r c : ℝ} (hr : 0 < r) (h : IsConeCurveOn I S γ (r * a + c) (r * b + c)) :
    IsConeCurveOn I S (fun t ↦ γ (r * t + c)) a b := by
  let φ : ℝ → ℝ := fun t ↦ r * t + c
  let ψ : ℝ → ℝ := fun s ↦ (s - c) / r
  have hφ_cont : ContDiff ℝ 1 φ := (contDiff_const.mul contDiff_id).add contDiff_const
  have hφ_deriv : ∀ t : ℝ, HasDerivWithinAt φ r univ t := fun t ↦
    ((((hasDerivAt_id t).const_mul r).add_const c).congr_deriv (mul_one r)).hasDerivWithinAt
  have hψφ : ∀ t : ℝ, ψ (φ t) = t := fun t ↦ by simp [φ, ψ, mul_div_cancel_left₀ _ hr.ne']
  have hmaps : ∀ {u v : ℝ}, MapsTo φ (Icc (ψ u) (ψ v)) (Icc u v) := fun {u v} t ht ↦ by
    have h1 := mul_le_mul_of_nonneg_left ht.1 hr.le
    have h2 := mul_le_mul_of_nonneg_left ht.2 hr.le
    simp only [φ, ψ, mul_div_cancel₀ _ hr.ne'] at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩
  have hrec : ∀ u v, IsConeCurveOn I S γ u v → IsConeCurveOn I S (γ ∘ φ) (ψ u) (ψ v) := by
    intro u v huv_curve
    refine isConeCurveOn_induction_on huv_curve
      (P := fun u v ↦ IsConeCurveOn I S (γ ∘ φ) (ψ u) (ψ v)) (fun u' v' huv' hγ hvel ↦ ?_)
      (fun _ _ _ _ _ h₁ h₂ ↦ isConeCurveOn_trans h₁ h₂)
    have hlt : ψ u' < ψ v' := div_lt_div_of_pos_right (sub_lt_sub_right huv' c) hr
    refine isConeCurveOn_of_contMDiffOn hlt (hγ.comp hφ_cont.contMDiff.contMDiffOn hmaps)
      fun t ht ↦ ?_
    rw [curveVelocityWithin_comp ((hφ_deriv t).mono (subset_univ _)) hmaps
      (hγ.mdifferentiableOn one_ne_zero (φ t) (hmaps ht)) (uniqueDiffOn_Icc hlt t ht)]
    exact hpos (γ (φ t)) r hr _ (hvel (φ t) (hmaps ht))
  simpa only [ψ, hψφ, Function.comp_def, φ] using hrec (r * a + c) (r * b + c) h

private theorem isConeCurveOn_map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {S₁ : ∀ x : M, Set (TangentSpace I x)} {S₂ : ∀ y : N, Set (TangentSpace J y)}
    {f : M → N} (hf : ContMDiff I J 1 f)
    (hfmap : ∀ x : M, ∀ v ∈ S₁ x, mfderiv I J f x v ∈ S₂ (f x))
    {γ : ℝ → M} {a b : ℝ} (hγ : IsConeCurveOn I S₁ γ a b) :
    IsConeCurveOn J S₂ (f ∘ γ) a b :=
  isConeCurveOn_induction_on hγ (P := fun u v ↦ IsConeCurveOn J S₂ (f ∘ γ) u v)
    (fun _ _ huv hpiece hvel ↦ isConeCurveOn_of_contMDiffOn huv
      (hf.contMDiffOn.comp hpiece (mapsTo_univ _ _).subset_preimage) fun t ht ↦ by
        rw [curveVelocityWithin_map (hf.mdifferentiable one_ne_zero (γ t))
          (uniqueDiffOn_Icc huv t ht) (hpiece.mdifferentiableOn one_ne_zero t ht)]
        exact hfmap (γ t) _ (hvel t ht))
    (fun _ _ _ _ _ h₁ h₂ ↦ isConeCurveOn_trans h₁ h₂)

/-- A curve `γ : ℝ → M` is a *conal curve* on `[a, b]` with respect to `C : ConeField I M` if
there exists a finite strict partition `a = τ₀ < τ₁ < ... < τ_{k+1} = b` such that `γ` is `C^1` on
each closed piece `[τ_i, τ_{i+1}]` with velocity within `[τ_i, τ_{i+1}]` in `C.cone (γ t)`. -/
def IsConalCurveOn (C : ConeField I M) (γ : ℝ → M) (a b : ℝ) : Prop :=
  IsConeCurveOn I C.cone γ a b

theorem isConalCurveOn_iff {C : ConeField I M} {γ : ℝ → M} {a b : ℝ} :
    IsConalCurveOn C γ a b ↔
      ∃ (k : ℕ) (τ : Fin (k + 2) → ℝ), τ 0 = a ∧ τ (Fin.last (k + 1)) = b ∧
        (∀ i : Fin (k + 1), τ i.castSucc < τ i.succ) ∧ ∀ i : Fin (k + 1),
          ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc (τ i.castSucc) (τ i.succ)) ∧
          ∀ t ∈ Icc (τ i.castSucc) (τ i.succ),
            curveVelocityWithin I γ (Icc (τ i.castSucc) (τ i.succ)) t ∈ C.cone (γ t) := Iff.rfl

/-- A curve `γ : ℝ → M` is a *strictly conal curve* on `[a, b]` with respect to `C` if it admits a
finite strict partition on each closed piece of which `γ` is `C^1` with velocity in
`interior (C.cone (γ t))`. -/
def IsStrictlyConalCurveOn (C : ConeField I M) (γ : ℝ → M) (a b : ℝ) : Prop :=
  IsConeCurveOn I (fun x ↦ interior (C.cone x)) γ a b

theorem isStrictlyConalCurveOn_iff {C : ConeField I M} {γ : ℝ → M} {a b : ℝ} :
    IsStrictlyConalCurveOn C γ a b ↔
      ∃ (k : ℕ) (τ : Fin (k + 2) → ℝ), τ 0 = a ∧ τ (Fin.last (k + 1)) = b ∧
        (∀ i : Fin (k + 1), τ i.castSucc < τ i.succ) ∧ ∀ i : Fin (k + 1),
          ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc (τ i.castSucc) (τ i.succ)) ∧
          ∀ t ∈ Icc (τ i.castSucc) (τ i.succ),
            curveVelocityWithin I γ (Icc (τ i.castSucc) (τ i.succ)) t ∈
              interior (C.cone (γ t)) := Iff.rfl

namespace IsConalCurveOn

theorem of_contMDiffOn {C : ConeField I M} {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hvel : ∀ t ∈ Icc a b, curveVelocityWithin I γ (Icc a b) t ∈ C.cone (γ t)) :
    IsConalCurveOn C γ a b := isConeCurveOn_of_contMDiffOn hab hγ hvel
theorem isPiecewiseContMDiffOn {C : ConeField I M} {γ : ℝ → M} {a b : ℝ}
    (h : IsConalCurveOn C γ a b) : IsPiecewiseContMDiffOn I 1 γ a b := by
  obtain ⟨k, τ, h0, hlast, hlt, hpieces⟩ := h
  exact IsPiecewiseContMDiffOn.of_partition τ h0 hlast hlt fun i ↦ (hpieces i).1
theorem lt {C : ConeField I M} {γ : ℝ → M} {a b : ℝ} (h : IsConalCurveOn C γ a b) : a < b :=
  h.isPiecewiseContMDiffOn.lt
theorem continuousOn {C : ConeField I M} {γ : ℝ → M} {a b : ℝ} (h : IsConalCurveOn C γ a b) :
    ContinuousOn γ (Icc a b) := h.isPiecewiseContMDiffOn.continuousOn
@[elab_as_elim]
theorem induction_on {C : ConeField I M} {γ : ℝ → M} {a b : ℝ} {P : ℝ → ℝ → Prop}
    (h : IsConalCurveOn C γ a b)
    (single : ∀ u v, u < v → ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc u v) →
      (∀ t ∈ Icc u v, curveVelocityWithin I γ (Icc u v) t ∈ C.cone (γ t)) → P u v)
    (join : ∀ u v w, u < v → v < w → P u v → P v w → P u w) : P a b :=
  isConeCurveOn_induction_on h single join
theorem trans {C : ConeField I M} {γ : ℝ → M} {a b c : ℝ} (h₁ : IsConalCurveOn C γ a b)
    (h₂ : IsConalCurveOn C γ b c) : IsConalCurveOn C γ a c := isConeCurveOn_trans h₁ h₂
theorem mono {C : ConeField I M} {γ : ℝ → M} {a b s t : ℝ} (h : IsConalCurveOn C γ a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) : IsConalCurveOn C γ s t :=
  isConeCurveOn_mono h has hst htb
theorem congr {C : ConeField I M} {δ γ : ℝ → M} {a b : ℝ} (h : IsConalCurveOn C γ a b)
    (he : EqOn δ γ (Icc a b)) : IsConalCurveOn C δ a b := isConeCurveOn_congr h he
theorem comp_affine {C : ConeField I M} (hC : C.IsPointedSolid) {γ : ℝ → M} {a b r c : ℝ}
    (hr : 0 < r) (h : IsConalCurveOn C γ (r * a + c) (r * b + c)) :
    IsConalCurveOn C (fun t ↦ γ (r * t + c)) a b :=
  isConeCurveOn_comp_affine (S := C.cone) (fun x _ hc _ hv ↦ (hC x).1.smul_mem hc.le hv) hr h
theorem reparam_unit {C : ConeField I M} (hC : C.IsPointedSolid) {γ : ℝ → M} {a b : ℝ}
    (h : IsConalCurveOn C γ a b) : IsConalCurveOn C (fun t ↦ γ ((b - a) * t + a)) 0 1 := by
  refine comp_affine hC (sub_pos.mpr h.lt) ?_; simpa using h
theorem map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {C₁ : ConeField I M} {C₂ : ConeField J N} {f : M → N} (hf : ContMDiff I J 1 f)
    (hfmap : ∀ x : M, ∀ v ∈ C₁.cone x, mfderiv I J f x v ∈ C₂.cone (f x))
    {γ : ℝ → M} {a b : ℝ} (hγ : IsConalCurveOn C₁ γ a b) : IsConalCurveOn C₂ (f ∘ γ) a b :=
  isConeCurveOn_map (S₁ := C₁.cone) (S₂ := C₂.cone) hf hfmap hγ

end IsConalCurveOn

/-- A constant curve on `[a, b]` (`a < b`) is conal whenever `0 ∈ C.cone x`. -/
theorem isConalCurveOn_const {C : ConeField I M} (x : M) (hx : (0 : TangentSpace I x) ∈ C.cone x)
    {a b : ℝ} (hab : a < b) : IsConalCurveOn C (fun _ : ℝ ↦ x) a b :=
  IsConalCurveOn.of_contMDiffOn hab contMDiffOn_const fun _ _ ↦ by
    simpa [curveVelocityWithin_const] using hx

namespace IsStrictlyConalCurveOn

theorem of_contMDiffOn {C : ConeField I M} {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hvel : ∀ t ∈ Icc a b, curveVelocityWithin I γ (Icc a b) t ∈ interior (C.cone (γ t))) :
    IsStrictlyConalCurveOn C γ a b :=
  isConeCurveOn_of_contMDiffOn (S := fun x ↦ interior (C.cone x)) hab hγ hvel
/-- Every strictly conal curve is a conal curve. -/
theorem isConalCurveOn {C : ConeField I M} {γ : ℝ → M} {a b : ℝ}
    (h : IsStrictlyConalCurveOn C γ a b) : IsConalCurveOn C γ a b :=
  isConeCurveOn_induction_on (S := fun x ↦ interior (C.cone x)) h
    (P := fun u v ↦ IsConalCurveOn C γ u v)
    (fun _ _ huv hγ hvel ↦ IsConalCurveOn.of_contMDiffOn huv hγ fun t ht ↦
      interior_subset (hvel t ht))
    (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
theorem isPiecewiseContMDiffOn {C : ConeField I M} {γ : ℝ → M} {a b : ℝ}
    (h : IsStrictlyConalCurveOn C γ a b) : IsPiecewiseContMDiffOn I 1 γ a b :=
  h.isConalCurveOn.isPiecewiseContMDiffOn
theorem lt {C : ConeField I M} {γ : ℝ → M} {a b : ℝ} (h : IsStrictlyConalCurveOn C γ a b) :
    a < b := h.isConalCurveOn.lt
theorem continuousOn {C : ConeField I M} {γ : ℝ → M} {a b : ℝ}
    (h : IsStrictlyConalCurveOn C γ a b) : ContinuousOn γ (Icc a b) :=
  h.isConalCurveOn.continuousOn
@[elab_as_elim]
theorem induction_on {C : ConeField I M} {γ : ℝ → M} {a b : ℝ} {P : ℝ → ℝ → Prop}
    (h : IsStrictlyConalCurveOn C γ a b)
    (single : ∀ u v, u < v → ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc u v) →
      (∀ t ∈ Icc u v, curveVelocityWithin I γ (Icc u v) t ∈ interior (C.cone (γ t))) → P u v)
    (join : ∀ u v w, u < v → v < w → P u v → P v w → P u w) : P a b :=
  isConeCurveOn_induction_on (S := fun x ↦ interior (C.cone x)) h single join
theorem trans {C : ConeField I M} {γ : ℝ → M} {a b c : ℝ}
    (h₁ : IsStrictlyConalCurveOn C γ a b) (h₂ : IsStrictlyConalCurveOn C γ b c) :
    IsStrictlyConalCurveOn C γ a c :=
  isConeCurveOn_trans (S := fun x ↦ interior (C.cone x)) h₁ h₂
theorem mono {C : ConeField I M} {γ : ℝ → M} {a b s t : ℝ}
    (h : IsStrictlyConalCurveOn C γ a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    IsStrictlyConalCurveOn C γ s t :=
  isConeCurveOn_mono (S := fun x ↦ interior (C.cone x)) h has hst htb
theorem congr {C : ConeField I M} {δ γ : ℝ → M} {a b : ℝ}
    (h : IsStrictlyConalCurveOn C γ a b) (he : EqOn δ γ (Icc a b)) :
    IsStrictlyConalCurveOn C δ a b :=
  isConeCurveOn_congr (S := fun x ↦ interior (C.cone x)) h he
theorem comp_affine {C : ConeField I M} (hC : C.IsPointedSolid) {γ : ℝ → M} {a b r c : ℝ}
    (hr : 0 < r) (h : IsStrictlyConalCurveOn C γ (r * a + c) (r * b + c)) :
    IsStrictlyConalCurveOn C (fun t ↦ γ (r * t + c)) a b :=
  isConeCurveOn_comp_affine (S := fun x ↦ interior (C.cone x))
    (fun x _ hc _ hv ↦ (hC x).smul_mem_interior hc hv) hr h
theorem reparam_unit {C : ConeField I M} (hC : C.IsPointedSolid) {γ : ℝ → M} {a b : ℝ}
    (h : IsStrictlyConalCurveOn C γ a b) :
    IsStrictlyConalCurveOn C (fun t ↦ γ ((b - a) * t + a)) 0 1 := by
  refine comp_affine hC (sub_pos.mpr h.lt) ?_; simpa using h
theorem map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {C₁ : ConeField I M} {C₂ : ConeField J N} {f : M → N} (hf : ContMDiff I J 1 f)
    (hfmap : ∀ x : M, ∀ v ∈ interior (C₁.cone x), mfderiv I J f x v ∈ interior (C₂.cone (f x)))
    {γ : ℝ → M} {a b : ℝ} (hγ : IsStrictlyConalCurveOn C₁ γ a b) :
    IsStrictlyConalCurveOn C₂ (f ∘ γ) a b :=
  isConeCurveOn_map (S₁ := fun x ↦ interior (C₁.cone x)) (S₂ := fun y ↦ interior (C₂.cone y))
    hf hfmap hγ

end IsStrictlyConalCurveOn

end ConalCurves

/-! ### Part 4: Conal orders and openness of the strict conal order -/

section ConalOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

open TauCeti.Manifold

/-- The *conal order* `ConalLe C x y` (`x ≤_M y`): there exists a piecewise `C^1` conal curve on
`[0, 1]` from `x` to `y`. -/
def ConalLe (C : ConeField I M) (x y : M) : Prop :=
  ∃ γ : ℝ → M, IsConalCurveOn C γ 0 1 ∧ γ 0 = x ∧ γ 1 = y
/-- Definitional unfolding of `ConalLe`. -/
theorem conalLe_def (C : ConeField I M) (x y : M) :
    ConalLe C x y = (∃ γ : ℝ → M, IsConalCurveOn C γ 0 1 ∧ γ 0 = x ∧ γ 1 = y) := rfl

/-- The *strict non-reflexive conal order* `ConalLt C x y` (`x <_M y`): `ConalLe C x y ∧ x ≠ y`. -/
def ConalLt (C : ConeField I M) (x y : M) : Prop := ConalLe C x y ∧ x ≠ y
@[simp, grind =] theorem conalLt_iff {C : ConeField I M} {x y : M} :
    ConalLt C x y ↔ ConalLe C x y ∧ x ≠ y := Iff.rfl

/-- The *strict conal order* `ConalSLe C x y` (`x ≪_M y`): there exists a piecewise `C^1` strictly
conal curve on `[0, 1]` from `x` to `y`. -/
def ConalSLe (C : ConeField I M) (x y : M) : Prop :=
  ∃ γ : ℝ → M, IsStrictlyConalCurveOn C γ 0 1 ∧ γ 0 = x ∧ γ 1 = y
/-- Definitional unfolding of `ConalSLe`. -/
theorem conalSLe_def (C : ConeField I M) (x y : M) :
    ConalSLe C x y = (∃ γ : ℝ → M, IsStrictlyConalCurveOn C γ 0 1 ∧ γ 0 = x ∧ γ 1 = y) := rfl

theorem ConalSLe.conalLe {C : ConeField I M} {x y : M} (h : ConalSLe C x y) : ConalLe C x y :=
  let ⟨γ, hγ, h0, h1⟩ := h; ⟨γ, hγ.isConalCurveOn, h0, h1⟩
theorem ConalLt.conalLe {C : ConeField I M} {x y : M} (h : ConalLt C x y) : ConalLe C x y := h.1
theorem ConalLt.ne {C : ConeField I M} {x y : M} (h : ConalLt C x y) : x ≠ y := h.2

/-- Reflexivity of `ConalLe` for pointed solid cone fields. -/
theorem conalLe_refl {C : ConeField I M} (hC : C.IsPointedSolid) (x : M) : ConalLe C x x :=
  ⟨fun _ ↦ x, isConalCurveOn_const x (hC x).1.zero_mem zero_lt_one, rfl, rfl⟩

private noncomputable def concatUnit (γ₁ γ₂ : ℝ → M) (t : ℝ) : M :=
  if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)

omit [TopologicalSpace M] in
private lemma concatUnit_eqOn_left (γ₁ γ₂ : ℝ → M) :
    EqOn (concatUnit γ₁ γ₂) (fun t ↦ γ₁ (2 * t)) (Icc 0 (1 / 2)) := fun _ ht ↦ by
  dsimp only [concatUnit]; rw [ite_eq_left_iff]; exact fun h ↦ absurd ht.2 h

omit [TopologicalSpace M] in
private lemma concatUnit_eqOn_right (γ₁ γ₂ : ℝ → M) (hmeet : γ₁ 1 = γ₂ 0) :
    EqOn (concatUnit γ₁ γ₂) (fun t ↦ γ₂ (2 * t - 1)) (Icc (1 / 2) 1) := fun t ht ↦ by
  dsimp only [concatUnit]; split_ifs with h
  · have hhalf : t = 1 / 2 := le_antisymm h ht.1; subst hhalf; norm_num [hmeet]
  · rfl

private lemma isConeCurveOn_concatUnit {S : ∀ x : M, Set (TangentSpace I x)}
    (hpos : ∀ x : M, ∀ c : ℝ, 0 < c → ∀ v ∈ S x, c • v ∈ S x)
    {γ₁ γ₂ : ℝ → M} (hγ₁ : IsConeCurveOn I S γ₁ 0 1) (hγ₂ : IsConeCurveOn I S γ₂ 0 1)
    (hmeet : γ₁ 1 = γ₂ 0) : IsConeCurveOn I S (concatUnit γ₁ γ₂) 0 1 :=
  isConeCurveOn_trans
    (isConeCurveOn_congr (isConeCurveOn_comp_affine hpos (a := 0) (b := 1 / 2) (r := 2) (c := 0)
      two_pos (by convert hγ₁ using 2 <;> norm_num)) (by simpa using concatUnit_eqOn_left γ₁ γ₂))
    (isConeCurveOn_congr (isConeCurveOn_comp_affine hpos (a := 1 / 2) (b := 1) (r := 2) (c := -1)
      two_pos (by convert hγ₂ using 2 <;> norm_num))
      (by simpa [sub_eq_add_neg] using concatUnit_eqOn_right γ₁ γ₂ hmeet))

/-- Transitivity of `ConalLe` via concatenation of conal curves. -/
theorem ConalLe.trans {C : ConeField I M} (hC : C.IsPointedSolid) {x y z : M}
    (hxy : ConalLe C x y) (hyz : ConalLe C y z) : ConalLe C x z := by
  obtain ⟨γ₁, hγ₁, h₁0, h₁1⟩ := hxy; obtain ⟨γ₂, hγ₂, h₂0, h₂1⟩ := hyz
  refine ⟨concatUnit γ₁ γ₂, isConeCurveOn_concatUnit (fun x _ hc _ hv ↦ (hC x).1.smul_mem hc.le hv)
    hγ₁ hγ₂ (h₁1.trans h₂0.symm), by simp [concatUnit, h₁0], ?_⟩
  simp only [concatUnit, show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]; norm_num [h₂1]

/-- Transitivity of `ConalSLe` via concatenation of strictly conal curves. -/
theorem ConalSLe.trans {C : ConeField I M} (hC : C.IsPointedSolid) {x y z : M}
    (hxy : ConalSLe C x y) (hyz : ConalSLe C y z) : ConalSLe C x z := by
  obtain ⟨γ₁, hγ₁, h₁0, h₁1⟩ := hxy; obtain ⟨γ₂, hγ₂, h₂0, h₂1⟩ := hyz
  refine ⟨concatUnit γ₁ γ₂, isConeCurveOn_concatUnit (S := fun x ↦ interior (C.cone x))
    (fun x _ hc _ hv ↦ (hC x).smul_mem_interior hc hv) hγ₁ hγ₂ (h₁1.trans h₂0.symm),
    by simp [concatUnit, h₁0], ?_⟩
  simp only [concatUnit, show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]; norm_num [h₂1]

/-- Characterization of `ConalLe` via arbitrary nondegenerate intervals `[a, b]`. -/
theorem conalLe_iff_exists_isConalCurveOn {C : ConeField I M} (hC : C.IsPointedSolid) {x y : M} :
    ConalLe C x y ↔ ∃ (a b : ℝ) (γ : ℝ → M), a < b ∧ IsConalCurveOn C γ a b ∧ γ a = x ∧ γ b = y :=
  ⟨fun ⟨γ, hγ, h0, h1⟩ ↦ ⟨0, 1, γ, zero_lt_one, hγ, h0, h1⟩, fun ⟨_, _, γ, _, hγ, ha, hb⟩ ↦
    ⟨fun t ↦ γ ((_ - _) * t + _), hγ.reparam_unit hC, by simpa using ha, by simpa using hb⟩⟩

/-- Characterization of `ConalSLe` via arbitrary nondegenerate intervals `[a, b]`. -/
theorem conalSLe_iff_exists_isStrictlyConalCurveOn {C : ConeField I M} (hC : C.IsPointedSolid)
    {x y : M} :
    ConalSLe C x y ↔
      ∃ (a b : ℝ) (γ : ℝ → M), a < b ∧ IsStrictlyConalCurveOn C γ a b ∧ γ a = x ∧ γ b = y :=
  ⟨fun ⟨γ, hγ, h0, h1⟩ ↦ ⟨0, 1, γ, zero_lt_one, hγ, h0, h1⟩, fun ⟨_, _, γ, _, hγ, ha, hb⟩ ↦
    ⟨fun t ↦ γ ((_ - _) * t + _), hγ.reparam_unit hC, by simpa using ha, by simpa using hb⟩⟩

/-- A `C^1` map whose differential maps `C₁` into `C₂` preserves `ConalLe`. -/
theorem ConalLe.map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {C₁ : ConeField I M} {C₂ : ConeField J N} {f : M → N} (hf : ContMDiff I J 1 f)
    (hfmap : ∀ x : M, ∀ v ∈ C₁.cone x, mfderiv I J f x v ∈ C₂.cone (f x))
    {x y : M} (hxy : ConalLe C₁ x y) : ConalLe C₂ (f x) (f y) :=
  let ⟨γ, hγ, h0, h1⟩ := hxy; ⟨f ∘ γ, hγ.map hf hfmap, congrArg f h0, congrArg f h1⟩

/-- A `C^1` map whose differential maps `interior C₁` into `interior C₂` preserves `ConalSLe`. -/
theorem ConalSLe.map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {C₁ : ConeField I M} {C₂ : ConeField J N} {f : M → N} (hf : ContMDiff I J 1 f)
    (hfmap : ∀ x : M, ∀ v ∈ interior (C₁.cone x), mfderiv I J f x v ∈ interior (C₂.cone (f x)))
    {x y : M} (hxy : ConalSLe C₁ x y) : ConalSLe C₂ (f x) (f y) :=
  let ⟨γ, hγ, h0, h1⟩ := hxy; ⟨f ∘ γ, hγ.map hf hfmap, congrArg f h0, congrArg f h1⟩

section Openness

variable [IsManifold I 1 M] [I.Boundaryless]

omit [IsManifold I 1 M] in
private lemma exists_ball_extChartAt_symm_mem {x : M} {W : Set M} (hW : W ∈ 𝓝 x) :
    ∃ ρ > 0, ball (extChartAt I x x) ρ ⊆ (extChartAt I x).target ∧
      ∀ z ∈ ball (extChartAt I x x) ρ, (extChartAt I x).symm z ∈ W := by
  let e := extChartAt I x
  have htgt := (isOpen_extChartAt_target (I := I) x).mem_nhds (mem_extChartAt_target (I := I) x)
  have hW_pre : e.symm ⁻¹' W ∈ 𝓝 (e x) :=
    ((continuousOn_extChartAt_symm (I := I) x).continuousAt htgt).preimage_mem_nhds
      (by simpa [e] using hW)
  obtain ⟨ρ, hρ, hBρ⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem htgt hW_pre)
  exact ⟨ρ, hρ, fun z hz ↦ (hBρ hz).1, fun z hz ↦ (hBρ hz).2⟩

private lemma conalSLe_extChartAt_symm_of_segment {C : ConeField I M} (hsolid : C.IsPointedSolid)
    {x₀ : M} {B V : Set E} (hB_sub : B ⊆ (extChartAt I x₀).target)
    (hBV : ∀ z ∈ B, ∀ w ∈ V,
      (trivializationAt E (TangentSpace I) x₀).symmL ℝ ((extChartAt I x₀).symm z) w ∈
        interior (C.cone ((extChartAt I x₀).symm z)))
    {p q : E} (hseg : segment ℝ p q ⊆ B) {c : ℝ} (hc : 0 < c) (hq : c⁻¹ • (q - p) ∈ V) :
    ConalSLe C ((extChartAt I x₀).symm p) ((extChartAt I x₀).symm q) := by
  let e := extChartAt I x₀; let tr := trivializationAt E (TangentSpace I) x₀
  let L : ℝ → E := fun s ↦ p + s • (q - p)
  have hL_maps : MapsTo L (Icc 0 1) e.target := fun s hs ↦
    hB_sub (hseg (segment_eq_image' ℝ p q ▸ ⟨s, hs, rfl⟩))
  have he_symm_cont : ContMDiffOn 𝓘(ℝ, E) I 1 e.symm e.target :=
    contMDiffOn_extChartAt_symm (x := x₀)
  refine ⟨e.symm ∘ L, IsStrictlyConalCurveOn.of_contMDiffOn zero_lt_one
    (he_symm_cont.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffOn
      hL_maps) fun s hs ↦ ?_, by dsimp only [L]; simp [e], by dsimp only [L]; simp [e]⟩
  have hzB : L s ∈ B := hseg (segment_eq_image' ℝ p q ▸ ⟨s, hs, rfl⟩)
  have hz_tgt : L s ∈ e.target := hB_sub hzB
  have hL_deriv : HasDerivWithinAt L (q - p) (Icc 0 1) s := by
    simpa [L] using (((hasDerivAt_id s).smul_const (q - p)).const_add p).hasDerivWithinAt
  have he_diff : MDifferentiableAt 𝓘(ℝ, E) I e.symm (L s) :=
    ((he_symm_cont (L s) hz_tgt).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz_tgt)
  have hvel : curveVelocityWithin I (e.symm ∘ L) (Icc 0 1) s =
      tr.symmL ℝ (e.symm (L s)) (q - p) := by
    have htr : tr.symmL ℝ (e.symm (L s)) = mfderiv 𝓘(ℝ, E) I e.symm (L s) := by
      rw [TangentBundle.symmL_trivializationAt (by simpa [e] using e.map_target hz_tgt),
        e.right_inv hz_tgt, ModelWithCorners.range_eq_univ, mfderivWithin_univ]
    rw [htr]
    refine curveVelocityWithin_eq_of_hasMFDerivWithinAt ?_ (uniqueDiffOn_Icc zero_lt_one s hs)
    refine (he_diff.hasMFDerivAt.comp_hasMFDerivWithinAt s
      hL_deriv.hasFDerivWithinAt.hasMFDerivWithinAt).congr_mfderiv (ContinuousLinearMap.ext fun z ↦
        map_smul (mfderiv 𝓘(ℝ, E) I e.symm (L s)) (show ℝ from z) (q - p))
  rw [hvel, ← smul_inv_smul₀ hc.ne' (q - p), map_smul]
  exact (hsolid (e.symm (L s))).smul_mem_interior hc (hBV (L s) hzB _ hq)

private lemma exists_ball_prod_subset_interior_of_isLowerSemicontinuous {C : ConeField I M}
    (hC : C.IsLowerSemicontinuous) {x₀ : M} {v₀ : TangentSpace I x₀}
    (hv₀ : v₀ ∈ interior (C.cone x₀)) :
    ∃ ρ > 0, ∃ r > 0, ball (extChartAt I x₀ x₀) ρ ⊆ (extChartAt I x₀).target ∧
      ∀ z ∈ ball (extChartAt I x₀ x₀) ρ,
        ∀ w ∈ ball ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x₀ v₀) r,
          (trivializationAt E (TangentSpace I) x₀).symmL ℝ ((extChartAt I x₀).symm z) w ∈
            interior (C.cone ((extChartAt I x₀).symm z)) := by
  let e := extChartAt I x₀; let tr := trivializationAt E (TangentSpace I) x₀
  have hv₀' : tr.symmL ℝ x₀ (tr.continuousLinearMapAt ℝ x₀ v₀) ∈ interior (C.cone x₀) := by
    rwa [tr.symmL_continuousLinearMapAt (by simp [tr])]
  obtain ⟨U, V, hUopen, hVopen, hx₀U, hv₀V, -, hsub⟩ := hC.exists_isOpen_prod_subset hv₀'
  obtain ⟨ρ, hρ, hB_tgt, hBU⟩ := exists_ball_extChartAt_symm_mem (I := I) (hUopen.mem_nhds hx₀U)
  obtain ⟨r, hr, hBr⟩ := Metric.mem_nhds_iff.mp (hVopen.mem_nhds hv₀V)
  exact ⟨ρ, hρ, r, hr, hB_tgt, fun z hz w hw ↦ hsub (e.symm z) (hBU z hz) w (hBr hw)⟩

omit [IsManifold I 1 M] [I.Boundaryless] in
private lemma mem_ball_inv_smul_add_of_norm_lt {d y vE : E} {t r : ℝ} (ht : 0 < t)
    (hd : ‖d‖ < t * r / 2) (hy : t⁻¹ • y ∈ ball vE (r / 2)) : t⁻¹ • (y + d) ∈ ball vE r := by
  rw [mem_ball, dist_eq_norm] at hy ⊢
  have hnd : ‖t⁻¹ • d‖ < r / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    calc t⁻¹ * ‖d‖ < t⁻¹ * (t * r / 2) := mul_lt_mul_of_pos_left hd (inv_pos.mpr ht)
      _ = r / 2 := by field_simp
  calc ‖t⁻¹ • (y + d) - vE‖ = ‖(t⁻¹ • y - vE) + t⁻¹ • d‖ := by rw [smul_add]; abel_nf
    _ ≤ ‖t⁻¹ • y - vE‖ + ‖t⁻¹ • d‖ := norm_add_le _ _
    _ < r / 2 + r / 2 := add_lt_add hy hnd
    _ = r := add_halves r

omit [IsManifold I 1 M] [I.Boundaryless] in
private lemma extChartAt_source_inter_ball_mem_nhds (x₀ : M) {δ : ℝ} (hδ : 0 < δ) :
    (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' ball (extChartAt I x₀ x₀) δ ∈ 𝓝 x₀ :=
  Filter.inter_mem ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
    ((continuousAt_extChartAt (I := I) x₀).preimage_mem_nhds (Metric.ball_mem_nhds _ hδ))

private lemma exists_conalSLe_mem_nhds_aux {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hC : C.IsLowerSemicontinuous) {x : M} {v : TangentSpace I x}
    (hv : v ∈ interior (C.cone x)) {W : Set M} (hW : W ∈ 𝓝 x) (fwd : Bool) :
    ∃ y ∈ W, if fwd then ConalSLe C x y else ConalSLe C y x := by
  let e := extChartAt I x
  let vE : E := (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x v
  obtain ⟨ρ, hρ, r, hr, hB_tgt, hBV⟩ :=
    exists_ball_prod_subset_interior_of_isLowerSemicontinuous hC hv
  obtain ⟨ρ', hρ', _, hBW⟩ := exists_ball_extChartAt_symm_mem (I := I) hW
  let δ : ℝ := min ρ ρ'; let c : ℝ := δ / (2 * (‖vE‖ + 1))
  have hδ : 0 < δ := lt_min hρ hρ'; have hc : 0 < c := by positivity
  have hdist : ‖c • vE‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity : 0 < 2 * (‖vE‖ + 1))]; nlinarith [norm_nonneg vE, hδ]
  cases fwd
  · let p := e x - c • vE
    have hp_dist : dist p (e x) < δ := by simpa [p, dist_eq_norm, sub_sub_cancel_left] using hdist
    have hsle := conalSLe_extChartAt_symm_of_segment hsolid hB_tgt hBV
      ((convex_ball (e x) ρ).segment_subset (hp_dist.trans_le (min_le_left _ _)) (mem_ball_self hρ))
      hc (by simp only [p, sub_sub_cancel, inv_smul_smul₀ hc.ne']; exact mem_ball_self hr)
    rw [e.left_inv (mem_extChartAt_source x)] at hsle
    exact ⟨e.symm p, hBW p (hp_dist.trans_le (min_le_right _ _)), hsle⟩
  · let q := e x + c • vE
    have hq_dist : dist q (e x) < δ := by simpa [q, dist_eq_norm] using hdist
    have hsle := conalSLe_extChartAt_symm_of_segment hsolid hB_tgt hBV
      ((convex_ball (e x) ρ).segment_subset (mem_ball_self hρ) (hq_dist.trans_le (min_le_left _ _)))
      hc (by simp only [q, add_sub_cancel_left, inv_smul_smul₀ hc.ne']; exact mem_ball_self hr)
    rw [e.left_inv (mem_extChartAt_source x)] at hsle
    exact ⟨e.symm q, hBW q (hq_dist.trans_le (min_le_right _ _)), hsle⟩

/-- **Local forward strict-cone lemma**: for any `x : M`, `v ∈ interior (C.cone x)`, and
neighborhood `W` of `x`, there exists `y ∈ W` such that `ConalSLe C x y`. -/
theorem exists_conalSLe_mem_nhds_right {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hC : C.IsLowerSemicontinuous) {x : M} {v : TangentSpace I x}
    (hv : v ∈ interior (C.cone x)) {W : Set M} (hW : W ∈ 𝓝 x) :
    ∃ y ∈ W, ConalSLe C x y := exists_conalSLe_mem_nhds_aux hsolid hC hv hW true

/-- **Local backward strict-cone lemma**: for any `x : M`, `v ∈ interior (C.cone x)`, and
neighborhood `W` of `x`, there exists `y ∈ W` such that `ConalSLe C y x`. -/
theorem exists_conalSLe_mem_nhds_left {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hC : C.IsLowerSemicontinuous) {x : M} {v : TangentSpace I x}
    (hv : v ∈ interior (C.cone x)) {W : Set M} (hW : W ∈ 𝓝 x) :
    ∃ y ∈ W, ConalSLe C y x := exists_conalSLe_mem_nhds_aux hsolid hC hv hW false

private lemma eventually_conalSLe_right_of_conalSLe {C : ConeField I M}
    (hsolid : C.IsPointedSolid) (hC : C.IsLowerSemicontinuous) {x y : M}
    (hxy : ConalSLe C x y) : ∀ᶠ z in 𝓝 y, ConalSLe C x z := by
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := hxy; subst hγ1
  have hγ_copy := hγ; obtain ⟨k, τ, hτ0, hτlast, hτlt, hpieces⟩ := hγ
  let u := τ (Fin.last k).castSucc
  have hu0 : 0 ≤ u := hτ0 ▸ (Fin.strictMono_iff_lt_succ.mpr hτlt).monotone (Fin.zero_le _)
  have hu1 : u < 1 := by simpa [u, Fin.succ_last, hτlast] using hτlt (Fin.last k)
  have hpiece : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc u 1) := by
    simpa [u, Fin.succ_last, hτlast] using (hpieces (Fin.last k)).1
  have hv₁ : curveVelocityWithin I γ (Icc u 1) 1 ∈ interior (C.cone (γ 1)) := by
    have hv := (hpieces (Fin.last k)).2 1
      (by rw [Fin.succ_last, hτlast]; exact right_mem_Icc.mpr hu1.le)
    rwa [Fin.succ_last, hτlast] at hv
  let e := extChartAt I (γ 1)
  let v₁E := (trivializationAt E (TangentSpace I) (γ 1)).continuousLinearMapAt ℝ (γ 1)
    (curveVelocityWithin I γ (Icc u 1) 1)
  obtain ⟨ρ, hρ, r, hr, hB_tgt, hBV⟩ :=
    exists_ball_prod_subset_interior_of_isLowerSemicontinuous hC hv₁
  have hcont := hpiece.continuousOn 1 (right_mem_Icc.mpr hu1.le)
  have hγ_nhds : ∀ᶠ s in 𝓝[<] (1 : ℝ), γ s ∈ e.source ∧ e (γ s) ∈ ball (e (γ 1)) (ρ / 2) :=
    nhdsWithin_Ico_eq_nhdsLT hu1 ▸ nhdsWithin_mono 1 Ico_subset_Icc_self
      (hcont (extChartAt_source_inter_ball_mem_nhds (I := I) (γ 1) (half_pos hρ)))
  have hderiv_e : HasDerivWithinAt (e ∘ γ) v₁E (Icc u 1) 1 := by
    dsimp only [v₁E]; rw [TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]
    exact hasDerivWithinAt_extChartAt_comp_curve (hasMFDerivWithinAt_curveVelocityWithin
      (hpiece.mdifferentiableOn one_ne_zero 1 (right_mem_Icc.mpr hu1.le)))
  have htend_slope :
      Tendsto (fun s : ℝ ↦ (1 - s)⁻¹ • (e (γ 1) - e (γ s))) (𝓝[<] (1 : ℝ)) (𝓝 v₁E) := by
    refine ((hasDerivWithinAt_iff_tendsto_slope.mp hderiv_e).mono_left
      (nhdsWithin_Ico_eq_nhdsLT hu1 ▸ nhdsWithin_mono 1 fun _ hs ↦
        ⟨Ico_subset_Icc_self hs, hs.2.ne⟩)).congr' (Eventually.of_forall fun s ↦ ?_)
    dsimp only [slope, vsub_eq_sub, Function.comp_apply]
    rw [← neg_sub (1 : ℝ) s, inv_neg, neg_smul, ← smul_neg, neg_sub]
  have hgt_u : ∀ᶠ s in 𝓝[<] (1 : ℝ), u < s ∧ s < 1 :=
    Filter.Eventually.and (nhdsWithin_le_nhds (Ioi_mem_nhds hu1)) eventually_mem_nhdsWithin
  obtain ⟨s, ⟨hus, hs1⟩, ⟨hs_src, hs_ball⟩, hs_slope⟩ :=
    (hgt_u.and (hγ_nhds.and (htend_slope (Metric.ball_mem_nhds v₁E (half_pos hr))))).exists
  have hs0 : 0 < s := lt_of_le_of_lt hu0 hus; have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hxs : ConalSLe C x (γ s) := (conalSLe_iff_exists_isStrictlyConalCurveOn hsolid).mpr
    ⟨0, s, γ, hs0, hγ_copy.mono le_rfl hs0 hs1.le, hγ0, rfl⟩
  filter_upwards [extChartAt_source_inter_ball_mem_nhds (I := I) (γ 1)
    (lt_min (half_pos hρ) (show 0 < (1 - s) * r / 2 by positivity))] with z hz
  have hz_dist : dist (e z) (e (γ 1)) < min (ρ / 2) ((1 - s) * r / 2) := mem_ball.mp hz.2
  have hseg := (convex_ball (e (γ 1)) ρ).segment_subset (lt_trans hs_ball (half_lt_self hρ))
    (hz_dist.trans_le ((min_le_left _ _).trans (half_lt_self hρ).le))
  have hmem := mem_ball_inv_smul_add_of_norm_lt (d := e z - e (γ 1)) h1s
    (by simpa [dist_eq_norm] using hz_dist.trans_le (min_le_right _ _)) hs_slope
  rw [sub_add_sub_cancel'] at hmem
  have hsle := conalSLe_extChartAt_symm_of_segment hsolid hB_tgt hBV hseg h1s hmem
  rw [e.left_inv hs_src, e.left_inv hz.1] at hsle; exact hxs.trans hsolid hsle

private lemma exists_midpoint_eventually_conalSLe_left {C : ConeField I M}
    (hsolid : C.IsPointedSolid) (hC : C.IsLowerSemicontinuous) {x y : M}
    (hxy : ConalSLe C x y) :
    ∃ m : M, (∀ᶠ w in 𝓝 x, ConalSLe C w m) ∧ ConalSLe C m y := by
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := hxy; subst hγ0
  have hγ_copy := hγ; obtain ⟨k, τ, hτ0, hτlast, hτlt, hpieces⟩ := hγ
  let u := τ 1; have hu0 : 0 < u := by simpa [hτ0] using hτlt 0
  have hu1 : u ≤ 1 := hτlast ▸ (Fin.strictMono_iff_lt_succ.mpr hτlt).monotone (Fin.le_last _)
  have hpiece : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 u) := by
    simpa [u, Fin.castSucc_zero, hτ0] using (hpieces 0).1
  have hv₀ : curveVelocityWithin I γ (Icc 0 u) 0 ∈ interior (C.cone (γ 0)) := by
    have hv := (hpieces 0).2 0 (by rw [Fin.castSucc_zero, hτ0]; exact left_mem_Icc.mpr hu0.le)
    rwa [Fin.castSucc_zero, hτ0] at hv
  let e := extChartAt I (γ 0)
  let v₀E := (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0)
    (curveVelocityWithin I γ (Icc 0 u) 0)
  obtain ⟨ρ, hρ, r, hr, hB_tgt, hBV⟩ :=
    exists_ball_prod_subset_interior_of_isLowerSemicontinuous hC hv₀
  have hcont := hpiece.continuousOn 0 (left_mem_Icc.mpr hu0.le)
  have hγ_nhds : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ e.source ∧ e (γ s) ∈ ball (e (γ 0)) (ρ / 2) :=
    nhdsWithin_Ioc_eq_nhdsGT hu0 ▸ nhdsWithin_mono 0 Ioc_subset_Icc_self
      (hcont (extChartAt_source_inter_ball_mem_nhds (I := I) (γ 0) (half_pos hρ)))
  have hderiv_e : HasDerivWithinAt (e ∘ γ) v₀E (Icc 0 u) 0 := by
    dsimp only [v₀E]; rw [TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]
    exact hasDerivWithinAt_extChartAt_comp_curve (hasMFDerivWithinAt_curveVelocityWithin
      (hpiece.mdifferentiableOn one_ne_zero 0 (left_mem_Icc.mpr hu0.le)))
  have htend_slope : Tendsto (fun s : ℝ ↦ s⁻¹ • (e (γ s) - e (γ 0))) (𝓝[>] (0 : ℝ)) (𝓝 v₀E) :=
    ((hasDerivWithinAt_iff_tendsto_slope.mp hderiv_e).mono_left
      (nhdsWithin_Ioc_eq_nhdsGT hu0 ▸ nhdsWithin_mono 0 fun _ hs ↦
        ⟨Ioc_subset_Icc_self hs, hs.1.ne'⟩)).congr'
      (Eventually.of_forall fun _ ↦ by simp [slope, vsub_eq_sub])
  have hlt_u : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s < u :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iio_mem_nhds hu0))
  obtain ⟨s, ⟨hs0, hsu⟩, ⟨hs_src, hs_ball⟩, hs_slope⟩ :=
    (hlt_u.and (hγ_nhds.and (htend_slope (Metric.ball_mem_nhds v₀E (half_pos hr))))).exists
  have hs1 : s < 1 := lt_of_lt_of_le hsu hu1
  refine ⟨γ s, ?_, (conalSLe_iff_exists_isStrictlyConalCurveOn hsolid).mpr
    ⟨s, 1, γ, hs1, hγ_copy.mono hs0.le hs1 le_rfl, rfl, hγ1⟩⟩
  filter_upwards [extChartAt_source_inter_ball_mem_nhds (I := I) (γ 0)
    (lt_min (half_pos hρ) (show 0 < s * r / 2 by positivity))] with w hw
  have hw_dist : dist (e w) (e (γ 0)) < min (ρ / 2) (s * r / 2) := mem_ball.mp hw.2
  have hseg := (convex_ball (e (γ 0)) ρ).segment_subset
    (hw_dist.trans_le ((min_le_left _ _).trans (half_lt_self hρ).le))
    (lt_trans hs_ball (half_lt_self hρ))
  have hmem := mem_ball_inv_smul_add_of_norm_lt (d := e (γ 0) - e w) hs0
    (by rw [norm_sub_rev, ← dist_eq_norm]; exact hw_dist.trans_le (min_le_right _ _)) hs_slope
  rw [sub_add_sub_cancel] at hmem
  have hsle := conalSLe_extChartAt_symm_of_segment hsolid hB_tgt hBV hseg hs0 hmem
  rwa [e.left_inv hw.1, e.left_inv hs_src] at hsle

/-- **Openness of the strict conal relation**: for a pointed solid lower semicontinuous cone
field `C` on a boundaryless `C^1` manifold `M`, `{(x, y) : M × M | ConalSLe C x y}` is open. -/
theorem isOpen_conalSLe_of_isLowerSemicontinuous {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hC : C.IsLowerSemicontinuous) : IsOpen {p : M × M | ConalSLe C p.1 p.2} := by
  rw [isOpen_iff_mem_nhds]; rintro ⟨x, y⟩ hxy
  obtain ⟨m, hleft, hmy⟩ := exists_midpoint_eventually_conalSLe_left hsolid hC hxy
  have hright := eventually_conalSLe_right_of_conalSLe hsolid hC hmy
  rw [nhds_prod_eq]
  filter_upwards [hleft.prod_inl (𝓝 y), hright.prod_inr (𝓝 x)] with p hpm hmp
  exact hpm.trans hsolid hmp

/-- **Openness of the strict conal relation** for a continuous pointed solid cone field `C`. -/
theorem isOpen_conalSLe {C : ConeField I M} (hsolid : C.IsPointedSolid) (hC : C.IsContinuous) :
    IsOpen {p : M × M | ConalSLe C p.1 p.2} :=
  isOpen_conalSLe_of_isLowerSemicontinuous hsolid hC.isLowerSemicontinuous

/-- Product-neighborhood formulation of openness of `ConalSLe`. -/
theorem exists_nhds_conalSLe_of_conalSLe {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hC : C.IsContinuous) {x y : M} (hxy : ConalSLe C x y) :
    ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
      ∀ x' ∈ U, ∀ y' ∈ V, ConalSLe C x' y' := by
  have hopen := isOpen_conalSLe hsolid hC; rw [isOpen_prod_iff] at hopen
  obtain ⟨U, V, hU, hV, hxU, hyV, hsub⟩ := hopen x y hxy
  exact ⟨U, V, hU, hV, hxU, hyV, fun x' hx' y' hy' ↦ hsub (mk_mem_prod hx' hy')⟩

end Openness

end ConalOrder

/-! ### Part 5: Global orderability, local order convexity, closedness, and quasi-closedness -/

section OrderabilityAndQuasiClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace ConeField

/-- A cone field `C` on `M` is *globally orderable* if `ConalLe C` is antisymmetric. -/
def IsGloballyOrderable (C : ConeField I M) : Prop :=
  ∀ ⦃x y : M⦄, ConalLe C x y → ConalLe C y x → x = y
@[simp, grind =] theorem isGloballyOrderable_iff {C : ConeField I M} :
    C.IsGloballyOrderable ↔ ∀ ⦃x y : M⦄, ConalLe C x y → ConalLe C y x → x = y := Iff.rfl

/-- A cone field `C` on `M` has a *locally order-convex* conal order if every point admits a
neighborhood basis of order-convex neighborhoods (`a, b ∈ V` and `a ≤_M z ≤_M b` imply `z ∈ V`). -/
def IsLocallyOrderConvex (C : ConeField I M) : Prop :=
  ∀ x : M, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧
    ∀ ⦃a b z : M⦄, a ∈ V → b ∈ V → ConalLe C a z → ConalLe C z b → z ∈ V
@[simp, grind =] theorem isLocallyOrderConvex_iff {C : ConeField I M} :
    C.IsLocallyOrderConvex ↔
      ∀ x : M, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧
        ∀ ⦃a b z : M⦄, a ∈ V → b ∈ V → ConalLe C a z → ConalLe C z b → z ∈ V := Iff.rfl

/-- The conal order of `C` is *closed* if `{(x, y) : M × M | ConalLe C x y}` is closed. -/
def IsClosedConalOrder (C : ConeField I M) : Prop := IsClosed {p : M × M | ConalLe C p.1 p.2}
@[simp, grind =] theorem isClosedConalOrder_iff {C : ConeField I M} :
    C.IsClosedConalOrder ↔ IsClosed {p : M × M | ConalLe C p.1 p.2} := Iff.rfl

/-- The conal order of `C` is *quasi-closed* if whenever `u n → x`, `v n → y` in `M` and
`ConalSLe C (u n) (v n)` for all `n : ℕ`, we have `ConalLe C x y`. -/
def IsQuasiClosedConalOrder (C : ConeField I M) : Prop :=
  ∀ ⦃x y : M⦄ ⦃u v : ℕ → M⦄,
    Tendsto u atTop (𝓝 x) → Tendsto v atTop (𝓝 y) → (∀ n : ℕ, ConalSLe C (u n) (v n)) →
      ConalLe C x y
@[simp, grind =] theorem isQuasiClosedConalOrder_iff {C : ConeField I M} :
    C.IsQuasiClosedConalOrder ↔
      ∀ ⦃x y : M⦄ ⦃u v : ℕ → M⦄,
        Tendsto u atTop (𝓝 x) → Tendsto v atTop (𝓝 y) → (∀ n : ℕ, ConalSLe C (u n) (v n)) →
          ConalLe C x y := Iff.rfl

/-- Preorder on `M` induced by a pointed solid cone field `C`. -/
@[instance_reducible] def preorder (C : ConeField I M) (hC : C.IsPointedSolid) : Preorder M where
  le := ConalLe C; le_refl := conalLe_refl hC; le_trans _ _ _ := ConalLe.trans hC

/-- Partial order on `M` induced by a globally orderable pointed solid cone field `C`. -/
@[instance_reducible] def partialOrder (C : ConeField I M) (hC : C.IsPointedSolid)
    (hord : C.IsGloballyOrderable) : PartialOrder M where
  le := ConalLe C; lt := ConalLt C; le_refl := conalLe_refl hC
  le_trans _ _ _ := ConalLe.trans hC; le_antisymm _ _ h₁ h₂ := hord h₁ h₂
  lt_iff_le_not_ge x y := by
    rw [conalLt_iff]
    exact ⟨fun ⟨hxy, hne⟩ ↦ ⟨hxy, fun hyx ↦ hne (hord hxy hyx)⟩,
      fun ⟨hxy, hnot⟩ ↦ ⟨hxy, fun h ↦ hnot (h ▸ conalLe_refl hC x)⟩⟩

/-- Every closed conal order is quasi-closed. -/
theorem IsClosedConalOrder.isQuasiClosedConalOrder {C : ConeField I M}
    (hC : C.IsClosedConalOrder) : C.IsQuasiClosedConalOrder := fun _ _ _ _ hu hv huv ↦
  hC.mem_of_tendsto (hu.prodMk_nhds hv) (Eventually.of_forall fun n ↦ (huv n).conalLe)

/-- Right-limit specialization of quasi-closedness. -/
theorem IsQuasiClosedConalOrder.conalLe_of_tendsto_right {C : ConeField I M}
    (hC : C.IsQuasiClosedConalOrder) {x y : M} {v : ℕ → M} (hv : Tendsto v atTop (𝓝 y))
    (hxv : ∀ n : ℕ, ConalSLe C x (v n)) : ConalLe C x y := hC tendsto_const_nhds hv hxv

/-- Left-limit specialization of quasi-closedness. -/
theorem IsQuasiClosedConalOrder.conalLe_of_tendsto_left {C : ConeField I M}
    (hC : C.IsQuasiClosedConalOrder) {x y : M} {u : ℕ → M} (hu : Tendsto u atTop (𝓝 x))
    (huy : ∀ n : ℕ, ConalSLe C (u n) y) : ConalLe C x y := hC hu tendsto_const_nhds huy

/-- On a boundaryless `C^1` manifold modeled on a nontrivial normed space, if `C` is pointed solid,
lower semicontinuous, and globally orderable, then `ConalSLe C x y` implies `x ≠ y`. -/
theorem IsGloballyOrderable.ne_of_conalSLe [IsManifold I 1 M] [I.Boundaryless] [Nontrivial E]
    {C : ConeField I M} (hsolid : C.IsPointedSolid) (hLSC : C.IsLowerSemicontinuous)
    (hord : C.IsGloballyOrderable) {x y : M} (hxy : ConalSLe C x y) : x ≠ y := by
  rintro rfl
  have hopen := isOpen_conalSLe_of_isLowerSemicontinuous hsolid hLSC; rw [isOpen_prod_iff] at hopen
  obtain ⟨U, V, hU, hV, hxU, hxV, hsub⟩ := hopen x x hxy; let e := extChartAt I x
  obtain ⟨ρ, hρ, hB_tgt, hBUV⟩ :=
    exists_ball_extChartAt_symm_mem (I := I) ((hU.inter hV).mem_nhds ⟨hxU, hxV⟩)
  obtain ⟨w, hw0⟩ := exists_ne (0 : E); let t : ℝ := ρ / (2 * ‖w‖); have ht : 0 < t := by positivity
  let q : E := e x + t • w
  have hq_ball : q ∈ ball (e x) ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * ‖w‖)]
    nlinarith [norm_pos_iff.mpr hw0]
  have hz_ne : e.symm q ≠ x := fun hzx ↦ by
    have hez := congrArg e hzx; rw [e.right_inv (hB_tgt hq_ball)] at hez
    exact hw0 ((smul_eq_zero.mp (by simpa [q] using congrArg (· - e x) hez)).resolve_left ht.ne')
  exact hz_ne (hord (hsub (mk_mem_prod (hBUV q hq_ball).1 hxV)).conalLe
    (hsub (mk_mem_prod hxU (hBUV q hq_ball).2)).conalLe)

/-- Irreflexivity of `ConalSLe` under global orderability. -/
theorem IsGloballyOrderable.not_conalSLe_self [IsManifold I 1 M] [I.Boundaryless] [Nontrivial E]
    {C : ConeField I M} (hsolid : C.IsPointedSolid) (hLSC : C.IsLowerSemicontinuous)
    (hord : C.IsGloballyOrderable) (x : M) : ¬ ConalSLe C x x :=
  fun h ↦ hord.ne_of_conalSLe hsolid hLSC h rfl

/-- Under global orderability, `ConalSLe C x y` implies `ConalLt C x y`. -/
theorem IsGloballyOrderable.conalLt_of_conalSLe [IsManifold I 1 M] [I.Boundaryless] [Nontrivial E]
    {C : ConeField I M} (hsolid : C.IsPointedSolid) (hLSC : C.IsLowerSemicontinuous)
    (hord : C.IsGloballyOrderable) {x y : M} (hxy : ConalSLe C x y) : ConalLt C x y :=
  ⟨hxy.conalLe, hord.ne_of_conalSLe hsolid hLSC hxy⟩

end ConeField

end OrderabilityAndQuasiClosed

/-! ### Part 6: Positive and negative witnesses -/

noncomputable section Witnesses

private lemma isUpperSemicontinuous_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsClosed K) : (ConeField.const K).IsUpperSemicontinuous := by
  rw [ConeField.isUpperSemicontinuous_iff]
  change IsClosed ((fun p : TangentBundle 𝓘(ℝ, E) E ↦
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E) p).2) ⁻¹' K)
  exact hK.preimage (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous)

private lemma isLowerSemicontinuous_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) : (ConeField.const K).IsLowerSemicontinuous := by
  rw [ConeField.isLowerSemicontinuous_iff]
  change IsOpen ((fun p : TangentBundle 𝓘(ℝ, E) E ↦
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E) p).2) ⁻¹' interior K)
  exact isOpen_interior.preimage
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous)

/-- The standard nonnegative orthant cone in `EuclideanSpace ℝ (Fin 2)`. -/
def nonnegOrthantCone : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 ≤ v i}
@[simp, grind =] theorem mem_nonnegOrthantCone_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ nonnegOrthantCone ↔ ∀ i : Fin 2, 0 ≤ v i := Iff.rfl

/-- Characterization of the interior of `nonnegOrthantCone`. -/
theorem interior_nonnegOrthantCone :
    interior nonnegOrthantCone = {v : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < v i} := by
  refine subset_antisymm (fun v hv i ↦ ?_) (interior_maximal (fun _ hv i ↦ (hv i).le) ?_)
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior v hv
    let w : EuclideanSpace ℝ (Fin 2) := v - (r / 2) • EuclideanSpace.single i 1
    have hw_ball : w ∈ ball v r := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr), EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
      exact half_lt_self hr
    have hwi : 0 ≤ w i := interior_subset (hball hw_ball) i
    simp only [w, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply, ↓reduceIte, mul_one] at hwi; linarith
  · rw [show {v : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < v i} =
      ⋂ i : Fin 2, {v | 0 < v i} by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)

/-- `nonnegOrthantCone` is a closed convex pointed solid cone. -/
theorem isClosedConvexPointedSolidCone_nonnegOrthant :
    IsClosedConvexPointedSolidCone nonnegOrthantCone := by
  refine ⟨⟨?_, fun _ hx _ hy _ _ ha hb _ i ↦ add_nonneg (mul_nonneg ha (hx i))
      (mul_nonneg hb (hy i)), fun _ ↦ le_rfl, fun _ hc _ hv i ↦ mul_nonneg hc (hv i),
    fun v hv hnv ↦ by ext i; exact le_antisymm (neg_nonneg.mp (hnv i)) (hv i)⟩,
    ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun _ ↦ 1), by
      rw [interior_nonnegOrthantCone]; intro _; norm_num⟩⟩
  rw [show nonnegOrthantCone = ⋂ i : Fin 2, {v | 0 ≤ v i} by ext; simp]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)

/-- Positive witness: the constant nonnegative-orthant cone field on `EuclideanSpace ℝ (Fin 2)`. -/
def nonnegOrthantConeField :
    ConeField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  ConeField.const nonnegOrthantCone
@[simp] theorem nonnegOrthantConeField_cone (x : EuclideanSpace ℝ (Fin 2)) :
    nonnegOrthantConeField.cone x = nonnegOrthantCone := rfl

/-- `nonnegOrthantConeField` is a pointed solid cone field. -/
theorem isPointedSolid_nonnegOrthantConeField : nonnegOrthantConeField.IsPointedSolid :=
  fun _ ↦ isClosedConvexPointedSolidCone_nonnegOrthant

/-- `nonnegOrthantConeField` is a continuous cone field. -/
theorem isContinuous_nonnegOrthantConeField : nonnegOrthantConeField.IsContinuous :=
  ⟨isUpperSemicontinuous_const isClosedConvexPointedSolidCone_nonnegOrthant.1.isClosed,
    isLowerSemicontinuous_const nonnegOrthantCone⟩

private lemma deriv_proj_comp_curve {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s t : ℝ}
    (hpiece : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 γ (Icc s t)) (j : Fin 2) :
    DifferentiableOn ℝ (EuclideanSpace.proj j ∘ γ) (interior (Icc s t)) ∧
      ∀ r ∈ interior (Icc s t), deriv (EuclideanSpace.proj j ∘ γ) r =
        EuclideanSpace.proj j
          (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ (Icc s t) r) := by
  let proj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hderiv : ∀ r ∈ Icc s t, HasDerivWithinAt (proj ∘ γ) (proj (derivWithin γ (Icc s t) r))
      (Icc s t) r := fun r hr ↦ by
    have hmf := TauCeti.Manifold.hasMFDerivWithinAt_curveVelocityWithin
      (hpiece.mdifferentiableOn one_ne_zero r hr)
    rw [TauCeti.Manifold.curveVelocityWithin_eq_derivWithin] at hmf
    exact proj.hasFDerivAt.comp_hasDerivWithinAt r
      (hasDerivWithinAt_iff_hasFDerivWithinAt.mpr hmf.hasFDerivWithinAt)
  refine ⟨fun r hr ↦ (hderiv r (interior_subset hr)).differentiableWithinAt.mono interior_subset,
    fun r hr ↦ ?_⟩
  rw [((hderiv r (interior_subset hr)).hasDerivAt
    (mem_nhds_iff.mpr ⟨interior (Icc s t), interior_subset, isOpen_interior, hr⟩)).deriv,
    TauCeti.Manifold.curveVelocityWithin_eq_derivWithin]

private lemma line_curveVelocityWithin (x y : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun s ↦ x + s • (y - x)) (Icc 0 1) t = y - x := by
  have hd : HasDerivWithinAt (fun s ↦ x + s • (y - x)) ((1 : ℝ) • (y - x)) (Icc 0 1) t :=
    (((hasDerivAt_id t).smul_const (y - x)).const_add x).hasDerivWithinAt
  rw [one_smul] at hd; rw [TauCeti.Manifold.curveVelocityWithin_eq_derivWithin,
    hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]

/-- Characterization of `ConalLe` for `nonnegOrthantConeField`. -/
theorem conalLe_nonnegOrthantConeField_iff {x y : EuclideanSpace ℝ (Fin 2)} :
    ConalLe nonnegOrthantConeField x y ↔ ∀ i : Fin 2, x i ≤ y i := by
  refine ⟨fun ⟨γ, hγ, h0, h1⟩ j ↦ ?_, fun hxy ↦ ⟨fun t ↦ x + t • (y - x),
    IsConalCurveOn.of_contMDiffOn zero_lt_one
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffOn fun t ht ↦ ?_,
    by simp, by simp⟩⟩
  · subst h0 h1
    refine hγ.induction_on (P := fun s t ↦ (γ s) j ≤ (γ t) j) (fun s t hst hpiece hvel ↦ ?_)
      (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
    obtain ⟨hdiff, hderiv⟩ := deriv_proj_comp_curve hpiece j
    exact (monotoneOn_of_deriv_nonneg (convex_Icc s t)
      ((EuclideanSpace.proj j).continuous.comp_continuousOn hpiece.continuousOn) hdiff
      fun r hr ↦ by rw [hderiv r hr]; exact hvel r (interior_subset hr) j)
      (left_mem_Icc.mpr hst.le) (right_mem_Icc.mpr hst.le) hst.le
  · rw [nonnegOrthantConeField_cone, line_curveVelocityWithin x y ht]
    exact fun i ↦ sub_nonneg.mpr (hxy i)

/-- Characterization of `ConalSLe` for `nonnegOrthantConeField`. -/
theorem conalSLe_nonnegOrthantConeField_iff {x y : EuclideanSpace ℝ (Fin 2)} :
    ConalSLe nonnegOrthantConeField x y ↔ ∀ i : Fin 2, x i < y i := by
  refine ⟨fun ⟨γ, hγ, h0, h1⟩ j ↦ ?_, fun hxy ↦ ⟨fun t ↦ x + t • (y - x),
    IsStrictlyConalCurveOn.of_contMDiffOn zero_lt_one
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffOn fun t ht ↦ ?_,
    by simp, by simp⟩⟩
  · subst h0 h1
    refine hγ.induction_on (P := fun s t ↦ (γ s) j < (γ t) j) (fun s t hst hpiece hvel ↦ ?_)
      (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
    obtain ⟨_, hderiv⟩ := deriv_proj_comp_curve hpiece j
    exact (strictMonoOn_of_deriv_pos (convex_Icc s t)
      ((EuclideanSpace.proj j).continuous.comp_continuousOn hpiece.continuousOn) fun r hr ↦ by
        rw [hderiv r hr]
        have hmem : _ ∈ interior nonnegOrthantCone := hvel r (interior_subset hr)
        rw [interior_nonnegOrthantCone] at hmem; exact hmem j)
      (left_mem_Icc.mpr hst.le) (right_mem_Icc.mpr hst.le) hst
  · rw [nonnegOrthantConeField_cone, line_curveVelocityWithin x y ht]
    change y - x ∈ interior nonnegOrthantCone
    rw [interior_nonnegOrthantCone]; exact fun i ↦ sub_pos.mpr (hxy i)

/-- `nonnegOrthantConeField` is globally orderable. -/
theorem isGloballyOrderable_nonnegOrthantConeField :
    nonnegOrthantConeField.IsGloballyOrderable := fun _ _ hxy hyx ↦ by
  rw [conalLe_nonnegOrthantConeField_iff] at hxy hyx; ext i; exact le_antisymm (hxy i) (hyx i)

/-- `nonnegOrthantConeField` has a closed conal order. -/
theorem isClosedConalOrder_nonnegOrthantConeField :
    nonnegOrthantConeField.IsClosedConalOrder := by
  rw [ConeField.isClosedConalOrder_iff, show {p : EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) | ConalLe nonnegOrthantConeField p.1 p.2} =
      ⋂ i : Fin 2, {p | p.1 i ≤ p.2 i} by ext; simp [conalLe_nonnegOrthantConeField_iff]]
  exact isClosed_iInter fun i ↦ isClosed_le
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp continuous_fst)
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp continuous_snd)

/-- `nonnegOrthantConeField` has a quasi-closed conal order. -/
theorem isQuasiClosedConalOrder_nonnegOrthantConeField :
    nonnegOrthantConeField.IsQuasiClosedConalOrder :=
  isClosedConalOrder_nonnegOrthantConeField.isQuasiClosedConalOrder

/-- `nonnegOrthantConeField` has a locally order-convex conal order. -/
theorem isLocallyOrderConvex_nonnegOrthantConeField :
    nonnegOrthantConeField.IsLocallyOrderConvex := by
  intro x U hU; obtain ⟨r, hr, hBr⟩ := Metric.mem_nhds_iff.mp hU
  let V : Set (EuclideanSpace ℝ (Fin 2)) := {z | ∀ i : Fin 2, |z i - x i| < r / 2}
  have hVopen : IsOpen V := by
    rw [show V = ⋂ i : Fin 2, {z | |z i - x i| < r / 2} by ext; simp [V]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt
      (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).sub continuous_const).abs) continuous_const
  refine ⟨V, hVopen.mem_nhds fun i ↦ by simpa using half_pos hr, fun z hz ↦ hBr ?_,
    fun a b z ha hb haz hzb i ↦ ?_⟩
  · rw [mem_ball, dist_eq_norm]
    have hcoord : ∀ j : Fin 2, ‖(z - x) j‖ ^ 2 < (r / 2) ^ 2 := fun j ↦ by
      rw [Real.norm_eq_abs, PiLp.sub_apply]
      nlinarith [hz j, sq_abs (z j - x j), abs_nonneg (z j - x j)]
    have hsq : ‖z - x‖ ^ 2 < r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; nlinarith [hcoord 0, hcoord 1]
    nlinarith [norm_nonneg (z - x)]
  · rw [conalLe_nonnegOrthantConeField_iff] at haz hzb; rw [abs_lt]
    exact ⟨by linarith [(abs_lt.mp (ha i)).1, haz i], by linarith [(abs_lt.mp (hb i)).2, hzb i]⟩

/-- The constant diagonal vector field `(1, 1)` is a strict smooth cone section of
`nonnegOrthantConeField`. -/
theorem isStrictSection_nonnegOrthantConeField_const :
    nonnegOrthantConeField.IsStrictSection
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun _ ↦ 1)) := by
  refine ⟨contMDiff_vectorSpace_iff_contDiff.2 contDiff_const, fun _ ↦ ?_⟩
  change _ ∈ interior nonnegOrthantCone; rw [interior_nonnegOrthantCone]; intro _; norm_num

/-- Negative witness 1 (non-pointed cone): the closed half-space `{v | 0 ≤ v 0}`. -/
def nonnegHalfSpaceCone : Set (EuclideanSpace ℝ (Fin 2)) := {v | 0 ≤ v 0}
/-- The half-space cone field on `EuclideanSpace ℝ (Fin 2)`. -/
def nonnegHalfSpaceConeField :
    ConeField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  ConeField.const nonnegHalfSpaceCone

/-- `nonnegHalfSpaceCone` fails pointedness. -/
theorem not_isClosedConvexPointedCone_nonnegHalfSpace :
    ¬ IsClosedConvexPointedCone nonnegHalfSpaceCone := fun h ↦ by
  let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
  have hv0 := h.eq_zero_of_neg_mem (x := v) (by simp [nonnegHalfSpaceCone, v])
    (by simp [nonnegHalfSpaceCone, v])
  simpa [v] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hv0

/-- `nonnegHalfSpaceConeField` is not a pointed solid cone field. -/
theorem not_isPointedSolid_nonnegHalfSpaceConeField :
    ¬ nonnegHalfSpaceConeField.IsPointedSolid :=
  fun h ↦ not_isClosedConvexPointedCone_nonnegHalfSpace (h 0).1

/-- Negative witness 2 (non-globally-orderable continuous pointed solid cone field): the forward
cone field on the circle `AddCircle (1 : ℝ)`. -/
def circleForwardConeField : ConeField 𝓘(ℝ) (AddCircle (1 : ℝ)) where
  cone _ := (Set.Ici (0 : ℝ) : Set ℝ)

private lemma circle_trivializationAt_symmL_apply (x₀ x : AddCircle (1 : ℝ))
    (hx : x ∈ (chartAt ℝ x₀).source) (v : ℝ) :
    (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) x₀).symmL ℝ x v = (v : TangentSpace 𝓘(ℝ) x) := by
  have h1 : (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) x₀).symmL ℝ x =
      mfderiv 𝓘(ℝ) 𝓘(ℝ) (extChartAt 𝓘(ℝ) x₀).symm (extChartAt 𝓘(ℝ) x₀ x) := by
    rw [TangentBundle.symmL_trivializationAt hx, ModelWithCorners.range_eq_univ,
      mfderivWithin_univ]
  exact (DFunLike.congr_fun h1 v).trans (DFunLike.congr_fun
    (AddCircle.mfderiv_extChartAt_symm x₀
      ((extChartAt 𝓘(ℝ) x₀).map_source (by simpa using hx))) v)

/-- `circleForwardConeField` is a pointed solid cone field. -/
theorem isPointedSolid_circleForwardConeField : circleForwardConeField.IsPointedSolid := fun _ ↦ by
  change IsClosedConvexPointedSolidCone (Set.Ici (0 : ℝ))
  rw [isClosedConvexPointedSolidCone_iff_isSolidCone, isSolidCone_iff]
  exact ⟨isProperConvexCone_Ici, ⟨1, by simp⟩⟩

/-- `circleForwardConeField` is continuous on the circle `AddCircle (1 : ℝ)`. -/
theorem isContinuous_circleForwardConeField : circleForwardConeField.IsContinuous := by
  constructor
  · rw [ConeField.isUpperSemicontinuous_iff_trivialization]; intro x₀
    let t := trivializationAt ℝ (TangentSpace 𝓘(ℝ)) x₀
    have heq : {p : t.target | t.symmL ℝ p.val.1 p.val.2 ∈ circleForwardConeField.cone p.val.1} =
        {p : t.target | 0 ≤ p.val.2} := by
      ext ⟨⟨x, v⟩, hx⟩
      have hsrc : x ∈ (chartAt ℝ x₀).source := by
        simpa only [t, TangentBundle.trivializationAt_baseSet] using t.mem_target.mp hx
      simp only [Set.mem_ofPred_eq]; change t.symmL ℝ x v ∈ Set.Ici (0 : ℝ) ↔ 0 ≤ v
      rw [circle_trivializationAt_symmL_apply x₀ x hsrc v]; rfl
    rw [heq]; exact isClosed_le continuous_const (continuous_snd.comp continuous_subtypeVal)
  · rw [ConeField.isLowerSemicontinuous_iff, isOpen_iff_mem_nhds]; intro p hp
    change (p.snd : ℝ) ∈ interior (Set.Ici (0 : ℝ)) at hp
    let t := trivializationAt ℝ (TangentSpace 𝓘(ℝ)) p.proj; have hpsrc : p ∈ t.source := by simp [t]
    have htriv_snd : ∀ q ∈ t.source, (t q).2 = (q.snd : ℝ) := fun q hq ↦ by
      have hqb : q.proj ∈ t.baseSet := t.mem_source.mp hq
      have hsymm := (circle_trivializationAt_symmL_apply p.proj q.proj
        (by simpa only [t, TangentBundle.trivializationAt_baseSet] using hqb) (t q).2).symm
      rwa [t.symmL_apply hqb, t.symm_proj_apply q hqb] at hsymm
    have hpre := (t.continuousOn.isOpen_inter_preimage t.open_source
      (t.open_target.inter (isOpen_Ioi.preimage continuous_snd))).mem_nhds
      ⟨hpsrc, t.map_source hpsrc, by
        rw [mem_preimage, htriv_snd p hpsrc, ← interior_Ici]; exact hp⟩
    refine mem_of_superset hpre fun q hq ↦ ?_
    change (q.snd : ℝ) ∈ interior (Set.Ici (0 : ℝ))
    rw [interior_Ici, ← htriv_snd q hq.1]; exact hq.2.2
/-- Every point on `AddCircle (1 : ℝ)` reaches itself via a strictly conal closed curve. -/
theorem conalSLe_circleForwardConeField_self :
    ConalSLe circleForwardConeField (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) := by
  let γ : ℝ → AddCircle (1 : ℝ) := fun t ↦ (t : AddCircle (1 : ℝ))
  refine ⟨γ, IsStrictlyConalCurveOn.of_contMDiffOn zero_lt_one
    (AddCircle.contMDiff_coe (1 : ℝ) 1).contMDiffOn fun t ht ↦ ?_,
    by simp [γ], by simp [γ, AddCircle.coe_period]⟩
  have hmf := (AddCircle.hasMFDerivAt_coe (1 : ℝ) t).hasMFDerivWithinAt (s := Icc 0 1)
  change TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ) γ (Icc 0 1) t ∈ interior (Set.Ici (0 : ℝ))
  rw [TauCeti.Manifold.curveVelocityWithin_apply,
    hmf.mfderivWithin (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt, interior_Ici]
  exact zero_lt_one
/-- `circleForwardConeField` is not globally orderable. -/
theorem not_isGloballyOrderable_circleForwardConeField :
    ¬ circleForwardConeField.IsGloballyOrderable := fun hord ↦
  hord.not_conalSLe_self isPointedSolid_circleForwardConeField
    isContinuous_circleForwardConeField.isLowerSemicontinuous 0
    conalSLe_circleForwardConeField_self
end Witnesses
end Manifold
end
