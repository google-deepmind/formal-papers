/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetStratification
public import PaperLib.Analysis.PolyhedralSteklovRegularity.TraceCompactness
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Bounded Lipschitz Polyhedra and Fractional Hilbertian Sobolev Scales

Bounded Lipschitz polyhedral domains and canonical fractional boundary and domain Hilbertian
Sobolev scales `H^\sigma(\partial\Omega)` (`0 < \sigma < 1`) and `H^{1+s}(\Omega)` (`0 \le s \le 1`)
on `TauCeti.IsConvexPolyhedron`, `Set.IsLipschitzDomain`, `TauCeti.W1p`, `TauCeti.Wkp`, and
`TauCeti.W1p.frontierTrace`.

## Main declarations
* `PaperLib.IsCompactPolyhedronUnion`, `PaperLib.IsBoundedLipschitzPolyhedron`, `PaperLib.openRect`,
  `PaperLib.unitSquareOpens`, `PaperLib.isBoundedLipschitzPolyhedron_lShapedPolygon`,
  `PaperLib.not_isBoundedLipschitzPolyhedron_univ`.
* `PaperLib.frontierSurfaceMeasure`, `PaperLib.boundarySlobodeckijEnergy`,
  `PaperLib.MemBoundaryHsScale`, `PaperLib.boundaryHsScaleSeminorm`, `PaperLib.boundaryHsScaleNorm`,
  `PaperLib.domainH1PlusSEnergy`, `PaperLib.MemDomainHsScale`, `PaperLib.domainHsScaleNorm`,
  `PaperLib.norm_le_domainHsScaleNorm`, `PaperLib.memDomainHsScale_const`,
  `PaperLib.domainHsScaleNorm_const`.
* `PaperLib.exists_nonzero_const_memDomainHsScale_unitSquareOpens`, `PaperLib.halfSpace2D`,
  `PaperLib.exists_not_memBoundaryHsScale_half_halfSpace2D`, `PaperLib.unitIntervalOpens`,
  `PaperLib.slobodeckijIntegral_fst_unitSquareOpens_eq_top`,
  `PaperLib.exists_memDomainHsScale_slobodeckijIntegral_eq_top_unitSquareOpens`,
  `PaperLib.exists_not_memDomainHsScale_one_unitIntervalOpens`.
-/

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace PaperLib

/-! ### Finite compact polyhedral unions and bounded Lipschitz polyhedra -/

section CompactPolyhedronUnion
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- A subset `K` is a finite union of compact `TauCeti.IsConvexPolyhedron` pieces. -/
public def IsCompactPolyhedronUnion (K : Set V) : Prop :=
  ∃ (m : ℕ) (P : Fin m → Set V), (∀ i, IsConvexPolyhedron (P i) ∧ IsCompact (P i)) ∧ K = ⋃ i, P i

/-- Definitional characterization of `PaperLib.IsCompactPolyhedronUnion`. -/
@[grind =] public theorem isCompactPolyhedronUnion_iff {K : Set V} : IsCompactPolyhedronUnion K ↔
    ∃ (m : ℕ) (P : Fin m → Set V),
      (∀ i, IsConvexPolyhedron (P i) ∧ IsCompact (P i)) ∧ K = ⋃ i, P i := Iff.rfl

/-- Every finite union of compact convex polyhedra is compact. -/
public theorem IsCompactPolyhedronUnion.isCompact {K : Set V} (hK : IsCompactPolyhedronUnion K) :
    IsCompact K := by rcases hK with ⟨_, _, hP, rfl⟩; exact isCompact_iUnion fun i ↦ (hP i).2

/-- Every finite union of compact convex polyhedra in a Hausdorff space is closed. -/
public theorem IsCompactPolyhedronUnion.isClosed [T2Space V] {K : Set V}
    (hK : IsCompactPolyhedronUnion K) : IsClosed K := hK.isCompact.isClosed

/-- The empty set is a finite union of compact convex polyhedra. -/
public theorem isCompactPolyhedronUnion_empty : IsCompactPolyhedronUnion (∅ : Set V) :=
  ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩

/-- A single compact convex polyhedron satisfies `PaperLib.IsCompactPolyhedronUnion`. -/
public theorem isCompactPolyhedronUnion_of_isCompact_isConvexPolyhedron {P : Set V}
    (hP : IsConvexPolyhedron P) (hc : IsCompact P) : IsCompactPolyhedronUnion P :=
  ⟨1, fun _ ↦ P, fun _ ↦ ⟨hP, hc⟩, by ext x; simp⟩

/-- The union of two finite compact polyhedral unions is a finite compact polyhedral union. -/
public theorem IsCompactPolyhedronUnion.union {K₁ K₂ : Set V} (h₁ : IsCompactPolyhedronUnion K₁)
    (h₂ : IsCompactPolyhedronUnion K₂) : IsCompactPolyhedronUnion (K₁ ∪ K₂) := by
  rcases h₁ with ⟨m₁, P₁, hP₁, rfl⟩; rcases h₂ with ⟨m₂, P₂, hP₂, rfl⟩
  refine ⟨m₁ + m₂, Fin.append P₁ P₂, fun i ↦ Fin.addCases
    (fun j ↦ by simpa [Fin.append_left] using hP₁ j)
    (fun j ↦ by simpa [Fin.append_right] using hP₂ j) i, ?_⟩
  ext x; simp only [mem_union, mem_iUnion]
  exact ⟨fun h ↦ h.elim (fun ⟨j, hj⟩ ↦ ⟨Fin.castAdd m₂ j, by simpa [Fin.append_left] using hj⟩)
      (fun ⟨j, hj⟩ ↦ ⟨Fin.natAdd m₁ j, by simpa [Fin.append_right] using hj⟩),
    fun ⟨i, hi⟩ ↦ Fin.addCases (fun j hj ↦ Or.inl ⟨j, by simpa [Fin.append_left] using hj⟩)
      (fun j hj ↦ Or.inr ⟨j, by simpa [Fin.append_right] using hj⟩) i hi⟩
end CompactPolyhedronUnion

section CompactPolyhedronUnionIsometry
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Finite compact polyhedral unions are preserved by affine isometries between normed spaces. -/
public theorem IsCompactPolyhedronUnion.image_affineIsometryEquiv (S : X ≃ᵃⁱ[ℝ] Y) {K : Set X}
    (hK : IsCompactPolyhedronUnion K) : IsCompactPolyhedronUnion (S '' K) := by
  rcases hK with ⟨m, P, hP, rfl⟩
  refine ⟨m, fun i ↦ S '' P i, fun i ↦ ⟨?_, (hP i).2.image S.continuous⟩, image_iUnion⟩
  dsimp only
  rw [show S '' P i = S.symm ⁻¹' P i by
    ext y; exact ⟨fun ⟨_, hx, hxy⟩ ↦ by simpa [← hxy] using hx, fun hy ↦ ⟨S.symm y, hy, by simp⟩⟩]
  exact (hP i).1.preimage S.symm.toContinuousAffineEquiv.toContinuousAffineMap

/-- Exact invariance of `PaperLib.IsCompactPolyhedronUnion` under affine isometries. -/
@[simp] public theorem isCompactPolyhedronUnion_image_iff (S : X ≃ᵃⁱ[ℝ] Y) {K : Set X} :
    IsCompactPolyhedronUnion (S '' K) ↔ IsCompactPolyhedronUnion K :=
  ⟨fun h ↦ (show S.symm '' (S '' K) = K by ext x; simp) ▸ h.image_affineIsometryEquiv S.symm,
    fun h ↦ h.image_affineIsometryEquiv S⟩
end CompactPolyhedronUnionIsometry

section BoundedLipschitzPolyhedronAPI
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set (WithLp 2 (ℝ × E))}

/-- A **bounded Lipschitz polyhedron** is a connected bounded Lipschitz domain whose closure is a
finite union of compact convex polyhedra. -/
public def IsBoundedLipschitzPolyhedron (Ω : Set (WithLp 2 (ℝ × E))) : Prop :=
  IsConnected Ω ∧ IsBounded Ω ∧ Ω.IsLipschitzDomain E ∧ IsCompactPolyhedronUnion (closure Ω)

/-- Definitional characterization of `PaperLib.IsBoundedLipschitzPolyhedron`. -/
@[grind =] public theorem isBoundedLipschitzPolyhedron_iff : IsBoundedLipschitzPolyhedron Ω ↔
    IsConnected Ω ∧ IsBounded Ω ∧ Ω.IsLipschitzDomain E ∧ IsCompactPolyhedronUnion (closure Ω) :=
  Iff.rfl

section Accessors
variable (h : IsBoundedLipschitzPolyhedron Ω)
include h
/-- A bounded Lipschitz polyhedron is connected. -/
public theorem IsBoundedLipschitzPolyhedron.isConnected : IsConnected Ω := h.1

/-- A bounded Lipschitz polyhedron is preconnected. -/
public theorem IsBoundedLipschitzPolyhedron.isPreconnected : IsPreconnected Ω := h.1.isPreconnected

/-- A bounded Lipschitz polyhedron is nonempty. -/
public theorem IsBoundedLipschitzPolyhedron.nonempty : Ω.Nonempty := h.1.nonempty

/-- A bounded Lipschitz polyhedron is open. -/
public theorem IsBoundedLipschitzPolyhedron.isOpen : IsOpen Ω := h.2.2.1.isOpen

/-- A bounded Lipschitz polyhedron is bounded. -/
public theorem IsBoundedLipschitzPolyhedron.isBounded : IsBounded Ω := h.2.1

/-- A bounded Lipschitz polyhedron is a Lipschitz domain. -/
public theorem IsBoundedLipschitzPolyhedron.isLipschitzDomain : Ω.IsLipschitzDomain E := h.2.2.1

/-- The closure of a bounded Lipschitz polyhedron is a finite union of compact convex polyhedra. -/
public theorem IsBoundedLipschitzPolyhedron.isCompactPolyhedronUnion_closure :
    IsCompactPolyhedronUnion (closure Ω) := h.2.2.2

/-- Every bounded Lipschitz polyhedron admits a uniform Lipschitz boundary constant `L`. -/
public theorem IsBoundedLipschitzPolyhedron.exists_isLipschitzDomainWith :
    ∃ L : ℝ≥0, Ω.IsLipschitzDomainWith L :=
  h.isLipschitzDomain.exists_isLipschitzDomainWith <|
    h.isCompactPolyhedronUnion_closure.isCompact.of_isClosed_subset isClosed_frontier
      frontier_subset_closure
end Accessors

/-- Bounded Lipschitz polyhedra are preserved under Euclidean rigid motions. -/
public theorem IsBoundedLipschitzPolyhedron.image_affineIsometryEquiv
    (S : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (h : IsBoundedLipschitzPolyhedron Ω) :
    IsBoundedLipschitzPolyhedron (S '' Ω) :=
  ⟨h.isConnected.image S S.continuous.continuousOn, S.isometry.lipschitzWith.isBounded_image h.2.1,
    (Set.isLipschitzDomain_image_iff S).2 h.isLipschitzDomain,
    (S.toHomeomorph.image_closure Ω).symm ▸
      h.isCompactPolyhedronUnion_closure.image_affineIsometryEquiv S⟩

/-- Exact invariance of `PaperLib.IsBoundedLipschitzPolyhedron` under Euclidean rigid motions. -/
@[simp] public theorem isBoundedLipschitzPolyhedron_image_iff
    (S : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) :
    IsBoundedLipschitzPolyhedron (S '' Ω) ↔ IsBoundedLipschitzPolyhedron Ω :=
  ⟨fun h ↦ (show S.symm '' (S '' Ω) = Ω by ext x; simp) ▸ h.image_affineIsometryEquiv S.symm,
    fun h ↦ h.image_affineIsometryEquiv S⟩

/-- The whole space `\mathbb{R} \times E` is not a finite union of compact convex polyhedra. -/
public theorem not_isCompactPolyhedronUnion_univ :
    ¬ IsCompactPolyhedronUnion (univ : Set (WithLp 2 (ℝ × E))) := fun h ↦ by
  have : Nontrivial (WithLp 2 (ℝ × E)) := ⟨⟨WithLp.toLp 2 (1, 0), 0, fun h0 ↦ by
    have h1 := congrArg (fun x : WithLp 2 (ℝ × E) ↦ x.fst) h0; simp at h1⟩⟩
  exact NormedSpace.unbounded_univ ℝ (WithLp 2 (ℝ × E)) h.isCompact.isBounded

/-- The whole space `\mathbb{R} \times E` is not a bounded Lipschitz polyhedron. -/
public theorem not_isBoundedLipschitzPolyhedron_univ :
    ¬ IsBoundedLipschitzPolyhedron (univ : Set (WithLp 2 (ℝ × E))) := fun h ↦
  not_isCompactPolyhedronUnion_univ <|
    (closure_univ (X := WithLp 2 (ℝ × E))) ▸ h.isCompactPolyhedronUnion_closure
end BoundedLipschitzPolyhedronAPI

/-! ### Concrete planar polygonal witnesses -/

section PlanarWitnesses

/-- The open axis-aligned planar rectangle `(x₀, x₁) × (y₀, y₁)` in `WithLp 2 (ℝ × ℝ)`. -/
public def openRect (x₀ x₁ y₀ y₁ : ℝ) : Set (WithLp 2 (ℝ × ℝ)) :=
  {x | x₀ < x.fst ∧ x.fst < x₁ ∧ y₀ < x.snd ∧ x.snd < y₁}

/-- Pointwise membership in `PaperLib.openRect`. -/
@[grind =] public theorem mem_openRect_iff {x₀ x₁ y₀ y₁ : ℝ} {x : WithLp 2 (ℝ × ℝ)} :
    x ∈ openRect x₀ x₁ y₀ y₁ ↔ x₀ < x.fst ∧ x.fst < x₁ ∧ y₀ < x.snd ∧ x.snd < y₁ := Iff.rfl

private lemma openRect_eq_preimage (x₀ x₁ y₀ y₁ : ℝ) :
    openRect x₀ x₁ y₀ y₁ = (WithLp.homeomorphProd 2 ℝ ℝ) ⁻¹' (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁) := by
  ext x; simp only [mem_openRect_iff, mem_preimage, mem_prod, mem_Ioo, and_assoc]; rfl

/-- Every open axis-aligned rectangle `openRect x₀ x₁ y₀ y₁` is open. -/
public theorem isOpen_openRect (x₀ x₁ y₀ y₁ : ℝ) : IsOpen (openRect x₀ x₁ y₀ y₁) :=
  openRect_eq_preimage x₀ x₁ y₀ y₁ ▸
    (isOpen_Ioo.prod isOpen_Ioo).preimage (WithLp.homeomorphProd 2 ℝ ℝ).continuous

/-- Every open axis-aligned rectangle `openRect x₀ x₁ y₀ y₁` is convex. -/
public theorem convex_openRect (x₀ x₁ y₀ y₁ : ℝ) : Convex ℝ (openRect x₀ x₁ y₀ y₁) :=
  (show openRect x₀ x₁ y₀ y₁ =
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toLinearMap ⁻¹' (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁) by
    ext x; simp only [mem_openRect_iff, mem_preimage, mem_prod, mem_Ioo, and_assoc]; rfl) ▸
    ((convex_Ioo x₀ x₁).prod (convex_Ioo y₀ y₁)).linear_preimage _

/-- Every open axis-aligned rectangle `openRect x₀ x₁ y₀ y₁` is bounded. -/
public theorem isBounded_openRect (x₀ x₁ y₀ y₁ : ℝ) : IsBounded (openRect x₀ x₁ y₀ y₁) :=
  openRect_eq_preimage x₀ x₁ y₀ y₁ ▸ (WithLp.prod_antilipschitzWith_ofLp 2 ℝ ℝ).isBounded_preimage
    ((isBounded_Ioo x₀ x₁).prod (isBounded_Ioo y₀ y₁))

/-- The closure of a nonempty open rectangle `(x₀, x₁) × (y₀, y₁)` is `[x₀, x₁] × [y₀, y₁]`. -/
public theorem closure_openRect {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    closure (openRect x₀ x₁ y₀ y₁) =
      {x : WithLp 2 (ℝ × ℝ) | x₀ ≤ x.fst ∧ x.fst ≤ x₁ ∧ y₀ ≤ x.snd ∧ x.snd ≤ y₁} := by
  rw [openRect_eq_preimage, ← (WithLp.homeomorphProd 2 ℝ ℝ).preimage_closure, closure_prod_eq,
    closure_Ioo hx.ne, closure_Ioo hy.ne]
  ext x; simp only [mem_preimage, mem_prod, mem_Icc, mem_ofPred_eq, and_assoc]; rfl

/-- The closure of a nonempty open rectangle is a compact convex polyhedral union. -/
public theorem isCompactPolyhedronUnion_closure_openRect {x₀ x₁ y₀ y₁ : ℝ}
    (hx : x₀ < x₁) (hy : y₀ < y₁) :
    IsCompactPolyhedronUnion (closure (openRect x₀ x₁ y₀ y₁)) := by
  rw [closure_openRect hx hy]
  let q := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
  let p₁ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp q).toContinuousAffineMap
  let p₂ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp q).toContinuousAffineMap
  let c (a : ℝ) := ContinuousAffineMap.const ℝ (WithLp 2 (ℝ × ℝ)) a
  refine isCompactPolyhedronUnion_of_isCompact_isConvexPolyhedron ?_ ?_
  · rw [show {x : WithLp 2 (ℝ × ℝ) | x₀ ≤ x.fst ∧ x.fst ≤ x₁ ∧ y₀ ≤ x.snd ∧ x.snd ≤ y₁} =
        {x | (c x₀ - p₁) x ≤ 0} ∩ ({x | (p₁ - c x₁) x ≤ 0} ∩
        ({x | (c y₀ - p₂) x ≤ 0} ∩ {x | (p₂ - c y₁) x ≤ 0})) by
      ext x; simp only [mem_ofPred_eq, mem_inter_iff, ContinuousAffineMap.sub_apply, c,
        ContinuousAffineMap.coe_const, Function.const_apply, sub_nonpos]; rfl]
    exact (isConvexPolyhedron_setOf_le _).inter <| (isConvexPolyhedron_setOf_le _).inter <|
      (isConvexPolyhedron_setOf_le _).inter (isConvexPolyhedron_setOf_le _)
  · rw [show {x : WithLp 2 (ℝ × ℝ) | x₀ ≤ x.fst ∧ x.fst ≤ x₁ ∧ y₀ ≤ x.snd ∧ x.snd ≤ y₁} =
        (WithLp.homeomorphProd 2 ℝ ℝ) ⁻¹' (Icc x₀ x₁ ×ˢ Icc y₀ y₁) by
      ext x; simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_Icc, and_assoc]; rfl]
    exact (WithLp.homeomorphProd 2 ℝ ℝ).isCompact_preimage.2 (isCompact_Icc.prod isCompact_Icc)

/-- Every nonempty open rectangle `(x₀, x₁) × (y₀, y₁)` is a bounded Lipschitz polyhedron. -/
public theorem isBoundedLipschitzPolyhedron_openRect {x₀ x₁ y₀ y₁ : ℝ}
    (hx : x₀ < x₁) (hy : y₀ < y₁) :
    IsBoundedLipschitzPolyhedron (openRect x₀ x₁ y₀ y₁) :=
  ⟨⟨⟨WithLp.toLp 2 ((x₀ + x₁) / 2, (y₀ + y₁) / 2), by
      simp only [mem_openRect_iff, WithLp.toLp_fst, WithLp.toLp_snd]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩,
    (convex_openRect x₀ x₁ y₀ y₁).isPreconnected⟩, isBounded_openRect x₀ x₁ y₀ y₁,
    (convex_openRect x₀ x₁ y₀ y₁).isLipschitzDomain (isOpen_openRect x₀ x₁ y₀ y₁),
    isCompactPolyhedronUnion_closure_openRect hx hy⟩

/-- The open unit square `(0, 1)²` in `WithLp 2 (ℝ × ℝ)` bundled as an `Opens` set. -/
public def unitSquareOpens : Opens (WithLp 2 (ℝ × ℝ)) := ⟨openRect 0 1 0 1, isOpen_openRect 0 1 0 1⟩

/-- The underlying set of `PaperLib.unitSquareOpens` is `openRect 0 1 0 1`. -/
@[simp, grind =] public theorem unitSquareOpens_coe :
    (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) = openRect 0 1 0 1 := by rfl

/-- The open unit square is a bounded Lipschitz polyhedron. -/
public theorem isBoundedLipschitzPolyhedron_unitSquareOpens :
    IsBoundedLipschitzPolyhedron (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) :=
  isBoundedLipschitzPolyhedron_openRect zero_lt_one zero_lt_one

/-- The open unit square is convex. -/
public theorem convex_unitSquareOpens : Convex ℝ (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) :=
  convex_openRect 0 1 0 1

private lemma lShapedPolygon_eq_union_openRect :
    lShapedPolygon = openRect (-1) 0 (-1) 1 ∪ openRect (-1) 1 (-1) 0 := by
  ext x; simp only [mem_lShapedPolygon_iff, mem_union, mem_openRect_iff]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ h5.elim (fun h ↦ Or.inl ⟨h1, h, h3, h4⟩)
      (fun h ↦ Or.inr ⟨h1, h2, h3, h⟩),
    fun h ↦ h.elim (fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2.trans zero_lt_one, h3, h4, Or.inl h2⟩)
      (fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4.trans zero_lt_one, Or.inr h4⟩)⟩

/-- The non-convex L-shaped polygon `lShapedPolygon` is connected. -/
public theorem isConnected_lShapedPolygon : IsConnected lShapedPolygon := by
  rw [lShapedPolygon_eq_union_openRect]
  have h1 := (isBoundedLipschitzPolyhedron_openRect (x₀ := -1) (x₁ := 0) (y₀ := -1) (y₁ := 1)
    (by norm_num) (by norm_num)).isConnected
  have h2 := (isBoundedLipschitzPolyhedron_openRect (x₀ := -1) (x₁ := 1) (y₀ := -1) (y₁ := 0)
    (by norm_num) (by norm_num)).isConnected
  exact ⟨h1.nonempty.mono subset_union_left, h1.isPreconnected.union'
    ⟨WithLp.toLp 2 (-1 / 2, -1 / 2), by simp [mem_openRect_iff]; norm_num⟩ h2.isPreconnected⟩

/-- The closure of `lShapedPolygon` is `[-1, 1]² \ (0, 1]²`. -/
public theorem closure_lShapedPolygon : closure lShapedPolygon = {x : WithLp 2 (ℝ × ℝ) |
    -1 ≤ x.fst ∧ x.fst ≤ 1 ∧ -1 ≤ x.snd ∧ x.snd ≤ 1 ∧ (x.fst ≤ 0 ∨ x.snd ≤ 0)} := by
  rw [lShapedPolygon_eq_union_openRect, closure_union,
    closure_openRect (by norm_num) (by norm_num), closure_openRect (by norm_num) (by norm_num)]
  ext x; simp only [mem_union, mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim (fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2.trans zero_le_one, h3, h4, Or.inl h2⟩)
      (fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4.trans zero_le_one, Or.inr h4⟩),
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ h5.elim (fun h ↦ Or.inl ⟨h1, h, h3, h4⟩)
      (fun h ↦ Or.inr ⟨h1, h2, h3, h⟩)⟩

/-- The closure of `lShapedPolygon` is a finite union of two compact convex rectangles. -/
public theorem isCompactPolyhedronUnion_closure_lShapedPolygon :
    IsCompactPolyhedronUnion (closure lShapedPolygon) := by
  rw [lShapedPolygon_eq_union_openRect, closure_union]
  exact (isCompactPolyhedronUnion_closure_openRect (by norm_num) (by norm_num)).union
    (isCompactPolyhedronUnion_closure_openRect (by norm_num) (by norm_num))

/-- The non-convex L-shaped polygon `lShapedPolygon` is a bounded Lipschitz polyhedron. -/
public theorem isBoundedLipschitzPolyhedron_lShapedPolygon :
    IsBoundedLipschitzPolyhedron lShapedPolygon :=
  ⟨isConnected_lShapedPolygon, isBounded_lShapedPolygon, isLipschitzDomain_lShapedPolygon,
    isCompactPolyhedronUnion_closure_lShapedPolygon⟩
end PlanarWitnesses

/-! ### Canonical boundary surface measure and fractional boundary Sobolev scale -/

section BoundarySobolevScale
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Canonical boundary surface measure `\mathcal{H}^{\dim E} \llcorner \partial\Omega`. -/
public abbrev frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))) :
    Measure (WithLp 2 (ℝ × E)) :=
  (μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict (frontier Ω)

section ExplicitBoundary
variable (Ω : Set (WithLp 2 (ℝ × E))) (σ : ℝ)
/-- Gagliardo--Slobodeckij fractional boundary energy in `[0, \infty]` for `0 < \sigma < 1`. -/
public def boundarySlobodeckijEnergy (_hσ0 : 0 < σ) (_hσ1 : σ < 1)
    (g : WithLp 2 (ℝ × E) → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, (∫⁻ y, ENNReal.ofReal ((g x - g y) ^ 2 / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ))
    ∂frontierSurfaceMeasure Ω) ∂frontierSurfaceMeasure Ω

/-- Explicit definition of `PaperLib.boundarySlobodeckijEnergy`. -/
public theorem boundarySlobodeckijEnergy_def (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (g : WithLp 2 (ℝ × E) → ℝ) :
    boundarySlobodeckijEnergy Ω σ hσ0 hσ1 g = ∫⁻ x, (∫⁻ y, ENNReal.ofReal
      ((g x - g y) ^ 2 / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ))
      ∂frontierSurfaceMeasure Ω) ∂frontierSurfaceMeasure Ω := by rfl

/-- Every constant function has zero boundary Slobodeckij energy. -/
@[simp] public theorem boundarySlobodeckijEnergy_const (hσ0 : 0 < σ) (hσ1 : σ < 1) (c : ℝ) :
    boundarySlobodeckijEnergy Ω σ hσ0 hσ1 (fun _ ↦ c) = 0 := by
  rw [boundarySlobodeckijEnergy_def]; simp

/-- The zero function has zero boundary Slobodeckij energy. -/
@[simp] public theorem boundarySlobodeckijEnergy_zero (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    boundarySlobodeckijEnergy Ω σ hσ0 hσ1 0 = 0 := boundarySlobodeckijEnergy_const Ω σ hσ0 hσ1 0

/-- Quadratic homogeneity of `PaperLib.boundarySlobodeckijEnergy` under scalar multiplication. -/
public theorem boundarySlobodeckijEnergy_smul (hσ0 : 0 < σ) (hσ1 : σ < 1) (c : ℝ)
    (g : WithLp 2 (ℝ × E) → ℝ) :
    boundarySlobodeckijEnergy Ω σ hσ0 hσ1 (c • g) =
      ENNReal.ofReal (c ^ 2) * boundarySlobodeckijEnergy Ω σ hσ0 hσ1 g := by
  rw [boundarySlobodeckijEnergy_def, boundarySlobodeckijEnergy_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg c)]; congr 1; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Membership predicate `g \in H^\sigma(\partial\Omega)` (`0 < \sigma < 1`) asserting finite
Slobodeckij energy. -/
public def MemBoundaryHsScale (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (g : Lp ℝ 2 (frontierSurfaceMeasure Ω)) : Prop :=
  boundarySlobodeckijEnergy Ω σ hσ0 hσ1 g ≠ ⊤

/-- Fractional boundary Slobodeckij seminorm `[g]_{H^\sigma(\partial\Omega)}`
(`0 < \sigma < 1`). -/
public def boundaryHsScaleSeminorm (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (g : Lp ℝ 2 (frontierSurfaceMeasure Ω)) : ℝ :=
  Real.sqrt (boundarySlobodeckijEnergy Ω σ hσ0 hσ1 g).toReal

/-- Fractional boundary Slobodeckij norm `(\|g\|_{L^2}^2 + [g]_{H^\sigma}^2)^{1/2}`
(`0 < \sigma < 1`). -/
public def boundaryHsScaleNorm (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (g : Lp ℝ 2 (frontierSurfaceMeasure Ω)) : ℝ :=
  Real.sqrt (‖g‖ ^ 2 + (boundarySlobodeckijEnergy Ω σ hσ0 hσ1 g).toReal)
end ExplicitBoundary

/-- Almost-everywhere congruence of `PaperLib.boundarySlobodeckijEnergy`. -/
public theorem boundarySlobodeckijEnergy_congr_ae {Ω : Set (WithLp 2 (ℝ × E))} {σ : ℝ}
    {hσ0 : 0 < σ} {hσ1 : σ < 1}
    {g₁ g₂ : WithLp 2 (ℝ × E) → ℝ} (h : g₁ =ᵐ[frontierSurfaceMeasure Ω] g₂) :
    boundarySlobodeckijEnergy Ω σ hσ0 hσ1 g₁ = boundarySlobodeckijEnergy Ω σ hσ0 hσ1 g₂ := by
  refine lintegral_congr_ae ?_; filter_upwards [h] with x hx
  refine lintegral_congr_ae ?_; filter_upwards [h] with y hy; rw [hx, hy]

section ImplicitBoundary
variable {Ω : Set (WithLp 2 (ℝ × E))} {σ : ℝ} {hσ0 : 0 < σ} {hσ1 : σ < 1}
  {g : Lp ℝ 2 (frontierSurfaceMeasure Ω)}
/-- Definitional characterization of `PaperLib.MemBoundaryHsScale`. -/
@[grind =] public theorem memBoundaryHsScale_iff :
    MemBoundaryHsScale Ω σ hσ0 hσ1 g ↔ boundarySlobodeckijEnergy Ω σ hσ0 hσ1 g ≠ ⊤ := Iff.rfl

/-- `H^\sigma(\partial\Omega)` membership is closed under scalar multiplication. -/
public theorem MemBoundaryHsScale.smul (hg : MemBoundaryHsScale Ω σ hσ0 hσ1 g) (c : ℝ) :
    MemBoundaryHsScale Ω σ hσ0 hσ1 (c • g) := by
  rw [memBoundaryHsScale_iff, boundarySlobodeckijEnergy_congr_ae (Lp.coeFn_smul c g),
    boundarySlobodeckijEnergy_smul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg

/-- Every boundary `L^2` class equal a.e. to a constant lies in `H^\sigma(\partial\Omega)`
(`0 < \sigma < 1`). -/
public theorem memBoundaryHsScale_of_ae_eq_const {c : ℝ}
    (hg : (g : WithLp 2 (ℝ × E) → ℝ) =ᵐ[frontierSurfaceMeasure Ω] fun _ ↦ c) :
    MemBoundaryHsScale Ω σ hσ0 hσ1 g := by
  rw [memBoundaryHsScale_iff, boundarySlobodeckijEnergy_congr_ae hg,
    boundarySlobodeckijEnergy_const]; exact ENNReal.zero_ne_top

/-- Any boundary class equal a.e. to a constant has vanishing `H^\sigma` seminorm. -/
public theorem boundaryHsScaleSeminorm_eq_zero_of_ae_eq_const {c : ℝ}
    (hg : (g : WithLp 2 (ℝ × E) → ℝ) =ᵐ[frontierSurfaceMeasure Ω] fun _ ↦ c) :
    boundaryHsScaleSeminorm Ω σ hσ0 hσ1 g = 0 := by
  rw [boundaryHsScaleSeminorm, boundarySlobodeckijEnergy_congr_ae hg,
    boundarySlobodeckijEnergy_const, ENNReal.toReal_zero, Real.sqrt_zero]

/-- Any boundary class equal a.e. to a constant has `H^\sigma` norm equal to its `L^2` norm. -/
public theorem boundaryHsScaleNorm_eq_norm_of_ae_eq_const {c : ℝ}
    (hg : (g : WithLp 2 (ℝ × E) → ℝ) =ᵐ[frontierSurfaceMeasure Ω] fun _ ↦ c) :
    boundaryHsScaleNorm Ω σ hσ0 hσ1 g = ‖g‖ := by
  rw [boundaryHsScaleNorm, boundarySlobodeckijEnergy_congr_ae hg,
    boundarySlobodeckijEnergy_const, ENNReal.toReal_zero, add_zero, Real.sqrt_sq (norm_nonneg g)]
end ImplicitBoundary

variable (Ω : Set (WithLp 2 (ℝ × E))) (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1)
  (g : Lp ℝ 2 (frontierSurfaceMeasure Ω))
/-- The zero class belongs to `H^\sigma(\partial\Omega)` for every `0 < \sigma < 1`. -/
@[simp] public theorem memBoundaryHsScale_zero : MemBoundaryHsScale Ω σ hσ0 hσ1 0 :=
  memBoundaryHsScale_of_ae_eq_const (c := 0) (Lp.coeFn_zero ℝ 2 _)

/-- Explicit definition of `PaperLib.boundaryHsScaleNorm`. -/
public theorem boundaryHsScaleNorm_def : boundaryHsScaleNorm Ω σ hσ0 hσ1 g =
    Real.sqrt (‖g‖ ^ 2 + (boundarySlobodeckijEnergy Ω σ hσ0 hσ1 g).toReal) := by rfl

/-- Nonnegativity of `PaperLib.boundaryHsScaleSeminorm`. -/
public theorem boundaryHsScaleSeminorm_nonneg : 0 ≤ boundaryHsScaleSeminorm Ω σ hσ0 hσ1 g :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `PaperLib.boundaryHsScaleNorm`. -/
public theorem boundaryHsScaleNorm_nonneg : 0 ≤ boundaryHsScaleNorm Ω σ hσ0 hσ1 g :=
  Real.sqrt_nonneg _

/-- The `H^\sigma(\partial\Omega)` norm dominates the `L^2(\partial\Omega)` norm. -/
public theorem norm_le_boundaryHsScaleNorm : ‖g‖ ≤ boundaryHsScaleNorm Ω σ hσ0 hσ1 g :=
  (Real.sqrt_sq (norm_nonneg g)).symm.trans_le <|
    Real.sqrt_le_sqrt (le_add_of_nonneg_right ENNReal.toReal_nonneg)

/-- The `H^\sigma(\partial\Omega)` norm dominates the `H^\sigma(\partial\Omega)` seminorm. -/
public theorem boundaryHsScaleSeminorm_le_boundaryHsScaleNorm :
    boundaryHsScaleSeminorm Ω σ hσ0 hσ1 g ≤ boundaryHsScaleNorm Ω σ hσ0 hσ1 g :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- The boundary `H^\sigma` seminorm of `0` is `0`. -/
@[simp] public theorem boundaryHsScaleSeminorm_zero :
    boundaryHsScaleSeminorm Ω σ hσ0 hσ1 0 = 0 :=
  boundaryHsScaleSeminorm_eq_zero_of_ae_eq_const (c := 0) (Lp.coeFn_zero ℝ 2 _)

/-- The boundary `H^\sigma` norm of `0` is `0`. -/
@[simp] public theorem boundaryHsScaleNorm_zero : boundaryHsScaleNorm Ω σ hσ0 hσ1 0 = 0 :=
  (boundaryHsScaleNorm_eq_norm_of_ae_eq_const (c := 0) (Lp.coeFn_zero ℝ 2 _)).trans norm_zero

/-- Squared identity for `PaperLib.boundaryHsScaleSeminorm`. -/
public theorem boundaryHsScaleSeminorm_sq :
    boundaryHsScaleSeminorm Ω σ hσ0 hσ1 g ^ 2 = (boundarySlobodeckijEnergy Ω σ hσ0 hσ1 g).toReal :=
  Real.sq_sqrt ENNReal.toReal_nonneg

/-- Squared identity for `PaperLib.boundaryHsScaleNorm`. -/
public theorem boundaryHsScaleNorm_sq :
    boundaryHsScaleNorm Ω σ hσ0 hσ1 g ^ 2 =
      ‖g‖ ^ 2 + (boundarySlobodeckijEnergy Ω σ hσ0 hσ1 g).toReal :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)

/-- Absolute homogeneity of `PaperLib.boundaryHsScaleSeminorm`. -/
public theorem boundaryHsScaleSeminorm_smul (c : ℝ) :
    boundaryHsScaleSeminorm Ω σ hσ0 hσ1 (c • g) = |c| * boundaryHsScaleSeminorm Ω σ hσ0 hσ1 g := by
  rw [boundaryHsScaleSeminorm, boundaryHsScaleSeminorm,
    boundarySlobodeckijEnergy_congr_ae (Lp.coeFn_smul c g), boundarySlobodeckijEnergy_smul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg c), Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

/-- Absolute homogeneity of `PaperLib.boundaryHsScaleNorm`. -/
public theorem boundaryHsScaleNorm_smul (c : ℝ) :
    boundaryHsScaleNorm Ω σ hσ0 hσ1 (c • g) = |c| * boundaryHsScaleNorm Ω σ hσ0 hσ1 g := by
  rw [boundaryHsScaleNorm_def, boundaryHsScaleNorm_def, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, boundarySlobodeckijEnergy_congr_ae (Lp.coeFn_smul c g),
    boundarySlobodeckijEnergy_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg c),
    ← mul_add, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
end BoundarySobolevScale

/-! ### Fractional domain Sobolev scale `H^{1+s}(\Omega)` -/

section DomainSobolevScale
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

section ExplicitDomain
variable (Ω : Opens X) (s : ℝ)
/-- Extended Hilbertian fractional Sobolev energy `\|u\|_{H^1}^2 + [\nabla u]_{H^s}^2`
for `0 < s < 1`. -/
public def domainH1PlusSEnergy (_hs0 : 0 < s) (_hs1 : s < 1) (u : W1p volume Ω 2) : ℝ≥0∞ :=
  ENNReal.ofReal (‖u‖ ^ 2) +
    ∫⁻ x, (∫⁻ y, ENNReal.ofReal (‖W1p.gradient u x - W1p.gradient u y‖ ^ 2 /
      ‖x - y‖ ^ ((Module.finrank ℝ X : ℝ) + 2 * s)) ∂volume.restrict (Ω : Set X))
      ∂volume.restrict (Ω : Set X)

/-- Explicit definition of `PaperLib.domainH1PlusSEnergy`. -/
public theorem domainH1PlusSEnergy_def (hs0 : 0 < s) (hs1 : s < 1) (u : W1p volume Ω 2) :
    domainH1PlusSEnergy Ω s hs0 hs1 u = ENNReal.ofReal (‖u‖ ^ 2) +
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal (‖W1p.gradient u x - W1p.gradient u y‖ ^ 2 /
        ‖x - y‖ ^ ((Module.finrank ℝ X : ℝ) + 2 * s)) ∂volume.restrict (Ω : Set X))
        ∂volume.restrict (Ω : Set X) := by rfl

/-- Membership predicate `u \in H^{1+s}(\Omega)` for `0 \le s \le 1` (`s = 0` is `H^1(\Omega)`,
`0 < s < 1` is finite Slobodeckij energy of `\nabla u`, and `s = 1` is `W^{2,2}(\Omega)`). -/
public def MemDomainHsScale (_hs0 : 0 ≤ s) (_hs1 : s ≤ 1) (u : W1p volume Ω 2) : Prop :=
  if hs_pos : 0 < s then
    if hs_lt : s < 1 then domainH1PlusSEnergy Ω s hs_pos hs_lt u ≠ ⊤
    else ∃ w : Wkp volume Ω 2 2, Wkp.firstOrder 1 w = u
  else True

/-- Norm `\|u\|_{H^{1+s}(\Omega)}` for `0 \le s \le 1`. -/
public def domainHsScaleNorm (_hs0 : 0 ≤ s) (_hs1 : s ≤ 1) (u : W1p volume Ω 2) : ℝ :=
  if hs_pos : 0 < s then
    if hs_lt : s < 1 then Real.sqrt (domainH1PlusSEnergy Ω s hs_pos hs_lt u).toReal
    else by
      classical
      exact if h : ∃ w : Wkp volume Ω 2 2, Wkp.firstOrder 1 w = u then ‖Classical.choose h‖ else 0
  else ‖u‖
end ExplicitDomain

private lemma domainH1PlusSEnergy_of_gradient_ae_const {Ω : Opens X} {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {u : W1p volume Ω 2}
    {v : X} (hv : W1p.gradient u =ᵐ[volume.restrict (Ω : Set X)] fun _ ↦ v) :
    domainH1PlusSEnergy Ω s hs0 hs1 u = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [domainH1PlusSEnergy_def, show (∫⁻ x, (∫⁻ y, ENNReal.ofReal
      (‖W1p.gradient u x - W1p.gradient u y‖ ^ 2 / ‖x - y‖ ^ ((Module.finrank ℝ X : ℝ) + 2 * s))
      ∂volume.restrict (Ω : Set X)) ∂volume.restrict (Ω : Set X)) = 0 by
    refine (lintegral_congr_ae ?_).trans lintegral_zero; filter_upwards [hv] with x hx
    refine (lintegral_congr_ae ?_).trans lintegral_zero; filter_upwards [hv] with y hy
    rw [hx, hy, sub_self, norm_zero, zero_pow two_ne_zero, zero_div, ENNReal.ofReal_zero], add_zero]

private lemma domainH1PlusSEnergy_smul (Ω : Opens X) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (c : ℝ) (u : W1p volume Ω 2) :
    domainH1PlusSEnergy Ω s hs0 hs1 (c • u) =
      ENNReal.ofReal (c ^ 2) * domainH1PlusSEnergy Ω s hs0 hs1 u := by
  rw [domainH1PlusSEnergy_def, domainH1PlusSEnergy_def, mul_add, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, ENNReal.ofReal_mul (sq_nonneg c)]
  congr 1; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hgrad : W1p.gradient (c • u) =ᵐ[volume.restrict (Ω : Set X)]
      fun x ↦ c • W1p.gradient u x := by
    rw [map_smul]; exact Lp.coeFn_smul c _
  refine lintegral_congr_ae ?_; filter_upwards [hgrad] with x hx
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_; filter_upwards [hgrad] with y hy
  rw [hx, hy, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_div_assoc,
    ENNReal.ofReal_mul (sq_nonneg c)]

section ImplicitDomain
variable {Ω : Opens X} {s : ℝ}
/-- Characterization of `H^{1+s}(\Omega)` membership for `0 < s < 1`. -/
public theorem memDomainHsScale_iff_of_pos_of_lt_one (hs0 : 0 < s) (hs1 : s < 1)
    (u : W1p volume Ω 2) :
    MemDomainHsScale Ω s hs0.le hs1.le u ↔ domainH1PlusSEnergy Ω s hs0 hs1 u ≠ ⊤ := by
  simp [MemDomainHsScale, hs0, hs1]

/-- For `0 < s < 1`, `domainHsScaleNorm` is the square root of `domainH1PlusSEnergy`. -/
public theorem domainHsScaleNorm_of_pos_of_lt_one (hs0 : 0 < s) (hs1 : s < 1)
    (u : W1p volume Ω 2) :
    domainHsScaleNorm Ω s hs0.le hs1.le u =
      Real.sqrt (domainH1PlusSEnergy Ω s hs0 hs1 u).toReal := by
  simp [domainHsScaleNorm, hs0, hs1]

/-- At `s = 1`, if `w \in W^{2,2}(\Omega)` lifts `u`, then `domainHsScaleNorm` equals `\|w\|`. -/
public theorem domainHsScaleNorm_one_eq_w22_norm {u : W1p volume Ω 2} {w : Wkp volume Ω 2 2}
    (hw : Wkp.firstOrder 1 w = u) : domainHsScaleNorm Ω 1 zero_le_one le_rfl u = ‖w‖ := by
  have hex : ∃ w' : Wkp volume Ω 2 2, Wkp.firstOrder 1 w' = u := ⟨w, hw⟩
  simp only [domainHsScaleNorm, zero_lt_one, lt_irrefl, ↓reduceDIte, hex]
  exact congrArg norm <| Wkp.toOrderL_injective (by norm_num : 1 ≤ 2) <| by
    rw [Wkp.toOrderL_one_left_apply 1, Wkp.toOrderL_one_left_apply 1]
    exact (Classical.choose_spec hex).trans hw.symm

/-- Lower bound `\|u\|_{H^1(\Omega)} \le \|u\|_{H^{1+s}(\Omega)}` whenever `u \in H^{1+s}`
(`0 \le s \le 1`). -/
public theorem norm_le_domainHsScaleNorm {hs0 : 0 ≤ s} {hs1 : s ≤ 1} {u : W1p volume Ω 2}
    (hu : MemDomainHsScale Ω s hs0 hs1 u) : ‖u‖ ≤ domainHsScaleNorm Ω s hs0 hs1 u := by
  rcases eq_or_lt_of_le hs0 with rfl | hs0'
  · simp [domainHsScaleNorm]
  rcases eq_or_lt_of_le hs1 with rfl | hs1'
  · simp only [MemDomainHsScale, zero_lt_one, lt_irrefl, ↓reduceDIte] at hu
    obtain ⟨w, hw⟩ := hu
    rw [domainHsScaleNorm_one_eq_w22_norm hw, ← hw, Wkp.firstOrder_one]
    exact Wkp.norm_lowerOrder_le 1 w
  · rw [memDomainHsScale_iff_of_pos_of_lt_one hs0' hs1'] at hu
    rw [domainHsScaleNorm_of_pos_of_lt_one hs0' hs1', ← Real.sqrt_sq (norm_nonneg u)]
    refine Real.sqrt_le_sqrt ?_
    simpa [ENNReal.toReal_ofReal (sq_nonneg ‖u‖)] using
      ENNReal.toReal_mono hu (le_self_add :
        ENNReal.ofReal (‖u‖ ^ 2) ≤ domainH1PlusSEnergy Ω s hs0' hs1' u)

/-- `H^{1+s}(\Omega)` membership is closed under scalar multiplication (`0 \le s \le 1`). -/
public theorem MemDomainHsScale.smul {hs0 : 0 ≤ s} {hs1 : s ≤ 1} {u : W1p volume Ω 2}
    (hu : MemDomainHsScale Ω s hs0 hs1 u) (c : ℝ) : MemDomainHsScale Ω s hs0 hs1 (c • u) := by
  rcases eq_or_lt_of_le hs0 with rfl | hs0'
  · simp [MemDomainHsScale]
  rcases eq_or_lt_of_le hs1 with rfl | hs1'
  · simp only [MemDomainHsScale, zero_lt_one, lt_irrefl, ↓reduceDIte] at hu ⊢
    obtain ⟨w, hw⟩ := hu
    exact ⟨c • w, by rw [← Wkp.firstOrderL_apply, map_smul, Wkp.firstOrderL_apply, hw]⟩
  · rw [memDomainHsScale_iff_of_pos_of_lt_one hs0' hs1'] at hu ⊢
    rw [domainH1PlusSEnergy_smul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu
end ImplicitDomain

/-- Every `u \in H^1(\Omega)` belongs to `H^1(\Omega)` at `s = 0`. -/
@[simp] public theorem memDomainHsScale_zero (Ω : Opens X) (u : W1p volume Ω 2) :
    MemDomainHsScale Ω 0 le_rfl zero_le_one u := by simp [MemDomainHsScale]

/-- At `s = 1`, `H^2(\Omega)` membership is existence of a `W^{2,2}(\Omega)` lift. -/
public theorem memDomainHsScale_one_iff (Ω : Opens X) (u : W1p volume Ω 2) :
    MemDomainHsScale Ω 1 zero_le_one le_rfl u ↔ ∃ w : Wkp volume Ω 2 2, Wkp.firstOrder 1 w = u := by
  simp [MemDomainHsScale]

/-- At `s = 0`, `domainHsScaleNorm` equals the `H^1(\Omega)` norm. -/
@[simp] public theorem domainHsScaleNorm_zero (Ω : Opens X) (u : W1p volume Ω 2) :
    domainHsScaleNorm Ω 0 le_rfl zero_le_one u = ‖u‖ := by simp [domainHsScaleNorm]

/-- Nonnegativity of `PaperLib.domainHsScaleNorm`. -/
public theorem domainHsScaleNorm_nonneg (Ω : Opens X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (u : W1p volume Ω 2) : 0 ≤ domainHsScaleNorm Ω s hs0 hs1 u := by
  by_cases hs_pos : 0 < s
  · by_cases hs_lt : s < 1
    · rw [domainHsScaleNorm_of_pos_of_lt_one hs_pos hs_lt]; exact Real.sqrt_nonneg _
    · simp only [domainHsScaleNorm, hs_pos, hs_lt, ↓reduceDIte]
      split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  · simp [domainHsScaleNorm, hs_pos, norm_nonneg]

private lemma memDomainHsScale_of_gradient_ae_const_w22 {Ω : Opens X} {u : W1p volume Ω 2}
    {w : Wkp volume Ω 2 2} {v : X} (hw : Wkp.firstOrder 1 w = u)
    (hv : W1p.gradient u =ᵐ[volume.restrict (Ω : Set X)] fun _ ↦ v)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    MemDomainHsScale Ω s hs0 hs1 u := by
  rcases eq_or_lt_of_le hs0 with rfl | hs0'
  · exact memDomainHsScale_zero Ω u
  rcases eq_or_lt_of_le hs1 with rfl | hs1'
  · exact (memDomainHsScale_one_iff Ω u).2 ⟨w, hw⟩
  · rw [memDomainHsScale_iff_of_pos_of_lt_one hs0' hs1',
      domainH1PlusSEnergy_of_gradient_ae_const hs0' hs1' hv]
    exact ENNReal.ofReal_ne_top

private lemma domainHsScaleNorm_of_gradient_ae_const_w22 {Ω : Opens X} {u : W1p volume Ω 2}
    {w : Wkp volume Ω 2 2} {v : X} (hw : Wkp.firstOrder 1 w = u) (hnorm : ‖w‖ = ‖u‖)
    (hv : W1p.gradient u =ᵐ[volume.restrict (Ω : Set X)] fun _ ↦ v)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    domainHsScaleNorm Ω s hs0 hs1 u = ‖u‖ := by
  rcases eq_or_lt_of_le hs0 with rfl | hs0'
  · exact domainHsScaleNorm_zero Ω u
  rcases eq_or_lt_of_le hs1 with rfl | hs1'
  · rw [domainHsScaleNorm_one_eq_w22_norm hw, hnorm]
  · rw [domainHsScaleNorm_of_pos_of_lt_one hs0' hs1',
      domainH1PlusSEnergy_of_gradient_ae_const hs0' hs1' hv,
      ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The zero Sobolev function belongs to `H^{1+s}(\Omega)` for every `0 \le s \le 1`. -/
@[simp] public theorem memDomainHsScale_zero_fun (Ω : Opens X) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : MemDomainHsScale Ω s hs0 hs1 0 :=
  memDomainHsScale_of_gradient_ae_const_w22 (w := 0) (v := 0)
    (by rw [← Wkp.firstOrderL_apply, map_zero])
    (by rw [map_zero]; exact Lp.coeFn_zero X 2 _) hs0 hs1

/-- The `H^{1+s}(\Omega)` norm of `0` is `0` (`0 \le s \le 1`). -/
@[simp] public theorem domainHsScaleNorm_zero_fun (Ω : Opens X) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : domainHsScaleNorm Ω s hs0 hs1 0 = 0 :=
  (domainHsScaleNorm_of_gradient_ae_const_w22 (w := 0) (v := 0)
    (by rw [← Wkp.firstOrderL_apply, map_zero]) (by simp)
    (by rw [map_zero]; exact Lp.coeFn_zero X 2 _) hs0 hs1).trans norm_zero

/-- Absolute homogeneity of `PaperLib.domainHsScaleNorm` for every `0 \le s \le 1`. -/
public theorem domainHsScaleNorm_smul (Ω : Opens X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (c : ℝ) (u : W1p volume Ω 2) :
    domainHsScaleNorm Ω s hs0 hs1 (c • u) = |c| * domainHsScaleNorm Ω s hs0 hs1 u := by
  rcases eq_or_lt_of_le hs0 with rfl | hs0'
  · rw [domainHsScaleNorm_zero, domainHsScaleNorm_zero, norm_smul, Real.norm_eq_abs]
  rcases eq_or_lt_of_le hs1 with rfl | hs1'
  · by_cases hc : c = 0; · subst hc; simp
    by_cases hex : ∃ w : Wkp volume Ω 2 2, Wkp.firstOrder 1 w = u
    · obtain ⟨w, hw⟩ := hex
      rw [domainHsScaleNorm_one_eq_w22_norm (w := c • w)
          (by rw [← Wkp.firstOrderL_apply, map_smul, Wkp.firstOrderL_apply, hw]),
        domainHsScaleNorm_one_eq_w22_norm hw, norm_smul, Real.norm_eq_abs]
    · have hnex : ¬ ∃ w : Wkp volume Ω 2 2, Wkp.firstOrder 1 w = c • u :=
        fun ⟨w, hw⟩ ↦ hex ⟨c⁻¹ • w,
          by rw [← Wkp.firstOrderL_apply, map_smul, Wkp.firstOrderL_apply, hw, inv_smul_smul₀ hc]⟩
      simp only [domainHsScaleNorm, zero_lt_one, lt_irrefl, ↓reduceDIte, hnex, hex, mul_zero]
  · rw [domainHsScaleNorm_of_pos_of_lt_one hs0' hs1',
      domainHsScaleNorm_of_pos_of_lt_one hs0' hs1', domainH1PlusSEnergy_smul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg c), Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq_eq_abs]

private lemma exists_w22_const {Ω : Opens X} [IsFiniteMeasure (volume.restrict (Ω : Set X))]
    (c : ℝ) : ∃ w : Wkp volume Ω 2 2, Wkp.firstOrder 1 w = W1p.const c ∧
      ‖w‖ = ‖(W1p.const c : W1p volume Ω 2)‖ := by
  let u : Wkp volume Ω 2 1 := W1p.const c
  have hwd : HasWeakFDerivOn volume Ω (Wkp.iteratedGradient 0 u)
      (0 : Lp (IteratedGradient X 1) 2 (volume.restrict (Ω : Set X))) := by
    rw [(Wkp.iteratedGradient_zero u).trans (W1p.gradient_const c)]
    exact (hasWeakFDerivOn_zero.congr_ae (Lp.coeFn_zero X 2 _).symm).congr_ae_deriv
      (Lp.coeFn_zero (IteratedGradient X 1) 2 _).symm
  let w : Wkp volume Ω 2 2 := Wkp.mk 0 u 0 hwd
  have hlo : Wkp.lowerOrder 1 w = u := Wkp.lowerOrder_mk 0 u 0 hwd
  exact ⟨w, by rw [Wkp.firstOrder_one, hlo], (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg _)).1 <| by
    rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ 0 w, hlo,
      Wkp.iteratedGradient_mk, norm_zero, zero_pow two_ne_zero, add_zero]; rfl⟩

/-- On any finite-measure open set, `W1p.const c` belongs to `H^{1+s}(\Omega)` for all
`0 \le s \le 1`. -/
public theorem memDomainHsScale_const {Ω : Opens X} [IsFiniteMeasure (volume.restrict (Ω : Set X))]
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (c : ℝ) :
    MemDomainHsScale Ω s hs0 hs1 (W1p.const c) :=
  let ⟨_, hw, _⟩ := exists_w22_const (Ω := Ω) c
  memDomainHsScale_of_gradient_ae_const_w22 hw (v := 0)
    (by rw [W1p.gradient_const]; exact Lp.coeFn_zero X 2 _) hs0 hs1

/-- On any finite-measure open set, `domainHsScaleNorm` of `W1p.const c` equals its `H^1` norm
for all `0 \le s \le 1`. -/
public theorem domainHsScaleNorm_const {Ω : Opens X} [IsFiniteMeasure (volume.restrict (Ω : Set X))]
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (c : ℝ) :
    domainHsScaleNorm Ω s hs0 hs1 (W1p.const c) = ‖(W1p.const c : W1p volume Ω 2)‖ :=
  let ⟨_, hw, hnorm⟩ := exists_w22_const (Ω := Ω) c
  domainHsScaleNorm_of_gradient_ae_const_w22 hw hnorm (v := 0)
    (by rw [W1p.gradient_const]; exact Lp.coeFn_zero X 2 _) hs0 hs1
end DomainSobolevScale

/-! ### Concrete positive and negative Sobolev scale witnesses -/

section SobolevScaleWitnesses

private lemma lintegral_inv_Ioo_eq_top :
    (∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal x⁻¹) = ⊤ := by
  have hdiv : ¬ IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioo 0 (1 / 2)) volume := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num
  by_contra hne
  refine hdiv ⟨(ContinuousOn.inv₀ continuousOn_id
    (fun _ (hx : _ ∈ Ioo (0 : ℝ) (1 / 2)) ↦ hx.1.ne')).aestronglyMeasurable measurableSet_Ioo
    |>.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun x _ ↦ (Real.rpow_neg_one x).symm), ?_⟩
  refine (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_).trans_lt (lt_top_iff_ne_top.2 hne)
  dsimp only; rw [Real.rpow_neg_one, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hx.1)]

private lemma map_volume_isometry_line {f : ℝ → WithLp 2 (ℝ × ℝ)} (hf : Isometry f) :
    (volume : Measure ℝ).map f =
      (μHE[Module.finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict (range f) := by
  have hvol : (μHE[finrank ℝ ℝ] : Measure ℝ) = volume :=
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  rw [← hvol, hf.map_euclideanHausdorffMeasure]

/-- Positive scale witness on `unitSquareOpens`: the constant-`1` function is nonzero, lies in
`H^{1+s}((0,1)²)` with norm equal to `‖u‖` for all `0 \le s \le 1`, and its `W1p.frontierTrace`
lies in `H^\sigma(\partial(0,1)²)` with vanishing `H^\sigma` seminorm for all `0 < \sigma < 1`. -/
public theorem exists_nonzero_const_memDomainHsScale_unitSquareOpens :
    ∃ u : W1p volume unitSquareOpens 2, u ≠ 0 ∧
      (∀ {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1),
        MemDomainHsScale unitSquareOpens s hs0 hs1 u ∧
        domainHsScaleNorm unitSquareOpens s hs0 hs1 u = ‖u‖)
      ∧ ∀ (L : ℝ≥0) (hΩ : (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
        {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1),
        MemBoundaryHsScale (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) σ hσ0 hσ1
          (W1p.frontierTrace ENNReal.ofNat_ne_top hΩ
            isBoundedLipschitzPolyhedron_unitSquareOpens.isBounded u) ∧
        boundaryHsScaleSeminorm (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) σ hσ0 hσ1
          (W1p.frontierTrace ENNReal.ofNat_ne_top hΩ
            isBoundedLipschitzPolyhedron_unitSquareOpens.isBounded u) = 0 := by
  let μ := volume.restrict (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))
  have hsq := isBoundedLipschitzPolyhedron_unitSquareOpens
  have hK := hsq.isCompactPolyhedronUnion_closure.isCompact
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hK.measure_lt_top).ne
  let u : W1p volume unitSquareOpens 2 := W1p.const 1
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hv0 : W1p.value u = 0 := by rw [h0, map_zero]
    rw [show W1p.value u = Lp.const 2 μ 1 from W1p.value_const 1] at hv0
    have hval : (fun _ : WithLp 2 (ℝ × ℝ) ↦ (1 : ℝ)) =ᵐ[μ] (0 : WithLp 2 (ℝ × ℝ) → ℝ) :=
      (Lp.coeFn_const 2 μ (1 : ℝ)).symm.trans (by rw [hv0]; exact Lp.coeFn_zero ℝ 2 _)
    have hpos : 0 < μ univ := by
      rw [Measure.restrict_apply_univ]; exact unitSquareOpens.isOpen.measure_pos volume hsq.nonempty
    rw [EventuallyEq, ae_iff] at hval; exact hpos.ne' (by simpa using hval)
  refine ⟨u, hu_ne,
    fun hs0 hs1 ↦ ⟨memDomainHsScale_const hs0 hs1 1, domainHsScaleNorm_const hs0 hs1 1⟩,
    fun L hΩ {σ} hσ0 hσ1 ↦ ?_⟩
  have htr := W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hsq.isBounded (u := u)
    (f := fun _ ↦ (1 : ℝ)) continuousOn_const
    (show W1p.value u =ᵐ[μ] _ by rw [W1p.value_const]; exact Lp.coeFn_const 2 _ 1)
  exact ⟨memBoundaryHsScale_of_ae_eq_const htr, boundaryHsScaleSeminorm_eq_zero_of_ae_eq_const htr⟩

/-- The open right half-plane `\{(x, y) \in \mathbb{R}^2 : x > 0\}` in `WithLp 2 (ℝ × ℝ)`. -/
public def halfSpace2D : Set (WithLp 2 (ℝ × ℝ)) := {x | 0 < x.fst}

/-- Pointwise membership in `PaperLib.halfSpace2D`. -/
@[simp, grind =] public theorem mem_halfSpace2D_iff {x : WithLp 2 (ℝ × ℝ)} :
    x ∈ halfSpace2D ↔ 0 < x.fst := Iff.rfl

/-- The topological frontier of `PaperLib.halfSpace2D` is the vertical axis `{x | x.fst = 0}`. -/
public theorem frontier_halfSpace2D :
    frontier halfSpace2D = {x : WithLp 2 (ℝ × ℝ) | x.fst = 0} := by
  rw [show halfSpace2D = (WithLp.homeomorphProd 2 ℝ ℝ) ⁻¹' (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) by
      ext x; simp [halfSpace2D]; rfl,
    ← (WithLp.homeomorphProd 2 ℝ ℝ).preimage_frontier, frontier_prod_eq, frontier_Ioi,
    frontier_univ, prod_empty, empty_union, closure_univ]
  ext x; simp only [mem_preimage, mem_prod, mem_singleton_iff, mem_univ, and_true, mem_ofPred_eq]
  rfl

/-- Negative boundary scale witness: on `halfSpace2D`, `\mathbf{1}_{[0, 1]}(y)` lies in
`L^2(\partial\mathbb{R}_+^2)` yet fails `H^{1/2}(\partial\mathbb{R}_+^2)` membership. -/
public theorem exists_not_memBoundaryHsScale_half_halfSpace2D :
    ∃ g : Lp ℝ 2 (frontierSurfaceMeasure halfSpace2D),
      ¬ MemBoundaryHsScale halfSpace2D (1 / 2) (by norm_num) (by norm_num) g := by
  let f : ℝ → WithLp 2 (ℝ × ℝ) := fun t ↦ WithLp.toLp 2 (0, t)
  have hf_iso : Isometry f := Isometry.of_dist_eq fun _ _ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2]; simp [f]
  have hf_emb : MeasurableEmbedding f := hf_iso.isClosedEmbedding.measurableEmbedding
  have hmap : (volume : Measure ℝ).map f = frontierSurfaceMeasure halfSpace2D := by
    refine (map_volume_isometry_line hf_iso).trans (congrArg _ ?_); rw [frontier_halfSpace2D]; ext x
    exact ⟨fun ⟨_, ht⟩ ↦ by simpa [f] using congrArg (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst) ht.symm,
      fun hx ↦ ⟨x.snd, WithLp.ofLp_injective 2 <| Prod.ext (by simpa [f] using hx.symm) rfl⟩⟩
  let step : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦ (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x.snd
  have hcomp : step ∘ f = (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by ext t; simp [step, f]
  have hmem : MemLp step 2 (frontierSurfaceMeasure halfSpace2D) := by
    have hm : Measurable step := (measurable_const.indicator measurableSet_Icc).comp
      (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd.measurable
    rw [← hmap, memLp_map_measure_iff hm.aestronglyMeasurable hf_emb.measurable.aemeasurable, hcomp]
    exact memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℝ)
      (Or.inr (by rw [Real.volume_Icc]; norm_num))
  refine ⟨hmem.toLp step, ?_⟩
  rw [memBoundaryHsScale_iff, not_not, boundarySlobodeckijEnergy_congr_ae hmem.coeFn_toLp,
    boundarySlobodeckijEnergy_def, ← hmap, hf_emb.lintegral_map]; simp_rw [hf_emb.lintegral_map]
  have hlow : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal ((4 : ℝ)⁻¹ * x⁻¹) ≤
      ∫⁻ y : ℝ, ENNReal.ofReal ((step (f x) - step (f y)) ^ 2 /
        ‖f x - f y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 2))) := fun x hx ↦
    calc ENNReal.ofReal ((4 : ℝ)⁻¹ * x⁻¹)
      _ = ENNReal.ofReal ((2 * x)⁻¹ ^ 2) * volume (Ioo (-x) 0) := by
          rw [Real.volume_Ioo, sub_neg_eq_add, zero_add, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [hx.1.ne']; ring
      _ = ∫⁻ _ in Ioo (-x) 0, ENNReal.ofReal ((2 * x)⁻¹ ^ 2) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in Ioo (-x) 0, ENNReal.ofReal ((step (f x) - step (f y)) ^ 2 /
            ‖f x - f y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 2))) := by
          refine setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
          have hfx : step (f x) = 1 := (congrFun hcomp x).trans <|
            indicator_of_mem (show x ∈ Icc (0 : ℝ) 1 from ⟨hx.1.le, by linarith [hx.2]⟩) _
          have hfy : step (f y) = 0 := (congrFun hcomp y).trans <|
            indicator_of_notMem (fun h ↦ by linarith [hy.2, h.1]) _
          have hdist : ‖f x - f y‖ = x - y := by
            rw [← dist_eq_norm, hf_iso.dist_eq, Real.dist_eq, abs_of_pos (by linarith [hx.1, hy.2])]
          rw [hfx, hfy, hdist, show (Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 2 : ℝ) = 2 by
            rw [Module.finrank_self]; norm_num]
          rw [Real.rpow_two, sub_zero, one_pow, inv_pow, one_div]
          exact inv_anti₀ (sq_pos_of_pos (by linarith [hx.1, hy.2]))
            ((sq_le_sq₀ (by linarith [hx.1, hy.2]) (by linarith [hx.1])).2 (by linarith [hy.1]))
      _ ≤ _ := setLIntegral_le_lintegral _ _
  exact top_unique ((by rw [(setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦
      ENNReal.ofReal_mul (by norm_num)).trans (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top),
      lintegral_inv_Ioo_eq_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by norm_num)).ne'] :
      (∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal ((4 : ℝ)⁻¹ * x⁻¹)) = ⊤) ▸
    (setLIntegral_mono' measurableSet_Ioo hlow).trans (setLIntegral_le_lintegral _ _))

/-- The first-difference boundary Slobodeckij integral of `x ↦ x.fst` on `\partial(0,1)²`
diverges to `⊤` for `\sigma \ge 1`, demonstrating why first-difference Slobodeckij energy only
characterizes `H^\sigma(\partial\Omega)` for `0 < \sigma < 1`. -/
public theorem slobodeckijIntegral_fst_unitSquareOpens_eq_top {σ : ℝ} (hσ : 1 ≤ σ) :
    (∫⁻ x, (∫⁻ y, ENNReal.ofReal ((x.fst - y.fst) ^ 2 /
        ‖x - y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * σ))
      ∂frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))))
      ∂frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))) = ⊤ := by
  let f : ℝ → WithLp 2 (ℝ × ℝ) := fun t ↦ WithLp.toLp 2 (t, 0)
  have hf_iso : Isometry f := Isometry.of_dist_eq fun _ _ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2]; simp [f]
  have hf_emb : MeasurableEmbedding f := hf_iso.isClosedEmbedding.measurableEmbedding
  have hle_meas : (volume.restrict (Ioo (0 : ℝ) 1)).map f ≤
      frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) := by
    nth_rw 1 [← hf_iso.injective.preimage_image (Ioo (0 : ℝ) 1)]
    rw [← hf_emb.restrict_map, map_volume_isometry_line hf_iso,
      Measure.restrict_restrict (hf_emb.measurableSet_image.2 measurableSet_Ioo),
      inter_eq_left.2 (image_subset_range f _)]
    refine Measure.restrict_mono (show f '' Ioo (0 : ℝ) 1 ⊆ _ from fun _ ⟨t, ht, h⟩ ↦ ?_) le_rfl
    rw [← h, unitSquareOpens_coe, (isOpen_openRect 0 1 0 1).frontier_eq,
      closure_openRect zero_lt_one zero_lt_one]
    exact ⟨⟨ht.1.le, ht.2.le, le_rfl, zero_le_one⟩, by simp [f, mem_openRect_iff]⟩
  have houter : (∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ y in Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((x - y) ^ 2 / |x - y| ^ ((1 : ℝ) + 2 * σ))) ≤
      (∫⁻ x, (∫⁻ y, ENNReal.ofReal ((x.fst - y.fst) ^ 2 /
          ‖x - y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * σ))
        ∂frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))))
        ∂frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))) := by
    refine (lintegral_mono' hle_meas le_rfl).trans' ?_; rw [hf_emb.lintegral_map]
    refine lintegral_mono fun x ↦ (lintegral_mono' hle_meas le_rfl).trans' ?_
    rw [hf_emb.lintegral_map]; refine lintegral_mono fun y ↦ ?_
    simp [f, show ‖f x - f y‖ = |x - y| by rw [← dist_eq_norm, hf_iso.dist_eq, Real.dist_eq],
      Module.finrank_self]
  have hinner_top : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), (∫⁻ y in Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((x - y) ^ 2 / |x - y| ^ ((1 : ℝ) + 2 * σ))) = ⊤ := fun x hx ↦ by
    have hshift : (∫⁻ y in Ioo x (x + 1 / 2), ENNReal.ofReal (y - x)⁻¹) =
        ∫⁻ r in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal r⁻¹ := by
      have hres := ((measurePreserving_add_left (volume : Measure ℝ) x).restrict_preimage
        (measurableSet_Ioo (a := x) (b := x + 1 / 2))).lintegral_comp_emb
        (MeasurableEquiv.addLeft x).measurableEmbedding (fun y ↦ ENNReal.ofReal (y - x)⁻¹)
      rw [show (fun r : ℝ ↦ x + r) ⁻¹' Ioo x (x + 1 / 2) = Ioo (0 : ℝ) (1 / 2) by
        ext r; simp only [mem_preimage, mem_Ioo]
        exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩] at hres
      simpa using hres.symm
    refine top_unique (lintegral_inv_Ioo_eq_top ▸ hshift ▸
      (setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ENNReal.ofReal_le_ofReal ?_).trans
        (lintegral_mono_set fun y hy ↦ ⟨hx.1.trans hy.1, by linarith [hx.2, hy.2]⟩))
    have hr : 0 < y - x := sub_pos.2 hy.1
    rw [abs_sub_comm, abs_of_pos hr, show (x - y) ^ 2 = (y - x) ^ 2 by ring]
    calc (y - x)⁻¹ = (y - x) ^ 2 / (y - x) ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; field_simp [hr.ne']
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos hr _)
          (Real.rpow_le_rpow_of_exponent_ge hr (by linarith [hy.2]) (by linarith))
  exact top_unique ((by rw [setLIntegral_congr_fun measurableSet_Ioo hinner_top, setLIntegral_const,
      Real.volume_Ioo]; exact ENNReal.top_mul (ENNReal.ofReal_pos.2 (by norm_num)).ne' :
      (∫⁻ x in Ioo (0 : ℝ) (1 / 2), ∫⁻ y in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((x - y) ^ 2 / |x - y| ^ ((1 : ℝ) + 2 * σ))) = ⊤) ▸
    (lintegral_mono_set (Ioo_subset_Ioo_right (by norm_num))).trans houter)

/-- Smooth linear witness `x ↦ x.fst` lies in `H^{1+s}((0,1)²)` for all `0 \le s \le 1`, while
the first-difference Slobodeckij integral of its `W1p.frontierTrace` diverges for `\sigma \ge 1`. -/
public theorem exists_memDomainHsScale_slobodeckijIntegral_eq_top_unitSquareOpens :
    ∃ u : W1p volume unitSquareOpens 2,
      (∀ {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1), MemDomainHsScale unitSquareOpens s hs0 hs1 u) ∧
      ∀ (L : ℝ≥0) (hΩ : (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
        {σ : ℝ}, 1 ≤ σ →
        let g := W1p.frontierTrace ENNReal.ofNat_ne_top hΩ
          isBoundedLipschitzPolyhedron_unitSquareOpens.isBounded u
        (∫⁻ x, (∫⁻ y, ENNReal.ofReal ((g x - g y) ^ 2 /
            ‖x - y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * σ))
          ∂frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))))
          ∂frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))) = ⊤ := by
  let Lfst : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
  have hLfst : (Lfst : WithLp 2 (ℝ × ℝ) → ℝ) = fun x ↦ x.fst := funext fun _ ↦ rfl
  have hcont : ContDiffOn ℝ 2 (fun x : WithLp 2 (ℝ × ℝ) ↦ x.fst) univ :=
    hLfst ▸ Lfst.contDiff.contDiffOn
  obtain ⟨w, hw_val⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := unitSquareOpens) (p := 2) 2 isOpen_univ hcont
    isBoundedLipschitzPolyhedron_unitSquareOpens.isCompactPolyhedronUnion_closure.isCompact
    subset_closure (subset_univ _)
  let u : W1p volume unitSquareOpens 2 := Wkp.firstOrder 1 w
  have hu_grad : W1p.gradient u =ᵐ[volume.restrict (unitSquareOpens : Set _)]
      fun _ ↦ (WithLp.toLp 2 ((1 : ℝ), 0) : WithLp 2 (ℝ × ℝ)) := by
    have hgrad1 := Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (Wkp.lowerOrder 1 w)
      ((hcont.mono (subset_univ _)).of_le (by norm_num)) (by simpa using hw_val)
    rw [Wkp.iteratedGradient_zero, ← Wkp.firstOrder_one] at hgrad1
    refine hgrad1.trans (.of_forall fun x ↦ ?_); rw [iteratedGradientChain_zero]
    apply (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × ℝ))).injective; ext v
    simp [gradient, show fderiv ℝ (fun y : WithLp 2 (ℝ × ℝ) ↦ y.fst) x = Lfst from
      hLfst ▸ Lfst.fderiv, hLfst, WithLp.prod_inner_apply, RCLike.inner_apply]
  refine ⟨u, fun hs0 hs1 ↦ memDomainHsScale_of_gradient_ae_const_w22 (w := w) rfl hu_grad hs0 hs1,
    fun L hΩ {σ} hσ ↦ ?_⟩
  have htr := W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ
    isBoundedLipschitzPolyhedron_unitSquareOpens.isBounded (u := u)
    (hLfst ▸ Lfst.continuous.continuousOn) (by simpa [u] using hw_val)
  have hcongr :
      (∫⁻ x, (∫⁻ y, ENNReal.ofReal
          ((W1p.frontierTrace ENNReal.ofNat_ne_top hΩ
              isBoundedLipschitzPolyhedron_unitSquareOpens.isBounded u x -
            W1p.frontierTrace ENNReal.ofNat_ne_top hΩ
              isBoundedLipschitzPolyhedron_unitSquareOpens.isBounded u y) ^ 2 /
            ‖x - y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * σ))
        ∂frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))))
        ∂frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))) =
      (∫⁻ x, (∫⁻ y, ENNReal.ofReal ((x.fst - y.fst) ^ 2 /
          ‖x - y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * σ))
        ∂frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))))
        ∂frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))) := by
    refine lintegral_congr_ae ?_; filter_upwards [htr] with x hx
    refine lintegral_congr_ae ?_; filter_upwards [htr] with y hy; rw [hx, hy]
  exact hcongr.trans (slobodeckijIntegral_fst_unitSquareOpens_eq_top hσ)

/-- The open unit interval `(0, 1)` bundled as an `Opens ℝ`. -/
public def unitIntervalOpens : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩

/-- The underlying set of `PaperLib.unitIntervalOpens` is `Ioo 0 1`. -/
@[simp, grind =] public theorem unitIntervalOpens_coe :
    (unitIntervalOpens : Set ℝ) = Ioo 0 1 := by rfl

/-- Negative domain scale witness at `s = 1`: on `(0, 1)`, `t \mapsto \max(0, t - 1/2)` lies in
`H^1(0, 1)` yet fails `H^2(0, 1)` membership. -/
public theorem exists_not_memDomainHsScale_one_unitIntervalOpens :
    ∃ u : W1p volume unitIntervalOpens 2,
      ¬ MemDomainHsScale unitIntervalOpens 1 zero_le_one le_rfl u := by
  have : IsFiniteMeasure (volume.restrict (unitIntervalOpens : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 1
  let hinge : ℝ → ℝ := fun t ↦ max 0 (t - 1 / 2)
  let step : ℝ → ℝ := (Ioi (1 / 2 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
  have hmem_h : MemLp hinge 2 (volume.restrict (unitIntervalOpens : Set ℝ)) :=
    MemLp.of_bound (continuous_const.max (continuous_id.sub continuous_const)).aestronglyMeasurable
      1 (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
            exact max_le zero_le_one (by linarith [ht.2]))
  have hmem_s : MemLp step 2 (volume.restrict (unitIntervalOpens : Set ℝ)) :=
    memLp_indicator_const 2 measurableSet_Ioi.nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_lt_top (volume.restrict (unitIntervalOpens : Set ℝ)) _).ne)
  have hprim : ∀ t ∈ Ioo (0 : ℝ) 1, (∫ s in (0 : ℝ)..t, step s) = hinge t := fun t ht ↦ by
    rw [intervalIntegral.integral_of_le ht.1.le]
    by_cases hle : t ≤ 1 / 2
    · rw [setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
        indicator_of_notMem (fun h : (1 / 2 : ℝ) < s ↦ by linarith [hs.2]) _]
      exact (max_eq_left (by linarith : t - 1 / 2 ≤ 0)).symm
    · rw [setIntegral_indicator measurableSet_Ioi,
        show Ioc (0 : ℝ) t ∩ Ioi (1 / 2 : ℝ) = Ioc (1 / 2 : ℝ) t by
          ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h3, h2⟩ ↦ ⟨⟨by linarith, h2⟩, h3⟩⟩,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith)]
      exact (max_eq_right (by linarith : (0 : ℝ) ≤ t - 1 / 2)).symm
  have hline : HasWeakLineDerivOn volume unitIntervalOpens hinge step 1 :=
    (hasWeakLineDerivOn_intervalIntegral_left (hmem_s.integrable one_le_two)).congr_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall hprim))
  have hfd0 : HasWeakFDerivOn volume unitIntervalOpens hinge (fun x ↦ innerSL ℝ (step x)) :=
    hasWeakFDerivOn_iff.2 fun v ↦
      (by simpa only [smul_eq_mul, mul_one] using hline.smul_direction v :
        HasWeakLineDerivOn volume unitIntervalOpens hinge (v • step) v).congr_ae_deriv
        (.of_forall fun _ ↦ by simp [innerSL_apply_apply])
  have hfderiv : HasWeakFDerivOn volume unitIntervalOpens (hmem_h.toLp hinge)
      (fun x ↦ innerSL ℝ (hmem_s.toLp step x)) :=
    (hfd0.congr_ae hmem_h.coeFn_toLp.symm).congr_ae_deriv
      (by filter_upwards [hmem_s.coeFn_toLp] with x hx; rw [hx])
  let u : W1p volume unitIntervalOpens 2 := W1p.mk (hmem_h.toLp hinge) (hmem_s.toLp step) hfderiv
  refine ⟨u, ?_⟩; rw [memDomainHsScale_one_iff]; rintro ⟨w, hw⟩
  have hstep_wd : HasWeakLineDerivOn volume unitIntervalOpens step
      (fun x ↦ Wkp.iteratedGradient 1 w x 1) 1 := by
    have h1 := Wkp.hasWeakLineDerivOn_gradient_lowerOrder w
    rw [show Wkp.lowerOrder 1 w = u by rwa [← Wkp.firstOrder_one],
      show W1p.gradient u = hmem_s.toLp step from W1p.gradient_mk _ _ hfderiv] at h1
    exact h1.congr_ae hmem_s.coeFn_toLp
  obtain ⟨v, hv_cont, hv_ae⟩ := hstep_wd.exists_continuousOn_ae_eq <|
    ((Lp.memLp (Wkp.iteratedGradient 1 w)).norm.mono'
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _))
      (.of_forall fun x ↦ by simpa using (Wkp.iteratedGradient 1 w x).le_opNorm (1 : ℝ))).integrable
      one_le_two
  have hval_half : ∀ a b c : ℝ, a < b → Ioo a b ⊆ Ioo 0 1 → Icc a b ⊆ Icc 0 1 →
      (1 / 2 : ℝ) ∈ Icc a b → (∀ t ∈ Ioo a b, step t = c) → v (1 / 2) = c :=
    fun a b c hab hsubO hsubC hmem hstep ↦
      (Measure.eqOn_open_of_ae_eq (μ := volume) (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubO hv_ae,
          ae_restrict_mem measurableSet_Ioo] with t ht htI; rw [← ht, hstep t htI]) isOpen_Ioo
        (hv_cont.mono (Ioo_subset_Icc_self.trans hsubC)) continuousOn_const).of_subset_closure
        (hv_cont.mono hsubC) continuousOn_const Ioo_subset_Icc_self (closure_Ioo hab.ne).ge hmem
  have hv0 := hval_half 0 (1 / 2) 0 (by norm_num) (Ioo_subset_Ioo_right (by norm_num))
    (Icc_subset_Icc_right (by norm_num)) ⟨by norm_num, le_rfl⟩
    (fun _ ht ↦ indicator_of_notMem (fun h : (1 / 2 : ℝ) < _ ↦ by linarith [ht.2]) _)
  have hv1 := hval_half (1 / 2) 1 1 (by norm_num) (Ioo_subset_Ioo_left (by norm_num))
    (Icc_subset_Icc_left (by norm_num)) ⟨le_rfl, by norm_num⟩ (fun _ ht ↦ indicator_of_mem ht.1 _)
  linarith
end SobolevScaleWitnesses
end PaperLib
end
