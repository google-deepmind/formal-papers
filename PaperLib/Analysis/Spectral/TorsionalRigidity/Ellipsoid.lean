/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SobolevSymmetrization.PolyaSzego
public import PaperLib.Analysis.Spectral.TorsionalRigidity.Basic
public import PaperLib.Analysis.Spectral.TorsionalRigidity.BoundaryDistance
public import PaperLib.Geometry.Convex.InradiusPerimeter

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Ellipsoid Torsional Rigidity, Rigid-Motion Invariance, and Geometric Bounds

Exact torsional rigidity of axis-aligned ellipsoids, rigid-motion invariance, the de Saint-Venant
isoperimetric inequality, the convex slab-width upper bound, and planar removable-singularity
invariance for `TauCeti.PDE.torsionalRigidity`.

## Main declarations

* `TorsionalRigidity.openEllipsoidOpen`, `TorsionalRigidity.openEllipsoidOpen_def`,
  `TorsionalRigidity.coe_openEllipsoidOpen`, `TorsionalRigidity.mem_openEllipsoidOpen`,
  `TorsionalRigidity.isBounded_openEllipsoidOpen`,
  `TorsionalRigidity.nonempty_openEllipsoidOpen`, `TorsionalRigidity.convex_openEllipsoidOpen`,
  `TorsionalRigidity.volume_real_openEllipsoidOpen`, `TorsionalRigidity.inradius_openEllipsoidOpen`:
  `Opens` wrapper and geometric API for `Convex.openEllipsoid`.
* `TorsionalRigidity.inradius_eq_convexInradius`: identification of `TauCeti.PDE.inradius` with
  `Convex.inradius`.
* `TorsionalRigidity.mapOpens`, `TorsionalRigidity.torsionalRigidity_mapOpens`: image of an open
  set under an affine isometry equivalence and invariance of `T(Ω)` under rigid motions.
* `TorsionalRigidity.value_torsionStressFunction_openEllipsoid_ae`,
  `TorsionalRigidity.torsionalRigidity_openEllipsoid`: exact torsion stress function and torsional
  rigidity of an axis-aligned ellipsoid.
* `TorsionalRigidity.torsionalRigidity_le_symmetrizedBall`,
  `TorsionalRigidity.torsionalRigidity_le_saintVenant_volume`: de Saint-Venant isoperimetric
  inequality in symmetrized-ball and volume-power forms.
* `TorsionalRigidity.torsionalRigidity_le_slab_width`: `T(Ω) / 4 ≤ (w² / 12) |Ω|` for bounded
  convex open sets contained in a slab of width `w`.
* `TorsionalRigidity.torsionalRigidity_sdiff_singleton_finTwo`,
  `TorsionalRigidity.torsionalRigidity_sdiff_finset_finTwo`: invariance of planar torsional
  rigidity under removal of a point or finite set.

## References

* Michiel van den Berg, Andrea Malchiodi, *On some variational problems involving capacity,
  torsional rigidity, perimeter and measure*, arXiv:2109.04915 (2021) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

namespace TorsionalRigidity

open TauCeti.PDE Convex _root_.MeasureTheory Metric Set
open _root_.TopologicalSpace _root_.Laplacian Filter
open scoped Distributions ENNReal Gradient InnerProductSpace RealInnerProductSpace Topology

/-! ### Axis-Aligned Ellipsoids and Inradius Bridge -/

section EllipsoidAndInradius

variable {d : ℕ}

/-- The axis-aligned open ellipsoid `{x | ∑ i, (x i / a i)^2 < 1}` bundled as an
`Opens (EuclideanSpace ℝ (Fin d))`. -/
def openEllipsoidOpen (a : Fin d → ℝ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨Convex.openEllipsoid a, Convex.isOpen_openEllipsoid a⟩

theorem openEllipsoidOpen_def (a : Fin d → ℝ) :
    openEllipsoidOpen a = ⟨Convex.openEllipsoid a, Convex.isOpen_openEllipsoid a⟩ := by rfl

@[simp, grind =]
theorem coe_openEllipsoidOpen (a : Fin d → ℝ) :
    (openEllipsoidOpen a : Set (EuclideanSpace ℝ (Fin d))) = Convex.openEllipsoid a := by rfl

@[simp, grind =]
theorem mem_openEllipsoidOpen {a : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openEllipsoidOpen a ↔ ∑ i, (x i / a i) ^ 2 < 1 := Iff.rfl

/-- An axis-aligned open ellipsoid with positive semi-axes is bounded. -/
theorem isBounded_openEllipsoidOpen {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    Bornology.IsBounded (openEllipsoidOpen a : Set (EuclideanSpace ℝ (Fin d))) :=
  (Convex.isCompact_closedEllipsoid ha).isBounded.subset fun _ hx ↦
    Convex.mem_closedEllipsoid.2 (Convex.mem_openEllipsoid.1 hx).le

/-- Every axis-aligned open ellipsoid is nonempty. -/
theorem nonempty_openEllipsoidOpen (a : Fin d → ℝ) :
    (openEllipsoidOpen a : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
  Convex.nonempty_openEllipsoid a

/-- Every axis-aligned open ellipsoid is convex. -/
theorem convex_openEllipsoidOpen (a : Fin d → ℝ) :
    Convex ℝ (openEllipsoidOpen a : Set (EuclideanSpace ℝ (Fin d))) :=
  Convex.convex_openEllipsoid a

/-- Real Lebesgue volume of an axis-aligned open ellipsoid with positive semi-axes. -/
theorem volume_real_openEllipsoidOpen {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    volume.real (openEllipsoidOpen a : Set (EuclideanSpace ℝ (Fin d))) =
      (∏ i, a i) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  Convex.volume_real_openEllipsoid ha

/-- For every open set `Ω ⊆ ℝ^d`, the PDE boundary-distance inradius `TauCeti.PDE.inradius Ω`
coincides with the geometric inscribed-ball inradius `Convex.inradius (Ω : Set ℝ^d)`. -/
theorem inradius_eq_convexInradius (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    TauCeti.PDE.inradius Omega = Convex.inradius (Omega : Set (EuclideanSpace ℝ (Fin d))) := by
  let S₁ : Set ℝ :=
    TauCeti.PDE.boundaryDist Omega '' (Omega : Set (EuclideanSpace ℝ (Fin d)))
  let S₂ : Set ℝ :=
    {r : ℝ | 0 < r ∧ ∃ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))),
      Metric.ball x r ⊆ (Omega : Set (EuclideanSpace ℝ (Fin d)))}
  rw [TauCeti.PDE.inradius_def, Convex.inradius_def]
  change sSup S₁ = sSup S₂
  rcases (Omega : Set (EuclideanSpace ℝ (Fin d))).eq_empty_or_nonempty with h_empty | h_ne
  · simp [S₁, S₂, h_empty]
  · rcases (Omega : Set (EuclideanSpace ℝ (Fin d)))ᶜ.eq_empty_or_nonempty with
        h_compl_empty | h_compl_ne
    · have hS₁ : S₁ = {0} := by
        ext r
        simp only [S₁, mem_image, mem_singleton_iff, TauCeti.PDE.boundaryDist_def,
          h_compl_empty, Metric.infDist_empty]
        exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hr ↦ ⟨h_ne.some, h_ne.some_mem, hr.symm⟩⟩
      have hS₂ : S₂ = Ioi 0 := by
        ext r; simp only [S₂, mem_ofPred_eq, mem_Ioi]
        exact ⟨fun h ↦ h.1, fun hr ↦ ⟨hr, h_ne.some, h_ne.some_mem, fun y _ ↦ by
          rw [compl_empty_iff.1 h_compl_empty]; exact mem_univ y⟩⟩
      rw [hS₁, hS₂, csSup_singleton, Real.sSup_of_not_bddAbove]
      rintro ⟨M, hM⟩
      exact not_lt_of_ge (hM (by positivity : 0 < max M 0 + 1))
        (lt_of_le_of_lt (le_max_left M 0) (lt_add_one _))
    · have h12 : S₁ ⊆ S₂ := by
        rintro r ⟨x, hx, rfl⟩
        exact ⟨TauCeti.PDE.boundaryDist_pos_of_mem h_compl_ne hx, x, hx,
          TauCeti.PDE.ball_boundaryDist_subset Omega x⟩
      have h21 : ∀ r ∈ S₂, ∃ y ∈ S₁, r ≤ y := by
        rintro r ⟨_, x, hx, hsub⟩
        refine ⟨TauCeti.PDE.boundaryDist Omega x, ⟨x, hx, rfl⟩,
          (TauCeti.PDE.boundaryDist_def Omega x).symm ▸
            (Metric.le_infDist h_compl_ne).2 fun z hz ↦ ?_⟩
        by_contra hlt
        exact hz (hsub (by simpa [Metric.mem_ball, dist_comm] using not_le.1 hlt))
      have hS₁_ne : S₁.Nonempty := ⟨_, ⟨h_ne.some, h_ne.some_mem, rfl⟩⟩
      by_cases hbdd₁ : BddAbove S₁
      · have hbdd₂ : BddAbove S₂ :=
          let ⟨M, hM⟩ := hbdd₁
          ⟨M, fun r hr ↦ let ⟨y, hy, hry⟩ := h21 r hr; hry.trans (hM hy)⟩
        refine le_antisymm (csSup_le_csSup hbdd₂ hS₁_ne h12)
          (csSup_le ⟨_, h12 hS₁_ne.some_mem⟩ fun r hr ↦ ?_)
        obtain ⟨y, hy, hry⟩ := h21 r hr
        exact hry.trans (le_csSup hbdd₁ hy)
      · rw [Real.sSup_of_not_bddAbove hbdd₁,
          Real.sSup_of_not_bddAbove (fun h ↦ hbdd₁ (h.mono h12))]

/-- The PDE inradius of an axis-aligned open ellipsoid with positive semi-axes equals its
smallest semi-axis. -/
theorem inradius_openEllipsoidOpen [NeZero d] {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    TauCeti.PDE.inradius (openEllipsoidOpen a) = Finset.univ.inf' Finset.univ_nonempty a := by
  rw [inradius_eq_convexInradius, coe_openEllipsoidOpen]
  exact Convex.inradius_openEllipsoid ha

end EllipsoidAndInradius

/-! ### Rigid Motion Invariance of Torsional Rigidity -/

section RigidMotionInvariance

variable {d : ℕ}

/-- Image of an open set in `EuclideanSpace ℝ (Fin d)` under an affine isometry equivalence,
bundled as an `Opens`. -/
def mapOpens (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨g '' (Omega : Set (EuclideanSpace ℝ (Fin d))), g.toHomeomorph.isOpenMap _ Omega.isOpen⟩

theorem mapOpens_def (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    mapOpens g Omega =
      ⟨g '' (Omega : Set (EuclideanSpace ℝ (Fin d))), g.toHomeomorph.isOpenMap _ Omega.isOpen⟩ :=
  by rfl

@[simp, grind =]
theorem coe_mapOpens (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    (mapOpens g Omega : Set (EuclideanSpace ℝ (Fin d))) =
      g '' (Omega : Set (EuclideanSpace ℝ (Fin d))) := by rfl

@[simp]
theorem mem_mapOpens {g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ mapOpens g Omega ↔ g.symm x ∈ Omega := by
  change x ∈ g '' (Omega : Set (EuclideanSpace ℝ (Fin d))) ↔ _
  exact ⟨fun ⟨y, hy, h⟩ ↦ by simpa [← h] using hy, fun h ↦ ⟨g.symm x, h, g.apply_symm_apply x⟩⟩

theorem isBounded_mapOpens (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    Bornology.IsBounded (mapOpens g Omega : Set (EuclideanSpace ℝ (Fin d))) :=
  (coe_mapOpens g Omega).symm ▸ g.isometry.lipschitzWith.isBounded_image hOmega

theorem nonempty_mapOpens (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    (mapOpens g Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
  (coe_mapOpens g Omega).symm ▸ hOmega.image g

theorem convex_mapOpens (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    Convex ℝ (mapOpens g Omega : Set (EuclideanSpace ℝ (Fin d))) :=
  (coe_mapOpens g Omega).symm ▸ hOmega.affine_image g.toAffineMap

private theorem mapOpens_preimage_eq (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    (mapOpens g Omega : Set (EuclideanSpace ℝ (Fin d))) =
      g.symm ⁻¹' (Omega : Set (EuclideanSpace ℝ (Fin d))) := Set.ext fun _ ↦ mem_mapOpens

theorem volume_real_mapOpens (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    volume.real (mapOpens g Omega : Set (EuclideanSpace ℝ (Fin d))) =
      volume.real (Omega : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [mapOpens_preimage_eq, measureReal_def, measureReal_def,
    g.symm.measurePreserving.measure_preimage Omega.isOpen.measurableSet.nullMeasurableSet]

private theorem range_torsionFunctional_mapOpens_le
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    Set.range (torsionFunctional (Omega := Omega)) ⊆
      Set.range (torsionFunctional (Omega := mapOpens g Omega)) := by
  rintro _ ⟨ψ, rfl⟩
  let U := mapOpens g Omega
  have hUV : (U : Set (EuclideanSpace ℝ (Fin d))) =
      g.symm ⁻¹' (Omega : Set (EuclideanSpace ℝ (Fin d))) := mapOpens_preimage_eq g Omega
  let ψ₁ : TauCeti.W1p0 volume U 2 :=
    ⟨TauCeti.W1p.compAffineIsometryEquivL g.symm hUV (ψ : TauCeti.W1p volume Omega 2),
      TauCeti.W1p.compAffineIsometryEquivL_mem_w1p0Submodule g.symm hUV ψ.property⟩
  have hmp : MeasurePreserving g.symm
      (volume : Measure (EuclideanSpace ℝ (Fin d))) volume := g.symm.measurePreserving
  have hpair : torsionPairing ψ₁ = torsionPairing ψ := by
    rw [torsionPairing_def, torsionPairing_def]
    dsimp only [ψ₁]
    rw [integral_congr_ae (TauCeti.W1p.value_compAffineIsometryEquivL_ae
        (p := 2) g.symm hUV (ψ : TauCeti.W1p volume Omega 2)), hUV,
      hmp.setIntegral_preimage_emb g.symm.toHomeomorph.measurableEmbedding]
  have henergy : dirichletEnergy ψ₁ = dirichletEnergy ψ := by
    rw [dirichletEnergy_eq_setIntegral, dirichletEnergy_eq_setIntegral]
    dsimp only [ψ₁]
    let G : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ ‖TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) y‖ ^ 2
    have hae_norm : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))),
        ‖TauCeti.W1p.gradient
          (TauCeti.W1p.compAffineIsometryEquivL g.symm hUV
            (ψ : TauCeti.W1p volume Omega 2)) x‖ ^ 2 = G (g.symm x) := by
      filter_upwards [TauCeti.W1p.gradient_compAffineIsometryEquivL_ae
        (p := 2) g.symm hUV (ψ : TauCeti.W1p volume Omega 2)] with x hx
      dsimp only [G]; rw [hx, LinearIsometryEquiv.norm_map]
    rw [integral_congr_ae hae_norm, hUV,
      hmp.setIntegral_preimage_emb g.symm.toHomeomorph.measurableEmbedding G Omega]
  exact ⟨ψ₁, by rw [torsionFunctional_def, torsionFunctional_def, hpair, henergy]⟩

/-- **Rigid-motion invariance of torsional rigidity**: any affine isometry equivalence
`g : ℝ^d ≃ᵃⁱ[ℝ] ℝ^d` preserves `TauCeti.PDE.torsionalRigidity`. -/
theorem torsionalRigidity_mapOpens
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    TauCeti.PDE.torsionalRigidity (mapOpens g Omega) = TauCeti.PDE.torsionalRigidity Omega := by
  have hsymm : mapOpens g.symm (mapOpens g Omega) = Omega := by ext x; simp
  have hrange : Set.range (torsionFunctional (Omega := mapOpens g Omega)) =
      Set.range (torsionFunctional (Omega := Omega)) := by
    refine subset_antisymm ?_ (range_torsionFunctional_mapOpens_le g Omega)
    have h2 := range_torsionFunctional_mapOpens_le g.symm (mapOpens g Omega)
    rwa [hsymm] at h2
  rw [torsionalRigidity_def, torsionalRigidity_def, hrange]

end RigidMotionInvariance

/-! ### Exact Torsional Rigidity of an Axis-Aligned Ellipsoid -/

section EllipsoidFormula

variable {d : ℕ}

private theorem eventuallyEq_of_measure_eq {α β : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} (hμ : μ₁ = μ₂) {f g : α → β} (h : f =ᵐ[μ₂] g) : f =ᵐ[μ₁] g :=
  hμ ▸ h

private def ellipsoidStressProfile (a : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - ∑ i, (x i / a i) ^ 2) / (2 * ∑ i, (a i)⁻¹ ^ 2)

private def ellipsoidDiagCLE {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun y ↦ WithLp.toLp 2 (fun i ↦ a i * y i)
      invFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x i / a i)
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp [mul_left_comm]
      left_inv := fun x ↦ by ext i; simp [(ha i).ne']
      right_inv := fun x ↦ by ext i; exact mul_div_cancel₀ _ (ha i).ne' }
  e.toContinuousLinearEquiv

private theorem ellipsoidDiagCLE_apply {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ellipsoidDiagCLE ha y i = a i * y i := rfl

private theorem ellipsoidDiagCLE_image_ball {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    (ellipsoidDiagCLE ha : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ''
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 = Convex.openEllipsoid a := by
  ext x; rw [Convex.mem_openEllipsoid]; constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq] at hy
    simpa [ellipsoidDiagCLE_apply, (ha _).ne', Real.norm_eq_abs, sq_abs] using
      (Real.sqrt_lt' one_pos).1 hy
  · intro hx
    refine ⟨(ellipsoidDiagCLE ha).symm x, ?_, (ellipsoidDiagCLE ha).apply_symm_apply x⟩
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    have hmem : ∑ i : Fin d, ((ellipsoidDiagCLE ha).symm x i) ^ 2 < 1 := by
      simpa [ellipsoidDiagCLE] using hx
    exact (Real.sqrt_lt' one_pos).2 (by simpa [Real.norm_eq_abs, sq_abs] using hmem)

private theorem det_ellipsoidDiagCLE {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    ((ellipsoidDiagCLE ha : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))).det =
      ∏ i, a i := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b
      ((ellipsoidDiagCLE ha : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = Matrix.diagonal a := by
    ext i j
    simp only [b, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe,
      ContinuousLinearEquiv.coe_coe, EuclideanSpace.basisFun_apply, Matrix.diagonal_apply]
    change ellipsoidDiagCLE ha (EuclideanSpace.single j (1 : ℝ)) i = if i = j then a i else 0
    rw [ellipsoidDiagCLE_apply, PiLp.single_apply]
    split_ifs with h <;> simp [h]
  rw [hmat, Matrix.det_diagonal]

private theorem contDiff_ellipsoidStressProfile (a : Fin d → ℝ) :
    ContDiff ℝ 2 (ellipsoidStressProfile a) := by
  have hcoord : ∀ i : Fin d,
      ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i / a i) ^ 2) := fun i ↦ by
    simpa only [EuclideanSpace.coe_proj] using
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).div_const (a i)).pow 2
  exact (contDiff_const.sub (ContDiff.sum fun i _ ↦ hcoord i)).div_const _

private theorem laplacian_ellipsoidStressProfile [NeZero d] {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ (ellipsoidStressProfile a) x = -1 := by
  let C : ℝ := 2 * ∑ i, (a i)⁻¹ ^ 2
  have hpos_sum : ∑ i : Fin d, (a i)⁻¹ ^ 2 ≠ 0 :=
    (Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (inv_pos.2 (ha i))) Finset.univ_nonempty).ne'
  let proj : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  let L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun y ↦ (-2 / C) • ∑ i : Fin d, ((a i)⁻¹ ^ 2 * y i) • proj i
  have hfderiv_eq : fderiv ℝ (ellipsoidStressProfile a) = L := by
    ext y v
    have hterm : ∀ i : Fin d, HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin d) ↦ (z i / a i) ^ 2)
        ((2 * (a i)⁻¹ ^ 2 * y i) • proj i) y := fun i ↦ by
      have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z i / a i)
          ((a i)⁻¹ • proj i) y :=
        ((a i)⁻¹ • proj i).hasFDerivAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z ↦ by simp [proj, div_eq_inv_mul])
      refine (hlin.pow 2).congr_fderiv ?_
      ext w; simp only [smul_apply, smul_eq_mul, proj, EuclideanSpace.coe_proj, div_eq_inv_mul]
      ring
    have hsum : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin d) ↦ 1 - ∑ i : Fin d, (z i / a i) ^ 2)
        (-(∑ i : Fin d, (2 * (a i)⁻¹ ^ 2 * y i) • proj i)) y :=
      ((hasFDerivAt_const (1 : ℝ) y).fun_sub
        (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i)).congr_fderiv (by simp)
    have hfull : HasFDerivAt (ellipsoidStressProfile a) (L y) y := by
      refine ((hsum.const_mul C⁻¹).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by
          dsimp only [C]; simp only [ellipsoidStressProfile, div_eq_inv_mul])).congr_fderiv ?_
      ext w
      simp only [L, smul_apply, neg_apply, sum_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfull.fderiv]
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ (ellipsoidStressProfile a)) x := by
    rw [hfderiv_eq]
    refine (DifferentiableAt.fun_sum fun i _ ↦ ?_).const_smul (-2 / C)
    have h0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x := by
      simpa only [proj, EuclideanSpace.coe_proj] using (proj i).differentiableAt
    exact (h0.const_mul ((a i)⁻¹ ^ 2)).fun_smul (differentiableAt_const (proj i))
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfderiv_diff]
  have hdir : ∀ j : Fin d,
      (fun y : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (ellipsoidStressProfile a) y (b j)) =
        fun y ↦ (-2 / C) * (a j)⁻¹ ^ 2 * proj j y := fun j ↦ by
    ext y; rw [hfderiv_eq]
    simp only [L, b, proj, smul_apply, sum_apply,
      EuclideanSpace.coe_proj, EuclideanSpace.basisFun_apply, PiLp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
    simp; ring
  have hsum_dir : ∑ j : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ (ellipsoidStressProfile a) y (b j)) x (b j) =
      ∑ j : Fin d, (-2 / C) * (a j)⁻¹ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [hdir j, ((proj j).hasFDerivAt.const_mul ((-2 / C) * (a j)⁻¹ ^ 2)).fderiv]
      simp [b, proj]
  rw [hsum_dir, ← Finset.mul_sum]
  dsimp only [C]; field_simp [hpos_sum]
  rw [div_self (Finset.sum_pos (fun i _ ↦ one_div_pos.2 (sq_pos_of_pos (ha i)))
    Finset.univ_nonempty).ne']

private theorem ellipsoidStressProfile_frontier {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (openEllipsoidOpen a : Set (EuclideanSpace ℝ (Fin d)))) :
    ellipsoidStressProfile a x = 0 := by
  rw [coe_openEllipsoidOpen] at hx
  have hcl : x ∈ Convex.closedEllipsoid a := (Convex.closure_openEllipsoid ha).symm ▸ hx.1
  have hnot : ¬ ∑ i, (x i / a i) ^ 2 < 1 := by
    have h2 := hx.2
    rwa [(Convex.isOpen_openEllipsoid a).interior_eq, Convex.mem_openEllipsoid] at h2
  simp [ellipsoidStressProfile, le_antisymm (Convex.mem_closedEllipsoid.1 hcl) (not_lt.1 hnot)]

/-- **Exact torsion stress function on an axis-aligned open ellipsoid**: on `E_a ⊆ ℝ^d`
(`d ≥ 1`, `a_i > 0`), `u_{E_a}(x) = (1 - ∑ i, (x_i / a_i)^2) / (2 ∑ i, a_i^{-2})` a.e. -/
theorem value_torsionStressFunction_openEllipsoid_ae [NeZero d] {a : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) :
    TauCeti.W1p.value (torsionStressFunction (isBounded_openEllipsoidOpen ha) :
        TauCeti.W1p volume (openEllipsoidOpen a) 2) =ᵐ[volume.restrict (Convex.openEllipsoid a)]
      fun x ↦ (1 - ∑ i, (x i / a i) ^ 2) / (2 * ∑ i, (a i)⁻¹ ^ 2) := by
  let E : Opens (EuclideanSpace ℝ (Fin d)) := openEllipsoidOpen a
  let w : EuclideanSpace ℝ (Fin d) → ℝ := ellipsoidStressProfile a
  have : IsFiniteMeasure (volume.restrict (E : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 (isBounded_openEllipsoidOpen ha).measure_lt_top.ne
  have hΔae : Δ w =ᵐ[volume.restrict (E : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (-1 : ℝ) :=
    Filter.Eventually.of_forall fun x ↦ laplacian_ellipsoidStressProfile ha x
  have hΔ : MemLp (Δ w) 2 (volume.restrict (E : Set (EuclideanSpace ℝ (Fin d)))) :=
    (memLp_const (-1 : ℝ)).ae_eq hΔae.symm
  obtain ⟨u, huv, hsol⟩ := TauCeti.PDE.exists_isWeakSolutionDirichlet_laplacian_of_contDiffOn
    (isBounded_openEllipsoidOpen ha) (contDiff_ellipsoidStressProfile a).contDiffOn
    (contDiff_ellipsoidStressProfile a).continuous.continuousOn
    (fun x hx ↦ ellipsoidStressProfile_frontier ha hx) hΔ
  have hforcing : hΔ.neg.toLp (-Δ w) =
      Lp.const 2 (volume.restrict (E : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ) := by
    refine Lp.ext ?_
    filter_upwards [hΔ.neg.coeFn_toLp, hΔae,
      Lp.coeFn_const 2 (volume.restrict (E : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)] with
      x hx1 hx2 hx3
    rw [hx1, Pi.neg_apply, hx2, hx3]; norm_num
  rw [hforcing] at hsol
  have hueq := eq_torsionStressFunction_of_isTorsionStressFunction (isBounded_openEllipsoidOpen ha)
    ((isTorsionStressFunction_iff_isWeakSolutionDirichlet u).2 hsol)
  rw [← hueq]
  exact eventuallyEq_of_measure_eq (by rw [show (E : Set _) = Convex.openEllipsoid a from
    coe_openEllipsoidOpen a]) huv

/-- **Exact torsional rigidity of an axis-aligned open ellipsoid**: for `d ≥ 1` and `a_i > 0`,
`(1/4) T(E_a) = (|B(0, 1)| / (d + 2)) * (∏ i, a_i) * (∑ i, a_i^{-2})^{-1}`. -/
theorem torsionalRigidity_openEllipsoid [NeZero d] {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    (4 : ℝ)⁻¹ * TauCeti.PDE.torsionalRigidity (openEllipsoidOpen a) =
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / ((d : ℝ) + 2)) *
        (∏ i, a i) * (∑ i, (a i)⁻¹ ^ 2)⁻¹ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hsum_pos : 0 < ∑ i : Fin d, (a i)⁻¹ ^ 2 :=
    Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (inv_pos.2 (ha i))) Finset.univ_nonempty
  have hB_val : (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      (1 - ‖y‖ ^ 2) / (2 * (d : ℝ))) =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / ((d : ℝ) * ((d : ℝ) + 2)) := by
    have hB_stress := torsionalRigidity_eq_four_mul_integral_torsionStressFunction
      (isBounded_ballOpen (0 : EuclideanSpace ℝ (Fin d)) 1)
    have hae := eventuallyEq_of_measure_eq (by rw [coe_ballOpen] :
      (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (ballOpen (0 : EuclideanSpace ℝ (Fin d)) 1 : Set _) = volume.restrict (Metric.ball 0 1))
      (by simpa only [one_pow, sub_zero] using
        value_torsionStressFunction_ball_ae (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one)
    have hball_f := torsionalRigidity_ball (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one
    rw [one_pow, mul_one, hB_stress, integral_congr_ae hae, coe_ballOpen, mul_div_assoc] at hball_f
    linarith
  have h_one_sub_norm : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, (1 - ‖y‖ ^ 2) =
      2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / ((d : ℝ) + 2) := by
    have hdiv : (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        (1 - ‖y‖ ^ 2) / (2 * (d : ℝ))) =
        (2 * (d : ℝ))⁻¹ * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, (1 - ‖y‖ ^ 2) := by
      simp_rw [div_eq_inv_mul, integral_const_mul]
    rw [hdiv] at hB_val
    have hmul := congrArg (fun r ↦ (2 * (d : ℝ)) * r) hB_val
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
    rw [hmul]; field_simp [hd_pos.ne', hd2_pos.ne']
  have hint_E : (∫ x in (openEllipsoidOpen a : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.W1p.value (torsionStressFunction (isBounded_openEllipsoidOpen ha) :
        TauCeti.W1p volume (openEllipsoidOpen a) 2) x) =
      ∫ x in Convex.openEllipsoid a, ellipsoidStressProfile a x := by
    have hae' := eventuallyEq_of_measure_eq (by rw [coe_openEllipsoidOpen] :
      (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (openEllipsoidOpen a : Set _) =
        volume.restrict (Convex.openEllipsoid a))
      (value_torsionStressFunction_openEllipsoid_ae ha)
    rw [integral_congr_ae hae', coe_openEllipsoidOpen]; rfl
  let T := (ellipsoidDiagCLE ha : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  have hcov : ∫ x in Convex.openEllipsoid a, ellipsoidStressProfile a x =
      (∏ i, a i) * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        ellipsoidStressProfile a (T y) := by
    rw [← ellipsoidDiagCLE_image_ball ha]
    have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (s := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) Metric.isOpen_ball.measurableSet
      (fun y _ ↦ T.hasFDerivAt.hasFDerivWithinAt) ((ellipsoidDiagCLE ha).injective.injOn)
      (ellipsoidStressProfile a)
    change ∫ x in T '' Metric.ball 0 1, ellipsoidStressProfile a x = _
    rw [hchg]
    have hdet : |T.det| = ∏ i, a i := by
      rw [det_ellipsoidDiagCLE ha, abs_of_pos (Finset.prod_pos fun i _ ↦ ha i)]
    simp_rw [hdet, smul_eq_mul, integral_const_mul]
  have hcomp : ∀ y : EuclideanSpace ℝ (Fin d),
      ellipsoidStressProfile a (T y) = (2 * ∑ i, (a i)⁻¹ ^ 2)⁻¹ * (1 - ‖y‖ ^ 2) := fun y ↦ by
    have hsum_y : ∑ i : Fin d, (T y i / a i) ^ 2 = ‖y‖ ^ 2 := by
      have hT : ∀ i : Fin d, T y i / a i = y i := fun i ↦ mul_div_cancel_left₀ _ (ha i).ne'
      simp_rw [hT]; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    simp only [ellipsoidStressProfile]; rw [hsum_y, div_eq_inv_mul, mul_comm]
  have hE_val : (4 : ℝ)⁻¹ * TauCeti.PDE.torsionalRigidity (openEllipsoidOpen a) =
      ∫ x in Convex.openEllipsoid a, ellipsoidStressProfile a x := by
    rw [torsionalRigidity_eq_four_mul_integral_torsionStressFunction
        (isBounded_openEllipsoidOpen ha),
      ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul, hint_E]
  rw [hE_val, hcov]; simp_rw [hcomp, integral_const_mul, h_one_sub_norm]
  field_simp [hd2_pos.ne', hsum_pos.ne']

end EllipsoidFormula

/-! ### De Saint-Venant Isoperimetric Inequality -/

section SaintVenant

variable {d : ℕ}

/-- **De Saint-Venant isoperimetric inequality (symmetrized-ball form)**: for every bounded open
set `Ω ⊆ ℝ^d` (`d ≥ 1`), `T(Ω) ≤ T(Ω*)` where `Ω*` is the Euclidean ball centered at `0` of the
same volume as `Ω`. -/
theorem torsionalRigidity_le_symmetrizedBall [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    TauCeti.PDE.torsionalRigidity Omega ≤
      TauCeti.PDE.torsionalRigidity (TauCeti.symmetrizedBallOpens volume Omega) := by
  let hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  let u := torsionStressFunction hOmega
  let uStar : TauCeti.W1p0 volume (TauCeti.symmetrizedBallOpens volume Omega) 2 :=
    TauCeti.W1p0.schwarzSymmetrization hOmega hp1 ENNReal.ofNat_ne_top u
  have hpair_eq : torsionPairing uStar =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        |TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x| := by
    let valStar : EuclideanSpace ℝ (Fin d) → ℝ :=
      TauCeti.W1p.value (uStar : TauCeti.W1p volume (TauCeti.symmetrizedBallOpens volume Omega) 2)
    rw [torsionPairing_def]
    change ∫ x in (TauCeti.symmetrizedBallOpens volume Omega : Set (EuclideanSpace ℝ (Fin d))),
        valStar x = _
    rw [TauCeti.coe_symmetrizedBallOpens]
    exact TauCeti.W1p0.setIntegral_comp_abs_schwarzSymmetrization
      hOmega hp1 ENNReal.ofNat_ne_top u (F := id) measurable_id
  have hpair_le : torsionPairing u ≤ torsionPairing uStar := by
    rw [hpair_eq, torsionPairing_def]
    refine (integral_congr_ae ?_).le
    filter_upwards [value_torsionStressFunction_ae_nonneg hOmega] with x hx
    exact (abs_of_nonneg hx).symm
  have henergy_le : dirichletEnergy uStar ≤ dirichletEnergy u := by
    rw [dirichletEnergy_def, dirichletEnergy_def]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (TauCeti.W1p0.norm_gradient_schwarzSymmetrization_le hOmega hp1 ENNReal.ofNat_ne_top u) 2
  have hJ_le : torsionFunctional u ≤ torsionFunctional uStar := by
    rw [torsionFunctional_def, torsionFunctional_def]; linarith
  calc TauCeti.PDE.torsionalRigidity Omega
      = 4 * torsionPairing u :=
        torsionalRigidity_eq_four_mul_torsionPairing_torsionStressFunction hOmega
    _ = 4 * torsionFunctional u := by rw [torsionFunctional_torsionStressFunction]
    _ ≤ 4 * torsionFunctional uStar := by linarith
    _ ≤ TauCeti.PDE.torsionalRigidity (TauCeti.symmetrizedBallOpens volume Omega) :=
        four_mul_torsionFunctional_le_torsionalRigidity
          (TauCeti.isBounded_symmetrizedBallOpens volume hOmega) uStar

/-- **De Saint-Venant isoperimetric inequality (volume-power form)**: for every bounded open set
`Ω ⊆ ℝ^d` (`d ≥ 1`),
`T(Ω) / 4 ≤ |Ω|^{(d + 2) / d} / (d (d + 2) |B(0, 1)|^{2 / d})`. -/
theorem torsionalRigidity_le_saintVenant_volume [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    (4 : ℝ)⁻¹ * TauCeti.PDE.torsionalRigidity Omega ≤
      (1 / ((d : ℝ) * ((d : ℝ) + 2) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ ((2 : ℝ) / d))) *
        (volume.real (Omega : Set (EuclideanSpace ℝ (Fin d)))) ^ (((d : ℝ) + 2) / d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne d))
  have hω_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  rcases (Omega : Set (EuclideanSpace ℝ (Fin d))).eq_empty_or_nonempty with h_empty | h_ne
  · have hbot : Omega = ⊥ := SetLike.ext' h_empty
    subst hbot; simp [Real.zero_rpow (by positivity : ((d : ℝ) + 2) / d ≠ 0)]
  · have hvol_pos : 0 < volume.real (Omega : Set (EuclideanSpace ℝ (Fin d))) :=
      ENNReal.toReal_pos (Omega.isOpen.measure_pos volume h_ne).ne' hOmega.measure_lt_top.ne
    let R : ℝ := TauCeti.symmetrizedRadius volume (Omega : Set (EuclideanSpace ℝ (Fin d)))
    have hR_pos : 0 < R :=
      TauCeti.symmetrizedRadius_pos volume (Omega.isOpen.measure_pos volume h_ne)
        hOmega.measure_lt_top.ne
    have hsymm_eq : TauCeti.symmetrizedBallOpens volume Omega =
        ballOpen (0 : EuclideanSpace ℝ (Fin d)) R := SetLike.coe_injective (by
      rw [TauCeti.coe_symmetrizedBallOpens, coe_ballOpen,
        TauCeti.symmetrizedBall_eq_ball_symmetrizedRadius volume hOmega.measure_lt_top.ne])
    have hSV := torsionalRigidity_le_symmetrizedBall hOmega
    rw [hsymm_eq, torsionalRigidity_ball 0 hR_pos] at hSV
    let V : ℝ := volume.real (Omega : Set (EuclideanSpace ℝ (Fin d)))
    let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    have hR_def : R = (V / ω) ^ ((d : ℝ)⁻¹) := by
      dsimp only [R, V, ω]
      rw [TauCeti.symmetrizedRadius_def, finrank_euclideanSpace_fin, ite_eq_right (NeZero.ne d)]
    have hpow : R ^ (d + 2) = V ^ (((d : ℝ) + 2) / d) / (ω * ω ^ ((2 : ℝ) / d)) := by
      rw [hR_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      push_cast; rw [inv_mul_eq_div, Real.div_rpow hvol_pos.le hω_pos.le,
        show ((d : ℝ) + 2) / d = 1 + (2 : ℝ) / d by field_simp [hd_pos.ne'],
        Real.rpow_add hω_pos, Real.rpow_one]
    have h_rhs : (4 : ℝ)⁻¹ * (4 * ω * R ^ (d + 2) / ((d : ℝ) * ((d : ℝ) + 2))) =
        (1 / ((d : ℝ) * ((d : ℝ) + 2) * ω ^ ((2 : ℝ) / d))) * V ^ (((d : ℝ) + 2) / d) := by
      rw [hpow]
      have hω_ne : ω ≠ 0 := hω_pos.ne'
      have hω2_ne : ω ^ ((2 : ℝ) / d) ≠ 0 := (Real.rpow_pos_of_pos hω_pos _).ne'
      have hd2_ne : (d : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hd_pos.ne', hd2_ne, hω_ne, hω2_ne]
    linarith

end SaintVenant

/-! ### Test-Function Closure Principle for Upper Bounds -/

section TestFunctionClosure

variable {d : ℕ}

private theorem quarter_torsionalRigidity_le_of_forall_testFunction
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {C : ℝ}
    (hφ : ∀ φ : 𝓓(Omega, ℝ),
      2 * (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), φ x) -
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
          ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 ≤ C) :
    (4 : ℝ)⁻¹ * TauCeti.PDE.torsionalRigidity Omega ≤ C := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 hOmega.measure_lt_top.ne
  let c1 : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    Lp.const 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)
  let F : TauCeti.W1p volume Omega 2 → ℝ := fun u ↦
    2 * ⟪c1, TauCeti.W1p.value u⟫_ℝ - ‖TauCeti.W1p.gradient u‖ ^ 2
  have hF_cont : Continuous F :=
    ((continuous_const.inner TauCeti.W1p.value.continuous).const_mul 2).sub
      (TauCeti.W1p.gradient.continuous.norm.pow 2)
  let S : Set (TauCeti.W1p volume Omega 2) := {u | F u ≤ C}
  have hinner_eq : ∀ u : TauCeti.W1p volume Omega 2,
      ⟪c1, TauCeti.W1p.value u⟫_ℝ =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), TauCeti.W1p.value u x := fun u ↦ by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)] with x hx
    rw [hx, Function.const_apply, RCLike.inner_apply, map_one, mul_one]
  have hS_test : ∀ φ : 𝓓(Omega, ℝ),
      TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ ∈ S := fun φ ↦ by
    let u := TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ
    have hval : ⟪c1, TauCeti.W1p.value u⟫_ℝ =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), φ x := by
      rw [hinner_eq]
      exact integral_congr_ae (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ)
    have hgrad : ‖TauCeti.W1p.gradient u‖ ^ 2 =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
          ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 := by
      rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      refine integral_congr_ae ?_
      have hae := TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 φ
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      filter_upwards [hae] with x hx
      rw [hx]
    change F u ≤ C
    dsimp only [F]
    rw [hval, hgrad]
    exact hφ φ
  have hsub :=
    TauCeti.w1p0Submodule_subset_of_isClosed (isClosed_le hF_cont continuous_const) hS_test
  have hsup : sSup (Set.range (torsionFunctional (Omega := Omega))) ≤ C := by
    refine csSup_le ⟨0, 0, torsionFunctional_zero⟩ ?_
    rintro _ ⟨ψ, rfl⟩
    have hmem : F (ψ : TauCeti.W1p volume Omega 2) ≤ C := hsub ψ.property
    dsimp only [F] at hmem
    rw [hinner_eq, ← torsionPairing_def, ← dirichletEnergy_def, ← torsionFunctional_def] at hmem
    exact hmem
  rw [torsionalRigidity_def]
  linarith

end TestFunctionClosure

/-! ### Convex Slab-Width Upper Bound -/

section SlabWidth

variable {d : ℕ}

private theorem slab_1d_integral_le {S : Set ℝ} (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    {c w : ℝ} (hS_sub : S ⊆ Set.Icc c (c + w)) {f f' : ℝ → ℝ}
    (hf_cont : Continuous f) (hf'_cont : Continuous f')
    (hf_deriv : ∀ t, HasDerivAt f (f' t) t) (hsupp_sub : tsupport f ⊆ S) :
    ∫ t : ℝ, (2 * f t - f' t ^ 2) ≤
      (w ^ 2 / 12) * ∫ t : ℝ, S.indicator (fun _ ↦ (1 : ℝ)) t := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · have hf0 : ∀ t, f t = 0 := fun t ↦ by by_contra h; exact hsupp_sub (subset_tsupport f h)
    have hf'0 : ∀ t, f' t = 0 := fun t ↦ (hf_deriv t).deriv.symm.trans (by simp [funext hf0])
    simp [hf0, hf'0]
  · have hbddB : BddBelow S := ⟨c, fun t ht ↦ (hS_sub ht).1⟩
    have hbddA : BddAbove S := ⟨c + w, fun t ht ↦ (hS_sub ht).2⟩
    let a : ℝ := sInf S
    let b : ℝ := sSup S
    have hca : c ≤ a := le_csInf hS_ne fun t ht ↦ (hS_sub ht).1
    have hbcw : b ≤ c + w := csSup_le hS_ne fun t ht ↦ (hS_sub ht).2
    have hS_eq : S = Set.Ioo a b := by
      ext t
      constructor
      · intro ht
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.1 hS_open t ht
        have hhalf : |δ / 2| < δ := by rw [abs_of_pos (half_pos hδ_pos)]; linarith
        have ht1 : t - δ / 2 ∈ S := hδ_ball (by
          rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg]; exact hhalf)
        have ht2 : t + δ / 2 ∈ S := hδ_ball (by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]; exact hhalf)
        exact ⟨lt_of_le_of_lt (csInf_le hbddB ht1) (by linarith),
          lt_of_lt_of_le (by linarith) (le_csSup hbddA ht2)⟩
      · rintro ⟨hat, htb⟩
        obtain ⟨t₁, ht₁, ht₁t⟩ := exists_lt_of_csInf_lt hS_ne hat
        obtain ⟨t₂, ht₂, htt₂⟩ := exists_lt_of_lt_csSup hS_ne htb
        exact hS_conv.ordConnected.out ht₁ ht₂ ⟨ht₁t.le, htt₂.le⟩
    have hab : a ≤ b := by
      obtain ⟨t₀, ht₀⟩ := hS_ne
      rw [hS_eq] at ht₀
      exact (ht₀.1.trans ht₀.2).le
    have hout : ∀ t ∉ Set.Ioo a b, f t = 0 ∧ f' t = 0 := fun t ht ↦ by
      have hev : f =ᶠ[𝓝 t] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h ↦ ht (hS_eq ▸ hsupp_sub h)
      exact ⟨hev.eq_of_nhds, (hf_deriv t).deriv.symm.trans (by rw [hev.deriv_eq]; simp)⟩
    have hLHS_eq : ∫ t : ℝ, (2 * f t - f' t ^ 2) = ∫ t in a..b, (2 * f t - f' t ^ 2) := by
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        obtain ⟨h1, h2⟩ := hout t ht; simp [h1, h2]).symm
    have hRHS_eq : ∫ t : ℝ, S.indicator (fun _ ↦ (1 : ℝ)) t = b - a := by
      rw [hS_eq, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioo, max_eq_left (sub_nonneg.2 hab)]
    let m₀ : ℝ := (a + b) / 2
    let g : ℝ → ℝ := fun t ↦ (t - m₀) * f t
    let g' : ℝ → ℝ := fun t ↦ f t + (t - m₀) * f' t
    have hg_deriv : ∀ t, HasDerivAt g (g' t) t := fun t ↦
      (((hasDerivAt_id t).sub_const m₀).mul (hf_deriv t)).congr_deriv (by dsimp [g']; ring)
    have hg_int : IntervalIntegrable g' volume a b :=
      (hf_cont.add ((continuous_id.sub continuous_const).mul hf'_cont)).intervalIntegrable a b
    have hFTC_g : ∫ t in a..b, g' t = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t) hg_int]
      simp [g, (hout a (fun h ↦ lt_irrefl a h.1)).1, (hout b (fun h ↦ lt_irrefl b h.2)).1]
    have hLHS_int : IntervalIntegrable (fun t ↦ 2 * f t - f' t ^ 2) volume a b :=
      ((hf_cont.const_mul 2).sub (hf'_cont.pow 2)).intervalIntegrable a b
    have hquad_int : IntervalIntegrable (fun t ↦ (t - m₀) ^ 2) volume a b :=
      ((continuous_id.sub continuous_const).pow 2).intervalIntegrable a b
    have hmono := intervalIntegral.integral_mono_on hab hLHS_int
      ((hg_int.const_mul 2).add hquad_int) fun t _ ↦ by
        dsimp only [g']; nlinarith [sq_nonneg (f' t + (t - m₀))]
    rw [intervalIntegral.integral_add (hg_int.const_mul 2) hquad_int,
      intervalIntegral.integral_const_mul, hFTC_g, mul_zero, zero_add] at hmono
    have hquad_val : ∫ t in a..b, (t - m₀) ^ 2 = (b - a) ^ 3 / 12 := by
      have hF : ∀ t, HasDerivAt (fun s ↦ (s - m₀) ^ 3 / 3) ((t - m₀) ^ 2) t := fun t ↦
        ((((hasDerivAt_id t).sub_const m₀).pow 3).div_const 3).congr_deriv (by simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t) hquad_int]
      dsimp only [m₀]; ring
    rw [hLHS_eq, hRHS_eq]
    have hbw : b - a ≤ w := by linarith
    have hsq : (b - a) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (sub_nonneg.2 hab) hbw 2
    have hfinal : (b - a) ^ 3 / 12 ≤ (w ^ 2 / 12) * (b - a) := by
      rw [show (b - a) ^ 3 / 12 = ((b - a) ^ 2 / 12) * (b - a) by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq (by norm_num))
        (sub_nonneg.2 hab)
    linarith

/-- **Convex slab-width upper bound for torsional rigidity**: if `Ω ⊆ ℝ^d` (`d ≥ 1`) is a
bounded convex open set lying inside a slab `c ≤ ⟪x, u⟫ ≤ c + w` of width `w` orthogonal to a
unit vector `u`, then `T(Ω) / 4 ≤ (w² / 12) |Ω|`. -/
theorem torsionalRigidity_le_slab_width [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) {c w : ℝ}
    (hwidth : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))),
      c ≤ ⟪x, u⟫_ℝ ∧ ⟪x, u⟫_ℝ ≤ c + w) :
    (4 : ℝ)⁻¹ * TauCeti.PDE.torsionalRigidity Omega ≤
      (w ^ 2 / 12) * volume.real (Omega : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  let eFin := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1))
  let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))) := eFin.symm 0
  obtain ⟨f, hf⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval u i₀
  let e_dim : EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) :=
    { toFun := fun z ↦ WithLp.toLp 2 (z ∘ eFin.symm)
      invFun := fun z ↦ WithLp.toLp 2 (z ∘ eFin)
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun x ↦ by ext i; simp
      norm_map' := fun x ↦ by simp [EuclideanSpace.norm_eq, ← eFin.symm.sum_comp] }
  let g : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (f.trans e_dim).toAffineIsometryEquiv
  let U : Opens (EuclideanSpace ℝ (Fin (m + 1))) := mapOpens g Omega
  have hU_bdd := isBounded_mapOpens g hOmega
  have hU_conv := convex_mapOpens g hconv
  have hU_slab : ∀ y ∈ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      c ≤ y 0 ∧ y 0 ≤ c + w := by
    rintro y hy
    rw [coe_mapOpens] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hfx : g x 0 = ⟪x, u⟫_ℝ := by
      have h1 := hf x
      rw [hu, RCLike.ofReal_one, one_mul, real_inner_comm] at h1
      exact h1.symm
    rw [hfx]
    exact hwidth x hx
  rw [← torsionalRigidity_mapOpens g Omega, ← volume_real_mapOpens g Omega]
  refine quarter_torsionalRigidity_le_of_forall_testFunction hU_bdd fun φ ↦ ?_
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let D₀φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ fderiv ℝ (φ : _ → ℝ) y e₀
  have hD₀φ_cont : Continuous D₀φ :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hD₀φ_supp : HasCompactSupport D₀φ :=
    (φ.hasCompactSupport.fderiv ℝ).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ ↦ L e₀) rfl
  have hD₀φ_le : ∀ y, D₀φ y ^ 2 ≤ ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y‖ ^ 2 := fun y ↦ by
    have heq : D₀φ y = ⟪∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y, e₀⟫_ℝ := by
      dsimp only [D₀φ]
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    have hcs := abs_real_inner_le_norm (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) e₀
    rw [← heq, he₀_norm, mul_one] at hcs
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
  have hφ_int : Integrable (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
    φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hD₀_int : Integrable (fun y ↦ D₀φ y ^ 2) :=
    (hD₀φ_cont.fun_pow 2).integrable_of_hasCompactSupport
      (hD₀φ_supp.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp))
  have hdrop :
      2 * (∫ y in (U : Set (EuclideanSpace ℝ (Fin (m + 1)))), φ y) -
        ∫ y in (U : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y‖ ^ 2 ≤
      ∫ y : EuclideanSpace ℝ (Fin (m + 1)), (2 * φ y - D₀φ y ^ 2) := by
    have hgrad_int : Integrable (fun y ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y‖ ^ 2) :=
      ((φ.contDiff.continuous_gradient (by simp)).norm.fun_pow 2).integrable_of_hasCompactSupport
        (φ.hasCompactSupport.gradient.comp_left
          (g := fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖v‖ ^ 2) (by simp))
    have hφ_U : ∫ y in (U : Set (EuclideanSpace ℝ (Fin (m + 1)))), φ y =
        ∫ y : EuclideanSpace ℝ (Fin (m + 1)), φ y :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
        image_eq_zero_of_notMem_tsupport fun hc ↦ hy (φ.tsupport_subset hc)
    have hgrad_U :
        ∫ y in (U : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y‖ ^ 2 =
        ∫ y : EuclideanSpace ℝ (Fin (m + 1)),
          ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y‖ ^ 2 :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        have hnt : y ∉ tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
          fun hc ↦ hy (φ.tsupport_subset hc)
        simp [TauCeti.gradient_of_notMem_tsupport hnt]
    rw [hφ_U, hgrad_U, ← integral_const_mul, ← integral_sub (hφ_int.const_mul 2) hgrad_int]
    exact integral_mono ((hφ_int.const_mul 2).sub hgrad_int) ((hφ_int.const_mul 2).sub hD₀_int)
      fun y ↦ by linarith [hD₀φ_le y]
  let e₂ : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × (Fin m → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans e₂
  have he : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)))
  let pt : ℝ → (Fin m → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun t y' ↦ WithLp.toLp 2 (Fin.cons t y')
  have he_symm : ∀ z : ℝ × (Fin m → ℝ), e.symm z = pt z.1 z.2 := fun z ↦ by
    change (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)) (e₂.symm z) = WithLp.toLp 2 (Fin.cons z.1 z.2)
    rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]; rfl
  let integrand : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ 2 * φ y - D₀φ y ^ 2
  have hint_full : Integrable integrand := (hφ_int.const_mul 2).sub hD₀_int
  have hint_prod : Integrable (fun z : ℝ × (Fin m → ℝ) ↦ integrand (pt z.1 z.2)) := by
    have h1 := (he.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hint_full
    simpa only [Function.comp_def, he_symm] using h1
  let indU : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))).indicator (fun _ ↦ (1 : ℝ))
  have hind_prod : Integrable (fun z : ℝ × (Fin m → ℝ) ↦ indU (pt z.1 z.2)) := by
    have hind_full : Integrable indU :=
      (integrableOn_const hU_bdd.measure_lt_top.ne).integrable_indicator U.isOpen.measurableSet
    simpa only [Function.comp_def, he_symm] using
      (he.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hind_full
  have hRHS_fubini :
      volume.real (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
        ∫ y' : Fin m → ℝ, ∫ t : ℝ, indU (pt t y') := by
    have hvol : volume.real (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
        ∫ y : EuclideanSpace ℝ (Fin (m + 1)), indU y := by
      rw [integral_indicator U.isOpen.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
    rw [hvol, ← he.symm.integral_comp' indU]
    simp_rw [he_symm]
    exact MeasureTheory.integral_prod_symm _ hind_prod
  have hslice : ∀ y' : Fin m → ℝ,
      ∫ t : ℝ, integrand (pt t y') ≤ (w ^ 2 / 12) * ∫ t : ℝ, indU (pt t y') := fun y' ↦ by
    let S : Set ℝ := {t : ℝ | pt t y' ∈ (U : Set (EuclideanSpace ℝ (Fin (m + 1))))}
    have hline : (fun s : ℝ ↦ pt s y') = fun s ↦ pt 0 y' + s • e₀ := funext fun s ↦ by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [pt, e₀]
    have hpt_cont : Continuous (fun t : ℝ ↦ pt t y') := by
      rw [hline]; exact continuous_const.add (continuous_id.smul continuous_const)
    have hS_conv : Convex ℝ S := fun t₁ ht₁ t₂ ht₂ a₁ a₂ ha₁ ha₂ ha12 ↦ by
      change pt (a₁ * t₁ + a₂ * t₂) y' ∈ (U : Set _)
      have haff : pt (a₁ * t₁ + a₂ * t₂) y' = a₁ • pt t₁ y' + a₂ • pt t₂ y' := by
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;>
          simp [pt, smul_eq_mul, ← add_mul, ha12, one_mul]
      rw [haff]; exact hU_conv ht₁ ht₂ ha₁ ha₂ ha12
    have hS_sub : S ⊆ Set.Icc c (c + w) := fun t ht ↦ by simpa [pt] using hU_slab (pt t y') ht
    have hline_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ pt s y') e₀ t := fun t ↦ by
      rw [hline]
      simpa only [id_eq, zero_add, one_smul] using
        (hasDerivAt_const t (pt 0 y')).fun_add ((hasDerivAt_id t).smul_const e₀)
    have hsupp_sub : tsupport (fun t : ℝ ↦ φ (pt t y')) ⊆ S := fun t ht ↦ by
      by_contra htS
      have hev := notMem_tsupport_iff_eventuallyEq.1
        (fun hc ↦ htS (φ.tsupport_subset hc) : pt t y' ∉ tsupport (φ : _ → ℝ))
      exact (notMem_tsupport_iff_eventuallyEq.2 (hpt_cont.continuousAt.eventually hev)) ht
    have h1d := slab_1d_integral_le (U.isOpen.preimage hpt_cont) hS_conv hS_sub
      (φ.contDiff.continuous.comp hpt_cont) (hD₀φ_cont.comp hpt_cont)
      (fun t ↦ (φ.contDiff.differentiable (by simp) (pt t y')).hasFDerivAt.comp_hasDerivAt t
        (hline_deriv t)) hsupp_sub
    have hind_eq : (fun t : ℝ ↦ indU (pt t y')) =
        ((fun t ↦ pt t y') ⁻¹' (U : Set (EuclideanSpace ℝ (Fin (m + 1))))).indicator
          (fun _ ↦ (1 : ℝ)) := rfl
    rw [hind_eq]; exact h1d
  calc 2 * (∫ y in (U : Set (EuclideanSpace ℝ (Fin (m + 1)))), φ y) -
        ∫ y in (U : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y‖ ^ 2
      ≤ ∫ y : EuclideanSpace ℝ (Fin (m + 1)), integrand y := hdrop
    _ = ∫ y' : Fin m → ℝ, ∫ t : ℝ, integrand (pt t y') := by
        rw [← he.symm.integral_comp' integrand]; simp_rw [he_symm]
        exact MeasureTheory.integral_prod_symm _ hint_prod
    _ ≤ ∫ y' : Fin m → ℝ, (w ^ 2 / 12) * ∫ t : ℝ, indU (pt t y') :=
        integral_mono hint_prod.integral_prod_right (hind_prod.integral_prod_right.const_mul _)
          hslice
    _ = (w ^ 2 / 12) * volume.real (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
        rw [integral_const_mul, hRHS_fubini]

end SlabWidth

/-! ### Planar Removable Singularity Invariance -/

section RemovableSingularity

private def radialLogCutoff (p : EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x = p then 0
  else Real.smoothTransition ((Real.log (‖x - p‖ ^ 2) / 2 + 2 * ((n : ℝ) + 1)) / ((n : ℝ) + 1))

private theorem radialLogCutoff_eq_zero_of_lt {p : EuclideanSpace ℝ (Fin 2)} {n : ℕ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x - p‖ < Real.exp (-2 * ((n : ℝ) + 1))) :
    radialLogCutoff p n x = 0 := by
  by_cases hxp : x = p
  · simp [radialLogCutoff, hxp]
  · simp only [radialLogCutoff, ite_eq_right hxp]
    have hpos : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hxp)
    have hlog : Real.log (‖x - p‖ ^ 2) / 2 < -2 * ((n : ℝ) + 1) := by
      rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]
      exact (Real.log_lt_iff_lt_exp hpos).2 hx
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (add_nonneg n.cast_nonneg zero_le_one))

private theorem radialLogCutoff_eq_one_of_le {p : EuclideanSpace ℝ (Fin 2)} {n : ℕ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : Real.exp (-((n : ℝ) + 1)) ≤ ‖x - p‖) :
    radialLogCutoff p n x = 1 := by
  have hxp : x ≠ p := fun h ↦ by
    subst h; simp only [sub_self, norm_zero] at hx; linarith [Real.exp_pos (-((n : ℝ) + 1))]
  simp only [radialLogCutoff, ite_eq_right hxp]
  have hpos : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hxp)
  have hlog : -((n : ℝ) + 1) ≤ Real.log (‖x - p‖ ^ 2) / 2 := by
    rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]
    exact (Real.le_log_iff_exp_le hpos).2 hx
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div (by positivity)]; linarith

private theorem radialLogCutoff_nonneg (p : EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ radialLogCutoff p n x := by
  by_cases hxp : x = p <;> simp [radialLogCutoff, hxp, Real.smoothTransition.nonneg]

private theorem radialLogCutoff_le_one (p : EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : radialLogCutoff p n x ≤ 1 := by
  by_cases hxp : x = p <;> simp [radialLogCutoff, hxp, Real.smoothTransition.le_one]

private theorem contDiff_radialLogCutoff (p : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (radialLogCutoff p n) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hxp : x = p
  · subst hxp
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (Real.exp_pos (-2 * ((n : ℝ) + 1))))] with y hy
    exact radialLogCutoff_eq_zero_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  · let m : ℝ := (n : ℝ) + 1
    let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ Real.smoothTransition ((Real.log (‖y - p‖ ^ 2) / 2 + 2 * m) / m)
    have hnorm_sq : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - p‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
    have hlog : ContDiffAt ℝ (↑(⊤ : ℕ∞)) Real.log (‖x - p‖ ^ 2) :=
      Real.contDiffAt_log.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hxp)))
    have hg : ContDiffAt ℝ (↑(⊤ : ℕ∞)) g x :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp x
        ((((hlog.comp x hnorm_sq.contDiffAt).div_const 2).add contDiffAt_const).div_const m)
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hxp] with y hy
    simp [radialLogCutoff, g, m, hy]

private theorem norm_gradient_radialLogCutoff_le (p : EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    {L : ℝ} (hL : ∀ τ, ‖deriv Real.smoothTransition τ‖ ≤ L)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖∇ (radialLogCutoff p n) x‖ ≤
      if ‖x - p‖ ∈ Set.Ioo (Real.exp (-2 * ((n : ℝ) + 1))) (Real.exp (-((n : ℝ) + 1)))
      then L / (((n : ℝ) + 1) * ‖x - p‖) else 0 := by
  let m : ℝ := (n : ℝ) + 1
  have hm : 0 < m := by positivity
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  by_cases hxp : x = p
  · subst hxp
    have hev : radialLogCutoff x n =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (Real.exp_pos (-2 * m)))] with y hy
      exact radialLogCutoff_eq_zero_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    have hgrad0 : ∇ (radialLogCutoff x n) x = 0 :=
      ((by rw [hasGradientAt_iff_hasFDerivAt, map_zero]; exact hasFDerivAt_const 0 x :
        HasGradientAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) 0 x).congr_of_eventuallyEq
        hev).gradient
    rw [hgrad0, norm_zero]; split_ifs <;> positivity
  · have hpos : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hxp)
    let s : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (Real.log (‖y - p‖ ^ 2) / 2 + 2 * m) / m
    have hs_grad : HasGradientAt s (((‖x - p‖ ^ 2)⁻¹ / m) • (x - p)) x := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ (Real.log τ / 2 + 2 * m) / m)
          ((‖x - p‖ ^ 2)⁻¹ / (2 * m)) (‖x - p‖ ^ 2) :=
        ((((Real.hasDerivAt_log (pow_ne_zero 2 hpos.ne')).div_const 2).add_const (2 * m)).div_const
          m).congr_deriv (by rw [div_div])
      have h2 := h1.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - p‖ ^ 2)
        (TauCeti.hasGradientAt_norm_sq_sub p x)
      rwa [smul_smul, show ((‖x - p‖ ^ 2)⁻¹ / (2 * m)) * 2 = (‖x - p‖ ^ 2)⁻¹ / m by
        field_simp [hm.ne']] at h2
    have hst_diff : Differentiable ℝ Real.smoothTransition :=
      (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    have hev : radialLogCutoff p n =ᶠ[𝓝 x] fun y ↦ Real.smoothTransition (s y) := by
      filter_upwards [isOpen_ne.mem_nhds hxp] with y hy; simp [radialLogCutoff, s, m, hy]
    have hgrad_eq : ∇ (radialLogCutoff p n) x =
        deriv Real.smoothTransition (s x) • (((‖x - p‖ ^ 2)⁻¹ / m) • (x - p)) :=
      (((hst_diff (s x)).hasDerivAt.comp_hasGradientAt hs_grad).congr_of_eventuallyEq hev).gradient
    have hlog_eq : Real.log (‖x - p‖ ^ 2) / 2 = Real.log ‖x - p‖ := by
      rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]
    split_ifs with hmem
    · rw [hgrad_eq, norm_smul, norm_smul,
        Real.norm_of_nonneg (div_nonneg (inv_nonneg.2 (sq_nonneg _)) hm.le),
        show (‖x - p‖ ^ 2)⁻¹ / m * ‖x - p‖ = 1 / (m * ‖x - p‖) by field_simp [hpos.ne', hm.ne']]
      calc ‖deriv Real.smoothTransition (s x)‖ * (1 / (m * ‖x - p‖))
          ≤ L * (1 / (m * ‖x - p‖)) := mul_le_mul_of_nonneg_right (hL (s x)) (by positivity)
        _ = L / (m * ‖x - p‖) := by ring
    · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hmem
      have hderiv0 : deriv Real.smoothTransition (s x) = 0 := by
        rcases hmem with hle | hge
        · have hs0 : s x ≤ 0 := by
            dsimp only [s]; rw [hlog_eq]
            exact div_nonpos_of_nonpos_of_nonneg
              (by linarith [(Real.log_le_iff_le_exp hpos).2 hle]) hm.le
          exact Real.smoothTransition.deriv_of_nonpos hs0
        · have hs1 : 1 ≤ s x := by
            dsimp only [s]; rw [hlog_eq, one_le_div hm]
            linarith [(Real.le_log_iff_exp_le hpos).2 hge]
          exact Real.smoothTransition.deriv_of_one_le hs1
      simp [hgrad_eq, hderiv0]

private theorem setIntegral_norm_gradient_radialLogCutoff_sq_le
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (p : EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    {L : ℝ} (hL : ∀ τ, ‖deriv Real.smoothTransition τ‖ ≤ L) :
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖∇ (radialLogCutoff p n) x‖ ^ 2 ≤
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ * L ^ 2 /
        ((n : ℝ) + 1) := by
  let m : ℝ := (n : ℝ) + 1
  have hm : 0 < m := by positivity
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  let r₁ : ℝ := Real.exp (-2 * m)
  let r₂ : ℝ := Real.exp (-m)
  have hr₁_pos : 0 < r₁ := Real.exp_pos _
  have hr₂_pos : 0 < r₂ := Real.exp_pos _
  have hr₁₂ : r₁ < r₂ := Real.exp_lt_exp.2 (by linarith)
  have hr₂_lt : r₂ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  let g₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    if ‖y‖ ∈ Set.Ioo r₁ r₂ then (L / (m * ‖y‖)) ^ 2 else 0
  have hg₀_meas : Measurable g₀ :=
    Measurable.ite (measurableSet_Ioo.preimage continuous_norm.measurable)
      ((measurable_const.div (measurable_const.mul continuous_norm.measurable)).pow_const 2)
      measurable_const
  have hg₀_bdd : ∀ y, ‖g₀ y‖ ≤ (L / (m * r₁)) ^ 2 := fun y ↦ by
    dsimp only [g₀]; split_ifs with hy
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left hL0 (mul_pos hm hr₁_pos)
          (mul_le_mul_of_nonneg_left hy.1.le hm.le)) 2
    · simp only [norm_zero]; positivity
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2), ‖∇ (radialLogCutoff p n) x‖ ^ 2 ≤ g₀ (x - p) :=
    fun x ↦ by
    have h1 := norm_gradient_radialLogCutoff_le p n hL x
    dsimp only [g₀, r₁, r₂, m]
    split_ifs at h1 ⊢
    · exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    · simp [le_antisymm h1 (norm_nonneg _)]
  have hgrad_cont : Continuous (fun x ↦ ‖∇ (radialLogCutoff p n) x‖ ^ 2) :=
    ((contDiff_radialLogCutoff p n).continuous_gradient (by simp)).norm.fun_pow 2
  have hgrad_out : ∀ x ∉ Metric.ball p 1, ‖∇ (radialLogCutoff p n) x‖ ^ 2 = 0 := fun x hx ↦ by
    have hnot : ‖x - p‖ ∉ Set.Ioo r₁ r₂ := fun hmem ↦
      hx (by rw [Metric.mem_ball, dist_eq_norm]; exact hmem.2.trans hr₂_lt)
    have h1 := norm_gradient_radialLogCutoff_le p n hL x
    rw [ite_eq_right hnot] at h1
    simp [le_antisymm h1 (norm_nonneg _)]
  have hball_int : IntegrableOn (fun x ↦ ‖∇ (radialLogCutoff p n) x‖ ^ 2) (Metric.ball p 1) :=
    (hgrad_cont.continuousOn.integrableOn_compact (isCompact_closedBall p 1)).mono_set
      ball_subset_closedBall
  have hOmega_ball :
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖∇ (radialLogCutoff p n) x‖ ^ 2 ≤
        ∫ x in Metric.ball p 1, ‖∇ (radialLogCutoff p n) x‖ ^ 2 := by
    have hcap : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖∇ (radialLogCutoff p n) x‖ ^ 2 =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.ball p 1,
          ‖∇ (radialLogCutoff p n) x‖ ^ 2 := by
      rw [← integral_indicator Omega.isOpen.measurableSet,
        ← integral_indicator (Omega.isOpen.measurableSet.inter measurableSet_ball)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hxB : x ∈ Metric.ball p 1
      · by_cases hxO : x ∈ (Omega : Set _) <;> simp [hxB, hxO]
      · simp [hxB, hgrad_out x hxB]
    rw [hcap]
    exact setIntegral_mono_set hball_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall Set.inter_subset_right)
  have hg_int : IntegrableOn (fun x ↦ g₀ (x - p)) (Metric.ball p 1) volume :=
    (integrableOn_const (C := (L / (m * r₁)) ^ 2) measure_ball_lt_top.ne).mono'
      (hg₀_meas.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ hg₀_bdd (x - p))
  have hg₀_int : IntegrableOn g₀ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) volume :=
    (integrableOn_const (C := (L / (m * r₁)) ^ 2) measure_ball_lt_top.ne).mono'
      hg₀_meas.aestronglyMeasurable (Filter.Eventually.of_forall hg₀_bdd)
  have hg_trans : ∫ x in Metric.ball p 1, g₀ (x - p) =
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, g₀ y := by
    rw [TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add (fun x ↦ g₀ (x - p)) p 1]
    simp
  have hg_polar : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, g₀ y =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ * L ^ 2 / m := by
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hg₀_int, finrank_euclideanSpace_fin]
    let S : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ
    have hinner : ∀ s ∈ Set.Ioo 0 (1 : ℝ),
        s ^ (2 - 1) • ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          g₀ (s • (θ : EuclideanSpace ℝ (Fin 2))) ∂volume.toSphere =
        (Set.Ioo r₁ r₂).indicator (fun s ↦ S * (L ^ 2 / m ^ 2) * s⁻¹) s := fun s hs ↦ by
      have hnorm : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖s • (θ : EuclideanSpace ℝ (Fin 2))‖ = s := fun θ ↦ by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
      by_cases hmem : s ∈ Set.Ioo r₁ r₂
      · rw [Set.indicator_of_mem hmem]
        simp_rw [g₀, hnorm, ite_eq_left hmem, integral_const, smul_eq_mul]
        change s ^ 1 * (S * (L / (m * s)) ^ 2) = S * (L ^ 2 / m ^ 2) * s⁻¹
        field_simp [hm.ne', (hr₁_pos.trans hmem.1).ne']
      · rw [Set.indicator_of_notMem hmem]
        simp_rw [g₀, hnorm, ite_eq_right hmem, integral_zero, smul_zero]
    have hIoo_sub : Set.Ioo r₁ r₂ ⊆ Set.Ioo 0 (1 : ℝ) :=
      fun s hs ↦ ⟨hr₁_pos.trans hs.1, hs.2.trans hr₂_lt⟩
    rw [setIntegral_congr_fun measurableSet_Ioo hinner, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 hIoo_sub,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr₁₂.le,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hr₁_pos hr₂_pos,
      show Real.log (r₂ / r₁) = m by dsimp only [r₁, r₂]; rw [← Real.exp_sub, Real.log_exp]; ring]
    dsimp only [S]; field_simp [hm.ne']
  exact hOmega_ball.trans ((setIntegral_mono hball_int hg_int hpt).trans
    (hg_trans.trans hg_polar).le)

/-- **Planar removable-singularity invariance**: removing a single point `p` from a bounded
planar open set `Ω ⊆ ℝ²` does not change `TauCeti.PDE.torsionalRigidity`. -/
theorem torsionalRigidity_sdiff_singleton_finTwo
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (p : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.torsionalRigidity
        ⟨(Omega : Set (EuclideanSpace ℝ (Fin 2))) \ {p},
          Omega.isOpen.sdiff isClosed_singleton⟩ =
      TauCeti.PDE.torsionalRigidity Omega := by
  let U : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨(Omega : Set (EuclideanSpace ℝ (Fin 2))) \ {p}, Omega.isOpen.sdiff isClosed_singleton⟩
  have hU_le : U ≤ Omega := fun _ hx ↦ hx.1
  have hU_bdd := hOmega.subset hU_le
  have hle : TauCeti.PDE.torsionalRigidity U ≤ TauCeti.PDE.torsionalRigidity Omega :=
    torsionalRigidity_mono hU_le hOmega
  suffices hge : (4 : ℝ)⁻¹ * TauCeti.PDE.torsionalRigidity Omega ≤
      (4 : ℝ)⁻¹ * TauCeti.PDE.torsionalRigidity U by linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine quarter_torsionalRigidity_le_of_forall_testFunction hOmega fun φ ↦ ?_
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨Mφ, hMφ⟩ := φ.contDiff.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0)
  have hgrad_cont : Continuous (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) :=
    φ.contDiff.continuous_gradient (by simp)
  obtain ⟨Mg, hMg⟩ := hgrad_cont.bounded_above_of_compact_support φ.hasCompactSupport.gradient
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0)
  let S : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ
  let ω₂ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  let A : ℝ := (2 * Mφ + (Mg * Mφ) ^ 2) * ω₂
  let B : ℝ := (Mφ ^ 2 + 1) * (S * L ^ 2)
  obtain ⟨N, hN⟩ := exists_nat_gt ((A + B) / ε)
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hAB_le : A / ((N : ℝ) + 1) + B / ((N : ℝ) + 1) ≤ ε := by
    rw [← add_div, div_le_iff₀ hN_pos]
    have h1 : (A + B) / ε < (N : ℝ) + 1 := hN.trans (by linarith)
    rw [div_lt_iff₀ hε] at h1; linarith
  let η : EuclideanSpace ℝ (Fin 2) → ℝ := radialLogCutoff p N
  let ψfun : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ η x * φ x
  have hψ_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) ψfun := (contDiff_radialLogCutoff p N).mul φ.contDiff
  have hψ_supp : HasCompactSupport ψfun := φ.hasCompactSupport.mul_left
  have hψ_tsupp : tsupport ψfun ⊆ (U : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx ↦ by
    refine ⟨φ.tsupport_subset (tsupport_mul_subset_right (f := η) (g := (φ : _ → ℝ)) hx), ?_⟩
    rintro rfl
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hx
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (Real.exp_pos (-2 * ((N : ℝ) + 1))))] with y hy
    have h0 := radialLogCutoff_eq_zero_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    simp [ψfun, η, h0]
  let ψ : 𝓓(U, ℝ) := ⟨ψfun, hψ_contDiff, hψ_supp, hψ_tsupp⟩
  let uψ : TauCeti.W1p0 volume U 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume U 2 ψ, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
  have hJψ : torsionFunctional uψ ≤ (4 : ℝ)⁻¹ * TauCeti.PDE.torsionalRigidity U := by
    linarith [four_mul_torsionFunctional_le_torsionalRigidity hU_bdd uψ]
  have h_ext : ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ), (∀ x ∉ (U : Set _), f x = 0) →
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin 2))), f x =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), f x := fun f hf0 ↦ by
    rw [← integral_indicator U.isOpen.measurableSet,
      ← integral_indicator Omega.isOpen.measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hxU : x ∈ (U : Set _)
    · simp [hxU, hU_le hxU]
    · by_cases hxO : x ∈ (Omega : Set _) <;> simp [hxU, hxO, hf0 x hxU]
  have hJψ_eq : torsionFunctional uψ =
      2 * (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ψfun x) -
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖∇ ψfun x‖ ^ 2 := by
    have hvalU : torsionPairing uψ = ∫ x in (U : Set (EuclideanSpace ℝ (Fin 2))), ψfun x := by
      rw [torsionPairing_def]
      exact integral_congr_ae (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ)
    have hgradU : dirichletEnergy uψ =
        ∫ x in (U : Set (EuclideanSpace ℝ (Fin 2))), ‖∇ ψfun x‖ ^ 2 := by
      rw [dirichletEnergy_eq_setIntegral]; refine integral_congr_ae ?_
      have hae := TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := U) 2 ψ
      dsimp only [uψ]; rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      filter_upwards [hae] with x hx; rw [hx]; rfl
    have hval_ext := h_ext ψfun fun x hxU ↦
      image_eq_zero_of_notMem_tsupport fun hc ↦ hxU (hψ_tsupp hc)
    have hgrad_ext := h_ext (fun x ↦ ‖∇ ψfun x‖ ^ 2) fun x hxU ↦ by
      simp [TauCeti.gradient_of_notMem_tsupport (fun hc ↦ hxU (hψ_tsupp hc))]
    rw [torsionFunctional_def, hvalU, hgradU, hval_ext, hgrad_ext]
  let rN : ℝ := Real.exp (-((N : ℝ) + 1))
  have hrN_pos : 0 < rN := Real.exp_pos _
  have hrN_le_one : rN ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hball_vol : volume.real (Metric.ball p rN) ≤ ω₂ / ((N : ℝ) + 1) := by
    rw [measureReal_def, volume.addHaar_ball_of_pos p hrN_pos, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, ← measureReal_def,
      mul_comm]
    have hexp : rN ^ 2 ≤ 1 / ((N : ℝ) + 1) := by
      have h2 : (N : ℝ) + 1 ≤ Real.exp (2 * ((N : ℝ) + 1)) :=
        (by linarith [Real.add_one_le_exp ((N : ℝ) + 1)] :
          (N : ℝ) + 1 ≤ Real.exp ((N : ℝ) + 1)).trans (Real.exp_le_exp.2 (by linarith))
      rw [show rN ^ 2 = (Real.exp (2 * ((N : ℝ) + 1)))⁻¹ by
        dsimp only [rN]
        rw [sq, ← Real.exp_add, show -((N : ℝ) + 1) + -((N : ℝ) + 1) = -(2 * ((N : ℝ) + 1)) by ring,
          Real.exp_neg], one_div]
      exact inv_anti₀ hN_pos h2
    calc ω₂ * rN ^ 2 ≤ ω₂ * (1 / ((N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hexp measureReal_nonneg
      _ = ω₂ / ((N : ℝ) + 1) := by ring
  have h_ball_ind : ∀ {C : ℝ}, 0 ≤ C →
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        (Metric.ball p rN).indicator (fun _ ↦ C) x ≤ C * (ω₂ / ((N : ℝ) + 1)) := fun {C} hC0 ↦ by
    calc ∫ x in (Omega : Set _), (Metric.ball p rN).indicator (fun _ ↦ C) x
        ≤ ∫ x : EuclideanSpace ℝ (Fin 2), (Metric.ball p rN).indicator (fun _ ↦ C) x :=
            setIntegral_le_integral
              ((integrableOn_const (C := C) measure_ball_lt_top.ne).integrable_indicator
                measurableSet_ball)
              (Filter.Eventually.of_forall (Set.indicator_nonneg fun _ _ ↦ hC0))
      _ = C * volume.real (Metric.ball p rN) := by
            simp [integral_indicator measurableSet_ball, mul_comm]
      _ ≤ C * (ω₂ / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left hball_vol hC0
  have h_val_diff :
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), φ x) -
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ψfun x ≤ Mφ * (ω₂ / ((N : ℝ) + 1)) := by
    have hφ_int : IntegrableOn (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (Omega : Set _) :=
      (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).integrableOn
    have hψ_int : IntegrableOn ψfun (Omega : Set _) :=
      (hψ_contDiff.continuous.integrable_of_hasCompactSupport hψ_supp).integrableOn
    let bd : EuclideanSpace ℝ (Fin 2) → ℝ := (Metric.ball p rN).indicator (fun _ ↦ Mφ)
    have hbd_int : IntegrableOn bd (Omega : Set _) :=
      ((integrableOn_const (C := Mφ) measure_ball_lt_top.ne).integrable_indicator
        measurableSet_ball).integrableOn
    rw [← integral_sub hφ_int hψ_int]
    refine (setIntegral_mono (hφ_int.sub hψ_int) hbd_int fun x ↦ ?_).trans (h_ball_ind hMφ0)
    change φ x - ψfun x ≤ bd x
    by_cases hxB : x ∈ Metric.ball p rN
    · dsimp only [bd, ψfun]; rw [Set.indicator_of_mem hxB]
      have h1m : 0 ≤ 1 - η x := sub_nonneg.2 (radialLogCutoff_le_one p N x)
      calc φ x - η x * φ x = (1 - η x) * φ x := by ring
        _ ≤ (1 - η x) * |φ x| := mul_le_mul_of_nonneg_left (le_abs_self _) h1m
        _ ≤ 1 * Mφ := mul_le_mul (by linarith [radialLogCutoff_nonneg p N x])
            (by simpa [Real.norm_eq_abs] using hMφ x) (abs_nonneg _) zero_le_one
        _ = Mφ := one_mul Mφ
    · rw [Metric.mem_ball, dist_eq_norm, not_lt] at hxB
      have h1 : η x = 1 := radialLogCutoff_eq_one_of_le hxB
      rw [show ψfun x = φ x by simp [ψfun, h1], sub_self]
      exact Set.indicator_nonneg (fun _ _ ↦ hMφ0) x
  have h_grad_diff :
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖∇ ψfun x‖ ^ 2 ≤
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2) +
        (Mg * Mφ) ^ 2 * (ω₂ / ((N : ℝ) + 1)) +
        (Mφ ^ 2 + 1) * (S * L ^ 2 / ((N : ℝ) + 1)) := by
    have hgrad_diff_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
        ∇ ψfun x = η x • ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x + φ x • ∇ η x := fun x ↦ by
      have hmul := fderiv_fun_mul (((contDiff_radialLogCutoff p N).differentiable (by simp)) x)
        ((φ.contDiff.differentiable (by simp)) x)
      simpa only [map_add, map_smul, gradient, LinearIsometryEquiv.symm_apply_apply] using
        congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm hmul
    let bdB : EuclideanSpace ℝ (Fin 2) → ℝ := (Metric.ball p rN).indicator (fun _ ↦ (Mg * Mφ) ^ 2)
    have hgrad_pt : ∀ x : EuclideanSpace ℝ (Fin 2), ‖∇ ψfun x‖ ^ 2 ≤
        ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 + bdB x + (Mφ ^ 2 + 1) * ‖∇ η x‖ ^ 2 :=
      fun x ↦ by
      by_cases hxB : x ∈ Metric.ball p rN
      · rw [hgrad_diff_eq]
        have ha : ‖η x • ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ≤
            ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (radialLogCutoff_nonneg p N x)]
          exact mul_le_of_le_one_left (norm_nonneg _) (radialLogCutoff_le_one p N x)
        have hb : ‖φ x • ∇ η x‖ ≤ Mφ * ‖∇ η x‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hMφ x) (norm_nonneg _)
        have hsq : ‖η x • ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x + φ x • ∇ η x‖ ^ 2 ≤
            (‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ + Mφ * ‖∇ η x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add ha hb)) 2
        have h2 : 2 * ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ * (Mφ * ‖∇ η x‖) ≤
            (Mg * Mφ) ^ 2 + ‖∇ η x‖ ^ 2 := by
          have h1 : ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ * Mφ ≤ Mg * Mφ :=
            mul_le_mul_of_nonneg_right (hMg x) hMφ0
          nlinarith [norm_nonneg (∇ η x), sq_nonneg (Mg * Mφ - ‖∇ η x‖)]
        dsimp only [bdB]; rw [Set.indicator_of_mem hxB]; nlinarith
      · rw [Metric.mem_ball, dist_eq_norm, not_lt] at hxB
        have hnot : ‖x - p‖ ∉ Set.Ioo (Real.exp (-2 * ((N : ℝ) + 1))) rN :=
          fun hm ↦ not_lt_of_ge hxB hm.2
        have hnorm0 := norm_gradient_radialLogCutoff_le p N hL x
        change ‖∇ η x‖ ≤ _ at hnorm0
        rw [ite_eq_right hnot] at hnorm0
        have hηg : ∇ η x = 0 := norm_eq_zero.1 (le_antisymm hnorm0 (norm_nonneg _))
        have hη1 : η x = 1 := radialLogCutoff_eq_one_of_le hxB
        rw [hgrad_diff_eq, hη1, one_smul, hηg, smul_zero, add_zero, norm_zero, zero_pow two_ne_zero,
          mul_zero, add_zero]
        exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)
    have hψg_int : IntegrableOn (fun x ↦ ‖∇ ψfun x‖ ^ 2) (Omega : Set _) :=
      (((hψ_contDiff.continuous_gradient (by simp)).norm.fun_pow 2).integrable_of_hasCompactSupport
        (hψ_supp.gradient.comp_left
          (g := fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖ ^ 2) (by simp))).integrableOn
    have hφg_int : IntegrableOn (fun x ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2)
        (Omega : Set _) :=
      ((hgrad_cont.norm.fun_pow 2).integrable_of_hasCompactSupport
        (φ.hasCompactSupport.gradient.comp_left
          (g := fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖ ^ 2) (by simp))).integrableOn
    have hbdB_int : IntegrableOn bdB (Omega : Set _) :=
      ((integrableOn_const (C := (Mg * Mφ) ^ 2) measure_ball_lt_top.ne).integrable_indicator
        measurableSet_ball).integrableOn
    have hηg_supp : HasCompactSupport (fun x ↦ ‖∇ η x‖ ^ 2) :=
      HasCompactSupport.intro (isCompact_closedBall p 1) fun x hx ↦ by
        have hxnorm : 1 < ‖x - p‖ := by simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hx
        have hnot : ‖x - p‖ ∉ Set.Ioo (Real.exp (-2 * ((N : ℝ) + 1))) rN :=
          fun hm ↦ not_lt_of_ge (hrN_le_one.trans hxnorm.le) hm.2
        have hnorm0 := norm_gradient_radialLogCutoff_le p N hL x
        change ‖∇ η x‖ ≤ _ at hnorm0
        rw [ite_eq_right hnot] at hnorm0
        simp [le_antisymm hnorm0 (norm_nonneg _)]
    have hηg_int' : IntegrableOn (fun x ↦ ‖∇ η x‖ ^ 2) (Omega : Set _) :=
      ((((contDiff_radialLogCutoff p N).continuous_gradient (by simp)).norm.fun_pow
        2).integrable_of_hasCompactSupport hηg_supp).integrableOn
    have hfg_int : IntegrableOn (fun x ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 + bdB x)
        (Omega : Set _) := hφg_int.add hbdB_int
    have hmono := setIntegral_mono hψg_int
      (hfg_int.add (hηg_int'.const_mul (Mφ ^ 2 + 1))) fun x ↦ hgrad_pt x
    change ∫ x in (Omega : Set _), ‖∇ ψfun x‖ ^ 2 ≤
      ∫ x in (Omega : Set _), (‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 + bdB x) +
        (Mφ ^ 2 + 1) * ‖∇ η x‖ ^ 2 at hmono
    rw [integral_add hfg_int (hηg_int'.const_mul (Mφ ^ 2 + 1)),
      integral_add hφg_int hbdB_int, integral_const_mul] at hmono
    have hbdB_le := h_ball_ind (C := (Mg * Mφ) ^ 2) (sq_nonneg _)
    have hη_mul_le := mul_le_mul_of_nonneg_left
      (setIntegral_norm_gradient_radialLogCutoff_sq_le (Omega := Omega) p N hL)
      (by positivity : 0 ≤ Mφ ^ 2 + 1)
    linarith
  have hA_eq : 2 * (Mφ * (ω₂ / ((N : ℝ) + 1))) + (Mg * Mφ) ^ 2 * (ω₂ / ((N : ℝ) + 1)) =
      A / ((N : ℝ) + 1) := by dsimp only [A]; ring
  have hB_eq : (Mφ ^ 2 + 1) * (S * L ^ 2 / ((N : ℝ) + 1)) = B / ((N : ℝ) + 1) := by
    dsimp only [B]; ring
  have hdiff_combined :
      2 * (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), φ x) -
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 ≤
      torsionFunctional uψ + (A / ((N : ℝ) + 1) + B / ((N : ℝ) + 1)) := by
    rw [hJψ_eq]; linarith
  linarith

/-- **Planar finite-set removable-singularity invariance**: removing any finite set `F` from a
bounded planar open set `Ω ⊆ ℝ²` does not change `TauCeti.PDE.torsionalRigidity`. -/
theorem torsionalRigidity_sdiff_finset_finTwo
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (F : Finset (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.PDE.torsionalRigidity
        ⟨(Omega : Set (EuclideanSpace ℝ (Fin 2))) \ (F : Set (EuclideanSpace ℝ (Fin 2))),
          Omega.isOpen.sdiff F.finite_toSet.isClosed⟩ =
      TauCeti.PDE.torsionalRigidity Omega := by
  induction F using Finset.induction_on generalizing Omega with
  | empty => congr 1; exact SetLike.ext fun x ↦ by simp
  | @insert p F₀ hp ih =>
      let Omega₀ : Opens (EuclideanSpace ℝ (Fin 2)) :=
        ⟨(Omega : Set (EuclideanSpace ℝ (Fin 2))) \ (F₀ : Set _),
          Omega.isOpen.sdiff F₀.finite_toSet.isClosed⟩
      rw [show (⟨(Omega : Set _) \ ((insert p F₀ : Finset _) : Set _),
          Omega.isOpen.sdiff (insert p F₀).finite_toSet.isClosed⟩ : Opens _) =
          ⟨(Omega₀ : Set _) \ {p}, Omega₀.isOpen.sdiff isClosed_singleton⟩ by
            ext x; simp [Omega₀]; tauto,
        torsionalRigidity_sdiff_singleton_finTwo (hOmega.subset Set.sdiff_subset) p]
      exact ih hOmega

end RemovableSingularity

end TorsionalRigidity
