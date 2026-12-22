/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
public import PaperLib.Geometry.MeasureTheory.EssentialBoundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier

import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.BoundedVariation.VariationMeasure
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Basic
import TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Lipschitz Hypersurfaces, Essential/Reduced Boundaries, and Sobolev Hypersurface Traces

Euclidean Lipschitz hypersurfaces in $\mathbb{R}^d$, the coincidence of topological frontier,
essential boundary, and reduced boundary on bounded Lipschitz domains, and the canonical
$W^{1,p}$ trace operator on bounded Lipschitz hypersurfaces.

## Main declarations

* `MeasureTheory.IsLipschitzHypersurface`, `MeasureTheory.isLipschitzHypersurface_def`,
  `MeasureTheory.isLipschitzHypersurface_iff`, `MeasureTheory.IsLipschitzHypersurface.dim_pos`,
  `MeasureTheory.IsLipschitzHypersurface.measurableSet`,
  `MeasureTheory.IsLipschitzHypersurface.hausdorffMeasure_inter_open_pos`,
  `MeasureTheory.IsLipschitzHypersurface.eqOn_zero_of_ae_eq_zero_of_continuousOn`,
  `MeasureTheory.IsLipschitzHypersurface.eqOn_zero_of_ae_eq_zero`,
  `MeasureTheory.IsLipschitzHypersurface.hausdorffMeasure_lt_top_of_isBounded`,
  `MeasureTheory.IsLipschitzHypersurface.isFiniteMeasure_restrict_of_isBounded`.
* `MeasureTheory.isLipschitzHypersurface_empty`, `MeasureTheory.IsLipschitzHypersurface.inter_open`,
  `MeasureTheory.IsLipschitzHypersurface.image_affineIsometryEquiv`,
  `MeasureTheory.isLipschitzHypersurface_image_affineIsometryEquiv_iff`,
  `MeasureTheory.isLipschitzHypersurface_hyperplane`,
  `MeasureTheory.HasLipschitzBoundary.isLipschitzHypersurface_frontier`,
  `MeasureTheory.IsBoundedLipschitzDomain.isLipschitzHypersurface_frontier`,
  `MeasureTheory.isLipschitzHypersurface_sphere`,
  `MeasureTheory.HasLipschitzBoundary.isLipschitzHypersurface_inter_frontier`,
  `MeasureTheory.not_isLipschitzHypersurface_univ`.
* `MeasureTheory.HasLipschitzBoundary.frontier_subset_essentialBoundary`,
  `MeasureTheory.IsBoundedLipschitzDomain.frontier_subset_essentialBoundary`,
  `MeasureTheory.IsBoundedLipschitzDomain.euclideanSurfaceMeasure_eq_restrict_reducedBoundary`.
* `MeasureTheory.hypersurfaceTraceTopEuclidL`,
  `MeasureTheory.hypersurfaceTraceTopEuclidL_ae_eq_of_continuous`,
  `MeasureTheory.eq_hypersurfaceTraceTopEuclidL`,
  `MeasureTheory.hypersurfaceTraceTopEuclidL_contDiffSMul_ae`,
  `MeasureTheory.hypersurfaceTraceEuclidL`,
  `MeasureTheory.hypersurfaceTraceEuclidL_ae_eq_of_continuousOn`,
  `MeasureTheory.hypersurfaceTraceEuclidL_ae_eq_of_continuous`,
  `MeasureTheory.hypersurfaceTraceEuclidL_restrictL_ae_eq`,
  `MeasureTheory.hypersurfaceTraceEuclidL_const_ball_ne_zero`,
  `MeasureTheory.exists_extensionEuclidL`.

## References

* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TopologicalSpace Topology TauCeti TauCeti.PDE
open PaperLib.Geometry.MeasureTheory
open scoped ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace

/-! ### 1. Euclidean Lipschitz Hypersurfaces and Basic Properties -/

section LipschitzHypersurface

variable {d : ℕ}

/-- A subset $\Gamma \subseteq \mathbb{R}^d$ is a **Lipschitz hypersurface** if $d > 0$, $\Gamma$
is measurable, and around every $x \in \overline{\Gamma}$ there is an affine isometry $e$ sending
$x$ to $0$, radii $h, r_0 > 0$, a centered $L$-Lipschitz graph function $\varphi : \mathbb{R}^{d-1}
\to \mathbb{R}$ ($\varphi(0) = 0$), and sets $V \subseteq S \subseteq \overline{V} \subseteq
\mathbb{R}^{d-1}$ with $V$ open, $0 \in \overline{V}$, and $S$ measurable such that inside
$\mathcal{C}(h, r_0)$ the image $e(\Gamma)$ is $\{z : z_1 = \varphi(z'),\; z' \in S\}$. -/
def IsLipschitzHypersurface (Γ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < d ∧ MeasurableSet Γ ∧ ∀ x ∈ closure Γ,
    ∃ (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
      (h r₀ : ℝ) (L : ℝ≥0) (φ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
      (V S : Set (EuclideanSpace ℝ (Fin (d - 1)))),
      0 < h ∧ 0 < r₀ ∧ LipschitzWith L φ ∧ e x = 0 ∧ φ 0 = 0 ∧ IsOpen V ∧ 0 ∈ closure V ∧
        V ⊆ S ∧ S ⊆ closure V ∧ MeasurableSet S ∧
        e '' Γ ∩ normalCylinder h r₀ = {z | z ∈ normalCylinder h r₀ ∧ z.fst = φ z.snd ∧ z.snd ∈ S}

/-- Definitional unfolding of `IsLipschitzHypersurface`. -/
theorem isLipschitzHypersurface_def (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    IsLipschitzHypersurface Γ = (0 < d ∧ MeasurableSet Γ ∧ ∀ x ∈ closure Γ,
      ∃ (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
        (h r₀ : ℝ) (L : ℝ≥0) (φ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
        (V S : Set (EuclideanSpace ℝ (Fin (d - 1)))),
        0 < h ∧ 0 < r₀ ∧ LipschitzWith L φ ∧ e x = 0 ∧ φ 0 = 0 ∧ IsOpen V ∧ 0 ∈ closure V ∧
          V ⊆ S ∧ S ⊆ closure V ∧ MeasurableSet S ∧ e '' Γ ∩ normalCylinder h r₀ =
            {z | z ∈ normalCylinder h r₀ ∧ z.fst = φ z.snd ∧ z.snd ∈ S}) := by rfl

/-- Characterization of `IsLipschitzHypersurface`. -/
@[simp, grind =] theorem isLipschitzHypersurface_iff {Γ : Set (EuclideanSpace ℝ (Fin d))} :
    IsLipschitzHypersurface Γ ↔ 0 < d ∧ MeasurableSet Γ ∧ ∀ x ∈ closure Γ,
      ∃ (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
        (h r₀ : ℝ) (L : ℝ≥0) (φ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
        (V S : Set (EuclideanSpace ℝ (Fin (d - 1)))),
        0 < h ∧ 0 < r₀ ∧ LipschitzWith L φ ∧ e x = 0 ∧ φ 0 = 0 ∧ IsOpen V ∧ 0 ∈ closure V ∧
          V ⊆ S ∧ S ⊆ closure V ∧ MeasurableSet S ∧ e '' Γ ∩ normalCylinder h r₀ =
            {z | z ∈ normalCylinder h r₀ ∧ z.fst = φ z.snd ∧ z.snd ∈ S} := by rfl

/-- Every Lipschitz hypersurface lies in positive ambient dimension $0 < d$. -/
theorem IsLipschitzHypersurface.dim_pos {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsLipschitzHypersurface Γ) : 0 < d := hΓ.1

/-- Every Lipschitz hypersurface is Borel measurable in $\mathbb{R}^d$. -/
theorem IsLipschitzHypersurface.measurableSet {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsLipschitzHypersurface Γ) : MeasurableSet Γ := hΓ.2.1

/-- Every open set $U$ meeting a Lipschitz hypersurface $\Gamma$ intersects $\Gamma$ in a set of
strictly positive $(d - 1)$-dimensional Euclidean Hausdorff measure. -/
theorem IsLipschitzHypersurface.hausdorffMeasure_inter_open_pos
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hne : (U ∩ Γ).Nonempty) :
    0 < μHE[d - 1] (U ∩ Γ) := by
  obtain ⟨x, hxU, hxΓ⟩ := hne
  obtain ⟨e, h, r₀, L, φ, V, S, hh, hr₀, hφ, hex, hφ0, hV, h0V, hVS, _, _, heq⟩ :=
    hΓ.2.2 x (subset_closure hxΓ)
  let Φ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ e.symm (normalGraphEmbedding φ y)
  let W₀ := (normalGraphEmbedding φ ⁻¹' normalCylinder h r₀) ∩ (Φ ⁻¹' U)
  have hW₀ : IsOpen W₀ := ((isOpen_normalCylinder h r₀).preimage
    hφ.normalGraphEmbedding.continuous).inter (hU.preimage
      (e.symm.continuous.comp hφ.normalGraphEmbedding.continuous))
  have h0g : normalGraphEmbedding φ 0 = (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    (WithLp.ext_iff 2).2 (Prod.ext (by simp [hφ0]) (by simp))
  have h0W₀ : (0 : EuclideanSpace ℝ (Fin (d - 1))) ∈ W₀ := ⟨by
      rw [mem_preimage, h0g]; exact zero_mem_normalCylinder hh hr₀,
    by change e.symm (normalGraphEmbedding φ 0) ∈ U; rwa [h0g, ← hex, e.symm_apply_apply]⟩
  obtain ⟨y₀, hy₀W₀, hy₀V⟩ := mem_closure_iff.mp h0V W₀ hW₀ h0W₀
  have hΦ_sub : Φ '' (V ∩ W₀) ⊆ U ∩ Γ := by
    rintro _ ⟨y, ⟨hyV, hyCyl, hyU⟩, rfl⟩; refine ⟨hyU, ?_⟩
    have hz : normalGraphEmbedding φ y ∈
        {z | z ∈ normalCylinder h r₀ ∧ z.fst = φ z.snd ∧ z.snd ∈ S} :=
      ⟨hyCyl, by simp, by simp [hVS hyV]⟩
    rw [← heq] at hz; rcases hz.1 with ⟨w, hwΓ, hwe⟩
    have hΦw : Φ y = w := by simp [Φ, ← hwe]
    rwa [hΦw]
  have hvol_le : volume (V ∩ W₀) ≤ μHE[d - 1] (Φ '' (V ∩ W₀)) := by
    have h1 := volume_le_euclideanHausdorffMeasure_normalGraphEmbedding_image φ (V ∩ W₀)
    rwa [finrank_euclideanSpace_fin, ← e.symm.isometry.euclideanHausdorffMeasure_image,
      image_image] at h1
  exact ((hV.inter hW₀).measure_pos volume ⟨y₀, hy₀V, hy₀W₀⟩).trans_le
    (hvol_le.trans (measure_mono hΦ_sub))

/-- Any function `ContinuousOn` a Lipschitz hypersurface $\Gamma$ into a $T_1$ space with `0` that
vanishes $\mathcal{H}^{d-1}_{\mathrm{Euc}} \llcorner \Gamma$-a.e. vanishes everywhere on $\Gamma$.
-/
theorem IsLipschitzHypersurface.eqOn_zero_of_ae_eq_zero_of_continuousOn
    {F : Type*} [TopologicalSpace F] [Zero F] [T1Space F]
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContinuousOn f Γ)
    (hae : f =ᵐ[(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ] 0) :
    Set.EqOn f 0 Γ := by
  intro x hxΓ; by_contra hfx
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hf x hxΓ (isClosed_singleton.isOpen_compl.mem_nhds hfx))
  have hpos := hΓ.hausdorffMeasure_inter_open_pos isOpen_ball ⟨x, mem_ball_self hr, hxΓ⟩
  have hle : ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ) (ball x r) ≤ 0 := by
    calc ((μHE[d - 1] : Measure _).restrict Γ) (ball x r)
        = μHE[d - 1] (ball x r ∩ Γ) := Measure.restrict_apply' hΓ.measurableSet
      _ ≤ μHE[d - 1] ({y | f y ≠ 0} ∩ Γ) :=
          measure_mono (subset_inter (fun _ hy ↦ hsub hy) inter_subset_right)
      _ = ((μHE[d - 1] : Measure _).restrict Γ) {y | f y ≠ 0} :=
          (Measure.restrict_apply' hΓ.measurableSet).symm
      _ = 0 := ae_iff.mp hae
  rw [Measure.restrict_apply' hΓ.measurableSet, nonpos_iff_eq_zero] at hle
  exact hpos.ne' hle

/-- Any continuous function on $\mathbb{R}^d$ vanishing
$\mathcal{H}^{d-1}_{\mathrm{Euc}} \llcorner \Gamma$-a.e. on $\Gamma$ vanishes identically on
$\Gamma$. -/
theorem IsLipschitzHypersurface.eqOn_zero_of_ae_eq_zero
    {F : Type*} [TopologicalSpace F] [Zero F] [T1Space F]
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : Continuous f)
    (hae : f =ᵐ[(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ] 0) :
    Set.EqOn f 0 Γ :=
  hΓ.eqOn_zero_of_ae_eq_zero_of_continuousOn hf.continuousOn hae

/-- Every bounded Lipschitz hypersurface $\Gamma \subseteq \mathbb{R}^d$ has finite
$(d - 1)$-dimensional Euclidean Hausdorff measure. -/
theorem IsLipschitzHypersurface.hausdorffMeasure_lt_top_of_isBounded
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hb : Bornology.IsBounded Γ) : μHE[d - 1] Γ < ⊤ := by
  let K := closure Γ
  have hK : IsCompact K := isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  choose e h r₀ L φ V S hh hr₀ hL hex _ _ _ _ _ _ heq using fun x : K ↦ hΓ.2.2 x.val x.property
  obtain ⟨t, hcov⟩ := hK.elim_finite_subcover
    (fun x : K ↦ e x ⁻¹' normalCylinder (h x) (r₀ x))
    (fun x ↦ (isOpen_normalCylinder (h x) (r₀ x)).preimage (e x).continuous)
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, by
      rw [mem_preimage, hex ⟨x, hx⟩]; exact zero_mem_normalCylinder (hh _) (hr₀ _)⟩
  have hsub : Γ ⊆ ⋃ x ∈ t,
      (fun y : EuclideanSpace ℝ (Fin (d - 1)) ↦ (e x).symm (normalGraphEmbedding (φ x) y)) ''
        ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (r₀ x) := by
    intro w hwΓ; obtain ⟨x, hxt, hwx⟩ := mem_iUnion₂.mp (hcov (subset_closure hwΓ))
    have hxw : e x w ∈ {z | z ∈ normalCylinder (h x) (r₀ x) ∧
        z.fst = φ x z.snd ∧ z.snd ∈ S x} := by rw [← heq x]; exact ⟨⟨w, hwΓ, rfl⟩, hwx⟩
    have hgraph : normalGraphEmbedding (φ x) (e x w).snd = e x w :=
      (WithLp.ext_iff 2).2 (Prod.ext (by simp [hxw.2.1]) (by simp))
    refine mem_iUnion₂.mpr ⟨x, hxt, (e x w).snd,
      mem_ball_zero_iff.mpr (mem_normalCylinder.mp hxw.1).2.2, ?_⟩
    dsimp only; rw [hgraph, (e x).symm_apply_apply]
  refine (measure_mono hsub).trans_lt (measure_biUnion_lt_top t.finite_toSet fun x _ ↦ ?_)
  have hΨ : LipschitzWith (L x + 1)
      (fun y : EuclideanSpace ℝ (Fin (d - 1)) ↦ (e x).symm (normalGraphEmbedding (φ x) y)) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [(e x).symm.isometry.dist_eq]; exact (hL x).normalGraphEmbedding.dist_le_mul a b
  have hball_lt : μHE[d - 1] (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (r₀ x)) < ⊤ := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d - 1)]; exact measure_ball_lt_top
  exact (hΨ.lipschitzOnWith.euclideanHausdorffMeasure_image_le (d - 1)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hball_lt)

/-- For a bounded Lipschitz hypersurface $\Gamma \subseteq \mathbb{R}^d$, the surface measure
$\mathcal{H}^{d-1}_{\mathrm{Euc}} \llcorner \Gamma$ is finite. -/
theorem IsLipschitzHypersurface.isFiniteMeasure_restrict_of_isBounded
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hb : Bornology.IsBounded Γ) :
    IsFiniteMeasure ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ) :=
  isFiniteMeasure_restrict.mpr (hΓ.hausdorffMeasure_lt_top_of_isBounded hb).ne

end LipschitzHypersurface

/-! ### 2. Closure Properties and Concrete Hypersurface Witnesses -/

section HypersurfaceWitnesses

variable {d : ℕ}

/-- The empty set in $\mathbb{R}^d$ ($d > 0$) is a Lipschitz hypersurface. -/
theorem isLipschitzHypersurface_empty (hd : 0 < d) :
    IsLipschitzHypersurface (∅ : Set (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨hd, MeasurableSet.empty, fun x hx ↦ ?_⟩; rw [closure_empty] at hx; exact hx.elim

/-- Intersecting a Lipschitz hypersurface $\Gamma$ with an open set $U$ yields a Lipschitz
hypersurface $U \cap \Gamma$. -/
theorem IsLipschitzHypersurface.inter_open {Γ U : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsLipschitzHypersurface Γ) (hU : IsOpen U) : IsLipschitzHypersurface (U ∩ Γ) := by
  refine ⟨hΓ.dim_pos, hU.measurableSet.inter hΓ.measurableSet, fun x hx ↦ ?_⟩
  obtain ⟨e, h, r₀, L, φ, V, S, hh, hr₀, hφ, hex, hφ0, hV, _, hVS, hSV, hSm, heq⟩ :=
    hΓ.2.2 x (closure_mono inter_subset_right hx)
  let W : Set (EuclideanSpace ℝ (Fin (d - 1))) := {y | e.symm (normalGraphEmbedding φ y) ∈ U}
  have hW : IsOpen W := hU.preimage (e.symm.continuous.comp hφ.normalGraphEmbedding.continuous)
  have hS'_cl : S ∩ W ⊆ closure (V ∩ W) :=
    (inter_subset_inter_left W hSV).trans hW.closure_inter
  have heq' : e '' (U ∩ Γ) ∩ normalCylinder h r₀ =
      {z | z ∈ normalCylinder h r₀ ∧ z.fst = φ z.snd ∧ z.snd ∈ S ∩ W} := by
    ext z; constructor
    · rintro ⟨⟨x', ⟨hx'U, hx'Γ⟩, rfl⟩, hzCyl⟩
      have hz : e x' ∈ {z | z ∈ normalCylinder h r₀ ∧ z.fst = φ z.snd ∧ z.snd ∈ S} := by
        rw [← heq]; exact ⟨⟨x', hx'Γ, rfl⟩, hzCyl⟩
      have hgraph : normalGraphEmbedding φ (e x').snd = e x' :=
        (WithLp.ext_iff 2).2 (Prod.ext (by simp [hz.2.1]) (by simp))
      refine ⟨hzCyl, hz.2.1, hz.2.2, ?_⟩
      change e.symm (normalGraphEmbedding φ (e x').snd) ∈ U; rwa [hgraph, e.symm_apply_apply]
    · rintro ⟨hzCyl, hzfst, hzS, hzW⟩
      have hz : z ∈ e '' Γ ∩ normalCylinder h r₀ := by rw [heq]; exact ⟨hzCyl, hzfst, hzS⟩
      rcases hz.1 with ⟨x', hx'Γ, rfl⟩
      have hgraph : normalGraphEmbedding φ (e x').snd = e x' :=
        (WithLp.ext_iff 2).2 (Prod.ext (by simp [hzfst]) (by simp))
      exact ⟨⟨x', ⟨by simpa [W, hgraph] using hzW, hx'Γ⟩, rfl⟩, hzCyl⟩
  have h0_cl : (0 : EuclideanSpace ℝ (Fin (d - 1))) ∈ closure (V ∩ W) := by
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.isOpen_iff.mp
      (isOpen_normalCylinder (E := EuclideanSpace ℝ (Fin (d - 1))) h r₀) 0
      (zero_mem_normalCylinder hh hr₀)
    rw [Metric.mem_closure_iff]; intro ε hε
    have hx_e : (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) ∈ closure (e '' (U ∩ Γ)) := by
      rw [← hex, ← e.coe_toHomeomorph, ← e.toHomeomorph.image_closure, e.coe_toHomeomorph]
      exact mem_image_of_mem e hx
    obtain ⟨z, hz_img, hz_dist⟩ := Metric.mem_closure_iff.mp hx_e (min δ₁ ε) (lt_min hδ₁ hε)
    have hzCyl : z ∈ normalCylinder h r₀ :=
      hδ₁_sub (mem_ball.mpr ((dist_comm 0 z ▸ hz_dist).trans_le (min_le_left _ _)))
    have hz_mem : z ∈ {z | z ∈ normalCylinder h r₀ ∧ z.fst = φ z.snd ∧ z.snd ∈ S ∩ W} := by
      rw [← heq']; exact ⟨hz_img, hzCyl⟩
    have hdist_snd : dist (0 : EuclideanSpace ℝ (Fin (d - 1))) z.snd < ε :=
      (WithLp.dist_snd_le (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) z).trans_lt
        (hz_dist.trans_le (min_le_right _ _))
    obtain ⟨y, hyVW, hy_dist⟩ := Metric.mem_closure_iff.mp (hS'_cl hz_mem.2.2)
      (ε - dist 0 z.snd) (sub_pos.mpr hdist_snd)
    exact ⟨y, hyVW, (dist_triangle 0 z.snd y).trans_lt (by linarith)⟩
  exact ⟨e, h, r₀, L, φ, V ∩ W, S ∩ W, hh, hr₀, hφ, hex, hφ0, hV.inter hW, h0_cl,
    inter_subset_inter_left W hVS, hS'_cl, hSm.inter hW.measurableSet, heq'⟩

/-- Being a Lipschitz hypersurface is preserved under ambient affine isometries. -/
theorem IsLipschitzHypersurface.image_affineIsometryEquiv
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsLipschitzHypersurface (g '' Γ) := by
  refine ⟨hΓ.dim_pos, g.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hΓ.measurableSet,
    fun y hy ↦ ?_⟩
  rw [← g.coe_toHomeomorph, ← g.toHomeomorph.image_closure, g.coe_toHomeomorph] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨e, h, r₀, L, φ, V, S, hh, hr₀, hφ, hex, hφ0, hV, h0V, hVS, hSV, hSm, heq⟩ := hΓ.2.2 x hx
  refine ⟨g.symm.trans e, h, r₀, L, φ, V, S, hh, hr₀, hφ, by simp [hex], hφ0, hV, h0V, hVS,
    hSV, hSm, ?_⟩
  simpa [AffineIsometryEquiv.coe_trans, image_image, Function.comp_apply] using heq

/-- Being a Lipschitz hypersurface is invariant under ambient affine isometries. -/
theorem isLipschitzHypersurface_image_affineIsometryEquiv_iff
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsLipschitzHypersurface (g '' Γ) ↔ IsLipschitzHypersurface Γ :=
  ⟨fun h ↦ by simpa [image_image] using h.image_affineIsometryEquiv g.symm,
    fun h ↦ h.image_affineIsometryEquiv g⟩

/-- Every affine hyperplane $\{x \in \mathbb{R}^d : \langle \xi, x \rangle = c\}$ ($\xi \neq 0$)
is a Lipschitz hypersurface. -/
theorem isLipschitzHypersurface_hyperplane {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) (c : ℝ) :
    IsLipschitzHypersurface {x : EuclideanSpace ℝ (Fin d) | ⟪ξ, x⟫_ℝ = c} := by
  have hd : 0 < d := by
    by_contra h0; have hd0 : d = 0 := by omega
    subst hd0; exact hξ (Subsingleton.elim ξ 0)
  have hH_closed : IsClosed {x : EuclideanSpace ℝ (Fin d) | ⟪ξ, x⟫_ℝ = c} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  let u : EuclideanSpace ℝ (Fin d) := ‖ξ‖⁻¹ • ξ
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ_pos.le), inv_mul_cancel₀ hξ_pos.ne']
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ 1
  let Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (ℝ ∙ (u - e₀))ᗮ.reflection
  have hQu : Q u = e₀ := Submodule.reflection_sub (hu_norm.trans (by simp [e₀]))
  have hv_inner (w : EuclideanSpace ℝ (Fin d)) : verticalCoord w = ⟪e₀, w⟫_ℝ := by
    simp [e₀, EuclideanSpace.inner_single_left, verticalCoord_apply_of_pos hd]
  refine ⟨hd, hH_closed.measurableSet, fun x hx ↦ ?_⟩
  rw [hH_closed.closure_eq] at hx
  let e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
    (AffineIsometryEquiv.constVAdd ℝ _ (-x)).trans
      (Q.toAffineIsometryEquiv.trans (euclideanSplitEquiv hd).toAffineIsometryEquiv)
  have he_fst (y) : (e y).fst = ‖ξ‖⁻¹ * (⟪ξ, y⟫_ℝ - c) := by
    simp only [e, AffineIsometryEquiv.coe_trans, Function.comp_apply,
      LinearIsometryEquiv.coe_toAffineIsometryEquiv, fst_euclideanSplitEquiv,
      AffineIsometryEquiv.coe_constVAdd, vadd_eq_add]
    rw [hv_inner, ← hQu, Q.inner_map_map, show -x + y = y - x by abel,
      real_inner_smul_left, inner_sub_right, hx.out]
  refine ⟨e, 1, 1, 0, 0, univ, univ, zero_lt_one, zero_lt_one, LipschitzWith.const 0,
    by simp [e, vadd_eq_add], rfl, isOpen_univ, by simp, subset_rfl, by simp,
    MeasurableSet.univ, ?_⟩
  ext z; constructor
  · rintro ⟨⟨y, hyH, rfl⟩, hzCyl⟩; refine ⟨hzCyl, ?_, mem_univ _⟩
    rw [he_fst, hyH.out, sub_self, mul_zero]; rfl
  · rintro ⟨hzCyl, hzfst, _⟩; refine ⟨⟨e.symm z, ?_, e.apply_symm_apply z⟩, hzCyl⟩
    change ⟪ξ, e.symm z⟫_ℝ = c
    have h1 := he_fst (e.symm z); rw [e.apply_symm_apply, hzfst] at h1
    change (0 : ℝ) = ‖ξ‖⁻¹ * (⟪ξ, e.symm z⟫_ℝ - c) at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left (inv_ne_zero hξ_pos.ne'))

/-- The frontier $\partial\Omega$ of every domain $\Omega \subseteq \mathbb{R}^d$ with a
uniformly Lipschitz boundary is a Lipschitz hypersurface. -/
theorem HasLipschitzBoundary.isLipschitzHypersurface_frontier {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : HasLipschitzBoundary r₀ M Ω) :
    IsLipschitzHypersurface (frontier Ω) := by
  rcases hasLipschitzBoundary_iff.mp h with ⟨hd, hr₀, hM, _, hcharts⟩
  refine ⟨hd, isClosed_frontier.measurableSet, fun x hx ↦ ?_⟩
  rw [isClosed_frontier.closure_eq] at hx
  obtain ⟨C, hcent, h0, hlip, hmatch⟩ := hcharts x hx
  let e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
    (AffineIsometryEquiv.constVAdd ℝ _ (-C.center)).trans
      (C.rotation.toAffineIsometryEquiv.trans (euclideanSplitEquiv hd).toAffineIsometryEquiv)
  have he_symm (w) : e.symm w = C.fromCoord ((euclideanSplitEquiv hd).symm w) :=
    e.symm_apply_eq.mpr (by
      simp only [e, AffineIsometryEquiv.coe_trans, Function.comp_apply,
        AffineIsometryEquiv.coe_constVAdd, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
        BoundaryGraphChart.fromCoord_apply, vadd_eq_add, neg_add_cancel_left,
        LinearIsometryEquiv.apply_symm_apply])
  have hcyl_iff (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :
      w ∈ normalCylinder ((2 * M + 2) * r₀) r₀ ↔
        (euclideanSplitEquiv hd).symm w ∈ boundaryCylinder d r₀ M := by
    rw [mem_normalCylinder, mem_boundaryCylinder]
    simp only [euclideanSplitEquiv_symm_apply, tangentialCoord_euclideanSplitJoin,
      verticalCoord_euclideanSplitJoin hd, abs_lt]; tauto
  have hlipW : LipschitzWith M.toNNReal C.profile := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM.le]; exact hlip a b
  refine ⟨e, (2 * M + 2) * r₀, r₀, M.toNNReal, C.profile, univ, univ, by positivity, hr₀, hlipW,
    by simp [e, hcent, vadd_eq_add], h0, isOpen_univ, by simp, subset_rfl, by simp,
    MeasurableSet.univ, ?_⟩
  ext w
  have hfr_match : C.fromCoord ((euclideanSplitEquiv hd).symm w) ∈ frontier Ω ∧
      (euclideanSplitEquiv hd).symm w ∈ boundaryCylinder d r₀ M ↔
      (euclideanSplitEquiv hd).symm w ∈ boundaryCylinder d r₀ M ∧ w.fst = C.profile w.snd := by
    have hm := Set.ext_iff.mp (BoundaryGraphChart.matchesCylinder_iff.mp hmatch).2
      ((euclideanSplitEquiv hd).symm w)
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq] at hm
    have hv : verticalCoord ((euclideanSplitEquiv hd).symm w) = w.fst := by simp [hd]
    have ht : tangentialCoord ((euclideanSplitEquiv hd).symm w) = w.snd := by simp
    rwa [hv, ht] at hm
  constructor
  · rintro ⟨⟨z, hzF, rfl⟩, hwCyl⟩
    have hz_mem : C.fromCoord ((euclideanSplitEquiv hd).symm (e z)) ∈ frontier Ω := by
      rwa [← he_symm, e.symm_apply_apply]
    exact ⟨hwCyl, (hfr_match.mp ⟨hz_mem, (hcyl_iff (e z)).mp hwCyl⟩).2, mem_univ _⟩
  · rintro ⟨hwCyl, hwfst, _⟩
    exact ⟨⟨e.symm w, by rw [he_symm]; exact (hfr_match.mpr ⟨(hcyl_iff w).mp hwCyl, hwfst⟩).1,
      e.apply_symm_apply w⟩, hwCyl⟩

/-- The frontier $\partial\Omega$ of every bounded Lipschitz domain is a Lipschitz hypersurface. -/
theorem IsBoundedLipschitzDomain.isLipschitzHypersurface_frontier
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) :
    IsLipschitzHypersurface (frontier Ω) := by
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, _, _, hL⟩
  exact hL.isLipschitzHypersurface_frontier

/-- Every Euclidean sphere `Metric.sphere c R` ($d > 0$, $R > 0$) is a Lipschitz hypersurface. -/
theorem isLipschitzHypersurface_sphere (hd : 0 < d) (c : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) : IsLipschitzHypersurface (sphere c R) := by
  rw [← frontier_ball c hR.ne']
  exact (isBoundedLipschitzDomain_ball hd c hR).isLipschitzHypersurface_frontier

/-- Intersecting the frontier $\partial\Omega$ of a domain with uniformly Lipschitz boundary with
any open set $U$ yields a Lipschitz hypersurface. -/
theorem HasLipschitzBoundary.isLipschitzHypersurface_inter_frontier {r₀ M : ℝ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (h : HasLipschitzBoundary r₀ M Ω) (hU : IsOpen U) :
    IsLipschitzHypersurface (U ∩ frontier Ω) :=
  h.isLipschitzHypersurface_frontier.inter_open hU

/-- Negative witness: the whole space $\mathbb{R}^d$ is never a Lipschitz hypersurface. -/
theorem not_isLipschitzHypersurface_univ :
    ¬ IsLipschitzHypersurface (univ : Set (EuclideanSpace ℝ (Fin d))) := by
  intro hΓ
  obtain ⟨e, h, r₀, L, φ, V, S, hh, hr₀, _, _, hφ0, _, _, _, _, _, heq⟩ := hΓ.2.2 0 (by simp)
  let z₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) := WithLp.toLp 2 (h / 2, 0)
  have hz₀_mem : z₀ ∈ e '' univ ∩ normalCylinder h r₀ := ⟨⟨e.symm z₀, mem_univ _,
    e.apply_symm_apply z₀⟩, by rw [mem_normalCylinder]; simp only [z₀, WithLp.toLp_fst,
      WithLp.toLp_snd, norm_zero]; exact ⟨by linarith, by linarith, hr₀⟩⟩
  rw [heq] at hz₀_mem
  have hzero : h / 2 = 0 := by simpa [z₀, hφ0] using hz₀_mem.2.1
  linarith

end HypersurfaceWitnesses

/-! ### 3. Essential Boundary and Reduced Boundary of Bounded Lipschitz Domains -/

section EssentialAndReducedBoundary

variable {d : ℕ}

private lemma volume_ball_euclidean_eq (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    volume (ball (0 : EuclideanSpace ℝ (Fin m)) δ) =
      ENNReal.ofReal (δ ^ m) * volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, ENNReal.ofReal_one, one_mul, volume_eq_one_of_subsingleton ⟨0, mem_ball_self hδ⟩,
      volume_eq_one_of_subsingleton ⟨0, mem_ball_self zero_lt_one⟩]
  · have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hm)
    rw [Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin m)) hδ,
      finrank_euclideanSpace_fin]

/-- Every frontier point of a domain with uniformly Lipschitz boundary lies in its measure-theoretic
essential boundary (via interior and exterior cones of positive volume proportion). -/
theorem HasLipschitzBoundary.frontier_subset_essentialBoundary {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : HasLipschitzBoundary r₀ M Ω) :
    frontier Ω ⊆ essentialBoundary volume Ω := by
  rcases hasLipschitzBoundary_iff.mp h with ⟨hd, hr₀, hM, hopen, hcharts⟩
  intro x hx; obtain ⟨C, hcent, h0, hlip, hmatch⟩ := hcharts x hx
  let k : ℝ := √(1 + (M + 2) ^ 2)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by positivity)
  have hk_ge : 1 ≤ k := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (M + 2)])
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let g : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (euclideanSplitEquiv hd).symm.toAffineIsometryEquiv.trans
      (C.rotation.symm.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ _ C.center))
  have hg_apply (w) : g w = C.fromCoord ((euclideanSplitEquiv hd).symm w) := by
    simp only [g, AffineIsometryEquiv.coe_trans, Function.comp_apply,
      AffineIsometryEquiv.coe_constVAdd, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
      BoundaryGraphChart.fromCoord_apply, vadd_eq_add, add_comm]
  have hg_dist (w) : dist (g w) x = ‖w‖ := by
    rw [hg_apply, BoundaryGraphChart.fromCoord_apply, ← hcent, dist_eq_norm, add_sub_cancel_left,
      C.rotation.symm.norm_map, (euclideanSplitEquiv hd).symm.norm_map]
  let ω : ℝ≥0∞ := volume (ball (0 : E) 1)
  have hω_pos : ω ≠ 0 := (measure_ball_pos volume (0 : E) one_pos).ne'
  let c : ℝ≥0∞ := ENNReal.ofReal ((2 * k) ^ d) * ω⁻¹
  have hc : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hω_pos)
  have hcone_meas (a b δ : ℝ) : MeasurableSet
      {w : WithLp 2 (ℝ × E) | w.fst ∈ Ioo a b ∧ w.snd ∈ ball 0 δ} :=
    (measurableSet_Ioo.preimage (WithLp.prod_continuous_ofLp 2 ℝ E).fst.measurable).inter
      (measurableSet_ball.preimage (WithLp.prod_continuous_ofLp 2 ℝ E).snd.measurable)
  have hcone_vol (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) (hab : b - a = δ) :
      volume {w : WithLp 2 (ℝ × E) | w.fst ∈ Ioo a b ∧ w.snd ∈ ball 0 δ} =
        ENNReal.ofReal (δ ^ d) * ω := by
    have hpre : WithLp.toLp 2 ⁻¹'
        {w : WithLp 2 (ℝ × E) | w.fst ∈ Ioo a b ∧ w.snd ∈ ball 0 δ} =
        Ioo a b ×ˢ ball (0 : E) δ := by ext p; simp
    have hd_pow : δ * δ ^ (d - 1) = δ ^ d := by
      calc δ * δ ^ (d - 1) = δ ^ 1 * δ ^ (d - 1) := by rw [pow_one]
        _ = δ ^ (1 + (d - 1)) := (pow_add δ 1 (d - 1)).symm
        _ = δ ^ d := by rw [Nat.add_sub_cancel' hd]
    rw [← (WithLp.volume_preserving_toLp ℝ E).measure_preimage
        (hcone_meas a b δ).nullMeasurableSet, hpre, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, hab, volume_ball_euclidean_eq (d - 1) hδ, ← mul_assoc,
      ← ENNReal.ofReal_mul hδ.le, hd_pow]
  have hg_vol (S : Set (WithLp 2 (ℝ × E))) (hS : MeasurableSet S) : volume (g '' S) = volume S := by
    rw [show g '' S = g.symm ⁻¹' S from g.toEquiv.image_eq_preimage_symm S]
    exact g.symm.measurePreserving.measure_preimage hS.nullMeasurableSet
  have hcone_bound : ∀ r ∈ Ioo 0 r₀, ENNReal.ofReal (r ^ d) ≤ c * volume (Ω ∩ ball x r) ∧
      ENNReal.ofReal (r ^ d) ≤ c * volume (Ωᶜ ∩ ball x r) := by
    intro r hr; let δ : ℝ := r / (2 * k)
    have hδ : 0 < δ := div_pos hr.1 (by positivity); have hMδ : 0 < M * δ := mul_pos hM hδ
    let Bpos : Set (WithLp 2 (ℝ × E)) :=
      {w | w.fst ∈ Ioo ((M + 1) * δ) ((M + 2) * δ) ∧ w.snd ∈ ball 0 δ}
    let Bneg : Set (WithLp 2 (ℝ × E)) :=
      {w | w.fst ∈ Ioo (-(M + 2) * δ) (-(M + 1) * δ) ∧ w.snd ∈ ball 0 δ}
    have hnorm_in {w : WithLp 2 (ℝ × E)} (h1 : |w.fst| < (M + 2) * δ) (h2 : w.snd ∈ ball 0 δ) :
        dist (g w) x < r ∧ (euclideanSplitEquiv hd).symm w ∈ boundaryCylinder d r₀ M := by
      have hw_sq : ‖w‖ ^ 2 < (r / 2) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
        have hs1 := (sq_lt_sq₀ (abs_nonneg _) (mul_nonneg (by linarith) hδ.le)).mpr h1
        have hs2 := (sq_lt_sq₀ (norm_nonneg _) hδ.le).mpr (mem_ball_zero_iff.mp h2)
        have hk_sq : k ^ 2 = 1 + (M + 2) ^ 2 := Real.sq_sqrt (by positivity)
        have hδk : (1 + (M + 2) ^ 2) * δ ^ 2 = (r / 2) ^ 2 := by
          dsimp only [δ]; rw [← hk_sq]; field_simp
        nlinarith
      refine ⟨(hg_dist w).symm ▸ (lt_of_pow_lt_pow_left₀ 2 (div_nonneg hr.1.le zero_le_two)
        hw_sq).trans (half_lt_self hr.1), ?_⟩
      rw [mem_boundaryCylinder, euclideanSplitEquiv_symm_apply, tangentialCoord_euclideanSplitJoin,
        verticalCoord_euclideanSplitJoin hd]
      have hδ_le : δ ≤ r₀ / 2 := (div_le_div_of_nonneg_left hr.1.le zero_lt_two
        (by linarith)).trans (by gcongr; exact hr.2.le)
      have hM_lt : (M + 2) * δ < (2 * M + 2) * r₀ := by
        nlinarith [mul_le_mul_of_nonneg_left hδ_le (by linarith : 0 ≤ M + 2), hM, hr₀]
      exact ⟨(mem_ball_zero_iff.mp h2).trans ((div_lt_self hr.1 (by linarith)).trans hr.2),
        h1.trans hM_lt⟩
    have hpos_sub : g '' Bpos ⊆ Ω ∩ ball x r := by
      rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
      obtain ⟨hball, hcyl⟩ := hnorm_in (abs_lt.mpr ⟨by linarith [hw1.1], hw1.2⟩) hw2
      refine ⟨?_, hball⟩
      have hp_le : |C.profile w.snd| ≤ M * ‖w.snd‖ := by simpa [h0] using hlip w.snd 0
      have hprof : C.profile w.snd < w.fst := by
        linarith [(le_abs_self _).trans (hp_le.trans (mul_le_mul_of_nonneg_left
          (mem_ball_zero_iff.mp hw2).le hM.le)), hw1.1]
      have hm : (euclideanSplitEquiv hd).symm w ∈ C.toCoord '' Ω ∩ boundaryCylinder d r₀ M := by
        rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1]
        exact ⟨hcyl, by rwa [euclideanSplitEquiv_symm_apply, tangentialCoord_euclideanSplitJoin,
          verticalCoord_euclideanSplitJoin hd]⟩
      simpa [hg_apply, C.mem_image_toCoord] using hm.1
    have hneg_sub : g '' Bneg ⊆ Ωᶜ ∩ ball x r := by
      rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
      obtain ⟨hball, hcyl⟩ := hnorm_in (abs_lt.mpr ⟨by linarith [hw1.1], by linarith [hw1.2]⟩) hw2
      refine ⟨fun hgΩ ↦ ?_, hball⟩
      have hm : (euclideanSplitEquiv hd).symm w ∈ C.toCoord '' Ω ∩ boundaryCylinder d r₀ M :=
        ⟨C.mem_image_toCoord.mpr (by simpa [hg_apply] using hgΩ), hcyl⟩
      rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1, mem_ofPred_eq] at hm
      simp only [euclideanSplitEquiv_symm_apply, tangentialCoord_euclideanSplitJoin,
        verticalCoord_euclideanSplitJoin hd] at hm
      have hp_le : |C.profile w.snd| ≤ M * ‖w.snd‖ := by simpa [h0] using hlip w.snd 0
      have hp_lt : -(M * δ) ≤ C.profile w.snd := by
        linarith [neg_abs_le (C.profile w.snd),
          mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw2).le hM.le]
      linarith [hm.2, hw1.2]
    have hr_eq : ENNReal.ofReal (r ^ d) = c * (ENNReal.ofReal (δ ^ d) * ω) := by
      have hpow : r ^ d = (2 * k) ^ d * δ ^ d := by
        rw [← mul_pow]; congr 1; dsimp only [δ]; field_simp
      rw [hpow, ENNReal.ofReal_mul (by positivity)]
      calc ENNReal.ofReal ((2 * k) ^ d) * ENNReal.ofReal (δ ^ d)
          = ENNReal.ofReal ((2 * k) ^ d) * ((ω⁻¹ * ω) * ENNReal.ofReal (δ ^ d)) := by
            rw [ENNReal.inv_mul_cancel hω_pos measure_ball_lt_top.ne, one_mul]
        _ = c * (ENNReal.ofReal (δ ^ d) * ω) := by dsimp only [c]; ring
    refine ⟨?_, ?_⟩
    · rw [hr_eq, ← hcone_vol ((M + 1) * δ) ((M + 2) * δ) hδ (by ring),
        ← hg_vol Bpos (hcone_meas _ _ _)]
      exact mul_le_mul_right (measure_mono hpos_sub) _
    · rw [hr_eq, ← hcone_vol (-(M + 2) * δ) (-(M + 1) * δ) hδ (by ring),
        ← hg_vol Bneg (hcone_meas _ _ _)]
      exact mul_le_mul_right (measure_mono hneg_sub) _
  rw [mem_essentialBoundary, mem_essentialInterior, mem_essentialExterior]
  refine ⟨fun h1 ↦ ?_, ?_⟩
  · have hcomp : HasDensityAt volume Ωᶜ x 0 := by
      simpa using h1.compl hopen.measurableSet.nullMeasurableSet
        (Metric.eventually_measure_closedBall_ne_zero_ne_top volume x)
    refine not_hasDensityAt_zero_of_eventually_ofReal_pow_le_mul_measure_inter_ball hc ?_ hcomp
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    rw [finrank_euclideanSpace_fin]; exact (hcone_bound r hr).2
  · refine not_hasDensityAt_zero_of_eventually_ofReal_pow_le_mul_measure_inter_ball hc ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    rw [finrank_euclideanSpace_fin]; exact (hcone_bound r hr).1

/-- Every frontier point of a bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ lies in
its measure-theoretic essential boundary $\partial^e \Omega$. -/
theorem IsBoundedLipschitzDomain.frontier_subset_essentialBoundary
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) :
    frontier Ω ⊆ essentialBoundary volume Ω := by
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, _, _, hL⟩
  exact hL.frontier_subset_essentialBoundary

private lemma restrict_reducedBoundary_mono_opens {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U Ω : Opens E} (hU : U ≤ Ω) {s : Set E} (hs : HasLocallyFinitePerimeterOn volume Ω s) :
    μHE[finrank ℝ E - 1].restrict (reducedBoundary volume U s) =
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)).restrict U := by
  rw [← map_variationMeasure_eq_restrict_reducedBoundary U s,
    ← map_variationMeasure_eq_restrict_reducedBoundary Ω s]
  have hcomp : ((↑) : U → E) = ((↑) : Ω → E) ∘ Set.inclusion (SetLike.coe_subset_coe.2 hU) := rfl
  rw [hcomp, ← Measure.map_map measurable_subtypeVal (continuous_inclusion _).measurable,
    map_inclusion_variationMeasure hs.locallyIntegrableOn
      (fun _ ↦ hs.exists_opens_totalVariationOn_ne_top) hU]
  ext A hA
  rw [Measure.map_apply measurable_subtypeVal hA,
    Measure.restrict_apply' (U.isOpen.measurableSet.preimage measurable_subtypeVal),
    Measure.restrict_apply' U.isOpen.measurableSet,
    Measure.map_apply measurable_subtypeVal (hA.inter U.isOpen.measurableSet)]; congr 1

private lemma frontier_subset_reducedBoundary_fin_one
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    frontier Ω ⊆ reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) Ω := by
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, r₀, M, hL⟩
  rcases hasLipschitzBoundary_iff.mp hL with ⟨_, hr₀, hM, _, hcharts⟩
  intro x hx; obtain ⟨C, hcent, h0, _, hmatch⟩ := hcharts x hx
  let r : ℝ := ((2 * M + 2) * r₀) / 2
  have ha_pos : 0 < (2 * M + 2) * r₀ := by positivity
  have hr_pos : 0 < r := half_pos ha_pos
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let ν : EuclideanSpace ℝ (Fin 1) := -(C.rotation.symm e₀)
  have hν_norm : ‖ν‖ = 1 := by simp [ν, e₀]
  have hprof0 : ∀ y' : EuclideanSpace ℝ (Fin 0), C.profile y' = 0 := fun y' ↦ by
    rw [show y' = 0 from by ext i; exact Fin.elim0 i, h0]
  have hsq_inner (v : EuclideanSpace ℝ (Fin 1)) : ⟪v, ν⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
    have hν0_sq : ν 0 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq ν
      rw [hν_norm, one_pow, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at h1; exact h1.symm
    have hiv : ⟪v, ν⟫_ℝ = v 0 * ν 0 := by simp [PiLp.inner_apply, mul_comm]
    have hvn : ‖v‖ ^ 2 = v 0 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    rw [hiv, mul_pow, hν0_sq, mul_one, hvn]
  let c₀ : EuclideanSpace ℝ (Fin 1) := x - r • ν
  let U : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨ball x r, isOpen_ball⟩
  have hinter : Ω ∩ (U : Set _) = ball c₀ r ∩ (U : Set _) := by
    ext z; refine and_congr_left fun hzU ↦ ?_
    have hz_dist : ‖z - x‖ < r := by simpa [U, mem_ball, dist_eq_norm] using hzU
    have hcyl : C.toCoord z ∈ boundaryCylinder 1 r₀ M := by
      have ht0 : tangentialCoord (C.toCoord z) = 0 := by ext i; exact absurd i.isLt (by omega)
      rw [mem_boundaryCylinder, ht0, norm_zero, verticalCoord_apply_of_pos one_pos]
      refine ⟨hr₀, (PiLp.norm_apply_le (C.toCoord z) (0 : Fin 1)).trans_lt ?_⟩
      rw [show ‖C.toCoord z‖ = ‖z - x‖ from by
        rw [BoundaryGraphChart.toCoord_apply, hcent, C.rotation.norm_map]]
      exact hz_dist.trans (half_lt_self ha_pos)
    have hm_iff : z ∈ Ω ↔ 0 < verticalCoord (C.toCoord z) := by
      have hm := Set.ext_iff.mp (BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1 (C.toCoord z)
      simp only [mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord, mem_ofPred_eq, hprof0]
        at hm
      exact ⟨fun hzΩ ↦ (hm.mp ⟨hzΩ, hcyl⟩).2, fun hv ↦ (hm.mpr ⟨hcyl, hv⟩).1⟩
    have hv_inner : verticalCoord (C.toCoord z) = -⟪z - x, ν⟫_ℝ := by
      rw [verticalCoord_apply_of_pos one_pos, BoundaryGraphChart.toCoord_apply, hcent]
      have h1 : (C.rotation (z - x)) ⟨1 - 1, Nat.sub_lt one_pos one_pos⟩ =
          ⟪e₀, C.rotation (z - x)⟫_ℝ := by simp [e₀, EuclideanSpace.inner_single_left]
      rw [h1, real_inner_comm, ← C.rotation.symm.inner_map_map, C.rotation.symm_apply_apply]
      simp [ν, inner_neg_right]
    have hball_iff : z ∈ ball c₀ r ↔ ⟪z - x, ν⟫_ℝ < 0 := by
      rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr_pos.le]
      have hsq : ‖z - c₀‖ ^ 2 = ‖z - x‖ ^ 2 + 2 * r * ⟪z - x, ν⟫_ℝ + r ^ 2 := by
        rw [show z - c₀ = (z - x) + r • ν by simp [c₀]; abel, norm_add_sq_real, norm_smul,
          Real.norm_of_nonneg hr_pos.le, hν_norm, mul_one, real_inner_smul_right]; ring
      rw [hsq, ← hsq_inner (z - x)]
      have hpos2r : 0 < ⟪z - x, ν⟫_ℝ + 2 * r := by
        have hlt : |⟪z - x, ν⟫_ℝ| < r := by
          rw [← sq_lt_sq₀ (abs_nonneg _) hr_pos.le, sq_abs, hsq_inner]
          exact (sq_lt_sq₀ (norm_nonneg _) hr_pos.le).mpr hz_dist
        linarith [(abs_lt.mp hlt).1]
      exact ⟨fun hlt ↦ by nlinarith, fun hlt ↦ by nlinarith⟩
    rw [hm_iff, hv_inner, hball_iff]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hae : Ω =ᵐ[volume.restrict (U : Set _)] ball c₀ r :=
    (ae_restrict_mem U.isOpen.measurableSet).mono fun z hzU ↦
      ⟨fun h ↦ (Set.ext_iff.mp hinter z |>.mp ⟨h, hzU⟩).1,
        fun h ↦ (Set.ext_iff.mp hinter z |>.mpr ⟨h, hzU⟩).1⟩
  have hx_ball : x ∈ reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) (ball c₀ r) := by
    rw [reducedBoundary_ball hr_pos, mem_sphere, dist_eq_norm, show x - c₀ = r • ν by simp [c₀],
      norm_smul, Real.norm_of_nonneg hr_pos.le, hν_norm, mul_one]
  have h_mem_iff (s : Set (EuclideanSpace ℝ (Fin 1)))
      (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) s) :
      x ∈ reducedBoundary volume U s ↔
        x ∈ reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) s := by
    have hm := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦ μ {x})
      (restrict_reducedBoundary_mono_opens (le_top : U ≤ ⊤) hs)
    rw [finrank_euclideanSpace_fin, Nat.sub_self,
      Measure.restrict_apply (measurableSet_singleton x),
      Measure.restrict_apply (measurableSet_singleton x),
      Measure.restrict_apply ((measurableSet_singleton x).inter U.isOpen.measurableSet),
      Measure.euclideanHausdorffMeasure_zero, hausdorffMeasure_zero_eq_count] at hm
    have hxU : x ∈ (U : Set _) := mem_ball_self hr_pos
    by_cases h1 : x ∈ reducedBoundary volume U s <;>
      by_cases h2 : x ∈ reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) s <;>
      simp [h1, h2, hxU] at hm ⊢
  rw [← h_mem_iff Ω hΩ.hasLocallyFinitePerimeterOn, reducedBoundary_congr_ae hae, h_mem_iff
    (ball c₀ r) (isBoundedLipschitzDomain_ball one_pos c₀ hr_pos).hasLocallyFinitePerimeterOn]
  exact hx_ball

/-- On every bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ (in all dimensions
$d > 0$), the Euclidean surface measure `TauCeti.PDE.euclideanSurfaceMeasure Ω` coincides with
$\mathcal{H}^{d-1}_{\mathrm{Euc}} \llcorner \partial^* \Omega$. -/
theorem IsBoundedLipschitzDomain.euclideanSurfaceMeasure_eq_restrict_reducedBoundary
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) :
    euclideanSurfaceMeasure Ω =
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (reducedBoundary volume ⊤ Ω) := by
  have hd : 0 < d := hΩ.dim_pos
  rw [euclideanSurfaceMeasure_def]; refine Measure.restrict_congr_set ?_
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with hd1 | hd2
  · have hd1' : d = 1 := hd1.symm; subst hd1'
    rw [Subset.antisymm (frontier_subset_reducedBoundary_fin_one hΩ)
      reducedBoundary_subset_frontier]
  · have hfr_eb : frontier Ω = essentialBoundary volume Ω :=
      Subset.antisymm hΩ.frontier_subset_essentialBoundary essentialBoundary_subset_frontier
    have hae := hΩ.hasLocallyFinitePerimeterOn.essentialBoundary_inter_ae_eq_reducedBoundary
      (by simpa [finrank_euclideanSpace_fin] using Nat.succ_le_of_lt hd2)
    simpa only [Opens.coe_top, inter_univ, finrank_euclideanSpace_fin, ← hfr_eb] using hae

end EssentialAndReducedBoundary

/-! ### 4. Euclidean Sobolev Trace on Bounded Lipschitz Hypersurfaces -/

section HypersurfaceTraceHelpers

open scoped ContDiff Gradient

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def lpRestrictL {F : Type*} [MeasurableSpace F] {σ₁ σ₂ : Measure F} (hle : σ₁ ≤ σ₂) :
    Lp ℝ p σ₂ →L[ℝ] Lp ℝ p σ₁ :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by simpa [one_smul] using hle)

private lemma coeFn_lpRestrictL {F : Type*} [MeasurableSpace F] {σ₁ σ₂ : Measure F}
    (hle : σ₁ ≤ σ₂) (g : Lp ℝ p σ₂) : (lpRestrictL hle g : F → ℝ) =ᵐ[σ₁] g :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by simpa [one_smul] using hle) g

private lemma continuous_indicator_mul_of_tsupport_subset {F : Type*} [NormedAddCommGroup F]
    {Ω : Set F} (hΩ : IsOpen Ω) {η f : F → ℝ} (hη : Continuous η) (hts : tsupport η ⊆ Ω)
    (hf : ContinuousOn f (closure Ω)) : Continuous (Ω.indicator fun x ↦ η x * f x) := by
  classical
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hxΩ : x ∈ Ω
  · refine ((hη.continuousOn.mul (hf.mono subset_closure)).continuousAt
      (hΩ.mem_nhds hxΩ)).congr ?_
    filter_upwards [hΩ.mem_nhds hxΩ] with y hy; simp [indicator_of_mem hy]
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds (fun h ↦ hxΩ (hts h))] with y hy
    have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hy
    by_cases hyΩ : y ∈ Ω <;> simp [indicator, hyΩ, hη0]

private lemma map_snd_hausdorffMeasure_restrict_le {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {h r₀ : ℝ} {L : ℝ≥0} {φ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin (d - 1)))}
    (heq : e '' Γ ∩ normalCylinder h r₀ =
      {z | z ∈ normalCylinder h r₀ ∧ z.fst = φ z.snd ∧ z.snd ∈ S})
    (hφ : LipschitzWith L φ) :
    ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (Γ ∩ e ⁻¹' normalCylinder h r₀)).map (fun x ↦ (e x).snd) ≤
      (((L + 1 : ℝ≥0) : ℝ≥0∞) ^ (d - 1)) •
        (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))) := by
  let E := EuclideanSpace ℝ (Fin (d - 1)); let F := EuclideanSpace ℝ (Fin d)
  have hm : Measurable (fun x : F ↦ (e x).snd) := e.measurable_snd_apply
  refine Measure.le_iff.mpr fun A hA ↦ ?_
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), IsSMulApply.smul_apply,
    smul_eq_mul]
  have hsub : (fun x : F ↦ (e x).snd) ⁻¹' A ∩ (Γ ∩ e ⁻¹' normalCylinder h r₀) ⊆
      (fun y : E ↦ e.symm (normalGraphEmbedding φ y)) '' A := by
    rintro x ⟨hxA, hxΓ, hxCyl⟩
    have hz : e x ∈ {z | z ∈ normalCylinder h r₀ ∧ z.fst = φ z.snd ∧ z.snd ∈ S} := by
      rw [← heq]; exact ⟨⟨x, hxΓ, rfl⟩, hxCyl⟩
    have hgraph : normalGraphEmbedding φ (e x).snd = e x :=
      (WithLp.ext_iff 2).2 (Prod.ext (by simp [hz.2.1]) (by simp))
    refine ⟨(e x).snd, hxA, ?_⟩; dsimp only; rw [hgraph, e.symm_apply_apply]
  calc μHE[d - 1] ((fun x : F ↦ (e x).snd) ⁻¹' A ∩ (Γ ∩ e ⁻¹' normalCylinder h r₀))
      ≤ μHE[d - 1] ((fun y : E ↦ e.symm (normalGraphEmbedding φ y)) '' A) := measure_mono hsub
    _ = μHE[finrank ℝ E] (normalGraphEmbedding φ '' A) := by
        rw [← image_image, e.symm.isometry.euclideanHausdorffMeasure_image,
          finrank_euclideanSpace_fin]
    _ ≤ ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ (d - 1) * volume A := by
        simpa [E, finrank_euclideanSpace_fin] using
          hφ.euclideanHausdorffMeasure_normalGraphEmbedding_image_le A

private def hypersurfaceChartTraceL (hp : p ≠ (∞ : ℝ≥0∞))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (h r₀ : ℝ) {L : ℝ≥0} (φ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin (d - 1)))}
    (heq : e '' Γ ∩ normalCylinder h r₀ =
      {z | z ∈ normalCylinder h r₀ ∧ z.fst = φ z.snd ∧ z.snd ∈ S})
    (hφ : LipschitzWith L φ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M) :
    W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p →L[ℝ]
      Lp ℝ p ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ) :=
  let E := EuclideanSpace ℝ (Fin (d - 1)); let F := EuclideanSpace ℝ (Fin d)
  let P : Set F := Γ ∩ e ⁻¹' normalCylinder h r₀
  have hP_meas : MeasurableSet P :=
    hΓ.measurableSet.inter ((isOpen_normalCylinder h r₀).preimage e.continuous).measurableSet
  let mulL := W1p.contDiffSMulL (mu := volume) (Omega := ⊤) (p := p) ψ hψ hM
    (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
  let pullL : W1p volume (⊤ : Opens F) p →L[ℝ] W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) p :=
    W1p.compAffineIsometryEquivL e.symm (by simp :
      ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set _) = e.symm ⁻¹' ((⊤ : Opens F) : Set _))
  let resL := W1p.restrictL (mu := volume) (p := p)
    (le_top : normalEpigraph ⟨φ, hφ.continuous⟩ ≤ ⊤)
  let pushL := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := p)
    (c := ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ (d - 1)) (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    (map_snd_hausdorffMeasure_restrict_le heq hφ)
  let compL := (Lp.compMeasurePreservingₗᵢ (p := p) ℝ (fun x : F ↦ (e x).snd)
    (e.measurable_snd_apply.measurePreserving _)).toContinuousLinearMap
  let extL := (extendByZeroLpₗᵢ (p := p) ℝ (μHE[d - 1] : Measure F) hP_meas.nullMeasurableSet
    inter_subset_left).toContinuousLinearMap
  extL.comp (compL.comp (pushL.comp ((W1p.normalEpigraphTrace hp hφ).comp
    (resL.comp (pullL.comp mulL)))))

private lemma hypersurfaceChartTraceL_ae_eq_of_continuous (hp : p ≠ (∞ : ℝ≥0∞))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (h r₀ : ℝ) {L : ℝ≥0} (φ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin (d - 1)))}
    (heq : e '' Γ ∩ normalCylinder h r₀ =
      {z | z ∈ normalCylinder h r₀ ∧ z.fst = φ z.snd ∧ z.snd ∈ S})
    (hφ : LipschitzWith L φ) {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (hts : tsupport ψ ⊆ e ⁻¹' normalCylinder h r₀)
    {w : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (hw : W1p.value w =ᵐ[volume] f) :
    hypersurfaceChartTraceL hp hΓ e h r₀ φ heq hφ ψ hψ hM hψM hgM w =ᵐ[
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ] fun x ↦ ψ x * f x := by
  classical
  let E := EuclideanSpace ℝ (Fin (d - 1)); let F := EuclideanSpace ℝ (Fin d)
  let P : Set F := Γ ∩ e ⁻¹' normalCylinder h r₀
  have hP_meas : MeasurableSet P :=
    hΓ.measurableSet.inter ((isOpen_normalCylinder h r₀).preimage e.continuous).measurableSet
  let w₁ := W1p.contDiffSMulL ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) w
  have htop : ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set _) = e.symm ⁻¹' ((⊤ : Opens F) : Set _) := by
    simp
  let w₂ := W1p.compAffineIsometryEquivL e.symm htop w₁
  let w₃ := W1p.restrictL (le_top : normalEpigraph ⟨φ, hφ.continuous⟩ ≤ ⊤) w₂
  have hw₁ : W1p.value w₁ =ᵐ[volume] fun x ↦ ψ x * f x := by
    have hv := W1p.value_contDiffSMul_ae (mu := volume) (Omega := ⊤) hψ hM
      (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) w
    simp only [Opens.coe_top, Measure.restrict_univ] at hv
    filter_upwards [hv, hw] with x h1 h2
    change W1p.value (W1p.contDiffSMulL ψ hψ hM _ _ w) x = _
    rw [W1p.contDiffSMulL_apply, h1, h2, smul_eq_mul]
  have hw₃ : W1p.value w₃ =ᵐ[volume.restrict (normalEpigraph ⟨φ, hφ.continuous⟩)]
      fun z ↦ ψ (e.symm z) * f (e.symm z) := by
    have h2 := W1p.value_compAffineIsometryEquivL_ae e.symm htop w₁
    simp only [Opens.coe_top, Measure.restrict_univ] at h2
    exact (W1p.value_restrictL_ae le_top w₂).trans
      (ae_restrict_of_ae (h2.trans (e.symm.measurePreserving.quasiMeasurePreserving.ae hw₁)))
  have htr_ae := W1p.normalEpigraphTrace_apply_ae_of_continuousOn hp hφ
    (((hψ.continuous.comp e.symm.continuous).mul (hf.comp e.symm.continuous)).continuousOn) hw₃
  simp only [ContinuousMap.coe_mk] at htr_ae
  have hmp_P := e.measurable_snd_apply.measurePreserving ((μHE[d - 1] : Measure F).restrict P)
  have hqmp_P : QuasiMeasurePreserving (fun x : F ↦ (e x).snd)
      ((μHE[d - 1] : Measure F).restrict P) (volume : Measure E) :=
    ⟨e.measurable_snd_apply.aemeasurable,
      Measure.absolutelyContinuous_of_le_smul (map_snd_hausdorffMeasure_restrict_le heq hφ)⟩
  let g_push := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := p)
    (c := ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ (d - 1)) (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    (map_snd_hausdorffMeasure_restrict_le heq hφ) (W1p.normalEpigraphTrace hp hφ w₃)
  have hg_P : (Lp.compMeasurePreservingₗᵢ ℝ (fun x : F ↦ (e x).snd) hmp_P g_push : F → ℝ) =ᵐ[
      (μHE[d - 1] : Measure F).restrict P] fun x ↦ ψ x * f x := by
    have h2 := hmp_P.quasiMeasurePreserving.ae (Lp.coeFn_LpToLpOfMeasureLeSMul
      (c := ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ (d - 1)) (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (map_snd_hausdorffMeasure_restrict_le heq hφ) (W1p.normalEpigraphTrace hp hφ w₃))
    filter_upwards [Lp.coeFn_compMeasurePreserving g_push hmp_P, h2, hqmp_P.ae htr_ae,
      ae_restrict_mem hP_meas] with x hx1 hx2 hx3 hxP
    have hz : e x ∈ {z | z ∈ normalCylinder h r₀ ∧ z.fst = φ z.snd ∧ z.snd ∈ S} := by
      rw [← heq]; exact ⟨⟨x, hxP.1, rfl⟩, hxP.2⟩
    have hgraph : normalGraphEmbedding φ (e x).snd = e x :=
      (WithLp.ext_iff 2).2 (Prod.ext (by simp [hz.2.1]) (by simp))
    change (Lp.compMeasurePreserving (fun x : F ↦ (e x).snd) hmp_P g_push) x = ψ x * f x
    rw [hx1, Function.comp_apply, hx2, hx3, hgraph]
    simp only [Pi.mul_apply, Function.comp_apply, e.symm_apply_apply]
  have hg_P' : ∀ᵐ x ∂(μHE[d - 1] : Measure F).restrict Γ, x ∈ P →
      (Lp.compMeasurePreservingₗᵢ ℝ (fun x : F ↦ (e x).snd) hmp_P g_push : F → ℝ) x =
        ψ x * f x := ae_restrict_of_ae ((ae_restrict_iff' hP_meas).1 hg_P)
  filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ hP_meas.nullMeasurableSet inter_subset_left
      (Lp.compMeasurePreservingₗᵢ ℝ (fun x : F ↦ (e x).snd) hmp_P g_push),
    hg_P', ae_restrict_mem hΓ.measurableSet] with x hx_ext hxP hxΓ
  change (extendByZeroLpₗᵢ ℝ (μHE[d - 1] : Measure F) hP_meas.nullMeasurableSet inter_subset_left
    (Lp.compMeasurePreservingₗᵢ ℝ (fun x : F ↦ (e x).snd) hmp_P g_push)) x = ψ x * f x
  rw [hx_ext]
  by_cases hxp : x ∈ P
  · rw [indicator_of_mem hxp, hxP hxp]
  · have hxt : x ∉ tsupport ψ := fun hxs ↦ hxp ⟨hxΓ, hts hxs⟩
    rw [indicator_of_notMem hxp, image_eq_zero_of_notMem_tsupport hxt, zero_mul]

private lemma sum_hypersurfaceChartTraceL_ae_eq {ι : Type*} [Fintype ι] (hp : p ≠ (∞ : ℝ≥0∞))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (e : ι → EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (h r₀ : ι → ℝ) {L : ι → ℝ≥0} (φ : ι → EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    {S : ι → Set (EuclideanSpace ℝ (Fin (d - 1)))}
    (heq : ∀ i, e i '' Γ ∩ normalCylinder (h i) (r₀ i) =
      {z | z ∈ normalCylinder (h i) (r₀ i) ∧ z.fst = φ i z.snd ∧ z.snd ∈ S i})
    (hφ : ∀ i, LipschitzWith (L i) (φ i)) (ψ : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) {M : ι → ℝ} (hM : ∀ i, 0 ≤ M i)
    (hψM : ∀ i x, |ψ i x| ≤ M i) (hgM : ∀ i x, ‖∇ (ψ i) x‖ ≤ M i)
    (hts : ∀ i, tsupport (ψ i) ⊆ e i ⁻¹' normalCylinder (h i) (r₀ i))
    (hsum : ∀ x ∈ Γ, ∑ i, ψ i x = 1) {w : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (hw : W1p.value w =ᵐ[volume] f) :
    (∑ i, hypersurfaceChartTraceL hp hΓ (e i) (h i) (r₀ i) (φ i) (heq i) (hφ i)
      (ψ i) (hψ i) (hM i) (hψM i) (hgM i)) w =ᵐ[
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ] f := by
  rw [sum_apply]
  filter_upwards [Lp.coeFn_finsetSum (μ := (μHE[d - 1] : Measure _).restrict Γ) Finset.univ
      (fun i ↦ hypersurfaceChartTraceL hp hΓ (e i) (h i) (r₀ i) (φ i) (heq i) (hφ i)
        (ψ i) (hψ i) (hM i) (hψM i) (hgM i) w),
    ae_all_iff.mpr fun i ↦ hypersurfaceChartTraceL_ae_eq_of_continuous hp hΓ (e i) (h i) (r₀ i)
      (φ i) (heq i) (hφ i) (hψ i) (hM i) (hψM i) (hgM i) (hts i) hf hw,
    ae_restrict_mem hΓ.measurableSet] with x hx h_i hxΓ
  rw [hx, Finset.sum_apply]; simp only [h_i, ← Finset.sum_mul, hsum x hxΓ, one_mul]

private lemma exists_hypersurfaceTraceTopEuclidL (hp : p ≠ (∞ : ℝ≥0∞))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓb : Bornology.IsBounded Γ) :
    ∃ T : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p →L[ℝ]
        Lp ℝ p ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ),
      ∀ (w : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p)
        (f : EuclideanSpace ℝ (Fin d) → ℝ),
        Continuous f → W1p.value w =ᵐ[volume] f →
        T w =ᵐ[(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ] f := by
  classical
  let K := closure Γ
  have hK : IsCompact K := isCompact_of_isClosed_isBounded isClosed_closure hΓb.closure
  choose e h r₀ L φ V S hh hr₀ hL hex _ _ _ _ _ _ heq using fun x : K ↦ hΓ.2.2 x.val x.property
  obtain ⟨t, hcov⟩ := hK.elim_finite_subcover
    (fun x : K ↦ e x ⁻¹' normalCylinder (h x) (r₀ x))
    (fun x ↦ (isOpen_normalCylinder (h x) (r₀ x)).preimage (e x).continuous)
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, by
      rw [mem_preimage, hex ⟨x, hx⟩]; exact zero_mem_normalCylinder (hh _) (hr₀ _)⟩
  let U_t : t → Set (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ e i.val ⁻¹' normalCylinder (h i.val) (r₀ i.val)
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) isClosed_closure U_t
    (fun i ↦ (isOpen_normalCylinder (h i.val) (r₀ i.val)).preimage (e i.val).continuous)
    fun x hx ↦ by
      obtain ⟨y, hyt, hyx⟩ := mem_iUnion₂.mp (hcov hx); exact mem_iUnion.mpr ⟨⟨y, hyt⟩, hyx⟩
  have hρ_diff (i : t) : ContDiff ℝ ∞ (ρ i) := (ρ i).contMDiff.contDiff
  have hρ_cpt (i : t) : HasCompactSupport (ρ i) :=
    isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      (((e i.val).antilipschitzWith.isBounded_preimage (isBounded_normalCylinder _ _)).subset
        (hρ_sub i))
  choose M hM hρM hgM using fun i : t ↦
    ((hρ_diff i).of_le (by simp)).exists_abs_le_and_norm_gradient_le (hρ_cpt i)
  refine ⟨∑ i : t, hypersurfaceChartTraceL hp hΓ (e i.val) (h i.val) (r₀ i.val) (φ i.val)
      (heq i.val)
      (hL i.val) (ρ i) (hρ_diff i) (hM i) (hρM i) (hgM i), fun w f hf hw ↦
    sum_hypersurfaceChartTraceL_ae_eq hp hΓ _ _ _ _ _ _ _ hρ_diff hM hρM hgM hρ_sub
      (fun x hx ↦ by
        have hs := ρ.sum_eq_one (subset_closure hx); rwa [finsum_eq_sum_of_fintype] at hs)
      hf hw⟩

private abbrev splitOpens (hd : 0 < d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
  ⟨euclideanSplitEquiv hd '' (Ω : Set (EuclideanSpace ℝ (Fin d))),
    (euclideanSplitEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩

private lemma splitOpens_eq_preimage (hd : 0 < d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm ⁻¹'
        (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  (euclideanSplitEquiv hd).toEquiv.image_eq_preimage_symm _

private lemma measurePreserving_euclideanSplitEquiv_frontier (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    MeasurePreserving (euclideanSplitEquiv hd)
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier (Ω : Set _)))
      ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
        (frontier (splitOpens hd Ω : Set _))) := by
  have hmp_all : MeasurePreserving (euclideanSplitEquiv hd)
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      (μHE[finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
    refine ⟨(euclideanSplitEquiv hd).continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (euclideanSplitEquiv hd).continuous.measurable hs,
      finrank_euclideanSpace_fin]
    have hpre : euclideanSplitEquiv hd ⁻¹' s = (euclideanSplitEquiv hd).symm '' s := by
      ext x; exact ⟨fun hx ↦ ⟨_, hx, (euclideanSplitEquiv hd).symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by
          rw [← hyx, mem_preimage, (euclideanSplitEquiv hd).apply_symm_apply]; exact hy⟩
    rw [hpre]; exact (euclideanSplitEquiv hd).symm.isometry.euclideanHausdorffMeasure_image s
  have hfr : (euclideanSplitEquiv hd) ⁻¹' frontier (splitOpens hd Ω : Set _) =
      frontier (Ω : Set _) := by
    change (euclideanSplitEquiv hd) ⁻¹' frontier ((euclideanSplitEquiv hd).toHomeomorph '' _) = _
    rw [← (euclideanSplitEquiv hd).toHomeomorph.image_frontier]
    exact (euclideanSplitEquiv hd).injective.preimage_image _
  rw [← hfr]; exact hmp_all.restrict_preimage isClosed_frontier.measurableSet

/-- **Euclidean Sobolev extension on bounded Lipschitz domains.** Every bounded Lipschitz domain
$\Omega \subseteq \mathbb{R}^d$ admits a bounded linear extension operator
$E \colon W^{1,p}(\Omega) \to W^{1,p}(\mathbb{R}^d)$ ($1 \le p \le \infty$) satisfying
`TauCeti.W1p.restrictL le_top (E u) = u` for all `u`. -/
theorem exists_extensionEuclidL {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ E : W1p volume Ω p →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p,
      ∀ u, W1p.restrictL (le_top : Ω ≤ ⊤) (E u) = u := by
  have hd : 0 < d := hΩ.dim_pos
  obtain ⟨_, hLD, _⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  have hdom : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (d - 1))) :=
    (Set.isLipschitzDomain_image_iff (euclideanSplitEquiv hd).toAffineIsometryEquiv).mp
      hLD.isLipschitzDomain
  obtain ⟨E, hE, _⟩ := W1p.exists_extensionL_of_isLipschitzDomain (p := p) (mu := volume) hdom
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  exact ⟨E, fun u ↦ DFunLike.congr_fun hE u⟩

private lemma exists_frontierTraceEuclidLpL (hp : p ≠ (∞ : ℝ≥0∞))
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ T : W1p volume Ω p →L[ℝ]
        Lp ℝ p ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier (Ω : Set _))),
      ∀ (u : W1p volume Ω p) (f : EuclideanSpace ℝ (Fin d) → ℝ),
        ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
        W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f →
        T u =ᵐ[(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier (Ω : Set _))]
          f := by
  let hd : 0 < d := hΩ.dim_pos; let g := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  obtain ⟨L, hLD, hbdd⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let hmp := measurePreserving_euclideanSplitEquiv_frontier hd Ω
  let pullL := W1p.compAffineIsometryEquivL (p := p) g.symm (splitOpens_eq_preimage hd Ω)
  let tr' := W1p.frontierTrace (Ω := splitOpens hd Ω) hp hLD hbdd
  let backL :=
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ (euclideanSplitEquiv hd)
      hmp).toContinuousLinearMap
  refine ⟨backL.comp (tr'.comp pullL), fun u f hf hu ↦ ?_⟩
  have hcl : MapsTo g.symm (closure (splitOpens hd Ω : Set _)) (closure (Ω : Set _)) := by
    intro y hy
    change y ∈ closure ((euclideanSplitEquiv hd).toHomeomorph '' (Ω : Set _)) at hy
    rw [← (euclideanSplitEquiv hd).toHomeomorph.image_closure] at hy
    rcases hy with ⟨x, hx, rfl⟩; change g.symm (g x) ∈ _; rwa [g.symm_apply_apply]
  have hmp_vol : MeasurePreserving g.symm (volume.restrict (splitOpens hd Ω : Set _))
      (volume.restrict (Ω : Set _)) := by
    have h1 := g.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
    rwa [← splitOpens_eq_preimage hd Ω] at h1
  have hu' : W1p.value (pullL u) =ᵐ[volume.restrict (splitOpens hd Ω : Set _)]
      fun y ↦ f (g.symm y) :=
    (W1p.value_compAffineIsometryEquivL_ae g.symm (splitOpens_eq_preimage hd Ω) u).trans
      (hmp_vol.quasiMeasurePreserving.ae hu)
  have htr' := W1p.frontierTrace_ae_eq_of_continuousOn (Ω := splitOpens hd Ω) hp hLD hbdd
    (hf.comp g.symm.continuous.continuousOn hcl) hu'
  filter_upwards [Lp.coeFn_compMeasurePreserving (tr' (pullL u)) hmp,
    hmp.quasiMeasurePreserving.ae htr'] with x hx1 hx2
  change (Lp.compMeasurePreserving (euclideanSplitEquiv hd) hmp (tr' (pullL u))) x = f x
  rw [hx1, Function.comp_apply, hx2, Function.comp_apply]; exact congrArg f (g.symm_apply_apply x)

end HypersurfaceTraceHelpers

section HypersurfaceTrace

open scoped ContDiff Gradient Manifold

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Euclidean Sobolev hypersurface trace operator
`W^{1,p}(ℝ^d) →L[ℝ] Lᵖ(Γ, μHE[d - 1] ⌞ Γ)` for `1 ≤ p < ∞` on any bounded Lipschitz hypersurface
`Γ ⊆ ℝ^d`. -/
def hypersurfaceTraceTopEuclidL (hp : p ≠ (∞ : ℝ≥0∞))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓb : Bornology.IsBounded Γ) :
    TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p →L[ℝ]
      Lp ℝ p ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ) :=
  (exists_hypersurfaceTraceTopEuclidL hp hΓ hΓb).choose

/-- On any bounded Lipschitz hypersurface $\Gamma \subseteq \mathbb{R}^d$, if
$w \in W^{1,p}(\mathbb{R}^d)$ ($1 \le p < \infty$) agrees a.e. with a globally continuous function
$f$, then `MeasureTheory.hypersurfaceTraceTopEuclidL hp hΓ hΓb w` equals $f$
$\mathcal{H}^{d-1}_{\mathrm{Euc}} \llcorner \Gamma$-a.e. -/
theorem hypersurfaceTraceTopEuclidL_ae_eq_of_continuous (hp : p ≠ (∞ : ℝ≥0∞))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓb : Bornology.IsBounded Γ)
    {w : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (hw : TauCeti.W1p.value w =ᵐ[volume] f) :
    hypersurfaceTraceTopEuclidL hp hΓ hΓb w =ᵐ[
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ] f :=
  (exists_hypersurfaceTraceTopEuclidL hp hΓ hΓb).choose_spec w f hf hw

/-- Uniqueness of the whole-space hypersurface trace: any bounded linear operator
$W^{1,p}(\mathbb{R}^d) \to_L L^p(\Gamma, \mathcal{H}^{d-1}_{\mathrm{Euc}} \llcorner \Gamma)$
sending every test function $\chi \in C_c^\infty(\mathbb{R}^d)$ to $\chi|_{\Gamma}$ a.e.
coincides with `MeasureTheory.hypersurfaceTraceTopEuclidL`. -/
theorem eq_hypersurfaceTraceTopEuclidL (hp : p ≠ (∞ : ℝ≥0∞))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓb : Bornology.IsBounded Γ)
    (T : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p →L[ℝ]
      Lp ℝ p ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ))
    (hT : ∀ χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      T (TauCeti.W1p.ofTestFunctionₗ volume ⊤ p χ) =ᵐ[
        (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ] χ) :
    T = hypersurfaceTraceTopEuclidL hp hΓ hΓb := by
  refine DFunLike.coe_injective <|
    (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := volume) hp).equalizer
      T.continuous (hypersurfaceTraceTopEuclidL hp hΓ hΓb).continuous (funext fun χ ↦ ?_)
  exact Lp.ext ((hT χ).trans (hypersurfaceTraceTopEuclidL_ae_eq_of_continuous hp hΓ hΓb
    χ.continuous (TauCeti.W1p.value_ofTestFunctionₗ_top_ae (p := p) χ)).symm)

/-- The whole-space hypersurface trace commutes with multiplication by smooth functions bounded
with bounded gradient on $\mathbb{R}^d$. -/
theorem hypersurfaceTraceTopEuclidL_contDiffSMul_ae (hp : p ≠ (∞ : ℝ≥0∞))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓb : Bornology.IsBounded Γ) {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : ContDiff ℝ ∞ η) {M : ℝ} (hM : 0 ≤ M) (hηM : ∀ x, |η x| ≤ M) (hgM : ∀ x, ‖∇ η x‖ ≤ M)
    (w : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p) :
    hypersurfaceTraceTopEuclidL hp hΓ hΓb
        (TauCeti.W1p.contDiffSMul η hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) w) =ᵐ[
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ]
      fun x ↦ η x * hypersurfaceTraceTopEuclidL hp hΓ hΓb w x := by
  let σ : Measure (EuclideanSpace ℝ (Fin d)) := (μHE[d - 1] : Measure _).restrict Γ
  have hB : MemLp η ∞ σ := memLp_top_of_bound hη.continuous.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hηM x))
  let M_η : Lp ℝ p σ →L[ℝ] Lp ℝ p σ := (ContinuousLinearMap.lsmul ℝ ℝ).holderL σ ∞ p p (hB.toLp η)
  have hM_η (f : Lp ℝ p σ) : M_η f =ᵐ[σ] fun x ↦ η x * f x := by
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := p) (hB.toLp η) f,
      hB.coeFn_toLp] with x hx hηx
    simpa only [M_η, ContinuousLinearMap.holderL_apply_apply, hηx,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hx
  have heq : hypersurfaceTraceTopEuclidL hp hΓ hΓb
        (TauCeti.W1p.contDiffSMul η hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) w) =
      M_η (hypersurfaceTraceTopEuclidL hp hΓ hΓb w) := by
    refine (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := volume) hp).induction_on w
      (isClosed_eq ?_ ?_) fun χ ↦ ?_
    · exact ((hypersurfaceTraceTopEuclidL hp hΓ hΓb).continuous.comp
        (TauCeti.W1p.contDiffSMulL η hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgM x)).continuous).congr
        fun v ↦ congrArg _ (TauCeti.W1p.contDiffSMulL_apply hη hM _ _ v)
    · exact M_η.continuous.comp (hypersurfaceTraceTopEuclidL hp hΓ hΓb).continuous
    have hval : TauCeti.W1p.value (TauCeti.W1p.contDiffSMul η hη hM (fun x _ ↦ hηM x)
        (fun x _ ↦ hgM x) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ p χ)) =ᵐ[volume]
        fun x ↦ η x * χ x := by
      have hv := TauCeti.W1p.value_contDiffSMul_ae (mu := volume) (Omega := ⊤) hη hM
        (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ p χ)
      simp only [Opens.coe_top, Measure.restrict_univ] at hv
      filter_upwards [hv, TauCeti.W1p.value_ofTestFunctionₗ_top_ae (p := p) χ] with x h1 h2
      rw [h1, h2, smul_eq_mul]
    exact Lp.ext ((hypersurfaceTraceTopEuclidL_ae_eq_of_continuous hp hΓ hΓb
      (hη.continuous.mul χ.continuous) hval).trans ((hM_η _).trans (Filter.EventuallyEq.rfl.mul
        (hypersurfaceTraceTopEuclidL_ae_eq_of_continuous hp hΓ hΓb χ.continuous
          (TauCeti.W1p.value_ofTestFunctionₗ_top_ae (p := p) χ)))).symm)
  exact (Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ p σ ↦ (f : _ → ℝ)) heq)).trans
    (hM_η _)

/-- **Euclidean Sobolev trace on a bounded Lipschitz hypersurface.** For $1 \le p < \infty$,
a bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$, and a bounded Lipschitz hypersurface
$\Gamma \subseteq \mathbb{R}^d$, extends $u \in W^{1,p}(\Omega)$ via
`MeasureTheory.exists_extensionEuclidL` and evaluates the hypersurface trace
`MeasureTheory.hypersurfaceTraceTopEuclidL` onto
$L^p(\Gamma, \mathcal{H}^{d-1}_{\mathrm{Euc}} \llcorner \Gamma)$. -/
def hypersurfaceTraceEuclidL (hp : p ≠ (∞ : ℝ≥0∞))
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓb : Bornology.IsBounded Γ) :
    TauCeti.W1p volume Ω p →L[ℝ]
      Lp ℝ p ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ) :=
  (hypersurfaceTraceTopEuclidL hp hΓ hΓb).comp (exists_extensionEuclidL hΩ).choose

/-- On a bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$, if $1 \le p < \infty$,
$\Gamma \subseteq \overline{\Omega}$ is a bounded Lipschitz hypersurface, $f$ is continuous on
$\overline{\Omega}$, and $u \in W^{1,p}(\Omega)$ agrees with $f$ a.e. on $\Omega$, then
`MeasureTheory.hypersurfaceTraceEuclidL hp hΩ hΓ hΓb u = f` a.e. for
$\mathcal{H}^{d-1}_{\mathrm{Euc}} \llcorner \Gamma$. -/
theorem hypersurfaceTraceEuclidL_ae_eq_of_continuousOn (hp : p ≠ (∞ : ℝ≥0∞))
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓb : Bornology.IsBounded Γ) (hΓΩ : Γ ⊆ closure (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : TauCeti.W1p volume Ω p} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : TauCeti.W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f) :
    hypersurfaceTraceEuclidL hp hΩ hΓ hΓb u =ᵐ[
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ] f := by
  classical
  let F := EuclideanSpace ℝ (Fin d); let σ : Measure F := (μHE[d - 1] : Measure F).restrict Γ
  let w : TauCeti.W1p volume (⊤ : Opens F) p := (exists_extensionEuclidL hΩ).choose u
  have hw_res : TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) w = u :=
    (exists_extensionEuclidL hΩ).choose_spec u
  have hw_val_Ω : TauCeti.W1p.value w =ᵐ[volume.restrict (Ω : Set F)] f := by
    have h1 := TauCeti.W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) w
    rw [hw_res] at h1; exact h1.symm.trans hu
  have h_int : hypersurfaceTraceTopEuclidL hp hΓ hΓb w =ᵐ[
      (μHE[d - 1] : Measure F).restrict (Γ ∩ (Ω : Set F))] f := by
    have := Ω.isOpen.locallyCompactSpace
    let KΩ := CompactExhaustion.choice Ω; let C : ℕ → Set F := fun n ↦ ((↑) : Ω → F) '' KΩ n
    have hC_comp (n : ℕ) : IsCompact (C n) := (KΩ.isCompact n).image continuous_subtypeVal
    have hC_sub (n : ℕ) : C n ⊆ (Ω : Set F) := Subtype.coe_image_subset _ _
    have hC_union : (⋃ n : ℕ, C n) = (Ω : Set F) := by
      ext x; constructor
      · rintro ⟨_, ⟨n, rfl⟩, y, _, rfl⟩; exact y.property
      · intro hx; obtain ⟨n, hn⟩ := mem_iUnion.mp (KΩ.iUnion_eq ▸ mem_univ (⟨x, hx⟩ : Ω))
        exact mem_iUnion.mpr ⟨n, ⟨x, hx⟩, hn, rfl⟩
    have h_piece (n : ℕ) : hypersurfaceTraceTopEuclidL hp hΓ hΓb w =ᵐ[
        (μHE[d - 1] : Measure F).restrict (Γ ∩ C n)] f := by
      obtain ⟨η, M, hη, _, hη1, _, hηs, hM, hηM, hgM⟩ :=
        (hC_comp n).exists_contDiff_cutoff_with_bounds Ω.isOpen (hC_sub n)
      let g_n : F → ℝ := (Ω : Set F).indicator fun x ↦ η x * f x
      have hg_cont : Continuous g_n :=
        continuous_indicator_mul_of_tsupport_subset Ω.isOpen hη.continuous hηs hf
      let w_n := TauCeti.W1p.contDiffSMul η hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) w
      have hw_n_val : TauCeti.W1p.value w_n =ᵐ[volume] g_n := by
        have hv := TauCeti.W1p.value_contDiffSMul_ae (mu := volume) (Omega := ⊤) hη hM
          (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) w
        simp only [Opens.coe_top, Measure.restrict_univ] at hv
        filter_upwards [hv, (ae_restrict_iff' Ω.isOpen.measurableSet).mp hw_val_Ω] with x hx1 hxΩ
        rw [hx1, smul_eq_mul]
        by_cases hx : x ∈ (Ω : Set F)
        · simp [g_n, indicator_of_mem hx, hxΩ hx]
        · have hnot : x ∉ tsupport η := fun h ↦ hx (hηs h)
          simp [g_n, indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hnot]
      have hmono : (μHE[d - 1] : Measure F).restrict (Γ ∩ C n) ≤ σ :=
        Measure.restrict_mono inter_subset_left le_rfl
      have h1 := (hypersurfaceTraceTopEuclidL_ae_eq_of_continuous hp hΓ hΓb hg_cont
        hw_n_val).filter_mono (ae_mono hmono)
      have h2 := (hypersurfaceTraceTopEuclidL_contDiffSMul_ae hp hΓ hΓb hη hM hηM hgM
        w).filter_mono (ae_mono hmono)
      filter_upwards [h1, h2,
        ae_restrict_mem (hΓ.measurableSet.inter (hC_comp n).isClosed.measurableSet)]
        with x hx1 hx2 hxGC
      have hη_one : η x = 1 := interior_subset (hη1 hxGC.2)
      have hx1' : hypersurfaceTraceTopEuclidL hp hΓ hΓb w_n x = g_n x := hx1
      have hx2' : hypersurfaceTraceTopEuclidL hp hΓ hΓb w_n x =
          η x * hypersurfaceTraceTopEuclidL hp hΓ hΓb w x := hx2
      rw [hx2', hη_one, one_mul] at hx1'
      rw [hx1']; simp [g_n, indicator_of_mem (hC_sub n hxGC.2), hη_one]
    rw [show Γ ∩ (Ω : Set F) = ⋃ n : ℕ, Γ ∩ C n by rw [← inter_iUnion, hC_union],
      EventuallyEq, ae_restrict_iUnion_eq, eventually_iSup]
    exact h_piece
  have h_fr : hypersurfaceTraceTopEuclidL hp hΓ hΓb w =ᵐ[
      (μHE[d - 1] : Measure F).restrict (Γ ∩ frontier (Ω : Set F))] f := by
    obtain ⟨T_fr, hT_fr⟩ := exists_frontierTraceEuclidLpL (p := p) hp hΩ
    let σ_inter : Measure F := (μHE[d - 1] : Measure F).restrict (Γ ∩ frontier (Ω : Set F))
    have hle_Γ : σ_inter ≤ σ := Measure.restrict_mono inter_subset_left le_rfl
    have hle_fr : σ_inter ≤ (μHE[d - 1] : Measure F).restrict (frontier (Ω : Set F)) :=
      Measure.restrict_mono inter_subset_right le_rfl
    let R_Γ := lpRestrictL (p := p) hle_Γ
    let R_fr := lpRestrictL (p := p) hle_fr
    let A := R_Γ.comp (hypersurfaceTraceTopEuclidL hp hΓ hΓb)
    let B := R_fr.comp (T_fr.comp (TauCeti.W1p.restrictL le_top))
    have hAB : A = B := DFunLike.coe_injective <|
      (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := volume) hp).equalizer
        A.continuous B.continuous
        (funext fun χ ↦ Lp.ext <|
          ((coeFn_lpRestrictL hle_Γ _).trans
            ((hypersurfaceTraceTopEuclidL_ae_eq_of_continuous hp hΓ hΓb χ.continuous
              (TauCeti.W1p.value_ofTestFunctionₗ_top_ae (p := p) χ)).filter_mono
                (ae_mono hle_Γ))).trans
          ((coeFn_lpRestrictL hle_fr _).trans
            ((hT_fr _ _ χ.continuous.continuousOn
              (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (p := p) le_top χ)).filter_mono
                (ae_mono hle_fr))).symm)
    have hAw : A w = R_fr (T_fr u) := by
      have h1 := congrArg (fun T ↦ T w) hAB
      simpa only [B, ContinuousLinearMap.comp_apply, hw_res] using h1
    filter_upwards [coeFn_lpRestrictL hle_Γ (hypersurfaceTraceTopEuclidL hp hΓ hΓb w),
      coeFn_lpRestrictL hle_fr (T_fr u),
      (hT_fr u f hf hu).filter_mono (ae_mono hle_fr)]
      with x hx1 hx2 hx3
    have heq_x : (R_Γ (hypersurfaceTraceTopEuclidL hp hΓ hΓb w) : F → ℝ) x =
        (R_fr (T_fr u) : F → ℝ) x := congrArg (fun g : Lp ℝ p σ_inter ↦ (g : F → ℝ) x) hAw
    rw [← hx1, heq_x, hx2, hx3]
  have hcl_eq : closure (Ω : Set F) = (Ω : Set F) ∪ frontier (Ω : Set F) := by
    rw [closure_eq_interior_union_frontier, Ω.isOpen.interior_eq]
  have hΓ_sub : Γ ⊆ (Γ ∩ (Ω : Set F)) ∪ (Γ ∩ frontier (Ω : Set F)) := by
    rw [← inter_union_distrib_left, ← hcl_eq]; exact subset_inter Subset.rfl hΓΩ
  have h_union : hypersurfaceTraceTopEuclidL hp hΓ hΓb w =ᵐ[
      (μHE[d - 1] : Measure F).restrict ((Γ ∩ (Ω : Set F)) ∪ (Γ ∩ frontier (Ω : Set F)))] f := by
    rw [EventuallyEq, ae_restrict_union_eq, eventually_sup]; exact ⟨h_int, h_fr⟩
  exact h_union.filter_mono (ae_mono (Measure.restrict_mono hΓ_sub le_rfl))

/-- Specialization of `MeasureTheory.hypersurfaceTraceEuclidL_ae_eq_of_continuousOn` for globally
continuous `f : ℝ^d → ℝ` when $\Gamma \subseteq \overline{\Omega}$. -/
theorem hypersurfaceTraceEuclidL_ae_eq_of_continuous (hp : p ≠ (∞ : ℝ≥0∞))
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓb : Bornology.IsBounded Γ) (hΓΩ : Γ ⊆ closure (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : TauCeti.W1p volume Ω p} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (hu : TauCeti.W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f) :
    hypersurfaceTraceEuclidL hp hΩ hΓ hΓb u =ᵐ[
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ] f :=
  hypersurfaceTraceEuclidL_ae_eq_of_continuousOn hp hΩ hΓ hΓb hΓΩ hf.continuousOn hu

/-- Whenever $\Gamma \subseteq \overline{\Omega}$, the hypersurface trace of the restriction of
$w \in W^{1,p}(\mathbb{R}^d)$ to $\Omega$ equals its whole-space hypersurface trace (showing
independence of the extension operator). -/
theorem hypersurfaceTraceEuclidL_restrictL_ae_eq (hp : p ≠ (∞ : ℝ≥0∞))
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓb : Bornology.IsBounded Γ) (hΓΩ : Γ ⊆ closure (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (w : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p) :
    hypersurfaceTraceEuclidL hp hΩ hΓ hΓb (TauCeti.W1p.restrictL le_top w) =
      hypersurfaceTraceTopEuclidL hp hΓ hΓb w := by
  have heq : (hypersurfaceTraceEuclidL hp hΩ hΓ hΓb).comp (TauCeti.W1p.restrictL le_top) =
      hypersurfaceTraceTopEuclidL hp hΓ hΓb :=
    eq_hypersurfaceTraceTopEuclidL hp hΓ hΓb _ fun χ ↦
      hypersurfaceTraceEuclidL_ae_eq_of_continuous hp hΩ hΓ hΓb hΓΩ χ.continuous
        (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (p := p) le_top χ)
  exact DFunLike.congr_fun heq w

/-- Positive witness: on the open ball $B(c, R) \subseteq \mathbb{R}^d$ ($d > 0$, $R > 0$),
the trace of the constant function $1 \in W^{1,p}(B(c, R))$ on the sphere $\partial B(c, R)$ is
nonzero in $L^p(\partial B(c, R), \mathcal{H}^{d-1}_{\mathrm{Euc}} \llcorner \partial B(c, R))$.
-/
theorem hypersurfaceTraceEuclidL_const_ball_ne_zero (hd : 0 < d) (hp : p ≠ (∞ : ℝ≥0∞))
    (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball c R, isOpen_ball⟩
    let _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    hypersurfaceTraceEuclidL hp (Ω := Ω) (isBoundedLipschitzDomain_ball hd c hR)
      (isLipschitzHypersurface_sphere hd c hR) isBounded_sphere
      (TauCeti.W1p.const (Omega := Ω) (1 : ℝ)) ≠ 0 := by
  intro Ω _ hzero
  have hΓ := isLipschitzHypersurface_sphere hd c hR
  have hΓΩ : sphere c R ⊆ closure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    change sphere c R ⊆ closure (ball c R)
    rw [closure_ball c hR.ne']; exact sphere_subset_closedBall
  have hval : TauCeti.W1p.value (TauCeti.W1p.const (mu := volume) (Omega := Ω) (p := p) (1 : ℝ)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (1 : ℝ) := by
    rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const p _ (1 : ℝ)
  have htr := hypersurfaceTraceEuclidL_ae_eq_of_continuousOn hp (Ω := Ω)
    (isBoundedLipschitzDomain_ball hd c hR) hΓ isBounded_sphere hΓΩ continuousOn_const hval
  have hae0 : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) =ᵐ[
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (sphere c R)] 0 := by
    have hcoe : (hypersurfaceTraceEuclidL hp (Ω := Ω) (isBoundedLipschitzDomain_ball hd c hR)
        hΓ isBounded_sphere (TauCeti.W1p.const (Omega := Ω) (1 : ℝ)) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[(μHE[d - 1] : Measure _).restrict (sphere c R)] 0 := by
      rw [hzero]; exact Lp.coeFn_zero ℝ p _
    exact htr.symm.trans hcoe
  have hx₀ : c + R • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) ∈ sphere c R := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]; simp
  exact one_ne_zero (hΓ.eqOn_zero_of_ae_eq_zero continuous_const hae0 hx₀)

end HypersurfaceTrace

end MeasureTheory

end
