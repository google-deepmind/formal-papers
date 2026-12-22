module

public import PaperLib.Geometry.AffineDifferentialGeometry.SharpCone
public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.Geometry.Euclidean.Volume.Measure

import PaperLib.Geometry.Convex.OrthogonalGroup
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Strict Dual Cones, Hyperplane Cross-Sections, and Truncated Cone Volumes

This module develops the foundational geometry and measure theory of strict dual cones, affine
hyperplane cross-sections, truncated cone caps, orthogonal origin-to-hyperplane projections, and
cross-section centroids in real inner product spaces:

* **Strict dual cones (`ProperCone.strictDualCone`)**: for a proper cone $K \subseteq E$,
  $K^{*,\circ} = \mathrm{int}(K^*)$ consists in finite dimensions of all vectors $b$ pairing
  strictly positively with $K \setminus \{0\}$, is nonempty if and only if $K$ is salient, bridges
  to `TauCeti.openDualCone (interior (K : Set E))` via the Riesz isomorphism when
  $\mathrm{int}(K) \ne \emptyset$, and meets $\mathrm{int}(K)$ whenever $K$ is salient and solid.
* **Hyperplane cross-sections and orthogonal projection (`Convex.coneHyperplane`,
  `Convex.orthProjOriginHyperplane`, `Convex.properConeSection`, `Convex.coneTruncated`)**:
  the affine hyperplane $H_b = \{x \mid \langle b, x \rangle = 1\}$, its nearest point to the origin
  $\|b\|^{-2} b$ (characterized via `Submodule.starProjection`, `EuclideanGeometry.reflection`, and
  unique perpendicular intersection), the compact convex section $K_b = K \cap H_b$, and the
  truncated cone cap $K_{\le}(b) = \{x \in K \mid \langle b, x \rangle \le 1\}$.
* **Cross-section volume, centroid, and cone volume formula (`Convex.coneSectionVolume`,
  `Convex.coneSectionCentroid`)**: $(n - 1)$-dimensional Euclidean Hausdorff volume of $K_b$,
  centroid lying in the relative interior $\mathrm{relint}(K_b) = \mathrm{int}(K) \cap H_b$,
  homogeneous scaling laws under $b \mapsto t b$ ($t > 0$), and the exact cone volume identity
  $\mathrm{vol}(K_{\le}(b)) = (n \|b\|)^{-1} \, \mathcal{H}^{n-1}(K_b)$.

## Main declarations

* `ProperCone.strictDualCone`, `ProperCone.mem_strictDualCone_iff_forall_pos`,
  `ProperCone.nonempty_strictDualCone_iff`, `ProperCone.strictDualCone_subset_interior_iff`,
  `ProperCone.isSharpConvexCone_interior`, `ProperCone.strictDualCone_eq_image_openDualCone`,
  `ProperCone.nonempty_interior_inter_strictDualCone`.
* `Convex.coneHyperplane`, `Convex.orthProjOriginHyperplane`, `Convex.coneHyperplaneAffine`,
  `Convex.properConeSection`, `Convex.coneTruncated`, `Convex.isCompact_coneSection`,
  `Convex.isCompact_coneTruncated`, `Convex.coneSection_smul_inv`,
  `Convex.coneTruncated_smul_inv`.
* `Convex.coneSectionVolume`, `Convex.coneSectionCentroid`, `Convex.coneSectionVolume_smul_inv`,
  `Convex.coneSectionCentroid_smul_inv`, `Convex.coneSectionVolume_pos`,
  `Convex.coneSectionCentroid_mem_interior_section`,
  `Convex.volume_coneTruncated_eq_coneSectionVolume_div`.

## References

* Oleg Mushkarov, Nikolai Nikolov, *On a geometric extremum problem for convex cones*,
  arXiv:2502.19381 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace ProperCone

/-! ### Strict dual cones and duality criteria -/

section StrictDualNormed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a nontrivial space, the interior of a salient solid proper cone `K` is a sharp open convex
cone (`TauCeti.IsSharpConvexCone`). -/
theorem isSharpConvexCone_interior [Nontrivial E] {K : ProperCone ℝ E}
    (hsal : (K : ConvexCone ℝ E).Salient) (hint : (interior (K : Set E)).Nonempty) :
    TauCeti.IsSharpConvexCone (interior (K : Set E)) := by
  refine ⟨isOpen_interior, hint, K.convex.interior, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let x : E := (r / (2 * ‖v‖)) • v
    have hx_norm : ‖x‖ = r / 2 := by
      dsimp [x]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp [hv_norm.ne']
    have hx_mem : x ∈ K := hball (by rw [Metric.mem_ball, dist_zero_right, hx_norm]; linarith)
    have hnx_mem : -x ∈ K := hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_neg, hx_norm]; linarith)
    have hx0 : x ≠ 0 := smul_ne_zero (by positivity) hv
    exact hsal x hx_mem hx0 hnx_mem
  · intro v hv t ht
    let e : E ≃ₜ E := Homeomorph.smulOfNeZero t ht.ne'
    refine interior_mono (s := e '' (K : Set E)) ?_
      (by rw [← e.image_interior]; exact ⟨v, hv, rfl⟩)
    rintro _ ⟨w, hw, rfl⟩
    exact K.smul_mem hw ht.le
  · intro v hv hnv
    have hcl_sub : closure (interior (K : Set E)) ⊆ K :=
      K.isClosed.closure_subset_iff.mpr interior_subset
    by_contra hv0
    exact hsal v (hcl_sub hv) hv0 (hcl_sub hnv)

end StrictDualNormed

section StrictDualBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The **strict dual cone** $K^{*,\circ} = \mathrm{int}(K^*)$ of a proper cone `K` in a complete
real inner product space, defined as the topological interior of
`ProperCone.innerDual (K : Set E)`. -/
@[expose]
noncomputable def strictDualCone (K : ProperCone ℝ E) : Set E :=
  interior (ProperCone.innerDual (K : Set E) : Set E)

/-- Definitional equality for `ProperCone.strictDualCone`. -/
lemma strictDualCone_def (K : ProperCone ℝ E) :
    K.strictDualCone = interior (ProperCone.innerDual (K : Set E) : Set E) := rfl

/-- Membership characterization for `ProperCone.strictDualCone`. -/
@[simp, grind =]
lemma mem_strictDualCone_iff {K : ProperCone ℝ E} {b : E} :
    b ∈ K.strictDualCone ↔ b ∈ interior (ProperCone.innerDual (K : Set E) : Set E) :=
  Iff.rfl

/-- `K.strictDualCone` is open. -/
theorem isOpen_strictDualCone (K : ProperCone ℝ E) : IsOpen K.strictDualCone :=
  isOpen_interior

/-- `K.strictDualCone` is convex. -/
theorem convex_strictDualCone (K : ProperCone ℝ E) : Convex ℝ K.strictDualCone :=
  (ProperCone.innerDual (K : Set E)).convex.interior

/-- `K.strictDualCone` is contained in `ProperCone.innerDual (K : Set E)`. -/
theorem strictDualCone_subset_innerDual (K : ProperCone ℝ E) :
    K.strictDualCone ⊆ (ProperCone.innerDual (K : Set E) : Set E) :=
  interior_subset

/-- If `b ∈ K.strictDualCone` and `x ∈ K`, then `0 ≤ ⟪b, x⟫`. -/
theorem inner_nonneg_of_mem_strictDualCone {K : ProperCone ℝ E} {b x : E}
    (hb : b ∈ K.strictDualCone) (hx : x ∈ K) : 0 ≤ ⟪b, x⟫ := by
  rw [real_inner_comm]
  exact (mem_innerDual.mp (interior_subset hb)) hx

/-- If `b ∈ K.strictDualCone`, then `0 < ⟪b, x⟫` for every nonzero `x ∈ K`. -/
theorem inner_mem_strictDualCone_pos {K : ProperCone ℝ E} {b x : E}
    (hb : b ∈ K.strictDualCone) (hx : x ∈ K) (hx0 : x ≠ 0) : 0 < ⟪b, x⟫ := by
  have hx' : x ∈ ProperCone.innerDual (ProperCone.innerDual (K : Set E) : Set E) := by
    rwa [ProperCone.innerDual_innerDual]
  exact inner_pos_of_mem_interior_of_mem_innerDual
    (K := ProperCone.innerDual (K : Set E)) (mem_strictDualCone_iff.mp hb) hx' hx0

/-- `K.strictDualCone` is closed under positive scalar multiplication. -/
theorem smul_mem_strictDualCone {K : ProperCone ℝ E} {b : E} (hb : b ∈ K.strictDualCone)
    {t : ℝ} (ht : 0 < t) : t • b ∈ K.strictDualCone := by
  let e : E ≃ₜ E := Homeomorph.smulOfNeZero t ht.ne'
  refine interior_mono (s := e '' (ProperCone.innerDual (K : Set E) : Set E)) ?_
    (by rw [← e.image_interior]; exact ⟨b, hb, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩
  exact (ProperCone.innerDual (K : Set E)).smul_mem hy ht.le

/-- `K.strictDualCone` is closed under addition. -/
theorem add_mem_strictDualCone {K : ProperCone ℝ E} {b₁ b₂ : E}
    (hb₁ : b₁ ∈ K.strictDualCone) (hb₂ : b₂ ∈ K.strictDualCone) :
    b₁ + b₂ ∈ K.strictDualCone := by
  have hmid : (2⁻¹ : ℝ) • b₁ + (2⁻¹ : ℝ) • b₂ ∈ K.strictDualCone :=
    K.convex_strictDualCone hb₁ hb₂ (by positivity) (by positivity) (by norm_num)
  have h2 := smul_mem_strictDualCone hmid (zero_lt_two : (0 : ℝ) < 2)
  simpa [smul_add, smul_smul] using h2

/-- If `ProperCone.innerDual (K : Set E) ≤ K`, then `K.strictDualCone ⊆ interior (K : Set E)`. -/
theorem strictDualCone_subset_interior {K : ProperCone ℝ E}
    (hsub : ProperCone.innerDual (K : Set E) ≤ K) :
    K.strictDualCone ⊆ interior (K : Set E) :=
  interior_mono hsub

/-- If `K.strictDualCone` is nonempty, then `K` is salient. -/
theorem salient_of_nonempty_strictDualCone {K : ProperCone ℝ E}
    (hne : K.strictDualCone.Nonempty) : (K : ConvexCone ℝ E).Salient := by
  obtain ⟨b, hb⟩ := hne
  intro x hx hx0 hnx
  have h1 := inner_mem_strictDualCone_pos hb hx hx0
  have h2 := inner_mem_strictDualCone_pos hb hnx (neg_ne_zero.mpr hx0)
  rw [inner_neg_right] at h2
  linarith

end StrictDualBasic

section StrictDualFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In finite dimensions, `b ∈ K.strictDualCone` if and only if `0 < ⟪b, x⟫` for every nonzero
`x ∈ K`. -/
theorem mem_strictDualCone_iff_forall_pos {K : ProperCone ℝ E} {b : E} :
    b ∈ K.strictDualCone ↔ ∀ x ∈ K, x ≠ 0 → 0 < ⟪b, x⟫ := by
  rw [mem_strictDualCone_iff, mem_interior_iff_forall_innerDual_pos, innerDual_innerDual]

/-- Coercive positivity bound on `K`: if `b ∈ K.strictDualCone`, there exists `δ > 0` such that
`δ * ‖x‖ ≤ ⟪b, x⟫` for all `x ∈ K`. -/
theorem exists_pos_mul_norm_le_inner_of_mem_strictDualCone {K : ProperCone ℝ E} {b : E}
    (hb : b ∈ K.strictDualCone) : ∃ δ > 0, ∀ x ∈ K, δ * ‖x‖ ≤ ⟪b, x⟫ := by
  have hb' : b ∈ interior (ProperCone.innerDual (K : Set E) : Set E) := hb
  have hforall := mem_interior_iff_forall_innerDual_pos.mp hb'
  obtain ⟨δ, hδ, h⟩ := exists_pos_mul_norm_le_inner_of_forall_innerDual_pos
    (K := ProperCone.innerDual (K : Set E)) hforall
  rw [innerDual_innerDual] at h
  exact ⟨δ, hδ, fun x hx ↦ h x hx⟩

/-- In finite dimensions, `K.strictDualCone` is nonempty if and only if `K` is salient. -/
theorem nonempty_strictDualCone_iff (K : ProperCone ℝ E) :
    K.strictDualCone.Nonempty ↔ (K : ConvexCone ℝ E).Salient := by
  rw [← ProperCone.isSalient_iff_salient_toConvexCone, ← ProperCone.isSolid_innerDual_iff_isSalient]
  rfl

/-- In finite dimensions, for a salient proper cone `K`, `ProperCone.innerDual (K : Set E) ≤ K`
if and only if `K.strictDualCone ⊆ interior (K : Set E)`. -/
theorem strictDualCone_subset_interior_iff {K : ProperCone ℝ E}
    (hsal : (K : ConvexCone ℝ E).Salient) :
    ProperCone.innerDual (K : Set E) ≤ K ↔ K.strictDualCone ⊆ interior (K : Set E) := by
  refine ⟨strictDualCone_subset_interior, fun hsub ↦ ?_⟩
  have hne : K.strictDualCone.Nonempty := (nonempty_strictDualCone_iff K).mpr hsal
  have hcl : closure K.strictDualCone = (ProperCone.innerDual (K : Set E) : Set E) := by
    rw [strictDualCone_def,
      (ProperCone.innerDual (K : Set E)).convex.closure_interior_eq_closure_of_nonempty_interior
        hne,
      (ProperCone.innerDual (K : Set E)).isClosed.closure_eq]
  intro y hy
  change y ∈ (ProperCone.innerDual (K : Set E) : Set E) at hy
  rw [← hcl] at hy
  exact K.isClosed.closure_subset_iff.mpr (hsub.trans interior_subset) hy

/-- Bridge between `ProperCone.strictDualCone` and `TauCeti.openDualCone`: when `K` has nonempty
interior, `K.strictDualCone` is the Riesz image of `TauCeti.openDualCone (interior (K : Set E))`. -/
theorem strictDualCone_eq_image_openDualCone {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) :
    K.strictDualCone =
      (InnerProductSpace.toDual ℝ E).symm '' TauCeti.openDualCone (interior (K : Set E)) := by
  have hcl : closure (interior (K : Set E)) = (K : Set E) := by
    rw [K.convex.closure_interior_eq_closure_of_nonempty_interior hint, K.isClosed.closure_eq]
  ext b
  rw [mem_strictDualCone_iff_forall_pos]
  refine ⟨fun hb ↦ ⟨InnerProductSpace.toDual ℝ E b, fun v hv0 hv_cl ↦ ?_, by simp⟩,
    fun ⟨φ, hφ, hφb⟩ x hx hx0 ↦ ?_⟩
  · rw [hcl] at hv_cl
    change 0 < (InnerProductSpace.toDual ℝ E b) v
    rw [InnerProductSpace.toDual_apply_apply]
    exact hb v hv_cl hv0
  · subst hφb
    have hmem : x ∈ closure (interior (K : Set E)) := hcl.symm ▸ hx
    simpa [InnerProductSpace.toDual_symm_apply] using hφ hx0 hmem

/-- For any salient solid proper cone `K` in finite dimensions, `interior K ∩ K.strictDualCone`
is nonempty. -/
theorem nonempty_interior_inter_strictDualCone {K : ProperCone ℝ E}
    (hsal : (K : ConvexCone ℝ E).Salient) (hint : (interior (K : Set E)).Nonempty) :
    (interior (K : Set E) ∩ K.strictDualCone).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hdisj : Disjoint (interior (K : Set E)) K.strictDualCone :=
    Set.disjoint_iff_inter_eq_empty.mpr hempty
  obtain ⟨f, u, hfK, hfD⟩ := geometric_hahn_banach_open_open K.convex.interior isOpen_interior
    K.convex_strictDualCone K.isOpen_strictDualCone hdisj
  have hneD : K.strictDualCone.Nonempty := (nonempty_strictDualCone_iff K).mpr hsal
  have hu_nonneg : 0 ≤ u := by
    by_contra! hu_neg
    obtain ⟨a, ha⟩ := hint
    rcases le_or_gt 0 (f a) with hfa | hfa
    · have hlt := hfK a ha; linarith
    · let t : ℝ := u / (2 * f a)
      have ht : 0 < t := div_pos_of_neg_of_neg hu_neg (by linarith)
      let e : E ≃ₜ E := Homeomorph.smulOfNeZero t ht.ne'
      have hta : t • a ∈ interior (K : Set E) := interior_mono
        (s := e '' (K : Set E))
        (by rintro _ ⟨w, hw, rfl⟩; exact K.smul_mem hw ht.le)
        (by rw [← e.image_interior]; exact ⟨a, ha, rfl⟩)
      have hlt := hfK (t • a) hta
      have hval : f (t • a) = u / 2 := by
        rw [map_smul, smul_eq_mul]; dsimp [t]; field_simp [hfa.ne]
      linarith
  have hu_nonpos : u ≤ 0 := by
    by_contra! hu_pos
    obtain ⟨b, hb⟩ := hneD
    rcases le_or_gt (f b) 0 with hfb | hfb
    · have hlt := hfD b hb; linarith
    · let t : ℝ := u / (2 * f b)
      have ht : 0 < t := div_pos hu_pos (by linarith)
      have htb : t • b ∈ K.strictDualCone := smul_mem_strictDualCone hb ht
      have hlt := hfD (t • b) htb
      have hval : f (t • b) = u / 2 := by
        rw [map_smul, smul_eq_mul]; dsimp [t]; field_simp [hfb.ne']
      linarith
  have hu0 : u = 0 := le_antisymm hu_nonpos hu_nonneg
  subst hu0
  let v : E := (InnerProductSpace.toDual ℝ E).symm f
  have hv_cl_K : ∀ a ∈ K, ⟪v, a⟫ ≤ 0 := by
    have hcl : closure (interior (K : Set E)) = (K : Set E) := by
      rw [K.convex.closure_interior_eq_closure_of_nonempty_interior hint, K.isClosed.closure_eq]
    have hsub : closure (interior (K : Set E)) ⊆ {x : E | ⟪v, x⟫ ≤ 0} :=
      closure_minimal (fun x hx ↦ by
        have hlt := hfK x hx
        change ⟪v, x⟫ ≤ 0
        simpa [v, InnerProductSpace.toDual_symm_apply] using hlt.le)
        (isClosed_le (continuous_const.inner continuous_id) continuous_const)
    intro a ha
    change a ∈ (K : Set E) at ha
    rw [← hcl] at ha
    exact hsub ha
  have hv_cl_D : ∀ b ∈ ProperCone.innerDual (K : Set E), 0 ≤ ⟪v, b⟫ := by
    have hcl : closure K.strictDualCone = (ProperCone.innerDual (K : Set E) : Set E) := by
      rw [strictDualCone_def,
        (ProperCone.innerDual (K : Set E)).convex.closure_interior_eq_closure_of_nonempty_interior
          hneD,
        (ProperCone.innerDual (K : Set E)).isClosed.closure_eq]
    have hsub : closure K.strictDualCone ⊆ {y : E | 0 ≤ ⟪v, y⟫} :=
      closure_minimal (fun y hy ↦ by
        have hlt := hfD y hy
        change 0 ≤ ⟪v, y⟫
        simpa [v, InnerProductSpace.toDual_symm_apply] using hlt.le)
        (isClosed_le continuous_const (continuous_const.inner continuous_id))
    intro b hb
    change b ∈ (ProperCone.innerDual (K : Set E) : Set E) at hb
    rw [← hcl] at hb
    exact hsub hb
  have hnv_dual : -v ∈ ProperCone.innerDual (K : Set E) := by
    rw [mem_innerDual]; intro a ha
    rw [inner_neg_right, real_inner_comm]
    linarith [hv_cl_K a ha]
  have hv_self : 0 ≤ ⟪v, -v⟫ := hv_cl_D (-v) hnv_dual
  rw [inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hv_self
  have hv0 : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hv_self (sq_nonneg _)))
  obtain ⟨a, ha⟩ := hint
  have hlt := hfK a ha
  have hfa0 : f a = 0 := by
    have hfv : f = InnerProductSpace.toDual ℝ E v := by simp [v]
    rw [hfv, hv0, map_zero, zero_apply]
  linarith

/-- When `b ∈ K.strictDualCone` and `K` has nonempty interior in a nontrivial space `E`, `b` is
nonzero. -/
lemma ne_zero_of_mem_strictDualCone [Nontrivial E] {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) {b : E} (hb : b ∈ K.strictDualCone) :
    b ≠ 0 := by
  intro hb0
  have hsharp := K.isSharpConvexCone_interior (K.salient_of_nonempty_strictDualCone ⟨b, hb⟩) hint
  obtain ⟨v, hv⟩ := hsharp.nonempty
  have hpos := K.inner_mem_strictDualCone_pos hb (interior_subset hv) (hsharp.ne_zero hv)
  simp [hb0] at hpos

end StrictDualFiniteDim

end ProperCone

namespace Convex

/-! ### Hyperplane cross-sections, origin projection, and truncated cone caps -/

section ConeSectionsBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine hyperplane $H_b = \{x \in E \mid \langle b, x \rangle = 1\}$. -/
@[expose]
def coneHyperplane (b : E) : Set E := {x : E | ⟪b, x⟫ = 1}

/-- Definitional unfolding of `Convex.coneHyperplane`. -/
lemma coneHyperplane_def (b : E) : coneHyperplane b = {x : E | ⟪b, x⟫ = 1} := rfl

/-- Membership characterization for `Convex.coneHyperplane`. -/
@[simp, grind =]
lemma mem_coneHyperplane {b x : E} : x ∈ coneHyperplane b ↔ ⟪b, x⟫ = 1 := Iff.rfl

/-- `coneHyperplane b` is closed. -/
theorem isClosed_coneHyperplane (b : E) : IsClosed (coneHyperplane b) :=
  isClosed_eq (continuous_const.inner continuous_id) continuous_const

/-- `coneHyperplane b` is convex. -/
theorem convex_coneHyperplane (b : E) : Convex ℝ (coneHyperplane b) :=
  fun x hx y hy a b' _ _ hab ↦ by
    simp only [mem_coneHyperplane] at hx hy ⊢
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hy]
    linear_combination hab

/-- Scaling law for `coneHyperplane`: $H_{t b} = t^{-1} H_b$ for $t \ne 0$. -/
theorem coneHyperplane_smul_inv {t : ℝ} (ht : t ≠ 0) (b : E) :
    coneHyperplane (t • b) = t⁻¹ • coneHyperplane b := by
  ext x
  simp only [mem_coneHyperplane, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero ht), inv_inv,
    real_inner_smul_left, real_inner_smul_right]

/-- The orthogonal projection of the origin onto the affine hyperplane
$\{x \in E \mid \langle b, x \rangle = 1\}$, given explicitly by $\|b\|^{-2} b$. -/
@[expose]
noncomputable def orthProjOriginHyperplane (b : E) : E := (‖b‖ ^ 2)⁻¹ • b

/-- Definitional unfolding of `Convex.orthProjOriginHyperplane`. -/
lemma orthProjOriginHyperplane_def (b : E) :
    orthProjOriginHyperplane b = (‖b‖ ^ 2)⁻¹ • b := rfl

/-- Norm formula for `orthProjOriginHyperplane`: `‖orthProjOriginHyperplane b‖ = ‖b‖⁻¹`. -/
theorem norm_orthProjOriginHyperplane (b : E) :
    ‖orthProjOriginHyperplane b‖ = ‖b‖⁻¹ := by
  by_cases hb : b = 0
  · simp [orthProjOriginHyperplane, hb]
  · have hn : 0 < ‖b‖ := norm_pos_iff.mpr hb
    rw [orthProjOriginHyperplane_def, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hn.ne']

/-- On the unit sphere `Metric.sphere 0 1`, `orthProjOriginHyperplane b = b`. -/
theorem orthProjOriginHyperplane_eq_self_of_mem_sphere {b : E}
    (hb : b ∈ Metric.sphere (0 : E) 1) :
    orthProjOriginHyperplane b = b := by
  rw [Metric.mem_sphere, dist_zero_right] at hb
  simp [orthProjOriginHyperplane_def, hb]

/-- For nonzero `b`, `orthProjOriginHyperplane b` lies on `coneHyperplane b`. -/
theorem orthProjOriginHyperplane_mem_coneHyperplane {b : E} (hb : b ≠ 0) :
    orthProjOriginHyperplane b ∈ coneHyperplane b := by
  rw [mem_coneHyperplane, orthProjOriginHyperplane_def, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hb))]

/-- Nearest-point inequality: for nonzero `b` and any `x ∈ coneHyperplane b`,
`‖orthProjOriginHyperplane b‖ ≤ ‖x‖`. -/
theorem norm_orthProjOriginHyperplane_le {b x : E} (hb : b ≠ 0) (hx : x ∈ coneHyperplane b) :
    ‖orthProjOriginHyperplane b‖ ≤ ‖x‖ := by
  have hnorm : 1 = ⟪b, x⟫ := hx.symm
  have hcs : 1 ≤ ‖x‖ * ‖b‖ := (hnorm.trans_le (real_inner_le_norm b x)).trans_eq (mul_comm _ _)
  rw [norm_orthProjOriginHyperplane]
  exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hb)).mpr hcs

/-- The affine subspace `AffineSubspace.mk' (orthProjOriginHyperplane b) (ℝ ∙ b)ᗮ`, which
coincides with `coneHyperplane b` whenever `b ≠ 0`. -/
@[expose]
noncomputable def coneHyperplaneAffine (b : E) : AffineSubspace ℝ E :=
  AffineSubspace.mk' (orthProjOriginHyperplane b) (ℝ ∙ b)ᗮ

/-- Definitional unfolding of `Convex.coneHyperplaneAffine`. -/
lemma coneHyperplaneAffine_def (b : E) :
    coneHyperplaneAffine b = AffineSubspace.mk' (orthProjOriginHyperplane b) (ℝ ∙ b)ᗮ := rfl

/-- `coneHyperplaneAffine b` is always nonempty. -/
instance nonempty_coneHyperplaneAffine (b : E) : Nonempty (coneHyperplaneAffine b) :=
  ⟨⟨orthProjOriginHyperplane b, AffineSubspace.self_mem_mk' _ _⟩⟩

/-- For nonzero `b`, `(coneHyperplaneAffine b : Set E) = coneHyperplane b`. -/
theorem coe_coneHyperplaneAffine {b : E} (hb : b ≠ 0) :
    (coneHyperplaneAffine b : Set E) = coneHyperplane b := by
  have hp : ⟪orthProjOriginHyperplane b, b⟫ = 1 := by
    rw [real_inner_comm]; exact orthProjOriginHyperplane_mem_coneHyperplane hb
  ext x
  rw [SetLike.mem_coe, coneHyperplaneAffine_def, AffineSubspace.mem_mk',
    Submodule.mem_orthogonal_singleton_iff_inner_left, vsub_eq_sub, inner_sub_left,
    hp, sub_eq_zero, real_inner_comm, mem_coneHyperplane]

/-- The residual `0 -ᵥ orthProjOriginHyperplane b` is orthogonal to `coneHyperplaneAffine b`. -/
theorem vsub_orthProjOriginHyperplane_mem_orthogonal (b : E) :
    (0 : E) -ᵥ orthProjOriginHyperplane b ∈ (coneHyperplaneAffine b).directionᗮ := by
  rw [coneHyperplaneAffine_def, AffineSubspace.direction_mk', Submodule.orthogonal_orthogonal,
    vsub_eq_sub, zero_sub, orthProjOriginHyperplane_def]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b))

/-- Unique-intersection characterization of the orthogonal projection onto `coneHyperplaneAffine b`:
`(coneHyperplaneAffine b : Set E) ∩ AffineSubspace.mk' 0 (coneHyperplaneAffine b).directionᗮ =
{orthProjOriginHyperplane b}`. -/
theorem coneHyperplaneAffine_inter_orthogonal_eq_singleton (b : E) :
    (coneHyperplaneAffine b : Set E) ∩
      (AffineSubspace.mk' (0 : E) (coneHyperplaneAffine b).directionᗮ : Set E) =
      {orthProjOriginHyperplane b} := by
  ext x
  refine ⟨fun ⟨hxH, hxO⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have h1 : x -ᵥ orthProjOriginHyperplane b ∈ (coneHyperplaneAffine b).direction := by
      simpa [coneHyperplaneAffine_def] using hxH
    have h2 : x -ᵥ orthProjOriginHyperplane b ∈ (coneHyperplaneAffine b).directionᗮ := by
      have hx0 : x ∈ (coneHyperplaneAffine b).directionᗮ := by
        simpa [vsub_eq_sub, sub_zero] using hxO
      have h0 : (0 : E) -ᵥ orthProjOriginHyperplane b ∈ (coneHyperplaneAffine b).directionᗮ :=
        vsub_orthProjOriginHyperplane_mem_orthogonal b
      have hadd := (coneHyperplaneAffine b).directionᗮ.add_mem hx0 h0
      rwa [vsub_eq_sub, zero_sub, ← sub_eq_add_neg, ← vsub_eq_sub] at hadd
    have hzero : x -ᵥ orthProjOriginHyperplane b = 0 :=
      inner_self_eq_zero.mp ((coneHyperplaneAffine b).direction.inner_right_of_mem_orthogonal
        h1 h2)
    exact Set.mem_singleton_iff.mpr (eq_of_vsub_eq_zero hzero)
  · rw [Set.mem_singleton_iff.mp hx]
    refine ⟨AffineSubspace.self_mem_mk' _ _, ?_⟩
    have h0 := (coneHyperplaneAffine b).directionᗮ.neg_mem
      (vsub_orthProjOriginHyperplane_mem_orthogonal b)
    simpa [vsub_eq_sub] using h0

/-- The **hyperplane cross-section** $K_b = \{x \in K \mid \langle b, x \rangle = 1\}$ of a proper
cone `K`. -/
@[expose]
def properConeSection (K : ProperCone ℝ E) (b : E) : Set E :=
  (K : Set E) ∩ coneHyperplane b

/-- Definitional unfolding of `Convex.properConeSection`. -/
lemma properConeSection_def (K : ProperCone ℝ E) (b : E) :
    properConeSection K b = (K : Set E) ∩ coneHyperplane b := rfl

/-- Membership characterization for `Convex.properConeSection`. -/
@[simp, grind =]
lemma mem_coneSection {K : ProperCone ℝ E} {b x : E} :
    x ∈ properConeSection K b ↔ x ∈ K ∧ ⟪b, x⟫ = 1 := Iff.rfl

/-- `properConeSection K b` is closed. -/
theorem isClosed_coneSection (K : ProperCone ℝ E) (b : E) : IsClosed (properConeSection K b) :=
  K.isClosed.inter (isClosed_coneHyperplane b)

/-- `properConeSection K b` is convex. -/
theorem convex_coneSection (K : ProperCone ℝ E) (b : E) : Convex ℝ (properConeSection K b) :=
  K.convex.inter (convex_coneHyperplane b)

/-- `properConeSection K b` is contained in `coneHyperplane b`. -/
theorem coneSection_subset_coneHyperplane (K : ProperCone ℝ E) (b : E) :
    properConeSection K b ⊆ coneHyperplane b := Set.inter_subset_right

/-- Positive scaling of a cross-section: $K_{t b} = t^{-1} K_b$ for $t > 0$. -/
theorem coneSection_smul_inv (K : ProperCone ℝ E) {t : ℝ} (ht : 0 < t) (b : E) :
    properConeSection K (t • b) = t⁻¹ • properConeSection K b := by
  ext x
  simp only [mem_coneSection, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero ht.ne'), inv_inv,
    real_inner_smul_left, real_inner_smul_right]
  exact and_congr_left fun _ ↦ (K.toPointedCone.smul_mem_iff ht).symm

/-- The **truncated cone cap** $K_{\le}(b) = \{x \in K \mid \langle b, x \rangle \le 1\}$. -/
@[expose]
def coneTruncated (K : ProperCone ℝ E) (b : E) : Set E :=
  {x ∈ (K : Set E) | ⟪b, x⟫ ≤ 1}

/-- Definitional unfolding of `Convex.coneTruncated`. -/
lemma coneTruncated_def (K : ProperCone ℝ E) (b : E) :
    coneTruncated K b = {x ∈ (K : Set E) | ⟪b, x⟫ ≤ 1} := rfl

/-- Membership characterization for `Convex.coneTruncated`. -/
@[simp, grind =]
lemma mem_coneTruncated {K : ProperCone ℝ E} {b x : E} :
    x ∈ coneTruncated K b ↔ x ∈ K ∧ ⟪b, x⟫ ≤ 1 := Iff.rfl

/-- `coneTruncated K b` is closed. -/
theorem isClosed_coneTruncated (K : ProperCone ℝ E) (b : E) : IsClosed (coneTruncated K b) := by
  change IsClosed ((K : Set E) ∩ {x : E | ⟪b, x⟫ ≤ 1})
  exact K.isClosed.inter (isClosed_le (continuous_const.inner continuous_id) continuous_const)

/-- `coneTruncated K b` is convex. -/
theorem convex_coneTruncated (K : ProperCone ℝ E) (b : E) : Convex ℝ (coneTruncated K b) :=
  fun _ hx _ hy a b' ha hb' hab ↦ ⟨K.convex hx.1 hy.1 ha hb' hab, by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc a * ⟪b, _⟫ + b' * ⟪b, _⟫ ≤ a * 1 + b' * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb')
      _ = 1 := by rw [← add_mul, hab, one_mul]⟩

/-- Positive scaling of a truncated cone cap: $K_{\le}(t b) = t^{-1} K_{\le}(b)$ for $t > 0$. -/
theorem coneTruncated_smul_inv (K : ProperCone ℝ E) {t : ℝ} (ht : 0 < t) (b : E) :
    coneTruncated K (t • b) = t⁻¹ • coneTruncated K b := by
  ext x
  simp only [mem_coneTruncated, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero ht.ne'), inv_inv,
    real_inner_smul_left, real_inner_smul_right]
  exact and_congr_left fun _ ↦ (K.toPointedCone.smul_mem_iff ht).symm

end ConeSectionsBasic

section ConeSectionsComplete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- In a complete real inner product space, the direction `(coneHyperplaneAffine b).direction`
admits orthogonal projection. -/
instance instHasOrthogonalProjectionConeHyperplaneAffineDirection (b : E) :
    (coneHyperplaneAffine b).direction.HasOrthogonalProjection :=
  let _ : CompleteSpace (coneHyperplaneAffine b).direction :=
    (show IsClosed ((coneHyperplaneAffine b).direction : Set E) by
      rw [coneHyperplaneAffine_def, AffineSubspace.direction_mk']
      exact Submodule.isClosed_orthogonal _).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace (K := (coneHyperplaneAffine b).direction)

/-- Characterization via `Submodule.starProjection` (matching
`EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem`): for nonzero `b` and any
`x ∈ coneHyperplane b`, projecting `0 -ᵥ x` orthogonally onto `(coneHyperplaneAffine b).direction`
and translating back by `x` recovers `orthProjOriginHyperplane b`. -/
theorem starProjection_coneHyperplaneAffine {b x : E} (hb : b ≠ 0) (hx : x ∈ coneHyperplane b) :
    (coneHyperplaneAffine b).direction.starProjection ((0 : E) -ᵥ x) +ᵥ x =
      orthProjOriginHyperplane b := by
  have hx_aff : x ∈ coneHyperplaneAffine b := by
    change x ∈ (coneHyperplaneAffine b : Set E)
    rwa [coe_coneHyperplaneAffine hb]
  have hp_aff : orthProjOriginHyperplane b ∈ coneHyperplaneAffine b :=
    AffineSubspace.self_mem_mk' _ _
  have hdiff : orthProjOriginHyperplane b - x ∈ (coneHyperplaneAffine b).direction := by
    simpa [vsub_eq_sub] using (coneHyperplaneAffine b).vsub_mem_direction hp_aff hx_aff
  have hstar_diff : (coneHyperplaneAffine b).direction.starProjection
      (orthProjOriginHyperplane b - x) = orthProjOriginHyperplane b - x :=
    Submodule.starProjection_eq_self_iff.mpr hdiff
  have hstar_zero : (coneHyperplaneAffine b).direction.starProjection
      (-orthProjOriginHyperplane b) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr <| by
      simpa [vsub_eq_sub] using vsub_orthProjOriginHyperplane_mem_orthogonal b
  have hsplit : (0 : E) -ᵥ x = (-orthProjOriginHyperplane b) + (orthProjOriginHyperplane b - x) :=
    by rw [vsub_eq_sub, zero_sub]; abel
  rw [hsplit, map_add, hstar_zero, zero_add, hstar_diff, vadd_eq_add]
  abel

/-- Midpoint reflection identity: `orthProjOriginHyperplane b` is the midpoint of `0` and the
Euclidean reflection of `0` across `coneHyperplaneAffine b`. -/
theorem midpoint_zero_reflection_coneHyperplaneAffine (b : E) :
    midpoint ℝ (0 : E) (EuclideanGeometry.reflection (coneHyperplaneAffine b) 0) =
      orthProjOriginHyperplane b := by
  have hp_mem : orthProjOriginHyperplane b ∈ coneHyperplaneAffine b :=
    AffineSubspace.self_mem_mk' _ _
  have hstar : (coneHyperplaneAffine b).direction.starProjection
      ((0 : E) -ᵥ orthProjOriginHyperplane b) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr
      (vsub_orthProjOriginHyperplane_mem_orthogonal b)
  rw [EuclideanGeometry.reflection_apply_of_mem (coneHyperplaneAffine b) 0 hp_mem,
    Submodule.reflection_apply, hstar, smul_zero, zero_sub, vsub_eq_sub, zero_sub, neg_neg,
    vadd_eq_add, midpoint_eq_smul_add, zero_add, ← two_smul ℝ, smul_smul]
  norm_num

end ConeSectionsComplete

section ConeSectionsFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- When `b ∈ K.strictDualCone`, the truncated cone cap `coneTruncated K b` is compact. -/
theorem isCompact_coneTruncated {K : ProperCone ℝ E} {b : E} (hb : b ∈ K.strictDualCone) :
    IsCompact (coneTruncated K b) := by
  obtain ⟨δ, hδ, hbound⟩ := K.exists_pos_mul_norm_le_inner_of_mem_strictDualCone hb
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_coneTruncated K b)
    ((Metric.isBounded_closedBall (x := (0 : E)) (r := 1 / δ)).subset fun x hx ↦ ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (le_div_iff₀' hδ).mpr ((hbound x hx.1).trans hx.2)

/-- When `b ∈ K.strictDualCone`, the cross-section `properConeSection K b` is compact. -/
theorem isCompact_coneSection {K : ProperCone ℝ E} {b : E} (hb : b ∈ K.strictDualCone) :
    IsCompact (properConeSection K b) :=
  (isCompact_coneTruncated hb).of_isClosed_subset (isClosed_coneSection K b)
    fun _ hx ↦ ⟨hx.1, hx.2.le⟩

end ConeSectionsFiniteDim

/-! ### Cross-section volume, centroid, and cone volume formula -/

section ConeSectionVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The $(n - 1)$-dimensional Euclidean Hausdorff volume of `properConeSection K b`. -/
@[expose]
noncomputable def coneSectionVolume (K : ProperCone ℝ E) (b : E) : ℝ :=
  μHE[Module.finrank ℝ E - 1].real (properConeSection K b)

/-- Definitional unfolding of `Convex.coneSectionVolume`. -/
lemma coneSectionVolume_def (K : ProperCone ℝ E) (b : E) :
    coneSectionVolume K b = μHE[Module.finrank ℝ E - 1].real (properConeSection K b) := rfl

/-- `coneSectionVolume K b` is always nonnegative. -/
theorem coneSectionVolume_nonneg (K : ProperCone ℝ E) (b : E) :
    0 ≤ coneSectionVolume K b :=
  MeasureTheory.measureReal_nonneg

/-- The centroid of the cross-section `properConeSection K b` with respect to
`μHE[finrank ℝ E - 1]`. -/
@[expose]
noncomputable def coneSectionCentroid (K : ProperCone ℝ E) (b : E) : E :=
  (coneSectionVolume K b)⁻¹ •
    ∫ x in properConeSection K b, x ∂μHE[Module.finrank ℝ E - 1]

/-- Definitional unfolding of `Convex.coneSectionCentroid`. -/
lemma coneSectionCentroid_def (K : ProperCone ℝ E) (b : E) :
    coneSectionCentroid K b =
      (coneSectionVolume K b)⁻¹ •
        ∫ x in properConeSection K b, x ∂μHE[Module.finrank ℝ E - 1] := rfl

/-- Homogeneous scaling of cross-section volume:
$V_K(t b) = t^{-(n - 1)} V_K(b)$ for $t > 0$. -/
theorem coneSectionVolume_smul_inv (K : ProperCone ℝ E) {t : ℝ} (ht : 0 < t) (b : E) :
    coneSectionVolume K (t • b) =
      (t⁻¹) ^ (Module.finrank ℝ E - 1) * coneSectionVolume K b := by
  rw [coneSectionVolume_def, coneSectionVolume_def, coneSection_smul_inv K ht b,
    Measure.real, Measure.euclideanHausdorffMeasure_smul₀ _ (inv_ne_zero ht.ne'),
    ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul]
  congr 1
  simp [abs_of_pos ht]

/-- Homogeneous scaling of cross-section centroid:
$c_K(t b) = t^{-1} c_K(b)$ for $t > 0$. -/
theorem coneSectionCentroid_smul_inv [SecondCountableTopology E] (K : ProperCone ℝ E)
    {t : ℝ} (ht : 0 < t) (b : E) :
    coneSectionCentroid K (t • b) = t⁻¹ • coneSectionCentroid K b := by
  let d : ℕ := Module.finrank ℝ E - 1
  let e : E ≃ₜ E := Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero ht.ne')
  have hmap_restrict :
      (μHE[d] : Measure E).restrict (t⁻¹ • properConeSection K b) =
        ((‖t⁻¹‖₊ ^ d : NNReal) : ℝ≥0∞) •
          ((μHE[d] : Measure E).restrict (properConeSection K b)).map e := by
    ext A hA
    rw [Measure.restrict_apply hA, smul_apply, Measure.map_apply e.continuous.measurable hA,
      Measure.restrict_apply (e.continuous.measurable hA)]
    have himg : t⁻¹ • (properConeSection K b ∩ e ⁻¹' A) = A ∩ t⁻¹ • properConeSection K b := by
      ext y
      simp only [e, Homeomorph.smulOfNeZero_apply, Set.mem_smul_set_iff_inv_smul_mem₀
        (inv_ne_zero ht.ne'), inv_inv, Set.mem_inter_iff, Set.mem_preimage]
      rw [and_comm]
      exact and_congr_left fun _ ↦ by rw [← mul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [← himg, Measure.euclideanHausdorffMeasure_smul₀ d (inv_ne_zero ht.ne'),
      Set.inter_comm (e ⁻¹' A) (properConeSection K b)]
    rfl
  have hint :
      ∫ x in properConeSection K (t • b), x ∂μHE[d] =
        (t⁻¹) ^ (d + 1) • ∫ x in properConeSection K b, x ∂μHE[d] := by
    rw [coneSection_smul_inv K ht b, hmap_restrict, integral_smul_measure]
    change _ • ∫ x, id x ∂(((μHE[d] : Measure E).restrict (properConeSection K b)).map e) = _
    rw [integral_map e.continuous.measurable.aemeasurable continuous_id.aestronglyMeasurable]
    simp_rw [e, Homeomorph.smulOfNeZero_apply, id_eq]
    rw [integral_smul, ENNReal.coe_toReal, smul_smul, NNReal.coe_pow, coe_nnNorm,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le), ← pow_succ]
  rw [coneSectionCentroid_def, coneSectionCentroid_def, coneSectionVolume_smul_inv K ht b]
  change (t⁻¹ ^ d * coneSectionVolume K b)⁻¹ •
      ∫ x in properConeSection K (t • b), x ∂μHE[d] =
    t⁻¹ • ((coneSectionVolume K b)⁻¹ • ∫ x in properConeSection K b, x ∂μHE[d])
  rw [hint, mul_inv, smul_smul, smul_smul, pow_succ,
    show (t⁻¹ ^ d)⁻¹ * (coneSectionVolume K b)⁻¹ * (t⁻¹ ^ d * t⁻¹) =
      t⁻¹ * (coneSectionVolume K b)⁻¹ by
      have hne : t⁻¹ ^ d ≠ 0 := pow_ne_zero d (inv_ne_zero ht.ne')
      field_simp [hne]]

end ConeSectionVolume

section ConeSectionVolumeFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For nonzero `b`, the affine isometry `w ↦ (w : E) + orthProjOriginHyperplane b` identifies
`volume` on `(ℝ ∙ b)ᗮ` with `μHE[finrank ℝ E - 1]` restricted to `coneHyperplane b`. -/
private lemma map_volume_orthogonal_eq_restrict_coneHyperplane {b : E} (hb : b ≠ 0) :
    (volume : Measure (ℝ ∙ b)ᗮ).map (fun w : (ℝ ∙ b)ᗮ ↦ (w : E) + orthProjOriginHyperplane b) =
      (μHE[Module.finrank ℝ E - 1] : Measure E).restrict (coneHyperplane b) := by
  let f : (ℝ ∙ b)ᗮ → E := fun w ↦ (w : E) + orthProjOriginHyperplane b
  have hf_iso : Isometry f :=
    (isometry_add_right (orthProjOriginHyperplane b)).comp isometry_subtypeVal
  have hrange : Set.range f = coneHyperplane b := by
    rw [← coe_coneHyperplaneAffine hb]
    ext x
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨w, rfl⟩
      rw [SetLike.mem_coe, coneHyperplaneAffine_def, AffineSubspace.mem_mk', vsub_eq_sub,
        add_sub_cancel_right]
      exact w.property
    · rw [SetLike.mem_coe, coneHyperplaneAffine_def, AffineSubspace.mem_mk', vsub_eq_sub] at hx
      exact ⟨⟨x - orthProjOriginHyperplane b, hx⟩, by simp [f]⟩
  have hrank : Module.finrank ℝ (ℝ ∙ b)ᗮ = Module.finrank ℝ E - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ b)
    rw [finrank_span_singleton hb] at hadd
    omega
  change (volume : Measure (ℝ ∙ b)ᗮ).map f = _
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hrank,
    hf_iso.map_euclideanHausdorffMeasure, hrange]

/-- For `b : E`, the preimage of `properConeSection K b` in `(ℝ ∙ b)ᗮ` under
`w ↦ (w : E) + orthProjOriginHyperplane b`. -/
private def sectionFiber (K : ProperCone ℝ E) (b : E) : Set (ℝ ∙ b)ᗮ :=
  {w : (ℝ ∙ b)ᗮ | (w : E) + orthProjOriginHyperplane b ∈ K}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma image_sectionFiber {K : ProperCone ℝ E} {b : E} (hb : b ≠ 0) :
    (fun w : (ℝ ∙ b)ᗮ ↦ (w : E) + orthProjOriginHyperplane b) '' sectionFiber K b =
      properConeSection K b := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨hw, ?_⟩
    rw [mem_coneHyperplane, inner_add_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property, zero_add,
      orthProjOriginHyperplane_mem_coneHyperplane hb]
  · have hx_sub : x - orthProjOriginHyperplane b ∈ (ℝ ∙ b)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hx.2,
        orthProjOriginHyperplane_mem_coneHyperplane hb, sub_self]
    exact ⟨⟨x - orthProjOriginHyperplane b, hx_sub⟩, by simpa [sectionFiber] using hx.1,
      by simp⟩

omit [MeasurableSpace E] [BorelSpace E] in
private lemma isCompact_sectionFiber {K : ProperCone ℝ E} {b : E}
    (hb : b ∈ K.strictDualCone) (hb0 : b ≠ 0) : IsCompact (sectionFiber K b) := by
  let f : (ℝ ∙ b)ᗮ → E := fun w ↦ (w : E) + orthProjOriginHyperplane b
  have hf_closed : Topology.IsClosedEmbedding f :=
    ((Homeomorph.addRight (orthProjOriginHyperplane b)).isClosedEmbedding.comp
      (Isometry.isClosedEmbedding isometry_subtypeVal))
  have hpre : sectionFiber K b = f ⁻¹' properConeSection K b := by
    ext w
    have hmem : f w ∈ coneHyperplane b := by
      rw [mem_coneHyperplane, inner_add_right,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property, zero_add,
        orthProjOriginHyperplane_mem_coneHyperplane hb0]
    exact ⟨fun hw ↦ ⟨hw, hmem⟩, fun hw ↦ hw.1⟩
  rw [hpre]
  exact hf_closed.isCompact_preimage (isCompact_coneSection hb)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma convex_sectionFiber (K : ProperCone ℝ E) (b : E) :
    Convex ℝ (sectionFiber K b) := by
  intro w₁ hw₁ w₂ hw₂ a b' ha hb' hab
  change ((a • w₁ + b' • w₂ : (ℝ ∙ b)ᗮ) : E) + orthProjOriginHyperplane b ∈ K
  have heq : ((a • w₁ + b' • w₂ : (ℝ ∙ b)ᗮ) : E) + orthProjOriginHyperplane b =
      a • ((w₁ : E) + orthProjOriginHyperplane b) +
        b' • ((w₂ : E) + orthProjOriginHyperplane b) := by
    simp only [Submodule.coe_add, SetLike.val_smul, smul_add]
    rw [add_add_add_comm, ← add_smul, hab, one_smul]
  rw [heq]
  exact K.convex hw₁ hw₂ ha hb' hab

omit [MeasurableSpace E] [BorelSpace E] in
private lemma interior_sectionFiber_nonempty [Nontrivial E] {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) {b : E} (hb : b ∈ K.strictDualCone) :
    (interior (sectionFiber K b)).Nonempty := by
  have hb0 : b ≠ 0 := ProperCone.ne_zero_of_mem_strictDualCone hint hb
  have hsharp := K.isSharpConvexCone_interior (K.salient_of_nonempty_strictDualCone ⟨b, hb⟩) hint
  obtain ⟨x₀, hx₀⟩ := hint
  have hx₀_ne : x₀ ≠ 0 := hsharp.ne_zero hx₀
  have hbx₀ : 0 < ⟪b, x₀⟫ := K.inner_mem_strictDualCone_pos hb (interior_subset hx₀) hx₀_ne
  let y₀ : E := (⟪b, x₀⟫)⁻¹ • x₀
  let e_s : E ≃ₜ E := Homeomorph.smulOfNeZero (⟪b, x₀⟫)⁻¹ (inv_ne_zero hbx₀.ne')
  have hy₀_int : y₀ ∈ interior (K : Set E) := interior_mono (s := e_s '' (K : Set E))
    (by rintro _ ⟨w, hw, rfl⟩; exact K.smul_mem hw (inv_nonneg.mpr hbx₀.le))
    (by rw [← e_s.image_interior]; exact ⟨x₀, hx₀, rfl⟩)
  have hy₀_hyp : y₀ ∈ coneHyperplane b := by
    rw [mem_coneHyperplane, real_inner_smul_right, inv_mul_cancel₀ hbx₀.ne']
  let w₀ : (ℝ ∙ b)ᗮ := ⟨y₀ - orthProjOriginHyperplane b, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hy₀_hyp,
      orthProjOriginHyperplane_mem_coneHyperplane hb0, sub_self]⟩
  let f : (ℝ ∙ b)ᗮ → E := fun w ↦ (w : E) + orthProjOriginHyperplane b
  have hf_cont : Continuous f := continuous_subtypeVal.add continuous_const
  have hw₀_mem : w₀ ∈ f ⁻¹' interior (K : Set E) := by
    simpa [f, w₀] using hy₀_int
  have hsub : f ⁻¹' interior (K : Set E) ⊆ sectionFiber K b :=
    fun w hw ↦ interior_subset (s := (K : Set E)) hw
  exact ⟨w₀, interior_maximal hsub (isOpen_interior.preimage hf_cont) hw₀_mem⟩

/-- Positivity of `coneSectionVolume K b` when `K` has nonempty interior in a nontrivial space
and `b ∈ K.strictDualCone`. -/
theorem coneSectionVolume_pos [Nontrivial E] {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) {b : E} (hb : b ∈ K.strictDualCone) :
    0 < coneSectionVolume K b := by
  have hb0 : b ≠ 0 := ProperCone.ne_zero_of_mem_strictDualCone hint hb
  let f : (ℝ ∙ b)ᗮ → E := fun w ↦ (w : E) + orthProjOriginHyperplane b
  have hf_inj : Function.Injective f := fun w₁ w₂ h ↦ Subtype.ext (add_right_cancel h)
  have hf_meas : Measurable f := (continuous_subtypeVal.add continuous_const).measurable
  have hvol_eq : μHE[Module.finrank ℝ E - 1] (properConeSection K b) =
      (volume : Measure (ℝ ∙ b)ᗮ) (sectionFiber K b) := by
    rw [← Set.inter_eq_left.mpr (coneSection_subset_coneHyperplane K b),
      ← Measure.restrict_apply (isClosed_coneSection K b).measurableSet,
      ← map_volume_orthogonal_eq_restrict_coneHyperplane hb0,
      Measure.map_apply hf_meas (isClosed_coneSection K b).measurableSet,
      ← image_sectionFiber hb0, Set.preimage_image_eq _ hf_inj]
  rw [coneSectionVolume_def, Measure.real, hvol_eq]
  refine ENNReal.toReal_pos ?_ (isCompact_sectionFiber hb hb0).measure_lt_top.ne
  exact ((isOpen_interior.measure_pos volume
    (interior_sectionFiber_nonempty hint hb)).trans_le (measure_mono interior_subset)).ne'

/-- When `K` has nonempty interior in a nontrivial space and `b ∈ K.strictDualCone`, the
cross-section `properConeSection K b` has finite `(n - 1)`-dimensional Euclidean Hausdorff
measure. -/
theorem measure_coneSection_lt_top [Nontrivial E] {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) {b : E} (hb : b ∈ K.strictDualCone) :
    μHE[Module.finrank ℝ E - 1] (properConeSection K b) < ⊤ := by
  have hb0 : b ≠ 0 := ProperCone.ne_zero_of_mem_strictDualCone hint hb
  let f : (ℝ ∙ b)ᗮ → E := fun w ↦ (w : E) + orthProjOriginHyperplane b
  have hf_inj : Function.Injective f := fun w₁ w₂ h ↦ Subtype.ext (add_right_cancel h)
  have hf_meas : Measurable f := (continuous_subtypeVal.add continuous_const).measurable
  rw [← Set.inter_eq_left.mpr (coneSection_subset_coneHyperplane K b),
    ← Measure.restrict_apply (isClosed_coneSection K b).measurableSet,
    ← map_volume_orthogonal_eq_restrict_coneHyperplane hb0,
    Measure.map_apply hf_meas (isClosed_coneSection K b).measurableSet,
    ← image_sectionFiber hb0, Set.preimage_image_eq _ hf_inj]
  exact (isCompact_sectionFiber hb hb0).measure_lt_top

/-- When `K` has nonempty interior in a nontrivial space and `b ∈ K.strictDualCone`,
`coneSectionCentroid K b` lies in the relative interior (`intrinsicInterior`) of
`properConeSection K b`, and in fact belongs to `interior (K : Set E) ∩ coneHyperplane b`. -/
theorem coneSectionCentroid_mem_interior_section [Nontrivial E] {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) {b : E} (hb : b ∈ K.strictDualCone) :
    coneSectionCentroid K b ∈ intrinsicInterior ℝ (properConeSection K b) ∧
      coneSectionCentroid K b ∈ interior (K : Set E) ∩ coneHyperplane b := by
  have hb0 : b ≠ 0 := ProperCone.ne_zero_of_mem_strictDualCone hint hb
  let f : (ℝ ∙ b)ᗮ → E := fun w ↦ (w : E) + orthProjOriginHyperplane b
  let φ : (ℝ ∙ b)ᗮ →ᵃⁱ[ℝ] E :=
    { toFun := f
      linear := (ℝ ∙ b)ᗮ.subtypeₗᵢ
      map_vadd' := fun p v ↦ by
        change (v : E) + (p : E) + orthProjOriginHyperplane b =
          (v : E) + ((p : E) + orthProjOriginHyperplane b)
        exact add_assoc (v : E) (p : E) (orthProjOriginHyperplane b)
      norm_map := fun _ ↦ rfl }
  have hf_emb : MeasurableEmbedding f :=
    ((Homeomorph.addRight (orthProjOriginHyperplane b)).measurableEmbedding.comp
      (Isometry.isClosedEmbedding isometry_subtypeVal).measurableEmbedding)
  have hS_comp : IsCompact (sectionFiber K b) := isCompact_sectionFiber hb hb0
  have hS_conv : Convex ℝ (sectionFiber K b) := convex_sectionFiber K b
  have hS_int : (interior (sectionFiber K b)).Nonempty := interior_sectionFiber_nonempty hint hb
  have hV_eq : coneSectionVolume K b = volume.real (sectionFiber K b) := by
    rw [coneSectionVolume_def, Measure.real, Measure.real,
      ← Set.inter_eq_left.mpr (coneSection_subset_coneHyperplane K b),
      ← Measure.restrict_apply (isClosed_coneSection K b).measurableSet,
      ← map_volume_orthogonal_eq_restrict_coneHyperplane hb0,
      Measure.map_apply hf_emb.measurable (isClosed_coneSection K b).measurableSet,
      ← image_sectionFiber hb0, Set.preimage_image_eq _ hf_emb.injective]
  have hrestrict : (μHE[Module.finrank ℝ E - 1] : Measure E).restrict (properConeSection K b) =
      ((volume : Measure (ℝ ∙ b)ᗮ).restrict (sectionFiber K b)).map f := by
    rw [← Set.inter_eq_left.mpr (coneSection_subset_coneHyperplane K b),
      ← Measure.restrict_restrict (isClosed_coneSection K b).measurableSet,
      ← map_volume_orthogonal_eq_restrict_coneHyperplane hb0,
      Measure.restrict_map hf_emb.measurable (isClosed_coneSection K b).measurableSet,
      ← image_sectionFiber hb0, Set.preimage_image_eq _ hf_emb.injective]
  have hint_id : ∫ x in properConeSection K b, x ∂μHE[Module.finrank ℝ E - 1] =
      ((ℝ ∙ b)ᗮ.subtypeL (∫ w in sectionFiber K b, w)) +
        volume.real (sectionFiber K b) • orthProjOriginHyperplane b := by
    change ∫ x, id x
      ∂((μHE[Module.finrank ℝ E - 1] : Measure E).restrict (properConeSection K b)) = _
    rw [hrestrict, integral_map hf_emb.measurable.aemeasurable continuous_id.aestronglyMeasurable]
    have h1 : IntegrableOn (fun w : (ℝ ∙ b)ᗮ ↦ (w : E)) (sectionFiber K b) volume :=
      continuous_subtypeVal.continuousOn.integrableOn_compact hS_comp
    have h2 : IntegrableOn (fun _ : (ℝ ∙ b)ᗮ ↦ orthProjOriginHyperplane b)
        (sectionFiber K b) volume :=
      integrableOn_const hS_comp.measure_lt_top.ne
    simp only [id_eq, f]
    rw [integral_add h1 h2]
    have hcomp : ∫ w in sectionFiber K b, (ℝ ∙ b)ᗮ.subtypeL w =
        (ℝ ∙ b)ᗮ.subtypeL (∫ w in sectionFiber K b, w) :=
      ((ℝ ∙ b)ᗮ.subtypeL).integral_comp_comm
        (continuous_id.continuousOn.integrableOn_compact hS_comp)
    rw [show (∫ a in sectionFiber K b, (a : E)) =
        ∫ w in sectionFiber K b, (ℝ ∙ b)ᗮ.subtypeL w from rfl, hcomp,
      setIntegral_const]
  have hvol_pos : 0 < volume.real (sectionFiber K b) := by
    rw [← hV_eq]; exact coneSectionVolume_pos hint hb
  have hc_eq : coneSectionCentroid K b = f (Convex.centroid (sectionFiber K b)) := by
    rw [coneSectionCentroid_def, hV_eq, hint_id, smul_add, smul_smul,
      inv_mul_cancel₀ hvol_pos.ne', one_smul]
    simp only [f, Convex.centroid_def, Submodule.subtypeL_apply, SetLike.val_smul]
  have hc_int_S : Convex.centroid (sectionFiber K b) ∈ interior (sectionFiber K b) :=
    Convex.centroid_mem_interior hS_conv hS_comp hS_int
  have hc_intrinsic : coneSectionCentroid K b ∈ intrinsicInterior ℝ (properConeSection K b) := by
    rw [hc_eq, ← image_sectionFiber hb0]
    change φ (Convex.centroid (sectionFiber K b)) ∈ intrinsicInterior ℝ (φ '' sectionFiber K b)
    rw [AffineIsometry.intrinsicInterior_image]
    exact ⟨Convex.centroid (sectionFiber K b),
      interior_subset_intrinsicInterior hc_int_S, rfl⟩
  have hc_hyp : coneSectionCentroid K b ∈ coneHyperplane b := by
    rw [hc_eq, mem_coneHyperplane, inner_add_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp
        (Convex.centroid (sectionFiber K b)).property,
      zero_add, orthProjOriginHyperplane_mem_coneHyperplane hb0]
  have hc_int_K : coneSectionCentroid K b ∈ interior (K : Set E) := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc_int_S)
    let x := coneSectionCentroid K b
    have hbx : ⟪b, x⟫ = 1 := hc_hyp
    let g : E → E := fun z ↦ (⟪b, z⟫)⁻¹ • z - orthProjOriginHyperplane b
    have hg_cont : ContinuousAt g x :=
      ((ContinuousAt.inv₀ (ContinuousAt.inner continuousAt_const continuousAt_id)
        (show ⟪b, x⟫ ≠ 0 by rw [hbx]; exact one_ne_zero)).smul continuousAt_id).sub
        continuousAt_const
    have hpos_nhds : {z : E | 0 < ⟪b, z⟫} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (continuous_const.inner continuous_id)).mem_nhds
        (show (0 : ℝ) < ⟪b, x⟫ by rw [hbx]; exact zero_lt_one)
    have hball_nhds :
        {z : E | ‖g z - ((Convex.centroid (sectionFiber K b) : (ℝ ∙ b)ᗮ) : E)‖ < r} ∈ 𝓝 x := by
      have hg_x : g x = ((Convex.centroid (sectionFiber K b) : (ℝ ∙ b)ᗮ) : E) := by
        simp only [g, hbx, inv_one, one_smul]
        change coneSectionCentroid K b - orthProjOriginHyperplane b = _
        rw [hc_eq]
        simp [f]
      have hpre : g ⁻¹' Metric.ball ((Convex.centroid (sectionFiber K b) : (ℝ ∙ b)ᗮ) : E) r ∈
          𝓝 x :=
        hg_cont.preimage_mem_nhds (by rw [hg_x]; exact Metric.ball_mem_nhds _ hr)
      have hset : {z : E | ‖g z - ((Convex.centroid (sectionFiber K b) : (ℝ ∙ b)ᗮ) : E)‖ < r} =
          g ⁻¹' Metric.ball ((Convex.centroid (sectionFiber K b) : (ℝ ∙ b)ᗮ) : E) r := by
        ext z; simp [Metric.mem_ball, dist_eq_norm]
      rw [hset]
      exact hpre
    refine mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Filter.inter_mem hpos_nhds hball_nhds) fun z hz ↦ ?_)
    have hbz_pos : 0 < ⟪b, z⟫ := hz.1
    let w_vec : E := g z
    have hw_orth : w_vec ∈ (ℝ ∙ b)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp only [w_vec, g, inner_sub_right, real_inner_smul_right,
        inv_mul_cancel₀ hbz_pos.ne']
      rw [orthProjOriginHyperplane_mem_coneHyperplane hb0, sub_self]
    let w : (ℝ ∙ b)ᗮ := ⟨w_vec, hw_orth⟩
    have hw_mem : w ∈ sectionFiber K b := hball (by
      simpa [Metric.mem_ball, dist_eq_norm, w, w_vec] using hz.2)
    have hscaled : (⟪b, z⟫)⁻¹ • z ∈ K := by
      simpa [sectionFiber, w, w_vec, g] using hw_mem
    have hz_eq : z = ⟪b, z⟫ • ((⟪b, z⟫)⁻¹ • z) := by
      rw [smul_smul, mul_inv_cancel₀ hbz_pos.ne', one_smul]
    rw [hz_eq]
    exact K.smul_mem hscaled hbz_pos.le
  exact ⟨hc_intrinsic, hc_int_K, hc_hyp⟩

/-- When `K` has nonempty interior in a nontrivial space and `b ∈ K.strictDualCone`,
`coneSectionCentroid K b` lies on `coneHyperplane b`. -/
theorem coneSectionCentroid_mem_coneHyperplane [Nontrivial E] {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) {b : E} (hb : b ∈ K.strictDualCone) :
    coneSectionCentroid K b ∈ coneHyperplane b :=
  (coneSectionCentroid_mem_interior_section hint hb).2.2

/-- When `K` has nonempty interior in a nontrivial space and `b ∈ K.strictDualCone`,
`coneSectionCentroid K b` belongs to `properConeSection K b`. -/
theorem coneSectionCentroid_mem_coneSection [Nontrivial E] {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) {b : E} (hb : b ∈ K.strictDualCone) :
    coneSectionCentroid K b ∈ properConeSection K b :=
  ⟨interior_subset (coneSectionCentroid_mem_interior_section hint hb).2.1,
    coneSectionCentroid_mem_coneHyperplane hint hb⟩

/-- **Cone volume formula**: for a nontrivial finite-dimensional space `E` and
`b ∈ K.strictDualCone`,
$\mathrm{vol}(K_{\le}(b)) = (\dim E)^{-1} \|b\|^{-1} \, \mathcal{H}^{\dim E - 1}(K_b)$. -/
theorem volume_coneTruncated_eq_coneSectionVolume_div [Nontrivial E] {K : ProperCone ℝ E}
    {b : E} (hb : b ∈ K.strictDualCone) :
    volume.real (coneTruncated K b) =
      (Module.finrank ℝ E : ℝ)⁻¹ * ‖b‖⁻¹ * coneSectionVolume K b := by
  have hdim_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  by_cases hb0 : b = 0
  · subst hb0
    have hK0 : (K : Set E) = {0} := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact K.zero_mem⟩
      by_contra hx0
      have hlt := K.inner_mem_strictDualCone_pos hb hx hx0
      simp at hlt
    have hT0 : coneTruncated K 0 = {0} := by
      ext x
      simp [coneTruncated_def, hK0]
    rw [hT0, Measure.real, measure_singleton]
    simp
  · let v : E := orthProjOriginHyperplane b
    have hv_ne : v ≠ 0 := by
      dsimp [v]
      rw [orthProjOriginHyperplane_def]
      exact smul_ne_zero (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hb0))) hb0
    have hspan_v : ℝ ∙ v = ℝ ∙ b :=
      Submodule.span_singleton_smul_eq
        (IsUnit.mk0 _ (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hb0)))) b
    let T : Set E := coneTruncated K b
    have hT_meas : MeasurableSet T := (isClosed_coneTruncated K b).measurableSet
    have hslice_eq : ∀ t : ℝ,
        T ∩ (AffineSubspace.mk' (t • v +ᵥ (0 : E)) (ℝ ∙ v)ᗮ : Set E) =
          {x ∈ (K : Set E) | ⟪b, x⟫ ≤ 1 ∧ ⟪b, x⟫ = t} := by
      intro t
      ext x
      simp only [Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk', vadd_eq_add,
        add_zero, vsub_eq_sub, hspan_v, Submodule.mem_orthogonal_singleton_iff_inner_right,
        inner_sub_right, real_inner_smul_right,
        show ⟪b, v⟫ = 1 from orthProjOriginHyperplane_mem_coneHyperplane hb0, mul_one,
        sub_eq_zero, T, mem_coneTruncated]
      simp only [Set.mem_ofPred_eq, and_assoc]
    have hsupp : Function.support (fun t : ℝ ↦
        μHE[Module.finrank ℝ E - 1] (T ∩ AffineSubspace.mk' (t • v +ᵥ (0 : E)) (ℝ ∙ v)ᗮ)) ⊆
        Set.Icc (0 : ℝ) 1 := by
      intro t ht
      rw [Function.mem_support, hslice_eq t] at ht
      by_contra ht_not
      have hempty : {x ∈ (K : Set E) | ⟪b, x⟫ ≤ 1 ∧ ⟪b, x⟫ = t} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hxK hle heq
        exact ht_not ⟨heq ▸ K.inner_nonneg_of_mem_strictDualCone hb hxK, heq ▸ hle⟩
      exact ht (by rw [hempty, measure_empty])
    have hae : (fun t : ℝ ↦
        μHE[Module.finrank ℝ E - 1] (T ∩ AffineSubspace.mk' (t • v +ᵥ (0 : E)) (ℝ ∙ v)ᗮ))
        =ᵐ[(volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)]
        (fun t : ℝ ↦ ((‖t‖₊ ^ (Module.finrank ℝ E - 1) : NNReal) : ℝ≥0∞) *
          μHE[Module.finrank ℝ E - 1] (properConeSection K b)) := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
      have hslice_t : T ∩ (AffineSubspace.mk' (t • v +ᵥ (0 : E)) (ℝ ∙ v)ᗮ : Set E) =
          t • properConeSection K b := by
        rw [hslice_eq t]
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_smul_set_iff_inv_smul_mem₀ ht.1.ne',
          mem_coneSection, real_inner_smul_right]
        refine ⟨fun ⟨hxK, _, hbx⟩ ↦ ⟨K.smul_mem hxK (inv_nonneg.mpr ht.1.le), ?_⟩,
          fun ⟨hxK, hbx⟩ ↦ ?_⟩
        · rw [hbx, inv_mul_cancel₀ ht.1.ne']
        · have hx_mem : x ∈ K := by
            simpa [smul_smul, mul_inv_cancel₀ ht.1.ne'] using K.smul_mem hxK ht.1.le
          have hbx' : ⟪b, x⟫ = t := by
            rw [inv_mul_eq_one₀ ht.1.ne'] at hbx; exact hbx.symm
          exact ⟨hx_mem, hbx'.le.trans ht.2, hbx'⟩
      dsimp only
      rw [hslice_t, Measure.euclideanHausdorffMeasure_smul₀ _ ht.1.ne', ENNReal.smul_def,
        smul_eq_mul]
    have hpow_int :
        ∫⁻ t in Set.Icc (0 : ℝ) 1, ((‖t‖₊ ^ (Module.finrank ℝ E - 1) : NNReal) : ℝ≥0∞) =
          ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹) := by
      calc ∫⁻ t in Set.Icc (0 : ℝ) 1, ((‖t‖₊ ^ (Module.finrank ℝ E - 1) : NNReal) : ℝ≥0∞)
          = ENNReal.ofReal (∫ t in Set.Icc (0 : ℝ) 1,
              ((‖t‖₊ ^ (Module.finrank ℝ E - 1) : ℝ≥0) : ℝ)) :=
            lintegral_coe_eq_integral (fun t : ℝ ↦ ‖t‖₊ ^ (Module.finrank ℝ E - 1))
              (Continuous.integrableOn_Icc (a := (0 : ℝ)) (b := (1 : ℝ)) (μ := volume)
                (by fun_prop))
        _ = ENNReal.ofReal (∫ t in Set.Icc (0 : ℝ) 1, t ^ (Module.finrank ℝ E - 1)) := by
            congr 1
            refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
            simp [abs_of_nonneg ht.1]
        _ = ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹) := by
            congr 1
            rw [integral_Icc_eq_integral_Ioc (μ := volume),
              ← intervalIntegral.integral_of_le zero_le_one,
              _root_.integral_pow, zero_pow (by omega), sub_zero, one_pow,
              Nat.cast_sub hdim_pos, Nat.cast_one]
            ring
    have hvol : volume T = ‖v‖ₑ * (ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹) *
        μHE[Module.finrank ℝ E - 1] (properConeSection K b)) := by
      rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
        EuclideanGeometry.euclideanHausdorffMeasure_eq_lintegral (0 : E) hv_ne hT_meas,
        ← setLIntegral_eq_of_support_subset hsupp, lintegral_congr_ae hae,
        lintegral_mul_const _ (by fun_prop), hpow_int]
    rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_mul,
      show (‖v‖ₑ).toReal = ‖v‖ from rfl,
      show ‖v‖ = ‖b‖⁻¹ from norm_orthProjOriginHyperplane b,
      ENNReal.toReal_ofReal (by positivity), coneSectionVolume_def, Measure.real]
    ring

/-- When `K` has nonempty interior in a nontrivial space and `b ∈ K.strictDualCone`, the
truncated cone cap `coneTruncated K b` has strictly positive volume. -/
theorem volume_coneTruncated_pos [Nontrivial E] {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) {b : E} (hb : b ∈ K.strictDualCone) :
    0 < volume.real (coneTruncated K b) := by
  rw [volume_coneTruncated_eq_coneSectionVolume_div hb]
  have hb0 : b ≠ 0 := ProperCone.ne_zero_of_mem_strictDualCone hint hb
  have hdim_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  have hnorm_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have hV_pos : 0 < coneSectionVolume K b := coneSectionVolume_pos hint hb
  positivity

end ConeSectionVolumeFiniteDim

section BasicWitnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: `(1, 1)` belongs to
`(ProperCone.nonnegOrthant (Fin 2)).strictDualCone`, whereas `(1, 0)` does not. -/
theorem exists_mem_and_notMem_strictDualCone_nonnegOrthant_finTwo :
    ∃ b₁ b₂ : EuclideanSpace ℝ (Fin 2),
      b₁ ∈ (ProperCone.nonnegOrthant (Fin 2)).strictDualCone ∧
        b₂ ∉ (ProperCone.nonnegOrthant (Fin 2)).strictDualCone := by
  refine ⟨!₂[1, 1], !₂[1, 0], ?_, ?_⟩
  · rw [ProperCone.mem_strictDualCone_iff_forall_pos]
    intro x hx hx0
    have h0 : 0 ≤ x.ofLp 0 := hx 0
    have h1 : 0 ≤ x.ofLp 1 := hx 1
    have hne : x.ofLp 0 ≠ 0 ∨ x.ofLp 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hx0 (WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> tauto))
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one]
    rcases hne with h0' | h1'
    · linarith [lt_of_le_of_ne h0 h0'.symm]
    · linarith [lt_of_le_of_ne h1 h1'.symm]
  · rw [ProperCone.mem_strictDualCone_iff_forall_pos]
    push Not
    refine ⟨!₂[0, 1], fun i ↦ by fin_cases i <;> norm_num, fun h0 ↦ ?_, ?_⟩
    · have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) h0
      norm_num at this
    · rw [PiLp.inner_apply, Fin.sum_univ_two]
      norm_num

/-- Non-salient negative witness: `(ProperCone.planarHalfspace).strictDualCone = ∅`. -/
theorem strictDualCone_planarHalfspace_eq_empty :
    ProperCone.planarHalfspace.strictDualCone = ∅ := by
  by_contra hne
  exact ProperCone.not_isSalient_planarHalfspace
    (ProperCone.isSalient_iff_salient_toConvexCone.mpr
      (ProperCone.salient_of_nonempty_strictDualCone (Set.ne_empty_iff_nonempty.mp hne)))

end BasicWitnesses

end Convex
