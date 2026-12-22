module

public import PaperLib.Geometry.Convex.RadialArea
public import PaperLib.Geometry.Convex.Tomography.Basic
public import PaperLib.Geometry.Convex.Tomography.SphericalAverage
public import PaperLib.Geometry.Convex.Zonoid.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.UniformSpace.Dini
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Lutwak and Gardner–Zhang Intersection Bodies and Koldobsky's Theorem

This module develops the radial metric on star bodies, origin-symmetric star bodies, Lutwak's
intersection body operator, Gardner–Zhang intersection bodies, and Koldobsky's theorem showing that
the polar body of every full-dimensional zonoid in dimension `n ≥ 2` is an intersection body:
- **Radial metric & symmetry**: `StarBody.radialDist`, `StarBody.IsOriginSymmetric`,
  `ConvexBody.toStarBody`.
- **Lutwak's intersection body (`StarBody.lutwakIntersectionBody`)**: the origin-symmetric star
  body with radial function $\mathrm{vol}_{n - 1}(L \cap \xi^\perp)$ via `Convex.funkTransform`,
  with symmetrization invariance, orthogonal equivariance, dilation homogeneity, and evaluation on
  closed balls.
- **Gardner–Zhang intersection bodies (`StarBody.IsIntersectionBody`,
  `ConvexBody.IsIntersectionBody`)**: radial-metric closure of Lutwak intersection bodies,
  sequential characterizations, `StarBody.IsIntersectionBody.of_tendsto_radialDist`, and ball
  witnesses.
- **Koldobsky's theorem (`ConvexBody.IsZonoid.isIntersectionBody_polarBody`)**: every polar body
  `Z°` of a full-dimensional zonoid `Z` (`n ≥ 2`) is an intersection body, illustrated on
  `ConvexBody.euclideanCrossPolytope`.

## Main declarations

- `StarBody.radialDist`, `StarBody.radialDist_nonneg`, `StarBody.radialDist_self`,
  `StarBody.radialDist_comm`, `StarBody.radialDist_triangle`,
  `StarBody.abs_radialFun_sub_le_radialDist`, `StarBody.radialDist_eq_zero_iff`,
  `StarBody.IsOriginSymmetric`, `StarBody.isOriginSymmetric_iff`,
  `StarBody.IsOriginSymmetric.radialFun_neg`, `ConvexBody.toStarBody`, `Convex.IsStarBody.smul_pos`.
- `StarBody.lutwakIntersectionBody`, `StarBody.radialFun_lutwakIntersectionBody_sphere`,
  `StarBody.radialFun_lutwakIntersectionBody_eq_inv_mul_funkTransform`,
  `StarBody.isOriginSymmetric_lutwakIntersectionBody`, `StarBody.lutwakIntersectionBody_symmetrize`,
  `StarBody.lutwakIntersectionBody_image_linearIsometryEquiv`,
  `StarBody.lutwakIntersectionBody_smul_pos`, `StarBody.lutwakIntersectionBody_closedBall`.
- `StarBody.IsIntersectionBody`, `StarBody.isIntersectionBody_iff_exists_seq`,
  `StarBody.isIntersectionBody_lutwakIntersectionBody`,
  `StarBody.IsIntersectionBody.of_tendsto_radialDist`, `ConvexBody.IsIntersectionBody`,
  `ConvexBody.isIntersectionBody_closedBall`, `ConvexBody.not_isIntersectionBody_shiftedClosedBall`,
  `ConvexBody.IsZonoid.isIntersectionBody_polarBody`,
  `ConvexBody.isIntersectionBody_euclideanCrossPolytope`.

## References

* Dmitry Ryabogin, Artem Zvavitch, *Zonoids whose polars are zonoids: the Banach--Mazur distance
  need not tend to one*, arXiv:2609.10852 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace NNReal Pointwise Topology

/-! ### Section 1: Radial Metric, Origin-Symmetric Star Bodies, and `ConvexBody.toStarBody` -/

namespace StarBody

section RadialMetricAndSymmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma ne_zero_of_sphere_one {V : Type*} [NormedAddCommGroup V] (u : sphere (0 : V) 1) :
    (u : V) ≠ 0 := fun h0 ↦ by have h1 := mem_sphere_zero_iff_norm.mp u.property; simp [h0] at h1

private lemma ext_radialFun {K M : StarBody E} (h : ∀ ξ : sphere (0 : E) 1,
    Convex.radialFun (K : Set E) ξ.val = Convex.radialFun (M : Set E) ξ.val) : K = M :=
  SetLike.coe_injective (K.isStarBody.eq_of_radialFun_eq M.isStarBody h)

private lemma bddAbove_range_abs_radialFun_sub (K M : StarBody E) : BddAbove (Set.range
    fun ξ : sphere (0 : E) 1 ↦ |Convex.radialFun (K : Set E) ξ.val -
      Convex.radialFun (M : Set E) ξ.val|) := by
  obtain ⟨RK, -, hRK⟩ := K.isStarBody.exists_subset_closedBall
  obtain ⟨RM, -, hRM⟩ := M.isStarBody.exists_subset_closedBall
  refine ⟨RK + RM, ?_⟩; rintro _ ⟨ξ, rfl⟩
  have hle : ∀ {L : StarBody E} {R : ℝ}, (L : Set E) ⊆ Metric.closedBall (0 : E) R →
      Convex.radialFun (L : Set E) ξ.val ≤ R := fun {L} {R} hLR ↦ by
    have hm := hLR (Convex.radialFun_smul_mem L.isCompact L.zero_mem (ne_zero_of_sphere_one ξ))
    rwa [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Convex.radialFun_nonneg _ _),
      mem_sphere_zero_iff_norm.mp ξ.property, mul_one] at hm
  rw [abs_le]; constructor <;> linarith [hle hRK, hle hRM,
    Convex.radialFun_nonneg (K : Set E) ξ.val, Convex.radialFun_nonneg (M : Set E) ξ.val]

/-- The radial distance $d_r(K, M) = \sup_{\xi \in \mathbb{S}(E)} |\rho_K(\xi) - \rho_M(\xi)|$
between two star bodies `K` and `M` in a real normed space `E`. -/
noncomputable def radialDist (K M : StarBody E) : ℝ :=
  ⨆ ξ : sphere (0 : E) 1, |Convex.radialFun (K : Set E) ξ.val - Convex.radialFun (M : Set E) ξ.val|

/-- Definitional unfolding of `StarBody.radialDist`. -/
theorem radialDist_def (K M : StarBody E) : K.radialDist M = ⨆ ξ : sphere (0 : E) 1,
    |Convex.radialFun (K : Set E) ξ.val - Convex.radialFun (M : Set E) ξ.val| := (rfl)

/-- Expression of `StarBody.radialDist` as `sSup` over `Set.univ` on the unit sphere. -/
theorem radialDist_eq_sSup (K M : StarBody E) : K.radialDist M = sSup ((fun ξ : sphere (0 : E) 1 ↦
    |Convex.radialFun (K : Set E) ξ.val - Convex.radialFun (M : Set E) ξ.val|) '' univ) := by
  rw [radialDist_def, image_univ]; rfl

/-- The radial distance `StarBody.radialDist K M` is always nonnegative. -/
theorem radialDist_nonneg (K M : StarBody E) : 0 ≤ K.radialDist M :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- The radial distance from a star body to itself is zero. -/
@[simp, grind =] theorem radialDist_self (K : StarBody E) : K.radialDist K = 0 := by
  simp [radialDist_def]

/-- Symmetry of the radial distance: $d_r(K, M) = d_r(M, K)$. -/
theorem radialDist_comm (K M : StarBody E) : K.radialDist M = M.radialDist K := by
  simp only [radialDist_def, abs_sub_comm]

/-- Pointwise radial-function difference bound by `StarBody.radialDist`. -/
theorem abs_radialFun_sub_le_radialDist (K M : StarBody E) (ξ : sphere (0 : E) 1) :
    |Convex.radialFun (K : Set E) ξ.val - Convex.radialFun (M : Set E) ξ.val| ≤ K.radialDist M :=
  le_ciSup (bddAbove_range_abs_radialFun_sub K M) ξ

/-- Upper-bound characterization of `StarBody.radialDist` for nonnegative thresholds. -/
theorem radialDist_le_iff {K M : StarBody E} {c : ℝ} (hc : 0 ≤ c) :
    K.radialDist M ≤ c ↔ ∀ ξ : sphere (0 : E) 1,
      |Convex.radialFun (K : Set E) ξ.val - Convex.radialFun (M : Set E) ξ.val| ≤ c :=
  ⟨fun h ξ ↦ (abs_radialFun_sub_le_radialDist K M ξ).trans h, fun h ↦ Real.iSup_le h hc⟩

/-- Triangle inequality for the radial distance `StarBody.radialDist`. -/
theorem radialDist_triangle (K L M : StarBody E) :
    K.radialDist M ≤ K.radialDist L + L.radialDist M :=
  (radialDist_le_iff (add_nonneg (radialDist_nonneg K L) (radialDist_nonneg L M))).mpr fun ξ ↦
    (by rw [show Convex.radialFun (K : Set E) ξ.val - Convex.radialFun (M : Set E) ξ.val =
        (Convex.radialFun (K : Set E) ξ.val - Convex.radialFun (L : Set E) ξ.val) +
        (Convex.radialFun (L : Set E) ξ.val - Convex.radialFun (M : Set E) ξ.val) by ring]
        exact (abs_add_le _ _).trans (add_le_add (abs_radialFun_sub_le_radialDist K L ξ)
          (abs_radialFun_sub_le_radialDist L M ξ)))

/-- Definiteness of `StarBody.radialDist`: $d_r(K, M) = 0 \iff K = M$. -/
theorem radialDist_eq_zero_iff (K M : StarBody E) : K.radialDist M = 0 ↔ K = M :=
  ⟨fun h ↦ ext_radialFun fun ξ ↦ sub_eq_zero.mp (abs_nonpos_iff.mp
    ((abs_radialFun_sub_le_radialDist K M ξ).trans_eq h)), fun h ↦ h ▸ radialDist_self K⟩

/-- A star body `L : StarBody E` is *origin-symmetric* if $x \in L$ implies $-x \in L$. -/
def IsOriginSymmetric (L : StarBody E) : Prop := ∀ x ∈ (L : Set E), -x ∈ (L : Set E)

/-- Definitional unfolding of `StarBody.IsOriginSymmetric`. -/
theorem isOriginSymmetric_def (L : StarBody E) :
    L.IsOriginSymmetric ↔ ∀ x ∈ (L : Set E), -x ∈ (L : Set E) := Iff.rfl

/-- Characterization of `StarBody.IsOriginSymmetric`. -/
@[simp, grind =] theorem isOriginSymmetric_iff {L : StarBody E} :
    L.IsOriginSymmetric ↔ ∀ x ∈ L, -x ∈ L := Iff.rfl

/-- Origin symmetry preserves membership under negation. -/
theorem IsOriginSymmetric.neg_mem {L : StarBody E} (hL : L.IsOriginSymmetric) {x : E} (hx : x ∈ L) :
    -x ∈ L := hL x hx

/-- For an origin-symmetric star body `L`, $-x \in L$ if and only if $x \in L$. -/
theorem IsOriginSymmetric.neg_mem_iff {L : StarBody E} (hL : L.IsOriginSymmetric) {x : E} :
    -x ∈ L ↔ x ∈ L := ⟨fun hx ↦ neg_neg x ▸ hL (-x) hx, hL x⟩

/-- The radial function of an origin-symmetric star body is even: $\rho_L(-u) = \rho_L(u)$. -/
theorem IsOriginSymmetric.radialFun_neg {L : StarBody E} (hL : L.IsOriginSymmetric) (u : E) :
    Convex.radialFun (L : Set E) (-u) = Convex.radialFun (L : Set E) u := by
  have hset : {c : ℝ | 0 ≤ c ∧ c • (-u) ∈ (L : Set E)} =
      {c : ℝ | 0 ≤ c ∧ c • u ∈ (L : Set E)} := by
    ext c; simp only [mem_ofPred_eq, smul_neg]; exact and_congr_right fun _ ↦ hL.neg_mem_iff
  rw [Convex.radialFun_def, hset, Convex.radialFun_def]

/-- Origin symmetry of a star body is equivalent to evenness of its radial function on the unit
sphere. -/
theorem isOriginSymmetric_iff_radialFun_neg {L : StarBody E} :
    L.IsOriginSymmetric ↔ ∀ ξ : sphere (0 : E) 1,
      Convex.radialFun (L : Set E) (-ξ.val) = Convex.radialFun (L : Set E) ξ.val := by
  refine ⟨fun hL ξ ↦ hL.radialFun_neg ξ.val, fun h x hx ↦ ?_⟩
  by_cases hx0 : x = 0
  · simpa [hx0] using L.zero_mem
  · rw [Convex.mem_iff_norm_le_radialFun L.isCompact L.starConvex (neg_ne_zero.mpr hx0), norm_neg]
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let ξ : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, by rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']⟩
    rw [show ‖x‖⁻¹ • (-x) = -ξ.val by simp [ξ, smul_neg], h ξ]
    exact (Convex.mem_iff_norm_le_radialFun L.isCompact L.starConvex hx0).mp hx

/-- A star body generated by an even positive continuous sphere function is origin-symmetric. -/
theorem isOriginSymmetric_starSetOfSphereFun [ProperSpace E] {f : sphere (0 : E) 1 → ℝ}
    (hf : Continuous f) (hpos : ∀ u, 0 < f u) (heven : ∀ u, f (-u) = f u) :
    (⟨Convex.starSetOfSphereFun f, Convex.isStarBody_starSetOfSphereFun hf hpos⟩ :
      StarBody E).IsOriginSymmetric := by
  rw [isOriginSymmetric_iff_radialFun_neg]; intro ξ
  change Convex.radialFun (Convex.starSetOfSphereFun f) (-ξ).val =
    Convex.radialFun (Convex.starSetOfSphereFun f) ξ.val
  rw [Convex.radialFun_starSetOfSphereFun (fun u ↦ (hpos u).le) (-ξ),
    Convex.radialFun_starSetOfSphereFun (fun u ↦ (hpos u).le) ξ, heven ξ]

/-- Every positive-radius closed ball `StarBody.closedBall r hr` is origin-symmetric. -/
theorem isOriginSymmetric_closedBall [ProperSpace E] {r : ℝ} (hr : 0 < r) :
    (StarBody.closedBall (E := E) r hr).IsOriginSymmetric := fun _ hx ↦ by
  simpa [StarBody.mem_closedBall, norm_neg] using hx
end RadialMetricAndSymmetry
end StarBody

namespace Convex

private lemma radialFun_smul_set_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Set E) {c : ℝ} (hc : 0 < c) (u : E) : radialFun (c • L) u = c * radialFun L u := by
  have hset : {d : ℝ | 0 ≤ d ∧ d • u ∈ c • L} = c • {t : ℝ | 0 ≤ t ∧ t • u ∈ L} := by
    ext d; simp only [mem_ofPred_eq, mem_smul_set, smul_eq_mul]
    exact ⟨fun ⟨hd, y, hy, hye⟩ ↦ ⟨c⁻¹ * d, ⟨mul_nonneg (inv_nonneg.mpr hc.le) hd, by
      rwa [mul_smul, ← hye, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩,
      mul_inv_cancel_left₀ hc.ne' d⟩, fun ⟨t, ⟨ht, htu⟩, h⟩ ↦
      ⟨h ▸ mul_nonneg hc.le ht, t • u, htu, by rw [← h, smul_smul, mul_comm]⟩⟩
  rw [radialFun_def, hset, radialFun_def]; exact Real.sSup_smul_of_nonneg hc.le _

/-- Positive scalar dilation preserves the star-body property `Convex.IsStarBody`. -/
theorem IsStarBody.smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Set E}
    (hL : IsStarBody L) {c : ℝ} (hc : 0 < c) : IsStarBody (c • L) := by
  have himg : c • L = (fun x : E ↦ c • x) '' L := by ext x; simp [mem_smul_set]
  exact {
    isCompact := himg ▸ hL.isCompact.image (continuous_const_smul c)
    starConvex := by rw [starConvex_zero_iff]; rintro _ ⟨x, hx, rfl⟩ a ha0 ha1; rw [smul_comm]
                     exact smul_mem_smul_set (starConvex_zero_iff.mp hL.starConvex hx ha0 ha1)
    zero_mem_interior := by let g : E ≃ₜ E := Homeomorph.smulOfNeZero c hc.ne'
                            rw [show c • L = g '' L from himg, ← g.image_interior]
                            exact ⟨0, hL.zero_mem_interior, smul_zero c⟩
    continuous_radialFun := by
      rw [show (fun u : sphere (0 : E) 1 ↦ radialFun (c • L) u.val) =
          fun u : sphere (0 : E) 1 ↦ c * radialFun L u.val from
        funext fun u ↦ radialFun_smul_set_pos L hc u.val]
      exact continuous_const.mul hL.continuous_radialFun }
end Convex

namespace ConvexBody

section ToStarBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- View a convex body `K : ConvexBody E` with `0 ∈ interior K` as a `StarBody E`. -/
def toStarBody (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) : StarBody E :=
  ⟨(K : Set E), Convex.isStarBody_of_isCompact_convex K.isCompact K.convex h0⟩

/-- Definitional unfolding of `ConvexBody.toStarBody`. -/
theorem toStarBody_def (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) :
    K.toStarBody h0 =
      ⟨(K : Set E), Convex.isStarBody_of_isCompact_convex K.isCompact K.convex h0⟩ := (rfl)

/-- The underlying set of `K.toStarBody h0` coincides with `(K : Set E)`. -/
@[simp, grind =] theorem coe_toStarBody (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) :
    ((K.toStarBody h0 : StarBody E) : Set E) = K := (rfl)

/-- Membership in `K.toStarBody h0` coincides with membership in `K`. -/
@[simp, grind =] theorem mem_toStarBody (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    {x : E} : x ∈ K.toStarBody h0 ↔ x ∈ K := Iff.rfl

/-- Origin symmetry transfers from a convex body `K` to `K.toStarBody h0`. -/
theorem IsOriginSymmetric.toStarBody {K : ConvexBody E} (hK : K.IsOriginSymmetric)
    (h0 : (0 : E) ∈ interior (K : Set E)) : (K.toStarBody h0).IsOriginSymmetric :=
  StarBody.isOriginSymmetric_iff.mpr fun _ hx ↦ (ConvexBody.isOriginSymmetric_iff.mp hK) _ hx

/-- Origin symmetry of `K.toStarBody h0` is equivalent to origin symmetry of `K`. -/
@[grind =] theorem isOriginSymmetric_toStarBody_iff (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    (K.toStarBody h0).IsOriginSymmetric ↔ K.IsOriginSymmetric :=
  ⟨fun h ↦ ConvexBody.isOriginSymmetric_iff.mpr fun _ hx ↦
      (StarBody.isOriginSymmetric_iff.mp h) _ hx, fun h ↦ h.toStarBody h0⟩

/-- Converting `ConvexBody.closedBall 0 hr.le` (`r > 0`) to `StarBody E` yields
`StarBody.closedBall r hr`. -/
theorem toStarBody_closedBall [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 < r)
    (h0 : (0 : E) ∈ interior (ConvexBody.closedBall (0 : E) _ hr.le : Set E)) :
    (ConvexBody.closedBall (0 : E) _ hr.le).toStarBody h0 = StarBody.closedBall r hr :=
  SetLike.coe_injective (by rw [coe_toStarBody, ConvexBody.coe_closedBall, StarBody.coe_closedBall])
end ToStarBody
end ConvexBody

/-! ### Section 2: Lutwak's Intersection Body -/

namespace StarBody

section LutwakIntersectionBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma finrank_orthogonal_sphere (ξ : sphere (0 : E) 1) :
    Module.finrank ℝ (ℝ ∙ (ξ : E))ᗮ = Module.finrank ℝ E - 1 := by
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (ξ : E))
  rw [finrank_span_singleton (ne_zero_of_sphere_one ξ)] at h; omega

omit [MeasurableSpace E] [BorelSpace E] in
private lemma nontrivial_orthogonal_sphere (hdim : 2 ≤ Module.finrank ℝ E)
    (ξ : sphere (0 : E) 1) : Nontrivial (ℝ ∙ (ξ : E))ᗮ := by
  apply Module.nontrivial_of_finrank_pos (R := ℝ); rw [finrank_orthogonal_sphere ξ]; omega

private lemma integral_toSphere_linearIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) (g : sphere (0 : E₂) 1 → ℝ) :
    ∫ u : sphere (0 : E₁) 1, g (e.unitSphereEquiv u) ∂(volume : Measure E₁).toSphere =
      ∫ v : sphere (0 : E₂) 1, g v ∂(volume : Measure E₂).toSphere := by
  have hmap : (volume : Measure E₁).toSphere.map e.unitSphereEquiv =
      (volume : Measure E₂).toSphere := by
    rw [show (e.unitSphereEquiv : _ → _) = Subtype.map e (fun x hx ↦ by simpa using hx) from
        funext fun _ ↦ Subtype.ext (by simp), e.map_toSphere _, e.measurePreserving.map_eq]
  rw [← hmap]
  have hemb : MeasurableEmbedding e.unitSphereEquiv := by
    rw [show (e.unitSphereEquiv : _ → _) = (e.unitSphereIsometryEquiv.toHomeomorph : _ → _) from
      funext fun _ ↦ Subtype.ext (by simp)]
    exact e.unitSphereIsometryEquiv.toHomeomorph.measurableEmbedding
  exact (hemb.integral_map g).symm

private def restrictOrthoEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] (e : E₁ ≃ₗᵢ[ℝ] E₂) (ξ : sphere (0 : E₁) 1) :
    (ℝ ∙ (ξ : E₁))ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ (e.unitSphereEquiv ξ : E₂))ᗮ where
  toFun x := ⟨e x.val, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, e.inner_map_map]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.property⟩
  invFun y := ⟨e.symm y.val, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
    rw [← e.inner_map_map, e.apply_symm_apply]
    simpa [LinearIsometryEquiv.coe_unitSphereEquiv_apply] using
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property⟩
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_smul' c x := Subtype.ext (map_smul e c x.val)
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  norm_map' x := e.norm_map x.val

private lemma funkTransform_comp_linearIsometryEquiv_general {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) (g : sphere (0 : E₂) 1 → ℝ) (ξ : sphere (0 : E₁) 1) :
    Convex.funkTransform (fun u ↦ g (e.unitSphereEquiv u)) ξ =
      Convex.funkTransform g (e.unitSphereEquiv ξ) := by
  rw [Convex.funkTransform_def, Convex.funkTransform_def]
  simp_rw [show ∀ u : sphere (0 : (ℝ ∙ (ξ : E₁))ᗮ) 1,
      e.unitSphereEquiv (Convex.orthoSphereIncl ξ u) = Convex.orthoSphereIncl
        (e.unitSphereEquiv ξ) ((restrictOrthoEquiv e ξ).unitSphereEquiv u) from
    fun _ ↦ Subtype.ext (by simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
      Convex.coe_orthoSphereIncl]; rfl)]
  exact integral_toSphere_linearIsometryEquiv (restrictOrthoEquiv e ξ)
    (fun v ↦ g (Convex.orthoSphereIncl (e.unitSphereEquiv ξ) v))

private lemma continuous_funkTransform_general {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) :
    Continuous (Convex.funkTransform f) := by
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  let g : sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 → ℝ :=
    fun v ↦ f (e.symm.unitSphereEquiv v)
  rw [show Convex.funkTransform f = fun ξ ↦ Convex.funkTransform g (e.unitSphereEquiv ξ) from
    funext fun ξ ↦ by
      conv_lhs => rw [show f = fun u ↦ g (e.unitSphereEquiv u) from
        funext fun u ↦ congrArg f (Subtype.ext (by simp))]
      exact funkTransform_comp_linearIsometryEquiv_general e g ξ]
  exact (Convex.continuous_funkTransform (hf.comp e.symm.isometry_unitSphereEquiv.continuous)).comp
    e.isometry_unitSphereEquiv.continuous

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma radialFun_preimage_subtype {S : Set E} {W : Submodule ℝ E} (u : W) :
    Convex.radialFun ((Subtype.val : W → E) ⁻¹' S) u = Convex.radialFun S u.val := (rfl)

omit [MeasurableSpace E] [BorelSpace E] in
/-- For any star body `L : StarBody E` and unit direction `ξ`, the hyperplane section
`(Subtype.val : (ℝ ∙ (ξ : E))ᗮ → E) ⁻¹' (L : Set E)` is a star body in `(ℝ ∙ (ξ : E))ᗮ`. -/
theorem isStarBody_preimage_orthogonal (L : StarBody E) (ξ : sphere (0 : E) 1) :
    Convex.IsStarBody ((Subtype.val : (ℝ ∙ (ξ : E))ᗮ → E) ⁻¹' (L : Set E)) where
  isCompact := by
    obtain ⟨R, -, hR⟩ := L.isStarBody.exists_subset_closedBall
    exact Metric.isCompact_of_isClosed_isBounded
      (L.isStarBody.isClosed.preimage continuous_subtypeVal) (isBounded_closedBall.subset
        fun _ hy ↦ mem_closedBall_zero_iff.mpr (mem_closedBall_zero_iff.mp (hR hy)))
  starConvex := fun _ hy a b ha hb hab ↦ L.starConvex hy ha hb hab
  zero_mem_interior :=
    preimage_interior_subset_interior_preimage continuous_subtypeVal L.zero_mem_interior
  continuous_radialFun := by
    rw [show (fun u : sphere (0 : (ℝ ∙ (ξ : E))ᗮ) 1 ↦
        Convex.radialFun ((Subtype.val : (ℝ ∙ (ξ : E))ᗮ → E) ⁻¹' (L : Set E)) u.val) =
        (fun θ : sphere (0 : E) 1 ↦ Convex.radialFun (L : Set E) θ.val) ∘
          Convex.orthoSphereIncl ξ from funext fun u ↦ radialFun_preimage_subtype u.val]
    exact L.isStarBody.continuous_radialFun.comp (Convex.continuous_orthoSphereIncl ξ)

/-- The `(finrank ℝ E - 1)`-dimensional volume of
`(Subtype.val : (ℝ ∙ (ξ : E))ᗮ → E) ⁻¹' (L : Set E)` equals
`((finrank ℝ E : ℝ) - 1)⁻¹ * Convex.funkTransform ... ξ`. -/
theorem volume_real_preimage_orthogonal_eq (hdim : 2 ≤ Module.finrank ℝ E)
    (L : StarBody E) (ξ : sphere (0 : E) 1) :
    volume.real ((Subtype.val : (ℝ ∙ (ξ : E))ᗮ → E) ⁻¹' (L : Set E)) =
      ((Module.finrank ℝ E : ℝ) - 1)⁻¹ * Convex.funkTransform (fun θ : sphere (0 : E) 1 ↦
        Convex.radialFun (L : Set E) θ.val ^ (Module.finrank ℝ E - 1)) ξ := by
  have := nontrivial_orthogonal_sphere hdim ξ
  have hsec := isStarBody_preimage_orthogonal L ξ
  have hvol := Convex.measure_real_starConvex_eq_inv_finrank_mul_integral_radialFun_pow
    (μ := (volume : Measure (ℝ ∙ (ξ : E))ᗮ)) hsec.isCompact hsec.starConvex
  rw [finrank_orthogonal_sphere ξ, Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E),
    Nat.cast_one] at hvol
  rw [hvol, Convex.funkTransform_def]; congr 1

/-- The `(finrank ℝ E - 1)`-dimensional volume of
`(Subtype.val : (ℝ ∙ (ξ : E))ᗮ → E) ⁻¹' (L : Set E)` coincides with the
`(finrank ℝ E - 1)`-dimensional Euclidean Hausdorff measure of
`Convex.hyperplaneSection ξ.1 (L : Set E)`. -/
theorem volume_real_preimage_orthogonal_eq_hausdorff (L : StarBody E) (ξ : sphere (0 : E) 1) :
    volume.real ((Subtype.val : (ℝ ∙ (ξ : E))ᗮ → E) ⁻¹' (L : Set E)) =
      μHE[Module.finrank ℝ E - 1].real (PaperLib.Convex.hyperplaneSection ξ.val (L : Set E)) := by
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, finrank_orthogonal_sphere ξ,
    Measure.real, Measure.real, ← isometry_subtypeVal.euclideanHausdorffMeasure_image]
  congr 2; ext x; simp only [mem_image, mem_preimage, SetLike.mem_coe, Subtype.exists,
    exists_and_right, exists_eq_right, PaperLib.Convex.mem_hyperplaneSection_iff, exists_prop]
  exact and_comm

private lemma pos_lutwakSphereFun (hdim : 2 ≤ Module.finrank ℝ E) (L : StarBody E)
    (ξ : sphere (0 : E) 1) :
    0 < ((Module.finrank ℝ E : ℝ) - 1)⁻¹ * Convex.funkTransform (fun θ : sphere (0 : E) 1 ↦
      Convex.radialFun (L : Set E) θ.val ^ (Module.finrank ℝ E - 1)) ξ := by
  rw [← volume_real_preimage_orthogonal_eq hdim L ξ]
  have hsec := isStarBody_preimage_orthogonal L ξ
  obtain ⟨r, hr_pos, hr_sub⟩ := hsec.exists_closedBall_subset
  exact ENNReal.toReal_pos (lt_of_lt_of_le (measure_ball_pos volume 0 hr_pos)
    (measure_mono (ball_subset_closedBall.trans hr_sub))).ne' hsec.isCompact.measure_lt_top.ne

/-- **Lutwak's intersection body** $I L$ of a star body `L : StarBody E` in dimension `n ≥ 2`:
the origin-symmetric star body whose radial function at each unit vector `ξ` equals
$\mathrm{vol}_{n - 1}(L \cap \xi^\perp)$. -/
noncomputable def lutwakIntersectionBody (hdim : 2 ≤ Module.finrank ℝ E) (L : StarBody E) :
    StarBody E :=
  ⟨Convex.starSetOfSphereFun (fun ξ : sphere (0 : E) 1 ↦
      ((Module.finrank ℝ E : ℝ) - 1)⁻¹ * Convex.funkTransform (fun θ : sphere (0 : E) 1 ↦
        Convex.radialFun (L : Set E) θ.val ^ (Module.finrank ℝ E - 1)) ξ),
    Convex.isStarBody_starSetOfSphereFun (continuous_const.mul
      (continuous_funkTransform_general (L.isStarBody.continuous_radialFun.pow _)))
      (pos_lutwakSphereFun hdim L)⟩

/-- Carrier-level unfolding of `StarBody.lutwakIntersectionBody`. -/
theorem lutwakIntersectionBody_def (hdim : 2 ≤ Module.finrank ℝ E) (L : StarBody E) :
    (L.lutwakIntersectionBody hdim : Set E) = Convex.starSetOfSphereFun (fun ξ : sphere (0 : E) 1 ↦
      ((Module.finrank ℝ E : ℝ) - 1)⁻¹ * Convex.funkTransform (fun θ : sphere (0 : E) 1 ↦
        Convex.radialFun (L : Set E) θ.val ^ (Module.finrank ℝ E - 1)) ξ) := (rfl)

/-- The radial function of Lutwak's intersection body `L.lutwakIntersectionBody hdim` on the unit
sphere equals `((finrank ℝ E : ℝ) - 1)⁻¹ * Convex.funkTransform ... ξ`. -/
theorem radialFun_lutwakIntersectionBody_eq_inv_mul_funkTransform
    (hdim : 2 ≤ Module.finrank ℝ E) (L : StarBody E) (ξ : sphere (0 : E) 1) :
    Convex.radialFun (L.lutwakIntersectionBody hdim : Set E) ξ.val =
      ((Module.finrank ℝ E : ℝ) - 1)⁻¹ * Convex.funkTransform (fun θ : sphere (0 : E) 1 ↦
        Convex.radialFun (L : Set E) θ.val ^ (Module.finrank ℝ E - 1)) ξ := by
  rw [lutwakIntersectionBody_def,
    Convex.radialFun_starSetOfSphereFun (fun u ↦ (pos_lutwakSphereFun hdim L u).le) ξ]

/-- The radial function of Lutwak's intersection body `L.lutwakIntersectionBody hdim` at a unit
vector `ξ` equals the `(finrank ℝ E - 1)`-dimensional Euclidean volume of the central hyperplane
section `(Subtype.val : (ℝ ∙ (ξ : E))ᗮ → E) ⁻¹' (L : Set E)`. -/
@[simp, grind =] theorem radialFun_lutwakIntersectionBody_sphere
    (hdim : 2 ≤ Module.finrank ℝ E) (L : StarBody E) (ξ : sphere (0 : E) 1) :
    Convex.radialFun (L.lutwakIntersectionBody hdim : Set E) ξ.val =
      volume.real ((Subtype.val : (ℝ ∙ (ξ : E))ᗮ → E) ⁻¹' (L : Set E)) := by
  rw [radialFun_lutwakIntersectionBody_eq_inv_mul_funkTransform,
    volume_real_preimage_orthogonal_eq hdim L ξ]

/-- The radial function of Lutwak's intersection body `L.lutwakIntersectionBody hdim` at a unit
vector `ξ` equals the `(finrank ℝ E - 1)`-dimensional Euclidean Hausdorff measure of
`Convex.hyperplaneSection ξ.1 (L : Set E)`. -/
theorem radialFun_lutwakIntersectionBody_eq_hausdorff (hdim : 2 ≤ Module.finrank ℝ E)
    (L : StarBody E) (ξ : sphere (0 : E) 1) :
    Convex.radialFun (L.lutwakIntersectionBody hdim : Set E) ξ.val =
      μHE[Module.finrank ℝ E - 1].real (PaperLib.Convex.hyperplaneSection ξ.val (L : Set E)) := by
  rw [radialFun_lutwakIntersectionBody_sphere, volume_real_preimage_orthogonal_eq_hausdorff]

/-- Membership criterion for Lutwak's intersection body matching
$I L = \{0\} \cup \{x \ne 0 \mid \|x\| \le \mathrm{vol}_{n - 1}(L \cap x^\perp)\}$. -/
theorem mem_lutwakIntersectionBody_iff (hdim : 2 ≤ Module.finrank ℝ E) (L : StarBody E)
    {x : E} : x ∈ L.lutwakIntersectionBody hdim ↔ x = 0 ∨
      ‖x‖ ≤ μHE[Module.finrank ℝ E - 1].real
        (PaperLib.Convex.hyperplaneSection x (L : Set E)) := by
  by_cases hx : x = 0
  · subst hx; simp [(L.lutwakIntersectionBody hdim).zero_mem]
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let ξ : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, by rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']⟩
    have hsec : PaperLib.Convex.hyperplaneSection ξ.val (L : Set E) =
        PaperLib.Convex.hyperplaneSection x (L : Set E) := by
      ext y; simp only [PaperLib.Convex.mem_hyperplaneSection_iff,
        Submodule.mem_orthogonal_singleton_iff_inner_left, ξ, real_inner_smul_right,
        mul_eq_zero, inv_eq_zero, hnorm_pos.ne', false_or]
    rw [← SetLike.mem_coe, Convex.mem_iff_norm_le_radialFun
      (L.lutwakIntersectionBody hdim).isCompact (L.lutwakIntersectionBody hdim).starConvex hx]
    change ‖x‖ ≤ Convex.radialFun (L.lutwakIntersectionBody hdim : Set E) ξ.val ↔ _
    rw [radialFun_lutwakIntersectionBody_eq_hausdorff hdim L ξ, hsec]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hx⟩

/-- Every Lutwak intersection body `L.lutwakIntersectionBody hdim` is origin-symmetric. -/
theorem isOriginSymmetric_lutwakIntersectionBody (hdim : 2 ≤ Module.finrank ℝ E)
    (L : StarBody E) : (L.lutwakIntersectionBody hdim).IsOriginSymmetric := by
  rw [isOriginSymmetric_iff_radialFun_neg]; intro ξ
  have hneg : ((-ξ : sphere (0 : E) 1) : E) = -ξ.val := rfl
  rw [← hneg, radialFun_lutwakIntersectionBody_eq_inv_mul_funkTransform,
    radialFun_lutwakIntersectionBody_eq_inv_mul_funkTransform, Convex.funkTransform_neg_dir]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma pos_radialSymmetrizeFun (L : StarBody E) (θ : sphere (0 : E) 1) :
    0 < ((Convex.radialFun (L : Set E) θ.val ^ (Module.finrank ℝ E - 1) +
      Convex.radialFun (L : Set E) (-θ.val) ^ (Module.finrank ℝ E - 1)) / 2) ^
        ((Module.finrank ℝ E : ℝ) - 1)⁻¹ :=
  Real.rpow_pos_of_pos (div_pos (add_pos (pow_pos (L.isStarBody.radialFun_pos
    (ne_zero_of_sphere_one θ)) _) (pow_pos (L.isStarBody.radialFun_pos (neg_ne_zero.mpr
    (ne_zero_of_sphere_one θ))) _)) two_pos) _

/-- The radial $(n - 1)$-symmetrization of a star body `L : StarBody E`, with radial function
$\bigl((\rho_L(\theta)^{n - 1} + \rho_L(-\theta)^{n - 1}) / 2\bigr)^{1 / (n - 1)}$ on the unit
sphere. -/
noncomputable def radialSymmetrize (hdim : 2 ≤ Module.finrank ℝ E) (L : StarBody E) :
    StarBody E :=
  ⟨Convex.starSetOfSphereFun (fun θ : sphere (0 : E) 1 ↦ ((Convex.radialFun (L : Set E) θ.val ^
      (Module.finrank ℝ E - 1) + Convex.radialFun (L : Set E) (-θ.val) ^
      (Module.finrank ℝ E - 1)) / 2) ^ ((Module.finrank ℝ E : ℝ) - 1)⁻¹),
    Convex.isStarBody_starSetOfSphereFun (by
      have hn1_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 1 := by
        have : (2 : ℝ) ≤ Module.finrank ℝ E := Nat.ofNat_le_cast.mpr hdim; linarith
      exact ((((L.isStarBody.continuous_radialFun.pow _).add
        ((L.isStarBody.continuous_radialFun.comp continuous_neg).pow _)).div_const 2)).rpow_const
        (fun _ ↦ Or.inr (inv_nonneg.mpr hn1_pos.le))) (pos_radialSymmetrizeFun L)⟩

omit [MeasurableSpace E] [BorelSpace E] in
private lemma radialFun_radialSymmetrize_sphere (L : StarBody E) (hdim : 2 ≤ Module.finrank ℝ E)
    (θ : sphere (0 : E) 1) : Convex.radialFun (L.radialSymmetrize hdim : Set E) θ.val =
      ((Convex.radialFun (L : Set E) θ.val ^ (Module.finrank ℝ E - 1) +
        Convex.radialFun (L : Set E) (-θ.val) ^ (Module.finrank ℝ E - 1)) / 2) ^
          ((Module.finrank ℝ E : ℝ) - 1)⁻¹ :=
  Convex.radialFun_starSetOfSphereFun (fun u ↦ (pos_radialSymmetrizeFun L u).le) θ

omit [MeasurableSpace E] [BorelSpace E] in
/-- The radial $(n - 1)$-symmetrization `L.radialSymmetrize hdim` is origin-symmetric. -/
theorem isOriginSymmetric_radialSymmetrize (hdim : 2 ≤ Module.finrank ℝ E) (L : StarBody E) :
    (L.radialSymmetrize hdim).IsOriginSymmetric := by
  rw [isOriginSymmetric_iff_radialFun_neg]; intro θ
  have hneg : ((-θ : sphere (0 : E) 1) : E) = -θ.val := rfl
  rw [← hneg, radialFun_radialSymmetrize_sphere, radialFun_radialSymmetrize_sphere, hneg, neg_neg,
    add_comm]

/-- Lutwak's intersection body depends only on the radial $(n - 1)$-symmetrization:
$I(L_{\mathrm{sym}}) = I(L)$. -/
theorem lutwakIntersectionBody_symmetrize (hdim : 2 ≤ Module.finrank ℝ E) (L : StarBody E) :
    (L.radialSymmetrize hdim).lutwakIntersectionBody hdim = L.lutwakIntersectionBody hdim := by
  refine ext_radialFun fun ξ ↦ ?_
  rw [radialFun_lutwakIntersectionBody_eq_inv_mul_funkTransform,
    radialFun_lutwakIntersectionBody_eq_inv_mul_funkTransform]; congr 1
  have hn1_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := Nat.ofNat_le_cast.mpr hdim; linarith
  simp_rw [show ∀ θ : sphere (0 : E) 1, Convex.radialFun (L.radialSymmetrize hdim : Set E) θ.val ^
      (Module.finrank ℝ E - 1) = (1 / 2 : ℝ) * (Convex.radialFun (L : Set E) θ.val ^
      (Module.finrank ℝ E - 1) + Convex.radialFun (L : Set E) (-θ.val) ^
      (Module.finrank ℝ E - 1)) from fun θ ↦ by
    rw [radialFun_radialSymmetrize_sphere, ← Real.rpow_natCast _ (Module.finrank ℝ E - 1),
      ← Real.rpow_mul (div_nonneg (add_nonneg (pow_nonneg (Convex.radialFun_nonneg _ _) _)
        (pow_nonneg (Convex.radialFun_nonneg _ _) _)) two_pos.le),
      Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E), Nat.cast_one,
      inv_mul_cancel₀ hn1_pos.ne', Real.rpow_one]; ring]
  let f : sphere (0 : E) 1 → ℝ :=
    fun θ ↦ Convex.radialFun (L : Set E) θ.val ^ (Module.finrank ℝ E - 1)
  have hf : Continuous f := L.isStarBody.continuous_radialFun.pow _
  let fn : sphere (0 : E) 1 → ℝ := fun θ ↦ f (-θ)
  have hfn : Continuous fn := hf.comp continuous_neg
  rw [show (fun θ : sphere (0 : E) 1 ↦ 1 / 2 * (Convex.radialFun (L : Set E) θ.val ^
        (Module.finrank ℝ E - 1) + Convex.radialFun (L : Set E) (-θ.val) ^
        (Module.finrank ℝ E - 1))) = fun θ ↦ (1 / 2 : ℝ) * (f θ + fn θ) from rfl,
    Convex.funkTransform_const_mul, Convex.funkTransform_add hf hfn,
    show Convex.funkTransform fn ξ = Convex.funkTransform f ξ from
      Convex.funkTransform_comp_neg f ξ]; ring

/-- Orthogonal equivariance of Lutwak's intersection body: for every linear isometric equivalence
$g \colon E \simeq_{\mathrm{li}} E$, $I(g(L)) = g(I L)$. -/
theorem lutwakIntersectionBody_image_linearIsometryEquiv (hdim : 2 ≤ Module.finrank ℝ E)
    (L : StarBody E) (g : E ≃ₗᵢ[ℝ] E) :
    (⟨g '' (L : Set E), L.isStarBody.image_linearIsometryEquiv g⟩ :
        StarBody E).lutwakIntersectionBody hdim =
      ⟨g '' (L.lutwakIntersectionBody hdim : Set E),
        (L.lutwakIntersectionBody hdim).isStarBody.image_linearIsometryEquiv g⟩ := by
  let gL : StarBody E := ⟨g '' (L : Set E), L.isStarBody.image_linearIsometryEquiv g⟩
  let gIL : StarBody E := ⟨g '' (L.lutwakIntersectionBody hdim : Set E),
    (L.lutwakIntersectionBody hdim).isStarBody.image_linearIsometryEquiv g⟩
  refine ext_radialFun fun ξ ↦ ?_
  change Convex.radialFun (gL.lutwakIntersectionBody hdim : Set E) ξ.val =
    Convex.radialFun (gIL : Set E) ξ.val
  rw [show (gIL : Set E) = g '' (L.lutwakIntersectionBody hdim : Set E) from rfl,
    Convex.radialFun_image_linearIsometryEquiv,
    radialFun_lutwakIntersectionBody_eq_inv_mul_funkTransform,
    ← LinearIsometryEquiv.coe_unitSphereEquiv_apply g.symm ξ,
    radialFun_lutwakIntersectionBody_eq_inv_mul_funkTransform]; congr 1
  rw [show (fun θ : sphere (0 : E) 1 ↦ Convex.radialFun (gL : Set E) θ.val ^
      (Module.finrank ℝ E - 1)) = fun θ : sphere (0 : E) 1 ↦ Convex.radialFun (L : Set E)
      (g.symm.unitSphereEquiv θ).val ^ (Module.finrank ℝ E - 1) from funext fun θ ↦ by
    dsimp only [gL, coe_mk]; rw [Convex.radialFun_image_linearIsometryEquiv,
      LinearIsometryEquiv.coe_unitSphereEquiv_apply]]
  exact funkTransform_comp_linearIsometryEquiv_general g.symm
    (fun θ : sphere (0 : E) 1 ↦ Convex.radialFun (L : Set E) θ.val ^ (Module.finrank ℝ E - 1)) ξ

/-- Positive dilation homogeneity of Lutwak's intersection body: for $c > 0$,
$I(c L) = c^{n - 1} (I L)$. -/
theorem lutwakIntersectionBody_smul_pos (hdim : 2 ≤ Module.finrank ℝ E) (L : StarBody E)
    {c : ℝ} (hc : 0 < c) :
    (⟨c • (L : Set E), L.isStarBody.smul_pos hc⟩ : StarBody E).lutwakIntersectionBody hdim =
      ⟨(c ^ (Module.finrank ℝ E - 1)) • (L.lutwakIntersectionBody hdim : Set E),
        (L.lutwakIntersectionBody hdim).isStarBody.smul_pos (pow_pos hc _)⟩ := by
  let cL : StarBody E := ⟨c • (L : Set E), L.isStarBody.smul_pos hc⟩
  let dIL : StarBody E := ⟨(c ^ (Module.finrank ℝ E - 1)) • (L.lutwakIntersectionBody hdim : Set E),
    (L.lutwakIntersectionBody hdim).isStarBody.smul_pos (pow_pos hc _)⟩
  refine ext_radialFun fun ξ ↦ ?_
  change Convex.radialFun (cL.lutwakIntersectionBody hdim : Set E) ξ.val =
    Convex.radialFun (dIL : Set E) ξ.val
  rw [show (dIL : Set E) = (c ^ (Module.finrank ℝ E - 1)) • (L.lutwakIntersectionBody hdim : Set E)
      from rfl, Convex.radialFun_smul_set_pos _ (pow_pos hc _) ξ.val,
    radialFun_lutwakIntersectionBody_eq_inv_mul_funkTransform,
    radialFun_lutwakIntersectionBody_eq_inv_mul_funkTransform]
  simp_rw [show ∀ θ : sphere (0 : E) 1, Convex.radialFun (cL : Set E) θ.val =
      c * Convex.radialFun (L : Set E) θ.val from fun θ ↦ Convex.radialFun_smul_set_pos _ hc θ.val,
    mul_pow, Convex.funkTransform_const_mul]; ring

private lemma closedBall_one_volume_real_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) :=
    let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩; inferInstance
  rw [Measure.real]
  exact ENNReal.toReal_pos (lt_of_lt_of_le (measure_ball_pos volume 0 zero_lt_one)
    (measure_mono ball_subset_closedBall)).ne' (isCompact_closedBall _ 1).measure_lt_top.ne

private lemma volume_real_closedBall_orthogonal (hdim : 2 ≤ Module.finrank ℝ E)
    (ξ : sphere (0 : E) 1) {R : ℝ} (hR : 0 < R) :
    volume.real (Metric.closedBall (0 : (ℝ ∙ (ξ : E))ᗮ) R) = volume.real
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) 1) *
        R ^ (Module.finrank ℝ E - 1) := by
  have hntW := nontrivial_orthogonal_sphere hdim ξ
  have hdimW : Module.finrank ℝ (ℝ ∙ (ξ : E))ᗮ = Module.finrank ℝ E - 1 :=
    finrank_orthogonal_sphere ξ
  let eW : (ℝ ∙ (ξ : E))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)) :=
    ((stdOrthonormalBasis ℝ (ℝ ∙ (ξ : E))ᗮ).reindex (finCongr hdimW)).repr
  rw [show volume.real (Metric.closedBall (0 : (ℝ ∙ (ξ : E))ᗮ) R) =
      R ^ (Module.finrank ℝ E - 1) * volume.real (Metric.closedBall (0 : (ℝ ∙ (ξ : E))ᗮ) 1) by
      rw [Measure.real, Measure.real, InnerProductSpace.volume_closedBall,
        InnerProductSpace.volume_closedBall, hdimW, ENNReal.ofReal_one, one_pow, one_mul,
        ENNReal.toReal_mul, ← ENNReal.ofReal_pow hR.le, ENNReal.toReal_ofReal (pow_nonneg hR.le _)],
    show volume.real (Metric.closedBall (0 : (ℝ ∙ (ξ : E))ᗮ) 1) = volume.real
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) 1) by
      rw [Measure.real, Measure.real, ← eW.measurePreserving.measure_preimage
        measurableSet_closedBall.nullMeasurableSet]; congr 2; ext y; simp, mul_comm]

/-- Evaluation of Lutwak's intersection body on a closed Euclidean ball $\overline{B}(0, R)$
($R > 0$): $I(\overline{B}(0, R)) = \overline{B}(0, \kappa_{n - 1} R^{n - 1})$, where
$\kappa_{n - 1} = \mathrm{vol}_{n - 1}(\overline{B}_{\mathbb{R}^{n - 1}}(0, 1)) > 0$. -/
theorem lutwakIntersectionBody_closedBall (hdim : 2 ≤ Module.finrank ℝ E) {R : ℝ} (hR : 0 < R) :
    (StarBody.closedBall (E := E) R hR).lutwakIntersectionBody hdim =
      StarBody.closedBall (E := E) (volume.real (Metric.closedBall
        (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) 1) * R ^ (Module.finrank ℝ E - 1))
        (mul_pos (by
          rw [Measure.real]; exact ENNReal.toReal_pos (lt_of_lt_of_le
            (measure_ball_pos volume 0 zero_lt_one) (measure_mono ball_subset_closedBall)).ne'
            (isCompact_closedBall _ 1).measure_lt_top.ne) (pow_pos hR _)) := by
  have hκ_pos := closedBall_one_volume_real_pos (by omega : 1 ≤ Module.finrank ℝ E - 1)
  refine ext_radialFun fun ξ ↦ ?_
  rw [radialFun_lutwakIntersectionBody_sphere]; simp_rw [StarBody.coe_closedBall]
  rw [Convex.radialFun_closedBall (mul_pos hκ_pos (pow_pos hR _)).le
      (mem_sphere_zero_iff_norm.mp ξ.property),
    show (Subtype.val : (ℝ ∙ (ξ : E))ᗮ → E) ⁻¹' Metric.closedBall (0 : E) R =
      Metric.closedBall (0 : (ℝ ∙ (ξ : E))ᗮ) R by ext y; simp,
    volume_real_closedBall_orthogonal hdim ξ hR]

end LutwakIntersectionBody

end StarBody

/-! ### Section 3: Gardner–Zhang Intersection Bodies -/

namespace StarBody

section GardnerZhang

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An origin-symmetric star body $K \in \mathcal{S}_{\mathrm{sym}}(E)$ is a *Gardner–Zhang
intersection body* (or simply an *intersection body*) if it lies in the radial-metric closure of
Lutwak intersection bodies $\{I L \mid L \in \mathcal{S}_{\mathrm{sym}}(E)\}$. -/
def IsIntersectionBody (hdim : 2 ≤ Module.finrank ℝ E) (K : StarBody E) : Prop :=
  K.IsOriginSymmetric ∧ ∀ ε : ℝ, 0 < ε →
    ∃ L : StarBody E, L.IsOriginSymmetric ∧ K.radialDist (L.lutwakIntersectionBody hdim) < ε

/-- Definitional unfolding of `StarBody.IsIntersectionBody`. -/
theorem isIntersectionBody_def (hdim : 2 ≤ Module.finrank ℝ E) (K : StarBody E) :
    K.IsIntersectionBody hdim ↔ K.IsOriginSymmetric ∧ ∀ ε : ℝ, 0 < ε → ∃ L : StarBody E,
      L.IsOriginSymmetric ∧ K.radialDist (L.lutwakIntersectionBody hdim) < ε := Iff.rfl

/-- Characterization of `StarBody.IsIntersectionBody`. -/
@[simp, grind =] theorem isIntersectionBody_iff {hdim : 2 ≤ Module.finrank ℝ E} {K : StarBody E} :
    K.IsIntersectionBody hdim ↔ K.IsOriginSymmetric ∧ ∀ ε : ℝ, 0 < ε → ∃ L : StarBody E,
      L.IsOriginSymmetric ∧ K.radialDist (L.lutwakIntersectionBody hdim) < ε := Iff.rfl

/-- Every Gardner–Zhang intersection body is origin-symmetric. -/
theorem IsIntersectionBody.isOriginSymmetric {hdim : 2 ≤ Module.finrank ℝ E} {K : StarBody E}
    (hK : K.IsIntersectionBody hdim) : K.IsOriginSymmetric := hK.1

/-- Sequential characterization of `StarBody.IsIntersectionBody` via origin-symmetric star
bodies. -/
theorem isIntersectionBody_iff_exists_seq (hdim : 2 ≤ Module.finrank ℝ E) (K : StarBody E) :
    K.IsIntersectionBody hdim ↔ K.IsOriginSymmetric ∧ ∃ L : ℕ → StarBody E,
      (∀ j, (L j).IsOriginSymmetric) ∧
        Tendsto (fun j ↦ K.radialDist ((L j).lutwakIntersectionBody hdim)) atTop (𝓝 0) := by
  refine ⟨fun ⟨hK_sym, hK⟩ ↦ ?_, fun ⟨hK_sym, L, hL_sym, hlim⟩ ↦ ⟨hK_sym, fun ε hε ↦ ?_⟩⟩
  · choose L hL_sym hL_dist using fun j : ℕ ↦ hK (1 / ((j : ℝ) + 1)) (by positivity)
    refine ⟨hK_sym, L, hL_sym, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε; refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (radialDist_nonneg _ _)]
    exact (hL_dist n).trans ((one_div_le_one_div_of_le (by positivity) (by gcongr)).trans_lt hN)
  · obtain ⟨j, hj⟩ := Metric.tendsto_atTop.mp hlim ε hε
    exact ⟨L j, hL_sym j, by
      simpa [Real.dist_eq, abs_of_nonneg (radialDist_nonneg _ _)] using hj j le_rfl⟩

/-- Sequential characterization of `StarBody.IsIntersectionBody` via arbitrary star bodies
(using radial symmetrization $I L = I L_{\mathrm{sym}}$). -/
theorem isIntersectionBody_iff_exists_seq_starBody (hdim : 2 ≤ Module.finrank ℝ E)
    (K : StarBody E) : K.IsIntersectionBody hdim ↔ K.IsOriginSymmetric ∧ ∃ L : ℕ → StarBody E,
      Tendsto (fun j ↦ K.radialDist ((L j).lutwakIntersectionBody hdim)) atTop (𝓝 0) := by
  rw [isIntersectionBody_iff_exists_seq hdim K]
  exact and_congr_right fun _ ↦ ⟨fun ⟨L, _, hlim⟩ ↦ ⟨L, hlim⟩, fun ⟨L, hlim⟩ ↦
    ⟨fun j ↦ (L j).radialSymmetrize hdim, fun j ↦ isOriginSymmetric_radialSymmetrize hdim _,
      by simpa only [lutwakIntersectionBody_symmetrize] using hlim⟩⟩

/-- Every Lutwak intersection body `L.lutwakIntersectionBody hdim` is a Gardner–Zhang intersection
body. -/
theorem isIntersectionBody_lutwakIntersectionBody (hdim : 2 ≤ Module.finrank ℝ E)
    (L : StarBody E) : (L.lutwakIntersectionBody hdim).IsIntersectionBody hdim :=
  ⟨isOriginSymmetric_lutwakIntersectionBody hdim L, fun _ hε ↦
    ⟨L.radialSymmetrize hdim, isOriginSymmetric_radialSymmetrize hdim L,
      by rwa [lutwakIntersectionBody_symmetrize, radialDist_self]⟩⟩

/-- Closure of `StarBody.IsIntersectionBody` under radial-metric limits. -/
theorem IsIntersectionBody.of_tendsto_radialDist {hdim : 2 ≤ Module.finrank ℝ E} {ι : Type*}
    {l : Filter ι} [l.NeBot] {K : ι → StarBody E} {K₀ : StarBody E}
    (hK : ∀ᶠ i in l, (K i).IsIntersectionBody hdim)
    (hlim : Tendsto (fun i ↦ K₀.radialDist (K i)) l (𝓝 0)) : K₀.IsIntersectionBody hdim := by
  have hK₀_sym : K₀.IsOriginSymmetric := by
    rw [isOriginSymmetric_iff_radialFun_neg]; intro ξ
    refine sub_eq_zero.mp (abs_eq_zero.mp (tendsto_const_nhds_iff.mp <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hlim.const_mul (2 : ℝ)) (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_))
    filter_upwards [hK] with i hi
    have h1 := abs_radialFun_sub_le_radialDist K₀ (K i) (-ξ)
    have h2 := abs_radialFun_sub_le_radialDist K₀ (K i) ξ
    rw [show ((-ξ : sphere (0 : E) 1) : E) = -ξ.val from rfl,
      hi.isOriginSymmetric.radialFun_neg ξ.val] at h1
    calc |Convex.radialFun (K₀ : Set E) (-ξ.val) - Convex.radialFun (K₀ : Set E) ξ.val|
        = |(Convex.radialFun (K₀ : Set E) (-ξ.val) - Convex.radialFun (K i : Set E) ξ.val) -
            (Convex.radialFun (K₀ : Set E) ξ.val - Convex.radialFun (K i : Set E) ξ.val)| := by
                ring_nf
      _ ≤ |Convex.radialFun (K₀ : Set E) (-ξ.val) - Convex.radialFun (K i : Set E) ξ.val| +
            |Convex.radialFun (K₀ : Set E) ξ.val - Convex.radialFun (K i : Set E) ξ.val| :=
                abs_sub _ _
      _ ≤ 2 * K₀.radialDist (K i) := by linarith
  refine ⟨hK₀_sym, fun ε hε ↦ ?_⟩
  obtain ⟨j, hj_int, hj_dist⟩ := (hK.and (hlim.eventually (gt_mem_nhds (half_pos hε)))).exists
  obtain ⟨L, hL_sym, hL_dist⟩ := hj_int.2 (ε / 2) (half_pos hε)
  exact ⟨L, hL_sym, (radialDist_triangle K₀ (K j) _).trans_lt (by linarith [add_halves ε])⟩

/-- Every positive-radius closed Euclidean ball `StarBody.closedBall r hr` is a Gardner–Zhang
intersection body in dimension `n ≥ 2`. -/
theorem isIntersectionBody_closedBall (hdim : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r) :
    (StarBody.closedBall (E := E) r hr).IsIntersectionBody hdim := by
  let κ : ℝ :=
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) 1)
  have hκ_pos : 0 < κ := closedBall_one_volume_real_pos (by omega)
  let n1 : ℝ := (Module.finrank ℝ E : ℝ) - 1
  have hn1_pos : 0 < n1 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := Nat.ofNat_le_cast.mpr hdim; dsimp [n1]; linarith
  let R : ℝ := (r / κ) ^ n1⁻¹; have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hr hκ_pos) _
  rw [show StarBody.closedBall (E := E) r hr =
      (StarBody.closedBall (E := E) R hR_pos).lutwakIntersectionBody hdim by
    rw [lutwakIntersectionBody_closedBall hdim hR_pos]; apply SetLike.coe_injective
    rw [StarBody.coe_closedBall, StarBody.coe_closedBall]
    exact congrArg (Metric.closedBall 0) (show κ * R ^ (Module.finrank ℝ E - 1) = r by
      dsimp only [R]; rw [← Real.rpow_natCast _ (Module.finrank ℝ E - 1),
        ← Real.rpow_mul (div_pos hr hκ_pos).le, Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E),
        Nat.cast_one, show n1⁻¹ * ((Module.finrank ℝ E : ℝ) - 1) = 1 from
          inv_mul_cancel₀ hn1_pos.ne', Real.rpow_one, mul_div_cancel₀ _ hκ_pos.ne']).symm]
  exact isIntersectionBody_lutwakIntersectionBody hdim _

end GardnerZhang

end StarBody

namespace ConvexBody

section IntersectionBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A convex body `K : ConvexBody E` containing `0` in its interior is a *Gardner–Zhang
intersection body* if `K.toStarBody h0` is an intersection body. -/
def IsIntersectionBody (hdim : 2 ≤ Module.finrank ℝ E) (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) : Prop := (K.toStarBody h0).IsIntersectionBody hdim

/-- Definitional unfolding of `ConvexBody.IsIntersectionBody`. -/
theorem isIntersectionBody_def (hdim : 2 ≤ Module.finrank ℝ E) (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    K.IsIntersectionBody hdim h0 ↔ (K.toStarBody h0).IsIntersectionBody hdim := Iff.rfl

/-- Characterization of `ConvexBody.IsIntersectionBody`. -/
@[simp, grind =] theorem isIntersectionBody_iff {hdim : 2 ≤ Module.finrank ℝ E} {K : ConvexBody E}
    {h0 : (0 : E) ∈ interior (K : Set E)} :
    K.IsIntersectionBody hdim h0 ↔ (K.toStarBody h0).IsIntersectionBody hdim := Iff.rfl

/-- Every positive-radius origin-centered closed Euclidean ball `ConvexBody.closedBall 0 hr.le` is
a Gardner–Zhang intersection body in dimension `n ≥ 2`. -/
theorem isIntersectionBody_closedBall (hdim : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r) :
    (ConvexBody.closedBall (0 : E) _ hr.le).IsIntersectionBody hdim
      (zero_mem_interior_closedBall hr) := by
  rw [isIntersectionBody_iff, toStarBody_closedBall hr]
  exact StarBody.isIntersectionBody_closedBall hdim hr

/-- Non-tautology witness: in `EuclideanSpace ℝ (Fin 2)`, the shifted closed ball
$\overline{B}(e_0, 2)$ contains $0$ in its interior yet is not an intersection body (since it is
not origin-symmetric). -/
theorem not_isIntersectionBody_shiftedClosedBall :
    ¬ (ConvexBody.closedBall (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          _ (by norm_num : (0 : ℝ) ≤ 2)).IsIntersectionBody (by simp)
        (mem_interior_iff_mem_nhds.mpr <| by
          rw [coe_closedBall]; exact Metric.closedBall_mem_nhds_of_mem
            (by rw [Metric.mem_ball, dist_zero_left]; simp)) := by
  intro h; let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hneg := h.isOriginSymmetric.neg_mem (x := (3 : ℝ) • e₀) (by
    rw [← SetLike.mem_coe, coe_toStarBody, coe_closedBall, Metric.mem_closedBall, dist_eq_norm,
      show (3 : ℝ) • e₀ - e₀ = (2 : ℝ) • e₀ by module, norm_smul, he₀]; norm_num)
  rw [← SetLike.mem_coe, coe_toStarBody, coe_closedBall, Metric.mem_closedBall, dist_eq_norm,
    show -((3 : ℝ) • e₀) - e₀ = (-4 : ℝ) • e₀ by module, norm_smul, he₀] at hneg
  norm_num at hneg

end IntersectionBody

end ConvexBody

/-! ### Section 4: Koldobsky's Theorem for Polars of Zonoids -/

namespace ConvexBody

open ProbabilityTheory

section KoldobskyHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def cauchyPiMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi (fun _ : Fin N ↦ cauchyMeasure 0 1)

private instance instIsProbabilityMeasure_cauchyPiMeasure (N : ℕ) :
    IsProbabilityMeasure (cauchyPiMeasure N) := by dsimp [cauchyPiMeasure]; infer_instance

private lemma measurePreserving_neg_cauchyMeasure :
    MeasurePreserving (-· : ℝ → ℝ) (cauchyMeasure 0 1) (cauchyMeasure 0 1) where
  measurable := measurable_neg
  map_eq := by
    rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]; ext s hs
    rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
      withDensity_apply _ hs, ← (Measure.measurePreserving_neg
        (volume : Measure ℝ)).setLIntegral_comp_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
        _ s]
    exact setLIntegral_congr_fun (measurable_neg hs) fun x _ ↦ by
      simp [cauchyPDF_def, cauchyPDFReal_def]

private lemma integrable_exp_cauchyPi {N : ℕ} (v : Fin N → E) (ε : ℝ) (y : E) :
    Integrable (fun s : Fin N → ℝ ↦ Real.exp (-‖y - ∑ j, s j • v j‖ ^ 2 / (2 * ε ^ 2)))
      (cauchyPiMeasure N) :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous fun s : Fin N → ℝ ↦
      Real.exp (-‖y - ∑ j, s j • v j‖ ^ 2 / (2 * ε ^ 2))).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

private noncomputable def smoothedCauchyGaussian {N : ℕ} (v : Fin N → E)
    (ε : ℝ) (y : E) : ℝ :=
  (2 * Real.pi * ε ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    ∫ s : Fin N → ℝ, Real.exp (-‖y - ∑ j, s j • v j‖ ^ 2 / (2 * ε ^ 2)) ∂(cauchyPiMeasure N)

private lemma smoothedCauchyGaussian_pos {N : ℕ} (v : Fin N → E) {ε : ℝ}
    (hε : 0 < ε) (y : E) : 0 < smoothedCauchyGaussian v ε y := by
  refine mul_pos (by positivity) ?_
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_cauchyPi v ε y), show Function.support (fun s : Fin N → ℝ ↦
      Real.exp (-‖y - ∑ j, s j • v j‖ ^ 2 / (2 * ε ^ 2))) = univ from by
      ext s; simp [(Real.exp_pos _).ne'], measure_univ]
  exact zero_lt_one

private lemma smoothedCauchyGaussian_le {N : ℕ} (v : Fin N → E) (ε : ℝ)
    (y : E) :
    smoothedCauchyGaussian v ε y ≤ (2 * Real.pi * ε ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
  mul_le_of_le_one_right (by positivity) <|
    (integral_mono (integrable_exp_cauchyPi v ε y) (integrable_const 1) fun _ ↦
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))).trans_eq (by simp)

private lemma smoothedCauchyGaussian_neg {N : ℕ} (v : Fin N → E) (ε : ℝ)
    (y : E) : smoothedCauchyGaussian v ε (-y) = smoothedCauchyGaussian v ε y := by
  dsimp [smoothedCauchyGaussian]; congr 1
  have hmp : MeasurePreserving (fun s : Fin N → ℝ ↦ -s) (cauchyPiMeasure N) (cauchyPiMeasure N) :=
    MeasureTheory.measurePreserving_pi _ _ (fun _ ↦ measurePreserving_neg_cauchyMeasure)
  rw [← hmp.integral_comp (Homeomorph.neg (Fin N → ℝ)).measurableEmbedding
    (fun s : Fin N → ℝ ↦ Real.exp (-‖-y - ∑ j, s j • v j‖ ^ 2 / (2 * ε ^ 2)))]
  exact integral_congr_ae (ae_of_all _ fun s ↦ by
    dsimp only; rw [show -y - ∑ j, (-s) j • v j = -(y - ∑ j, s j • v j) by
      simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add]; module, norm_neg])

private lemma continuous_smoothedCauchyGaussian {N : ℕ} (v : Fin N → E)
    (ε : ℝ) : Continuous (smoothedCauchyGaussian v ε) :=
  continuous_const.mul (continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun y ↦ (by fun_prop : Continuous fun s : Fin N → ℝ ↦
      Real.exp (-‖y - ∑ j, s j • v j‖ ^ 2 / (2 * ε ^ 2))).aestronglyMeasurable)
    (fun _ ↦ ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    (integrable_const 1) (ae_of_all _ fun _ ↦ by fun_prop))

private noncomputable def dampedCauchyGaussian {N : ℕ} (v : Fin N → E)
    (ε δ : ℝ) (y : E) : ℝ := Real.exp (-δ * ‖y‖ ^ 2) * smoothedCauchyGaussian v ε y

private noncomputable def dampedSectionFun {N : ℕ} (v : Fin N → E)
    (ε δ : ℝ) (θ : sphere (0 : E) 1) : ℝ :=
  Real.pi * ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 2) *
    dampedCauchyGaussian v ε δ (r • (θ : E))

private lemma norm_dampedSectionIntegrand_le {N : ℕ} (v : Fin N → E)
    {ε : ℝ} (hε : 0 < ε) (δ : ℝ) (θ : sphere (0 : E) 1) {r : ℝ} (hr : 0 < r) :
    ‖r ^ (Module.finrank ℝ E - 2) * dampedCauchyGaussian v ε δ (r • (θ : E))‖ ≤
      (2 * Real.pi * ε ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (r ^ ((Module.finrank ℝ E - 2 : ℕ) : ℝ) * Real.exp (-δ * r ^ 2)) := by
  dsimp only [dampedCauchyGaussian, Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg hr.le _)
    (mul_pos (Real.exp_pos _) (smoothedCauchyGaussian_pos v hε _)).le), Real.rpow_natCast]
  have hnorm : ‖r • (θ : E)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp θ.property, mul_one]
  calc r ^ (Module.finrank ℝ E - 2) *
          (Real.exp (-δ * ‖r • (θ : E)‖ ^ 2) * smoothedCauchyGaussian v ε (r • (θ : E)))
      = r ^ (Module.finrank ℝ E - 2) *
          (smoothedCauchyGaussian v ε (r • (θ : E)) * Real.exp (-δ * r ^ 2)) := by rw [hnorm]; ring
    _ ≤ r ^ (Module.finrank ℝ E - 2) *
          ((2 * Real.pi * ε ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-δ * r ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (smoothedCauchyGaussian_le v ε _) (Real.exp_pos _).le) (pow_nonneg hr.le _)
    _ = _ := by ring

private lemma dampedSectionFun_pos {N : ℕ} (v : Fin N → E) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (θ : sphere (0 : E) 1) : 0 < dampedSectionFun v ε δ θ := by
  refine mul_pos Real.pi_pos ?_
  have hgt : (-1 : ℝ) < ((Module.finrank ℝ E - 2 : ℕ) : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E - 2)]
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 2) *
      dampedCauchyGaussian v ε δ (r • (θ : E))) (Ioi (0 : ℝ)) :=
    ((integrableOn_rpow_mul_exp_neg_mul_sq hδ hgt).const_mul _).mono'
      (((continuous_id.pow _).mul (((Real.continuous_exp.comp (continuous_const.mul
        (continuous_norm.pow 2))).mul (continuous_smoothedCauchyGaussian v ε)).comp
        (continuous_id.smul continuous_const))).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hr ↦
        norm_dampedSectionIntegrand_le v hε δ θ hr)
  rw [setIntegral_pos_iff_support_of_nonneg_ae (f := fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 2) *
      dampedCauchyGaussian v ε δ (r • (θ : E))) (ae_restrict_of_forall_mem measurableSet_Ioi fun r
      (hr : 0 < r) ↦ mul_nonneg (pow_nonneg hr.le _) (by dsimp [dampedCauchyGaussian]; exact
        (mul_pos (Real.exp_pos _) (smoothedCauchyGaussian_pos v hε _)).le)) hint]
  exact (by simp : 0 < volume (Ioi (0 : ℝ))).trans_le (measure_mono fun r (hr : 0 < r) ↦
    ⟨(mul_pos (pow_pos hr _) (mul_pos (Real.exp_pos _)
      (smoothedCauchyGaussian_pos v hε _))).ne', hr⟩)

private lemma norm_sub_sq_orthogonal_add_inner_sq (ξ : sphere (0 : E) 1) (z : (ℝ ∙ (ξ : E))ᗮ)
    (w : E) : ‖(z : E) - w‖ ^ 2 = ‖z - ⟨(ℝ ∙ (ξ : E))ᗮ.starProjection w,
      Submodule.starProjection_apply_mem (ℝ ∙ (ξ : E))ᗮ w⟩‖ ^ 2 + ⟪w, (ξ : E)⟫_ℝ ^ 2 := by
  let p : (ℝ ∙ (ξ : E))ᗮ := ⟨(ℝ ∙ (ξ : E))ᗮ.starProjection w,
    Submodule.starProjection_apply_mem (ℝ ∙ (ξ : E))ᗮ w⟩
  have horth := (ℝ ∙ (ξ : E))ᗮ.sub_starProjection_mem_orthogonal w
  rw [Submodule.orthogonal_orthogonal] at horth
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp horth
  have hξ_norm : ‖(ξ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.property
  have hp_inner : ⟪(p : E), (ξ : E)⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp p.property
  have ht_eq : t = ⟪w, (ξ : E)⟫_ℝ := by
    have hi := congrArg (fun x : E ↦ ⟪x, (ξ : E)⟫_ℝ) ht
    rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, hξ_norm, one_pow, mul_one,
      inner_sub_left, hp_inner, sub_zero] at hi
  rw [show (z : E) - w = ((z : E) - (p : E)) - ⟪w, (ξ : E)⟫_ℝ • (ξ : E) by
      rw [← ht_eq, ht]; abel, @norm_sub_sq_real,
    show ⟪(z : E) - (p : E), ⟪w, (ξ : E)⟫_ℝ • (ξ : E)⟫_ℝ = 0 by
      rw [real_inner_smul_right, ← Submodule.coe_sub,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (z - p).property, mul_zero],
    mul_zero, sub_zero, norm_smul, Real.norm_eq_abs, hξ_norm, mul_one, sq_abs]; rfl

private noncomputable def phiFun {N : ℕ} (v : Fin N → E) (ε : ℝ) (ξ : sphere (0 : E) 1) : ℝ :=
  ∫ τ in Ioi (0 : ℝ),
    Real.exp (-(ε ^ 2 / 2) * τ ^ 2 - τ * (symmZonotope Finset.univ v).innerSupportFun ξ.val)

private lemma integral_cauchyPi_gaussian_eq_phiFun {N : ℕ} (v : Fin N → E) {ε : ℝ} (hε : 0 < ε)
    (ξ : sphere (0 : E) 1) :
    Real.pi * (Real.sqrt (2 * Real.pi) * ε)⁻¹ *
      ∫ s : Fin N → ℝ, Real.exp (-⟪∑ j, s j • v j, (ξ : E)⟫_ℝ ^ 2 / (2 * ε ^ 2))
        ∂(cauchyPiMeasure N) = phiFun v ε ξ := by
  let ν := cauchyPiMeasure N
  have hf_re : ∀ a : ℝ,
      Real.pi * (Real.sqrt (2 * Real.pi) * ε)⁻¹ * Real.exp (-a ^ 2 / (2 * ε ^ 2)) =
        (1 / 2 : ℝ) * (∫ τ : ℝ, Complex.exp (Complex.I * (a : ℂ) * τ) *
          Complex.exp (-((ε ^ 2 / 2 : ℝ) : ℂ) * (τ : ℂ) ^ 2)).re := fun a ↦ by
    have hfg := fourierIntegral_gaussian
      (show 0 < ((ε ^ 2 / 2 : ℝ) : ℂ).re by rw [Complex.ofReal_re]; positivity) (a : ℂ)
    have hrhs : (Real.pi / ((ε ^ 2 / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(a : ℂ) ^ 2 / (4 * ((ε ^ 2 / 2 : ℝ) : ℂ))) =
        ((Real.sqrt (2 * Real.pi) / ε * Real.exp (-a ^ 2 / (2 * ε ^ 2)) : ℝ) : ℂ) := by
      rw [show (Real.pi / ((ε ^ 2 / 2 : ℝ) : ℂ)) = ((2 * Real.pi / ε ^ 2 : ℝ) : ℂ) by
          push_cast; field_simp, show -(a : ℂ) ^ 2 / (4 * ((ε ^ 2 / 2 : ℝ) : ℂ)) =
          ((-a ^ 2 / (2 * ε ^ 2) : ℝ) : ℂ) by push_cast; field_simp; ring,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_exp, ← Complex.ofReal_mul]
      congr 1; rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_sq hε.le]
    rw [hfg, hrhs, Complex.ofReal_re, show Real.pi * (Real.sqrt (2 * Real.pi) * ε)⁻¹ =
      (1 / 2 : ℝ) * (Real.sqrt (2 * Real.pi) / ε) by
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)
      field_simp [hε.ne', Real.pi_ne_zero]; rw [mul_comm Real.pi 2, hsq], mul_assoc]
  rw [← integral_const_mul]; simp_rw [hf_re, integral_const_mul]
  let G : (Fin N → ℝ) → ℝ → ℂ := fun s τ ↦ Complex.exp (Complex.I *
    (⟪∑ j, s j • v j, (ξ : E)⟫_ℝ : ℂ) * τ) * Complex.exp (-((ε ^ 2 / 2 : ℝ) : ℂ) * (τ : ℂ) ^ 2)
  have hG_int : Integrable (Function.uncurry G) (ν.prod volume) :=
    ((integrable_exp_neg_mul_sq (b := ε ^ 2 / 2) (by positivity)).comp_snd ν).mono'
      (by fun_prop : Continuous (Function.uncurry G)).aestronglyMeasurable
      (ae_of_all _ fun ⟨s, τ⟩ ↦ by
        dsimp [Function.uncurry, G]
        rw [norm_mul, show Complex.I * (⟪∑ j, s j • v j, (ξ : E)⟫_ℝ : ℂ) * (τ : ℂ) =
            ((⟪∑ j, s j • v j, (ξ : E)⟫_ℝ * τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, show -((ε ^ 2 / 2 : ℝ) : ℂ) * (τ : ℂ) ^ 2 =
            ((-(ε ^ 2 / 2) * τ ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp, Complex.ofReal_re])
  rw [show ∫ s : Fin N → ℝ, (∫ τ : ℝ, G s τ).re ∂ν =
      (∫ s : Fin N → ℝ, (∫ τ : ℝ, G s τ) ∂ν).re by
    simpa [Function.uncurry, RCLike.re_to_complex] using integral_re hG_int.integral_prod_left,
    integral_integral_swap hG_int]
  simp_rw [show ∀ τ : ℝ, ∫ s : Fin N → ℝ, G s τ ∂ν = Complex.exp (-((ε ^ 2 / 2 : ℝ) : ℂ) *
      (τ : ℂ) ^ 2) * (Real.exp (-|τ| * (symmZonotope Finset.univ v).innerSupportFun ξ.val) : ℂ) from
    fun τ ↦ by
      rw [show (fun s : Fin N → ℝ ↦ G s τ) = fun s : Fin N → ℝ ↦ Complex.exp
          (-((ε ^ 2 / 2 : ℝ) : ℂ) * (τ : ℂ) ^ 2) * ∏ j : Fin N, Complex.exp
          (((τ * ⟪v j, (ξ : E)⟫_ℝ : ℝ) : ℂ) * (s j : ℂ) * Complex.I) from funext fun s ↦ by
          dsimp [G]; rw [mul_comm _ (Complex.exp (-((ε ^ 2 / 2 : ℝ) : ℂ) * (τ : ℂ) ^ 2))]
          congr 1; rw [← Complex.exp_sum, sum_inner]; congr 1
          simp_rw [real_inner_smul_left, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
            Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
        integral_const_mul, show ν = Measure.pi (fun _ : Fin N ↦ cauchyMeasure 0 1) from rfl,
        MeasureTheory.integral_fintype_prod_eq_prod (𝕜 := ℂ) (f := fun j (r : ℝ) ↦
          Complex.exp (((τ * ⟪v j, (ξ : E)⟫_ℝ : ℝ) : ℂ) * (r : ℂ) * Complex.I))]
      congr 1; simp_rw [← charFun_apply_real, TauCeti.Probability.charFun_cauchyMeasure,
        Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one, Complex.ofReal_one,
        one_mul]; rw [← Complex.exp_sum, innerSupportFun_symmZonotope, Complex.ofReal_exp]
      congr 1; simp [abs_mul, Finset.mul_sum, Finset.sum_neg_distrib]]
  let φ : ℝ → ℝ := fun τ ↦ Real.exp (-(ε ^ 2 / 2) * τ ^ 2 -
    |τ| * (symmZonotope Finset.univ v).innerSupportFun ξ.val)
  have hφ_int : Integrable φ := (integrable_exp_neg_mul_sq (b := ε ^ 2 / 2) (by positivity)).mono'
    (by fun_prop) (ae_of_all _ fun τ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      linarith [mul_nonneg (abs_nonneg τ)
        ((isZonoid_symmZonotope Finset.univ v).innerSupportFun_nonneg ξ.val)])
  rw [show (fun τ : ℝ ↦ Complex.exp (-((ε ^ 2 / 2 : ℝ) : ℂ) * (τ : ℂ) ^ 2) *
        (Real.exp (-|τ| * (symmZonotope Finset.univ v).innerSupportFun ξ.val) : ℂ)) =
      fun τ : ℝ ↦ (φ τ : ℂ) from funext fun τ ↦ by
      rw [show -((ε ^ 2 / 2 : ℝ) : ℂ) * (τ : ℂ) ^ 2 = ((-(ε ^ 2 / 2) * τ ^ 2 : ℝ) : ℂ) by
          push_cast; ring, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
      dsimp only [φ]; congr 2; ring,
    show (∫ τ : ℝ, (φ τ : ℂ)).re = ∫ τ : ℝ, φ τ from by
      simpa using (Complex.reCLM.integral_comp_comm hφ_int.ofReal).symm]
  have hsplit := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hφ_int
  have hneg : ∫ τ in Iic (0 : ℝ), φ τ = ∫ τ in Ioi (0 : ℝ), φ τ := by
    rw [show (0 : ℝ) = -0 from neg_zero.symm, (integral_comp_neg_Ioi (0 : ℝ) φ).symm, neg_zero]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by simp [φ]
  rw [compl_Ioi, hneg, ← two_mul] at hsplit
  rw [← hsplit, show (1 / 2 : ℝ) * (2 * ∫ τ in Ioi (0 : ℝ), φ τ) = ∫ τ in Ioi (0 : ℝ), φ τ by ring]
  exact setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ by simp [φ, abs_of_pos hτ]

private lemma abs_inv_innerSupportFun_sub_phiFun_le {N : ℕ} (v : Fin N → E) {ε r₁ : ℝ}
    (hr₁ : 0 < r₁)
    (hr₁_le : ∀ ξ : sphere (0 : E) 1, r₁ ≤ (symmZonotope Finset.univ v).innerSupportFun ξ.val)
    (ξ : sphere (0 : E) 1) :
    |((symmZonotope Finset.univ v).innerSupportFun ξ.val)⁻¹ - phiFun v ε ξ| ≤ ε ^ 2 / r₁ ^ 3 := by
  let P := symmZonotope Finset.univ v
  have hinv_eq : (P.innerSupportFun ξ.val)⁻¹ =
      ∫ τ in Ioi (0 : ℝ), Real.exp (-P.innerSupportFun ξ.val * τ) := by
    rw [integral_exp_mul_Ioi (a := -P.innerSupportFun ξ.val) (by linarith [hr₁_le ξ]) 0]
    simp [div_eq_mul_inv]
  have hint1 : IntegrableOn (fun τ : ℝ ↦ Real.exp (-P.innerSupportFun ξ.val * τ)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith [hr₁_le ξ]) 0
  have hint2 : IntegrableOn (fun τ : ℝ ↦
      Real.exp (-(ε ^ 2 / 2) * τ ^ 2 - τ * P.innerSupportFun ξ.val)) (Ioi 0) :=
    hint1.mono' (by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (-(ε ^ 2 / 2) * τ ^ 2 -
      τ * P.innerSupportFun ξ.val)).aestronglyMeasurable.restrict (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      nlinarith [sq_nonneg ε, sq_nonneg τ])
  have hle : phiFun v ε ξ ≤ (P.innerSupportFun ξ.val)⁻¹ := by
    rw [phiFun, hinv_eq]; exact setIntegral_mono_on hint2 hint1 measurableSet_Ioi fun τ _ ↦
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ε, sq_nonneg τ])
  rw [abs_of_nonneg (sub_nonneg.mpr hle), hinv_eq, phiFun, ← integral_sub hint1 hint2]
  refine (setIntegral_mono_on (hint1.sub hint2) ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 2
    hr₁).const_mul (ε ^ 2 / 2)) measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_).trans_eq (by
    rw [integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi 2 hr₁]
    norm_num [Nat.factorial]; ring)
  change Real.exp (-P.innerSupportFun ξ.val * τ) -
      Real.exp (-(ε ^ 2 / 2) * τ ^ 2 - τ * P.innerSupportFun ξ.val) ≤ _
  rw [show -(ε ^ 2 / 2) * τ ^ 2 - τ * P.innerSupportFun ξ.val =
      -P.innerSupportFun ξ.val * τ + -((ε ^ 2 / 2) * τ ^ 2) by ring, Real.exp_add,
    show Real.exp (-P.innerSupportFun ξ.val * τ) - Real.exp (-P.innerSupportFun ξ.val * τ) *
      Real.exp (-((ε ^ 2 / 2) * τ ^ 2)) = Real.exp (-P.innerSupportFun ξ.val * τ) *
      (1 - Real.exp (-((ε ^ 2 / 2) * τ ^ 2))) by ring]
  calc Real.exp (-P.innerSupportFun ξ.val * τ) * (1 - Real.exp (-((ε ^ 2 / 2) * τ ^ 2)))
      ≤ Real.exp (-(r₁ * τ)) * ((ε ^ 2 / 2) * τ ^ 2) := mul_le_mul
        (Real.exp_le_exp.mpr (by nlinarith [hr₁_le ξ]))
        (by linarith [Real.add_one_le_exp (-((ε ^ 2 / 2) * τ ^ 2))])
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
        (Real.exp_pos _).le
    _ = (ε ^ 2 / 2) * (τ ^ 2 * Real.exp (-(r₁ * τ))) := by ring

end KoldobskyHelpers

section KoldobskyTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_dampedCauchyGaussian_orthogonal {N : ℕ} (v : Fin N → E) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (ξ : sphere (0 : E) 1) :
    Integrable (fun z : (ℝ ∙ (ξ : E))ᗮ ↦ dampedCauchyGaussian v ε δ z.val) := by
  have hexp : Integrable (fun z : (ℝ ∙ (ξ : E))ᗮ ↦ Real.exp (-δ * ‖(z : E)‖ ^ 2)) :=
    ((GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := (ℝ ∙ (ξ : E))ᗮ) (b := (δ : ℂ))
      (by simpa using hδ) 0 0).re).congr (ae_of_all _ fun z ↦ by
      dsimp only [RCLike.re_to_complex]; rw [zero_mul, add_zero, show -(δ : ℂ) * (‖z‖ : ℂ) ^ 2 =
        ((-(δ * ‖(z : E)‖ ^ 2) : ℝ) : ℂ) by push_cast; simp [Submodule.norm_coe],
        Complex.exp_ofReal_re, neg_mul])
  refine (hexp.const_mul ((2 * Real.pi * ε ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2))).mono'
    (((Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).mul
      (continuous_smoothedCauchyGaussian v ε)).comp continuous_subtypeVal).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      dsimp only [dampedCauchyGaussian, Real.norm_eq_abs]; rw [abs_of_nonneg
        (mul_pos (Real.exp_pos _) (smoothedCauchyGaussian_pos v hε z.val)).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (smoothedCauchyGaussian_le v ε z.val) (Real.exp_pos _).le)

private noncomputable def dampedStarBody (hdim : 2 ≤ Module.finrank ℝ E) {N : ℕ} (v : Fin N → E)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : StarBody E :=
  let n1 : ℝ := (Module.finrank ℝ E : ℝ) - 1
  have hn1_pos : 0 < n1 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := Nat.ofNat_le_cast.mpr hdim; dsimp [n1]; linarith
  have hgt : (-1 : ℝ) < ((Module.finrank ℝ E - 2 : ℕ) : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E - 2)]
  have hcont_dc : Continuous (dampedCauchyGaussian v ε δ) := (Real.continuous_exp.comp
    (continuous_const.mul (continuous_norm.pow 2))).mul (continuous_smoothedCauchyGaussian v ε)
  have hcont_sec : Continuous (dampedSectionFun v ε δ) := continuous_const.mul
    (continuous_of_dominated (bound := fun r ↦ (2 * Real.pi * ε ^ 2) ^
      (-(Module.finrank ℝ E : ℝ) / 2) * (r ^ ((Module.finrank ℝ E - 2 : ℕ) : ℝ) *
      Real.exp (-δ * r ^ 2))) (fun _ ↦ ((continuous_id.pow _).mul (hcont_dc.comp
      (continuous_id.smul continuous_const))).aestronglyMeasurable.restrict)
      (fun θ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
        norm_dampedSectionIntegrand_le v hε δ θ hr) ((integrableOn_rpow_mul_exp_neg_mul_sq hδ
        hgt).const_mul _) (ae_restrict_of_ae (ae_of_all _ fun r ↦ continuous_const.mul
        (hcont_dc.comp (continuous_const.smul continuous_subtypeVal)))))
  ⟨Convex.starSetOfSphereFun (fun θ ↦ (n1 * dampedSectionFun v ε δ θ) ^ n1⁻¹),
    Convex.isStarBody_starSetOfSphereFun ((continuous_const.mul hcont_sec).rpow_const
      (fun _ ↦ Or.inr (inv_nonneg.mpr hn1_pos.le)))
      (fun θ ↦ Real.rpow_pos_of_pos (mul_pos hn1_pos (dampedSectionFun_pos v hε hδ θ)) _)⟩

omit [MeasurableSpace E] [BorelSpace E] in
private lemma isOriginSymmetric_dampedStarBody (hdim : 2 ≤ Module.finrank ℝ E) {N : ℕ}
    (v : Fin N → E) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (dampedStarBody hdim v hε hδ).IsOriginSymmetric := by
  rw [StarBody.isOriginSymmetric_iff_radialFun_neg]; intro θ
  have hn1_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := Nat.ofNat_le_cast.mpr hdim; linarith
  have hneg : ((-θ : sphere (0 : E) 1) : E) = -θ.val := rfl
  have hpos : ∀ u : sphere (0 : E) 1, 0 ≤ (((Module.finrank ℝ E : ℝ) - 1) *
      dampedSectionFun v ε δ u) ^ ((Module.finrank ℝ E : ℝ) - 1)⁻¹ :=
    fun u ↦ (Real.rpow_pos_of_pos (mul_pos hn1_pos (dampedSectionFun_pos v hε hδ u)) _).le
  have hsec_neg : dampedSectionFun v ε δ (-θ) = dampedSectionFun v ε δ θ := by
    dsimp [dampedSectionFun]; congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    change r ^ (Module.finrank ℝ E - 2) *
      dampedCauchyGaussian v ε δ (r • ((-θ : sphere (0 : E) 1) : E)) = _
    simp [hneg, dampedCauchyGaussian, norm_neg, smoothedCauchyGaussian_neg]
  rw [← hneg]; change Convex.radialFun (Convex.starSetOfSphereFun _) (-θ).val =
    Convex.radialFun (Convex.starSetOfSphereFun _) θ.val
  rw [Convex.radialFun_starSetOfSphereFun hpos (-θ),
    Convex.radialFun_starSetOfSphereFun hpos θ, hsec_neg]

private lemma radialFun_lutwakIntersectionBody_dampedStarBody (hdim : 2 ≤ Module.finrank ℝ E)
    {N : ℕ} (v : Fin N → E) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ξ : sphere (0 : E) 1) :
    Convex.radialFun ((dampedStarBody hdim v hε hδ).lutwakIntersectionBody hdim : Set E) ξ.val =
      Real.pi * ∫ z : (ℝ ∙ (ξ : E))ᗮ, dampedCauchyGaussian v ε δ z.val := by
  have hnt : Nontrivial (ℝ ∙ (ξ : E))ᗮ := by
    apply Module.nontrivial_of_finrank_pos (R := ℝ)
    have hW := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (ξ : E))
    rw [finrank_span_singleton (StarBody.ne_zero_of_sphere_one ξ)] at hW; omega
  have hn1_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := Nat.ofNat_le_cast.mpr hdim; linarith
  have hpos : ∀ u : sphere (0 : E) 1, 0 ≤ (((Module.finrank ℝ E : ℝ) - 1) *
      dampedSectionFun v ε δ u) ^ ((Module.finrank ℝ E : ℝ) - 1)⁻¹ :=
    fun u ↦ (Real.rpow_pos_of_pos (mul_pos hn1_pos (dampedSectionFun_pos v hε hδ u)) _).le
  have hpow : ∀ θ : sphere (0 : E) 1, Convex.radialFun (dampedStarBody hdim v hε hδ : Set E) θ.val ^
      (Module.finrank ℝ E - 1) = ((Module.finrank ℝ E : ℝ) - 1) * dampedSectionFun v ε δ θ := by
    intro θ
    change Convex.radialFun (Convex.starSetOfSphereFun _) θ.val ^ (Module.finrank ℝ E - 1) = _
    rw [Convex.radialFun_starSetOfSphereFun hpos θ, ← Real.rpow_natCast _ (Module.finrank ℝ E - 1),
      ← Real.rpow_mul (mul_pos hn1_pos (dampedSectionFun_pos v hε hδ θ)).le,
      Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E), Nat.cast_one,
      inv_mul_cancel₀ hn1_pos.ne', Real.rpow_one]
  rw [StarBody.radialFun_lutwakIntersectionBody_eq_inv_mul_funkTransform, Convex.funkTransform_def]
  simp_rw [hpow, integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hn1_pos.ne', one_mul]
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi (μ := (volume : Measure (ℝ ∙ (ξ : E))ᗮ))
    (fun z : (ℝ ∙ (ξ : E))ᗮ ↦ dampedCauchyGaussian v ε δ z.val)
    (integrable_dampedCauchyGaussian_orthogonal v hε hδ ξ),
    mul_comm Real.pi _, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  have hdimW : Module.finrank ℝ (ℝ ∙ (ξ : E))ᗮ - 1 = Module.finrank ℝ E - 2 := by
    have hW := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (ξ : E))
    rw [finrank_span_singleton (StarBody.ne_zero_of_sphere_one ξ)] at hW; omega
  dsimp only [dampedSectionFun]; rw [hdimW, mul_comm Real.pi _]; congr 1

private lemma integral_orthogonal_exp_neg_sq {ε : ℝ} (hε : 0 < ε) (ξ : sphere (0 : E) 1) (w : E) :
    ∫ z : (ℝ ∙ (ξ : E))ᗮ, Real.exp (-‖(z : E) - w‖ ^ 2 / (2 * ε ^ 2)) =
      (2 * Real.pi * ε ^ 2) ^ ((Module.finrank ℝ (ℝ ∙ (ξ : E))ᗮ : ℝ) / 2) *
        Real.exp (-⟪w, (ξ : E)⟫_ℝ ^ 2 / (2 * ε ^ 2)) := by
  let pW : (ℝ ∙ (ξ : E))ᗮ := ⟨(ℝ ∙ (ξ : E))ᗮ.starProjection w,
    Submodule.starProjection_apply_mem (ℝ ∙ (ξ : E))ᗮ w⟩
  have h2ε : 0 < (2 * ε ^ 2)⁻¹ := by positivity
  rw [show (fun z : (ℝ ∙ (ξ : E))ᗮ ↦ Real.exp (-‖(z : E) - w‖ ^ 2 / (2 * ε ^ 2))) =
      fun z : (ℝ ∙ (ξ : E))ᗮ ↦ Real.exp (-⟪w, (ξ : E)⟫_ℝ ^ 2 / (2 * ε ^ 2)) *
        Real.exp (-(2 * ε ^ 2)⁻¹ * ‖z - pW‖ ^ 2) from funext fun z ↦ by
      rw [norm_sub_sq_orthogonal_add_inner_sq ξ z w, neg_add, add_div, Real.exp_add, mul_comm]
      congr 2; ring, integral_const_mul, integral_sub_right_eq_self
      (fun z : (ℝ ∙ (ξ : E))ᗮ ↦ Real.exp (-(2 * ε ^ 2)⁻¹ * ‖z‖ ^ 2)) pW,
    GaussianFourier.integral_rexp_neg_mul_sq_norm h2ε,
    show Real.pi / (2 * ε ^ 2)⁻¹ = 2 * Real.pi * ε ^ 2 by field_simp, mul_comm]

private lemma integrable_exp_smoothedCauchyGaussian_prod {N : ℕ} (v : Fin N → E) {ε : ℝ}
    (hε : 0 < ε) (ξ : sphere (0 : E) 1) :
    Integrable (Function.uncurry fun (z : (ℝ ∙ (ξ : E))ᗮ) (s : Fin N → ℝ) ↦
        Real.exp (-‖(z : E) - ∑ j, s j • v j‖ ^ 2 / (2 * ε ^ 2)))
      ((volume : Measure (ℝ ∙ (ξ : E))ᗮ).prod (cauchyPiMeasure N)) := by
  have h2ε : 0 < (2 * ε ^ 2)⁻¹ := by positivity
  let C : ℝ := (2 * Real.pi * ε ^ 2) ^ ((Module.finrank ℝ (ℝ ∙ (ξ : E))ᗮ : ℝ) / 2)
  refine (integrable_prod_iff' (by fun_prop : Continuous fun p : (ℝ ∙ (ξ : E))ᗮ × (Fin N → ℝ) ↦
      Real.exp (-‖(p.1 : E) - ∑ j, p.2 j • v j‖ ^ 2 / (2 * ε ^ 2))).aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun s ↦ ?_, ?_⟩
  · let w : E := ∑ j, s j • v j
    let pW : (ℝ ∙ (ξ : E))ᗮ := ⟨(ℝ ∙ (ξ : E))ᗮ.starProjection w,
      Submodule.starProjection_apply_mem (ℝ ∙ (ξ : E))ᗮ w⟩
    have hbase : Integrable (fun z : (ℝ ∙ (ξ : E))ᗮ ↦ Real.exp (-(2 * ε ^ 2)⁻¹ * ‖z‖ ^ 2)) :=
      ((GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := (ℝ ∙ (ξ : E))ᗮ)
        (b := (((2 * ε ^ 2)⁻¹ : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; exact h2ε) 0 0).re).congr
        (ae_of_all _ fun z ↦ by
          dsimp only [RCLike.re_to_complex]; rw [zero_mul, add_zero,
            show -(((2 * ε ^ 2)⁻¹ : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2 =
              ((-((2 * ε ^ 2)⁻¹ * ‖z‖ ^ 2) : ℝ) : ℂ) by push_cast; ring,
            Complex.exp_ofReal_re, neg_mul])
    refine ((hbase.comp_sub_right pW).const_mul
        (Real.exp (-⟪w, (ξ : E)⟫_ℝ ^ 2 / (2 * ε ^ 2)))).congr (ae_of_all _ fun z ↦ by
      dsimp only [Function.uncurry, Function.comp_apply]
      rw [norm_sub_sq_orthogonal_add_inner_sq ξ z w, neg_add, add_div, Real.exp_add, mul_comm]
      congr 2; ring)
  · rw [show (fun s : Fin N → ℝ ↦ ∫ z : (ℝ ∙ (ξ : E))ᗮ,
        ‖Real.exp (-‖(z : E) - ∑ j, s j • v j‖ ^ 2 / (2 * ε ^ 2))‖) =
        fun s ↦ C * Real.exp (-⟪∑ j, s j • v j, (ξ : E)⟫_ℝ ^ 2 / (2 * ε ^ 2)) from
      funext fun s ↦ by simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact
        integral_orthogonal_exp_neg_sq hε ξ _]
    refine (integrable_const C).mono' (by fun_prop : Continuous fun s : Fin N → ℝ ↦
        C * Real.exp (-⟪∑ j, s j • v j, (ξ : E)⟫_ℝ ^ 2 / (2 * ε ^ 2))).aestronglyMeasurable
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))

private lemma integral_orthogonal_smoothedCauchyGaussian (hdim : 2 ≤ Module.finrank ℝ E)
    {N : ℕ} (v : Fin N → E) {ε : ℝ} (hε : 0 < ε) (ξ : sphere (0 : E) 1) :
    Real.pi * ∫ z : (ℝ ∙ (ξ : E))ᗮ, smoothedCauchyGaussian v ε z.val = phiFun v ε ξ := by
  have hdimW : Module.finrank ℝ (ℝ ∙ (ξ : E))ᗮ = Module.finrank ℝ E - 1 := by
    have hW := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (ξ : E))
    rw [finrank_span_singleton (StarBody.ne_zero_of_sphere_one ξ)] at hW; omega
  simp_rw [smoothedCauchyGaussian, integral_const_mul]
  rw [integral_integral_swap (integrable_exp_smoothedCauchyGaussian_prod v hε ξ)]
  simp_rw [integral_orthogonal_exp_neg_sq hε ξ _, hdimW,
    Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E), Nat.cast_one, integral_const_mul]
  have hbase_pos : 0 < 2 * Real.pi * ε ^ 2 := by positivity
  have hpre : Real.pi * ((2 * Real.pi * ε ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      (2 * Real.pi * ε ^ 2) ^ (((Module.finrank ℝ E : ℝ) - 1) / 2)) =
      Real.pi * (Real.sqrt (2 * Real.pi) * ε)⁻¹ := by
    congr 1; rw [← Real.rpow_add hbase_pos, show -(Module.finrank ℝ E : ℝ) / 2 +
        ((Module.finrank ℝ E : ℝ) - 1) / 2 = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg hbase_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hε.le]
  rw [show Real.pi * ((2 * Real.pi * ε ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      ((2 * Real.pi * ε ^ 2) ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) *
        ∫ s : Fin N → ℝ, Real.exp (-⟪∑ j, s j • v j, (ξ : E)⟫_ℝ ^ 2 / (2 * ε ^ 2))
          ∂(cauchyPiMeasure N))) = (Real.pi * ((2 * Real.pi * ε ^ 2) ^
        (-(Module.finrank ℝ E : ℝ) / 2) * (2 * Real.pi * ε ^ 2) ^
        (((Module.finrank ℝ E : ℝ) - 1) / 2))) * ∫ s : Fin N → ℝ, Real.exp
        (-⟪∑ j, s j • v j, (ξ : E)⟫_ℝ ^ 2 / (2 * ε ^ 2)) ∂(cauchyPiMeasure N) by ring, hpre]
  exact integral_cauchyPi_gaussian_eq_phiFun v hε ξ

private lemma tendstoUniformly_damped_to_phi (hdim : 2 ≤ Module.finrank ℝ E) {N : ℕ}
    (v : Fin N → E) {ε r₁ : ℝ} (hε : 0 < ε) (hr₁ : 0 < r₁)
    (hr₁_le : ∀ ξ : sphere (0 : E) 1, r₁ ≤ (symmZonotope Finset.univ v).innerSupportFun ξ.val) :
    TendstoUniformly (fun m : ℕ ↦ fun ξ : sphere (0 : E) 1 ↦ Convex.radialFun
      ((dampedStarBody hdim v hε (show 0 < (1 : ℝ) / ((m : ℝ) + 1) by
        positivity)).lutwakIntersectionBody hdim : Set E) ξ.val) (phiFun v ε) atTop := by
  have := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hcont_phi : Continuous (phiFun v ε) := by
    refine continuous_of_dominated (bound := fun τ : ℝ ↦ Real.exp (-r₁ * τ))
      (fun ξ ↦ ((by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (-(ε ^ 2 / 2) * τ ^ 2 -
        τ * (symmZonotope Finset.univ v).innerSupportFun ξ.val)).aestronglyMeasurable).restrict)
      (fun ξ ↦ ?_) (integrableOn_exp_mul_Ioi (a := -r₁) (by linarith) 0)
      (ae_restrict_of_ae (ae_of_all _ fun _ ↦ by simp_rw [innerSupportFun_symmZonotope]; fun_prop))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    nlinarith [hr₁_le ξ, show 0 ≤ (ε ^ 2 / 2) * τ ^ 2 by positivity]
  refine Monotone.tendstoUniformly_of_forall_tendsto (fun m ↦ ((dampedStarBody hdim v hε
      (by positivity)).lutwakIntersectionBody hdim).isStarBody.continuous_radialFun)
    (fun m k hmk ξ ↦ ?_) hcont_phi (fun ξ ↦ ?_)
  · rw [radialFun_lutwakIntersectionBody_dampedStarBody,
      radialFun_lutwakIntersectionBody_dampedStarBody]
    refine mul_le_mul_of_nonneg_left (integral_mono
      (integrable_dampedCauchyGaussian_orthogonal v hε (by positivity) ξ)
      (integrable_dampedCauchyGaussian_orthogonal v hε (by positivity) ξ) fun z ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
          (smoothedCauchyGaussian_pos v hε z.val).le) Real.pi_pos.le
    nlinarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      (by gcongr : (m : ℝ) + 1 ≤ (k : ℝ) + 1), sq_nonneg ‖z.val‖]
  · rw [← integral_orthogonal_smoothedCauchyGaussian hdim v hε ξ]
    simp_rw [radialFun_lutwakIntersectionBody_dampedStarBody]
    refine tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence
      (fun z : (ℝ ∙ (ξ : E))ᗮ ↦ smoothedCauchyGaussian v ε z.val)
      (fun m ↦ (((Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).mul
        (continuous_smoothedCauchyGaussian v ε)).comp continuous_subtypeVal).aestronglyMeasurable)
      ((integrable_exp_smoothedCauchyGaussian_prod v hε ξ).integral_prod_left.const_mul _)
      (fun m ↦ ae_of_all _ fun z ↦ by
        dsimp only [dampedCauchyGaussian]; rw [Real.norm_of_nonneg
          (mul_pos (Real.exp_pos _) (smoothedCauchyGaussian_pos v hε z.val)).le]
        exact mul_le_of_le_one_left (smoothedCauchyGaussian_pos v hε z.val).le
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (by positivity)) (sq_nonneg _))))
      (ae_of_all _ fun z ↦ by
        have htend0 : Tendsto (fun m : ℕ ↦ -((1 : ℝ) / ((m : ℝ) + 1)) * ‖z.val‖ ^ 2) atTop (𝓝 0) :=
          by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.neg).mul_const (‖z.val‖ ^ 2)
        simpa [dampedCauchyGaussian] using (Real.continuous_exp.continuousAt.tendsto.comp
          htend0).mul_const (smoothedCauchyGaussian v ε z.val)))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma abs_innerSupportFun_sub_le_dist_sphere (K L : ConvexBody E) (ξ : sphere (0 : E) 1) :
    |K.innerSupportFun ξ.val - L.innerSupportFun ξ.val| ≤ dist K L := by
  have hf_mem : InnerProductSpace.toDual ℝ E ξ.val ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact (mem_sphere_zero_iff_norm.mp ξ.property).le
  rw [K.innerSupportFun_eq_supportFun_toDual, L.innerSupportFun_eq_supportFun_toDual,
    ← radstromEmbedding_apply K ⟨_, hf_mem⟩, ← radstromEmbedding_apply L ⟨_, hf_mem⟩,
    ← Real.dist_eq, ← isometry_radstromEmbedding.dist_eq K L]
  exact BoundedContinuousFunction.dist_coe_le_dist _

private lemma isIntersectionBody_polarBody_of_symmZonotope (hdim : 2 ≤ Module.finrank ℝ E)
    {N : ℕ} (v : Fin N → E) (hP0 : (0 : E) ∈ interior (symmZonotope Finset.univ v : Set E)) :
    ((symmZonotope Finset.univ v).polarBody hP0).IsIntersectionBody hdim
      ((symmZonotope Finset.univ v).zero_mem_interior_polarBody hP0) := by
  let P := symmZonotope Finset.univ v; let P_pol := P.polarBody hP0
  have hP_sym : P.IsOriginSymmetric := isOriginSymmetric_iff.mpr fun _ hx ↦ neg_mem_symmZonotope hx
  have hP_pol_sym : P_pol.IsOriginSymmetric := isOriginSymmetric_iff.mpr fun y hy ↦ by
    rw [mem_polarBody] at hy ⊢; intro x hx
    rw [inner_neg_right, ← inner_neg_left]; exact hy (-x) (hP_sym.neg_mem hx)
  rw [isIntersectionBody_iff, StarBody.isIntersectionBody_iff]
  refine ⟨hP_pol_sym.toStarBody _, fun η hη ↦ ?_⟩
  obtain ⟨r₁, hr₁, hr₁_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hP0)
  have hr₁_le : ∀ ξ : sphere (0 : E) 1, r₁ ≤ P.innerSupportFun ξ.val := fun ξ ↦ by
    have hmem : r₁ • ξ.val ∈ P := hr₁_sub (by rw [mem_closedBall_zero_iff, norm_smul,
      Real.norm_of_nonneg hr₁.le, mem_sphere_zero_iff_norm.mp ξ.property, mul_one])
    simpa [real_inner_smul_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp
        ξ.property] using
      P.inner_le_innerSupportFun ξ.val hmem
  let ε : ℝ := Real.sqrt (η * r₁ ^ 3 / 4); have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hε_bound : ε ^ 2 / r₁ ^ 3 ≤ η / 4 := by
    rw [Real.sq_sqrt (by positivity), show η * r₁ ^ 3 / 4 / r₁ ^ 3 = η / 4 by field_simp [hr₁.ne']]
  obtain ⟨m, hm⟩ := (Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_damped_to_phi hdim v hε hr₁ hr₁_le) (η / 4) (by positivity)).exists
  let δ : ℝ := (1 : ℝ) / ((m : ℝ) + 1); let L := dampedStarBody hdim v hε (by positivity : 0 < δ)
  refine ⟨L, isOriginSymmetric_dampedStarBody hdim v hε (by positivity : 0 < δ),
    lt_of_le_of_lt ((StarBody.radialDist_le_iff (by positivity)).mpr fun ξ ↦ ?_)
      (by linarith : (3 / 4 : ℝ) * η < η)⟩
  have hm_ξ : |phiFun v ε ξ - Convex.radialFun (L.lutwakIntersectionBody hdim : Set E) ξ.val| <
      η / 4 := by simpa [Real.dist_eq, L, δ] using hm ξ
  calc |Convex.radialFun (P_pol.toStarBody (P.zero_mem_interior_polarBody hP0) : Set E) ξ.val -
          Convex.radialFun (L.lutwakIntersectionBody hdim : Set E) ξ.val|
      = |((P.innerSupportFun ξ.val)⁻¹ - phiFun v ε ξ) + (phiFun v ε ξ - Convex.radialFun
          (L.lutwakIntersectionBody hdim : Set E) ξ.val)| := by
        rw [coe_toStarBody,
          PaperLib.ConvexBody.radialFun_polarBody P hP0 (StarBody.ne_zero_of_sphere_one ξ)]
        ring_nf
    _ ≤ |(P.innerSupportFun ξ.val)⁻¹ - phiFun v ε ξ| +
          |phiFun v ε ξ - Convex.radialFun (L.lutwakIntersectionBody hdim : Set E) ξ.val| :=
        abs_add_le _ _
    _ ≤ ε ^ 2 / r₁ ^ 3 + η / 4 :=
        add_le_add (abs_inv_innerSupportFun_sub_phiFun_le v hr₁ hr₁_le ξ) hm_ξ.le
    _ ≤ (3 / 4 : ℝ) * η := by linarith

/-- **Koldobsky's Theorem on Polars of Zonoids**: in a finite-dimensional real inner product space
$E$ of dimension $n \ge 2$, the polar body $Z^\circ$ of every zonoid $Z \in \mathcal{K}(E)$
satisfying $0 \in \mathrm{int}(Z)$ is a Gardner–Zhang intersection body. -/
theorem IsZonoid.isIntersectionBody_polarBody (hdim : 2 ≤ Module.finrank ℝ E)
    {Z : ConvexBody E} (hZ : Z.IsZonoid) (hZ0 : (0 : E) ∈ interior (Z : Set E)) :
    (Z.polarBody hZ0).IsIntersectionBody hdim (Z.zero_mem_interior_polarBody hZ0) := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hZ0)
  let r : ℝ := r₀ / 2; have hr_pos : 0 < r := half_pos hr₀_pos
  have hZ_lower : ∀ ξ : sphere (0 : E) 1, 2 * r ≤ Z.innerSupportFun ξ.val := fun ξ ↦ by
    have hmem : (2 * r) • ξ.val ∈ Z := hr₀_sub (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        mem_sphere_zero_iff_norm.mp ξ.property, mul_one]; dsimp [r]; linarith)
    simpa [real_inner_smul_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp
        ξ.property] using
      Z.inner_le_innerSupportFun ξ.val hmem
  have hP_exists : ∀ k : ℕ, ∃ P : ConvexBody E, (∃ (N : ℕ) (v : Fin N → E),
      P = symmZonotope Finset.univ v) ∧ dist P Z < min r (1 / ((k : ℝ) + 1)) := fun k ↦ by
    rw [isZonoid_iff, Metric.mem_closure_iff] at hZ
    obtain ⟨P, hP_mem, hP_dist⟩ := hZ (min r (1 / ((k : ℝ) + 1))) (lt_min hr_pos (by positivity))
    exact ⟨P, hP_mem, dist_comm Z P ▸ hP_dist⟩
  choose P hP_zono hP_dist using hP_exists
  have hP_int : ∀ k : ℕ, (0 : E) ∈ interior (P k : Set E) := fun k ↦ by
    refine interior_mono (PaperLib.ConvexBody.le_iff_forall_innerSupportFun_le.mpr fun u ↦ ?_)
      (zero_mem_interior_closedBall hr_pos)
    rw [innerSupportFun_eq_supportFun_toDual, supportFun_closedBall, map_zero, zero_add,
      LinearIsometryEquiv.norm_map]
    by_cases hu : u = 0
    · simp [hu]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let ξ : sphere (0 : E) 1 := ⟨‖u‖⁻¹ • u, by rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']⟩
      have hdiff_le := abs_innerSupportFun_sub_le_dist_sphere Z (P k) ξ
      have hPk_ge : r ≤ (P k).innerSupportFun ξ.val := by
        linarith [(abs_le.mp hdiff_le).2, hZ_lower ξ, dist_comm Z (P k),
          (lt_min_iff.mp (hP_dist k)).1]
      calc r * ‖u‖ ≤ (P k).innerSupportFun ξ.val * ‖u‖ :=
          mul_le_mul_of_nonneg_right hPk_ge hu_pos.le
        _ = (P k).innerSupportFun (‖u‖ • ξ.val) := by
            rw [mul_comm, (P k).innerSupportFun_smul_of_nonneg ξ.val hu_pos.le]
        _ = (P k).innerSupportFun u := by congr 1; simp [ξ, smul_smul, mul_inv_cancel₀ hu_pos.ne']
  let K : ℕ → StarBody E := fun k ↦
    ((P k).polarBody (hP_int k)).toStarBody ((P k).zero_mem_interior_polarBody (hP_int k))
  let K₀ : StarBody E := (Z.polarBody hZ0).toStarBody (Z.zero_mem_interior_polarBody hZ0)
  have hK_int : ∀ᶠ k in atTop, (K k).IsIntersectionBody hdim := Eventually.of_forall fun k ↦ by
    obtain ⟨N, v, hPv⟩ := hP_zono k
    have hv0 : (0 : E) ∈ interior (symmZonotope Finset.univ v : Set E) := hPv ▸ hP_int k
    have his := isIntersectionBody_polarBody_of_symmZonotope hdim v hv0
    rw [isIntersectionBody_iff] at his
    rwa [show K k = ((symmZonotope Finset.univ v).polarBody hv0).toStarBody
      ((symmZonotope Finset.univ v).zero_mem_interior_polarBody hv0) by
      apply SetLike.coe_injective; simp [K, coe_polarBody, hPv]]
  have hrad_bound : ∀ k, K₀.radialDist (K k) ≤ dist (P k) Z / (2 * r ^ 2) := fun k ↦
    (StarBody.radialDist_le_iff (by positivity)).mpr fun ξ ↦ by
      have hdiff_le := abs_innerSupportFun_sub_le_dist_sphere (P k) Z ξ
      have hdist_lt : dist (P k) Z < r := (hP_dist k).trans_le (min_le_left _ _)
      have hZ_ge : 2 * r ≤ Z.innerSupportFun ξ.val := hZ_lower ξ
      have hPk_ge : r ≤ (P k).innerSupportFun ξ.val := by linarith [(abs_le.mp hdiff_le).1]
      have hZ_pos : 0 < Z.innerSupportFun ξ.val := by linarith
      have hPk_pos : 0 < (P k).innerSupportFun ξ.val := by linarith
      have hne := StarBody.ne_zero_of_sphere_one ξ
      change |Convex.radialFun (Z.polarBody hZ0 : Set E) ξ.val -
          Convex.radialFun ((P k).polarBody (hP_int k) : Set E) ξ.val| ≤ _
      rw [PaperLib.ConvexBody.radialFun_polarBody Z hZ0 hne,
        PaperLib.ConvexBody.radialFun_polarBody (P k) (hP_int k) hne,
        inv_sub_inv hZ_pos.ne' hPk_pos.ne', abs_div, abs_of_pos (mul_pos hZ_pos hPk_pos)]
      exact div_le_div₀ dist_nonneg hdiff_le (by positivity)
        (by nlinarith [mul_le_mul hZ_ge hPk_ge hr_pos.le (by positivity)])
  refine StarBody.IsIntersectionBody.of_tendsto_radialDist hK_int (Metric.tendsto_atTop.mpr
    fun η hη ↦ ?_)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (mul_pos hη (by positivity : 0 < 2 * r ^ 2))
  refine ⟨M, fun k _ ↦ ?_⟩; rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (StarBody.radialDist_nonneg _ _)]
  exact ((hrad_bound k).trans_lt (div_lt_div_of_pos_right ((hP_dist k).trans_le (min_le_right _ _))
    (by positivity))).trans_le ((div_le_div_of_nonneg_right (one_div_le_one_div_of_le
      (by positivity) (by gcongr)) (by positivity)).trans ((div_lt_div_of_pos_right hM
        (by positivity)).trans_eq (by field_simp)).le)

/-- Positive benchmark witness: for every $n \ge 2$, the cross-polytope
`ConvexBody.euclideanCrossPolytope n` (polar to the unit cube `ConvexBody.unitCubeBody n`) is a
Gardner–Zhang intersection body — even when $n = 3$, where it is not a zonoid. -/
theorem isIntersectionBody_euclideanCrossPolytope {n : ℕ} (hn : 2 ≤ n) :
    (euclideanCrossPolytope n).IsIntersectionBody (by simpa [finrank_euclideanSpace_fin] using hn)
      (zero_mem_interior_euclideanCrossPolytope n) := by
  convert (isZonoid_unitCubeBody n).isIntersectionBody_polarBody
    (by simpa [finrank_euclideanSpace_fin] using hn) (zero_mem_interior_unitCubeBody n) using 1
  exact euclideanCrossPolytope_def n
end KoldobskyTheorem
end ConvexBody
