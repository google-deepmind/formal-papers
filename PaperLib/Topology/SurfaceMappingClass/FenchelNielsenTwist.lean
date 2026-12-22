module

public import PaperLib.Analysis.Complex.Fuchsian.LimitSet
public import PaperLib.Topology.SurfaceMappingClass.ComplementaryRegions
public import PaperLib.Topology.SurfaceMappingClass.TeichmullerInvariants
public import TauCeti.GroupTheory.ProperPower

import PaperLib.Analysis.Complex.Fuchsian.NonElementary
import PaperLib.Geometry.Hyperbolic.CollarInequality
import PaperLib.Topology.SurfaceMappingClass.BlockSpanCurves
import PaperLib.Topology.SurfaceMappingClass.BoundaryOrientation
import PaperLib.Topology.SurfaceMappingClass.DiskChordGeometry
import PaperLib.Topology.SurfaceMappingClass.EquivariantNonLinking
import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes
import PaperLib.Topology.SurfaceMappingClass.HyperbolicCuffs
import PaperLib.Topology.SurfaceMappingClass.HyperbolicEndpoint
import PaperLib.Topology.SurfaceMappingClass.PolygonQuotientModel
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Compactification.OnePoint.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Angle
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.GroupTheory.SurfaceGroup.Basic

/-!
# Geodesic Angle Bounds, Separated Geodesics, and Single-Intersection Pairs

This module develops under standard Lean axioms hyperbolic geometry foundations for Fenchel–Nielsen
twist
variations on `Fuchsian.TeichmullerSpace` for closed orientable hyperbolic surfaces of genus
`g ≥ 2`:

1. **Angle inversions and conjugation**: `unorientedAngleFn_inv_right`,
   `unorientedAngleFn_inv_left`, `unorientedAngleFn_inv_inv`, and `unorientedAngleFn_conj`.
2. **Separated geodesics**: `AreSeparatedGeodesics`, `AreSeparatedGeodesics.disjoint`, and
   uniform hyperbolic distance divergence `tendsto_dist_geodesicLine_of_endpoints_tendsto`.
3. **Cross-ratio endpoint bounds and limits**:
   `norm_crossRatio_geodesicAxisUnorientedAngle_eq_tan_sq`,
   `le_geodesicAxisUnorientedAngle_of_endpoints_sep`,
   `geodesicAxisUnorientedAngle_le_of_endpoints_sep`, and convergence to `0` and `π`.
4. **Primitivity and single-intersection pairs**: primitivity of canonical handle cuffs and duals,
   unique axis stabilizers `eq_or_eq_inv_of_range_geodesicLine_eq`, `SingleIntersectionPair`,
   `handleCuff_handleDual_singleIntersection`, and `exists_singleIntersection_simple_pair`.

## References

* Greg McShane, *Geodesic intersections and isoxial Fuchsian groups*, arXiv:1709.08958 (2017)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric MulAction OnePoint Real Set Subgroup TauCeti TauCeti.SurfaceGroup
  TauCeti.UpperHalfPlane Topology UpperHalfPlane
open TopologicalSpace (onePointCayleyEquiv)
open scoped MatrixGroups Pointwise Real Topology

namespace Fuchsian

namespace TeichmullerSpace

/-! ### 1. Foundations (under standard Lean axioms): Angles, Separation, Cross-Ratios & Intersection
  1 -/

section AngleInversions

/-- Replacing the second curve by its inverse reflects the unoriented intersection angle across
`π / 2`. -/
theorem unorientedAngleFn_inv_right {g : ℕ} {hg : 2 ≤ g} {X : TeichmullerSpace hg}
    {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) :
    unorientedAngleFn X a₁ a₂⁻¹ = π - unorientedAngleFn X a₁ a₂ := by
  have hi : axesIntersect X a₁ a₂⁻¹ := (axesIntersect_inv_right X a₁ a₂).mpr h
  have hmem := unorientedAngleFn_mem_Ioo h
  have hmemi := unorientedAngleFn_mem_Ioo hi
  refine Real.injOn_cos ⟨hmemi.1.le, hmemi.2.le⟩ ⟨by linarith [hmem.2], by linarith [hmem.1]⟩ ?_
  rw [cos_unorientedAngleFn_eq_traceSq_diff hi, Real.cos_pi_sub,
    cos_unorientedAngleFn_eq_traceSq_diff h, inv_inv, traceSq_inv X a₂]
  ring

/-- Replacing the first curve by its inverse reflects the unoriented intersection angle across
`π / 2`. -/
theorem unorientedAngleFn_inv_left {g : ℕ} {hg : 2 ≤ g} {X : TeichmullerSpace hg}
    {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) :
    unorientedAngleFn X a₁⁻¹ a₂ = π - unorientedAngleFn X a₁ a₂ := by
  rw [unorientedAngleFn_comm, unorientedAngleFn_inv_right (axesIntersect_symm h),
    unorientedAngleFn_comm]

/-- Inverting both curves leaves the unoriented intersection angle unchanged. -/
@[simp, grind =]
theorem unorientedAngleFn_inv_inv {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a₁ a₂ : Orientable g 0) :
    unorientedAngleFn X a₁⁻¹ a₂⁻¹ = unorientedAngleFn X a₁ a₂ := by
  by_cases h : axesIntersect X a₁ a₂
  · rw [unorientedAngleFn_inv_right ((axesIntersect_inv_left X a₁ a₂).mpr h),
      unorientedAngleFn_inv_left h]
    ring
  · have hi : ¬ axesIntersect X a₁⁻¹ a₂⁻¹ := by
      rwa [axesIntersect_inv_left, axesIntersect_inv_right]
    rw [unorientedAngleFn_eq_zero_of_not h, unorientedAngleFn_eq_zero_of_not hi]

/-- Simultaneous conjugation in `Orientable g 0` preserves `unorientedAngleFn`. -/
theorem unorientedAngleFn_conj {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (c a₁ a₂ : Orientable g 0) :
    unorientedAngleFn X (c * a₁ * c⁻¹) (c * a₂ * c⁻¹) = unorientedAngleFn X a₁ a₂ :=
  ind (fun _ ↦ by
    simp only [unorientedAngleFn_mk, map_mul, map_inv, geodesicAxisUnorientedAngle_conj]) X

end AngleInversions

section SeparatedGeodesics

/-- Two geodesic lines `h₁, h₂` are **separated by `h`** if their ideal endpoints lie in
opposite open boundary half-planes `boundaryLeftHalfPlane h` and `boundaryRightHalfPlane h`. -/
def AreSeparatedGeodesics (h₁ h₂ h : PSL(2, ℝ)) : Prop :=
  (h₁ • ((0 : ℝ) : OnePoint ℝ) ∈ boundaryLeftHalfPlane h ∧
    h₁ • (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane h ∧
    h₂ • ((0 : ℝ) : OnePoint ℝ) ∈ boundaryRightHalfPlane h ∧
    h₂ • (∞ : OnePoint ℝ) ∈ boundaryRightHalfPlane h) ∨
  (h₂ • ((0 : ℝ) : OnePoint ℝ) ∈ boundaryLeftHalfPlane h ∧
    h₂ • (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane h ∧
    h₁ • ((0 : ℝ) : OnePoint ℝ) ∈ boundaryRightHalfPlane h ∧
    h₁ • (∞ : OnePoint ℝ) ∈ boundaryRightHalfPlane h)

/-- Definitional unfolding of `AreSeparatedGeodesics`. -/
theorem areSeparatedGeodesics_def (h₁ h₂ h : PSL(2, ℝ)) :
    AreSeparatedGeodesics h₁ h₂ h ↔
      (h₁ • ((0 : ℝ) : OnePoint ℝ) ∈ boundaryLeftHalfPlane h ∧
        h₁ • (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane h ∧
        h₂ • ((0 : ℝ) : OnePoint ℝ) ∈ boundaryRightHalfPlane h ∧
        h₂ • (∞ : OnePoint ℝ) ∈ boundaryRightHalfPlane h) ∨
      (h₂ • ((0 : ℝ) : OnePoint ℝ) ∈ boundaryLeftHalfPlane h ∧
        h₂ • (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane h ∧
        h₁ • ((0 : ℝ) : OnePoint ℝ) ∈ boundaryRightHalfPlane h ∧
        h₁ • (∞ : OnePoint ℝ) ∈ boundaryRightHalfPlane h) := Iff.rfl

/-- `AreSeparatedGeodesics` is symmetric in `h₁, h₂`. -/
theorem AreSeparatedGeodesics.symm {h₁ h₂ h : PSL(2, ℝ)}
    (hs : AreSeparatedGeodesics h₁ h₂ h) : AreSeparatedGeodesics h₂ h₁ h :=
  hs.elim Or.inr Or.inl

/-- Commutativity equivalence for `AreSeparatedGeodesics`. -/
theorem areSeparatedGeodesics_comm (h₁ h₂ h : PSL(2, ℝ)) :
    AreSeparatedGeodesics h₁ h₂ h ↔ AreSeparatedGeodesics h₂ h₁ h :=
  ⟨AreSeparatedGeodesics.symm, AreSeparatedGeodesics.symm⟩

/-- Any pair of separated geodesics is disjoint in `ℍ`. -/
theorem AreSeparatedGeodesics.disjoint {h₁ h₂ h : PSL(2, ℝ)}
    (hs : AreSeparatedGeodesics h₁ h₂ h) :
    Disjoint (Set.range (geodesicLine h₁)) (Set.range (geodesicLine h₂)) := by
  rcases hs with ⟨h10, h1i, h20, h2i⟩ | ⟨h20, h2i, h10, h1i⟩
  · exact (disjoint_rightHalfPlane_leftHalfPlane h).symm.mono
      (range_geodesicLine_subset_leftHalfPlane_of_endpoints h10 h1i)
      (range_geodesicLine_subset_rightHalfPlane_of_endpoints h20 h2i)
  · exact (disjoint_rightHalfPlane_leftHalfPlane h).mono
      (range_geodesicLine_subset_rightHalfPlane_of_endpoints h10 h1i)
      (range_geodesicLine_subset_leftHalfPlane_of_endpoints h20 h2i)

private lemma onePoint_nhds_bdd {x : ℝ} :
    {ξ : OnePoint ℝ | ∃ y : ℝ, ξ = (y : OnePoint ℝ) ∧ |y| < |x| + 1} ∈
      𝓝 (x : OnePoint ℝ) := by
  have ho : IsOpen ((↑) '' Metric.ball (0 : ℝ) (|x| + 1) : Set (OnePoint ℝ)) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  refine Filter.mem_of_superset (ho.mem_nhds ?_) ?_
  · exact ⟨x, mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs]; linarith [abs_nonneg x]), rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, rfl, by simpa [Real.norm_eq_abs] using mem_ball_zero_iff.mp hy⟩

private lemma onePoint_nhds_infty {R : ℝ} :
    {ξ : OnePoint ℝ | ξ = ∞ ∨ ∃ y : ℝ, ξ = (y : OnePoint ℝ) ∧ R < |y|} ∈
      𝓝 (∞ : OnePoint ℝ) := by
  have hc : IsCompact ((↑) '' Set.Icc (-|R|) |R| : Set (OnePoint ℝ)) :=
    isCompact_Icc.image continuous_coe
  have ho : IsOpen ((↑) '' Set.Icc (-|R|) |R| : Set (OnePoint ℝ))ᶜ :=
    hc.isClosed.isOpen_compl
  refine Filter.mem_of_superset (ho.mem_nhds (by
    rintro ⟨y, _, hy⟩; exact OnePoint.coe_ne_infty y hy)) ?_
  intro ξ hξ
  cases ξ with
  | infty => exact Or.inl rfl
  | coe y =>
    right; refine ⟨y, rfl, ?_⟩
    by_contra hle; push Not at hle
    exact hξ ⟨y, ⟨neg_le_of_abs_le (hle.trans (le_abs_self R)),
      (le_abs_self y).trans (hle.trans (le_abs_self R))⟩, rfl⟩

private lemma norm_le_of_endpoints_le {g : PSL(2, ℝ)} {M : ℝ} {e₀ e₁ : ℝ}
    (h0 : g • ((0 : ℝ) : OnePoint ℝ) = (e₀ : OnePoint ℝ))
    (hi : g • (∞ : OnePoint ℝ) = (e₁ : OnePoint ℝ))
    (he₀ : |e₀| ≤ M) (he₁ : |e₁| ≤ M) {z : ℍ} (hz : z ∈ Set.range (geodesicLine g)) :
    ‖(z : ℂ)‖ ≤ 2 * M := by
  have hne : e₀ ≠ e₁ := fun h ↦ OnePoint.coe_ne_infty 0
    (MulAction.injective g (h0.trans (h ▸ hi.symm)))
  obtain ⟨κ, hκ, hsf⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty h0 hi
  have hsf0 : sideForm g z = 0 := (mem_range_geodesicLine_iff_sideForm_eq_zero g z).mp hz
  have hns : Complex.normSq ((z : ℂ) - (((e₀ + e₁) / 2 : ℝ) : ℂ)) = ((e₁ - e₀) / 2) ^ 2 := by
    have hmul : κ * (e₁ - e₀) * (((e₁ - e₀) / 2) ^ 2 -
        Complex.normSq ((z : ℂ) - (((e₀ + e₁) / 2 : ℝ) : ℂ))) = 0 := by
      rw [← hsf z]; exact hsf0
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact False.elim ((mul_ne_zero hκ.ne' (sub_ne_zero.mpr hne.symm)) h1)
    · linarith
  have hnorm : ‖(z : ℂ) - (((e₀ + e₁) / 2 : ℝ) : ℂ)‖ = |e₁ - e₀| / 2 := by
    have hs := Complex.sq_norm ((z : ℂ) - (((e₀ + e₁) / 2 : ℝ) : ℂ))
    rw [hns] at hs
    have hab : ‖(z : ℂ) - (((e₀ + e₁) / 2 : ℝ) : ℂ)‖ ^ 2 = (|e₁ - e₀| / 2) ^ 2 := by
      rw [hs, div_pow, ← sq_abs (e₁ - e₀), ← div_pow]
    exact sq_eq_sq₀ (norm_nonneg _) (by positivity) |>.mp hab
  calc ‖(z : ℂ)‖ = ‖((z : ℂ) - (((e₀ + e₁) / 2 : ℝ) : ℂ)) + (((e₀ + e₁) / 2 : ℝ) : ℂ)‖ := by
        congr 1; ring
    _ ≤ ‖(z : ℂ) - (((e₀ + e₁) / 2 : ℝ) : ℂ)‖ + ‖(((e₀ + e₁) / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = |e₁ - e₀| / 2 + |(e₀ + e₁) / 2| := by rw [hnorm, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (|e₁| + |e₀|) / 2 + (|e₀| + |e₁|) / 2 := by
        gcongr
        · exact abs_sub e₁ e₀
        · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; gcongr; exact abs_add_le e₀ e₁
    _ ≤ 2 * M := by linarith

private lemma norm_ge_of_endpoints_ge {g : PSL(2, ℝ)} {R : ℝ} (hR : 0 ≤ R)
    (h0 : g • ((0 : ℝ) : OnePoint ℝ) = ∞ ∨
      ∃ x : ℝ, g • ((0 : ℝ) : OnePoint ℝ) = (x : OnePoint ℝ) ∧ R ≤ |x|)
    (hi : g • (∞ : OnePoint ℝ) = ∞ ∨
      ∃ y : ℝ, g • (∞ : OnePoint ℝ) = (y : OnePoint ℝ) ∧ R ≤ |y|)
    {z : ℍ} (hz : z ∈ Set.range (geodesicLine g)) :
    R ≤ ‖(z : ℂ)‖ := by
  have hsf0 : sideForm g z = 0 := (mem_range_geodesicLine_iff_sideForm_eq_zero g z).mp hz
  rcases h0 with h0i | ⟨e₀, h0c, he₀⟩ <;> rcases hi with hii | ⟨e₁, hic, he₁⟩
  · exact False.elim (OnePoint.coe_ne_infty 0 (MulAction.injective g (h0i.trans hii.symm)))
  · have hzre : z.re = e₁ := by
      have := sideForm_eq_of_smul_zero_eq_infty h0i hic z
      rw [hsf0] at this; linarith [UpperHalfPlane.coe_re z]
    calc R ≤ |e₁| := he₁
      _ = |z.re| := by rw [hzre]
      _ ≤ ‖(z : ℂ)‖ := Complex.abs_re_le_norm z
  · have hzre : z.re = e₀ := by
      have := sideForm_eq_of_smul_infty_eq_infty h0c hii z
      rw [hsf0] at this; linarith [UpperHalfPlane.coe_re z]
    calc R ≤ |e₀| := he₀
      _ = |z.re| := by rw [hzre]
      _ ≤ ‖(z : ℂ)‖ := Complex.abs_re_le_norm z
  · have hne : e₀ ≠ e₁ := fun h ↦ OnePoint.coe_ne_infty 0
      (MulAction.injective g (h0c.trans (h ▸ hic.symm)))
    obtain ⟨κ, hκ, hsf⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty h0c hic
    have hns : Complex.normSq ((z : ℂ) - (((e₀ + e₁) / 2 : ℝ) : ℂ)) = ((e₁ - e₀) / 2) ^ 2 := by
      have hmul : κ * (e₁ - e₀) * (((e₁ - e₀) / 2) ^ 2 -
          Complex.normSq ((z : ℂ) - (((e₀ + e₁) / 2 : ℝ) : ℂ))) = 0 := by
        rw [← hsf z]; exact hsf0
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact False.elim ((mul_ne_zero hκ.ne' (sub_ne_zero.mpr hne.symm)) h1)
      · linarith
    have hnorm : ‖(z : ℂ) - (((e₀ + e₁) / 2 : ℝ) : ℂ)‖ = |e₁ - e₀| / 2 := by
      have hs := Complex.sq_norm ((z : ℂ) - (((e₀ + e₁) / 2 : ℝ) : ℂ))
      rw [hns] at hs
      exact sq_eq_sq₀ (norm_nonneg _) (by positivity) |>.mp
        (by rw [hs, div_pow, ← sq_abs (e₁ - e₀), ← div_pow])
    have htri : abs (|e₁ - e₀| / 2 - |(e₀ + e₁) / 2|) ≤ ‖(z : ℂ)‖ := by
      rw [← hnorm, show |(e₀ + e₁) / 2| = ‖-(((e₀ + e₁) / 2 : ℝ) : ℂ)‖ by
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]]
      calc abs (‖(z : ℂ) - (((e₀ + e₁) / 2 : ℝ) : ℂ)‖ - ‖-(((e₀ + e₁) / 2 : ℝ) : ℂ)‖)
          ≤ ‖((z : ℂ) - (((e₀ + e₁) / 2 : ℝ) : ℂ)) - (-(((e₀ + e₁) / 2 : ℝ) : ℂ))‖ :=
            abs_norm_sub_norm_le _ _
        _ = ‖(z : ℂ)‖ := by congr 1; ring
    have hsq : R ^ 2 ≤ (|e₁ - e₀| / 2 - |(e₀ + e₁) / 2|) ^ 2 := by
      have hmin : R ^ 2 ≤ min (e₀ ^ 2) (e₁ ^ 2) :=
        le_min (by nlinarith [sq_abs e₀]) (by nlinarith [sq_abs e₁])
      have hiden : (|e₁ - e₀| / 2 - |(e₀ + e₁) / 2|) ^ 2 =
          (e₀ ^ 2 + e₁ ^ 2 - |e₁ ^ 2 - e₀ ^ 2|) / 2 := by
        have h1 : |e₁ - e₀| ^ 2 = (e₁ - e₀) ^ 2 := sq_abs _
        have h2 : |(e₀ + e₁) / 2| = |e₀ + e₁| / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h3 : |e₁ - e₀| * |e₀ + e₁| = |e₁ ^ 2 - e₀ ^ 2| := by
          rw [← abs_mul]; congr 1; ring
        rw [h2, sub_sq, div_pow, div_pow, h1,
          show 2 * (|e₁ - e₀| / 2) * (|e₀ + e₁| / 2) = |e₁ - e₀| * |e₀ + e₁| / 2 by ring,
          h3, sq_abs]
        ring
      have hmin_eq : min (e₀ ^ 2) (e₁ ^ 2) = (e₀ ^ 2 + e₁ ^ 2 - |e₁ ^ 2 - e₀ ^ 2|) / 2 := by
        rcases le_total (e₀ ^ 2) (e₁ ^ 2) with hle | hle
        · rw [min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
        · rw [min_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      linarith
    exact (sq_le_sq₀ hR (norm_nonneg _)).mp (hsq.trans (by
      simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_abs] using htri)))

/-- **Uniform hyperbolic distance divergence from ideal endpoint convergence**: if the endpoints of
`g₁ i` converge to `ξ₁, ξ₂ ≠ ξ₀` while both endpoints of `g₂ i` converge to `ξ₀`, then the
hyperbolic distance `dist p₁ p₂` between arbitrary points `p₁ ∈ geodesicLine (g₁ i)` and
`p₂ ∈ geodesicLine (g₂ i)` diverges uniformly to `+∞`. -/
theorem tendsto_dist_geodesicLine_of_endpoints_tendsto {ι : Type*} {l : Filter ι}
    {g₁ g₂ : ι → PSL(2, ℝ)} {ξ₀ ξ₁ ξ₂ : OnePoint ℝ}
    (h10 : ξ₁ ≠ ξ₀) (h20 : ξ₂ ≠ ξ₀)
    (hg10 : Tendsto (fun i ↦ g₁ i • ((0 : ℝ) : OnePoint ℝ)) l (𝓝 ξ₁))
    (hg1i : Tendsto (fun i ↦ g₁ i • (∞ : OnePoint ℝ)) l (𝓝 ξ₂))
    (hg20 : Tendsto (fun i ↦ g₂ i • ((0 : ℝ) : OnePoint ℝ)) l (𝓝 ξ₀))
    (hg2i : Tendsto (fun i ↦ g₂ i • (∞ : OnePoint ℝ)) l (𝓝 ξ₀)) :
    ∀ R : ℝ, ∀ᶠ i in l, ∀ p₁ ∈ Set.range (geodesicLine (g₁ i)),
      ∀ p₂ ∈ Set.range (geodesicLine (g₂ i)), R ≤ dist p₁ p₂ := by
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, ℝ) ξ₀ ∞
  have hσ1 : ∃ x₁ : ℝ, σ • ξ₁ = (x₁ : OnePoint ℝ) := by
    cases h : σ • ξ₁ with
    | infty => exact False.elim (h10 (MulAction.injective σ (h.trans hσ.symm)))
    | coe x => exact ⟨x, rfl⟩
  have hσ2 : ∃ x₂ : ℝ, σ • ξ₂ = (x₂ : OnePoint ℝ) := by
    cases h : σ • ξ₂ with
    | infty => exact False.elim (h20 (MulAction.injective σ (h.trans hσ.symm)))
    | coe x => exact ⟨x, rfl⟩
  obtain ⟨x₁, hx₁⟩ := hσ1
  obtain ⟨x₂, hx₂⟩ := hσ2
  let M : ℝ := max (|x₁| + 1) (|x₂| + 1)
  have hM : 1 ≤ M := le_max_of_le_left (by linarith [abs_nonneg x₁])
  have hc10 : ∀ᶠ i in l, ∃ e₀ : ℝ,
      (σ * g₁ i) • ((0 : ℝ) : OnePoint ℝ) = (e₀ : OnePoint ℝ) ∧ |e₀| ≤ M := by
    have hlim : Tendsto (fun i ↦ (σ * g₁ i) • ((0 : ℝ) : OnePoint ℝ)) l (𝓝 (x₁ : OnePoint ℝ)) := by
      rw [← hx₁, ← pslOnePointHomeomorph_apply]
      exact (((pslOnePointHomeomorph σ).continuous.tendsto ξ₁).comp hg10).congr fun i ↦ by
        simp [mul_smul]
    filter_upwards [hlim.eventually onePoint_nhds_bdd] with i ⟨e₀, he₀, hlt⟩
    exact ⟨e₀, he₀, hlt.le.trans (le_max_left _ _)⟩
  have hc1i : ∀ᶠ i in l, ∃ e₁ : ℝ,
      (σ * g₁ i) • (∞ : OnePoint ℝ) = (e₁ : OnePoint ℝ) ∧ |e₁| ≤ M := by
    have hlim : Tendsto (fun i ↦ (σ * g₁ i) • (∞ : OnePoint ℝ)) l (𝓝 (x₂ : OnePoint ℝ)) := by
      rw [← hx₂, ← pslOnePointHomeomorph_apply]
      exact (((pslOnePointHomeomorph σ).continuous.tendsto ξ₂).comp hg1i).congr fun i ↦ by
        simp [mul_smul]
    filter_upwards [hlim.eventually onePoint_nhds_bdd] with i ⟨e₁, he₁, hlt⟩
    exact ⟨e₁, he₁, hlt.le.trans (le_max_right _ _)⟩
  intro R
  let B : ℝ := max (4 * M) (16 * M * Real.cosh (max R 0))
  have hB : 4 * M ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  have hlim20 : Tendsto (fun i ↦ (σ * g₂ i) • ((0 : ℝ) : OnePoint ℝ)) l (𝓝 (∞ : OnePoint ℝ)) := by
    rw [← hσ, ← pslOnePointHomeomorph_apply]
    exact (((pslOnePointHomeomorph σ).continuous.tendsto ξ₀).comp hg20).congr fun i ↦ by
      simp [mul_smul]
  have hlim2i : Tendsto (fun i ↦ (σ * g₂ i) • (∞ : OnePoint ℝ)) l (𝓝 (∞ : OnePoint ℝ)) := by
    nth_rw 2 [← hσ]
    rw [← pslOnePointHomeomorph_apply]
    exact (((pslOnePointHomeomorph σ).continuous.tendsto ξ₀).comp hg2i).congr fun i ↦ by
      simp [mul_smul]
  filter_upwards [hc10, hc1i, hlim20.eventually (onePoint_nhds_infty (R := B)),
    hlim2i.eventually (onePoint_nhds_infty (R := B))] with i ⟨e₀, he₀, hle₀⟩ ⟨e₁, he₁, hle₁⟩
    hb20 hb2i p₁ hp₁ p₂ hp₂
  have hσp₁ : σ • p₁ ∈ Set.range (geodesicLine (σ * g₁ i)) := by
    rw [← smul_range_geodesicLine]; exact Set.smul_mem_smul_set hp₁
  have hσp₂ : σ • p₂ ∈ Set.range (geodesicLine (σ * g₂ i)) := by
    rw [← smul_range_geodesicLine]; exact Set.smul_mem_smul_set hp₂
  have hn₁ : ‖((σ • p₁ : ℍ) : ℂ)‖ ≤ 2 * M :=
    norm_le_of_endpoints_le he₀ he₁ hle₀ hle₁ hσp₁
  have hn₂ : B ≤ ‖((σ • p₂ : ℍ) : ℂ)‖ :=
    norm_ge_of_endpoints_ge hB0
      (hb20.imp id fun ⟨y, hy, hlt⟩ ↦ ⟨y, hy, hlt.le⟩)
      (hb2i.imp id fun ⟨y, hy, hlt⟩ ↦ ⟨y, hy, hlt.le⟩) hσp₂
  have him₁ : (σ • p₁ : ℍ).im ≤ 2 * M :=
    (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hn₁)
  have him₂ : (σ • p₂ : ℍ).im ≤ ‖((σ • p₂ : ℍ) : ℂ)‖ :=
    (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have hdiff : ‖((σ • p₂ : ℍ) : ℂ)‖ / 2 ≤ dist ((σ • p₁ : ℍ) : ℂ) ((σ • p₂ : ℍ) : ℂ) := by
    rw [Complex.dist_eq]
    calc ‖((σ • p₂ : ℍ) : ℂ)‖ / 2
        = ‖((σ • p₂ : ℍ) : ℂ)‖ - ‖((σ • p₂ : ℍ) : ℂ)‖ / 2 := by ring
      _ ≤ ‖((σ • p₂ : ℍ) : ℂ)‖ - 2 * M := by linarith
      _ ≤ ‖((σ • p₂ : ℍ) : ℂ)‖ - ‖((σ • p₁ : ℍ) : ℂ)‖ := by linarith
      _ ≤ ‖((σ • p₂ : ℍ) : ℂ) - ((σ • p₁ : ℍ) : ℂ)‖ := norm_sub_norm_le _ _
      _ = ‖((σ • p₁ : ℍ) : ℂ) - ((σ • p₂ : ℍ) : ℂ)‖ := norm_sub_rev _ _
  have hcosh : Real.cosh (max R 0) ≤ Real.cosh (dist p₁ p₂) := by
    rw [← (isometry_smul ℍ σ).dist_eq p₁ p₂, UpperHalfPlane.cosh_dist]
    have hp₁pos : 0 < (σ • p₁ : ℍ).im := (σ • p₁).im_pos
    have hp₂pos : 0 < (σ • p₂ : ℍ).im := (σ • p₂).im_pos
    have hn₂pos : 0 < ‖((σ • p₂ : ℍ) : ℂ)‖ := lt_of_lt_of_le (by linarith) hn₂
    have hnum : (‖((σ • p₂ : ℍ) : ℂ)‖ / 2) ^ 2 ≤
        dist ((σ • p₁ : ℍ) : ℂ) ((σ • p₂ : ℍ) : ℂ) ^ 2 := by nlinarith
    have hden : 0 < 2 * (σ • p₁ : ℍ).im * (σ • p₂ : ℍ).im := by positivity
    have hden_le : 2 * (σ • p₁ : ℍ).im * (σ • p₂ : ℍ).im ≤
        2 * (2 * M) * ‖((σ • p₂ : ℍ) : ℂ)‖ := by
      gcongr
    have hratio : Real.cosh (max R 0) ≤
        (‖((σ • p₂ : ℍ) : ℂ)‖ / 2) ^ 2 / (2 * (2 * M) * ‖((σ • p₂ : ℍ) : ℂ)‖) := by
      have heq : (‖((σ • p₂ : ℍ) : ℂ)‖ / 2) ^ 2 / (2 * (2 * M) * ‖((σ • p₂ : ℍ) : ℂ)‖) =
          ‖((σ • p₂ : ℍ) : ℂ)‖ / (16 * M) := by field_simp; ring
      rw [heq, le_div_iff₀ (by positivity)]
      exact ((mul_comm _ _).le.trans (le_max_right (4 * M) _)).trans hn₂
    calc Real.cosh (max R 0)
        ≤ (‖((σ • p₂ : ℍ) : ℂ)‖ / 2) ^ 2 / (2 * (2 * M) * ‖((σ • p₂ : ℍ) : ℂ)‖) := hratio
      _ ≤ dist ((σ • p₁ : ℍ) : ℂ) ((σ • p₂ : ℍ) : ℂ) ^ 2 /
          (2 * (σ • p₁ : ℍ).im * (σ • p₂ : ℍ).im) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden_le
      _ ≤ 1 + dist ((σ • p₁ : ℍ) : ℂ) ((σ • p₂ : ℍ) : ℂ) ^ 2 /
          (2 * (σ • p₁ : ℍ).im * (σ • p₂ : ℍ).im) := by linarith
  have hle := Real.cosh_le_cosh.mp hcosh
  rw [abs_of_nonneg (le_max_right R 0), abs_of_nonneg dist_nonneg] at hle
  exact (le_max_left R 0).trans hle

end SeparatedGeodesics

section CrossRatioAngleBounds

private lemma geodesicAxisUnorientedAngle_eq_geodesicAngle {g₁ g₂ : PSL(2, ℝ)}
    {hg₁ : IsHyperbolic g₁} {hg₂ : IsHyperbolic g₂} {t₁ t₂ : ℝ}
    (hinter : geodesicLine (hyperbolicAxis hg₁) t₁ = geodesicLine (hyperbolicAxis hg₂) t₂)
    (hne : Set.range (geodesicLine (hyperbolicAxis hg₁)) ≠
      Set.range (geodesicLine (hyperbolicAxis hg₂))) :
    geodesicAxisUnorientedAngle g₁ g₂ =
      geodesicAngle (hyperbolicAxis hg₁ * ↑(Matrix.SpecialLinearGroup.dilation t₁))
        (hyperbolicAxis hg₂ * ↑(Matrix.SpecialLinearGroup.dilation t₂)) := by
  let p₁ : PSL(2, ℝ) := hyperbolicAxis hg₁ * ↑(Matrix.SpecialLinearGroup.dilation t₁)
  let p₂ : PSL(2, ℝ) := hyperbolicAxis hg₂ * ↑(Matrix.SpecialLinearGroup.dilation t₂)
  have hinter' : AxesIntersect g₁ g₂ :=
    (Fuchsian.axesIntersect_iff hg₁ hg₂).mpr ⟨hne, _, ⟨t₁, rfl⟩, ⟨t₂, hinter.symm⟩⟩
  have hmem₁ := geodesicAxisUnorientedAngle_mem_Ioo hinter'
  have hmem₂_ge : 0 ≤ geodesicAngle p₁ p₂ := geodesicAngle_nonneg p₁ p₂
  have hmem₂_le : geodesicAngle p₁ p₂ ≤ π := geodesicAngle_le_pi p₁ p₂
  refine Real.injOn_cos ⟨hmem₁.1.le, hmem₁.2.le⟩ ⟨hmem₂_ge, hmem₂_le⟩ ?_
  have hsin_sq : Real.sin (geodesicAxisUnorientedAngle g₁ g₂) ^ 2 =
      Real.sin (geodesicAngle p₁ p₂) ^ 2 := by
    obtain ⟨A₁, hA₁⟩ := QuotientGroup.mk_surjective g₁
    obtain ⟨A₂, hA₂⟩ := QuotientGroup.mk_surjective g₂
    subst hA₁ hA₂
    rw [sin_sq_geodesicAxisUnorientedAngle_eq_commutator_trace hinter',
      UpperHalfPlane.sin_sq_geodesicAngle_eq_commutator_trace hg₁ hg₂ hinter,
      pslCommutatorTrace_mk, pslTraceSq_mk, pslTraceSq_mk]
  have hp0 : geodesicLine p₁ 0 = geodesicLine p₂ 0 := by
    dsimp [p₁, p₂]; rw [geodesicLine_mul_dilation, geodesicLine_mul_dilation, add_zero, add_zero]
    exact hinter
  have hp0' : p₁ • UpperHalfPlane.I = p₂ • UpperHalfPlane.I := by
    simpa [← geodesicLine_zero] using hp0
  obtain ⟨k, hkp₂, hrot⟩ : ∃ φ : ℝ, |φ| ≤ π / 2 ∧
      p₁⁻¹ * p₂ = ↑(Matrix.SpecialLinearGroup.rotation φ) := by
    have hkI : (p₁⁻¹ * p₂) • UpperHalfPlane.I = UpperHalfPlane.I := by
      rw [mul_smul, ← hp0', inv_smul_smul]
    obtain ⟨φ₀, hφ₀⟩ := Matrix.ProjectiveSpecialLinearGroup.exists_rotation_eq_of_smul_I_eq_I hkI
    let m : ℤ := round (φ₀ / π)
    let φ := φ₀ - m * π
    have hm : |φ₀ / π - m| ≤ 1 / 2 := by
      simpa [m] using abs_sub_round (φ₀ / π)
    have hφ_le : |φ| ≤ π / 2 := by
      have : |φ| = π * |φ₀ / π - m| := by
        rw [show φ = π * (φ₀ / π - m) by dsimp [φ]; field_simp [Real.pi_ne_zero],
          abs_mul, abs_of_pos Real.pi_pos]
      rw [this]; nlinarith [Real.pi_pos]
    have hrot_eq : (↑(Matrix.SpecialLinearGroup.rotation φ₀) : PSL(2, ℝ)) =
        ↑(Matrix.SpecialLinearGroup.rotation φ) := by
      have hadd : Matrix.SpecialLinearGroup.rotation φ₀ =
          Matrix.SpecialLinearGroup.rotation φ * Matrix.SpecialLinearGroup.rotation (m * π) := by
        rw [← Matrix.SpecialLinearGroup.rotation_add, show φ + (m : ℝ) * π = φ₀ by dsimp [φ]; ring]
      have hmp : (↑(Matrix.SpecialLinearGroup.rotation ((m : ℝ) * π)) : PSL(2, ℝ)) = 1 := by
        have hm2 : ∃ k : ℤ, m = 2 * k ∨ m = 2 * k + 1 := Int.even_or_odd' m
        rcases hm2 with ⟨k, hk | hk⟩ <;> rw [hk]
        · have hsin0 : Real.sin (2 * (k : ℝ) * π) = 0 := by
            simpa [Int.cast_mul, Int.cast_ofNat] using Real.sin_int_mul_pi (2 * k)
          have hcos1 : Real.cos (2 * (k : ℝ) * π) = 1 := by
            rw [show 2 * (k : ℝ) * π = (k : ℝ) * (2 * π) by ring]
            exact Real.cos_int_mul_two_pi k
          have : Matrix.SpecialLinearGroup.rotation (((2 * k : ℤ) : ℝ) * π) = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Matrix.SpecialLinearGroup.coe_rotation, hsin0, hcos1]
          rw [this, QuotientGroup.mk_one]
        · have hsin0 : Real.sin ((2 * (k : ℝ) + 1) * π) = 0 := by
            simpa [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using
              Real.sin_int_mul_pi (2 * k + 1)
          have hcos1 : Real.cos ((2 * (k : ℝ) + 1) * π) = -1 := by
            rw [show (2 * (k : ℝ) + 1) * π = (k : ℝ) * (2 * π) + π by ring,
              Real.cos_add_pi, Real.cos_int_mul_two_pi]
          have : Matrix.SpecialLinearGroup.rotation (((2 * k + 1 : ℤ) : ℝ) * π) = -1 := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Matrix.SpecialLinearGroup.coe_rotation, hsin0, hcos1]
          rw [this, Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one]
      rw [hadd, QuotientGroup.mk_mul, hmp, mul_one]
    exact ⟨φ, hφ_le, hφ₀.trans hrot_eq⟩
  have hgang : geodesicAngle p₁ p₂ = 2 * |k| := by
    have h1r : geodesicLine (1 : PSL(2, ℝ)) 0 =
        geodesicLine (↑(Matrix.SpecialLinearGroup.rotation k) : PSL(2, ℝ)) 0 := by
      rw [← hrot, geodesicLine_zero, geodesicLine_zero, one_smul, mul_smul, ← hp0', inv_smul_smul]
    rw [show p₂ = p₁ * ↑(Matrix.SpecialLinearGroup.rotation k) by rw [← hrot]; group,
      ← mul_one p₁, mul_assoc p₁ 1 _, one_mul, geodesicAngle_mul p₁ 1 _ h1r,
      geodesicAngle_one_rotation hkp₂]
  have hcos_p : Real.cos (geodesicAngle p₁ p₂) = Real.cos (2 * k) := by
    rw [hgang]
    rcases abs_choice k with h | h <;> rw [h]
    simp [Real.cos_neg]
  have hcos_ax : Real.cos (geodesicAxisUnorientedAngle g₁ g₂) = Real.cos (2 * k) := by
    set ℓ₁ := TauCeti.UpperHalfPlane.translationLength hg₁
    set ℓ₂ := TauCeti.UpperHalfPlane.translationLength hg₂
    have hg1_conj : p₁⁻¹ * g₁ * p₁ =
        ((Matrix.SpecialLinearGroup.dilation ℓ₁ : SL(2, ℝ)) : PSL(2, ℝ)) := by
      have h1 : (hyperbolicAxis hg₁)⁻¹ * g₁ * hyperbolicAxis hg₁ =
          ((Matrix.SpecialLinearGroup.dilation ℓ₁ : SL(2, ℝ)) : PSL(2, ℝ)) := by
        have h1' := congrArg (fun x ↦ (hyperbolicAxis hg₁)⁻¹ * x * hyperbolicAxis hg₁)
          (eq_conj_dilation_translationLength hg₁)
        simpa [mul_assoc] using h1'
      calc p₁⁻¹ * g₁ * p₁ = (↑(Matrix.SpecialLinearGroup.dilation t₁))⁻¹ *
            ((hyperbolicAxis hg₁)⁻¹ * g₁ * hyperbolicAxis hg₁) *
            ↑(Matrix.SpecialLinearGroup.dilation t₁) := by dsimp [p₁]; group
        _ = (↑(Matrix.SpecialLinearGroup.dilation t₁))⁻¹ *
            ↑(Matrix.SpecialLinearGroup.dilation ℓ₁) *
            ↑(Matrix.SpecialLinearGroup.dilation t₁) := by rw [h1]
        _ = ↑(Matrix.SpecialLinearGroup.dilation ℓ₁) := by
            rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
              Matrix.SpecialLinearGroup.dilation_inv, ← Matrix.SpecialLinearGroup.dilation_add,
              ← Matrix.SpecialLinearGroup.dilation_add]
            congr 2; ring
    have hg2_conj : p₁⁻¹ * g₂ * p₁ =
        (↑(Matrix.SpecialLinearGroup.rotation k) : PSL(2, ℝ)) *
          ((Matrix.SpecialLinearGroup.dilation ℓ₂ : SL(2, ℝ)) : PSL(2, ℝ)) *
          (↑(Matrix.SpecialLinearGroup.rotation k) : PSL(2, ℝ))⁻¹ := by
      have h2 : (hyperbolicAxis hg₂)⁻¹ * g₂ * hyperbolicAxis hg₂ =
          ((Matrix.SpecialLinearGroup.dilation ℓ₂ : SL(2, ℝ)) : PSL(2, ℝ)) := by
        have h2' := congrArg (fun x ↦ (hyperbolicAxis hg₂)⁻¹ * x * hyperbolicAxis hg₂)
          (eq_conj_dilation_translationLength hg₂)
        simpa [mul_assoc] using h2'
      have hp2_eq : p₁⁻¹ * p₂ = ↑(Matrix.SpecialLinearGroup.rotation k) := hrot
      have hp2_conj : p₂⁻¹ * g₂ * p₂ = ↑(Matrix.SpecialLinearGroup.dilation ℓ₂) := by
        calc p₂⁻¹ * g₂ * p₂ = (↑(Matrix.SpecialLinearGroup.dilation t₂))⁻¹ *
              ((hyperbolicAxis hg₂)⁻¹ * g₂ * hyperbolicAxis hg₂) *
              ↑(Matrix.SpecialLinearGroup.dilation t₂) := by dsimp [p₂]; group
          _ = (↑(Matrix.SpecialLinearGroup.dilation t₂))⁻¹ *
              ↑(Matrix.SpecialLinearGroup.dilation ℓ₂) *
              ↑(Matrix.SpecialLinearGroup.dilation t₂) := by rw [h2]
          _ = ↑(Matrix.SpecialLinearGroup.dilation ℓ₂) := by
              rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
                Matrix.SpecialLinearGroup.dilation_inv, ← Matrix.SpecialLinearGroup.dilation_add,
                ← Matrix.SpecialLinearGroup.dilation_add]
              congr 2; ring
      calc p₁⁻¹ * g₂ * p₁ = (p₁⁻¹ * p₂) * (p₂⁻¹ * g₂ * p₂) * (p₁⁻¹ * p₂)⁻¹ := by group
        _ = _ := by rw [hp2_eq, hp2_conj]
    have hmul : pslTraceSq (g₁ * g₂) = (2 * Real.cosh (ℓ₁ / 2) * Real.cosh (ℓ₂ / 2) +
        2 * Real.sinh (ℓ₁ / 2) * Real.sinh (ℓ₂ / 2) * Real.cos (2 * k)) ^ 2 := by
      rw [← pslTraceSq_conj p₁⁻¹ (g₁ * g₂), inv_inv,
        show p₁⁻¹ * (g₁ * g₂) * p₁ = (p₁⁻¹ * g₁ * p₁) * (p₁⁻¹ * g₂ * p₁) by group,
        hg1_conj, hg2_conj, show (↑(Matrix.SpecialLinearGroup.rotation k) : PSL(2, ℝ))⁻¹ =
          ↑(Matrix.SpecialLinearGroup.rotation (-k)) by
          rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.rotation_inv],
        ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, pslTraceSq_mk]
      have : Matrix.trace (↑(Matrix.SpecialLinearGroup.dilation ℓ₁ *
          (Matrix.SpecialLinearGroup.rotation k * Matrix.SpecialLinearGroup.dilation ℓ₂ *
            Matrix.SpecialLinearGroup.rotation (-k))) : Matrix (Fin 2) (Fin 2) ℝ) =
          2 * Real.cosh (ℓ₁ / 2) * Real.cosh (ℓ₂ / 2) +
          2 * Real.sinh (ℓ₁ / 2) * Real.sinh (ℓ₂ / 2) * Real.cos (2 * k) := by
        have he₁ : Real.exp (ℓ₁ / 2) = Real.cosh (ℓ₁ / 2) + Real.sinh (ℓ₁ / 2) := by
          rw [Real.cosh_eq, Real.sinh_eq]; ring
        have he₁' : Real.exp (-(ℓ₁ / 2)) = Real.cosh (ℓ₁ / 2) - Real.sinh (ℓ₁ / 2) := by
          rw [Real.cosh_eq, Real.sinh_eq]; ring
        have he₂ : Real.exp (ℓ₂ / 2) = Real.cosh (ℓ₂ / 2) + Real.sinh (ℓ₂ / 2) := by
          rw [Real.cosh_eq, Real.sinh_eq]; ring
        have he₂' : Real.exp (-(ℓ₂ / 2)) = Real.cosh (ℓ₂ / 2) - Real.sinh (ℓ₂ / 2) := by
          rw [Real.cosh_eq, Real.sinh_eq]; ring
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_dilation,
          Matrix.SpecialLinearGroup.coe_rotation, Matrix.trace_fin_two, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.isValue, Real.cos_neg, Real.sin_neg]
        rw [he₁, he₁', he₂, he₂', Real.cos_two_mul]
        ring_nf
        rw [show Real.sin k ^ 2 = 1 - Real.cos k ^ 2 by linarith [Real.sin_sq_add_cos_sq k]]
        ring
      rw [this]
    have hmuli : pslTraceSq (g₁ * g₂⁻¹) = (2 * Real.cosh (ℓ₁ / 2) * Real.cosh (ℓ₂ / 2) -
        2 * Real.sinh (ℓ₁ / 2) * Real.sinh (ℓ₂ / 2) * Real.cos (2 * k)) ^ 2 := by
      have hg2i_conj : p₁⁻¹ * g₂⁻¹ * p₁ =
          (↑(Matrix.SpecialLinearGroup.rotation k) : PSL(2, ℝ)) *
            ((Matrix.SpecialLinearGroup.dilation (-ℓ₂) : SL(2, ℝ)) : PSL(2, ℝ)) *
            (↑(Matrix.SpecialLinearGroup.rotation (-k)) : PSL(2, ℝ)) := by
        calc p₁⁻¹ * g₂⁻¹ * p₁ = (p₁⁻¹ * g₂ * p₁)⁻¹ := by group
          _ = (↑(Matrix.SpecialLinearGroup.rotation k) : PSL(2, ℝ)) *
              ((Matrix.SpecialLinearGroup.dilation (-ℓ₂) : SL(2, ℝ)) : PSL(2, ℝ)) *
              (↑(Matrix.SpecialLinearGroup.rotation (-k)) : PSL(2, ℝ)) := by
              rw [hg2_conj, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv,
                ← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv,
                ← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.rotation_inv, mul_assoc]
      rw [← pslTraceSq_conj p₁⁻¹ (g₁ * g₂⁻¹), inv_inv,
        show p₁⁻¹ * (g₁ * g₂⁻¹) * p₁ = (p₁⁻¹ * g₁ * p₁) * (p₁⁻¹ * g₂⁻¹ * p₁) by group,
        hg1_conj, hg2i_conj, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        ← QuotientGroup.mk_mul, pslTraceSq_mk]
      have : Matrix.trace (↑(Matrix.SpecialLinearGroup.dilation ℓ₁ *
          (Matrix.SpecialLinearGroup.rotation k * Matrix.SpecialLinearGroup.dilation (-ℓ₂) *
            Matrix.SpecialLinearGroup.rotation (-k))) : Matrix (Fin 2) (Fin 2) ℝ) =
          2 * Real.cosh (ℓ₁ / 2) * Real.cosh (ℓ₂ / 2) -
          2 * Real.sinh (ℓ₁ / 2) * Real.sinh (ℓ₂ / 2) * Real.cos (2 * k) := by
        have he₁ : Real.exp (ℓ₁ / 2) = Real.cosh (ℓ₁ / 2) + Real.sinh (ℓ₁ / 2) := by
          rw [Real.cosh_eq, Real.sinh_eq]; ring
        have he₁' : Real.exp (-(ℓ₁ / 2)) = Real.cosh (ℓ₁ / 2) - Real.sinh (ℓ₁ / 2) := by
          rw [Real.cosh_eq, Real.sinh_eq]; ring
        have he₂ : Real.exp ((-ℓ₂) / 2) = Real.cosh (ℓ₂ / 2) - Real.sinh (ℓ₂ / 2) := by
          rw [show (-ℓ₂) / 2 = -(ℓ₂ / 2) by ring, Real.cosh_eq, Real.sinh_eq]; ring
        have he₂' : Real.exp (-((-ℓ₂) / 2)) = Real.cosh (ℓ₂ / 2) + Real.sinh (ℓ₂ / 2) := by
          rw [show -((-ℓ₂) / 2) = ℓ₂ / 2 by ring, Real.cosh_eq, Real.sinh_eq]; ring
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_dilation,
          Matrix.SpecialLinearGroup.coe_rotation, Matrix.trace_fin_two, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.isValue, Real.cos_neg, Real.sin_neg]
        rw [he₁, he₁', he₂, he₂', Real.cos_two_mul]
        ring_nf
        rw [show Real.sin k ^ 2 = 1 - Real.cos k ^ 2 by linarith [Real.sin_sq_add_cos_sq k]]
        ring
      rw [this]
    have hc₁ : 0 < Real.cosh (ℓ₁ / 2) := Real.cosh_pos _
    have hc₂ : 0 < Real.cosh (ℓ₂ / 2) := Real.cosh_pos _
    have hs₁ : 0 < Real.sinh (ℓ₁ / 2) :=
      Real.sinh_pos_iff.mpr (half_pos (TauCeti.UpperHalfPlane.translationLength_pos hg₁))
    have hs₂ : 0 < Real.sinh (ℓ₂ / 2) :=
      Real.sinh_pos_iff.mpr (half_pos (TauCeti.UpperHalfPlane.translationLength_pos hg₂))
    have hsqrt : Real.sqrt (pslTraceSq g₁ * pslTraceSq g₂ *
        (pslTraceSq g₁ - 4) * (pslTraceSq g₂ - 4)) =
        16 * Real.cosh (ℓ₁ / 2) * Real.cosh (ℓ₂ / 2) * Real.sinh (ℓ₁ / 2) * Real.sinh (ℓ₂ / 2) := by
      rw [pslTraceSq_sub_four_eq_four_mul_sinh_sq_half_translationLength hg₁,
        pslTraceSq_sub_four_eq_four_mul_sinh_sq_half_translationLength hg₂,
        pslTraceSq_eq_four_mul_cosh_sq_half_translationLength hg₁,
        pslTraceSq_eq_four_mul_cosh_sq_half_translationLength hg₂,
        show (4 * Real.cosh (ℓ₁ / 2) ^ 2) * (4 * Real.cosh (ℓ₂ / 2) ^ 2) *
          (4 * Real.sinh (ℓ₁ / 2) ^ 2) * (4 * Real.sinh (ℓ₂ / 2) ^ 2) =
          (16 * Real.cosh (ℓ₁ / 2) * Real.cosh (ℓ₂ / 2) * Real.sinh (ℓ₁ / 2) *
            Real.sinh (ℓ₂ / 2)) ^ 2 by dsimp [ℓ₁, ℓ₂]; ring, Real.sqrt_sq (by positivity)]
    rw [cos_geodesicAxisUnorientedAngle_eq_traceSq_diff hinter', hmul, hmuli, hsqrt]
    have hpos : 16 * Real.cosh (ℓ₁ / 2) * Real.cosh (ℓ₂ / 2) *
        Real.sinh (ℓ₁ / 2) * Real.sinh (ℓ₂ / 2) ≠ 0 := by positivity
    field_simp; ring
  rw [hcos_ax, hcos_p]

/-- Cross-ratio modulus formula in terms of `geodesicAxisUnorientedAngle`. -/
theorem norm_crossRatio_geodesicAxisUnorientedAngle_eq_tan_sq {g₁ g₂ : PSL(2, ℝ)}
    {hg₁ : IsHyperbolic g₁} {hg₂ : IsHyperbolic g₂} (hinter : AxesIntersect g₁ g₂) :
    let h₁ := hyperbolicAxis hg₁
    let h₂ := hyperbolicAxis hg₂
    let z₁ : ℂ := onePointCayleyEquiv (h₁ • (∞ : OnePoint ℝ))
    let w₁ : ℂ := onePointCayleyEquiv (h₁ • ((0 : ℝ) : OnePoint ℝ))
    let z₂ : ℂ := onePointCayleyEquiv (h₂ • (∞ : OnePoint ℝ))
    let w₂ : ℂ := onePointCayleyEquiv (h₂ • ((0 : ℝ) : OnePoint ℝ))
    ‖((z₂ - z₁) * (w₂ - w₁)) / ((z₂ - w₁) * (w₂ - z₁))‖ =
      Real.tan (geodesicAxisUnorientedAngle g₁ g₂ / 2) ^ 2 := by
  obtain ⟨_, _, hne, z, ⟨t₁, hz₁⟩, ⟨t₂, hz₂⟩⟩ := (Fuchsian.axesIntersect_def _ _).mp hinter
  have heq : geodesicLine (hyperbolicAxis hg₁) t₁ = geodesicLine (hyperbolicAxis hg₂) t₂ :=
    hz₁.trans hz₂.symm
  have hcr := UpperHalfPlane.norm_crossRatio_geodesic_endpoints_eq_tan_sq heq hne
  rw [geodesicAxisUnorientedAngle_eq_geodesicAngle heq hne]
  exact hcr.2.2.2.2

private lemma two_mul_arctan_le_of_tan_sq_ge {θ c : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (hc : 0 < c)
    (hle : c ^ 2 ≤ Real.tan (θ / 2) ^ 2) :
    2 * Real.arctan c ≤ θ := by
  have htan_pos : 0 < Real.tan (θ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hθ.1) (by linarith [hθ.2])
  have hle' : c ≤ Real.tan (θ / 2) := (sq_le_sq₀ hc.le htan_pos.le).mp hle
  have harc : Real.arctan c ≤ θ / 2 := by
    calc Real.arctan c ≤ Real.arctan (Real.tan (θ / 2)) := Real.arctan_mono hle'
      _ = θ / 2 := Real.arctan_tan (x := θ / 2) (by linarith [hθ.1, Real.pi_pos])
          (by linarith [hθ.2])
  linarith

private lemma le_pi_sub_two_mul_arctan_of_tan_sq_le {θ c : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (hc : 0 < c)
    (hle : Real.tan (θ / 2) ^ 2 ≤ (1 / c) ^ 2) :
    θ ≤ π - 2 * Real.arctan c := by
  have htan_pos : 0 < Real.tan (θ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hθ.1) (by linarith [hθ.2])
  have hle' : Real.tan (θ / 2) ≤ 1 / c := (sq_le_sq₀ htan_pos.le (by positivity)).mp hle
  have htan_sub : c ≤ Real.tan (π / 2 - θ / 2) := by
    rw [Real.tan_pi_div_two_sub, ← one_div]
    have h' := one_div_le_one_div_of_le htan_pos hle'
    rwa [one_div_one_div] at h'
  have harc : Real.arctan c ≤ π / 2 - θ / 2 := by
    calc Real.arctan c ≤ Real.arctan (Real.tan (π / 2 - θ / 2)) := Real.arctan_mono htan_sub
      _ = π / 2 - θ / 2 := Real.arctan_tan (x := π / 2 - θ / 2) (by linarith [hθ.2, Real.pi_pos])
          (by linarith [hθ.1])
  linarith

/-- Lower bound on `geodesicAxisUnorientedAngle` when same-orientation Cayley endpoints are
separated by at least `δ > 0`. -/
theorem le_geodesicAxisUnorientedAngle_of_endpoints_sep {g₁ g₂ : PSL(2, ℝ)}
    {hg₁ : IsHyperbolic g₁} {hg₂ : IsHyperbolic g₂} (hinter : AxesIntersect g₁ g₂)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep₁ : δ ≤ ‖(onePointCayleyEquiv (hyperbolicAxis hg₂ • (∞ : OnePoint ℝ)) : ℂ) -
        (onePointCayleyEquiv (hyperbolicAxis hg₁ • (∞ : OnePoint ℝ)) : ℂ)‖)
    (hsep₂ : δ ≤ ‖(onePointCayleyEquiv (hyperbolicAxis hg₂ • ((0 : ℝ) : OnePoint ℝ)) : ℂ) -
        (onePointCayleyEquiv (hyperbolicAxis hg₁ • ((0 : ℝ) : OnePoint ℝ)) : ℂ)‖) :
    2 * Real.arctan (δ / 2) ≤ geodesicAxisUnorientedAngle g₁ g₂ := by
  have hcr := norm_crossRatio_geodesicAxisUnorientedAngle_eq_tan_sq (hg₁ := hg₁) (hg₂ := hg₂)
    hinter
  have hmem := geodesicAxisUnorientedAngle_mem_Ioo hinter
  let z₁ : ℂ := onePointCayleyEquiv (hyperbolicAxis hg₁ • (∞ : OnePoint ℝ))
  let w₁ : ℂ := onePointCayleyEquiv (hyperbolicAxis hg₁ • ((0 : ℝ) : OnePoint ℝ))
  let z₂ : ℂ := onePointCayleyEquiv (hyperbolicAxis hg₂ • (∞ : OnePoint ℝ))
  let w₂ : ℂ := onePointCayleyEquiv (hyperbolicAxis hg₂ • ((0 : ℝ) : OnePoint ℝ))
  have hbd : ∀ a b : OnePoint ℝ,
      ‖(onePointCayleyEquiv a : ℂ) - (onePointCayleyEquiv b : ℂ)‖ ≤ 2 := fun a b ↦ by
    calc ‖(onePointCayleyEquiv a : ℂ) - (onePointCayleyEquiv b : ℂ)‖
        ≤ ‖(onePointCayleyEquiv a : ℂ)‖ + ‖(onePointCayleyEquiv b : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by simp
      _ = 2 := by norm_num
  have hd₁ : ‖z₂ - w₁‖ ≤ 2 := hbd _ _
  have hd₂ : ‖w₂ - z₁‖ ≤ 2 := hbd _ _
  have hden_pos : 0 < ‖z₂ - w₁‖ * ‖w₂ - z₁‖ := by
    have h1 : 0 < ‖(z₂ - w₁) * (w₂ - z₁)‖ := by
      by_contra h0
      have heq : ‖(z₂ - w₁) * (w₂ - z₁)‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
      have htan : Real.tan (geodesicAxisUnorientedAngle g₁ g₂ / 2) ^ 2 = 0 := by
        rw [← hcr, norm_div, norm_mul, heq, div_zero]
      have h0' : Real.tan (geodesicAxisUnorientedAngle g₁ g₂ / 2) = 0 := sq_eq_zero_iff.mp htan
      exact (Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hmem.1) (by linarith [hmem.2])).ne' h0'
    rwa [norm_mul] at h1
  have htan_ge : (δ / 2) ^ 2 ≤ Real.tan (geodesicAxisUnorientedAngle g₁ g₂ / 2) ^ 2 := by
    rw [← hcr, norm_div, norm_mul, norm_mul]
    calc (δ / 2) ^ 2 = (δ * δ) / (2 * 2) := by ring
      _ ≤ (‖z₂ - z₁‖ * ‖w₂ - w₁‖) / (‖z₂ - w₁‖ * ‖w₂ - z₁‖) := by
          apply div_le_div₀ (by positivity) (by gcongr) hden_pos (by gcongr)
  exact two_mul_arctan_le_of_tan_sq_ge hmem (by positivity) htan_ge

/-- Upper bound on `geodesicAxisUnorientedAngle` (away from `π`) when opposite-orientation Cayley
endpoints are separated by at least `δ > 0`. -/
theorem geodesicAxisUnorientedAngle_le_of_endpoints_sep {g₁ g₂ : PSL(2, ℝ)}
    {hg₁ : IsHyperbolic g₁} {hg₂ : IsHyperbolic g₂} (hinter : AxesIntersect g₁ g₂)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep₁ : δ ≤ ‖(onePointCayleyEquiv (hyperbolicAxis hg₂ • (∞ : OnePoint ℝ)) : ℂ) -
        (onePointCayleyEquiv (hyperbolicAxis hg₁ • ((0 : ℝ) : OnePoint ℝ)) : ℂ)‖)
    (hsep₂ : δ ≤ ‖(onePointCayleyEquiv (hyperbolicAxis hg₂ • ((0 : ℝ) : OnePoint ℝ)) : ℂ) -
        (onePointCayleyEquiv (hyperbolicAxis hg₁ • (∞ : OnePoint ℝ)) : ℂ)‖) :
    geodesicAxisUnorientedAngle g₁ g₂ ≤ π - 2 * Real.arctan (δ / 2) := by
  have hcr := norm_crossRatio_geodesicAxisUnorientedAngle_eq_tan_sq (hg₁ := hg₁) (hg₂ := hg₂)
    hinter
  have hmem := geodesicAxisUnorientedAngle_mem_Ioo hinter
  let z₁ : ℂ := onePointCayleyEquiv (hyperbolicAxis hg₁ • (∞ : OnePoint ℝ))
  let w₁ : ℂ := onePointCayleyEquiv (hyperbolicAxis hg₁ • ((0 : ℝ) : OnePoint ℝ))
  let z₂ : ℂ := onePointCayleyEquiv (hyperbolicAxis hg₂ • (∞ : OnePoint ℝ))
  let w₂ : ℂ := onePointCayleyEquiv (hyperbolicAxis hg₂ • ((0 : ℝ) : OnePoint ℝ))
  have hbd : ∀ a b : OnePoint ℝ,
      ‖(onePointCayleyEquiv a : ℂ) - (onePointCayleyEquiv b : ℂ)‖ ≤ 2 := fun a b ↦ by
    calc ‖(onePointCayleyEquiv a : ℂ) - (onePointCayleyEquiv b : ℂ)‖
        ≤ ‖(onePointCayleyEquiv a : ℂ)‖ + ‖(onePointCayleyEquiv b : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by simp
      _ = 2 := by norm_num
  have hn₁ : ‖z₂ - z₁‖ ≤ 2 := hbd _ _
  have hn₂ : ‖w₂ - w₁‖ ≤ 2 := hbd _ _
  have htan_le : Real.tan (geodesicAxisUnorientedAngle g₁ g₂ / 2) ^ 2 ≤ (1 / (δ / 2)) ^ 2 := by
    rw [← hcr, norm_div, norm_mul, norm_mul]
    calc (‖z₂ - z₁‖ * ‖w₂ - w₁‖) / (‖z₂ - w₁‖ * ‖w₂ - z₁‖)
        ≤ (2 * 2) / (δ * δ) := by
          apply div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
      _ = (1 / (δ / 2)) ^ 2 := by ring
  exact le_pi_sub_two_mul_arctan_of_tan_sq_le hmem (by positivity) htan_le

/-- Convergence of `geodesicAxisUnorientedAngle (g₁ i) (g₂ i)` to `0` when one endpoint of
`hyperbolicAxis (hg₂ i)` converges to the matching endpoint of `hyperbolicAxis (hg₁ i)` while the
opposite pairs remain uniformly separated. -/
theorem tendsto_geodesicAxisUnorientedAngle_zero_of_endpoints_tendsto {ι : Type*} {l : Filter ι}
    {g₁ g₂ : ι → PSL(2, ℝ)} {hg₁ : ∀ i, IsHyperbolic (g₁ i)} {hg₂ : ∀ i, IsHyperbolic (g₂ i)}
    (hinter : ∀ i, AxesIntersect (g₁ i) (g₂ i))
    (hlim : Tendsto (fun i ↦
      ‖(onePointCayleyEquiv (hyperbolicAxis (hg₂ i) • (∞ : OnePoint ℝ)) : ℂ) -
        (onePointCayleyEquiv (hyperbolicAxis (hg₁ i) • (∞ : OnePoint ℝ)) : ℂ)‖ *
      ‖(onePointCayleyEquiv (hyperbolicAxis (hg₂ i) • ((0 : ℝ) : OnePoint ℝ)) : ℂ) -
        (onePointCayleyEquiv (hyperbolicAxis (hg₁ i) • ((0 : ℝ) : OnePoint ℝ)) : ℂ)‖) l (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ)
    (hsep₁ : ∀ᶠ i in l,
      δ ≤ ‖(onePointCayleyEquiv (hyperbolicAxis (hg₂ i) • (∞ : OnePoint ℝ)) : ℂ) -
        (onePointCayleyEquiv (hyperbolicAxis (hg₁ i) • ((0 : ℝ) : OnePoint ℝ)) : ℂ)‖)
    (hsep₂ : ∀ᶠ i in l,
      δ ≤ ‖(onePointCayleyEquiv (hyperbolicAxis (hg₂ i) • ((0 : ℝ) : OnePoint ℝ)) : ℂ) -
        (onePointCayleyEquiv (hyperbolicAxis (hg₁ i) • (∞ : OnePoint ℝ)) : ℂ)‖) :
    Tendsto (fun i ↦ geodesicAxisUnorientedAngle (g₁ i) (g₂ i)) l (𝓝 0) := by
  have htan_lim : Tendsto (fun i ↦ Real.tan (geodesicAxisUnorientedAngle (g₁ i) (g₂ i) / 2) ^ 2)
      l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i ↦ sq_nonneg _) ?_
      (by simpa only [zero_div] using hlim.div_const (δ * δ))
    filter_upwards [hsep₁, hsep₂] with i hs₁ hs₂
    rw [← norm_crossRatio_geodesicAxisUnorientedAngle_eq_tan_sq (hg₁ := hg₁ i) (hg₂ := hg₂ i)
      (hinter i), norm_div, norm_mul, norm_mul]
    exact div_le_div₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) le_rfl (mul_pos hδ hδ)
      (mul_le_mul hs₁ hs₂ hδ.le (norm_nonneg _))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε0 : 0 < min (ε / 2) (π / 4) := lt_min (half_pos hε) (by positivity)
  let t0 := Real.tan (min (ε / 2) (π / 4))
  have ht0 : 0 < t0 := Real.tan_pos_of_pos_of_lt_pi_div_two hε0
    (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]))
  filter_upwards [htan_lim.eventually (Iio_mem_nhds (sq_pos_of_pos ht0))] with i hi
  have hmem := geodesicAxisUnorientedAngle_mem_Ioo (hinter i)
  have htan_lt : Real.tan (geodesicAxisUnorientedAngle (g₁ i) (g₂ i) / 2) < t0 := by
    have hp : 0 < Real.tan (geodesicAxisUnorientedAngle (g₁ i) (g₂ i) / 2) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hmem.1) (by linarith [hmem.2])
    exact (sq_lt_sq₀ hp.le ht0.le).mp hi
  have harc : geodesicAxisUnorientedAngle (g₁ i) (g₂ i) / 2 < min (ε / 2) (π / 4) := by
    rw [← Real.arctan_tan (x := geodesicAxisUnorientedAngle (g₁ i) (g₂ i) / 2)
        (by linarith [hmem.1, Real.pi_pos]) (by linarith [hmem.2]),
      ← Real.arctan_tan (x := min (ε / 2) (π / 4)) (by linarith [Real.pi_pos])
        (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]))]
    exact Real.arctan_lt_arctan_iff.mpr htan_lt
  rw [Real.dist_eq, sub_zero, abs_of_pos hmem.1]
  linarith [min_le_left (ε / 2) (π / 4)]

/-- Convergence of `geodesicAxisUnorientedAngle (g₁ i) (g₂ i)` to `π` when one endpoint of
`hyperbolicAxis (hg₂ i)` converges to the opposite endpoint of `hyperbolicAxis (hg₁ i)` while the
matching pairs remain uniformly separated. -/
theorem tendsto_geodesicAxisUnorientedAngle_pi_of_endpoints_tendsto {ι : Type*} {l : Filter ι}
    {g₁ g₂ : ι → PSL(2, ℝ)} {hg₁ : ∀ i, IsHyperbolic (g₁ i)} {hg₂ : ∀ i, IsHyperbolic (g₂ i)}
    (hinter : ∀ i, AxesIntersect (g₁ i) (g₂ i))
    (hlim : Tendsto (fun i ↦
      ‖(onePointCayleyEquiv (hyperbolicAxis (hg₂ i) • (∞ : OnePoint ℝ)) : ℂ) -
        (onePointCayleyEquiv (hyperbolicAxis (hg₁ i) • ((0 : ℝ) : OnePoint ℝ)) : ℂ)‖ *
      ‖(onePointCayleyEquiv (hyperbolicAxis (hg₂ i) • ((0 : ℝ) : OnePoint ℝ)) : ℂ) -
        (onePointCayleyEquiv (hyperbolicAxis (hg₁ i) • (∞ : OnePoint ℝ)) : ℂ)‖) l (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ)
    (hsep₁ : ∀ᶠ i in l,
      δ ≤ ‖(onePointCayleyEquiv (hyperbolicAxis (hg₂ i) • (∞ : OnePoint ℝ)) : ℂ) -
        (onePointCayleyEquiv (hyperbolicAxis (hg₁ i) • (∞ : OnePoint ℝ)) : ℂ)‖)
    (hsep₂ : ∀ᶠ i in l,
      δ ≤ ‖(onePointCayleyEquiv (hyperbolicAxis (hg₂ i) • ((0 : ℝ) : OnePoint ℝ)) : ℂ) -
        (onePointCayleyEquiv (hyperbolicAxis (hg₁ i) • ((0 : ℝ) : OnePoint ℝ)) : ℂ)‖) :
    Tendsto (fun i ↦ geodesicAxisUnorientedAngle (g₁ i) (g₂ i)) l (𝓝 π) := by
  let hg₂i : ∀ i, IsHyperbolic (g₂ i)⁻¹ := fun i ↦ isHyperbolic_inv_iff.mpr (hg₂ i)
  have hinter' : ∀ i, AxesIntersect (g₁ i) (g₂ i)⁻¹ :=
    fun i ↦ (Fuchsian.axesIntersect_inv_right (g₁ i) (g₂ i)).mpr (hinter i)
  have hlim' : Tendsto (fun i ↦
      ‖(onePointCayleyEquiv (hyperbolicAxis (hg₂i i) • (∞ : OnePoint ℝ)) : ℂ) -
        (onePointCayleyEquiv (hyperbolicAxis (hg₁ i) • (∞ : OnePoint ℝ)) : ℂ)‖ *
      ‖(onePointCayleyEquiv (hyperbolicAxis (hg₂i i) • ((0 : ℝ) : OnePoint ℝ)) : ℂ) -
        (onePointCayleyEquiv (hyperbolicAxis (hg₁ i) • ((0 : ℝ) : OnePoint ℝ)) : ℂ)‖) l (𝓝 0) := by
    refine hlim.congr fun i ↦ ?_
    rw [hyperbolicAxis_smul_infty (hg₂i i), hyperbolicAxis_smul_zero (hg₂i i),
      attractingFixedPoint_inv (hg₂ i), repellingFixedPoint_inv (hg₂ i),
      ← hyperbolicAxis_smul_zero (hg₂ i), ← hyperbolicAxis_smul_infty (hg₂ i), mul_comm]
  have hsep₁' : ∀ᶠ i in l,
      δ ≤ ‖(onePointCayleyEquiv (hyperbolicAxis (hg₂i i) • (∞ : OnePoint ℝ)) : ℂ) -
        (onePointCayleyEquiv (hyperbolicAxis (hg₁ i) • ((0 : ℝ) : OnePoint ℝ)) : ℂ)‖ := by
    filter_upwards [hsep₂] with i hi
    rwa [hyperbolicAxis_smul_infty (hg₂i i), attractingFixedPoint_inv (hg₂ i),
      ← hyperbolicAxis_smul_zero (hg₂ i)]
  have hsep₂' : ∀ᶠ i in l,
      δ ≤ ‖(onePointCayleyEquiv (hyperbolicAxis (hg₂i i) • ((0 : ℝ) : OnePoint ℝ)) : ℂ) -
        (onePointCayleyEquiv (hyperbolicAxis (hg₁ i) • (∞ : OnePoint ℝ)) : ℂ)‖ := by
    filter_upwards [hsep₁] with i hi
    rwa [hyperbolicAxis_smul_zero (hg₂i i), repellingFixedPoint_inv (hg₂ i),
      ← hyperbolicAxis_smul_infty (hg₂ i)]
  have ht0 := tendsto_geodesicAxisUnorientedAngle_zero_of_endpoints_tendsto hinter' hlim' hδ
    hsep₁' hsep₂'
  have hsub : ∀ i, geodesicAxisUnorientedAngle (g₁ i) (g₂ i) =
      π - geodesicAxisUnorientedAngle (g₁ i) (g₂ i)⁻¹ := fun i ↦ by
    have hmem := geodesicAxisUnorientedAngle_mem_Ioo (hinter i)
    have hmemi := geodesicAxisUnorientedAngle_mem_Ioo (hinter' i)
    refine Real.injOn_cos ⟨hmem.1.le, hmem.2.le⟩ ⟨by linarith [hmemi.2], by linarith [hmemi.1]⟩ ?_
    rw [cos_geodesicAxisUnorientedAngle_eq_traceSq_diff (hinter i), Real.cos_pi_sub,
      cos_geodesicAxisUnorientedAngle_eq_traceSq_diff (hinter' i), inv_inv, pslTraceSq_inv]
    ring
  simpa only [sub_zero] using (tendsto_const_nhds.sub ht0).congr fun i ↦ (hsub i).symm

end CrossRatioAngleBounds

section PrimitiveAndSingleIntersection

/-- Two boundary edges of the same nonempty complementary region `P` with identical geodesic line
have identical `boundaryRightHalfPlane`. -/
theorem IsBoundaryEdge.boundaryRightHalfPlane_eq_of_range_eq {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} {P : Set ℍ} (hP : P.Nonempty) {h₁ h₂ : PSL(2, ℝ)}
    (he₁ : IsBoundaryEdge r a P h₁) (he₂ : IsBoundaryEdge r a P h₂)
    (hrange : Set.range (geodesicLine h₁) = Set.range (geodesicLine h₂)) :
    boundaryRightHalfPlane h₁ = boundaryRightHalfPlane h₂ := by
  rcases TopologicalSpace.eq_mul_dilation_or_pslS_of_range_geodesicLine_eq hrange.symm with
    ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [hs, boundaryRightHalfPlane_mul_dilation]
  · obtain ⟨x, hxP⟩ := hP
    have hL₁ : x ∈ leftHalfPlane h₁ := he₁.subset_leftHalfPlane hxP
    have hL₂ : x ∈ leftHalfPlane h₂ := he₂.subset_leftHalfPlane hxP
    rw [hs, leftHalfPlane_mul_dilation, leftHalfPlane_mul_pslS] at hL₁
    exact False.elim (Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane h₂) hL₁ hL₂)

/-- `Orientable.a g 0 i` is primitive (not a proper power). -/
theorem not_isProperPower_orientable_a (g : ℕ) (i : Fin g) :
    ¬ TauCeti.IsProperPower (Orientable.a g 0 i) := by
  let α : Fin g → Multiplicative ℤ := fun k ↦ if k = i then Multiplicative.ofAdd 1 else 1
  let β : Fin g → Multiplicative ℤ := fun _ ↦ 1
  have hrel : orientableWord α β Fin.elim0 = 1 := by
    rw [orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one]
    exact List.prod_eq_one fun x hx ↦ by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
      dsimp [α, β]
      split_ifs <;> simp
  let φ : Orientable g 0 →* Multiplicative ℤ := Orientable.lift α β Fin.elim0 hrel
  exact TauCeti.not_isProperPower_of_map_eq_ofAdd_one φ (by simp [φ, α])

/-- `Orientable.b g 0 i` is primitive (not a proper power). -/
theorem not_isProperPower_orientable_b (g : ℕ) (i : Fin g) :
    ¬ TauCeti.IsProperPower (Orientable.b g 0 i) := by
  let α : Fin g → Multiplicative ℤ := fun _ ↦ 1
  let β : Fin g → Multiplicative ℤ := fun k ↦ if k = i then Multiplicative.ofAdd 1 else 1
  have hrel : orientableWord α β Fin.elim0 = 1 := by
    rw [orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one]
    exact List.prod_eq_one fun x hx ↦ by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
      dsimp [α, β]
      split_ifs <;> simp
  let φ : Orientable g 0 →* Multiplicative ℤ := Orientable.lift α β Fin.elim0 hrel
  exact TauCeti.not_isProperPower_of_map_eq_ofAdd_one φ (by simp [φ, β])

/-- Every canonical handle cuff in `Orientable g 0` is primitive. -/
theorem not_isProperPower_handleCuff {g : ℕ} (hg : 2 ≤ g) (j : Fin g) :
    ¬ TauCeti.IsProperPower (hyperbolicSurfaceGroupMulEquiv hg (handleCuff hg j)) := by
  intro hpow
  have hpow_g : TauCeti.IsProperPower (handleCuff hg j) := by
    simpa using hpow.map (hyperbolicSurfaceGroupMulEquiv hg).symm.toMonoidHom
  have hpow_b : TauCeti.IsProperPower (Orientable.b g 0 (Fin.rev j)) := by
    simpa [surfaceGroupToOrientable_handleCuff] using hpow_g.map (surfaceGroupToOrientable hg)
  exact not_isProperPower_orientable_b g (Fin.rev j) hpow_b

/-- Every canonical handle dual in `Orientable g 0` is primitive. -/
theorem not_isProperPower_handleDual {g : ℕ} (hg : 2 ≤ g) (j : Fin g) :
    ¬ TauCeti.IsProperPower (hyperbolicSurfaceGroupMulEquiv hg (handleDual hg j)) := by
  intro hpow
  have hpow_g : TauCeti.IsProperPower (handleDual hg j) := by
    simpa using hpow.map (hyperbolicSurfaceGroupMulEquiv hg).symm.toMonoidHom
  have hpow_a : TauCeti.IsProperPower (Orientable.a g 0 (Fin.rev j))⁻¹ := by
    simpa [surfaceGroupToOrientable_handleDual] using hpow_g.map (surfaceGroupToOrientable hg)
  exact not_isProperPower_orientable_a g (Fin.rev j) (TauCeti.isProperPower_inv.mp hpow_a)

private lemma range_geodesicLine_eq_iff_endpoints_eq {g₁ g₂ : PSL(2, ℝ)} :
    Set.range (geodesicLine g₁) = Set.range (geodesicLine g₂) ↔
      ({g₁ • ((0 : ℝ) : OnePoint ℝ), g₁ • ∞} : Set (OnePoint ℝ)) =
        {g₂ • ((0 : ℝ) : OnePoint ℝ), g₂ • ∞} := by
  refine ⟨fun heq ↦ ?_, fun hpair ↦ ?_⟩
  · rcases TopologicalSpace.eq_mul_dilation_or_pslS_of_range_geodesicLine_eq heq with
      ⟨r, rfl⟩ | ⟨r, rfl⟩
    · simp only [mul_smul, dilation_smul_zero, dilation_smul_infty]
    · simp only [mul_smul, dilation_smul_zero, dilation_smul_infty, pslS_smul_zero,
        pslS_smul_infty, Set.pair_comm]
  · have hne : g₁ • ((0 : ℝ) : OnePoint ℝ) ≠ g₁ • (∞ : OnePoint ℝ) :=
      fun h ↦ OnePoint.coe_ne_infty 0 (MulAction.injective g₁ h)
    rcases mem_insert_iff.1 (hpair ▸ mem_insert _ _) with h0 | h0 <;>
      rcases mem_insert_iff.1 (hpair ▸ mem_insert_of_mem _ (mem_singleton _)) with hi | hi
    · exact absurd (h0.trans hi.symm) hne
    · obtain ⟨s, rfl⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq h0.symm hi.symm
      rw [range_geodesicLine_mul_dilation]
    · obtain ⟨s, hs⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq
        (show (g₂ * pslS) • ((0 : ℝ) : OnePoint ℝ) = g₁ • ((0 : ℝ) : OnePoint ℝ) by
          rw [mul_smul, pslS_smul_zero, h0])
        (show (g₂ * pslS) • (∞ : OnePoint ℝ) = g₁ • (∞ : OnePoint ℝ) by
          rw [mul_smul, pslS_smul_infty, hi])
      rw [hs, range_geodesicLine_mul_dilation, range_geodesicLine_mul_pslS]
    · exact absurd (h0.trans hi.symm) hne

/-- Two primitive elements in `Orientable g 0` whose axes under `r` coincide must be equal or
inverses of each other. -/
theorem eq_or_eq_inv_of_range_geodesicLine_eq {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a b : Orientable g 0} (ha : ¬ TauCeti.IsProperPower a) (hb : ¬ TauCeti.IsProperPower b)
    (hrange : Set.range (geodesicLine (hyperbolicAxis (r.property.isHyperbolic_of_ne_one
      (TauCeti.ne_one_of_not_isProperPower ha)))) =
      Set.range (geodesicLine (hyperbolicAxis (r.property.isHyperbolic_of_ne_one
        (TauCeti.ne_one_of_not_isProperPower hb))))) :
    b = a ∨ b = a⁻¹ := by
  have ha1 := TauCeti.ne_one_of_not_isProperPower ha
  have hb1 := TauCeti.ne_one_of_not_isProperPower hb
  have hha := r.property.isHyperbolic_of_ne_one ha1
  have hhb := r.property.isHyperbolic_of_ne_one hb1
  let ξ₀ : OnePoint ℝ := attractingFixedPoint hha
  let H : Subgroup PSL(2, ℝ) :=
    { carrier := {x ∈ r.val.range | x • ξ₀ = ξ₀}
      mul_mem' := fun ⟨hm1, hs1⟩ ⟨hm2, hs2⟩ ↦
        ⟨r.val.range.mul_mem hm1 hm2, by rw [mul_smul, hs2, hs1]⟩
      one_mem' := ⟨r.val.range.one_mem, one_smul _ _⟩
      inv_mem' := fun ⟨hm, hs⟩ ↦ ⟨r.val.range.inv_mem hm, by rw [inv_smul_eq_iff, hs]⟩ }
  have hH_disc : DiscreteTopology H := by
    have : DiscreteTopology r.val.range := ((isFuchsianSurfaceRep_def hg r.val).mp r.property).1
    exact DiscreteTopology.of_subset (inferInstance : DiscreteTopology r.val.range)
      (show (H : Set PSL(2, ℝ)) ⊆ (r.val.range : Set PSL(2, ℝ)) from fun _ h ↦ h.1)
  have hcyc : IsCyclic H :=
    isCyclic_of_discrete_smul_onePoint_eq_self H fun x hx ↦ hx.2
  obtain ⟨u, hu⟩ := hcyc.exists_generator
  obtain ⟨⟨u_pre, hu_pre⟩, hu_fix⟩ := u.property
  have hb_fix : r.val b • ξ₀ = ξ₀ := by
    have hend := range_geodesicLine_eq_iff_endpoints_eq.mp hrange
    have hmem : ξ₀ ∈ ({hyperbolicAxis hha • ((0 : ℝ) : OnePoint ℝ),
        hyperbolicAxis hha • ∞} : Set (OnePoint ℝ)) := by
      simp [ξ₀, hyperbolicAxis_smul_infty]
    rw [hend] at hmem
    rcases hmem with h0 | hi
    · rw [hyperbolicAxis_smul_zero] at h0; rw [h0]; exact smul_repellingFixedPoint hhb
    · rw [hyperbolicAxis_smul_infty] at hi; rw [hi]; exact smul_attractingFixedPoint hhb
  obtain ⟨ma, hma⟩ := hu ⟨r.val a, ⟨a, rfl⟩, smul_attractingFixedPoint hha⟩
  obtain ⟨mb, hmb⟩ := hu ⟨r.val b, ⟨b, rfl⟩, hb_fix⟩
  have hinj : Function.Injective r.val := ((isFuchsianSurfaceRep_def hg r.val).mp r.property).2.1
  have hpa : u_pre ^ ma = a := hinj (by
    have h1 := congrArg Subtype.val hma
    simpa [hu_pre, Subgroup.coe_zpow] using h1)
  have hpb : u_pre ^ mb = b := hinj (by
    have h1 := congrArg Subtype.val hmb
    simpa [hu_pre, Subgroup.coe_zpow] using h1)
  have hna : ma.natAbs = 1 :=
    TauCeti.natAbs_eq_one_of_not_isProperPower_zpow (hpa ▸ ha)
  have hnb : mb.natAbs = 1 :=
    TauCeti.natAbs_eq_one_of_not_isProperPower_zpow (hpb ▸ hb)
  rcases Int.natAbs_eq_iff.mp hna with rfl | rfl <;>
    rcases Int.natAbs_eq_iff.mp hnb with rfl | rfl
  · left; rw [← hpb, ← hpa]
  · right; rw [← hpb, ← hpa]; simp [zpow_neg]
  · right; rw [← hpb, ← hpa]; simp [zpow_neg]
  · left; rw [← hpb, ← hpa]

/-- A pair `(a₁, a₂) : Orientable g 0 × Orientable g 0` is a **single-intersection pair** if
`a₁, a₂` are primitive simple elements whose axes intersect, and any intersecting conjugates
`c₁ * a₁ * c₁⁻¹`, `c₂ * a₂ * c₂⁻¹` share a simultaneous conjugate of `(a₁, a₂)`. -/
def SingleIntersectionPair {g : ℕ} (hg : 2 ≤ g) (a₁ a₂ : Orientable g 0) : Prop :=
  IsSimpleElt hg a₁ ∧ IsSimpleElt hg a₂ ∧ ¬ TauCeti.IsProperPower a₁ ∧ ¬ TauCeti.IsProperPower a₂ ∧
    axesIntersect (basepoint hg) a₁ a₂ ∧
    ∀ c₁ c₂ : Orientable g 0,
      axesIntersect (basepoint hg) (c₁ * a₁ * c₁⁻¹) (c₂ * a₂ * c₂⁻¹) →
        ∃ c : Orientable g 0,
          c₁ * a₁ * c₁⁻¹ = c * a₁ * c⁻¹ ∧ c₂ * a₂ * c₂⁻¹ = c * a₂ * c⁻¹

/-- Definitional unfolding of `SingleIntersectionPair`. -/
theorem singleIntersectionPair_def {g : ℕ} (hg : 2 ≤ g) (a₁ a₂ : Orientable g 0) :
    SingleIntersectionPair hg a₁ a₂ ↔
      IsSimpleElt hg a₁ ∧ IsSimpleElt hg a₂ ∧
        ¬ TauCeti.IsProperPower a₁ ∧ ¬ TauCeti.IsProperPower a₂ ∧
        axesIntersect (basepoint hg) a₁ a₂ ∧
        ∀ c₁ c₂ : Orientable g 0,
          axesIntersect (basepoint hg) (c₁ * a₁ * c₁⁻¹) (c₂ * a₂ * c₂⁻¹) →
            ∃ c : Orientable g 0,
              c₁ * a₁ * c₁⁻¹ = c * a₁ * c⁻¹ ∧ c₂ * a₂ * c₂⁻¹ = c * a₂ * c⁻¹ := Iff.rfl

/-- Symmetry of `SingleIntersectionPair`. -/
theorem SingleIntersectionPair.symm {g : ℕ} {hg : 2 ≤ g} {a₁ a₂ : Orientable g 0}
    (h : SingleIntersectionPair hg a₁ a₂) : SingleIntersectionPair hg a₂ a₁ := by
  refine ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, axesIntersect_symm h.2.2.2.2.1, fun c₁ c₂ hinter ↦ ?_⟩
  obtain ⟨c, hc1, hc2⟩ := h.2.2.2.2.2 c₂ c₁ (axesIntersect_symm hinter)
  exact ⟨c, hc2, hc1⟩

/-- Every intersecting conjugate pair of a `SingleIntersectionPair` on any marked surface `X`
yields a simultaneous conjugate. -/
theorem SingleIntersectionPair.conj_of_axesIntersect {g : ℕ} {hg : 2 ≤ g}
    {a₁ a₂ : Orientable g 0} (h : SingleIntersectionPair hg a₁ a₂) (X : TeichmullerSpace hg)
    {c₁ c₂ : Orientable g 0} (hinter : axesIntersect X (c₁ * a₁ * c₁⁻¹) (c₂ * a₂ * c₂⁻¹)) :
    ∃ c : Orientable g 0,
      c₁ * a₁ * c₁⁻¹ = c * a₁ * c⁻¹ ∧ c₂ * a₂ * c₂⁻¹ = c * a₂ * c⁻¹ :=
  h.2.2.2.2.2 c₁ c₂ ((axesIntersect_iff_const (basepoint hg) X _ _).mpr hinter)

/-- All intersections of lifts of a `SingleIntersectionPair` project to the same unique point in
`ℍ / r.1.range`. -/
theorem SingleIntersectionPair.unique_quotient_inter {g : ℕ} {hg : 2 ≤ g}
    {a₁ a₂ : Orientable g 0} (h : SingleIntersectionPair hg a₁ a₂)
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {ha₁ : a₁ ≠ 1} {ha₂ : a₂ ≠ 1}
    {c₁ c₂ : Orientable g 0} {z₀ z : ℍ}
    (hz₀ : z₀ ∈ Set.range (geodesicLine (hyperbolicAxis (r.property.isHyperbolic_of_ne_one ha₁))) ∩
      Set.range (geodesicLine (hyperbolicAxis (r.property.isHyperbolic_of_ne_one ha₂))))
    (hca₁ : c₁ * a₁ * c₁⁻¹ ≠ 1) (hca₂ : c₂ * a₂ * c₂⁻¹ ≠ 1)
    (hz : z ∈ Set.range (geodesicLine (hyperbolicAxis (r.property.isHyperbolic_of_ne_one hca₁))) ∩
      Set.range (geodesicLine (hyperbolicAxis (r.property.isHyperbolic_of_ne_one hca₂)))) :
    Quotient.mk (MulAction.orbitRel r.val.range ℍ) z =
      Quotient.mk (MulAction.orbitRel r.val.range ℍ) z₀ := by
  obtain ⟨hs₁, hs₂, _, _, hinter₁₂, _⟩ := (singleIntersectionPair_def hg a₁ a₂).mp h
  have hinter : axesIntersect (mk r) (c₁ * a₁ * c₁⁻¹) (c₂ * a₂ * c₂⁻¹) := by
    rw [axesIntersect_mk, Fuchsian.axesIntersect_iff (r.property.isHyperbolic_of_ne_one hca₁)
      (r.property.isHyperbolic_of_ne_one hca₂)]
    refine ⟨?_, z, hz⟩
    intro heq
    have hsim₂ := ((isSimpleElt_iff_simpleAxis_rep r a₂).mp hs₂).2
    have h12 : AxesIntersect (r.val a₁) (r.val a₂) :=
      (axesIntersect_mk r a₁ a₂).mp ((axesIntersect_iff_const (mk r) (basepoint hg) a₁ a₂).mpr
        hinter₁₂)
    obtain ⟨_, _, hne₁₂, w₀, hw₁, hw₂⟩ := (Fuchsian.axesIntersect_def _ _).mp h12
    have heq' : Set.range (geodesicLine (hyperbolicAxis
        (r.property.isHyperbolic_of_ne_one hs₁.ne_one))) =
        r.val (c₁⁻¹ * c₂) • Set.range (geodesicLine (hyperbolicAxis
          (r.property.isHyperbolic_of_ne_one hs₂.ne_one))) := by
      have hL₁ : Set.range (geodesicLine (hyperbolicAxis
          (r.property.isHyperbolic_of_ne_one hca₁))) =
          r.val c₁ • Set.range (geodesicLine (hyperbolicAxis
            (r.property.isHyperbolic_of_ne_one hs₁.ne_one))) := by
        convert range_geodesicLine_hyperbolicAxis_conj (r.val c₁)
          (r.property.isHyperbolic_of_ne_one hs₁.ne_one); simp [map_mul, map_inv]
      have hL₂ : Set.range (geodesicLine (hyperbolicAxis
          (r.property.isHyperbolic_of_ne_one hca₂))) =
          r.val c₂ • Set.range (geodesicLine (hyperbolicAxis
            (r.property.isHyperbolic_of_ne_one hs₂.ne_one))) := by
        convert range_geodesicLine_hyperbolicAxis_conj (r.val c₂)
          (r.property.isHyperbolic_of_ne_one hs₂.ne_one); simp [map_mul, map_inv]
      rw [hL₁, hL₂] at heq
      have := congrArg ((r.val c₁)⁻¹ • ·) heq
      simpa [inv_smul_smul, map_mul, map_inv, mul_smul] using this
    rcases (isSimpleAxis_iff r.val.range _).mp hsim₂ (r.val (c₁⁻¹ * c₂)) ⟨_, rfl⟩ with hsame | hdisj
    · apply hne₁₂
      rw [heq']
      convert hsame
    · exact Set.disjoint_left.mp hdisj (by convert (heq' ▸ hw₁)) hw₂
  obtain ⟨c, hc₁, hc₂⟩ := h.conj_of_axesIntersect (mk r) hinter
  have huniq := existsUnique_of_axesIntersect (r.property.isHyperbolic_of_ne_one hca₁)
    (r.property.isHyperbolic_of_ne_one hca₂) ((axesIntersect_mk r _ _).mp hinter)
  have hcz₀ : r.val c • z₀ ∈ Set.range (geodesicLine (hyperbolicAxis
      (r.property.isHyperbolic_of_ne_one hca₁))) ∩
      Set.range (geodesicLine (hyperbolicAxis (r.property.isHyperbolic_of_ne_one hca₂))) := by
    have hL₁ : Set.range (geodesicLine (hyperbolicAxis (r.property.isHyperbolic_of_ne_one hca₁))) =
        r.val c • Set.range (geodesicLine (hyperbolicAxis
          (r.property.isHyperbolic_of_ne_one hs₁.ne_one))) := by
      convert range_geodesicLine_hyperbolicAxis_conj (r.val c)
        (r.property.isHyperbolic_of_ne_one hs₁.ne_one) using 4
      rw [hc₁]; simp [map_mul, map_inv]
    have hL₂ : Set.range (geodesicLine (hyperbolicAxis (r.property.isHyperbolic_of_ne_one hca₂))) =
        r.val c • Set.range (geodesicLine (hyperbolicAxis
          (r.property.isHyperbolic_of_ne_one hs₂.ne_one))) := by
      convert range_geodesicLine_hyperbolicAxis_conj (r.val c)
        (r.property.isHyperbolic_of_ne_one hs₂.ne_one) using 4
      rw [hc₂]; simp [map_mul, map_inv]
    exact ⟨hL₁ ▸ Set.smul_mem_smul_set hz₀.1, hL₂ ▸ Set.smul_mem_smul_set hz₀.2⟩
  have hzeq : z = r.val c • z₀ := huniq.unique hz hcz₀
  rw [hzeq]
  exact Quotient.sound ⟨⟨r.val c, ⟨c, rfl⟩⟩, rfl⟩

private lemma sideChord_lt_bound' {g : ℕ} (k : Fin (4 * g)) (hk : k.val % 4 ≤ 1) :
    (k.val : ℝ) + 5 / 2 < (4 * g : ℕ) := by
  have : (k.val : ℝ) + 3 ≤ (4 * g : ℕ) := by exact_mod_cast (by omega : k.val + 3 ≤ 4 * g)
  linarith

private lemma commutatorPair_of_mod_four_le_one' (g : ℕ) (k : Fin (4 * g)) (hk : k.val % 4 ≤ 1) :
    (commutatorPair g k).val = k.val + 2 := by simp only [commutatorPair_def]; omega

private def sideChordPath' {g : ℕ} (hg : 2 ≤ g) (k : Fin (4 * g)) (hk : k.val % 4 ≤ 1) :
    Path (diskToH hg (diskBoundaryPt (4 * g) ((k.val : ℝ) + 1 / 2)))
      ((surfaceSideGen hg k : PSL(2, ℝ)) •
        diskToH hg (diskBoundaryPt (4 * g) ((k.val : ℝ) + 1 / 2))) :=
  (diskChordPath hg ((k.val : ℝ) + 1 / 2) ((k.val : ℝ) + 5 / 2)).cast rfl <| by
    have h := surfaceSideGen_smul_diskToH hg k ⟨1 / 2, by norm_num, by norm_num⟩
    have hpair : ((commutatorPair g k : Fin (4 * g)) : ℝ) = (k.val : ℝ) + 2 := by
      exact_mod_cast commutatorPair_of_mod_four_le_one' g k hk
    rw [h, hpair]; congr 2; change (k.val : ℝ) + 2 + (1 - 1 / 2) = _; ring

private def sideChordCurve' {g : ℕ} (hg : 2 ≤ g) (k : Fin (4 * g)) (hk : k.val % 4 ≤ 1) :
    ℝ → ℍ :=
  extendEquivariantPath (surfaceSideGen hg k : PSL(2, ℝ)) (sideChordPath' hg k hk)

private lemma continuous_sideChordCurve' {g : ℕ} (hg : 2 ≤ g) (k : Fin (4 * g))
    (hk : k.val % 4 ≤ 1) : Continuous (sideChordCurve' hg k hk) :=
  continuous_extendEquivariantPath (sideChordPath' hg k hk).continuous <|
    ((sideChordPath' hg k hk).target).trans (congrArg _ (sideChordPath' hg k hk).source.symm)

private lemma sideChordCurve'_add_one {g : ℕ} (hg : 2 ≤ g) (k : Fin (4 * g)) (hk : k.val % 4 ≤ 1)
    (t : ℝ) : sideChordCurve' hg k hk (t + 1) =
      (surfaceSideGen hg k : PSL(2, ℝ)) • sideChordCurve' hg k hk t :=
  extendEquivariantPath_add_one _ _ t

private lemma sideChordCurve'_eq_smul_diskChord {g : ℕ} (hg : 2 ≤ g) (k : Fin (4 * g))
    (hk : k.val % 4 ≤ 1) (t : ℝ) : sideChordCurve' hg k hk t =
      ((surfaceSideGen hg k ^ ⌊t⌋ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) •
        diskToH hg (diskChord (4 * g) ((k.val : ℝ) + 1 / 2) ((k.val : ℝ) + 5 / 2)
          ⟨t - (⌊t⌋ : ℝ), sub_nonneg.mpr (Int.floor_le t),
            by linarith [Int.lt_floor_add_one t]⟩) := by
  change extendEquivariantPath _ (sideChordPath' hg k hk) t = _
  rw [extendEquivariantPath_eq _ (sideChordPath' hg k hk) (n := ⌊t⌋) rfl (u := ⟨t - (⌊t⌋ : ℝ),
    sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩) rfl,
    Subgroup.coe_zpow]
  simp [sideChordPath', diskChordPath_apply]

private lemma diskBoundaryPt_not_mem_ball' (N : ℕ) (x : ℝ) :
    (diskBoundaryPt N x : ℂ) ∉ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, diskBoundaryPt_eq_exp, Complex.norm_exp_ofReal_mul_I]; exact lt_irrefl 1

private lemma not_mem_diskChord_of_boundary_ne' {N : ℕ} (hN : 0 < N)
    {a b x : ℝ} (ha0 : 0 ≤ a) (haN : a < N) (hb0 : 0 ≤ b) (hbN : b < N)
    (hx0 : 0 ≤ x) (hxN : x < N) (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    diskBoundaryPt N x ∉ Set.range (diskChord N a b) := by
  rintro ⟨u, hu⟩; by_cases hu0 : (u : ℝ) = 0
  · rw [show u = ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext hu0, diskChord_zero] at hu
    exact hxa (diskBoundaryPt_injective_on hN ha0 haN hx0 hxN hu).symm
  · by_cases hu1 : (u : ℝ) = 1
    · rw [show u = ⟨1, zero_le_one, le_rfl⟩ from Subtype.ext hu1, diskChord_one] at hu
      exact hxb (diskBoundaryPt_injective_on hN hb0 hbN hx0 hxN hu).symm
    · exact diskBoundaryPt_not_mem_ball' N x (hu ▸ diskChord_mem_ball
        (fun h ↦ hab (diskBoundaryPt_injective_on hN ha0 haN hb0 hbN h))
        (lt_of_le_of_ne u.property.1 (Ne.symm hu0)) (lt_of_le_of_ne u.property.2 hu1))

private lemma sideChord_nonVertex {g : ℕ} (k : Fin (4 * g)) (hk : k.val % 4 ≤ 1)
    (u : Icc (0 : ℝ) 1) (m : Fin (4 * g)) :
    diskChord (4 * g) ((k.val : ℝ) + 1 / 2) ((k.val : ℝ) + 5 / 2) u ≠
      Homeomorph.MappingClassGroup.polygonArc (4 * g) m ⟨0, le_rfl, zero_le_one⟩ := by
  intro heq
  rw [← diskBoundaryPt_eq_polygonArc,
    show ((⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1) : ℝ) = 0 from rfl, add_zero] at heq
  have hk' : (k.val : ℝ) + 1 ≤ (4 * g : ℕ) := by exact_mod_cast (k.isLt : k.val + 1 ≤ 4 * g)
  have hpar (c : ℕ) : (m.val : ℝ) ≠ (k.val : ℝ) + (2 * (c : ℝ) + 1) / 2 := fun h ↦ by
    have : 2 * m.val = 2 * k.val + (2 * c + 1) := by
      exact_mod_cast (by push_cast; linarith :
        ((2 * m.val : ℕ) : ℝ) = ((2 * k.val + (2 * c + 1) : ℕ) : ℝ))
    omega
  exact not_mem_diskChord_of_boundary_ne' (by omega) (by positivity) (by linarith) (by positivity)
    (sideChord_lt_bound' k hk) (by positivity) (Nat.cast_lt.mpr m.isLt) (by linarith)
    (by have := hpar 0; norm_num at this; exact this)
    (by have := hpar 2; norm_num at this; exact this) ⟨u, heq⟩

/-- **Single-intersection theorem for canonical handle cuff/dual pairs**: for every `j : Fin g`,
`(handleCuff hg j, handleDual hg j)` defines a `SingleIntersectionPair` in `Orientable g 0`. -/
theorem handleCuff_handleDual_singleIntersection {g : ℕ} (hg : 2 ≤ g) (j : Fin g) :
    SingleIntersectionPair hg (hyperbolicSurfaceGroupMulEquiv hg (handleCuff hg j))
      (hyperbolicSurfaceGroupMulEquiv hg (handleDual hg j)) := by
  refine ⟨isSimpleElt_handleCuff hg j, isSimpleElt_handleDual hg j,
    not_isProperPower_handleCuff hg j, not_isProperPower_handleDual hg j,
    axesIntersect_basepoint_handleCuff_handleDual hg j, ?_⟩
  intro c₁ c₂ hinter
  set a₁ := hyperbolicSurfaceGroupMulEquiv hg (handleCuff hg j)
  set a₂ := hyperbolicSurfaceGroupMulEquiv hg (handleDual hg j)
  set γ_c : hyperbolicSurfaceGroup hg := (hyperbolicSurfaceGroupMulEquiv hg).symm (c₂⁻¹ * c₁)
  have hinter' : axesIntersect (basepoint hg) ((c₂⁻¹ * c₁) * a₁ * (c₂⁻¹ * c₁)⁻¹) a₂ := by
    rw [axesIntersect_iff_basepoint] at hinter ⊢
    have hconj := (Fuchsian.axesIntersect_conj (basepointRep hg c₂⁻¹)
      (basepointRep hg (c₁ * a₁ * c₁⁻¹)) (basepointRep hg (c₂ * a₂ * c₂⁻¹))).mpr hinter
    convert hconj using 1 <;>
      (simp only [← map_mul, ← map_inv]; congr 1; group)
  set k₀ : Fin (4 * g) := ⟨4 * j.val, by omega⟩
  set k₁ : Fin (4 * g) := ⟨4 * j.val + 1, by omega⟩
  have hk₀ : k₀.val % 4 ≤ 1 := by dsimp [k₀]; omega
  have hk₁ : k₁.val % 4 ≤ 1 := by dsimp [k₁]; omega
  have hgen₀ : surfaceSideGen hg k₀ = handleCuff hg j := (handleCuff_def hg j).symm
  have hgen₁ : surfaceSideGen hg k₁ = handleDual hg j := (handleDual_def hg j).symm
  have hnonempty : (((γ_c : PSL(2, ℝ)) • Set.range (sideChordCurve' hg k₀ hk₀)) ∩
      Set.range (sideChordCurve' hg k₁ hk₁)).Nonempty := by
    by_contra hempty
    have hdisj : Disjoint ((γ_c : PSL(2, ℝ)) • Set.range (sideChordCurve' hg k₀ hk₀))
        (Set.range (sideChordCurve' hg k₁ hk₁)) :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hempty)
    have hax : AxesIntersect (basepointRep hg ((c₂⁻¹ * c₁) * a₁ * (c₂⁻¹ * c₁)⁻¹))
        (basepointRep hg a₂) := (axesIntersect_iff_basepoint _ _ _).mp hinter'
    obtain ⟨hh₁, hh₂, hne, z, hz₁, hz₂⟩ := (Fuchsian.axesIntersect_def _ _).mp hax
    have hfp : Disjoint ({repellingFixedPoint hh₁, attractingFixedPoint hh₁} : Set (OnePoint ℝ))
        {repellingFixedPoint hh₂, attractingFixedPoint hh₂} := by
      have hne1 : (γ_c * handleCuff hg j * γ_c⁻¹) ≠ 1 := fun h ↦
        handleCuff_ne_one hg j (by simpa [mul_assoc] using congrArg (fun x ↦ γ_c⁻¹ * x * γ_c) h)
      have hne2 : handleDual hg j ≠ 1 := fun h ↦
        not_commute_handleCuff_handleDual hg j (h ▸ Commute.one_right _)
      have h1eq : ((γ_c * handleCuff hg j * γ_c⁻¹ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) =
          basepointRep hg ((c₂⁻¹ * c₁) * a₁ * (c₂⁻¹ * c₁)⁻¹) := by
        simp [a₁, γ_c, basepointRep_apply, map_mul, map_inv]
      have h2eq : ((handleDual hg j : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) =
          basepointRep hg a₂ := by
        simp [a₂, basepointRep_apply]
      rw [Set.disjoint_left]; intro ξ hξ1 hξ2
      have hpair := (commute_and_eq_fixedPoints_of_shared_fixedPoint
        (hyperbolicSurfaceGroup hg) hne1 hne2
        (by rw [h1eq]; exact (smul_eq_self_iff_of_isHyperbolic hh₁ ξ).mpr hξ1)
        (by rw [h2eq]; exact (smul_eq_self_iff_of_isHyperbolic hh₂ ξ).mpr hξ2)).2.1
      apply hne
      apply range_geodesicLine_eq_iff_endpoints_eq.mpr
      rw [hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty,
        hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty]
      convert hpair using 2 <;> simp [h1eq, h2eq]
    have hup := areUltraparallel_of_disjoint_equivariant_curves hh₁ hh₂ hfp
      (c₁ := fun t ↦ (γ_c : PSL(2, ℝ)) • sideChordCurve' hg k₀ hk₀ t)
      ((continuous_sideChordCurve' hg k₀ hk₀).const_smul (γ_c : PSL(2, ℝ)))
      (fun t ↦ by
        rw [sideChordCurve'_add_one, hgen₀, ← mul_smul, ← mul_smul]
        congr 1; simp [a₁, γ_c, basepointRep_apply, map_mul, map_inv, mul_assoc])
      (c₂ := sideChordCurve' hg k₁ hk₁)
      (continuous_sideChordCurve' hg k₁ hk₁)
      (fun t ↦ by
        rw [sideChordCurve'_add_one, hgen₁]
        congr 1; simp [a₂, basepointRep_apply])
      (by simpa only [Set.smul_set_range] using hdisj)
    exact Set.disjoint_left.mp ((areUltraparallel_iff_disjoint _ _).mp hup).1 hz₁ hz₂
  obtain ⟨_, ⟨_, ⟨t₀, rfl⟩, rfl⟩, ⟨t₁, ht₁⟩⟩ := hnonempty
  let u₀ : Icc (0 : ℝ) 1 := ⟨t₀ - (⌊t₀⌋ : ℝ), sub_nonneg.mpr (Int.floor_le t₀),
    by linarith [Int.lt_floor_add_one t₀]⟩
  let u₁ : Icc (0 : ℝ) 1 := ⟨t₁ - (⌊t₁⌋ : ℝ), sub_nonneg.mpr (Int.floor_le t₁),
    by linarith [Int.lt_floor_add_one t₁]⟩
  let x₀ := diskChord (4 * g) ((k₀.val : ℝ) + 1 / 2) ((k₀.val : ℝ) + 5 / 2) u₀
  let x₁ := diskChord (4 * g) ((k₁.val : ℝ) + 1 / 2) ((k₁.val : ℝ) + 5 / 2) u₁
  have heq_smul : ((γ_c * surfaceSideGen hg k₀ ^ ⌊t₀⌋ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) •
      diskToH hg x₀ =
      ((surfaceSideGen hg k₁ ^ ⌊t₁⌋ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) • diskToH hg x₁ := by
    rw [Subgroup.coe_mul, mul_smul, ← sideChordCurve'_eq_smul_diskChord hg k₀ hk₀ t₀,
      ← sideChordCurve'_eq_smul_diskChord hg k₁ hk₁ t₁]
    exact ht₁.symm
  rcases eq_or_eq_sideGen_of_smul_eq hg (sideChord_nonVertex k₀ hk₀ u₀) heq_smul with
    ⟨_, hge⟩ | ⟨m, r, hr0, hr1, hx0_arc, hx1_pair, _⟩
  · have hγ_eq : γ_c = handleDual hg j ^ ⌊t₁⌋ * handleCuff hg j ^ (-⌊t₀⌋) := by
      rw [hgen₀, hgen₁] at hge
      rw [zpow_neg, ← hge, mul_assoc, mul_inv_cancel, mul_one]
    let c : Orientable g 0 := c₂ * a₂ ^ ⌊t₁⌋
    refine ⟨c, ?_, ?_⟩
    · have hc1 : c₁ = c₂ * a₂ ^ ⌊t₁⌋ * a₁ ^ (-⌊t₀⌋) := by
        have h1 := congrArg (hyperbolicSurfaceGroupMulEquiv hg) hγ_eq
        simp only [γ_c, MulEquiv.apply_symm_apply, map_mul, map_zpow] at h1
        calc c₁ = c₂ * (c₂⁻¹ * c₁) := by group
          _ = c₂ * (a₂ ^ ⌊t₁⌋ * a₁ ^ (-⌊t₀⌋)) := by rw [h1]
          _ = c₂ * a₂ ^ ⌊t₁⌋ * a₁ ^ (-⌊t₀⌋) := by group
      rw [hc1]; dsimp [c]
      have hcomm : a₁ ^ (-⌊t₀⌋) * a₁ * (a₁ ^ (-⌊t₀⌋))⁻¹ = a₁ := by
        rw [← zpow_add_one, ← zpow_sub, add_sub_cancel_left, zpow_one]
      calc c₂ * a₂ ^ ⌊t₁⌋ * a₁ ^ (-⌊t₀⌋) * a₁ * (c₂ * a₂ ^ ⌊t₁⌋ * a₁ ^ (-⌊t₀⌋))⁻¹
          = (c₂ * a₂ ^ ⌊t₁⌋) * (a₁ ^ (-⌊t₀⌋) * a₁ * (a₁ ^ (-⌊t₀⌋))⁻¹) * (c₂ * a₂ ^ ⌊t₁⌋)⁻¹ := by
              group
        _ = c₂ * a₂ ^ ⌊t₁⌋ * a₁ * (c₂ * a₂ ^ ⌊t₁⌋)⁻¹ := by rw [hcomm]
    · dsimp [c]
      have hcomm : a₂ ^ ⌊t₁⌋ * a₂ * (a₂ ^ ⌊t₁⌋)⁻¹ = a₂ := by
        rw [← zpow_add_one, ← zpow_sub, add_sub_cancel_left, zpow_one]
      calc c₂ * a₂ * c₂⁻¹ = c₂ * (a₂ ^ ⌊t₁⌋ * a₂ * (a₂ ^ ⌊t₁⌋)⁻¹) * c₂⁻¹ := by rw [hcomm]
        _ = c₂ * a₂ ^ ⌊t₁⌋ * a₂ * (c₂ * a₂ ^ ⌊t₁⌋)⁻¹ := by group
  · exfalso
    have hx0_ne : (x₀ : ℂ) ∉ ball (0 : ℂ) 1 := by
      dsimp only [x₀]
      rw [hx0_arc, ← diskBoundaryPt_eq_polygonArc]
      exact diskBoundaryPt_not_mem_ball' (4 * g) _
    have hu0 : (u₀ : ℝ) = 0 ∨ (u₀ : ℝ) = 1 := by
      by_contra h
      push Not at h
      have hne_end : diskBoundaryPt (4 * g) ((k₀.val : ℝ) + 1 / 2) ≠
          diskBoundaryPt (4 * g) ((k₀.val : ℝ) + 5 / 2) := fun heq ↦ by
        linarith [diskBoundaryPt_injective_on (N := 4 * g) (by omega) (by positivity)
          (by linarith [sideChord_lt_bound' k₀ hk₀]) (by positivity)
          (sideChord_lt_bound' k₀ hk₀) heq]
      exact hx0_ne (diskChord_mem_ball hne_end (lt_of_le_of_ne u₀.property.1 (Ne.symm h.1))
        (lt_of_le_of_ne u₀.property.2 h.2))
    have hx0_end : x₀ = diskBoundaryPt (4 * g) ((k₀.val : ℝ) + 1 / 2) ∨
        x₀ = diskBoundaryPt (4 * g) ((k₀.val : ℝ) + 5 / 2) := by
      rcases hu0 with h0 | h1
      · left; dsimp [x₀]
        rw [show u₀ = ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext h0, diskChord_zero]
      · right; dsimp [x₀]
        rw [show u₀ = ⟨1, zero_le_one, le_rfl⟩ from Subtype.ext h1, diskChord_one]
    have hx1_end : x₁ = diskBoundaryPt (4 * g) ((k₀.val : ℝ) + 5 / 2) ∨
        x₁ = diskBoundaryPt (4 * g) ((k₀.val : ℝ) + 1 / 2) := by
      change x₁ = UpperHalfPlane.diskBoundaryPair g x₀ at hx1_pair
      rcases hx0_end with h0 | h5
      · left
        rw [hx1_pair, h0, show diskBoundaryPt (4 * g) ((k₀.val : ℝ) + 1 / 2) =
            Homeomorph.MappingClassGroup.polygonArc (4 * g) k₀ ⟨1 / 2, by norm_num, by norm_num⟩ by
            rw [← diskBoundaryPt_eq_polygonArc],
          diskBoundaryPair_polygonArc hg k₀ (by norm_num) (by norm_num),
          ← diskBoundaryPt_eq_polygonArc, Homeomorph.MappingClassGroup.flipUnit_val,
          commutatorPair_of_mod_four_le_one' g k₀ hk₀]
        congr 1; push_cast; ring
      · right
        let k₀' : Fin (4 * g) := commutatorPair g k₀
        have hk₀' : k₀'.val = k₀.val + 2 := commutatorPair_of_mod_four_le_one' g k₀ hk₀
        rw [hx1_pair, h5, show diskBoundaryPt (4 * g) ((k₀.val : ℝ) + 5 / 2) =
            Homeomorph.MappingClassGroup.polygonArc (4 * g) k₀' ⟨1 / 2, by norm_num, by norm_num⟩ by
            rw [← diskBoundaryPt_eq_polygonArc, hk₀']; congr 1; push_cast; ring,
          diskBoundaryPair_polygonArc hg k₀' (by norm_num) (by norm_num),
          ← diskBoundaryPt_eq_polygonArc, Homeomorph.MappingClassGroup.flipUnit_val,
          commutatorPair_commutatorPair g k₀]
        congr 1; ring
    have hmem₁ : x₁ ∈ Set.range (diskChord (4 * g) ((k₁.val : ℝ) + 1 / 2)
        ((k₁.val : ℝ) + 5 / 2)) := ⟨u₁, rfl⟩
    have hk1_val : (k₁.val : ℝ) = (k₀.val : ℝ) + 1 := by
      dsimp [k₀, k₁]; push_cast; ring
    rcases hx1_end with h5 | h1
    · rw [h5] at hmem₁
      exact not_mem_diskChord_of_boundary_ne' (by omega) (by positivity)
        (by linarith [sideChord_lt_bound' k₁ hk₁]) (by positivity) (sideChord_lt_bound' k₁ hk₁)
        (by positivity) (sideChord_lt_bound' k₀ hk₀) (by linarith)
        (by linarith [hk1_val]) (by linarith [hk1_val]) hmem₁
    · rw [h1] at hmem₁
      exact not_mem_diskChord_of_boundary_ne' (by omega) (by positivity)
        (by linarith [sideChord_lt_bound' k₁ hk₁]) (by positivity) (sideChord_lt_bound' k₁ hk₁)
        (by positivity) (by linarith [sideChord_lt_bound' k₀ hk₀]) (by linarith)
        (by linarith [hk1_val]) (by linarith [hk1_val]) hmem₁

/-- Every closed orientable hyperbolic surface of genus `g ≥ 2` admits a single-intersection pair
of primitive simple closed geodesics. -/
theorem exists_singleIntersection_simple_pair {g : ℕ} (hg : 2 ≤ g) :
    ∃ a₁ a₂ : Orientable g 0, SingleIntersectionPair hg a₁ a₂ :=
  ⟨hyperbolicSurfaceGroupMulEquiv hg (handleCuff hg ⟨0, by omega⟩),
    hyperbolicSurfaceGroupMulEquiv hg (handleDual hg ⟨0, by omega⟩),
    handleCuff_handleDual_singleIntersection hg ⟨0, by omega⟩⟩

end PrimitiveAndSingleIntersection

end TeichmullerSpace

end Fuchsian
