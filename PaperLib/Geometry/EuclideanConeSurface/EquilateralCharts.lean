module

public import PaperLib.Geometry.EuclideanConeSurface.Basic
public import PaperLib.Geometry.EuclideanConeSurface.EquilateralCell

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Gluing.Basic

/-!
# Euclidean Regular-Polygon Geometry and Equilateral Edge/Spoke Charts

Given a connected finite ribbon graph `M : PaperLib.RibbonGraph.{0}` without `1`- or `2`-sided faces
(`∀ f : M.Face, 3 ≤ M.faceDegree f`), this module develops regular-polygon angle and metric
identities, vertex cone angles, the discrete Gauss--Bonnet sum, affine wedge coordinates on
`stdTriangle`, and the continuous injective edge-diamond and spoke-diamond embeddings into
`TauCeti.EquilateralSurface M hconn`.

## Main declarations

- `TauCeti.regularPolygonInteriorAngle`, `TauCeti.equilateralBaseAngle`,
  `TauCeti.equilateralCircumradius`, `TauCeti.equilateralApothem`,
  `TauCeti.equilateralVertexAngle`, `TauCeti.equilateralVertexAngle_pos`,
  `TauCeti.equilateralVertexAngle_of_isRegularFaceMap`,
  `TauCeti.sum_equilateralCurvature_eq_two_pi_mul_eulerChar`.
- `TauCeti.stdToWedge`, `TauCeti.wedgeToStd`, `TauCeti.stdToWedgeHomeo`, `TauCeti.wedgeApex`.
- `TauCeti.edgeDiamond`, `TauCeti.equilateralEdgeEmbed`,
  `TauCeti.continuous_equilateralEdgeEmbed`, `TauCeti.equilateralEdgeEmbed_injective`.
- `TauCeti.spokeRotToNext`, `TauCeti.spokeRotFromNext`, `TauCeti.spokeDiamond`,
  `TauCeti.equilateralSpokeEmbed`, `TauCeti.continuous_equilateralSpokeEmbed`,
  `TauCeti.equilateralSpokeEmbed_injective`.
-/

public section
open PaperLib
noncomputable section

open Complex Metric Real Set TopologicalSpace Topology unitInterval ChartedSpace StructureGroupoid
open scoped Manifold ContDiff

namespace TauCeti

open PaperLib
/-! ### Part 1: Euclidean Regular-Polygon Geometry and Vertex Cone Angles -/

section PolygonGeometry

variable (M : RibbonGraph.{0})

/-- Interior angle `(k - 2) * π / k` of a Euclidean regular `k`-gon. -/
def regularPolygonInteriorAngle (k : ℕ) : ℝ := ((k : ℝ) - 2) * Real.pi / (k : ℝ)

theorem regularPolygonInteriorAngle_def (k : ℕ) :
    regularPolygonInteriorAngle k = ((k : ℝ) - 2) * Real.pi / (k : ℝ) := (rfl)

theorem regularPolygonInteriorAngle_pos {k : ℕ} (hk : 3 ≤ k) :
    0 < regularPolygonInteriorAngle k := by
  rw [regularPolygonInteriorAngle_def]
  have hk' : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 2 < k)
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  exact div_pos (mul_pos (sub_pos.mpr hk') Real.pi_pos) hk0

/-- Base half-angle `π * (k - 2) / (2 * k)` at each base vertex of the isosceles triangle formed
by one unit-length edge and the center of a regular `k`-gon. -/
def equilateralBaseAngle (k : ℕ) : ℝ := regularPolygonInteriorAngle k / 2

theorem equilateralBaseAngle_def (k : ℕ) :
    equilateralBaseAngle k = regularPolygonInteriorAngle k / 2 := (rfl)

theorem equilateralBaseAngle_pos {k : ℕ} (hk : 3 ≤ k) : 0 < equilateralBaseAngle k :=
  half_pos (regularPolygonInteriorAngle_pos hk)

theorem equilateralBaseAngle_lt_pi_div_two {k : ℕ} (hk : 3 ≤ k) :
    equilateralBaseAngle k < Real.pi / 2 := by
  rw [equilateralBaseAngle_def, regularPolygonInteriorAngle_def]
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlt : ((k : ℝ) - 2) * Real.pi / (k : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hk0]; nlinarith [Real.pi_pos]
  linarith

/-- Circumradius `R_k = 1 / (2 * sin (π / k))` of a unit-side Euclidean regular `k`-gon. -/
def equilateralCircumradius (k : ℕ) : ℝ := 1 / (2 * Real.sin (Real.pi / (k : ℝ)))

theorem equilateralCircumradius_def (k : ℕ) :
    equilateralCircumradius k = 1 / (2 * Real.sin (Real.pi / (k : ℝ))) := (rfl)

theorem equilateralCircumradius_pos {k : ℕ} (hk : 3 ≤ k) : 0 < equilateralCircumradius k := by
  rw [equilateralCircumradius_def]
  exact div_pos one_pos
    (mul_pos two_pos (sin_pi_div_pos (by exact_mod_cast (by omega : 1 < k))))

/-- Apothem (inradius) `h_k = cos (π / k) / (2 * sin (π / k))` of a unit-side Euclidean regular
`k`-gon. -/
def equilateralApothem (k : ℕ) : ℝ :=
  Real.cos (Real.pi / (k : ℝ)) / (2 * Real.sin (Real.pi / (k : ℝ)))

theorem equilateralApothem_def (k : ℕ) :
    equilateralApothem k = Real.cos (Real.pi / (k : ℝ)) / (2 * Real.sin (Real.pi / (k : ℝ))) :=
  (rfl)

theorem equilateralApothem_pos {k : ℕ} (hk : 3 ≤ k) : 0 < equilateralApothem k := by
  rw [equilateralApothem_def]
  exact div_pos (cos_pi_div_pos (by exact_mod_cast (by omega : 2 < k)))
    (mul_pos two_pos (sin_pi_div_pos (by exact_mod_cast (by omega : 1 < k))))

theorem equilateralApothem_sq_add_quarter {k : ℕ} (hk : 3 ≤ k) :
    equilateralApothem k ^ 2 + (1 / 2 : ℝ) ^ 2 = equilateralCircumradius k ^ 2 := by
  rw [equilateralApothem_def, equilateralCircumradius_def]
  have hs : Real.sin (Real.pi / (k : ℝ)) ≠ 0 :=
    (sin_pi_div_pos (by exact_mod_cast (by omega : 1 < k))).ne'
  have hcs := Real.sin_sq_add_cos_sq (Real.pi / (k : ℝ))
  field_simp [hs]
  nlinarith

/-- For every `k ≥ 3`, `2 * equilateralApothem k > 1 / 2` (in fact `≥ 1 / √3 > 0.577`). -/
theorem half_lt_two_mul_equilateralApothem {k : ℕ} (hk : 3 ≤ k) :
    (1 / 2 : ℝ) < 2 * equilateralApothem k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hle3 : Real.pi / (k : ℝ) ≤ Real.pi / 3 :=
    (div_le_div_iff_of_pos_left Real.pi_pos hkpos three_pos).mpr
      (by exact_mod_cast hk)
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / (k : ℝ)) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le hkpos.le)
      (by linarith [Real.pi_pos]) hle3
  have hsin_pos : 0 < Real.sin (Real.pi / (k : ℝ)) :=
    sin_pi_div_pos (by exact_mod_cast (by omega : 1 < k))
  have hsin_lt : Real.sin (Real.pi / (k : ℝ)) < 1 := by
    have hlt_pi2 : Real.pi / (k : ℝ) < Real.pi / 2 :=
      (div_lt_div_iff_of_pos_left Real.pi_pos hkpos two_pos).mpr
        (by exact_mod_cast (by omega : 2 < k))
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [div_pos Real.pi_pos hkpos, Real.pi_pos]) le_rfl hlt_pi2
  rw [equilateralApothem_def]
  have : 2 * (Real.cos (Real.pi / (k : ℝ)) / (2 * Real.sin (Real.pi / (k : ℝ)))) =
      Real.cos (Real.pi / (k : ℝ)) / Real.sin (Real.pi / (k : ℝ)) := by
    field_simp [hsin_pos.ne']
  rw [this, lt_div_iff₀ hsin_pos]
  nlinarith

/-- Total Euclidean cone angle at a vertex `v : M.Vertex` in the equilateral metric. -/
def equilateralVertexAngle (v : M.Vertex) : ℝ :=
  ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.vertexOf d = v),
    regularPolygonInteriorAngle (M.faceDegree (M.faceOf d))

theorem equilateralVertexAngle_def (v : M.Vertex) :
    equilateralVertexAngle M v =
      ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.vertexOf d = v),
        regularPolygonInteriorAngle (M.faceDegree (M.faceOf d)) := (rfl)

theorem equilateralVertexAngle_pos (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f) (v : M.Vertex) :
    0 < equilateralVertexAngle M v := by
  rw [equilateralVertexAngle_def]
  obtain ⟨d₀, hd₀⟩ := M.vertexOf_surjective v
  refine Finset.sum_pos (fun d _ ↦ regularPolygonInteriorAngle_pos (hface (M.faceOf d))) ?_
  exact ⟨d₀, Finset.mem_filter.mpr ⟨Finset.mem_univ d₀, hd₀⟩⟩

/-- For an `n`-angulation (`M.IsRegularFaceMap n`), the cone angle at vertex `v` is
`M.vertexDegree v * ((n - 2) * π / n)`. -/
theorem equilateralVertexAngle_of_isRegularFaceMap {n : ℕ} (hreg : M.IsRegularFaceMap n)
    (v : M.Vertex) :
    equilateralVertexAngle M v =
      (M.vertexDegree v : ℝ) * regularPolygonInteriorAngle n := by
  rw [equilateralVertexAngle_def]
  have hconst : ∀ d ∈ Finset.univ.filter (fun d : M.D ↦ M.vertexOf d = v),
      regularPolygonInteriorAngle (M.faceDegree (M.faceOf d)) = regularPolygonInteriorAngle n := by
    intro d _; rw [(M.isRegularFaceMap_iff n).mp hreg (M.faceOf d)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, M.vertexDegree_def]

/-- Discrete Gauss--Bonnet sum over all map vertices:
`∑ v : M.Vertex, (2 * π - equilateralVertexAngle M v) = 2 * π * M.eulerChar`. -/
theorem sum_equilateralCurvature_eq_two_pi_mul_eulerChar :
    ∑ v : M.Vertex, (2 * Real.pi - equilateralVertexAngle M v) =
      2 * Real.pi * (M.eulerChar : ℝ) := by
  have hsum_ang : ∑ v : M.Vertex, equilateralVertexAngle M v =
      ∑ d : M.D, regularPolygonInteriorAngle (M.faceDegree (M.faceOf d)) := by
    simp_rw [equilateralVertexAngle_def]
    rw [← Finset.sum_fiberwise_of_maps_to (g := M.vertexOf) (fun _ _ ↦ Finset.mem_univ _)]
  have hsum_face : ∑ d : M.D, regularPolygonInteriorAngle (M.faceDegree (M.faceOf d)) =
      ∑ f : M.Face, ((M.faceDegree f : ℝ) - 2) * Real.pi := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := M.faceOf) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hconst : ∀ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f),
        regularPolygonInteriorAngle (M.faceDegree (M.faceOf d)) =
          regularPolygonInteriorAngle (M.faceDegree f) := fun d hd ↦ by
      rw [(Finset.mem_filter.mp hd).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← M.faceDegree_def,
      regularPolygonInteriorAngle_def]
    have hfpos : (M.faceDegree f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M.faceDegree_pos f).ne'
    field_simp [hfpos]
  have h2E : (∑ f : M.Face, (M.faceDegree f : ℝ)) = 2 * (M.edgeCount : ℝ) := by
    exact_mod_cast M.sum_faceDegree_eq_two_mul_edgeCount
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hsum_ang, hsum_face]
  have hF : ∑ f : M.Face, ((M.faceDegree f : ℝ) - 2) * Real.pi =
      (2 * (M.edgeCount : ℝ) - 2 * (M.faceCount : ℝ)) * Real.pi := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h2E, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, M.faceCount_def]
    ring
  rw [hF, M.eulerChar_def, M.vertexCount_def]
  push_cast; ring

/-! ### Part 2: Canonical Isosceles Wedge Coordinates -/

/-- Affine map sending `stdTriangle` onto the Euclidean isosceles wedge `T_k ⊂ ℂ` with vertices
`0`, `1`, and `wedgeApex k = 1/2 + i · equilateralApothem k`. -/
def stdToWedge (k : ℕ) (z : ℂ) : ℂ :=
  ((stdTriBary 1 z + stdTriBary 2 z / 2 : ℝ) : ℂ) +
    ((stdTriBary 2 z * equilateralApothem k : ℝ) : ℂ) * Complex.I

theorem stdToWedge_def (k : ℕ) (z : ℂ) :
    stdToWedge k z =
      ((stdTriBary 1 z + stdTriBary 2 z / 2 : ℝ) : ℂ) +
        ((stdTriBary 2 z * equilateralApothem k : ℝ) : ℂ) * Complex.I := (rfl)

/-- Inverse of `stdToWedge k`, sending `w = x + i y` back to `stdTriangle` coordinates. -/
def wedgeToStd (k : ℕ) (w : ℂ) : ℂ :=
  let c := w.im / equilateralApothem k
  let b := w.re - c / 2
  let a := 1 - b - c
  a • regularPolyVertex 3 0 + b • regularPolyVertex 3 1 + c • regularPolyVertex 3 2

theorem stdToWedge_re (k : ℕ) (z : ℂ) :
    (stdToWedge k z).re = stdTriBary 1 z + stdTriBary 2 z / 2 := by
  simp [stdToWedge_def]

theorem stdToWedge_im (k : ℕ) (z : ℂ) :
    (stdToWedge k z).im = stdTriBary 2 z * equilateralApothem k := by
  simp [stdToWedge_def]

theorem stdTriBary_wedgeToStd (k : ℕ) (w : ℂ) :
    stdTriBary 0 (wedgeToStd k w) = 1 - w.re - w.im / (2 * equilateralApothem k) ∧
    stdTriBary 1 (wedgeToStd k w) = w.re - w.im / (2 * equilateralApothem k) ∧
    stdTriBary 2 (wedgeToStd k w) = w.im / equilateralApothem k := by
  dsimp only [wedgeToStd]
  have h := stdTriBary_comb 0 (a := 1 - (w.re - w.im / equilateralApothem k / 2) -
      w.im / equilateralApothem k)
    (b := w.re - w.im / equilateralApothem k / 2) (c := w.im / equilateralApothem k) (by ring)
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h02 : (0 : Fin 3) + 2 = 2 := rfl
  dsimp only at h
  rw [h01, h02] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2.1]; ring, h.2.2⟩

theorem wedgeToStd_stdToWedge {k : ℕ} (hk : 3 ≤ k) (z : ℂ) :
    wedgeToStd k (stdToWedge k z) = z := by
  have hh : equilateralApothem k ≠ 0 := (equilateralApothem_pos hk).ne'
  have h := stdTriBary_wedgeToStd k (stdToWedge k z)
  rw [stdToWedge_re, stdToWedge_im] at h
  have h2 : stdTriBary 2 (wedgeToStd k (stdToWedge k z)) = stdTriBary 2 z := by
    rw [h.2.2]; field_simp [hh]
  have h1 : stdTriBary 1 (wedgeToStd k (stdToWedge k z)) = stdTriBary 1 z := by
    rw [h.2.1]; field_simp [hh]; ring
  have h0 : stdTriBary 0 (wedgeToStd k (stdToWedge k z)) = stdTriBary 0 z := by
    have hs1 := stdTriBary_sum (wedgeToStd k (stdToWedge k z))
    have hs2 := stdTriBary_sum z
    linarith
  calc wedgeToStd k (stdToWedge k z)
      = stdTriBary 0 (wedgeToStd k (stdToWedge k z)) • regularPolyVertex 3 0 +
          stdTriBary 1 (wedgeToStd k (stdToWedge k z)) • regularPolyVertex 3 1 +
          stdTriBary 2 (wedgeToStd k (stdToWedge k z)) • regularPolyVertex 3 2 :=
        (stdTriBary_reconstruct _).symm
    _ = stdTriBary 0 z • regularPolyVertex 3 0 + stdTriBary 1 z • regularPolyVertex 3 1 +
          stdTriBary 2 z • regularPolyVertex 3 2 := by rw [h0, h1, h2]
    _ = z := stdTriBary_reconstruct z

theorem stdToWedge_wedgeToStd {k : ℕ} (hk : 3 ≤ k) (w : ℂ) :
    stdToWedge k (wedgeToStd k w) = w := by
  have hh : equilateralApothem k ≠ 0 := (equilateralApothem_pos hk).ne'
  have h := stdTriBary_wedgeToStd k w
  apply Complex.ext
  · rw [stdToWedge_re, h.2.1, h.2.2]; field_simp [hh]; ring
  · rw [stdToWedge_im, h.2.2]; field_simp [hh]

theorem continuous_stdToWedge (k : ℕ) : Continuous (stdToWedge k) := by
  unfold stdToWedge
  have hc1 := continuous_stdTriBary 1
  have hc2 := continuous_stdTriBary 2
  fun_prop

theorem continuous_wedgeToStd (k : ℕ) : Continuous (wedgeToStd k) := by
  unfold wedgeToStd
  fun_prop

/-- Criterion for `wedgeToStd k w ∈ stdTriangle` in terms of `w.re` and `w.im`. -/
theorem wedgeToStd_mem_stdTriangle_iff {k : ℕ} (hk : 3 ≤ k) (w : ℂ) :
    wedgeToStd k w ∈ stdTriangle ↔
      0 ≤ w.im ∧ w.im ≤ 2 * equilateralApothem k * w.re ∧
        w.im ≤ 2 * equilateralApothem k * (1 - w.re) := by
  have hh : 0 < equilateralApothem k := equilateralApothem_pos hk
  have h2h : 0 < 2 * equilateralApothem k := mul_pos two_pos hh
  rw [mem_stdTriangle_iff]
  have hb := stdTriBary_wedgeToStd k w
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    rw [hb.1] at h0; rw [hb.2.1] at h1; rw [hb.2.2] at h2
    refine ⟨(div_nonneg_iff.mp h2).elim (fun x ↦ x.1) (fun x ↦ by linarith), ?_, ?_⟩
    · have : w.im / (2 * equilateralApothem k) ≤ w.re := by linarith
      rwa [div_le_iff₀ h2h, mul_comm] at this
    · have : w.im / (2 * equilateralApothem k) ≤ 1 - w.re := by linarith
      rwa [div_le_iff₀ h2h, mul_comm] at this
  · rintro ⟨hy, h1, h2⟩ j
    have h1' : w.im / (2 * equilateralApothem k) ≤ w.re :=
      (div_le_iff₀ h2h).mpr (by linarith)
    have h2' : w.im / (2 * equilateralApothem k) ≤ 1 - w.re :=
      (div_le_iff₀ h2h).mpr (by linarith)
    rcases j with ⟨jv, hjv⟩; interval_cases jv
    · change 0 ≤ stdTriBary 0 (wedgeToStd k w); rw [hb.1]; linarith
    · change 0 ≤ stdTriBary 1 (wedgeToStd k w); rw [hb.2.1]; linarith
    · change 0 ≤ stdTriBary 2 (wedgeToStd k w); rw [hb.2.2]; exact div_nonneg hy hh.le

/-- Homeomorphism of `ℂ` mapping `stdTriangle` onto the Euclidean isosceles wedge `T_k`. -/
def stdToWedgeHomeo (k : ℕ) (hk : 3 ≤ k) : ℂ ≃ₜ ℂ where
  toFun := stdToWedge k
  invFun := wedgeToStd k
  left_inv := wedgeToStd_stdToWedge hk
  right_inv := stdToWedge_wedgeToStd hk
  continuous_toFun := continuous_stdToWedge k
  continuous_invFun := continuous_wedgeToStd k

/-- Apex point `1/2 + i · h_k` of the Euclidean isosceles wedge `T_k`. -/
def wedgeApex (k : ℕ) : ℂ := ((1 / 2 : ℝ) : ℂ) + ((equilateralApothem k : ℝ) : ℂ) * Complex.I

theorem wedgeApex_def (k : ℕ) :
    wedgeApex k = ((1 / 2 : ℝ) : ℂ) + ((equilateralApothem k : ℝ) : ℂ) * Complex.I := (rfl)

@[simp]
theorem wedgeApex_re (k : ℕ) : (wedgeApex k).re = 1 / 2 := by
  simp [wedgeApex_def]

@[simp]
theorem wedgeApex_im (k : ℕ) : (wedgeApex k).im = equilateralApothem k := by
  simp [wedgeApex_def]

theorem stdToWedge_v0 (k : ℕ) : stdToWedge k stdTriV0.val = 0 := by
  have h := stdTriBary_v0
  apply Complex.ext <;> simp [stdToWedge_re, stdToWedge_im, h.2.1, h.2.2]

theorem stdToWedge_v1 (k : ℕ) : stdToWedge k stdTriV1.val = 1 := by
  have h := stdTriBary_v1
  apply Complex.ext <;> simp [stdToWedge_re, stdToWedge_im, h.2.1, h.2.2]

theorem stdToWedge_v2 (k : ℕ) : stdToWedge k stdTriV2.val = wedgeApex k := by
  have h := stdTriBary_v2
  apply Complex.ext <;> simp [stdToWedge_re, stdToWedge_im, wedgeApex, h.2.1, h.2.2]

/-- Rotating `0 - wedgeApex k` by `+2π/k` gives `1 - wedgeApex k`. -/
theorem exp_two_pi_div_mul_sub_wedgeApex {k : ℕ} (hk : 3 ≤ k) :
    Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) * (0 - wedgeApex k) =
      1 - wedgeApex k := by
  have hs : Real.sin (Real.pi / (k : ℝ)) ≠ 0 :=
    (sin_pi_div_pos (by exact_mod_cast (by omega : 1 < k))).ne'
  have hexp : Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((Real.cos (2 * (Real.pi / (k : ℝ))) : ℝ) : ℂ) +
        ((Real.sin (2 * (Real.pi / (k : ℝ))) : ℝ) : ℂ) * Complex.I := by
    rw [show (2 * Real.pi / (k : ℝ)) = 2 * (Real.pi / (k : ℝ)) by ring,
      Complex.exp_ofReal_mul_I]
  rw [hexp, Real.cos_two_mul, Real.sin_two_mul]
  have hcs := Real.sin_sq_add_cos_sq (Real.pi / (k : ℝ))
  apply Complex.ext
  · simp only [zero_sub, wedgeApex, equilateralApothem_def, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.neg_im, Complex.sub_re, Complex.one_re, Complex.mul_im, Complex.add_im]
    field_simp [hs]; nlinarith
  · simp only [zero_sub, wedgeApex, equilateralApothem_def, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.sub_im, Complex.one_im, Complex.mul_re]
    field_simp [hs]
    linear_combination -2 * Real.cos (Real.pi / (k : ℝ)) * hcs

/-- Rotating `1 - wedgeApex k` by `-2π/k` gives `0 - wedgeApex k`. -/
theorem exp_neg_two_pi_div_mul_sub_wedgeApex {k : ℕ} (hk : 3 ≤ k) :
    Complex.exp (((-(2 * Real.pi / (k : ℝ)) : ℝ) : ℂ) * Complex.I) * (1 - wedgeApex k) =
      0 - wedgeApex k := by
  rw [← exp_two_pi_div_mul_sub_wedgeApex hk, ← mul_assoc, ← Complex.exp_add]
  have h0 : ((-(2 * Real.pi / (k : ℝ)) : ℝ) : ℂ) * Complex.I +
      ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero, one_mul]

/-- Polar form `wedgeApex k = R_k * exp(i * equilateralBaseAngle k)`. -/
theorem wedgeApex_eq_circumradius_mul_exp {k : ℕ} (hk : 3 ≤ k) :
    wedgeApex k =
      ((equilateralCircumradius k : ℝ) : ℂ) *
        Complex.exp (((equilateralBaseAngle k : ℝ) : ℂ) * Complex.I) := by
  have hs : Real.sin (Real.pi / (k : ℝ)) ≠ 0 :=
    (sin_pi_div_pos (by exact_mod_cast (by omega : 1 < k))).ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hang : equilateralBaseAngle k = Real.pi / 2 - Real.pi / (k : ℝ) := by
    rw [equilateralBaseAngle_def, regularPolygonInteriorAngle_def]
    field_simp [hk0]
  have hexp : Complex.exp (((equilateralBaseAngle k : ℝ) : ℂ) * Complex.I) =
      ((Real.cos (Real.pi / 2 - Real.pi / (k : ℝ)) : ℝ) : ℂ) +
        ((Real.sin (Real.pi / 2 - Real.pi / (k : ℝ)) : ℝ) : ℂ) * Complex.I := by
    rw [hang, Complex.exp_ofReal_mul_I]
  rw [hexp, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  apply Complex.ext
  · simp only [wedgeApex, equilateralCircumradius_def, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im,
      Complex.add_im]
    field_simp [hs]; ring
  · simp only [wedgeApex, equilateralCircumradius_def, equilateralApothem_def, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.mul_re]
    field_simp [hs]; ring

/-- Rotation around `wedgeApex k` by `-2π/k` sends `1` to `0`. -/
theorem faceStep_apply_one {k : ℕ} (hk : 3 ≤ k) :
    wedgeApex k + Complex.exp (((-(2 * Real.pi / (k : ℝ)) : ℝ) : ℂ) * Complex.I) *
      (1 - wedgeApex k) = 0 := by
  rw [exp_neg_two_pi_div_mul_sub_wedgeApex hk]; ring

/-- `wedgeApex k - 1 = exp(-2πi/k)⁻¹ * ...` — specifically,
`exp(-2πi/k) * (wedgeApex k - 1) = wedgeApex k`. -/
theorem exp_neg_two_pi_div_mul_wedgeApex_sub_one {k : ℕ} (hk : 3 ≤ k) :
    Complex.exp (((-(2 * Real.pi / (k : ℝ)) : ℝ) : ℂ) * Complex.I) * (wedgeApex k - 1) =
      wedgeApex k := by
  have h := exp_neg_two_pi_div_mul_sub_wedgeApex hk
  linear_combination -h

/-- `exp(-2πi/k) * (-1) = exp(i * regularPolygonInteriorAngle k)`. -/
theorem exp_neg_two_pi_div_mul_neg_one {k : ℕ} (hk : 3 ≤ k) :
    Complex.exp (((-(2 * Real.pi / (k : ℝ)) : ℝ) : ℂ) * Complex.I) * (-1) =
      Complex.exp (((regularPolygonInteriorAngle k : ℝ) : ℂ) * Complex.I) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : regularPolygonInteriorAngle k = Real.pi - 2 * Real.pi / (k : ℝ) := by
    rw [regularPolygonInteriorAngle_def]; field_simp [hk0]
  rw [h1, show ((Real.pi - 2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I =
      (Real.pi : ℂ) * Complex.I + ((-(2 * Real.pi / (k : ℝ)) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

end PolygonGeometry

/-! ### Part 3: Edge, Spoke, and Vertex Chart Embeddings -/

section ChartEmbeddings

variable {M : RibbonGraph.{0}} (hconn : M.IsConnected)
  (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)

/-- Open kite/diamond domain in `ℂ` around the open unit edge `(0, 1)` joining the two adjacent
isosceles wedges of `d` (`im ≥ 0`, apothem `h₊`) and `M.edgeRev d` (`im ≤ 0`, apothem `h₋`). -/
@[expose]
def edgeDiamond (M : RibbonGraph.{0}) (d : M.D) : Set ℂ :=
  let hpos := equilateralApothem (M.faceDegree (M.faceOf d))
  let hneg := equilateralApothem (M.faceDegree (M.faceOf (M.edgeRev d)))
  {w : ℂ | w.im < 2 * hpos * w.re ∧ w.im < 2 * hpos * (1 - w.re) ∧
    -w.im < 2 * hneg * w.re ∧ -w.im < 2 * hneg * (1 - w.re)}

theorem isOpen_edgeDiamond (M : RibbonGraph.{0}) (d : M.D) : IsOpen (edgeDiamond M d) := by
  let hpos := equilateralApothem (M.faceDegree (M.faceOf d))
  let hneg := equilateralApothem (M.faceDegree (M.faceOf (M.edgeRev d)))
  have h1 : IsOpen {w : ℂ | w.im < 2 * hpos * w.re} :=
    isOpen_lt Complex.continuous_im (by fun_prop)
  have h2 : IsOpen {w : ℂ | w.im < 2 * hpos * (1 - w.re)} :=
    isOpen_lt Complex.continuous_im (by fun_prop)
  have h3 : IsOpen {w : ℂ | -w.im < 2 * hneg * w.re} :=
    isOpen_lt Complex.continuous_im.neg (by fun_prop)
  have h4 : IsOpen {w : ℂ | -w.im < 2 * hneg * (1 - w.re)} :=
    isOpen_lt Complex.continuous_im.neg (by fun_prop)
  exact h1.inter (h2.inter (h3.inter h4))

theorem half_mem_edgeDiamond (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f) (d : M.D) :
    ((1 / 2 : ℝ) : ℂ) ∈ edgeDiamond M d := by
  have hp : 0 < equilateralApothem (M.faceDegree (M.faceOf d)) :=
    equilateralApothem_pos (hface _)
  have hn : 0 < equilateralApothem (M.faceDegree (M.faceOf (M.edgeRev d))) :=
    equilateralApothem_pos (hface _)
  simp only [edgeDiamond, Set.mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem edgeDiamond_re_mem_Ioo (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f) {d : M.D} {w : ℂ}
    (hw : w ∈ edgeDiamond M d) : 0 < w.re ∧ w.re < 1 := by
  have hp : 0 < equilateralApothem (M.faceDegree (M.faceOf d)) :=
    equilateralApothem_pos (hface _)
  have hn : 0 < equilateralApothem (M.faceDegree (M.faceOf (M.edgeRev d))) :=
    equilateralApothem_pos (hface _)
  rcases hw with ⟨h1, h2, h3, h4⟩
  constructor <;> nlinarith

theorem wedgeToStd_mem_of_edgeDiamond_nonneg (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    {d : M.D} {w : ℂ} (hw : w ∈ edgeDiamond M d) (him : 0 ≤ w.im) :
    wedgeToStd (M.faceDegree (M.faceOf d)) w ∈ stdTriangle := by
  rw [wedgeToStd_mem_stdTriangle_iff (hface _)]
  exact ⟨him, hw.1.le, hw.2.1.le⟩

theorem wedgeToStd_one_sub_mem_of_edgeDiamond_nonpos (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    {d : M.D} {w : ℂ} (hw : w ∈ edgeDiamond M d) (him : w.im ≤ 0) :
    wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w) ∈ stdTriangle := by
  rw [wedgeToStd_mem_stdTriangle_iff (hface _)]
  rcases hw with ⟨_, _, h3, h4⟩
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Continuous map `edgeDiamond M d → EquilateralSurface M hconn` gluing the upper wedge `d` and
rotated lower wedge `M.edgeRev d` across the real segment `(0, 1)`. -/
@[expose]
def equilateralEdgeEmbed (hconn : M.IsConnected) (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    (d : M.D) (w : edgeDiamond M d) : EquilateralSurface M hconn :=
  if him : 0 ≤ w.val.im then
    equilateralQuotMk (hconn := hconn) d
      ⟨wedgeToStd (M.faceDegree (M.faceOf d)) w.val,
        wedgeToStd_mem_of_edgeDiamond_nonneg hface w.property him⟩
  else
    equilateralQuotMk (hconn := hconn) (M.edgeRev d)
      ⟨wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w.val),
        wedgeToStd_one_sub_mem_of_edgeDiamond_nonpos hface w.property (le_of_lt (not_le.mp him))⟩

theorem equilateralEdgeEmbed_of_im_nonneg (d : M.D) (w : edgeDiamond M d) (him : 0 ≤ w.val.im) :
    equilateralEdgeEmbed hconn hface d w =
      equilateralQuotMk (hconn := hconn) d
        ⟨wedgeToStd (M.faceDegree (M.faceOf d)) w.val,
          wedgeToStd_mem_of_edgeDiamond_nonneg hface w.property him⟩ := by
  unfold equilateralEdgeEmbed; exact dite_eq_left him

theorem equilateralEdgeEmbed_of_im_neg (d : M.D) (w : edgeDiamond M d) (him : w.val.im < 0) :
    equilateralEdgeEmbed hconn hface d w =
      equilateralQuotMk (hconn := hconn) (M.edgeRev d)
        ⟨wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w.val),
          wedgeToStd_one_sub_mem_of_edgeDiamond_nonpos hface w.property him.le⟩ := by
  unfold equilateralEdgeEmbed; exact dite_eq_right (not_le.mpr him)

theorem equilateralEdgeEmbed_of_im_zero (d : M.D) (w : edgeDiamond M d) (hz : w.val.im = 0) :
    equilateralQuotMk (hconn := hconn) d
      ⟨wedgeToStd (M.faceDegree (M.faceOf d)) w.val,
        wedgeToStd_mem_of_edgeDiamond_nonneg hface w.property (le_of_eq hz.symm)⟩ =
    equilateralQuotMk (hconn := hconn) (M.edgeRev d)
      ⟨wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w.val),
        wedgeToStd_one_sub_mem_of_edgeDiamond_nonpos hface w.property (le_of_eq hz)⟩ := by
  have hb1 := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf d)) w.val
  have hb2 := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w.val)
  have hre := edgeDiamond_re_mem_Ioo hface w.property
  simp only [hz, zero_div, sub_zero, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im] at hb1 hb2
  let s : I := ⟨w.val.re, hre.1.le, hre.2.le⟩
  have hsb0 := stdTriBary_regularPolyParam_three 0 s
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h02 : (0 : Fin 3) + 2 = 2 := rfl
  rw [h01, h02] at hsb0
  have hsb1 := stdTriBary_regularPolyParam_three 0 (unitInterval.symm s)
  rw [h01, h02, unitInterval.coe_symm_eq] at hsb1
  have hz1 : (⟨wedgeToStd (M.faceDegree (M.faceOf d)) w.val,
      wedgeToStd_mem_of_edgeDiamond_nonneg hface w.property (le_of_eq hz.symm)⟩ : stdTriangle) =
      ⟨regularPolyParam 3 0 s, regularPolyParam_mem_regularPolygon 3 0 s⟩ :=
    stdTriangle_ext_bary (by linarith [hb1.1, hsb0.1]) (by linarith [hb1.2.1, hsb0.2.1])
      (by linarith [hb1.2.2, hsb0.2.2])
  have hz2 : (⟨wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w.val),
      wedgeToStd_one_sub_mem_of_edgeDiamond_nonpos hface w.property (le_of_eq hz)⟩ : stdTriangle) =
      ⟨regularPolyParam 3 0 (unitInterval.symm s), regularPolyParam_mem_regularPolygon 3 0 _⟩ :=
    stdTriangle_ext_bary (by linarith [hb2.1, hsb1.1]) (by linarith [hb2.2.1, hsb1.2.1])
      (by linarith [hb2.2.2, hsb1.2.2])
  rw [hz1, hz2]
  exact equilateralQuotMk_side0 d s

theorem continuous_equilateralEdgeEmbed (d : M.D) :
    Continuous (equilateralEdgeEmbed hconn hface d) := by
  let Spos : Set (edgeDiamond M d) := {w | 0 ≤ w.val.im}
  let Sneg : Set (edgeDiamond M d) := {w | w.val.im ≤ 0}
  have hpos_closed : IsClosed Spos :=
    isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtypeVal)
  have hneg_closed : IsClosed Sneg :=
    isClosed_le (Complex.continuous_im.comp continuous_subtypeVal) continuous_const
  let fpos : Spos → EquilateralSurface M hconn := fun w ↦
    equilateralQuotMk (hconn := hconn) d
      ⟨wedgeToStd (M.faceDegree (M.faceOf d)) w.val.val,
        wedgeToStd_mem_of_edgeDiamond_nonneg hface w.val.property w.property⟩
  let fneg : Sneg → EquilateralSurface M hconn := fun w ↦
    equilateralQuotMk (hconn := hconn) (M.edgeRev d)
      ⟨wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w.val.val),
        wedgeToStd_one_sub_mem_of_edgeDiamond_nonpos hface w.val.property w.property⟩
  have hc_pos : Continuous fpos :=
    (continuous_equilateralQuotMk d).comp
      (Continuous.subtype_mk
        ((continuous_wedgeToStd _).comp (continuous_subtypeVal.comp continuous_subtypeVal)) _)
  have hc_neg : Continuous fneg :=
    (continuous_equilateralQuotMk (M.edgeRev d)).comp
      (Continuous.subtype_mk
        ((continuous_wedgeToStd _).comp
          (continuous_const.sub (continuous_subtypeVal.comp continuous_subtypeVal))) _)
  have hcov : Spos ∪ Sneg = univ := eq_univ_of_forall fun w ↦ le_total 0 w.val.im
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hpos_closed hneg_closed
  · rw [continuousOn_iff_continuous_domRestrict]
    refine hc_pos.congr fun ⟨w, hw⟩ ↦ ?_
    change fpos ⟨w, hw⟩ = equilateralEdgeEmbed hconn hface d w
    dsimp only [fpos, equilateralEdgeEmbed]
    split_ifs with hge
    · rfl
    · exact (hge hw).elim
  · rw [continuousOn_iff_continuous_domRestrict]
    refine hc_neg.congr fun ⟨w, hw⟩ ↦ ?_
    change fneg ⟨w, hw⟩ = equilateralEdgeEmbed hconn hface d w
    dsimp only [fneg, equilateralEdgeEmbed]
    split_ifs with hge
    · exact (equilateralEdgeEmbed_of_im_zero hconn hface d w (le_antisymm hw hge)).symm
    · rfl

end ChartEmbeddings

end TauCeti

/-! ### Part 4: Spoke, Face, and Vertex Cone Embeddings -/

namespace TauCeti

open PaperLib
section SpokeFaceVert

variable {M : RibbonGraph.{0}} (hconn : M.IsConnected)
  (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)

private theorem edgeDiamond_bary_pos_upper (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    {d : M.D} {w : edgeDiamond M d} :
    0 < stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) ∧
    0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) := by
  have hk : 3 ≤ M.faceDegree (M.faceOf d) := hface _
  have hh : 0 < 2 * equilateralApothem (M.faceDegree (M.faceOf d)) :=
    mul_pos two_pos (equilateralApothem_pos hk)
  have hb := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf d)) w.val
  have hlt1 : w.val.im / (2 * equilateralApothem (M.faceDegree (M.faceOf d))) < w.val.re :=
    (div_lt_iff₀ hh).mpr (by linarith [w.property.1])
  have hlt2 : w.val.im / (2 * equilateralApothem (M.faceDegree (M.faceOf d))) < 1 - w.val.re :=
    (div_lt_iff₀ hh).mpr (by linarith [w.property.2.1])
  exact ⟨by linarith [hb.1], by linarith [hb.2.1]⟩

private theorem edgeDiamond_bary_pos_lower (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    {d : M.D} {w : edgeDiamond M d} :
    0 < stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w.val)) ∧
    0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w.val)) := by
  have hk : 3 ≤ M.faceDegree (M.faceOf (M.edgeRev d)) := hface _
  have hh : 0 < 2 * equilateralApothem (M.faceDegree (M.faceOf (M.edgeRev d))) :=
    mul_pos two_pos (equilateralApothem_pos hk)
  have hb := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w.val)
  rcases w.property with ⟨_, _, h3, h4⟩
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub] at hb
  have hlt1 : -w.val.im / (2 * equilateralApothem (M.faceDegree (M.faceOf
      (M.edgeRev d)))) < w.val.re :=
    (div_lt_iff₀ hh).mpr (by linarith)
  have hlt2 :
      -w.val.im / (2 * equilateralApothem (M.faceDegree (M.faceOf (M.edgeRev d)))) < 1 - w.val.re :=
    (div_lt_iff₀ hh).mpr (by linarith)
  exact ⟨by linarith [hb.1], by linarith [hb.2.1]⟩

private theorem equilateralEdgeEmbed_upper_ne_lower (d : M.D)
    (w₁ w₂ : edgeDiamond M d) (hi1 : 0 ≤ w₁.val.im) (hi2 : w₂.val.im < 0) :
    equilateralQuotMk (hconn := hconn) d
      ⟨wedgeToStd (M.faceDegree (M.faceOf d)) w₁.val,
        wedgeToStd_mem_of_edgeDiamond_nonneg hface w₁.property hi1⟩ ≠
    equilateralQuotMk (hconn := hconn) (M.edgeRev d)
      ⟨wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w₂.val),
        wedgeToStd_one_sub_mem_of_edgeDiamond_nonpos hface w₂.property hi2.le⟩ := by
  intro h
  have hk1 : 3 ≤ M.faceDegree (M.faceOf d) := hface _
  have hk2 : 3 ≤ M.faceDegree (M.faceOf (M.edgeRev d)) := hface _
  have hd_ne : d ≠ M.edgeRev d := (M.edgeRev_ne d).symm
  by_cases hi1_zero : w₁.val.im = 0
  · rw [equilateralEdgeEmbed_of_im_zero hconn hface d w₁ hi1_zero] at h
    have hc := congrArg (centerHeight (hconn := hconn)) h
    simp only [centerHeight_equilateralQuotMk] at hc
    have hb1 := (stdTriBary_wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w₁.val)).2.2
    have hb2 := (stdTriBary_wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w₂.val)).2.2
    have hh2 : 0 < equilateralApothem (M.faceDegree (M.faceOf (M.edgeRev d))) :=
      equilateralApothem_pos hk2
    simp only [Complex.sub_im, Complex.one_im, zero_sub, hi1_zero, neg_zero, zero_div] at hb1 hb2
    have hpos2 : 0 < -w₂.val.im / equilateralApothem (M.faceDegree (M.faceOf (M.edgeRev d))) :=
      div_pos (by linarith) hh2
    linarith
  · have hi1_pos : 0 < w₁.val.im := lt_of_le_of_ne hi1 (Ne.symm hi1_zero)
    rw [equilateralQuotMk_eq_iff] at h
    have hb1 := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf d)) w₁.val
    have hh1 : 0 < equilateralApothem (M.faceDegree (M.faceOf d)) := equilateralApothem_pos hk1
    have hc1_pos : 0 < stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d)) w₁.val) := by
      rw [hb1.2.2]; exact div_pos hi1_pos hh1
    have hpos1 := edgeDiamond_bary_pos_upper hface (w := w₁)
    have hsum1 := stdTriBary_sum (wedgeToStd (M.faceDegree (M.faceOf d)) w₁.val)
    rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, heq⟩
    · linarith [hpos1.1, hpos1.2]
    · linarith
    · linarith
    · rcases hs with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hpos1.1, hpos1.2]
    · exact hd_ne (congrArg Prod.fst heq)

/-- Injectivity of `equilateralEdgeEmbed` on `edgeDiamond M d`. -/
theorem equilateralEdgeEmbed_injective (d : M.D) :
    Function.Injective (equilateralEdgeEmbed hconn hface d) := by
  intro w₁ w₂ h
  have hk1 : 3 ≤ M.faceDegree (M.faceOf d) := hface _
  have hk2 : 3 ≤ M.faceDegree (M.faceOf (M.edgeRev d)) := hface _
  have hd_ne : d ≠ M.edgeRev d := (M.edgeRev_ne d).symm
  dsimp only [equilateralEdgeEmbed] at h
  by_cases hi1 : 0 ≤ w₁.val.im
  · rw [dite_eq_left hi1] at h
    by_cases hi2 : 0 ≤ w₂.val.im
    · rw [dite_eq_left hi2] at h
      rw [equilateralQuotMk_eq_iff] at h
      have hpos1 := edgeDiamond_bary_pos_upper hface (w := w₁)
      have hsum1 := stdTriBary_sum (wedgeToStd (M.faceDegree (M.faceOf d)) w₁.val)
      rcases h with ⟨_, _⟩ | ⟨_, _, hv⟩ | ⟨_, _, _, _, he⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, heq⟩
      · linarith [hpos1.1, hpos1.2]
      · rcases hv with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
          linarith [hpos1.1, hpos1.2]
      · rcases he with ⟨_, hz⟩ | ⟨hne, _, _⟩
        · have hval := congrArg Subtype.val hz
          exact Subtype.ext ((stdToWedge_wedgeToStd hk1 w₁.val).symm.trans
            ((congrArg (stdToWedge _) hval).trans (stdToWedge_wedgeToStd hk1 w₂.val)))
        · exact absurd hne hd_ne
      · rcases hs with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
          linarith [hpos1.1, hpos1.2]
      · have hval := congrArg (fun p : M.D × stdTriangle ↦ p.2.val) heq
        exact Subtype.ext ((stdToWedge_wedgeToStd hk1 w₁.val).symm.trans
          ((congrArg (stdToWedge _) hval).trans (stdToWedge_wedgeToStd hk1 w₂.val)))
    · rw [dite_eq_right hi2] at h
      exact absurd h (equilateralEdgeEmbed_upper_ne_lower hconn hface d w₁ w₂ hi1 (not_le.mp hi2))
  · rw [dite_eq_right hi1] at h
    by_cases hi2 : 0 ≤ w₂.val.im
    · rw [dite_eq_left hi2] at h
      exact absurd h.symm
        (equilateralEdgeEmbed_upper_ne_lower hconn hface d w₂ w₁ hi2 (not_le.mp hi1))
    · rw [dite_eq_right hi2] at h
      push Not at hi1 hi2
      rw [equilateralQuotMk_eq_iff] at h
      have hb1 := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w₁.val)
      have hh2 : 0 < equilateralApothem (M.faceDegree (M.faceOf (M.edgeRev d))) :=
        equilateralApothem_pos hk2
      have hc1_pos :
          0 < stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w₁.val)) := by
        rw [hb1.2.2]; simp only [Complex.sub_im, Complex.one_im, zero_sub]
        exact div_pos (by linarith) hh2
      have hpos1 := edgeDiamond_bary_pos_lower hface (w := w₁)
      have hsum1 :=
        stdTriBary_sum (wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w₁.val))
      rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, heq⟩
      · linarith [hpos1.1, hpos1.2]
      · linarith
      · linarith
      · rcases hs with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hpos1.1, hpos1.2]
      · have hval := congrArg (fun p : M.D × stdTriangle ↦ p.2.val) heq
        have hsub : 1 - w₁.val = 1 - w₂.val :=
          (stdToWedge_wedgeToStd hk2 (1 - w₁.val)).symm.trans
            ((congrArg (stdToWedge _) hval).trans (stdToWedge_wedgeToStd hk2 (1 - w₂.val)))
        exact Subtype.ext (by linear_combination -hsub)

/-- Open kite/diamond domain around the open right spoke `side 1` of dart `d`:
in wedge coordinates of `d`, the segment from `1` (`c = 0`) to `wedgeApex k₁` (`c = 1`) is
parameterized by `s ∈ (0, 1)` as `1 + s * (wedgeApex k₁ - 1)`. Rotating around `wedgeApex k₁`
is cumbersome when `M.faceOf d` and `M.faceOf (M.facePerm d)` are the SAME face (`M.faceDegree`),
so in FACT both `d` and `M.facePerm d` belong to the SAME face `M.faceOf d` and have the SAME
apothem `h = equilateralApothem (M.faceDegree (M.faceOf d))`!
Indeed, `M.faceOf (M.facePerm d) = M.faceOf d`, so the Euclidean rotation around `wedgeApex k` by
`+2π/k` (`w ↦ wedgeApex k + exp(2πi/k) * (w - wedgeApex k)`) glues the right half of `T_k` (for `d`)
isometrically to the left half of `T_k` (for `M.facePerm d`) along the shared spoke! -/
@[expose]
def spokeRotToNext (k : ℕ) (w : ℂ) : ℂ :=
  wedgeApex k + Complex.exp (((-(2 * Real.pi / (k : ℝ)) : ℝ) : ℂ) * Complex.I) * (w - wedgeApex k)

theorem spokeRotToNext_def (k : ℕ) (w : ℂ) :
    spokeRotToNext k w =
      wedgeApex k +
        Complex.exp (((-(2 * Real.pi / (k : ℝ)) : ℝ) : ℂ) * Complex.I) * (w - wedgeApex k) := rfl

/-- Planar rotation by `+2π / k` about `wedgeApex k`
(`w ↦ wedgeApex k + exp(2πi / k) * (w - wedgeApex k)`), inverse to `spokeRotToNext k`. -/
@[expose]
def spokeRotFromNext (k : ℕ) (w : ℂ) : ℂ :=
  wedgeApex k + Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) * (w - wedgeApex k)

theorem spokeRotFromNext_def (k : ℕ) (w : ℂ) :
    spokeRotFromNext k w =
      wedgeApex k +
        Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) * (w - wedgeApex k) := rfl

theorem continuous_spokeRotFromNext (k : ℕ) : Continuous (spokeRotFromNext k) := by
  unfold spokeRotFromNext; fun_prop

theorem continuous_spokeRotToNext (k : ℕ) : Continuous (spokeRotToNext k) := by
  unfold spokeRotToNext; fun_prop

theorem spokeRotToNext_fromNext (k : ℕ) (w : ℂ) :
    spokeRotToNext k (spokeRotFromNext k w) = w := by
  simp only [spokeRotToNext, spokeRotFromNext, add_sub_cancel_left, ← mul_assoc, ← Complex.exp_add]
  have h0 : ((-(2 * Real.pi / (k : ℝ)) : ℝ) : ℂ) * Complex.I +
      ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero, one_mul]; ring

theorem spokeRotFromNext_toNext (k : ℕ) (w : ℂ) :
    spokeRotFromNext k (spokeRotToNext k w) = w := by
  simp only [spokeRotToNext, spokeRotFromNext, add_sub_cancel_left, ← mul_assoc, ← Complex.exp_add]
  have h0 : ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I +
      ((-(2 * Real.pi / (k : ℝ)) : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero, one_mul]; ring

/-- Explicit affine formula `spokeRotFromNext k w = 1 + exp(2πi / k) * w` around `0 ↦ 1`. -/
theorem spokeRotFromNext_eq_one_add {k : ℕ} (hk : 3 ≤ k) (w : ℂ) :
    spokeRotFromNext k w =
      1 + Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) * w := by
  have h0 := exp_two_pi_div_mul_sub_wedgeApex hk
  rw [spokeRotFromNext, show w - wedgeApex k = w + (0 - wedgeApex k) by ring, mul_add, h0]
  ring

/-- Open Euclidean kite domain in `ℂ` straddling the shared open spoke between `d` (on the left of
the ray from `wedgeApex k` through `1`, i.e. `stdTriBary 0 (wedgeToStd k w) ≥ 0`) and
`M.facePerm d` (on the right of that ray, mapped into `T_k` via `spokeRotToNext k`). -/
@[expose]
def spokeDiamond (k : ℕ) : Set ℂ :=
  {w : ℂ |
    (0 < w.im ∧ w.im < 2 * equilateralApothem k * w.re) ∧
    (0 < (spokeRotToNext k w).im ∧
      (spokeRotToNext k w).im < 2 * equilateralApothem k * (1 - (spokeRotToNext k w).re))}

theorem mem_spokeDiamond_iff (k : ℕ) (w : ℂ) :
    w ∈ spokeDiamond k ↔
      (0 < w.im ∧ w.im < 2 * equilateralApothem k * w.re) ∧
      (0 < (spokeRotToNext k w).im ∧
        (spokeRotToNext k w).im < 2 * equilateralApothem k * (1 - (spokeRotToNext k w).re)) :=
  (Iff.rfl)

theorem isOpen_spokeDiamond (k : ℕ) : IsOpen (spokeDiamond k) := by
  have h1 : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have h2 : IsOpen {w : ℂ | w.im < 2 * equilateralApothem k * w.re} :=
    isOpen_lt Complex.continuous_im (by fun_prop)
  have h3 : IsOpen {w : ℂ | 0 < (spokeRotToNext k w).im} :=
    isOpen_lt continuous_const (Complex.continuous_im.comp (by unfold spokeRotToNext; fun_prop))
  have h4 : IsOpen {w : ℂ |
      (spokeRotToNext k w).im < 2 * equilateralApothem k * (1 - (spokeRotToNext k w).re)} :=
    isOpen_lt (Complex.continuous_im.comp (by unfold spokeRotToNext; fun_prop))
      (continuous_const.mul (continuous_const.sub
        (Complex.continuous_re.comp (by unfold spokeRotToNext; fun_prop))))
  exact (h1.inter h2).inter (h3.inter h4)

/-- Along the shared spoke ray `w_s = wedgeApex k + (1 - s) * (1 - wedgeApex k)` (`0 < s < 1`),
`spokeRotToNext k w_s = wedgeApex k + (1 - s) * (0 - wedgeApex k)` and `w_s ∈ spokeDiamond k`. -/
theorem spokeMidpoint_mem_spokeDiamond {k : ℕ} (hk : 3 ≤ k) :
    ((1 : ℂ) + wedgeApex k) / 2 ∈ spokeDiamond k := by
  have hh : 0 < equilateralApothem k := equilateralApothem_pos hk
  set w₀ : ℂ := ((1 : ℂ) + wedgeApex k) / 2
  have hw0_eq : w₀ = wedgeApex k + ((1 / 2 : ℝ) : ℂ) * (1 - wedgeApex k) := by
    dsimp only [w₀]; push_cast; ring
  have hrot0 : spokeRotToNext k w₀ = wedgeApex k + ((1 / 2 : ℝ) : ℂ) * (0 - wedgeApex k) := by
    rw [spokeRotToNext, hw0_eq, add_sub_cancel_left, ← mul_assoc,
      mul_comm (Complex.exp _) ((1 / 2 : ℝ) : ℂ), mul_assoc,
      exp_neg_two_pi_div_mul_sub_wedgeApex hk]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hw0_eq]; simp only [wedgeApex, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, zero_add, Complex.sub_re,
      Complex.one_re, Complex.sub_im, Complex.one_im, mul_zero, add_zero]
    linarith
  · rw [hw0_eq]; simp only [wedgeApex, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
      sub_zero, mul_one, add_zero, zero_add, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im]
    linarith
  · rw [hrot0]; simp only [wedgeApex, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, zero_add, Complex.sub_re,
      Complex.zero_re, Complex.sub_im, Complex.zero_im, mul_zero, add_zero]
    linarith
  · rw [hrot0]; simp only [wedgeApex, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
      sub_zero, mul_one, add_zero, zero_add, Complex.sub_re, Complex.zero_re, Complex.sub_im,
      Complex.zero_im]
    linarith

/-- Exact linear relation between `stdTriBary 1 (wedgeToStd k (spokeRotToNext k w))` and
`stdTriBary 0 (wedgeToStd k w)` across the shared spoke. -/
theorem spokeRotToNext_bary1_eq_neg_bary0 {k : ℕ} (hk : 3 ≤ k) (w : ℂ) :
    stdTriBary 1 (wedgeToStd k (spokeRotToNext k w)) = -stdTriBary 0 (wedgeToStd k w) := by
  have hs : Real.sin (Real.pi / (k : ℝ)) ≠ 0 :=
    (sin_pi_div_pos (by exact_mod_cast (by omega : 1 < k))).ne'
  have hc : Real.cos (Real.pi / (k : ℝ)) ≠ 0 :=
    (cos_pi_div_pos (by exact_mod_cast (by omega : 2 < k))).ne'
  have hb0 := (stdTriBary_wedgeToStd k w).1
  have hb1 := (stdTriBary_wedgeToStd k (spokeRotToNext k w)).2.1
  have hexp : Complex.exp (((-(2 * Real.pi / (k : ℝ)) : ℝ) : ℂ) * Complex.I) =
      ((Real.cos (2 * (Real.pi / (k : ℝ))) : ℝ) : ℂ) -
        ((Real.sin (2 * (Real.pi / (k : ℝ))) : ℝ) : ℂ) * Complex.I := by
    have h1 : (-(2 * Real.pi / (k : ℝ)) : ℝ) = -(2 * (Real.pi / (k : ℝ))) := by ring
    rw [h1, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hb0, hb1]
  dsimp only [spokeRotToNext]
  rw [hexp, Real.cos_two_mul, Real.sin_two_mul]
  have hcs := Real.sin_sq_add_cos_sq (Real.pi / (k : ℝ))
  simp only [wedgeApex, equilateralApothem_def, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero, zero_add]
  field_simp [hs, hc]
  linear_combination (-(2 - 4 * w.re) * Real.cos (Real.pi / (k : ℝ)) *
    Real.sin (Real.pi / (k : ℝ))) * hcs

theorem wedgeToStd_mem_of_spokeDiamond_left {k : ℕ} (hk : 3 ≤ k) {w : ℂ}
    (hw : w ∈ spokeDiamond k) (hleft : w.im ≤ 2 * equilateralApothem k * (1 - w.re)) :
    wedgeToStd k w ∈ stdTriangle := by
  rw [wedgeToStd_mem_stdTriangle_iff hk]
  exact ⟨hw.1.1.le, hw.1.2.le, hleft⟩

theorem wedgeToStd_spokeRotToNext_mem_of_spokeDiamond_right {k : ℕ} (hk : 3 ≤ k) {w : ℂ}
    (hw : w ∈ spokeDiamond k) (hright : 2 * equilateralApothem k * (1 - w.re) ≤ w.im) :
    wedgeToStd k (spokeRotToNext k w) ∈ stdTriangle := by
  have hh : 0 < equilateralApothem k := equilateralApothem_pos hk
  rw [wedgeToStd_mem_stdTriangle_iff hk]
  refine ⟨hw.2.1.le, ?_, hw.2.2.le⟩
  have hrel := spokeRotToNext_bary1_eq_neg_bary0 hk w
  have hb0 := (stdTriBary_wedgeToStd k w).1
  have hb1 := (stdTriBary_wedgeToStd k (spokeRotToNext k w)).2.1
  have ha_nonpos : stdTriBary 0 (wedgeToStd k w) ≤ 0 := by
    rw [hb0]
    have : (1 - w.re) ≤ w.im / (2 * equilateralApothem k) :=
      (le_div_iff₀ (mul_pos two_pos hh)).mpr (by linarith)
    linarith
  have hb1_nonneg : 0 ≤ stdTriBary 1 (wedgeToStd k (spokeRotToNext k w)) := by linarith
  rw [hb1] at hb1_nonneg
  have : (spokeRotToNext k w).im / (2 * equilateralApothem k) ≤ (spokeRotToNext k w).re := by
    linarith
  have := (div_le_iff₀ (mul_pos two_pos hh)).mp this
  linarith

/-- Continuous injective embedding gluing the `d`-wedge (`a ≥ 0`) and `(M.facePerm d)`-wedge
(`a ≤ 0`) across open spoke `side 1`. -/
@[expose]
def equilateralSpokeEmbed (hconn : M.IsConnected) (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    (d : M.D) (w : spokeDiamond (M.faceDegree (M.faceOf d))) : EquilateralSurface M hconn :=
  if hleft :
      w.val.im ≤ 2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w.val.re) then
    equilateralQuotMk (hconn := hconn) d
      ⟨wedgeToStd (M.faceDegree (M.faceOf d)) w.val,
        wedgeToStd_mem_of_spokeDiamond_left (hface _) w.property hleft⟩
  else
    equilateralQuotMk (hconn := hconn) (M.facePerm d)
      ⟨wedgeToStd (M.faceDegree (M.faceOf d))
          (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val),
        wedgeToStd_spokeRotToNext_mem_of_spokeDiamond_right (hface _) w.property
          (le_of_lt (not_le.mp hleft))⟩

theorem equilateralSpokeEmbed_on_line (d : M.D)
    (w : spokeDiamond (M.faceDegree (M.faceOf d)))
    (heq : w.val.im = 2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w.val.re)) :
    equilateralQuotMk (hconn := hconn) d
      ⟨wedgeToStd (M.faceDegree (M.faceOf d)) w.val,
        wedgeToStd_mem_of_spokeDiamond_left (hface _) w.property heq.le⟩ =
    equilateralQuotMk (hconn := hconn) (M.facePerm d)
      ⟨wedgeToStd (M.faceDegree (M.faceOf d))
          (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val),
        wedgeToStd_spokeRotToNext_mem_of_spokeDiamond_right (hface _) w.property heq.ge⟩ := by
  have hk : 3 ≤ M.faceDegree (M.faceOf d) := hface _
  have hh : 0 < equilateralApothem (M.faceDegree (M.faceOf d)) := equilateralApothem_pos hk
  rw [equilateralQuotMk_eq_iff]
  have hb1 := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf d)) w.val
  have hb2 := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf d))
    (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val)
  have ha0 : stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) = 0 := by
    rw [hb1.1, heq]; field_simp [hh.ne']; ring
  have hb2_0 : stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf d))
      (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val)) = 0 := by
    rw [spokeRotToNext_bary1_eq_neg_bary0 hk, ha0, neg_zero]
  set c := w.val.im / equilateralApothem (M.faceDegree (M.faceOf d))
  have hc_pos : 0 < c := div_pos w.property.1.1 hh
  have hc_lt1 : c < 1 := by
    have : w.val.im < equilateralApothem (M.faceDegree (M.faceOf d)) := by
      have h1 := w.property.1.2
      linarith
    exact (div_lt_one hh).mpr this
  have hw_ray : w.val = wedgeApex (M.faceDegree (M.faceOf d)) +
      ((1 - c : ℝ) : ℂ) * (1 - wedgeApex (M.faceDegree (M.faceOf d))) := by
    apply Complex.ext
    · simp only [wedgeApex, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.sub_re,
        Complex.one_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.one_im, mul_one, add_zero,
        zero_add]
      have : 1 - w.val.re - c / 2 = 0 := by
        have hc2 : w.val.im / (2 * equilateralApothem (M.faceDegree (M.faceOf d))) = c / 2 := by
          dsimp only [c]; ring
        rw [← hc2, ← hb1.1]; exact ha0
      linarith
    · simp only [wedgeApex, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, zero_add, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im, mul_zero, add_zero]
      have hc_im : c * equilateralApothem (M.faceDegree (M.faceOf d)) = w.val.im :=
        div_mul_cancel₀ w.val.im hh.ne'
      linarith
  have hrot_ray : spokeRotToNext (M.faceDegree (M.faceOf d)) w.val =
      wedgeApex (M.faceDegree (M.faceOf d)) +
        ((1 - c : ℝ) : ℂ) * (0 - wedgeApex (M.faceDegree (M.faceOf d))) := by
    rw [spokeRotToNext, hw_ray, add_sub_cancel_left, ← mul_assoc,
      mul_comm (Complex.exp _) ((1 - c : ℝ) : ℂ), mul_assoc,
      exp_neg_two_pi_div_mul_sub_wedgeApex hk]
  have hc2_eq : stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d))
      (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val)) =
      stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) := by
    rw [hb2.2.2, hb1.2.2, hrot_ray]
    simp only [wedgeApex, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, zero_add, Complex.sub_re, Complex.zero_re,
      Complex.sub_im, Complex.zero_im, mul_zero, add_zero]
    field_simp [hh.ne']; ring
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, hc2_eq,
    Or.inr (Or.inr (Or.inl ⟨ha0, hb2_0, rfl⟩))⟩)))
  · change 0 < stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val)
    rw [hb1.2.2]; exact hc_pos
  · change stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) < 1
    rw [hb1.2.2]; exact hc_lt1

theorem equilateralSpokeEmbed_of_le (d : M.D) (w : spokeDiamond (M.faceDegree (M.faceOf d)))
    (hle : w.val.im ≤ 2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w.val.re)) :
    equilateralSpokeEmbed hconn hface d w =
      equilateralQuotMk (hconn := hconn) d
        ⟨wedgeToStd (M.faceDegree (M.faceOf d)) w.val,
          wedgeToStd_mem_of_spokeDiamond_left (hface _) w.property hle⟩ := by
  unfold equilateralSpokeEmbed; exact dite_eq_left hle

theorem equilateralSpokeEmbed_of_gt (d : M.D) (w : spokeDiamond (M.faceDegree (M.faceOf d)))
    (hgt : 2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w.val.re) < w.val.im) :
    equilateralSpokeEmbed hconn hface d w =
      equilateralQuotMk (hconn := hconn) (M.facePerm d)
        ⟨wedgeToStd (M.faceDegree (M.faceOf d))
            (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val),
          wedgeToStd_spokeRotToNext_mem_of_spokeDiamond_right (hface _) w.property hgt.le⟩ := by
  unfold equilateralSpokeEmbed; exact dite_eq_right (not_le.mpr hgt)

theorem continuous_equilateralSpokeEmbed (d : M.D) :
    Continuous (equilateralSpokeEmbed hconn hface d) := by
  let Sleft : Set (spokeDiamond (M.faceDegree (M.faceOf d))) :=
    {w | w.val.im ≤ 2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w.val.re)}
  let Sright : Set (spokeDiamond (M.faceDegree (M.faceOf d))) :=
    {w | 2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w.val.re) ≤ w.val.im}
  have hl_closed : IsClosed Sleft :=
    isClosed_le (Complex.continuous_im.comp continuous_subtypeVal)
      (continuous_const.mul
        (continuous_const.sub (Complex.continuous_re.comp continuous_subtypeVal)))
  have hr_closed : IsClosed Sright :=
    isClosed_le (continuous_const.mul
      (continuous_const.sub (Complex.continuous_re.comp continuous_subtypeVal)))
      (Complex.continuous_im.comp continuous_subtypeVal)
  let fleft : Sleft → EquilateralSurface M hconn := fun w ↦
    equilateralQuotMk (hconn := hconn) d
      ⟨wedgeToStd (M.faceDegree (M.faceOf d)) w.val.val,
        wedgeToStd_mem_of_spokeDiamond_left (hface _) w.val.property w.property⟩
  let fright : Sright → EquilateralSurface M hconn := fun w ↦
    equilateralQuotMk (hconn := hconn) (M.facePerm d)
      ⟨wedgeToStd (M.faceDegree (M.faceOf d))
          (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val.val),
        wedgeToStd_spokeRotToNext_mem_of_spokeDiamond_right (hface _) w.val.property w.property⟩
  have hcl : Continuous fleft :=
    (continuous_equilateralQuotMk d).comp
      (Continuous.subtype_mk
        ((continuous_wedgeToStd _).comp (continuous_subtypeVal.comp continuous_subtypeVal)) _)
  have hcr : Continuous fright :=
    (continuous_equilateralQuotMk (M.facePerm d)).comp
      (Continuous.subtype_mk
        ((continuous_wedgeToStd _).comp
          ((by unfold spokeRotToNext; fun_prop :
              Continuous (spokeRotToNext (M.faceDegree (M.faceOf d)))).comp
            (continuous_subtypeVal.comp continuous_subtypeVal))) _)
  have hcov : Sleft ∪ Sright = univ := eq_univ_of_forall fun w ↦ le_total w.val.im _
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hl_closed hr_closed
  · rw [continuousOn_iff_continuous_domRestrict]
    refine hcl.congr fun ⟨w, hw⟩ ↦ ?_
    change fleft ⟨w, hw⟩ = equilateralSpokeEmbed hconn hface d w
    dsimp only [fleft, equilateralSpokeEmbed]
    split_ifs with hle
    · rfl
    · exact (hle hw).elim
  · rw [continuousOn_iff_continuous_domRestrict]
    refine hcr.congr fun ⟨w, hw⟩ ↦ ?_
    change fright ⟨w, hw⟩ = equilateralSpokeEmbed hconn hface d w
    dsimp only [fright, equilateralSpokeEmbed]
    split_ifs with hle
    · exact (equilateralSpokeEmbed_on_line hconn hface d w (le_antisymm hle hw)).symm
    · rfl

private theorem spokeDiamond_bary1_pos_left (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    {d : M.D} {w : spokeDiamond (M.faceDegree (M.faceOf d))}
    (hl : w.val.im ≤ 2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w.val.re)) :
    0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) ∧
    0 < stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) ∧
    stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) < 1 := by
  have hh : 0 < equilateralApothem (M.faceDegree (M.faceOf d)) :=
    equilateralApothem_pos (hface _)
  have hb := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf d)) w.val
  have hlt : w.val.im / (2 * equilateralApothem (M.faceDegree (M.faceOf d))) < w.val.re :=
    (div_lt_iff₀ (mul_pos two_pos hh)).mpr (by linarith [w.property.1.2])
  refine ⟨by linarith [hb.2.1], by rw [hb.2.2]; exact div_pos w.property.1.1 hh, ?_⟩
  rw [hb.2.2, div_lt_one hh]
  linarith [w.property.1.2]

private theorem spokeDiamond_bary0_pos_right (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    {d : M.D} {w : spokeDiamond (M.faceDegree (M.faceOf d))}
    (hr : 2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w.val.re) ≤ w.val.im) :
    0 < stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d))
      (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val)) ∧
    0 < stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d))
      (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val)) ∧
    stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d))
      (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val)) < 1 := by
  have hk : 3 ≤ M.faceDegree (M.faceOf d) := hface _
  have hh : 0 < equilateralApothem (M.faceDegree (M.faceOf d)) := equilateralApothem_pos hk
  have hb := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf d))
    (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val)
  have hlt : (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val).im /
      (2 * equilateralApothem (M.faceDegree (M.faceOf d))) <
      1 - (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val).re :=
    (div_lt_iff₀ (mul_pos two_pos hh)).mpr (by linarith [w.property.2.2])
  have ha0 : stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d))
      (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val)) > 0 := by linarith [hb.1]
  have hb1_nn : 0 ≤ stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf d))
      (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val)) := by
    rw [spokeRotToNext_bary1_eq_neg_bary0 hk]
    have hb0_w := (stdTriBary_wedgeToStd (M.faceDegree (M.faceOf d)) w.val).1
    have : 1 - w.val.re ≤ w.val.im / (2 * equilateralApothem (M.faceDegree (M.faceOf d))) :=
      (le_div_iff₀ (mul_pos two_pos hh)).mpr (by linarith)
    linarith
  have hsum := stdTriBary_sum (wedgeToStd (M.faceDegree (M.faceOf d))
    (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val))
  exact ⟨ha0, by rw [hb.2.2]; exact div_pos w.property.2.1 hh, by linarith⟩

private theorem facePerm_ne_self_of_ge_three (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    (d : M.D) : M.facePerm d ≠ d := by
  intro heq
  have hper := M.faceDegree_faceOf_eq_minimalPeriod d
  have hle : Function.minimalPeriod M.facePerm d ≤ 1 :=
    Nat.le_of_dvd one_pos (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp heq)
  have := hface (M.faceOf d)
  omega

private theorem equilateralSpokeEmbed_left_ne_right (d : M.D)
    (w₁ w₂ : spokeDiamond (M.faceDegree (M.faceOf d)))
    (hl1 : w₁.val.im ≤ 2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w₁.val.re))
    (hr2 : 2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w₂.val.re) < w₂.val.im) :
    equilateralQuotMk (hconn := hconn) d
      ⟨wedgeToStd (M.faceDegree (M.faceOf d)) w₁.val,
        wedgeToStd_mem_of_spokeDiamond_left (hface _) w₁.property hl1⟩ ≠
    equilateralQuotMk (hconn := hconn) (M.facePerm d)
      ⟨wedgeToStd (M.faceDegree (M.faceOf d))
          (spokeRotToNext (M.faceDegree (M.faceOf d)) w₂.val),
        wedgeToStd_spokeRotToNext_mem_of_spokeDiamond_right (hface _) w₂.property hr2.le⟩ := by
  have hk : 3 ≤ M.faceDegree (M.faceOf d) := hface _
  have hh : 0 < equilateralApothem (M.faceDegree (M.faceOf d)) := equilateralApothem_pos hk
  intro h
  by_cases heq1 : w₁.val.im = 2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w₁.val.re)
  · rw [equilateralSpokeEmbed_on_line hconn hface d w₁ heq1] at h
    rw [equilateralQuotMk_eq_iff] at h
    have hp1 := spokeDiamond_bary0_pos_right hface heq1.ge
    have hp2 := spokeDiamond_bary0_pos_right hface hr2.le
    have hb2_0_neg : stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d)) w₂.val) < 0 := by
      rw [(stdTriBary_wedgeToStd (M.faceDegree (M.faceOf d)) w₂.val).1]
      have : 1 - w₂.val.re < w₂.val.im / (2 * equilateralApothem (M.faceDegree (M.faceOf d))) :=
        (lt_div_iff₀ (mul_pos two_pos hh)).mpr (by linarith)
      linarith
    have hb2_1_pos : 0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf d))
        (spokeRotToNext (M.faceDegree (M.faceOf d)) w₂.val)) := by
      rw [spokeRotToNext_bary1_eq_neg_bary0 hk]; linarith
    rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, hs⟩ | ⟨_, h1, _, _⟩
    · linarith [hp1.2.2]
    · linarith [hp1.2.1]
    · linarith [hp1.2.1]
    · rcases hs with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
        linarith [hp1.1, hp2.1, hb2_1_pos]
    · have ha1_0 : stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d)) w₁.val) = 0 := by
        rw [(stdTriBary_wedgeToStd (M.faceDegree (M.faceOf d)) w₁.val).1, heq1]
        field_simp [hh.ne']; ring
      have hb1_0 : stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf d))
          (spokeRotToNext (M.faceDegree (M.faceOf d)) w₁.val)) = 0 := by
        rw [spokeRotToNext_bary1_eq_neg_bary0 hk, ha1_0, neg_zero]
      linarith [h1]
  · have hlt1 : w₁.val.im < 2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w₁.val.re) :=
      lt_of_le_of_ne hl1 heq1
    have ha1_pos : 0 < stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d)) w₁.val) := by
      rw [(stdTriBary_wedgeToStd (M.faceDegree (M.faceOf d)) w₁.val).1]
      have : w₁.val.im / (2 * equilateralApothem (M.faceDegree (M.faceOf d))) < 1 - w₁.val.re :=
        (div_lt_iff₀ (mul_pos two_pos hh)).mpr (by linarith)
      linarith
    have hp1 := spokeDiamond_bary1_pos_left hface hl1
    rw [equilateralQuotMk_eq_iff] at h
    rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, heq⟩
    · linarith [hp1.2.2]
    · linarith [hp1.2.1]
    · linarith [hp1.2.1]
    · rcases hs with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [ha1_pos, hp1.1]
    · exact facePerm_ne_self_of_ge_three hface d (congrArg Prod.fst heq).symm

theorem equilateralSpokeEmbed_injective (d : M.D) :
    Function.Injective (equilateralSpokeEmbed hconn hface d) := by
  have hk : 3 ≤ M.faceDegree (M.faceOf d) := hface _
  intro w₁ w₂ h
  dsimp only [equilateralSpokeEmbed] at h
  by_cases hl1 : w₁.val.im ≤ 2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w₁.val.re)
  · rw [dite_eq_left hl1] at h
    by_cases hl2 : w₂.val.im ≤ 2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w₂.val.re)
    · rw [dite_eq_left hl2] at h
      rw [equilateralQuotMk_eq_iff] at h
      have hp1 := spokeDiamond_bary1_pos_left hface hl1
      have hp2 := spokeDiamond_bary1_pos_left hface hl2
      have hsum1 := stdTriBary_sum (wedgeToStd (M.faceDegree (M.faceOf d)) w₁.val)
      rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, hc_eq, hs⟩ | ⟨_, _, _, heq⟩
      · linarith [hp1.2.2]
      · linarith [hp1.2.1]
      · linarith [hp1.2.1]
      · rcases hs with ⟨ha1, ha2, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
        · have hz : wedgeToStd (M.faceDegree (M.faceOf d)) w₁.val =
              wedgeToStd (M.faceDegree (M.faceOf d)) w₂.val := by
            have hsum2 := stdTriBary_sum (wedgeToStd (M.faceDegree (M.faceOf d)) w₂.val)
            exact congrArg Subtype.val (stdTriangle_ext_bary
              (z := ⟨wedgeToStd (M.faceDegree (M.faceOf d)) w₁.val,
                wedgeToStd_mem_of_spokeDiamond_left hk w₁.property hl1⟩)
              (w := ⟨wedgeToStd (M.faceDegree (M.faceOf d)) w₂.val,
                wedgeToStd_mem_of_spokeDiamond_left hk w₂.property hl2⟩)
              (ha1.trans ha2.symm) (by linarith) hc_eq.symm)
          exact Subtype.ext ((stdToWedge_wedgeToStd hk w₁.val).symm.trans
            ((congrArg (stdToWedge _) hz).trans (stdToWedge_wedgeToStd hk w₂.val)))
        · linarith [hp1.1]
        · linarith [hp2.1]
        · linarith [hp1.1]
      · have hval := congrArg (fun p : M.D × stdTriangle ↦ p.2.val) heq
        exact Subtype.ext ((stdToWedge_wedgeToStd hk w₁.val).symm.trans
          ((congrArg (stdToWedge _) hval).trans (stdToWedge_wedgeToStd hk w₂.val)))
    · rw [dite_eq_right hl2] at h
      exact absurd h (equilateralSpokeEmbed_left_ne_right hconn hface d w₁ w₂ hl1 (not_le.mp hl2))
  · rw [dite_eq_right hl1] at h
    by_cases hl2 : w₂.val.im ≤ 2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w₂.val.re)
    · rw [dite_eq_left hl2] at h
      exact absurd h.symm
        (equilateralSpokeEmbed_left_ne_right hconn hface d w₂ w₁ hl2 (not_le.mp hl1))
    · rw [dite_eq_right hl2] at h
      push Not at hl1 hl2
      rw [equilateralQuotMk_eq_iff] at h
      have hp1 := spokeDiamond_bary0_pos_right hface hl1.le
      have hh : 0 < equilateralApothem (M.faceDegree (M.faceOf d)) := equilateralApothem_pos hk
      have ha1_neg : stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d)) w₁.val) < 0 := by
        rw [(stdTriBary_wedgeToStd (M.faceDegree (M.faceOf d)) w₁.val).1]
        have : 1 - w₁.val.re < w₁.val.im / (2 * equilateralApothem (M.faceDegree (M.faceOf d))) :=
          (lt_div_iff₀ (mul_pos two_pos hh)).mpr (by linarith)
        linarith
      have hb1_pos : 0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf d))
          (spokeRotToNext (M.faceDegree (M.faceOf d)) w₁.val)) := by
        rw [spokeRotToNext_bary1_eq_neg_bary0 hk]; linarith
      rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, heq⟩
      · linarith [hp1.2.2]
      · linarith [hp1.2.1]
      · linarith [hp1.2.1]
      · rcases hs with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hp1.1, hb1_pos]
      · have hval := congrArg (fun p : M.D × stdTriangle ↦ p.2.val) heq
        have hrot : spokeRotToNext (M.faceDegree (M.faceOf d)) w₁.val =
            spokeRotToNext (M.faceDegree (M.faceOf d)) w₂.val :=
          (stdToWedge_wedgeToStd hk _).symm.trans
            ((congrArg (stdToWedge _) hval).trans (stdToWedge_wedgeToStd hk _))
        exact Subtype.ext ((spokeRotFromNext_toNext _ w₁.val).symm.trans
          ((congrArg (spokeRotFromNext _) hrot).trans (spokeRotFromNext_toNext _ w₂.val)))

end SpokeFaceVert

end TauCeti
