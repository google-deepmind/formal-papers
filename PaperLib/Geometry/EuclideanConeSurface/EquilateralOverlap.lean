module

public import PaperLib.Geometry.EuclideanConeSurface.Basic
public import PaperLib.Geometry.EuclideanConeSurface.EquilateralOpen

/-!
# Euclidean Motion Overlaps and Stratum Exclusions for Equilateral Charts

This module develops the orientation-preserving planar Euclidean motions (`EuclideanMotion2D`)
governing overlaps among the equilateral coordinate charts (`face`, `edge`, `spoke`, and regular
`vert`), establishes the non-vertex chart cover and stratum-height exclusions separating vertices
and face centers from regular charts, and proves exact local Euclidean-motion overlap transitions
between edge, spoke, face, and regular-vertex charts.

## Main declarations

- `TauCeti.edgeRevMotion`, `TauCeti.spokeToNextMotion`, `TauCeti.spokeFromNextMotion`,
  `TauCeti.wedgeToFaceMotion`, `TauCeti.faceToWedgeMotion`: explicit `EuclideanMotion2D`
  realizations of the equilateral chart gluing maps.
- `TauCeti.vertBranchPower_of_angle_eq_two_pi`, `TauCeti.regularVert_eventually_edge`,
  `TauCeti.regularVert_eventually_spoke`: flat `EuclideanMotion2D` factorizations of a regular
  vertex chart (cone angle `2π`) into edge and spoke charts.
- `TauCeti.equilateralNonVert_cover`: joint cover of `EquilateralSurface M hconn` away from
  vertices by face, edge, and spoke charts.
- `TauCeti.centerHeight_vertexPoint`, `TauCeti.centerHeight_faceCenter`,
  `TauCeti.equilateralFaceEmbed_ne_vertexPoint`, `TauCeti.equilateralSpokeEmbed_ne_vertexPoint`,
  `TauCeti.equilateralEdgeEmbed_ne_vertexPoint`, `TauCeti.equilateralVertEmbed_eq_vertexPoint_iff`,
  `TauCeti.equilateralEdgeEmbed_ne_faceCenter`, `TauCeti.equilateralSpokeEmbed_ne_faceCenter`,
  `TauCeti.equilateralVertEmbed_ne_faceCenter`, `TauCeti.equilateralFaceEmbed_eq_faceCenter_iff`.
- `TauCeti.equilateralFaceEmbed_eventually_edge_or_spoke`,
  `TauCeti.equilateralEdgeEmbed_eq_edgeRev_eventually`, `TauCeti.spoke_eventually_edge_left`,
  `TauCeti.spoke_eventually_edge_right`, `TauCeti.edge_edge_overlap_case`,
  `TauCeti.edge_or_spoke_overlap_smul`, `TauCeti.edge_spoke_overlap_smul`.
-/

public section
open PaperLib
noncomputable section

open Complex Metric Real Set TopologicalSpace Topology unitInterval
open scoped Manifold

namespace TauCeti

section EquilateralOverlap

variable {M : RibbonGraph.{0}} (hconn : M.IsConnected)
  (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)

/-! ### Part 1: Euclidean Motion Overlaps Between Regular Charts -/

/-- `EuclideanMotion2D` sending `edgeDiamond M d` to `edgeDiamond M (M.edgeRev d)` via `w ↦ 1 - w`
(`rot = -1`, `trans = 1`). -/
@[expose] def edgeRevMotion : EuclideanMotion2D := ⟨-1, 1⟩

@[simp] theorem edgeRevMotion_rot : edgeRevMotion.rot = -1 := by rfl

@[simp] theorem edgeRevMotion_trans : edgeRevMotion.trans = 1 := by rfl

theorem edgeRevMotion_smul (w : ℂ) : edgeRevMotion • w = 1 - w := by
  change ((-1 : Circle) : ℂ) * w + 1 = 1 - w
  rw [Circle.coe_neg, Circle.coe_one]; ring

/-- `EuclideanMotion2D` realizing `spokeRotToNext k` (`rot = exp(-2πi / k)` around
`wedgeApex k`). -/
def spokeToNextMotion (k : ℕ) : EuclideanMotion2D :=
  EuclideanMotion2D.rotationAbout (wedgeApex k) (Circle.exp (-(2 * Real.pi / (k : ℝ))))

/-- Definitional unfolding of `spokeToNextMotion`. -/
theorem spokeToNextMotion_def (k : ℕ) :
    spokeToNextMotion k =
      EuclideanMotion2D.rotationAbout (wedgeApex k) (Circle.exp (-(2 * Real.pi / (k : ℝ)))) :=
  (rfl)

@[simp] theorem spokeToNextMotion_rot (k : ℕ) :
    (spokeToNextMotion k).rot = Circle.exp (-(2 * Real.pi / (k : ℝ))) := by
  rw [spokeToNextMotion_def, EuclideanMotion2D.rotationAbout_rot]

theorem spokeToNextMotion_smul (k : ℕ) (w : ℂ) :
    spokeToNextMotion k • w = spokeRotToNext k w := by
  rw [spokeToNextMotion_def, EuclideanMotion2D.rotationAbout_smul, Circle.coe_exp,
    spokeRotToNext_def]
  ring

/-- `EuclideanMotion2D` realizing `spokeRotFromNext k` (`rot = exp(2πi / k)` around
`wedgeApex k`). -/
def spokeFromNextMotion (k : ℕ) : EuclideanMotion2D :=
  EuclideanMotion2D.rotationAbout (wedgeApex k) (Circle.exp (2 * Real.pi / (k : ℝ)))

/-- Definitional unfolding of `spokeFromNextMotion`. -/
theorem spokeFromNextMotion_def (k : ℕ) :
    spokeFromNextMotion k =
      EuclideanMotion2D.rotationAbout (wedgeApex k) (Circle.exp (2 * Real.pi / (k : ℝ))) :=
  (rfl)

@[simp] theorem spokeFromNextMotion_rot (k : ℕ) :
    (spokeFromNextMotion k).rot = Circle.exp (2 * Real.pi / (k : ℝ)) := by
  rw [spokeFromNextMotion_def, EuclideanMotion2D.rotationAbout_rot]

theorem spokeFromNextMotion_smul (k : ℕ) (w : ℂ) :
    spokeFromNextMotion k • w = spokeRotFromNext k w := by
  rw [spokeFromNextMotion_def, EuclideanMotion2D.rotationAbout_smul, Circle.coe_exp,
    spokeRotFromNext_def]; ring

/-- `EuclideanMotion2D` realizing `wedgeToFaceSector k j`
(`w ↦ exp(2πi j / k) * (w - wedgeApex k)`). -/
@[expose] def wedgeToFaceMotion (k : ℕ) (j : Fin k) : EuclideanMotion2D :=
  ⟨Circle.exp (2 * Real.pi * (j : ℝ) / (k : ℝ)),
    -(Complex.exp (((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I) * wedgeApex k)⟩

@[simp] theorem wedgeToFaceMotion_rot (k : ℕ) (j : Fin k) :
    (wedgeToFaceMotion k j).rot = Circle.exp (2 * Real.pi * (j : ℝ) / (k : ℝ)) := by rfl

theorem wedgeToFaceMotion_smul (k : ℕ) (j : Fin k) (w : ℂ) :
    wedgeToFaceMotion k j • w = wedgeToFaceSector k j w := by
  rw [wedgeToFaceMotion, EuclideanMotion2D.smul_def, Circle.coe_exp, wedgeToFaceSector_def]; ring

/-- `EuclideanMotion2D` realizing `faceSectorToWedge k j`
(`u ↦ wedgeApex k + exp(-2πi j / k) * u`, inverse to `wedgeToFaceMotion k j`). -/
@[expose] def faceToWedgeMotion (k : ℕ) (j : Fin k) : EuclideanMotion2D :=
  ⟨Circle.exp (-(2 * Real.pi * (j : ℝ) / (k : ℝ))), wedgeApex k⟩

@[simp] theorem faceToWedgeMotion_rot (k : ℕ) (j : Fin k) :
    (faceToWedgeMotion k j).rot = Circle.exp (-(2 * Real.pi * (j : ℝ) / (k : ℝ))) := by rfl

theorem faceToWedgeMotion_smul (k : ℕ) (j : Fin k) (u : ℂ) :
    faceToWedgeMotion k j • u = faceSectorToWedge k j u := by
  rw [faceToWedgeMotion, EuclideanMotion2D.smul_def, Circle.coe_exp, faceSectorToWedge_def]; ring

/-- At a regular vertex `v` (`equilateralVertexAngle M v = 2 * Real.pi`), `vertBranchPower M v β z`
equals `exp(-i β) * z` for every `z : ℂ`. -/
theorem vertBranchPower_of_angle_eq_two_pi {v : M.Vertex}
    (hv : equilateralVertexAngle M v = 2 * Real.pi) (β : ℝ) (z : ℂ) :
    vertBranchPower M v β z = Complex.exp (((-β : ℝ) : ℂ) * Complex.I) * z := by
  rw [vertBranchPower_def, hv, div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero),
    Complex.ofReal_one, Complex.cpow_one, mul_comm]

/-- For a regular vertex `v` (`equilateralVertexAngle M v = 2 * Real.pi`), `equilateralVertEmbed v`
agrees near every nonzero `z₀ ∈ vertConeBall M v` on the `j`-th ray with multiplication by
`Circle.exp (-vertAngularOffset M v j.1)` into `equilateralEdgeEmbed (vertCycleDart M v j)`. -/
theorem regularVert_eventually_edge {v : M.Vertex}
    (hv : equilateralVertexAngle M v = 2 * Real.pi) (z₀ : vertConeBall M v) (hz₀ : z₀.val ≠ 0)
    (j : Fin (M.vertexDegree v))
    (hray : vertUnfoldedAngle M v z₀.val = vertAngularOffset M v j.val) :
    ∀ᶠ z : vertConeBall M v in 𝓝 z₀,
      ∃ hed : (Circle.exp (-vertAngularOffset M v j.val) : ℂ) * z.val ∈
          edgeDiamond M (vertCycleDart M v j),
        equilateralVertEmbed hconn hface v z =
          equilateralEdgeEmbed hconn hface (vertCycleDart M v j) ⟨_, hed⟩ := by
  obtain ⟨hev, -⟩ := equilateralVertEmbed_eventuallyEq_edge hconn hface v z₀ hz₀ j hray
  set β := 2 * Real.pi / equilateralVertexAngle M v * vertAngularOffset M v j.val
  have hβ : β = vertAngularOffset M v j.val := by
    dsimp only [β]; rw [hv, div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_mul]
  filter_upwards [hev] with z ⟨hed, hval⟩
  have hlin : vertBranchPower M v β z.val =
      (Circle.exp (-vertAngularOffset M v j.val) : ℂ) * z.val := by
    rw [vertBranchPower_of_angle_eq_two_pi hv β z.val, hβ, Circle.coe_exp]
  exact ⟨hlin ▸ hed, hval.trans (congrArg (equilateralEdgeEmbed hconn hface _) (Subtype.ext hlin))⟩

/-- For a regular vertex `v` (`equilateralVertexAngle M v = 2 * Real.pi`), `equilateralVertEmbed v`
agrees near every `z₀` in the open `j`-th sector with the `EuclideanMotion2D`
`spokeFromNextMotion k_j * ⟨Circle.exp (-vertAngularOffset M v j.1), 0⟩` into
`equilateralSpokeEmbed (M.facePerm⁻¹ (vertCycleDart M v j))`. -/
theorem regularVert_eventually_spoke {v : M.Vertex}
    (hv : equilateralVertexAngle M v = 2 * Real.pi) (z₀ : vertConeBall M v) (hz₀ : z₀.val ≠ 0)
    (j : Fin (M.vertexDegree v))
    (hgt : vertAngularOffset M v j.val < vertUnfoldedAngle M v z₀.val)
    (hlt : vertUnfoldedAngle M v z₀.val < vertAngularOffset M v (j.val + 1)) :
    let d := vertCycleDart M v j
    let g : EuclideanMotion2D :=
      spokeFromNextMotion (M.faceDegree (M.faceOf d)) *
        ⟨Circle.exp (-vertAngularOffset M v j.val), 0⟩
    ∀ᶠ z : vertConeBall M v in 𝓝 z₀,
      ∃ hsp : g • z.val ∈ spokeDiamond (M.faceDegree (M.faceOf (M.facePerm⁻¹ d))),
        equilateralVertEmbed hconn hface v z =
          equilateralSpokeEmbed hconn hface (M.facePerm⁻¹ d) ⟨_, hsp⟩ := by
  intro d g
  obtain ⟨hev, -⟩ := equilateralVertEmbed_eventuallyEq_spoke hconn hface v z₀ hz₀ j hgt hlt
  set β := 2 * Real.pi / equilateralVertexAngle M v * vertUnfoldedAngle M v z₀.val
  set φ₀ := vertUnfoldedAngle M v z₀.val - vertAngularOffset M v j.val
  have hβ : β = vertUnfoldedAngle M v z₀.val := by
    dsimp only [β]; rw [hv, div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_mul]
  filter_upwards [hev] with z ⟨hsp, hval⟩
  have hlin : spokeRotFromNext (M.faceDegree (M.faceOf d))
      (Complex.exp ((φ₀ : ℂ) * Complex.I) * vertBranchPower M v β z.val) = g • z.val := by
    rw [vertBranchPower_of_angle_eq_two_pi hv β z.val, ← mul_assoc, ← Complex.exp_add,
      show (φ₀ : ℂ) * Complex.I + ((-β : ℝ) : ℂ) * Complex.I =
        ((-vertAngularOffset M v j.val : ℝ) : ℂ) * Complex.I by
        dsimp only [φ₀]; rw [hβ]; push_cast; ring]
    dsimp only [g]
    rw [mul_smul, spokeFromNextMotion_smul, EuclideanMotion2D.smul_def, add_zero, Circle.coe_exp]
  exact ⟨hlin ▸ hsp, hval.trans (congrArg (equilateralSpokeEmbed hconn hface _) (Subtype.ext hlin))⟩

/-! ### Part 2: Non-Vertex Cover, Stratum Exclusions, and Face Factorization -/

/-- Every point of `EquilateralSurface M hconn` away from the vertices is covered by a face, edge,
or spoke chart. -/
theorem equilateralNonVert_cover {p : EquilateralSurface M hconn}
    (hp : ∀ v : M.Vertex, p ≠ vertexPoint (hconn := hconn) v) :
    (∃ (f : M.Face) (u : faceCenterBall (M.faceDegree f)),
      equilateralFaceEmbed hconn hface f u = p) ∨
    (∃ (d : M.D) (w : edgeDiamond M d),
      equilateralEdgeEmbed hconn hface d w = p) ∨
    (∃ (d : M.D) (w : spokeDiamond (M.faceDegree (M.faceOf d))),
      equilateralSpokeEmbed hconn hface d w = p) := by
  obtain ⟨d, z, rfl⟩ := equilateralQuotMk_surjective (hconn := hconn) p
  set k := M.faceDegree (M.faceOf d); have hk := hface (M.faceOf d)
  have hh := equilateralApothem_pos hk
  have hz_mem := (mem_stdTriangle_iff z.val).mp z.property
  have hsum := stdTriBary_sum z.val
  set w := stdToWedge k z.val
  have hb_w : stdTriBary 0 z.val = 1 - w.re - w.im / (2 * equilateralApothem k) ∧
      stdTriBary 1 z.val = w.re - w.im / (2 * equilateralApothem k) ∧
      stdTriBary 2 z.val = w.im / equilateralApothem k := by
    have h1 := stdTriBary_wedgeToStd k w
    rwa [wedgeToStd_stdToWedge hk] at h1
  by_cases hc1 : stdTriBary 2 z.val = 1
  · left
    have hz_v2 : z = stdTriV2 := stdTriangle_ext_bary
      (by linarith [hz_mem 0, hz_mem 1, stdTriBary_v2.1])
      (by linarith [hz_mem 0, hz_mem 1, stdTriBary_v2.2.1])
      (hc1.trans stdTriBary_v2.2.2.symm)
    exact ⟨M.faceOf d, ⟨0, zero_mem_faceCenterBall hk⟩, by
      rw [equilateralFaceEmbed_zero, hz_v2, faceCenter_faceOf]⟩
  · have hc_lt1 : stdTriBary 2 z.val < 1 := lt_of_le_of_ne (by linarith [hz_mem 0, hz_mem 1]) hc1
    by_cases hc0 : stdTriBary 2 z.val = 0
    · right; left
      have ha_pos : 0 < stdTriBary 0 z.val := lt_of_le_of_ne (hz_mem 0) fun ha0 ↦ by
        have hz_v1 : z = stdTriV1 := stdTriangle_ext_bary
          (ha0.symm.trans stdTriBary_v1.1.symm)
          (by linarith [stdTriBary_v1.2.1]) (hc0.trans stdTriBary_v1.2.2.symm)
        exact hp (M.vertexOf (M.edgeRev d)) (by rw [hz_v1, equilateralQuotMk_stdTriV1])
      have hb_pos : 0 < stdTriBary 1 z.val := lt_of_le_of_ne (hz_mem 1) fun hb0 ↦ by
        have hz_v0 : z = stdTriV0 := stdTriangle_ext_bary
          (by linarith [stdTriBary_v0.1])
          (hb0.symm.trans stdTriBary_v0.2.1.symm) (hc0.trans stdTriBary_v0.2.2.symm)
        exact hp (M.vertexOf d) (by rw [hz_v0, vertexPoint_vertexOf])
      have hw_im0 : w.im = 0 := by rw [stdToWedge_im, hc0, zero_mul]
      have hw_re_pos : 0 < w.re := by linarith [hb_w.2.1, hw_im0]
      have hw_re_lt1 : w.re < 1 := by linarith [hb_w.1, hw_im0]
      have hh' := equilateralApothem_pos (hface (M.faceOf (M.edgeRev d)))
      have hw_ed : w ∈ edgeDiamond M d := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hw_im0]
        · exact mul_pos (mul_pos two_pos hh) hw_re_pos
        · exact mul_pos (mul_pos two_pos hh) (sub_pos.mpr hw_re_lt1)
        · linarith [mul_pos (mul_pos two_pos hh') hw_re_pos]
        · linarith [mul_pos (mul_pos two_pos hh') (sub_pos.mpr hw_re_lt1)]
      refine ⟨d, ⟨w, hw_ed⟩, ?_⟩
      rw [equilateralEdgeEmbed_of_im_nonneg hconn hface d ⟨w, hw_ed⟩ (by rw [hw_im0])]
      exact congrArg (equilateralQuotMk d) (Subtype.ext (wedgeToStd_stdToWedge hk z.val))
    · have hc_pos : 0 < stdTriBary 2 z.val := lt_of_le_of_ne (hz_mem 2) (Ne.symm hc0)
      have hw_im_pos : 0 < w.im := by rw [stdToWedge_im]; exact mul_pos hc_pos hh
      by_cases ha_pos : 0 < stdTriBary 0 z.val
      · by_cases hb_pos : 0 < stdTriBary 1 z.val
        · right; left
          have hh' := equilateralApothem_pos (hface (M.faceOf (M.edgeRev d)))
          have hw_im_lt1 : w.im < 2 * equilateralApothem k * w.re := by
            have := (div_lt_iff₀ (mul_pos two_pos hh)).mp (by linarith [hb_w.2.1] :
              w.im / (2 * equilateralApothem k) < w.re)
            linarith
          have hw_im_lt2 : w.im < 2 * equilateralApothem k * (1 - w.re) := by
            have := (div_lt_iff₀ (mul_pos two_pos hh)).mp (by linarith [hb_w.1] :
              w.im / (2 * equilateralApothem k) < 1 - w.re)
            linarith
          have hw_re_pos : 0 < w.re := by nlinarith
          have hw_re_lt1 : w.re < 1 := by nlinarith
          have hw_ed : w ∈ edgeDiamond M d :=
            ⟨hw_im_lt1, hw_im_lt2, by linarith [mul_pos (mul_pos two_pos hh') hw_re_pos],
              by linarith [mul_pos (mul_pos two_pos hh') (sub_pos.mpr hw_re_lt1)]⟩
          refine ⟨d, ⟨w, hw_ed⟩, ?_⟩
          rw [equilateralEdgeEmbed_of_im_nonneg hconn hface d ⟨w, hw_ed⟩ hw_im_pos.le]
          exact congrArg (equilateralQuotMk d) (Subtype.ext (wedgeToStd_stdToWedge hk z.val))
        · right; right
          have hb0 : stdTriBary 1 z.val = 0 := le_antisymm (not_lt.mp hb_pos) (hz_mem 1)
          set d' := M.facePerm⁻¹ d
          have hfd' : M.faceOf d' = M.faceOf d := faceOf_facePerm_inv M d
          have hfp_d' : M.facePerm d' = d := M.facePerm.apply_symm_apply d
          set w' := spokeRotFromNext k w
          have hrot_w' : spokeRotToNext k w' = w := spokeRotToNext_fromNext k w
          have ha0_w' : stdTriBary 0 (wedgeToStd k w') = 0 := by
            have hrel := spokeRotToNext_bary1_eq_neg_bary0 hk w'
            rw [hrot_w', wedgeToStd_stdToWedge hk, hb0] at hrel; linarith
          have hline_w' : w'.im = 2 * equilateralApothem k * (1 - w'.re) := by
            have hb0' := (stdTriBary_wedgeToStd k w').1
            rw [ha0_w'] at hb0'
            have := (div_eq_iff (mul_pos two_pos hh).ne').mp (by linarith :
              w'.im / (2 * equilateralApothem k) = 1 - w'.re)
            linarith
          have hw'_im_eq : w'.im = w.im := by
            have hvec : w = wedgeApex k + ((1 - stdTriBary 2 z.val : ℝ) : ℂ) *
                (0 - wedgeApex k) := by
              apply Complex.ext
              · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.sub_re,
                  Complex.zero_re, Complex.ofReal_im, Complex.sub_im, Complex.zero_im,
                  wedgeApex_re, wedgeApex_im, zero_mul, sub_zero]
                rw [stdToWedge_re, hb0]; ring
              · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
                  Complex.sub_re, Complex.zero_re, Complex.sub_im, Complex.zero_im,
                  wedgeApex_re, wedgeApex_im, zero_mul, add_zero]
                rw [stdToWedge_im]; ring
            have hrot_ray : w' = wedgeApex k + ((1 - stdTriBary 2 z.val : ℝ) : ℂ) *
                (1 - wedgeApex k) := by
              dsimp only [w']; rw [spokeRotFromNext_def, hvec, add_sub_cancel_left, ← mul_assoc,
                mul_comm (Complex.exp _) _, mul_assoc, exp_two_pi_div_mul_sub_wedgeApex hk]
            rw [hrot_ray, hvec]
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.sub_re, Complex.one_re, Complex.zero_re, Complex.sub_im, Complex.one_im,
              Complex.zero_im, wedgeApex_im, zero_mul, add_zero]
          have hw'_im_lt_h : w'.im < equilateralApothem k := by
            rw [hw'_im_eq, stdToWedge_im]; nlinarith
          have hw'_sp : w' ∈ spokeDiamond (M.faceDegree (M.faceOf d')) := by
            rw [hfd', mem_spokeDiamond_iff, hrot_w']
            refine ⟨⟨by rw [hw'_im_eq]; exact hw_im_pos, ?_⟩, ⟨hw_im_pos, ?_⟩⟩
            · linarith
            · have := (div_lt_iff₀ (mul_pos two_pos hh)).mp (by linarith [hb_w.1] :
                w.im / (2 * equilateralApothem k) < 1 - w.re)
              linarith
          refine ⟨d', ⟨w', hw'_sp⟩, ?_⟩
          have hline_d' : (⟨w', hw'_sp⟩ : spokeDiamond (M.faceDegree (M.faceOf d'))).val.im =
              2 * equilateralApothem (M.faceDegree (M.faceOf d')) *
                (1 - (⟨w', hw'_sp⟩ : spokeDiamond (M.faceDegree (M.faceOf d'))).val.re) := by
            change w'.im = 2 * equilateralApothem (M.faceDegree (M.faceOf d')) * (1 - w'.re)
            rw [hfd']; exact hline_w'
          rw [equilateralSpokeEmbed_of_le hconn hface d' ⟨w', hw'_sp⟩ hline_d'.le,
            equilateralSpokeEmbed_on_line hconn hface d' ⟨w', hw'_sp⟩ hline_d']
          exact congrArg₂ (equilateralQuotMk (hconn := hconn)) hfp_d'
            (Subtype.ext (by dsimp only; rw [hfd', hrot_w', wedgeToStd_stdToWedge hk]))
      · right; right
        have ha0 : stdTriBary 0 z.val = 0 := le_antisymm (not_lt.mp ha_pos) (hz_mem 0)
        have hline : w.im = 2 * equilateralApothem k * (1 - w.re) := by
          have := (div_eq_iff (mul_pos two_pos hh).ne').mp (by linarith [hb_w.1] :
            w.im / (2 * equilateralApothem k) = 1 - w.re)
          linarith
        have hvec : w = wedgeApex k + ((1 - stdTriBary 2 z.val : ℝ) : ℂ) * (1 - wedgeApex k) := by
          apply Complex.ext
          · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.sub_re,
              Complex.one_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im,
              wedgeApex_re, wedgeApex_im, zero_mul, sub_zero]
            rw [stdToWedge_re]; linarith
          · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
              wedgeApex_re, wedgeApex_im, zero_mul, add_zero]
            rw [stdToWedge_im]; ring
        have hrot_ray : spokeRotToNext k w = wedgeApex k +
            ((1 - stdTriBary 2 z.val : ℝ) : ℂ) * (0 - wedgeApex k) := by
          rw [spokeRotToNext_def, hvec, add_sub_cancel_left, ← mul_assoc,
            mul_comm (Complex.exp _) _, mul_assoc, exp_neg_two_pi_div_mul_sub_wedgeApex hk]
        have hrot_im : (spokeRotToNext k w).im = w.im := by
          rw [hrot_ray, hvec]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.sub_re, Complex.zero_re, Complex.one_re, Complex.sub_im, Complex.zero_im,
            Complex.one_im, wedgeApex_im, zero_mul, add_zero]
        have hw_sp : w ∈ spokeDiamond k := by
          rw [mem_spokeDiamond_iff]
          refine ⟨⟨hw_im_pos, ?_⟩, ⟨by rw [hrot_im]; exact hw_im_pos, ?_⟩⟩
          · have := (div_lt_iff₀ (mul_pos two_pos hh)).mp (by linarith [hb_w.2.1] :
              w.im / (2 * equilateralApothem k) < w.re)
            linarith
          · rw [hrot_ray]
            simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.zero_re, Complex.sub_im,
              Complex.zero_im, wedgeApex_re, wedgeApex_im, zero_mul, sub_zero, add_zero]
            nlinarith
        refine ⟨d, ⟨w, hw_sp⟩, ?_⟩
        rw [equilateralSpokeEmbed_of_le hconn hface d ⟨w, hw_sp⟩ hline.le]
        exact congrArg (equilateralQuotMk d) (Subtype.ext (wedgeToStd_stdToWedge hk z.val))

/-- Every vertex point has `centerHeight = 0`. -/
theorem centerHeight_vertexPoint (v : M.Vertex) :
    centerHeight (vertexPoint (hconn := hconn) v) = 0 := by
  obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
  rw [vertexPoint_vertexOf, centerHeight_equilateralQuotMk, stdTriBary_v0.2.2]

/-- Every face center has `centerHeight = 1`. -/
theorem centerHeight_faceCenter (f : M.Face) :
    centerHeight (faceCenter (hconn := hconn) f) = 1 := by
  obtain ⟨d, rfl⟩ := M.faceOf_surjective f
  rw [faceCenter_faceOf, centerHeight_equilateralQuotMk, stdTriBary_v2.2.2]

/-- Every point in a face chart has strictly positive `centerHeight`. -/
theorem centerHeight_equilateralFaceEmbed_pos (f : M.Face)
    (u : faceCenterBall (M.faceDegree f)) :
    0 < centerHeight (equilateralFaceEmbed hconn hface f u) := by
  obtain ⟨j, hj⟩ := exists_mem_faceClosedSector (hface f) u.val
  rw [equilateralFaceEmbed_eq_quot hconn hface f j u hj, centerHeight_equilateralQuotMk,
    (stdTriBary_wedgeToStd _ _).2.2]
  exact div_pos (faceSectorToWedge_im_pos_of_ball (hface f) j u.property)
    (equilateralApothem_pos (hface f))

/-- Every point in a spoke chart has `centerHeight ∈ (0, 1)`. -/
theorem centerHeight_equilateralSpokeEmbed_Ioo (d : M.D)
    (w : spokeDiamond (M.faceDegree (M.faceOf d))) :
    0 < centerHeight (equilateralSpokeEmbed hconn hface d w) ∧
    centerHeight (equilateralSpokeEmbed hconn hface d w) < 1 := by
  have hk := hface (M.faceOf d); have hh := equilateralApothem_pos hk
  by_cases hle : w.val.im ≤ 2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w.val.re)
  · rw [equilateralSpokeEmbed_of_le hconn hface d w hle, centerHeight_equilateralQuotMk,
      (stdTriBary_wedgeToStd _ _).2.2]
    exact ⟨div_pos w.property.1.1 hh, (div_lt_one hh).mpr (by linarith [w.property.1.2])⟩
  · rw [equilateralSpokeEmbed_of_gt hconn hface d w (not_le.mp hle),
      centerHeight_equilateralQuotMk, (stdTriBary_wedgeToStd _ _).2.2]
    have hb0_neg : stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) < 0 := by
      rw [(stdTriBary_wedgeToStd _ _).1]
      linarith [(lt_div_iff₀ (mul_pos two_pos hh)).mpr (by linarith [not_le.mp hle] :
        (1 - w.val.re) * (2 * equilateralApothem (M.faceDegree (M.faceOf d))) < w.val.im)]
    have hb1_pos : 0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf d))
        (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val)) := by
      rw [spokeRotToNext_bary1_eq_neg_bary0 hk]; linarith
    have hb_rot := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf d))
      (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val)
    have hlt0 : (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val).im /
        (2 * equilateralApothem (M.faceDegree (M.faceOf d))) <
        1 - (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val).re :=
      (div_lt_iff₀ (mul_pos two_pos hh)).mpr (by linarith [w.property.2.2])
    have hsum := stdTriBary_sum (wedgeToStd (M.faceDegree (M.faceOf d))
      (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val))
    exact ⟨div_pos w.property.2.1 hh, by linarith [hb_rot.1, hb_rot.2.2]⟩

/-- Every point in an edge chart has `centerHeight < 1`. -/
theorem centerHeight_equilateralEdgeEmbed_lt_one (d : M.D) (w : edgeDiamond M d) :
    centerHeight (equilateralEdgeEmbed hconn hface d w) < 1 := by
  by_cases him : 0 ≤ w.val.im
  · have hh := equilateralApothem_pos (hface (M.faceOf d))
    rw [equilateralEdgeEmbed_of_im_nonneg hconn hface d w him, centerHeight_equilateralQuotMk,
      (stdTriBary_wedgeToStd _ _).2.2, div_lt_one hh]
    linarith [w.property.1, w.property.2.1]
  · push Not at him
    have hh' := equilateralApothem_pos (hface (M.faceOf (M.edgeRev d)))
    rw [equilateralEdgeEmbed_of_im_neg hconn hface d w him, centerHeight_equilateralQuotMk,
      (stdTriBary_wedgeToStd _ _).2.2, div_lt_one hh']
    simp only [Complex.sub_im, Complex.one_im, zero_sub]
    linarith [w.property.2.2.1, w.property.2.2.2]

/-- A face chart never hits any vertex point. -/
theorem equilateralFaceEmbed_ne_vertexPoint (f : M.Face)
    (u : faceCenterBall (M.faceDegree f)) (v : M.Vertex) :
    equilateralFaceEmbed hconn hface f u ≠ vertexPoint (hconn := hconn) v := fun h ↦ by
  have hc := congrArg (centerHeight (hconn := hconn)) h
  linarith [centerHeight_equilateralFaceEmbed_pos hconn hface f u,
    centerHeight_vertexPoint hconn v]

/-- A spoke chart never hits any vertex point. -/
theorem equilateralSpokeEmbed_ne_vertexPoint (d : M.D)
    (w : spokeDiamond (M.faceDegree (M.faceOf d))) (v : M.Vertex) :
    equilateralSpokeEmbed hconn hface d w ≠ vertexPoint (hconn := hconn) v := fun h ↦ by
  have hc := congrArg (centerHeight (hconn := hconn)) h
  linarith [(centerHeight_equilateralSpokeEmbed_Ioo hconn hface d w).1,
    centerHeight_vertexPoint hconn v]

/-- An edge chart never hits any vertex point. -/
theorem equilateralEdgeEmbed_ne_vertexPoint (d : M.D) (w : edgeDiamond M d) (v : M.Vertex) :
    equilateralEdgeEmbed hconn hface d w ≠ vertexPoint (hconn := hconn) v := by
  obtain ⟨dv, rfl⟩ := M.vertexOf_surjective v
  intro h; rw [vertexPoint_vertexOf] at h
  by_cases him : 0 ≤ w.val.im
  · have hh := equilateralApothem_pos (hface (M.faceOf d))
    rw [equilateralEdgeEmbed_of_im_nonneg hconn hface d w him, equilateralQuotMk_eq_iff] at h
    have hb := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf d)) w.val
    have ha_pos : 0 < stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) := by
      rw [hb.1]; linarith [(div_lt_iff₀ (mul_pos two_pos hh)).mpr (by linarith [w.property.2.1] :
        w.val.im < (1 - w.val.re) * (2 * equilateralApothem (M.faceDegree (M.faceOf d))))]
    have hb1_pos : 0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) := by
      rw [hb.2.1]; linarith [(div_lt_iff₀ (mul_pos two_pos hh)).mpr (by linarith [w.property.1] :
        w.val.im < w.val.re * (2 * equilateralApothem (M.faceDegree (M.faceOf d))))]
    have hsum := stdTriBary_sum (wedgeToStd (M.faceDegree (M.faceOf d)) w.val)
    have hv0 := stdTriBary_v0
    rcases h with ⟨_, _⟩ | ⟨_, _, hv⟩ | ⟨_, _, _, _, he⟩ | ⟨_, hc0, _⟩ | ⟨_, _, _, hprod⟩
    · linarith
    · rcases hv with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> linarith
    · rcases he with ⟨_, hz⟩ | ⟨_, h0, _⟩
      · have := congrArg (fun x : stdTriangle ↦ stdTriBary 1 x.val) hz; dsimp only at this; linarith
      · dsimp only at h0; linarith
    · linarith
    · have := congrArg (fun p : M.D × stdTriangle ↦ stdTriBary 1 p.2.val) hprod
      dsimp only at this; linarith
  · push Not at him
    have hh' := equilateralApothem_pos (hface (M.faceOf (M.edgeRev d)))
    have hc := congrArg (centerHeight (hconn := hconn)) h
    rw [equilateralEdgeEmbed_of_im_neg hconn hface d w him, centerHeight_equilateralQuotMk,
      centerHeight_equilateralQuotMk, stdTriBary_v0.2.2, (stdTriBary_wedgeToStd _ _).2.2] at hc
    simp only [Complex.sub_im, Complex.one_im, zero_sub] at hc
    linarith [div_pos (neg_pos.mpr him) hh']

/-- A vertex chart hits `vertexPoint w` if and only if `v = w` and `z = 0`. -/
theorem equilateralVertEmbed_eq_vertexPoint_iff (v w : M.Vertex) (z : vertConeBall M v) :
    equilateralVertEmbed hconn hface v z = vertexPoint (hconn := hconn) w ↔
      v = w ∧ z.val = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, hz⟩ ↦ by
    rw [show z = ⟨0, zero_mem_vertConeBall M v⟩ from Subtype.ext hz, equilateralVertEmbed_zero]⟩
  have hz0 : z.val = 0 := by
    by_contra hne
    exact equilateralVertEmbed_ne_vertexPoint_of_ne_zero hconn hface v w z hne h
  rw [show z = ⟨0, zero_mem_vertConeBall M v⟩ from Subtype.ext hz0, equilateralVertEmbed_zero] at h
  exact ⟨vertexPoint_injective h, hz0⟩

/-- An edge chart never hits any face center. -/
theorem equilateralEdgeEmbed_ne_faceCenter (d : M.D) (w : edgeDiamond M d) (f : M.Face) :
    equilateralEdgeEmbed hconn hface d w ≠ faceCenter (hconn := hconn) f := fun h ↦ by
  have hc := congrArg (centerHeight (hconn := hconn)) h
  linarith [centerHeight_equilateralEdgeEmbed_lt_one hconn hface d w,
    centerHeight_faceCenter hconn f]

/-- A spoke chart never hits any face center. -/
theorem equilateralSpokeEmbed_ne_faceCenter (d : M.D)
    (w : spokeDiamond (M.faceDegree (M.faceOf d))) (f : M.Face) :
    equilateralSpokeEmbed hconn hface d w ≠ faceCenter (hconn := hconn) f := fun h ↦ by
  have hc := congrArg (centerHeight (hconn := hconn)) h
  linarith [(centerHeight_equilateralSpokeEmbed_Ioo hconn hface d w).2,
    centerHeight_faceCenter hconn f]

/-- A vertex chart never hits any face center. -/
theorem equilateralVertEmbed_ne_faceCenter (v : M.Vertex) (z : vertConeBall M v) (f : M.Face) :
    equilateralVertEmbed hconn hface v z ≠ faceCenter (hconn := hconn) f := by
  by_cases hz0 : z.val = 0
  · rw [show z = ⟨0, zero_mem_vertConeBall M v⟩ from Subtype.ext hz0, equilateralVertEmbed_zero]
    exact vertexPoint_ne_faceCenter v f
  · have hb := vertUnfoldedAngle_bounds hface v z.val
    set j := (existsUnique_vertSector hface v hb.1 hb.2).choose
    have hj := (existsUnique_vertSector hface v hb.1 hb.2).choose_spec.1
    rcases eq_or_lt_of_le hj.1 with hray | hgt
    · obtain ⟨hev, -⟩ := equilateralVertEmbed_eventuallyEq_edge hconn hface v z hz0 j hray.symm
      obtain ⟨hed, hval⟩ := hev.self_of_nhds
      rw [hval]; exact equilateralEdgeEmbed_ne_faceCenter hconn hface _ _ f
    · obtain ⟨hev, -⟩ := equilateralVertEmbed_eventuallyEq_spoke hconn hface v z hz0 j hgt hj.2
      obtain ⟨hsp, hval⟩ := hev.self_of_nhds
      rw [hval]; exact equilateralSpokeEmbed_ne_faceCenter hconn hface _ _ f

/-- A face chart hits `faceCenter f'` if and only if `f = f'` and `u = 0`. -/
theorem equilateralFaceEmbed_eq_faceCenter_iff (f f' : M.Face)
    (u : faceCenterBall (M.faceDegree f)) :
    equilateralFaceEmbed hconn hface f u = faceCenter (hconn := hconn) f' ↔
      f = f' ∧ u.val = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, hu0⟩ ↦ by
    rw [show u = ⟨0, zero_mem_faceCenterBall (hface f)⟩ from Subtype.ext hu0,
      equilateralFaceEmbed_zero]⟩
  have hu0 : u.val = 0 := by
    obtain ⟨j, hj⟩ := exists_mem_faceClosedSector (hface f) u.val
    obtain ⟨hre1, hre2⟩ := (mem_faceClosedSector_iff _ _ _).mp hj
    have hc := congrArg (centerHeight (hconn := hconn)) h
    rw [equilateralFaceEmbed_eq_quot hconn hface f j u hj, centerHeight_equilateralQuotMk,
      centerHeight_faceCenter, (stdTriBary_wedgeToStd _ _).2.2] at hc
    have hh := equilateralApothem_pos (hface f)
    have him : (faceSectorToWedge (M.faceDegree f) j u.val).im =
        equilateralApothem (M.faceDegree f) := (div_eq_one_iff_eq hh.ne').mp hc
    rw [faceSectorToWedge_def, Complex.add_im, wedgeApex_im] at him
    have him0 : (Complex.exp
        (((-(2 * Real.pi * (j : ℝ) / (M.faceDegree f : ℝ)) : ℝ) : ℂ) * Complex.I) * u.val).im = 0 :=
      by linarith
    rw [faceSectorToWedge_def, Complex.add_re, Complex.add_im, wedgeApex_re, wedgeApex_im,
      him0, add_zero] at hre1 hre2
    have hre0 : (Complex.exp
        (((-(2 * Real.pi * (j : ℝ) / (M.faceDegree f : ℝ)) : ℝ) : ℂ) * Complex.I) * u.val).re = 0 :=
      by nlinarith
    exact (mul_eq_zero.mp (Complex.ext hre0 him0)).resolve_left (Complex.exp_ne_zero _)
  rw [show u = ⟨0, zero_mem_faceCenterBall (hface f)⟩ from Subtype.ext hu0,
    equilateralFaceEmbed_zero] at h
  exact ⟨faceCenter_injective h, hu0⟩

/-- Near any nonzero `u₀ ∈ faceCenterBall (M.faceDegree f)`, `equilateralFaceEmbed f` agrees via
`faceToWedgeMotion (M.faceDegree f) j` either with `equilateralEdgeEmbed (faceCycleDart M f j)`
(when `u₀` lies in an open sector) or with `equilateralSpokeEmbed (faceCycleDart M f j)` (when
`u₀` lies on a sector boundary ray). -/
theorem equilateralFaceEmbed_eventually_edge_or_spoke (f : M.Face)
    (u₀ : faceCenterBall (M.faceDegree f)) (hu₀ : u₀.val ≠ 0) :
    (∃ j : Fin (M.faceDegree f), ∀ᶠ u : faceCenterBall (M.faceDegree f) in 𝓝 u₀,
      ∃ hed : faceToWedgeMotion (M.faceDegree f) j • u.val ∈
          edgeDiamond M (faceCycleDart M f j),
        equilateralFaceEmbed hconn hface f u =
          equilateralEdgeEmbed hconn hface (faceCycleDart M f j) ⟨_, hed⟩) ∨
    (∃ j : Fin (M.faceDegree f), ∀ᶠ u : faceCenterBall (M.faceDegree f) in 𝓝 u₀,
      ∃ hsp : faceToWedgeMotion (M.faceDegree f) j • u.val ∈
          spokeDiamond (M.faceDegree (M.faceOf (faceCycleDart M f j))),
        equilateralFaceEmbed hconn hface f u =
          equilateralSpokeEmbed hconn hface (faceCycleDart M f j) ⟨_, hsp⟩) := by
  have hk := hface f
  have hh := equilateralApothem_pos hk
  obtain ⟨j₀, hj₀⟩ := exists_mem_faceClosedSector hk u₀.val
  obtain ⟨hj₀1, hj₀2⟩ := (mem_faceClosedSector_iff _ _ _).mp hj₀
  have hray_spoke : ∀ (j : Fin (M.faceDegree f)),
      u₀.val ∈ faceClosedSector (M.faceDegree f) j →
      (faceSectorToWedge (M.faceDegree f) j u₀.val).im =
        2 * equilateralApothem (M.faceDegree f) *
          (1 - (faceSectorToWedge (M.faceDegree f) j u₀.val).re) →
      ∀ᶠ u : faceCenterBall (M.faceDegree f) in 𝓝 u₀,
        ∃ hsp : faceToWedgeMotion (M.faceDegree f) j • u.val ∈
            spokeDiamond (M.faceDegree (M.faceOf (faceCycleDart M f j))),
          equilateralFaceEmbed hconn hface f u =
            equilateralSpokeEmbed hconn hface (faceCycleDart M f j) ⟨_, hsp⟩ := by
    intro j hj_sec hline₀
    obtain ⟨hj_sec1, -⟩ := (mem_faceClosedSector_iff _ _ _).mp hj_sec
    set w₀ := faceSectorToWedge (M.faceDegree f) j u₀.val
    have hw₀_im_pos : 0 < w₀.im := faceSectorToWedge_im_pos_of_ball hk j u₀.property
    have hw₀_im_lt : w₀.im < equilateralApothem (M.faceDegree f) := by
      have hc_lt1 : centerHeight (equilateralFaceEmbed hconn hface f u₀) ≠ 1 := fun hc1 ↦
        hu₀ ((equilateralFaceEmbed_eq_faceCenter_iff hconn hface f f u₀).mp <| by
          rw [equilateralFaceEmbed_eq_quot hconn hface f j u₀ hj_sec,
            centerHeight_equilateralQuotMk, (stdTriBary_wedgeToStd _ _).2.2] at hc1
          have him_h : w₀.im = equilateralApothem (M.faceDegree f) :=
            (div_eq_one_iff_eq hh.ne').mp hc1
          have hre_half : w₀.re = 1 / 2 := by nlinarith
          have hwa : w₀ = wedgeApex (M.faceDegree f) := Complex.ext
            (hre_half.trans (wedgeApex_re _).symm) (him_h.trans (wedgeApex_im _).symm)
          have hzero : u₀.val = 0 := by
            have := congrArg (wedgeToFaceSector (M.faceDegree f) j) hwa
            rwa [wedgeToFaceSector_faceSectorToWedge, wedgeToFaceSector_def, sub_self, mul_zero]
              at this
          exact (equilateralFaceEmbed_eq_faceCenter_iff hconn hface f f u₀).mpr ⟨rfl, hzero⟩).2
      rw [equilateralFaceEmbed_eq_quot hconn hface f j u₀ hj_sec,
        centerHeight_equilateralQuotMk, (stdTriBary_wedgeToStd _ _).2.2] at hc_lt1
      have hle_h : w₀.im ≤ equilateralApothem (M.faceDegree f) := by nlinarith [hj_sec1]
      exact lt_of_le_of_ne hle_h fun heq ↦ hc_lt1 (div_self hh.ne' ▸ congrArg (· / _) heq)
    have hre_w₀ : w₀.re = 1 - w₀.im / (2 * equilateralApothem (M.faceDegree f)) := by
      have := (div_eq_iff (mul_pos two_pos hh).ne').mpr (by linarith [hline₀] :
        w₀.im = (1 - w₀.re) * (2 * equilateralApothem (M.faceDegree f)))
      linarith
    have hw₀_sub : w₀ - wedgeApex (M.faceDegree f) =
        ((1 - w₀.im / equilateralApothem (M.faceDegree f) : ℝ) : ℂ) *
          (1 - wedgeApex (M.faceDegree f)) := by
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, wedgeApex_re, zero_mul, sub_zero]
        rw [hre_w₀]; field_simp [hh.ne']; ring
      · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_im, wedgeApex_im, zero_mul, add_zero]
        field_simp [hh.ne']; ring
    have hrot_sub : spokeRotToNext (M.faceDegree f) w₀ =
        wedgeApex (M.faceDegree f) +
          ((1 - w₀.im / equilateralApothem (M.faceDegree f) : ℝ) : ℂ) *
            (0 - wedgeApex (M.faceDegree f)) := by
      rw [spokeRotToNext_def, hw₀_sub, ← mul_assoc, mul_comm (Complex.exp _) _,
        mul_assoc, exp_neg_two_pi_div_mul_sub_wedgeApex hk]
    have hrot_im : (spokeRotToNext (M.faceDegree f) w₀).im = w₀.im := by
      rw [hrot_sub]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.zero_re, Complex.sub_im, Complex.zero_im, wedgeApex_im,
        zero_mul, add_zero]
      field_simp [hh.ne']; ring
    have hrot_re : (spokeRotToNext (M.faceDegree f) w₀).re =
        w₀.im / (2 * equilateralApothem (M.faceDegree f)) := by
      rw [hrot_sub]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.zero_re, Complex.sub_im, Complex.zero_im, wedgeApex_re,
        wedgeApex_im, zero_mul, sub_zero]
      field_simp [hh.ne']; ring
    have hw₀_sp : w₀ ∈ spokeDiamond (M.faceDegree f) := by
      rw [mem_spokeDiamond_iff]
      refine ⟨⟨hw₀_im_pos, by linarith⟩, ⟨by rw [hrot_im]; exact hw₀_im_pos, ?_⟩⟩
      rw [hrot_re, hrot_im]
      have : 2 * equilateralApothem (M.faceDegree f) *
          (1 - w₀.im / (2 * equilateralApothem (M.faceDegree f))) =
          2 * equilateralApothem (M.faceDegree f) - w₀.im := by field_simp [hh.ne']
      linarith
    have hcont : Continuous
        (fun u : faceCenterBall (M.faceDegree f) ↦ faceSectorToWedge (M.faceDegree f) j u.val) :=
      (continuous_faceSectorToWedge (M.faceDegree f) j).comp continuous_subtypeVal
    have hev_sp : ∀ᶠ u : faceCenterBall (M.faceDegree f) in 𝓝 u₀,
        faceSectorToWedge (M.faceDegree f) j u.val ∈ spokeDiamond (M.faceDegree f) :=
      hcont.continuousAt.eventually ((isOpen_spokeDiamond (M.faceDegree f)).mem_nhds hw₀_sp)
    filter_upwards [hev_sp] with u hu_sp
    have hfk : M.faceDegree (M.faceOf (faceCycleDart M f j)) = M.faceDegree f := by
      rw [faceOf_faceCycleDart]
    have hu_sp' : faceToWedgeMotion (M.faceDegree f) j • u.val ∈
        spokeDiamond (M.faceDegree (M.faceOf (faceCycleDart M f j))) := by
      rw [faceToWedgeMotion_smul, hfk]; exact hu_sp
    refine ⟨hu_sp', ?_⟩
    set wu := faceSectorToWedge (M.faceDegree f) j u.val
    by_cases hle : wu.im ≤ 2 * equilateralApothem (M.faceDegree f) * (1 - wu.re)
    · have hu_sec : u.val ∈ faceClosedSector (M.faceDegree f) j :=
        (mem_faceClosedSector_iff _ _ _).mpr ⟨hu_sp.1.2.le, hle⟩
      have hle' : (⟨faceToWedgeMotion (M.faceDegree f) j • u.val, hu_sp'⟩ :
          spokeDiamond (M.faceDegree (M.faceOf (faceCycleDart M f j)))).val.im ≤
          2 * equilateralApothem (M.faceDegree (M.faceOf (faceCycleDart M f j))) *
            (1 - (⟨faceToWedgeMotion (M.faceDegree f) j • u.val, hu_sp'⟩ :
              spokeDiamond (M.faceDegree (M.faceOf (faceCycleDart M f j)))).val.re) := by
        change (faceToWedgeMotion (M.faceDegree f) j • u.val).im ≤
          2 * equilateralApothem (M.faceDegree (M.faceOf (faceCycleDart M f j))) *
            (1 - (faceToWedgeMotion (M.faceDegree f) j • u.val).re)
        rw [faceToWedgeMotion_smul, hfk]; exact hle
      rw [equilateralFaceEmbed_eq_quot hconn hface f j u hu_sec,
        equilateralSpokeEmbed_of_le hconn hface (faceCycleDart M f j) _ hle']
      congr 1; apply Subtype.ext; dsimp only; rw [faceToWedgeMotion_smul, hfk]
    · push Not at hle
      have hb0_neg : stdTriBary 0 (wedgeToStd (M.faceDegree f) wu) < 0 := by
        rw [(stdTriBary_wedgeToStd (M.faceDegree f) wu).1]
        linarith [(lt_div_iff₀ (mul_pos two_pos hh)).mpr (by linarith :
          (1 - wu.re) * (2 * equilateralApothem (M.faceDegree f)) < wu.im)]
      have hb1_pos : 0 < stdTriBary 1 (wedgeToStd (M.faceDegree f)
          (spokeRotToNext (M.faceDegree f) wu)) := by
        rw [spokeRotToNext_bary1_eq_neg_bary0 hk]; linarith
      have hrot_lt1 : (spokeRotToNext (M.faceDegree f) wu).im <
          2 * equilateralApothem (M.faceDegree f) * (spokeRotToNext (M.faceDegree f) wu).re := by
        have hb_rot := (stdTriBary_wedgeToStd (M.faceDegree f)
          (spokeRotToNext (M.faceDegree f) wu)).2.1
        linarith [(div_lt_iff₀ (mul_pos two_pos hh)).mp (by linarith :
          (spokeRotToNext (M.faceDegree f) wu).im / (2 * equilateralApothem (M.faceDegree f)) <
            (spokeRotToNext (M.faceDegree f) wu).re)]
      have hu_sec_next : u.val ∈
          faceClosedSector (M.faceDegree f) (finRotate (M.faceDegree f) j) := by
        rw [mem_faceClosedSector_iff, faceSectorToWedge_finRotate hk]
        exact ⟨hrot_lt1.le, hu_sp.2.2.le⟩
      have hgt' : 2 * equilateralApothem (M.faceDegree (M.faceOf (faceCycleDart M f j))) *
          (1 - (⟨faceToWedgeMotion (M.faceDegree f) j • u.val, hu_sp'⟩ :
            spokeDiamond (M.faceDegree (M.faceOf (faceCycleDart M f j)))).val.re) <
          (⟨faceToWedgeMotion (M.faceDegree f) j • u.val, hu_sp'⟩ :
            spokeDiamond (M.faceDegree (M.faceOf (faceCycleDart M f j)))).val.im := by
        change 2 * equilateralApothem (M.faceDegree (M.faceOf (faceCycleDart M f j))) *
            (1 - (faceToWedgeMotion (M.faceDegree f) j • u.val).re) <
          (faceToWedgeMotion (M.faceDegree f) j • u.val).im
        rw [faceToWedgeMotion_smul, hfk]; exact hle
      rw [equilateralFaceEmbed_eq_quot hconn hface f (finRotate (M.faceDegree f) j) u hu_sec_next,
        equilateralSpokeEmbed_of_gt hconn hface (faceCycleDart M f j) _ hgt']
      exact congrArg₂ (equilateralQuotMk (hconn := hconn)) (facePerm_faceCycleDart M f j).symm
        (Subtype.ext (by dsimp only; rw [faceToWedgeMotion_smul, hfk,
          faceSectorToWedge_finRotate hk]))
  rcases lt_or_eq_of_le hj₀2 with hlt2 | heq2
  · rcases lt_or_eq_of_le hj₀1 with hlt1 | heq1
    · left; refine ⟨j₀, ?_⟩
      set d := faceCycleDart M f j₀
      have hfk : M.faceDegree (M.faceOf d) = M.faceDegree f := by rw [faceOf_faceCycleDart]
      set w₀ := faceSectorToWedge (M.faceDegree f) j₀ u₀.val
      have hw₀_im_pos : 0 < w₀.im := faceSectorToWedge_im_pos_of_ball hk j₀ u₀.property
      have hw₀_re_pos : 0 < w₀.re := by nlinarith
      have hw₀_re_lt1 : w₀.re < 1 := by nlinarith
      have hh' := equilateralApothem_pos (hface (M.faceOf (M.edgeRev d)))
      have hw₀_ed : w₀ ∈ edgeDiamond M d := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hfk]; exact hlt1
        · rw [hfk]; exact hlt2
        · linarith [mul_pos (mul_pos two_pos hh') hw₀_re_pos]
        · linarith [mul_pos (mul_pos two_pos hh') (sub_pos.mpr hw₀_re_lt1)]
      have hcont : Continuous
          (fun u : faceCenterBall (M.faceDegree f) ↦
            faceSectorToWedge (M.faceDegree f) j₀ u.val) :=
        (continuous_faceSectorToWedge (M.faceDegree f) j₀).comp continuous_subtypeVal
      have hev_ed : ∀ᶠ u : faceCenterBall (M.faceDegree f) in 𝓝 u₀,
          faceSectorToWedge (M.faceDegree f) j₀ u.val ∈ edgeDiamond M d :=
        hcont.continuousAt.eventually ((isOpen_edgeDiamond M d).mem_nhds hw₀_ed)
      have hev_im : ∀ᶠ u : faceCenterBall (M.faceDegree f) in 𝓝 u₀,
          0 < (faceSectorToWedge (M.faceDegree f) j₀ u.val).im :=
        (Complex.continuous_im.comp hcont).continuousAt.eventually (isOpen_Ioi.mem_nhds hw₀_im_pos)
      filter_upwards [hev_ed, hev_im] with u hu_ed hu_im
      have hu_ed' : faceToWedgeMotion (M.faceDegree f) j₀ • u.val ∈ edgeDiamond M d := by
        rw [faceToWedgeMotion_smul]; exact hu_ed
      have hu_sec : u.val ∈ faceClosedSector (M.faceDegree f) j₀ := by
        have h1 := hu_ed.1; have h2 := hu_ed.2.1; rw [hfk] at h1 h2
        exact (mem_faceClosedSector_iff _ _ _).mpr ⟨h1.le, h2.le⟩
      refine ⟨hu_ed', ?_⟩
      have him_nn : 0 ≤
          (⟨faceToWedgeMotion (M.faceDegree f) j₀ • u.val, hu_ed'⟩ : edgeDiamond M d).val.im := by
        change 0 ≤ (faceToWedgeMotion (M.faceDegree f) j₀ • u.val).im
        rw [faceToWedgeMotion_smul]; exact hu_im.le
      rw [equilateralFaceEmbed_eq_quot hconn hface f j₀ u hu_sec,
        equilateralEdgeEmbed_of_im_nonneg hconn hface d _ him_nn]
      congr 1; apply Subtype.ext; dsimp only; rw [faceToWedgeMotion_smul, hfk]
    · right
      set j_prev := (finRotate (M.faceDegree f)).symm j₀
      have hrot_prev : finRotate (M.faceDegree f) j_prev = j₀ := Equiv.apply_symm_apply _ j₀
      have hb1_0 : stdTriBary 1
          (wedgeToStd (M.faceDegree f) (faceSectorToWedge (M.faceDegree f) j₀ u₀.val)) = 0 := by
        rw [(stdTriBary_wedgeToStd (M.faceDegree f) _).2.1, heq1]; field_simp [hh.ne']; ring
      have ha0_prev : stdTriBary 0
          (wedgeToStd (M.faceDegree f) (faceSectorToWedge (M.faceDegree f) j_prev u₀.val)) = 0 := by
        have hrel := spokeRotToNext_bary1_eq_neg_bary0 hk
          (faceSectorToWedge (M.faceDegree f) j_prev u₀.val)
        rw [← faceSectorToWedge_finRotate hk, hrot_prev, hb1_0] at hrel; linarith
      have hline_prev : (faceSectorToWedge (M.faceDegree f) j_prev u₀.val).im =
          2 * equilateralApothem (M.faceDegree f) *
            (1 - (faceSectorToWedge (M.faceDegree f) j_prev u₀.val).re) := by
        have hb0 := (stdTriBary_wedgeToStd (M.faceDegree f)
          (faceSectorToWedge (M.faceDegree f) j_prev u₀.val)).1
        rw [ha0_prev] at hb0
        have := (div_eq_iff (mul_pos two_pos hh).ne').mp (by linarith :
          (faceSectorToWedge (M.faceDegree f) j_prev u₀.val).im /
            (2 * equilateralApothem (M.faceDegree f)) =
            1 - (faceSectorToWedge (M.faceDegree f) j_prev u₀.val).re)
        linarith
      have hsec_prev : u₀.val ∈ faceClosedSector (M.faceDegree f) j_prev := by
        rw [mem_faceClosedSector_iff]
        refine ⟨?_, hline_prev.le⟩
        set t := 1 - (faceSectorToWedge (M.faceDegree f) j_prev u₀.val).re
        have hw_prev : faceSectorToWedge (M.faceDegree f) j_prev u₀.val =
            wedgeApex (M.faceDegree f) + ((1 - 2 * t : ℝ) : ℂ) *
              (1 - wedgeApex (M.faceDegree f)) := by
          apply Complex.ext
          · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, wedgeApex_re,
              wedgeApex_im, zero_mul, sub_zero]
            dsimp only [t]; ring
          · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, wedgeApex_im,
              zero_mul, add_zero]
            rw [hline_prev]; dsimp only [t]; ring
        have hw_j0 : faceSectorToWedge (M.faceDegree f) j₀ u₀.val =
            wedgeApex (M.faceDegree f) + ((1 - 2 * t : ℝ) : ℂ) *
              (0 - wedgeApex (M.faceDegree f)) := by
          rw [← hrot_prev, faceSectorToWedge_finRotate hk, spokeRotToNext_def, hw_prev,
            add_sub_cancel_left, ← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc,
            exp_neg_two_pi_div_mul_sub_wedgeApex hk]
        have him_eq : (faceSectorToWedge (M.faceDegree f) j_prev u₀.val).im =
            (faceSectorToWedge (M.faceDegree f) j₀ u₀.val).im := by
          rw [hw_prev, hw_j0]
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.sub_re, Complex.one_re, Complex.zero_re, Complex.sub_im, Complex.one_im,
            Complex.zero_im, wedgeApex_im, zero_mul, add_zero]
        have him0_le_h :
            (faceSectorToWedge (M.faceDegree f) j₀ u₀.val).im ≤
              equilateralApothem (M.faceDegree f) := by
          linarith [heq1, hj₀2]
        have ht_le : t ≤ 1 / 2 := by nlinarith [hline_prev, him_eq, him0_le_h]
        dsimp only [t] at ht_le; nlinarith [hline_prev]
      exact ⟨j_prev, hray_spoke j_prev hsec_prev hline_prev⟩
  · right; exact ⟨j₀, hray_spoke j₀ hj₀ heq2⟩

/-! ### Part 3: Edge and Spoke Euclidean-Motion Overlap Transitions -/

/-- Near any `w₀ ∈ edgeDiamond M d` with `1 - w₀ ∈ edgeDiamond M (M.edgeRev d)`,
`equilateralEdgeEmbed d` agrees with `equilateralEdgeEmbed (M.edgeRev d) ∘ (edgeRevMotion • ·)`. -/
theorem equilateralEdgeEmbed_eq_edgeRev_eventually (d : M.D) (w₀ : edgeDiamond M d)
    (hw₀ : 1 - w₀.val ∈ edgeDiamond M (M.edgeRev d)) :
    ∀ᶠ w : edgeDiamond M d in 𝓝 w₀,
      ∃ hed : edgeRevMotion • w.val ∈ edgeDiamond M (M.edgeRev d),
        equilateralEdgeEmbed hconn hface d w =
          equilateralEdgeEmbed hconn hface (M.edgeRev d) ⟨_, hed⟩ := by
  have hcont : Continuous (fun w : edgeDiamond M d ↦ 1 - w.val) :=
    continuous_const.sub continuous_subtypeVal
  filter_upwards [hcont.continuousAt.eventually ((isOpen_edgeDiamond M _).mem_nhds hw₀)]
    with w hw
  have hw' : edgeRevMotion • w.val ∈ edgeDiamond M (M.edgeRev d) := by
    rw [edgeRevMotion_smul]; exact hw
  refine ⟨hw', ?_⟩
  rcases lt_trichotomy w.val.im 0 with hneg | hzero | hpos
  · have hpos' : 0 ≤ (⟨edgeRevMotion • w.val, hw'⟩ : edgeDiamond M (M.edgeRev d)).val.im := by
      change 0 ≤ (edgeRevMotion • w.val).im
      rw [edgeRevMotion_smul, Complex.sub_im, Complex.one_im]; linarith
    rw [equilateralEdgeEmbed_of_im_neg hconn hface d w hneg,
      equilateralEdgeEmbed_of_im_nonneg hconn hface (M.edgeRev d) _ hpos']
    congr 1; apply Subtype.ext; dsimp only; rw [edgeRevMotion_smul]
  · have hnn : 0 ≤ w.val.im := hzero.symm.le
    have hnn' : 0 ≤ (⟨edgeRevMotion • w.val, hw'⟩ : edgeDiamond M (M.edgeRev d)).val.im := by
      change 0 ≤ (edgeRevMotion • w.val).im
      rw [edgeRevMotion_smul, Complex.sub_im, Complex.one_im, hzero, sub_zero]
    rw [equilateralEdgeEmbed_of_im_nonneg hconn hface d w hnn,
      equilateralEdgeEmbed_of_im_zero hconn hface d w hzero,
      equilateralEdgeEmbed_of_im_nonneg hconn hface (M.edgeRev d) _ hnn']
    congr 1; apply Subtype.ext; dsimp only; rw [edgeRevMotion_smul]
  · have hneg' : (⟨edgeRevMotion • w.val, hw'⟩ : edgeDiamond M (M.edgeRev d)).val.im < 0 := by
      change (edgeRevMotion • w.val).im < 0
      rw [edgeRevMotion_smul, Complex.sub_im, Complex.one_im]; linarith
    rw [equilateralEdgeEmbed_of_im_nonneg hconn hface d w hpos.le,
      equilateralEdgeEmbed_of_im_neg hconn hface (M.edgeRev d) _ hneg']
    exact congrArg₂ (equilateralQuotMk (hconn := hconn)) (M.edgeRev_apply_apply d).symm
      (Subtype.ext (by dsimp only; rw [M.edgeRev_apply_apply, edgeRevMotion_smul, sub_sub_cancel]))

/-- On the left open half of `spokeDiamond`, `equilateralSpokeEmbed d` locally equals
`equilateralEdgeEmbed d` via the identity motion. -/
theorem spoke_eventually_edge_left (d : M.D)
    (w₀ : spokeDiamond (M.faceDegree (M.faceOf d)))
    (hlt : w₀.val.im < 2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w₀.val.re)) :
    ∀ᶠ w : spokeDiamond (M.faceDegree (M.faceOf d)) in 𝓝 w₀,
      ∃ hed : (1 : EuclideanMotion2D) • w.val ∈ edgeDiamond M d,
        equilateralSpokeEmbed hconn hface d w =
          equilateralEdgeEmbed hconn hface d ⟨_, hed⟩ := by
  have hh := equilateralApothem_pos (hface (M.faceOf d))
  have hh' := equilateralApothem_pos (hface (M.faceOf (M.edgeRev d)))
  have hw₀_re_pos : 0 < w₀.val.re := by nlinarith [w₀.property.1.1, w₀.property.1.2]
  have hw₀_re_lt1 : w₀.val.re < 1 := by nlinarith [w₀.property.1.1, hlt]
  have hw₀_ed : w₀.val ∈ edgeDiamond M d :=
    ⟨w₀.property.1.2, hlt, by linarith [w₀.property.1.1, mul_pos (mul_pos two_pos hh') hw₀_re_pos],
      by linarith [w₀.property.1.1, mul_pos (mul_pos two_pos hh') (sub_pos.mpr hw₀_re_lt1)]⟩
  filter_upwards [continuous_subtypeVal.continuousAt.eventually
    ((isOpen_edgeDiamond M d).mem_nhds hw₀_ed)] with w hw_ed
  have hw_ed1 : (1 : EuclideanMotion2D) • w.val ∈ edgeDiamond M d := by
    rw [one_smul]; exact hw_ed
  refine ⟨hw_ed1, ?_⟩
  have him_nn : 0 ≤ (⟨(1 : EuclideanMotion2D) • w.val, hw_ed1⟩ : edgeDiamond M d).val.im := by
    change 0 ≤ ((1 : EuclideanMotion2D) • w.val).im; rw [one_smul]; exact w.property.1.1.le
  rw [equilateralSpokeEmbed_of_le hconn hface d w hw_ed.2.1.le,
    equilateralEdgeEmbed_of_im_nonneg hconn hface d _ him_nn]
  congr 1; apply Subtype.ext; dsimp only; rw [one_smul]

/-- On the right open half of `spokeDiamond`, `equilateralSpokeEmbed d` locally agrees with
`equilateralEdgeEmbed (M.facePerm d) ∘ (spokeToNextMotion k • ·)`. -/
theorem spoke_eventually_edge_right (d : M.D)
    (w₀ : spokeDiamond (M.faceDegree (M.faceOf d)))
    (hgt : 2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w₀.val.re) < w₀.val.im) :
    ∀ᶠ w : spokeDiamond (M.faceDegree (M.faceOf d)) in 𝓝 w₀,
      ∃ hed : spokeToNextMotion (M.faceDegree (M.faceOf d)) • w.val ∈ edgeDiamond M (M.facePerm d),
        equilateralSpokeEmbed hconn hface d w =
          equilateralEdgeEmbed hconn hface (M.facePerm d) ⟨_, hed⟩ := by
  let k := M.faceDegree (M.faceOf d); have hk := hface (M.faceOf d)
  have hh := equilateralApothem_pos hk
  have hh' := equilateralApothem_pos (hface (M.faceOf (M.edgeRev (M.facePerm d))))
  have hfp_k : M.faceDegree (M.faceOf (M.facePerm d)) = k := by rw [M.faceOf_facePerm]
  set r₀ := spokeRotToNext k w₀.val
  have hb0_neg : stdTriBary 0 (wedgeToStd k w₀.val) < 0 := by
    rw [(stdTriBary_wedgeToStd k w₀.val).1]
    linarith [(lt_div_iff₀ (mul_pos two_pos hh)).mpr (by linarith [hgt] :
      (1 - w₀.val.re) * (2 * equilateralApothem k) < w₀.val.im)]
  have hb1_pos : 0 < stdTriBary 1 (wedgeToStd k r₀) := by
    rw [spokeRotToNext_bary1_eq_neg_bary0 hk]; linarith
  have hr₀_lt1 : r₀.im < 2 * equilateralApothem k * r₀.re := by
    have hb_rot := (stdTriBary_wedgeToStd k r₀).2.1
    linarith [(div_lt_iff₀ (mul_pos two_pos hh)).mp (by linarith :
      r₀.im / (2 * equilateralApothem k) < r₀.re)]
  have hr₀_im_pos : 0 < r₀.im := w₀.property.2.1
  have hr₀_re_pos : 0 < r₀.re := by nlinarith [hr₀_im_pos, hr₀_lt1]
  have hr₀_re_lt1 : r₀.re < 1 := by nlinarith [hr₀_im_pos, w₀.property.2.2]
  have hr₀_ed : r₀ ∈ edgeDiamond M (M.facePerm d) := by
    refine ⟨by rw [hfp_k]; exact hr₀_lt1, by rw [hfp_k]; exact w₀.property.2.2,
      by linarith [hr₀_im_pos, mul_pos (mul_pos two_pos hh') hr₀_re_pos],
      by linarith [hr₀_im_pos, mul_pos (mul_pos two_pos hh') (sub_pos.mpr hr₀_re_lt1)]⟩
  have hcont_r : Continuous (fun w : spokeDiamond k ↦ spokeRotToNext k w.val) :=
    (continuous_spokeRotToNext k).comp continuous_subtypeVal
  have hev_gt : ∀ᶠ w : spokeDiamond k in 𝓝 w₀,
      2 * equilateralApothem k * (1 - w.val.re) < w.val.im :=
    (isOpen_lt (continuous_const.mul (continuous_const.sub
      (Complex.continuous_re.comp continuous_subtypeVal)))
      (Complex.continuous_im.comp continuous_subtypeVal)).mem_nhds hgt
  filter_upwards [hev_gt,
    hcont_r.continuousAt.eventually ((isOpen_edgeDiamond M (M.facePerm d)).mem_nhds hr₀_ed)] with
    w hw_gt hw_ed
  have hw_ed' : spokeToNextMotion k • w.val ∈ edgeDiamond M (M.facePerm d) := by
    rw [spokeToNextMotion_smul]; exact hw_ed
  refine ⟨hw_ed', ?_⟩
  have him_nn : 0 ≤
      (⟨spokeToNextMotion k • w.val, hw_ed'⟩ : edgeDiamond M (M.facePerm d)).val.im := by
    change 0 ≤ (spokeToNextMotion k • w.val).im
    rw [spokeToNextMotion_smul]; exact w.property.2.1.le
  rw [equilateralSpokeEmbed_of_gt hconn hface d w hw_gt,
    equilateralEdgeEmbed_of_im_nonneg hconn hface (M.facePerm d) _ him_nn]
  congr 1; apply Subtype.ext; dsimp only; rw [spokeToNextMotion_smul, hfp_k]

/-- Helper: a point on the spoke line (`stdTriBary 0 = 0`, `0 < stdTriBary 2 < 1`) cannot equal a
point with strictly positive `stdTriBary 0` and `stdTriBary 1`. -/
private theorem spoke_onLine_ne_strictBary {d₁ d₂ : M.D} {z₁ z₂ : stdTriangle}
    (ha1 : stdTriBary 0 z₁.val = 0) (hc1_pos : 0 < stdTriBary 2 z₁.val)
    (hc1_lt1 : stdTriBary 2 z₁.val < 1)
    (ha2 : 0 < stdTriBary 0 z₂.val) (hb2 : 0 < stdTriBary 1 z₂.val) :
    equilateralQuotMk (hconn := hconn) d₁ z₁ ≠ equilateralQuotMk (hconn := hconn) d₂ z₂ := by
  intro heq
  rw [equilateralQuotMk_eq_iff] at heq
  rcases heq with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hprod⟩
  · linarith
  · linarith
  · linarith
  · rcases hs with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;> linarith
  · have := congrArg (fun p : M.D × stdTriangle ↦ stdTriBary 0 p.2.val) hprod
    dsimp only at this; linarith

/-- Every point of `edgeDiamond M d` has a representative `(da, wa)` with `0 ≤ wa.im` and strictly
positive barycentric coordinates `0 < a, 0 < b, c < 1`. -/
private theorem edgeDiamond_strictBary_rep (d : M.D) (w : edgeDiamond M d) :
    ∃ (da : M.D) (wa : ℂ), 0 ≤ wa.im ∧
      ((da = d ∧ wa = w.val) ∨ (da = M.edgeRev d ∧ wa = 1 - w.val)) ∧
      ∃ hz : wedgeToStd (M.faceDegree (M.faceOf da)) wa ∈ stdTriangle,
        0 < stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf da)) wa) ∧
        0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf da)) wa) ∧
        stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf da)) wa) < 1 ∧
        equilateralEdgeEmbed hconn hface d w = equilateralQuotMk da ⟨_, hz⟩ := by
  by_cases him : 0 ≤ w.val.im
  · have hh := equilateralApothem_pos (hface (M.faceOf d))
    have hb := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf d)) w.val
    have ha : 0 < stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) := by
      rw [hb.1]; linarith [(div_lt_iff₀ (mul_pos two_pos hh)).mpr (by linarith [w.property.2.1] :
        w.val.im < (1 - w.val.re) * (2 * equilateralApothem (M.faceDegree (M.faceOf d))))]
    have hb1 : 0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) := by
      rw [hb.2.1]; linarith [(div_lt_iff₀ (mul_pos two_pos hh)).mpr (by linarith [w.property.1] :
        w.val.im < w.val.re * (2 * equilateralApothem (M.faceDegree (M.faceOf d))))]
    have hc : stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) < 1 := by
      linarith [stdTriBary_sum (wedgeToStd (M.faceDegree (M.faceOf d)) w.val)]
    exact ⟨d, w.val, him, Or.inl ⟨rfl, rfl⟩,
      wedgeToStd_mem_of_edgeDiamond_nonneg hface w.property him, ha, hb1, hc,
      equilateralEdgeEmbed_of_im_nonneg hconn hface d w him⟩
  · push Not at him
    have hh' := equilateralApothem_pos (hface (M.faceOf (M.edgeRev d)))
    have hb := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w.val)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub] at hb
    have ha : 0 < stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d)))
        (1 - w.val)) := by
      rw [hb.1]; linarith [(div_lt_iff₀ (mul_pos two_pos hh')).mpr
        (by linarith [w.property.2.2.1] : -w.val.im <
          w.val.re * (2 * equilateralApothem (M.faceDegree (M.faceOf (M.edgeRev d)))))]
    have hb1 : 0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d)))
        (1 - w.val)) := by
      rw [hb.2.1]; linarith [(div_lt_iff₀ (mul_pos two_pos hh')).mpr
        (by linarith [w.property.2.2.2] : -w.val.im <
          (1 - w.val.re) * (2 * equilateralApothem (M.faceDegree (M.faceOf (M.edgeRev d)))))]
    have hc : stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d)))
        (1 - w.val)) < 1 := by
      linarith [stdTriBary_sum
        (wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w.val))]
    exact ⟨M.edgeRev d, 1 - w.val, by simp [him.le], Or.inr ⟨rfl, rfl⟩,
      wedgeToStd_one_sub_mem_of_edgeDiamond_nonpos hface w.property him.le, ha, hb1, hc,
      equilateralEdgeEmbed_of_im_neg hconn hface d w him⟩

/-- Exact overlap classification between two edge charts: either `d₁ = d₂` with `w₁ = w₂`, or
`d₂ = M.edgeRev d₁` with `w₂ = 1 - w₁`. -/
theorem edge_edge_overlap_case (d₁ d₂ : M.D) (w₁ : edgeDiamond M d₁) (w₂ : edgeDiamond M d₂)
    (heq : equilateralEdgeEmbed hconn hface d₁ w₁ = equilateralEdgeEmbed hconn hface d₂ w₂) :
    (d₁ = d₂ ∧ w₁.val = w₂.val) ∨ (d₂ = M.edgeRev d₁ ∧ 1 - w₁.val = w₂.val) := by
  obtain ⟨da₁, wa₁, -, hrel₁, hz₁, ha₁, hb₁, hc₁, heq₁⟩ :=
    edgeDiamond_strictBary_rep hconn hface d₁ w₁
  obtain ⟨da₂, wa₂, -, hrel₂, hz₂, ha₂, hb₂, hc₂, heq₂⟩ :=
    edgeDiamond_strictBary_rep hconn hface d₂ w₂
  rw [heq₁, heq₂, equilateralQuotMk_eq_iff] at heq
  have hcore : (da₁ = da₂ ∧ wa₁ = wa₂) ∨ (da₂ = M.edgeRev da₁ ∧ 1 - wa₁ = wa₂) := by
    rcases heq with ⟨h1, _, _⟩ | ⟨_, _, hv⟩ | ⟨hc0_1, hc0_2, _, _, he⟩ |
        ⟨_, _, _, hs⟩ | ⟨_, _, _, hprod⟩
    · linarith
    · rcases hv with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;>
        linarith [stdTriBary_sum (wedgeToStd (M.faceDegree (M.faceOf da₁)) wa₁),
          stdTriBary_sum (wedgeToStd (M.faceDegree (M.faceOf da₂)) wa₂)]
    · rcases he with ⟨hd, hz⟩ | ⟨hd, h0_eq, h1_eq⟩
      · obtain rfl : da₁ = da₂ := hd
        have hval := congrArg Subtype.val hz; dsimp only at hval
        exact Or.inl ⟨rfl, (stdToWedge_wedgeToStd (hface _) wa₁).symm.trans
          ((congrArg (stdToWedge _) hval).trans (stdToWedge_wedgeToStd (hface _) wa₂))⟩
      · right; refine ⟨hd, ?_⟩
        have hb_a1 := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf da₁)) wa₁
        have hb_a2 := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf da₂)) wa₂
        have him0_1 : wa₁.im = 0 :=
          (div_eq_zero_iff.mp (hb_a1.2.2 ▸ hc0_1)).resolve_right
            (equilateralApothem_pos (hface _)).ne'
        have him0_2 : wa₂.im = 0 :=
          (div_eq_zero_iff.mp (hb_a2.2.2 ▸ hc0_2)).resolve_right
            (equilateralApothem_pos (hface _)).ne'
        dsimp only at h0_eq h1_eq
        apply Complex.ext
        · simp only [Complex.sub_re, Complex.one_re]
          rw [hb_a2.1, hb_a1.2.1, him0_1, him0_2, zero_div, zero_div, sub_zero, sub_zero] at h0_eq
          linarith
        · simp [him0_1, him0_2]
    · rcases hs with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> linarith
    · obtain ⟨rfl, hz⟩ := Prod.mk.inj hprod
      have hval := congrArg Subtype.val hz; dsimp only at hval
      exact Or.inl ⟨rfl, (stdToWedge_wedgeToStd (hface _) wa₁).symm.trans
        ((congrArg (stdToWedge _) hval).trans (stdToWedge_wedgeToStd (hface _) wa₂))⟩
  rcases hrel₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hrel₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hcore with ⟨hd, hw⟩ | ⟨hd, hw⟩
  · exact Or.inl ⟨hd, hw⟩
  · exact Or.inr ⟨hd, hw⟩
  · exact Or.inr ⟨by rw [hd, M.edgeRev_apply_apply], by linear_combination -hw⟩
  · exact Or.inl ⟨M.edgeRev.injective hd.symm, by linear_combination -hw⟩
  · exact Or.inr ⟨hd.symm, hw⟩
  · exact Or.inl ⟨by rw [hd, M.edgeRev_apply_apply], by linear_combination hw⟩
  · exact Or.inl ⟨M.edgeRev.injective hd, by linear_combination -hw⟩
  · exact Or.inr ⟨M.edgeRev.injective hd, by linear_combination -hw⟩

/-- A point on the spoke line of `spokeDiamond` cannot equal any point in an edge chart. -/
private theorem spoke_onLine_ne_edge (d₁ d₂ : M.D)
    (w₁ : spokeDiamond (M.faceDegree (M.faceOf d₁))) (w₂ : edgeDiamond M d₂)
    (hline : w₁.val.im = 2 * equilateralApothem (M.faceDegree (M.faceOf d₁)) * (1 - w₁.val.re)) :
    equilateralSpokeEmbed hconn hface d₁ w₁ ≠ equilateralEdgeEmbed hconn hface d₂ w₂ := by
  have hh1 := equilateralApothem_pos (hface (M.faceOf d₁))
  have ha0 : stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d₁)) w₁.val) = 0 := by
    rw [(stdTriBary_wedgeToStd _ w₁.val).1, hline]; field_simp [hh1.ne']; ring
  have hc1_pos : 0 < stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d₁)) w₁.val) := by
    rw [(stdTriBary_wedgeToStd _ w₁.val).2.2]; exact div_pos w₁.property.1.1 hh1
  have hc1_lt1 : stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d₁)) w₁.val) < 1 := by
    rw [(stdTriBary_wedgeToStd _ w₁.val).2.2, div_lt_one hh1]; linarith [w₁.property.1.2]
  obtain ⟨da₂, wa₂, -, -, hz₂, ha₂, hb₂, -, heq₂⟩ := edgeDiamond_strictBary_rep hconn hface d₂ w₂
  rw [equilateralSpokeEmbed_of_le hconn hface d₁ w₁ hline.le, heq₂]
  exact spoke_onLine_ne_strictBary hconn ha0 hc1_pos hc1_lt1 ha₂ hb₂

/-- Helper composing two local `EuclideanMotion2D` overlap germs. -/
private theorem compose_smul_overlap {U₁ U₂ U₃ : Opens ℂ}
    {φ₁ : U₁ → EquilateralSurface M hconn} {φ₂ : U₂ → EquilateralSurface M hconn}
    {φ₃ : U₃ → EquilateralSurface M hconn}
    {x₁ : U₁} {x₂ : U₂} {x₃ : U₃} {g₁ g₂ : EuclideanMotion2D}
    (hg₁ : g₁ • x₁.val = x₂.val) (hg₂ : g₂ • x₂.val = x₃.val)
    (hev₁ : ∀ᶠ x : U₁ in 𝓝 x₁, ∃ h₁ : g₁ • x.val ∈ U₂, φ₁ x = φ₂ ⟨_, h₁⟩)
    (hev₂ : ∀ᶠ y : U₂ in 𝓝 x₂, ∃ h₂ : g₂ • y.val ∈ U₃, φ₂ y = φ₃ ⟨_, h₂⟩) :
    (g₂ * g₁) • x₁.val = x₃.val ∧
      ∀ᶠ x : U₁ in 𝓝 x₁, ∃ h₃ : (g₂ * g₁) • x.val ∈ U₃, φ₁ x = φ₃ ⟨_, h₃⟩ := by
  refine ⟨by rw [mul_smul, hg₁, hg₂], ?_⟩
  obtain ⟨S₂, hS₂_ev, hS₂_open, hx₂S₂⟩ := _root_.eventually_nhds_iff.mp hev₂
  obtain ⟨W₂, hW₂_open, hW₂_eq⟩ := isOpen_induced_iff.mp hS₂_open
  have hx₂W₂ : g₁ • x₁.val ∈ W₂ := by
    rw [hg₁]; have : x₂ ∈ Subtype.val ⁻¹' W₂ := hW₂_eq.symm ▸ hx₂S₂; exact this
  have hcont₁ : Continuous (fun x : U₁ ↦ g₁ • x.val) :=
    (continuous_const_smul g₁).comp continuous_subtypeVal
  filter_upwards [hev₁, hcont₁.continuousAt.eventually (hW₂_open.mem_nhds hx₂W₂)]
    with x ⟨h₁, hval₁⟩ hxW₂
  have hxS₂ : (⟨g₁ • x.val, h₁⟩ : U₂) ∈ S₂ := by rw [← hW₂_eq]; exact hxW₂
  obtain ⟨h₂, hval₂⟩ := hS₂_ev _ hxS₂
  have h₃ : (g₂ * g₁) • x.val ∈ U₃ := by rw [mul_smul]; exact h₂
  exact ⟨h₃, hval₁.trans (hval₂.trans (congrArg φ₃ (Subtype.ext (mul_smul g₂ g₁ x.val).symm)))⟩

/-- Helper inverting a local `EuclideanMotion2D` overlap germ. -/
private theorem symm_smul_overlap {U₁ U₂ : Opens ℂ}
    {φ₁ : U₁ → EquilateralSurface M hconn} {φ₂ : U₂ → EquilateralSurface M hconn}
    {x₁ : U₁} {x₂ : U₂} {g : EuclideanMotion2D}
    (hg : g • x₁.val = x₂.val)
    (hev : ∀ᶠ x : U₁ in 𝓝 x₁, ∃ h : g • x.val ∈ U₂, φ₁ x = φ₂ ⟨_, h⟩) :
    g⁻¹ • x₂.val = x₁.val ∧
      ∀ᶠ y : U₂ in 𝓝 x₂, ∃ h : g⁻¹ • y.val ∈ U₁, φ₂ y = φ₁ ⟨_, h⟩ := by
  have hg' : g⁻¹ • x₂.val = x₁.val := by rw [← hg, inv_smul_smul]
  refine ⟨hg', ?_⟩
  obtain ⟨S, hS_ev, hS_open, hx₁S⟩ := _root_.eventually_nhds_iff.mp hev
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hS_open
  have hx₁W : g⁻¹ • x₂.val ∈ W ∩ (U₁ : Set ℂ) := by
    rw [hg']; exact ⟨by have : x₁ ∈ Subtype.val ⁻¹' W := hW_eq.symm ▸ hx₁S; exact this, x₁.property⟩
  have hcont : Continuous (fun y : U₂ ↦ g⁻¹ • y.val) :=
    (continuous_const_smul g⁻¹).comp continuous_subtypeVal
  filter_upwards [hcont.continuousAt.eventually ((hW_open.inter U₁.isOpen).mem_nhds hx₁W)]
    with y ⟨hyW, hyU₁⟩
  have hyS : (⟨g⁻¹ • y.val, hyU₁⟩ : U₁) ∈ S := by rw [← hW_eq]; exact hyW
  obtain ⟨hy₂, hval⟩ := hS_ev _ hyS
  exact ⟨hyU₁, (congrArg φ₂ (Subtype.ext (smul_inv_smul g y.val).symm)).trans hval.symm⟩

/-- Overlap transition between any two edge or spoke charts is locally given by an explicit
`EuclideanMotion2D`. -/
theorem edge_or_spoke_overlap_smul :
    (∀ (d₁ d₂ : M.D) (w₁ : edgeDiamond M d₁) (w₂ : edgeDiamond M d₂),
      equilateralEdgeEmbed hconn hface d₁ w₁ = equilateralEdgeEmbed hconn hface d₂ w₂ →
      ∃ g : EuclideanMotion2D, g • w₁.val = w₂.val ∧
        ∀ᶠ w : edgeDiamond M d₁ in 𝓝 w₁,
          ∃ hmem : g • w.val ∈ edgeDiamond M d₂,
            equilateralEdgeEmbed hconn hface d₁ w =
              equilateralEdgeEmbed hconn hface d₂ ⟨_, hmem⟩) ∧
    (∀ (d₁ d₂ : M.D) (w₁ : spokeDiamond (M.faceDegree (M.faceOf d₁)))
        (w₂ : spokeDiamond (M.faceDegree (M.faceOf d₂))),
      equilateralSpokeEmbed hconn hface d₁ w₁ = equilateralSpokeEmbed hconn hface d₂ w₂ →
      ∃ g : EuclideanMotion2D, g • w₁.val = w₂.val ∧
        ∀ᶠ w : spokeDiamond (M.faceDegree (M.faceOf d₁)) in 𝓝 w₁,
          ∃ hmem : g • w.val ∈ spokeDiamond (M.faceDegree (M.faceOf d₂)),
            equilateralSpokeEmbed hconn hface d₁ w =
              equilateralSpokeEmbed hconn hface d₂ ⟨_, hmem⟩) ∧
    (∀ (d₁ d₂ : M.D) (w₁ : spokeDiamond (M.faceDegree (M.faceOf d₁))) (w₂ : edgeDiamond M d₂),
      equilateralSpokeEmbed hconn hface d₁ w₁ = equilateralEdgeEmbed hconn hface d₂ w₂ →
      ∃ g : EuclideanMotion2D, g • w₁.val = w₂.val ∧
        ∀ᶠ w : spokeDiamond (M.faceDegree (M.faceOf d₁)) in 𝓝 w₁,
          ∃ hmem : g • w.val ∈ edgeDiamond M d₂,
            equilateralSpokeEmbed hconn hface d₁ w =
              equilateralEdgeEmbed hconn hface d₂ ⟨_, hmem⟩) := by
  have hedge_edge : ∀ (d₁ d₂ : M.D) (w₁ : edgeDiamond M d₁) (w₂ : edgeDiamond M d₂),
      equilateralEdgeEmbed hconn hface d₁ w₁ = equilateralEdgeEmbed hconn hface d₂ w₂ →
      ∃ g : EuclideanMotion2D, g • w₁.val = w₂.val ∧
        ∀ᶠ w : edgeDiamond M d₁ in 𝓝 w₁,
          ∃ hmem : g • w.val ∈ edgeDiamond M d₂,
            equilateralEdgeEmbed hconn hface d₁ w =
              equilateralEdgeEmbed hconn hface d₂ ⟨_, hmem⟩ := by
    intro d₁ d₂ w₁ w₂ heq
    rcases edge_edge_overlap_case hconn hface d₁ d₂ w₁ w₂ heq with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
    · refine ⟨1, by rw [one_smul, hw], ?_⟩
      filter_upwards with w
      exact ⟨by simpa only [one_smul] using w.property,
        congrArg (equilateralEdgeEmbed hconn hface d₁) (Subtype.ext (one_smul _ _).symm)⟩
    · exact ⟨edgeRevMotion, by rw [edgeRevMotion_smul, hw],
        equilateralEdgeEmbed_eq_edgeRev_eventually hconn hface d₁ w₁ (hw.symm ▸ w₂.property)⟩
  have hfac : ∀ (d : M.D) (w₀ : spokeDiamond (M.faceDegree (M.faceOf d))),
      w₀.val.im ≠ 2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w₀.val.re) →
      ∃ (da : M.D) (g : EuclideanMotion2D),
        ∀ᶠ w : spokeDiamond (M.faceDegree (M.faceOf d)) in 𝓝 w₀,
          ∃ hed : g • w.val ∈ edgeDiamond M da,
            equilateralSpokeEmbed hconn hface d w =
              equilateralEdgeEmbed hconn hface da ⟨_, hed⟩ := fun d w₀ hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨d, 1, spoke_eventually_edge_left hconn hface d w₀ hlt⟩
    · exact ⟨M.facePerm d, spokeToNextMotion (M.faceDegree (M.faceOf d)),
        spoke_eventually_edge_right hconn hface d w₀ hgt⟩
  have hspoke_edge : ∀ (d₁ d₂ : M.D) (w₁ : spokeDiamond (M.faceDegree (M.faceOf d₁)))
      (w₂ : edgeDiamond M d₂),
      equilateralSpokeEmbed hconn hface d₁ w₁ = equilateralEdgeEmbed hconn hface d₂ w₂ →
      ∃ g : EuclideanMotion2D, g • w₁.val = w₂.val ∧
        ∀ᶠ w : spokeDiamond (M.faceDegree (M.faceOf d₁)) in 𝓝 w₁,
          ∃ hmem : g • w.val ∈ edgeDiamond M d₂,
            equilateralSpokeEmbed hconn hface d₁ w =
              equilateralEdgeEmbed hconn hface d₂ ⟨_, hmem⟩ := by
    intro d₁ d₂ w₁ w₂ heq
    have hnot_line : w₁.val.im ≠
        2 * equilateralApothem (M.faceDegree (M.faceOf d₁)) * (1 - w₁.val.re) :=
      fun hline ↦ spoke_onLine_ne_edge hconn hface d₁ d₂ w₁ w₂ hline heq
    obtain ⟨da₁, g₁, hev₁⟩ := hfac d₁ w₁ hnot_line
    obtain ⟨hed₁, hval₁⟩ := hev₁.self_of_nhds
    obtain ⟨g, hgw, hev₂⟩ := hedge_edge da₁ d₂ ⟨_, hed₁⟩ w₂ (hval₁.symm.trans heq)
    exact ⟨g * g₁, compose_smul_overlap hconn
      (U₁ := ⟨spokeDiamond (M.faceDegree (M.faceOf d₁)), isOpen_spokeDiamond _⟩)
      (U₂ := ⟨edgeDiamond M da₁, isOpen_edgeDiamond M da₁⟩)
      (U₃ := ⟨edgeDiamond M d₂, isOpen_edgeDiamond M d₂⟩) rfl hgw hev₁ hev₂⟩
  refine ⟨hedge_edge, fun d₁ d₂ w₁ w₂ heq ↦ ?_, hspoke_edge⟩
  by_cases hline1 : w₁.val.im =
      2 * equilateralApothem (M.faceDegree (M.faceOf d₁)) * (1 - w₁.val.re)
  · have hline2 : w₂.val.im =
        2 * equilateralApothem (M.faceDegree (M.faceOf d₂)) * (1 - w₂.val.re) := by
      by_contra hne2
      obtain ⟨da₂, g₂, hev₂⟩ := hfac d₂ w₂ hne2
      obtain ⟨hed₂, hval₂⟩ := hev₂.self_of_nhds
      exact spoke_onLine_ne_edge hconn hface d₁ da₂ w₁ ⟨_, hed₂⟩ hline1 (heq.trans hval₂)
    have hk1 := hface (M.faceOf d₁); have hh1 := equilateralApothem_pos hk1
    have hh2 := equilateralApothem_pos (hface (M.faceOf d₂))
    have ha1 : stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d₁)) w₁.val) = 0 := by
      rw [(stdTriBary_wedgeToStd _ w₁.val).1, hline1]; field_simp [hh1.ne']; ring
    have ha2 : stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d₂)) w₂.val) = 0 := by
      rw [(stdTriBary_wedgeToStd _ w₂.val).1, hline2]; field_simp [hh2.ne']; ring
    have hb1_pos : 0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf d₁)) w₁.val) := by
      rw [(stdTriBary_wedgeToStd _ w₁.val).2.1]
      linarith [(div_lt_iff₀ (mul_pos two_pos hh1)).mpr (by linarith [w₁.property.1.2] :
        w₁.val.im < w₁.val.re * (2 * equilateralApothem (M.faceDegree (M.faceOf d₁))))]
    have hb2_pos : 0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf d₂)) w₂.val) := by
      rw [(stdTriBary_wedgeToStd _ w₂.val).2.1]
      linarith [(div_lt_iff₀ (mul_pos two_pos hh2)).mpr (by linarith [w₂.property.1.2] :
        w₂.val.im < w₂.val.re * (2 * equilateralApothem (M.faceDegree (M.faceOf d₂))))]
    have hc1_pos : 0 < stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d₁)) w₁.val) := by
      rw [(stdTriBary_wedgeToStd _ w₁.val).2.2]; exact div_pos w₁.property.1.1 hh1
    have hc1_lt1 : stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d₁)) w₁.val) < 1 := by
      rw [(stdTriBary_wedgeToStd _ w₁.val).2.2, div_lt_one hh1]; linarith [w₁.property.1.2]
    have hd_eq : d₁ = d₂ ∧ w₁.val = w₂.val := by
      rw [equilateralSpokeEmbed_of_le hconn hface d₁ w₁ hline1.le,
        equilateralSpokeEmbed_of_le hconn hface d₂ w₂ hline2.le,
        equilateralQuotMk_eq_iff] at heq
      rcases heq with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, hc_eq, hs⟩ | ⟨_, _, _, hprod⟩
      · linarith
      · linarith
      · linarith
      · rcases hs with ⟨_, _, hd⟩ | ⟨h0, _, _⟩ | ⟨_, h0, _⟩ | ⟨h0, _, _⟩
        · obtain rfl : d₁ = d₂ := hd
          dsimp only at hc_eq
          rw [(stdTriBary_wedgeToStd _ w₁.val).2.2, (stdTriBary_wedgeToStd _ w₂.val).2.2] at hc_eq
          have him_eq : w₁.val.im = w₂.val.im := by
            have := congrArg (· * equilateralApothem (M.faceDegree (M.faceOf d₁))) hc_eq
            rw [div_mul_cancel₀ _ hh1.ne', div_mul_cancel₀ _ hh1.ne'] at this
            exact this.symm
          exact ⟨rfl, Complex.ext (by nlinarith [hline1, hline2, him_eq]) him_eq⟩
        all_goals linarith
      · obtain ⟨rfl, hz⟩ := Prod.mk.inj hprod
        have hval := congrArg Subtype.val hz; dsimp only at hval
        exact ⟨rfl, (stdToWedge_wedgeToStd hk1 w₁.val).symm.trans
          ((congrArg (stdToWedge _) hval).trans (stdToWedge_wedgeToStd hk1 w₂.val))⟩
    rcases hd_eq with ⟨rfl, hw_eq⟩
    exact ⟨1, by rw [one_smul, hw_eq], Filter.Eventually.of_forall fun w ↦
      ⟨by simpa only [one_smul] using w.property,
        congrArg (equilateralSpokeEmbed hconn hface d₁) (Subtype.ext (one_smul _ _).symm)⟩⟩
  · have hnot_line2 : w₂.val.im ≠
        2 * equilateralApothem (M.faceDegree (M.faceOf d₂)) * (1 - w₂.val.re) := by
      intro hline2
      obtain ⟨da₁, g₁, hev₁⟩ := hfac d₁ w₁ hline1
      obtain ⟨hed₁, hval₁⟩ := hev₁.self_of_nhds
      exact spoke_onLine_ne_edge hconn hface d₂ da₁ w₂ ⟨_, hed₁⟩ hline2 (heq.symm.trans hval₁)
    obtain ⟨da₁, g₁, hev₁⟩ := hfac d₁ w₁ hline1
    obtain ⟨da₂, g₂, hev₂⟩ := hfac d₂ w₂ hnot_line2
    obtain ⟨hed₁, hval₁⟩ := hev₁.self_of_nhds
    obtain ⟨hed₂, hval₂⟩ := hev₂.self_of_nhds
    obtain ⟨g_mid, hg_mid_eq, hev_mid⟩ :=
      hedge_edge da₁ da₂ ⟨_, hed₁⟩ ⟨_, hed₂⟩ (hval₁.symm.trans (heq.trans hval₂))
    obtain ⟨h12_eq, hev12⟩ := compose_smul_overlap hconn
      (U₁ := ⟨spokeDiamond (M.faceDegree (M.faceOf d₁)), isOpen_spokeDiamond _⟩)
      (U₂ := ⟨edgeDiamond M da₁, isOpen_edgeDiamond M da₁⟩)
      (U₃ := ⟨edgeDiamond M da₂, isOpen_edgeDiamond M da₂⟩) rfl hg_mid_eq hev₁ hev_mid
    obtain ⟨hsym_eq, hev_sym⟩ := symm_smul_overlap hconn
      (U₁ := ⟨spokeDiamond (M.faceDegree (M.faceOf d₂)), isOpen_spokeDiamond _⟩)
      (U₂ := ⟨edgeDiamond M da₂, isOpen_edgeDiamond M da₂⟩)
      (x₂ := ⟨g₂ • w₂.val, hed₂⟩) rfl hev₂
    exact ⟨g₂⁻¹ * (g_mid * g₁), compose_smul_overlap hconn
      (U₁ := ⟨spokeDiamond (M.faceDegree (M.faceOf d₁)), isOpen_spokeDiamond _⟩)
      (U₂ := ⟨edgeDiamond M da₂, isOpen_edgeDiamond M da₂⟩)
      (U₃ := ⟨spokeDiamond (M.faceDegree (M.faceOf d₂)), isOpen_spokeDiamond _⟩)
      h12_eq hsym_eq hev12 hev_sym⟩

/-- Symmetric `edge`-to-`spoke` local `EuclideanMotion2D` overlap transition. -/
theorem edge_spoke_overlap_smul (d₁ d₂ : M.D) (a : edgeDiamond M d₁)
    (b : spokeDiamond (M.faceDegree (M.faceOf d₂)))
    (hab : equilateralEdgeEmbed hconn hface d₁ a = equilateralSpokeEmbed hconn hface d₂ b) :
    ∃ g : EuclideanMotion2D, g • a.val = b.val ∧
      ∀ᶠ a' : edgeDiamond M d₁ in 𝓝 a,
        ∃ hm : g • a'.val ∈ spokeDiamond (M.faceDegree (M.faceOf d₂)),
          equilateralEdgeEmbed hconn hface d₁ a' =
            equilateralSpokeEmbed hconn hface d₂ ⟨_, hm⟩ := by
  obtain ⟨g, hgb, hev_b⟩ := (edge_or_spoke_overlap_smul hconn hface).2.2 d₂ d₁ b a hab.symm
  exact ⟨g⁻¹, symm_smul_overlap hconn
    (U₁ := ⟨spokeDiamond (M.faceDegree (M.faceOf d₂)), isOpen_spokeDiamond _⟩)
    (U₂ := ⟨edgeDiamond M d₁, isOpen_edgeDiamond M d₁⟩) hgb hev_b⟩

end EquilateralOverlap

end TauCeti
