module

public import PaperLib.Geometry.EuclideanConeSurface.Basic
public import PaperLib.Geometry.EuclideanConeSurface.EquilateralConeChart

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Geometry.Manifold.ContMDiff.Analytic
import TauCeti.Geometry.Manifold.Gluing.Basic

/-!
# Open-Embedding Proofs for Equilateral Surface Coordinate Charts

Given a finite connected ribbon graph `M : PaperLib.RibbonGraph.{0}` with all face degrees at least
`3` (`∀ f : M.Face, 3 ≤ M.faceDegree f`), this module establishes the quotient openness criterion
on `TauCeti.EquilateralSurface M hconn` and proves that all four local chart maps
(`equilateralEdgeEmbed`, `equilateralSpokeEmbed`, `equilateralFaceEmbed`, `equilateralVertEmbed`)
are topological open embeddings, together with complex derivative formulas for `vertBranchPower`.

## Main declarations

- `TauCeti.isOpen_equilateralSurface_iff`: openness criterion via dart triangle preimages.
- `TauCeti.isOpenEmbedding_equilateralEdgeEmbed`,
  `TauCeti.isOpenEmbedding_equilateralSpokeEmbed`,
  `TauCeti.isOpenEmbedding_equilateralFaceEmbed`,
  `TauCeti.isOpenEmbedding_equilateralVertEmbed`.
- `TauCeti.hasDerivAt_vertBranchPower`, `TauCeti.deriv_vertBranchPower_ne_zero`.
-/

public section
open PaperLib
noncomputable section

open Complex Metric Real Set TopologicalSpace Topology unitInterval ChartedSpace StructureGroupoid
open scoped Manifold ContDiff

namespace TauCeti

open PaperLib
section EquilateralOpenEmbeddings

variable {M : RibbonGraph.{0}} (hconn : M.IsConnected)
  (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)

/-! ### Part 1: Quotient Openness Criterion and Open Embeddings -/

/-- A subset `W` of `EquilateralSurface M hconn` is open if and only if its preimage under every
dart map `equilateralQuotMk d : stdTriangle → EquilateralSurface M hconn` is open. -/
theorem isOpen_equilateralSurface_iff {W : Set (EquilateralSurface M hconn)} :
    IsOpen W ↔ ∀ d : M.D, IsOpen (equilateralQuotMk (hconn := hconn) d ⁻¹' W) := by
  refine ⟨fun hW d ↦ hW.preimage (continuous_equilateralQuotMk d), fun h ↦ ?_⟩
  let _ : TopologicalSpace M.D := ⊥
  have _ : DiscreteTopology M.D := ⟨rfl⟩
  rw [show IsOpen W ↔
      IsOpen ((@Quotient.mk' _ (triangulationSetoid (barycentricOrientedTriangulation M hconn))) ⁻¹'
        W) from isOpen_coinduced]
  rw [isOpen_iff_mem_nhds]
  rintro ⟨d, z⟩ hdz
  have hprod_open : IsOpen ({d} ×ˢ (equilateralQuotMk (hconn := hconn) d ⁻¹' W)) :=
    (isOpen_discrete {d}).prod (h d)
  refine Filter.mem_of_superset (hprod_open.mem_nhds ⟨rfl, hdz⟩) ?_
  rintro ⟨d', z'⟩ ⟨rfl, hz'⟩; exact hz'

private theorem isOpenEmbedding_of_dart_preimage_nhds {U : Set ℂ}
    {φ : U → EquilateralSurface M hconn} (hcont : Continuous φ) (hinj : Function.Injective φ)
    (hopen : ∀ (V : Set U), IsOpen V → ∀ (d : M.D) (z : stdTriangle) (w : U),
      equilateralQuotMk (hconn := hconn) d z = φ w → w ∈ V →
      ∃ T ∈ 𝓝 z, ∀ z' ∈ T, equilateralQuotMk (hconn := hconn) d z' ∈ φ '' V) :
    IsOpenEmbedding φ := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj fun V hV ↦ ?_
  rw [isOpen_equilateralSurface_iff hconn]; intro d; rw [isOpen_iff_mem_nhds]
  rintro z ⟨w, hwV, hweq⟩
  obtain ⟨T, hT, hTsub⟩ := hopen V hV d z w hweq.symm hwV
  exact Filter.mem_of_superset hT hTsub

private theorem exists_nhds_image_of_continuous_pullback {U : Set ℂ} (hU : IsOpen U)
    {φ : U → EquilateralSurface M hconn} {V : Set U} (hV : IsOpen V)
    {d : M.D} {z₀ : stdTriangle} {w₀ : U} (hw₀V : w₀ ∈ V)
    (g : stdTriangle → ℂ) (hg_cont : Continuous g) (hg0 : g z₀ = w₀.val)
    (hg_eq : ∀ z : stdTriangle, ∀ hgz : g z ∈ U,
      equilateralQuotMk (hconn := hconn) d z = φ ⟨g z, hgz⟩) :
    ∃ T ∈ 𝓝 z₀, ∀ z' ∈ T, equilateralQuotMk (hconn := hconn) d z' ∈ φ '' V := by
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hV
  have hw₀_mem : w₀.val ∈ W ∩ U :=
    ⟨by have : w₀ ∈ Subtype.val ⁻¹' W := hW_eq.symm ▸ hw₀V; exact this, w₀.property⟩
  refine ⟨g ⁻¹' (W ∩ U), ((hW_open.inter hU).preimage hg_cont).mem_nhds
    (by rwa [mem_preimage, hg0]), fun z' hz' ↦ ?_⟩
  have hz'V : (⟨g z', hz'.2⟩ : U) ∈ V := by rw [← hW_eq]; exact hz'.1
  exact ⟨⟨g z', hz'.2⟩, hz'V, (hg_eq z' hz'.2).symm⟩

private theorem edge_pullback_upper (d : M.D) (t : stdTriangle)
    (htu : stdToWedge (M.faceDegree (M.faceOf d)) t.val ∈ edgeDiamond M d) :
    equilateralQuotMk (hconn := hconn) d t = equilateralEdgeEmbed hconn hface d ⟨_, htu⟩ := by
  have hk := hface (M.faceOf d)
  have htim : 0 ≤ (stdToWedge (M.faceDegree (M.faceOf d)) t.val).im := by
    rw [stdToWedge_im]
    exact mul_nonneg ((mem_stdTriangle_iff t.val).mp t.property 2) (equilateralApothem_pos hk).le
  rw [equilateralEdgeEmbed_of_im_nonneg hconn hface d ⟨_, htu⟩ htim]
  congr 1; exact Subtype.ext (wedgeToStd_stdToWedge hk t.val).symm

private theorem edge_pullback_lower (d : M.D) (t : stdTriangle)
    (htu : 1 - stdToWedge (M.faceDegree (M.faceOf (M.edgeRev d))) t.val ∈ edgeDiamond M d) :
    equilateralQuotMk (hconn := hconn) (M.edgeRev d) t =
      equilateralEdgeEmbed hconn hface d ⟨_, htu⟩ := by
  have hk' := hface (M.faceOf (M.edgeRev d))
  have htim : (1 - stdToWedge (M.faceDegree (M.faceOf (M.edgeRev d))) t.val).im ≤ 0 := by
    simp only [Complex.sub_im, Complex.one_im, zero_sub, stdToWedge_im]
    linarith [mul_nonneg ((mem_stdTriangle_iff t.val).mp t.property 2)
        (equilateralApothem_pos hk').le]
  rcases eq_or_lt_of_le htim with him0 | him_neg
  · rw [equilateralEdgeEmbed_of_im_nonneg hconn hface d ⟨_, htu⟩ him0.ge,
      equilateralEdgeEmbed_of_im_zero hconn hface d ⟨_, htu⟩ him0]
    congr 1; apply Subtype.ext; dsimp only; rw [sub_sub_cancel, wedgeToStd_stdToWedge hk']
  · rw [equilateralEdgeEmbed_of_im_neg hconn hface d ⟨_, htu⟩ him_neg]
    congr 1; apply Subtype.ext; dsimp only; rw [sub_sub_cancel, wedgeToStd_stdToWedge hk']

theorem isOpenEmbedding_equilateralEdgeEmbed (d : M.D) :
    IsOpenEmbedding (equilateralEdgeEmbed hconn hface d) := by
  refine isOpenEmbedding_of_dart_preimage_nhds hconn (continuous_equilateralEdgeEmbed hconn hface d)
    (equilateralEdgeEmbed_injective hconn hface d) fun V hV d' z w heq hwV ↦ ?_
  have hk := hface (M.faceOf d); have hk' := hface (M.faceOf (M.edgeRev d))
  have hh := equilateralApothem_pos hk; have hh' := equilateralApothem_pos hk'
  by_cases him : 0 ≤ w.val.im
  · rw [equilateralEdgeEmbed_of_im_nonneg hconn hface d w him] at heq
    have hb := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf d)) w.val
    have ha_pos : 0 < stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) := by
      rw [hb.1]; linarith [(div_lt_iff₀ (mul_pos two_pos hh)).mpr (by linarith [w.property.2.1] :
        w.val.im < (1 - w.val.re) * (2 * equilateralApothem (M.faceDegree (M.faceOf d))))]
    have hb1_pos : 0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) := by
      rw [hb.2.1]; linarith [(div_lt_iff₀ (mul_pos two_pos hh)).mpr (by linarith [w.property.1] :
        w.val.im < w.val.re * (2 * equilateralApothem (M.faceDegree (M.faceOf d))))]
    have hc_lt1 : stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) < 1 := by
      linarith [stdTriBary_sum (wedgeToStd (M.faceDegree (M.faceOf d)) w.val)]
    rw [equilateralQuotMk_eq_iff] at heq
    rcases heq with ⟨_, hc1, _⟩ | ⟨_, _, hv⟩ | ⟨hc0, hc0', _, _, hcase⟩ | ⟨_, _, _, hs⟩ |
        ⟨_, _, _, hprod⟩
    · linarith
    · rcases hv with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;>
        linarith [stdTriBary_sum (wedgeToStd (M.faceDegree (M.faceOf d)) w.val)]
    · rcases hcase with ⟨hd', hz⟩ | ⟨hd', h0, h1⟩
      · cases hd'.symm; dsimp only at hz
        exact exists_nhds_image_of_continuous_pullback hconn (isOpen_edgeDiamond M d) hV hwV
          (fun t : stdTriangle ↦ stdToWedge (M.faceDegree (M.faceOf d)) t.val)
          ((continuous_stdToWedge _).comp continuous_subtypeVal)
          (by rw [hz]; exact stdToWedge_wedgeToStd hk w.val) (edge_pullback_upper hconn hface d)
      · have hd'_eq : d' = M.edgeRev d := by
          have := congrArg M.edgeRev hd'.symm; rwa [M.edgeRev_apply_apply] at this
        subst hd'_eq
        have hw_im0 : w.val.im = 0 := (div_eq_zero_iff.mp (hb.2.2 ▸ hc0')).resolve_right hh.ne'
        have hz_eq : 1 - stdToWedge (M.faceDegree (M.faceOf (M.edgeRev d))) z.val = w.val := by
          have hb_w := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w.val)
          have hzw : wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w.val) = z.val :=
            congrArg Subtype.val (stdTriangle_ext_bary
              (z := ⟨_, wedgeToStd_one_sub_mem_of_edgeDiamond_nonpos hface w.property hw_im0.le⟩)
                  (w := z)
              (by rw [hb_w.1]; simp [hw_im0, ← h1, hb.2.1])
              (by rw [hb_w.2.1]; simp [hw_im0, ← h0, hb.1])
              (by rw [hb_w.2.2]; simp [hw_im0, hc0]))
          rw [← hzw, stdToWedge_wedgeToStd hk']; ring
        exact exists_nhds_image_of_continuous_pullback hconn (isOpen_edgeDiamond M d) hV hwV
          (fun t : stdTriangle ↦ 1 - stdToWedge (M.faceDegree (M.faceOf (M.edgeRev d))) t.val)
          (continuous_const.sub ((continuous_stdToWedge _).comp continuous_subtypeVal))
          hz_eq (edge_pullback_lower hconn hface d)
    · rcases hs with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;> linarith
    · obtain ⟨hd', hz⟩ := Prod.mk.inj hprod
      cases hd'.symm
      exact exists_nhds_image_of_continuous_pullback hconn (isOpen_edgeDiamond M d) hV hwV
        (fun t : stdTriangle ↦ stdToWedge (M.faceDegree (M.faceOf d)) t.val)
        ((continuous_stdToWedge _).comp continuous_subtypeVal)
        (by rw [hz]; exact stdToWedge_wedgeToStd hk w.val) (edge_pullback_upper hconn hface d)
  · push Not at him
    rw [equilateralEdgeEmbed_of_im_neg hconn hface d w him] at heq
    have hb := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w.val)
    have ha_pos :
        0 < stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w.val)) := by
      rw [hb.1]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
      linarith [(div_lt_iff₀ (mul_pos two_pos hh')).mpr (by linarith [w.property.2.2.1] :
        -w.val.im < w.val.re * (2 * equilateralApothem (M.faceDegree (M.faceOf (M.edgeRev d)))))]
    have hb1_pos :
        0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w.val)) := by
      rw [hb.2.1]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
      linarith [(div_lt_iff₀ (mul_pos two_pos hh')).mpr (by linarith [w.property.2.2.2] :
        -w.val.im < (1 -
            w.val.re) * (2 * equilateralApothem (M.faceDegree (M.faceOf (M.edgeRev d)))))]
    have hc_pos :
        0 < stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w.val)) := by
      rw [hb.2.2]; simp only [Complex.sub_im, Complex.one_im, zero_sub]
      exact div_pos (by linarith) hh'
    have hc_lt1 :
        stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w.val)) < 1 := by
      linarith [stdTriBary_sum (wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d))) (1 - w.val))]
    rw [equilateralQuotMk_eq_iff] at heq
    rcases heq with ⟨_, hc1, _⟩ | ⟨_, hc0, _⟩ | ⟨_, hc0, _⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hprod⟩
    · linarith
    · linarith
    · linarith
    · rcases hs with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;> linarith
    · obtain ⟨hd', hz⟩ := Prod.mk.inj hprod
      cases hd'
      exact exists_nhds_image_of_continuous_pullback hconn (isOpen_edgeDiamond M d) hV hwV
        (fun t : stdTriangle ↦ 1 - stdToWedge (M.faceDegree (M.faceOf (M.edgeRev d))) t.val)
        (continuous_const.sub ((continuous_stdToWedge _).comp continuous_subtypeVal))
        (by rw [hz, stdToWedge_wedgeToStd hk']; ring) (edge_pullback_lower hconn hface d)

private theorem spoke_pullback_left (d : M.D) (t : stdTriangle)
    (htu : stdToWedge (M.faceDegree (M.faceOf d)) t.val ∈
      spokeDiamond (M.faceDegree (M.faceOf d))) :
    equilateralQuotMk (hconn := hconn) d t = equilateralSpokeEmbed hconn hface d ⟨_, htu⟩ := by
  have hk := hface (M.faceOf d); have hh := equilateralApothem_pos hk
  have hle : (stdToWedge (M.faceDegree (M.faceOf d)) t.val).im ≤
      2 * equilateralApothem (M.faceDegree (M.faceOf d)) *
        (1 - (stdToWedge (M.faceDegree (M.faceOf d)) t.val).re) := by
    rw [stdToWedge_re, stdToWedge_im]
    nlinarith [(mem_stdTriangle_iff t.val).mp t.property 0, stdTriBary_sum t.val]
  rw [equilateralSpokeEmbed_of_le hconn hface d ⟨_, htu⟩ hle]
  congr 1; exact Subtype.ext (wedgeToStd_stdToWedge hk t.val).symm

private theorem spoke_pullback_right (d : M.D) (t : stdTriangle)
    (htu : spokeRotFromNext (M.faceDegree (M.faceOf d))
      (stdToWedge (M.faceDegree (M.faceOf d)) t.val) ∈
      spokeDiamond (M.faceDegree (M.faceOf d))) :
    equilateralQuotMk (hconn := hconn) (M.facePerm d) t =
      equilateralSpokeEmbed hconn hface d ⟨_, htu⟩ := by
  have hk := hface (M.faceOf d); have hh := equilateralApothem_pos hk
  set w := spokeRotFromNext (M.faceDegree (M.faceOf d))
    (stdToWedge (M.faceDegree (M.faceOf d)) t.val)
  have hb0_le : stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d)) w) ≤ 0 := by
    have hrel := spokeRotToNext_bary1_eq_neg_bary0 hk w
    rw [show spokeRotToNext (M.faceDegree (M.faceOf d)) w =
        stdToWedge (M.faceDegree (M.faceOf d)) t.val from spokeRotToNext_fromNext _ _,
      wedgeToStd_stdToWedge hk] at hrel
    linarith [(mem_stdTriangle_iff t.val).mp t.property 1]
  have hge : 2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w.re) ≤ w.im := by
    rw [(stdTriBary_wedgeToStd _ _).1] at hb0_le
    have h1 : 1 - w.re ≤ w.im / (2 * equilateralApothem (M.faceDegree (M.faceOf d))) := by linarith
    exact (le_div_iff₀ (mul_pos two_pos hh)).mp h1 |>.trans_eq' (mul_comm _ _)
  rcases eq_or_lt_of_le hge with heq_line | hgt
  · rw [equilateralSpokeEmbed_of_le hconn hface d ⟨_, htu⟩ heq_line.ge,
      equilateralSpokeEmbed_on_line hconn hface d ⟨_, htu⟩ heq_line.symm]
    congr 1; apply Subtype.ext; dsimp only [w]
    rw [spokeRotToNext_fromNext, wedgeToStd_stdToWedge hk]
  · rw [equilateralSpokeEmbed_of_gt hconn hface d ⟨_, htu⟩ hgt]
    congr 1; apply Subtype.ext; dsimp only [w]
    rw [spokeRotToNext_fromNext, wedgeToStd_stdToWedge hk]

theorem isOpenEmbedding_equilateralSpokeEmbed (d : M.D) :
    IsOpenEmbedding (equilateralSpokeEmbed hconn hface d) := by
  refine isOpenEmbedding_of_dart_preimage_nhds hconn
    (continuous_equilateralSpokeEmbed hconn hface d)
    (equilateralSpokeEmbed_injective hconn hface d) fun V hV d' z w heq hwV ↦ ?_
  have hk := hface (M.faceOf d); have hh := equilateralApothem_pos hk
  by_cases hle : w.val.im ≤ 2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w.val.re)
  · rw [equilateralSpokeEmbed_of_le hconn hface d w hle] at heq
    have hb := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf d)) w.val
    have hc_pos : 0 < stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) := by
      rw [hb.2.2]; exact div_pos w.property.1.1 hh
    have hb1_pos : 0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) := by
      rw [hb.2.1]; linarith [(div_lt_iff₀ (mul_pos two_pos hh)).mpr (by linarith [w.property.1.2] :
        w.val.im < w.val.re * (2 * equilateralApothem (M.faceDegree (M.faceOf d))))]
    have hc_lt1 : stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) < 1 := by
      have ha0 : 0 ≤ stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) := by
        rw [hb.1]; linarith [(div_le_iff₀ (mul_pos two_pos hh)).mpr (by linarith :
          w.val.im ≤ (1 - w.val.re) * (2 * equilateralApothem (M.faceDegree (M.faceOf d))))]
      linarith [stdTriBary_sum (wedgeToStd (M.faceDegree (M.faceOf d)) w.val)]
    rw [equilateralQuotMk_eq_iff] at heq
    rcases heq with ⟨_, hc1, _⟩ | ⟨_, hc0, _⟩ | ⟨_, hc0, _⟩ | ⟨_, _, hce, hs⟩ | ⟨_, _, _, hprod⟩
    · linarith
    · linarith
    · linarith
    · rcases hs with ⟨hz0, hw0, hd'⟩ | ⟨_, hw1, _⟩ | ⟨_, hw1, _⟩ | ⟨hz1, hw0, hd'⟩
      · cases hd'.symm
        dsimp only at hz0 hw0 hce
        have hz_eq : z = ⟨wedgeToStd (M.faceDegree (M.faceOf d)) w.val,
            wedgeToStd_mem_of_spokeDiamond_left hk w.property hle⟩ :=
          stdTriangle_ext_bary (hz0.trans hw0.symm) (by
            change stdTriBary 1 z.val = stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val)
            linarith [stdTriBary_sum z.val,
              stdTriBary_sum (wedgeToStd (M.faceDegree (M.faceOf d)) w.val)]) hce.symm
        exact exists_nhds_image_of_continuous_pullback hconn (isOpen_spokeDiamond _) hV hwV
          (fun t : stdTriangle ↦ stdToWedge (M.faceDegree (M.faceOf d)) t.val)
          ((continuous_stdToWedge _).comp continuous_subtypeVal)
          (by rw [hz_eq]; exact stdToWedge_wedgeToStd hk w.val) (spoke_pullback_left hconn hface d)
      · linarith
      · linarith
      · cases hd'
        dsimp only at hz1 hw0 hce
        have hline : w.val.im =
            2 * equilateralApothem (M.faceDegree (M.faceOf d)) * (1 - w.val.re) := by
          rw [hb.1] at hw0
          linarith [(div_eq_iff (mul_pos two_pos hh).ne').mp (by linarith :
            w.val.im / (2 * equilateralApothem (M.faceDegree (M.faceOf d))) = 1 - w.val.re)]
        have hb_sp := spokeRotToNext_bary1_eq_neg_bary0 hk w.val; rw [hw0, neg_zero] at hb_sp
        have hc_eq : stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d))
            (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val)) =
            stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) := by
          have h2 := congrArg (centerHeight (M := M) (hconn := hconn))
            (equilateralSpokeEmbed_on_line hconn hface d w hline)
          simpa only [centerHeight_equilateralQuotMk] using h2.symm
        have hzt : z = ⟨wedgeToStd (M.faceDegree (M.faceOf d))
            (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val),
            wedgeToStd_spokeRotToNext_mem_of_spokeDiamond_right hk w.property hline.ge⟩ :=
          stdTriangle_ext_bary (by
            change stdTriBary 0 z.val = stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d))
              (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val))
            linarith [stdTriBary_sum z.val,
              stdTriBary_sum (wedgeToStd (M.faceDegree (M.faceOf d))
                (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val)),
              hz1, hb_sp, hce, hc_eq])
            (hz1.trans hb_sp.symm) (hce.symm.trans hc_eq.symm)
        exact exists_nhds_image_of_continuous_pullback hconn (isOpen_spokeDiamond _) hV hwV
          (fun t : stdTriangle ↦ spokeRotFromNext (M.faceDegree (M.faceOf d))
            (stdToWedge (M.faceDegree (M.faceOf d)) t.val))
          ((continuous_spokeRotFromNext _).comp
            ((continuous_stdToWedge _).comp continuous_subtypeVal))
          (by rw [hzt, stdToWedge_wedgeToStd hk, spokeRotFromNext_toNext])
          (spoke_pullback_right hconn hface d)
    · obtain ⟨hd', hz⟩ := Prod.mk.inj hprod
      cases hd'.symm
      exact exists_nhds_image_of_continuous_pullback hconn (isOpen_spokeDiamond _) hV hwV
        (fun t : stdTriangle ↦ stdToWedge (M.faceDegree (M.faceOf d)) t.val)
        ((continuous_stdToWedge _).comp continuous_subtypeVal)
        (by rw [hz]; exact stdToWedge_wedgeToStd hk w.val) (spoke_pullback_left hconn hface d)
  · push Not at hle
    rw [equilateralSpokeEmbed_of_gt hconn hface d w hle] at heq
    have hb := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf d))
      (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val)
    have ha0_neg : stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d)) w.val) < 0 := by
      rw [(stdTriBary_wedgeToStd _ _).1]
      linarith [(lt_div_iff₀ (mul_pos two_pos hh)).mpr (by linarith :
        (1 - w.val.re) * (2 * equilateralApothem (M.faceDegree (M.faceOf d))) < w.val.im)]
    have hb1_pos : 0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf d))
        (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val)) := by
      rw [spokeRotToNext_bary1_eq_neg_bary0 hk]; linarith
    have ha_pos : 0 < stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d))
        (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val)) := by
      rw [hb.1]
      linarith [(div_lt_iff₀ (mul_pos two_pos hh)).mpr (by linarith [w.property.2.2] :
        (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val).im <
          (1 - (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val).re) *
            (2 * equilateralApothem (M.faceDegree (M.faceOf d))))]
    have hc_pos : 0 < stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d))
        (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val)) := by
      rw [hb.2.2]; exact div_pos w.property.2.1 hh
    have hc_lt1 : stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d))
        (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val)) < 1 := by
      linarith [stdTriBary_sum (wedgeToStd (M.faceDegree (M.faceOf d))
        (spokeRotToNext (M.faceDegree (M.faceOf d)) w.val))]
    rw [equilateralQuotMk_eq_iff] at heq
    rcases heq with ⟨_, hc1, _⟩ | ⟨_, hc0, _⟩ | ⟨_, hc0, _⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hprod⟩
    · linarith
    · linarith
    · linarith
    · rcases hs with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;> linarith
    · obtain ⟨hd', hz⟩ := Prod.mk.inj hprod
      cases hd'
      exact exists_nhds_image_of_continuous_pullback hconn (isOpen_spokeDiamond _) hV hwV
        (fun t : stdTriangle ↦ spokeRotFromNext (M.faceDegree (M.faceOf d))
          (stdToWedge (M.faceDegree (M.faceOf d)) t.val))
        ((continuous_spokeRotFromNext _).comp
          ((continuous_stdToWedge _).comp continuous_subtypeVal))
        (by rw [hz, stdToWedge_wedgeToStd hk, spokeRotFromNext_toNext])
        (spoke_pullback_right hconn hface d)

theorem isOpenEmbedding_equilateralFaceEmbed (f : M.Face) :
    IsOpenEmbedding (equilateralFaceEmbed hconn hface f) := by
  have hk := hface f
  refine isOpenEmbedding_of_dart_preimage_nhds hconn
    (continuous_equilateralFaceEmbed hconn hface f)
    (equilateralFaceEmbed_injective hconn hface f) fun V hV d z u heq huV ↦ ?_
  have hfd : M.faceOf d = f := by
    obtain ⟨j₀, hj₀⟩ := exists_mem_faceClosedSector hk u.val
    rw [equilateralFaceEmbed_eq_quot hconn hface f j₀ u hj₀] at heq
    have hc_pos : 0 < stdTriBary 2 (wedgeToStd (M.faceDegree f)
        (faceSectorToWedge (M.faceDegree f) j₀ u.val)) := by
      rw [(stdTriBary_wedgeToStd _ _).2.2]
      exact div_pos (faceSectorToWedge_im_pos_of_ball hk j₀ u.property) (equilateralApothem_pos hk)
    rw [equilateralQuotMk_eq_iff] at heq
    rcases heq with ⟨_, _, hf⟩ | ⟨_, hc0, _⟩ | ⟨_, hc0, _⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hprod⟩
    · rwa [faceOf_faceCycleDart] at hf
    · linarith
    · linarith
    · rcases hs with ⟨_, _, hd⟩ | ⟨_, _, hd⟩ | ⟨_, _, hd⟩ | ⟨_, _, hd⟩
      · dsimp only at hd; rw [hd, faceOf_faceCycleDart]
      · dsimp only at hd; rw [hd, faceOf_faceCycleDart]
      · dsimp only at hd; have := congrArg M.faceOf hd
        rw [faceOf_faceCycleDart, M.faceOf_facePerm] at this; exact this.symm
      · dsimp only at hd; rw [hd, M.faceOf_facePerm, faceOf_faceCycleDart]
    · rw [(Prod.mk.inj hprod).1, faceOf_faceCycleDart]
  obtain ⟨j, hj_eq, -⟩ := existsUnique_faceCycleDart M d
  set j' : Fin (M.faceDegree f) := ⟨j.val, hfd ▸ j.isLt⟩
  have hj_eq' : faceCycleDart M f j' = d := by
    have : ∀ (f₁ f₂ : M.Face) (hf : f₁ = f₂) (j₁ : Fin (M.faceDegree f₁)),
        faceCycleDart M f₂ ⟨j₁.val, hf ▸ j₁.isLt⟩ = faceCycleDart M f₁ j₁ := by
      rintro f₁ _ rfl _; rfl
    exact (this (M.faceOf d) f hfd j).trans hj_eq
  have hpull : ∀ t : stdTriangle,
      ∀ ht : wedgeToFaceSector (M.faceDegree f) j' (stdToWedge (M.faceDegree f) t.val) ∈
        faceCenterBall (M.faceDegree f),
      equilateralQuotMk (hconn := hconn) d t = equilateralFaceEmbed hconn hface f ⟨_, ht⟩ :=
    fun t ht ↦ by
      have hsec : wedgeToFaceSector (M.faceDegree f) j' (stdToWedge (M.faceDegree f) t.val) ∈
          faceClosedSector (M.faceDegree f) j' := by
        have hm := (wedgeToStd_mem_stdTriangle_iff hk (stdToWedge (M.faceDegree f) t.val)).mp
          (by rw [wedgeToStd_stdToWedge hk]; exact t.property)
        rw [mem_faceClosedSector_iff, faceSectorToWedge_wedgeToFaceSector]
        exact ⟨hm.2.1, hm.2.2⟩
      rw [equilateralFaceEmbed_eq_quot hconn hface f j' ⟨_, ht⟩ hsec]
      exact congrArg₂ (equilateralQuotMk (hconn := hconn)) hj_eq'.symm
        (Subtype.ext (by dsimp only; rw [faceSectorToWedge_wedgeToFaceSector,
          wedgeToStd_stdToWedge hk]))
  have hz_ball : wedgeToFaceSector (M.faceDegree f) j' (stdToWedge (M.faceDegree f) z.val) ∈
      faceCenterBall (M.faceDegree f) := by
    obtain ⟨j₀, hj₀⟩ := exists_mem_faceClosedSector hk u.val
    rw [equilateralFaceEmbed_eq_quot hconn hface f j₀ u hj₀] at heq
    have hnorm_u : ‖u.val‖ < equilateralApothem (M.faceDegree f) / 2 :=
        mem_ball_zero_iff.mp u.property
    have hnorm_eq : ‖wedgeToFaceSector (M.faceDegree f) j' (stdToWedge (M.faceDegree f) z.val)‖ =
        ‖u.val‖ := by
      have h1 : ∀ (i : Fin (M.faceDegree f)) (w : ℂ),
          ‖wedgeToFaceSector (M.faceDegree f) i w‖ =
            ‖w - wedgeApex (M.faceDegree f)‖ := fun i w ↦ by
        rw [wedgeToFaceSector_def, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [h1]
      have hnorm_w0 : ‖faceSectorToWedge (M.faceDegree f) j₀ u.val - wedgeApex (M.faceDegree f)‖ =
          ‖u.val‖ := by rw [← h1 j₀, wedgeToFaceSector_faceSectorToWedge]
      have hc_pos : 0 < stdTriBary 2 (wedgeToStd (M.faceDegree f)
          (faceSectorToWedge (M.faceDegree f) j₀ u.val)) := by
        rw [(stdTriBary_wedgeToStd _ _).2.2]
        exact div_pos (faceSectorToWedge_im_pos_of_ball hk j₀ u.property)
            (equilateralApothem_pos hk)
      rw [equilateralQuotMk_eq_iff] at heq
      rcases heq with ⟨hc1, hc1', _⟩ | ⟨_, hc0, _⟩ | ⟨_, hc0, _⟩ | ⟨_, _, hce, hs⟩ |
          ⟨_, _, _, hprod⟩
      · have hap : ∀ t : stdTriangle, stdTriBary 2 t.val = 1 →
            stdToWedge (M.faceDegree f) t.val = wedgeApex (M.faceDegree f) := fun t ht ↦ by
          have hm := (mem_stdTriangle_iff t.val).mp t.property; have hs := stdTriBary_sum t.val
          apply Complex.ext
          · rw [stdToWedge_re, wedgeApex_re]; linarith [hm 0, hm 1]
          · rw [stdToWedge_im, wedgeApex_im, ht, one_mul]
        rw [hap z hc1, sub_self, norm_zero, ← hnorm_w0,
          ← stdToWedge_wedgeToStd hk (faceSectorToWedge _ j₀ u.val),
          hap ⟨_, wedgeToStd_faceCenterBall_mem hk u.property hj₀⟩ hc1', sub_self, norm_zero]
      · linarith
      · linarith
      · have hspoke_dist : ∀ t : stdTriangle, (stdTriBary 0 t.val = 0 ∨ stdTriBary 1 t.val = 0) →
            ‖stdToWedge (M.faceDegree f) t.val - wedgeApex (M.faceDegree f)‖ =
              (1 - stdTriBary 2 t.val) * ‖(1 : ℂ) - wedgeApex (M.faceDegree f)‖ := fun t ht ↦ by
          have hsum := stdTriBary_sum t.val
          have hc_le : stdTriBary 2 t.val ≤ 1 := by
            have hm := (mem_stdTriangle_iff t.val).mp t.property; linarith [hm 0, hm 1]
          rcases ht with h0 | h1
          · have hvec : stdToWedge (M.faceDegree f) t.val - wedgeApex (M.faceDegree f) =
                ((1 - stdTriBary 2 t.val : ℝ) : ℂ) * ((1 : ℂ) - wedgeApex (M.faceDegree f)) := by
              apply Complex.ext
              · simp only [Complex.sub_re, stdToWedge_re, wedgeApex_re, Complex.mul_re,
                  Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, zero_mul, sub_zero]
                linarith
              · simp only [Complex.sub_im, stdToWedge_im, wedgeApex_im, Complex.mul_im,
                  Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, zero_mul, add_zero]; ring
            rw [hvec, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hc_le)]
          · have hvec : stdToWedge (M.faceDegree f) t.val - wedgeApex (M.faceDegree f) =
                ((1 - stdTriBary 2 t.val : ℝ) : ℂ) * ((0 : ℂ) - wedgeApex (M.faceDegree f)) := by
              apply Complex.ext
              · simp only [Complex.sub_re, stdToWedge_re, wedgeApex_re, Complex.mul_re,
                  Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero]
                linarith
              · simp only [Complex.sub_im, stdToWedge_im, wedgeApex_im, Complex.mul_im,
                  Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero]; ring
            have hsym : ‖(0 : ℂ) - wedgeApex (M.faceDegree f)‖ =
                ‖(1 : ℂ) - wedgeApex (M.faceDegree f)‖ := by
              have hconj : (0 : ℂ) - wedgeApex (M.faceDegree f) =
                  -starRingEnd ℂ ((1 : ℂ) - wedgeApex (M.faceDegree f)) := by
                apply Complex.ext <;> simp [wedgeApex_re, wedgeApex_im]; ring
              rw [hconj, norm_neg, Complex.norm_conj]
            rw [hvec, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hc_le), hsym]
        have hz_sp : stdTriBary 0 z.val = 0 ∨ stdTriBary 1 z.val = 0 := by
          rcases hs with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl h
          · exact Or.inr h
        have hu_sp : stdTriBary 0 (wedgeToStd (M.faceDegree f)
              (faceSectorToWedge (M.faceDegree f) j₀ u.val)) = 0 ∨
            stdTriBary 1 (wedgeToStd (M.faceDegree f)
              (faceSectorToWedge (M.faceDegree f) j₀ u.val)) = 0 := by
          rcases hs with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inr h
          · exact Or.inl h
        rw [hspoke_dist z hz_sp, ← hnorm_w0,
          ← stdToWedge_wedgeToStd hk (faceSectorToWedge _ j₀ u.val),
          hspoke_dist ⟨_, wedgeToStd_faceCenterBall_mem hk u.property hj₀⟩ hu_sp, hce]
      · have hz_val := congrArg (fun p : M.D × stdTriangle ↦ p.2.val) hprod
        dsimp only at hz_val; rw [hz_val, stdToWedge_wedgeToStd hk, hnorm_w0]
    exact mem_ball_zero_iff.mpr (hnorm_eq.symm ▸ hnorm_u)
  have hu_eq : wedgeToFaceSector (M.faceDegree f) j' (stdToWedge (M.faceDegree f) z.val) = u.val :=
    congrArg Subtype.val (equilateralFaceEmbed_injective hconn hface f
      ((hpull z hz_ball).symm.trans heq))
  exact exists_nhds_image_of_continuous_pullback hconn Metric.isOpen_ball hV huV
    (fun t : stdTriangle ↦ wedgeToFaceSector (M.faceDegree f) j' (stdToWedge
        (M.faceDegree f) t.val))
    ((continuous_wedgeToFaceSector _ _).comp
      ((continuous_stdToWedge _).comp continuous_subtypeVal))
    hu_eq hpull

theorem hasDerivAt_vertBranchPower (v : M.Vertex) (β : ℝ) {z : ℂ}
    (hslit : z * Complex.exp (((-β : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane) :
    HasDerivAt (vertBranchPower M v β)
      (((equilateralVertexAngle M v / (2 * Real.pi) : ℝ) : ℂ) *
        (z * Complex.exp (((-β : ℝ) : ℂ) * Complex.I)) ^
          (((equilateralVertexAngle M v / (2 * Real.pi) - 1 : ℝ) : ℂ)) *
        Complex.exp (((-β : ℝ) : ℂ) * Complex.I)) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ w * Complex.exp (((-β : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((-β : ℝ) : ℂ) * Complex.I)) z := by
    simpa using (hasDerivAt_id z).mul_const (Complex.exp (((-β : ℝ) : ℂ) * Complex.I))
  have h2 := h1.cpow_const (c := ((equilateralVertexAngle M v / (2 * Real.pi) : ℝ) : ℂ)) hslit
  have hfun : (fun x : ℂ ↦ (x * Complex.exp (((-β : ℝ) : ℂ) * Complex.I)) ^
      ((equilateralVertexAngle M v / (2 * Real.pi) : ℝ) : ℂ)) = vertBranchPower M v β := by
    funext x; exact (vertBranchPower_def M v β x).symm
  rw [hfun] at h2
  simpa only [Complex.ofReal_sub, Complex.ofReal_one] using h2

theorem deriv_vertBranchPower_ne_zero (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    (v : M.Vertex) (β : ℝ) {z : ℂ}
    (hslit : z * Complex.exp (((-β : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane) :
    deriv (vertBranchPower M v β) z ≠ 0 := by
  rw [(hasDerivAt_vertBranchPower v β hslit).deriv]
  have hω : equilateralVertexAngle M v ≠ 0 := (equilateralVertexAngle_pos M hface v).ne'
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hω h2pi)) ?_)
    (Complex.exp_ne_zero _)
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hslit)]; exact Complex.exp_ne_zero _

private theorem image_mem_nhds_of_eventuallyEq_openEmbedding_analytic {U U' : Set ℂ}
    (hU : IsOpen U) {φ : U → EquilateralSurface M hconn}
    {e : U' → EquilateralSurface M hconn} (he : IsOpenEmbedding e)
    {ψ : ℂ → ℂ} {z₀ : U} (hψ_an : AnalyticAt ℂ ψ z₀.val) (hψ_der : deriv ψ z₀.val ≠ 0)
    (hev : ∀ᶠ z : U in 𝓝 z₀, ∃ hmem : ψ z.val ∈ U', φ z = e ⟨ψ z.val, hmem⟩)
    {V : Set U} (hV : IsOpen V) (hz₀V : z₀ ∈ V) :
    φ '' V ∈ 𝓝 (φ z₀) := by
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hV
  have hz₀_WU : z₀.val ∈ W ∩ U :=
    ⟨by have : z₀ ∈ Subtype.val ⁻¹' W := hW_eq.symm ▸ hz₀V; exact this, z₀.property⟩
  obtain ⟨S, hS_ev, hS_open, hz₀S⟩ := _root_.eventually_nhds_iff.mp hev
  obtain ⟨W', hW'_open, hW'_eq⟩ := isOpen_induced_iff.mp hS_open
  have hz₀_W' : z₀.val ∈ W' := by
    have : z₀ ∈ Subtype.val ⁻¹' W' := hW'_eq.symm ▸ hz₀S; exact this
  set Ω : Set ℂ := W ∩ U ∩ W'
  have hΩ_open : IsOpen Ω := (hW_open.inter hU).inter hW'_open
  have hz₀Ω : z₀.val ∈ Ω := ⟨hz₀_WU, hz₀_W'⟩
  have hstrict : HasStrictFDerivAt ψ _ z₀.val :=
    hψ_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hψ_der
  set Θ := hstrict.toOpenPartialHomeomorph ψ
  have hΘ_src : z₀.val ∈ Θ.source := hstrict.mem_toOpenPartialHomeomorph_source
  set Ω₁ : Set ℂ := Θ.source ∩ Ω
  have hΩ₁_open : IsOpen Ω₁ := Θ.open_source.inter hΩ_open
  have hz₀Ω₁ : z₀.val ∈ Ω₁ := ⟨hΘ_src, hz₀Ω⟩
  have himg_open : IsOpen (Θ '' Ω₁) := Θ.isOpen_image_of_subset_source hΩ₁_open inter_subset_left
  have hmem_img : ψ z₀.val ∈ Θ '' Ω₁ := ⟨z₀.val, hz₀Ω₁, rfl⟩
  set V' : Set U' := Subtype.val ⁻¹' (Θ '' Ω₁)
  have hV'_open : IsOpen V' := himg_open.preimage continuous_subtypeVal
  obtain ⟨hmem₀, hval₀⟩ := hS_ev z₀ hz₀S
  have hz₀V' : (⟨ψ z₀.val, hmem₀⟩ : U') ∈ V' := hmem_img
  refine Filter.mem_of_superset
    ((he.isOpenMap V' hV'_open).mem_nhds ⟨⟨ψ z₀.val, hmem₀⟩, hz₀V', hval₀.symm⟩) ?_
  rintro _ ⟨y, ⟨w, ⟨_, ⟨hwW, hwU⟩, hwW'⟩, hwy⟩, rfl⟩
  have hwV : (⟨w, hwU⟩ : U) ∈ V := by rw [← hW_eq]; exact hwW
  have hwS : (⟨w, hwU⟩ : U) ∈ S := by rw [← hW'_eq]; exact hwW'
  obtain ⟨hmem_w, hval_w⟩ := hS_ev ⟨w, hwU⟩ hwS
  exact ⟨⟨w, hwU⟩, hwV, hval_w.trans (congrArg e (Subtype.ext hwy))⟩

private theorem tan_equilateralBaseAngle {k : ℕ} (hk : 3 ≤ k) :
    Real.tan (equilateralBaseAngle k) = 2 * equilateralApothem k := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hang : equilateralBaseAngle k = Real.pi / 2 - Real.pi / (k : ℝ) := by
    rw [equilateralBaseAngle_def, regularPolygonInteriorAngle_def]; field_simp [hk0]
  rw [hang, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
    equilateralApothem_def]
  have hs : Real.sin (Real.pi / (k : ℝ)) ≠ 0 :=
    (sin_pi_div_pos (by exact_mod_cast (by omega : 1 < k))).ne'
  field_simp [hs]

private theorem arg_eq_arctan_div_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have h1 := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hz)
  have h2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  rw [← Complex.tan_arg z, Real.arctan_tan h1 h2]

private theorem mem_image_vertEmbed_of_wedge_zero (v : M.Vertex) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ vertConeRad M v)
    (d₁ : M.D) (w : ℂ) (hw : wedgeToStd (M.faceDegree (M.faceOf d₁)) w ∈ stdTriangle)
    (hv₁ : M.vertexOf d₁ = v)
    (hwn : ‖w‖ < min (ρ ^ (equilateralVertexAngle M v / (2 * Real.pi))) (1 / 4)) :
    equilateralQuotMk (hconn := hconn) d₁ ⟨_, hw⟩ ∈
      equilateralVertEmbed hconn hface v '' {z : vertConeBall M v | ‖z.val‖ < ρ} := by
  have hω := equilateralVertexAngle_pos M hface v
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  by_cases hw0 : w = 0
  · refine ⟨⟨0, zero_mem_vertConeBall M v⟩, by simpa using hρ_pos, ?_⟩
    rw [equilateralVertEmbed_zero, ← hv₁, vertexPoint_vertexOf]
    congr 1; apply Subtype.ext; dsimp only; rw [hw0]
    have hb := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf d₁)) 0; have hv0 := stdTriBary_v0
    exact congrArg Subtype.val (stdTriangle_ext_bary (z := ⟨wedgeToStd _ 0, hw0 ▸ hw⟩)
      (w := stdTriV0) (by simpa [hv0.1] using hb.1) (by simpa [hv0.2.1] using hb.2.1)
      (by simpa [hv0.2.2] using hb.2.2)).symm
  · obtain ⟨j, hj_eq, -⟩ := existsUnique_vertCycleDart M d₁
    set j' : Fin (M.vertexDegree v) := ⟨j.val, hv₁ ▸ j.isLt⟩
    have hj'_eq : vertCycleDart M v j' = d₁ := by
      have : ∀ (v₁ v₂ : M.Vertex) (hv : v₁ = v₂) (j₁ : Fin (M.vertexDegree v₁)),
          vertCycleDart M v₂ ⟨j₁.val, hv ▸ j₁.isLt⟩ = vertCycleDart M v₁ j₁ := by
        rintro v₁ _ rfl _; rfl
      exact (this (M.vertexOf d₁) v hv₁ j).trans hj_eq
    set k := M.faceDegree (M.faceOf d₁); have hk := hface (M.faceOf d₁)
    have hh := equilateralApothem_pos hk
    have hmem_w := (wedgeToStd_mem_stdTriangle_iff hk w).mp hw
    have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hr_lt_q : ‖w‖ < 1 / 4 := lt_of_lt_of_le hwn (min_le_right _ _)
    have hw_re_pos : 0 < w.re := by
      by_contra hle; push Not at hle
      have him0 : w.im = 0 := le_antisymm (by nlinarith [hmem_w.2.1]) hmem_w.1
      have hre0 : w.re = 0 := by nlinarith [hmem_w.2.1]
      exact hw0 (Complex.ext hre0 him0)
    have harg_nn : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr hmem_w.1
    have harg_lt : w.arg < vertSectorAngle M v j' := by
      have hhalf : w.arg ≤ regularPolygonInteriorAngle k / 2 := by
        have htan : w.im / w.re ≤ Real.tan (equilateralBaseAngle k) := by
          rw [tan_equilateralBaseAngle hk, div_le_iff₀ hw_re_pos]; linarith [hmem_w.2.1]
        rw [arg_eq_arctan_div_of_re_pos hw_re_pos, ← equilateralBaseAngle_def]
        exact (Real.arctan_mono htan).trans_eq (Real.arctan_tan
          (by linarith [equilateralBaseAngle_pos hk, Real.pi_pos])
          (equilateralBaseAngle_lt_pi_div_two hk))
      have hsec : vertSectorAngle M v j' = regularPolygonInteriorAngle k := by
        rw [vertSectorAngle_def, hj'_eq]
      rw [hsec]; linarith [regularPolygonInteriorAngle_pos hk]
    set r_c : ℝ := ‖w‖ ^ (2 * Real.pi / equilateralVertexAngle M v)
    set θ : ℝ := vertAngularOffset M v j'.val + w.arg
    set α : ℝ := 2 * Real.pi / equilateralVertexAngle M v * θ
    set zc : ℂ := (r_c : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
    have hr_c_pos : 0 < r_c := Real.rpow_pos_of_pos hr_pos _
    have hzc_norm : ‖zc‖ = r_c := by
      dsimp only [zc]
      rw [norm_mul, Complex.norm_of_nonneg hr_c_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hr_c_lt_ρ : r_c < ρ := by
      calc r_c < (ρ ^ (equilateralVertexAngle M v / (2 * Real.pi))) ^
            (2 * Real.pi / equilateralVertexAngle M v) :=
            Real.rpow_lt_rpow hr_pos.le (lt_of_lt_of_le hwn (min_le_left _ _)) (div_pos h2pi hω)
        _ = ρ := by
            rw [← Real.rpow_mul hρ_pos.le,
              show (equilateralVertexAngle M v / (2 * Real.pi)) *
                (2 * Real.pi / equilateralVertexAngle M v) = 1 by field_simp [hω.ne', h2pi.ne'],
              Real.rpow_one]
    have hzc_ball : zc ∈ vertConeBall M v := mem_ball_zero_iff.mpr (by rw [hzc_norm]; linarith)
    have hzc_ne : zc ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hzc_norm; linarith
    have hθ_nn : 0 ≤ θ :=
        add_nonneg (vertAngularOffset_nonneg hface v (Nat.le_of_lt j'.isLt)) harg_nn
    have hθ_lt : θ < equilateralVertexAngle M v := by
      have hsucc := vertAngularOffset_succ M v j'
      have hle_ω : vertAngularOffset M v (j'.val + 1) ≤ equilateralVertexAngle M v := by
        rcases eq_or_lt_of_le (by omega : j'.val + 1 ≤ M.vertexDegree v) with heq | hlt
        · rw [heq, vertAngularOffset_full]
        · have h1 := vertAngularOffset_strictMono hface v (by simp only [mem_Iic]; omega)
            (by simp only [mem_Iic, le_rfl]) hlt
          rw [vertAngularOffset_full] at h1; exact h1.le
      linarith
    have hα_nn : 0 ≤ α := mul_nonneg (div_nonneg h2pi.le hω.le) hθ_nn
    have hα_lt : α < 2 * Real.pi := by
      calc α < 2 * Real.pi / equilateralVertexAngle M v * equilateralVertexAngle M v :=
            mul_lt_mul_of_pos_left hθ_lt (div_pos h2pi hω)
        _ = 2 * Real.pi := div_mul_cancel₀ _ hω.ne'
    have hθ_unf : vertUnfoldedAngle M v zc = vertAngularOffset M v j'.val + w.arg := by
      rw [vertUnfoldedAngle_of_polar_Ico M v hzc_ne hα_nn hα_lt (by rw [hzc_norm])]
      dsimp only [α, θ]; field_simp [hω.ne', h2pi.ne']
    refine ⟨⟨zc, hzc_ball⟩, by change ‖zc‖ < ρ; rwa [hzc_norm], ?_⟩
    rw [equilateralVertEmbed_eq_of_unfoldedAngle hconn hface v ⟨zc, hzc_ball⟩ hzc_ne j' harg_nn
      harg_lt hθ_unf]
    have hr_pow : ‖zc‖ ^ (equilateralVertexAngle M v / (2 * Real.pi)) = ‖w‖ := by
      rw [hzc_norm]; dsimp only [r_c]
      rw [← Real.rpow_mul hr_pos.le,
        show (2 * Real.pi / equilateralVertexAngle M v) *
          (equilateralVertexAngle M v / (2 * Real.pi)) = 1 by field_simp [hω.ne', h2pi.ne'],
        Real.rpow_one]
    have hζ_eq : ((‖zc‖ ^ (equilateralVertexAngle M v / (2 * Real.pi)) : ℝ) : ℂ) *
        Complex.exp ((w.arg : ℂ) * Complex.I) = w := by
      rw [hr_pow]; exact Complex.norm_mul_exp_arg_mul_I w
    by_cases harg0 : w.arg = 0
    · have hw_real : w = (‖w‖ : ℂ) := by
        have := Complex.norm_mul_exp_arg_mul_I w
        rw [harg0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at this
        exact this.symm
      have heval := equilateralVertSectorEval_zero hconn hface v j'
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hzc_ne) _)
        (rpow_norm_lt_quarter_of_mem_vertConeBall hface v hzc_ball)
      have hcongr : ∀ {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ_lt : φ < vertSectorAngle M v j'), φ = 0 →
          equilateralVertSectorEval hconn hface v j'
            (Real.rpow_pos_of_pos (norm_pos_iff.mpr hzc_ne) _)
            (rpow_norm_lt_quarter_of_mem_vertConeBall hface v hzc_ball) hφ0 hφ_lt =
          equilateralVertSectorEval hconn hface v j'
            (Real.rpow_pos_of_pos (norm_pos_iff.mpr hzc_ne) _)
            (rpow_norm_lt_quarter_of_mem_vertConeBall hface v hzc_ball) le_rfl
            (vertSectorAngle_pos hface v j') := by rintro _ _ _ rfl; rfl
      rw [hcongr harg_nn harg_lt harg0, heval,
        equilateralEdgeEmbed_of_im_nonneg hconn hface _ _ (by simp)]
      exact congrArg₂ (equilateralQuotMk (hconn := hconn)) hj'_eq
        (Subtype.ext (by dsimp only; rw [hj'_eq, hr_pow, ← hw_real]))
    · have harg_pos : 0 < w.arg := lt_of_le_of_ne harg_nn (Ne.symm harg0)
      rw [equilateralVertSectorEval_pos hconn hface v j' _ _ harg_pos harg_lt]
      set sp := spokeRotFromNext (M.faceDegree (M.faceOf (vertCycleDart M v j')))
        (((‖zc‖ ^ (equilateralVertexAngle M v / (2 * Real.pi)) : ℝ) : ℂ) *
          Complex.exp ((w.arg : ℂ) * Complex.I))
      have hsp_eq : sp = spokeRotFromNext k w := by dsimp only [sp]; rw [hj'_eq, hζ_eq]
      have hfk : M.faceDegree (M.faceOf (M.facePerm⁻¹ (vertCycleDart M v j'))) = k := by
        rw [faceOf_facePerm_inv, hj'_eq]
      have hge : 2 * equilateralApothem
          (M.faceDegree (M.faceOf (M.facePerm⁻¹ (vertCycleDart M v j')))) *
          (1 - sp.re) ≤ sp.im := by
        rw [hfk, hsp_eq]
        have hb0 := spokeRotToNext_bary1_eq_neg_bary0 hk (spokeRotFromNext k w)
        rw [spokeRotToNext_fromNext] at hb0
        have hb1_nn : 0 ≤ stdTriBary 1 (wedgeToStd k w) := (mem_stdTriangle_iff _).mp hw 1
        have ha0_le : stdTriBary 0 (wedgeToStd k (spokeRotFromNext k w)) ≤ 0 := by linarith
        rw [(stdTriBary_wedgeToStd k _).1] at ha0_le
        have h1 : 1 - (spokeRotFromNext k w).re ≤
            (spokeRotFromNext k w).im / (2 * equilateralApothem k) := by linarith
        linarith [(le_div_iff₀ (mul_pos two_pos hh)).mp h1]
      have hfp : M.facePerm (M.facePerm⁻¹ (vertCycleDart M v j')) = d₁ := by
        rw [show M.facePerm (M.facePerm⁻¹ (vertCycleDart M v j')) = vertCycleDart M v j' from
          M.facePerm.apply_symm_apply _, hj'_eq]
      rcases eq_or_lt_of_le hge with hline | hgt
      · rw [equilateralSpokeEmbed_of_le hconn hface _ _ hline.ge,
          equilateralSpokeEmbed_on_line hconn hface _ _ hline.symm]
        exact congrArg₂ (equilateralQuotMk (hconn := hconn)) hfp
          (Subtype.ext (by dsimp only; rw [hfk, hj'_eq, hζ_eq, spokeRotToNext_fromNext]))
      · rw [equilateralSpokeEmbed_of_gt hconn hface _ _ hgt]
        exact congrArg₂ (equilateralQuotMk (hconn := hconn)) hfp
          (Subtype.ext (by dsimp only; rw [hfk, hj'_eq, hζ_eq, spokeRotToNext_fromNext]))

private theorem mem_image_vertEmbed_of_wedge_one (v : M.Vertex) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ vertConeRad M v)
    (d₁ : M.D) (w : ℂ) (hw : wedgeToStd (M.faceDegree (M.faceOf d₁)) w ∈ stdTriangle)
    (hv₁ : M.vertexOf (M.edgeRev d₁) = v)
    (hwn : ‖w - 1‖ < min (ρ ^ (equilateralVertexAngle M v / (2 * Real.pi))) (1 / 4)) :
    equilateralQuotMk (hconn := hconn) d₁ ⟨_, hw⟩ ∈
      equilateralVertEmbed hconn hface v '' {z : vertConeBall M v | ‖z.val‖ < ρ} := by
  have hω := equilateralVertexAngle_pos M hface v
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set d := M.facePerm d₁
  have hfd : M.faceOf d = M.faceOf d₁ := M.faceOf_facePerm d₁
  have hvd : M.vertexOf d = v := by
    have h1 : M.facePerm d₁ = M.rot⁻¹ (M.edgeRev d₁) := by
      rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]
    rw [show d = M.rot⁻¹ (M.edgeRev d₁) from h1, ← hv₁]
    simpa using (M.vertexOf_rot (M.rot⁻¹ (M.edgeRev d₁))).symm
  set k := M.faceDegree (M.faceOf d₁); have hk := hface (M.faceOf d₁)
  have hh := equilateralApothem_pos hk
  by_cases hw1 : w = 1
  · refine ⟨⟨0, zero_mem_vertConeBall M v⟩, by simpa using hρ_pos, ?_⟩
    rw [equilateralVertEmbed_zero, ← hv₁, ← equilateralQuotMk_stdTriV1]
    congr 1; apply Subtype.ext; dsimp only; rw [hw1]
    have hb := stdTriBary_wedgeToStd k 1; have hv := stdTriBary_v1
    exact congrArg Subtype.val (stdTriangle_ext_bary (z := ⟨wedgeToStd k 1, hw1 ▸ hw⟩)
      (w := stdTriV1) (by simpa [hv.1] using hb.1) (by simpa [hv.2.1] using hb.2.1)
      (by simpa [hv.2.2] using hb.2.2)).symm
  · have hmem_w := (wedgeToStd_mem_stdTriangle_iff hk w).mp hw
    by_cases him0 : w.im = 0
    · have hw_sub : wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d₁))) (1 - w) ∈ stdTriangle := by
        rw [wedgeToStd_mem_stdTriangle_iff (hface _)]
        have hre_le : w.re ≤ 1 := by nlinarith [hmem_w.2.2, hh]
        have hre_nn : 0 ≤ w.re := by nlinarith [hmem_w.2.1, hh]
        have hh' := equilateralApothem_pos (hface (M.faceOf (M.edgeRev d₁)))
        simp only [Complex.sub_im, Complex.one_im, him0, sub_zero, Complex.sub_re, Complex.one_re]
        exact ⟨le_rfl, by nlinarith, by nlinarith⟩
      have heq_e : equilateralQuotMk (hconn := hconn) d₁ ⟨_, hw⟩ =
          equilateralQuotMk (hconn := hconn) (M.edgeRev d₁) ⟨_, hw_sub⟩ := by
        have hre_lt : 0 < w.re ∧ w.re < 1 := by
          have h1 : |w.re - 1| < 1 / 4 :=
            lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - 1))
              (lt_of_lt_of_le hwn (min_le_right _ _))
          have hre_le : w.re ≤ 1 := by nlinarith [hmem_w.2.2, hh]
          have hne1 : w.re ≠ 1 := fun hr ↦ hw1 (Complex.ext hr him0)
          exact ⟨by linarith [(abs_lt.mp h1).1], lt_of_le_of_ne hre_le hne1⟩
        have hb1 := stdTriBary_wedgeToStd k w
        have hb2 := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d₁))) (1 - w)
        rw [equilateralQuotMk_eq_iff]
        refine Or.inr (Or.inr (Or.inl ⟨by rw [hb1.2.2, him0, zero_div],
          by rw [hb2.2.2]; simp [him0], by rw [hb1.1, him0, zero_div]; linarith,
          by rw [hb1.2.1, him0, zero_div]; linarith, Or.inr ⟨rfl, ?_, ?_⟩⟩))
        · rw [hb2.1, hb1.2.1]; simp [him0]
        · rw [hb2.2.1, hb1.1]; simp [him0]
      rw [heq_e]
      exact mem_image_vertEmbed_of_wedge_zero hconn hface v hρ_pos hρ_le (M.edgeRev d₁) (1 - w)
        hw_sub hv₁ (by rw [show 1 - w = -(w - 1) by ring, norm_neg]; exact hwn)
    · have him_pos : 0 < w.im := lt_of_le_of_ne hmem_w.1 (Ne.symm him0)
      set ζ := spokeRotToNext k w
      have hζ_eq : w = spokeRotFromNext k ζ := (spokeRotFromNext_toNext k w).symm
      have hζ_norm : ‖ζ‖ = ‖w - 1‖ := by
        rw [hζ_eq, spokeRotFromNext_eq_one_add hk, add_sub_cancel_left, norm_mul,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      have hζ_ne : ζ ≠ 0 := fun h0 ↦ hw1 (by
        rw [hζ_eq, spokeRotFromNext_eq_one_add hk, h0, mul_zero, add_zero])
      have hr_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ_ne
      have hr_lt_q : ‖ζ‖ < 1 / 4 := by rw [hζ_norm]; exact lt_of_lt_of_le hwn (min_le_right _ _)
      have hwm1_re_neg : (w - 1).re < 0 := by
        simp only [Complex.sub_re, Complex.one_re]; nlinarith [hmem_w.2.2]
      have hwm1_im_pos : 0 < (w - 1).im := by
        simp only [Complex.sub_im, Complex.one_im, sub_zero]; exact him_pos
      have hwm1_arg_bounds : Real.pi - equilateralBaseAngle k ≤ (w - 1).arg ∧
          (w - 1).arg < Real.pi := by
        have hlt_pi : (w - 1).arg < Real.pi := by
          rcases eq_or_lt_of_le (Complex.arg_le_pi (w - 1)) with hpi | hlt
          · exfalso; linarith [(Complex.arg_eq_pi_iff.mp hpi).2]
          · exact hlt
        refine ⟨?_, hlt_pi⟩
        have hneg_re : 0 < (-(w - 1)).re := by rw [Complex.neg_re]; linarith
        have harg_neg : (-(w - 1)).arg = (w - 1).arg - Real.pi :=
          Complex.arg_neg_eq_arg_sub_pi_of_im_pos hwm1_im_pos
        have htan : (-(w - 1)).im / (-(w - 1)).re ≥ -Real.tan (equilateralBaseAngle k) := by
          rw [tan_equilateralBaseAngle hk, ge_iff_le, le_div_iff₀ hneg_re]
          simp only [Complex.neg_im, Complex.sub_im, Complex.one_im, sub_zero, Complex.neg_re,
            Complex.sub_re, Complex.one_re]
          nlinarith [hmem_w.2.2]
        have h1 : -equilateralBaseAngle k ≤ (-(w - 1)).arg := by
          rw [arg_eq_arctan_div_of_re_pos hneg_re]
          have h2 := Real.arctan_mono htan
          rwa [Real.arctan_neg, Real.arctan_tan
            (by linarith [equilateralBaseAngle_pos hk, Real.pi_pos])
            (equilateralBaseAngle_lt_pi_div_two hk)] at h2
        linarith
      have hζ_pol : ζ = (‖ζ‖ : ℂ) *
          Complex.exp ((((w - 1).arg - 2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
        have hw1_pol := Complex.norm_mul_exp_arg_mul_I (w - 1)
        have hmul : w - 1 = Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) * ζ := by
          rw [hζ_eq, spokeRotFromNext_eq_one_add hk]; ring
        have h1 := congrArg (Complex.exp (((-(2 * Real.pi / (k : ℝ)) : ℝ) : ℂ) * Complex.I) * ·)
          (hmul.symm.trans hw1_pol.symm)
        rw [← mul_assoc, ← Complex.exp_add,
          show ((-(2 * Real.pi / (k : ℝ)) : ℝ) : ℂ) * Complex.I +
            ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
          Complex.exp_zero, one_mul, mul_left_comm, ← Complex.exp_add, ← hζ_norm] at h1
        refine h1.trans (congrArg ((‖ζ‖ : ℂ) * Complex.exp ·) ?_); push_cast; ring
      set φ : ℝ := (w - 1).arg - 2 * Real.pi / (k : ℝ)
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hθ_sum : regularPolygonInteriorAngle k + 2 * Real.pi / (k : ℝ) = Real.pi := by
        rw [regularPolygonInteriorAngle_def]; field_simp [hk0]; ring
      have hφ_pos : 0 < φ := by
        dsimp only [φ]; rw [equilateralBaseAngle_def] at hwm1_arg_bounds
        linarith [regularPolygonInteriorAngle_pos hk]
      have hφ_lt : φ < regularPolygonInteriorAngle k := by dsimp only [φ]; linarith
      obtain ⟨j, hj_eq, -⟩ := existsUnique_vertCycleDart M d
      set j' : Fin (M.vertexDegree v) := ⟨j.val, hvd ▸ j.isLt⟩
      have hj'_eq : vertCycleDart M v j' = d := by
        have : ∀ (v₁ v₂ : M.Vertex) (hv : v₁ = v₂) (j₁ : Fin (M.vertexDegree v₁)),
            vertCycleDart M v₂ ⟨j₁.val, hv ▸ j₁.isLt⟩ = vertCycleDart M v₁ j₁ := by
          rintro v₁ _ rfl _; rfl
        exact (this (M.vertexOf d) v hvd j).trans hj_eq
      have hφ_lt_sec : φ < vertSectorAngle M v j' := by
        have hsec : vertSectorAngle M v j' = regularPolygonInteriorAngle k := by
          rw [vertSectorAngle_def, hj'_eq, hfd]
        rwa [hsec]
      set r_c : ℝ := ‖ζ‖ ^ (2 * Real.pi / equilateralVertexAngle M v)
      set θ : ℝ := vertAngularOffset M v j'.val + φ
      set α : ℝ := 2 * Real.pi / equilateralVertexAngle M v * θ
      set zc : ℂ := (r_c : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
      have hr_c_pos : 0 < r_c := Real.rpow_pos_of_pos hr_pos _
      have hzc_norm : ‖zc‖ = r_c := by
        dsimp only [zc]
        rw [norm_mul, Complex.norm_of_nonneg hr_c_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hr_c_lt_ρ : r_c < ρ := by
        have hlt : ‖ζ‖ < ρ ^ (equilateralVertexAngle M v / (2 * Real.pi)) := by
          rw [hζ_norm]; exact lt_of_lt_of_le hwn (min_le_left _ _)
        calc r_c < (ρ ^ (equilateralVertexAngle M v / (2 * Real.pi))) ^
              (2 * Real.pi / equilateralVertexAngle M v) :=
              Real.rpow_lt_rpow hr_pos.le hlt (div_pos h2pi hω)
          _ = ρ := by
              rw [← Real.rpow_mul hρ_pos.le,
                show (equilateralVertexAngle M v / (2 * Real.pi)) *
                  (2 * Real.pi / equilateralVertexAngle M v) = 1 by field_simp [hω.ne', h2pi.ne'],
                Real.rpow_one]
      have hzc_ball : zc ∈ vertConeBall M v := mem_ball_zero_iff.mpr (by rw [hzc_norm]; linarith)
      have hzc_ne : zc ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hzc_norm; linarith
      have hθ_nn : 0 ≤ θ :=
        add_nonneg (vertAngularOffset_nonneg hface v (Nat.le_of_lt j'.isLt)) hφ_pos.le
      have hθ_lt : θ < equilateralVertexAngle M v := by
        have hsucc := vertAngularOffset_succ M v j'
        have hle_ω : vertAngularOffset M v (j'.val + 1) ≤ equilateralVertexAngle M v := by
          rcases eq_or_lt_of_le (by omega : j'.val + 1 ≤ M.vertexDegree v) with heq | hlt
          · rw [heq, vertAngularOffset_full]
          · have h1 := vertAngularOffset_strictMono hface v (by simp only [mem_Iic]; omega)
              (by simp only [mem_Iic, le_rfl]) hlt
            rw [vertAngularOffset_full] at h1; exact h1.le
        linarith
      have hα_nn : 0 ≤ α := mul_nonneg (div_nonneg h2pi.le hω.le) hθ_nn
      have hα_lt : α < 2 * Real.pi := by
        calc α < 2 * Real.pi / equilateralVertexAngle M v * equilateralVertexAngle M v :=
              mul_lt_mul_of_pos_left hθ_lt (div_pos h2pi hω)
          _ = 2 * Real.pi := div_mul_cancel₀ _ hω.ne'
      have hθ_unf : vertUnfoldedAngle M v zc = vertAngularOffset M v j'.val + φ := by
        rw [vertUnfoldedAngle_of_polar_Ico M v hzc_ne hα_nn hα_lt (by rw [hzc_norm])]
        dsimp only [α, θ]; field_simp [hω.ne', h2pi.ne']
      refine ⟨⟨zc, hzc_ball⟩, by change ‖zc‖ < ρ; rwa [hzc_norm], ?_⟩
      rw [equilateralVertEmbed_eq_of_unfoldedAngle hconn hface v ⟨zc, hzc_ball⟩ hzc_ne j' hφ_pos.le
        hφ_lt_sec hθ_unf, equilateralVertSectorEval_pos hconn hface v j' _ _ hφ_pos hφ_lt_sec]
      have hr_pow : ‖zc‖ ^ (equilateralVertexAngle M v / (2 * Real.pi)) = ‖ζ‖ := by
        rw [hzc_norm]; dsimp only [r_c]
        rw [← Real.rpow_mul hr_pos.le,
          show (2 * Real.pi / equilateralVertexAngle M v) *
            (equilateralVertexAngle M v / (2 * Real.pi)) = 1 by field_simp [hω.ne', h2pi.ne'],
          Real.rpow_one]
      have hfp_inv : M.facePerm⁻¹ (vertCycleDart M v j') = d₁ := by
        rw [hj'_eq]; exact M.facePerm.symm_apply_apply d₁
      have hsp_eq : spokeRotFromNext (M.faceDegree (M.faceOf (vertCycleDart M v j')))
          (((‖zc‖ ^ (equilateralVertexAngle M v / (2 * Real.pi)) : ℝ) : ℂ) *
            Complex.exp ((φ : ℂ) * Complex.I)) = w := by
        rw [hj'_eq, hfd, hr_pow, ← hζ_pol, ← hζ_eq]
      have hle_left : (spokeRotFromNext (M.faceDegree (M.faceOf (vertCycleDart M v j')))
          (((‖zc‖ ^ (equilateralVertexAngle M v / (2 * Real.pi)) : ℝ) : ℂ) *
            Complex.exp ((φ : ℂ) * Complex.I))).im ≤
          2 * equilateralApothem (M.faceDegree (M.faceOf (M.facePerm⁻¹ (vertCycleDart M v j')))) *
            (1 - (spokeRotFromNext (M.faceDegree (M.faceOf (vertCycleDart M v j')))
              (((‖zc‖ ^ (equilateralVertexAngle M v / (2 * Real.pi)) : ℝ) : ℂ) *
                Complex.exp ((φ : ℂ) * Complex.I))).re) := by
        rw [hsp_eq, hfp_inv]; exact hmem_w.2.2
      rw [equilateralSpokeEmbed_of_le hconn hface _ _ hle_left]
      exact congrArg₂ (equilateralQuotMk (hconn := hconn)) hfp_inv
        (Subtype.ext (by dsimp only; rw [hfp_inv, hsp_eq]))

private theorem image_vertBall_mem_nhds_vertexPoint (v : M.Vertex) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ vertConeRad M v) :
    equilateralVertEmbed hconn hface v ''
      {z : vertConeBall M v | ‖z.val‖ < ρ} ∈ 𝓝 (vertexPoint (hconn := hconn) v) := by
  have hω := equilateralVertexAngle_pos M hface v
  set r₀ : ℝ := min (ρ ^ (equilateralVertexAngle M v / (2 * Real.pi))) (1 / 4)
  have hr₀_pos : 0 < r₀ := lt_min (Real.rpow_pos_of_pos hρ_pos _) (by positivity)
  have hr₀_le_q : r₀ ≤ 1 / 4 := min_le_right _ _
  let U₀ : Set (EquilateralSurface M hconn) :=
    {x | ∃ (d : M.D) (z : stdTriangle), equilateralQuotMk (hconn := hconn) d z = x ∧
      ((M.vertexOf d = v ∧ ‖stdToWedge (M.faceDegree (M.faceOf d)) z.val‖ < r₀) ∨
       (M.vertexOf (M.edgeRev d) = v ∧ ‖stdToWedge (M.faceDegree (M.faceOf d)) z.val - 1‖ < r₀))}
  have hU₀_sub :
      U₀ ⊆ equilateralVertEmbed hconn hface v '' {z : vertConeBall M v | ‖z.val‖ < ρ} := by
    rintro x ⟨d, z, rfl, ⟨hv, hwn⟩ | ⟨hv, hwn⟩⟩
    · have hw : wedgeToStd (M.faceDegree (M.faceOf d))
          (stdToWedge (M.faceDegree (M.faceOf d)) z.val) ∈ stdTriangle := by
        rw [wedgeToStd_stdToWedge (hface _)]; exact z.property
      have h1 := mem_image_vertEmbed_of_wedge_zero hconn hface v hρ_pos hρ_le d _ hw hv hwn
      rwa [show (⟨_, hw⟩ : stdTriangle) =
          z from Subtype.ext (wedgeToStd_stdToWedge (hface _) z.val)]
        at h1
    · have hw : wedgeToStd (M.faceDegree (M.faceOf d))
          (stdToWedge (M.faceDegree (M.faceOf d)) z.val) ∈ stdTriangle := by
        rw [wedgeToStd_stdToWedge (hface _)]; exact z.property
      have h1 := mem_image_vertEmbed_of_wedge_one hconn hface v hρ_pos hρ_le d _ hw hv hwn
      rwa [show (⟨_, hw⟩ : stdTriangle) =
          z from Subtype.ext (wedgeToStd_stdToWedge (hface _) z.val)]
        at h1
  have hv_mem : vertexPoint (hconn := hconn) v ∈ U₀ := by
    refine ⟨vertBaseDart M v, stdTriV0, by rw [← vertexPoint_vertexOf, vertexOf_vertBaseDart],
      Or.inl ⟨vertexOf_vertBaseDart M v, ?_⟩⟩
    have hz0 : stdToWedge (M.faceDegree (M.faceOf (vertBaseDart M v))) stdTriV0.val = 0 := by
      apply Complex.ext <;>
        simp [stdToWedge_re, stdToWedge_im, stdTriBary_v0.2.1, stdTriBary_v0.2.2]
    rw [hz0, norm_zero]; exact hr₀_pos
  have hU₀_open : IsOpen U₀ := by
    rw [isOpen_equilateralSurface_iff hconn]; intro d
    have hpre_eq : equilateralQuotMk (hconn := hconn) d ⁻¹' U₀ =
        {z : stdTriangle |
          (M.vertexOf d = v ∧ ‖stdToWedge (M.faceDegree (M.faceOf d)) z.val‖ < r₀) ∨
          (M.vertexOf (M.edgeRev d) = v ∧
            ‖stdToWedge (M.faceDegree (M.faceOf d)) z.val - 1‖ < r₀)} := by
      ext z; constructor
      · rintro ⟨d', z', heq, hcond⟩
        have hlt_q : ∀ {a : M.D} {t : stdTriangle},
            ‖stdToWedge (M.faceDegree (M.faceOf a)) t.val‖ < r₀ →
            stdTriBary 1 t.val < 1 / 4 ∧ stdTriBary 2 t.val < 1 / 2 := fun {a} {t} hn ↦ by
          have hka := hface (M.faceOf a); have hha := equilateralApothem_pos hka
          have hh2 := half_lt_two_mul_equilateralApothem hka
          have hre_lt : (stdToWedge (M.faceDegree (M.faceOf a)) t.val).re < 1 / 4 :=
            lt_of_le_of_lt (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
              (lt_of_lt_of_le hn hr₀_le_q)
          have him_lt : (stdToWedge (M.faceDegree (M.faceOf a)) t.val).im < 1 / 4 :=
            lt_of_le_of_lt (le_trans (le_abs_self _) (Complex.abs_im_le_norm _))
              (lt_of_lt_of_le hn hr₀_le_q)
          rw [stdToWedge_re] at hre_lt; rw [stdToWedge_im] at him_lt
          have ht := (mem_stdTriangle_iff t.val).mp t.property
          exact ⟨by linarith [ht 2], by linarith [ht 1]⟩
        have hlt_q1 : ∀ {a : M.D} {t : stdTriangle},
            ‖stdToWedge (M.faceDegree (M.faceOf a)) t.val - 1‖ < r₀ →
            stdTriBary 0 t.val < 1 / 4 ∧ stdTriBary 2 t.val < 1 / 2 := fun {a} {t} hn ↦ by
          have hka := hface (M.faceOf a); have hha := equilateralApothem_pos hka
          have hh2 := half_lt_two_mul_equilateralApothem hka
          have hre_gt : 3 / 4 < (stdToWedge (M.faceDegree (M.faceOf a)) t.val).re := by
            have := neg_lt_of_abs_lt (lt_of_le_of_lt (Complex.abs_re_le_norm _)
              (lt_of_lt_of_le hn hr₀_le_q))
            simp only [Complex.sub_re, Complex.one_re] at this; linarith
          have him_lt : (stdToWedge (M.faceDegree (M.faceOf a)) t.val).im < 1 / 4 := by
            have := lt_of_le_of_lt (le_trans (le_abs_self _) (Complex.abs_im_le_norm _))
              (lt_of_lt_of_le hn hr₀_le_q)
            simpa only [Complex.sub_im, Complex.one_im, sub_zero] using this
          rw [stdToWedge_re] at hre_gt; rw [stdToWedge_im] at him_lt
          have ht := (mem_stdTriangle_iff t.val).mp t.property; have hs := stdTriBary_sum t.val
          exact ⟨by linarith [ht 2], by linarith [ht 0]⟩
        have hspoke_norm0 : ∀ {k : ℕ} (hk : 3 ≤ k) {t : stdTriangle},
            stdTriBary 1 t.val = 0 →
              ‖stdToWedge k t.val‖ = stdTriBary 2 t.val * equilateralCircumradius k :=
          fun {k} hk {t} hb1 ↦ by
            have h2 := (mem_stdTriangle_iff t.val).mp t.property 2
            have hvec : stdToWedge k t.val = ((stdTriBary 2 t.val : ℝ) : ℂ) * wedgeApex k := by
              apply Complex.ext
              · simp only [stdToWedge_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                  wedgeApex_re, wedgeApex_im, zero_mul, sub_zero, hb1]; ring
              · simp only [stdToWedge_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                  wedgeApex_re, wedgeApex_im, zero_mul, add_zero]
            rw [hvec, norm_mul, Complex.norm_of_nonneg h2]
            have hsq : ‖wedgeApex k‖ ^ 2 = equilateralCircumradius k ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply, wedgeApex_re, wedgeApex_im,
                ← sq, ← sq, add_comm]; exact equilateralApothem_sq_add_quarter hk
            have hnorm_ap : ‖wedgeApex k‖ = equilateralCircumradius k := by
              nlinarith [norm_nonneg (wedgeApex k), equilateralCircumradius_pos hk]
            rw [hnorm_ap]
        have hspoke_norm1 : ∀ {k : ℕ} (hk : 3 ≤ k) {t : stdTriangle},
            stdTriBary 0 t.val = 0 →
            ‖stdToWedge k t.val - 1‖ = stdTriBary 2 t.val * equilateralCircumradius k :=
          fun {k} hk {t} hb0 ↦ by
            have h2 := (mem_stdTriangle_iff t.val).mp t.property 2; have hs := stdTriBary_sum t.val
            have hvec : stdToWedge k t.val - 1 =
                ((stdTriBary 2 t.val : ℝ) : ℂ) * (wedgeApex k - 1) := by
              apply Complex.ext
              · simp only [Complex.sub_re, stdToWedge_re, Complex.one_re, Complex.mul_re,
                  Complex.ofReal_re, Complex.ofReal_im, wedgeApex_re, zero_mul, sub_zero]
                linarith
              · simp only [Complex.sub_im, stdToWedge_im, Complex.one_im, sub_zero, Complex.mul_im,
                  Complex.ofReal_re, Complex.ofReal_im, wedgeApex_im, zero_mul, add_zero]
            rw [hvec, norm_mul, Complex.norm_of_nonneg h2]
            have hsq : ‖wedgeApex k - 1‖ ^ 2 = equilateralCircumradius k ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; simp [wedgeApex_re, wedgeApex_im]
              have := equilateralApothem_sq_add_quarter hk; nlinarith
            have hnorm_ap : ‖wedgeApex k - 1‖ = equilateralCircumradius k := by
              nlinarith [norm_nonneg (wedgeApex k - 1), equilateralCircumradius_pos hk]
            rw [hnorm_ap]
        have hedge_norm0 : ∀ {k : ℕ} {t : stdTriangle},
            stdTriBary 2 t.val = 0 → ‖stdToWedge k t.val‖ = stdTriBary 1 t.val :=
                fun {k} {t} hc0 ↦ by
          have hb1 := (mem_stdTriangle_iff t.val).mp t.property 1
          have hvec : stdToWedge k t.val = ((stdTriBary 1 t.val : ℝ) : ℂ) := by
            apply Complex.ext <;> simp only [stdToWedge_re, stdToWedge_im, Complex.ofReal_re,
              Complex.ofReal_im, hc0, zero_div, add_zero, zero_mul]
          rw [hvec, Complex.norm_of_nonneg hb1]
        have hedge_norm1 : ∀ {k : ℕ} {t : stdTriangle},
            stdTriBary 2 t.val = 0 → ‖stdToWedge k t.val - 1‖ = stdTriBary 0 t.val :=
                fun {k} {t} hc0 ↦ by
          have hb0 := (mem_stdTriangle_iff t.val).mp t.property 0; have hs := stdTriBary_sum t.val
          have hvec : stdToWedge k t.val - 1 = -((stdTriBary 0 t.val : ℝ) : ℂ) := by
            apply Complex.ext
            · simp only [Complex.sub_re, stdToWedge_re, Complex.one_re, Complex.neg_re,
                Complex.ofReal_re, hc0, zero_div, add_zero]; linarith
            · simp only [Complex.sub_im, stdToWedge_im, Complex.one_im, Complex.neg_im,
                Complex.ofReal_im, hc0, zero_mul, sub_zero, neg_zero]
          rw [hvec, norm_neg, Complex.norm_of_nonneg hb0]
        rw [equilateralQuotMk_eq_iff] at heq
        rcases hcond with ⟨hv', hwn'⟩ | ⟨hv', hwn'⟩
        · have hq := hlt_q hwn'
          rcases heq with ⟨hc1, _, _⟩ | ⟨hc0', hc0, hv⟩ | ⟨hc0', hc0, _, _, hcase⟩ |
              ⟨_, _, hce, hsp⟩ | ⟨_, _, _, hprod⟩
          · linarith
          · rcases hv with ⟨ha', ha, hveq⟩ | ⟨ha', hb, hveq⟩ | ⟨hb', _, _⟩ | ⟨hb', _, _⟩
            · refine Or.inl ⟨hveq.symm.trans hv', ?_⟩
              have hb1 : stdTriBary 1 z.val = 0 := by
                have hm := (mem_stdTriangle_iff z.val).mp z.property; linarith [stdTriBary_sum
                    z.val, hm 1]
              rw [hedge_norm0 hc0, hb1]; exact hr₀_pos
            · refine Or.inr ⟨hveq.symm.trans hv', ?_⟩
              have ha0 : stdTriBary 0 z.val = 0 := by
                have hm := (mem_stdTriangle_iff z.val).mp z.property; linarith [stdTriBary_sum
                    z.val, hm 0]
              rw [hedge_norm1 hc0, ha0]; exact hr₀_pos
            · linarith
            · linarith
          · rcases hcase with ⟨rfl, rfl⟩ | ⟨hd_eq, h0_eq, _⟩
            · exact Or.inl ⟨hv', hwn'⟩
            · subst hd_eq
              refine Or.inr ⟨by rwa [M.edgeRev_apply_apply], ?_⟩
              rw [hedge_norm1 hc0, h0_eq, ← hedge_norm0 hc0']; exact hwn'
          · rcases hsp with ⟨ha', _, _⟩ | ⟨hb', hb, rfl⟩ | ⟨ha', _, _⟩ | ⟨hb', ha, hfp⟩
            · have hm := (mem_stdTriangle_iff z'.val).mp z'.property
              linarith [stdTriBary_sum z'.val, hm 0, hm 1, hm 2]
            · refine Or.inl ⟨hv', ?_⟩
              rw [hspoke_norm0 (hface _) hb, hce, ← hspoke_norm0 (hface _) hb']; exact hwn'
            · have hm := (mem_stdTriangle_iff z'.val).mp z'.property
              linarith [stdTriBary_sum z'.val, hm 0, hm 1, hm 2]
            · subst hfp
              have hvd_eq : M.vertexOf (M.edgeRev d) = M.vertexOf (M.facePerm d) := by
                rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]
                simpa using (M.vertexOf_rot (M.rot⁻¹ (M.edgeRev d)))
              refine Or.inr ⟨hvd_eq.trans hv', ?_⟩
              rw [hspoke_norm1 (hface _) ha, hce, show M.faceDegree (M.faceOf d) =
                M.faceDegree (M.faceOf (M.facePerm d)) by rw [M.faceOf_facePerm],
                ← hspoke_norm0 (hface _) hb']; exact hwn'
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hprod; exact Or.inl ⟨hv', hwn'⟩
        · have hq := hlt_q1 hwn'
          rcases heq with ⟨hc1, _, _⟩ | ⟨hc0', hc0, hv⟩ | ⟨hc0', hc0, _, _, hcase⟩ |
              ⟨_, _, hce, hsp⟩ | ⟨_, _, _, hprod⟩
          · linarith
          · rcases hv with ⟨ha', _, _⟩ | ⟨ha', _, _⟩ | ⟨hb', ha, hveq⟩ | ⟨hb', hb, hveq⟩
            · linarith
            · linarith
            · refine Or.inl ⟨hveq.symm.trans hv', ?_⟩
              have hb1 : stdTriBary 1 z.val = 0 := by
                have hm := (mem_stdTriangle_iff z.val).mp z.property; linarith [stdTriBary_sum
                    z.val, hm 1]
              rw [hedge_norm0 hc0, hb1]; exact hr₀_pos
            · refine Or.inr ⟨hveq.symm.trans hv', ?_⟩
              have ha0 : stdTriBary 0 z.val = 0 := by
                have hm := (mem_stdTriangle_iff z.val).mp z.property; linarith [stdTriBary_sum
                    z.val, hm 0]
              rw [hedge_norm1 hc0, ha0]; exact hr₀_pos
          · rcases hcase with ⟨rfl, rfl⟩ | ⟨hd_eq, _, h1_eq⟩
            · exact Or.inr ⟨hv', hwn'⟩
            · subst hd_eq
              refine Or.inl ⟨hv', ?_⟩
              rw [hedge_norm0 hc0, h1_eq, ← hedge_norm1 hc0']; exact hwn'
          · rcases hsp with ⟨ha', ha, rfl⟩ | ⟨hb', _, _⟩ | ⟨ha', hb, hfp⟩ | ⟨hb', _, _⟩
            · refine Or.inr ⟨hv', ?_⟩
              rw [hspoke_norm1 (hface _) ha, hce, ← hspoke_norm1 (hface _) ha']; exact hwn'
            · have hm := (mem_stdTriangle_iff z'.val).mp z'.property
              linarith [stdTriBary_sum z'.val, hm 0, hm 1, hm 2]
            · subst hfp
              have hvd_eq : M.vertexOf (M.facePerm d') = M.vertexOf (M.edgeRev d') := by
                rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]
                simpa using (M.vertexOf_rot (M.rot⁻¹ (M.edgeRev d'))).symm
              refine Or.inl ⟨hvd_eq.trans hv', ?_⟩
              rw [hspoke_norm0 (hface _) hb, hce, M.faceOf_facePerm,
                ← hspoke_norm1 (hface _) ha']; exact hwn'
            · have hm := (mem_stdTriangle_iff z'.val).mp z'.property
              linarith [stdTriBary_sum z'.val, hm 0, hm 1, hm 2]
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hprod; exact Or.inr ⟨hv', hwn'⟩
      · intro h; exact ⟨d, z, rfl, h⟩
    rw [hpre_eq]
    have hcont_w : Continuous (fun z : stdTriangle ↦ stdToWedge (M.faceDegree
        (M.faceOf d)) z.val) :=
      (continuous_stdToWedge _).comp continuous_subtypeVal
    have ho1 : IsOpen {z : stdTriangle | M.vertexOf d = v ∧
        ‖stdToWedge (M.faceDegree (M.faceOf d)) z.val‖ < r₀} :=
      (isOpen_const (p := M.vertexOf d = v)).inter (isOpen_lt hcont_w.norm continuous_const)
    have ho2 : IsOpen {z : stdTriangle | M.vertexOf (M.edgeRev d) = v ∧
        ‖stdToWedge (M.faceDegree (M.faceOf d)) z.val - 1‖ < r₀} :=
      (isOpen_const (p := M.vertexOf (M.edgeRev d) = v)).inter
        (isOpen_lt (hcont_w.sub continuous_const).norm continuous_const)
    exact ho1.union ho2
  exact Filter.mem_of_superset (hU₀_open.mem_nhds hv_mem) hU₀_sub

theorem isOpenEmbedding_equilateralVertEmbed (v : M.Vertex) :
    IsOpenEmbedding (equilateralVertEmbed hconn hface v) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_equilateralVertEmbed hconn hface v)
    (equilateralVertEmbed_injective hconn hface v) ?_
  intro V hV
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z₀, hz₀V, rfl⟩
  by_cases hz₀ : z₀.val = 0
  · have hz₀_eq : z₀ = ⟨0, zero_mem_vertConeBall M v⟩ := Subtype.ext hz₀
    subst hz₀_eq; rw [equilateralVertEmbed_zero]
    obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hV
    have h0W : (0 : ℂ) ∈ W := by
      have : (⟨0, zero_mem_vertConeBall M v⟩ : vertConeBall M v) ∈ Subtype.val ⁻¹' W :=
        hW_eq.symm ▸ hz₀V
      exact this
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
    set ρ : ℝ := min δ (vertConeRad M v)
    refine Filter.mem_of_superset
      (image_vertBall_mem_nhds_vertexPoint hconn hface v (lt_min hδ_pos (vertConeRad_pos M v))
        (min_le_right _ _)) ?_
    rintro _ ⟨z, hzρ, rfl⟩
    have hzW : z.val ∈ W := hδ_sub (mem_ball_zero_iff.mpr (lt_of_lt_of_le hzρ (min_le_left _ _)))
    exact ⟨z, by rw [← hW_eq]; exact hzW, rfl⟩
  · have hb := vertUnfoldedAngle_bounds hface v z₀.val
    set j := (existsUnique_vertSector hface v hb.1 hb.2).choose
    have hj := (existsUnique_vertSector hface v hb.1 hb.2).choose_spec.1
    rcases eq_or_lt_of_le hj.1 with hray | hgt
    · obtain ⟨hev, hslit⟩ := equilateralVertEmbed_eventuallyEq_edge hconn hface v z₀ hz₀ j hray.symm
      exact image_mem_nhds_of_eventuallyEq_openEmbedding_analytic hconn Metric.isOpen_ball
        (isOpenEmbedding_equilateralEdgeEmbed hconn hface (vertCycleDart M v j))
        (analyticAt_vertBranchPower M v _ hslit)
        (deriv_vertBranchPower_ne_zero hface v _ hslit) hev hV hz₀V
    · obtain ⟨hev, hslit⟩ := equilateralVertEmbed_eventuallyEq_spoke hconn hface v z₀ hz₀ j hgt hj.2
      set d := vertCycleDart M v j; set k := M.faceDegree (M.faceOf d)
      set φ₀ := vertUnfoldedAngle M v z₀.val - vertAngularOffset M v j.val
      set β := 2 * Real.pi / equilateralVertexAngle M v * vertUnfoldedAngle M v z₀.val
      let ψ : ℂ → ℂ := fun w ↦
        spokeRotFromNext k (Complex.exp ((φ₀ : ℂ) * Complex.I) * vertBranchPower M v β w)
      have hψ_eq : ψ = fun w ↦ wedgeApex k +
          (Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((φ₀ : ℂ) * Complex.I)) * vertBranchPower M v β w -
          Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) * wedgeApex k := by
        funext w; dsimp only [ψ]; rw [spokeRotFromNext_def]; ring
      have hψ_an : AnalyticAt ℂ ψ z₀.val := by
        rw [hψ_eq]
        exact (analyticAt_const.add
          (analyticAt_const.mul (analyticAt_vertBranchPower M v β hslit))).sub analyticAt_const
      have hψ_der : deriv ψ z₀.val ≠ 0 := by
        have h1 := (hasDerivAt_vertBranchPower v β hslit).const_mul
          (Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((φ₀ : ℂ) * Complex.I))
        have h2 := (h1.const_add (wedgeApex k)).sub_const
          (Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) * wedgeApex k)
        rw [hψ_eq, h2.deriv]
        refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) ?_
        rw [← (hasDerivAt_vertBranchPower v β hslit).deriv]
        exact deriv_vertBranchPower_ne_zero hface v β hslit
      exact image_mem_nhds_of_eventuallyEq_openEmbedding_analytic hconn Metric.isOpen_ball
        (isOpenEmbedding_equilateralSpokeEmbed hconn hface (M.facePerm⁻¹ d))
        hψ_an hψ_der hev hV hz₀V

end EquilateralOpenEmbeddings

end TauCeti
