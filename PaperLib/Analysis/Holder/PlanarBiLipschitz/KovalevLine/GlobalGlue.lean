/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.SideGeometry
public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.ClosedSeam
public import PaperLib.Analysis.PlanarBiLipschitz.Basic

/-!
# Global gluing of the two half-plane extensions

Glue the two extensions across the parametrized curve. The closed-seam estimate controls the
global inverse.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set Filter Topology Metric Complex
open scoped NNReal

namespace PaperLib.EuclideanSpace.KovalevLine

private abbrev lowerHalfPlaneClosed : Set ℂ := {z | z.im ≤ 0}
private abbrev lowerHalfPlaneOpen : Set ℂ := {z | z.im < 0}

private noncomputable def verticalReflect : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap

private lemma verticalReflect_involutive (w : ℂ) :
    verticalReflect (verticalReflect w) = w := by simp [verticalReflect]

private lemma verticalReflect_real (t : ℝ) : verticalReflect (t : ℂ) = (t : ℂ) := by
  simp [verticalReflect]

private lemma realCast_dist (s t : ℝ) : dist (s : ℂ) (t : ℂ) = dist s t := by
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.dist_eq, Real.norm_eq_abs]

private lemma realCast_re_eq {w : ℂ} (h : w.im = 0) : (w.re : ℂ) = w := by
  apply Complex.ext
  · exact Complex.ofReal_re _
  · rw [Complex.ofReal_im, h]

private lemma verticalReflect_opNorm : ‖verticalReflect‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound verticalReflect zero_le_one
  intro v
  simp [verticalReflect]

private lemma verticalReflect_closed :
    MapsTo verticalReflect lowerHalfPlaneClosed Complex.closedUpperHalfPlane := by
  intro w hw
  rw [Complex.mem_closedUpperHalfPlane_iff]
  simpa [verticalReflect] using hw

private lemma verticalReflect_open :
    MapsTo verticalReflect lowerHalfPlaneOpen UpperHalfPlane.upperHalfPlaneSet := by
  intro w hw
  change 0 < (verticalReflect w).im
  simpa [verticalReflect] using hw

private lemma lowerClosed_isClosed : IsClosed lowerHalfPlaneClosed :=
  isClosed_le Complex.continuous_im continuous_const

private lemma lowerOpen_isOpen : IsOpen lowerHalfPlaneOpen :=
  isOpen_lt Complex.continuous_im continuous_const

private lemma halfPlaneClosed_union :
    Complex.closedUpperHalfPlane ∪ lowerHalfPlaneClosed = univ := by
  ext w
  simp only [mem_union, Complex.mem_closedUpperHalfPlane_iff, mem_univ, iff_true]
  exact le_total 0 w.im

private lemma frontier_of_side_closed {U V : Set ℂ} {ξ : ℝ → ℂ}
    (hUV : Disjoint U V) (hcover : U ∪ V = (range ξ)ᶜ)
    (hUfr : frontier U = range ξ) (hVfr : frontier V = range ξ) :
    closure U ∪ closure V = univ ∧ closure U ∩ closure V = range ξ := by
  have hUcl : closure U = U ∪ range ξ := by rw [closure_eq_self_union_frontier, hUfr]
  have hVcl : closure V = V ∪ range ξ := by rw [closure_eq_self_union_frontier, hVfr]
  constructor
  · rw [hUcl, hVcl]; ext w
    by_cases h : w ∈ range ξ
    · simp [h]
    · have hh : w ∈ U ∪ V := by rw [hcover]; exact h
      simpa only [mem_union, mem_univ, iff_true, h, or_false] using hh
  · rw [hUcl, hVcl]
    ext w
    by_cases hw : w ∈ range ξ
    · simp [hw]
    · simp only [mem_inter_iff, mem_union, hw, or_false, iff_false]
      exact fun h ↦ Set.disjoint_left.mp hUV h.1 h.2

private lemma continuous_on_two_closed {F : ℂ → ℂ} {A B : Set ℂ}
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (hFA : ContinuousOn F A) (hFB : ContinuousOn F B) :
    Continuous F := by
  have h := hFA.union_of_isClosed hFB hA hB
  rwa [hcover, continuousOn_univ] at h

/-- Pasting the two side extensions gives mutually inverse continuous maps. -/
private lemma glued_maps_properties {L : ℝ} {ξ : ℝ → ℂ} {U V : Set ℂ}
    {fS gS fT gT : ℂ → ℂ}
    (S : IsKovalevSide L ξ U fS gS) (T : IsKovalevSide L ξ V fT gT) {F G : ℂ → ℂ}
    (hclcover : closure U ∪ closure V = univ)
    (hFup : EqOn F fS Complex.closedUpperHalfPlane)
    (hFdown : EqOn F (fT ∘ verticalReflect) lowerHalfPlaneClosed)
    (hGup : EqOn G gS (closure U))
    (hGdown : EqOn G (verticalReflect ∘ gT) (closure V)) :
    Continuous F ∧ Continuous G ∧ Function.LeftInverse G F ∧ Function.RightInverse G F := by
  have hFC : Continuous F := continuous_on_two_closed
    Complex.isClosed_closedUpperHalfPlane lowerClosed_isClosed
    halfPlaneClosed_union (S.continuousF.congr hFup) ((T.continuousF.comp
      verticalReflect.continuous.continuousOn verticalReflect_closed).congr hFdown)
  have hGC : Continuous G := continuous_on_two_closed isClosed_closure isClosed_closure
    hclcover (S.continuousG.congr hGup)
      ((verticalReflect.continuous.comp_continuousOn T.continuousG).congr hGdown)
  have hGF : Function.LeftInverse G F := by
    intro w
    rcases le_total 0 w.im with hw|hw
    · have hw' := Complex.mem_closedUpperHalfPlane_iff.mpr hw
      rw [hFup hw', hGup (S.mapsFClosed hw'), S.leftInverse hw']
    · rw [hFdown hw]
      change G (fT (verticalReflect w)) = w
      rw [hGdown (T.mapsFClosed (verticalReflect_closed hw))]
      change verticalReflect (gT (fT (verticalReflect w))) = w
      rw [T.leftInverse (verticalReflect_closed hw), verticalReflect_involutive]
  have hFG : Function.RightInverse G F := by
    intro w
    have hmem : w ∈ closure U ∪ closure V := by rw [hclcover]; exact mem_univ _
    rcases hmem with hw|hw
    · rw [hGup hw, hFup (S.mapsGClosed hw), S.rightInverse hw]
    · rw [hGdown hw]
      change F (verticalReflect (gT w)) = w
      have hlow : verticalReflect (gT w) ∈ lowerHalfPlaneClosed := by
        change (verticalReflect (gT w)).im ≤ 0
        have h := Complex.mem_closedUpperHalfPlane_iff.mp (T.mapsGClosed hw)
        simpa [verticalReflect] using h
      rw [hFdown hlow]
      change fT (verticalReflect (verticalReflect (gT w))) = w
      rw [verticalReflect_involutive, T.rightInverse hw]
  exact ⟨hFC, hGC, hGF, hFG⟩

/-- The forward and inverse boundary maps have the same prescribed Lipschitz control. -/
private lemma glued_seam_bounds {L : ℝ} {ξ : ℝ → ℂ} {F G : ℂ → ℂ} {K : ℝ≥0}
    (hL : 1 ≤ L) (hξ : Metric.SymmBiLipschitzWith L ξ) (hK : (K : ℝ) = 2000 * L)
    (hFreal : ∀ t : ℝ, F (t : ℂ) = ξ t) (hGreal : ∀ t : ℝ, G (ξ t) = (t : ℂ)) :
    LipschitzOnWith K F realAxis ∧ LipschitzOnWith K G (range ξ) := by
  have hξK (a b : ℝ) : dist (ξ a) (ξ b) ≤ (K : ℝ) * dist a b := by
    rw [hK]
    exact (hξ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  have hξKi (a b : ℝ) : dist a b ≤ (K : ℝ) * dist (ξ a) (ξ b) := by
    rw [hK]
    exact (hξ.dist_le_mul_dist_image _ _).trans
      (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  have hFseam : LipschitzOnWith K F realAxis := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    have hz' : (z.re : ℂ) = z := realCast_re_eq (show z.im = 0 from hz)
    have hw' : (w.re : ℂ) = w := realCast_re_eq (show w.im = 0 from hw)
    rw [← hz', ← hw', hFreal, hFreal, realCast_dist]
    exact hξK _ _
  have hGseam : LipschitzOnWith K G (range ξ) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    rw [hGreal, hGreal, realCast_dist]
    exact hξKi _ _
  exact ⟨hFseam, hGseam⟩

/-- Differentiability and the quantitative derivative estimate away from the real axis. -/
private lemma glued_forward_deriv_bound {L : ℝ} {ξ : ℝ → ℂ} {U V : Set ℂ}
    {fS gS fT gT : ℂ → ℂ}
    (S : IsKovalevSide L ξ U fS gS) (T : IsKovalevSide L ξ V fT gT) {F : ℂ → ℂ} {K : ℝ≥0}
    (hK : (K : ℝ) = 2000 * L)
    (hFup : EqOn F fS Complex.closedUpperHalfPlane)
    (hFdown : EqOn F (fT ∘ verticalReflect) lowerHalfPlaneClosed)
    (w : ℂ) (hw : w ∉ realAxis) :
    DifferentiableAt ℝ F w ∧ ‖fderiv ℝ F w‖₊ ≤ K := by
  rcases lt_or_gt_of_ne (show w.im ≠ 0 from hw) with hw|hw
  · obtain ⟨A, hA, hAn⟩ := T.derivativeF (verticalReflect w) (verticalReflect_open hw)
    have h := hA.comp w verticalReflect.hasFDerivAt
    have he : (fT ∘ verticalReflect) =ᶠ[𝓝 w] F := by
      filter_upwards [lowerOpen_isOpen.mem_nhds hw] with v hv
      exact (hFdown hv.le).symm
    have hd := h.congr_of_eventuallyEq he.symm
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.fderiv]
    change ‖A.comp verticalReflect‖ ≤ (K : ℝ)
    rw [hK]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left verticalReflect_opNorm (norm_nonneg _)).trans
        (by simpa using hAn))
  · obtain ⟨A, hA, hAn⟩ := S.derivativeF w hw
    have he : fS =ᶠ[𝓝 w] F := by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw] with v hv
      exact (hFup (Complex.upperHalfPlaneSet_subset_closedUpperHalfPlane hv)).symm
    have hd := hA.congr_of_eventuallyEq he.symm
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.fderiv]
    exact_mod_cast hAn.trans_eq hK.symm

/-- The corresponding bound for the inverse on the complement of the boundary curve. -/
private lemma glued_inverse_deriv_bound {L : ℝ} {ξ : ℝ → ℂ} {U V : Set ℂ}
    {fS gS fT gT : ℂ → ℂ}
    (S : IsKovalevSide L ξ U fS gS) (T : IsKovalevSide L ξ V fT gT) {G : ℂ → ℂ} {K : ℝ≥0}
    (hK : (K : ℝ) = 2000 * L) (hUo : IsOpen U) (hVo : IsOpen V)
    (hcover : U ∪ V = (range ξ)ᶜ)
    (hGup : EqOn G gS (closure U))
    (hGdown : EqOn G (verticalReflect ∘ gT) (closure V))
    (w : ℂ) (hw : w ∉ range ξ) :
    DifferentiableAt ℝ G w ∧ ‖fderiv ℝ G w‖₊ ≤ K := by
  have hmem : w ∈ U ∪ V := by rw [hcover]; exact hw
  rcases hmem with hw|hw
  · obtain ⟨A, hA, hAn⟩ := S.derivativeG w hw
    have he : gS =ᶠ[𝓝 w] G := by
      filter_upwards [hUo.mem_nhds hw] with v hv
      exact (hGup (subset_closure hv)).symm
    have hd := hA.congr_of_eventuallyEq he.symm
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.fderiv]
    exact_mod_cast hAn.trans_eq hK.symm
  · obtain ⟨A, hA, hAn⟩ := T.derivativeG w hw
    have h := verticalReflect.hasFDerivAt.comp w hA
    have he : (verticalReflect ∘ gT) =ᶠ[𝓝 w] G := by
      filter_upwards [hVo.mem_nhds hw] with v hv
      exact (hGdown (subset_closure hv)).symm
    have hd := h.congr_of_eventuallyEq he.symm
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.fderiv]
    change ‖verticalReflect.comp A‖ ≤ (K : ℝ)
    rw [hK]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right verticalReflect_opNorm (norm_nonneg _)).trans
        (by simpa using hAn))

/-- Two inverse Lipschitz maps give the asserted symmetric bi-Lipschitz estimate. -/
private lemma glued_metric_conclusion {L : ℝ} {ξ : ℝ → ℂ} {F G : ℂ → ℂ} {K : ℝ≥0}
    (hKpos : 0 < 2000 * L) (hK : (K : ℝ) = 2000 * L)
    (hGF : Function.LeftInverse G F) (hFG : Function.RightInverse G F)
    (hFL : LipschitzWith K F) (hGL : LipschitzWith K G)
    (hFreal : ∀ t : ℝ, F (t : ℂ) = ξ t) :
    ∃ H : ℂ → ℂ, Function.Bijective H ∧ Metric.SymmBiLipschitzWith (2000 * L) H ∧
      ∀ t : ℝ, H (t : ℂ) = ξ t := by
  refine ⟨F, ⟨hGF.injective, hFG.surjective⟩, Metric.symmBiLipschitzWith_iff.mpr
    ⟨hKpos, ?_⟩, hFreal⟩
  intro x y
  have h1 := hFL.dist_le_mul x y
  have h2 := hGL.dist_le_mul (F x) (F y)
  rw [hK] at h1 h2
  rw [hGF, hGF] at h2
  refine ⟨?_, h1⟩
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ hKpos).mpr (by simpa [mul_comm] using h2)

/-- Assemble the two genuine side homeomorphisms and use the closed-seam
differential estimate on both global maps. The second inverse need not be
Lipschitz along segments constrained to its nonconvex Jordan domain. -/
theorem glue_kovalev_sides {L : ℝ} {ξ : ℝ → ℂ} {U V : Set ℂ}
    (hL : 1 ≤ L) (hξ : Metric.SymmBiLipschitzWith L ξ)
    (hUo : IsOpen U) (hVo : IsOpen V) (hUV : Disjoint U V)
    (hcover : U ∪ V = (range ξ)ᶜ)
    (hUfr : frontier U = range ξ) (hVfr : frontier V = range ξ)
    (S : HasKovalevSide L ξ U) (T : HasKovalevSide L ξ V) :
    ∃ F : ℂ → ℂ, Function.Bijective F ∧ Metric.SymmBiLipschitzWith (2000 * L) F ∧
      ∀ t : ℝ, F (t : ℂ) = ξ t := by
  classical
  obtain ⟨fS, gS, S⟩ := S
  obtain ⟨fT, gT, T⟩ := T
  obtain ⟨hclcover, hclinter⟩ :=
    frontier_of_side_closed hUV hcover hUfr hVfr
  let F : ℂ → ℂ := fun w ↦ if w ∈ Complex.closedUpperHalfPlane then fS w else fT (verticalReflect w)
  let G : ℂ → ℂ := fun w ↦ if w ∈ closure U then gS w else verticalReflect (gT w)
  have hFup : EqOn F fS Complex.closedUpperHalfPlane := fun w hw ↦ ite_eq_left hw
  have hFdown : EqOn F (fT ∘ verticalReflect) lowerHalfPlaneClosed := by
    intro w hw
    by_cases h : w ∈ Complex.closedUpperHalfPlane
    · have h0 : w.im = 0 := le_antisymm hw (Complex.mem_closedUpperHalfPlane_iff.mp h)
      have hw' : (w.re : ℂ) = w := realCast_re_eq h0
      rw [← hw']
      simp only [F, Function.comp_apply,
        ite_eq_left (by simp :
          (w.re : ℂ) ∈ Complex.closedUpperHalfPlane),
        verticalReflect_real, S.boundary, T.boundary]
    · exact ite_eq_right h
  have hGup : EqOn G gS (closure U) := fun w hw ↦ ite_eq_left hw
  have hGdown : EqOn G (verticalReflect ∘ gT) (closure V) := by
    intro w hw
    by_cases h : w ∈ closure U
    · have hr : w ∈ range ξ := by rw [← hclinter]; exact ⟨h, hw⟩
      obtain ⟨t, rfl⟩ := hr
      have hs : gS (ξ t) = (t : ℂ) := by
        rw [← S.boundary t, S.leftInverse (by simp)]
      have ht : gT (ξ t) = (t : ℂ) := by
        rw [← T.boundary t, T.leftInverse (by simp)]
      simp only [G, ite_eq_left h, Function.comp_apply, hs, ht, verticalReflect_real]
    · exact ite_eq_right h
  obtain ⟨hFC, hGC, hGF, hFG⟩ :=
    glued_maps_properties S T hclcover hFup hFdown hGup hGdown
  have hFreal (t : ℝ) : F (t : ℂ) = ξ t := by
    rw [hFup (by simp), S.boundary]
  have hGreal (t : ℝ) : G (ξ t) = (t : ℂ) := by rw [← hFreal, hGF]
  let K : ℝ≥0 := (2000 * L).toNNReal
  have hKpos : 0 < 2000 * L := by positivity
  have hK : (K : ℝ) = 2000 * L := Real.coe_toNNReal _ hKpos.le
  obtain ⟨hFseam, hGseam⟩ := glued_seam_bounds hL hξ hK hFreal hGreal
  have hFD := glued_forward_deriv_bound S T hK hFup hFdown
  have hGD := glued_inverse_deriv_bound S T hK hUo hVo hcover hGup hGdown
  have hFrange : IsClosed (range ξ) :=
    (hξ.antilipschitzWith.isClosedEmbedding hξ.lipschitzWith.uniformContinuous).isClosed_range
  have hRealClosed : IsClosed realAxis := isClosed_eq Complex.continuous_im continuous_const
  have hFL := lipschitzWith_of_fderiv_bound_off_closed hFC hRealClosed hFseam hFD
  have hGL := lipschitzWith_of_fderiv_bound_off_closed hGC hFrange hGseam hGD
  exact glued_metric_conclusion hKpos hK hGF hFG hFL hGL hFreal


end PaperLib.EuclideanSpace.KovalevLine
