module

public import PaperLib.Topology.SurfaceMappingClass.TeichmullerInvariants

import PaperLib.LowDimTopology.MappingClassGroup.BridgeCurve
import PaperLib.Topology.SurfaceMappingClass.DiskChordGeometry
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet

/-!
# Filling Systems of Simple Closed Curves and Transverse Axis Intersections

Unconditional standard-Lean-axioms proof that every nontrivial `a: Orientable g 0` (`g ≥ 2`) on a
closed orientable hyperbolic surface transversely intersects some essential simple closed curve
(`exists_simpleElt_axesIntersect_of_ne_one`).

## Main results

* `PaperLib.Fuchsian.TeichmullerSpace.exists_simpleElt_axesIntersect_of_ne_one`: filling-network
  intersection theorem at any marked hyperbolic structure `X: TeichmullerSpace hg`.

*
.

## References

* P. Buser (1992; 2010 reprint), *Geometry and Spectra of Compact Riemann Surfaces*, Progress in
  Mathematics 106, Birkhäuser Boston, Ch. 1 and Ch. 4. DOI: `10.1007/978-0-8176-4992-0`.
* B. Farb and D. Margalit (2012), *A Primer on Mapping Class Groups*, Princeton Mathematical
  Series 49, Princeton Univ. Press, Ch. 1 (Sec. 1.2). DOI: `10.1515/9781400839049`.
* Greg McShane, *Geodesic intersections and isoxial Fuchsian groups*, arXiv:1709.08958 (2017)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Fuchsian Fuchsian.TeichmullerSpace Metric MulAction Real Set Subgroup
  TauCeti.SurfaceGroup TauCeti.UpperHalfPlane UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace PaperLib

namespace Fuchsian

namespace TeichmullerSpace

section FillingNetwork

private lemma axesIntersect_psl_symm' {u v : PSL(2, ℝ)} (h : AxesIntersect u v) :
    AxesIntersect v u := by
  rw [Fuchsian.axesIntersect_def] at h ⊢; obtain ⟨hu, hv, hne, z, hz1, hz2⟩ := h
  exact ⟨hv, hu, hne.symm, z, hz2, hz1⟩

private lemma handleDual_ne_one_fill {g : ℕ} (hg : 2 ≤ g) (i : Fin g) : handleDual hg i ≠ 1 :=
  fun h1 ↦ not_commute_handleCuff_handleDual hg i (h1 ▸ Commute.one_right _)

private def axisLine {g : ℕ} (hg : 2 ≤ g) {γ : hyperbolicSurfaceGroup hg} (hγ : γ ≠ 1) :
    Set ℍ :=
  Set.range (geodesicLine (hyperbolicAxis (isHyperbolic_hyperbolicSurfaceGroup hg hγ)))

private lemma axisLine_conj {g : ℕ} (hg : 2 ≤ g) (δ : hyperbolicSurfaceGroup hg)
    {γ : hyperbolicSurfaceGroup hg} (hγ : γ ≠ 1) (hγc : δ * γ * δ⁻¹ ≠ 1) :
    axisLine hg hγc = (δ : PSL(2, ℝ)) • axisLine hg hγ :=
  Eq.trans (by congr 3) (range_geodesicLine_hyperbolicAxis_conj (δ : PSL(2, ℝ))
    (isHyperbolic_hyperbolicSurfaceGroup hg hγ))

private inductive FillingIdx (g : ℕ) : Type
  | cuff (j : Fin g) | dual (j : Fin g) | bridge (j : ℕ) (hj : j + 1 < g)

private def fillingElt {g : ℕ} (hg : 2 ≤ g) : FillingIdx g → hyperbolicSurfaceGroup hg
  | .cuff j => handleCuff hg j
  | .dual j => handleDual hg j
  | .bridge j hj => bridgeElt hg j hj

private lemma fillingElt_ne_one {g : ℕ} (hg : 2 ≤ g) :
    ∀ i : FillingIdx g, fillingElt hg i ≠ 1
  | .cuff j => handleCuff_ne_one hg j
  | .dual j => handleDual_ne_one_fill hg j
  | .bridge j hj => bridgeElt_ne_one hg j hj

private lemma isSimpleElt_fillingElt {g : ℕ} (hg : 2 ≤ g) :
    ∀ i : FillingIdx g, IsSimpleElt hg (hyperbolicSurfaceGroupMulEquiv hg (fillingElt hg i))
  | .cuff j => isSimpleElt_handleCuff hg j
  | .dual j => isSimpleElt_handleDual hg j
  | .bridge j hj => isSimpleElt_bridgeElt hg j hj

private lemma axesIntersect_cuff_dual {g : ℕ} (hg : 2 ≤ g) (j : Fin g) :
    AxesIntersect (handleCuff hg j : PSL(2, ℝ)) (handleDual hg j : PSL(2, ℝ)) := by
  simpa [axesIntersect_iff_basepoint, basepointRep_apply] using
    axesIntersect_basepoint_handleCuff_handleDual hg j

private lemma exists_partner_axesIntersect {g : ℕ} (hg : 2 ≤ g) : ∀ i : FillingIdx g,
    ∃ i' : FillingIdx g,
      AxesIntersect (fillingElt hg i' : PSL(2, ℝ)) (fillingElt hg i : PSL(2, ℝ))
  | .cuff j => ⟨.dual j, axesIntersect_psl_symm' (axesIntersect_cuff_dual hg j)⟩
  | .dual j => ⟨.cuff j, axesIntersect_cuff_dual hg j⟩
  | .bridge j hj =>
    ⟨.dual ⟨j, by omega⟩,
      axesIntersect_psl_symm' (axesIntersect_bridgeElt_handleDual_left hg j hj)⟩

private lemma subgroup_eq_top_of_cuff_dual {g : ℕ} (hg : 2 ≤ g)
    (H : Subgroup (hyperbolicSurfaceGroup hg))
    (hcuff : ∀ j : Fin g, handleCuff hg j ∈ H) (hdual : ∀ j : Fin g, handleDual hg j ∈ H) :
    H = ⊤ := by
  have : NeZero g := ⟨by omega⟩
  rw [eq_top_iff]; intro γ _
  have hmem : (γ : PSL(2, ℝ)) ∈
      Subgroup.closure (Set.range (regularSurfaceSidePairing hg).map) := by
    rw [← hyperbolicSurfaceGroup_def hg]; exact γ.property
  have hsub : Subgroup.closure (Set.range (regularSurfaceSidePairing hg).map) ≤
      H.map (hyperbolicSurfaceGroup hg).subtype := by
    rw [Subgroup.closure_le]; rintro _ ⟨k, rfl⟩
    rw [(surfaceSideGen_val hg k).symm]; refine ⟨surfaceSideGen hg k, ?_, rfl⟩
    let j : Fin g := ⟨k.val / 4, by omega⟩
    have hmod : k.val % 4 = 0 ∨ k.val % 4 = 1 ∨ k.val % 4 = 2 ∨ k.val % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · exact (show k = ⟨4 * j.val, by omega⟩ from Fin.ext (by dsimp [j]; omega)) ▸
        (handleCuff_def hg j) ▸ hcuff j
    · exact (show k = ⟨4 * j.val + 1, by omega⟩ from Fin.ext (by dsimp [j]; omega)) ▸
        (handleDual_def hg j) ▸ hdual j
    · rw [show k = commutatorPair g ⟨4 * j.val, by omega⟩ from Fin.ext (by
        simp only [commutatorPair_def, Fin.val_mk, j]; omega),
        surfaceSideGen_commutatorPair, ← handleCuff_def]
      exact H.inv_mem (hcuff j)
    · rw [show k = commutatorPair g ⟨4 * j.val + 1, by omega⟩ from Fin.ext (by
        simp only [commutatorPair_def, Fin.val_mk, j]; omega),
        surfaceSideGen_commutatorPair, ← handleDual_def]
      exact H.inv_mem (hdual j)
  obtain ⟨γ', hγ'H, hγ'eq⟩ := hsub hmem; exact (Subtype.ext hγ'eq) ▸ hγ'H

private lemma halfPlane_re_sign_of_dist_le {h : PSL(2, ℝ)} {R : ℝ} (hR : 0 ≤ R) (σ : ℝ)
    (hσ : σ ^ 2 = 1) {w : ℍ}
    (hd : dist (h • (⟨⟨σ * (Real.cosh R + 1), 1⟩, zero_lt_one⟩ : ℍ)) w ≤ R) :
    0 < σ * (h⁻¹ • w).re := by
  let s : ℝ := Real.cosh R + 1
  let p : ℍ := ⟨⟨σ * s, 1⟩, zero_lt_one⟩
  let q : ℍ := h⁻¹ • w
  have hs : 1 < s := by dsimp [s]; linarith [Real.one_le_cosh R]
  have hd' : dist p q ≤ R := by
    have hinv := dist_smul (h⁻¹ : PSL(2, ℝ)) (h • p) w
    rw [inv_smul_smul] at hinv; exact hinv ▸ hd
  by_contra hle; push Not at hle
  have hcosh_le : Real.cosh (dist p q) ≤ Real.cosh R := by
    rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg hR]; exact hd'
  have hcosh_eq := UpperHalfPlane.cosh_dist p q
  have hdist_sq : dist (p : ℂ) (q : ℂ) ^ 2 = (σ * s - q.re) ^ 2 + (1 - q.im) ^ 2 := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, p]
    ring
  have hdiv : s - 1 < ((σ * s - q.re) ^ 2 + (1 - q.im) ^ 2) / (2 * 1 * q.im) := by
    rw [lt_div_iff₀ (by have := q.im_pos; positivity)]
    nlinarith [sq_nonneg (s - q.im), sq_nonneg q.re,
      show (σ * s - q.re) ^ 2 = s ^ 2 - 2 * s * (σ * q.re) + q.re ^ 2 by nlinarith [hσ]]
  have hpim : p.im = 1 := rfl; rw [hdist_sq, hpim] at hcosh_eq; linarith

/-- **Simple-curve intersection theorem (unconditional under standard Lean axioms)**:
for every closed orientable hyperbolic surface `X : TeichmullerSpace hg` (`g ≥ 2`) and every
nontrivial homotopy class `a : Orientable g 0`, there exists a simple closed geodesic element
`b : Orientable g 0` whose hyperbolic axis transversely intersects the axis of `a`. -/
theorem exists_simpleElt_axesIntersect_of_ne_one {g : ℕ} {hg : 2 ≤ g}
    (X : TeichmullerSpace hg) {a : Orientable g 0} (ha : a ≠ 1) :
    ∃ b : Orientable g 0, IsSimpleElt hg b ∧ axesIntersect X b a := by
  have : NeZero g := ⟨by omega⟩
  let G : Set ℍ := ⋃ (γ : hyperbolicSurfaceGroup hg) (i : FillingIdx g),
    (γ : PSL(2, ℝ)) • axisLine hg (fillingElt_ne_one hg i)
  have hG_sub : ∀ δ : hyperbolicSurfaceGroup hg, (δ : PSL(2, ℝ)) • G ⊆ G := by
    rintro δ _ ⟨_, hw, rfl⟩
    obtain ⟨γ, hi⟩ := Set.mem_iUnion.mp hw; obtain ⟨i, hw'⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨δ * γ, Set.mem_iUnion.mpr ⟨i, by
      rw [Subgroup.coe_mul, mul_smul]; exact Set.smul_mem_smul_set hw'⟩⟩
  have hG_smul : ∀ δ : hyperbolicSurfaceGroup hg, (δ : PSL(2, ℝ)) • G = G := fun δ ↦
    Set.Subset.antisymm (hG_sub δ) fun z hz ↦
      ⟨((δ⁻¹ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) • z,
        hG_sub δ⁻¹ ⟨z, hz, rfl⟩, by dsimp only; rw [Subgroup.coe_inv, smul_inv_smul]⟩
  let i₀ : FillingIdx g := .cuff ⟨0, by omega⟩
  obtain ⟨z₀, hz₀_ax⟩ : (axisLine hg (fillingElt_ne_one hg i₀)).Nonempty :=
    (isConnected_range (isometry_geodesicLine _).continuous).nonempty
  have hz₀_G : z₀ ∈ G :=
    Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨i₀, by simpa using hz₀_ax⟩⟩
  let K : Set ℍ := connectedComponentIn G z₀
  have hK_conn : IsConnected K := isConnected_connectedComponentIn_iff.mpr hz₀_G
  have hK_sub_G : K ⊆ G := connectedComponentIn_subset G z₀
  have hz₀_K : z₀ ∈ K := mem_connectedComponentIn hz₀_G
  have hsub_K : ∀ {S : Set ℍ},
      S ⊆ G → IsPreconnected S → (S ∩ K).Nonempty → S ⊆ K :=
    fun hSG hSc ⟨w, hwS, hwK⟩ ↦ by
      dsimp only [K] at hwK ⊢; rw [connectedComponentIn_eq hwK]
      exact hSc.subset_connectedComponentIn hwS hSG
  have hsub_axis (i : FillingIdx g) {w : ℍ} (hw : w ∈ axisLine hg (fillingElt_ne_one hg i))
      (hwK : w ∈ K) : axisLine hg (fillingElt_ne_one hg i) ⊆ K :=
    hsub_K (fun _ hx ↦ Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨i, by simpa using hx⟩⟩)
      (isConnected_range (isometry_geodesicLine _).continuous).isPreconnected ⟨w, hw, hwK⟩
  let H : Subgroup (hyperbolicSurfaceGroup hg) :=
    { carrier := {δ | (δ : PSL(2, ℝ)) • K = K}
      one_mem' := by simp
      mul_mem' := fun h1 h2 ↦ by
        change ((_ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) • K = K
        rw [Subgroup.coe_mul, mul_smul, h2, h1]
      inv_mem' := fun h ↦ by
        change ((_ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) • K = K
        rw [Subgroup.coe_inv]; conv_lhs => rw [← h]
        rw [inv_smul_smul] }
  have hmem_H (i : FillingIdx g) (hsub : axisLine hg (fillingElt_ne_one hg i) ⊆ K) :
      fillingElt hg i ∈ H := by
    obtain ⟨w, hw⟩ := (isConnected_range (isometry_geodesicLine _).continuous).nonempty
    have hne : ((fillingElt hg i : PSL(2, ℝ)) • K ∩ K).Nonempty :=
      ⟨(fillingElt hg i : PSL(2, ℝ)) • w, Set.smul_mem_smul_set (hsub hw), hsub (by
        dsimp only [axisLine]
        rw [← smul_range_geodesicLine_hyperbolicAxis
          (isHyperbolic_hyperbolicSurfaceGroup hg (fillingElt_ne_one hg i))]
        exact Set.smul_mem_smul_set hw)⟩
    have h1 : (fillingElt hg i : PSL(2, ℝ)) • K ⊆ K := hsub_K
      (by rw [← hG_smul]; exact Set.smul_set_mono hK_sub_G)
      (hK_conn.isPreconnected.image _ (continuous_const_smul _).continuousOn) hne
    obtain ⟨_, ⟨y, hyK, rfl⟩, hy2⟩ := hne
    have h2 : ((fillingElt hg i)⁻¹ : PSL(2, ℝ)) • K ⊆ K := hsub_K
      (by rw [← Subgroup.coe_inv, ← hG_smul]; exact Set.smul_set_mono hK_sub_G)
      (hK_conn.isPreconnected.image _ (continuous_const_smul _).continuousOn)
      ⟨y, ⟨(fillingElt hg i : PSL(2, ℝ)) • y, hy2, inv_smul_smul _ _⟩, hyK⟩
    exact Set.Subset.antisymm h1 fun x hx ↦
      ⟨((fillingElt hg i)⁻¹ : PSL(2, ℝ)) • x, h2 ⟨x, hx, rfl⟩, smul_inv_smul _ _⟩
  have hhandle_K : ∀ (k : ℕ) (hk : k < g),
      axisLine hg (fillingElt_ne_one hg (.cuff ⟨k, hk⟩)) ⊆ K ∧
      axisLine hg (fillingElt_ne_one hg (.dual ⟨k, hk⟩)) ⊆ K ∧
      handleCuff hg ⟨k, hk⟩ ∈ H ∧ handleDual hg ⟨k, hk⟩ ∈ H := by
    intro k; induction k with
    | zero =>
      intro hk; have ha0 := hsub_axis (.cuff ⟨0, hk⟩) hz₀_ax hz₀_K
      obtain ⟨_, _, _, w, hwa, hwb⟩ :=
        (Fuchsian.axesIntersect_def _ _).mp (axesIntersect_cuff_dual hg ⟨0, hk⟩)
      have hb0 := hsub_axis (.dual ⟨0, hk⟩) hwb (ha0 hwa)
      exact ⟨ha0, hb0, hmem_H (.cuff ⟨0, hk⟩) ha0, hmem_H (.dual ⟨0, hk⟩) hb0⟩
    | succ k ih =>
      intro hk; obtain ⟨_, hbk, hak_H, _⟩ := ih (by omega)
      obtain ⟨_, _, _, w₁, hwe, hwb₁⟩ :=
        (Fuchsian.axesIntersect_def _ _).mp (axesIntersect_bridgeElt_handleDual_left hg k hk)
      have hek := hsub_axis (.bridge k hk) hwe (hbk hwb₁)
      have hconj_sub : ((handleCuff hg ⟨k, by omega⟩)⁻¹ : PSL(2, ℝ)) •
          axisLine hg (fillingElt_ne_one hg (.bridge k hk)) ⊆ K := by
        have hinv : (handleCuff hg ⟨k, by omega⟩)⁻¹ ∈ H := H.inv_mem hak_H
        have hinv' :
            (((handleCuff hg ⟨k, by omega⟩)⁻¹ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) •
              K = K := hinv
        rw [Subgroup.coe_inv] at hinv'; rw [← hinv']; exact Set.smul_set_mono hek
      obtain ⟨_, _, _, w₂, hwc, hwb₂⟩ :=
        (Fuchsian.axesIntersect_def _ _).mp (axesIntersect_conj_bridgeElt_handleDual_right hg k hk)
      have hwc' : w₂ ∈ ((handleCuff hg ⟨k, by omega⟩)⁻¹ : PSL(2, ℝ)) •
          axisLine hg (fillingElt_ne_one hg (.bridge k hk)) := by
        have hec_ne : (handleCuff hg ⟨k, by omega⟩)⁻¹ * fillingElt hg (.bridge k hk) *
            ((handleCuff hg ⟨k, by omega⟩)⁻¹)⁻¹ ≠ 1 :=
          fun h ↦ bridgeElt_ne_one hg k hk (by
            simpa [fillingElt, mul_assoc] using congrArg
              (fun x ↦ handleCuff hg ⟨k, by omega⟩ * x *
                (handleCuff hg ⟨k, by omega⟩)⁻¹) h)
        have hconj_eq := axisLine_conj hg (handleCuff hg ⟨k, by omega⟩)⁻¹
          (fillingElt_ne_one hg (.bridge k hk)) hec_ne
        rw [Subgroup.coe_inv] at hconj_eq; rw [← hconj_eq]
        simpa [axisLine, fillingElt, inv_inv] using hwc
      have hbk1 := hsub_axis (.dual ⟨k + 1, hk⟩) hwb₂ (hconj_sub hwc')
      obtain ⟨_, _, _, w₃, hwa₃, hwb₃⟩ :=
        (Fuchsian.axesIntersect_def _ _).mp (axesIntersect_cuff_dual hg ⟨k + 1, hk⟩)
      have hak1 := hsub_axis (.cuff ⟨k + 1, hk⟩) hwa₃ (hbk1 hwb₃)
      exact ⟨hak1, hbk1, hmem_H (.cuff ⟨k + 1, hk⟩) hak1,
        hmem_H (.dual ⟨k + 1, hk⟩) hbk1⟩
  have hH_top : H = ⊤ := subgroup_eq_top_of_cuff_dual hg H
    (fun j ↦ (hhandle_K j.val j.isLt).2.2.1) (fun j ↦ (hhandle_K j.val j.isLt).2.2.2)
  have hK_inv : ∀ γ : hyperbolicSurfaceGroup hg, (γ : PSL(2, ℝ)) • z₀ ∈ K :=
    fun γ ↦ by
    have hγH : γ ∈ H := by rw [hH_top]; trivial
    change (γ : PSL(2, ℝ)) • K = K at hγH; rw [← hγH]; exact Set.smul_mem_smul_set hz₀_K
  obtain ⟨R, hR_sub⟩ :=
    (regularSurfacePolygon hg).isCompact_carrier.isBounded.subset_closedBall z₀
  let R' : ℝ := max R 0
  have hcover_dist (w : ℍ) : ∃ γ : hyperbolicSurfaceGroup hg,
      dist w ((γ : PSL(2, ℝ)) • z₀) ≤ R' := by
    have hw : w ∈ ⋃ γ : hyperbolicSurfaceGroup hg,
        (γ : PSL(2, ℝ)) • (regularSurfacePolygon hg).toConvexPolygon.carrier := by
      rw [iUnion_smul_regularSurfacePolygon_eq_univ hg]; trivial
    obtain ⟨γ, x, hx, rfl⟩ := Set.mem_iUnion.mp hw
    rw [CompactConvexPolygon.carrier_toConvexPolygon] at hx
    exact ⟨γ, by rw [dist_smul]; exact (mem_closedBall.mp (hR_sub hx)).trans (le_max_left R 0)⟩
  let α : hyperbolicSurfaceGroup hg := (hyperbolicSurfaceGroupMulEquiv hg).symm a
  have hα : α ≠ 1 := fun h ↦
    ha (by simpa [α] using congrArg (hyperbolicSurfaceGroupMulEquiv hg) h)
  have hhα := isHyperbolic_hyperbolicSurfaceGroup hg hα
  let h : PSL(2, ℝ) := hyperbolicAxis hhα
  obtain ⟨γL, hγL⟩ :=
    hcover_dist (h • (⟨⟨(-1) * (Real.cosh R' + 1), 1⟩, zero_lt_one⟩ : ℍ))
  obtain ⟨γR, hγR⟩ :=
    hcover_dist (h • (⟨⟨1 * (Real.cosh R' + 1), 1⟩, zero_lt_one⟩ : ℍ))
  have hmeet : (K ∩ axisLine hg hα).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hK_sub : K ⊆ leftHalfPlane h ∪ rightHalfPlane h := fun z hzK ↦ by
      have hnot_ax : z ∉ Set.range (geodesicLine h) := fun hzax ↦
        Set.eq_empty_iff_forall_notMem.mp hempty z ⟨hzK, hzax⟩
      rcases (show z ∈ closure (leftHalfPlane h) ∪ closure (rightHalfPlane h) by
        rw [closure_leftHalfPlane_union_closure_rightHalfPlane]; trivial) with hL | hR
      · rw [closure_leftHalfPlane] at hL; exact Or.inl (hL.resolve_right hnot_ax)
      · rw [closure_rightHalfPlane] at hR; exact Or.inr (hR.resolve_right hnot_ax)
    obtain ⟨w, -, hwL, hwR⟩ := hK_conn.isPreconnected (leftHalfPlane h) (rightHalfPlane h)
      (isOpen_leftHalfPlane h) (isOpen_rightHalfPlane h) hK_sub
      ⟨_, hK_inv γL, by rw [mem_leftHalfPlane_iff]; linarith
        [halfPlane_re_sign_of_dist_le (le_max_right R 0) (-1) (by norm_num) hγL]⟩
      ⟨_, hK_inv γR, by rw [mem_rightHalfPlane_iff]; linarith
        [halfPlane_re_sign_of_dist_le (le_max_right R 0) 1 (by norm_num) hγR]⟩
    exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane h) hwR hwL
  obtain ⟨z, hzK, hzα⟩ := hmeet
  obtain ⟨γ, hi⟩ := Set.mem_iUnion.mp (hK_sub_G hzK)
  obtain ⟨i, hzγi⟩ := Set.mem_iUnion.mp hi
  have hsimple_conj (j : FillingIdx g) :
      IsSimpleElt hg (hyperbolicSurfaceGroupMulEquiv hg (γ * fillingElt hg j * γ⁻¹)) := by
    simpa [map_mul, map_inv] using (isSimpleElt_conj hg _ _).mpr (isSimpleElt_fillingElt hg j)
  let sc : hyperbolicSurfaceGroup hg := γ * fillingElt hg i * γ⁻¹
  have hsc_ne : sc ≠ 1 := fun h1 ↦ fillingElt_ne_one hg i (by
    simpa [sc, mul_assoc] using congrArg (fun x ↦ γ⁻¹ * x * γ) h1)
  have hsc_ax := axisLine_conj hg γ (fillingElt_ne_one hg i) hsc_ne
  by_cases hsame : axisLine hg hsc_ne = axisLine hg hα
  · obtain ⟨i', hi'⟩ := exists_partner_axesIntersect hg i
    let sc' : hyperbolicSurfaceGroup hg := γ * fillingElt hg i' * γ⁻¹
    have hsc'_ne : sc' ≠ 1 := fun h1 ↦ fillingElt_ne_one hg i' (by
      simpa [sc', mul_assoc] using congrArg (fun x ↦ γ⁻¹ * x * γ) h1)
    have hsc'_ax := axisLine_conj hg γ (fillingElt_ne_one hg i') hsc'_ne
    refine ⟨hyperbolicSurfaceGroupMulEquiv hg sc', hsimple_conj i', ?_⟩
    rw [axesIntersect_iff_basepoint, basepointRep_apply, basepointRep_apply,
      MulEquiv.symm_apply_apply]
    change AxesIntersect (sc' : PSL(2, ℝ)) (α : PSL(2, ℝ))
    rw [Fuchsian.axesIntersect_def] at hi' ⊢; obtain ⟨_, _, hne_i', w, hw', hw⟩ := hi'
    refine ⟨isHyperbolic_hyperbolicSurfaceGroup hg hsc'_ne, hhα, fun heq ↦ hne_i' (by
        have h1 : (γ : PSL(2, ℝ)) • axisLine hg (fillingElt_ne_one hg i') =
            (γ : PSL(2, ℝ)) • axisLine hg (fillingElt_ne_one hg i) := by
          rw [← hsc'_ax, ← hsc_ax, hsame]; exact heq
        simpa [axisLine, inv_smul_smul] using congrArg (((γ : PSL(2, ℝ))⁻¹) • ·) h1),
      (γ : PSL(2, ℝ)) • w, show (γ : PSL(2, ℝ)) • w ∈ axisLine hg hsc'_ne by
        rw [hsc'_ax]; exact Set.smul_mem_smul_set hw',
      show (γ : PSL(2, ℝ)) • w ∈ axisLine hg hα by
        rw [← hsame, hsc_ax]; exact Set.smul_mem_smul_set hw⟩
  · refine ⟨hyperbolicSurfaceGroupMulEquiv hg sc, hsimple_conj i, ?_⟩
    rw [axesIntersect_iff_basepoint, basepointRep_apply, basepointRep_apply,
      MulEquiv.symm_apply_apply]
    change AxesIntersect (sc : PSL(2, ℝ)) (α : PSL(2, ℝ))
    rw [Fuchsian.axesIntersect_def]
    exact ⟨isHyperbolic_hyperbolicSurfaceGroup hg hsc_ne, hhα, hsame, z,
      show z ∈ axisLine hg hsc_ne by rw [hsc_ax]; exact hzγi, hzα⟩

end FillingNetwork

end TeichmullerSpace

end Fuchsian

end PaperLib
