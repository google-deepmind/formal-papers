/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM06.EdgeChart
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM06.Euler
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM06.S3Main
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialBasics
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialChord
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.ArcTools
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.ArcInPath

/-!
# Existence of a Disc Dual Drawing and Graph Minors VI, (3.6)

This file constructs a disc dual drawing `G_dual : Drawing S` satisfying
`IsDiscDualDrawing G G_dual` for every connected proper drawing `G : Drawing S` on a closed disc
space `S` (`exists_isDiscDualDrawing`), and deduces the unconditional characterization of feasible
divisions **Graph Minors VI, (3.6)** (`theorem_3_6 : Statement36`).
-/

public section

namespace PaperLib.GraphMinor.GM06

open Set Function Topology Metric unitInterval Complex PaperLib.GraphMinor.Surface
    PaperLib.GraphMinor.GM11

universe u

variable {S : Type u} [TopologicalSpace S]

theorem isClosed_of_isLine [T2Space S] {L : Set S} (h : IsLine L) : IsClosed L := by
  obtain ⟨φ⟩ := h
  exact (isCompact_iff_compactSpace.mpr φ.compactSpace).isClosed

theorem IsLineWithEnds.left_mem {L : Set S} {a b : S} (h : IsLineWithEnds L a b) :
    a ∈ L := by
  obtain ⟨f, h0, _⟩ := h
  exact h0 ▸ (f 0).property

theorem IsLineWithEnds.right_mem {L : Set S} {a b : S} (h : IsLineWithEnds L a b) :
    b ∈ L := by
  obtain ⟨f, _, h1⟩ := h
  exact h1 ▸ (f 1).property

theorem IsLineWithEnds.isLine {L : Set S} {a b : S} (h : IsLineWithEnds L a b) :
    IsLine L := by
  obtain ⟨f, _, _⟩ := h
  exact ⟨f⟩

/-! ### Section 1: Complex Disc Balls and Radial Segments Around Dual Vertices -/

/-- Closed ball of radius `δ` around `w` in complex disc coordinates `h : S → ℂ`. -/
@[expose] def discBall (h : S → ℂ) (w : S) (δ : ℝ) : Set S :=
  {x : S | dist (h x) (h w) ≤ δ}

/-- Open ball of radius `δ` around `w` in complex disc coordinates `h : S → ℂ`. -/
@[expose] def discOpenBall (h : S → ℂ) (w : S) (δ : ℝ) : Set S :=
  {x : S | dist (h x) (h w) < δ}

/-- Interior sphere of radius `δ` around `w` (excluding `bd S`) in complex disc coordinates `h`. -/
@[expose] def discSphere (h : S → ℂ) (w : S) (δ : ℝ) : Set S :=
  {x : S | dist (h x) (h w) = δ} \ bd S

theorem isClosed_discBall {h : S → ℂ} (hh : Continuous h) (w : S) (δ : ℝ) :
    IsClosed (discBall h w δ) :=
  isClosed_le (hh.dist continuous_const) continuous_const

theorem isOpen_discOpenBall {h : S → ℂ} (hh : Continuous h) (w : S) (δ : ℝ) :
    IsOpen (discOpenBall h w δ) :=
  isOpen_lt (hh.dist continuous_const) continuous_const

omit [TopologicalSpace S] in
theorem discOpenBall_subset_discBall (h : S → ℂ) (w : S) (δ : ℝ) :
    discOpenBall h w δ ⊆ discBall h w δ :=
  fun _ hx => le_of_lt (show dist _ _ < δ from hx)

theorem discSphere_subset_discBall (h : S → ℂ) (w : S) (δ : ℝ) :
    discSphere h w δ ⊆ discBall h w δ :=
  fun _ hx => le_of_eq (show dist _ _ = δ from hx.1)

omit [TopologicalSpace S] in
theorem mem_discOpenBall_self (h : S → ℂ) (w : S) {δ : ℝ} (hδ : 0 < δ) :
    w ∈ discOpenBall h w δ := by
  simp [discOpenBall, hδ]

theorem exists_discBall_subset_of_isOpen [CompactSpace S] {h : S → ℂ}
    (hh : Continuous h) (hinj : Function.Injective h) {U : Set S} (hU : IsOpen U)
    {w : S} (hw : w ∈ U) :
    ∃ δ > 0, discBall h w δ ⊆ U := by
  have hK : IsCompact (h '' Uᶜ) := (hU.isClosed_compl.isCompact).image hh
  have hw_not : h w ∉ h '' Uᶜ := by
    rintro ⟨x, hx, hxw⟩
    exact hx (hinj hxw ▸ hw)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl (h w) hw_not
  refine ⟨ε / 2, half_pos hε, fun x hx => ?_⟩
  by_contra hxU
  have hx_mem : h x ∈ ball (h w) ε :=
    mem_ball.mpr (lt_of_le_of_lt hx (half_lt_self hε))
  exact hball hx_mem ⟨x, hxU, rfl⟩

/-- Uniform radius `δ > 0` for all regions `r : G.R` so that `discBall h (w_of r) δ ⊆ r.1`. -/
theorem exists_uniform_discBall_radius (hS : IsClosedDiscSpace S) {G : Drawing S}
    (hProper : G.IsProper) {h : S → ℂ} (hh : Continuous h) (hinj : Function.Injective h)
    (w_of : G.R → S) (hw_in : ∀ r : G.R, w_of r ∈ r.val) :
    ∃ δ > 0, δ < 1 / 2 ∧ ∀ r : G.R, discBall h (w_of r) δ ⊆ r.val := by
  classical
  have : CompactSpace S := compactSpace_of_isClosedDiscSpace hS
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  have hR_fin : G.R.Finite := disc_finite_R hS G hProper
  have : Finite G.R := hR_fin.to_subtype
  have hex : ∀ r : G.R, ∃ δ > 0, discBall h (w_of r) δ ⊆ r.val :=
    fun r => exists_discBall_subset_of_isOpen hh hinj (region_isOpen r.property) (hw_in r)
  choose δ_of hδ_pos hδ_sub using hex
  have h_all : ∀ F : Finset G.R, ∃ δ > 0, δ < 1 / 2 ∧
      ∀ r ∈ F, discBall h (w_of r) δ ⊆ r.val := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨1 / 4, by norm_num, by norm_num, fun _ hr => False.elim (Finset.notMem_empty _ hr)⟩
    | insert r₀ F _ ih =>
      obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hδ₁_sub⟩ := ih
      refine ⟨min δ₁ (δ_of r₀), lt_min hδ₁_pos (hδ_pos r₀),
        lt_of_le_of_lt (min_le_left _ _) hδ₁_lt, ?_⟩
      intro r' hr'
      rcases Finset.mem_insert.mp hr' with rfl | hr'
      · exact fun x hx => hδ_sub r' (le_trans (show dist _ _ ≤ _ from hx) (min_le_right _ _))
      · exact fun x hx => hδ₁_sub r' hr' (le_trans (show dist _ _ ≤ _ from hx) (min_le_left _ _))
  let _ : Fintype G.R := Fintype.ofFinite G.R
  obtain ⟨δ, hδ_pos, hδ_lt, hδ_sub⟩ := h_all Finset.univ
  exact ⟨δ, hδ_pos, hδ_lt, fun r => hδ_sub r (Finset.mem_univ r)⟩

/-- Straight radial segment in complex disc coordinates from `w` (at `t = 0`) to `y` (at `t =
1`). -/
noncomputable def radMap (h : S → ℂ) (g : ℂ → S) (w y : S) (t : I) : S :=
  g ((1 - (t : ℝ)) • h w + (t : ℝ) • h y)

omit [TopologicalSpace S] in
theorem radMap_arg_mem_closedBall {h : S → ℂ}
    (hmem : ∀ x : S, h x ∈ closedBall (0 : ℂ) 1) (w y : S) (t : I) :
    (1 - (t : ℝ)) • h w + (t : ℝ) • h y ∈ closedBall (0 : ℂ) 1 :=
  convex_closedBall (0 : ℂ) 1 (hmem w) (hmem y)
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))

omit [TopologicalSpace S] in
theorem h_radMap {h : S → ℂ} {g : ℂ → S}
    (hmem : ∀ x : S, h x ∈ closedBall (0 : ℂ) 1)
    (hgr : ∀ z ∈ closedBall (0 : ℂ) 1, h (g z) = z) (w y : S) (t : I) :
    h (radMap h g w y t) = (1 - (t : ℝ)) • h w + (t : ℝ) • h y :=
  hgr _ (radMap_arg_mem_closedBall hmem w y t)

omit [TopologicalSpace S] in
theorem radMap_zero {h : S → ℂ} {g : ℂ → S} (hgl : ∀ x : S, g (h x) = x) (w y : S) :
    radMap h g w y 0 = w := by
  simp [radMap, hgl]

omit [TopologicalSpace S] in
theorem radMap_one {h : S → ℂ} {g : ℂ → S} (hgl : ∀ x : S, g (h x) = x) (w y : S) :
    radMap h g w y 1 = y := by
  simp [radMap, hgl]

omit [TopologicalSpace S] in
theorem dist_h_radMap {h : S → ℂ} {g : ℂ → S}
    (hmem : ∀ x : S, h x ∈ closedBall (0 : ℂ) 1)
    (hgr : ∀ z ∈ closedBall (0 : ℂ) 1, h (g z) = z) (w y : S) (t : I) :
    dist (h (radMap h g w y t)) (h w) = (t : ℝ) * dist (h y) (h w) := by
  rw [h_radMap hmem hgr, dist_eq_norm, dist_eq_norm]
  have heq : (1 - (t : ℝ)) • h w + (t : ℝ) • h y - h w = (t : ℝ) • (h y - h w) := by
    module
  rw [heq, norm_smul, Real.norm_of_nonneg t.property.1]

theorem radMap_notMem_bd {h : S → ℂ} {g : ℂ → S}
    (hmem : ∀ x : S, h x ∈ closedBall (0 : ℂ) 1)
    (hgr : ∀ z ∈ closedBall (0 : ℂ) 1, h (g z) = z)
    (hball_iff : ∀ x : S, x ∉ bd S ↔ h x ∈ ball (0 : ℂ) 1)
    (w : S) {y : S} (hy : y ∉ bd S) {t : I} (ht : (0 : I) < t) :
    radMap h g w y t ∉ bd S := by
  rw [hball_iff, h_radMap hmem hgr, mem_ball_zero_iff]
  have hw_norm : ‖h w‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmem w)
  have hy_norm : ‖h y‖ < 1 := mem_ball_zero_iff.mp ((hball_iff y).mp hy)
  have ht_pos : (0 : ℝ) < t := ht
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  calc
    ‖(1 - (t : ℝ)) • h w + (t : ℝ) • h y‖
      ≤ ‖(1 - (t : ℝ)) • h w‖ + ‖(t : ℝ) • h y‖ := norm_add_le _ _
    _ = (1 - (t : ℝ)) * ‖h w‖ + (t : ℝ) * ‖h y‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg t.property.1]
    _ < (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 := by
      nlinarith
    _ = 1 := by ring

theorem isArcMap_radMap {h : S → ℂ} {g : ℂ → S}
    (hinj : Function.Injective h)
    (hg : ContinuousOn g (closedBall (0 : ℂ) 1))
    (hmem : ∀ x : S, h x ∈ closedBall (0 : ℂ) 1)
    (hgr : ∀ z ∈ closedBall (0 : ℂ) 1, h (g z) = z)
    {w y : S} (hyw : y ≠ w) :
    IsArcMap (radMap h g w y) := by
  refine ⟨hg.comp_continuous (by fun_prop) (radMap_arg_mem_closedBall hmem w y), ?_⟩
  intro s t hst
  have h1 : h (radMap h g w y s) = h (radMap h g w y t) := congrArg h hst
  rw [h_radMap hmem hgr, h_radMap hmem hgr] at h1
  have h2 : ((s : ℝ) - (t : ℝ)) • (h y - h w) = 0 := by
    calc
      ((s : ℝ) - (t : ℝ)) • (h y - h w)
        = ((1 - (s : ℝ)) • h w + (s : ℝ) • h y) - ((1 - (t : ℝ)) • h w + (t : ℝ) • h y) := by
          module
      _ = 0 := sub_eq_zero.mpr h1
  have hne : h y - h w ≠ 0 := sub_ne_zero.mpr (hinj.ne hyw)
  have h3 : (s : ℝ) - (t : ℝ) = 0 := (smul_eq_zero.mp h2).resolve_right hne
  exact Subtype.ext (sub_eq_zero.mp h3)

theorem isLineWithEnds_range_radMap [T2Space S] {h : S → ℂ} {g : ℂ → S}
    (hinj : Function.Injective h)
    (hg : ContinuousOn g (closedBall (0 : ℂ) 1))
    (hmem : ∀ x : S, h x ∈ closedBall (0 : ℂ) 1)
    (hgl : ∀ x : S, g (h x) = x)
    (hgr : ∀ z ∈ closedBall (0 : ℂ) 1, h (g z) = z)
    {w y : S} (hyw : y ≠ w) :
    IsLineWithEnds (range (radMap h g w y)) y w := by
  have harc := isArcMap_radMap hinj hg hmem hgr hyw
  have hL := IsArcMap.isLineWithEnds harc
  rw [radMap_zero hgl, radMap_one hgl] at hL
  exact Surface.IsLineWithEnds.symm hL

theorem range_radMap_subset_discBall {h : S → ℂ} {g : ℂ → S}
    (hmem : ∀ x : S, h x ∈ closedBall (0 : ℂ) 1)
    (hgr : ∀ z ∈ closedBall (0 : ℂ) 1, h (g z) = z)
    {w y : S} {δ : ℝ} (hy : y ∈ discSphere h w δ) :
    range (radMap h g w y) ⊆ discBall h w δ := by
  rintro _ ⟨t, rfl⟩
  change dist (h (radMap h g w y t)) (h w) ≤ δ
  rw [dist_h_radMap hmem hgr, hy.1]
  have hδ : 0 ≤ δ := by rw [← hy.1]; exact dist_nonneg
  nlinarith [t.property.1, t.property.2]

theorem range_radMap_inter_discSphere {h : S → ℂ} {g : ℂ → S}
    (hmem : ∀ x : S, h x ∈ closedBall (0 : ℂ) 1)
    (hgl : ∀ x : S, g (h x) = x)
    (hgr : ∀ z ∈ closedBall (0 : ℂ) 1, h (g z) = z)
    {w y : S} {δ : ℝ} (hδ : 0 < δ) (hy : y ∈ discSphere h w δ) :
    range (radMap h g w y) ∩ discSphere h w δ = {y} := by
  ext x
  simp only [mem_inter_iff, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨⟨t, rfl⟩, hx_sph, -⟩
    change dist (h (radMap h g w y t)) (h w) = δ at hx_sph
    rw [dist_h_radMap hmem hgr, hy.1] at hx_sph
    have ht1 : (t : ℝ) = 1 := by nlinarith
    have ht : t = 1 := Subtype.ext ht1
    rw [ht, radMap_one hgl]
  · rintro rfl
    exact ⟨⟨1, radMap_one hgl w x⟩, hy⟩

omit [TopologicalSpace S] in
theorem range_radMap_inter_eq_singleton {h : S → ℂ} {g : ℂ → S}
    (hinj : Function.Injective h)
    (hmem : ∀ x : S, h x ∈ closedBall (0 : ℂ) 1)
    (hgl : ∀ x : S, g (h x) = x)
    (hgr : ∀ z ∈ closedBall (0 : ℂ) 1, h (g z) = z)
    {w y₁ y₂ : S} {δ : ℝ} (hδ : 0 < δ)
    (hy₁ : dist (h y₁) (h w) = δ) (hy₂ : dist (h y₂) (h w) = δ) (hne : y₁ ≠ y₂) :
    range (radMap h g w y₁) ∩ range (radMap h g w y₂) = {w} := by
  ext x
  simp only [mem_inter_iff, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, rfl⟩, ⟨t, hst⟩⟩
    have hd : dist (h (radMap h g w y₁ s)) (h w) = dist (h (radMap h g w y₂ t)) (h w) := by
      rw [hst]
    rw [dist_h_radMap hmem hgr, dist_h_radMap hmem hgr, hy₁, hy₂] at hd
    have hst_eq : (s : ℝ) = (t : ℝ) := mul_right_cancel₀ hδ.ne' hd
    by_cases hs0 : (s : ℝ) = 0
    · have hs : s = 0 := Subtype.ext hs0
      rw [hs, radMap_zero hgl]
    · have h1 : h (radMap h g w y₂ t) = h (radMap h g w y₁ s) := congrArg h hst
      rw [h_radMap hmem hgr, h_radMap hmem hgr, ← hst_eq] at h1
      have h2 : (s : ℝ) • (h y₂ - h y₁) = 0 := by
        calc
          (s : ℝ) • (h y₂ - h y₁)
            = ((1 - (s : ℝ)) • h w + (s : ℝ) • h y₂) - ((1 - (s : ℝ)) • h w + (s : ℝ) • h y₁) := by
              module
          _ = 0 := sub_eq_zero.mpr h1
      have h3 : h y₂ - h y₁ = 0 := (smul_eq_zero.mp h2).resolve_left hs0
      exact False.elim (hne (hinj (sub_eq_zero.mp h3).symm))
  · rintro rfl
    exact ⟨⟨0, radMap_zero hgl x y₁⟩, ⟨0, radMap_zero hgl x y₂⟩⟩

/-! ### Section 2: Stub Paths in Edge Charts and Incident Regions -/

/-- Parameterization of the half-edge stub in `ℂ` along the positive (`sgn = true`) or negative
(`sgn = false`) imaginary axis up to `± Complex.I / 2`. -/
noncomputable def zStub (sgn : Bool) (t : I) : ℂ :=
  (t : ℝ) • (if sgn then Complex.I / 2 else -Complex.I / 2)

theorem zStub_zero (sgn : Bool) : zStub sgn 0 = 0 := by
  simp [zStub]

theorem norm_zStub (sgn : Bool) (t : I) : ‖zStub sgn t‖ = (t : ℝ) / 2 := by
  simp only [zStub, norm_smul, Real.norm_of_nonneg t.property.1]
  cases sgn <;> simp <;> ring

theorem zStub_mem_closedBall_half (sgn : Bool) (t : I) :
    zStub sgn t ∈ closedBall (0 : ℂ) (1 / 2) := by
  rw [mem_closedBall_zero_iff, norm_zStub]
  linarith [t.property.2]

theorem zStub_mem_ball_one (sgn : Bool) (t : I) :
    zStub sgn t ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_zStub]
  linarith [t.property.2]

theorem zStub_mem_closedBall_one (sgn : Bool) (t : I) :
    zStub sgn t ∈ closedBall (0 : ℂ) 1 :=
  ball_subset_closedBall (zStub_mem_ball_one sgn t)

theorem zStub_re (sgn : Bool) (t : I) : (zStub sgn t).re = 0 := by
  cases sgn <;> simp [zStub]

theorem zStub_im (sgn : Bool) (t : I) :
    (zStub sgn t).im = if sgn then (t : ℝ) / 2 else -(t : ℝ) / 2 := by
  cases sgn <;> simp [zStub] <;> ring

theorem zStub_im_eq_zero_iff (sgn : Bool) (t : I) :
    (zStub sgn t).im = 0 ↔ t = 0 := by
  rw [zStub_im, Subtype.ext_iff]
  cases sgn <;> simp

theorem zStub_injective (sgn : Bool) : Function.Injective (zStub sgn) := by
  intro s t h
  have him := congrArg Complex.im h
  rw [zStub_im, zStub_im] at him
  cases sgn <;> simp only [ite_true, Bool.false_eq_true, ite_false] at him <;>
    exact Subtype.ext (by linarith)

theorem continuous_zStub (sgn : Bool) : Continuous (zStub sgn) := by
  unfold zStub
  fun_prop

theorem isArcMap_stub {φ : ℂ → S} (hφc : ContinuousOn φ (closedBall (0 : ℂ) 1))
    (hφi : InjOn φ (closedBall (0 : ℂ) 1)) (sgn : Bool) :
    IsArcMap (fun t : I => φ (zStub sgn t)) := by
  refine ⟨hφc.comp_continuous (continuous_zStub sgn) (zStub_mem_closedBall_one sgn), ?_⟩
  intro s t hst
  exact zStub_injective sgn
    (hφi (zStub_mem_closedBall_one sgn s) (zStub_mem_closedBall_one sgn t) hst)

omit [TopologicalSpace S] in
theorem stub_inter_stub_opposite {φ : ℂ → S} (hφi : InjOn φ (closedBall (0 : ℂ) 1)) :
    range (fun t : I => φ (zStub true t)) ∩ range (fun t : I => φ (zStub false t)) = {φ 0} := by
  ext x
  simp only [mem_inter_iff, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, rfl⟩, ⟨t, hst⟩⟩
    have hz := hφi (zStub_mem_closedBall_one false t) (zStub_mem_closedBall_one true s) hst
    have him := congrArg Complex.im hz
    rw [zStub_im, zStub_im] at him
    simp only [Bool.false_eq_true, ↓reduceIte] at him
    have hs0 : (s : ℝ) = 0 := by linarith [s.property.1, t.property.1]
    have hs : s = 0 := Subtype.ext hs0
    rw [hs, zStub_zero]
  · rintro rfl
    exact ⟨⟨0, by simp [zStub_zero]⟩, ⟨0, by simp [zStub_zero]⟩⟩

/-! ### Section 3: Non-Separation by Families of Arcs Attached to `G.U` -/

theorem connectedComponentIn_sdiff_biUnion_arcs (hS : IsClosedDiscSpace S) {G : Drawing S}
    {α : Type*} (F : Finset α)
    (J : α → Set S) (v : α → S)
    (hJ_line : ∀ a ∈ F, IsLine (J a))
    (hJ_U : ∀ a ∈ F, J a ∩ G.U ⊆ {v a})
    (hJ_bd : ∀ a ∈ F, J a ∩ bd S ⊆ {v a})
    (hJ_inter : ∀ a ∈ F, ∀ b ∈ F, b ≠ a → J a ∩ J b ⊆ {v a})
    {r : Set S} (hr : r ∈ G.R)
    {x y : S} (hx : x ∈ (r \ bd S) \ ⋃ a ∈ F, J a) (hy : y ∈ (r \ bd S) \ ⋃ a ∈ F, J a) :
    y ∈ connectedComponentIn ((r \ bd S) \ ⋃ a ∈ F, J a) x := by
  classical
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  have hmain : y ∈ connectedComponentIn ((univ \ bd S) \ (G.U ∪ ⋃ a ∈ F, J a)) x := by
    induction F using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty]
      exact mem_connectedComponentIn_sdiff_bd_of_region hS hr hx.1 hy.1
    | insert a₀ F ha₀ ih =>
      have hJ_line' : ∀ a ∈ F, IsLine (J a) := fun a ha => hJ_line a (Finset.mem_insert_of_mem ha)
      have hJ_U' : ∀ a ∈ F, J a ∩ G.U ⊆ {v a} := fun a ha => hJ_U a (Finset.mem_insert_of_mem ha)
      have hJ_bd' : ∀ a ∈ F, J a ∩ bd S ⊆ {v a} := fun a ha => hJ_bd a (Finset.mem_insert_of_mem ha)
      have hJ_inter' : ∀ a ∈ F, ∀ b ∈ F, b ≠ a → J a ∩ J b ⊆ {v a} :=
        fun a ha b hb hne => hJ_inter a (Finset.mem_insert_of_mem ha) b
            (Finset.mem_insert_of_mem hb) hne
      have hx' : x ∈ (r \ bd S) \ ⋃ a ∈ F, J a :=
        ⟨hx.1, fun h => hx.2 (by rw [Finset.set_biUnion_insert]; exact Or.inr h)⟩
      have hy' : y ∈ (r \ bd S) \ ⋃ a ∈ F, J a :=
        ⟨hy.1, fun h => hy.2 (by rw [Finset.set_biUnion_insert]; exact Or.inr h)⟩
      have h_ih := ih hJ_line' hJ_U' hJ_bd' hJ_inter' hx' hy'
      let K : Set S := G.U ∪ ⋃ a ∈ F, J a
      have hK_cl : IsClosed K :=
        G.isClosed_U.union (F.finite_toSet.isClosed_biUnion fun a ha =>
            isClosed_of_isLine (hJ_line' a ha))
      have ha₀_mem : a₀ ∈ insert a₀ F := Finset.mem_insert_self a₀ F
      have hJK : J a₀ ∩ K ⊆ {v a₀} := by
        rintro z ⟨hzJ, hzU | hzF⟩
        · exact hJ_U a₀ ha₀_mem ⟨hzJ, hzU⟩
        · obtain ⟨b, hbF, hzb⟩ := mem_iUnion₂.mp hzF
          have hba : b ≠ a₀ := fun h => ha₀ (h ▸ hbF)
          exact hJ_inter a₀ ha₀_mem b (Finset.mem_insert_of_mem hbF) hba ⟨hzJ, hzb⟩
      have hx_in : x ∈ (univ \ bd S) \ (K ∪ J a₀) := by
        refine ⟨⟨mem_univ x, hx.1.2⟩, ?_⟩
        rintro ((hxU | hxF) | hxJ₀)
        · exact region_subset hr hx.1.1 hxU
        · exact hx'.2 hxF
        · exact hx.2 (by rw [Finset.set_biUnion_insert]; exact Or.inl hxJ₀)
      have hy_in : y ∈ (univ \ bd S) \ (K ∪ J a₀) := by
        refine ⟨⟨mem_univ y, hy.1.2⟩, ?_⟩
        rintro ((hyU | hyF) | hyJ₀)
        · exact region_subset hr hy.1.1 hyU
        · exact hy'.2 hyF
        · exact hy.2 (by rw [Finset.set_biUnion_insert]; exact Or.inl hyJ₀)
      have h_step :=
        disc_sdiff_arc_connectedComponentIn hS hK_cl (hJ_line a₀ ha₀_mem) hJK
          (hJ_bd a₀ ha₀_mem) hx_in hy_in h_ih
      have heq : K ∪ J a₀ = G.U ∪ ⋃ a ∈ insert a₀ F, J a := by
        dsimp [K]
        rw [Finset.set_biUnion_insert, union_assoc, union_comm (⋃ a ∈ F, J a) (J a₀)]
      rwa [heq] at h_step
  let C := connectedComponentIn ((univ \ bd S) \ (G.U ∪ ⋃ a ∈ F, J a)) x
  have hC_sub : C ⊆ (univ \ bd S) \ (G.U ∪ ⋃ a ∈ F, J a) := connectedComponentIn_subset _ _
  have hx_C : x ∈ C := mem_connectedComponentIn
    ⟨⟨mem_univ x, hx.1.2⟩, fun h => h.elim (region_subset hr hx.1.1) hx.2⟩
  have hC_disj_U : Disjoint C G.U :=
    disjoint_left.mpr fun z hz hzU => (hC_sub hz).2 (Or.inl hzU)
  have hC_r : C ⊆ r :=
    subset_region hr isPreconnected_connectedComponentIn hC_disj_U hx_C hx.1.1
  have hC_target : C ⊆ (r \ bd S) \ ⋃ a ∈ F, J a :=
    fun z hz => ⟨⟨hC_r hz, (hC_sub hz).1.2⟩, fun hzF => (hC_sub hz).2 (Or.inr hzF)⟩
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hx_C hC_target hmain

/-! ### Section 4: Truncating a Path from a Stub to a Dual Vertex Ball -/

/-- Given a stub `stub : I → S` in region `r` and a connected open subset `Ω ⊆ r \ bd S` containing
`range stub \ {stub 0}` and a point `c ∈ discOpenBall h w δ \ bd S`, we can construct a truncated
spoke arc `T` from `stub 0` to a point `y ∈ discSphere h w δ` inside `{stub 0} ∪ Ω` that meets
`discBall h w δ` only at `y` and agrees with `stub` near `stub 0`. -/
theorem exists_truncated_spoke_of_connected (hS : IsClosedDiscSpace S)
    {h : S → ℂ} (hh : Continuous h) {w : S} {δ : ℝ}
    {Ω : Set S} (hΩ_open : IsOpen Ω) (hΩ_bd : Disjoint Ω (bd S))
    {stub : I → S} (hstub_arc : IsArcMap stub)
    (hstub_0_not_Ω : stub 0 ∉ Ω)
    (hstub_Ω : range stub \ {stub 0} ⊆ Ω)
    (hstub_ball : Disjoint (range stub) (discBall h w δ))
    {c : S} (hc_ball : c ∈ discOpenBall h w δ)
    (hconn : c ∈ connectedComponentIn Ω (stub 1)) :
    ∃ (T A_far : Set S) (y : S) (u₀ : I),
      IsLineWithEnds T (stub 0) y ∧
      y ∈ discSphere h w δ ∧
      T \ {stub 0} ⊆ Ω ∧
      T ∩ discBall h w δ = {y} ∧
      (0 : I) < u₀ ∧
      IsClosed A_far ∧
      stub 0 ∉ A_far ∧
      T = stub '' Icc 0 u₀ ∪ A_far := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  have h1_ne_0 : stub 1 ≠ stub 0 := fun heq => by
    exact zero_ne_one (hstub_arc.2 heq.symm)
  have h1_Ω : stub 1 ∈ Ω := hstub_Ω ⟨⟨1, rfl⟩, h1_ne_0⟩
  have hcomp_open : IsOpen (connectedComponentIn Ω (stub 1)) := hΩ_open.connectedComponentIn
  have hcomp_pc : IsPathConnected (connectedComponentIn Ω (stub 1)) :=
    hcomp_open.isConnected_iff_isPathConnected.mp
      ⟨⟨stub 1, mem_connectedComponentIn h1_Ω⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨P, hP⟩ := hcomp_pc.joinedIn (stub 1) (mem_connectedComponentIn h1_Ω) c hconn
  have h1_ne_c : stub 1 ≠ c := fun heq =>
    disjoint_left.mp hstub_ball ⟨1, rfl⟩ (heq ▸ discOpenBall_subset_discBall h w δ hc_ball)
  obtain ⟨α, hα_cont, hα_inj, hα0, hα1, hα_sub⟩ :=
    exists_arc_of_path P.continuous (by simpa using h1_ne_c)
  have hα0' : α 0 = stub 1 := by simpa using hα0
  have hα1' : α 1 = c := by simpa using hα1
  have hα_arc : IsArcMap α := ⟨hα_cont, hα_inj⟩
  have hα_Ω : range α ⊆ Ω := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := hα_sub ⟨t, rfl⟩
    rw [← hs]
    exact connectedComponentIn_subset _ _ (hP s)
  -- Step 1: First hit `τ` of `discBall h w δ` along `α`.
  let S_hit : Set I := α ⁻¹' discBall h w δ
  have hS_hit_cl : IsClosed S_hit := (isClosed_discBall hh w δ).preimage hα_cont
  have h1_hit : (1 : I) ∈ S_hit := by
    change α 1 ∈ discBall h w δ
    rw [hα1']
    exact discOpenBall_subset_discBall h w δ hc_ball
  obtain ⟨τ, hτ_mem, hτ_min⟩ := hS_hit_cl.isCompact.exists_isLeast ⟨1, h1_hit⟩
  have h0_not_hit : (0 : I) ∉ S_hit := by
    change α 0 ∉ discBall h w δ
    rw [hα0']
    exact disjoint_left.mp hstub_ball ⟨1, rfl⟩
  have hτ_pos : (0 : I) < τ :=
    lt_of_le_of_ne (unitInterval.nonneg τ) (fun heq => h0_not_hit (heq ▸ hτ_mem))
  have hτ_pos' : (0 : ℝ) < τ := hτ_pos
  have hbefore_τ : ∀ t : I, t < τ → α t ∉ discBall h w δ :=
    fun t hlt ht => not_le.mpr hlt (hτ_min ht)
  let y : S := α τ
  have hy_Ω : y ∈ Ω := hα_Ω ⟨τ, rfl⟩
  have hy_sph : y ∈ discSphere h w δ := by
    refine ⟨le_antisymm hτ_mem ?_, disjoint_left.mp hΩ_bd hy_Ω⟩
    by_contra hlt
    push Not at hlt
    have hopen_pre : IsOpen (α ⁻¹' discOpenBall h w δ) :=
      (isOpen_discOpenBall hh w δ).preimage hα_cont
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_pre τ hlt
    let t' : ℝ := max 0 ((τ : ℝ) - ε / 2)
    have ht'_mem : t' ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (by linarith [τ.property.2])⟩
    let t_sub : I := ⟨t', ht'_mem⟩
    have ht_lt : t_sub < τ := by
      change max 0 ((τ : ℝ) - ε / 2) < (τ : ℝ)
      exact max_lt hτ_pos' (by linarith)
    have ht_in_ball : t_sub ∈ ball τ ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have h1 : (τ : ℝ) - ε / 2 ≤ t' := le_max_right _ _
      have h2 : t' < (τ : ℝ) := ht_lt
      rw [abs_of_neg (by linarith)]
      linarith
    exact hbefore_τ t_sub ht_lt (discOpenBall_subset_discBall h w δ (hball ht_in_ball))
  let α₁ : I → S := pieceA α 0 τ
  have hα₁_arc : IsArcMap α₁ := isArcMap_pieceA hα_arc le_rfl hτ_pos' τ.property.2
  have hα₁_0 : α₁ 0 = stub 1 := by
    dsimp [α₁]
    rw [pieceA_zero]
    exact (extI_coe α 0).trans hα0'
  have hα₁_1 : α₁ 1 = y := by dsimp [α₁]; rw [pieceA_one, extI_coe]
  have hα₁_range : range α₁ = α '' Icc 0 τ := by
    dsimp [α₁]
    rw [range_pieceA α le_rfl hτ_pos'.le τ.property.2]
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans τ.property.2⟩
      exact ⟨⟨r, hrI⟩, hr, (extI_of_mem α hrI).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.val, ht, extI_coe α t⟩
  have hα₁_Ω : range α₁ ⊆ Ω := by
    rw [hα₁_range]
    exact (image_subset_range α _).trans hα_Ω
  have hα₁_ball : ∀ s : I, α₁ s ∈ discBall h w δ ↔ s = 1 := by
    intro s
    constructor
    · intro hs
      have hs_mem : α₁ s ∈ range α₁ := mem_range_self s
      rw [hα₁_range] at hs_mem
      obtain ⟨t, ht, hts⟩ := hs_mem
      have ht_in : t ∈ S_hit := by
        change α t ∈ discBall h w δ
        rw [hts]
        exact hs
      have ht_ge : τ ≤ t := hτ_min ht_in
      have ht_eq : t = τ := le_antisymm ht.2 ht_ge
      subst ht_eq
      exact hα₁_arc.2 (hts.symm.trans hα₁_1.symm)
    · rintro rfl
      rw [hα₁_1]
      exact discSphere_subset_discBall h w δ hy_sph
  -- Step 2: Last hit `s₀` of `range stub` along `α₁`.
  let S_stub : Set I := α₁ ⁻¹' range stub
  have hstub_cl : IsClosed (range stub) := (isCompact_range hstub_arc.1).isClosed
  have hS_stub_cl : IsClosed S_stub := hstub_cl.preimage hα₁_arc.1
  have h0_stub : (0 : I) ∈ S_stub := by
    change α₁ 0 ∈ range stub
    rw [hα₁_0]
    exact ⟨1, rfl⟩
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := hS_stub_cl.isCompact.exists_isGreatest ⟨0, h0_stub⟩
  have h1_not_stub : (1 : I) ∉ S_stub := by
    change α₁ 1 ∉ range stub
    rw [hα₁_1]
    exact fun hy_stub => disjoint_left.mp hstub_ball hy_stub
        (discSphere_subset_discBall h w δ hy_sph)
  have hs₀_lt : s₀ < (1 : I) :=
    lt_of_le_of_ne (unitInterval.le_one s₀) (fun heq => h1_not_stub (heq ▸ hs₀_mem))
  have hs₀_lt' : (s₀ : ℝ) < 1 := hs₀_lt
  have hafter_s₀ : ∀ s : I, s₀ < s → α₁ s ∉ range stub :=
    fun s hgt hs => not_le.mpr hgt (hs₀_max hs)
  obtain ⟨u₀, hu₀_eq⟩ : α₁ s₀ ∈ range stub := hs₀_mem
  have hu₀_pos : (0 : I) < u₀ := by
    refine lt_of_le_of_ne (unitInterval.nonneg u₀) fun heq => ?_
    have h_in_Ω : α₁ s₀ ∈ Ω := hα₁_Ω ⟨s₀, rfl⟩
    rw [← hu₀_eq, ← heq] at h_in_Ω
    exact hstub_0_not_Ω h_in_Ω
  have hu₀_pos' : (0 : ℝ) < u₀ := hu₀_pos
  let β₀ : I → S := pieceA stub 0 u₀
  let α₂ : I → S := pieceA α₁ s₀ 1
  have hβ₀_arc : IsArcMap β₀ := isArcMap_pieceA hstub_arc le_rfl hu₀_pos' u₀.property.2
  have hα₂_arc : IsArcMap α₂ := isArcMap_pieceA hα₁_arc s₀.property.1 hs₀_lt' le_rfl
  have hβ₀_0 : β₀ 0 = stub 0 := by
    dsimp [β₀]
    rw [pieceA_zero]
    exact extI_coe stub 0
  have hβ₀_1 : β₀ 1 = stub u₀ := by dsimp [β₀]; rw [pieceA_one, extI_coe]
  have hα₂_0 : α₂ 0 = stub u₀ := by dsimp [α₂]; rw [pieceA_zero, extI_coe, hu₀_eq]
  have hα₂_1 : α₂ 1 = y := by
    dsimp [α₂]
    rw [pieceA_one]
    exact (extI_coe α₁ 1).trans hα₁_1
  have hβ₀_range : range β₀ = stub '' Icc 0 u₀ := by
    dsimp [β₀]
    rw [range_pieceA stub le_rfl hu₀_pos'.le u₀.property.2]
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans u₀.property.2⟩
      exact ⟨⟨r, hrI⟩, hr, (extI_of_mem stub hrI).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.val, ht, extI_coe stub t⟩
  have hα₂_range : range α₂ = α₁ '' Icc s₀ 1 := by
    dsimp [α₂]
    rw [range_pieceA α₁ s₀.property.1 hs₀_lt'.le le_rfl]
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨s₀.property.1.trans hr.1, hr.2⟩
      exact ⟨⟨r, hrI⟩, hr, (extI_of_mem α₁ hrI).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.val, ht, extI_coe α₁ t⟩
  have hβ₀_L : IsLineWithEnds (range β₀) (stub 0) (stub u₀) := by
    have hL := IsArcMap.isLineWithEnds hβ₀_arc
    rwa [hβ₀_0, hβ₀_1] at hL
  have hα₂_L : IsLineWithEnds (range α₂) (stub u₀) y := by
    have hL := IsArcMap.isLineWithEnds hα₂_arc
    rwa [hα₂_0, hα₂_1] at hL
  have hinter : range β₀ ∩ range α₂ = {stub u₀} := by
    rw [hβ₀_range, hα₂_range]
    ext z
    simp only [mem_inter_iff, mem_image, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, ⟨s, hs, hsu⟩⟩
      have hs_eq : s = s₀ := by
        refine le_antisymm ?_ hs.1
        by_contra hlt
        push Not at hlt
        exact hafter_s₀ s hlt ⟨u, hsu.symm⟩
      subst hs_eq
      rw [← hsu, hu₀_eq]
    · rintro rfl
      exact ⟨⟨u₀, ⟨unitInterval.nonneg u₀, le_rfl⟩, rfl⟩,
        ⟨s₀, ⟨le_rfl, unitInterval.le_one s₀⟩, hu₀_eq.symm⟩⟩
  have hT_line : IsLineWithEnds (range β₀ ∪ range α₂) (stub 0) y :=
    Surface.IsLineWithEnds.union hβ₀_L hα₂_L hinter
  refine ⟨range β₀ ∪ range α₂, range α₂, y, u₀, hT_line, hy_sph, ?_, ?_, hu₀_pos,
    (isCompact_range hα₂_arc.1).isClosed, ?_, by rw [hβ₀_range]⟩
  · rintro z ⟨hz_mem | hz_mem, hz_ne⟩
    · rw [hβ₀_range] at hz_mem
      obtain ⟨u, _, rfl⟩ := hz_mem
      exact hstub_Ω ⟨⟨u, rfl⟩, hz_ne⟩
    · rw [hα₂_range] at hz_mem
      obtain ⟨s, _, rfl⟩ := hz_mem
      exact hα₁_Ω ⟨s, rfl⟩
  · ext z
    simp only [mem_inter_iff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hz_β | hz_α, hz_ball⟩
      · rw [hβ₀_range] at hz_β
        obtain ⟨u, _, rfl⟩ := hz_β
        exact False.elim (disjoint_left.mp hstub_ball ⟨u, rfl⟩ hz_ball)
      · rw [hα₂_range] at hz_α
        obtain ⟨s, _, rfl⟩ := hz_α
        have hs1 : s = 1 := (hα₁_ball s).mp hz_ball
        rw [hs1, hα₁_1]
    · rintro rfl
      exact ⟨Or.inr ⟨1, hα₂_1⟩, discSphere_subset_discBall h w δ hy_sph⟩
  · intro h0_in
    rw [hα₂_range] at h0_in
    obtain ⟨s, _, hs0⟩ := h0_in
    exact hstub_0_not_Ω (hs0 ▸ hα₁_Ω ⟨s, rfl⟩)

/-! ### Section 5: Assembling the Dual Drawing from Half-Edge Spokes -/

theorem isPathConnected_sdiff_right_and_closure [T2Space S] {L : Set S} {u v : S}
    (hL : IsLineWithEnds L u v) :
    u ∈ L \ {v} ∧ IsPathConnected (L \ {v}) ∧ closure (L \ {v}) = L := by
  obtain ⟨f, h0, h1⟩ := hL
  have huv : u ≠ v := fun he => by
    have : f 0 = f 1 := Subtype.ext (by rw [h0, h1, he])
    exact zero_ne_one (f.injective this)
  let g : I → S := fun t => (f t).val
  have hgc : Continuous g := continuous_subtypeVal.comp f.continuous
  have hgi : Function.Injective g := fun s t h => f.injective (Subtype.ext h)
  have hg0 : g 0 = u := h0
  have hg1 : g 1 = v := h1
  have hrange : range g = L := by
    ext x
    exact ⟨by rintro ⟨t, rfl⟩; exact (f t).property, fun hx => ⟨f.symm ⟨x, hx⟩, by simp [g]⟩⟩
  have hsdiff : L \ {v} = g '' Ico (0 : I) 1 := by
    ext x
    simp only [mem_sdiff, mem_singleton_iff, mem_image, mem_Ico]
    constructor
    · rintro ⟨hxL, hxv⟩
      rw [← hrange] at hxL
      obtain ⟨t, rfl⟩ := hxL
      refine ⟨t, ⟨unitInterval.nonneg t, lt_of_le_of_ne (unitInterval.le_one t) ?_⟩, rfl⟩
      intro ht1
      exact hxv (ht1 ▸ hg1)
    · rintro ⟨t, ⟨_, ht1⟩, rfl⟩
      refine ⟨hrange ▸ mem_range_self t, fun hgv => ?_⟩
      exact ht1.ne (hgi (hgv.trans hg1.symm))
  have hIco_eq : Ico (0 : I) 1 = projIcc 0 1 zero_le_one '' Ico (0 : ℝ) 1 := by
    ext t
    constructor
    · intro ht
      exact ⟨t.val, ⟨ht.1, ht.2⟩, projIcc_val zero_le_one t⟩
    · rintro ⟨r, hr, rfl⟩
      rw [mem_Ico, ← Subtype.coe_le_coe, ← Subtype.coe_lt_coe,
        projIcc_of_mem zero_le_one (Ico_subset_Icc_self hr)]
      exact hr
  have hIco_pc : IsPathConnected (Ico (0 : I) 1) := by
    rw [hIco_eq]
    exact ((convex_Ico (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩).image continuous_projIcc
  have hL_cl : IsClosed L := hrange ▸ (isCompact_range hgc).isClosed
  refine ⟨⟨hrange ▸ ⟨0, hg0⟩, huv⟩, hsdiff ▸ hIco_pc.image hgc, ?_⟩
  refine Subset.antisymm (closure_minimal sdiff_subset hL_cl) ?_
  rw [hsdiff, ← hrange]
  rintro _ ⟨t, rfl⟩
  have ht_cl : t ∈ closure (Ico (0 : I) 1) := by
    have hsub : Ioo (0 : I) 1 ⊆ Ico (0 : I) 1 := Ioo_subset_Ico_self
    have hcl_Ioo : closure (Ioo (0 : I) 1) = Icc (0 : I) 1 := closure_Ioo zero_ne_one
    exact closure_mono hsub (hcl_Ioo ▸ ⟨unitInterval.nonneg t, unitInterval.le_one t⟩)
  exact map_mem_closure hgc ht_cl fun s hs => ⟨s, hs, rfl⟩

/-- Given a finite vertex set `W` and for each edge `e : G.E` two half-edge spokes `H e true` and
`H e false` joining `m e` to `w_end e true ∈ W` and `w_end e false ∈ W`, their union forms a valid
`Drawing S` whose vertex set is `W` and whose edges are `{ (H e true ∪ H e false) \ W | e : G.E
}`. -/
theorem exists_dual_drawing_of_spokes [T2Space S] {G : Drawing S}
    {W : Set S} (hW_fin : W.Finite)
    (m : G.E → S) (w_end : G.E → Bool → S) (H : G.E → Bool → Set S)
    (hm_not_W : ∀ e : G.E, m e ∉ W)
    (hw_mem : ∀ e sgn, w_end e sgn ∈ W)
    (hH_line : ∀ e sgn, IsLineWithEnds (H e sgn) (m e) (w_end e sgn))
    (hH_W : ∀ e sgn, H e sgn ∩ W = {w_end e sgn})
    (hH_opp : ∀ e, H e true ∩ H e false ⊆ {m e, w_end e true})
    (hH_opp_ne : ∀ e, w_end e true ≠ w_end e false → H e true ∩ H e false = {m e})
    (hH_disj : ∀ e₁ e₂ sgn₁ sgn₂, e₁ ≠ e₂ → H e₁ sgn₁ ∩ H e₂ sgn₂ ⊆ W) :
    ∃ (G_dual : Drawing S) (edgeEquiv : G.E ≃ G_dual.E),
      G_dual.V = W ∧
      G_dual.U = W ∪ (⋃ e : G.E, (H e true ∪ H e false)) ∧
      (∀ e : G.E, (edgeEquiv e).val = (H e true ∪ H e false) \ W) ∧
      (∀ e : G.E, G_dual.toGraph.IsLink (edgeEquiv e).val (w_end e true) (w_end e false)) := by
  classical
  have : Finite G.E := G.finite_edges.to_subtype
  let _ : Fintype G.E := Fintype.ofFinite G.E
  let K : G.E → Set S := fun e => H e true ∪ H e false
  let eStar : G.E → Set S := fun e => K e \ W
  have hK_cl : ∀ e : G.E, IsClosed (K e) :=
    fun e => (isClosed_of_isLine (IsLineWithEnds.isLine (hH_line e true))).union
      (isClosed_of_isLine (IsLineWithEnds.isLine (hH_line e false)))
  have hK_W : ∀ e : G.E, K e ∩ W = {w_end e true, w_end e false} := by
    intro e
    dsimp [K]
    rw [union_inter_distrib_right, hH_W e true, hH_W e false, pair_comm (w_end e true),
      insert_eq, union_comm]
  have heStar_eq : ∀ e : G.E,
      eStar e = (H e true \ {w_end e true}) ∪ (H e false \ {w_end e false}) := by
    intro e
    ext x
    simp only [eStar, K, mem_sdiff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hx | hx, hxW⟩
      · exact Or.inl ⟨hx, fun heq => hxW (heq ▸ hw_mem e true)⟩
      · exact Or.inr ⟨hx, fun heq => hxW (heq ▸ hw_mem e false)⟩
    · rintro (⟨hx, hne⟩ | ⟨hx, hne⟩)
      · refine ⟨Or.inl hx, fun hxW => hne ?_⟩
        have : x ∈ H e true ∩ W := ⟨hx, hxW⟩
        rwa [hH_W e true, mem_singleton_iff] at this
      · refine ⟨Or.inr hx, fun hxW => hne ?_⟩
        have : x ∈ H e false ∩ W := ⟨hx, hxW⟩
        rwa [hH_W e false, mem_singleton_iff] at this
  have hm_eStar : ∀ e : G.E, m e ∈ eStar e := by
    intro e
    rw [heStar_eq]
    exact Or.inl (isPathConnected_sdiff_right_and_closure (hH_line e true)).1
  have heStar_pc : ∀ e : G.E, IsPathConnected (eStar e) := by
    intro e
    rw [heStar_eq]
    obtain ⟨hm1, hpc1, _⟩ := isPathConnected_sdiff_right_and_closure (hH_line e true)
    obtain ⟨hm2, hpc2, _⟩ := isPathConnected_sdiff_right_and_closure (hH_line e false)
    exact hpc1.union hpc2 ⟨m e, hm1, hm2⟩
  have heStar_cl : ∀ e : G.E, closure (eStar e) = K e := by
    intro e
    rw [heStar_eq, closure_union,
      (isPathConnected_sdiff_right_and_closure (hH_line e true)).2.2,
      (isPathConnected_sdiff_right_and_closure (hH_line e false)).2.2]
  have hK_disj : ∀ e₁ e₂ : G.E, e₁ ≠ e₂ → K e₁ ∩ K e₂ ⊆ W := by
    rintro e₁ e₂ hne x ⟨hx1 | hx1, hx2 | hx2⟩
    · exact hH_disj e₁ e₂ true true hne ⟨hx1, hx2⟩
    · exact hH_disj e₁ e₂ true false hne ⟨hx1, hx2⟩
    · exact hH_disj e₁ e₂ false true hne ⟨hx1, hx2⟩
    · exact hH_disj e₁ e₂ false false hne ⟨hx1, hx2⟩
  let U_dual : Set S := W ∪ ⋃ e : G.E, K e
  have hU_sdiff_W : U_dual \ W = ⋃ e : G.E, eStar e := by
    ext x
    simp only [U_dual, eStar, mem_sdiff, mem_union, mem_iUnion]
    constructor
    · rintro ⟨hxW | ⟨e, hxe⟩, hnotW⟩
      · exact False.elim (hnotW hxW)
      · exact ⟨e, hxe, hnotW⟩
    · rintro ⟨e, hxe, hnotW⟩
      exact ⟨Or.inr ⟨e, hxe⟩, hnotW⟩
  have hsub_eStar : ∀ {D : Set S} (e : G.E),
      D ⊆ U_dual \ W → IsPathConnected D → (D ∩ eStar e).Nonempty → D ⊆ eStar e := by
    intro D e hD_sub hD_pc ⟨x₀, hx₀D, hx₀e⟩
    let X : Set S := K e
    let Y : Set S := ⋃ e' ∈ Finset.univ.erase e, K e'
    have hX : IsClosed X := hK_cl e
    have hY : IsClosed Y := (Finset.univ.erase e).finite_toSet.isClosed_biUnion fun e' _ => hK_cl e'
    have hD_XY : D ⊆ X ∪ Y := by
      intro x hx
      have hx_u := hD_sub hx
      rw [hU_sdiff_W, mem_iUnion] at hx_u
      obtain ⟨e', hxe'⟩ := hx_u
      by_cases he' : e' = e
      · subst he'; exact Or.inl hxe'.1
      · exact Or.inr (mem_iUnion₂.mpr ⟨e', Finset.mem_erase.mpr ⟨he', Finset.mem_univ e'⟩, hxe'.1⟩)
    have hdis : ∀ x ∈ D, x ∈ X → x ∉ Y := by
      intro x hx hxX hxY
      obtain ⟨e', he', hxK'⟩ := mem_iUnion₂.mp hxY
      have hne : e ≠ e' := (Finset.mem_erase.mp he').1.symm
      exact (hD_sub hx).2 (hK_disj e e' hne ⟨hxX, hxK'⟩)
    rcases subset_or_subset_of_closed hD_pc.isConnected.isPreconnected hX hY hD_XY hdis
        with hDX | hDY
    · exact fun x hx => ⟨hDX hx, (hD_sub hx).2⟩
    · exact False.elim (hdis x₀ hx₀D hx₀e.1 (hDY hx₀D))
  have harc_eq : arcComponentsIn (U_dual \ W) = range eStar := by
    ext C
    simp only [mem_range]
    constructor
    · rintro ⟨⟨x₀, hx₀C⟩, hC_sub, hC_pc, hC_max⟩
      have hx₀_u := hC_sub hx₀C
      rw [hU_sdiff_W, mem_iUnion] at hx₀_u
      obtain ⟨e, hx₀e⟩ := hx₀_u
      have hC_sub_e : C ⊆ eStar e := hsub_eStar e hC_sub hC_pc ⟨x₀, hx₀C, hx₀e⟩
      have he_sub_u : eStar e ⊆ U_dual \ W := by
        rw [hU_sdiff_W]; exact subset_iUnion eStar e
      exact ⟨e, hC_max (eStar e) he_sub_u (heStar_pc e) hC_sub_e⟩
    · rintro ⟨e, rfl⟩
      have he_sub_u : eStar e ⊆ U_dual \ W := by
        rw [hU_sdiff_W]; exact subset_iUnion eStar e
      refine ⟨⟨m e, hm_eStar e⟩, he_sub_u, heStar_pc e, fun D hD hD_pc hsub => ?_⟩
      exact Subset.antisymm (hsub_eStar e hD hD_pc ⟨m e, hsub (hm_eStar e), hm_eStar e⟩) hsub
  let G_dual : Drawing S := {
    U := U_dual
    V := W
    V_subset_U := subset_union_left
    isClosed_U := hW_fin.isClosed.union (isClosed_iUnion_of_finite hK_cl)
    finite_V := hW_fin
    finite_edges := by
      rw [harc_eq]
      exact finite_range eStar
    edge_cond := by
      intro C hC
      change C ∈ arcComponentsIn (U_dual \ W) at hC
      rw [harc_eq] at hC
      obtain ⟨e, rfl⟩ := hC
      rw [heStar_cl e, hK_W e]
      by_cases hne : w_end e true ≠ w_end e false
      · left
        refine ⟨w_end e true, w_end e false, hne, rfl, ?_⟩
        exact Surface.IsLineWithEnds.union
          (Surface.IsLineWithEnds.symm (hH_line e true)) (hH_line e false)
          (hH_opp_ne e hne)
      · right
        push Not at hne
        rw [hne, pair_eq_singleton]
        refine ⟨w_end e false, rfl, ?_⟩
        have hL1 : IsLineWithEnds (H e true) (m e) (w_end e false) := hne ▸ hH_line e true
        have hcap : H e true ∩ H e false ⊆ {m e, w_end e false} := hne ▸ hH_opp e
        exact isOArc_union hL1 (hH_line e false) hcap
  }
  have hGd_E : G_dual.E = range eStar := harc_eq
  have heStar_inj : Function.Injective eStar := by
    intro e₁ e₂ heq
    have hm1 : m e₁ ∈ eStar e₂ := heq ▸ hm_eStar e₁
    by_contra hne
    exact hm_not_W e₁ (hK_disj e₁ e₂ hne ⟨(hm_eStar e₁).1, hm1.1⟩)
  let f_equiv : G.E → G_dual.E := fun e => ⟨eStar e, hGd_E ▸ mem_range_self e⟩
  have hf_bij : Function.Bijective f_equiv := by
    refine ⟨fun e₁ e₂ h => heStar_inj (congrArg Subtype.val h), ?_⟩
    rintro ⟨C, hC⟩
    rw [hGd_E] at hC
    obtain ⟨e, rfl⟩ := hC
    exact ⟨e, rfl⟩
  let edgeEquiv : G.E ≃ G_dual.E := Equiv.ofBijective f_equiv hf_bij
  refine ⟨G_dual, edgeEquiv, rfl, rfl, fun e => rfl, fun e => ?_⟩
  refine ⟨(edgeEquiv e).property, hw_mem e true, hw_mem e false, ?_⟩
  change closure (eStar e) ∩ W = {w_end e true, w_end e false}
  rw [heStar_cl e, hK_W e]

/-! ### Section 6: Main Existence Theorem `exists_isDiscDualDrawing` and `(3.6)` -/

end PaperLib.GraphMinor.GM06
end
