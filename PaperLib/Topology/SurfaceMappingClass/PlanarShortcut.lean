module

public import PaperLib.Topology.JordanCurve.Enclosure
public import PaperLib.Topology.SurfaceMappingClass.PlanarPolygonal
public import PaperLib.Topology.SurfaceMappingClass.PlanarSchoenflies

import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import PaperLib.Topology.Path.Arc
import PaperLib.Topology.Path.FirstHit
import PaperLib.Topology.Path.Reparam
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.JordanCurve.Path

/-!
# Planar Shortcutting, 2D Invariance of Domain, and Vertex-Neighborhood Curves

This module develops the planar topological toolkit used in Thomassen's Jordan–Schoenflies proof
of Radó's surface cell-decomposition theorem:

1. **Continuous logarithms and 2D invariance of domain**:
   - `Homeomorph.MappingClassGroup.exists_continuous_exp_eq_of_real`,
     `Homeomorph.MappingClassGroup.exists_continuous_exp_eq_of_unitInterval`, and
     `Homeomorph.MappingClassGroup.exists_continuous_exp_eq_of_closedBall`: continuous branches
     of the complex logarithm on `ℝ`, `I`, and `closedBall (0 : ℂ) 1`.
   - `Homeomorph.MappingClassGroup.image_closedBall_eq_filledHull_of_continuous_injective` and
     `Homeomorph.MappingClassGroup.isOpen_image_of_continuous_injective_plane`: any continuous
     injection `closedBall (0 : ℂ) 1 → ℂ` maps `ball 0 1` onto `jordanInside (f '' sphere 0 1)`
     and `closedBall 0 1` onto `filledHull (f '' sphere 0 1)`, yielding 2D invariance of domain.

2. **Angle-lift Jordan curve shortcutting**:
   - `Homeomorph.MappingClassGroup.exists_jordanCurve_shortcut_arc` and
     `Homeomorph.MappingClassGroup.exists_jordanCurve_shortcut_arcs`: given a planar Jordan curve
     `P` enclosing `a` and finitely many pairwise-disjoint compact simple arcs `γ₁, ..., γ_M`
     missing `a`, there exists a Jordan curve `P' ⊆ P ∪ ⋃ i, range (γ i)` still enclosing `a`
     such that every `P' ∩ range (γ i)` is preconnected (empty, a singleton, or a single closed
     subarc).
   - `Homeomorph.MappingClassGroup.exists_disjoint_subarcs_covering_compact` and
     `Homeomorph.MappingClassGroup.exists_vertex_shortcut_jordanCurve`: finite excursion covers
     and clean vertex-neighborhood Jordan curves meeting every incident edge in a single closed
     subarc or point.
-/

public section

open Bornology Function Metric Set Topology
open scoped unitInterval Real

namespace Homeomorph.MappingClassGroup

/-! ### 1. Continuous Logarithms and 2D Invariance of Domain -/

/-- A continuous injection from a compact space to a Hausdorff space is a homeomorphism onto its
range. -/
private noncomputable def homeomorphRangeOfCompact {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (hinj : Injective f) : X ≃ₜ range f :=
  let emb := hf.isClosedEmbedding hinj
  { toEquiv := Equiv.ofInjective f hinj
    continuous_toFun := Continuous.subtype_mk hf mem_range_self
    continuous_invFun := by
      rw [continuous_iff_isClosed]
      intro s hs
      have himg : (Equiv.ofInjective f hinj).symm ⁻¹' s =
          (Subtype.val : range f → Y) ⁻¹' (f '' s) := by
        ext ⟨y, ⟨x, rfl⟩⟩
        simp only [mem_preimage, Equiv.ofInjective_symm_apply, mem_image]
        exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨x', hx', hEq⟩ ↦ hinj hEq ▸ hx'⟩
      change IsClosed ((Equiv.ofInjective f hinj).symm ⁻¹' s)
      rw [himg]
      exact (emb.isClosed_iff_image_isClosed.mp hs).preimage continuous_subtypeVal }

/-- Any continuous nowhere-vanishing function `f : ℝ → ℂ` admits a global continuous logarithm. -/
theorem exists_continuous_exp_eq_of_real {f : ℝ → ℂ} (hf : Continuous f)
    (hf₀ : ∀ t : ℝ, f t ≠ 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧ ∀ t : ℝ, Complex.exp (L t) = f t := by
  have hsc : IsSimplyConnected (univ : Set ℝ) :=
    (Homeomorph.Set.univ ℝ).toHomotopyEquiv.simplyConnectedSpace
  have h0 : (0 : ℂ) ∉ f '' (univ : Set ℝ) := by rintro ⟨t, -, ht⟩; exact hf₀ t ht
  obtain ⟨L, hLc, hLeq⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
    hf.continuousOn h0
  exact ⟨L, continuousOn_univ.mp hLc, fun t ↦ hLeq (mem_univ t)⟩

/-- Any continuous nowhere-vanishing function `f : I → ℂ` admits a continuous logarithm on `I`. -/
theorem exists_continuous_exp_eq_of_unitInterval {f : I → ℂ} (hf : Continuous f)
    (hf₀ : ∀ t : I, f t ≠ 0) :
    ∃ L : I → ℂ, Continuous L ∧ ∀ t : I, Complex.exp (L t) = f t := by
  let g : ℝ → ℂ := fun r ↦ f (Set.projIcc (0 : ℝ) 1 zero_le_one r)
  have hg : Continuous g := hf.comp continuous_projIcc
  obtain ⟨L, hLc, hLeq⟩ := exists_continuous_exp_eq_of_real hg (fun r ↦ hf₀ _)
  refine ⟨fun t ↦ L t.val, hLc.comp continuous_subtypeVal, fun t ↦ ?_⟩
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one t.val = t :=
      Set.projIcc_of_mem zero_le_one t.property
  change Complex.exp (L t.val) = f t
  rw [hLeq t.val]
  dsimp only [g]
  rw [hproj]

/-- Radial retraction of `ℂ` onto `closedBall (0 : ℂ) 1`. -/
private noncomputable def radialRetract (z : ℂ) : closedBall (0 : ℂ) 1 :=
  ⟨((max 1 ‖z‖)⁻¹ : ℝ) • z, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    have hpos : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact le_max_right 1 ‖z‖⟩

private lemma continuous_radialRetract : Continuous radialRetract := by
  refine Continuous.subtype_mk ?_ _
  have hne : ∀ z : ℂ, max (1 : ℝ) ‖z‖ ≠ 0 := fun z ↦
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  exact ((continuous_const.max continuous_norm).inv₀ hne).smul continuous_id

private lemma radialRetract_of_mem {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    radialRetract z = ⟨z, hz⟩ := by
  apply Subtype.ext
  change ((max 1 ‖z‖)⁻¹ : ℝ) • z = z
  rw [max_eq_left (mem_closedBall_zero_iff.mp hz), inv_one, one_smul]

/-- Any continuous nowhere-vanishing function `f : closedBall (0 : ℂ) 1 → ℂ` admits a continuous
logarithm on `closedBall (0 : ℂ) 1`. -/
theorem exists_continuous_exp_eq_of_closedBall {f : closedBall (0 : ℂ) 1 → ℂ} (hf : Continuous f)
    (hf₀ : ∀ z : closedBall (0 : ℂ) 1, f z ≠ 0) :
    ∃ L : closedBall (0 : ℂ) 1 → ℂ, Continuous L ∧
      ∀ z : closedBall (0 : ℂ) 1, Complex.exp (L z) = f z := by
  have hsc : IsSimplyConnected (univ : Set ℂ) :=
    (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace
  let g : ℂ → ℂ := fun z ↦ f (radialRetract z)
  have h0 : (0 : ℂ) ∉ g '' (univ : Set ℂ) := by
    rintro ⟨z, -, hz⟩; exact hf₀ (radialRetract z) hz
  obtain ⟨L, hLc, hLeq⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
    (hf.comp continuous_radialRetract).continuousOn h0
  refine ⟨fun z ↦ L z.val, (continuousOn_univ.mp hLc).comp continuous_subtypeVal, fun z ↦ ?_⟩
  have hEq : Complex.exp (L z.val) = f (radialRetract z.val) := hLeq (mem_univ z.val)
  rwa [radialRetract_of_mem z.property] at hEq

/-- **2D closed-disk embedding theorem.** Any continuous injection `f : closedBall (0 : ℂ) 1 → ℂ`
sends `sphere 0 1` to a Jordan curve `C`, sends `ball 0 1` onto `jordanInside C`, and sends
`closedBall 0 1` onto `filledHull C`; in particular `f '' ball 0 1` is open in `ℂ`. -/
theorem image_closedBall_eq_filledHull_of_continuous_injective
    {f : closedBall (0 : ℂ) 1 → ℂ} (hf : Continuous f) (hinj : Injective f) :
    let S : Set (closedBall (0 : ℂ) 1) := {z | (z : ℂ) ∈ sphere (0 : ℂ) 1}
    let B : Set (closedBall (0 : ℂ) 1) := {z | (z : ℂ) ∈ ball (0 : ℂ) 1}
    TauCeti.IsJordanCurve (f '' S) ∧
    f '' B = TauCeti.jordanInside (f '' S) ∧
    range f = TauCeti.filledHull (f '' S) ∧
    IsOpen (f '' B) := by
  classical
  intro S B
  have hDcomp : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let eD : closedBall (0 : ℂ) 1 ≃ₜ range f := homeomorphRangeOfCompact hf hinj
  have hS_homeo : sphere (0 : ℂ) 1 ≃ₜ S :=
    { toFun := fun u ↦ ⟨⟨u.val, sphere_subset_closedBall u.property⟩, u.property⟩
      invFun := fun u ↦ ⟨u.val.val, u.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := Continuous.subtype_mk
        (Continuous.subtype_mk continuous_subtypeVal _) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_subtypeVal.comp continuous_subtypeVal) _ }
  let hS_im : S ≃ₜ (f '' S) :=
    { toFun := fun u ↦ ⟨f u.val, mem_image_of_mem f u.property⟩
      invFun := fun y ↦ ⟨eD.symm ⟨y.val, by rcases y.property with ⟨u, -, hy⟩; exact ⟨u, hy⟩⟩, by
        rcases y.property with ⟨u, hu, hy⟩
        have hEq : eD.symm ⟨y.val, ⟨u, hy⟩⟩ = u := eD.symm_apply_eq.mpr (Subtype.ext hy.symm)
        simpa [hEq] using hu⟩
      left_inv := fun u ↦ Subtype.ext (eD.symm_apply_apply u.val)
      right_inv := fun y ↦ Subtype.ext <| by
        change (eD (eD.symm ⟨y.val, _⟩) : ℂ) = y.val
        exact congrArg Subtype.val (eD.apply_symm_apply _)
      continuous_toFun := Continuous.subtype_mk (hf.comp continuous_subtypeVal) _
      continuous_invFun := Continuous.subtype_mk
        (eD.symm.continuous.comp
          (Continuous.subtype_mk continuous_subtypeVal fun y ↦ by
            rcases y.property with ⟨u, -, hy⟩; exact ⟨u, hy⟩))
        fun y ↦ by
          rcases y.property with ⟨u, hu, hy⟩
          have hEq : eD.symm ⟨y.val, ⟨u, hy⟩⟩ = u := eD.symm_apply_eq.mpr (Subtype.ext hy.symm)
          simpa [hEq] using hu }
  have hC : TauCeti.IsJordanCurve (f '' S) := by
    rw [TauCeti.isJordanCurve_iff]
    exact ⟨hS_im.symm.trans (hS_homeo.symm.trans (TauCeti.sphereCircleHomeomorph 0 one_pos))⟩
  have hsub1 : TauCeti.jordanInside (f '' S) ⊆ f '' B := by
    intro p hp
    have hp' := TauCeti.mem_jordanInside_iff.mp hp
    by_contra hpB
    have hp_not_range : p ∉ range f := by
      rintro ⟨z, rfl⟩
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp z.property) with hlt | heq
      · exact hpB ⟨z, mem_ball_zero_iff.mpr hlt, rfl⟩
      · exact hp'.2 ⟨z, mem_sphere_zero_iff_norm.mpr heq, rfl⟩
    obtain ⟨L, hLc, hLeq⟩ := exists_continuous_exp_eq_of_closedBall
      (hf.sub continuous_const) (fun z h ↦ hp_not_range ⟨z, sub_eq_zero.mp h⟩)
    have hlogC : TauCeti.HasContinuousLogOn (fun z ↦ z - p) (f '' S) := by
      rw [TauCeti.hasContinuousLogOn_iff]
      let Lc : ℂ → ℂ := fun z ↦ if hz : z ∈ f '' S then L (hS_im.symm ⟨z, hz⟩).val else 0
      refine ⟨Lc, ?_, fun z hz ↦ ?_⟩
      · rw [continuousOn_iff_continuous_domRestrict]
        have hcont : Continuous (fun y : f '' S ↦ L (hS_im.symm y).val) :=
          hLc.comp (continuous_subtypeVal.comp hS_im.symm.continuous)
        exact hcont.congr fun y ↦ by simp only [Lc, Set.domRestrict_apply, y.property, ↓reduceDIte]
      · simp only [Lc, hz, ↓reduceDIte]
        have hEq : f (hS_im.symm ⟨z, hz⟩).val = z := by
          change (hS_im (hS_im.symm ⟨z, hz⟩) : ℂ) = z
          exact congrArg Subtype.val (hS_im.apply_symm_apply ⟨z, hz⟩)
        simpa only [Pi.sub_apply, hEq] using hLeq (hS_im.symm ⟨z, hz⟩).val
    exact (TauCeti.hasContinuousLogOn_sub_iff_notMem_filledHull hC.isClosed
      hC.isCompact.isBounded).mp hlogC hp'.1
  have hB_conn : IsConnected (f '' B) := by
    let incl : ball (0 : ℂ) 1 → closedBall (0 : ℂ) 1 :=
      fun u ↦ ⟨u.val, ball_subset_closedBall u.property⟩
    have hBc : IsConnected B := by
      have hball : IsConnected (ball (0 : ℂ) 1) := isConnected_ball one_pos
      have hconn_im := hball.image (fun z ↦ z) continuousOn_id
      refine ⟨⟨⟨0, mem_closedBall_self zero_le_one⟩, mem_ball_self one_pos⟩, ?_⟩
      have hpre := Topology.IsInducing.subtypeVal.isPreconnected_image (s := B)
      apply hpre.mp
      have hval : (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) '' B = ball (0 : ℂ) 1 := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro hz; exact ⟨⟨z, ball_subset_closedBall hz⟩, hz, rfl⟩
      rw [hval]; exact hball.isPreconnected
    exact hBc.image f hf.continuousOn
  have hB_disj : f '' B ⊆ (f '' S)ᶜ := by
    rintro _ ⟨z, hzB, rfl⟩ ⟨w, hwS, hEq⟩
    have hzw : z = w := hinj hEq.symm
    subst hzw
    have h1 : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.mp hzB
    have h2 : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp hwS
    linarith
  have hsub2 : f '' B ⊆ TauCeti.jordanInside (f '' S) := by
    obtain ⟨p₀, hp₀⟩ := hC.jordanInside_nonempty
    have hcomp := hC.connectedComponentIn_compl_eq_jordanInside hp₀
    have hsub := hB_conn.isPreconnected.subset_connectedComponentIn (hsub1 hp₀) hB_disj
    rwa [hcomp] at hsub
  have hBeq : f '' B = TauCeti.jordanInside (f '' S) := Subset.antisymm hsub2 hsub1
  have hReq : range f = TauCeti.filledHull (f '' S) := by
    have hunion : B ∪ S = univ := by
      ext z; simp only [B, S, mem_union, mem_ofPred_eq, mem_univ, iff_true,
        mem_ball_zero_iff, mem_sphere_zero_iff_norm]
      exact lt_or_eq_of_le (mem_closedBall_zero_iff.mp z.property)
    rw [← image_univ, ← hunion, image_union, hBeq, TauCeti.jordanInside_union_self]
  exact ⟨hC, hBeq, hReq, hBeq ▸ hC.isOpen_jordanInside⟩

/-- **2D Invariance of Domain in `ℂ`.** If `U ⊆ ℂ` is open and `f : ℂ → ℂ` is continuous and
injective on `U`, then `f '' U` is open in `ℂ`. -/
theorem isOpen_image_of_continuous_injective_plane {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : ContinuousOn f U) (hinj : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, hxU, rfl⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x hxU
  let r' := r / 2
  have hr'_pos : 0 < r' := half_pos hr_pos
  have hcb_sub : closedBall x r' ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  let g : closedBall (0 : ℂ) 1 → ℂ := fun z ↦ f (x + (r' : ℂ) * z.val)
  have hmap_mem : ∀ z : closedBall (0 : ℂ) 1, x + (r' : ℂ) * z.val ∈ closedBall x r' := fun z ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr'_pos.le]
    nlinarith [mem_closedBall_zero_iff.mp z.property]
  have hg_cont : Continuous g :=
    hf.comp_continuous (continuous_const.add (continuous_const.mul continuous_subtypeVal))
      fun z ↦ hcb_sub (hmap_mem z)
  have hg_inj : Injective g := fun z₁ z₂ h ↦ by
    have heq := hinj (hcb_sub (hmap_mem z₁)) (hcb_sub (hmap_mem z₂)) h
    have hr'C : (r' : ℂ) ≠ 0 := by exact_mod_cast hr'_pos.ne'
    exact Subtype.ext (mul_left_cancel₀ hr'C (add_left_cancel heq))
  obtain ⟨-, -, -, hopen⟩ := image_closedBall_eq_filledHull_of_continuous_injective hg_cont hg_inj
  refine ⟨g '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ ball (0 : ℂ) 1},
    by rintro _ ⟨z, -, rfl⟩; exact ⟨x + (r' : ℂ) * z.val, hcb_sub (hmap_mem z), rfl⟩,
    hopen, ⟨⟨0, mem_closedBall_self zero_le_one⟩, mem_ball_self one_pos, by simp [g]⟩⟩

/-! ### 2. Angle-Lift Jordan Curve Shortcutting -/

/-- The `1`-periodic parametrization `s ↦ e.symm (Circle.exp (2πs))` of a Jordan curve `P` from
`e : P ≃ₜ Circle`. -/
private noncomputable def jordanPeriodic {P : Set ℂ} (e : P ≃ₜ Circle) (s : ℝ) : ℂ :=
  (e.symm (Circle.exp (2 * π * s)) : ℂ)

private lemma continuous_jordanPeriodic {P : Set ℂ} (e : P ≃ₜ Circle) :
    Continuous (jordanPeriodic e) :=
  continuous_subtypeVal.comp (e.symm.continuous.comp
    (Circle.exp.continuous.comp (continuous_const.mul continuous_id)))

private lemma jordanPeriodic_mem {P : Set ℂ} (e : P ≃ₜ Circle) (s : ℝ) :
    jordanPeriodic e s ∈ P := (e.symm _).property

private lemma jordanPeriodic_add_int {P : Set ℂ} (e : P ≃ₜ Circle) (s : ℝ) (n : ℤ) :
    jordanPeriodic e (s + n) = jordanPeriodic e s := by
  simp only [jordanPeriodic]
  congr 2; apply Subtype.ext
  change Complex.exp (↑(2 * π * (s + n)) * Complex.I) = Complex.exp (↑(2 * π * s) * Complex.I)
  have harg : (↑(2 * π * (s + n)) * Complex.I : ℂ) =
      ↑(2 * π * s) * Complex.I + n * (2 * π * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma jordanPeriodic_add_one {P : Set ℂ} (e : P ≃ₜ Circle) (s : ℝ) :
    jordanPeriodic e (s + 1) = jordanPeriodic e s := by
  simpa using jordanPeriodic_add_int e s 1

private lemma jordanPeriodic_eq_iff {P : Set ℂ} (e : P ≃ₜ Circle) (s₁ s₂ : ℝ) :
    jordanPeriodic e s₁ = jordanPeriodic e s₂ ↔ ∃ n : ℤ, s₁ - s₂ = n := by
  constructor
  · intro h
    have hce : Complex.exp (↑(2 * π * s₁) * Complex.I) =
        Complex.exp (↑(2 * π * s₂) * Complex.I) :=
      congrArg Subtype.val (e.symm.injective (Subtype.ext h))
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hce
    refine ⟨n, ?_⟩
    have him := congrArg Complex.im hn
    have hcast : ∀ r : ℝ, (↑r * Complex.I : ℂ).im = r := fun r ↦ by simp
    have hrhs : (↑(2 * π * s₂) * Complex.I + ↑n * (2 * ↑π * Complex.I) : ℂ).im =
        2 * π * s₂ + n * (2 * π) := by
      have : (↑n * (2 * ↑π * Complex.I) : ℂ) = ↑((n : ℝ) * (2 * π)) * Complex.I := by
        push_cast; ring
      rw [Complex.add_im, this, hcast, hcast]
    rw [hcast, hrhs] at him
    have hpi : 0 < 2 * π := by positivity
    nlinarith
  · rintro ⟨n, hn⟩
    rw [show s₁ = s₂ + n by linarith, jordanPeriodic_add_int]

private lemma jordanPeriodic_image_Ico {P : Set ℂ} (e : P ≃ₜ Circle) (s₀ : ℝ) :
    jordanPeriodic e '' Ico s₀ (s₀ + 1) = P := by
  refine Subset.antisymm (by rintro _ ⟨s, -, rfl⟩; exact jordanPeriodic_mem e s) fun z hz ↦ ?_
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (e ⟨z, hz⟩)
  let r := θ / (2 * π)
  let n : ℤ := ⌊r - s₀⌋
  let s := r - n
  have hs_lo : s₀ ≤ s := by linarith [Int.floor_le (r - s₀)]
  have hs_hi : s < s₀ + 1 := by linarith [Int.lt_floor_add_one (r - s₀)]
  refine ⟨s, ⟨hs_lo, hs_hi⟩, ?_⟩
  rw [show jordanPeriodic e s = jordanPeriodic e r by
    rw [show r = s + n by dsimp only [s]; ring, jordanPeriodic_add_int]]
  change (e.symm (Circle.exp (2 * π * (θ / (2 * π)))) : ℂ) = z
  rw [mul_div_cancel₀ θ (by positivity), hθ]
  exact congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)

private lemma jordanPeriodic_injOn_Icc {P : Set ℂ} (e : P ≃ₜ Circle) {s₁ s₂ : ℝ}
    (hlt : s₂ - s₁ < 1) : InjOn (jordanPeriodic e) (Icc s₁ s₂) := by
  intro u hu v hv hEq
  obtain ⟨n, hn⟩ := (jordanPeriodic_eq_iff e u v).mp hEq
  have h1 : (-1 : ℤ) < n := by exact_mod_cast (by linarith [hu.1, hv.2] : (-1 : ℝ) < n)
  have h2 : n < (1 : ℤ) := by exact_mod_cast (by linarith [hu.2, hv.1] : (n : ℝ) < 1)
  have hn0 : n = 0 := by omega
  rw [hn0, Int.cast_zero] at hn; linarith

/-- **Single-arc Angle-Lift Shortcutting Lemma.** Given a planar Jordan curve `P` enclosing a point
`a ∈ jordanInside P` and a simple arc `γ : Path x y` avoiding `a`, there exists a Jordan curve
`P' ⊆ P ∪ range γ` still enclosing `a ∈ jordanInside P'` such that:
1. `P' ∩ range γ` is preconnected (hence empty, a singleton, or a single closed subarc of `γ`), and
2. for every set `S ⊆ ℂ` disjoint from `range γ` with `IsPreconnected (P ∩ S)`, either
   `P' ∩ S = P ∩ S` or `P' ∩ S = ∅` (so `IsPreconnected (P' ∩ S)` is preserved). -/
theorem exists_jordanCurve_shortcut_arc {P : Set ℂ} (hP : TauCeti.IsJordanCurve P)
    {a : ℂ} (ha : a ∈ TauCeti.jordanInside P)
    {x y : ℂ} (γ : Path x y) (hγ : Injective γ) (haγ : a ∉ range γ) :
    ∃ P' : Set ℂ,
      TauCeti.IsJordanCurve P' ∧
      P' ⊆ P ∪ range γ ∧
      a ∈ TauCeti.jordanInside P' ∧
      IsPreconnected (P' ∩ range γ) ∧
      ∀ S : Set ℂ, Disjoint S (range γ) → IsPreconnected (P ∩ S) →
        P' ∩ S = P ∩ S ∨ P' ∩ S = ∅ := by
  classical
  have ha' := TauCeti.mem_jordanInside_iff.mp ha
  by_cases hempty : (P ∩ range γ).Nonempty
  · obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hP
    let p : ℝ → ℂ := jordanPeriodic e
    have hp_cont : Continuous p := continuous_jordanPeriodic e
    have hp_ne : ∀ s : ℝ, p s - a ≠ 0 := fun s h ↦ ha'.2 (sub_eq_zero.mp h ▸ jordanPeriodic_mem e s)
    -- Global continuous log `L` of `p - a` on `ℝ`, with monodromy shift `k * 2πi`, `k ≠ 0`.
    obtain ⟨L, hLc, hLeq⟩ := exists_continuous_exp_eq_of_real (hp_cont.sub continuous_const) hp_ne
    have hLeq' : ∀ s : ℝ, Complex.exp (L s) = p s - a := fun s ↦ hLeq s
    have hshift_exp : ∀ s : ℝ, Complex.exp (L s) = Complex.exp (L (s + 1)) := fun s ↦ by
      rw [hLeq' s, hLeq' (s + 1)]; exact congrArg (· - a) (jordanPeriodic_add_one e s).symm
    obtain ⟨k, hk⟩ := TauCeti.exists_int_forall_eq_add_of_exp_eq hLc
      (hLc.comp (continuous_id.add continuous_const)) hshift_exp
    have hk' : ∀ s : ℝ, L (s + 1) = L s + k * (2 * π * Complex.I) := fun s ↦ hk s
    have hk_ne : k ≠ 0 := by
      intro hk0
      have hper : ∀ s : ℝ, L (s + 1) = L s := fun s ↦ by simpa [hk0] using hk' s
      have hper_int : ∀ (n : ℤ) (s : ℝ), L (s + n) = L s := fun n ↦ by
        refine Int.induction_on n (fun s ↦ by simp) (fun m ih s ↦ ?_) (fun m ih s ↦ ?_)
        · have : s + ((m : ℤ) + 1 : ℤ) = (s + (m : ℤ)) + 1 := by push_cast; ring
          rw [this, hper, ih]
        · have : s + (-(m : ℤ) - 1 : ℤ) + 1 = s + (-(m : ℤ) : ℤ) := by push_cast; ring
          rw [← hper, this, ih]
      have hlogP : TauCeti.HasContinuousLogOn (fun z ↦ z - a) P := by
        rw [TauCeti.hasContinuousLogOn_iff]
        let g : ℂ → ℂ := fun z ↦
          if hz : z ∈ P then
            L ((Classical.choose (Circle.exp_surjective (e ⟨z, hz⟩))) / (2 * π))
          else 0
        have hg_p : ∀ s : ℝ, g (p s) = L s := fun s ↦ by
          have hmem : p s ∈ P := jordanPeriodic_mem e s
          change (if hz : p s ∈ P then _ else 0) = L s
          simp only [hmem, ↓reduceDIte]
          set θ := Classical.choose (Circle.exp_surjective (e ⟨p s, hmem⟩))
          have hθ : Circle.exp θ = e ⟨p s, hmem⟩ :=
            Classical.choose_spec (Circle.exp_surjective (e ⟨p s, hmem⟩))
          have hp_eq : p (θ / (2 * π)) = p s := by
            change (e.symm (Circle.exp (2 * π * (θ / (2 * π)))) : ℂ) = p s
            rw [mul_div_cancel₀ θ (by positivity), hθ]
            exact congrArg Subtype.val (e.symm_apply_apply ⟨p s, hmem⟩)
          obtain ⟨n, hn⟩ := (jordanPeriodic_eq_iff e (θ / (2 * π)) s).mp hp_eq
          rw [show θ / (2 * π) = s + n by linarith, hper_int n s]
        refine ⟨g, ?_, fun z hz ↦ ?_⟩
        · rw [continuousOn_iff_continuous_domRestrict]
          let q : I → P := fun t ↦ ⟨p t.val, jordanPeriodic_mem e t.val⟩
          have hq_cont : Continuous q :=
            Continuous.subtype_mk (hp_cont.comp continuous_subtypeVal) _
          have hq_surj : Surjective q := fun ⟨z, hz⟩ ↦ by
            have hz' : z ∈ p '' Ico (0 : ℝ) 1 := by
              simpa only [zero_add] using (jordanPeriodic_image_Ico e 0).symm.subset hz
            obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz'
            exact ⟨⟨s, hs0, hs1.le⟩, rfl⟩
          have hq_quot : IsQuotientMap q :=
            (hq_cont.isClosedMap).isQuotientMap hq_cont hq_surj
          rw [hq_quot.continuous_iff]
          have hcomp : (P.domRestrict g) ∘ q = fun t : I ↦ L t.val := by
            ext t; exact hg_p t.val
          rw [hcomp]; exact hLc.comp continuous_subtypeVal
        · have hz' : z ∈ p '' Ico (0 : ℝ) 1 := by
            simpa only [zero_add] using (jordanPeriodic_image_Ico e 0).symm.subset hz
          obtain ⟨s, -, rfl⟩ := hz'
          rw [hg_p s, hLeq' s]
      exact (TauCeti.hasContinuousLogOn_sub_iff_notMem_filledHull hP.isClosed
        hP.isCompact.isBounded).mp hlogP ha'.1
    -- Continuous log `Φ` of `γ - a` on `range γ`.
    obtain ⟨Φ₀, hΦ₀c, hΦ₀eq⟩ := exists_continuous_exp_eq_of_unitInterval
      (γ.continuous.sub continuous_const) (fun t h ↦ haγ ⟨t, sub_eq_zero.mp h⟩)
    let eγ : I ≃ₜ range γ := homeomorphRangeOfCompact γ.continuous hγ
    let Φ : range γ → ℂ := fun z ↦ Φ₀ (eγ.symm z)
    have hΦc : Continuous Φ := hΦ₀c.comp eγ.symm.continuous
    have hΦeq : ∀ z : range γ, Complex.exp (Φ z) = (z : ℂ) - a := fun z ↦ by
      have h1 : Complex.exp (Φ₀ (eγ.symm z)) = γ (eγ.symm z) - a := hΦ₀eq (eγ.symm z)
      have h2 : γ (eγ.symm z) = z.val := congrArg Subtype.val (eγ.apply_symm_apply z)
      rwa [h2] at h1
    -- Closed set `K = p ⁻¹' range γ` and locally constant `dK(s) = L s - Φ (p s)` on `K`.
    let K : Set ℝ := p ⁻¹' range γ
    have hK_closed : IsClosed K := (isCompact_range γ.continuous).isClosed.preimage hp_cont
    have hK_per : ∀ s : ℝ, s + 1 ∈ K ↔ s ∈ K := fun s ↦ by
      change jordanPeriodic e (s + 1) ∈ range γ ↔ jordanPeriodic e s ∈ range γ
      rw [jordanPeriodic_add_one]
    let dK : K → ℂ := fun s ↦ L s.val - Φ ⟨p s.val, s.property⟩
    have hdKc : Continuous dK :=
      (hLc.comp continuous_subtypeVal).sub
        (hΦc.comp (Continuous.subtype_mk (hp_cont.comp continuous_subtypeVal) _))
    have hdK_exp : ∀ s : K, Complex.exp (dK s) = 1 := fun s ↦ by
      rw [Complex.exp_sub, hLeq' s.val, hΦeq ⟨p s.val, s.property⟩, div_self (hp_ne s.val)]
    have hdK_shift : ∀ (s : ℝ) (hs : s ∈ K),
        dK ⟨s + 1, (hK_per s).mpr hs⟩ = dK ⟨s, hs⟩ + k * (2 * π * Complex.I) := fun s hs ↦ by
      have hpeq : (⟨p (s + 1), (hK_per s).mpr hs⟩ : range γ) = ⟨p s, hs⟩ :=
        Subtype.ext (jordanPeriodic_add_one e s)
      dsimp only [dK]; rw [hk' s, hpeq]; ring
    have hdK_loc : ∀ s : K, ∃ δ > 0, ∀ t : K, |t.val - s.val| < δ → dK t = dK s := fun s ↦ by
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hdKc.continuousAt π Real.pi_pos
      refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
      have hdist : ‖dK t - dK s‖ < π := by
        simpa [Subtype.dist_eq, Real.dist_eq, Complex.dist_eq] using hδ ht
      have hexp : Complex.exp (dK t - dK s) = 1 := by
        rw [Complex.exp_sub, hdK_exp t, hdK_exp s, div_one]
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
      have him : |(dK t - dK s).im| ≤ ‖dK t - dK s‖ := Complex.abs_im_le_norm _
      have hval : (dK t - dK s).im = 2 * π * m := by rw [hm]; simp [mul_comm]
      have hm0 : m = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs (by exact_mod_cast hne)
        rw [hval, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at him
        nlinarith [Real.pi_pos]
      exact sub_eq_zero.mp (by rw [hm, hm0]; simp)
    obtain ⟨z₀, hz₀P, hz₀γ⟩ := hempty
    have hz₀' : z₀ ∈ p '' Ico (0 : ℝ) 1 := by
      simpa only [zero_add] using (jordanPeriodic_image_Ico e 0).symm.subset hz₀P
    obtain ⟨s₀, -, hs₀eq⟩ := hz₀'
    have hs₀K : s₀ ∈ K := by change p s₀ ∈ range γ; rwa [hs₀eq]
    -- Maximize `s ∈ [s₀, s₀ + 1] ∩ K` with `dK s = dK s₀`.
    let A : Set ℝ := {s | s ∈ Icc s₀ (s₀ + 1) ∧ ∃ hs : s ∈ K, dK ⟨s, hs⟩ = dK ⟨s₀, hs₀K⟩}
    have hA_ne : A.Nonempty := ⟨s₀, ⟨le_rfl, by linarith⟩, hs₀K, rfl⟩
    have hA_bdd : BddAbove A := ⟨s₀ + 1, fun s hs ↦ hs.1.2⟩
    have hA_closed : IsClosed A := by
      rw [← closure_subset_iff_isClosed]
      intro s hs
      have hA_sub : A ⊆ Icc s₀ (s₀ + 1) ∩ K := fun t ht ↦ ⟨ht.1, ht.2.1⟩
      have hIK : s ∈ Icc s₀ (s₀ + 1) ∩ K :=
        (isClosed_Icc.inter hK_closed).closure_subset (closure_mono hA_sub hs)
      obtain ⟨δ, hδ_pos, hδ⟩ := hdK_loc ⟨s, hIK.2⟩
      obtain ⟨t, htA, hts⟩ := Metric.mem_closure_iff.mp hs δ hδ_pos
      have hdt : dK ⟨t, htA.2.1⟩ = dK ⟨s, hIK.2⟩ :=
        hδ ⟨t, htA.2.1⟩ (by rwa [Real.dist_eq, abs_sub_comm] at hts)
      exact ⟨hIK.1, hIK.2, hdt.symm.trans htA.2.2⟩
    let s₁ := sSup A
    have hs₁A : s₁ ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
    have hs₁K : s₁ ∈ K := hs₁A.2.1
    have hs₁_lt : s₁ < s₀ + 1 := lt_of_le_of_ne hs₁A.1.2 fun hEq ↦ by
      have hd := hs₁A.2.2
      have hEq' : (⟨s₁, hs₁K⟩ : K) = ⟨s₀ + 1, (hK_per s₀).mpr hs₀K⟩ := Subtype.ext hEq
      rw [hEq', hdK_shift s₀ hs₀K] at hd
      have hzero : (k : ℂ) * (2 * π * Complex.I) = 0 := by linear_combination hd
      rcases mul_eq_zero.mp hzero with hk'' | hpi
      · exact hk_ne (by exact_mod_cast hk'')
      · rcases mul_eq_zero.mp hpi with h2pi | hI
        · exact (by positivity : (0 : ℝ) < 2 * π).ne' (by exact_mod_cast h2pi)
        · exact Complex.I_ne_zero hI
    -- Minimize `s ∈ (s₁, s₀ + 1] ∩ K`.
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hdK_loc ⟨s₁, hs₁K⟩
    let B : Set ℝ := Ioc s₁ (s₀ + 1) ∩ K
    have hB_ne : B.Nonempty := ⟨s₀ + 1, ⟨hs₁_lt, le_rfl⟩, (hK_per s₀).mpr hs₀K⟩
    have hB_ge : ∀ s ∈ B, s₁ + δ₁ ≤ s := fun s ⟨⟨hgt, hle⟩, hsK⟩ ↦ by
      by_contra hlt; push Not at hlt
      have hdist : |s - s₁| < δ₁ := by rw [abs_of_pos (sub_pos.mpr hgt)]; linarith
      have hsA : s ∈ A :=
        ⟨⟨le_trans hs₁A.1.1 hgt.le, hle⟩, hsK, (hδ₁ ⟨s, hsK⟩ hdist).trans hs₁A.2.2⟩
      exact hgt.not_ge (le_csSup hA_bdd hsA)
    have hB_bdd : BddBelow B := ⟨s₁ + δ₁, hB_ge⟩
    have hB_closed : IsClosed B := by
      have hBeq : B = Icc (s₁ + δ₁) (s₀ + 1) ∩ K := by
        ext s; exact ⟨fun hs ↦ ⟨⟨hB_ge s hs, hs.1.2⟩, hs.2⟩,
          fun ⟨⟨h1, h2⟩, hsK⟩ ↦ ⟨⟨by linarith, h2⟩, hsK⟩⟩
      rw [hBeq]; exact isClosed_Icc.inter hK_closed
    let s₂ := sInf B
    have hs₂B : s₂ ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
    have hs₁₂ : s₁ < s₂ := hs₂B.1.1
    have hs₂K : s₂ ∈ K := hs₂B.2
    have hd_ne : dK ⟨s₂, hs₂K⟩ ≠ dK ⟨s₁, hs₁K⟩ := fun hEq ↦ by
      have hs₂A : s₂ ∈ A := ⟨⟨le_trans hs₁A.1.1 hs₁₂.le, hs₂B.1.2⟩, hs₂K, hEq.trans hs₁A.2.2⟩
      exact hs₁₂.not_ge (le_csSup hA_bdd hs₂A)
    have hIoo_disj : Disjoint (p '' Ioo s₁ s₂) (range γ) := by
      rw [disjoint_left]
      rintro _ ⟨s, ⟨h1, h2⟩, rfl⟩ hsγ
      exact h2.not_ge (csInf_le hB_bdd ⟨⟨h1, le_trans h2.le hs₂B.1.2⟩, hsγ⟩)
    -- Case split: `s₂ - s₁ = 1` (already singleton) vs `0 < s₂ - s₁ < 1` (genuine shortcut).
    rcases eq_or_lt_of_le (show s₂ - s₁ ≤ 1 by linarith [hs₁A.1.1, hs₂B.1.2]) with
      hdiff_eq | hdiff_lt
    · have hinter_eq : P ∩ range γ = {p s₁} := by
        refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨jordanPeriodic_mem e s₁, hs₁K⟩)
        rintro z ⟨hzP, hzγ⟩
        obtain ⟨s, ⟨h1, h2⟩, rfl⟩ := (jordanPeriodic_image_Ico e s₁).symm.subset hzP
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact mem_singleton _
        · exact (disjoint_left.mp hIoo_disj ⟨s, ⟨hlt, by linarith⟩, rfl⟩ hzγ).elim
      exact ⟨P, hP, subset_union_left, ha, hinter_eq ▸ isPreconnected_singleton,
        fun _ _ _ ↦ Or.inl rfl⟩
    · have hp_ne12 : p s₁ ≠ p s₂ := fun h ↦ hs₁₂.ne ((jordanPeriodic_injOn_Icc e hdiff_lt)
        (left_mem_Icc.mpr hs₁₂.le) (right_mem_Icc.mpr hs₁₂.le) h)
      let t₁ : I := eγ.symm ⟨p s₁, hs₁K⟩
      let t₂ : I := eγ.symm ⟨p s₂, hs₂K⟩
      have ht₁ : γ t₁ = p s₁ := congrArg Subtype.val (eγ.apply_symm_apply ⟨p s₁, hs₁K⟩)
      have ht₂ : γ t₂ = p s₂ := congrArg Subtype.val (eγ.apply_symm_apply ⟨p s₂, hs₂K⟩)
      have ht_ne : t₁ ≠ t₂ := fun h ↦ hp_ne12 (by rw [← ht₁, ← ht₂, h])
      let α : Path (p s₁) (p s₂) :=
        { toFun := fun t ↦ p (s₁ + (t : ℝ) * (s₂ - s₁))
          continuous_toFun := hp_cont.comp (continuous_const.add
            (continuous_subtypeVal.mul continuous_const))
          source' := by simp
          target' := by simp }
      have hα_inj : Injective α := fun u v h ↦ by
        have hEq := jordanPeriodic_injOn_Icc e hdiff_lt
          ⟨by nlinarith [u.property.1], by nlinarith [u.property.2]⟩
          ⟨by nlinarith [v.property.1], by nlinarith [v.property.2]⟩ h
        exact Subtype.ext (mul_right_cancel₀ (sub_pos.mpr hs₁₂).ne' (add_left_cancel hEq))
      have hα_range : range α = p '' Icc s₁ s₂ := by
        ext z; constructor
        · rintro ⟨t, rfl⟩
          exact ⟨s₁ + (t : ℝ) * (s₂ -
              s₁), ⟨by nlinarith [t.property.1], by nlinarith [t.property.2]⟩, rfl⟩
        · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
          have hpos : 0 < s₂ - s₁ := sub_pos.mpr hs₁₂
          refine ⟨⟨(s - s₁) / (s₂ - s₁), div_nonneg (by linarith) hpos.le,
            (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
          change p (s₁ + (s - s₁) / (s₂ - s₁) * (s₂ - s₁)) = p s
          rw [div_mul_cancel₀ _ hpos.ne', add_sub_cancel]
      let β : Path (p s₁) (p s₂) := Path.cast (γ.subpath t₁ t₂) (Eq.symm ht₁) (Eq.symm ht₂)
      have hβ_inj : Injective β := (Path.injective_subpath_iff hγ t₁ t₂).mpr ht_ne
      have hβ_sub : range β ⊆ range γ := by rintro _ ⟨t, rfl⟩; exact mem_range_self _
      have hα_inter_γ : range α ∩ range γ = {p s₁, p s₂} := by
        refine Subset.antisymm ?_ (by
          rintro z (rfl | rfl)
          · exact ⟨α.source_mem_range, hs₁K⟩
          · exact ⟨α.target_mem_range, hs₂K⟩)
        rintro z ⟨hzα, hzγ⟩
        rw [hα_range] at hzα
        obtain ⟨s, ⟨h1, h2⟩, rfl⟩ := hzα
        rcases eq_or_lt_of_le h1 with rfl | h1'
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le h2 with rfl | h2'
          · exact Or.inr rfl
          · exact (disjoint_left.mp hIoo_disj ⟨s, ⟨h1', h2'⟩, rfl⟩ hzγ).elim
      have hmeet : range α ∩ range β = {p s₁, p s₂} := by
        refine Subset.antisymm ((inter_subset_inter_right _ hβ_sub).trans hα_inter_γ.subset) ?_
        rintro z (rfl | rfl)
        · exact ⟨α.source_mem_range, β.source_mem_range⟩
        · exact ⟨α.target_mem_range, β.target_mem_range⟩
      let P' : Set ℂ := range α ∪ range β
      have hP' : TauCeti.IsJordanCurve P' :=
        TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hα_inj hβ_inj hmeet
      have hP'_sub : P' ⊆ P ∪ range γ := union_subset_union
        (by rw [hα_range]; rintro _ ⟨s, -, rfl⟩; exact jordanPeriodic_mem e s) hβ_sub
      have ha_notP' : a ∉ P' := fun h ↦ (hP'_sub h).elim ha'.2 haγ
      have ha_fill : a ∈ TauCeti.filledHull P' := by
        by_contra hnot
        obtain ⟨H, hHc, hHeq⟩ := TauCeti.hasContinuousLogOn_iff.mp
          ((TauCeti.hasContinuousLogOn_sub_iff_notMem_filledHull hP'.isClosed
            hP'.isCompact.isBounded).mpr hnot)
        let u₁ : I → ℂ := fun t ↦ H (α t) - L (s₁ + (t : ℝ) * (s₂ - s₁))
        have hu₁c : Continuous u₁ :=
          (hHc.comp_continuous α.continuous fun t ↦ Or.inl (mem_range_self t)).sub
            (hLc.comp (continuous_const.add (continuous_subtypeVal.mul continuous_const)))
        have hEq1 : u₁ 0 = u₁ 1 :=
          TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one (isPreconnected_range hu₁c)
            (by
              rintro _ ⟨t, rfl⟩
              rw [Complex.exp_sub, hHeq (α t) (Or.inl (mem_range_self t)), hLeq']
              exact div_self (hp_ne _))
            (mem_range_self 0) (mem_range_self 1)
        simp only [u₁, α.source, α.target, Set.Icc.coe_zero, Set.Icc.coe_one, zero_mul, add_zero,
          one_mul, add_sub_cancel] at hEq1
        let u₂ : I → ℂ := fun t ↦ H (β t) - Φ ⟨β t, hβ_sub (mem_range_self t)⟩
        have hu₂c : Continuous u₂ :=
          (hHc.comp_continuous β.continuous fun t ↦ Or.inr (mem_range_self t)).sub
            (hΦc.comp (Continuous.subtype_mk β.continuous _))
        have hEq2 : u₂ 0 = u₂ 1 :=
          TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one (isPreconnected_range hu₂c)
            (by
              rintro _ ⟨t, rfl⟩
              rw [Complex.exp_sub, hHeq (β t) (Or.inr (mem_range_self t)), hΦeq]
              exact div_self fun h0 ↦ haγ (sub_eq_zero.mp h0 ▸ hβ_sub (mem_range_self t)))
            (mem_range_self 0) (mem_range_self 1)
        have hβ0 : (⟨β 0, hβ_sub (mem_range_self 0)⟩ : range γ) = ⟨p s₁, hs₁K⟩ :=
          Subtype.ext β.source
        have hβ1 : (⟨β 1, hβ_sub (mem_range_self 1)⟩ : range γ) = ⟨p s₂, hs₂K⟩ :=
          Subtype.ext β.target
        simp only [u₂] at hEq2
        rw [hβ0, hβ1, β.source, β.target] at hEq2
        exact hd_ne (by dsimp only [dK]; linear_combination hEq1 - hEq2)
      have hP'_inter_γ : P' ∩ range γ = range β := by
        rw [union_inter_distrib_right, hα_inter_γ, inter_eq_left.mpr hβ_sub, union_eq_right]
        rintro z (rfl | rfl)
        · exact β.source_mem_range
        · exact β.target_mem_range
      refine ⟨P', hP', hP'_sub, TauCeti.mem_jordanInside_iff.mpr ⟨ha_fill, ha_notP'⟩,
        hP'_inter_γ ▸ isPreconnected_range β.continuous, fun S hSdisj hPS ↦ ?_⟩
      let C₁ : Set ℂ := p '' Icc s₁ s₂
      let C₂ : Set ℂ := p '' Icc s₂ (s₁ + 1)
      have hC₁_closed : IsClosed C₁ := (isCompact_Icc.image hp_cont).isClosed
      have hC₂_closed : IsClosed C₂ := (isCompact_Icc.image hp_cont).isClosed
      have hP_cov : P ⊆ C₁ ∪ C₂ := fun z hz ↦ by
        obtain ⟨s, ⟨h1, h2⟩, rfl⟩ := (jordanPeriodic_image_Ico e s₁).symm.subset hz
        rcases le_total s s₂ with hle | hge
        · exact Or.inl ⟨s, ⟨h1, hle⟩, rfl⟩
        · exact Or.inr ⟨s, ⟨hge, h2.le⟩, rfl⟩
      have hC₁C₂_disj : Disjoint (P ∩ S) (C₁ ∩ C₂) := by
        rw [disjoint_left]
        rintro z ⟨-, hzS⟩ ⟨⟨u, hu, rfl⟩, ⟨v, hv, hEq⟩⟩
        obtain ⟨n, hn⟩ := (jordanPeriodic_eq_iff e u v).mp hEq.symm
        have h1 : (-1 : ℤ) ≤ n := by exact_mod_cast (by linarith [hu.1, hv.2] : (-1 : ℝ) ≤ n)
        have h2 : n ≤ (0 : ℤ) := by exact_mod_cast (by linarith [hu.2, hv.1] : (n : ℝ) ≤ 0)
        rcases (show n = 0 ∨ n = -1 by omega) with rfl | rfl
        · have huv : u = v := by simp only [Int.cast_zero] at hn; linarith
          exact disjoint_left.mp hSdisj hzS (le_antisymm hu.2 (huv ▸ hv.1) ▸ hs₂K)
        · have hu1 : u = s₁ := by
            simp only [Int.cast_neg, Int.cast_one] at hn; linarith [hu.1, hv.2]
          exact disjoint_left.mp hSdisj hzS (hu1 ▸ hs₁K)
      have hsplit : P ∩ S ⊆ C₁ ∨ P ∩ S ⊆ C₂ := by
        by_contra hnot; push Not at hnot
        obtain ⟨z₁, hz₁PS, hz₁not⟩ := not_subset.mp hnot.1
        obtain ⟨z₂, hz₂PS, hz₂not⟩ := not_subset.mp hnot.2
        have hsub : P ∩ S ⊆ C₁ᶜ ∪ C₂ᶜ := fun z hz ↦ by
          by_contra hmem
          simp only [mem_union, mem_compl_iff, not_or, not_not] at hmem
          exact disjoint_left.mp hC₁C₂_disj hz hmem
        obtain ⟨z, hzPS, hz1, hz2⟩ := hPS C₁ᶜ C₂ᶜ hC₁_closed.isOpen_compl hC₂_closed.isOpen_compl
          hsub ⟨z₁, hz₁PS, hz₁not⟩ ⟨z₂, hz₂PS, hz₂not⟩
        exact (hP_cov hzPS.1).elim hz1 hz2
      have hP'S : P' ∩ S = C₁ ∩ S := by
        rw [union_inter_distrib_right, hα_range,
          (hSdisj.mono_right hβ_sub).symm.inter_eq, union_empty]
      rcases hsplit with hsub1 | hsub2
      · left; rw [hP'S]
        refine Subset.antisymm ?_ (fun _ hz ↦ ⟨hsub1 hz, hz.2⟩)
        rintro _ ⟨⟨s, _, rfl⟩, hzS⟩; exact ⟨jordanPeriodic_mem e s, hzS⟩
      · right; rw [hP'S]
        ext z; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hz1 hzS
        have hzP : z ∈ P := by rcases hz1 with ⟨s, -, rfl⟩; exact jordanPeriodic_mem e s
        exact disjoint_left.mp hC₁C₂_disj ⟨hzP, hzS⟩ ⟨hz1, hsub2 ⟨hzP, hzS⟩⟩
  · refine ⟨P, hP, subset_union_left, ha, ?_, fun _ _ _ ↦ Or.inl rfl⟩
    rw [not_nonempty_iff_eq_empty.mp hempty]; exact isPreconnected_empty

/-- **Iterated Angle-Lift Shortcutting Lemma.** Given a Jordan curve `P` enclosing `a` and finitely
many pairwise-disjoint compact simple arcs `γ 0, ..., γ (M - 1)` avoiding `a`, there exists a
Jordan curve `P' ⊆ P ∪ ⋃ i, range (γ i)` still enclosing `a` such that `P' ∩ range (γ i)` is
preconnected for every `i`. -/
theorem exists_jordanCurve_shortcut_arcs {M : ℕ}
    {P : Set ℂ} (hP : TauCeti.IsJordanCurve P) {a : ℂ} (ha : a ∈ TauCeti.jordanInside P)
    (src dst : Fin M → ℂ) (γ : ∀ i : Fin M, Path (src i) (dst i))
    (hγ_inj : ∀ i, Injective (γ i))
    (hγ_ne : ∀ i, a ∉ range (γ i))
    (hγ_disj : Pairwise fun i j ↦ Disjoint (range (γ i)) (range (γ j))) :
    ∃ P' : Set ℂ,
      TauCeti.IsJordanCurve P' ∧
      P' ⊆ P ∪ ⋃ i : Fin M, range (γ i) ∧
      a ∈ TauCeti.jordanInside P' ∧
      ∀ i : Fin M, IsPreconnected (P' ∩ range (γ i)) := by
  have hstep : ∀ n : ℕ, n ≤ M →
      ∃ Pn : Set ℂ,
        TauCeti.IsJordanCurve Pn ∧
        Pn ⊆ P ∪ ⋃ i : Fin M, range (γ i) ∧
        a ∈ TauCeti.jordanInside Pn ∧
        ∀ i : Fin M, i.val < n → IsPreconnected (Pn ∩ range (γ i)) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨P, hP, subset_union_left, ha, fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ m ih =>
      intro hm
      obtain ⟨Pm, hPm, hPm_sub, ham, hPm_pre⟩ := ih (Nat.le_of_succ_le hm)
      let im : Fin M := ⟨m, hm⟩
      obtain ⟨P', hP', hP'_sub, ha', hP'_im, hP'_keep⟩ :=
        exists_jordanCurve_shortcut_arc hPm ham (γ im) (hγ_inj im) (hγ_ne im)
      refine ⟨P', hP', hP'_sub.trans (union_subset hPm_sub
        (subset_union_of_subset_right (subset_iUnion (fun i ↦ range (γ i)) im) _)), ha',
        fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · have hne : i ≠ im := fun h ↦ hlt.ne (congrArg Fin.val h)
        rcases hP'_keep (range (γ i)) (hγ_disj hne) (hPm_pre i hlt) with hEq | hEmpty
        · rw [hEq]; exact hPm_pre i hlt
        · rw [hEmpty]; exact isPreconnected_empty
      · have hieq : i = im := Fin.ext heq
        subst hieq; exact hP'_im
  obtain ⟨P', hP', hsub, ha', hpre⟩ := hstep M le_rfl
  exact ⟨P', hP', hsub, ha', fun i ↦ hpre i i.isLt⟩

/-- Merging a finite list of closed subintervals of `I` into pairwise-disjoint closed subintervals
with the same union. -/
private lemma exists_pairwise_disjoint_Icc_list (L : List (I × I)) (hL : ∀ p ∈ L, p.1 ≤ p.2) :
    ∃ L' : List (I × I),
      (∀ p ∈ L', p.1 ≤ p.2) ∧
      L'.Pairwise (fun p q ↦ Disjoint (Icc p.1 p.2) (Icc q.1 q.2)) ∧
      (⋃ p ∈ L', Icc p.1 p.2) = ⋃ p ∈ L, Icc p.1 p.2 := by
  induction L with
  | nil => exact ⟨[], by simp, List.Pairwise.nil, by simp⟩
  | cons x xs ih =>
    obtain ⟨L', hL'le, hL'pw, hL'un⟩ := ih (fun p hp ↦ hL p (List.mem_cons_of_mem _ hp))
    have hx : x.1 ≤ x.2 := hL x List.mem_cons_self
    have hinsert : ∀ (a b : I) (hab : a ≤ b) (M : List (I × I)),
        (∀ p ∈ M, p.1 ≤ p.2) →
        M.Pairwise (fun p q ↦ Disjoint (Icc p.1 p.2) (Icc q.1 q.2)) →
        ∃ M' : List (I × I),
          (∀ p ∈ M', p.1 ≤ p.2) ∧
          M'.Pairwise (fun p q ↦ Disjoint (Icc p.1 p.2) (Icc q.1 q.2)) ∧
          (⋃ p ∈ M', Icc p.1 p.2) = Icc a b ∪ ⋃ p ∈ M, Icc p.1 p.2 := by
      intro a b hab M
      induction M generalizing a b with
      | nil =>
        intro _ _
        exact ⟨[(a, b)], by simpa using hab, List.pairwise_singleton _ _, by simp⟩
      | cons y ys ihy =>
        intro hMle hMpw
        have hy : y.1 ≤ y.2 := hMle y List.mem_cons_self
        have hys_le : ∀ p ∈ ys, p.1 ≤ p.2 := fun p hp ↦ hMle p (List.mem_cons_of_mem _ hp)
        have ⟨hy_disj, hys_pw⟩ := List.pairwise_cons.mp hMpw
        by_cases hdisj : Disjoint (Icc a b) (Icc y.1 y.2)
        · obtain ⟨M', hM'le, hM'pw, hM'un⟩ := ihy a b hab hys_le hys_pw
          refine ⟨y :: M', fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hy) (hM'le p),
            List.pairwise_cons.mpr ⟨fun q hq ↦ ?_, hM'pw⟩, ?_⟩
          · rw [disjoint_left]; intro t hty htq
            have htmem : t ∈ Icc a b ∪ ⋃ p ∈ ys, Icc p.1 p.2 :=
              hM'un ▸ mem_iUnion₂.mpr ⟨q, hq, htq⟩
            rcases htmem with htab | htys
            · exact disjoint_left.mp hdisj htab hty
            · obtain ⟨p, hp, htp⟩ := mem_iUnion₂.mp htys
              exact disjoint_left.mp (hy_disj p hp) hty htp
          · simp only [List.mem_cons, iUnion_iUnion_eq_or_left, hM'un]
            ext t; simp [or_left_comm]
        · obtain ⟨t₀, ht₀ab, ht₀y⟩ := Set.not_disjoint_iff.mp hdisj
          have hmin_le : min a y.1 ≤ max b y.2 :=
            le_trans (min_le_left _ _) (le_trans hab (le_max_left _ _))
          have hunion_eq : Icc (min a y.1) (max b y.2) = Icc a b ∪ Icc y.1 y.2 := by
            ext t; simp only [mem_Icc, mem_union, min_le_iff, le_max_iff]
            constructor
            · rintro ⟨h1 | h1, h2 | h2⟩
              · exact Or.inl ⟨h1, h2⟩
              · rcases le_total t b with htb | hbt
                · exact Or.inl ⟨h1, htb⟩
                · exact Or.inr ⟨le_trans ht₀y.1 (le_trans ht₀ab.2 hbt), h2⟩
              · rcases le_total t y.2 with hty | hyt
                · exact Or.inr ⟨h1, hty⟩
                · exact Or.inl ⟨le_trans ht₀ab.1 (le_trans ht₀y.2 hyt), h2⟩
              · exact Or.inr ⟨h1, h2⟩
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact ⟨Or.inl h1, Or.inl h2⟩
              · exact ⟨Or.inr h1, Or.inr h2⟩
          obtain ⟨M', hM'le, hM'pw, hM'un⟩ := ihy (min a y.1) (max b y.2) hmin_le hys_le hys_pw
          refine ⟨M', hM'le, hM'pw, ?_⟩
          rw [hM'un, hunion_eq]
          simp only [List.mem_cons, iUnion_iUnion_eq_or_left, union_assoc]
    obtain ⟨M', hM'le, hM'pw, hM'un⟩ := hinsert x.1 x.2 hx L' hL'le hL'pw
    exact ⟨M', hM'le, hM'pw, by rw [hM'un, hL'un]; simp⟩

/-- **Finite Excursion Cover Lemma.** Given a continuous map `γ : I → X`, a closed set `K ⊆ X`,
and an open set `W ⊆ X` with `K ⊆ W`, there exist finitely many pairwise-disjoint nondegenerate
closed subintervals `Icc (a i) (b i) ⊆ I` (`a i < b i`) whose images under `γ` lie inside `W`
and whose union covers `γ ⁻¹' K`. -/
theorem exists_disjoint_subarcs_covering_compact {X : Type*} [TopologicalSpace X]
    {γ : I → X} (hγ : Continuous γ) {K W : Set X} (hK : IsClosed K) (hW : IsOpen W)
    (hKW : K ⊆ W) :
    ∃ (n : ℕ) (a b : Fin n → I),
      (∀ i, a i < b i) ∧
      Pairwise (fun i j ↦ Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) ∧
      (∀ i, γ '' Icc (a i) (b i) ⊆ W) ∧
      γ ⁻¹' K ⊆ ⋃ i : Fin n, Icc (a i) (b i) := by
  classical
  have hcomp : IsCompact (γ ⁻¹' K) := (hK.preimage hγ).isCompact
  have hopen : IsOpen (γ ⁻¹' W) := hW.preimage hγ
  have hloc : ∀ t ∈ γ ⁻¹' K, ∃ a b : I, a < b ∧ Icc a b ⊆ γ ⁻¹' W ∧
      ∃ U : Set I, IsOpen U ∧ t ∈ U ∧ U ⊆ Icc a b := by
    intro t ht
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen t (preimage_mono hKW ht)
    let δ' := min (δ / 2) (1 / 4)
    have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (by norm_num)
    let a : I := ⟨max 0 (t.val -
        δ'), le_max_left _ _, max_le zero_le_one (by linarith [t.property.2])⟩
    let b : I := ⟨min 1 (t.val +
        δ'), le_min zero_le_one (by linarith [t.property.1]), min_le_left _ _⟩
    have hab : a < b := by
      change (a : ℝ) < (b : ℝ)
      have h1 : (t : ℝ) ≤ 1 := t.property.2; have h0 : (0 : ℝ) ≤ t := t.property.1
      have hδle : δ' ≤ 1 / 4 := min_le_right _ _
      simp only [a, b]
      rcases le_total (t : ℝ) (1 / 2) with hhalf | hhalf
      · rw [min_eq_right (by linarith)]; exact max_lt (by linarith) (by linarith)
      · rw [max_eq_right (by linarith)]; exact lt_min (by linarith) (by linarith)
    refine ⟨a, b, hab, fun s hs ↦ hδ (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have hδlt : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
      have hs1 : (a : ℝ) ≤ s.val := hs.1
      have hs2 : s.val ≤ (b : ℝ) := hs.2
      exact ⟨by linarith [le_trans (le_max_right (0 : ℝ) (t.val - δ')) hs1],
        by linarith [le_trans hs2 (min_le_right (1 : ℝ) (t.val + δ'))]⟩),
      Metric.ball t δ', Metric.isOpen_ball, Metric.mem_ball_self hδ'_pos, fun s hs ↦ ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hs
    exact ⟨max_le s.property.1 (by linarith), le_min s.property.2 (by linarith)⟩
  choose a₀ b₀ hab₀ hIcc₀ U₀ hU₀o htU₀ hU₀sub using hloc
  obtain ⟨F, hFsub, hFfin, hFcov⟩ := hcomp.elim_finite_subcover_image
    (c := fun t : I ↦ if ht : t ∈ γ ⁻¹' K then U₀ t ht else ∅)
    (fun t ht ↦ by simp only [ht, ↓reduceDIte]; exact hU₀o t ht)
    (fun t ht ↦ mem_iUnion₂.mpr ⟨t, ht, by simp only [ht, ↓reduceDIte]; exact htU₀ t ht⟩)
  let raw : List (I × I) := hFfin.toFinset.toList.pmap
    (fun t (ht : t ∈ γ ⁻¹' K) ↦ (a₀ t ht, b₀ t ht))
    (fun t ht ↦ hFsub (hFfin.mem_toFinset.mp (Finset.mem_toList.mp ht)))
  have hraw_lt : ∀ p ∈ raw, p.1 < p.2 := fun p hp ↦ by
    rcases List.mem_pmap.mp hp with ⟨t, -, rfl⟩; exact hab₀ t _
  have hraw_sub : ∀ p ∈ raw, Icc p.1 p.2 ⊆ γ ⁻¹' W := fun p hp ↦ by
    rcases List.mem_pmap.mp hp with ⟨t, -, rfl⟩; exact hIcc₀ t _
  have hraw_cov : γ ⁻¹' K ⊆ ⋃ p ∈ raw, Icc p.1 p.2 := fun s hs ↦ by
    obtain ⟨t, htF, hst⟩ := mem_iUnion₂.mp (hFcov hs)
    have htK : t ∈ γ ⁻¹' K := hFsub htF
    simp only [htK, ↓reduceDIte] at hst
    exact mem_iUnion₂.mpr ⟨(a₀ t htK, b₀ t htK),
      List.mem_pmap.mpr ⟨t, Finset.mem_toList.mpr (hFfin.mem_toFinset.mpr htF), rfl⟩,
      hU₀sub t htK hst⟩
  obtain ⟨L', hL'le, hL'pw, hL'un⟩ :=
    exists_pairwise_disjoint_Icc_list raw (fun p hp ↦ (hraw_lt p hp).le)
  have hL'_lt : ∀ p ∈ L', p.1 < p.2 := fun p hp ↦ by
    obtain ⟨q, hq, hp1q⟩ := mem_iUnion₂.mp
      (hL'un ▸ mem_iUnion₂.mpr ⟨p, hp, left_mem_Icc.mpr (hL'le p hp)⟩)
    -- `Icc q.1 q.2` is connected and covered by the pairwise-disjoint closed intervals `L'`.
    have hq_sub : Icc q.1 q.2 ⊆ Icc p.1 p.2 := by
      have hq_cov : Icc q.1 q.2 ⊆ ⋃ r ∈ L', Icc r.1 r.2 :=
        fun x hx ↦ hL'un.symm.subset (mem_iUnion₂.mpr ⟨q, hq, hx⟩)
      let rest : Set I := ⋃ r ∈ (L'.filter (· ≠ p)).toFinset, Icc r.1 r.2
      have hrest_closed : IsClosed rest :=
        isClosed_biUnion_finset fun _ _ ↦ isClosed_Icc
      have hdisj_pr : Disjoint (Icc p.1 p.2) rest := by
        rw [disjoint_left]; intro x hxp hxrest
        obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp hxrest
        have ⟨hrL', hrne⟩ : r ∈ L' ∧ r ≠ p := by simpa using hr
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hrL'
        have hpw : Disjoint (Icc L'[i].1 L'[i].2) (Icc L'[j].1 L'[j].2) := by
          rcases lt_or_gt_of_ne (fun h : i = j ↦ hrne (by subst h; rfl)) with hlt | hgt
          · exact List.pairwise_iff_getElem.mp hL'pw i j hi hj hlt
          · exact (List.pairwise_iff_getElem.mp hL'pw j i hj hi hgt).symm
        exact disjoint_left.mp hpw hxp hxr
      by_contra hnot
      obtain ⟨z, hzq, hznotp⟩ := not_subset.mp hnot
      have hcov2 : Icc q.1 q.2 ⊆ (Icc p.1 p.2)ᶜ ∪ restᶜ := fun x _ ↦ by
        by_contra hboth
        simp only [mem_union, mem_compl_iff, not_or, not_not] at hboth
        exact disjoint_left.mp hdisj_pr hboth.1 hboth.2
      obtain ⟨w, hwq, hwnp, hwnr⟩ := isPreconnected_Icc (Icc p.1 p.2)ᶜ restᶜ
        isClosed_Icc.isOpen_compl hrest_closed.isOpen_compl hcov2 ⟨z, hzq, hznotp⟩
        ⟨p.1, hp1q, fun h ↦ disjoint_left.mp hdisj_pr (left_mem_Icc.mpr (hL'le p hp)) h⟩
      obtain ⟨r, hrL', hwr⟩ := mem_iUnion₂.mp (hq_cov hwq)
      by_cases hrp : r = p
      · exact hwnp (hrp ▸ hwr)
      · exact hwnr (mem_iUnion₂.mpr ⟨r, by simpa using ⟨hrL', hrp⟩, hwr⟩)
    exact lt_of_le_of_lt (hq_sub (left_mem_Icc.mpr (hraw_lt q hq).le)).1
      (lt_of_lt_of_le (hraw_lt q hq) (hq_sub (right_mem_Icc.mpr (hraw_lt q hq).le)).2)
  refine ⟨L'.length, fun i ↦ (L'[i.val]).1, fun i ↦ (L'[i.val]).2,
    fun i ↦ hL'_lt _ (List.getElem_mem i.isLt), fun i j hij ↦ ?_, fun i ↦ ?_, fun s hs ↦ ?_⟩
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hL'pw i.val j.val i.isLt j.isLt hlt
    · exact (List.pairwise_iff_getElem.mp hL'pw j.val i.val j.isLt i.isLt hgt).symm
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨q, hq, hsq⟩ := mem_iUnion₂.mp
      (hL'un ▸ mem_iUnion₂.mpr ⟨L'[i.val], List.getElem_mem i.isLt, hs⟩)
    exact hraw_sub q hq hsq
  · obtain ⟨p, hp, hsp⟩ := mem_iUnion₂.mp (hL'un.symm ▸ hraw_cov hs)
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
    exact mem_iUnion.mpr ⟨⟨idx, hidx⟩, hsp⟩

/-- **Vertex-Neighborhood Shortcutting Lemma.** Given a center `v ∈ ℂ`, a radius `ε > 0`, and
finitely many simple arcs `e 0, ..., e (d - 1)` starting at `v`, ending outside `closedBall v ε`,
and pairwise disjoint away from `v`, there exists a Jordan curve `P' ⊆ ball v ε \ {v}` enclosing
`v ∈ jordanInside P'` with `filledHull P' ⊆ ball v ε` such that for every `i : Fin d`:
1. `P' ∩ range (e i)` is a single nonempty closed subarc (or point) `e i '' Icc (u i) (w i)` with
   `0 < u i ≤ w i < 1`,
2. `e i '' Ico 0 (u i) ⊆ jordanInside P'`, and
3. `e i '' Ioc (w i) 1 ⊆ jordanOutside P'`. -/
theorem exists_vertex_shortcut_jordanCurve {d : ℕ} {v : ℂ} {ε : ℝ} (hε : 0 < ε)
    (dst : Fin d → ℂ) (e : ∀ i : Fin d, Path v (dst i))
    (he_inj : ∀ i, Injective (e i))
    (he_dst : ∀ i, dst i ∉ closedBall v ε)
    (he_disj : Pairwise fun i j ↦ range (e i) ∩ range (e j) = {v}) :
    ∃ (P' : Set ℂ) (u w : Fin d → I),
      TauCeti.IsJordanCurve P' ∧
      P' ⊆ ball v ε \ {v} ∧
      v ∈ TauCeti.jordanInside P' ∧
      TauCeti.filledHull P' ⊆ ball v ε ∧
      (∀ i, (0 : I) < u i ∧ u i ≤ w i ∧ w i < 1) ∧
      (∀ i, P' ∩ range (e i) = e i '' Icc (u i) (w i)) ∧
      (∀ i, e i '' Ico 0 (u i) ⊆ TauCeti.jordanInside P') ∧
      (∀ i, e i '' Ioc (w i) 1 ⊆ TauCeti.jordanOutside P') := by
  -- Step 1: Take `r = ε / 2` and first hit `s i` of `e i` on `(ball v r)ᶜ`.
  let r := ε / 2
  have hr_pos : 0 < r := half_pos hε
  have hs_ne : ∀ i : Fin d, (range (e i) ∩ (ball v r)ᶜ).Nonempty := fun i ↦
    ⟨dst i, (e i).target_mem_range, fun h ↦ he_dst i (ball_subset_closedBall
      (Metric.ball_subset_ball (half_lt_self hε).le h))⟩
  let s : Fin d → I := fun i ↦ Path.firstHit (e i) isOpen_ball.isClosed_compl (hs_ne i)
  have hs_pos : ∀ i, (0 : I) < s i := fun i ↦
    (Path.firstHit_pos_iff (e i) isOpen_ball.isClosed_compl (hs_ne i)).mpr
      (by simp [mem_ball_self hr_pos])
  have hs_init : ∀ i, ∀ t : I, t ≤ s i → e i t ∈ closedBall v r := fun i t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · have hfr := Path.firstHit_mem_frontier (e i) isOpen_ball.isClosed_compl (hs_ne i)
        (by simp [mem_ball_self hr_pos])
      rw [frontier_compl, frontier_ball v hr_pos.ne'] at hfr
      exact sphere_subset_closedBall hfr
    · exact ball_subset_closedBall (not_not.mp
        (Path.notMem_of_lt_firstHit (e i) isOpen_ball.isClosed_compl (hs_ne i) hlt))
  -- Step 2: The tails `e i '' Icc (s i) 1` avoid `v`; choose `0 < ρ < r` avoiding them.
  let tails : Set ℂ := ⋃ i : Fin d, e i '' Icc (s i) 1
  have htails_closed : IsClosed tails :=
    isClosed_iUnion_of_finite fun i ↦ (isCompact_Icc.image (e i).continuous).isClosed
  have hv_not_tails : v ∉ tails := by
    rintro ⟨_, ⟨i, rfl⟩, ⟨t, ⟨ht, -⟩, hEq⟩⟩
    exact (hs_pos i).not_ge (he_inj i (hEq.trans (e i).source.symm) ▸ ht)
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.mp htails_closed.isOpen_compl v hv_not_tails
  let ρ := min (ρ₀ / 2) (r / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hρ₀_pos) (half_pos hr_pos)
  have hρ_lt_r : ρ < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
  have hρ_disj_tails : Disjoint (closedBall v ρ) tails := by
    rw [disjoint_left]; intro z hz hzt
    exact hρ₀_sub (Metric.closedBall_subset_ball
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₀_pos)) hz) hzt
  -- Step 3: For each `i`, take `a i = firstHit` of `e i` on `(ball v (ρ / 2))ᶜ`.
  have ha_ne : ∀ i : Fin d, (range (e i) ∩ (ball v (ρ / 2))ᶜ).Nonempty := fun i ↦
    ⟨e i (s i), mem_range_self _, fun h ↦
      Path.firstHit_mem (e i) isOpen_ball.isClosed_compl (hs_ne i)
        (Metric.ball_subset_ball (by linarith) h)⟩
  let a : Fin d → I := fun i ↦ Path.firstHit (e i) isOpen_ball.isClosed_compl (ha_ne i)
  have ha_pos : ∀ i, (0 : I) < a i := fun i ↦
    (Path.firstHit_pos_iff (e i) isOpen_ball.isClosed_compl (ha_ne i)).mpr
      (by simp [mem_ball_self (half_pos hρ_pos)])
  have ha_lt_s : ∀ i, a i < s i := fun i ↦ by
    have hle : a i ≤ s i := Path.firstHit_le_of_mem (e i) isOpen_ball.isClosed_compl (ha_ne i)
      (fun h ↦ Path.firstHit_mem (e i) isOpen_ball.isClosed_compl (hs_ne i)
        (Metric.ball_subset_ball (by linarith) h))
    refine lt_of_le_of_ne hle fun hEq ↦ ?_
    have hfr := Path.firstHit_mem_frontier (e i) isOpen_ball.isClosed_compl (ha_ne i)
      (by simp [mem_ball_self (half_pos hρ_pos)])
    rw [frontier_compl, frontier_ball v (half_pos hρ_pos).ne'] at hfr
    have hs_out : e i (s i) ∉ ball v r :=
      Path.firstHit_mem (e i) isOpen_ball.isClosed_compl (hs_ne i)
    rw [← hEq] at hs_out
    have hdist : dist (e i (a i)) v = ρ / 2 := mem_sphere.mp hfr
    exact hs_out (by rw [mem_ball, hdist]; linarith)
  have ha_init : ∀ i, ∀ t : I, t < a i → e i t ∈ ball v (ρ / 2) := fun i t ht ↦
    not_not.mp (Path.notMem_of_lt_firstHit (e i) isOpen_ball.isClosed_compl (ha_ne i) ht)
  -- Step 4: The `d` compact simple subarcs `γ i := (e i).subpath (a i) (s i)`.
  let γ : ∀ i : Fin d, Path (e i (a i)) (e i (s i)) := fun i ↦ (e i).subpath (a i) (s i)
  have hγ_range : ∀ i, range (γ i) = e i '' Icc (a i) (s i) := fun i ↦ by
    rw [Path.range_subpath, Set.uIcc_of_le (ha_lt_s i).le]
  have hγ_inj : ∀ i, Injective (γ i) := fun i ↦
    (Path.injective_subpath_iff (he_inj i) (a i) (s i)).mpr (ha_lt_s i).ne
  have hγ_ne : ∀ i, v ∉ range (γ i) := fun i h ↦ by
    obtain ⟨t, ⟨ht, -⟩, hEq⟩ := (hγ_range i).subset h
    exact (ha_pos i).not_ge (he_inj i (hEq.trans (e i).source.symm) ▸ ht)
  have hγ_disj : Pairwise fun i j ↦ Disjoint (range (γ i)) (range (γ j)) := fun i j hij ↦ by
    refine disjoint_left.mpr fun z hzi hzj ↦ ?_
    have hvz : z ∈ range (e i) ∩ range (e j) :=
      ⟨(hγ_range i ▸ hzi).elim fun t ⟨_, ht⟩ ↦ ⟨t, ht⟩,
       (hγ_range j ▸ hzj).elim fun t ⟨_, ht⟩ ↦ ⟨t, ht⟩⟩
    rw [he_disj hij, mem_singleton_iff] at hvz
    exact hγ_ne i (hvz ▸ hzi)
  -- Step 5: Shortcut `sphere v (3ρ / 4)` along `γ 0, ..., γ (d - 1)`.
  let r₀ := 3 * ρ / 4
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith
  have hv_in : v ∈ TauCeti.jordanInside (sphere v r₀) := by
    rw [TauCeti.jordanInside_sphere v hr₀_pos.le]; exact mem_ball_self hr₀_pos
  obtain ⟨P', hP', hP'_sub, hvP', hP'_pre⟩ :=
    exists_jordanCurve_shortcut_arcs (TauCeti.isJordanCurve_sphere v hr₀_pos) hv_in
      (fun i ↦ e i (a i)) (fun i ↦ e i (s i)) γ hγ_inj hγ_ne hγ_disj
  have hvP'' := TauCeti.mem_jordanInside_iff.mp hvP'
  have hP'_cb : P' ⊆ closedBall v r := fun z hz ↦ by
    rcases hP'_sub hz with hz0 | hzγ
    · rw [mem_closedBall, mem_sphere.mp hz0]; dsimp only [r₀]; linarith
    · obtain ⟨i, hzi⟩ := mem_iUnion.mp hzγ
      obtain ⟨t, ⟨_, hts⟩, rfl⟩ := (hγ_range i).subset hzi
      exact hs_init i t hts
  have hP'_ball : P' ⊆ ball v ε \ {v} := fun z hz ↦
    ⟨Metric.closedBall_subset_ball (half_lt_self hε) (hP'_cb hz), fun hzv ↦ hvP''.2 (hzv ▸ hz)⟩
  have hfill_sub : TauCeti.filledHull P' ⊆ ball v ε := by
    have h1 : TauCeti.filledHull P' ⊆ closedBall v r := by
      have hcb_eq : closedBall v r = TauCeti.filledHull (sphere v r) :=
        (TauCeti.filledHull_sphere v hr_pos.le).symm
      rw [hcb_eq]
      exact TauCeti.subset_filledHull_iff.mp (hcb_eq ▸ hP'_cb)
    exact h1.trans (Metric.closedBall_subset_ball (half_lt_self hε))
  -- Step 6: `P' ∩ range (e i) = P' ∩ range (γ i)` for every `i`.
  have hP'_inter_eq : ∀ i, P' ∩ range (e i) = P' ∩ range (γ i) := fun i ↦ by
    refine Subset.antisymm ?_ (inter_subset_inter_right _ (by
      rw [hγ_range i]; rintro _ ⟨t, -, rfl⟩; exact mem_range_self t))
    rintro z ⟨hzP', ⟨t, rfl⟩⟩
    refine ⟨hzP', ?_⟩
    rw [hγ_range i]
    rcases hP'_sub hzP' with hz0 | hzγ
    · have hdist : dist (e i t) v = r₀ := mem_sphere.mp hz0
      have hge : a i ≤ t := by
        by_contra hlt; push Not at hlt
        have hlt' : dist (e i t) v < ρ / 2 := mem_ball.mp (ha_init i t hlt)
        dsimp only [r₀] at hdist; linarith
      have hle : t ≤ s i := by
        by_contra hgt; push Not at hgt
        exact disjoint_left.mp hρ_disj_tails
          (by rw [mem_closedBall, hdist]; dsimp only [r₀]; linarith)
          (mem_iUnion.mpr ⟨i, t, ⟨hgt.le, t.property.2⟩, rfl⟩)
      exact ⟨t, ⟨hge, hle⟩, rfl⟩
    · obtain ⟨j, hzj⟩ := mem_iUnion.mp hzγ
      by_cases hij : i = j
      · subst hij; exact (hγ_range i).symm ▸ hzj
      · exfalso
        have hmem_ij : e i t ∈ range (e i) ∩ range (e j) :=
          ⟨mem_range_self t, (hγ_range j ▸ hzj).elim fun u ⟨_, hu⟩ ↦ ⟨u, hu⟩⟩
        rw [he_disj hij, mem_singleton_iff] at hmem_ij
        exact hvP''.2 (hmem_ij ▸ hzP')
  -- Step 7: Each `e i ⁻¹' P'` is a nonempty compact preconnected subset of `I`,
  -- hence `Icc (u i) (w i)`.
  have hpre_ne : ∀ i, (e i ⁻¹' P').Nonempty := fun i ↦ by
    have h1_out : dst i ∉ TauCeti.jordanInside P' := fun h ↦
      he_dst i (ball_subset_closedBall (hfill_sub (TauCeti.mem_jordanInside_iff.mp h).1))
    obtain ⟨t, ht⟩ := Path.exists_mem_frontier (e i) hvP' h1_out
    rw [hP'.frontier_jordanInside] at ht
    exact ⟨t, ht⟩
  have hpre_closed : ∀ i, IsClosed (e i ⁻¹' P') := fun i ↦ hP'.isClosed.preimage (e i).continuous
  have hpre_conn : ∀ i, IsPreconnected (e i ⁻¹' P') := fun i ↦ by
    let e_emb : I ≃ₜ range (e i) := homeomorphRangeOfCompact (e i).continuous (he_inj i)
    have hpre_img : IsPreconnected (P' ∩ range (e i)) := hP'_inter_eq i ▸ hP'_pre i
    have hsub : IsPreconnected ((Subtype.val : range (e i) → ℂ) ⁻¹' P') := by
      have himg : Subtype.val '' ((Subtype.val : range (e i) → ℂ) ⁻¹' P') = P' ∩ range (e i) := by
        ext z; simp [and_comm]
      exact (Topology.IsInducing.subtypeVal.isPreconnected_image
        (s := (Subtype.val : range (e i) → ℂ) ⁻¹' P')).mp (himg ▸ hpre_img)
    have hpre_eq : e i ⁻¹' P' = e_emb.symm '' ((Subtype.val : range (e i) → ℂ) ⁻¹' P') := by
      ext t; constructor
      · intro ht; exact ⟨⟨e i t, mem_range_self t⟩, ht, e_emb.symm_apply_apply t⟩
      · rintro ⟨⟨z, hz⟩, hzP', rfl⟩
        have hEq : e i (e_emb.symm ⟨z, hz⟩) = z :=
          congrArg Subtype.val (e_emb.apply_symm_apply ⟨z, hz⟩)
        simpa [hEq] using hzP'
    rw [hpre_eq]; exact hsub.image _ e_emb.symm.continuous.continuousOn
  let u : Fin d → I := fun i ↦ sInf (e i ⁻¹' P')
  let w : Fin d → I := fun i ↦ sSup (e i ⁻¹' P')
  have hu_mem : ∀ i, u i ∈ e i ⁻¹' P' := fun i ↦
    (hpre_closed i).csInf_mem (hpre_ne i) (OrderBot.bddBelow _)
  have hw_mem : ∀ i, w i ∈ e i ⁻¹' P' := fun i ↦
    (hpre_closed i).csSup_mem (hpre_ne i) (OrderTop.bddAbove _)
  have huw_le : ∀ i, u i ≤ w i := fun i ↦ csInf_le (OrderBot.bddBelow _) (hw_mem i)
  have hpre_eq_Icc : ∀ i, e i ⁻¹' P' = Icc (u i) (w i) := fun i ↦
    Subset.antisymm (fun t ht ↦ ⟨csInf_le (OrderBot.bddBelow _) ht,
      le_csSup (OrderTop.bddAbove _) ht⟩) ((hpre_conn i).Icc_subset (hu_mem i) (hw_mem i))
  have hu_pos : ∀ i, (0 : I) < u i := fun i ↦
    lt_of_le_of_ne (u i).property.1 fun hEq ↦ hvP''.2 ((e i).source ▸ hEq ▸ hu_mem i)
  have hw_lt1 : ∀ i, w i < 1 := fun i ↦
    lt_of_le_of_ne (w i).property.2 fun hEq ↦ he_dst i ((e i).target ▸ ball_subset_closedBall
      (hP'_ball (hEq ▸ hw_mem i)).1)
  refine ⟨P', u, w, hP', hP'_ball, hvP', hfill_sub,
    fun i ↦ ⟨hu_pos i, huw_le i, hw_lt1 i⟩, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · ext z; constructor
    · rintro ⟨hzP', ⟨t, rfl⟩⟩; exact ⟨t, (hpre_eq_Icc i).subset hzP', rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨(hpre_eq_Icc i).symm.subset ht, mem_range_self t⟩
  · have hconn : IsConnected (e i '' Ico 0 (u i)) :=
      (isConnected_Ico (hu_pos i)).image (e i) (e i).continuous.continuousOn
    have hdisj : e i '' Ico 0 (u i) ⊆ P'ᶜ := by
      rintro _ ⟨t, ⟨_, htu⟩, rfl⟩ htP'
      exact htu.not_ge ((hpre_eq_Icc i).subset htP').1
    have hsub := hconn.isPreconnected.subset_connectedComponentIn
      ⟨0, ⟨le_rfl, hu_pos i⟩, (e i).source⟩ hdisj
    rwa [hP'.connectedComponentIn_compl_eq_jordanInside hvP'] at hsub
  · have hconn : IsConnected (e i '' Ioc (w i) 1) :=
      (isConnected_Ioc (hw_lt1 i)).image (e i) (e i).continuous.continuousOn
    have hdisj : e i '' Ioc (w i) 1 ⊆ P'ᶜ := by
      rintro _ ⟨t, ⟨htw, _⟩, rfl⟩ htP'
      exact htw.not_ge ((hpre_eq_Icc i).subset htP').2
    have hdst_out : dst i ∈ TauCeti.jordanOutside P' :=
      TauCeti.mem_jordanOutside_iff.mpr fun h ↦ he_dst i (ball_subset_closedBall (hfill_sub h))
    have hsub := hconn.isPreconnected.subset_connectedComponentIn
      ⟨1, ⟨hw_lt1 i, le_rfl⟩, (e i).target⟩ hdisj
    rwa [hP'.connectedComponentIn_compl_eq_jordanOutside hdst_out] at hsub

end Homeomorph.MappingClassGroup
