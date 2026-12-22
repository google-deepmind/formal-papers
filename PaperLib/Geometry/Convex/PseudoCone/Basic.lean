module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import TauCeti.Analysis.Convex.Recession.Basic

import PaperLib.Geometry.Convex.Epigraph.Inradius
import PaperLib.Geometry.Convex.Epigraph.Recession

/-!
# Foundations of $C$-Pseudo-Cones, Polar Cones, Copolarity, and Support Functions

Convex-geometric foundations of $C$-pseudo-cones over `Mathlib`, `TauCeti`, and `PaperLib`:
polar cones, spherical domains, Soltan's unit axis vector, pairing bounds, cone slices and caps,
pseudo-cones, $C$-pseudo-cones, origin distance, copolarity, support functions, and $\mathbb{R}^2$
witnesses.

## Main declarations

- **Polar cones & domains** (Section 1): `polarCone`, `polarCone_polarCone`,
  `salient_polarCone_of_interior_nonempty`, `interior_polarCone_nonempty_of_salient`,
  `interior_polarCone_iff`, `omegaCone`, `omegaDualCone`, `closure_omegaCone_eq`,
  `closure_omegaDualCone_eq`, `exists_unit_axis_mem_interior_inter_neg_interior_polarCone`,
  `exists_pos_mul_norm_le_neg_inner_of_isCompact_subset_omegaDualCone`,
  `exists_pos_mul_norm_le_inner_of_neg_mem_interior_polarCone`.
- **Slices & caps** (Section 2): `coneSlice`, `coneCap`, `coneSlice_subset_coneCap`,
  `convex_coneSlice`, `convex_coneCap`, `isClosed_coneSlice`, `isClosed_coneCap`,
  `coneSlice_eq_smul_one`, `coneCap_eq_smul_one`, `isCompact_coneCap`, `isCompact_coneSlice`.
- **Pseudo-cones & copolarity** (Section 3): `IsPseudoCone`, `IsCPseudoCone`,
  `IsPseudoCone.subset_recessionCone`, `IsCPseudoCone.subset`, `IsCPseudoCone.ssubset`,
  `IsCPseudoCone.add_mem_of_mem_cone`, `IsCPseudoCone.interior_nonempty`,
  `IsCPseudoCone.exists_coneCap_nonempty`, `IsCPseudoCone.smul_pos`, `pseudoConeDist`,
  `pseudoConeDist_smul_pos`, `IsPseudoCone.exists_norm_eq_pseudoConeDist`,
  `IsPseudoCone.pseudoConeDist_pos`, `copolar`, `isCPseudoCone_copolar`, `copolar_copolar`.
- **Support functions** (Section 4): `pseudoSupportFun`, `absPseudoSupportFun`,
  `pseudoSupportHyperplane`, `pseudoSupportHalfspace`, `pseudoSupportFun_le_iff`,
  `pseudoSupportFun_nonpos`, `absPseudoSupportFun_nonneg`, `absPseudoSupportFun_pos`,
  `exists_mem_inner_eq_pseudoSupportFun`, `pseudoSupportFun_add_le`, `convexOn_pseudoSupportFun`,
  `concaveOn_absPseudoSupportFun`, `continuousOn_pseudoSupportFun`,
  `continuousOn_absPseudoSupportFun`, scaling lemmas.
- **$\mathbb{R}^2$ witnesses** (Section 5): `nonnegQuadrantFinTwo`, `salient_nonnegQuadrantFinTwo`,
  `interior_nonnegQuadrantFinTwo_nonempty`, `shiftedQuadrantFinTwo`,
  `isCPseudoCone_shiftedQuadrantFinTwo`, `not_isPseudoCone_nonnegQuadrantFinTwo`,
  `shiftedUnitBoxFinTwo`, `not_isPseudoCone_shiftedUnitBoxFinTwo`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### Private analytic helpers -/

private lemma norm_inv_smul_unit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : F} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private noncomputable def unitOfNeZero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : F} (hv : v ≠ 0) : Metric.sphere (0 : F) 1 :=
  ⟨‖v‖⁻¹ • v, by rw [Metric.mem_sphere, dist_zero_right, norm_inv_smul_unit hv]⟩

private lemma add_half_dir_mem_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : F} {r : ℝ} (hr : 0 < r) (hy : y ≠ 0) : x + (r / (2 * ‖y‖)) • y ∈ Metric.ball x r := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hy))),
    div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hy)]; linarith

private lemma nonpos_of_forall_add_mul_le {a b c t₀ : ℝ}
    (h : ∀ t : ℝ, t₀ ≤ t → a + t * b ≤ c) : b ≤ 0 := by
  by_contra hpos; push Not at hpos
  have h1 := h (max t₀ ((c - a) / b + 1)) (le_max_left _ _)
  have h2 := mul_le_mul_of_nonneg_right (le_max_right t₀ ((c - a) / b + 1)) hpos.le
  have h3 : ((c - a) / b + 1) * b = c - a + b := by field_simp [hpos.ne']
  linarith

private lemma smul_mem_interior_properCone {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : ProperCone ℝ F} {x : F} {c : ℝ} (hc : 0 < c) (hx : x ∈ interior (C : Set F)) :
    c • x ∈ interior (C : Set F) :=
  interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact C.smul_mem (interior_subset hz) hc.le)
    ((Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩

private lemma add_mem_interior_properCone {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : ProperCone ℝ F} {x y : F} (hx : x ∈ C) (hy : y ∈ interior (C : Set F)) :
    x + y ∈ interior (C : Set F) :=
  interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact C.add_mem hx (interior_subset hz))
    (isOpen_interior.vadd x) ⟨y, hy, rfl⟩

private lemma unit_mem_cone_inter_sphere {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : ProperCone ℝ F} {y : F} (hy : y ∈ C) (hy0 : y ≠ 0) :
    (unitOfNeZero hy0 : F) ∈ (C : Set F) ∩ Metric.sphere (0 : F) 1 :=
  ⟨C.smul_mem hy (inv_nonneg.mpr (norm_nonneg y)), (unitOfNeZero hy0).property⟩

private lemma continuous_inner_right {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (v : F) : Continuous fun y : F ↦ ⟪y, v⟫ := continuous_id.inner continuous_const

private lemma continuous_inner_left {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x : F) : Continuous fun y : F ↦ ⟪x, y⟫ := continuous_const.inner continuous_id

private lemma exists_nonzero_mem_interior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Nontrivial F] {S : Set F} (hS : (interior S).Nonempty) : ∃ x ∈ interior S, x ≠ 0 := by
  obtain ⟨p, hp⟩ := hS; by_cases hp0 : p = 0
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp)
    obtain ⟨w, hw0⟩ := exists_ne (0 : F)
    exact ⟨(r / (2 * ‖w‖)) • w, hball (by simpa [hp0] using add_half_dir_mem_ball (x := p) hr hw0),
      smul_ne_zero (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw0))).ne' hw0⟩
  · exact ⟨p, hp, hp0⟩

/-! ### Section 1: Polar cone, cone domains, and Soltan's axis vector -/

section PolarConeComplete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The **polar cone** $C^\circ = \{x \in E \mid \forall y \in C,\, \langle x, y \rangle \le 0\}$
of a proper cone `C`. -/
noncomputable def polarCone (C : ProperCone ℝ E) : ProperCone ℝ E :=
  (ProperCone.innerDual (C : Set E)).comap (-ContinuousLinearMap.id ℝ E)

theorem polarCone_def (C : ProperCone ℝ E) :
    polarCone C = (ProperCone.innerDual (C : Set E)).comap (-ContinuousLinearMap.id ℝ E) := rfl

@[simp, grind =] theorem mem_polarCone {C : ProperCone ℝ E} {x : E} :
    x ∈ polarCone C ↔ ∀ y ∈ C, ⟪x, y⟫ ≤ 0 := by
  simp only [polarCone_def, ProperCone.mem_comap, neg_apply, ContinuousLinearMap.id_apply,
    ProperCone.mem_innerDual, inner_neg_right, neg_nonneg, SetLike.mem_coe]
  exact ⟨fun h y hy ↦ real_inner_comm y x ▸ h hy, fun h y hy ↦ real_inner_comm x y ▸ h y hy⟩

/-- The double polar of a proper cone is itself: $(C^\circ)^\circ = C$. -/
@[simp] theorem polarCone_polarCone (C : ProperCone ℝ E) : polarCone (polarCone C) = C := by
  refine SetLike.coe_injective
    (Eq.trans ?_ (congrArg SetLike.coe (ProperCone.innerDual_innerDual C)))
  ext x; simp only [SetLike.mem_coe, mem_polarCone, ProperCone.mem_innerDual]
  refine ⟨fun hx w hw ↦ ?_, fun hx z hz ↦ ?_⟩
  · have h := hx (-w) fun y hy ↦ by rw [inner_neg_left, real_inner_comm]; linarith [hw hy]
    rw [inner_neg_right, real_inner_comm] at h; linarith
  · have h := hx (x := -z) fun y hy ↦ by rw [inner_neg_right, real_inner_comm]; linarith [hz y hy]
    rw [inner_neg_left, real_inner_comm] at h; linarith

/-- If `C` has nonempty interior, then `polarCone C` is salient. -/
theorem salient_polarCone_of_interior_nonempty {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) :
    ((polarCone C : PointedCone ℝ E) : ConvexCone ℝ E).Salient := by
  intro x hx hx0 hnx
  have hzero : ∀ y ∈ C, ⟪x, y⟫ = 0 := fun y hy ↦ le_antisymm (mem_polarCone.mp hx y hy)
    (by have := mem_polarCone.mp hnx y hy; rw [inner_neg_left] at this; linarith)
  obtain ⟨y₀, hy₀⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy₀)
  have h1 := hzero _ (hball (add_half_dir_mem_ball hr hx0))
  rw [inner_add_right, real_inner_smul_right, hzero y₀ (interior_subset hy₀), zero_add,
    real_inner_self_eq_norm_sq] at h1
  linarith [show 0 < r / (2 * ‖x‖) * ‖x‖ ^ 2 by have := norm_pos_iff.mpr hx0; positivity]

end PolarConeComplete

section OmegaDomains
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The open spherical domain $\Omega_C = \{u \in S_E \mid u \in \mathrm{int}\, C\}$ of `C`. -/
def omegaCone (C : ProperCone ℝ E) : Set (Metric.sphere (0 : E) 1) :=
  {u | u.val ∈ interior (C : Set E)}

theorem omegaCone_def (C : ProperCone ℝ E) :
    omegaCone C = {u : Metric.sphere (0 : E) 1 | u.val ∈ interior (C : Set E)} := rfl

@[simp, grind =] theorem mem_omegaCone {C : ProperCone ℝ E} {u : Metric.sphere (0 : E) 1} :
    u ∈ omegaCone C ↔ u.val ∈ interior (C : Set E) := Iff.rfl

theorem isOpen_omegaCone (C : ProperCone ℝ E) : IsOpen (omegaCone C) :=
  isOpen_interior.preimage continuous_subtypeVal

private lemma unit_mem_omegaCone {C : ProperCone ℝ E} {x : E} (hx : x ∈ interior (C : Set E))
    (hx0 : x ≠ 0) : unitOfNeZero hx0 ∈ omegaCone C :=
  smul_mem_interior_properCone (inv_pos.mpr (norm_pos_iff.mpr hx0)) hx

/-- When `interior C` is nonempty, `closure (omegaCone C)` is the set of unit vectors in `C`. -/
theorem closure_omegaCone_eq {C : ProperCone ℝ E} (hint : (interior (C : Set E)).Nonempty) :
    closure (omegaCone C) = {u : Metric.sphere (0 : E) 1 | u.val ∈ C} := by
  refine subset_antisymm (closure_minimal (fun _ hu ↦ interior_subset (s := (C : Set E)) hu)
    (C.isClosed.preimage continuous_subtypeVal)) fun u hu ↦ ?_
  obtain ⟨p, hp⟩ := hint; rw [Metric.mem_closure_iff]; intro ε hε
  let w : ℝ → E := fun t ↦ (1 - t) • u.val + t • p
  have hw_cont : Continuous w := by fun_prop
  have hw0 : w 0 = u.val := by simp [w]
  have hev_dist : ∀ᶠ t in 𝓝 (0 : ℝ), ‖‖w t‖⁻¹ • w t - u.val‖ < ε := by
    have hunit : ContinuousAt (fun t : ℝ ↦ ‖w t‖⁻¹ • w t) 0 :=
      (hw_cont.norm.continuousAt.inv₀ (by simp [hw0])).smul hw_cont.continuousAt
    simpa [hw0, dist_eq_norm] using (Metric.tendsto_nhds.mp hunit.tendsto) ε hε
  have hev_ne : ∀ᶠ t in 𝓝 (0 : ℝ), w t ≠ 0 := by
    filter_upwards [hw_cont.norm.continuousAt.eventually
      (Ioi_mem_nhds (by change (0 : ℝ) < ‖w 0‖; simp [hw0]))] with t ht h0; simp [h0] at ht
  obtain ⟨t, ⟨ht_dist, ht_ne⟩, ht_ioo⟩ :=
    (((hev_dist.and hev_ne).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  exact ⟨unitOfNeZero ht_ne, unit_mem_omegaCone (add_mem_interior_properCone
    (C.smul_mem hu (sub_nonneg.mpr ht_ioo.2.le)) (smul_mem_interior_properCone ht_ioo.1 hp)) ht_ne,
    by rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]; exact ht_dist⟩

end OmegaDomains

section PolarConeFiniteDim
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The open dual spherical domain $\Omega_{C^\circ} = \{u \in S_E \mid u \in \mathrm{int}\,
C^\circ\}$. -/
def omegaDualCone (C : ProperCone ℝ E) : Set (Metric.sphere (0 : E) 1) :=
  {u | u.val ∈ interior (polarCone C : Set E)}

theorem omegaDualCone_def (C : ProperCone ℝ E) :
    omegaDualCone C = {u : Metric.sphere (0 : E) 1 | u.val ∈ interior (polarCone C : Set E)} := rfl

@[simp, grind =] theorem mem_omegaDualCone {C : ProperCone ℝ E} {u : Metric.sphere (0 : E) 1} :
    u ∈ omegaDualCone C ↔ u.val ∈ interior (polarCone C : Set E) := Iff.rfl

theorem omegaDualCone_eq_omegaCone_polarCone (C : ProperCone ℝ E) :
    omegaDualCone C = omegaCone (polarCone C) := rfl

theorem isOpen_omegaDualCone (C : ProperCone ℝ E) : IsOpen (omegaDualCone C) :=
  isOpen_interior.preimage continuous_subtypeVal

/-- A vector lies in `interior (polarCone C)` iff it pairs strictly negatively with every nonzero
element of `C`. -/
theorem interior_polarCone_iff (C : ProperCone ℝ E) (x : E) :
    x ∈ interior (polarCone C : Set E) ↔ ∀ y ∈ C, y ≠ 0 → ⟪x, y⟫ < 0 := by
  constructor
  · intro hx y hy hy0
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hle := mem_polarCone.mp (hball (add_half_dir_mem_ball hr hy0)) y hy
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hle
    linarith [show 0 < r / (2 * ‖y‖) * ‖y‖ ^ 2 by have := norm_pos_iff.mpr hy0; positivity]
  · intro hneg; set K : Set E := (C : Set E) ∩ Metric.sphere (0 : E) 1
    rcases K.eq_empty_or_nonempty with hKempty | hKne
    · have hP : (polarCone C : Set E) = Set.univ := by
        ext z; simp only [SetLike.mem_coe, mem_polarCone, Set.mem_univ, iff_true]
        intro y hy; by_cases hy0 : y = 0
        · simp [hy0]
        · exact False.elim (hKempty.subset (unit_mem_cone_inter_sphere hy hy0))
      rw [hP, interior_univ]; trivial
    · obtain ⟨y₀, hy₀K, hy₀max⟩ :=
        ((isCompact_sphere (0 : E) 1).inter_left C.isClosed).exists_isMaxOn hKne
          (continuous_inner_left x).continuousOn
      have hy₀0 : y₀ ≠ 0 := fun h0 ↦ by have := hy₀K.2; simp [h0] at this
      refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
        (Metric.ball_mem_nhds x (neg_pos.mpr (hneg y₀ hy₀K.1 hy₀0))) fun z hz ↦
        mem_polarCone.mpr fun y hy ↦ ?_)
      by_cases hy0 : y = 0
      · simp [hy0]
      set u : E := ‖y‖⁻¹ • y
      have hmax : ⟪x, u⟫ ≤ ⟪x, y₀⟫ := hy₀max (unit_mem_cone_inter_sphere hy hy0)
      have hcs := abs_real_inner_le_norm (z - x) u; rw [norm_inv_smul_unit hy0, mul_one] at hcs
      have hdist : ‖z - x‖ < -⟪x, y₀⟫ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hzu : ⟪z, u⟫ < 0 := by
        have h1 : ⟪z, u⟫ = ⟪x, u⟫ + ⟪z - x, u⟫ := by rw [inner_sub_left]; ring
        linarith [(le_abs_self _).trans hcs, hdist, hmax, h1]
      rw [show ⟪z, y⟫ = ‖y‖ * ⟪z, u⟫ by
        dsimp [u]; rw [real_inner_smul_right]; field_simp [norm_ne_zero_iff.mpr hy0]]
      exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg y) hzu.le

/-- If `C` is salient, then `polarCone C` has nonempty interior. -/
theorem interior_polarCone_nonempty_of_salient {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) :
    (interior (polarCone C : Set E)).Nonempty := by
  set D : ProperCone ℝ E := polarCone C
  rw [Convex.interior_nonempty_iff_affineSpan_eq_top D.convex]; by_contra hne
  have hspan_ne : Submodule.span ℝ (D : Set E) ≠ ⊤ := fun htop ↦ hne (eq_top_iff.mpr fun x _ ↦ by
    have hdir : (affineSpan ℝ (D : Set E)).direction = Submodule.span ℝ (D : Set E) := by
      rw [direction_affineSpan,
        vectorSpan_eq_span_vsub_set_right ℝ (show (0 : E) ∈ (D : Set E) from D.zero_mem)]; simp
    simpa using AffineSubspace.vadd_mem_of_mem_direction
      (hdir ▸ (htop ▸ trivial) : x ∈ (affineSpan ℝ (D : Set E)).direction)
      (subset_affineSpan ℝ _ D.zero_mem))
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := (Submodule.span ℝ (D : Set E))ᗮ) fun hbot ↦ hspan_ne (by
      rw [← Submodule.orthogonal_orthogonal (Submodule.span ℝ (D : Set E)), hbot,
        Submodule.bot_orthogonal_eq_top])
  have hy_in : ∀ z ∈ D, ⟪z, y⟫ = 0 := fun z hz ↦
    (Submodule.mem_orthogonal (Submodule.span ℝ (D : Set E)) y).mp hy z (Submodule.subset_span hz)
  exact hsal y (polarCone_polarCone C ▸ mem_polarCone.mpr fun z hz ↦ by
      rw [real_inner_comm, hy_in z hz]) hy0
    (polarCone_polarCone C ▸ mem_polarCone.mpr fun z hz ↦ by
      rw [inner_neg_left, real_inner_comm, hy_in z hz, neg_zero])

/-- For salient `C`, `closure (omegaDualCone C)` consists of all unit vectors in `polarCone C`. -/
theorem closure_omegaDualCone_eq {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) :
    closure (omegaDualCone C) = {u : Metric.sphere (0 : E) 1 | u.val ∈ polarCone C} :=
  closure_omegaCone_eq (interior_polarCone_nonempty_of_salient hsal)

/-- **Soltan's unit axis vector**: for a salient proper cone `C` with nonempty interior in a
nontrivial space, there exists `v` with `‖v‖ = 1`, `v ∈ interior C`, and
`-v ∈ interior (polarCone C)`. -/
theorem exists_unit_axis_mem_interior_inter_neg_interior_polarCone [Nontrivial E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) :
    ∃ v : E, ‖v‖ = 1 ∧ v ∈ interior (C : Set E) ∧ -v ∈ interior (polarCone C : Set E) := by
  obtain ⟨p, hp, hp0⟩ := exists_nonzero_mem_interior hint
  obtain ⟨n, ⟨hn_ri, _⟩, hn_pos⟩ :=
    exists_mem_intrinsicInterior_inter_intrinsicInterior_dualCone (⊤ : Submodule ℝ E)
      C.isClosed C.convex (fun _ _ ↦ trivial) (fun c hc t ht ↦ C.smul_mem hc ht)
      (fun hC0 ↦ hp0 (Set.mem_singleton_iff.mp (hC0 ▸ interior_subset hp)))
      ((PointedCone.salient_iff_inter_neg_eq_singleton (C : PointedCone ℝ E)).mp hsal)
  have hspan : affineSpan ℝ (C : Set E) = ⊤ :=
    (C.convex.interior_nonempty_iff_affineSpan_eq_top).mp hint
  have hn_int : n ∈ interior (C : Set E) := by
    obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.mp hn_ri
    obtain ⟨U, hUsub, hUopen, hyU⟩ := mem_interior.mp hy
    obtain ⟨V, hVopen, hVU⟩ := isOpen_induced_iff.mp hUopen
    exact mem_interior.mpr ⟨V, fun z hz ↦ hUsub (show ⟨z, hspan ▸ trivial⟩ ∈ U from hVU ▸ hz),
      hVopen, show y ∈ ((↑) : affineSpan ℝ (C : Set E) → E) ⁻¹' V from hVU.symm ▸ hyU⟩
  have hn0 : n ≠ 0 := fun h0 ↦ by have := hn_pos p (interior_subset hp) hp0; simp [h0] at this
  refine ⟨‖n‖⁻¹ • n, norm_inv_smul_unit hn0,
    smul_mem_interior_properCone (inv_pos.mpr (norm_pos_iff.mpr hn0)) hn_int,
    (interior_polarCone_iff C _).mpr fun y hy hy0 ↦ ?_⟩
  rw [inner_neg_left, real_inner_smul_left, neg_lt_zero]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn0)) (hn_pos y hy hy0)

/-- **Uniform positive pairing bound on compact dual sets**: for compact `ω ⊆ omegaDualCone C`,
there exists `a > 0` such that `a * ‖v‖ ≤ -⟪v, u.1⟫` for all `v ∈ C` and `u ∈ ω`. -/
theorem exists_pos_mul_norm_le_neg_inner_of_isCompact_subset_omegaDualCone
    {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)}
    (hω_cpt : IsCompact ω) (hω_sub : ω ⊆ omegaDualCone C) :
    ∃ a > 0, ∀ v ∈ C, ∀ u ∈ ω, a * ‖v‖ ≤ -⟪v, u.val⟫ := by
  set K : Set E := (C : Set E) ∩ Metric.sphere (0 : E) 1
  rcases ω.eq_empty_or_nonempty with rfl | hω_ne
  · exact ⟨1, zero_lt_one, fun _ _ _ hu ↦ False.elim hu⟩
  rcases K.eq_empty_or_nonempty with hKempty | hKne
  · refine ⟨1, zero_lt_one, fun v hv _ _ ↦ ?_⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    · exact False.elim (hKempty.subset (unit_mem_cone_inter_sphere hv hv0))
  obtain ⟨⟨w₀, u₀⟩, ⟨hw₀K, hu₀ω⟩, hmin⟩ :=
    (((isCompact_sphere (0 : E) 1).inter_left C.isClosed).prod hω_cpt).exists_isMinOn
      (hKne.prod hω_ne)
      ((continuous_fst.inner (𝕜 := ℝ)
        (continuous_subtypeVal.comp continuous_snd)).neg.continuousOn)
  have hw₀0 : w₀ ≠ 0 := fun h0 ↦ by have := hw₀K.2; simp [h0] at this
  have ha : 0 < -⟪w₀, u₀.val⟫ := by
    rw [real_inner_comm]
    exact neg_pos.mpr ((interior_polarCone_iff C u₀.val).mp (hω_sub hu₀ω) w₀ hw₀K.1 hw₀0)
  refine ⟨-⟪w₀, u₀.val⟫, ha, fun v hv u hu ↦ ?_⟩
  by_cases hv0 : v = 0
  · simp [hv0]
  have hle : -⟪w₀, u₀.val⟫ ≤ -⟪‖v‖⁻¹ • v, u.val⟫ :=
    isMinOn_iff.mp hmin (‖v‖⁻¹ • v, u) ⟨unit_mem_cone_inter_sphere hv hv0, hu⟩
  rw [real_inner_smul_left] at hle; have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  calc -⟪w₀, u₀.val⟫ * ‖v‖ ≤ -(‖v‖⁻¹ * ⟪v, u.val⟫) * ‖v‖ := mul_le_mul_of_nonneg_right hle hpos.le
    _ = -⟪v, u.val⟫ := by field_simp [hpos.ne']

/-- **Positive pairing bound for a fixed axis normal**: if `-v ∈ interior (polarCone C)`, then
there exists `c₁ > 0` such that `c₁ * ‖y‖ ≤ ⟪y, v⟫` for all `y ∈ C`. -/
theorem exists_pos_mul_norm_le_inner_of_neg_mem_interior_polarCone {C : ProperCone ℝ E} {v : E}
    (hv : -v ∈ interior (polarCone C : Set E)) : ∃ c₁ > 0, ∀ y ∈ C, c₁ * ‖y‖ ≤ ⟪y, v⟫ := by
  by_cases hv0 : v = 0
  · refine ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hlt := (interior_polarCone_iff C (-v)).mp hv y hy hy0; simp [hv0] at hlt
  have hnv0 : -v ≠ 0 := neg_ne_zero.mpr hv0
  obtain ⟨a, ha, hbound⟩ := exists_pos_mul_norm_le_neg_inner_of_isCompact_subset_omegaDualCone
    (ω := {unitOfNeZero hnv0}) isCompact_singleton
    (Set.singleton_subset_iff.mpr (unit_mem_omegaCone hv hnv0))
  refine ⟨a * ‖v‖, mul_pos ha (norm_pos_iff.mpr hv0), fun y hy ↦ ?_⟩
  have h1 := hbound y hy (unitOfNeZero hnv0) rfl
  simp only [unitOfNeZero, real_inner_smul_right, inner_neg_right, norm_neg, mul_neg, neg_neg] at h1
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  calc a * ‖v‖ * ‖y‖ = (a * ‖y‖) * ‖v‖ := by ring
    _ ≤ (‖v‖⁻¹ * ⟪y, v⟫) * ‖v‖ := mul_le_mul_of_nonneg_right h1 hpos.le
    _ = ⟪y, v⟫ := by field_simp [hpos.ne']

end PolarConeFiniteDim

/-! ### Section 2: Cone slices and caps -/

section ConeSlicesCaps
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cone slice $C(t) = \{y \in C \mid \langle y, v \rangle = t\}$ at height `t` along `v`. -/
def coneSlice (C : ProperCone ℝ E) (v : E) (t : ℝ) : Set E := {y ∈ (C : Set E) | ⟪y, v⟫ = t}

/-- The cone cap $C^-(t) = \{y \in C \mid \langle y, v \rangle \le t\}$ below height `t`. -/
def coneCap (C : ProperCone ℝ E) (v : E) (t : ℝ) : Set E := {y ∈ (C : Set E) | ⟪y, v⟫ ≤ t}

theorem coneSlice_def (C : ProperCone ℝ E) (v : E) (t : ℝ) :
    coneSlice C v t = {y ∈ (C : Set E) | ⟪y, v⟫ = t} := rfl

theorem coneCap_def (C : ProperCone ℝ E) (v : E) (t : ℝ) :
    coneCap C v t = {y ∈ (C : Set E) | ⟪y, v⟫ ≤ t} := rfl

@[simp, grind =] theorem mem_coneSlice {C : ProperCone ℝ E} {v : E} {t : ℝ} {y : E} :
    y ∈ coneSlice C v t ↔ y ∈ C ∧ ⟪y, v⟫ = t := Iff.rfl

@[simp, grind =] theorem mem_coneCap {C : ProperCone ℝ E} {v : E} {t : ℝ} {y : E} :
    y ∈ coneCap C v t ↔ y ∈ C ∧ ⟪y, v⟫ ≤ t := Iff.rfl

theorem coneSlice_subset_coneCap (C : ProperCone ℝ E) (v : E) (t : ℝ) :
    coneSlice C v t ⊆ coneCap C v t := fun _ hy ↦ ⟨hy.1, hy.2.le⟩

theorem convex_coneSlice (C : ProperCone ℝ E) (v : E) (t : ℝ) : Convex ℝ (coneSlice C v t) :=
  fun _ hx _ hy _ _ ha hb hab ↦ ⟨C.convex hx.1 hy.1 ha hb hab, by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx.2, hy.2]
    linear_combination t * hab⟩

theorem convex_coneCap (C : ProperCone ℝ E) (v : E) (t : ℝ) : Convex ℝ (coneCap C v t) :=
  fun x hx y hy a b ha hb hab ↦ ⟨C.convex hx.1 hy.1 ha hb hab, by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc a * ⟪x, v⟫ + b * ⟪y, v⟫ ≤ a * t + b * t :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = t := by rw [← add_mul, hab, one_mul]⟩

theorem isClosed_coneSlice (C : ProperCone ℝ E) (v : E) (t : ℝ) : IsClosed (coneSlice C v t) :=
  C.isClosed.inter (isClosed_eq (continuous_inner_right v) continuous_const)

theorem isClosed_coneCap (C : ProperCone ℝ E) (v : E) (t : ℝ) : IsClosed (coneCap C v t) :=
  C.isClosed.inter (isClosed_le (continuous_inner_right v) continuous_const)

/-- Positive scaling of a cone slice: $C(t) = t \cdot C(1)$ for $t > 0$. -/
theorem coneSlice_eq_smul_one (C : ProperCone ℝ E) (v : E) {t : ℝ} (ht : 0 < t) :
    coneSlice C v t = t • coneSlice C v 1 := by
  ext y; constructor
  · rintro ⟨hyC, hyv⟩; exact ⟨t⁻¹ • y, ⟨C.smul_mem hyC (inv_nonneg.mpr ht.le),
      by rw [real_inner_smul_left, hyv, inv_mul_cancel₀ ht.ne']⟩, smul_inv_smul₀ ht.ne' y⟩
  · rintro ⟨z, ⟨hzC, hzv⟩, rfl⟩
    exact ⟨C.smul_mem hzC ht.le, by rw [real_inner_smul_left, hzv, mul_one]⟩

/-- Positive scaling of a cone cap: $C^-(t) = t \cdot C^-(1)$ for $t > 0$. -/
theorem coneCap_eq_smul_one (C : ProperCone ℝ E) (v : E) {t : ℝ} (ht : 0 < t) :
    coneCap C v t = t • coneCap C v 1 := by
  ext y; constructor
  · rintro ⟨hyC, hyv⟩
    exact ⟨t⁻¹ • y, ⟨C.smul_mem hyC (inv_nonneg.mpr ht.le), by
      rw [real_inner_smul_left]; exact (mul_le_mul_of_nonneg_left hyv
        (inv_nonneg.mpr ht.le)).trans_eq (inv_mul_cancel₀ ht.ne')⟩, smul_inv_smul₀ ht.ne' y⟩
  · rintro ⟨z, ⟨hzC, hzv⟩, rfl⟩
    exact ⟨C.smul_mem hzC ht.le, by rw [real_inner_smul_left]; nlinarith⟩

/-- When `-v ∈ interior (polarCone C)`, every cone cap `coneCap C v t` is compact. -/
theorem isCompact_coneCap [FiniteDimensional ℝ E] {C : ProperCone ℝ E} {v : E}
    (hv : -v ∈ interior (polarCone C : Set E)) (t : ℝ) : IsCompact (coneCap C v t) := by
  obtain ⟨c₁, hc₁, hbound⟩ := exists_pos_mul_norm_le_inner_of_neg_mem_interior_polarCone hv
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_coneCap C v t)
    ((Metric.isBounded_closedBall (x := (0 : E)) (r := max 0 (t / c₁))).subset fun y hy ↦ ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_max_of_le_right ((le_div_iff₀' hc₁).mpr ((hbound y hy.1).trans hy.2))

/-- When `-v ∈ interior (polarCone C)`, every cone slice `coneSlice C v t` is compact. -/
theorem isCompact_coneSlice [FiniteDimensional ℝ E] {C : ProperCone ℝ E} {v : E}
    (hv : -v ∈ interior (polarCone C : Set E)) (t : ℝ) : IsCompact (coneSlice C v t) :=
  (isCompact_coneCap hv t).of_isClosed_subset (isClosed_coneSlice C v t)
    (coneSlice_subset_coneCap C v t)

end ConeSlicesCaps

/-! ### Section 3: Pseudo-cones, $C$-pseudo-cones, origin distance, and copolarity -/

section PseudoConeDefs

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]

/-- A set `K ⊆ E` is a **pseudo-cone** if it is nonempty, closed, convex, excludes `0`, and is
closed under scalar multiplication by every `r ≥ 1`. -/
def IsPseudoCone (K : Set E) : Prop :=
  K.Nonempty ∧ IsClosed K ∧ Convex ℝ K ∧ (0 : E) ∉ K ∧ ∀ y ∈ K, ∀ r : ℝ, 1 ≤ r → r • y ∈ K

theorem isPseudoCone_def (K : Set E) :
    IsPseudoCone K = (K.Nonempty ∧ IsClosed K ∧ Convex ℝ K ∧ (0 : E) ∉ K ∧
      ∀ y ∈ K, ∀ r : ℝ, 1 ≤ r → r • y ∈ K) := rfl

theorem isPseudoCone_iff {K : Set E} :
    IsPseudoCone K ↔ K.Nonempty ∧ IsClosed K ∧ Convex ℝ K ∧ (0 : E) ∉ K ∧
      ∀ y ∈ K, ∀ r : ℝ, 1 ≤ r → r • y ∈ K := Iff.rfl

/-- A set `K ⊆ E` is a **$C$-pseudo-cone** if it is a pseudo-cone whose recession cone equals
`C`. -/
def IsCPseudoCone (C : ProperCone ℝ E) (K : Set E) : Prop :=
  IsPseudoCone K ∧ Set.recessionCone ℝ K = (C : PointedCone ℝ E)

theorem isCPseudoCone_def (C : ProperCone ℝ E) (K : Set E) :
    IsCPseudoCone C K = (IsPseudoCone K ∧ Set.recessionCone ℝ K = (C : PointedCone ℝ E)) := rfl

theorem isCPseudoCone_iff {C : ProperCone ℝ E} {K : Set E} :
    IsCPseudoCone C K ↔ IsPseudoCone K ∧ Set.recessionCone ℝ K = (C : PointedCone ℝ E) := Iff.rfl

theorem IsPseudoCone.nonempty {K : Set E} (hK : IsPseudoCone K) : K.Nonempty := hK.1

theorem IsPseudoCone.isClosed {K : Set E} (hK : IsPseudoCone K) : IsClosed K := hK.2.1

theorem IsPseudoCone.convex {K : Set E} (hK : IsPseudoCone K) : Convex ℝ K := hK.2.2.1

theorem IsPseudoCone.zero_notMem {K : Set E} (hK : IsPseudoCone K) : (0 : E) ∉ K := hK.2.2.2.1

theorem IsPseudoCone.smul_mem_of_one_le {K : Set E} (hK : IsPseudoCone K) {y : E} (hy : y ∈ K)
    {r : ℝ} (hr : 1 ≤ r) : r • y ∈ K := hK.2.2.2.2 y hy r hr

theorem IsCPseudoCone.isPseudoCone {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    IsPseudoCone K := hK.1

theorem IsCPseudoCone.recessionCone_eq {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    Set.recessionCone ℝ K = (C : PointedCone ℝ E) := hK.2

theorem IsCPseudoCone.nonempty {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    K.Nonempty := hK.1.1

theorem IsCPseudoCone.isClosed {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    IsClosed K := hK.1.2.1

theorem IsCPseudoCone.convex {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    Convex ℝ K := hK.1.2.2.1

theorem IsCPseudoCone.zero_notMem {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    (0 : E) ∉ K := hK.1.2.2.2.1

/-- Adding any element of `C` to a point of a $C$-pseudo-cone `K` stays in `K`. -/
theorem IsCPseudoCone.add_mem_of_mem_cone {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {x y : E} (hx : x ∈ K) (hy : y ∈ C) : x + y ∈ K := by
  have hy_rec : y ∈ Set.recessionCone ℝ K := hK.2.symm ▸ hy
  simpa using Set.mem_recessionCone.mp hy_rec x hx 1 zero_le_one

end PseudoConeDefs

section PseudoConeDist

variable {E : Type*} [NormedAddCommGroup E]

/-- The distance from the origin to `K`: $b(K) = \inf_{y \in K} \|y\|$. -/
noncomputable def pseudoConeDist (K : Set E) : ℝ := sInf (norm '' K)

theorem pseudoConeDist_def (K : Set E) : pseudoConeDist K = sInf (norm '' K) := rfl

theorem pseudoConeDist_le_norm {K : Set E} {y : E} (hy : y ∈ K) : pseudoConeDist K ≤ ‖y‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨y, hy, rfl⟩

theorem pseudoConeDist_nonneg (K : Set E) : 0 ≤ pseudoConeDist K :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _

end PseudoConeDist

section PseudoConeNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every pseudo-cone is contained in its own recession cone. -/
theorem IsPseudoCone.subset_recessionCone {K : Set E} (hK : IsPseudoCone K) :
    K ⊆ (Set.recessionCone ℝ K : Set E) := fun y hy ↦
  mem_recessionCone_of_ray_mem hK.convex hK.isClosed hy fun t ht ↦ by
    rw [show y + t • y = (1 + t) • y by rw [add_smul, one_smul]]
    exact hK.smul_mem_of_one_le hy (by linarith)

/-- Every $C$-pseudo-cone is contained in `C`. -/
theorem IsCPseudoCone.subset {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    K ⊆ (C : Set E) := fun y hy ↦ by
  have h := hK.isPseudoCone.subset_recessionCone hy
  rw [hK.2] at h
  exact h

/-- Every $C$-pseudo-cone is a strict subset of `C` (since `0 ∈ C \ K`). -/
theorem IsCPseudoCone.ssubset {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    K ⊂ (C : Set E) := ⟨hK.subset, fun hsub ↦ hK.zero_notMem (hsub C.zero_mem)⟩

/-- If `C` has nonempty interior, then every $C$-pseudo-cone `K` has nonempty interior. -/
theorem IsCPseudoCone.interior_nonempty {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) (hint : (interior (C : Set E)).Nonempty) :
    (interior K).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hK.nonempty; obtain ⟨u, hu⟩ := hint
  exact ⟨x₀ + u, interior_maximal
    (by rintro _ ⟨z, hz, rfl⟩; exact hK.add_mem_of_mem_cone hx₀ (interior_subset hz))
    (isOpen_interior.vadd x₀) ⟨u, hu, rfl⟩⟩

/-- Positive scalar multiples of a $C$-pseudo-cone are again $C$-pseudo-cones. -/
theorem IsCPseudoCone.smul_pos {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    {c : ℝ} (hc : 0 < c) : IsCPseudoCone C (c • K) := by
  refine ⟨⟨hK.nonempty.smul_set, ?_, hK.convex.smul c,
    fun ⟨_, hy, hy0⟩ ↦ hK.zero_notMem ((smul_eq_zero.mp hy0).resolve_left hc.ne' ▸ hy),
    by rintro _ ⟨y, hy, rfl⟩ r hr; exact ⟨r • y, hK.isPseudoCone.smul_mem_of_one_le hy hr,
      smul_comm c r y⟩⟩, ?_⟩
  · have heq : c • K = (fun x : E ↦ c⁻¹ • x) ⁻¹' K := by
      ext x; exact ⟨fun ⟨_, hy, h⟩ ↦ by change c⁻¹ • x ∈ K; rwa [← h, inv_smul_smul₀ hc.ne'],
        fun hx ↦ ⟨c⁻¹ • x, hx, smul_inv_smul₀ hc.ne' x⟩⟩
    exact heq ▸ hK.isClosed.preimage (continuous_id.const_smul c⁻¹)
  · ext v
    simp only [Set.mem_recessionCone, Set.mem_smul_set, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    rw [← hK.2, Set.mem_recessionCone]
    refine ⟨fun hv x hx t ht ↦ ?_, fun hv x hx t ht ↦
      ⟨x + (c⁻¹ * t) • v, hv x hx (c⁻¹ * t) (mul_nonneg (inv_nonneg.mpr hc.le) ht),
        by rw [smul_add, smul_smul, mul_inv_cancel_left₀ hc.ne']⟩⟩
    obtain ⟨z, hz, hzeq⟩ := hv x hx (c * t) (mul_nonneg hc.le ht)
    exact (smul_right_inj hc.ne').mp
      (by rw [smul_add, smul_smul, hzeq] : c • (x + t • v) = c • z) ▸ hz

/-- Positive scaling of `pseudoConeDist`: $b(c K) = c \cdot b(K)$ for $c > 0$. -/
theorem pseudoConeDist_smul_pos {c : ℝ} (hc : 0 < c) (K : Set E) :
    pseudoConeDist (c • K) = c * pseudoConeDist K := by
  have himg : norm '' (c • K) = c • (norm '' K) := by
    ext r; exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨‖y‖, ⟨y, hy, rfl⟩,
        by simpa [norm_smul, Real.norm_of_nonneg hc.le] using h⟩,
      fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨c • y, ⟨y, hy, rfl⟩,
        by simpa [norm_smul, Real.norm_of_nonneg hc.le] using h⟩⟩
  rw [pseudoConeDist_def, pseudoConeDist_def, himg, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]

/-- In finite dimensions, `pseudoConeDist K` is attained at some `y ∈ K` with `> 0`. -/
theorem IsPseudoCone.exists_norm_eq_pseudoConeDist [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsPseudoCone K) : ∃ y ∈ K, ‖y‖ = pseudoConeDist K ∧ 0 < pseudoConeDist K := by
  obtain ⟨y₀, hy₀⟩ := hK.nonempty
  obtain ⟨y, hyS, hymin⟩ := ((isCompact_closedBall (0 : E) ‖y₀‖).of_isClosed_subset
    (hK.isClosed.inter Metric.isClosed_closedBall) Set.inter_subset_right).exists_isMinOn
    ⟨y₀, hy₀, by simp [Metric.mem_closedBall]⟩ continuous_norm.continuousOn
  have hleast : IsLeast (norm '' K) ‖y‖ := ⟨⟨y, hyS.1, rfl⟩, by
    rintro _ ⟨z, hzK, rfl⟩
    by_cases hz : ‖z‖ ≤ ‖y₀‖
    · exact hymin ⟨hzK, by simpa [Metric.mem_closedBall] using hz⟩
    · have : ‖y‖ ≤ ‖y₀‖ := by simpa [Metric.mem_closedBall] using hyS.2
      linarith⟩
  have heq : ‖y‖ = pseudoConeDist K := hleast.csInf_eq.symm
  exact ⟨y, hyS.1, heq, heq ▸ norm_pos_iff.mpr fun h0 ↦ hK.zero_notMem (h0 ▸ hyS.1)⟩

/-- In finite dimensions, `pseudoConeDist K` is strictly positive for any pseudo-cone `K`. -/
theorem IsPseudoCone.pseudoConeDist_pos [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsPseudoCone K) : 0 < pseudoConeDist K :=
  let ⟨_, _, _, hpos⟩ := hK.exists_norm_eq_pseudoConeDist; hpos

end PseudoConeNormed

section Copolarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When `-v ∈ interior (polarCone C)`, `K` meets `coneCap C v t` for some `t > 0`. -/
theorem IsCPseudoCone.exists_coneCap_nonempty [FiniteDimensional ℝ E] {C : ProperCone ℝ E}
    {K : Set E} (hK : IsCPseudoCone C K) {v : E} (hv : -v ∈ interior (polarCone C : Set E)) :
    ∃ t > 0, (K ∩ coneCap C v t).Nonempty := by
  obtain ⟨y₀, hy₀⟩ := hK.nonempty
  have hlt := (interior_polarCone_iff C (-v)).mp hv y₀ (hK.subset hy₀)
    fun h0 ↦ hK.zero_notMem (h0 ▸ hy₀)
  rw [inner_neg_left, real_inner_comm] at hlt
  exact ⟨⟪y₀, v⟫, by linarith, y₀, hy₀, hK.subset hy₀, le_rfl⟩

/-- The **copolar** $K^\circ = \{x \in E \mid \forall y \in K,\, \langle x, y \rangle \le -1\}$ of
a set `K`. -/
def copolar (K : Set E) : Set E := {x : E | ∀ y ∈ K, ⟪x, y⟫ ≤ -1}

theorem copolar_def (K : Set E) : copolar K = {x : E | ∀ y ∈ K, ⟪x, y⟫ ≤ -1} := rfl

@[simp, grind =] theorem mem_copolar {K : Set E} {x : E} : x ∈ copolar K ↔ ∀ y ∈ K, ⟪x, y⟫ ≤ -1 :=
  Iff.rfl

theorem isClosed_copolar (K : Set E) : IsClosed (copolar K) := by
  rw [show copolar K = ⋂ y ∈ K, {x : E | ⟪x, y⟫ ≤ -1} by ext; simp]
  exact isClosed_biInter fun y _ ↦ isClosed_le (continuous_inner_right y) continuous_const

theorem convex_copolar (K : Set E) : Convex ℝ (copolar K) := fun _ hx _ hz _ _ ha hb hab y hy ↦ by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; nlinarith [hx y hy, hz y hy]

/-- For salient `C` and a $C$-pseudo-cone `K`, `copolar K` is a `(polarCone C)`-pseudo-cone. -/
theorem isCPseudoCone_copolar [FiniteDimensional ℝ E] {C : ProperCone ℝ E} {K : Set E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) (hK : IsCPseudoCone C K) :
    IsCPseudoCone (polarCone C) (copolar K) := by
  obtain ⟨u, hu⟩ := interior_polarCone_nonempty_of_salient hsal
  obtain ⟨c₁, hc₁, hbound⟩ :=
    exists_pos_mul_norm_le_inner_of_neg_mem_interior_polarCone (v := -u) (by simpa using hu)
  have hne : (copolar K).Nonempty := ⟨(c₁ * pseudoConeDist K)⁻¹ • u, fun y hy ↦ by
    have h2 := hbound y (hK.subset hy); rw [inner_neg_right, real_inner_comm] at h2
    have h1 := (mul_le_mul_of_nonneg_left (pseudoConeDist_le_norm hy) hc₁.le).trans h2
    have hpos : 0 < c₁ * pseudoConeDist K := mul_pos hc₁ hK.isPseudoCone.pseudoConeDist_pos
    rw [real_inner_smul_left]
    linarith [(inv_mul_cancel₀ hpos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le))]⟩
  have h0 : (0 : E) ∉ copolar K := fun h0 ↦ by
    obtain ⟨y₀, hy₀⟩ := hK.nonempty; have := h0 y₀ hy₀; simp at this; linarith
  refine ⟨⟨hne, isClosed_copolar K, convex_copolar K, h0,
    fun x hx r hr y hy ↦ by rw [real_inner_smul_left]; nlinarith [hx y hy]⟩, ?_⟩
  ext w; simp only [Set.mem_recessionCone, ProperCone.mem_toPointedCone, mem_polarCone]
  refine ⟨fun hw c hc ↦ ?_, fun hw x hx t ht y hy ↦ by
    rw [inner_add_left, real_inner_smul_left]; nlinarith [hw y (hK.subset hy), hx y hy]⟩
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨y₀, hy₀⟩ := hK.nonempty
  refine nonpos_of_forall_add_mul_le (a := ⟪w, y₀⟫) (c := 0) (t₀ := 0) fun s hs ↦ ?_
  have hwy : ⟪w, y₀ + s • c⟫ ≤ 0 :=
    nonpos_of_forall_add_mul_le (a := ⟪x₀, y₀ + s • c⟫) (c := -1) (t₀ := 0) fun t ht ↦ by
      have h1 := hw x₀ hx₀ t ht (y₀ + s • c) (hK.add_mem_of_mem_cone hy₀ (C.smul_mem hc hs))
      rwa [inner_add_left, real_inner_smul_left] at h1
  rwa [inner_add_right, real_inner_smul_right] at hwy

/-- **Bipolar theorem for $C$-pseudo-cones**: $(K^\circ)^\circ = K$ for salient `C`. -/
theorem copolar_copolar [FiniteDimensional ℝ E] {C : ProperCone ℝ E} {K : Set E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) (hK : IsCPseudoCone C K) :
    copolar (copolar K) = K := by
  refine subset_antisymm ?_ fun y hy x hx ↦ by rw [real_inner_comm]; exact hx y hy
  intro z hz; by_contra hzK
  obtain ⟨f, β, hKf, hβz⟩ := geometric_hahn_banach_closed_point hK.convex hK.isClosed hzK
  let u : E := (InnerProductSpace.toDual ℝ E).symm f
  have huK : ∀ y ∈ K, ⟪u, y⟫ < β := fun y hy ↦ by simpa [u] using hKf y hy
  have huz : β < ⟪u, z⟫ := by simpa [u] using hβz
  have hu_nonpos : ∀ y ∈ K, ⟪u, y⟫ ≤ 0 := fun y hy ↦
    nonpos_of_forall_add_mul_le (a := 0) (c := β) (t₀ := 1) fun r hr ↦ by
      simpa [real_inner_smul_right] using
        (huK (r • y) (hK.isPseudoCone.smul_mem_of_one_le hy hr)).le
  rcases lt_or_ge β 0 with hβneg | hβnonneg
  · have hpos : 0 < -β := neg_pos.mpr hβneg
    have hle := hz ((-β)⁻¹ • u) fun y hy ↦ by
      rw [real_inner_smul_left]
      exact (mul_le_mul_of_nonneg_left (huK y hy).le (inv_nonneg.mpr hpos.le)).trans_eq
        (by rw [inv_mul_eq_div, div_eq_iff hpos.ne']; ring)
    rw [real_inner_comm, real_inner_smul_left] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul; linarith
  · obtain ⟨u₀, hu₀⟩ := (isCPseudoCone_copolar hsal hK).nonempty
    have hle : ⟪u, z⟫ ≤ 0 :=
      nonpos_of_forall_add_mul_le (a := ⟪u₀, z⟫) (c := -1) (t₀ := 0) fun t ht ↦ by
        have hzu := hz (u₀ + t • u) fun y hy ↦ by
          rw [inner_add_left, real_inner_smul_left]; nlinarith [hu₀ y hy, hu_nonpos y hy]
        rw [real_inner_comm, inner_add_left, real_inner_smul_left] at hzu; exact hzu
    linarith

end Copolarity

/-! ### Section 4: Support function of a $C$-pseudo-cone -/

section SupportFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **support function** $h_K(x) = \sup_{y \in K} \langle x, y \rangle$ of `K`. -/
noncomputable def pseudoSupportFun (K : Set E) (x : E) : ℝ := sSup ((fun y ↦ ⟪x, y⟫) '' K)

/-- The **unsigned support function** $\overline{h}_K(x) = -h_K(x)$ of `K`. -/
noncomputable def absPseudoSupportFun (K : Set E) (x : E) : ℝ := -pseudoSupportFun K x

/-- The **supporting hyperplane** $H(K, u) = \{y \in E \mid \langle y, u \rangle = h_K(u)\}$. -/
def pseudoSupportHyperplane (K : Set E) (u : E) : Set E := {y : E | ⟪y, u⟫ = pseudoSupportFun K u}

/-- The **supporting halfspace** $H^-(K, u) = \{y \in E \mid \langle y, u \rangle \le h_K(u)\}$. -/
def pseudoSupportHalfspace (K : Set E) (u : E) : Set E := {y : E | ⟪y, u⟫ ≤ pseudoSupportFun K u}

theorem pseudoSupportFun_def (K : Set E) (x : E) :
    pseudoSupportFun K x = sSup ((fun y ↦ ⟪x, y⟫) '' K) := rfl

theorem absPseudoSupportFun_def (K : Set E) (x : E) :
    absPseudoSupportFun K x = -pseudoSupportFun K x := rfl

theorem pseudoSupportHyperplane_def (K : Set E) (u : E) :
    pseudoSupportHyperplane K u = {y : E | ⟪y, u⟫ = pseudoSupportFun K u} := rfl

theorem pseudoSupportHalfspace_def (K : Set E) (u : E) :
    pseudoSupportHalfspace K u = {y : E | ⟪y, u⟫ ≤ pseudoSupportFun K u} := rfl

@[simp, grind =] theorem mem_pseudoSupportHyperplane {K : Set E} {u y : E} :
    y ∈ pseudoSupportHyperplane K u ↔ ⟪y, u⟫ = pseudoSupportFun K u := Iff.rfl

@[simp, grind =] theorem mem_pseudoSupportHalfspace {K : Set E} {u y : E} :
    y ∈ pseudoSupportHalfspace K u ↔ ⟪y, u⟫ ≤ pseudoSupportFun K u := Iff.rfl

private lemma inner_image_smul_eq (K : Set E) (c : ℝ) (x : E) :
    (fun y ↦ ⟪c • x, y⟫) '' K = c • ((fun y ↦ ⟪x, y⟫) '' K) ∧
      (fun y ↦ ⟪x, y⟫) '' (c • K) = c • ((fun y ↦ ⟪x, y⟫) '' K) :=
  ⟨by ext r; exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨⟪x, y⟫, ⟨y, hy, rfl⟩,
        by simpa [real_inner_smul_left] using h⟩,
      fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨y, hy, by simpa [real_inner_smul_left] using h⟩⟩,
   by ext r; exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨⟪x, y⟫, ⟨y, hy, rfl⟩,
        by simpa [real_inner_smul_right] using h⟩,
      fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨c • y, ⟨y, hy, rfl⟩, by simpa [real_inner_smul_right] using h⟩⟩⟩

/-- Positive homogeneity of `pseudoSupportFun` in the direction argument. -/
theorem pseudoSupportFun_smul_right (K : Set E) {c : ℝ} (hc : 0 < c) (x : E) :
    pseudoSupportFun K (c • x) = c * pseudoSupportFun K x := by
  rw [pseudoSupportFun_def, pseudoSupportFun_def, (inner_image_smul_eq K c x).1,
    Real.sSup_smul_of_nonneg hc.le, smul_eq_mul]

/-- Positive scaling of `pseudoSupportFun` in the set argument. -/
theorem pseudoSupportFun_set_smul (K : Set E) {c : ℝ} (hc : 0 < c) (x : E) :
    pseudoSupportFun (c • K) x = c * pseudoSupportFun K x := by
  rw [pseudoSupportFun_def, pseudoSupportFun_def, (inner_image_smul_eq K c x).2,
    Real.sSup_smul_of_nonneg hc.le, smul_eq_mul]

theorem absPseudoSupportFun_smul_right (K : Set E) {c : ℝ} (hc : 0 < c) (x : E) :
    absPseudoSupportFun K (c • x) = c * absPseudoSupportFun K x := by
  rw [absPseudoSupportFun_def, absPseudoSupportFun_def, pseudoSupportFun_smul_right K hc x, mul_neg]

theorem absPseudoSupportFun_set_smul (K : Set E) {c : ℝ} (hc : 0 < c) (x : E) :
    absPseudoSupportFun (c • K) x = c * absPseudoSupportFun K x := by
  rw [absPseudoSupportFun_def, absPseudoSupportFun_def, pseudoSupportFun_set_smul K hc x, mul_neg]

end SupportFunction

section SupportFunctionComplete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem bddAbove_inner_image_of_mem_polarCone {C : ProperCone ℝ E} {K : Set E}
    (hKC : K ⊆ (C : Set E)) {x : E} (hx : x ∈ polarCone C) :
    BddAbove ((fun y ↦ ⟪x, y⟫) '' K) :=
  ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact mem_polarCone.mp hx y (hKC hy)⟩

theorem inner_le_pseudoSupportFun {C : ProperCone ℝ E} {K : Set E}
    (hKC : K ⊆ (C : Set E)) {x : E} (hx : x ∈ polarCone C) {y : E} (hy : y ∈ K) :
    ⟪x, y⟫ ≤ pseudoSupportFun K x :=
  le_csSup (bddAbove_inner_image_of_mem_polarCone hKC hx) ⟨y, hy, rfl⟩

theorem pseudoSupportFun_le_iff {C : ProperCone ℝ E} {K : Set E} (hne : K.Nonempty)
    (hKC : K ⊆ (C : Set E)) {x : E} (hx : x ∈ polarCone C) {a : ℝ} :
    pseudoSupportFun K x ≤ a ↔ ∀ y ∈ K, ⟪x, y⟫ ≤ a :=
  ⟨fun h y hy ↦ (inner_le_pseudoSupportFun hKC hx hy).trans h,
    fun h ↦ csSup_le (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)⟩

theorem pseudoSupportFun_nonpos {C : ProperCone ℝ E} {K : Set E} (hKC : K ⊆ (C : Set E))
    {x : E} (hx : x ∈ polarCone C) : pseudoSupportFun K x ≤ 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [pseudoSupportFun_def]
  · exact (pseudoSupportFun_le_iff hne hKC hx).mpr fun y hy ↦ mem_polarCone.mp hx y (hKC hy)

theorem absPseudoSupportFun_nonneg {C : ProperCone ℝ E} {K : Set E} (hKC : K ⊆ (C : Set E))
    {x : E} (hx : x ∈ polarCone C) : 0 ≤ absPseudoSupportFun K x :=
  neg_nonneg.mpr (pseudoSupportFun_nonpos hKC hx)

/-- Subadditivity of `pseudoSupportFun K` on `polarCone C`. -/
theorem pseudoSupportFun_add_le {C : ProperCone ℝ E} {K : Set E} (hne : K.Nonempty)
    (hKC : K ⊆ (C : Set E)) {x₁ x₂ : E} (hx₁ : x₁ ∈ polarCone C) (hx₂ : x₂ ∈ polarCone C) :
    pseudoSupportFun K (x₁ + x₂) ≤ pseudoSupportFun K x₁ + pseudoSupportFun K x₂ :=
  (pseudoSupportFun_le_iff hne hKC ((polarCone C).add_mem hx₁ hx₂)).mpr fun y hy ↦ by
    rw [inner_add_left]
    exact add_le_add (inner_le_pseudoSupportFun hKC hx₁ hy) (inner_le_pseudoSupportFun hKC hx₂ hy)

/-- `pseudoSupportFun K` is convex on `polarCone C`. -/
theorem convexOn_pseudoSupportFun {C : ProperCone ℝ E} {K : Set E} (hne : K.Nonempty)
    (hKC : K ⊆ (C : Set E)) : ConvexOn ℝ (polarCone C : Set E) (pseudoSupportFun K) :=
  ⟨(polarCone C).convex, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦
    (pseudoSupportFun_le_iff hne hKC ((polarCone C).convex hx₁ hx₂ ha hb hab)).mpr fun y hy ↦ by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, smul_eq_mul, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (inner_le_pseudoSupportFun hKC hx₁ hy) ha)
        (mul_le_mul_of_nonneg_left (inner_le_pseudoSupportFun hKC hx₂ hy) hb)⟩

/-- `absPseudoSupportFun K` is concave on `polarCone C`. -/
theorem concaveOn_absPseudoSupportFun {C : ProperCone ℝ E} {K : Set E} (hne : K.Nonempty)
    (hKC : K ⊆ (C : Set E)) : ConcaveOn ℝ (polarCone C : Set E) (absPseudoSupportFun K) :=
  (convexOn_pseudoSupportFun hne hKC).neg

/-- `pseudoSupportFun K` is continuous on `interior (polarCone C)`. -/
theorem continuousOn_pseudoSupportFun {C : ProperCone ℝ E} {K : Set E} (hne : K.Nonempty)
    (hKC : K ⊆ (C : Set E)) :
    ContinuousOn (pseudoSupportFun K) (interior (polarCone C : Set E)) := by
  obtain ⟨y₀, hy₀⟩ := hne; intro x₀ hx₀
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx₀)
  have hsub : Metric.ball x₀ R ⊆ (polarCone C : Set E) := hball.trans interior_subset
  have hconv : ConvexOn ℝ (Metric.ball (0 : E) R) (fun z ↦ pseudoSupportFun K (x₀ + z)) :=
    ⟨convex_ball 0 R, fun u hu v hv a b ha hb hab ↦ by
      have heq : x₀ + (a • u + b • v) = a • (x₀ + u) + b • (x₀ + v) := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
      simpa [heq] using (convexOn_pseudoSupportFun ⟨y₀, hy₀⟩ hKC).2
        (hsub (show x₀ + u ∈ Metric.ball x₀ R by simpa [Metric.mem_ball, dist_eq_norm] using hu))
        (hsub (show x₀ + v ∈ Metric.ball x₀ R by simpa [Metric.mem_ball, dist_eq_norm] using hv))
        ha hb hab⟩
  have hlow : ∀ z ∈ Metric.ball (0 : E) R, -((‖x₀‖ + R) * ‖y₀‖) ≤ pseudoSupportFun K (x₀ + z) :=
    fun z hz ↦ by
      have hwn : ‖x₀ + z‖ ≤ ‖x₀‖ + R :=
        (norm_add_le x₀ z).trans (by linarith [show ‖z‖ < R by simpa [Metric.mem_ball] using hz])
      have h2 : -((‖x₀‖ + R) * ‖y₀‖) ≤ ⟪x₀ + z, y₀⟫ := by
        have := mul_le_mul_of_nonneg_right hwn (norm_nonneg y₀)
        linarith [(neg_le_abs _).trans (abs_real_inner_le_norm (x₀ + z) y₀)]
      exact h2.trans (inner_le_pseudoSupportFun hKC
        (hsub (by simpa [Metric.mem_ball, dist_eq_norm] using hz)) hy₀)
  have hup : ∀ z ∈ Metric.ball (0 : E) R, pseudoSupportFun K (x₀ + z) ≤ 0 := fun z hz ↦
    pseudoSupportFun_nonpos hKC (hsub (by simpa [Metric.mem_ball, dist_eq_norm] using hz))
  have hlip := lipschitzOnWith_ball_half_of_convexOn (M := (‖x₀‖ + R) * ‖y₀‖) hR hconv
    fun u hu v hv ↦ abs_le.mpr ⟨by linarith [hup v hv, hlow u hu],
      by linarith [hup u hu, hlow v hv]⟩
  have hlip' : LipschitzOnWith (2 * ((‖x₀‖ + R) * ‖y₀‖) / R).toNNReal (pseudoSupportFun K)
      (Metric.ball x₀ (R / 2)) := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    simpa [dist_eq_norm] using hlip.dist_le_mul (x - x₀)
      (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
      (y - x₀) (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  exact (hlip'.continuousOn.continuousAt (Metric.ball_mem_nhds x₀ (half_pos hR))).continuousWithinAt

/-- `absPseudoSupportFun K` is continuous on `interior (polarCone C)`. -/
theorem continuousOn_absPseudoSupportFun {C : ProperCone ℝ E} {K : Set E} (hne : K.Nonempty)
    (hKC : K ⊆ (C : Set E)) :
    ContinuousOn (absPseudoSupportFun K) (interior (polarCone C : Set E)) :=
  (continuousOn_pseudoSupportFun hne hKC).neg

end SupportFunctionComplete

section SupportFunctionFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a $C$-pseudo-cone `K` and `x ∈ interior (polarCone C)`, `pseudoSupportFun K x` is
attained at some `y ∈ K`. -/
theorem exists_mem_inner_eq_pseudoSupportFun {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {x : E} (hx : x ∈ interior (polarCone C : Set E)) :
    ∃ y ∈ K, ⟪x, y⟫ = pseudoSupportFun K x := by
  obtain ⟨y₀, hy₀⟩ := hK.nonempty; set t : ℝ := ⟪y₀, -x⟫
  have hy₀S : y₀ ∈ K ∩ coneCap C (-x) t := ⟨hy₀, hK.subset hy₀, le_rfl⟩
  obtain ⟨y₁, hy₁S, hy₁max⟩ := ((isCompact_coneCap (by simpa using hx) t).of_isClosed_subset
    (hK.isClosed.inter (isClosed_coneCap C (-x) t)) Set.inter_subset_right).exists_isMaxOn
    ⟨y₀, hy₀S⟩ (continuous_inner_left x).continuousOn
  have hgreat : IsGreatest ((fun y ↦ ⟪x, y⟫) '' K) ⟪x, y₁⟫ := ⟨⟨y₁, hy₁S.1, rfl⟩, by
    rintro _ ⟨y, hyK, rfl⟩
    by_cases hycap : y ∈ coneCap C (-x) t
    · exact hy₁max ⟨hyK, hycap⟩
    · have hgt : t < ⟪y, -x⟫ := by
        simp only [mem_coneCap, not_and, not_le] at hycap; exact hycap (hK.subset hyK)
      have hy₀_le : ⟪x, y₀⟫ ≤ ⟪x, y₁⟫ := hy₁max hy₀S; dsimp [t] at hgt
      rw [inner_neg_right, inner_neg_right, real_inner_comm x y, real_inner_comm x y₀] at hgt
      linarith⟩
  exact ⟨y₁, hy₁S.1, hgreat.csSup_eq.symm⟩

/-- For a $C$-pseudo-cone `K` and `x ∈ interior (polarCone C)`, `0 < absPseudoSupportFun K x`. -/
theorem absPseudoSupportFun_pos {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    {x : E} (hx : x ∈ interior (polarCone C : Set E)) : 0 < absPseudoSupportFun K x := by
  obtain ⟨y, hyK, hy_eq⟩ := exists_mem_inner_eq_pseudoSupportFun hK hx
  rw [absPseudoSupportFun_def, ← hy_eq, neg_pos]
  exact (interior_polarCone_iff C x).mp hx y (hK.subset hyK) fun h0 ↦ hK.zero_notMem (h0 ▸ hyK)

end SupportFunctionFiniteDim

/-! ### Section 5: Non-vacuity and negative witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanFinTwoWitnesses

/-- The nonnegative quadrant $C = \{x \in \mathbb{R}^2 \mid x_0 \ge 0,\; x_1 \ge 0\}$. -/
def nonnegQuadrantFinTwo : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
  zero_mem' := ⟨le_rfl, le_rfl⟩
  add_mem' := fun hx hy ↦ ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2 hy.2⟩
  smul_mem' := fun c _ hx ↦ ⟨mul_nonneg c.val_nonneg hx.1, mul_nonneg c.val_nonneg hx.2⟩
  isClosed' := (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)

theorem nonnegQuadrantFinTwo_def :
    (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) = {x | 0 ≤ x 0 ∧ 0 ≤ x 1} := rfl

@[simp, grind =] theorem mem_nonnegQuadrantFinTwo {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ nonnegQuadrantFinTwo ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := Iff.rfl

/-- `nonnegQuadrantFinTwo` is salient. -/
theorem salient_nonnegQuadrantFinTwo :
    ((nonnegQuadrantFinTwo : PointedCone ℝ (EuclideanSpace ℝ (Fin 2))) :
      ConvexCone ℝ (EuclideanSpace ℝ (Fin 2))).Salient := fun x hx hx0 hnx ↦ hx0 <| by
  have h0 : x 0 = 0 := le_antisymm (by simpa using hnx.1) hx.1
  have h1 : x 1 = 0 := le_antisymm (by simpa using hnx.2) hx.2
  ext i; fin_cases i <;> assumption

/-- `nonnegQuadrantFinTwo` has nonempty interior. -/
theorem interior_nonnegQuadrantFinTwo_nonempty :
    (interior (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
  let p : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  refine ⟨p, mem_interior.mpr ⟨Metric.ball p (1 / 2), fun x hx ↦ ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
  have hc : ∀ i : Fin 2, |x i - p i| < 1 / 2 := fun i ↦ lt_of_le_of_lt
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - p) i)
    (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
  exact ⟨by linarith [(abs_lt.mp (hc 0)).1, show p 0 = 1 from rfl],
    by linarith [(abs_lt.mp (hc 1)).1, show p 1 = 1 from rfl]⟩

/-- The shifted quadrant $\{x \in \mathbb{R}^2 \mid x_0 \ge 1,\; x_1 \ge 1\}$. -/
def shiftedQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 ≤ x 0 ∧ 1 ≤ x 1}

theorem shiftedQuadrantFinTwo_def :
    shiftedQuadrantFinTwo = {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x 0 ∧ 1 ≤ x 1} := rfl

@[simp, grind =] theorem mem_shiftedQuadrantFinTwo {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ shiftedQuadrantFinTwo ↔ 1 ≤ x 0 ∧ 1 ≤ x 1 := Iff.rfl

/-- Positive witness: `shiftedQuadrantFinTwo` is a `nonnegQuadrantFinTwo`-pseudo-cone. -/
theorem isCPseudoCone_shiftedQuadrantFinTwo :
    IsCPseudoCone nonnegQuadrantFinTwo shiftedQuadrantFinTwo := by
  let p : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  have hp : p ∈ shiftedQuadrantFinTwo := ⟨le_rfl, le_rfl⟩
  refine ⟨⟨⟨p, hp⟩,
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous),
    fun x hx y hy a b ha hb _ ↦ ⟨by change 1 ≤ a * x 0 + b * y 0; nlinarith [hx.1, hy.1],
      by change 1 ≤ a * x 1 + b * y 1; nlinarith [hx.2, hy.2]⟩,
    fun h0 ↦ by linarith [show (1 : ℝ) ≤ 0 from h0.1],
    fun y hy r hr ↦ ⟨by change 1 ≤ r * y 0; nlinarith [hy.1],
      by change 1 ≤ r * y 1; nlinarith [hy.2]⟩⟩, ?_⟩
  ext v; simp only [Set.mem_recessionCone, ProperCone.mem_toPointedCone, mem_nonnegQuadrantFinTwo]
  refine ⟨fun hv ↦ ⟨?_, ?_⟩, fun hv x hx t ht ↦
    ⟨by change 1 ≤ x 0 + t * v 0; nlinarith [hx.1, hv.1],
     by change 1 ≤ x 1 + t * v 1; nlinarith [hx.2, hv.2]⟩⟩
  · by_contra hneg; push Not at hneg
    have h0 : 1 ≤ p 0 + (-1 / v 0) * v 0 :=
      (hv p hp (-1 / v 0) (div_nonneg_of_nonpos (by norm_num) hneg.le)).1
    rw [show p 0 = 1 from rfl, div_mul_cancel₀ _ hneg.ne] at h0; linarith
  · by_contra hneg; push Not at hneg
    have h1 : 1 ≤ p 1 + (-1 / v 1) * v 1 :=
      (hv p hp (-1 / v 1) (div_nonneg_of_nonpos (by norm_num) hneg.le)).2
    rw [show p 1 = 1 from rfl, div_mul_cancel₀ _ hneg.ne] at h1; linarith

/-- Negative witness failing `0 ∉ K`: `nonnegQuadrantFinTwo` is not a pseudo-cone. -/
theorem not_isPseudoCone_nonnegQuadrantFinTwo :
    ¬ IsPseudoCone (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) :=
  fun h ↦ h.zero_notMem nonnegQuadrantFinTwo.zero_mem

/-- The compact box $[1, 2]^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
def shiftedUnitBoxFinTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 1 ≤ x 0 ∧ x 0 ≤ 2 ∧ 1 ≤ x 1 ∧ x 1 ≤ 2}

theorem shiftedUnitBoxFinTwo_def :
    shiftedUnitBoxFinTwo =
      {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x 0 ∧ x 0 ≤ 2 ∧ 1 ≤ x 1 ∧ x 1 ≤ 2} := rfl

@[simp, grind =] theorem mem_shiftedUnitBoxFinTwo {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ shiftedUnitBoxFinTwo ↔ 1 ≤ x 0 ∧ x 0 ≤ 2 ∧ 1 ≤ x 1 ∧ x 1 ≤ 2 := Iff.rfl

/-- Negative witness failing `∀ y ∈ K, ∀ r ≥ 1, r • y ∈ K`: `[1, 2]^2` is not a pseudo-cone. -/
theorem not_isPseudoCone_shiftedUnitBoxFinTwo : ¬ IsPseudoCone shiftedUnitBoxFinTwo := fun h ↦ by
  let p : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  have hp : p ∈ shiftedUnitBoxFinTwo := by
    change (1 : ℝ) ≤ p 0 ∧ p 0 ≤ 2 ∧ (1 : ℝ) ≤ p 1 ∧ p 1 ≤ 2
    rw [show p 0 = 1 from rfl, show p 1 = 1 from rfl]; norm_num
  have h30 : ((3 : ℝ) • p) 0 ≤ 2 := (h.smul_mem_of_one_le hp (by norm_num : (1 : ℝ) ≤ 3)).2.1
  have hval : ((3 : ℝ) • p) 0 = 3 := by change (3 : ℝ) * (1 : ℝ) = 3; norm_num
  linarith
end EuclideanFinTwoWitnesses
end Convex
