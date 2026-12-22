module

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Convex.Tomography.SupportHessianCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Radial Volume and Parallel-Shell Formulas for Smooth Support Functions in `ℝ³`

For a twice continuously differentiable positively 1-homogeneous subadditive function
`h₀ : ℝ³ → ℝ` and a uniform-convexity shift `α > 0`, let `h(x) = h₀(x) + α * ‖x‖`,
`H(x) = fderiv ℝ (gradient h) x`, and `K = {y | ∀ v, ⟪y, v⟫ ≤ h v}`.

Using the change-of-variables theorem (`MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image`)
and polar disintegration (`TauCeti.setIntegral_ball_zero_eq_integral_Ioo` and
`TauCeti.integral_eq_integral_Ioi_integral_toSphere`), this module proves two integral identities:

1. **Radial support-map volume formula (`smooth_radial_volume_formula`)**: the map
   `F(x) = ‖x‖ • gradient h x` maps `ball 0 1 \ {0}` bijectively onto `interior K \ {0}` with
   Jacobian determinant `h(u) * trace2 (H u)`, yielding
   $$\mathrm{vol}(K) = \frac{1}{3} \int_{S^2} h(u)\,t_2(H(u))\,d\sigma(u).$$
2. **Parallel-shell volume formula (`smooth_parallel_shell_volume_formula`)**: for every `R ≥ 0`,
   the outer normal map `G(x) = gradient h x + (1 - ‖x‖⁻¹) • x` maps `{1 < ‖x‖ ≤ 1 + R}`
   bijectively onto `(K + R • closedBall 0 1) \ K` with Jacobian determinant
   `‖x‖⁻² * (t₂(H u) + (‖x‖ - 1) t₁(H u) + (‖x‖ - 1)²)`, yielding
   $$\mathrm{vol}((K + R\overline{B}_1) \setminus K) = R \int_{S^2} t_2(H(u))\,d\sigma +
     \frac{R^2}{2} \int_{S^2} t_1(H(u))\,d\sigma + \frac{4\pi}{3}\,R^3.$$

## Main declarations

- `ConvexBody.smooth_radial_volume_formula`: volume integral of a smooth strictly convex body.
- `ConvexBody.smooth_parallel_shell_volume_formula`: cubic Steiner formula for the outer shell.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Matrix Pointwise RealInnerProductSpace

namespace ConvexBody

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Shared strict-convexity, regularity, and positivity setup -/

private lemma smooth_hessian_continuousOn
    {h : E3 → ℝ} (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E3)) :
    ContinuousOn (fun x ↦ fderiv ℝ (gradient h) x) ({0}ᶜ : Set E3) := by
  have hopen : IsOpen ({0}ᶜ : Set E3) := isClosed_singleton.isOpen_compl
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ h) ({0}ᶜ : Set E3) := fun x hx ↦
    ((hh_diff.contDiffAt (hopen.mem_nhds hx)).fderiv_right le_rfl).contDiffWithinAt
  have h2 : ContDiffOn ℝ 1 (gradient h) ({0}ᶜ : Set E3) :=
    (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn h1
  exact h2.continuousOn_fderiv_of_isOpen hopen le_rfl

private lemma smooth_gradient_hasFDerivAt
    {h : E3 → ℝ} (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E3)) {x : E3} (hx : x ≠ 0) :
    HasFDerivAt (gradient h) (fderiv ℝ (gradient h) x) x := by
  have hopen : IsOpen ({0}ᶜ : Set E3) := isClosed_singleton.isOpen_compl
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ h) x :=
    (hh_diff.contDiffAt (hopen.mem_nhds hx)).fderiv_right le_rfl
  have h2 : DifferentiableAt ℝ (gradient h) x :=
    ((InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.differentiableAt).comp x
      (h1.differentiableAt one_ne_zero)
  exact h2.hasFDerivAt

private lemma smooth_closedBall_subset_support
    {h : E3 → ℝ} (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x)
    {m : ℝ} (hm : ∀ u : E3, ‖u‖ = 1 → m ≤ h u) :
    Metric.closedBall (0 : E3) m ⊆ {y : E3 | ∀ v : E3, ⟪y, v⟫ ≤ h v} := by
  intro y hy v
  rw [mem_closedBall_zero_iff] at hy
  by_cases hv : v = 0
  · subst hv
    have h0 : h 0 = 0 := by simpa using hh_hom 0 0 le_rfl
    simp [h0]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set u : E3 := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hvpos.ne']
  have hvu : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hvpos.ne']
  have hhm : m * ‖v‖ ≤ h v := by
    rw [hvu, hh_hom u ‖v‖ hvpos.le, norm_smul, Real.norm_of_nonneg hvpos.le, hu, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_left (hm u hu) hvpos.le
  calc ⟪y, v⟫ ≤ |⟪y, v⟫| := le_abs_self _
    _ ≤ ‖y‖ * ‖v‖ := abs_real_inner_le_norm y v
    _ ≤ m * ‖v‖ := mul_le_mul_of_nonneg_right hy (norm_nonneg v)
    _ ≤ h v := hhm

private lemma smooth_gradient_inj_on_sphere
    {h₀ : E3 → ℝ} {α : ℝ} (hα : 0 < α)
    (hh₀_diff : ContDiffOn ℝ 2 h₀ ({0}ᶜ : Set E3))
    (hh₀_hom : ∀ x (c : ℝ), 0 ≤ c → h₀ (c • x) = c * h₀ x)
    (hh₀_sub : ∀ x y, h₀ (x + y) ≤ h₀ x + h₀ y)
    {u₁ u₂ : E3} (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1)
    (heq : gradient (fun x ↦ h₀ x + α * ‖x‖) u₁ = gradient (fun x ↦ h₀ x + α * ‖x‖) u₂) :
    u₁ = u₂ := by
  let h : E3 → ℝ := fun x ↦ h₀ x + α * ‖x‖
  obtain ⟨hh_diff, hh_hom, _, _, hgrad_eq, _⟩ :=
    smooth_body_props hα hh₀_diff hh₀_hom hh₀_sub
  by_contra hne
  have hu1 : u₁ ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; norm_num at h1
  have hu2 : u₂ ≠ 0 := by intro h0; rw [h0, norm_zero] at h2; norm_num at h2
  have hlt : ⟪gradient h u₁, u₂⟫ < h u₂ := by
    change ⟪gradient (fun x ↦ h₀ x + α * ‖x‖) u₁, u₂⟫ < h₀ u₂ + α * ‖u₂‖
    rw [hgrad_eq u₁ hu1, h1, inv_one, one_smul, inner_add_left, real_inner_smul_left]
    have hle0 := gradient_inner_le_of_subadd hh₀_diff hh₀_hom hh₀_sub hu1 u₂
    have hlt' : ⟪u₁, u₂⟫ < 1 := by
      have hsq : 0 < ‖u₁ - u₂‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
      have hexp : ‖u₁ - u₂‖ ^ 2 = 2 - 2 * ⟪u₁, u₂⟫ := by
        rw [norm_sub_sq_real, h1, h2]; ring
      linarith
    rw [h2, mul_one]
    nlinarith
  have hatt : ⟪gradient h u₂, u₂⟫ = h u₂ := (euler_identities hh_diff hh_hom hu2).1
  change gradient h u₁ = gradient h u₂ at heq
  rw [heq, hatt] at hlt
  exact lt_irrefl _ hlt

private lemma smooth_trace_pos
    {h₀ : E3 → ℝ} {α : ℝ} (hα : 0 < α)
    (hh₀_diff : ContDiffOn ℝ 2 h₀ ({0}ᶜ : Set E3))
    (hh₀_hom : ∀ x (c : ℝ), 0 ≤ c → h₀ (c • x) = c * h₀ x)
    (hh₀_sub : ∀ x y, h₀ (x + y) ≤ h₀ x + h₀ y)
    {u : E3} (hu : ‖u‖ = 1) :
    let H := fderiv ℝ (gradient (fun x ↦ h₀ x + α * ‖x‖)) u
    0 < trace1 H ∧ 0 < trace2 H := by
  let h : E3 → ℝ := fun x ↦ h₀ x + α * ‖x‖
  obtain ⟨hh_diff, hh_hom, _, _, _, hhess_eq⟩ :=
    smooth_body_props hα hh₀_diff hh₀_hom hh₀_sub
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
  have heul := euler_identities hh_diff hh_hom hu_ne
  refine trace_pos_of_posDef hu (fderiv ℝ (gradient h) u) heul.2.2.2.2 heul.2.2.1 hα
    fun v hv ↦ ?_
  change α * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient (fun x ↦ h₀ x + α * ‖x‖)) u v, v⟫
  rw [hhess_eq u hu_ne, hu, inv_one, mul_one, one_smul]
  change α * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient h₀) u v + α • orthProjCLM u v, v⟫
  rw [orthProjCLM_apply, hv, zero_smul, sub_zero, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  linarith [hessian_nonneg_of_subadd hh₀_diff hh₀_hom hh₀_sub hu_ne v]

private lemma norm_unit_smul {x : E3} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']

private lemma s2_ne_zero (u : S2) : (u : E3) ≠ 0 := by
  intro h0; have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this

/-! ### Part A: Radial support-map volume formula -/

/-- Radial support-map volume formula for a smooth strictly convex body
`K = {y | ∀ v, ⟪y, v⟫ ≤ h₀ v + α * ‖v‖}` containing a positive ball around the origin. -/
theorem smooth_radial_volume_formula
    {h₀ : E3 → ℝ} {α : ℝ} (hα : 0 < α)
    (hh₀_diff : ContDiffOn ℝ 2 h₀ ({0}ᶜ : Set E3))
    (hh₀_hom : ∀ x (c : ℝ), 0 ≤ c → h₀ (c • x) = c * h₀ x)
    (hh₀_sub : ∀ x y, h₀ (x + y) ≤ h₀ x + h₀ y)
    {m : ℝ} (hm_pos : 0 < m) (hm : ∀ u : E3, ‖u‖ = 1 → m ≤ h₀ u + α * ‖u‖) :
    let h : E3 → ℝ := fun x ↦ h₀ x + α * ‖x‖
    let H : E3 → E3 →L[ℝ] E3 := fun x ↦ fderiv ℝ (gradient h) x
    let K : Set E3 := {y : E3 | ∀ v : E3, ⟪y, v⟫ ≤ h v}
    volume.real K =
      (1 / 3 : ℝ) * ∫ u : S2, h u * trace2 (H u) ∂(volume : Measure E3).toSphere := by
  intro h H K
  obtain ⟨hh_diff, hh_hom, hh_sub, hM, _, _⟩ :=
    smooth_body_props hα hh₀_diff hh₀_hom hh₀_sub
  have hh_diff' : ContDiffOn ℝ 2 h ({0}ᶜ : Set E3) := hh_diff
  have hh_hom' : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x := hh_hom
  have hh_sub' : ∀ x y : E3, h (x + y) ≤ h x + h y := hh_sub
  have hgrad_mem (x : E3) (hx : x ≠ 0) : gradient h x ∈ K := fun v ↦
    gradient_inner_le_of_subadd hh_diff' hh_hom' hh_sub' hx v
  have hne : K.Nonempty := ⟨gradient h (EuclideanSpace.single 0 1), hgrad_mem _ (by simp)⟩
  let Kb : ConvexBody E3 := supportBody h hM hne
  have hKb_coe : (Kb : Set E3) = K := coe_supportBody h hM hne
  have hball_sub : Metric.closedBall (0 : E3) m ⊆ K :=
    smooth_closedBall_subset_support hh_hom' hm
  have hH_cont : ContinuousOn H ({0}ᶜ : Set E3) := smooth_hessian_continuousOn hh_diff'
  have h_sphere_cont : Continuous (fun u : S2 ↦ h u) :=
    hh_diff'.continuousOn.comp_continuous continuous_subtypeVal s2_ne_zero
  have ht2_cont : Continuous (fun u : S2 ↦ trace2 (H u)) :=
    continuous_trace2.comp (hH_cont.comp_continuous continuous_subtypeVal s2_ne_zero)
  let F : E3 → E3 := fun x ↦ ‖x‖ • gradient h x
  let DF : E3 → E3 →L[ℝ] E3 := fun x ↦
    (innerSL ℝ (‖x‖⁻¹ • x)).smulRight (gradient h (‖x‖⁻¹ • x)) + H (‖x‖⁻¹ • x)
  have hF_deriv : ∀ x ∈ Metric.ball (0 : E3) 1 \ {0}, HasFDerivAt F (DF x) x := by
    intro x hx
    have hx_ne : x ≠ 0 := hx.2
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    set u : E3 := ‖x‖⁻¹ • x
    have hu_ne : u ≠ 0 := smul_ne_zero (inv_ne_zero hpos.ne') hx_ne
    have hxu : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hpos.ne']
    have heul := euler_identities hh_diff' hh_hom' hu_ne
    have hgrad_x : gradient h x = gradient h u := by
      conv_lhs => rw [hxu]
      exact heul.2.1 hpos
    have hH_x : H x = ‖x‖⁻¹ • H u := by
      change fderiv ℝ (gradient h) x = _
      conv_lhs => rw [hxu]
      exact heul.2.2.2.1 hpos
    have hsm := (hasFDerivAt_norm_e3 hx_ne).smul (smooth_gradient_hasFDerivAt hh_diff' hx_ne)
    change HasFDerivAt F _ x at hsm
    convert hsm using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change ⟪u, v⟫ • gradient h u + H u v =
      ‖x‖ • H x v + (‖x‖⁻¹ * ⟪x, v⟫) • gradient h x
    rw [hgrad_x, hH_x, smul_apply, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_comm]
    congr 1
    simp [u, real_inner_smul_left]
  have hDF_det {x : E3} (hx : x ≠ 0) :
      |(DF x).toLinearMap.det| = h (‖x‖⁻¹ • x) * trace2 (H (‖x‖⁻¹ • x)) := by
    set u : E3 := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := norm_unit_smul hx
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
    have heul := euler_identities hh_diff' hh_hom' hu_ne
    have halg := (trace_and_det_algebra hu (H u) heul.2.2.2.2 heul.2.2.1).1 (gradient h u)
    have hgu : ⟪u, gradient h u⟫ = h u := by rw [real_inner_comm]; exact heul.1
    have hdet : (DF x).toLinearMap.det = h u * trace2 (H u) := by
      change ((innerSL ℝ u).smulRight (gradient h u) + H u).toLinearMap.det = _
      rw [halg, hgu]
    rw [hdet, abs_of_pos (mul_pos (lt_of_lt_of_le hm_pos (hm u hu))
      (smooth_trace_pos hα hh₀_diff hh₀_hom hh₀_sub hu).2)]
  have hF_inj : InjOn F (Metric.ball (0 : E3) 1 \ {0}) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have h1_ne : x₁ ≠ 0 := hx₁.2
    have h2_ne : x₂ ≠ 0 := hx₂.2
    have r1_pos : 0 < ‖x₁‖ := norm_pos_iff.mpr h1_ne
    have r2_pos : 0 < ‖x₂‖ := norm_pos_iff.mpr h2_ne
    set u₁ : E3 := ‖x₁‖⁻¹ • x₁
    set u₂ : E3 := ‖x₂‖⁻¹ • x₂
    have hu1 : ‖u₁‖ = 1 := norm_unit_smul h1_ne
    have hu2 : ‖u₂‖ = 1 := norm_unit_smul h2_ne
    have hu1_ne : u₁ ≠ 0 := by intro h0; rw [h0, norm_zero] at hu1; norm_num at hu1
    have hu2_ne : u₂ ≠ 0 := by intro h0; rw [h0, norm_zero] at hu2; norm_num at hu2
    have hg1 : gradient h x₁ = gradient h u₁ := by
      conv_lhs => rw [show x₁ = ‖x₁‖ • u₁ by simp [u₁, smul_smul, mul_inv_cancel₀ r1_pos.ne']]
      exact (euler_identities hh_diff' hh_hom' hu1_ne).2.1 r1_pos
    have hg2 : gradient h x₂ = gradient h u₂ := by
      conv_lhs => rw [show x₂ = ‖x₂‖ • u₂ by simp [u₂, smul_smul, mul_inv_cancel₀ r2_pos.ne']]
      exact (euler_identities hh_diff' hh_hom' hu2_ne).2.1 r2_pos
    have hF_eq : ‖x₁‖ • gradient h u₁ = ‖x₂‖ • gradient h u₂ := by
      simpa [F, hg1, hg2] using heq
    have hle21 : ‖x₂‖ ≤ ‖x₁‖ := by
      have h_in := congrArg (fun z ↦ ⟪z, u₂⟫) hF_eq
      simp only [real_inner_smul_left] at h_in
      rw [(euler_identities hh_diff' hh_hom' hu2_ne).1] at h_in
      have hle := hgrad_mem u₁ hu1_ne u₂
      have hm2 : 0 < h u₂ := lt_of_lt_of_le hm_pos (hm u₂ hu2)
      nlinarith
    have hle12 : ‖x₁‖ ≤ ‖x₂‖ := by
      have h_in := congrArg (fun z ↦ ⟪z, u₁⟫) hF_eq
      simp only [real_inner_smul_left] at h_in
      rw [(euler_identities hh_diff' hh_hom' hu1_ne).1] at h_in
      have hle := hgrad_mem u₂ hu2_ne u₁
      have hm1 : 0 < h u₁ := lt_of_lt_of_le hm_pos (hm u₁ hu1)
      nlinarith
    have hr_eq : ‖x₁‖ = ‖x₂‖ := le_antisymm hle12 hle21
    have hgu_eq : gradient h u₁ = gradient h u₂ :=
      smul_right_injective E3 r1_pos.ne' (hr_eq ▸ hF_eq)
    have hu_eq : u₁ = u₂ :=
      smooth_gradient_inj_on_sphere hα hh₀_diff hh₀_hom hh₀_sub hu1 hu2 hgu_eq
    calc x₁ = ‖x₁‖ • u₁ := by simp [u₁, smul_smul, mul_inv_cancel₀ r1_pos.ne']
      _ = ‖x₂‖ • u₂ := by rw [hr_eq, hu_eq]
      _ = x₂ := by simp [u₂, smul_smul, mul_inv_cancel₀ r2_pos.ne']
  have hF_img : F '' (Metric.ball (0 : E3) 1 \ {0}) = interior K \ {0} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx_ball, hx_ne⟩, rfl⟩
      have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      have hr_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx_ball
      set u : E3 := ‖x‖⁻¹ • x
      have hu : ‖u‖ = 1 := norm_unit_smul hx_ne
      have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
      have hg : gradient h x = gradient h u := by
        conv_lhs => rw [show x = ‖x‖ • u by simp [u, smul_smul, mul_inv_cancel₀ hr_pos.ne']]
        exact (euler_identities hh_diff' hh_hom' hu_ne).2.1 hr_pos
      refine ⟨?_, ?_⟩
      · rw [mem_interior_iff_mem_nhds]
        refine Filter.mem_of_superset (Metric.closedBall_mem_nhds (F x)
          (mul_pos (sub_pos.mpr hr_lt) hm_pos)) fun z hz ↦ ?_
        have hzx : ‖z - F x‖ ≤ (1 - ‖x‖) * m := by simpa [dist_eq_norm] using hz
        have hw_mem : ((1 - ‖x‖)⁻¹ • (z - F x)) ∈ K := hball_sub (by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg
            (inv_nonneg.mpr (sub_pos.mpr hr_lt).le), inv_mul_le_iff₀ (sub_pos.mpr hr_lt)]
          exact hzx)
        have hcomb : z = ‖x‖ • gradient h x + (1 - ‖x‖) • ((1 - ‖x‖)⁻¹ • (z - F x)) := by
          rw [smul_smul, mul_inv_cancel₀ (sub_pos.mpr hr_lt).ne', one_smul]
          simp [F]
        rw [hcomb, ← hKb_coe]
        exact Kb.convex (by rw [hKb_coe]; exact hgrad_mem x hx_ne) (by rwa [hKb_coe])
          hr_pos.le (sub_pos.mpr hr_lt).le (by ring)
      · intro h0
        have hin : ⟪F x, u⟫ = 0 := by rw [h0, inner_zero_left]
        have hval : ⟪F x, u⟫ = ‖x‖ * h u := by
          calc ⟪F x, u⟫ = ‖x‖ * ⟪gradient h u, u⟫ := by simp only [F, hg, real_inner_smul_left]
            _ = ‖x‖ * h u := by rw [(euler_identities hh_diff' hh_hom' hu_ne).1]
        have hpos' : 0 < ‖x‖ * h u := mul_pos hr_pos (lt_of_lt_of_le hm_pos (hm u hu))
        linarith
    · rintro ⟨hy_int, hy_ne⟩
      have hyK : y ∈ K := interior_subset hy_int
      obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
      set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ t • y ∈ K}
      have hS_ne : S.Nonempty := ⟨1, zero_le_one, by simpa using hyK⟩
      obtain ⟨M, hM0, hMb⟩ := hM
      have hS_bdd : BddAbove S := by
        refine ⟨M / ‖y‖, fun t ⟨ht0, hty⟩ ↦ ?_⟩
        have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
        rw [le_div_iff₀ hypos]
        have hty_norm : ‖t • y‖ ≤ M := by
          by_cases hty0 : t • y = 0
          · rw [hty0, norm_zero]; exact hM0
          have hsq : ‖t • y‖ ^ 2 ≤ M * ‖t • y‖ := by
            rw [← real_inner_self_eq_norm_sq]; exact (hty (t • y)).trans (hMb (t • y))
          nlinarith [norm_pos_iff.mpr hty0]
        rw [norm_smul, Real.norm_of_nonneg ht0] at hty_norm
        exact hty_norm
      set t₀ : ℝ := sSup S
      have ht0_gt : 1 < t₀ := by
        have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
        set ε : ℝ := δ / (2 * ‖y‖)
        have hε : 0 < ε := by positivity
        have hmem : (1 + ε) • y ∈ K := by
          apply hδsub
          rw [mem_ball, dist_eq_norm]
          have : (1 + ε) • y - y = ε • y := by module
          rw [this, norm_smul, Real.norm_of_nonneg hε.le]
          simp only [ε]
          field_simp [hypos.ne']
          linarith
        exact lt_of_lt_of_le (by linarith) (le_csSup hS_bdd ⟨by linarith, hmem⟩)
      have ht0_pos : 0 < t₀ := lt_trans zero_lt_one ht0_gt
      have ht0_mem : t₀ • y ∈ K := by
        have hK_cl : IsClosed K := by rw [← hKb_coe]; exact Kb.isCompact.isClosed
        have hcl : IsClosed S :=
          isClosed_Ici.inter (hK_cl.preimage (continuous_id.smul continuous_const))
        exact (hcl.csSup_mem hS_ne hS_bdd).2
      have hmin_cont : Continuous (fun u : S2 ↦ h u - ⟪t₀ • y, (u : E3)⟫) :=
        h_sphere_cont.sub (continuous_const.inner continuous_subtypeVal)
      have hS2_ne : (univ : Set S2).Nonempty :=
        ⟨⟨EuclideanSpace.single 0 1, by simp⟩, mem_univ _⟩
      have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
      obtain ⟨u₀, _, hu₀_min⟩ := isCompact_univ.exists_isMinOn hS2_ne hmin_cont.continuousOn
      have hval0 : h u₀ - ⟪t₀ • y, (u₀ : E3)⟫ = 0 := by
        have hge : 0 ≤ h u₀ - ⟪t₀ • y, (u₀ : E3)⟫ := sub_nonneg.mpr (ht0_mem u₀)
        by_contra hne0
        have hpos_gap : 0 < h u₀ - ⟪t₀ • y, (u₀ : E3)⟫ := lt_of_le_of_ne hge (Ne.symm hne0)
        set η : ℝ := (h u₀ - ⟪t₀ • y, (u₀ : E3)⟫) / (‖y‖ + 1)
        have hη : 0 < η := by positivity
        have hmem : (t₀ + η) • y ∈ K := by
          intro v
          by_cases hv : v = 0
          · subst hv
            have h0 : h 0 = 0 := by simpa using hh_hom' 0 0 le_rfl
            simp [h0]
          have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          let u : S2 := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (norm_unit_smul hv)⟩
          have hvu : v = ‖v‖ • (u : E3) := by
            simp [u, smul_smul, mul_inv_cancel₀ hvpos.ne']
          have hgap_u : h u₀ - ⟪t₀ • y, (u₀ : E3)⟫ ≤ h u - ⟪t₀ • y, (u : E3)⟫ :=
            hu₀_min (mem_univ u)
          have hyu : ⟪y, (u : E3)⟫ ≤ ‖y‖ := by
            calc ⟪y, (u : E3)⟫ ≤ |⟪y, (u : E3)⟫| := le_abs_self _
              _ ≤ ‖y‖ * ‖(u : E3)‖ := abs_real_inner_le_norm _ _
              _ = ‖y‖ := by rw [norm_eq_of_mem_sphere u, mul_one]
          have hstep : ⟪(t₀ + η) • y, (u : E3)⟫ ≤ h u := by
            rw [add_smul, inner_add_left, real_inner_smul_left, real_inner_smul_left]
            have hηy : η * ‖y‖ ≤ h u₀ - ⟪t₀ • y, (u₀ : E3)⟫ := by
              simp only [η]
              rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < ‖y‖ + 1)]
              nlinarith [norm_nonneg y]
            have hηin : η * ⟪y, (u : E3)⟫ ≤ η * ‖y‖ := mul_le_mul_of_nonneg_left hyu hη.le
            simp only [real_inner_smul_left] at hgap_u hηy
            linarith
          rw [hvu, hh_hom' u ‖v‖ hvpos.le, real_inner_smul_right]
          exact mul_le_mul_of_nonneg_left hstep hvpos.le
        have hle := le_csSup hS_bdd ⟨by linarith, hmem⟩
        linarith
      have hu0_norm : ‖(u₀ : E3)‖ = 1 := norm_eq_of_mem_sphere u₀
      have hu0_ne : (u₀ : E3) ≠ 0 := s2_ne_zero u₀
      have ht0y_eq : t₀ • y = gradient h u₀ :=
        unique_attainment_of_smooth hh_diff' hu0_ne ht0_mem (sub_eq_zero.mp hval0).symm
      refine ⟨t₀⁻¹ • (u₀ : E3), ?_, ?_⟩
      · refine ⟨?_, smul_ne_zero (inv_ne_zero ht0_pos.ne') hu0_ne⟩
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0_pos.le),
          hu0_norm, mul_one, inv_lt_one_iff₀]
        exact Or.inr ht0_gt
      · dsimp only [F]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0_pos.le), hu0_norm, mul_one,
          (euler_identities hh_diff' hh_hom' hu0_ne).2.1 (inv_pos.mpr ht0_pos), ← ht0y_eq,
          inv_smul_smul₀ ht0_pos.ne']
  have hs_meas : MeasurableSet (Metric.ball (0 : E3) 1 \ {0}) :=
    measurableSet_ball.diff (measurableSet_singleton 0)
  have hcov := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image (μ := volume) hs_meas
    (f := F) (f' := DF) (fun x hx ↦ (hF_deriv x hx).hasFDerivWithinAt) hF_inj
  rw [hF_img] at hcov
  have hvol_eq : volume (interior K \ {0}) = volume K := by
    have hdiff1 : volume (K \ interior K) = 0 := by
      have hsub : K \ interior K ⊆ frontier K := fun x ⟨hxK, hxint⟩ ↦ ⟨subset_closure hxK, hxint⟩
      have hfr : volume (frontier K) = 0 := by
        rw [← hKb_coe]; exact Kb.convex.addHaar_frontier volume
      exact measure_mono_null hsub hfr
    have h1 : interior K \ {0} =ᵐ[volume] K := by
      rw [ae_eq_set]
      have h0 : (interior K \ {0}) \ K = ∅ :=
        sdiff_eq_empty.mpr (sdiff_subset.trans interior_subset)
      refine ⟨by rw [h0, measure_empty], ?_⟩
      have hsub : K \ (interior K \ {0}) ⊆ (K \ interior K) ∪ {0} := by
        intro x ⟨hxK, hxn⟩
        by_cases hx0 : x = 0
        · exact Or.inr hx0
        · exact Or.inl ⟨hxK, fun hxi ↦ hxn ⟨hxi, hx0⟩⟩
      exact measure_mono_null hsub (measure_union_null hdiff1 (measure_singleton 0))
    exact measure_congr h1
  rw [hvol_eq] at hcov
  let φ : E3 → ℝ := fun x ↦ h (‖x‖⁻¹ • x) * trace2 (H (‖x‖⁻¹ • x))
  have hφ_nonneg : ∀ x ≠ 0, 0 ≤ φ x := by
    intro x hx
    have hu : ‖‖x‖⁻¹ • x‖ = 1 := norm_unit_smul hx
    exact mul_nonneg (le_of_lt (lt_of_lt_of_le hm_pos (hm _ hu)))
      (smooth_trace_pos hα hh₀_diff hh₀_hom hh₀_sub hu).2.le
  have hball_ae : (Metric.ball (0 : E3) 1 \ {0} : Set E3) =ᵐ[volume] Metric.ball (0 : E3) 1 :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton 0))
  have hφ_int : IntegrableOn φ (Metric.ball (0 : E3) 1) volume := by
    have hbdd : ∃ B ≥ 0, ∀ u : S2, |h u * trace2 (H u)| ≤ B := by
      have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
        (h_sphere_cont.mul ht2_cont).continuousOn
      exact ⟨max B 0, le_max_right _ _, fun u ↦ by
        have := hB u (mem_univ u)
        simpa [Real.norm_eq_abs] using this.trans (le_max_left _ _)⟩
    obtain ⟨B, _, hB⟩ := hbdd
    refine Integrable.mono' (integrableOn_const (C := B) measure_ball_lt_top.ne) ?_ ?_
    · have hcont_on : ContinuousOn φ ({0}ᶜ : Set E3) := by
        have hunit : ContinuousOn (fun x : E3 ↦ ‖x‖⁻¹ • x) ({0}ᶜ : Set E3) :=
          (continuous_norm.continuousOn.inv₀
            fun (x : E3) (hx : x ∈ ({0}ᶜ : Set E3)) ↦ norm_ne_zero_iff.mpr hx).smul
            continuousOn_id
        have hm_sub : MapsTo (fun x : E3 ↦ ‖x‖⁻¹ • x) ({0}ᶜ : Set E3) ({0}ᶜ : Set E3) :=
          fun x hx ↦ smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx)) hx
        exact (hh_diff'.continuousOn.comp hunit hm_sub).mul
          (continuous_trace2.comp_continuousOn (hH_cont.comp hunit hm_sub))
      have hae : AEStronglyMeasurable φ (volume.restrict (Metric.ball (0 : E3) 1 \ {0})) :=
        (hcont_on.mono fun _ (hx : _ ∈ Metric.ball (0 : E3) 1 \ {0}) ↦ hx.2).aestronglyMeasurable
          hs_meas
      rwa [Measure.restrict_congr_set hball_ae] at hae
    · filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E3)))] with x _ hx0
      exact hB ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_unit_smul hx0)⟩
  have hreal : volume.real K = ∫ x in Metric.ball (0 : E3) 1, φ x := by
    have hl : ∫⁻ x in Metric.ball (0 : E3) 1, ENNReal.ofReal (φ x) = volume K := by
      rw [← hcov, ← Measure.restrict_congr_set hball_ae]
      refine setLIntegral_congr_fun hs_meas fun x hx ↦ ?_
      dsimp only [φ]
      rw [← hDF_det hx.2]
    rw [measureReal_def, ← hl, ← ofReal_integral_eq_lintegral_ofReal hφ_int]
    · rw [ENNReal.toReal_ofReal]
      refine integral_nonneg_of_ae (ae_restrict_of_ae ?_)
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E3))] with x hx
      exact hφ_nonneg x hx
    · filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E3)))] with
        x hx
      exact hφ_nonneg x hx
  rw [hreal, TauCeti.setIntegral_ball_zero_eq_integral_Ioo hφ_int, finrank_euclideanSpace_fin]
  have hinner (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      (∫ u : S2, φ (s • (u : E3)) ∂(volume : Measure E3).toSphere) =
        ∫ u : S2, h u * trace2 (H u) ∂(volume : Measure E3).toSphere := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have hsu : ‖s • (u : E3)‖⁻¹ • (s • (u : E3)) = (u : E3) := by
      rw [norm_smul, Real.norm_of_nonneg hs.1.le, norm_eq_of_mem_sphere u, mul_one,
        inv_smul_smul₀ hs.1.ne']
    dsimp only [φ]
    rw [hsu]
  rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [smul_eq_mul, hinner s hs]]
  rw [integral_mul_const]
  have hint : ∫ s in Ioo (0 : ℝ) 1, s ^ (3 - 1) = 1 / 3 := by
    rw [show (3 - 1 : ℕ) = 2 by rfl, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
  rw [hint]

/-! ### Part B: Outer parallel-shell volume formula -/

/-- Outer parallel-shell Steiner volume formula for a smooth strictly convex body
`K = {y | ∀ v, ⟪y, v⟫ ≤ h₀ v + α * ‖v‖}` and radius `R ≥ 0`. -/
theorem smooth_parallel_shell_volume_formula
    {h₀ : E3 → ℝ} {α : ℝ} (hα : 0 < α)
    (hh₀_diff : ContDiffOn ℝ 2 h₀ ({0}ᶜ : Set E3))
    (hh₀_hom : ∀ x (c : ℝ), 0 ≤ c → h₀ (c • x) = c * h₀ x)
    (hh₀_sub : ∀ x y, h₀ (x + y) ≤ h₀ x + h₀ y)
    {R : ℝ} (hR : 0 ≤ R) :
    let h : E3 → ℝ := fun x ↦ h₀ x + α * ‖x‖
    let H : E3 → E3 →L[ℝ] E3 := fun x ↦ fderiv ℝ (gradient h) x
    let K : Set E3 := {y : E3 | ∀ v : E3, ⟪y, v⟫ ≤ h v}
    volume.real ((K + R • Metric.closedBall (0 : E3) 1) \ K) =
      R * (∫ u : S2, trace2 (H u) ∂(volume : Measure E3).toSphere) +
      (R ^ 2 / 2) * (∫ u : S2, trace1 (H u) ∂(volume : Measure E3).toSphere) +
      (4 * Real.pi / 3) * R ^ 3 := by
  intro h H K
  rcases hR.eq_or_lt with rfl | hR_pos
  · simp
  obtain ⟨hh_diff, hh_hom, hh_sub, hM, _, _⟩ :=
    smooth_body_props hα hh₀_diff hh₀_hom hh₀_sub
  have hh_diff' : ContDiffOn ℝ 2 h ({0}ᶜ : Set E3) := hh_diff
  have hh_hom' : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x := hh_hom
  have hh_sub' : ∀ x y : E3, h (x + y) ≤ h x + h y := hh_sub
  have hgrad_mem (x : E3) (hx : x ≠ 0) : gradient h x ∈ K := fun v ↦
    gradient_inner_le_of_subadd hh_diff' hh_hom' hh_sub' hx v
  have hne : K.Nonempty := ⟨gradient h (EuclideanSpace.single 0 1), hgrad_mem _ (by simp)⟩
  let Kb : ConvexBody E3 := supportBody h hM hne
  have hKb_coe : (Kb : Set E3) = K := coe_supportBody h hM hne
  have hH_cont : ContinuousOn H ({0}ᶜ : Set E3) := smooth_hessian_continuousOn hh_diff'
  have ht1_cont : Continuous (fun u : S2 ↦ trace1 (H u)) :=
    continuous_trace1.comp (hH_cont.comp_continuous continuous_subtypeVal s2_ne_zero)
  have ht2_cont : Continuous (fun u : S2 ↦ trace2 (H u)) :=
    continuous_trace2.comp (hH_cont.comp_continuous continuous_subtypeVal s2_ne_zero)
  let G : E3 → E3 := fun x ↦ gradient h x + (1 - ‖x‖⁻¹) • x
  let DG : E3 → E3 →L[ℝ] E3 := fun x ↦
    (innerSL ℝ (‖x‖⁻¹ • x)).smulRight (‖x‖⁻¹ • x) +
      ‖x‖⁻¹ • (H (‖x‖⁻¹ • x) + (‖x‖ - 1) • orthProjCLM (‖x‖⁻¹ • x))
  let A : Set E3 := {x : E3 | 1 < ‖x‖ ∧ ‖x‖ ≤ 1 + R}
  have hA_meas : MeasurableSet A :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hG_deriv : ∀ x ∈ A, HasFDerivAt G (DG x) x := by
    intro x hx
    have hpos : 0 < ‖x‖ := lt_trans zero_lt_one hx.1
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hpos
    set u : E3 := ‖x‖⁻¹ • x
    have hu_ne : u ≠ 0 := smul_ne_zero (inv_ne_zero hpos.ne') hx_ne
    have hxu : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hpos.ne']
    have hH_x : H x = ‖x‖⁻¹ • H u := by
      change fderiv ℝ (gradient h) x = _
      conv_lhs => rw [hxu]
      exact (euler_identities hh_diff' hh_hom' hu_ne).2.2.2.1 hpos
    have hsub_eq : G = fun y : E3 ↦ gradient h y + (y - ‖y‖⁻¹ • y) := by
      ext y; simp [G, sub_smul]
    rw [hsub_eq]
    have hdiff := (smooth_gradient_hasFDerivAt hh_diff' hx_ne).add
      ((hasFDerivAt_id x).sub (hasFDerivAt_unit_vec hx_ne))
    change HasFDerivAt (fun y : E3 ↦ gradient h y + (y - ‖y‖⁻¹ • y)) _ x at hdiff
    convert hdiff using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [DG, add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, orthProjCLM_apply]
    change ⟪u, v⟫ • u + ‖x‖⁻¹ • (H u v + (‖x‖ - 1) • (v - ⟪u, v⟫ • u)) =
      H x v + (v - ‖x‖⁻¹ • (v - ⟪u, v⟫ • u))
    rw [hH_x, smul_apply]
    have hr : ‖x‖⁻¹ * (‖x‖ - 1) = 1 - ‖x‖⁻¹ := by field_simp [hpos.ne']
    rw [smul_add, smul_smul ‖x‖⁻¹ (‖x‖ - 1), hr]
    module
  have hDG_det {x : E3} (hx : 1 < ‖x‖) :
      |(DG x).toLinearMap.det| = ‖x‖⁻¹ ^ 2 *
        (trace2 (H (‖x‖⁻¹ • x)) + (‖x‖ - 1) * trace1 (H (‖x‖⁻¹ • x)) + (‖x‖ - 1) ^ 2) := by
    have hpos : 0 < ‖x‖ := lt_trans zero_lt_one hx
    set u : E3 := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := norm_unit_smul (norm_pos_iff.mp hpos)
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
    have heul := euler_identities hh_diff' hh_hom' hu_ne
    have hdet : (DG x).toLinearMap.det = ‖x‖⁻¹ ^ 2 *
        (trace2 (H u) + (‖x‖ - 1) * trace1 (H u) + (‖x‖ - 1) ^ 2) :=
      (trace_and_det_algebra hu (H u) heul.2.2.2.2 heul.2.2.1).2.1 ‖x‖
    have hpos_val : 0 < ‖x‖⁻¹ ^ 2 *
        (trace2 (H u) + (‖x‖ - 1) * trace1 (H u) + (‖x‖ - 1) ^ 2) := by
      have ⟨ht1, ht2⟩ := smooth_trace_pos hα hh₀_diff hh₀_hom hh₀_sub hu
      have hr1 : 0 < ‖x‖ - 1 := sub_pos.mpr hx
      positivity
    rw [hdet, abs_of_pos hpos_val]
  have hnearest {u : E3} (hu : ‖u‖ = 1) {d : ℝ} (hd : 0 < d) {z : E3} (hz : z ∈ K) :
      ‖(gradient h u + d • u) - gradient h u‖ ^ 2 + ‖gradient h u - z‖ ^ 2 ≤
        ‖(gradient h u + d • u) - z‖ ^ 2 := by
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
    have hgu : ⟪u, gradient h u⟫ = h u := by
      rw [real_inner_comm]; exact (euler_identities hh_diff' hh_hom' hu_ne).1
    have hinner : 0 ≤ ⟪d • u, gradient h u - z⟫ := by
      rw [real_inner_smul_left, inner_sub_right, hgu, real_inner_comm z u]
      exact mul_nonneg hd.le (sub_nonneg.mpr (hz u))
    have hsplit : (gradient h u + d • u) - z = d • u + (gradient h u - z) := by abel
    have hcancel : (gradient h u + d • u) - gradient h u = d • u := by abel
    rw [hsplit, hcancel, norm_add_sq_real]
    linarith
  have hG_inj : InjOn G A := by
    intro x₁ hx₁ x₂ hx₂ heq
    have h1_gt : 1 < ‖x₁‖ := hx₁.1
    have h2_gt : 1 < ‖x₂‖ := hx₂.1
    have r1_pos : 0 < ‖x₁‖ := lt_trans zero_lt_one h1_gt
    have r2_pos : 0 < ‖x₂‖ := lt_trans zero_lt_one h2_gt
    set u₁ : E3 := ‖x₁‖⁻¹ • x₁
    set u₂ : E3 := ‖x₂‖⁻¹ • x₂
    have hu1 : ‖u₁‖ = 1 := norm_unit_smul (norm_pos_iff.mp r1_pos)
    have hu2 : ‖u₂‖ = 1 := norm_unit_smul (norm_pos_iff.mp r2_pos)
    have hu1_ne : u₁ ≠ 0 := by intro h0; rw [h0, norm_zero] at hu1; norm_num at hu1
    have hu2_ne : u₂ ≠ 0 := by intro h0; rw [h0, norm_zero] at hu2; norm_num at hu2
    have hG1 : G x₁ = gradient h u₁ + (‖x₁‖ - 1) • u₁ := by
      have hg1 : gradient h x₁ = gradient h u₁ := by
        conv_lhs => rw [show x₁ = ‖x₁‖ • u₁ by simp [u₁, smul_smul, mul_inv_cancel₀ r1_pos.ne']]
        exact (euler_identities hh_diff' hh_hom' hu1_ne).2.1 r1_pos
      simp only [G, hg1, u₁, smul_smul]
      congr 2; field_simp [r1_pos.ne']
    have hG2 : G x₂ = gradient h u₂ + (‖x₂‖ - 1) • u₂ := by
      have hg2 : gradient h x₂ = gradient h u₂ := by
        conv_lhs => rw [show x₂ = ‖x₂‖ • u₂ by simp [u₂, smul_smul, mul_inv_cancel₀ r2_pos.ne']]
        exact (euler_identities hh_diff' hh_hom' hu2_ne).2.1 r2_pos
      simp only [G, hg2, u₂, smul_smul]
      congr 2; field_simp [r2_pos.ne']
    have hn1 := hnearest hu1 (sub_pos.mpr h1_gt) (hgrad_mem u₂ hu2_ne)
    have hn2 := hnearest hu2 (sub_pos.mpr h2_gt) (hgrad_mem u₁ hu1_ne)
    rw [← hG1, heq, hG2] at hn1
    have hsub_eq : gradient h u₁ = gradient h u₂ := by
      have hsym : ‖gradient h u₂ - gradient h u₁‖ = ‖gradient h u₁ - gradient h u₂‖ :=
        norm_sub_rev _ _
      rw [hsym] at hn2
      have hsq0 : ‖gradient h u₁ - gradient h u₂‖ ^ 2 ≤ 0 := by linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))
    have hu_eq : u₁ = u₂ :=
      smooth_gradient_inj_on_sphere hα hh₀_diff hh₀_hom hh₀_sub hu1 hu2 hsub_eq
    have hd_eq : (‖x₁‖ - 1) • u₁ = (‖x₂‖ - 1) • u₁ := by
      have h12 := hG1.symm.trans (heq.trans hG2)
      rw [hsub_eq, ← hu_eq] at h12
      exact add_left_cancel h12
    have hr_eq : ‖x₁‖ = ‖x₂‖ := by
      have := smul_left_injective ℝ hu1_ne hd_eq
      linarith
    calc x₁ = ‖x₁‖ • u₁ := by simp [u₁, smul_smul, mul_inv_cancel₀ r1_pos.ne']
      _ = ‖x₂‖ • u₂ := by rw [hr_eq, hu_eq]
      _ = x₂ := by simp [u₂, smul_smul, mul_inv_cancel₀ r2_pos.ne']
  have hG_img : G '' A = (K + R • Metric.closedBall (0 : E3) 1) \ K := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      have hpos : 0 < ‖x‖ := lt_trans zero_lt_one hx1
      set u : E3 := ‖x‖⁻¹ • x
      have hu : ‖u‖ = 1 := norm_unit_smul (norm_pos_iff.mp hpos)
      have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
      have hg : gradient h x = gradient h u := by
        conv_lhs => rw [show x = ‖x‖ • u by simp [u, smul_smul, mul_inv_cancel₀ hpos.ne']]
        exact (euler_identities hh_diff' hh_hom' hu_ne).2.1 hpos
      have hGx : G x = gradient h u + (‖x‖ - 1) • u := by
        simp only [G, hg, u, smul_smul]
        congr 2; field_simp [hpos.ne']
      rw [hGx]
      refine ⟨?_, ?_⟩
      · refine ⟨gradient h u, hgrad_mem u hu_ne, (‖x‖ - 1) • u, ?_, rfl⟩
        refine ⟨(R⁻¹ * (‖x‖ - 1)) • u, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one,
            inv_mul_le_iff₀ hR_pos, mul_one]
          linarith
        · change R • ((R⁻¹ * (‖x‖ - 1)) • u) = (‖x‖ - 1) • u
          rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul]
      · intro hmem
        have hle := hmem u
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
          (euler_identities hh_diff' hh_hom' hu_ne).1] at hle
        linarith
    · rintro ⟨⟨z, hzK, _, ⟨b, hb, rfl⟩, rfl⟩, hyK⟩
      have hy_dist : ‖(z + R • b) - z‖ ≤ R := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR_pos.le]
        exact mul_le_of_le_one_right hR_pos.le (mem_closedBall_zero_iff.mp hb)
      set y := z + R • b
      have hyK' : y ∉ K := hyK
      have hK_cpt_body : IsCompact K := by rw [← hKb_coe]; exact Kb.isCompact
      have hK_conv : Convex ℝ K := by rw [← hKb_coe]; exact Kb.convex
      obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK_cpt_body.exists_isMinOn hne
        (f := fun w : E3 ↦ dist y w) (continuous_const.dist continuous_id).continuousOn
      have hd_le : ‖y - z₀‖ ≤ R := by
        have h1 := hz₀_min hzK
        change dist y z₀ ≤ dist y z at h1
        rw [dist_eq_norm, dist_eq_norm] at h1
        exact h1.trans hy_dist
      have hd_pos : 0 < ‖y - z₀‖ := by
        refine norm_pos_iff.mpr fun h0 ↦ hyK' ?_
        have : y = z₀ := sub_eq_zero.mp h0
        rwa [this]
      set d : ℝ := ‖y - z₀‖
      set u : E3 := d⁻¹ • (y - z₀)
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hd_pos.ne']
      have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
      have hsupp : ∀ w ∈ K, ⟪w, u⟫ ≤ ⟪z₀, u⟫ := by
        intro w hw
        have hquad : ∀ t ∈ Icc (0 : ℝ) 1,
            ‖y - z₀‖ ^ 2 ≤ ‖(y - z₀) - t • (w - z₀)‖ ^ 2 := fun t ht ↦ by
          have hmem : (1 - t) • z₀ + t • w ∈ K :=
            hK_conv hz₀K hw (sub_nonneg.mpr ht.2) ht.1 (by ring)
          have hmin := hz₀_min hmem
          change dist y z₀ ≤ dist y ((1 - t) • z₀ + t • w) at hmin
          have hrew : y - ((1 - t) • z₀ + t • w) = (y - z₀) - t • (w - z₀) := by module
          rw [dist_eq_norm, dist_eq_norm, hrew] at hmin
          exact pow_le_pow_left₀ (norm_nonneg _) hmin 2
        have hin : ⟪y - z₀, w - z₀⟫ ≤ 0 := by
          by_contra hgt
          rw [not_le] at hgt
          have hne_w : w - z₀ ≠ 0 := by
            intro h0; rw [h0, inner_zero_right] at hgt; exact lt_irrefl 0 hgt
          set t := min (1 : ℝ) (⟪y - z₀, w - z₀⟫ / ‖w - z₀‖ ^ 2)
          have ht_pos : 0 < t :=
            lt_min zero_lt_one (div_pos hgt (pow_pos (norm_pos_iff.mpr hne_w) 2))
          have ht_le1 : t ≤ 1 := min_le_left _ _
          have hq := hquad t ⟨ht_pos.le, ht_le1⟩
          conv_rhs at hq => rw [norm_sub_sq_real]
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, real_inner_smul_right] at hq
          have ht_bound : t * ‖w - z₀‖ ^ 2 ≤ ⟪y - z₀, w - z₀⟫ := by
            calc t * ‖w - z₀‖ ^ 2
                ≤ (⟪y - z₀, w - z₀⟫ / ‖w - z₀‖ ^ 2) * ‖w - z₀‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
              _ = ⟪y - z₀, w - z₀⟫ := by field_simp [(norm_pos_iff.mpr hne_w).ne']
          nlinarith
        have : ⟪y - z₀, w - z₀⟫ = d * (⟪w, u⟫ - ⟪z₀, u⟫) := by
          rw [← inner_sub_left, real_inner_comm u (w - z₀)]
          simp only [u, real_inner_smul_left]
          field_simp [hd_pos.ne']
        nlinarith
      have hz0_att : ⟪z₀, u⟫ = h u := by
        refine le_antisymm (hz₀K u) ?_
        have hgu := hsupp (gradient h u) (hgrad_mem u hu_ne)
        rwa [(euler_identities hh_diff' hh_hom' hu_ne).1] at hgu
      have hz0_eq : z₀ = gradient h u := unique_attainment_of_smooth hh_diff' hu_ne hz₀K hz0_att
      refine ⟨(1 + d) • u, ?_, ?_⟩
      · change 1 < ‖(1 + d) • u‖ ∧ ‖(1 + d) • u‖ ≤ 1 + R
        rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + d), hu, mul_one]
        exact ⟨by linarith, by linarith⟩
      · change G ((1 + d) • u) = y
        have h1d_pos : 0 < 1 + d := by linarith
        have hnorm : ‖(1 + d) • u‖ = 1 + d := by
          rw [norm_smul, Real.norm_of_nonneg h1d_pos.le, hu, mul_one]
        simp only [G, hnorm, (euler_identities hh_diff' hh_hom' hu_ne).2.1 h1d_pos, ← hz0_eq,
          smul_smul]
        have hcoeff : (1 - (1 + d)⁻¹) * (1 + d) = d := by field_simp [h1d_pos.ne']; ring
        rw [hcoeff]
        simp only [u, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul, add_sub_cancel]
  have hcovG := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image (μ := volume) hA_meas
    (f := G) (f' := DG) (fun x hx ↦ (hG_deriv x hx).hasFDerivWithinAt) hG_inj
  rw [hG_img] at hcovG
  let ψ : E3 → ℝ := fun x ↦ ‖x‖⁻¹ ^ 2 *
    (trace2 (H (‖x‖⁻¹ • x)) + (‖x‖ - 1) * trace1 (H (‖x‖⁻¹ • x)) + (‖x‖ - 1) ^ 2)
  have hψ_nonneg : ∀ x ∈ A, 0 ≤ ψ x := by
    intro x hx
    have hpos : 0 < ‖x‖ := lt_trans zero_lt_one hx.1
    have hu : ‖‖x‖⁻¹ • x‖ = 1 := norm_unit_smul (norm_pos_iff.mp hpos)
    have ⟨ht1, ht2⟩ := smooth_trace_pos hα hh₀_diff hh₀_hom hh₀_sub hu
    have hr1 : 0 < ‖x‖ - 1 := sub_pos.mpr hx.1
    dsimp [ψ]; positivity
  have hψ_int : IntegrableOn ψ A volume := by
    have hA_cont : ContinuousOn ψ ({0}ᶜ : Set E3) := by
      have h1 : ContinuousOn (fun x : E3 ↦ ‖x‖⁻¹) ({0}ᶜ : Set E3) :=
        continuous_norm.continuousOn.inv₀
          fun (x : E3) (hx : x ∈ ({0}ᶜ : Set E3)) ↦ norm_ne_zero_iff.mpr hx
      have hunit : ContinuousOn (fun x : E3 ↦ ‖x‖⁻¹ • x) ({0}ᶜ : Set E3) :=
        h1.smul continuousOn_id
      have hm_sub : MapsTo (fun x : E3 ↦ ‖x‖⁻¹ • x) ({0}ᶜ : Set E3) ({0}ᶜ : Set E3) :=
        fun x hx ↦ smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx)) hx
      exact (h1.pow 2).mul
        (((continuous_trace2.comp_continuousOn (hH_cont.comp hunit hm_sub)).add
          ((continuous_norm.continuousOn.sub continuousOn_const).mul
            (continuous_trace1.comp_continuousOn (hH_cont.comp hunit hm_sub)))).add
          ((continuous_norm.continuousOn.sub continuousOn_const).pow 2))
    have hK_cpt : IsCompact {x : E3 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + R} :=
      (isCompact_closedBall (0 : E3) (1 + R)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
        (fun x hx ↦ mem_closedBall_zero_iff.mpr hx.2)
    have hsub : {x : E3 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + R} ⊆ ({0}ᶜ : Set E3) := by
      intro x hx h0
      rw [Set.mem_singleton_iff] at h0
      have := hx.1; rw [h0, norm_zero] at this; norm_num at this
    exact ((hA_cont.mono hsub).integrableOn_compact hK_cpt).mono_set fun x hx ↦ ⟨hx.1.le, hx.2⟩
  have hreal_G : volume.real ((K + R • Metric.closedBall (0 : E3) 1) \ K) = ∫ x in A, ψ x := by
    have hl : ∫⁻ x in A, ENNReal.ofReal (ψ x) =
        volume ((K + R • Metric.closedBall (0 : E3) 1) \ K) := by
      rw [← hcovG]
      refine setLIntegral_congr_fun hA_meas fun x hx ↦ ?_
      dsimp only [ψ]
      rw [← hDG_det hx.1]
    rw [measureReal_def, ← hl, ← ofReal_integral_eq_lintegral_ofReal hψ_int]
    · rw [ENNReal.toReal_ofReal (setIntegral_nonneg hA_meas hψ_nonneg)]
    · filter_upwards [ae_restrict_mem hA_meas] with x hx using hψ_nonneg x hx
  rw [hreal_G, ← integral_indicator hA_meas,
    TauCeti.integral_eq_integral_Ioi_integral_toSphere _ (hψ_int.integrable_indicator hA_meas),
    finrank_euclideanSpace_fin]
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hS2_t1 : Integrable (fun u : S2 ↦ trace1 (H u)) (volume : Measure E3).toSphere :=
    ht1_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hS2_t2 : Integrable (fun u : S2 ↦ trace2 (H u)) (volume : Measure E3).toSphere :=
    ht2_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set I1 := ∫ u : S2, trace1 (H u) ∂(volume : Measure E3).toSphere
  set I2 := ∫ u : S2, trace2 (H u) ∂(volume : Measure E3).toSphere
  have hslice : ∀ r ∈ Ioi (0 : ℝ),
      r ^ (3 - 1) • (∫ u : S2, A.indicator ψ (r • (u : E3)) ∂(volume : Measure E3).toSphere) =
        (Ioc 1 (1 + R)).indicator
          (fun r : ℝ ↦ I2 + (r - 1) * I1 + (r - 1) ^ 2 * (4 * Real.pi)) r := by
    intro r (hr : 0 < r)
    by_cases hmem : r ∈ Ioc 1 (1 + R)
    · rw [indicator_of_mem hmem]
      have hru (u : S2) : r • (u : E3) ∈ A := by
        change 1 < ‖r • (u : E3)‖ ∧ ‖r • (u : E3)‖ ≤ 1 + R
        rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere u, mul_one]
        exact hmem
      have hinner : ∫ u : S2, A.indicator ψ (r • (u : E3)) ∂(volume : Measure E3).toSphere =
          r⁻¹ ^ 2 * (I2 + (r - 1) * I1 + (r - 1) ^ 2 * (4 * Real.pi)) := by
        have hpt : (fun u : S2 ↦ A.indicator ψ (r • (u : E3))) =
            fun u : S2 ↦ r⁻¹ ^ 2 * (trace2 (H u) + (r - 1) * trace1 (H u) + (r - 1) ^ 2) := by
          ext u
          rw [indicator_of_mem (hru u)]
          have hnu : ‖r • (u : E3)‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere u, mul_one]
          have hsu : ‖r • (u : E3)‖⁻¹ • (r • (u : E3)) = (u : E3) := by
            rw [hnu, inv_smul_smul₀ hr.ne']
          dsimp only [ψ]
          rw [hsu, hnu]
        rw [hpt, integral_const_mul]
        congr 1
        have hadd1 := integral_add (μ := (volume : Measure E3).toSphere)
          (f := fun u : S2 ↦ trace2 (H u) + (r - 1) * trace1 (H u))
          (g := fun _ : S2 ↦ (r - 1) ^ 2)
          (hS2_t2.add (hS2_t1.const_mul _)) (integrable_const _)
        have hadd2 := integral_add (μ := (volume : Measure E3).toSphere)
          (f := fun u : S2 ↦ trace2 (H u))
          (g := fun u : S2 ↦ (r - 1) * trace1 (H u))
          hS2_t2 (hS2_t1.const_mul _)
        rw [hadd1, hadd2, integral_const_mul, integral_const, smul_eq_mul,
          toSphere_fin_three_real, mul_comm (4 * Real.pi)]
      rw [hinner, smul_eq_mul, show (3 - 1 : ℕ) = 2 by rfl]
      field_simp [hr.ne']
    · rw [indicator_of_notMem hmem]
      have h0 : ∀ u : S2, A.indicator ψ (r • (u : E3)) = 0 := fun u ↦ by
        refine indicator_of_notMem (fun hru ↦ hmem ?_) _
        have hnorm : ‖r • (u : E3)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere u, mul_one]
        exact ⟨hnorm ▸ hru.1, hnorm ▸ hru.2⟩
      simp [h0]
  have hsubI : Ioc 1 (1 + R) ⊆ Ioi (0 : ℝ) := fun r hr ↦ lt_trans zero_lt_one hr.1
  rw [setIntegral_congr_fun measurableSet_Ioi hslice, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr hsubI,
    ← intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ 1 + R)]
  have hint1 : ∫ r in (1 : ℝ)..(1 + R), (r - 1) = R ^ 2 / 2 := by
    have := intervalIntegral.integral_comp_sub_right (f := fun x : ℝ ↦ x)
      (a := (1 : ℝ)) (b := 1 + R) 1
    rw [sub_self, add_sub_cancel_left] at this
    rw [this, integral_id]
    ring
  have hint2 : ∫ r in (1 : ℝ)..(1 + R), (r - 1) ^ 2 = R ^ 3 / 3 := by
    have := intervalIntegral.integral_comp_sub_right (f := fun x : ℝ ↦ x ^ 2)
      (a := (1 : ℝ)) (b := 1 + R) 1
    rw [sub_self, add_sub_cancel_left] at this
    rw [this, integral_pow]
    norm_num
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ (x - 1) * I1) volume 1 (1 + R) :=
    ((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ (x - 1) ^ 2 * (4 * Real.pi)) volume 1 (1 + R) :=
    (((continuous_id.sub continuous_const).pow 2).mul continuous_const).intervalIntegrable _ _
  have hadd1 := intervalIntegral.integral_add
    (f := fun x : ℝ ↦ I2 + (x - 1) * I1)
    (g := fun x : ℝ ↦ (x - 1) ^ 2 * (4 * Real.pi))
    (intervalIntegrable_const.add hi1) hi2
  have hadd2 := intervalIntegral.integral_add
    (f := fun _ : ℝ ↦ I2) (g := fun x : ℝ ↦ (x - 1) * I1)
    intervalIntegrable_const hi1
  rw [hadd1, hadd2, intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hint1, hint2]
  ring

end ConvexBody
