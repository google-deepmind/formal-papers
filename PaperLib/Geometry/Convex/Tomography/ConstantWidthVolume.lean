module

public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.BoundedVariation.Perimeter

import PaperLib.Geometry.Convex.Tomography.ConstantWidthApprox
import PaperLib.Geometry.Convex.Tomography.SupportHessianCalculus
import PaperLib.Geometry.Convex.Tomography.SupportHessianVolume
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.ParallelVolume
import TauCeti.Analysis.BoundedVariation.Translation

/-!
# The Three-Dimensional Blaschke / Chakerian–Groemer Constant-Width Volume Formula

This module proves unconditionally under standard Lean axioms the three-dimensional Blaschke
formula relating
the volume, distributional perimeter (surface area), and constant width `w` of every convex body
$K \subset \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`):

$$2\,\mathrm{vol}(K) = w\,P(K) - \frac{2\pi}{3}\,w^3.$$

Here $\mathrm{vol}(K) = \mathrm{volume.real}(K)$ and
$P(K) = (\mathrm{TauCeti.perimeter}\ \mathrm{volume}\ \top\ K).\mathrm{toReal}$.

## Proof overview

1. **Smooth strictly convex support functions (`h = h₀ + α * ‖·‖`, `α > 0`)**:
   Combining `smooth_radial_volume_formula` (for `h` and `h + R‖·‖`) with
   `smooth_parallel_shell_volume_formula` gives two cubic polynomials in `R ≥ 0` for
   `volume.real (K + R • closedBall 0 1)`. Equating coefficients yields
   $$\int_{S^2} h\,t_1(H)\,d\sigma = 2\int_{S^2} t_2(H)\,d\sigma, \qquad
     \int_{S^2} t_1(H)\,d\sigma = 2\int_{S^2} h\,d\sigma,$$
   and right differentiation at `R = 0` via
   `Convex.hasDerivWithinAt_measureReal_add_smul_closedBall` identifies
   $P(K) = \int_{S^2} t_2(H)\,d\sigma$. Under constant width $h(u) + h(-u) = w\|u\|$, antipodal
   differentiation gives $H(-u) = w P_{u^\perp} - H(u)$ and
   $t_2(H(-u)) = w^2 - w\,t_1(H(u)) + t_2(H(u))$, yielding
   $2\,\mathrm{vol}(K) = w\,P(K) - \frac{2\pi}{3}\,w^3$.
2. **General constant-width convex bodies**:
   - When `w = 0`, `K` is a singleton and both sides vanish.
   - When `w > 0`, `HasConstantWidth.exists_closedBall_subset_fin_three` translates `K` to put
     `closedBall 0 (w / 6) ⊆ K₀`, and `HasConstantWidth.exists_smooth_approx_fin_three` produces
     smooth strictly convex constant-width approximants `K_η` satisfying
     `(1 - η) • K₀ ≤ K_η ≤ (1 + η) • K₀`. Monotonicity and scaling of volume and
     perimeter (`Convex.perimeter_le_of_subset`, `TauCeti.perimeter_smul`) pass the identity
     to the limit as `η → 0⁺`.

## Main declarations

- `ConvexBody.two_mul_volume_real_eq_of_hasConstantWidth`: unconditional 3D Blaschke /
  Chakerian–Groemer constant-width volume formula.
- `ConvexBody.blaschke_formula_closedBall_witness`: positive witness on closed balls
  `closedBall 0 r` (`w = 2 * r`, `0 ≤ r`).
- `ConvexBody.blaschke_formula_singleton_zero_witness`: positive witness on `{0}` (`w = 0`).
- `ConvexBody.not_blaschke_formula_closedBall_unit_one`: negative witness showing that
  `closedBall 0 1` fails the constant-width formula at `w = 1 ≠ 2`.
- `ConvexBody.not_blaschke_formula_closedBall_of_gt`: parametric negative witness showing that
  for `0 < r` and `2 * r < w`, `closedBall 0 r` fails constant width `w` and the formula at `w`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Matrix Pointwise RealInnerProductSpace

namespace ConvexBody

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Smooth strictly convex constant-width case -/

private lemma smooth_supportBody_exists
    {h₀ : E3 → ℝ} {α : ℝ} (hα : 0 < α)
    (hh₀_diff : ContDiffOn ℝ 2 h₀ ({0}ᶜ : Set E3))
    (hh₀_hom : ∀ x (c : ℝ), 0 ≤ c → h₀ (c • x) = c * h₀ x)
    (hh₀_sub : ∀ x y, h₀ (x + y) ≤ h₀ x + h₀ y) :
    ∃ Kb : ConvexBody E3,
      (Kb : Set E3) = {y : E3 | ∀ v : E3, ⟪y, v⟫ ≤ h₀ v + α * ‖v‖} ∧
      ∀ v : E3, Kb.innerSupportFun v = h₀ v + α * ‖v‖ := by
  let h : E3 → ℝ := fun x ↦ h₀ x + α * ‖x‖
  obtain ⟨hh_diff, hh_hom, hh_sub, hM, _, _⟩ :=
    smooth_body_props hα hh₀_diff hh₀_hom hh₀_sub
  have hh_diff' : ContDiffOn ℝ 2 h ({0}ᶜ : Set E3) := hh_diff
  have hh_hom' : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x := hh_hom
  have hh_sub' : ∀ x y : E3, h (x + y) ≤ h x + h y := hh_sub
  have hne : {y : E3 | ∀ v : E3, ⟪y, v⟫ ≤ h v}.Nonempty :=
    ⟨gradient h (EuclideanSpace.single 0 1), fun v ↦
      gradient_inner_le_of_subadd hh_diff' hh_hom' hh_sub' (by simp) v⟩
  refine ⟨supportBody h hM hne, coe_supportBody h hM hne, fun v ↦ ?_⟩
  refine le_antisymm ((supportBody h hM hne).innerSupportFun_le_iff.mpr fun y hy ↦ by
    have hy' : y ∈ (supportBody h hM hne : Set E3) := hy
    rw [coe_supportBody] at hy'
    exact hy' v) ?_
  by_cases hv : v = 0
  · rw [hv]
    have h0 : h 0 = 0 := by simpa using hh_hom' 0 0 le_rfl
    change h 0 ≤ (supportBody h hM hne).innerSupportFun 0
    simp [h0]
  calc h₀ v + α * ‖v‖ = ⟪gradient h v, v⟫ := (euler_identities hh_diff' hh_hom' hv).1.symm
    _ ≤ (supportBody h hM hne).innerSupportFun v :=
      (supportBody h hM hne).inner_le_innerSupportFun v (by
        change gradient h v ∈ (supportBody h hM hne : Set E3)
        rw [coe_supportBody]
        exact fun w ↦ gradient_inner_le_of_subadd hh_diff' hh_hom' hh_sub' hv w)

private lemma smooth_parallel_set_eq
    {h₀ : E3 → ℝ} {α R : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    (hh₀_diff : ContDiffOn ℝ 2 h₀ ({0}ᶜ : Set E3))
    (hh₀_hom : ∀ x (c : ℝ), 0 ≤ c → h₀ (c • x) = c * h₀ x)
    (hh₀_sub : ∀ x y, h₀ (x + y) ≤ h₀ x + h₀ y) :
    {y : E3 | ∀ v : E3, ⟪y, v⟫ ≤ h₀ v + α * ‖v‖} +
        R • Metric.closedBall (0 : E3) 1 =
      {y : E3 | ∀ v : E3, ⟪y, v⟫ ≤ h₀ v + (α + R) * ‖v‖} := by
  obtain ⟨Kb, hKb_coe, hKb_supp⟩ :=
    smooth_supportBody_exists hα hh₀_diff hh₀_hom hh₀_sub
  have hαR : 0 < α + R := by linarith
  obtain ⟨KbR, hKbR_coe, hKbR_supp⟩ :=
    smooth_supportBody_exists hαR hh₀_diff hh₀_hom hh₀_sub
  have hbody_eq : Kb + R • closedBall (0 : E3) 1 zero_le_one = KbR := by
    rw [eq_iff_supportFun_eq]
    ext f
    set v : E3 := (InnerProductSpace.toDual ℝ E3).symm f
    have hfv : InnerProductSpace.toDual ℝ E3 v = f :=
      (InnerProductSpace.toDual ℝ E3).apply_symm_apply f
    rw [← hfv, supportFun_add, supportFun_smul_eq_mul_of_nonneg hR, supportFun_closedBall,
      map_zero, zero_add, one_mul, LinearIsometryEquiv.norm_map,
      ← Kb.innerSupportFun_eq_supportFun_toDual, hKb_supp,
      ← KbR.innerSupportFun_eq_supportFun_toDual, hKbR_supp]
    ring
  have hset := congrArg (fun C : ConvexBody E3 ↦ (C : Set E3)) hbody_eq
  rw [coe_add, coe_smul, coe_closedBall, hKb_coe, hKbR_coe] at hset
  exact hset

private lemma smooth_hessian_antipodal
    {h : E3 → ℝ} {w : ℝ}
    (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E3))
    (hcw : ∀ x : E3, h x + h (-x) = w * ‖x‖) (u : S2) :
    fderiv ℝ (gradient h) (-(u : E3)) = w • orthProjCLM u - fderiv ℝ (gradient h) u := by
  have hopen : IsOpen ({0}ᶜ : Set E3) := isClosed_singleton.isOpen_compl
  have hu : ‖(u : E3)‖ = 1 := norm_eq_of_mem_sphere u
  have hu_ne : (u : E3) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hu; norm_num at hu
  have hgrad_sum : ∀ x : E3, x ≠ 0 →
      gradient h x - gradient h (-x) = w • (‖x‖⁻¹ • x) := by
    intro x hx
    have hfd1 : HasFDerivAt h (fderiv ℝ h x) x :=
      ((hh_diff.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hfd2 : HasFDerivAt (fun y : E3 ↦ h (-y))
        ((fderiv ℝ h (-x)).comp (-ContinuousLinearMap.id ℝ E3)) x :=
      (((hh_diff.contDiffAt (hopen.mem_nhds (neg_ne_zero.mpr hx))).differentiableAt
        (by simp)).hasFDerivAt).comp x (hasFDerivAt_id x).neg
    have hfd_w :
        HasFDerivAt (fun y : E3 ↦ w * ‖y‖) (w • (‖x‖⁻¹ • innerSL ℝ x)) x :=
      (hasFDerivAt_norm_e3 hx).const_mul w
    have heq_f : (fun y : E3 ↦ h y + h (-y)) = fun y : E3 ↦ w * ‖y‖ := funext hcw
    have hadd := hfd1.add hfd2
    change HasFDerivAt (fun y : E3 ↦ h y + h (-y)) _ x at hadd
    have hu_d := (heq_f ▸ hadd).unique hfd_w
    have hdual : fderiv ℝ h x - fderiv ℝ h (-x) =
        InnerProductSpace.toDual ℝ E3 (w • (‖x‖⁻¹ • x)) := by
      ext v
      have hv := DFunLike.congr_fun hu_d v
      simp only [add_apply, ContinuousLinearMap.comp_apply, neg_apply,
        ContinuousLinearMap.id_apply, map_neg, smul_apply, innerSL_apply_apply,
        smul_eq_mul] at hv
      simp only [sub_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
      linarith
    have := congrArg (InnerProductSpace.toDual ℝ E3).symm hdual
    simpa [gradient, map_sub] using this
  have hev : (fun x : E3 ↦ w • (‖x‖⁻¹ • x)) =ᶠ[𝓝 (u : E3)]
      fun x : E3 ↦ gradient h x - gradient h (-x) := by
    filter_upwards [hopen.mem_nhds hu_ne] with x hx using (hgrad_sum x hx).symm
  have hd1 : HasFDerivAt (gradient h) (fderiv ℝ (gradient h) u) (u : E3) := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ h) (u : E3) :=
      (hh_diff.contDiffAt (hopen.mem_nhds hu_ne)).fderiv_right le_rfl
    exact (((InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.differentiableAt).comp
      (u : E3) (h1.differentiableAt one_ne_zero)).hasFDerivAt
  have hd2 : HasFDerivAt (fun x : E3 ↦ gradient h (-x))
      ((fderiv ℝ (gradient h) (-(u : E3))).comp (-ContinuousLinearMap.id ℝ E3)) (u : E3) := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ h) (-(u : E3)) :=
      (hh_diff.contDiffAt (hopen.mem_nhds (neg_ne_zero.mpr hu_ne))).fderiv_right le_rfl
    have hd_neg :=
      (((InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.differentiableAt).comp
        (-(u : E3)) (h1.differentiableAt one_ne_zero)).hasFDerivAt
    exact hd_neg.comp (u : E3) (hasFDerivAt_id (u : E3)).neg
  have hdw :
      HasFDerivAt (fun x : E3 ↦ w • (‖x‖⁻¹ • x)) (w • orthProjCLM u) (u : E3) := by
    have := (hasFDerivAt_unit_vec hu_ne).const_smul w
    rwa [hu, inv_one, one_smul, one_smul] at this
  have hsubd := hd1.sub hd2
  change HasFDerivAt (fun x : E3 ↦ gradient h x - gradient h (-x)) _ (u : E3) at hsubd
  have hcomb := (hsubd.congr_of_eventuallyEq hev).unique hdw
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv := DFunLike.congr_fun hcomb v
  simp only [sub_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg, sub_neg_eq_add, smul_apply] at hv
  exact eq_sub_of_add_eq' hv

private lemma smooth_parallel_poly_expand
    {h₀ : E3 → ℝ} {α R : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    (hh₀_diff : ContDiffOn ℝ 2 h₀ ({0}ᶜ : Set E3))
    (hh₀_hom : ∀ x (c : ℝ), 0 ≤ c → h₀ (c • x) = c * h₀ x)
    (hh₀_sub : ∀ x y, h₀ (x + y) ≤ h₀ x + h₀ y)
    {m : ℝ} (hm_pos : 0 < m) (hm : ∀ u : E3, ‖u‖ = 1 → m ≤ h₀ u + α * ‖u‖) :
    let h : E3 → ℝ := fun x ↦ h₀ x + α * ‖x‖
    let H : E3 → E3 →L[ℝ] E3 := fun x ↦ fderiv ℝ (gradient h) x
    let σ := (volume : Measure E3).toSphere
    volume.real ({y : E3 | ∀ v : E3, ⟪y, v⟫ ≤ h v} + R • Metric.closedBall (0 : E3) 1) =
      (1 / 3 : ℝ) * ((∫ u : S2, h u * trace2 (H u) ∂σ) +
        R * ((∫ u : S2, h u * trace1 (H u) ∂σ) + (∫ u : S2, trace2 (H u) ∂σ)) +
        R ^ 2 * ((∫ u : S2, h u ∂σ) + (∫ u : S2, trace1 (H u) ∂σ)) +
        R ^ 3 * (4 * Real.pi)) := by
  intro h H σ
  obtain ⟨hh_diff, hh_hom, _, _, _, hhess_eq⟩ :=
    smooth_body_props hα hh₀_diff hh₀_hom hh₀_sub
  have hh_diff' : ContDiffOn ℝ 2 h ({0}ᶜ : Set E3) := hh_diff
  have hh_hom' : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x := hh_hom
  have hopen : IsOpen ({0}ᶜ : Set E3) := isClosed_singleton.isOpen_compl
  have hH_cont : ContinuousOn H ({0}ᶜ : Set E3) := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ h) ({0}ᶜ : Set E3) := fun x hx ↦
      ((hh_diff'.contDiffAt (hopen.mem_nhds hx)).fderiv_right le_rfl).contDiffWithinAt
    have h2 : ContDiffOn ℝ 1 (gradient h) ({0}ᶜ : Set E3) :=
      (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn h1
    exact h2.continuousOn_fderiv_of_isOpen hopen le_rfl
  have hS2_ne0 (u : S2) : (u : E3) ≠ 0 := by
    intro h0; have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this
  have hH_s_cont : Continuous (fun u : S2 ↦ H u) :=
    hH_cont.comp_continuous continuous_subtypeVal hS2_ne0
  have hh_s_cont : Continuous (fun u : S2 ↦ h u) :=
    hh_diff'.continuousOn.comp_continuous continuous_subtypeVal hS2_ne0
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hint_h : Integrable (fun u : S2 ↦ h u) σ :=
    hh_s_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_t1 : Integrable (fun u : S2 ↦ trace1 (H u)) σ :=
    (continuous_trace1.comp hH_s_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_t2 : Integrable (fun u : S2 ↦ trace2 (H u)) σ :=
    (continuous_trace2.comp hH_s_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_ht1 : Integrable (fun u : S2 ↦ h u * trace1 (H u)) σ :=
    (hh_s_cont.mul (continuous_trace1.comp hH_s_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_ht2 : Integrable (fun u : S2 ↦ h u * trace2 (H u)) σ :=
    (hh_s_cont.mul (continuous_trace2.comp hH_s_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hαR : 0 < α + R := by linarith
  have hmR : ∀ u : E3, ‖u‖ = 1 → m ≤ h₀ u + (α + R) * ‖u‖ := fun u hu ↦ by
    have := hm u hu; nlinarith [norm_nonneg u]
  rw [smooth_parallel_set_eq hα hR hh₀_diff hh₀_hom hh₀_sub,
    smooth_radial_volume_formula hαR hh₀_diff hh₀_hom hh₀_sub hm_pos hmR]
  congr 1
  have hhessR : ∀ u : S2,
      fderiv ℝ (gradient (fun x : E3 ↦ h₀ x + (α + R) * ‖x‖)) u =
        H u + R • orthProjCLM u := by
    intro u
    have hu : ‖(u : E3)‖ = 1 := norm_eq_of_mem_sphere u
    have hu_ne : (u : E3) ≠ 0 := hS2_ne0 u
    have h1 := (smooth_body_props hαR hh₀_diff hh₀_hom hh₀_sub).2.2.2.2.2 u hu_ne
    have h2 := hhess_eq u hu_ne
    rw [hu, inv_one, mul_one, one_smul] at h1 h2
    dsimp only [H]
    rw [h1, h2]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change fderiv ℝ (gradient h₀) u v + (α + R) • orthProjCLM u v =
      (fderiv ℝ (gradient h₀) u v + α • orthProjCLM u v) + R • orthProjCLM u v
    module
  have hpt (u : S2) :
      (h₀ u + (α + R) * ‖(u : E3)‖) *
        trace2 (fderiv ℝ (gradient (fun x : E3 ↦ h₀ x + (α + R) * ‖x‖)) u) =
      (h u * trace2 (H u) + R * (h u * trace1 (H u) + trace2 (H u))) +
        (R ^ 2 * (h u + trace1 (H u)) + R ^ 3) := by
    have hu : ‖(u : E3)‖ = 1 := norm_eq_of_mem_sphere u
    have hu_ne : (u : E3) ≠ 0 := hS2_ne0 u
    have halg := (trace_and_det_algebra hu (H u)
      (euler_identities hh_diff' hh_hom' hu_ne).2.2.2.2
      (euler_identities hh_diff' hh_hom' hu_ne).2.2.1).2.2.1 R
    rw [hhessR u, halg.2]
    have hval : h₀ u + (α + R) * ‖(u : E3)‖ = h u + R := by dsimp [h]; rw [hu]; ring
    rw [hval]
    ring
  simp_rw [hpt]
  have ha1 := integral_add (μ := σ)
    (f := fun u : S2 ↦ h u * trace2 (H u) + R * (h u * trace1 (H u) + trace2 (H u)))
    (g := fun u : S2 ↦ R ^ 2 * (h u + trace1 (H u)) + R ^ 3)
    (hint_ht2.add ((hint_ht1.add hint_t2).const_mul _))
    (((hint_h.add hint_t1).const_mul _).add (integrable_const _))
  have ha2 := integral_add (μ := σ)
    (f := fun u : S2 ↦ h u * trace2 (H u))
    (g := fun u : S2 ↦ R * (h u * trace1 (H u) + trace2 (H u)))
    hint_ht2 ((hint_ht1.add hint_t2).const_mul _)
  have ha3 := integral_add (μ := σ)
    (f := fun u : S2 ↦ R ^ 2 * (h u + trace1 (H u)))
    (g := fun _ : S2 ↦ R ^ 3)
    ((hint_h.add hint_t1).const_mul _) (integrable_const _)
  have ha4 := integral_add (μ := σ)
    (f := fun u : S2 ↦ h u * trace1 (H u)) (g := fun u : S2 ↦ trace2 (H u))
    hint_ht1 hint_t2
  have ha5 := integral_add (μ := σ)
    (f := fun u : S2 ↦ h u) (g := fun u : S2 ↦ trace1 (H u))
    hint_h hint_t1
  rw [ha1, ha2, ha3, integral_const_mul, integral_const_mul, ha4, ha5,
    integral_const, smul_eq_mul, toSphere_fin_three_real]
  ring

private lemma smooth_minkowski_identities
    {h₀ : E3 → ℝ} {α : ℝ} (hα : 0 < α)
    (hh₀_diff : ContDiffOn ℝ 2 h₀ ({0}ᶜ : Set E3))
    (hh₀_hom : ∀ x (c : ℝ), 0 ≤ c → h₀ (c • x) = c * h₀ x)
    (hh₀_sub : ∀ x y, h₀ (x + y) ≤ h₀ x + h₀ y)
    {m : ℝ} (hm_pos : 0 < m) (hm : ∀ u : E3, ‖u‖ = 1 → m ≤ h₀ u + α * ‖u‖) :
    let h : E3 → ℝ := fun x ↦ h₀ x + α * ‖x‖
    let H : E3 → E3 →L[ℝ] E3 := fun x ↦ fderiv ℝ (gradient h) x
    let σ := (volume : Measure E3).toSphere
    let K : Set E3 := {y : E3 | ∀ v : E3, ⟪y, v⟫ ≤ h v}
    (∫ u : S2, h u * trace1 (H u) ∂σ) = 2 * (∫ u : S2, trace2 (H u) ∂σ) ∧
      (∫ u : S2, trace1 (H u) ∂σ) = 2 * (∫ u : S2, h u ∂σ) ∧
      (TauCeti.perimeter volume ⊤ K).toReal = ∫ u : S2, trace2 (H u) ∂σ := by
  intro h H σ K
  obtain ⟨Kb, hKb_coe, _⟩ := smooth_supportBody_exists hα hh₀_diff hh₀_hom hh₀_sub
  change (Kb : Set E3) = K at hKb_coe
  have hh_hom' : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x :=
    (smooth_body_props hα hh₀_diff hh₀_hom hh₀_sub).2.1
  set Ih := ∫ u : S2, h u ∂σ
  set I1 := ∫ u : S2, trace1 (H u) ∂σ
  set I2 := ∫ u : S2, trace2 (H u) ∂σ
  set Ih1 := ∫ u : S2, h u * trace1 (H u) ∂σ
  set Ih2 := ∫ u : S2, h u * trace2 (H u) ∂σ
  have hvolK : volume.real K = (1 / 3 : ℝ) * Ih2 :=
    smooth_radial_volume_formula hα hh₀_diff hh₀_hom hh₀_sub hm_pos hm
  have hpoly2 (R : ℝ) (hR : 0 ≤ R) :
      volume.real (K + R • Metric.closedBall (0 : E3) 1) =
        volume.real K + R * I2 + (R ^ 2 / 2) * I1 + (4 * Real.pi / 3) * R ^ 3 := by
    have hsub : K ⊆ K + R • Metric.closedBall (0 : E3) 1 := fun y hy ↦
      ⟨y, hy, 0, ⟨0, Metric.mem_closedBall_self zero_le_one, smul_zero _⟩, add_zero _⟩
    have hfin : volume (K + R • Metric.closedBall (0 : E3) 1) ≠ ⊤ := by
      rw [← hKb_coe]
      exact (Kb.isCompact.add ((isCompact_closedBall 0 1).smul R)).measure_lt_top.ne
    have hK_meas : MeasurableSet K := by
      rw [← hKb_coe]; exact Kb.isCompact.isClosed.measurableSet
    have hsdiff := measureReal_sdiff hsub hK_meas hfin
    have hsh := smooth_parallel_shell_volume_formula hα hh₀_diff hh₀_hom hh₀_sub hR
    linarith
  have hmatch (R : ℝ) (hR : 0 ≤ R) :
      (1 / 3 : ℝ) * (R * (Ih1 + I2) + R ^ 2 * (Ih + I1)) = R * I2 + (R ^ 2 / 2) * I1 := by
    have e1 := smooth_parallel_poly_expand hα hR hh₀_diff hh₀_hom hh₀_sub hm_pos hm
    have e2 := hpoly2 R hR
    linarith [hvolK]
  have hm1 := hmatch 1 zero_le_one
  have hm2 := hmatch 2 (by norm_num)
  have hIh1 : Ih1 = 2 * I2 := by linarith
  have hI1 : I1 = 2 * Ih := by linarith
  have hK_int : (interior K).Nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (Metric.closedBall_mem_nhds 0 hm_pos) fun y hy v ↦ ?_)⟩
    by_cases hv : v = 0
    · subst hv
      have h0 : h 0 = 0 := by simpa using hh_hom' 0 0 le_rfl
      change ⟪y, 0⟫ ≤ h 0
      simp [h0]
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u : E3 := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hvpos.ne']
    have hvu : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hvpos.ne']
    have hhm : m * ‖v‖ ≤ h v := by
      rw [hvu, hh_hom' u ‖v‖ hvpos.le, norm_smul, Real.norm_of_nonneg hvpos.le, hu, mul_one,
        mul_comm]
      exact mul_le_mul_of_nonneg_left (hm u hu) hvpos.le
    calc ⟪y, v⟫ ≤ |⟪y, v⟫| := le_abs_self _
      _ ≤ ‖y‖ * ‖v‖ := abs_real_inner_le_norm y v
      _ ≤ m * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hy) (norm_nonneg v)
      _ ≤ h v := hhm
  have hd_perim :
      HasDerivWithinAt (fun R : ℝ ↦ volume.real (K + R • Metric.closedBall (0 : E3) 1))
        (TauCeti.perimeter volume ⊤ K).toReal (Ici 0) 0 := by
    rw [← hKb_coe]
    exact Kb.convex.hasDerivWithinAt_measureReal_add_smul_closedBall Kb.isCompact
      (by rwa [hKb_coe])
  have hd_poly : HasDerivWithinAt
      (fun R : ℝ ↦ volume.real K + R * I2 + (R ^ 2 / 2) * I1 + (4 * Real.pi / 3) * R ^ 3)
      I2 (Ici 0) 0 := by
    have h1 := (((hasDerivAt_const (0 : ℝ) (volume.real K)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const I2)).add
      (((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).mul_const I1)).add
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (4 * Real.pi / 3))
    change HasDerivAt
      (fun R : ℝ ↦ volume.real K + R * I2 + (R ^ 2 / 2) * I1 + (4 * Real.pi / 3) * R ^ 3)
      _ 0 at h1
    have hval : 0 + 1 * I2 + (2 : ℕ) * (0 : ℝ) ^ (2 - 1) / 2 * I1 +
        4 * Real.pi / 3 * ((3 : ℕ) * (0 : ℝ) ^ (3 - 1)) = I2 := by norm_num
    rw [hval] at h1
    exact h1.hasDerivWithinAt
  have hd_poly' : HasDerivWithinAt
      (fun R : ℝ ↦ volume.real (K + R • Metric.closedBall (0 : E3) 1)) I2 (Ici 0) 0 :=
    hd_poly.congr (fun R hR ↦ hpoly2 R hR) (hpoly2 0 le_rfl)
  have hP_eq : (TauCeti.perimeter volume ⊤ K).toReal = I2 :=
    (hd_perim.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hd_poly'.derivWithin (uniqueDiffWithinAt_Ici 0))
  exact ⟨hIh1, hI1, hP_eq⟩

private lemma smooth_antipodal_identities
    {h : E3 → ℝ} {w : ℝ}
    (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E3))
    (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x)
    (hcw : ∀ x : E3, h x + h (-x) = w * ‖x‖) :
    let H : E3 → E3 →L[ℝ] E3 := fun x ↦ fderiv ℝ (gradient h) x
    let σ := (volume : Measure E3).toSphere
    (∫ u : S2, h u ∂σ) = 2 * Real.pi * w ∧
      (∫ u : S2, h u * trace2 (H u) ∂σ) + (∫ u : S2, h u * trace2 (H u) ∂σ) =
        4 * Real.pi * w ^ 3 - w ^ 2 * (∫ u : S2, trace1 (H u) ∂σ) +
          w * (∫ u : S2, trace2 (H u) ∂σ) - w ^ 2 * (∫ u : S2, h u ∂σ) +
          w * (∫ u : S2, h u * trace1 (H u) ∂σ) := by
  intro H σ
  have hopen : IsOpen ({0}ᶜ : Set E3) := isClosed_singleton.isOpen_compl
  have hH_cont : ContinuousOn H ({0}ᶜ : Set E3) := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ h) ({0}ᶜ : Set E3) := fun x hx ↦
      ((hh_diff.contDiffAt (hopen.mem_nhds hx)).fderiv_right le_rfl).contDiffWithinAt
    have h2 : ContDiffOn ℝ 1 (gradient h) ({0}ᶜ : Set E3) :=
      (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn h1
    exact h2.continuousOn_fderiv_of_isOpen hopen le_rfl
  have hS2_ne0 (u : S2) : (u : E3) ≠ 0 := by
    intro h0; have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this
  have hH_s_cont : Continuous (fun u : S2 ↦ H u) :=
    hH_cont.comp_continuous continuous_subtypeVal hS2_ne0
  have hh_s_cont : Continuous (fun u : S2 ↦ h u) :=
    hh_diff.continuousOn.comp_continuous continuous_subtypeVal hS2_ne0
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hint_h : Integrable (fun u : S2 ↦ h u) σ :=
    hh_s_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_t1 : Integrable (fun u : S2 ↦ trace1 (H u)) σ :=
    (continuous_trace1.comp hH_s_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_t2 : Integrable (fun u : S2 ↦ trace2 (H u)) σ :=
    (continuous_trace2.comp hH_s_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_ht1 : Integrable (fun u : S2 ↦ h u * trace1 (H u)) σ :=
    (hh_s_cont.mul (continuous_trace1.comp hH_s_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_ht2 : Integrable (fun u : S2 ↦ h u * trace2 (H u)) σ :=
    (hh_s_cont.mul (continuous_trace2.comp hH_s_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hIh_eq : (∫ u : S2, h u ∂σ) = 2 * Real.pi * w := by
    have hneg : ∫ u : S2, h (-(u : E3)) ∂σ = ∫ u : S2, h u ∂σ := integral_toSphere_neg h
    have hint_neg : Integrable (fun u : S2 ↦ h (-(u : E3))) σ :=
      (hh_diff.continuousOn.comp_continuous (continuous_neg.comp continuous_subtypeVal)
        (fun u ↦ neg_ne_zero.mpr (hS2_ne0 u))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum : (∫ u : S2, h u ∂σ) + (∫ u : S2, h u ∂σ) =
        ∫ u : S2, (h u + h (-(u : E3))) ∂σ := by
      calc (∫ u : S2, h u ∂σ) + (∫ u : S2, h u ∂σ)
          = (∫ u : S2, h u ∂σ) + ∫ u : S2, h (-(u : E3)) ∂σ := by rw [hneg]
        _ = ∫ u : S2, (h u + h (-(u : E3))) ∂σ := (integral_add hint_h hint_neg).symm
    have hcw_s (u : S2) : h u + h (-(u : E3)) = w := by
      have h1 : h u + h (-(u : E3)) = w * ‖(u : E3)‖ := hcw u
      rwa [norm_eq_of_mem_sphere u, mul_one] at h1
    simp_rw [hcw_s] at hsum
    rw [integral_const, smul_eq_mul, toSphere_fin_three_real] at hsum
    linarith
  have ht2_neg (u : S2) : trace2 (H (-(u : E3))) = w ^ 2 - w * trace1 (H u) + trace2 (H u) := by
    have hu : ‖(u : E3)‖ = 1 := norm_eq_of_mem_sphere u
    have hu_ne : (u : E3) ≠ 0 := hS2_ne0 u
    change trace2 (fderiv ℝ (gradient h) (-(u : E3))) = _
    rw [smooth_hessian_antipodal hh_diff hcw u]
    exact ((trace_and_det_algebra hu (H u)
      (euler_identities hh_diff hh_hom hu_ne).2.2.2.2
      (euler_identities hh_diff hh_hom hu_ne).2.2.1).2.2.2 w).2
  have hneg_ht2 : ∫ u : S2, h (-(u : E3)) * trace2 (H (-(u : E3))) ∂σ =
      ∫ u : S2, h u * trace2 (H u) ∂σ :=
    integral_toSphere_neg (fun x ↦ h x * trace2 (H x))
  have hint_ht2_neg : Integrable (fun u : S2 ↦ h (-(u : E3)) * trace2 (H (-(u : E3)))) σ :=
    ((hh_diff.continuousOn.comp_continuous (continuous_neg.comp continuous_subtypeVal)
        (fun u ↦ neg_ne_zero.mpr (hS2_ne0 u))).mul
      (continuous_trace2.comp (hH_cont.comp_continuous (continuous_neg.comp continuous_subtypeVal)
        (fun u ↦ neg_ne_zero.mpr (hS2_ne0 u))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum_ht2 : (∫ u : S2, h u * trace2 (H u) ∂σ) + (∫ u : S2, h u * trace2 (H u) ∂σ) =
      ∫ u : S2, (w ^ 3 - w ^ 2 * trace1 (H u) + w * trace2 (H u) - w ^ 2 * h u +
        w * (h u * trace1 (H u))) ∂σ := by
    have hsplit : (∫ u : S2, h u * trace2 (H u) ∂σ) + (∫ u : S2, h u * trace2 (H u) ∂σ) =
        ∫ u : S2, (h u * trace2 (H u) + h (-(u : E3)) * trace2 (H (-(u : E3)))) ∂σ := by
      calc (∫ u : S2, h u * trace2 (H u) ∂σ) + (∫ u : S2, h u * trace2 (H u) ∂σ)
          = (∫ u : S2, h u * trace2 (H u) ∂σ) +
              ∫ u : S2, h (-(u : E3)) * trace2 (H (-(u : E3))) ∂σ := by rw [hneg_ht2]
        _ = ∫ u : S2, (h u * trace2 (H u) + h (-(u : E3)) * trace2 (H (-(u : E3)))) ∂σ :=
            (integral_add hint_ht2 hint_ht2_neg).symm
    rw [hsplit]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    have hu : ‖(u : E3)‖ = 1 := norm_eq_of_mem_sphere u
    have hcw_u : h (-(u : E3)) = w - h u := by
      have h1 : h u + h (-(u : E3)) = w * ‖(u : E3)‖ := hcw u
      rw [hu, mul_one] at h1; linarith
    rw [hcw_u, ht2_neg u]
    ring
  have hs1 := integral_add (μ := σ)
    (f := fun u : S2 ↦ w ^ 3 - w ^ 2 * trace1 (H u) + w * trace2 (H u) - w ^ 2 * h u)
    (g := fun u : S2 ↦ w * (h u * trace1 (H u)))
    ((((integrable_const _).sub (hint_t1.const_mul _)).add
      (hint_t2.const_mul _)).sub (hint_h.const_mul _))
    (hint_ht1.const_mul _)
  have hs2 := integral_sub (μ := σ)
    (f := fun u : S2 ↦ w ^ 3 - w ^ 2 * trace1 (H u) + w * trace2 (H u))
    (g := fun u : S2 ↦ w ^ 2 * h u)
    (((integrable_const _).sub (hint_t1.const_mul _)).add (hint_t2.const_mul _))
    (hint_h.const_mul _)
  have hs3 := integral_add (μ := σ)
    (f := fun u : S2 ↦ w ^ 3 - w ^ 2 * trace1 (H u))
    (g := fun u : S2 ↦ w * trace2 (H u))
    ((integrable_const _).sub (hint_t1.const_mul _)) (hint_t2.const_mul _)
  have hs4 := integral_sub (μ := σ)
    (f := fun _ : S2 ↦ w ^ 3)
    (g := fun u : S2 ↦ w ^ 2 * trace1 (H u))
    (integrable_const _) (hint_t1.const_mul _)
  rw [hs1, hs2, hs3, hs4, integral_const, smul_eq_mul, toSphere_fin_three_real,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hsum_ht2
  exact ⟨hIh_eq, hsum_ht2⟩

private lemma smooth_blaschke_formula
    {h₀ : E3 → ℝ} {α w : ℝ} (hα : 0 < α)
    (hh₀_diff : ContDiffOn ℝ 2 h₀ ({0}ᶜ : Set E3))
    (hh₀_hom : ∀ x (c : ℝ), 0 ≤ c → h₀ (c • x) = c * h₀ x)
    (hh₀_sub : ∀ x y, h₀ (x + y) ≤ h₀ x + h₀ y)
    {m : ℝ} (hm_pos : 0 < m) (hm : ∀ u : E3, ‖u‖ = 1 → m ≤ h₀ u + α * ‖u‖)
    (hcw : ∀ x : E3, (h₀ x + α * ‖x‖) + (h₀ (-x) + α * ‖-x‖) = w * ‖x‖) :
    let K : Set E3 := {y : E3 | ∀ v : E3, ⟪y, v⟫ ≤ h₀ v + α * ‖v‖}
    2 * volume.real K =
      w * (TauCeti.perimeter volume ⊤ K).toReal - (2 * Real.pi / 3) * w ^ 3 := by
  intro K
  obtain ⟨hh_diff, hh_hom, _, _, _, _⟩ := smooth_body_props hα hh₀_diff hh₀_hom hh₀_sub
  have hvolK := smooth_radial_volume_formula hα hh₀_diff hh₀_hom hh₀_sub hm_pos hm
  obtain ⟨hIh1, hI1, hP_eq⟩ :=
    smooth_minkowski_identities hα hh₀_diff hh₀_hom hh₀_sub hm_pos hm
  obtain ⟨hIh_eq, hsum_ht2⟩ := smooth_antipodal_identities hh_diff hh_hom hcw
  rw [hvolK, hP_eq]
  dsimp only at hIh1 hI1 hIh_eq hsum_ht2 ⊢
  rw [hI1, hIh_eq, hIh1] at hsum_ht2
  linarith

/-! ### The general 3D Blaschke / Chakerian–Groemer constant-width volume formula -/

private lemma volume_real_smul_e3 {K : Set E3} {c : ℝ} (hc : 0 ≤ c) :
    volume.real (c • K) = c ^ 3 * volume.real K := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_smul volume c K,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, abs_pow, abs_of_nonneg hc,
    ENNReal.toReal_ofReal (by positivity)]

private lemma perimeter_toReal_smul_e3 {K : Set E3} {c : ℝ} (hc : 0 < c) :
    (TauCeti.perimeter volume ⊤ (c • K)).toReal =
      c ^ 2 * (TauCeti.perimeter volume ⊤ K).toReal := by
  have htop : MapsTo (fun x : E3 ↦ c • x)
      (⊤ : TopologicalSpace.Opens E3) (⊤ : TopologicalSpace.Opens E3) :=
    fun _ _ ↦ TopologicalSpace.Opens.mem_top _
  have htop' : MapsTo (fun x : E3 ↦ c⁻¹ • x)
      (⊤ : TopologicalSpace.Opens E3) (⊤ : TopologicalSpace.Opens E3) :=
    fun _ _ ↦ TopologicalSpace.Opens.mem_top _
  rw [TauCeti.perimeter_smul hc.ne' htop htop', abs_of_pos hc, finrank_euclideanSpace_fin,
    show (3 - 1 : ℕ) = 2 by rfl, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- **Three-dimensional Blaschke / Chakerian–Groemer constant-width volume formula**:
for every convex body `K` of constant width `w` in `EuclideanSpace ℝ (Fin 3)`,

$$2\,\mathrm{vol}(K) = w\,P(K) - \frac{2\pi}{3}\,w^3,$$

where $\mathrm{vol}(K) = \mathrm{volume.real}(K)$ and
$P(K) = (\mathrm{TauCeti.perimeter}\ \mathrm{volume}\ \top\ K).\mathrm{toReal}$. -/
theorem two_mul_volume_real_eq_of_hasConstantWidth
    {K : ConvexBody E3} {w : ℝ} (hw : K.HasConstantWidth w) :
    2 * volume.real (K : Set E3) =
      w * (TauCeti.perimeter volume ⊤ (K : Set E3)).toReal - (2 * Real.pi / 3) * w ^ 3 := by
  have hw0 : 0 ≤ w := hw.nonneg
  rcases hw0.eq_or_lt with rfl | hw_pos
  · obtain ⟨x₀, hx₀⟩ := hw.exists_singleton_of_zero
    rw [hx₀]
    have hvol : volume.real ({x₀} : Set E3) = 0 := by
      rw [measureReal_def, measure_singleton, ENNReal.toReal_zero]
    have hper : TauCeti.perimeter volume ⊤ ({x₀} : Set E3) = 0 := by
      have hae : ({x₀} : Set E3) =ᵐ[volume] (∅ : Set E3) :=
        ae_eq_empty.mpr (measure_singleton x₀)
      rw [TauCeti.perimeter_congr_ae (ae_restrict_of_ae hae), TauCeti.perimeter_empty]
    rw [hvol, hper, ENNReal.toReal_zero]
    ring
  -- Translate K so that closedBall 0 (w / 6) ⊆ K₀
  obtain ⟨c, hc_sub⟩ := hw.exists_closedBall_subset_fin_three hw_pos
  let S_neg : ConvexBody E3 :=
    ⟨{-c}, convex_singleton (-c), isCompact_singleton, singleton_nonempty _⟩
  let K₀ : ConvexBody E3 := K + S_neg
  have hK₀_coe : (K₀ : Set E3) = (· + c) ⁻¹' (K : Set E3) := by
    ext x
    simp only [K₀, S_neg, coe_add, Set.mem_add, mem_preimage]
    constructor
    · rintro ⟨y, hy, z, hz, hyx⟩
      have hzc : z = -c := hz
      subst hzc
      have hxy : x + c = y := by
        rw [← hyx, add_assoc, neg_add_cancel, add_zero]
      rwa [hxy]
    · intro hx
      exact ⟨x + c, hx, -c, rfl, by rw [add_assoc, add_neg_cancel, add_zero]⟩
  have hvol_eq : volume.real (K₀ : Set E3) = volume.real (K : Set E3) := by
    rw [hK₀_coe, measureReal_def, measureReal_def, measure_preimage_add_right]
  have hper_eq :
      TauCeti.perimeter volume ⊤ (K₀ : Set E3) = TauCeti.perimeter volume ⊤ (K : Set E3) := by
    have h1 : MapsTo (· + c)
        (⊤ : TopologicalSpace.Opens E3) (⊤ : TopologicalSpace.Opens E3) :=
      fun _ _ ↦ TopologicalSpace.Opens.mem_top _
    have h2 : MapsTo (· - c)
        (⊤ : TopologicalSpace.Opens E3) (⊤ : TopologicalSpace.Opens E3) :=
      fun _ _ ↦ TopologicalSpace.Opens.mem_top _
    rw [hK₀_coe, TauCeti.perimeter_preimage_add_right h1 h2]
  have hK₀_cw : K₀.HasConstantWidth w := by
    rw [hasConstantWidth_iff]
    intro f hf
    rw [width_add, (hasConstantWidth_iff.mp hw) f hf]
    have hSw : S_neg.width f = 0 := by
      rw [width_def, supportFun_def, supportFun_def]
      change sSup (f '' {-c}) + sSup ((-f) '' {-c}) = 0
      simp
    linarith
  have hball₀ : Metric.closedBall (0 : E3) (w / 6) ⊆ (K₀ : Set E3) := by
    intro x hx
    rw [hK₀_coe, mem_preimage]
    apply hc_sub
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    exact mem_closedBall_zero_iff.mp hx
  rw [← hvol_eq, ← hper_eq]
  set V := volume.real (K₀ : Set E3)
  set P := (TauCeti.perimeter volume ⊤ (K₀ : Set E3)).toReal
  -- For every η ∈ (0, 1 / 2), sandwich K₀ between (1 - η) and (1 + η)
  have hsand (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 2) :
      2 * (1 - η) ^ 3 * V ≤ w * ((1 + η) ^ 2 * P) - (2 * Real.pi / 3) * w ^ 3 ∧
      w * ((1 - η) ^ 2 * P) - (2 * Real.pi / 3) * w ^ 3 ≤ 2 * (1 + η) ^ 3 * V := by
    obtain ⟨h₀, α, hα, hh₀_diff, hh₀_hom, hh₀_sub, hcw, hlow, hsqueeze⟩ :=
      hK₀_cw.exists_smooth_approx_fin_three hw_pos (by positivity : 0 < w / 6) hball₀ hη0 hη1
    have hm_pos : 0 < (1 - η) * (w / 6) := mul_pos (by linarith) (by positivity)
    obtain ⟨Kη, hKη_coe, hKη_supp⟩ :=
      smooth_supportBody_exists hα hh₀_diff hh₀_hom hh₀_sub
    have h1η_pos : 0 < 1 - η := by linarith
    have h1pη_pos : 0 < 1 + η := by linarith
    have hle1 : (1 - η) • K₀ ≤ Kη := by
      rw [le_iff_forall_supportFun_le]
      intro f
      set v : E3 := (InnerProductSpace.toDual ℝ E3).symm f
      have hfv : InnerProductSpace.toDual ℝ E3 v = f :=
        (InnerProductSpace.toDual ℝ E3).apply_symm_apply f
      rw [← hfv, supportFun_smul_eq_mul_of_nonneg h1η_pos.le,
        ← K₀.innerSupportFun_eq_supportFun_toDual, ← Kη.innerSupportFun_eq_supportFun_toDual,
        hKη_supp]
      exact (hsqueeze v).1
    have hle2 : Kη ≤ (1 + η) • K₀ := by
      rw [le_iff_forall_supportFun_le]
      intro f
      set v : E3 := (InnerProductSpace.toDual ℝ E3).symm f
      have hfv : InnerProductSpace.toDual ℝ E3 v = f :=
        (InnerProductSpace.toDual ℝ E3).apply_symm_apply f
      rw [← hfv, supportFun_smul_eq_mul_of_nonneg h1pη_pos.le,
        ← K₀.innerSupportFun_eq_supportFun_toDual, ← Kη.innerSupportFun_eq_supportFun_toDual,
        hKη_supp]
      exact (hsqueeze v).2
    have hsub1 : (1 - η) • (K₀ : Set E3) ⊆ (Kη : Set E3) := hle1
    have hsub2 : (Kη : Set E3) ⊆ (1 + η) • (K₀ : Set E3) := hle2
    have hV1 : (1 - η) ^ 3 * V ≤ volume.real (Kη : Set E3) := by
      rw [← volume_real_smul_e3 h1η_pos.le]
      exact measureReal_mono hsub1 Kη.isCompact.measure_lt_top.ne
    have hV2 : volume.real (Kη : Set E3) ≤ (1 + η) ^ 3 * V := by
      rw [← volume_real_smul_e3 h1pη_pos.le]
      exact measureReal_mono hsub2 (K₀.isCompact.smul (1 + η)).measure_lt_top.ne
    have hP1 : (1 - η) ^ 2 * P ≤ (TauCeti.perimeter volume ⊤ (Kη : Set E3)).toReal := by
      rw [← perimeter_toReal_smul_e3 h1η_pos]
      have hle := (K₀.convex.smul (1 - η)).perimeter_le_of_subset (μ := volume) hsub1
        Kη.isCompact.isClosed.measurableSet.nullMeasurableSet
        (Kη.isCompact.measure_lt_top (μ := volume)).ne
      exact ENNReal.toReal_mono
        (Kη.convex.perimeter_lt_top (μ := volume) Kη.isCompact.isBounded).ne hle
    have hP2 : (TauCeti.perimeter volume ⊤ (Kη : Set E3)).toReal ≤ (1 + η) ^ 2 * P := by
      rw [← perimeter_toReal_smul_e3 h1pη_pos]
      have hle := Kη.convex.perimeter_le_of_subset (μ := volume) hsub2
        (K₀.isCompact.smul (1 + η)).isClosed.measurableSet.nullMeasurableSet
        ((K₀.isCompact.smul (1 + η)).measure_lt_top (μ := volume)).ne
      exact ENNReal.toReal_mono
        ((K₀.convex.smul (1 + η)).perimeter_lt_top (μ := volume)
          (K₀.isCompact.smul (1 + η)).isBounded).ne hle
    have hbl := smooth_blaschke_formula hα hh₀_diff hh₀_hom hh₀_sub hm_pos hlow hcw
    rw [← hKη_coe] at hbl
    exact ⟨by nlinarith, by nlinarith⟩
  refine le_antisymm ?_ ?_
  · have hlimL : Tendsto (fun η : ℝ ↦ 2 * (1 - η) ^ 3 * V) (𝓝[>] 0) (𝓝 (2 * V)) := by
      have : ContinuousAt (fun η : ℝ ↦ 2 * (1 - η) ^ 3 * V) 0 := by fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    have hlimR : Tendsto (fun η : ℝ ↦ w * ((1 + η) ^ 2 * P) - (2 * Real.pi / 3) * w ^ 3)
        (𝓝[>] 0) (𝓝 (w * P - (2 * Real.pi / 3) * w ^ 3)) := by
      have : ContinuousAt
          (fun η : ℝ ↦ w * ((1 + η) ^ 2 * P) - (2 * Real.pi / 3) * w ^ 3) 0 := by
        fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hlimL hlimR <|
      Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
        fun η hη ↦ (hsand η hη.1 hη.2).1
  · have hlimL : Tendsto (fun η : ℝ ↦ w * ((1 - η) ^ 2 * P) - (2 * Real.pi / 3) * w ^ 3)
        (𝓝[>] 0) (𝓝 (w * P - (2 * Real.pi / 3) * w ^ 3)) := by
      have : ContinuousAt
          (fun η : ℝ ↦ w * ((1 - η) ^ 2 * P) - (2 * Real.pi / 3) * w ^ 3) 0 := by
        fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    have hlimR : Tendsto (fun η : ℝ ↦ 2 * (1 + η) ^ 3 * V) (𝓝[>] 0) (𝓝 (2 * V)) := by
      have : ContinuousAt (fun η : ℝ ↦ 2 * (1 + η) ^ 3 * V) 0 := by fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hlimL hlimR <|
      Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
        fun η hη ↦ (hsand η hη.1 hη.2).2

/-! ### Positive and negative witnesses -/

/-- Positive witness: every closed ball `closedBall 0 r` (`0 ≤ r`) in `EuclideanSpace ℝ (Fin 3)`
has constant width `2 * r` and satisfies the Blaschke volume formula with exact volume
`(4 * π / 3) * r ^ 3` and perimeter `4 * π * r ^ 2`. -/
theorem blaschke_formula_closedBall_witness {r : ℝ} (hr : 0 ≤ r) :
    (closedBall (0 : E3) _ hr).HasConstantWidth (2 * r) ∧
      2 * volume.real ((closedBall (0 : E3) _ hr : ConvexBody E3) : Set E3) =
        (2 * r) * (TauCeti.perimeter volume ⊤
          ((closedBall (0 : E3) _ hr : ConvexBody E3) : Set E3)).toReal -
          (2 * Real.pi / 3) * (2 * r) ^ 3 := by
  have hcw := hasConstantWidth_closedBall (0 : E3) hr
  exact ⟨hcw, two_mul_volume_real_eq_of_hasConstantWidth hcw⟩

/-- Positive witness: the singleton body `{0}` in `EuclideanSpace ℝ (Fin 3)` has constant
width `0` and satisfies the Blaschke volume formula (`0 = 0`). -/
theorem blaschke_formula_singleton_zero_witness :
    (closedBall (0 : E3) 0 le_rfl).HasConstantWidth 0 ∧
      2 * volume.real ((closedBall (0 : E3) 0 le_rfl : ConvexBody E3) : Set E3) =
        0 * (TauCeti.perimeter volume ⊤
          ((closedBall (0 : E3) 0 le_rfl : ConvexBody E3) : Set E3)).toReal -
          (2 * Real.pi / 3) * (0 : ℝ) ^ 3 := by
  have h := blaschke_formula_closedBall_witness (r := 0) le_rfl
  simpa using h

/-- Negative witness: the unit closed ball `closedBall 0 1` in `EuclideanSpace ℝ (Fin 3)` does not
have constant width `1`, and the Blaschke formula fails at `w = 1` (`8π/3 ≠ 10π/3`). -/
theorem not_blaschke_formula_closedBall_unit_one :
    ¬ (closedBall (0 : E3) 1 zero_le_one).HasConstantWidth 1 ∧
      2 * volume.real ((closedBall (0 : E3) 1 zero_le_one : ConvexBody E3) : Set E3) ≠
        1 * (TauCeti.perimeter volume ⊤
          ((closedBall (0 : E3) 1 zero_le_one : ConvexBody E3) : Set E3)).toReal -
          (2 * Real.pi / 3) * (1 : ℝ) ^ 3 := by
  constructor
  · intro hw
    have h2 := hasConstantWidth_closedBall (0 : E3) zero_le_one
    set f := InnerProductSpace.toDual ℝ E3 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    have hf : ‖f‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, PiLp.norm_single, norm_one]
    have e1 := (hasConstantWidth_iff.mp hw) f hf
    have e2 := (hasConstantWidth_iff.mp h2) f hf
    linarith
  · rw [coe_closedBall, volume_real_closedBall_fin_three 0 zero_le_one,
      perimeter_closedBall_fin_three 0 zero_le_one]
    intro heq
    have hpi : 0 < Real.pi := Real.pi_pos
    linarith

/-- Parametric negative witness: for every `r > 0` and `w > 2 * r`, the closed ball
`closedBall 0 r` fails to have constant width `w` and fails the Blaschke volume formula at `w`
because `LHS - RHS = (2 * π / 3) * (w - 2 * r) * (w ^ 2 + 2 * r * w - 2 * r ^ 2) > 0`. -/
theorem not_blaschke_formula_closedBall_of_gt {r w : ℝ} (hr : 0 < r) (hw : 2 * r < w) :
    ¬ (closedBall (0 : E3) _ hr.le).HasConstantWidth w ∧
      2 * volume.real ((closedBall (0 : E3) _ hr.le : ConvexBody E3) : Set E3) ≠
        w * (TauCeti.perimeter volume ⊤
          ((closedBall (0 : E3) _ hr.le : ConvexBody E3) : Set E3)).toReal -
          (2 * Real.pi / 3) * w ^ 3 := by
  constructor
  · intro hcw
    have h2 := hasConstantWidth_closedBall (0 : E3) hr.le
    set f := InnerProductSpace.toDual ℝ E3 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    have hf : ‖f‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, PiLp.norm_single, norm_one]
    have e1 := (hasConstantWidth_iff.mp hcw) f hf
    have e2 := (hasConstantWidth_iff.mp h2) f hf
    linarith
  · rw [coe_closedBall, volume_real_closedBall_fin_three 0 hr.le,
      perimeter_closedBall_fin_three 0 hr.le]
    intro heq
    have hfac :
        2 * (4 * Real.pi / 3 * r ^ 3) - (w * (4 * Real.pi * r ^ 2) - 2 * Real.pi / 3 * w ^ 3) =
          (2 * Real.pi / 3) * (w - 2 * r) * (w ^ 2 + 2 * r * w - 2 * r ^ 2) := by
      ring
    have hpos1 : 0 < 2 * Real.pi / 3 := by positivity
    have hpos2 : 0 < w - 2 * r := sub_pos.mpr hw
    have hpos3 : 0 < w ^ 2 + 2 * r * w - 2 * r ^ 2 := by nlinarith
    have hgt : 0 < (2 * Real.pi / 3) * (w - 2 * r) * (w ^ 2 + 2 * r * w - 2 * r ^ 2) := by
      positivity
    linarith

end ConvexBody
