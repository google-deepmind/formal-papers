/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.SpaceTimeHierarchy
public import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear
public import TauCeti.Analysis.PDE.Parabolic.Holder.Trace

import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.HolderNemytskii
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicLocalization
import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Forward
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Holder.Algebra
import TauCeti.Analysis.PDE.Parabolic.Holder.Smooth

/-!
# Interior Radial Cutoff, Initial-Data Bound, and Base Difference-Quotient Step

Under standard Lean axioms, provides smooth radial cutoffs, uniform `C^{2, α}` initial-slice and
`HolderSpace α` difference-quotient bounds (`α ∈ (0, 1]`), and the base interior Hadamard
difference-quotient bootstrap step for `w_succ = F_ext (bootJetOf w)`.

## Main declarations

* `PaperLib.Analysis.PDE.exists_smooth_radial_cutoff`
* `PaperLib.Analysis.PDE.norm_spatialTrace_cutoff_diffQuot_le`
* `PaperLib.Analysis.PDE.matrixPartialDeriv_fderiv_eq`
* `PaperLib.Analysis.PDE.exists_holderSpace_of_smooth_compactSupport`
* `PaperLib.Analysis.PDE.diffQuotSpatial_val_norm_le`
* `PaperLib.Analysis.PDE.diffQuotSpatial_dx_norm_le`
* `PaperLib.Analysis.PDE.interior_diffQuot_base`
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter Function Matrix Metric Set Topology TauCeti TauCeti.PDE ParabolicSpaceTime
  ParabolicC2HolderSpace
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction

private abbrev JetSpace (n : ℕ) : Type := EuclideanSpace ℝ (Fin n) × BootJet4 n

private abbrev diffQuot {n : ℕ} {α : ℝ≥0} {a b : ℝ} (hab : a < b) (s : Fin n) (h : ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab :=
  h⁻¹ • (translateLIE α ℝ hab (h • EuclideanSpace.single s 1) u - u)

private lemma slabSpaceMap_addRight_eq {n : ℕ} {a b : ℝ} (v : EuclideanSpace ℝ (Fin n))
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    slabSpaceMap (IsometryEquiv.addRight v) p = slabMk (p.val.space + v) (slabTime p) := by
  conv_lhs => rw [← slabMk_space_slabTime p]
  rw [slabSpaceMap_slabMk]; rfl

private lemma diffQuot_apply {n : ℕ} {α : ℝ≥0} {a b : ℝ} {hab : a < b} (s : Fin n) (h : ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab) (p) :
    diffQuot hab s h u p =
      h⁻¹ * (u (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p)) - u p) := by
  simp [diffQuot, translateLIE_apply, slabSpaceMap_addRight_eq, smul_eq_mul]

private lemma spatialFDerivL_diffQuot {n : ℕ} {α : ℝ≥0} {a b : ℝ} {hab : a < b} (s : Fin n)
    (h : ℝ) (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab) (p v) :
    spatialFDerivL (diffQuot hab s h u) p v =
      h⁻¹ * (spatialFDerivL u (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p))
        v - spatialFDerivL u p v) := by
  simp [diffQuot, spatialFDerivL_translateLIE, slabSpaceMap_addRight_eq, smul_eq_mul]

private lemma spatialSecondFDerivL_diffQuot {n : ℕ} {α : ℝ≥0} {a b : ℝ} {hab : a < b} (s : Fin n)
    (h : ℝ) (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab) (p v w) :
    spatialSecondFDerivL (diffQuot hab s h u) p v w =
      h⁻¹ * (spatialSecondFDerivL u
        (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p)) v w -
        spatialSecondFDerivL u p v w) := by
  simp [diffQuot, HolderSpace.sub_apply, HolderSpace.smul_apply,
    spatialSecondFDerivL_translateLIE, slabSpaceMap_addRight_eq, smul_eq_mul]

private lemma timeDerivL_diffQuot {n : ℕ} {α : ℝ≥0} {a b : ℝ} {hab : a < b} (s : Fin n) (h : ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab) (p) :
    timeDerivL (diffQuot hab s h u) p =
      h⁻¹ * (timeDerivL u (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p)) -
        timeDerivL u p) := by
  simp [diffQuot, HolderSpace.sub_apply, HolderSpace.smul_apply, timeDerivL_translateLIE,
    slabSpaceMap_addRight_eq, smul_eq_mul]

private lemma hasDerivAt_shiftLine {n : ℕ} (x v : EuclideanSpace ℝ (Fin n)) (h θ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ x + (τ * h) • v) (h • v) θ := by
  simpa using (((hasDerivAt_id θ).mul_const h).smul_const v).const_add x

private lemma holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {α C : ℝ≥0} {f : X → Y} (hf : ∀ x y, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (α : ℝ)) :
    HolderWith C α f := fun x y ↦ by
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
    ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (hf x y)

private lemma abs_inv_mul_sub_le_of_hasDerivAt {g g' : ℝ → ℝ} {h C : ℝ} (hh : h ≠ 0)
    (hg : ∀ θ, HasDerivAt g (h * g' θ) θ) (hC : ∀ θ ∈ Icc (0 : ℝ) 1, |g' θ| ≤ C) :
    |h⁻¹ * (g 1 - g 0)| ≤ C := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun θ _ ↦ (hg θ).hasDerivWithinAt) (C := |h| * C)
    (fun θ hθ ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hC θ hθ) (abs_nonneg _))
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmvt
  rw [abs_mul, abs_inv]
  simpa [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh)] using
    mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg h))

private lemma dist_slabMk_add_eq {n : ℕ} {a b : ℝ}
    (p q : slab (E := EuclideanSpace ℝ (Fin n)) a b) (v : EuclideanSpace ℝ (Fin n)) :
    dist (slabMk (p.val.space + v) (slabTime p)) (slabMk (q.val.space + v) (slabTime q)) =
      dist p q := by
  rw [Subtype.dist_eq, Subtype.dist_eq, ParabolicSpaceTime.dist_eq, ParabolicSpaceTime.dist_eq,
    space_slabMk, space_slabMk, time_slabMk, time_slabMk, dist_eq_norm, dist_eq_norm,
    add_sub_add_right_eq_sub, coe_slabTime, coe_slabTime]

private lemma exists_constTime_parabolicC2 {n : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) :
    ∃ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      (∀ p, w p = χ p.val.space) ∧ timeDerivL w = 0 := by
  let ψ : ℝ → ℝ := fun t ↦ Real.smoothTransition (t + 1) * Real.smoothTransition (τ + 1 - t)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hψ_1 : ∀ t ∈ Icc (0 : ℝ) τ, ψ t = 1 := fun t ht ↦ by
    dsimp only [ψ]
    rw [Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
      Real.smoothTransition.one_of_one_le (by linarith [ht.2]), mul_one]
  let f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦ χ z.1 * ψ z.2
  have hf_cs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hχ_cs.isCompact.prod (isCompact_Icc (a := -1) (b := τ + 1))) fun z hz ↦ ?_
    have hne : χ z.1 ≠ 0 ∧ ψ z.2 ≠ 0 := mul_ne_zero_iff.mp (mem_support.mp hz)
    refine ⟨subset_tsupport χ hne.1, ?_, ?_⟩ <;> by_contra hlt <;> push Not at hlt
    · exact hne.2 (by
        dsimp only [ψ]; rw [Real.smoothTransition.zero_of_nonpos (x := z.2 + 1) (by linarith),
          zero_mul])
    · exact hne.2 (by
        dsimp only [ψ]
        rw [Real.smoothTransition.zero_of_nonpos (x := τ + 1 - z.2) (by linarith), mul_zero])
  obtain ⟨_, _, hw⟩ := ParabolicC2HolderSpace.exists_norm_le_comp_coords (α := α) hα1
    (((hχ_cd.comp contDiff_fst).mul (hψ_cd.comp contDiff_snd)).of_le (by simp)) hf_cs
  obtain ⟨w, hw_eq, _⟩ := hw (0, 0) 0 τ hτ
  have hw_val : ∀ p, w p = χ p.val.space := fun p ↦ by
    have h1 := hw_eq p; simp only [sub_zero, Function.comp_apply] at h1
    rw [h1, ← coe_slabTime p, hψ_1 _ (slabTime p).property, mul_one]
  refine ⟨w, hw_val, ?_⟩
  ext p
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  have hte : ParabolicC2HolderSpace.timeExtension hτ.le (valueL w) x = fun _ ↦ χ x := by
    ext s; rw [ParabolicC2HolderSpace.timeExtension_def]; exact (hw_val _).trans (by simp)
  rw [HolderSpace.zero_apply]
  exact UniqueDiffWithinAt.eq_deriv (Icc 0 τ) (uniqueDiffOn_Icc hτ t.val t.property)
    (w.hasTimeDerivWithinAt x t) (hte ▸ hasDerivWithinAt_const t.val (Icc 0 τ) (χ x))

private lemma norm_diffQuot_sub_le {n : ℕ} {α : ℝ≥0} {a b : ℝ} {hab : a < b} (s : Fin n) {h : ℝ}
    (hh : h ≠ 0) (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    |diffQuot hab s h u p - spatialFDerivL u p (EuclideanSpace.single s 1)| ≤
      ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ * |h| := by
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  let g : ℝ → ℝ := fun θ ↦ u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) -
    θ * h * spatialFDerivL u p e_s
  have hbound := abs_inv_mul_sub_le_of_hasDerivAt (g := g)
    (g' := fun θ ↦ spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) e_s -
      spatialFDerivL u p e_s) (C := ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ * |h|) hh
    (fun θ ↦ (((u.hasSpatialFDerivAt (slabTime p) _).comp_hasDerivAt θ
      (hasDerivAt_shiftLine p.val.space e_s h θ)).sub
      (((hasDerivAt_id θ).mul_const h).mul_const (spatialFDerivL u p e_s))).congr_deriv
      (by rw [map_smul, smul_eq_mul]; ring))
    (fun θ hθ ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun y ↦ spatialFDerivL u (slabMk y (slabTime p)))
        (f' := fun y ↦ spatialSecondFDerivL u (slabMk y (slabTime p)))
        (C := ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖)
        (fun y _ ↦ (u.hasSpatialSecondFDerivAt (slabTime p) y).hasFDerivWithinAt)
        (fun y _ ↦ by
          rw [← HolderSpace.toBoundedContinuousFunction_apply]
          exact (spatialSecondFDerivL u).toBoundedContinuousFunction.norm_coe_le_norm _)
        convex_univ (mem_univ p.val.space) (mem_univ (p.val.space + (θ * h) • e_s))
      simp only [slabMk_space_slabTime, add_sub_cancel_left] at hmvt
      have hle := ContinuousLinearMap.le_opNorm
        (spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) -
          spatialFDerivL u p) e_s
      rw [_root_.sub_apply, Real.norm_eq_abs, he_norm, mul_one] at hle
      rw [norm_smul, Real.norm_eq_abs, abs_mul, he_norm, mul_one, abs_of_nonneg hθ.1] at hmvt
      exact (hle.trans hmvt).trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (abs_nonneg h) hθ.2) (norm_nonneg _)))
  have heq : diffQuot hab s h u p - spatialFDerivL u p e_s = h⁻¹ * (g 1 - g 0) := by
    rw [diffQuot_apply]; dsimp only [g]; simp only [one_mul, zero_mul, zero_smul, add_zero,
      slabMk_space_slabTime, sub_zero, e_s]; field_simp [hh]; ring
  rwa [heq]

/-! ### Section 1: Smooth radial ball cutoff and initial-data difference-quotient bound -/

section CutoffAndInit

variable {n : ℕ}

/-- Smooth radial cutoff `χ : ℝⁿ → ℝ` with `χ = 1` on `closedBall x₀ r_in`,
`support χ ⊆ ball x₀ r_out`, and `tsupport χ ⊆ closedBall x₀ r_out`. -/
theorem exists_smooth_radial_cutoff (x₀ : EuclideanSpace ℝ (Fin n)) {r_in r_out : ℝ}
    (hr_in : 0 ≤ r_in) (hlt : r_in < r_out) :
    ∃ χ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ closedBall x₀ r_out ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ closedBall x₀ r_in, χ x = 1) ∧
      (∀ x, r_out ≤ ‖x - x₀‖ → χ x = 0) := by
  let D : ℝ := r_out ^ 2 - r_in ^ 2
  have hD_pos : 0 < D := by dsimp only [D]; nlinarith
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (r_out ^ 2 - ‖x - x₀‖ ^ 2) / D
  have hg_cd : ContDiff ℝ ∞ g := by
    have hnorm_sq : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x₀‖ ^ 2) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x₀‖ ^ 2) =
          fun x ↦ @inner ℝ _ _ (x - x₀) (x - x₀) := by ext x; rw [real_inner_self_eq_norm_sq]
      exact heq ▸ (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
    exact (contDiff_const.sub hnorm_sq).div_const D
  let χ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.smoothTransition (g x)
  have hχ_out : ∀ x, r_out ≤ ‖x - x₀‖ → χ x = 0 := fun x hx ↦ Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (x - x₀)]) hD_pos.le)
  have hχ_supp : tsupport χ ⊆ closedBall x₀ r_out := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
    rw [mem_closedBall, dist_eq_norm]; by_contra hlt'; push Not at hlt'
    exact hx (hχ_out x hlt'.le)
  refine ⟨χ, Real.smoothTransition.contDiff.comp hg_cd,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r_out)
      (subset_tsupport χ |>.trans hχ_supp), hχ_supp,
    fun x ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun x hx ↦ ?_,
    hχ_out⟩
  rw [mem_closedBall, dist_eq_norm] at hx
  exact Real.smoothTransition.one_of_one_le (by
    dsimp only [g]; rw [le_div_iff₀ hD_pos, one_mul]
    dsimp only [D]; nlinarith [norm_nonneg (x - x₀)])

private lemma contDiffAt_smooth_diffQuot_prod {x₀ : EuclideanSpace ℝ (Fin n)}
    {r_out r_mid r_hi : ℝ} (hr1 : r_out < r_mid) (hr2 : r_mid < r_hi)
    {χ φ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ closedBall x₀ r_out)
    (hφ_cd : ∀ x ∈ ball x₀ r_hi, ContDiffAt ℝ ∞ φ x)
    (s : Fin n) {h : ℝ} (hh_bd : |h| ≤ r_hi - r_mid) :
    ContDiff ℝ ∞ (fun y ↦ χ y * (h⁻¹ * (φ (y + h • EuclideanSpace.single s 1) - φ y))) := by
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ ball x₀ r_mid
  · have hy1 : y + h • e_s ∈ ball x₀ r_hi := by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      have := norm_add_le (y - x₀) (h • e_s)
      rw [show (y - x₀) + h • e_s = (y + h • e_s) - x₀ by abel, norm_smul, Real.norm_eq_abs,
        he_norm, mul_one] at this
      linarith
    exact hχ_cd.contDiffAt.mul (contDiffAt_const.mul
      (((hφ_cd _ hy1).comp y (contDiffAt_id.add contDiffAt_const)).sub
        (hφ_cd y (ball_subset_ball hr2.le hy))))
  · have hy_out : y ∈ (closedBall x₀ r_out)ᶜ := fun hy' ↦
      hy (mem_ball.mpr ((mem_closedBall.mp hy').trans_lt hr1))
    have hev : (fun z ↦ χ z * (h⁻¹ * (φ (z + h • e_s) - φ z))) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hy_out) fun z hz ↦ by
        simp [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hz (hχ_supp hmem))]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Uniform `CkHolderSpace 2 α` bound (`α ≤ 1`) on the initial slice
`y ↦ χ y * Δ_h^{e_s} w(y, 0)` whenever `w(·, 0)` is `C^∞` on `ball x₀ r_hi`. -/
lemma norm_spatialTrace_cutoff_diffQuot_le
    {α : ℝ≥0} (hα1 : α ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) {x₀ : EuclideanSpace ℝ (Fin n)}
    {r_out r_mid r_hi : ℝ} (hr0 : 0 < r_out) (hr1 : r_out < r_mid) (hr2 : r_mid < r_hi)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ closedBall x₀ r_out)
    (w_χ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hwχ_eq : ∀ p, w_χ p = χ p.val.space)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw_init : ∀ x ∈ ball x₀ r_hi,
      ContDiffAt ℝ ∞ (fun y ↦ w (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩)) x)
    (s : Fin n) :
    ∃ C_init ≥ 0, ∀ {h : ℝ}, h ≠ 0 → |h| ≤ (r_hi - r_mid) / 2 →
      ‖spatialTraceL ⟨0, left_mem_Icc.mpr hτ.le⟩
        (ContinuousLinearMap.compParabolicC2Holder₂ (ContinuousLinearMap.mul ℝ ℝ) hα1 w_χ
          (h⁻¹ • (translateLIE α ℝ hτ (h • EuclideanSpace.single s 1) w - w)))‖ ≤ C_init := by
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ w (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩)
  let r_mid' : ℝ := (r_mid + r_hi) / 2
  have hr_mid'_lt : r_mid' < r_hi := by dsimp only [r_mid']; linarith
  have hφ_cdOn : ContDiffOn ℝ ∞ φ (ball x₀ r_hi) := fun x hx ↦ (hw_init x hx).contDiffWithinAt
  have hφ_bd : ∀ m ≤ 4, ∃ M_m ≥ 0, ∀ z ∈ closedBall x₀ r_mid',
      ‖iteratedFDeriv ℝ m φ z‖ ≤ M_m := fun m _ ↦ by
    have hc_ball : ContinuousOn (iteratedFDeriv ℝ m φ) (ball x₀ r_hi) :=
      (hφ_cdOn.continuousOn_iteratedFDerivWithin (m := m) (by simp)
        isOpen_ball.uniqueDiffOn).congr
        (fun z hz ↦ (iteratedFDerivWithin_of_isOpen m isOpen_ball hz).symm)
    obtain ⟨z₀, -, hz₀⟩ := (isCompact_closedBall x₀ r_mid').exists_isMaxOn
      ⟨x₀, mem_closedBall_self (by dsimp only [r_mid']; linarith)⟩
      (hc_ball.mono (closedBall_subset_ball hr_mid'_lt)).norm
    exact ⟨max 0 ‖iteratedFDeriv ℝ m φ z₀‖, le_max_left _ _, fun z hz ↦
      (hz₀ hz).trans (le_max_right _ _)⟩
  choose M_φ hM_φ_nn hM_φ using hφ_bd
  have hχ_bd : ∀ m ≤ 3, ∃ K_m ≥ 0, ∀ z : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ m χ z‖ ≤ K_m := fun m _ ↦ by
    obtain ⟨z₀, -, hz₀⟩ := (isCompact_closedBall x₀ r_out).exists_isMaxOn
      ⟨x₀, mem_closedBall_self hr0.le⟩
      (hχ_cd.continuous_iteratedFDeriv (by simp)).continuousOn.norm
    refine ⟨max 0 ‖iteratedFDeriv ℝ m χ z₀‖, le_max_left _ _, fun z ↦ ?_⟩
    by_cases hz : z ∈ closedBall x₀ r_out
    · exact (hz₀ hz).trans (le_max_right _ _)
    · have hev : χ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hz) fun w hw ↦
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hw (hχ_supp hmem)
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · rw [iteratedFDeriv_const_of_ne hm0]; simp
  choose K_χ hK_χ_nn hK_χ using hχ_bd
  let M_all : ℝ := max (M_φ 1 (by omega)) (max (M_φ 2 (by omega))
    (max (M_φ 3 (by omega)) (M_φ 4 (by omega))))
  let K_all : ℝ := max (K_χ 0 (by omega)) (max (K_χ 1 (by omega))
    (max (K_χ 2 (by omega)) (K_χ 3 (by omega))))
  have hM_all_nn : 0 ≤ M_all := le_trans (hM_φ_nn 1 (by omega)) (le_max_left _ _)
  have hK_all_nn : 0 ≤ K_all := le_trans (hK_χ_nn 0 (by omega)) (le_max_left _ _)
  let C_m : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ m * K_all * M_all
  have hCm_nn : ∀ m, 0 ≤ C_m m := fun m ↦ by dsimp only [C_m]; positivity
  refine ⟨C_m 0 + C_m 1 + C_m 2 + max (2 * C_m 2) (C_m 3), by positivity, fun {h} hh hh_bd ↦ ?_⟩
  let u_h := ContinuousLinearMap.compParabolicC2Holder₂ (ContinuousLinearMap.mul ℝ ℝ)
    hα1 w_χ (diffQuot hτ s h w)
  let g_h := spatialTraceL ⟨0, left_mem_Icc.mpr hτ.le⟩ u_h
  have hg_eq : ⇑g_h = fun y ↦ χ y * (h⁻¹ * (φ (y + h • e_s) - φ y)) := by
    ext y
    rw [spatialTraceL_apply]; dsimp only [u_h, φ, e_s]
    rw [ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.mul_apply', hwχ_eq,
      diffQuot_apply, space_slabMk, slabTime_slabMk]
  have hg_cd : ContDiff ℝ ∞ ⇑g_h := hg_eq ▸
    contDiffAt_smooth_diffQuot_prod hr1 hr2 hχ_cd hχ_supp hw_init s (hh_bd.trans (by linarith))
  have hH_bd : ∀ m ≤ 3, ∀ y ∈ ball x₀ r_mid,
      ‖iteratedFDeriv ℝ m (fun z ↦ h⁻¹ * (φ (z + h • e_s) - φ z)) y‖ ≤ M_all := by
    intro m hm y hy
    have hseg : ∀ θ ∈ Icc (0 : ℝ) 1, y + (θ * h) • e_s ∈ closedBall x₀ r_mid' := fun θ hθ ↦ by
      rw [mem_closedBall, dist_eq_norm]; rw [mem_ball, dist_eq_norm] at hy
      have h1 := norm_add_le (y - x₀) ((θ * h) • e_s)
      rw [show (y - x₀) + (θ * h) • e_s = (y + (θ * h) • e_s) - x₀ by abel, norm_smul,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg hθ.1, he_norm, mul_one] at h1
      have h2 : θ * |h| ≤ (r_hi - r_mid) / 2 :=
        (mul_le_mul hθ.2 hh_bd (abs_nonneg _) zero_le_one).trans (one_mul _).le
      dsimp only [r_mid']; linarith
    have hmvt : ‖iteratedFDeriv ℝ m (fun z ↦ φ (z + h • e_s)) y - iteratedFDeriv ℝ m φ y‖ ≤
        M_φ (m + 1) (by omega) * |h| := by
      let ψ : ℝ → (EuclideanSpace ℝ (Fin n) [×m]→L[ℝ] ℝ) :=
        fun θ ↦ iteratedFDeriv ℝ m φ (y + (θ * h) • e_s)
      have hmvt' := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ)
        (f' := fun θ ↦ fderiv ℝ (iteratedFDeriv ℝ m φ) (y + (θ * h) • e_s) (h • e_s))
        (C := M_φ (m + 1) (by omega) * |h|)
        (fun θ hθ ↦ by
          have hcd_m : ContDiffAt ℝ 1 (iteratedFDeriv ℝ m φ) (y + (θ * h) • e_s) :=
            ((hw_init _ (closedBall_subset_ball hr_mid'_lt (hseg θ hθ))).of_le
              (WithTop.coe_le_coe.mpr le_top) : ContDiffAt ℝ (m + 1 : ℕ) φ _).iteratedFDeriv_right
              (by norm_cast; omega)
          exact ((hcd_m.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ
            (hasDerivAt_shiftLine y e_s h θ)).hasDerivWithinAt)
        (fun θ hθ ↦ (ContinuousLinearMap.le_opNorm _ _).trans <| by
          rw [norm_fderiv_iteratedFDeriv, norm_smul, Real.norm_eq_abs, he_norm, mul_one]
          exact mul_le_mul_of_nonneg_right (hM_φ (m + 1) (by omega) _ (hseg θ hθ)) (abs_nonneg _))
        (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      have heq1 : ψ 1 = iteratedFDeriv ℝ m (fun z ↦ φ (z + h • e_s)) y := by
        dsimp only [ψ]; rw [one_mul]
        exact (iteratedFDeriv_comp_add_right (f := φ) m (h • e_s) y).symm
      simpa [heq1, ψ, Real.norm_eq_abs] using hmvt'
    have hcd_add : ContDiffAt ℝ m (fun z ↦ φ (z + h • e_s)) y := by
      have hmem1 : y + h • e_s ∈ ball x₀ r_hi := by
        simpa only [one_mul] using
          closedBall_subset_ball hr_mid'_lt (hseg 1 (right_mem_Icc.mpr zero_le_one))
      exact ((hw_init _ hmem1).of_le (WithTop.coe_le_coe.mpr le_top) : ContDiffAt ℝ m φ _).comp
        (g := φ) y (contDiffAt_id.add contDiffAt_const)
    have hcd_0 : ContDiffAt ℝ m φ y :=
      (hw_init y (ball_subset_ball hr2.le hy)).of_le (WithTop.coe_le_coe.mpr le_top)
    have heq_ifd : iteratedFDeriv ℝ m (fun z ↦ h⁻¹ * (φ (z + h • e_s) - φ z)) y =
        h⁻¹ • (iteratedFDeriv ℝ m (fun z ↦ φ (z + h • e_s)) y - iteratedFDeriv ℝ m φ y) := by
      have hfn : (fun z ↦ h⁻¹ * (φ (z + h • e_s) - φ z)) =
          fun z ↦ h⁻¹ • (φ (z + h • e_s) - φ z) := by ext z; simp [smul_eq_mul]
      rw [hfn, iteratedFDeriv_const_smul_apply' (hcd_add.sub hcd_0),
        show (fun z ↦ φ (z + h • e_s) - φ z) = (fun z ↦ φ (z + h • e_s)) - φ from rfl,
        iteratedFDeriv_sub_apply hcd_add hcd_0]
    rw [heq_ifd, norm_smul, Real.norm_eq_abs, abs_inv]
    have hle1 : |h|⁻¹ * ‖iteratedFDeriv ℝ m (fun z ↦ φ (z + h • e_s)) y -
        iteratedFDeriv ℝ m φ y‖ ≤ M_φ (m + 1) (by omega) :=
      (mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg _))).trans_eq
        (by field_simp [abs_ne_zero.mpr hh])
    refine hle1.trans ?_
    interval_cases m <;> dsimp only [M_all] <;> simp only [le_max_iff, le_refl, true_or, or_true]
  have hg_bd : ∀ m ≤ 3, ∀ y : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ m g_h y‖ ≤ C_m m := by
    intro m hm y
    by_cases hy : y ∈ ball x₀ r_mid
    · have hH_cd : ContDiffOn ℝ m (fun z ↦ h⁻¹ * (φ (z + h • e_s) - φ z)) (ball x₀ r_mid) := by
        intro z hz
        have hmem1 : z + h • e_s ∈ ball x₀ r_hi := by
          rw [mem_ball, dist_eq_norm] at hz ⊢
          have h1 := norm_add_le (z - x₀) (h • e_s)
          rw [show (z - x₀) + h • e_s = (z + h • e_s) - x₀ by abel, norm_smul, Real.norm_eq_abs,
            he_norm, mul_one] at h1
          linarith
        exact (contDiffAt_const.mul
          ((((hw_init _ hmem1).of_le (WithTop.coe_le_coe.mpr le_top) : ContDiffAt ℝ m φ _).comp
            (g := φ) z (contDiffAt_id.add contDiffAt_const)).sub
            ((hw_init z (ball_subset_ball hr2.le hz)).of_le
              (WithTop.coe_le_coe.mpr le_top)))).contDiffWithinAt
      have hmul := norm_iteratedFDerivWithin_mul_le
        (hχ_cd.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)) hH_cd
        isOpen_ball.uniqueDiffOn hy (le_refl (m : ℕ∞ω))
      rw [hg_eq, ← iteratedFDerivWithin_of_isOpen m isOpen_ball hy]
      refine hmul.trans ?_
      calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i χ (ball x₀ r_mid) y‖ *
              ‖iteratedFDerivWithin ℝ (m - i) (fun z ↦ h⁻¹ * (φ (z + h • e_s) - φ z))
                (ball x₀ r_mid) y‖
          ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * K_all * M_all := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hy,
              iteratedFDerivWithin_of_isOpen (m - i) isOpen_ball hy]
            have hKi : ‖iteratedFDeriv ℝ i χ y‖ ≤ K_all := (hK_χ i (by omega) y).trans <| by
              have : i ≤ 3 := by omega
              interval_cases i <;> dsimp only [K_all] <;>
                simp only [le_max_iff, le_refl, true_or, or_true]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hKi (by positivity))
              (hH_bd (m - i) (by omega) y hy) (norm_nonneg _) (by positivity)
        _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * (K_all * M_all) := by
            simp only [mul_assoc, ← Finset.sum_mul]
        _ = (2 : ℝ) ^ m * K_all * M_all := by
            rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
    · have hy_out : y ∈ (closedBall x₀ r_out)ᶜ := fun hy' ↦
        hy (mem_ball.mpr ((mem_closedBall.mp hy').trans_lt hr1))
      have hev : ⇑g_h =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hy_out) fun z hz ↦ by
          rw [hg_eq]
          simp [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hz (hχ_supp hmem))]
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [hCm_nn]
      · rw [iteratedFDeriv_const_of_ne hm0]; simp [hCm_nn]
  have hg_hold : (nnHolderNorm α (iteratedFDeriv ℝ 2 ⇑g_h) : ℝ) ≤ max (2 * C_m 2) (C_m 3) := by
    let C_h : ℝ≥0 := ⟨max (2 * C_m 2) (C_m 3), by positivity⟩
    have hhw : HolderWith C_h α (iteratedFDeriv ℝ 2 ⇑g_h) := holderWith_of_dist_le fun y₁ y₂ ↦ by
      rw [dist_eq_norm]; have h2 := hg_bd 2 (by omega)
      by_cases h1 : 1 ≤ dist y₁ y₂
      · have htri : ‖iteratedFDeriv ℝ 2 ⇑g_h y₁ - iteratedFDeriv ℝ 2 ⇑g_h y₂‖ ≤ 2 * C_m 2 :=
          (norm_sub_le _ _).trans (by linarith [h2 y₁, h2 y₂])
        exact (htri.trans (mul_one _).symm.le).trans (mul_le_mul (le_max_left _ _)
          (Real.one_le_rpow h1 (NNReal.coe_nonneg α)) zero_le_one (by positivity))
      · push Not at h1
        have hmvt : ‖iteratedFDeriv ℝ 2 ⇑g_h y₁ - iteratedFDeriv ℝ 2 ⇑g_h y₂‖ ≤
            C_m 3 * dist y₁ y₂ := by
          simpa [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
            (fun z _ ↦ ((hg_cd.differentiable_iteratedFDeriv
              (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))) z).hasFDerivAt.hasFDerivWithinAt)
            (fun z _ ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hg_bd 3 (by omega) z)
            convex_univ (mem_univ y₂) (mem_univ y₁)
        exact hmvt.trans (mul_le_mul (le_max_right _ _)
          ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h1.le
            (NNReal.coe_nonneg α) (NNReal.coe_le_coe.mpr hα1))) dist_nonneg (by positivity))
    exact_mod_cast ENNReal.coe_le_coe.mp (coe_nnHolderNorm_le_eHolderNorm.trans hhw.eHolderNorm_le)
  rw [CkHolderSpace.norm_eq, Fin.sum_univ_three]
  have hfi : ∀ i : Fin 3, ‖g_h.iteratedFDeriv i‖ ≤ C_m i.val := fun i ↦
    BoundedContinuousFunction.norm_le (hCm_nn i.val) |>.mpr fun y ↦ by
      rw [← g_h.iteratedFDeriv_eq i y]; exact hg_bd i.val (by omega) y
  exact add_le_add (add_le_add (add_le_add (hfi 0) (hfi 1)) (hfi 2)) hg_hold

end CutoffAndInit

/-! ### Section 2: Base interior Hadamard difference-quotient bootstrap step -/

section InteriorBase

variable {n : ℕ}

/-- Relates `matrixPartialDeriv` of `F_ext` to directional evaluation of `fderiv ℝ F_ext`. -/
lemma matrixPartialDeriv_fderiv_eq {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ}
    (hF_cd : ContDiff ℝ ∞ F_ext) (q : EuclideanSpace ℝ (Fin n) × BootJet4 n) (i j : Fin n) :
    matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2 i j =
      fderiv ℝ F_ext q (0, 0, 0, Matrix.single i j (1 : ℝ)) := by
  rw [matrixPartialDeriv_apply]
  let e_ij : JetSpace n := (0, 0, 0, Matrix.single i j (1 : ℝ))
  let ι : ℝ →L[ℝ] JetSpace n := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e_ij
  have hfd0 : HasFDerivAt F_ext (fderiv ℝ F_ext q) (q + ι 0) := by
    rw [show q + ι 0 = q by simp [ι]]; exact (hF_cd.differentiable (by simp) q).hasFDerivAt
  have hd := (hfd0.comp (0 : ℝ) ((ι.hasFDerivAt (x := (0 : ℝ))).const_add q)).hasDerivAt.deriv
  change deriv (F_ext ∘ fun s : ℝ ↦ q + ι s) 0 = (fderiv ℝ F_ext q ∘SL ι) 1 at hd
  have hcomp : deriv (fun s : ℝ ↦ F_ext (q + ι s)) 0 = fderiv ℝ F_ext q e_ij := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ι,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] using hd
  have heq_fn : (fun s : ℝ ↦ F_ext (q.1, q.2.1, q.2.2.1, q.2.2.2 + s • Matrix.single i j (1 : ℝ))) =
      fun s : ℝ ↦ F_ext (q + ι s) := by
    ext s; congr 1; simp [ι, e_ij, Prod.ext_iff]
  rw [heq_fn, hcomp]

/-- Lifts a smooth compactly supported spatial function `χ` to `HolderSpace α` (`0 < α ≤ 1`) on
`slab 0 τ`. -/
lemma exists_holderSpace_of_smooth_compactSupport {α : ℝ≥0} (_hα : 0 < α) (hα1 : α ≤ 1)
    {τ : ℝ} (hτ : 0 < τ)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) :
    ∃ χ_hs : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ∀ p, χ_hs p = χ p.val.space := by
  obtain ⟨w, hw, _⟩ := exists_constTime_parabolicC2 (α := α) hα1 hτ hχ_cd hχ_cs
  exact ⟨valueHolderL hα1 w, fun p ↦ by rw [valueHolderL_apply, hw p]⟩

private lemma norm_le_of_continuous_compactSupport {E G : Type*} [TopologicalSpace E]
    [NormedAddCommGroup G] {g : E → G} (hcg : Continuous g) (hcs : HasCompactSupport g) :
    ∃ M ≥ 0, ∀ q, ‖g q‖ ≤ M := by
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hcg
  exact ⟨max M 0, le_max_right _ _, fun q ↦ (hM q).trans (le_max_left _ _)⟩

private lemma exists_fderiv_global_bounds {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : E → F} (hH_cd : ContDiff ℝ ∞ H) (hH_cs : HasCompactSupport H) :
    ∃ M₀ M₁ M₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ q, ‖H q‖ ≤ M₀) ∧ (∀ q, ‖fderiv ℝ H q‖ ≤ M₁) ∧
      (∀ q, ‖fderiv ℝ (fderiv ℝ H) q‖ ≤ M₂) := by
  obtain ⟨M₀, hM₀, hbd0⟩ := norm_le_of_continuous_compactSupport hH_cd.continuous hH_cs
  obtain ⟨M₁, hM₁, hbd1⟩ := norm_le_of_continuous_compactSupport
    (hH_cd.fderiv_right (m := ∞) (by simp)).continuous (hH_cs.fderiv ℝ)
  obtain ⟨M₂, hM₂, hbd2⟩ := norm_le_of_continuous_compactSupport
    ((hH_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous
    ((hH_cs.fderiv ℝ).fderiv ℝ)
  exact ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, hbd0, hbd1, hbd2⟩

private lemma fderiv_lip_of_norm_fderiv2_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : E → F} (hH_cd : ContDiff ℝ ∞ H)
    {M₂ : ℝ} (hbd2 : ∀ q, ‖fderiv ℝ (fderiv ℝ H) q‖ ≤ M₂) (q₁ q₂ : E) :
    ‖fderiv ℝ H q₁ - fderiv ℝ H q₂‖ ≤ M₂ * dist q₁ q₂ := by
  rw [dist_eq_norm]
  have hd1 : ContDiff ℝ ∞ (fderiv ℝ H) := hH_cd.fderiv_right (m := ∞) (by simp)
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hd1.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    (fun z _ ↦ hbd2 z) convex_univ (mem_univ q₂) (mem_univ q₁)

/-- Bounds `‖valueHolderL hα1 (h⁻¹ • (translateLIE … w - w))‖ ≤ 25 * ‖w‖` in `HolderSpace α`. -/
lemma diffQuotSpatial_val_norm_le {α : ℝ≥0} (hα1 : α ≤ 1) {τ : ℝ} (hτ : 0 < τ) (s : Fin n)
    {h : ℝ} (hh : h ≠ 0) (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    ‖valueHolderL hα1 (h⁻¹ • (translateLIE α ℝ hτ (h • EuclideanSpace.single s 1) w - w))‖ ≤
      25 * ‖w‖ := by
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  have hvw : ‖spatialFDerivL w‖ ≤ ‖w‖ := by
    rw [ParabolicC2HolderSpace.norm_eq]
    linarith only [norm_nonneg (valueL w), norm_nonneg (spatialSecondFDerivL w),
      norm_nonneg (timeDerivL w)]
  let f := valueHolderL hα1 (diffQuot hτ s h w)
  have h1 : ∀ p, ‖f p‖ ≤ ‖w‖ := fun p ↦ by
    rw [Real.norm_eq_abs]; dsimp only [f]; rw [valueHolderL_apply, diffQuot_apply]
    refine le_trans ?_ hvw
    simpa only [one_mul, zero_mul, zero_smul, add_zero, slabMk_space_slabTime, e_s] using
      abs_inv_mul_sub_le_of_hasDerivAt
        (g := fun θ ↦ w (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)))
        (g' := fun θ ↦ spatialFDerivL w (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) e_s) hh
        (fun θ ↦ ((w.hasSpatialFDerivAt (slabTime p) _).comp_hasDerivAt θ
          (hasDerivAt_shiftLine p.val.space e_s h θ)).congr_deriv (by rw [map_smul, smul_eq_mul]))
        (fun θ _ ↦ by
          rw [← Real.norm_eq_abs]
          exact (ContinuousLinearMap.le_opNorm _ _).trans <| by
            rw [he_norm, mul_one]; exact (spatialFDerivL w).norm_coe_le_norm _)
  have hhw : HolderWith ‖spatialFDerivHolderL hα1 w‖₊ α f := holderWith_of_dist_le fun p q ↦ by
    rw [Real.dist_eq, coe_nnNorm]; dsimp only [f]
    rw [valueHolderL_apply, valueHolderL_apply, diffQuot_apply, diffQuot_apply]
    have hsub : h⁻¹ * (w (slabMk (p.val.space + h • e_s) (slabTime p)) - w p) -
        h⁻¹ * (w (slabMk (q.val.space + h • e_s) (slabTime q)) - w q) =
        h⁻¹ * ((w (slabMk (p.val.space + h • e_s) (slabTime p)) -
          w (slabMk (q.val.space + h • e_s) (slabTime q))) - (w p - w q)) := by ring
    simpa only [e_s, hsub, one_mul, zero_mul, zero_smul, add_zero, slabMk_space_slabTime] using
      abs_inv_mul_sub_le_of_hasDerivAt
        (g := fun θ ↦ w (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) -
          w (slabMk (q.val.space + (θ * h) • e_s) (slabTime q)))
        (g' := fun θ ↦ spatialFDerivL w (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) e_s -
          spatialFDerivL w (slabMk (q.val.space + (θ * h) • e_s) (slabTime q)) e_s)
        (C := ‖spatialFDerivHolderL hα1 w‖ * dist p q ^ (α : ℝ)) hh
        (fun θ ↦ (((w.hasSpatialFDerivAt (slabTime p) _).comp_hasDerivAt θ
          (hasDerivAt_shiftLine p.val.space e_s h θ)).sub
          ((w.hasSpatialFDerivAt (slabTime q) _).comp_hasDerivAt θ
            (hasDerivAt_shiftLine q.val.space e_s h θ))).congr_deriv
          (by rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring))
        (fun θ _ ↦ by
          have hle := ContinuousLinearMap.le_opNorm
            (spatialFDerivHolderL hα1 w (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) -
              spatialFDerivHolderL hα1 w (slabMk (q.val.space + (θ * h) • e_s) (slabTime q))) e_s
          rw [he_norm, mul_one] at hle
          have hle2 := hle.trans (holderSpace_norm_sub_le (spatialFDerivHolderL hα1 w) _ _)
          rwa [_root_.sub_apply, spatialFDerivHolderL_apply, spatialFDerivHolderL_apply,
            Real.norm_eq_abs, dist_slabMk_add_eq] at hle2)
  have hle12 : ‖f‖ ≤ ‖w‖ + ‖spatialFDerivHolderL hα1 w‖ :=
    HolderSpace.norm_le_of_norm_le_of_holderWith (norm_nonneg w) h1 hhw
  have hsfh : ‖spatialFDerivHolderL hα1 w‖ ≤ 24 * ‖w‖ :=
    (le_add_of_nonneg_left (norm_nonneg (valueHolderL hα1 w))).trans
      (norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα1 w)
  change ‖f‖ ≤ 25 * ‖w‖; linarith only [hle12, hsfh]

/-- Bounds `spatialFDerivHolderL (h⁻¹ • (translateLIE … w - w))` components by `2 * ‖w‖`. -/
lemma diffQuotSpatial_dx_norm_le {α : ℝ≥0} (hα1 : α ≤ 1) {τ : ℝ} (hτ : 0 < τ) (s : Fin n)
    {h : ℝ} (hh : h ≠ 0) (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (i : Fin n) :
    ‖HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
      (spatialFDerivHolderL hα1
        (h⁻¹ • (translateLIE α ℝ hτ (h • EuclideanSpace.single s 1) w - w)))‖ ≤ 2 * ‖w‖ := by
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  let eval_i : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
  let g := spatialFDerivHolderL hα1 (diffQuot hτ s h w)
  have h1 : ‖HolderSpace.compLeftL eval_i g‖ ≤ ‖g‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h_clm : ‖eval_i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
      dsimp only [eval_i]; rw [ContinuousLinearMap.apply_apply]
      exact (ContinuousLinearMap.le_opNorm L (EuclideanSpace.single i (1 : ℝ))).trans (by simp)
    exact mul_le_of_le_one_left (norm_nonneg _) ((HolderSpace.norm_compLeftL_le _).trans h_clm)
  have hsfd_le : ‖spatialSecondFDerivL w‖ ≤ ‖w‖ := by
    rw [ParabolicC2HolderSpace.norm_eq]
    linarith only [norm_nonneg (valueL w), norm_nonneg (spatialFDerivL w),
      norm_nonneg (timeDerivL w)]
  have hsup_le : ‖(spatialSecondFDerivL w).toBoundedContinuousFunction‖ ≤
      ‖spatialSecondFDerivL w‖ := by
    rw [HolderSpace.norm_def]; exact le_add_of_nonneg_right (NNReal.coe_nonneg _)
  have h2a : ∀ p, ‖g p‖ ≤ ‖w‖ := fun p ↦ by
    dsimp only [g]; rw [spatialFDerivHolderL_apply]
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_).trans
      (hsup_le.trans hsfd_le)
    rw [Real.norm_eq_abs, spatialFDerivL_diffQuot]
    simpa only [e_s, one_mul, zero_mul, zero_smul, add_zero, slabMk_space_slabTime] using
      abs_inv_mul_sub_le_of_hasDerivAt
        (g := fun θ ↦ spatialFDerivL w (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) v)
        (g' := fun θ ↦ spatialSecondFDerivL w
          (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) e_s v) hh
        (fun θ ↦ (((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp _
          (w.hasSpatialSecondFDerivAt (slabTime p) _)).comp_hasDerivAt θ
          (hasDerivAt_shiftLine p.val.space e_s h θ)).congr_deriv (by simp [smul_eq_mul]))
        (fun θ _ ↦ by
          rw [← Real.norm_eq_abs]
          refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
          rw [he_norm, mul_one, ← HolderSpace.toBoundedContinuousFunction_apply]
          exact mul_le_mul_of_nonneg_right
            ((spatialSecondFDerivL w).toBoundedContinuousFunction.norm_coe_le_norm _)
            (norm_nonneg _))
  have hhw : HolderWith ‖w‖₊ α g := holderWith_of_dist_le fun p q ↦ by
    rw [dist_eq_norm, coe_nnNorm]; dsimp only [g]
    rw [spatialFDerivHolderL_apply, spatialFDerivHolderL_apply]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_).trans
      (mul_le_mul_of_nonneg_right hsfd_le (Real.rpow_nonneg dist_nonneg _))
    rw [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply, spatialFDerivL_diffQuot,
      spatialFDerivL_diffQuot]
    have hsub : h⁻¹ * (spatialFDerivL w (slabMk (p.val.space + h • e_s) (slabTime p)) v -
          spatialFDerivL w p v) -
        h⁻¹ * (spatialFDerivL w (slabMk (q.val.space + h • e_s) (slabTime q)) v -
          spatialFDerivL w q v) =
        h⁻¹ * ((spatialFDerivL w (slabMk (p.val.space + h • e_s) (slabTime p)) v -
          spatialFDerivL w (slabMk (q.val.space + h • e_s) (slabTime q)) v) -
          (spatialFDerivL w p v - spatialFDerivL w q v)) := by ring
    simpa only [e_s, hsub, one_mul, zero_mul, zero_smul, add_zero, slabMk_space_slabTime] using
      abs_inv_mul_sub_le_of_hasDerivAt
        (g := fun θ ↦ spatialFDerivL w (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) v -
          spatialFDerivL w (slabMk (q.val.space + (θ * h) • e_s) (slabTime q)) v)
        (g' := fun θ ↦ spatialSecondFDerivL w
          (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) e_s v -
          spatialSecondFDerivL w (slabMk (q.val.space + (θ * h) • e_s) (slabTime q)) e_s v) hh
        (fun θ ↦ ((((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp _
          (w.hasSpatialSecondFDerivAt (slabTime p) _)).comp_hasDerivAt θ
          (hasDerivAt_shiftLine p.val.space e_s h θ)).sub
          (((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp _
            (w.hasSpatialSecondFDerivAt (slabTime q) _)).comp_hasDerivAt θ
            (hasDerivAt_shiftLine q.val.space e_s h θ))).congr_deriv
          (by simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
            map_smul, smul_eq_mul]; ring))
        (fun θ _ ↦ by
          have := ContinuousLinearMap.le_opNorm₂
            (spatialSecondFDerivL w (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) -
              spatialSecondFDerivL w (slabMk (q.val.space + (θ * h) • e_s) (slabTime q))) e_s v
          rw [_root_.sub_apply, _root_.sub_apply, Real.norm_eq_abs,
            he_norm, mul_one] at this
          simpa only [dist_slabMk_add_eq] using this.trans
            (mul_le_mul_of_nonneg_right (holderSpace_norm_sub_le (spatialSecondFDerivL w) _ _)
              (norm_nonneg _)))
  exact h1.trans ((HolderSpace.norm_le_of_norm_le_of_holderWith (norm_nonneg w) h2a hhw).trans_eq
    (two_mul _).symm)

private abbrev bootSeg {n : ℕ} {τ : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (s : Fin n) (h θ : ℝ) (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) : JetSpace n :=
  (1 - θ) • bootJetOf w p.val.space (slabTime p) +
    θ • bootJetOf w (p.val.space + h • EuclideanSpace.single s 1) (slabTime p)

private lemma bootJetOf_diffQuot_decomp {τ : ℝ} (hτ : 0 < τ) (hα1' : (1 / 2 : ℝ≥0) ≤ 1)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (s : Fin n) {h : ℝ} (hh_ne : h ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
    let dw := diffQuot hτ s h w
    let dw_val := valueHolderL hα1' dw
    let dw_dx : Fin n → ℝ := fun i ↦ spatialFDerivL dw (slabMk x t) (EuclideanSpace.single i 1)
    h⁻¹ • (bootJetOf w (x + h • e_s) t - bootJetOf w x t) =
      ((e_s, 0, 0, 0) : JetSpace n) +
      dw_val (slabMk x t) • ((0, 1, 0, 0) : JetSpace n) +
      (∑ i : Fin n, dw_dx i • ((0, 0, EuclideanSpace.single i 1, 0) : JetSpace n)) +
      ∑ i : Fin n, ∑ j : Fin n, spatialSecondFDerivL dw (slabMk x t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) •
        ((0, 0, 0, Matrix.single i j 1) : JetSpace n) := by
  intro e_s dw dw_val dw_dx
  have h1 : h⁻¹ • ((x + h • e_s) - x) = e_s := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hh_ne, one_smul]
  have h2 : h⁻¹ * (w (slabMk (x + h • e_s) t) - w (slabMk x t)) = dw_val (slabMk x t) := by
    rw [valueHolderL_apply, diffQuot_apply, space_slabMk, slabTime_slabMk]
  have h3 : h⁻¹ • (gradient (fun y ↦ w (slabMk y t)) (x + h • e_s) -
      gradient (fun y ↦ w (slabMk y t)) x) =
      ∑ i : Fin n, dw_dx i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, WithLp.ofLp_sum,
      Finset.sum_apply, PiLp.single_apply]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, mul_one, dw_dx, dw, spatialFDerivL_diffQuot]
      rw [← gradOfCLM_fderiv, ← gradOfCLM_fderiv,
        (w.hasSpatialFDerivAt t (x + h • e_s)).fderiv, (w.hasSpatialFDerivAt t x).fderiv,
        gradOfCLM_apply, gradOfCLM_apply, space_slabMk, slabTime_slabMk]
    · intro i _ hik; simp [hik.symm]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have h4 : h⁻¹ • (hessianMatrix (fun y ↦ w (slabMk y t)) (x + h • e_s) -
      hessianMatrix (fun y ↦ w (slabMk y t)) x) =
      ∑ i : Fin n, ∑ j : Fin n, spatialSecondFDerivL dw (slabMk x t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) • Matrix.single i j (1 : ℝ) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.sum_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp only [dw, spatialSecondFDerivL_diffQuot, hessianMatrix_apply,
          space_slabMk, slabTime_slabMk]
        have hfd_eq : fderiv ℝ (fun y ↦ w (slabMk y t)) = fun y ↦ spatialFDerivL w (slabMk y t) :=
          funext fun y ↦ (w.hasSpatialFDerivAt t y).fderiv
        rw [hfd_eq, (w.hasSpatialSecondFDerivAt t (x + h • e_s)).fderiv,
          (w.hasSpatialSecondFDerivAt t x).fderiv]
        simp [e_s]
      · intro j' _ hj'; simp [hj']
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro i' _ hi'; simp [hi']
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [bootJetOf_apply, Prod.smul_fst, Prod.fst_sub, Prod.fst_add, Prod.fst_sum,
      smul_zero, Finset.sum_const_zero, add_zero]
    exact h1
  · simp [bootJetOf_apply, jet4Of_apply, Prod.fst_sum, Prod.snd_sum, h2]
  · simp [bootJetOf_apply, jet4Of_apply, Prod.fst_sum, Prod.snd_sum, h3]
  · simp [bootJetOf_apply, jet4Of_apply, Prod.snd_sum, h4]

private lemma intervalIntegral_sum_mul {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (f : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∫ θ in (0 : ℝ)..1, (∑ i : ι, c i * f i θ) = ∑ i : ι, c i * ∫ θ in (0 : ℝ)..1, f i θ := by
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ ((hf i).const_mul (c i)).intervalIntegrable 0 1]
  exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _

private lemma interior_diffQuot_base_ftc
    {F_ext : JetSpace n → ℝ} (hF_cd : ContDiff ℝ ∞ F_ext)
    (hcont_fdv : ∀ v : JetSpace n, Continuous fun q ↦ fderiv ℝ F_ext q v)
    {τ : ℝ} (hτ : 0 < τ) (hα1' : (1 / 2 : ℝ≥0) ≤ 1)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (s : Fin n) {h : ℝ} (hh_ne : h ≠ 0) (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ)
    (A_hs : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (B₀ B₁ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (B₂ : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hA_eq : ∀ i j p, A_hs i j p = ∫ θ in (0 : ℝ)..1,
      fderiv ℝ F_ext (bootSeg w s h θ p) (0, 0, 0, Matrix.single i j 1))
    (hB₀_eq : ∀ p, B₀ p = ∫ θ in (0 : ℝ)..1,
      fderiv ℝ F_ext (bootSeg w s h θ p) (EuclideanSpace.single s 1, 0, 0, 0))
    (hB₁_eq : ∀ p, B₁ p = ∫ θ in (0 : ℝ)..1,
      fderiv ℝ F_ext (bootSeg w s h θ p) (0, 1, 0, 0))
    (hB₂_eq : ∀ i p, B₂ i p = ∫ θ in (0 : ℝ)..1,
      fderiv ℝ F_ext (bootSeg w s h θ p) (0, 0, EuclideanSpace.single i 1, 0)) :
    let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
    let dw := diffQuot hτ s h w
    h⁻¹ * (F_ext (bootJetOf w (x + h • e_s) t) - F_ext (bootJetOf w x t)) =
      B₀ (slabMk x t) + B₁ (slabMk x t) * valueHolderL hα1' dw (slabMk x t) +
      (∑ i : Fin n, B₂ i (slabMk x t) *
        spatialFDerivL dw (slabMk x t) (EuclideanSpace.single i 1)) +
      ∑ i : Fin n, ∑ j : Fin n, A_hs i j (slabMk x t) *
        spatialSecondFDerivL dw (slabMk x t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  intro e_s dw
  let γ : ℝ → JetSpace n := fun θ ↦ (1 - θ) • bootJetOf w x t + θ • bootJetOf w (x + h • e_s) t
  have hcγ : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_d : ∀ θ, HasDerivAt γ (bootJetOf w (x + h • e_s) t - bootJetOf w x t) θ := fun θ ↦
    ((((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).smul
      (hasDerivAt_const θ (bootJetOf w x t))).add
      ((hasDerivAt_id θ).smul (hasDerivAt_const θ (bootJetOf w (x + h • e_s) t)))).congr_deriv
      (by module)
  have hcomp_d : ∀ θ, HasDerivAt (fun τ ↦ F_ext (γ τ))
      (fderiv ℝ F_ext (γ θ) (bootJetOf w (x + h • e_s) t - bootJetOf w x t)) θ := fun θ ↦
    (hF_cd.differentiable (by simp) (γ θ)).hasFDerivAt.comp_hasDerivAt θ (hγ_d θ)
  have hftc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hcomp_d θ) (((hcont_fdv _).comp hcγ).intervalIntegrable 0 1)
  rw [show γ 0 = bootJetOf w x t by simp [γ],
    show γ 1 = bootJetOf w (x + h • e_s) t by simp [γ]] at hftc0
  rw [← hftc0, ← intervalIntegral.integral_const_mul]
  let B₀_v : JetSpace n := (e_s, 0, 0, 0)
  let B₁_v : JetSpace n := (0, 1, 0, 0)
  let B₂_v : Fin n → JetSpace n := fun i ↦ (0, 0, EuclideanSpace.single i 1, 0)
  let v_R : Fin n → Fin n → JetSpace n := fun i j ↦ (0, 0, 0, Matrix.single i j 1)
  have hdecomp := bootJetOf_diffQuot_decomp hτ hα1' w s hh_ne x t
  dsimp only at hdecomp
  have hlin_int : ∀ θ, h⁻¹ * fderiv ℝ F_ext (γ θ)
      (bootJetOf w (x + h • e_s) t - bootJetOf w x t) =
      fderiv ℝ F_ext (γ θ) B₀_v + valueHolderL hα1' dw (slabMk x t) * fderiv ℝ F_ext (γ θ) B₁_v +
      (∑ i : Fin n, spatialFDerivL dw (slabMk x t) (EuclideanSpace.single i 1) *
        fderiv ℝ F_ext (γ θ) (B₂_v i)) +
      ∑ i : Fin n, ∑ j : Fin n, spatialSecondFDerivL dw (slabMk x t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
        fderiv ℝ F_ext (γ θ) (v_R i j) := fun θ ↦ by
    have h_sm := congrArg (fderiv ℝ F_ext (γ θ)) hdecomp
    rw [ContinuousLinearMap.map_smul, smul_eq_mul] at h_sm
    dsimp only [e_s, dw, B₀_v, B₁_v, B₂_v, v_R] at h_sm ⊢
    rw [h_sm, map_add, map_add, map_add, map_smul, smul_eq_mul, map_sum, map_sum]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
  rw [intervalIntegral.integral_congr fun θ _ ↦ hlin_int θ]
  have hcf : ∀ v : JetSpace n, Continuous (fun θ ↦ fderiv ℝ F_ext (γ θ) v) :=
    fun v ↦ (hcont_fdv v).comp hcγ
  have hint : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable g MeasureTheory.volume 0 1 :=
    fun hg ↦ hg.intervalIntegrable 0 1
  have i₀ := hint (hcf B₀_v)
  have i₁ := hint ((hcf B₁_v).const_mul (valueHolderL hα1' dw (slabMk x t)))
  have i₂ := hint (continuous_finsetSum Finset.univ fun i _ ↦ (hcf (B₂_v i)).const_mul
    (spatialFDerivL dw (slabMk x t) (EuclideanSpace.single i 1)))
  have i₃ := hint (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ
    fun j _ ↦ (hcf (v_R i j)).const_mul (spatialSecondFDerivL dw (slabMk x t)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))
  rw [intervalIntegral.integral_add ((i₀.add i₁).add i₂) i₃,
    intervalIntegral.integral_add (i₀.add i₁) i₂, intervalIntegral.integral_add i₀ i₁,
    intervalIntegral.integral_const_mul (valueHolderL hα1' dw (slabMk x t)) _,
    intervalIntegral_sum_mul
      (fun i ↦ spatialFDerivL dw (slabMk x t) (EuclideanSpace.single i 1)) _ (fun i ↦ hcf _),
    intervalIntegral.integral_finsetSum fun i _ ↦
      hint (continuous_finsetSum Finset.univ fun j _ ↦ (hcf (v_R i j)).const_mul _)]
  have hγ_seg : ∀ θ, γ θ = bootSeg w s h θ (slabMk x t) := fun θ ↦ by
    simp [γ, bootSeg, e_s]
  simp_rw [intervalIntegral_sum_mul _ _ (fun j ↦ hcf _), hγ_seg]
  simp only [B₀_v, B₁_v, B₂_v, v_R, e_s, ← hB₀_eq, ← hB₁_eq, ← hB₂_eq, ← hA_eq]
  rw [mul_comm (valueHolderL hα1' dw (slabMk x t)) _,
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _,
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]

private lemma interior_diffQuot_base_pde
    {F_ext : JetSpace n → ℝ} (hF_cd : ContDiff ℝ ∞ F_ext)
    (hcont_fdv : ∀ v : JetSpace n, Continuous fun q ↦ fderiv ℝ F_ext q v)
    {τ : ℝ} (hτ : 0 < τ) (hα1' : (1 / 2 : ℝ≥0) ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r_out r_hi : ℝ} (hr_lt : r_out < r_hi)
    (w w_succ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw_dt : ∀ x ∈ ball x₀ r_hi, ∀ t : Icc (0 : ℝ) τ,
      w_succ (slabMk x t) = timeDerivL w (slabMk x t))
    (hw_pde : ∀ x ∈ ball x₀ r_hi, ∀ t : Icc (0 : ℝ) τ,
      w_succ (slabMk x t) = F_ext (bootJetOf w x t))
    (s : Fin n) {h : ℝ} (hh_ne : h ≠ 0) (hh_r : |h| < r_hi - r_out)
    {χ χ_s : EuclideanSpace ℝ (Fin n) → ℝ}
    (hχ_supp : tsupport χ ⊆ closedBall x₀ r_out)
    (hχs_1 : ∀ x ∈ closedBall x₀ r_out, χ_s x = 1)
    (w_χ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hwχ_eq : ∀ p, w_χ p = χ p.val.space) (hwχ_dt : timeDerivL w_χ = 0)
    (χ_hs χs_hs : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hχhs_eq : ∀ p, χ_hs p = χ p.val.space) (hχshs_eq : ∀ p, χs_hs p = χ_s p.val.space)
    (dχ_hs : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hdχ_hs : ∀ i p, dχ_hs i p = spatialFDerivL w_χ p (EuclideanSpace.single i 1))
    (ddχ_hs : Fin n → Fin n →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hddχ_hs : ∀ i j p, ddχ_hs i j p =
      spatialSecondFDerivL w_χ p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    {lam₁ : ℝ}
    (A_hs : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (B₀ B₁ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (B₂ : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hA_eq : ∀ i j p, A_hs i j p = ∫ θ in (0 : ℝ)..1,
      fderiv ℝ F_ext (bootSeg w s h θ p) (0, 0, 0, Matrix.single i j 1))
    (hB₀_eq : ∀ p, B₀ p = ∫ θ in (0 : ℝ)..1,
      fderiv ℝ F_ext (bootSeg w s h θ p) (EuclideanSpace.single s 1, 0, 0, 0))
    (hB₁_eq : ∀ p, B₁ p = ∫ θ in (0 : ℝ)..1,
      fderiv ℝ F_ext (bootSeg w s h θ p) (0, 1, 0, 0))
    (hB₂_eq : ∀ i p, B₂ i p = ∫ θ in (0 : ℝ)..1,
      fderiv ℝ F_ext (bootSeg w s h θ p) (0, 0, EuclideanSpace.single i 1, 0)) :
    let a_h : Fin n → Fin n →
        HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i j ↦
      χs_hs * A_hs i j + (if i = j then lam₁ else 0) • (1 - χs_hs)
    let dw := diffQuot hτ s h w
    let dw_val := valueHolderL hα1' dw
    let dw_dx : Fin n →
        HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i ↦
      HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
        (spatialFDerivHolderL hα1' dw)
    let commTerm : Fin n → Fin n →
        HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i j ↦
      dχ_hs i * dw_dx j + dχ_hs j * dw_dx i + ddχ_hs i j * dw_val
    euclideanParabolicOperatorL hα1' a_h 0 0
      (ContinuousLinearMap.compParabolicC2Holder₂ (ContinuousLinearMap.mul ℝ ℝ) hα1' w_χ dw) =
      χ_hs * (B₀ + B₁ * dw_val + ∑ i : Fin n, B₂ i * dw_dx i) -
        ∑ i : Fin n, ∑ j : Fin n, a_h i j * commTerm i j := by
  intro a_h dw dw_val dw_dx commTerm
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  let u_h := ContinuousLinearMap.compParabolicC2Holder₂ (ContinuousLinearMap.mul ℝ ℝ) hα1' w_χ dw
  change euclideanParabolicOperatorL hα1' a_h 0 0 u_h = _
  ext p
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  rw [euclideanParabolicOperatorL_apply]
  simp only [Pi.zero_apply, HolderSpace.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    HolderSpace.sub_apply, HolderSpace.mul_apply, HolderSpace.sum_apply,
    HolderSpace.add_apply, hχhs_eq, space_slabMk]
  by_cases hp_in : x ∈ closedBall x₀ r_out
  · have hp_hi : x ∈ ball x₀ r_hi := closedBall_subset_ball hr_lt hp_in
    have hp_shift : x + h • e_s ∈ ball x₀ r_hi := by
      rw [mem_ball, dist_eq_norm]; rw [mem_closedBall, dist_eq_norm] at hp_in
      have := norm_add_le (x - x₀) (h • e_s)
      rw [show (x - x₀) + h • e_s = (x + h • e_s) - x₀ by abel, norm_smul, Real.norm_eq_abs,
        he_norm, mul_one] at this
      linarith
    have ha_eq : ∀ i j, a_h i j (slabMk x t) = A_hs i j (slabMk x t) := fun i j ↦ by
      dsimp only [a_h]; split_ifs <;> simp [hχshs_eq, hχs_1 x hp_in]
    have hut : timeDerivL u_h (slabMk x t) = χ x * timeDerivL dw (slabMk x t) := by
      simp [u_h, ContinuousLinearMap.timeDerivL_compParabolicC2Holder₂, hwχ_eq, hwχ_dt]
    have huxx : ∀ i j, spatialSecondFDerivL u_h (slabMk x t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        χ x * spatialSecondFDerivL dw (slabMk x t)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          commTerm i j (slabMk x t) := fun i j ↦ by
      dsimp only [u_h, commTerm]
      rw [ContinuousLinearMap.spatialSecondFDerivL_compParabolicC2Holder₂]
      simp only [ContinuousLinearMap.mul_apply', HolderSpace.add_apply, HolderSpace.mul_apply,
        hwχ_eq, hdχ_hs, hddχ_hs, dw_dx, dw_val, HolderSpace.compLeftL_apply,
        ContinuousLinearMap.apply_apply, spatialFDerivHolderL_apply, valueHolderL_apply,
        space_slabMk]
      ring
    have hdt_dw : timeDerivL dw (slabMk x t) =
        h⁻¹ * (F_ext (bootJetOf w (x + h • e_s) t) - F_ext (bootJetOf w x t)) := by
      dsimp only [dw]
      rw [timeDerivL_diffQuot, space_slabMk, slabTime_slabMk,
        ← hw_dt _ hp_shift t, ← hw_dt _ hp_hi t, hw_pde _ hp_shift t, hw_pde _ hp_hi t]
    have hftc : h⁻¹ * (F_ext (bootJetOf w (x + h • e_s) t) - F_ext (bootJetOf w x t)) =
        B₀ (slabMk x t) + B₁ (slabMk x t) * dw_val (slabMk x t) +
        ∑ i : Fin n, B₂ i (slabMk x t) * dw_dx i (slabMk x t) +
        ∑ i : Fin n, ∑ j : Fin n, A_hs i j (slabMk x t) *
          spatialSecondFDerivL dw (slabMk x t)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      simpa only [dw_dx, dw_val, HolderSpace.compLeftL_apply, ContinuousLinearMap.apply_apply,
        spatialFDerivHolderL_apply] using
        interior_diffQuot_base_ftc hF_cd hcont_fdv hτ hα1' w s hh_ne x t
          A_hs B₀ B₁ B₂ hA_eq hB₀_eq hB₁_eq hB₂_eq
    have hsum_eq : (∑ i : Fin n, ∑ j : Fin n, a_h i j (slabMk x t) *
        spatialSecondFDerivL u_h (slabMk x t) (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) =
        χ x * (∑ i, ∑ j, A_hs i j (slabMk x t) * spatialSecondFDerivL dw (slabMk x t)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        ∑ i, ∑ j, a_h i j (slabMk x t) * commTerm i j (slabMk x t) := by
      calc _ = ∑ i, ∑ j, (χ x * (A_hs i j (slabMk x t) * spatialSecondFDerivL dw (slabMk x t)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
            a_h i j (slabMk x t) * commTerm i j (slabMk x t)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [huxx i j, mul_add, ha_eq i j]; ring
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hut, hsum_eq, hdt_dw, hftc]; ring
  · have hopen : IsOpen (closedBall x₀ r_out)ᶜ := isClosed_closedBall.isOpen_compl
    have hev_z : ∀ y ∈ (closedBall x₀ r_out)ᶜ, (fun z ↦ w_χ (slabMk z t)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
      fun y hy ↦ Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz ↦ by
        dsimp only; rw [hwχ_eq, space_slabMk]
        exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hz (hχ_supp hmem)
    have hχ0 : χ x = 0 := by simpa [hwχ_eq] using (hev_z x hp_in).self_of_nhds
    have hdx_wx : ∀ y ∈ (closedBall x₀ r_out)ᶜ, spatialFDerivL w_χ (slabMk y t) = 0 := fun y hy ↦ by
      rw [← (w_χ.hasSpatialFDerivAt t y).fderiv, (hev_z y hy).fderiv_eq, fderiv_const_apply]
    have hdxx_wx : spatialSecondFDerivL w_χ (slabMk x t) = 0 := by
      have hev : (fun y ↦ spatialFDerivL w_χ (slabMk y t)) =ᶠ[𝓝 x] fun _ ↦ 0 :=
        Filter.eventually_of_mem (hopen.mem_nhds hp_in) hdx_wx
      rw [← (w_χ.hasSpatialSecondFDerivAt t x).fderiv, hev.fderiv_eq, fderiv_const_apply]
    have hdx0 := hdx_wx x hp_in
    have hut0 : timeDerivL u_h (slabMk x t) = 0 := by
      simp [u_h, ContinuousLinearMap.timeDerivL_compParabolicC2Holder₂, hwχ_eq, hχ0, hwχ_dt]
    have huxx0 : ∀ i j, spatialSecondFDerivL u_h (slabMk x t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0 := fun i j ↦ by
      simp [u_h, ContinuousLinearMap.spatialSecondFDerivL_compParabolicC2Holder₂, hwχ_eq, hχ0,
        hdx0, hdxx_wx]
    have hcomm0 : ∀ i j, commTerm i j (slabMk x t) = 0 := fun i j ↦ by
      simp [commTerm, hdχ_hs, hddχ_hs, hdx0, hdxx_wx]
    rw [hut0, Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by rw [huxx0 i j, mul_zero],
      hχ0, Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by rw [hcomm0 i j, mul_zero]]
    ring

private lemma interior_diffQuot_base_a_par
    {F_ext : JetSpace n → ℝ} (hF_cd : ContDiff ℝ ∞ F_ext)
    (hcont_fdv : ∀ v : JetSpace n, Continuous fun q ↦ fderiv ℝ F_ext q v)
    {lam₁ Lam₁ δ_par : ℝ} (hlam₁ : 0 < lam₁) (hLam₁ : lam₁ ≤ Lam₁)
    {K_tube : Set (JetSpace n)}
    (hpar_thick : ∀ q₀ ∈ K_tube, ∀ q : JetSpace n, dist q q₀ ≤ δ_par →
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        (lam₁ / 2) * ‖ξ‖ ^ 2 ≤
          (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ ∧
        (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ ≤
          (2 * Lam₁) * ‖ξ‖ ^ 2)
    {τ : ℝ} (hτ : 0 < τ) {x₀ : EuclideanSpace ℝ (Fin n)} {r_cut r_hi : ℝ} (hrc_lt : r_cut < r_hi)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw_mem : ∀ x ∈ ball x₀ r_hi, ∀ t : Icc (0 : ℝ) τ, bootJetOf w x t ∈ K_tube)
    (s : Fin n) {h₀ h : ℝ} (hh_le : |h| ≤ h₀)
    (hh₀_2 : h₀ + ((n : ℝ) + 6) * ‖w‖ * √h₀ ≤ δ_par)
    {χ_s : EuclideanSpace ℝ (Fin n) → ℝ} (hχs_supp : tsupport χ_s ⊆ closedBall x₀ r_cut)
    (hχs_01 : ∀ x, χ_s x ∈ Icc (0 : ℝ) 1)
    (χs_hs : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hχshs_eq : ∀ p, χs_hs p = χ_s p.val.space)
    (A_hs : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hA_eq : ∀ i j p, A_hs i j p = ∫ θ in (0 : ℝ)..1,
      fderiv ℝ F_ext (bootSeg w s h θ p) (0, 0, 0, Matrix.single i j 1)) :
    let a_h : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i j ↦
      χs_hs * A_hs i j + (if i = j then lam₁ else 0) • (1 - χs_hs)
    ∀ p (ξ : EuclideanSpace ℝ (Fin n)),
      (lam₁ / 2) * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a_h i j p).toQuadraticForm' ξ ∧
      (Matrix.of fun i j ↦ a_h i j p).toQuadraticForm' ξ ≤ (2 * Lam₁) * ‖ξ‖ ^ 2 := by
  intro a_h p ξ
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  let K_w : ℝ := ((n : ℝ) + 6) * ‖w‖
  have hKw_nn : 0 ≤ K_w := by positivity
  let v_R : Fin n → Fin n → JetSpace n := fun i j ↦ (0, 0, 0, Matrix.single i j 1)
  have hI_quad : (1 : Matrix (Fin n) (Fin n) ℝ).toQuadraticForm' ξ = ‖ξ‖ ^ 2 := by
    rw [toQuadraticForm'_eq_doubleSum, PiLp.norm_sq_eq_of_L2]; simp [Matrix.one_apply, sq]
  have hsplit : (Matrix.of fun i j ↦ a_h i j p).toQuadraticForm' ξ =
      χ_s p.val.space * (Matrix.of fun i j ↦ A_hs i j p).toQuadraticForm' ξ +
      (1 - χ_s p.val.space) * (lam₁ * ‖ξ‖ ^ 2) := by
    rw [toQuadraticForm'_eq_doubleSum, toQuadraticForm'_eq_doubleSum, ← hI_quad,
      toQuadraticForm'_eq_doubleSum]
    simp only [a_h, HolderSpace.add_apply, HolderSpace.mul_apply, HolderSpace.smul_apply,
      HolderSpace.sub_apply, HolderSpace.one_apply, hχshs_eq, smul_eq_mul]
    simp_rw [Matrix.of_apply, Matrix.one_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hsplit]
  have hχs_mem := hχs_01 p.val.space
  by_cases hp_in : p.val.space ∈ closedBall x₀ r_cut
  · have hp_hi : p.val.space ∈ ball x₀ r_hi := closedBall_subset_ball hrc_lt hp_in
    have hq₀_mem : bootJetOf w p.val.space (slabTime p) ∈ K_tube :=
      hw_mem p.val.space hp_hi (slabTime p)
    have hseg_par : ∀ θ ∈ Icc (0 : ℝ) 1,
        (lam₁ / 2) * ‖ξ‖ ^ 2 ≤
          (matrixPartialDeriv (fun R ↦ F_ext ((bootSeg w s h θ p).1, (bootSeg w s h θ p).2.1,
            (bootSeg w s h θ p).2.2.1, R)) (bootSeg w s h θ p).2.2.2).toQuadraticForm' ξ ∧
        (matrixPartialDeriv (fun R ↦ F_ext ((bootSeg w s h θ p).1, (bootSeg w s h θ p).2.1,
            (bootSeg w s h θ p).2.2.1, R)) (bootSeg w s h θ p).2.2.2).toQuadraticForm' ξ ≤
          (2 * Lam₁) * ‖ξ‖ ^ 2 := fun θ hθ ↦ by
      refine hpar_thick _ hq₀_mem _ ?_ ξ
      have hdiff_s : bootSeg w s h θ p - bootJetOf w p.val.space (slabTime p) =
          θ • (bootJetOf w (p.val.space + h • e_s) (slabTime p) -
            bootJetOf w p.val.space (slabTime p)) := by dsimp only [bootSeg, e_s]; module
      rw [dist_eq_norm, hdiff_s, norm_smul, Real.norm_of_nonneg hθ.1]
      have hdist_w : ‖bootJetOf w (p.val.space + h • e_s) (slabTime p) -
          bootJetOf w p.val.space (slabTime p)‖ ≤ δ_par := by
        rw [bootJetOf_apply, bootJetOf_apply, Prod.norm_def]
        refine max_le ?_ ?_
        · change ‖(p.val.space + h • e_s) - p.val.space‖ ≤ δ_par
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he_norm, mul_one]
          nlinarith [hh₀_2, Real.sqrt_nonneg h₀, hKw_nn]
        · have hj := holder_jet4Of_le_of_parabolicC2 w (p.val.space + h • e_s) p.val.space
            (slabTime p) (slabTime p)
          have hpd : parabolicDist (p.val.space + h • e_s, (slabTime p).val)
              (p.val.space, (slabTime p).val) = |h| := by
            rw [parabolicDist_def, sub_self, abs_zero, Real.sqrt_zero, add_zero]
            change ‖(p.val.space + h • e_s) - p.val.space‖ = |h|
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he_norm, mul_one]
          rw [hpd] at hj
          have hsqrt : |h| ^ (1 / 2 : ℝ) ≤ √h₀ :=
            Real.sqrt_eq_rpow h₀ ▸ Real.rpow_le_rpow (abs_nonneg _) hh_le (by norm_num)
          exact hj.trans ((mul_le_mul_of_nonneg_left hsqrt hKw_nn).trans
            (by linarith [abs_nonneg h, hh₀_2, hh_le]))
      exact (mul_le_mul hθ.2 hdist_w (norm_nonneg _) zero_le_one).trans (one_mul _).le
    have hA_quad : (lam₁ / 2) * ‖ξ‖ ^ 2 ≤
        (Matrix.of fun i j ↦ A_hs i j p).toQuadraticForm' ξ ∧
        (Matrix.of fun i j ↦ A_hs i j p).toQuadraticForm' ξ ≤ (2 * Lam₁) * ‖ξ‖ ^ 2 := by
      let matP : ℝ → Matrix (Fin n) (Fin n) ℝ := fun θ ↦
        matrixPartialDeriv (fun R ↦ F_ext ((bootSeg w s h θ p).1, (bootSeg w s h θ p).2.1,
          (bootSeg w s h θ p).2.2.1, R)) (bootSeg w s h θ p).2.2.2
      have hint_ij : ∀ i j : Fin n, IntervalIntegrable
          (fun θ ↦ matP θ i j * ξ i * ξ j) MeasureTheory.volume 0 1 := fun i j ↦ by
        have hc_seg : Continuous (fun θ : ℝ ↦ bootSeg w s h θ p) :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        simp_rw [show ∀ θ, matP θ i j = fderiv ℝ F_ext (bootSeg w s h θ p) (v_R i j)
            from fun θ ↦ matrixPartialDeriv_fderiv_eq hF_cd (bootSeg w s h θ p) i j]
        exact (((hcont_fdv (v_R i j)).comp hc_seg).mul continuous_const |>.mul
          continuous_const).intervalIntegrable 0 1
      have hint_i : ∀ i : Fin n, IntervalIntegrable
          (fun θ ↦ ∑ j : Fin n, matP θ i j * ξ i * ξ j) MeasureTheory.volume 0 1 := fun i ↦ by
        rw [show (fun θ ↦ ∑ j, matP θ i j * ξ i * ξ j) =
            ∑ j, fun θ ↦ matP θ i j * ξ i * ξ j from by ext θ; simp only [Finset.sum_apply]]
        exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_ij i j
      have hint_eq : (Matrix.of fun i j ↦ A_hs i j p).toQuadraticForm' ξ =
          ∫ θ in (0 : ℝ)..1, (matP θ).toQuadraticForm' ξ := by
        rw [toQuadraticForm'_eq_doubleSum]
        have hA_eq' : ∀ i j, A_hs i j p = ∫ θ in (0 : ℝ)..1, matP θ i j := fun i j ↦ by
          rw [hA_eq]; exact intervalIntegral.integral_congr fun θ _ ↦
            (matrixPartialDeriv_fderiv_eq hF_cd (bootSeg w s h θ p) i j).symm
        simp_rw [Matrix.of_apply, hA_eq', ← intervalIntegral.integral_mul_const,
          ← intervalIntegral.integral_finsetSum fun j _ ↦ hint_ij _ j]
        rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hint_i i]
        exact intervalIntegral.integral_congr fun θ _ ↦ (toQuadraticForm'_eq_doubleSum _ _).symm
      rw [hint_eq]
      have hint_q : IntervalIntegrable (fun θ ↦ (matP θ).toQuadraticForm' ξ)
          MeasureTheory.volume 0 1 := by
        rw [show (fun θ ↦ (matP θ).toQuadraticForm' ξ) =
            ∑ i, fun θ ↦ ∑ j, matP θ i j * ξ i * ξ j from by
              ext θ; simp only [Finset.sum_apply, toQuadraticForm'_eq_doubleSum]]
        exact IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_i i
      exact ⟨(by simp : (lam₁ / 2) * ‖ξ‖ ^ 2 = ∫ _ in (0 : ℝ)..1, (lam₁ / 2) * ‖ξ‖ ^ 2).trans_le
          (intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint_q
            fun θ hθ ↦ (hseg_par θ hθ).1),
        (intervalIntegral.integral_mono_on zero_le_one hint_q intervalIntegrable_const
          fun θ hθ ↦ (hseg_par θ hθ).2).trans_eq (by simp)⟩
    have h1_low : (lam₁ / 2) * ‖ξ‖ ^ 2 ≤ lam₁ * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hlam₁]) (sq_nonneg _)
    have h2_hi : lam₁ * ‖ξ‖ ^ 2 ≤ (2 * Lam₁) * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hlam₁, hLam₁]) (sq_nonneg _)
    refine ⟨(by ring : (lam₁ / 2) * ‖ξ‖ ^ 2 = χ_s p.val.space * ((lam₁ / 2) * ‖ξ‖ ^ 2) +
        (1 - χ_s p.val.space) * ((lam₁ / 2) * ‖ξ‖ ^ 2)).trans_le (add_le_add
        (mul_le_mul_of_nonneg_left hA_quad.1 hχs_mem.1)
        (mul_le_mul_of_nonneg_left h1_low (by linarith [hχs_mem.2]))),
      (add_le_add (mul_le_mul_of_nonneg_left hA_quad.2 hχs_mem.1)
        (mul_le_mul_of_nonneg_left h2_hi (by linarith [hχs_mem.2]))).trans_eq (by ring)⟩
  · have hχs0 : χ_s p.val.space = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hp_in (hχs_supp hmem)
    rw [hχs0]; simp only [zero_mul, sub_zero, one_mul, zero_add]
    exact ⟨mul_le_mul_of_nonneg_right (by linarith [hlam₁]) (sq_nonneg _),
      mul_le_mul_of_nonneg_right (by linarith [hlam₁, hLam₁]) (sq_nonneg _)⟩

/-- Base interior difference-quotient bootstrap step for `w_succ = F_ext (bootJetOf w)`
(`k = 0, L = []`). -/
theorem interior_diffQuot_base
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ}
    (hF_cd : ContDiff ℝ ∞ F_ext) (hF_cs : HasCompactSupport F_ext)
    {lam₁ Lam₁ δ_par : ℝ} (hlam₁ : 0 < lam₁) (hLam₁ : lam₁ ≤ Lam₁) (hδ_par : 0 < δ_par)
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × BootJet4 n)}
    (hpar_thick : ∀ q₀ ∈ K_tube, ∀ q : EuclideanSpace ℝ (Fin n) × BootJet4 n, dist q q₀ ≤ δ_par →
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        (lam₁ / 2) * ‖ξ‖ ^ 2 ≤
          (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ ∧
        (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ ≤
          (2 * Lam₁) * ‖ξ‖ ^ 2)
    {τ : ℝ} (hτ : 0 < τ)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r_in r_out r_hi : ℝ}
    (hr1 : 0 < r_in) (hr2 : r_in < r_out) (hr3 : r_out < r_hi)
    (w w_succ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw_dt : ∀ x ∈ ball x₀ r_hi, ∀ t : Icc (0 : ℝ) τ,
      w_succ (slabMk x t) = timeDerivL w (slabMk x t))
    (hw_pde : ∀ x ∈ ball x₀ r_hi, ∀ t : Icc (0 : ℝ) τ,
      w_succ (slabMk x t) = F_ext (bootJetOf w x t))
    (hw_mem : ∀ x ∈ ball x₀ r_hi, ∀ t : Icc (0 : ℝ) τ, bootJetOf w x t ∈ K_tube)
    (hw_init : ∀ x ∈ ball x₀ r_hi,
      ContDiffAt ℝ ∞ (fun y ↦ w (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩)) x)
    (s : Fin n) :
    ∃ w_new : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      ∀ x ∈ closedBall x₀ r_in, ∀ t : Icc (0 : ℝ) τ,
        w_new (slabMk x t) = spatialFDerivL w (slabMk x t) (EuclideanSpace.single s 1) := by
  have hα : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hα1' : (1 / 2 : ℝ≥0) ≤ 1 := hα1.le
  let r_cut : ℝ := (2 * r_out + r_hi) / 3
  let r_mid : ℝ := (r_out + 2 * r_hi) / 3
  have hrc1 : r_out < r_cut := by dsimp only [r_cut]; linarith
  have hrc2 : r_cut < r_mid := by dsimp only [r_cut, r_mid]; linarith
  have hrc3 : r_mid < r_hi := by dsimp only [r_mid]; linarith
  obtain ⟨χ, hχ_cd, hχ_cs, hχ_supp, hχ_01, hχ_1, _⟩ :=
    exists_smooth_radial_cutoff x₀ hr1.le hr2
  obtain ⟨χ_s, hχs_cd, hχs_cs, hχs_supp, hχs_01, hχs_1, _⟩ :=
    exists_smooth_radial_cutoff x₀ (hr1.trans hr2).le hrc1
  obtain ⟨w_χ, hwχ_eq, hwχ_dt⟩ := exists_constTime_parabolicC2 (α := 1 / 2) hα1' hτ hχ_cd hχ_cs
  obtain ⟨χ_hs, hχhs_eq⟩ := exists_holderSpace_of_smooth_compactSupport hα hα1' hτ hχ_cd hχ_cs
  obtain ⟨χs_hs, hχshs_eq⟩ := exists_holderSpace_of_smooth_compactSupport hα hα1' hτ hχs_cd hχs_cs
  let dχ_hs : Fin n → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i ↦
    HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
      (spatialFDerivHolderL hα1' w_χ)
  have hdχ_hs : ∀ i p, dχ_hs i p = spatialFDerivL w_χ p (EuclideanSpace.single i 1) :=
    fun i p ↦ by simp [dχ_hs, spatialFDerivHolderL_apply]
  let ddχ_hs : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i j ↦
    HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1))
      (HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1))
        (spatialSecondFDerivL w_χ))
  have hddχ_hs : ∀ i j p, ddχ_hs i j p =
      spatialSecondFDerivL w_χ p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    fun i j p ↦ by simp [ddχ_hs]
  obtain ⟨C_init, hCinit_nn, hCinit⟩ := norm_spatialTrace_cutoff_diffQuot_le hα1' hτ
    (hr1.trans hr2) (hrc1.trans hrc2) hrc3 hχ_cd hχ_supp w_χ (fun p ↦ hwχ_eq p)
    w hw_init s
  obtain ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, hF_bd0, hF_bd1, hF_bd2⟩ :=
    exists_fderiv_global_bounds hF_cd hF_cs
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have hF_bd_dir : ∀ v : JetSpace n, ∀ q : JetSpace n,
      |fderiv ℝ F_ext q v| ≤ M₁ * ‖v‖ := fun v q ↦ by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hF_bd1 q) (norm_nonneg _))
  have hF_lip_dir : ∀ v : JetSpace n, ∀ q₁ q₂ : JetSpace n,
      |fderiv ℝ F_ext q₁ v - fderiv ℝ F_ext q₂ v| ≤ M₂ * ‖v‖ * dist q₁ q₂ := fun v q₁ q₂ ↦ by
    rw [← Real.norm_eq_abs, ← _root_.sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right
      (fderiv_lip_of_norm_fderiv2_le hF_cd hF_bd2 q₁ q₂) (norm_nonneg _)).trans_eq (by ring))
  have hcont_fdv : ∀ v : JetSpace n, Continuous (fun q ↦ fderiv ℝ F_ext q v) := fun v ↦
    Metric.continuous_iff.mpr fun q ε hε ↦
      ⟨ε / (M₂ * ‖v‖ + 1), by positivity, fun q' hqq' ↦ by
        rw [Real.dist_eq]
        calc |fderiv ℝ F_ext q' v - fderiv ℝ F_ext q v|
            ≤ M₂ * ‖v‖ * dist q' q := hF_lip_dir v q' q
          _ < (M₂ * ‖v‖ + 1) * (ε / (M₂ * ‖v‖ + 1)) := by
              nlinarith only [hqq', dist_nonneg (x := q') (y := q), mul_nonneg hM₂ (norm_nonneg v)]
          _ = ε := mul_div_cancel₀ ε (by positivity)⟩
  let K_w : ℝ := ((n : ℝ) + 6) * ‖w‖
  have hKw_nn : 0 ≤ K_w := by positivity
  have hh₀_ex : ∃ h₀ > 0, h₀ ≤ (r_hi - r_mid) / 2 ∧ h₀ + K_w * √h₀ ≤ δ_par ∧
      h₀ ≤ r_mid - r_cut := by
    let δ₁ := min ((r_hi - r_mid) / 2) (r_mid - r_cut)
    let δ₂ := min (δ_par / 2) ((δ_par / (2 * (K_w + 1))) ^ 2)
    refine ⟨min δ₁ δ₂, lt_min (lt_min (by linarith) (by linarith)) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), ?_, (min_le_left _ _).trans (min_le_right _ _)⟩
    have hle1 : min δ₁ δ₂ ≤ δ_par / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hsq : √(min δ₁ δ₂) ≤ δ_par / (2 * (K_w + 1)) :=
      (Real.sqrt_le_sqrt ((min_le_right _ _).trans (min_le_right _ _))).trans_eq
        (Real.sqrt_sq (by positivity))
    calc min δ₁ δ₂ + K_w * √(min δ₁ δ₂)
        ≤ δ_par / 2 + (K_w + 1) * (δ_par / (2 * (K_w + 1))) := by gcongr; linarith
      _ = δ_par := by field_simp; ring
  obtain ⟨h₀, hh₀_pos, hh₀_1, hh₀_2, hh₀_3⟩ := hh₀_ex
  have hseg_hold : ∀ h, 0 < |h| → |h| ≤ h₀ → ∀ θ ∈ Icc (0 : ℝ) 1, ∀ p q,
      dist (bootSeg w s h θ p) (bootSeg w s h θ q) ≤
        (1 + K_w) * dist p q + (1 + K_w) * dist p q ^ (1 / 2 : ℝ) := fun h _ _ θ hθ p q ↦ by
    have hb_le : ∀ v : EuclideanSpace ℝ (Fin n),
        ‖bootJetOf w (p.val.space + v) (slabTime p) - bootJetOf w (q.val.space + v) (slabTime q)‖ ≤
          dist p q + K_w * dist p q ^ (1 / 2 : ℝ) := fun v ↦ by
      rw [bootJetOf_apply, bootJetOf_apply, Prod.norm_def]
      refine max_le ?_ ?_
      · change ‖(p.val.space + v) - (q.val.space + v)‖ ≤ _
        rw [add_sub_add_right_eq_sub, ← dist_eq_norm]
        have hdx : dist p.val.space q.val.space ≤ dist p q := by
          rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq]
          exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
        exact hdx.trans (le_add_of_nonneg_right (by positivity))
      · have h1 := holder_jet4Of_le_of_parabolicC2 w (p.val.space + v) (q.val.space + v)
          (slabTime p) (slabTime q)
        have hpd : parabolicDist (p.val.space + v, (slabTime p).val)
            (q.val.space + v, (slabTime q).val) = dist p q := by
          rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq, parabolicDist_def, coe_slabTime,
            coe_slabTime, dist_eq_norm, add_sub_add_right_eq_sub]
        rw [hpd] at h1
        exact h1.trans (le_add_of_nonneg_left dist_nonneg)
    have hdiff : bootSeg w s h θ p - bootSeg w s h θ q =
        (1 - θ) • (bootJetOf w p.val.space (slabTime p) - bootJetOf w q.val.space (slabTime q)) +
        θ • (bootJetOf w (p.val.space + h • e_s) (slabTime p) -
          bootJetOf w (q.val.space + h • e_s) (slabTime q)) := by
      dsimp only [bootSeg, e_s]; module
    rw [dist_eq_norm, hdiff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hθ.2]), Real.norm_of_nonneg hθ.1]
    refine (add_le_add
      (mul_le_mul_of_nonneg_left (by simpa only [add_zero] using hb_le 0) (by linarith [hθ.2]))
      (mul_le_mul_of_nonneg_left (hb_le (h • e_s)) hθ.1)).trans ?_
    nlinarith [dist_nonneg (x := p) (y := q),
      Real.rpow_nonneg (dist_nonneg (x := p) (y := q)) (1 / 2 : ℝ)]
  have hint_fderiv_hs : ∀ v : JetSpace n,
      ∃ C_v ≥ 0, ∀ {h : ℝ}, 0 < |h| → |h| ≤ h₀ →
        ∃ fv : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
          (∀ p, fv p = ∫ θ in (0 : ℝ)..1, fderiv ℝ F_ext (bootSeg w s h θ p) v) ∧ ‖fv‖ ≤ C_v := by
    intro v
    let M_v := M₁ * ‖v‖
    let H_v := max (2 * M_v) (M₂ * ‖v‖ * (2 + 2 * K_w))
    refine ⟨M_v + H_v, by positivity, fun {h} hh hhb ↦ ?_⟩
    have hg_bd : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ p, |fderiv ℝ F_ext (bootSeg w s h θ p) v| ≤ M_v :=
      fun θ _ p ↦ hF_bd_dir v (bootSeg w s h θ p)
    have hg_hold : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ p q,
        |fderiv ℝ F_ext (bootSeg w s h θ p) v - fderiv ℝ F_ext (bootSeg w s h θ q) v| ≤
          H_v * dist p q ^ (1 / 2 : ℝ) := fun θ hθ p q ↦ by
      by_cases h1 : 1 ≤ dist p q
      · exact ((abs_sub _ _).trans (by linarith [hg_bd θ hθ p, hg_bd θ hθ q])).trans
          ((mul_one (2 * M_v)).symm.le.trans (mul_le_mul (le_max_left _ _)
            (Real.one_le_rpow h1 (by norm_num)) zero_le_one (by positivity)))
      · push Not at h1
        have hle_d : dist p q ≤ dist p q ^ (1 / 2 : ℝ) :=
          (Real.rpow_one _).symm.trans_le
            (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h1.le (by norm_num) (by norm_num))
        have hd_s : dist (bootSeg w s h θ p) (bootSeg w s h θ q) ≤
            (2 + 2 * K_w) * dist p q ^ (1 / 2 : ℝ) :=
          (hseg_hold h hh hhb θ hθ p q).trans
            ((add_le_add (mul_le_mul_of_nonneg_left hle_d (by positivity)) le_rfl).trans_eq
              (by ring))
        refine ((hF_lip_dir v _ _).trans (mul_le_mul_of_nonneg_left hd_s (by positivity))).trans ?_
        dsimp only [H_v]; rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
    exact holderSpace_intervalIntegral hα (by positivity) (by positivity)
      (fun p ↦ ((hcont_fdv v).comp (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))).continuousOn) hg_bd hg_hold
  choose C_v hCv_nn hfv_ex using hint_fderiv_hs
  let v_R : Fin n → Fin n → JetSpace n := fun i j ↦ (0, 0, 0, Matrix.single i j 1)
  let M_a_coeff : ℝ :=
    (∑ i : Fin n, ∑ j : Fin n, (‖χs_hs‖ * C_v (v_R i j) + (1 + ‖χs_hs‖) * lam₁)) + 1
  have hMa_nn : 0 ≤ M_a_coeff :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      add_nonneg (mul_nonneg (norm_nonneg _) (hCv_nn _))
        (mul_nonneg (by positivity) hlam₁.le)) zero_le_one
  have hlam_half : 0 < lam₁ / 2 := by positivity
  obtain ⟨C_par, hCpar_pos, hCpar⟩ := exists_norm_euclideanCauchyDataCLE_symm_le
    (ι := Fin n) hα hα1 hlam_half (2 * Lam₁) hMa_nn (sub_nonneg.2 hτ.le)
  let B₀_v : JetSpace n := (e_s, 0, 0, 0)
  let B₁_v : JetSpace n := (0, 1, 0, 0)
  let B₂_v : Fin n → JetSpace n := fun i ↦ (0, 0, EuclideanSpace.single i 1, 0)
  let C_dw : ℝ := 25 * ‖w‖
  have hCdw_nn : 0 ≤ C_dw := by positivity
  let M_u : ℝ := C_par * (‖χ_hs‖ * (C_v B₀_v + C_v B₁_v * C_dw +
      ∑ i : Fin n, C_v (B₂_v i) * C_dw) +
    (∑ i : Fin n, ∑ j : Fin n,
      (‖χs_hs‖ * C_v (v_R i j) + (1 + ‖χs_hs‖) * lam₁) *
        (‖dχ_hs i‖ * C_dw + ‖dχ_hs j‖ * C_dw + ‖ddχ_hs i j‖ * C_dw)) + C_init) + 1
  have hMu_nn : 0 ≤ M_u :=
    add_nonneg (mul_nonneg hCpar_pos.le (add_nonneg (add_nonneg
      (mul_nonneg (norm_nonneg _) (add_nonneg (add_nonneg (hCv_nn _)
        (mul_nonneg (hCv_nn _) hCdw_nn)) (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (hCv_nn _) hCdw_nn)))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg
        (add_nonneg (mul_nonneg (norm_nonneg _) (hCv_nn _)) (mul_nonneg (by positivity) hlam₁.le))
        (by positivity))) hCinit_nn)) zero_le_one
  have hu_bd : ∀ {h : ℝ}, 0 < |h| → |h| ≤ h₀ →
      ‖ContinuousLinearMap.compParabolicC2Holder₂ (ContinuousLinearMap.mul ℝ ℝ) hα1' w_χ
        (diffQuot hτ s h w)‖ ≤ M_u := by
    intro h hh hh_le
    have hh_ne : h ≠ 0 := abs_pos.mp hh
    choose A_hs hA_eq hA_norm using fun i j ↦ hfv_ex (v_R i j) hh hh_le
    let a_h : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i j ↦
      χs_hs * A_hs i j + (if i = j then lam₁ else 0) • (1 - χs_hs)
    have ha_ij_bd : ∀ i j, ‖a_h i j‖ ≤ ‖χs_hs‖ * C_v (v_R i j) + (1 + ‖χs_hs‖) * lam₁ :=
      fun i j ↦ by
      have h1 : ‖χs_hs * A_hs i j‖ ≤ ‖χs_hs‖ * C_v (v_R i j) :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hA_norm i j) (norm_nonneg _))
      have hone : ‖(1 : HolderSpace (1 / 2 : ℝ≥0)
          (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)‖ ≤ 1 :=
        (HolderSpace.norm_le_of_norm_le_of_holderWith zero_le_one
          (fun _ ↦ by simp [HolderSpace.one_apply])
          (fun _ _ ↦ by simp [HolderSpace.one_apply] : HolderWith (0 : ℝ≥0) _ _)).trans (by simp)
      have h2 : ‖(if i = j then lam₁ else 0) • (1 - χs_hs)‖ ≤ (1 + ‖χs_hs‖) * lam₁ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hif : |if i = j then lam₁ else 0| ≤ lam₁ := by
          split_ifs <;> simp [abs_of_nonneg, hlam₁.le]
        exact (mul_le_mul hif ((norm_sub_le _ _).trans (add_le_add hone le_rfl))
          (norm_nonneg _) hlam₁.le).trans_eq (mul_comm _ _)
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have ha_norm : ∀ i j, ‖a_h i j‖ ≤ M_a_coeff := fun i j ↦ by
      have htnn : ∀ i' j', 0 ≤ ‖χs_hs‖ * C_v (v_R i' j') + (1 + ‖χs_hs‖) * lam₁ := fun _ _ ↦
        add_nonneg (mul_nonneg (norm_nonneg _) (hCv_nn _)) (mul_nonneg (by positivity) hlam₁.le)
      exact (ha_ij_bd i j).trans ((Finset.single_le_sum (fun j' _ ↦ htnn i j')
        (Finset.mem_univ j)).trans ((Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg
          fun j' _ ↦ htnn i' j') (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)))
    have ha_par : ∀ p (ξ : EuclideanSpace ℝ (Fin n)),
        (lam₁ / 2) * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a_h i j p).toQuadraticForm' ξ ∧
        (Matrix.of fun i j ↦ a_h i j p).toQuadraticForm' ξ ≤ (2 * Lam₁) * ‖ξ‖ ^ 2 :=
      interior_diffQuot_base_a_par hF_cd hcont_fdv hlam₁ hLam₁ hpar_thick hτ
        (hrc2.trans hrc3) w hw_mem s hh_le hh₀_2 hχs_supp hχs_01 χs_hs
        (fun p ↦ hχshs_eq p) A_hs (fun i j p ↦ hA_eq i j p)
    obtain ⟨B₀, hB₀_eq, hB₀_norm⟩ := hfv_ex B₀_v hh hh_le
    obtain ⟨B₁, hB₁_eq, hB₁_norm⟩ := hfv_ex B₁_v hh hh_le
    choose B₂ hB₂_eq hB₂_norm using fun i ↦ hfv_ex (B₂_v i) hh hh_le
    let dw := diffQuot hτ s h w
    let dw_val := valueHolderL hα1' dw
    let dw_dx : Fin n → HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i ↦
      HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
        (spatialFDerivHolderL hα1' dw)
    have hdw_val_bd : ‖dw_val‖ ≤ C_dw := diffQuotSpatial_val_norm_le hα1' hτ s hh_ne w
    have hdw_dx_bd : ∀ i, ‖dw_dx i‖ ≤ C_dw := fun i ↦
      (diffQuotSpatial_dx_norm_le hα1' hτ s hh_ne w i).trans (by linarith [norm_nonneg w])
    let commTerm : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i j ↦
      dχ_hs i * dw_dx j + dχ_hs j * dw_dx i + ddχ_hs i j * dw_val
    let rhs_h : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
      χ_hs * (B₀ + B₁ * dw_val + ∑ i : Fin n, B₂ i * dw_dx i) -
        ∑ i : Fin n, ∑ j : Fin n, a_h i j * commTerm i j
    let u_h := ContinuousLinearMap.compParabolicC2Holder₂ (ContinuousLinearMap.mul ℝ ℝ) hα1' w_χ dw
    have hPu_eq : euclideanParabolicOperatorL hα1' a_h 0 0 u_h = rhs_h :=
      interior_diffQuot_base_pde hF_cd hcont_fdv hτ hα1' hr3 w w_succ hw_dt hw_pde s hh_ne
        (by linarith [hrc1, hrc2, hrc3, hh₀_3, hh_le]) hχ_supp hχs_1 w_χ (fun p ↦ hwχ_eq p)
        hwχ_dt χ_hs χs_hs (fun p ↦ hχhs_eq p) (fun p ↦ hχshs_eq p) dχ_hs hdχ_hs ddχ_hs hddχ_hs
        A_hs B₀ B₁ B₂ hA_eq hB₀_eq hB₁_eq hB₂_eq
    have hrhs_bd : ‖rhs_h‖ ≤ M_u / C_par - C_init - 1 / C_par := by
      have h1 : ‖χ_hs * (B₀ + B₁ * dw_val + ∑ i : Fin n, B₂ i * dw_dx i)‖ ≤
          ‖χ_hs‖ * (C_v B₀_v + C_v B₁_v * C_dw + ∑ i : Fin n, C_v (B₂_v i) * C_dw) := by
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hB₀_norm
          ((norm_mul_le _ _).trans (mul_le_mul hB₁_norm hdw_val_bd (norm_nonneg _)
            (hCv_nn B₁_v))))) ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          (norm_mul_le _ _).trans (mul_le_mul (hB₂_norm i) (hdw_dx_bd i) (norm_nonneg _)
            (hCv_nn (B₂_v i))))
      have h2 : ‖∑ i : Fin n, ∑ j : Fin n, a_h i j * commTerm i j‖ ≤
          ∑ i : Fin n, ∑ j : Fin n,
            (‖χs_hs‖ * C_v (v_R i j) + (1 + ‖χs_hs‖) * lam₁) *
              (‖dχ_hs i‖ * C_dw + ‖dχ_hs j‖ * C_dw + ‖ddχ_hs i j‖ * C_dw) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul_le _ _).trans ?_))
        have hcomm_ij : ‖commTerm i j‖ ≤
            ‖dχ_hs i‖ * C_dw + ‖dχ_hs j‖ * C_dw + ‖ddχ_hs i j‖ * C_dw :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hdw_dx_bd j) (norm_nonneg _)))
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hdw_dx_bd i) (norm_nonneg _)))))
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hdw_val_bd (norm_nonneg _))))
        exact mul_le_mul (ha_ij_bd i j) hcomm_ij (norm_nonneg _)
          (add_nonneg (mul_nonneg (norm_nonneg _) (hCv_nn _))
            (mul_nonneg (by positivity) hlam₁.le))
      refine ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq ?_
      dsimp only [M_u]; rw [add_div, mul_div_cancel_left₀ _ hCpar_pos.ne']; ring
    have ha_low : ∀ p (ξ : EuclideanSpace ℝ (Fin n)),
        (lam₁ / 2) * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a_h i j p).toQuadraticForm' ξ :=
      fun p ξ ↦ (ha_par p ξ).1
    have hpar_est := (hCpar hτ le_rfl a_h 0 0 ha_low (fun p ξ ↦ (ha_par p ξ).2) ha_norm
      (fun _ ↦ by rw [Pi.zero_apply, norm_zero]; exact hMa_nn)
      (by rw [norm_zero]; exact hMa_nn)).1 rhs_h (spatialTraceL ⟨0, left_mem_Icc.mpr hτ.le⟩ u_h)
    have hsymm := (euclideanCauchyDataCLE_symm_eq_iff hτ hα hα1 a_h 0 0 hlam_half ha_low
      rhs_h (spatialTraceL ⟨0, left_mem_Icc.mpr hτ.le⟩ u_h) u_h).mpr ⟨hPu_eq, rfl⟩
    have hu_norm :
        ‖u_h‖ ≤ C_par * (‖rhs_h‖ + ‖spatialTraceL ⟨0, left_mem_Icc.mpr hτ.le⟩ u_h‖) :=
      (congrArg norm hsymm.symm).trans_le hpar_est
    have h_fin : ‖u_h‖ ≤ M_u :=
      (hu_norm.trans ((mul_le_mul_of_nonneg_left (add_le_add hrhs_bd
        (hCinit hh_ne (hh_le.trans hh₀_1))) hCpar_pos.le).trans_eq (by
          field_simp [hCpar_pos.ne']; ring))).trans (sub_le_self M_u zero_le_one)
    dsimp only [u_h, dw] at h_fin; exact h_fin
  let h_seq : ℕ → ℝ := fun m ↦ h₀ / (m + 1)
  have hh_pos : ∀ m, 0 < h_seq m := fun m ↦ by positivity
  let W_seq : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
    fun m ↦ ContinuousLinearMap.compParabolicC2Holder₂ (ContinuousLinearMap.mul ℝ ℝ) hα1' w_χ
      (diffQuot hτ s (h_seq m) w)
  have hW_bd : ∀ m, ‖W_seq m‖ ≤ M_u := fun m ↦ by
    dsimp only [W_seq]
    exact hu_bd (by rw [abs_of_pos (hh_pos m)]; exact hh_pos m)
      (by
        rw [abs_of_pos (hh_pos m)]
        exact div_le_self hh₀_pos.le (by exact_mod_cast Nat.succ_pos m))
  have hW_supp : ∀ m, ∀ x ∉ closedBall x₀ r_out, ∀ t : Icc (0 : ℝ) τ,
      W_seq m (slabMk x t) = 0 := fun m x hx t ↦ by
    dsimp only [W_seq]
    rw [ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.mul_apply', hwχ_eq,
      space_slabMk, image_eq_zero_of_notMem_tsupport (fun hmem ↦ hx (hχ_supp hmem)), zero_mul]
  let g_lim : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x tr ↦
    if ht : tr ∈ Icc (0 : ℝ) τ then
      χ x * spatialFDerivL w (slabMk x ⟨tr, ht⟩) (EuclideanSpace.single s 1)
    else 0
  have hW_lim : ∀ x ∈ closedBall x₀ r_out, ∀ t : Icc (0 : ℝ) τ,
      Tendsto (fun m ↦ W_seq m (slabMk x t)) atTop (𝓝 (g_lim x t)) := fun x _ t ↦ by
    dsimp only [g_lim]; simp only [t.property, ↓reduceDIte]
    have hdiff : Tendsto (fun m ↦ diffQuot hτ s (h_seq m) w (slabMk x t)) atTop
        (𝓝 (spatialFDerivL w (slabMk x t) (EuclideanSpace.single s 1))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h_at : Tendsto
          (fun m : ℕ ↦ ‖(spatialSecondFDerivL w).toBoundedContinuousFunction‖ * h_seq m)
          atTop (𝓝 0) := by
        have h1 : Tendsto h_seq atTop (𝓝 0) := tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.mul h1
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_at ε hε
      refine ⟨N, fun m hm ↦ ?_⟩
      have hm_lt := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm_lt
      rw [Real.dist_eq]
      exact ((norm_diffQuot_sub_le s (hh_pos m).ne' w (slabMk x t)).trans_eq
        (by rw [abs_of_pos (hh_pos m)])).trans_lt hm_lt
    simpa only [W_seq, ContinuousLinearMap.compParabolicC2Holder₂_apply,
      ContinuousLinearMap.mul_apply', hwχ_eq, space_slabMk] using tendsto_const_nhds.mul hdiff
  obtain ⟨w_new, hw_new⟩ := exists_parabolicC2_limit_of_uniform_compactSupport hτ hMu_nn
    W_seq hW_bd hW_supp hW_lim
  exact ⟨w_new, fun x hx t ↦ by
    have h1 := hw_new x (closedBall_subset_closedBall hr2.le hx) t
    dsimp only [g_lim] at h1; simp only [t.property, ↓reduceDIte] at h1
    rw [h1, hχ_1 x hx, one_mul]⟩
end InteriorBase
end PaperLib.Analysis.PDE
