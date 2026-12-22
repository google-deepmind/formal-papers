/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Hyperplane `C²` Extension and Master Tangential Kernel

This module provides foundational ingredients for boundary Schauder theory on half-spaces:

1. **Hyperplane `C¹`/`C²` extension** (`hasFDerivAt_of_continuousOn_of_ker_compl`,
   `contDiffOn_one_of_ker_compl`, `contDiffOn_two_of_ker_compl`): a continuous function on an open
   set `U` whose Fréchet derivative exists outside a hyperplane `{ℓ x = 0}` and extends
   continuously across the hyperplane is differentiable everywhere on `U`.
2. **Isometric splitting of `ℝ^{m+1}`** (`splitFirstEquiv`, `normalProjL`, `tangentialProjL`,
   `normalHessianForm`): canonical splitting of the normal and tangential coordinates on
   `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))`.
3. **Master tangential kernel Hölder lemma** (`tangentialKernelIntegral`,
   `holderWith_tangentialKernelIntegral`): if `K : ℝᵐ → F` is `C¹` with
   `tsupport K ⊆ closedBall 0 1` and `g : ℝᵐ → ℝ` is globally `α`-Hölder (`0 < α ≤ 1`), then
   `Ψ(t, y') = ∫ z, (g(y' + t • z) - g(y')) • K(z)` is globally `α`-Hölder on
   `WithLp 2 (ℝ × ℝᵐ)` with constant `C(m, ‖K‖, ‖DK‖) · [g]_α`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal ContDiff

namespace TauCeti.PDE

/-- Build `HolderWith C r f` from the standard real-valued distance inequality. -/
theorem MongeAmpere.holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {C r : ℝ≥0} {f : X → Y}
    (h : ∀ x y, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) : HolderWith C r f := fun x y ↦ by
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x y)

open MongeAmpere (holderWith_of_dist_le)

/-! ## Hyperplane `C¹` and `C²` Extension -/

section HyperplaneExtension

variable {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `f` and `f'` are continuous on an open set `U` and `HasFDerivAt f (f' x) x` holds away from
the hyperplane `{ℓ x = 0}` (where `ℓ e = 1`), then `HasFDerivAt f (f' x) x` holds at every point
of `U`. -/
theorem hasFDerivAt_of_continuousOn_of_ker_compl {U : Set H} (hU : IsOpen U)
    {ℓ : H →L[ℝ] ℝ} {e : H} (he : ℓ e = 1)
    {f : H → F} {f' : H → H →L[ℝ] F}
    (hf_cont : ContinuousOn f U) (hf'_cont : ContinuousOn f' U)
    (hdiff : ∀ x ∈ U, ℓ x ≠ 0 → HasFDerivAt f (f' x) x)
    {x : H} (hx : x ∈ U) : HasFDerivAt f (f' x) x := by
  by_cases hℓx : ℓ x ≠ 0
  · exact hdiff x hx hℓx
  push Not at hℓx
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hf'_at : ContinuousAt f' x := hf'_cont.continuousAt (hU.mem_nhds hx)
  obtain ⟨r₁, hr₁, hU₁⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨r₂, hr₂, hf'₂⟩ := Metric.continuousAt_iff.1 hf'_at ε hε
  set r : ℝ := min r₁ r₂ / 2
  have hr : 0 < r := half_pos (lt_min hr₁ hr₂)
  have h2r_U : ball x (2 * r) ⊆ U := by
    refine (ball_subset_ball ?_).trans hU₁
    calc 2 * r = min r₁ r₂ := by ring
      _ ≤ r₁ := min_le_left _ _
  have h2r_f' : ∀ y ∈ ball x (2 * r), ‖f' y - f' x‖ ≤ ε := fun y hy ↦ by
    have hlt : dist y x < r₂ := (mem_ball.1 hy).trans_le (by
      calc 2 * r = min r₁ r₂ := by ring
        _ ≤ r₂ := min_le_right _ _)
    rw [← dist_eq_norm]
    exact (hf'₂ hlt).le
  refine Metric.eventually_nhds_iff.2 ⟨r, hr, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hxh_U : x + h ∈ U := h2r_U (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith)
  have hseg_bound : ∀ s : ℝ, |s| * ‖e‖ < r →
      (∀ t ∈ Icc (0 : ℝ) 1, ℓ (x + s • e + t • h) ≠ 0) →
      ‖f (x + s • e + h) - f (x + s • e) - f' x h‖ ≤ ε * ‖h‖ := by
    intro s hs hne
    let γ : ℝ → H := fun t ↦ x + s • e + t • h
    let g : ℝ → F := fun t ↦ f (γ t) - t • f' x h
    have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball x (2 * r) := fun t ht ↦ by
      rw [mem_ball, dist_eq_norm]
      have heq : γ t - x = s • e + t • h := by simp [γ, add_assoc]
      rw [heq]
      calc ‖s • e + t • h‖ ≤ ‖s • e‖ + ‖t • h‖ := norm_add_le _ _
        _ = |s| * ‖e‖ + |t| * ‖h‖ := by simp [norm_smul]
        _ ≤ |s| * ‖e‖ + 1 * ‖h‖ := by
          gcongr
          rw [abs_of_nonneg ht.1]
          exact ht.2
        _ < r + r := by linarith
        _ = 2 * r := by ring
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt g ((f' (γ t) - f' x) h) (Icc 0 1) t := fun t ht ↦ by
      have hγ_d : HasDerivAt γ h t := by
        simpa [γ] using ((hasDerivAt_id t).smul_const h).const_add (x + s • e)
      have hf_d : HasFDerivAt f (f' (γ t)) (γ t) :=
        hdiff (γ t) (h2r_U (hγ_ball t ht)) (hne t ht)
      have h1 : HasDerivAt (fun τ ↦ f (γ τ)) (f' (γ t) h) t := hf_d.comp_hasDerivAt t hγ_d
      have h2 : HasDerivAt (fun τ ↦ τ • f' x h) (f' x h) t := by
        simpa using (hasDerivAt_id t).smul_const (f' x h)
      exact (h1.sub h2).hasDerivWithinAt
    have hg_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖(f' (γ t) - f' x) h‖ ≤ ε * ‖h‖ := fun t ht ↦
      ((f' (γ t) - f' x).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right (h2r_f' (γ t) (hγ_ball t ht)) (norm_nonneg h))
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hg_deriv hg_norm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    have hdiff_eq : g 1 - g 0 = f (x + s • e + h) - f (x + s • e) - f' x h := by
      simp [g, γ]
      abel
    rw [hdiff_eq] at hmv
    simpa using hmv
  have hcont_at : ContinuousAt (fun s : ℝ ↦ ‖f (x + s • e + h) - f (x + s • e) - f' x h‖) 0 := by
    have h1 : ContinuousAt (fun s : ℝ ↦ f (x + s • e + h)) 0 := by
      refine (hf_cont.continuousAt (hU.mem_nhds hxh_U)).comp_of_eq ?_ (by simp)
      fun_prop
    have h2 : ContinuousAt (fun s : ℝ ↦ f (x + s • e)) 0 := by
      refine (hf_cont.continuousAt (hU.mem_nhds hx)).comp_of_eq ?_ (by simp)
      fun_prop
    exact ((h1.sub h2).sub continuousAt_const).norm
  have hlim_pos : Tendsto (fun s : ℝ ↦ ‖f (x + s • e + h) - f (x + s • e) - f' x h‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖f (x + h) - f x - f' x h‖) := by
    simpa using hcont_at.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_neg : Tendsto (fun s : ℝ ↦ ‖f (x + s • e + h) - f (x + s • e) - f' x h‖)
      (𝓝[<] (0 : ℝ)) (𝓝 ‖f (x + h) - f x - f' x h‖) := by
    simpa using hcont_at.tendsto.mono_left nhdsWithin_le_nhds
  set δ : ℝ := r / (‖e‖ + 1)
  have hδ : 0 < δ := div_pos hr (by positivity)
  by_cases hℓh : 0 ≤ ℓ h
  · refine le_of_tendsto hlim_pos ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
    refine hseg_bound s ?_ (fun t ht ↦ ?_)
    · rw [abs_of_pos hs.1]
      calc s * ‖e‖ ≤ δ * ‖e‖ := mul_le_mul_of_nonneg_right hs.2.le (norm_nonneg e)
        _ < δ * (‖e‖ + 1) := by linarith
        _ = r := div_mul_cancel₀ r (by positivity)
    · have hval : ℓ (x + s • e + t • h) = s + t * ℓ h := by
        simp [map_add, map_smul, hℓx, he, smul_eq_mul]
      rw [hval]
      have : 0 ≤ t * ℓ h := mul_nonneg ht.1 hℓh
      linarith [hs.1]
  · push Not at hℓh
    refine le_of_tendsto hlim_neg ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hδ)] with s hs
    refine hseg_bound s ?_ (fun t ht ↦ ?_)
    · rw [abs_of_neg hs.2]
      calc -s * ‖e‖ ≤ δ * ‖e‖ := mul_le_mul_of_nonneg_right (by linarith [hs.1]) (norm_nonneg e)
        _ < δ * (‖e‖ + 1) := by linarith
        _ = r := div_mul_cancel₀ r (by positivity)
    · have hval : ℓ (x + s • e + t • h) = s + t * ℓ h := by
        simp [map_add, map_smul, hℓx, he, smul_eq_mul]
      rw [hval]
      have : t * ℓ h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 hℓh.le
      linarith [hs.2]

/-- `C¹` extension across a hyperplane `{ℓ x = 0}`: if `f` and `f'` are continuous on an open
set `U` and `HasFDerivAt f (f' x) x` holds for `x ∈ U` with `ℓ x ≠ 0`, then `f` is `C¹` on `U`
with `fderiv ℝ f = f'` on `U`. -/
theorem contDiffOn_one_of_ker_compl {U : Set H} (hU : IsOpen U)
    {ℓ : H →L[ℝ] ℝ} {e : H} (he : ℓ e = 1)
    {f : H → F} {f' : H → H →L[ℝ] F}
    (hf_cont : ContinuousOn f U) (hf'_cont : ContinuousOn f' U)
    (hdiff : ∀ x ∈ U, ℓ x ≠ 0 → HasFDerivAt f (f' x) x) :
    ContDiffOn ℝ 1 f U ∧ ∀ x ∈ U, fderiv ℝ f x = f' x := by
  have hall : ∀ x ∈ U, HasFDerivAt f (f' x) x := fun x hx ↦
    hasFDerivAt_of_continuousOn_of_ker_compl hU he hf_cont hf'_cont hdiff hx
  have hfderiv : ∀ x ∈ U, fderiv ℝ f x = f' x := fun x hx ↦ (hall x hx).fderiv
  refine ⟨?_, hfderiv⟩
  have hone : (1 : WithTop ℕ∞) = (0 : ℕ) + 1 := rfl
  rw [hone, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx ↦ (hall x hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [Nat.cast_zero, contDiffOn_zero]
  exact hf'_cont.congr hfderiv

/-- `C²` extension across a hyperplane `{ℓ x = 0}`: if `f`, `f'`, and `f''` are continuous on an
open set `U`, and both `HasFDerivAt f (f' x) x` and `HasFDerivAt f' (f'' x) x` hold away from
`{ℓ x = 0}`, then `f` is `C²` on `U` with `fderiv ℝ f = f'` and `fderiv ℝ (fderiv ℝ f) = f''` on
`U`. -/
theorem contDiffOn_two_of_ker_compl {U : Set H} (hU : IsOpen U)
    {ℓ : H →L[ℝ] ℝ} {e : H} (he : ℓ e = 1)
    {f : H → F} {f' : H → H →L[ℝ] F} {f'' : H → H →L[ℝ] H →L[ℝ] F}
    (hf_cont : ContinuousOn f U) (hf'_cont : ContinuousOn f' U)
    (hf''_cont : ContinuousOn f'' U)
    (hdiff1 : ∀ x ∈ U, ℓ x ≠ 0 → HasFDerivAt f (f' x) x)
    (hdiff2 : ∀ x ∈ U, ℓ x ≠ 0 → HasFDerivAt f' (f'' x) x) :
    ContDiffOn ℝ 2 f U ∧ (∀ x ∈ U, fderiv ℝ f x = f' x) ∧
      (∀ x ∈ U, fderiv ℝ (fderiv ℝ f) x = f'' x) := by
  have ⟨hcd1, hfd1⟩ := contDiffOn_one_of_ker_compl hU he hf_cont hf'_cont hdiff1
  have ⟨hcd2, hfd2⟩ := contDiffOn_one_of_ker_compl hU he hf'_cont hf''_cont hdiff2
  have hfd2_f : ∀ x ∈ U, fderiv ℝ (fderiv ℝ f) x = f'' x := fun x hx ↦ by
    have hev : fderiv ℝ f =ᶠ[𝓝 x] f' :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨U, hU.mem_nhds hx, hfd1⟩
    rw [hev.fderiv_eq, hfd2 x hx]
  refine ⟨?_, hfd1, hfd2_f⟩
  have htwo : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := rfl
  rw [htwo, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx ↦ (hasFDerivAt_of_continuousOn_of_ker_compl hU he hf_cont hf'_cont hdiff1
    hx).differentiableAt.differentiableWithinAt, by simp, hcd2.congr hfd1⟩

end HyperplaneExtension

/-! ## Isometric Splitting of `ℝ^{m+1}` and Coordinate Projections -/

section SplitFirst

/-- Canonical linear isometry equivalence between `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))` and
`EuclideanSpace ℝ (Fin (m + 1))` splitting off the `0`-th coordinate. -/
def splitFirstEquiv (m : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun p := WithLp.toLp 2 (Fin.cons (WithLp.ofLp p).1 (WithLp.ofLp (WithLp.ofLp p).2))
  invFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 (fun i ↦ x i.succ))
  map_add' p q := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  map_smul' c p := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  left_inv p := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (by simp) (by ext i; simp)
  right_inv x := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  norm_map' p := by
    let f : Fin (m + 1) → ℝ :=
      Fin.cons (WithLp.ofLp p).1 (WithLp.ofLp (WithLp.ofLp p).2)
    change ‖WithLp.toLp 2 f‖ = ‖p‖
    rw [EuclideanSpace.norm_eq, WithLp.prod_norm_eq_of_L2, EuclideanSpace.norm_eq]
    congr 1
    rw [Fin.sum_univ_succ]
    simp only [f, Fin.cons_zero, Fin.cons_succ]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs]

@[simp]
theorem splitFirstEquiv_apply_zero (m : ℕ) (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :
    splitFirstEquiv m p 0 = (WithLp.ofLp p).1 := by
  simp [splitFirstEquiv]

@[simp]
theorem splitFirstEquiv_apply_succ (m : ℕ) (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
    (i : Fin m) :
    splitFirstEquiv m p i.succ = (WithLp.ofLp p).2 i := by
  simp [splitFirstEquiv]

theorem splitFirstEquiv_symm_fst (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (WithLp.ofLp ((splitFirstEquiv m).symm x)).1 = x 0 := rfl

theorem splitFirstEquiv_symm_snd (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    (WithLp.ofLp ((splitFirstEquiv m).symm x)).2 i = x i.succ := rfl

/-- Continuous linear projection onto the normal (`ℝ`) coordinate of `WithLp 2 (ℝ × E)`. -/
def normalProjL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    WithLp 2 (ℝ × E) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ (WithLp.ofLp p).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun p ↦ by
      rw [one_mul]
      exact WithLp.norm_fst_le (x := p))

/-- Continuous linear projection onto the tangential (`E`) coordinate of `WithLp 2 (ℝ × E)`. -/
def tangentialProjL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    WithLp 2 (ℝ × E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ (WithLp.ofLp p).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun p ↦ by
      rw [one_mul]
      exact WithLp.norm_snd_le (x := p))

@[simp]
theorem normalProjL_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : WithLp 2 (ℝ × E)) : normalProjL E p = (WithLp.ofLp p).1 := rfl

@[simp]
theorem tangentialProjL_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : WithLp 2 (ℝ × E)) : tangentialProjL E p = (WithLp.ofLp p).2 := rfl

theorem norm_normalProjL_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖normalProjL E‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_tangentialProjL_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖tangentialProjL E‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Rank-1 bilinear form `((s₂, v₂), (s₁, v₁)) ↦ s₁ * s₂` representing `∂₀₀` on
`WithLp 2 (ℝ × E)`. -/
def normalHessianForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) →L[ℝ] ℝ :=
  (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (WithLp 2 (ℝ × E)) (WithLp 2 (ℝ × E) →L[ℝ] ℝ)
    (normalProjL E)) (normalProjL E)

theorem normalHessianForm_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    normalHessianForm E =
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (WithLp 2 (ℝ × E)) (WithLp 2 (ℝ × E) →L[ℝ] ℝ)
        (normalProjL E)) (normalProjL E) := rfl

@[simp]
theorem normalHessianForm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : WithLp 2 (ℝ × E)) :
    normalHessianForm E p q = (WithLp.ofLp p).1 * (WithLp.ofLp q).1 := by
  simp [normalHessianForm]

theorem norm_normalHessianForm_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖normalHessianForm E‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) fun q ↦ ?_
  rw [normalHessianForm_apply, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (WithLp.norm_fst_le (x := p)) (WithLp.norm_fst_le (x := q))
    (abs_nonneg _) (norm_nonneg p)

end SplitFirst

/-! ## Master Kernel Hölder Lemma -/

section MasterKernel

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

local notation "TangE" => EuclideanSpace ℝ (Fin m)
local notation "FullE" => WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))

/-- Derivative of `s ↦ |s|⁻¹ ^ k` for `t ≠ 0`. -/
theorem hasDerivAt_inv_abs_pow {t : ℝ} (ht : t ≠ 0) (k : ℕ) :
    HasDerivAt (fun s : ℝ ↦ |s|⁻¹ ^ k) (-(k : ℝ) * |t|⁻¹ ^ k * t⁻¹) t := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hev : (fun s : ℝ ↦ |s|⁻¹ ^ k) =ᶠ[𝓝 t] fun s ↦ ((-s)⁻¹) ^ k := by
      filter_upwards [gt_mem_nhds hneg] with s hs
      rw [abs_of_neg hs]
    have h1 : HasDerivAt (fun s : ℝ ↦ (-s)⁻¹) (t ^ 2)⁻¹ t := by
      have hneg_d : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
      have hinv := hneg_d.inv (neg_ne_zero.2 ht)
      convert hinv using 1
      field_simp [ht]
    have h2 : HasDerivAt (fun s : ℝ ↦ ((-s)⁻¹) ^ k) (k * ((-t)⁻¹) ^ (k - 1) * (t ^ 2)⁻¹) t :=
      h1.pow k
    refine (h2.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hneg]
    cases k with
    | zero => simp
    | succ j =>
      rw [Nat.succ_sub_one, pow_succ ((-t)⁻¹) j]
      field_simp [ht]
  · have hev : (fun s : ℝ ↦ |s|⁻¹ ^ k) =ᶠ[𝓝 t] fun s ↦ (s⁻¹) ^ k := by
      filter_upwards [lt_mem_nhds hpos] with s hs
      rw [abs_of_pos hs]
    have h1 : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht
    have h2 : HasDerivAt (fun s : ℝ ↦ (s⁻¹) ^ k) (k * (t⁻¹) ^ (k - 1) * (-(t ^ 2)⁻¹)) t :=
      h1.pow k
    refine (h2.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hpos]
    cases k with
    | zero => simp
    | succ j =>
      rw [Nat.succ_sub_one, pow_succ (t⁻¹) j]
      field_simp [ht]

/-- Change-of-variables identity `∫ ξ, |t|⁻¹ ^ m • φ (t⁻¹ • (ξ - y)) = ∫ z, φ z` for
`t ≠ 0` on `EuclideanSpace ℝ (Fin m)`. -/
theorem integral_rescale_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (φ : TangE → G) (y : TangE) {t : ℝ} (ht : t ≠ 0) :
    ∫ ξ : TangE, |t|⁻¹ ^ m • φ (t⁻¹ • (ξ - y)) = ∫ z : TangE, φ z := by
  have h1 : ∫ ξ : TangE, φ (t⁻¹ • (ξ - y)) = ∫ ξ : TangE, φ (t⁻¹ • ξ) := by
    have h := integral_add_right_eq_self (μ := volume) (fun ξ : TangE ↦ φ (t⁻¹ • ξ)) (-y)
    simpa [sub_eq_add_neg] using h
  rw [integral_smul, h1, Measure.integral_comp_smul (volume : Measure TangE) φ t⁻¹]
  have hrank : Module.finrank ℝ TangE = m := finrank_euclideanSpace_fin
  rw [hrank, smul_smul, inv_pow, inv_pow, inv_inv, abs_pow]
  have hpos : |t| ^ m ≠ 0 := pow_ne_zero m (abs_ne_zero.2 ht)
  rw [inv_mul_cancel₀ hpos, one_smul]

/-- Same change of variables keeping an extra factor `g ξ`:
`∫ ξ, |t|⁻¹ ^ m • H ξ (t⁻¹ • (ξ - y)) = ∫ z, H (y + t • z) z`. -/
theorem integral_rescale_pair_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (H : TangE → TangE → G) (y : TangE) {t : ℝ} (ht : t ≠ 0) :
    ∫ ξ : TangE, |t|⁻¹ ^ m • H ξ (t⁻¹ • (ξ - y)) =
      ∫ z : TangE, H (y + t • z) z := by
  have h1 : ∫ ξ : TangE, H ξ (t⁻¹ • (ξ - y)) =
      ∫ w : TangE, H (y + w) (t⁻¹ • w) := by
    have h := integral_add_right_eq_self (μ := volume)
      (fun w : TangE ↦ H w (t⁻¹ • (w - y))) y
    have heq : (fun w : TangE ↦ H (w + y) (t⁻¹ • (w + y - y))) =
        fun w : TangE ↦ H (y + w) (t⁻¹ • w) := by
      ext w
      rw [add_comm w y, add_sub_cancel_left]
    rw [heq] at h
    exact h.symm
  rw [integral_smul, h1]
  have h2 := Measure.integral_comp_smul (volume : Measure TangE)
    (fun w : TangE ↦ H (y + w) (t⁻¹ • w)) t
  have hrank : Module.finrank ℝ TangE = m := finrank_euclideanSpace_fin
  rw [hrank] at h2
  have hsimpl : (fun z : TangE ↦ H (y + t • z) (t⁻¹ • t • z)) =
      fun z ↦ H (y + t • z) z := by
    ext z
    rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
  rw [hsimpl] at h2
  rw [h2, abs_inv, abs_pow, inv_pow]

/-- Tangential difference kernel integral
`Ψ(t, y') = ∫ z, (g(y' + t • z) - g(y')) • K(z)`. -/
def tangentialKernelIntegral (K : TangE → F) (g : TangE → ℝ) (p : FullE) : F :=
  ∫ z : TangE,
    (g ((WithLp.ofLp p).2 + (WithLp.ofLp p).1 • z) - g (WithLp.ofLp p).2) • K z

omit [CompleteSpace F] in
theorem tangentialKernelIntegral_def (K : TangE → F) (g : TangE → ℝ) (p : FullE) :
    tangentialKernelIntegral K g p =
      ∫ z : TangE,
        (g ((WithLp.ofLp p).2 + (WithLp.ofLp p).1 • z) - g (WithLp.ofLp p).2) • K z := rfl

omit [CompleteSpace F] in
@[simp]
theorem tangentialKernelIntegral_zero (K : TangE → F) (g : TangE → ℝ) (y : TangE) :
    tangentialKernelIntegral K g (WithLp.toLp 2 (0, y)) = 0 := by
  simp [tangentialKernelIntegral]

omit [CompleteSpace F] in
/-- Pointwise bound on `tangentialKernelIntegral` in terms of `|t|^α`. -/
theorem norm_tangentialKernelIntegral_le {K : TangE → F} {g : TangE → ℝ}
    {C0 : ℝ} {Kg α : ℝ≥0} (hC0 : 0 ≤ C0)
    (hK_supp : tsupport K ⊆ closedBall (0 : TangE) 1)
    (hK_bdd : ∀ z, ‖K z‖ ≤ C0)
    (hg : HolderWith Kg α g) (p : FullE) :
    ‖tangentialKernelIntegral K g p‖ ≤
      volume.real (closedBall (0 : TangE) 1) * C0 * Kg * |(WithLp.ofLp p).1| ^ (α : ℝ) := by
  set t := (WithLp.ofLp p).1
  set y := (WithLp.ofLp p).2
  have hbound : ∀ z : TangE,
      ‖(g (y + t • z) - g y) • K z‖ ≤
        (closedBall (0 : TangE) 1).indicator
          (fun _ ↦ (Kg : ℝ) * |t| ^ (α : ℝ) * C0) z := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : TangE) 1
    · rw [indicator_of_mem hz, norm_smul, Real.norm_eq_abs]
      have hdist : dist (y + t • z) y ≤ |t| := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have hz1 : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
        nlinarith [abs_nonneg t]
      have hg_le : |g (y + t • z) - g y| ≤ (Kg : ℝ) * |t| ^ (α : ℝ) := by
        calc |g (y + t • z) - g y| = dist (g (y + t • z)) (g y) := (Real.dist_eq _ _).symm
          _ ≤ (Kg : ℝ) * dist (y + t • z) y ^ (α : ℝ) := hg.dist_le _ _
          _ ≤ (Kg : ℝ) * |t| ^ (α : ℝ) := by
            gcongr
      exact mul_le_mul hg_le (hK_bdd z) (norm_nonneg _) (by positivity)
    · rw [indicator_of_notMem hz]
      have hKz : K z = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hK_supp h))
      simp [hKz]
  have hint_ind : Integrable ((closedBall (0 : TangE) 1).indicator
      (fun _ : TangE ↦ (Kg : ℝ) * |t| ^ (α : ℝ) * C0)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  calc ‖tangentialKernelIntegral K g p‖
      ≤ ∫ z : TangE, ‖(g (y + t • z) - g y) • K z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : TangE, (closedBall (0 : TangE) 1).indicator
          (fun _ ↦ (Kg : ℝ) * |t| ^ (α : ℝ) * C0) z := by
        by_cases hint : Integrable (fun z : TangE ↦ ‖(g (y + t • z) - g y) • K z‖) volume
        · exact integral_mono hint hint_ind hbound
        · rw [integral_undef hint]
          exact integral_nonneg fun z ↦ by
            by_cases hz : z ∈ closedBall (0 : TangE) 1
            · rw [indicator_of_mem hz]; positivity
            · simp [indicator_of_notMem hz]
    _ = volume.real (closedBall (0 : TangE) 1) * ((Kg : ℝ) * |t| ^ (α : ℝ) * C0) := by
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
    _ = volume.real (closedBall (0 : TangE) 1) * C0 * Kg * |t| ^ (α : ℝ) := by ring

omit [CompleteSpace F] in
/-- Derivative bound for the rescaled kernel `κ(t, y, ξ) = |t|⁻¹ ^ m • K (t⁻¹ • (ξ - y))` along
a straight segment `(t(s), y(s))` staying away from `{t = 0}`. -/
private theorem norm_rescale_kernel_sub_le {K : TangE → F} {C0 C1 : ℝ}
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hK_cd : ContDiff ℝ 1 K)
    (hK_supp : tsupport K ⊆ closedBall (0 : TangE) 1)
    (hK_bdd : ∀ z, ‖K z‖ ≤ C0)
    (hK_deriv : ∀ z, ‖fderiv ℝ K z‖ ≤ C1)
    {t₁ t₂ : ℝ} {y₁ y₂ ξ : TangE} {d : ℝ}
    (hd : 0 < d) (ht_le : |t₁ - t₂| ≤ d) (hy_le : ‖y₁ - y₂‖ ≤ d)
    (ht2_big : 2 * d < |t₂|) :
    ‖|t₁|⁻¹ ^ m • K (t₁⁻¹ • (ξ - y₁)) - |t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂))‖ ≤
      2 ^ (m + 1) * |t₂|⁻¹ ^ (m + 1) * d * (m * C0 + 2 * C1) := by
  let t : ℝ → ℝ := fun s ↦ t₁ + s * (t₂ - t₁)
  let y : ℝ → TangE := fun s ↦ y₁ + s • (y₂ - y₁)
  let z : ℝ → TangE := fun s ↦ (t s)⁻¹ • (ξ - y s)
  let φ : ℝ → F := fun s ↦ |t s|⁻¹ ^ m • K (z s)
  have ht_pos_lower : ∀ s ∈ Icc (0 : ℝ) 1, |t₂| / 2 < |t s| := fun s hs ↦ by
    have hdiff : t s - t₂ = -(1 - s) * (t₂ - t₁) := by simp [t]; ring
    have hsub : |t s - t₂| ≤ d := by
      rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (by linarith [hs.2]), abs_sub_comm]
      have : (1 - s) * |t₁ - t₂| ≤ 1 * d :=
        mul_le_mul (by linarith [hs.1]) ht_le (abs_nonneg _) zero_le_one
      linarith
    have htri := abs_sub_abs_le_abs_sub t₂ (t s)
    rw [abs_sub_comm] at htri
    linarith
  have ht_ne : ∀ s ∈ Icc (0 : ℝ) 1, t s ≠ 0 := fun s hs ↦ by
    have hlt := ht_pos_lower s hs
    have hpos : 0 < |t s| := by linarith [abs_nonneg t₂]
    exact abs_pos.1 hpos
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt φ
        (|t s|⁻¹ ^ m •
          ((-(m : ℝ) * (t₂ - t₁) * (t s)⁻¹) • K (z s) +
            fderiv ℝ K (z s) ((-(t₂ - t₁) * (t s)⁻¹) • z s - (t s)⁻¹ • (y₂ - y₁))))
        (Icc 0 1) s := fun s hs ↦ by
    have hts : t s ≠ 0 := ht_ne s hs
    have ht_d : HasDerivAt t (t₂ - t₁) s := by
      simpa [t] using ((hasDerivAt_id s).mul_const (t₂ - t₁)).const_add t₁
    have hy_d : HasDerivAt y (y₂ - y₁) s := by
      simpa [y] using ((hasDerivAt_id s).smul_const (y₂ - y₁)).const_add y₁
    have ha_d : HasDerivAt (fun τ ↦ |t τ|⁻¹ ^ m)
        ((-(m : ℝ) * |t s|⁻¹ ^ m * (t s)⁻¹) * (t₂ - t₁)) s :=
      (hasDerivAt_inv_abs_pow hts m).comp s ht_d
    have hinv_d : HasDerivAt (fun τ ↦ (t τ)⁻¹) (-((t s) ^ 2)⁻¹ * (t₂ - t₁)) s :=
      (hasDerivAt_inv hts).comp s ht_d
    have hz_d : HasDerivAt z ((-(t₂ - t₁) * (t s)⁻¹) • z s - (t s)⁻¹ • (y₂ - y₁)) s := by
      have hsub_d : HasDerivAt (fun τ ↦ ξ - y τ) (-(y₂ - y₁)) s := hy_d.const_sub ξ
      have hsmul := hinv_d.smul hsub_d
      refine hsmul.congr_deriv ?_
      rw [add_comm]
      simp only [z, smul_neg, smul_smul, sub_eq_add_neg]
      congr 1
      congr 1
      field_simp [hts]
    have hK_d : HasDerivAt (fun τ ↦ K (z τ))
        (fderiv ℝ K (z s) ((-(t₂ - t₁) * (t s)⁻¹) • z s - (t s)⁻¹ • (y₂ - y₁))) s :=
      (hK_cd.differentiable one_ne_zero (z s)).hasFDerivAt.comp_hasDerivAt s hz_d
    refine (ha_d.smul hK_d).hasDerivWithinAt.congr_deriv ?_
    rw [smul_add, add_comm]
    congr 1
    rw [smul_smul]
    congr 1
    ring
  have hnorm_bound : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖|t s|⁻¹ ^ m •
        ((-(m : ℝ) * (t₂ - t₁) * (t s)⁻¹) • K (z s) +
          fderiv ℝ K (z s) ((-(t₂ - t₁) * (t s)⁻¹) • z s - (t s)⁻¹ • (y₂ - y₁)))‖ ≤
        2 ^ (m + 1) * |t₂|⁻¹ ^ (m + 1) * d * (m * C0 + 2 * C1) := fun s hs ↦ by
    have hts_lo : |t₂| / 2 < |t s| := ht_pos_lower s hs
    have hts_pos : 0 < |t s| := by linarith [abs_nonneg t₂]
    have ht2_pos : 0 < |t₂| := by linarith
    have hinv_le : |t s|⁻¹ ≤ 2 * |t₂|⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hts_pos]
      have h1 : |t₂|⁻¹ * (|t₂| / 2) = 1 / 2 := by field_simp [ht2_pos.ne']
      nlinarith [inv_pos.2 ht2_pos]
    by_cases hz : z s ∈ closedBall (0 : TangE) 1
    · have hz1 : ‖z s‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
      have hdt : |t₂ - t₁| ≤ d := by rwa [abs_sub_comm]
      have hdy : ‖y₂ - y₁‖ ≤ d := by rwa [norm_sub_rev]
      have hterm1 : ‖(-(m : ℝ) * (t₂ - t₁) * (t s)⁻¹) • K (z s)‖ ≤
          |t s|⁻¹ * d * (m * C0) := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, Nat.abs_cast, abs_inv]
        calc (m : ℝ) * |t₂ - t₁| * |t s|⁻¹ * ‖K (z s)‖
            ≤ (m : ℝ) * d * |t s|⁻¹ * C0 := by
              gcongr
              exact hK_bdd (z s)
          _ = |t s|⁻¹ * d * (m * C0) := by ring
      have harg : ‖(-(t₂ - t₁) * (t s)⁻¹) • z s - (t s)⁻¹ • (y₂ - y₁)‖ ≤
          2 * (|t s|⁻¹ * d) := by
        calc ‖(-(t₂ - t₁) * (t s)⁻¹) • z s - (t s)⁻¹ • (y₂ - y₁)‖
            ≤ ‖(-(t₂ - t₁) * (t s)⁻¹) • z s‖ + ‖(t s)⁻¹ • (y₂ - y₁)‖ := norm_sub_le _ _
          _ = |t₂ - t₁| * |t s|⁻¹ * ‖z s‖ + |t s|⁻¹ * ‖y₂ - y₁‖ := by
              simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_inv]
          _ ≤ d * |t s|⁻¹ * 1 + |t s|⁻¹ * d := by
              gcongr
          _ = 2 * (|t s|⁻¹ * d) := by ring
      have hterm2 : ‖fderiv ℝ K (z s) ((-(t₂ - t₁) * (t s)⁻¹) • z s - (t s)⁻¹ • (y₂ - y₁))‖ ≤
          |t s|⁻¹ * d * (2 * C1) := by
        calc _ ≤ ‖fderiv ℝ K (z s)‖ *
              ‖(-(t₂ - t₁) * (t s)⁻¹) • z s - (t s)⁻¹ • (y₂ - y₁)‖ :=
            (fderiv ℝ K (z s)).le_opNorm _
          _ ≤ C1 * (2 * (|t s|⁻¹ * d)) := by
            gcongr
            exact hK_deriv (z s)
          _ = |t s|⁻¹ * d * (2 * C1) := by ring
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc |t s|⁻¹ ^ m * ‖(-(m : ℝ) * (t₂ - t₁) * (t s)⁻¹) • K (z s) +
              fderiv ℝ K (z s) ((-(t₂ - t₁) * (t s)⁻¹) • z s - (t s)⁻¹ • (y₂ - y₁))‖
          ≤ |t s|⁻¹ ^ m * (|t s|⁻¹ * d * (m * C0) + |t s|⁻¹ * d * (2 * C1)) := by
            gcongr
            exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
        _ = |t s|⁻¹ ^ (m + 1) * d * (m * C0 + 2 * C1) := by rw [pow_succ]; ring
        _ ≤ (2 * |t₂|⁻¹) ^ (m + 1) * d * (m * C0 + 2 * C1) := by
            gcongr
        _ = 2 ^ (m + 1) * |t₂|⁻¹ ^ (m + 1) * d * (m * C0 + 2 * C1) := by rw [mul_pow]
    · have hnot : z s ∉ tsupport K := fun h ↦ hz (hK_supp h)
      have hK0 : K (z s) = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hopen : (tsupport K)ᶜ ∈ 𝓝 (z s) := (isClosed_tsupport K).isOpen_compl.mem_nhds hnot
      have hev0 : K =ᶠ[𝓝 (z s)] 0 := Filter.eventuallyEq_iff_exists_mem.2
        ⟨(tsupport K)ᶜ, hopen, fun w hw ↦ image_eq_zero_of_notMem_tsupport hw⟩
      have hDK0 : fderiv ℝ K (z s) = 0 := by
        rw [hev0.fderiv_eq]
        simp
      rw [hK0, hDK0]
      simp only [smul_zero, zero_apply, add_zero, norm_zero]
      positivity
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hnorm_bound (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hphi : φ 1 - φ 0 =
      |t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂)) - |t₁|⁻¹ ^ m • K (t₁⁻¹ • (ξ - y₁)) := by
    simp [φ, z, t, y]
  rw [hphi, norm_sub_rev] at hmv
  simpa using hmv

omit [CompleteSpace F] in
/-- **Master kernel Hölder lemma**: if `K : ℝᵐ → F` is `C¹` with `tsupport K ⊆ closedBall 0 1`,
`‖K‖ ≤ C0`, `‖DK‖ ≤ C1`, and `g : ℝᵐ → ℝ` is globally `α`-Hölder (`0 < α ≤ 1`), then
`Ψ(t, y') = ∫ z, (g(y' + t • z) - g(y')) • K(z)` is globally `α`-Hölder on `WithLp 2 (ℝ × ℝᵐ)`
with constant `C(m, C0, C1) · Kg` (independent of `α`!). -/
theorem holderWith_tangentialKernelIntegral {K : TangE → F} {g : TangE → ℝ}
    {C0 C1 : ℝ} {Kg α : ℝ≥0} (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hK_cd : ContDiff ℝ 1 K)
    (hK_supp : tsupport K ⊆ closedBall (0 : TangE) 1)
    (hK_bdd : ∀ z, ‖K z‖ ≤ C0)
    (hK_deriv : ∀ z, ‖fderiv ℝ K z‖ ≤ C1)
    (hg : HolderWith Kg α g) :
    HolderWith
      ((volume.real (closedBall (0 : TangE) 1) *
          (4 * C0 + 2 ^ (2 * m + 2) * (m * C0 + 2 * C1))).toNNReal * Kg)
      α (tangentialKernelIntegral K g) := by
  set V1 : ℝ := volume.real (closedBall (0 : TangE) 1)
  have hV1 : 0 ≤ V1 := measureReal_nonneg
  set Ck : ℝ := V1 * (4 * C0 + 2 ^ (2 * m + 2) * (m * C0 + 2 * C1))
  have hCk : 0 ≤ Ck := by positivity
  refine holderWith_of_dist_le fun p₁ p₂ ↦ ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal Ck hCk]
  -- WLOG `|(WithLp.ofLp p₁).1| ≤ |(WithLp.ofLp p₂).1|`
  suffices hsym : ∀ a b : FullE, |(WithLp.ofLp a).1| ≤ |(WithLp.ofLp b).1| →
      dist (tangentialKernelIntegral K g a) (tangentialKernelIntegral K g b) ≤
        Ck * (Kg : ℝ) * dist a b ^ (α : ℝ) by
    rcases le_total |(WithLp.ofLp p₁).1| |(WithLp.ofLp p₂).1| with h | h
    · exact hsym p₁ p₂ h
    · rw [dist_comm, dist_comm p₁ p₂]
      exact hsym p₂ p₁ h
  intro a b hab
  rcases eq_or_ne a b with rfl | hab_ne
  · simp only [dist_self]
    positivity
  set t₁ := (WithLp.ofLp a).1
  set y₁ := (WithLp.ofLp a).2
  set t₂ := (WithLp.ofLp b).1
  set y₂ := (WithLp.ofLp b).2
  set d := dist a b
  have hd_nonneg : 0 ≤ d := dist_nonneg
  have hα_pos : (0 : ℝ) < α := hα
  have hα_le1 : (α : ℝ) ≤ 1 := hα1
  have h2α : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (α : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hα_le1
      _ = 2 := Real.rpow_one 2
  by_cases hcase : |t₂| ≤ 2 * d
  · -- Case 1: both `|t₁|, |t₂| ≤ 2 d`
    have h1 := norm_tangentialKernelIntegral_le hC0 hK_supp hK_bdd hg a
    have h2 := norm_tangentialKernelIntegral_le hC0 hK_supp hK_bdd hg b
    have hpow1 : |t₁| ^ (α : ℝ) ≤ (2 * d) ^ (α : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) (hab.trans hcase) α.coe_nonneg
    have hpow2 : |t₂| ^ (α : ℝ) ≤ (2 * d) ^ (α : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) hcase α.coe_nonneg
    have h2d : (2 * d) ^ (α : ℝ) ≤ 2 * d ^ (α : ℝ) := by
      rw [Real.mul_rpow zero_le_two hd_nonneg]
      exact mul_le_mul_of_nonneg_right h2α (Real.rpow_nonneg hd_nonneg _)
    calc dist (tangentialKernelIntegral K g a) (tangentialKernelIntegral K g b)
        ≤ ‖tangentialKernelIntegral K g a‖ + ‖tangentialKernelIntegral K g b‖ :=
          dist_le_norm_add_norm _ _
      _ ≤ V1 * C0 * Kg * |t₁| ^ (α : ℝ) + V1 * C0 * Kg * |t₂| ^ (α : ℝ) := add_le_add h1 h2
      _ ≤ V1 * C0 * Kg * (2 * d ^ (α : ℝ)) + V1 * C0 * Kg * (2 * d ^ (α : ℝ)) := by
          gcongr
          · exact hpow1.trans h2d
          · exact hpow2.trans h2d
      _ = V1 * (4 * C0) * Kg * d ^ (α : ℝ) := by ring
      _ ≤ Ck * Kg * d ^ (α : ℝ) := by
          gcongr
          simp only [Ck]
          nlinarith [hV1, mul_nonneg (show (0 : ℝ) ≤ 2 ^ (2 * m + 2) by positivity)
            (show (0 : ℝ) ≤ (m : ℝ) * C0 + 2 * C1 by positivity)]
  · -- Case 2: `2 d < |t₂|`
    push Not at hcase
    have hd_pos : 0 < d := dist_pos.2 hab_ne
    have ht_diff : |t₁ - t₂| ≤ d := by
      simpa [d, t₁, t₂, dist_eq_norm, Real.norm_eq_abs] using WithLp.norm_fst_le (x := a - b)
    have hy_diff : ‖y₁ - y₂‖ ≤ d := by
      simpa [d, y₁, y₂, dist_eq_norm] using WithLp.norm_snd_le (x := a - b)
    have ht2_pos : 0 < |t₂| := by linarith
    have ht2_ne : t₂ ≠ 0 := abs_pos.1 ht2_pos
    have ht1_pos : 0 < |t₁| := by
      have htri := abs_sub_abs_le_abs_sub t₂ t₁
      rw [abs_sub_comm] at htri
      linarith
    have ht1_ne : t₁ ≠ 0 := abs_pos.1 ht1_pos
    -- Rewrite both integrals via change of variables `ξ = y + t • z`
    have hK_cs : HasCompactSupport K :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
        (subset_tsupport K |>.trans hK_supp)
    have hK_cont : Continuous K := hK_cd.continuous
    have hg_cont : Continuous g := hg.continuous hα
    have hΨ_eq : ∀ (t : ℝ) (y : TangE), t ≠ 0 →
        tangentialKernelIntegral K g (WithLp.toLp 2 (t, y)) =
          ∫ ξ : TangE, (g ξ - g y) • (|t|⁻¹ ^ m • K (t⁻¹ • (ξ - y))) := fun t y ht ↦ by
      have h := integral_rescale_pair_eq (fun ξ z ↦ (g ξ - g y) • K z) y ht
      rw [tangentialKernelIntegral_def, ← h]
      congr 1
      ext ξ
      rw [smul_comm]
    have ha_eq : WithLp.toLp 2 (t₁, y₁) = a := WithLp.ofLp_injective 2 rfl
    have hb_eq : WithLp.toLp 2 (t₂, y₂) = b := WithLp.ofLp_injective 2 rfl
    have hΨa : tangentialKernelIntegral K g a =
        ∫ ξ : TangE, (g ξ - g y₁) • (|t₁|⁻¹ ^ m • K (t₁⁻¹ • (ξ - y₁))) := by
      rw [← ha_eq]
      exact hΨ_eq t₁ y₁ ht1_ne
    have hΨb : tangentialKernelIntegral K g b =
        ∫ ξ : TangE, (g ξ - g y₂) • (|t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂))) := by
      rw [← hb_eq]
      exact hΨ_eq t₂ y₂ ht2_ne
    -- Integrability of rescaled pieces (continuous with compact support)
    have hint_f : ∀ (t : ℝ) (y y0 : TangE), t ≠ 0 →
        Integrable (fun ξ : TangE ↦ (g ξ - g y0) • (|t|⁻¹ ^ m • K (t⁻¹ • (ξ - y)))) volume := by
      intro t y y0 ht
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · fun_prop
      · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y |t|) ?_
        intro ξ hξ
        rw [Function.mem_support] at hξ
        have hKz : K (t⁻¹ • (ξ - y)) ≠ 0 := by
          intro h0; exact hξ (by simp [h0])
        have hmem : t⁻¹ • (ξ - y) ∈ closedBall (0 : TangE) 1 :=
          hK_supp (subset_tsupport K hKz)
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv] at hmem
        rw [mem_closedBall, dist_eq_norm]
        have hpos : 0 < |t| := abs_pos.2 ht
        rwa [inv_mul_le_iff₀ hpos, mul_one] at hmem
    have hint_k2 : Integrable (fun ξ : TangE ↦
        (g y₁ - g y₂) • (|t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂)))) volume := by
      refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y₂ |t₂|) ?_
      intro ξ hξ
      rw [Function.mem_support] at hξ
      have hKz : K (t₂⁻¹ • (ξ - y₂)) ≠ 0 := by
        intro h0; exact hξ (by simp [h0])
      have hmem : t₂⁻¹ • (ξ - y₂) ∈ closedBall (0 : TangE) 1 :=
        hK_supp (subset_tsupport K hKz)
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv] at hmem
      rw [mem_closedBall, dist_eq_norm]
      rwa [inv_mul_le_iff₀ ht2_pos, mul_one] at hmem
    -- Decompose `Ψ(a) - Ψ(b) = I₁ - I₂`
    have hdecomp : tangentialKernelIntegral K g a - tangentialKernelIntegral K g b =
        (∫ ξ : TangE, (g ξ - g y₁) •
          (|t₁|⁻¹ ^ m • K (t₁⁻¹ • (ξ - y₁)) - |t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂)))) -
        (g y₁ - g y₂) • ∫ z : TangE, K z := by
      rw [hΨa, hΨb]
      have hsub1 := integral_sub (hint_f t₁ y₁ y₁ ht1_ne) (hint_f t₂ y₂ y₁ ht2_ne)
      have hsub2 := integral_sub (hint_f t₂ y₂ y₁ ht2_ne) (hint_f t₂ y₂ y₂ ht2_ne)
      have hpt1 : (fun ξ ↦ (g ξ - g y₁) • (|t₁|⁻¹ ^ m • K (t₁⁻¹ • (ξ - y₁))) -
          (g ξ - g y₁) • (|t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂)))) =
          fun ξ ↦ (g ξ - g y₁) •
            (|t₁|⁻¹ ^ m • K (t₁⁻¹ • (ξ - y₁)) - |t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂))) := by
        ext ξ; rw [← smul_sub]
      have hpt2 : (fun ξ ↦ (g ξ - g y₁) • (|t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂))) -
          (g ξ - g y₂) • (|t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂)))) =
          fun ξ ↦ -(g y₁ - g y₂) • (|t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂))) := by
        ext ξ; rw [← sub_smul]; congr 1; ring
      have hK_int : ∫ ξ : TangE, (g y₁ - g y₂) • (|t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂))) =
          (g y₁ - g y₂) • ∫ z : TangE, K z := by
        rw [integral_smul, integral_rescale_eq K y₂ ht2_ne]
      rw [hpt1] at hsub1
      rw [hpt2] at hsub2
      simp only [neg_smul, integral_neg, hK_int] at hsub2
      have hsub_eq : (∫ ξ, (g ξ - g y₁) • (|t₁|⁻¹ ^ m • K (t₁⁻¹ • (ξ - y₁)))) -
          (∫ ξ, (g ξ - g y₂) • (|t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂)))) =
          ((∫ ξ, (g ξ - g y₁) • (|t₁|⁻¹ ^ m • K (t₁⁻¹ • (ξ - y₁)))) -
            (∫ ξ, (g ξ - g y₁) • (|t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂))))) +
          ((∫ ξ, (g ξ - g y₁) • (|t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂)))) -
            (∫ ξ, (g ξ - g y₂) • (|t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂))))) := by abel
      rw [hsub_eq, ← hsub1, ← hsub2, ← sub_eq_add_neg]
    -- Bound the second term `‖(g y₁ - g y₂) • ∫ K‖`
    have hI2 : ‖(g y₁ - g y₂) • ∫ z : TangE, K z‖ ≤ V1 * C0 * Kg * d ^ (α : ℝ) := by
      have hK_norm : ‖∫ z : TangE, K z‖ ≤ V1 * C0 := by
        have hpt : ∀ z : TangE, ‖K z‖ ≤ (closedBall (0 : TangE) 1).indicator (fun _ ↦ C0) z :=
          fun z ↦ by
            by_cases hz : z ∈ closedBall (0 : TangE) 1
            · rw [indicator_of_mem hz]; exact hK_bdd z
            · rw [indicator_of_notMem hz,
                image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hK_supp h)), norm_zero]
        have hintK : Integrable (fun z ↦ ‖K z‖) volume :=
          (hK_cont.integrable_of_hasCompactSupport hK_cs).norm
        have hintI : Integrable ((closedBall (0 : TangE) 1).indicator (fun _ : TangE ↦ C0))
            volume := (integrable_indicator_iff measurableSet_closedBall).2
              (integrableOn_const (hs := measure_closedBall_lt_top.ne))
        calc ‖∫ z, K z‖ ≤ ∫ z, ‖K z‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ z, (closedBall (0 : TangE) 1).indicator (fun _ ↦ C0) z :=
              integral_mono hintK hintI hpt
          _ = V1 * C0 := by
              rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
      rw [norm_smul, Real.norm_eq_abs]
      have hg12 : |g y₁ - g y₂| ≤ (Kg : ℝ) * d ^ (α : ℝ) := by
        calc |g y₁ - g y₂| = dist (g y₁) (g y₂) := (Real.dist_eq _ _).symm
          _ ≤ (Kg : ℝ) * dist y₁ y₂ ^ (α : ℝ) := hg.dist_le y₁ y₂
          _ ≤ (Kg : ℝ) * d ^ (α : ℝ) := by
            gcongr
            rwa [dist_eq_norm]
      calc |g y₁ - g y₂| * ‖∫ z, K z‖
          ≤ ((Kg : ℝ) * d ^ (α : ℝ)) * (V1 * C0) :=
            mul_le_mul hg12 hK_norm (norm_nonneg _) (by positivity)
        _ = V1 * C0 * Kg * d ^ (α : ℝ) := by ring
    -- Bound the first term `I₁` using support in `closedBall y₁ (2 * |t₂|)` + MVT bound
    set M_kern : ℝ := 2 ^ (m + 1) * |t₂|⁻¹ ^ (m + 1) * d * (m * C0 + 2 * C1)
    have hM_kern_nonneg : 0 ≤ M_kern := by positivity
    have hI1 : ‖∫ ξ : TangE, (g ξ - g y₁) •
          (|t₁|⁻¹ ^ m • K (t₁⁻¹ • (ξ - y₁)) - |t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂)))‖ ≤
        V1 * (2 ^ (2 * m + 2) * (m * C0 + 2 * C1)) * Kg * d ^ (α : ℝ) := by
      set B : Set (TangE) := closedBall y₁ (2 * |t₂|)
      have hpt : ∀ ξ : TangE,
          ‖(g ξ - g y₁) •
            (|t₁|⁻¹ ^ m • K (t₁⁻¹ • (ξ - y₁)) - |t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂)))‖ ≤
          B.indicator (fun _ ↦ ((Kg : ℝ) * (2 * |t₂|) ^ (α : ℝ)) * M_kern) ξ := fun ξ ↦ by
        by_cases hξ : ξ ∈ B
        · rw [indicator_of_mem hξ, norm_smul, Real.norm_eq_abs]
          have hgξ : |g ξ - g y₁| ≤ (Kg : ℝ) * (2 * |t₂|) ^ (α : ℝ) := by
            calc |g ξ - g y₁| = dist (g ξ) (g y₁) := (Real.dist_eq _ _).symm
              _ ≤ (Kg : ℝ) * dist ξ y₁ ^ (α : ℝ) := hg.dist_le ξ y₁
              _ ≤ (Kg : ℝ) * (2 * |t₂|) ^ (α : ℝ) := by
                gcongr
                exact mem_closedBall.1 hξ
          exact mul_le_mul hgξ
            (norm_rescale_kernel_sub_le hC0 hC1 hK_cd hK_supp hK_bdd hK_deriv hd_pos ht_diff
              hy_diff hcase)
            (norm_nonneg _) (by positivity)
        · rw [indicator_of_notMem hξ]
          have hfar : 2 * |t₂| < ‖ξ - y₁‖ := by
            simpa [B, mem_closedBall, dist_eq_norm] using hξ
          have hK1 : K (t₁⁻¹ • (ξ - y₁)) = 0 := by
            refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
            have hmem := hK_supp h
            rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
              inv_mul_le_iff₀ ht1_pos, mul_one] at hmem
            linarith
          have hK2 : K (t₂⁻¹ • (ξ - y₂)) = 0 := by
            refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
            have hmem := hK_supp h
            rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
              inv_mul_le_iff₀ ht2_pos, mul_one] at hmem
            have htri : ‖ξ - y₁‖ ≤ ‖ξ - y₂‖ + ‖y₂ - y₁‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (ξ - y₂) (y₂ - y₁)
            rw [norm_sub_rev y₂ y₁] at htri
            linarith
          simp [hK1, hK2]
      have hint1 : Integrable (fun ξ : TangE ↦ ‖(g ξ - g y₁) •
            (|t₁|⁻¹ ^ m • K (t₁⁻¹ • (ξ - y₁)) - |t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂)))‖) volume :=
        (((hint_f t₁ y₁ y₁ ht1_ne).sub (hint_f t₂ y₂ y₁ ht2_ne)).congr
          (ae_of_all _ fun ξ ↦ by dsimp only [Pi.sub_apply]; rw [← smul_sub])).norm
      have hintB : Integrable (B.indicator
          (fun _ : TangE ↦ ((Kg : ℝ) * (2 * |t₂|) ^ (α : ℝ)) * M_kern)) volume :=
        (integrable_indicator_iff measurableSet_closedBall).2
          (integrableOn_const (hs := measure_closedBall_lt_top.ne))
      have hvolB : volume.real B = (2 * |t₂|) ^ m * V1 := by
        have hrank : Module.finrank ℝ (TangE) = m := finrank_euclideanSpace_fin
        simpa [B, V1, hrank] using
          Measure.addHaar_real_closedBall' (volume : Measure (TangE)) y₁
            (show 0 ≤ 2 * |t₂| by positivity)
      have hpow_cancel : |t₂| ^ m * |t₂| ^ (α : ℝ) * |t₂|⁻¹ ^ (m + 1) * d ≤ d ^ (α : ℝ) := by
        have h1 : |t₂| ^ m * |t₂|⁻¹ ^ (m + 1) = |t₂|⁻¹ := by
          rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht2_pos.ne', one_pow, one_mul]
        have h2 : |t₂| ^ (α : ℝ) * |t₂|⁻¹ = |t₂| ^ ((α : ℝ) - 1) := by
          rw [Real.rpow_sub ht2_pos, Real.rpow_one, div_eq_mul_inv]
        have h3 : |t₂| ^ ((α : ℝ) - 1) ≤ d ^ ((α : ℝ) - 1) :=
          Real.rpow_le_rpow_of_nonpos hd_pos (by linarith) (by linarith)
        have h4 : d ^ ((α : ℝ) - 1) * d = d ^ (α : ℝ) := by
          nth_rw 2 [← Real.rpow_one d]
          rw [← Real.rpow_add hd_pos]
          ring_nf
        calc |t₂| ^ m * |t₂| ^ (α : ℝ) * |t₂|⁻¹ ^ (m + 1) * d
            = (|t₂| ^ (α : ℝ) * (|t₂| ^ m * |t₂|⁻¹ ^ (m + 1))) * d := by ring
          _ = |t₂| ^ ((α : ℝ) - 1) * d := by rw [h1, h2]
          _ ≤ d ^ ((α : ℝ) - 1) * d := mul_le_mul_of_nonneg_right h3 hd_nonneg
          _ = d ^ (α : ℝ) := h4
      calc ‖∫ ξ, (g ξ - g y₁) •
              (|t₁|⁻¹ ^ m • K (t₁⁻¹ • (ξ - y₁)) - |t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂)))‖
          ≤ ∫ ξ, ‖(g ξ - g y₁) •
              (|t₁|⁻¹ ^ m • K (t₁⁻¹ • (ξ - y₁)) - |t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂)))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ξ, B.indicator (fun _ ↦ ((Kg : ℝ) * (2 * |t₂|) ^ (α : ℝ)) * M_kern) ξ :=
            integral_mono hint1 hintB hpt
        _ = volume.real B * (((Kg : ℝ) * (2 * |t₂|) ^ (α : ℝ)) * M_kern) := by
            rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
        _ = V1 * (2 ^ m * 2 ^ (m + 1) * (2 : ℝ) ^ (α : ℝ) * (m * C0 + 2 * C1)) * Kg *
              (|t₂| ^ m * |t₂| ^ (α : ℝ) * |t₂|⁻¹ ^ (m + 1) * d) := by
            rw [hvolB, mul_pow, Real.mul_rpow zero_le_two ht2_pos.le]
            simp only [M_kern]
            ring
        _ ≤ V1 * (2 ^ m * 2 ^ (m + 1) * 2 * (m * C0 + 2 * C1)) * Kg * d ^ (α : ℝ) := by
            have hfac1 : 2 ^ m * 2 ^ (m + 1) * (2 : ℝ) ^ (α : ℝ) * (m * C0 + 2 * C1) ≤
                2 ^ m * 2 ^ (m + 1) * 2 * (m * C0 + 2 * C1) := by
              gcongr
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac1 hV1) Kg.coe_nonneg)
              hpow_cancel (by positivity) (by positivity)
        _ = V1 * (2 ^ (2 * m + 2) * (m * C0 + 2 * C1)) * Kg * d ^ (α : ℝ) := by
            have h2pow : (2 : ℝ) ^ m * 2 ^ (m + 1) * 2 = 2 ^ (2 * m + 2) := by
              rw [← pow_add, ← pow_succ]
              congr 1
              omega
            rw [h2pow]
    rw [dist_eq_norm, hdecomp]
    calc ‖(∫ ξ, (g ξ - g y₁) •
            (|t₁|⁻¹ ^ m • K (t₁⁻¹ • (ξ - y₁)) - |t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂)))) -
          (g y₁ - g y₂) • ∫ z, K z‖
        ≤ ‖∫ ξ, (g ξ - g y₁) •
            (|t₁|⁻¹ ^ m • K (t₁⁻¹ • (ξ - y₁)) - |t₂|⁻¹ ^ m • K (t₂⁻¹ • (ξ - y₂)))‖ +
          ‖(g y₁ - g y₂) • ∫ z, K z‖ := norm_sub_le _ _
      _ ≤ V1 * (2 ^ (2 * m + 2) * (m * C0 + 2 * C1)) * Kg * d ^ (α : ℝ) +
          V1 * C0 * Kg * d ^ (α : ℝ) := add_le_add hI1 hI2
      _ ≤ Ck * Kg * d ^ (α : ℝ) := by
          simp only [Ck]
          have hnn : 0 ≤ V1 * C0 * Kg * d ^ (α : ℝ) := by positivity
          linarith

end MasterKernel


end TauCeti.PDE
