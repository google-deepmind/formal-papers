module

public import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure

import PaperLib.Geometry.Convex.MixedVolume.SphericalHarmonicTrace
import Mathlib.Analysis.Convex.Measure

/-!
# Smooth Mixed Bilinear Form, Hyperbolicity, and Radial Centroid Formula

This module develops the smooth spherical curvature integral representation, curvature
self-adjointness, Aleksandrov–Fenchel hyperbolicity of `ConvexBody.mixedC2BilinForm`, and the
radial inverse Gauss map change-of-variables and centroid moment identities on `C²_+` convex bodies
in `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- `ConvexBody.mixedC2BilinForm_eq_integral_of_isC2Plus`: smooth spherical integral representation
  of `ConvexBody.mixedC2BilinForm` when the `(n - 2)` parameter bodies are `C²_+` (`2 ≤ n`).
- `ConvexBody.integral_mul_mixedDiscriminant_tangentialHessian_comm_of_isC2Plus`,
  `ConvexBody.integral_mul_mixedDiscriminant_tangentialHessian_comm`: self-adjointness of
  tangential-Hessian mixed discriminants on `S^{n-1}` (`2 ≤ n`).
- `ConvexBody.isHyperbolicForm_mixedC2BilinForm`,
  `ConvexBody.mixedC2BilinForm_mul_self_le_sq`,
  `ConvexBody.mixedC2BilinForm_mul_self_le_sq_of_left_nonneg`,
  `ConvexBody.mixedC2BilinForm_mul_self_le_sq_innerSupportFun`: Aleksandrov–Fenchel hyperbolicity
  and reversed Cauchy–Schwarz inequalities for `ConvexBody.mixedC2BilinForm` (`2 ≤ n`).
- `ConvexBody.IsC2Plus.gradient_mem_frontier`,
  `ConvexBody.IsC2Plus.image_gradient_sphere_eq_frontier`: boundary Gauss-map surjectivity onto
  `frontier K` for `C²_+` convex bodies.
- `ConvexBody.IsC2Plus.setIntegral_eq_radial_sphere_integral`,
  `ConvexBody.IsC2Plus.integral_inner_gradient_coneVolume_eq`,
  `ConvexBody.IsC2Plus.integral_gradient_coneVolume_eq`: radial inverse Gauss map change of
  variables over `K` and first-moment centroid identities (`1 ≤ n`, `0 ∈ interior K`).
- `ConvexBody.integral_gradient_coneVolume_unitBall_eq_zero`,
  `ConvexBody.integral_gradient_coneVolume_vadd_unitBall_eq`,
  `ConvexBody.integral_gradient_coneVolume_vadd_unitBall_two_ne_zero`,
  `ConvexBody.exists_mixedC2BilinForm_mul_self_lt_sq_fin_two`,
  `ConvexBody.exists_mixedC2BilinForm_mul_self_gt_sq_fin_two`: concrete `[Nontrivial]` witnesses
  and hypothesis-sharpness counterexample in `EuclideanSpace ℝ (Fin 2)`.

## References

* Mohammad N. Ivaki, Emanuel Milman, *Uniqueness of solutions to a class of isotropic curvature
  problems*, arXiv:2304.12839 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ContDiff ENNReal Gradient Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Section 1: Smooth integral formula and curvature self-adjointness (`2 ≤ n`) -/

section SmoothIntegralAndSelfAdjoint

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this

private lemma continuous_homogC2_sphere {n : ℕ} (F : homogC2Submodule n) :
    Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ F.val u.val) :=
  (mem_homogC2Submodule_iff.mp F.property).1.continuousOn.comp_continuous continuous_subtypeVal
    sphere_val_ne_zero

private lemma continuous_integrable_toSphere {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f) :
    Integrable f (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma tangentialHessian_sub_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h₁ h₂ : E → ℝ}
    (h₁_diff : ContDiffOn ℝ 2 h₁ ({0}ᶜ : Set E)) (h₂_diff : ContDiffOn ℝ 2 h₂ ({0}ᶜ : Set E))
    {u : E} (hu : u ≠ 0) :
    tangentialHessian (h₁ - h₂) u = tangentialHessian h₁ u - tangentialHessian h₂ u := by
  have hneg : ContDiffOn ℝ 2 (fun x ↦ (-1 : ℝ) * h₂ x) ({0}ᶜ : Set E) :=
    contDiffOn_const.mul h₂_diff
  rw [show (h₁ - h₂) = fun x ↦ h₁ x + (-1 : ℝ) * h₂ x from funext fun _ ↦ by simp [sub_eq_add_neg],
    tangentialHessian_add_of_contDiffOn h₁_diff hneg hu,
    tangentialHessian_const_mul_of_contDiffOn h₂_diff (-1) hu, neg_one_smul, sub_eq_add_neg]

private lemma continuous_mul_mixedDiscriminant_cons {n : ℕ} (hn : 2 ≤ n)
    (F G : homogC2Submodule n) (H : Fin (n - 2) → homogC2Submodule n) :
    Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      F.val u.val * LinearMap.mixedDiscriminant (fun j ↦
        let idx := finCongr (finrank_orth_span_sphere (by omega : 1 ≤ n) u) j
        if h0 : idx.val = 0 then tangentialHessian G.val u.val
        else tangentialHessian (H ⟨idx.val - 1, by omega⟩).val u.val)) := by
  have hn1 : 1 ≤ n := by omega
  let tup : Fin (n - 1) → EuclideanSpace ℝ (Fin n) → ℝ := fun i ↦
    if hi : i.val = 0 then G.val else (H ⟨i.val - 1, by omega⟩).val
  have hcont_D : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      LinearMap.mixedDiscriminant (fun j ↦
        tangentialHessian (tup (finCongr (finrank_orth_span_sphere hn1 u) j)) u.val)) :=
    continuous_mixedDiscriminant_tangentialHessian hn1
      (fun i ↦ by
        dsimp only [tup]; split_ifs with hi
        · exact (mem_homogC2Submodule_iff.mp G.property).1
        · exact (mem_homogC2Submodule_iff.mp (H _).property).1)
      (fun i x c hc ↦ by
        dsimp only [tup]; split_ifs with hi
        · exact (mem_homogC2Submodule_iff.mp G.property).2 x c hc
        · exact (mem_homogC2Submodule_iff.mp (H _).property).2 x c hc)
  refine (continuous_homogC2_sphere F).mul (hcont_D.congr fun u ↦ ?_)
  refine congrArg LinearMap.mixedDiscriminant (funext fun j ↦ ?_)
  dsimp only [tup]; split_ifs <;> rfl

/-- **Smooth spherical integral formula for `mixedC2BilinForm`**: for `2 ≤ n`, any `(n - 2)`-tuple
`A` of `C²_+` convex bodies in `EuclideanSpace ℝ (Fin n)`, and any `F, G : homogC2Submodule n`,
$$\mathcal{Q}_A(F, G) = \frac{1}{n} \int_{S^{n-1}} F(u)\,
  D\bigl(A[G](u), A[h_{A_1}](u), \dots, A[h_{A_{n-2}}](u)\bigr)\, d\sigma(u).$$ -/
theorem mixedC2BilinForm_eq_integral_of_isC2Plus {n : ℕ} (hn : 2 ≤ n)
    {A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))} (hA : ∀ r, (A r).IsC2Plus)
    (F G : homogC2Submodule n) :
    mixedC2BilinForm hn A F G =
      (n : ℝ)⁻¹ * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        F.val u.val * LinearMap.mixedDiscriminant (fun j ↦
          let idx := finCongr (finrank_orth_span_sphere (by omega : 1 ≤ n) u) j
          if h0 : idx.val = 0 then tangentialHessian G.val u.val
          else tangentialHessian (A ⟨idx.val - 1, by omega⟩).innerSupportFun u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨L₁, L₂, hL₁, hL₂, hG⟩ := exists_isC2Plus_sub_of_mem_homogC2Submodule G.property
  have hct (L : ConvexBody (EuclideanSpace ℝ (Fin n))) (hL : L.IsC2Plus) :
      ∀ i, (consTail L A i).IsC2Plus := fun i ↦ by
    rcases i with ⟨_ | m, hm⟩
    · rw [consTail_zero hn]; exact hL
    · rw [show (⟨m + 1, hm⟩ : Fin (n - 1)) = ⟨(⟨m, by omega⟩ : Fin (n - 2)).val + 1, hm⟩ from rfl,
        consTail_add_one]
      exact hA ⟨m, by omega⟩
  rw [mixedC2BilinForm_apply_right_sub hn A F G L₁ L₂ hG, funMixedVolume_def, funMixedVolume_def,
    integral_mixedAreaMeasure_eq_integral_of_isC2Plus hn1 (hct L₁ hL₁),
    integral_mixedAreaMeasure_eq_integral_of_isC2Plus hn1 (hct L₂ hL₂), ← mul_sub]
  congr 1
  let Hsub : Fin (n - 2) → homogC2Submodule n :=
    fun r ↦ ⟨(A r).innerSupportFun, (hA r).innerSupportFun_mem_homogC2Submodule⟩
  have hrew (L : ConvexBody (EuclideanSpace ℝ (Fin n)))
      (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      LinearMap.mixedDiscriminant (fun j ↦
          tangentialHessian
            (consTail L A (finCongr (finrank_orth_span_sphere hn1 u) j)).innerSupportFun u.val) =
        LinearMap.mixedDiscriminant (fun j ↦
          let idx := finCongr (finrank_orth_span_sphere hn1 u) j
          if h0 : idx.val = 0 then tangentialHessian L.innerSupportFun u.val
          else tangentialHessian (A ⟨idx.val - 1, by omega⟩).innerSupportFun u.val) := by
    have hidx_eq : ∀ idx : Fin (n - 1),
        tangentialHessian (consTail L A idx).innerSupportFun u.val =
          if h0 : idx.val = 0 then tangentialHessian L.innerSupportFun u.val
          else tangentialHessian (A ⟨idx.val - 1, by omega⟩).innerSupportFun u.val :=
              fun ⟨k, hk⟩ ↦ by
      cases k with
      | zero => simp [consTail_zero hn]
      | succ m =>
        have hct_m : consTail L A ⟨m + 1, hk⟩ = A ⟨m, by omega⟩ :=
          consTail_add_one L A ⟨m, by omega⟩
        simp [hct_m]
    refine congrArg LinearMap.mixedDiscriminant (funext fun j ↦ hidx_eq _)
  simp_rw [hrew]
  have hint₁ := continuous_integrable_toSphere (continuous_mul_mixedDiscriminant_cons hn F
    ⟨L₁.innerSupportFun, hL₁.innerSupportFun_mem_homogC2Submodule⟩ Hsub)
  have hint₂ := continuous_integrable_toSphere (continuous_mul_mixedDiscriminant_cons hn F
    ⟨L₂.innerSupportFun, hL₂.innerSupportFun_mem_homogC2Submodule⟩ Hsub)
  rw [← integral_sub hint₁ hint₂]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [← mul_sub]; congr 1
  let e := finCongr (finrank_orth_span_sphere hn1 u)
  let j₀ := e.symm ⟨0, by omega⟩
  let base : Fin (Module.finrank ℝ (ℝ ∙ u.val)ᗮ) → (ℝ ∙ u.val)ᗮ →ₗ[ℝ] (ℝ ∙ u.val)ᗮ := fun j ↦
    let idx := e j
    if h0 : idx.val =
        0 then 0 else tangentialHessian (A ⟨idx.val - 1, by omega⟩).innerSupportFun u.val
  have hupd (T : (ℝ ∙ u.val)ᗮ →ₗ[ℝ] (ℝ ∙ u.val)ᗮ) :
      (fun j ↦ let idx := e j
        if h0 : idx.val = 0 then T
        else tangentialHessian (A ⟨idx.val - 1, by omega⟩).innerSupportFun u.val) =
        Function.update base j₀ T := by
    funext j
    by_cases hj : j = j₀
    · subst hj; simp [j₀]
    · have h0 : (e j).val ≠ 0 := fun h ↦
        hj (e.injective (by rw [e.apply_symm_apply]; exact Fin.ext h))
      simp [base, hj, h0]
  rw [hupd, hupd, hupd, hG,
    tangentialHessian_sub_of_contDiffOn (isC2Plus_iff.mp hL₁).1 (isC2Plus_iff.mp hL₂).1
      (sphere_val_ne_zero u),
    show tangentialHessian L₁.innerSupportFun u.val - tangentialHessian L₂.innerSupportFun u.val =
      (1 : ℝ) • tangentialHessian L₁.innerSupportFun u.val +
        (-1 : ℝ) • tangentialHessian L₂.innerSupportFun u.val by simp [sub_eq_add_neg],
    LinearMap.mixedDiscriminant_update_linear]
  ring

/-- **Spherical curvature self-adjointness for `C²_+` convex bodies**: for `2 ≤ n`, `C²_+` convex
bodies `A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))`, and any
`F, G : homogC2Submodule n`, swapping `F` and `G` leaves the spherical tangential-Hessian
mixed-discriminant integral invariant. -/
theorem integral_mul_mixedDiscriminant_tangentialHessian_comm_of_isC2Plus {n : ℕ} (hn : 2 ≤ n)
    {A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))} (hA : ∀ r, (A r).IsC2Plus)
    (F G : homogC2Submodule n) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        F.val u.val * LinearMap.mixedDiscriminant (fun j ↦
          let idx := finCongr (finrank_orth_span_sphere (by omega : 1 ≤ n) u) j
          if h0 : idx.val = 0 then tangentialHessian G.val u.val
          else tangentialHessian (A ⟨idx.val - 1, by omega⟩).innerSupportFun u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        G.val u.val * LinearMap.mixedDiscriminant (fun j ↦
          let idx := finCongr (finrank_orth_span_sphere (by omega : 1 ≤ n) u) j
          if h0 : idx.val = 0 then tangentialHessian F.val u.val
          else tangentialHessian (A ⟨idx.val - 1, by omega⟩).innerSupportFun u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hsym := (mixedC2BilinForm_isSymm hn A).eq F G
  rw [mixedC2BilinForm_eq_integral_of_isC2Plus hn hA F G,
    mixedC2BilinForm_eq_integral_of_isC2Plus hn hA G F] at hsym
  exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))) hsym

/-- **Spherical curvature self-adjointness on `homogC2Submodule n`**: for `2 ≤ n`, any
`F, G : homogC2Submodule n`, and any `(n - 2)`-tuple `H : Fin (n - 2) → homogC2Submodule n`,
$$\int_{S^{n-1}} F(u)\, D\bigl(A[G](u), A[H_1](u), \dots, A[H_{n-2}](u)\bigr)\, d\sigma(u) =
  \int_{S^{n-1}} G(u)\, D\bigl(A[F](u), A[H_1](u), \dots, A[H_{n-2}](u)\bigr)\, d\sigma(u).$$ -/
theorem integral_mul_mixedDiscriminant_tangentialHessian_comm {n : ℕ} (hn : 2 ≤ n)
    (F G : homogC2Submodule n) (H : Fin (n - 2) → homogC2Submodule n) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        F.val u.val * LinearMap.mixedDiscriminant (fun j ↦
          let idx := finCongr (finrank_orth_span_sphere (by omega : 1 ≤ n) u) j
          if h0 : idx.val = 0 then tangentialHessian G.val u.val
          else tangentialHessian (H ⟨idx.val - 1, by omega⟩).val u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        G.val u.val * LinearMap.mixedDiscriminant (fun j ↦
          let idx := finCongr (finrank_orth_span_sphere (by omega : 1 ≤ n) u) j
          if h0 : idx.val = 0 then tangentialHessian F.val u.val
          else tangentialHessian (H ⟨idx.val - 1, by omega⟩).val u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  classical
  have hn1 : 1 ≤ n := by omega
  let J (M : Fin (n - 2) → homogC2Submodule n) (X Y : homogC2Submodule n) : ℝ :=
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      X.val u.val * LinearMap.mixedDiscriminant (fun j ↦
        let idx := finCongr (finrank_orth_span_sphere hn1 u) j
        if h0 : idx.val = 0 then tangentialHessian Y.val u.val
        else tangentialHessian (M ⟨idx.val - 1, by omega⟩).val u.val)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  let mixH (s : Finset (Fin (n - 2)))
      (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) (hA : ∀ r ∉ s, (A r).IsC2Plus) :
      Fin (n - 2) → homogC2Submodule n := fun r ↦
    if hr : r ∈ s then H r
    else ⟨(A r).innerSupportFun, (hA r hr).innerSupportFun_mem_homogC2Submodule⟩
  suffices hgen : ∀ (s : Finset (Fin (n - 2)))
      (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) (hA : ∀ r ∉ s, (A r).IsC2Plus),
      J (mixH s A hA) F G = J (mixH s A hA) G F by
    simpa [J, mixH] using hgen Finset.univ (fun _ ↦ closedUnitBall (EuclideanSpace ℝ (Fin n)))
      (fun _ hr ↦ (hr (Finset.mem_univ _)).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro A hA
    simpa [J, mixH] using
      integral_mul_mixedDiscriminant_tangentialHessian_comm_of_isC2Plus hn (fun r ↦ hA r (by simp))
        F G
  | insert r₀ s hr₀ ih =>
    intro A hA
    obtain ⟨P, M, hP, hM, hPM⟩ := exists_isC2Plus_sub_of_mem_homogC2Submodule (H r₀).property
    let AP := Function.update A r₀ P
    let AM := Function.update A r₀ M
    have hAP : ∀ r ∉ s, (AP r).IsC2Plus := fun r hr ↦ by
      by_cases hrr : r = r₀
      · subst hrr; simpa [AP] using hP
      · simpa [AP, hrr] using hA r (by simp [hrr, hr])
    have hAM : ∀ r ∉ s, (AM r).IsC2Plus := fun r hr ↦ by
      by_cases hrr : r = r₀
      · subst hrr; simpa [AM] using hM
      · simpa [AM, hrr] using hA r (by simp [hrr, hr])
    have hsplit (X Y : homogC2Submodule n) :
        J (mixH (insert r₀ s) A hA) X Y = J (mixH s AP hAP) X Y - J (mixH s AM hAM) X Y := by
      dsimp only [J]
      rw [← integral_sub
        (continuous_integrable_toSphere
          (continuous_mul_mixedDiscriminant_cons hn X Y (mixH s AP hAP)))
        (continuous_integrable_toSphere
          (continuous_mul_mixedDiscriminant_cons hn X Y (mixH s AM hAM)))]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [← mul_sub]; congr 1
      let e := finCongr (finrank_orth_span_sphere hn1 u)
      let j_r := e.symm ⟨r₀.val + 1, by omega⟩
      let tup_ins : Fin (Module.finrank ℝ (ℝ ∙ u.val)ᗮ) → (ℝ ∙ u.val)ᗮ →ₗ[ℝ] (ℝ ∙ u.val)ᗮ := fun j ↦
        let idx := e j
        if h0 : idx.val = 0 then tangentialHessian Y.val u.val
        else tangentialHessian (mixH (insert r₀ s) A hA ⟨idx.val - 1, by omega⟩).val u.val
      have he_val : (e j_r).val = r₀.val + 1 := congrArg Fin.val (e.apply_symm_apply _)
      have hupd_s (B : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n)))
          (hB : ∀ r ∉ s, (B r).IsC2Plus) (hB_other : ∀ r ≠ r₀, B r = A r) :
          (fun j ↦ let idx := e j
            if h0 : idx.val = 0 then tangentialHessian Y.val u.val
            else tangentialHessian (mixH s B hB ⟨idx.val - 1, by omega⟩).val u.val) =
            Function.update tup_ins j_r (tangentialHessian (B r₀).innerSupportFun u.val) := by
        funext j
        by_cases hj : j = j_r
        · subst hj
          have h0 : (e j_r).val ≠ 0 := by omega
          have hsub : (⟨(e j_r).val - 1, by omega⟩ : Fin (n - 2)) = r₀ :=
            Fin.ext (by dsimp; omega)
          rw [Function.update_self]
          simp only [h0, ↓reduceDIte, hsub, mixH, hr₀]
        · rw [Function.update_of_ne hj]
          dsimp only [tup_ins]
          split_ifs with h0
          · rfl
          · set r : Fin (n - 2) := ⟨(e j).val - 1, by omega⟩
            have hval : (e j).val ≠ r₀.val + 1 := fun hv ↦
              hj (e.injective (Fin.ext (hv.trans he_val.symm)))
            have hrr : r ≠ r₀ := fun h ↦ by
              have hr_eq : r.val = r₀.val := congrArg Fin.val h
              dsimp only [r] at hr_eq; omega
            by_cases hrs : r ∈ s
            · simp [mixH, hrs, Finset.mem_insert_of_mem hrs]
            · have hni : r ∉ insert r₀ s := by simp [hrr, hrs]
              simp [mixH, hrs, hni, hB_other r hrr]
      have hins_upd : tup_ins =
          Function.update tup_ins j_r (tangentialHessian (H r₀).val u.val) := by
        symm; refine Function.update_eq_self_iff.mpr ?_
        dsimp only [tup_ins]
        have h0 : (e j_r).val ≠ 0 := by omega
        have hsub : (⟨(e j_r).val - 1, by omega⟩ : Fin (n - 2)) = r₀ :=
          Fin.ext (by dsimp; omega)
        simp [h0, hsub, mixH]
      rw [hupd_s AP hAP (fun r hr ↦ Function.update_of_ne hr _ _),
        hupd_s AM hAM (fun r hr ↦ Function.update_of_ne hr _ _)]
      change LinearMap.mixedDiscriminant tup_ins = _
      conv_lhs => rw [hins_upd]
      rw [hPM, tangentialHessian_sub_of_contDiffOn (isC2Plus_iff.mp hP).1 (isC2Plus_iff.mp hM).1
          (sphere_val_ne_zero u),
        show tangentialHessian P.innerSupportFun u.val - tangentialHessian M.innerSupportFun u.val =
          (1 : ℝ) • tangentialHessian P.innerSupportFun u.val +
            (-1 : ℝ) • tangentialHessian M.innerSupportFun u.val by simp [sub_eq_add_neg],
        LinearMap.mixedDiscriminant_update_linear]
      simp only [AP, AM, Function.update_self]
      ring
    rw [hsplit F G, hsplit G F, ih AP hAP, ih AM hAM]

end SmoothIntegralAndSelfAdjoint

/-! ### Section 2: Hyperbolicity of `mixedC2BilinForm` (`2 ≤ n`) -/

section Hyperbolicity

private lemma mixedC2BilinForm_mul_unitBall_le_sq {n : ℕ} (hn : 2 ≤ n)
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) (H : homogC2Submodule n) :
    let U : homogC2Submodule n :=
      ⟨(closedUnitBall (EuclideanSpace ℝ (Fin n))).innerSupportFun,
        unitBall_innerSupportFun_mem_homogC2Submodule n⟩
    mixedC2BilinForm hn A H H * mixedC2BilinForm hn A U U ≤
      (mixedC2BilinForm hn A H U) ^ 2 := by
  intro U
  let Q := mixedC2BilinForm hn A
  obtain ⟨δ, hδ, hpert⟩ := exists_isC2Plus_innerSupportFun_eq_add_smul H.property
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ
  obtain ⟨K, hK, hK_eq⟩ := hpert t (by rw [abs_of_pos ht_pos]; exact half_lt_self hδ)
  have hK_sub : (⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩ :
      homogC2Submodule n) = U + t • H := Subtype.ext hK_eq
  have haf := mixedVolume_afTuple_sq_ge_mul hn K (closedUnitBall (EuclideanSpace ℝ (Fin n))) A
  rw [← mixedC2BilinForm_apply_innerSupportFun hn A hK hK,
    ← mixedC2BilinForm_apply_innerSupportFun hn A (isC2Plus_closedUnitBall n)
      (isC2Plus_closedUnitBall n),
    ← mixedC2BilinForm_apply_innerSupportFun hn A hK (isC2Plus_closedUnitBall n), hK_sub] at haf
  change Q (U + t • H) (U + t • H) * Q U U ≤ Q (U + t • H) U ^ 2 at haf
  have hsym : Q U H = Q H U := (mixedC2BilinForm_isSymm hn A).eq U H
  have hexp₁ : Q (U + t • H) (U + t • H) * Q U U =
      Q U U ^ 2 + 2 * t * Q H U * Q U U + t ^ 2 * (Q H H * Q U U) := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hsym]
    ring
  have hexp₂ : Q (U + t • H) U ^ 2 =
      Q U U ^ 2 + 2 * t * Q H U * Q U U + t ^ 2 * Q H U ^ 2 := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hexp₁, hexp₂] at haf
  have htsq : t ^ 2 * (Q H H * Q U U - Q H U ^ 2) ≤ 0 := by linarith
  linarith [nonpos_of_mul_nonpos_right htsq (sq_pos_of_pos ht_pos)]

private lemma dist_smul_closedUnitBall_zero_le {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    dist (ε • closedUnitBall (EuclideanSpace ℝ (Fin n))) 0 ≤ ε := by
  refine hausdorffDist_le_of_mem_dist hε ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨0, by simp, ?_⟩
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε]
    exact mul_le_of_le_one_right hε (mem_closedUnitBall.mp hy)
  · rintro y hy
    have hy0 : y = 0 := by simpa using hy
    subst hy0
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
        (closedUnitBall (EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [coe_closedUnitBall, Metric.mem_closedBall, dist_self]; exact zero_le_one
    exact ⟨0, ⟨0, h0, smul_zero _⟩, by rw [dist_self]; exact hε⟩

private lemma tendsto_add_inv_smul_closedUnitBall {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Tendsto (fun k : ℕ ↦ K + ((k : ℝ) + 1)⁻¹ • closedUnitBall (EuclideanSpace ℝ (Fin n)))
      atTop (𝓝 K) := by
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hinv δ hδ
  refine ⟨N, fun k hk ↦ ?_⟩
  have hnn : 0 ≤ ((k : ℝ) + 1)⁻¹ := by positivity
  have hlt : ((k : ℝ) + 1)⁻¹ < δ := by
    have := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at this
  have hd := ConvexBody.dist_add_add_le K
    (((k : ℝ) + 1)⁻¹ • closedUnitBall (EuclideanSpace ℝ (Fin n))) K 0
  rw [add_zero, dist_self, zero_add] at hd
  exact (hd.trans (dist_smul_closedUnitBall_zero_le hnn)).trans_lt hlt

private lemma nonempty_interior_add_pos_smul_closedUnitBall {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) {ε : ℝ} (hε : 0 < ε) :
    (interior (((K + ε • closedUnitBall (EuclideanSpace ℝ (Fin n)) :
      ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  refine ⟨x₀, mem_interior_iff_mem_nhds.mpr ?_⟩
  refine Filter.mem_of_superset (Metric.closedBall_mem_nhds x₀ hε) fun y hy ↦ ?_
  rw [coe_add, coe_smul, coe_closedUnitBall]
  refine ⟨x₀, hx₀, y - x₀, ?_, add_sub_cancel x₀ y⟩
  refine ⟨ε⁻¹ • (y - x₀), ?_, smul_inv_smul₀ hε.ne' (y - x₀)⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le),
    inv_mul_le_iff₀ hε, mul_one]
  simpa [dist_eq_norm] using hy

/-- **Aleksandrov–Fenchel Hyperbolicity of `mixedC2BilinForm`**: for `2 ≤ n` and any `(n - 2)`-tuple
`A` of convex bodies in `EuclideanSpace ℝ (Fin n)`, the symmetric bilinear form
`mixedC2BilinForm hn A` on `homogC2Submodule n` satisfies `LinearMap.BilinForm.IsHyperbolicForm`. -/
theorem isHyperbolicForm_mixedC2BilinForm {n : ℕ} (hn : 2 ≤ n)
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (mixedC2BilinForm hn A).IsHyperbolicForm := by
  let U : homogC2Submodule n :=
    ⟨(closedUnitBall (EuclideanSpace ℝ (Fin n))).innerSupportFun,
      unitBall_innerSupportFun_mem_homogC2Submodule n⟩
  have hpert_hyp (ε : ℝ) (hε : 0 < ε) :
      (mixedC2BilinForm hn
        (fun r ↦ A r + ε • closedUnitBall (EuclideanSpace ℝ (Fin n)))).IsHyperbolicForm := by
    let Aε : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
      fun r ↦ A r + ε • closedUnitBall (EuclideanSpace ℝ (Fin n))
    have hUU_pos : 0 < mixedC2BilinForm hn Aε U U := by
      rw [mixedC2BilinForm_apply_innerSupportFun hn Aε (isC2Plus_closedUnitBall n)
        (isC2Plus_closedUnitBall n)]
      refine mixedVolume_pos_of_nonempty_interior fun i ↦ ?_
      rcases i with ⟨_ | _ | m, hm⟩
      · rw [afTuple_zero hn]; exact interior_closedUnitBall_nonempty
      · rw [afTuple_one hn]; exact interior_closedUnitBall_nonempty
      · rw [show (⟨m + 2, hm⟩ : Fin n) = ⟨(⟨m, by omega⟩ : Fin (n - 2)).val + 2, hm⟩ from rfl,
          afTuple_add_two]
        exact nonempty_interior_add_pos_smul_closedUnitBall (A ⟨m, by omega⟩) hε
    rw [LinearMap.BilinForm.isHyperbolicForm_iff]
    intro x y hy
    refine (mixedC2BilinForm_isSymm hn Aε).mul_self_le_sq_of_nonpos_ker
      (φ := mixedC2BilinForm hn Aε U) (fun w hw ↦ ?_) hy
    have hle := mixedC2BilinForm_mul_unitBall_le_sq hn Aε w
    dsimp only at hle
    have hw0 : mixedC2BilinForm hn Aε w U = 0 := by
      rw [(mixedC2BilinForm_isSymm hn Aε).eq w U]; exact hw
    rw [hw0, zero_pow two_ne_zero] at hle
    exact nonpos_of_mul_nonpos_left hle hUU_pos
  rw [LinearMap.BilinForm.isHyperbolicForm_iff]
  intro F G hGG
  rcases eq_or_lt_of_le hGG with hGG0 | hGG_pos
  · rw [← hGG0, mul_zero]; exact sq_nonneg _
  · let Aseq (k : ℕ) : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
      fun r ↦ A r + ((k : ℝ) + 1)⁻¹ • closedUnitBall (EuclideanSpace ℝ (Fin n))
    have hlim : Tendsto Aseq atTop (𝓝 A) :=
      tendsto_pi_nhds.mpr fun r ↦ tendsto_add_inv_smul_closedUnitBall (A r)
    have hFF := (continuous_mixedC2BilinForm_apply hn F F).continuousAt.tendsto.comp hlim
    have hGG_lim := (continuous_mixedC2BilinForm_apply hn G G).continuousAt.tendsto.comp hlim
    have hFG := (continuous_mixedC2BilinForm_apply hn F G).continuousAt.tendsto.comp hlim
    refine le_of_tendsto_of_tendsto (hFF.mul hGG_lim) (hFG.pow 2) ?_
    filter_upwards [hGG_lim.eventually (Ioi_mem_nhds hGG_pos)] with k hk_pos
    exact hpert_hyp (((k : ℝ) + 1)⁻¹) (by positivity) F G (le_of_lt hk_pos)

/-- **Reversed Cauchy–Schwarz inequality for `mixedC2BilinForm`** (right-nonnegative form): for
`2 ≤ n`, any `(n - 2)`-tuple `A` of convex bodies in `EuclideanSpace ℝ (Fin n)`, any
`F : homogC2Submodule n`, and any `G : homogC2Submodule n` with `0 ≤ mixedC2BilinForm hn A G G`,
$$\mathcal{Q}_A(F, F)\, \mathcal{Q}_A(G, G) \le \mathcal{Q}_A(F, G)^2.$$ -/
theorem mixedC2BilinForm_mul_self_le_sq {n : ℕ} (hn : 2 ≤ n)
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (F : homogC2Submodule n) {G : homogC2Submodule n}
    (hG : 0 ≤ mixedC2BilinForm hn A G G) :
    mixedC2BilinForm hn A F F * mixedC2BilinForm hn A G G ≤
      (mixedC2BilinForm hn A F G) ^ 2 :=
  (isHyperbolicForm_mixedC2BilinForm hn A).mul_self_le_sq F hG

/-- **Reversed Cauchy–Schwarz inequality for `mixedC2BilinForm`** (left-nonnegative form): for
`2 ≤ n`, any `(n - 2)`-tuple `A` of convex bodies in `EuclideanSpace ℝ (Fin n)`, any
`F : homogC2Submodule n` with `0 ≤ mixedC2BilinForm hn A F F`, and any `G : homogC2Submodule n`,
$$\mathcal{Q}_A(F, F)\, \mathcal{Q}_A(G, G) \le \mathcal{Q}_A(F, G)^2.$$ -/
theorem mixedC2BilinForm_mul_self_le_sq_of_left_nonneg {n : ℕ} (hn : 2 ≤ n)
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    {F : homogC2Submodule n} (hF : 0 ≤ mixedC2BilinForm hn A F F)
    (G : homogC2Submodule n) :
    mixedC2BilinForm hn A F F * mixedC2BilinForm hn A G G ≤
      (mixedC2BilinForm hn A F G) ^ 2 := by
  rw [mul_comm, (mixedC2BilinForm_isSymm hn A).eq F G]
  exact mixedC2BilinForm_mul_self_le_sq hn A G hF

/-- **Unconditional reversed Cauchy–Schwarz inequality against a `C²_+` support function**: for
`2 ≤ n`, any `(n - 2)`-tuple `A` of convex bodies, any `F : homogC2Submodule n`, and any `C²_+`
convex body `K` in `EuclideanSpace ℝ (Fin n)`,
$$\mathcal{Q}_A(F, F)\, \mathcal{Q}_A(h_K, h_K) \le \mathcal{Q}_A(F, h_K)^2.$$ -/
theorem mixedC2BilinForm_mul_self_le_sq_innerSupportFun {n : ℕ} (hn : 2 ≤ n)
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (F : homogC2Submodule n) {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus) :
    mixedC2BilinForm hn A F F *
        mixedC2BilinForm hn A
          ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩
          ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩ ≤
      (mixedC2BilinForm hn A F
        ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩) ^ 2 := by
  refine mixedC2BilinForm_mul_self_le_sq hn A F ?_
  rw [mixedC2BilinForm_apply_innerSupportFun hn A hK hK]
  exact mixedVolume_nonneg _

end Hyperbolicity

/-! ### Section 3: Boundary Gauss map, radial change of variables, and centroid moment (`1 ≤ n`) -/

section RadialGaussAndCentroid

private lemma unique_attainment_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ}
    (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) {y u : E} (hu : u ≠ 0)
    (hy : ∀ v : E, ⟪y, v⟫ ≤ h v) (hatt : ⟪y, u⟫ = h u) : y = gradient h u := by
  have hfd : DifferentiableAt ℝ h u :=
    (hh_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hu)).differentiableAt (by simp)
  have hmin : IsLocalMin (fun v : E ↦ h v - ⟪y, v⟫) u :=
    Filter.Eventually.of_forall fun v ↦ by dsimp only; linarith [hy v, hatt]
  have hzero := hmin.fderiv_eq_zero
  have hsub_fd : HasFDerivAt (fun v : E ↦ h v - ⟪y, v⟫) (fderiv ℝ h u - innerSL ℝ y) u :=
    hfd.hasFDerivAt.sub (innerSL ℝ y).hasFDerivAt
  rw [hsub_fd.fderiv] at hzero
  have heq : fderiv ℝ h u = InnerProductSpace.toDual ℝ E y := by
    ext v; simpa [InnerProductSpace.toDual_apply_apply] using
      DFunLike.congr_fun (sub_eq_zero.mp hzero) v
  simpa [gradient] using (congrArg (InnerProductSpace.toDual ℝ E).symm heq).symm

/-- For a `C²_+` convex body `K` in a finite-dimensional real inner product space `E`, the support
gradient `gradient K.innerSupportFun u` at every unit vector `u` lies on `frontier K`. -/
theorem IsC2Plus.gradient_mem_frontier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : ConvexBody E} (hK : K.IsC2Plus) (u : Metric.sphere (0 : E) 1) :
    gradient K.innerSupportFun (u : E) ∈ frontier (K : Set E) := by
  have hh_diff := (isC2Plus_iff.mp hK).1
  have hh_hom : ∀ x (c : ℝ), 0 ≤ c → K.innerSupportFun (c • x) = c * K.innerSupportFun x :=
    fun x _ hc ↦ K.innerSupportFun_smul_of_nonneg x hc
  have hu_ne : (u : E) ≠ 0 := sphere_val_ne_zero u
  have hmem : gradient K.innerSupportFun (u : E) ∈ (K : Set E) := by
    rw [K.coe_eq_halfspaces]
    exact fun v ↦ inner_gradient_le_of_subadd hh_diff hh_hom K.innerSupportFun_add_le hu_ne v
  refine ⟨K.isCompact.isClosed.closure_eq.symm ▸ hmem, fun hint ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hz_mem : gradient K.innerSupportFun (u : E) + (δ / 2) • (u : E) ∈ (K : Set E) := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (half_pos hδ).le, norm_eq_of_mem_sphere u, mul_one]
    exact half_lt_self hδ)
  have hle := K.inner_le_innerSupportFun (u : E) hz_mem
  rw [inner_add_left, real_inner_smul_left, inner_gradient_self_eq hh_diff hh_hom hu_ne,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow, mul_one] at hle
  linarith

private lemma nonempty_interior_of_span_sub_eq_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : ConvexBody E} {x : E} (hx : x ∈ (K : Set E))
    (hspan : Submodule.span ℝ ((fun y ↦ y - x) '' (K : Set E)) = ⊤) :
    (interior (K : Set E)).Nonempty := by
  classical
  obtain ⟨t, ht_sub, hspan_t, hlin_t⟩ :=
    exists_linearIndependent ℝ ((fun y ↦ y - x) '' (K : Set E))
  have hspan_top : Submodule.span ℝ (Set.range (Subtype.val : t → E)) = ⊤ := by
    rw [Subtype.range_coe]; exact hspan_t.trans hspan
  let b : Module.Basis t ℝ E := Module.Basis.mk hlin_t hspan_top.ge
  have : Fintype t := FiniteDimensional.fintypeBasisIndex b
  have hy_mem (i : t) : ∃ y ∈ (K : Set E), y - x = b i := by
    simpa [b] using ht_sub i.property
  choose y hyK hy_eq using hy_mem
  let e : E ≃L[ℝ] (t → ℝ) := b.equivFunL
  let U : Set (t → ℝ) := {c | (∀ i, (0 : ℝ) < c i) ∧ ∑ i, c i < (1 : ℝ)}
  have hU1 : IsOpen {c : t → ℝ | ∀ i : t, (0 : ℝ) < c i} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (_root_.continuous_apply i)
  have hU2 : IsOpen {c : t → ℝ | ∑ i : t, c i < (1 : ℝ)} :=
    isOpen_lt (show Continuous fun c : t → ℝ ↦ ∑ i : t, c i by fun_prop) continuous_const
  have hU_open : IsOpen U := hU1.inter hU2
  let c₀ : t → ℝ := fun _ ↦ (1 : ℝ) / ((Fintype.card t : ℝ) + 1)
  have hc₀ : c₀ ∈ U := by
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp only [c₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_one_div, div_lt_one (by positivity)]; linarith
  refine ⟨x + e.symm c₀, mem_interior.mpr ⟨(fun z ↦ z - x) ⁻¹' (e ⁻¹' U), ?_,
    hU_open.preimage (e.continuous.comp (continuous_id.sub continuous_const)), ?_⟩⟩
  · intro z hz
    let c : t → ℝ := e (z - x)
    have hc : c ∈ U := hz
    have hzx : z = (1 - ∑ i, c i) • x + ∑ i, c i • y i := by
      have hrepr : z - x = ∑ i, c i • b i := by
        simpa [c, e] using (b.sum_equivFun (z - x)).symm
      calc z = x + (z - x) := (add_sub_cancel x z).symm
        _ = x + ∑ i, c i • (y i - x) := by simp_rw [hrepr, hy_eq]
        _ = (1 - ∑ i, c i) • x + ∑ i, c i • y i := by
            simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
            abel
    rw [hzx]
    let w : Option t → ℝ := Option.elim' (1 - ∑ i, c i) c
    let pts : Option t → E := Option.elim' x y
    have hconv := K.convex.sum_mem (t := Finset.univ) (w := w) (z := pts)
      (fun o _ ↦ by cases o with | none => dsimp [w]; linarith [hc.2] | some i => exact (hc.1 i).le)
      (by simp [w, Fintype.sum_option])
      (fun o _ ↦ by cases o with | none => exact hx | some i => exact hyK i)
    simpa [w, pts, Fintype.sum_option] using hconv
  · simp [hc₀]

/-- For a `C²_+` convex body `K` in a finite-dimensional real inner product space `E`, the inverse
Gauss map `u ↦ gradient K.innerSupportFun u` maps the unit sphere surjectively onto `frontier K`. -/
theorem IsC2Plus.image_gradient_sphere_eq_frontier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ConvexBody E} (hK : K.IsC2Plus) :
    (fun u : Metric.sphere (0 : E) 1 ↦ gradient K.innerSupportFun (u : E)) '' Set.univ =
      frontier (K : Set E) := by
  refine Subset.antisymm (by rintro _ ⟨u, _, rfl⟩; exact hK.gradient_mem_frontier u) fun x hx ↦ ?_
  by_cases hsub : Subsingleton E
  · obtain ⟨x₀, hx₀⟩ := K.nonempty
    have hK_univ : (K : Set E) = Set.univ := by ext z; simp [hsub.elim z x₀, hx₀]
    rw [hK_univ, frontier_univ] at hx
    exact hx.elim
  · rw [not_subsingleton_iff_nontrivial] at hsub
    have hx_mem : x ∈ (K : Set E) := K.isCompact.isClosed.closure_eq ▸ frontier_subset_closure hx
    have hh_diff := (isC2Plus_iff.mp hK).1
    have hatt_of_le (u : Metric.sphere (0 : E) 1)
        (hle : ∀ y ∈ (K : Set E), ⟪y, (u : E)⟫ ≤ ⟪x, (u : E)⟫) :
        gradient K.innerSupportFun (u : E) = x := by
      have hatt : ⟪x, (u : E)⟫ = K.innerSupportFun (u : E) :=
        le_antisymm (K.inner_le_innerSupportFun (u : E) hx_mem)
          (K.innerSupportFun_le_iff.mpr hle)
      exact (unique_attainment_of_contDiffOn hh_diff (sphere_val_ne_zero u)
        (fun w ↦ K.inner_le_innerSupportFun w hx_mem) hatt).symm
    by_cases hInt : (interior (K : Set E)).Nonempty
    · obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point K.convex.interior isOpen_interior hx.2
      obtain ⟨c, hc⟩ := hInt
      have hf_ne : f ≠ 0 := fun h0 ↦ by have hlt := hf c hc; simp [h0] at hlt
      have hcl : closure (interior (K : Set E)) = (K : Set E) := by
        rw [K.convex.closure_interior_eq_closure_of_nonempty_interior ⟨c, hc⟩,
          K.isCompact.isClosed.closure_eq]
      have hf_le : ∀ y ∈ (K : Set E), f y ≤ f x := fun y hy ↦
        le_on_closure (fun z hz ↦ (hf z hz).le) f.continuous.continuousOn continuousOn_const
          (hcl.symm ▸ hy)
      let v : E := (InnerProductSpace.toDual ℝ E).symm f
      have hv_ne : v ≠ 0 := fun hv0 ↦ hf_ne (by
        simpa [v] using congrArg (InnerProductSpace.toDual ℝ E) hv0)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let u : Metric.sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']⟩
      refine ⟨u, mem_univ u, hatt_of_le u fun y hy ↦ ?_⟩
      change ⟪y, ‖v‖⁻¹ • v⟫ ≤ ⟪x, ‖v‖⁻¹ • v⟫
      rw [real_inner_smul_right, real_inner_smul_right]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hv_pos.le)
      have hfy : ⟪v, y⟫ = f y := by
        rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
      have hfx : ⟪v, x⟫ = f x := by
        rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
      calc ⟪y, v⟫ = ⟪v, y⟫ := real_inner_comm v y
        _ = f y := hfy
        _ ≤ f x := hf_le y hy
        _ = ⟪v, x⟫ := hfx.symm
        _ = ⟪x, v⟫ := real_inner_comm x v
    · let W : Submodule ℝ E := Submodule.span ℝ ((fun y ↦ y - x) '' (K : Set E))
      have hW : W ≠ ⊤ := fun htop ↦ hInt (nonempty_interior_of_span_sub_eq_top hx_mem htop)
      have hrank : 0 < Module.finrank ℝ Wᗮ := by
        have hlt := Submodule.finrank_lt hW
        have hsum := Submodule.finrank_add_finrank_orthogonal W
        omega
      have : Nontrivial Wᗮ := Module.nontrivial_of_finrank_pos hrank
      obtain ⟨v, hv⟩ := exists_ne (0 : Wᗮ)
      have hv_ne : (v : E) ≠ 0 := Subtype.coe_ne_coe.mpr hv
      have hv_pos : 0 < ‖(v : E)‖ := norm_pos_iff.mpr hv_ne
      let u : Metric.sphere (0 : E) 1 := ⟨‖(v : E)‖⁻¹ • (v : E), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']⟩
      refine ⟨u, mem_univ u, hatt_of_le u fun y hy ↦ ?_⟩
      have hyx : y - x ∈ W := Submodule.subset_span ⟨y, hy, rfl⟩
      have horth : ⟪y - x, (v : E)⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hyx v.property
      rw [inner_sub_left] at horth
      have hyx_eq : ⟪y, (v : E)⟫ = ⟪x, (v : E)⟫ := sub_eq_zero.mp horth
      change ⟪y, ‖(v : E)‖⁻¹ • (v : E)⟫ ≤ ⟪x, ‖(v : E)‖⁻¹ • (v : E)⟫
      rw [real_inner_smul_right, real_inner_smul_right, hyx_eq]

private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']

private def unitDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} (hx : x ≠ 0) :
    Metric.sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_inv_smul_eq_one hx)⟩

private lemma norm_smul_unitDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : ‖x‖ • (unitDir hx : E) = x := by
  simp [unitDir, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hx).ne']

private lemma hasFDerivAt_norm_hilbert {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) : HasFDerivAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcomp := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  change HasFDerivAt (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) _ x at hcomp
  rw [show (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ from
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq hpos.le] at hcomp
  convert hcomp using 1; ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hpos.ne']

private lemma support_lower_bound_of_zero_mem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ConvexBody E} (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ r₀ > 0, Metric.closedBall (0 : E) r₀ ⊆ (K : Set E) ∧
      ∀ u : E, ‖u‖ = 1 → r₀ ≤ K.innerSupportFun u := by
  obtain ⟨m, hm_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hcl : Metric.closedBall (0 : E) (m / 2) ⊆ (K : Set E) :=
    (Metric.closedBall_subset_ball (half_lt_self hm_pos)).trans hball
  refine ⟨m / 2, half_pos hm_pos, hcl, fun u hu ↦ ?_⟩
  have hmem : (m / 2) • u ∈ Metric.closedBall (0 : E) (m / 2) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (half_pos hm_pos).le, hu, mul_one]
  simpa [real_inner_smul_left, real_inner_self_eq_norm_sq, hu] using
    K.inner_le_innerSupportFun u (hcl hmem)

private lemma radialMap_image {n : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ • gradient K.innerSupportFun x) ''
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0}) =
      interior (K : Set (EuclideanSpace ℝ (Fin n))) \ {0} := by
  let E := EuclideanSpace ℝ (Fin n)
  let h := K.innerSupportFun
  have hK_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E) := (isC2Plus_iff.mp hK).1
  have hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x := fun x _ hc ↦
    K.innerSupportFun_smul_of_nonneg x hc
  obtain ⟨r₀, hr₀_pos, hcl_sub, hm⟩ := support_lower_bound_of_zero_mem_interior h0
  ext y; constructor
  · rintro ⟨x, ⟨hx_ball, hx_ne⟩, rfl⟩
    have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    have hr_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx_ball; let u := unitDir hx_ne
    have hg : gradient h x = gradient h (u : E) := by
      conv_lhs => rw [← norm_smul_unitDir hx_ne]
      exact gradient_smul_of_pos hK_diff hh_hom (sphere_val_ne_zero u) hr_pos
    refine ⟨?_, fun hzero ↦ ?_⟩
    · rw [mem_interior_iff_mem_nhds]
      refine Filter.mem_of_superset (Metric.closedBall_mem_nhds (‖x‖ • gradient h x)
        (mul_pos (sub_pos.mpr hr_lt) hr₀_pos)) fun z hz ↦ ?_
      have hw_mem : ((1 - ‖x‖)⁻¹ • (z - ‖x‖ • gradient h x)) ∈ (K : Set E) := hcl_sub (by
        rw [mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr hr_lt).le),
          inv_mul_le_iff₀ (sub_pos.mpr hr_lt)]; simpa [dist_eq_norm] using hz)
      have hgx_mem : gradient h x ∈ (K : Set E) := by
        rw [K.coe_eq_halfspaces]
        exact fun v ↦ inner_gradient_le_of_subadd hK_diff hh_hom K.innerSupportFun_add_le hx_ne v
      rw [show z = ‖x‖ • gradient h x + (1 - ‖x‖) • ((1 - ‖x‖)⁻¹ • (z - ‖x‖ • gradient h x)) by
        rw [smul_smul, mul_inv_cancel₀ (sub_pos.mpr hr_lt).ne', one_smul, add_sub_cancel]]
      exact K.convex hgx_mem hw_mem hr_pos.le (sub_pos.mpr hr_lt).le (by ring)
    · have hin : ⟪‖x‖ • gradient h x, (u : E)⟫ = 0 := by
        rw [show ‖x‖ • gradient h x = 0 from hzero, inner_zero_left]
      rw [hg, real_inner_smul_left,
        inner_gradient_self_eq hK_diff hh_hom (sphere_val_ne_zero u)] at hin
      linarith [mul_pos hr_pos (lt_of_lt_of_le hr₀_pos (hm u (norm_eq_of_mem_sphere u)))]
  · rintro ⟨hy_int, hy_ne⟩
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
    set T : Set ℝ := {t : ℝ | 0 ≤ t ∧ t • y ∈ (K : Set E)}
    obtain ⟨M, hM_sub⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp K.isCompact.isBounded
    have hT_bdd : BddAbove T := ⟨M / ‖y‖, fun t ⟨ht0, hty⟩ ↦ by
      rw [le_div_iff₀ (norm_pos_iff.mpr hy_ne)]
      have hty_norm : ‖t • y‖ ≤ M := mem_closedBall_zero_iff.mp (hM_sub hty)
      rwa [norm_smul, Real.norm_of_nonneg ht0] at hty_norm⟩
    set t₀ : ℝ := sSup T
    have ht0_gt : 1 < t₀ := by
      have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      set ε : ℝ := δ / (2 * ‖y‖); have hε : 0 < ε := by positivity
      exact lt_of_lt_of_le (lt_add_of_pos_right 1 hε) (le_csSup hT_bdd (a := 1 + ε)
        ⟨by linarith, hδsub (by
          rw [mem_ball, dist_eq_norm, show (1 + ε) • y - y = ε • y by module, norm_smul,
            Real.norm_of_nonneg hε.le]; simp only [ε]; field_simp [hypos.ne']; linarith)⟩)
    have ht0_pos : 0 < t₀ := lt_trans zero_lt_one ht0_gt
    have ht0_mem : t₀ • y ∈ (K : Set E) :=
      ((isClosed_Ici.inter (K.isCompact.isClosed.preimage
        (continuous_id.smul continuous_const))).csSup_mem
        ⟨1, zero_le_one, by simpa using interior_subset hy_int⟩ hT_bdd).2
    have ht0_not_int : t₀ • y ∉ interior (K : Set E) := fun hint ↦ by
      obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
      have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      set s : ℝ := η / (2 * ‖y‖); have hs : 0 < s := by positivity
      have hmem : (t₀ + s) • y ∈ (K : Set E) := hη_sub (by
        rw [mem_ball, dist_eq_norm, show (t₀ + s) • y - t₀ • y = s • y by module, norm_smul,
          Real.norm_of_nonneg hs.le]; simp only [s]; field_simp [hypos.ne']; linarith)
      linarith [le_csSup hT_bdd ⟨by linarith, hmem⟩]
    have ht0_fr : t₀ • y ∈ frontier (K : Set E) :=
      ⟨K.isCompact.isClosed.closure_eq.symm ▸ ht0_mem, ht0_not_int⟩
    obtain ⟨u₀, _, ht0y_eq⟩ := hK.image_gradient_sphere_eq_frontier.symm ▸ ht0_fr
    have ht0y_eq' : gradient h (u₀ : E) = t₀ • y := ht0y_eq
    refine ⟨t₀⁻¹ • (u₀ : E),
      ⟨?_, smul_ne_zero (inv_ne_zero ht0_pos.ne') (sphere_val_ne_zero u₀)⟩, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0_pos.le),
        norm_eq_of_mem_sphere u₀, mul_one, inv_lt_one_iff₀]; exact Or.inr ht0_gt
    · dsimp only
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0_pos.le), norm_eq_of_mem_sphere u₀,
        mul_one, gradient_smul_of_pos hK_diff hh_hom (sphere_val_ne_zero u₀) (inv_pos.mpr ht0_pos),
        ht0y_eq', inv_smul_smul₀ ht0_pos.ne']

/-- **Radial inverse Gauss map change-of-variables formula**: for `1 ≤ n`, a `C²_+` convex body
`K` in `EuclideanSpace ℝ (Fin n)` with `0 ∈ interior K`, and any continuous function
`Φ : EuclideanSpace ℝ (Fin n) → ℝ` on `K`,
$$\int_K \Phi(x)\, dx = \int_0^1 r^{n-1} \int_{S^{n-1}}
  \Phi\bigl(r\, \nabla h_K(u)\bigr)\, h_K(u)\, \det\bigl(A[h_K](u)\bigr)\, d\sigma(u)\, dr.$$ -/
theorem IsC2Plus.setIntegral_eq_radial_sphere_integral {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContinuousOn Φ (K : Set (EuclideanSpace ℝ (Fin n)))) :
    ∫ x in (K : Set (EuclideanSpace ℝ (Fin n))), Φ x =
      ∫ r in Set.Ioo (0 : ℝ) 1, r ^ (n - 1) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Φ (r • gradient K.innerSupportFun (u : EuclideanSpace ℝ (Fin n))) *
            (K.innerSupportFun (u : EuclideanSpace ℝ (Fin n)) *
              LinearMap.det (tangentialHessian K.innerSupportFun (u : EuclideanSpace ℝ (Fin n))))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have : NeZero n := ⟨by omega⟩
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let h := K.innerSupportFun
  have hK_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E) := (isC2Plus_iff.mp hK).1
  have hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x := fun x _ hc ↦
    K.innerSupportFun_smul_of_nonneg x hc
  obtain ⟨r₀, hr₀_pos, _, hm⟩ := support_lower_bound_of_zero_mem_interior h0
  let H : E → E →L[ℝ] E := fun x ↦ fderiv ℝ (gradient h) x
  let F : E → E := fun x ↦ ‖x‖ • gradient h x
  let DF : E → E →L[ℝ] E := fun x ↦
    (innerSL ℝ (‖x‖⁻¹ • x)).smulRight (gradient h (‖x‖⁻¹ • x)) + H (‖x‖⁻¹ • x)
  let s : Set E := Metric.ball (0 : E) 1 \ {0}
  have hs_meas : MeasurableSet s := measurableSet_ball.diff (measurableSet_singleton 0)
  have hgrad_unit {x : E} (hx : x ≠ 0) : gradient h x = gradient h (‖x‖⁻¹ • x) := by
    conv_lhs => rw [← norm_smul_unitDir hx]
    exact gradient_smul_of_pos hK_diff hh_hom (sphere_val_ne_zero (unitDir hx))
      (norm_pos_iff.mpr hx)
  have hF_deriv (x : E) (hx : x ∈ s) : HasFDerivAt F (DF x) x := by
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx.2; set u : E := ‖x‖⁻¹ • x
    have hH_x : H x = ‖x‖⁻¹ • H u := by
      change fderiv ℝ (gradient h) x = _; conv_lhs => rw [← norm_smul_unitDir hx.2]
      exact fderiv_gradient_smul_of_pos hK_diff hh_hom (sphere_val_ne_zero (unitDir hx.2)) hp
    have hgrad_diff : DifferentiableAt ℝ (gradient h) x :=
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt).comp x
        (((hK_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx.2)).fderiv_right
          le_rfl).differentiableAt one_ne_zero)
    convert (hasFDerivAt_norm_hilbert hx.2).smul hgrad_diff.hasFDerivAt using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change ⟪u, v⟫ • gradient h u + H u v = ‖x‖ • H x v + (‖x‖⁻¹ * ⟪x, v⟫) • gradient h x
    rw [hgrad_unit hx.2, hH_x, smul_apply, smul_smul, mul_inv_cancel₀ hp.ne', one_smul, add_comm]
    congr 1; simp [u, real_inner_smul_left]
  have hDF_det {x : E} (hx : x ≠ 0) :
      |(DF x).det| = h (‖x‖⁻¹ • x) * LinearMap.det (tangentialHessian h (‖x‖⁻¹ • x)) := by
    let u := unitDir hx; have hu_ne := sphere_val_ne_zero u
    have hdet := det_smulRight_add_eq_inner_mul_det_orth (norm_eq_of_mem_sphere u)
      (gradient h u) (H u) (inner_fderiv_gradient_symm hK_diff hu_ne)
      (fderiv_gradient_self hK_diff hh_hom hu_ne)
    change |((innerSL ℝ (u : E)).smulRight (gradient h u) + H u).toLinearMap.det| = _
    rw [hdet, ← tangentialHessian_def, real_inner_comm (gradient h u) u,
      inner_gradient_self_eq hK_diff hh_hom hu_ne]
    exact abs_of_pos (mul_pos (lt_of_lt_of_le hr₀_pos (hm u (norm_eq_of_mem_sphere u)))
      (hK.det_tangentialHessian_pos u))
  have hF_inj : InjOn F s := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have r1_pos : 0 < ‖x₁‖ := norm_pos_iff.mpr hx₁.2
    have r2_pos : 0 < ‖x₂‖ := norm_pos_iff.mpr hx₂.2
    let u₁ := unitDir hx₁.2; let u₂ := unitDir hx₂.2
    have hF_eq : ‖x₁‖ • gradient h (u₁ : E) = ‖x₂‖ • gradient h (u₂ : E) := by
      simpa [F, u₁, u₂, unitDir, hgrad_unit hx₁.2, hgrad_unit hx₂.2] using heq
    have hle (a b : ℝ) (ha : 0 < a) (va vb : S)
        (he : a • gradient h (va : E) = b • gradient h (vb : E)) : b ≤ a := by
      have hin := congrArg (fun z ↦ ⟪z, (vb : E)⟫) he; simp only [real_inner_smul_left] at hin
      have hself := inner_gradient_self_eq hK_diff hh_hom (sphere_val_ne_zero vb)
      have hsub_le := inner_gradient_le_of_subadd hK_diff hh_hom K.innerSupportFun_add_le
        (sphere_val_ne_zero va) (vb : E)
      have hpos_b : 0 < h vb := lt_of_lt_of_le hr₀_pos (hm vb (norm_eq_of_mem_sphere vb)); nlinarith
    have hr_eq : ‖x₁‖ = ‖x₂‖ := le_antisymm
      (hle _ _ r2_pos u₂ u₁ hF_eq.symm) (hle _ _ r1_pos u₁ u₂ hF_eq)
    have hu_eq : (u₁ : E) = (u₂ : E) := hK.gradient_injOn_sphere
      (fun u hu ↦ lt_of_lt_of_le hr₀_pos (hm u hu)) (norm_eq_of_mem_sphere u₁)
      (norm_eq_of_mem_sphere u₂) (smul_right_injective E r1_pos.ne' (hr_eq ▸ hF_eq))
    rw [← norm_smul_unitDir hx₁.2, ← norm_smul_unitDir hx₂.2, hr_eq, hu_eq]
  have hK_ae : (interior (K : Set E) \ {0} : Set E) =ᵐ[volume] (K : Set E) := by
    have hdiff1 : volume ((K : Set E) \ interior (K : Set E)) = 0 :=
      measure_mono_null (Set.sdiff_subset_sdiff_left subset_closure)
        (K.convex.addHaar_frontier volume)
    exact ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr (sdiff_subset.trans interior_subset),
      measure_empty], measure_mono_null (fun x ⟨hxK, hxn⟩ ↦ by
        by_cases hx0 : x = 0; · exact Or.inr hx0
        exact Or.inl ⟨hxK, fun hxi ↦ hxn ⟨hxi, hx0⟩⟩)
      (measure_union_null hdiff1 (measure_singleton 0))⟩
  have hball_ae : (s : Set E) =ᵐ[volume] Metric.ball (0 : E) 1 :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton 0))
  have himg := radialMap_image hK h0
  have hΦ_int : IntegrableOn Φ (F '' s) volume :=
    (hΦ.integrableOn_compact K.isCompact).mono_set
      (himg.trans_subset (sdiff_subset.trans interior_subset))
  have hψ_int_s : IntegrableOn (fun x ↦ |(DF x).det| • Φ (F x)) s volume :=
    (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs_meas
      (fun x hx ↦ (hF_deriv x hx).hasFDerivWithinAt) hF_inj Φ).mp hΦ_int
  have hψ_int : IntegrableOn (fun x ↦ |(DF x).det| • Φ (F x)) (Metric.ball (0 : E) 1) volume := by
    rwa [IntegrableOn, ← Measure.restrict_congr_set hball_ae]
  calc ∫ x in (K : Set E), Φ x
      = ∫ x in F '' s, Φ x := by rw [himg, Measure.restrict_congr_set hK_ae]
    _ = ∫ x in s, |(DF x).det| • Φ (F x) :=
        MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hs_meas
          (fun x hx ↦ (hF_deriv x hx).hasFDerivWithinAt) hF_inj Φ
    _ = ∫ x in Metric.ball (0 : E) 1, |(DF x).det| • Φ (F x) := by
        rw [Measure.restrict_congr_set hball_ae]
    _ = ∫ r in Set.Ioo (0 : ℝ) 1, r ^ (n - 1) *
          ∫ u : S, Φ (r • gradient h (u : E)) *
            (h (u : E) * LinearMap.det (tangentialHessian h (u : E)))
          ∂(volume : Measure E).toSphere := by
        rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hψ_int, finrank_euclideanSpace_fin]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        rw [smul_eq_mul]; congr 1
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        have hru_ne : r • (u : E) ≠ 0 := smul_ne_zero hr.1.ne' (sphere_val_ne_zero u)
        have hru_unit : ‖r • (u : E)‖⁻¹ • (r • (u : E)) = (u : E) := by
          rw [norm_smul, Real.norm_of_nonneg hr.1.le, norm_eq_of_mem_sphere u, mul_one,
            inv_smul_smul₀ hr.1.ne']
        have hF_ru : F (r • (u : E)) = r • gradient h (u : E) := by
          dsimp only [F]
          rw [norm_smul, Real.norm_of_nonneg hr.1.le, norm_eq_of_mem_sphere u, mul_one,
            gradient_smul_of_pos hK_diff hh_hom (sphere_val_ne_zero u) hr.1]
        dsimp only
        rw [hDF_det hru_ne, hru_unit, hF_ru, smul_eq_mul, mul_comm]

/-- **Scalar radial centroid / first-moment identity**: for `1 ≤ n`, a `C²_+` convex body `K` in
`EuclideanSpace ℝ (Fin n)` with `0 ∈ interior K`, and any `w : EuclideanSpace ℝ (Fin n)`,
$$\int_{S^{n-1}} \langle \nabla h_K(u), w \rangle\, h_K(u)\, \det\bigl(A[h_K](u)\bigr)\,
  d\sigma(u) = (n + 1) \int_K \langle x, w \rangle\, dx.$$ -/
theorem IsC2Plus.integral_inner_gradient_coneVolume_eq {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (w : EuclideanSpace ℝ (Fin n)) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ⟪gradient K.innerSupportFun (u : EuclideanSpace ℝ (Fin n)), w⟫ *
          (K.innerSupportFun (u : EuclideanSpace ℝ (Fin n)) *
            LinearMap.det (tangentialHessian K.innerSupportFun (u : EuclideanSpace ℝ (Fin n))))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ((n + 1 : ℕ) : ℝ) * ∫ x in (K : Set (EuclideanSpace ℝ (Fin n))), ⟪x, w⟫ := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  let wgt (u : S) : ℝ :=
    K.innerSupportFun u.val * LinearMap.det (tangentialHessian K.innerSupportFun u.val)
  have hcov := hK.setIntegral_eq_radial_sphere_integral hn h0
    (Φ := fun x ↦ ⟪x, w⟫) (continuous_id.inner continuous_const).continuousOn
  set I : ℝ := ∫ u : S, ⟪gradient K.innerSupportFun u.val, w⟫ * wgt u ∂σ
  have hinner (r : ℝ) (_hr : r ∈ Set.Ioo (0 : ℝ) 1) :
      r ^ (n - 1) * (∫ u : S, ⟪r • gradient K.innerSupportFun u.val, w⟫ * wgt u ∂σ) =
          r ^ n * I := by
    have hmul : (∫ u : S, ⟪r • gradient K.innerSupportFun u.val, w⟫ * wgt u ∂σ) = r * I := by
      rw [show (fun u : S ↦ ⟪r • gradient K.innerSupportFun u.val, w⟫ * wgt u) =
          fun u : S ↦ r * (⟪gradient K.innerSupportFun u.val, w⟫ * wgt u) from
          funext fun _ ↦ by rw [real_inner_smul_left, mul_assoc],
        integral_const_mul]
    rw [hmul, ← mul_assoc, ← pow_succ, show n - 1 + 1 = n by omega]
  have hpow : ∫ r in Set.Ioo (0 : ℝ) 1, r ^ n = (((n + 1 : ℕ) : ℝ))⁻¹ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, one_div, Nat.cast_add_one]
  rw [hcov, setIntegral_congr_fun measurableSet_Ioo hinner, integral_mul_const, hpow,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]

/-- **Bochner vector radial centroid / first-moment identity**: for `1 ≤ n` and a `C²_+` convex
body `K` in `EuclideanSpace ℝ (Fin n)` with `0 ∈ interior K`,
$$\int_{S^{n-1}} \bigl(h_K(u)\, \det(A[h_K](u))\bigr) \nabla h_K(u)\, d\sigma(u) =
  (n + 1) \int_K x\, dx.$$ -/
theorem IsC2Plus.integral_gradient_coneVolume_eq {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (K.innerSupportFun (u : EuclideanSpace ℝ (Fin n)) *
          LinearMap.det (tangentialHessian K.innerSupportFun (u : EuclideanSpace ℝ (Fin n)))) •
          gradient K.innerSupportFun (u : EuclideanSpace ℝ (Fin n))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ((n + 1 : ℕ) : ℝ) • ∫ x in (K : Set (EuclideanSpace ℝ (Fin n))), x := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hK_diff : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E) := (isC2Plus_iff.mp hK).1
  have hfderiv_c1 : ContDiffOn ℝ 1 (fderiv ℝ K.innerSupportFun) ({0}ᶜ : Set E) := fun _ hx ↦
    ((hK_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).fderiv_right
      le_rfl).contDiffWithinAt
  have hgrad_cont : Continuous (fun u : S ↦ gradient K.innerSupportFun (u : E)) :=
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      hfderiv_c1).continuousOn.comp_continuous continuous_subtypeVal sphere_val_ne_zero
  have hsupp_cont : Continuous (fun u : S ↦ K.innerSupportFun (u : E)) :=
    hK_diff.continuousOn.comp_continuous continuous_subtypeVal sphere_val_ne_zero
  have hdet_cont : Continuous (fun u : S ↦
      LinearMap.det (tangentialHessian K.innerSupportFun (u : E))) := by
    have hmd := continuous_mixedDiscriminant_tangentialHessian hn
      (F := fun _ : Fin (n - 1) ↦ K.innerSupportFun) (fun _ ↦ hK_diff)
      (fun _ x c hc ↦ K.innerSupportFun_smul_of_nonneg x hc)
    simpa only [LinearMap.mixedDiscriminant_const] using hmd
  have hint_lhs : Integrable (fun u : S ↦
      (K.innerSupportFun (u : E) *
        LinearMap.det (tangentialHessian K.innerSupportFun (u : E))) •
        gradient K.innerSupportFun (u : E)) (volume : Measure E).toSphere :=
    ((hsupp_cont.mul hdet_cont).smul hgrad_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_rhs : IntegrableOn (fun x : E ↦ x) (K : Set E) volume :=
    continuousOn_id.integrableOn_compact K.isCompact
  refine ext_inner_left ℝ fun w ↦ ?_
  rw [real_inner_smul_right, ← innerSL_apply_apply ℝ w, ← (innerSL ℝ w).integral_comp_comm hint_lhs,
    ← innerSL_apply_apply ℝ w, ← (innerSL ℝ w).integral_comp_comm hint_rhs]
  have hlhs : (∫ u : S, (innerSL ℝ w) ((K.innerSupportFun (u : E) *
        LinearMap.det (tangentialHessian K.innerSupportFun (u : E))) •
        gradient K.innerSupportFun (u : E)) ∂(volume : Measure E).toSphere) =
      ∫ u : S, ⟪gradient K.innerSupportFun (u : E), w⟫ *
        (K.innerSupportFun (u : E) *
          LinearMap.det (tangentialHessian K.innerSupportFun (u : E)))
        ∂(volume : Measure E).toSphere :=
    integral_congr_ae (ae_of_all _ fun u ↦ by
      simp only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm w, mul_comm])
  have hrhs : (∫ x in (K : Set E), (innerSL ℝ w) x) = ∫ x in (K : Set E), ⟪x, w⟫ :=
    setIntegral_congr_fun K.isCompact.measurableSet fun x _ ↦ by
      simp only [innerSL_apply_apply, real_inner_comm w]
  rw [hlhs, hrhs]
  exact hK.integral_inner_gradient_coneVolume_eq hn h0 w

end RadialGaussAndCentroid

/-! ### Section 4: Concrete `[Nontrivial]` planar witnesses -/

section Witnesses

private lemma setIntegral_closedUnitBall_id_eq_zero (n : ℕ) :
    ∫ x in (closedUnitBall (EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n))), x =
      0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · let B := closedUnitBall (EuclideanSpace ℝ (Fin n))
    have h := (isC2Plus_closedUnitBall n).integral_gradient_coneVolume_eq hn
      (zero_mem_interior_of_coe_eq_closedBall coe_closedUnitBall)
    have hgrad (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        ((closedUnitBall (EuclideanSpace ℝ (Fin n))).innerSupportFun
            (u : EuclideanSpace ℝ (Fin n)) *
          LinearMap.det (tangentialHessian
            (closedUnitBall (EuclideanSpace ℝ (Fin n))).innerSupportFun
            (u : EuclideanSpace ℝ (Fin n)))) •
          gradient (closedUnitBall (EuclideanSpace ℝ (Fin n))).innerSupportFun
            (u : EuclideanSpace ℝ (Fin n)) =
          (u : EuclideanSpace ℝ (Fin n)) := by
      have hatt : ⟪(u : EuclideanSpace ℝ (Fin n)), (u : EuclideanSpace ℝ (Fin n))⟫ =
          B.innerSupportFun (u : EuclideanSpace ℝ (Fin n)) := by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow,
          innerSupportFun_closedUnitBall, norm_eq_of_mem_sphere u]
      have hg : gradient B.innerSupportFun (u : EuclideanSpace ℝ (Fin n)) = u.val :=
        (unique_attainment_of_contDiffOn (isC2Plus_iff.mp (isC2Plus_closedUnitBall n)).1
          (sphere_val_ne_zero u) (fun v ↦ by
            rw [innerSupportFun_closedUnitBall]
            exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans_eq
              (by rw [norm_eq_of_mem_sphere u, one_mul]))) hatt).symm
      rw [innerSupportFun_closedUnitBall, norm_eq_of_mem_sphere u, tangentialHessian_closedUnitBall,
        LinearMap.det_id, mul_one, one_smul, hg]
    simp_rw [hgrad, ← mixedAreaMeasure_unitBall hn, integral_coe_mixedAreaMeasure_eq_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

/-- Concrete zero-moment witness: for `1 ≤ n` (in particular `n = 2`), the radial cone-volume
gradient moment of the origin-centered Euclidean unit ball
`closedUnitBall (EuclideanSpace ℝ (Fin n))` vanishes. -/
theorem integral_gradient_coneVolume_unitBall_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((closedUnitBall (EuclideanSpace ℝ (Fin n))).innerSupportFun
            (u : EuclideanSpace ℝ (Fin n)) *
          LinearMap.det (tangentialHessian
            (closedUnitBall (EuclideanSpace ℝ (Fin n))).innerSupportFun
            (u : EuclideanSpace ℝ (Fin n)))) •
          gradient (closedUnitBall (EuclideanSpace ℝ (Fin n))).innerSupportFun
            (u : EuclideanSpace ℝ (Fin n))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := by
  rw [(isC2Plus_closedUnitBall n).integral_gradient_coneVolume_eq hn
      (zero_mem_interior_of_coe_eq_closedBall coe_closedUnitBall),
    setIntegral_closedUnitBall_id_eq_zero, smul_zero]

/-- Concrete shifted-ball moment formula: for `1 ≤ n` and any shift `v : EuclideanSpace ℝ (Fin n)`
with `‖v‖ < 1` (so `0 ∈ interior (v +ᵥ closedUnitBall (EuclideanSpace ℝ (Fin n)))`), the radial
cone-volume gradient moment of `v +ᵥ closedUnitBall (EuclideanSpace ℝ (Fin n))` equals
`((n + 1 : ℕ) : ℝ) • (unitBallVol n • v)`. -/
theorem integral_gradient_coneVolume_vadd_unitBall_eq {n : ℕ} (hn : 1 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ < 1) :
    let K := v +ᵥ closedUnitBall (EuclideanSpace ℝ (Fin n))
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (K.innerSupportFun (u : EuclideanSpace ℝ (Fin n)) *
          LinearMap.det (tangentialHessian K.innerSupportFun (u : EuclideanSpace ℝ (Fin n)))) •
          gradient K.innerSupportFun (u : EuclideanSpace ℝ (Fin n))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ((n + 1 : ℕ) : ℝ) • (unitBallVol n • v) := by
  intro K
  let B := closedUnitBall (EuclideanSpace ℝ (Fin n))
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 (sub_pos.mpr hv)) fun y hy ↦ ?_
    rw [coe_vadd, coe_closedUnitBall, Set.mem_vadd_set]
    refine ⟨y - v, ?_, add_sub_cancel v y⟩
    rw [mem_closedBall_zero_iff] at hy ⊢
    calc ‖y - v‖ ≤ ‖y‖ + ‖v‖ := norm_sub_le y v
      _ ≤ (1 - ‖v‖) + ‖v‖ := add_le_add hy le_rfl
      _ = 1 := sub_add_cancel 1 ‖v‖
  rw [((isC2Plus_closedUnitBall n).vadd v).integral_gradient_coneVolume_eq hn h0]
  congr 1
  rw [coe_vadd]
  let hvadd : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) := Homeomorph.vadd v
  have hmp : MeasurePreserving hvadd
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    measurePreserving_vadd v volume
  have hemb := hvadd.measurableEmbedding
  have himg : hvadd '' (B : Set (EuclideanSpace ℝ (Fin n))) =
      v +ᵥ (B : Set (EuclideanSpace ℝ (Fin n))) := by
    ext z; simp [hvadd, Set.mem_vadd_set_iff_neg_vadd_mem]
  have hcov : ∫ x in v +ᵥ (B : Set (EuclideanSpace ℝ (Fin n))), x =
      ∫ y in (B : Set (EuclideanSpace ℝ (Fin n))), (v + y) := by
    rw [← himg]
    conv_lhs => rw [← hmp.map_eq]
    rw [hemb.setIntegral_map, hvadd.injective.preimage_image]
    rfl
  have hint_id : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ y)
      (B : Set (EuclideanSpace ℝ (Fin n))) volume :=
    continuousOn_id.integrableOn_compact B.isCompact
  have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ v)
      (B : Set (EuclideanSpace ℝ (Fin n))) volume :=
    continuousOn_const.integrableOn_compact B.isCompact
  rw [hcov, integral_add hint_c hint_id, setIntegral_const, volume_real_closedUnitBall_eq,
    setIntegral_closedUnitBall_id_eq_zero, add_zero]

/-- Concrete `[Nontrivial]` planar comparison witness: on `EuclideanSpace ℝ (Fin 2)`, the shifted
disk `((1 / 2 : ℝ) • EuclideanSpace.single 0 1) +ᵥ closedUnitBall (EuclideanSpace ℝ (Fin 2))`
(`‖v‖ = 1 / 2 < 1`) has non-zero radial cone-volume centroid moment
`((3 / 2 : ℝ) * Real.pi) • EuclideanSpace.single 0 1 ≠ 0`, whereas
`closedUnitBall (EuclideanSpace ℝ (Fin 2))` has moment `0`. -/
theorem integral_gradient_coneVolume_vadd_unitBall_two_ne_zero :
    let v : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
    let B : ConvexBody (EuclideanSpace ℝ (Fin 2)) := closedUnitBall (EuclideanSpace ℝ (Fin 2))
    let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := v +ᵥ B
    ‖v‖ < 1 ∧
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (K.innerSupportFun (u : EuclideanSpace ℝ (Fin 2)) *
            LinearMap.det (tangentialHessian K.innerSupportFun (u : EuclideanSpace ℝ (Fin 2)))) •
            gradient K.innerSupportFun (u : EuclideanSpace ℝ (Fin 2))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) =
        ((3 / 2 : ℝ) * Real.pi) • EuclideanSpace.single 0 1 ∧
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (K.innerSupportFun (u : EuclideanSpace ℝ (Fin 2)) *
            LinearMap.det (tangentialHessian K.innerSupportFun (u : EuclideanSpace ℝ (Fin 2)))) •
            gradient K.innerSupportFun (u : EuclideanSpace ℝ (Fin 2))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) ≠ 0 ∧
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (B.innerSupportFun (u : EuclideanSpace ℝ (Fin 2)) *
            LinearMap.det (tangentialHessian B.innerSupportFun
              (u : EuclideanSpace ℝ (Fin 2)))) •
            gradient B.innerSupportFun (u : EuclideanSpace ℝ (Fin 2))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) = 0 := by
  intro v B K
  have hv_norm : ‖v‖ < 1 := by
    simp only [v, norm_smul, PiLp.norm_single, norm_one, mul_one]; norm_num
  have hval : (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (K.innerSupportFun (u : EuclideanSpace ℝ (Fin 2)) *
          LinearMap.det (tangentialHessian K.innerSupportFun (u : EuclideanSpace ℝ (Fin 2)))) •
          gradient K.innerSupportFun (u : EuclideanSpace ℝ (Fin 2))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) =
      ((3 / 2 : ℝ) * Real.pi) • EuclideanSpace.single 0 1 := by
    rw [integral_gradient_coneVolume_vadd_unitBall_eq (by decide : 1 ≤ 2) hv_norm, unitBallVol_two]
    dsimp only [v]
    rw [smul_smul, smul_smul]; congr 1; norm_num; ring
  refine ⟨hv_norm, hval, ?_, integral_gradient_coneVolume_unitBall_eq_zero (by decide : 1 ≤ 2)⟩
  rw [hval]
  refine smul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) fun h0 ↦ ?_
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
  simp at h1

private lemma two_mul_X_mem_harmonicSubmodule_fin_two :
    (MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ∈
      MvPolynomial.harmonicSubmodule (Fin 2) ℝ 2 := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff]
  refine ⟨?_, ?_⟩
  · simpa using ((MvPolynomial.isHomogeneous_C (Fin 2) (2 : ℝ)).mul
      (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2))).mul
      (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2))
  · rw [MvPolynomial.laplacian_apply, Fin.sum_univ_two]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [MvPolynomial.pderiv_X_of_ne h01, MvPolynomial.pderiv_X_of_ne h10]

private def harmSubSqTwo : homogC2Submodule 2 :=
  ⟨MvPolynomial.homogPolyExt 2 (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2),
    mem_homogC2Submodule_iff.mpr ⟨MvPolynomial.contDiffOn_homogPolyExt 2 _,
      fun x _ hc ↦ MvPolynomial.homogPolyExt_smul_of_nonneg
        (MvPolynomial.mem_harmonicSubmodule_iff.mp
          MvPolynomial.sub_sq_mem_harmonicSubmodule_fin_two).1 x hc⟩⟩

private def harmProdXYTwo : homogC2Submodule 2 :=
  ⟨MvPolynomial.homogPolyExt 2 (MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1),
    mem_homogC2Submodule_iff.mpr ⟨MvPolynomial.contDiffOn_homogPolyExt 2 _,
      fun x _ hc ↦ MvPolynomial.homogPolyExt_smul_of_nonneg
        (MvPolynomial.mem_harmonicSubmodule_iff.mp
          two_mul_X_mem_harmonicSubmodule_fin_two).1 x hc⟩⟩

private def orthoRefl2 (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![a * x 0 + b * x 1, b * x 0 - a * x 1]
  have hf_inv : ∀ x, f (f x) = x := fun x ↦ by
    ext i; fin_cases i
    · simp [f]; linear_combination (x 0) * hab
    · simp [f]; linear_combination (x 1) * hab
  { toLinearEquiv :=
      { toFun := f
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [f] <;> ring
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [f] <;> ring
        invFun := f
        left_inv := hf_inv
        right_inv := hf_inv }
    norm_map' := fun x ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp [f]
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * hab }

private lemma orthoRefl2_zero (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (x : EuclideanSpace ℝ (Fin 2)) : orthoRefl2 a b hab x 0 = a * x 0 + b * x 1 := rfl

private lemma orthoRefl2_one (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (x : EuclideanSpace ℝ (Fin 2)) : orthoRefl2 a b hab x 1 = b * x 0 - a * x 1 := rfl

private lemma harmonic_quad_eval_fin_two :
    let U : homogC2Submodule 2 :=
      ⟨(closedUnitBall (EuclideanSpace ℝ (Fin 2))).innerSupportFun,
        unitBall_innerSupportFun_mem_homogC2Submodule 2⟩
    mixedC2BilinForm (le_refl 2) Fin.elim0 U U = Real.pi ∧
      mixedC2BilinForm (le_refl 2) Fin.elim0 harmSubSqTwo harmSubSqTwo =
        -(3 / 2 : ℝ) * Real.pi ∧
      mixedC2BilinForm (le_refl 2) Fin.elim0 harmProdXYTwo harmProdXYTwo =
        -(3 / 2 : ℝ) * Real.pi ∧
      mixedC2BilinForm (le_refl 2) Fin.elim0 harmSubSqTwo harmProdXYTwo = 0 ∧
      mixedC2BilinForm (le_refl 2) Fin.elim0 harmSubSqTwo U = 0 := by
  intro U
  let E := EuclideanSpace ℝ (Fin 2)
  let S := Metric.sphere (0 : E) 1
  let σ : Measure S := (volume : Measure E).toSphere
  let p₁ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2
  let p₂ : MvPolynomial (Fin 2) ℝ := MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1
  have hUU : mixedC2BilinForm (le_refl 2) Fin.elim0 U U = Real.pi := by
    rw [mixedC2BilinForm_apply_innerSupportFun (le_refl 2) Fin.elim0
        (isC2Plus_closedUnitBall 2) (isC2Plus_closedUnitBall 2),
      show afTuple (closedUnitBall E) (closedUnitBall E) Fin.elim0 =
          fun _ : Fin 2 ↦ closedUnitBall E from
        funext fun r ↦ by
          rcases r with ⟨_ | _ | m, hm⟩
          · exact afTuple_zero (le_refl 2) _ _ _
          · exact afTuple_one (le_refl 2) _ _ _
          · omega,
      mixedVolume_closedUnitBall_fin_two]
  have hσ_univ : ∫ _ : S, (1 : ℝ) ∂σ = 2 * Real.pi := by
    have h1 := mixedC2BilinForm_eq_integral_of_isC2Plus (le_refl 2) (A := Fin.elim0)
      (fun r ↦ Fin.elim0 r) U U
    rw [hUU] at h1
    have hint : (∫ u : S, U.val u.val * LinearMap.mixedDiscriminant (fun j ↦
        let idx := finCongr (finrank_orth_span_sphere (by decide : 1 ≤ 2) u) j
        if h0 : idx.val = 0 then tangentialHessian U.val u.val
        else tangentialHessian (Fin.elim0 ⟨idx.val - 1, by omega⟩ : ConvexBody E).innerSupportFun
          u.val) ∂σ) = ∫ _ : S, (1 : ℝ) ∂σ := by
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      have hidx (j : Fin (Module.finrank ℝ (ℝ ∙ u.val)ᗮ)) :
          (finCongr (finrank_orth_span_sphere (by decide : 1 ≤ 2) u) j).val = 0 := by
        have := (finCongr (finrank_orth_span_sphere (by decide : 1 ≤ 2) u) j).isLt; omega
      dsimp only [U]
      simp only [hidx, ↓reduceDIte, tangentialHessian_closedUnitBall u,
        LinearMap.mixedDiscriminant_id, innerSupportFun_closedUnitBall, norm_eq_of_mem_sphere u,
        mul_one]
    rw [hint] at h1; linarith
  have heval_harm (X Y : homogC2Submodule 2) (q : MvPolynomial (Fin 2) ℝ)
      (hq : q ∈ MvPolynomial.harmonicSubmodule (Fin 2) ℝ 2)
      (hYq : Y.val = MvPolynomial.homogPolyExt 2 q) :
      mixedC2BilinForm (le_refl 2) Fin.elim0 X Y =
        -(3 / 2 : ℝ) * ∫ u : S, X.val u.val * MvPolynomial.sphereEval q u ∂σ := by
    rw [mixedC2BilinForm_eq_integral_of_isC2Plus (le_refl 2) (A := Fin.elim0)
      (fun r ↦ Fin.elim0 r)]
    have hcongr : (∫ u : S, X.val u.val * LinearMap.mixedDiscriminant (fun j ↦
          let idx := finCongr (finrank_orth_span_sphere (by decide : 1 ≤ 2) u) j
          if h0 : idx.val = 0 then tangentialHessian Y.val u.val
          else tangentialHessian (Fin.elim0 ⟨idx.val - 1, by omega⟩ : ConvexBody E).innerSupportFun
            u.val) ∂σ) =
        ∫ u : S, (-3 : ℝ) * (X.val u.val * MvPolynomial.sphereEval q u) ∂σ := by
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      have hmd := MvPolynomial.mixedDiscriminant_tangentialHessian_homogPolyExt (le_refl 2) hq u
      have hfin : Module.finrank ℝ (ℝ ∙ u.val)ᗮ = 1 :=
        finrank_orth_span_sphere (by decide : 1 ≤ 2) u
      have hfun : (fun j : Fin (Module.finrank ℝ (ℝ ∙ u.val)ᗮ) ↦
          let idx := finCongr (finrank_orth_span_sphere (by decide : 1 ≤ 2) u) j
          if h0 : idx.val = 0 then tangentialHessian Y.val u.val
          else tangentialHessian (Fin.elim0 ⟨idx.val - 1, by omega⟩ : ConvexBody E).innerSupportFun
            u.val) =
          fun j ↦ if j.val = 0 then tangentialHessian (MvPolynomial.homogPolyExt 2 q) u.val
            else LinearMap.id := by
        funext j
        have hj0 : j.val = 0 := by have := j.isLt; omega
        simp [hj0, hYq]
      dsimp only
      rw [hfun, hmd]; norm_num; ring
    rw [hcongr, integral_const_mul]; ring
  have hp1_u (u : S) : MvPolynomial.sphereEval p₁ u = u.val 0 ^ 2 - u.val 1 ^ 2 := by
    simp [p₁, MvPolynomial.sphereEval_apply]
  have hp2_u (u : S) : MvPolynomial.sphereEval p₂ u = 2 * u.val 0 * u.val 1 := by
    simp [p₂, MvPolynomial.sphereEval_apply, mul_assoc]
  have hiso_int (L : E ≃ₗᵢ[ℝ] E) (f : S → ℝ) (hf : Continuous f) :
      ∫ u : S, f ⟨L u.val, mem_sphere_zero_iff_norm.mpr
        (by rw [L.norm_map, norm_eq_of_mem_sphere u])⟩ ∂σ = ∫ u : S, f u ∂σ := by
    let g : S → S := fun u ↦ ⟨L u.val, mem_sphere_zero_iff_norm.mpr
      (by rw [L.norm_map, norm_eq_of_mem_sphere u])⟩
    have hg_meas : Measurable g :=
      (L.continuous.comp continuous_subtypeVal).measurable.subtype_mk
    have hmap : Measure.map g σ = σ := by
      have hm := L.map_toSphere (μ := (volume : Measure E))
      rw [L.measurePreserving.map_eq] at hm; exact hm
    calc ∫ u : S, f (g u) ∂σ = ∫ v : S, f v ∂(Measure.map g σ) :=
          (integral_map hg_meas.aemeasurable hf.aestronglyMeasurable).symm
      _ = ∫ u : S, f u ∂σ := by rw [hmap]
  let reflY := orthoRefl2 1 0 (by norm_num)
  let swapXY := orthoRefl2 0 1 (by norm_num)
  have h45_sq : (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let rot45 := orthoRefl2 (1 / Real.sqrt 2) (1 / Real.sqrt 2) h45_sq
  have hcont_mul (X : homogC2Submodule 2) (q : MvPolynomial (Fin 2) ℝ) :
      Continuous (fun u : S ↦ X.val u.val * MvPolynomial.sphereEval q u) :=
    Continuous.mul (f := fun u : S ↦ X.val u.val) (g := fun u : S ↦ MvPolynomial.sphereEval q u)
      (continuous_homogC2_sphere X) (MvPolynomial.sphereEval q).continuous
  have hFG : mixedC2BilinForm (le_refl 2) Fin.elim0 harmSubSqTwo harmProdXYTwo = 0 := by
    rw [heval_harm harmSubSqTwo harmProdXYTwo p₂ two_mul_X_mem_harmonicSubmodule_fin_two rfl]
    have hinv := hiso_int reflY _ (hcont_mul harmSubSqTwo p₂)
    have hneg : (∫ u : S, harmSubSqTwo.val (reflY u.val) *
        MvPolynomial.sphereEval p₂ ⟨reflY u.val, mem_sphere_zero_iff_norm.mpr
          (by rw [reflY.norm_map, norm_eq_of_mem_sphere u])⟩ ∂σ) =
        -(∫ u : S, harmSubSqTwo.val u.val * MvPolynomial.sphereEval p₂ u ∂σ) := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      have hu' : ‖reflY u.val‖ = 1 := by rw [reflY.norm_map, norm_eq_of_mem_sphere u]
      change MvPolynomial.homogPolyExt 2 p₁ (reflY u.val) * _ =
        -(MvPolynomial.homogPolyExt 2 p₁ u.val * _)
      rw [MvPolynomial.homogPolyExt_sphere 2 p₁ ⟨reflY u.val, mem_sphere_zero_iff_norm.mpr hu'⟩,
        MvPolynomial.homogPolyExt_sphere 2 p₁ u]
      simp only [hp1_u, hp2_u, reflY, orthoRefl2_zero, orthoRefl2_one]; ring
    dsimp only at hinv; rw [hneg] at hinv
    have h0 : ∫ u : S, harmSubSqTwo.val u.val * MvPolynomial.sphereEval p₂ u ∂σ = 0 := by linarith
    rw [h0, mul_zero]
  have hFU : mixedC2BilinForm (le_refl 2) Fin.elim0 harmSubSqTwo U = 0 := by
    rw [(mixedC2BilinForm_isSymm (le_refl 2) Fin.elim0).eq harmSubSqTwo U,
      heval_harm U harmSubSqTwo p₁ MvPolynomial.sub_sq_mem_harmonicSubmodule_fin_two rfl]
    have hinv := hiso_int swapXY _ (hcont_mul U p₁)
    have hneg : (∫ u : S, U.val (swapXY u.val) *
        MvPolynomial.sphereEval p₁ ⟨swapXY u.val, mem_sphere_zero_iff_norm.mpr
          (by rw [swapXY.norm_map, norm_eq_of_mem_sphere u])⟩ ∂σ) =
        -(∫ u : S, U.val u.val * MvPolynomial.sphereEval p₁ u ∂σ) := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      simp only [U, innerSupportFun_closedUnitBall, LinearIsometryEquiv.norm_map,
        norm_eq_of_mem_sphere u, one_mul, hp1_u, swapXY, orthoRefl2_zero, orthoRefl2_one]
      ring
    dsimp only at hinv; rw [hneg] at hinv
    have h0 : ∫ u : S, U.val u.val * MvPolynomial.sphereEval p₁ u ∂σ = 0 := by linarith
    rw [h0, mul_zero]
  have hint_sq_eq : (∫ u : S, harmSubSqTwo.val u.val * MvPolynomial.sphereEval p₁ u ∂σ) =
      ∫ u : S, harmProdXYTwo.val u.val * MvPolynomial.sphereEval p₂ u ∂σ := by
    rw [← hiso_int rot45 _ (hcont_mul harmSubSqTwo p₁)]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hu' : ‖rot45 u.val‖ = 1 := by rw [rot45.norm_map, norm_eq_of_mem_sphere u]
    have hrot_eval : (rot45 u.val 0) ^ 2 - (rot45 u.val 1) ^ 2 = 2 * u.val 0 * u.val 1 := by
      rw [orthoRefl2_zero, orthoRefl2_one]
      calc (1 / Real.sqrt 2 * u.val 0 + 1 / Real.sqrt 2 * u.val 1) ^ 2 -
            (1 / Real.sqrt 2 * u.val 0 - 1 / Real.sqrt 2 * u.val 1) ^ 2
          = 4 * (1 / Real.sqrt 2) ^ 2 * u.val 0 * u.val 1 := by ring
        _ = 2 * u.val 0 * u.val 1 := by rw [div_pow, one_pow, hsq2]; ring
    dsimp only
    change MvPolynomial.homogPolyExt 2 p₁ (rot45 u.val) * _ =
      MvPolynomial.homogPolyExt 2 p₂ u.val * _
    rw [MvPolynomial.homogPolyExt_sphere 2 p₁ ⟨rot45 u.val, mem_sphere_zero_iff_norm.mpr hu'⟩,
      MvPolynomial.homogPolyExt_sphere 2 p₂ u]
    simp only [hp1_u, hp2_u, hrot_eval]
  have hint_sum : (∫ u : S, harmSubSqTwo.val u.val * MvPolynomial.sphereEval p₁ u ∂σ) +
      (∫ u : S, harmProdXYTwo.val u.val * MvPolynomial.sphereEval p₂ u ∂σ) = 2 * Real.pi := by
    rw [← integral_add (continuous_integrable_toSphere (hcont_mul harmSubSqTwo p₁))
      (continuous_integrable_toSphere (hcont_mul harmProdXYTwo p₂)), ← hσ_univ]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have hu1 : u.val 0 ^ 2 + u.val 1 ^ 2 = 1 := by
      have hn2 := norm_eq_of_mem_sphere u
      have hsq : ‖u.val‖ ^ 2 = u.val 0 ^ 2 + u.val 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      rw [hn2, one_pow] at hsq; exact hsq.symm
    dsimp only
    change MvPolynomial.homogPolyExt 2 p₁ u.val * MvPolynomial.sphereEval p₁ u +
      MvPolynomial.homogPolyExt 2 p₂ u.val * MvPolynomial.sphereEval p₂ u = 1
    rw [MvPolynomial.homogPolyExt_sphere, MvPolynomial.homogPolyExt_sphere, hp1_u, hp2_u]
    calc (u.val 0 ^ 2 - u.val 1 ^ 2) * (u.val 0 ^ 2 - u.val 1 ^ 2) +
          (2 * u.val 0 * u.val 1) * (2 * u.val 0 * u.val 1)
        = (u.val 0 ^ 2 + u.val 1 ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hu1, one_pow]
  have hint_F : ∫ u : S, harmSubSqTwo.val u.val * MvPolynomial.sphereEval p₁ u ∂σ = Real.pi := by
    linarith
  have hint_G : ∫ u : S, harmProdXYTwo.val u.val * MvPolynomial.sphereEval p₂ u ∂σ = Real.pi := by
    linarith
  refine ⟨hUU, ?_, ?_, hFG, hFU⟩
  · rw [heval_harm harmSubSqTwo harmSubSqTwo p₁ MvPolynomial.sub_sq_mem_harmonicSubmodule_fin_two
      rfl, hint_F]
  · rw [heval_harm harmProdXYTwo harmProdXYTwo p₂ two_mul_X_mem_harmonicSubmodule_fin_two rfl,
      hint_G]

/-- Concrete `[Nontrivial]` strict reversed Cauchy–Schwarz witness on `homogC2Submodule 2`:
there exist `F, G : homogC2Submodule 2` with `0 ≤ mixedC2BilinForm (le_refl 2) Fin.elim0 G G` and
strict inequality `mixedC2BilinForm F F * mixedC2BilinForm G G < (mixedC2BilinForm F G) ^ 2`. -/
theorem exists_mixedC2BilinForm_mul_self_lt_sq_fin_two :
    ∃ F G : homogC2Submodule 2,
      0 ≤ mixedC2BilinForm (le_refl 2) Fin.elim0 G G ∧
        mixedC2BilinForm (le_refl 2) Fin.elim0 F F *
          mixedC2BilinForm (le_refl 2) Fin.elim0 G G <
        (mixedC2BilinForm (le_refl 2) Fin.elim0 F G) ^ 2 := by
  obtain ⟨hUU, hFF, _, _, hFU⟩ := harmonic_quad_eval_fin_two
  refine ⟨harmSubSqTwo,
    ⟨(closedUnitBall (EuclideanSpace ℝ (Fin 2))).innerSupportFun,
      unitBall_innerSupportFun_mem_homogC2Submodule 2⟩, ?_, ?_⟩
  · rw [hUU]; exact Real.pi_pos.le
  · rw [hFF, hUU, hFU]; nlinarith [sq_pos_of_pos Real.pi_pos]

/-- Hypothesis-sharpness counterexample on `homogC2Submodule 2`: dropping the nonnegativity guard
`0 ≤ mixedC2BilinForm (le_refl 2) Fin.elim0 G G` allows two orthogonal negative-square elements
`F, G : homogC2Submodule 2` with `(mixedC2BilinForm F G) ^ 2 < mixedC2BilinForm F F *
mixedC2BilinForm G G`. -/
theorem exists_mixedC2BilinForm_mul_self_gt_sq_fin_two :
    ∃ F G : homogC2Submodule 2,
      (mixedC2BilinForm (le_refl 2) Fin.elim0 F G) ^ 2 <
        mixedC2BilinForm (le_refl 2) Fin.elim0 F F *
          mixedC2BilinForm (le_refl 2) Fin.elim0 G G := by
  obtain ⟨_, hFF, hGG, hFG, _⟩ := harmonic_quad_eval_fin_two
  refine ⟨harmSubSqTwo, harmProdXYTwo, ?_⟩
  rw [hFF, hGG, hFG]; nlinarith [sq_pos_of_pos Real.pi_pos]

end Witnesses

end ConvexBody
