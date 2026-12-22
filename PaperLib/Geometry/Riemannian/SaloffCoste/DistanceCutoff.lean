/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Smooth Radial Distance Cutoffs and Gradient–Lipschitz Equivalence

Establishes the equivalence between global Lipschitz constants and uniform Riemannian gradient
bounds for `C¹` functions on a boundaryless Riemannian manifold `(M, g)`, and constructs
`C^∞` compactly supported radial cutoff functions on geodesic balls of a complete boundaryless
smooth Riemannian manifold with sharp gradient control `‖∇η‖ ≤ (1 + ε) / (r₂ - r₁)`.

The cutoff construction smooths the piecewise-linear radial distance function locally in
nearly-isometric coordinate charts via Euclidean bump-function convolution, then glues the local
mollifications with a finite smooth partition of unity whose gradient error vanishes on the sum
`∑ ∇ρᵢ = 0`.

## Main declarations

* `norm_mgradient_le_of_lipschitzWith`: a `K`-Lipschitz `C¹` function on a boundaryless Riemannian
  manifold has `‖mgradient I f x‖ ≤ K` everywhere.
* `lipschitzWith_of_norm_mgradient_le`: a `C¹` function with `‖mgradient I f x‖ ≤ K` everywhere is
  `K`-Lipschitz.
* `abs_sub_le_mul_dist_of_norm_mgradient_le`: pointwise metric form `|f x - f y| ≤ C * dist x y`
  of the gradient-to-Lipschitz bound.
* `exists_smooth_radial_bump_ball_sharp`: on a complete boundaryless smooth Riemannian manifold,
  for any `r₁ < r₂` and `ε > 0`, there exists a `C^∞` compactly supported cutoff `η : M → [0, 1]`
  equal to `1` on `closedBall o r₁`, with `tsupport η ⊆ ball o r₂`, and
  `‖mgradient I η x‖ ≤ (1 + ε) / (r₂ - r₁)`.
* `exists_smooth_radial_bump_ball`: canonical specialization with gradient bound
  `2 / (r₂ - r₁)`.
* `exists_smooth_radial_bump_euclideanSpace_witness`: concrete non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)`.

## References

* Zhen Qiu, Youde Wang, Jun Yang, *Gradient estimates for $p$-Laplacian equation with cubic
  polynomial nonlinearity on Riemannian manifolds*, arXiv:2603.00933 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Bundle ContinuousLinearMap Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Convolution ENNReal Manifold NNReal RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 1. Equivalence between Lipschitz constants and Riemannian gradient bounds -/

section LipschitzGradient

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- A `K`-Lipschitz `C¹` function on a boundaryless Riemannian manifold with continuous metric
has Riemannian gradient norm bounded by `K` at every point. -/
theorem norm_mgradient_le_of_lipschitzWith [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {K : ℝ≥0} (hf : ContMDiff I 𝓘(ℝ) 1 f) (hlip : LipschitzWith K f)
    (x : M) : ‖mgradient I f x‖ ≤ K := by
  have hinner : ∀ v : TangentSpace I x,
      inner ℝ (mgradient I f x) v ≤ (K : ℝ) * ‖v‖ := by
    intro v
    obtain ⟨γ, hγ0, hγ_at, hvel0⟩ :=
      exists_contMDiffAt_curveVelocity_eq (I := I) (n := 1) x
        BoundarylessManifold.isInteriorPoint v (0 : ℝ)
    obtain ⟨U, hU_open, h0U, hγ_on⟩ :=
      (contMDiffWithinAt_univ.mpr hγ_at).contMDiffOn' (m := 1) le_rfl (by simp)
    simp only [insert_eq_of_mem (mem_univ (0 : ℝ)), univ_inter] at hγ_on
    have hspeed_cont : ContinuousAt (fun t ↦ ‖curveVelocity I γ t‖) 0 := by
      have h := (hγ_on.continuousOn_norm_mfderiv le_rfl hU_open (1 : ℝ)).continuousAt
        (hU_open.mem_nhds h0U)
      simpa only [curveVelocity_apply] using h
    have hfg_deriv : HasDerivAt (f ∘ γ) (inner ℝ (mgradient I f x) v) 0 := by
      have h := hasDerivAt_comp_curve (hγ0.symm ▸ (hf x).mdifferentiableAt one_ne_zero)
        (hasMFDerivAt_curveVelocity (hγ_at.mdifferentiableAt one_ne_zero))
      have heq : mvfderiv I f (γ 0) (curveVelocity I γ 0) =
          inner ℝ (mgradient I f x) v := by
        cases hγ0
        rw [hvel0, inner_mgradient]
      rwa [heq] at h
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set ε' : ℝ := ε / ((K : ℝ) + 1)
    have hε' : 0 < ε' := by positivity
    have hspeed_lt : ∀ᶠ t in 𝓝 (0 : ℝ), ‖curveVelocity I γ t‖ < ‖v‖ + ε' := by
      refine hspeed_cont.eventually (gt_mem_nhds ?_)
      have h0 : ‖curveVelocity I γ 0‖ = ‖v‖ := by cases hγ0; rw [hvel0]
      linarith
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp
      (inter_mem (hU_open.mem_nhds h0U) hspeed_lt)
    have hIcc : Icc (0 : ℝ) (δ / 2) ⊆ U := fun t ht ↦
      (hδ_prop (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])).1
    have hγ_lip : LipschitzOnWith (‖v‖ + ε').toNNReal γ (Icc 0 (δ / 2)) := by
      refine IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le
        ordConnected_Icc (fun t ht ↦ hγ_on.contMDiffAt (hU_open.mem_nhds (hIcc ht)))
        fun t ht ↦ ?_
      rw [Real.coe_toNNReal _ (by positivity)]
      exact (hδ_prop (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])).2.le
    have hsub0 : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun t ht ↦ ne_of_gt ht
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • ((f ∘ γ) t - (f ∘ γ) 0)) (𝓝[>] 0)
        (𝓝 (inner ℝ (mgradient I f x) v)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hfg_deriv).mono_left
        (nhdsWithin_mono 0 hsub0)).congr' (by
          filter_upwards [self_mem_nhdsWithin] with t _
          simp [slope_def_field, div_eq_inv_mul])
    have hbound_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t⁻¹ • ((f ∘ γ) t - (f ∘ γ) 0) ≤ (K : ℝ) * (‖v‖ + ε') := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with t ht
      have hdist_γ : dist (γ t) (γ 0) ≤ (‖v‖ + ε') * t := by
        have h := hγ_lip.dist_le_mul t ⟨ht.1.le, ht.2.le⟩ 0 ⟨le_rfl, (half_pos hδ).le⟩
        rwa [Real.coe_toNNReal _ (by positivity), Real.dist_eq, sub_zero,
          abs_of_pos ht.1] at h
      have hdist_f : (f ∘ γ) t - (f ∘ γ) 0 ≤ (K : ℝ) * ((‖v‖ + ε') * t) := by
        calc (f ∘ γ) t - (f ∘ γ) 0
            ≤ |(f ∘ γ) t - (f ∘ γ) 0| := le_abs_self _
          _ = dist (f (γ t)) (f (γ 0)) := (Real.dist_eq _ _).symm
          _ ≤ (K : ℝ) * dist (γ t) (γ 0) := hlip.dist_le_mul (γ t) (γ 0)
          _ ≤ (K : ℝ) * ((‖v‖ + ε') * t) :=
              mul_le_mul_of_nonneg_left hdist_γ K.coe_nonneg
      rw [smul_eq_mul, inv_mul_le_iff₀ ht.1]
      linarith
    have hle : inner ℝ (mgradient I f x) v ≤ (K : ℝ) * (‖v‖ + ε') :=
      le_of_tendsto hslope hbound_ev
    have hKε' : (K : ℝ) * ε' ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < (K : ℝ) + 1)]
      nlinarith [K.coe_nonneg]
    linarith
  have hsq : ‖mgradient I f x‖ ^ 2 ≤ (K : ℝ) * ‖mgradient I f x‖ := by
    rw [← real_inner_self_eq_norm_sq]
    exact hinner (mgradient I f x)
  rcases (norm_nonneg (mgradient I f x)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact K.coe_nonneg
  · nlinarith

/-- A `C¹` function on a Riemannian manifold whose Riemannian gradient norm is uniformly bounded
by `K` is `K`-Lipschitz. -/
theorem lipschitzWith_of_norm_mgradient_le {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) {K : ℝ≥0} (hK : ∀ x, ‖mgradient I f x‖ ≤ K) :
    LipschitzWith K f := by
  have hpos : ∀ {C : ℝ≥0}, C ≠ 0 → (∀ x, ‖mgradient I f x‖ ≤ C) →
      ∀ x y : M, edist (f x) (f y) ≤ C * edist x y := by
    intro C hC0 hC x y
    rw [IsRiemannianManifold.out (I := I) x y]
    refine edist_le_mul_riemannianEDist hf hC0 (fun z v ↦ ?_) x y
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖mvfderiv I f z v‖
        ≤ ‖mvfderiv I f z‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖mgradient I f z‖ * ‖v‖ := by rw [norm_mgradient_eq_norm_mvfderiv]
      _ ≤ (C : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right (hC z) (norm_nonneg v)
  intro x y
  rcases eq_or_ne K 0 with rfl | hK0
  · rw [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, edist_eq_zero, ← sub_eq_zero,
      ← abs_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
    have hd : 0 ≤ dist x y := dist_nonneg
    let C : ℝ≥0 := ⟨ε / (dist x y + 1), by positivity⟩
    have hC0 : C ≠ 0 := by
      intro h
      have hval : (C : ℝ) = 0 := congrArg NNReal.toReal h
      have hpos' : 0 < (C : ℝ) := div_pos hε (by linarith)
      linarith
    have hed := hpos hC0 (fun z ↦ (hK z).trans C.coe_nonneg) x y
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg hd), Real.dist_eq] at hed
    have hfrac : (C : ℝ) * dist x y ≤ ε := by
      change ε / (dist x y + 1) * dist x y ≤ ε
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · exact hpos hK0 hK x y

/-- Pointwise metric form of `lipschitzWith_of_norm_mgradient_le`: if `f` is `C¹` and
`‖mgradient I f x‖ ≤ C` (`0 ≤ C`) everywhere, then `|f x - f y| ≤ C * dist x y`. -/
theorem abs_sub_le_mul_dist_of_norm_mgradient_le {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {C : ℝ} (hC : 0 ≤ C) (hgrad : ∀ x, ‖mgradient I f x‖ ≤ C) (x y : M) :
    |f x - f y| ≤ C * dist x y := by
  have hlip := lipschitzWith_of_norm_mgradient_le hf (K := ⟨C, hC⟩) hgrad
  have h := hlip.dist_le_mul x y
  rw [Real.dist_eq] at h
  exact h

end LipschitzGradient

/-! ### 2. Local chart mollification with sharp Riemannian gradient control -/

section GradientHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private theorem mgradient_eq_of_eventuallyEq {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) :
    mgradient I f x = mgradient I g x := by
  rw [mgradient_def, mgradient_def, h.mvfderiv_eq]

private theorem mgradient_zero_apply (x : M) : mgradient I (0 : M → ℝ) x = 0 := by
  change mgradient I (fun _ ↦ (0 : ℝ)) x = 0
  rw [mgradient_const]
  rfl

private theorem mgradient_mul_at {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    mgradient I (fun y ↦ f y * g y) x =
      f x • mgradient I g x + g x • mgradient I f x := by
  apply ext_inner_right ℝ
  intro v
  change inner ℝ (mgradient I (f * g) x) v = _
  rw [inner_mgradient, mvfderiv_mul hf hg]
  simp only [inner_add_left, real_inner_smul_left, inner_mgradient, add_apply,
    smul_apply, smul_eq_mul]

private theorem mgradient_finset_sum {ι : Type*} (s : Finset ι) {f : ι → M → ℝ} {x : M}
    (hf : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ) (f i) x) :
    mgradient I (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, mgradient I (f i) x := by
  classical
  induction s using Finset.induction with
  | empty => simp [mgradient_const]
  | @insert a s ha ih =>
    have hfa : MDifferentiableAt I 𝓘(ℝ) (f a) x := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ) (f i) x :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_diff : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ∑ i ∈ s, f i y) x := by
      have heq : (fun y ↦ ∑ i ∈ s, f i y) = ∑ i ∈ s, f i := by funext y; simp
      rw [heq]
      exact MDifferentiableAt.sum hfs
    have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y := by
      funext y; simp [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha, ← ih hfs]
    apply ext_inner_right ℝ
    intro v
    rw [inner_mgradient, mvfderiv_add hfa hsum_diff]
    simp only [inner_add_left, inner_mgradient, add_apply]

end GradientHelpers

section BallHelpers

variable {E : Type*} [NormedAddCommGroup E]

private theorem mem_ball_sub_of_mem_ball {c z t : E} {ρ δ : ℝ}
    (hz : z ∈ ball c ρ) (ht : t ∈ ball (0 : E) δ) (hδ : δ ≤ ρ / 4) :
    z - t ∈ ball c ((3 / 2) * ρ) := by
  rw [mem_ball] at hz ht ⊢
  rw [dist_zero_right] at ht
  calc dist (z - t) c ≤ dist (z - t) z + dist z c := dist_triangle _ _ _
    _ = ‖t‖ + dist z c := by simp [dist_eq_norm]
    _ < δ + ρ := add_lt_add ht hz
    _ ≤ (3 / 2) * ρ := by linarith [dist_nonneg (x := z) (y := c)]

private theorem mem_ball_of_mem_ball_of_mem_ball {c z w : E} {ρ δ : ℝ}
    (hz : z ∈ ball c ρ) (hw : w ∈ ball z δ) (hδ : δ ≤ ρ / 4) :
    w ∈ ball c ((3 / 2) * ρ) := by
  rw [mem_ball] at hz hw ⊢
  calc dist w c ≤ dist w z + dist z c := dist_triangle _ _ _
    _ < δ + ρ := add_lt_add hw hz
    _ ≤ (3 / 2) * ρ := by linarith [dist_nonneg (x := z) (y := c)]

end BallHelpers

section LocalMollification

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- On a coordinate ball where the inverse tangent trivialization stretches `T_p M`-norms by at
most `r`, the inverse extended chart is `r`-Lipschitz from the `T_p M`-norm into the Riemannian
distance. -/
private theorem dist_extChartAt_symm_le_of_norm_symmL_le [IsRiemannianManifold I M]
    (p : M) {ρ r : ℝ} (hr : 0 ≤ r)
    (hball : ball (extChartAt I p p) ρ ⊆ (extChartAt I p).target)
    (hnorm : ∀ z ∈ ball (extChartAt I p p) ρ,
      ‖(trivializationAt E (TangentSpace I) p).symmL ℝ ((extChartAt I p).symm z) ∘L
        (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p‖ ≤ r)
    {z₁ z₂ : E} (hz₁ : z₁ ∈ ball (extChartAt I p p) ρ)
    (hz₂ : z₂ ∈ ball (extChartAt I p p) ρ) :
    dist ((extChartAt I p).symm z₁) ((extChartAt I p).symm z₂) ≤
      r * ‖(trivializationAt E (TangentSpace I) p).symmL ℝ p (z₂ - z₁)‖ := by
  set φ := extChartAt I p
  set T := trivializationAt E (TangentSpace I) p
  have hp : p ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have hseg : segment ℝ z₁ z₂ ⊆ ball (φ p) ρ :=
    (convex_ball (φ p) ρ).segment_subset hz₁ hz₂
  have hed : edist (φ.symm z₁) (φ.symm z₂) ≤
      ENNReal.ofReal (r * ‖T.symmL ℝ p (z₂ - z₁)‖) := by
    refine IsRiemannianManifold.edist_le_of_norm_mfderiv_le (I := I)
      (f := φ.symm) (a := z₁) (b := z₂) (C := r * ‖T.symmL ℝ p (z₂ - z₁)‖)
      (fun z hz ↦ ((contMDiffOn_extChartAt_symm (I := I) (x := p) (n := ∞)).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds (hball (hseg hz)))).of_le (by simp))
      fun z hz ↦ ?_
    have hz_ball : z ∈ ball (φ p) ρ := hseg hz
    have hz_tgt : z ∈ φ.target := hball hz_ball
    have hsrc : φ.symm z ∈ (chartAt H p).source := by
      simpa [φ, extChartAt_source] using φ.map_target hz_tgt
    have hmf : mfderiv 𝓘(ℝ, E) I φ.symm z = T.symmL ℝ (φ.symm z) := by
      have h := TangentBundle.symmL_trivializationAt (I := I) hsrc
      rw [I.range_eq_univ, mfderivWithin_univ, φ.right_inv hz_tgt] at h
      exact h.symm
    have hinv : T.continuousLinearMapAt ℝ p (T.symmL ℝ p (z₂ - z₁)) = z₂ - z₁ :=
      T.continuousLinearMapAt_symmL hp (z₂ - z₁)
    rw [hmf]
    calc ‖T.symmL ℝ (φ.symm z) (z₂ - z₁)‖
        = ‖(T.symmL ℝ (φ.symm z) ∘L T.continuousLinearMapAt ℝ p)
            (T.symmL ℝ p (z₂ - z₁))‖ := by rw [ContinuousLinearMap.comp_apply, hinv]
      _ ≤ ‖T.symmL ℝ (φ.symm z) ∘L T.continuousLinearMapAt ℝ p‖ *
            ‖T.symmL ℝ p (z₂ - z₁)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ r * ‖T.symmL ℝ p (z₂ - z₁)‖ :=
          mul_le_mul_of_nonneg_right (hnorm z hz_ball) (norm_nonneg _)
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr (norm_nonneg _))] at hed
  exact hed

/-- Directional derivative bound for the chart mollification `ψ.normed μ ⋆ G` measured in the
`T_p M` metric at `p`. -/
private theorem norm_fderiv_mollification_comp_le [FiniteDimensional ℝ E]
    [IsRiemannianManifold I M] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] (p : M) {ρ r L δ : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hL : 0 ≤ L)
    (hδ_ρ : δ ≤ ρ / 4)
    (hball : ball (extChartAt I p p) (2 * ρ) ⊆ (extChartAt I p).target)
    (hnorm : ∀ z ∈ ball (extChartAt I p p) (2 * ρ),
      ‖(trivializationAt E (TangentSpace I) p).symmL ℝ ((extChartAt I p).symm z) ∘L
        (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p‖ ≤ r)
    {g : M → ℝ} (hg_lip : ∀ x y, |g x - g y| ≤ L * dist x y)
    {G : E → ℝ} (hG_cont : Continuous G)
    (hG_eq : ∀ z ∈ ball (extChartAt I p p) ((3 / 2) * ρ), G z = g ((extChartAt I p).symm z))
    (ψ : ContDiffBump (0 : E)) (hψ_out : ψ.rOut = δ)
    {z : E} (hz_ball : z ∈ ball (extChartAt I p p) ρ) :
    let H : E → ℝ := ψ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] G
    ‖(fderiv ℝ H z) ∘L
        ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p)‖ ≤ r * L := by
  intro H
  set φ := extChartAt I p
  set T := trivializationAt E (TangentSpace I) p
  have hH_smooth : ContDiff ℝ ∞ H :=
    ψ.hasCompactSupport_normed.contDiff_convolution_left _ ψ.contDiff_normed
      (hG_cont.locallyIntegrable (μ := μ))
  have hH_diff : DifferentiableAt ℝ H z :=
    (hH_smooth.differentiable (by simp)).differentiableAt
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  set w : E := T.continuousLinearMapAt ℝ p v
  have hderiv_v : HasDerivAt (fun s : ℝ ↦ H (z + s • w))
      (((fderiv ℝ H z) ∘L (T.continuousLinearMapAt ℝ p)) v) 0 := by
    have hline : HasDerivAt (fun s : ℝ ↦ z + s • w) w 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add z
    have hH0 : HasFDerivAt H (fderiv ℝ H z) (z + (0 : ℝ) • w) := by
      simpa using hH_diff.hasFDerivAt
    exact hH0.comp_hasDerivAt (0 : ℝ) hline
  have hsub0 : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun s hs ↦ ne_of_gt hs
  have hslope : Tendsto (fun s : ℝ ↦ |s⁻¹ * (H (z + s • w) - H z)|) (𝓝[>] 0)
      (𝓝 |((fderiv ℝ H z) ∘L (T.continuousLinearMapAt ℝ p)) v|) := by
    have h := ((hasDerivAt_iff_tendsto_slope.mp hderiv_v).mono_left
      (nhdsWithin_mono 0 hsub0)).norm
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp [slope_def_field, div_eq_inv_mul, Real.norm_eq_abs]
  have hbound_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |s⁻¹ * (H (z + s • w) - H z)| ≤ r * L * ‖v‖ := by
    set τ : ℝ := (ρ / 4) / (‖w‖ + 1)
    have hτ : 0 < τ := by positivity
    filter_upwards [Ioo_mem_nhdsGT hτ] with s hs
    have hsw : ‖s • w‖ < ρ / 4 := by
      rw [norm_smul, Real.norm_of_nonneg hs.1.le]
      calc s * ‖w‖ ≤ s * (‖w‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hs.1.le
        _ < τ * (‖w‖ + 1) := mul_lt_mul_of_pos_right hs.2 (by positivity)
        _ = ρ / 4 := div_mul_cancel₀ _ (by positivity)
    have hint1 : Integrable (fun t ↦ ψ.normed μ t * G (z + s • w - t)) μ :=
      (ψ.continuous_normed.mul
        (hG_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ψ.hasCompactSupport_normed.mul_right
    have hint0 : Integrable (fun t ↦ ψ.normed μ t * G (z - t)) μ :=
      (ψ.continuous_normed.mul
        (hG_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ψ.hasCompactSupport_normed.mul_right
    have hsub : H (z + s • w) - H z =
        ∫ t, ψ.normed μ t * (G (z + s • w - t) - G (z - t)) ∂μ := by
      simp only [H, convolution_def, lsmul_apply, smul_eq_mul]
      rw [← integral_sub hint1 hint0]
      congr 1; funext t; ring
    have hdiff_le : |H (z + s • w) - H z| ≤ s * (r * L * ‖v‖) := by
      rw [hsub]
      calc |∫ t, ψ.normed μ t * (G (z + s • w - t) - G (z - t)) ∂μ|
          ≤ ∫ t, |ψ.normed μ t * (G (z + s • w - t) - G (z - t))| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ t, ψ.normed μ t * (s * (r * L * ‖v‖)) ∂μ := by
            refine integral_mono
              ((hint1.sub hint0).congr (Eventually.of_forall fun t ↦ by
                simp only [Pi.sub_apply]; ring) |>.abs)
              (ψ.integrable_normed.mul_const _) fun t ↦ ?_
            by_cases ht : t ∈ ball (0 : E) δ
            · have htz : z - t ∈ ball (φ p) ((3 / 2) * ρ) :=
                mem_ball_sub_of_mem_ball hz_ball ht hδ_ρ
              have hts : z + s • w - t ∈ ball (φ p) ((3 / 2) * ρ) := by
                rw [mem_ball] at hz_ball ht ⊢
                rw [dist_zero_right] at ht
                calc dist (z + s • w - t) (φ p)
                    ≤ dist (z + s • w - t) (z - t) + dist (z - t) (φ p) :=
                      dist_triangle _ _ _
                  _ ≤ ‖s • w‖ + (dist (z - t) z + dist z (φ p)) := by
                      rw [dist_eq_norm, show z + s • w - t - (z - t) = s • w by abel]
                      linarith [dist_triangle (z - t) z (φ p)]
                  _ = ‖s • w‖ + (‖t‖ + dist z (φ p)) := by simp [dist_eq_norm]
                  _ < ρ / 4 + (δ + ρ) := add_lt_add hsw (add_lt_add ht hz_ball)
                  _ ≤ (3 / 2) * ρ := by linarith
              rw [abs_mul, abs_of_nonneg (ψ.nonneg_normed (x := t)), hG_eq _ hts, hG_eq _ htz]
              refine mul_le_mul_of_nonneg_left ?_ (ψ.nonneg_normed (x := t))
              have hsub_vec : (z + s • w - t) - (z - t) = s • w := by abel
              have hdist_sw : dist (φ.symm (z - t)) (φ.symm (z + s • w - t)) ≤
                  r * (s * ‖v‖) := by
                have h := dist_extChartAt_symm_le_of_norm_symmL_le p hr.le hball hnorm
                  (ball_subset_ball (by linarith) htz) (ball_subset_ball (by linarith) hts)
                rw [hsub_vec, map_smul,
                  T.symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt' p) v,
                  norm_smul, Real.norm_of_nonneg hs.1.le] at h
                exact h
              calc |g (φ.symm (z + s • w - t)) - g (φ.symm (z - t))|
                  ≤ L * dist (φ.symm (z + s • w - t)) (φ.symm (z - t)) := hg_lip _ _
                _ = L * dist (φ.symm (z - t)) (φ.symm (z + s • w - t)) := by rw [dist_comm]
                _ ≤ L * (r * (s * ‖v‖)) := mul_le_mul_of_nonneg_left hdist_sw hL
                _ = s * (r * L * ‖v‖) := by ring
            · have h0 : ψ.normed μ t = 0 := by
                rw [← notMem_support, ψ.support_normed_eq, hψ_out]; exact ht
              simp [h0]
        _ = (∫ t, ψ.normed μ t ∂μ) * (s * (r * L * ‖v‖)) := integral_mul_const _ _
        _ = s * (r * L * ‖v‖) := by rw [ψ.integral_normed, one_mul]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs.1), inv_mul_le_iff₀ hs.1]
    exact hdiff_le
  rw [Real.norm_eq_abs]
  exact le_of_tendsto hslope hbound_ev

omit [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- Extend a Lipschitz function `g : M → ℝ` from a chart ball `ball (φ p) ((3 / 2) * ρ)` to a
globally continuous function `G : E → ℝ` via a bump cutoff. -/
private theorem exists_chart_extension_continuous [FiniteDimensional ℝ E] (p : M) {ρ L : ℝ}
    (hρ : 0 < ρ)
    (hball : ball (extChartAt I p p) (2 * ρ) ⊆ (extChartAt I p).target)
    {g : M → ℝ} (hg_lip : ∀ x y, |g x - g y| ≤ L * dist x y) (hL : 0 ≤ L) :
    ∃ G : E → ℝ, Continuous G ∧
      ∀ z ∈ ball (extChartAt I p p) ((3 / 2) * ρ), G z = g ((extChartAt I p).symm z) := by
  set φ := extChartAt I p
  let χ : ContDiffBump (φ p) := ⟨(3 / 2) * ρ, (7 / 4) * ρ, by linarith, by linarith⟩
  let G : E → ℝ := fun z ↦ χ z * g (φ.symm z)
  have hg_cont : Continuous g := Metric.continuous_iff.mpr fun x γ hγ ↦
    ⟨γ / (L + 1), by positivity, fun y hy ↦ by
      rw [Real.dist_eq]
      calc |g y - g x| ≤ L * dist y x := hg_lip y x
        _ ≤ (L + 1) * dist y x := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (L + 1) * (γ / (L + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
        _ = γ := mul_div_cancel₀ γ (by positivity)⟩
  refine ⟨G, continuous_iff_continuousAt.mpr fun z ↦ ?_, fun z hz ↦ by
    simp [G, χ.one_of_mem_closedBall (ball_subset_closedBall hz)]⟩
  by_cases hz : z ∈ ball (φ p) (2 * ρ)
  · exact χ.continuous.continuousAt.mul (hg_cont.continuousAt.comp
      ((continuousOn_extChartAt_symm p).continuousAt
        ((isOpen_extChartAt_target p).mem_nhds (hball hz))))
  · have hnot : z ∉ tsupport χ := by
      rw [χ.tsupport_eq]
      exact fun hmem ↦ hz (by simp only [mem_closedBall, mem_ball, χ] at hmem ⊢; linarith)
    have hzero : G =ᶠ[𝓝 z] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy; simp [G, hy]
    exact (continuousAt_const (y := (0 : ℝ))).congr hzero.symm

/-- **Local chart mollification with sharp Riemannian gradient bound.** Around every point `p`
and for every distortion factor `r > 1`, there is an open chart neighborhood `U` of `p` such
that any `L`-Lipschitz function `g : M → [0, 1]` admits smooth local approximations `h` on `U`
with arbitrarily small uniform error `ε > 0`, exact preservation wherever `g` is constant on a
ball of radius `η > 0`, values in `[0, 1]`, and `‖∇h‖ ≤ r² L` on `U`. -/
private theorem exists_local_mollification [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : M) {r : ℝ} (hr : 1 < r) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ {g : M → ℝ} {L : ℝ}, 0 ≤ L → (∀ x y, |g x - g y| ≤ L * dist x y) →
        (∀ x, 0 ≤ g x ∧ g x ≤ 1) → ∀ {ε η : ℝ}, 0 < ε → 0 < η →
        ∃ h : M → ℝ,
          (∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) ∞ h x) ∧
          (∀ x ∈ U, 0 ≤ h x ∧ h x ≤ 1) ∧
          (∀ x ∈ U, |h x - g x| ≤ ε) ∧
          (∀ x ∈ U, (∀ y, dist y x < η → g y = g x) → h x = g x) ∧
          (∀ x ∈ U, ‖mgradient I h x‖ ≤ r ^ 2 * L) := by
  set φ := extChartAt I p
  set T := trivializationAt E (TangentSpace I) p
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hsymm_tend : Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
    have h := continuousAt_extChartAt_symm (I := I) p
    rwa [ContinuousAt, extChartAt_to_inv] at h
  have h1 := eventually_norm_symmL_trivializationAt_comp_self_lt E
    (fun x : M ↦ TangentSpace I x) p hr
  have h2 := eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm (I := I) p hr
  have hev : ∀ᶠ z in 𝓝 (φ p),
      z ∈ φ.target ∧
      ‖T.symmL ℝ (φ.symm z) ∘L T.continuousLinearMapAt ℝ p‖ < r ∧
      ∀ f : M → ℝ, DifferentiableAt ℝ (f ∘ φ.symm) z →
        ‖mgradient I f (φ.symm z)‖ ≤
          r * ‖(fderiv ℝ (f ∘ φ.symm) z) ∘L (T.continuousLinearMapAt ℝ p)‖ := by
    filter_upwards [extChartAt_target_mem_nhds (I := I) p,
      hsymm_tend.eventually (h1.and h2)] with z hz ⟨h1z, h2z⟩
    refine ⟨hz, h1z, fun f hf ↦ ?_⟩
    have h := h2z f (by rwa [φ.right_inv hz])
    rwa [φ.right_inv hz] at h
  obtain ⟨R, hR, hR_prop⟩ := Metric.mem_nhds_iff.mp hev
  let ρ : ℝ := R / 2
  have hρ : 0 < ρ := half_pos hR
  set U : Set M := φ.source ∩ φ ⁻¹' ball (φ p) ρ
  have hU_open : IsOpen U :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) isOpen_ball
  refine ⟨U, hU_open, ⟨mem_extChartAt_source p, mem_ball_self hρ⟩, ?_⟩
  intro g L hL hg_lip hg01 ε η hε hη
  have h2ρ : 2 * ρ = R := by dsimp only [ρ]; ring
  have hball_sub : ball (φ p) (2 * ρ) ⊆ φ.target := fun z hz ↦
    (hR_prop (h2ρ ▸ hz)).1
  have hnorm_le : ∀ z ∈ ball (φ p) (2 * ρ),
      ‖T.symmL ℝ (φ.symm z) ∘L T.continuousLinearMapAt ℝ p‖ ≤ r := fun z hz ↦
    (hR_prop (h2ρ ▸ hz)).2.1.le
  obtain ⟨G, hG_cont, hG_eq⟩ := exists_chart_extension_continuous p hρ hball_sub hg_lip hL
  set C_T : ℝ := r * (‖T.symmL ℝ p‖ + 1)
  have hCT_pos : 0 < C_T := by positivity
  set δ : ℝ := min (ρ / 4) (min (ε / ((L + 1) * C_T)) (η / (2 * C_T)))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ_ρ : δ ≤ ρ / 4 := min_le_left _ _
  have hδ_ε : δ ≤ ε / ((L + 1) * C_T) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_η : δ ≤ η / (2 * C_T) := (min_le_right _ _).trans (min_le_right _ _)
  borelize E
  let μ : Measure E := Measure.addHaar
  let ψ : ContDiffBump (0 : E) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let H : E → ℝ := ψ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] G
  have hH_smooth : ContDiff ℝ ∞ H :=
    ψ.hasCompactSupport_normed.contDiff_convolution_left _ ψ.contDiff_normed
      (hG_cont.locallyIntegrable (μ := μ))
  have hdist_ball : ∀ z₁ ∈ ball (φ p) (2 * ρ), ∀ z₂ ∈ ball (φ p) (2 * ρ),
      dist (φ.symm z₁) (φ.symm z₂) ≤ C_T * dist z₁ z₂ := fun z₁ hz₁ z₂ hz₂ ↦ by
    calc dist (φ.symm z₁) (φ.symm z₂)
        ≤ r * ‖T.symmL ℝ p (z₂ - z₁)‖ :=
          dist_extChartAt_symm_le_of_norm_symmL_le p hr_pos.le hball_sub hnorm_le hz₁ hz₂
      _ ≤ r * (‖T.symmL ℝ p‖ * ‖z₂ - z₁‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hr_pos.le
      _ ≤ r * ((‖T.symmL ℝ p‖ + 1) * ‖z₂ - z₁‖) := by gcongr; linarith
      _ = C_T * dist z₁ z₂ := by rw [dist_comm, dist_eq_norm]; ring
  refine ⟨H ∘ φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hH_smooth.contMDiff (φ x)).comp x
      ((contMDiffOn_extChartAt (I := I) (x := p)).contMDiffAt
        (by rw [← extChartAt_source I p]; exact (isOpen_extChartAt_source p).mem_nhds hx.1))
  · intro x hx
    have hint_prod : Integrable (fun t ↦ ψ.normed μ t * G (φ x - t)) μ :=
      (ψ.continuous_normed.mul
        (hG_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ψ.hasCompactSupport_normed.mul_right
    have hH_val : (H ∘ φ) x = ∫ t, ψ.normed μ t * G (φ x - t) ∂μ := by
      simp [H, convolution_def]
    rw [hH_val]
    refine ⟨integral_nonneg fun t ↦ ?_,
      (integral_mono hint_prod ψ.integrable_normed fun t ↦ ?_).trans ψ.integral_normed.le⟩
    · by_cases ht : t ∈ ball (0 : E) δ
      · rw [hG_eq _ (mem_ball_sub_of_mem_ball hx.2 ht hδ_ρ)]
        exact mul_nonneg (ψ.nonneg_normed (x := t)) (hg01 _).1
      · have h0 : ψ.normed μ t = 0 := by rw [← notMem_support, ψ.support_normed_eq]; exact ht
        simp [h0]
    · by_cases ht : t ∈ ball (0 : E) δ
      · rw [hG_eq _ (mem_ball_sub_of_mem_ball hx.2 ht hδ_ρ)]
        simpa using mul_le_mul_of_nonneg_left (hg01 _).2 (ψ.nonneg_normed (x := t))
      · have h0 : ψ.normed μ t = 0 := by rw [← notMem_support, ψ.support_normed_eq]; exact ht
        simp [h0]
  · intro x hx
    have hG_x : G (φ x) = g x := by
      rw [hG_eq (φ x) (ball_subset_ball (by linarith) hx.2), φ.left_inv hx.1]
    rw [Function.comp_apply, ← Real.dist_eq, ← hG_x]
    refine ψ.dist_normed_convolution_le (μ := μ) hG_cont.aestronglyMeasurable fun w hw ↦ ?_
    have hw_sub : w ∈ ball (φ p) ((3 / 2) * ρ) :=
      mem_ball_of_mem_ball_of_mem_ball hx.2 hw hδ_ρ
    rw [hG_eq w hw_sub, hG_x, Real.dist_eq]
    calc |g (φ.symm w) - g x| ≤ L * dist (φ.symm w) x := hg_lip _ _
      _ = L * dist (φ.symm w) (φ.symm (φ x)) := by rw [φ.left_inv hx.1]
      _ ≤ L * (C_T * dist w (φ x)) :=
          mul_le_mul_of_nonneg_left (hdist_ball w (ball_subset_ball (by linarith) hw_sub)
            (φ x) (ball_subset_ball (by linarith) hx.2)) hL
      _ ≤ (L + 1) * (C_T * δ) := mul_le_mul (by linarith)
          (mul_le_mul_of_nonneg_left (mem_ball.mp hw).le hCT_pos.le)
          (mul_nonneg hCT_pos.le dist_nonneg) (by linarith)
      _ ≤ ε := by linarith [(le_div_iff₀ (by positivity : 0 < (L + 1) * C_T)).mp hδ_ε]
  · intro x hx hconst
    have hG_x : G (φ x) = g x := by
      rw [hG_eq (φ x) (ball_subset_ball (by linarith) hx.2), φ.left_inv hx.1]
    rw [Function.comp_apply, ← hG_x]
    refine ψ.normed_convolution_eq_right (μ := μ) fun w hw ↦ ?_
    have hw_sub : w ∈ ball (φ p) ((3 / 2) * ρ) :=
      mem_ball_of_mem_ball_of_mem_ball hx.2 hw hδ_ρ
    rw [hG_eq w hw_sub, hG_x]
    refine hconst (φ.symm w) ?_
    calc dist (φ.symm w) x = dist (φ.symm w) (φ.symm (φ x)) := by rw [φ.left_inv hx.1]
      _ ≤ C_T * dist w (φ x) := hdist_ball w (ball_subset_ball (by linarith) hw_sub)
          (φ x) (ball_subset_ball (by linarith) hx.2)
      _ < C_T * δ := mul_lt_mul_of_pos_left (mem_ball.mp hw) hCT_pos
      _ ≤ η / 2 := by linarith [(le_div_iff₀ (by positivity : 0 < 2 * C_T)).mp hδ_η]
      _ < η := half_lt_self hη
  · intro x hx
    have hz_R : φ x ∈ ball (φ p) R := h2ρ ▸ ball_subset_ball (by linarith) hx.2
    have hcomp_ev : (H ∘ φ) ∘ φ.symm =ᶠ[𝓝 (φ x)] H := by
      filter_upwards [isOpen_ball.mem_nhds hx.2] with z hz
      simp [φ.right_inv (hball_sub (ball_subset_ball (by linarith) hz))]
    have hH_diff : DifferentiableAt ℝ H (φ x) :=
      (hH_smooth.differentiable (by simp)).differentiableAt
    have hgrad1 := (hR_prop hz_R).2.2 (H ∘ φ) (hH_diff.congr_of_eventuallyEq hcomp_ev)
    rw [φ.left_inv hx.1, hcomp_ev.fderiv_eq] at hgrad1
    have hfderiv_le := norm_fderiv_mollification_comp_le (I := I) (μ := μ) p hρ hr_pos hL hδ_ρ
      hball_sub hnorm_le hg_lip hG_cont hG_eq ψ rfl hx.2
    calc ‖mgradient I (H ∘ φ) x‖
        ≤ r * ‖(fderiv ℝ H (φ x)) ∘L (T.continuousLinearMapAt ℝ p)‖ := hgrad1
      _ ≤ r * (r * L) := mul_le_mul_of_nonneg_left hfderiv_le hr_pos.le
      _ = r ^ 2 * L := by ring

end LocalMollification

/-! ### 3. Smooth radial distance cutoffs on complete Riemannian manifolds -/

section RadialCutoff

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Piecewise-linear radial distance cutoff properties for `r₁' < r₂'`. -/
private theorem exists_radial_lipschitz_cutoff (o : M) {r₁' r₂' : ℝ} (hr : r₁' < r₂') :
    ∃ g : M → ℝ,
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∀ x, dist o x ≤ r₁' → g x = 1) ∧
      (∀ x, r₂' ≤ dist o x → g x = 0) ∧
      ∀ x y, |g x - g y| ≤ (r₂' - r₁')⁻¹ * dist x y := by
  have hgap : 0 < r₂' - r₁' := sub_pos.mpr hr
  let g : M → ℝ := fun x ↦ max 0 (min 1 ((r₂' - dist o x) / (r₂' - r₁')))
  refine ⟨g, fun x ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_, ?_, ?_⟩
  · intro x hx
    have h1 : 1 ≤ (r₂' - dist o x) / (r₂' - r₁') := by rw [one_le_div hgap]; linarith
    simp [g, min_eq_left h1]
  · intro x hx
    have h0 : (r₂' - dist o x) / (r₂' - r₁') ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hgap.le
    simp [g, max_eq_left ((min_le_right _ _).trans h0)]
  · intro x y
    have hclamp : ∀ a b : ℝ, |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := fun a b ↦ by
      have h1 : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |min 1 a - min 1 b| := by
        rw [max_comm 0 (min 1 a), max_comm 0 (min 1 b)]
        exact abs_max_sub_max_le_abs _ _ _
      have h2 : |min 1 a - min 1 b| ≤ |a - b| := by
        rw [abs_le]; simp only [min_def]
        split_ifs <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
      exact h1.trans h2
    calc |g x - g y|
        ≤ |(r₂' - dist o x) / (r₂' - r₁') - (r₂' - dist o y) / (r₂' - r₁')| := hclamp _ _
      _ = (r₂' - r₁')⁻¹ * |dist y o - dist x o| := by
          rw [← sub_div, show r₂' - dist o x - (r₂' - dist o y) = dist o y - dist o x by ring,
            abs_div, abs_of_pos hgap, div_eq_inv_mul, dist_comm o y, dist_comm o x]
      _ ≤ (r₂' - r₁')⁻¹ * dist y x :=
          mul_le_mul_of_nonneg_left (abs_dist_sub_le y x o) (inv_nonneg.mpr hgap.le)
      _ = (r₂' - r₁')⁻¹ * dist x y := by rw [dist_comm]

/-- Gradient estimate for gluing local approximations `h i` of `g` via a finite smooth partition
of unity `ρ` summing to `1` on a neighborhood of `x`. -/
private theorem norm_mgradient_partition_glue_le {ι : Type*} [Fintype ι] {s : Set M}
    (ρ : SmoothPartitionOfUnity ι I M s) {U : ι → Set M} (hρ_sub : ρ.IsSubordinate U)
    {g : M → ℝ} {h : ι → M → ℝ}
    (hh_smooth : ∀ i, ∀ x ∈ U i, ContMDiffAt I 𝓘(ℝ) ∞ (h i) x)
    {A ε₀ : ℝ} (hA : 0 ≤ A) (hε₀ : 0 ≤ ε₀)
    (hh_err : ∀ i, ∀ x ∈ U i, |h i x - g x| ≤ ε₀)
    (hh_grad : ∀ i, ∀ x ∈ U i, ‖mgradient I (h i) x‖ ≤ A)
    {x : M} (hx_nhds : s ∈ 𝓝 x) :
    ‖mgradient I (fun y ↦ ∑ i : ι, ρ i y * h i y) x‖ ≤
      A + ε₀ * ∑ i : ι, ‖mgradient I (ρ i) x‖ := by
  classical
  have hterm_smooth : ∀ i : ι, ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ρ i y * h i y) := fun i ↦ by
    simpa [smul_eq_mul] using
      ρ.contMDiff_smul (i := i) (g := h i) (n := (⊤ : ℕ∞)) fun y hy ↦ hh_smooth i y (hρ_sub i hy)
  have hsum_ρ_ev : (fun y ↦ ∑ i : ι, ρ i y) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hx_nhds] with y hy
    rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one hy]
  have hgrad_sum_ρ : ∑ i : ι, mgradient I (ρ i) x = 0 := by
    rw [← mgradient_finset_sum Finset.univ fun i _ ↦ (ρ i).contMDiff.mdifferentiable (by simp) x,
      mgradient_eq_of_eventuallyEq hsum_ρ_ev, mgradient_const]
    rfl
  let v : ι → TangentSpace I x := fun i ↦ if x ∈ U i then ρ i x • mgradient I (h i) x else 0
  let c : ι → ℝ := fun i ↦ if x ∈ U i then h i x - g x else 0
  have hterm_grad : ∀ i : ι,
      mgradient I (fun y ↦ ρ i y * h i y) x =
        v i + c i • mgradient I (ρ i) x + g x • mgradient I (ρ i) x := fun i ↦ by
    by_cases hxts : x ∈ tsupport (ρ i)
    · have hxU : x ∈ U i := hρ_sub i hxts
      rw [mgradient_mul_at ((ρ i).contMDiff.mdifferentiable (by simp) x)
        ((hh_smooth i x hxU).mdifferentiableAt (by simp))]
      simp only [v, c, hxU, ↓reduceIte, add_assoc, ← add_smul, sub_add_cancel]
    · have hρ_ev : (ρ i : M → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxts
      have hmul_ev : (fun y ↦ ρ i y * h i y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hρ_ev] with y hy; simp [hy]
      have hρx0 : ρ i x = 0 := hρ_ev.eq_of_nhds
      have hgradρ0 : mgradient I (ρ i) x = 0 :=
        (mgradient_eq_of_eventuallyEq hρ_ev).trans (mgradient_zero_apply x)
      have hgradm0 : mgradient I (fun y ↦ ρ i y * h i y) x = 0 :=
        (mgradient_eq_of_eventuallyEq hmul_ev).trans (mgradient_zero_apply x)
      by_cases hxU : x ∈ U i
      · simp [hgradm0, hgradρ0, v, hxU, hρx0]
      · simp [hgradm0, hgradρ0, v, hxU]
  have hgrad_eq : mgradient I (fun y ↦ ∑ i : ι, ρ i y * h i y) x =
      (∑ i : ι, v i) + (∑ i : ι, c i • mgradient I (ρ i) x) := by
    rw [mgradient_finset_sum Finset.univ fun i _ ↦ (hterm_smooth i).mdifferentiable (by simp) x]
    simp_rw [hterm_grad, Finset.sum_add_distrib, ← Finset.smul_sum, hgrad_sum_ρ, smul_zero,
      add_zero]
  have hv_le : ‖∑ i : ι, v i‖ ≤ A := by
    calc ‖∑ i : ι, v i‖ ≤ ∑ i : ι, ‖v i‖ := norm_sum_le _ _
      _ ≤ ∑ i : ι, ρ i x * A := Finset.sum_le_sum fun i _ ↦ by
          by_cases hxU : x ∈ U i
          · simp only [v, hxU, ↓reduceIte, norm_smul, Real.norm_of_nonneg (ρ.nonneg i x)]
            exact mul_le_mul_of_nonneg_left (hh_grad i x hxU) (ρ.nonneg i x)
          · simp only [v, hxU, ↓reduceIte, norm_zero]
            exact mul_nonneg (ρ.nonneg i x) hA
      _ = (∑ᶠ i : ι, ρ i x) * A := by rw [← Finset.sum_mul, finsum_eq_sum_of_fintype]
      _ ≤ 1 * A := mul_le_mul_of_nonneg_right (ρ.sum_le_one x) hA
      _ = A := one_mul A
  have hc_le : ‖∑ i : ι, c i • mgradient I (ρ i) x‖ ≤
      ε₀ * ∑ i : ι, ‖mgradient I (ρ i) x‖ := by
    calc ‖∑ i : ι, c i • mgradient I (ρ i) x‖
        ≤ ∑ i : ι, ‖c i • mgradient I (ρ i) x‖ := norm_sum_le _ _
      _ ≤ ∑ i : ι, ε₀ * ‖mgradient I (ρ i) x‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          by_cases hxU : x ∈ U i
          · simp only [c, hxU, ↓reduceIte]; exact hh_err i x hxU
          · simp only [c, hxU, ↓reduceIte, abs_zero]; exact hε₀
      _ = ε₀ * ∑ i : ι, ‖mgradient I (ρ i) x‖ := (Finset.mul_sum _ _ _).symm
  rw [hgrad_eq]
  exact (norm_add_le _ _).trans (add_le_add hv_le hc_le)

variable [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Sharp smooth radial distance cutoff on a complete Riemannian manifold.**
For any center `o : M`, radii `r₁ < r₂`, and tolerance `ε > 0`, there exists a smooth
compactly supported cutoff `η : M → [0, 1]` equal to `1` on `Metric.closedBall o r₁`,
supported inside `Metric.ball o r₂`, with `‖mgradient I η x‖ ≤ (1 + ε) / (r₂ - r₁)`. -/
theorem exists_smooth_radial_bump_ball_sharp (o : M) {r₁ r₂ ε : ℝ}
    (hr₁₂ : r₁ < r₂) (hε : 0 < ε) :
    ∃ η : M → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ η ∧
      HasCompactSupport η ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ Metric.closedBall o r₁, η x = 1) ∧
      tsupport η ⊆ Metric.ball o r₂ ∧
      ∀ x, ‖mgradient I η x‖ ≤ (1 + ε) / (r₂ - r₁) := by
  classical
  have : ProperSpace M := properSpace_of_completeSpace I
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let Δ : ℝ := r₂ - r₁
  have hΔ : 0 < Δ := sub_pos.mpr hr₁₂
  let t : ℝ := min (ε / 4) (1 / 4)
  have ht_pos : 0 < t := lt_min (by positivity) (by norm_num)
  have ht_le : t ≤ 1 / 4 := min_le_right _ _
  have ht_ε : 4 * t ≤ ε := by linarith [min_le_left (ε / 4) (1 / 4)]
  let α : ℝ := t / 4
  have hα_pos : 0 < α := by positivity
  let r : ℝ := 1 + t / 4
  have hr : 1 < r := by linarith
  let r₁' : ℝ := r₁ + α * Δ
  let r₂' : ℝ := r₂ - α * Δ
  have hgap : r₂' - r₁' = (1 - 2 * α) * Δ := by dsimp only [r₁', r₂', Δ]; ring
  have h12α : 0 < 1 - 2 * α := by dsimp only [α]; linarith
  have hr₁₂' : r₁' < r₂' := by linarith [show 0 < r₂' - r₁' by rw [hgap]; positivity]
  obtain ⟨g, hg01, hg_one, hg_zero, hg_lip⟩ := exists_radial_lipschitz_cutoff o hr₁₂'
  let L : ℝ := (r₂' - r₁')⁻¹
  have hL : 0 ≤ L := inv_nonneg.mpr (sub_pos.mpr hr₁₂').le
  choose U hU_open hpU hmoll using fun p : M ↦ exists_local_mollification (I := I) p hr
  set K' : Set M := Metric.closedBall o (r₂ + 1)
  obtain ⟨S, hS_cov⟩ := (isCompact_closedBall o (r₂ + 1)).elim_finite_subcover U hU_open
    fun x _ ↦ mem_iUnion.mpr ⟨x, hpU x⟩
  let ι := {p : M // p ∈ S}
  have hS_cov' : K' ⊆ ⋃ i : ι, U i.val := fun x hx ↦ by
    obtain ⟨p, hpS, hxp⟩ := mem_iUnion₂.mp (hS_cov hx)
    exact mem_iUnion.mpr ⟨⟨p, hpS⟩, hxp⟩
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate I
    (isClosed_closedBall (x := o) (ε := r₂ + 1)) (fun i : ι ↦ U i.val)
    (fun i ↦ hU_open i.val) hS_cov'
  have hgradρ_cont : Continuous (fun x : M ↦ ∑ i : ι, ‖mgradient I (ρ i) x‖) := by
    have hcont : ∀ i : ι, Continuous (fun x : M ↦ ‖mgradient I (ρ i) x‖) := fun i ↦
      continuous_norm_mgradient ((ρ i).contMDiff.of_le (by simp))
    fun_prop
  obtain ⟨M_ρ, hM_ρ_nn, hM_ρ⟩ : ∃ M_ρ ≥ 0,
      ∀ x ∈ Metric.closedBall o r₂, ∑ i : ι, ‖mgradient I (ρ i) x‖ ≤ M_ρ := by
    rcases (Metric.closedBall o r₂).eq_empty_or_nonempty with hempty | hne
    · exact ⟨0, le_rfl, fun x hx ↦ by simp [hempty] at hx⟩
    · obtain ⟨x₀, -, hx₀⟩ :=
        (isCompact_closedBall o r₂).exists_isMaxOn hne hgradρ_cont.continuousOn
      exact ⟨∑ i : ι, ‖mgradient I (ρ i) x₀‖,
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun x hx ↦ hx₀ hx⟩
  let ε₀ : ℝ := (t / Δ) / (1 + M_ρ)
  have hε₀ : 0 < ε₀ := by positivity
  let η₀ : ℝ := (α / 2) * Δ
  have hη₀ : 0 < η₀ := by positivity
  choose h hh_smooth hh01 hh_err hh_const hh_grad using
    fun i : ι ↦ hmoll i.val hL hg_lip hg01 hε₀ hη₀
  let η : M → ℝ := fun x ↦ ∑ i : ι, ρ i x * h i x
  have hη_smooth : ContMDiff I 𝓘(ℝ) ∞ η := ContMDiff.sum fun i _ ↦ by
    simpa [smul_eq_mul] using
      ρ.contMDiff_smul (i := i) (g := h i) (n := (⊤ : ℕ∞)) fun x hx ↦
        hh_smooth i x (hρ_sub i hx)
  have hη_zero_outer : ∀ x, r₂ - η₀ ≤ dist o x → η x = 0 := fun x hx ↦
    Finset.sum_eq_zero fun i _ ↦ by
      by_cases hρ0 : ρ i x = 0
      · simp [hρ0]
      · have hxU : x ∈ U i.val := hρ_sub i (subset_closure (mem_support.mpr hρ0))
        have hx_g0 : g x = 0 := hg_zero x (by
          dsimp only [r₂', η₀] at hx ⊢; linarith [mul_pos hα_pos hΔ])
        have hconst_x : ∀ y, dist y x < η₀ → g y = g x := fun y hy ↦ by
          rw [hx_g0]
          refine hg_zero y ?_
          have htri := dist_triangle o y x
          dsimp only [r₂', η₀] at hx hy ⊢; linarith [mul_pos hα_pos hΔ]
        rw [hh_const i x hxU hconst_x, hx_g0, mul_zero]
  have htsupp : tsupport η ⊆ Metric.ball o r₂ := by
    have hsub : support η ⊆ Metric.closedBall o (r₂ - η₀) := fun x hx ↦ by
      by_contra hnot
      rw [mem_closedBall, not_le, dist_comm] at hnot
      exact hx (hη_zero_outer x hnot.le)
    exact (closure_minimal hsub isClosed_closedBall).trans (closedBall_subset_ball (by linarith))
  have hcompact : HasCompactSupport η :=
    (isCompact_closedBall o r₂).of_isClosed_subset isClosed_closure
      (htsupp.trans ball_subset_closedBall)
  have hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := fun x ↦ ⟨Finset.sum_nonneg fun i _ ↦ by
      by_cases hρ0 : ρ i x = 0
      · simp [hρ0]
      · exact mul_nonneg (ρ.nonneg i x)
          (hh01 i x (hρ_sub i (subset_closure (mem_support.mpr hρ0)))).1,
    calc ∑ i : ι, ρ i x * h i x
        ≤ ∑ i : ι, ρ i x := Finset.sum_le_sum fun i _ ↦ by
          by_cases hρ0 : ρ i x = 0
          · simp [hρ0]
          · simpa using mul_le_mul_of_nonneg_left
              (hh01 i x (hρ_sub i (subset_closure (mem_support.mpr hρ0)))).2 (ρ.nonneg i x)
      _ = ∑ᶠ i : ι, ρ i x := (finsum_eq_sum_of_fintype _).symm
      _ ≤ 1 := ρ.sum_le_one x⟩
  have hη_one : ∀ x ∈ Metric.closedBall o r₁, η x = 1 := fun x hx ↦ by
    have hxK' : x ∈ K' := closedBall_subset_closedBall (by linarith) hx
    have hdx : dist o x ≤ r₁ := by rwa [mem_closedBall, dist_comm] at hx
    have hxg1 : g x = 1 := hg_one x (by dsimp only [r₁']; linarith [mul_pos hα_pos hΔ])
    calc η x = ∑ i : ι, ρ i x := Finset.sum_congr rfl fun i _ ↦ by
          by_cases hρ0 : ρ i x = 0
          · simp [hρ0]
          · have hxU : x ∈ U i.val := hρ_sub i (subset_closure (mem_support.mpr hρ0))
            have hconst_x : ∀ y, dist y x < η₀ → g y = g x := fun y hy ↦ by
              rw [hxg1]
              refine hg_one y ?_
              have htri := dist_triangle o x y
              rw [dist_comm y x] at hy
              dsimp only [r₁', η₀] at hy ⊢; linarith [mul_pos hα_pos hΔ]
            rw [hh_const i x hxU hconst_x, hxg1, mul_one]
      _ = ∑ᶠ i : ι, ρ i x := (finsum_eq_sum_of_fintype _).symm
      _ = 1 := ρ.sum_eq_one hxK'
  have hη_grad : ∀ x, ‖mgradient I η x‖ ≤ (1 + ε) / Δ := fun x ↦ by
    by_cases hx : x ∈ Metric.ball o r₂
    · have hxK'_nhds : K' ∈ 𝓝 x :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hx) fun y hy ↦
          ball_subset_closedBall (ball_subset_ball (by linarith) hy)
      have hglue := norm_mgradient_partition_glue_le ρ hρ_sub hh_smooth
        (mul_nonneg (sq_nonneg r) hL) hε₀.le hh_err hh_grad hxK'_nhds
      have herr_le : ε₀ * ∑ i : ι, ‖mgradient I (ρ i) x‖ ≤ t / Δ := by
        calc ε₀ * ∑ i : ι, ‖mgradient I (ρ i) x‖
            ≤ ε₀ * M_ρ := mul_le_mul_of_nonneg_left (hM_ρ x (ball_subset_closedBall hx)) hε₀.le
          _ = (t / Δ) * (M_ρ / (1 + M_ρ)) := by dsimp only [ε₀]; ring
          _ ≤ (t / Δ) * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
          _ = t / Δ := mul_one _
      have hcoeff : r ^ 2 / (1 - 2 * α) + t ≤ 1 + ε := by
        have h1 : r ^ 2 / (1 - 2 * α) ≤ 1 + 3 * t := by
          rw [div_le_iff₀ h12α]; dsimp only [r, α]; nlinarith [sq_nonneg t]
        linarith
      calc ‖mgradient I η x‖
          ≤ r ^ 2 * L + ε₀ * ∑ i : ι, ‖mgradient I (ρ i) x‖ := hglue
        _ ≤ r ^ 2 * L + t / Δ := add_le_add le_rfl herr_le
        _ = (r ^ 2 / (1 - 2 * α) + t) / Δ := by
            simp only [L, hgap, mul_inv, div_eq_mul_inv]; ring
        _ ≤ (1 + ε) / Δ := div_le_div_of_nonneg_right hcoeff hΔ.le
    · have hzero : η =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun hmem ↦ hx (htsupp hmem)
      rw [(mgradient_eq_of_eventuallyEq hzero).trans (mgradient_zero_apply x), norm_zero]
      positivity
  exact ⟨η, hη_smooth, hcompact, hη01, hη_one, htsupp, hη_grad⟩

/-- **Smooth radial distance cutoff on a complete Riemannian manifold.**
For any center `o : M` and radii `r₁ < r₂`, there exists a smooth compactly supported cutoff
`η : M → [0, 1]` equal to `1` on `Metric.closedBall o r₁`, with
`tsupport η ⊆ Metric.ball o r₂`, and `‖mgradient I η x‖ ≤ 2 / (r₂ - r₁)` everywhere. -/
theorem exists_smooth_radial_bump_ball (o : M) {r₁ r₂ : ℝ} (hr₁₂ : r₁ < r₂) :
    ∃ η : M → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ η ∧
      HasCompactSupport η ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ Metric.closedBall o r₁, η x = 1) ∧
      tsupport η ⊆ Metric.ball o r₂ ∧
      ∀ x, ‖mgradient I η x‖ ≤ 2 / (r₂ - r₁) := by
  simpa only [one_add_one_eq_two] using
    exists_smooth_radial_bump_ball_sharp (I := I) o hr₁₂ zero_lt_one

end RadialCutoff

/-! ### 4. Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` exercising
`exists_smooth_radial_bump_ball` and `abs_sub_le_mul_dist_of_norm_mgradient_le`. -/
theorem exists_smooth_radial_bump_euclideanSpace_witness :
    ∃ η : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ η ∧
      HasCompactSupport η ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, η x = 1) ∧
      tsupport η ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 ∧
      (∀ x, ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) η x‖ ≤ 2) ∧
      ∀ x y, |η x - η y| ≤ 2 * dist x y := by
  obtain ⟨η, hsmooth, hcomp, h01, hone, hsupp, hgrad⟩ :=
    exists_smooth_radial_bump_ball (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (0 : EuclideanSpace ℝ (Fin 2)) (r₁ := 1) (r₂ := 2) (by norm_num)
  have hgrad2 : ∀ x, ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) η x‖ ≤ 2 := by
    simpa [show (2 : ℝ) / (2 - 1) = 2 by norm_num] using hgrad
  exact ⟨η, hsmooth, hcomp, h01, hone, hsupp, hgrad2,
    abs_sub_le_mul_dist_of_norm_mgradient_le (hsmooth.of_le (by simp)) zero_le_two hgrad2⟩

end Witness

end TauCeti.Manifold
