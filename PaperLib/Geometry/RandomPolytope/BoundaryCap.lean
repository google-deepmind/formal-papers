module

public import PaperLib.Geometry.Convex.MixedVolume.SmoothVolume
public import PaperLib.Geometry.RandomPolytope.SmoothCurvature

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Boundary Caps of `C²_+` Convex Bodies, Uniform Taylor Estimates, and Bi-Lipschitz Projections

Uniform quantitative geometry, rolling outer ball diameter bounds, second-order support-function
Taylor approximations, and bi-Lipschitz tangential projections for boundary caps
`boundaryCap K u r = frontier K ∩ {x | K.innerSupportFun u - ⟪x, u⟫ ≤ r}` of `C²_+` convex bodies
`K` in finite-dimensional real inner product spaces `E` (`2 ≤ Module.finrank ℝ E`).

## Main declarations

- **Boundary caps & outer ball bound** (`ConvexBody`): `ConvexBody.boundaryCap`,
  `ConvexBody.boundaryCap_def`, `ConvexBody.mem_boundaryCap_iff`,
  `ConvexBody.isClosed_boundaryCap`, `ConvexBody.isCompact_boundaryCap`,
  `ConvexBody.measurableSet_boundaryCap`, `ConvexBody.boundaryCap_mono`,
  `ConvexBody.IsC2Plus.exists_tangentialHessian_spectral_bounds`,
  `ConvexBody.IsC2Plus.exists_subset_closedBall_outer`,
  `ConvexBody.IsC2Plus.norm_sub_gradient_le_of_mem_boundaryCap`.
- **Uniform Hessian & projection bounds** (`ConvexBody`):
  `ConvexBody.IsC2Plus.exists_lipschitz_gradient_sphere`,
  `ConvexBody.IsC2Plus.boundaryCap_tangent_taylor`,
  `ConvexBody.capProj`, `ConvexBody.capProj_def`, `ConvexBody.lipschitzWith_capProj`,
  `ConvexBody.IsC2Plus.boundaryCap_biLipschitz_proj`.
- **Non-vacuity witness** (`ConvexBody`): `ConvexBody.boundaryCap_unitBall_two_witness`.

## References

* Joscha Prochno, Carsten Schütt, Mathias Sonnleitner, Elisabeth M. Werner, *Random
  approximation of convex bodies in Hausdorff metric*, arXiv:2404.02870 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Gradient NNReal Pointwise RealInnerProductSpace

namespace ConvexBody

private lemma sphere_val_ne_zero'' {E : Type*} [NormedAddCommGroup E]
    (u : Metric.sphere (0 : E) 1) : (u : E) ≠ 0 := fun h0 ↦ by
  have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this

/-! ### 1. Boundary Caps and Outer Rolling-Ball Diameter Bound -/

section BoundaryCapDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **boundary cap** of height `r` of a convex body `K` in direction `u`:
`frontier (K : Set E) ∩ {x : E | K.innerSupportFun u - ⟪x, u⟫ ≤ r}`. -/
def boundaryCap (K : ConvexBody E) (u : E) (r : ℝ) : Set E :=
  frontier (K : Set E) ∩ {x : E | K.innerSupportFun u - ⟪x, u⟫ ≤ r}

/-- Definitional unfolding of `ConvexBody.boundaryCap`. -/
theorem boundaryCap_def (K : ConvexBody E) (u : E) (r : ℝ) :
    K.boundaryCap u r = frontier (K : Set E) ∩ {x : E | K.innerSupportFun u - ⟪x, u⟫ ≤ r} :=
  (rfl)

@[simp, grind =]
theorem mem_boundaryCap_iff {K : ConvexBody E} {u : E} {r : ℝ} {x : E} :
    x ∈ K.boundaryCap u r ↔ x ∈ frontier (K : Set E) ∧ K.innerSupportFun u - ⟪x, u⟫ ≤ r :=
  Iff.rfl

/-- Every boundary cap `K.boundaryCap u r` is closed. -/
theorem isClosed_boundaryCap (K : ConvexBody E) (u : E) (r : ℝ) :
    IsClosed (K.boundaryCap u r) :=
  isClosed_frontier.inter
    (isClosed_le (continuous_const.sub (continuous_id.inner continuous_const)) continuous_const)

/-- Every boundary cap `K.boundaryCap u r` is compact. -/
theorem isCompact_boundaryCap (K : ConvexBody E) (u : E) (r : ℝ) :
    IsCompact (K.boundaryCap u r) :=
  K.isCompact.of_isClosed_subset (K.isClosed_boundaryCap u r)
    (Set.inter_subset_left.trans (frontier_subset_closure.trans_eq K.isClosed.closure_eq))

/-- Every boundary cap `K.boundaryCap u r` is Borel measurable. -/
theorem measurableSet_boundaryCap [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (u : E) (r : ℝ) : MeasurableSet (K.boundaryCap u r) :=
  (K.isClosed_boundaryCap u r).measurableSet

/-- Boundary caps are monotone in the height parameter `r`. -/
theorem boundaryCap_mono (K : ConvexBody E) (u : E) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    K.boundaryCap u r₁ ⊆ K.boundaryCap u r₂ := fun _ hx ↦
  ⟨hx.1, hx.2.trans hr⟩

end BoundaryCapDef

section CalculusHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma contDiffOn_norm_two'' : ContDiffOn ℝ 2 (fun x : E ↦ ‖x‖) ({0}ᶜ : Set E) :=
  fun _ hx ↦ (contDiffAt_norm (n := 2) ℝ hx).contDiffWithinAt

variable [CompleteSpace E]

private lemma fderiv_gradient_add_two' {h₁ h₂ : E → ℝ}
    (h₁_diff : ContDiffOn ℝ 2 h₁ ({0}ᶜ : Set E)) (h₂_diff : ContDiffOn ℝ 2 h₂ ({0}ᶜ : Set E))
    {x : E} (hx : x ≠ 0) :
    fderiv ℝ (gradient (fun y ↦ h₁ y + h₂ y)) x =
      fderiv ℝ (gradient h₁) x + fderiv ℝ (gradient h₂) x := by
  have hd (f : E → ℝ) (hf : ContDiffOn ℝ 2 f ({0}ᶜ : Set E)) {y : E} (hy : y ≠ 0) :
      DifferentiableAt ℝ f y :=
    (hf.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hy)).differentiableAt (by simp)
  have hgd (f : E → ℝ) (hf : ContDiffOn ℝ 2 f ({0}ᶜ : Set E)) :
      DifferentiableAt ℝ (gradient f) x :=
    ((hf.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).gradient_right
      (m := 1) le_rfl).differentiableAt one_ne_zero
  have hev : gradient (fun y ↦ h₁ y + h₂ y) =ᶠ[𝓝 x] fun y ↦ gradient h₁ y + gradient h₂ y := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by
      rw [map_add]
      exact (hd h₁ h₁_diff hy).hasGradientAt.hasFDerivAt.add
        (hd h₂ h₂_diff hy).hasGradientAt.hasFDerivAt)).gradient
  rw [hev.fderiv_eq]
  exact ((hgd h₁ h₁_diff).hasFDerivAt.add (hgd h₂ h₂_diff).hasFDerivAt).fderiv

private lemma fderiv_gradient_const_mul_two' {h : E → ℝ}
    (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) (c : ℝ) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (gradient (fun y ↦ c * h y)) x = c • fderiv ℝ (gradient h) x := by
  have hd {y : E} (hy : y ≠ 0) : DifferentiableAt ℝ h y :=
    (hh_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hy)).differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ (gradient h) x :=
    ((hh_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).gradient_right
      (m := 1) le_rfl).differentiableAt one_ne_zero
  have hev : gradient (fun y ↦ c * h y) =ᶠ[𝓝 x] fun y ↦ c • gradient h y := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by
      rw [map_smul]; exact (hd hy).hasGradientAt.hasFDerivAt.const_mul c)).gradient
  rw [hev.fderiv_eq]
  exact (hgd.hasFDerivAt.const_smul c).fderiv

private lemma continuousOn_fderiv_gradient_two' {h : E → ℝ}
    (hh : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) :
    ContinuousOn (fun u : E ↦ fderiv ℝ (gradient h) u) ({0}ᶜ : Set E) := fun _ hu ↦
  ((hh.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hu)).continuousAt_fderiv_gradient
    le_rfl).continuousWithinAt

end CalculusHelpers

/-! ### 2. Uniform Spectral Bounds, Outer Rolling Ball, and Taylor Estimate -/

section UniformEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Uniform spectral bounds on `tangentialHessian K.innerSupportFun`**: on a `C²_+` convex body
in dimension `d ≥ 2`, there exist `0 < λ_min ≤ λ_max` such that for every unit direction `u` and
every `v ∈ (ℝ ∙ u)ᗮ`,
`λ_min * ‖v‖ ^ 2 ≤ ⟪tangentialHessian K.innerSupportFun u v, v⟫ ≤ λ_max * ‖v‖ ^ 2` and
`‖tangentialHessian K.innerSupportFun u v‖ ≤ λ_max * ‖v‖`. -/
theorem IsC2Plus.exists_tangentialHessian_spectral_bounds {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ lam_min lam_max : ℝ, 0 < lam_min ∧ lam_min ≤ lam_max ∧
      ∀ (u : Metric.sphere (0 : E) 1) (v : (ℝ ∙ (u : E))ᗮ),
        lam_min * ‖(v : E)‖ ^ 2 ≤ ⟪tangentialHessian K.innerSupportFun (u : E) v, v⟫ ∧
        ⟪tangentialHessian K.innerSupportFun (u : E) v, v⟫ ≤ lam_max * ‖(v : E)‖ ^ 2 ∧
        ‖(tangentialHessian K.innerSupportFun (u : E) v : E)‖ ≤ lam_max * ‖(v : E)‖ := by
  have hKdiff : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E) := (isC2Plus_iff.mp hK).1
  let UTB : Set (E × E) :=
    (Metric.sphere (0 : E) 1 ×ˢ Metric.sphere (0 : E) 1) ∩ {p : E × E | ⟪p.1, p.2⟫ = 0}
  have hUTB_cpt : IsCompact UTB :=
    ((isCompact_sphere (0 : E) 1).prod (isCompact_sphere (0 : E) 1)).inter_right
      (isClosed_eq (continuous_fst.inner continuous_snd) continuous_const)
  let b := stdOrthonormalBasis ℝ E
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℝ E) := ⟨1, by omega⟩
  have hUTB_ne : UTB.Nonempty := ⟨(b i₀, b i₁), ⟨mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 i₀),
    mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 i₁)⟩, b.orthonormal.2 (by simp [i₀, i₁])⟩
  let φ : E × E → ℝ := fun p ↦ ⟪fderiv ℝ (gradient K.innerSupportFun) p.1 p.2, p.2⟫
  have hφ_cont : ContinuousOn φ UTB :=
    (((continuousOn_fderiv_gradient_two' hKdiff).comp continuous_fst.continuousOn
      fun p (hp : p ∈ UTB) ↦ sphere_val_ne_zero'' ⟨p.1, hp.1.1⟩).clm_apply
      continuous_snd.continuousOn).inner continuous_snd.continuousOn
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := hUTB_cpt.exists_isMinOn hUTB_ne hφ_cont
  have hlam_min_pos : 0 < φ p_min := by
    let u₀ : Metric.sphere (0 : E) 1 := ⟨p_min.1, hp_min_mem.1.1⟩
    let v₀ : (ℝ ∙ (u₀ : E))ᗮ :=
      ⟨p_min.2, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hp_min_mem.2⟩
    refine (isC2Plus_iff.mp hK).2 u₀ v₀ fun h0 ↦ ?_
    have hn := mem_sphere_zero_iff_norm.mp hp_min_mem.1.2
    rw [show p_min.2 = (v₀ : E) from rfl, h0, Submodule.coe_zero, norm_zero] at hn; norm_num at hn
  obtain ⟨u_m, -, hu_m_max⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    ⟨b i₀, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 i₀)⟩
    ((continuousOn_fderiv_gradient_two' hKdiff).mono fun u hu ↦
      sphere_val_ne_zero'' ⟨u, hu⟩).norm
  let lam_max : ℝ := max (φ p_min) ‖fderiv ℝ (gradient K.innerSupportFun) u_m‖
  refine ⟨φ p_min, lam_max, hlam_min_pos, le_max_left _ _, fun u v ↦ ?_⟩
  have hnorm_op : ‖(tangentialHessian K.innerSupportFun (u : E) v : E)‖ ≤
      lam_max * ‖(v : E)‖ := by
    rw [coe_tangentialHessian_eq hKdiff
      (fun y _ hc ↦ K.innerSupportFun_smul_of_nonneg y hc) (sphere_val_ne_zero'' u) v]
    exact ((fderiv ℝ (gradient K.innerSupportFun) (u : E)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((isMaxOn_iff.mp hu_m_max u.val u.property).trans
          (le_max_right _ _))
        (norm_nonneg _))
  have hupp : ⟪tangentialHessian K.innerSupportFun (u : E) v, v⟫ ≤ lam_max * ‖(v : E)‖ ^ 2 := by
    change ⟪(tangentialHessian K.innerSupportFun (u : E) v : E), (v : E)⟫ ≤ _
    calc ⟪(tangentialHessian K.innerSupportFun (u : E) v : E), (v : E)⟫
        ≤ ‖(tangentialHessian K.innerSupportFun (u : E) v : E)‖ * ‖(v : E)‖ :=
          real_inner_le_norm _ _
      _ ≤ (lam_max * ‖(v : E)‖) * ‖(v : E)‖ := mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg _)
      _ = lam_max * ‖(v : E)‖ ^ 2 := by ring
  refine ⟨?_, hupp, hnorm_op⟩
  rw [inner_tangentialHessian_eq]
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖(v : E)‖ := norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hv)
    let w : E := ‖(v : E)‖⁻¹ • (v : E)
    have hw_sph : w ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
        inv_mul_cancel₀ hv_pos.ne']
    have huw : ⟪(u : E), w⟫ = 0 := by
      rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property,
        mul_zero]
    have hmin := isMinOn_iff.mp hp_min (u.val, w) ⟨⟨u.property, hw_sph⟩, huw⟩
    have hscale : φ (u.val, w) * ‖(v : E)‖ ^ 2 =
        ⟪fderiv ℝ (gradient K.innerSupportFun) (u : E) (v : E), (v : E)⟫ := by
      dsimp only [φ, w]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      field_simp [hv_pos.ne']
    rw [← hscale]
    exact mul_le_mul_of_nonneg_right hmin (sq_nonneg _)

/-- **Outer rolling-ball property of `C²_+` bodies**: in dimension `d ≥ 2`, there exists `M > 0`
such that for every unit direction `u`, `K` is contained in the closed ball of radius `M` centered
at `gradient K.innerSupportFun u - M • u`. -/
theorem IsC2Plus.exists_subset_closedBall_outer {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ M : ℝ, 0 < M ∧ ∀ {u : E}, ‖u‖ = 1 →
      (K : Set E) ⊆ Metric.closedBall (gradient K.innerSupportFun u - M • u) M := by
  have hKdiff : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E) := (isC2Plus_iff.mp hK).1
  obtain ⟨_, lam_max, hlam_pos, hlam_le, hspec⟩ :=
    hK.exists_tangentialHessian_spectral_bounds hdim
  let M : ℝ := lam_max + 1
  have hM_pos : 0 < M := by linarith
  let g : E → ℝ := fun x ↦ M * ‖x‖ + (-1 : ℝ) * K.innerSupportFun x
  have hnorm_diff : ContDiffOn ℝ 2 (fun x : E ↦ M * ‖x‖) ({0}ᶜ : Set E) :=
    contDiffOn_const.mul contDiffOn_norm_two''
  have hnegK_diff : ContDiffOn ℝ 2 (fun x : E ↦ (-1 : ℝ) * K.innerSupportFun x) ({0}ᶜ : Set E) :=
    contDiffOn_const.mul hKdiff
  have hg_diff : ContDiffOn ℝ 2 g ({0}ᶜ : Set E) := hnorm_diff.add hnegK_diff
  have hg_hom : ∀ x (c : ℝ), 0 ≤ c → g (c • x) = c * g x := fun x c hc ↦ by
    dsimp only [g]; rw [norm_smul, Real.norm_of_nonneg hc, K.innerSupportFun_smul_of_nonneg x hc]
    ring
  have hg_psd : ∀ u : Metric.sphere (0 : E) 1, ∀ v : (ℝ ∙ (u : E))ᗮ,
      0 ≤ ⟪fderiv ℝ (gradient g) (u : E) (v : E), (v : E)⟫ := fun u v ↦ by
    have hnorm_id : ⟪fderiv ℝ (gradient (fun y : E ↦ ‖y‖)) (u : E) (v : E), (v : E)⟫ =
        ‖(v : E)‖ ^ 2 := by
      rw [← inner_tangentialHessian_eq, tangentialHessian_norm_eq_id (norm_eq_of_mem_sphere u)]
      exact real_inner_self_eq_norm_sq v
    have hqv := (hspec u v).2.1
    rw [inner_tangentialHessian_eq] at hqv
    rw [fderiv_gradient_add_two' hnorm_diff hnegK_diff (sphere_val_ne_zero'' u),
      fderiv_gradient_const_mul_two' contDiffOn_norm_two'' M (sphere_val_ne_zero'' u),
      fderiv_gradient_const_mul_two' hKdiff (-1) (sphere_val_ne_zero'' u),
      add_apply, smul_apply, smul_apply, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hnorm_id]
    nlinarith [sq_nonneg ‖(v : E)‖]
  have hg_sub := subadd_of_tangentialHessian_nonneg hdim hg_diff hg_hom hg_psd
  let L : ConvexBody E := ofInnerSupportFun g hg_hom hg_sub
  have hL_sup : L.innerSupportFun = g := innerSupportFun_ofInnerSupportFun g hg_hom hg_sub
  have hsum : K + L = ConvexBody.closedBall (0 : E) _ hM_pos.le := by
    rw [eq_iff_innerSupportFun_eq]
    ext x
    rw [innerSupportFun_eq_supportFun_toDual, supportFun_add,
      ← innerSupportFun_eq_supportFun_toDual, ← innerSupportFun_eq_supportFun_toDual, hL_sup,
      innerSupportFun_eq_supportFun_toDual (K := ConvexBody.closedBall _ _ _),
      supportFun_closedBall, InnerProductSpace.toDual_apply_apply, inner_zero_right, zero_add,
      LinearIsometryEquiv.norm_map]
    dsimp [g]; ring
  refine ⟨M, hM_pos, fun {u} hu x hxK ↦ ?_⟩
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  have hL_hom : ∀ w (c : ℝ), 0 ≤ c → L.innerSupportFun (c • w) = c * L.innerSupportFun w :=
    fun w _ hc ↦ L.innerSupportFun_smul_of_nonneg w hc
  have hL_diff : ContDiffOn ℝ 2 L.innerSupportFun ({0}ᶜ : Set E) := by
    rw [hL_sup]; exact hg_diff
  have hy_mem : gradient L.innerSupportFun u ∈ (L : Set E) := by
    rw [coe_eq_halfspaces]
    exact fun v ↦ inner_gradient_le_of_subadd hL_diff hL_hom L.innerSupportFun_add_le hu_ne v
  have hgrad_norm : gradient (fun z : E ↦ M * ‖z‖) u = M • u := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    have hnd : HasFDerivAt (fun z : E ↦ ‖z‖) (‖u‖⁻¹ • innerSL ℝ u) u := by
      have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      have hcomp := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').comp_hasFDerivAt u
        (hasStrictFDerivAt_norm_sq u).hasFDerivAt
      change HasFDerivAt (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) _ u at hcomp
      rw [show (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ from
        funext fun y ↦ Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq hpos.le] at hcomp
      convert hcomp using 1; ext v
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      field_simp [hpos.ne']
    convert hnd.const_mul M using 1
    ext v; simp [hu, InnerProductSpace.toDual_apply_apply]
  have hgrad_L : gradient L.innerSupportFun u = M • u - gradient K.innerSupportFun u := by
    have hL_eq : L.innerSupportFun = (fun z : E ↦ M * ‖z‖) - K.innerSupportFun := by
      ext z; rw [hL_sup]; dsimp [g]; ring
    have hd1 : DifferentiableAt ℝ (fun z : E ↦ M * ‖z‖) u :=
      (hnorm_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hu_ne)).differentiableAt
        (by simp)
    have hd2 : DifferentiableAt ℝ K.innerSupportFun u :=
      (hKdiff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hu_ne)).differentiableAt
        (by simp)
    have hgrad_sub : gradient L.innerSupportFun u =
        gradient (fun z : E ↦ M * ‖z‖) u - gradient K.innerSupportFun u := by
      rw [hL_eq]
      exact (hasGradientAt_iff_hasFDerivAt.mpr (by
        rw [map_sub]
        exact hd1.hasGradientAt.hasFDerivAt.sub hd2.hasGradientAt.hasFDerivAt)).gradient
    rw [hgrad_sub, hgrad_norm]
  have hadd_mem : x + (M • u - gradient K.innerSupportFun u) ∈
      (ConvexBody.closedBall (0 : E) _ hM_pos.le : Set E) := by
    rw [← hsum, coe_add]; exact ⟨x, hxK, _, hgrad_L ▸ hy_mem, rfl⟩
  rw [coe_closedBall, mem_closedBall_zero_iff] at hadd_mem
  rw [Metric.mem_closedBall, dist_eq_norm]
  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hadd_mem

/-- For every `x ∈ K.boundaryCap u r` (`‖u‖ = 1`, `0 ≤ r`), the distance from `x` to the contact
point `gradient K.innerSupportFun u` satisfies
`‖x - gradient K.innerSupportFun u‖ ^ 2 ≤ 2 * M * r`,
where `M` is the outer rolling-ball radius. -/
theorem IsC2Plus.norm_sub_gradient_le_of_mem_boundaryCap {K : ConvexBody E}
    {M : ℝ} (houter : ∀ {u : E}, ‖u‖ = 1 →
      (K : Set E) ⊆ Metric.closedBall (gradient K.innerSupportFun u - M • u) M)
    (hK : K.IsC2Plus) {u : E} (hu : ‖u‖ = 1) {r : ℝ} {x : E} (hx : x ∈ K.boundaryCap u r) :
    ‖x - gradient K.innerSupportFun u‖ ^ 2 ≤ 2 * M * r := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  have hxK : x ∈ (K : Set E) := (frontier_subset_closure.trans_eq K.isClosed.closure_eq) hx.1
  have hball := houter hu hxK
  rw [Metric.mem_closedBall, dist_eq_norm] at hball
  have hnorm : ‖(x - gradient K.innerSupportFun u) + M • u‖ ≤ M := by
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hball
  have hM : 0 ≤ M := (norm_nonneg _).trans hnorm
  have hsq : ‖(x - gradient K.innerSupportFun u) + M • u‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, hu, one_pow,
    mul_one, sq_abs] at hsq
  have hself : ⟪gradient K.innerSupportFun u, u⟫ = K.innerSupportFun u :=
    inner_gradient_self_eq (isC2Plus_iff.mp hK).1
      (fun y _ hc ↦ K.innerSupportFun_smul_of_nonneg y hc) hu_ne
  have hcap : K.innerSupportFun u - ⟪x, u⟫ ≤ r := hx.2
  have hinner : -r ≤ ⟪x - gradient K.innerSupportFun u, u⟫ := by
    rw [inner_sub_left, hself]; linarith
  nlinarith

/-- **Uniform Lipschitz and anti-Lipschitz bounds for `gradient K.innerSupportFun` on the unit
sphere** of a `C²_+` convex body `K` in dimension `d ≥ 2`: there exist `0 < L_grad` and `0 < ℓ_inv`
such that for all unit vectors `u₁, u₂`,
`‖gradient K.innerSupportFun u₁ - gradient K.innerSupportFun u₂‖ ≤ L_grad * ‖u₁ - u₂‖` and
`‖u₁ - u₂‖ ≤ ℓ_inv * ‖gradient K.innerSupportFun u₁ - gradient K.innerSupportFun u₂‖`. -/
theorem IsC2Plus.exists_lipschitz_gradient_sphere {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ L_grad ℓ_inv : ℝ, 0 < L_grad ∧ 0 < ℓ_inv ∧ ∀ {u₁ u₂ : E}, ‖u₁‖ = 1 → ‖u₂‖ = 1 →
      ‖gradient K.innerSupportFun u₁ - gradient K.innerSupportFun u₂‖ ≤ L_grad * ‖u₁ - u₂‖ ∧
        ‖u₁ - u₂‖ ≤ ℓ_inv * ‖gradient K.innerSupportFun u₁ - gradient K.innerSupportFun u₂‖ := by
  have hKdiff : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E) := (isC2Plus_iff.mp hK).1
  obtain ⟨ℓ_inv, hℓ_pos, hlip⟩ := hK.exists_lipschitz_outerNormal hdim
  let A : Set E := Metric.closedBall 0 (3 / 2 : ℝ) \ Metric.ball 0 (1 / 2 : ℝ)
  have hA_cpt : IsCompact A := (isCompact_closedBall (0 : E) (3 / 2)).diff isOpen_ball
  have hA_sub : A ⊆ ({0}ᶜ : Set E) := fun x hx h0 ↦ by
    subst h0; exact hx.2 (Metric.mem_ball_self (by norm_num))
  have hA_ne : A.Nonempty := by
    let b := stdOrthonormalBasis ℝ E
    let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
    exact ⟨b i₀, Metric.mem_closedBall.mpr (by rw [dist_zero_right, b.orthonormal.1]; norm_num),
      fun h ↦ by rw [Metric.mem_ball, dist_zero_right, b.orthonormal.1] at h; norm_num at h⟩
  obtain ⟨x_m, -, hx_m_max⟩ := hA_cpt.exists_isMaxOn hA_ne
    ((continuousOn_fderiv_gradient_two' hKdiff).mono hA_sub).norm
  let C_H : ℝ := ‖fderiv ℝ (gradient K.innerSupportFun) x_m‖
  let L_grad : ℝ := max (max C_H 1) (Metric.diam (K : Set E) + 1)
  have hL_pos : 0 < L_grad :=
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨L_grad, ℓ_inv, hL_pos, hℓ_pos, fun {u₁ u₂} hu₁ hu₂ ↦ ⟨?_, ?_⟩⟩
  · by_cases hdot : 0 ≤ ⟪u₁, u₂⟫
    · let γ : ℝ → E := fun t ↦ u₁ + t • (u₂ - u₁)
      have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ A := fun t ⟨ht0, ht1⟩ ↦ by
        have hsq : ‖γ t‖ ^ 2 = (1 - t) ^ 2 + t ^ 2 + 2 * t * (1 - t) * ⟪u₁, u₂⟫ := by
          rw [show γ t = (1 - t) • u₁ + t • u₂ by dsimp [γ]; module, norm_add_sq_real,
            norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
            Real.norm_of_nonneg ht0, hu₁, hu₂, real_inner_smul_left, real_inner_smul_right]; ring
        have h12 : (1 / 2 : ℝ) ≤ (1 - t) ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (2 * t - 1)]
        have hpos : (1 / 4 : ℝ) ≤ ‖γ t‖ ^ 2 := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
        have hle1 : ‖γ t‖ ≤ 1 := by
          calc ‖γ t‖ = ‖(1 - t) • u₁ + t • u₂‖ := congrArg norm (by dsimp [γ]; module)
            _ ≤ ‖(1 - t) • u₁‖ + ‖t • u₂‖ := norm_add_le _ _
            _ = (1 - t) + t := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
                  Real.norm_of_nonneg ht0, hu₁, hu₂, mul_one, mul_one]
            _ = 1 := by ring
        refine ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith), fun hb ↦ ?_⟩
        rw [Metric.mem_ball, dist_zero_right] at hb
        nlinarith [norm_nonneg (γ t)]
      let F : ℝ → E := fun t ↦ gradient K.innerSupportFun (γ t)
      have hF_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt F (fderiv ℝ (gradient K.innerSupportFun) (γ t) (u₂ - u₁)) t := fun t ht ↦ by
        have hgd : DifferentiableAt ℝ (gradient K.innerSupportFun) (γ t) :=
          ((hKdiff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
            (hA_sub (hγ_mem t ht)))).gradient_right (m := 1) le_rfl).differentiableAt
            one_ne_zero
        refine hgd.hasFDerivAt.comp_hasDerivAt t ?_
        change HasDerivAt (fun s ↦ u₁ + s • (u₂ - u₁)) _ t
        simpa [one_smul] using ((hasDerivAt_id t).smul_const (u₂ - u₁)).const_add u₁
      have hF_cont : ContinuousOn (fun t ↦ fderiv ℝ (gradient K.innerSupportFun) (γ t) (u₂ - u₁))
          (Icc 0 1) := by
        have hγ_cont : Continuous γ := by fun_prop
        exact (((continuousOn_fderiv_gradient_two' hKdiff).comp hγ_cont.continuousOn
          (fun t ht ↦ hA_sub (hγ_mem t ht))).clm_apply continuousOn_const)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hF_deriv t (by
        rw [Set.uIcc_of_le zero_le_one] at ht; exact ht))
        (hF_cont.mono (Set.uIcc_of_le zero_le_one).subset).intervalIntegrable
      have hsub_eq : F 1 - F 0 = gradient K.innerSupportFun u₂ - gradient K.innerSupportFun u₁ := by
        simp [F, γ]
      rw [← norm_neg, neg_sub, ← hsub_eq, ← hftc]
      have hnorm_bound : ∀ t ∈ Ioc (0 : ℝ) 1,
          ‖fderiv ℝ (gradient K.innerSupportFun) (γ t) (u₂ - u₁)‖ ≤ C_H * ‖u₂ - u₁‖ :=
        fun t ht ↦ by
          have hmem := hγ_mem t ⟨ht.1.le, ht.2⟩
          have hle := isMaxOn_iff.mp hx_m_max (γ t) hmem
          exact ((fderiv ℝ (gradient K.innerSupportFun) (γ t)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
      calc ‖∫ t in (0 : ℝ)..1, fderiv ℝ (gradient K.innerSupportFun) (γ t) (u₂ - u₁)‖
          ≤ (C_H * ‖u₂ - u₁‖) * |1 - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht ↦ hnorm_bound t (by
              rwa [Set.uIoc_of_le zero_le_one] at ht))
        _ = C_H * ‖u₁ - u₂‖ := by rw [sub_zero, abs_one, mul_one, norm_sub_rev]
        _ ≤ L_grad * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_left _ _)) (norm_nonneg _)
    · push Not at hdot
      have hsq : 2 ≤ ‖u₁ - u₂‖ ^ 2 := by
        rw [norm_sub_sq_real, hu₁, hu₂]; linarith
      have h1_le : 1 ≤ ‖u₁ - u₂‖ := by nlinarith [norm_nonneg (u₁ - u₂)]
      have hm1 : gradient K.innerSupportFun u₁ ∈ (K : Set E) :=
        (frontier_subset_closure.trans_eq K.isClosed.closure_eq) (hK.mem_frontier_gradient hu₁)
      have hm2 : gradient K.innerSupportFun u₂ ∈ (K : Set E) :=
        (frontier_subset_closure.trans_eq K.isClosed.closure_eq) (hK.mem_frontier_gradient hu₂)
      have hdiam : ‖gradient K.innerSupportFun u₁ - gradient K.innerSupportFun u₂‖ ≤
          Metric.diam (K : Set E) := by
        rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem K.isCompact.isBounded hm1 hm2
      exact hdiam.trans (le_trans (le_add_of_nonneg_right zero_le_one) (le_trans (le_max_right _ _)
        (le_mul_of_one_le_right (by positivity) h1_le)))
  · have h1 := hlip (gradient K.innerSupportFun u₁) (hK.mem_frontier_gradient hu₁)
      (gradient K.innerSupportFun u₂) (hK.mem_frontier_gradient hu₂)
    rw [hK.outerNormal_gradient hdim hu₁, hK.outerNormal_gradient hdim hu₂] at h1
    exact h1.1

/-- **Uniform straight-segment second-order Taylor estimate** on `∂K`: for any `ε > 0`, there
exists `δ > 0` such that whenever unit vectors `u, v ∈ E` satisfy `‖v - u‖ ≤ δ`, writing
`w_perp := (ℝ ∙ u)ᗮ.orthogonalProjectionOnto v` and `T := tangentialHessian K.innerSupportFun u`:
1. `‖(ℝ ∙ u)ᗮ.orthogonalProjectionOnto (∇ h_K v - ∇ h_K u) - T w_perp‖ ≤ ε * ‖w_perp‖`, and
2. `|(h_K u - ⟪∇ h_K v, u⟫) - (1 / 2) * ⟪T w_perp, w_perp⟫| ≤ ε * ‖w_perp‖ ^ 2`. -/
theorem IsC2Plus.boundaryCap_tangent_taylor {K : ConvexBody E} (hK : K.IsC2Plus)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ {u v : E}, ‖u‖ = 1 → ‖v‖ = 1 → ‖v - u‖ ≤ δ →
      let w_perp : (ℝ ∙ u)ᗮ := (ℝ ∙ u)ᗮ.orthogonalProjectionOnto v
      let T := tangentialHessian K.innerSupportFun u
      ‖((ℝ ∙ u)ᗮ.orthogonalProjectionOnto (gradient K.innerSupportFun v -
          gradient K.innerSupportFun u) - T w_perp : E)‖ ≤ ε * ‖(w_perp : E)‖ ∧
      |(K.innerSupportFun u - ⟪gradient K.innerSupportFun v, u⟫) -
          (1 / 2 : ℝ) * ⟪T w_perp, w_perp⟫| ≤ ε * ‖(w_perp : E)‖ ^ 2 := by
  have hKdiff : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E) := (isC2Plus_iff.mp hK).1
  have hh_hom : ∀ x (c : ℝ), 0 ≤ c → K.innerSupportFun (c • x) = c * K.innerSupportFun x :=
    fun x _ hc ↦ K.innerSupportFun_smul_of_nonneg x hc
  let A : Set E := Metric.closedBall 0 (3 / 2 : ℝ) \ Metric.ball 0 (1 / 2 : ℝ)
  have hA_cpt : IsCompact A := (isCompact_closedBall (0 : E) (3 / 2)).diff isOpen_ball
  have hA_sub : A ⊆ ({0}ᶜ : Set E) := fun x hx h0 ↦ by
    subst h0; exact hx.2 (Metric.mem_ball_self (by norm_num))
  have huc := Metric.uniformContinuousOn_iff.mp
    (hA_cpt.uniformContinuousOn_of_continuous
      ((continuousOn_fderiv_gradient_two' hKdiff).mono hA_sub))
  obtain ⟨η, hη_pos, hη⟩ := huc (ε / 4) (by positivity)
  refine ⟨min (η / 2) (1 / 2), lt_min (half_pos hη_pos) (by norm_num), min_le_right _ _,
    fun {u v} hu hv hvu ↦ ?_⟩
  have hvu_half : ‖v - u‖ ≤ 1 / 2 := hvu.trans (min_le_right _ _)
  have hvu_η : ‖v - u‖ < η := (hvu.trans (min_le_left _ _)).trans_lt (half_lt_self hη_pos)
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  let w_perp : (ℝ ∙ u)ᗮ := (ℝ ∙ u)ᗮ.orthogonalProjectionOnto v
  let T := tangentialHessian K.innerSupportFun u
  have hu_orth : u ∈ (ℝ ∙ u)ᗮᗮ :=
    Submodule.le_orthogonal_orthogonal (ℝ ∙ u) (Submodule.mem_span_singleton_self u)
  have hw_eq : (w_perp : E) = v - ⟪v, u⟫ • u := by
    change (ℝ ∙ u)ᗮ.starProjection v = _
    have hsplit : v = ⟪v, u⟫ • u + (v - ⟪v, u⟫ • u) := by abel
    have horth : v - ⟪v, u⟫ • u ∈ (ℝ ∙ u)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self]
    conv_lhs => rw [hsplit]
    rw [map_add, (ℝ ∙ u)ᗮ.starProjection_apply_eq_zero_iff.mpr (Submodule.smul_mem _ _ hu_orth),
      zero_add, (ℝ ∙ u)ᗮ.starProjection_eq_self_iff.mpr horth]
  have hw_perp_sub : (w_perp : E) = (ℝ ∙ u)ᗮ.orthogonalProjectionOnto (v - u) := by
    change (ℝ ∙ u)ᗮ.starProjection v = (ℝ ∙ u)ᗮ.starProjection (v - u)
    rw [map_sub, (ℝ ∙ u)ᗮ.starProjection_apply_eq_zero_iff.mpr hu_orth, sub_zero]
  have hvu_norm_le : ‖v - u‖ ≤ 2 * ‖(w_perp : E)‖ := by
    have hc : ⟪v - u, u⟫ = -(1 / 2 : ℝ) * ‖v - u‖ ^ 2 := by
      have hsq : ‖v - u‖ ^ 2 = 2 - 2 * ⟪v, u⟫ := by
        rw [norm_sub_sq_real, hu, hv]; ring
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hu]; linarith
    have hdecomp : ‖v - u‖ ^ 2 = ‖(w_perp : E)‖ ^ 2 + ⟪v - u, u⟫ ^ 2 := by
      have horth_u : (v - u) - (w_perp : E) = ⟪v - u, u⟫ • u := by
        rw [hw_eq, inner_sub_left, real_inner_self_eq_norm_sq, hu, one_pow]; module
      have hinner0 : ⟪(w_perp : E), ⟪v - u, u⟫ • u⟫ = 0 := by
        rw [real_inner_smul_right,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp w_perp.property, mul_zero]
      have hsq' := congrArg (fun z : E ↦ ‖z‖ ^ 2)
        (show v - u = (w_perp : E) + ⟪v - u, u⟫ • u by rw [← horth_u]; abel)
      rw [norm_add_sq_real, hinner0, mul_zero, add_zero, norm_smul, mul_pow, Real.norm_eq_abs, hu,
        one_pow, mul_one, sq_abs] at hsq'
      exact hsq'
    rw [hc] at hdecomp
    have hc_le : (-(1 / 2 : ℝ) * ‖v - u‖ ^ 2) ^ 2 ≤ (1 / 4 : ℝ) * ‖v - u‖ ^ 2 := by
      have hsq4 : ‖v - u‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg (v - u)]
      nlinarith [sq_nonneg (‖v - u‖ ^ 2), sq_nonneg ‖v - u‖]
    have hsq_le : ‖v - u‖ ^ 2 ≤ (2 * ‖(w_perp : E)‖) ^ 2 := by nlinarith
    nlinarith [norm_nonneg (v - u), norm_nonneg (w_perp : E)]
  let γ : ℝ → E := fun t ↦ u + t • (v - u)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ A := fun t ⟨ht0, ht1⟩ ↦ by
    have htri1 : ‖γ t‖ ≤ 1 + t * ‖v - u‖ := by
      calc ‖γ t‖ = ‖u + t • (v - u)‖ := rfl
        _ ≤ ‖u‖ + ‖t • (v - u)‖ := norm_add_le _ _
        _ = 1 + t * ‖v - u‖ := by rw [hu, norm_smul, Real.norm_of_nonneg ht0]
    have htri2 : 1 - t * ‖v - u‖ ≤ ‖γ t‖ := by
      have := norm_sub_le (u + t • (v - u)) (t • (v - u))
      rw [add_sub_cancel_right, hu, norm_smul, Real.norm_of_nonneg ht0] at this; linarith
    have h1 : t * ‖v - u‖ ≤ 1 / 2 :=
      (mul_le_mul ht1 hvu_half (norm_nonneg _) zero_le_one).trans_eq (by norm_num)
    refine ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith), fun hb ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hb; linarith
  have hu_mem : u ∈ A := by
    simpa [γ] using hγ_mem 0 ⟨le_rfl, zero_le_one⟩
  have hH_close : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (gradient K.innerSupportFun) (γ t) -
          fderiv ℝ (gradient K.innerSupportFun) u‖ ≤ ε / 4 := fun t ht ↦ by
    have hdist : dist (γ t) u < η := by
      rw [dist_eq_norm, show γ t - u = t • (v - u) by dsimp [γ]; abel, norm_smul,
        Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hvu_η
    rw [← dist_eq_norm]
    exact (hη (γ t) (hγ_mem t ht) u hu_mem hdist).le
  have hHu_eq : fderiv ℝ (gradient K.innerSupportFun) u (v - u) = (T w_perp : E) := by
    have hsplit : v - u = (w_perp : E) + ⟪v - u, u⟫ • u := by
      rw [hw_eq, inner_sub_left, real_inner_self_eq_norm_sq, hu, one_pow]; module
    conv_lhs => rw [hsplit]
    rw [map_add, map_smul, fderiv_gradient_self hKdiff hh_hom hu_ne, smul_zero, add_zero,
      coe_tangentialHessian_eq hKdiff hh_hom hu_ne w_perp]
  let F : ℝ → E := fun t ↦ gradient K.innerSupportFun (γ t)
  have hF_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt F (fderiv ℝ (gradient K.innerSupportFun) (γ t) (v - u)) t := fun t ht ↦ by
    have hgd : DifferentiableAt ℝ (gradient K.innerSupportFun) (γ t) :=
      ((hKdiff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
        (hA_sub (hγ_mem t ht)))).gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
    refine hgd.hasFDerivAt.comp_hasDerivAt t ?_
    change HasDerivAt (fun s ↦ u + s • (v - u)) _ t
    simpa [one_smul] using ((hasDerivAt_id t).smul_const (v - u)).const_add u
  have hF_cont : ContinuousOn (fun t ↦ fderiv ℝ (gradient K.innerSupportFun) (γ t) (v - u))
      (Icc 0 1) := by
    have hγ_cont : Continuous γ := by fun_prop
    exact ((continuousOn_fderiv_gradient_two' hKdiff).comp hγ_cont.continuousOn
      (fun t ht ↦ hA_sub (hγ_mem t ht))).clm_apply continuousOn_const
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hF_deriv t (by
    rw [Set.uIcc_of_le zero_le_one] at ht; exact ht))
    (hF_cont.mono (Set.uIcc_of_le zero_le_one).subset).intervalIntegrable
  have hsub_grad : gradient K.innerSupportFun v - gradient K.innerSupportFun u =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (gradient K.innerSupportFun) (γ t) (v - u) := by
    simpa [F, γ] using hftc1.symm
  refine ⟨?_, ?_⟩
  · have hproj_T : (ℝ ∙ u)ᗮ.orthogonalProjectionOnto (fderiv ℝ (gradient K.innerSupportFun) u
        (v - u)) = T w_perp := by
      rw [hHu_eq]
      refine Subtype.ext ?_
      change (ℝ ∙ u)ᗮ.starProjection (T w_perp : E) = (T w_perp : E)
      exact (ℝ ∙ u)ᗮ.starProjection_eq_self_iff.mpr (T w_perp).property
    have hdiff_norm : ‖(gradient K.innerSupportFun v - gradient K.innerSupportFun u) -
        fderiv ℝ (gradient K.innerSupportFun) u (v - u)‖ ≤ (ε / 4) * ‖v - u‖ := by
      have hconst : fderiv ℝ (gradient K.innerSupportFun) u (v - u) =
          ∫ _ in (0 : ℝ)..1, fderiv ℝ (gradient K.innerSupportFun) u (v - u) := by simp
      rw [hsub_grad, hconst]
      have hconst_int : IntervalIntegrable
          (fun _ : ℝ ↦ fderiv ℝ (gradient K.innerSupportFun) u (v - u)) volume 0 1 :=
        intervalIntegrable_const
      rw [← intervalIntegral.integral_sub
        (hF_cont.mono (Set.uIcc_of_le zero_le_one).subset).intervalIntegrable hconst_int]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (ε / 4) * ‖v - u‖)
        (fun t ht ↦ ?_)).trans_eq (by simp)
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hsub := ((fderiv ℝ (gradient K.innerSupportFun) (γ t) -
        fderiv ℝ (gradient K.innerSupportFun) u).le_opNorm (v - u)).trans
        (mul_le_mul_of_nonneg_right (hH_close t ⟨ht.1.le, ht.2⟩) (norm_nonneg _))
      simpa using hsub
    have hproj_sub : (((ℝ ∙ u)ᗮ.orthogonalProjectionOnto
        (gradient K.innerSupportFun v - gradient K.innerSupportFun u) - T w_perp :
          (ℝ ∙ u)ᗮ) : E) =
        ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto ((gradient K.innerSupportFun v -
          gradient K.innerSupportFun u) -
            fderiv ℝ (gradient K.innerSupportFun) u (v - u)) : E) := by
      rw [Submodule.coe_sub, ← hproj_T, ← Submodule.coe_sub, ← map_sub]
    dsimp only [T, w_perp] at hproj_sub
    rw [← Submodule.coe_sub, hproj_sub]
    calc ‖((ℝ ∙ u)ᗮ.orthogonalProjectionOnto ((gradient K.innerSupportFun v -
            gradient K.innerSupportFun u) -
              fderiv ℝ (gradient K.innerSupportFun) u (v - u)) : E)‖
        ≤ ‖(gradient K.innerSupportFun v - gradient K.innerSupportFun u) -
            fderiv ℝ (gradient K.innerSupportFun) u (v - u)‖ :=
          (ℝ ∙ u)ᗮ.norm_starProjection_apply_le _
      _ ≤ (ε / 4) * ‖v - u‖ := hdiff_norm
      _ ≤ (ε / 4) * (2 * ‖(w_perp : E)‖) := mul_le_mul_of_nonneg_left hvu_norm_le (by positivity)
      _ ≤ ε * ‖(w_perp : E)‖ := by nlinarith [norm_nonneg (w_perp : E)]
  · let G : ℝ → ℝ := fun t ↦ ⟪F t, u⟫
    let g' : ℝ → ℝ := fun t ↦ -t * ⟪fderiv ℝ (gradient K.innerSupportFun) (γ t) (v - u), v - u⟫
    have hG_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G (g' t) t := fun t ht ↦ by
      have hd0 : HasDerivAt G ⟪fderiv ℝ (gradient K.innerSupportFun) (γ t) (v - u), u⟫ t := by
        have hd := (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t (hF_deriv t ht)
        change HasDerivAt (fun s ↦ ⟪u, F s⟫)
          ⟪u, fderiv ℝ (gradient K.innerSupportFun) (γ t) (v - u)⟫ t at hd
        simpa only [G, real_inner_comm] using hd
      have hgt_ne : γ t ≠ 0 := hA_sub (hγ_mem t ht)
      have hsym := inner_fderiv_gradient_symm hKdiff hgt_ne
      have heul := fderiv_gradient_self hKdiff hh_hom hgt_ne
      have hHu_gt : fderiv ℝ (gradient K.innerSupportFun) (γ t) u =
          -(t • fderiv ℝ (gradient K.innerSupportFun) (γ t) (v - u)) := by
        have hu_sub : u = γ t - t • (v - u) := by dsimp [γ]; abel
        rw [congrArg (fderiv ℝ (gradient K.innerSupportFun) (γ t)) hu_sub, map_sub, map_smul,
          heul, zero_sub]
      have hid : ⟪fderiv ℝ (gradient K.innerSupportFun) (γ t) (v - u), u⟫ = g' t := by
        rw [hsym, hHu_gt, inner_neg_right, real_inner_smul_right, real_inner_comm]
        dsimp [g']; ring
      rwa [hid] at hd0
    have hg'_cont : ContinuousOn g' (Icc 0 1) :=
      (continuousOn_id.neg).mul (hF_cont.inner continuousOn_const)
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hG_deriv t (by
      rw [Set.uIcc_of_le zero_le_one] at ht; exact ht))
      (hg'_cont.mono (Set.uIcc_of_le zero_le_one).subset).intervalIntegrable
    have hself : ⟪gradient K.innerSupportFun u, u⟫ = K.innerSupportFun u :=
      inner_gradient_self_eq hKdiff hh_hom hu_ne
    have hG_sub : K.innerSupportFun u - ⟪gradient K.innerSupportFun v, u⟫ =
        ∫ t in (0 : ℝ)..1, t * ⟪fderiv ℝ (gradient K.innerSupportFun) (γ t) (v - u), v - u⟫ := by
      have hsub : G 1 - G 0 = ⟪gradient K.innerSupportFun v, u⟫ - K.innerSupportFun u := by
        dsimp [G, F, γ]; simp [hself]
      rw [← neg_sub (⟪gradient K.innerSupportFun v, u⟫) (K.innerSupportFun u), ← hsub, ← hftc2,
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp [g']; ring
    have hquad_eq : ⟪fderiv ℝ (gradient K.innerSupportFun) u (v - u), v - u⟫ =
        ⟪T w_perp, w_perp⟫ := by
      rw [hHu_eq]
      have hsplit : v - u = (w_perp : E) + ⟪v - u, u⟫ • u := by
        rw [hw_eq, inner_sub_left, real_inner_self_eq_norm_sq, hu, one_pow]; module
      conv_lhs => rw [hsplit]
      rw [inner_add_right, real_inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp
            (T w_perp).property, mul_zero, add_zero]
      rfl
    have hconst_int : ∫ t in (0 : ℝ)..1, t * ⟪T w_perp, w_perp⟫ =
        (1 / 2 : ℝ) * ⟪T w_perp, w_perp⟫ := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      norm_num
    have hi1 : IntervalIntegrable
        (fun t : ℝ ↦ t * ⟪fderiv ℝ (gradient K.innerSupportFun) (γ t) (v - u), v - u⟫)
        volume 0 1 :=
      ((continuousOn_id.mul (hF_cont.inner continuousOn_const)).mono
        (Set.uIcc_of_le zero_le_one).subset).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ t * ⟪T w_perp, w_perp⟫) volume 0 1 :=
      (continuous_id.mul continuous_const).intervalIntegrable 0 1
    rw [hG_sub, ← hconst_int, ← intervalIntegral.integral_sub hi1 hi2]
    have hnorm_diff : ∀ t ∈ Ioc (0 : ℝ) 1,
        ‖t * ⟪fderiv ℝ (gradient K.innerSupportFun) (γ t) (v - u), v - u⟫ -
            t * ⟪T w_perp, w_perp⟫‖ ≤ (ε / 4) * ‖v - u‖ ^ 2 := fun t ht ↦ by
      rw [← hquad_eq, ← mul_sub, ← inner_sub_left, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg ht.1.le]
      have h1 : |⟪(fderiv ℝ (gradient K.innerSupportFun) (γ t) -
            fderiv ℝ (gradient K.innerSupportFun) u) (v - u), v - u⟫| ≤
          (ε / 4) * ‖v - u‖ ^ 2 := by
        calc |⟪(fderiv ℝ (gradient K.innerSupportFun) (γ t) -
                fderiv ℝ (gradient K.innerSupportFun) u) (v - u), v - u⟫|
            ≤ ‖(fderiv ℝ (gradient K.innerSupportFun) (γ t) -
                fderiv ℝ (gradient K.innerSupportFun) u) (v - u)‖ * ‖v - u‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ((ε / 4) * ‖v - u‖) * ‖v - u‖ := by
              gcongr
              exact ((fderiv ℝ (gradient K.innerSupportFun) (γ t) -
                fderiv ℝ (gradient K.innerSupportFun) u).le_opNorm (v - u)).trans
                (mul_le_mul_of_nonneg_right (hH_close t ⟨ht.1.le, ht.2⟩) (norm_nonneg _))
          _ = (ε / 4) * ‖v - u‖ ^ 2 := by ring
      simpa using mul_le_mul_of_nonneg_left h1 ht.1.le |>.trans
        (mul_le_of_le_one_left (by positivity) ht.2)
    calc |(∫ t in (0 : ℝ)..1,
            (t * ⟪fderiv ℝ (gradient K.innerSupportFun) (γ t) (v - u), v - u⟫ -
              t * ⟪T w_perp, w_perp⟫))|
        = ‖∫ t in (0 : ℝ)..1,
            (t * ⟪fderiv ℝ (gradient K.innerSupportFun) (γ t) (v - u), v - u⟫ -
              t * ⟪T w_perp, w_perp⟫)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ((ε / 4) * ‖v - u‖ ^ 2) * |1 - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht ↦ hnorm_diff t (by
            rwa [Set.uIoc_of_le zero_le_one] at ht))
      _ = (ε / 4) * ‖v - u‖ ^ 2 := by simp
      _ ≤ (ε / 4) * (2 * ‖(w_perp : E)‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hvu_norm_le 2) (by positivity)
      _ = ε * ‖(w_perp : E)‖ ^ 2 := by ring

end UniformEstimates

/-! ### 3. Tangential Projection Bi-Lipschitz Bounds -/

section CapProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Orthogonal projection of `x - gradient K.innerSupportFun u` onto the tangent hyperplane
`(ℝ ∙ u)ᗮ` at direction `u`. -/
def capProj (K : ConvexBody E) (u : E) (x : E) : (ℝ ∙ u)ᗮ :=
  (ℝ ∙ u)ᗮ.orthogonalProjectionOnto (x - gradient K.innerSupportFun u)

/-- Definitional unfolding of `ConvexBody.capProj`. -/
theorem capProj_def (K : ConvexBody E) (u x : E) :
    K.capProj u x = (ℝ ∙ u)ᗮ.orthogonalProjectionOnto (x - gradient K.innerSupportFun u) := (rfl)

/-- `K.capProj u` is `1`-Lipschitz on `E`. -/
theorem lipschitzWith_capProj (K : ConvexBody E) (u : E) : LipschitzWith 1 (K.capProj u) := by
  have hiso : Isometry (fun x : E ↦ x - gradient K.innerSupportFun u) :=
    Isometry.of_dist_eq fun a b ↦ by simp [dist_eq_norm]
  change LipschitzWith 1
    ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto ∘ fun x : E ↦ x - gradient K.innerSupportFun u)
  simpa only [one_mul] using (ℝ ∙ u)ᗮ.lipschitzWith_orthogonalProjectionOnto.comp hiso.lipschitzWith

private lemma norm_sq_eq_norm_capProj_sq_add_inner_sq (K : ConvexBody E) {u : E} (hu : ‖u‖ = 1)
    (x y : E) :
    ‖x - y‖ ^ 2 = ‖K.capProj u x - K.capProj u y‖ ^ 2 + ⟪x - y, u⟫ ^ 2 := by
  let H : Submodule ℝ E := (ℝ ∙ u)ᗮ
  have hu_orth : u ∈ Hᗮ :=
    Submodule.le_orthogonal_orthogonal (ℝ ∙ u) (Submodule.mem_span_singleton_self u)
  have hproj_sub : ((K.capProj u x - K.capProj u y : H) : E) = H.starProjection (x - y) := by
    rw [Submodule.coe_sub, capProj_def, capProj_def]
    change H.starProjection (x - gradient K.innerSupportFun u) -
        H.starProjection (y - gradient K.innerSupportFun u) = H.starProjection (x - y)
    rw [← map_sub]; congr 1; abel
  have hsplit : x - y = (H.starProjection (x - y)) + ⟪x - y, u⟫ • u := by
    have h0 : (x - y) - ⟪x - y, u⟫ • u ∈ H := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self]
    have hsp := H.starProjection_eq_self_iff.mpr h0
    rw [map_sub, map_smul, H.starProjection_apply_eq_zero_iff.mpr hu_orth, smul_zero, sub_zero]
      at hsp
    rw [hsp]; abel
  have horth : ⟪H.starProjection (x - y), ⟪x - y, u⟫ • u⟫ = 0 := by
    rw [← hproj_sub, real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (K.capProj u x - K.capProj u y).property,
      mul_zero]
  calc ‖x - y‖ ^ 2
      = ‖(H.starProjection (x - y) : E) + ⟪x - y, u⟫ • u‖ ^ 2 := by rw [← hsplit]
    _ = ‖(H.starProjection (x - y) : E)‖ ^ 2 + ‖⟪x - y, u⟫ • u‖ ^ 2 := by
        rw [norm_add_sq_real, horth, mul_zero, add_zero]
    _ = ‖K.capProj u x - K.capProj u y‖ ^ 2 + ⟪x - y, u⟫ ^ 2 := by
        rw [← hproj_sub, Submodule.norm_coe, norm_smul, mul_pow, Real.norm_eq_abs, hu, one_pow,
          mul_one, sq_abs]

/-- **Bi-Lipschitz equivalence of `K.capProj u` on `K.boundaryCap u r`**: for `‖u‖ = 1` and small
`r > 0`, `μHE[d-1](K.boundaryCap u r)` is bounded below by
`volume (K.capProj u '' K.boundaryCap u r)` and above by `(1 - δ ^ 2)^(-(d-1)/2)` times the
projected volume, where `δ = ℓ * √(2 * M * r)`. -/
theorem IsC2Plus.boundaryCap_biLipschitz_proj [MeasurableSpace E] [BorelSpace E]
    {K : ConvexBody E} (hK : K.IsC2Plus) (hdim : 2 ≤ Module.finrank ℝ E)
    {M ℓ : ℝ} (houter : ∀ {u : E}, ‖u‖ = 1 →
      (K : Set E) ⊆ Metric.closedBall (gradient K.innerSupportFun u - M • u) M)
    (hlip : ∀ x ∈ frontier (K : Set E), ∀ y ∈ frontier (K : Set E),
      ‖K.outerNormal (hK.isSmooth hdim) x - K.outerNormal (hK.isSmooth hdim) y‖ ≤ ℓ * ‖x - y‖)
    {u : E} (hu : ‖u‖ = 1) {r : ℝ}
    (hδ : ℓ * Real.sqrt (2 * M * r) < 1) (hℓ : 0 ≤ ℓ) :
    let δ := ℓ * Real.sqrt (2 * M * r)
    let L := (Real.sqrt (1 - δ ^ 2))⁻¹
    (∀ x ∈ K.boundaryCap u r, ∀ y ∈ K.boundaryCap u r,
      dist x y ≤ L * dist (K.capProj u x) (K.capProj u y)) ∧
    (volume : Measure (ℝ ∙ u)ᗮ) (K.capProj u '' K.boundaryCap u r) ≤
      μHE[Module.finrank ℝ E - 1] (K.boundaryCap u r) ∧
    μHE[Module.finrank ℝ E - 1] (K.boundaryCap u r) ≤
      ENNReal.ofReal (L ^ (Module.finrank ℝ E - 1)) *
        (volume : Measure (ℝ ∙ u)ᗮ) (K.capProj u '' K.boundaryCap u r) := by
  classical
  have hSmooth := hK.isSmooth hdim
  let H : Submodule ℝ E := (ℝ ∙ u)ᗮ
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  have hfin_H : Module.finrank ℝ H = Module.finrank ℝ E - 1 := by
    change Module.finrank ℝ (ℝ ∙ u)ᗮ = Module.finrank ℝ E - 1
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu_ne] at hsum; omega
  let δ := ℓ * Real.sqrt (2 * M * r)
  have hδ_nn : 0 ≤ δ := mul_nonneg hℓ (Real.sqrt_nonneg _)
  have hsub_pos : 0 < 1 - δ ^ 2 := by nlinarith
  let L : ℝ := (Real.sqrt (1 - δ ^ 2))⁻¹
  have hL_pos : 0 < L := inv_pos.mpr (Real.sqrt_pos.mpr hsub_pos)
  have hdist_le : ∀ x ∈ K.boundaryCap u r, ∀ y ∈ K.boundaryCap u r,
      dist x y ≤ L * dist (K.capProj u x) (K.capProj u y) := fun x hx y hy ↦ by
    have hnorm_close (z : E) (hz : z ∈ K.boundaryCap u r) :
        ‖u - K.outerNormal hSmooth z‖ ≤ δ := by
      have hz_d := hK.norm_sub_gradient_le_of_mem_boundaryCap houter hu hz
      have hz_len : ‖z - gradient K.innerSupportFun u‖ ≤ Real.sqrt (2 * M * r) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hz_d
      have hlip_z := hlip (gradient K.innerSupportFun u) (hK.mem_frontier_gradient hu) z hz.1
      rw [hK.outerNormal_gradient hdim hu, norm_sub_rev (gradient K.innerSupportFun u) z] at hlip_z
      exact hlip_z.trans (mul_le_mul_of_nonneg_left hz_len hℓ)
    have hx_mem : x ∈ (K : Set E) := (frontier_subset_closure.trans_eq K.isClosed.closure_eq) hx.1
    have hy_mem : y ∈ (K : Set E) := (frontier_subset_closure.trans_eq K.isClosed.closure_eq) hy.1
    have hinner_abs : |⟪x - y, u⟫| ≤ δ * ‖x - y‖ := by
      rw [abs_le]; constructor
      · have hsupp := K.inner_le_outerNormal hSmooth hx.1 hy_mem
        have h1 : ⟪y - x, K.outerNormal hSmooth x⟫ ≤ 0 := by
          rw [inner_sub_left, real_inner_comm (K.outerNormal hSmooth x) y,
            real_inner_comm (K.outerNormal hSmooth x) x] at *
          linarith
        have h2 : ⟪y - x, u⟫ ≤ ‖y - x‖ * ‖u - K.outerNormal hSmooth x‖ := by
          rw [show ⟪y - x, u⟫ = ⟪y - x, K.outerNormal hSmooth x⟫ +
              ⟪y - x, u - K.outerNormal hSmooth x⟫ by rw [← inner_add_right, add_sub_cancel]]
          linarith [real_inner_le_norm (y - x) (u - K.outerNormal hSmooth x)]
        have h3 : ⟪y - x, u⟫ ≤ δ * ‖x - y‖ := by
          rw [norm_sub_rev] at h2
          exact h2.trans ((mul_le_mul_of_nonneg_left (hnorm_close x hx) (norm_nonneg _)).trans_eq
            (mul_comm _ _))
        rw [inner_sub_left] at h3 ⊢; linarith
      · have hsupp := K.inner_le_outerNormal hSmooth hy.1 hx_mem
        have h1 : ⟪x - y, K.outerNormal hSmooth y⟫ ≤ 0 := by
          rw [inner_sub_left, real_inner_comm (K.outerNormal hSmooth y) x,
            real_inner_comm (K.outerNormal hSmooth y) y] at *
          linarith
        have h2 : ⟪x - y, u⟫ ≤ ‖x - y‖ * ‖u - K.outerNormal hSmooth y‖ := by
          rw [show ⟪x - y, u⟫ = ⟪x - y, K.outerNormal hSmooth y⟫ +
              ⟪x - y, u - K.outerNormal hSmooth y⟫ by rw [← inner_add_right, add_sub_cancel]]
          linarith [real_inner_le_norm (x - y) (u - K.outerNormal hSmooth y)]
        exact h2.trans ((mul_le_mul_of_nonneg_left (hnorm_close y hy) (norm_nonneg _)).trans_eq
          (mul_comm _ _))
    have hsq_inner : ⟪x - y, u⟫ ^ 2 ≤ δ ^ 2 * ‖x - y‖ ^ 2 := by
      calc ⟪x - y, u⟫ ^ 2 = |⟪x - y, u⟫| ^ 2 := (sq_abs _).symm
        _ ≤ (δ * ‖x - y‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hinner_abs 2
        _ = δ ^ 2 * ‖x - y‖ ^ 2 := by ring
    have hsq_proj := norm_sq_eq_norm_capProj_sq_add_inner_sq K hu x y
    have hmain : (1 - δ ^ 2) * ‖x - y‖ ^ 2 ≤ ‖K.capProj u x - K.capProj u y‖ ^ 2 := by linarith
    have hdiv : ‖x - y‖ ^ 2 ≤ (L * ‖K.capProj u x - K.capProj u y‖) ^ 2 := by
      rw [mul_pow, show L ^ 2 = (1 - δ ^ 2)⁻¹ by
        dsimp [L]; rw [inv_pow, Real.sq_sqrt hsub_pos.le]]
      exact (le_inv_mul_iff₀ hsub_pos).mpr (by linarith)
    rw [dist_eq_norm, dist_eq_norm]
    nlinarith [norm_nonneg (x - y),
      mul_nonneg hL_pos.le (norm_nonneg (K.capProj u x - K.capProj u y))]
  refine ⟨hdist_le, ?_, ?_⟩
  · have hlip_proj := (K.lipschitzWith_capProj u).lipschitzOnWith (s := K.boundaryCap u r)
      |>.euclideanHausdorffMeasure_image_le (Module.finrank ℝ E - 1)
    rw [ENNReal.coe_one, one_pow, one_mul, ← hfin_H,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hfin_H] at hlip_proj
    exact hlip_proj
  · by_cases hemp : (K.boundaryCap u r).Nonempty
    · have : Nonempty E := ⟨hemp.some⟩
      let g : H → E := Function.invFunOn (K.capProj u) (K.boundaryCap u r)
      let L_nn : ℝ≥0 := ⟨L, hL_pos.le⟩
      have hg_lip : LipschitzOnWith L_nn g (K.capProj u '' K.boundaryCap u r) := by
        refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
        obtain ⟨x₁, hx₁, rfl⟩ := hz₁
        obtain ⟨x₂, hx₂, rfl⟩ := hz₂
        have hg1_mem : g (K.capProj u x₁) ∈ K.boundaryCap u r :=
          Function.invFunOn_mem ⟨x₁, hx₁, rfl⟩
        have hg2_mem : g (K.capProj u x₂) ∈ K.boundaryCap u r :=
          Function.invFunOn_mem ⟨x₂, hx₂, rfl⟩
        have hg1_eq : K.capProj u (g (K.capProj u x₁)) = K.capProj u x₁ :=
          Function.invFunOn_eq ⟨x₁, hx₁, rfl⟩
        have hg2_eq : K.capProj u (g (K.capProj u x₂)) = K.capProj u x₂ :=
          Function.invFunOn_eq ⟨x₂, hx₂, rfl⟩
        have hd := hdist_le _ hg1_mem _ hg2_mem
        rwa [hg1_eq, hg2_eq] at hd
      have hinj : InjOn (K.capProj u) (K.boundaryCap u r) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
        have hd := hdist_le x₁ hx₁ x₂ hx₂
        rw [heq, dist_self, mul_zero] at hd
        exact dist_le_zero.mp hd
      have himg_g : g '' (K.capProj u '' K.boundaryCap u r) = K.boundaryCap u r := by
        ext x; constructor
        · rintro ⟨z, hz, rfl⟩; exact Function.invFunOn_mem hz
        · intro hx
          refine ⟨K.capProj u x, ⟨x, hx, rfl⟩, ?_⟩
          exact hinj (Function.invFunOn_mem ⟨x, hx, rfl⟩) hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)
      have hmeas := hg_lip.euclideanHausdorffMeasure_image_le (Module.finrank ℝ E - 1)
      have hLnn : ((L_nn : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal L := by
        rw [ENNReal.ofReal_eq_coe_nnreal hL_pos.le]; rfl
      rw [himg_g, ← hfin_H, InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hfin_H,
        hLnn, ← ENNReal.ofReal_pow hL_pos.le] at hmeas
      exact hmeas
    · rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty]
      exact bot_le

end CapProj

/-! ### 4. Non-Vacuity Witness -/

section Witnesses

/-- Active witness on `ConvexBody.closedUnitBall (EuclideanSpace ℝ (Fin 2))`: for `u = e₀`, `u`
lies in `(closedUnitBall (EuclideanSpace ℝ (Fin 2))).boundaryCap u (1 / 2)` while `-u` does not. -/
theorem boundaryCap_unitBall_two_witness :
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    u ∈ (closedUnitBall (EuclideanSpace ℝ (Fin 2))).boundaryCap u (1 / 2) ∧
      -u ∉ (closedUnitBall (EuclideanSpace ℝ (Fin 2))).boundaryCap u (1 / 2) := by
  dsimp only
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  have hfr : u ∈ frontier
      (closedUnitBall (EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_closedUnitBall, frontier_closedBall 0 one_ne_zero, mem_sphere_zero_iff_norm]
    exact hu
  refine ⟨⟨hfr, ?_⟩, fun hmem ↦ ?_⟩
  · rw [mem_ofPred_eq, innerSupportFun_closedUnitBall, real_inner_self_eq_norm_sq, hu]; norm_num
  · rw [mem_boundaryCap_iff, innerSupportFun_closedUnitBall, inner_neg_left,
      real_inner_self_eq_norm_sq, hu] at hmem
    norm_num at hmem

end Witnesses

end ConvexBody
