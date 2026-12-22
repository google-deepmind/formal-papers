module

public import PaperLib.Geometry.SmoothBoundary.C1Domains

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Dimension-Free `C¹` Inward and Outward Unit Normals

This module characterizes inward and outward unit normal vector fields on `C¹`-bounded domains
`Ω ⊆ ℝⁿ` in **all** ambient dimensions `n : ℕ` (including `n = 1`), proves uniqueness, existence,
and boundary continuity of `boundaryInwardUnitNormal` and `boundaryOutwardUnitNormal` along
`frontier Ω`, computes explicit normals on Euclidean balls and 1D intervals, and proves that
`c1NonSmoothDomain` is not a smooth bounded domain (`IsSmoothBoundedDomain`).

## Main declarations

* `EuclideanDomain.hasInwardUnitNormalAt_iff_of_c1DefiningFunction`,
  `EuclideanDomain.boundaryOutwardUnitNormal_eq_of_c1DefiningFunction`
* `EuclideanDomain.IsC1BoundedDomain.hasInwardUnitNormalAt_unique`,
  `EuclideanDomain.IsC1BoundedDomain.hasInwardUnitNormalAt_boundaryInwardUnitNormal`,
  `EuclideanDomain.IsC1BoundedDomain.hasInwardUnitNormalAt_iff_eq_boundaryInwardUnitNormal`,
  `EuclideanDomain.IsC1BoundedDomain.norm_boundaryInwardUnitNormal`,
  `EuclideanDomain.IsC1BoundedDomain.norm_boundaryOutwardUnitNormal`,
  `EuclideanDomain.IsC1BoundedDomain.boundaryOutwardUnitNormal_eq_of_definingFunction`,
  `EuclideanDomain.IsC1BoundedDomain.continuousOn_boundaryOutwardUnitNormal`,
  `EuclideanDomain.IsC1BoundedDomain.continuousOn_boundaryInwardUnitNormal`,
  `EuclideanDomain.IsC1BoundedDomain.exists_c1_frontier_curve`
* `EuclideanDomain.boundaryOutwardUnitNormal_ball_of_pos`,
  `EuclideanDomain.boundaryOutwardUnitNormal_closedBall_of_pos`,
  `EuclideanDomain.frontier_Ioo_oneDim`,
  `EuclideanDomain.boundaryOutwardUnitNormal_Ioo_oneDim_left`,
  `EuclideanDomain.boundaryOutwardUnitNormal_Ioo_oneDim_right`
* `EuclideanDomain.not_isSmoothBoundedDomain_c1NonSmoothDomain`

## References

* Mohamed Camil Belhadjoudja, *Backstepping Control of First-Order Hyperbolic Equations in
  Arbitrary Dimensions with Non-Trapping Characteristics*, arXiv:2605.25217 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Real
open TauCeti.PDE

namespace EuclideanDomain

/-! ### Dimension-Free `C¹` Inward and Outward Unit Normals -/

section C1Normals

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

private lemma eq_zero_of_mem_frontier_of_definingFunction
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hΩopen : IsOpen Ω) (hV : IsOpen V) (hyV : y ∈ V)
    (hyfr : y ∈ frontier Ω) (hφcont : Continuous φ) (hchart : V ∩ Ω = V ∩ {z | φ z < 0}) :
    φ y = 0 := by
  have hnot_lt : ¬ φ y < 0 := fun hlt ↦ by
    have hyΩ : y ∈ Ω := (hchart.symm ▸ ⟨hyV, hlt⟩ : y ∈ V ∩ Ω).2
    exact hyfr.2 (hΩopen.interior_eq.symm ▸ hyΩ)
  have hle : φ y ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hopen : IsOpen (V ∩ {z | 0 < φ z}) := hV.inter (isOpen_lt continuous_const hφcont)
    obtain ⟨z, ⟨hzV, hzpos⟩, hzΩ⟩ := mem_closure_iff.mp hyfr.1 _ hopen ⟨hyV, hpos⟩
    have hzlt : φ z < 0 := (hchart ▸ ⟨hzV, hzΩ⟩ : z ∈ V ∩ {w | φ w < 0}).2
    change 0 < φ z at hzpos
    linarith
  linarith

private lemma mem_frontier_of_c1DefiningFunction
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hΩopen : IsOpen Ω) (hV : IsOpen V) (hyV : y ∈ V)
    (hφ : ContDiff ℝ 1 φ) (hφy : φ y = 0) (hgrady : gradient φ y ≠ 0)
    (hchart : V ∩ Ω = V ∩ {z | φ z < 0}) :
    y ∈ frontier Ω := by
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have hderiv : HasDerivAt (fun t : ℝ ↦ φ (y + t • (-gradient φ y)))
        (-‖gradient φ y‖ ^ 2) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ y + t • (-gradient φ y)) (-gradient φ y) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-gradient φ y)).const_add y
      have hφ_at : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ y))
          (y + (0 : ℝ) • (-gradient φ y)) := by
        simpa using hasGradientAt_iff_hasFDerivAt.mp
          (hφ.differentiable one_ne_zero y).hasGradientAt
      have h1 : HasDerivAt (fun t : ℝ ↦ φ (y + t • (-gradient φ y)))
          (InnerProductSpace.toDual ℝ _ (gradient φ y) (-gradient φ y)) 0 :=
        hφ_at.comp_hasDerivAt (0 : ℝ) hlin
      simpa only [InnerProductSpace.toDual_apply_apply, inner_neg_right,
        real_inner_self_eq_norm_sq] using h1
    have hneg_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ (y + t • (-gradient φ y)) < 0 := by
      have hlt : -‖gradient φ y‖ ^ 2 < 0 :=
        neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hgrady))
      filter_upwards [hderiv.tendsto_slope_zero_right.eventually (gt_mem_nhds hlt),
        self_mem_nhdsWithin] with t ht htpos
      simp only [zero_add, zero_smul, add_zero, hφy, sub_zero, smul_eq_mul] at ht
      have hpos_inv : 0 < t⁻¹ := inv_pos.mpr htpos
      nlinarith
    have hV_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), y + t • (-gradient φ y) ∈ V :=
      ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
        (by simpa using hV.mem_nhds hyV)).filter_mono nhdsWithin_le_nhds
    have hball_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (y + t • (-gradient φ y)) y < ε := by
      have hcont : ContinuousAt (fun t : ℝ ↦ dist (y + t • (-gradient φ y)) y) 0 :=
        ((continuous_const.add (continuous_id.smul continuous_const)).dist
          continuous_const).continuousAt
      have hmem : Iio ε ∈ 𝓝 (dist (y + (0 : ℝ) • (-gradient φ y)) y) := by
        simpa [dist_self] using Iio_mem_nhds hε
      exact (hcont.eventually hmem).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, htneg, htV, htball⟩ := (hneg_ev.and (hV_ev.and hball_ev)).exists
    exact ⟨y + t • (-gradient φ y),
      (hchart.symm ▸ ⟨htV, htneg⟩ : y + t • (-gradient φ y) ∈ V ∩ Ω).2,
      dist_comm (y + t • (-gradient φ y)) y ▸ htball⟩
  · rw [hΩopen.interior_eq]
    intro hyΩ
    have hlt : φ y < 0 := (hchart ▸ ⟨hyV, hyΩ⟩ : y ∈ V ∩ {z | φ z < 0}).2
    change φ y < 0 at hlt
    linarith

private lemma norm_neg_inv_smul_gradient_eq_one {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hgrad : gradient φ x ≠ 0) :
    ‖-(‖gradient φ x‖⁻¹ • gradient φ x)‖ = 1 := by
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hgrad)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgrad)]

/-- Dimension-free characterization of `HasInwardUnitNormalAt` via any local `C¹` defining
function `(V, φ)` in **any** dimension `n : ℕ` (including `n = 1`): for `x ∈ V ∩ frontier Ω` with
`φ x = 0` and `gradient φ x ≠ 0`, `ν` is an inward unit normal at `x` if and only if
`ν = -(‖gradient φ x‖⁻¹ • gradient φ x)`. -/
theorem hasInwardUnitNormalAt_iff_of_c1DefiningFunction
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hΩopen : IsOpen Ω)
    (hV : IsOpen V) (hxV : x ∈ V) (hxfr : x ∈ frontier Ω) (hφ : ContDiff ℝ 1 φ)
    (hφ0 : φ x = 0) (hgrad : gradient φ x ≠ 0) (hchart : V ∩ Ω = V ∩ {y | φ y < 0})
    (ν : EuclideanSpace ℝ (Fin n)) :
    HasInwardUnitNormalAt Ω ν x ↔ ν = -(‖gradient φ x‖⁻¹ • gradient φ x) := by
  set ν₀ : EuclideanSpace ℝ (Fin n) := -(‖gradient φ x‖⁻¹ • gradient φ x)
  have hν₀_norm : ‖ν₀‖ = 1 := norm_neg_inv_smul_gradient_eq_one hgrad
  have hgrad_colin0 : gradient φ x = (-‖gradient φ x‖) • ν₀ := by
    rw [show ν₀ = -(‖gradient φ x‖⁻¹ • gradient φ x) from rfl, smul_neg, neg_smul, neg_neg,
      smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hgrad), one_smul]
  constructor
  · intro hν
    obtain ⟨-, hνnorm, ⟨ε, hε, hray⟩, htan⟩ := hasInwardUnitNormalAt_iff.mp hν
    have horth : ∀ τ : EuclideanSpace ℝ (Fin n),
        inner ℝ τ ν = 0 → inner ℝ (gradient φ x) τ = 0 := by
      intro τ hτ
      obtain ⟨γ, hγ0, hγderiv, hγfr⟩ := htan τ hτ
      have hγV : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ V :=
        hγderiv.continuousAt.eventually (hV.mem_nhds (by rwa [hγ0]))
      have hφγ : (fun r ↦ φ (γ r)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
        filter_upwards [hγfr, hγV] with r hrfr hrV
        exact eq_zero_of_mem_frontier_of_definingFunction hΩopen hV hrV hrfr hφ.continuous hchart
      have hderiv0 : deriv (fun r ↦ φ (γ r)) 0 = 0 := by
        rw [hφγ.deriv_eq]; simp
      have hφ_at : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x)) (γ 0) := by
        rw [hγ0]
        exact hasGradientAt_iff_hasFDerivAt.mp (hφ.differentiable one_ne_zero x).hasGradientAt
      have hcomp := hφ_at.comp_hasDerivAt (0 : ℝ) hγderiv
      have hval : deriv (fun r ↦ φ (γ r)) 0 = inner ℝ (gradient φ x) τ := by
        change deriv (φ ∘ γ) 0 = inner ℝ (gradient φ x) τ
        rw [hcomp.deriv, InnerProductSpace.toDual_apply_apply]
      linarith
    set c : ℝ := inner ℝ (gradient φ x) ν
    have hw_orth : inner ℝ (gradient φ x - c • ν) ν = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hνnorm]
      simp [c]
    have hgrad_colin : gradient φ x = c • ν := by
      have h0 := horth (gradient φ x - c • ν) hw_orth
      have hsq : inner ℝ (gradient φ x - c • ν) (gradient φ x - c • ν) = 0 := by
        rw [inner_sub_right, inner_smul_right, hw_orth, mul_zero, sub_zero, real_inner_comm, h0]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hsq)
    have hc_le : c ≤ 0 := by
      have hray_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), φ (x + r • ν) < 0 := by
        have hV_ev : ∀ᶠ r in 𝓝 (0 : ℝ), x + r • ν ∈ V :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
            (by simpa using hV.mem_nhds hxV)
        filter_upwards [nhdsWithin_le_nhds hV_ev, Ioo_mem_nhdsGT hε] with r hrV hrIoo
        exact (hchart ▸ ⟨hrV, hray r hrIoo⟩ : x + r • ν ∈ V ∩ {z | φ z < 0}).2
      have hslope :
          ∀ᶠ r in 𝓝[>] (0 : ℝ), r⁻¹ • (φ (x + (0 + r) • ν) - φ (x + (0 : ℝ) • ν)) ≤ 0 := by
        filter_upwards [hray_ev, self_mem_nhdsWithin] with r hr hrpos
        simp only [zero_add, zero_smul, add_zero, hφ0, sub_zero, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hrpos)) hr.le
      have hderiv : HasDerivAt (fun r : ℝ ↦ φ (x + r • ν)) c 0 := by
        have hlin : HasDerivAt (fun r : ℝ ↦ x + r • ν) ν (0 : ℝ) := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add x
        have hφ_at :
            HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x)) (x + (0 : ℝ) • ν) := by
          simpa using
            hasGradientAt_iff_hasFDerivAt.mp (hφ.differentiable one_ne_zero x).hasGradientAt
        have h1 : HasDerivAt (fun r : ℝ ↦ φ (x + r • ν))
            (InnerProductSpace.toDual ℝ _ (gradient φ x) ν) 0 :=
          hφ_at.comp_hasDerivAt (0 : ℝ) hlin
        simpa only [InnerProductSpace.toDual_apply_apply, c] using h1
      exact le_of_tendsto hderiv.tendsto_slope_zero_right hslope
    have hc_ne : c ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hgrad_colin; exact hgrad hgrad_colin
    have hc_neg : c < 0 := lt_of_le_of_ne hc_le hc_ne
    have hnorm_grad : ‖gradient φ x‖ = -c := by
      rw [hgrad_colin, norm_smul, Real.norm_eq_abs, abs_of_neg hc_neg, hνnorm, mul_one]
    change ν = ν₀
    rw [show ν₀ = -(‖gradient φ x‖⁻¹ • gradient φ x) from rfl, hnorm_grad, hgrad_colin, smul_smul]
    have hinv : (-c)⁻¹ * c = -1 := by field_simp [hc_ne]
    rw [hinv, neg_smul, one_smul, neg_neg]
  · rintro rfl
    refine hasInwardUnitNormalAt_iff.mpr ⟨hxfr, hν₀_norm, ?_, ?_⟩
    · have hderiv_ray : HasDerivAt (fun r : ℝ ↦ φ (x + r • ν₀)) (-‖gradient φ x‖) 0 := by
        have hlin : HasDerivAt (fun r : ℝ ↦ x + r • ν₀) ν₀ (0 : ℝ) := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν₀).const_add x
        have hφ_at :
            HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x)) (x + (0 : ℝ) • ν₀) := by
          simpa using
            hasGradientAt_iff_hasFDerivAt.mp (hφ.differentiable one_ne_zero x).hasGradientAt
        have h1 : HasDerivAt (fun r : ℝ ↦ φ (x + r • ν₀))
            (InnerProductSpace.toDual ℝ _ (gradient φ x) ν₀) 0 :=
          hφ_at.comp_hasDerivAt (0 : ℝ) hlin
        have hinner : InnerProductSpace.toDual ℝ _ (gradient φ x) ν₀ = -‖gradient φ x‖ := by
          rw [InnerProductSpace.toDual_apply_apply]
          nth_rw 1 [hgrad_colin0]
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν₀_norm]
          ring
        rwa [hinner] at h1
      have hneg_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), φ (x + r • ν₀) < 0 := by
        have hlt : -‖gradient φ x‖ < 0 := neg_lt_zero.mpr (norm_pos_iff.mpr hgrad)
        filter_upwards [hderiv_ray.tendsto_slope_zero_right.eventually (gt_mem_nhds hlt),
          self_mem_nhdsWithin] with r hr hrpos
        simp only [zero_add, zero_smul, add_zero, hφ0, sub_zero, smul_eq_mul] at hr
        have hr_inv : 0 < r⁻¹ := inv_pos.mpr hrpos
        nlinarith
      have hV_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), x + r • ν₀ ∈ V :=
        ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
          (by simpa using hV.mem_nhds hxV)).filter_mono nhdsWithin_le_nhds
      obtain ⟨ε, hε, hε_sub⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp (hV_ev.and hneg_ev))
      refine ⟨ε, hε, fun r hr ↦ ?_⟩
      have hdist : dist r 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
        exact hr.2
      exact (hchart.symm ▸ hε_sub hdist hr.1 : x + r • ν₀ ∈ V ∩ Ω).2
    · intro τ hτ
      let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, φ (x + p.1 • τ + p.2 • ν₀))
      have haff_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ x + p.1 • τ + p.2 • ν₀) :=
        ((contDiff_const (c := x)).add
          ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).smul contDiff_const)).add
            ((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).smul contDiff_const)
      have hF_cd : ContDiff ℝ 1 F := contDiff_fst.prodMk (hφ.comp haff_cd)
      let d : ℝ := -‖gradient φ x‖
      have hd_ne : d ≠ 0 := neg_ne_zero.mpr (norm_ne_zero_iff.mpr hgrad)
      let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
        ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
          (ContinuousLinearEquiv.smulLeft (Units.mk0 d hd_ne) : ℝ ≃L[ℝ] ℝ)
      have hF_deriv : HasFDerivAt F (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (0, 0) := by
        let A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight τ +
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ν₀
        have haff : HasFDerivAt (fun p : ℝ × ℝ ↦ x + p.1 • τ + p.2 • ν₀) A (0, 0) := by
          have heq : (fun p : ℝ × ℝ ↦ x + p.1 • τ + p.2 • ν₀) = fun p ↦ x + A p := by
            ext p i
            simp [A, add_assoc]
          rw [heq]
          simpa using A.hasFDerivAt.const_add x
        have hφ_at : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x))
            (x + (0 : ℝ) • τ + (0 : ℝ) • ν₀) := by
          simpa using
            hasGradientAt_iff_hasFDerivAt.mp (hφ.differentiable one_ne_zero x).hasGradientAt
        have hcomp := hφ_at.comp (0, 0) haff
        have hpair := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk hcomp
        refine hpair.congr_fderiv ?_
        refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_
        · simp [L]
        · simp only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
            add_apply, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.prodCongr_apply,
            InnerProductSpace.toDual_apply_apply, A]
          rw [hgrad_colin0, inner_add_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right, real_inner_comm τ ν₀, hτ,
            real_inner_self_eq_norm_sq, hν₀_norm]
          simp [d]
      have hF_strict : HasStrictFDerivAt F (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) :=
        hF_cd.contDiffAt.hasStrictFDerivAt hF_deriv one_ne_zero
      let ph := hF_strict.toOpenPartialHomeomorph F
      have hF0 : F (0, 0) = (0, 0) := by simp [F, hφ0]
      have hsymm0 : ph.symm (0, 0) = (0, 0) := by
        simpa [hF0, HasStrictFDerivAt.localInverse_def, ph] using
          hF_strict.localInverse_apply_image
      let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ x + r • τ + (ph.symm (r, 0)).2 • ν₀
      refine ⟨γ, ?_, ?_, ?_⟩
      · simp [γ, hsymm0]
      · have hsymm_deriv : HasFDerivAt ph.symm (L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
          simpa [hF0, HasStrictFDerivAt.localInverse_def, ph] using
            hF_strict.to_localInverse.hasFDerivAt
        have hline0 : HasDerivAt (fun r : ℝ ↦ (r, (0 : ℝ))) (1, 0) 0 :=
          (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ))
        have hsymm_line : HasDerivAt (fun r : ℝ ↦ ph.symm (r, 0)) (L.symm (1, 0)) 0 :=
          hsymm_deriv.comp_hasDerivAt (f := fun r : ℝ ↦ (r, (0 : ℝ))) 0 hline0
        have hsnd_deriv : HasDerivAt (fun r : ℝ ↦ (ph.symm (r, 0)).2) 0 0 :=
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt
            (f := fun r : ℝ ↦ ph.symm (r, 0)) 0 hsymm_line).congr_deriv (by simp [L])
        have hγ_deriv : HasDerivAt γ (τ + (0 : ℝ) • ν₀) 0 := by
          have h1 : HasDerivAt (fun r : ℝ ↦ x + r • τ) τ 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const τ).const_add x
          exact h1.add (hsnd_deriv.smul_const ν₀)
        simpa using hγ_deriv
      · have hright_ev : ∀ᶠ r in 𝓝 (0 : ℝ), F (ph.symm (r, 0)) = (r, 0) := by
          have hcont0 : ContinuousAt (fun r : ℝ ↦ (r, (0 : ℝ))) 0 :=
            (continuous_id.prodMk continuous_const).continuousAt
          have hinv := hF_strict.eventually_right_inverse
          rw [hF0] at hinv
          exact hcont0.eventually hinv
        have hγ_cont : ContinuousAt γ 0 := by
          have hcont0 : ContinuousAt (fun r : ℝ ↦ (r, (0 : ℝ))) 0 :=
            (continuous_id.prodMk continuous_const).continuousAt
          have hsymm_cont : ContinuousAt (fun r : ℝ ↦ ph.symm (r, 0)) 0 := by
            have htgt : (0, (0 : ℝ)) ∈ ph.target := by
              simpa [hF0] using hF_strict.image_mem_toOpenPartialHomeomorph_target
            exact (ph.symm.continuousAt htgt).comp (f := fun r : ℝ ↦ (r, (0 : ℝ))) hcont0
          exact (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).add
            ((continuous_snd.continuousAt.comp (f := fun r : ℝ ↦ ph.symm (r, 0)) hsymm_cont).smul
              continuousAt_const)
        have hγ0 : γ 0 = x := by simp [γ, hsymm0]
        have hV_ev : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ V :=
          hγ_cont.eventually (by simpa [hγ0] using hV.mem_nhds hxV)
        have hgrad_cont : Continuous (gradient φ) :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
            (hφ.continuous_fderiv one_ne_zero)
        have hgrad_ev : ∀ᶠ r in 𝓝 (0 : ℝ), gradient φ (γ r) ≠ 0 := by
          have hopen_nz : IsOpen {y | gradient φ y ≠ 0} := isOpen_ne.preimage hgrad_cont
          have hmem : {y | gradient φ y ≠ 0} ∈ 𝓝 (γ 0) := by
            rw [hγ0]; exact hopen_nz.mem_nhds hgrad
          exact hγ_cont.eventually hmem
        filter_upwards [hright_ev, hV_ev, hgrad_ev] with r hFr hrV hrgrad
        have hfst : (ph.symm (r, 0)).1 = r := congrArg Prod.fst hFr
        have hsnd : φ (x + (ph.symm (r, 0)).1 • τ + (ph.symm (r, 0)).2 • ν₀) = 0 :=
          congrArg Prod.snd hFr
        have hφγ : φ (γ r) = 0 := by simpa [γ, hfst] using hsnd
        exact mem_frontier_of_c1DefiningFunction hΩopen hV hrV hφ hφγ hrgrad hchart

/-- On a `C¹`-bounded domain `Ω ⊆ ℝⁿ` (for **any** `n : ℕ`), the inward unit normal at any
boundary point `x ∈ frontier Ω` is unique. -/
theorem IsC1BoundedDomain.hasInwardUnitNormalAt_unique
    (hΩ : IsC1BoundedDomain Ω) {x ν₁ ν₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : HasInwardUnitNormalAt Ω ν₁ x) (h₂ : HasInwardUnitNormalAt Ω ν₂ x) :
    ν₁ = ν₂ := by
  have hx : x ∈ frontier Ω := (hasInwardUnitNormalAt_iff.mp h₁).1
  obtain ⟨V, φ, hV, hxV, hφ, hφ0, hgrad, hchart⟩ := (isC1BoundedDomain_iff.mp hΩ).2.2 x hx
  have hiff := hasInwardUnitNormalAt_iff_of_c1DefiningFunction hΩ.isOpen hV hxV hx hφ hφ0 hgrad
    hchart
  rw [(hiff ν₁).mp h₁, (hiff ν₂).mp h₂]

/-- On a `C¹`-bounded domain `Ω ⊆ ℝⁿ` (for **any** `n : ℕ`), `boundaryInwardUnitNormal Ω x`
satisfies `HasInwardUnitNormalAt Ω · x` at every boundary point `x ∈ frontier Ω`. -/
theorem IsC1BoundedDomain.hasInwardUnitNormalAt_boundaryInwardUnitNormal
    (hΩ : IsC1BoundedDomain Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    HasInwardUnitNormalAt Ω (boundaryInwardUnitNormal Ω x) x := by
  classical
  obtain ⟨V, φ, hV, hxV, hφ, hφ0, hgrad, hchart⟩ := (isC1BoundedDomain_iff.mp hΩ).2.2 x hx
  have hex₀ : HasInwardUnitNormalAt Ω (-(‖gradient φ x‖⁻¹ • gradient φ x)) x :=
    (hasInwardUnitNormalAt_iff_of_c1DefiningFunction hΩ.isOpen hV hxV hx hφ hφ0 hgrad hchart
      _).mpr rfl
  have hex : ∃ ν, HasInwardUnitNormalAt (interior Ω) ν x := by
    rw [hΩ.interior_eq]
    exact ⟨_, hex₀⟩
  have hspec := Classical.choose_spec hex
  rw [boundaryInwardUnitNormal_def]
  split_ifs
  convert hspec using 1
  exact hΩ.interior_eq.symm

/-- On a `C¹`-bounded domain `Ω ⊆ ℝⁿ` (for **any** `n : ℕ`), `ν` is an inward unit normal at
`x ∈ frontier Ω` if and only if `ν = boundaryInwardUnitNormal Ω x`. -/
@[grind =]
theorem IsC1BoundedDomain.hasInwardUnitNormalAt_iff_eq_boundaryInwardUnitNormal
    (hΩ : IsC1BoundedDomain Ω) {x ν : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    HasInwardUnitNormalAt Ω ν x ↔ ν = boundaryInwardUnitNormal Ω x :=
  ⟨fun h ↦ hΩ.hasInwardUnitNormalAt_unique h (hΩ.hasInwardUnitNormalAt_boundaryInwardUnitNormal hx),
   fun h ↦ h ▸ hΩ.hasInwardUnitNormalAt_boundaryInwardUnitNormal hx⟩

/-- On a `C¹`-bounded domain `Ω ⊆ ℝⁿ` (for **any** `n : ℕ`), `boundaryInwardUnitNormal Ω x`
has unit norm at every `x ∈ frontier Ω`. -/
@[simp]
theorem IsC1BoundedDomain.norm_boundaryInwardUnitNormal
    (hΩ : IsC1BoundedDomain Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    ‖boundaryInwardUnitNormal Ω x‖ = 1 :=
  (hasInwardUnitNormalAt_iff.mp (hΩ.hasInwardUnitNormalAt_boundaryInwardUnitNormal hx)).2.1

/-- On a `C¹`-bounded domain `Ω ⊆ ℝⁿ` (for **any** `n : ℕ`), `boundaryOutwardUnitNormal Ω x`
has unit norm at every `x ∈ frontier Ω`. -/
@[simp]
theorem IsC1BoundedDomain.norm_boundaryOutwardUnitNormal
    (hΩ : IsC1BoundedDomain Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    ‖boundaryOutwardUnitNormal Ω x‖ = 1 := by
  rw [boundaryOutwardUnitNormal_def, norm_neg, hΩ.norm_boundaryInwardUnitNormal hx]

/-- Characterization of `boundaryOutwardUnitNormal` via any local `C¹` defining function
`(V, φ)` (`V ∩ Ω = V ∩ {y | φ y < 0}`) on an open set `Ω ⊆ ℝⁿ` in **any** dimension `n : ℕ`:
on `frontier Ω`, the outward unit normal equals `‖gradient φ x‖⁻¹ • gradient φ x`. -/
theorem boundaryOutwardUnitNormal_eq_of_c1DefiningFunction
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hΩopen : IsOpen Ω) (hx : x ∈ frontier Ω)
    (hV : IsOpen V) (hxV : x ∈ V) (hφ : ContDiff ℝ 1 φ)
    (hgrad : gradient φ x ≠ 0) (hchart : V ∩ Ω = V ∩ {y | φ y < 0}) :
    boundaryOutwardUnitNormal Ω x = ‖gradient φ x‖⁻¹ • gradient φ x := by
  classical
  have hφ0 : φ x = 0 :=
    eq_zero_of_mem_frontier_of_definingFunction hΩopen hV hxV hx hφ.continuous hchart
  have hex₀ : HasInwardUnitNormalAt Ω (-(‖gradient φ x‖⁻¹ • gradient φ x)) x :=
    (hasInwardUnitNormalAt_iff_of_c1DefiningFunction hΩopen hV hxV hx hφ hφ0 hgrad
      hchart _).mpr rfl
  have hex : ∃ ν, HasInwardUnitNormalAt (interior Ω) ν x := by
    rw [hΩopen.interior_eq]
    exact ⟨_, hex₀⟩
  have hspec : HasInwardUnitNormalAt Ω (Classical.choose hex) x := by
    convert Classical.choose_spec hex
    exact hΩopen.interior_eq.symm
  have hin : Classical.choose hex = -(‖gradient φ x‖⁻¹ • gradient φ x) :=
    (hasInwardUnitNormalAt_iff_of_c1DefiningFunction hΩopen hV hxV hx hφ hφ0 hgrad
      hchart _).mp hspec
  rw [boundaryOutwardUnitNormal_def, boundaryInwardUnitNormal_def]
  simp only [hex, ↓reduceDIte, hin, neg_neg]

/-- Characterization of `boundaryOutwardUnitNormal` on a `C¹`-bounded domain via any local `C¹`
defining function `(V, φ)` (`V ∩ Ω = V ∩ {y | φ y < 0}`): on `frontier Ω`, the outward unit normal
equals `‖gradient φ x‖⁻¹ • gradient φ x`, in **any** dimension `n : ℕ`. -/
theorem IsC1BoundedDomain.boundaryOutwardUnitNormal_eq_of_definingFunction
    (hΩ : IsC1BoundedDomain Ω)
    {V : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω)
    (hV : IsOpen V) (hxV : x ∈ V) (hφ : ContDiff ℝ 1 φ)
    (hgrad : gradient φ x ≠ 0) (hchart : V ∩ Ω = V ∩ {y | φ y < 0}) :
    boundaryOutwardUnitNormal Ω x = ‖gradient φ x‖⁻¹ • gradient φ x :=
  boundaryOutwardUnitNormal_eq_of_c1DefiningFunction hΩ.isOpen hx hV hxV hφ hgrad hchart

/-- On any `C¹`-bounded domain `Ω ⊆ ℝⁿ` (for **any** `n : ℕ`), the outward unit normal
`boundaryOutwardUnitNormal Ω` is continuous along `frontier Ω`. -/
theorem IsC1BoundedDomain.continuousOn_boundaryOutwardUnitNormal
    (hΩ : IsC1BoundedDomain Ω) :
    ContinuousOn (boundaryOutwardUnitNormal Ω) (frontier Ω) := by
  intro x₀ hx₀
  obtain ⟨V, φ, hV, hx₀V, hφ, _, hgrad, hchart⟩ := (isC1BoundedDomain_iff.mp hΩ).2.2 x₀ hx₀
  have hgrad_cont : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
  let V₀ : Set (EuclideanSpace ℝ (Fin n)) := V ∩ {y | gradient φ y ≠ 0}
  have hV₀_open : IsOpen V₀ := hV.inter (isOpen_ne.preimage hgrad_cont)
  have hx₀V₀ : x₀ ∈ V₀ := ⟨hx₀V, hgrad⟩
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y
  have hg_cont : ContinuousAt g x₀ :=
    ((hgrad_cont.continuousAt.norm).inv₀ (norm_ne_zero_iff.mpr hgrad)).smul
      hgrad_cont.continuousAt
  have hev : boundaryOutwardUnitNormal Ω =ᶠ[𝓝[frontier Ω] x₀] g := by
    filter_upwards [inter_mem_nhdsWithin (frontier Ω) (hV₀_open.mem_nhds hx₀V₀)] with y hy
    exact hΩ.boundaryOutwardUnitNormal_eq_of_definingFunction hy.1 hV hy.2.1 hφ hy.2.2 hchart
  exact hg_cont.continuousWithinAt.congr_of_eventuallyEq hev
    (hΩ.boundaryOutwardUnitNormal_eq_of_definingFunction hx₀ hV hx₀V hφ hgrad hchart)

/-- On any `C¹`-bounded domain `Ω ⊆ ℝⁿ` (for **any** `n : ℕ`), the inward unit normal
`boundaryInwardUnitNormal Ω` is continuous along `frontier Ω`. -/
theorem IsC1BoundedDomain.continuousOn_boundaryInwardUnitNormal
    (hΩ : IsC1BoundedDomain Ω) :
    ContinuousOn (boundaryInwardUnitNormal Ω) (frontier Ω) := by
  have heq : boundaryInwardUnitNormal Ω = fun x ↦ -boundaryOutwardUnitNormal Ω x := by
    ext x i; simp
  rw [heq]
  exact hΩ.continuousOn_boundaryOutwardUnitNormal.neg

/-- Local `C¹` curve inside `frontier Ω` with prescribed tangent velocity orthogonal to the
outward unit normal at `x₀ ∈ frontier Ω`, in **any** dimension `n : ℕ`. -/
theorem IsC1BoundedDomain.exists_c1_frontier_curve
    (hΩ : IsC1BoundedDomain Ω) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : ⟪τ, boundaryOutwardUnitNormal Ω x₀⟫_ℝ = 0) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      γ 0 = x₀ ∧ HasDerivAt γ τ 0 ∧ (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ frontier Ω) := by
  have hin := hasInwardUnitNormalAt_iff.mp (hΩ.hasInwardUnitNormalAt_boundaryInwardUnitNormal hx₀)
  refine hin.2.2.2 τ ?_
  rw [← neg_boundaryOutwardUnitNormal, inner_neg_right, hτ, neg_zero]

private theorem nontrivial_euclideanSpace_of_pos_dim (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  refine ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun heq ↦ ?_⟩
  have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) heq
  simp at this

private theorem frontier_ball_eq_sphere_dimFree (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) :
    frontier (Metric.ball c r) = Metric.sphere c r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hb : Metric.ball c r = univ := by ext x; simp [Subsingleton.elim x c, hr]
    have hs : Metric.sphere c r = ∅ := by ext x; simp [Subsingleton.elim x c, hr.ne]
    rw [hb, hs, frontier_univ]
  · have := nontrivial_euclideanSpace_of_pos_dim hn
    exact frontier_ball c hr.ne'

/-- Explicit outward unit normal on the boundary sphere `Metric.sphere c r` of the open Euclidean
ball `Metric.ball c r` for **any** dimension `n : ℕ` (including `n = 1`) and any `r > 0`:
`boundaryOutwardUnitNormal (Metric.ball c r) x = r⁻¹ • (x - c)`. -/
theorem boundaryOutwardUnitNormal_ball_of_pos {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere c r) :
    boundaryOutwardUnitNormal (Metric.ball c r) x = r⁻¹ • (x - c) := by
  have hΩ := isC1BoundedDomain_ball c hr
  have hxfr : x ∈ frontier (Metric.ball c r) := by
    rwa [frontier_ball_eq_sphere_dimFree c hr]
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y - c‖ ^ 2 - r ^ 2
  have hφ : ContDiff ℝ 1 φ := by
    have hsq : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖ ^ 2) :=
      contDiff_norm_sq ℝ |>.comp (contDiff_id.sub contDiff_const)
    exact (hsq.sub contDiff_const).of_le (by simp)
  have hxnorm : ‖x - c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hx
  have hgrad_x : gradient φ x = (2 : ℝ) • (x - c) := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - c)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
      (hasFDerivAt_id x).sub_const c
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
        ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (x - c)) (x - c) := by
      refine (hasFDerivAt_id (x - c)).norm_sq.congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply]
    have hcomp := (h2.comp x h1).sub_const (r ^ 2)
    have hg : HasGradientAt φ ((2 : ℝ) • (x - c)) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hcomp.congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply]
    exact hg.gradient
  have hgrad_ne : gradient φ x ≠ 0 := by
    rw [hgrad_x]
    intro h0
    have hnorm0 : ‖(2 : ℝ) • (x - c)‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hxnorm] at hnorm0
    linarith
  have hchart : (univ : Set _) ∩ Metric.ball c r = univ ∩ {y | φ y < 0} := by
    ext y
    simp only [univ_inter, Metric.mem_ball, dist_eq_norm, Set.mem_ofPred_eq, φ]
    constructor
    · intro hy; nlinarith [norm_nonneg (y - c)]
    · intro hy; nlinarith [norm_nonneg (y - c)]
  rw [hΩ.boundaryOutwardUnitNormal_eq_of_definingFunction hxfr isOpen_univ (mem_univ x) hφ
    hgrad_ne hchart, hgrad_x, norm_smul, Real.norm_of_nonneg (by positivity), hxnorm, mul_inv_rev,
    smul_smul]
  congr 1
  field_simp

/-- Explicit outward unit normal on `Metric.sphere c r` of `Metric.closedBall c r` for **any**
dimension `n : ℕ` (including `n = 1`) and any `r > 0`. -/
theorem boundaryOutwardUnitNormal_closedBall_of_pos {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere c r) :
    boundaryOutwardUnitNormal (Metric.closedBall c r) x = r⁻¹ • (x - c) := by
  have hn : 1 ≤ n := by
    by_contra hlt
    have hn0 : n = 0 := by omega
    subst hn0
    have heq : x = c := Subsingleton.elim x c
    rw [Metric.mem_sphere, heq, dist_self] at hx
    linarith
  rw [← boundaryOutwardUnitNormal_interior, interior_closedBall_eq_ball hn c hr,
    boundaryOutwardUnitNormal_ball_of_pos hr hx]

/-- The frontier of a nonempty bounded open interval `{x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧
x 0 < b}` (`a < b`) is the two-point endpoint set `{single 0 a, single 0 b}`. -/
theorem frontier_Ioo_oneDim {a b : ℝ} (hab : a < b) :
    frontier {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} =
      {EuclideanSpace.single (0 : Fin 1) a, EuclideanSpace.single (0 : Fin 1) b} := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | a < x 0 ∧ x 0 < b}
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)
  have hcl_eq : closure S = {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} := by
    refine Subset.antisymm ?_ ?_
    · refine closure_minimal (fun x hx ↦ ⟨hx.1.le, hx.2.le⟩) ?_
      exact (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
        (isClosed_le (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)
    · intro x hx
      rw [Metric.mem_closure_iff]
      intro ε hε
      let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
      have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
      have he₀_coord : e₀ 0 = 1 := by simp [e₀]
      let δ : ℝ := min (ε / 2) ((b - a) / 4)
      have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
      by_cases hmid : x 0 ≤ (a + b) / 2
      · refine ⟨x + δ • e₀, ⟨?_, ?_⟩, ?_⟩
        · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀_coord, mul_one]
          linarith [hx.1]
        · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀_coord, mul_one]
          linarith [min_le_right (ε / 2) ((b - a) / 4)]
        · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, he₀_norm, mul_one,
            Real.norm_of_nonneg hδ.le]
          linarith [min_le_left (ε / 2) ((b - a) / 4)]
      · push Not at hmid
        refine ⟨x - δ • e₀, ⟨?_, ?_⟩, ?_⟩
        · rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he₀_coord, mul_one]
          linarith [min_le_right (ε / 2) ((b - a) / 4)]
        · rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he₀_coord, mul_one]
          linarith [hx.2]
        · have hd : x - (x - δ • e₀) = δ • e₀ := by abel
          rw [dist_eq_norm, hd, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hδ.le]
          linarith [min_le_left (ε / 2) ((b - a) / 4)]
  have hfr_eq : frontier S = {x : EuclideanSpace ℝ (Fin 1) | x 0 = a ∨ x 0 = b} := by
    rw [frontier, hcl_eq, hS_open.interior_eq]
    ext x
    simp only [S, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_lt]
    constructor
    · rintro ⟨⟨ha, hb⟩, hnot⟩
      by_cases hlt : a < x 0
      · exact Or.inr (le_antisymm hb (hnot hlt))
      · exact Or.inl (le_antisymm (le_of_not_gt hlt) ha)
    · rintro (rfl | rfl)
      · exact ⟨⟨le_rfl, hab.le⟩, fun hlt ↦ absurd hlt (lt_irrefl _)⟩
      · exact ⟨⟨hab.le, le_rfl⟩, fun _ ↦ le_rfl⟩
  rw [hfr_eq]
  ext x
  simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (hx | hx)
    · left; ext i; fin_cases i; simpa using hx
    · right; ext i; fin_cases i; simpa using hx
  · rintro (rfl | rfl)
    · left; simp
    · right; simp

/-- At the left endpoint `EuclideanSpace.single 0 a` of the 1D open interval `{x | a < x 0 ∧
x 0 < b}` (`a < b`), the outward unit normal points left (`-EuclideanSpace.single 0 1`). -/
theorem boundaryOutwardUnitNormal_Ioo_oneDim_left {a b : ℝ} (hab : a < b) :
    boundaryOutwardUnitNormal {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b}
      (EuclideanSpace.single (0 : Fin 1) a) = -EuclideanSpace.single (0 : Fin 1) 1 := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | a < x 0 ∧ x 0 < b}
  have hS := (isC1ConnectedDomain_Ioo_oneDim hab).isC1BoundedDomain
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) a
  have hx₀fr : x₀ ∈ frontier S := by
    rw [frontier_Ioo_oneDim hab]; exact Or.inl rfl
  let V : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 < b}
  have hV : IsOpen V := isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const
  have hx₀V : x₀ ∈ V := by simp [V, x₀, hab]
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ a - p y
  have hφ : ContDiff ℝ 1 φ := contDiff_const.sub p.contDiff
  have hgrad_x : gradient φ x₀ = -EuclideanSpace.single (0 : Fin 1) 1 := by
    have hf : HasFDerivAt φ (-p) x₀ := by
      convert (hasFDerivAt_const a x₀).sub p.hasFDerivAt using 1
      ext v
      simp
    have hg : HasGradientAt φ (-EuclideanSpace.single (0 : Fin 1) 1) x₀ := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hf.congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply, p, EuclideanSpace.inner_single_left]
    exact hg.gradient
  have hgrad_ne : gradient φ x₀ ≠ 0 := by
    rw [hgrad_x, neg_ne_zero]
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp at h1
  have hchart : V ∩ S = V ∩ {y | φ y < 0} := by
    ext y
    dsimp only [V, S, φ, p, mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hyb, hya, _⟩; exact ⟨hyb, sub_neg.mpr hya⟩
    · rintro ⟨hyb, hyφ⟩; exact ⟨hyb, sub_neg.mp hyφ, hyb⟩
  rw [hS.boundaryOutwardUnitNormal_eq_of_definingFunction hx₀fr hV hx₀V hφ hgrad_ne hchart,
    hgrad_x, norm_neg]
  have hnorm1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
  rw [hnorm1, inv_one, one_smul]

/-- At the right endpoint `EuclideanSpace.single 0 b` of the 1D open interval `{x | a < x 0 ∧
x 0 < b}` (`a < b`), the outward unit normal points right (`EuclideanSpace.single 0 1`). -/
theorem boundaryOutwardUnitNormal_Ioo_oneDim_right {a b : ℝ} (hab : a < b) :
    boundaryOutwardUnitNormal {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b}
      (EuclideanSpace.single (0 : Fin 1) b) = EuclideanSpace.single (0 : Fin 1) 1 := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | a < x 0 ∧ x 0 < b}
  have hS := (isC1ConnectedDomain_Ioo_oneDim hab).isC1BoundedDomain
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) b
  have hx₀fr : x₀ ∈ frontier S := by
    rw [frontier_Ioo_oneDim hab]; exact Or.inr rfl
  let V : Set (EuclideanSpace ℝ (Fin 1)) := {y | a < y 0}
  have hV : IsOpen V := isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hx₀V : x₀ ∈ V := by simp [V, x₀, hab]
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ p y - b
  have hφ : ContDiff ℝ 1 φ := p.contDiff.sub contDiff_const
  have hgrad_x : gradient φ x₀ = EuclideanSpace.single (0 : Fin 1) 1 := by
    have hf : HasFDerivAt φ p x₀ := p.hasFDerivAt.sub_const b
    have hg : HasGradientAt φ (EuclideanSpace.single (0 : Fin 1) 1) x₀ := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hf.congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply, p, EuclideanSpace.inner_single_left]
    exact hg.gradient
  have hgrad_ne : gradient φ x₀ ≠ 0 := by
    rw [hgrad_x]
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp at h1
  have hchart : V ∩ S = V ∩ {y | φ y < 0} := by
    ext y
    dsimp only [V, S, φ, p, mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hya, _, hyb⟩; exact ⟨hya, sub_neg.mpr hyb⟩
    · rintro ⟨hya, hyφ⟩; exact ⟨hya, hya, sub_neg.mp hyφ⟩
  rw [hS.boundaryOutwardUnitNormal_eq_of_definingFunction hx₀fr hV hx₀V hφ hgrad_ne hchart,
    hgrad_x]
  have hnorm1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
  rw [hnorm1, inv_one, one_smul]

end C1Normals

section NonSmoothWitness

private lemma hasDerivAt_mul_abs (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s * |s|) (2 * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ s * |s|) =ᶠ[𝓝 t] fun s ↦ -(s ^ 2) := by
      filter_upwards [gt_mem_nhds ht] with s hs
      rw [abs_of_neg hs]
      ring
    have hd : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) (-(2 * t)) t := by
      convert (hasDerivAt_pow 2 t).neg using 1
      ring
    rw [abs_of_neg ht]
    exact (hd.congr_of_eventuallyEq hev).congr_deriv (by ring)
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    have hev : (fun s : ℝ ↦ slope (fun r : ℝ ↦ r * |r|) 0 s) =ᶠ[𝓝[≠] (0 : ℝ)] abs := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [mem_compl_iff, mem_singleton_iff] at hs
      simp [slope_def_field, hs]
    rw [tendsto_congr' hev]
    simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · have hev : (fun s : ℝ ↦ s * |s|) =ᶠ[𝓝 t] fun s ↦ s ^ 2 := by
      filter_upwards [lt_mem_nhds ht] with s hs
      rw [abs_of_pos hs]
      ring
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    rw [abs_of_pos ht]
    exact hd.congr_of_eventuallyEq hev

private lemma contDiff_one_mul_abs : ContDiff ℝ 1 (fun t : ℝ ↦ t * |t|) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_mul_abs t).differentiableAt, ?_⟩
  have hdeq : deriv (fun s : ℝ ↦ s * |s|) = fun t ↦ 2 * |t| :=
    funext fun t ↦ (hasDerivAt_mul_abs t).deriv
  rw [hdeq]
  exact continuous_const.mul continuous_abs

private def c1NonSmoothPhi (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * x 0 ^ 2 + x 0 * |x 0| + x 1 ^ 2 - 1

private lemma contDiff_c1NonSmoothPhi : ContDiff ℝ 1 c1NonSmoothPhi := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * p0 x ^ 2) :=
    contDiff_const.mul (p0.contDiff.pow 2)
  have h2 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ p0 x * |p0 x|) :=
    contDiff_one_mul_abs.comp p0.contDiff
  have h3 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ p1 x ^ 2) :=
    p1.contDiff.pow 2
  exact ((h1.add h2).add h3).sub contDiff_const

private lemma hasGradientAt_c1NonSmoothPhi (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt c1NonSmoothPhi
      ((4 * x 0 + 2 * |x 0|) • EuclideanSpace.single (0 : Fin 2) 1 +
        (2 * x 1) • EuclideanSpace.single (1 : Fin 2) 1) x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 0 ^ 2)
      ((4 * x 0) • p0) x := by
    have h := ((p0.hasFDerivAt (x := x)).pow 2).const_mul 2
    refine h.congr_fderiv ?_
    ext v
    simp [p0, smul_eq_mul]
    ring
  have hmul_abs : HasDerivAt (fun s : ℝ ↦ s * |s|) (2 * |x 0|) (x 0) :=
    hasDerivAt_mul_abs (x 0)
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * |y 0|)
      ((2 * |x 0|) • p0) x := by
    convert hmul_abs.comp_hasFDerivAt x (p0.hasFDerivAt (x := x))
    rfl
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2)
      ((2 * x 1) • p1) x := by
    have h := (p1.hasFDerivAt (x := x)).pow 2
    refine h.congr_fderiv ?_
    ext v
    simp [p1, smul_eq_mul]
  have htot := ((h1.add h2).add h3).sub_const 1
  rw [hasGradientAt_iff_hasFDerivAt]
  refine htot.congr_fderiv ?_
  ext v
  simp [p0, p1, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  ring

/-- `c1NonSmoothDomain` is not a smooth bounded domain (`IsSmoothBoundedDomain`), showing that
`IsC1BoundedDomain` strictly extends `IsSmoothBoundedDomain`. -/
theorem not_isSmoothBoundedDomain_c1NonSmoothDomain :
    ¬ IsSmoothBoundedDomain c1NonSmoothDomain := by
  intro hsm
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  have hdom := isC1ConnectedDomain_c1NonSmoothDomain.isC1BoundedDomain
  have hx₀_phi : c1NonSmoothPhi x₀ = 0 := by simp [c1NonSmoothPhi, x₀]
  have hx₀_grad_eq :
      gradient c1NonSmoothPhi x₀ = (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1 := by
    have hg := (hasGradientAt_c1NonSmoothPhi x₀).gradient
    simpa [x₀] using hg
  have hx₀_grad : gradient c1NonSmoothPhi x₀ ≠ 0 := by
    rw [hx₀_grad_eq]
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp at h1
  have hchart_phi : (univ : Set _) ∩ c1NonSmoothDomain = univ ∩ {y | c1NonSmoothPhi y < 0} := by
    ext y
    simp [mem_c1NonSmoothDomain, c1NonSmoothPhi]
  have hx₀_fr : x₀ ∈ frontier c1NonSmoothDomain :=
    mem_frontier_of_c1DefiningFunction hdom.isOpen isOpen_univ (mem_univ x₀)
      contDiff_c1NonSmoothPhi hx₀_phi hx₀_grad hchart_phi
  obtain ⟨V, ψ, hV, hx₀V, hψ, hψ0, hgradψ, hchartψ⟩ :=
    (isSmoothBoundedDomain_iff.mp hsm).2.2 x₀ hx₀_fr
  have hin_eq : -(‖gradient c1NonSmoothPhi x₀‖⁻¹ • gradient c1NonSmoothPhi x₀) =
      -(‖gradient ψ x₀‖⁻¹ • gradient ψ x₀) := by
    have h1 : HasInwardUnitNormalAt c1NonSmoothDomain
        (-(‖gradient c1NonSmoothPhi x₀‖⁻¹ • gradient c1NonSmoothPhi x₀)) x₀ :=
      (hasInwardUnitNormalAt_iff_of_c1DefiningFunction hdom.isOpen isOpen_univ (mem_univ x₀)
        hx₀_fr contDiff_c1NonSmoothPhi hx₀_phi hx₀_grad hchart_phi _).mpr rfl
    exact (hasInwardUnitNormalAt_iff_of_c1DefiningFunction hdom.isOpen hV hx₀V hx₀_fr
      (hψ.of_le (by simp)) hψ0 hgradψ hchartψ _).mp h1
  have hunit_phi : ‖gradient c1NonSmoothPhi x₀‖⁻¹ • gradient c1NonSmoothPhi x₀ =
      EuclideanSpace.single (1 : Fin 2) 1 := by
    rw [hx₀_grad_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hnorm1 : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by simp
    rw [hnorm1, mul_one, smul_smul]
    norm_num
  have hunit_psi : ‖gradient ψ x₀‖⁻¹ • gradient ψ x₀ = EuclideanSpace.single (1 : Fin 2) 1 := by
    have hneg := neg_inj.mp hin_eq
    rw [← hneg, hunit_phi]
  have hψ_deriv_y : fderiv ℝ ψ x₀ (EuclideanSpace.single (1 : Fin 2) 1) = ‖gradient ψ x₀‖ := by
    have hfd := (hasGradientAt_iff_hasFDerivAt.mp
      (hψ.differentiable (by simp) x₀).hasGradientAt).fderiv
    rw [hfd, InnerProductSpace.toDual_apply_apply]
    have hge : gradient ψ x₀ = ‖gradient ψ x₀‖ • EuclideanSpace.single (1 : Fin 2) 1 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖gradient ψ x₀‖ • v) hunit_psi
      rwa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hgradψ), one_smul] at h
    nth_rw 1 [hge]
    rw [real_inner_smul_left]
    simp
  have hψ_deriv_x : fderiv ℝ ψ x₀ (EuclideanSpace.single (0 : Fin 2) 1) = 0 := by
    have hfd := (hasGradientAt_iff_hasFDerivAt.mp
      (hψ.differentiable (by simp) x₀).hasGradientAt).fderiv
    rw [hfd, InnerProductSpace.toDual_apply_apply]
    have hge : gradient ψ x₀ = ‖gradient ψ x₀‖ • EuclideanSpace.single (1 : Fin 2) 1 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖gradient ψ x₀‖ • v) hunit_psi
      rwa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hgradψ), one_smul] at h
    nth_rw 1 [hge]
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  let pt : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ p.1 • EuclideanSpace.single (0 : Fin 2) 1 + p.2 • EuclideanSpace.single (1 : Fin 2) 1
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  have hpt_cont : Continuous pt :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  let q : ℝ → ℝ := fun t ↦ 1 - (2 * t ^ 2 + t * |t|)
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (q t)
  have hq_cont : Continuous q := by unfold q; fun_prop
  have hg_cont : Continuous g := hq_cont.sqrt
  have hq_pos : ∀ t : ℝ, |t| < 1 / 2 → 1 / 4 < q t := by
    intro t ht
    have ht2 : t ^ 2 < 1 / 4 := by nlinarith [abs_nonneg t, sq_abs t]
    have htabs : t * |t| ≤ t ^ 2 := by
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h]; nlinarith
      · rw [abs_of_nonpos h]; nlinarith
    dsimp [q]; linarith
  have hg0 : g 0 = 1 := by simp [g, q]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ pt (t, g t)
  have hγ_cont : Continuous γ := hpt_cont.comp (continuous_id.prodMk hg_cont)
  have hγ0 : γ 0 = x₀ := by simp [γ, pt, hg0, x₀]
  have hγ_fr : ∀ t : ℝ, |t| < 1 / 2 → γ t ∈ frontier c1NonSmoothDomain := by
    intro t ht
    have hqt := hq_pos t ht
    have hgt_pos : 0 < g t := Real.sqrt_pos.mpr (by linarith)
    have hphi_γ : c1NonSmoothPhi (γ t) = 0 := by
      suffices 2 * t ^ 2 + t * |t| + g t ^ 2 - 1 = 0 by
        simpa [c1NonSmoothPhi, γ, pt] using this
      rw [Real.sq_sqrt (by linarith : 0 ≤ q t)]
      dsimp [q]; ring
    have hgrad_γ : gradient c1NonSmoothPhi (γ t) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
      have hg1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
        (hasGradientAt_c1NonSmoothPhi (γ t)).gradient
      simp [γ, pt] at h1 hg1
      linarith
    exact mem_frontier_of_c1DefiningFunction hdom.isOpen isOpen_univ (mem_univ _)
      contDiff_c1NonSmoothPhi hphi_γ hgrad_γ hchart_phi
  have hev_V : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ V := by
    refine hγ_cont.continuousAt.preimage_mem_nhds ?_
    rw [hγ0]; exact hV.mem_nhds hx₀V
  have hev_psi : ∀ᶠ t : ℝ in 𝓝 0, ψ (γ t) = 0 := by
    filter_upwards [hev_V,
      Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t htV ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    exact eq_zero_of_mem_frontier_of_definingFunction hdom.isOpen hV htV (hγ_fr t ht)
      (hψ.continuous) hchartψ
  have hq_deriv0 : HasDerivAt q 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
      (div_pos hc (by norm_num : (0 : ℝ) < 3))] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hbound : abs (2 * h ^ 2 + h * |h|) ≤ 3 * |h| ^ 2 := by
      calc abs (2 * h ^ 2 + h * |h|) ≤ abs (2 * h ^ 2) + abs (h * |h|) := abs_add_le _ _
        _ = 3 * |h| ^ 2 := by simp [abs_mul, sq_abs]; ring
    calc ‖q (0 + h) - q 0 - h • (0 : ℝ)‖ = abs (2 * h ^ 2 + h * |h|) := by
          simp only [q, zero_add, sub_zero, smul_zero, Real.norm_eq_abs]
          norm_num
          rw [show -(h * |h|) + -(2 * h ^ 2) = -(2 * h ^ 2 + h * |h|) by ring, abs_neg]
      _ ≤ 3 * |h| ^ 2 := hbound
      _ = (3 * |h|) * |h| := by ring
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg h)
      _ = c * ‖h‖ := by rw [Real.norm_eq_abs]
  have hg_deriv0 : HasDerivAt g 0 0 := by
    have hq0 : q 0 = 1 := by simp [q]
    simpa [g, hq0] using hq_deriv0.sqrt (by norm_num [hq0] : q 0 ≠ 0)
  have hγ_deriv0 : HasDerivAt γ e0 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • e0 + g t • e1) ((1 : ℝ) • e0 + (0 : ℝ) • e1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const e0).add (hg_deriv0.smul_const e1)
    simpa [γ, pt, e0] using h1
  let d1 : ℝ → ℝ := fun t ↦ fderiv ℝ ψ (γ t) e0
  let d2 : ℝ → ℝ := fun t ↦ fderiv ℝ ψ (γ t) e1
  have hd1_diff0 : DifferentiableAt ℝ d1 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ e0).differentiableAt.comp 0
      (((hψ.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero).differentiableAt.comp 0
        hγ_deriv0.differentiableAt))
  have hd2_cont : Continuous d2 :=
    (ContinuousLinearMap.apply ℝ ℝ e1).continuous.comp
      ((hψ.fderiv_right (m := 1) (by simp)).continuous.comp hγ_cont)
  have hd2_0 : 0 < d2 0 := by
    dsimp [d2]; rw [hγ0]; simpa [e1, hψ_deriv_y] using norm_pos_iff.mpr hgradψ
  have hev_id :
      (fun t : ℝ ↦ 2 * g t * d1 t) =ᶠ[𝓝 0] fun t : ℝ ↦ d2 t * (4 * t + 2 * |t|) := by
    obtain ⟨S, hS_nhds, hSS⟩ := Filter.eventuallyEq_iff_exists_mem.mp hev_psi
    obtain ⟨U, hUS, hU, h0U⟩ := _root_.mem_nhds_iff.mp hS_nhds
    filter_upwards [hU.mem_nhds h0U,
      Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t htU ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    rcases eq_or_ne t 0 with rfl | _
    · simp [d1, hγ0, e0, hψ_deriv_x]
    · have hloc : (fun s : ℝ ↦ ψ (γ s)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (hU.mem_nhds htU) fun s hs ↦ hSS (hUS hs)
      have hq_ne : q t ≠ 0 := by linarith [hq_pos t ht]
      have hgt_ne : g t ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hq_pos t ht])).ne'
      have hq_dt : HasDerivAt q (-(4 * t + 2 * |t|)) t := by
        have habs_dt : HasDerivAt (fun s : ℝ ↦ s * |s|) (2 * |t|) t := hasDerivAt_mul_abs t
        have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (4 * t) t := by
          simpa [mul_comm] using ((hasDerivAt_pow 2 t).const_mul (2 : ℝ)).congr_deriv (by ring)
        simpa [q] using ((h2.add habs_dt).const_sub (1 : ℝ)).congr_deriv (by ring)
      have hg_dt : HasDerivAt g (-(4 * t + 2 * |t|) / (2 * g t)) t := hq_dt.sqrt hq_ne
      have hγ_dt : HasDerivAt γ (e0 + (-(4 * t + 2 * |t|) / (2 * g t)) • e1) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s • e0 + g s • e1)
            ((1 : ℝ) • e0 + (-(4 * t + 2 * |t|) / (2 * g t)) • e1) t :=
          ((hasDerivAt_id t).smul_const e0).add (hg_dt.smul_const e1)
        simpa [γ, pt, e0] using h1
      have hcomp : HasDerivAt (fun s : ℝ ↦ ψ (γ s))
          (fderiv ℝ ψ (γ t) (e0 + (-(4 * t + 2 * |t|) / (2 * g t)) • e1)) t :=
        (hψ.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t hγ_dt
      have hzero : fderiv ℝ ψ (γ t) (e0 + (-(4 * t + 2 * |t|) / (2 * g t)) • e1) = 0 := by
        rw [← hcomp.deriv, hloc.deriv_eq, deriv_const]
      rw [map_add, map_smul, smul_eq_mul] at hzero
      change d1 t + (-(4 * t + 2 * |t|) / (2 * g t)) * d2 t = 0 at hzero
      have hmul : 2 * g t * (d1 t + (-(4 * t + 2 * |t|) / (2 * g t)) * d2 t) = 0 := by
        rw [hzero, mul_zero]
      field_simp [hgt_ne] at hmul
      linarith
  have hlhs_diff : DifferentiableAt ℝ (fun t : ℝ ↦ 2 * g t * d1 t) 0 :=
    ((hg_deriv0.differentiableAt.const_mul (2 : ℝ)).mul hd1_diff0)
  have hrhs_diff : DifferentiableAt ℝ (fun t : ℝ ↦ d2 t * (4 * t + 2 * |t|)) 0 :=
    hlhs_diff.congr_of_eventuallyEq hev_id.symm
  have hd2_diff0 : DifferentiableAt ℝ d2 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ e1).differentiableAt.comp 0
      (((hψ.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero).differentiableAt.comp 0
        hγ_deriv0.differentiableAt))
  have hlin_diff : DifferentiableAt ℝ (fun t : ℝ ↦ 4 * t + 2 * |t|) 0 := by
    let u : ℝ → ℝ := fun t ↦ 4 * t + 2 * |t|
    have hL := hrhs_diff.hasDerivAt
    have hsl := hL.tendsto_slope_zero
    simp only [zero_add] at hsl
    have hdiv : Tendsto (fun t : ℝ ↦ (t⁻¹ • (d2 t * u t - d2 0 * u 0)) / d2 t)
        (𝓝[≠] 0) (𝓝 (deriv (fun t ↦ d2 t * u t) 0 / d2 0)) :=
      hsl.div (hd2_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hd2_0.ne'
    have hev_sl : (fun t : ℝ ↦ (t⁻¹ • (d2 t * u t - d2 0 * u 0)) / d2 t) =ᶠ[𝓝[≠] 0]
        fun t : ℝ ↦ t⁻¹ • (u (0 + t) - u 0) := by
      have hpos_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < d2 t :=
        (hd2_cont.continuousAt.eventually (Ioi_mem_nhds hd2_0)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hpos_ev] with t ht
      have hu0 : u 0 = 0 := by simp [u]
      rw [zero_add, hu0, mul_zero, sub_zero, sub_zero, smul_eq_mul, smul_eq_mul]
      field_simp [ht.ne']
    exact (hasDerivAt_iff_tendsto_slope_zero.mpr (hdiv.congr' hev_sl)).differentiableAt
  have habs_diff : DifferentiableAt ℝ abs (0 : ℝ) := by
    have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ ((4 * t + 2 * |t|) - 4 * t) / 2) 0 :=
      (hlin_diff.sub ((differentiableAt_id).const_mul 4)).div_const 2
    have heq : (fun t : ℝ ↦ ((4 * t + 2 * |t|) - 4 * t) / 2) = abs := by ext t; ring
    rwa [heq] at h1
  exact not_differentiableAt_abs_zero habs_diff

end NonSmoothWitness

end EuclideanDomain

end
