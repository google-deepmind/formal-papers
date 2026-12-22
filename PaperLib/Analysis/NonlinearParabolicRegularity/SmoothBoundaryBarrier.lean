module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Smooth Boundary Defining Functions and Inward Normals

Under standard Lean axioms, geometric boundary constructions for smooth bounded Euclidean domains
`Ω ⊆ EuclideanSpace ℝ (Fin m)`: existence and uniqueness of inward unit normals from local
defining charts via the implicit function theorem, and construction of a `C²` global defining
function `ρ` on an open neighborhood of `closure Ω` with unit inward gradient along `frontier Ω`
and linear gradient-norm deviation `|1 - ‖∇ρ‖²| ≤ C₁ ρ` on `closure Ω`.

## Main declarations

* `TauCeti.PDE.chart_eq_zero_on_frontier`: any continuous local defining chart vanishes along
  `V ∩ frontier Ω`.
* `TauCeti.PDE.hasInwardUnitNormalAt_of_chart`: on a smooth defining chart `(V, φ)` around
  `y₀ ∈ frontier Ω`, `-(‖∇φ y₀‖⁻¹) • ∇φ y₀` is an inward unit normal.
* `TauCeti.PDE.exists_hasInwardUnitNormalAt_of_isSmoothBoundedDomain`: existence of an inward
  unit normal at every boundary point of a smooth bounded domain.
* `TauCeti.PDE.neg_gradient_eq_norm_smul_of_chart`: on any `C¹` defining chart `(V, φ)`, every
  inward unit normal `ν'` satisfies `-∇φ y = ‖∇φ y‖ • ν'`.
* `TauCeti.PDE.hasInwardUnitNormalAt_unique_of_isSmoothBoundedDomain`: uniqueness of the inward
  unit normal at every boundary point of a smooth bounded domain.
* `TauCeti.PDE.exists_unitGradientDefiningFn`: global `C²` defining function on an open
  neighborhood of `closure Ω` with unit inward boundary gradient, linear gradient-norm deviation
  `|1 - ‖∇ρ‖²| ≤ C₁ ρ`, and uniform `C²` and near-boundary gradient bounds.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Metric Set Topology
open scoped ContDiff

section BoundaryNormals

variable {m : ℕ}

/-- Every continuous local defining chart `(V, φ)` of an open set `Ω` vanishes on `V ∩ frontier Ω`.
-/
theorem chart_eq_zero_on_frontier {Ω V : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΩ_open : IsOpen Ω) (hV_open : IsOpen V)
    (hφ_cont : Continuous φ) (hchart : V ∩ Ω = V ∩ {z | φ z < 0})
    {y : EuclideanSpace ℝ (Fin m)} (hyV : y ∈ V) (hy_fr : y ∈ frontier Ω) :
    φ y = 0 := by
  have hy_notΩ : y ∉ Ω := by
    have := hy_fr.2
    rwa [hΩ_open.interior_eq] at this
  have hge : 0 ≤ φ y := by
    by_contra hlt
    push Not at hlt
    have hmem : y ∈ V ∩ {z | φ z < 0} := ⟨hyV, hlt⟩
    rw [← hchart] at hmem
    exact hy_notΩ hmem.2
  have hle : φ y ≤ 0 := by
    have hy_cl : y ∈ closure (V ∩ Ω) := by
      rw [mem_closure_iff_nhds]
      intro U hU
      have hmem := mem_closure_iff_nhds.mp hy_fr.1 (U ∩ V) (inter_mem hU (hV_open.mem_nhds hyV))
      rcases hmem with ⟨z, ⟨hzU, hzV⟩, hzΩ⟩
      exact ⟨z, hzU, hzV, hzΩ⟩
    have hsub : V ∩ Ω ⊆ φ ⁻¹' Iic 0 := fun z hz ↦ by
      rw [hchart] at hz
      exact hz.2.le
    exact (isClosed_Iic.preimage hφ_cont).closure_subset_iff.mpr hsub hy_cl
  exact le_antisymm hle hge

private lemma mem_frontier_of_chart_zero {Ω V : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΩ_open : IsOpen Ω) (hV_open : IsOpen V)
    (hφ_c1 : ContDiff ℝ 1 φ) (hchart : V ∩ Ω = V ∩ {z | φ z < 0})
    {z : EuclideanSpace ℝ (Fin m)} (hzV : z ∈ V) (hz0 : φ z = 0)
    (hgrad : gradient φ z ≠ 0) :
    z ∈ frontier Ω := by
  have hz_notΩ : z ∉ Ω := by
    intro hzΩ
    have hmem : z ∈ V ∩ Ω := ⟨hzV, hzΩ⟩
    rw [hchart] at hmem
    have hlt : φ z < 0 := hmem.2
    linarith
  have hz_cl : z ∈ closure Ω := by
    rw [mem_closure_iff_nhds]
    intro U hU
    set v := -gradient φ z
    have hray_deriv : HasDerivAt (fun t : ℝ ↦ φ (z + t • v)) (-‖gradient φ z‖ ^ 2) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
      have hfd : HasFDerivAt φ (fderiv ℝ φ z) (z + (0 : ℝ) • v) := by
        simpa using (hφ_c1.differentiable one_ne_zero z).hasFDerivAt
      have hcomp := hfd.comp_hasDerivAt 0 hlin
      refine hcomp.congr_deriv ?_
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
      change inner ℝ (gradient φ z) (-gradient φ z) = -‖gradient φ z‖ ^ 2
      rw [inner_neg_right, real_inner_self_eq_norm_sq]
    have hslope_neg : -‖gradient φ z‖ ^ 2 < 0 :=
      neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hgrad))
    have hcont_ray : Continuous (fun t : ℝ ↦ z + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hUV : ∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • v ∈ U ∩ V :=
      nhdsWithin_le_nhds ((hcont_ray.continuousAt.preimage_mem_nhds
        (by simpa using inter_mem hU (hV_open.mem_nhds hzV))))
    have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ (z + t • v) < 0 := by
      filter_upwards [self_mem_nhdsWithin,
        hray_deriv.tendsto_slope_zero_right.eventually (gt_mem_nhds hslope_neg)] with t ht hst
      rw [zero_add, zero_smul, add_zero, hz0, sub_zero, smul_eq_mul] at hst
      exact (mul_neg_iff.mp hst).elim (fun h ↦ h.2)
        (fun h ↦ absurd h.1 (not_lt.mpr (inv_pos.mpr ht).le))
    obtain ⟨t, ⟨htU, htV⟩, htφ⟩ := (hUV.and hlt).exists
    have hmem : z + t • v ∈ V ∩ {w | φ w < 0} := ⟨htV, htφ⟩
    rw [← hchart] at hmem
    exact ⟨z + t • v, htU, hmem.2⟩
  rw [frontier, hΩ_open.interior_eq]
  exact ⟨hz_cl, hz_notΩ⟩

/-- On a smooth local defining chart `(V, φ)` around `y₀ ∈ frontier Ω`, the normalized negative
gradient `-(‖∇φ y₀‖⁻¹) • ∇φ y₀` is an inward unit normal to `Ω` at `y₀`. -/
theorem hasInwardUnitNormalAt_of_chart {Ω V : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΩ_open : IsOpen Ω) (hV_open : IsOpen V)
    (hφ_smooth : ContDiff ℝ ∞ φ) (hchart : V ∩ Ω = V ∩ {z | φ z < 0})
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀V : y₀ ∈ V) (hy₀_fr : y₀ ∈ frontier Ω)
    (hgrad : gradient φ y₀ ≠ 0) :
    HasInwardUnitNormalAt Ω (-(‖gradient φ y₀‖⁻¹) • gradient φ y₀) y₀ := by
  have hφ_c1 : ContDiff ℝ 1 φ := hφ_smooth.of_le (by simp)
  have hφ0 : φ y₀ = 0 :=
    chart_eq_zero_on_frontier hΩ_open hV_open hφ_c1.continuous hchart hy₀V hy₀_fr
  set g₀ : ℝ := ‖gradient φ y₀‖
  have hg₀_pos : 0 < g₀ := norm_pos_iff.mpr hgrad
  set ν' : EuclideanSpace ℝ (Fin m) := (-(g₀⁻¹)) • gradient φ y₀
  have hν'_norm : ‖ν'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hg₀_pos),
      inv_mul_cancel₀ hg₀_pos.ne']
  have hinner_ν' : inner ℝ (gradient φ y₀) ν' = -g₀ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hg₀_pos.ne']
    ring
  refine hasInwardUnitNormalAt_iff.mpr ⟨hy₀_fr, hν'_norm, ?_, ?_⟩
  · have hray_deriv : HasDerivAt (fun r : ℝ ↦ φ (y₀ + r • ν')) (-g₀) 0 := by
      have hlin : HasDerivAt (fun r : ℝ ↦ y₀ + r • ν') ν' 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν').const_add y₀
      have hfd : HasFDerivAt φ (fderiv ℝ φ y₀) (y₀ + (0 : ℝ) • ν') := by
        simpa using (hφ_c1.differentiable one_ne_zero y₀).hasFDerivAt
      refine (hfd.comp_hasDerivAt 0 hlin).congr_deriv ?_
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
      exact hinner_ν'
    have hcont_ray : Continuous (fun r : ℝ ↦ y₀ + r • ν') :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hV_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), y₀ + r • ν' ∈ V :=
      nhdsWithin_le_nhds (hcont_ray.continuousAt.preimage_mem_nhds
        (by simpa using hV_open.mem_nhds hy₀V))
    have hφ_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), φ (y₀ + r • ν') < 0 := by
      filter_upwards [self_mem_nhdsWithin,
        hray_deriv.tendsto_slope_zero_right.eventually (gt_mem_nhds (neg_lt_zero.mpr hg₀_pos))] with
        r hr hsr
      rw [zero_add, zero_smul, add_zero, hφ0, sub_zero, smul_eq_mul] at hsr
      exact (mul_neg_iff.mp hsr).elim (fun h ↦ h.2)
        (fun h ↦ absurd h.1 (not_lt.mpr (inv_pos.mpr hr).le))
    obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp (hV_ev.and hφ_ev)
    refine ⟨ε, hε_pos, fun r hr ↦ ?_⟩
    have hr_mem : r ∈ ball (0 : ℝ) ε := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact hr.2
    obtain ⟨h1, h2⟩ := hε ⟨hr_mem, hr.1⟩
    have hmem : y₀ + r • ν' ∈ V ∩ {z | φ z < 0} := ⟨h1, h2⟩
    rw [← hchart] at hmem
    exact hmem.2
  · intro τ hτ
    have hτ_grad : inner ℝ (gradient φ y₀) τ = 0 := by
      have h1 : inner ℝ τ ((-(g₀⁻¹)) • gradient φ y₀) = 0 := hτ
      rw [inner_smul_right, mul_eq_zero] at h1
      rcases h1 with h0 | h0
      · exact absurd h0 (neg_ne_zero.mpr (inv_ne_zero hg₀_pos.ne'))
      · rwa [real_inner_comm]
    let A : ℝ × ℝ → EuclideanSpace ℝ (Fin m) := fun p ↦ y₀ + p.1 • τ + p.2 • ν'
    let g : ℝ × ℝ → ℝ := fun p ↦ φ (A p)
    have hA_cd : ContDiff ℝ ∞ A :=
      (contDiff_const.add (contDiff_fst.smul contDiff_const)).add (contDiff_snd.smul contDiff_const)
    have hg_cd : ContDiffAt ℝ 1 g (0, 0) :=
      ((hφ_smooth.comp hA_cd).of_le (by simp)).contDiffAt
    have hA_deriv : HasFDerivAt A
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight τ +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ν') (0, 0) := by
      have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 • τ)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight τ) (0, 0) :=
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).smul_const τ
      have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 • ν')
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ν') (0, 0) :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).smul_const ν'
      exact (h1.const_add y₀).fun_add h2
    have hg_fd : HasFDerivAt g ((-g₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
      have hφ_fd : HasFDerivAt φ (fderiv ℝ φ y₀) (A (0, 0)) := by
        simpa [A] using (hφ_c1.differentiable one_ne_zero y₀).hasFDerivAt
      have hcomp : HasFDerivAt g
          ((fderiv ℝ φ y₀).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight τ +
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ν')) (0, 0) :=
        hφ_fd.comp (0, 0) hA_deriv
      have hfderiv_eq : (fderiv ℝ φ y₀).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight τ +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ν') =
          (-g₀) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        apply ContinuousLinearMap.ext
        rintro ⟨r, s⟩
        change fderiv ℝ φ y₀ (r • τ + s • ν') = (-g₀) * s
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ),
          ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
        change r * inner ℝ (gradient φ y₀) τ + s * inner ℝ (gradient φ y₀) ν' = (-g₀) * s
        rw [hτ_grad, hinner_ν']
        ring
      rwa [hfderiv_eq] at hcomp
    have hg_strict : HasStrictFDerivAt g ((-g₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
      have hs := hg_cd.hasStrictFDerivAt_fderiv one_ne_zero
      rwa [hg_fd.fderiv] at hs
    have hcomp_inr :
        (((-g₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) =
          (-g₀) • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp
    have hcomp_inl :
        (((-g₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ) = 0 := by
      ext; simp
    have hinv : (((-g₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L
        ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
      rw [hcomp_inr]
      refine ⟨{
        toFun := fun x ↦ (-g₀) * x
        invFun := fun x ↦ (-g₀)⁻¹ * x
        map_add' := fun x y ↦ mul_add _ _ _
        map_smul' := fun r x ↦ by simp [mul_left_comm]
        left_inv := fun x ↦ by simp [← mul_assoc, inv_mul_cancel₀ hg₀_pos.ne']
        right_inv := fun x ↦ by simp [← mul_assoc, mul_inv_cancel₀ hg₀_pos.ne']
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }, ?_⟩
      ext
      simp
    set sfun : ℝ → ℝ := hg_strict.implicitFunctionOfProdDomain hinv
    have hs0 : sfun 0 = 0 :=
      eq_of_tendsto_nhds (hg_strict.tendsto_implicitFunctionOfProdDomain hinv)
    have hs_deriv : HasDerivAt sfun 0 0 := by
      have hsf := hg_strict.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
      rw [hcomp_inl, ContinuousLinearMap.comp_zero] at hsf
      simpa using hsf.hasFDerivAt.hasDerivAt
    have hs_eq : ∀ᶠ r in 𝓝 (0 : ℝ), g (r, sfun r) = g (0, 0) :=
      hg_strict.eventually_apply_implicitFunctionOfProdDomain hinv
    let γ : ℝ → EuclideanSpace ℝ (Fin m) := fun r ↦ y₀ + r • τ + sfun r • ν'
    have hγ0 : γ 0 = y₀ := by simp [γ, hs0]
    have hγ_deriv : HasDerivAt γ τ 0 := by
      have h1 : HasDerivAt (fun r : ℝ ↦ y₀ + r • τ) τ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const τ).const_add y₀
      have h2 : HasDerivAt (fun r : ℝ ↦ sfun r • ν') ((0 : ℝ) • ν') 0 := hs_deriv.smul_const ν'
      simpa [γ] using h1.fun_add h2
    refine ⟨γ, hγ0, hγ_deriv, ?_⟩
    have hγ_cont : ContinuousAt γ 0 := hγ_deriv.continuousAt
    have hgrad_cont : Continuous (gradient φ) := hφ_c1.continuous_gradient one_ne_zero
    have hV_ev : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ V :=
      hγ_cont.preimage_mem_nhds (by rw [hγ0]; exact hV_open.mem_nhds hy₀V)
    have hne_ev : ∀ᶠ r in 𝓝 (0 : ℝ), gradient φ (γ r) ≠ 0 := by
      have hopen_ne : IsOpen {z : EuclideanSpace ℝ (Fin m) | gradient φ z ≠ 0} :=
        isOpen_ne.preimage hgrad_cont
      exact hγ_cont.preimage_mem_nhds (by rw [hγ0]; exact hopen_ne.mem_nhds hgrad)
    filter_upwards [hs_eq, hV_ev, hne_ev] with r hr_eq hrV hrne
    have hφγ : φ (γ r) = 0 := by
      simpa [g, A, γ, hφ0] using hr_eq
    exact mem_frontier_of_chart_zero hΩ_open hV_open hφ_c1 hchart hrV hφγ hrne

/-- Every boundary point of a smooth bounded Euclidean domain admits an inward unit normal. -/
theorem exists_hasInwardUnitNormalAt_of_isSmoothBoundedDomain
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsSmoothBoundedDomain Ω)
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ frontier Ω) :
    ∃ ν' : EuclideanSpace ℝ (Fin m), HasInwardUnitNormalAt Ω ν' y₀ := by
  obtain ⟨V, φ, hV_open, hy₀V, hφ_smooth, -, hgrad_ne, hchart⟩ :=
    (isSmoothBoundedDomain_iff.mp hΩ).2.2 y₀ hy₀
  exact ⟨-(‖gradient φ y₀‖⁻¹) • gradient φ y₀,
    hasInwardUnitNormalAt_of_chart hΩ.isOpen hV_open hφ_smooth hchart hy₀V hy₀ hgrad_ne⟩

/-- On any `C¹` local defining chart `(V, φ)` around `y ∈ V`, every inward unit normal `ν'` to `Ω`
at `y` satisfies `-∇φ y = ‖∇φ y‖ • ν'`. -/
theorem neg_gradient_eq_norm_smul_of_chart {Ω V : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΩ_open : IsOpen Ω) (hV_open : IsOpen V)
    (hφ_c1 : ContDiff ℝ 1 φ) (hchart : V ∩ Ω = V ∩ {z | φ z < 0})
    {y ν' : EuclideanSpace ℝ (Fin m)} (hyV : y ∈ V)
    (hν' : HasInwardUnitNormalAt Ω ν' y) :
    -gradient φ y = ‖gradient φ y‖ • ν' := by
  obtain ⟨hy_fr, hν'_norm, ⟨ε, hε_pos, hray⟩, htan⟩ := hasInwardUnitNormalAt_iff.mp hν'
  have hφ0 : φ y = 0 := chart_eq_zero_on_frontier hΩ_open hV_open hφ_c1.continuous hchart hyV hy_fr
  have horth : ∀ τ : EuclideanSpace ℝ (Fin m), inner ℝ τ ν' = 0 →
      inner ℝ (gradient φ y) τ = 0 := by
    intro τ hτ
    obtain ⟨γ, hγ0, hγd, hγfr⟩ := htan τ hτ
    have hV_ev : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ V :=
      hγd.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hV_open.mem_nhds hyV)
    have hzero_ev : (fun r ↦ φ (γ r)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hV_ev, hγfr] with r hrV hrfr
      exact chart_eq_zero_on_frontier hΩ_open hV_open hφ_c1.continuous hchart hrV hrfr
    have hcomp : HasDerivAt (fun r ↦ φ (γ r)) (inner ℝ (gradient φ y) τ) 0 := by
      have hfd : HasFDerivAt φ (fderiv ℝ φ y) (γ 0) := by
        rw [hγ0]; exact (hφ_c1.differentiable one_ne_zero y).hasFDerivAt
      refine (hfd.comp_hasDerivAt 0 hγd).congr_deriv ?_
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
      rfl
    have hd0 : HasDerivAt (fun r ↦ φ (γ r)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero_ev
    exact hcomp.unique hd0
  set α : ℝ := inner ℝ (gradient φ y) ν'
  have hdecomp : gradient φ y = α • ν' := by
    set w := gradient φ y - α • ν'
    have hw_orth : inner ℝ w ν' = 0 := by
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hν'_norm]
      simp [α]
    have hw_self : inner ℝ w w = 0 := by
      calc inner ℝ w w = inner ℝ (gradient φ y) w - α * inner ℝ ν' w := by
            rw [inner_sub_left, inner_smul_left]; simp
        _ = 0 - α * 0 := by rw [horth w hw_orth, real_inner_comm, hw_orth]
        _ = 0 := by ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hw_self)
  have hα_nonpos : α ≤ 0 := by
    have hray_deriv : HasDerivAt (fun r : ℝ ↦ φ (y + r • ν')) α 0 := by
      have hlin : HasDerivAt (fun r : ℝ ↦ y + r • ν') ν' 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν').const_add y
      have hfd : HasFDerivAt φ (fderiv ℝ φ y) (y + (0 : ℝ) • ν') := by
        simpa using (hφ_c1.differentiable one_ne_zero y).hasFDerivAt
      refine (hfd.comp_hasDerivAt 0 hlin).congr_deriv ?_
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
      rfl
    have hcont_ray : Continuous (fun r : ℝ ↦ y + r • ν') :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hV_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), y + r • ν' ∈ V :=
      nhdsWithin_le_nhds (hcont_ray.continuousAt.preimage_mem_nhds
        (by simpa using hV_open.mem_nhds hyV))
    have hIoo_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) ε :=
      Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hε_pos))
    refine le_of_tendsto hray_deriv.tendsto_slope_zero_right ?_
    filter_upwards [hV_ev, hIoo_ev] with r hrV hrIoo
    have hmem : y + r • ν' ∈ V ∩ Ω := ⟨hrV, hray r hrIoo⟩
    rw [hchart] at hmem
    rw [zero_add, zero_smul, add_zero, hφ0, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hrIoo.1.le) hmem.2.le
  have hnorm_eq : ‖gradient φ y‖ = -α := by
    rw [hdecomp, norm_smul, Real.norm_eq_abs, hν'_norm, mul_one, abs_of_nonpos hα_nonpos]
  rw [hnorm_eq, hdecomp, neg_smul]

/-- Inward unit normals at boundary points of a smooth bounded Euclidean domain are unique. -/
theorem hasInwardUnitNormalAt_unique_of_isSmoothBoundedDomain
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsSmoothBoundedDomain Ω)
    {y₀ ν₁ ν₂ : EuclideanSpace ℝ (Fin m)}
    (h₁ : HasInwardUnitNormalAt Ω ν₁ y₀) (h₂ : HasInwardUnitNormalAt Ω ν₂ y₀) :
    ν₁ = ν₂ := by
  have hy₀ : y₀ ∈ frontier Ω := (hasInwardUnitNormalAt_iff.mp h₁).1
  obtain ⟨V, φ, hV_open, hy₀V, hφ_smooth, -, hgrad_ne, hchart⟩ :=
    (isSmoothBoundedDomain_iff.mp hΩ).2.2 y₀ hy₀
  have hφ_c1 : ContDiff ℝ 1 φ := hφ_smooth.of_le (by simp)
  have e1 := neg_gradient_eq_norm_smul_of_chart hΩ.isOpen hV_open hφ_c1 hchart hy₀V h₁
  have e2 := neg_gradient_eq_norm_smul_of_chart hΩ.isOpen hV_open hφ_c1 hchart hy₀V h₂
  have hpos : ‖gradient φ y₀‖ ≠ 0 := (norm_pos_iff.mpr hgrad_ne).ne'
  exact smul_right_injective (EuclideanSpace ℝ (Fin m)) hpos (e1.symm.trans e2)

end BoundaryNormals

section GlobalDefiningFunction

variable {m : ℕ}

private lemma exists_local_chart_bump {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsSmoothBoundedDomain Ω) {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ closure Ω) :
    ∃ (r : ℝ) (φ : EuclideanSpace ℝ (Fin m) → ℝ),
      0 < r ∧ ContDiff ℝ ∞ φ ∧
      (∀ z ∈ closedBall y₀ (2 * r), z ∈ Ω → φ z < 0) ∧
      (y₀ ∈ Ω → φ y₀ < 0) ∧
      (∀ z ∈ closedBall y₀ (2 * r), z ∈ frontier Ω →
        φ z = 0 ∧ ∀ ν', HasInwardUnitNormalAt Ω ν' z →
          -gradient φ z = ‖gradient φ z‖ • ν' ∧ 0 < ‖gradient φ z‖) ∧
      (y₀ ∈ frontier Ω → 0 < ‖gradient φ y₀‖) := by
  by_cases hy₀Ω : y₀ ∈ Ω
  · obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hΩ.isOpen y₀ hy₀Ω
    refine ⟨R / 3, fun _ ↦ -1, by positivity, contDiff_const,
      fun _ _ _ ↦ by norm_num, fun _ ↦ by norm_num, fun z hz hfr ↦ ?_,
      fun hfr ↦ absurd hy₀Ω (by have := hfr.2; rwa [hΩ.isOpen.interior_eq] at this)⟩
    have hzΩ : z ∈ Ω := hR_sub (by
      rw [mem_ball]
      have : dist z y₀ ≤ 2 * (R / 3) := hz
      linarith)
    exact absurd hzΩ (by have := hfr.2; rwa [hΩ.isOpen.interior_eq] at this)
  · have hy₀_fr : y₀ ∈ frontier Ω := by
      rw [frontier, hΩ.isOpen.interior_eq]
      exact ⟨hy₀, hy₀Ω⟩
    obtain ⟨V, φ, hV_open, hy₀V, hφ_smooth, -, hgrad_ne, hchart⟩ :=
      (isSmoothBoundedDomain_iff.mp hΩ).2.2 y₀ hy₀_fr
    have hφ_c1 : ContDiff ℝ 1 φ := hφ_smooth.of_le (by simp)
    have hgrad_cont : Continuous (gradient φ) := hφ_c1.continuous_gradient one_ne_zero
    have hopen_good : IsOpen (V ∩ {z | gradient φ z ≠ 0}) :=
      hV_open.inter (isOpen_ne.preimage hgrad_cont)
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hopen_good y₀ ⟨hy₀V, hgrad_ne⟩
    refine ⟨R / 3, φ, by positivity, hφ_smooth, ?_, fun h ↦ absurd h hy₀Ω, ?_,
      fun _ ↦ norm_pos_iff.mpr hgrad_ne⟩
    · intro z hz hzΩ
      have hz_in : z ∈ V ∩ {w | gradient φ w ≠ 0} := hR_sub (by
        rw [mem_ball]
        have : dist z y₀ ≤ 2 * (R / 3) := hz
        linarith)
      have hmem : z ∈ V ∩ Ω := ⟨hz_in.1, hzΩ⟩
      rw [hchart] at hmem
      exact hmem.2
    · intro z hz hz_fr
      have hz_in : z ∈ V ∩ {w | gradient φ w ≠ 0} := hR_sub (by
        rw [mem_ball]
        have : dist z y₀ ≤ 2 * (R / 3) := hz
        linarith)
      refine ⟨chart_eq_zero_on_frontier hΩ.isOpen hV_open hφ_c1.continuous hchart hz_in.1 hz_fr,
        fun ν' hν' ↦ ⟨neg_gradient_eq_norm_smul_of_chart hΩ.isOpen hV_open hφ_c1 hchart
          hz_in.1 hν', norm_pos_iff.mpr hz_in.2⟩⟩

private lemma exists_smooth_defining_raw {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsSmoothBoundedDomain Ω) :
    ∃ ρ₀ : EuclideanSpace ℝ (Fin m) → ℝ,
      ContDiff ℝ ∞ ρ₀ ∧
      (∀ y ∈ Ω, 0 < ρ₀ y) ∧
      (∀ y ∈ frontier Ω, ρ₀ y = 0) ∧
      (∀ y ∈ frontier Ω, ∀ ν', HasInwardUnitNormalAt Ω ν' y →
        ∃ c : ℝ, 0 < c ∧ gradient ρ₀ y = c • ν') := by
  choose! r_fn φ_fn hr_pos hφ_smooth hφ_neg hφ_self_neg hφ_fr _ using
    fun (y₀ : EuclideanSpace ℝ (Fin m)) (hy₀ : y₀ ∈ closure Ω) ↦
      exists_local_chart_bump hΩ hy₀
  obtain ⟨t, ht_cov⟩ := hΩ.isCompact_closure.elim_nhds_subcover'
    (fun y₀ _ ↦ ball y₀ (r_fn y₀)) (fun y₀ hy₀ ↦ ball_mem_nhds _ (hr_pos y₀ hy₀))
  let bump : closure Ω → ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) := fun p ↦
    ⟨r_fn p.val, 2 * r_fn p.val, hr_pos p.val p.property, by linarith [hr_pos p.val p.property]⟩
  let b : closure Ω → EuclideanSpace ℝ (Fin m) → ℝ := fun p y ↦ (bump p) (y - p.val)
  have hb_cd : ∀ p : closure Ω, ContDiff ℝ ∞ (b p) := fun p ↦
    (bump p).contDiff.comp (contDiff_id.sub contDiff_const)
  have hb_nonneg : ∀ p y, 0 ≤ b p y := fun p y ↦ (bump p).nonneg
  have hb_one : ∀ p y, y ∈ ball p.val (r_fn p.val) → b p y = 1 := fun p y hy ↦ by
    apply (bump p).one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact (mem_ball.mp hy).le
  have hb_tsupp : ∀ p, tsupport (b p) ⊆ closedBall p.val (2 * r_fn p.val) := fun p ↦ by
    refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
    have h1 : y - p.val ∈ tsupport (bump p) := subset_tsupport _ hy
    rw [ContDiffBump.tsupport_eq] at h1
    simpa [mem_closedBall, dist_eq_norm, bump] using h1
  let ρ₀ : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ ∑ p ∈ t, b p y * (-φ_fn p.val y)
  refine ⟨ρ₀, ?_, ?_, ?_, ?_⟩
  · exact ContDiff.sum fun p _ ↦ (hb_cd p).mul (hφ_smooth p.val p.property).neg
  · intro y hyΩ
    have hnonneg : ∀ p ∈ t, 0 ≤ b p y * (-φ_fn p.val y) := fun p _ ↦ by
      by_cases hb0 : b p y = 0
      · simp [hb0]
      · have hy_cb : y ∈ closedBall p.val (2 * r_fn p.val) :=
          hb_tsupp p (subset_tsupport _ hb0)
        exact mul_nonneg (hb_nonneg p y) (neg_nonneg.mpr (hφ_neg p.val p.property y hy_cb hyΩ).le)
    obtain ⟨p₀, hp₀t, hp₀_ball⟩ := mem_iUnion₂.mp (ht_cov (subset_closure hyΩ))
    have hpos_p₀ : 0 < b p₀ y * (-φ_fn p₀.val y) := by
      rw [hb_one p₀ y hp₀_ball, one_mul, neg_pos]
      exact hφ_neg p₀.val p₀.property y (by
        rw [mem_closedBall]; linarith [mem_ball.mp hp₀_ball, hr_pos p₀.val p₀.property]) hyΩ
    exact Finset.sum_pos' hnonneg ⟨p₀, hp₀t, hpos_p₀⟩
  · intro y hy_fr
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hb0 : b p y = 0
    · simp [hb0]
    · have hy_cb : y ∈ closedBall p.val (2 * r_fn p.val) :=
        hb_tsupp p (subset_tsupport _ hb0)
      rw [(hφ_fr p.val p.property y hy_cb hy_fr).1]; simp
  · intro y hy_fr ν' hν'
    have hterm_grad : ∀ p : closure Ω,
        ∃ c_p : ℝ, 0 ≤ c_p ∧ (y ∈ ball p.val (r_fn p.val) → 0 < c_p) ∧
          gradient (fun z ↦ b p z * (-φ_fn p.val z)) y = c_p • ν' := by
      intro p
      by_cases hy_cb : y ∈ closedBall p.val (2 * r_fn p.val)
      · obtain ⟨hφ0, hgr⟩ := hφ_fr p.val p.property y hy_cb hy_fr
        obtain ⟨hgr_eq, hgr_pos⟩ := hgr ν' hν'
        refine ⟨b p y * ‖gradient (φ_fn p.val) y‖,
          mul_nonneg (hb_nonneg p y) hgr_pos.le,
          fun hyb ↦ by rw [hb_one p y hyb, one_mul]; exact hgr_pos, ?_⟩
        have hfd_b : HasFDerivAt (b p) (fderiv ℝ (b p) y) y :=
          ((hb_cd p).differentiable (by simp) y).hasFDerivAt
        have hfd_φ : HasFDerivAt (fun z ↦ -φ_fn p.val z) (fderiv ℝ (fun z ↦ -φ_fn p.val z) y) y :=
          ((hφ_smooth p.val p.property).neg.differentiable (by simp) y).hasFDerivAt
        have hmul := hfd_b.fun_mul hfd_φ
        rw [hφ0, neg_zero, zero_smul, add_zero] at hmul
        apply ext_inner_right ℝ; intro v
        rw [gradient, InnerProductSpace.toDual_symm_apply, hmul.fderiv,
          smul_apply, smul_eq_mul, mul_smul, inner_smul_left,
          ← hgr_eq, inner_neg_left, gradient, InnerProductSpace.toDual_symm_apply]
        simp
      · have hev0 : (fun z ↦ b p z * (-φ_fn p.val z)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
          have hnot_tsupp : y ∉ tsupport (b p) := fun h ↦ hy_cb (hb_tsupp p h)
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot_tsupp] with z hz
          simp [hz]
        refine ⟨0, le_rfl, fun hyb ↦ absurd (by
          rw [mem_closedBall]; linarith [mem_ball.mp hyb, hr_pos p.val p.property]) hy_cb, ?_⟩
        rw [gradient, hev0.fderiv_eq]
        simp
    choose c_fn hc_nonneg hc_pos hc_eq using hterm_grad
    have hsum_fd : HasFDerivAt ρ₀ (∑ p ∈ t, fderiv ℝ (fun z ↦ b p z * (-φ_fn p.val z)) y) y :=
      HasFDerivAt.fun_sum fun p _ ↦
        (((hb_cd p).mul (hφ_smooth p.val p.property).neg).differentiable (by simp) y).hasFDerivAt
    have hgrad_sum : gradient ρ₀ y = (∑ p ∈ t, c_fn p) • ν' := by
      apply ext_inner_right ℝ; intro v
      rw [gradient, InnerProductSpace.toDual_symm_apply, hsum_fd.fderiv,
        sum_apply, Finset.sum_smul, sum_inner]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← hc_eq p, gradient, InnerProductSpace.toDual_symm_apply]
    obtain ⟨p₀, hp₀t, hp₀_ball⟩ := mem_iUnion₂.mp (ht_cov hy_fr.1)
    exact ⟨∑ p ∈ t, c_fn p, Finset.sum_pos' (fun p _ ↦ hc_nonneg p) ⟨p₀, hp₀t, hc_pos p₀ hp₀_ball⟩,
      hgrad_sum⟩

private lemma local_grad_sq_error_le_rho {Ω U : Set (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsSmoothBoundedDomain Ω) (hU_open : IsOpen U) (hU_sub : closure Ω ⊆ U)
    {ρ : EuclideanSpace ℝ (Fin m) → ℝ} (hρ_cd : ContDiffOn ℝ 2 ρ U)
    (hρ_pos : ∀ y ∈ Ω, 0 < ρ y) (hρ_fr : ∀ y ∈ frontier Ω, ρ y = 0)
    (hρ_grad_fr : ∀ y ∈ frontier Ω, ‖gradient ρ y‖ = 1)
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ closure Ω) :
    ∃ (r C : ℝ), 0 < r ∧ 0 ≤ C ∧
      ∀ y ∈ closure Ω ∩ ball y₀ r, |1 - ‖gradient ρ y‖ ^ 2| ≤ C * ρ y := by
  let h : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ 1 - ‖gradient ρ z‖ ^ 2
  have hgrad_cd : ContDiffOn ℝ 1 (gradient ρ) U := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ ρ) U := by
      have h1 := hρ_cd.fderivWithin (m := 1) hU_open.uniqueDiffOn (by decide)
      refine h1.congr fun z hz ↦ ?_
      exact (fderivWithin_of_isOpen hU_open hz).symm
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.contDiff.comp_contDiffOn
      hfd).congr fun _ _ ↦ rfl
  have hh_cd : ContDiffOn ℝ 1 h U := by
    have hsq : ContDiffOn ℝ 1 (fun z ↦ inner ℝ (gradient ρ z) (gradient ρ z)) U :=
      hgrad_cd.inner ℝ hgrad_cd
    exact (contDiffOn_const (c := (1 : ℝ)).sub hsq).congr fun z _ ↦ by
      simp [h]
  have hh_cont : ContinuousAt h y₀ :=
    hh_cd.continuousOn.continuousAt (hU_open.mem_nhds (hU_sub hy₀))
  have hρ_cont : ContinuousAt ρ y₀ :=
    hρ_cd.continuousOn.continuousAt (hU_open.mem_nhds (hU_sub hy₀))
  by_cases hy₀Ω : y₀ ∈ Ω
  · have hρ0_pos : 0 < ρ y₀ := hρ_pos y₀ hy₀Ω
    have hev_ρ : ∀ᶠ y in 𝓝 y₀, ρ y₀ / 2 < ρ y :=
      hρ_cont.eventually (lt_mem_nhds (half_lt_self hρ0_pos))
    have hev_h : ∀ᶠ y in 𝓝 y₀, |h y| < |h y₀| + 1 :=
      (continuous_abs.continuousAt.comp hh_cont).eventually
        (gt_mem_nhds (show (abs ∘ h) y₀ < |h y₀| + 1 by dsimp; linarith))
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.mp (hev_ρ.and hev_h)
    refine ⟨r, 2 * (|h y₀| + 1) / ρ y₀, hr_pos, by positivity, fun y hy ↦ ?_⟩
    obtain ⟨hρy, hhy⟩ := hr y hy.2
    have hmul : 2 * (|h y₀| + 1) / ρ y₀ * (ρ y₀ / 2) = |h y₀| + 1 := by
      field_simp [hρ0_pos.ne']
    have hle : |h y₀| + 1 ≤ 2 * (|h y₀| + 1) / ρ y₀ * ρ y := by
      calc |h y₀| + 1 = 2 * (|h y₀| + 1) / ρ y₀ * (ρ y₀ / 2) := hmul.symm
        _ ≤ 2 * (|h y₀| + 1) / ρ y₀ * ρ y := mul_le_mul_of_nonneg_left hρy.le (by positivity)
    exact hhy.le.trans hle
  · have hy₀_fr : y₀ ∈ frontier Ω := by
      rw [frontier, hΩ.isOpen.interior_eq]
      exact ⟨hy₀, hy₀Ω⟩
    set ν₀ : EuclideanSpace ℝ (Fin m) := gradient ρ y₀
    have hν₀_norm : ‖ν₀‖ = 1 := hρ_grad_fr y₀ hy₀_fr
    have hinner0 : inner ℝ (gradient ρ y₀) ν₀ = 1 := by
      rw [real_inner_self_eq_norm_sq, hν₀_norm, one_pow]
    have hgrad_cont : ContinuousAt (gradient ρ) y₀ :=
      hgrad_cd.continuousOn.continuousAt (hU_open.mem_nhds (hU_sub hy₀))
    have hfderiv_h_cont : ContinuousAt (fderiv ℝ h) y₀ := by
      have hfd_h : ContinuousOn (fderiv ℝ h) U := by
        have h1 := hh_cd.continuousOn_fderivWithin hU_open.uniqueDiffOn le_rfl
        exact h1.congr fun z hz ↦ (fderivWithin_of_isOpen hU_open hz).symm
      exact hfd_h.continuousAt (hU_open.mem_nhds (hU_sub hy₀))
    set L_h : ℝ := ‖fderiv ℝ h y₀‖ + 1
    have hLh_pos : 0 < L_h := by positivity
    have hev_U : ∀ᶠ z in 𝓝 y₀, z ∈ U := hU_open.mem_nhds (hU_sub hy₀)
    have hev_in : ∀ᶠ z in 𝓝 y₀, (1 / 2 : ℝ) < inner ℝ (gradient ρ z) ν₀ :=
      ((hgrad_cont.inner continuousAt_const)).eventually
        (lt_mem_nhds (show (1 / 2 : ℝ) < (fun t ↦ inner ℝ (gradient ρ t) ν₀) y₀ by
          dsimp; rw [hinner0]; norm_num))
    have hev_lip : ∀ᶠ z in 𝓝 y₀, ‖fderiv ℝ h z‖ < L_h :=
      (continuous_norm.continuousAt.comp hfderiv_h_cont).eventually
        (gt_mem_nhds (show (norm ∘ fderiv ℝ h) y₀ < L_h by dsimp [L_h]; linarith))
    obtain ⟨R, hR_pos, hR⟩ := Metric.eventually_nhds_iff_ball.mp (hev_U.and (hev_in.and hev_lip))
    set r₀ : ℝ := R / 3
    have hr₀_pos : 0 < r₀ := by positivity
    have hρ0_eq : ρ y₀ = 0 := hρ_fr y₀ hy₀_fr
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff_ball.mp
      (hρ_cont.eventually (gt_mem_nhds (by rw [hρ0_eq]; exact half_pos hr₀_pos)))
    set r₁ : ℝ := min r₀ r₂
    have hr₁_pos : 0 < r₁ := lt_min hr₀_pos hr₂_pos
    refine ⟨r₁, 2 * L_h, hr₁_pos, by positivity, fun y ⟨hy_cl, hy_ball⟩ ↦ ?_⟩
    by_cases hyΩ : y ∈ Ω
    · have hray_ball : ∀ t ∈ Icc (0 : ℝ) r₀, y - t • ν₀ ∈ ball y₀ R := fun t ht ↦ by
        rw [mem_ball, dist_eq_norm]
        have hy_dist : ‖y - y₀‖ < r₀ := by
          have : dist y y₀ < r₁ := mem_ball.mp hy_ball
          rw [dist_eq_norm] at this
          exact this.trans_le (min_le_left _ _)
        have hsub_eq : (y - t • ν₀) - y₀ = (y - y₀) + (-t) • ν₀ := by
          rw [neg_smul]; abel
        calc ‖(y - t • ν₀) - y₀‖ = ‖(y - y₀) + (-t) • ν₀‖ := by rw [hsub_eq]
          _ ≤ ‖y - y₀‖ + ‖(-t) • ν₀‖ := norm_add_le _ _
          _ = ‖y - y₀‖ + t := by
            rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht.1, hν₀_norm, mul_one]
          _ < R := by
            have ht_le : t ≤ r₀ := ht.2
            dsimp [r₀] at hy_dist ht_le
            linarith
      have hray_deriv : ∀ t ∈ Icc (0 : ℝ) r₀,
          HasDerivAt (fun s : ℝ ↦ ρ (y - s • ν₀)) (-inner ℝ (gradient ρ (y - t • ν₀)) ν₀) t := by
        intro t ht
        have hlin : HasDerivAt (fun s : ℝ ↦ y - s • ν₀) (-ν₀) t := by
          simpa using ((hasDerivAt_id t).smul_const ν₀).const_sub y
        have hdiff_ρ : DifferentiableAt ℝ ρ (y - t • ν₀) :=
          (hρ_cd.differentiableOn (by decide)).differentiableAt
            (hU_open.mem_nhds ((hR _ (hray_ball t ht)).1))
        refine (hdiff_ρ.hasFDerivAt.comp_hasDerivAt t hlin).congr_deriv ?_
        rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), inner_neg_right]
        rfl
      have hρ_drop : ∀ t ∈ Icc (0 : ℝ) r₀, ρ (y - t • ν₀) ≤ ρ y - (1 / 2) * t := by
        let g_ray : ℝ → ℝ := fun s ↦ ρ (y - s • ν₀) + (1 / 2 : ℝ) * s
        have hg_deriv : ∀ s ∈ Icc (0 : ℝ) r₀,
            HasDerivAt g_ray (-inner ℝ (gradient ρ (y - s • ν₀)) ν₀ + (1 / 2 : ℝ)) s :=
          fun s hs ↦ (hray_deriv s hs).fun_add
            (by simpa using (hasDerivAt_id s).const_mul (1 / 2 : ℝ))
        have hg_anti : AntitoneOn g_ray (Icc (0 : ℝ) r₀) :=
          antitoneOn_of_deriv_nonpos (convex_Icc 0 r₀)
            (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
            (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
            (fun s hs ↦ by
              rw [(hg_deriv s (interior_subset hs)).deriv]
              linarith [(hR _ (hray_ball s (interior_subset hs))).2.1])
        intro t ht
        have hle := hg_anti ⟨le_rfl, hr₀_pos.le⟩ ht ht.1
        dsimp [g_ray] at hle
        simp only [zero_smul, sub_zero, mul_zero, add_zero] at hle
        linarith
      let S : Set ℝ := {t ∈ Icc (0 : ℝ) r₀ | y - t • ν₀ ∉ Ω}
      have hS_ne : S.Nonempty := by
        by_contra hS_emp
        rw [Set.not_nonempty_iff_eq_empty] at hS_emp
        have hr₀_in : y - r₀ • ν₀ ∈ Ω := by
          by_contra hnot
          have hmem : r₀ ∈ S := ⟨⟨hr₀_pos.le, le_rfl⟩, hnot⟩
          rw [hS_emp] at hmem
          exact hmem
        have hpos_r₀ : 0 < ρ (y - r₀ • ν₀) := hρ_pos _ hr₀_in
        have hdrop := hρ_drop r₀ ⟨hr₀_pos.le, le_rfl⟩
        have hρy_lt : ρ y < r₀ / 2 := hr₂ y (by
          rw [mem_ball]; exact (mem_ball.mp hy_ball).trans_le (min_le_right _ _))
        linarith
      have hS_closed : IsClosed S :=
        isClosed_Icc.inter (hΩ.isOpen.isClosed_compl.preimage
          (continuous_const.sub (continuous_id.smul continuous_const)))
      have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
      set T_hit : ℝ := sInf S
      have hT_mem : T_hit ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have hT_pos : 0 < T_hit := by
        rcases eq_or_lt_of_le hT_mem.1.1 with heq | hlt
        · exfalso
          have hnot : y - T_hit • ν₀ ∉ Ω := hT_mem.2
          rw [← heq, zero_smul, sub_zero] at hnot
          exact hnot hyΩ
        · exact hlt
      set z : EuclideanSpace ℝ (Fin m) := y - T_hit • ν₀
      have hz_fr : z ∈ frontier Ω := by
        rw [frontier, hΩ.isOpen.interior_eq]
        refine ⟨?_, hT_mem.2⟩
        have hray_cont : Continuous (fun t : ℝ ↦ y - t • ν₀) :=
          continuous_const.sub (continuous_id.smul continuous_const)
        have htend : Tendsto (fun t : ℝ ↦ y - t • ν₀) (𝓝[<] T_hit) (𝓝 z) :=
          (hray_cont.continuousAt (x := T_hit)).tendsto.mono_left nhdsWithin_le_nhds
        refine mem_closure_of_tendsto htend ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds hT_pos)] with t (ht_lt : t < T_hit) (ht_pos : 0 < t)
        by_contra hnot
        have ht_S : t ∈ S := ⟨⟨ht_pos.le, ht_lt.le.trans hT_mem.1.2⟩, hnot⟩
        exact ht_lt.not_ge (csInf_le hS_bdd ht_S)
      have hρz : ρ z = 0 := hρ_fr z hz_fr
      have hhz : h z = 0 := by
        simp [h, hρ_grad_fr z hz_fr]
      have hρ_lb : (1 / 2) * T_hit ≤ ρ y := by
        have hdrop := hρ_drop T_hit hT_mem.1
        rw [show y - T_hit • ν₀ = z from rfl, hρz] at hdrop
        linarith
      have hseg_lip := (convex_ball y₀ R).norm_image_sub_le_of_norm_fderiv_le
        (𝕜 := ℝ) (f := h) (C := L_h)
        (fun w hw ↦ (hh_cd.differentiableOn one_ne_zero).differentiableAt
          (hU_open.mem_nhds (hR w hw).1))
        (fun w hw ↦ (hR w hw).2.2.le)
        (hray_ball T_hit hT_mem.1)
        (by simpa using hray_ball 0 ⟨le_rfl, hr₀_pos.le⟩)
      rw [show y - T_hit • ν₀ = z from rfl, hhz, sub_zero, Real.norm_eq_abs] at hseg_lip
      have hnorm_yz : ‖y - z‖ = T_hit := by
        simp [z, norm_smul, Real.norm_eq_abs, abs_of_pos hT_pos, hν₀_norm]
      rw [hnorm_yz] at hseg_lip
      have hfin : |h y| ≤ 2 * L_h * ρ y := by nlinarith [hseg_lip, hρ_lb, hLh_pos]
      exact hfin
    · have hy_fr : y ∈ frontier Ω := by
        rw [frontier, hΩ.isOpen.interior_eq]
        exact ⟨hy_cl, hyΩ⟩
      have hhy : h y = 0 := by simp [h, hρ_grad_fr y hy_fr]
      rw [show 1 - ‖gradient ρ y‖ ^ 2 = h y from rfl, hhy, abs_zero, hρ_fr y hy_fr, mul_zero]

/-- **Global unit-gradient defining function on a smooth bounded domain**: for any
`IsSmoothBoundedDomain Ω` in `EuclideanSpace ℝ (Fin m)`, there exists a `C²` function `ρ` on an
open neighborhood `U` of `closure Ω` that is positive on `Ω`, vanishes on `frontier Ω`, has
gradient equal to the unique inward unit normal on `frontier Ω`, satisfies the linear gradient-norm
deviation bound `|1 - ‖∇ρ‖²| ≤ C₁ ρ` on `closure Ω`, and enjoys explicit uniform `C²` and
near-boundary gradient lower bounds on `closure Ω`. -/
theorem exists_unitGradientDefiningFn {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsSmoothBoundedDomain Ω) :
    ∃ (ρ : EuclideanSpace ℝ (Fin m) → ℝ) (U : Set (EuclideanSpace ℝ (Fin m)))
        (C₁ R_ρ M_ρ C₂ r₁ : ℝ),
      IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 2 ρ U ∧
      (∀ y ∈ Ω, 0 < ρ y) ∧
      (∀ y ∈ frontier Ω, ρ y = 0) ∧
      (∀ y ∈ closure Ω, 0 ≤ ρ y) ∧
      (∀ y ∈ frontier Ω, HasInwardUnitNormalAt Ω (gradient ρ y) y) ∧
      (∀ y ∈ frontier Ω, ∀ ν', HasInwardUnitNormalAt Ω ν' y → gradient ρ y = ν') ∧
      0 ≤ C₁ ∧ (∀ y ∈ closure Ω, |1 - ‖gradient ρ y‖ ^ 2| ≤ C₁ * ρ y) ∧
      0 < R_ρ ∧ (∀ y ∈ closure Ω, ρ y ≤ R_ρ) ∧
      1 ≤ M_ρ ∧ (∀ y ∈ closure Ω, ‖gradient ρ y‖ ≤ M_ρ) ∧
      0 ≤ C₂ ∧ (∀ y ∈ closure Ω, |Laplacian.laplacian ρ y| ≤ C₂) ∧
      0 < r₁ ∧ (∀ y ∈ closure Ω, ρ y ≤ r₁ → (1 / 2 : ℝ) ≤ ‖gradient ρ y‖) := by
  obtain ⟨ρ₀, hρ₀_cd, hρ₀_pos, hρ₀_fr, hρ₀_grad⟩ := exists_smooth_defining_raw hΩ
  let Dsq : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ ‖gradient ρ₀ y‖ ^ 2 + ρ₀ y ^ 2
  have hgrad₀_cd : ContDiff ℝ ∞ (gradient ρ₀) := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ ρ₀) := hρ₀_cd.fderiv_right (by simp)
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.contDiff.comp hfd
  have hDsq_cd : ContDiff ℝ ∞ Dsq := by
    have h1 : ContDiff ℝ ∞ (fun y ↦ inner ℝ (gradient ρ₀ y) (gradient ρ₀ y)) :=
      hgrad₀_cd.inner ℝ hgrad₀_cd
    have heq : Dsq = fun y ↦ inner ℝ (gradient ρ₀ y) (gradient ρ₀ y) + ρ₀ y ^ 2 :=
      funext fun y ↦ by simp [Dsq]
    rw [heq]
    exact h1.add (hρ₀_cd.pow 2)
  let U : Set (EuclideanSpace ℝ (Fin m)) := {y | 0 < Dsq y}
  have hU_open : IsOpen U := isOpen_lt continuous_const hDsq_cd.continuous
  have hU_sub : closure Ω ⊆ U := by
    intro y hy
    by_cases hyΩ : y ∈ Ω
    · change 0 < ‖gradient ρ₀ y‖ ^ 2 + ρ₀ y ^ 2
      have hpos : 0 < ρ₀ y ^ 2 := sq_pos_of_pos (hρ₀_pos y hyΩ)
      linarith [sq_nonneg ‖gradient ρ₀ y‖]
    · have hy_fr : y ∈ frontier Ω := by
        rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hy, hyΩ⟩
      obtain ⟨ν', hν'⟩ := exists_hasInwardUnitNormalAt_of_isSmoothBoundedDomain hΩ hy_fr
      obtain ⟨c, hc_pos, hgc⟩ := hρ₀_grad y hy_fr ν' hν'
      have hgn : ‖gradient ρ₀ y‖ = c := by
        rw [hgc, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
          (hasInwardUnitNormalAt_iff.mp hν').2.1, mul_one]
      change 0 < ‖gradient ρ₀ y‖ ^ 2 + ρ₀ y ^ 2
      rw [hgn]
      linarith [sq_pos_of_pos hc_pos, sq_nonneg (ρ₀ y)]
  let D : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ Real.sqrt (Dsq y)
  let ρ : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ ρ₀ y / D y
  have hD_cd : ContDiffOn ℝ 2 D U := fun y hy ↦
    ((Real.contDiffAt_sqrt (ne_of_gt hy)).comp y
      (hDsq_cd.of_le (by simp)).contDiffAt).contDiffWithinAt
  have hρ_cd : ContDiffOn ℝ 2 ρ U := fun y hy ↦
    ((hρ₀_cd.of_le (by simp)).contDiffAt.div (hD_cd.contDiffAt (hU_open.mem_nhds hy))
      (Real.sqrt_pos.mpr hy).ne').contDiffWithinAt
  have hρ_pos : ∀ y ∈ Ω, 0 < ρ y := fun y hy ↦
    div_pos (hρ₀_pos y hy) (Real.sqrt_pos.mpr (hU_sub (subset_closure hy)))
  have hρ_fr : ∀ y ∈ frontier Ω, ρ y = 0 := fun y hy ↦ by
    simp [ρ, hρ₀_fr y hy]
  have hρ_nonneg : ∀ y ∈ closure Ω, 0 ≤ ρ y := fun y hy ↦ by
    by_cases hyΩ : y ∈ Ω
    · exact (hρ_pos y hyΩ).le
    · have hy_fr : y ∈ frontier Ω := by
        rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hy, hyΩ⟩
      rw [hρ_fr y hy_fr]
  have hρ_grad_eq : ∀ y ∈ frontier Ω, ∀ ν', HasInwardUnitNormalAt Ω ν' y → gradient ρ y = ν' := by
    intro y hy_fr ν' hν'
    obtain ⟨c, hc_pos, hgc⟩ := hρ₀_grad y hy_fr ν' hν'
    have hgn : ‖gradient ρ₀ y‖ = c := by
      rw [hgc, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
        (hasInwardUnitNormalAt_iff.mp hν').2.1, mul_one]
    have hDy : D y = c := by
      simp [D, Dsq, hρ₀_fr y hy_fr, hgn, Real.sqrt_sq hc_pos.le]
    have hfd_ρ₀ : HasFDerivAt ρ₀ (fderiv ℝ ρ₀ y) y :=
      (hρ₀_cd.differentiable (by simp) y).hasFDerivAt
    have hfd_invD : HasFDerivAt (fun z ↦ (D z)⁻¹) (fderiv ℝ (fun z ↦ (D z)⁻¹) y) y :=
      ((hD_cd.contDiffAt (hU_open.mem_nhds (hU_sub hy_fr.1))).inv
        (by rw [hDy]; exact hc_pos.ne')).differentiableAt (by decide) |>.hasFDerivAt
    have hmul := hfd_ρ₀.fun_mul hfd_invD
    rw [hρ₀_fr y hy_fr, zero_smul, zero_add] at hmul
    have hρ_eq : ρ = fun z ↦ ρ₀ z * (D z)⁻¹ := funext fun z ↦ div_eq_mul_inv _ _
    apply ext_inner_right ℝ; intro v
    rw [gradient, InnerProductSpace.toDual_symm_apply, hρ_eq, hmul.fderiv,
      smul_apply, smul_eq_mul, hDy, ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
    change c⁻¹ * inner ℝ (gradient ρ₀ y) v = inner ℝ ν' v
    rw [hgc, inner_smul_left, RCLike.conj_to_real, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
  have hρ_inward : ∀ y ∈ frontier Ω, HasInwardUnitNormalAt Ω (gradient ρ y) y := by
    intro y hy_fr
    obtain ⟨ν', hν'⟩ := exists_hasInwardUnitNormalAt_of_isSmoothBoundedDomain hΩ hy_fr
    rwa [hρ_grad_eq y hy_fr ν' hν']
  have hρ_grad_norm_fr : ∀ y ∈ frontier Ω, ‖gradient ρ y‖ = 1 := fun y hy_fr ↦
    (hasInwardUnitNormalAt_iff.mp (hρ_inward y hy_fr)).2.1
  choose! r_loc C_loc hr_loc_pos hC_loc_nonneg hloc_err using
    fun (y₀ : EuclideanSpace ℝ (Fin m)) (hy₀ : y₀ ∈ closure Ω) ↦
      local_grad_sq_error_le_rho hΩ hU_open hU_sub hρ_cd hρ_pos hρ_fr hρ_grad_norm_fr hy₀
  obtain ⟨t_err, ht_err_cov⟩ := hΩ.isCompact_closure.elim_nhds_subcover'
    (fun y₀ _ ↦ ball y₀ (r_loc y₀)) (fun y₀ hy₀ ↦ ball_mem_nhds _ (hr_loc_pos y₀ hy₀))
  let C₁ : ℝ := ∑ p ∈ t_err, C_loc p.val
  have hC₁_nonneg : 0 ≤ C₁ := Finset.sum_nonneg fun p _ ↦ hC_loc_nonneg p.val p.property
  have hC₁_err : ∀ y ∈ closure Ω, |1 - ‖gradient ρ y‖ ^ 2| ≤ C₁ * ρ y := by
    intro y hy
    obtain ⟨p₀, hp₀t, hp₀_ball⟩ := mem_iUnion₂.mp (ht_err_cov hy)
    have hle1 : |1 - ‖gradient ρ y‖ ^ 2| ≤ C_loc p₀.val * ρ y :=
      hloc_err p₀.val p₀.property y ⟨hy, hp₀_ball⟩
    have hCp₀_le : C_loc p₀.val ≤ C₁ :=
      Finset.single_le_sum (fun p _ ↦ hC_loc_nonneg p.val p.property) hp₀t
    exact hle1.trans (mul_le_mul_of_nonneg_right hCp₀_le (hρ_nonneg y hy))
  have hρ_cont_cl : ContinuousOn ρ (closure Ω) := hρ_cd.continuousOn.mono hU_sub
  have hgrad_cont_U : ContinuousOn (gradient ρ) U := by
    have hfd : ContinuousOn (fderiv ℝ ρ) U :=
      (hρ_cd.continuousOn_fderivWithin hU_open.uniqueDiffOn (by decide)).congr fun z hz ↦
        (fderivWithin_of_isOpen hU_open hz).symm
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.continuous.comp_continuousOn
      hfd).congr fun _ _ ↦ rfl
  have hgrad_cont_cl : ContinuousOn (gradient ρ) (closure Ω) := hgrad_cont_U.mono hU_sub
  have hlap_cont_cl : ContinuousOn (Laplacian.laplacian ρ) (closure Ω) :=
    (hρ_cd.continuousOn_laplacian hU_open).mono hU_sub
  obtain ⟨B_ρ, hB_ρ⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hρ_cont_cl
  obtain ⟨B_g, hB_g⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hgrad_cont_cl
  obtain ⟨B_l, hB_l⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hlap_cont_cl
  let R_ρ : ℝ := max B_ρ 0 + 1
  let M_ρ : ℝ := max B_g 1
  let C₂ : ℝ := max B_l 0
  have hR_ρ_pos : 0 < R_ρ := by positivity
  have hR_ρ_le : ∀ y ∈ closure Ω, ρ y ≤ R_ρ := fun y hy ↦ by
    have h1 : |ρ y| ≤ B_ρ := by simpa [Real.norm_eq_abs] using hB_ρ y hy
    linarith [le_abs_self (ρ y), le_max_left B_ρ 0]
  have hM_ρ_ge : 1 ≤ M_ρ := le_max_right B_g 1
  have hM_ρ_le : ∀ y ∈ closure Ω, ‖gradient ρ y‖ ≤ M_ρ := fun y hy ↦
    (hB_g y hy).trans (le_max_left B_g 1)
  have hC₂_nonneg : 0 ≤ C₂ := le_max_right B_l 0
  have hC₂_le : ∀ y ∈ closure Ω, |Laplacian.laplacian ρ y| ≤ C₂ := fun y hy ↦
    (by simpa [Real.norm_eq_abs] using hB_l y hy : |Laplacian.laplacian ρ y| ≤ B_l).trans
      (le_max_left B_l 0)
  have hr₁_ex : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ y ∈ closure Ω, ρ y ≤ r₁ → (1 / 2 : ℝ) ≤ ‖gradient ρ y‖ := by
    let K : Set (EuclideanSpace ℝ (Fin m)) := {y ∈ closure Ω | ‖gradient ρ y‖ ≤ (1 / 2 : ℝ)}
    have hK_closed : IsClosed K := by
      have h1 : IsClosed {y : closure Ω | ‖gradient ρ y.val‖ ≤ (1 / 2 : ℝ)} :=
        isClosed_le
          (continuous_norm.comp (continuousOn_iff_continuous_domRestrict.mp hgrad_cont_cl))
          continuous_const
      have hK_eq : K = Subtype.val '' {y : closure Ω | ‖gradient ρ y.val‖ ≤ (1 / 2 : ℝ)} := by
        ext y; simp [K, and_comm]
      rw [hK_eq]
      exact (isCompact_iff_isCompact_univ.mp hΩ.isCompact_closure |>.of_isClosed_subset
        h1 (subset_univ _)).image continuous_subtypeVal |>.isClosed
    have hK_compact : IsCompact K :=
      hΩ.isCompact_closure.of_isClosed_subset hK_closed (fun _ hy ↦ hy.1)
    by_cases hK_ne : K.Nonempty
    · obtain ⟨y_min, hy_min_K, hy_min_le⟩ :=
        hK_compact.exists_isMinOn hK_ne (hρ_cont_cl.mono (fun _ hy ↦ hy.1))
      have hy_min_Ω : y_min ∈ Ω := by
        by_contra hnot
        have hfr : y_min ∈ frontier Ω := by
          rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hy_min_K.1, hnot⟩
        have h1 : ‖gradient ρ y_min‖ = 1 := hρ_grad_norm_fr y_min hfr
        linarith [hy_min_K.2]
      have hmin_pos : 0 < ρ y_min := hρ_pos y_min hy_min_Ω
      refine ⟨ρ y_min / 2, half_pos hmin_pos, fun y hy hρy ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have hyK : y ∈ K := ⟨hy, hlt.le⟩
      have hle : ρ y_min ≤ ρ y := hy_min_le hyK
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
      refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have hyK : y ∈ K := ⟨hy, hlt.le⟩
      rw [hK_ne] at hyK
      exact hyK
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hr₁_ex
  exact ⟨ρ, U, C₁, R_ρ, M_ρ, C₂, r₁, hU_open, hU_sub, hρ_cd, hρ_pos, hρ_fr, hρ_nonneg,
    hρ_inward, hρ_grad_eq, hC₁_nonneg, hC₁_err, hR_ρ_pos, hR_ρ_le, hM_ρ_ge, hM_ρ_le,
    hC₂_nonneg, hC₂_le, hr₁_pos, hr₁⟩

end GlobalDefiningFunction

end TauCeti.PDE

end
