/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Polar Separation for Homogeneous Planar Harmonic Maps

Develops the moving planar polar orthonormal frame `(polarUnitVec θ, polarTanVec θ)` on
`EuclideanSpace ℝ (Fin 2)` and proves the angular ordinary differential equation reduction,
trigonometric/affine representation, and squared-norm oscillation identity for radially homogeneous
planar harmonic maps into real normed and inner product spaces.

## Main declarations

- `InnerProductSpace.polarUnitVec`, `InnerProductSpace.polarTanVec`,
  `InnerProductSpace.polarOrthonormalBasis`: planar polar unit radial and tangent vectors, their
  norms, inner products, derivatives, and moving orthonormal basis of `EuclideanSpace ℝ (Fin 2)`.
- `InnerProductSpace.laplacian_eq_iteratedFDeriv_polarFrame`: planar Laplacian expressed in the
  moving polar frame `(polarUnitVec θ, polarTanVec θ)`.
- `InnerProductSpace.fderiv_polarUnitVec_of_homogeneous`,
  `InnerProductSpace.iteratedFDeriv_two_polarUnitVec_of_homogeneous`: first and second radial
  directional derivatives at unit radius under local radial homogeneity of degree `α`.
- `InnerProductSpace.contDiffOn_comp_polarUnitVec_of_harmonicOnNhd`,
  `InnerProductSpace.analyticOnNhd_comp_polarUnitVec_of_harmonicOnNhd`: `C^2` and real-analytic
  regularity of the angular trace `θ ↦ w (polarUnitVec θ)`.
- `InnerProductSpace.hasDerivAt_deriv_comp_polarUnitVec_of_harmonicAt`,
  `InnerProductSpace.hasDerivAt_deriv_comp_polarUnitVec_of_harmonicOnNhd`: angular ODE
  `g''(θ) + α ^ 2 • g(θ) = 0` for radially homogeneous planar harmonic maps.
- `InnerProductSpace.exists_eq_cos_add_sin_of_hasDerivAt_deriv_eq`,
  `InnerProductSpace.exists_eq_add_smul_of_hasDerivAt_deriv_eq_zero`: general trigonometric
  (`α ≠ 0`) and affine (`α = 0`) solutions to `g'' + α ^ 2 • g = 0` on convex intervals.
- `InnerProductSpace.exists_eq_cos_add_sin_of_harmonicOnNhd_of_homogeneous`,
  `InnerProductSpace.exists_eq_add_smul_of_harmonicOnNhd_of_homogeneous_zero`: polar separation
  theorems for radially homogeneous planar harmonic maps.
- `InnerProductSpace.hasDerivAt_norm_sq_cos_add_sin`,
  `InnerProductSpace.hasDerivAt_norm_sq_comp_polarUnitVec_of_harmonicOnNhd`: exact derivative
  formula for `‖g θ‖ ^ 2` along trigonometric solutions in an inner product space.
- `InnerProductSpace.hasDerivAt_deriv_gradient_comp_polarUnitVec_of_homogeneous`: angular ODE for
  the harmonic gradient `∇ w` of a homogeneous scalar harmonic function.
- `InnerProductSpace.harmonicOnNhd_quadHarmonicScalar`,
  `InnerProductSpace.harmonicOnNhd_quadHarmonicVec`,
  `InnerProductSpace.not_harmonicAt_normSq`,
  `InnerProductSpace.not_hasDerivAt_deriv_normSq_polar`: positive `[Nontrivial]` and negative
  sharpness witnesses.

## References

* Thomas Hillen, Maria R. D'Orsogna, Jacob C. Mantooth, Alan E. Lindsay, *Mean First Passage
  Times for Transport Equations*, arXiv:2404.00400 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace InnerProductSpace

open Filter Laplacian Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### 1. Moving Polar Orthonormal Frame on the Euclidean Plane -/

section PolarFrame

/-- The unit radial vector `(cos θ, sin θ)` at angle `θ` in `EuclideanSpace ℝ (Fin 2)`. -/
def polarUnitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos θ, Real.sin θ]

theorem polarUnitVec_def (θ : ℝ) :
    polarUnitVec θ = !₂[Real.cos θ, Real.sin θ] :=
  rfl

@[simp]
theorem polarUnitVec_apply (θ : ℝ) (i : Fin 2) :
    polarUnitVec θ i = ![Real.cos θ, Real.sin θ] i :=
  rfl

/-- The unit tangent vector `(-sin θ, cos θ)` at angle `θ` in `EuclideanSpace ℝ (Fin 2)`. -/
def polarTanVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-Real.sin θ, Real.cos θ]

theorem polarTanVec_def (θ : ℝ) :
    polarTanVec θ = !₂[-Real.sin θ, Real.cos θ] :=
  rfl

@[simp]
theorem polarTanVec_apply (θ : ℝ) (i : Fin 2) :
    polarTanVec θ i = ![-Real.sin θ, Real.cos θ] i :=
  rfl

@[simp]
theorem norm_polarUnitVec (θ : ℝ) : ‖polarUnitVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, polarUnitVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one]

@[simp]
theorem norm_polarTanVec (θ : ℝ) : ‖polarTanVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, polarTanVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]

@[simp]
theorem inner_polarUnitVec_polarTanVec (θ : ℝ) :
    ⟪polarUnitVec θ, polarTanVec θ⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, polarUnitVec_apply, polarTanVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  ring

@[simp]
theorem inner_polarTanVec_polarUnitVec (θ : ℝ) :
    ⟪polarTanVec θ, polarUnitVec θ⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_polarUnitVec_polarTanVec]

private lemma polarUnitVec_eq_equiv_symm :
    polarUnitVec =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ fun θ ↦ ![Real.cos θ, Real.sin θ] :=
  rfl

private lemma polarTanVec_eq_equiv_symm :
    polarTanVec =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ fun θ ↦ ![-Real.sin θ, Real.cos θ] :=
  rfl

@[simp]
theorem hasDerivAt_polarUnitVec (θ : ℝ) :
    HasDerivAt polarUnitVec (polarTanVec θ) θ := by
  rw [polarUnitVec_eq_equiv_symm]
  have hpi : HasDerivAt (fun t ↦ ![Real.cos t, Real.sin t]) ![-Real.sin θ, Real.cos θ] θ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using Real.hasDerivAt_cos θ
    · simpa using Real.hasDerivAt_sin θ
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt θ hpi

@[simp]
theorem hasDerivAt_polarTanVec (θ : ℝ) :
    HasDerivAt polarTanVec (-polarUnitVec θ) θ := by
  rw [polarTanVec_eq_equiv_symm]
  have hpi : HasDerivAt (fun t ↦ ![-Real.sin t, Real.cos t]) ![-Real.cos θ, -Real.sin θ] θ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact (Real.hasDerivAt_sin θ).neg
    · exact Real.hasDerivAt_cos θ
  convert (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt θ hpi using 1
  ext i
  fin_cases i <;> simp

/-- Smoothness (`C^∞`) of the radial unit vector `θ ↦ polarUnitVec θ`. -/
theorem contDiff_polarUnitVec {n : WithTop ℕ∞} : ContDiff ℝ n polarUnitVec := by
  rw [polarUnitVec_eq_equiv_symm]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i ↦ ?_)
  fin_cases i
  · simpa using Real.contDiff_cos
  · simpa using Real.contDiff_sin

/-- Smoothness (`C^∞`) of the tangent unit vector `θ ↦ polarTanVec θ`. -/
theorem contDiff_polarTanVec {n : WithTop ℕ∞} : ContDiff ℝ n polarTanVec := by
  rw [polarTanVec_eq_equiv_symm]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i ↦ ?_)
  fin_cases i
  · simpa using Real.contDiff_sin.neg
  · simpa using Real.contDiff_cos

/-- Real-analyticity of the radial unit vector `θ ↦ polarUnitVec θ`. -/
theorem analyticAt_polarUnitVec (θ : ℝ) : AnalyticAt ℝ polarUnitVec θ :=
  (contDiff_polarUnitVec (n := ω)).contDiffAt.analyticAt

/-- The moving polar orthonormal basis `(polarUnitVec θ, polarTanVec θ)` of
`EuclideanSpace ℝ (Fin 2)`. -/
def polarOrthonormalBasis (θ : ℝ) : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  OrthonormalBasis.mk
    (v := ![polarUnitVec θ, polarTanVec θ])
    (by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;> simp)
    (by
      intro x _
      have hx : x = (Real.cos θ * x 0 + Real.sin θ * x 1) • polarUnitVec θ +
          (-Real.sin θ * x 0 + Real.cos θ * x 1) • polarTanVec θ := by
        ext i
        fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          polarUnitVec_apply, polarTanVec_apply]
        · calc
            x 0 = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * x 0 := by
              rw [Real.cos_sq_add_sin_sq, one_mul]
            _ = (Real.cos θ * x 0 + Real.sin θ * x 1) * Real.cos θ +
                (-Real.sin θ * x 0 + Real.cos θ * x 1) * (-Real.sin θ) := by ring
        · calc
            x 1 = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * x 1 := by
              rw [Real.cos_sq_add_sin_sq, one_mul]
            _ = (Real.cos θ * x 0 + Real.sin θ * x 1) * Real.sin θ +
                (-Real.sin θ * x 0 + Real.cos θ * x 1) * Real.cos θ := by ring
      rw [hx]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩)

@[simp]
theorem polarOrthonormalBasis_apply (θ : ℝ) (i : Fin 2) :
    polarOrthonormalBasis θ i = ![polarUnitVec θ, polarTanVec θ] i := by
  simp [polarOrthonormalBasis]

/-- Expresses the planar Laplacian at `x` in the polar orthonormal frame at angle `θ`. -/
theorem laplacian_eq_iteratedFDeriv_polarFrame {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : EuclideanSpace ℝ (Fin 2) → V) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ f x = iteratedFDeriv ℝ 2 f x ![polarUnitVec θ, polarUnitVec θ] +
      iteratedFDeriv ℝ 2 f x ![polarTanVec θ, polarTanVec θ] := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f (polarOrthonormalBasis θ)) x,
    Fin.sum_univ_two]
  simp

end PolarFrame

/-! ### 2. Second-Derivative Chain Rule and Radial Homogeneity -/

section RadialHomogeneity

private lemma hasDerivAt_deriv_comp_curve {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {w : E → V} {γ γ' : ℝ → E} {v'' : E} {t₀ : ℝ}
    (hw : ContDiffAt ℝ 2 w (γ t₀)) (hγ : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (γ' t) t)
    (hγ' : HasDerivAt γ' v'' t₀) :
    HasDerivAt (fun t ↦ deriv (w ∘ γ) t)
      (iteratedFDeriv ℝ 2 w (γ t₀) ![γ' t₀, γ' t₀] + fderiv ℝ w (γ t₀) v'') t₀ := by
  have hγ₀ : HasDerivAt γ (γ' t₀) t₀ := hγ.self_of_nhds
  have hwd : ∀ᶠ x in 𝓝 (γ t₀), DifferentiableAt ℝ w x :=
    (hw.eventually (by norm_num)).mono fun x hx ↦ hx.differentiableAt (by norm_num)
  have hev : (fun t ↦ deriv (w ∘ γ) t) =ᶠ[𝓝 t₀] fun t ↦ fderiv ℝ w (γ t) (γ' t) := by
    filter_upwards [hγ₀.continuousAt.eventually hwd, hγ] with t hwt hγt
    exact (hwt.hasFDerivAt.comp_hasDerivAt t hγt).deriv
  have hw_fderiv : DifferentiableAt ℝ (fderiv ℝ w) (γ t₀) :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₁ : HasDerivAt (fun t ↦ fderiv ℝ w (γ t))
      (fderiv ℝ (fderiv ℝ w) (γ t₀) (γ' t₀)) t₀ :=
    hw_fderiv.hasFDerivAt.comp_hasDerivAt t₀ hγ₀
  have h₂ : HasDerivAt (fun t ↦ fderiv ℝ w (γ t) (γ' t))
      (iteratedFDeriv ℝ 2 w (γ t₀) ![γ' t₀, γ' t₀] + fderiv ℝ w (γ t₀) v'') t₀ := by
    simpa [iteratedFDeriv_two_apply] using h₁.clm_apply hγ'
  exact h₂.congr_of_eventuallyEq hev

/-- First radial directional derivative of a locally `C^2` map that is locally homogeneous of
degree `α` along the ray through `polarUnitVec θ`. -/
theorem fderiv_polarUnitVec_of_homogeneous {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {w : EuclideanSpace ℝ (Fin 2) → V} {θ α : ℝ}
    (hw : ContDiffAt ℝ 2 w (polarUnitVec θ))
    (hhom : ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (1 - δ) (1 + δ),
      w (r • polarUnitVec θ) = r ^ α • w (polarUnitVec θ)) :
    fderiv ℝ w (polarUnitVec θ) (polarUnitVec θ) = α • w (polarUnitVec θ) := by
  obtain ⟨δ, hδ, hhom⟩ := hhom
  set δ' : ℝ := min δ (1 / 2)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  have hIoo : Ioo (1 - δ') (1 + δ') ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  have hev : (fun r : ℝ ↦ w (r • polarUnitVec θ)) =ᶠ[𝓝 1]
      fun r : ℝ ↦ r ^ α • w (polarUnitVec θ) := by
    filter_upwards [hIoo] with r hr
    exact hhom r ⟨by linarith [hr.1, min_le_left δ (1 / 2)],
      by linarith [hr.2, min_le_left δ (1 / 2)]⟩
  have hγ : HasDerivAt (fun r : ℝ ↦ r • polarUnitVec θ) (polarUnitVec θ) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const (polarUnitVec θ)
  have hL : HasDerivAt (fun r : ℝ ↦ w (r • polarUnitVec θ))
      (fderiv ℝ w (polarUnitVec θ) (polarUnitVec θ)) 1 := by
    have h : HasFDerivAt w (fderiv ℝ w (polarUnitVec θ)) ((1 : ℝ) • polarUnitVec θ) := by
      simpa using (hw.differentiableAt (by norm_num)).hasFDerivAt
    exact h.comp_hasDerivAt 1 hγ
  have hR : HasDerivAt (fun r : ℝ ↦ r ^ α • w (polarUnitVec θ))
      (α • w (polarUnitVec θ)) 1 := by
    have hrpow : HasDerivAt (fun r : ℝ ↦ r ^ α) (α * (1 : ℝ) ^ (α - 1)) 1 :=
      Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    simpa using hrpow.smul_const (w (polarUnitVec θ))
  exact (hL.congr_of_eventuallyEq hev.symm).unique hR

/-- Second radial directional derivative of a locally `C^2` map that is locally homogeneous of
degree `α` along the ray through `polarUnitVec θ`. -/
theorem iteratedFDeriv_two_polarUnitVec_of_homogeneous {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {w : EuclideanSpace ℝ (Fin 2) → V} {θ α : ℝ}
    (hw : ContDiffAt ℝ 2 w (polarUnitVec θ))
    (hhom : ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (1 - δ) (1 + δ),
      w (r • polarUnitVec θ) = r ^ α • w (polarUnitVec θ)) :
    iteratedFDeriv ℝ 2 w (polarUnitVec θ) ![polarUnitVec θ, polarUnitVec θ] =
      (α * (α - 1)) • w (polarUnitVec θ) := by
  obtain ⟨δ, hδ, hhom⟩ := hhom
  set δ' : ℝ := min δ (1 / 2)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  have hIoo : Ioo (1 - δ') (1 + δ') ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  have hev : (fun r : ℝ ↦ w (r • polarUnitVec θ)) =ᶠ[𝓝 1]
      fun r : ℝ ↦ r ^ α • w (polarUnitVec θ) := by
    filter_upwards [hIoo] with r hr
    exact hhom r ⟨by linarith [hr.1, min_le_left δ (1 / 2)],
      by linarith [hr.2, min_le_left δ (1 / 2)]⟩
  have hγ : ∀ᶠ r in 𝓝 (1 : ℝ),
      HasDerivAt (fun t : ℝ ↦ t • polarUnitVec θ) (polarUnitVec θ) r :=
    Eventually.of_forall fun r ↦ by simpa using (hasDerivAt_id r).smul_const (polarUnitVec θ)
  have hL : HasDerivAt (fun r : ℝ ↦ deriv (fun t ↦ w (t • polarUnitVec θ)) r)
      (iteratedFDeriv ℝ 2 w (polarUnitVec θ) ![polarUnitVec θ, polarUnitVec θ]) 1 := by
    have h := hasDerivAt_deriv_comp_curve (γ := fun t : ℝ ↦ t • polarUnitVec θ)
      (γ' := fun _ ↦ polarUnitVec θ) (v'' := 0) (by simpa using hw) hγ (hasDerivAt_const 1 _)
    simpa [Function.comp_def] using h
  have hderiv_rpow : (fun r : ℝ ↦ deriv (fun t ↦ t ^ α • w (polarUnitVec θ)) r) =ᶠ[𝓝 1]
      fun r : ℝ ↦ (α * r ^ (α - 1)) • w (polarUnitVec θ) := by
    filter_upwards [hIoo] with r hr
    have hr0 : r ≠ 0 := by linarith [hr.1, min_le_right δ (1 / 2)]
    exact ((Real.hasDerivAt_rpow_const (Or.inl hr0)).smul_const (w (polarUnitVec θ))).deriv
  have hR1 : HasDerivAt (fun r : ℝ ↦ (α * r ^ (α - 1)) • w (polarUnitVec θ))
      ((α * (α - 1)) • w (polarUnitVec θ)) 1 := by
    have hrpow : HasDerivAt (fun r : ℝ ↦ r ^ (α - 1)) ((α - 1) * (1 : ℝ) ^ ((α - 1) - 1)) 1 :=
      Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    simpa [mul_assoc] using (hrpow.const_mul α).smul_const (w (polarUnitVec θ))
  have hR : HasDerivAt (fun r : ℝ ↦ deriv (fun t ↦ w (t • polarUnitVec θ)) r)
      ((α * (α - 1)) • w (polarUnitVec θ)) 1 :=
    (hR1.congr_of_eventuallyEq hderiv_rpow).congr_of_eventuallyEq hev.deriv
  exact hL.unique hR

end RadialHomogeneity

/-! ### 3. Angular ODE Reduction for Planar Harmonic Maps -/

section AngularODE

/-- If `w` is harmonic on `U` and `polarUnitVec '' I ⊆ U`, then the angular trace
`θ ↦ w (polarUnitVec θ)` is `C^2` on `I`. -/
theorem contDiffOn_comp_polarUnitVec_of_harmonicOnNhd {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {U : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → V} (hw : HarmonicOnNhd w U) {I : Set ℝ}
    (hIU : ∀ θ ∈ I, polarUnitVec θ ∈ U) :
    ContDiffOn ℝ 2 (fun θ ↦ w (polarUnitVec θ)) I := fun θ hθ ↦
  ((hw (polarUnitVec θ) (hIU θ hθ)).1.comp θ
    ((contDiff_polarUnitVec (n := 2)).contDiffAt)).contDiffWithinAt

/-- If `w` takes values in a finite-dimensional normed space and is harmonic on `U` with
`polarUnitVec '' I ⊆ U`, then the angular trace `θ ↦ w (polarUnitVec θ)` is real-analytic on
`I`. -/
theorem analyticOnNhd_comp_polarUnitVec_of_harmonicOnNhd {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {U : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → V} (hw : HarmonicOnNhd w U) {I : Set ℝ}
    (hIU : ∀ θ ∈ I, polarUnitVec θ ∈ U) :
    AnalyticOnNhd ℝ (fun θ ↦ w (polarUnitVec θ)) I := fun θ hθ ↦
  (hw.analyticOnNhd (polarUnitVec θ) (hIU θ hθ)).comp (analyticAt_polarUnitVec θ)

/-- **Angular ODE reduction (pointwise)**: if `w` is harmonic at `polarUnitVec θ` and locally
radially homogeneous of degree `α` along the ray through `polarUnitVec θ`, then the angular trace
`g φ = w (polarUnitVec φ)` satisfies `g''(θ) = -α² g(θ)`. -/
theorem hasDerivAt_deriv_comp_polarUnitVec_of_harmonicAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {w : EuclideanSpace ℝ (Fin 2) → V} {θ α : ℝ}
    (hw : HarmonicAt w (polarUnitVec θ))
    (hhom : ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (1 - δ) (1 + δ),
      w (r • polarUnitVec θ) = r ^ α • w (polarUnitVec θ)) :
    HasDerivAt (fun φ ↦ deriv (fun t ↦ w (polarUnitVec t)) φ)
      (-(α ^ 2) • w (polarUnitVec θ)) θ := by
  have hcurve := hasDerivAt_deriv_comp_curve hw.1
    (Eventually.of_forall hasDerivAt_polarUnitVec) (hasDerivAt_polarTanVec θ)
  have hlap : Δ w (polarUnitVec θ) = 0 := hw.2.self_of_nhds
  rw [laplacian_eq_iteratedFDeriv_polarFrame w θ (polarUnitVec θ)] at hlap
  have htan : iteratedFDeriv ℝ 2 w (polarUnitVec θ) ![polarTanVec θ, polarTanVec θ] =
      -((α * (α - 1)) • w (polarUnitVec θ)) := by
    rw [← iteratedFDeriv_two_polarUnitVec_of_homogeneous hw.1 hhom]
    exact eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact hlap)
  have hrad : fderiv ℝ w (polarUnitVec θ) (-polarUnitVec θ) = -(α • w (polarUnitVec θ)) := by
    rw [map_neg, fderiv_polarUnitVec_of_homogeneous hw.1 hhom]
  have halg : iteratedFDeriv ℝ 2 w (polarUnitVec θ) ![polarTanVec θ, polarTanVec θ] +
      fderiv ℝ w (polarUnitVec θ) (-polarUnitVec θ) = -(α ^ 2) • w (polarUnitVec θ) := by
    rw [htan, hrad, ← neg_smul, ← neg_smul, ← add_smul]
    congr 1
    ring
  simpa only [halg, Function.comp_def] using hcurve

/-- **Angular ODE reduction (on an angular set)**: if `w` is harmonic on `U`, `polarUnitVec '' I ⊆
U`, and `w` is locally radially homogeneous of degree `α` along every ray `θ ∈ I`, then
`g(θ) = w (polarUnitVec θ)` satisfies `HasDerivAt (deriv g) (-(α ^ 2) • g θ) θ` on `I`. -/
theorem hasDerivAt_deriv_comp_polarUnitVec_of_harmonicOnNhd {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {U : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → V} (hw : HarmonicOnNhd w U) {I : Set ℝ}
    (hIU : ∀ θ ∈ I, polarUnitVec θ ∈ U) {α : ℝ}
    (hhom : ∀ θ ∈ I, ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (1 - δ) (1 + δ),
      w (r • polarUnitVec θ) = r ^ α • w (polarUnitVec θ)) :
    ∀ θ ∈ I, HasDerivAt (fun φ ↦ deriv (fun t ↦ w (polarUnitVec t)) φ)
      (-(α ^ 2) • w (polarUnitVec θ)) θ :=
  fun θ hθ ↦ hasDerivAt_deriv_comp_polarUnitVec_of_harmonicAt
    (hw (polarUnitVec θ) (hIU θ hθ)) (hhom θ hθ)

end AngularODE

/-! ### 4. General Solution of the Vector-Valued Harmonic Oscillator ODE -/

section HarmonicOscillator

private lemma is_const_on_convex_of_hasDerivAt_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {I : Set ℝ} (hI : Convex ℝ I) {F : ℝ → V}
    (hF : ∀ θ ∈ I, HasDerivAt F 0 θ) {θ₀ θ : ℝ} (hθ₀ : θ₀ ∈ I) (hθ : θ ∈ I) :
    F θ = F θ₀ := by
  have hle := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun t ht ↦ (hF t ht).hasDerivWithinAt) (fun _ _ ↦ by simp) hθ₀ hθ
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-- **Trigonometric general solution (`α ≠ 0`)**: on any convex set `I ⊆ ℝ`, every solution
`g : ℝ → V` of `g'' + α² g = 0` has the form `g(θ) = cos(α θ) • v₁ + sin(α θ) • v₂`. -/
theorem exists_eq_cos_add_sin_of_hasDerivAt_deriv_eq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {I : Set ℝ} (hI : Convex ℝ I) {g : ℝ → V} {α : ℝ} (hα : α ≠ 0)
    (hg₁ : ∀ θ ∈ I, DifferentiableAt ℝ g θ)
    (hg₂ : ∀ θ ∈ I, HasDerivAt (fun φ ↦ deriv g φ) (-(α ^ 2) • g θ) θ) :
    ∃ v₁ v₂ : V, ∀ θ ∈ I, g θ = Real.cos (α * θ) • v₁ + Real.sin (α * θ) • v₂ := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨θ₀, hθ₀⟩
  · exact ⟨0, 0, fun _ h ↦ False.elim h⟩
  let F : ℝ → V := fun θ ↦
    Real.cos (α * θ) • g θ - (α⁻¹ * Real.sin (α * θ)) • deriv g θ
  let G : ℝ → V := fun θ ↦
    Real.sin (α * θ) • g θ + (α⁻¹ * Real.cos (α * θ)) • deriv g θ
  have hcos : ∀ θ, HasDerivAt (fun t ↦ Real.cos (α * t)) (-α * Real.sin (α * θ)) θ :=
    fun θ ↦ ((Real.hasDerivAt_cos (α * θ)).comp θ ((hasDerivAt_id θ).const_mul α)).congr_deriv
      (by ring)
  have hsin : ∀ θ, HasDerivAt (fun t ↦ Real.sin (α * t)) (α * Real.cos (α * θ)) θ :=
    fun θ ↦ ((Real.hasDerivAt_sin (α * θ)).comp θ ((hasDerivAt_id θ).const_mul α)).congr_deriv
      (by ring)
  have hF : ∀ θ ∈ I, HasDerivAt F 0 θ := by
    intro θ hθ
    have hd₁ := (hcos θ).smul (hg₁ θ hθ).hasDerivAt
    have hd₂ := ((hsin θ).const_mul α⁻¹).smul (hg₂ θ hθ)
    have hzero : ((-α * Real.sin (α * θ)) • g θ + Real.cos (α * θ) • deriv g θ) -
        ((α⁻¹ * (α * Real.cos (α * θ))) • deriv g θ +
          (α⁻¹ * Real.sin (α * θ)) • (-(α ^ 2) • g θ)) = 0 := by
      have hc₁ : α⁻¹ * (α * Real.cos (α * θ)) = Real.cos (α * θ) := by field_simp [hα]
      have hc₂ : α⁻¹ * Real.sin (α * θ) * -(α ^ 2) = -(α * Real.sin (α * θ)) := by
        field_simp [hα]
      rw [hc₁, smul_smul, hc₂]
      module
    convert (hd₁.sub hd₂) using 1
    rw [← hzero]
    module
  have hG : ∀ θ ∈ I, HasDerivAt G 0 θ := by
    intro θ hθ
    have hd₁ := (hsin θ).smul (hg₁ θ hθ).hasDerivAt
    have hd₂ := ((hcos θ).const_mul α⁻¹).smul (hg₂ θ hθ)
    have hzero : ((α * Real.cos (α * θ)) • g θ + Real.sin (α * θ) • deriv g θ) +
        ((α⁻¹ * (-α * Real.sin (α * θ))) • deriv g θ +
          (α⁻¹ * Real.cos (α * θ)) • (-(α ^ 2) • g θ)) = 0 := by
      have hc₁ : α⁻¹ * (-α * Real.sin (α * θ)) = -Real.sin (α * θ) := by field_simp [hα]
      have hc₂ : α⁻¹ * Real.cos (α * θ) * -(α ^ 2) = -(α * Real.cos (α * θ)) := by
        field_simp [hα]
      rw [hc₁, smul_smul, hc₂]
      module
    convert (hd₁.add hd₂) using 1
    rw [← hzero]
    module
  refine ⟨F θ₀, G θ₀, fun θ hθ ↦ ?_⟩
  rw [← is_const_on_convex_of_hasDerivAt_zero hI hF hθ₀ hθ,
    ← is_const_on_convex_of_hasDerivAt_zero hI hG hθ₀ hθ]
  dsimp only [F, G]
  calc
    g θ = (Real.cos (α * θ) ^ 2 + Real.sin (α * θ) ^ 2) • g θ := by
      rw [Real.cos_sq_add_sin_sq, one_smul]
    _ = Real.cos (α * θ) • (Real.cos (α * θ) • g θ - (α⁻¹ * Real.sin (α * θ)) • deriv g θ) +
        Real.sin (α * θ) • (Real.sin (α * θ) • g θ + (α⁻¹ * Real.cos (α * θ)) • deriv g θ) := by
      module

/-- **Affine general solution (`α = 0`)**: on any convex set `I ⊆ ℝ`, every solution
`g : ℝ → V` of `g'' = 0` has the form `g(θ) = v₁ + θ • v₂`. -/
theorem exists_eq_add_smul_of_hasDerivAt_deriv_eq_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {I : Set ℝ} (hI : Convex ℝ I) {g : ℝ → V}
    (hg₁ : ∀ θ ∈ I, DifferentiableAt ℝ g θ)
    (hg₂ : ∀ θ ∈ I, HasDerivAt (fun φ ↦ deriv g φ) 0 θ) :
    ∃ v₁ v₂ : V, ∀ θ ∈ I, g θ = v₁ + θ • v₂ := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨θ₀, hθ₀⟩
  · exact ⟨0, 0, fun _ h ↦ False.elim h⟩
  let v₂ : V := deriv g θ₀
  have hderiv : ∀ θ ∈ I, deriv g θ = v₂ :=
    fun θ hθ ↦ is_const_on_convex_of_hasDerivAt_zero hI hg₂ hθ₀ hθ
  let H : ℝ → V := fun θ ↦ g θ - θ • v₂
  have hH : ∀ θ ∈ I, HasDerivAt H 0 θ := fun θ hθ ↦ by
    have hd := (hg₁ θ hθ).hasDerivAt.sub ((hasDerivAt_id θ).smul_const v₂)
    exact hd.congr_deriv (by simp [hderiv θ hθ])
  refine ⟨H θ₀, v₂, fun θ hθ ↦ ?_⟩
  have hconst := is_const_on_convex_of_hasDerivAt_zero hI hH hθ₀ hθ
  change g θ - θ • v₂ = H θ₀ at hconst
  rw [← hconst]
  abel

end HarmonicOscillator

/-! ### 5. Polar Separation Theorems for Homogeneous Planar Harmonic Maps -/

section PolarSeparation

/-- **Polar separation theorem (`α ≠ 0`)**: if `w` is harmonic on `U`, maps `polarUnitVec '' I`
into `U` for a convex angular set `I ⊆ ℝ`, and is locally radially homogeneous of degree `α ≠ 0`
along each ray `θ ∈ I`, then there exist `v₁ v₂ : V` such that
`w (polarUnitVec θ) = cos(α θ) • v₁ + sin(α θ) • v₂` for all `θ ∈ I`. -/
theorem exists_eq_cos_add_sin_of_harmonicOnNhd_of_homogeneous {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {U : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → V} (hw : HarmonicOnNhd w U) {I : Set ℝ}
    (hI : Convex ℝ I) (hIU : ∀ θ ∈ I, polarUnitVec θ ∈ U) {α : ℝ} (hα : α ≠ 0)
    (hhom : ∀ θ ∈ I, ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (1 - δ) (1 + δ),
      w (r • polarUnitVec θ) = r ^ α • w (polarUnitVec θ)) :
    ∃ v₁ v₂ : V, ∀ θ ∈ I,
      w (polarUnitVec θ) = Real.cos (α * θ) • v₁ + Real.sin (α * θ) • v₂ := by
  have hg₁ : ∀ θ ∈ I, DifferentiableAt ℝ (fun t ↦ w (polarUnitVec t)) θ := fun θ hθ ↦
    ((hw (polarUnitVec θ) (hIU θ hθ)).1.differentiableAt (by norm_num)).comp θ
      (hasDerivAt_polarUnitVec θ).differentiableAt
  have hg₂ := hasDerivAt_deriv_comp_polarUnitVec_of_harmonicOnNhd hw hIU hhom
  exact exists_eq_cos_add_sin_of_hasDerivAt_deriv_eq hI hα hg₁ hg₂

/-- **Polar separation theorem (`α = 0`)**: if `w` is harmonic on `U`, maps `polarUnitVec '' I`
into `U` for a convex angular set `I ⊆ ℝ`, and is locally radially homogeneous of degree `0` along
each ray `θ ∈ I`, then there exist `v₁ v₂ : V` such that
`w (polarUnitVec θ) = v₁ + θ • v₂` for all `θ ∈ I`. -/
theorem exists_eq_add_smul_of_harmonicOnNhd_of_homogeneous_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {U : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → V} (hw : HarmonicOnNhd w U) {I : Set ℝ}
    (hI : Convex ℝ I) (hIU : ∀ θ ∈ I, polarUnitVec θ ∈ U)
    (hhom : ∀ θ ∈ I, ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (1 - δ) (1 + δ),
      w (r • polarUnitVec θ) = w (polarUnitVec θ)) :
    ∃ v₁ v₂ : V, ∀ θ ∈ I, w (polarUnitVec θ) = v₁ + θ • v₂ := by
  have hg₁ : ∀ θ ∈ I, DifferentiableAt ℝ (fun t ↦ w (polarUnitVec t)) θ := fun θ hθ ↦
    ((hw (polarUnitVec θ) (hIU θ hθ)).1.differentiableAt (by norm_num)).comp θ
      (hasDerivAt_polarUnitVec θ).differentiableAt
  have hhom' : ∀ θ ∈ I, ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (1 - δ) (1 + δ),
      w (r • polarUnitVec θ) = r ^ (0 : ℝ) • w (polarUnitVec θ) := by
    intro θ hθ
    obtain ⟨δ, hδ, hr⟩ := hhom θ hθ
    refine ⟨δ, hδ, fun r hr' ↦ ?_⟩
    simpa [Real.rpow_zero] using hr r hr'
  have hg₂ := hasDerivAt_deriv_comp_polarUnitVec_of_harmonicOnNhd hw hIU hhom'
  exact exists_eq_add_smul_of_hasDerivAt_deriv_eq_zero hI hg₁ fun θ hθ ↦ by
    simpa using hg₂ θ hθ

end PolarSeparation

/-! ### 6. Squared-Norm Oscillation Identity and Gradient Harmonicity -/

section NormSqAndGradient

/-- **Squared-norm angular derivative identity**: for `g θ = cos(α θ) • v₁ + sin(α θ) • v₂` in
a real inner product space `V`,
`d/dθ ‖g θ‖² = α (‖v₂‖² - ‖v₁‖²) sin(2 α θ) + 2 α ⟪v₁, v₂⟫ cos(2 α θ)`. -/
theorem hasDerivAt_norm_sq_cos_add_sin {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v₁ v₂ : V) (α θ : ℝ) :
    HasDerivAt (fun t ↦ ‖Real.cos (α * t) • v₁ + Real.sin (α * t) • v₂‖ ^ 2)
      (α * (‖v₂‖ ^ 2 - ‖v₁‖ ^ 2) * Real.sin (2 * α * θ) +
        2 * α * ⟪v₁, v₂⟫_ℝ * Real.cos (2 * α * θ)) θ := by
  have hcos : HasDerivAt (fun t ↦ Real.cos (α * t)) (-α * Real.sin (α * θ)) θ :=
    ((Real.hasDerivAt_cos (α * θ)).comp θ ((hasDerivAt_id θ).const_mul α)).congr_deriv (by ring)
  have hsin : HasDerivAt (fun t ↦ Real.sin (α * t)) (α * Real.cos (α * θ)) θ :=
    ((Real.hasDerivAt_sin (α * θ)).comp θ ((hasDerivAt_id θ).const_mul α)).congr_deriv (by ring)
  have hg : HasDerivAt (fun t ↦ Real.cos (α * t) • v₁ + Real.sin (α * t) • v₂)
      ((-α * Real.sin (α * θ)) • v₁ + (α * Real.cos (α * θ)) • v₂) θ :=
    (hcos.smul_const v₁).add (hsin.smul_const v₂)
  have hnorm := hg.norm_sq
  have hval : 2 * ⟪Real.cos (α * θ) • v₁ + Real.sin (α * θ) • v₂,
      (-α * Real.sin (α * θ)) • v₁ + (α * Real.cos (α * θ)) • v₂⟫_ℝ =
      α * (‖v₂‖ ^ 2 - ‖v₁‖ ^ 2) * Real.sin (2 * α * θ) +
        2 * α * ⟪v₁, v₂⟫_ℝ * Real.cos (2 * α * θ) := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, real_inner_self_eq_norm_sq, real_inner_comm v₂ v₁]
    rw [show 2 * α * θ = 2 * (α * θ) by ring, Real.sin_two_mul, Real.cos_two_mul,
      ← Real.cos_sq_add_sin_sq (α * θ)]
    ring
  simpa only [hval] using hnorm

/-- Angular derivative of `θ ↦ ‖w (polarUnitVec θ)‖²` for a homogeneous planar harmonic map
into a real inner product space `V`. -/
theorem hasDerivAt_norm_sq_comp_polarUnitVec_of_harmonicOnNhd {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {U : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → V} (hw : HarmonicOnNhd w U) {I : Set ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) (hIU : ∀ θ ∈ I, polarUnitVec θ ∈ U) {α : ℝ}
    (hα : α ≠ 0)
    (hhom : ∀ θ ∈ I, ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (1 - δ) (1 + δ),
      w (r • polarUnitVec θ) = r ^ α • w (polarUnitVec θ)) :
    ∃ v₁ v₂ : V, ∀ θ ∈ I,
      HasDerivAt (fun t ↦ ‖w (polarUnitVec t)‖ ^ 2)
        (α * (‖v₂‖ ^ 2 - ‖v₁‖ ^ 2) * Real.sin (2 * α * θ) +
          2 * α * ⟪v₁, v₂⟫_ℝ * Real.cos (2 * α * θ)) θ := by
  obtain ⟨v₁, v₂, hv⟩ := exists_eq_cos_add_sin_of_harmonicOnNhd_of_homogeneous hw hIc hIU hα hhom
  refine ⟨v₁, v₂, fun θ hθ ↦ ?_⟩
  have hev : (fun t ↦ ‖w (polarUnitVec t)‖ ^ 2) =ᶠ[𝓝 θ]
      fun t ↦ ‖Real.cos (α * t) • v₁ + Real.sin (α * t) • v₂‖ ^ 2 := by
    filter_upwards [hI.mem_nhds hθ] with t ht
    rw [hv t ht]
  exact (hasDerivAt_norm_sq_cos_add_sin v₁ v₂ α θ).congr_of_eventuallyEq hev

/-- If `w : EuclideanSpace ℝ (Fin 2) → ℝ` is harmonic on `U` and radially homogeneous of degree
`α` near `polarUnitVec θ`, then its gradient `∇ w` is harmonic at `polarUnitVec θ` and satisfies
the angular ODE `(∇ w ∘ polarUnitVec)''(θ) = -(α - 1)² (∇ w ∘ polarUnitVec)(θ)`. -/
theorem hasDerivAt_deriv_gradient_comp_polarUnitVec_of_homogeneous
    {U : Set (EuclideanSpace ℝ (Fin 2))} {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : HarmonicOnNhd w U) {θ α : ℝ} (hθ : polarUnitVec θ ∈ U)
    (hhom : ∀ r ∈ Ioo (1 / 2 : ℝ) (3 / 2),
      (fun y ↦ w (r • y)) =ᶠ[𝓝 (polarUnitVec θ)] fun y ↦ r ^ α * w y) :
    HasDerivAt (fun φ ↦ deriv (fun t ↦ (∇ w) (polarUnitVec t)) φ)
      (-((α - 1) ^ 2) • (∇ w) (polarUnitVec θ)) θ := by
  have hgrad_harm : HarmonicAt (∇ w) (polarUnitVec θ) :=
    (hw (polarUnitVec θ) hθ).gradient
  refine hasDerivAt_deriv_comp_polarUnitVec_of_harmonicAt hgrad_harm ⟨(1 / 2 : ℝ), by norm_num, ?_⟩
  intro r hr
  have hrpos : (0 : ℝ) < r := by linarith [hr.1]
  have hr_mem : r ∈ Ioo (1 / 2 : ℝ) (3 / 2) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hrad := hhom r hr_mem
  have hcont : ContDiffAt ℝ 2 w (r • polarUnitVec θ) := by
    have hrhs : ContDiffAt ℝ 2 (fun y ↦ r ^ α * w y) (polarUnitVec θ) :=
      contDiffAt_const.mul (hw (polarUnitVec θ) hθ).1
    have hcomp : ContDiffAt ℝ 2 (fun y ↦ w (r • y)) (polarUnitVec θ) :=
      hrhs.congr_of_eventuallyEq hrad
    have hinv : (fun x : EuclideanSpace ℝ (Fin 2) ↦ w x) =ᶠ[𝓝 (r • polarUnitVec θ)]
        fun x ↦ w (r • (r⁻¹ • x)) := Eventually.of_forall fun x ↦ by
      simp [smul_smul, hrpos.ne']
    have hinvs : ContDiffAt ℝ 2 (fun x ↦ w (r • (r⁻¹ • x))) (r • polarUnitVec θ) := by
      have h1 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ w (r • y))
          (r⁻¹ • (r • polarUnitVec θ)) := by
        simpa [smul_smul, hrpos.ne'] using hcomp
      exact h1.comp (r • polarUnitVec θ) (contDiffAt_id.const_smul r⁻¹)
    exact hinvs.congr_of_eventuallyEq hinv
  have hfd1 : DifferentiableAt ℝ w (r • polarUnitVec θ) := hcont.differentiableAt (by norm_num)
  have hfd0 : DifferentiableAt ℝ w (polarUnitVec θ) :=
    (hw (polarUnitVec θ) hθ).1.differentiableAt (by norm_num)
  have hL : HasFDerivAt (fun y ↦ w (r • y))
      (r • fderiv ℝ w (r • polarUnitVec θ)) (polarUnitVec θ) := by
    have hc := hfd1.hasFDerivAt.comp (polarUnitVec θ)
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt
    refine hc.congr_fderiv ?_
    ext v
    simp
  have hR : HasFDerivAt (fun y ↦ r ^ α * w y)
      (r ^ α • fderiv ℝ w (polarUnitVec θ)) (polarUnitVec θ) := by
    simpa using hfd0.hasFDerivAt.const_mul (r ^ α)
  have hfd_eq : r • fderiv ℝ w (r • polarUnitVec θ) = r ^ α • fderiv ℝ w (polarUnitVec θ) :=
    (hL.congr_of_eventuallyEq hrad.symm).unique hR
  have hgrad_eq : r • (∇ w) (r • polarUnitVec θ) = r ^ α • (∇ w) (polarUnitVec θ) := by
    apply ext_inner_right ℝ
    intro v
    simp only [inner_smul_left, conj_trivial, inner_gradient_left]
    have hv := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L v) hfd_eq
    simpa using hv
  have hpow : r⁻¹ * r ^ α = r ^ (α - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hrpos, neg_add_eq_sub]
  calc
    (∇ w) (r • polarUnitVec θ)
      = r⁻¹ • (r • (∇ w) (r • polarUnitVec θ)) := by
        rw [smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
    _ = r⁻¹ • (r ^ α • (∇ w) (polarUnitVec θ)) := by rw [hgrad_eq]
    _ = r ^ (α - 1) • (∇ w) (polarUnitVec θ) := by rw [smul_smul, hpow]

end NormSqAndGradient

/-! ### 7. Concrete Nontrivial and Negative Sharpness Witnesses -/

section Witnesses

private lemma iteratedFDeriv_two_proj_sq (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (x v : EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 2 (fun y ↦ L y ^ 2) x ![v, v] = 2 * L v ^ 2 := by
  have hfd1 : fderiv ℝ (fun z ↦ L z ^ 2) = fun y ↦ (2 * L y) • L := by
    ext y w
    have hd : HasFDerivAt (fun z ↦ L z ^ 2) ((2 * L y) • L) y := by
      simpa [pow_one] using (L.hasFDerivAt.pow 2)
    simp [hd.fderiv]
  have hd2 : HasFDerivAt (fun y ↦ (2 * L y) • L) (((2 : ℝ) • L).smulRight L) x := by
    convert ((L.hasFDerivAt.const_mul 2).smul_const L) using 1
  rw [iteratedFDeriv_two_apply, hfd1, hd2.fderiv]
  simp [sq, mul_assoc]

private lemma harmonicOnNhd_coord_sq_sub :
    HarmonicOnNhd (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 - x 1 ^ 2) Set.univ := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hcont : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 - x 1 ^ 2) :=
    (p₀.contDiff.pow 2).sub (p₁.contDiff.pow 2)
  have hlap : ∀ x : EuclideanSpace ℝ (Fin 2),
      Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 - y 1 ^ 2) x = 0 := by
    intro x
    rw [laplacian_eq_iteratedFDeriv_polarFrame _ 0 x]
    have hc₀ : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ p₀ y ^ 2) x :=
      (p₀.contDiff.pow 2).contDiffAt
    have hc₁ : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ p₁ y ^ 2) x :=
      (p₁.contDiff.pow 2).contDiffAt
    have hsub : ∀ v, iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 - y 1 ^ 2)
        x ![v, v] = iteratedFDeriv ℝ 2 (fun y ↦ p₀ y ^ 2) x ![v, v] -
          iteratedFDeriv ℝ 2 (fun y ↦ p₁ y ^ 2) x ![v, v] := fun v ↦ by
      change iteratedFDeriv ℝ 2 ((fun y ↦ p₀ y ^ 2) - fun y ↦ p₁ y ^ 2) x ![v, v] = _
      rw [iteratedFDeriv_sub_apply hc₀ hc₁]
      rfl
    rw [hsub, hsub, iteratedFDeriv_two_proj_sq p₀, iteratedFDeriv_two_proj_sq p₁,
      iteratedFDeriv_two_proj_sq p₀, iteratedFDeriv_two_proj_sq p₁]
    simp [p₀, p₁]
  intro x _
  exact ⟨hcont.contDiffAt, Eventually.of_forall hlap⟩

/-- **Positive scalar `[Nontrivial]` witness**: the harmonic quadratic polynomial
`(x, y) ↦ x ^ 2 - y ^ 2` on `EuclideanSpace ℝ (Fin 2)` is harmonic everywhere, homogeneous of
degree `2`, and has angular trace `cos (2 * θ) • 1 + sin (2 * θ) • 0` (nontrivial at `θ = 0`). -/
theorem harmonicOnNhd_quadHarmonicScalar :
    HarmonicOnNhd (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 - x 1 ^ 2) Set.univ ∧
      (∀ θ : ℝ, ∀ r > (0 : ℝ),
        (r • polarUnitVec θ) 0 ^ 2 - (r • polarUnitVec θ) 1 ^ 2 =
          r ^ (2 : ℝ) • ((polarUnitVec θ) 0 ^ 2 - (polarUnitVec θ) 1 ^ 2)) ∧
      (∀ θ : ℝ, (polarUnitVec θ) 0 ^ 2 - (polarUnitVec θ) 1 ^ 2 =
        Real.cos (2 * θ) • (1 : ℝ) + Real.sin (2 * θ) • (0 : ℝ)) ∧
      ((polarUnitVec 0) 0 ^ 2 - (polarUnitVec 0) 1 ^ 2 ≠ 0) := by
  refine ⟨harmonicOnNhd_coord_sq_sub, ?_, ?_, ?_⟩
  · intro θ r _
    simp only [PiLp.smul_apply, smul_eq_mul, Real.rpow_two]
    ring
  · intro θ
    simp only [polarUnitVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      mul_one, mul_zero, add_zero, Real.cos_two_mul]
    rw [← Real.cos_sq_add_sin_sq θ]
    ring
  · simp

/-- **Positive vector-valued `[Nontrivial]` witness**: the conformal quadratic map
`(x, y) ↦ (x ^ 2 - y ^ 2, 2 * x * y)` into `EuclideanSpace ℝ (Fin 2)` is harmonic everywhere,
homogeneous of degree `2`, and has angular trace `cos (2 * θ) • e₀ + sin (2 * θ) • e₁` of
constant unit norm. -/
theorem harmonicOnNhd_quadHarmonicVec :
    HarmonicOnNhd (fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[x 0 ^ 2 - x 1 ^ 2, 2 * x 0 * x 1])
      Set.univ ∧
      (∀ θ : ℝ, !₂[(polarUnitVec θ) 0 ^ 2 - (polarUnitVec θ) 1 ^ 2,
          2 * (polarUnitVec θ) 0 * (polarUnitVec θ) 1] =
        Real.cos (2 * θ) • !₂[(1 : ℝ), 0] + Real.sin (2 * θ) • !₂[(0 : ℝ), 1]) ∧
      (∀ θ : ℝ, ‖!₂[(polarUnitVec θ) 0 ^ 2 - (polarUnitVec θ) 1 ^ 2,
          2 * (polarUnitVec θ) 0 * (polarUnitVec θ) 1]‖ ^ 2 = 1) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h2 : HarmonicOnNhd (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 0 * x 1) Set.univ := by
    have hcont : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 0 * x 1) :=
      (contDiff_const.mul p₀.contDiff).mul p₁.contDiff
    have hlap : ∀ x : EuclideanSpace ℝ (Fin 2),
        Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 0 * y 1) x = 0 := by
      intro x
      rw [laplacian_eq_iteratedFDeriv_polarFrame _ 0 x]
      have hfd1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * z 0 * z 1) =
          fun y ↦ (2 * y 1) • p₀ + (2 * y 0) • p₁ := by
        ext y w
        have hd0 : HasFDerivAt (fun z ↦ (2 : ℝ) * p₀ z) ((2 : ℝ) • p₀) y :=
          p₀.hasFDerivAt.const_mul (2 : ℝ)
        have hd : HasFDerivAt (fun z ↦ ((2 : ℝ) * p₀ z) * p₁ z)
            ((2 * p₀ y) • p₁ + p₁ y • ((2 : ℝ) • p₀)) y := hd0.mul p₁.hasFDerivAt
        have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * z 0 * z 1) =
            fun z ↦ ((2 : ℝ) * p₀ z) * p₁ z := rfl
        rw [heq, hd.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul, p₀, p₁, EuclideanSpace.coe_proj]
        ring
      have hd2 : HasFDerivAt (fun y ↦ (2 * y 1) • p₀ + (2 * y 0) • p₁)
          (((2 : ℝ) • p₁).smulRight p₀ + ((2 : ℝ) • p₀).smulRight p₁) x := by
        convert ((p₁.hasFDerivAt.const_mul (2 : ℝ)).smul_const p₀).add
          ((p₀.hasFDerivAt.const_mul (2 : ℝ)).smul_const p₁) using 1
        ext u w
        simp [add_apply, smul_apply, p₀, p₁]
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hfd1, hd2.fderiv]
      simp [p₀, p₁]
    exact fun x _ ↦ ⟨hcont.contDiffAt, Eventually.of_forall hlap⟩
  have hvec : HarmonicOnNhd
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[x 0 ^ 2 - x 1 ^ 2, 2 * x 0 * x 1]) Set.univ := by
    let j₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun a ↦ !₂[a, 0]
          map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
          map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
    let j₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun b ↦ !₂[0, b]
          map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
          map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
    have hsum : (fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[x 0 ^ 2 - x 1 ^ 2, 2 * x 0 * x 1]) =
        (fun x ↦ j₀ (x 0 ^ 2 - x 1 ^ 2)) + (fun x ↦ j₁ (2 * x 0 * x 1)) := by
      ext x i
      fin_cases i <;> simp [j₀, j₁]
    rw [hsum]
    exact (harmonicOnNhd_coord_sq_sub.comp_CLM j₀).add (h2.comp_CLM j₁)
  refine ⟨hvec, ?_, ?_⟩
  · intro θ
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, polarUnitVec_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
      rw [Real.cos_two_mul, ← Real.cos_sq_add_sin_sq θ]
      ring
    · simp only [Fin.mk_one, Fin.isValue, polarUnitVec_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_add]
      rw [Real.sin_two_mul]
      ring
  · intro θ
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, polarUnitVec_apply]
    calc
      (Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 + (2 * Real.cos θ * Real.sin θ) ^ 2
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, one_pow]

/-- **Negative sharpness witness**: the subharmonic function `(x, y) ↦ x ^ 2 + y ^ 2` is
homogeneous of degree `2`, yet is nowhere harmonic (`Δ = 4 ≠ 0`) and its angular trace fails the
angular ODE `g'' + 4 g = 0` at every angle `θ`. -/
theorem not_harmonicAt_normSq (x : EuclideanSpace ℝ (Fin 2)) :
    ¬ HarmonicAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 2) x := by
  intro hw
  have hlap : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 2) x = 0 := hw.2.self_of_nhds
  have hval : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 2) x = 4 := by
    have hnorm : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 2) = fun y ↦ ‖y‖ ^ 2 := by
      ext y
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [hnorm, TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
    norm_num
  linarith

/-- **Negative angular-ODE witness**: for the non-harmonic degree-`2` homogeneous function
`(x, y) ↦ x ^ 2 + y ^ 2`, its angular trace `g(θ) = 1` satisfies `g''(θ) = 0 ≠ -4 g(θ)`. -/
theorem not_hasDerivAt_deriv_normSq_polar (θ : ℝ) :
    ¬ HasDerivAt (fun φ ↦ deriv (fun t ↦ (polarUnitVec t) 0 ^ 2 + (polarUnitVec t) 1 ^ 2) φ)
      (-(2 ^ 2 : ℝ) • ((polarUnitVec θ) 0 ^ 2 + (polarUnitVec θ) 1 ^ 2)) θ := by
  intro h
  have hg : (fun t ↦ (polarUnitVec t) 0 ^ 2 + (polarUnitVec t) 1 ^ 2) = fun _ ↦ (1 : ℝ) := by
    ext t
    simp [polarUnitVec_apply, Real.cos_sq_add_sin_sq]
  rw [hg] at h
  simp only [deriv_const', smul_eq_mul, polarUnitVec_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.cos_sq_add_sin_sq, mul_one] at h
  have hzero : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 θ := hasDerivAt_const θ 0
  linarith [h.unique hzero]

end Witnesses

end InnerProductSpace
