module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.ChartSobolevMap
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.LipschitzMaxwellRegularity.HalfSpaceRegularity
public import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Global $C^{1,1}$ Dirichlet Poisson $H^2$ Shift and Pulled-Back Elliptic Coefficients

This module proves:

1. **Pulled-back constant-coefficient ellipticity and Lipschitz regularity**:
   * `MeasureTheory.uniformlyEllipticOn_const_smul_one`
   * `MeasureTheory.uniformlyEllipticOn_pullbackPrincipal_chartUnflatten_const`
   * `MeasureTheory.lipschitzWith_matrixBilinearForm_pullbackPrincipal_chartUnflatten_const`
   These are reused both for outer $C^{1,1}$ boundary charts and for curved $C^2$ interface charts.
2. **Global $C^{1,1}$ Dirichlet Poisson $H^2$ shift**:
   * `MeasureTheory.exists_c11_dirichlet_poisson_wkp_two_shift`: on any bounded open set
     $\Omega \subset \mathbb{R}^3$ satisfying `HasCkHolderBoundary 1 1 r₀ M Ω` and any scalar
     conductivity $\kappa > 0$, there exists $C \ge 0$ such that every weak Dirichlet solution
     $u \in H^1_0(\Omega)$ of $-\mathrm{div}(\kappa \nabla u) = f$ with $f \in L^2(\Omega)$
     belongs to $W^{2,2}(\Omega)$ with $\|u\|_{W^{2,2}(\Omega)} \le C (\|f\|_{L^2(\Omega)} +
     \|u\|_{H^1(\Omega)})$.

## Main declarations

* `MeasureTheory.uniformlyEllipticOn_const_smul_one`
* `MeasureTheory.uniformlyEllipticOn_pullbackPrincipal_chartUnflatten_const`
* `MeasureTheory.lipschitzWith_matrixBilinearForm_pullbackPrincipal_chartUnflatten_const`
* `MeasureTheory.exists_c11_dirichlet_poisson_wkp_two_shift`
-/

public section

noncomputable section

open Bornology Filter Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace MeasureTheory

section PullbackCoefficients

/-- Constant positive scalar multiple `κ • 1` of the identity matrix is uniformly elliptic on any
set `s ⊆ ℝ³` with ellipticity constants `(κ, κ)`. -/
theorem uniformlyEllipticOn_const_smul_one {κ : ℝ} (hκ : 0 < κ) (s : Set Euclid3) :
    TauCeti.PDE.UniformlyEllipticOn s
      (fun _ : Euclid3 ↦ κ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) κ κ := by
  refine TauCeti.PDE.uniformlyEllipticOn_iff.2
    ⟨hκ, le_rfl, fun _ _ ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · rw [TauCeti.PDE.toQuadraticForm'_smul_one]
  · rw [← TauCeti.PDE.matrixBilinearForm_apply, TauCeti.PDE.matrixBilinearForm_smul_one_apply,
      abs_mul, abs_of_pos hκ]
    have hdot : (η : Fin 3 → ℝ) ⬝ᵥ (ξ : Fin 3 → ℝ) = ⟪η, ξ⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp [dotProduct]
    rw [hdot, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm η ξ) hκ.le

private lemma fderiv_chartFlatten_comp_chartUnflatten (C : BoundaryGraphChart 3)
    (hdiff : Differentiable ℝ C.profile) (y : Euclid3) :
    (fderiv ℝ (chartFlatten C) (chartUnflatten C y)).comp (fderiv ℝ (chartUnflatten C) y) =
      ContinuousLinearMap.id ℝ Euclid3 := by
  have h1 : DifferentiableAt ℝ (chartFlatten C) (chartUnflatten C y) :=
    (hasFDerivAt_chartFlatten C hdiff _).differentiableAt
  have h2 : DifferentiableAt ℝ (chartUnflatten C) y :=
    (hasFDerivAt_chartUnflatten C hdiff y).differentiableAt
  have hcomp : HasFDerivAt (chartFlatten C ∘ chartUnflatten C)
      ((fderiv ℝ (chartFlatten C) (chartUnflatten C y)).comp
        (fderiv ℝ (chartUnflatten C) y)) y :=
    h1.hasFDerivAt.comp y h2.hasFDerivAt
  have hid : chartFlatten C ∘ chartUnflatten C = id := funext (chartFlatten_chartUnflatten C)
  rw [hid] at hcomp
  exact hcomp.unique (hasFDerivAt_id y)

/-- Uniform ellipticity of `TauCeti.PDE.pullbackPrincipal (chartUnflatten C) (fun _ ↦ κ • 1)`
across all of `ℝ³` for any $C^1$ boundary graph chart `C` with uniformly bounded gradient. -/
theorem uniformlyEllipticOn_pullbackPrincipal_chartUnflatten_const {M κ : ℝ}
    (hκ : 0 < κ) (C : BoundaryGraphChart 3) (hcd : ContDiff ℝ 1 C.profile)
    (hgrad : ∀ a : NsEuc2, ‖fderiv ℝ C.profile a‖ ≤ M) :
    TauCeti.PDE.UniformlyEllipticOn univ
      (TauCeti.PDE.pullbackPrincipal (chartUnflatten C)
        (fun _ : Euclid3 ↦ κ • (1 : Matrix (Fin 3) (Fin 3) ℝ)))
      (κ / (1 + M) ^ 2) ((1 + M) ^ 5 * κ) := by
  have hdiff : Differentiable ℝ C.profile := hcd.differentiable one_ne_zero
  have hL : ∀ y ∈ (univ : Set Euclid3), ‖fderiv ℝ (chartUnflatten C) y‖ ≤ 1 + M :=
    fun y _ ↦ norm_fderiv_chartUnflatten_le C hdiff hgrad y
  have hL' : ∀ y ∈ (univ : Set Euclid3), ∀ v : Euclid3,
      ‖v‖ ≤ (1 + M) * ‖fderiv ℝ (chartUnflatten C) y v‖ := fun y _ v ↦ by
    have hinv : fderiv ℝ (chartFlatten C) (chartUnflatten C y)
        (fderiv ℝ (chartUnflatten C) y v) = v := by
      have h := congrArg (fun L : Euclid3 →L[ℝ] Euclid3 ↦ L v)
        (fderiv_chartFlatten_comp_chartUnflatten C hdiff y)
      simpa using h
    calc ‖v‖ = ‖fderiv ℝ (chartFlatten C) (chartUnflatten C y)
            (fderiv ℝ (chartUnflatten C) y v)‖ := by rw [hinv]
      _ ≤ ‖fderiv ℝ (chartFlatten C) (chartUnflatten C y)‖ *
            ‖fderiv ℝ (chartUnflatten C) y v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1 + M) * ‖fderiv ℝ (chartUnflatten C) y v‖ :=
            mul_le_mul_of_nonneg_right (norm_fderiv_chartFlatten_le C hdiff hgrad _)
              (norm_nonneg _)
  have hdet : ∀ y ∈ (univ : Set Euclid3),
      (1 : ℝ) ≤ |(fderiv ℝ (chartUnflatten C) y).det| :=
    fun y _ ↦ (abs_det_fderiv_chartUnflatten C hdiff y).ge
  have h := (uniformlyEllipticOn_const_smul_one hκ univ).pullbackPrincipal (mapsTo_univ _ _)
    ⟨0, mem_univ 0⟩ hL hL' one_pos hdet
  simpa only [one_mul, Fintype.card_fin, show (1 + M) ^ 3 * (1 + M) ^ 2 * κ =
    (1 + M) ^ 5 * κ by ring] using h

/-- Global Lipschitz bound for the matrix bilinear form of
`TauCeti.PDE.pullbackPrincipal (chartUnflatten C) (fun _ ↦ κ • 1)` on a $C^{1,1}$ boundary
graph chart `C`. -/
theorem lipschitzWith_matrixBilinearForm_pullbackPrincipal_chartUnflatten_const {M κ : ℝ}
    (hM : 0 ≤ M) (hκ : 0 < κ) (C : BoundaryGraphChart 3) (hcd : ContDiff ℝ 1 C.profile)
    (hgrad : ∀ a : NsEuc2, ‖fderiv ℝ C.profile a‖ ≤ M)
    (hlip : LipschitzWith ⟨M, hM⟩ (fderiv ℝ C.profile)) :
    ∃ K : ℝ≥0, LipschitzWith K (fun y : Euclid3 ↦
      TauCeti.PDE.matrixBilinearForm (TauCeti.PDE.pullbackPrincipal (chartUnflatten C)
        (fun _ : Euclid3 ↦ κ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) y)) := by
  have hdiff : Differentiable ℝ C.profile := hcd.differentiable one_ne_zero
  let a_flat := TauCeti.PDE.pullbackPrincipal (chartUnflatten C)
    (fun _ : Euclid3 ↦ κ • (1 : Matrix (Fin 3) (Fin 3) ℝ))
  let T : Euclid3 → Euclid3 →L[ℝ] Euclid3 :=
    fun y ↦ (fderiv ℝ (chartFlatten C) (chartUnflatten C y)).adjoint
  have hAT : ∀ (y η : Euclid3),
      (fderiv ℝ (chartUnflatten C) y).adjoint (T y η) = η := fun y η ↦ by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    have h := congrArg (fun L : Euclid3 →L[ℝ] Euclid3 ↦ L w)
      (fderiv_chartFlatten_comp_chartUnflatten C hdiff y)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
    rw [h]
  have hform : ∀ (y η ξ : Euclid3),
      TauCeti.PDE.matrixBilinearForm (a_flat y) η ξ =
        κ * ⟪T y η, T y ξ⟫_ℝ := fun y η ξ ↦ by
    have hdet1 : |(fderiv ℝ (chartUnflatten C) y).det| = 1 :=
      abs_det_fderiv_chartUnflatten C hdiff y
    have hdet0 : (fderiv ℝ (chartUnflatten C) y).det ≠ 0 := by
      intro hz; rw [hz, abs_zero] at hdet1; norm_num at hdet1
    conv_lhs => rw [← hAT y η, ← hAT y ξ]
    rw [TauCeti.PDE.matrixBilinearForm_pullbackPrincipal _ hdet0, hdet1, one_mul,
      TauCeti.PDE.matrixBilinearForm_smul_one_apply]
    have hdot : ((T y η : Euclid3) : Fin 3 → ℝ) ⬝ᵥ ((T y ξ : Euclid3) : Fin 3 → ℝ) =
        ⟪T y η, T y ξ⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp [dotProduct]
    rw [hdot]
  have hT_bd : ∀ y : Euclid3, ‖T y‖ ≤ 1 + M := fun y ↦ by
    rw [show ‖T y‖ = ‖fderiv ℝ (chartFlatten C) (chartUnflatten C y)‖ from
      LinearIsometryEquiv.norm_map _ _]
    exact norm_fderiv_chartFlatten_le C hdiff hgrad _
  have hunf_lip : ∀ y₁ y₂ : Euclid3,
      ‖chartUnflatten C y₁ - chartUnflatten C y₂‖ ≤
        (1 + M) * ‖y₁ - y₂‖ := fun y₁ y₂ ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ (hasFDerivAt_chartUnflatten C hdiff y).differentiableAt)
      (fun y _ ↦ norm_fderiv_chartUnflatten_le C hdiff hgrad y) (mem_univ y₂) (mem_univ y₁)
  have hT_lip : ∀ y₁ y₂ : Euclid3,
      ‖T y₁ - T y₂‖ ≤ M * (1 + M) * ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    have hadj : ‖T y₁ - T y₂‖ =
        ‖fderiv ℝ (chartFlatten C) (chartUnflatten C y₁) -
          fderiv ℝ (chartFlatten C) (chartUnflatten C y₂)‖ := by
      rw [← map_sub]
      exact LinearIsometryEquiv.norm_map _ _
    rw [hadj]
    have h1 := (lipschitzWith_fderiv_chartFlatten C hdiff hlip).dist_le_mul
      (chartUnflatten C y₁) (chartUnflatten C y₂)
    rw [dist_eq_norm, dist_eq_norm] at h1
    calc ‖fderiv ℝ (chartFlatten C) (chartUnflatten C y₁) -
            fderiv ℝ (chartFlatten C) (chartUnflatten C y₂)‖
        ≤ M * ‖chartUnflatten C y₁ - chartUnflatten C y₂‖ := h1
      _ ≤ M * ((1 + M) * ‖y₁ - y₂‖) := mul_le_mul_of_nonneg_left (hunf_lip y₁ y₂) hM
      _ = M * (1 + M) * ‖y₁ - y₂‖ := by ring
  let K_real : ℝ := 2 * κ * M * (1 + M) ^ 2
  have hK0 : 0 ≤ K_real := by positivity
  refine ⟨⟨K_real, hK0⟩, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK0 (norm_nonneg _)) fun η ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hK0 (norm_nonneg _)) (norm_nonneg _)) fun ξ ↦ ?_
  change |TauCeti.PDE.matrixBilinearForm (a_flat y₁) η ξ -
      TauCeti.PDE.matrixBilinearForm (a_flat y₂) η ξ| ≤
      K_real * ‖y₁ - y₂‖ * ‖η‖ * ‖ξ‖
  rw [hform y₁ η ξ, hform y₂ η ξ, ← mul_sub, abs_mul, abs_of_pos hκ]
  have hdiff_in : ⟪T y₁ η, T y₁ ξ⟫_ℝ - ⟪T y₂ η, T y₂ ξ⟫_ℝ =
      ⟪(T y₁ - T y₂) η, T y₁ ξ⟫_ℝ + ⟪T y₂ η, (T y₁ - T y₂) ξ⟫_ℝ := by
    simp only [sub_apply, inner_sub_left, inner_sub_right]
    ring
  rw [hdiff_in]
  have hterm1 : |⟪(T y₁ - T y₂) η, T y₁ ξ⟫_ℝ| ≤
      M * (1 + M) ^ 2 * ‖y₁ - y₂‖ * ‖η‖ * ‖ξ‖ := by
    calc |⟪(T y₁ - T y₂) η, T y₁ ξ⟫_ℝ|
        ≤ ‖(T y₁ - T y₂) η‖ * ‖T y₁ ξ‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖T y₁ - T y₂‖ * ‖η‖) * (‖T y₁‖ * ‖ξ‖) :=
          mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
            (norm_nonneg _) (by positivity)
      _ ≤ (M * (1 + M) * ‖y₁ - y₂‖ * ‖η‖) * ((1 + M) * ‖ξ‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hT_lip y₁ y₂) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hT_bd y₁) (norm_nonneg _))
            (by positivity) (by positivity)
      _ = M * (1 + M) ^ 2 * ‖y₁ - y₂‖ * ‖η‖ * ‖ξ‖ := by ring
  have hterm2 : |⟪T y₂ η, (T y₁ - T y₂) ξ⟫_ℝ| ≤
      M * (1 + M) ^ 2 * ‖y₁ - y₂‖ * ‖η‖ * ‖ξ‖ := by
    calc |⟪T y₂ η, (T y₁ - T y₂) ξ⟫_ℝ|
        ≤ ‖T y₂ η‖ * ‖(T y₁ - T y₂) ξ‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖T y₂‖ * ‖η‖) * (‖T y₁ - T y₂‖ * ‖ξ‖) :=
          mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
            (norm_nonneg _) (by positivity)
      _ ≤ ((1 + M) * ‖η‖) * (M * (1 + M) * ‖y₁ - y₂‖ * ‖ξ‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hT_bd y₂) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hT_lip y₁ y₂) (norm_nonneg _))
            (by positivity) (by positivity)
      _ = M * (1 + M) ^ 2 * ‖y₁ - y₂‖ * ‖η‖ * ‖ξ‖ := by ring
  have hsum := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  calc κ * |⟪(T y₁ - T y₂) η, T y₁ ξ⟫_ℝ + ⟪T y₂ η, (T y₁ - T y₂) ξ⟫_ℝ|
      ≤ κ * (M * (1 + M) ^ 2 * ‖y₁ - y₂‖ * ‖η‖ * ‖ξ‖ +
          M * (1 + M) ^ 2 * ‖y₁ - y₂‖ * ‖η‖ * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left hsum hκ.le
    _ = K_real * ‖y₁ - y₂‖ * ‖η‖ * ‖ξ‖ := by simp only [K_real]; ring

end PullbackCoefficients

section C11DirichletShift

private lemma closure_flatCylinder_half_subset {r₀ : ℝ} (hr₀ : 0 < r₀) :
    closure (flatCylinder (r₀ / 2)) ⊆ flatCylinder r₀ := by
  let S : Set Euclid3 := {y : Euclid3 | ‖tangentialCoord y‖ ≤ r₀ / 2 ∧ |y 2| ≤ r₀ / 2}
  have hS_cl : IsClosed S :=
    (isClosed_le (continuous_norm.comp tangentialCoordL.continuous) continuous_const).inter
      (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (2 : Fin 3)).continuous)
        continuous_const)
  have hsub : flatCylinder (r₀ / 2) ⊆ S := fun y hy ↦ by
    rcases mem_flatCylinder.mp hy with ⟨h1, h2⟩
    exact ⟨h1.le, h2.le⟩
  refine (closure_minimal hsub hS_cl).trans fun y hy ↦ mem_flatCylinder.mpr ?_
  exact ⟨hy.1.trans_lt (by linarith), hy.2.trans_lt (by linarith)⟩

private lemma isCompact_closure_flatCylinder {r : ℝ} (hr : 0 < r) :
    IsCompact (closure (flatCylinder r)) := by
  have hsub : flatCylinder r ⊆ closedBall (0 : Euclid3) (2 * r) := fun y hy ↦ by
    rcases mem_flatCylinder.mp hy with ⟨h1, h2⟩
    rw [mem_closedBall, dist_zero_right]
    have hsq : ‖y‖ ^ 2 ≤ (2 * r) ^ 2 := by
      have ht : ‖tangentialCoord y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [tangentialCoord_apply]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have h1sq : ‖tangentialCoord y‖ ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1.le 2
      have h2sq : |y 2| ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2.le 2
      rw [sq_abs] at h2sq
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  exact (isCompact_closedBall (0 : Euclid3) (2 * r)).of_isClosed_subset isClosed_closure
    (closure_minimal hsub isClosed_closedBall)

private lemma mapsTo_upperHalfSpace3_tangential :
    ∀ τ : Euclid3, ⟪τ, e2V⟫_ℝ = 0 → ∀ t : ℝ,
      MapsTo (· + t • τ) {y : Euclid3 | 0 < y 2} {y : Euclid3 | 0 < y 2} := by
  intro τ hτ t y hy
  have hτ2 : τ 2 = 0 := by
    rw [e2Vec_def, EuclideanSpace.inner_single_right] at hτ
    simpa using hτ
  change 0 < (y + t • τ) 2
  have hy2 : 0 < y 2 := hy
  simp [hτ2, hy2]

private lemma exists_pullback_flat_dirichlet_data {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {M κ : ℝ} (hM : 0 ≤ M) (C : BoundaryGraphChart 3)
    (hcd : ContDiff ℝ 1 C.profile) (hgrad : ∀ a : NsEuc2, ‖fderiv ℝ C.profile a‖ ≤ M)
    (Ω_flat : Opens Euclid3) (hΩ_flat : (Ω_flat : Set Euclid3) = chartFlatten C '' Ω)
    (f : Lp ℝ 2 ((volume : Measure Euclid3).restrict Ω))
    (u : TauCeti.W1p0 (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2)
    (hu : ∀ v : TauCeti.W1p0 (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ κ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
          (u : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2)
          (v : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2) =
        ∫ x in Ω, f x *
          TauCeti.W1p.value (v : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2) x) :
    ∃ (f_flat : Lp ℝ 2 ((volume : Measure Euclid3).restrict Ω_flat))
      (u_flat : TauCeti.W1p (volume : Measure Euclid3) Ω_flat 2),
      u_flat ∈ TauCeti.w1p0Submodule (volume : Measure Euclid3) Ω_flat 2 ∧
      ‖f_flat‖ ≤ ‖f‖ ∧
      ‖u_flat‖ ≤
        (1 + M) * ‖(u : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2)‖ ∧
      (TauCeti.W1p.value u_flat =ᵐ[volume.restrict (Ω_flat : Set Euclid3)]
        fun y ↦ TauCeti.W1p.value (u : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2)
          (chartUnflatten C y)) ∧
      (∀ φ : TauCeti.W1p0 (volume : Measure Euclid3) Ω_flat 2,
        TauCeti.PDE.energyFormH1
            (TauCeti.PDE.pullbackPrincipal (chartUnflatten C)
              (fun _ ↦ κ • (1 : Matrix (Fin 3) (Fin 3) ℝ))) 0 0 u_flat
            (φ : TauCeti.W1p (volume : Measure Euclid3) Ω_flat 2) =
          ∫ y in Ω_flat, f_flat y *
            TauCeti.W1p.value (φ : TauCeti.W1p (volume : Measure Euclid3) Ω_flat 2) y) := by
  have hdiff : Differentiable ℝ C.profile := hcd.differentiable one_ne_zero
  have hcont_un : Continuous (chartUnflatten C) := (contDiff_chartUnflatten C hcd).continuous
  have hcont_fl : Continuous (chartFlatten C) := (contDiff_chartFlatten C hcd).continuous
  have hdiff_un : Differentiable ℝ (chartUnflatten C) :=
    (contDiff_chartUnflatten C hcd).differentiable one_ne_zero
  have hdiff_fl : Differentiable ℝ (chartFlatten C) :=
    (contDiff_chartFlatten C hcd).differentiable one_ne_zero
  let Ω_orig : Opens Euclid3 := ⟨Ω, hΩ⟩
  have hmaps_un : MapsTo (chartUnflatten C) Ω_flat Ω_orig := by
    intro y hy
    rw [hΩ_flat] at hy
    rcases hy with ⟨x, hxΩ, rfl⟩
    rwa [chartUnflatten_chartFlatten C x]
  have hmaps_fl : MapsTo (chartFlatten C) Ω_orig Ω_flat := by
    intro x hxΩ
    rw [hΩ_flat]
    exact ⟨x, hxΩ, rfl⟩
  have hL_un : ∀ y ∈ (Ω_flat : Set Euclid3), ‖fderiv ℝ (chartUnflatten C) y‖ ≤ 1 + M :=
    fun y _ ↦ norm_fderiv_chartUnflatten_le C hdiff hgrad y
  have hL_fl : ∀ x ∈ (Ω_orig : Set Euclid3), ‖fderiv ℝ (chartFlatten C) x‖ ≤ 1 + M :=
    fun x _ ↦ norm_fderiv_chartFlatten_le C hdiff hgrad x
  have hdet_un : ∀ y ∈ (Ω_flat : Set Euclid3),
      (1 : ℝ) ≤ |(fderiv ℝ (chartUnflatten C) y).det| :=
    fun y _ ↦ (abs_det_fderiv_chartUnflatten C hdiff y).ge
  have hdet_fl : ∀ x ∈ (Ω_orig : Set Euclid3),
      (1 : ℝ) ≤ |(fderiv ℝ (chartFlatten C) x).det| :=
    fun x _ ↦ (abs_det_fderiv_chartFlatten C hdiff x).ge
  let u1 : TauCeti.W1p (volume : Measure Euclid3) Ω_orig 2 := u
  let u_flat : TauCeti.W1p (volume : Measure Euclid3) Ω_flat 2 :=
    TauCeti.W1p.compL (chartUnflatten C) ENNReal.ofNat_ne_top hdiff_un.differentiableOn
      (chartUnflatten_injective C).injOn hmaps_un hL_un one_pos hdet_un u1
  have hu_flat_mem0 : u_flat ∈ TauCeti.w1p0Submodule (volume : Measure Euclid3) Ω_flat 2 :=
    TauCeti.W1p.compL_mem_w1p0Submodule_of_leftInvOn (chartUnflatten C) ENNReal.ofNat_ne_top
      hdiff_un.differentiableOn (chartUnflatten_injective C).injOn hmaps_un hL_un one_pos hdet_un
      hcont_fl.continuousOn hmaps_fl (fun y _ ↦ chartFlatten_chartUnflatten C y) u.property
  have hu_flat_norm : ‖u_flat‖ ≤ (1 + M) * ‖u1‖ := by
    have h := TauCeti.W1p.norm_compL_le (chartUnflatten C) ENNReal.ofNat_ne_top
      hdiff_un.differentiableOn (chartUnflatten_injective C).injOn hmaps_un hL_un one_pos hdet_un u1
    have hfac : max (1 : ℝ) (1 + M) * (1 : ℝ)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal = 1 + M := by
      rw [max_eq_right (by linarith : (1 : ℝ) ≤ 1 + M), inv_one, Real.one_rpow, mul_one]
    calc ‖u_flat‖
        ≤ max (1 : ℝ) (1 + M) * (1 : ℝ)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal * ‖u1‖ := h
      _ = (1 + M) * ‖u1‖ := by rw [hfac]
  have hf_flat_lp : MemLp (TauCeti.PDE.pullbackDensity (chartUnflatten C) f) 2
      (volume.restrict Ω_flat) :=
    TauCeti.PDE.memLp_pullbackDensity hdiff_un.differentiableOn (chartUnflatten_injective C).injOn
      hmaps_un hL_un one_pos hdet_un (Lp.memLp f)
  let f_flat : Lp ℝ 2 ((volume : Measure Euclid3).restrict (Ω_flat : Set Euclid3)) :=
    hf_flat_lp.toLp (TauCeti.PDE.pullbackDensity (chartUnflatten C) f)
  have hf_flat_norm : ‖f_flat‖ ≤ ‖f‖ := by
    have hmap_le : Measure.map (chartUnflatten C) (volume.restrict Ω_flat) ≤
        volume.restrict Ω_orig := by
      simpa only [inv_one, ENNReal.ofReal_one, one_smul] using
        map_restrict_le_smul_restrict_of_differentiableOn (volume : Measure Euclid3)
          Ω_flat.isOpen hdiff_un.differentiableOn (chartUnflatten_injective C).injOn hmaps_un
          one_pos hdet_un
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hf_flat_lp.coeFn_toLp]
    have hpb_eq : TauCeti.PDE.pullbackDensity (chartUnflatten C) f = (f : Euclid3 → ℝ) ∘
        chartUnflatten C := funext fun y ↦ by
      rw [TauCeti.PDE.pullbackDensity_apply, abs_det_fderiv_chartUnflatten C hdiff y, one_mul,
        Function.comp_apply]
    rw [hpb_eq, ← eLpNorm_map_measure (Lp.aestronglyMeasurable f |>.mono_measure hmap_le)
      (hcont_un.aemeasurable)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ hmap_le)
  have hu_flat_val : TauCeti.W1p.value u_flat =ᵐ[volume.restrict (Ω_flat : Set Euclid3)]
      fun y ↦ TauCeti.W1p.value u1 (chartUnflatten C y) :=
    TauCeti.W1p.value_compL_ae (chartUnflatten C) ENNReal.ofNat_ne_top hdiff_un.differentiableOn
      (chartUnflatten_injective C).injOn hmaps_un hL_un one_pos hdet_un u1
  have hu_flat_eq : ∀ φ : TauCeti.W1p0 (volume : Measure Euclid3) Ω_flat 2,
      TauCeti.PDE.energyFormH1
          (TauCeti.PDE.pullbackPrincipal (chartUnflatten C)
            (fun _ ↦ κ • (1 : Matrix (Fin 3) (Fin 3) ℝ))) 0 0 u_flat
          (φ : TauCeti.W1p (volume : Measure Euclid3) Ω_flat 2) =
        ∫ y in Ω_flat, f_flat y *
          TauCeti.W1p.value
            (φ : TauCeti.W1p (volume : Measure Euclid3) Ω_flat 2) y := fun φ ↦ by
    have h1 := TauCeti.PDE.energyFormH1_compL_eq_setIntegral hdiff_un.differentiableOn
      (chartUnflatten_injective C).injOn hmaps_un hL_un one_pos hdet_un
      hdiff_fl.differentiableOn hmaps_fl hL_fl one_pos hdet_fl
      (fun y _ ↦ chartFlatten_chartUnflatten C y)
      (fun x _ ↦ chartUnflatten_chartFlatten C x) hu φ
    have hd0 : TauCeti.PDE.pullbackDrift (chartUnflatten C) (0 : Euclid3 → Euclid3) = 0 :=
      funext fun y ↦ by simp only [TauCeti.PDE.pullbackDrift_apply, Pi.zero_apply, map_zero,
        smul_zero]
    have hc0 : TauCeti.PDE.pullbackDensity (chartUnflatten C) (0 : Euclid3 → ℝ) = 0 :=
      funext fun y ↦ by simp only [TauCeti.PDE.pullbackDensity_apply, Pi.zero_apply, mul_zero]
    rw [hd0, hc0] at h1
    refine h1.trans (integral_congr_ae ?_)
    filter_upwards [hf_flat_lp.coeFn_toLp] with y hy
    rw [hy]
  exact ⟨f_flat, u_flat, hu_flat_mem0, hf_flat_norm, hu_flat_norm, hu_flat_val, hu_flat_eq⟩

private def DirichletPatchShift {Ω : Set Euclid3} (hΩ : IsOpen Ω) (κ : ℝ)
    (V_orig : Opens Euclid3) (C_patch : ℝ) : Prop :=
  ∀ (f : Lp ℝ 2 ((volume : Measure Euclid3).restrict Ω))
    (u : TauCeti.W1p0 (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2),
    (∀ v : TauCeti.W1p0 (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ κ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
          (u : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2)
          (v : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2) =
        ∫ x in Ω, f x *
          TauCeti.W1p.value (v : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2) x) →
    ∃ W : TauCeti.Wkp (volume : Measure Euclid3) (⟨Ω, hΩ⟩ ⊓ V_orig) 2 2,
      TauCeti.Wkp.value 2 W =ᵐ[
        volume.restrict ((⟨Ω, hΩ⟩ ⊓ V_orig : Opens Euclid3) : Set Euclid3)]
        TauCeti.W1p.value (u : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2) ∧
      ‖W‖ ≤ C_patch *
        (‖f‖ + ‖(u : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2)‖)

private lemma exists_boundary_patch_wkp_two_shift_c11 {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {r₀ M κ : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) (hκ : 0 < κ) (C : BoundaryGraphChart 3)
    (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ 1 C.profile)
    (hgrad : ∀ a : NsEuc2, ‖fderiv ℝ C.profile a‖ ≤ M)
    (hlip : LipschitzWith ⟨M, hM⟩ (fderiv ℝ C.profile))
    (hmatch : C.MatchesCylinder r₀ M Ω) :
    ∃ (V_orig : Opens Euclid3) (C_patch : ℝ),
      C.center ∈ (V_orig : Set Euclid3) ∧ 0 ≤ C_patch ∧
      DirichletPatchShift hΩ κ V_orig C_patch := by
  have hdiff : Differentiable ℝ C.profile := hcd.differentiable one_ne_zero
  have hprof_lip : ∀ a b : NsEuc2,
      |C.profile a - C.profile b| ≤ M * ‖a - b‖ := fun a b ↦ by
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hdiff x)
        (fun x _ ↦ hgrad x) (mem_univ b) (mem_univ a)
  have hcont_un : Continuous (chartUnflatten C) := (contDiff_chartUnflatten C hcd).continuous
  have hcont_fl : Continuous (chartFlatten C) := (contDiff_chartFlatten C hcd).continuous
  have hdiff_fl : Differentiable ℝ (chartFlatten C) :=
    (contDiff_chartFlatten C hcd).differentiable one_ne_zero
  let hHomeo : Euclid3 ≃ₜ Euclid3 :=
    { toFun := chartUnflatten C
      invFun := chartFlatten C
      left_inv := chartFlatten_chartUnflatten C
      right_inv := chartUnflatten_chartFlatten C
      continuous_toFun := hcont_un
      continuous_invFun := hcont_fl }
  let Ω_orig : Opens Euclid3 := ⟨Ω, hΩ⟩
  let Ω_flat : Opens Euclid3 :=
    ⟨chartFlatten C '' Ω, hHomeo.symm.isOpenMap Ω hΩ⟩
  let H_flat : Opens Euclid3 :=
    ⟨{y : Euclid3 | 0 < y 2},
      isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous⟩
  let U_flat : Opens Euclid3 := ⟨flatCylinder r₀, isOpen_flatCylinder r₀⟩
  let V_flat : Opens Euclid3 := ⟨flatCylinder (r₀ / 2), isOpen_flatCylinder (r₀ / 2)⟩
  let V_orig : Opens Euclid3 :=
    ⟨chartUnflatten C '' (V_flat : Set Euclid3), hHomeo.isOpenMap _ V_flat.isOpen⟩
  have hcenter_mem : C.center ∈ (V_orig : Set Euclid3) := by
    have ht0 : tangentialCoord (0 : Euclid3) = 0 := map_zero tangentialCoordL
    refine ⟨0, mem_flatCylinder.mpr ?_, ?_⟩
    · rw [ht0, norm_zero, PiLp.zero_apply, abs_zero]
      exact ⟨half_pos hr₀, half_pos hr₀⟩
    · rw [chartUnflatten_apply, ht0, h0, zero_smul, add_zero,
        BoundaryGraphChart.fromCoord_apply, map_zero, add_zero]
  have hΩ_inter : (Ω_flat : Set Euclid3) ∩ (U_flat : Set Euclid3) =
      (H_flat : Set Euclid3) ∩ (U_flat : Set Euclid3) := by
    ext y
    simp only [mem_inter_iff, Ω_flat, H_flat, U_flat, Opens.coe_mk]
    constructor
    · rintro ⟨⟨x, hxΩ, rfl⟩, hyU⟩
      have hy_mem : chartUnflatten C (chartFlatten C x) ∈ Ω := by
        rwa [chartUnflatten_chartFlatten C x]
      exact ⟨(chartUnflatten_mem_iff_of_matchesCylinder C hM h0 hprof_lip hmatch hyU).1.mp hy_mem,
        hyU⟩
    · rintro ⟨hyH, hyU⟩
      have hmem := (chartUnflatten_mem_iff_of_matchesCylinder C hM h0 hprof_lip hmatch hyU).1.mpr
        hyH
      exact ⟨⟨chartUnflatten C y, hmem, chartFlatten_chartUnflatten C y⟩, hyU⟩
  let a_const : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun _ ↦ κ • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let a_flat : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ :=
    TauCeti.PDE.pullbackPrincipal (chartUnflatten C) a_const
  have ha_ell : TauCeti.PDE.UniformlyEllipticOn
      ((Ω_flat : Set Euclid3) ∩ (U_flat : Set Euclid3)) a_flat
      (κ / (1 + M) ^ 2) ((1 + M) ^ 5 * κ) := by
    have h := uniformlyEllipticOn_pullbackPrincipal_chartUnflatten_const hκ C hcd hgrad
    rcases TauCeti.PDE.uniformlyEllipticOn_iff.1 h with ⟨h1, h2, h3⟩
    exact TauCeti.PDE.uniformlyEllipticOn_iff.2 ⟨h1, h2, fun x _ ↦ h3 (x := x) (mem_univ x)⟩
  obtain ⟨K_a, hK_a⟩ :=
    lipschitzWith_matrixBilinearForm_pullbackPrincipal_chartUnflatten_const hM hκ C hcd hgrad hlip
  have hV_cpt : IsCompact (closure (V_flat : Set Euclid3)) :=
    isCompact_closure_flatCylinder (by positivity)
  have hVU : closure (V_flat : Set Euclid3) ⊆ (U_flat : Set Euclid3) :=
    closure_flatCylinder_half_subset hr₀
  have he2_ne : e2V ≠ 0 := by
    intro h
    have := congrArg (fun v : Euclid3 ↦ v 2) h
    simp only [e2Vec_def, PiLp.single_apply, ↓reduceIte, PiLp.zero_apply] at this
    exact one_ne_zero this
  obtain ⟨C_fb, hCfb0, hfb⟩ := exists_flatBoundary_wkp_two_shift he2_ne
    mapsTo_upperHalfSpace3_tangential hΩ_inter ha_ell hK_a.lipschitzOnWith hV_cpt hVU
  let C_back : ℝ := (1 + M) * (1 + 27 * (1 + 2 * M))
  let C_patch : ℝ := C_back * C_fb * (1 + M)
  refine ⟨V_orig, C_patch, hcenter_mem, by positivity, fun f u hu ↦ ?_⟩
  obtain ⟨f_flat, u_flat, hu_flat_mem0, hf_flat_norm, hu_flat_norm, hu_flat_val, hu_flat_eq⟩ :=
    exists_pullback_flat_dirichlet_data hΩ hM C hcd hgrad Ω_flat rfl f u hu
  have hu_flat_bdry : ∀ ψ : Euclid3 → ℝ,
      ContDiff ℝ (∞ : ℕ∞ω) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (U_flat : Set Euclid3) →
      ∃ v : TauCeti.W1p0 (volume : Measure Euclid3) Ω_flat 2,
        TauCeti.W1p.value (v : TauCeti.W1p (volume : Measure Euclid3) Ω_flat 2)
          =ᵐ[volume.restrict Ω_flat] fun y ↦ ψ y * TauCeti.W1p.value u_flat y := by
    intro ψ hψ hψc _
    obtain ⟨N, hN, hψN, hgradN⟩ :=
      (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψc
    have hmem := TauCeti.W1p.contDiffSMul_mem_w1p0Submodule hψ hN (fun y _ ↦ hψN y)
      (fun y _ ↦ hgradN y) hu_flat_mem0
    refine ⟨⟨TauCeti.W1p.contDiffSMul ψ hψ hN (fun y _ ↦ hψN y)
      (fun y _ ↦ hgradN y) u_flat, hmem⟩, ?_⟩
    filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hψ hN (fun y _ ↦ hψN y)
      (fun y _ ↦ hgradN y) u_flat] with y hy
    simpa only [smul_eq_mul] using hy
  obtain ⟨W_flat, hW_flat_lo, hW_flat_norm⟩ := hfb f_flat u_flat hu_flat_eq hu_flat_bdry
  have hmaps_patch : MapsTo (chartFlatten C)
      ((Ω_orig ⊓ V_orig : Opens Euclid3) : Set Euclid3)
      ((Ω_flat ⊓ V_flat : Opens Euclid3) : Set Euclid3) := by
    rintro x ⟨hxΩ, ⟨y, hyV, rfl⟩⟩
    refine ⟨⟨chartUnflatten C y, hxΩ, rfl⟩, ?_⟩
    rwa [chartFlatten_chartUnflatten C y]
  obtain ⟨W_patch, hW_patch_val, hW_patch_norm⟩ :=
    exists_wkp_two_comp_chartFlatten hM C hcd hgrad hlip hmaps_patch W_flat
  have hval_ae : TauCeti.Wkp.value 2 W_patch =ᵐ[
      volume.restrict ((Ω_orig ⊓ V_orig : Opens Euclid3) : Set Euclid3)]
      TauCeti.W1p.value (u : TauCeti.W1p (volume : Measure Euclid3) Ω_orig 2) := by
    have hmap_ac : Measure.map (chartFlatten C)
        (volume.restrict ((Ω_orig ⊓ V_orig : Opens Euclid3) : Set Euclid3)) ≪
        volume.restrict ((Ω_flat ⊓ V_flat : Opens Euclid3) : Set Euclid3) :=
      Measure.absolutelyContinuous_of_le_smul
        (map_restrict_le_smul_restrict_of_differentiableOn volume (Ω_orig ⊓ V_orig).isOpen
          hdiff_fl.differentiableOn (chartFlatten_injective C).injOn hmaps_patch one_pos
          (fun x _ ↦ (abs_det_fderiv_chartFlatten C hdiff x).ge))
    have hW_flat_val : TauCeti.Wkp.value 2 W_flat =ᵐ[
        volume.restrict ((Ω_flat ⊓ V_flat : Opens Euclid3) : Set Euclid3)]
        TauCeti.W1p.value u_flat := by
      rw [← TauCeti.Wkp.value_lowerOrder_one W_flat, hW_flat_lo]
      exact TauCeti.W1p.value_restrictL_ae (inf_le_left : Ω_flat ⊓ V_flat ≤ Ω_flat) u_flat
    have hcomp1 := ae_comp_of_map_absolutelyContinuous hcont_fl.aemeasurable hmap_ac hW_flat_val
    have hcomp2 := ae_comp_of_map_absolutelyContinuous hcont_fl.aemeasurable
      (hmap_ac.trans (Measure.restrict_mono (SetLike.coe_subset_coe.mpr
        (inf_le_left : Ω_flat ⊓ V_flat ≤ Ω_flat)) le_rfl).absolutelyContinuous)
      hu_flat_val
    filter_upwards [hW_patch_val, hcomp1, hcomp2] with x h1 h2 h3
    rw [h1, h2, h3, chartUnflatten_chartFlatten C x]
  refine ⟨W_patch, hval_ae, ?_⟩
  have h1M : (1 : ℝ) ≤ 1 + M := by linarith
  have hfu : ‖f_flat‖ + ‖u_flat‖ ≤
      (1 + M) * (‖f‖ + ‖(u : TauCeti.W1p volume Ω_orig 2)‖) := by
    have hf1 : ‖f_flat‖ ≤ (1 + M) * ‖f‖ :=
      hf_flat_norm.trans (le_mul_of_one_le_left (norm_nonneg f) h1M)
    linarith only [hf1, hu_flat_norm]
  calc ‖W_patch‖ ≤ C_back * ‖W_flat‖ := hW_patch_norm
    _ ≤ C_back * (C_fb * (‖f_flat‖ + ‖u_flat‖)) :=
        mul_le_mul_of_nonneg_left hW_flat_norm (by positivity)
    _ ≤ C_back * (C_fb * ((1 + M) * (‖f‖ + ‖(u : TauCeti.W1p volume Ω_orig 2)‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfu hCfb0) (by positivity)
    _ = C_patch * (‖f‖ + ‖(u : TauCeti.W1p volume Ω_orig 2)‖) := by
        simp only [C_patch]; ring

private lemma lipschitzWith_fderiv_of_iteratedFDeriv_one {M : ℝ} (hM : 0 ≤ M)
    (C : BoundaryGraphChart 3)
    (hhold : ∀ a b : NsEuc2,
      ‖iteratedFDeriv ℝ 1 C.profile a - iteratedFDeriv ℝ 1 C.profile b‖ ≤
        M * ‖a - b‖ ^ (1 : ℝ)) :
    LipschitzWith ⟨M, hM⟩ (fderiv ℝ C.profile) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg _)) fun v ↦ ?_
  have heq : (fderiv ℝ C.profile a - fderiv ℝ C.profile b) v =
      (iteratedFDeriv ℝ 1 C.profile a - iteratedFDeriv ℝ 1 C.profile b) (fun _ ↦ v) := by
    rw [sub_apply, sub_apply, iteratedFDeriv_one_apply, iteratedFDeriv_one_apply]
  rw [heq]
  have h1 := ContinuousMultilinearMap.le_opNorm
    (iteratedFDeriv ℝ 1 C.profile a - iteratedFDeriv ℝ 1 C.profile b) (fun _ ↦ v)
  simp only [Finset.prod_const, Finset.card_fin, pow_one] at h1
  have h2 : ‖iteratedFDeriv ℝ 1 C.profile a - iteratedFDeriv ℝ 1 C.profile b‖ ≤
      M * ‖a - b‖ := by
    simpa only [Real.rpow_one] using hhold a b
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))

private lemma exists_boundary_patch_at_frontier_c11 {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {r₀ M κ : ℝ} (hC11 : HasCkHolderBoundary 1 1 r₀ M Ω) (hκ : 0 < κ)
    {z : Euclid3} (hz : z ∈ frontier Ω) :
    ∃ (V_z : Opens Euclid3) (C_z : ℝ),
      z ∈ (V_z : Set Euclid3) ∧ 0 ≤ C_z ∧ DirichletPatchShift hΩ κ V_z C_z := by
  rcases hasCkHolderBoundary_iff.mp hC11 with ⟨_, _, _, _, hr₀, hMpos, _, hcharts⟩
  have hM : 0 ≤ M := hMpos.le
  obtain ⟨C, hcent, h0, hcd, hbd, hhold, hmatch⟩ := hcharts z hz
  have hcd1 : ContDiff ℝ 1 C.profile := by simpa only [Nat.cast_one] using hcd
  have hgrad : ∀ a : NsEuc2, ‖fderiv ℝ C.profile a‖ ≤ M := fun a ↦ by
    rw [← norm_iteratedFDeriv_one]
    exact hbd 1 le_rfl a
  have hlip : LipschitzWith ⟨M, hM⟩ (fderiv ℝ C.profile) :=
    lipschitzWith_fderiv_of_iteratedFDeriv_one hM C (hhold zero_lt_one)
  obtain ⟨V_z, C_z, hcz, hCz0, hsh⟩ :=
    exists_boundary_patch_wkp_two_shift_c11 hΩ hr₀ hM hκ C h0 hcd1 hgrad hlip hmatch
  exact ⟨V_z, C_z, hcent ▸ hcz, hCz0, hsh⟩

/-- Global $W^{2,2}$ shift predicate for weak Dirichlet solutions of `-div(κ ∇u) = f` on `Ω`. -/
private def DirichletGlobalShift {Ω : Set Euclid3} (hΩ : IsOpen Ω) (κ C : ℝ) : Prop :=
  ∀ (f : Lp ℝ 2 ((volume : Measure Euclid3).restrict Ω))
    (u : TauCeti.W1p0 (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2),
    (∀ v : TauCeti.W1p0 (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ κ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
          (u : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2)
          (v : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2) =
        ∫ x in Ω, f x *
          TauCeti.W1p.value (v : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2) x) →
    ∃ W : TauCeti.Wkp (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2 2,
      TauCeti.Wkp.lowerOrder 1 W =
        (u : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2) ∧
      ‖W‖ ≤ C * (‖f‖ + ‖(u : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2)‖)

/-- **Global $C^{1,1}$ Dirichlet Poisson $H^2$ shift.** On any bounded open domain `Ω ⊆ ℝ³`
satisfying `HasCkHolderBoundary 1 1 r₀ M Ω` and any `κ > 0`, there exists `C ≥ 0` such that
every weak Dirichlet solution `u ∈ H¹₀(Ω)` of `-div(κ ∇u) = f` with `f ∈ L²(Ω)` admits
`W ∈ W^{2,2}(Ω)` with `lowerOrder 1 W = u` and `‖W‖ ≤ C * (‖f‖ + ‖u‖)`. -/
theorem exists_c11_dirichlet_poisson_wkp_two_shift {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (hbdd : IsBounded Ω) {r₀ M κ : ℝ}
    (hC11 : HasCkHolderBoundary 1 1 r₀ M Ω) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : Lp ℝ 2 ((volume : Measure Euclid3).restrict Ω))
        (u : TauCeti.W1p0 (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2),
        (∀ v : TauCeti.W1p0 (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2,
          TauCeti.PDE.energyFormH1 (fun _ ↦ κ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
              (u : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2)
              (v : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2) =
            ∫ x in Ω, f x *
              TauCeti.W1p.value (v : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2) x) →
        ∃ W : TauCeti.Wkp (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2 2,
          TauCeti.Wkp.lowerOrder 1 W =
            (u : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2) ∧
          ‖W‖ ≤ C *
            (‖f‖ + ‖(u : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2)‖) := by
  change ∃ C : ℝ, 0 ≤ C ∧ DirichletGlobalShift hΩ κ C
  let Ω_op : Opens Euclid3 := ⟨Ω, hΩ⟩
  choose V_b C_b hVb_mem hCb0 hVb_sh using
    fun z : frontier Ω ↦ exists_boundary_patch_at_frontier_c11 hΩ hC11 hκ z.property
  have hfr_cpt : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨s, hs_cov⟩ := hfr_cpt.elim_finite_subcover
    (fun z : frontier Ω ↦ (V_b z : Set Euclid3))
    (fun z ↦ (V_b z).isOpen) (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hVb_mem ⟨x, hx⟩⟩)
  let U_bdry : Set Euclid3 := ⋃ z ∈ s, (V_b z : Set Euclid3)
  have hU_bdry_open : IsOpen U_bdry := isOpen_biUnion fun z _ ↦ (V_b z).isOpen
  let K_int : Set Euclid3 := closure Ω \ U_bdry
  have hK_cpt : IsCompact K_int := hbdd.isCompact_closure.diff hU_bdry_open
  have hK_sub : K_int ⊆ Ω := fun x ⟨hxcl, hxn⟩ ↦ by
    have hcl : closure Ω = Ω ∪ frontier Ω := by
      rw [hΩ.frontier_eq]; exact (union_sdiff_cancel subset_closure).symm
    rcases (hcl ▸ hxcl) with hxΩ | hxfr
    · exact hxΩ
    · exact absurd (hs_cov hxfr) hxn
  obtain ⟨V₀_set, hV₀_open, hKV₀, hV₀_cl, hV₀_cpt⟩ :=
    exists_open_between_and_isCompact_closure hK_cpt hΩ hK_sub
  let V₀ : Opens Euclid3 := ⟨V₀_set, hV₀_open⟩
  have ha_ell : TauCeti.PDE.UniformlyEllipticOn Ω
      (fun _ : Euclid3 ↦ κ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) κ κ :=
    uniformlyEllipticOn_const_smul_one hκ Ω
  have ha_loclip : LocallyLipschitzOn Ω
      (fun _ : Euclid3 ↦
        TauCeti.PDE.matrixBilinearForm (κ • (1 : Matrix (Fin 3) (Fin 3) ℝ))) :=
    (LipschitzWith.const _).locallyLipschitz.locallyLipschitzOn
  obtain ⟨C₀, hC₀0, hV₀_sh⟩ :=
    exists_interior_wkp_two_shift (Ω := Ω_op) (V := V₀) ha_ell ha_loclip hV₀_cpt hV₀_cl
  let C_tot : ℝ := C₀ + ∑ z ∈ s, C_b z
  have hCtot0 : 0 ≤ C_tot := add_nonneg hC₀0 (Finset.sum_nonneg fun z _ ↦ hCb0 z)
  refine ⟨C_tot, hCtot0, fun f u hu ↦ ?_⟩
  let u1 : TauCeti.W1p (volume : Measure Euclid3) Ω_op 2 :=
    (u : TauCeti.W1p (volume : Measure Euclid3) Ω_op 2)
  obtain ⟨W₀, hW₀_lo, hW₀_norm⟩ := hV₀_sh f u1 hu
  have hW₀_val : TauCeti.Wkp.value 2 W₀ =ᵐ[volume.restrict (V₀ : Set Euclid3)]
      TauCeti.W1p.value u1 := by
    rw [← TauCeti.Wkp.value_lowerOrder_one W₀, hW₀_lo]
    exact TauCeti.W1p.value_restrictL_ae (SetLike.coe_subset_coe.mp (subset_closure.trans hV₀_cl))
      u1
  choose W_b hWb_val hWb_norm using fun z : s ↦ hVb_sh z.val f u hu
  let cover : Option s → Opens Euclid3
    | none => V₀
    | some z => Ω_op ⊓ V_b z.val
  have hcov_le : ∀ i : Option s, cover i ≤ Ω_op
    | none => SetLike.coe_subset_coe.mp (subset_closure.trans hV₀_cl)
    | some _ => inf_le_left
  have hcov_sup : Ω_op ≤ ⨆ i : Option s, cover i := by
    intro x hxΩ
    rw [Opens.mem_iSup]
    by_cases hxU : x ∈ U_bdry
    · rcases mem_iUnion₂.mp hxU with ⟨z, hzs, hxz⟩
      exact ⟨some ⟨z, hzs⟩, ⟨hxΩ, hxz⟩⟩
    · exact ⟨none, hKV₀ ⟨subset_closure hxΩ, hxU⟩⟩
  let W_fam : ∀ i : Option s, TauCeti.Wkp (volume : Measure Euclid3) (cover i) 2 2
    | none => W₀
    | some z => W_b z
  have hW_fam_val : ∀ i : Option s,
      TauCeti.Wkp.value 2 (W_fam i) =ᵐ[volume.restrict (cover i : Set Euclid3)]
        TauCeti.W1p.value u1
    | none => hW₀_val
    | some z => hWb_val z
  obtain ⟨W, hW_val, -, hW_norm⟩ := TauCeti.Wkp.exists_glue hcov_le hcov_sup 2 W_fam hW_fam_val
  have hW_lo : TauCeti.Wkp.lowerOrder 1 W = u1 := by
    refine TauCeti.W1p.ext_value (Lp.ext ?_)
    rw [TauCeti.Wkp.value_lowerOrder_one]
    exact hW_val
  refine ⟨W, hW_lo, hW_norm.trans ?_⟩
  rw [Fintype.sum_option]
  have hsum_b : ∑ z : s, ‖W_b z‖ ≤ (∑ z ∈ s, C_b z) * (‖f‖ + ‖u1‖) := by
    calc ∑ z : s, ‖W_b z‖ ≤ ∑ z : s, C_b z.val * (‖f‖ + ‖u1‖) :=
          Finset.sum_le_sum fun z _ ↦ hWb_norm z
      _ = (∑ z : s, C_b z.val) * (‖f‖ + ‖u1‖) := (Finset.sum_mul _ _ _).symm
      _ = (∑ z ∈ s, C_b z) * (‖f‖ + ‖u1‖) := by rw [Finset.sum_coe_sort]
  calc ‖W₀‖ + ∑ z : s, ‖W_b z‖
      ≤ C₀ * (‖f‖ + ‖u1‖) + (∑ z ∈ s, C_b z) * (‖f‖ + ‖u1‖) :=
        add_le_add hW₀_norm hsum_b
    _ = C_tot * (‖f‖ + ‖u1‖) := by simp only [C_tot]; ring

end C11DirichletShift

end MeasureTheory
