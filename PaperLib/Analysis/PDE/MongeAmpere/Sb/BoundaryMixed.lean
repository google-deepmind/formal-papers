/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.TangentialLower
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Boundary Mixed Second-Derivative Bounds for Monge–Ampère Solutions

This module establishes the matrix/operator utilities and the boundary mixed second-derivative
a priori bound (`|D²u(0)(e₀, e_p)| ≤ C_mix`, `p ≠ 0`, `n ≥ 2`) in the Caffarelli–Nirenberg–Spruck
(1984) global `C²` estimate for classical convex solutions of `mongeAmpereDet u = g`:

1. **Section 1**: Matrix and linearized-operator utilities — third-order Fréchet derivative norm
   bound, non-divergence trace bounds for `∑ A_{ij} ∂_{ij} h`, product rule `L(α · ∂_0 u)` for a
   tangential linear form `α` (`α e₀ = 0`), Cauchy–Schwarz operator norm bound for symmetric PSD
   bilinear forms, and symmetric Schur-complement determinant bound.
2. **Section 2**: Boundary mixed second-derivative bound `mongeAmpere_boundary_mixed_bound` via
   the global tangential barrier `W_p(y) = D(u - φ)(y)(e_p + α(y) e₀)` and the non-divergence
   maximum principle.
-/

public section

open PaperLib.PDE (det_mongeAmpereHessian mongeAmpereDet mongeAmpereHessian mongeAmpereHessian_apply
  mongeAmpereHessian_isSymm mongeAmpereHessian_posSemidef_of_convexOn)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix Metric Set Topology
open scoped Gradient Matrix RealInnerProductSpace

section MatrixAndOperator

/-- Third-order iterated Fréchet derivative norm bound for `fderiv ℝ (fderiv ℝ (fderiv ℝ f))`. -/
lemma abs_fderiv_fderiv_fderiv_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v w z : EuclideanSpace ℝ (Fin n)} :
    |fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v w z| ≤
      ‖iteratedFDeriv ℝ 3 f x‖ * ‖v‖ * ‖w‖ * ‖z‖ := by
  have heq : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v w z =
      iteratedFDeriv ℝ 3 f x ![v, w, z] := by
    rw [iteratedFDeriv_succ_apply_right]
    have hinit : Fin.init ![v, w, z] = ![v, w] := by ext i; fin_cases i <;> rfl
    rw [hinit, iteratedFDeriv_two_apply]
    rfl
  rw [heq]
  calc |iteratedFDeriv ℝ 3 f x ![v, w, z]| = ‖iteratedFDeriv ℝ 3 f x ![v, w, z]‖ := rfl
    _ ≤ ‖iteratedFDeriv ℝ 3 f x‖ * ∏ k : Fin 3, ‖(![v, w, z] : Fin 3 → _) k‖ :=
        (iteratedFDeriv ℝ 3 f x).le_opNorm ![v, w, z]
    _ = ‖iteratedFDeriv ℝ 3 f x‖ * ‖v‖ * ‖w‖ * ‖z‖ := by
        simp [Fin.prod_univ_three, mul_assoc]

/-- Second-order iterated Fréchet derivative norm bound for `fderiv ℝ (fderiv ℝ f)`. -/
lemma abs_fderiv_fderiv_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v w : EuclideanSpace ℝ (Fin n)} :
    |fderiv ℝ (fderiv ℝ f) x v w| ≤ ‖iteratedFDeriv ℝ 2 f x‖ * ‖v‖ * ‖w‖ := by
  have heq : fderiv ℝ (fderiv ℝ f) x v w = iteratedFDeriv ℝ 2 f x ![v, w] := by
    simp [iteratedFDeriv_two_apply]
  rw [heq]
  calc |iteratedFDeriv ℝ 2 f x ![v, w]| = ‖iteratedFDeriv ℝ 2 f x ![v, w]‖ := rfl
    _ ≤ ‖iteratedFDeriv ℝ 2 f x‖ * ∏ k : Fin 2, ‖(![v, w] : Fin 2 → _) k‖ :=
        (iteratedFDeriv ℝ 2 f x).le_opNorm ![v, w]
    _ = ‖iteratedFDeriv ℝ 2 f x‖ * ‖v‖ * ‖w‖ := by simp [Fin.prod_univ_two, mul_assoc]

/-- Trace lower bound for the principal part `∑ A_{ij} ∂_{ij} f(x)` of a convex `C²` function. -/
lemma trace_mul_le_sum_mul_fderiv_fderiv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ A.toQuadraticForm' ξ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hf : ContDiffAt ℝ 2 f x)
    (hlo : ∀ v : EuclideanSpace ℝ (Fin n), c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x v v) :
    c * A.trace ≤
      ∑ i : Fin n, ∑ j : Fin n, A i j *
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ 2
  have hq : ContDiffAt ℝ 2 q x := (contDiff_norm_sq ℝ).contDiffAt.of_le le_top
  have hq_d2 : ∀ v : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fderiv ℝ q) x v v = 2 * ‖v‖ ^ 2 := fun v ↦ by
    simpa [q, real_inner_self_eq_norm_sq] using
      fderiv_fderiv_norm_sq_apply (E := EuclideanSpace ℝ (Fin n)) x v v
  let g : EuclideanSpace ℝ (Fin n) → ℝ := (c / 2) • q - f
  have hg_cd : ContDiffAt ℝ 2 g x := (hq.const_smul (c / 2)).sub hf
  have hneg : ∀ v : EuclideanSpace ℝ (Fin n), fderiv ℝ (fderiv ℝ g) x v v ≤ 0 := fun v ↦ by
    have hev : fderiv ℝ g =ᶠ[𝓝 x] fun y ↦ (c / 2) • fderiv ℝ q y - fderiv ℝ f y := by
      filter_upwards [hq.eventually (by norm_num), hf.eventually (by norm_num)] with y hqy hfy
      exact (((hqy.differentiableAt two_ne_zero).hasFDerivAt.const_smul (c / 2)).sub
        (hfy.differentiableAt two_ne_zero).hasFDerivAt).fderiv
    rw [hev.fderiv_eq (𝕜 := ℝ)]
    have h1 := (((hq.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
      |>.const_smul (c / 2)).sub
      ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    change ((fderiv ℝ ((c / 2) • fderiv ℝ q - fderiv ℝ f) x) v) v ≤ 0
    rw [h1.fderiv, sub_apply, sub_apply, smul_apply, smul_apply, smul_eq_mul, hq_d2 v]
    linarith only [hlo v]
  have hnp := sum_mul_fderiv_fderiv_nonpos hA hg_cd hneg
  have hg_eq : g = (fun y ↦ -f y) + (c / 2) • q := by ext y; simp [g]; ring
  have htot := sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := A) hf.neg hq (c / 2) 0
  have hneg_eq := sum_mul_fderiv_fderiv_add_fderiv_neg A f x 0
  have hnq := sum_mul_fderiv_fderiv_add_fderiv_norm_sq (A := A) (x := x) (v := 0)
  simp only [map_zero, add_zero] at htot hneg_eq hnq
  have hlin_sum : ∑ i : Fin n, ∑ j : Fin n, A i j *
      fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      c * A.trace -
        ∑ i : Fin n, ∑ j : Fin n, A i j *
          fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [hg_eq]
    have hq_norm : ∑ i : Fin n, ∑ j : Fin n, A i j *
        fderiv ℝ (fderiv ℝ q) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        2 * A.trace := by simpa [q] using hnq
    have hnf : (fun y ↦ -f y) = -f := rfl
    rw [htot, hq_norm, hnf, hneg_eq]; ring
  linarith only [hnp, hlin_sum]

/-- Two-sided trace bound `|∑ A_{ij} ∂_{ij} f(x)| ≤ M * A.trace` from `|D²f(x)(v, v)| ≤ M ‖v‖²`. -/
lemma abs_sum_mul_fderiv_fderiv_le_trace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ A.toQuadraticForm' ξ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hf : ContDiffAt ℝ 2 f x)
    (hbdd : ∀ v : EuclideanSpace ℝ (Fin n), |fderiv ℝ (fderiv ℝ f) x v v| ≤ M * ‖v‖ ^ 2) :
    |∑ i : Fin n, ∑ j : Fin n, A i j *
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      M * A.trace := by
  have hlo : (-M) * A.trace ≤ ∑ i : Fin n, ∑ j : Fin n, A i j *
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    trace_mul_le_sum_mul_fderiv_fderiv hA hf fun v ↦ by
      have := (abs_le.1 (hbdd v)).1; linarith only [this]
  have hhi : (-M) * A.trace ≤ ∑ i : Fin n, ∑ j : Fin n, A i j *
      fderiv ℝ (fderiv ℝ (-f)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    trace_mul_le_sum_mul_fderiv_fderiv hA hf.neg fun v ↦ by
      have hneg_d2 : fderiv ℝ (fderiv ℝ (-f)) x v v = -(fderiv ℝ (fderiv ℝ f) x v v) := by
        have hev : fderiv ℝ (-f) =ᶠ[𝓝 x] fun y ↦ -(fderiv ℝ f y) := by
          filter_upwards [hf.eventually (by norm_num)] with y hy
          exact (hy.differentiableAt two_ne_zero).hasFDerivAt.neg.fderiv
        rw [hev.fderiv_eq (𝕜 := ℝ)]
        have h1 := ((hf.fderiv_right (m := 1) le_rfl).differentiableAt
          one_ne_zero).hasFDerivAt.fun_neg
        rw [h1.fderiv]; rfl
      rw [hneg_d2]
      have := (abs_le.1 (hbdd v)).2; linarith only [this]
  have hneg_eq : ∑ i : Fin n, ∑ j : Fin n, A i j *
      fderiv ℝ (fderiv ℝ (-f)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      -(∑ i : Fin n, ∑ j : Fin n, A i j *
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    simpa only [map_zero, add_zero] using sum_mul_fderiv_fderiv_add_fderiv_neg A f x 0
  rw [hneg_eq] at hhi
  rw [abs_le]
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Product rule for the second Fréchet derivative of `y ↦ α y * g y` where `α` is continuous
linear (`D²α = 0`). -/
lemma fderiv_fderiv_clm_mul {n : ℕ} (α : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : ContDiffAt ℝ 2 g x) (v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ fun y ↦ α y * g y) x v w =
      fderiv ℝ g x v * α w + α v * fderiv ℝ g x w +
        α x * fderiv ℝ (fderiv ℝ g) x v w := by
  have hev : fderiv ℝ (fun y ↦ α y * g y) =ᶠ[𝓝 x]
      fun y ↦ g y • α + α y • fderiv ℝ g y := by
    filter_upwards [hg.eventually (by norm_num)] with y hy
    have hmul := α.hasFDerivAt.mul (hy.differentiableAt two_ne_zero).hasFDerivAt
    refine (hmul.congr_fderiv ?_).fderiv
    ext z; simp [add_apply, smul_apply, smul_eq_mul]; ring
  rw [hev.fderiv_eq (𝕜 := ℝ)]
  have hg_d1 : DifferentiableAt ℝ g x := hg.differentiableAt two_ne_zero
  have hg_d2 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun y ↦ g y • α) ((fderiv ℝ g x).smulRight α) x :=
    hg_d1.hasFDerivAt.smul_const α
  have h2 : HasFDerivAt (fun y ↦ α y • fderiv ℝ g y)
      (α.smulRight (fderiv ℝ g x) + α x • fderiv ℝ (fderiv ℝ g) x) x := by
    have h := α.hasFDerivAt.smul hg_d2.hasFDerivAt
    refine h.congr_fderiv ?_
    ext z u; simp [add_apply, smul_apply, smul_eq_mul]; ring
  rw [(h1.fun_add h2).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  ring

/-- Cancellation of cross terms in `L(α · ∂_{e₀} u)(x)`: when `α e₀ = 0`, the linearized
Monge–Ampère operator satisfies `L(α · ∂_{e₀} u)(x) = α(x) · ∂_{e₀}(log g)(x)`. -/
lemma sum_mul_inv_hessian_clm_mul_deriv {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 3 u Ω) (hg_cd : ContDiffOn ℝ 1 g Ω)
    (hg_pos : ∀ x ∈ Ω, 0 < g x) (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    (α : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hα0 : α (EuclideanSpace.single ⟨0, hn⟩ 1) = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    ∑ i : Fin n, ∑ j : Fin n,
      (mongeAmpereHessian u x)⁻¹ i j *
        fderiv ℝ (fderiv ℝ fun y ↦ α y * fderiv ℝ u y e₀) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      α x * fderiv ℝ (fun y ↦ Real.log (g y)) x e₀ := by
  intro e₀
  let i₀ : Fin n := ⟨0, hn⟩
  let u0 : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ fderiv ℝ u y e₀
  have hu1 : ContDiffOn ℝ 2 (fderiv ℝ u) Ω := hu_cd.fderiv_of_isOpen (m := 2) hΩ (by norm_num)
  have hu0_at : ContDiffAt ℝ 2 u0 x :=
    (ContinuousLinearMap.apply ℝ ℝ e₀).contDiff.contDiffAt.comp x
      (hu1.contDiffAt (hΩ.mem_nhds hx))
  have hA_symm : (mongeAmpereHessian u x).IsSymm :=
    mongeAmpereHessian_isSymm ((hu_cd.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hx))
  have hdet_ne : (mongeAmpereHessian u x).det ≠ 0 := by
    rw [det_mongeAmpereHessian, hdet x hx]; exact (hg_pos x hx).ne'
  have hAinv_symm : ((mongeAmpereHessian u x)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hA_symm.eq]
  have hmul_id : (mongeAmpereHessian u x)⁻¹ * mongeAmpereHessian u x = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet_ne)
  have hu0_d1 : ∀ k : Fin n, fderiv ℝ u0 x (EuclideanSpace.single k 1) =
      mongeAmpereHessian u x k i₀ := fun k ↦ by
    have hdiff := ((hu1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ e₀).hasFDerivAt).comp x hdiff
    change (fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ e₀) ∘ fderiv ℝ u) x)
      (EuclideanSpace.single k 1) = mongeAmpereHessian u x k i₀
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      mongeAmpereHessian_apply]
  have hcross1 : ∑ i : Fin n, ∑ j : Fin n, (mongeAmpereHessian u x)⁻¹ i j *
      (fderiv ℝ u0 x (EuclideanSpace.single i 1) * α (EuclideanSpace.single j 1)) = 0 := by
    have hrew : ∀ i j : Fin n, (mongeAmpereHessian u x)⁻¹ i j *
        (fderiv ℝ u0 x (EuclideanSpace.single i 1) * α (EuclideanSpace.single j 1)) =
        α (EuclideanSpace.single j 1) *
          ((mongeAmpereHessian u x)⁻¹ j i * mongeAmpereHessian u x i i₀) := fun i j ↦ by
      rw [hu0_d1 i]
      have hsym : (mongeAmpereHessian u x)⁻¹ i j = (mongeAmpereHessian u x)⁻¹ j i := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hAinv_symm.eq j) i
      rw [hsym]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hrew i j, Finset.sum_comm]
    have hinner : ∀ j : Fin n,
        ∑ i : Fin n, α (EuclideanSpace.single j 1) *
          ((mongeAmpereHessian u x)⁻¹ j i * mongeAmpereHessian u x i i₀) =
        α (EuclideanSpace.single j 1) * (if j = i₀ then (1 : ℝ) else 0) := fun j ↦ by
      rw [← Finset.mul_sum]
      have hji : ∑ i : Fin n, (mongeAmpereHessian u x)⁻¹ j i * mongeAmpereHessian u x i i₀ =
          (1 : Matrix (Fin n) (Fin n) ℝ) j i₀ := by
        simpa [Matrix.mul_apply] using congr_fun (congr_fun hmul_id j) i₀
      rw [hji, Matrix.one_apply]
    rw [Finset.sum_congr rfl fun j _ ↦ hinner j, Finset.sum_eq_single i₀]
    · simp [i₀, hα0]
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hcross2 : ∑ i : Fin n, ∑ j : Fin n, (mongeAmpereHessian u x)⁻¹ i j *
      (α (EuclideanSpace.single i 1) * fderiv ℝ u0 x (EuclideanSpace.single j 1)) = 0 := by
    have hrew : ∀ i j : Fin n, (mongeAmpereHessian u x)⁻¹ i j *
        (α (EuclideanSpace.single i 1) * fderiv ℝ u0 x (EuclideanSpace.single j 1)) =
        α (EuclideanSpace.single i 1) *
          ((mongeAmpereHessian u x)⁻¹ i j * mongeAmpereHessian u x j i₀) := fun i j ↦ by
      rw [hu0_d1 j]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hrew i j]
    have hinner : ∀ i : Fin n,
        ∑ j : Fin n, α (EuclideanSpace.single i 1) *
          ((mongeAmpereHessian u x)⁻¹ i j * mongeAmpereHessian u x j i₀) =
        α (EuclideanSpace.single i 1) * (if i = i₀ then (1 : ℝ) else 0) := fun i ↦ by
      rw [← Finset.mul_sum]
      have hii : ∑ j : Fin n, (mongeAmpereHessian u x)⁻¹ i j * mongeAmpereHessian u x j i₀ =
          (1 : Matrix (Fin n) (Fin n) ℝ) i i₀ := by
        simpa [Matrix.mul_apply] using congr_fun (congr_fun hmul_id i) i₀
      rw [hii, Matrix.one_apply]
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_eq_single i₀]
    · simp [i₀, hα0]
    · intro i _ hi0; simp [hi0]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hexp : ∀ i j : Fin n, (mongeAmpereHessian u x)⁻¹ i j *
      fderiv ℝ (fderiv ℝ fun y ↦ α y * u0 y) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      (mongeAmpereHessian u x)⁻¹ i j *
        (fderiv ℝ u0 x (EuclideanSpace.single i 1) * α (EuclideanSpace.single j 1)) +
      (mongeAmpereHessian u x)⁻¹ i j *
        (α (EuclideanSpace.single i 1) * fderiv ℝ u0 x (EuclideanSpace.single j 1)) +
      α x * ((mongeAmpereHessian u x)⁻¹ i j *
        fderiv ℝ (fderiv ℝ u0) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := fun i j ↦ by
    rw [fderiv_fderiv_clm_mul α hu0_at]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hexp i j]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcross1, hcross2, zero_add, zero_add]
  congr 1
  exact mongeAmpere_first_deriv_log_det hΩ hu_cd hg_cd hg_pos hdet hx e₀

/-- Cauchy–Schwarz operator bound for a symmetric PSD bilinear form `B` satisfying
`0 ≤ B v v ≤ M * ‖v‖ ^ 2`: `|B v w| ≤ M * ‖v‖ * ‖w‖` for all `v, w`. -/
lemma psd_bilinear_abs_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hsymm : ∀ v w, B v w = B w v)
    (hpsd : ∀ v, 0 ≤ B v v) (hub : ∀ v, B v v ≤ M * ‖v‖ ^ 2) (v w : E) :
    |B v w| ≤ M * ‖v‖ * ‖w‖ := by
  have hdisc : (B v w) ^ 2 ≤ B v v * B w w := by
    have hq : ∀ t : ℝ, 0 ≤ B v v + 2 * t * B v w + t ^ 2 * B w w := fun t ↦ by
      have h := hpsd (v + t • w)
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hsymm w v] at h
      linarith only [h]
    by_cases hC : B w w = 0
    · have hlin : ∀ t : ℝ, 0 ≤ B v v + 2 * t * B v w := fun t ↦ by
        have := hq t; rw [hC, mul_zero, add_zero] at this; exact this
      have hb0 : B v w = 0 := by
        by_contra hne
        have := hlin (-(B v v + 1) / (2 * B v w))
        have hcalc : 2 * (-(B v v + 1) / (2 * B v w)) * B v w = -(B v v + 1) := by
          field_simp [hne]
        linarith only [this, hcalc]
      rw [hb0, hC, mul_zero, zero_pow two_ne_zero]
    · have hCpos : 0 < B w w := lt_of_le_of_ne (hpsd w) (Ne.symm hC)
      have hval := hq (-(B v w) / B w w)
      have hsimp : (B v v + 2 * (-(B v w) / B w w) * B v w +
          (-(B v w) / B w w) ^ 2 * B w w) * B w w =
          B v v * B w w - (B v w) ^ 2 := by
        field_simp [hCpos.ne']; ring
      have hnn := mul_nonneg hval hCpos.le
      linarith only [hnn, hsimp]
  have hsq : |B v w| ^ 2 ≤ (M * ‖v‖ * ‖w‖) ^ 2 := by
    rw [sq_abs]
    calc (B v w) ^ 2 ≤ B v v * B w w := hdisc
      _ ≤ (M * ‖v‖ ^ 2) * (M * ‖w‖ ^ 2) :=
          mul_le_mul (hub v) (hub w) (hpsd w) (by positivity)
      _ = (M * ‖v‖ * ‖w‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- Symmetric Schur-complement bound on the `(0, 0)` entry of an `n × n` symmetric matrix (`n ≥ 2`)
whose tangential block `H_τ` is bounded below by `c_* I` (`c_* > 0`), whose off-diagonal entries
satisfy `|H_{0,i}| ≤ C_m`, and whose determinant satisfies `H.det ≤ C_g` (`0 ≤ C_g`). -/
theorem det_schur_complement_bound {n : ℕ} (hn : 2 ≤ n)
    {H : Matrix (Fin n) (Fin n) ℝ} {c_star C_m C_g : ℝ}
    (hc_star : 0 < c_star) (hCm : 0 ≤ C_m) (hCg : 0 ≤ C_g)
    (hH_symm : H.IsSymm) (hdet_le : H.det ≤ C_g)
    (hmix : ∀ p : Fin n, p ≠ ⟨0, by omega⟩ → |H ⟨0, by omega⟩ p| ≤ C_m)
    (htan : ∀ w : EuclideanSpace ℝ (Fin n), w ⟨0, by omega⟩ = 0 →
      c_star * ‖w‖ ^ 2 ≤ dotProduct (WithLp.ofLp w) (H *ᵥ WithLp.ofLp w)) :
    H ⟨0, by omega⟩ ⟨0, by omega⟩ ≤
      C_g / c_star ^ (n - 1) + ((n - 1 : ℕ) : ℝ) * C_m ^ 2 / c_star := by
  have hn0 : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn0⟩
  let emb : Fin (n - 1) → Fin n := fun k ↦ ⟨k.val + 1, by omega⟩
  have hemb_ne : ∀ k : Fin (n - 1), emb k ≠ i₀ := fun k h ↦ by
    have := congr_arg Fin.val h; dsimp [emb, i₀] at this; omega
  let e : Unit ⊕ Fin (n - 1) ≃ Fin n :=
    { toFun := fun s ↦ match s with | Sum.inl _ => i₀ | Sum.inr k => emb k
      invFun := fun i ↦ if h : i.val = 0 then Sum.inl () else Sum.inr ⟨i.val - 1, by omega⟩
      left_inv := fun s ↦ by
        cases s with
        | inl u => cases u; simp [i₀]
        | inr k => simp [emb]
      right_inv := fun i ↦ by
        by_cases h : i.val = 0
        · simp [h, i₀, Fin.ext_iff]
        · simp only [h, ↓reduceDIte, emb]
          ext; dsimp; omega }
  let a : ℝ := H i₀ i₀
  let b : Fin (n - 1) → ℝ := fun k ↦ H i₀ (emb k)
  let D : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := Matrix.of fun j k ↦ H (emb j) (emb k)
  have hD_symm : D.IsSymm := by
    ext j k
    simpa [D, Matrix.transpose_apply] using congr_fun (congr_fun hH_symm.eq (emb j)) (emb k)
  have hD_coerc : ∀ x : Fin (n - 1) → ℝ, c_star * (x ⬝ᵥ x) ≤ x ⬝ᵥ (D *ᵥ x) := fun x ↦ by
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦
      if h : i.val = 0 then 0 else x ⟨i.val - 1, by omega⟩
    have hw0 : w i₀ = 0 := by simp [w, i₀]
    have hnorm_sq : ‖w‖ ^ 2 = x ⬝ᵥ x := by
      rw [EuclideanSpace.norm_sq_eq]
      have heq : ∑ i : Fin n, ‖w i‖ ^ 2 = ∑ s : Unit ⊕ Fin (n - 1), ‖w (e s)‖ ^ 2 :=
        (Equiv.sum_comp e fun i ↦ ‖w i‖ ^ 2).symm
      rw [heq, Fintype.sum_sum_type, Fintype.sum_unique]
      have h0 : ‖w (e (Sum.inl ()))‖ ^ 2 = 0 := by simp [e, hw0]
      have hk : ∀ k : Fin (n - 1), w (e (Sum.inr k)) = x k := fun k ↦ by simp [e, w, emb]
      simp only [h0, zero_add, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hk k, Real.norm_eq_abs, sq_abs, sq]
    have hquad : dotProduct (WithLp.ofLp w) (H *ᵥ WithLp.ofLp w) = x ⬝ᵥ (D *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec]
      have hw_sum : ∀ f : Fin n → ℝ, ∑ i : Fin n, f i = f i₀ + ∑ k : Fin (n - 1), f (emb k) :=
        fun f ↦ by
          have := (Equiv.sum_comp e f).symm
          rw [this, Fintype.sum_sum_type]; simp [e]
      rw [hw_sum]
      have h0 : (WithLp.ofLp w) i₀ = 0 := hw0
      rw [h0, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hwj : (WithLp.ofLp w) (emb j) = x j := by simp [w, emb]
      rw [hwj, hw_sum, h0, mul_zero, zero_add]
      refine congrArg (x j * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      have hwk : (WithLp.ofLp w) (emb k) = x k := by simp [w, emb]
      rw [hwk]; rfl
    have h := htan w hw0
    rwa [hnorm_sq, hquad] at h
  have hD_pd : D.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.2 hD_symm)
      fun x hx ↦ ?_
    have hx_pos : 0 < x ⬝ᵥ x := by
      have : ∃ k, x k ≠ 0 := by by_contra hall; push Not at hall; exact hx (funext hall)
      obtain ⟨k, hk⟩ := this
      exact lt_of_lt_of_le (mul_self_pos.2 hk)
        (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ k))
    simpa [star_trivial] using lt_of_lt_of_le (mul_pos hc_star hx_pos) (hD_coerc x)
  have hD_det_ge : c_star ^ (n - 1) ≤ D.det := by
    have hH := hD_pd.isHermitian
    rw [hH.det_eq_prod_eigenvalues]
    have heig : ∀ j : Fin (n - 1), c_star ≤ hH.eigenvalues j := fun j ↦ by
      let v : EuclideanSpace ℝ (Fin (n - 1)) := hH.eigenvectorBasis j
      have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
      have hvv : WithLp.ofLp v ⬝ᵥ WithLp.ofLp v = 1 := by
        have := EuclideanSpace.norm_sq_eq v
        rw [hv_norm, one_pow] at this
        simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using this.symm
      have hev : WithLp.ofLp v ⬝ᵥ (D *ᵥ WithLp.ofLp v) = hH.eigenvalues j := by
        change (⇑(hH.eigenvectorBasis j) ⬝ᵥ (D *ᵥ ⇑(hH.eigenvectorBasis j))) = hH.eigenvalues j
        rw [hH.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul]
        change hH.eigenvalues j * (WithLp.ofLp v ⬝ᵥ WithLp.ofLp v) = hH.eigenvalues j
        rw [hvv, mul_one]
      have hco := hD_coerc (WithLp.ofLp v)
      rwa [hvv, mul_one, hev] at hco
    have hprod : ∏ _j : Fin (n - 1), c_star ≤ ∏ j : Fin (n - 1), hH.eigenvalues j :=
      Finset.prod_le_prod₀ (fun _ _ ↦ hc_star.le) fun j _ ↦ heig j
    simpa [Finset.prod_const] using hprod
  have hD_det_pos : 0 < D.det := lt_of_lt_of_le (pow_pos hc_star (n - 1)) hD_det_ge
  have hD_mul_inv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.2 hD_det_pos.ne')
  have hD_inv_mul : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.2 hD_det_pos.ne')
  have hschur : H.det = (a - b ⬝ᵥ (D⁻¹ *ᵥ b)) * D.det := by
    let M : Matrix (Unit ⊕ Fin (n - 1)) (Unit ⊕ Fin (n - 1)) ℝ := H.submatrix e e
    have hM_det : M.det = H.det := Matrix.det_submatrix_equiv_self e H
    let A0 : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ a
    let B0 : Matrix Unit (Fin (n - 1)) ℝ := Matrix.of fun _ k ↦ b k
    let C0 : Matrix (Fin (n - 1)) Unit ℝ := Matrix.of fun j _ ↦ b j
    have hM_eq : M = Matrix.fromBlocks A0 B0 C0 D := by
      ext s t
      cases s with
      | inl _ => cases t with | inl _ => rfl | inr _ => rfl
      | inr j => cases t with
        | inl _ =>
          change H (emb j) i₀ = H i₀ (emb j)
          exact congr_fun (congr_fun hH_symm.eq i₀) (emb j)
        | inr _ => rfl
    let U : Matrix (Unit ⊕ Fin (n - 1)) (Unit ⊕ Fin (n - 1)) ℝ :=
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (-(B0 * D⁻¹)) 0
        (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)
    have hU_det : U.det = 1 := by simp [U]
    have hUM : U * M = Matrix.fromBlocks (A0 - B0 * D⁻¹ * C0) 0 C0 D := by
      rw [hM_eq, Matrix.fromBlocks_multiply]
      congr 1
      · simp [sub_eq_add_neg, Matrix.mul_assoc]
      · simp [Matrix.mul_assoc, hD_inv_mul]
      · simp
      · simp
    have hUM_det : (U * M).det = (a - b ⬝ᵥ (D⁻¹ *ᵥ b)) * D.det := by
      rw [hUM, Matrix.det_fromBlocks_zero₁₂]
      have h11 : (A0 - B0 * D⁻¹ * C0).det = a - b ⬝ᵥ (D⁻¹ *ᵥ b) := by
        rw [Matrix.det_unique]
        change a - (B0 * D⁻¹ * C0) () () = a - b ⬝ᵥ (D⁻¹ *ᵥ b)
        congr 1
        simp only [Matrix.mul_apply, Matrix.of_apply, dotProduct, Matrix.mulVec, B0, C0,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h11]
    calc H.det = M.det := hM_det.symm
      _ = U.det * M.det := by rw [hU_det, one_mul]
      _ = (U * M).det := (Matrix.det_mul U M).symm
      _ = (a - b ⬝ᵥ (D⁻¹ *ᵥ b)) * D.det := hUM_det
  have hquad_bd : b ⬝ᵥ (D⁻¹ *ᵥ b) ≤ c_star⁻¹ * (b ⬝ᵥ b) := by
    let y : Fin (n - 1) → ℝ := D⁻¹ *ᵥ b
    have hDy : D *ᵥ y = b := by
      dsimp [y]; rw [Matrix.mulVec_mulVec, hD_mul_inv, Matrix.one_mulVec]
    have hco : c_star * (y ⬝ᵥ y) ≤ y ⬝ᵥ b := by have := hD_coerc y; rwa [hDy] at this
    have ham : 2 * (y ⬝ᵥ b) ≤ c_star * (y ⬝ᵥ y) + c_star⁻¹ * (b ⬝ᵥ b) := by
      have hsum : 0 ≤ ∑ k : Fin (n - 1), (c_star * y k - b k) ^ 2 / c_star :=
        Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) hc_star.le
      have hexp : ∑ k : Fin (n - 1), (c_star * y k - b k) ^ 2 / c_star =
          c_star * (y ⬝ᵥ y) - 2 * (y ⬝ᵥ b) + c_star⁻¹ * (b ⬝ᵥ b) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        field_simp [hc_star.ne']; ring
      linarith only [hsum, hexp]
    have hyb : y ⬝ᵥ b = b ⬝ᵥ y := dotProduct_comm y b
    linarith only [hco, ham, hyb]
  have hbb_le : b ⬝ᵥ b ≤ ((n - 1 : ℕ) : ℝ) * C_m ^ 2 := by
    calc b ⬝ᵥ b = ∑ k : Fin (n - 1), (b k) ^ 2 := by
          simp only [dotProduct]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ _k : Fin (n - 1), C_m ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have h1 : |b k| ≤ C_m := hmix (emb k) (hemb_ne k)
          nlinarith only [h1, hCm, abs_nonneg (b k), sq_abs (b k)]
      _ = ((n - 1 : ℕ) : ℝ) * C_m ^ 2 := by simp [Finset.sum_const]
  have hschur_le : a - b ⬝ᵥ (D⁻¹ *ᵥ b) ≤ C_g / c_star ^ (n - 1) := by
    have h1 : (a - b ⬝ᵥ (D⁻¹ *ᵥ b)) * D.det ≤ C_g := by rw [← hschur]; exact hdet_le
    exact ((le_div_iff₀ hD_det_pos).2 h1).trans
      (div_le_div_of_nonneg_left hCg (pow_pos hc_star (n - 1)) hD_det_ge)
  calc a = (a - b ⬝ᵥ (D⁻¹ *ᵥ b)) + b ⬝ᵥ (D⁻¹ *ᵥ b) := by ring
    _ ≤ C_g / c_star ^ (n - 1) + c_star⁻¹ * (b ⬝ᵥ b) := add_le_add hschur_le hquad_bd
    _ ≤ C_g / c_star ^ (n - 1) + c_star⁻¹ * (((n - 1 : ℕ) : ℝ) * C_m ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hbb_le (inv_nonneg.2 hc_star.le))
    _ = C_g / c_star ^ (n - 1) + ((n - 1 : ℕ) : ℝ) * C_m ^ 2 / c_star := by ring

end MatrixAndOperator

section BoundaryMixed

/-- Quadratic boundary estimate on `Dρ(y)(e_p + α(y) e₀)` for the tangential linear form
`α(y) = D²ρ(0)(e_p, y - y₀ e₀)` along `frontier Ω`. -/
private lemma normalized_boundary_drho_tangential_le {n : ℕ} (hn : 2 ≤ n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {M_ρ : ℝ}
    (hΩ_conv : Convex ℝ Ω) (hW_open : IsOpen W) (hW_cl : closure Ω ⊆ W)
    (hρ_cd : ContDiffOn ℝ 4 ρ W) (h0_fr : (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier Ω)
    (hgrad0 : ∀ v, fderiv ℝ ρ 0 v = -v ⟨0, by omega⟩)
    (hρ_bdd : ∀ m ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ)
    (hM_ρ_nn : 0 ≤ M_ρ)
    (hy0_nn : ∀ y ∈ frontier Ω, 0 ≤ y ⟨0, by omega⟩)
    (hy0_le : ∀ y ∈ frontier Ω, y ⟨0, by omega⟩ ≤ (M_ρ / 2) * ‖y‖ ^ 2)
    (p : Fin n) (hp : p ≠ ⟨0, by omega⟩) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
    let e_p : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single p 1
    let P_τ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      ContinuousLinearMap.id ℝ _ - (EuclideanSpace.proj (𝕜 := ℝ) i₀).smulRight e₀
    let α : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := (fderiv ℝ (fderiv ℝ ρ) 0 e_p).comp P_τ
    α e₀ = 0 ∧ (∀ y, |α y| ≤ M_ρ * ‖y‖) ∧
      ∀ y ∈ frontier Ω,
        |fderiv ℝ ρ y (e_p + α y • e₀)| ≤ (M_ρ / 2 + (3 / 2) * M_ρ ^ 2) * ‖y‖ ^ 2 := by
  have hn0 : 0 < n := by omega
  intro i₀ e₀ e_p P_τ α
  have h0_cl : (0 : EuclideanSpace ℝ (Fin n)) ∈ closure Ω := frontier_subset_closure h0_fr
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hep_norm : ‖e_p‖ = 1 := by simp [e_p]
  have hP_e0 : P_τ e₀ = 0 := by
    ext k; dsimp [P_τ, e₀]
    by_cases hk : k = i₀
    · subst hk; simp [EuclideanSpace.proj]
    · simp [EuclideanSpace.proj]
  have hα_e0 : α e₀ = 0 := by
    dsimp [α]; rw [hP_e0, map_zero]
  have hP_norm : ∀ y : EuclideanSpace ℝ (Fin n), ‖P_τ y‖ ≤ ‖y‖ := fun y ↦ by
    have hsq : ‖P_τ y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hk : k = i₀
      · subst hk
        have hz : P_τ y i₀ = 0 := by simp [P_τ, e₀, EuclideanSpace.proj]
        rw [hz, norm_zero, zero_pow two_ne_zero]
        positivity
      · simp [P_τ, e₀, hk]
    exact le_of_sq_le_sq hsq (norm_nonneg y)
  have hρ_cl_bdd : ∀ m ≤ 4, ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ := fun m hm x hx ↦ by
    have hm' : (m : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hm
    have hcont : ContinuousOn (fun z ↦ ‖iteratedFDeriv ℝ m ρ z‖) (closure Ω) :=
      ((hρ_cd.continuousOn_iteratedFDerivWithin hm'
        hW_open.uniqueDiffOn).congr fun z hz ↦
          (iteratedFDerivWithin_of_isOpen m hW_open hz).symm).norm.mono hW_cl
    obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.1 hx
    refine le_of_tendsto ((hcont x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim, Eventually.of_forall fun k ↦ subset_closure (hseq k)⟩))
      (Eventually.of_forall fun k ↦ hρ_bdd m hm (seq k) (hseq k))
  have hα_bd : ∀ y : EuclideanSpace ℝ (Fin n), |α y| ≤ M_ρ * ‖y‖ := fun y ↦
    calc |α y| = |fderiv ℝ (fderiv ℝ ρ) 0 e_p (P_τ y)| := rfl
      _ ≤ ‖iteratedFDeriv ℝ 2 ρ 0‖ * ‖e_p‖ * ‖P_τ y‖ := abs_fderiv_fderiv_le
      _ ≤ M_ρ * 1 * ‖y‖ := by
          rw [hep_norm]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hρ_cl_bdd 2 (by norm_num) 0 h0_cl)
            zero_le_one) (hP_norm y) (norm_nonneg _) (by positivity)
      _ = M_ρ * ‖y‖ := by ring
  refine ⟨hα_e0, hα_bd, fun y hy ↦ ?_⟩
  have hy_cl : y ∈ closure Ω := frontier_subset_closure hy
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ closure Ω := fun t ht ↦ by
    have : t • y = (1 - t) • (0 : EuclideanSpace ℝ (Fin n)) + t • y := by simp
    rw [this]; exact hΩ_conv.closure h0_cl hy_cl (sub_nonneg.2 ht.2) ht.1 (by ring)
  have hρ1 : ContDiffOn ℝ 3 (fderiv ℝ ρ) W := hρ_cd.fderiv_of_isOpen (m := 3) hW_open (by norm_num)
  have hρ2 : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ ρ)) W :=
    hρ1.fderiv_of_isOpen (m := 2) hW_open (by norm_num)
  -- Second-order Taylor for `t ↦ fderiv ℝ ρ (t • y) e_p`.
  have hrem_p : |fderiv ℝ ρ y e_p - fderiv ℝ (fderiv ℝ ρ) 0 y e_p| ≤ (M_ρ / 2) * ‖y‖ ^ 2 := by
    let f0 : ℝ → ℝ := fun t ↦ fderiv ℝ ρ (t • y) e_p
    let f1 : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ ρ) (t • y) y e_p
    let f2 : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ ρ)) (t • y) y y e_p
    have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s • y) y t := fun t ↦ by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const y
    have hd0 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f0 (f1 t) t := fun t ht ↦ by
      have hmem : t • y ∈ W := hW_cl (hseg t ht)
      have h1 :=
        ((hρ1.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt (by norm_num)).hasFDerivAt
      exact ((ContinuousLinearMap.apply ℝ ℝ e_p).hasFDerivAt.comp (t • y) h1).comp_hasDerivAt
        t (hγ t)
    have hd1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f1 (f2 t) t := fun t ht ↦ by
      have hmem : t • y ∈ W := hW_cl (hseg t ht)
      have h1 :=
        ((hρ2.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt (by norm_num)).hasFDerivAt
      let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ e_p).comp (ContinuousLinearMap.apply ℝ _ y)
      exact (ev.hasFDerivAt.comp (t • y) h1).comp_hasDerivAt t (hγ t)
    obtain ⟨θ, hθ, htay⟩ := exists_taylor2_on_Icc
      (fun t ht ↦ (hd0 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd1 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd0 t (Ioo_subset_Icc_self ht))
      (fun t ht ↦ hd1 t (Ioo_subset_Icc_self ht))
    have hf00 : f0 0 = 0 := by
      dsimp [f0]; rw [zero_smul, hgrad0 e_p]; simp [e_p, hp.symm]
    have hf01 : f0 1 = fderiv ℝ ρ y e_p := by simp [f0]
    have hf10 : f1 0 = fderiv ℝ (fderiv ℝ ρ) 0 y e_p := by simp [f1]
    rw [hf01, hf00, hf10, zero_add] at htay
    have hdiff : fderiv ℝ ρ y e_p - fderiv ℝ (fderiv ℝ ρ) 0 y e_p = (1 / 2) * f2 θ := by
      linarith only [htay]
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hθ_cl : θ • y ∈ closure Ω := hseg θ (Ioo_subset_Icc_self hθ)
    calc (1 / 2) * |f2 θ|
        ≤ (1 / 2) * (‖iteratedFDeriv ℝ 3 ρ (θ • y)‖ * ‖y‖ * ‖y‖ * ‖e_p‖) :=
            mul_le_mul_of_nonneg_left abs_fderiv_fderiv_fderiv_le (by norm_num)
      _ ≤ (1 / 2) * (M_ρ * ‖y‖ * ‖y‖ * 1) := by
            rw [hep_norm]
            have h3 := hρ_cl_bdd 3 (by norm_num) (θ • y) hθ_cl
            gcongr
      _ = (M_ρ / 2) * ‖y‖ ^ 2 := by ring
  -- First-order MVT for `t ↦ fderiv ℝ ρ (t • y) e₀`.
  have hrem_0 : |1 + fderiv ℝ ρ y e₀| ≤ M_ρ * ‖y‖ := by
    let g0 : ℝ → ℝ := fun t ↦ fderiv ℝ ρ (t • y) e₀
    let g1 : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ ρ) (t • y) y e₀
    have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s • y) y t := fun t ↦ by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const y
    have hd0 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g0 (g1 t) t := fun t ht ↦ by
      have hmem : t • y ∈ W := hW_cl (hseg t ht)
      have h1 :=
        ((hρ1.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt (by norm_num)).hasFDerivAt
      exact ((ContinuousLinearMap.apply ℝ ℝ e₀).hasFDerivAt.comp (t • y) h1).comp_hasDerivAt
        t (hγ t)
    obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope g0 g1 zero_lt_one
      (fun t ht ↦ (hd0 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd0 t (Ioo_subset_Icc_self ht))
    have hg00 : g0 0 = -1 := by dsimp [g0]; rw [zero_smul, hgrad0 e₀]; simp [e₀, i₀]
    have hg01 : g0 1 = fderiv ℝ ρ y e₀ := by simp [g0]
    rw [hg01, hg00, sub_zero, div_one, sub_neg_eq_add] at hslope
    have heq : 1 + fderiv ℝ ρ y e₀ = g1 θ := by linarith only [hslope]
    rw [heq]
    have hθ_cl : θ • y ∈ closure Ω := hseg θ (Ioo_subset_Icc_self hθ)
    calc |g1 θ| ≤ ‖iteratedFDeriv ℝ 2 ρ (θ • y)‖ * ‖y‖ * ‖e₀‖ := abs_fderiv_fderiv_le
      _ ≤ M_ρ * ‖y‖ * 1 := by
          rw [he0_norm]
          have h2 := hρ_cl_bdd 2 (by norm_num) (θ • y) hθ_cl
          gcongr
      _ = M_ρ * ‖y‖ := by ring
  have hsymm0 : fderiv ℝ (fderiv ℝ ρ) 0 y e_p = fderiv ℝ (fderiv ℝ ρ) 0 e_p y :=
    ((hρ_cd.of_le (show (2 : WithTop ℕ∞) ≤ 4 by norm_num)).contDiffAt
      (hW_open.mem_nhds (hW_cl h0_cl))).isSymmSndFDerivAt (by norm_num) |>.eq y e_p
  have hy_split : y = y i₀ • e₀ + P_τ y := by
    ext k; dsimp [P_τ, e₀]
    by_cases hk : k = i₀ <;> simp [EuclideanSpace.proj, hk]
  have hD2_split : fderiv ℝ (fderiv ℝ ρ) 0 y e_p =
      y i₀ * fderiv ℝ (fderiv ℝ ρ) 0 e_p e₀ + α y := by
    rw [hsymm0]
    conv_lhs => rw [hy_split]
    rw [map_add, map_smul, smul_eq_mul]; rfl
  have hexp : fderiv ℝ ρ y (e_p + α y • e₀) =
      (fderiv ℝ ρ y e_p - fderiv ℝ (fderiv ℝ ρ) 0 y e_p) +
        y i₀ * fderiv ℝ (fderiv ℝ ρ) 0 e_p e₀ + α y * (1 + fderiv ℝ ρ y e₀) := by
    rw [map_add, map_smul, smul_eq_mul, hD2_split]; ring
  rw [hexp]
  have ht2 : |y i₀ * fderiv ℝ (fderiv ℝ ρ) 0 e_p e₀| ≤ (M_ρ ^ 2 / 2) * ‖y‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (hy0_nn y hy)]
    have hD : |fderiv ℝ (fderiv ℝ ρ) 0 e_p e₀| ≤ M_ρ :=
      calc |fderiv ℝ (fderiv ℝ ρ) 0 e_p e₀|
          ≤ ‖iteratedFDeriv ℝ 2 ρ 0‖ * ‖e_p‖ * ‖e₀‖ := abs_fderiv_fderiv_le
        _ ≤ M_ρ * 1 * 1 := by
            rw [hep_norm, he0_norm]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hρ_cl_bdd 2 (by norm_num) 0 h0_cl) zero_le_one)
              zero_le_one
        _ = M_ρ := by ring
    calc y i₀ * |fderiv ℝ (fderiv ℝ ρ) 0 e_p e₀|
        ≤ ((M_ρ / 2) * ‖y‖ ^ 2) * M_ρ :=
            mul_le_mul (hy0_le y hy) hD (abs_nonneg _) (by positivity)
      _ = (M_ρ ^ 2 / 2) * ‖y‖ ^ 2 := by ring
  have ht3 : |α y * (1 + fderiv ℝ ρ y e₀)| ≤ M_ρ ^ 2 * ‖y‖ ^ 2 := by
    rw [abs_mul]
    calc |α y| * |1 + fderiv ℝ ρ y e₀|
        ≤ (M_ρ * ‖y‖) * (M_ρ * ‖y‖) := mul_le_mul (hα_bd y) hrem_0 (abs_nonneg _) (by positivity)
      _ = M_ρ ^ 2 * ‖y‖ ^ 2 := by ring
  calc |(fderiv ℝ ρ y e_p - fderiv ℝ (fderiv ℝ ρ) 0 y e_p) +
          y i₀ * fderiv ℝ (fderiv ℝ ρ) 0 e_p e₀ + α y * (1 + fderiv ℝ ρ y e₀)|
      ≤ |(fderiv ℝ ρ y e_p - fderiv ℝ (fderiv ℝ ρ) 0 y e_p) +
          y i₀ * fderiv ℝ (fderiv ℝ ρ) 0 e_p e₀| + |α y * (1 + fderiv ℝ ρ y e₀)| := abs_add_le _ _
    _ ≤ |fderiv ℝ ρ y e_p - fderiv ℝ (fderiv ℝ ρ) 0 y e_p| +
          |y i₀ * fderiv ℝ (fderiv ℝ ρ) 0 e_p e₀| + |α y * (1 + fderiv ℝ ρ y e₀)| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (M_ρ / 2) * ‖y‖ ^ 2 + (M_ρ ^ 2 / 2) * ‖y‖ ^ 2 + M_ρ ^ 2 * ‖y‖ ^ 2 :=
        add_le_add (add_le_add hrem_p ht2) ht3
    _ = (M_ρ / 2 + (3 / 2) * M_ρ ^ 2) * ‖y‖ ^ 2 := by ring

/-- Maximum-principle barrier for mixed tangential derivatives: if `|Wp y| ≤ A₂ ‖y‖²` on
`frontier Ω` and `|L(Wp)(x)| ≤ K_W tr(A⁻¹)` in `Ω`, then `|Wp y| ≤ -A₁ ρ y + A₂ ‖y‖²` on
`closure Ω` for `A₁ = (K_W + 2 A₂ + 1) / c_ρ`. -/
private lemma mixed_barrier_max_principle {n : ℕ} (hn : 0 < n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ u Wp : EuclideanSpace ℝ (Fin n) → ℝ}
    {c_ρ A₂ K_W : ℝ} (hc_ρ : 0 < c_ρ) (hA₂ : 0 ≤ A₂) (hKW : 0 ≤ K_W)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hW_open : IsOpen W) (hW_cl : closure Ω ⊆ W) (hρ_cd : ContDiffOn ℝ 2 ρ W)
    (hfr_ρ : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_lo : ∀ x ∈ Ω, ∀ v, c_ρ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ ρ) x v v)
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hdet_pos : ∀ x ∈ Ω, 0 < mongeAmpereDet u x)
    (hWp_cont : ContinuousOn Wp (closure Ω)) (hWp_cd : ContDiffOn ℝ 2 Wp Ω)
    (hWp_fr : ∀ y ∈ frontier Ω, |Wp y| ≤ A₂ * ‖y‖ ^ 2)
    (hLWp : ∀ x ∈ Ω, |∑ i : Fin n, ∑ j : Fin n, (mongeAmpereHessian u x)⁻¹ i j *
      fderiv ℝ (fderiv ℝ Wp) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      K_W * (mongeAmpereHessian u x)⁻¹.trace) :
    let A₁ : ℝ := (K_W + 2 * A₂ + 1) / c_ρ
    ∀ y ∈ closure Ω, |Wp y| ≤ -A₁ * ρ y + A₂ * ‖y‖ ^ 2 := by
  intro A₁
  have hA₁_pos : 0 < A₁ := div_pos (by linarith only [hKW, hA₂]) hc_ρ
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ 2
  have hsign : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ∀ y ∈ closure Ω, s * Wp y ≤ -A₁ * ρ y + A₂ * ‖y‖ ^ 2 := fun s hs y hy ↦ by
    let F : EuclideanSpace ℝ (Fin n) → ℝ := s • Wp + A₁ • ρ - A₂ • q
    have hF_cont : ContinuousOn F (closure Ω) :=
      ((hWp_cont.const_smul s).add ((hρ_cd.continuousOn.mono hW_cl).const_smul A₁)).sub
        ((continuous_norm.pow 2).continuousOn.const_smul A₂)
    obtain ⟨x₀, hx₀_cl, hx₀_max⟩ := hΩ_bdd.isCompact_closure.exists_isMaxOn ⟨y, hy⟩ hF_cont
    have hx₀_fr : x₀ ∈ frontier Ω := by
      have hcl_eq : closure Ω = Ω ∪ frontier Ω := by
        rw [frontier, hΩ_open.interior_eq, union_sdiff_cancel subset_closure]
      rw [hcl_eq] at hx₀_cl
      refine hx₀_cl.resolve_left fun hx₀_Ω ↦ ?_
      have hloc : IsLocalMax F x₀ := by
        filter_upwards [hΩ_open.mem_nhds hx₀_Ω] with z hz
        exact hx₀_max (subset_closure hz)
      have hWp_at : ContDiffAt ℝ 2 Wp x₀ := hWp_cd.contDiffAt (hΩ_open.mem_nhds hx₀_Ω)
      have hρ_at : ContDiffAt ℝ 2 ρ x₀ :=
        hρ_cd.contDiffAt (hW_open.mem_nhds (hW_cl (subset_closure hx₀_Ω)))
      have hq_at : ContDiffAt ℝ 2 q x₀ := (contDiff_norm_sq ℝ).contDiffAt.of_le le_top
      have hF_at : ContDiffAt ℝ 2 F x₀ :=
        ((hWp_at.const_smul s).add (hρ_at.const_smul A₁)).sub (hq_at.const_smul A₂)
      have hA_pd : (mongeAmpereHessian u x₀).PosDef := by
        have hpsd := mongeAmpereHessian_posSemidef_of_convexOn hΩ_open hu_conv hu_cd hx₀_Ω
        have hne : (mongeAmpereHessian u x₀).det ≠ 0 := by
          rw [det_mongeAmpereHessian]; exact (hdet_pos x₀ hx₀_Ω).ne'
        exact hpsd.posDef_iff_det_ne_zero.2 hne
      let A : Matrix (Fin n) (Fin n) ℝ := (mongeAmpereHessian u x₀)⁻¹
      have hA_nn : ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ A.toQuadraticForm' ξ := fun ξ ↦ by
        rw [Matrix.toQuadraticForm'_apply]
        simpa [star_trivial] using
          (Matrix.posSemidef_iff_dotProduct_mulVec.1 hA_pd.inv.posSemidef).2 (WithLp.ofLp ξ)
      have htr_pos : 0 < A.trace := by
        have h1 := card_mul_det_rpow_le_trace_inv hn hA_pd
        have hdetp : 0 < (mongeAmpereHessian u x₀).det := by
          rw [det_mongeAmpereHessian]; exact hdet_pos x₀ hx₀_Ω
        have hpos : 0 < (n : ℝ) * (mongeAmpereHessian u x₀).det ^ (-((n : ℝ)⁻¹)) :=
          mul_pos (Nat.cast_pos.2 hn) (Real.rpow_pos_of_pos hdetp _)
        exact lt_of_lt_of_le hpos h1
      have hLF : ∑ i : Fin n, ∑ j : Fin n, A i j *
          fderiv ℝ (fderiv ℝ F) x₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          s * (∑ i : Fin n, ∑ j : Fin n, A i j *
            fderiv ℝ (fderiv ℝ Wp) x₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          A₁ * (∑ i : Fin n, ∑ j : Fin n, A i j *
            fderiv ℝ (fderiv ℝ ρ) x₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
          A₂ * (2 * A.trace) := by
        let g1 : EuclideanSpace ℝ (Fin n) → ℝ := s • Wp
        let g2 : EuclideanSpace ℝ (Fin n) → ℝ := g1 + A₁ • ρ
        have hg1_at : ContDiffAt ℝ 2 g1 x₀ := hWp_at.const_smul s
        have hg2_at : ContDiffAt ℝ 2 g2 x₀ := hg1_at.add (hρ_at.const_smul A₁)
        have hF_eq : F = g2 + (-A₂) • q := by
          ext z; simp [F, g2, g1, sub_eq_add_neg]
        rw [hF_eq]
        have h1 := sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := A) hg2_at hq_at (-A₂) 0
        have h2 := sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := A) hg1_at hρ_at A₁ 0
        have h3 := sum_mul_fderiv_fderiv_const_mul A Wp s x₀
        have h4 := sum_mul_fderiv_fderiv_add_fderiv_norm_sq (A := A) (x := x₀) (v := 0)
        simp only [map_zero, add_zero] at h1 h2 h4
        have hg2_def : g2 = g1 + A₁ • ρ := rfl
        have hg1_def : g1 = fun y ↦ s * Wp y := rfl
        rw [h1, hg2_def, h2, hg1_def, h3, show ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ q) x₀
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 2 * A.trace from by
          simpa [q] using h4]
        ring
      have hsL : -K_W * A.trace ≤ s * (∑ i : Fin n, ∑ j : Fin n, A i j *
          fderiv ℝ (fderiv ℝ Wp) x₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
        have h := abs_le.1 (hLWp x₀ hx₀_Ω)
        rcases hs with rfl | rfl <;> linarith only [h.1, h.2]
      have hLρ : c_ρ * A.trace ≤ ∑ i : Fin n, ∑ j : Fin n, A i j *
          fderiv ℝ (fderiv ℝ ρ) x₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
        trace_mul_le_sum_mul_fderiv_fderiv hA_nn hρ_at (hρ_lo x₀ hx₀_Ω)
      have hA1ρ : (K_W + 2 * A₂ + 1) * A.trace ≤ A₁ * (∑ i : Fin n, ∑ j : Fin n, A i j *
          fderiv ℝ (fderiv ℝ ρ) x₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
        calc (K_W + 2 * A₂ + 1) * A.trace = A₁ * (c_ρ * A.trace) := by
              dsimp [A₁]; field_simp [hc_ρ.ne']
          _ ≤ A₁ * (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ ρ) x₀
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
              mul_le_mul_of_nonneg_left hLρ hA₁_pos.le
      have hpos : 0 < ∑ i : Fin n, ∑ j : Fin n, A i j *
          fderiv ℝ (fderiv ℝ F) x₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ F x₀ 0 := by
        rw [map_zero, add_zero, hLF]
        linarith only [hsL, hA1ρ, htr_pos]
      exact not_isLocalMax_of_sum_mul_fderiv_fderiv_add_fderiv_pos hA_nn hF_at hpos hloc
    have hFx : F y ≤ F x₀ := hx₀_max hy
    have hFx0 : F x₀ ≤ 0 := by
      change s * Wp x₀ + A₁ * ρ x₀ - A₂ * ‖x₀‖ ^ 2 ≤ 0
      rw [hfr_ρ x₀ hx₀_fr, mul_zero, add_zero]
      have h := abs_le.1 (hWp_fr x₀ hx₀_fr)
      rcases hs with rfl | rfl <;> linarith only [h.1, h.2]
    have hFy : s * Wp y + A₁ * ρ y - A₂ * ‖y‖ ^ 2 ≤ 0 := hFx.trans hFx0
    linarith only [hFy]
  intro y hy
  rw [abs_le]
  have hp := hsign 1 (Or.inl rfl) y hy
  have hm := hsign (-1) (Or.inr rfl) y hy
  exact ⟨by linarith only [hm], by linarith only [hp]⟩

/-- **Boundary mixed second derivative bound** (`n ≥ 2`): at a normalized boundary point
`0 ∈ frontier Ω` of a uniformly convex `C⁴` domain, every classical convex `C³` solution `u` of
`mongeAmpereDet u = g` with `u = φ` on `frontier Ω` obeys `|D2u 0 e₀ e_p| ≤ C_mix` for every
tangential direction `p ≠ 0`, where `C_mix` depends only on
`(n, c_ρ, M_ρ, c_grad, C_g, K_g1, M₁, Mφ)`. -/
theorem mongeAmpere_boundary_mixed_bound {n : ℕ} (hn : 2 ≤ n)
    {c_ρ M_ρ c_grad C_g K_g1 M₁ Mφ : ℝ}
    (hc_ρ : 0 < c_ρ) (hM_ρ : c_ρ ≤ M_ρ) (hc_grad : 0 < c_grad) (hCg : 0 < C_g)
    (hKg1 : 0 ≤ K_g1) (hM₁ : 0 ≤ M₁) (hMφ : 0 ≤ Mφ)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ u φ g : EuclideanSpace ℝ (Fin n) → ℝ}
    {D1u : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {D2u : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω)
    (hW_open : IsOpen W) (hW_cl : closure Ω ⊆ W) (hρ_cd : ContDiffOn ℝ 4 ρ W)
    (hΩ_eq : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr_ρ : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hgrad_lb : ∀ x ∈ frontier Ω, c_grad ≤ ‖∇ ρ x‖)
    (h0_fr : (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier Ω)
    (hgrad0 : ∀ v, fderiv ℝ ρ 0 v = -v ⟨0, by omega⟩)
    (hρ_lo : ∀ x ∈ W, ∀ v, c_ρ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hρ_bdd : ∀ m ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 3 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hD1u_c : ContinuousOn D1u (closure Ω)) (hD1u_eq : ∀ x ∈ Ω, D1u x = fderiv ℝ u x)
    (hD2u_c : ContinuousOn D2u (closure Ω)) (hD2u_eq : ∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x)
    (hD1u_bdd : ∀ x ∈ closure Ω, ‖D1u x‖ ≤ M₁)
    (hg_cd : ContDiffOn ℝ 1 g Ω) (hg_pos : ∀ x ∈ Ω, 0 < g x) (hg_le : ∀ x ∈ Ω, g x ≤ C_g)
    (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    (hlog_g1 : ∀ x ∈ Ω, ‖fderiv ℝ (fun y ↦ Real.log (g y)) x‖ ≤ K_g1)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 4 φ Ω)
    (hφ_bdd : ∀ m ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ)
    (hbdry : EqOn u φ (frontier Ω))
    (p : Fin n) (hp : p ≠ ⟨0, by omega⟩) :
    let A₂ : ℝ := ((M₁ + Mφ) / c_grad) * (M_ρ / 2 + (3 / 2) * M_ρ ^ 2)
    let K_W : ℝ := (1 + 2 * M_ρ / c_ρ) * K_g1 * (C_g ^ ((n : ℝ)⁻¹) / (n : ℝ)) +
      Mφ * (1 + 2 * M_ρ + 2 * M_ρ / c_ρ)
    |D2u 0 (EuclideanSpace.single ⟨0, by omega⟩ 1) (EuclideanSpace.single p 1)| ≤
      (K_W + 2 * A₂ + 1) / c_ρ + Mφ := by
  have hn0 : 0 < n := by omega
  have hM_ρ_pos : 0 < M_ρ := lt_of_lt_of_le hc_ρ hM_ρ
  intro A₂ K_W
  have hA₂_nn : 0 ≤ A₂ := by positivity
  have hKW_nn : 0 ≤ K_W := by positivity
  let i₀ : Fin n := ⟨0, hn0⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  let e_p : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single p 1
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hep_norm : ‖e_p‖ = 1 := by simp [e_p]
  have h0_cl : (0 : EuclideanSpace ℝ (Fin n)) ∈ closure Ω := frontier_subset_closure h0_fr
  have hρ_cd2 : ContDiffOn ℝ 2 ρ W := hρ_cd.of_le (by norm_num)
  have hu_cd2 : ContDiffOn ℝ 2 u Ω := hu_cd.of_le (by norm_num)
  have hφ_cd2 : ContDiffOn ℝ 2 φ Ω := hφ_cd.of_le (by norm_num)
  have hρ_lo_fd : ∀ x ∈ W, ∀ v, c_ρ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ ρ) x v v := fun x hx v ↦ by
    have h := hρ_lo x hx v
    rwa [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left] at h
  have hρ_hi_cl : ∀ x ∈ closure Ω, ∀ w, fderiv ℝ (fderiv ℝ ρ) x w w ≤ M_ρ * ‖w‖ ^ 2 := by
    have hcont : ContinuousOn (fun z ↦ ‖iteratedFDeriv ℝ 2 ρ z‖) (closure Ω) :=
      ((hρ_cd.continuousOn_iteratedFDerivWithin (by norm_num)
        hW_open.uniqueDiffOn).congr fun z hz ↦
          (iteratedFDerivWithin_of_isOpen 2 hW_open hz).symm).norm.mono hW_cl
    intro x hx w
    obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.1 hx
    have hbd : ‖iteratedFDeriv ℝ 2 ρ x‖ ≤ M_ρ :=
      le_of_tendsto ((hcont x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hlim, Eventually.of_forall fun k ↦ subset_closure (hseq k)⟩))
        (Eventually.of_forall fun k ↦ hρ_bdd 2 (by norm_num) (seq k) (hseq k))
    calc fderiv ℝ (fderiv ℝ ρ) x w w ≤ |fderiv ℝ (fderiv ℝ ρ) x w w| := le_abs_self _
      _ ≤ ‖iteratedFDeriv ℝ 2 ρ x‖ * ‖w‖ * ‖w‖ := abs_fderiv_fderiv_le
      _ = ‖iteratedFDeriv ℝ 2 ρ x‖ * ‖w‖ ^ 2 := by ring
      _ ≤ M_ρ * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hbd (sq_nonneg _)
  have hy0_ge : ∀ y ∈ closure Ω, (c_ρ / 2) * ‖y‖ ^ 2 ≤ y i₀ :=
    normalized_closure_y0_ge hn0 hΩ_open hΩ_conv hW_open hW_cl hρ_cd2 hΩ_eq
      (fun x hx ↦ (hfr_ρ x hx).1) h0_fr hgrad0 (fun x hx v ↦ hρ_lo_fd x (hW_cl hx) v)
  have hy0_le : ∀ y ∈ frontier Ω, y i₀ ≤ (M_ρ / 2) * ‖y‖ ^ 2 :=
    normalized_frontier_y0_le hn0 hΩ_open hΩ_conv hW_open hW_cl hρ_cd2
      (fun x hx ↦ (hfr_ρ x hx).1) h0_fr hgrad0 hρ_hi_cl
  have hnorm_le : ∀ y ∈ closure Ω, ‖y‖ ≤ 2 / c_ρ := fun y hy ↦ by
    have hge := hy0_ge y hy
    have hy0_le_n : y i₀ ≤ ‖y‖ := by
      have : |y i₀| ≤ ‖y‖ := PiLp.norm_apply_le y i₀
      exact (le_abs_self _).trans this
    by_cases hz : ‖y‖ = 0
    · rw [hz]; positivity
    · have hpos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hz)
      rw [le_div_iff₀ hc_ρ]
      exact le_of_mul_le_mul_right (by linarith only [hge, hy0_le_n] : ‖y‖ * c_ρ * ‖y‖ ≤ 2 * ‖y‖)
        hpos
  obtain ⟨D1φ, D2φ, _, hD1φ_c, hD1φ_eq, hD1φ_bdd, hD2φ_c, hD2φ_eq, hD2φ_bdd, _, _, _, _, _⟩ :=
    exists_closure_taylor_four_of_contDiffOn hΩ_open hΩ_conv hφ_cont hφ_cd hφ_bdd
  let P_τ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.id ℝ _ - (EuclideanSpace.proj (𝕜 := ℝ) i₀).smulRight e₀
  let α : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := (fderiv ℝ (fderiv ℝ ρ) 0 e_p).comp P_τ
  obtain ⟨hα0, hα_bd, hdrho_bd⟩ := normalized_boundary_drho_tangential_le hn hΩ_conv hW_open hW_cl
    hρ_cd h0_fr hgrad0 hρ_bdd hM_ρ_pos.le
    (fun y hy ↦ le_trans (by positivity) (hy0_ge y (frontier_subset_closure hy))) hy0_le p hp
  let Wp : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (D1u y e_p - D1φ y e_p) + α y * (D1u y e₀ - D1φ y e₀)
  have hWp_cont : ContinuousOn Wp (closure Ω) := by
    have hev_p : ContinuousOn (fun y ↦ D1u y e_p - D1φ y e_p) (closure Ω) :=
      ((ContinuousLinearMap.apply ℝ ℝ e_p).continuous.comp_continuousOn hD1u_c).sub
        ((ContinuousLinearMap.apply ℝ ℝ e_p).continuous.comp_continuousOn hD1φ_c)
    have hev_0 : ContinuousOn (fun y ↦ D1u y e₀ - D1φ y e₀) (closure Ω) :=
      ((ContinuousLinearMap.apply ℝ ℝ e₀).continuous.comp_continuousOn hD1u_c).sub
        ((ContinuousLinearMap.apply ℝ ℝ e₀).continuous.comp_continuousOn hD1φ_c)
    exact hev_p.add (α.continuous.continuousOn.mul hev_0)
  let Wu : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ fderiv ℝ u y e_p + α y * fderiv ℝ u y e₀
  let Wφ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ fderiv ℝ φ y e_p + α y * fderiv ℝ φ y e₀
  have hWp_eq_Ω : EqOn Wp (Wu - Wφ) Ω := fun y hy ↦ by
    change (D1u y e_p - D1φ y e_p) + α y * (D1u y e₀ - D1φ y e₀) =
      (fderiv ℝ u y e_p + α y * fderiv ℝ u y e₀) - (fderiv ℝ φ y e_p + α y * fderiv ℝ φ y e₀)
    rw [hD1u_eq y hy, hD1φ_eq y hy]; ring
  have hWu_cd : ContDiffOn ℝ 2 Wu Ω := by
    have hu1 : ContDiffOn ℝ 2 (fderiv ℝ u) Ω :=
      hu_cd.fderiv_of_isOpen (m := 2) hΩ_open (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ e_p).contDiff.comp_contDiffOn hu1).add
      (α.contDiff.contDiffOn.mul ((ContinuousLinearMap.apply ℝ ℝ e₀).contDiff.comp_contDiffOn hu1))
  have hWφ_cd : ContDiffOn ℝ 2 Wφ Ω := by
    have hφ1 : ContDiffOn ℝ 2 (fderiv ℝ φ) Ω :=
      (hφ_cd.of_le (show (3 : WithTop ℕ∞) ≤ 4 by norm_num)).fderiv_of_isOpen (m := 2) hΩ_open
        (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ e_p).contDiff.comp_contDiffOn hφ1).add
      (α.contDiff.contDiffOn.mul ((ContinuousLinearMap.apply ℝ ℝ e₀).contDiff.comp_contDiffOn hφ1))
  have hWp_cd : ContDiffOn ℝ 2 Wp Ω := (hWu_cd.sub hWφ_cd).congr hWp_eq_Ω
  -- Boundary quadratic estimate on `Wp`.
  have hWp_fr : ∀ y ∈ frontier Ω, |Wp y| ≤ A₂ * ‖y‖ ^ 2 := fun y hy ↦ by
    have hpar := boundary_grad_parallel_to_normal hn0 hΩ_open hΩ_conv hW_open hW_cl hρ_cd2 hc_ρ
      hΩ_eq hfr_ρ hρ_lo hu_cont hu_cd2 hD1u_c hD1u_eq hD2u_c hD2u_eq hφ_cont hφ_cd2 hD1φ_c
      hD1φ_eq hD2φ_c hD2φ_eq hbdry hy (e_p + α y • e₀)
    have hWp_eq : Wp y = D1u y (e_p + α y • e₀) - D1φ y (e_p + α y • e₀) := by
      dsimp [Wp]; simp only [map_add, map_smul, smul_eq_mul]; ring
    rw [hWp_eq, hpar, abs_mul]
    have hg_pos_y : 0 < ‖∇ ρ y‖ := lt_of_lt_of_le hc_grad (hgrad_lb y hy)
    have hcoef_le : |(D1u y (∇ ρ y) - D1φ y (∇ ρ y)) / ‖∇ ρ y‖ ^ 2| ≤ (M₁ + Mφ) / c_grad := by
      rw [abs_div, abs_of_pos (pow_pos hg_pos_y 2)]
      have hnum : |D1u y (∇ ρ y) - D1φ y (∇ ρ y)| ≤ (M₁ + Mφ) * ‖∇ ρ y‖ := by
        have h1 : |D1u y (∇ ρ y)| ≤ M₁ * ‖∇ ρ y‖ :=
          calc |D1u y (∇ ρ y)| = ‖D1u y (∇ ρ y)‖ := rfl
            _ ≤ ‖D1u y‖ * ‖∇ ρ y‖ := (D1u y).le_opNorm _
            _ ≤ M₁ * ‖∇ ρ y‖ :=
                mul_le_mul_of_nonneg_right (hD1u_bdd y (frontier_subset_closure hy)) (norm_nonneg _)
        have h2 : |D1φ y (∇ ρ y)| ≤ Mφ * ‖∇ ρ y‖ :=
          calc |D1φ y (∇ ρ y)| = ‖D1φ y (∇ ρ y)‖ := rfl
            _ ≤ ‖D1φ y‖ * ‖∇ ρ y‖ := (D1φ y).le_opNorm _
            _ ≤ Mφ * ‖∇ ρ y‖ :=
                mul_le_mul_of_nonneg_right (hD1φ_bdd y (frontier_subset_closure hy)) (norm_nonneg _)
        calc |D1u y (∇ ρ y) - D1φ y (∇ ρ y)| ≤ |D1u y (∇ ρ y)| + |D1φ y (∇ ρ y)| := abs_sub _ _
          _ ≤ M₁ * ‖∇ ρ y‖ + Mφ * ‖∇ ρ y‖ := add_le_add h1 h2
          _ = (M₁ + Mφ) * ‖∇ ρ y‖ := by ring
      calc |D1u y (∇ ρ y) - D1φ y (∇ ρ y)| / ‖∇ ρ y‖ ^ 2
          ≤ ((M₁ + Mφ) * ‖∇ ρ y‖) / ‖∇ ρ y‖ ^ 2 :=
              div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ = (M₁ + Mφ) / ‖∇ ρ y‖ := by field_simp [hg_pos_y.ne']
        _ ≤ (M₁ + Mφ) / c_grad :=
              div_le_div_of_nonneg_left (by positivity) hc_grad (hgrad_lb y hy)
    calc |(D1u y (∇ ρ y) - D1φ y (∇ ρ y)) / ‖∇ ρ y‖ ^ 2| * |fderiv ℝ ρ y (e_p + α y • e₀)|
        ≤ ((M₁ + Mφ) / c_grad) * ((M_ρ / 2 + (3 / 2) * M_ρ ^ 2) * ‖y‖ ^ 2) :=
            mul_le_mul hcoef_le (hdrho_bd y hy) (abs_nonneg _) (by positivity)
      _ = A₂ * ‖y‖ ^ 2 := by dsimp [A₂]; ring
  -- Interior PDE estimate `|L(Wp)(x)| ≤ K_W * tr(A⁻¹)`.
  have hLWp : ∀ x ∈ Ω, |∑ i : Fin n, ∑ j : Fin n, (mongeAmpereHessian u x)⁻¹ i j *
      fderiv ℝ (fderiv ℝ Wp) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      K_W * (mongeAmpereHessian u x)⁻¹.trace := fun x hx ↦ by
    let A : Matrix (Fin n) (Fin n) ℝ := (mongeAmpereHessian u x)⁻¹
    have hA_pd : (mongeAmpereHessian u x).PosDef := by
      have hpsd := mongeAmpereHessian_posSemidef_of_convexOn hΩ_open hu_conv hu_cd2 hx
      have hne : (mongeAmpereHessian u x).det ≠ 0 := by
        rw [det_mongeAmpereHessian, hdet x hx]; exact (hg_pos x hx).ne'
      exact hpsd.posDef_iff_det_ne_zero.2 hne
    have hA_nn : ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ A.toQuadraticForm' ξ := fun ξ ↦ by
      rw [Matrix.toQuadraticForm'_apply]
      simpa [star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.1 hA_pd.inv.posSemidef).2 (WithLp.ofLp ξ)
    have htr_ge : (n : ℝ) * C_g ^ (-((n : ℝ)⁻¹)) ≤ A.trace := by
      have h1 := card_mul_det_rpow_le_trace_inv hn0 hA_pd
      rw [det_mongeAmpereHessian, hdet x hx] at h1
      have hr : C_g ^ (-((n : ℝ)⁻¹)) ≤ (g x) ^ (-((n : ℝ)⁻¹)) :=
        Real.rpow_le_rpow_of_nonpos (hg_pos x hx) (hg_le x hx)
          (neg_nonpos.2 (inv_nonneg.2 (Nat.cast_nonneg n)))
      exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n)).trans h1
    have h1_le_tr : 1 ≤ (C_g ^ ((n : ℝ)⁻¹) / (n : ℝ)) * A.trace := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn0
      have hmul : C_g ^ ((n : ℝ)⁻¹) * C_g ^ (-((n : ℝ)⁻¹)) = 1 := by
        rw [← Real.rpow_add hCg, add_neg_cancel, Real.rpow_zero]
      calc (1 : ℝ) = (C_g ^ ((n : ℝ)⁻¹) / (n : ℝ)) * ((n : ℝ) * C_g ^ (-((n : ℝ)⁻¹))) := by
            have hrew : (C_g ^ ((n : ℝ)⁻¹) / (n : ℝ)) * ((n : ℝ) * C_g ^ (-((n : ℝ)⁻¹))) =
                ((n : ℝ) / (n : ℝ)) * (C_g ^ ((n : ℝ)⁻¹) * C_g ^ (-((n : ℝ)⁻¹))) := by ring
            rw [hrew, div_self hn_pos.ne', hmul, mul_one]
        _ ≤ (C_g ^ ((n : ℝ)⁻¹) / (n : ℝ)) * A.trace :=
            mul_le_mul_of_nonneg_left htr_ge (by positivity)
    have hev : Wp =ᶠ[𝓝 x] Wu - Wφ := by
      filter_upwards [hΩ_open.mem_nhds hx] with z hz; exact hWp_eq_Ω hz
    have hWu_at : ContDiffAt ℝ 2 Wu x := hWu_cd.contDiffAt (hΩ_open.mem_nhds hx)
    have hWφ_at : ContDiffAt ℝ 2 Wφ x := hWφ_cd.contDiffAt (hΩ_open.mem_nhds hx)
    have hL_split : ∑ i : Fin n, ∑ j : Fin n, A i j *
        fderiv ℝ (fderiv ℝ Wp) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        (∑ i : Fin n, ∑ j : Fin n, A i j *
          fderiv ℝ (fderiv ℝ Wu) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
        (∑ i : Fin n, ∑ j : Fin n, A i j *
          fderiv ℝ (fderiv ℝ Wφ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
      have h1 := sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := A) hWu_at hWφ_at (-1) 0
      simp only [map_zero, add_zero] at h1
      have hsub : Wu - Wφ = Wu + (-1 : ℝ) • Wφ := by ext z; simp [sub_eq_add_neg]
      rw [hev.fderiv.fderiv_eq (𝕜 := ℝ), hsub, h1]; ring
    have hLWu_eq : ∑ i : Fin n, ∑ j : Fin n, A i j *
        fderiv ℝ (fderiv ℝ Wu) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        fderiv ℝ (fun y ↦ Real.log (g y)) x e_p +
          α x * fderiv ℝ (fun y ↦ Real.log (g y)) x e₀ := by
      have hu1 : ContDiffOn ℝ 2 (fderiv ℝ u) Ω :=
        hu_cd.fderiv_of_isOpen (m := 2) hΩ_open (by norm_num)
      have hup_at : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ u y e_p) x :=
        (ContinuousLinearMap.apply ℝ ℝ e_p).contDiff.contDiffAt.comp x
          (hu1.contDiffAt (hΩ_open.mem_nhds hx))
      have hu0_at : ContDiffAt ℝ 2 (fun y ↦ α y * fderiv ℝ u y e₀) x :=
        α.contDiff.contDiffAt.mul ((ContinuousLinearMap.apply ℝ ℝ e₀).contDiff.contDiffAt.comp x
          (hu1.contDiffAt (hΩ_open.mem_nhds hx)))
      have hWu_eq : Wu =
          (fun y ↦ fderiv ℝ u y e_p) + (1 : ℝ) • (fun y ↦ α y * fderiv ℝ u y e₀) := by
        ext z; simp [Wu]
      have hlin := sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := A) hup_at hu0_at 1 0
      simp only [map_zero, add_zero, one_mul] at hlin
      rw [hWu_eq, hlin,
        mongeAmpere_first_deriv_log_det hΩ_open hu_cd hg_cd hg_pos hdet hx e_p,
        sum_mul_inv_hessian_clm_mul_deriv hn0 hΩ_open hu_cd hg_cd hg_pos hdet α hα0 hx]
    have hαx : |α x| ≤ 2 * M_ρ / c_ρ :=
      calc |α x| ≤ M_ρ * ‖x‖ := hα_bd x
        _ ≤ M_ρ * (2 / c_ρ) :=
          mul_le_mul_of_nonneg_left (hnorm_le x (subset_closure hx)) hM_ρ_pos.le
        _ = 2 * M_ρ / c_ρ := by ring
    have hLWu_bd : |∑ i : Fin n, ∑ j : Fin n, A i j *
        fderiv ℝ (fderiv ℝ Wu) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        (1 + 2 * M_ρ / c_ρ) * K_g1 := by
      rw [hLWu_eq]
      have hp1 : |fderiv ℝ (fun y ↦ Real.log (g y)) x e_p| ≤ K_g1 :=
        calc |fderiv ℝ (fun y ↦ Real.log (g y)) x e_p|
            = ‖fderiv ℝ (fun y ↦ Real.log (g y)) x e_p‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ (fun y ↦ Real.log (g y)) x‖ * ‖e_p‖ := (fderiv _ _ _).le_opNorm _
          _ ≤ K_g1 * 1 := by rw [hep_norm]; gcongr; exact hlog_g1 x hx
          _ = K_g1 := mul_one _
      have h01 : |fderiv ℝ (fun y ↦ Real.log (g y)) x e₀| ≤ K_g1 :=
        calc |fderiv ℝ (fun y ↦ Real.log (g y)) x e₀|
            = ‖fderiv ℝ (fun y ↦ Real.log (g y)) x e₀‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ (fun y ↦ Real.log (g y)) x‖ * ‖e₀‖ := (fderiv _ _ _).le_opNorm _
          _ ≤ K_g1 * 1 := by rw [he0_norm]; gcongr; exact hlog_g1 x hx
          _ = K_g1 := mul_one _
      calc |fderiv ℝ (fun y ↦ Real.log (g y)) x e_p +
              α x * fderiv ℝ (fun y ↦ Real.log (g y)) x e₀|
          ≤ |fderiv ℝ (fun y ↦ Real.log (g y)) x e_p| +
              |α x| * |fderiv ℝ (fun y ↦ Real.log (g y)) x e₀| := by
              rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ K_g1 + (2 * M_ρ / c_ρ) * K_g1 :=
            add_le_add hp1 (mul_le_mul hαx h01 (abs_nonneg _) (by positivity))
        _ = (1 + 2 * M_ρ / c_ρ) * K_g1 := by ring
    have hLWφ_bd : |∑ i : Fin n, ∑ j : Fin n, A i j *
        fderiv ℝ (fderiv ℝ Wφ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        Mφ * (1 + 2 * M_ρ + 2 * M_ρ / c_ρ) * A.trace := by
      refine abs_sum_mul_fderiv_fderiv_le_trace hA_nn hWφ_at fun v ↦ ?_
      have hφ1 : ContDiffOn ℝ 2 (fderiv ℝ φ) Ω :=
        (hφ_cd.of_le (show (3 : WithTop ℕ∞) ≤ 4 by norm_num)).fderiv_of_isOpen (m := 2) hΩ_open
          (by norm_num)
      have hφ2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ φ)) Ω :=
        hφ1.fderiv_of_isOpen (m := 1) hΩ_open le_rfl
      have hφp_at : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ φ y e_p) x :=
        (ContinuousLinearMap.apply ℝ ℝ e_p).contDiff.contDiffAt.comp x
          (hφ1.contDiffAt (hΩ_open.mem_nhds hx))
      have hφ0_at : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ φ y e₀) x :=
        (ContinuousLinearMap.apply ℝ ℝ e₀).contDiff.contDiffAt.comp x
          (hφ1.contDiffAt (hΩ_open.mem_nhds hx))
      have hD1φ_ev : ∀ w, fderiv ℝ (fun y ↦ fderiv ℝ φ y w) x =
          (ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ φ) x) := fun w ↦
        ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x
          ((hφ1.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt).fderiv
      have hD2φ_ev : ∀ w, fderiv ℝ (fderiv ℝ fun y ↦ fderiv ℝ φ y w) x v v =
          fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x v v w := fun w ↦ by
        have hevq : fderiv ℝ (fun y ↦ fderiv ℝ φ y w) =ᶠ[𝓝 x]
            fun y ↦ (ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ φ) y) := by
          filter_upwards [hΩ_open.mem_nhds hx] with y hy
          exact ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp y
            ((hφ1.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt
              two_ne_zero).hasFDerivAt).fderiv
        rw [hevq.fderiv_eq (𝕜 := ℝ)]
        let compL := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ℝ) (ContinuousLinearMap.apply ℝ ℝ w)
        have hdiff := ((hφ2.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt
          one_ne_zero).hasFDerivAt
        have hcomp := compL.hasFDerivAt.comp x hdiff
        change ((fderiv ℝ (compL ∘ fderiv ℝ (fderiv ℝ φ)) x) v) v = _
        rw [hcomp.fderiv]; rfl
      have hWφ_d2 : fderiv ℝ (fderiv ℝ Wφ) x v v =
          fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x v v e_p +
          (2 * α v * fderiv ℝ (fderiv ℝ φ) x v e₀ +
            α x * fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x v v e₀) := by
        have hev1 : fderiv ℝ Wφ =ᶠ[𝓝 x] fun y ↦
            fderiv ℝ (fun z ↦ fderiv ℝ φ z e_p) y +
              fderiv ℝ (fun z ↦ α z * fderiv ℝ φ z e₀) y := by
          filter_upwards [hφp_at.eventually (by norm_num),
            (α.contDiff.contDiffAt.mul hφ0_at).eventually (by norm_num)] with y h1 h2
          exact ((h1.differentiableAt two_ne_zero).hasFDerivAt.fun_add
            (h2.differentiableAt two_ne_zero).hasFDerivAt).fderiv
        rw [hev1.fderiv_eq (𝕜 := ℝ)]
        have h1 := ((hφp_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
        have h2 := (((α.contDiff.contDiffAt.mul hφ0_at).fderiv_right (m := 1)
          le_rfl).differentiableAt one_ne_zero).hasFDerivAt
        rw [(h1.fun_add h2).fderiv, add_apply, add_apply, hD2φ_ev e_p,
          fderiv_fderiv_clm_mul α hφ0_at, hD1φ_ev e₀, hD2φ_ev e₀]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]; ring
      rw [hWφ_d2]
      have h3p : |fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x v v e_p| ≤ Mφ * ‖v‖ ^ 2 :=
        calc |fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x v v e_p|
            ≤ ‖iteratedFDeriv ℝ 3 φ x‖ * ‖v‖ * ‖v‖ * ‖e_p‖ := abs_fderiv_fderiv_fderiv_le
          _ ≤ Mφ * ‖v‖ * ‖v‖ * 1 := by
              rw [hep_norm]; have := hφ_bdd 3 (by norm_num) x hx; gcongr
          _ = Mφ * ‖v‖ ^ 2 := by ring
      have h30 : |fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x v v e₀| ≤ Mφ * ‖v‖ ^ 2 :=
        calc |fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x v v e₀|
            ≤ ‖iteratedFDeriv ℝ 3 φ x‖ * ‖v‖ * ‖v‖ * ‖e₀‖ := abs_fderiv_fderiv_fderiv_le
          _ ≤ Mφ * ‖v‖ * ‖v‖ * 1 := by
              rw [he0_norm]; have := hφ_bdd 3 (by norm_num) x hx; gcongr
          _ = Mφ * ‖v‖ ^ 2 := by ring
      have h20 : |fderiv ℝ (fderiv ℝ φ) x v e₀| ≤ Mφ * ‖v‖ :=
        calc |fderiv ℝ (fderiv ℝ φ) x v e₀|
            ≤ ‖iteratedFDeriv ℝ 2 φ x‖ * ‖v‖ * ‖e₀‖ := abs_fderiv_fderiv_le
          _ ≤ Mφ * ‖v‖ * 1 := by
              rw [he0_norm]; have := hφ_bdd 2 (by norm_num) x hx; gcongr
          _ = Mφ * ‖v‖ := by ring
      have hmid : |2 * α v * fderiv ℝ (fderiv ℝ φ) x v e₀| ≤ 2 * M_ρ * Mφ * ‖v‖ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |α v| * |fderiv ℝ (fderiv ℝ φ) x v e₀|
            ≤ 2 * (M_ρ * ‖v‖) * (Mφ * ‖v‖) := by
                have h1 := hα_bd v; gcongr
          _ = 2 * M_ρ * Mφ * ‖v‖ ^ 2 := by ring
      have hlast : |α x * fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x v v e₀| ≤
          (2 * M_ρ / c_ρ) * Mφ * ‖v‖ ^ 2 := by
        rw [abs_mul]
        calc |α x| * |fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x v v e₀|
            ≤ (2 * M_ρ / c_ρ) * (Mφ * ‖v‖ ^ 2) :=
                mul_le_mul hαx h30 (abs_nonneg _) (by positivity)
          _ = (2 * M_ρ / c_ρ) * Mφ * ‖v‖ ^ 2 := by ring
      calc |fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x v v e_p +
              (2 * α v * fderiv ℝ (fderiv ℝ φ) x v e₀ +
                α x * fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x v v e₀)|
          ≤ |fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x v v e_p| +
              (|2 * α v * fderiv ℝ (fderiv ℝ φ) x v e₀| +
                |α x * fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x v v e₀|) :=
            (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
        _ ≤ Mφ * ‖v‖ ^ 2 + (2 * M_ρ * Mφ * ‖v‖ ^ 2 + (2 * M_ρ / c_ρ) * Mφ * ‖v‖ ^ 2) :=
            add_le_add h3p (add_le_add hmid hlast)
        _ = Mφ * (1 + 2 * M_ρ + 2 * M_ρ / c_ρ) * ‖v‖ ^ 2 := by ring
    rw [hL_split]
    calc |(∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ Wu) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
          (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ Wφ) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))|
        ≤ |∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ Wu) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| +
          |∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ Wφ) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| := abs_sub _ _
      _ ≤ (1 + 2 * M_ρ / c_ρ) * K_g1 + Mφ * (1 + 2 * M_ρ + 2 * M_ρ / c_ρ) * A.trace :=
          add_le_add hLWu_bd hLWφ_bd
      _ ≤ (1 + 2 * M_ρ / c_ρ) * K_g1 * ((C_g ^ ((n : ℝ)⁻¹) / (n : ℝ)) * A.trace) +
            Mφ * (1 + 2 * M_ρ + 2 * M_ρ / c_ρ) * A.trace := by
          refine add_le_add ?_ le_rfl
          calc (1 + 2 * M_ρ / c_ρ) * K_g1 = (1 + 2 * M_ρ / c_ρ) * K_g1 * 1 := (mul_one _).symm
            _ ≤ (1 + 2 * M_ρ / c_ρ) * K_g1 * ((C_g ^ ((n : ℝ)⁻¹) / (n : ℝ)) * A.trace) :=
                mul_le_mul_of_nonneg_left h1_le_tr (by positivity)
      _ = K_W * A.trace := by dsimp [K_W]; ring
  let A₁ : ℝ := (K_W + 2 * A₂ + 1) / c_ρ
  have hbar : ∀ y ∈ closure Ω, |Wp y| ≤ -A₁ * ρ y + A₂ * ‖y‖ ^ 2 :=
    mixed_barrier_max_principle hn0 hc_ρ hA₂_nn hKW_nn hΩ_open hΩ_bdd hW_open hW_cl hρ_cd2
      (fun x hx ↦ (hfr_ρ x hx).1) (fun x hx v ↦ hρ_lo_fd x (hW_cl (subset_closure hx)) v)
      hu_cd2 hu_conv (fun x hx ↦ by rw [hdet x hx]; exact hg_pos x hx)
      hWp_cont hWp_cd hWp_fr hLWp
  -- Evaluate along the inner ray `t • e₀` (`α (t • e₀) = 0`) and let `t → 0⁺`.
  obtain ⟨δ, hδ_pos, hray⟩ := normalized_inner_ray_mem hn0 hW_open hW_cl hρ_cd2 hΩ_eq
    (fun x hx ↦ (hfr_ρ x hx).1) h0_fr hgrad0
  have hWp0 : Wp 0 = 0 := by
    have htan := boundary_tangential_grad_and_hessian hn0 hΩ_open hΩ_conv hW_open hW_cl hρ_cd2 hc_ρ
      hΩ_eq (fun x hx ↦ (hfr_ρ x hx).1) h0_fr hgrad0 (hρ_lo_fd 0 (hW_cl h0_cl))
      hu_cont hu_cd2 hD1u_c hD1u_eq hD2u_c hD2u_eq hφ_cont hφ_cd2 hD1φ_c hD1φ_eq hD2φ_c hD2φ_eq
      hbdry (v := e_p) (by simp [e_p, hp])
    dsimp [Wp]; rw [map_zero, zero_mul, add_zero, htan.1, sub_self]
  have hWp_ray : ∀ t : ℝ, Wp (t • e₀) = D1u (t • e₀) e_p - D1φ (t • e₀) e_p := fun t ↦ by
    dsimp [Wp]; rw [map_smul, hα0, smul_zero, zero_mul, add_zero]
  have hdiff_bd : |D2u 0 e₀ e_p - D2φ 0 e₀ e_p| ≤ A₁ := by
    let seq : ℕ → ℝ := fun k ↦ δ / (2 * ((k : ℝ) + 1))
    have hseq_pos : ∀ k : ℕ, 0 < seq k := fun k ↦ by positivity
    have hseq_lt : ∀ k : ℕ, seq k < δ := fun k ↦ by
      dsimp [seq]
      have h2 : (1 : ℝ) < 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact (div_lt_iff₀ (by positivity)).2 (by nlinarith only [hδ_pos, h2])
    have hseq_tend : Tendsto seq atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (2 * ((k : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (Tendsto.const_mul_atTop (by norm_num)
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa [seq, div_eq_mul_inv] using h1.const_mul δ
    have hmvt : ∀ k : ℕ, ∃ s ∈ Ioo (0 : ℝ) (seq k),
        Wp (seq k • e₀) / seq k = D2u (s • e₀) e₀ e_p - D2φ (s • e₀) e₀ e_p := fun k ↦ by
      let ψ : ℝ → ℝ := fun s ↦ Wp (s • e₀)
      let ψ' : ℝ → ℝ := fun s ↦ D2u (s • e₀) e₀ e_p - D2φ (s • e₀) e₀ e_p
      have hcont : ContinuousOn ψ (Icc 0 (seq k)) := by
        refine hWp_cont.comp (continuous_id.smul continuous_const).continuousOn fun s hs ↦ ?_
        by_cases hs0 : s = 0
        · rw [hs0, zero_smul]; exact h0_cl
        · exact subset_closure (hray s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0),
            lt_of_le_of_lt hs.2 (hseq_lt k)⟩)
      have hderiv : ∀ s ∈ Ioo 0 (seq k), HasDerivAt ψ (ψ' s) s := fun s hs ↦ by
        have hmem : s • e₀ ∈ Ω := hray s ⟨hs.1, hs.2.trans (hseq_lt k)⟩
        have hev : ψ =ᶠ[𝓝 s] fun r ↦ fderiv ℝ u (r • e₀) e_p - fderiv ℝ φ (r • e₀) e_p := by
          filter_upwards [((continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
            (hΩ_open.mem_nhds hmem))] with r hr
          have hr_mem : r • e₀ ∈ Ω := hr
          change Wp (r • e₀) = _
          rw [hWp_ray r, hD1u_eq _ hr_mem, hD1φ_eq _ hr_mem]
        have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu_cd2.fderiv_of_isOpen (m := 1) hΩ_open le_rfl
        have hφ1 : ContDiffOn ℝ 1 (fderiv ℝ φ) Ω := hφ_cd2.fderiv_of_isOpen (m := 1) hΩ_open le_rfl
        have hγ : HasDerivAt (fun r : ℝ ↦ r • e₀) e₀ s := by
          simpa only [one_smul] using (hasDerivAt_id' s).smul_const e₀
        have hd_u : HasDerivAt (fun r ↦ fderiv ℝ u (r • e₀) e_p)
            (fderiv ℝ (fderiv ℝ u) (s • e₀) e₀ e_p) s := by
          simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.apply_apply] using
            ((ContinuousLinearMap.apply ℝ ℝ e_p).hasFDerivAt.comp (s • e₀)
              ((hu1.contDiffAt (hΩ_open.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt
            ).comp_hasDerivAt s hγ
        have hd_φ : HasDerivAt (fun r ↦ fderiv ℝ φ (r • e₀) e_p)
            (fderiv ℝ (fderiv ℝ φ) (s • e₀) e₀ e_p) s := by
          simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.apply_apply] using
            ((ContinuousLinearMap.apply ℝ ℝ e_p).hasFDerivAt.comp (s • e₀)
              ((hφ1.contDiffAt (hΩ_open.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt
            ).comp_hasDerivAt s hγ
        have hsub := (hd_u.sub hd_φ).congr_of_eventuallyEq hev
        rwa [← hD2u_eq _ hmem, ← hD2φ_eq _ hmem] at hsub
      obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' (hseq_pos k) hcont hderiv
      refine ⟨s, hs, ?_⟩
      change ψ' s = (ψ (seq k) - ψ 0) / (seq k - 0) at hslope
      have hψ0 : ψ 0 = 0 := by simp [ψ, hWp0]
      rw [hψ0, sub_zero, sub_zero] at hslope
      exact hslope.symm
    choose s hs_mem hs_eq using hmvt
    have hs_tend : Tendsto s atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ (hs_mem k).1.le) (fun k ↦ (hs_mem k).2.le) hseq_tend
    have hpt_tend : Tendsto (fun k ↦ s k • e₀) atTop (𝓝 0) := by
      simpa using hs_tend.smul_const e₀
    have hpt_cl : ∀ k, s k • e₀ ∈ closure Ω := fun k ↦
      subset_closure (hray (s k) ⟨(hs_mem k).1, (hs_mem k).2.trans (hseq_lt k)⟩)
    have hlhs : Tendsto (fun k ↦ |Wp (seq k • e₀) / seq k|) atTop
        (𝓝 |D2u 0 e₀ e_p - D2φ 0 e₀ e_p|) := by
      have hu_t : Tendsto (fun k ↦ D2u (s k • e₀) e₀ e_p) atTop (𝓝 (D2u 0 e₀ e_p)) := by
        let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
          (ContinuousLinearMap.apply ℝ ℝ e_p).comp (ContinuousLinearMap.apply ℝ _ e₀)
        exact (ev.continuous.tendsto (D2u 0)).comp ((hD2u_c 0 h0_cl).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hpt_tend, Eventually.of_forall hpt_cl⟩))
      have hφ_t : Tendsto (fun k ↦ D2φ (s k • e₀) e₀ e_p) atTop (𝓝 (D2φ 0 e₀ e_p)) := by
        let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
          (ContinuousLinearMap.apply ℝ ℝ e_p).comp (ContinuousLinearMap.apply ℝ _ e₀)
        exact (ev.continuous.tendsto (D2φ 0)).comp ((hD2φ_c 0 h0_cl).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hpt_tend, Eventually.of_forall hpt_cl⟩))
      exact ((hu_t.sub hφ_t).abs).congr fun k ↦ by rw [hs_eq k]
    have hrhs : Tendsto (fun k ↦ (-A₁ * ρ (seq k • e₀) + A₂ * ‖seq k • e₀‖ ^ 2) / seq k) atTop
        (𝓝 A₁) := by
      have hρ_deriv : HasDerivAt (fun t : ℝ ↦ ρ (t • e₀)) (-1) 0 := by
        have h1 := ((hρ_cd2.contDiffAt (hW_open.mem_nhds (hW_cl h0_cl))).differentiableAt
          two_ne_zero).hasFDerivAt
        have h2 : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ 0 := by
          simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const e₀
        have hc := h1.comp_hasDerivAt_of_eq 0 h2 (by simp)
        simpa [Function.comp_def, hgrad0 e₀, e₀, i₀] using hc
      have hρ_slope : Tendsto (fun k ↦ ρ (seq k • e₀) / seq k) atTop (𝓝 (-1)) := by
        have h := hρ_deriv.tendsto_slope_zero_right.comp
          (tendsto_nhdsWithin_iff.2 ⟨hseq_tend, Eventually.of_forall hseq_pos⟩)
        refine h.congr fun k ↦ ?_
        simp [(hfr_ρ 0 h0_fr).1, div_eq_inv_mul]
      have hnorm_t : Tendsto (fun k ↦ A₂ * seq k) atTop (𝓝 0) := by
        simpa using hseq_tend.const_mul A₂
      have hlim : Tendsto (fun k ↦ -A₁ * (ρ (seq k • e₀) / seq k) + A₂ * seq k) atTop
          (𝓝 (-A₁ * (-1) + 0)) := (hρ_slope.const_mul (-A₁)).add hnorm_t
      rw [show -A₁ * (-1) + 0 = A₁ by ring] at hlim
      refine hlim.congr fun k ↦ ?_
      have hnsq : ‖seq k • e₀‖ ^ 2 = (seq k) ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hseq_pos k), he0_norm, mul_one]
      rw [hnsq]; field_simp [(hseq_pos k).ne']
    refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦ ?_)
    have hmem : seq k • e₀ ∈ closure Ω := subset_closure (hray (seq k) ⟨hseq_pos k, hseq_lt k⟩)
    dsimp only
    rw [abs_div, abs_of_pos (hseq_pos k)]
    exact div_le_div_of_nonneg_right (hbar _ hmem) (hseq_pos k).le
  have hD2φ0 : |D2φ 0 e₀ e_p| ≤ Mφ :=
    calc |D2φ 0 e₀ e_p| = ‖D2φ 0 e₀ e_p‖ := rfl
      _ ≤ ‖D2φ 0 e₀‖ * ‖e_p‖ := (D2φ 0 e₀).le_opNorm _
      _ ≤ (‖D2φ 0‖ * ‖e₀‖) * ‖e_p‖ :=
        mul_le_mul_of_nonneg_right ((D2φ 0).le_opNorm _) (norm_nonneg _)
      _ ≤ (Mφ * 1) * 1 := by
          rw [he0_norm, hep_norm]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hD2φ_bdd 0 h0_cl) zero_le_one) zero_le_one
      _ = Mφ := by ring
  calc |D2u 0 e₀ e_p| = |(D2u 0 e₀ e_p - D2φ 0 e₀ e_p) + D2φ 0 e₀ e_p| := by ring_nf
    _ ≤ |D2u 0 e₀ e_p - D2φ 0 e₀ e_p| + |D2φ 0 e₀ e_p| := abs_add_le _ _
    _ ≤ A₁ + Mφ := add_le_add hdiff_bd hD2φ0

end BoundaryMixed

end TauCeti.PDE

end
