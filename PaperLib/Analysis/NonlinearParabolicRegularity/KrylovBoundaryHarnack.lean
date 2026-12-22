module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicBarriers
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicHarnack
import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearBarrier
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Krylov Parabolic Boundary Harnack Inequality

This module establishes the Krylov boundary Harnack oscillation contraction and Hölder continuous
normal boundary slope `q` for solutions of uniformly parabolic equations on the flat half-cylinder
`(ball 0 1 ∩ {y | 0 < y ⟨n - 1, _⟩}) ×ˢ Icc (-1) 0` vanishing on `{y_n = 0}`.

## Main declarations

* `TauCeti.PDE.parabolicDist_triangle`: triangle inequality for `parabolicDist`.
* `TauCeti.PDE.rescale_op_halfBall`: parabolic operator scaling under
  `r⁻¹ u(x₀ + r • X, t₀ + r² S)`.
* `TauCeti.PDE.krylov_boundary_holder_slope`: iterated Krylov boundary Harnack producing a uniform
  `C^{0,β₁}` boundary slope `q` with `|u(y, s) - q(z₀) y_n| ≤ C₁ d(z, z₀)^{β₁} y_n`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

variable {n : ℕ}

/-! ### Parabolic distance and calculus helpers -/

section Helpers

/-- Triangle inequality for the parabolic distance. -/
theorem parabolicDist_triangle (z₁ z₂ z₃ : EuclideanSpace ℝ (Fin n) × ℝ) :
    parabolicDist z₁ z₃ ≤ parabolicDist z₁ z₂ + parabolicDist z₂ z₃ := by
  rw [parabolicDist_def, parabolicDist_def, parabolicDist_def]
  have h1 : ‖z₁.1 - z₃.1‖ ≤ ‖z₁.1 - z₂.1‖ + ‖z₂.1 - z₃.1‖ := by
    have : z₁.1 - z₃.1 = (z₁.1 - z₂.1) + (z₂.1 - z₃.1) := by abel
    rw [this]; exact norm_add_le _ _
  have h2 : Real.sqrt |z₁.2 - z₃.2| ≤ Real.sqrt |z₁.2 - z₂.2| + Real.sqrt |z₂.2 - z₃.2| := by
    have hab : |z₁.2 - z₃.2| ≤ |z₁.2 - z₂.2| + |z₂.2 - z₃.2| := by
      have : z₁.2 - z₃.2 = (z₁.2 - z₂.2) + (z₂.2 - z₃.2) := by ring
      rw [this]; exact abs_add_le _ _
    have hsq : Real.sqrt |z₁.2 - z₃.2| ^ 2 ≤
        (Real.sqrt |z₁.2 - z₂.2| + Real.sqrt |z₂.2 - z₃.2|) ^ 2 := by
      rw [Real.sq_sqrt (abs_nonneg _), add_sq, Real.sq_sqrt (abs_nonneg _),
        Real.sq_sqrt (abs_nonneg _)]
      nlinarith only [hab, Real.sqrt_nonneg |z₁.2 - z₂.2|, Real.sqrt_nonneg |z₂.2 - z₃.2|]
    nlinarith only [hsq, Real.sqrt_nonneg |z₁.2 - z₃.2|, Real.sqrt_nonneg |z₁.2 - z₂.2|,
      Real.sqrt_nonneg |z₂.2 - z₃.2|]
  linarith only [h1, h2]

/-- Lower bound on diagonal entries of a `(lam, Lam)`-uniformly parabolic matrix. -/
private lemma diag_ge_of_uniformlyParabolic {lam Lam : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUniformlyParabolicMatrix lam Lam A) (i : Fin n) : lam ≤ A i i := by
  obtain ⟨-, -, -, hquad⟩ := isUniformlyParabolicMatrix_iff.mp hA
  have hlow := (hquad (EuclideanSpace.single i 1)).1
  have hnorm : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 :=
    EuclideanSpace.orthonormal_single.1 i
  have hsum : ∑ r, ∑ c, A r c * (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) r *
      (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) c = A i i := by
    simp [PiLp.single_apply]
  rw [hnorm, one_pow, mul_one, hsum] at hlow
  exact hlow

/-- Quadratic boundary barrier
`φ(Y, S) = c₀ (Y_n + A Y_n² - B (∑_{k ≠ n} (Y_k - X₁_k)² + S₁ - S))` has diagonal Hessian. -/
private lemma hessianMatrix_quad_boundary_barrier (i_last : Fin n)
    (X₁ : EuclideanSpace ℝ (Fin n)) (c₀ A B S₁ S : ℝ) (Y : EuclideanSpace ℝ (Fin n)) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun Z ↦
      c₀ * (Z i_last + A * Z i_last ^ 2 -
        B * ((∑ k ∈ Finset.univ.erase i_last, (Z k - X₁ k) ^ 2) + (S₁ - S)))
    ContDiffAt ℝ 2 φ Y ∧
    ∀ M : Matrix (Fin n) (Fin n) ℝ,
      ∑ i, ∑ j, M i j * hessianMatrix φ Y i j =
        c₀ * (2 * A * M i_last i_last -
          2 * B * ∑ k ∈ Finset.univ.erase i_last, M k k) := by
  intro φ
  have hcd : ContDiff ℝ 2 φ := by
    have h1 : ContDiff ℝ 2 (fun Z : EuclideanSpace ℝ (Fin n) ↦ Z i_last) :=
      (EuclideanSpace.proj i_last : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff
    have h2 : ContDiff ℝ 2 (fun Z : EuclideanSpace ℝ (Fin n) ↦ A * Z i_last ^ 2) :=
      contDiff_const.mul (h1.pow 2)
    have h3 : ContDiff ℝ 2 (fun Z : EuclideanSpace ℝ (Fin n) ↦
        ∑ k ∈ Finset.univ.erase i_last, (Z k - X₁ k) ^ 2) :=
      ContDiff.sum fun k _ ↦
        (((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff).sub
          contDiff_const).pow 2
    exact contDiff_const.mul ((h1.add h2).sub (contDiff_const.mul (h3.add contDiff_const)))
  refine ⟨hcd.contDiffAt, fun M ↦ ?_⟩
  let Dφ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun Z ↦
    c₀ • (EuclideanSpace.proj i_last + (2 * A * Z i_last) • EuclideanSpace.proj i_last -
      ∑ k ∈ Finset.univ.erase i_last, (2 * B * (Z k - X₁ k)) • EuclideanSpace.proj k)
  have hfd1 : ∀ Z, HasFDerivAt φ (Dφ Z) Z := fun Z ↦ by
    have h1 : HasFDerivAt (fun W : EuclideanSpace ℝ (Fin n) ↦ W i_last)
        (EuclideanSpace.proj i_last : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) Z :=
      (EuclideanSpace.proj i_last : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
    have h2 : HasFDerivAt (fun W : EuclideanSpace ℝ (Fin n) ↦ A * W i_last ^ 2)
        ((2 * A * Z i_last) •
          (EuclideanSpace.proj i_last : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) Z := by
      have hsq : HasFDerivAt (fun W : EuclideanSpace ℝ (Fin n) ↦ W i_last ^ 2)
          ((2 * Z i_last) •
            (EuclideanSpace.proj i_last : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) Z := by
        simpa [pow_one, mul_comm, smul_smul] using h1.pow 2
      simpa [smul_smul, mul_assoc, mul_left_comm, mul_comm] using hsq.const_mul A
    have hsum : HasFDerivAt
        (fun W : EuclideanSpace ℝ (Fin n) ↦
          ∑ k ∈ Finset.univ.erase i_last, (W k - X₁ k) ^ 2)
        (∑ k ∈ Finset.univ.erase i_last,
          (2 * (Z k - X₁ k)) • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) Z := by
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      have hk : HasFDerivAt (fun W : EuclideanSpace ℝ (Fin n) ↦ W k - X₁ k)
          (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) Z :=
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.sub_const (X₁ k)
      simpa [pow_one, mul_comm, smul_smul] using hk.pow 2
    have h3 : HasFDerivAt
        (fun W : EuclideanSpace ℝ (Fin n) ↦
          B * ((∑ k ∈ Finset.univ.erase i_last, (W k - X₁ k) ^ 2) + (S₁ - S)))
        (∑ k ∈ Finset.univ.erase i_last,
          (2 * B * (Z k - X₁ k)) •
            (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) Z := by
      have h3' := (hsum.add_const (S₁ - S)).const_mul B
      convert h3' using 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul]; ring_nf
    exact ((h1.add h2).sub h3).const_mul c₀
  have hfd1_eq : fderiv ℝ φ = Dφ := funext fun Z ↦ (hfd1 Z).fderiv
  let projL : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun k ↦ (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  let D2 : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    c₀ • (((2 * A) • (projL i_last).smulRight (projL i_last)) -
      ∑ k ∈ Finset.univ.erase i_last, (2 * B) • ((projL k).smulRight (projL k)))
  have hfd2 : HasFDerivAt Dφ D2 Y := by
    have h1 : HasFDerivAt
        (fun Z : EuclideanSpace ℝ (Fin n) ↦ (2 * A * Z i_last) • projL i_last)
        ((2 * A) • (projL i_last).smulRight (projL i_last)) Y := by
      have hl : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin n) ↦ 2 * A * Z i_last)
          ((2 * A) • projL i_last) Y :=
        (projL i_last).hasFDerivAt.const_mul (2 * A)
      convert hl.smul_const (projL i_last) using 1
      ext v w; simp [ContinuousLinearMap.smulRight_apply]; ring
    have hsum : HasFDerivAt
        (fun Z : EuclideanSpace ℝ (Fin n) ↦
          ∑ k ∈ Finset.univ.erase i_last, (2 * B * (Z k - X₁ k)) • projL k)
        (∑ k ∈ Finset.univ.erase i_last,
          (2 * B) • ((projL k).smulRight (projL k))) Y := by
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      have hl : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin n) ↦ 2 * B * (Z k - X₁ k))
          ((2 * B) • projL k) Y :=
        ((projL k).hasFDerivAt.sub_const (X₁ k)).const_mul (2 * B)
      convert hl.smul_const (projL k) using 1
      ext v w; simp [ContinuousLinearMap.smulRight_apply]; ring
    have h0 := (hasFDerivAt_const (projL i_last) Y).add h1
    rw [zero_add] at h0
    exact (h0.sub hsum).const_smul c₀
  have hhess : ∀ i j, hessianMatrix φ Y i j =
      c₀ * (2 * A * (if i = i_last then 1 else 0) * (if j = i_last then 1 else 0) -
        2 * B * ∑ k ∈ Finset.univ.erase i_last,
          (if i = k then 1 else 0) * (if j = k then 1 else 0)) := fun i j ↦ by
    rw [hessianMatrix_apply, hfd1_eq, hfd2.fderiv]
    simp only [D2, projL, FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_sum, Pi.smul_apply,
      Pi.sub_apply, Finset.sum_apply, ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj,
      PiLp.proj_apply, PiLp.single_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    congr 1; congr 1
    · by_cases hi : i = i_last
      · subst hi; by_cases hj : j = i
        · subst hj; simp only [↓reduceIte, mul_one]
        · simp only [hj, Ne.symm hj, ↓reduceIte, mul_zero]
      · simp only [hi, Ne.symm hi, ↓reduceIte, mul_zero, zero_mul]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hi : i = k
      · subst hi; by_cases hj : j = i
        · subst hj; simp only [↓reduceIte, mul_one]
        · simp only [hj, Ne.symm hj, ↓reduceIte, mul_zero]
      · simp only [hi, Ne.symm hi, ↓reduceIte, mul_zero, zero_mul]
  simp_rw [hhess]
  have hterm1 : ∑ i : Fin n, ∑ j : Fin n,
      M i j * (c₀ * (2 * A * (if i = i_last then 1 else 0) * (if j = i_last then 1 else 0))) =
      c₀ * (2 * A * M i_last i_last) := by
    simp; ring
  have hterm2 : ∑ i : Fin n, ∑ j : Fin n,
      M i j * (c₀ * (2 * B * ∑ k ∈ Finset.univ.erase i_last,
        (if i = k then 1 else 0) * (if j = k then 1 else 0))) =
      c₀ * (2 * B * ∑ k ∈ Finset.univ.erase i_last, M k k) := by
    have hinner : ∀ i j : Fin n,
        M i j * (c₀ * (2 * B * ∑ k ∈ Finset.univ.erase i_last,
          (if i = k then 1 else 0) * (if j = k then 1 else 0))) =
        ∑ k ∈ Finset.univ.erase i_last,
          M i j * (c₀ * (2 * B * ((if i = k then 1 else 0) * (if j = k then 1 else 0)))) :=
      fun i j ↦ by simp only [Finset.mul_sum]
    simp_rw [hinner]
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ k ∈ Finset.univ.erase i_last,
            M i j * (c₀ * (2 * B * ((if i = k then 1 else 0) * (if j = k then 1 else 0))))
        = ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i_last, ∑ j : Fin n,
            M i j * (c₀ * (2 * B * ((if i = k then 1 else 0) * (if j = k then 1 else 0)))) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k ∈ Finset.univ.erase i_last, ∑ i : Fin n, ∑ j : Fin n,
            M i j * (c₀ * (2 * B * ((if i = k then 1 else 0) * (if j = k then 1 else 0)))) :=
          Finset.sum_comm
      _ = ∑ k ∈ Finset.univ.erase i_last, c₀ * (2 * B * M k k) := by
          refine Finset.sum_congr rfl fun k _ ↦ by simp; ring
      _ = c₀ * (2 * B * ∑ k ∈ Finset.univ.erase i_last, M k k) := by
          rw [Finset.mul_sum, Finset.mul_sum]
  calc ∑ i : Fin n, ∑ j : Fin n,
        M i j * (c₀ * (2 * A * (if i = i_last then 1 else 0) * (if j = i_last then 1 else 0) -
          2 * B * ∑ k ∈ Finset.univ.erase i_last,
            (if i = k then 1 else 0) * (if j = k then 1 else 0)))
      = (∑ i, ∑ j, M i j * (c₀ * (2 * A * (if i = i_last then 1 else 0) *
          (if j = i_last then 1 else 0)))) -
        (∑ i, ∑ j, M i j * (c₀ * (2 * B * ∑ k ∈ Finset.univ.erase i_last,
          (if i = k then 1 else 0) * (if j = k then 1 else 0)))) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
    _ = c₀ * (2 * A * M i_last i_last) -
          c₀ * (2 * B * ∑ k ∈ Finset.univ.erase i_last, M k k) := by rw [hterm1, hterm2]
    _ = c₀ * (2 * A * M i_last i_last -
          2 * B * ∑ k ∈ Finset.univ.erase i_last, M k k) := by ring

/-- Parabolic rescaling of `L_a v` on the flat half-ball: `w(Y, S) = r⁻¹ u(x₀ + r • Y, t₀ + r² S)`
scales the parabolic operator by `r`. -/
theorem rescale_op_halfBall {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ r : ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hr : 0 < r) {X : EuclideanSpace ℝ (Fin n)} {S : ℝ}
    (hu_at : ContDiffAt ℝ 2 (uncurry u) (x₀ + r • X, t₀ + r ^ 2 * S)) :
    deriv (fun τ ↦ r⁻¹ * u (x₀ + r • X) (t₀ + r ^ 2 * τ)) S -
        ∑ i, ∑ j, a (x₀ + r • X) (t₀ + r ^ 2 * S) i j *
          hessianMatrix (fun Y ↦ r⁻¹ * u (x₀ + r • Y) (t₀ + r ^ 2 * S)) X i j =
      r * (deriv (u (x₀ + r • X)) (t₀ + r ^ 2 * S) -
        ∑ i, ∑ j, a (x₀ + r • X) (t₀ + r ^ 2 * S) i j *
          hessianMatrix (fun y ↦ u y (t₀ + r ^ 2 * S)) (x₀ + r • X) i j) := by
  have hdt : deriv (fun τ ↦ r⁻¹ * u (x₀ + r • X) (t₀ + r ^ 2 * τ)) S =
      r * deriv (u (x₀ + r • X)) (t₀ + r ^ 2 * S) := by
    have hu_t : DifferentiableAt ℝ (u (x₀ + r • X)) (t₀ + r ^ 2 * S) :=
      (contDiffAt_time_of_uncurry hu_at).differentiableAt (by decide)
    have hlin : HasDerivAt (fun τ : ℝ ↦ t₀ + r ^ 2 * τ) (r ^ 2) S := by
      simpa using ((hasDerivAt_id S).const_mul (r ^ 2)).const_add t₀
    have hd := ((hu_t.hasDerivAt.comp S hlin).const_mul r⁻¹).deriv
    change deriv (fun τ ↦ r⁻¹ * u (x₀ + r • X) (t₀ + r ^ 2 * τ)) S = _ at hd
    rw [hd]; field_simp [hr.ne']
  have hhess : ∀ i j, hessianMatrix (fun Y ↦ r⁻¹ * u (x₀ + r • Y) (t₀ + r ^ 2 * S)) X i j =
      r * hessianMatrix (fun y ↦ u y (t₀ + r ^ 2 * S)) (x₀ + r • X) i j := fun i j ↦ by
    have hu_x : ContDiffAt ℝ 2 (fun y ↦ u y (t₀ + r ^ 2 * S)) (x₀ + r • X) :=
      contDiffAt_space_of_uncurry hu_at
    have haff : ∀ Y, HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin n) ↦ x₀ + r • Z)
        (r • ContinuousLinearMap.id ℝ _) Y := fun Y ↦ by
      simpa using ((hasFDerivAt_id Y).const_smul r).const_add x₀
    have hfd1 : fderiv ℝ (fun Y ↦ r⁻¹ * u (x₀ + r • Y) (t₀ + r ^ 2 * S)) =ᶠ[𝓝 X]
        fun Y ↦ fderiv ℝ (fun y ↦ u y (t₀ + r ^ 2 * S)) (x₀ + r • Y) := by
      have hcont : Continuous (fun Y : EuclideanSpace ℝ (Fin n) ↦ x₀ + r • Y) := by fun_prop
      filter_upwards [hcont.continuousAt.eventually (hu_x.eventually (by decide))] with Y hY
      have hd1 := (((hY.differentiableAt (by decide)).hasFDerivAt.comp Y (haff Y)).const_mul
        r⁻¹).fderiv
      change fderiv ℝ (fun Z ↦ r⁻¹ * u (x₀ + r • Z) (t₀ + r ^ 2 * S)) Y = _ at hd1
      rw [hd1]; ext w
      simp [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hr.ne']
    rw [hessianMatrix_apply, hfd1.fderiv_eq]
    have hfd2_at : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ u y (t₀ + r ^ 2 * S))) (x₀ + r • X) :=
      (hu_x.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    have hd2 := (hfd2_at.hasFDerivAt.comp X (haff X)).fderiv
    change fderiv ℝ (fun Y ↦ fderiv ℝ (fun y ↦ u y (t₀ + r ^ 2 * S)) (x₀ + r • Y)) X = _ at hd2
    rw [hd2]
    simp [hessianMatrix_apply, smul_eq_mul]
  rw [hdt]
  simp_rw [hhess]
  rw [mul_sub]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end Helpers

/-! ### Krylov boundary Harnack inequality -/

section KrylovBoundaryHarnack

/-- Positivity propagation down to the flat boundary `{y_n = 0}`: combines
`parabolic_weak_harnack_convex` on a thin strip height `h(n, lam, Lam) ≤ 1 / 8` with the
quadratic boundary barrier and `parabolic_comparison_compact`. -/
private theorem krylov_boundary_pos_prop (hn : 0 < n) {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    let c_half : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • EuclideanSpace.single i_last 1
    let Ω_half : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1 ∩ {y | 0 < y i_last}
    let Ω_half_cl : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1 ∩ {y | 0 ≤ y i_last}
    ∃ c_b ε_b : ℝ, 0 < c_b ∧ 0 < ε_b ∧
      ∀ {f₀ : ℝ}
        {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
        {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        0 ≤ f₀ → f₀ ≤ ε_b →
        (∀ x ∈ Ω_half, ∀ t ∈ Ioo (-1 : ℝ) 0, IsUniformlyParabolicMatrix lam Lam (a x t)) →
        ContinuousOn (uncurry v) (Ω_half_cl ×ˢ Icc (-1 : ℝ) 0) →
        ContDiffOn ℝ 2 (uncurry v) (Ω_half ×ˢ Ioo (-1 : ℝ) 0) →
        (∀ x ∈ Ω_half_cl, ∀ t ∈ Icc (-1 : ℝ) 0, 0 ≤ v x t) →
        (∀ x ∈ Ω_half, ∀ t ∈ Ioo (-1 : ℝ) 0,
          -f₀ ≤ deriv (v x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ v y t) x i j) →
        ENNReal.ofReal (1 / 2 : ℝ) * volume (ball c_half (1 / 8) ×ˢ Ioo (-1 : ℝ) (-1 / 2)) ≤
          volume ({z ∈ ball c_half (1 / 8) ×ˢ Ioo (-1 : ℝ) (-1 / 2) | 1 ≤ v z.1 z.2}) →
        ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) ∩ {y | 0 ≤ y i_last},
          ∀ t ∈ Icc (-1 / 16 : ℝ) 0, c_b * x i_last ≤ v x t := by
  intro i_last c_half Ω_half Ω_half_cl
  have hLam_pos : 0 < Lam := hlam.trans_le hLam
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hden_pos : 0 < 64 * (1 + 2 * (n : ℝ) * Lam) := by positivity
  let h : ℝ := min (1 / 8) (Real.sqrt (lam / (64 * (1 + 2 * (n : ℝ) * Lam))))
  have hh_pos : 0 < h := lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos hlam hden_pos))
  have hh_le : h ≤ 1 / 8 := min_le_left _ _
  have hh_sq : h ^ 2 ≤ lam / (64 * (1 + 2 * (n : ℝ) * Lam)) := by
    have h1 : h ≤ Real.sqrt (lam / (64 * (1 + 2 * (n : ℝ) * Lam))) := min_le_right _ _
    calc h ^ 2 ≤ Real.sqrt (lam / (64 * (1 + 2 * (n : ℝ) * Lam))) ^ 2 :=
          pow_le_pow_left₀ hh_pos.le h1 2
      _ = lam / (64 * (1 + 2 * (n : ℝ) * Lam)) := Real.sq_sqrt (div_pos hlam hden_pos).le
  let B : ℝ := 64 * h
  let A : ℝ := B * (1 + 2 * (n : ℝ) * Lam) / lam
  have hB_pos : 0 < B := by positivity
  have hA_pos : 0 < A := by positivity
  have hAh_le : A * h ≤ 1 := by
    have hmul : 64 * (1 + 2 * (n : ℝ) * Lam) * h ^ 2 ≤ lam := by
      have := (le_div_iff₀ hden_pos).mp hh_sq
      linarith only [this]
    have hAh_eq : A * h = 64 * (1 + 2 * (n : ℝ) * Lam) * h ^ 2 / lam := by
      dsimp only [A, B]; ring
    rw [hAh_eq, div_le_one hlam]
    exact hmul
  have hAh2_le : A * h ^ 2 ≤ h := by
    calc A * h ^ 2 = (A * h) * h := by ring
      _ ≤ 1 * h := mul_le_mul_of_nonneg_right hAh_le hh_pos.le
      _ = h := one_mul h
  obtain ⟨c_wh, ε_wh, hc_wh, hε_wh, hwh⟩ := parabolic_weak_harnack_convex (n := n) hn hlam hLam
    (α₀ := 1 / 2) (ρ_bot := 1 / 8) (δ_margin := h / 2) (D_diam := 5 / 4)
    (by norm_num) (by norm_num) (by positivity) (by norm_num)
  have hΩ_open : IsOpen Ω_half :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj i_last).continuous)
  have hΩ_conv : Convex ℝ Ω_half := by
    refine (convex_ball 0 1).inter fun x hx y hy α β hα hβ hαβ ↦ ?_
    change 0 < α * x i_last + β * y i_last
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · rw [zero_add] at hαβ; rw [hαβ, zero_mul, zero_add, one_mul]; exact hy
    · have hx' : 0 < x i_last := hx
      have hy' : 0 < y i_last := hy
      nlinarith only [hα_pos, hβ, hx', hy']
  have hc_norm : ‖c_half‖ = 1 / 2 := by
    dsimp only [c_half]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), EuclideanSpace.orthonormal_single.1 i_last,
      mul_one]
  have hc_last : c_half i_last = 1 / 2 := by simp [c_half]
  refine ⟨4 * c_wh, min ε_wh (32 * c_wh), by positivity, lt_min hε_wh (by positivity), ?_⟩
  intro f₀ a v hf₀ hf₀_le ha hv_cont hv_cd hv_nn hv_super hmeas
  have hsub_cl : Ω_half ⊆ Ω_half_cl := fun y hy ↦ by
    have hy' : 0 < y i_last := hy.2
    exact ⟨hy.1, hy'.le⟩
  have hwh_top : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩ {y | h ≤ y i_last},
      ∀ t ∈ Icc (-1 / 4 : ℝ) 0, c_wh ≤ v x t := by
    refine hwh hΩ_open hΩ_conv hf₀ (hf₀_le.trans (min_le_left _ _)) ?_ ?_ ha
      (hv_cont.mono (prod_mono hsub_cl Subset.rfl)) hv_cd
      (fun x hx t ht ↦ hv_nn x (hsub_cl hx) t ht) hv_super hmeas
    · intro x hx
      have hdx : ‖x - c_half‖ ≤ 3 / 16 := by
        have h1 : ‖x - c_half‖ ≤ 1 / 8 + h / 2 := by simpa [mem_closedBall, dist_eq_norm] using hx
        linarith only [h1, hh_le]
      refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
      · have h1 := norm_add_le (x - c_half) c_half; rw [sub_add_cancel] at h1
        linarith only [h1, hdx, hc_norm]
      · change 0 < x i_last
        have h1 : |x i_last - c_half i_last| ≤ ‖x - c_half‖ :=
          PiLp.norm_apply_le (x - c_half) i_last
        linarith only [(abs_le.mp h1).1, hdx, hc_last]
    · intro x ⟨hx_b, hx_l⟩
      have hx_n : ‖x‖ ≤ 3 / 4 := by simpa [mem_closedBall_zero_iff] using hx_b
      refine ⟨fun y hy ↦ ?_, ?_⟩
      · have hdy : ‖y - x‖ ≤ h / 2 := by simpa [mem_closedBall, dist_eq_norm] using hy
        refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
        · have h1 := norm_add_le (y - x) x; rw [sub_add_cancel] at h1
          linarith only [h1, hdy, hx_n, hh_le]
        · change 0 < y i_last
          have h1 : |y i_last - x i_last| ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) i_last
          have hxl : h ≤ x i_last := hx_l
          linarith only [(abs_le.mp h1).1, hdy, hxl, hh_pos]
      · have h1 := norm_sub_le x c_half; linarith only [h1, hx_n, hc_norm]
  intro X₁ ⟨hX₁_b, hX₁_nn_mem⟩ S₁ hS₁
  have hX₁_nn : 0 ≤ X₁ i_last := hX₁_nn_mem
  have hX₁_n : ‖X₁‖ ≤ 1 / 4 := by simpa [mem_closedBall_zero_iff] using hX₁_b
  by_cases hX₁_ge : h ≤ X₁ i_last
  · have htop := hwh_top X₁ ⟨mem_closedBall_zero_iff.mpr (by linarith only [hX₁_n]), hX₁_ge⟩
      S₁ ⟨by linarith only [hS₁.1], hS₁.2⟩
    have hX₁_le_q : X₁ i_last ≤ 1 / 4 :=
      (le_abs_self _).trans ((PiLp.norm_apply_le X₁ i_last).trans hX₁_n)
    nlinarith only [htop, hX₁_le_q, hc_wh]
  · have hX₁_lt : X₁ i_last < h := lt_of_not_ge hX₁_ge
    let c₀ : ℝ := c_wh / (2 * h)
    have hc₀_pos : 0 < c₀ := by positivity
    let φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun Y S ↦
      c₀ * (Y i_last + A * Y i_last ^ 2 -
        B * ((∑ k ∈ Finset.univ.erase i_last, (Y k - X₁ k) ^ 2) + (S₁ - S)))
    let K_h : Set (EuclideanSpace ℝ (Fin n)) :=
      {Y | (∑ k ∈ Finset.univ.erase i_last, (Y k - X₁ k) ^ 2) ≤ (3 / 16 : ℝ) ^ 2 ∧
        0 ≤ Y i_last ∧ Y i_last ≤ h}
    have hKh_norm : ∀ Y ∈ K_h, ‖Y‖ < 1 / 2 := fun Y hY ↦ by
      have hdiff_sq : ‖Y - X₁‖ ^ 2 < (1 / 4 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsplit : ∑ k : Fin n, ‖(Y - X₁) k‖ ^ 2 =
            (∑ k ∈ Finset.univ.erase i_last, (Y k - X₁ k) ^ 2) + (Y i_last - X₁ i_last) ^ 2 := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i_last)]
          congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs, sq_abs]
          · simp [Real.norm_eq_abs, sq_abs]
        rw [hsplit]
        have hlast : (Y i_last - X₁ i_last) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          have hab : |Y i_last - X₁ i_last| ≤ 1 / 8 :=
            abs_le.mpr ⟨by linarith only [hY.2.1, hX₁_lt, hh_le],
              by linarith only [hY.2.2, hX₁_nn, hh_le]⟩
          nlinarith only [sq_abs (Y i_last - X₁ i_last), hab, abs_nonneg (Y i_last - X₁ i_last)]
        have hY1 : (∑ k ∈ Finset.univ.erase i_last, (Y k - X₁ k) ^ 2) ≤ (3 / 16 : ℝ) ^ 2 := hY.1
        nlinarith only [hY1, hlast]
      have hdiff : ‖Y - X₁‖ < 1 / 4 := by nlinarith only [hdiff_sq, norm_nonneg (Y - X₁)]
      have htri := norm_add_le (Y - X₁) X₁; rw [sub_add_cancel] at htri
      linarith only [htri, hdiff, hX₁_n]
    have hKh_closed : IsClosed K_h := by
      have hc1 : Continuous (fun Y : EuclideanSpace ℝ (Fin n) ↦
          ∑ k ∈ Finset.univ.erase i_last, (Y k - X₁ k) ^ 2) := by fun_prop
      exact (isClosed_le hc1 continuous_const).inter
        ((isClosed_le continuous_const (EuclideanSpace.proj i_last).continuous).inter
          (isClosed_le (EuclideanSpace.proj i_last).continuous continuous_const))
    have hKh_compact : IsCompact K_h :=
      Metric.isCompact_of_isClosed_isBounded hKh_closed
        ((isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mpr
          ⟨1 / 2, fun Y hY ↦ mem_closedBall_zero_iff.mpr (hKh_norm Y hY).le⟩)
    have hKh_sub_cl : K_h ⊆ Ω_half_cl := fun Y hY ↦
      ⟨mem_ball_zero_iff.mpr (by linarith only [hKh_norm Y hY]), hY.2.1⟩
    have hIcc_sub : Icc (S₁ - 1 / 16) S₁ ⊆ Icc (-1 / 4 : ℝ) 0 := fun S hS ↦
      ⟨by linarith only [hS.1, hS₁.1], hS.2.trans hS₁.2⟩
    have hIcc_sub1 : Icc (S₁ - 1 / 16) S₁ ⊆ Icc (-1 : ℝ) 0 := fun S hS ↦
      ⟨by linarith only [hS.1, hS₁.1], hS.2.trans hS₁.2⟩
    have hIoo_sub1 : Ioo (S₁ - 1 / 16) S₁ ⊆ Ioo (-1 : ℝ) 0 := fun S hS ↦
      ⟨by linarith only [hS.1, hS₁.1], lt_of_lt_of_le hS.2 hS₁.2⟩
    have hint_sub : interior K_h ⊆ Ω_half := fun Y hY ↦ by
      have hY_mem : Y ∈ K_h := interior_subset hY
      refine ⟨mem_ball_zero_iff.mpr (by linarith only [hKh_norm Y hY_mem]), ?_⟩
      change 0 < Y i_last
      rcases eq_or_lt_of_le hY_mem.2.1 with h0 | hpos
      · exfalso
        rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hY
        obtain ⟨ε, hε, hball⟩ := hY
        let Y' : EuclideanSpace ℝ (Fin n) := Y - (ε / 2) • EuclideanSpace.single i_last 1
        have hY'_mem : Y' ∈ K_h := hball (by
          rw [mem_ball, dist_eq_norm]
          have hsub : Y' - Y = -((ε / 2) • EuclideanSpace.single i_last 1) := by
            dsimp only [Y']; abel
          rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
            EuclideanSpace.orthonormal_single.1 i_last, mul_one]
          linarith only [hε])
        have hneg : Y' i_last < 0 := by
          dsimp only [Y']; simp [← h0]; linarith only [hε]
        linarith only [hY'_mem.2.1, hneg]
      · exact hpos
    have hφ_cont : ContinuousOn (uncurry φ) (K_h ×ˢ Icc (S₁ - 1 / 16) S₁) := by
      have hcont : Continuous (uncurry φ) := by
        dsimp only [uncurry, φ]
        fun_prop
      exact hcont.continuousOn
    have hquad_pos : ∀ Y ∈ interior K_h, ∀ S ∈ Ioo (S₁ - 1 / 16) S₁,
        ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ (a Y S).toQuadraticForm' ξ := fun Y hY S hS ξ ↦ by
      have hpa := ha Y (hint_sub hY) S (hIoo_sub1 hS)
      obtain ⟨-, -, -, hq⟩ := isUniformlyParabolicMatrix_iff.mp hpa
      have hlow := (hq ξ).1
      have hnn : 0 ≤ lam * ‖ξ‖ ^ 2 := by positivity
      have hsum : (a Y S).toQuadraticForm' ξ =
          ∑ i, ∑ j, a Y S i j * ξ i * ξ j := by
        simp [Matrix.toQuadraticForm'_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc,
          mul_left_comm]
      rw [hsum]
      exact hnn.trans hlow
    have hcomp := parabolic_comparison_compact hKh_compact (by linarith : S₁ - 1 / 16 ≤ S₁)
      hquad_pos (hv_cont.mono (prod_mono hKh_sub_cl hIcc_sub1)) hφ_cont
      (fun Y hY S hS ↦ contDiffAt_space_of_uncurry
        (hv_cd.contDiffAt ((hΩ_open.prod isOpen_Ioo).mem_nhds (x := (Y, S))
          ⟨hint_sub hY, hIoo_sub1 hS⟩)))
      (fun Y _ S _ ↦ (hessianMatrix_quad_boundary_barrier i_last X₁ c₀ A B S₁ S Y).1)
      (fun Y hY S hS ↦ (contDiffAt_time_of_uncurry
        (hv_cd.contDiffAt ((hΩ_open.prod isOpen_Ioo).mem_nhds (x := (Y, S))
          ⟨hint_sub hY, hIoo_sub1 hS⟩))).differentiableAt (by decide))
      (fun Y _ S _ ↦ by
        have hdt : HasDerivAt (φ Y) (c₀ * B) S := by
          have h1 : HasDerivAt (fun τ : ℝ ↦ S₁ - τ) (-1) S := by
            simpa using (hasDerivAt_id S).const_sub S₁
          have h2 := (((h1.const_add (∑ k ∈ Finset.univ.erase i_last, (Y k - X₁ k) ^ 2)).const_mul
            B).const_sub (Y i_last + A * Y i_last ^ 2)).const_mul c₀
          convert h2 using 1; ring
        exact hdt.differentiableAt)
      (fun Y hY S hS ↦ by
        have hdt : deriv (φ Y) S = c₀ * B := by
          have h1 : HasDerivAt (fun τ : ℝ ↦ S₁ - τ) (-1) S := by
            simpa using (hasDerivAt_id S).const_sub S₁
          have h2 := (((h1.const_add (∑ k ∈ Finset.univ.erase i_last, (Y k - X₁ k) ^ 2)).const_mul
            B).const_sub (Y i_last + A * Y i_last ^ 2)).const_mul c₀
          convert h2.deriv using 1; ring
        have hhess := (hessianMatrix_quad_boundary_barrier i_last X₁ c₀ A B S₁ S Y).2 (a Y S)
        have hpa := ha Y (hint_sub hY) S (hIoo_sub1 hS)
        have ha_last : lam ≤ a Y S i_last i_last := diag_ge_of_uniformlyParabolic hpa i_last
        have ha_sum : ∑ k ∈ Finset.univ.erase i_last, a Y S k k ≤ (n : ℝ) * Lam := by
          calc ∑ k ∈ Finset.univ.erase i_last, a Y S k k
              ≤ ∑ _k ∈ Finset.univ.erase i_last, Lam :=
                Finset.sum_le_sum fun k _ ↦ hpa.diag_le k
            _ ≤ ∑ _k : Fin n, Lam :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ hLam_pos.le)
            _ = (n : ℝ) * Lam := by simp
        have hAlam : A * lam = B * (1 + 2 * (n : ℝ) * Lam) := by
          dsimp only [A]; exact div_mul_cancel₀ _ hlam.ne'
        have hc₀B : c₀ * B = 32 * c_wh := by
          dsimp only [c₀, B]; field_simp [hh_pos.ne']; ring
        have hLφ : deriv (φ Y) S - ∑ i, ∑ j, a Y S i j * hessianMatrix (fun Z ↦ φ Z S) Y i j ≤
            -32 * c_wh := by
          rw [hdt, hhess]
          have h1 : 2 * A * lam ≤ 2 * A * a Y S i_last i_last :=
            mul_le_mul_of_nonneg_left ha_last (by positivity)
          have h2 : 2 * B * ∑ k ∈ Finset.univ.erase i_last, a Y S k k ≤ 2 * B * ((n : ℝ) * Lam) :=
            mul_le_mul_of_nonneg_left ha_sum (by positivity)
          have hprod_nn : 0 ≤ B * ((n : ℝ) * Lam) := by positivity
          have h3 : B - (2 * A * a Y S i_last i_last -
              2 * B * ∑ k ∈ Finset.univ.erase i_last, a Y S k k) ≤ -B := by
            linarith only [h1, h2, hAlam, hprod_nn]
          have h4 := mul_le_mul_of_nonneg_left h3 hc₀_pos.le
          linarith only [h4, hc₀B]
        have hf₀_32 : f₀ ≤ 32 * c_wh := hf₀_le.trans (min_le_right _ _)
        have hLv := hv_super Y (hint_sub hY) S (hIoo_sub1 hS)
        linarith only [hLφ, hf₀_32, hLv])
      (fun Y hY ↦ by
        have hpoly : Y i_last + A * Y i_last ^ 2 ≤ 2 * h := by
          have hsq : Y i_last ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hY.2.1 hY.2.2 2
          nlinarith only [hY.2.2, hsq, hA_pos, hAh2_le]
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.erase i_last, (Y k - X₁ k) ^ 2 :=
          Finset.sum_nonneg fun k _ ↦ sq_nonneg _
        have hBterm : 4 * h ≤ B * ((∑ k ∈ Finset.univ.erase i_last, (Y k - X₁ k) ^ 2) +
            (S₁ - (S₁ - 1 / 16))) := by
          have : S₁ - (S₁ - 1 / 16) = 1 / 16 := by ring
          rw [this]; dsimp only [B]; nlinarith only [hsum_nn, hh_pos]
        have hφ_le : φ Y (S₁ - 1 / 16) ≤ 0 := by
          dsimp only [φ]
          exact mul_nonpos_of_nonneg_of_nonpos hc₀_pos.le (by linarith only [hpoly, hBterm, hh_pos])
        exact hφ_le.trans (hv_nn Y (hKh_sub_cl hY) (S₁ - 1 / 16) (hIcc_sub1 ⟨le_rfl, by norm_num⟩)))
      (fun Y hY S hS ↦ by
        have hY_mem : Y ∈ K_h := hKh_closed.closure_eq ▸ hY.1
        have hY_nint : Y ∉ interior K_h := hY.2
        have hU_open : IsOpen {Z : EuclideanSpace ℝ (Fin n) |
            (∑ k ∈ Finset.univ.erase i_last, (Z k - X₁ k) ^ 2) < (3 / 16 : ℝ) ^ 2 ∧
            0 < Z i_last ∧ Z i_last < h} := by
          have hc1 : Continuous (fun Z : EuclideanSpace ℝ (Fin n) ↦
              ∑ k ∈ Finset.univ.erase i_last, (Z k - X₁ k) ^ 2) := by fun_prop
          exact (isOpen_lt hc1 continuous_const).inter
            ((isOpen_lt continuous_const (EuclideanSpace.proj i_last).continuous).inter
              (isOpen_lt (EuclideanSpace.proj i_last).continuous continuous_const))
        have hU_sub : {Z : EuclideanSpace ℝ (Fin n) |
            (∑ k ∈ Finset.univ.erase i_last, (Z k - X₁ k) ^ 2) < (3 / 16 : ℝ) ^ 2 ∧
            0 < Z i_last ∧ Z i_last < h} ⊆ K_h :=
          fun Z hZ ↦ ⟨hZ.1.le, hZ.2.1.le, hZ.2.2.le⟩
        have hnotU : ¬((∑ k ∈ Finset.univ.erase i_last, (Y k - X₁ k) ^ 2) < (3 / 16 : ℝ) ^ 2 ∧
            0 < Y i_last ∧ Y i_last < h) := fun hU ↦
          hY_nint (interior_maximal hU_sub hU_open hU)
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.erase i_last, (Y k - X₁ k) ^ 2 :=
          Finset.sum_nonneg fun k _ ↦ sq_nonneg _
        have hS_nn : 0 ≤ S₁ - S := sub_nonneg.mpr hS.2
        have hpoly : Y i_last + A * Y i_last ^ 2 ≤ 2 * h := by
          have hsq : Y i_last ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hY_mem.2.1 hY_mem.2.2 2
          nlinarith only [hY_mem.2.2, hsq, hA_pos, hAh2_le]
        by_cases hbot : Y i_last = 0
        · have hφ_le : φ Y S ≤ 0 := by
            dsimp only [φ]; rw [hbot]
            exact mul_nonpos_of_nonneg_of_nonpos hc₀_pos.le
              (by nlinarith only [hB_pos, hsum_nn, hS_nn])
          exact hφ_le.trans (hv_nn Y (hKh_sub_cl hY_mem) S (hIcc_sub1 hS))
        · by_cases htop : Y i_last = h
          · have hv_ge := hwh_top Y ⟨mem_closedBall_zero_iff.mpr
                (by linarith only [hKh_norm Y hY_mem]),
                by change h ≤ Y i_last; linarith only [htop]⟩ S (hIcc_sub hS)
            have hφ_le : φ Y S ≤ c_wh := by
              dsimp only [φ]
              have h1 : Y i_last + A * Y i_last ^ 2 -
                  B * ((∑ k ∈ Finset.univ.erase i_last, (Y k - X₁ k) ^ 2) + (S₁ - S)) ≤ 2 * h := by
                nlinarith only [hpoly, hB_pos, hsum_nn, hS_nn]
              have h2 := mul_le_mul_of_nonneg_left h1 hc₀_pos.le
              have h3 : c₀ * (2 * h) = c_wh := by
                dsimp only [c₀]; exact div_mul_cancel₀ _ (by positivity)
              linarith only [h2, h3]
            exact hφ_le.trans hv_ge
          · have hlat_eq : (∑ k ∈ Finset.univ.erase i_last, (Y k - X₁ k) ^ 2) =
                (3 / 16 : ℝ) ^ 2 := by
              have hlt1 : 0 < Y i_last := lt_of_le_of_ne hY_mem.2.1 (Ne.symm hbot)
              have hlt2 : Y i_last < h := lt_of_le_of_ne hY_mem.2.2 htop
              have hge : (3 / 16 : ℝ) ^ 2 ≤ ∑ k ∈ Finset.univ.erase i_last, (Y k - X₁ k) ^ 2 :=
                le_of_not_gt fun hlt ↦ hnotU ⟨hlt, hlt1, hlt2⟩
              exact le_antisymm hY_mem.1 hge
            have hφ_le : φ Y S ≤ 0 := by
              dsimp only [φ]; rw [hlat_eq]
              have hBge : (9 / 4 : ℝ) * h ≤ B * ((3 / 16 : ℝ) ^ 2 + (S₁ - S)) := by
                dsimp only [B]; nlinarith only [hh_pos, hS_nn]
              exact mul_nonpos_of_nonneg_of_nonpos hc₀_pos.le
                (by linarith only [hpoly, hBge, hh_pos])
            exact hφ_le.trans (hv_nn Y (hKh_sub_cl hY_mem) S (hIcc_sub1 hS)))
    have hX₁_mem : X₁ ∈ K_h := by
      refine ⟨?_, hX₁_nn, hX₁_lt.le⟩
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      positivity
    have hv_ge := hcomp X₁ hX₁_mem S₁ ⟨by norm_num, le_rfl⟩
    have hφ_val : φ X₁ S₁ = c₀ * (X₁ i_last + A * X₁ i_last ^ 2) := by
      dsimp only [φ]; simp
    have hc₀_ge : 4 * c_wh ≤ c₀ := by
      dsimp only [c₀]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * h)]
      nlinarith only [hc_wh, hh_le]
    calc 4 * c_wh * X₁ i_last ≤ c₀ * X₁ i_last := mul_le_mul_of_nonneg_right hc₀_ge hX₁_nn
      _ ≤ c₀ * (X₁ i_last + A * X₁ i_last ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [hA_pos, sq_nonneg (X₁ i_last)]) hc₀_pos.le
      _ = φ X₁ S₁ := hφ_val.symm
      _ ≤ v X₁ S₁ := hv_ge

/-- Single-scale Krylov boundary Harnack oscillation contraction on the unit half-cylinder. -/
private theorem krylov_boundary_harnack_unit (hn : 0 < n) {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    let Ω_half : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1 ∩ {y | 0 < y i_last}
    let Ω_half_cl : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1 ∩ {y | 0 ≤ y i_last}
    ∃ θ_b ε_step : ℝ, 0 < θ_b ∧ θ_b ≤ 1 / 2 ∧ 0 < ε_step ∧
      ∀ {f₀ m M : ℝ}
        {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
        {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        0 ≤ f₀ → 0 < M - m → f₀ ≤ ε_step * (M - m) →
        (∀ x ∈ Ω_half, ∀ t ∈ Ioo (-1 : ℝ) 0, IsUniformlyParabolicMatrix lam Lam (a x t)) →
        ContinuousOn (uncurry u) (Ω_half_cl ×ˢ Icc (-1 : ℝ) 0) →
        ContDiffOn ℝ 2 (uncurry u) (Ω_half ×ˢ Ioo (-1 : ℝ) 0) →
        (∀ x ∈ Ω_half_cl, ∀ t ∈ Icc (-1 : ℝ) 0, m * x i_last ≤ u x t ∧ u x t ≤ M * x i_last) →
        (∀ x ∈ Ω_half, ∀ t ∈ Ioo (-1 : ℝ) 0,
          |deriv (u x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j| ≤ f₀) →
        ∃ m' M' : ℝ, m ≤ m' ∧ M' ≤ M ∧ M' - m' = (1 - θ_b) * (M - m) ∧
          ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) ∩ {y | 0 ≤ y i_last},
            ∀ t ∈ Icc (-1 / 16 : ℝ) 0, m' * x i_last ≤ u x t ∧ u x t ≤ M' * x i_last := by
  intro i_last Ω_half Ω_half_cl
  let c_half : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • EuclideanSpace.single i_last 1
  obtain ⟨c_b, ε_b, hc_b, hε_b, hprop⟩ := krylov_boundary_pos_prop (n := n) hn hlam hLam
  let θ_b : ℝ := min (1 / 2) ((3 / 16 : ℝ) * c_b)
  have hθ_pos : 0 < θ_b := lt_min (by norm_num) (by positivity)
  let ε_step : ℝ := (3 / 16 : ℝ) * ε_b
  refine ⟨θ_b, ε_step, hθ_pos, min_le_left _ _, by positivity, ?_⟩
  intro f₀ m M a u hf₀ hω hf₀_le ha hu_cont hu_cd hbd hpde
  let osc : ℝ := M - m
  have hosc_pos : 0 < osc := hω
  let Q_bot : Set (EuclideanSpace ℝ (Fin n) × ℝ) := ball c_half (1 / 8) ×ˢ Ioo (-1 : ℝ) (-1 / 2)
  have hQ_last_ge : ∀ z ∈ Q_bot, (3 / 8 : ℝ) ≤ z.1 i_last := fun z hz ↦ by
    have hdx : ‖z.1 - c_half‖ < 1 / 8 := by simpa [mem_ball, dist_eq_norm] using hz.1
    have hc_last : c_half i_last = 1 / 2 := by simp [c_half]
    have h1 : |z.1 i_last - c_half i_last| ≤ ‖z.1 - c_half‖ :=
      PiLp.norm_apply_le (z.1 - c_half) i_last
    linarith only [(abs_le.mp h1).1, hdx, hc_last]
  let E_hi : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    {z ∈ Q_bot | ((m + M) / 2) * z.1 i_last ≤ u z.1 z.2}
  let E_lo : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    {z ∈ Q_bot | u z.1 z.2 ≤ ((m + M) / 2) * z.1 i_last}
  have hcov : Q_bot ⊆ E_hi ∪ E_lo := fun z hz ↦ by
    rcases le_total (((m + M) / 2) * z.1 i_last) (u z.1 z.2) with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  have hor : ENNReal.ofReal (1 / 2 : ℝ) * volume Q_bot ≤ volume E_hi ∨
      ENNReal.ofReal (1 / 2 : ℝ) * volume Q_bot ≤ volume E_lo := by
    by_contra h
    have h1 : volume E_hi < ENNReal.ofReal (1 / 2 : ℝ) * volume Q_bot :=
      lt_of_not_ge fun hge ↦ h (Or.inl hge)
    have h2 : volume E_lo < ENNReal.ofReal (1 / 2 : ℝ) * volume Q_bot :=
      lt_of_not_ge fun hge ↦ h (Or.inr hge)
    have hsum : volume Q_bot ≤ volume E_hi + volume E_lo :=
      (measure_mono hcov).trans (measure_union_le E_hi E_lo)
    have hlt : volume E_hi + volume E_lo <
        ENNReal.ofReal (1 / 2 : ℝ) * volume Q_bot + ENNReal.ofReal (1 / 2 : ℝ) * volume Q_bot :=
      ENNReal.add_lt_add h1 h2
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) * volume Q_bot +
        ENNReal.ofReal (1 / 2 : ℝ) * volume Q_bot = volume Q_bot := by
      rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [hhalf] at hlt
    exact (hsum.trans_lt hlt).false
  let sc : ℝ := 16 / (3 * osc)
  have hsc_pos : 0 < sc := by positivity
  have hfv_le : sc * f₀ ≤ ε_b := by
    dsimp only [sc]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 3 * osc)]
    dsimp only [ε_step, osc] at hf₀_le ⊢
    linarith only [hf₀_le]
  have hlin_hess : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      ∀ i j, hessianMatrix (fun y : EuclideanSpace ℝ (Fin n) ↦ c * y i_last) x i j = 0 := by
    intro c x i j
    have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ c * y i_last) =
        fun _ ↦ c • (EuclideanSpace.proj i_last : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      funext fun y ↦
        ((EuclideanSpace.proj i_last : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.const_mul
          c).fderiv
    rw [hessianMatrix_apply, hfd, fderiv_const_apply]; simp
  rcases hor with hhi | hlo
  · let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦ sc * (u x t - m * x i_last)
    have hv_cont : ContinuousOn (uncurry v) (Ω_half_cl ×ˢ Icc (-1 : ℝ) 0) :=
      continuousOn_const.mul (hu_cont.sub (continuousOn_const.mul
        ((EuclideanSpace.proj i_last : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
          continuous_fst).continuousOn))
    have hv_cd : ContDiffOn ℝ 2 (uncurry v) (Ω_half ×ˢ Ioo (-1 : ℝ) 0) :=
      contDiffOn_const.mul (hu_cd.sub (contDiffOn_const.mul
        ((EuclideanSpace.proj i_last : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
          contDiff_fst).contDiffOn))
    have hv_super : ∀ x ∈ Ω_half, ∀ t ∈ Ioo (-1 : ℝ) 0,
        -(sc * f₀) ≤ deriv (v x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ v y t) x i j := by
      intro x hx t ht
      have hΩ_open : IsOpen Ω_half :=
        isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj i_last).continuous)
      have hu_at : ContDiffAt ℝ 2 (uncurry u) (x, t) :=
        hu_cd.contDiffAt ((hΩ_open.prod isOpen_Ioo).mem_nhds (x := (x, t)) ⟨hx, ht⟩)
      have hu_x : ContDiffAt ℝ 2 (fun y ↦ u y t) x := contDiffAt_space_of_uncurry hu_at
      have hu_t : DifferentiableAt ℝ (u x) t :=
        (contDiffAt_time_of_uncurry hu_at).differentiableAt (by decide)
      have hdt : deriv (v x) t = sc * deriv (u x) t :=
        ((hu_t.hasDerivAt.sub_const (m * x i_last)).const_mul sc).deriv
      have hhess : ∀ i j, hessianMatrix (fun y ↦ v y t) x i j =
          sc * hessianMatrix (fun y ↦ u y t) x i j := fun i j ↦ by
        have hlin_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ m * y i_last) x :=
          (contDiff_const.mul
            (EuclideanSpace.proj i_last : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff).contDiffAt
        have hsub := lsu_hessMat_sub hu_x hlin_cd i j
        have hmul :=
          congrFun (congrFun (hessianMatrix_smul sc (fun y ↦ u y t - m * y i_last) x) i) j
        simp only [Matrix.smul_apply, smul_eq_mul] at hmul
        have heq : (fun y ↦ v y t) = sc • fun y ↦ u y t - m * y i_last := rfl
        rw [heq, hmul, hsub, hlin_hess m x i j, sub_zero]
      rw [hdt]; simp_rw [hhess]
      have hsum : ∑ i, ∑ j, a x t i j * (sc * hessianMatrix (fun y ↦ u y t) x i j) =
          sc * ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum, ← mul_sub]
      have hle := (abs_le.mp (hpde x hx t ht)).1
      nlinarith only [hle, hsc_pos]
    have hv_meas : ENNReal.ofReal (1 / 2 : ℝ) * volume Q_bot ≤
        volume {z ∈ Q_bot | 1 ≤ v z.1 z.2} := by
      refine hhi.trans (measure_mono fun z ⟨hzQ, hzu⟩ ↦ ⟨hzQ, ?_⟩)
      have hyn := hQ_last_ge z hzQ
      dsimp only [v, sc]
      rw [div_mul_eq_mul_div, one_le_div (by positivity : (0 : ℝ) < 3 * osc)]
      dsimp only [osc] at *
      nlinarith only [hzu, hyn, hosc_pos]
    have hres := hprop (by positivity) hfv_le ha hv_cont hv_cd
      (fun x hx t ht ↦ mul_nonneg hsc_pos.le (sub_nonneg.mpr (hbd x hx t ht).1))
      hv_super hv_meas
    refine ⟨m + θ_b * osc, M, by nlinarith only [hosc_pos, hθ_pos], le_rfl,
      by dsimp only [osc]; ring, fun x hx t ht ↦ ?_⟩
    have hx_cl : x ∈ Ω_half_cl := ⟨mem_ball_zero_iff.mpr
      (by have := mem_closedBall_zero_iff.mp hx.1; linarith only [this]), hx.2⟩
    have ht_1 : t ∈ Icc (-1 : ℝ) 0 := ⟨by linarith only [ht.1], ht.2⟩
    refine ⟨?_, (hbd x hx_cl t ht_1).2⟩
    have hvx := hres x hx t ht
    dsimp only [v, sc] at hvx
    have hθ_le : θ_b ≤ (3 / 16 : ℝ) * c_b := min_le_right _ _
    have hmul : (3 / 16 : ℝ) * osc * (c_b * x i_last) ≤ u x t - m * x i_last := by
      have h1 := mul_le_mul_of_nonneg_left hvx (by positivity : (0 : ℝ) ≤ (3 / 16 : ℝ) * osc)
      have h2 : (3 / 16 : ℝ) * osc * (16 / (3 * osc) * (u x t - m * x i_last)) =
          u x t - m * x i_last := by field_simp [hosc_pos.ne']
      linarith only [h1, h2]
    have hxn : 0 ≤ x i_last := hx.2
    have hox : 0 ≤ osc * x i_last := mul_nonneg hosc_pos.le hxn
    nlinarith only [hmul, hθ_le, hox]
  · let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦ sc * (M * x i_last - u x t)
    have hv_cont : ContinuousOn (uncurry v) (Ω_half_cl ×ˢ Icc (-1 : ℝ) 0) :=
      continuousOn_const.mul ((continuousOn_const.mul
        ((EuclideanSpace.proj i_last : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
          continuous_fst).continuousOn).sub hu_cont)
    have hv_cd : ContDiffOn ℝ 2 (uncurry v) (Ω_half ×ˢ Ioo (-1 : ℝ) 0) :=
      contDiffOn_const.mul ((contDiffOn_const.mul
        ((EuclideanSpace.proj i_last : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
          contDiff_fst).contDiffOn).sub hu_cd)
    have hv_super : ∀ x ∈ Ω_half, ∀ t ∈ Ioo (-1 : ℝ) 0,
        -(sc * f₀) ≤ deriv (v x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ v y t) x i j := by
      intro x hx t ht
      have hΩ_open : IsOpen Ω_half :=
        isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj i_last).continuous)
      have hu_at : ContDiffAt ℝ 2 (uncurry u) (x, t) :=
        hu_cd.contDiffAt ((hΩ_open.prod isOpen_Ioo).mem_nhds (x := (x, t)) ⟨hx, ht⟩)
      have hu_x : ContDiffAt ℝ 2 (fun y ↦ u y t) x := contDiffAt_space_of_uncurry hu_at
      have hu_t : DifferentiableAt ℝ (u x) t :=
        (contDiffAt_time_of_uncurry hu_at).differentiableAt (by decide)
      have hdt : deriv (v x) t = -(sc * deriv (u x) t) := by
        have hd := ((hu_t.hasDerivAt.const_sub (M * x i_last)).const_mul sc).deriv
        rw [hd]; ring
      have hhess : ∀ i j, hessianMatrix (fun y ↦ v y t) x i j =
          -(sc * hessianMatrix (fun y ↦ u y t) x i j) := fun i j ↦ by
        have hlin_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ M * y i_last) x :=
          (contDiff_const.mul
            (EuclideanSpace.proj i_last : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff).contDiffAt
        have hsub := lsu_hessMat_sub hlin_cd hu_x i j
        have hmul :=
          congrFun (congrFun (hessianMatrix_smul sc (fun y ↦ M * y i_last - u y t) x) i) j
        simp only [Matrix.smul_apply, smul_eq_mul] at hmul
        have heq : (fun y ↦ v y t) = sc • fun y ↦ M * y i_last - u y t := rfl
        rw [heq, hmul, hsub, hlin_hess M x i j, zero_sub, mul_neg]
      rw [hdt]; simp_rw [hhess]
      have hsum : ∑ i, ∑ j, a x t i j * -(sc * hessianMatrix (fun y ↦ u y t) x i j) =
          -(sc * ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]
      have hle := (abs_le.mp (hpde x hx t ht)).2
      nlinarith only [hle, hsc_pos]
    have hv_meas : ENNReal.ofReal (1 / 2 : ℝ) * volume Q_bot ≤
        volume {z ∈ Q_bot | 1 ≤ v z.1 z.2} := by
      refine hlo.trans (measure_mono fun z ⟨hzQ, hzu⟩ ↦ ⟨hzQ, ?_⟩)
      have hyn := hQ_last_ge z hzQ
      dsimp only [v, sc]
      rw [div_mul_eq_mul_div, one_le_div (by positivity : (0 : ℝ) < 3 * osc)]
      dsimp only [osc] at *
      nlinarith only [hzu, hyn, hosc_pos]
    have hres := hprop (by positivity) hfv_le ha hv_cont hv_cd
      (fun x hx t ht ↦ mul_nonneg hsc_pos.le (sub_nonneg.mpr (hbd x hx t ht).2))
      hv_super hv_meas
    refine ⟨m, M - θ_b * osc, le_rfl, by nlinarith only [hosc_pos, hθ_pos],
      by dsimp only [osc]; ring, fun x hx t ht ↦ ?_⟩
    have hx_cl : x ∈ Ω_half_cl := ⟨mem_ball_zero_iff.mpr
      (by have := mem_closedBall_zero_iff.mp hx.1; linarith only [this]), hx.2⟩
    have ht_1 : t ∈ Icc (-1 : ℝ) 0 := ⟨by linarith only [ht.1], ht.2⟩
    refine ⟨(hbd x hx_cl t ht_1).1, ?_⟩
    have hvx := hres x hx t ht
    dsimp only [v, sc] at hvx
    have hθ_le : θ_b ≤ (3 / 16 : ℝ) * c_b := min_le_right _ _
    have hmul : (3 / 16 : ℝ) * osc * (c_b * x i_last) ≤ M * x i_last - u x t := by
      have h1 := mul_le_mul_of_nonneg_left hvx (by positivity : (0 : ℝ) ≤ (3 / 16 : ℝ) * osc)
      have h2 : (3 / 16 : ℝ) * osc * (16 / (3 * osc) * (M * x i_last - u x t)) =
          M * x i_last - u x t := by field_simp [hosc_pos.ne']
      linarith only [h1, h2]
    have hxn : 0 ≤ x i_last := hx.2
    have hox : 0 ≤ osc * x i_last := mul_nonneg hosc_pos.le hxn
    nlinarith only [hmul, hθ_le, hox]

/-- Iterated Krylov boundary Harnack: produces a Hölder continuous normal boundary slope `q` on
`(closedBall 0 (1 / 2) ∩ {y_n = 0}) ×ˢ Icc (-1 / 4) 0` satisfying
`|u(y, s) - q(z₀) * y_n| ≤ C₁ * parabolicDist (y, s) z₀ ^ β₁ * y_n` and
`|q(z₁) - q(z₂)| ≤ 3 * C₁ * parabolicDist z₁ z₂ ^ β₁`. -/
theorem krylov_boundary_holder_slope (hn : 0 < n) {lam Lam M₁ B₀ : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hM₁ : 0 ≤ M₁) (hB₀ : 0 ≤ B₀) :
    let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    let Ω_half : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1 ∩ {y | 0 < y i_last}
    let Ω_half_cl : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1 ∩ {y | 0 ≤ y i_last}
    ∃ β₁ C₁ : ℝ, 0 < β₁ ∧ β₁ < 1 ∧ 0 ≤ C₁ ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
        {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        (∀ x ∈ Ω_half, ∀ t ∈ Ioo (-1 : ℝ) 0, IsUniformlyParabolicMatrix lam Lam (a x t)) →
        ContinuousOn (uncurry u) (Ω_half_cl ×ˢ Icc (-1 : ℝ) 0) →
        ContDiffOn ℝ 2 (uncurry u) (Ω_half ×ˢ Ioo (-1 : ℝ) 0) →
        (∀ x ∈ Ω_half_cl, ∀ t ∈ Icc (-1 : ℝ) 0, |u x t| ≤ M₁ * x i_last) →
        (∀ x ∈ Ω_half, ∀ t ∈ Ioo (-1 : ℝ) 0,
          |deriv (u x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j| ≤ B₀) →
        ∃ q : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
          (∀ z₀ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ∩ {y | y i_last = 0}) ×ˢ
              Icc (-1 / 4 : ℝ) 0, |q z₀| ≤ M₁) ∧
          (∀ z₀ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ∩ {y | y i_last = 0}) ×ˢ
              Icc (-1 / 4 : ℝ) 0,
            ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩ {y | 0 ≤ y i_last},
            ∀ s ∈ Icc (-1 / 2 : ℝ) z₀.2,
              |u y s - q z₀ * y i_last| ≤ C₁ * parabolicDist (y, s) z₀ ^ β₁ * y i_last) ∧
          (∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ∩ {y | y i_last = 0}) ×ˢ
              Icc (-1 / 4 : ℝ) 0,
            ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ∩ {y | y i_last = 0}) ×ˢ
              Icc (-1 / 4 : ℝ) 0,
              |q z₁ - q z₂| ≤ 3 * C₁ * parabolicDist z₁ z₂ ^ β₁) := by
  intro i_last Ω_half Ω_half_cl
  obtain ⟨θ_b, ε_step, hθ_pos, hθ_le, hε_pos, hstep⟩ :=
    krylov_boundary_harnack_unit (n := n) hn hlam hLam
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h1mθ_pos : 0 < 1 - θ_b := by linarith only [hθ_le]
  have h1mθ_lt1 : 1 - θ_b < 1 := by linarith only [hθ_pos]
  let β₁ : ℝ := min (1 / 2) (-Real.log (1 - θ_b) / Real.log 4)
  have hβ₁_pos : 0 < β₁ :=
    lt_min (by norm_num) (div_pos (by linarith only [Real.log_neg h1mθ_pos h1mθ_lt1]) hlog4_pos)
  have hβ₁_le_half : β₁ ≤ 1 / 2 := min_le_left _ _
  have hβ₁_lt1 : β₁ < 1 := lt_of_le_of_lt hβ₁_le_half (by norm_num)
  let ρ_b : ℝ := (1 / 4 : ℝ) ^ β₁
  have hρ_pos : 0 < ρ_b := Real.rpow_pos_of_pos (by norm_num) β₁
  have hρ_lt1 : ρ_b < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ₁_pos
  have h1mθ_le_ρ : 1 - θ_b ≤ ρ_b := by
    have hβ_le : β₁ ≤ -Real.log (1 - θ_b) / Real.log 4 := min_le_right _ _
    have h1 : β₁ * Real.log 4 ≤ -Real.log (1 - θ_b) := (le_div_iff₀ hlog4_pos).mp hβ_le
    dsimp only [ρ_b]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub, ← Real.exp_log h1mθ_pos]
    exact Real.exp_le_exp.mpr (by linarith only [h1])
  have hq_le_ρ : (1 / 4 : ℝ) ≤ ρ_b := by
    have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
      hβ₁_lt1.le
    simpa [ρ_b] using h
  let A₀ : ℝ := max (2 * M₁) (B₀ / (2 * ε_step)) + 1
  have hA₀_pos : 0 < A₀ := by positivity
  let C₁ : ℝ := max (2 * M₁ * (8 : ℝ) ^ β₁) (A₀ * (8 : ℝ) ^ β₁)
  refine ⟨β₁, C₁, hβ₁_pos, hβ₁_lt1, by positivity, ?_⟩
  intro a u ha hu_cont hu_cd hbd hpde
  let r_k : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k
  have hr_pos : ∀ k, 0 < r_k k := fun k ↦ by dsimp only [r_k]; positivity
  have hr_le_half : ∀ k, r_k k ≤ 1 / 2 := fun k ↦ by
    dsimp only [r_k]
    have hpow : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith only [hpow]
  have hr_succ : ∀ k, r_k (k + 1) = r_k k / 4 := fun k ↦ by
    dsimp only [r_k]; rw [pow_succ]; ring
  let Bdy : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ∩ {y | y i_last = 0}) ×ˢ Icc (-1 / 4 : ℝ) 0
  have hex_q : ∀ z₀ ∈ Bdy, ∃ q₀ : ℝ, |q₀| ≤ M₁ ∧
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩ {y | 0 ≤ y i_last},
      ∀ s ∈ Icc (-1 / 2 : ℝ) z₀.2,
        |u y s - q₀ * y i_last| ≤ C₁ * parabolicDist (y, s) z₀ ^ β₁ * y i_last := by
    intro z₀ hz₀
    have hx₀_n : ‖z₀.1‖ ≤ 1 / 2 := by simpa [mem_closedBall_zero_iff] using hz₀.1.1
    have hx₀_l : z₀.1 i_last = 0 := hz₀.1.2
    have ht₀_lo : -1 / 4 ≤ z₀.2 := hz₀.2.1
    have ht₀_hi : z₀.2 ≤ 0 := hz₀.2.2
    have hstep_k : ∀ (k : ℕ) (m M : ℝ), M - m = A₀ * ρ_b ^ k →
        (∀ y ∈ ball z₀.1 (r_k k) ∩ {y | 0 ≤ y i_last}, ∀ s ∈ Icc (z₀.2 - r_k k ^ 2) z₀.2,
          m * y i_last ≤ u y s ∧ u y s ≤ M * y i_last) →
        ∃ m' M' : ℝ, m ≤ m' ∧ M' ≤ M ∧ M' - m' = A₀ * ρ_b ^ (k + 1) ∧
          ∀ y ∈ ball z₀.1 (r_k (k + 1)) ∩ {y | 0 ≤ y i_last},
            ∀ s ∈ Icc (z₀.2 - r_k (k + 1) ^ 2) z₀.2,
              m' * y i_last ≤ u y s ∧ u y s ≤ M' * y i_last := by
      intro k m M hωk hbk
      let r : ℝ := r_k k
      have hr : 0 < r := hr_pos k
      have hr2 : 0 < r ^ 2 := pow_pos hr 2
      have hrl : r ≤ 1 / 2 := hr_le_half k
      let T : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ :=
        fun Z ↦ (z₀.1 + r • Z.1, z₀.2 + r ^ 2 * Z.2)
      let u_r : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
        fun Y S ↦ r⁻¹ * u (z₀.1 + r • Y) (z₀.2 + r ^ 2 * S)
      let a_r : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ :=
        fun Y S ↦ a (z₀.1 + r • Y) (z₀.2 + r ^ 2 * S)
      have hT_cl : MapsTo T (Ω_half_cl ×ˢ Icc (-1 : ℝ) 0) (Ω_half_cl ×ˢ Icc (-1 : ℝ) 0) :=
        fun Z hZ ↦ by
          have hZ1 : ‖Z.1‖ < 1 := by simpa [mem_ball_zero_iff] using hZ.1.1
          have hZ2_lo : -1 ≤ Z.2 := hZ.2.1
          have hZ2_hi : Z.2 ≤ 0 := hZ.2.2
          have htri := norm_add_le z₀.1 (r • Z.1)
          rw [norm_smul, Real.norm_of_nonneg hr.le] at htri
          refine ⟨⟨mem_ball_zero_iff.mpr (by
            dsimp only [T]; nlinarith only [htri, hx₀_n, hrl, hr, hZ1, norm_nonneg Z.1]),
            ?_⟩, ⟨by dsimp only [T]; nlinarith only [ht₀_lo, hrl, hZ2_lo, hr],
            by dsimp only [T]; nlinarith only [ht₀_hi, hr2, hZ2_hi]⟩⟩
          change 0 ≤ (z₀.1 + r • Z.1) i_last
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx₀_l, zero_add]
          exact mul_nonneg hr.le hZ.1.2
      have hT_op : MapsTo T (Ω_half ×ˢ Ioo (-1 : ℝ) 0) (Ω_half ×ˢ Ioo (-1 : ℝ) 0) :=
        fun Z hZ ↦ by
          have hZ1 : ‖Z.1‖ < 1 := by simpa [mem_ball_zero_iff] using hZ.1.1
          have hZ2_lo : -1 < Z.2 := hZ.2.1
          have hZ2_hi : Z.2 < 0 := hZ.2.2
          have htri := norm_add_le z₀.1 (r • Z.1)
          rw [norm_smul, Real.norm_of_nonneg hr.le] at htri
          refine ⟨⟨mem_ball_zero_iff.mpr (by
            dsimp only [T]; nlinarith only [htri, hx₀_n, hrl, hr, hZ1, norm_nonneg Z.1]),
            ?_⟩, ⟨by dsimp only [T]; nlinarith only [ht₀_lo, hrl, hZ2_lo, hr],
            by dsimp only [T]; nlinarith only [ht₀_hi, hr2, hZ2_hi]⟩⟩
          change 0 < (z₀.1 + r • Z.1) i_last
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx₀_l, zero_add]
          exact mul_pos hr hZ.1.2
      have hT_cd : ContDiff ℝ 2 T := by
        dsimp only [T]; fun_prop
      have hu_r_cont : ContinuousOn (uncurry u_r) (Ω_half_cl ×ˢ Icc (-1 : ℝ) 0) := by
        have hcomp : ContinuousOn (uncurry u ∘ T) (Ω_half_cl ×ˢ Icc (-1 : ℝ) 0) :=
          hu_cont.comp hT_cd.continuous.continuousOn hT_cl
        exact continuousOn_const.mul hcomp
      have hu_r_cd : ContDiffOn ℝ 2 (uncurry u_r) (Ω_half ×ˢ Ioo (-1 : ℝ) 0) := by
        have hcomp : ContDiffOn ℝ 2 (uncurry u ∘ T) (Ω_half ×ˢ Ioo (-1 : ℝ) 0) :=
          hu_cd.comp hT_cd.contDiffOn hT_op
        exact contDiffOn_const.mul hcomp
      have hf₀_r : r * B₀ ≤ ε_step * (M - m) := by
        rw [hωk]
        have hpow_le : (1 / 4 : ℝ) ^ k ≤ ρ_b ^ k := pow_le_pow_left₀ (by norm_num) hq_le_ρ k
        have hA₀_ge : B₀ / (2 * ε_step) ≤ A₀ := by
          dsimp only [A₀]; linarith only [le_max_right (2 * M₁) (B₀ / (2 * ε_step))]
        have hB_le : B₀ / 2 ≤ ε_step * A₀ := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε_step)).mp hA₀_ge
          linarith only [this]
        have hr_eq : r = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := rfl
        rw [hr_eq]
        calc (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k * B₀ = (B₀ / 2) * (1 / 4 : ℝ) ^ k := by ring
          _ ≤ (ε_step * A₀) * ρ_b ^ k :=
              mul_le_mul hB_le hpow_le (by positivity) (by positivity)
          _ = ε_step * (A₀ * ρ_b ^ k) := by ring
      have hΩ_open : IsOpen Ω_half :=
        isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj i_last).continuous)
      have ha_r : ∀ Y ∈ Ω_half, ∀ S ∈ Ioo (-1 : ℝ) 0,
          IsUniformlyParabolicMatrix lam Lam (a_r Y S) :=
        fun Y hY S hS ↦
          let hmem := hT_op (x := (Y, S)) ⟨hY, hS⟩
          ha _ hmem.1 _ hmem.2
      have hbd_r : ∀ Y ∈ Ω_half_cl, ∀ S ∈ Icc (-1 : ℝ) 0,
          m * Y i_last ≤ u_r Y S ∧ u_r Y S ≤ M * Y i_last := by
        intro Y hY S hS
        have hy_b : z₀.1 + r • Y ∈ ball z₀.1 r := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
          have hY1 : ‖Y‖ < 1 := by simpa [mem_ball_zero_iff] using hY.1
          nlinarith only [hY1, hr]
        have hy_l : (z₀.1 + r • Y) i_last = r * Y i_last := by simp [hx₀_l]
        have hs_mem : z₀.2 + r ^ 2 * S ∈ Icc (z₀.2 - r ^ 2) z₀.2 :=
          ⟨by nlinarith only [hS.1, hr2], by nlinarith only [hS.2, hr2]⟩
        have hb := hbk _ ⟨hy_b, by
          change 0 ≤ (z₀.1 + r • Y) i_last; rw [hy_l]; exact mul_nonneg hr.le hY.2⟩ _ hs_mem
        rw [hy_l] at hb
        dsimp only [u_r]
        exact ⟨(le_inv_mul_iff₀ hr).mpr (by linarith only [hb.1]),
          (inv_mul_le_iff₀ hr).mpr (by linarith only [hb.2])⟩
      have hpde_r : ∀ Y ∈ Ω_half, ∀ S ∈ Ioo (-1 : ℝ) 0,
          |deriv (u_r Y) S -
            ∑ i, ∑ j, a_r Y S i j * hessianMatrix (fun W ↦ u_r W S) Y i j| ≤ r * B₀ := by
        intro Y hY S hS
        have hmem := hT_op (x := (Y, S)) ⟨hY, hS⟩
        have hu_at := hu_cd.contDiffAt ((hΩ_open.prod isOpen_Ioo).mem_nhds
          (x := (z₀.1 + r • Y, z₀.2 + r ^ 2 * S)) hmem)
        dsimp only [u_r, a_r]
        rw [rescale_op_halfBall hr hu_at, abs_mul, abs_of_pos hr]
        exact mul_le_mul_of_nonneg_left (hpde _ hmem.1 _ hmem.2) hr.le
      obtain ⟨m₁, M₁_s, hm₁, hM₁_s, hlen₁, hbd₁⟩ :=
        hstep (f₀ := r * B₀) (m := m) (M := M) (a := a_r) (u := u_r)
          (by positivity) (by rw [hωk]; positivity) hf₀_r ha_r hu_r_cont hu_r_cd hbd_r hpde_r
      let ω_next : ℝ := A₀ * ρ_b ^ (k + 1)
      have hlen_le : M₁_s - m₁ ≤ ω_next := by
        rw [hlen₁, hωk]; dsimp only [ω_next]; rw [pow_succ']
        have h1 : (1 - θ_b) * (A₀ * ρ_b ^ k) ≤ ρ_b * (A₀ * ρ_b ^ k) :=
          mul_le_mul_of_nonneg_right h1mθ_le_ρ (by positivity)
        linarith only [h1]
      have hω_le : ω_next ≤ M - m := by
        rw [hωk]; dsimp only [ω_next]; rw [pow_succ']
        have h1 : ρ_b * (A₀ * ρ_b ^ k) ≤ 1 * (A₀ * ρ_b ^ k) :=
          mul_le_mul_of_nonneg_right hρ_lt1.le (by positivity)
        linarith only [h1]
      let m' : ℝ := max m (M₁_s - ω_next)
      let M' : ℝ := m' + ω_next
      refine ⟨m', M', le_max_left _ _, ?_, by dsimp only [M']; ring, fun y hy s hs ↦ ?_⟩
      · have hm'_ub : m' ≤ M - ω_next :=
          max_le (by linarith only [hω_le]) (by linarith only [hM₁_s])
        dsimp only [M']; linarith only [hm'_ub]
      · let Y : EuclideanSpace ℝ (Fin n) := r⁻¹ • (y - z₀.1)
        let S : ℝ := (s - z₀.2) / r ^ 2
        have hY_cb : Y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) := by
          rw [mem_closedBall_zero_iff]; dsimp only [Y]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr]
          have hy_b : ‖y - z₀.1‖ < r / 4 := by
            have := mem_ball.mp hy.1; rw [dist_eq_norm, hr_succ] at this; exact this
          linarith only [hy_b]
        have hY_nn : 0 ≤ Y i_last := by
          dsimp only [Y]
          simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hx₀_l, sub_zero]
          exact mul_nonneg (inv_nonneg.mpr hr.le) hy.2
        have hS_cb : S ∈ Icc (-1 / 16 : ℝ) 0 := by
          dsimp only [S]
          refine ⟨(le_div_iff₀ hr2).mpr ?_,
            div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2) hr2.le⟩
          have hs1 := hs.1; rw [hr_succ] at hs1; nlinarith only [hs1]
        have hy_eq : z₀.1 + r • Y = y := by
          dsimp only [Y]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
        have hs_eq : z₀.2 + r ^ 2 * S = s := by
          dsimp only [S]; rw [mul_div_cancel₀ _ hr2.ne', add_sub_cancel]
        have hb1 : m₁ * Y i_last ≤ r⁻¹ * u y s ∧ r⁻¹ * u y s ≤ M₁_s * Y i_last := by
          have hb1' := hbd₁ Y ⟨hY_cb, hY_nn⟩ S hS_cb
          dsimp only [u_r] at hb1'; rw [hy_eq, hs_eq] at hb1'
          exact hb1'
        have hY_last : r * Y i_last = y i_last := by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i_last) hy_eq
          simpa [hx₀_l] using this
        have hlo_u : m₁ * y i_last ≤ u y s := by
          have h1 := (le_inv_mul_iff₀ hr).mp hb1.1
          have h2 : r * (m₁ * Y i_last) = m₁ * y i_last := by rw [← hY_last]; ring
          linarith only [h1, h2]
        have hhi_u : u y s ≤ M₁_s * y i_last := by
          have h1 := (inv_mul_le_iff₀ hr).mp hb1.2
          have h2 : r * (M₁_s * Y i_last) = M₁_s * y i_last := by rw [← hY_last]; ring
          linarith only [h1, h2]
        have hm'_le : m' ≤ m₁ := max_le hm₁ (by linarith only [hlen_le])
        have hM₁_le : M₁_s ≤ M' := by
          dsimp only [M', m']; linarith only [le_max_right m (M₁_s - ω_next)]
        have hyn : 0 ≤ y i_last := hy.2
        exact ⟨by nlinarith only [hlo_u, hm'_le, hyn], by nlinarith only [hhi_u, hM₁_le, hyn]⟩
    let Inv : ℕ → ℝ × ℝ → Prop := fun k p ↦
      p.2 - p.1 = A₀ * ρ_b ^ k ∧
      ∀ y ∈ ball z₀.1 (r_k k) ∩ {y | 0 ≤ y i_last}, ∀ s ∈ Icc (z₀.2 - r_k k ^ 2) z₀.2,
        p.1 * y i_last ≤ u y s ∧ u y s ≤ p.2 * y i_last
    have hbase : Inv 0 (-A₀ / 2, A₀ / 2) := by
      refine ⟨by rw [pow_zero, mul_one]; ring, fun y hy s hs ↦ ?_⟩
      have hy_n : ‖y‖ < 1 := by
        have h1 : ‖y - z₀.1‖ < 1 / 2 := by simpa [mem_ball, dist_eq_norm, r_k] using hy.1
        have htri := norm_add_le (y - z₀.1) z₀.1; rw [sub_add_cancel] at htri
        linarith only [htri, h1, hx₀_n]
      have hs_1 : s ∈ Icc (-1 : ℝ) 0 := by
        have hr0 : r_k 0 = 1 / 2 := by simp [r_k]
        rw [hr0] at hs
        exact ⟨by linarith only [hs.1, ht₀_lo], hs.2.trans ht₀_hi⟩
      have hub := abs_le.mp (hbd y ⟨mem_ball_zero_iff.mpr hy_n, hy.2⟩ s hs_1)
      have hM_le : M₁ ≤ A₀ / 2 := by
        dsimp only [A₀]; linarith only [le_max_left (2 * M₁) (B₀ / (2 * ε_step))]
      have hyn : 0 ≤ y i_last := hy.2
      exact ⟨by nlinarith only [hub.1, hM_le, hyn], by nlinarith only [hub.2, hM_le, hyn]⟩
    let stepFn : ∀ k, {p : ℝ × ℝ // Inv k p} → {p : ℝ × ℝ // Inv (k + 1) p} := fun k ⟨p, hp⟩ ↦
      let hex := hstep_k k p.1 p.2 hp.1 hp.2
      ⟨(Classical.choose hex, Classical.choose (Classical.choose_spec hex)),
        (Classical.choose_spec (Classical.choose_spec hex)).2.2⟩
    let seqSub : ∀ k, {p : ℝ × ℝ // Inv k p} := fun k ↦ Nat.rec ⟨(-A₀ / 2, A₀ / 2), hbase⟩ stepFn k
    let m_s : ℕ → ℝ := fun k ↦ (seqSub k).val.1
    let M_s : ℕ → ℝ := fun k ↦ (seqSub k).val.2
    have hmono_m : ∀ k, m_s k ≤ m_s (k + 1) := fun k ↦ by
      dsimp only [m_s, seqSub, stepFn]
      exact (Classical.choose_spec (Classical.choose_spec
        (hstep_k k (seqSub k).val.1 (seqSub k).val.2 (seqSub k).property.1
            (seqSub k).property.2))).1
    have hanti_M : ∀ k, M_s (k + 1) ≤ M_s k := fun k ↦ by
      dsimp only [M_s, seqSub, stepFn]
      exact (Classical.choose_spec (Classical.choose_spec
        (hstep_k k (seqSub k).val.1 (seqSub k).val.2 (seqSub k).property.1
            (seqSub k).property.2))).2.1
    have hlen_s : ∀ k, M_s k - m_s k = A₀ * ρ_b ^ k := fun k ↦ (seqSub k).property.1
    have hbd_s : ∀ k, ∀ y ∈ ball z₀.1 (r_k k) ∩ {y | 0 ≤ y i_last},
        ∀ s ∈ Icc (z₀.2 - r_k k ^ 2) z₀.2, m_s k * y i_last ≤ u y s ∧ u y s ≤ M_s k * y i_last :=
      fun k ↦ (seqSub k).property.2
    have hm_le_M : ∀ j k, m_s j ≤ M_s k := fun j k ↦ by
      have hm_mono : Monotone m_s := monotone_nat_of_le_succ hmono_m
      have hM_anti : Antitone M_s := antitone_nat_of_succ_le hanti_M
      have h1 : m_s j ≤ m_s (max j k) := hm_mono (le_max_left j k)
      have h2 : M_s (max j k) ≤ M_s k := hM_anti (le_max_right j k)
      have h3 : 0 ≤ M_s (max j k) - m_s (max j k) := by rw [hlen_s]; positivity
      linarith only [h1, h2, h3]
    let q₀ : ℝ := ⨆ k : ℕ, m_s k
    have hbdd : BddAbove (range m_s) := ⟨M_s 0, by rintro _ ⟨j, rfl⟩; exact hm_le_M j 0⟩
    have hq_ge : ∀ k, m_s k ≤ q₀ := fun k ↦ le_ciSup hbdd k
    have hq_le : ∀ k, q₀ ≤ M_s k := fun k ↦ ciSup_le fun j ↦ hm_le_M j k
    have hq_abs : |q₀| ≤ M₁ := by
      have hyt_bd : ∀ k, m_s k ≤ M₁ ∧ -M₁ ≤ M_s k := fun k ↦ by
        let y_t : EuclideanSpace ℝ (Fin n) := z₀.1 + (r_k k / 2) • EuclideanSpace.single i_last 1
        have hy_b : y_t ∈ ball z₀.1 (r_k k) := by
          rw [mem_ball, dist_eq_norm]
          dsimp only [y_t]
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
            EuclideanSpace.orthonormal_single.1 i_last, mul_one]
          linarith only [hr_pos k]
        have hy_l : y_t i_last = r_k k / 2 := by dsimp only [y_t]; simp [hx₀_l]
        have hy_l_nn : 0 ≤ y_t i_last := by linarith only [hy_l, hr_pos k]
        have hy_n : ‖y_t‖ < 1 := by
          have h1 : ‖y_t - z₀.1‖ < r_k k := by simpa [mem_ball, dist_eq_norm] using hy_b
          have htri := norm_add_le (y_t - z₀.1) z₀.1; rw [sub_add_cancel] at htri
          linarith only [htri, h1, hx₀_n, hr_le_half k]
        have hb1 := hbd_s k y_t ⟨hy_b, hy_l_nn⟩ z₀.2
          ⟨by nlinarith only [sq_nonneg (r_k k)], le_rfl⟩
        have hb2 := abs_le.mp (hbd y_t ⟨mem_ball_zero_iff.mpr hy_n, hy_l_nn⟩ z₀.2
          ⟨by linarith only [ht₀_lo], ht₀_hi⟩)
        rw [hy_l] at hb1 hb2
        exact ⟨by nlinarith only [hb1.1, hb2.2, hr_pos k],
          by nlinarith only [hb1.2, hb2.1, hr_pos k]⟩
      rw [abs_le]
      refine ⟨?_, ciSup_le fun k ↦ (hyt_bd k).1⟩
      by_contra hlt
      have hgap : 0 < -M₁ - q₀ := by linarith only [lt_of_not_ge hlt]
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hgap hA₀_pos) hρ_lt1
      have h1 : M_s k - m_s k < -M₁ - q₀ := by
        rw [hlen_s]; exact (lt_div_iff₀' hA₀_pos).mp hk
      linarith only [h1, hq_ge k, (hyt_bd k).2]
    refine ⟨q₀, hq_abs, fun y hy s hs ↦ ?_⟩
    let d : ℝ := parabolicDist (y, s) z₀
    have hd_nn : 0 ≤ d := parabolicDist_nonneg (y, s) z₀
    have hd_def : d = ‖y - z₀.1‖ + Real.sqrt |s - z₀.2| := parabolicDist_def (y, s) z₀
    have hy_cl : y ∈ Ω_half_cl := ⟨mem_ball_zero_iff.mpr
      (by have := mem_closedBall_zero_iff.mp hy.1; linarith only [this]), hy.2⟩
    have hs_1 : s ∈ Icc (-1 : ℝ) 0 := ⟨by linarith only [hs.1], hs.2.trans ht₀_hi⟩
    by_cases hd0 : d = 0
    · have hyn0 : y i_last = 0 := by
        have h1 : ‖y - z₀.1‖ ≤ 0 := by linarith only [hd_def, hd0, Real.sqrt_nonneg |s - z₀.2|]
        have hy_eq : y = z₀.1 := sub_eq_zero.mp (norm_le_zero_iff.mp h1)
        rw [hy_eq, hx₀_l]
      have hu0 : u y s = 0 := by
        have := hbd y hy_cl s hs_1; rw [hyn0, mul_zero] at this; exact abs_nonpos_iff.mp this
      rw [hyn0, hu0]; simp
    · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
      by_cases hfar : 1 / 8 ≤ d
      · have h1_le : (1 : ℝ) ≤ (8 : ℝ) ^ β₁ * d ^ β₁ := by
          rw [← Real.mul_rpow (by norm_num) hd_nn]
          exact Real.one_le_rpow (by linarith only [hfar]) hβ₁_pos.le
        have htri : |u y s - q₀ * y i_last| ≤ 2 * M₁ * y i_last := by
          have hub := abs_le.mp (hbd y hy_cl s hs_1)
          have hqb := abs_le.mp hq_abs
          have hyn : 0 ≤ y i_last := hy.2
          exact abs_le.mpr ⟨by nlinarith only [hub.1, hqb.2, hyn],
            by nlinarith only [hub.2, hqb.1, hyn]⟩
        calc |u y s - q₀ * y i_last|
            ≤ 2 * M₁ * y i_last := htri
          _ = 2 * M₁ * 1 * y i_last := by ring
          _ ≤ 2 * M₁ * ((8 : ℝ) ^ β₁ * d ^ β₁) * y i_last :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1_le (by positivity)) hy.2
          _ = (2 * M₁ * (8 : ℝ) ^ β₁) * d ^ β₁ * y i_last := by ring
          _ ≤ C₁ * d ^ β₁ * y i_last :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd_nn β₁)) hy.2
      · have hd_lt : d < 1 / 8 := lt_of_not_ge hfar
        classical
        have hex : ∃ k : ℕ, r_k k ≤ d := by
          obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 2 * d)
            (by norm_num : (1 / 4 : ℝ) < 1)
          exact ⟨k, by dsimp only [r_k]; linarith only [hk]⟩
        let k : ℕ := Nat.find hex
        have hk_le : r_k k ≤ d := Nat.find_spec hex
        have hk_ne0 : k ≠ 0 := by
          intro h0; have : (1 / 2 : ℝ) ≤ d := by simpa [h0, r_k] using hk_le
          linarith only [this, hd_lt]
        obtain ⟨j, hj_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne0
        have hj_gt : d < r_k j := lt_of_not_ge (Nat.find_min hex (by omega))
        have hrj_le : r_k j ≤ 4 * d := by
          have h1 : r_k j / 4 ≤ d := by
            rw [← hr_succ j, show j + 1 = k from hj_eq.symm]; exact hk_le
          linarith only [h1]
        have hy_j : y ∈ ball z₀.1 (r_k j) := by
          rw [mem_ball, dist_eq_norm]
          linarith only [hd_def, hj_gt, Real.sqrt_nonneg |s - z₀.2|]
        have hs_j : s ∈ Icc (z₀.2 - r_k j ^ 2) z₀.2 := by
          refine ⟨?_, hs.2⟩
          have hsq_le : Real.sqrt |s - z₀.2| ≤ r_k j := by
            linarith only [hd_def, hj_gt, norm_nonneg (y - z₀.1)]
          have habs : |s - z₀.2| ≤ r_k j ^ 2 := by
            have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_le 2
            rwa [Real.sq_sqrt (abs_nonneg _)] at h1
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2)] at habs
          linarith only [habs]
        have hb_j := hbd_s j y ⟨hy_j, hy.2⟩ s hs_j
        have hdiff : |u y s - q₀ * y i_last| ≤ A₀ * ρ_b ^ j * y i_last := by
          have hq1 := hq_ge j
          have hq2 := hq_le j
          have hlen := hlen_s j
          have hyn : 0 ≤ y i_last := hy.2
          exact abs_le.mpr ⟨by nlinarith only [hb_j.1, hq2, hlen, hyn],
            by nlinarith only [hb_j.2, hq1, hlen, hyn]⟩
        have hρ_le : ρ_b ^ j ≤ (8 : ℝ) ^ β₁ * d ^ β₁ := by
          have h1 : ρ_b ^ j = (2 * r_k j) ^ β₁ := by
            dsimp only [ρ_b, r_k]
            rw [← Real.rpow_natCast ((1 / 4 : ℝ) ^ β₁) j, ← Real.rpow_mul (by norm_num),
              mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
            congr 1; ring
          rw [h1, ← Real.mul_rpow (by norm_num) hd_nn]
          exact Real.rpow_le_rpow (by positivity) (by linarith only [hrj_le]) hβ₁_pos.le
        calc |u y s - q₀ * y i_last|
            ≤ A₀ * ρ_b ^ j * y i_last := hdiff
          _ ≤ A₀ * ((8 : ℝ) ^ β₁ * d ^ β₁) * y i_last :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_le hA₀_pos.le) hy.2
          _ = (A₀ * (8 : ℝ) ^ β₁) * d ^ β₁ * y i_last := by ring
          _ ≤ C₁ * d ^ β₁ * y i_last :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd_nn β₁)) hy.2
  classical
  let q : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z₀ ↦
    if h : z₀ ∈ Bdy then Classical.choose (hex_q z₀ h) else 0
  have hq_spec : ∀ z₀ (h : z₀ ∈ Bdy), |q z₀| ≤ M₁ ∧
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩ {y | 0 ≤ y i_last},
      ∀ s ∈ Icc (-1 / 2 : ℝ) z₀.2,
        |u y s - q z₀ * y i_last| ≤ C₁ * parabolicDist (y, s) z₀ ^ β₁ * y i_last := by
    intro z₀ h
    have heq : q z₀ = Classical.choose (hex_q z₀ h) := by simp [q, h]
    rw [heq]
    exact Classical.choose_spec (hex_q z₀ h)
  have hq_pair : ∀ z₁ ∈ Bdy, ∀ z₂ ∈ Bdy, z₁.2 ≤ z₂.2 →
      |q z₁ - q z₂| ≤ 3 * C₁ * parabolicDist z₁ z₂ ^ β₁ := by
    intro z₁ hz₁ z₂ hz₂ htle
    let d : ℝ := parabolicDist z₁ z₂
    have hd_nn : 0 ≤ d := parabolicDist_nonneg z₁ z₂
    by_cases hd0 : d = 0
    · have hz_eq : z₁ = z₂ := by
        have hd_def := parabolicDist_def z₁ z₂
        have hx : z₁.1 = z₂.1 := sub_eq_zero.mp (norm_le_zero_iff.mp
          (by linarith only [hd_def, hd0, Real.sqrt_nonneg |z₁.2 - z₂.2|]))
        have ht : z₁.2 = z₂.2 := by
          have h1 : Real.sqrt |z₁.2 - z₂.2| ≤ 0 := by
            linarith only [hd_def, hd0, norm_nonneg (z₁.1 - z₂.1)]
          have h2 : |z₁.2 - z₂.2| = 0 := by
            have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
            rw [Real.sq_sqrt (abs_nonneg _), zero_pow two_ne_zero] at this
            exact le_antisymm this (abs_nonneg _)
          exact sub_eq_zero.mp (abs_eq_zero.mp h2)
        exact Prod.ext hx ht
      rw [hz_eq, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (parabolicDist_nonneg z₂ z₂) β₁)
    · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
      let δ : ℝ := min (1 / 8) d
      have hδ_pos : 0 < δ := lt_min (by norm_num) hd_pos
      have hδ_le8 : δ ≤ 1 / 8 := min_le_left _ _
      have hδ_led : δ ≤ d := min_le_right _ _
      let y_t : EuclideanSpace ℝ (Fin n) := z₁.1 + δ • EuclideanSpace.single i_last 1
      have hy_t_n : ‖y_t‖ ≤ 3 / 4 := by
        have hx1 : ‖z₁.1‖ ≤ 1 / 2 := by simpa [mem_closedBall_zero_iff] using hz₁.1.1
        have htri := norm_add_le z₁.1 (δ • EuclideanSpace.single i_last 1)
        rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, EuclideanSpace.orthonormal_single.1 i_last,
          mul_one] at htri
        linarith only [htri, hx1, hδ_le8]
      have hz1_l : z₁.1 i_last = 0 := hz₁.1.2
      have hy_t_l : y_t i_last = δ := by dsimp only [y_t]; simp [hz1_l]
      have hy_mem : y_t ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
          {y | 0 ≤ y i_last} :=
        ⟨mem_closedBall_zero_iff.mpr hy_t_n, by
          change 0 ≤ y_t i_last; linarith only [hy_t_l, hδ_pos]⟩
      have hd1 : parabolicDist (y_t, z₁.2) z₁ = δ := by
        rw [parabolicDist_def]; dsimp only [y_t]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_pos.le,
          EuclideanSpace.orthonormal_single.1 i_last, mul_one, sub_self, abs_zero, Real.sqrt_zero,
          add_zero]
      have hd2 : parabolicDist (y_t, z₁.2) z₂ ≤ 2 * d := by
        have htri := parabolicDist_triangle (y_t, z₁.2) z₁ z₂
        rw [hd1] at htri; linarith only [htri, hδ_led]
      have hb1 := (hq_spec z₁ hz₁).2 y_t hy_mem z₁.2 ⟨by linarith only [hz₁.2.1], le_rfl⟩
      have hb2 := (hq_spec z₂ hz₂).2 y_t hy_mem z₁.2 ⟨by linarith only [hz₁.2.1], htle⟩
      rw [hy_t_l, hd1] at hb1
      rw [hy_t_l] at hb2
      have h2β : (2 : ℝ) ^ β₁ ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ₁_lt1.le
        simpa using this
      have h1 : parabolicDist (y_t, z₁.2) z₂ ^ β₁ ≤ 2 * d ^ β₁ := by
        calc parabolicDist (y_t, z₁.2) z₂ ^ β₁
            ≤ (2 * d) ^ β₁ := Real.rpow_le_rpow (parabolicDist_nonneg _ _) hd2 hβ₁_pos.le
          _ = (2 : ℝ) ^ β₁ * d ^ β₁ := Real.mul_rpow (by norm_num) hd_nn
          _ ≤ 2 * d ^ β₁ := mul_le_mul_of_nonneg_right h2β (Real.rpow_nonneg hd_nn β₁)
      have hδβ : δ ^ β₁ ≤ d ^ β₁ := Real.rpow_le_rpow hδ_pos.le hδ_led hβ₁_pos.le
      have htri : |q z₁ - q z₂| * δ ≤ 3 * C₁ * d ^ β₁ * δ := by
        have hsub : |q z₁ - q z₂| * δ = |(u y_t z₁.2 - q z₂ * δ) - (u y_t z₁.2 - q z₁ * δ)| := by
          rw [show (u y_t z₁.2 - q z₂ * δ) - (u y_t z₁.2 - q z₁ * δ) = (q z₁ - q z₂) * δ by ring,
            abs_mul, abs_of_pos hδ_pos]
        rw [hsub]
        have htri' := abs_sub (u y_t z₁.2 - q z₂ * δ) (u y_t z₁.2 - q z₁ * δ)
        have hC₁_nn : 0 ≤ C₁ := by positivity
        have h1' : C₁ * parabolicDist (y_t, z₁.2) z₂ ^ β₁ * δ ≤ C₁ * (2 * d ^ β₁) * δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC₁_nn) hδ_pos.le
        have h2' : C₁ * δ ^ β₁ * δ ≤ C₁ * d ^ β₁ * δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδβ hC₁_nn) hδ_pos.le
        linarith only [htri', hb1, hb2, h1', h2']
      exact le_of_mul_le_mul_right htri hδ_pos
  refine ⟨q, fun z₀ hz₀ ↦ (hq_spec z₀ hz₀).1, fun z₀ hz₀ ↦ (hq_spec z₀ hz₀).2,
    fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  by_cases htle : z₁.2 ≤ z₂.2
  · exact hq_pair z₁ hz₁ z₂ hz₂ htle
  · rw [abs_sub_comm, parabolicDist_comm]
    exact hq_pair z₂ hz₂ z₁ hz₁ (le_of_not_ge htle)

end KrylovBoundaryHarnack

end TauCeti.PDE

end
