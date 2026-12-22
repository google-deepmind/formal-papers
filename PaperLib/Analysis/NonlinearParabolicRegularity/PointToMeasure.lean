/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicBarriers
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.SquaredDistance

/-!
# Krylov–Safonov–Tso point-to-measure estimate

This file constructs the smooth cutoff Gaussian barrier and applies the parabolic ABP estimate
(`TauCeti.PDE.parabolic_abp_lintegral`) to establish the scaled Krylov–Safonov–Tso
point-to-measure lemma (`TauCeti.PDE.point_to_measure_scaled`).

## Main declarations

* `TauCeti.PDE.volume_image_parabolicScale`: parabolic affine scaling
  `(X, S) ↦ (c + r • X, t₀ + r² * S)` multiplies Lebesgue measure by `r^(n + 2)`.
* `TauCeti.PDE.point_to_measure_scaled`: if a nonnegative supersolution `u` (`L_a u ≥ -f₀`) on
  `closedBall c (R_pm * r) ×ˢ Icc t₀ (t₀ + 3 * r²)` satisfies `f₀ * r² ≤ ε_pm * s` and
  `u x* (t₀ + 2 * r²) ≤ s` for some `x* ∈ closedBall c (r₁ * r)`, then `{u < M_pm * s}` covers
  at least a fixed fraction `μ_pm` of `ball c (r / 2) ×ˢ Ioo t₀ (t₀ + r²)`.
-/

@[expose] public section

noncomputable section

open Function Matrix MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal RealInnerProductSpace

namespace TauCeti.PDE

variable {n : ℕ}

/-! ### Product rule for spatial Hessians -/

section ProductHessian

/-- Spatial Hessian of a product `f1 * f2` of `C²` functions on `EuclideanSpace ℝ (Fin n)`. -/
private theorem hessianMatrix_mul {f1 f2 : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf1 : ContDiffAt ℝ 2 f1 x) (hf2 : ContDiffAt ℝ 2 f2 x)
    (i j : Fin n) :
    hessianMatrix (fun y ↦ f1 y * f2 y) x i j =
      hessianMatrix f1 x i j * f2 x +
        fderiv ℝ f1 x (EuclideanSpace.single i 1) * fderiv ℝ f2 x (EuclideanSpace.single j 1) +
        fderiv ℝ f1 x (EuclideanSpace.single j 1) * fderiv ℝ f2 x (EuclideanSpace.single i 1) +
        f1 x * hessianMatrix f2 x i j := by
  rw [hessianMatrix_apply]
  have hfd_prod : fderiv ℝ (fun y ↦ f1 y * f2 y) =ᶠ[𝓝 x]
      fun y ↦ f1 y • fderiv ℝ f2 y + f2 y • fderiv ℝ f1 y := by
    filter_upwards [hf1.eventually (by decide), hf2.eventually (by decide)] with y hy1 hy2
    have h := (hy1.differentiableAt (by decide)).hasFDerivAt.fun_mul
      (hy2.differentiableAt (by decide)).hasFDerivAt
    simpa [add_comm] using h.fderiv
  rw [hfd_prod.fderiv_eq]
  have h1d := (hf1.differentiableAt (by decide)).hasFDerivAt
  have h2d := (hf2.differentiableAt (by decide)).hasFDerivAt
  have h1dd := ((hf1.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  have h2dd := ((hf2.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  have htot := (h1d.fun_smul h2dd).fun_add (h2d.fun_smul h1dd)
  rw [htot.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, hessianMatrix_apply, smul_eq_mul]
  ring

/-- Hessian entry bound for `y ↦ η (‖y‖² + t) * g y t` on the annulus
`1 / 20 ≤ ‖x‖² + t, (x, t) ∈ ball 0 (1 / 2) ×ˢ Ioo 0 (1 / 8)`. -/
private theorem abs_hessian_cutoff_gaussian_le {α β Bη C_g t : ℝ} {η : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hη_cd : ContDiff ℝ 2 η) (hη_nn : ∀ s, 0 ≤ η s)
    (hη_le1 : ∀ s, η s ≤ 1) (hβ : 0 < β) (hBη : 0 < Bη) (ht0 : 0 < t)
    (hx_lt : ‖x‖ < 1 / 2)
    (hη'_bd : |deriv η (‖x‖ ^ 2 + t)| ≤ Bη)
    (hη''_bd : |deriv (deriv η) (‖x‖ ^ 2 + t)| ≤ Bη)
    (hg0 : gaussianBarrier α β 0 0 x t ≤ C_g)
    (hg1 : gaussianBarrier α β 0 0 x t / t ≤ C_g)
    (hg2 : gaussianBarrier α β 0 0 x t / t ^ 2 ≤ C_g) (i j : Fin n) :
    |hessianMatrix (fun y ↦ η (‖y‖ ^ 2 + t) * gaussianBarrier α β 0 0 y t) x i j| ≤
      (4 * Bη + 2 * Bη + 8 * Bη * β + 4 * β ^ 2 + 2 * β) * C_g := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := gaussianBarrier α β 0 0
  let f1 : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ η (‖y‖ ^ 2 + t)
  let f2 : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ g y t
  have hf1_cd : ContDiffAt ℝ 2 f1 x :=
    hη_cd.contDiffAt.comp x ((contDiffAt_id.norm_sq ℝ).add contDiffAt_const)
  have hf2_cd : ContDiffAt ℝ 2 f2 x := contDiffAt_gaussianBarrier_space ht0
  have hf1_d1 : ∀ k, fderiv ℝ f1 x (EuclideanSpace.single k 1) =
      deriv η (‖x‖ ^ 2 + t) * (2 * x k) := fun k ↦ by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 + t)
        ((2 : ℝ) • innerSL ℝ x) x := by
      refine ((hasFDerivAt_id x).norm_sq.add_const t).congr_fderiv ?_
      ext v; simp [innerSL_apply_apply]
    have h2 := ((hη_cd.differentiable (by decide) (‖x‖ ^ 2 + t)).hasDerivAt).comp_hasFDerivAt x h1
    dsimp only [f1]
    rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ η (‖y‖ ^ 2 + t)) =
      η ∘ fun y ↦ ‖y‖ ^ 2 + t from rfl, h2.fderiv]
    simp [EuclideanSpace.inner_single_right]
  have hf1_d2 : hessianMatrix f1 x i j =
      deriv (deriv η) (‖x‖ ^ 2 + t) * (4 * x i * x j) +
        deriv η (‖x‖ ^ 2 + t) * (2 * if i = j then 1 else 0) := by
    have hcomp : f1 = η ∘ fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 + t := rfl
    have hq_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 + t) x :=
      (contDiffAt_id.norm_sq ℝ).add contDiffAt_const
    rw [hessianMatrix_apply, hcomp, fderiv_fderiv_scalar_comp_apply hη_cd.contDiffAt hq_cd]
    have hq1 : ∀ k, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 + t) x
        (EuclideanSpace.single k 1) = 2 * x k := fun k ↦ by
      rw [fderiv_add_const, fderiv_norm_sq_apply]; simp [EuclideanSpace.inner_single_right]
    have hq2 : fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 + t)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 2 * if i = j then 1 else 0 := by
      have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 + t) =
          fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) :=
        funext fun _ ↦ fderiv_add_const t
      rw [hfd, fderiv_fderiv_norm_sq_apply]
      simp [EuclideanSpace.inner_single_right, PiLp.single_apply, eq_comm]
    rw [hq1 i, hq1 j, hq2, iteratedDeriv_succ, iteratedDeriv_one]; ring
  have hf2_d1 : ∀ k, fderiv ℝ f2 x (EuclideanSpace.single k 1) =
      -(2 * β / t) * x k * g x t := fun k ↦ by
    have hfn : f2 = (t ^ (-α)) • fun y : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-(β / t) * ‖y - 0‖ ^ 2) := by
      ext y; simp only [f2, g, gaussianBarrier_def, Pi.smul_apply, smul_eq_mul, sub_zero]
      congr 2; ring
    have h1 := (hasFDerivAt_exp_neg_mul_norm_sub_sq (β / t) 0 x).const_smul (t ^ (-α))
    rw [hfn, h1.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, sub_zero,
      EuclideanSpace.inner_single_right, conj_trivial, smul_eq_mul, g, gaussianBarrier_def]
    rw [show -(β / t) * ‖x‖ ^ 2 = -β * ‖x‖ ^ 2 / t by ring]; ring
  have hf2_d2 : hessianMatrix f2 x i j =
      (4 * (β / t) ^ 2 * x i * x j - 2 * (β / t) * if i = j then 1 else 0) * g x t := by
    simpa [f2, g] using hessianMatrix_gaussianBarrier (α := α) (β := β) (c := 0) (t_s := 0)
      (x := x) ht0 i j
  have hxk : ∀ k, |x k| ≤ 1 := fun k ↦ (PiLp.norm_apply_le x k).trans (by linarith)
  have hδ_le : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  have hT1 : |hessianMatrix f1 x i j * f2 x| ≤ (4 * Bη + 2 * Bη) * C_g := by
    rw [hf1_d2, abs_mul, abs_of_pos (gaussianBarrier_pos ht0)]
    have ha : |deriv (deriv η) (‖x‖ ^ 2 + t) * (4 * x i * x j) +
        deriv η (‖x‖ ^ 2 + t) * (2 * if i = j then 1 else 0)| ≤ 4 * Bη + 2 * Bη := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have hxy : |x i| * |x j| ≤ 1 := by
          nlinarith [hxk i, hxk j, abs_nonneg (x i), abs_nonneg (x j)]
        have h1 : |deriv (deriv η) (‖x‖ ^ 2 + t)| * (4 * |x i| * |x j|) =
            4 * (|deriv (deriv η) (‖x‖ ^ 2 + t)| * (|x i| * |x j|)) := by ring
        rw [h1]
        have h2 : |deriv (deriv η) (‖x‖ ^ 2 + t)| * (|x i| * |x j|) ≤ Bη := by
          nlinarith [abs_nonneg (deriv (deriv η) (‖x‖ ^ 2 + t))]
        linarith
      · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 : |deriv η (‖x‖ ^ 2 + t)| * (2 * |(if i = j then (1 : ℝ) else 0)|) =
            2 * (|deriv η (‖x‖ ^ 2 + t)| * |(if i = j then (1 : ℝ) else 0)|) := by ring
        rw [h1]
        have h2 : |deriv η (‖x‖ ^ 2 + t)| * |(if i = j then (1 : ℝ) else 0)| ≤ Bη := by
          nlinarith [abs_nonneg (deriv η (‖x‖ ^ 2 + t)), abs_nonneg (if i = j then (1 : ℝ) else 0)]
        linarith
    exact mul_le_mul ha hg0 (gaussianBarrier_pos ht0).le (by positivity)
  have hT23 : ∀ k l, |fderiv ℝ f1 x (EuclideanSpace.single k 1) *
      fderiv ℝ f2 x (EuclideanSpace.single l 1)| ≤ 4 * Bη * β * C_g := fun k l ↦ by
    rw [hf1_d1 k, hf2_d1 l]
    have hrew : deriv η (‖x‖ ^ 2 + t) * (2 * x k) * (-(2 * β / t) * x l * g x t) =
        -(4 * β * (deriv η (‖x‖ ^ 2 + t) * (x k * x l)) * (g x t / t)) := by ring
    rw [hrew, abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * β),
      abs_of_pos (div_pos (gaussianBarrier_pos ht0) ht0), abs_mul, abs_mul]
    have hxy : |x k| * |x l| ≤ 1 := by
      nlinarith [hxk k, hxk l, abs_nonneg (x k), abs_nonneg (x l)]
    have h1 : |deriv η (‖x‖ ^ 2 + t)| * (|x k| * |x l|) ≤ Bη := by
      nlinarith [abs_nonneg (deriv η (‖x‖ ^ 2 + t))]
    have h2 : 4 * β * (|deriv η (‖x‖ ^ 2 + t)| * (|x k| * |x l|)) * (g x t / t) ≤
        4 * β * Bη * C_g :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hg1
        (div_nonneg (gaussianBarrier_pos ht0).le ht0.le) (by positivity)
    linarith
  have hT4 : |f1 x * hessianMatrix f2 x i j| ≤ (4 * β ^ 2 + 2 * β) * C_g := by
    rw [hf2_d2, abs_mul, abs_of_nonneg (hη_nn _)]
    have hrew : (4 * (β / t) ^ 2 * x i * x j - 2 * (β / t) * if i = j then 1 else 0) * g x t =
        4 * β ^ 2 * (x i * x j) * (g x t / t ^ 2) -
          2 * β * (if i = j then 1 else 0) * (g x t / t) := by ring
    rw [hrew]
    have hbd_in : |4 * β ^ 2 * (x i * x j) * (g x t / t ^ 2) -
        2 * β * (if i = j then 1 else 0) * (g x t / t)| ≤ (4 * β ^ 2 + 2 * β) * C_g := by
      rw [add_mul]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * β ^ 2),
          abs_of_pos (div_pos (gaussianBarrier_pos ht0) (pow_pos ht0 2)), abs_mul]
        have hxy : |x i| * |x j| ≤ 1 := by
          nlinarith [hxk i, hxk j, abs_nonneg (x i), abs_nonneg (x j)]
        exact mul_le_mul (by nlinarith) hg2
          (div_nonneg (gaussianBarrier_pos ht0).le (sq_nonneg t)) (by positivity)
      · rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * β),
          abs_of_pos (div_pos (gaussianBarrier_pos ht0) ht0)]
        exact mul_le_mul (by nlinarith) hg1
          (div_nonneg (gaussianBarrier_pos ht0).le ht0.le) (by positivity)
    exact (mul_le_mul_of_nonneg_right (hη_le1 _) (abs_nonneg _)).trans (by simpa using hbd_in)
  rw [hessianMatrix_mul hf1_cd hf2_cd i j]
  have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hT1 (hT23 i j))) (hT23 j i))) hT4)
  linarith

end ProductHessian

/-! ### Cutoff Gaussian barrier for the point-to-measure estimate -/

section CutoffBarrier

/-- Existence of the smooth cutoff Gaussian barrier `φ` on `closedBall 0 R_pm ×ˢ Icc 0 3` with
`φ ≤ 0` on the parabolic boundary, `φ ≥ 2` on `closedBall 0 r₁ × {2}`, `L_A φ ≤ 0` outside
`ball 0 (1 / 2) ×ˢ Ioo 0 (1 / 8)`, and `L_A φ ≤ K_φ` inside. -/
private theorem exists_point_to_measure_barrier (hn : 0 < n) {lam Lam r₁ : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hr₁ : 0 < r₁) :
    ∃ R_pm M_φ K_φ : ℝ, max r₁ 1 < R_pm ∧ 2 < M_φ ∧ 0 < K_φ ∧
      ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        ContinuousOn (uncurry φ) (closedBall 0 R_pm ×ˢ Icc 0 3) ∧
        ContDiffOn ℝ 2 (uncurry φ) (ball 0 R_pm ×ˢ Ioo 0 3) ∧
        (∀ x ∈ closedBall 0 R_pm, φ x 0 ≤ 0) ∧
        (∀ x ∈ sphere 0 R_pm, ∀ t ∈ Icc 0 3, φ x t ≤ 0) ∧
        (∀ x ∈ closedBall 0 r₁, 2 ≤ φ x 2) ∧
        (∀ x ∈ closedBall 0 R_pm, ∀ t ∈ Icc 0 3, φ x t ≤ M_φ) ∧
        (∀ x ∈ ball 0 R_pm, ∀ t ∈ Ioo 0 3, ∀ A : Matrix (Fin n) (Fin n) ℝ,
          IsUniformlyParabolicMatrix lam Lam A →
          ((x, t) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 8) →
            deriv (φ x) t - ∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ φ y t) x i j ≤ K_φ) ∧
          ((x, t) ∉ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 8) →
            deriv (φ x) t - ∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ φ y t) x i j ≤ 0)) := by
  let β : ℝ := 1 / (4 * lam)
  let α : ℝ := (n : ℝ) * Lam / (2 * lam)
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hlam hLam
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hβ : 0 < β := by positivity
  have hα : 0 < α := by positivity
  let c_min : ℝ := (2 : ℝ) ^ (-α) * Real.exp (-β * r₁ ^ 2 / 2)
  have hc_min : 0 < c_min := by positivity
  let m := ⌈α⌉₊ + 1
  let C_num : ℝ := (3 : ℝ) ^ m * (m.factorial : ℝ) / (β ^ m * (c_min / 2))
  let R_pm : ℝ := max (max r₁ 1 + 1) (C_num + 1)
  have hR_gt : max r₁ 1 < R_pm := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hR_ge1 : 1 ≤ R_pm := (le_max_right r₁ 1).trans hR_gt.le
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 20, 1 / 10, by norm_num, by norm_num⟩
  let η : ℝ → ℝ := fun s ↦ 1 - b s
  have hη_cd : ContDiff ℝ 2 η := contDiff_const.sub b.contDiff
  have hη_nn : ∀ s, 0 ≤ η s := fun s ↦ sub_nonneg.mpr b.le_one
  have hη_le1 : ∀ s, η s ≤ 1 := fun s ↦ sub_le_self 1 b.nonneg
  have hη_zero : ∀ s, |s| ≤ 1 / 20 → η s = 0 := fun s hs ↦ by
    have hmem : s ∈ closedBall (0 : ℝ) b.rIn := by
      simpa [b, mem_closedBall, Real.dist_eq] using hs
    simp [η, b.one_of_mem_closedBall hmem]
  have hη_one : ∀ s, 1 / 10 ≤ |s| → η s = 1 := fun s hs ↦ by
    have hdist : b.rOut ≤ dist s (0 : ℝ) := by simpa [b, Real.dist_eq] using hs
    simp [η, b.zero_of_le_dist hdist]
  let g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := gaussianBarrier α β 0 0
  let φ₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ if t ≤ 0 then 0 else η (‖x‖ ^ 2 + t) * g x t
  let φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ (4 / c_min) * (φ₀ x t - c_min / 2)
  have hφ₀_cont : ContinuousOn (uncurry φ₀) (closedBall 0 R_pm ×ˢ Icc 0 3) := by
    intro z hz
    rcases hz.2.1.eq_or_lt with ht0 | htpos
    · have hval0 : uncurry φ₀ z = 0 := by simp [uncurry, φ₀, ← ht0]
      by_cases hsmall : ‖z.1‖ ^ 2 < 1 / 20
      · have hopen : IsOpen {w : EuclideanSpace ℝ (Fin n) × ℝ | ‖w.1‖ ^ 2 + w.2 < 1 / 20} :=
          isOpen_lt ((continuous_fst.norm.pow 2).add continuous_snd) continuous_const
        have hmem : z ∈ {w : EuclideanSpace ℝ (Fin n) × ℝ | ‖w.1‖ ^ 2 + w.2 < 1 / 20} := by
          change ‖z.1‖ ^ 2 + z.2 < 1 / 20; linarith
        have hev : uncurry φ₀ =ᶠ[𝓝[closedBall 0 R_pm ×ˢ Icc 0 3] z] fun _ ↦ (0 : ℝ) := by
          filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin]
            with w hw hwc
          have hnn : 0 ≤ ‖w.1‖ ^ 2 + w.2 := add_nonneg (sq_nonneg _) hwc.2.1
          simp only [uncurry, φ₀]
          split_ifs with hle
          · rfl
          · rw [hη_zero _ (by rw [abs_of_nonneg hnn]; exact hw.le), zero_mul]
        exact (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq hev hval0
      · have hbig : 1 / 20 ≤ ‖z.1‖ ^ 2 := not_lt.mp hsmall
        have hopen : IsOpen {w : EuclideanSpace ℝ (Fin n) × ℝ | 1 / 40 < ‖w.1‖ ^ 2} :=
          isOpen_lt continuous_const (continuous_fst.norm.pow 2)
        have hmem : z ∈ {w : EuclideanSpace ℝ (Fin n) × ℝ | 1 / 40 < ‖w.1‖ ^ 2} := by
          change 1 / 40 < ‖z.1‖ ^ 2; linarith
        rw [ContinuousWithinAt, hval0]
        refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
        have htend := tendsto_rpow_neg_mul_exp_neg_div_zero hα.le (by positivity : 0 < β / 40)
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
          (htend.eventually (Metric.ball_mem_nhds 0 hε))
        have hopen_t : IsOpen {w : EuclideanSpace ℝ (Fin n) × ℝ | w.2 < δ} :=
          isOpen_lt continuous_snd continuous_const
        have hmem_t : z ∈ {w : EuclideanSpace ℝ (Fin n) × ℝ | w.2 < δ} := by
          change z.2 < δ; linarith
        filter_upwards [nhdsWithin_le_nhds ((hopen.inter hopen_t).mem_nhds ⟨hmem, hmem_t⟩),
          self_mem_nhdsWithin] with w hw _
        rw [Real.dist_eq, sub_zero]
        simp only [uncurry, φ₀]
        split_ifs with hle
        · simpa using hε
        · have hw2_pos : 0 < w.2 := not_le.mp hle
          have hnn : 0 ≤ η (‖w.1‖ ^ 2 + w.2) * g w.1 w.2 :=
            mul_nonneg (hη_nn _) (gaussianBarrier_pos hw2_pos).le
          rw [abs_of_nonneg hnn]
          have hle1 : η (‖w.1‖ ^ 2 + w.2) * g w.1 w.2 ≤
              w.2 ^ (-α) * Real.exp (-(β / 40) / w.2) := by
            calc η (‖w.1‖ ^ 2 + w.2) * g w.1 w.2
                ≤ 1 * g w.1 w.2 :=
                  mul_le_mul_of_nonneg_right (hη_le1 _) (gaussianBarrier_pos hw2_pos).le
              _ = w.2 ^ (-α) * Real.exp (-β * ‖w.1‖ ^ 2 / w.2) := by
                  simp [g, gaussianBarrier_def]
              _ ≤ w.2 ^ (-α) * Real.exp (-(β / 40) / w.2) := by
                  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                    (div_le_div_of_nonneg_right ?_ hw2_pos.le)) (by positivity)
                  have : 1 / 40 < ‖w.1‖ ^ 2 := hw.1
                  nlinarith
          have hw_ball : w.2 ∈ ball (0 : ℝ) δ := by
            rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hw2_pos]; exact hw.2
          have hlt : dist (w.2 ^ (-α) * Real.exp (-(β / 40) / w.2)) 0 < ε :=
            hδ_sub ⟨hw_ball, hw2_pos⟩
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
          exact lt_of_le_of_lt hle1 hlt
    · have hg_cd : ContDiffAt ℝ 2 (uncurry g) z :=
        (contDiffOn_gaussianBarrier α β 0 0).contDiffAt
          ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, htpos⟩)
      have hη_at : ContDiffAt ℝ 2
          (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ η (‖w.1‖ ^ 2 + w.2)) z :=
        hη_cd.contDiffAt.comp z ((contDiffAt_fst.norm_sq ℝ).add contDiffAt_snd)
      have hev : uncurry φ₀ =ᶠ[𝓝 z]
          fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ η (‖w.1‖ ^ 2 + w.2) * uncurry g w := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds htpos] with w hw
        simp [uncurry, φ₀, not_le.mpr hw]
      exact ((hη_at.mul hg_cd).continuousAt.congr hev.symm).continuousWithinAt
  have hφ_cont : ContinuousOn (uncurry φ) (closedBall 0 R_pm ×ˢ Icc 0 3) :=
    continuousOn_const.mul (hφ₀_cont.sub continuousOn_const)
  have hφ_cd : ContDiffOn ℝ 2 (uncurry φ) (ball 0 R_pm ×ˢ Ioo 0 3) := by
    intro z hz
    have htpos : 0 < z.2 := hz.2.1
    have hg_cd : ContDiffAt ℝ 2 (uncurry g) z :=
      (contDiffOn_gaussianBarrier α β 0 0).contDiffAt
        ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, htpos⟩)
    have hη_at : ContDiffAt ℝ 2
        (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ η (‖w.1‖ ^ 2 + w.2)) z :=
      hη_cd.contDiffAt.comp z ((contDiffAt_fst.norm_sq ℝ).add contDiffAt_snd)
    have hev : uncurry φ =ᶠ[𝓝 z]
        fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
          (4 / c_min) * (η (‖w.1‖ ^ 2 + w.2) * uncurry g w - c_min / 2) := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds htpos] with w hw
      simp [uncurry, φ, φ₀, not_le.mpr hw]
    exact ((contDiffAt_const.mul ((hη_at.mul hg_cd).sub contDiffAt_const)).congr_of_eventuallyEq
      hev).contDiffWithinAt
  obtain ⟨M₀, hM₀⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R_pm).prod
    isCompact_Icc).exists_bound_of_continuousOn hφ_cont
  let M_φ : ℝ := max M₀ 3
  have hη'_cont : Continuous (deriv η) := hη_cd.continuous_deriv (by norm_num)
  have hη''_cont : Continuous (deriv (deriv η)) := by
    have h1 : ContDiff ℝ 1 (deriv η) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) η from hη_cd)).2.2
    exact h1.continuous_deriv (by norm_num)
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := deriv η) hη'_cont.continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := deriv (deriv η)) hη''_cont.continuousOn
  let Bη : ℝ := max 1 (max B₁ B₂)
  have hBη_pos : 0 < Bη := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let m₂ := ⌈α + 2⌉₊ + 1
  let C_g : ℝ := max ((40 : ℝ) ^ (α + 2))
    ((3 : ℝ) ^ m₂ * (m₂.factorial : ℝ) / (β / 40) ^ m₂)
  have hC_g_pos : 0 < C_g := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hCg_bound : ∀ {p : ℝ} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ},
      0 ≤ p → p ≤ α + 2 → 1 / 20 ≤ ‖x‖ ^ 2 + t → 0 < t → t ≤ 1 / 8 →
      t ^ (-p) * Real.exp (-β * ‖x‖ ^ 2 / t) ≤ C_g := by
    intro p x t hp0 hp2 hsum ht0 ht8
    by_cases ht40 : 1 / 40 ≤ t
    · have h1 : t ^ (-p) ≤ (40 : ℝ) ^ (α + 2) := by
        calc t ^ (-p) ≤ (1 / 40 : ℝ) ^ (-p) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) ht40 (by linarith)
          _ = (40 : ℝ) ^ p := by
              rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
          _ ≤ (40 : ℝ) ^ (α + 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2
      have h2 : Real.exp (-β * ‖x‖ ^ 2 / t) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖x‖]) ht0.le)
      exact (mul_le_of_le_one_right (by positivity) h2).trans (h1.trans (le_max_left _ _))
    · have hx40 : 1 / 40 ≤ ‖x‖ ^ 2 := by linarith
      have hp_le : t ^ (-p) ≤ t ^ (-(α + 2)) :=
        Real.rpow_le_rpow_of_exponent_ge ht0 (by linarith) (by linarith)
      have hexp_le : Real.exp (-β * ‖x‖ ^ 2 / t) ≤ Real.exp (-(β / 40) / t) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith) ht0.le)
      have hbd := rpow_neg_mul_exp_neg_div_le_on_Ioc (p := α + 2) (c := β / 40)
        (by linarith) (by positivity) ht0 (by linarith)
      exact (mul_le_mul hp_le hexp_le (Real.exp_pos _).le (by positivity)).trans
        (hbd.trans (le_max_right _ _))
  let K_dt : ℝ := Bη * C_g + (α + β) * C_g
  let K_h : ℝ := (4 * Bη + 2 * Bη + 8 * Bη * β + 4 * β ^ 2 + 2 * β) * C_g
  let K_φ : ℝ := (4 / c_min) * (K_dt + (n : ℝ) ^ 2 * Lam * K_h) + 1
  refine ⟨R_pm, M_φ, K_φ, hR_gt, lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    by positivity, φ, hφ_cont, hφ_cd, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    simp only [φ, φ₀, le_refl, ↓reduceIte, zero_sub]
    have : 4 / c_min * -(c_min / 2) = -2 := by field_simp [hc_min.ne']; ring
    linarith
  · intro x hx t ht
    have hxR : ‖x‖ = R_pm := by simpa [mem_sphere_zero_iff_norm] using hx
    simp only [φ, φ₀]
    split_ifs with hle
    · have : 4 / c_min * (0 - c_min / 2) = -2 := by field_simp [hc_min.ne']; ring
      linarith
    · have ht0 : 0 < t := not_le.mp hle
      have hη1 : η (‖x‖ ^ 2 + t) = 1 :=
        hη_one _ (by rw [abs_of_nonneg (by positivity), hxR]; nlinarith)
      rw [hη1, one_mul]
      have hg_le : g x t ≤ c_min / 2 := by
        dsimp only [g]; rw [gaussianBarrier_def, sub_zero, sub_zero, hxR]
        have hbd := rpow_neg_mul_exp_neg_div_le_on_Ioc hα.le
          (by positivity : 0 < β * R_pm ^ 2) ht0 ht.2
        have h1 : (β * R_pm ^ 2) ^ m = β ^ m * R_pm ^ (2 * m) := by
          rw [mul_pow, ← pow_mul]
        have hR_pow : C_num ≤ R_pm ^ (2 * m) := by
          have hR_gt_C : C_num ≤ R_pm :=
            le_trans (le_add_of_nonneg_right zero_le_one) (le_max_right _ _)
          exact hR_gt_C.trans (le_self_pow₀ hR_ge1 (by omega))
        have hbd2 : (3 : ℝ) ^ m * (m.factorial : ℝ) / (β * R_pm ^ 2) ^ m ≤ c_min / 2 := by
          rw [h1, div_le_iff₀ (by positivity)]
          have hCdef : (3 : ℝ) ^ m * (m.factorial : ℝ) = β ^ m * (c_min / 2) * C_num := by
            dsimp only [C_num]; field_simp [hβ.ne', hc_min.ne']
          rw [hCdef]
          linarith [mul_le_mul_of_nonneg_left hR_pow (by positivity : 0 ≤ β ^ m * (c_min / 2))]
        have hbd' : t ^ (-α) * Real.exp (-β * R_pm ^ 2 / t) ≤
            (3 : ℝ) ^ m * (m.factorial : ℝ) / (β * R_pm ^ 2) ^ m := by
          simpa [mul_div_assoc, neg_mul] using hbd
        exact hbd'.trans hbd2
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hg_le)
  · intro x hx
    have hxr : ‖x‖ ≤ r₁ := by simpa [mem_closedBall_zero_iff] using hx
    have hη1 : η (‖x‖ ^ 2 + 2) = 1 :=
      hη_one _ (by rw [abs_of_nonneg (by positivity)]; linarith [sq_nonneg ‖x‖])
    simp only [φ, φ₀, show ¬((2 : ℝ) ≤ 0) by norm_num, ↓reduceIte, hη1, one_mul]
    have hg_ge : c_min ≤ g x 2 := by
      dsimp only [g, c_min]; rw [gaussianBarrier_def, sub_zero, sub_zero]
      have hxsq : ‖x‖ ^ 2 ≤ r₁ ^ 2 := by nlinarith [norm_nonneg x, hxr]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (by nlinarith [hxsq, hβ]) (by norm_num))) (by positivity)
    have h2eq : 4 / c_min * (c_min - c_min / 2) = 2 := by field_simp [hc_min.ne']; ring
    calc (2 : ℝ) = 4 / c_min * (c_min - c_min / 2) := h2eq.symm
      _ ≤ 4 / c_min * (g x 2 - c_min / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · intro x hx t ht
    have h := hM₀ (x, t) ⟨hx, ht⟩
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_max_left _ _))
  · intro x _ t ht A hA
    have ht0 : 0 < t := ht.1
    constructor
    · intro hQ
      by_cases hzero : ‖x‖ ^ 2 + t < 1 / 20
      · have hdt0 : deriv (φ x) t = 0 := by
          have hev : φ x =ᶠ[𝓝 t] fun _ ↦ (4 / c_min) * (0 - c_min / 2) := by
            have hopen : IsOpen {s : ℝ | ‖x‖ ^ 2 + s < 1 / 20} :=
              isOpen_lt (continuous_const.add continuous_id) continuous_const
            filter_upwards [hopen.mem_nhds hzero, isOpen_Ioi.mem_nhds ht0] with s hs hs0
            have hnn : 0 ≤ ‖x‖ ^ 2 + s := add_nonneg (sq_nonneg _) hs0.le
            simp [φ, φ₀, not_le.mpr hs0, hη_zero _ (by rw [abs_of_nonneg hnn]; exact hs.le)]
          rw [hev.deriv_eq, deriv_const]
        have hhess0 : ∀ i j, hessianMatrix (fun y ↦ φ y t) x i j = 0 := fun i j ↦ by
          have hev : (fun y ↦ φ y t) =ᶠ[𝓝 x] fun _ ↦ (4 / c_min) * (0 - c_min / 2) := by
            filter_upwards [(isOpen_lt ((continuous_norm.pow 2).add continuous_const)
              continuous_const).mem_nhds hzero] with y hy
            have hnn : 0 ≤ ‖y‖ ^ 2 + t := add_nonneg (sq_nonneg _) ht0.le
            simp [φ, φ₀, not_le.mpr ht0, hη_zero _ (by rw [abs_of_nonneg hnn]; exact hy.le)]
          have hfd : fderiv ℝ (fun y ↦ φ y t) =ᶠ[𝓝 x]
              fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (4 / c_min) * (0 - c_min / 2)) :=
            hev.fderiv
          rw [hessianMatrix_apply, hfd.fderiv_eq]; simp
        simp only [hdt0, hhess0, mul_zero, Finset.sum_const_zero, sub_zero]
        positivity
      · have hsum_ge : 1 / 20 ≤ ‖x‖ ^ 2 + t := not_lt.mp hzero
        have hx_lt : ‖x‖ < 1 / 2 := by simpa [mem_ball_zero_iff] using hQ.1
        have ht_lt : t < 1 / 8 := hQ.2.2
        have harg_mem : ‖x‖ ^ 2 + t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by nlinarith [norm_nonneg x]⟩
        have hη'_bd : |deriv η (‖x‖ ^ 2 + t)| ≤ Bη := by
          have h := hB₁ _ harg_mem
          rw [Real.norm_eq_abs] at h
          exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
        have hη''_bd : |deriv (deriv η) (‖x‖ ^ 2 + t)| ≤ Bη := by
          have h := hB₂ _ harg_mem
          rw [Real.norm_eq_abs] at h
          exact h.trans ((le_max_right _ _).trans (le_max_right _ _))
        have hg0 : g x t ≤ C_g := by
          simpa [g, gaussianBarrier_def] using hCg_bound hα.le (by linarith) hsum_ge ht0 ht_lt.le
        have hg1 : g x t / t ≤ C_g := by
          have heq : g x t / t = t ^ (-(α + 1)) * Real.exp (-β * ‖x‖ ^ 2 / t) := by
            dsimp only [g]; rw [gaussianBarrier_def, sub_zero, sub_zero]
            rw [show -(α + 1) = -α - 1 by ring, Real.rpow_sub ht0, Real.rpow_one]; ring
          rw [heq]; exact hCg_bound (by linarith) (by linarith) hsum_ge ht0 ht_lt.le
        have hg2 : g x t / t ^ 2 ≤ C_g := by
          have heq : g x t / t ^ 2 = t ^ (-(α + 2)) * Real.exp (-β * ‖x‖ ^ 2 / t) := by
            dsimp only [g]; rw [gaussianBarrier_def, sub_zero, sub_zero]
            rw [show -(α + 2) = -α - 2 by ring, Real.rpow_sub ht0, Real.rpow_two]; ring
          rw [heq]; exact hCg_bound (by linarith) le_rfl hsum_ge ht0 ht_lt.le
        have hdt_φ : deriv (φ x) t = (4 / c_min) *
            (deriv η (‖x‖ ^ 2 + t) * g x t +
              η (‖x‖ ^ 2 + t) * ((-α / t + β * ‖x‖ ^ 2 / t ^ 2) * g x t)) := by
          have hev : φ x =ᶠ[𝓝 t] fun s ↦ (4 / c_min) * (η (‖x‖ ^ 2 + s) * g x s - c_min / 2) := by
            filter_upwards [isOpen_Ioi.mem_nhds ht0] with s hs
            simp [φ, φ₀, not_le.mpr hs]
          rw [hev.deriv_eq]
          have h1 : HasDerivAt (fun s ↦ η (‖x‖ ^ 2 + s)) (deriv η (‖x‖ ^ 2 + t)) t := by
            have hdη := (hη_cd.differentiable (by decide) (‖x‖ ^ 2 + t)).hasDerivAt
            have h1' := hdη.comp t ((hasDerivAt_id t).const_add (‖x‖ ^ 2))
            simpa [Function.comp_def] using h1'
          have h2 : HasDerivAt (g x) ((-α / t + β * ‖x‖ ^ 2 / t ^ 2) * g x t) t := by
            simpa [g] using hasDerivAt_gaussianBarrier (α := α) (β := β) (c := 0) (t_s := 0)
              (x := x) ht0
          rw [(((h1.fun_mul h2).sub_const (c_min / 2)).const_mul (4 / c_min)).deriv]
        have hdt_le : deriv (φ x) t ≤ (4 / c_min) * K_dt := by
          rw [hdt_φ]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : deriv η (‖x‖ ^ 2 + t) * g x t ≤ Bη * C_g :=
            (mul_le_mul_of_nonneg_right (le_abs_self _) (gaussianBarrier_pos ht0).le).trans
              (mul_le_mul hη'_bd hg0 (gaussianBarrier_pos ht0).le hBη_pos.le)
          have h2 : η (‖x‖ ^ 2 + t) * ((-α / t + β * ‖x‖ ^ 2 / t ^ 2) * g x t) ≤
              (α + β) * C_g := by
            have h3 : (-α / t + β * ‖x‖ ^ 2 / t ^ 2) * g x t ≤ (α + β) * C_g := by
              have hterm1 : -α / t * g x t ≤ 0 := by
                have hg_pos : 0 < g x t := gaussianBarrier_pos ht0
                rw [neg_div, neg_mul]
                exact neg_nonpos.mpr (by positivity)
              have hterm2 : β * ‖x‖ ^ 2 / t ^ 2 * g x t ≤ β * C_g := by
                rw [show β * ‖x‖ ^ 2 / t ^ 2 * g x t = β * ‖x‖ ^ 2 * (g x t / t ^ 2) by ring]
                have hxsq1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [hx_lt, norm_nonneg x]
                have hsq1 : β * ‖x‖ ^ 2 ≤ β := by nlinarith [hxsq1, hβ]
                exact mul_le_mul hsq1 hg2 (div_nonneg (gaussianBarrier_pos ht0).le (sq_nonneg t))
                  hβ.le
              have : (-α / t + β * ‖x‖ ^ 2 / t ^ 2) * g x t =
                  -α / t * g x t + β * ‖x‖ ^ 2 / t ^ 2 * g x t := by ring
              linarith [mul_nonneg hα.le hC_g_pos.le]
            exact (mul_le_mul_of_nonneg_left h3 (hη_nn _)).trans
              (by
                simpa using mul_le_mul_of_nonneg_right (hη_le1 _)
                  (by positivity : 0 ≤ (α + β) * C_g))
          dsimp only [K_dt]; linarith
        have hhess_bd : ∀ i j, |hessianMatrix (fun y ↦ φ y t) x i j| ≤ (4 / c_min) * K_h := by
          intro i j
          have hfn : (fun y ↦ φ y t) =
              fun y ↦ (4 / c_min) * (η (‖y‖ ^ 2 + t) * g y t) + -(4 / c_min) * (c_min / 2) := by
            ext y; simp only [φ, φ₀, not_le.mpr ht0, ↓reduceIte]; ring
          have hprod_cd : ContDiffAt ℝ 2 (fun y ↦ η (‖y‖ ^ 2 + t) * g y t) x :=
            (hη_cd.contDiffAt.comp x ((contDiffAt_id.norm_sq ℝ).add contDiffAt_const)).mul
              (contDiffAt_gaussianBarrier_space ht0)
          rw [hfn, hessianMatrix_const_mul_add hprod_cd i j, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < 4 / c_min)]
          exact mul_le_mul_of_nonneg_left
            (abs_hessian_cutoff_gaussian_le hη_cd hη_nn hη_le1 hβ hBη_pos ht0 hx_lt hη'_bd
              hη''_bd hg0 hg1 hg2 i j) (by positivity)
        have hsum_le : |∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ φ y t) x i j| ≤
            (4 / c_min) * ((n : ℝ) ^ 2 * Lam * K_h) := by
          calc |∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ φ y t) x i j|
              ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j * hessianMatrix (fun y ↦ φ y t) x i j| :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
            _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, Lam * ((4 / c_min) * K_h) := by
                refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul]
                exact mul_le_mul (hA.abs_entry_le i j) (hhess_bd i j) (abs_nonneg _) hLam_pos.le
            _ = (4 / c_min) * ((n : ℝ) ^ 2 * Lam * K_h) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        have hneg_sum := neg_le_of_abs_le hsum_le
        dsimp only [K_φ]; linarith
    · intro hQ
      have hbig : 1 / 10 < ‖x‖ ^ 2 + t := by
        by_cases hx2 : ‖x‖ < 1 / 2
        · have ht8 : 1 / 8 ≤ t := by
            by_contra hlt
            exact hQ ⟨by simpa [mem_ball_zero_iff] using hx2, ht0, not_le.mp hlt⟩
          linarith [sq_nonneg ‖x‖]
        · have hx_ge : 1 / 2 ≤ ‖x‖ := not_lt.mp hx2
          nlinarith [ht0]
      have hdt_eq : deriv (φ x) t = (4 / c_min) * deriv (g x) t := by
        have hev : φ x =ᶠ[𝓝 t] fun s ↦ (4 / c_min) * (g x s - c_min / 2) := by
          filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds
            hbig, isOpen_Ioi.mem_nhds ht0] with s hs hs0
          have hnn : 0 ≤ ‖x‖ ^ 2 + s := add_nonneg (sq_nonneg _) hs0.le
          simp [φ, φ₀, not_le.mpr hs0, hη_one _ (by rw [abs_of_nonneg hnn]; exact hs.le)]
        rw [hev.deriv_eq]
        have hg' := hasDerivAt_gaussianBarrier (α := α) (β := β) (c := 0) (t_s := 0) (x := x) ht0
        rw [((hg'.sub_const (c_min / 2)).const_mul (4 / c_min)).deriv, hg'.deriv]
      have hhess_eq : ∀ i j, hessianMatrix (fun y ↦ φ y t) x i j =
          (4 / c_min) * hessianMatrix (fun y ↦ g y t) x i j := fun i j ↦ by
        have hev : (fun y ↦ φ y t) =ᶠ[𝓝 x]
            fun y ↦ (4 / c_min) * g y t + -(4 / c_min) * (c_min / 2) := by
          filter_upwards [(isOpen_lt continuous_const
            ((continuous_norm.pow 2).add continuous_const)).mem_nhds hbig] with y hy
          have hnn : 0 ≤ ‖y‖ ^ 2 + t := add_nonneg (sq_nonneg _) ht0.le
          simp only [φ, φ₀, not_le.mpr ht0, ↓reduceIte,
            hη_one _ (by rw [abs_of_nonneg hnn]; exact hy.le), one_mul]
          ring
        rw [hessianMatrix_apply, (hev.fderiv (𝕜 := ℝ)).fderiv_eq, ← hessianMatrix_apply]
        exact hessianMatrix_const_mul_add (contDiffAt_gaussianBarrier_space ht0) i j
      have hsum_eq : ∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ φ y t) x i j =
          (4 / c_min) * ∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ g y t) x i j := by
        simp_rw [hhess_eq]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hdt_eq, hsum_eq, ← mul_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (deriv_sub_sum_mul_hessian_gaussianBarrier_le_zero hlam ht0 hA)

end CutoffBarrier

/-! ### Parabolic scaling and the scaled point-to-measure lemma -/

section ScaledPointToMeasure

/-- Parabolic affine scaling `T(X, S) = (c + r • X, t₀ + r² * S)` multiplies Lebesgue volume
by `r^(n + 2)`. -/
theorem volume_image_parabolicScale {c : EuclideanSpace ℝ (Fin n)} {r t₀ : ℝ} (hr : 0 < r)
    (E : Set (EuclideanSpace ℝ (Fin n) × ℝ)) :
    volume ((fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ (c + r • z.1, t₀ + r ^ 2 * z.2)) '' E) =
      ENNReal.ofReal (r ^ (n + 2)) * volume E := by
  let L : (EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    LinearMap.prodMap (r • LinearMap.id) (r ^ 2 • LinearMap.id)
  have hcomp : (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ (c + r • z.1, t₀ + r ^ 2 * z.2)) =
      (fun w ↦ (c, t₀) + w) ∘ L := by
    ext ⟨x, t⟩ <;> simp [L]
  rw [hcomp, image_comp, Measure.volume_eq_prod]
  have hadd : ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume : Measure ℝ))
      ((fun w ↦ (c, t₀) + w) '' (L '' E)) =
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume : Measure ℝ)) (L '' E) := by
    rw [image_add_left]
    exact measure_preimage_add _ _ _
  rw [hadd, Measure.addHaar_image_linearMap]
  have hdet : L.det = r ^ (n + 2) := by
    rw [show L = LinearMap.prodMap (r • LinearMap.id) (r ^ 2 • LinearMap.id) from rfl,
      LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul,
      LinearMap.det_id, LinearMap.det_id, mul_one, mul_one,
      finrank_euclideanSpace_fin, Module.finrank_self, pow_one, pow_add]
  rw [hdet, abs_of_pos (pow_pos hr (n + 2))]

/-- Parabolic rescaling of a `C²` supersolution `L_a u ≥ -f₀` to unit scale. -/
private theorem rescaled_supersolution {c : EuclideanSpace ℝ (Fin n)} {R r t₀ s f₀ : ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hu_cd : ContDiffOn ℝ 2 (uncurry u) (ball c (R * r) ×ˢ Ioo t₀ (t₀ + 3 * r ^ 2)))
    (hu_super : ∀ x ∈ ball c (R * r), ∀ t ∈ Ioo t₀ (t₀ + 3 * r ^ 2),
      -f₀ ≤ deriv (u x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j)
    {X : EuclideanSpace ℝ (Fin n)} (hX : X ∈ ball 0 R) {S : ℝ} (hS : S ∈ Ioo (0 : ℝ) 3) :
    -(f₀ * r ^ 2 / s) ≤
      deriv (fun τ ↦ s⁻¹ * u (c + r • X) (t₀ + r ^ 2 * τ)) S -
        ∑ i, ∑ j, a (c + r • X) (t₀ + r ^ 2 * S) i j *
          hessianMatrix (fun Y ↦ s⁻¹ * u (c + r • Y) (t₀ + r ^ 2 * S)) X i j := by
  have hx_mem : c + r • X ∈ ball c (R * r) := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    have hX' : ‖X‖ < R := by simpa [mem_ball_zero_iff] using hX
    nlinarith
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have ht_mem : t₀ + r ^ 2 * S ∈ Ioo t₀ (t₀ + 3 * r ^ 2) :=
    ⟨by nlinarith [hS.1, hr2], by nlinarith [hS.2, hr2]⟩
  have hu_at : ContDiffAt ℝ 2 (uncurry u) (c + r • X, t₀ + r ^ 2 * S) :=
    hu_cd.contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hx_mem, ht_mem⟩)
  have hdt : deriv (fun τ ↦ s⁻¹ * u (c + r • X) (t₀ + r ^ 2 * τ)) S =
      s⁻¹ * r ^ 2 * deriv (u (c + r • X)) (t₀ + r ^ 2 * S) := by
    have hu_t : DifferentiableAt ℝ (u (c + r • X)) (t₀ + r ^ 2 * S) := by
      have heq : u (c + r • X) = uncurry u ∘ fun τ ↦ (c + r • X, τ) := rfl
      rw [heq]
      exact (hu_at.comp (t₀ + r ^ 2 * S) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by decide)
    have hlin : HasDerivAt (fun τ : ℝ ↦ t₀ + r ^ 2 * τ) (r ^ 2) S := by
      simpa using ((hasDerivAt_id S).const_mul (r ^ 2)).const_add t₀
    have hd := ((hu_t.hasDerivAt.comp S hlin).const_mul s⁻¹).deriv
    change deriv (fun τ ↦ s⁻¹ * u (c + r • X) (t₀ + r ^ 2 * τ)) S = _ at hd
    rw [hd]; ring
  have hhess : ∀ i j, hessianMatrix (fun Y ↦ s⁻¹ * u (c + r • Y) (t₀ + r ^ 2 * S)) X i j =
      s⁻¹ * r ^ 2 * hessianMatrix (fun y ↦ u y (t₀ + r ^ 2 * S)) (c + r • X) i j := fun i j ↦ by
    have hu_x : ContDiffAt ℝ 2 (fun y ↦ u y (t₀ + r ^ 2 * S)) (c + r • X) := by
      have heq : (fun y ↦ u y (t₀ + r ^ 2 * S)) = uncurry u ∘ fun y ↦ (y, t₀ + r ^ 2 * S) := rfl
      rw [heq]; exact hu_at.comp (c + r • X) (contDiffAt_id.prodMk contDiffAt_const)
    have haff : ∀ Y, HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin n) ↦ c + r • Z)
        (r • ContinuousLinearMap.id ℝ _) Y := fun Y ↦ by
      simpa using ((hasFDerivAt_id Y).const_smul r).const_add c
    have hfd1 : fderiv ℝ (fun Y ↦ s⁻¹ * u (c + r • Y) (t₀ + r ^ 2 * S)) =ᶠ[𝓝 X]
        fun Y ↦ (s⁻¹ * r) • fderiv ℝ (fun y ↦ u y (t₀ + r ^ 2 * S)) (c + r • Y) := by
      have hcont_aff : Continuous (fun Y : EuclideanSpace ℝ (Fin n) ↦ c + r • Y) := by fun_prop
      have hopen_x : ∀ᶠ Y in 𝓝 X,
          DifferentiableAt ℝ (fun y ↦ u y (t₀ + r ^ 2 * S)) (c + r • Y) :=
        hcont_aff.continuousAt.eventually
          ((hu_x.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by decide))
      filter_upwards [hopen_x] with Y hY
      have hd1 := ((hY.hasFDerivAt.comp Y (haff Y)).const_mul s⁻¹).fderiv
      change fderiv ℝ (fun Z ↦ s⁻¹ * u (c + r • Z) (t₀ + r ^ 2 * S)) Y = _ at hd1
      rw [hd1]
      ext v; simp [mul_assoc, mul_comm, mul_left_comm]
    rw [hessianMatrix_apply, hfd1.fderiv_eq]
    have hfd2_at : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ u y (t₀ + r ^ 2 * S))) (c + r • X) :=
      (hu_x.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    have hd2 := ((hfd2_at.hasFDerivAt.comp X (haff X)).const_smul (s⁻¹ * r)).fderiv
    change fderiv ℝ (fun Y ↦ (s⁻¹ * r) • fderiv ℝ (fun y ↦ u y (t₀ + r ^ 2 * S)) (c + r • Y)) X =
      _ at hd2
    rw [hd2]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, hessianMatrix_apply, smul_eq_mul]
    ring
  rw [hdt]
  have hsum : ∑ i, ∑ j, a (c + r • X) (t₀ + r ^ 2 * S) i j *
        hessianMatrix (fun Y ↦ s⁻¹ * u (c + r • Y) (t₀ + r ^ 2 * S)) X i j =
      s⁻¹ * r ^ 2 * ∑ i, ∑ j, a (c + r • X) (t₀ + r ^ 2 * S) i j *
        hessianMatrix (fun y ↦ u y (t₀ + r ^ 2 * S)) (c + r • X) i j := by
    simp_rw [hhess]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, ← mul_sub]
  have hsup := hu_super (c + r • X) hx_mem (t₀ + r ^ 2 * S) ht_mem
  have hmul := mul_le_mul_of_nonneg_left hsup (by positivity : 0 ≤ s⁻¹ * r ^ 2)
  have heq_f : -(f₀ * r ^ 2 / s) = s⁻¹ * r ^ 2 * -f₀ := by field_simp [hs.ne']
  linarith

/-- Unit-scale Krylov–Safonov–Tso point-to-measure estimate from a cutoff barrier `φ` and
unit-scale supersolution `ũ` on `closedBall 0 R_pm ×ˢ Icc 0 3`. -/
private theorem unit_point_to_measure (hn : 0 < n) {lam Lam r₁ R_pm M_φ K_φ ω_n ε_pm μ_pm : ℝ}
    {φ ũ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {ã : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hlam : 0 < lam) (hR_gt : max r₁ 1 < R_pm) (hK_pos : 0 < K_φ)
    (hω_pos : 0 < ω_n)
    (hω_eq : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal ω_n)
    (hε_pos : 0 < ε_pm) (hε_le_K : ε_pm ≤ K_φ) (hε_le_1 : ε_pm ≤ 1)
    (hε_vol : ε_pm * (3 * R_pm ^ n * ω_n) ≤
      (1 / (2 * (4 * R_pm) ^ n)) * ω_n * ((n : ℝ) ^ n * lam ^ n) / 2)
    (hμ_pos : 0 < μ_pm)
    (hμ_vol : μ_pm * ((1 / 2 : ℝ) ^ n * ω_n) * ((2 * K_φ) ^ (n + 1) / ((n : ℝ) ^ n * lam ^ n)) ≤
      (1 / (2 * (4 * R_pm) ^ n)) * ω_n / 2)
    (hφ_cont : ContinuousOn (uncurry φ) (closedBall 0 R_pm ×ˢ Icc 0 3))
    (hφ_cd : ContDiffOn ℝ 2 (uncurry φ) (ball 0 R_pm ×ˢ Ioo 0 3))
    (hφ_bot : ∀ x ∈ closedBall 0 R_pm, φ x 0 ≤ 0)
    (hφ_lat : ∀ x ∈ sphere 0 R_pm, ∀ t ∈ Icc 0 3, φ x t ≤ 0)
    (hφ_at2 : ∀ x ∈ closedBall 0 r₁, 2 ≤ φ x 2)
    (hφ_le : ∀ x ∈ closedBall 0 R_pm, ∀ t ∈ Icc 0 3, φ x t ≤ M_φ)
    (hφ_pde : ∀ x ∈ ball 0 R_pm, ∀ t ∈ Ioo 0 3, ∀ A : Matrix (Fin n) (Fin n) ℝ,
      IsUniformlyParabolicMatrix lam Lam A →
      ((x, t) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 8) →
        deriv (φ x) t - ∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ φ y t) x i j ≤ K_φ) ∧
      ((x, t) ∉ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 8) →
        deriv (φ x) t - ∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ φ y t) x i j ≤ 0))
    (hã : ∀ X ∈ ball 0 R_pm, ∀ S ∈ Ioo (0 : ℝ) 3, IsUniformlyParabolicMatrix lam Lam (ã X S))
    (hũ_cont : ContinuousOn (uncurry ũ) (closedBall 0 R_pm ×ˢ Icc 0 3))
    (hũ_cd : ContDiffOn ℝ 2 (uncurry ũ) (ball 0 R_pm ×ˢ Ioo 0 3))
    (hũ_nn : ∀ X ∈ closedBall 0 R_pm, ∀ S ∈ Icc (0 : ℝ) 3, 0 ≤ ũ X S)
    (hũ_super : ∀ X ∈ ball 0 R_pm, ∀ S ∈ Ioo (0 : ℝ) 3,
      -ε_pm ≤ deriv (ũ X) S - ∑ i, ∑ j, ã X S i j * hessianMatrix (fun Y ↦ ũ Y S) X i j)
    {X_star : EuclideanSpace ℝ (Fin n)} (hX_star_r1 : X_star ∈ closedBall 0 r₁)
    (hũ_star : ũ X_star 2 ≤ 1) :
    ENNReal.ofReal μ_pm * volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (0 : ℝ) 1) ≤
      volume ({z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (0 : ℝ) 1 |
        ũ z.1 z.2 < M_φ}) := by
  have hR_pos : 0 < R_pm := lt_of_lt_of_le (by positivity) (le_trans (le_max_right r₁ 1) hR_gt.le)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set c_lhs : ℝ := (1 / (2 * (4 * R_pm) ^ n)) * ω_n
  set vol_big : ℝ := 3 * R_pm ^ n * ω_n
  set denom : ℝ := (n : ℝ) ^ n * lam ^ n
  set vol_Q : ℝ := (1 / 2 : ℝ) ^ n * ω_n
  set c_rhs : ℝ := (2 * K_φ) ^ (n + 1) / denom
  have hc_lhs : 0 < c_lhs := by positivity
  have hvol_big_pos : 0 < vol_big := by positivity
  have hdenom_pos : 0 < denom := by positivity
  have hvol_Q_pos : 0 < vol_Q := by positivity
  have hc_rhs_pos : 0 < c_rhs := by positivity
  let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun X S ↦ φ X S - ũ X S
  have hv_cont : ContinuousOn (uncurry v) (closedBall 0 R_pm ×ˢ Icc 0 3) := hφ_cont.sub hũ_cont
  have hv_cd : ContDiffOn ℝ 2 (uncurry v) (ball 0 R_pm ×ˢ Ioo 0 3) := hφ_cd.sub hũ_cd
  have hX_star_ball : X_star ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R_pm :=
    closedBall_subset_ball (lt_of_le_of_lt (le_max_left r₁ 1) hR_gt) hX_star_r1
  have hv_star : 1 ≤ v X_star 2 := by
    have h1 := hφ_at2 X_star hX_star_r1
    dsimp only [v]; linarith
  let Q_small : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo 0 (1 / 8)
  let F_rhs : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun X S ↦ Q_small.indicator (fun _ ↦ K_φ) (X, S) + ε_pm
  have hv_bot : ∀ X ∈ closedBall 0 R_pm, v X 0 ≤ 0 := fun X hX ↦ by
    have h1 := hφ_bot X hX
    have h2 := hũ_nn X hX 0 ⟨le_rfl, by norm_num⟩
    dsimp only [v]; linarith
  have hv_lat : ∀ X ∈ sphere 0 R_pm, ∀ S ∈ Icc (0 : ℝ) 3, v X S ≤ 0 := fun X hX S hS ↦ by
    have h1 := hφ_lat X hX S hS
    have h2 := hũ_nn X (sphere_subset_closedBall hX) S hS
    dsimp only [v]; linarith
  have hv_pde : ∀ z ∈ qbParUpContactSet v 0 R_pm 0 3,
      deriv (v z.1) z.2 - ∑ i, ∑ j, ã z.1 z.2 i j * hessianMatrix (fun Y ↦ v Y z.2) z.1 i j ≤
        F_rhs z.1 z.2 := fun z hz ↦ by
    obtain ⟨hX, hS, -⟩ := qb_mem_parUpContactSet.mp hz
    have hΩ : IsOpen (ball (0 : EuclideanSpace ℝ (Fin n)) R_pm ×ˢ Ioo (0 : ℝ) 3) :=
      isOpen_ball.prod isOpen_Ioo
    have hφ_at := hφ_cd.contDiffAt (hΩ.mem_nhds ⟨hX, hS⟩)
    have hũ_at := hũ_cd.contDiffAt (hΩ.mem_nhds ⟨hX, hS⟩)
    have hdt_v : deriv (v z.1) z.2 = deriv (φ z.1) z.2 - deriv (ũ z.1) z.2 := by
      have hd1 : DifferentiableAt ℝ (φ z.1) z.2 := by
        have heq : φ z.1 = uncurry φ ∘ fun τ ↦ (z.1, τ) := rfl
        rw [heq]
        exact (hφ_at.comp z.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
      have hd2 : DifferentiableAt ℝ (ũ z.1) z.2 := by
        have heq : ũ z.1 = uncurry ũ ∘ fun τ ↦ (z.1, τ) := rfl
        rw [heq]
        exact (hũ_at.comp z.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
      exact (hd1.hasDerivAt.fun_sub hd2.hasDerivAt).deriv
    have hφ_x : ContDiffAt ℝ 2 (fun Y ↦ φ Y z.2) z.1 := by
      have heq : (fun Y ↦ φ Y z.2) = uncurry φ ∘ fun Y ↦ (Y, z.2) := rfl
      rw [heq]; exact hφ_at.comp z.1 (contDiffAt_id.prodMk contDiffAt_const)
    have hũ_x : ContDiffAt ℝ 2 (fun Y ↦ ũ Y z.2) z.1 := by
      have heq : (fun Y ↦ ũ Y z.2) = uncurry ũ ∘ fun Y ↦ (Y, z.2) := rfl
      rw [heq]; exact hũ_at.comp z.1 (contDiffAt_id.prodMk contDiffAt_const)
    have hsum_v : ∑ i, ∑ j, ã z.1 z.2 i j * hessianMatrix (fun Y ↦ v Y z.2) z.1 i j =
        (∑ i, ∑ j, ã z.1 z.2 i j * hessianMatrix (fun Y ↦ φ Y z.2) z.1 i j) -
          (∑ i, ∑ j, ã z.1 z.2 i j * hessianMatrix (fun Y ↦ ũ Y z.2) z.1 i j) := by
      have hsub : ∀ i j, hessianMatrix (fun Y ↦ v Y z.2) z.1 i j =
          hessianMatrix (fun Y ↦ φ Y z.2) z.1 i j - hessianMatrix (fun Y ↦ ũ Y z.2) z.1 i j :=
        fun i j ↦ lsu_hessMat_sub hφ_x hũ_x i j
      simp_rw [hsub, mul_sub, Finset.sum_sub_distrib]
    rw [hdt_v, hsum_v]
    have h2 := hũ_super z.1 hX z.2 hS
    have hφ_both := hφ_pde z.1 hX z.2 hS (ã z.1 z.2) (hã z.1 hX z.2 hS)
    dsimp only [F_rhs, Q_small]
    by_cases hzQ : (z.1, z.2) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 8)
    · rw [indicator_of_mem hzQ]
      linarith [hφ_both.1 hzQ]
    · rw [indicator_of_notMem hzQ]
      linarith [hφ_both.2 hzQ]
  have habp := parabolic_abp_lintegral (a := ã) (f := F_rhs) (Lam := Lam) hn hR_pos hlam
    hv_cont hv_cd hv_bot hv_lat
    (fun z hz ↦ by
      obtain ⟨hX, hS, -⟩ := qb_mem_parUpContactSet.mp hz
      exact hã z.1 hX z.2 hS)
    hv_pde hX_star_ball (show (2 : ℝ) ∈ Ioo 0 3 by norm_num) (lt_of_lt_of_le zero_lt_one hv_star)
  set Γ := qbParUpContactSet v 0 R_pm 0 3
  have hQ_meas : MeasurableSet Q_small := isOpen_ball.measurableSet.prod isOpen_Ioo.measurableSet
  have hΓ_sub_big : Γ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) R_pm ×ˢ Ioo 0 3 := fun z hz ↦ by
    obtain ⟨hX, hS, -⟩ := qb_mem_parUpContactSet.mp hz; exact ⟨hX, hS⟩
  have hΓ_lt : ∀ z ∈ Γ, ũ z.1 z.2 < M_φ := fun z hz ↦ by
    obtain ⟨hX, hS, hv_pos, -⟩ := qb_mem_parUpContactSet.mp hz
    have hφ_bd := hφ_le z.1 (ball_subset_closedBall hX) z.2 ⟨hS.1.le, hS.2.le⟩
    dsimp only [v] at hv_pos; linarith
  let E_unit : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    {z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo 0 1 | ũ z.1 z.2 < M_φ}
  have hΓ_inter_sub : Γ ∩ Q_small ⊆ E_unit := fun z ⟨hzΓ, hzQ⟩ ↦
    ⟨⟨hzQ.1, hzQ.2.1, hzQ.2.2.trans (by norm_num)⟩, hΓ_lt z hzΓ⟩
  have hlhs_ge : ENNReal.ofReal c_lhs ≤
      ENNReal.ofReal (v X_star 2 ^ (n + 1) / (2 * (4 * R_pm) ^ n)) *
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [hω_eq, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hv_pow : (1 : ℝ) ≤ v X_star 2 ^ (n + 1) := one_le_pow₀ hv_star
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv_pow (by positivity)) hω_pos.le
  have hrhs_le :
      (∫⁻ z in Γ, ENNReal.ofReal ((max (F_rhs z.1 z.2) 0) ^ (n + 1) / denom)) ≤
        ENNReal.ofReal (c_lhs / 2) + ENNReal.ofReal c_rhs * volume E_unit := by
    have hsplit := lintegral_add_compl
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ENNReal.ofReal ((max (F_rhs z.1 z.2) 0) ^ (n + 1) / denom))
      (μ := volume.restrict Γ) hQ_meas
    rw [← hsplit, Measure.restrict_restrict hQ_meas, Measure.restrict_restrict hQ_meas.compl,
      inter_comm Q_small Γ, inter_comm Q_smallᶜ Γ]
    have hP1 : (∫⁻ z in Γ ∩ Q_small,
        ENNReal.ofReal ((max (F_rhs z.1 z.2) 0) ^ (n + 1) / denom)) ≤
        ENNReal.ofReal c_rhs * volume E_unit := by
      calc (∫⁻ z in Γ ∩ Q_small,
            ENNReal.ofReal ((max (F_rhs z.1 z.2) 0) ^ (n + 1) / denom))
          ≤ ∫⁻ _z in Γ ∩ Q_small, ENNReal.ofReal c_rhs := by
            refine setLIntegral_mono_ae' ((qb_meas_parUpContactSet
              (hv_cd.of_le (by norm_num))).inter hQ_meas)
              (Filter.Eventually.of_forall fun z hz ↦ ?_)
            refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hdenom_pos.le)
            have h1 : F_rhs z.1 z.2 = K_φ + ε_pm := by
              dsimp only [F_rhs]; rw [indicator_of_mem hz.2]
            rw [h1, max_eq_left (by positivity)]
            exact pow_le_pow_left₀ (by positivity) (by linarith) (n + 1)
        _ = ENNReal.ofReal c_rhs * volume (Γ ∩ Q_small) := by rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal c_rhs * volume E_unit :=
            mul_le_mul_of_nonneg_left (measure_mono hΓ_inter_sub) zero_le
    have hP2 : (∫⁻ z in Γ ∩ Q_smallᶜ,
        ENNReal.ofReal ((max (F_rhs z.1 z.2) 0) ^ (n + 1) / denom)) ≤
        ENNReal.ofReal (c_lhs / 2) := by
      have hvol_big : volume (ball (0 : EuclideanSpace ℝ (Fin n)) R_pm ×ˢ Ioo (0 : ℝ) 3) =
          ENNReal.ofReal vol_big := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero,
          Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin n)) hR_pos,
          finrank_euclideanSpace_fin, hω_eq,
          ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ R_pm ^ n),
          ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ R_pm ^ n * ω_n)]
        congr 1; ring
      calc (∫⁻ z in Γ ∩ Q_smallᶜ,
            ENNReal.ofReal ((max (F_rhs z.1 z.2) 0) ^ (n + 1) / denom))
          ≤ ∫⁻ _z in Γ ∩ Q_smallᶜ, ENNReal.ofReal (ε_pm ^ (n + 1) / denom) := by
            refine setLIntegral_mono_ae' ((qb_meas_parUpContactSet
              (hv_cd.of_le (by norm_num))).inter hQ_meas.compl)
              (Filter.Eventually.of_forall fun z hz ↦ ?_)
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : F_rhs z.1 z.2 = ε_pm := by
              dsimp only [F_rhs]; rw [indicator_of_notMem hz.2, zero_add]
            rw [h1, max_eq_left hε_pos.le]
        _ = ENNReal.ofReal (ε_pm ^ (n + 1) / denom) * volume (Γ ∩ Q_smallᶜ) := by
            rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal (ε_pm ^ (n + 1) / denom) *
            volume (ball (0 : EuclideanSpace ℝ (Fin n)) R_pm ×ˢ Ioo (0 : ℝ) 3) :=
            mul_le_mul_of_nonneg_left
              (measure_mono (inter_subset_left.trans hΓ_sub_big)) zero_le
        _ = ENNReal.ofReal (ε_pm ^ (n + 1) / denom * vol_big) := by
            rw [hvol_big, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (c_lhs / 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow_le : ε_pm ^ (n + 1) ≤ ε_pm := by
              rw [pow_succ]
              exact mul_le_of_le_one_left hε_pos.le (pow_le_one₀ hε_pos.le hε_le_1)
            have hε2 : ε_pm / denom * vol_big ≤ c_lhs / 2 := by
              rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
              have hdiv : c_lhs / 2 * denom = c_lhs * denom / 2 := by ring
              rw [hdiv]; exact hε_vol
            exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_le hdenom_pos.le)
              hvol_big_pos.le).trans hε2
    rw [add_comm]
    exact add_le_add hP2 hP1
  have hcomb : ENNReal.ofReal c_lhs ≤
      ENNReal.ofReal (c_lhs / 2) + ENNReal.ofReal c_rhs * volume E_unit :=
    hlhs_ge.trans (habp.trans hrhs_le)
  have hhalf : ENNReal.ofReal (c_lhs / 2) ≤ ENNReal.ofReal c_rhs * volume E_unit := by
    have hsplit_lhs : ENNReal.ofReal c_lhs =
        ENNReal.ofReal (c_lhs / 2) + ENNReal.ofReal (c_lhs / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    rw [hsplit_lhs] at hcomb
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hcomb
  have hvol_Q_eq : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (0 : ℝ) 1) =
      ENNReal.ofReal vol_Q := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
      mul_one, Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin n)) (by norm_num),
      finrank_euclideanSpace_fin, hω_eq,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (1 / 2) ^ n)]
  rw [hvol_Q_eq, ← ENNReal.ofReal_mul hμ_pos.le]
  have hmul_rhs : ENNReal.ofReal c_rhs * ENNReal.ofReal (μ_pm * vol_Q) ≤
      ENNReal.ofReal c_rhs * volume E_unit := by
    rw [← ENNReal.ofReal_mul hc_rhs_pos.le]
    have hle : c_rhs * (μ_pm * vol_Q) ≤ c_lhs / 2 := by
      rw [show c_rhs * (μ_pm * vol_Q) = μ_pm * vol_Q * c_rhs by ring]
      exact hμ_vol
    exact (ENNReal.ofReal_le_ofReal hle).trans hhalf
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc_rhs_pos).ne'
    ENNReal.ofReal_ne_top).mp hmul_rhs

/-- Image of the unit parabolic cylinder under parabolic scaling `(X, S) ↦ (c + r • X, t₀ + r² S)`.
-/
private theorem parabolicScale_image_unit_cyl {c : EuclideanSpace ℝ (Fin n)} {r t₀ : ℝ}
    (hr : 0 < r) :
    (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ (c + r • z.1, t₀ + r ^ 2 * z.2)) ''
        (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (0 : ℝ) 1) =
      ball c (r / 2) ×ˢ Ioo t₀ (t₀ + r ^ 2) := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  ext ⟨x, t⟩
  simp only [mem_image, mem_prod, mem_ball, mem_Ioo, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨⟨X, S⟩, ⟨hX, hS0, hS1⟩, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    refine ⟨?_, by nlinarith [hr2, hS0], by nlinarith [hr2, hS1]⟩
    simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]; nlinarith
  · rintro ⟨hx, ht0', ht1'⟩
    refine ⟨(r⁻¹ • (x - c), (t - t₀) / r ^ 2), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr]; linarith
    · exact div_pos (sub_pos.mpr ht0') hr2
    · rw [div_lt_one hr2]; linarith
    · refine Prod.ext ?_ ?_
      · simp [smul_smul, mul_inv_cancel₀ hr.ne']
      · simp [mul_div_cancel₀ _ hr2.ne']

/-- Parabolic rescaling step for `point_to_measure_scaled`, separated to keep elaboration fast. -/
private theorem point_to_measure_scaled_apply (hn : 0 < n)
    {lam Lam r₁ R_pm M_φ K_φ ω_n ε_pm μ_pm : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hlam : 0 < lam) (hR_gt : max r₁ 1 < R_pm) (hK_pos : 0 < K_φ)
    (hω_pos : 0 < ω_n)
    (hω_eq : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal ω_n)
    (hε_pos : 0 < ε_pm) (hε_le_K : ε_pm ≤ K_φ) (hε_le_1 : ε_pm ≤ 1)
    (hε_vol : ε_pm * (3 * R_pm ^ n * ω_n) ≤
      (1 / (2 * (4 * R_pm) ^ n)) * ω_n * ((n : ℝ) ^ n * lam ^ n) / 2)
    (hμ_pos : 0 < μ_pm)
    (hμ_vol : μ_pm * ((1 / 2 : ℝ) ^ n * ω_n) * ((2 * K_φ) ^ (n + 1) / ((n : ℝ) ^ n * lam ^ n)) ≤
      (1 / (2 * (4 * R_pm) ^ n)) * ω_n / 2)
    (hφ_cont : ContinuousOn (uncurry φ) (closedBall 0 R_pm ×ˢ Icc 0 3))
    (hφ_cd : ContDiffOn ℝ 2 (uncurry φ) (ball 0 R_pm ×ˢ Ioo 0 3))
    (hφ_bot : ∀ x ∈ closedBall 0 R_pm, φ x 0 ≤ 0)
    (hφ_lat : ∀ x ∈ sphere 0 R_pm, ∀ t ∈ Icc 0 3, φ x t ≤ 0)
    (hφ_at2 : ∀ x ∈ closedBall 0 r₁, 2 ≤ φ x 2)
    (hφ_le : ∀ x ∈ closedBall 0 R_pm, ∀ t ∈ Icc 0 3, φ x t ≤ M_φ)
    (hφ_pde : ∀ x ∈ ball 0 R_pm, ∀ t ∈ Ioo 0 3, ∀ A : Matrix (Fin n) (Fin n) ℝ,
      IsUniformlyParabolicMatrix lam Lam A →
      ((x, t) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 8) →
        deriv (φ x) t - ∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ φ y t) x i j ≤ K_φ) ∧
      ((x, t) ∉ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 8) →
        deriv (φ x) t - ∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ φ y t) x i j ≤ 0))
    {c : EuclideanSpace ℝ (Fin n)} {r t₀ s f₀ : ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hr : 0 < r) (hs : 0 < s) (hf_small : f₀ * r ^ 2 ≤ ε_pm * s)
    (ha : ∀ x ∈ ball c (R_pm * r), ∀ t ∈ Ioo t₀ (t₀ + 3 * r ^ 2),
      IsUniformlyParabolicMatrix lam Lam (a x t))
    (hu_cont : ContinuousOn (uncurry u) (closedBall c (R_pm * r) ×ˢ Icc t₀ (t₀ + 3 * r ^ 2)))
    (hu_cd : ContDiffOn ℝ 2 (uncurry u) (ball c (R_pm * r) ×ˢ Ioo t₀ (t₀ + 3 * r ^ 2)))
    (hu_nn : ∀ x ∈ closedBall c (R_pm * r), ∀ t ∈ Icc t₀ (t₀ + 3 * r ^ 2), 0 ≤ u x t)
    (hu_super : ∀ x ∈ ball c (R_pm * r), ∀ t ∈ Ioo t₀ (t₀ + 3 * r ^ 2),
      -f₀ ≤ deriv (u x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : x_star ∈ closedBall c (r₁ * r))
    (hu_star : u x_star (t₀ + 2 * r ^ 2) ≤ s) :
    ENNReal.ofReal μ_pm * volume (ball c (r / 2) ×ˢ Ioo t₀ (t₀ + r ^ 2)) ≤
      volume ({z ∈ ball c (r / 2) ×ˢ Ioo t₀ (t₀ + r ^ 2) | u z.1 z.2 < M_φ * s}) := by
  let T : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ :=
    fun z ↦ (c + r • z.1, t₀ + r ^ 2 * z.2)
  let ũ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun X S ↦ s⁻¹ * u (c + r • X) (t₀ + r ^ 2 * S)
  let ã : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun X S ↦ a (c + r • X) (t₀ + r ^ 2 * S)
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hT_cb : MapsTo T (closedBall 0 R_pm ×ˢ Icc 0 3)
      (closedBall c (R_pm * r) ×ˢ Icc t₀ (t₀ + 3 * r ^ 2)) := by
    rintro ⟨X, S⟩ ⟨hX, hS⟩
    have hX' : ‖X‖ ≤ R_pm := by simpa [mem_closedBall_zero_iff] using hX
    have h1 : c + r • X ∈ closedBall c (R_pm * r) := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
        mul_comm]
      exact mul_le_mul_of_nonneg_right hX' hr.le
    have h2 : t₀ ≤ t₀ + r ^ 2 * S := le_add_of_nonneg_right (mul_nonneg hr2.le hS.1)
    have h3 : t₀ + r ^ 2 * S ≤ t₀ + 3 * r ^ 2 := by
      rw [mul_comm 3 (r ^ 2)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hS.2 hr2.le)
    exact ⟨h1, h2, h3⟩
  have hT_open : MapsTo T (ball 0 R_pm ×ˢ Ioo 0 3)
      (ball c (R_pm * r) ×ˢ Ioo t₀ (t₀ + 3 * r ^ 2)) := by
    rintro ⟨X, S⟩ ⟨hX, hS⟩
    have hX' : ‖X‖ < R_pm := by simpa [mem_ball_zero_iff] using hX
    have h1 : c + r • X ∈ ball c (R_pm * r) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
        mul_comm]
      exact mul_lt_mul_of_pos_right hX' hr
    have h2 : t₀ < t₀ + r ^ 2 * S := lt_add_of_pos_right t₀ (mul_pos hr2 hS.1)
    have h3 : t₀ + r ^ 2 * S < t₀ + 3 * r ^ 2 := by
      rw [mul_comm 3 (r ^ 2)]
      exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hS.2 hr2)
    exact ⟨h1, h2, h3⟩
  have hT_cd1 : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ c + r • z.1) :=
    contDiff_const.add (contDiff_fst.const_smul r)
  have hT_cd2 : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ t₀ + r ^ 2 * z.2) :=
    contDiff_const.add (contDiff_snd.const_smul (r ^ 2))
  have hT_cd : ContDiff ℝ 2 T := hT_cd1.prodMk hT_cd2
  have hũ_cont : ContinuousOn (uncurry ũ) (closedBall 0 R_pm ×ˢ Icc 0 3) := by
    have heq : uncurry ũ = fun z ↦ s⁻¹ * uncurry u (T z) := rfl
    rw [heq]; exact continuousOn_const.mul (hu_cont.comp hT_cd.continuous.continuousOn hT_cb)
  have hũ_cd : ContDiffOn ℝ 2 (uncurry ũ) (ball 0 R_pm ×ˢ Ioo 0 3) := by
    have heq : uncurry ũ = fun z ↦ s⁻¹ * uncurry u (T z) := rfl
    rw [heq]; exact contDiffOn_const.mul (hu_cd.comp hT_cd.contDiffOn hT_open)
  let X_star : EuclideanSpace ℝ (Fin n) := r⁻¹ • (x_star - c)
  have hX_star_r1 : X_star ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₁ := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_le_iff₀ hr, mul_comm r r₁]
    simpa [mem_closedBall, dist_eq_norm] using hx_star
  have hũ_star : ũ X_star 2 ≤ 1 := by
    dsimp only [ũ, X_star]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel, mul_comm (r ^ 2) 2]
    exact (inv_mul_le_one₀ hs).mpr hu_star
  have hunit_ineq := unit_point_to_measure (ũ := ũ) (ã := ã) hn hlam hR_gt hK_pos hω_pos hω_eq
    hε_pos hε_le_K hε_le_1 hε_vol hμ_pos hμ_vol
    hφ_cont hφ_cd hφ_bot hφ_lat hφ_at2 hφ_le hφ_pde
    (fun X hX S hS ↦
      ha (c + r • X) (hT_open (x := (X, S)) ⟨hX, hS⟩).1
        (t₀ + r ^ 2 * S) (hT_open (x := (X, S)) ⟨hX, hS⟩).2)
    hũ_cont hũ_cd
    (fun X hX S hS ↦ mul_nonneg (inv_nonneg.mpr hs.le)
      (hu_nn (c + r • X) (hT_cb (x := (X, S)) ⟨hX, hS⟩).1
        (t₀ + r ^ 2 * S) (hT_cb (x := (X, S)) ⟨hX, hS⟩).2))
    (fun X hX S hS ↦
      (neg_le_neg ((div_le_iff₀ hs).mpr hf_small)).trans
        (rescaled_supersolution hr hs hu_cd hu_super hX hS))
    hX_star_r1 hũ_star
  let E_unit : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    {z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo 0 1 | ũ z.1 z.2 < M_φ}
  have hT_Q : T '' (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (0 : ℝ) 1) =
      ball c (r / 2) ×ˢ Ioo t₀ (t₀ + r ^ 2) := parabolicScale_image_unit_cyl hr
  have hT_E : T '' E_unit =
      {z ∈ ball c (r / 2) ×ˢ Ioo t₀ (t₀ + r ^ 2) | u z.1 z.2 < M_φ * s} := by
    ext z
    constructor
    · rintro ⟨w, ⟨hwQ, hwlt⟩, rfl⟩
      have hwT : T w ∈ ball c (r / 2) ×ˢ Ioo t₀ (t₀ + r ^ 2) := by
        rw [← hT_Q]; exact mem_image_of_mem T hwQ
      exact ⟨hwT, by simpa [mul_comm s M_φ] using (inv_mul_lt_iff₀ hs).mp hwlt⟩
    · rintro ⟨hzQ, hzlt⟩
      rw [← hT_Q] at hzQ
      obtain ⟨w, hwQ, rfl⟩ := hzQ
      exact ⟨w, ⟨hwQ, (inv_mul_lt_iff₀ hs).mpr (by simpa [mul_comm s M_φ] using hzlt)⟩, rfl⟩
  rw [← hT_E, ← hT_Q, volume_image_parabolicScale hr, volume_image_parabolicScale hr,
    ← mul_assoc, mul_comm (ENNReal.ofReal μ_pm), mul_assoc]
  exact mul_le_mul_of_nonneg_left hunit_ineq zero_le

/-- **Krylov–Safonov–Tso point-to-measure lemma (scaled form)**: for every `r₁ > 0` and
ellipticity class `(lam, Lam)`, there exist `R_pm > max r₁ 1`, `M_pm > 1`, `μ_pm ∈ (0, 1)`, and
`ε_pm > 0` such that if `u ≥ 0` is a `C²` supersolution (`L_a u ≥ -f₀`) on
`closedBall c (R_pm * r) ×ˢ Icc t₀ (t₀ + 3 * r²)` with `f₀ * r² ≤ ε_pm * s` and
`u x* (t₀ + 2 * r²) ≤ s` for some `x* ∈ closedBall c (r₁ * r)`, then
`μ_pm * volume (ball c (r / 2) ×ˢ Ioo t₀ (t₀ + r²)) ≤`
`volume ({z ∈ ball c (r / 2) ×ˢ Ioo t₀ (t₀ + r²) | u z.1 z.2 < M_pm * s})`. -/
theorem point_to_measure_scaled (hn : 0 < n) {lam Lam r₁ : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hr₁ : 0 < r₁) :
    ∃ R_pm M_pm μ_pm ε_pm : ℝ,
      max r₁ 1 < R_pm ∧ 1 < M_pm ∧ 0 < μ_pm ∧ μ_pm < 1 ∧ 0 < ε_pm ∧
      ∀ {c : EuclideanSpace ℝ (Fin n)} {r t₀ s f₀ : ℝ}
        {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
        {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        0 < r → 0 < s → 0 ≤ f₀ → f₀ * r ^ 2 ≤ ε_pm * s →
        (∀ x ∈ ball c (R_pm * r), ∀ t ∈ Ioo t₀ (t₀ + 3 * r ^ 2),
          IsUniformlyParabolicMatrix lam Lam (a x t)) →
        ContinuousOn (uncurry u) (closedBall c (R_pm * r) ×ˢ Icc t₀ (t₀ + 3 * r ^ 2)) →
        ContDiffOn ℝ 2 (uncurry u) (ball c (R_pm * r) ×ˢ Ioo t₀ (t₀ + 3 * r ^ 2)) →
        (∀ x ∈ closedBall c (R_pm * r), ∀ t ∈ Icc t₀ (t₀ + 3 * r ^ 2), 0 ≤ u x t) →
        (∀ x ∈ ball c (R_pm * r), ∀ t ∈ Ioo t₀ (t₀ + 3 * r ^ 2),
          -f₀ ≤ deriv (u x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j) →
        (∃ x_star ∈ closedBall c (r₁ * r), u x_star (t₀ + 2 * r ^ 2) ≤ s) →
        ENNReal.ofReal μ_pm * volume (ball c (r / 2) ×ˢ Ioo t₀ (t₀ + r ^ 2)) ≤
          volume ({z ∈ ball c (r / 2) ×ˢ Ioo t₀ (t₀ + r ^ 2) | u z.1 z.2 < M_pm * s}) := by
  obtain ⟨R_pm, M_φ, K_φ, hR_gt, hM_gt, hK_pos, φ, hφ_cont, hφ_cd, hφ_bot, hφ_lat, hφ_at2,
    hφ_le, hφ_pde⟩ := exists_point_to_measure_barrier hn hlam hLam hr₁
  have hR_pos : 0 < R_pm := lt_of_lt_of_le (by positivity) (le_trans (le_max_right r₁ 1) hR_gt.le)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨ω_n, hω_pos, hω_eq⟩ :
      ∃ ω_n : ℝ, 0 < ω_n ∧ volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal ω_n :=
    ⟨(volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal,
      ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne,
      (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm⟩
  obtain ⟨ε_pm, hε_pos, hε_le_K, hε_le_1, hε_vol⟩ :
      ∃ ε_pm : ℝ, 0 < ε_pm ∧ ε_pm ≤ K_φ ∧ ε_pm ≤ 1 ∧
        ε_pm * (3 * R_pm ^ n * ω_n) ≤
          (1 / (2 * (4 * R_pm) ^ n)) * ω_n * ((n : ℝ) ^ n * lam ^ n) / 2 := by
    let c_lhs : ℝ := (1 / (2 * (4 * R_pm) ^ n)) * ω_n
    let vol_big : ℝ := 3 * R_pm ^ n * ω_n
    let denom : ℝ := (n : ℝ) ^ n * lam ^ n
    have hvol_big_pos : 0 < vol_big := by positivity
    refine ⟨min K_φ (min 1 (c_lhs * denom / (2 * vol_big))),
      lt_min hK_pos (lt_min one_pos (by positivity)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have hle : min K_φ (min 1 (c_lhs * denom / (2 * vol_big))) ≤
        c_lhs * denom / (2 * vol_big) := (min_le_right _ _).trans (min_le_right _ _)
    calc min K_φ (min 1 (c_lhs * denom / (2 * vol_big))) * vol_big
        ≤ (c_lhs * denom / (2 * vol_big)) * vol_big := by gcongr
      _ = c_lhs * denom / 2 := by field_simp [hvol_big_pos.ne']
  obtain ⟨μ_pm, hμ_pos, hμ_lt1, hμ_vol⟩ :
      ∃ μ_pm : ℝ, 0 < μ_pm ∧ μ_pm < 1 ∧
        μ_pm * ((1 / 2 : ℝ) ^ n * ω_n) * ((2 * K_φ) ^ (n + 1) / ((n : ℝ) ^ n * lam ^ n)) ≤
          (1 / (2 * (4 * R_pm) ^ n)) * ω_n / 2 := by
    let c_lhs : ℝ := (1 / (2 * (4 * R_pm) ^ n)) * ω_n
    let vol_Q : ℝ := (1 / 2 : ℝ) ^ n * ω_n
    let c_rhs : ℝ := (2 * K_φ) ^ (n + 1) / ((n : ℝ) ^ n * lam ^ n)
    have hvol_Q_pos : 0 < vol_Q := by positivity
    have hc_rhs_pos : 0 < c_rhs := by positivity
    refine ⟨min (1 / 2) (c_lhs / (2 * c_rhs * vol_Q)),
      lt_min (by norm_num) (by positivity),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
    have hle : min (1 / 2) (c_lhs / (2 * c_rhs * vol_Q)) ≤ c_lhs / (2 * c_rhs * vol_Q) :=
      min_le_right _ _
    calc min (1 / 2) (c_lhs / (2 * c_rhs * vol_Q)) * vol_Q * c_rhs
        ≤ (c_lhs / (2 * c_rhs * vol_Q)) * vol_Q * c_rhs := by gcongr
      _ = c_lhs / 2 := by field_simp [hc_rhs_pos.ne', hvol_Q_pos.ne']
  exact ⟨R_pm, M_φ, μ_pm, ε_pm, hR_gt, by linarith, hμ_pos, hμ_lt1, hε_pos,
    fun hr hs _ hf_small ha hu_cont hu_cd hu_nn hu_super ⟨_, hx_star, hu_star⟩ ↦
      point_to_measure_scaled_apply hn hlam hR_gt hK_pos hω_pos hω_eq hε_pos hε_le_K hε_le_1
        hε_vol hμ_pos hμ_vol hφ_cont hφ_cd hφ_bot hφ_lat hφ_at2 hφ_le hφ_pde
        hr hs hf_small ha hu_cont hu_cd hu_nn hu_super hx_star hu_star⟩

end ScaledPointToMeasure

end TauCeti.PDE

end
