module

public import PaperLib.Analysis.Fourier.SpectralBarron.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spectral Barron Spaces $\mathcal{B}^s([0, 1]^d)$: Regularity, $H^1$ Embedding, and Laplacian

This module establishes the higher-order regularity of functions in `SpectralBarron d s`:

* For $s \ge 1$: global $C^1$ differentiability (`contDiff_one_eval`), term-by-term Fréchet
  derivative (`hasFDerivAt_eval`) and gradient (`gradient_eval`), and the continuous linear
  embedding `toW1p : SpectralBarron d s →L[ℝ] TauCeti.W1p volume (unitOpenCubeOpens d) 2` into
  the canonical Sobolev space $H^1((0, 1)^d)$.
* For $s \ge 2$: global $C^2$ differentiability (`contDiff_two_eval`), exact term-by-term
  Euclidean Laplacian (`laplacian_eval`) and coordinate second partial derivatives
  (`sum_iteratedDeriv_two_eval`), and the bounded negative Laplacian operator
  `negLaplacian : SpectralBarron d (s + 2) →L[ℝ] SpectralBarron d s`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Gradient Laplacian Real

namespace SpectralBarron

section RegularityAndLaplacian

variable {d : ℕ}

/-- For $s \ge 1$, the first-order weighted series `k ↦ |u.coeff k| * (π * ∑ i, k i)` is summable.
-/
lemma summable_abs_coeff_mul_freq {s : ℝ} (hs : 1 ≤ s) (u : SpectralBarron d s) :
    Summable fun k : Fin d → ℕ ↦ |u.coeff k| * (π * ∑ i : Fin d, (k i : ℝ)) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pi_mul_sum_le_barronWeight hs k) (abs_nonneg _))
    (summable_barronWeight_mul_abs_coeff u)

/-- For $s \ge 2$, the second-order weighted series `k ↦ |u.coeff k| * (π * ∑ i, k i)^2` is
summable. -/
lemma summable_abs_coeff_mul_freq_sq {s : ℝ} (hs : 2 ≤ s) (u : SpectralBarron d s) :
    Summable fun k : Fin d → ℕ ↦ |u.coeff k| * (π * ∑ i : Fin d, (k i : ℝ)) ^ 2 :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pi_sq_mul_sum_sq_le_barronWeight hs k) (abs_nonneg _))
    (summable_barronWeight_mul_abs_coeff u)

/-- For $s \ge 1$, `u.eval` is globally $C^1$ on $\mathbb{R}^d$. -/
theorem contDiff_one_eval {s : ℝ} (hs : 1 ≤ s) (u : SpectralBarron d s) :
    ContDiff ℝ 1 u.eval := by
  refine contDiff_tsum (f := fun k x ↦ u.coeff k * cosineMode k x)
    (v := fun m k ↦ match m with
      | 0 => |u.coeff k|
      | _ => |u.coeff k| * (π * ∑ i : Fin d, (k i : ℝ)))
    (fun k ↦ contDiff_const.mul ((contDiff_cosineMode k).of_le (by simp)))
    (fun m hm ↦ ?_)
    (fun m k x hm ↦ ?_)
  · cases m with
    | zero => exact summable_abs_coeff u
    | succ m => exact summable_abs_coeff_mul_freq hs u
  · have hm1 : m ≤ 1 := by exact_mod_cast hm
    interval_cases m
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cosineMode_le_one k x)
    · rw [norm_iteratedFDeriv_one]
      have hfd : fderiv ℝ (fun y ↦ u.coeff k * cosineMode k y) x =
          u.coeff k • fderiv ℝ (cosineMode k) x :=
        (((contDiff_cosineMode k).differentiable (by simp) x).hasFDerivAt.const_mul
          (u.coeff k)).fderiv
      rw [hfd, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_fderiv_cosineMode_le k x) (abs_nonneg _)

/-- For $s \ge 1$, `u.eval` has term-by-term Fréchet derivative at every $x \in \mathbb{R}^d$. -/
theorem hasFDerivAt_eval {s : ℝ} (hs : 1 ≤ s) (u : SpectralBarron d s)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt u.eval (∑' k : Fin d → ℕ, u.coeff k • fderiv ℝ (cosineMode k) x) x := by
  refine hasFDerivAt_tsum (u := fun k ↦ |u.coeff k| * (π * ∑ i : Fin d, (k i : ℝ)))
    (summable_abs_coeff_mul_freq hs u)
    (fun k y ↦ by
      simpa only [smul_eq_mul] using
        ((contDiff_cosineMode k).differentiable (by simp) y).hasFDerivAt.const_smul (u.coeff k))
    (fun k y ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_fderiv_cosineMode_le k y) (abs_nonneg _))
    (summable_eval_term u 0) x

/-- For $s \ge 1$, the gradient of `u.eval` is given term-by-term by
`∇ u.eval x = ∑' k, u.coeff k • ∇ (cosineMode k) x`. -/
theorem gradient_eval {s : ℝ} (hs : 1 ≤ s) (u : SpectralBarron d s)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ u.eval x = ∑' k : Fin d → ℕ, u.coeff k • ∇ (cosineMode k) x := by
  rw [gradient, (hasFDerivAt_eval hs u x).fderiv]
  let e := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv
  change e (∑' k : Fin d → ℕ, u.coeff k • fderiv ℝ (cosineMode k) x) = _
  rw [e.map_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [map_smul]; rfl

/-- For $s \ge 1$, the pointwise gradient norm satisfies `‖∇ u.eval x‖ ≤ ‖u‖`. -/
lemma norm_gradient_eval_le_norm {s : ℝ} (hs : 1 ≤ s) (u : SpectralBarron d s)
    (x : EuclideanSpace ℝ (Fin d)) : ‖∇ u.eval x‖ ≤ ‖u‖ := by
  rw [gradient_eval hs u x]
  have hsum : Summable fun k : Fin d → ℕ ↦ ‖u.coeff k • ∇ (cosineMode k) x‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_gradient_cosineMode_le k x) (abs_nonneg _))
      (summable_abs_coeff_mul_freq hs u)
  calc ‖∑' k : Fin d → ℕ, u.coeff k • ∇ (cosineMode k) x‖
      ≤ ∑' k : Fin d → ℕ, ‖u.coeff k • ∇ (cosineMode k) x‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k : Fin d → ℕ, barronWeight s k * |u.coeff k| :=
        hsum.tsum_le_tsum (fun k ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_comm (barronWeight s k)]
          exact mul_le_mul_of_nonneg_left
            ((norm_gradient_cosineMode_le k x).trans (pi_mul_sum_le_barronWeight hs k))
            (abs_nonneg _))
          (summable_barronWeight_mul_abs_coeff u)
    _ = ‖u‖ := (norm_eq_tsum u).symm

/-- For $s \ge 1$, `∇ u.eval` belongs to $L^2((0, 1)^d; \mathbb{R}^d)$. -/
lemma memLp_gradient_eval {s : ℝ} (hs : 1 ≤ s) (u : SpectralBarron d s) :
    MemLp (∇ u.eval) 2 (volume.restrict (unitOpenCube d)) := by
  have hcont : Continuous (∇ u.eval) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      ((contDiff_one_eval hs u).continuous_fderiv (by norm_num))
  exact MemLp.of_bound hcont.aestronglyMeasurable ‖u‖
    (Eventually.of_forall fun x ↦ norm_gradient_eval_le_norm hs u x)

/-- Weak derivative certificate for `u.eval` and `∇ u.eval` on `unitOpenCubeOpens d`. -/
private lemma hasWeakFDerivOn_eval {s : ℝ} (hs : 1 ≤ s) (u : SpectralBarron d s) :
    TauCeti.HasWeakFDerivOn volume (unitOpenCubeOpens d)
      (toL2 d s u)
      (fun x ↦ innerSL ℝ ((memLp_gradient_eval hs u).toLp (∇ u.eval) x)) := by
  have h1 := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
    (Ω := unitOpenCubeOpens d) (contDiff_one_eval hs u).contDiffOn
  refine (h1.congr_ae (coeFn_toL2 u).symm).congr_ae_deriv ?_
  filter_upwards [(memLp_gradient_eval hs u).coeFn_toLp] with x hx
  change innerSL ℝ (∇ u.eval x) = innerSL ℝ ((memLp_gradient_eval hs u).toLp (∇ u.eval) x)
  rw [hx]

/-- Auxiliary `W1p` element associated to `u : SpectralBarron d s` ($s \ge 1$). -/
private def toW1pFun {s : ℝ} (hs : 1 ≤ s) (u : SpectralBarron d s) :
    TauCeti.W1p volume (unitOpenCubeOpens d) 2 :=
  TauCeti.W1p.mk (Omega := unitOpenCubeOpens d) (toL2 d s u)
    ((memLp_gradient_eval hs u).toLp (∇ u.eval)) (hasWeakFDerivOn_eval hs u)

private lemma value_toW1pFun {s : ℝ} (hs : 1 ≤ s) (u : SpectralBarron d s) :
    TauCeti.W1p.value (toW1pFun hs u) = toL2 d s u :=
  TauCeti.W1p.value_mk (Omega := unitOpenCubeOpens d) (toL2 d s u)
    ((memLp_gradient_eval hs u).toLp (∇ u.eval)) (hasWeakFDerivOn_eval hs u)

private lemma gradient_toW1pFun {s : ℝ} (hs : 1 ≤ s) (u : SpectralBarron d s) :
    TauCeti.W1p.gradient (toW1pFun hs u) = (memLp_gradient_eval hs u).toLp (∇ u.eval) :=
  TauCeti.W1p.gradient_mk (Omega := unitOpenCubeOpens d) (toL2 d s u)
    ((memLp_gradient_eval hs u).toLp (∇ u.eval)) (hasWeakFDerivOn_eval hs u)

/-- For $s \ge 1$, the continuous linear embedding
`SpectralBarron d s →L[ℝ] TauCeti.W1p volume (unitOpenCubeOpens d) 2` into the canonical
Sobolev space $H^1((0, 1)^d)$. -/
def toW1p (d : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    SpectralBarron d s →L[ℝ] TauCeti.W1p volume (unitOpenCubeOpens d) 2 :=
  LinearMap.mkContinuous
    { toFun := toW1pFun hs
      map_add' := fun u v ↦ by
        apply TauCeti.W1p.ext_value
        change TauCeti.W1p.value (toW1pFun hs (u + v)) =
          TauCeti.W1p.value (toW1pFun hs u + toW1pFun hs v)
        rw [map_add, value_toW1pFun, value_toW1pFun, value_toW1pFun, map_add]
        rfl
      map_smul' := fun c u ↦ by
        apply TauCeti.W1p.ext_value
        simp only [RingHom.id_apply]
        rw [map_smul, value_toW1pFun, value_toW1pFun, map_smul]
        rfl }
    (Real.sqrt 2) fun u ↦ by
      have hv : ‖toL2 d s u‖ ≤ ‖u‖ := norm_toL2_le u
      have hg : ‖(memLp_gradient_eval hs u).toLp (∇ u.eval)‖ ≤ ‖u‖ := by
        have h := Lp.norm_le_of_ae_bound (f := (memLp_gradient_eval hs u).toLp (∇ u.eval))
          (norm_nonneg u)
          ((memLp_gradient_eval hs u).coeFn_toLp.mono fun x hx ↦ by
            rw [hx]; exact norm_gradient_eval_le_norm hs u x)
        simpa [measureUnivNNReal] using h
      have hsq : ‖toW1pFun hs u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
        rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
          value_toW1pFun, gradient_toW1pFun, mul_pow, Real.sq_sqrt zero_le_two, two_mul]
        have hv2 : ‖toL2 d s u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (toL2 d s u), norm_nonneg u]) hv
        have hg2 : ‖(memLp_gradient_eval hs u).toLp (∇ u.eval)‖ ^ 2 ≤ ‖u‖ ^ 2 :=
          sq_le_sq'
            (by linarith [norm_nonneg ((memLp_gradient_eval hs u).toLp (∇ u.eval)), norm_nonneg u])
            hg
        exact add_le_add hv2 hg2
      change ‖toW1pFun hs u‖ ≤ Real.sqrt 2 * ‖u‖
      nlinarith [norm_nonneg (toW1pFun hs u), mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg u)]

/-- The value component of `toW1p d hs u` is `toL2 d s u`. -/
lemma value_toW1p {s : ℝ} (hs : 1 ≤ s) (u : SpectralBarron d s) :
    TauCeti.W1p.value (toW1p d hs u) = toL2 d s u :=
  value_toW1pFun hs u

/-- The weak gradient of `toW1p d hs u` equals `∇ u.eval` almost everywhere on $(0, 1)^d$. -/
lemma gradient_toW1p_ae {s : ℝ} (hs : 1 ≤ s) (u : SpectralBarron d s) :
    ⇑(TauCeti.W1p.gradient (toW1p d hs u)) =ᵐ[volume.restrict (unitOpenCube d)] ∇ u.eval := by
  have hmk : TauCeti.W1p.gradient (toW1p d hs u) = (memLp_gradient_eval hs u).toLp (∇ u.eval) :=
    gradient_toW1pFun hs u
  rw [hmk]
  exact (memLp_gradient_eval hs u).coeFn_toLp

/-- Sobolev norm bound `‖toW1p d hs u‖ ≤ √2 * ‖u‖`. -/
lemma norm_toW1p_le {s : ℝ} (hs : 1 ≤ s) (u : SpectralBarron d s) :
    ‖toW1p d hs u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have hsq : ‖toW1p d hs u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, value_toW1p, mul_pow,
      Real.sq_sqrt zero_le_two, two_mul]
    have hv : ‖toL2 d s u‖ ≤ ‖u‖ := norm_toL2_le u
    have hmk : TauCeti.W1p.gradient (toW1p d hs u) = (memLp_gradient_eval hs u).toLp (∇ u.eval) :=
      gradient_toW1pFun hs u
    have hg : ‖TauCeti.W1p.gradient (toW1p d hs u)‖ ≤ ‖u‖ := by
      have h := Lp.norm_le_of_ae_bound (f := (memLp_gradient_eval hs u).toLp (∇ u.eval))
        (norm_nonneg u)
        ((memLp_gradient_eval hs u).coeFn_toLp.mono fun x hx ↦ by
          rw [hx]; exact norm_gradient_eval_le_norm hs u x)
      have h1 : ‖(memLp_gradient_eval hs u).toLp (∇ u.eval)‖ ≤ ‖u‖ := by
        simpa [measureUnivNNReal] using h
      exact hmk.symm ▸ h1
    have hv2 : ‖toL2 d s u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (toL2 d s u), norm_nonneg u]) hv
    have hg2 : ‖TauCeti.W1p.gradient (toW1p d hs u)‖ ^ 2 ≤ ‖u‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (TauCeti.W1p.gradient (toW1p d hs u)), norm_nonneg u]) hg
    exact add_le_add hv2 hg2
  nlinarith [norm_nonneg (toW1p d hs u), mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg u)]

/-- For $s \ge 2$, `u.eval` is globally $C^2$ on $\mathbb{R}^d$. -/
theorem contDiff_two_eval {s : ℝ} (hs : 2 ≤ s) (u : SpectralBarron d s) :
    ContDiff ℝ 2 u.eval := by
  have hs1 : 1 ≤ s := by linarith
  refine contDiff_tsum (f := fun k x ↦ u.coeff k * cosineMode k x)
    (v := fun m k ↦ match m with
      | 0 => |u.coeff k|
      | 1 => |u.coeff k| * (π * ∑ i : Fin d, (k i : ℝ))
      | _ => |u.coeff k| * (π * ∑ i : Fin d, (k i : ℝ)) ^ 2)
    (fun k ↦ contDiff_const.mul ((contDiff_cosineMode k).of_le (by simp)))
    (fun m hm ↦ ?_)
    (fun m k x hm ↦ ?_)
  · rcases m with _ | _ | m
    · exact summable_abs_coeff u
    · exact summable_abs_coeff_mul_freq hs1 u
    · exact summable_abs_coeff_mul_freq_sq hs u
  · have hm2 : m ≤ 2 := by exact_mod_cast hm
    interval_cases m
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cosineMode_le_one k x)
    · rw [norm_iteratedFDeriv_one]
      have hfd : fderiv ℝ (fun y ↦ u.coeff k * cosineMode k y) x =
          u.coeff k • fderiv ℝ (cosineMode k) x :=
        (((contDiff_cosineMode k).differentiable (by simp) x).hasFDerivAt.const_mul
          (u.coeff k)).fderiv
      rw [hfd, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_fderiv_cosineMode_le k x) (abs_nonneg _)
    · rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv (n := 1),
        norm_iteratedFDeriv_one]
      have hfd1 : fderiv ℝ (fun y ↦ u.coeff k * cosineMode k y) =
          fun y ↦ u.coeff k • fderiv ℝ (cosineMode k) y := funext fun y ↦
        (((contDiff_cosineMode k).differentiable (by simp) y).hasFDerivAt.const_mul
          (u.coeff k)).fderiv
      rw [hfd1]
      have hd2 : DifferentiableAt ℝ (fderiv ℝ (cosineMode k)) x :=
        (((contDiff_cosineMode k).of_le (by simp) : ContDiff ℝ 2 _).fderiv_right (m := 1)
          (by norm_num)).differentiable one_ne_zero x
      have hfd2 : fderiv ℝ (fun y ↦ u.coeff k • fderiv ℝ (cosineMode k) y) x =
          u.coeff k • fderiv ℝ (fderiv ℝ (cosineMode k)) x :=
        (hd2.hasFDerivAt.const_smul (u.coeff k)).fderiv
      rw [hfd2, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_fderiv_fderiv_cosineMode_le k x) (abs_nonneg _)

/-- For $s \ge 2$, the Euclidean Laplacian of `u.eval` is computed term-by-term:
$\Delta u(x) = -\sum_k (\pi^2 \sum_i k_i^2) c_k(u) \Phi_k(x)$. -/
theorem laplacian_eval {s : ℝ} (hs : 2 ≤ s) (u : SpectralBarron d s)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ u.eval x =
      ∑' k : Fin d → ℕ, -(π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) * (u.coeff k * cosineMode k x) := by
  have hs1 : 1 ≤ s := by linarith
  have hf1 : fderiv ℝ u.eval = fun y ↦ ∑' k : Fin d → ℕ, u.coeff k • fderiv ℝ (cosineMode k) y :=
    funext fun y ↦ (hasFDerivAt_eval hs1 u y).fderiv
  have hsum_zero : Summable fun k : Fin d → ℕ ↦ u.coeff k • fderiv ℝ (cosineMode k) 0 :=
    Summable.of_norm_bounded (summable_abs_coeff_mul_freq hs1 u) fun k ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_fderiv_cosineMode_le k 0) (abs_nonneg _)
  have hfd2 : fderiv ℝ (fderiv ℝ u.eval) x =
      ∑' k : Fin d → ℕ, u.coeff k • fderiv ℝ (fderiv ℝ (cosineMode k)) x := by
    rw [hf1]
    have hd_all : ∀ (k : Fin d → ℕ) (y : EuclideanSpace ℝ (Fin d)),
        HasFDerivAt (fun z ↦ u.coeff k • fderiv ℝ (cosineMode k) z)
          (u.coeff k • fderiv ℝ (fderiv ℝ (cosineMode k)) y) y := fun k y ↦ by
      have hd : DifferentiableAt ℝ (fderiv ℝ (cosineMode k)) y :=
        (((contDiff_cosineMode k).of_le (by simp) : ContDiff ℝ 2 _).fderiv_right (m := 1)
          (by norm_num)).differentiable one_ne_zero y
      exact hd.hasFDerivAt.const_smul (u.coeff k)
    have hbd : ∀ (k : Fin d → ℕ) (y : EuclideanSpace ℝ (Fin d)),
        ‖u.coeff k • fderiv ℝ (fderiv ℝ (cosineMode k)) y‖ ≤
          |u.coeff k| * (π * ∑ i : Fin d, (k i : ℝ)) ^ 2 := fun k y ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_fderiv_fderiv_cosineMode_le k y) (abs_nonneg _)
    exact (hasFDerivAt_tsum (summable_abs_coeff_mul_freq_sq hs u) hd_all hbd hsum_zero x).fderiv
  have hsum2 : Summable fun k : Fin d → ℕ ↦ u.coeff k • fderiv ℝ (fderiv ℝ (cosineMode k)) x :=
    Summable.of_norm_bounded (summable_abs_coeff_mul_freq_sq hs u) fun k ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_fderiv_fderiv_cosineMode_le k x) (abs_nonneg _)
  rw [TauCeti.laplacian_eq_traceL, hfd2, TauCeti.traceL.map_tsum hsum2]
  refine tsum_congr fun k ↦ ?_
  rw [map_smul, ← TauCeti.laplacian_eq_traceL, laplacian_cosineMode, smul_eq_mul]
  ring

/-- For $s \ge 2$, the coordinate second partial derivatives of `u.eval` satisfy
`∑ i, iteratedDeriv 2 (fun t ↦ u.eval (update x i t)) (x i) = Δ u.eval x`. -/
theorem sum_iteratedDeriv_two_eval {s : ℝ} (hs : 2 ≤ s) (u : SpectralBarron d s)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d,
        iteratedDeriv 2 (fun t : ℝ ↦ u.eval (WithLp.toLp 2 (Function.update x.ofLp i t))) (x i) =
      ∑' k : Fin d → ℕ, -(π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) * (u.coeff k * cosineMode k x) := by
  have hs1 : 1 ≤ s := by linarith
  have hcoord : ∀ i : Fin d,
      iteratedDeriv 2 (fun t : ℝ ↦ u.eval (WithLp.toLp 2 (Function.update x.ofLp i t))) (x i) =
        ∑' k : Fin d → ℕ, -(π ^ 2 * (k i : ℝ) ^ 2) * (u.coeff k * cosineMode k x) := fun i ↦ by
    have h1 : ∀ t : ℝ,
        deriv (fun r : ℝ ↦ u.eval (WithLp.toLp 2 (Function.update x.ofLp i r))) t =
          ∑' k : Fin d → ℕ, u.coeff k *
            (-(π * (k i : ℝ)) *
              (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
                Real.sin (π * (k i : ℝ) * t)) := fun t ↦ by
      have hbd1 : ∀ (k : Fin d → ℕ) (y : ℝ),
          ‖u.coeff k * (-(π * (k i : ℝ)) *
            (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
              Real.sin (π * (k i : ℝ) * y))‖ ≤
            |u.coeff k| * (π * ∑ j : Fin d, (k j : ℝ)) := fun k y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
          abs_of_nonneg (by positivity : 0 ≤ π * (k i : ℝ)), Finset.abs_prod]
        have hp : ∏ j ∈ Finset.univ.erase i, |Real.cos (π * (k j : ℝ) * x j)| ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ Real.abs_cos_le_one _)
        have hki : (k i : ℝ) ≤ ∑ j : Fin d, (k j : ℝ) :=
          Finset.single_le_sum (f := fun j : Fin d ↦ (k j : ℝ))
            (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
        calc |u.coeff k| * (π * (k i : ℝ) *
              (∏ j ∈ Finset.univ.erase i, |Real.cos (π * (k j : ℝ) * x j)|) *
                |Real.sin (π * (k i : ℝ) * y)|)
            ≤ |u.coeff k| * (π * (k i : ℝ) * 1 * 1) := by
              gcongr; exact Real.abs_sin_le_one _
          _ = |u.coeff k| * (π * (k i : ℝ)) := by ring
          _ ≤ |u.coeff k| * (π * ∑ j : Fin d, (k j : ℝ)) := by gcongr
      exact (hasDerivAt_tsum (summable_abs_coeff_mul_freq hs1 u)
        (fun k y ↦ (hasDerivAt_cosineMode_update k x i y).const_mul (u.coeff k))
        hbd1 (summable_eval_term u (WithLp.toLp 2 (Function.update x.ofLp i 0))) t).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext h1]
    have hd2 : ∀ (k : Fin d → ℕ) (y : ℝ),
        HasDerivAt (fun r : ℝ ↦ u.coeff k * (-(π * (k i : ℝ)) *
            (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
              Real.sin (π * (k i : ℝ) * r)))
          (-(π ^ 2 * (k i : ℝ) ^ 2) *
            (u.coeff k * (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
              Real.cos (π * (k i : ℝ) * y))) y := fun k y ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ π * (k i : ℝ) * r) (π * (k i : ℝ)) y := by
        simpa [mul_one] using (hasDerivAt_id y).const_mul (π * (k i : ℝ))
      have hc := ((Real.hasDerivAt_sin (π * (k i : ℝ) * y)).comp y hlin).const_mul
        (u.coeff k * (-(π * (k i : ℝ)) *
          ∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)))
      convert hc using 1
      · ext r; dsimp only [Function.comp_apply]; ring
      · ring
    have hbd2 : ∀ (k : Fin d → ℕ) (y : ℝ),
        ‖-(π ^ 2 * (k i : ℝ) ^ 2) *
          (u.coeff k * (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
            Real.cos (π * (k i : ℝ) * y))‖ ≤
          |u.coeff k| * (π * ∑ j : Fin d, (k j : ℝ)) ^ 2 := fun k y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ π ^ 2 * (k i : ℝ) ^ 2), abs_mul, abs_mul,
        Finset.abs_prod]
      have hp : ∏ j ∈ Finset.univ.erase i, |Real.cos (π * (k j : ℝ) * x j)| ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ Real.abs_cos_le_one _)
      have hki : (k i : ℝ) ≤ ∑ j : Fin d, (k j : ℝ) :=
        Finset.single_le_sum (f := fun j : Fin d ↦ (k j : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
      calc π ^ 2 * (k i : ℝ) ^ 2 *
            (|u.coeff k| * (∏ j ∈ Finset.univ.erase i, |Real.cos (π * (k j : ℝ) * x j)|) *
              |Real.cos (π * (k i : ℝ) * y)|)
          ≤ π ^ 2 * (k i : ℝ) ^ 2 * (|u.coeff k| * 1 * 1) := by
            gcongr; exact Real.abs_cos_le_one _
        _ = |u.coeff k| * (π * (k i : ℝ)) ^ 2 := by ring
        _ ≤ |u.coeff k| * (π * ∑ j : Fin d, (k j : ℝ)) ^ 2 := by gcongr
    have hsum0 : Summable fun k : Fin d → ℕ ↦ u.coeff k *
        (-(π * (k i : ℝ)) *
          (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
            Real.sin (π * (k i : ℝ) * 0)) := by
      simp only [mul_zero, Real.sin_zero]
      exact summable_zero
    rw [(hasDerivAt_tsum (summable_abs_coeff_mul_freq_sq hs u) hd2 hbd2 hsum0 (x i)).deriv]
    refine tsum_congr fun k ↦ ?_
    rw [cosineMode_split k x i]; ring
  simp_rw [hcoord]
  rw [← Summable.tsum_finsetSum (s := Finset.univ) (f := fun i k ↦
      -(π ^ 2 * (k i : ℝ) ^ 2) * (u.coeff k * cosineMode k x))]
  · refine tsum_congr fun k ↦ ?_
    rw [← Finset.sum_mul, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  · intro i _
    refine Summable.of_norm_bounded (summable_abs_coeff_mul_freq_sq hs u) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_mul]
    have hki : (k i : ℝ) ≤ ∑ j : Fin d, (k j : ℝ) :=
      Finset.single_le_sum (f := fun j : Fin d ↦ (k j : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
    calc π ^ 2 * (k i : ℝ) ^ 2 * (|u.coeff k| * |cosineMode k x|)
        ≤ π ^ 2 * (k i : ℝ) ^ 2 * (|u.coeff k| * 1) := by gcongr; exact abs_cosineMode_le_one k x
      _ = |u.coeff k| * (π * (k i : ℝ)) ^ 2 := by ring
      _ ≤ |u.coeff k| * (π * ∑ j : Fin d, (k j : ℝ)) ^ 2 := by gcongr

/-- Weight bound `barronWeight s k * (π^2 * ∑ i, k_i^2) ≤ 2 * barronWeight (s + 2) k` for
`0 ≤ s`. -/
lemma barronWeight_mul_eigenvalue_le {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℕ) :
    barronWeight s k * (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) ≤ 2 * barronWeight (s + 2) k := by
  have hsq : ∑ i : Fin d, (k i : ℝ) ^ 2 ≤ (∑ i : Fin d, (k i : ℝ)) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Nat.cast_nonneg _
  set S : ℝ := ∑ i : Fin d, (k i : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  by_cases hS0 : S = 0
  · have hsq0 : ∑ i : Fin d, (k i : ℝ) ^ 2 = 0 :=
      le_antisymm (hsq.trans (by rw [hS0]; norm_num)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hsq0, mul_zero, mul_zero]
    exact mul_nonneg zero_le_two (barronWeight_pos (s + 2) k).le
  · have hS_ge_one : (1 : ℝ) ≤ S := by
      have hne : ∃ i : Fin d, k i ≠ 0 := by
        by_contra hall; push Not at hall
        apply hS0; simp [S, hall]
      obtain ⟨i, hi⟩ := hne
      exact (show (1 : ℝ) ≤ (k i : ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi).trans
        (Finset.single_le_sum (f := fun j : Fin d ↦ (k j : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i))
    have hprod_ge_one : (1 : ℝ) ≤ π * S := by
      have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.two_le_pi]
      nlinarith
    have h1 : barronWeight s k * (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) ≤
        barronWeight s k * (π * S) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (sq_nonneg π))
        (barronWeight_pos s k).le
    have h2 : barronWeight s k * (π * S) ^ 2 ≤ 2 * (π * S) ^ (s + 2) := by
      rw [barronWeight_def, Real.rpow_add (by positivity), Real.rpow_two,
        Real.mul_rpow Real.pi_pos.le hS]
      have hge1 : 1 ≤ π ^ s * S ^ s := by
        rw [← Real.mul_rpow Real.pi_pos.le hS]
        exact Real.one_le_rpow hprod_ge_one hs
      nlinarith [sq_nonneg (π * S)]
    have h3 : (π * S) ^ (s + 2) ≤ barronWeight (s + 2) k := by
      rw [barronWeight_def, Real.mul_rpow Real.pi_pos.le hS]
      linarith
    linarith

/-- Summability of the weighted negative-Laplacian coefficients. -/
private lemma summable_negLaplacian_coeff {s : ℝ} (hs : 0 ≤ s) (u : SpectralBarron d (s + 2)) :
    Summable fun k : Fin d → ℕ ↦
      barronWeight s k * |(π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) * u.coeff k| := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (barronWeight_pos s k).le (abs_nonneg _))
    (fun k ↦ ?_) ((summable_barronWeight_mul_abs_coeff u).mul_left 2)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2),
    ← mul_assoc]
  calc barronWeight s k * (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) * |u.coeff k|
      ≤ (2 * barronWeight (s + 2) k) * |u.coeff k| :=
        mul_le_mul_of_nonneg_right (barronWeight_mul_eigenvalue_le hs k) (abs_nonneg _)
    _ = 2 * (barronWeight (s + 2) k * |u.coeff k|) := by ring

/-- The negative Laplacian operator
$-\Delta : \mathcal{B}^{s + 2}([0, 1]^d) \to \mathcal{B}^s([0, 1]^d)$ for $s \ge 0$, acting
diagonally on cosine coefficients by `c_k(-Δ u) = (π^2 ∑ i, k_i^2) c_k(u)`. -/
def negLaplacian (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    SpectralBarron d (s + 2) →L[ℝ] SpectralBarron d s :=
  LinearMap.mkContinuous
    { toFun := fun (u : SpectralBarron d (s + 2)) ↦
        ofCoeff (fun k ↦ (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) * u.coeff k)
          (summable_negLaplacian_coeff hs u)
      map_add' := fun u v ↦ ext_coeff fun k ↦ by simp [mul_add]
      map_smul' := fun c u ↦ ext_coeff fun k ↦ by simp; ring }
    2 fun u ↦ by
      rw [norm_eq_tsum, norm_eq_tsum, ← tsum_mul_left]
      refine (summable_barronWeight_mul_abs_coeff _).tsum_le_tsum (fun k ↦ ?_)
        ((summable_barronWeight_mul_abs_coeff u).mul_left 2)
      change barronWeight s k *
          |(ofCoeff (fun k ↦ (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) * u.coeff k)
            (summable_negLaplacian_coeff hs u)).coeff k| ≤ _
      rw [coeff_ofCoeff, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2), ← mul_assoc]
      calc barronWeight s k * (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) * |u.coeff k|
          ≤ (2 * barronWeight (s + 2) k) * |u.coeff k| :=
            mul_le_mul_of_nonneg_right (barronWeight_mul_eigenvalue_le hs k) (abs_nonneg _)
        _ = 2 * (barronWeight (s + 2) k * |u.coeff k|) := by ring

/-- Fourier-cosine coefficient formula for `negLaplacian`. -/
@[simp, grind =]
lemma coeff_negLaplacian {s : ℝ} (hs : 0 ≤ s) (u : SpectralBarron d (s + 2)) (k : Fin d → ℕ) :
    (negLaplacian d hs u).coeff k = (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) * u.coeff k :=
  coeff_ofCoeff _ (summable_negLaplacian_coeff hs u) k

/-- Pointwise evaluation of `negLaplacian d hs u` equals `- Δ u.eval x`. -/
theorem negLaplacian_eval_eq_neg_laplacian {s : ℝ} (hs : 0 ≤ s) (u : SpectralBarron d (s + 2))
    (x : EuclideanSpace ℝ (Fin d)) :
    (negLaplacian d hs u).eval x = -Δ u.eval x := by
  rw [laplacian_eval (by linarith) u x, eval_def, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  rw [coeff_negLaplacian]; ring

/-- Pointwise evaluation of `negLaplacian d hs u` equals the negative sum of coordinate second
partial derivatives of `u.eval`. -/
theorem negLaplacian_eval_eq_neg_sum_iteratedDeriv {s : ℝ} (hs : 0 ≤ s)
    (u : SpectralBarron d (s + 2)) (x : EuclideanSpace ℝ (Fin d)) :
    (negLaplacian d hs u).eval x =
      -∑ i : Fin d,
        iteratedDeriv 2
          (fun t : ℝ ↦ u.eval (WithLp.toLp 2 (Function.update x.ofLp i t))) (x i) := by
  rw [sum_iteratedDeriv_two_eval (by linarith) u x, eval_def, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  rw [coeff_negLaplacian]; ring

end RegularityAndLaplacian

end SpectralBarron
