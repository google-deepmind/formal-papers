/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.CenteredLogRatio
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue

/-!
# $\ell_2$-Lipschitz Continuity and Jacobian Norm Bound for Softmax

This module establishes the sharp $1/2$ operator norm bound on the Fréchet differential
`Convexity.softmaxDerivCLM` of the finite-dimensional Gibbs–Boltzmann softmax map
`Finset.univ.softmax` with respect to the Euclidean ($\ell_2$) norm, together with the
resulting global $(1/2)$-Lipschitz bound in $\ell_2$, the induced $\ell_\infty \to \ell_1$
perturbation bound, and a sharp `Fin 2` equality witness achieving operator norm $1/2$.

## Main declarations

- `Convexity.simplexWeight_jacobian_sq_le`: sharp algebraic inequality showing that for any
  simplex weight vector `p` (`∀ i, 0 ≤ p i` and `∑ i, p i = 1`) and tangent vector `v`,
  `∑ i, (p i * (v i - ∑ j, p j * v j)) ^ 2 ≤ (1 / 4) * ∑ i, v i ^ 2`.
- `Convexity.norm_softmaxDerivCLM_l2_le`: the Euclidean operator norm of `softmaxDerivCLM s`
  (transported to `EuclideanSpace ℝ ι`) is at most `1 / 2`.
- `Convexity.lipschitzWith_softmax_l2`: `Finset.univ.softmax` on `EuclideanSpace ℝ ι` is
  `(1 / 2)`-Lipschitz.
- `Convexity.l2_norm_softmax_sub_le`: `‖WithLp.toLp 2 (Finset.univ.softmax x -
  Finset.univ.softmax y)‖ ≤ (1 / 2) * ‖WithLp.toLp 2 (x - y)‖`.
- `Convexity.sum_abs_softmax_sub_le`: `∑ i, |Finset.univ.softmax x i - Finset.univ.softmax y i| ≤
  (Fintype.card ι : ℝ) / 2 * ‖x - y‖` (with `‖x - y‖` the $\ell_\infty$ norm on `ι → ℝ`).
- `Convexity.l2_norm_softmaxDerivCLM_finTwo_eq`: on `Fin 2`, at `s = 0` and `v = ![1, -1]`,
  the Euclidean norm ratio equals `1 / 2`, witnessing sharpness of the `1 / 2` bound.

## References

* David Troxell, Yulia Alexandr, Sofia Hunt, Stephanie Lei, Guido Montúfar, *Stress-Testing
  Neural Network Verifiers with Provably Robust Instances*, arXiv:2605.17153 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace Convexity

open scoped BigOperators NNReal

section JacobianAlgebra

private lemma sum_sq_jacobian_of_le_half {ι : Type*} [Fintype ι] {p v : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hp_half : ∀ i, p i ≤ 1 / 2) :
    ∑ i, (p i * (v i - ∑ j, p j * v j)) ^ 2 ≤ (1 / 4 : ℝ) * ∑ i, v i ^ 2 := by
  set m : ℝ := ∑ j, p j * v j
  have h1 : ∀ i, (p i * (v i - m)) ^ 2 ≤ (1 / 2 : ℝ) * (p i * (v i - m) ^ 2) := fun i ↦ by
    have hpi_sq : p i ^ 2 ≤ (1 / 2 : ℝ) * p i := by nlinarith [hp0 i, hp_half i]
    calc (p i * (v i - m)) ^ 2 = p i ^ 2 * (v i - m) ^ 2 := by ring
      _ ≤ ((1 / 2 : ℝ) * p i) * (v i - m) ^ 2 :=
        mul_le_mul_of_nonneg_right hpi_sq (sq_nonneg _)
      _ = (1 / 2 : ℝ) * (p i * (v i - m) ^ 2) := by ring
  have h2 : ∑ i, p i * (v i - m) ^ 2 = ∑ i, p i * v i ^ 2 - m ^ 2 := by
    have hexp : ∀ i, p i * (v i - m) ^ 2 = p i * v i ^ 2 - 2 * m * (p i * v i) + m ^ 2 * p i :=
      fun i ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hp1]
    ring
  have h3 : ∑ i, p i * v i ^ 2 - m ^ 2 ≤ (1 / 2 : ℝ) * ∑ i, v i ^ 2 := by
    have hsum_le : ∑ i, p i * v i ^ 2 ≤ ∑ i, (1 / 2 : ℝ) * v i ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hp_half i) (sq_nonneg _)
    rw [← Finset.mul_sum] at hsum_le
    linarith [sq_nonneg m]
  calc ∑ i, (p i * (v i - m)) ^ 2
      ≤ ∑ i, (1 / 2 : ℝ) * (p i * (v i - m) ^ 2) := Finset.sum_le_sum fun i _ ↦ h1 i
    _ = (1 / 2 : ℝ) * ∑ i, p i * (v i - m) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = (1 / 2 : ℝ) * (∑ i, p i * v i ^ 2 - m ^ 2) := by rw [h2]
    _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ i, v i ^ 2) := by linarith
    _ = (1 / 4 : ℝ) * ∑ i, v i ^ 2 := by ring

private lemma sum_sq_jacobian_of_exists_gt_half {ι : Type*} [Fintype ι]
    {p v : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {k : ι} (hk : 1 / 2 < p k) :
    ∑ i, (p i * (v i - ∑ j, p j * v j)) ^ 2 ≤ (1 / 4 : ℝ) * ∑ i, v i ^ 2 := by
  classical
  set m : ℝ := ∑ j, p j * v j
  set s := Finset.univ.erase k
  set b : ℝ := ∑ j ∈ s, p j
  have hb_eq : b = 1 - p k := by
    have hsplit := Finset.add_sum_erase Finset.univ p (Finset.mem_univ k)
    linarith
  have hb_nonneg : 0 ≤ b := Finset.sum_nonneg fun j _ ↦ hp0 j
  have hb_lt_half : b < 1 / 2 := by linarith
  rcases eq_or_lt_of_le hb_nonneg with hb0 | hb_pos
  · have hp_zero : ∀ j ∈ s, p j = 0 := fun j hj ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hp0 i)).mp hb0.symm j hj
    have hpk1 : p k = 1 := by linarith
    have hm_eq : m = v k := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ p j * v j) (Finset.mem_univ k)
      have hrest : ∑ j ∈ s, p j * v j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [hp_zero j hj]
      dsimp [m]
      rw [← hsplit, hrest, hpk1, one_mul, add_zero]
    have hsum0 : ∑ i, (p i * (v i - m)) ^ 2 = 0 := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (p i * (v i - m)) ^ 2) (Finset.mem_univ k)]
      have h1 : (p k * (v k - m)) ^ 2 = 0 := by simp [hm_eq]
      have h2 : ∑ i ∈ s, (p i * (v i - m)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hp_zero i hi]
      rw [h1, h2, add_zero]
    rw [hsum0]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  · set S : ℝ := ∑ j ∈ s, p j * v j
    set μq : ℝ := S / b
    set Δ : ℝ := v k - μq
    have hm_eq : m = p k * v k + b * μq := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ p j * v j) (Finset.mem_univ k)
      have hbμ : b * μq = S := mul_div_cancel₀ S hb_pos.ne'
      dsimp [m]; rw [← hsplit]; change p k * v k + S = _; linarith
    have hwk : v k - m = b * Δ := by
      dsimp [Δ]; rw [hm_eq]
      have hpkb : p k + b = 1 := by linarith
      calc v k - (p k * v k + b * μq)
          = (p k + b) * v k - p k * v k - b * μq := by rw [hpkb]; ring
        _ = b * (v k - μq) := by ring
    have hwj : ∀ j ∈ s, v j - m = (v j - μq) - p k * Δ := fun j _ ↦ by
      dsimp [Δ]; rw [hm_eq]
      have hb1 : b = 1 - p k := by linarith
      rw [hb1]
      ring
    have hpj_le_b : ∀ j ∈ s, p j ≤ b := fun j hj ↦
      Finset.single_le_sum (fun i _ ↦ hp0 i) hj
    have hsum_d : ∑ j ∈ s, p j * (v j - μq) = 0 := by
      have hexp : ∀ j ∈ s, p j * (v j - μq) = p j * v j - μq * p j := fun j _ ↦ by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change S - μq * b = 0
      rw [div_mul_cancel₀ S hb_pos.ne', sub_self]
    have hsum_rest_sq :
        ∑ j ∈ s, (p j * (v j - m)) ^ 2 ≤ b * ∑ j ∈ s, p j * (v j - μq - p k * Δ) ^ 2 := by
      calc ∑ j ∈ s, (p j * (v j - m)) ^ 2
          = ∑ j ∈ s, p j * (p j * (v j - m) ^ 2) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ j ∈ s, b * (p j * (v j - m) ^ 2) :=
            Finset.sum_le_sum fun j hj ↦
              mul_le_mul_of_nonneg_right (hpj_le_b j hj) (mul_nonneg (hp0 j) (sq_nonneg _))
        _ = b * ∑ j ∈ s, p j * (v j - m) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = b * ∑ j ∈ s, p j * (v j - μq - p k * Δ) ^ 2 := by
            congr 1
            exact Finset.sum_congr rfl fun j hj ↦ by rw [hwj j hj]
    have hcross : ∑ j ∈ s, p j * (v j - μq - p k * Δ) ^ 2 =
        ∑ j ∈ s, p j * (v j - μq) ^ 2 + b * p k ^ 2 * Δ ^ 2 := by
      have hexp : ∀ j ∈ s,
          p j * (v j - μq - p k * Δ) ^ 2 =
            p j * (v j - μq) ^ 2 - 2 * (p k * Δ) * (p j * (v j - μq)) + p k ^ 2 * Δ ^ 2 * p j :=
        fun j _ ↦ by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hsum_d]
      change ∑ j ∈ s, p j * (v j - μq) ^ 2 - 2 * (p k * Δ) * 0 + p k ^ 2 * Δ ^ 2 * b = _
      ring
    have hd_var : ∑ j ∈ s, p j * (v j - μq) ^ 2 = ∑ j ∈ s, p j * v j ^ 2 - b * μq ^ 2 := by
      have hexp : ∀ j ∈ s, p j * (v j - μq) ^ 2 =
          p j * v j ^ 2 - 2 * μq * (p j * v j) + μq ^ 2 * p j := fun j _ ↦ by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      change ∑ j ∈ s, p j * v j ^ 2 - 2 * μq * S + μq ^ 2 * b = _
      have hS : S = b * μq := (mul_div_cancel₀ S hb_pos.ne').symm
      rw [hS]
      ring
    have hcs : b * μq ^ 2 ≤ ∑ j ∈ s, p j * v j ^ 2 := by
      have hsq' : (∑ j ∈ s, Real.sqrt (p j) * (Real.sqrt (p j) * v j)) ^ 2 ≤
          (∑ j ∈ s, (Real.sqrt (p j)) ^ 2) * ∑ j ∈ s, (Real.sqrt (p j) * v j) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq s (fun j ↦ Real.sqrt (p j))
          (fun j ↦ Real.sqrt (p j) * v j)
      have hL : ∑ j ∈ s, Real.sqrt (p j) * (Real.sqrt (p j) * v j) = S := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hp0 j)]
      have hR1 : ∑ j ∈ s, (Real.sqrt (p j)) ^ 2 = b := by
        refine Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hp0 j)
      have hR2 : ∑ j ∈ s, (Real.sqrt (p j) * v j) ^ 2 = ∑ j ∈ s, p j * v j ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (hp0 j)]
      rw [hL, hR1, hR2] at hsq'
      have hS_eq : S = b * μq := (mul_div_cancel₀ S hb_pos.ne').symm
      rw [hS_eq, mul_pow] at hsq'
      nlinarith
    have hΔ_sq : Δ ^ 2 ≤ 2 * (v k ^ 2 + μq ^ 2) := by
      change (v k - μq) ^ 2 ≤ 2 * (v k ^ 2 + μq ^ 2)
      nlinarith [sq_nonneg (v k + μq)]
    have h4pk_b : 4 * p k ^ 2 * b ^ 2 ≤ 1 / 4 := by
      have h2pkb : 2 * p k * b ≤ 1 / 2 :=
        by nlinarith [sq_nonneg (p k - b), show p k + b = 1 by linarith]
      have h2pkb0 : 0 ≤ 2 * p k * b := by positivity
      calc 4 * p k ^ 2 * b ^ 2 = (2 * p k * b) ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq' (by linarith) h2pkb
        _ = 1 / 4 := by norm_num
    have hsum_vj : ∑ j ∈ s, p j * v j ^ 2 ≤ b * ∑ j ∈ s, v j ^ 2 := by
      calc ∑ j ∈ s, p j * v j ^ 2
          ≤ ∑ j ∈ s, b * v j ^ 2 :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hpj_le_b j hj) (sq_nonneg _)
        _ = b * ∑ j ∈ s, v j ^ 2 := (Finset.mul_sum _ _ _).symm
    have hcoef : 0 ≤ 4 * p k ^ 2 - 1 := by nlinarith
    have htot :
        ∑ i, (p i * (v i - m)) ^ 2 ≤ 4 * p k ^ 2 * b ^ 2 * (v k ^ 2 + ∑ j ∈ s, v j ^ 2) := by
      calc ∑ i, (p i * (v i - m)) ^ 2
          = (p k * (v k - m)) ^ 2 + ∑ j ∈ s, (p j * (v j - m)) ^ 2 :=
            (Finset.add_sum_erase Finset.univ (fun i ↦ (p i * (v i - m)) ^ 2)
              (Finset.mem_univ k)).symm
        _ ≤ p k ^ 2 * b ^ 2 * Δ ^ 2 +
              b * (∑ j ∈ s, p j * (v j - μq) ^ 2 + b * p k ^ 2 * Δ ^ 2) := by
            rw [hwk, ← hcross]
            have hstep1 : (p k * (b * Δ)) ^ 2 = p k ^ 2 * b ^ 2 * Δ ^ 2 := by ring
            linarith [hsum_rest_sq]
        _ = 2 * p k ^ 2 * b ^ 2 * Δ ^ 2 + b * (∑ j ∈ s, p j * v j ^ 2 - b * μq ^ 2) := by
            rw [hd_var]; ring
        _ ≤ 4 * p k ^ 2 * b ^ 2 * (v k ^ 2 + μq ^ 2) +
              b * (∑ j ∈ s, p j * v j ^ 2 - b * μq ^ 2) := by
            have hmul : 2 * p k ^ 2 * b ^ 2 * Δ ^ 2 ≤
                2 * p k ^ 2 * b ^ 2 * (2 * (v k ^ 2 + μq ^ 2)) :=
              mul_le_mul_of_nonneg_left hΔ_sq (by positivity)
            linarith
        _ = 4 * p k ^ 2 * b ^ 2 * v k ^ 2 + b * (4 * p k ^ 2 - 1) * (b * μq ^ 2) +
              b * ∑ j ∈ s, p j * v j ^ 2 := by ring
        _ ≤ 4 * p k ^ 2 * b ^ 2 * v k ^ 2 + b * (4 * p k ^ 2 - 1) * (∑ j ∈ s, p j * v j ^ 2) +
              b * ∑ j ∈ s, p j * v j ^ 2 := by
            gcongr
        _ = 4 * p k ^ 2 * b ^ 2 * v k ^ 2 + 4 * p k ^ 2 * b * ∑ j ∈ s, p j * v j ^ 2 := by ring
        _ ≤ 4 * p k ^ 2 * b ^ 2 * v k ^ 2 + 4 * p k ^ 2 * b * (b * ∑ j ∈ s, v j ^ 2) := by
            gcongr
        _ = 4 * p k ^ 2 * b ^ 2 * (v k ^ 2 + ∑ j ∈ s, v j ^ 2) := by ring
    have hsplit_v : v k ^ 2 + ∑ j ∈ s, v j ^ 2 = ∑ i, v i ^ 2 :=
      Finset.add_sum_erase Finset.univ (fun i ↦ v i ^ 2) (Finset.mem_univ k)
    rw [hsplit_v] at htot
    exact htot.trans (mul_le_mul_of_nonneg_right h4pk_b
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))

/-- Sharp algebraic Jacobian inequality for finite probability simplex weights:
for any `p : ι → ℝ` with `∀ i, 0 ≤ p i` and `∑ i, p i = 1`, and any `v : ι → ℝ`,
`∑ i, (p i * (v i - ∑ j, p j * v j)) ^ 2 ≤ (1 / 4) * ∑ i, v i ^ 2`. -/
theorem simplexWeight_jacobian_sq_le {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (v : ι → ℝ) :
    ∑ i, (p i * (v i - ∑ j, p j * v j)) ^ 2 ≤ (1 / 4 : ℝ) * ∑ i, v i ^ 2 := by
  classical
  by_cases hhalf : ∀ i, p i ≤ 1 / 2
  · exact sum_sq_jacobian_of_le_half hp0 hp1 hhalf
  · push Not at hhalf
    obtain ⟨k, hk⟩ := hhalf
    exact sum_sq_jacobian_of_exists_gt_half hp0 hp1 hk

end JacobianAlgebra

section OperatorAndLipschitz

private noncomputable def softmaxL2Map (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
  fun x ↦ WithLp.toLp 2 (Finset.univ.softmax (WithLp.ofLp x))

section WithFintype

variable {ι : Type*} [Fintype ι]

private noncomputable def softmaxDerivL2CLM (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap.comp
    ((softmaxDerivCLM (WithLp.ofLp x)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap)

private lemma hasFDerivAt_softmaxL2Map [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (softmaxL2Map ι) (softmaxDerivL2CLM x) x := by
  have h1 : HasFDerivAt (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ)
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap x :=
    PiLp.hasFDerivAt_ofLp 2 x
  have h2 : HasFDerivAt (Finset.univ.softmax : (ι → ℝ) → ι → ℝ)
      (softmaxDerivCLM (WithLp.ofLp x)) (WithLp.ofLp x) :=
    hasFDerivAt_softmax (WithLp.ofLp x)
  have h3 : HasFDerivAt (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap
      (Finset.univ.softmax (WithLp.ofLp x)) :=
    PiLp.hasFDerivAt_toLp 2 (Finset.univ.softmax (WithLp.ofLp x))
  exact h3.comp x (h2.comp x h1)

/-- The Euclidean ($\ell_2$) operator norm of the softmax Fréchet differential
`softmaxDerivCLM s` (transported to `EuclideanSpace ℝ ι`) is at most `1 / 2`. -/
theorem norm_softmaxDerivCLM_l2_le [Nonempty ι] (s : ι → ℝ) :
    ‖(PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap.comp
      ((softmaxDerivCLM s).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap)‖ ≤ 1 / 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  have hp0 : ∀ i, 0 ≤ Finset.univ.softmax s i := Finset.softmax_nonneg Finset.univ s
  have hp1 : ∑ i, Finset.univ.softmax s i = 1 :=
    Finset.sum_softmax Finset.univ_nonempty s
  have hsq :
      ∑ i, ‖((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap.comp
        ((softmaxDerivCLM s).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap)) v i‖ ^ 2 ≤
        ((1 / 2 : ℝ) * √(∑ i, ‖v i‖ ^ 2)) ^ 2 := by
    have hsimp :
        ∑ i, ‖((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap.comp
          ((softmaxDerivCLM s).comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap)) v i‖ ^ 2 =
          ∑ i, (Finset.univ.softmax s i *
            (v i - ∑ j, Finset.univ.softmax s j * v j)) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change |(Finset.univ.softmax s i *
        (v.ofLp i - ∑ j, Finset.univ.softmax s j * v.ofLp j))| ^ 2 = _
      exact sq_abs _
    rw [hsimp, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    have hv_sq : ∑ i, ‖v i‖ ^ 2 = ∑ i, (v i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
    rw [hv_sq]
    have hbound := simplexWeight_jacobian_sq_le hp0 hp1 (WithLp.ofLp v)
    calc ∑ i, (Finset.univ.softmax s i * (v.ofLp i - ∑ j, Finset.univ.softmax s j * v.ofLp j)) ^ 2
        ≤ (1 / 4 : ℝ) * ∑ i, v.ofLp i ^ 2 := hbound
      _ = (1 / 2 : ℝ) ^ 2 * ∑ i, v.ofLp i ^ 2 := by norm_num
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))

/-- `Finset.univ.softmax` is `(1 / 2)`-Lipschitz with respect to the Euclidean ($\ell_2$) norm on
`EuclideanSpace ℝ ι`. -/
theorem lipschitzWith_softmax_l2 [Nonempty ι] :
    LipschitzWith (1 / 2 : ℝ≥0)
      (fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (Finset.univ.softmax (WithLp.ofLp x))) := by
  rw [← lipschitzOnWith_univ]
  change LipschitzOnWith (1 / 2 : ℝ≥0) (softmaxL2Map ι) Set.univ
  refine convex_univ.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (f' := softmaxDerivL2CLM) (fun x _ ↦ (hasFDerivAt_softmaxL2Map x).hasFDerivWithinAt)
    (fun x _ ↦ ?_)
  change ‖softmaxDerivL2CLM x‖ ≤ (1 / 2 : ℝ)
  exact norm_softmaxDerivCLM_l2_le (WithLp.ofLp x)

/-- Euclidean ($\ell_2$) perturbation bound for `Finset.univ.softmax`:
`‖WithLp.toLp 2 (Finset.univ.softmax x - Finset.univ.softmax y)‖ ≤
  (1 / 2) * ‖WithLp.toLp 2 (x - y)‖`. -/
theorem l2_norm_softmax_sub_le [Nonempty ι] (x y : ι → ℝ) :
    ‖WithLp.toLp 2 (Finset.univ.softmax x - Finset.univ.softmax y)‖ ≤
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (x - y)‖ := by
  have hlip := lipschitzWith_softmax_l2 (ι := ι).norm_sub_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hcoe] at hlip
  exact hlip

/-- Induced $\ell_\infty \to \ell_1$ perturbation bound for `Finset.univ.softmax`:
`∑ i, |Finset.univ.softmax x i - Finset.univ.softmax y i| ≤ (Fintype.card ι / 2) * ‖x - y‖`. -/
theorem sum_abs_softmax_sub_le (x y : ι → ℝ) :
    ∑ i, |Finset.univ.softmax x i - Finset.univ.softmax y i| ≤
      (Fintype.card ι : ℝ) / 2 * ‖x - y‖ := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · simp
  · have h1_to_2 :
        ∑ i, |Finset.univ.softmax x i - Finset.univ.softmax y i| ≤
          √(Fintype.card ι : ℝ) *
            ‖WithLp.toLp 2 (Finset.univ.softmax x - Finset.univ.softmax y)‖ := by
      have hsq :
          (∑ i, |Finset.univ.softmax x i - Finset.univ.softmax y i|) ^ 2 ≤
            (Fintype.card ι : ℝ) *
              ∑ i, |Finset.univ.softmax x i - Finset.univ.softmax y i| ^ 2 := by
        simpa only [Finset.card_univ] using
          sq_sum_le_card_mul_sum_sq (s := Finset.univ)
            (f := fun i ↦ |Finset.univ.softmax x i - Finset.univ.softmax y i|)
      have hl2 :
          ‖WithLp.toLp 2 (Finset.univ.softmax x - Finset.univ.softmax y)‖ ^ 2 =
            ∑ i, |Finset.univ.softmax x i - Finset.univ.softmax y i| ^ 2 := by
        rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Real.norm_eq_abs]
      rw [← hl2] at hsq
      have hsq_rhs :
          (Fintype.card ι : ℝ) *
              ‖WithLp.toLp 2 (Finset.univ.softmax x - Finset.univ.softmax y)‖ ^ 2 =
            (√(Fintype.card ι : ℝ) *
              ‖WithLp.toLp 2 (Finset.univ.softmax x - Finset.univ.softmax y)‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [hsq_rhs] at hsq
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq
        (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
    have h2_to_inf :
        ‖WithLp.toLp 2 (x - y)‖ ≤ √(Fintype.card ι : ℝ) * ‖x - y‖ := by
      rw [PiLp.norm_eq_of_L2]
      have hsum :
          ∑ i : ι, ‖(WithLp.toLp 2 (x - y)) i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ‖x - y‖ ^ 2 := by
        calc ∑ i : ι, ‖(WithLp.toLp 2 (x - y)) i‖ ^ 2
            ≤ ∑ _i : ι, ‖x - y‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hcoord : ‖(x - y) i‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
              exact sq_le_sq' (by linarith [norm_nonneg ((x - y) i)]) hcoord
          _ = (Fintype.card ι : ℝ) * ‖x - y‖ ^ 2 := by simp
      calc √(∑ i : ι, ‖(WithLp.toLp 2 (x - y)) i‖ ^ 2)
          ≤ √((Fintype.card ι : ℝ) * ‖x - y‖ ^ 2) := Real.sqrt_le_sqrt hsum
        _ = √(Fintype.card ι : ℝ) * ‖x - y‖ := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    calc ∑ i, |Finset.univ.softmax x i - Finset.univ.softmax y i|
        ≤ √(Fintype.card ι : ℝ) *
            ‖WithLp.toLp 2 (Finset.univ.softmax x - Finset.univ.softmax y)‖ := h1_to_2
      _ ≤ √(Fintype.card ι : ℝ) * ((1 / 2 : ℝ) * ‖WithLp.toLp 2 (x - y)‖) := by
          gcongr
          exact l2_norm_softmax_sub_le x y
      _ ≤ √(Fintype.card ι : ℝ) * ((1 / 2 : ℝ) * (√(Fintype.card ι : ℝ) * ‖x - y‖)) := by
          gcongr
      _ = (Fintype.card ι : ℝ) / 2 * ‖x - y‖ := by
          have hsq : √(Fintype.card ι : ℝ) * √(Fintype.card ι : ℝ) = (Fintype.card ι : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg _)
          calc √(Fintype.card ι : ℝ) * ((1 / 2 : ℝ) * (√(Fintype.card ι : ℝ) * ‖x - y‖))
              = (1 / 2 : ℝ) * (√(Fintype.card ι : ℝ) * √(Fintype.card ι : ℝ)) * ‖x - y‖ := by ring
            _ = (Fintype.card ι : ℝ) / 2 * ‖x - y‖ := by rw [hsq]; ring

/-- Sharpness witness for the `1 / 2` operator norm bound on `Fin 2`: at `s = 0` and
`v = ![1, -1]`, the Euclidean norm of `softmaxDerivCLM s v` equals `(1 / 2) * ‖v‖`. -/
theorem l2_norm_softmaxDerivCLM_finTwo_eq :
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    ‖(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
      (softmaxDerivCLM (0 : Fin 2 → ℝ) (WithLp.ofLp v))‖ = (1 / 2 : ℝ) * ‖v‖ := by
  intro v
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  have hs0 : ∀ i : Fin 2, Finset.univ.softmax (0 : Fin 2 → ℝ) i = 1 / 2 := fun i ↦ by
    have hconst := Finset.softmax_const (Finset.univ_nonempty :
      (Finset.univ : Finset (Fin 2)).Nonempty) (0 : ℝ) i
    simpa [show (0 : Fin 2 → ℝ) = fun _ ↦ (0 : ℝ) from rfl, Finset.card_univ] using hconst
  have hv_sum : (∑ j : Fin 2, Finset.univ.softmax (0 : Fin 2 → ℝ) j * v j) = 0 := by
    simp [Fin.sum_univ_two, hs0, v]
  have hLHS :
      ∑ i : Fin 2,
        ‖((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
          (softmaxDerivCLM (0 : Fin 2 → ℝ) (WithLp.ofLp v))) i‖ ^ 2 = 1 / 2 := by
    simp [Fin.sum_univ_two, hs0, v]
    norm_num
  have hRHS : ∑ i : Fin 2, ‖v i‖ ^ 2 = 2 := by
    simp [Fin.sum_univ_two, v]
    norm_num
  rw [hLHS, hRHS]
  rw [show (1 / 2 : ℝ) = (1 / 2) ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  norm_num

end WithFintype

end OperatorAndLipschitz

end Convexity
