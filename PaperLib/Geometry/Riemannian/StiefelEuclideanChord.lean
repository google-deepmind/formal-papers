/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.StiefelGeodesic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ambient Curvature and Chord Lower Bound for Euclidean Stiefel Geodesics

Establishes the inner-product-space Schur bow-chord inequality
`2 * Real.sin (L / 2) ≤ ‖γ L - γ 0‖` for unit-speed curves of curvature at most `1` on `[0, L]`
(`0 ≤ L ≤ π`), the Gram-matrix Frobenius bound `‖Cᵀ * C‖ ≤ (Cᵀ * C).trace`, exact constant
Frobenius speed and ambient curvature bounds along Euclidean (`β = 1`) Stiefel geodesics, and the
resulting Frobenius chord lower bound
`2 * Real.sin (betaDist ι p 1 zero_lt_one U Ũ / 2) ≤ ‖toMatrix Ũ - toMatrix U‖` for `p < |ι|`
and `betaDist ι p 1 zero_lt_one U Ũ ≤ π`. All results in this module are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Stiefel.norm_sub_ge_two_mul_sin_div_two_of_unit_speed_curv_le_one`: Schur's bow-chord
  inequality in any real inner product space.
* `Stiefel.norm_transpose_mul_self_le_trace`: Frobenius norm vs. trace bound for Gram matrices
  `‖Cᵀ * C‖ ≤ (Cᵀ * C).trace`.
* `Stiefel.norm_sq_deriv_betaGeodesicMatrix_one`, `Stiefel.norm_deriv_betaGeodesicMatrix_one`,
  `Stiefel.norm_deriv_deriv_betaGeodesicMatrix_one_le`: exact Frobenius speed and ambient
  curvature bound along `β = 1` Stiefel geodesics.
* `Stiefel.two_mul_sin_div_two_le_norm_betaGeodesicMatrix_one_sub`,
  `Stiefel.two_mul_sin_betaDist_one_div_two_le_norm_sub_of_card_gt`: Euclidean Stiefel geodesic
  and minimizing-distance chord lower bounds.

## References

* Alan Edelman, Tomás A. Arias, and Steven T. Smith, *The geometry of algorithms with orthogonality
  constraints*, SIAM J. Matrix Anal. Appl. **20** (1998), no. 2, 303–353,
  doi:10.1137/s0895479895290954.
* P.-A. Absil, Robert Mahony, and Rodolphe Sepulchre, *Optimization Algorithms on Matrix Manifolds*,
  Princeton University Press, 2008, doi:10.1515/9781400830244.
* Nicolas Boumal, *An Introduction to Optimization on Smooth Manifolds*, Cambridge University Press,
  2023, doi:10.1017/9781009166164.
* Ralf Zimmermann and Knut Hüper, *Computing the Riemannian logarithm on the Stiefel manifold:
  metrics, methods, and performance*, SIAM J. Matrix Anal. Appl. **43** (2022), no. 2, 953–980,
  doi:10.1137/21m1425426.
* Simon Mataigne, P.-A. Absil, Nina Miolane, *Bounds on geodesic distances on the Stiefel
  manifold for a family of Riemannian metrics*, arXiv:2408.07072 (2024) (source licensed under
  CC BY 4.0).

## Tags

Stiefel manifold, Euclidean metric, Frobenius norm, Schur bow-chord inequality, geodesic curvature
-/

public section

open Filter Set
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

noncomputable section

private lemma exp_mul_transpose_self_of_skew {m : Type*} [Fintype m] [DecidableEq m]
    {K : Matrix m m ℝ} (hK : Kᵀ = -K) (s : ℝ) :
    NormedSpace.exp (s • K) * (NormedSpace.exp (s • K))ᵀ = 1 := by
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, hK, smul_neg]
  open scoped Matrix.Norms.Operator in exact Matrix.exp_mul_exp_neg (s • K)

private lemma exp_transpose_mul_self_of_skew {m : Type*} [Fintype m] [DecidableEq m]
    {K : Matrix m m ℝ} (hK : Kᵀ = -K) (s : ℝ) :
    (NormedSpace.exp (s • K))ᵀ * NormedSpace.exp (s • K) = 1 := by
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, hK, smul_neg]
  open scoped Matrix.Norms.Operator in exact Matrix.exp_neg_mul_exp (s • K)

namespace Stiefel

section BowChordInnerProduct

private lemma inner_deriv_second_deriv_eq_zero_of_norm_eq_one
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {γ' γ'' : ℝ → F} {L : ℝ} (hLpos : 0 < L)
    (hγ' : ∀ t ∈ Icc 0 L, HasDerivWithinAt γ' (γ'' t) (Icc 0 L) t)
    (hspeed : ∀ t ∈ Icc 0 L, ‖γ' t‖ = 1) {t : ℝ} (ht : t ∈ Icc 0 L) :
    ⟪γ' t, γ'' t⟫_ℝ = 0 := by
  have heq : ∀ s ∈ Icc 0 L, (1 : ℝ) = ⟪γ' s, γ' s⟫_ℝ := fun s hs ↦ by
    rw [real_inner_self_eq_norm_sq, hspeed s hs, one_pow]
  have hsum0 := (uniqueDiffOn_Icc hLpos t ht).eq_deriv (Icc 0 L)
    (((hγ' t ht).inner ℝ (hγ' t ht)).congr heq (heq t ht))
    (hasDerivWithinAt_const t (Icc 0 L) (1 : ℝ))
  rw [real_inner_comm (γ' t) (γ'' t)] at hsum0
  linarith

private lemma abs_inner_second_deriv_le_sqrt
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {γ' γ'' : ℝ → F} {L : ℝ} (hLpos : 0 < L)
    (hγ' : ∀ t ∈ Icc 0 L, HasDerivWithinAt γ' (γ'' t) (Icc 0 L) t)
    (hspeed : ∀ t ∈ Icc 0 L, ‖γ' t‖ = 1) (hcurv : ∀ t ∈ Icc 0 L, ‖γ'' t‖ ≤ 1)
    {u : F} (hu : ‖u‖ = 1) {t : ℝ} (ht : t ∈ Icc 0 L) :
    |⟪γ'' t, u⟫_ℝ| ≤ √(1 - ⟪γ' t, u⟫_ℝ ^ 2) := by
  set c := ⟪γ' t, u⟫_ℝ
  set w := u - c • γ' t
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hgt_sq : ⟪γ' t, γ' t⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hspeed t ht, one_pow]
  have hw_sq : ‖w‖ ^ 2 = 1 - c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      huu, hgt_sq]
    rw [real_inner_comm (γ' t) u]
    ring
  have hgw : ⟪γ'' t, w⟫_ℝ = ⟪γ'' t, u⟫_ℝ := by
    simp only [w, inner_sub_right, real_inner_smul_right]
    rw [real_inner_comm (γ' t) (γ'' t),
      inner_deriv_second_deriv_eq_zero_of_norm_eq_one hLpos hγ' hspeed ht, mul_zero, sub_zero]
  rw [← hgw, ← hw_sq, Real.sqrt_sq (norm_nonneg w)]
  exact (abs_real_inner_le_norm (γ'' t) w).trans
    (mul_le_of_le_one_left (norm_nonneg w) (hcurv t ht))

private lemma cos_sub_half_le_inner_deriv
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {γ' γ'' : ℝ → F} {L : ℝ} (hLpos : 0 < L) (hLpi : L ≤ Real.pi)
    (hγ' : ∀ t ∈ Icc 0 L, HasDerivWithinAt γ' (γ'' t) (Icc 0 L) t)
    (hspeed : ∀ t ∈ Icc 0 L, ‖γ' t‖ = 1) (hcurv : ∀ t ∈ Icc 0 L, ‖γ'' t‖ ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    Real.cos (t - L / 2) ≤ ⟪γ' t, γ' (L / 2)⟫_ℝ := by
  have hmid : L / 2 ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  set u := γ' (L / 2)
  have hu_norm : ‖u‖ = 1 := hspeed (L / 2) hmid
  have hcs_abs : ∀ s ∈ Icc 0 L, |⟪γ' s, u⟫_ℝ| ≤ 1 := fun s hs ↦ by
    simpa [hspeed s hs, hu_norm] using abs_real_inner_le_norm (γ' s) u
  have hc_abs : |⟪γ' t, u⟫_ℝ| ≤ 1 := hcs_abs t ht
  -- Step 1: bound `arccos (r * ⟪γ' t, u⟫)` for `r ∈ (0, 1)` via the mean value theorem.
  have harccos_r : ∀ r ∈ Ioo (0 : ℝ) 1,
      Real.arccos (r * ⟪γ' t, u⟫_ℝ) ≤ Real.arccos r + |t - L / 2| := fun r hr ↦ by
    let φ : ℝ → ℝ := fun s ↦ Real.arccos (r * ⟪γ' s, u⟫_ℝ)
    let φ' : ℝ → ℝ := fun s ↦ -(1 / √(1 - (r * ⟪γ' s, u⟫_ℝ) ^ 2)) * (r * ⟪γ'' s, u⟫_ℝ)
    have hφ_deriv : ∀ s ∈ Icc 0 L, HasDerivWithinAt φ (φ' s) (Icc 0 L) s := fun s hs ↦ by
      have hb := abs_lt.mp (show |r * ⟪γ' s, u⟫_ℝ| < 1 by
        rw [abs_mul, abs_of_pos hr.1]
        exact (mul_le_of_le_one_right hr.1.le (hcs_abs s hs)).trans_lt hr.2)
      have hcomp := ((hγ' s hs).inner ℝ (hasDerivWithinAt_const s (Icc 0 L) u)).const_mul r
      exact HasDerivAt.comp_hasDerivWithinAt (h₂ := Real.arccos) s
        (Real.hasDerivAt_arccos hb.1.ne' hb.2.ne) (hcomp.congr_deriv (by simp))
    have hφ'_le : ∀ s ∈ Icc 0 L, ‖φ' s‖ ≤ 1 := fun s hs ↦ by
      have hcs2 : ⟪γ' s, u⟫_ℝ ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcs_abs s hs) 2
      have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
      have hden_pos : 0 < √(1 - (r * ⟪γ' s, u⟫_ℝ) ^ 2) := by
        apply Real.sqrt_pos.mpr
        rw [mul_pow]
        linarith [mul_le_mul_of_nonneg_left hcs2 (sq_nonneg r)]
      rw [show ‖φ' s‖ = r * |⟪γ'' s, u⟫_ℝ| / √(1 - (r * ⟪γ' s, u⟫_ℝ) ^ 2) by
        simp only [φ', Real.norm_eq_abs, abs_mul, abs_neg, one_div, abs_inv,
          abs_of_pos hden_pos, abs_of_pos hr.1, inv_mul_eq_div], div_le_one hden_pos]
      calc r * |⟪γ'' s, u⟫_ℝ|
          ≤ 1 * |⟪γ'' s, u⟫_ℝ| := mul_le_mul_of_nonneg_right hr.2.le (abs_nonneg _)
        _ ≤ √(1 - ⟪γ' s, u⟫_ℝ ^ 2) := by
              rw [one_mul]
              exact abs_inner_second_deriv_le_sqrt hLpos hγ' hspeed hcurv hu_norm hs
        _ ≤ √(1 - (r * ⟪γ' s, u⟫_ℝ) ^ 2) := by
              apply Real.sqrt_le_sqrt
              rw [mul_pow]
              linarith [mul_le_mul_of_nonneg_right hr2.le (sq_nonneg ⟪γ' s, u⟫_ℝ)]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hφ_deriv hφ'_le (convex_Icc 0 L) hmid ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at hmvt
    have hmid_val : φ (L / 2) = Real.arccos r := by
      simp [φ, u, hu_norm]
    linarith [(abs_le.mp hmvt).2]
  -- Step 2: pass to the limit `r → 1⁻` and apply antitonicity of `Real.cos` on `[0, π]`.
  have htend_lhs : Tendsto (fun r : ℝ ↦ Real.arccos (r * ⟪γ' t, u⟫_ℝ))
      (𝓝[<] 1) (𝓝 (Real.arccos ⟪γ' t, u⟫_ℝ)) := by
    have hcont : Continuous (fun r : ℝ ↦ Real.arccos (r * ⟪γ' t, u⟫_ℝ)) := by fun_prop
    simpa only [one_mul] using
      (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have htend_rhs : Tendsto (fun r : ℝ ↦ Real.arccos r + |t - L / 2|)
      (𝓝[<] 1) (𝓝 |t - L / 2|) := by
    have hcont : Continuous (fun r : ℝ ↦ Real.arccos r + |t - L / 2|) := by fun_prop
    simpa only [Real.arccos_one, zero_add] using
      (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have harccos_le : Real.arccos ⟪γ' t, u⟫_ℝ ≤ |t - L / 2| :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs <| by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr using harccos_r r hr
  have hcos_anti := Real.antitoneOn_cos ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩ harccos_le
  rwa [Real.cos_abs, Real.cos_arccos (abs_le.mp hc_abs).1 (abs_le.mp hc_abs).2] at hcos_anti

/-- **Bow-chord inequality for unit-speed curves of curvature at most $1$ in a real inner product
space.** If $\|\gamma'(t)\| = 1$ and $\|\gamma''(t)\| \le 1$ on $[0, L]$ ($0 \le L \le \pi$), then
$2 \sin(L / 2) \le \|\gamma(L) - \gamma(0)\|$. -/
theorem norm_sub_ge_two_mul_sin_div_two_of_unit_speed_curv_le_one
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {γ γ' γ'' : ℝ → F} {L : ℝ} (hL0 : 0 ≤ L) (hLpi : L ≤ Real.pi)
    (hγ : ∀ t ∈ Icc 0 L, HasDerivWithinAt γ (γ' t) (Icc 0 L) t)
    (hγ' : ∀ t ∈ Icc 0 L, HasDerivWithinAt γ' (γ'' t) (Icc 0 L) t)
    (hspeed : ∀ t ∈ Icc 0 L, ‖γ' t‖ = 1) (hcurv : ∀ t ∈ Icc 0 L, ‖γ'' t‖ ≤ 1) :
    2 * Real.sin (L / 2) ≤ ‖γ L - γ 0‖ := by
  rcases eq_or_lt_of_le hL0 with rfl | hLpos
  · simp
  have hmid : L / 2 ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  set u := γ' (L / 2)
  have hu_norm : ‖u‖ = 1 := hspeed (L / 2) hmid
  let g : ℝ → ℝ := fun t ↦ ⟪γ t, u⟫_ℝ
  let g' : ℝ → ℝ := fun t ↦ ⟪γ' t, u⟫_ℝ
  have hg_deriv : ∀ t ∈ Icc 0 L, HasDerivWithinAt g (g' t) (Icc 0 L) t := fun t ht ↦ by
    simpa [g, g'] using (hγ t ht).inner ℝ (hasDerivWithinAt_const t (Icc 0 L) u)
  have hint_g' : IntervalIntegrable g' MeasureTheory.volume 0 L :=
    (ContinuousOn.mono (fun t ht ↦
      (hγ' t ht).continuousWithinAt.inner continuousWithinAt_const)
      (by simp [uIcc_of_le hL0])).intervalIntegrable
  have hint_le : (∫ t in (0 : ℝ)..L, Real.cos (t - L / 2)) ≤ ∫ t in (0 : ℝ)..L, g' t :=
    intervalIntegral.integral_mono_on hL0
      ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 L)
      hint_g' fun t ht ↦ cos_sub_half_le_inner_deriv hLpos hLpi hγ' hspeed hcurv ht
  have hint_cos_val : (∫ t in (0 : ℝ)..L, Real.cos (t - L / 2)) = 2 * Real.sin (L / 2) := by
    rw [intervalIntegral.integral_comp_sub_right Real.cos (L / 2), integral_cos,
      show L - L / 2 = L / 2 by ring, show (0 : ℝ) - L / 2 = -(L / 2) by ring, Real.sin_neg]
    ring
  have hint_g'_val : (∫ t in (0 : ℝ)..L, g' t) = ⟪γ L - γ 0, u⟫_ℝ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL0
      (fun t ht ↦ (hg_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt
        (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self))
      hint_g']
    simp [g, inner_sub_left]
  rw [hint_cos_val, hint_g'_val] at hint_le
  have hcs := real_inner_le_norm (γ L - γ 0) u
  rw [hu_norm, mul_one] at hcs
  exact hint_le.trans hcs

end BowChordInnerProduct

section EuclideanCurvatureAndChord

private lemma frob_norm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    ‖X‖ ^ 2 = (Xᵀ * X).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma frob_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    ‖X‖ ^ 2 = ∑ i : m, ∑ j : n, (X i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [sq]

/-- For any real matrix $C \in \mathbb{R}^{m \times n}$,
$\|C^\top C\|_F \le \mathrm{tr}(C^\top C)$. -/
theorem norm_transpose_mul_self_le_trace {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix m n ℝ) : ‖Cᵀ * C‖ ≤ (Cᵀ * C).trace := by
  let col : n → EuclideanSpace ℝ m := fun j ↦ WithLp.toLp 2 fun i ↦ C i j
  have hentry (j₁ j₂ : n) : (Cᵀ * C) j₁ j₂ = ⟪col j₁, col j₂⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp [col, RCLike.inner_apply, Matrix.mul_apply, mul_comm]
  have hdiag (j : n) : (Cᵀ * C) j j = ‖col j‖ ^ 2 := by rw [hentry, real_inner_self_eq_norm_sq]
  have htr_nonneg : 0 ≤ (Cᵀ * C).trace :=
    Finset.sum_nonneg fun j _ ↦ by rw [Matrix.diag_apply, hdiag]; exact sq_nonneg _
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq htr_nonneg]
  apply Real.sqrt_le_sqrt
  rw [frob_norm_sq_eq_sum_sq, Matrix.trace]
  calc ∑ j₁ : n, ∑ j₂ : n, ((Cᵀ * C) j₁ j₂) ^ 2
      ≤ ∑ j₁ : n, ∑ j₂ : n, ‖col j₁‖ ^ 2 * ‖col j₂‖ ^ 2 :=
          Finset.sum_le_sum fun j₁ _ ↦ Finset.sum_le_sum fun j₂ _ ↦ by
            rw [hentry]
            nlinarith [abs_le.mp (abs_real_inner_le_norm (col j₁) (col j₂)),
              norm_nonneg (col j₁), norm_nonneg (col j₂)]
    _ = (∑ j : n, ‖col j‖ ^ 2) ^ 2 := by
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
    _ = (∑ j : n, (Cᵀ * C).diag j) ^ 2 := by
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ (hdiag j).symm

private def matrixToEuclideanCLM (ι : Type*) [Fintype ι] (p : ℕ) :
    Matrix ι (Fin p) ℝ →L[ℝ] EuclideanSpace ℝ (ι × Fin p) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ WithLp.toLp 2 fun q ↦ M q.1 q.2
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      rw [one_mul]
      refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
      rw [PiLp.norm_sq_eq_of_L2, frob_norm_sq_eq_sum_sq, Fintype.sum_prod_type]
      simp only [Real.norm_eq_abs, sq_abs]
      rfl

private lemma norm_matrixToEuclideanCLM {ι : Type*} [Fintype ι] {p : ℕ}
    (M : Matrix ι (Fin p) ℝ) : ‖matrixToEuclideanCLM ι p M‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, frob_norm_sq_eq_sum_sq, Fintype.sum_prod_type]
  simp only [matrixToEuclideanCLM, LinearMap.mkContinuous_apply, Real.norm_eq_abs, sq_abs]
  rfl

section BetaOneGeodesics
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {p : ℕ}

omit [Fintype κ] in
private lemma transpose_fromCols_mul_self_local {U : Matrix ι (Fin p) ℝ} {Q : Matrix ι κ ℝ}
    (hU : Uᵀ * U = 1) (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * U = 0) :
    (Matrix.fromCols U Q)ᵀ * Matrix.fromCols U Q = 1 := by
  have hUQ : Uᵀ * Q = 0 := by
    rw [← Matrix.transpose_transpose (Uᵀ * Q), Matrix.transpose_mul, Matrix.transpose_transpose,
      hQU, Matrix.transpose_zero]
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, hU, hUQ, hQU, hQ,
    Matrix.fromBlocks_one]

private lemma transpose_frame_exp_mul_self_local {U : Matrix ι (Fin p) ℝ} {Q : Matrix ι κ ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (B : Matrix κ (Fin p) ℝ)
    (hU : Uᵀ * U = 1) (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * U = 0) (hA : Aᵀ = -A) (t : ℝ) :
    (Matrix.fromCols U Q * NormedSpace.exp (t • betaGeodesicGenerator A B 1))ᵀ *
      (Matrix.fromCols U Q * NormedSpace.exp (t • betaGeodesicGenerator A B 1)) = 1 := by
  have hM := exp_transpose_mul_self_of_skew (transpose_betaGeodesicGenerator hA B 1) t
  simp only [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.fromCols U Q)ᵀ,
    transpose_fromCols_mul_self_local hU hQ hQU, Matrix.one_mul]
  exact hM

private lemma frob_norm_sq_orth_conj {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] {W : Matrix m n ℝ} {C : Matrix n k ℝ} {E : Matrix k k ℝ}
    (hW : Wᵀ * W = 1) (hEEt : E * Eᵀ = 1) : ‖W * C * E‖ ^ 2 = (Cᵀ * C).trace := by
  rw [frob_norm_sq_eq_trace]
  calc ((W * C * E)ᵀ * (W * C * E)).trace
      = (Eᵀ * (Cᵀ * (Wᵀ * W) * C * E)).trace := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = ((Cᵀ * C) * (E * Eᵀ)).trace := by
        rw [hW, Matrix.mul_one, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = (Cᵀ * C).trace := by rw [hEEt, Matrix.mul_one]

/-- Constant Frobenius speed along any $\beta = 1$ Stiefel geodesic:
$\|\gamma_1'(t)\|_F^2 = \|A\|_F^2 + \|B\|_F^2$. -/
theorem norm_sq_deriv_betaGeodesicMatrix_one {U : Matrix ι (Fin p) ℝ} {Q : Matrix ι κ ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (B : Matrix κ (Fin p) ℝ)
    (hU : Uᵀ * U = 1) (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * U = 0) (hA : Aᵀ = -A) (t : ℝ) :
    ‖deriv (betaGeodesicMatrix U Q A B 1) t‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  let C₁ : Matrix (Fin p ⊕ κ) (Fin p) ℝ := Matrix.fromRows A B
  rw [deriv_betaGeodesicMatrix]
  exact (frob_norm_sq_orth_conj (C := C₁) (transpose_frame_exp_mul_self_local B hU hQ hQU hA t)
    (exp_mul_transpose_self_of_skew hA ((1 - 2 * (1 : ℝ)) * t))).trans <| by
      simp [C₁, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows, Matrix.trace_add,
        frob_norm_sq_eq_trace]

/-- Unit-speed specialization of `Stiefel.norm_sq_deriv_betaGeodesicMatrix_one`. -/
theorem norm_deriv_betaGeodesicMatrix_one {U : Matrix ι (Fin p) ℝ} {Q : Matrix ι κ ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix κ (Fin p) ℝ}
    (hU : Uᵀ * U = 1) (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * U = 0) (hA : Aᵀ = -A)
    (hunit : ‖A‖ ^ 2 + ‖B‖ ^ 2 = 1) (t : ℝ) :
    ‖deriv (betaGeodesicMatrix U Q A B 1) t‖ = 1 := by
  have hsq := norm_sq_deriv_betaGeodesicMatrix_one B hU hQ hQU hA t
  rw [hunit] at hsq
  nlinarith [norm_nonneg (deriv (betaGeodesicMatrix U Q A B 1) t)]

/-- Ambient curvature identity and upper bound along any $\beta = 1$ Stiefel geodesic:
$\|\gamma_1''(t)\|_F = \|A^\top A + B^\top B\|_F \le \|A\|_F^2 + \|B\|_F^2$. -/
theorem norm_deriv_deriv_betaGeodesicMatrix_one_le {U : Matrix ι (Fin p) ℝ} {Q : Matrix ι κ ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (B : Matrix κ (Fin p) ℝ)
    (hU : Uᵀ * U = 1) (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * U = 0) (hA : Aᵀ = -A) (t : ℝ) :
    ‖deriv (deriv (betaGeodesicMatrix U Q A B 1)) t‖ = ‖Aᵀ * A + Bᵀ * B‖ ∧
      ‖deriv (deriv (betaGeodesicMatrix U Q A B 1)) t‖ ≤ ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  let W := Matrix.fromCols U Q * NormedSpace.exp (t • betaGeodesicGenerator A B 1)
  let C₂ : Matrix (Fin p ⊕ κ) (Fin p) ℝ := Matrix.fromRows (-(Aᵀ * A + Bᵀ * B)) 0
  let E := NormedSpace.exp (((1 - 2 * (1 : ℝ)) * t) • A)
  have hneg : A * A - Bᵀ * B = -(Aᵀ * A + Bᵀ * B) := by
    rw [hA, neg_mul, sub_eq_add_neg, neg_add_rev]
    abel
  have hdd : deriv (deriv (betaGeodesicMatrix U Q A B 1)) t = W * C₂ * E := by
    rw [deriv_deriv_betaGeodesicMatrix]
    simp [W, C₂, E, hneg]
  have hC₂_sq : C₂ᵀ * C₂ = (Aᵀ * A + Bᵀ * B)ᵀ * (Aᵀ * A + Bᵀ * B) := by
    dsimp only [C₂]
    rw [Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows, Matrix.transpose_neg,
      neg_mul_neg, Matrix.transpose_zero, Matrix.mul_zero, add_zero]
  have heq : ‖deriv (deriv (betaGeodesicMatrix U Q A B 1)) t‖ = ‖Aᵀ * A + Bᵀ * B‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hdd, frob_norm_sq_orth_conj (W := W) (C := C₂) (E := E)
        (transpose_frame_exp_mul_self_local B hU hQ hQU hA t)
        (exp_mul_transpose_self_of_skew hA ((1 - 2 * (1 : ℝ)) * t)), hC₂_sq,
      ← frob_norm_sq_eq_trace]
  refine ⟨heq, ?_⟩
  rw [heq]
  let C₁ : Matrix (Fin p ⊕ κ) (Fin p) ℝ := Matrix.fromRows A B
  have hC₁ : C₁ᵀ * C₁ = Aᵀ * A + Bᵀ * B := by
    simp [C₁, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]
  rw [← hC₁]
  refine (norm_transpose_mul_self_le_trace C₁).trans_eq ?_
  rw [hC₁, Matrix.trace_add, ← frob_norm_sq_eq_trace A, ← frob_norm_sq_eq_trace B]

/-- Chord lower bound $2 \sin(L / 2) \le \|\gamma_1(L) - U\|_F$ along any unit-speed Euclidean
($\beta = 1$) Stiefel geodesic segment of length $L \in [0, \pi]$. -/
theorem two_mul_sin_div_two_le_norm_betaGeodesicMatrix_one_sub {U : Matrix ι (Fin p) ℝ}
    {Q : Matrix ι κ ℝ} {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix κ (Fin p) ℝ}
    (hU : Uᵀ * U = 1) (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * U = 0) (hA : Aᵀ = -A)
    (hunit : ‖A‖ ^ 2 + ‖B‖ ^ 2 = 1) {L : ℝ} (hL0 : 0 ≤ L) (hLpi : L ≤ Real.pi) :
    2 * Real.sin (L / 2) ≤ ‖betaGeodesicMatrix U Q A B 1 L - U‖ := by
  let Φ := matrixToEuclideanCLM ι p
  set γM := betaGeodesicMatrix U Q A B 1
  have h1 : ∀ t, HasDerivAt (Φ ∘ γM) (Φ (deriv γM t)) t := fun t ↦
    Φ.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_betaGeodesicMatrix U Q A B 1 t).congr_deriv
      (deriv_betaGeodesicMatrix U Q A B 1 t).symm)
  have h2 : ∀ t, HasDerivAt (fun s ↦ Φ (deriv γM s)) (Φ (deriv (deriv γM) t)) t := fun t ↦
    Φ.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_deriv_betaGeodesicMatrix U Q A B 1 t).congr_deriv
      (deriv_deriv_betaGeodesicMatrix U Q A B 1 t).symm)
  have h := norm_sub_ge_two_mul_sin_div_two_of_unit_speed_curv_le_one hL0 hLpi
    (fun t _ ↦ (h1 t).hasDerivWithinAt) (fun t _ ↦ (h2 t).hasDerivWithinAt)
    (fun t _ ↦ by
      rw [norm_matrixToEuclideanCLM]
      exact norm_deriv_betaGeodesicMatrix_one hU hQ hQU hA hunit t)
    (fun t _ ↦ by
      rw [norm_matrixToEuclideanCLM]
      exact (norm_deriv_deriv_betaGeodesicMatrix_one_le B hU hQ hQU hA t).2.trans_eq hunit)
  rw [Function.comp_apply, Function.comp_apply, ← map_sub, norm_matrixToEuclideanCLM] at h
  simpa only [γM, betaGeodesicMatrix_zero] using h

end BetaOneGeodesics

/-- **Frobenius chord lower bound for Euclidean ($\beta = 1$) Stiefel distance** when
$p < |\iota|$: if $d_1(U, \tilde{U}) \le \pi$, then
$2 \sin(d_1(U, \tilde{U}) / 2) \le \|\tilde{U} - U\|_F$. -/
theorem two_mul_sin_betaDist_one_div_two_le_norm_sub_of_card_gt
    {ι : Type*} [Fintype ι] {p : ℕ} (hp : p < Fintype.card ι)
    {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p}
    (hpi : betaDist ι p 1 zero_lt_one U Ũ ≤ Real.pi) :
    2 * Real.sin (betaDist ι p 1 zero_lt_one U Ũ / 2) ≤ ‖toMatrix Ũ - toMatrix U‖ := by
  classical
  set L := betaDist ι p 1 zero_lt_one U Ũ
  have hL0 : 0 ≤ L := betaDist_nonneg zero_lt_one U Ũ
  rcases eq_or_lt_of_le hL0 with hL_eq | hL_pos
  · rw [← hL_eq]
    simp
  obtain ⟨Q, A, B, hQtQ, hQtU, hA_skew, hexp, hsq⟩ :=
    exists_minimizing_betaGeodesic_of_card_gt hp zero_lt_one U Ũ
  rw [one_mul] at hsq
  set A₁ := L⁻¹ • A
  set B₁ := L⁻¹ • B
  have hA₁_skew : A₁ᵀ = -A₁ := by simp [A₁, Matrix.transpose_smul, hA_skew]
  have hunit : ‖A₁‖ ^ 2 + ‖B₁‖ ^ 2 = 1 := by
    simp only [A₁, B₁, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos), mul_pow]
    rw [← mul_add, hsq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hL_pos.ne')]
  have hscale : betaGeodesicMatrix (toMatrix U) Q A₁ B₁ 1 L =
      betaGeodesicMatrix (toMatrix U) Q A B 1 1 := by
    have hgen : L • betaGeodesicGenerator A₁ B₁ 1 = (1 : ℝ) • betaGeodesicGenerator A B 1 := by
      ext (i | i) (j | j) <;>
        simp [betaGeodesicGenerator_def, A₁, B₁] <;> field_simp [hL_pos.ne']
    have hexp_right : ((1 - 2 * (1 : ℝ)) * L) • A₁ = ((1 - 2 * (1 : ℝ)) * 1) • A := by
      simp only [A₁, smul_smul]
      congr 1
      field_simp [hL_pos.ne']
    rw [betaGeodesicMatrix_def, betaGeodesicMatrix_def, hgen, hexp_right]
  have hchord := two_mul_sin_div_two_le_norm_betaGeodesicMatrix_one_sub
    (transpose_toMatrix_mul_self U) hQtQ hQtU hA₁_skew hunit hL0 hpi
  rwa [hscale, hexp] at hchord

end EuclideanCurvatureAndChord

end Stiefel

end
