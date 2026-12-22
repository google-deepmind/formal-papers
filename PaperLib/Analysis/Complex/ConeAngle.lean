/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import TauCeti.Analysis.Complex.Inner

/-!
# Conical Angle Bounds and Perturbation Estimates in the Complex Plane

This module develops conical sum lower bounds and multiplicative perturbation angle estimates in
$\mathbb{C}$ (identified with $\mathbb{R}^2$ under its real inner product) and supporting real
inner product space geometry lemmas:

1. **Real inner product and geometric perturbation helpers (`InnerProductGeometry`)**:
   * `InnerProductGeometry.inner_nonneg_iff_angle_le_pi_div_two`: $\langle x, y\rangle \ge 0$ if
     and only if $\angle(x, y) \le \pi / 2$.
   * `InnerProductGeometry.angle_le_arcsin_of_norm_sub_lt`: if $\|v - u\| < \|u\|$, then $v \neq 0$
     and $\angle(v, u) \le \arcsin(\|v - u\| / \|u\|)$.
   * `InnerProductGeometry.angle_le_two_arctan_of_add_sub`: if $u \neq 0$, $0 \le \eta < 1$, and
     $\|x\| \le \eta \|u\|$, then $u + x \neq 0$, $u - x \neq 0$, and
     $\angle(u + x, u - x) \le 2\arctan \eta$.
2. **Conical sum lower bounds and multiplicative angle stability (`Complex`)**:
   * `Complex.norm_sum_ge_cos_half_mul_sum_norm` and
     `Complex.norm_sum_fin_ge_cos_half_mul_sum_norm`: for finite families of nonzero complex
     numbers with pairwise angle at most $\theta < 2\pi / 3$,
     $\cos(\theta / 2) \sum |u_i| \le \|\sum u_i\|$.
   * `Complex.ne_zero_and_angle_le_two_arcsin_of_cone` and its `Fin n` specialization:
     nonvanishing and pairwise angle bound $2\arcsin(\eta / \cos(\theta / 2))$ under complex
     multiplicative perturbations $\|1 - \alpha_i\|, \|1 - \beta_i\| \le \eta < \cos(\theta / 2)$.
3. **Right-angle monotonicity and complex perturbation bounds (`Complex`)**:
   * `Complex.norm_sum_le_norm_sum_of_rightAngle` and
     `Complex.sum_sq_mul_norm_sq_le_norm_sum_sq`: real-scalar norm monotonicity and Pythagorean
     lower bound for families with pairwise angles at most $\pi / 2$.
   * `Complex.ne_zero_and_angle_le_two_arctan_of_rightAngle`: nonvanishing and $2\arctan \eta$
     angle bound under real multiplicative perturbations
     $|1 - \alpha_i|, |1 - \beta_i| \le \eta < 1$.
   * `Complex.ne_zero_and_angle_le_two_arctan_add_two_arcsin_of_rightAngle`: nonvanishing and
     $2\arctan \eta + 2\arcsin(\tau / (1 - \eta))$ angle bound under complex perturbations with
     $|1 - \mathrm{Re}\,\alpha_i| \le \eta < 1$ and $|\mathrm{Im}\,\alpha_i| \le \tau < 1 - \eta$.
4. **Sharpness and non-vacuity witnesses**:
   exact equality witnesses for the $\cos(\theta / 2)$, $2\arcsin(\eta / \cos(\theta / 2))$, and
   $2\arctan \eta$ bounds, cube-roots-of-unity sharpness at $\theta = 2\pi / 3$, empty-set and
   $\eta = 1$ boundary failure witnesses, and an explicit non-vacuity witness for the complex
   right-angle perturbation theorem.

## Main declarations

* `Complex.inner_eq_re_mul_star`, `Complex.inner_exp_mul_I`
* `InnerProductGeometry.inner_nonneg_iff_angle_le_pi_div_two`,
  `InnerProductGeometry.angle_le_arcsin_of_norm_sub_lt`,
  `InnerProductGeometry.angle_le_two_arctan_of_add_sub`
* `Complex.norm_sum_ge_cos_half_mul_sum_norm`, `Complex.norm_sum_fin_ge_cos_half_mul_sum_norm`
* `Complex.ne_zero_and_angle_le_two_arcsin_of_cone`,
  `Complex.ne_zero_and_angle_fin_le_two_arcsin_of_cone`
* `Complex.norm_sum_le_norm_sum_of_rightAngle`, `Complex.norm_sum_fin_le_norm_sum_of_rightAngle`
* `Complex.ne_zero_and_angle_le_two_arctan_of_rightAngle`,
  `Complex.ne_zero_and_angle_fin_le_two_arctan_of_rightAngle`
* `Complex.ne_zero_and_angle_le_two_arctan_add_two_arcsin_of_rightAngle`,
  `Complex.ne_zero_and_angle_fin_le_two_arctan_add_two_arcsin_of_rightAngle`

## References

* Alexander Barvinok, *Approximating permanents and hafnians*, arXiv:1601.07518 (2017) (source
  licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Real RealInnerProductSpace

namespace InnerProductGeometry

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- In any real inner product space, `0 ≤ ⟪x, y⟫_ℝ` holds if and only if
`InnerProductGeometry.angle x y ≤ π / 2`. -/
theorem inner_nonneg_iff_angle_le_pi_div_two (x y : V) :
    0 ≤ ⟪x, y⟫_ℝ ↔ angle x y ≤ π / 2 := by
  constructor
  · intro h
    rw [angle, Real.arccos_le_pi_div_two]
    exact div_nonneg h (by positivity)
  · intro h
    rw [← cos_angle_mul_norm_mul_norm]
    have hcos : 0 ≤ Real.cos (angle x y) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [angle_nonneg x y], h⟩
    exact mul_nonneg hcos (by positivity)

/-- If `‖v - u‖ < ‖u‖` in a real inner product space, then `v ≠ 0` and the angle between `v` and
`u` is at most `Real.arcsin (‖v - u‖ / ‖u‖)`. -/
theorem angle_le_arcsin_of_norm_sub_lt {u v : V} (h : ‖v - u‖ < ‖u‖) :
    v ≠ 0 ∧ angle v u ≤ Real.arcsin (‖v - u‖ / ‖u‖) := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp only [sub_zero, norm_zero] at h
    exact (norm_nonneg v).not_gt h
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hv_pos : 0 < ‖v‖ := by
    have htri : ‖u‖ ≤ ‖v - u‖ + ‖v‖ := by
      calc
        ‖u‖ = ‖(u - v) + v‖ := by simp
        _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
        _ = ‖v - u‖ + ‖v‖ := by rw [norm_sub_rev]
    linarith
  have hv0 : v ≠ 0 := norm_pos_iff.mp hv_pos
  have hsq_lt : ‖v - u‖ ^ 2 < ‖u‖ ^ 2 := by nlinarith [norm_nonneg (v - u)]
  have hsub_sq : ‖v - u‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, u⟫_ℝ + ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real]
  have hinner_pos : 0 < ⟪v, u⟫_ℝ := by
    have hvv : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
    linarith
  have hang_lt : angle v u < π / 2 := by
    rw [angle, Real.arccos_lt_pi_div_two]
    exact div_pos hinner_pos (mul_pos hv_pos hu_pos)
  have hsin_nonneg : 0 ≤ Real.sin (angle v u) := sin_angle_nonneg v u
  let t : ℝ := ⟪v, u⟫_ℝ / ‖v‖ ^ 2
  have hv_sq_ne : ‖v‖ ^ 2 ≠ 0 := (sq_pos_of_pos hv_pos).ne'
  have horth : ⟪u - t • v, (t - 1) • v⟫_ℝ = 0 := by
    rw [inner_smul_right, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm]
    dsimp [t]
    field_simp
    ring
  have hdecomp : u - v = (u - t • v) + (t - 1) • v := by
    rw [sub_smul, one_smul]
    abel
  have hproj_le : ‖u - t • v‖ ^ 2 ≤ ‖v - u‖ ^ 2 := by
    have hadd : ‖u - v‖ ^ 2 = ‖u - t • v‖ ^ 2 + ‖(t - 1) • v‖ ^ 2 := by
      rw [hdecomp, sq, sq, sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    rw [norm_sub_rev u v] at hadd
    linarith [sq_nonneg ‖(t - 1) • v‖]
  have hsin_sq : ‖u‖ ^ 2 * Real.sin (angle v u) ^ 2 = ‖u - t • v‖ ^ 2 := by
    have hsin1 : Real.sin (angle v u) ^ 2 = 1 - Real.cos (angle v u) ^ 2 :=
      Real.sin_sq _
    rw [hsin1, cos_angle, norm_sub_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [real_inner_comm v u]
    dsimp [t]
    have hu_sq_ne : ‖u‖ ^ 2 ≠ 0 := (sq_pos_of_pos hu_pos).ne'
    field_simp
    ring
  have hmul_le : Real.sin (angle v u) * ‖u‖ ≤ ‖v - u‖ := by
    have hsq : (Real.sin (angle v u) * ‖u‖) ^ 2 ≤ ‖v - u‖ ^ 2 := by
      calc
        (Real.sin (angle v u) * ‖u‖) ^ 2 = ‖u‖ ^ 2 * Real.sin (angle v u) ^ 2 := by ring
        _ = ‖u - t • v‖ ^ 2 := hsin_sq
        _ ≤ ‖v - u‖ ^ 2 := hproj_le
    nlinarith [mul_nonneg hsin_nonneg hu_pos.le, norm_nonneg (v - u)]
  have hsin_le : Real.sin (angle v u) ≤ ‖v - u‖ / ‖u‖ :=
    (le_div_iff₀ hu_pos).mpr hmul_le
  refine ⟨hv0, ?_⟩
  have hIcc : angle v u ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [angle_nonneg v u, Real.pi_pos], hang_lt.le⟩
  rw [← Real.arcsin_sin' hIcc]
  exact Real.arcsin_le_arcsin hsin_le

/-- If `u ≠ 0`, `0 ≤ η < 1`, and `‖x‖ ≤ η * ‖u‖` in a real inner product space, then
`u + x ≠ 0`, `u - x ≠ 0`, and `InnerProductGeometry.angle (u + x) (u - x) ≤ 2 * Real.arctan η`. -/
theorem angle_le_two_arctan_of_add_sub {u x : V} {η : ℝ} (hu : u ≠ 0) (hη0 : 0 ≤ η)
    (hη1 : η < 1) (hx : ‖x‖ ≤ η * ‖u‖) :
    u + x ≠ 0 ∧ u - x ≠ 0 ∧ angle (u + x) (u - x) ≤ 2 * Real.arctan η := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hx_lt : ‖x‖ < ‖u‖ := hx.trans_lt (by nlinarith)
  have hadd_pos : 0 < ‖u + x‖ := by
    have h1 : ‖u‖ - ‖x‖ ≤ ‖u + x‖ := by
      calc
        ‖u‖ - ‖x‖ = ‖(u + x) - x‖ - ‖x‖ := by simp
        _ ≤ ‖u + x‖ + ‖x‖ - ‖x‖ := by gcongr; exact norm_sub_le _ _
        _ = ‖u + x‖ := by ring
    linarith
  have hsub_pos : 0 < ‖u - x‖ := by
    have h1 : ‖u‖ - ‖x‖ ≤ ‖u - x‖ := by
      calc
        ‖u‖ - ‖x‖ = ‖(u - x) + x‖ - ‖x‖ := by simp
        _ ≤ ‖u - x‖ + ‖x‖ - ‖x‖ := by gcongr; exact norm_add_le _ _
        _ = ‖u - x‖ := by ring
    linarith
  refine ⟨norm_pos_iff.mp hadd_pos, norm_pos_iff.mp hsub_pos, ?_⟩
  have hinner : ⟪u + x, u - x⟫_ℝ = ‖u‖ ^ 2 - ‖x‖ ^ 2 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm x u]
    ring
  have hinner_pos : 0 < ‖u‖ ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hpar : ‖u + x‖ ^ 2 + ‖u - x‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖x‖ ^ 2) := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  have hprod_le : ‖u + x‖ * ‖u - x‖ ≤ ‖u‖ ^ 2 + ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u + x‖ - ‖u - x‖)]
  have hcos_ge1 : (‖u‖ ^ 2 - ‖x‖ ^ 2) / (‖u‖ ^ 2 + ‖x‖ ^ 2) ≤
      Real.cos (angle (u + x) (u - x)) := by
    rw [cos_angle, hinner]
    exact div_le_div_of_nonneg_left hinner_pos.le (mul_pos hadd_pos hsub_pos) hprod_le
  have hx_sq_le : ‖x‖ ^ 2 ≤ η ^ 2 * ‖u‖ ^ 2 := by
    have : ‖x‖ ^ 2 ≤ (η * ‖u‖) ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hx
    linarith [show (η * ‖u‖) ^ 2 = η ^ 2 * ‖u‖ ^ 2 by ring]
  have hcos_ge2 : (1 - η ^ 2) / (1 + η ^ 2) ≤ (‖u‖ ^ 2 - ‖x‖ ^ 2) / (‖u‖ ^ 2 + ‖x‖ ^ 2) := by
    have hden1 : 0 < 1 + η ^ 2 := by positivity
    have hden2 : 0 < ‖u‖ ^ 2 + ‖x‖ ^ 2 := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith [hx_sq_le]
  have hcos_two_arctan : Real.cos (2 * Real.arctan η) = (1 - η ^ 2) / (1 + η ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_sq_arctan]
    have hden : 1 + η ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have harctan_nonneg : 0 ≤ 2 * Real.arctan η :=
    mul_nonneg zero_le_two (Real.arctan_nonneg.mpr hη0)
  have harctan_lt : 2 * Real.arctan η < π / 2 := by
    have h1 : Real.arctan η < Real.arctan 1 := Real.arctan_strictMono hη1
    rw [Real.arctan_one] at h1
    linarith
  have hcos_le : Real.cos (2 * Real.arctan η) ≤ Real.cos (angle (u + x) (u - x)) := by
    linarith [hcos_ge1, hcos_ge2, hcos_two_arctan]
  exact (Real.strictAntiOn_cos.le_iff_ge
    ⟨harctan_nonneg, harctan_lt.le.trans (by linarith [Real.pi_pos])⟩
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩).mp hcos_le

end General

end InnerProductGeometry

namespace Complex

open InnerProductGeometry

/-- The real inner product on `ℂ` equals `(a * star b).re`. -/
theorem inner_eq_re_mul_star (a b : ℂ) : ⟪a, b⟫_ℝ = (a * star b).re := by
  simp only [Complex.inner, star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The real inner product of `exp (φ * I)` and `exp (ψ * I)` is `Real.cos (φ - ψ)`. -/
theorem inner_exp_mul_I (φ ψ : ℝ) :
    ⟪Complex.exp ((φ : ℂ) * Complex.I), Complex.exp ((ψ : ℂ) * Complex.I)⟫_ℝ =
      Real.cos (φ - ψ) := by
  rw [inner_eq_re_mul_star, star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add]
  have h : (φ : ℂ) * Complex.I + (ψ : ℂ) * (-Complex.I) = ((φ - ψ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_re]

/-- For a finite family of nonzero complex numbers whose pairwise angles are at most
`θ < 2 * π / 3`, the norm of the sum is at least `Real.cos (θ / 2)` times the sum of norms. -/
theorem norm_sum_ge_cos_half_mul_sum_norm {ι : Type*} (s : Finset ι) (u : ι → ℂ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 2 * π / 3) (hu : ∀ i ∈ s, u i ≠ 0)
    (hangle : ∀ i ∈ s, ∀ j ∈ s, angle (u i) (u j) ≤ θ) :
    Real.cos (θ / 2) * ∑ i ∈ s, ‖u i‖ ≤ ‖∑ i ∈ s, u i‖ := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨i₀, hi₀⟩ := hne
  have hne : s.Nonempty := ⟨i₀, hi₀⟩
  have hu₀ : u i₀ ≠ 0 := hu i₀ hi₀
  let φ : ι → ℝ := fun i ↦ (u i / u i₀).arg
  have hφ_abs : ∀ i ∈ s, |φ i| ≤ θ := by
    intro i hi
    have hdiv : angle (u i) (u i₀) = |φ i| := angle_eq_abs_arg (hu i hi) hu₀
    rw [← hdiv]
    exact hangle i hi i₀ hi₀
  let m : ℝ := s.inf' hne φ
  let M : ℝ := s.sup' hne φ
  obtain ⟨im, him, hm_eq⟩ := s.exists_mem_eq_inf' hne φ
  obtain ⟨iM, hiM, hM_eq⟩ := s.exists_mem_eq_sup' hne φ
  change m = φ im at hm_eq
  change M = φ iM at hM_eq
  have hm_le_M : m ≤ M := (Finset.inf'_le φ him).trans (Finset.le_sup' φ him)
  have hm_ge : -θ ≤ m := by
    rw [hm_eq]
    exact (abs_le.mp (hφ_abs im him)).1
  have hM_le : M ≤ θ := by
    rw [hM_eq]
    exact (abs_le.mp (hφ_abs iM hiM)).2
  have hdiff_nonneg : 0 ≤ M - m := sub_nonneg.mpr hm_le_M
  have hdiff_lt_four_pi_div_three : M - m < 4 * π / 3 := by linarith
  have hangle_Mm : angle (u iM) (u im) = |toIocMod Real.two_pi_pos (-π) (M - m)| := by
    have hdiv_M : u iM / u i₀ =
        ‖u iM / u i₀‖ • Complex.exp ((M : ℂ) * Complex.I) := by
      rw [Complex.real_smul, hM_eq]
      exact (Complex.norm_mul_exp_arg_mul_I (u iM / u i₀)).symm
    have hdiv_m : u im / u i₀ =
        ‖u im / u i₀‖ • Complex.exp ((m : ℂ) * Complex.I) := by
      rw [Complex.real_smul, hm_eq]
      exact (Complex.norm_mul_exp_arg_mul_I (u im / u i₀)).symm
    have hpos_M : 0 < ‖u iM / u i₀‖ := norm_pos_iff.mpr (div_ne_zero (hu iM hiM) hu₀)
    have hpos_m : 0 < ‖u im / u i₀‖ := norm_pos_iff.mpr (div_ne_zero (hu im him) hu₀)
    calc
      angle (u iM) (u im) = angle (u iM * (u i₀)⁻¹) (u im * (u i₀)⁻¹) :=
        (angle_mul_right (inv_ne_zero hu₀) (u iM) (u im)).symm
      _ = angle (u iM / u i₀) (u im / u i₀) := by simp only [div_eq_mul_inv]
      _ = angle (‖u iM / u i₀‖ • Complex.exp ((M : ℂ) * Complex.I))
            (‖u im / u i₀‖ • Complex.exp ((m : ℂ) * Complex.I)) := by
        conv_lhs => rw [hdiv_M, hdiv_m]
      _ = angle (Complex.exp ((M : ℂ) * Complex.I)) (Complex.exp ((m : ℂ) * Complex.I)) := by
        rw [angle_smul_left_of_pos _ _ hpos_M, angle_smul_right_of_pos _ _ hpos_m]
      _ = |toIocMod Real.two_pi_pos (-π) (M - m)| := angle_exp_exp M m
  have hdiff_le : M - m ≤ θ := by
    by_cases hpi : M - m ≤ π
    · have hmem : M - m ∈ Set.Ioc (-π) (-π + 2 * π) :=
        ⟨by linarith [Real.pi_pos], by linarith⟩
      have hmod : toIocMod Real.two_pi_pos (-π) (M - m) = M - m :=
        (toIocMod_eq_self Real.two_pi_pos).mpr hmem
      have hbd : |M - m| ≤ θ := by
        rw [← hmod, ← hangle_Mm]
        exact hangle iM hiM im him
      rwa [abs_of_nonneg hdiff_nonneg] at hbd
    · push Not at hpi
      have hmem : (M - m) - 2 * π ∈ Set.Ioc (-π) (-π + 2 * π) :=
        ⟨by linarith, by linarith [Real.pi_pos]⟩
      have hmod : toIocMod Real.two_pi_pos (-π) (M - m) = (M - m) - 2 * π := by
        calc
          toIocMod Real.two_pi_pos (-π) (M - m)
              = toIocMod Real.two_pi_pos (-π) ((M - m) - 2 * π) :=
                (toIocMod_sub Real.two_pi_pos (-π) (M - m)).symm
          _ = (M - m) - 2 * π := (toIocMod_eq_self Real.two_pi_pos).mpr hmem
      have hbd : |(M - m) - 2 * π| ≤ θ := by
        rw [← hmod, ← hangle_Mm]
        exact hangle iM hiM im him
      have hneg : (M - m) - 2 * π < 0 := by linarith [Real.pi_pos]
      rw [abs_of_neg hneg] at hbd
      linarith
  let μ : ℝ := (m + M) / 2
  let ζ₀ : ℂ := u i₀ / (‖u i₀‖ : ℂ)
  have hζ₀ : ‖ζ₀‖ = 1 := by
    dsimp [ζ₀]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hu₀)]
  let b : ℂ := ζ₀ * Complex.exp ((μ : ℂ) * Complex.I)
  have hb : ‖b‖ = 1 := by
    dsimp [b]
    rw [norm_mul, hζ₀, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hterm : ∀ i ∈ s, Real.cos (θ / 2) * ‖u i‖ ≤ ⟪u i, b⟫_ℝ := by
    intro i hi
    have hui_eq : u i = ζ₀ * (‖u i‖ • Complex.exp ((φ i : ℂ) * Complex.I)) := by
      have hmul : (‖u i / u i₀‖ : ℂ) * Complex.exp ((φ i : ℂ) * Complex.I) = u i / u i₀ :=
        Complex.norm_mul_exp_arg_mul_I (u i / u i₀)
      have hnorm_div : (‖u i / u i₀‖ : ℂ) = (‖u i‖ : ℂ) / (‖u i₀‖ : ℂ) := by
        rw [norm_div]
        push_cast
        rfl
      rw [hnorm_div] at hmul
      calc
        u i = u i₀ * (u i / u i₀) := by field_simp
        _ = u i₀ * (((‖u i‖ : ℂ) / (‖u i₀‖ : ℂ)) * Complex.exp ((φ i : ℂ) * Complex.I)) := by
          rw [hmul]
        _ = (u i₀ / (‖u i₀‖ : ℂ)) * ((‖u i‖ : ℂ) * Complex.exp ((φ i : ℂ) * Complex.I)) := by
          ring
        _ = ζ₀ * (‖u i‖ • Complex.exp ((φ i : ℂ) * Complex.I)) := by
          rw [Complex.real_smul]
    have hinner_ui : ⟪u i, b⟫_ℝ = ‖u i‖ * Real.cos (φ i - μ) := by
      calc
        ⟪u i, b⟫_ℝ
            = ⟪ζ₀ * (‖u i‖ • Complex.exp ((φ i : ℂ) * Complex.I)),
                ζ₀ * Complex.exp ((μ : ℂ) * Complex.I)⟫_ℝ := by
          conv_lhs => rw [hui_eq]
        _ = ⟪‖u i‖ • Complex.exp ((φ i : ℂ) * Complex.I),
              Complex.exp ((μ : ℂ) * Complex.I)⟫_ℝ :=
          Complex.inner_mul_mul_of_norm_eq_one hζ₀ _ _
        _ = ‖u i‖ * ⟪Complex.exp ((φ i : ℂ) * Complex.I),
              Complex.exp ((μ : ℂ) * Complex.I)⟫_ℝ := real_inner_smul_left _ _ _
        _ = ‖u i‖ * Real.cos (φ i - μ) := by rw [inner_exp_mul_I]
    have hφ_diff : |φ i - μ| ≤ θ / 2 := by
      have hm_le : m ≤ φ i := Finset.inf'_le φ hi
      have hle_M : φ i ≤ M := Finset.le_sup' φ hi
      exact abs_le.mpr ⟨by dsimp [μ]; linarith, by dsimp [μ]; linarith⟩
    have hcos_le : Real.cos (θ / 2) ≤ Real.cos (φ i - μ) := by
      rw [← Real.cos_abs (φ i - μ)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]) hφ_diff
    rw [hinner_ui]
    calc
      Real.cos (θ / 2) * ‖u i‖ = ‖u i‖ * Real.cos (θ / 2) := mul_comm _ _
      _ ≤ ‖u i‖ * Real.cos (φ i - μ) := mul_le_mul_of_nonneg_left hcos_le (norm_nonneg _)
  calc
    Real.cos (θ / 2) * ∑ i ∈ s, ‖u i‖
        = ∑ i ∈ s, Real.cos (θ / 2) * ‖u i‖ := Finset.mul_sum s _ _
    _ ≤ ∑ i ∈ s, ⟪u i, b⟫_ℝ := Finset.sum_le_sum hterm
    _ = ⟪∑ i ∈ s, u i, b⟫_ℝ := (sum_inner s u b).symm
    _ ≤ ‖∑ i ∈ s, u i‖ * ‖b‖ := real_inner_le_norm _ _
    _ = ‖∑ i ∈ s, u i‖ := by rw [hb, mul_one]

/-- `Fin n` specialization of `Complex.norm_sum_ge_cos_half_mul_sum_norm`. -/
theorem norm_sum_fin_ge_cos_half_mul_sum_norm {n : ℕ} (u : Fin n → ℂ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ < 2 * π / 3) (hu : ∀ i : Fin n, u i ≠ 0)
    (hangle : ∀ i j : Fin n, angle (u i) (u j) ≤ θ) :
    Real.cos (θ / 2) * ∑ i : Fin n, ‖u i‖ ≤ ‖∑ i : Fin n, u i‖ :=
  norm_sum_ge_cos_half_mul_sum_norm Finset.univ u hθ0 hθ (fun i _ ↦ hu i)
    (fun i _ j _ ↦ hangle i j)

/-- For a nonempty finite family of nonzero complex numbers with pairwise angle at most
`θ < 2 * π / 3` and complex multiplicative perturbations `‖1 - α i‖ ≤ η` and `‖1 - β i‖ ≤ η`
with `0 ≤ η < Real.cos (θ / 2)`, both perturbed sums are nonzero and the angle between them is at
most `2 * Real.arcsin (η / Real.cos (θ / 2))`. -/
theorem ne_zero_and_angle_le_two_arcsin_of_cone {ι : Type*} {s : Finset ι}
    (hne : s.Nonempty) (u α β : ι → ℂ) {θ η : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 2 * π / 3)
    (hη0 : 0 ≤ η) (hη : η < Real.cos (θ / 2)) (hu : ∀ i ∈ s, u i ≠ 0)
    (hangle : ∀ i ∈ s, ∀ j ∈ s, angle (u i) (u j) ≤ θ)
    (hα : ∀ i ∈ s, ‖1 - α i‖ ≤ η) (hβ : ∀ i ∈ s, ‖1 - β i‖ ≤ η) :
    (∑ i ∈ s, α i * u i) ≠ 0 ∧ (∑ i ∈ s, β i * u i) ≠ 0 ∧
      angle (∑ i ∈ s, α i * u i) (∑ i ∈ s, β i * u i) ≤
        2 * Real.arcsin (η / Real.cos (θ / 2)) := by
  let U : ℂ := ∑ i ∈ s, u i
  let V : ℂ := ∑ i ∈ s, α i * u i
  let W : ℂ := ∑ i ∈ s, β i * u i
  let S : ℝ := ∑ i ∈ s, ‖u i‖
  obtain ⟨i₀, hi₀⟩ := hne
  have hS_pos : 0 < S := by
    have h1 : 0 < ‖u i₀‖ := norm_pos_iff.mpr (hu i₀ hi₀)
    have h2 : ‖u i₀‖ ≤ S :=
      Finset.single_le_sum (fun i _ ↦ norm_nonneg (u i)) hi₀
    linarith
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hU_lb : Real.cos (θ / 2) * S ≤ ‖U‖ :=
    norm_sum_ge_cos_half_mul_sum_norm s u hθ0 hθ hu hangle
  have hVU_le : ‖V - U‖ ≤ η * S := by
    have hsub : V - U = ∑ i ∈ s, (α i - 1) * u i := by
      dsimp [V, U]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsub]
    calc
      ‖∑ i ∈ s, (α i - 1) * u i‖ ≤ ∑ i ∈ s, ‖(α i - 1) * u i‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, ‖1 - α i‖ * ‖u i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, norm_sub_rev]
      _ ≤ ∑ i ∈ s, η * ‖u i‖ :=
        Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_right (hα i hi) (norm_nonneg _)
      _ = η * S := (Finset.mul_sum s _ _).symm
  have hWU_le : ‖W - U‖ ≤ η * S := by
    have hsub : W - U = ∑ i ∈ s, (β i - 1) * u i := by
      dsimp [W, U]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsub]
    calc
      ‖∑ i ∈ s, (β i - 1) * u i‖ ≤ ∑ i ∈ s, ‖(β i - 1) * u i‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, ‖1 - β i‖ * ‖u i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, norm_sub_rev]
      _ ≤ ∑ i ∈ s, η * ‖u i‖ :=
        Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_right (hβ i hi) (norm_nonneg _)
      _ = η * S := (Finset.mul_sum s _ _).symm
  have hVU_lt : ‖V - U‖ < ‖U‖ :=
    hVU_le.trans_lt ((mul_lt_mul_of_pos_right hη hS_pos).trans_le hU_lb)
  have hWU_lt : ‖W - U‖ < ‖U‖ :=
    hWU_le.trans_lt ((mul_lt_mul_of_pos_right hη hS_pos).trans_le hU_lb)
  obtain ⟨hV_ne, hVU_ang⟩ := angle_le_arcsin_of_norm_sub_lt hVU_lt
  obtain ⟨hW_ne, hWU_ang⟩ := angle_le_arcsin_of_norm_sub_lt hWU_lt
  have hVU_ratio : ‖V - U‖ / ‖U‖ ≤ η / Real.cos (θ / 2) := by
    calc
      ‖V - U‖ / ‖U‖ ≤ (η * S) / (Real.cos (θ / 2) * S) :=
        div_le_div₀ (mul_nonneg hη0 hS_pos.le) hVU_le (mul_pos hcos_pos hS_pos) hU_lb
      _ = η / Real.cos (θ / 2) := mul_div_mul_right η (Real.cos (θ / 2)) hS_pos.ne'
  have hWU_ratio : ‖W - U‖ / ‖U‖ ≤ η / Real.cos (θ / 2) := by
    calc
      ‖W - U‖ / ‖U‖ ≤ (η * S) / (Real.cos (θ / 2) * S) :=
        div_le_div₀ (mul_nonneg hη0 hS_pos.le) hWU_le (mul_pos hcos_pos hS_pos) hU_lb
      _ = η / Real.cos (θ / 2) := mul_div_mul_right η (Real.cos (θ / 2)) hS_pos.ne'
  have hVU_arcsin : angle V U ≤ Real.arcsin (η / Real.cos (θ / 2)) :=
    hVU_ang.trans (Real.arcsin_le_arcsin hVU_ratio)
  have hWU_arcsin : angle U W ≤ Real.arcsin (η / Real.cos (θ / 2)) := by
    rw [angle_comm]
    exact hWU_ang.trans (Real.arcsin_le_arcsin hWU_ratio)
  refine ⟨hV_ne, hW_ne, ?_⟩
  calc
    angle V W ≤ angle V U + angle U W := angle_le_angle_add_angle V U W
    _ ≤ Real.arcsin (η / Real.cos (θ / 2)) + Real.arcsin (η / Real.cos (θ / 2)) :=
      add_le_add hVU_arcsin hWU_arcsin
    _ = 2 * Real.arcsin (η / Real.cos (θ / 2)) := (two_mul _).symm

/-- `Fin n` specialization of `Complex.ne_zero_and_angle_le_two_arcsin_of_cone`. -/
theorem ne_zero_and_angle_fin_le_two_arcsin_of_cone {n : ℕ} [NeZero n]
    (u α β : Fin n → ℂ) {θ η : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 2 * π / 3)
    (hη0 : 0 ≤ η) (hη : η < Real.cos (θ / 2)) (hu : ∀ i : Fin n, u i ≠ 0)
    (hangle : ∀ i j : Fin n, angle (u i) (u j) ≤ θ)
    (hα : ∀ i : Fin n, ‖1 - α i‖ ≤ η) (hβ : ∀ i : Fin n, ‖1 - β i‖ ≤ η) :
    (∑ i : Fin n, α i * u i) ≠ 0 ∧ (∑ i : Fin n, β i * u i) ≠ 0 ∧
      angle (∑ i : Fin n, α i * u i) (∑ i : Fin n, β i * u i) ≤
        2 * Real.arcsin (η / Real.cos (θ / 2)) :=
  ne_zero_and_angle_le_two_arcsin_of_cone Finset.univ_nonempty u α β hθ0 hθ hη0 hη
    (fun i _ ↦ hu i) (fun i _ j _ ↦ hangle i j) (fun i _ ↦ hα i) (fun i _ ↦ hβ i)

private lemma norm_sum_ofReal_mul_sq {ι : Type*} (s : Finset ι) (u : ι → ℂ) (c : ι → ℝ) :
    ‖∑ i ∈ s, (c i : ℂ) * u i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (c i * c j) * ⟪u i, u j⟫_ℝ := by
  have hsmul : (∑ i ∈ s, (c i : ℂ) * u i) = ∑ i ∈ s, c i • u i :=
    Finset.sum_congr rfl fun i _ ↦ Complex.real_smul.symm
  rw [hsmul, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- For a finite family of complex numbers with pairwise angles at most `π / 2` and nonnegative real
weights `c i`, the squared norm of `∑ i ∈ s, (c i : ℂ) * u i` dominates
`∑ i ∈ s, c i ^ 2 * ‖u i‖ ^ 2`. -/
theorem sum_sq_mul_norm_sq_le_norm_sum_sq {ι : Type*} (s : Finset ι) (u : ι → ℂ)
    (c : ι → ℝ) (hangle : ∀ i ∈ s, ∀ j ∈ s, angle (u i) (u j) ≤ π / 2)
    (hc : ∀ i ∈ s, 0 ≤ c i) :
    ∑ i ∈ s, c i ^ 2 * ‖u i‖ ^ 2 ≤ ‖∑ i ∈ s, (c i : ℂ) * u i‖ ^ 2 := by
  rw [norm_sum_ofReal_mul_sq]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hdiag : c i ^ 2 * ‖u i‖ ^ 2 = (c i * c i) * ⟪u i, u i⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, sq]
  rw [hdiag]
  refine Finset.single_le_sum (f := fun j ↦ (c i * c j) * ⟪u i, u j⟫_ℝ) (fun j hj ↦ ?_) hi
  have hij : 0 ≤ ⟪u i, u j⟫_ℝ :=
    (inner_nonneg_iff_angle_le_pi_div_two (u i) (u j)).mpr (hangle i hi j hj)
  exact mul_nonneg (mul_nonneg (hc i hi) (hc j hj)) hij

/-- For a finite family of complex numbers with pairwise angles at most `π / 2` and real weights
satisfying `0 ≤ α i` and `|β i| ≤ α i`, we have
`‖∑ i ∈ s, (β i : ℂ) * u i‖ ≤ ‖∑ i ∈ s, (α i : ℂ) * u i‖`. -/
theorem norm_sum_le_norm_sum_of_rightAngle {ι : Type*} (s : Finset ι) (u : ι → ℂ)
    (α β : ι → ℝ) (hangle : ∀ i ∈ s, ∀ j ∈ s, angle (u i) (u j) ≤ π / 2)
    (hα : ∀ i ∈ s, 0 ≤ α i) (hβ : ∀ i ∈ s, |β i| ≤ α i) :
    ‖∑ i ∈ s, (β i : ℂ) * u i‖ ≤ ‖∑ i ∈ s, (α i : ℂ) * u i‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sum_ofReal_mul_sq, norm_sum_ofReal_mul_sq]
  refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
  have hij : 0 ≤ ⟪u i, u j⟫_ℝ :=
    (inner_nonneg_iff_angle_le_pi_div_two (u i) (u j)).mpr (hangle i hi j hj)
  have hcoef : β i * β j ≤ α i * α j := by
    calc
      β i * β j ≤ |β i * β j| := le_abs_self _
      _ = |β i| * |β j| := abs_mul _ _
      _ ≤ α i * α j := mul_le_mul (hβ i hi) (hβ j hj) (abs_nonneg _) (hα i hi)
  exact mul_le_mul_of_nonneg_right hcoef hij

/-- `Fin n` specialization of `Complex.norm_sum_le_norm_sum_of_rightAngle`. -/
theorem norm_sum_fin_le_norm_sum_of_rightAngle {n : ℕ} (u : Fin n → ℂ) (α β : Fin n → ℝ)
    (hangle : ∀ i j : Fin n, angle (u i) (u j) ≤ π / 2)
    (hα : ∀ i : Fin n, 0 ≤ α i) (hβ : ∀ i : Fin n, |β i| ≤ α i) :
    ‖∑ i : Fin n, (β i : ℂ) * u i‖ ≤ ‖∑ i : Fin n, (α i : ℂ) * u i‖ :=
  norm_sum_le_norm_sum_of_rightAngle Finset.univ u α β (fun i _ j _ ↦ hangle i j)
    (fun i _ ↦ hα i) (fun i _ ↦ hβ i)

/-- For a nonempty finite family of nonzero complex numbers with pairwise angles at most `π / 2`
and real multipliers satisfying `|1 - α i| ≤ η` and `|1 - β i| ≤ η` for `0 ≤ η < 1`, both
weighted sums are nonzero and the angle between them is at most `2 * Real.arctan η`. -/
theorem ne_zero_and_angle_le_two_arctan_of_rightAngle {ι : Type*} {s : Finset ι}
    (hne : s.Nonempty) (u : ι → ℂ) (α β : ι → ℝ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hu : ∀ i ∈ s, u i ≠ 0) (hangle : ∀ i ∈ s, ∀ j ∈ s, angle (u i) (u j) ≤ π / 2)
    (hα : ∀ i ∈ s, |1 - α i| ≤ η) (hβ : ∀ i ∈ s, |1 - β i| ≤ η) :
    (∑ i ∈ s, (α i : ℂ) * u i) ≠ 0 ∧ (∑ i ∈ s, (β i : ℂ) * u i) ≠ 0 ∧
      angle (∑ i ∈ s, (α i : ℂ) * u i) (∑ i ∈ s, (β i : ℂ) * u i) ≤
        2 * Real.arctan η := by
  let mid : ι → ℝ := fun i ↦ (α i + β i) / 2
  let diff : ι → ℝ := fun i ↦ (α i - β i) / 2
  let U : ℂ := ∑ i ∈ s, (mid i : ℂ) * u i
  let X : ℂ := ∑ i ∈ s, (diff i : ℂ) * u i
  have hadd : U + X = ∑ i ∈ s, (α i : ℂ) * u i := by
    dsimp [U, X, mid, diff]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  have hsub : U - X = ∑ i ∈ s, (β i : ℂ) * u i := by
    dsimp [U, X, mid, diff]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  have hmid_pos : ∀ i ∈ s, 0 < mid i := by
    intro i hi
    have hα_lo : 1 - η ≤ α i := by linarith [(abs_le.mp (hα i hi)).2]
    have hβ_lo : 1 - η ≤ β i := by linarith [(abs_le.mp (hβ i hi)).2]
    dsimp [mid]
    linarith
  have hU_ne : U ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hne
    have hdiag_pos : 0 < mid i₀ ^ 2 * ‖u i₀‖ ^ 2 :=
      mul_pos (sq_pos_of_pos (hmid_pos i₀ hi₀))
        (sq_pos_of_pos (norm_pos_iff.mpr (hu i₀ hi₀)))
    have hsum_le : mid i₀ ^ 2 * ‖u i₀‖ ^ 2 ≤ ∑ i ∈ s, mid i ^ 2 * ‖u i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i ↦ mid i ^ 2 * ‖u i‖ ^ 2)
        (fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hi₀
    have hsq_pos : 0 < ‖U‖ ^ 2 :=
      lt_of_lt_of_le (hdiag_pos.trans_le hsum_le)
        (sum_sq_mul_norm_sq_le_norm_sum_sq s u mid hangle
          (fun i hi ↦ (hmid_pos i hi).le))
    exact norm_ne_zero_iff.mp (sq_pos_iff.mp hsq_pos)
  have hdiff_le : ∀ i ∈ s, |diff i| ≤ η * mid i := by
    intro i hi
    have hα_bd := abs_le.mp (hα i hi)
    have hβ_bd := abs_le.mp (hβ i hi)
    have hα_lo : 1 - η ≤ α i := by linarith [hα_bd.2]
    have hα_hi : α i ≤ 1 + η := by linarith [hα_bd.1]
    have hβ_lo : 1 - η ≤ β i := by linarith [hβ_bd.2]
    have hβ_hi : β i ≤ 1 + η := by linarith [hβ_bd.1]
    have h1 : α i - β i ≤ η * (α i + β i) := by
      have hnonneg : 0 ≤ β i * (1 + η) - α i * (1 - η) := by
        nlinarith [mul_le_mul_of_nonneg_right hβ_lo (by linarith : 0 ≤ 1 + η),
          mul_le_mul_of_nonneg_right hα_hi (by linarith : 0 ≤ 1 - η)]
      linarith
    have h2 : β i - α i ≤ η * (α i + β i) := by
      have hnonneg : 0 ≤ α i * (1 + η) - β i * (1 - η) := by
        nlinarith [mul_le_mul_of_nonneg_right hα_lo (by linarith : 0 ≤ 1 + η),
          mul_le_mul_of_nonneg_right hβ_hi (by linarith : 0 ≤ 1 - η)]
      linarith
    dsimp [diff, mid]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hX_le : ‖X‖ ≤ η * ‖U‖ := by
    have hmono := norm_sum_le_norm_sum_of_rightAngle s u (fun i ↦ η * mid i) diff hangle
      (fun i hi ↦ mul_nonneg hη0 (hmid_pos i hi).le) hdiff_le
    have hscale : ∑ i ∈ s, ((η * mid i : ℝ) : ℂ) * u i = (η : ℂ) * U := by
      dsimp [U]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη0] at hmono
    exact hmono
  have hres := angle_le_two_arctan_of_add_sub hU_ne hη0 hη1 hX_le
  rwa [hadd, hsub] at hres

/-- `Fin n` specialization of `Complex.ne_zero_and_angle_le_two_arctan_of_rightAngle`. -/
theorem ne_zero_and_angle_fin_le_two_arctan_of_rightAngle {n : ℕ} [NeZero n]
    (u : Fin n → ℂ) (α β : Fin n → ℝ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hu : ∀ i : Fin n, u i ≠ 0) (hangle : ∀ i j : Fin n, angle (u i) (u j) ≤ π / 2)
    (hα : ∀ i : Fin n, |1 - α i| ≤ η) (hβ : ∀ i : Fin n, |1 - β i| ≤ η) :
    (∑ i : Fin n, (α i : ℂ) * u i) ≠ 0 ∧ (∑ i : Fin n, (β i : ℂ) * u i) ≠ 0 ∧
      angle (∑ i : Fin n, (α i : ℂ) * u i) (∑ i : Fin n, (β i : ℂ) * u i) ≤
        2 * Real.arctan η :=
  ne_zero_and_angle_le_two_arctan_of_rightAngle Finset.univ_nonempty u α β hη0 hη1
    (fun i _ ↦ hu i) (fun i _ j _ ↦ hangle i j) (fun i _ ↦ hα i) (fun i _ ↦ hβ i)

/-- For a nonempty finite family of nonzero complex numbers with pairwise angles at most `π / 2`
and complex multipliers satisfying `|1 - (α i).re| ≤ η`, `|1 - (β i).re| ≤ η`, `|(α i).im| ≤ τ`,
and `|(β i).im| ≤ τ` with `0 ≤ η < 1` and `0 ≤ τ < 1 - η`, both weighted sums are nonzero and
the angle between them is at most `2 * Real.arctan η + 2 * Real.arcsin (τ / (1 - η))`. -/
theorem ne_zero_and_angle_le_two_arctan_add_two_arcsin_of_rightAngle {ι : Type*}
    {s : Finset ι} (hne : s.Nonempty) (u α β : ι → ℂ) {η τ : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η < 1) (hτ0 : 0 ≤ τ) (hτ : τ < 1 - η) (hu : ∀ i ∈ s, u i ≠ 0)
    (hangle : ∀ i ∈ s, ∀ j ∈ s, angle (u i) (u j) ≤ π / 2)
    (hα_re : ∀ i ∈ s, |1 - (α i).re| ≤ η) (hβ_re : ∀ i ∈ s, |1 - (β i).re| ≤ η)
    (hα_im : ∀ i ∈ s, |(α i).im| ≤ τ) (hβ_im : ∀ i ∈ s, |(β i).im| ≤ τ) :
    (∑ i ∈ s, α i * u i) ≠ 0 ∧ (∑ i ∈ s, β i * u i) ≠ 0 ∧
      angle (∑ i ∈ s, α i * u i) (∑ i ∈ s, β i * u i) ≤
        2 * Real.arctan η + 2 * Real.arcsin (τ / (1 - η)) := by
  let v : ℂ := ∑ i ∈ s, α i * u i
  let w : ℂ := ∑ i ∈ s, β i * u i
  let v' : ℂ := ∑ i ∈ s, ((α i).re : ℂ) * u i
  let v'' : ℂ := ∑ i ∈ s, ((α i).im : ℂ) * u i
  let w' : ℂ := ∑ i ∈ s, ((β i).re : ℂ) * u i
  let w'' : ℂ := ∑ i ∈ s, ((β i).im : ℂ) * u i
  have hv_split : v = v' + Complex.I * v'' := by
    dsimp [v, v', v'']
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    nth_rw 1 [← Complex.re_add_im (α i)]
    ring
  have hw_split : w = w' + Complex.I * w'' := by
    dsimp [w, w', w'']
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    nth_rw 1 [← Complex.re_add_im (β i)]
    ring
  obtain ⟨hv'_ne, hw'_ne, hang_real⟩ := ne_zero_and_angle_le_two_arctan_of_rightAngle hne u
    (fun i ↦ (α i).re) (fun i ↦ (β i).re) hη0 hη1 hu hangle hα_re hβ_re
  let c : ℝ := τ / (1 - η)
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hc0 : 0 ≤ c := div_nonneg hτ0 h1η.le
  have hc1 : c < 1 := (div_lt_one h1η).mpr hτ
  have hv''_le : ‖v''‖ ≤ c * ‖v'‖ := by
    have hre_pos : ∀ i ∈ s, 0 ≤ c * (α i).re := by
      intro i hi
      have hre_lo : 1 - η ≤ (α i).re := by linarith [(abs_le.mp (hα_re i hi)).2]
      exact mul_nonneg hc0 (h1η.le.trans hre_lo)
    have him_le : ∀ i ∈ s, |(α i).im| ≤ c * (α i).re := by
      intro i hi
      have hre_lo : 1 - η ≤ (α i).re := by linarith [(abs_le.mp (hα_re i hi)).2]
      calc
        |(α i).im| ≤ τ := hα_im i hi
        _ = c * (1 - η) := by dsimp [c]; field_simp
        _ ≤ c * (α i).re := mul_le_mul_of_nonneg_left hre_lo hc0
    have hmono := norm_sum_le_norm_sum_of_rightAngle s u
      (fun i ↦ c * (α i).re) (fun i ↦ (α i).im) hangle hre_pos him_le
    have hscale : ∑ i ∈ s, ((c * (α i).re : ℝ) : ℂ) * u i = (c : ℂ) * v' := by
      dsimp [v']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0] at hmono
    exact hmono
  have hw''_le : ‖w''‖ ≤ c * ‖w'‖ := by
    have hre_pos : ∀ i ∈ s, 0 ≤ c * (β i).re := by
      intro i hi
      have hre_lo : 1 - η ≤ (β i).re := by linarith [(abs_le.mp (hβ_re i hi)).2]
      exact mul_nonneg hc0 (h1η.le.trans hre_lo)
    have him_le : ∀ i ∈ s, |(β i).im| ≤ c * (β i).re := by
      intro i hi
      have hre_lo : 1 - η ≤ (β i).re := by linarith [(abs_le.mp (hβ_re i hi)).2]
      calc
        |(β i).im| ≤ τ := hβ_im i hi
        _ = c * (1 - η) := by dsimp [c]; field_simp
        _ ≤ c * (β i).re := mul_le_mul_of_nonneg_left hre_lo hc0
    have hmono := norm_sum_le_norm_sum_of_rightAngle s u
      (fun i ↦ c * (β i).re) (fun i ↦ (β i).im) hangle hre_pos him_le
    have hscale : ∑ i ∈ s, ((c * (β i).re : ℝ) : ℂ) * u i = (c : ℂ) * w' := by
      dsimp [w']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0] at hmono
    exact hmono
  have hv'_pos : 0 < ‖v'‖ := norm_pos_iff.mpr hv'_ne
  have hw'_pos : 0 < ‖w'‖ := norm_pos_iff.mpr hw'_ne
  have hvv'_norm : ‖v - v'‖ = ‖v''‖ := by
    rw [hv_split, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul]
  have hww'_norm : ‖w - w'‖ = ‖w''‖ := by
    rw [hw_split, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul]
  have hvv'_lt : ‖v - v'‖ < ‖v'‖ := by
    rw [hvv'_norm]
    exact hv''_le.trans_lt (by nlinarith)
  have hww'_lt : ‖w - w'‖ < ‖w'‖ := by
    rw [hww'_norm]
    exact hw''_le.trans_lt (by nlinarith)
  obtain ⟨hv_ne, hvv'_ang⟩ := angle_le_arcsin_of_norm_sub_lt hvv'_lt
  obtain ⟨hw_ne, hww'_ang⟩ := angle_le_arcsin_of_norm_sub_lt hww'_lt
  have hvv'_arcsin : angle v v' ≤ Real.arcsin c := by
    refine hvv'_ang.trans (Real.arcsin_le_arcsin ?_)
    rw [hvv'_norm]
    exact (div_le_iff₀ hv'_pos).mpr hv''_le
  have hww'_arcsin : angle w' w ≤ Real.arcsin c := by
    rw [angle_comm]
    refine hww'_ang.trans (Real.arcsin_le_arcsin ?_)
    rw [hww'_norm]
    exact (div_le_iff₀ hw'_pos).mpr hw''_le
  refine ⟨hv_ne, hw_ne, ?_⟩
  have htri1 := angle_le_angle_add_angle v v' w
  have htri2 := angle_le_angle_add_angle v' w' w
  dsimp [c] at hvv'_arcsin hww'_arcsin
  linarith

/-- `Fin n` specialization of
`Complex.ne_zero_and_angle_le_two_arctan_add_two_arcsin_of_rightAngle`. -/
theorem ne_zero_and_angle_fin_le_two_arctan_add_two_arcsin_of_rightAngle {n : ℕ} [NeZero n]
    (u α β : Fin n → ℂ) {η τ : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (hτ0 : 0 ≤ τ)
    (hτ : τ < 1 - η) (hu : ∀ i : Fin n, u i ≠ 0)
    (hangle : ∀ i j : Fin n, angle (u i) (u j) ≤ π / 2)
    (hα_re : ∀ i : Fin n, |1 - (α i).re| ≤ η) (hβ_re : ∀ i : Fin n, |1 - (β i).re| ≤ η)
    (hα_im : ∀ i : Fin n, |(α i).im| ≤ τ) (hβ_im : ∀ i : Fin n, |(β i).im| ≤ τ) :
    (∑ i : Fin n, α i * u i) ≠ 0 ∧ (∑ i : Fin n, β i * u i) ≠ 0 ∧
      angle (∑ i : Fin n, α i * u i) (∑ i : Fin n, β i * u i) ≤
        2 * Real.arctan η + 2 * Real.arcsin (τ / (1 - η)) :=
  ne_zero_and_angle_le_two_arctan_add_two_arcsin_of_rightAngle Finset.univ_nonempty u α β
    hη0 hη1 hτ0 hτ (fun i _ ↦ hu i) (fun i _ j _ ↦ hangle i j)
    (fun i _ ↦ hα_re i) (fun i _ ↦ hβ_re i) (fun i _ ↦ hα_im i) (fun i _ ↦ hβ_im i)

section Witnesses

private lemma coneTwoRays_angle {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 2 * π / 3) :
    let u : Fin 2 → ℂ :=
      ![Complex.exp ((-(θ / 2) : ℝ) * Complex.I), Complex.exp (((θ / 2) : ℝ) * Complex.I)]
    (∀ i : Fin 2, u i ≠ 0) ∧ ∀ i j : Fin 2, angle (u i) (u j) ≤ θ := by
  intro u
  have hu : ∀ i : Fin 2, u i ≠ 0 :=
    Fin.forall_fin_two.mpr ⟨Complex.exp_ne_zero _, Complex.exp_ne_zero _⟩
  refine ⟨hu, ?_⟩
  have h01 : angle (u 0) (u 1) ≤ θ := by
    dsimp [u]
    rw [angle_exp_exp]
    have hmem : -(θ / 2) - θ / 2 ∈ Set.Ioc (-π) (-π + 2 * π) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [(toIocMod_eq_self Real.two_pi_pos).mpr hmem]
    have heq : -(θ / 2) - θ / 2 = -θ := by ring
    rw [heq, abs_neg, abs_of_nonneg hθ0]
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, h01⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simpa [angle_self (hu 0)] using hθ0
  · rwa [angle_comm]
  · simpa [angle_self (hu 1)] using hθ0

private lemma coneTwoRays_sum {θ : ℝ} :
    Complex.exp ((-(θ / 2) : ℝ) * Complex.I) + Complex.exp (((θ / 2) : ℝ) * Complex.I) =
      ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
      Real.cos_neg, Complex.ofReal_re]
    ring
  · rw [Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
      Real.sin_neg, Complex.ofReal_im]
    ring

/-- Exact equality witness for `Complex.norm_sum_ge_cos_half_mul_sum_norm`: for any
`0 ≤ θ < 2 * π / 3`, the symmetric pair `(exp (-iθ/2), exp (iθ/2))` attains
`Real.cos (θ / 2) * ∑ i, ‖u i‖ = ‖∑ i, u i‖`. -/
theorem norm_sum_eq_cos_half_mul_sum_norm_witness {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ < 2 * π / 3) :
    ∃ u : Fin 2 → ℂ, (∀ i, u i ≠ 0) ∧ (∀ i j, angle (u i) (u j) ≤ θ) ∧
      Real.cos (θ / 2) * ∑ i : Fin 2, ‖u i‖ = ‖∑ i : Fin 2, u i‖ := by
  let u : Fin 2 → ℂ :=
    ![Complex.exp ((-(θ / 2) : ℝ) * Complex.I), Complex.exp (((θ / 2) : ℝ) * Complex.I)]
  obtain ⟨hu, hang⟩ := coneTwoRays_angle hθ0 hθ
  refine ⟨u, hu, hang, ?_⟩
  have hsum_norm : ∑ i : Fin 2, ‖u i‖ = 2 := by
    rw [Fin.sum_univ_two]
    dsimp [u]
    rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hsum_u : ∑ i : Fin 2, u i = ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
    rw [Fin.sum_univ_two]
    exact coneTwoRays_sum
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [hsum_norm, hsum_u, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  ring

/-- Exact equality witness for `Complex.ne_zero_and_angle_le_two_arcsin_of_cone`: for any
`0 ≤ θ < 2 * π / 3` and `0 ≤ η < Real.cos (θ / 2)`, a pair of perturbed unit rays attains
`angle (∑ α i * u i) (∑ β i * u i) = 2 * Real.arcsin (η / Real.cos (θ / 2))`. -/
theorem angle_eq_two_arcsin_of_cone_witness {θ η : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 2 * π / 3)
    (hη0 : 0 ≤ η) (hη : η < Real.cos (θ / 2)) :
    ∃ u α β : Fin 2 → ℂ, (∀ i, u i ≠ 0) ∧ (∀ i j, angle (u i) (u j) ≤ θ) ∧
      (∀ i, ‖1 - α i‖ ≤ η) ∧ (∀ i, ‖1 - β i‖ ≤ η) ∧
      angle (∑ i : Fin 2, α i * u i) (∑ i : Fin 2, β i * u i) =
        2 * Real.arcsin (η / Real.cos (θ / 2)) := by
  let u : Fin 2 → ℂ :=
    ![Complex.exp ((-(θ / 2) : ℝ) * Complex.I), Complex.exp (((θ / 2) : ℝ) * Complex.I)]
  obtain ⟨hu, hang⟩ := coneTwoRays_angle hθ0 hθ
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  let s : ℝ := η / Real.cos (θ / 2)
  have hs0 : 0 ≤ s := div_nonneg hη0 hcos_pos.le
  have hs1 : s < 1 := (div_lt_one hcos_pos).mpr hη
  have hs_sq_lt : 0 < 1 - s ^ 2 := by nlinarith
  let c : ℝ := Real.sqrt (1 - s ^ 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hs_sq_lt
  have hc_sq : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hs_sq_lt.le
  let ζ : ℂ := ((-s : ℝ) : ℂ) + (c : ℂ) * Complex.I
  let ζ' : ℂ := ((-s : ℝ) : ℂ) - (c : ℂ) * Complex.I
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    dsimp [ζ]
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, sub_zero, add_zero, Complex.mul_im, mul_one, zero_add, neg_mul]
    nlinarith [hc_sq]
  have hζ'_norm : ‖ζ'‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    dsimp [ζ']
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, sub_zero, Complex.mul_im, mul_one, zero_sub, neg_mul]
    nlinarith [hc_sq]
  let α : Fin 2 → ℂ := fun i ↦ 1 + (η : ℂ) * ζ * (u i)⁻¹
  let β : Fin 2 → ℂ := fun i ↦ 1 + (η : ℂ) * ζ' * (u i)⁻¹
  have hu_norm : ∀ i : Fin 2, ‖u i‖ = 1 := by
    intro i
    fin_cases i <;> exact Complex.norm_exp_ofReal_mul_I _
  have hα : ∀ i : Fin 2, ‖1 - α i‖ ≤ η := by
    intro i
    dsimp [α]
    rw [show (1 : ℂ) - (1 + (η : ℂ) * ζ * (u i)⁻¹) = -((η : ℂ) * ζ * (u i)⁻¹) by ring,
      norm_neg, norm_mul, norm_mul, norm_inv, hu_norm i, inv_one, mul_one, hζ_norm, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hη0]
  have hβ : ∀ i : Fin 2, ‖1 - β i‖ ≤ η := by
    intro i
    dsimp [β]
    rw [show (1 : ℂ) - (1 + (η : ℂ) * ζ' * (u i)⁻¹) = -((η : ℂ) * ζ' * (u i)⁻¹) by ring,
      norm_neg, norm_mul, norm_mul, norm_inv, hu_norm i, inv_one, mul_one, hζ'_norm, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hη0]
  refine ⟨u, α, β, hu, hang, hα, hβ, ?_⟩
  let r : ℝ := 2 * Real.cos (θ / 2) * c
  have hr_pos : 0 < r := mul_pos (mul_pos zero_lt_two hcos_pos) hc_pos
  have hsum_u : u 0 + u 1 = ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := coneTwoRays_sum
  have hη_eq : η = Real.cos (θ / 2) * s := by
    dsimp [s]
    field_simp
  have hα_sum : ∑ i : Fin 2, α i * u i =
      r • Complex.exp ((Real.arcsin s : ℂ) * Complex.I) := by
    rw [Fin.sum_univ_two, Complex.real_smul]
    have hmul : α 0 * u 0 + α 1 * u 1 = (u 0 + u 1) + 2 * (η : ℂ) * ζ := by
      have h0 : u 0 ≠ 0 := hu 0
      have h1 : u 1 ≠ 0 := hu 1
      dsimp [α]
      field_simp
      ring
    rw [hmul, hsum_u]
    have hexp : Complex.exp ((Real.arcsin s : ℂ) * Complex.I) =
        (c : ℂ) + (s : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re, Real.cos_arcsin]
        simp [c]
      · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arcsin (by linarith) hs1.le]
        simp
    rw [hexp]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
        Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul, zero_add, ζ, r]
      nlinarith [hc_sq, hη_eq]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.re_ofNat,
        Complex.im_ofNat, Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.add_re,
        Complex.mul_re, mul_zero, mul_one, sub_zero, add_zero, zero_mul, zero_add, ζ, r]
      nlinarith [hη_eq]
  have hβ_sum : ∑ i : Fin 2, β i * u i =
      r • Complex.exp ((-(Real.arcsin s) : ℝ) * Complex.I) := by
    rw [Fin.sum_univ_two, Complex.real_smul]
    have hmul : β 0 * u 0 + β 1 * u 1 = (u 0 + u 1) + 2 * (η : ℂ) * ζ' := by
      have h0 : u 0 ≠ 0 := hu 0
      have h1 : u 1 ≠ 0 := hu 1
      dsimp [β]
      field_simp
      ring
    rw [hmul, hsum_u]
    have hexp : Complex.exp ((-(Real.arcsin s) : ℝ) * Complex.I) =
        (c : ℂ) - (s : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_arcsin]
        simp [c]
      · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_arcsin (by linarith) hs1.le]
        simp
    rw [hexp]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_im, mul_zero, mul_one, sub_zero, zero_sub, zero_mul,
        zero_add, ζ', r]
      nlinarith [hc_sq, hη_eq]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.re_ofNat,
        Complex.im_ofNat, Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.sub_im,
        Complex.sub_re, Complex.mul_re, mul_zero, mul_one, sub_zero, zero_sub, zero_mul,
        zero_add, ζ', r]
      nlinarith [hη_eq]
  rw [hα_sum, hβ_sum, angle_smul_left_of_pos _ _ hr_pos, angle_smul_right_of_pos _ _ hr_pos,
    angle_exp_exp]
  have harcsin0 : 0 ≤ Real.arcsin s := Real.arcsin_nonneg.mpr hs0
  have harcsin1 : Real.arcsin s < π / 2 := Real.arcsin_lt_pi_div_two.mpr hs1
  have hmem : Real.arcsin s - -Real.arcsin s ∈ Set.Ioc (-π) (-π + 2 * π) :=
    ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [(toIocMod_eq_self Real.two_pi_pos).mpr hmem,
    show Real.arcsin s - -Real.arcsin s = 2 * Real.arcsin s by ring, abs_of_nonneg (by positivity)]

/-- Boundary sharpness at `θ = 2 * π / 3`: the three cube roots of unity `1, ω, ω⁻¹` satisfy
`u i ≠ 0` and pairwise `angle (u i) (u j) ≤ 2 * π / 3`, yet `∑ i, u i = 0`, so both conclusions
at `θ = 2 * π / 3` fail. -/
theorem cube_roots_angle_two_pi_div_three_sum_zero :
    let u : Fin 3 → ℂ :=
      ![1, Complex.exp ((2 * π / 3 : ℝ) * Complex.I),
        Complex.exp ((-(2 * π / 3) : ℝ) * Complex.I)]
    (∀ i : Fin 3, u i ≠ 0) ∧ (∀ i j : Fin 3, angle (u i) (u j) ≤ 2 * π / 3) ∧
      ∑ i : Fin 3, u i = 0 ∧
      ‖∑ i : Fin 3, u i‖ < Real.cos ((2 * π / 3) / 2) * ∑ i : Fin 3, ‖u i‖ := by
  intro u
  have hu : ∀ i : Fin 3, u i ≠ 0 := by
    intro i
    fin_cases i <;> simp [u, Complex.exp_ne_zero]
  have hang : ∀ i j : Fin 3, angle (u i) (u j) ≤ 2 * π / 3 := by
    have h01 : angle (u 0) (u 1) ≤ 2 * π / 3 := by
      dsimp [u]
      rw [angle_comm, angle_exp_one]
      have hmem : 2 * π / 3 ∈ Set.Ioc (-π) (-π + 2 * π) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [(toIocMod_eq_self Real.two_pi_pos).mpr hmem, abs_of_nonneg (by positivity)]
    have h02 : angle (u 0) (u 2) ≤ 2 * π / 3 := by
      dsimp [u]
      rw [angle_comm, angle_exp_one]
      have hmem : -(2 * π / 3) ∈ Set.Ioc (-π) (-π + 2 * π) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [(toIocMod_eq_self Real.two_pi_pos).mpr hmem, abs_neg, abs_of_nonneg (by positivity)]
    have h12 : angle (u 1) (u 2) ≤ 2 * π / 3 := by
      dsimp [u]
      rw [angle_exp_exp]
      have hmem : 2 * π / 3 - -(2 * π / 3) - 2 * π ∈ Set.Ioc (-π) (-π + 2 * π) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hmod : toIocMod Real.two_pi_pos (-π) (2 * π / 3 - -(2 * π / 3)) =
          -(2 * π / 3) := by
        calc
          toIocMod Real.two_pi_pos (-π) (2 * π / 3 - -(2 * π / 3))
              = toIocMod Real.two_pi_pos (-π) (2 * π / 3 - -(2 * π / 3) - 2 * π) :=
                (toIocMod_sub Real.two_pi_pos (-π) _).symm
          _ = 2 * π / 3 - -(2 * π / 3) - 2 * π :=
            (toIocMod_eq_self Real.two_pi_pos).mpr hmem
          _ = -(2 * π / 3) := by ring
      rw [hmod, abs_neg, abs_of_nonneg (by positivity)]
    intro i j
    fin_cases i <;> fin_cases j
    · rw [angle_self (hu _)]; positivity
    · exact h01
    · exact h02
    · rw [angle_comm]; exact h01
    · rw [angle_self (hu _)]; positivity
    · exact h12
    · rw [angle_comm]; exact h02
    · rw [angle_comm]; exact h12
    · rw [angle_self (hu _)]; positivity
  have hsum_zero : ∑ i : Fin 3, u i = 0 := by
    rw [Fin.sum_univ_three]
    dsimp [u]
    have hcos : Real.cos (2 * π / 3) = -(1 / 2) := by
      rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    apply Complex.ext
    · rw [Complex.add_re, Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg, hcos, Complex.zero_re]
      ring
    · rw [Complex.add_im, Complex.add_im, Complex.one_im, Complex.exp_ofReal_mul_I_im,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.zero_im]
      ring
  refine ⟨hu, hang, hsum_zero, ?_⟩
  have hnorm_sum : ∑ i : Fin 3, ‖u i‖ = 3 := by
    rw [Fin.sum_univ_three]
    dsimp [u]
    rw [norm_one, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hcos : Real.cos ((2 * π / 3) / 2) = 1 / 2 := by
    rw [show (2 * π / 3) / 2 = π / 3 by ring, Real.cos_pi_div_three]
  rw [hsum_zero, norm_zero, hnorm_sum, hcos]
  norm_num

/-- Necessity of `s.Nonempty` for nonvanishing: on `s = ∅`, all pairwise angle and perturbation
hypotheses hold vacuously while `∑ i ∈ ∅, α i * u i = 0`. -/
theorem empty_sum_eq_zero (u α : ℕ → ℂ) : ∑ i ∈ (∅ : Finset ℕ), α i * u i = 0 :=
  Finset.sum_empty

/-- Exact equality witness for `Complex.ne_zero_and_angle_le_two_arctan_of_rightAngle`: for any
`0 ≤ η < 1`, the orthogonal pair `(1, I)` with `α = (1 + η, 1 - η)` and `β = (1 - η, 1 + η)`
attains `angle (∑ (α i : ℂ) * u i) (∑ (β i : ℂ) * u i) = 2 * Real.arctan η`. -/
theorem angle_eq_two_arctan_of_rightAngle_witness {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    let u : Fin 2 → ℂ := ![1, Complex.I]
    let α : Fin 2 → ℝ := ![1 + η, 1 - η]
    let β : Fin 2 → ℝ := ![1 - η, 1 + η]
    (∀ i, u i ≠ 0) ∧ (∀ i j, angle (u i) (u j) ≤ π / 2) ∧
      (∀ i, |1 - α i| ≤ η) ∧ (∀ i, |1 - β i| ≤ η) ∧
      angle (∑ i : Fin 2, (α i : ℂ) * u i) (∑ i : Fin 2, (β i : ℂ) * u i) =
        2 * Real.arctan η := by
  intro u α β
  have hu : ∀ i : Fin 2, u i ≠ 0 := Fin.forall_fin_two.mpr ⟨one_ne_zero, Complex.I_ne_zero⟩
  have hangle : ∀ i j : Fin 2, angle (u i) (u j) ≤ π / 2 := by
    have h01 : angle (1 : ℂ) Complex.I = π / 2 := by
      rw [← inner_eq_zero_iff_angle_eq_pi_div_two, inner_eq_re_mul_star]
      simp
    intro i j
    fin_cases i <;> fin_cases j
    · rw [angle_self (hu _)]; positivity
    · exact h01.le
    · rw [angle_comm]; exact h01.le
    · rw [angle_self (hu _)]; positivity
  have hα : ∀ i : Fin 2, |1 - α i| ≤ η := by
    intro i
    fin_cases i <;> dsimp [α]
    · rw [show (1 : ℝ) - (1 + η) = -η by ring, abs_neg, abs_of_nonneg hη0]
    · rw [show (1 : ℝ) - (1 - η) = η by ring, abs_of_nonneg hη0]
  have hβ : ∀ i : Fin 2, |1 - β i| ≤ η := by
    intro i
    fin_cases i <;> dsimp [β]
    · rw [show (1 : ℝ) - (1 - η) = η by ring, abs_of_nonneg hη0]
    · rw [show (1 : ℝ) - (1 + η) = -η by ring, abs_neg, abs_of_nonneg hη0]
  refine ⟨hu, hangle, hα, hβ, ?_⟩
  let v : ℂ := ∑ i : Fin 2, (α i : ℂ) * u i
  let w : ℂ := ∑ i : Fin 2, (β i : ℂ) * u i
  have hv_eq : v = ((1 + η : ℝ) : ℂ) + ((1 - η : ℝ) : ℂ) * Complex.I := by
    dsimp [v, α, u]
    rw [Fin.sum_univ_two]
    simp
  have hw_eq : w = ((1 - η : ℝ) : ℂ) + ((1 + η : ℝ) : ℂ) * Complex.I := by
    dsimp [w, β, u]
    rw [Fin.sum_univ_two]
    simp
  have hv_sq : ‖v‖ ^ 2 = 2 * (1 + η ^ 2) := by
    rw [hv_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
      zero_add]
    ring
  have hw_sq : ‖w‖ ^ 2 = 2 * (1 + η ^ 2) := by
    rw [hw_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
      zero_add]
    ring
  have hnorm_prod : ‖v‖ * ‖w‖ = 2 * (1 + η ^ 2) := by
    have hv_norm : ‖v‖ = Real.sqrt (2 * (1 + η ^ 2)) := by
      rw [← Real.sqrt_sq (norm_nonneg v), hv_sq]
    have hw_norm : ‖w‖ = Real.sqrt (2 * (1 + η ^ 2)) := by
      rw [← Real.sqrt_sq (norm_nonneg w), hw_sq]
    rw [hv_norm, hw_norm, Real.mul_self_sqrt (by positivity)]
  have hinner_vw : ⟪v, w⟫_ℝ = 2 * (1 - η ^ 2) := by
    rw [hv_eq, hw_eq, inner_eq_re_mul_star, star_def]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re,
      Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im]
    ring
  have hcos_eq : Real.cos (angle v w) = Real.cos (2 * Real.arctan η) := by
    rw [cos_angle, hinner_vw, hnorm_prod, Real.cos_two_mul, Real.cos_sq_arctan]
    have hden : 1 + η ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have harctan_nonneg : 0 ≤ 2 * Real.arctan η :=
    mul_nonneg zero_le_two (Real.arctan_nonneg.mpr hη0)
  have harctan_le_pi : 2 * Real.arctan η ≤ π := by
    have h1 : Real.arctan η < Real.arctan 1 := Real.arctan_strictMono hη1
    rw [Real.arctan_one] at h1
    linarith [Real.pi_pos]
  exact Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨harctan_nonneg, harctan_le_pi⟩ hcos_eq

/-- Boundary sharpness at `η = 1` for real right-angle perturbations: taking `n = 1`, `u 0 = 1`,
and `α 0 = 0` gives `|1 - α 0| = 1`, yet `∑ i, (α i : ℂ) * u i = 0`. -/
theorem rightAngle_eta_one_zero_witness :
    let u : Fin 1 → ℂ := ![1]
    let α : Fin 1 → ℝ := ![0]
    (∀ i, u i ≠ 0) ∧ (∀ i j, angle (u i) (u j) ≤ π / 2) ∧ (∀ i, |1 - α i| ≤ 1) ∧
      ∑ i : Fin 1, (α i : ℂ) * u i = 0 := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun _ ↦ ?_, ?_⟩
  · fin_cases i; exact one_ne_zero
  · fin_cases i; fin_cases j
    change angle (1 : ℂ) 1 ≤ π / 2
    rw [angle_self one_ne_zero]
    positivity
  · norm_num
  · simp

/-- Explicit non-vacuity witness for
`Complex.ne_zero_and_angle_le_two_arctan_add_two_arcsin_of_rightAngle` with
`(η, τ) = (1 / 2, 1 / 4)` and orthogonal generators `(1, I)`. -/
theorem rightAngle_complex_perturbation_witness :
    let u : Fin 2 → ℂ := ![1, Complex.I]
    let α : Fin 2 → ℂ := ![(3 / 2 : ℂ) + Complex.I / 4, (1 / 2 : ℂ) - Complex.I / 4]
    let β : Fin 2 → ℂ := ![(1 / 2 : ℂ) - Complex.I / 4, (3 / 2 : ℂ) + Complex.I / 4]
    (∑ i : Fin 2, α i * u i) ≠ 0 ∧ (∑ i : Fin 2, β i * u i) ≠ 0 ∧
      angle (∑ i : Fin 2, α i * u i) (∑ i : Fin 2, β i * u i) ≤
        2 * Real.arctan (1 / 2) + 2 * Real.arcsin ((1 / 4 : ℝ) / (1 - 1 / 2)) := by
  intro u α β
  have hu : ∀ i : Fin 2, u i ≠ 0 := Fin.forall_fin_two.mpr ⟨one_ne_zero, Complex.I_ne_zero⟩
  have hangle : ∀ i j : Fin 2, angle (u i) (u j) ≤ π / 2 := by
    have h01 : angle (1 : ℂ) Complex.I = π / 2 := by
      rw [← inner_eq_zero_iff_angle_eq_pi_div_two, inner_eq_re_mul_star]
      simp
    intro i j
    fin_cases i <;> fin_cases j
    · change angle (1 : ℂ) 1 ≤ π / 2; rw [angle_self one_ne_zero]; positivity
    · exact h01.le
    · rw [angle_comm]; exact h01.le
    · change angle Complex.I Complex.I ≤ π / 2; rw [angle_self Complex.I_ne_zero]; positivity
  refine ne_zero_and_angle_fin_le_two_arctan_add_two_arcsin_of_rightAngle u α β
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu hangle ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp [α] <;> norm_num
  · intro i; fin_cases i <;> simp [β] <;> norm_num
  · intro i; fin_cases i <;> simp [α]
  · intro i; fin_cases i <;> simp [β]

end Witnesses

end Complex
