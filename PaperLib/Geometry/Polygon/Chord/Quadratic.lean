module

public import PaperLib.Geometry.Polygon.Chord.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Trigonometric Kernel, Real DFT, and Lükő's Quadratic Step-Chord Theorem

Lükő's (1966) trigonometric kernel inequality, real discrete Fourier transform Parseval and
difference identities for polygons, the quadratic step-chord inequality
`Polygon.stepChordSqSum_le_of_sum_edgeLength_sq` with its exact affine-regular equality
characterization `Polygon.stepChordSqSum_eq_iff_exists_affineMap_unitRegular` for `4 ≤ n` and
`2 ≤ k ≤ n / 2`, and equilateral affine-regular isometry rigidity for `5 ≤ n`.

## Main declarations

* `Polygon.sin_mul_sq_le_ratio_mul_sin_sq`, `Polygon.sin_mul_sq_lt_ratio_mul_sin_sq`.
* `Polygon.stepChordSqSum_le_of_sum_edgeLength_sq`,
  `Polygon.stepChordSqSum_le_of_edgeLength_le_one`,
  `Polygon.stepChordSqSum_eq_of_affineMap_unitRegular`,
  `Polygon.stepChordSqSum_eq_iff_exists_affineMap_unitRegular`.
* `Polygon.isometry_of_isEquilateral_map_unitRegular`, `Polygon.isRegular_of_eq_map_unitRegular`.

## References

* Shiu-Yuen Cheng, Zhongzi Wang, *Distributions of points on non-extensible closed curves in ℝ³
  realizing maximum energies*, arXiv:2306.10488 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Module Set Topology
open scoped Real RealInnerProductSpace EuclideanGeometry

namespace Polygon

private lemma sin_pi_div_pos' {n : ℕ} (hn : 2 ≤ n) : 0 < Real.sin (Real.pi / n) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos)
    ((div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos]))

private lemma sin_mul_pi_div_pos {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < n) :
    0 < Real.sin (m * Real.pi / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm2r : (m : ℝ) < n := by exact_mod_cast hm2
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos (by positivity) hn_pos)
    ((div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos]))

/-! ### Section 1: Trigonometric Kernel Inequality -/

section TrigKernel

private lemma strictAntiOn_sin_mul_div_sin {k : ℕ} (hk : 2 ≤ k) :
    StrictAntiOn (fun t : ℝ ↦ Real.sin (k * t) / Real.sin t) (Set.Ioc 0 (Real.pi / k)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpi_k_le : Real.pi / k ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le two_pos hk2
  have hsin_pos : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi / k), 0 < Real.sin t := fun t ht ↦
    Real.sin_pos_of_pos_of_lt_pi ht.1 (lt_of_le_of_lt ht.2 (by linarith [Real.pi_pos]))
  set N : ℝ → ℝ := fun t ↦ k * Real.cos (k * t) * Real.sin t - Real.sin (k * t) * Real.cos t
  have hcos_kt : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ Real.cos (k * u)) (-Real.sin (k * t) * k) t :=
    fun t ↦ by
      simpa [Function.comp_def, mul_one] using
        (Real.hasDerivAt_cos (k * t)).comp t ((hasDerivAt_id t).const_mul (k : ℝ))
  have hsin_kt : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ Real.sin (k * u)) (Real.cos (k * t) * k) t :=
    fun t ↦ by
      simpa [Function.comp_def, mul_one] using
        (Real.hasDerivAt_sin (k * t)).comp t ((hasDerivAt_id t).const_mul (k : ℝ))
  have hN_deriv : ∀ t : ℝ,
      HasDerivAt N (-((k : ℝ) ^ 2 - 1) * Real.sin (k * t) * Real.sin t) t := fun t ↦ by
    have h1 := ((hcos_kt t).const_mul (k : ℝ)).mul (Real.hasDerivAt_sin t)
    have h2 := (hsin_kt t).mul (Real.hasDerivAt_cos t)
    convert h1.sub h2 using 1
    ring
  have hN_anti : StrictAntiOn N (Set.Icc 0 (Real.pi / k)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / k))
      (fun t _ ↦ (hN_deriv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hN_deriv t).deriv]
    have hs_kt : 0 < Real.sin (k * t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hk_pos ht.1) ((lt_div_iff₀' hk_pos).mp ht.2)
    have hs_t : 0 < Real.sin t := hsin_pos t ⟨ht.1, ht.2.le⟩
    have hk_sq : 0 < (k : ℝ) ^ 2 - 1 := by nlinarith
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hk_sq) hs_kt) hs_t
  have hN_neg : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi / k), N t < 0 := fun t ht ↦ by
    have hN0 : N 0 = 0 := by simp [N]
    rw [← hN0]
    exact hN_anti ⟨le_rfl, (div_pos Real.pi_pos hk_pos).le⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have hf_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi / k),
      HasDerivAt (fun u : ℝ ↦ Real.sin (k * u) / Real.sin u) (N t / Real.sin t ^ 2) t :=
    fun t ht ↦ by
      convert (hsin_kt t).div (Real.hasDerivAt_sin t) (hsin_pos t ht).ne' using 1
      dsimp [N]
      ring
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (Real.pi / k))
    (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Ioc] at ht
  have ht_ioc : t ∈ Set.Ioc (0 : ℝ) (Real.pi / k) := ⟨ht.1, ht.2.le⟩
  rw [(hf_deriv t ht_ioc).deriv]
  exact div_neg_of_neg_of_pos (hN_neg t ht_ioc) (sq_pos_of_pos (hsin_pos t ht_ioc))

private lemma abs_sin_mul_div_sin_lt {n k m : ℕ} (hn : 4 ≤ n) (hk1 : 2 ≤ k) (hk2 : k ≤ n / 2)
    (hm1 : 2 ≤ m) (hm_half : m ≤ n / 2) :
    |Real.sin (k * (m * Real.pi / n)) / Real.sin (m * Real.pi / n)| <
      Real.sin (k * (Real.pi / n)) / Real.sin (Real.pi / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsin_m_pos : 0 < Real.sin (m * Real.pi / n) := sin_mul_pi_div_pos (by omega) (by omega)
  set α : ℝ := Real.pi / n
  set x : ℝ := m * Real.pi / n
  have hα_pos : 0 < α := div_pos Real.pi_pos hn_pos
  have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk1
  have hα_le_half : α ≤ Real.pi / (2 * k) := by
    have : (2 : ℝ) * k ≤ n := by exact_mod_cast (by omega : 2 * k ≤ n)
    dsimp [α]
    rw [div_le_div_iff₀ hn_pos (by positivity)]
    nlinarith [Real.pi_pos]
  have hα_lt_pik : α < Real.pi / k :=
    hα_le_half.trans_lt (div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith))
  have hα_lt_x : α < x := by
    have hm1r : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    dsimp [α, x]
    exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hn_pos
  have hx_le : x ≤ Real.pi / 2 := by
    have : (2 : ℝ) * m ≤ n := by exact_mod_cast (by omega : 2 * m ≤ n)
    dsimp [x]
    rw [div_le_div_iff₀ hn_pos two_pos]
    nlinarith [Real.pi_pos]
  have hanti := strictAntiOn_sin_mul_div_sin hk1
  rcases le_or_gt x (Real.pi / k) with hxk | hxk
  · have hkxm : k * x ≤ Real.pi := (le_div_iff₀' (by positivity : (0 : ℝ) < k)).mp hxk
    have hs_kx : 0 ≤ Real.sin (k * x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hkxm
    rw [abs_of_nonneg (div_nonneg hs_kx hsin_m_pos.le)]
    exact hanti ⟨hα_pos, hα_lt_pik.le⟩ ⟨hα_pos.trans hα_lt_x, hxk⟩ hα_lt_x
  · have hk3 : 3 ≤ k := by
      by_contra hlt
      have hk2eq : k = 2 := by omega
      subst hk2eq
      linarith
    have hpik_pos : 0 < Real.pi / k := div_pos Real.pi_pos (by positivity)
    have hpik_le : Real.pi / k ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith : (2 : ℝ) ≤ k)
    have hhalfk_pos : 0 < Real.pi / (2 * k) := by positivity
    have hhalfk_le : Real.pi / (2 * k) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith : (2 : ℝ) ≤ 2 * k)
    have hsin_pik_lt : Real.sin (Real.pi / k) < Real.sin x :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hpik_le⟩
        ⟨by linarith [Real.pi_pos], hx_le⟩ hxk
    have hsin_halfk_lt : Real.sin (Real.pi / (2 * k)) < Real.sin (Real.pi / k) :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hhalfk_le⟩
        ⟨by linarith [Real.pi_pos], hpik_le⟩
        (div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith))
    have hsin_halfk_pos : 0 < Real.sin (Real.pi / (2 * k)) :=
      Real.sin_pos_of_pos_of_lt_pi hhalfk_pos (hhalfk_le.trans_lt (by linarith [Real.pi_pos]))
    have hsin_pik_pos : 0 < Real.sin (Real.pi / k) := hsin_halfk_pos.trans hsin_halfk_lt
    have h1 : |Real.sin (k * x) / Real.sin x| ≤ 1 / Real.sin x := by
      rw [abs_div, abs_of_pos hsin_m_pos]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hsin_m_pos.le
    have h2 : 1 / Real.sin x < 1 / Real.sin (Real.pi / k) :=
      one_div_lt_one_div_of_lt hsin_pik_pos hsin_pik_lt
    have h3 : 1 / Real.sin (Real.pi / k) < 1 / Real.sin (Real.pi / (2 * k)) :=
      one_div_lt_one_div_of_lt hsin_halfk_pos hsin_halfk_lt
    have h4 : 1 / Real.sin (Real.pi / (2 * k)) =
        Real.sin (k * (Real.pi / (2 * k))) / Real.sin (Real.pi / (2 * k)) := by
      rw [show (k : ℝ) * (Real.pi / (2 * k)) = Real.pi / 2 by field_simp, Real.sin_pi_div_two]
    have h5 : Real.sin (k * (Real.pi / (2 * k))) / Real.sin (Real.pi / (2 * k)) ≤
        Real.sin (k * α) / Real.sin α := by
      rcases eq_or_lt_of_le hα_le_half with h_eq | h_lt
      · rw [h_eq]
      · exact (hanti ⟨hα_pos, hα_lt_pik.le⟩
          ⟨hhalfk_pos, (div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)).le⟩
          h_lt).le
    linarith

private lemma sin_sub_index_sq {n k m : ℕ} (hn_pos : (0 : ℝ) < n) (hm_lt : m ≤ n) :
    Real.sin (((n - m : ℕ) : ℝ) * Real.pi / n) ^ 2 = Real.sin (m * Real.pi / n) ^ 2 ∧
      Real.sin (((n - m : ℕ) : ℝ) * k * Real.pi / n) ^ 2 = Real.sin (m * k * Real.pi / n) ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_sub hm_lt,
      show ((n : ℝ) - m) * Real.pi / n = Real.pi - m * Real.pi / n by field_simp [hn_pos.ne'],
      Real.sin_pi_sub]
  · rw [Nat.cast_sub hm_lt,
      show ((n : ℝ) - m) * k * Real.pi / n = k * Real.pi - m * k * Real.pi / n by
        field_simp [hn_pos.ne'],
      Real.sin_nat_mul_pi_sub, neg_sq, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq,
      one_pow, one_mul]

/-- **Strict Lükő trigonometric kernel bound**: for `4 ≤ n`, `2 ≤ k ≤ n / 2`, and
`2 ≤ m ≤ n - 2`,
`sin (m * k * π / n)^2 < (sin (k * π / n) / sin (π / n))^2 * sin (m * π / n)^2`. -/
theorem sin_mul_sq_lt_ratio_mul_sin_sq {n k m : ℕ} (hn : 4 ≤ n) (hk1 : 2 ≤ k)
    (hk2 : k ≤ n / 2) (hm1 : 2 ≤ m) (hm2 : m ≤ n - 2) :
    Real.sin (m * k * Real.pi / n) ^ 2 <
      (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 *
        Real.sin (m * Real.pi / n) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  wlog hm_half : m ≤ n / 2 generalizing m
  · have hm_lt : m ≤ n := by omega
    have hrec := this (m := n - m) (by omega) (by omega) (by omega)
    obtain ⟨h1, h2⟩ := sin_sub_index_sq (k := k) hn_pos hm_lt
    simpa [h1, h2] using hrec
  have hsin_m_pos : 0 < Real.sin (m * Real.pi / n) := sin_mul_pi_div_pos (by omega) (by omega)
  have habs_lt := abs_sin_mul_div_sin_lt hn hk1 hk2 hm1 hm_half
  have hsq : (Real.sin (k * (m * Real.pi / n)) / Real.sin (m * Real.pi / n)) ^ 2 <
      (Real.sin (k * (Real.pi / n)) / Real.sin (Real.pi / n)) ^ 2 := by
    rw [← sq_abs (Real.sin (k * (m * Real.pi / n)) / Real.sin (m * Real.pi / n))]
    exact sq_lt_sq'
      (by linarith [abs_nonneg (Real.sin (k * (m * Real.pi / n)) / Real.sin (m * Real.pi / n))])
      habs_lt
  rw [div_pow] at hsq
  have hmul := (div_lt_iff₀ (sq_pos_of_pos hsin_m_pos)).mp hsq
  rw [show (k : ℝ) * (m * Real.pi / n) = m * k * Real.pi / n by ring,
    show (k : ℝ) * (Real.pi / n) = k * Real.pi / n by ring] at hmul
  exact hmul

/-- **Lükő trigonometric kernel bound**: for `3 ≤ n`, `1 ≤ k ≤ n / 2`, and `1 ≤ m < n`,
`sin (m * k * π / n)^2 ≤ (sin (k * π / n) / sin (π / n))^2 * sin (m * π / n)^2`. -/
theorem sin_mul_sq_le_ratio_mul_sin_sq {n k m : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n / 2) (hm1 : 1 ≤ m) (hm2 : m < n) :
    Real.sin (m * k * Real.pi / n) ^ 2 ≤
      (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 *
        Real.sin (m * Real.pi / n) ^ 2 := by
  rcases eq_or_lt_of_le hk1 with rfl | hk_gt
  · rw [Nat.cast_one, one_mul, mul_one, div_self (sin_pi_div_pos' (by omega)).ne', one_pow,
      one_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  wlog hm_half : m ≤ n / 2 generalizing m
  · have hrec := this (m := n - m) (by omega) (by omega) (by omega)
    obtain ⟨h1, h2⟩ := sin_sub_index_sq (k := k) hn_pos hm2.le
    simpa [h1, h2] using hrec
  rcases eq_or_lt_of_le hm1 with rfl | hm_gt
  · rw [Nat.cast_one, one_mul, one_mul, div_pow,
      div_mul_cancel₀ _ (sq_pos_of_pos (sin_pi_div_pos' (by omega))).ne']
  exact (sin_mul_sq_lt_ratio_mul_sin_sq (by omega) hk_gt hk2 hm_gt (by omega)).le

end TrigKernel

/-! ### Section 2: Discrete Fourier Transform and Lükő's Quadratic Step-Chord Theorem -/

section LukoQuadratic

private lemma sum_exp_int_mul_eq_zero {n : ℕ} (hn : 1 ≤ n) (α : ℝ) {m : ℤ}
    (hndiv : ¬ (n : ℤ) ∣ m) :
    (∑ j : Fin n, Complex.exp ((α + 2 * Real.pi * m * j / n : ℝ) * Complex.I)) = 0 := by
  let r : ℂ := Complex.exp ((2 * Real.pi * m / n : ℝ) * Complex.I)
  have hr_ne1 : r ≠ 1 := by
    intro h1
    obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
    have hre := congrArg (fun z : ℂ ↦ (z / Complex.I).re) hq
    simp only [mul_div_cancel_right₀ _ Complex.I_ne_zero, Complex.ofReal_re] at hre
    have hre2 : 2 * Real.pi * m / n = q * (2 * Real.pi) := by
      simpa [← mul_assoc, mul_div_cancel_right₀ _ Complex.I_ne_zero] using hre
    have hmq : m = q * n := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h3 : (2 * Real.pi) * ((m : ℝ) / n) = (2 * Real.pi) * q := by linear_combination hre2
      have hmn : (m : ℝ) = ((q * n : ℤ) : ℝ) := by
        push_cast
        exact (div_eq_iff hn0).mp (mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h3)
      exact Int.cast_injective hmn
    exact hndiv ⟨q, by linarith⟩
  have hr_pow : r ^ n = 1 := by
    rw [← Complex.exp_natCast_mul]
    have hn0C : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (n : ℂ) * (((2 * Real.pi * m / n : ℝ) : ℂ) * Complex.I) =
      (m : ℤ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hn0C]]
    exact Complex.exp_int_mul_two_pi_mul_I m
  have hfac : ∀ j : Fin n,
      Complex.exp ((α + 2 * Real.pi * m * j / n : ℝ) * Complex.I) =
        Complex.exp ((α : ℂ) * Complex.I) * r ^ (j : ℕ) := fun j ↦ by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hfac, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ r ^ j) n,
    geom_sum_eq hr_ne1, hr_pow, sub_self, zero_div, mul_zero]

private lemma sum_cos_shift_eq_zero {n : ℕ} (hn : 1 ≤ n) (α : ℝ) {m : ℤ} (hndiv : ¬ (n : ℤ) ∣ m) :
    ∑ j : Fin n, Real.cos (α + 2 * Real.pi * m * j / n) = 0 := by
  have h := congrArg Complex.re (sum_exp_int_mul_eq_zero hn α hndiv)
  rw [Complex.re_sum, Complex.zero_re] at h
  simpa only [Complex.exp_ofReal_mul_I_re] using h

private lemma sum_sin_shift_eq_zero {n : ℕ} (hn : 1 ≤ n) (α : ℝ) {m : ℤ} (hndiv : ¬ (n : ℤ) ∣ m) :
    ∑ j : Fin n, Real.sin (α + 2 * Real.pi * m * j / n) = 0 := by
  have h := congrArg Complex.im (sum_exp_int_mul_eq_zero hn α hndiv)
  rw [Complex.im_sum, Complex.zero_im] at h
  simpa only [Complex.exp_ofReal_mul_I_im] using h

private lemma sum_cos_sq_shift {n : ℕ} (hn : 1 ≤ n) (α : ℝ) {m : ℤ} (hndiv : ¬ (n : ℤ) ∣ (2 * m)) :
    ∑ j : Fin n, Real.cos (α + 2 * Real.pi * m * j / n) ^ 2 = (n : ℝ) / 2 := by
  have hident : ∀ j : Fin n, Real.cos (α + 2 * Real.pi * m * j / n) ^ 2 =
      2⁻¹ + 2⁻¹ * Real.cos (2 * α + 2 * Real.pi * (2 * m : ℤ) * j / n) := fun j ↦ by
    have h := Real.cos_two_mul (α + 2 * Real.pi * m * j / n)
    rw [show 2 * (α + 2 * Real.pi * m * j / n) = 2 * α + 2 * Real.pi * (2 * m : ℤ) * j / n by
      push_cast; ring] at h
    linarith
  simp_rw [hident, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_cos_shift_eq_zero hn (2 * α) hndiv, mul_zero, add_zero, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  ring

private lemma sum_sin_sq_shift {n : ℕ} (hn : 1 ≤ n) (α : ℝ) {m : ℤ} (hndiv : ¬ (n : ℤ) ∣ (2 * m)) :
    ∑ j : Fin n, Real.sin (α + 2 * Real.pi * m * j / n) ^ 2 = (n : ℝ) / 2 := by
  have h := sum_cos_sq_shift hn α hndiv
  have hs : ∀ j : Fin n, Real.sin (α + 2 * Real.pi * m * j / n) ^ 2 =
      1 - Real.cos (α + 2 * Real.pi * m * j / n) ^ 2 := fun j ↦ by
    linarith [Real.sin_sq_add_cos_sq (α + 2 * Real.pi * m * j / n)]
  simp_rw [hs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, h]
  ring

private lemma sum_cos_mul_sin_shift {n : ℕ} (hn : 1 ≤ n) (α : ℝ) {m : ℤ}
    (hndiv : ¬ (n : ℤ) ∣ (2 * m)) :
    ∑ j : Fin n, Real.cos (α + 2 * Real.pi * m * j / n) *
      Real.sin (α + 2 * Real.pi * m * j / n) = 0 := by
  have hident : ∀ j : Fin n, Real.cos (α + 2 * Real.pi * m * j / n) *
      Real.sin (α + 2 * Real.pi * m * j / n) =
      2⁻¹ * Real.sin (2 * α + 2 * Real.pi * (2 * m : ℤ) * j / n) := fun j ↦ by
    have h := Real.sin_two_mul (α + 2 * Real.pi * m * j / n)
    rw [show 2 * (α + 2 * Real.pi * m * j / n) = 2 * α + 2 * Real.pi * (2 * m : ℤ) * j / n by
      push_cast; ring] at h
    linarith
  simp_rw [hident, ← Finset.mul_sum, sum_sin_shift_eq_zero hn (2 * α) hndiv, mul_zero]

private lemma sum_cos_fin_orthog {n : ℕ} (hn : 1 ≤ n) (j r : Fin n) :
    ∑ m : Fin n, Real.cos (2 * Real.pi * m * ((j : ℤ) - r) / n) =
      if j = r then (n : ℝ) else 0 := by
  by_cases hjr : j = r
  · subst hjr; simp
  · simp only [hjr, ↓reduceIte]
    have hndiv : ¬ (n : ℤ) ∣ ((j : ℤ) - r) := by
      rintro ⟨q, hq⟩
      have hlt : |((j : ℤ) - r)| < n := abs_lt.mpr ⟨by omega, by omega⟩
      rcases eq_or_ne q 0 with rfl | hq0
      · simp at hq; exact hjr (Fin.ext (by omega))
      · rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) n)] at hlt
        nlinarith [Int.one_le_abs hq0]
    have hsum := sum_cos_shift_eq_zero hn 0 hndiv
    simpa [mul_assoc, mul_comm, mul_left_comm] using hsum

private lemma finRotate_iterate_val' {n : ℕ} (k : ℕ) (i : Fin n) :
    ((finRotate n)^[k] i : ℕ) = (i.val + k) % n := by
  have h1 : (finRotate n)^[k] i = (finRotate n ^ k) i := by rw [Equiv.Perm.coe_pow]
  rw [h1, Fin.coe_finRotate_pow]

private lemma cos_sin_shift_finRotate_iterate {n : ℕ} (hn_pos : (0 : ℝ) < n) (j : Fin n)
    (m : ℕ) :
    Real.cos (2 * Real.pi * ((finRotate n)^[m] j : ℕ) / n) =
        Real.cos (2 * Real.pi * j / n + 2 * Real.pi * m / n) ∧
      Real.sin (2 * Real.pi * ((finRotate n)^[m] j : ℕ) / n) =
        Real.sin (2 * Real.pi * j / n + 2 * Real.pi * m / n) := by
  set q : ℕ := (j.val + m) / n
  have hq_nat : j.val + m = q * n + ((finRotate n)^[m] j : ℕ) := by
    rw [finRotate_iterate_val', mul_comm]
    exact (Nat.div_add_mod (j.val + m) n).symm
  have hq : (((finRotate n)^[m] j : ℕ) : ℝ) = (j : ℝ) + m - q * n := by
    have h : (j.val + m : ℝ) = (q : ℝ) * n + ((finRotate n)^[m] j : ℕ) := by exact_mod_cast hq_nat
    linarith
  have hθ : 2 * Real.pi * ((finRotate n)^[m] j : ℕ) / n =
      (2 * Real.pi * j / n + 2 * Real.pi * m / n) + (-q : ℤ) * (2 * Real.pi) := by
    rw [hq]
    push_cast
    field_simp [hn_pos.ne']
    ring
  exact ⟨by rw [hθ, Real.cos_add_int_mul_two_pi], by rw [hθ, Real.sin_add_int_mul_two_pi]⟩

private lemma unitRegular_step_sub {n : ℕ} (hn : 2 ≤ n) (j : Fin n) (m : ℕ) :
    unitRegular n 0 0 ((finRotate n)^[m] j) - unitRegular n 0 0 j =
      (2 * unitRegularRadius n * Real.sin (m * Real.pi / n)) •
        ((-Real.sin (2 * Real.pi * j / n + m * Real.pi / n)) •
          EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        Real.cos (2 * Real.pi * j / n + m * Real.pi / n) •
          EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨hcos, hsinj⟩ := cos_sin_shift_finRotate_iterate hn_pos j m
  have hb00 : (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 = 1 := by simp [EuclideanSpace.basisFun_apply]
  have hb01 : (EuclideanSpace.basisFun (Fin 2) ℝ 0) 1 = 0 := by simp [EuclideanSpace.basisFun_apply]
  have hb10 : (EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 = 0 := by simp [EuclideanSpace.basisFun_apply]
  have hb11 : (EuclideanSpace.basisFun (Fin 2) ℝ 1) 1 = 1 := by simp [EuclideanSpace.basisFun_apply]
  set R := unitRegularRadius n
  ext c
  fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue, unitRegular_def, regular_apply, PiLp.zero_apply,
      zero_add, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      hb00, hb10, mul_one, mul_zero, add_zero, hcos]
    have hcmid := Real.cos_add (2 * Real.pi * j / n + m * Real.pi / n) (m * Real.pi / n)
    have hcmid2 := Real.cos_sub (2 * Real.pi * j / n + m * Real.pi / n) (m * Real.pi / n)
    rw [show 2 * Real.pi * j / n + m * Real.pi / n + m * Real.pi / n =
      2 * Real.pi * j / n + 2 * Real.pi * m / n by ring] at hcmid
    rw [show 2 * Real.pi * j / n + m * Real.pi / n - m * Real.pi / n =
      2 * Real.pi * j / n by ring] at hcmid2
    change R * Real.cos (2 * Real.pi * j / n + 2 * Real.pi * m / n) -
        R * Real.cos (2 * Real.pi * j / n) =
      2 * R * Real.sin (m * Real.pi / n) *
        (-Real.sin (2 * Real.pi * j / n + m * Real.pi / n))
    linear_combination R * hcmid - R * hcmid2
  · simp only [Fin.mk_one, Fin.isValue, unitRegular_def, regular_apply, PiLp.zero_apply,
      zero_add, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul, hb01, hb11, mul_zero, zero_add, mul_one, hsinj]
    have hsmid := Real.sin_add (2 * Real.pi * j / n + m * Real.pi / n) (m * Real.pi / n)
    have hsmid2 := Real.sin_sub (2 * Real.pi * j / n + m * Real.pi / n) (m * Real.pi / n)
    rw [show 2 * Real.pi * j / n + m * Real.pi / n + m * Real.pi / n =
      2 * Real.pi * j / n + 2 * Real.pi * m / n by ring] at hsmid
    rw [show 2 * Real.pi * j / n + m * Real.pi / n - m * Real.pi / n =
      2 * Real.pi * j / n by ring] at hsmid2
    change R * Real.sin (2 * Real.pi * j / n + 2 * Real.pi * m / n) -
        R * Real.sin (2 * Real.pi * j / n) =
      2 * R * Real.sin (m * Real.pi / n) *
        Real.cos (2 * Real.pi * j / n + m * Real.pi / n)
    linear_combination R * hsmid - R * hsmid2

section RealDFT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def dftCos {n : ℕ} (x : Fin n → E) (m : Fin n) : E :=
  ∑ j : Fin n, Real.cos (2 * Real.pi * m * j / n) • x j

private noncomputable def dftSin {n : ℕ} (x : Fin n → E) (m : Fin n) : E :=
  ∑ j : Fin n, Real.sin (2 * Real.pi * m * j / n) • x j

private lemma dftCos_sub {n : ℕ} (x y : Fin n → E) (m : Fin n) :
    dftCos (fun j ↦ x j - y j) m = dftCos x m - dftCos y m := by
  simp [dftCos, smul_sub, Finset.sum_sub_distrib]

private lemma dftSin_sub {n : ℕ} (x y : Fin n → E) (m : Fin n) :
    dftSin (fun j ↦ x j - y j) m = dftSin x m - dftSin y m := by
  simp [dftSin, smul_sub, Finset.sum_sub_distrib]

private lemma dft_parseval {n : ℕ} (hn : 1 ≤ n) (x : Fin n → E) :
    ∑ m : Fin n, (‖dftCos x m‖ ^ 2 + ‖dftSin x m‖ ^ 2) = n * ∑ j : Fin n, ‖x j‖ ^ 2 := by
  have hexp : ∀ m : Fin n, ‖dftCos x m‖ ^ 2 + ‖dftSin x m‖ ^ 2 =
      ∑ j : Fin n, ∑ r : Fin n,
        Real.cos (2 * Real.pi * m * ((j : ℤ) - r) / n) * ⟪x j, x r⟫ := fun m ↦ by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, dftCos, dftSin]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    have hc := Real.cos_sub (2 * Real.pi * m * j / n) (2 * Real.pi * m * r / n)
    rw [show 2 * Real.pi * m * j / n - 2 * Real.pi * m * r / n =
        2 * Real.pi * m * ((j : ℤ) - r) / n by push_cast; ring] at hc
    rw [real_inner_comm (x j) (x r), hc]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  calc
    ∑ j : Fin n, ∑ m : Fin n, ∑ r : Fin n,
        Real.cos (2 * Real.pi * m * ((j : ℤ) - r) / n) * ⟪x j, x r⟫
      = ∑ j : Fin n, ∑ r : Fin n,
          (∑ m : Fin n, Real.cos (2 * Real.pi * m * ((j : ℤ) - r) / n)) * ⟪x j, x r⟫ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_mul]
    _ = ∑ j : Fin n, ∑ r : Fin n, (if j = r then (n : ℝ) else 0) * ⟪x j, x r⟫ := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          rw [sum_cos_fin_orthog hn j r]
    _ = n * ∑ j : Fin n, ‖x j‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp

private lemma dft_inverse_real {n : ℕ} (hn : 1 ≤ n) (x : Fin n → E) (j : Fin n) :
    ∑ m : Fin n, (Real.cos (2 * Real.pi * m * j / n) • dftCos x m +
        Real.sin (2 * Real.pi * m * j / n) • dftSin x m) =
      (n : ℝ) • x j := by
  simp only [dftCos, dftSin, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have hinner : ∀ r : Fin n,
      (∑ m : Fin n,
        ((Real.cos (2 * Real.pi * m * j / n) * Real.cos (2 * Real.pi * m * r / n)) • x r +
          (Real.sin (2 * Real.pi * m * j / n) * Real.sin (2 * Real.pi * m * r / n)) • x r)) =
        if j = r then (n : ℝ) • x j else 0 := fun r ↦ by
    have hadd : ∀ m : Fin n,
        (Real.cos (2 * Real.pi * m * j / n) * Real.cos (2 * Real.pi * m * r / n)) • x r +
          (Real.sin (2 * Real.pi * m * j / n) * Real.sin (2 * Real.pi * m * r / n)) • x r =
          Real.cos (2 * Real.pi * m * ((j : ℤ) - r) / n) • x r := fun m ↦ by
      rw [← add_smul, ← Real.cos_sub]
      congr 2
      push_cast
      ring
    simp_rw [hadd, ← Finset.sum_smul, sum_cos_fin_orthog hn j r]
    split_ifs with hjr
    · subst hjr; rfl
    · simp
  simp_rw [hinner]
  simp

private lemma dft_shift_pair {n : ℕ} (hn : 1 ≤ n) (x : Fin n → E) (k : ℕ) (m : Fin n) :
    let θ := 2 * Real.pi * m * k / n
    dftCos (fun j ↦ x ((finRotate n)^[k] j)) m =
        Real.cos θ • dftCos x m + Real.sin θ • dftSin x m ∧
      dftSin (fun j ↦ x ((finRotate n)^[k] j)) m =
        (-Real.sin θ) • dftCos x m + Real.cos θ • dftSin x m := by
  intro θ
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hangle : ∀ r : Fin n, ∃ q : ℤ,
      2 * Real.pi * m * (((finRotate n)^[k] r : Fin n) : ℕ) / n - θ =
        2 * Real.pi * m * r / n + q * (2 * Real.pi) := fun r ↦ by
    set qr : ℕ := (r.val + k) / n
    have hq_nat : r.val + k = qr * n + ((finRotate n)^[k] r : ℕ) := by
      rw [finRotate_iterate_val', mul_comm]
      exact (Nat.div_add_mod (r.val + k) n).symm
    have hq : (((finRotate n)^[k] r : ℕ) : ℝ) = (r : ℝ) + k - qr * n := by
      have h : (r.val + k : ℝ) = (qr : ℝ) * n + ((finRotate n)^[k] r : ℕ) := by
        exact_mod_cast hq_nat
      linarith
    refine ⟨-((m * qr : ℕ) : ℤ), ?_⟩
    rw [hq]
    push_cast
    dsimp [θ]
    field_simp [hn0]
    ring
  let σ : Fin n ≃ Fin n := (finRotate n ^ k : Equiv.Perm (Fin n))
  have hσ_apply : ∀ r : Fin n, σ r = (finRotate n)^[k] r := fun r ↦ by
    simp [σ, Equiv.Perm.coe_pow]
  have hcos_shift : dftCos (fun j ↦ x ((finRotate n)^[k] j)) m =
      ∑ i : Fin n, Real.cos (2 * Real.pi * m * i / n - θ) • x i := by
    rw [← Equiv.sum_comp σ fun i ↦ Real.cos (2 * Real.pi * m * i / n - θ) • x i, dftCos]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    obtain ⟨q, hq⟩ := hangle r
    rw [hσ_apply r, hq, Real.cos_add_int_mul_two_pi]
  have hsin_shift : dftSin (fun j ↦ x ((finRotate n)^[k] j)) m =
      ∑ i : Fin n, Real.sin (2 * Real.pi * m * i / n - θ) • x i := by
    rw [← Equiv.sum_comp σ fun i ↦ Real.sin (2 * Real.pi * m * i / n - θ) • x i, dftSin]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    obtain ⟨q, hq⟩ := hangle r
    rw [hσ_apply r, hq, Real.sin_add_int_mul_two_pi]
  constructor
  · have hstep : ∀ i : Fin n,
        Real.cos (2 * Real.pi * m * i / n - θ) • x i =
          Real.cos θ • (Real.cos (2 * Real.pi * m * i / n) • x i) +
            Real.sin θ • (Real.sin (2 * Real.pi * m * i / n) • x i) := fun i ↦ by
      rw [Real.cos_sub, add_smul, mul_comm _ (Real.cos θ), mul_comm _ (Real.sin θ),
        ← smul_smul, ← smul_smul]
    rw [hcos_shift]
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.smul_sum]
    rfl
  · have hstep : ∀ i : Fin n,
        Real.sin (2 * Real.pi * m * i / n - θ) • x i =
          (-Real.sin θ) • (Real.cos (2 * Real.pi * m * i / n) • x i) +
            Real.cos θ • (Real.sin (2 * Real.pi * m * i / n) • x i) := fun i ↦ by
      rw [Real.sin_sub, sub_smul, mul_comm _ (Real.cos θ), mul_comm _ (Real.sin θ),
        ← smul_smul, ← smul_smul, sub_eq_add_neg, ← neg_smul, add_comm]
    rw [hsin_shift]
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.smul_sum]
    rfl

private lemma dft_diff_norm_sq {n : ℕ} (hn : 1 ≤ n) (x : Fin n → E) (k : ℕ) (m : Fin n) :
    let d : Fin n → E := fun j ↦ x ((finRotate n)^[k] j) - x j
    ‖dftCos d m‖ ^ 2 + ‖dftSin d m‖ ^ 2 =
      4 * Real.sin (m * k * Real.pi / n) ^ 2 * (‖dftCos x m‖ ^ 2 + ‖dftSin x m‖ ^ 2) := by
  intro d
  obtain ⟨hc, hs⟩ := dft_shift_pair hn x k m
  set θ : ℝ := 2 * Real.pi * m * k / n
  set u : E := dftCos x m
  set v : E := dftSin x m
  have hdc : dftCos d m = (Real.cos θ - 1) • u + Real.sin θ • v := by
    dsimp [d]
    rw [dftCos_sub, hc, sub_smul, one_smul]
    abel
  have hds : dftSin d m = (-Real.sin θ) • u + (Real.cos θ - 1) • v := by
    dsimp [d]
    rw [dftSin_sub, hs, sub_smul, one_smul]
    abel
  rw [hdc, hds, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq v]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]
  rw [real_inner_comm u v]
  have htrig : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 4 * Real.sin (m * k * Real.pi / n) ^ 2 := by
    have hc2 : Real.cos θ = 1 - 2 * Real.sin (m * k * Real.pi / n) ^ 2 := by
      have h2 := Real.cos_two_mul' (m * k * Real.pi / n)
      rw [show 2 * (m * k * Real.pi / n) = θ by dsimp [θ]; ring] at h2
      linarith [Real.sin_sq_add_cos_sq (m * k * Real.pi / n)]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  linear_combination (⟪u, u⟫ + ⟪v, v⟫) * htrig

private lemma stepChordSqSum_dft_eq {P : Type*} [MetricSpace P] [NormedAddTorsor E P]
    {n : ℕ} (hn : 1 ≤ n) (poly : Polygon P n) (p₀ : P) (k : ℕ) :
    (n : ℝ) * poly.stepChordSqSum k =
      ∑ m : Fin n, 4 * Real.sin (m * k * Real.pi / n) ^ 2 *
        (‖dftCos (fun j ↦ poly j -ᵥ p₀) m‖ ^ 2 + ‖dftSin (fun j ↦ poly j -ᵥ p₀) m‖ ^ 2) := by
  let x : Fin n → E := fun j ↦ poly j -ᵥ p₀
  have hsum : poly.stepChordSqSum k = ∑ j : Fin n, ‖x ((finRotate n)^[k] j) - x j‖ ^ 2 := by
    rw [stepChordSqSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dist_comm, dist_eq_norm_vsub E, vsub_sub_vsub_cancel_right]
  rw [hsum, ← dft_parseval hn]
  exact Finset.sum_congr rfl fun m _ ↦ dft_diff_norm_sq hn x k m

end RealDFT

section LukoQuadraticTheorems

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace P] [NormedAddTorsor E P]

include E in
/-- **Lükő quadratic step-chord inequality**: for any polygon `poly : Polygon P n` (`3 ≤ n`)
and `1 ≤ k ≤ n / 2`,
`poly.stepChordSqSum k ≤ (sin (k * π / n) / sin (π / n)) ^ 2 * ∑ i, poly.edgeLength i ^ 2`. -/
theorem stepChordSqSum_le_of_sum_edgeLength_sq {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n / 2) (poly : Polygon P n) :
    poly.stepChordSqSum k ≤
      (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 *
        ∑ i : Fin n, poly.edgeLength i ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let p₀ : P := poly ⟨0, by omega⟩
  let x : Fin n → E := fun j ↦ poly j -ᵥ p₀
  have hk_sum := stepChordSqSum_dft_eq hn1 poly p₀ k
  have h1_sum := stepChordSqSum_dft_eq hn1 poly p₀ 1
  rw [stepChordSqSum_one] at h1_sum
  have hterm : ∀ m : Fin n,
      4 * Real.sin (m * k * Real.pi / n) ^ 2 * (‖dftCos x m‖ ^ 2 + ‖dftSin x m‖ ^ 2) ≤
        (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 *
          (4 * Real.sin (m * (1 : ℕ) * Real.pi / n) ^ 2 *
            (‖dftCos x m‖ ^ 2 + ‖dftSin x m‖ ^ 2)) := fun m ↦ by
    rcases Nat.eq_zero_or_pos m.val with hm0 | hm_pos
    · simp [hm0]
    · have hker := sin_mul_sq_le_ratio_mul_sin_sq hn hk1 hk2 hm_pos m.isLt
      have hnn : 0 ≤ 4 * (‖dftCos x m‖ ^ 2 + ‖dftSin x m‖ ^ 2) := by positivity
      calc
        4 * Real.sin (m * k * Real.pi / n) ^ 2 * (‖dftCos x m‖ ^ 2 + ‖dftSin x m‖ ^ 2)
          = (4 * (‖dftCos x m‖ ^ 2 + ‖dftSin x m‖ ^ 2)) * Real.sin (m * k * Real.pi / n) ^ 2 := by
            ring
        _ ≤ (4 * (‖dftCos x m‖ ^ 2 + ‖dftSin x m‖ ^ 2)) *
              ((Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 *
                Real.sin (m * Real.pi / n) ^ 2) := mul_le_mul_of_nonneg_left hker hnn
        _ = (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 *
              (4 * Real.sin (m * (1 : ℕ) * Real.pi / n) ^ 2 *
                (‖dftCos x m‖ ^ 2 + ‖dftSin x m‖ ^ 2)) := by
            simp only [Nat.cast_one, mul_one]; ring
  have hle : (n : ℝ) * poly.stepChordSqSum k ≤
      (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 *
        ((n : ℝ) * ∑ i : Fin n, poly.edgeLength i ^ 2) := by
    rw [hk_sum, h1_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ ↦ hterm m
  nlinarith

include E in
/-- **Lükő quadratic bound for unit-bounded edges**: if `3 ≤ n`, `1 ≤ k ≤ n / 2`, and
`∀ i, poly.edgeLength i ≤ 1`, then
`poly.stepChordSqSum k ≤ (sin (k * π / n) / sin (π / n)) ^ 2 * n`. -/
theorem stepChordSqSum_le_of_edgeLength_le_one {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n / 2) {poly : Polygon P n} (hedge : ∀ i : Fin n, poly.edgeLength i ≤ 1) :
    poly.stepChordSqSum k ≤
      (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 * n := by
  have hsum : ∑ i : Fin n, poly.edgeLength i ^ 2 ≤ n := by
    calc
      ∑ i : Fin n, poly.edgeLength i ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hnn := poly.edgeLength_nonneg i
        nlinarith [hedge i]
      _ = n := by simp
  have hratio : 0 ≤ (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 := sq_nonneg _
  calc
    poly.stepChordSqSum k ≤
        (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 *
          ∑ i : Fin n, poly.edgeLength i ^ 2 :=
      stepChordSqSum_le_of_sum_edgeLength_sq hn hk1 hk2 poly
    _ ≤ (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 * n :=
      mul_le_mul_of_nonneg_left hsum hratio

include E in
/-- Any affine image of `Polygon.unitRegular n 0 0` (`3 ≤ n`) satisfies exact proportionality
`stepChordSqSum k = (sin (k * π / n) / sin (π / n)) ^ 2 * ∑ i, edgeLength i ^ 2`. -/
theorem stepChordSqSum_eq_of_affineMap_unitRegular {n k : ℕ} (hn : 3 ≤ n)
    (τ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] P) :
    ((unitRegular n 0 0).map τ).stepChordSqSum k =
      (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 *
        ∑ i : Fin n, ((unitRegular n 0 0).map τ).edgeLength i ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hsin := sin_pi_div_pos' (by omega : 2 ≤ n)
  let R := unitRegularRadius n
  let u₀ : E := τ.linear (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  let u₁ : E := τ.linear (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  have hformula : ∀ m : ℕ, ((unitRegular n 0 0).map τ).stepChordSqSum m =
      2 * (n : ℝ) * R ^ 2 * Real.sin (m * Real.pi / n) ^ 2 * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2) := by
    intro m
    rw [stepChordSqSum_def]
    have hndiv : ¬ (n : ℤ) ∣ (2 * (1 : ℤ)) := by
      rintro ⟨q, hq⟩
      have hge : (3 : ℤ) ≤ n := by exact_mod_cast hn
      rcases le_or_gt q 0 with hq0 | hq0 <;> nlinarith
    have hdiff : ∀ j : Fin n,
        dist (((unitRegular n 0 0).map τ) j)
          (((unitRegular n 0 0).map τ) ((finRotate n)^[m] j)) ^ 2 =
          4 * R ^ 2 * Real.sin (m * Real.pi / n) ^ 2 *
            ‖(-Real.sin (2 * Real.pi * j / n + m * Real.pi / n)) • u₀ +
              Real.cos (2 * Real.pi * j / n + m * Real.pi / n) • u₁‖ ^ 2 := fun j ↦ by
      rw [dist_comm, dist_eq_norm_vsub E, map_apply, map_apply, ← AffineMap.linear_apply_vsub,
        vsub_eq_sub, unitRegular_step_sub (by omega) j m, map_smul, map_add, map_smul, map_smul,
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      change (2 * R * Real.sin (m * Real.pi / n)) ^ 2 * _ = _
      ring
    simp_rw [hdiff, ← Finset.mul_sum]
    have hnorm_sum : ∑ j : Fin n,
        ‖(-Real.sin (2 * Real.pi * j / n + m * Real.pi / n)) • u₀ +
          Real.cos (2 * Real.pi * j / n + m * Real.pi / n) • u₁‖ ^ 2 =
        (n : ℝ) / 2 * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2) := by
      have hexp : ∀ j : Fin n,
          ‖(-Real.sin (2 * Real.pi * j / n + m * Real.pi / n)) • u₀ +
            Real.cos (2 * Real.pi * j / n + m * Real.pi / n) • u₁‖ ^ 2 =
            Real.sin (m * Real.pi / n + 2 * Real.pi * (1 : ℤ) * j / n) ^ 2 * ‖u₀‖ ^ 2 +
            Real.cos (m * Real.pi / n + 2 * Real.pi * (1 : ℤ) * j / n) ^ 2 * ‖u₁‖ ^ 2 -
            (Real.cos (m * Real.pi / n + 2 * Real.pi * (1 : ℤ) * j / n) *
              Real.sin (m * Real.pi / n + 2 * Real.pi * (1 : ℤ) * j / n)) *
              (2 * ⟪u₀, u₁⟫) := fun j ↦ by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq u₀,
          ← real_inner_self_eq_norm_sq u₁]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          starRingEnd_apply, star_trivial, real_inner_comm u₁ u₀]
        have harg : 2 * Real.pi * (j : ℝ) / n + m * Real.pi / n =
            m * Real.pi / n + 2 * Real.pi * (1 : ℤ) * j / n := by push_cast; ring
        rw [harg]
        ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        sum_sin_sq_shift hn1 (m * Real.pi / n) hndiv,
        sum_cos_sq_shift hn1 (m * Real.pi / n) hndiv,
        sum_cos_mul_sin_shift hn1 (m * Real.pi / n) hndiv]
      ring
    rw [hnorm_sum]
    ring
  rw [hformula k, ← stepChordSqSum_one, hformula 1]
  simp only [Nat.cast_one, one_mul, div_pow]
  field_simp [hsin.ne']

include E in
/-- **Lükő Theorem III equality characterization**: for `4 ≤ n`, `2 ≤ k ≤ n / 2`, and
`∀ i, poly.edgeLength i ≤ 1`,
`poly.stepChordSqSum k = (sin (k * π / n) / sin (π / n)) ^ 2 * n` iff all edges of `poly` have
length `1` and `poly` is an affine image of `Polygon.unitRegular n 0 0`. -/
theorem stepChordSqSum_eq_iff_exists_affineMap_unitRegular {n k : ℕ} (hn : 4 ≤ n) (hk1 : 2 ≤ k)
    (hk2 : k ≤ n / 2) {poly : Polygon P n} (hedge : ∀ i : Fin n, poly.edgeLength i ≤ 1) :
    poly.stepChordSqSum k = (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 * n ↔
      (∀ i : Fin n, poly.edgeLength i = 1) ∧
        ∃ τ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] P, poly = (unitRegular n 0 0).map τ := by
  have hn1 : 1 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsin := sin_pi_div_pos' (by omega : 2 ≤ n)
  have hsink_pos : 0 < Real.sin (k * Real.pi / n) := sin_mul_pi_div_pos (by omega) (by omega)
  have hratio_pos : 0 < (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 :=
    sq_pos_of_pos (div_pos hsink_pos hsin)
  refine ⟨fun heq ↦ ?_, fun ⟨he1, τ, hmap⟩ ↦ ?_⟩
  · have hstep1 := stepChordSqSum_le_of_sum_edgeLength_sq hn3 (by omega : 1 ≤ k) hk2 poly
    have hsum_le : ∑ i : Fin n, poly.edgeLength i ^ 2 ≤ n := by
      calc
        ∑ i : Fin n, poly.edgeLength i ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hnn := poly.edgeLength_nonneg i
          nlinarith [hedge i]
        _ = n := by simp
    have hsum_eq : ∑ i : Fin n, poly.edgeLength i ^ 2 = n := by nlinarith
    have he1 : ∀ i : Fin n, poly.edgeLength i = 1 := fun i ↦ by
      have hterm_le : ∀ j ∈ (Finset.univ : Finset (Fin n)), poly.edgeLength j ^ 2 ≤ (1 : ℝ) :=
        fun j _ ↦ by have hnn := poly.edgeLength_nonneg j; nlinarith [hedge j]
      have hsum_eq' : ∑ j : Fin n, poly.edgeLength j ^ 2 = ∑ _j : Fin n, (1 : ℝ) := by
        simpa using hsum_eq
      have hi_sq : poly.edgeLength i ^ 2 = 1 :=
        (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq' i (Finset.mem_univ i)
      nlinarith [poly.edgeLength_nonneg i, hedge i]
    let p₀ : P := poly ⟨0, by omega⟩
    let x : Fin n → E := fun j ↦ poly j -ᵥ p₀
    have hk_sum := stepChordSqSum_dft_eq hn1 poly p₀ k
    have h1_sum := stepChordSqSum_dft_eq hn1 poly p₀ 1
    rw [stepChordSqSum_one, hsum_eq] at h1_sum
    have hdiff_zero : ∑ m : Fin n,
        ((Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 *
            (4 * Real.sin (m * (1 : ℕ) * Real.pi / n) ^ 2) -
          4 * Real.sin (m * k * Real.pi / n) ^ 2) *
          (‖dftCos x m‖ ^ 2 + ‖dftSin x m‖ ^ 2) = 0 := by
      have hlhs : (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 *
          ((n : ℝ) * n) - (n : ℝ) * poly.stepChordSqSum k = 0 := by
        rw [heq]; ring
      rw [h1_sum, hk_sum, Finset.mul_sum, ← Finset.sum_sub_distrib] at hlhs
      dsimp only [x]
      exact (hlhs.symm.trans (Finset.sum_congr rfl fun m _ ↦ by ring)).symm
    have hcoeff_nn : ∀ m : Fin n,
        0 ≤ ((Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 *
            (4 * Real.sin (m * (1 : ℕ) * Real.pi / n) ^ 2) -
          4 * Real.sin (m * k * Real.pi / n) ^ 2) *
          (‖dftCos x m‖ ^ 2 + ‖dftSin x m‖ ^ 2) := fun m ↦ by
      rcases Nat.eq_zero_or_pos m.val with hm0 | hm_pos
      · simp [hm0]
      · have hker := sin_mul_sq_le_ratio_mul_sin_sq hn3 (by omega) hk2 hm_pos m.isLt
        simp only [Nat.cast_one, mul_one]
        exact mul_nonneg (by linarith) (by positivity)
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hcoeff_nn m).mp hdiff_zero
    have hmid_zero : ∀ m : Fin n, 2 ≤ m.val → m.val ≤ n - 2 →
        dftCos x m = 0 ∧ dftSin x m = 0 := fun m hm1 hm2 ↦ by
      have hker_lt := sin_mul_sq_lt_ratio_mul_sin_sq hn hk1 hk2 hm1 hm2
      have hprod := hterm0 m (Finset.mem_univ m)
      have hpos : 0 < (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 *
          (4 * Real.sin (m * (1 : ℕ) * Real.pi / n) ^ 2) -
          4 * Real.sin (m * k * Real.pi / n) ^ 2 := by
        simp only [Nat.cast_one, mul_one]
        linarith
      have hnorm0 : ‖dftCos x m‖ ^ 2 + ‖dftSin x m‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hprod).resolve_left hpos.ne'
      have hc0 : ‖dftCos x m‖ = 0 := by
        nlinarith [norm_nonneg (dftCos x m), norm_nonneg (dftSin x m)]
      have hs0 : ‖dftSin x m‖ = 0 := by
        nlinarith [norm_nonneg (dftCos x m), norm_nonneg (dftSin x m)]
      exact ⟨norm_eq_zero.mp hc0, norm_eq_zero.mp hs0⟩
    let m₀ : Fin n := ⟨0, by omega⟩
    let m₁ : Fin n := ⟨1, by omega⟩
    let mₙ : Fin n := ⟨n - 1, by omega⟩
    have h01 : m₀ ≠ m₁ := by simp [m₀, m₁, Fin.ext_iff]
    have h0n : m₀ ≠ mₙ := by simp [m₀, mₙ, Fin.ext_iff]; omega
    have h1n : m₁ ≠ mₙ := by simp [m₁, mₙ, Fin.ext_iff]; omega
    let c₀ : E := (n : ℝ)⁻¹ • dftCos x m₀
    let a : E := (n : ℝ)⁻¹ • (dftCos x m₁ + dftCos x mₙ)
    let b : E := (n : ℝ)⁻¹ • (dftSin x m₁ - dftSin x mₙ)
    have hx_trig : ∀ j : Fin n,
        x j = c₀ + Real.cos (2 * Real.pi * j / n) • a + Real.sin (2 * Real.pi * j / n) • b := by
      intro j
      have hinv := dft_inverse_real hn1 x j
      let S : Finset (Fin n) := {m₀, m₁, mₙ}
      have hsub : ∑ m : Fin n, (Real.cos (2 * Real.pi * m * j / n) • dftCos x m +
            Real.sin (2 * Real.pi * m * j / n) • dftSin x m) =
          ∑ m ∈ S, (Real.cos (2 * Real.pi * m * j / n) • dftCos x m +
            Real.sin (2 * Real.pi * m * j / n) • dftSin x m) := by
        refine (Finset.sum_subset (Finset.subset_univ S) fun m _ hmS ↦ ?_).symm
        have hne0 : m ≠ m₀ := fun h ↦ hmS (h ▸ Finset.mem_insert_self _ _)
        have hne1 : m ≠ m₁ := fun h ↦
          hmS (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self _ _))
        have hnen : m ≠ mₙ := fun h ↦
          hmS (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (h ▸ Finset.mem_singleton_self _)))
        have hmv0 : m.val ≠ 0 := fun h ↦ hne0 (Fin.ext h)
        have hmv1 : m.val ≠ 1 := fun h ↦ hne1 (Fin.ext h)
        have hmvn : m.val ≠ n - 1 := fun h ↦ hnen (Fin.ext h)
        obtain ⟨hc, hs⟩ := hmid_zero m (by omega) (by have := m.isLt; omega)
        simp [hc, hs]
      rw [hsub] at hinv
      have hS_eval : ∑ m ∈ S, (Real.cos (2 * Real.pi * m * j / n) • dftCos x m +
            Real.sin (2 * Real.pi * m * j / n) • dftSin x m) =
          dftCos x m₀ + Real.cos (2 * Real.pi * j / n) • (dftCos x m₁ + dftCos x mₙ) +
            Real.sin (2 * Real.pi * j / n) • (dftSin x m₁ - dftSin x mₙ) := by
        simp only [S]
        rw [Finset.sum_insert (by simp [h01, h0n]), Finset.sum_insert (by simp [h1n]),
          Finset.sum_singleton]
        have hmn_val : (mₙ : ℝ) = (n : ℝ) - 1 := by
          simp only [mₙ]; rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
        have hcos_n : Real.cos (2 * Real.pi * mₙ * j / n) = Real.cos (2 * Real.pi * j / n) := by
          rw [hmn_val, show 2 * Real.pi * ((n : ℝ) - 1) * j / n =
            (-(2 * Real.pi * j / n)) + (j.val : ℤ) * (2 * Real.pi) by
            push_cast; field_simp [hn_pos.ne']; ring,
            Real.cos_add_int_mul_two_pi, Real.cos_neg]
        have hsin_n : Real.sin (2 * Real.pi * mₙ * j / n) = -Real.sin (2 * Real.pi * j / n) := by
          rw [hmn_val, show 2 * Real.pi * ((n : ℝ) - 1) * j / n =
            (-(2 * Real.pi * j / n)) + (j.val : ℤ) * (2 * Real.pi) by
            push_cast; field_simp [hn_pos.ne']; ring,
            Real.sin_add_int_mul_two_pi, Real.sin_neg]
        have hm0v : (m₀ : ℝ) = 0 := by simp [m₀]
        have hm1v : (m₁ : ℝ) = 1 := by simp [m₁]
        rw [hm0v, hm1v, hcos_n, hsin_n]
        simp only [mul_zero, zero_mul, zero_div, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
          add_zero, mul_one, neg_smul, smul_add, smul_sub]
        abel
      rw [hS_eval] at hinv
      have hsc := congrArg ((n : ℝ)⁻¹ • ·) hinv.symm
      rw [smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul] at hsc
      rw [hsc, smul_add, smul_add, smul_comm (n : ℝ)⁻¹ (Real.cos _),
        smul_comm (n : ℝ)⁻¹ (Real.sin _)]
    let R := unitRegularRadius n
    have hR : R ≠ 0 := (unitRegularRadius_pos (by omega)).ne'
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E :=
      { toFun := fun v ↦ (R⁻¹ * v 0) • a + (R⁻¹ * v 1) • b
        map_add' := fun v w ↦ by simp only [PiLp.add_apply, mul_add, add_smul]; abel
        map_smul' := fun r v ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
          congr 2 <;> ring }
    let τ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] P :=
      { toFun := fun p ↦ (L p + c₀) +ᵥ p₀
        linear := L
        map_vadd' := fun p v ↦ by
          change (L (v +ᵥ p) + c₀) +ᵥ p₀ = L v +ᵥ ((L p + c₀) +ᵥ p₀)
          rw [vadd_eq_add, map_add, vadd_vadd]
          congr 1
          abel }
    refine ⟨he1, τ, ext fun j ↦ ?_⟩
    apply vsub_left_cancel (p := p₀)
    rw [map_apply]
    symm
    rw [show τ (unitRegular n 0 0 j) = (L (unitRegular n 0 0 j) + c₀) +ᵥ p₀ from rfl,
      vadd_vsub, show poly j -ᵥ p₀ = x j from rfl, hx_trig j]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, unitRegular_def, regular_apply,
      PiLp.zero_apply, zero_add, ↓reduceIte, Fin.isValue,
      show ¬((1 : Fin 2) = 0) by decide, R]
    rw [inv_mul_cancel_left₀ hR, inv_mul_cancel_left₀ hR]
    abel
  · subst hmap
    rw [stepChordSqSum_eq_of_affineMap_unitRegular hn3 τ]
    have hsum : ∑ i : Fin n, ((unitRegular n 0 0).map τ).edgeLength i ^ 2 = n := by
      simp_rw [he1, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum]

end LukoQuadraticTheorems

end LukoQuadratic

/-! ### Section 3: Equilateral Affine-Regular Rigidity (`5 ≤ n`) -/

section AffineRigidity

private lemma cos_sin_fin_neg {n : ℕ} (k : Fin n) :
    Real.cos (2 * Real.pi * ((-k : Fin n) : ℕ) / n) = Real.cos (2 * Real.pi * k / n) ∧
      Real.sin (2 * Real.pi * ((-k : Fin n) : ℕ) / n) = -Real.sin (2 * Real.pi * k / n) := by
  rcases n with _ | m
  · exact k.elim0
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hn0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hval : ((-k : Fin (m + 1)) : ℕ) = (m + 1) - (k : ℕ) := by
    rw [Fin.val_neg]; simp [hk0]
  have hang : 2 * Real.pi * ((-k : Fin (m + 1)) : ℕ) / (m + 1 : ℕ) =
      (-(2 * Real.pi * k / (m + 1 : ℕ))) + (1 : ℤ) * (2 * Real.pi) := by
    rw [hval, Nat.cast_sub k.isLt.le]
    push_cast
    field_simp [hn0]
    ring
  exact ⟨by rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_neg],
    by rw [hang, Real.sin_add_int_mul_two_pi, Real.sin_neg]⟩

/-- **Equilateral affine-regular rigidity**: for `5 ≤ n`, any affine map
`τ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] P` carrying `Polygon.unitRegular n 0 0` to a polygon with all
edges of length `1` is an isometry. -/
theorem isometry_of_isEquilateral_map_unitRegular {E P : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace P] [NormedAddTorsor E P]
    {n : ℕ} (hn : 5 ≤ n) {τ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] P}
    (hedge : ∀ i : Fin n, ((unitRegular n 0 0).map τ).edgeLength i = 1) :
    Isometry τ := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsin := sin_pi_div_pos' (by omega : 2 ≤ n)
  let R := unitRegularRadius n
  let u₀ : E := τ.linear (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  let u₁ : E := τ.linear (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  have h2Rsin : 2 * R * Real.sin (Real.pi / n) = 1 := by
    dsimp [R]; rw [unitRegularRadius_def]; field_simp [hsin.ne']
  have hndiv2 : ¬ (n : ℤ) ∣ (2 : ℤ) := by
    rintro ⟨q, hq⟩
    have hge : (5 : ℤ) ≤ n := by exact_mod_cast hn
    rcases le_or_gt q 0 with hq0 | hq0 <;> nlinarith
  have hndiv4 : ¬ (n : ℤ) ∣ (2 * (2 : ℤ)) := by
    rintro ⟨q, hq⟩
    have hge : (5 : ℤ) ≤ n := by exact_mod_cast hn
    rcases le_or_gt q 0 with hq0 | hq0 <;> nlinarith
  have hedge_eval : ∀ j : Fin n,
      (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2) / 2 -
        (‖u₀‖ ^ 2 - ‖u₁‖ ^ 2) / 2 * Real.cos (2 * Real.pi / n + 2 * Real.pi * (2 : ℤ) * j / n) -
        ⟪u₀, u₁⟫ * Real.sin (2 * Real.pi / n + 2 * Real.pi * (2 : ℤ) * j / n) = 1 := by
    intro j
    have hsq : ((unitRegular n 0 0).map τ).edgeLength j ^ 2 = 1 := by rw [hedge j, one_pow]
    have hv : unitRegular n 0 0 (finRotate n j) - unitRegular n 0 0 j =
        (-Real.sin (2 * Real.pi * j / n + Real.pi / n)) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          Real.cos (2 * Real.pi * j / n + Real.pi / n) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      have h1 := unitRegular_step_sub (by omega : 2 ≤ n) j 1
      change unitRegular n 0 0 (finRotate n j) - unitRegular n 0 0 j = _ at h1
      rw [show 2 * unitRegularRadius n * Real.sin ((1 : ℕ) * Real.pi / n) = 1 by
        simpa [R] using h2Rsin, one_smul] at h1
      simpa only [Nat.cast_one, one_mul] using h1
    rw [edgeLength_eq_norm_edgeVec, edgeVec_def, map_apply, map_apply,
      ← AffineMap.linear_apply_vsub, vsub_eq_sub, hv, map_add, map_smul, map_smul,
      ← real_inner_self_eq_norm_sq] at hsq
    rw [show τ.linear (EuclideanSpace.basisFun (Fin 2) ℝ 0) = u₀ from rfl,
      show τ.linear (EuclideanSpace.basisFun (Fin 2) ℝ 1) = u₁ from rfl] at hsq
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq] at hsq
    have hu10_comm : ⟪u₁, u₀⟫ = ⟪u₀, u₁⟫ := real_inner_comm u₀ u₁
    rw [hu10_comm] at hsq
    set θ := 2 * Real.pi * j / n + Real.pi / n
    have hc2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
    have hs2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    have h2θ : 2 * θ = 2 * Real.pi / n + 2 * Real.pi * (2 : ℤ) * j / n := by
      dsimp [θ]; push_cast; ring
    rw [h2θ] at hc2 hs2
    have hid : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    linear_combination hsq - ((‖u₀‖ ^ 2 - ‖u₁‖ ^ 2) / 2) * hc2 - ⟪u₀, u₁⟫ * hs2 -
      ((‖u₀‖ ^ 2 + ‖u₁‖ ^ 2) / 2) * hid
  have hsum_all := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hedge_eval j
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_cos_shift_eq_zero hn1 (2 * Real.pi / n) hndiv2,
    sum_sin_shift_eq_zero hn1 (2 * Real.pi / n) hndiv2, mul_zero, sub_zero,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_all
  have htrace : ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 = 2 := by nlinarith
  have hlin0 : ∀ j : Fin n,
      ((‖u₀‖ ^ 2 - ‖u₁‖ ^ 2) / 2) * Real.cos (2 * Real.pi / n + 2 * Real.pi * (2 : ℤ) * j / n) +
        ⟪u₀, u₁⟫ * Real.sin (2 * Real.pi / n + 2 * Real.pi * (2 : ℤ) * j / n) = 0 := fun j ↦ by
    linarith [hedge_eval j, htrace]
  set α := (‖u₀‖ ^ 2 - ‖u₁‖ ^ 2) / 2
  set β := ⟪u₀, u₁⟫
  have hsq_sum : ∑ j : Fin n,
      (α * Real.cos (2 * Real.pi / n + 2 * Real.pi * (2 : ℤ) * j / n) +
        β * Real.sin (2 * Real.pi / n + 2 * Real.pi * (2 : ℤ) * j / n)) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hlin0 j, sq, mul_zero]
  have hsq_eval : ∑ j : Fin n,
      (α * Real.cos (2 * Real.pi / n + 2 * Real.pi * (2 : ℤ) * j / n) +
        β * Real.sin (2 * Real.pi / n + 2 * Real.pi * (2 : ℤ) * j / n)) ^ 2 =
      (n : ℝ) / 2 * (α ^ 2 + β ^ 2) := by
    have hexp : ∀ j : Fin n,
        (α * Real.cos (2 * Real.pi / n + 2 * Real.pi * (2 : ℤ) * j / n) +
          β * Real.sin (2 * Real.pi / n + 2 * Real.pi * (2 : ℤ) * j / n)) ^ 2 =
        α ^ 2 * Real.cos (2 * Real.pi / n + 2 * Real.pi * (2 : ℤ) * j / n) ^ 2 +
        β ^ 2 * Real.sin (2 * Real.pi / n + 2 * Real.pi * (2 : ℤ) * j / n) ^ 2 +
        2 * α * β * (Real.cos (2 * Real.pi / n + 2 * Real.pi * (2 : ℤ) * j / n) *
          Real.sin (2 * Real.pi / n + 2 * Real.pi * (2 : ℤ) * j / n)) := fun j ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_cos_sq_shift hn1 (2 * Real.pi / n) hndiv4,
      sum_sin_sq_shift hn1 (2 * Real.pi / n) hndiv4,
      sum_cos_mul_sin_shift hn1 (2 * Real.pi / n) hndiv4]
    ring
  rw [hsq_eval] at hsq_sum
  have hαβ : α ^ 2 + β ^ 2 = 0 := by nlinarith
  have hα0 : α = 0 := by nlinarith
  have hβ0 : β = 0 := by nlinarith
  have hu0_sq : ‖u₀‖ ^ 2 = 1 := by dsimp [α] at hα0; linarith
  have hu1_sq : ‖u₁‖ ^ 2 = 1 := by dsimp [α] at hα0; linarith
  have hu01 : ⟪u₀, u₁⟫ = 0 := hβ0
  have hu10 : ⟪u₁, u₀⟫ = 0 := (real_inner_comm u₀ u₁).trans hu01
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm_vsub E, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)),
    ← AffineMap.linear_apply_vsub]
  set v : EuclideanSpace ℝ (Fin 2) := x -ᵥ y
  have hv_exp : v = v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      v 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext c; fin_cases c <;> simp [EuclideanSpace.basisFun_apply]
  have hnorm_sq : ‖τ.linear v‖ ^ 2 = ‖v‖ ^ 2 := by
    conv_lhs => rw [hv_exp, map_add, map_smul, map_smul]
    change ‖v 0 • u₀ + v 1 • u₁‖ ^ 2 = ‖v‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, hu0_sq, hu1_sq, hu01, hu10]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq

/-- In `EuclideanSpace ℝ (Fin 2)`, any equilateral (`edgeLength = 1`) affine image of
`Polygon.unitRegular n 0 0` (`5 ≤ n`) is regular (`Polygon.IsRegular stdPlaneOrientation`). -/
theorem isRegular_of_eq_map_unitRegular {n : ℕ} (hn : 5 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (τ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hmap : poly = (unitRegular n 0 0).map τ)
    (hedge : ∀ i : Fin n, poly.edgeLength i = 1) :
    poly.IsRegular EuclideanGeometry.stdPlaneOrientation := by
  subst hmap
  have hiso := isometry_of_isEquilateral_map_unitRegular hn hedge
  let u₀ := τ.linear (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  let u₁ := τ.linear (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  have he_isom : ∀ v : EuclideanSpace ℝ (Fin 2), ‖τ.linear v‖ = ‖v‖ := fun v ↦ by
    have h := hiso.dist_eq v 0
    rwa [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), ← AffineMap.linear_apply_vsub,
      vsub_eq_sub, sub_zero, dist_zero_right] at h
  have hu0 : u₀ 0 ^ 2 + u₀ 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (he_isom (EuclideanSpace.basisFun (Fin 2) ℝ 0))
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two] at h
    simpa [u₀, EuclideanSpace.basisFun_apply] using h
  have hu1 : u₁ 0 ^ 2 + u₁ 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (he_isom (EuclideanSpace.basisFun (Fin 2) ℝ 1))
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two] at h
    simpa [u₁, EuclideanSpace.basisFun_apply] using h
  have hu01 : u₀ 0 * u₁ 0 + u₀ 1 * u₁ 1 = 0 := by
    have h := congrArg (· ^ 2)
      (he_isom (EuclideanSpace.basisFun (Fin 2) ℝ 0 + EuclideanSpace.basisFun (Fin 2) ℝ 1))
    rw [map_add, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two] at h
    simp only [PiLp.add_apply] at h
    change (u₀ 0 + u₁ 0) ^ 2 + (u₀ 1 + u₁ 1) ^ 2 = _ at h
    have hb00 : (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 = 1 := by
      simp [EuclideanSpace.basisFun_apply]
    have hb01 : (EuclideanSpace.basisFun (Fin 2) ℝ 0) 1 = 0 := by
      simp [EuclideanSpace.basisFun_apply]
    have hb10 : (EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 = 0 := by
      simp [EuclideanSpace.basisFun_apply]
    have hb11 : (EuclideanSpace.basisFun (Fin 2) ℝ 1) 1 = 1 := by
      simp [EuclideanSpace.basisFun_apply]
    simp only [hb00, hb01, hb10, hb11] at h
    norm_num at h
    linarith
  have hdet_sq : (u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0) ^ 2 = 1 := by
    nlinarith [sq_nonneg (u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0)]
  have hdet_cases : u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0 = 1 ∨ u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0 = -1 :=
    sq_eq_one_iff.mp hdet_sq
  have hlin_apply : ∀ x y : ℝ,
      τ.linear !₂[x, y] = x • u₀ + y • u₁ := fun x y ↦ by
    have hvec : !₂[x, y] =
        x • EuclideanSpace.basisFun (Fin 2) ℝ 0 + y • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      ext c; fin_cases c <;> simp [EuclideanSpace.basisFun_apply]
    rw [hvec, map_add, map_smul, map_smul]
  have hrot90 : ∀ v : EuclideanSpace ℝ (Fin 2),
      EuclideanGeometry.stdPlaneOrientation.rightAngleRotation v = !₂[-v 1, v 0] := fun v ↦ by
    apply ext_inner_right ℝ
    intro w
    rw [Orientation.inner_rightAngleRotation_left,
      EuclideanGeometry.stdPlaneOrientation_areaForm_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp
    ring
  rw [isRegular_iff, isPosRegular_iff, isPosRegular_iff]
  rcases hdet_cases with hdet1 | hdetm1
  · have hu1_0 : u₁ 0 = -u₀ 1 := by
      linear_combination -u₁ 0 * hu0 + u₀ 0 * hu01 - u₀ 1 * hdet1
    have hu1_1 : u₁ 1 = u₀ 0 := by
      linear_combination -u₁ 1 * hu0 + u₀ 1 * hu01 + u₀ 0 * hdet1
    left
    refine ⟨τ 0, unitRegularRadius n • u₀, fun k ↦ ?_⟩
    rw [map_apply, vadd_eq_add]
    have hk_eq : τ (unitRegular n 0 0 k) = τ 0 + τ.linear (unitRegular n 0 0 k) := by
      calc
        τ (unitRegular n 0 0 k) = τ (unitRegular n 0 0 k +ᵥ (0 : EuclideanSpace ℝ (Fin 2))) := by
          simp
        _ = τ.linear (unitRegular n 0 0 k) +ᵥ τ 0 := τ.map_vadd _ _
        _ = τ 0 + τ.linear (unitRegular n 0 0 k) := by simp [vadd_eq_add, add_comm]
    rw [hk_eq, add_comm (τ 0)]
    congr 1
    have hur : unitRegular n 0 0 k =
        !₂[unitRegularRadius n * Real.cos (2 * Real.pi * k / n),
          unitRegularRadius n * Real.sin (2 * Real.pi * k / n)] := by
      ext c; fin_cases c <;> simp [unitRegular_def, regular_apply]
    rw [hur, hlin_apply, Orientation.rotation_apply, map_smul, hrot90, Real.Angle.cos_coe,
      Real.Angle.sin_coe]
    ext c
    fin_cases c <;> simp [hu1_0, hu1_1] <;> ring
  · have hu1_0 : u₁ 0 = u₀ 1 := by
      linear_combination -u₁ 0 * hu0 + u₀ 0 * hu01 - u₀ 1 * hdetm1
    have hu1_1 : u₁ 1 = -u₀ 0 := by
      linear_combination -u₁ 1 * hu0 + u₀ 1 * hu01 + u₀ 0 * hdetm1
    right
    refine ⟨τ 0, unitRegularRadius n • u₀, fun k ↦ ?_⟩
    rw [reverse_apply, map_apply, vadd_eq_add]
    have hk_eq : τ (unitRegular n 0 0 (-k)) = τ 0 + τ.linear (unitRegular n 0 0 (-k)) := by
      calc
        τ (unitRegular n 0 0 (-k)) =
            τ (unitRegular n 0 0 (-k) +ᵥ (0 : EuclideanSpace ℝ (Fin 2))) := by
          simp
        _ = τ.linear (unitRegular n 0 0 (-k)) +ᵥ τ 0 := τ.map_vadd _ _
        _ = τ 0 + τ.linear (unitRegular n 0 0 (-k)) := by simp [vadd_eq_add, add_comm]
    rw [hk_eq, add_comm (τ 0)]
    congr 1
    obtain ⟨hcos_neg, hsin_neg⟩ := cos_sin_fin_neg k
    have hur : unitRegular n 0 0 (-k) =
        !₂[unitRegularRadius n * Real.cos (2 * Real.pi * k / n),
          -(unitRegularRadius n * Real.sin (2 * Real.pi * k / n))] := by
      ext c; fin_cases c <;> simp [unitRegular_def, regular_apply, hcos_neg, hsin_neg]
    rw [hur, hlin_apply, Orientation.rotation_apply, map_smul, hrot90, Real.Angle.cos_coe,
      Real.Angle.sin_coe]
    ext c
    fin_cases c <;> simp [hu1_0, hu1_1] <;> ring

end AffineRigidity

end Polygon
