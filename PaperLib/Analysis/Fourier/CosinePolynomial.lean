/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nonnegative Trigonometric Cosine Polynomials and Fourier Coefficient Bounds

This module develops real trigonometric cosine polynomials $\sum_{k=0}^n c_k \cos(k \theta)$ on
$[0, \pi]$, their $L^2([0, \pi])$ orthogonality and Fourier coefficient extraction formulas, and the
Fejér / Gluchoff–Hartmann coefficient bounds $|c_k| \le 2 c_0$ and $|c_k| < 2 c_0$ ($1 \le k \le n$)
for nonnegative cosine polynomials on $[0, \pi]$. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Real.cosPolyEval`: evaluation $\sum_{k=0}^n c_k \cos(k \theta)$ of a trigonometric cosine
  polynomial of degree at most `n`.

## Main results

* `Real.cosPolyEval_def`, `Real.cosPolyEval_zero`, `Real.continuous_cosPolyEval`: definitional
  expansion, degree-zero evaluation, and continuity on `ℝ`.
* `Real.integral_cos_mul_cos_Icc_pi`, `Real.cosPolyEval_coeff_zero`, `Real.cosPolyEval_coeff_pos`:
  $L^2([0, \pi])$ orthogonality of $\{\cos(k \theta)\}_{k \in \mathbb{N}}$ and Fourier projection
  formulas for `c 0` and `c k` ($1 \le k \le n$).
* `Real.abs_cosPolyCoeff_le_two_mul_const`, `Real.abs_cosPolyCoeff_lt_two_mul_const`,
  `Real.abs_cosPolyCoeff_lt_two_mul_const_of_ne_zero`,
  `Real.abs_cosPolyCoeff_lt_two_mul_const_of_pos`: non-strict and strict coefficient bounds
  $|c_k| \le 2 c_0$ and $|c_k| < 2 c_0$ for nonnegative cosine polynomials on $[0, \pi]$.
* `Real.cosPolyCoeff_witness`: concrete witness $1 + \cos \theta \ge 0$ on $[0, \pi]$.

## References

* A. Gluchoff and F. Hartmann, *Univalent Polynomials and Non Negative Trigonometric Sums*,
  Amer. Math. Monthly **105** (1998), no. 6, 508–522.
* G. Brown, K.-Y. Wang, and D. C. Wilson, *Positivity of some basic cosine sums*, Math. Proc.
  Cambridge Philos. Soc. **114** (1993), no. 3, 383–391, `doi:10.1017/s030500410007167x`.
* A. M. Odlyzko, *Minima of Cosine Sums and Maxima of Polynomials on the Unit Circle*, J. London
  Math. Soc. (2) **26** (1982), no. 3, 412–420, `doi:10.1112/jlms/s2-26.3.412`.
* B. Dumitrescu, *Positive Trigonometric Polynomials and Signal Processing Applications*, Springer,
  2017, `doi:10.1007/978-3-319-53688-0`.
* D. Jackson, *Fourier Series and Orthogonal Polynomials*, American Mathematical Society, 1941,
  `doi:10.5948/upo9781614440062`.
* H. Groemer, *Geometric Applications of Fourier Series and Spherical Harmonics*, Cambridge
  University Press, 1996, `doi:10.1017/cbo9780511530005`.
* Xianyi Zeng, *On the Stability Barrier of Hermite Type Discretizations of Advection
  Equations*, arXiv:2505.05792 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Topology

namespace Real

/-- Evaluation of a trigonometric cosine polynomial $\sum_{k=0}^n c_k \cos(k \theta)$. -/
@[expose] noncomputable def cosPolyEval (n : ℕ) (c : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), c k * Real.cos (k * θ)

/-- Definitional expansion of `Real.cosPolyEval`. -/
theorem cosPolyEval_def (n : ℕ) (c : ℕ → ℝ) (θ : ℝ) :
    cosPolyEval n c θ = ∑ k ∈ Finset.range (n + 1), c k * Real.cos (k * θ) := rfl

/-- Evaluation of a degree-`0` trigonometric cosine polynomial reduces to `c 0`. -/
@[simp, grind =]
theorem cosPolyEval_zero (c : ℕ → ℝ) (θ : ℝ) : cosPolyEval 0 c θ = c 0 := by
  simp [cosPolyEval_def]

/-- `Real.cosPolyEval n c` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_cosPolyEval (n : ℕ) (c : ℕ → ℝ) : Continuous (cosPolyEval n c) := by
  unfold cosPolyEval
  fun_prop

private lemma integral_cos_mul_Icc_pi {α : ℝ} (hα : α ≠ 0) (hsin : Real.sin (α * π) = 0) :
    ∫ θ in (0 : ℝ)..π, Real.cos (α * θ) = 0 := by
  have h :=
    intervalIntegral.integral_comp_mul_left (fun t : ℝ ↦ Real.cos t) hα (a := 0) (b := π)
  rw [mul_zero, integral_cos, Real.sin_zero, sub_zero, hsin, smul_zero] at h
  exact h

/-- $L^2([0, \pi])$ orthogonality of $\cos(m\theta)$ and $\cos(n\theta)$ for
$m, n \in \mathbb{N}$. -/
theorem integral_cos_mul_cos_Icc_pi (m n : ℕ) :
    ∫ θ in (0 : ℝ)..π, Real.cos (m * θ) * Real.cos (n * θ) =
      if m = n then (if m = 0 then π else π / 2) else 0 := by
  have hprod : ∀ θ : ℝ, Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) =
      (Real.cos (((m + n : ℕ) : ℝ) * θ) + Real.cos (((m : ℤ) - (n : ℤ) : ℤ) * θ)) / 2 := by
    intro θ
    have h1 := Real.cos_add ((m : ℝ) * θ) ((n : ℝ) * θ)
    have h2 := Real.cos_sub ((m : ℝ) * θ) ((n : ℝ) * θ)
    rw [show (m : ℝ) * θ + (n : ℝ) * θ = ((m + n : ℕ) : ℝ) * θ by push_cast; ring] at h1
    rw [show (m : ℝ) * θ - (n : ℝ) * θ = (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ by
      push_cast; ring] at h2
    linarith
  simp_rw [hprod, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, sub_self, Int.cast_zero, zero_mul, Real.cos_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    by_cases hm0 : m = 0
    · subst hm0
      simp
    · simp only [hm0, ↓reduceIte]
      have hα : ((m + m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [integral_cos_mul_Icc_pi hα (Real.sin_nat_mul_pi (m + m)), zero_add]
  · simp only [hmn, ↓reduceIte]
    have hα1 : ((m + n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hα2 : (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    rw [integral_cos_mul_Icc_pi hα1 (Real.sin_nat_mul_pi (m + n)),
      integral_cos_mul_Icc_pi hα2 (Real.sin_int_mul_pi ((m : ℤ) - (n : ℤ)))]
    ring

private lemma integral_cosPolyEval_mul_cos (n m : ℕ) (c : ℕ → ℝ) (hmn : m ≤ n) :
    ∫ θ in (0 : ℝ)..π, cosPolyEval n c θ * Real.cos (m * θ) =
      c m * (if m = 0 then π else π / 2) := by
  have hsum : ∀ θ : ℝ, cosPolyEval n c θ * Real.cos (m * θ) =
      ∑ k ∈ Finset.range (n + 1), c k * (Real.cos (k * θ) * Real.cos (m * θ)) := fun θ ↦ by
    rw [cosPolyEval_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
  simp_rw [hsum]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (∫ θ in (0 : ℝ)..π, c k * (Real.cos (k * θ) * Real.cos (m * θ))) =
        c k * (if k = m then (if k = 0 then π else π / 2) else 0) := fun k _ ↦ by
    rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos_Icc_pi]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single m]
  · simp
  · intro k _ hkm
    simp [hkm]
  · intro hm_mem
    exact absurd (Finset.mem_range.mpr (by omega)) hm_mem

/-- Extraction of the constant coefficient $c_0$ of a cosine polynomial by integration on
$[0, \pi]$. -/
theorem cosPolyEval_coeff_zero (n : ℕ) (c : ℕ → ℝ) :
    c 0 = (1 / π) * ∫ θ in (0 : ℝ)..π, cosPolyEval n c θ := by
  have h := integral_cosPolyEval_mul_cos n 0 c (Nat.zero_le n)
  simp only [CharP.cast_eq_zero, zero_mul, Real.cos_zero, mul_one, ↓reduceIte] at h
  rw [h]
  field_simp [Real.pi_ne_zero]

/-- Extraction of the $k$-th cosine coefficient $c_k$ ($1 \le k \le n$) by $L^2([0, \pi])$
projection. -/
theorem cosPolyEval_coeff_pos (n : ℕ) (c : ℕ → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    c k = (2 / π) * ∫ θ in (0 : ℝ)..π, cosPolyEval n c θ * Real.cos (k * θ) := by
  have h := integral_cosPolyEval_mul_cos n k c hkn
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ↓reduceIte] at h
  rw [h]
  field_simp [Real.pi_ne_zero]

private lemma integral_cosPolyEval_eq_pi_mul_coeff_zero (n : ℕ) (c : ℕ → ℝ) :
    (∫ θ in (0 : ℝ)..π, cosPolyEval n c θ) = π * c 0 := by
  have h := cosPolyEval_coeff_zero n c
  field_simp [Real.pi_ne_zero] at h ⊢
  linarith

/-- For a cosine polynomial nonnegative on $[0, \pi]$, every higher coefficient satisfies
$|c_k| \le 2 c_0$. -/
theorem abs_cosPolyCoeff_le_two_mul_const {n : ℕ} {c : ℕ → ℝ}
    (hnonneg : ∀ θ ∈ Set.Icc (0 : ℝ) π, 0 ≤ cosPolyEval n c θ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    |c k| ≤ 2 * c 0 := by
  rw [cosPolyEval_coeff_pos n c hk1 hkn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / π)]
  have habs : |∫ θ in (0 : ℝ)..π, cosPolyEval n c θ * Real.cos (k * θ)| ≤
      ∫ θ in (0 : ℝ)..π, |cosPolyEval n c θ * Real.cos (k * θ)| :=
    intervalIntegral.abs_integral_le_integral_abs Real.pi_nonneg
  have hmono : (∫ θ in (0 : ℝ)..π, |cosPolyEval n c θ * Real.cos (k * θ)|) ≤
      ∫ θ in (0 : ℝ)..π, cosPolyEval n c θ := by
    refine intervalIntegral.integral_mono_on Real.pi_nonneg
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((continuous_cosPolyEval n c).intervalIntegrable _ _) fun θ hθ ↦ ?_
    rw [abs_mul, abs_of_nonneg (hnonneg θ hθ)]
    exact mul_le_of_le_one_right (hnonneg θ hθ) (Real.abs_cos_le_one _)
  calc
    (2 / π) * |∫ θ in (0 : ℝ)..π, cosPolyEval n c θ * Real.cos (k * θ)|
        ≤ (2 / π) * ∫ θ in (0 : ℝ)..π, cosPolyEval n c θ :=
          mul_le_mul_of_nonneg_left (habs.trans hmono) (by positivity)
    _ = 2 * c 0 := by
          rw [integral_cosPolyEval_eq_pi_mul_coeff_zero]
          field_simp [Real.pi_ne_zero]

private lemma exists_cos_mul_ne_on_Ioo {a b : ℝ} (hab : a < b) {k : ℕ} (hk : 1 ≤ k) (v : ℝ) :
    ∃ θ ∈ Set.Ioo a b, Real.cos (k * θ) ≠ v := by
  by_contra h
  push Not at h
  set mid : ℝ := (a + b) / 2
  have hmid_mem : mid ∈ Set.Ioo a b := ⟨by simp only [mid]; linarith, by simp only [mid]; linarith⟩
  have hev : (fun θ : ℝ ↦ Real.cos ((k : ℝ) * θ)) =ᶠ[nhds mid] fun _ ↦ v :=
    Filter.eventually_of_mem (Ioo_mem_nhds hmid_mem.1 hmid_mem.2) h
  have hval : Real.cos ((k : ℝ) * mid) = v := hev.eq_of_nhds
  have hderiv1 : deriv (fun θ : ℝ ↦ Real.cos ((k : ℝ) * θ)) =
      fun θ : ℝ ↦ -(k : ℝ) * Real.sin ((k : ℝ) * θ) := funext fun θ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.cos ((k : ℝ) * t))
        (-(k : ℝ) * Real.sin ((k : ℝ) * θ)) θ := by
      simpa [Function.comp_def, mul_one, neg_mul, mul_comm] using
        (Real.hasDerivAt_cos ((k : ℝ) * θ)).comp θ ((hasDerivAt_id θ).const_mul (k : ℝ))
    exact hd.deriv
  have hev1 :
      (fun θ : ℝ ↦ -(k : ℝ) * Real.sin ((k : ℝ) * θ)) =ᶠ[nhds mid] fun _ ↦ (0 : ℝ) := by
    have hd := hev.deriv
    rwa [hderiv1, deriv_const'] at hd
  have hd2 : HasDerivAt (fun θ : ℝ ↦ -(k : ℝ) * Real.sin ((k : ℝ) * θ))
      (-(k : ℝ) ^ 2 * Real.cos ((k : ℝ) * mid)) mid := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin ((k : ℝ) * t))
        (Real.cos ((k : ℝ) * mid) * (k : ℝ)) mid := by
      simpa [Function.comp_def, mul_one] using
        (Real.hasDerivAt_sin ((k : ℝ) * mid)).comp mid ((hasDerivAt_id mid).const_mul (k : ℝ))
    convert h1.const_mul (-(k : ℝ)) using 1
    ring
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzero : -(k : ℝ) ^ 2 * v = 0 := by
    have hd := hev1.deriv_eq
    rw [hd2.deriv, deriv_const, hval] at hd
    exact hd
  have hv_sq : v ^ 2 = 1 := by
    rw [← hval]
    have hsc := Real.sin_sq_add_cos_sq ((k : ℝ) * mid)
    have hsin0 : Real.sin ((k : ℝ) * mid) = 0 :=
      (mul_eq_zero.mp hev1.eq_of_nhds).resolve_left (neg_ne_zero.mpr hk0)
    nlinarith
  have hv0 : v = 0 := (mul_eq_zero.mp hzero).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hk0))
  rw [hv0] at hv_sq
  norm_num at hv_sq

/-- If a cosine polynomial is nonnegative on $[0, \pi]$ and not identically zero there, then
$|c_k| < 2 c_0$ strictly for every $1 \le k \le n$. -/
theorem abs_cosPolyCoeff_lt_two_mul_const {n : ℕ} {c : ℕ → ℝ}
    (hnonneg : ∀ θ ∈ Set.Icc (0 : ℝ) π, 0 ≤ cosPolyEval n c θ)
    (hne : ∃ θ₀ ∈ Set.Icc (0 : ℝ) π, cosPolyEval n c θ₀ ≠ 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    |c k| < 2 * c 0 := by
  -- Step 1: Isolate a nontrivial open subinterval `(a, b) ⊆ [0, π]` where `cosPolyEval n c > 0`.
  obtain ⟨θ₀, hθ₀_mem, hθ₀_ne⟩ := hne
  have hθ₀_pos : 0 < cosPolyEval n c θ₀ :=
    lt_of_le_of_ne (hnonneg θ₀ hθ₀_mem) (Ne.symm hθ₀_ne)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
    ((continuous_cosPolyEval n c).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hθ₀_pos))
  set a : ℝ := max 0 (θ₀ - δ / 2)
  set b : ℝ := min π (θ₀ + δ / 2)
  have hab : a < b := by
    have hpi := Real.pi_pos
    rcases hθ₀_mem with ⟨h0, hpi_le⟩
    simp only [a, b, lt_min_iff, max_lt_iff]
    refine ⟨⟨hpi, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub_pos : ∀ θ ∈ Set.Ioo a b, 0 < cosPolyEval n c θ := fun θ hθ ↦ by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have ha' : θ₀ - δ / 2 ≤ a := le_max_right _ _
    have hb' : b ≤ θ₀ + δ / 2 := min_le_right _ _
    constructor <;> linarith [hθ.1, hθ.2]
  -- Step 2: Express the integrals of `cosPolyEval n c` and `cosPolyEval n c * cos (k * ·)`.
  have hint_const := integral_cosPolyEval_eq_pi_mul_coeff_zero n c
  have hint_k : (∫ θ in (0 : ℝ)..π, cosPolyEval n c θ * Real.cos (k * θ)) = (π / 2) * c k := by
    have h := cosPolyEval_coeff_pos n c hk1 hkn
    field_simp [Real.pi_ne_zero] at h ⊢
    linarith
  -- Step 3: Prove `-s * c k < 2 * c 0` for `s ∈ {1, -1}` via strict positivity of the weighted
  -- integral `∫ cosPolyEval n c θ * (1 + s * cos (k * θ))`.
  have hbound : ∀ s : ℝ, s = 1 ∨ s = -1 → -s * c k < 2 * c 0 := by
    intro s hs
    obtain ⟨θ₁, hθ₁_mem, hθ₁_ne⟩ := exists_cos_mul_ne_on_Ioo hab hk1 (-s)
    have hp : 0 < ∫ θ in (0 : ℝ)..π, cosPolyEval n c θ * (1 + s * Real.cos (k * θ)) := by
      refine intervalIntegral.integral_pos Real.pi_pos
        (Continuous.continuousOn (by fun_prop)) ?_ ⟨θ₁, ?_, ?_⟩
      · intro θ hθ
        obtain ⟨hcos1, hcos2⟩ := abs_le.mp (Real.abs_cos_le_one (k * θ))
        refine mul_nonneg (hnonneg θ (Set.Ioc_subset_Icc_self hθ)) ?_
        rcases hs with rfl | rfl <;> [simp only [one_mul]; simp only [neg_one_mul]] <;> linarith
      · exact ⟨(le_max_left 0 _).trans hθ₁_mem.1.le, hθ₁_mem.2.le.trans (min_le_left π _)⟩
      · obtain ⟨hcos1, hcos2⟩ := abs_le.mp (Real.abs_cos_le_one (k * θ₁))
        refine mul_pos (hsub_pos θ₁ hθ₁_mem) ?_
        rcases hs with rfl | rfl
        · have hgt : -1 < Real.cos (k * θ₁) :=
            lt_of_le_of_ne hcos1 (Ne.symm (by simpa using hθ₁_ne))
          simp only [one_mul]
          linarith
        · have hlt : Real.cos (k * θ₁) < 1 :=
            lt_of_le_of_ne hcos2 (by simpa using hθ₁_ne)
          simp only [neg_one_mul]
          linarith
    have hlin : (∫ θ in (0 : ℝ)..π, cosPolyEval n c θ * (1 + s * Real.cos (k * θ))) =
        (∫ θ in (0 : ℝ)..π, cosPolyEval n c θ) +
          s * ∫ θ in (0 : ℝ)..π, cosPolyEval n c θ * Real.cos (k * θ) := by
      simp_rw [show ∀ θ : ℝ, cosPolyEval n c θ * (1 + s * Real.cos (k * θ)) =
          cosPolyEval n c θ + s * (cosPolyEval n c θ * Real.cos (k * θ)) from fun θ ↦ by ring]
      rw [intervalIntegral.integral_add ((continuous_cosPolyEval n c).intervalIntegrable _ _)
          ((Continuous.intervalIntegrable (by fun_prop) _ _).const_mul s),
        intervalIntegral.integral_const_mul]
    rw [hlin, hint_const, hint_k] at hp
    have hpi := Real.pi_pos
    rcases hs with rfl | rfl <;> [simp only [one_mul] at hp ⊢;
      simp only [neg_one_mul, neg_neg] at hp ⊢] <;> nlinarith
  exact abs_lt.mpr ⟨by linarith [hbound 1 (Or.inl rfl)], by linarith [hbound (-1) (Or.inr rfl)]⟩

/-- Strict coefficient bound $|c_k| < 2 c_0$ for a nonnegative cosine polynomial on $[0, \pi]$
with nonzero constant term $c_0 \ne 0$. -/
theorem abs_cosPolyCoeff_lt_two_mul_const_of_ne_zero {n : ℕ} {c : ℕ → ℝ}
    (hnonneg : ∀ θ ∈ Set.Icc (0 : ℝ) π, 0 ≤ cosPolyEval n c θ)
    (hc0 : c 0 ≠ 0) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    |c k| < 2 * c 0 := by
  refine abs_cosPolyCoeff_lt_two_mul_const hnonneg ?_ hk1 hkn
  by_contra hzero
  push Not at hzero
  have hint : (∫ θ in (0 : ℝ)..π, cosPolyEval n c θ) = 0 := by
    rw [intervalIntegral.integral_congr (fun θ hθ ↦ hzero θ (by simpa [Real.pi_nonneg] using hθ))]
    simp
  exact hc0 (by rw [cosPolyEval_coeff_zero n c, hint, mul_zero])

/-- Strict coefficient bound $|c_k| < 2 c_0$ for a nonnegative cosine polynomial on $[0, \pi]$
with strictly positive constant term $0 < c_0$. -/
theorem abs_cosPolyCoeff_lt_two_mul_const_of_pos {n : ℕ} {c : ℕ → ℝ}
    (hnonneg : ∀ θ ∈ Set.Icc (0 : ℝ) π, 0 ≤ cosPolyEval n c θ)
    (hc0 : 0 < c 0) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    |c k| < 2 * c 0 :=
  abs_cosPolyCoeff_lt_two_mul_const_of_ne_zero hnonneg hc0.ne' hk1 hkn

/-- Concrete witness for `Real.cosPolyEval` and `Real.abs_cosPolyCoeff_lt_two_mul_const`:
$1 + \cos \theta \ge 0$ on $[0, \pi]$ with $c_0 = 1 \ne 0$ and $|c_1| = 1 < 2$. -/
theorem cosPolyCoeff_witness :
    ∃ (n : ℕ) (c : ℕ → ℝ),
      (∀ θ ∈ Set.Icc (0 : ℝ) π, 0 ≤ cosPolyEval n c θ) ∧
      c 0 ≠ 0 ∧
      ∀ {k : ℕ}, 1 ≤ k → k ≤ n → |c k| < 2 * c 0 := by
  refine ⟨1, fun _ ↦ 1, fun θ _ ↦ ?_, one_ne_zero, fun _ _ ↦ by norm_num⟩
  simp only [cosPolyEval_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    CharP.cast_eq_zero, zero_mul, Real.cos_zero, Nat.cast_one, one_mul]
  linarith [Real.neg_one_le_cos θ]

end Real

end
