module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Algebra.Order.Ring.Abs

/-!
# Complete Elliptic Integrals of the First and Second Kinds

This module develops the real-variable foundations of the complete elliptic integrals of the
first and second kinds in Legendre's trigonometric form on the modulus interval $(-1, 1)$,
factored through `TauCeti.Real.legendreK` and `TauCeti.Real.legendreEc`:
$$K(k) = \int_0^{\pi/2} \frac{\mathrm{d}\theta}{\sqrt{1 - k^2 \sin^2\theta}}, \qquad
  E(k) = \int_0^{\pi/2} \sqrt{1 - k^2 \sin^2\theta}\,\mathrm{d}\theta.$$

## Main declarations

* `Real.completeEllipticK`, `Real.completeEllipticK_def`, `Real.completeEllipticE`,
  `Real.completeEllipticE_def`: complete elliptic integrals of the first and second kinds.
* `Real.completeEllipticK_neg`, `Real.completeEllipticE_neg`, `Real.completeEllipticK_abs`,
  `Real.completeEllipticE_abs`, `Real.completeEllipticK_zero`, `Real.completeEllipticE_zero`:
  even symmetry in the modulus $k$ and exact values $K(0) = E(0) = \pi / 2$.
* `Real.completeEllipticK_pos`, `Real.completeEllipticK_nonneg`, `Real.completeEllipticE_pos`,
  `Real.completeEllipticE_nonneg`, `Real.pi_div_two_le_completeEllipticK`,
  `Real.completeEllipticK_le_pi_div_two_div_sqrt`, `Real.completeEllipticE_le_pi_div_two`,
  `Real.pi_div_two_mul_sqrt_le_completeEllipticE`, `Real.completeEllipticE_le_completeEllipticK`:
  positivity and two-sided comparison bounds for $|k| < 1$.
* `Real.abs_completeEllipticK_sub_le`, `Real.abs_completeEllipticE_sub_le`,
  `Real.continuousOn_completeEllipticK`, `Real.continuousOn_completeEllipticE`: local Lipschitz
  bounds on $[-c, c]$ ($0 \le c < 1$) and continuity on $(-1, 1)$.
* `Real.completeEllipticE_lt_pi_div_two`, `Real.pi_div_two_lt_completeEllipticK`,
  `Real.completeEllipticE_lt_completeEllipticK`, `Real.pi_div_two_lt_completeEllipticK_half`,
  `Real.completeEllipticE_half_lt_pi_div_two`,
  `Real.completeEllipticE_half_lt_completeEllipticK_half`: strict inequalities for
  $0 < |k| < 1$ and explicit witnesses at $k = 1/2$.

## References

* Michael J. Carley, *A Fast Multipole Method for axisymmetric domains*, arXiv:2301.01179 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set intervalIntegral

namespace Real

/-! ### Definitions, symmetry, and zero values -/

/-- The complete elliptic integral of the first kind in Legendre trigonometric form:
$$K(k) = \int_0^{\pi/2} \frac{\mathrm{d}\theta}{\sqrt{1 - k^2 \sin^2\theta}}.$$ -/
@[expose] noncomputable def completeEllipticK (k : ℝ) : ℝ :=
  TauCeti.Real.legendreK k

/-- Unfolding identity for `Real.completeEllipticK`. -/
theorem completeEllipticK_def (k : ℝ) :
    completeEllipticK k =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹ := by
  rw [completeEllipticK, TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def]
  exact intervalIntegral.integral_congr fun θ _ ↦
    TauCeti.Real.legendreF_integrand_eq_inv_sqrt k θ

/-- The complete elliptic integral of the second kind in Legendre trigonometric form:
$$E(k) = \int_0^{\pi/2} \sqrt{1 - k^2 \sin^2\theta}\,\mathrm{d}\theta.$$ -/
@[expose] noncomputable def completeEllipticE (k : ℝ) : ℝ :=
  TauCeti.Real.legendreEc k

/-- Unfolding identity for `Real.completeEllipticE`. -/
theorem completeEllipticE_def (k : ℝ) :
    completeEllipticE k =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := by
  rw [completeEllipticE, TauCeti.Real.legendreEc_def, TauCeti.Real.legendreE_def]
  exact intervalIntegral.integral_congr fun θ _ ↦ (Real.sqrt_eq_rpow _).symm

@[simp, grind =]
theorem completeEllipticK_neg (k : ℝ) : completeEllipticK (-k) = completeEllipticK k :=
  TauCeti.Real.legendreK_neg k

@[simp, grind =]
theorem completeEllipticE_neg (k : ℝ) : completeEllipticE (-k) = completeEllipticE k :=
  TauCeti.Real.legendreEc_neg k

@[simp, grind =]
theorem completeEllipticK_abs (k : ℝ) : completeEllipticK |k| = completeEllipticK k :=
  TauCeti.Real.legendreK_abs k

@[simp, grind =]
theorem completeEllipticE_abs (k : ℝ) : completeEllipticE |k| = completeEllipticE k :=
  TauCeti.Real.legendreEc_abs k

@[simp, grind =]
theorem completeEllipticK_zero : completeEllipticK 0 = Real.pi / 2 :=
  TauCeti.Real.legendreK_zero

@[simp, grind =]
theorem completeEllipticE_zero : completeEllipticE 0 = Real.pi / 2 :=
  TauCeti.Real.legendreEc_zero

/-! ### Positivity and comparison estimates -/

/-- Lower bound $K(k) \ge \pi / 2$ for every modulus $k$ with $|k| < 1$. -/
theorem pi_div_two_le_completeEllipticK {k : ℝ} (hk : |k| < 1) :
    Real.pi / 2 ≤ completeEllipticK k := by
  rw [completeEllipticK, TauCeti.Real.legendreK_def]
  exact TauCeti.Real.self_le_legendreF ((sq_lt_one_iff_abs_lt_one _).mpr hk) (by positivity)

/-- Strict positivity $K(k) > 0$ for every modulus $k$ with $|k| < 1$. -/
theorem completeEllipticK_pos {k : ℝ} (hk : |k| < 1) : 0 < completeEllipticK k :=
  TauCeti.Real.legendreK_pos ((sq_lt_one_iff_abs_lt_one _).mpr hk)

/-- Non-negativity $K(k) \ge 0$ for every modulus $k$ with $|k| < 1$. -/
theorem completeEllipticK_nonneg {k : ℝ} (hk : |k| < 1) : 0 ≤ completeEllipticK k :=
  (completeEllipticK_pos hk).le

/-- Upper bound $K(k) \le \frac{\pi / 2}{\sqrt{1 - k^2}}$ for $|k| < 1$. -/
theorem completeEllipticK_le_pi_div_two_div_sqrt {k : ℝ} (hk : |k| < 1) :
    completeEllipticK k ≤ (Real.pi / 2) / Real.sqrt (1 - k ^ 2) :=
  TauCeti.Real.legendreK_le_pi_div_two_div_sqrt ((sq_lt_one_iff_abs_lt_one _).mpr hk)

/-- Lower bound $(\pi / 2)\sqrt{1 - k^2} \le E(k)$ for $k \in \mathbb{R}$. -/
theorem pi_div_two_mul_sqrt_le_completeEllipticE (k : ℝ) :
    (Real.pi / 2) * Real.sqrt (1 - k ^ 2) ≤ completeEllipticE k := by
  rw [completeEllipticE, TauCeti.Real.legendreEc_def, TauCeti.Real.legendreE_def]
  have hmono : (∫ _ in (0 : ℝ)..(Real.pi / 2), (1 - k ^ 2) ^ (1 / 2 : ℝ)) ≤
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - k ^ 2 * Real.sin θ ^ 2) ^ (1 / 2 : ℝ) :=
    intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const
      (TauCeti.Real.intervalIntegrable_legendreE_integrand k 0 (Real.pi / 2))
      fun θ _ ↦ TauCeti.Real.le_legendreE_integrand k θ
  simpa [Real.sqrt_eq_rpow, mul_comm] using hmono

/-- Strict positivity $E(k) > 0$ for every modulus $k$ with $|k| < 1$. -/
theorem completeEllipticE_pos {k : ℝ} (_ : |k| < 1) : 0 < completeEllipticE k :=
  TauCeti.Real.legendreEc_pos k

/-- Non-negativity $E(k) \ge 0$ for every $k \in \mathbb{R}$. -/
theorem completeEllipticE_nonneg (k : ℝ) : 0 ≤ completeEllipticE k :=
  (TauCeti.Real.legendreEc_pos k).le

/-- Upper bound $E(k) \le \pi / 2$ for every $k \in \mathbb{R}$. -/
theorem completeEllipticE_le_pi_div_two (k : ℝ) : completeEllipticE k ≤ Real.pi / 2 := by
  rw [completeEllipticE, TauCeti.Real.legendreEc_def, TauCeti.Real.legendreE_def]
  have hmono : (∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - k ^ 2 * Real.sin θ ^ 2) ^ (1 / 2 : ℝ)) ≤
      ∫ _ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by positivity)
      (TauCeti.Real.intervalIntegrable_legendreE_integrand k 0 (Real.pi / 2))
      intervalIntegrable_const fun θ _ ↦ TauCeti.Real.legendreE_integrand_le_one k θ
  simpa using hmono

/-- Comparison inequality $E(k) \le K(k)$ for every modulus $k$ with $|k| < 1$. -/
theorem completeEllipticE_le_completeEllipticK {k : ℝ} (hk : |k| < 1) :
    completeEllipticE k ≤ completeEllipticK k :=
  (completeEllipticE_le_pi_div_two k).trans (pi_div_two_le_completeEllipticK hk)

/-! ### Local Lipschitz bounds and continuity on `(-1, 1)` -/

private lemma abs_inv_sqrt_sub_inv_sqrt_le' {c a b : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |(Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹| ≤ |a - b| / (2 * c * Real.sqrt c) := by
  have ha0 : 0 < a := hc.trans_le ha
  have hb0 : 0 < b := hc.trans_le hb
  have hsa : Real.sqrt c ≤ Real.sqrt a := Real.sqrt_le_sqrt ha
  have hsb : Real.sqrt c ≤ Real.sqrt b := Real.sqrt_le_sqrt hb
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hdiff : (Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹ =
      (b - a) / (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)) := by
    have hsq : (Real.sqrt b - Real.sqrt a) * (Real.sqrt a + Real.sqrt b) = b - a := by
      calc (Real.sqrt b - Real.sqrt a) * (Real.sqrt a + Real.sqrt b)
          = Real.sqrt b ^ 2 - Real.sqrt a ^ 2 := by ring
        _ = b - a := by rw [Real.sq_sqrt hb0.le, Real.sq_sqrt ha0.le]
    rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (Real.sqrt a * Real.sqrt b) * hsq
  have hden : 2 * c * Real.sqrt c ≤ Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) := by
    calc 2 * c * Real.sqrt c = Real.sqrt c * Real.sqrt c * (Real.sqrt c + Real.sqrt c) := by
          rw [Real.mul_self_sqrt hc.le]; ring
      _ ≤ Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) := by gcongr
  have hden_pos : 0 < Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) := by positivity
  rw [hdiff, abs_div, abs_sub_comm b a, abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden

private lemma abs_sqrt_sub_sqrt_le' {c a b : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a - b| / (2 * Real.sqrt c) := by
  have ha0 : 0 < a := hc.trans_le ha
  have hb0 : 0 < b := hc.trans_le hb
  have hsa : Real.sqrt c ≤ Real.sqrt a := Real.sqrt_le_sqrt ha
  have hsb : Real.sqrt c ≤ Real.sqrt b := Real.sqrt_le_sqrt hb
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hdiff : Real.sqrt a - Real.sqrt b = (a - b) / (Real.sqrt a + Real.sqrt b) := by
    have hsq : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
      calc (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b)
          = Real.sqrt a ^ 2 - Real.sqrt b ^ 2 := by ring
        _ = a - b := by rw [Real.sq_sqrt ha0.le, Real.sq_sqrt hb0.le]
    rw [eq_div_iff (by positivity), hsq]
  have hden : 2 * Real.sqrt c ≤ Real.sqrt a + Real.sqrt b := by linarith
  have hden_pos : 0 < Real.sqrt a + Real.sqrt b := by positivity
  rw [hdiff, abs_div, abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden

private lemma abs_kernel_diff_le {c k₁ k₂ : ℝ} (hc1 : c < 1) (hk₁ : |k₁| ≤ c)
    (hk₂ : |k₂| ≤ c) (θ : ℝ) :
    |(1 - k₁ ^ 2 * Real.sin θ ^ 2) - (1 - k₂ ^ 2 * Real.sin θ ^ 2)| ≤ 2 * |k₁ - k₂| := by
  have h_eq : (1 - k₁ ^ 2 * Real.sin θ ^ 2) - (1 - k₂ ^ 2 * Real.sin θ ^ 2) =
      -(k₁ + k₂) * (k₁ - k₂) * Real.sin θ ^ 2 := by ring
  rw [h_eq, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (Real.sin θ))]
  have hsum : |k₁ + k₂| ≤ 2 := by
    calc |k₁ + k₂| ≤ |k₁| + |k₂| := abs_add_le k₁ k₂
      _ ≤ c + c := add_le_add hk₁ hk₂
      _ ≤ 2 := by linarith
  calc |k₁ + k₂| * |k₁ - k₂| * Real.sin θ ^ 2
      ≤ 2 * |k₁ - k₂| * Real.sin θ ^ 2 := by gcongr
    _ ≤ 2 * |k₁ - k₂| * 1 := by gcongr; exact Real.sin_sq_le_one θ
    _ = 2 * |k₁ - k₂| := mul_one _

/-- Local Lipschitz bound for $K$ on $[-c, c]$ for $0 \le c < 1$. -/
theorem abs_completeEllipticK_sub_le {c k₁ k₂ : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hk₁ : |k₁| ≤ c) (hk₂ : |k₂| ≤ c) :
    |completeEllipticK k₁ - completeEllipticK k₂| ≤
      (Real.pi / (2 * (1 - c ^ 2) * Real.sqrt (1 - c ^ 2))) * |k₁ - k₂| := by
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith
  have hk₁' : k₁ ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr (hk₁.trans_lt hc1)
  have hk₂' : k₂ ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr (hk₂.trans_lt hc1)
  have hi₁ : IntervalIntegrable
      (fun θ : ℝ ↦ (Real.sqrt (1 - k₁ ^ 2 * Real.sin θ ^ 2))⁻¹) volume 0 (Real.pi / 2) := by
    simpa only [TauCeti.Real.legendreF_integrand_eq_inv_sqrt] using
      TauCeti.Real.intervalIntegrable_legendreF_integrand hk₁' 0 (Real.pi / 2)
  have hi₂ : IntervalIntegrable
      (fun θ : ℝ ↦ (Real.sqrt (1 - k₂ ^ 2 * Real.sin θ ^ 2))⁻¹) volume 0 (Real.pi / 2) := by
    simpa only [TauCeti.Real.legendreF_integrand_eq_inv_sqrt] using
      TauCeti.Real.intervalIntegrable_legendreF_integrand hk₂' 0 (Real.pi / 2)
  rw [completeEllipticK_def, completeEllipticK_def, ← intervalIntegral.integral_sub hi₁ hi₂,
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi / 2)
    (C := |k₁ - k₂| / ((1 - c ^ 2) * Real.sqrt (1 - c ^ 2))) fun θ _ ↦ ?_).trans_eq ?_
  · rw [Real.norm_eq_abs]
    have ha : 1 - c ^ 2 ≤ 1 - k₁ ^ 2 * Real.sin θ ^ 2 := by
      have hsq : k₁ ^ 2 ≤ c ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hc0])
      nlinarith [Real.sin_sq_le_one θ, sq_nonneg k₁]
    have hb : 1 - c ^ 2 ≤ 1 - k₂ ^ 2 * Real.sin θ ^ 2 := by
      have hsq : k₂ ^ 2 ≤ c ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hc0])
      nlinarith [Real.sin_sq_le_one θ, sq_nonneg k₂]
    have hlip := abs_inv_sqrt_sub_inv_sqrt_le' hc2 ha hb
    have hdiff := abs_kernel_diff_le hc1 hk₁ hk₂ θ
    refine hlip.trans ?_
    refine (div_le_div_of_nonneg_right hdiff (by positivity)).trans_eq ?_
    have hne : (1 - c ^ 2) * Real.sqrt (1 - c ^ 2) ≠ 0 := by positivity
    field_simp
  · rw [sub_zero, abs_of_pos (half_pos Real.pi_pos)]
    have hne : (1 - c ^ 2) * Real.sqrt (1 - c ^ 2) ≠ 0 := by positivity
    field_simp

/-- Local Lipschitz bound for $E$ on $[-c, c]$ for $0 \le c < 1$. -/
theorem abs_completeEllipticE_sub_le {c k₁ k₂ : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hk₁ : |k₁| ≤ c) (hk₂ : |k₂| ≤ c) :
    |completeEllipticE k₁ - completeEllipticE k₂| ≤
      (Real.pi / (2 * Real.sqrt (1 - c ^ 2))) * |k₁ - k₂| := by
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith
  have hi₁ : IntervalIntegrable
      (fun θ : ℝ ↦ Real.sqrt (1 - k₁ ^ 2 * Real.sin θ ^ 2)) volume 0 (Real.pi / 2) := by
    simpa only [← Real.sqrt_eq_rpow] using
      TauCeti.Real.intervalIntegrable_legendreE_integrand k₁ 0 (Real.pi / 2)
  have hi₂ : IntervalIntegrable
      (fun θ : ℝ ↦ Real.sqrt (1 - k₂ ^ 2 * Real.sin θ ^ 2)) volume 0 (Real.pi / 2) := by
    simpa only [← Real.sqrt_eq_rpow] using
      TauCeti.Real.intervalIntegrable_legendreE_integrand k₂ 0 (Real.pi / 2)
  rw [completeEllipticE_def, completeEllipticE_def, ← intervalIntegral.integral_sub hi₁ hi₂,
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi / 2)
    (C := |k₁ - k₂| / Real.sqrt (1 - c ^ 2)) fun θ _ ↦ ?_).trans_eq ?_
  · rw [Real.norm_eq_abs]
    have ha : 1 - c ^ 2 ≤ 1 - k₁ ^ 2 * Real.sin θ ^ 2 := by
      have hsq : k₁ ^ 2 ≤ c ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hc0])
      nlinarith [Real.sin_sq_le_one θ, sq_nonneg k₁]
    have hb : 1 - c ^ 2 ≤ 1 - k₂ ^ 2 * Real.sin θ ^ 2 := by
      have hsq : k₂ ^ 2 ≤ c ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hc0])
      nlinarith [Real.sin_sq_le_one θ, sq_nonneg k₂]
    have hlip := abs_sqrt_sub_sqrt_le' hc2 ha hb
    have hdiff := abs_kernel_diff_le hc1 hk₁ hk₂ θ
    refine hlip.trans ?_
    refine (div_le_div_of_nonneg_right hdiff (by positivity)).trans_eq ?_
    have hne : Real.sqrt (1 - c ^ 2) ≠ 0 := by positivity
    field_simp
  · rw [sub_zero, abs_of_pos (half_pos Real.pi_pos)]
    have hne : Real.sqrt (1 - c ^ 2) ≠ 0 := by positivity
    field_simp

private lemma continuousOn_Ioo_of_local_lip {f : ℝ → ℝ}
    (hlip : ∀ c : ℝ, 0 ≤ c → c < 1 →
      ∃ L > 0, ∀ k₁ k₂ : ℝ, |k₁| ≤ c → |k₂| ≤ c → |f k₁ - f k₂| ≤ L * |k₁ - k₂|) :
    ContinuousOn f (Ioo (-1) 1) := by
  rw [Metric.continuousOn_iff]
  intro k₀ hk₀ ε hε
  have hk₀_abs : |k₀| < 1 := abs_lt.mpr hk₀
  let c := (1 + |k₀|) / 2
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : c < 1 := by dsimp [c]; linarith
  have hk₀c : |k₀| < c := by dsimp [c]; linarith
  obtain ⟨L, hL, hL_bd⟩ := hlip c hc0 hc1
  refine ⟨min (c - |k₀|) (ε / L), lt_min (sub_pos.mpr hk₀c) (div_pos hε hL), fun k _ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hk_abs : |k| ≤ c := by
    have hd1 : |k - k₀| < c - |k₀| := lt_of_lt_of_le hdist (min_le_left _ _)
    calc |k| = |(k - k₀) + k₀| := by ring_nf
      _ ≤ |k - k₀| + |k₀| := abs_add_le _ _
      _ ≤ c := by linarith
  have hd2 : |k - k₀| < ε / L := lt_of_lt_of_le hdist (min_le_right _ _)
  calc |f k - f k₀|
      ≤ L * |k - k₀| := hL_bd k k₀ hk_abs hk₀c.le
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hd2 hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-- Continuity of $K$ on $(-1, 1)$. -/
theorem continuousOn_completeEllipticK : ContinuousOn completeEllipticK (Ioo (-1) 1) :=
  continuousOn_Ioo_of_local_lip fun c hc0 hc1 ↦ by
    have hc2 : 0 < 1 - c ^ 2 := by nlinarith
    exact ⟨Real.pi / (2 * (1 - c ^ 2) * Real.sqrt (1 - c ^ 2)), by positivity,
      fun k₁ k₂ hk₁ hk₂ ↦ abs_completeEllipticK_sub_le hc0 hc1 hk₁ hk₂⟩

/-- Continuity of $E$ on $(-1, 1)$. -/
theorem continuousOn_completeEllipticE : ContinuousOn completeEllipticE (Ioo (-1) 1) :=
  continuousOn_Ioo_of_local_lip fun c hc0 hc1 ↦ by
    have hc2 : 0 < 1 - c ^ 2 := by nlinarith
    exact ⟨Real.pi / (2 * Real.sqrt (1 - c ^ 2)), by positivity,
      fun k₁ k₂ hk₁ hk₂ ↦ abs_completeEllipticE_sub_le hc0 hc1 hk₁ hk₂⟩

/-! ### Strict inequalities and explicit witnesses -/

/-- Strict inequality $E(k) < \pi / 2$ for every nonzero modulus $k \neq 0$. -/
theorem completeEllipticE_lt_pi_div_two {k : ℝ} (hk0 : k ≠ 0) :
    completeEllipticE k < Real.pi / 2 := by
  rw [completeEllipticE, TauCeti.Real.legendreEc_def, TauCeti.Real.legendreE_def]
  have hpi : (0 : ℝ) < Real.pi / 2 := by positivity
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hpi
    (TauCeti.Real.continuous_legendreE_integrand k).continuousOn continuousOn_const
    (fun θ _ ↦ TauCeti.Real.legendreE_integrand_le_one k θ)
    ⟨Real.pi / 2, right_mem_Icc.mpr hpi.le, ?_⟩
  · simpa using hlt
  · rw [Real.sin_pi_div_two, one_pow, mul_one, ← Real.sqrt_eq_rpow]
    exact (Real.sqrt_lt' zero_lt_one).mpr (by linarith [sq_pos_of_ne_zero hk0])

/-- Strict inequality $\pi / 2 < K(k)$ for every nonzero modulus $k$ with $|k| < 1$. -/
theorem pi_div_two_lt_completeEllipticK {k : ℝ} (hk : |k| < 1) (hk0 : k ≠ 0) :
    Real.pi / 2 < completeEllipticK k := by
  rw [completeEllipticK, TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def]
  have hk2 : k ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr hk
  have hpi : (0 : ℝ) < Real.pi / 2 := by positivity
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hpi
    continuousOn_const (TauCeti.Real.continuous_legendreF_integrand hk2).continuousOn
    (fun θ _ ↦ TauCeti.Real.one_le_legendreF_integrand hk2 θ)
    ⟨Real.pi / 2, right_mem_Icc.mpr hpi.le, ?_⟩
  · simpa using hlt
  · rw [TauCeti.Real.legendreF_integrand_eq_inv_sqrt, Real.sin_pi_div_two, one_pow, mul_one]
    have hpos : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have hlt1 : Real.sqrt (1 - k ^ 2) < 1 :=
      (Real.sqrt_lt' zero_lt_one).mpr (by linarith [sq_pos_of_ne_zero hk0])
    exact (one_lt_inv₀ hpos).mpr hlt1

/-- Strict comparison inequality $E(k) < K(k)$ for every nonzero modulus $k$ with $|k| < 1$. -/
theorem completeEllipticE_lt_completeEllipticK {k : ℝ} (hk : |k| < 1) (hk0 : k ≠ 0) :
    completeEllipticE k < completeEllipticK k :=
  (completeEllipticE_lt_pi_div_two hk0).trans (pi_div_two_lt_completeEllipticK hk hk0)

/-- Non-triviality witness: $\pi / 2 < K(1 / 2)$. -/
theorem pi_div_two_lt_completeEllipticK_half : Real.pi / 2 < completeEllipticK (1 / 2) :=
  pi_div_two_lt_completeEllipticK (by norm_num) (by norm_num)

/-- Non-triviality witness: $E(1 / 2) < \pi / 2$. -/
theorem completeEllipticE_half_lt_pi_div_two : completeEllipticE (1 / 2) < Real.pi / 2 :=
  completeEllipticE_lt_pi_div_two (by norm_num)

/-- Non-triviality witness: $E(1 / 2) < K(1 / 2)$. -/
theorem completeEllipticE_half_lt_completeEllipticK_half :
    completeEllipticE (1 / 2) < completeEllipticK (1 / 2) :=
  completeEllipticE_lt_completeEllipticK (by norm_num) (by norm_num)

end Real

end
