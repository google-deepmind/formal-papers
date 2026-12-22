module

public import PaperLib.Analysis.SpecialFunctions.BesselSextic.TurningPoint

import PaperLib.Analysis.SpecialFunctions.BesselIntegral
import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Sextic Radial Bessel Integrals, Hölder Inequalities, and Integration-by-Parts Identities

This module defines the general six-factor and diagonal three-pair sextic radial Bessel integrals
on `(0, ∞)` and proves their integrability, strict positivity, symmetries, Cauchy–Schwarz and
three-way Hölder inequalities, and exact integration-by-parts identities under standard Lean axioms:

1. **Definitions, integrability, positivity, and symmetries**
   (`Real.besselSexticIntegral`, `Real.besselSexticDiag`, `Real.integrableOn_besselSextic`,
   `Real.integrableOn_besselSexticDiag`, `Real.besselSexticDiag_nonneg`,
   `Real.besselSexticDiag_pos`, `Real.besselSexticDiag_neg_left`,
   `Real.besselSexticDiag_comm_left_mid`): convergence on `(0, ∞)`, strict positivity for all
   integer orders, sign-invariance, and permutation invariance.
2. **Cauchy–Schwarz and three-way Hölder inequalities**
   (`Real.abs_besselSexticIntegral_le`, `Real.besselSexticDiag_le_sqrt_mul_sqrt`,
   `Real.besselSexticDiag_sq_le`, `Real.besselSexticDiag_le_rpow_third`,
   `Real.besselSexticDiag_cube_le`).
3. **Exact integration-by-parts identities**
   (`Real.besselSexticDiag_zero_eq_five_mul`, `Real.besselSexticDiag_sub_one_eq_add_one_int`,
   `Real.besselSexticDiag_sub_one_eq_add_one`):
   `I(0, 0, 0) = 5 I(1, 0, 0)` and `I(n, n, n - 1) = I(n, n, n + 1)`.

## Main declarations

* `Real.besselSexticIntegral`, `Real.besselSexticIntegral_def`.
* `Real.besselSexticDiag`, `Real.besselSexticDiag_def`,
  `Real.besselSexticDiag_eq_besselSexticIntegral`.
* `Real.integrableOn_besselSextic`, `Real.integrableOn_besselSexticDiag`,
  `Real.besselSexticDiag_nonneg`, `Real.besselSexticDiag_pos`.
* `Real.besselSexticDiag_neg_left`, `Real.besselSexticDiag_neg_mid`,
  `Real.besselSexticDiag_neg_right`, `Real.besselSexticDiag_comm_left_mid`,
  `Real.besselSexticDiag_comm_mid_right`, `Real.besselSexticDiag_comm_left_right`.
* `Real.abs_besselSexticIntegral_le`, `Real.besselSexticDiag_le_sqrt_mul_sqrt`,
  `Real.besselSexticDiag_sq_le`, `Real.besselSexticDiag_le_rpow_third`,
  `Real.besselSexticDiag_cube_le`.
* `Real.besselSexticDiag_zero_eq_five_mul`, `Real.besselSexticDiag_sub_one_eq_add_one_int`,
  `Real.besselSexticDiag_sub_one_eq_add_one`.

## References

* Felipe Gonçalves, João Paulo Ferreira, *On a Sharp Fourier Extension Inequality on the Circle
  with Lacunary Spectrum*, arXiv:2510.20934 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Real

/-! ### Definitions, integrability, positivity, and symmetries -/

/-- Sextic radial Bessel integral
`∫_0^∞ J_{n₁}(r) J_{n₂}(r) J_{n₃}(r) J_{n₄}(r) J_{n₅}(r) J_{n₆}(r) r dr`. -/
def besselSexticIntegral (n₁ n₂ n₃ n₄ n₅ n₆ : ℤ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), besselJ n₁ r * besselJ n₂ r * besselJ n₃ r *
    besselJ n₄ r * besselJ n₅ r * besselJ n₆ r * r

/-- Diagonal sextic radial Bessel integral
`∫_0^∞ J_{n₁}(r)^2 J_{n₂}(r)^2 J_{n₃}(r)^2 r dr`. -/
def besselSexticDiag (n₁ n₂ n₃ : ℤ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), besselJ n₁ r ^ 2 * besselJ n₂ r ^ 2 * besselJ n₃ r ^ 2 * r

/-- Unfolding formula for `Real.besselSexticIntegral`. -/
lemma besselSexticIntegral_def (n₁ n₂ n₃ n₄ n₅ n₆ : ℤ) :
    besselSexticIntegral n₁ n₂ n₃ n₄ n₅ n₆ = ∫ r in Ioi (0 : ℝ),
      besselJ n₁ r * besselJ n₂ r * besselJ n₃ r *
        besselJ n₄ r * besselJ n₅ r * besselJ n₆ r * r := by rfl

/-- Unfolding formula for `Real.besselSexticDiag`. -/
lemma besselSexticDiag_def (n₁ n₂ n₃ : ℤ) :
    besselSexticDiag n₁ n₂ n₃ =
      ∫ r in Ioi (0 : ℝ), besselJ n₁ r ^ 2 * besselJ n₂ r ^ 2 * besselJ n₃ r ^ 2 * r := by rfl

/-- Relationship between `Real.besselSexticDiag` and `Real.besselSexticIntegral`. -/
theorem besselSexticDiag_eq_besselSexticIntegral (n₁ n₂ n₃ : ℤ) :
    besselSexticDiag n₁ n₂ n₃ = besselSexticIntegral n₁ n₂ n₃ n₁ n₂ n₃ := by
  simp only [besselSexticDiag, besselSexticIntegral]; congr 1; ext r; ring

/-- Integrability of the general sextic Bessel integrand on `(0, ∞)`. -/
theorem integrableOn_besselSextic (n₁ n₂ n₃ n₄ n₅ n₆ : ℤ) :
    IntegrableOn (fun r : ℝ ↦ besselJ n₁ r * besselJ n₂ r * besselJ n₃ r *
      besselJ n₄ r * besselJ n₅ r * besselJ n₆ r * r) (Ioi 0) := by
  have hcont : Continuous (fun r : ℝ ↦ besselJ n₁ r * besselJ n₂ r * besselJ n₃ r *
      besselJ n₄ r * besselJ n₅ r * besselJ n₆ r * r) :=
    ((((((continuous_besselJ_int n₁).mul (continuous_besselJ_int n₂)).mul
      (continuous_besselJ_int n₃)).mul (continuous_besselJ_int n₄)).mul
      (continuous_besselJ_int n₅)).mul (continuous_besselJ_int n₆)).mul continuous_id
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  refine ⟨hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_abs_besselJ_int_le_rpow_neg_half n₁
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_abs_besselJ_int_le_rpow_neg_half n₂
  obtain ⟨C₃, hC₃, hb₃⟩ := exists_abs_besselJ_int_le_rpow_neg_half n₃
  obtain ⟨C₄, hC₄, hb₄⟩ := exists_abs_besselJ_int_le_rpow_neg_half n₄
  obtain ⟨C₅, hC₅, hb₅⟩ := exists_abs_besselJ_int_le_rpow_neg_half n₅
  obtain ⟨C₆, hC₆, hb₆⟩ := exists_abs_besselJ_int_le_rpow_neg_half n₆
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
    (C₁ * C₂ * C₃ * C₄ * C₅ * C₆)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
  have hr0 : 0 < r := zero_lt_one.trans hr
  rw [norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hr0]
  have hprod : |besselJ n₁ r| * |besselJ n₂ r| * |besselJ n₃ r| *
      |besselJ n₄ r| * |besselJ n₅ r| * |besselJ n₆ r| ≤
      (C₁ * r ^ (-(1 : ℝ) / 2)) * (C₂ * r ^ (-(1 : ℝ) / 2)) * (C₃ * r ^ (-(1 : ℝ) / 2)) *
        (C₄ * r ^ (-(1 : ℝ) / 2)) * (C₅ * r ^ (-(1 : ℝ) / 2)) * (C₆ * r ^ (-(1 : ℝ) / 2)) := by
    gcongr
    · exact hb₁ r hr.le
    · exact hb₂ r hr.le
    · exact hb₃ r hr.le
    · exact hb₄ r hr.le
    · exact hb₅ r hr.le
    · exact hb₆ r hr.le
  refine (mul_le_mul_of_nonneg_right hprod hr0.le).trans_eq ?_
  have h6 : (r ^ (-(1 : ℝ) / 2)) ^ 6 * r = r ^ (-2 : ℝ) := by
    rw [← rpow_natCast (r ^ _), ← rpow_mul hr0.le]
    nth_rw 2 [← rpow_one r]; rw [← rpow_add hr0]; norm_num
  linear_combination C₁ * C₂ * C₃ * C₄ * C₅ * C₆ * h6

/-- Integrability of the diagonal sextic Bessel integrand on `(0, ∞)`. -/
theorem integrableOn_besselSexticDiag (n₁ n₂ n₃ : ℤ) :
    IntegrableOn
      (fun r : ℝ ↦ besselJ n₁ r ^ 2 * besselJ n₂ r ^ 2 * besselJ n₃ r ^ 2 * r) (Ioi 0) :=
  (integrableOn_besselSextic n₁ n₂ n₃ n₁ n₂ n₃).congr_fun (fun _ _ ↦ by ring) measurableSet_Ioi

/-- Nonnegativity of `Real.besselSexticDiag`. -/
theorem besselSexticDiag_nonneg (n₁ n₂ n₃ : ℤ) : 0 ≤ besselSexticDiag n₁ n₂ n₃ :=
  setIntegral_nonneg measurableSet_Ioi fun r (hr : 0 < r) ↦ by positivity

/-- Strict positivity of `Real.besselSexticDiag` for all integer orders. -/
theorem besselSexticDiag_pos (n₁ n₂ n₃ : ℤ) : 0 < besselSexticDiag n₁ n₂ n₃ := by
  let f : ℝ → ℝ := fun r ↦ besselJ n₁ r ^ 2 * besselJ n₂ r ^ 2 * besselJ n₃ r ^ 2 * r
  have hf_cont : Continuous f :=
    ((((continuous_besselJ_int n₁).pow 2).mul ((continuous_besselJ_int n₂).pow 2)).mul
      ((continuous_besselJ_int n₃).pow 2)).mul continuous_id
  set m₀ : ℝ := min (besselJNatZero n₁.natAbs 1)
    (min (besselJNatZero n₂.natAbs 1) (besselJNatZero n₃.natAbs 1))
  have hm₀_pos : 0 < m₀ := lt_min (besselJNatZero_pos n₁.natAbs le_rfl)
    (lt_min (besselJNatZero_pos n₂.natAbs le_rfl) (besselJNatZero_pos n₃.natAbs le_rfl))
  set r₀ : ℝ := (1 / 2 : ℝ) * m₀
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hpos_of_lt (m : ℕ) (h : r₀ < besselJNatZero m 1) : 0 < besselJ (m : ℝ) r₀ := by
    rw [← besselJOrderZero_natCast] at h
    exact besselJ_pos_of_pos_of_lt_first_zero (by linarith [Nat.cast_nonneg (α := ℝ) m]) hr₀_pos h
  have hfr₀ : 0 < f r₀ := by
    have hm1 : m₀ ≤ besselJNatZero n₁.natAbs 1 := min_le_left _ _
    have hm2 : m₀ ≤ besselJNatZero n₂.natAbs 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hm3 : m₀ ≤ besselJNatZero n₃.natAbs 1 := (min_le_right _ _).trans (min_le_right _ _)
    have h1 := hpos_of_lt n₁.natAbs (by dsimp only [r₀]; linarith)
    have h2 := hpos_of_lt n₂.natAbs (by dsimp only [r₀]; linarith)
    have h3 := hpos_of_lt n₃.natAbs (by dsimp only [r₀]; linarith)
    dsimp only [f]; rw [besselJ_sq_eq_natAbs n₁, besselJ_sq_eq_natAbs n₂, besselJ_sq_eq_natAbs n₃]
    positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_Ioi.inter (isOpen_lt continuous_const hf_cont)) r₀ ⟨hr₀_pos, half_lt_self hfr₀⟩
  have hmem : ∀ r ∈ Icc (r₀ - δ / 2) (r₀ + δ / 2), r ∈ Metric.ball r₀ δ := fun r hr ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
  have hsub : Icc (r₀ - δ / 2) (r₀ + δ / 2) ⊆ Ioi 0 := fun r hr ↦ (hball (hmem r hr)).1
  have hle_int := (setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      ((integrableOn_besselSexticDiag n₁ n₂ n₃).mono_set hsub) measurableSet_Icc
      fun r hr ↦ (hball (hmem r hr)).2.le).trans
    (setIntegral_mono_set (integrableOn_besselSexticDiag n₁ n₂ n₃)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦ by dsimp [f]; positivity)
      (Filter.Eventually.of_forall hsub))
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)] at hle_int
  change _ ≤ besselSexticDiag n₁ n₂ n₃ at hle_int; nlinarith

/-- Sign invariance of `Real.besselSexticDiag` in its first order. -/
@[simp] theorem besselSexticDiag_neg_left (n₁ n₂ n₃ : ℤ) :
    besselSexticDiag (-n₁) n₂ n₃ = besselSexticDiag n₁ n₂ n₃ := by
  simp only [besselSexticDiag, besselJ_sq_neg_int]

/-- Sign invariance of `Real.besselSexticDiag` in its middle order. -/
@[simp] theorem besselSexticDiag_neg_mid (n₁ n₂ n₃ : ℤ) :
    besselSexticDiag n₁ (-n₂) n₃ = besselSexticDiag n₁ n₂ n₃ := by
  simp only [besselSexticDiag, besselJ_sq_neg_int]

/-- Sign invariance of `Real.besselSexticDiag` in its third order. -/
@[simp] theorem besselSexticDiag_neg_right (n₁ n₂ n₃ : ℤ) :
    besselSexticDiag n₁ n₂ (-n₃) = besselSexticDiag n₁ n₂ n₃ := by
  simp only [besselSexticDiag, besselJ_sq_neg_int]

/-- Commutativity of the first two orders of `Real.besselSexticDiag`. -/
theorem besselSexticDiag_comm_left_mid (n₁ n₂ n₃ : ℤ) :
    besselSexticDiag n₁ n₂ n₃ = besselSexticDiag n₂ n₁ n₃ := by
  simp only [besselSexticDiag]; congr 1; ext r; ring

/-- Commutativity of the last two orders of `Real.besselSexticDiag`. -/
theorem besselSexticDiag_comm_mid_right (n₁ n₂ n₃ : ℤ) :
    besselSexticDiag n₁ n₂ n₃ = besselSexticDiag n₁ n₃ n₂ := by
  simp only [besselSexticDiag]; congr 1; ext r; ring

/-- Commutativity of the first and third orders of `Real.besselSexticDiag`. -/
theorem besselSexticDiag_comm_left_right (n₁ n₂ n₃ : ℤ) :
    besselSexticDiag n₁ n₂ n₃ = besselSexticDiag n₃ n₂ n₁ := by
  simp only [besselSexticDiag]; congr 1; ext r; ring

/-! ### Cauchy–Schwarz and three-way Hölder inequalities -/

/-- **Cauchy–Schwarz inequality** for `Real.besselSexticIntegral`:
`|I(n₁, …, n₆)| ≤ √(I(n₁, n₂, n₃)) * √(I(n₄, n₅, n₆))`. -/
theorem abs_besselSexticIntegral_le (n₁ n₂ n₃ n₄ n₅ n₆ : ℤ) :
    |besselSexticIntegral n₁ n₂ n₃ n₄ n₅ n₆| ≤
      √(besselSexticDiag n₁ n₂ n₃) * √(besselSexticDiag n₄ n₅ n₆) := by
  set A : ℝ := besselSexticDiag n₁ n₂ n₃; set B : ℝ := besselSexticDiag n₄ n₅ n₆
  have hA : 0 < A := besselSexticDiag_pos n₁ n₂ n₃
  have hB : 0 < B := besselSexticDiag_pos n₄ n₅ n₆
  set t : ℝ := √B / √A
  have ht : 0 < t := div_pos (sqrt_pos.mpr hB) (sqrt_pos.mpr hA)
  let f : ℝ → ℝ := fun r ↦ besselJ n₁ r * besselJ n₂ r * besselJ n₃ r *
    besselJ n₄ r * besselJ n₅ r * besselJ n₆ r * r
  have hpt : ∀ r ∈ Ioi (0 : ℝ), |f r| ≤
      (t / 2) * (besselJ n₁ r ^ 2 * besselJ n₂ r ^ 2 * besselJ n₃ r ^ 2 * r) +
      (t⁻¹ / 2) * (besselJ n₄ r ^ 2 * besselJ n₅ r ^ 2 * besselJ n₆ r ^ 2 * r) :=
    fun r (hr : 0 < r) ↦ by
      set u : ℝ := |besselJ n₁ r * besselJ n₂ r * besselJ n₃ r|
      set v : ℝ := |besselJ n₄ r * besselJ n₅ r * besselJ n₆ r|
      have huv : u * v ≤ (t / 2) * u ^ 2 + (t⁻¹ / 2) * v ^ 2 := by
        have h1 : (√t * u - (√t)⁻¹ * v) ^ 2 = t * u ^ 2 - 2 * (u * v) + t⁻¹ * v ^ 2 := by
          rw [sub_sq, mul_pow, mul_pow, inv_pow, sq_sqrt ht.le]; field_simp [(sqrt_pos.mpr ht).ne']
        linarith [sq_nonneg (√t * u - (√t)⁻¹ * v)]
      have hf_eq : |f r| = (u * v) * r := by
        dsimp only [f, u, v]
        rw [show besselJ n₁ r * besselJ n₂ r * besselJ n₃ r * besselJ n₄ r * besselJ n₅ r *
            besselJ n₆ r * r = ((besselJ n₁ r * besselJ n₂ r * besselJ n₃ r) *
            (besselJ n₄ r * besselJ n₅ r * besselJ n₆ r)) * r by ring,
          abs_mul, abs_mul, abs_of_pos hr]
      rw [hf_eq, show besselJ n₁ r ^ 2 * besselJ n₂ r ^ 2 * besselJ n₃ r ^ 2 * r = u ^ 2 * r by
          dsimp [u]; rw [sq_abs]; ring,
        show besselJ n₄ r ^ 2 * besselJ n₅ r ^ 2 * besselJ n₆ r ^ 2 * r = v ^ 2 * r by
          dsimp [v]; rw [sq_abs]; ring]; nlinarith
  have hmono : ∫ r in Ioi (0 : ℝ), |f r| ≤ ∫ r in Ioi (0 : ℝ),
      ((t / 2) * (besselJ n₁ r ^ 2 * besselJ n₂ r ^ 2 * besselJ n₃ r ^ 2 * r) +
        (t⁻¹ / 2) * (besselJ n₄ r ^ 2 * besselJ n₅ r ^ 2 * besselJ n₆ r ^ 2 * r)) :=
    setIntegral_mono_on (integrableOn_besselSextic n₁ n₂ n₃ n₄ n₅ n₆).abs
      (((integrableOn_besselSexticDiag n₁ n₂ n₃).const_mul _).add
        ((integrableOn_besselSexticDiag n₄ n₅ n₆).const_mul _)) measurableSet_Ioi hpt
  rw [integral_add ((integrableOn_besselSexticDiag n₁ n₂ n₃).const_mul _)
    ((integrableOn_besselSexticDiag n₄ n₅ n₆).const_mul _),
    integral_const_mul, integral_const_mul] at hmono
  have habs : |besselSexticIntegral n₁ n₂ n₃ n₄ n₅ n₆| ≤ ∫ r in Ioi (0 : ℝ), |f r| := by
    simpa [besselSexticIntegral, f, Real.norm_eq_abs] using
      norm_integral_le_integral_norm (f := f) (μ := volume.restrict (Ioi (0 : ℝ)))
  have hrhs : (t / 2) * A + (t⁻¹ / 2) * B = √A * √B := by
    dsimp only [t]; field_simp [(sqrt_pos.mpr hA).ne', (sqrt_pos.mpr hB).ne']
    rw [sq_sqrt hA.le, sq_sqrt hB.le]; ring
  change ∫ r in Ioi (0 : ℝ), |f r| ≤ (t / 2) * A + (t⁻¹ / 2) * B at hmono
  exact habs.trans (hmono.trans_eq hrhs)

/-- Diagonal Cauchy–Schwarz inequality:
`I(a, b, c) ≤ √(I(a, a, c)) * √(I(b, b, c))`. -/
theorem besselSexticDiag_le_sqrt_mul_sqrt (a b c : ℤ) :
    besselSexticDiag a b c ≤ √(besselSexticDiag a a c) * √(besselSexticDiag b b c) := by
  rw [← abs_of_nonneg (besselSexticDiag_nonneg a b c), show besselSexticDiag a b c =
    besselSexticIntegral a a c b b c by
      simp only [besselSexticDiag, besselSexticIntegral]; congr 1; ext r; ring]
  exact abs_besselSexticIntegral_le a a c b b c

/-- Squared diagonal Cauchy–Schwarz inequality:
`I(a, b, c)^2 ≤ I(a, a, c) * I(b, b, c)`. -/
theorem besselSexticDiag_sq_le (a b c : ℤ) :
    besselSexticDiag a b c ^ 2 ≤ besselSexticDiag a a c * besselSexticDiag b b c :=
  (pow_le_pow_left₀ (besselSexticDiag_nonneg a b c) (besselSexticDiag_le_sqrt_mul_sqrt a b c)
    2).trans_eq (by rw [mul_pow, sq_sqrt (besselSexticDiag_nonneg a a c),
      sq_sqrt (besselSexticDiag_nonneg b b c)])

/-- **Three-way Hölder inequality** for `Real.besselSexticDiag`:
`I(a, b, c) ≤ (I(a, a, a) * I(b, b, b) * I(c, c, c)) ^ (1 / 3)`. -/
theorem besselSexticDiag_le_rpow_third (a b c : ℤ) :
    besselSexticDiag a b c ≤
      (besselSexticDiag a a a * besselSexticDiag b b b * besselSexticDiag c c c) ^
        ((1 : ℝ) / 3) := by
  set A : ℝ := besselSexticDiag a a a; set B : ℝ := besselSexticDiag b b b
  set C : ℝ := besselSexticDiag c c c
  have hA : 0 < A := besselSexticDiag_pos a a a; have hB : 0 < B := besselSexticDiag_pos b b b
  have hC : 0 < C := besselSexticDiag_pos c c c
  set α : ℝ := A ^ ((1 : ℝ) / 3); set β : ℝ := B ^ ((1 : ℝ) / 3); set γ : ℝ := C ^ ((1 : ℝ) / 3)
  have hα : 0 < α := rpow_pos_of_pos hA _; have hβ : 0 < β := rpow_pos_of_pos hB _
  have hγ : 0 < γ := rpow_pos_of_pos hC _
  have hα3 : α ^ 3 = A := by dsimp [α]; rw [← rpow_natCast (A ^ _), ← rpow_mul hA.le]; norm_num
  have hβ3 : β ^ 3 = B := by dsimp [β]; rw [← rpow_natCast (B ^ _), ← rpow_mul hB.le]; norm_num
  have hγ3 : γ ^ 3 = C := by dsimp [γ]; rw [← rpow_natCast (C ^ _), ← rpow_mul hC.le]; norm_num
  let ga : ℝ → ℝ := fun r ↦
    (1 / (3 * A)) * (besselJ a r ^ 2 * besselJ a r ^ 2 * besselJ a r ^ 2 * r)
  let gb : ℝ → ℝ := fun r ↦
    (1 / (3 * B)) * (besselJ b r ^ 2 * besselJ b r ^ 2 * besselJ b r ^ 2 * r)
  let gc : ℝ → ℝ := fun r ↦
    (1 / (3 * C)) * (besselJ c r ^ 2 * besselJ c r ^ 2 * besselJ c r ^ 2 * r)
  have hpt : ∀ r ∈ Ioi (0 : ℝ),
      (α * β * γ)⁻¹ * (besselJ a r ^ 2 * besselJ b r ^ 2 * besselJ c r ^ 2 * r) ≤
        (ga r + gb r) + gc r := fun r (hr : 0 < r) ↦ by
    set x : ℝ := besselJ a r ^ 2 / α; set y : ℝ := besselJ b r ^ 2 / β
    set z : ℝ := besselJ c r ^ 2 / γ
    have hx : 0 ≤ x := div_nonneg (sq_nonneg _) hα.le
    have hy : 0 ≤ y := div_nonneg (sq_nonneg _) hβ.le
    have hz : 0 ≤ z := div_nonneg (sq_nonneg _) hγ.le
    have hamgm : x * y * z ≤ (x ^ 3 + y ^ 3 + z ^ 3) / 3 := by
      have : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by positivity
      linarith
    rw [show (α * β * γ)⁻¹ * (besselJ a r ^ 2 * besselJ b r ^ 2 * besselJ c r ^ 2 * r) =
        (x * y * z) * r by dsimp [x, y, z]; field_simp [hα.ne', hβ.ne', hγ.ne'],
      show (ga r + gb r) + gc r = ((x ^ 3 + y ^ 3 + z ^ 3) / 3) * r by
        dsimp [ga, gb, gc, x, y, z]; rw [div_pow, div_pow, div_pow, hα3, hβ3, hγ3]
        field_simp [hA.ne', hB.ne', hC.ne']]
    exact mul_le_mul_of_nonneg_right hamgm hr.le
  have hia : IntegrableOn ga (Ioi 0) := (integrableOn_besselSexticDiag a a a).const_mul _
  have hib : IntegrableOn gb (Ioi 0) := (integrableOn_besselSexticDiag b b b).const_mul _
  have hic : IntegrableOn gc (Ioi 0) := (integrableOn_besselSexticDiag c c c).const_mul _
  have hab : IntegrableOn (fun r ↦ ga r + gb r) (Ioi 0) := hia.add hib
  have hmono : ∫ r in Ioi (0 : ℝ),
      (α * β * γ)⁻¹ * (besselJ a r ^ 2 * besselJ b r ^ 2 * besselJ c r ^ 2 * r) ≤
      ∫ r in Ioi (0 : ℝ), ((ga r + gb r) + gc r) :=
    setIntegral_mono_on ((integrableOn_besselSexticDiag a b c).const_mul _)
      (hab.add hic) measurableSet_Ioi hpt
  rw [integral_const_mul, integral_add hab hic, integral_add hia hib] at hmono
  dsimp only [ga, gb, gc] at hmono
  rw [integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  change (α * β * γ)⁻¹ * besselSexticDiag a b c ≤
    (1 / (3 * A)) * A + (1 / (3 * B)) * B + (1 / (3 * C)) * C at hmono
  rw [show (1 / (3 * A)) * A + (1 / (3 * B)) * B + (1 / (3 * C)) * C = 1 by
    field_simp [hA.ne', hB.ne', hC.ne']; ring] at hmono
  rw [show (A * B * C) ^ ((1 : ℝ) / 3) = α * β * γ by
    dsimp [α, β, γ]; rw [← mul_rpow hA.le hB.le, ← mul_rpow (mul_nonneg hA.le hB.le) hC.le]]
  have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ α * β * γ)
  rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_one] at hmul

/-- Cubed three-way Hölder inequality:
`I(a, b, c)^3 ≤ I(a, a, a) * I(b, b, b) * I(c, c, c)`. -/
theorem besselSexticDiag_cube_le (a b c : ℤ) :
    besselSexticDiag a b c ^ 3 ≤
      besselSexticDiag a a a * besselSexticDiag b b b * besselSexticDiag c c c :=
  (pow_le_pow_left₀ (besselSexticDiag_nonneg a b c) (besselSexticDiag_le_rpow_third a b c)
    3).trans_eq (by
      rw [← rpow_natCast (_ ^ _), ← rpow_mul (mul_nonneg (mul_nonneg
        (besselSexticDiag_nonneg a a a) (besselSexticDiag_nonneg b b b))
        (besselSexticDiag_nonneg c c c))]; norm_num)

/-! ### Exact integration-by-parts identities -/

/-- Exact integration-by-parts identity at order `0`:
`besselSexticDiag 0 0 0 = 5 * besselSexticDiag 1 0 0`. -/
theorem besselSexticDiag_zero_eq_five_mul :
    besselSexticDiag 0 0 0 = 5 * besselSexticDiag 1 0 0 := by
  let F : ℝ → ℝ := fun r ↦ r * besselJ 0 r ^ 5 * besselJ 1 r
  let f : ℝ → ℝ := fun r ↦
    besselJ ((0 : ℤ) : ℝ) r ^ 2 * besselJ ((0 : ℤ) : ℝ) r ^ 2 * besselJ ((0 : ℤ) : ℝ) r ^ 2 * r -
      5 * (besselJ ((1 : ℤ) : ℝ) r ^ 2 * besselJ ((0 : ℤ) : ℝ) r ^ 2 *
        besselJ ((0 : ℤ) : ℝ) r ^ 2 * r)
  have hF_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt F (f r) r := fun r _ ↦ by
    have hd0 : HasDerivAt (besselJ 0) (-besselJ 1 r) r := by
      simpa [deriv_besselJ_zero_eq_neg_besselJ_one] using
        (analyticAt_besselJ_natCast 0 r).differentiableAt.hasDerivAt
    have hd1 : HasDerivAt (fun y : ℝ ↦ y * besselJ 1 y) (r * besselJ 0 r) r := by
      have h1 := hasDerivAt_besselJ_int 1 r; norm_num at h1
      refine ((hasDerivAt_id' r).fun_mul h1).congr_deriv ?_
      have hrec := two_mul_self_mul_besselJ 1 r; norm_num at hrec; linear_combination hrec / 2
    rw [show F = fun y : ℝ ↦ besselJ 0 y ^ 5 * (y * besselJ 1 y) by ext y; dsimp [F]; ring]
    exact ((hd0.pow 5).fun_mul hd1).congr_deriv
      (by dsimp only [Pi.pow_apply, f]; simp only [Int.cast_zero, Int.cast_one]; ring)
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    obtain ⟨C₀, _, hb₀⟩ := exists_abs_besselJ_int_le_rpow_neg_half 0
    obtain ⟨C₁, _, hb₁⟩ := exists_abs_besselJ_int_le_rpow_neg_half 1
    refine squeeze_zero_norm' (a := fun r : ℝ ↦ (C₀ ^ 5 * C₁) * r ^ (-2 : ℝ)) ?_
      (by simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul (C₀ ^ 5 * C₁))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have h0 := hb₀ r hr; have h1 := hb₁ r hr; simp only [Int.cast_zero, Int.cast_one] at h0 h1
    dsimp only [F]; rw [norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos hr0]
    refine (by gcongr : r * |besselJ 0 r| ^ 5 * |besselJ 1 r| ≤
      r * (C₀ * r ^ (-(1 : ℝ) / 2)) ^ 5 * (C₁ * r ^ (-(1 : ℝ) / 2))).trans_eq ?_
    have hpow : r * (r ^ (-(1 : ℝ) / 2)) ^ 5 * r ^ (-(1 : ℝ) / 2) = r ^ (-2 : ℝ) := by
      rw [← rpow_natCast (r ^ _), ← rpow_mul hr0.le]
      nth_rw 1 [← rpow_one r]; rw [← rpow_add hr0, ← rpow_add hr0]; norm_num
    linear_combination (C₀ ^ 5 * C₁) * hpow
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv
    ((integrableOn_besselSexticDiag 0 0 0).sub ((integrableOn_besselSexticDiag 1 0 0).const_mul 5))
    hF_tend
  simp only [F, zero_mul, sub_zero] at hval; dsimp only [f] at hval
  rw [integral_sub (integrableOn_besselSexticDiag 0 0 0)
    ((integrableOn_besselSexticDiag 1 0 0).const_mul 5), integral_const_mul] at hval
  change besselSexticDiag 0 0 0 - 5 * besselSexticDiag 1 0 0 = 0 at hval; linarith

/-- Exact integration-by-parts identity for all integer orders `n : ℤ`:
`besselSexticDiag n n (n - 1) = besselSexticDiag n n (n + 1)`. -/
theorem besselSexticDiag_sub_one_eq_add_one_int (n : ℤ) :
    besselSexticDiag n n (n - 1) = besselSexticDiag n n (n + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let F : ℝ → ℝ := fun r ↦ ((2 * (n : ℝ)) / 3) * besselJ n r ^ 6
  let f : ℝ → ℝ := fun r ↦
    besselJ n r ^ 2 * besselJ n r ^ 2 * besselJ (n - 1 : ℤ) r ^ 2 * r -
      besselJ n r ^ 2 * besselJ n r ^ 2 * besselJ (n + 1 : ℤ) r ^ 2 * r
  have hF_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt F (f r) r := fun r _ ↦ by
    refine (((hasDerivAt_besselJ_int n r).pow 6).const_mul ((2 * (n : ℝ)) / 3)).congr_deriv ?_
    have hrec := two_mul_self_mul_besselJ (n : ℝ) r; dsimp only [f]
    rw [show ((n - 1 : ℤ) : ℝ) = (n : ℝ) - 1 by push_cast; ring,
      show ((n + 1 : ℤ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
    linear_combination besselJ n r ^ 4 * (besselJ ((n : ℝ) - 1) r - besselJ ((n : ℝ) + 1) r) * hrec
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    obtain ⟨C, _, hb⟩ := exists_abs_besselJ_int_le_rpow_neg_half n
    refine squeeze_zero_norm' (a := fun r : ℝ ↦ (|2 * (n : ℝ) / 3| * C ^ 6) * r ^ (-3 : ℝ)) ?_
      (by simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).const_mul _)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr; have h1 := hb r hr
    dsimp only [F]; rw [norm_eq_abs, abs_mul, abs_pow]
    refine (by gcongr : |2 * (n : ℝ) / 3| * |besselJ n r| ^ 6 ≤
      |2 * (n : ℝ) / 3| * (C * r ^ (-(1 : ℝ) / 2)) ^ 6).trans_eq ?_
    have hpow : (r ^ (-(1 : ℝ) / 2)) ^ 6 = r ^ (-3 : ℝ) := by
      rw [← rpow_natCast (r ^ _), ← rpow_mul hr0.le]; norm_num
    linear_combination (|2 * (n : ℝ) / 3| * C ^ 6) * hpow
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv
    ((integrableOn_besselSexticDiag n n (n - 1)).sub (integrableOn_besselSexticDiag n n (n + 1)))
    hF_tend
  have hJn0 : besselJ n 0 = 0 := by simp [besselJ_zero, Int.cast_ne_zero.mpr hn]
  dsimp only [f] at hval
  rw [show F 0 = 0 by simp [F, hJn0], sub_zero,
    integral_sub (integrableOn_besselSexticDiag n n (n - 1))
      (integrableOn_besselSexticDiag n n (n + 1))] at hval
  change besselSexticDiag n n (n - 1) - besselSexticDiag n n (n + 1) = 0 at hval; linarith

/-- Exact integration-by-parts identity for natural orders `1 ≤ n`:
`besselSexticDiag n n (n - 1) = besselSexticDiag n n (n + 1)`. -/
theorem besselSexticDiag_sub_one_eq_add_one {n : ℕ} (hn : 1 ≤ n) :
    besselSexticDiag n n (n - 1 : ℕ) = besselSexticDiag n n (n + 1 : ℕ) := by
  have h := besselSexticDiag_sub_one_eq_add_one_int (n : ℤ)
  rwa [show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega, Nat.cast_add, Nat.cast_one]

end Real

end
