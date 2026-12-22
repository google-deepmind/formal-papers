module

public import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Koornwinder–Schwartz Product Map and Generalized Translation on the Parabolic Biangle

This module constructs the Koornwinder–Schwartz four-variable product map, associated product
probability measure for $0 \le b \le a$, generalized translation operator, Lebesgue-density
representation for $0 < b < a$, base-case identities, and parameter-sharpness counterexamples
on the parabolic biangle $\Pi = \{(x_1, x_2) \in \mathbb{R}^2 : x_1^2 \le x_2 \le 1\}$,
proved completely under standard Lean axioms.

## Main declarations

* `ParabolicBiangle.parabolicProductAux`, `ParabolicBiangle.parabolicProductMap`,
  `ParabolicBiangle.parabolicProductMeasure`, `ParabolicBiangle.parabolicProductDensity`, and
  `ParabolicBiangle.parabolicTranslate`: the Koornwinder–Schwartz product map into $\Pi$, product
  probability measure for $0 \le b \le a$, Lebesgue density for $0 < b < a$, and generalized
  translation operator.
* `ParabolicBiangle.parabolicProductMap_mem_parabolicBiangle`,
  `ParabolicBiangle.isProbabilityMeasure_parabolicProductMeasure`, and
  `ParabolicBiangle.abs_parabolicTranslate_le`: domain invariance, probability normalization across
  all four boundary regimes, and uniform contraction.
* `ParabolicBiangle.parabolicBasisFun_zero_zero_mul_eq_translate`,
  `ParabolicBiangle.parabolicBasisFun_corner_mul_eq_translate`,
  `ParabolicBiangle.integral_parabolicMeasure_abs_parabolicCesaroKernel_zero`, and
  `ParabolicBiangle.not_exists_probMeasure_product_zero_one`: base-case identities and
  sharpness counterexample showing that hypergroup positivity fails when $b > a$.

## References

* Yuan Xu, *Fourier orthogonal series on a paraboloid*, arXiv:2108.00247 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Polynomial
open scoped Nat Topology ENNReal

namespace ParabolicBiangle

local notation "JB" => jacobiBetaConst
local notation "GW" => gegenbauerWeightConst

private lemma intervalIntegrable_rpow_one_sub {u v : ℝ} (hu : -1 < u) (hv : -1 < v) :
    IntervalIntegrable (fun s : ℝ ↦ s ^ u * (1 - s) ^ v) volume 0 1 := by
  simpa [add_sub_cancel_right] using
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := u + 1) (b := v + 1)
      (by linarith) (by linarith)

section ProductMapMeasureAndTranslate

/-- Auxiliary bilinear-radial quantity
`x.1 * y.1 + √((x.2 - x.1 ^ 2) * (y.2 - y.1 ^ 2)) * cos ψ₂` appearing in the
Koornwinder–Schwartz product map on `parabolicBiangle`. -/
def parabolicProductAux (x y : ℝ × ℝ) (ψ₂ : ℝ) : ℝ :=
  x.1 * y.1 + Real.sqrt ((x.2 - x.1 ^ 2) * (y.2 - y.1 ^ 2)) * Real.cos ψ₂

/-- Definitional unfolding of `parabolicProductAux`. -/
theorem parabolicProductAux_def (x y : ℝ × ℝ) (ψ₂ : ℝ) : parabolicProductAux x y ψ₂ =
    x.1 * y.1 + Real.sqrt ((x.2 - x.1 ^ 2) * (y.2 - y.1 ^ 2)) * Real.cos ψ₂ := (rfl)

/-- Symmetry of `parabolicProductAux` in `x` and `y`. -/
theorem parabolicProductAux_symm (x y : ℝ × ℝ) (ψ₂ : ℝ) :
    parabolicProductAux x y ψ₂ = parabolicProductAux y x ψ₂ := by
  rw [parabolicProductAux_def, parabolicProductAux_def, mul_comm x.1, mul_comm (x.2 - x.1 ^ 2)]

@[simp] theorem parabolicProductAux_corner_left (y : ℝ × ℝ) (ψ₂ : ℝ) :
    parabolicProductAux parabolicCorner y ψ₂ = y.1 := by rw [parabolicProductAux_def]; simp

/-- For `x, y ∈ parabolicBiangle`, `(parabolicProductAux x y ψ₂) ^ 2 ≤ x.2 * y.2`. -/
theorem parabolicProductAux_sq_le {x y : ℝ × ℝ} (hx : x ∈ parabolicBiangle)
    (hy : y ∈ parabolicBiangle) (ψ₂ : ℝ) : (parabolicProductAux x y ψ₂) ^ 2 ≤ x.2 * y.2 := by
  have hx0 : 0 ≤ x.2 - x.1 ^ 2 := sub_nonneg.mpr (mem_parabolicBiangle_iff.mp hx).1
  have hy0 : 0 ≤ y.2 - y.1 ^ 2 := sub_nonneg.mpr (mem_parabolicBiangle_iff.mp hy).1
  set u := Real.sqrt (x.2 - x.1 ^ 2); set v := Real.sqrt (y.2 - y.1 ^ 2)
  have hu : x.2 = x.1 ^ 2 + u ^ 2 := by linarith [Real.sq_sqrt hx0]
  have hv : y.2 = y.1 ^ 2 + v ^ 2 := by linarith [Real.sq_sqrt hy0]
  rw [parabolicProductAux_def, Real.sqrt_mul hx0]
  have hid : x.2 * y.2 - (x.1 * y.1 + u * v * Real.cos ψ₂) ^ 2 = (x.1 * v - y.1 * u *
      Real.cos ψ₂) ^ 2 + (y.1 ^ 2 + v ^ 2) * u ^ 2 * (1 - Real.cos ψ₂ ^ 2) := by rw [hu, hv]; ring
  nlinarith [sq_nonneg (x.1 * v - y.1 * u * Real.cos ψ₂),
    mul_nonneg (by positivity : 0 ≤ (y.1 ^ 2 + v ^ 2) * u ^ 2)
      (sub_nonneg.mpr (Real.cos_sq_le_one ψ₂))]

/-- Koornwinder–Schwartz four-variable product map `parabolicProductMap x y (r, ψ₁, ψ₂, ψ₃)` on
`parabolicBiangle`. -/
def parabolicProductMap (x y : ℝ × ℝ) (ω : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (parabolicProductAux x y ω.2.2.1 + ω.1 * Real.sqrt ((1 - x.2) * (1 - y.2)) * Real.cos ω.2.1,
    x.2 * y.2 + ω.1 ^ 2 * (1 - x.2) * (1 - y.2) + 2 * ω.1 * Real.sqrt ((1 - x.2) * (1 - y.2)) *
      (parabolicProductAux x y ω.2.2.1 * Real.cos ω.2.1 + Real.sqrt (x.2 * y.2 -
        (parabolicProductAux x y ω.2.2.1) ^ 2) * Real.sin ω.2.1 * Real.cos ω.2.2.2))

/-- Definitional unfolding of `parabolicProductMap`. -/
theorem parabolicProductMap_def (x y : ℝ × ℝ) (ω : ℝ × ℝ × ℝ × ℝ) : parabolicProductMap x y ω =
    (parabolicProductAux x y ω.2.2.1 + ω.1 * Real.sqrt ((1 - x.2) * (1 - y.2)) * Real.cos ω.2.1,
      x.2 * y.2 + ω.1 ^ 2 * (1 - x.2) * (1 - y.2) + 2 * ω.1 * Real.sqrt ((1 - x.2) * (1 - y.2)) *
        (parabolicProductAux x y ω.2.2.1 * Real.cos ω.2.1 + Real.sqrt (x.2 * y.2 -
          (parabolicProductAux x y ω.2.2.1) ^ 2) * Real.sin ω.2.1 * Real.cos ω.2.2.2)) := (rfl)

@[simp] theorem parabolicProductMap_fst (x y : ℝ × ℝ) (ω : ℝ × ℝ × ℝ × ℝ) :
    (parabolicProductMap x y ω).1 = parabolicProductAux x y ω.2.2.1 +
      ω.1 * Real.sqrt ((1 - x.2) * (1 - y.2)) * Real.cos ω.2.1 := (rfl)

@[simp] theorem parabolicProductMap_snd (x y : ℝ × ℝ) (ω : ℝ × ℝ × ℝ × ℝ) :
    (parabolicProductMap x y ω).2 = x.2 * y.2 + ω.1 ^ 2 * (1 - x.2) * (1 - y.2) + 2 * ω.1 *
      Real.sqrt ((1 - x.2) * (1 - y.2)) * (parabolicProductAux x y ω.2.2.1 * Real.cos ω.2.1 +
        Real.sqrt (x.2 * y.2 - (parabolicProductAux x y ω.2.2.1) ^ 2) *
          Real.sin ω.2.1 * Real.cos ω.2.2.2) := (rfl)

/-- Symmetry of `parabolicProductMap` in `x` and `y`. -/
theorem parabolicProductMap_symm (x y : ℝ × ℝ) (ω : ℝ × ℝ × ℝ × ℝ) :
    parabolicProductMap x y ω = parabolicProductMap y x ω := by
  ext <;> simp [parabolicProductAux_symm x y, mul_comm (1 - x.2), mul_comm x.2]; ring

@[simp] theorem parabolicProductMap_corner_left (y : ℝ × ℝ) (ω : ℝ × ℝ × ℝ × ℝ) :
    parabolicProductMap parabolicCorner y ω = y := by ext <;> simp

@[simp] theorem parabolicProductMap_corner_right (x : ℝ × ℝ) (ω : ℝ × ℝ × ℝ × ℝ) :
    parabolicProductMap x parabolicCorner ω = x := by
  rw [parabolicProductMap_symm, parabolicProductMap_corner_left]

/-- Joint continuity of `parabolicProductMap`. -/
theorem continuous_parabolicProductMap : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) ↦
    parabolicProductMap p.1 p.2.1 p.2.2 := by
  simp_rw [parabolicProductMap_def, parabolicProductAux_def]; fun_prop

/-- Joint measurability of `parabolicProductMap`. -/
theorem measurable_parabolicProductMap : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) ↦
    parabolicProductMap p.1 p.2.1 p.2.2 := continuous_parabolicProductMap.measurable

/-- Closure of `parabolicBiangle` under `parabolicProductMap` for `ω ∈ [0, 1] × [0, π]³`. -/
theorem parabolicProductMap_mem_parabolicBiangle {x y : ℝ × ℝ}
    (hx : x ∈ parabolicBiangle) (hy : y ∈ parabolicBiangle) {ω : ℝ × ℝ × ℝ × ℝ}
    (hω : ω.1 ∈ Set.Icc 0 1 ∧ ω.2.1 ∈ Set.Icc 0 Real.pi ∧
      ω.2.2.1 ∈ Set.Icc 0 Real.pi ∧ ω.2.2.2 ∈ Set.Icc 0 Real.pi) :
    parabolicProductMap x y ω ∈ parabolicBiangle := by
  have hx2 := snd_mem_Icc_of_mem_parabolicBiangle hx
  have hy2 := snd_mem_Icc_of_mem_parabolicBiangle hy
  set A := parabolicProductAux x y ω.2.2.1; set B := Real.sqrt (x.2 * y.2 - A ^ 2)
  set S := Real.sqrt ((1 - x.2) * (1 - y.2)); set r := ω.1
  set c1 := Real.cos ω.2.1; set s1 := Real.sin ω.2.1; set c3 := Real.cos ω.2.2.2
  have hB2 : B ^ 2 = x.2 * y.2 - A ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (parabolicProductAux_sq_le hx hy ω.2.2.1))
  have hS2 : S ^ 2 = (1 - x.2) * (1 - y.2) :=
    Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hx2.2) (sub_nonneg.mpr hy2.2))
  have hcs1 : c1 ^ 2 + s1 ^ 2 = 1 := Real.cos_sq_add_sin_sq ω.2.1
  have hc3 : 0 ≤ 1 - c3 ^ 2 := sub_nonneg.mpr (Real.cos_sq_le_one ω.2.2.2)
  rw [mem_parabolicBiangle_iff, parabolicProductMap_fst, parabolicProductMap_snd]
  refine ⟨?_, ?_⟩
  · have hdiff : x.2 * y.2 + r ^ 2 * (1 - x.2) * (1 - y.2) + 2 * r * S * (A * c1 + B * s1 * c3) -
        (A + r * S * c1) ^ 2 = (B * c3 + r * S * s1) ^ 2 + B ^ 2 * (1 - c3 ^ 2) := by
      linear_combination -hB2 - r ^ 2 * hS2 - r ^ 2 * S ^ 2 * hcs1
    nlinarith [sq_nonneg (B * c3 + r * S * s1), mul_nonneg (sq_nonneg B) hc3]
  · set ux := Real.sqrt x.2; set vx := Real.sqrt (1 - x.2)
    set uy := Real.sqrt y.2; set vy := Real.sqrt (1 - y.2)
    have hux2 : ux ^ 2 = x.2 := Real.sq_sqrt hx2.1
    have hvx2 : vx ^ 2 = 1 - x.2 := Real.sq_sqrt (sub_nonneg.mpr hx2.2)
    have huy2 : uy ^ 2 = y.2 := Real.sq_sqrt hy2.1
    have hvy2 : vy ^ 2 = 1 - y.2 := Real.sq_sqrt (sub_nonneg.mpr hy2.2)
    have hD_sq : (ux * uy) ^ 2 - (A * c1 + B * s1 * c3) ^ 2 =
        (A * s1 - B * c1 * c3) ^ 2 + B ^ 2 * (1 - c3 ^ 2) := by
      linear_combination uy ^ 2 * hux2 + x.2 * huy2 - hB2 - (A ^ 2 + B ^ 2 * c3 ^ 2) * hcs1
    have hAB_le : A * c1 + B * s1 * c3 ≤ ux * uy := by
      have : 0 ≤ ux * uy := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith [sq_nonneg (A * s1 - B * c1 * c3), mul_nonneg (sq_nonneg B) hc3]
    have h1_sub : 1 - (ux * uy + S) ^ 2 = (ux * vy - vx * uy) ^ 2 := by
      rw [show S = vx * vy from Real.sqrt_mul (sub_nonneg.mpr hx2.2) _]
      linear_combination -(uy ^ 2 + vy ^ 2) * (hux2 + hvx2) - (huy2 + hvy2)
    have hid : (ux * uy + r * S) ^ 2 - (x.2 * y.2 + r ^ 2 * (1 - x.2) * (1 - y.2) +
        2 * r * S * (A * c1 + B * s1 * c3)) =
        2 * (r * S) * (ux * uy - (A * c1 + B * s1 * c3)) := by
      linear_combination uy ^ 2 * hux2 + x.2 * huy2 + r ^ 2 * hS2
    have hrS : 0 ≤ 2 * (r * S) := mul_nonneg two_pos.le (mul_nonneg hω.1.1 (Real.sqrt_nonneg _))
    nlinarith [sq_nonneg (ux * vy - vx * uy), mul_nonneg hrS (sub_nonneg.mpr hAB_le),
      mul_nonneg (Real.sqrt_nonneg x.2) (Real.sqrt_nonneg y.2),
      mul_le_of_le_one_left (Real.sqrt_nonneg ((1 - x.2) * (1 - y.2))) hω.1.2, hω.1.1]

/-- Radial factor probability measure on `[0, 1]` in the Koornwinder–Schwartz product formula:
absolutely continuous on `(0, 1)` for `b < a` and `Measure.dirac 1` when `a ≤ b`. -/
def parabolicRadialMeasure (a b : ℝ) : Measure ℝ :=
  if b < a then (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun r ↦ ENNReal.ofReal
    (2 * Polynomial.jacobiBetaConst b (a - b - 1) * r ^ (2 * b + 1) *
      (1 - r ^ 2) ^ (a - b - 1)) else Measure.dirac 1

/-- Definitional unfolding of `parabolicRadialMeasure`. -/
theorem parabolicRadialMeasure_def (a b : ℝ) : parabolicRadialMeasure a b =
    if b < a then (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun r ↦ ENNReal.ofReal
      (2 * Polynomial.jacobiBetaConst b (a - b - 1) * r ^ (2 * b + 1) *
        (1 - r ^ 2) ^ (a - b - 1)) else Measure.dirac 1 := (rfl)

/-- First polar angle probability measure on `(0, π)` with density proportional to
`(sin ψ) ^ (2 * b)`. -/
def parabolicPolarMeasure1 (b : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).withDensity fun ψ ↦
    ENNReal.ofReal (Polynomial.gegenbauerWeightConst b * (Real.sin ψ) ^ (2 * b))

/-- Definitional unfolding of `parabolicPolarMeasure1`. -/
theorem parabolicPolarMeasure1_def (b : ℝ) : parabolicPolarMeasure1 b =
    (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).withDensity fun ψ ↦
      ENNReal.ofReal (Polynomial.gegenbauerWeightConst b * (Real.sin ψ) ^ (2 * b)) := (rfl)

/-- Second and third polar angle probability measures on `[0, π]`: absolutely continuous on
`(0, π)` with density proportional to `(sin ψ) ^ (2 * b - 1)` when `0 < b`, and the symmetric
two-point Bernoulli measure `(1 / 2) • δ₀ + (1 / 2) • δ_π` when `b ≤ 0`. -/
def parabolicPolarMeasure2 (b : ℝ) : Measure ℝ :=
  if 0 < b then (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).withDensity fun ψ ↦ ENNReal.ofReal
    (Polynomial.gegenbauerWeightConst (b - 1 / 2) * (Real.sin ψ) ^ (2 * b - 1))
  else (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac Real.pi

/-- Definitional unfolding of `parabolicPolarMeasure2`. -/
theorem parabolicPolarMeasure2_def (b : ℝ) : parabolicPolarMeasure2 b =
    if 0 < b then (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).withDensity fun ψ ↦ ENNReal.ofReal
      (Polynomial.gegenbauerWeightConst (b - 1 / 2) * (Real.sin ψ) ^ (2 * b - 1))
    else (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac Real.pi := (rfl)

/-- Koornwinder–Schwartz product probability measure on `ℝ × ℝ × ℝ × ℝ` supported on
`[0, 1] × [0, π]³`. -/
def parabolicProductMeasure (a b : ℝ) : Measure (ℝ × ℝ × ℝ × ℝ) :=
  (parabolicRadialMeasure a b).prod ((parabolicPolarMeasure1 b).prod
    ((parabolicPolarMeasure2 b).prod (parabolicPolarMeasure2 b)))

/-- Definitional unfolding of `parabolicProductMeasure`. -/
theorem parabolicProductMeasure_def (a b : ℝ) : parabolicProductMeasure a b =
    (parabolicRadialMeasure a b).prod ((parabolicPolarMeasure1 b).prod
      ((parabolicPolarMeasure2 b).prod (parabolicPolarMeasure2 b))) := (rfl)

private lemma isProbabilityMeasure_sin_withDensity {lam : ℝ} (hlam : -1 / 2 < lam) :
    IsProbabilityMeasure ((volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).withDensity fun ψ ↦
      ENNReal.ofReal (GW lam * (Real.sin ψ) ^ (2 * lam))) := by
  have hc := gegenbauerWeightConst_pos hlam; have heq := intervalIntegral_sin_rpow hlam
  have hi : IntervalIntegrable (fun θ : ℝ ↦ (Real.sin θ) ^ (2 * lam)) volume 0 Real.pi := by
    by_contra h; exact absurd (heq ▸ intervalIntegral.integral_undef h) (by positivity)
  have hon :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mp hi).const_mul (GW lam)
  have hnn :
      0 ≤ᵐ[volume.restrict (Set.Ioo 0 Real.pi)] fun ψ ↦ GW lam * (Real.sin ψ) ^ (2 * lam) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hψ ↦
      mul_nonneg hc.le (Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2).le _)
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hon hnn, MeasureTheory.integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    heq, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]

/-- `parabolicPolarMeasure1 b` is a probability measure whenever `-1 / 2 < b`. -/
theorem isProbabilityMeasure_parabolicPolarMeasure1 {b : ℝ} (hb : -1 / 2 < b) :
    IsProbabilityMeasure (parabolicPolarMeasure1 b) :=
  parabolicPolarMeasure1_def b ▸ isProbabilityMeasure_sin_withDensity hb

/-- `parabolicPolarMeasure2 b` is a probability measure for all `b : ℝ`. -/
theorem isProbabilityMeasure_parabolicPolarMeasure2 (b : ℝ) :
    IsProbabilityMeasure (parabolicPolarMeasure2 b) := by
  rw [parabolicPolarMeasure2_def]; split_ifs
  · exact show 2 * b - 1 = 2 * (b - 1 / 2) by ring ▸
      isProbabilityMeasure_sin_withDensity (by linarith)
  · exact ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

/-- `parabolicRadialMeasure a b` is a probability measure whenever `-1 < b` and `b ≤ a`. -/
theorem isProbabilityMeasure_parabolicRadialMeasure {a b : ℝ} (hb : -1 < b) (_hba : b ≤ a) :
    IsProbabilityMeasure (parabolicRadialMeasure a b) := by
  rw [parabolicRadialMeasure_def]; split_ifs with hlt
  · refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    set c := JB b (a - b - 1); have hc := jacobiBetaConst_pos hb (by linarith : -1 < a - b - 1)
    have himg : (fun r : ℝ ↦ r ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext u; refine ⟨fun ⟨r, hr, h⟩ ↦ h ▸ ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩,
        fun hu ↦ ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu.1,
          by simpa using Real.sqrt_lt_sqrt hu.1.le hu.2⟩, Real.sq_sqrt hu.1.le⟩⟩
    have hjac := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun r : ℝ ↦ r ^ 2)
      (f' := fun r : ℝ ↦ 2 * r) measurableSet_Ioo
      (fun r _ ↦ ((hasDerivAt_pow 2 r).hasDerivWithinAt).congr_deriv (by ring))
      (fun _ (h1 : _ ∈ Set.Ioo (0 : ℝ) 1) _ (h2 : _ ∈ Set.Ioo (0 : ℝ) 1) h ↦
        (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id fun _ ↦ by exfalso; linarith [h1.1, h2.1])
      (fun u : ℝ ↦ ENNReal.ofReal (c * (u ^ b * (1 - u) ^ (a - b - 1))))
    rw [himg] at hjac
    have hcongr : ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (2 * c * r ^ (2 * b + 1) * (1 - r ^ 2) ^ (a - b - 1)) =
        ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal |2 * r| *
          ENNReal.ofReal (c * ((r ^ 2) ^ b * (1 - r ^ 2) ^ (a - b - 1))) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hr2 : 0 ≤ 2 * r := by linarith [hr.1]
      rw [abs_of_nonneg hr2, ← ENNReal.ofReal_mul hr2]
      have hpow : r * (r ^ 2) ^ b = r ^ (2 * b + 1) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.1.le,
          show ((2 : ℕ) : ℝ) * b = 2 * b by norm_num]
        conv_lhs => lhs; rw [← Real.rpow_one r]
        rw [← Real.rpow_add hr.1, add_comm]
      congr 1; rw [← hpow]; ring
    have hon : IntegrableOn (fun u : ℝ ↦ c * (u ^ b * (1 - u) ^ (a - b - 1)))
        (Set.Ioo 0 1) volume := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_rpow_one_sub hb (by linarith))).const_mul c
    have hae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun u : ℝ ↦ c * (u ^ b * (1 - u) ^ (a - b - 1)) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun _ hu ↦ mul_nonneg hc.le
        (mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _))
    rw [hcongr, ← hjac, ← ofReal_integral_eq_lintegral_ofReal hon hae_nn,
      MeasureTheory.integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral_rpow_one_sub_rpow hb (by linarith), mul_inv_cancel₀ hc.ne',
      ENNReal.ofReal_one]
  · infer_instance

/-- For `0 ≤ b` and `b ≤ a`, `parabolicProductMeasure a b` is a probability measure. -/
theorem isProbabilityMeasure_parabolicProductMeasure {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    IsProbabilityMeasure (parabolicProductMeasure a b) := by
  have := isProbabilityMeasure_parabolicRadialMeasure (by linarith : -1 < b) hba
  have := isProbabilityMeasure_parabolicPolarMeasure1 (by linarith : -1 / 2 < b)
  have := isProbabilityMeasure_parabolicPolarMeasure2 b
  rw [parabolicProductMeasure_def]; infer_instance

private lemma ae_prod_and {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p : α → Prop} {q : β → Prop}
    (hp : ∀ᵐ a ∂μ, p a) (hq : ∀ᵐ b ∂ν, q b) : ∀ᵐ x ∂(μ.prod ν), p x.1 ∧ q x.2 :=
  (Measure.quasiMeasurePreserving_fst.ae hp).and (Measure.quasiMeasurePreserving_snd.ae hq)

/-- Under `parabolicProductMeasure a b` (`0 ≤ b ≤ a`), almost every `ω` belongs to
`[0, 1] × [0, π]³`. -/
theorem ae_parabolicProductMeasure_mem {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    ∀ᵐ ω ∂(parabolicProductMeasure a b),
      ω.1 ∈ Set.Icc 0 1 ∧ ω.2.1 ∈ Set.Icc 0 Real.pi ∧
        ω.2.2.1 ∈ Set.Icc 0 Real.pi ∧ ω.2.2.2 ∈ Set.Icc 0 Real.pi := by
  have := isProbabilityMeasure_parabolicRadialMeasure (by linarith : -1 < b) hba
  have := isProbabilityMeasure_parabolicPolarMeasure1 (by linarith : -1 / 2 < b)
  have := isProbabilityMeasure_parabolicPolarMeasure2 b
  have hIoo {s t : Set ℝ} (hs : MeasurableSet s) (hst : s ⊆ t) (w : ℝ → ℝ≥0∞) :
      ∀ᵐ u ∂((volume.restrict s).withDensity w), u ∈ t :=
    withDensity_absolutelyContinuous _ _ ((ae_restrict_mem hs).mono fun _ h ↦ hst h)
  have hr : ∀ᵐ r ∂(parabolicRadialMeasure a b), r ∈ Set.Icc (0 : ℝ) 1 := by
    rw [parabolicRadialMeasure_def]; split_ifs
    exacts [hIoo measurableSet_Ioo Set.Ioo_subset_Icc_self _, by simp]
  have hp1 : ∀ᵐ ψ ∂(parabolicPolarMeasure1 b), ψ ∈ Set.Icc (0 : ℝ) Real.pi :=
    hIoo measurableSet_Ioo Set.Ioo_subset_Icc_self _
  have hp2 : ∀ᵐ ψ ∂(parabolicPolarMeasure2 b), ψ ∈ Set.Icc (0 : ℝ) Real.pi := by
    rw [parabolicPolarMeasure2_def]; split_ifs
    · exact hIoo measurableSet_Ioo Set.Ioo_subset_Icc_self _
    · rw [ae_iff]; simp [Real.pi_nonneg]
  rw [parabolicProductMeasure_def]; exact ae_prod_and hr (ae_prod_and hp1 (ae_prod_and hp2 hp2))

/-- Koornwinder–Schwartz generalized translation operator on `parabolicBiangle`. -/
def parabolicTranslate (a b : ℝ) (x : ℝ × ℝ) (g : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  ∫ ω, g (parabolicProductMap x y ω) ∂(parabolicProductMeasure a b)

/-- Definitional unfolding of `parabolicTranslate`. -/
theorem parabolicTranslate_def (a b : ℝ) (x : ℝ × ℝ) (g : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    parabolicTranslate a b x g y =
      ∫ ω, g (parabolicProductMap x y ω) ∂(parabolicProductMeasure a b) := (rfl)

/-- Symmetry of `parabolicTranslate` in `x` and `y`. -/
theorem parabolicTranslate_symm (a b : ℝ) (x y : ℝ × ℝ) (g : ℝ × ℝ → ℝ) :
    parabolicTranslate a b x g y = parabolicTranslate a b y g x := by
  simp_rw [parabolicTranslate_def, parabolicProductMap_symm x y]

/-- `parabolicTranslate` preserves constant functions for `0 ≤ b ≤ a`. -/
@[simp] theorem parabolicTranslate_const {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (x y : ℝ × ℝ) (c : ℝ) : parabolicTranslate a b x (fun _ ↦ c) y = c := by
  have := isProbabilityMeasure_parabolicProductMeasure hb hba; simp [parabolicTranslate_def]

/-- Evaluation of `parabolicTranslate` at `x = parabolicCorner` reproduces `g y` for
`0 ≤ b ≤ a`. -/
@[simp] theorem parabolicTranslate_corner_left {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (g : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : parabolicTranslate a b parabolicCorner g y = g y := by
  have := isProbabilityMeasure_parabolicProductMeasure hb hba; simp [parabolicTranslate_def]

/-- Evaluation of `parabolicTranslate` at `y = parabolicCorner` reproduces `g x` for
`0 ≤ b ≤ a`. -/
@[simp] theorem parabolicTranslate_corner_right {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (x : ℝ × ℝ) (g : ℝ × ℝ → ℝ) : parabolicTranslate a b x g parabolicCorner = g x := by
  rw [parabolicTranslate_symm, parabolicTranslate_corner_left hb hba]

/-- Every `ContinuousOn g parabolicBiangle` is integrable under `parabolicProductMeasure a b`
composed with `parabolicProductMap x y` for `0 ≤ b ≤ a` and `x, y ∈ parabolicBiangle`. -/
theorem integrable_parabolicProductMeasure_of_continuousOn {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    {x y : ℝ × ℝ} (hx : x ∈ parabolicBiangle) (hy : y ∈ parabolicBiangle)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g parabolicBiangle) :
    Integrable (fun ω ↦ g (parabolicProductMap x y ω)) (parabolicProductMeasure a b) := by
  have := isProbabilityMeasure_parabolicProductMeasure hb hba
  set K : Set (ℝ × ℝ × ℝ × ℝ) :=
    Set.Icc 0 1 ×ˢ (Set.Icc 0 Real.pi ×ˢ (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi))
  have hc_ω : Continuous (parabolicProductMap x y) := continuous_parabolicProductMap.comp
    (Continuous.prodMk_right x |>.comp (Continuous.prodMk_right y))
  have hmaps : Set.MapsTo (parabolicProductMap x y) K parabolicBiangle := fun ω hω ↦
    parabolicProductMap_mem_parabolicBiangle hx hy ⟨hω.1, hω.2.1, hω.2.2.1, hω.2.2.2⟩
  have hK : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hon := (hg.comp hc_ω.continuousOn hmaps).integrableOn_compact
    (μ := parabolicProductMeasure a b) hK
  rwa [IntegrableOn,
    Measure.restrict_eq_self_of_ae_mem (ae_parabolicProductMeasure_mem hb hba)] at hon

/-- Uniform contraction bound for `parabolicTranslate` (`0 ≤ b ≤ a`,
`x, y ∈ parabolicBiangle`). -/
theorem abs_parabolicTranslate_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    {x y : ℝ × ℝ} (hx : x ∈ parabolicBiangle) (hy : y ∈ parabolicBiangle)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g parabolicBiangle)
    {M : ℝ} (hM : ∀ z ∈ parabolicBiangle, |g z| ≤ M) :
    |parabolicTranslate a b x g y| ≤ M := by
  have := isProbabilityMeasure_parabolicProductMeasure hb hba; rw [parabolicTranslate_def]
  calc |∫ ω, g (parabolicProductMap x y ω) ∂(parabolicProductMeasure a b)|
      ≤ ∫ ω, |g (parabolicProductMap x y ω)| ∂(parabolicProductMeasure a b) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _, M ∂(parabolicProductMeasure a b) :=
        integral_mono_ae (integrable_parabolicProductMeasure_of_continuousOn hb hba hx hy hg).abs
          (integrable_const M) ((ae_parabolicProductMeasure_mem hb hba).mono fun ω hω ↦
            hM _ (parabolicProductMap_mem_parabolicBiangle hx hy hω))
    _ = M := by simp

/-- Joint Lebesgue density of `parabolicProductMeasure a b` on `(0, 1) × (0, π)³` in the strictly
interior parameter regime `0 < b` and `b < a`. -/
def parabolicProductDensity (a b : ℝ) (ω : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (2 * Polynomial.jacobiBetaConst b (a - b - 1) * ω.1 ^ (2 * b + 1) *
      (1 - ω.1 ^ 2) ^ (a - b - 1)) *
    (Polynomial.gegenbauerWeightConst b * (Real.sin ω.2.1) ^ (2 * b)) *
    (Polynomial.gegenbauerWeightConst (b - 1 / 2) * (Real.sin ω.2.2.1) ^ (2 * b - 1)) *
    (Polynomial.gegenbauerWeightConst (b - 1 / 2) * (Real.sin ω.2.2.2) ^ (2 * b - 1))

/-- Definitional unfolding of `parabolicProductDensity`. -/
theorem parabolicProductDensity_def (a b : ℝ) (ω : ℝ × ℝ × ℝ × ℝ) :
    parabolicProductDensity a b ω =
      (2 * Polynomial.jacobiBetaConst b (a - b - 1) * ω.1 ^ (2 * b + 1) *
          (1 - ω.1 ^ 2) ^ (a - b - 1)) *
        (Polynomial.gegenbauerWeightConst b * (Real.sin ω.2.1) ^ (2 * b)) *
        (Polynomial.gegenbauerWeightConst (b - 1 / 2) * (Real.sin ω.2.2.1) ^ (2 * b - 1)) *
        (Polynomial.gegenbauerWeightConst (b - 1 / 2) * (Real.sin ω.2.2.2) ^ (2 * b - 1)) := (rfl)

private lemma integral_withDensity_Ioo {s : Set ℝ} (hs : MeasurableSet s) {w : ℝ → ℝ}
    (hw_m : Measurable w) (hw_nn : ∀ t ∈ s, 0 ≤ w t) (F : ℝ → ℝ) :
    ∫ t, F t ∂((volume.restrict s).withDensity fun t ↦ ENNReal.ofReal (w t)) =
      ∫ t in s, w t * F t := by
  rw [integral_withDensity_eq_integral_toReal_smul hw_m.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun hs fun t ht ↦ by rw [ENNReal.toReal_ofReal (hw_nn t ht), smul_eq_mul]

/-- Explicit four-fold Lebesgue integral formula for `parabolicTranslate` when `0 < b` and
`b < a`. -/
theorem parabolicTranslate_eq_integral_density {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {x y : ℝ × ℝ} (hx : x ∈ parabolicBiangle) (hy : y ∈ parabolicBiangle)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g parabolicBiangle) :
    parabolicTranslate a b x g y =
      ∫ r in Set.Ioo (0 : ℝ) 1, ∫ ψ₁ in Set.Ioo (0 : ℝ) Real.pi,
        ∫ ψ₂ in Set.Ioo (0 : ℝ) Real.pi, ∫ ψ₃ in Set.Ioo (0 : ℝ) Real.pi,
          parabolicProductDensity a b (r, ψ₁, ψ₂, ψ₃) *
            g (parabolicProductMap x y (r, ψ₁, ψ₂, ψ₃)) := by
  have := isProbabilityMeasure_parabolicRadialMeasure (by linarith : -1 < b) hba.le
  have := isProbabilityMeasure_parabolicPolarMeasure1 (by linarith : -1 / 2 < b)
  have := isProbabilityMeasure_parabolicPolarMeasure2 b
  have hint := integrable_parabolicProductMeasure_of_continuousOn hb.le hba.le hx hy hg
  rw [parabolicProductMeasure_def] at hint
  rw [parabolicTranslate_def, parabolicProductMeasure_def, integral_prod _ hint]
  have hstep : ∫ r, (∫ p, g (parabolicProductMap x y (r, p)) ∂((parabolicPolarMeasure1 b).prod
          ((parabolicPolarMeasure2 b).prod (parabolicPolarMeasure2 b))))
        ∂(parabolicRadialMeasure a b) =
      ∫ r, (∫ ψ₁, (∫ ψ₂, (∫ ψ₃, g (parabolicProductMap x y (r, ψ₁, ψ₂, ψ₃))
        ∂(parabolicPolarMeasure2 b)) ∂(parabolicPolarMeasure2 b))
        ∂(parabolicPolarMeasure1 b)) ∂(parabolicRadialMeasure a b) := by
    refine integral_congr_ae (hint.prod_right_ae.mono fun r hr ↦ ?_); dsimp only
    rw [integral_prod _ hr]
    exact integral_congr_ae (hr.prod_right_ae.mono fun ψ₁ hψ₁ ↦ integral_prod _ hψ₁)
  have hc_r := jacobiBetaConst_pos (by linarith : -1 < b) (by linarith : -1 < a - b - 1)
  have hc_1 := gegenbauerWeightConst_pos (by linarith : -1 / 2 < b)
  have hc_2 := gegenbauerWeightConst_pos (by linarith : -1 / 2 < b - 1 / 2)
  rw [hstep, parabolicRadialMeasure_def, ite_eq_left_iff.mpr fun h ↦ absurd hba h,
    parabolicPolarMeasure1_def, parabolicPolarMeasure2_def,
    ite_eq_left_iff.mpr fun h ↦ absurd hb h,
    integral_withDensity_Ioo measurableSet_Ioo (by fun_prop) fun r hr ↦ mul_nonneg (mul_nonneg
      (by positivity) (Real.rpow_nonneg hr.1.le _)) (Real.rpow_nonneg (sub_nonneg.mpr
        (by nlinarith [hr.1, hr.2])) _)]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  rw [integral_withDensity_Ioo measurableSet_Ioo (by fun_prop) (fun ψ hψ ↦ mul_nonneg hc_1.le
    (Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2).le _)),
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun ψ₁ _ ↦ ?_
  rw [integral_withDensity_Ioo measurableSet_Ioo (by fun_prop) (fun ψ hψ ↦ mul_nonneg hc_2.le
    (Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2).le _)),
    ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun ψ₂ _ ↦ ?_
  rw [integral_withDensity_Ioo measurableSet_Ioo (by fun_prop) (fun ψ hψ ↦ mul_nonneg hc_2.le
    (Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2).le _)),
    ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun ψ₃ _ ↦ by
    rw [parabolicProductDensity_def]; ring

/-- Degree-zero base case of the Koornwinder–Schwartz product formula (`0 ≤ b ≤ a`). -/
theorem parabolicBasisFun_zero_zero_mul_eq_translate {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (x y : ℝ × ℝ) : parabolicBasisFun a b 0 0 x * parabolicBasisFun a b 0 0 y =
      parabolicBasisFun a b 0 0 parabolicCorner *
        parabolicTranslate a b x (parabolicBasisFun a b 0 0) y := by
  have h0 : parabolicBasisFun a b 0 0 = fun _ ↦ 1 := funext (parabolicBasisFun_zero_zero a b)
  rw [h0, parabolicTranslate_const hb hba]

/-- Corner base case `x = parabolicCorner` of the Koornwinder–Schwartz product formula
(`0 ≤ b ≤ a`). -/
theorem parabolicBasisFun_corner_mul_eq_translate {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (k n : ℕ) (y : ℝ × ℝ) :
    parabolicBasisFun a b k n parabolicCorner * parabolicBasisFun a b k n y =
      parabolicBasisFun a b k n parabolicCorner *
        parabolicTranslate a b parabolicCorner (parabolicBasisFun a b k n) y := by
  rw [parabolicTranslate_corner_left hb hba]

/-- Degree-zero `L¹(parabolicMeasure a b)` norm of the corner Cesàro kernel equals `1`. -/
theorem integral_parabolicMeasure_abs_parabolicCesaroKernel_zero {a b : ℝ}
    (ha : -1 < a) (hb : -1 / 2 < b) (δ : ℝ) :
    ∫ x, |parabolicCesaroKernel a b δ 0 parabolicCorner x| ∂(parabolicMeasure a b) = 1 := by
  have := isProbabilityMeasure_parabolicMeasure ha hb; simp [parabolicCesaroKernel_zero ha hb]

/-- Sharpness of the hypothesis `b ≤ a` in the Koornwinder–Schwartz product formula: at
`a = 0, b = 1, k = 0, n = 1` (`b > a`) and `x = y = (0, 0) ∈ parabolicBiangle`, no probability
measure `μ` and a.e.-`parabolicBiangle`-valued map `ξ` can represent the product
`parabolicBasisFun 0 1 0 1 (0, 0) ^ 2` as `parabolicBasisFun 0 1 0 1 (1, 1) * ∫ P(ξ) dμ`. -/
theorem not_exists_probMeasure_product_zero_one
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → ℝ × ℝ) (hξ : ∀ᵐ ω ∂μ, ξ ω ∈ parabolicBiangle) :
    parabolicBasisFun 0 1 0 1 (0, 0) * parabolicBasisFun 0 1 0 1 (0, 0) ≠
      parabolicBasisFun 0 1 0 1 parabolicCorner * ∫ ω, parabolicBasisFun 0 1 0 1 (ξ ω) ∂μ := by
  have hval (z : ℝ × ℝ) : parabolicBasisFun 0 1 0 1 z = 2 - 3 * z.2 := by
    rw [parabolicBasisFun_def, Polynomial.jacobiPoly_eq_sum_sub_one ℝ (1 + (0 : ℕ)) 0 (1 - 0)]
    simp [Finset.sum_range_succ]; ring
  rw [hval (0, 0), hval parabolicCorner, parabolicCorner_snd]; intro heq
  by_cases hint : Integrable (fun ω ↦ parabolicBasisFun 0 1 0 1 (ξ ω)) μ
  · have habs : |∫ ω, parabolicBasisFun 0 1 0 1 (ξ ω) ∂μ| ≤ 2 :=
      abs_integral_le_integral_abs.trans <|
        (integral_mono_ae hint.abs (integrable_const 2) (hξ.mono fun ω hω ↦ by
          have hz := snd_mem_Icc_of_mem_parabolicBiangle hω
          dsimp only; rw [hval (ξ ω), abs_le]; constructor <;> linarith [hz.1, hz.2])).trans
          (by simp)
    rw [show ∫ ω, parabolicBasisFun 0 1 0 1 (ξ ω) ∂μ = -4 by linarith] at habs; norm_num at habs
  · rw [integral_undef hint] at heq; norm_num at heq

end ProductMapMeasureAndTranslate

end ParabolicBiangle
