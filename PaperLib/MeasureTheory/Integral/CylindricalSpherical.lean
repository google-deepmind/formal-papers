module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Cylindrical-Spherical Coordinates and Real Euler Beta Integrals

Real Euler Beta integrals, trigonometric power integrals on `(0, π / 2)` and `(0, π)`,
radial and cylindrical-spherical integration formulas on orthogonal products `E₁ × E₂` of
nontrivial finite-dimensional real inner product spaces (including the codimension-1
specialization `E₁ × ℝ`), and the sharp local integrability characterization of anisotropic
power weights `‖x‖ ^ a * √(‖x‖ ^ 2 + ‖y‖ ^ 2) ^ b`.

## Main declarations

- `Real.betaIntegral`, `Real.betaIntegral_def`: real Euler Beta integral on `(0, 1)`.
- `Real.integrableOn_rpow_mul_one_sub_rpow_Ioo_iff`,
  `Real.betaIntegral_eq_complex_betaIntegral`, `Real.betaIntegral_eq_Gamma_mul_div`,
  `Real.betaIntegral_pos`, `Real.betaIntegral_symm`, `Real.betaIntegral_add_one_left`,
  `Real.betaIntegral_add_one_right`, `Real.betaIntegral_half_half`: integrability,
  Gamma-quotient evaluation, positivity, symmetry, recurrence, and `B(1/2, 1/2) = π`.
- `Real.integrableOn_sin_rpow_mul_cos_rpow_Ioo_pi_div_two_iff`,
  `Real.integral_sin_rpow_mul_cos_rpow_Ioo_pi_div_two`,
  `Real.integral_sin_rpow_mul_cos_rpow_Ioo_pi_div_two_eq_Gamma`,
  `Real.integrableOn_sin_rpow_Ioo_pi_iff`, `Real.integral_sin_rpow_Ioo_pi`,
  `Real.integral_sin_rpow_Ioo_pi_eq_Gamma`, `Real.integral_sin_rpow_one_Ioo_pi`:
  integrability and Beta/Gamma evaluation of `sin φ ^ a * cos φ ^ b` on `(0, π / 2)` and
  `sin φ ^ a` on `(0, π)`.
- `MeasureTheory.toSphere_volume_apply_univ_eq_roundSphereVolume`,
  `MeasureTheory.lintegral_fun_norm_volume`: unit-sphere total surface measure and radial
  Lebesgue integral on a nontrivial finite-dimensional real inner product space.
- `MeasureTheory.lintegral_prod_norm_cylindrical`,
  `MeasureTheory.lintegral_prod_norm_spherical`,
  `MeasureTheory.setLIntegral_prod_norm_spherical`,
  `MeasureTheory.integrable_prod_norm_spherical_iff`,
  `MeasureTheory.integrableOn_prod_norm_spherical_iff`,
  `MeasureTheory.integral_prod_norm_spherical`,
  `MeasureTheory.setIntegral_prod_norm_spherical`,
  `MeasureTheory.integral_prod_norm_spherical_mul`: cylindrical and cylindrical-spherical
  integration formulas on `E₁ × E₂`.
- `MeasureTheory.lintegral_prod_real_spherical`,
  `MeasureTheory.integrable_prod_real_spherical_iff`,
  `MeasureTheory.integral_prod_real_spherical`,
  `MeasureTheory.setIntegral_prod_real_norm_spherical`: codimension-1 cylindrical-spherical
  formulas on `E₁ × ℝ` over `(0, ∞) × (0, π)`.
- `MeasureTheory.integrableOn_prod_norm_rpow_ball_iff`,
  `MeasureTheory.locallyIntegrable_prod_norm_rpow_iff`,
  `MeasureTheory.locallyIntegrable_prod_norm_rpow_real_neg_half`,
  `MeasureTheory.not_locallyIntegrable_prod_norm_rpow_real_neg_one`: sharp ball and local
  integrability criteria for `‖p.1‖ ^ a * √(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ^ b`, with boundary witnesses.

## References

* Xia Huang, Dong Ye, *On Sharp Anisotropic Hardy Inequalities*, arXiv:2411.12322 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology

/-! ### Part 1: Real Euler Beta Integral and Trigonometric Power Integrals -/

namespace Real

/-- **Real Euler Beta integral** on `(0, 1)`:
`Real.betaIntegral a b = ∫ t in (0, 1), t ^ (a - 1) * (1 - t) ^ (b - 1)`. -/
def betaIntegral (a b : ℝ) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1)

/-- Definitional unfolding lemma for `Real.betaIntegral`. -/
theorem betaIntegral_def (a b : ℝ) :
    Real.betaIntegral a b = ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
  rw [betaIntegral]

/-- Sharp integrability criterion for the real Euler Beta integrand on `(0, 1)`:
`t ^ (a - 1) * (1 - t) ^ (b - 1)` is integrable on `(0, 1)` if and only if `0 < a` and `0 < b`. -/
theorem integrableOn_rpow_mul_one_sub_rpow_Ioo_iff {a b : ℝ} :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) (Set.Ioo 0 1) ↔
      0 < a ∧ 0 < b :=
  TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff

/-- Identification of `Real.betaIntegral a b` with `Complex.betaIntegral a b` under the coercion
`ℝ → ℂ`. Both sides converge precisely when `0 < a` and `0 < b` and agree unconditionally as
Bochner integrals. -/
theorem betaIntegral_eq_complex_betaIntegral (a b : ℝ) :
    (Real.betaIntegral a b : ℂ) = Complex.betaIntegral a b := by
  rw [betaIntegral_def, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← RCLike.ofReal_eq_complex_ofReal, ← integral_ofReal (𝕜 := ℂ)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [RCLike.ofReal_eq_complex_ofReal]
  push_cast
  rw [Complex.ofReal_cpow ht.1.le, Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
  push_cast
  rfl

/-- **Euler's Beta–Gamma identity** for real parameters `a > 0` and `b > 0`:
`Real.betaIntegral a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)`. -/
theorem betaIntegral_eq_Gamma_mul_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.betaIntegral a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  rw [betaIntegral_def, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact TauCeti.integral_rpow_mul_one_sub_rpow ha hb

/-- Positivity of `Real.betaIntegral a b` for `0 < a` and `0 < b`. -/
theorem betaIntegral_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < Real.betaIntegral a b := by
  rw [betaIntegral_eq_Gamma_mul_div ha hb]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
    (Real.Gamma_pos_of_pos (add_pos ha hb))

/-- Symmetry `Real.betaIntegral b a = Real.betaIntegral a b` for all `a, b : ℝ`, obtained via
the reflection `t ↦ 1 - t` on `(0, 1)`. -/
theorem betaIntegral_symm (a b : ℝ) :
    Real.betaIntegral b a = Real.betaIntegral a b := by
  rw [betaIntegral_def, betaIntegral_def, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ t ^ (b - 1) * (1 - t) ^ (a - 1)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simpa [sub_zero, sub_self, sub_sub_cancel, mul_comm] using h.symm

/-- First-parameter recurrence for `Real.betaIntegral`: for `0 < a` and `0 < b`,
`Real.betaIntegral (a + 1) b = a / (a + b) * Real.betaIntegral a b`. -/
theorem betaIntegral_add_one_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.betaIntegral (a + 1) b = a / (a + b) * Real.betaIntegral a b := by
  rw [betaIntegral_eq_Gamma_mul_div (by linarith) hb, betaIntegral_eq_Gamma_mul_div ha hb,
    show a + 1 + b = (a + b) + 1 by ring, Real.Gamma_add_one ha.ne',
    Real.Gamma_add_one (add_pos ha hb).ne']
  field_simp

/-- Second-parameter recurrence for `Real.betaIntegral`: for `0 < a` and `0 < b`,
`Real.betaIntegral a (b + 1) = b / (a + b) * Real.betaIntegral a b`. -/
theorem betaIntegral_add_one_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.betaIntegral a (b + 1) = b / (a + b) * Real.betaIntegral a b := by
  rw [← betaIntegral_symm a (b + 1), betaIntegral_add_one_left hb ha,
    betaIntegral_symm a b, add_comm b a]

/-- Explicit evaluation `Real.betaIntegral (1 / 2) (1 / 2) = Real.pi`. -/
theorem betaIntegral_half_half : Real.betaIntegral (1 / 2) (1 / 2) = Real.pi := by
  rw [betaIntegral_eq_Gamma_mul_div (by norm_num) (by norm_num),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one_half_eq, Real.Gamma_one, div_one,
    Real.mul_self_sqrt Real.pi_pos.le]

/-! #### Trigonometric power integrals on `(0, π / 2)` and `(0, π)` -/

private lemma image_sin_sq_Ioo_pi_div_two :
    (fun φ : ℝ ↦ Real.sin φ ^ 2) '' Set.Ioo 0 (Real.pi / 2) = Set.Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    have hsin_pos : 0 < Real.sin φ :=
      Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [Real.pi_pos, hφ.2])
    have hsin_lt : Real.sin φ < 1 := by
      simpa [Real.sin_pi_div_two] using
        Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos, hφ.1], hφ.2.le⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ hφ.2
    exact ⟨sq_pos_of_pos hsin_pos, by nlinarith⟩
  · intro ht
    have hsqrt_lt : √t < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt ht.1.le ht.2
    refine ⟨Real.arcsin √t,
      ⟨Real.arcsin_pos.mpr (Real.sqrt_pos.mpr ht.1), Real.arcsin_lt_pi_div_two.mpr hsqrt_lt⟩, ?_⟩
    dsimp only
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg t]) hsqrt_lt.le, Real.sq_sqrt ht.1.le]

private lemma monotoneOn_sin_sq_Ioo_pi_div_two :
    MonotoneOn (fun φ : ℝ ↦ Real.sin φ ^ 2) (Set.Ioo 0 (Real.pi / 2)) := fun x hx y hy hxy ↦
  pow_le_pow_left₀
    (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [Real.pi_pos, hx.2]))
    (Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos, hx.1], hx.2.le⟩
      ⟨by linarith [Real.pi_pos, hy.1], hy.2.le⟩ hxy) 2

private lemma hasDerivAt_sin_sq (φ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sin x ^ 2) (2 * Real.sin φ * Real.cos φ) φ := by
  have h := (Real.hasDerivAt_sin φ).pow 2
  convert h using 1
  ring

private lemma sin_sq_subst_eq (a b : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) :
    (2 * Real.sin φ * Real.cos φ) *
        ((Real.sin φ ^ 2) ^ ((a + 1) / 2 - 1) *
          (1 - Real.sin φ ^ 2) ^ ((b + 1) / 2 - 1)) =
      2 * (Real.sin φ ^ a * Real.cos φ ^ b) := by
  have hsin : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [Real.pi_pos, hφ.2])
  have hcos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hφ.1], hφ.2⟩
  rw [show 1 - Real.sin φ ^ 2 = Real.cos φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ],
    ← Real.rpow_natCast (Real.sin φ) 2, ← Real.rpow_natCast (Real.cos φ) 2,
    ← Real.rpow_mul hsin.le, ← Real.rpow_mul hcos.le,
    show ((2 : ℕ) : ℝ) * ((a + 1) / 2 - 1) = a - 1 by push_cast; ring,
    show ((2 : ℕ) : ℝ) * ((b + 1) / 2 - 1) = b - 1 by push_cast; ring]
  have hs : Real.sin φ * Real.sin φ ^ (a - 1) = Real.sin φ ^ a := by
    rw [show a = 1 + (a - 1) by ring, Real.rpow_add hsin, Real.rpow_one]; ring_nf
  have hc : Real.cos φ * Real.cos φ ^ (b - 1) = Real.cos φ ^ b := by
    rw [show b = 1 + (b - 1) by ring, Real.rpow_add hcos, Real.rpow_one]; ring_nf
  calc
    (2 * Real.sin φ * Real.cos φ) * (Real.sin φ ^ (a - 1) * Real.cos φ ^ (b - 1))
      = 2 * ((Real.sin φ * Real.sin φ ^ (a - 1)) * (Real.cos φ * Real.cos φ ^ (b - 1))) := by
        ring
    _ = 2 * (Real.sin φ ^ a * Real.cos φ ^ b) := by rw [hs, hc]

/-- Sharp integrability criterion for `sin φ ^ a * cos φ ^ b` on `(0, π / 2)`:
the product is integrable on `(0, π / 2)` if and only if `-1 < a` and `-1 < b`. -/
theorem integrableOn_sin_rpow_mul_cos_rpow_Ioo_pi_div_two_iff {a b : ℝ} :
    IntegrableOn (fun φ : ℝ ↦ Real.sin φ ^ a * Real.cos φ ^ b)
        (Set.Ioo 0 (Real.pi / 2)) ↔ -1 < a ∧ -1 < b := by
  have hchg := MeasureTheory.integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioo (fun φ _ ↦ (hasDerivAt_sin_sq φ).hasDerivWithinAt)
    monotoneOn_sin_sq_Ioo_pi_div_two
    (fun t : ℝ ↦ t ^ ((a + 1) / 2 - 1) * (1 - t) ^ ((b + 1) / 2 - 1))
  rw [image_sin_sq_Ioo_pi_div_two, integrableOn_rpow_mul_one_sub_rpow_Ioo_iff] at hchg
  have hcongr :
      IntegrableOn
          (fun φ : ℝ ↦ (2 * Real.sin φ * Real.cos φ) •
            ((Real.sin φ ^ 2) ^ ((a + 1) / 2 - 1) *
              (1 - Real.sin φ ^ 2) ^ ((b + 1) / 2 - 1)))
          (Set.Ioo 0 (Real.pi / 2)) ↔
        IntegrableOn (fun φ : ℝ ↦ (2 : ℝ) * (Real.sin φ ^ a * Real.cos φ ^ b))
          (Set.Ioo 0 (Real.pi / 2)) :=
    integrableOn_congr_fun
      (fun φ hφ ↦ by simpa [smul_eq_mul] using sin_sq_subst_eq a b hφ) measurableSet_Ioo
  rw [hcongr, IntegrableOn,
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℝ) ≠ 0))] at hchg
  rw [IntegrableOn, ← hchg]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Change of variables `t = sin(φ) ^ 2` expressing the trigonometric power integral on
`(0, π / 2)` in terms of `Real.betaIntegral`:
`∫ φ in (0, π / 2), sin φ ^ a * cos φ ^ b = (1 / 2) * Real.betaIntegral ((a + 1) / 2)
((b + 1) / 2)`. Both sides converge precisely when `-1 < a` and `-1 < b` and agree
unconditionally as Bochner integrals. -/
theorem integral_sin_rpow_mul_cos_rpow_Ioo_pi_div_two (a b : ℝ) :
    ∫ φ in Set.Ioo 0 (Real.pi / 2), Real.sin φ ^ a * Real.cos φ ^ b =
      (1 / 2) * Real.betaIntegral ((a + 1) / 2) ((b + 1) / 2) := by
  have hchg := MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioo (fun φ _ ↦ (hasDerivAt_sin_sq φ).hasDerivWithinAt)
    monotoneOn_sin_sq_Ioo_pi_div_two
    (fun t : ℝ ↦ t ^ ((a + 1) / 2 - 1) * (1 - t) ^ ((b + 1) / 2 - 1))
  rw [image_sin_sq_Ioo_pi_div_two, ← betaIntegral_def] at hchg
  have hcongr :
      ∫ φ in Set.Ioo 0 (Real.pi / 2),
          (2 * Real.sin φ * Real.cos φ) •
            ((Real.sin φ ^ 2) ^ ((a + 1) / 2 - 1) *
              (1 - Real.sin φ ^ 2) ^ ((b + 1) / 2 - 1)) =
        ∫ φ in Set.Ioo 0 (Real.pi / 2), (2 : ℝ) * (Real.sin φ ^ a * Real.cos φ ^ b) :=
    setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ by
      simpa [smul_eq_mul] using sin_sq_subst_eq a b hφ
  rw [hcongr, integral_const_mul] at hchg
  linarith

/-- Gamma-function evaluation of `∫ φ in (0, π / 2), sin φ ^ a * cos φ ^ b` for `-1 < a` and
`-1 < b`. -/
theorem integral_sin_rpow_mul_cos_rpow_Ioo_pi_div_two_eq_Gamma {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    ∫ φ in Set.Ioo 0 (Real.pi / 2), Real.sin φ ^ a * Real.cos φ ^ b =
      Real.Gamma ((a + 1) / 2) * Real.Gamma ((b + 1) / 2) /
        (2 * Real.Gamma ((a + b) / 2 + 1)) := by
  rw [integral_sin_rpow_mul_cos_rpow_Ioo_pi_div_two,
    betaIntegral_eq_Gamma_mul_div (by linarith) (by linarith),
    show (a + 1) / 2 + (b + 1) / 2 = (a + b) / 2 + 1 by ring]
  ring

private lemma preimage_sub_pi_Ioo_pi_div_two :
    (fun φ : ℝ ↦ Real.pi - φ) ⁻¹' Set.Ioo 0 (Real.pi / 2) = Set.Ioo (Real.pi / 2) Real.pi := by
  ext φ; simp only [Set.mem_preimage, Set.mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma Ioo_pi_ae_eq_union :
    (Set.Ioo (0 : ℝ) Real.pi : Set ℝ) =ᵐ[volume]
      Set.Ioo (0 : ℝ) (Real.pi / 2) ∪ Set.Ioo (Real.pi / 2) Real.pi := by
  have heq : (Set.Ioo (0 : ℝ) Real.pi : Set ℝ) \ {Real.pi / 2} =
      Set.Ioo (0 : ℝ) (Real.pi / 2) ∪ Set.Ioo (Real.pi / 2) Real.pi := by
    ext x; simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_union]
    constructor
    · rintro ⟨⟨h0, hπ⟩, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h0, hlt⟩
      · exact Or.inr ⟨hgt, hπ⟩
    · rintro (⟨h0, hlt⟩ | ⟨hgt, hπ⟩)
      · exact ⟨⟨h0, by linarith [Real.pi_pos]⟩, hlt.ne⟩
      · exact ⟨⟨by linarith [Real.pi_pos], hπ⟩, hgt.ne'⟩
  rw [← heq]
  exact (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right
    (measure_singleton (Real.pi / 2)))).symm

private lemma integrableOn_sin_rpow_Ioo_pi_div_two_pi_iff {a : ℝ} :
    IntegrableOn (fun φ : ℝ ↦ Real.sin φ ^ a) (Set.Ioo (Real.pi / 2) Real.pi) ↔
      IntegrableOn (fun φ : ℝ ↦ Real.sin φ ^ a) (Set.Ioo 0 (Real.pi / 2)) := by
  have h := (Measure.measurePreserving_sub_left volume Real.pi).integrableOn_comp_preimage
    (Homeomorph.subLeft Real.pi).measurableEmbedding
    (f := fun φ : ℝ ↦ Real.sin φ ^ a) (s := Set.Ioo 0 (Real.pi / 2))
  rw [preimage_sub_pi_Ioo_pi_div_two] at h
  simpa only [Function.comp_def, Real.sin_pi_sub] using h

/-- Sharp integrability criterion for `sin φ ^ a` on `(0, π)`:
`sin φ ^ a` is integrable on `(0, π)` if and only if `-1 < a`. -/
theorem integrableOn_sin_rpow_Ioo_pi_iff {a : ℝ} :
    IntegrableOn (fun φ : ℝ ↦ Real.sin φ ^ a) (Set.Ioo 0 Real.pi) ↔ -1 < a := by
  rw [integrableOn_congr_set_ae Ioo_pi_ae_eq_union, integrableOn_union,
    integrableOn_sin_rpow_Ioo_pi_div_two_pi_iff, and_self]
  have h0 : (fun φ : ℝ ↦ Real.sin φ ^ a) = fun φ : ℝ ↦ Real.sin φ ^ a * Real.cos φ ^ (0 : ℝ) := by
    ext φ; rw [Real.rpow_zero, mul_one]
  rw [h0, integrableOn_sin_rpow_mul_cos_rpow_Ioo_pi_div_two_iff]
  norm_num

/-- Evaluation of `∫ φ in (0, π), sin φ ^ a` in terms of `Real.betaIntegral`:
`∫ φ in (0, π), sin φ ^ a = Real.betaIntegral ((a + 1) / 2) (1 / 2)`.
Both sides converge precisely when `-1 < a` and agree unconditionally as Bochner integrals. -/
theorem integral_sin_rpow_Ioo_pi (a : ℝ) :
    ∫ φ in Set.Ioo 0 Real.pi, Real.sin φ ^ a =
      Real.betaIntegral ((a + 1) / 2) (1 / 2) := by
  by_cases ha : -1 < a
  · have hhalf : IntegrableOn (fun φ : ℝ ↦ Real.sin φ ^ a) (Set.Ioo 0 (Real.pi / 2)) := by
      have h0 : (fun φ : ℝ ↦ Real.sin φ ^ a) =
          fun φ : ℝ ↦ Real.sin φ ^ a * Real.cos φ ^ (0 : ℝ) := by
        ext φ; rw [Real.rpow_zero, mul_one]
      rw [h0, integrableOn_sin_rpow_mul_cos_rpow_Ioo_pi_div_two_iff]
      exact ⟨ha, by norm_num⟩
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) (Real.pi / 2)) (Set.Ioo (Real.pi / 2) Real.pi) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h1.2 h2.1
    have hsymm :
        ∫ φ in Set.Ioo (Real.pi / 2) Real.pi, Real.sin φ ^ a =
          ∫ φ in Set.Ioo 0 (Real.pi / 2), Real.sin φ ^ a := by
      have h := (Measure.measurePreserving_sub_left volume Real.pi).setIntegral_preimage_emb
        (Homeomorph.subLeft Real.pi).measurableEmbedding
        (fun φ : ℝ ↦ Real.sin φ ^ a) (Set.Ioo 0 (Real.pi / 2))
      rw [preimage_sub_pi_Ioo_pi_div_two] at h
      simpa only [Real.sin_pi_sub] using h
    have heval : ∫ φ in Set.Ioo 0 (Real.pi / 2), Real.sin φ ^ a =
        (1 / 2) * Real.betaIntegral ((a + 1) / 2) (1 / 2) := by
      simpa [Real.rpow_zero] using integral_sin_rpow_mul_cos_rpow_Ioo_pi_div_two a 0
    rw [setIntegral_congr_set Ioo_pi_ae_eq_union,
      setIntegral_union hdisj measurableSet_Ioo hhalf
        (integrableOn_sin_rpow_Ioo_pi_div_two_pi_iff.mpr hhalf), hsymm, heval]
    ring
  · have h1 : ¬ IntegrableOn (fun φ : ℝ ↦ Real.sin φ ^ a) (Set.Ioo 0 Real.pi) := by
      rwa [integrableOn_sin_rpow_Ioo_pi_iff]
    have h2 : ¬ IntegrableOn
        (fun t : ℝ ↦ t ^ (((a + 1) / 2) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) (Set.Ioo 0 1) := by
      rw [integrableOn_rpow_mul_one_sub_rpow_Ioo_iff]
      exact fun h ↦ ha (by linarith [h.1])
    rw [betaIntegral_def, integral_undef h1, integral_undef h2]

/-- Gamma-function evaluation of `∫ φ in (0, π), sin φ ^ a` for `-1 < a`:
`∫ φ in (0, π), sin φ ^ a = √π * Γ((a + 1) / 2) / Γ(a / 2 + 1)`. -/
theorem integral_sin_rpow_Ioo_pi_eq_Gamma {a : ℝ} (ha : -1 < a) :
    ∫ φ in Set.Ioo 0 Real.pi, Real.sin φ ^ a =
      √Real.pi * Real.Gamma ((a + 1) / 2) / Real.Gamma (a / 2 + 1) := by
  rw [integral_sin_rpow_Ioo_pi, betaIntegral_eq_Gamma_mul_div (by linarith) (by norm_num),
    Real.Gamma_one_half_eq, show (a + 1) / 2 + 1 / 2 = a / 2 + 1 by ring,
    mul_comm (Real.Gamma _)]

/-- Explicit evaluation `∫ φ in (0, π), sin φ ^ (1 : ℝ) = 2`. -/
theorem integral_sin_rpow_one_Ioo_pi :
    ∫ φ in Set.Ioo 0 Real.pi, Real.sin φ ^ (1 : ℝ) = 2 := by
  rw [integral_sin_rpow_Ioo_pi_eq_Gamma (by norm_num), show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
    Real.Gamma_one, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Real.Gamma_one_half_eq, mul_one]
  have hsqrt : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

end Real

/-! ### Part 2: Cylindrical-Spherical Integration on Orthogonal Products -/

namespace MeasureTheory

section SingleSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- On a nontrivial finite-dimensional real inner product space `E`, Mathlib's unit-sphere surface
measure `Measure.toSphere volume` has total mass `ENNReal.ofReal (TauCeti.roundSphereVolume
(finrank ℝ E - 1))`. -/
theorem toSphere_volume_apply_univ_eq_roundSphereVolume :
    (volume : Measure E).toSphere Set.univ =
      ENNReal.ofReal (TauCeti.roundSphereVolume (Module.finrank ℝ E - 1)) := by
  have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
  rw [TauCeti.toSphere_volume_apply_univ, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    show ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1 = (Module.finrank ℝ E : ℝ) by
      rw [Nat.cast_sub hpos, Nat.cast_one, sub_add_cancel]]

/-- **Radial Lebesgue integral formula** on a nontrivial finite-dimensional real inner product
space `E`: for any measurable `g : ℝ → ℝ≥0∞`,
`∫⁻ x : E, g ‖x‖ = |S^{n - 1}| * ∫⁻ s in (0, ∞), s ^ (n - 1) * g s`,
where `n = Module.finrank ℝ E`. -/
theorem lintegral_fun_norm_volume {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : E, g ‖x‖ =
      ENNReal.ofReal (TauCeti.roundSphereVolume (Module.finrank ℝ E - 1)) *
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ (Module.finrank ℝ E - 1)) * g s := by
  have hmeas_snd : Measurable (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ g p.2.val) :=
    hg.comp (measurable_subtypeVal.comp measurable_snd)
  calc
    ∫⁻ x : E, g ‖x‖ = ∫⁻ x in ({(0 : E)}ᶜ : Set E), g ‖x‖ := by
      rw [restrict_compl_singleton]
    _ = ∫⁻ x : ({(0 : E)}ᶜ : Set E), g ‖x.val‖ ∂((volume : Measure E).comap Subtype.val) :=
      (lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl (fun x ↦ g ‖x‖)).symm
    _ = ∫⁻ p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ), g p.2.val
          ∂((volume : Measure E).toSphere.prod
            (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
      simpa [Function.comp_def] using
        ((volume : Measure E).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
          (Homeomorph.measurableEmbedding _) (fun p ↦ g p.2.val))
    _ = ∫⁻ _ : Metric.sphere (0 : E) 1,
          (∫⁻ s : Set.Ioi (0 : ℝ), g s.val ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1))
          ∂(volume : Measure E).toSphere :=
      lintegral_prod _ hmeas_snd.aemeasurable
    _ = (volume : Measure E).toSphere Set.univ *
          ∫⁻ s : Set.Ioi (0 : ℝ), g s.val ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1) := by
      rw [lintegral_const, mul_comm]
    _ = ENNReal.ofReal (TauCeti.roundSphereVolume (Module.finrank ℝ E - 1)) *
          ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ (Module.finrank ℝ E - 1)) * g s := by
      rw [toSphere_volume_apply_univ_eq_roundSphereVolume, Measure.volumeIoiPow]
      congr 1
      have hwd := lintegral_withDensity_eq_lintegral_mul
        ((volume : Measure ℝ).comap Subtype.val)
        (f := fun r : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.val ^ (Module.finrank ℝ E - 1)))
        ((measurable_subtypeVal.pow_const _).ennreal_ofReal)
        (g := fun s : Set.Ioi (0 : ℝ) ↦ g s.val) (hg.comp measurable_subtypeVal)
      rw [hwd]
      exact lintegral_subtype_comap measurableSet_Ioi
        (fun s : ℝ ↦ ENNReal.ofReal (s ^ (Module.finrank ℝ E - 1)) * g s)

end SingleSpace

/-! #### 2D first-quadrant polar coordinates and `lintegral`-to-Bochner helpers -/

private lemma polarCoord_symm_mem_firstQuadrant_iff {q : ℝ × ℝ}
    (hq : q ∈ polarCoord.target) :
    polarCoord.symm q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ↔
      q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
  rcases q with ⟨r, θ⟩
  simp only [polarCoord_target, polarCoord_symm_apply, Set.mem_prod, Set.mem_Ioi,
    Set.mem_Ioo] at hq ⊢
  rcases hq with ⟨hr, hθ_lo, hθ_hi⟩
  constructor
  · rintro ⟨hrcos, hrsin⟩
    have hcos : 0 < Real.cos θ := pos_of_mul_pos_right hrcos hr.le
    have hsin : 0 < Real.sin θ := pos_of_mul_pos_right hrsin hr.le
    refine ⟨hr, ?_, ?_⟩
    · by_contra hle; push Not at hle
      linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hθ_lo.le]
    · by_contra hge; push Not at hge
      linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos, hθ_hi])]
  · rintro ⟨hr, hθ0, hθ2⟩
    exact ⟨mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ2⟩),
      mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos]))⟩

private lemma lintegral_firstQuadrant_polar {h : ℝ → ℝ → ℝ≥0∞}
    (hh : Measurable (Function.uncurry h)) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), h s t =
      ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ φ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal r * h (r * Real.sin φ) (r * Real.cos φ) := by
  have hQ : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    measurableSet_Ioi.prod measurableSet_Ioi
  have hP : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2)) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  have hsub : Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2) ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact Set.prod_mono Subset.rfl (Set.Ioo_subset_Ioo (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]))
  have hstep1 :
      ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), h s t =
        ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal q.1 * h (q.1 * Real.cos q.2) (q.1 * Real.sin q.2) := by
    calc
      ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), h s t
        = ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), Function.uncurry h p := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hh.aemeasurable]
          rfl
      _ = ∫⁻ p : ℝ × ℝ, (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)).indicator (Function.uncurry h) p :=
          (lintegral_indicator hQ _).symm
      _ = ∫⁻ q in polarCoord.target, ENNReal.ofReal q.1 *
            (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)).indicator
              (Function.uncurry h) (polarCoord.symm q) := by
          simpa [smul_eq_mul] using (lintegral_comp_polarCoord_symm
            ((Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)).indicator (Function.uncurry h))).symm
      _ = ∫⁻ q in polarCoord.target,
            (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2)).indicator
              (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1 * h (q.1 * Real.cos q.2) (q.1 * Real.sin q.2))
              q := by
          refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun q hq ↦ ?_
          by_cases hmem : q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2)
          · have hmem' := (polarCoord_symm_mem_firstQuadrant_iff hq).mpr hmem
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
            rfl
          · have hmem' : polarCoord.symm q ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
              fun h' ↦ hmem ((polarCoord_symm_mem_firstQuadrant_iff hq).mp h')
            rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem', mul_zero]
      _ = ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2),
            ENNReal.ofReal q.1 * h (q.1 * Real.cos q.2) (q.1 * Real.sin q.2) := by
          rw [lintegral_indicator hP, Measure.restrict_restrict hP, Set.inter_eq_left.mpr hsub]
  have hmeas_pol : Measurable (fun q : ℝ × ℝ ↦
      ENNReal.ofReal q.1 * h (q.1 * Real.cos q.2) (q.1 * Real.sin q.2)) :=
    (measurable_fst.ennreal_ofReal).mul
      (hh.comp ((measurable_fst.mul (Real.continuous_cos.measurable.comp measurable_snd)).prodMk
        (measurable_fst.mul (Real.continuous_sin.measurable.comp measurable_snd))))
  rw [hstep1, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ hmeas_pol.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  have hpre : (fun φ : ℝ ↦ Real.pi / 2 - φ) ⁻¹' Set.Ioo 0 (Real.pi / 2) =
      Set.Ioo 0 (Real.pi / 2) := by
    ext φ; simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmp := Measure.measurePreserving_sub_left volume (Real.pi / 2)
  have href := hmp.setLIntegral_comp_preimage_emb
    (Homeomorph.subLeft (Real.pi / 2)).measurableEmbedding
    (fun θ : ℝ ↦ ENNReal.ofReal r * h (r * Real.cos θ) (r * Real.sin θ))
    (Set.Ioo 0 (Real.pi / 2))
  rw [hpre] at href
  simpa only [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] using href.symm

private lemma integrable_iff_of_lintegral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {C : ℝ} (hC : 0 < C) {J : ℝ × ℝ → ℝ} (hJ_meas : Measurable J)
    (hJ_nonneg : ∀ q ∈ S, 0 ≤ J q)
    {Φ : α → ℝ × ℝ} (hΦ : Measurable Φ) {Ψ : ℝ × ℝ → ℝ × ℝ} (hΨ : Measurable Ψ)
    (hlin : ∀ g : ℝ × ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ x : α, g (Φ x) ∂μ = ENNReal.ofReal C * ∫⁻ q in S, ENNReal.ofReal (J q) * g (Ψ q))
    {F : ℝ × ℝ → ℝ} (hF : Measurable F) :
    Integrable (fun x ↦ F (Φ x)) μ ↔ IntegrableOn (fun q ↦ J q * F (Ψ q)) S := by
  have hC0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  have hEq := hlin (fun y ↦ ‖F y‖ₑ) hF.eNorm
  have hRHS : ∫⁻ q in S, ENNReal.ofReal (J q) * ‖F (Ψ q)‖ₑ =
      ∫⁻ q in S, ‖J q * F (Ψ q)‖ₑ :=
    setLIntegral_congr_fun hS fun q hq ↦ by rw [eNorm_mul, Real.eNorm_eq_ofReal (hJ_nonneg q hq)]
  rw [hRHS] at hEq
  have h1 : AEStronglyMeasurable (fun x ↦ F (Φ x)) μ := (hF.comp hΦ).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun q ↦ J q * F (Ψ q)) (volume.restrict S) :=
    (hJ_meas.mul (hF.comp hΨ)).aestronglyMeasurable
  rw [Integrable, IntegrableOn, Integrable, HasFiniteIntegral, HasFiniteIntegral, hEq]
  simp only [h1, h2, true_and]
  constructor
  · intro hlt; by_contra hge
    rw [top_unique (le_of_not_gt hge), ENNReal.mul_top hC0] at hlt
    exact lt_irrefl _ hlt
  · intro hlt; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt

private lemma integral_eq_of_lintegral_eq_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {C : ℝ} (hC : 0 < C) {J : ℝ × ℝ → ℝ} (hJ_meas : Measurable J)
    (hJ_nonneg : ∀ q ∈ S, 0 ≤ J q)
    {Φ : α → ℝ × ℝ} (hΦ : Measurable Φ) {Ψ : ℝ × ℝ → ℝ × ℝ} (hΨ : Measurable Ψ)
    (hlin : ∀ g : ℝ × ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ x : α, g (Φ x) ∂μ = ENNReal.ofReal C * ∫⁻ q in S, ENNReal.ofReal (J q) * g (Ψ q))
    {F : ℝ × ℝ → ℝ} (hF : Measurable F) (hF_nn : ∀ y, 0 ≤ F y) :
    ∫ x : α, F (Φ x) ∂μ = C * ∫ q in S, J q * F (Ψ q) := by
  have h1_nn : 0 ≤ᵐ[μ] fun x ↦ F (Φ x) := Eventually.of_forall fun x ↦ hF_nn (Φ x)
  have h2_nn : 0 ≤ᵐ[volume.restrict S] fun q ↦ J q * F (Ψ q) :=
    ae_restrict_of_forall_mem hS fun q hq ↦ mul_nonneg (hJ_nonneg q hq) (hF_nn (Ψ q))
  rw [integral_eq_lintegral_of_nonneg_ae h1_nn (hF.comp hΦ).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae h2_nn (hJ_meas.mul (hF.comp hΨ)).aestronglyMeasurable,
    hlin (fun y ↦ ENNReal.ofReal (F y)) hF.ennreal_ofReal, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC.le]
  congr 2
  exact setLIntegral_congr_fun hS fun q hq ↦ (ENNReal.ofReal_mul (hJ_nonneg q hq)).symm

private lemma integral_eq_of_lintegral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {C : ℝ} (hC : 0 < C) {J : ℝ × ℝ → ℝ} (hJ_meas : Measurable J)
    (hJ_nonneg : ∀ q ∈ S, 0 ≤ J q)
    {Φ : α → ℝ × ℝ} (hΦ : Measurable Φ) {Ψ : ℝ × ℝ → ℝ × ℝ} (hΨ : Measurable Ψ)
    (hlin : ∀ g : ℝ × ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ x : α, g (Φ x) ∂μ = ENNReal.ofReal C * ∫⁻ q in S, ENNReal.ofReal (J q) * g (Ψ q))
    {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (hF_int : IntegrableOn (fun q ↦ J q * F (Ψ q)) S) :
    ∫ x : α, F (Φ x) ∂μ = C * ∫ q in S, J q * F (Ψ q) := by
  let Fp : ℝ × ℝ → ℝ := fun y ↦ max (F y) 0
  let Fm : ℝ × ℝ → ℝ := fun y ↦ max (-F y) 0
  have hFp_m : Measurable Fp := hF.max measurable_const
  have hFm_m : Measurable Fm := hF.neg.max measurable_const
  have hdom : ∀ (G : ℝ × ℝ → ℝ), Measurable G → (∀ y, |G y| ≤ |F y|) →
      IntegrableOn (fun q ↦ J q * G (Ψ q)) S := fun G hG hle ↦
    Integrable.mono hF_int (hJ_meas.mul (hG.comp hΨ)).aestronglyMeasurable <|
      ae_restrict_of_forall_mem hS fun q hq ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ_nonneg q hq)]
        exact mul_le_mul_of_nonneg_left (hle (Ψ q)) (hJ_nonneg q hq)
  have hFp_S := hdom Fp hFp_m fun y ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _)
  have hFm_S := hdom Fm hFm_m fun y ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (neg_le_abs _) (abs_nonneg _)
  have hFp_int :=
    (integrable_iff_of_lintegral_eq hS hC hJ_meas hJ_nonneg hΦ hΨ hlin hFp_m).mpr hFp_S
  have hFm_int :=
    (integrable_iff_of_lintegral_eq hS hC hJ_meas hJ_nonneg hΦ hΨ hlin hFm_m).mpr hFm_S
  have hsplit : ∀ y, F y = Fp y - Fm y := fun y ↦ by
    dsimp only [Fp, Fm]; rcases le_total 0 (F y) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  rw [show (fun x ↦ F (Φ x)) = fun x ↦ Fp (Φ x) - Fm (Φ x) from funext fun x ↦ hsplit (Φ x),
    show (fun q ↦ J q * F (Ψ q)) = fun q ↦ J q * Fp (Ψ q) - J q * Fm (Ψ q) from
      funext fun q ↦ by rw [hsplit (Ψ q), mul_sub],
    integral_sub hFp_int hFm_int, integral_sub hFp_S hFm_S, mul_sub,
    integral_eq_of_lintegral_eq_nonneg hS hC hJ_meas hJ_nonneg hΦ hΨ hlin hFp_m
      (fun _ ↦ le_max_right _ _),
    integral_eq_of_lintegral_eq_nonneg hS hC hJ_meas hJ_nonneg hΦ hΨ hlin hFm_m
      (fun _ ↦ le_max_right _ _)]

private lemma measurable_uncurry_indicator_snd {α : Type*} [MeasurableSpace α] [Zero α]
    {S : Set ℝ} (hS : MeasurableSet S) {f : ℝ → ℝ → α} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry fun s r : ℝ ↦ S.indicator (fun r' ↦ f s r') r) := by
  have heq : (Function.uncurry fun s r : ℝ ↦ S.indicator (fun r' ↦ f s r') r) =
      (Set.univ ×ˢ S).indicator (Function.uncurry f) := by
    ext ⟨s, r⟩; by_cases hr : r ∈ S <;> simp [hr]
  rw [heq]
  exact hf.indicator (MeasurableSet.univ.prod hS)

private lemma integrableOn_Ioi_inter_prod_iff {S T : Set ℝ} (hS : MeasurableSet S)
    (F : ℝ × ℝ → ℝ) :
    IntegrableOn F ((Set.Ioi (0 : ℝ) ∩ S) ×ˢ T) ↔
      IntegrableOn ((S ×ˢ (Set.univ : Set ℝ)).indicator F) (Set.Ioi (0 : ℝ) ×ˢ T) := by
  have hprod : (Set.Ioi (0 : ℝ) ∩ S) ×ˢ T = (S ×ˢ (Set.univ : Set ℝ)) ∩ (Set.Ioi (0 : ℝ) ×ˢ T) := by
    ext ⟨r, φ⟩; simp only [Set.mem_prod, Set.mem_inter_iff, Set.mem_univ, and_true]; tauto
  rw [hprod, IntegrableOn, ← Measure.restrict_restrict (hS.prod MeasurableSet.univ),
    ← IntegrableOn, ← integrable_indicator_iff (hS.prod MeasurableSet.univ)]
  rfl

private lemma sqrt_mul_sin_cos_sq {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    Real.sqrt ((r * Real.sin φ) ^ 2 + (r * Real.cos φ) ^ 2) = r := by
  have hsq : (r * Real.sin φ) ^ 2 + (r * Real.cos φ) ^ 2 = r ^ 2 := by
    calc (r * Real.sin φ) ^ 2 + (r * Real.cos φ) ^ 2
        = r ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [hsq, Real.sqrt_sq hr.le]

private lemma jacobian_prod_nonneg (k m : ℕ) {q : ℝ × ℝ}
    (hq : q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    0 ≤ q.1 ^ (k + m - 1) * Real.sin q.2 ^ (k - 1) * Real.cos q.2 ^ (m - 1) := by
  have hr : 0 ≤ q.1 := hq.1.out.le
  have hsin : 0 ≤ Real.sin q.2 :=
    Real.sin_nonneg_of_nonneg_of_le_pi hq.2.1.le (by linarith [Real.pi_pos, hq.2.2])
  have hcos : 0 ≤ Real.cos q.2 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hq.2.1], hq.2.2⟩).le
  positivity

private lemma jacobian_real_nonneg (k : ℕ) {q : ℝ × ℝ}
    (hq : q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi) :
    0 ≤ q.1 ^ k * Real.sin q.2 ^ (k - 1) := by
  have hr : 0 ≤ q.1 := hq.1.out.le
  have hsin : 0 ≤ Real.sin q.2 := Real.sin_nonneg_of_nonneg_of_le_pi hq.2.1.le hq.2.2.le
  positivity

/-! #### Cylindrical and cylindrical-spherical integration on `E₁ × E₂` -/

section ProductSpace

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [Nontrivial E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [Nontrivial E₂] [MeasurableSpace E₂] [BorelSpace E₂]

/-- **Cylindrical Lebesgue integral formula** on an orthogonal product `E₁ × E₂` of nontrivial
finite-dimensional real inner product spaces: for any measurable `g : ℝ → ℝ → ℝ≥0∞`,
integrating `g ‖p.1‖ ‖p.2‖` reduces to radial integration in `(s, t) ∈ (0, ∞) × (0, ∞)` with
weight `|S^{k-1}| * |S^{m-1}| * s ^ (k - 1) * t ^ (m - 1)`. -/
theorem lintegral_prod_norm_cylindrical {g : ℝ → ℝ → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    ∫⁻ p : E₁ × E₂, g ‖p.1‖ ‖p.2‖ =
      ENNReal.ofReal (TauCeti.roundSphereVolume (Module.finrank ℝ E₁ - 1) *
        TauCeti.roundSphereVolume (Module.finrank ℝ E₂ - 1)) *
      ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (s ^ (Module.finrank ℝ E₁ - 1) *
          t ^ (Module.finrank ℝ E₂ - 1)) * g s t := by
  have hmeas_p : Measurable (fun p : E₁ × E₂ ↦ g ‖p.1‖ ‖p.2‖) :=
    hg.comp ((continuous_norm.measurable.comp measurable_fst).prodMk
      (continuous_norm.measurable.comp measurable_snd))
  have hmeas_inner : Measurable (fun s : ℝ ↦
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (Module.finrank ℝ E₂ - 1)) * g s t) :=
    (((measurable_snd.pow_const _).ennreal_ofReal).mul hg).lintegral_prod_right'
  rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_p.aemeasurable]
  have hstep : ∀ x : E₁, ∫⁻ y : E₂, g ‖x‖ ‖y‖ =
      ENNReal.ofReal (TauCeti.roundSphereVolume (Module.finrank ℝ E₂ - 1)) *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (Module.finrank ℝ E₂ - 1)) * g ‖x‖ t :=
    fun x ↦ lintegral_fun_norm_volume (E := E₂) (hg.comp (measurable_const.prodMk measurable_id))
  simp_rw [hstep]
  have hpull : Measurable (fun x : E₁ ↦
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (Module.finrank ℝ E₂ - 1)) * g ‖x‖ t) :=
    hmeas_inner.comp continuous_norm.measurable
  rw [lintegral_const_mul _ hpull, lintegral_fun_norm_volume (E := E₁) hmeas_inner, ← mul_assoc,
    mul_comm (ENNReal.ofReal (TauCeti.roundSphereVolume (Module.finrank ℝ E₂ - 1))),
    ← ENNReal.ofReal_mul (TauCeti.roundSphereVolume_pos _).le]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hm_t : Measurable (fun t : ℝ ↦
      ENNReal.ofReal (t ^ (Module.finrank ℝ E₂ - 1)) * g s t) :=
    ((measurable_id.pow_const _).ennreal_ofReal).mul
      (hg.comp (measurable_const.prodMk measurable_id))
  rw [← lintegral_const_mul _ hm_t]
  exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hs.out.le _)]

/-- **Cylindrical-spherical Lebesgue integral formula** on `E₁ × E₂`: writing `‖p.1‖ = r sin φ`
and `‖p.2‖ = r cos φ` for `(r, φ) ∈ (0, ∞) × (0, π / 2)` (so `√(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) = r`),
the Lebesgue integral of `g ‖p.1‖ (√(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))` equals
`|S^{k-1}| * |S^{m-1}| * ∫⁻ r in (0, ∞), ∫⁻ φ in (0, π / 2),
  r ^ (k + m - 1) * sin φ ^ (k - 1) * cos φ ^ (m - 1) * g (r * sin φ) r`. -/
theorem lintegral_prod_norm_spherical {g : ℝ → ℝ → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    ∫⁻ p : E₁ × E₂, g ‖p.1‖ (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) =
      ENNReal.ofReal (TauCeti.roundSphereVolume (Module.finrank ℝ E₁ - 1) *
        TauCeti.roundSphereVolume (Module.finrank ℝ E₂ - 1)) *
      ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ φ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal (r ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) *
          Real.sin φ ^ (Module.finrank ℝ E₁ - 1) *
          Real.cos φ ^ (Module.finrank ℝ E₂ - 1)) *
        g (r * Real.sin φ) r := by
  have hk : 1 ≤ Module.finrank ℝ E₁ := Module.finrank_pos
  have hm : 1 ≤ Module.finrank ℝ E₂ := Module.finrank_pos
  have hcomp : Measurable (Function.uncurry fun s t : ℝ ↦ g s (Real.sqrt (s ^ 2 + t ^ 2))) :=
    hg.comp (measurable_fst.prodMk (Real.continuous_sqrt.measurable.comp
      ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))))
  rw [lintegral_prod_norm_cylindrical (E₁ := E₁) (E₂ := E₂) hcomp]
  congr 1
  have hh : Measurable (Function.uncurry fun s t : ℝ ↦
      ENNReal.ofReal (s ^ (Module.finrank ℝ E₁ - 1) * t ^ (Module.finrank ℝ E₂ - 1)) *
        g s (Real.sqrt (s ^ 2 + t ^ 2))) :=
    (((measurable_fst.pow_const _).mul (measurable_snd.pow_const _)).ennreal_ofReal).mul hcomp
  rw [lintegral_firstQuadrant_polar hh]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦
    setLIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ ?_
  have hexp : 1 + (Module.finrank ℝ E₁ - 1) + (Module.finrank ℝ E₂ - 1) =
      Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1 := by omega
  rw [sqrt_mul_sin_cos_sq hr φ, ← mul_assoc, ← ENNReal.ofReal_mul hr.out.le]
  congr 2
  rw [mul_pow, mul_pow, ← hexp, pow_add, pow_add, pow_one]
  ring

/-- **Radial-shell cylindrical-spherical Lebesgue integral formula** on `E₁ × E₂`: for any
measurable set `S ⊆ ℝ` and measurable `g : ℝ → ℝ → ℝ≥0∞`, restricting the integral to the radial
shell `{p : E₁ × E₂ | √(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∈ S}` restricts the radial variable to
`(0, ∞) ∩ S`. -/
theorem setLIntegral_prod_norm_spherical {S : Set ℝ} (hS : MeasurableSet S)
    {g : ℝ → ℝ → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ p in {p : E₁ × E₂ | Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∈ S},
        g ‖p.1‖ (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) =
      ENNReal.ofReal (TauCeti.roundSphereVolume (Module.finrank ℝ E₁ - 1) *
        TauCeti.roundSphereVolume (Module.finrank ℝ E₂ - 1)) *
      ∫⁻ r in Set.Ioi (0 : ℝ) ∩ S, ∫⁻ φ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal (r ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) *
          Real.sin φ ^ (Module.finrank ℝ E₁ - 1) *
          Real.cos φ ^ (Module.finrank ℝ E₂ - 1)) *
        g (r * Real.sin φ) r := by
  have hshell : MeasurableSet {p : E₁ × E₂ | Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∈ S} :=
    hS.preimage (by fun_prop)
  rw [← lintegral_indicator hshell]
  have hLHS :
      (fun p : E₁ × E₂ ↦ ({p : E₁ × E₂ | Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∈ S}).indicator
        (fun p ↦ g ‖p.1‖ (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))) p) =
      fun p : E₁ × E₂ ↦ S.indicator (fun r' ↦ g ‖p.1‖ r')
        (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := by
    ext p; by_cases hp : Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∈ S <;> simp [hp]
  rw [hLHS, lintegral_prod_norm_spherical (E₁ := E₁) (E₂ := E₂)
    (measurable_uncurry_indicator_snd hS hg)]
  congr 1
  simp_rw [fun r : ℝ ↦ show
    ∫⁻ φ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal (r ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) *
          Real.sin φ ^ (Module.finrank ℝ E₁ - 1) *
          Real.cos φ ^ (Module.finrank ℝ E₂ - 1)) *
        S.indicator (fun r' ↦ g (r * Real.sin φ) r') r =
      S.indicator (fun r ↦ ∫⁻ φ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal (r ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) *
          Real.sin φ ^ (Module.finrank ℝ E₁ - 1) *
          Real.cos φ ^ (Module.finrank ℝ E₂ - 1)) *
        g (r * Real.sin φ) r) r by by_cases hr : r ∈ S <;> simp [hr]]
  rw [lintegral_indicator hS, Measure.restrict_restrict hS, Set.inter_comm]

private lemma lintegral_prod_norm_spherical_pair {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p : E₁ × E₂, g (‖p.1‖, Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) =
      ENNReal.ofReal (TauCeti.roundSphereVolume (Module.finrank ℝ E₁ - 1) *
        TauCeti.roundSphereVolume (Module.finrank ℝ E₂ - 1)) *
      ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal (q.1 ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) *
          Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1) *
          Real.cos q.2 ^ (Module.finrank ℝ E₂ - 1)) *
        g (q.1 * Real.sin q.2, q.1) := by
  rw [lintegral_prod_norm_spherical (E₁ := E₁) (E₂ := E₂) (g := fun s r ↦ g (s, r)) hg]
  congr 1
  have hmeas_q : Measurable (fun q : ℝ × ℝ ↦
      ENNReal.ofReal (q.1 ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) *
        Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1) *
        Real.cos q.2 ^ (Module.finrank ℝ E₂ - 1)) *
      g (q.1 * Real.sin q.2, q.1)) :=
    (by fun_prop : Measurable fun q : ℝ × ℝ ↦
      ENNReal.ofReal (q.1 ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) *
        Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1) *
        Real.cos q.2 ^ (Module.finrank ℝ E₂ - 1))).mul (hg.comp (by fun_prop))
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmeas_q.aemeasurable]

/-- **Cylindrical-spherical integrability characterization** on `E₁ × E₂`: a measurable function
`f ‖p.1‖ (√(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))` is integrable on `E₁ × E₂` if and only if
`r ^ (k + m - 1) * sin φ ^ (k - 1) * cos φ ^ (m - 1) * f (r * sin φ) r` is integrable on
`(0, ∞) × (0, π / 2)`. -/
theorem integrable_prod_norm_spherical_iff {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Integrable (fun p : E₁ × E₂ ↦ f ‖p.1‖ (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))) ↔
      IntegrableOn (fun q : ℝ × ℝ ↦
        q.1 ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) *
          Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1) *
          Real.cos q.2 ^ (Module.finrank ℝ E₂ - 1) *
          f (q.1 * Real.sin q.2) q.1)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2)) :=
  integrable_iff_of_lintegral_eq (measurableSet_Ioi.prod measurableSet_Ioo)
    (mul_pos (TauCeti.roundSphereVolume_pos _) (TauCeti.roundSphereVolume_pos _))
    (J := fun q : ℝ × ℝ ↦ q.1 ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) *
      Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1) * Real.cos q.2 ^ (Module.finrank ℝ E₂ - 1))
    (by fun_prop) (fun _ hq ↦ jacobian_prod_nonneg (Module.finrank ℝ E₁) (Module.finrank ℝ E₂) hq)
    (Φ := fun p : E₁ × E₂ ↦ (‖p.1‖, Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))) (by fun_prop)
    (Ψ := fun q : ℝ × ℝ ↦ (q.1 * Real.sin q.2, q.1)) (by fun_prop)
    (fun _ hg ↦ lintegral_prod_norm_spherical_pair (E₁ := E₁) (E₂ := E₂) hg) hf

/-- **Radial-shell cylindrical-spherical integrability characterization** on `E₁ × E₂`: for any
measurable set `S ⊆ ℝ` and measurable `f : ℝ → ℝ → ℝ`, integrability of
`f ‖p.1‖ (√(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))` on `{p | √(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∈ S}` is equivalent to
integrability of the cylindrical-spherical integrand on `((0, ∞) ∩ S) × (0, π / 2)`. -/
theorem integrableOn_prod_norm_spherical_iff {S : Set ℝ} (hS : MeasurableSet S)
    {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    IntegrableOn (fun p : E₁ × E₂ ↦ f ‖p.1‖ (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))
        {p : E₁ × E₂ | Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∈ S} ↔
      IntegrableOn (fun q : ℝ × ℝ ↦
        q.1 ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) *
          Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1) *
          Real.cos q.2 ^ (Module.finrank ℝ E₂ - 1) *
          f (q.1 * Real.sin q.2) q.1)
        ((Set.Ioi (0 : ℝ) ∩ S) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
  have hshell : MeasurableSet {p : E₁ × E₂ | Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∈ S} :=
    hS.preimage (by fun_prop)
  rw [← integrable_indicator_iff hshell]
  have hLHS :
      ({p : E₁ × E₂ | Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∈ S}).indicator
        (fun p ↦ f ‖p.1‖ (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))) =
      fun p : E₁ × E₂ ↦ S.indicator (fun r' ↦ f ‖p.1‖ r')
        (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := by
    ext p; by_cases hp : Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∈ S <;> simp [hp]
  rw [hLHS, integrable_prod_norm_spherical_iff (E₁ := E₁) (E₂ := E₂)
    (measurable_uncurry_indicator_snd hS hf), integrableOn_Ioi_inter_prod_iff hS]
  refine integrable_congr (Eventually.of_forall fun q ↦ ?_)
  by_cases hr : q.1 ∈ S <;> simp [hr]

/-- **Cylindrical-spherical Bochner integral formula** on `E₁ × E₂`: for a measurable function
`f : ℝ → ℝ → ℝ` whose cylindrical-spherical weighted integrand is integrable on
`(0, ∞) × (0, π / 2)`,
`∫ p : E₁ × E₂, f ‖p.1‖ (√(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))` equals `|S^{k-1}| * |S^{m-1}|` times the
iterated integral over `(0, ∞)` and `(0, π / 2)`. -/
theorem integral_prod_norm_spherical {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f))
    (hf_int : IntegrableOn (fun q : ℝ × ℝ ↦
        q.1 ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) *
          Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1) *
          Real.cos q.2 ^ (Module.finrank ℝ E₂ - 1) *
          f (q.1 * Real.sin q.2) q.1)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2))) :
    ∫ p : E₁ × E₂, f ‖p.1‖ (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) =
      TauCeti.roundSphereVolume (Module.finrank ℝ E₁ - 1) *
        TauCeti.roundSphereVolume (Module.finrank ℝ E₂ - 1) *
      ∫ r in Set.Ioi (0 : ℝ), ∫ φ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        r ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) *
          Real.sin φ ^ (Module.finrank ℝ E₁ - 1) *
          Real.cos φ ^ (Module.finrank ℝ E₂ - 1) *
          f (r * Real.sin φ) r := by
  have hprod := integral_eq_of_lintegral_eq (measurableSet_Ioi.prod measurableSet_Ioo)
    (mul_pos (TauCeti.roundSphereVolume_pos _) (TauCeti.roundSphereVolume_pos _))
    (J := fun q : ℝ × ℝ ↦ q.1 ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) *
      Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1) * Real.cos q.2 ^ (Module.finrank ℝ E₂ - 1))
    (by fun_prop) (fun _ hq ↦ jacobian_prod_nonneg (Module.finrank ℝ E₁) (Module.finrank ℝ E₂) hq)
    (Φ := fun p : E₁ × E₂ ↦ (‖p.1‖, Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))) (by fun_prop)
    (Ψ := fun q : ℝ × ℝ ↦ (q.1 * Real.sin q.2, q.1)) (by fun_prop)
    (fun _ hg ↦ lintegral_prod_norm_spherical_pair (E₁ := E₁) (E₂ := E₂) hg) hf hf_int
  dsimp only [Function.uncurry] at hprod
  rw [hprod]
  congr 1
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf_int
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integral_prod _ hf_int

/-- **Radial-shell cylindrical-spherical Bochner integral formula** on `E₁ × E₂`: for any
measurable set `S ⊆ ℝ` and measurable `f : ℝ → ℝ → ℝ` integrable on `((0, ∞) ∩ S) × (0, π / 2)`
against the cylindrical-spherical Jacobian, the set integral over
`{p : E₁ × E₂ | √(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∈ S}` equals `|S^{k-1}| * |S^{m-1}|` times the iterated
integral over `(0, ∞) ∩ S` and `(0, π / 2)`. -/
theorem setIntegral_prod_norm_spherical {S : Set ℝ} (hS : MeasurableSet S)
    {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    (hf_int : IntegrableOn (fun q : ℝ × ℝ ↦
        q.1 ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) *
          Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1) *
          Real.cos q.2 ^ (Module.finrank ℝ E₂ - 1) *
          f (q.1 * Real.sin q.2) q.1)
        ((Set.Ioi (0 : ℝ) ∩ S) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2))) :
    ∫ p in {p : E₁ × E₂ | Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∈ S},
        f ‖p.1‖ (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) =
      TauCeti.roundSphereVolume (Module.finrank ℝ E₁ - 1) *
        TauCeti.roundSphereVolume (Module.finrank ℝ E₂ - 1) *
      ∫ r in Set.Ioi (0 : ℝ) ∩ S, ∫ φ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        r ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) *
          Real.sin φ ^ (Module.finrank ℝ E₁ - 1) *
          Real.cos φ ^ (Module.finrank ℝ E₂ - 1) *
          f (r * Real.sin φ) r := by
  have hshell : MeasurableSet {p : E₁ × E₂ | Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∈ S} :=
    hS.preimage (by fun_prop)
  have hfS_int : IntegrableOn (fun q : ℝ × ℝ ↦
      q.1 ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) *
        Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1) *
        Real.cos q.2 ^ (Module.finrank ℝ E₂ - 1) *
        S.indicator (fun r' ↦ f (q.1 * Real.sin q.2) r') q.1)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    rw [integrableOn_Ioi_inter_prod_iff hS] at hf_int
    exact hf_int.congr (Eventually.of_forall fun q ↦ by by_cases hr : q.1 ∈ S <;> simp [hr])
  rw [← integral_indicator hshell]
  have hLHS :
      (fun p : E₁ × E₂ ↦ ({p : E₁ × E₂ | Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∈ S}).indicator
        (fun p ↦ f ‖p.1‖ (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))) p) =
      fun p : E₁ × E₂ ↦ S.indicator (fun r' ↦ f ‖p.1‖ r')
        (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := by
    ext p; by_cases hp : Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∈ S <;> simp [hp]
  rw [hLHS, integral_prod_norm_spherical (E₁ := E₁) (E₂ := E₂)
    (measurable_uncurry_indicator_snd hS hf) hfS_int]
  congr 1
  simp_rw [fun r : ℝ ↦ show
    ∫ φ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        r ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) *
          Real.sin φ ^ (Module.finrank ℝ E₁ - 1) *
          Real.cos φ ^ (Module.finrank ℝ E₂ - 1) *
          S.indicator (fun r' ↦ f (r * Real.sin φ) r') r =
      S.indicator (fun r ↦ ∫ φ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        r ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) *
          Real.sin φ ^ (Module.finrank ℝ E₁ - 1) *
          Real.cos φ ^ (Module.finrank ℝ E₂ - 1) *
          f (r * Real.sin φ) r) r by by_cases hr : r ∈ S <;> simp [hr]]
  rw [integral_indicator hS, Measure.restrict_restrict hS, Set.inter_comm]

/-- **Separable cylindrical-spherical Bochner integral formula** on `E₁ × E₂`: for measurable
`f₁, f₂ : ℝ → ℝ` whose angular and radial weighted factors are integrable on `(0, π / 2)` and
`(0, ∞)` respectively, the integral of `f₁ (‖p.1‖ / r) * f₂ r` (where
`r = √(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)`) factors as the product of the angular and radial integrals times
`|S^{k-1}| * |S^{m-1}|`. -/
theorem integral_prod_norm_spherical_mul {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_int : IntegrableOn
      (fun φ : ℝ ↦ Real.sin φ ^ (Module.finrank ℝ E₁ - 1) *
        Real.cos φ ^ (Module.finrank ℝ E₂ - 1) * f₁ (Real.sin φ))
      (Set.Ioo 0 (Real.pi / 2)))
    (hf₂_int : IntegrableOn
      (fun r : ℝ ↦ r ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) * f₂ r)
      (Set.Ioi 0)) :
    ∫ p : E₁ × E₂, f₁ (‖p.1‖ / Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) *
        f₂ (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) =
      TauCeti.roundSphereVolume (Module.finrank ℝ E₁ - 1) *
        TauCeti.roundSphereVolume (Module.finrank ℝ E₂ - 1) *
        (∫ φ in Set.Ioo (0 : ℝ) (Real.pi / 2),
          Real.sin φ ^ (Module.finrank ℝ E₁ - 1) *
            Real.cos φ ^ (Module.finrank ℝ E₂ - 1) * f₁ (Real.sin φ)) *
        (∫ r in Set.Ioi (0 : ℝ),
          r ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) * f₂ r) := by
  have hf : Measurable (Function.uncurry fun s r : ℝ ↦ f₁ (s / r) * f₂ r) :=
    (hf₁.comp (measurable_fst.div measurable_snd)).mul (hf₂.comp measurable_snd)
  have hmul_int : IntegrableOn
      (fun q : ℝ × ℝ ↦
        (q.1 ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) * f₂ q.1) *
          (Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1) *
            Real.cos q.2 ^ (Module.finrank ℝ E₂ - 1) * f₁ (Real.sin q.2)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hf₂_int.mul_prod hf₁_int
  have hf_int : IntegrableOn (fun q : ℝ × ℝ ↦
      q.1 ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) *
        Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1) *
        Real.cos q.2 ^ (Module.finrank ℝ E₂ - 1) *
        (f₁ (q.1 * Real.sin q.2 / q.1) * f₂ q.1))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2)) :=
    hmul_int.congr_fun (fun q hq ↦ by rw [mul_div_cancel_left₀ _ hq.1.out.ne']; ring)
      (measurableSet_Ioi.prod measurableSet_Ioo)
  rw [integral_prod_norm_spherical (E₁ := E₁) (E₂ := E₂) hf hf_int]
  have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
      ∫ φ in Set.Ioo (0 : ℝ) (Real.pi / 2),
          r ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) *
            Real.sin φ ^ (Module.finrank ℝ E₁ - 1) *
            Real.cos φ ^ (Module.finrank ℝ E₂ - 1) *
            (f₁ (r * Real.sin φ / r) * f₂ r) =
        (r ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) * f₂ r) *
          ∫ φ in Set.Ioo (0 : ℝ) (Real.pi / 2),
            Real.sin φ ^ (Module.finrank ℝ E₁ - 1) *
              Real.cos φ ^ (Module.finrank ℝ E₂ - 1) * f₁ (Real.sin φ) := fun r hr ↦ by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ by
      rw [mul_div_cancel_left₀ _ hr.out.ne']; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const]
  ring

/-! #### Codimension-1 specialization on `E₁ × ℝ` over `(0, ∞) × (0, π)` -/

private lemma lintegral_Ioi_pow_mul_Ioi_polar {k : ℕ} (hk : 1 ≤ k) {h : ℝ → ℝ → ℝ≥0∞}
    (hh : Measurable (Function.uncurry h)) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ (k - 1)) * ∫⁻ t in Set.Ioi (0 : ℝ), h s t =
      ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal (r ^ k * Real.sin θ ^ (k - 1)) * h (r * Real.sin θ) (r * Real.cos θ) := by
  have hpull : ∀ s ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ (k - 1)) * ∫⁻ t in Set.Ioi (0 : ℝ), h s t =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ (k - 1)) * h s t :=
    fun s _ ↦ (lintegral_const_mul _ (hh.comp (measurable_const.prodMk measurable_id))).symm
  have hker : Measurable (Function.uncurry fun s t : ℝ ↦
      ENNReal.ofReal (s ^ (k - 1)) * h s t) :=
    ((measurable_fst.pow_const _).ennreal_ofReal).mul hh
  rw [setLIntegral_congr_fun measurableSet_Ioi hpull, lintegral_firstQuadrant_polar hker]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦
    setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  have hexp : 1 + (k - 1) = k := by omega
  rw [← mul_assoc, ← ENNReal.ofReal_mul hr.out.le, mul_pow, ← mul_assoc,
    show r * r ^ (k - 1) = r ^ k by conv_rhs => rw [← hexp, pow_add, pow_one]]

/-- **Codimension-1 cylindrical-spherical Lebesgue integral formula** on `E₁ × ℝ`: writing
`(‖p.1‖, p.2) = (r sin φ, r cos φ)` for `(r, φ) ∈ (0, ∞) × (0, π)`,
`∫⁻ p : E₁ × ℝ, g ‖p.1‖ p.2 = |S^{k-1}| * ∫⁻ r in (0, ∞), ∫⁻ φ in (0, π),
  r ^ k * sin φ ^ (k - 1) * g (r * sin φ) (r * cos φ)`,
where `k = Module.finrank ℝ E₁`. -/
theorem lintegral_prod_real_spherical {g : ℝ → ℝ → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    ∫⁻ p : E₁ × ℝ, g ‖p.1‖ p.2 =
      ENNReal.ofReal (TauCeti.roundSphereVolume (Module.finrank ℝ E₁ - 1)) *
      ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (r ^ Module.finrank ℝ E₁ *
          Real.sin φ ^ (Module.finrank ℝ E₁ - 1)) *
        g (r * Real.sin φ) (r * Real.cos φ) := by
  have hk : 1 ≤ Module.finrank ℝ E₁ := Module.finrank_pos
  have hmeas_p : Measurable (fun p : E₁ × ℝ ↦ g ‖p.1‖ p.2) :=
    hg.comp ((continuous_norm.measurable.comp measurable_fst).prodMk measurable_snd)
  have hsplit_R : ∀ s : ℝ, ∫⁻ z : ℝ, g s z =
      (∫⁻ t in Set.Ioi (0 : ℝ), g s t) + ∫⁻ t in Set.Ioi (0 : ℝ), g s (-t) := fun s ↦ by
    have hdisj : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h1 h2
    have hcompl : (Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ) : Set ℝ) = {(0 : ℝ)}ᶜ := by
      ext x; simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_compl_iff,
        Set.mem_singleton_iff, ne_iff_lt_or_gt, or_comm]
    have hneg : ∫⁻ z in Set.Iio (0 : ℝ), g s z = ∫⁻ t in Set.Ioi (0 : ℝ), g s (-t) := by
      have h := (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding (fun z : ℝ ↦ g s z) (Set.Iio (0 : ℝ))
      rw [show (fun t : ℝ ↦ -t) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) by ext t; simp] at h
      exact h.symm
    calc ∫⁻ z : ℝ, g s z = ∫⁻ z in ({(0 : ℝ)}ᶜ : Set ℝ), g s z := by
          rw [restrict_compl_singleton]
      _ = ∫⁻ z in Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ), g s z := by rw [hcompl]
      _ = (∫⁻ t in Set.Ioi (0 : ℝ), g s t) + ∫⁻ t in Set.Ioi (0 : ℝ), g s (-t) := by
          rw [lintegral_union measurableSet_Iio hdisj, hneg]
  have hmeas_pos : Measurable (fun s : ℝ ↦ ∫⁻ t in Set.Ioi (0 : ℝ), g s t) :=
    hg.lintegral_prod_right'
  have hmeas_neg : Measurable (fun s : ℝ ↦ ∫⁻ t in Set.Ioi (0 : ℝ), g s (-t)) :=
    (hg.comp (measurable_fst.prodMk measurable_snd.neg)).lintegral_prod_right'
  have hhalf_neg :
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ (Module.finrank ℝ E₁ - 1)) *
          ∫⁻ t in Set.Ioi (0 : ℝ), g s (-t) =
        ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ φ in Set.Ioo (Real.pi / 2) Real.pi,
          ENNReal.ofReal (r ^ Module.finrank ℝ E₁ * Real.sin φ ^ (Module.finrank ℝ E₁ - 1)) *
            g (r * Real.sin φ) (r * Real.cos φ) := by
    rw [lintegral_Ioi_pow_mul_Ioi_polar hk (h := fun s t ↦ g s (-t))
      (hg.comp (measurable_fst.prodMk measurable_snd.neg))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have href := (Measure.measurePreserving_sub_left volume Real.pi).setLIntegral_comp_preimage_emb
      (Homeomorph.subLeft Real.pi).measurableEmbedding
      (fun θ : ℝ ↦ ENNReal.ofReal (r ^ Module.finrank ℝ E₁ *
        Real.sin θ ^ (Module.finrank ℝ E₁ - 1)) * g (r * Real.sin θ) (-(r * Real.cos θ)))
      (Set.Ioo 0 (Real.pi / 2))
    rw [Real.preimage_sub_pi_Ioo_pi_div_two] at href
    simpa only [Real.sin_pi_sub, Real.cos_pi_sub, mul_neg, neg_neg] using href.symm
  rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_p.aemeasurable]
  simp_rw [hsplit_R]
  have hmp_norm : Measurable (fun x : E₁ ↦ ∫⁻ t in Set.Ioi (0 : ℝ), g ‖x‖ t) :=
    hmeas_pos.comp continuous_norm.measurable
  rw [lintegral_add_left hmp_norm, lintegral_fun_norm_volume hmeas_pos,
    lintegral_fun_norm_volume hmeas_neg, ← mul_add, lintegral_Ioi_pow_mul_Ioi_polar hk hg,
    hhalf_neg]
  congr 1
  have hmeas_a : Measurable (fun r : ℝ ↦ ∫⁻ φ in Set.Ioo (0 : ℝ) (Real.pi / 2),
      ENNReal.ofReal (r ^ Module.finrank ℝ E₁ * Real.sin φ ^ (Module.finrank ℝ E₁ - 1)) *
        g (r * Real.sin φ) (r * Real.cos φ)) :=
    ((((measurable_fst.pow_const _).mul
      ((Real.continuous_sin.measurable.comp measurable_snd).pow_const _)).ennreal_ofReal).mul
      (hg.comp ((measurable_fst.mul (Real.continuous_sin.measurable.comp measurable_snd)).prodMk
        (measurable_fst.mul (Real.continuous_cos.measurable.comp measurable_snd))))
    ).lintegral_prod_right'
  rw [← lintegral_add_left hmeas_a]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) (Real.pi / 2)) (Set.Ioo (Real.pi / 2) Real.pi) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h1.2 h2.1
  rw [← lintegral_union measurableSet_Ioo hdisj, ← setLIntegral_congr Real.Ioo_pi_ae_eq_union]

private lemma lintegral_prod_real_spherical_pair {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p : E₁ × ℝ, g (‖p.1‖, p.2) =
      ENNReal.ofReal (TauCeti.roundSphereVolume (Module.finrank ℝ E₁ - 1)) *
      ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (q.1 ^ Module.finrank ℝ E₁ *
          Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1)) *
        g (q.1 * Real.sin q.2, q.1 * Real.cos q.2) := by
  rw [lintegral_prod_real_spherical (E₁ := E₁) (g := fun s z ↦ g (s, z)) hg]
  congr 1
  have hmeas_q : Measurable (fun q : ℝ × ℝ ↦
      ENNReal.ofReal (q.1 ^ Module.finrank ℝ E₁ *
        Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1)) *
      g (q.1 * Real.sin q.2, q.1 * Real.cos q.2)) :=
    (by fun_prop : Measurable fun q : ℝ × ℝ ↦
      ENNReal.ofReal (q.1 ^ Module.finrank ℝ E₁ * Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1))).mul
      (hg.comp (by fun_prop))
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmeas_q.aemeasurable]

/-- **Codimension-1 cylindrical-spherical integrability characterization** on `E₁ × ℝ`:
a measurable function `f ‖p.1‖ p.2` is integrable on `E₁ × ℝ` if and only if
`r ^ k * sin φ ^ (k - 1) * f (r * sin φ) (r * cos φ)` is integrable on `(0, ∞) × (0, π)`. -/
theorem integrable_prod_real_spherical_iff {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Integrable (fun p : E₁ × ℝ ↦ f ‖p.1‖ p.2) ↔
      IntegrableOn (fun q : ℝ × ℝ ↦
        q.1 ^ Module.finrank ℝ E₁ * Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1) *
          f (q.1 * Real.sin q.2) (q.1 * Real.cos q.2))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi) :=
  integrable_iff_of_lintegral_eq (measurableSet_Ioi.prod measurableSet_Ioo)
    (TauCeti.roundSphereVolume_pos _)
    (J := fun q : ℝ × ℝ ↦ q.1 ^ Module.finrank ℝ E₁ * Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1))
    (by fun_prop) (fun _ hq ↦ jacobian_real_nonneg (Module.finrank ℝ E₁) hq)
    (Φ := fun p : E₁ × ℝ ↦ (‖p.1‖, p.2)) (by fun_prop)
    (Ψ := fun q : ℝ × ℝ ↦ (q.1 * Real.sin q.2, q.1 * Real.cos q.2)) (by fun_prop)
    (fun _ hg ↦ lintegral_prod_real_spherical_pair (E₁ := E₁) hg) hf

/-- **Codimension-1 cylindrical-spherical Bochner integral formula** on `E₁ × ℝ`: for a measurable
function `f : ℝ → ℝ → ℝ` whose weighted pullback is integrable on `(0, ∞) × (0, π)`,
`∫ p : E₁ × ℝ, f ‖p.1‖ p.2 = |S^{k-1}| * ∫ r in (0, ∞), ∫ φ in (0, π),
  r ^ k * sin φ ^ (k - 1) * f (r * sin φ) (r * cos φ)`. -/
theorem integral_prod_real_spherical {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f))
    (hf_int : IntegrableOn (fun q : ℝ × ℝ ↦
        q.1 ^ Module.finrank ℝ E₁ * Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1) *
          f (q.1 * Real.sin q.2) (q.1 * Real.cos q.2))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi)) :
    ∫ p : E₁ × ℝ, f ‖p.1‖ p.2 =
      TauCeti.roundSphereVolume (Module.finrank ℝ E₁ - 1) *
      ∫ r in Set.Ioi (0 : ℝ), ∫ φ in Set.Ioo (0 : ℝ) Real.pi,
        r ^ Module.finrank ℝ E₁ * Real.sin φ ^ (Module.finrank ℝ E₁ - 1) *
          f (r * Real.sin φ) (r * Real.cos φ) := by
  have hprod := integral_eq_of_lintegral_eq (measurableSet_Ioi.prod measurableSet_Ioo)
    (TauCeti.roundSphereVolume_pos _)
    (J := fun q : ℝ × ℝ ↦ q.1 ^ Module.finrank ℝ E₁ * Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1))
    (by fun_prop) (fun _ hq ↦ jacobian_real_nonneg (Module.finrank ℝ E₁) hq)
    (Φ := fun p : E₁ × ℝ ↦ (‖p.1‖, p.2)) (by fun_prop)
    (Ψ := fun q : ℝ × ℝ ↦ (q.1 * Real.sin q.2, q.1 * Real.cos q.2)) (by fun_prop)
    (fun _ hg ↦ lintegral_prod_real_spherical_pair (E₁ := E₁) hg) hf hf_int
  dsimp only [Function.uncurry] at hprod
  rw [hprod]
  congr 1
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf_int
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integral_prod _ hf_int

/-- **Codimension-1 radial-shell cylindrical-spherical Bochner integral formula** on `E₁ × ℝ`:
for any measurable set `S ⊆ ℝ` and measurable `f : ℝ → ℝ → ℝ`, the integral of
`f ‖p.1‖ (√(‖p.1‖ ^ 2 + p.2 ^ 2))` over `{p : E₁ × ℝ | √(‖p.1‖ ^ 2 + p.2 ^ 2) ∈ S}` equals
`|S^{k-1}| * ∫ r in (0, ∞) ∩ S, ∫ φ in (0, π), r ^ k * sin φ ^ (k - 1) * f (r * sin φ) r`. -/
theorem setIntegral_prod_real_norm_spherical {S : Set ℝ} (hS : MeasurableSet S)
    {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    (hf_int : IntegrableOn (fun q : ℝ × ℝ ↦
        q.1 ^ Module.finrank ℝ E₁ * Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1) *
          f (q.1 * Real.sin q.2) q.1)
        ((Set.Ioi (0 : ℝ) ∩ S) ×ˢ Set.Ioo (0 : ℝ) Real.pi)) :
    ∫ p in {p : E₁ × ℝ | Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) ∈ S},
        f ‖p.1‖ (Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2)) =
      TauCeti.roundSphereVolume (Module.finrank ℝ E₁ - 1) *
      ∫ r in Set.Ioi (0 : ℝ) ∩ S, ∫ φ in Set.Ioo (0 : ℝ) Real.pi,
        r ^ Module.finrank ℝ E₁ * Real.sin φ ^ (Module.finrank ℝ E₁ - 1) *
          f (r * Real.sin φ) r := by
  have hshell : MeasurableSet {p : E₁ × ℝ | Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) ∈ S} :=
    hS.preimage (by fun_prop)
  let F : ℝ → ℝ → ℝ := fun s z ↦ S.indicator (fun r ↦ f s r) (Real.sqrt (s ^ 2 + z ^ 2))
  have hF : Measurable (Function.uncurry F) :=
    (measurable_uncurry_indicator_snd hS hf).comp
      (f := fun q : ℝ × ℝ ↦ (q.1, Real.sqrt (q.1 ^ 2 + q.2 ^ 2))) (by fun_prop)
  have hF_int : IntegrableOn (fun q : ℝ × ℝ ↦
      q.1 ^ Module.finrank ℝ E₁ * Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1) *
        F (q.1 * Real.sin q.2) (q.1 * Real.cos q.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi) := by
    rw [integrableOn_Ioi_inter_prod_iff hS] at hf_int
    refine hf_int.congr_fun (fun q hq ↦ ?_) (measurableSet_Ioi.prod measurableSet_Ioo)
    dsimp only [F]; rw [sqrt_mul_sin_cos_sq hq.1 q.2]
    by_cases hr : q.1 ∈ S <;> simp [hr]
  rw [← integral_indicator hshell]
  have hLHS :
      (fun p : E₁ × ℝ ↦ ({p : E₁ × ℝ | Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) ∈ S}).indicator
        (fun p ↦ f ‖p.1‖ (Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2))) p) =
      fun p : E₁ × ℝ ↦ F ‖p.1‖ p.2 := by
    ext p; dsimp only [F]; by_cases hp : Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) ∈ S <;> simp [hp]
  rw [hLHS, integral_prod_real_spherical (E₁ := E₁) hF hF_int]
  congr 1
  have hRHS : ∀ r ∈ Set.Ioi (0 : ℝ),
      ∫ φ in Set.Ioo (0 : ℝ) Real.pi,
          r ^ Module.finrank ℝ E₁ * Real.sin φ ^ (Module.finrank ℝ E₁ - 1) *
            F (r * Real.sin φ) (r * Real.cos φ) =
        S.indicator (fun r ↦ ∫ φ in Set.Ioo (0 : ℝ) Real.pi,
          r ^ Module.finrank ℝ E₁ * Real.sin φ ^ (Module.finrank ℝ E₁ - 1) *
            f (r * Real.sin φ) r) r := fun r hr ↦ by
    have heq : ∀ φ ∈ Set.Ioo (0 : ℝ) Real.pi,
        r ^ Module.finrank ℝ E₁ * Real.sin φ ^ (Module.finrank ℝ E₁ - 1) *
            F (r * Real.sin φ) (r * Real.cos φ) =
          r ^ Module.finrank ℝ E₁ * Real.sin φ ^ (Module.finrank ℝ E₁ - 1) *
            S.indicator (fun r' ↦ f (r * Real.sin φ) r') r := fun φ _ ↦ by
      dsimp only [F]; rw [sqrt_mul_sin_cos_sq hr φ]
    rw [setIntegral_congr_fun measurableSet_Ioo heq]
    by_cases hrS : r ∈ S <;> simp [hrS]
  rw [setIntegral_congr_fun measurableSet_Ioi hRHS, integral_indicator hS,
    Measure.restrict_restrict hS, Set.inter_comm]

/-! #### Part 3: Sharp Local Integrability of Anisotropic Power Weights -/

private lemma lintegral_enorm_ne_zero_of_pos {s : Set ℝ} (hs : MeasurableSet s)
    (hs_pos : 0 < volume s) {u : ℝ → ℝ} (hu : Measurable u) (hu_pos : ∀ x ∈ s, 0 < u x) :
    ∫⁻ x in s, ‖u x‖ₑ ≠ 0 := by
  intro h0
  have hcontra : ∀ᵐ x ∂volume.restrict s, False := by
    filter_upwards [(lintegral_eq_zero_iff hu.eNorm).mp h0, ae_restrict_mem hs] with x hx0 hxs
    exact (hu_pos x hxs).ne' (eNorm_eq_zero.mp hx0)
  rw [ae_iff] at hcontra
  have hzero : volume s = 0 := by simpa [Measure.restrict_apply_univ] using hcontra
  exact hs_pos.ne' hzero

private lemma integrableOn_prod_mul_iff_of_pos {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hs_pos : 0 < volume s) (ht_pos : 0 < volume t)
    {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hu_pos : ∀ x ∈ s, 0 < u x) (hv_pos : ∀ y ∈ t, 0 < v y) :
    IntegrableOn (fun q : ℝ × ℝ ↦ u q.1 * v q.2) (s ×ˢ t) ↔
      IntegrableOn u s ∧ IntegrableOn v t := by
  have hA_ne := lintegral_enorm_ne_zero_of_pos hs hs_pos hu hu_pos
  have hB_ne := lintegral_enorm_ne_zero_of_pos ht ht_pos hv hv_pos
  have hmul : ∫⁻ q in s ×ˢ t, ‖u q.1 * v q.2‖ₑ =
      (∫⁻ x in s, ‖u x‖ₑ) * ∫⁻ y in t, ‖v y‖ₑ := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simp_rw [eNorm_mul]
    exact lintegral_prod_mul hu.eNorm.aemeasurable hv.eNorm.aemeasurable
  have hmeas_uv : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ u q.1 * v q.2)
      (volume.restrict (s ×ˢ t)) :=
    ((hu.comp measurable_fst).mul (hv.comp measurable_snd)).aestronglyMeasurable
  rw [IntegrableOn, IntegrableOn, IntegrableOn, Integrable, Integrable, Integrable,
    HasFiniteIntegral, HasFiniteIntegral, HasFiniteIntegral, hmul]
  simp only [hmeas_uv, hu.aestronglyMeasurable, hv.aestronglyMeasurable, true_and]
  constructor
  · intro hlt
    refine ⟨?_, ?_⟩
    · by_contra hge
      rw [top_unique (le_of_not_gt hge), ENNReal.top_mul hB_ne] at hlt
      exact lt_irrefl _ hlt
    · by_contra hge
      rw [top_unique (le_of_not_gt hge), ENNReal.mul_top hA_ne] at hlt
      exact lt_irrefl _ hlt
  · rintro ⟨h1, h2⟩; exact ENNReal.mul_lt_top h1 h2

/-- **Sharp ball integrability of anisotropic power weights** on `E₁ × E₂`: for every `R > 0`,
`‖p.1‖ ^ a * (√(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) ^ b` is integrable on the Euclidean ball
`{p : E₁ × E₂ | √(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) < R}` if and only if
`-(Module.finrank ℝ E₁ : ℝ) < a` and
`-(Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℝ) < a + b`. -/
theorem integrableOn_prod_norm_rpow_ball_iff {a b R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun p : E₁ × E₂ ↦
        ‖p.1‖ ^ a * (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) ^ b)
      {p : E₁ × E₂ | Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) < R} ↔
      -(Module.finrank ℝ E₁ : ℝ) < a ∧
        -(Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℝ) < a + b := by
  have hk : 1 ≤ Module.finrank ℝ E₁ := Module.finrank_pos
  have hm : 1 ≤ Module.finrank ℝ E₂ := Module.finrank_pos
  have h1 := integrableOn_prod_norm_spherical_iff (E₁ := E₁) (E₂ := E₂)
    (S := Set.Iio R) measurableSet_Iio (f := fun s r : ℝ ↦ s ^ a * r ^ b)
    ((measurable_fst.pow_const a).mul (measurable_snd.pow_const b))
  rw [Set.Ioi_inter_Iio] at h1
  change IntegrableOn (fun p : E₁ × E₂ ↦
      ‖p.1‖ ^ a * (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) ^ b)
    {p : E₁ × E₂ | Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∈ Set.Iio R} ↔ _
  rw [h1]
  let u : ℝ → ℝ := fun r ↦
    r ^ ((Module.finrank ℝ E₁ : ℝ) + (Module.finrank ℝ E₂ : ℝ) - 1 + a + b)
  let v : ℝ → ℝ := fun φ ↦
    Real.sin φ ^ ((Module.finrank ℝ E₁ : ℝ) - 1 + a) *
      Real.cos φ ^ ((Module.finrank ℝ E₂ : ℝ) - 1)
  have hcongr :
      IntegrableOn (fun q : ℝ × ℝ ↦
        q.1 ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂ - 1) *
          Real.sin q.2 ^ (Module.finrank ℝ E₁ - 1) *
          Real.cos q.2 ^ (Module.finrank ℝ E₂ - 1) *
          ((q.1 * Real.sin q.2) ^ a * q.1 ^ b))
        (Set.Ioo 0 R ×ˢ Set.Ioo 0 (Real.pi / 2)) ↔
      IntegrableOn (fun q : ℝ × ℝ ↦ u q.1 * v q.2)
        (Set.Ioo 0 R ×ˢ Set.Ioo 0 (Real.pi / 2)) := by
    refine integrableOn_congr_fun (fun q hq ↦ ?_) (measurableSet_Ioo.prod measurableSet_Ioo)
    have hr : 0 < q.1 := hq.1.1
    have hsin : 0 < Real.sin q.2 :=
      Real.sin_pos_of_pos_of_lt_pi hq.2.1 (by linarith [Real.pi_pos, hq.2.2])
    dsimp only [u, v]
    rw [Real.mul_rpow hr.le hsin.le, ← Real.rpow_natCast q.1, ← Real.rpow_natCast (Real.sin q.2),
      ← Real.rpow_natCast (Real.cos q.2), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hk,
      Nat.cast_sub hm, Nat.cast_one]
    calc
      q.1 ^ ((Module.finrank ℝ E₁ : ℝ) + (Module.finrank ℝ E₂ : ℝ) - 1) *
          Real.sin q.2 ^ ((Module.finrank ℝ E₁ : ℝ) - 1) *
          Real.cos q.2 ^ ((Module.finrank ℝ E₂ : ℝ) - 1) *
          (q.1 ^ a * Real.sin q.2 ^ a * q.1 ^ b)
        = (q.1 ^ ((Module.finrank ℝ E₁ : ℝ) + (Module.finrank ℝ E₂ : ℝ) - 1) *
            q.1 ^ a * q.1 ^ b) *
          ((Real.sin q.2 ^ ((Module.finrank ℝ E₁ : ℝ) - 1) * Real.sin q.2 ^ a) *
            Real.cos q.2 ^ ((Module.finrank ℝ E₂ : ℝ) - 1)) := by ring
      _ = q.1 ^ ((Module.finrank ℝ E₁ : ℝ) + (Module.finrank ℝ E₂ : ℝ) - 1 + a + b) *
          (Real.sin q.2 ^ ((Module.finrank ℝ E₁ : ℝ) - 1 + a) *
            Real.cos q.2 ^ ((Module.finrank ℝ E₂ : ℝ) - 1)) := by
          rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hsin]
  have hprod_iff := integrableOn_prod_mul_iff_of_pos measurableSet_Ioo measurableSet_Ioo
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith))
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos]))
    (u := u) (v := v)
    (measurable_id.pow_const _)
    ((Real.continuous_sin.measurable.pow_const _).mul
      (Real.continuous_cos.measurable.pow_const _))
    (fun r hr ↦ Real.rpow_pos_of_pos hr.1 _)
    (fun φ hφ ↦ mul_pos
      (Real.rpow_pos_of_pos
        (Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [Real.pi_pos, hφ.2])) _)
      (Real.rpow_pos_of_pos
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hφ.1], hφ.2⟩) _))
  rw [hcongr, hprod_iff]
  dsimp only [u, v]
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hR,
    Real.integrableOn_sin_rpow_mul_cos_rpow_Ioo_pi_div_two_iff]
  have hm_real : (1 : ℝ) ≤ (Module.finrank ℝ E₂ : ℝ) := by exact_mod_cast hm
  constructor
  · rintro ⟨hkm, hk', _⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hk', hkm⟩; exact ⟨by linarith, by linarith, by linarith⟩

/-- **Sharp local integrability characterization of anisotropic power weights** on `E₁ × E₂`:
`‖p.1‖ ^ a * (√(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) ^ b` is locally integrable on `E₁ × E₂` if and only if
`-(Module.finrank ℝ E₁ : ℝ) < a` and
`-(Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℝ) < a + b`. -/
theorem locallyIntegrable_prod_norm_rpow_iff {a b : ℝ} :
    LocallyIntegrable (fun p : E₁ × E₂ ↦
        ‖p.1‖ ^ a * (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) ^ b) ↔
      -(Module.finrank ℝ E₁ : ℝ) < a ∧
        -(Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℝ) < a + b := by
  constructor
  · intro hloc
    have hcomp := hloc.integrableOn_isCompact (isCompact_closedBall (0 : E₁ × E₂) 1)
    have hsub : {p : E₁ × E₂ | Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) < 1} ⊆
        Metric.closedBall (0 : E₁ × E₂) 1 := by
      intro p hp
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      have h1 : ‖p.1‖ ≤ Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := calc
        ‖p.1‖ = Real.sqrt (‖p.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg p.1)).symm
        _ ≤ Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖p.2‖])
      have h2 : ‖p.2‖ ≤ Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := calc
        ‖p.2‖ = Real.sqrt (‖p.2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg p.2)).symm
        _ ≤ Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖p.1‖])
      exact max_le (h1.trans hp.le) (h2.trans hp.le)
    exact (integrableOn_prod_norm_rpow_ball_iff (E₁ := E₁) (E₂ := E₂) zero_lt_one).mp
      (hcomp.mono_set hsub)
  · intro hcond p
    let R : ℝ := Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) + 1
    have hR : 0 < R := by positivity [Real.sqrt_nonneg (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)]
    have hopen : IsOpen {q : E₁ × E₂ | Real.sqrt (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) < R} :=
      isOpen_Iio.preimage (Real.continuous_sqrt.comp
        (((continuous_norm.comp continuous_fst).pow 2).add
          ((continuous_norm.comp continuous_snd).pow 2)))
    have hmem : p ∈ {q : E₁ × E₂ | Real.sqrt (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) < R} :=
      lt_add_one (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))
    exact ⟨_, hopen.mem_nhds hmem,
      (integrableOn_prod_norm_rpow_ball_iff (E₁ := E₁) (E₂ := E₂) hR).mpr hcond⟩

end ProductSpace

/-! #### Concrete boundary witnesses on `ℝ × ℝ` -/

/-- Non-vacuity witness: on `ℝ × ℝ` (`k = m = 1`), the weight `|x| ^ (-1 / 2)` is locally
integrable since `-1 < -1 / 2` and `-2 < -1 / 2`. -/
theorem locallyIntegrable_prod_norm_rpow_real_neg_half :
    LocallyIntegrable (fun p : ℝ × ℝ ↦
      ‖p.1‖ ^ (-(1 / 2 : ℝ)) * (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) ^ (0 : ℝ)) := by
  rw [locallyIntegrable_prod_norm_rpow_iff]
  norm_num

/-- Sharpness witness: on `ℝ × ℝ` (`k = m = 1`), the critical weight `|x| ^ (-1)` fails to be
locally integrable because `a = -1 = -k`. -/
theorem not_locallyIntegrable_prod_norm_rpow_real_neg_one :
    ¬ LocallyIntegrable (fun p : ℝ × ℝ ↦
      ‖p.1‖ ^ (-1 : ℝ) * (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) ^ (0 : ℝ)) := by
  rw [locallyIntegrable_prod_norm_rpow_iff]
  norm_num

end MeasureTheory
