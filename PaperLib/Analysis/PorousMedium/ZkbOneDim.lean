module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Beta.Cdf

/-!
# One-Dimensional ZKB (Barenblatt) Solution of the Porous Medium Equation

Explicit self-similar ZKB (Zakharov–Kuznetsov–Burgers / Barenblatt–Pattle) source solution
`Û(x, t; θ)` of the one-dimensional porous medium equation `u_t = (1 / 2) (u^(m + 1))_{xx}`
for all real exponents `m > 0`, together with its support radius `Π^θ(t)`, total mass
conservation, affine Beta law identification at unit time, classical and distributional PDE
verification for time-shifted profiles, `L¹` continuity, and properties of its spatial
antiderivative.

## Main declarations

- `PorousMedium.zkbRho`, `PorousMedium.zkbConstD`, `PorousMedium.zkbRadius`: ZKB exponent
  parameter `ρ = m / (2 (m + 2))`, normalizing constant `D`, and free-boundary radius `Π^θ(t)`.
- `PorousMedium.zkbProfile`: 1D ZKB profile `Û(x, t; θ)` for `m > 0`, `θ > 0`, `t > 0`, extended
  by `0` for `t ≤ 0`.
- `PorousMedium.integral_zkbProfile`: total mass conservation `∫ x, Û(x, t; θ) = θ`.
- `PorousMedium.setIntegral_Iic_zkbProfile_one_one`,
  `PorousMedium.cdf_map_betaMeasure_zkbProfile`: affine Beta distribution identification for
  `Û(·, 1; 1)`.
- `PorousMedium.zkbProfile_pde`, `PorousMedium.tendsto_integral_abs_sub_zkbProfile`,
  `PorousMedium.zkbProfile_distributional_pde`: classical PDE on the open support, `L¹` time
  continuity, and distributional solution identity for shifted ZKB profiles.
- `PorousMedium.zkbAntiderivEps`: integrated time-shifted ZKB profile `∫_{-∞}^x Û(y, t + ε; θ) dy`
  with tail values, spatial monotonicity and Lipschitz continuity, joint continuity, and `ε → 0⁺`
  limit.

## References

* Louigi Addario-Berry, Erin Beckman, Jessica Lin, *Symmetric cooperative motion in one
  dimension*, arXiv:2204.03689 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff Topology

noncomputable section

namespace PorousMedium

/-! ### 1. Constants and Support Radius -/

section Constants

/-- Self-similar ZKB exponent parameter `ρ(m) = m / (2 (m + 2))`. -/
def zkbRho (m : ℝ) : ℝ := m / (2 * (m + 2))

theorem zkbRho_def (m : ℝ) : zkbRho m = m / (2 * (m + 2)) := rfl

/-- Positivity of `zkbRho m` for `m > 0`. -/
theorem zkbRho_pos {m : ℝ} (hm : 0 < m) : 0 < zkbRho m := by
  rw [zkbRho_def]; positivity

/-- Normalizing constant `D(m) = ρ(m)^(-1/2) Β(1/2, (m + 1) / m)` for the 1D ZKB profile. -/
def zkbConstD (m : ℝ) : ℝ :=
  (zkbRho m) ^ (-(1 / 2 : ℝ)) * beta (1 / 2) ((m + 1) / m)

theorem zkbConstD_def (m : ℝ) :
    zkbConstD m = (zkbRho m) ^ (-(1 / 2 : ℝ)) * beta (1 / 2) ((m + 1) / m) := rfl

/-- Positivity of `zkbConstD m` for `m > 0`. -/
theorem zkbConstD_pos {m : ℝ} (hm : 0 < m) : 0 < zkbConstD m := by
  rw [zkbConstD_def]
  exact mul_pos (Real.rpow_pos_of_pos (zkbRho_pos hm) _) (beta_pos (by norm_num) (by positivity))

/-- Integrability of `y ↦ max 0 (1 - zkbRho m * y^2)^(1/m)` on `(0, ∞)` for `m > 0`. -/
theorem integrableOn_Ioi_zkbKernel {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun y : ℝ ↦ max 0 (1 - zkbRho m * y ^ 2) ^ (1 / m)) (Ioi 0) := by
  have hρ := zkbRho_pos hm
  have hc : Continuous (fun y : ℝ ↦ max 0 (1 - zkbRho m * y ^ 2) ^ (1 / m)) :=
    ((continuous_const.max
      (continuous_const.sub (continuous_const.mul (continuous_pow 2)))).rpow_const
      fun _ ↦ Or.inr (one_div_pos.mpr hm).le)
  refine (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -((zkbRho m) ^ (-(1 / 2 : ℝ)))) (b := (zkbRho m) ^ (-(1 / 2 : ℝ))))
    fun y hy ↦ ?_)).integrableOn
  by_contra hnot
  have hge : (zkbRho m) ^ (-(1 / 2 : ℝ)) < |y| := by
    by_contra hle; exact hnot (abs_le.mp (not_lt.mp hle))
  have hinv : (zkbRho m)⁻¹ = ((zkbRho m) ^ (-(1 / 2 : ℝ))) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_mul hρ.le, show (-(1 / 2 : ℝ)) * 2 = -1 by norm_num,
      Real.rpow_neg_one]
  have hsq : (zkbRho m)⁻¹ ≤ y ^ 2 := by
    rw [hinv]
    exact sq_le_sq.mpr (by rw [abs_of_pos (Real.rpow_pos_of_pos hρ _)]; exact hge.le)
  have h1 : 1 ≤ zkbRho m * y ^ 2 := by
    simpa [mul_inv_cancel₀ hρ.ne'] using mul_le_mul_of_nonneg_left hsq hρ.le
  exact (Function.mem_support.mp hy)
    (by rw [max_eq_left (sub_nonpos.mpr h1), Real.zero_rpow (one_div_ne_zero hm.ne')])

/-- Integral representation `D(m) = 2 ∫_0^∞ (1 - ρ(m) y^2)_+^(1/m) dy` for `m > 0`. -/
theorem zkbConstD_eq_two_mul_integral {m : ℝ} (hm : 0 < m) :
    zkbConstD m = 2 * ∫ y in Ioi (0 : ℝ), max 0 (1 - zkbRho m * y ^ 2) ^ (1 / m) := by
  have hρ := zkbRho_pos hm; have hsqrt : 0 < √(zkbRho m) := Real.sqrt_pos.mpr hρ
  set R := (zkbRho m) ^ (-(1 / 2 : ℝ))
  have hR : R = (√(zkbRho m))⁻¹ := by dsimp [R]; rw [Real.rpow_neg hρ.le, Real.sqrt_eq_rpow]
  have hRpos : 0 < R := Real.rpow_pos_of_pos hρ _
  have hsplit : ∫ y in Ioi (0 : ℝ), max 0 (1 - zkbRho m * y ^ 2) ^ (1 / m) =
      ∫ y in (0 : ℝ)..R, (1 - (√(zkbRho m) * y) ^ 2) ^ (1 / m) := by
    have hI := integrableOn_Ioi_zkbKernel hm
    have hzero : ∫ y in Ioi R, max 0 (1 - zkbRho m * y ^ 2) ^ (1 / m) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      have h1 : 1 = zkbRho m * R ^ 2 := by rw [hR, inv_pow, Real.sq_sqrt hρ.le]; field_simp
      have hsq : R ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith [mem_Ioi.mp hy]) (mem_Ioi.mp hy).le
      rw [max_eq_left (by nlinarith [mul_le_mul_of_nonneg_left hsq hρ.le]),
        Real.zero_rpow (one_div_ne_zero hm.ne')]
    rw [← Ioc_union_Ioi_eq_Ioi hRpos.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
        measurableSet_Ioi (hI.mono_set Ioc_subset_Ioi_self)
        (hI.mono_set (Ioi_subset_Ioi hRpos.le)), hzero, add_zero,
      ← intervalIntegral.integral_of_le hRpos.le]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hRpos.le] at hy
    have hsq : zkbRho m * y ^ 2 = (√(zkbRho m) * y) ^ 2 := by rw [mul_pow, Real.sq_sqrt hρ.le]
    have hle : √(zkbRho m) * y ≤ 1 := by rw [← le_div_iff₀' hsqrt, one_div, ← hR]; exact hy.2
    rw [hsq, max_eq_right (sub_nonneg.mpr (by nlinarith [mul_nonneg hsqrt.le hy.1]))]
  have hsubst : ∫ y in (0 : ℝ)..R, (1 - (√(zkbRho m) * y) ^ 2) ^ (1 / m) =
      R * ∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ (1 / m) := by
    have h := intervalIntegral.integral_comp_mul_left (fun u ↦ (1 - u ^ 2) ^ (1 / m)) hsqrt.ne'
      (a := 0) (b := R)
    simp only [mul_zero, smul_eq_mul] at h
    rwa [show √(zkbRho m) * R = 1 by rw [hR]; exact mul_inv_cancel₀ hsqrt.ne', ← hR] at h
  have hbeta : ∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ (1 / m) = beta (1 / 2) ((m + 1) / m) / 2 := by
    have h := TauCeti.integral_one_sub_rpow_rpow (p := 2) (b := (m + 1) / m)
      (by norm_num) (by positivity)
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at h; rw [← h]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [Real.rpow_two, show (m + 1) / m - 1 = 1 / m by field_simp; ring]
  rw [hsplit, hsubst, hbeta, zkbConstD_def]; ring

/-- Free-boundary support radius `Π^θ(t)` of the 1D ZKB profile. -/
def zkbRadius (m θ t : ℝ) : ℝ :=
  (θ ^ (m / (m + 2)) * (m + 1) ^ (1 / (m + 2)) /
    (2 ^ (1 / (m + 2)) * (zkbRho m) ^ (1 / 2 : ℝ) * (zkbConstD m) ^ (m / (m + 2)))) *
    t ^ (1 / (m + 2))

theorem zkbRadius_def (m θ t : ℝ) :
    zkbRadius m θ t =
      (θ ^ (m / (m + 2)) * (m + 1) ^ (1 / (m + 2)) /
        (2 ^ (1 / (m + 2)) * (zkbRho m) ^ (1 / 2 : ℝ) * (zkbConstD m) ^ (m / (m + 2)))) *
        t ^ (1 / (m + 2)) := rfl

/-- Positivity of `zkbRadius m θ t` for `m > 0`, `θ > 0`, and `t > 0`. -/
theorem zkbRadius_pos {m θ t : ℝ} (hm : 0 < m) (hθ : 0 < θ) (ht : 0 < t) :
    0 < zkbRadius m θ t := by
  have hρ := zkbRho_pos hm; have hD := zkbConstD_pos hm
  rw [zkbRadius_def]; positivity

/-- Scaling law `zkbRadius m θ t = zkbRadius m θ 1 * t ^ (1 / (m + 2))`. -/
theorem zkbRadius_eq_mul_rpow (m θ t : ℝ) :
    zkbRadius m θ t = zkbRadius m θ 1 * t ^ (1 / (m + 2)) := by
  rw [zkbRadius_def, zkbRadius_def, Real.one_rpow, mul_one]

/-- Exact simplified formula for the unit-time support width `2 * zkbRadius m 1 1`. -/
theorem two_mul_zkbRadius_one_one {m : ℝ} (hm : 0 < m) :
    2 * zkbRadius m 1 1 =
      2 ^ ((m + 1) / (m + 2)) * (m + 1) ^ (1 / (m + 2)) /
        (zkbConstD m ^ (m / (m + 2)) * zkbRho m ^ (1 / 2 : ℝ)) := by
  rw [zkbRadius_def, Real.one_rpow, Real.one_rpow, one_mul, mul_one]
  have hm2 : (m + 2 : ℝ) ≠ 0 := by linarith
  have h2pow : (2 : ℝ) / (2 : ℝ) ^ (1 / (m + 2)) = (2 : ℝ) ^ ((m + 1) / (m + 2)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg two_pos.le]
    conv_lhs => lhs; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add two_pos]; congr 1; field_simp; ring
  have h2ne : (2 : ℝ) ^ (1 / (m + 2)) ≠ 0 := by positivity
  rw [← h2pow]; ring

end Constants

/-! ### 2. 1D ZKB Profile, Mass Conservation, and Beta Identification -/

section Profile

/-- One-dimensional ZKB (Barenblatt) source-type profile `Û(x, t; θ)` for the porous medium
equation `u_t = (1 / 2) (u^(m + 1))_{xx}`, extended by `0` for `t ≤ 0`. -/
def zkbProfile (m θ x t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else
    t ^ (-(1 / (m + 2))) *
      (max 0 ((√2 * θ / (zkbConstD m * √(m + 1))) ^ (2 * m / (m + 2)) -
        2 * zkbRho m * x ^ 2 / ((m + 1) * t ^ (2 / (m + 2))))) ^ (1 / m)

theorem zkbProfile_def (m θ x t : ℝ) :
    zkbProfile m θ x t = if t ≤ 0 then 0 else
      t ^ (-(1 / (m + 2))) *
        (max 0 ((√2 * θ / (zkbConstD m * √(m + 1))) ^ (2 * m / (m + 2)) -
          2 * zkbRho m * x ^ 2 / ((m + 1) * t ^ (2 / (m + 2))))) ^ (1 / m) := rfl

/-- Evaluation of `zkbProfile` for `t > 0`. -/
theorem zkbProfile_of_pos (m θ x : ℝ) {t : ℝ} (ht : 0 < t) :
    zkbProfile m θ x t = t ^ (-(1 / (m + 2))) *
      (max 0 ((√2 * θ / (zkbConstD m * √(m + 1))) ^ (2 * m / (m + 2)) -
        2 * zkbRho m * x ^ 2 / ((m + 1) * t ^ (2 / (m + 2))))) ^ (1 / m) := by
  simp [zkbProfile_def, ht.not_ge]

/-- Evaluation of `zkbProfile` for `t ≤ 0`. -/
@[simp]
theorem zkbProfile_of_nonpos (m θ x : ℝ) {t : ℝ} (ht : t ≤ 0) :
    zkbProfile m θ x t = 0 := by
  simp [zkbProfile_def, ht]

/-- Nonnegativity of `zkbProfile`. -/
theorem zkbProfile_nonneg (m θ x t : ℝ) : 0 ≤ zkbProfile m θ x t := by
  rw [zkbProfile_def]
  split_ifs with ht
  · exact le_rfl
  · exact mul_nonneg (Real.rpow_nonneg (not_le.mp ht).le _) (Real.rpow_nonneg (le_max_left _ _) _)

/-- Spatial symmetry `Û(-x, t; θ) = Û(x, t; θ)`. -/
@[simp]
theorem zkbProfile_even (m θ x t : ℝ) : zkbProfile m θ (-x) t = zkbProfile m θ x t := by
  simp only [zkbProfile_def, neg_sq]

private noncomputable def zkbAmp (m θ : ℝ) : ℝ :=
  (√2 * θ / (zkbConstD m * √(m + 1))) ^ (2 * m / (m + 2))

private lemma zkbAmp_pos {m θ : ℝ} (hm : 0 < m) (hθ : 0 < θ) : 0 < zkbAmp m θ := by
  have hD := zkbConstD_pos hm
  rw [zkbAmp]; positivity

private lemma zkbAmp_eq_mul_sq_radius {m θ : ℝ} (hm : 0 < m) (hθ : 0 < θ) :
    zkbAmp m θ = (2 * zkbRho m / (m + 1)) * (zkbRadius m θ 1) ^ 2 := by
  have hρ := zkbRho_pos hm; have hD := zkbConstD_pos hm
  have hm1 : 0 < m + 1 := by linarith
  have hm2 : 0 < m + 2 := by linarith
  have sq_rw (a p : ℝ) (ha : 0 ≤ a) : (a ^ p) ^ (2 : ℕ) = a ^ (2 * p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha, Nat.cast_ofNat, mul_comm]
  have hsqR : (zkbRadius m θ 1) ^ 2 =
      θ ^ (2 * m / (m + 2)) * (m + 1) ^ (2 / (m + 2)) /
        (2 ^ (2 / (m + 2)) * zkbRho m * zkbConstD m ^ (2 * m / (m + 2))) := by
    rw [zkbRadius_def, Real.one_rpow, mul_one, div_pow, mul_pow, mul_pow, mul_pow,
      sq_rw _ _ hθ.le, sq_rw _ _ hm1.le, sq_rw _ _ zero_le_two,
      sq_rw _ _ hD.le, sq_rw _ _ hρ.le, show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    rw [show (2 : ℝ) * (m / (m + 2)) = 2 * m / (m + 2) by ring,
      show (2 : ℝ) * (1 / (m + 2)) = 2 / (m + 2) by ring, mul_assoc]
  have hamp : zkbAmp m θ = (2 ^ (m / (m + 2)) * θ ^ (2 * m / (m + 2))) /
      (zkbConstD m ^ (2 * m / (m + 2)) * (m + 1) ^ (m / (m + 2))) := by
    rw [zkbAmp, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hθ.le, Real.mul_rpow hD.le (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hm1.le]
    congr 2 <;> ring_nf
  rw [hsqR, hamp]; symm
  have h2 : (2 : ℝ) / 2 ^ (2 / (m + 2)) = 2 ^ (m / (m + 2)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
    conv_lhs => lhs; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add two_pos]; congr 1; field_simp; ring
  have hm1p : (m + 1) ^ (2 / (m + 2)) / (m + 1) = (m + 1) ^ (-(m / (m + 2))) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hm1]; congr 1; field_simp; ring
  calc
    (2 * zkbRho m / (m + 1)) * (θ ^ (2 * m / (m + 2)) * (m + 1) ^ (2 / (m + 2)) /
        (2 ^ (2 / (m + 2)) * zkbRho m * zkbConstD m ^ (2 * m / (m + 2))))
      = ((2 / 2 ^ (2 / (m + 2))) * θ ^ (2 * m / (m + 2))) *
          ((m + 1) ^ (2 / (m + 2)) / (m + 1)) / zkbConstD m ^ (2 * m / (m + 2)) := by
        field_simp
    _ = (2 ^ (m / (m + 2)) * θ ^ (2 * m / (m + 2))) /
          (zkbConstD m ^ (2 * m / (m + 2)) * (m + 1) ^ (m / (m + 2))) := by
        rw [h2, hm1p, Real.rpow_neg hm1.le]; ring

private lemma zkbProfile_eq_scaled {m θ x t : ℝ} (hm : 0 < m) (hθ : 0 < θ) (ht : 0 < t) :
    zkbProfile m θ x t = t ^ (-(1 / (m + 2))) * (zkbAmp m θ) ^ (1 / m) *
      (max 0 (1 - (x / zkbRadius m θ t) ^ 2)) ^ (1 / m) := by
  have hA := zkbAmp_pos hm hθ
  have hR1 := zkbRadius_pos hm hθ one_pos
  have hRt := zkbRadius_pos hm hθ ht
  have hquad : 2 * zkbRho m * x ^ 2 / ((m + 1) * t ^ (2 / (m + 2))) =
      zkbAmp m θ * (x / zkbRadius m θ t) ^ 2 := by
    rw [zkbAmp_eq_mul_sq_radius hm hθ, zkbRadius_eq_mul_rpow m θ t, div_pow, mul_pow,
      ← Real.rpow_natCast (t ^ (1 / (m + 2))) 2, ← Real.rpow_mul ht.le,
      show (1 / (m + 2)) * (2 : ℕ) = 2 / (m + 2) by push_cast; ring]
    field_simp
  rw [zkbProfile_of_pos m θ x ht, ← zkbAmp, hquad, ← mul_one_sub,
    show max 0 (zkbAmp m θ * (1 - (x / zkbRadius m θ t) ^ 2)) =
      zkbAmp m θ * max 0 (1 - (x / zkbRadius m θ t) ^ 2) by
      rw [mul_max_of_nonneg _ _ hA.le, mul_zero],
    Real.mul_rpow hA.le (le_max_left _ _), mul_assoc]

private lemma zkbAmp_rpow_mul_radius {m θ : ℝ} (hm : 0 < m) (hθ : 0 < θ) :
    zkbAmp m θ ^ (1 / m) * zkbRadius m θ 1 = θ / beta (1 / 2) ((m + 1) / m) := by
  have hρ := zkbRho_pos hm; have hD := zkbConstD_pos hm
  have hm1 : 0 < m + 1 := by linarith
  have hm2 : (m + 2 : ℝ) ≠ 0 := by linarith
  rw [zkbAmp, ← Real.rpow_mul (by positivity),
    show 2 * m / (m + 2) * (1 / m) = 2 / (m + 2) by field_simp,
    zkbRadius_def, Real.one_rpow, mul_one,
    Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hθ.le,
    Real.mul_rpow hD.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hm1.le,
    show (1 / 2 : ℝ) * (2 / (m + 2)) = 1 / (m + 2) by ring]
  have hθp : θ ^ (2 / (m + 2)) * θ ^ (m / (m + 2)) = θ := by
    rw [← Real.rpow_add hθ, show 2 / (m + 2) + m / (m + 2) = 1 by field_simp; ring, Real.rpow_one]
  have hDp : zkbConstD m ^ (2 / (m + 2)) * zkbConstD m ^ (m / (m + 2)) = zkbConstD m := by
    rw [← Real.rpow_add hD, show 2 / (m + 2) + m / (m + 2) = 1 by field_simp; ring, Real.rpow_one]
  calc
    (2 : ℝ) ^ (1 / (m + 2)) * θ ^ (2 / (m + 2)) /
        (zkbConstD m ^ (2 / (m + 2)) * (m + 1) ^ (1 / (m + 2))) *
        (θ ^ (m / (m + 2)) * (m + 1) ^ (1 / (m + 2)) /
          (2 ^ (1 / (m + 2)) * zkbRho m ^ (1 / 2 : ℝ) * zkbConstD m ^ (m / (m + 2))))
      = (θ ^ (2 / (m + 2)) * θ ^ (m / (m + 2))) * (zkbRho m ^ (1 / 2 : ℝ))⁻¹ /
          (zkbConstD m ^ (2 / (m + 2)) * zkbConstD m ^ (m / (m + 2))) := by field_simp
    _ = θ * zkbRho m ^ (-(1 / 2 : ℝ)) / zkbConstD m := by
        rw [hθp, hDp, Real.rpow_neg hρ.le]
    _ = θ / beta (1 / 2) ((m + 1) / m) := by
        rw [zkbConstD_def]
        field_simp [(Real.rpow_pos_of_pos hρ _).ne',
          (beta_pos (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < (m + 1) / m)).ne']

/-- Characterization of the zero set of `zkbProfile`: `Û(x, t; θ) = 0 ↔ |x| ≥ Π^θ(t)`. -/
theorem zkbProfile_eq_zero_iff {m θ x t : ℝ} (hm : 0 < m) (hθ : 0 < θ) (ht : 0 < t) :
    zkbRadius m θ t ≤ |x| ↔ zkbProfile m θ x t = 0 := by
  have hRt := zkbRadius_pos hm hθ ht
  have hc : 0 < t ^ (-(1 / (m + 2))) * zkbAmp m θ ^ (1 / m) :=
    mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos (zkbAmp_pos hm hθ) _)
  rw [zkbProfile_eq_scaled hm hθ ht, mul_eq_zero, or_iff_right hc.ne',
    Real.rpow_eq_zero (le_max_left _ _) (one_div_ne_zero hm.ne'), max_eq_left_iff, sub_nonpos,
    ← sq_abs (x / zkbRadius m θ t), one_le_sq_iff_one_le_abs, abs_abs, abs_div,
    abs_of_pos hRt, one_le_div hRt]

/-- Characterization of the open support of `zkbProfile`: `Û(x, t; θ) > 0 ↔ |x| < Π^θ(t)`. -/
theorem zkbProfile_pos_iff {m θ x t : ℝ} (hm : 0 < m) (hθ : 0 < θ) (ht : 0 < t) :
    |x| < zkbRadius m θ t ↔ 0 < zkbProfile m θ x t := by
  rw [← not_le, zkbProfile_eq_zero_iff hm hθ ht]
  exact ⟨fun hne ↦ lt_of_le_of_ne (zkbProfile_nonneg m θ x t) (Ne.symm hne), ne_of_gt⟩

/-- Joint continuity of `zkbProfile m θ` on `ℝ × (0, ∞)`. -/
theorem continuousOn_zkbProfile {m θ : ℝ} (hm : 0 < m) :
    ContinuousOn (fun p : ℝ × ℝ ↦ zkbProfile m θ p.1 p.2) (Set.univ ×ˢ Set.Ioi 0) := by
  refine ContinuousOn.congr ?_ fun p hp ↦ zkbProfile_of_pos m θ p.1 hp.2
  refine ((continuousOn_snd (s := Set.univ ×ˢ Set.Ioi 0)).rpow_const
      fun p hp ↦ Or.inl hp.2.ne').mul
    ((ContinuousOn.sup continuousOn_const (continuousOn_const.sub ?_)).rpow_const
      fun _ _ ↦ Or.inr (one_div_pos.mpr hm).le)
  refine (continuousOn_const.mul (continuousOn_fst.pow 2)).div
    (continuousOn_const.mul ((continuousOn_snd (s := Set.univ ×ˢ Set.Ioi 0)).rpow_const
      fun p hp ↦ Or.inl hp.2.ne')) ?_
  exact fun p hp ↦ mul_ne_zero (by linarith) (Real.rpow_pos_of_pos hp.2 _).ne'

/-- Spatial peak bound: `zkbProfile m θ x t ≤ zkbProfile m θ 0 t` for `m > 0`, `t > 0`. -/
theorem zkbProfile_le_at_zero {m θ x t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    zkbProfile m θ x t ≤ zkbProfile m θ 0 t := by
  rw [zkbProfile_of_pos m θ x ht, zkbProfile_of_pos m θ 0 ht]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_left _ _) ?_
    (one_div_pos.mpr hm).le) (Real.rpow_nonneg ht.le _)
  rw [zero_pow two_ne_zero, mul_zero, zero_div, sub_zero]
  have hnonneg : 0 ≤ 2 * zkbRho m * x ^ 2 / ((m + 1) * t ^ (2 / (m + 2))) :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (zkbRho_pos hm).le) (sq_nonneg x))
      (mul_nonneg (by linarith) (Real.rpow_nonneg ht.le _))
  exact max_le (le_max_left _ _) (by linarith [le_max_right (0 : ℝ) ((√2 * θ /
    (zkbConstD m * √(m + 1))) ^ (2 * m / (m + 2)))])

/-- Uniform upper bound on `ℝ × [ε, ∞)` for `ε > 0`:
`zkbProfile m θ x t ≤ zkbProfile m θ 0 ε`. -/
theorem zkbProfile_le_zero_of_le {m θ x ε t : ℝ} (hm : 0 < m) (hε : 0 < ε) (ht : ε ≤ t) :
    zkbProfile m θ x t ≤ zkbProfile m θ 0 ε := by
  have ht0 : 0 < t := lt_of_lt_of_le hε ht
  refine (zkbProfile_le_at_zero hm ht0).trans ?_
  rw [zkbProfile_of_pos m θ 0 ht0, zkbProfile_of_pos m θ 0 hε]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    sub_zero]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_max_left _ _) _)
  rw [Real.rpow_neg ht0.le, Real.rpow_neg hε.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hε _)
    (Real.rpow_le_rpow hε.le ht (one_div_pos.mpr (by linarith)).le)

/-- Uniform `L^∞(ℝ × [ε, ∞))` bound for `zkbProfile m θ` whenever `m > 0`, `ε > 0`. -/
theorem zkbProfile_bounded_Ici {m θ ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ x, ∀ t ∈ Set.Ici ε, |zkbProfile m θ x t| ≤ C :=
  ⟨zkbProfile m θ 0 ε, zkbProfile_nonneg m θ 0 ε, fun x t ht ↦ by
    rw [abs_of_nonneg (zkbProfile_nonneg m θ x t)]; exact zkbProfile_le_zero_of_le hm hε ht⟩

private lemma hasCompactSupport_zkbProfile_mul {m θ s : ℝ} (hm : 0 < m) (hθ : 0 < θ) (hs : 0 < s)
    (g : ℝ → ℝ) : HasCompactSupport (fun x ↦ zkbProfile m θ x s * g x) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -zkbRadius m θ s) (b := zkbRadius m θ s)) fun x hx ↦ ?_
  by_contra hnot
  exact (Function.mem_support.mp hx) (by
    rw [(zkbProfile_eq_zero_iff hm hθ hs).mp (le_of_not_gt fun hlt ↦
      hnot (abs_lt.mp hlt |> fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩)), zero_mul])

private lemma integrable_zkbProfile_mul {m θ s : ℝ} (hm : 0 < m) (hθ : 0 < θ) (hs : 0 < s)
    {g : ℝ → ℝ} (hg : Continuous g) : Integrable (fun x ↦ zkbProfile m θ x s * g x) :=
  (((continuousOn_zkbProfile hm).comp_continuous (continuous_id.prodMk continuous_const)
    fun _ ↦ ⟨mem_univ _, hs⟩).mul hg).integrable_of_hasCompactSupport
    (hasCompactSupport_zkbProfile_mul hm hθ hs g)

/-- Integrability of `x ↦ zkbProfile m θ x t` on `ℝ` for `m > 0`, `θ > 0`, `t > 0`. -/
theorem integrable_zkbProfile {m θ t : ℝ} (hm : 0 < m) (hθ : 0 < θ) (ht : 0 < t) :
    Integrable (fun x : ℝ ↦ zkbProfile m θ x t) := by
  simpa only [mul_one] using integrable_zkbProfile_mul hm hθ ht (continuous_const (y := (1 : ℝ)))

/-- **Total mass conservation**: `∫ x, Û(x, t; θ) dx = θ` for all `m > 0`, `θ > 0`, `t > 0`. -/
theorem integral_zkbProfile {m θ t : ℝ} (hm : 0 < m) (hθ : 0 < θ) (ht : 0 < t) :
    ∫ x : ℝ, zkbProfile m θ x t = θ := by
  have hR := zkbRadius_pos hm hθ ht
  rw [show (fun x : ℝ ↦ zkbProfile m θ x t) = fun x ↦
      t ^ (-(1 / (m + 2))) * zkbAmp m θ ^ (1 / m) *
        (max 0 (1 - (x / zkbRadius m θ t) ^ 2)) ^ (1 / m) from
      funext fun x ↦ zkbProfile_eq_scaled hm hθ ht, integral_const_mul]
  have hcv := Measure.integral_comp_inv_mul_left
    (fun u : ℝ ↦ max 0 (1 - u ^ 2) ^ (1 / m)) (zkbRadius m θ t)
  simp only [abs_of_pos hR, smul_eq_mul] at hcv
  have hcv' : ∫ x : ℝ, max 0 (1 - (x / zkbRadius m θ t) ^ 2) ^ (1 / m) =
      zkbRadius m θ t * ∫ u : ℝ, max 0 (1 - u ^ 2) ^ (1 / m) := by
    simpa [div_eq_mul_inv, mul_comm _ (zkbRadius m θ t)⁻¹] using hcv
  have hIoo : ∫ u : ℝ, max 0 (1 - u ^ 2) ^ (1 / m) = beta (1 / 2) ((m + 1) / m) := by
    have hzero : ∀ u ∉ Ioo (-1 : ℝ) 1, max 0 (1 - u ^ 2) ^ (1 / m) = 0 := fun u hu ↦ by
      have hsq : 1 ≤ u ^ 2 := by
        rcases not_and_or.mp hu with h | h <;> nlinarith [not_lt.mp h]
      rw [max_eq_left (sub_nonpos.mpr hsq), Real.zero_rpow (one_div_ne_zero hm.ne')]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [max_eq_right (sub_nonneg.mpr (by nlinarith [hu.1, hu.2] : u ^ 2 ≤ 1))],
      show (fun u : ℝ ↦ (1 - u ^ 2) ^ (1 / m)) = fun u ↦ (1 - u ^ 2) ^ ((m + 1) / m - 1) by
        ext u; congr 1; field_simp; ring,
      TauCeti.integral_Ioo_one_sub_sq_rpow (by positivity)]
  rw [hcv', hIoo, zkbRadius_eq_mul_rpow m θ t]
  have htpow : t ^ (-(1 / (m + 2))) * t ^ (1 / (m + 2)) = 1 := by
    rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  calc
    t ^ (-(1 / (m + 2))) * zkbAmp m θ ^ (1 / m) *
        (zkbRadius m θ 1 * t ^ (1 / (m + 2)) * beta (1 / 2) ((m + 1) / m))
      = (t ^ (-(1 / (m + 2))) * t ^ (1 / (m + 2))) *
          ((zkbAmp m θ ^ (1 / m) * zkbRadius m θ 1) * beta (1 / 2) ((m + 1) / m)) := by ring
    _ = θ := by
        rw [htpow, one_mul, zkbAmp_rpow_mul_radius hm hθ,
          div_mul_cancel₀ _ (beta_pos (by norm_num) (by positivity)).ne']

/-- Pointwise identification of `zkbProfile m 1 · 1` with an affine-rescaled symmetric Beta PDF. -/
theorem zkbProfile_one_one_eq_betaPDFReal {m y : ℝ} (hm : 0 < m) :
    zkbProfile m 1 y 1 = (1 / (2 * zkbRadius m 1 1)) *
      betaPDFReal ((m + 1) / m) ((m + 1) / m) (y / (2 * zkbRadius m 1 1) + 1 / 2) := by
  have hR := zkbRadius_pos hm one_pos one_pos
  have ha : (0 : ℝ) < (m + 1) / m := by positivity
  have hdup := beta_one_half_left_eq_two_rpow_mul_beta_self ((m + 1) / m)
  have h2pow : (2 : ℝ) ^ (2 * ((m + 1) / m) - 1) = 2 * (4 : ℝ) ^ (1 / m) := by
    have h4 : (4 : ℝ) ^ (1 / m) = (2 : ℝ) ^ (2 / m) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul zero_le_two]; congr 1; ring
    rw [h4, ← Real.rpow_one_add' zero_le_two (by positivity)]; congr 1; field_simp; ring
  rw [h2pow] at hdup
  rw [zkbProfile_eq_scaled hm one_pos one_pos, Real.one_rpow, one_mul]
  let b := y / (2 * zkbRadius m 1 1) + 1 / 2
  have hb_eq : 1 - (y / zkbRadius m 1 1) ^ 2 = 4 * (b * (1 - b)) := by dsimp [b]; field_simp; ring
  by_cases hb : 0 < b ∧ b < 1
  · have hpos : 0 < b * (1 - b) := mul_pos hb.1 (sub_pos.mpr hb.2)
    rw [betaPDFReal, ite_eq_left hb, hb_eq, max_eq_right (mul_nonneg (by norm_num) hpos.le),
      Real.mul_rpow (by norm_num) hpos.le, Real.mul_rpow hb.1.le (sub_nonneg.mpr hb.2.le),
      show (m + 1) / m - 1 = 1 / m by field_simp; ring]
    have hcoeff : zkbAmp m 1 ^ (1 / m) * (4 : ℝ) ^ (1 / m) =
        (1 / (2 * zkbRadius m 1 1)) * (1 / beta ((m + 1) / m) ((m + 1) / m)) := by
      have hAR := zkbAmp_rpow_mul_radius hm one_pos
      rw [hdup] at hAR
      have hba : beta ((m + 1) / m) ((m + 1) / m) ≠ 0 := (beta_pos ha ha).ne'
      field_simp [hR.ne', hba] at hAR ⊢; linarith
    calc zkbAmp m 1 ^ (1 / m) * ((4 : ℝ) ^ (1 / m) * (b ^ (1 / m) * (1 - b) ^ (1 / m)))
        = (zkbAmp m 1 ^ (1 / m) * (4 : ℝ) ^ (1 / m)) * (b ^ (1 / m) * (1 - b) ^ (1 / m)) := by ring
      _ = _ := by rw [hcoeff]; ring
  · have hle : b * (1 - b) ≤ 0 := by
      rcases not_and_or.mp hb with h | h
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by linarith)
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [not_lt.mp h]) (by linarith [not_lt.mp h])
    rw [betaPDFReal, ite_eq_right hb, mul_zero, hb_eq,
      max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hle),
      Real.zero_rpow (one_div_ne_zero hm.ne'), mul_zero]

/-- **Affine Beta Identification (`e.goalpdf`)**: the CDF of `zkbProfile m 1 · 1` equals the CDF
of `betaMeasure ((m + 1) / m) ((m + 1) / m)` evaluated at `x / (2 * zkbRadius m 1 1) + 1 / 2`. -/
theorem setIntegral_Iic_zkbProfile_one_one {m : ℝ} (hm : 0 < m) (x : ℝ) :
    ∫ y in Iic x, zkbProfile m 1 y 1 =
      cdf (betaMeasure ((m + 1) / m) ((m + 1) / m)) (x / (2 * zkbRadius m 1 1) + 1 / 2) := by
  have ha : (0 : ℝ) < (m + 1) / m := by positivity
  have hp : IsProbabilityMeasure (betaMeasure ((m + 1) / m) ((m + 1) / m)) :=
    isProbabilityMeasureBeta ha ha
  have h2R : (0 : ℝ) < 2 * zkbRadius m 1 1 := mul_pos two_pos (zkbRadius_pos hm one_pos one_pos)
  let c := 2 * zkbRadius m 1 1
  let g : ℝ → ℝ := (Iic (x / c + 1 / 2)).indicator
    (fun b ↦ (1 / c) * betaPDFReal ((m + 1) / m) ((m + 1) / m) b)
  have h1 : ∫ y in Iic x, zkbProfile m 1 y 1 = ∫ y : ℝ, g (y / c + 1 / 2) := by
    rw [← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [g]
    by_cases hy : y ≤ x
    · rw [indicator_of_mem hy, indicator_of_mem (show y / c + 1 / 2 ≤ x / c + 1 / 2 by gcongr),
        zkbProfile_one_one_eq_betaPDFReal hm]
    · have hy' : ¬ (y / c + 1 / 2 ≤ x / c + 1 / 2) := fun hle ↦
        hy ((div_le_div_iff_of_pos_right h2R).mp (by linarith))
      rw [indicator_of_notMem hy, indicator_of_notMem hy']
  have hadd : ∫ y : ℝ, g (y / c + 1 / 2) = ∫ y : ℝ, g (y / c) := by
    have hshift :=
      integral_add_right_eq_self (μ := volume) (fun y : ℝ ↦ g (y / c)) (c * (1 / 2))
    refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans hshift
    rw [add_div, mul_div_cancel_left₀ _ h2R.ne']
  have hcv := Measure.integral_comp_inv_mul_left g c
  simp only [smul_eq_mul] at hcv
  rw [h1, hadd, show (fun y : ℝ ↦ g (y / c)) = fun y ↦ g (c⁻¹ * y) by ext y; ring_nf, hcv,
    abs_of_pos h2R]
  simp only [g, integral_indicator measurableSet_Iic, integral_const_mul]
  rw [← mul_assoc, mul_one_div_cancel h2R.ne', one_mul,
    cdf_eq_real, betaMeasure, measureReal_def, withDensity_apply _ measurableSet_Iic]
  simp only [betaPDF]
  exact integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (TauCeti.Probability.betaPDFReal_nonneg ha ha))
    (measurable_betaPDFReal ((m + 1) / m) ((m + 1) / m)).aestronglyMeasurable

/-- Pushforward Beta distribution identity: the affine pushforward of
`betaMeasure ((m + 1) / m) ((m + 1) / m)` under `b ↦ (2 * zkbRadius m 1 1) * (b - 1 / 2)` has
CDF `x ↦ ∫ y in Iic x, zkbProfile m 1 y 1`. -/
theorem cdf_map_betaMeasure_zkbProfile {m : ℝ} (hm : 0 < m) (x : ℝ) :
    cdf ((betaMeasure ((m + 1) / m) ((m + 1) / m)).map
        (fun b ↦ (2 * zkbRadius m 1 1) * (b - 1 / 2))) x =
      ∫ y in Iic x, zkbProfile m 1 y 1 := by
  have ha : (0 : ℝ) < (m + 1) / m := by positivity
  have hp : IsProbabilityMeasure (betaMeasure ((m + 1) / m) ((m + 1) / m)) :=
    isProbabilityMeasureBeta ha ha
  have h2R : (0 : ℝ) < 2 * zkbRadius m 1 1 := mul_pos two_pos (zkbRadius_pos hm one_pos one_pos)
  rw [Measure.cdf_map _ _ (by fun_prop), setIntegral_Iic_zkbProfile_one_one hm x, cdf_eq_real]
  congr 1; ext b; simp only [mem_preimage, mem_Iic]
  constructor
  · intro hb; have h1 := (div_le_div_iff_of_pos_right h2R).mpr hb
    rw [mul_div_cancel_left₀ _ h2R.ne'] at h1; linarith
  · intro hb; exact (le_div_iff₀' h2R).mp (by linarith)

end Profile

/-! ### 3. Classical PDE, `L¹` Continuity, and Distributional Verification -/

section PDE

private noncomputable def zkbW (m θ x t : ℝ) : ℝ :=
  zkbAmp m θ - 2 * zkbRho m * x ^ 2 / ((m + 1) * t ^ (2 / (m + 2)))

private lemma zkbW_pos {m θ x t : ℝ} (hm : 0 < m) (hθ : 0 < θ) (ht : 0 < t)
    (hx : |x| < zkbRadius m θ t) : 0 < zkbW m θ x t := by
  have hR1 := zkbRadius_pos hm hθ one_pos
  have hRt := zkbRadius_pos hm hθ ht
  have hA := zkbAmp_pos hm hθ
  have hR : zkbRadius m θ t = zkbRadius m θ 1 * t ^ (1 / (m + 2)) := zkbRadius_eq_mul_rpow m θ t
  have hquad : 2 * zkbRho m * x ^ 2 / ((m + 1) * t ^ (2 / (m + 2))) =
      zkbAmp m θ * (x / zkbRadius m θ t) ^ 2 := by
    rw [zkbAmp_eq_mul_sq_radius hm hθ, hR, div_pow, mul_pow,
      ← Real.rpow_natCast (t ^ (1 / (m + 2))) 2, ← Real.rpow_mul ht.le,
      show (1 / (m + 2)) * (2 : ℕ) = 2 / (m + 2) by push_cast; ring]
    field_simp
  rw [zkbW, hquad, ← mul_one_sub]
  have hlt : (x / zkbRadius m θ t) ^ 2 < 1 := by
    rw [← sq_abs, abs_div, abs_of_pos hRt]
    have h1 : |x| / zkbRadius m θ t < 1 := (div_lt_one hRt).mpr hx
    nlinarith [div_nonneg (abs_nonneg x) hRt.le]
  exact mul_pos hA (sub_pos.mpr hlt)

private lemma zkbProfile_eq_of_pos_W {m θ x t : ℝ} (ht : 0 < t) :
    zkbProfile m θ x t = t ^ (-(1 / (m + 2))) * (max 0 (zkbW m θ x t)) ^ (1 / m) := by
  rw [zkbProfile_of_pos m θ x ht, zkbW, zkbAmp]

private lemma zkbProfile_eventuallyEq_of_mem {m θ x t : ℝ} (hm : 0 < m) (hθ : 0 < θ) (ht : 0 < t)
    (hx : |x| < zkbRadius m θ t) :
    (∀ᶠ s in 𝓝 t, zkbProfile m θ x s = s ^ (-(1 / (m + 2))) * (zkbW m θ x s) ^ (1 / m)) ∧
      (∀ᶠ y in 𝓝 x, zkbProfile m θ y t = t ^ (-(1 / (m + 2))) * (zkbW m θ y t) ^ (1 / m)) := by
  have hW : 0 < zkbW m θ x t := zkbW_pos hm hθ ht hx
  have ht_ev : ∀ᶠ s in 𝓝 t, 0 < s ∧ 0 < zkbW m θ x s := by
    refine Filter.Eventually.and (Ioi_mem_nhds ht) ?_
    have hc : ContinuousAt (fun s ↦ zkbW m θ x s) t := by
      refine continuousAt_const.sub (continuousAt_const.div ?_ ?_)
      · exact continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl ht.ne'))
      · exact mul_ne_zero (by linarith) (Real.rpow_pos_of_pos ht _).ne'
    exact hc (Ioi_mem_nhds hW)
  have hx_ev : ∀ᶠ y in 𝓝 x, 0 < zkbW m θ y t := by
    have hc : ContinuousAt (fun y ↦ zkbW m θ y t) x :=
      continuousAt_const.sub ((continuousAt_const.mul (continuous_pow 2).continuousAt).div_const _)
    exact hc (Ioi_mem_nhds hW)
  refine ⟨ht_ev.mono fun s ⟨hs, hsW⟩ ↦ ?_, hx_ev.mono fun y hyW ↦ ?_⟩
  · rw [zkbProfile_eq_of_pos_W hs, max_eq_right hsW.le]
  · rw [zkbProfile_eq_of_pos_W ht, max_eq_right hyW.le]

private lemma hasDerivAt_zkbW_time {m θ x t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    HasDerivAt (fun s ↦ zkbW m θ x s)
      ((2 / (m + 2)) * (2 * zkbRho m / (m + 1)) * x ^ 2 * t ^ (-(2 / (m + 2)) - 1)) t := by
  have hpow : HasDerivAt (fun s ↦ s ^ (-(2 / (m + 2))))
      (-(2 / (m + 2)) * t ^ (-(2 / (m + 2)) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have heq : (fun s ↦ zkbW m θ x s) =ᶠ[𝓝 t]
      fun s ↦ zkbAmp m θ - (2 * zkbRho m / (m + 1)) * x ^ 2 * s ^ (-(2 / (m + 2))) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    rw [zkbW, Real.rpow_neg hs0.le]
    have hsp : s ^ (2 / (m + 2)) ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
    have hm1 : (m + 1 : ℝ) ≠ 0 := by linarith
    field_simp
  refine (((hasDerivAt_const t (zkbAmp m θ)).sub
    (hpow.const_mul ((2 * zkbRho m / (m + 1)) * x ^ 2))).congr_deriv ?_).congr_of_eventuallyEq heq
  ring

private lemma hasDerivAt_zkbW_space {m θ x t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y ↦ zkbW m θ y t)
      (-2 * (2 * zkbRho m / (m + 1)) * x * t ^ (-(2 / (m + 2)))) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have heq : (fun y ↦ zkbW m θ y t) =
      fun y ↦ zkbAmp m θ - (2 * zkbRho m / ((m + 1) * t ^ (2 / (m + 2)))) * y ^ 2 := by
    ext y; rw [zkbW]; ring
  rw [heq]
  refine ((hasDerivAt_const x (zkbAmp m θ)).sub
    (hsq.const_mul (2 * zkbRho m / ((m + 1) * t ^ (2 / (m + 2)))))).congr_deriv ?_
  rw [Real.rpow_neg ht.le]; field_simp; ring

/-- Time differentiability of `zkbProfile m θ x` on `{0 < t ∧ |x| < Π^θ(t)}`. -/
theorem differentiableAt_zkbProfile_time {m θ x t : ℝ} (hm : 0 < m) (hθ : 0 < θ) (ht : 0 < t)
    (hx : |x| < zkbRadius m θ t) : DifferentiableAt ℝ (fun s ↦ zkbProfile m θ x s) t := by
  have hW := zkbW_pos hm hθ ht hx
  have htpow := Real.hasDerivAt_rpow_const (p := -(1 / (m + 2))) (Or.inl ht.ne')
  have hWpow := (Real.hasDerivAt_rpow_const (p := 1 / m) (Or.inl hW.ne')).comp t
    (hasDerivAt_zkbW_time hm ht)
  exact (htpow.mul hWpow).congr_of_eventuallyEq
    (zkbProfile_eventuallyEq_of_mem hm hθ ht hx).1 |>.differentiableAt

/-- Spatial differentiability of `zkbProfile m θ · t` on `{0 < t ∧ |x| < Π^θ(t)}`. -/
theorem differentiableAt_zkbProfile_space {m θ x t : ℝ} (hm : 0 < m) (hθ : 0 < θ) (ht : 0 < t)
    (hx : |x| < zkbRadius m θ t) : DifferentiableAt ℝ (fun y ↦ zkbProfile m θ y t) x := by
  have hW := zkbW_pos hm hθ ht hx
  have hWpow := (Real.hasDerivAt_rpow_const (p := 1 / m) (Or.inl hW.ne')).comp x
    (hasDerivAt_zkbW_space ht)
  exact (hWpow.const_mul (t ^ (-(1 / (m + 2))))).congr_of_eventuallyEq
    (zkbProfile_eventuallyEq_of_mem hm hθ ht hx).2 |>.differentiableAt

private lemma hasDerivAt_max_zero_rpow {p : ℝ} (hp : 1 < p) (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ max 0 z ^ p) (p * max 0 y ^ (p - 1)) y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [max_eq_left hy.le, Real.zero_rpow (by linarith), mul_zero]
    refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hy] with z hz
    rw [max_eq_left hz.le, Real.zero_rpow (by linarith)]
  · rw [max_self, Real.zero_rpow (by linarith), mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
    have hc' : 0 < c ^ (1 / (p - 1)) := Real.rpow_pos_of_pos hc _
    filter_upwards [Metric.ball_mem_nhds 0 hc'] with h hh
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, zero_add,
      max_self, Real.zero_rpow (by linarith : p ≠ 0), sub_zero, smul_zero] at hh ⊢
    rcases le_or_gt h 0 with hh0 | hh0
    · rw [max_eq_left hh0, Real.zero_rpow (by linarith), abs_zero]; positivity
    · rw [max_eq_right hh0.le, abs_of_pos (Real.rpow_pos_of_pos hh0 _), abs_of_pos hh0]
      rw [abs_of_pos hh0] at hh
      have hp1 : 0 < p - 1 := sub_pos.mpr hp
      have h1 : h ^ (p - 1) ≤ c := by
        calc h ^ (p - 1) ≤ (c ^ (1 / (p - 1))) ^ (p - 1) :=
              Real.rpow_le_rpow hh0.le hh.le hp1.le
          _ = c := by rw [← Real.rpow_mul hc.le, one_div_mul_cancel hp1.ne', Real.rpow_one]
      calc h ^ p = h ^ (p - 1) * h := by rw [← Real.rpow_add_one hh0.ne', sub_add_cancel]
        _ ≤ c * h := mul_le_mul_of_nonneg_right h1 hh0.le
  · rw [max_eq_right hy.le]
    exact (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz ↦ by dsimp only; rw [max_eq_right hz.le])

/-- Global `C¹` spatial flux derivative: on all of `ℝ` (including the free boundary),
`∂_x ((1 / 2) Û(x, t; θ)^(m + 1)) = -(1 / ((m + 2) * t)) * x * Û(x, t; θ)`. -/
theorem hasDerivAt_zkbProfile_rpow_space {m θ x t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    HasDerivAt (fun y ↦ (1 / 2 : ℝ) * (zkbProfile m θ y t) ^ (m + 1))
      (-(1 / ((m + 2) * t)) * x * zkbProfile m θ x t) x := by
  have hm1 : 0 < m + 1 := by linarith
  have hm2 : 0 < m + 2 := by linarith
  have hpm : 1 < (m + 1) / m := by rw [one_lt_div hm]; linarith
  have heq : (fun y : ℝ ↦ (1 / 2 : ℝ) * (zkbProfile m θ y t) ^ (m + 1)) =
      fun y ↦ (1 / 2 : ℝ) * t ^ (-((m + 1) / (m + 2))) *
        (max 0 (zkbW m θ y t)) ^ ((m + 1) / m) := by
    ext y
    rw [zkbProfile_eq_of_pos_W ht, Real.mul_rpow (Real.rpow_nonneg ht.le _)
      (Real.rpow_nonneg (le_max_left _ _) _), ← Real.rpow_mul ht.le,
      ← Real.rpow_mul (le_max_left _ _), mul_assoc]
    congr 2
    · congr 1; ring
    · congr 1; field_simp
  rw [heq]
  have hcomp := (hasDerivAt_max_zero_rpow hpm (zkbW m θ x t)).comp x (hasDerivAt_zkbW_space ht)
  refine (hcomp.const_mul ((1 / 2 : ℝ) * t ^ (-((m + 1) / (m + 2))))).congr_deriv ?_
  rw [show (m + 1) / m - 1 = 1 / m by field_simp; ring, zkbProfile_eq_of_pos_W ht]
  have hB : 2 * zkbRho m / (m + 1) = m / ((m + 1) * (m + 2)) := by
    rw [zkbRho_def]; field_simp
  have htpow : t ^ (-((m + 1) / (m + 2))) * t ^ (-(2 / (m + 2))) = t⁻¹ * t ^ (-(1 / (m + 2))) := by
    rw [← Real.rpow_add ht, ← Real.rpow_neg_one, ← Real.rpow_add ht]
    congr 1; field_simp; ring
  rw [hB]
  calc
    1 / 2 * t ^ (-((m + 1) / (m + 2))) *
        ((m + 1) / m * max 0 (zkbW m θ x t) ^ (1 / m) *
          (-2 * (m / ((m + 1) * (m + 2))) * x * t ^ (-(2 / (m + 2))))) =
      -(1 / (m + 2)) * (t ^ (-((m + 1) / (m + 2))) * t ^ (-(2 / (m + 2)))) * x *
        max 0 (zkbW m θ x t) ^ (1 / m) := by field_simp
    _ = -(1 / ((m + 2) * t)) * x *
        (t ^ (-(1 / (m + 2))) * max 0 (zkbW m θ x t) ^ (1 / m)) := by
      rw [htpow]; field_simp

private lemma deriv_zkbProfile_rpow_eq {m θ t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    deriv (fun y ↦ (zkbProfile m θ y t) ^ (m + 1)) =
      fun y ↦ 2 * (-(1 / ((m + 2) * t)) * y * zkbProfile m θ y t) := by
  ext y
  have hd := (hasDerivAt_zkbProfile_rpow_space (θ := θ) hm ht (x := y)).deriv
  have hdiff : DifferentiableAt ℝ (fun z ↦ (zkbProfile m θ z t) ^ (m + 1)) y :=
    ((hasDerivAt_zkbProfile_rpow_space (θ := θ) hm ht (x := y)).const_mul 2).differentiableAt
      |>.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by ring)
  rw [deriv_const_mul (1 / 2 : ℝ) hdiff] at hd; linarith

/-- Second spatial differentiability of `Û(·, t; θ)^(m + 1)` on `{0 < t ∧ |x| < Π^θ(t)}`. -/
theorem differentiableAt_deriv_rpow_zkbProfile_space {m θ x t : ℝ} (hm : 0 < m) (hθ : 0 < θ)
    (ht : 0 < t) (hx : |x| < zkbRadius m θ t) :
    DifferentiableAt ℝ (deriv (fun y ↦ (zkbProfile m θ y t) ^ (m + 1))) x := by
  rw [deriv_zkbProfile_rpow_eq hm ht]
  exact (((differentiableAt_id.const_mul _).mul
    (differentiableAt_zkbProfile_space hm hθ ht hx)).const_mul 2)

/-- **Classical PDE (`l.barenblatt`)**: on the open support `{(x, t) | 0 < t ∧ |x| < Π^θ(t)}`,
`∂_t Û = (1 / 2) ∂_{xx}(Û^(m + 1))` pointwise for every `m > 0`. -/
theorem zkbProfile_pde {m θ x t : ℝ} (hm : 0 < m) (hθ : 0 < θ) (ht : 0 < t)
    (hx : |x| < zkbRadius m θ t) :
    deriv (fun s ↦ zkbProfile m θ x s) t =
      (1 / 2) * deriv (deriv (fun y ↦ (zkbProfile m θ y t) ^ (m + 1))) x := by
  have hW := zkbW_pos hm hθ ht hx
  have hm1 : (m + 1 : ℝ) ≠ 0 := by linarith
  have hm2 : (m + 2 : ℝ) ≠ 0 := by linarith
  have hB : 2 * zkbRho m / (m + 1) = m / ((m + 1) * (m + 2)) := by
    rw [zkbRho_def]; field_simp
  have hdt : deriv (fun s ↦ zkbProfile m θ x s) t =
      (-(1 / (m + 2)) * t ^ (-(1 / (m + 2)) - 1) * zkbW m θ x t ^ (1 / m) +
        t ^ (-(1 / (m + 2))) * ((1 / m) * zkbW m θ x t ^ (1 / m - 1) *
          ((2 / (m + 2)) * (m / ((m + 1) * (m + 2))) * x ^ 2 * t ^ (-(2 / (m + 2)) - 1)))) := by
    have h1 := ((Real.hasDerivAt_rpow_const (p := -(1 / (m + 2))) (Or.inl ht.ne')).mul
      ((Real.hasDerivAt_rpow_const (p := 1 / m) (Or.inl hW.ne')).comp t
        (hasDerivAt_zkbW_time hm ht))).congr_of_eventuallyEq
      (zkbProfile_eventuallyEq_of_mem hm hθ ht hx).1
    dsimp only [Function.comp_def] at h1; rw [h1.deriv, hB]
  have hdx_u : HasDerivAt (fun y ↦ zkbProfile m θ y t)
      (t ^ (-(1 / (m + 2))) * ((1 / m) * zkbW m θ x t ^ (1 / m - 1) *
        (-2 * (m / ((m + 1) * (m + 2))) * x * t ^ (-(2 / (m + 2)))))) x := by
    refine (((Real.hasDerivAt_rpow_const (p := 1 / m) (Or.inl hW.ne')).comp x
      (hasDerivAt_zkbW_space ht)).const_mul (t ^ (-(1 / (m + 2))))).congr_deriv ?_
      |>.congr_of_eventuallyEq (zkbProfile_eventuallyEq_of_mem hm hθ ht hx).2
    rw [hB]
  have hdxx : (1 / 2) * deriv (deriv (fun y ↦ (zkbProfile m θ y t) ^ (m + 1))) x =
      -(1 / ((m + 2) * t)) * (zkbProfile m θ x t + x * (t ^ (-(1 / (m + 2))) *
        ((1 / m) * zkbW m θ x t ^ (1 / m - 1) *
          (-2 * (m / ((m + 1) * (m + 2))) * x * t ^ (-(2 / (m + 2))))))) := by
    rw [← deriv_const_mul _ (differentiableAt_deriv_rpow_zkbProfile_space hm hθ ht hx),
      deriv_zkbProfile_rpow_eq hm ht, show (fun y ↦ (1 / 2 : ℝ) * (2 * (-(1 / ((m + 2) * t)) *
        y * zkbProfile m θ y t))) = fun y ↦ -(1 / ((m + 2) * t)) * (y * zkbProfile m θ y t) by
        ext y; ring]
    simpa [one_mul] using ((hasDerivAt_id x).mul hdx_u).const_mul (-(1 / ((m + 2) * t))) |>.deriv
  rw [hdt, hdxx, zkbProfile_eq_of_pos_W ht, max_eq_right hW.le,
    show t ^ (-(1 / (m + 2)) - 1) = t⁻¹ * t ^ (-(1 / (m + 2))) by
      rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one, mul_comm],
    show t ^ (-(2 / (m + 2)) - 1) = t⁻¹ * t ^ (-(2 / (m + 2))) by
      rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one, mul_comm],
    show zkbW m θ x t ^ (1 / m) = zkbW m θ x t ^ (1 / m - 1) * zkbW m θ x t by
      rw [← Real.rpow_add_one hW.ne', sub_add_cancel]]
  field_simp; ring

/-- `L¹(ℝ)` time continuity of the time-shifted ZKB profile `t ↦ zkbProfile m θ · (t + ε)`. -/
theorem tendsto_integral_abs_sub_zkbProfile {m θ ε t : ℝ} (hm : 0 < m) (hθ : 0 < θ)
    (hε : 0 < ε) (ht : 0 ≤ t) :
    Tendsto (fun s ↦ ∫ x : ℝ, |zkbProfile m θ x (s + ε) - zkbProfile m θ x (t + ε)|)
      (𝓝[Ici 0] t) (𝓝 0) := by
  have hte : 0 < t + ε := by linarith
  let R := zkbRadius m θ (t + 2 * ε)
  let bound : ℝ → ℝ := (Icc (-R) R).indicator (fun _ ↦ 2 * zkbProfile m θ 0 (ε / 2))
  have hbound : Integrable bound :=
    (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hlim : Tendsto (fun s ↦ ∫ x : ℝ, |zkbProfile m θ x (s + ε) - zkbProfile m θ x (t + ε)|)
      (𝓝 t) (𝓝 (∫ x : ℝ, |zkbProfile m θ x (t + ε) - zkbProfile m θ x (t + ε)|)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound ?_
    · filter_upwards with s
      by_cases hs : 0 < s + ε
      · exact ((integrable_zkbProfile hm hθ hs).sub
          (integrable_zkbProfile hm hθ hte)).abs.aestronglyMeasurable
      · simp only [zkbProfile_of_nonpos _ _ _ (not_lt.mp hs), zero_sub, abs_neg]
        exact (integrable_zkbProfile hm hθ hte).abs.aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds t (half_pos hε)] with s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      filter_upwards with x
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      by_cases hx : x ∈ Icc (-R) R
      · dsimp only [bound]; rw [indicator_of_mem hx, abs_le]
        have h1 := zkbProfile_le_zero_of_le (x := x) (θ := θ) (t := s + ε)
          hm (half_pos hε) (by linarith)
        have h2 := zkbProfile_le_zero_of_le (x := x) (θ := θ) (t := t + ε)
          hm (half_pos hε) (by linarith)
        constructor <;> linarith [zkbProfile_nonneg m θ x (s + ε), zkbProfile_nonneg m θ x (t + ε)]
      · dsimp only [bound]; rw [indicator_of_notMem hx]
        have hxR : R < |x| := by by_contra hle; exact hx (abs_le.mp (not_lt.mp hle))
        have hRmono (u : ℝ) (hu0 : 0 < u) (hu : u ≤ t + 2 * ε) : zkbRadius m θ u ≤ R := by
          dsimp only [R]; rw [zkbRadius_eq_mul_rpow m θ u, zkbRadius_eq_mul_rpow m θ (t + 2 * ε)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu0.le hu
            (one_div_pos.mpr (by linarith)).le) (zkbRadius_pos hm hθ one_pos).le
        rw [(zkbProfile_eq_zero_iff hm hθ (by linarith)).mp
              ((hRmono _ (by linarith) (by linarith)).trans hxR.le),
            (zkbProfile_eq_zero_iff hm hθ hte).mp ((hRmono _ hte (by linarith)).trans hxR.le),
            sub_zero, abs_zero]
    · filter_upwards with x
      have hc0 : ContinuousAt (fun p : ℝ × ℝ ↦ zkbProfile m θ p.1 p.2) (x, t + ε) :=
        (continuousOn_zkbProfile (θ := θ) hm).continuousAt
          ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, hte⟩)
      have hc := hc0.comp (f := fun s : ℝ ↦ (x, s + ε)) (by fun_prop)
      simpa only [Function.comp_def, sub_self, abs_zero] using
        (hc.sub_const (zkbProfile m θ x (t + ε))).abs
  simp only [sub_self, abs_zero, integral_zero] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

private lemma integrable_zkbProfile_rpow_mul {m θ s : ℝ} (hm : 0 < m) (hθ : 0 < θ) (hs : 0 < s)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x ↦ (1 / 2 : ℝ) * (zkbProfile m θ x s) ^ (m + 1) * g x) := by
  have hc : Continuous (fun x ↦ (1 / 2 : ℝ) * (zkbProfile m θ x s) ^ (m + 1) * g x) :=
    (continuous_const.mul (((continuousOn_zkbProfile hm).comp_continuous
      (continuous_id.prodMk continuous_const) fun _ ↦ ⟨mem_univ _, hs⟩).rpow_const
      fun _ ↦ Or.inr (by linarith))).mul hg
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -zkbRadius m θ s) (b := zkbRadius m θ s)) fun x hx ↦ ?_)
  by_contra hnot
  exact (Function.mem_support.mp hx) (by
    rw [(zkbProfile_eq_zero_iff hm hθ hs).mp (le_of_not_gt fun hlt ↦
      hnot (abs_lt.mp hlt |> fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩)),
      Real.zero_rpow (by linarith), mul_zero, zero_mul])

/-- **Distributional PME Identity (`l.barenblatt` / `d.ent`)**: for any `m > 0`, `θ > 0`, `ε > 0`,
`T > 0`, and any `C²` test function `φ` with `φ · T = 0`, the time-shifted ZKB profile satisfies
the weak porous medium identity on `ℝ × [0, T]`. -/
theorem zkbProfile_distributional_pde {m θ ε T : ℝ} (hm : 0 < m) (hθ : 0 < θ) (hε : 0 < ε)
    (hT : 0 < T) {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hφT : ∀ x, φ x T = 0) :
    (∫ t in (0 : ℝ)..T, ∫ x : ℝ,
      (zkbProfile m θ x (t + ε) * deriv (fun s ↦ φ x s) t +
        (1 / 2) * (zkbProfile m θ x (t + ε)) ^ (m + 1) *
          deriv (deriv (fun y ↦ φ y t)) x)) +
      ∫ x : ℝ, zkbProfile m θ x ε * φ x 0 = 0 := by
  have hm2 : (m + 2 : ℝ) ≠ 0 := by linarith
  let α := 1 / (m + 2); let R1 := zkbRadius m θ 1; let R : ℝ → ℝ := fun s ↦ R1 * s ^ α
  have hR1 : 0 < R1 := zkbRadius_pos hm hθ one_pos
  have hR_eq (s : ℝ) : zkbRadius m θ s = R s := zkbRadius_eq_mul_rpow m θ s
  have hR_pos {s : ℝ} (hs : 0 < s) : 0 < R s := mul_pos hR1 (Real.rpow_pos_of_pos hs _)
  let f : ℝ → ℝ := fun y ↦ zkbAmp m θ ^ (1 / m) * (max 0 (1 - y ^ 2)) ^ (1 / m)
  have hf_cont : Continuous f :=
    continuous_const.mul ((continuous_const.max
      (continuous_const.sub (continuous_pow 2))).rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hm).le)
  have hf_zero {y : ℝ} (hy : y ∉ Ioo (-1 : ℝ) 1) : f y = 0 := by
    have hsq : 1 ≤ y ^ 2 := by rcases not_and_or.mp hy with h | h <;> nlinarith [not_lt.mp h]
    simp [f, max_eq_left (sub_nonpos.mpr hsq), hm.ne']
  have hsubst (s : ℝ) (hs : 0 < s) (g : ℝ → ℝ) :
      ∫ x : ℝ, zkbProfile m θ x s * g x = R1 * ∫ y in (-1 : ℝ)..1, f y * g (R s * y) := by
    have hRs := hR_pos hs
    have hcv := Measure.integral_comp_mul_left (fun x : ℝ ↦ zkbProfile m θ x s * g x) (R s)
    simp only [abs_of_pos (inv_pos.mpr hRs), smul_eq_mul] at hcv
    have hint_eq : (fun y : ℝ ↦ zkbProfile m θ (R s * y) s * g (R s * y)) =
        fun y ↦ s ^ (-α) * (f y * g (R s * y)) := by
      ext y; rw [zkbProfile_eq_scaled hm hθ hs, hR_eq s, mul_div_cancel_left₀ _ hRs.ne']
      simp [f, α]; ring
    have hs0 : s ^ α * s ^ (-α) = 1 := by
      rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
    rw [show ∫ x : ℝ, zkbProfile m θ x s * g x =
        R s * ∫ y : ℝ, zkbProfile m θ (R s * y) s * g (R s * y) by
      rw [hcv, ← mul_assoc, mul_inv_cancel₀ hRs.ne', one_mul], hint_eq, integral_const_mul]
    let I := ∫ y : ℝ, f y * g (R s * y)
    have hscale : R s * (s ^ (-α) * I) = R1 * I := by
      change R1 * s ^ α * (s ^ (-α) * I) = R1 * I
      calc R1 * s ^ α * (s ^ (-α) * I) = R1 * (s ^ α * s ^ (-α)) * I := by ring
        _ = R1 * I := by rw [hs0, mul_one]
    rw [hscale]; congr 1; dsimp only [I]
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by rw [hf_zero hy, zero_mul]]
  -- Continuity of partial derivatives of `φ`
  have hφ1 : ContDiff ℝ 1 (Function.uncurry φ) := hφ.of_le (by norm_num)
  have hc_dt : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ p.1 s) p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ p.1 s) p.2) =
        fun p ↦ fderiv ℝ (Function.uncurry φ) p (0, 1) := by
      ext ⟨x, t⟩; simpa [Function.comp_def] using
        (((hφ1.differentiable one_ne_zero (x, t)).hasFDerivAt.comp t
          ((hasFDerivAt_const (𝕜 := ℝ) x t).prodMk (hasFDerivAt_id t))).hasDerivAt).deriv
    rw [heq]; exact (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdx_eq : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ y p.2) p.1) =
      fun p ↦ fderiv ℝ (Function.uncurry φ) p (1, 0) := by
    ext ⟨x, t⟩; simpa [Function.comp_def] using
      (((hφ1.differentiable one_ne_zero (x, t)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x))).hasDerivAt).deriv
  have hc_dx : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ y p.2) p.1) := by
    rw [hdx_eq]; exact (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc_dxx : Continuous (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ φ y p.2)) p.1) := by
    let ψ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (Function.uncurry φ) p (1, 0)
    have hψ : ContDiff ℝ 1 ψ := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (hφ.fderiv_right (m := 1) le_rfl)
    have heq : (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ φ y p.2)) p.1) =
        fun p ↦ fderiv ℝ ψ p (1, 0) := by
      ext ⟨x, t⟩
      have hsub : (deriv fun y ↦ φ y t) = fun y ↦ ψ (y, t) :=
        funext fun y ↦ congr_fun hdx_eq (y, t)
      dsimp only; rw [hsub]; simpa [Function.comp_def] using
        (((hψ.differentiable one_ne_zero (x, t)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x))).hasDerivAt).deriv
    rw [heq]; exact (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- Spatial IBP for fixed `t ∈ [0, T]`
  have hibp (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ∫ x : ℝ, (1 / 2) * (zkbProfile m θ x (t + ε)) ^ (m + 1) *
          deriv (deriv (fun y ↦ φ y t)) x =
        ∫ x : ℝ, zkbProfile m θ x (t + ε) * ((α / (t + ε)) * x * deriv (fun y ↦ φ y t) x) := by
    have hte : 0 < t + ε := by linarith [ht.1]
    have hRte : 0 < R (t + ε) := hR_pos hte
    have h0 (x : ℝ) (hx : x ∉ Ioo (-R (t + ε)) (R (t + ε))) :
        zkbProfile m θ x (t + ε) = 0 := by
      refine (zkbProfile_eq_zero_iff hm hθ hte).mp ?_
      rw [hR_eq]; rcases not_and_or.mp hx with h | h
      · exact le_trans (by linarith [not_lt.mp h]) (neg_le_abs x)
      · exact (by linarith [not_lt.mp h] : R (t + ε) ≤ x).trans (le_abs_self x)
    have hzero1 : ∀ x ∉ Ioo (-R (t + ε)) (R (t + ε)),
        (1 / 2) * (zkbProfile m θ x (t + ε)) ^ (m + 1) * deriv (deriv (fun y ↦ φ y t)) x = 0 :=
      fun x hx ↦ by simp [h0 x hx, Real.zero_rpow (by linarith : m + 1 ≠ 0)]
    have hzero2 : ∀ x ∉ Ioo (-R (t + ε)) (R (t + ε)),
        zkbProfile m θ x (t + ε) * ((α / (t + ε)) * x * deriv (fun y ↦ φ y t) x) = 0 :=
      fun x hx ↦ by rw [h0 x hx, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero1,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero2,
      setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -R (t + ε) ≤ R (t + ε)),
      ← intervalIntegral.integral_of_le (by linarith : -R (t + ε) ≤ R (t + ε))]
    have hφx : ContDiff ℝ 2 (fun y ↦ φ y t) := hφ.comp (contDiff_id.prodMk contDiff_const)
    have hcont_u' : Continuous
        (fun x ↦ -(1 / ((m + 2) * (t + ε))) * x * zkbProfile m θ x (t + ε)) :=
      (continuous_const.mul continuous_id).mul ((continuousOn_zkbProfile hm).comp_continuous
        (continuous_id.prodMk continuous_const) fun _ ↦ ⟨mem_univ _, hte⟩)
    have hI := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -R (t + ε)) (b := R (t + ε))
      (u := fun y ↦ (1 / 2 : ℝ) * (zkbProfile m θ y (t + ε)) ^ (m + 1))
      (v := deriv (fun y ↦ φ y t))
      (fun x _ ↦ hasDerivAt_zkbProfile_rpow_space hm hte)
      (fun x _ ↦ ((hφx.deriv' (n := 1)).differentiable one_ne_zero x).hasDerivAt)
      (hcont_u'.intervalIntegrable _ _)
      (((hφx.deriv' (n := 1)).continuous_deriv le_rfl).intervalIntegrable _ _)
    have hbd_r : zkbProfile m θ (R (t + ε)) (t + ε) = 0 :=
      (zkbProfile_eq_zero_iff hm hθ hte).mp (by rw [hR_eq, abs_of_pos hRte])
    have hbd_l : zkbProfile m θ (-R (t + ε)) (t + ε) = 0 := by rw [zkbProfile_even]; exact hbd_r
    rw [hbd_r, hbd_l, Real.zero_rpow (by linarith), mul_zero, zero_mul, zero_mul,
      sub_self, zero_sub] at hI
    rw [hI, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [α]
    have hne : m * t + m * ε + t * 2 + ε * 2 ≠ 0 := by nlinarith
    field_simp [hne, hm2, hte.ne']
  -- Combine inner spatial integrals using `hsubst` and `hibp`
  let F : ℝ → ℝ → ℝ := fun y t ↦ φ (R (t + ε) * y) t
  have hF_deriv (y t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasDerivAt (fun s ↦ F y s)
        ((α * R (t + ε) / (t + ε)) * y * deriv (fun z ↦ φ z t) (R (t + ε) * y) +
          deriv (fun s ↦ φ (R (t + ε) * y) s) t) t := by
    have hte : 0 < t + ε := by linarith [ht.1]
    have hR_deriv : HasDerivAt (fun s ↦ R (s + ε)) (α * R (t + ε) / (t + ε)) t := by
      have hp := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hte.ne')).comp t
        ((hasDerivAt_id t).add_const ε)
      refine (hp.const_mul R1).congr_deriv ?_
      have hpow : (t + ε) ^ α = (t + ε) ^ (α - 1) * (t + ε) := by
        rw [← Real.rpow_add_one hte.ne', sub_add_cancel]
      dsimp only [R]; rw [hpow]; field_simp [hte.ne']
    have hγ : HasDerivAt (fun s ↦ (R (s + ε) * y, s))
        ((α * R (t + ε) / (t + ε)) * y, 1) t :=
      (hR_deriv.mul_const y).prodMk (hasDerivAt_id t)
    have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (R (s + ε) * y, s)) t
      ((hφ1.differentiable one_ne_zero (R (t + ε) * y, t)).hasFDerivAt) hγ
    refine hcomp.congr_deriv ?_
    let L := fderiv ℝ (Function.uncurry φ) (R (t + ε) * y, t)
    have hdx : deriv (fun z ↦ φ z t) (R (t + ε) * y) = L (1, 0) :=
      congr_fun hdx_eq (R (t + ε) * y, t)
    have hdt : deriv (fun s ↦ φ (R (t + ε) * y) s) t = L (0, 1) := by
      simpa [Function.comp_def, L] using
        (((hφ1.differentiable one_ne_zero (R (t + ε) * y, t)).hasFDerivAt.comp t
          ((hasFDerivAt_const (𝕜 := ℝ) _ t).prodMk (hasFDerivAt_id t))).hasDerivAt).deriv
    have hlin : L ((α * R (t + ε) / (t + ε)) * y, 1) =
        ((α * R (t + ε) / (t + ε)) * y) • L (1, 0) + L (0, 1) := by
      rw [← L.map_smul, ← L.map_add]; congr 1; ext <;> simp
    simpa [smul_eq_mul, hdx, hdt] using hlin
  have hinner (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ∫ x : ℝ, (zkbProfile m θ x (t + ε) * deriv (fun s ↦ φ x s) t +
          (1 / 2) * (zkbProfile m θ x (t + ε)) ^ (m + 1) *
            deriv (deriv (fun y ↦ φ y t)) x) =
        R1 * ∫ y in (-1 : ℝ)..1, f y * deriv (fun s ↦ F y s) t := by
    have hte : 0 < t + ε := by linarith [ht.1]
    have hi1 : Integrable (fun x : ℝ ↦ zkbProfile m θ x (t + ε) * deriv (fun s ↦ φ x s) t) :=
      integrable_zkbProfile_mul hm hθ hte (g := fun x ↦ deriv (fun s ↦ φ x s) t)
        (hc_dt.comp (continuous_id.prodMk (continuous_const (y := t))))
    have hi2 : Integrable (fun x : ℝ ↦
        (1 / 2) * (zkbProfile m θ x (t + ε)) ^ (m + 1) * deriv (deriv (fun y ↦ φ y t)) x) :=
      integrable_zkbProfile_rpow_mul hm hθ hte (g := fun x ↦ deriv (deriv (fun y ↦ φ y t)) x)
        (hc_dxx.comp (continuous_id.prodMk (continuous_const (y := t))))
    rw [integral_add hi1 hi2, hibp t ht,
      hsubst (t + ε) hte (fun x ↦ deriv (fun s ↦ φ x s) t),
      hsubst (t + ε) hte (fun x ↦ (α / (t + ε)) * x * deriv (fun y ↦ φ y t) x),
      ← mul_add, ← intervalIntegral.integral_add]
    · congr 1; refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [(hF_deriv y t ht).deriv]; ring
    · exact (hf_cont.mul (g := fun y ↦ deriv (fun s ↦ φ (R (t + ε) * y) s) t)
        (hc_dt.comp (((continuous_const (y := R (t + ε))).mul continuous_id).prodMk
          (continuous_const (y := t))))).intervalIntegrable _ _
    · exact (hf_cont.mul (g := fun y ↦ (α / (t + ε)) * (R (t + ε) * y) *
          deriv (fun z ↦ φ z t) (R (t + ε) * y))
        (((continuous_const.mul ((continuous_const (y := R (t + ε))).mul continuous_id))).mul
          (hc_dx.comp (((continuous_const (y := R (t + ε))).mul continuous_id).prodMk
            (continuous_const (y := t)))))).intervalIntegrable _ _
  -- Fubini on `[-1, 1] × [0, T]` and FTC in `t`
  have hR_cont : ContinuousOn (fun t : ℝ ↦ R (t + ε)) (Icc 0 T) :=
    continuousOn_const.mul ((by fun_prop : Continuous fun t : ℝ ↦ t + ε).continuousOn.rpow_const
      fun t ht ↦ Or.inl (by linarith [ht.1]))
  have hF_deriv_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      f p.1 * ((α * R (p.2 + ε) / (p.2 + ε)) * p.1 * deriv (fun z ↦ φ z p.2) (R (p.2 + ε) * p.1) +
        deriv (fun s ↦ φ (R (p.2 + ε) * p.1) s) p.2)) (Icc (-1 : ℝ) 1 ×ˢ Icc 0 T) := by
    have hR2 : ContinuousOn (fun p : ℝ × ℝ ↦ R (p.2 + ε)) (Icc (-1 : ℝ) 1 ×ˢ Icc 0 T) :=
      hR_cont.comp continuous_snd.continuousOn fun p (hp : p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 T) ↦ hp.2
    have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (R (p.2 + ε) * p.1, p.2))
        (Icc (-1 : ℝ) 1 ×ˢ Icc 0 T) :=
      (hR2.mul continuous_fst.continuousOn).prodMk continuous_snd.continuousOn
    exact (hf_cont.continuousOn.comp continuous_fst.continuousOn fun _ _ ↦ mem_univ _).mul
      ((((((continuousOn_const.mul hR2).div
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.2 + ε).continuousOn
        fun p (hp : p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 T) ↦ by linarith [hp.2.1]).mul
        continuous_fst.continuousOn).mul
        (hc_dx.continuousOn.comp hmap fun _ _ ↦ mem_univ _))).add
        (hc_dt.continuousOn.comp hmap fun _ _ ↦ mem_univ _))
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 * deriv (fun s ↦ F p.1 s) p.2)
      (Ioc (-1 : ℝ) 1 ×ˢ Ioc 0 T) (volume.prod volume) := by
    refine (hF_deriv_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).congr_fun
      (fun p hp ↦ (hF_deriv p.1 p.2 (Ioc_subset_Icc_self hp.2)).deriv ▸ rfl)
      (measurableSet_Ioc.prod measurableSet_Ioc)
  have hswap : ∫ t in (0 : ℝ)..T, ∫ y in (-1 : ℝ)..1, f y * deriv (fun s ↦ F y s) t =
      ∫ y in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..T, f y * deriv (fun s ↦ F y s) t := by
    simp_rw [intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    rw [IntegrableOn, ← Measure.prod_restrict] at hint_prod
    exact (integral_integral_swap hint_prod).symm
  rw [intervalIntegral.integral_congr fun t ht ↦ hinner t ((Set.uIcc_of_le hT.le) ▸ ht),
    intervalIntegral.integral_const_mul, hswap]
  have hftc (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
      ∫ t in (0 : ℝ)..T, f y * deriv (fun s ↦ F y s) t = -(f y * φ (R ε * y) 0) := by
    rw [intervalIntegral.integral_const_mul]
    have hc0 : ContinuousOn (fun t ↦
        (α * R (t + ε) / (t + ε)) * y * deriv (fun z ↦ φ z t) (R (t + ε) * y) +
          deriv (fun s ↦ φ (R (t + ε) * y) s) t) (Icc 0 T) := by
      have hmap : ContinuousOn (fun t ↦ (R (t + ε) * y, t)) (Icc 0 T) :=
        (hR_cont.mul continuousOn_const).prodMk continuous_id.continuousOn
      exact (((continuousOn_const.mul hR_cont).div
        (by fun_prop : Continuous fun t : ℝ ↦ t + ε).continuousOn
        fun t ht ↦ by linarith [ht.1]).mul continuousOn_const |>.mul
        (hc_dx.continuousOn.comp hmap fun _ _ ↦ mem_univ _)).add
        (hc_dt.continuousOn.comp hmap fun _ _ ↦ mem_univ _)
    rw [intervalIntegral.integral_congr fun t ht ↦
        (hF_deriv y t ((Set.uIcc_of_le hT.le) ▸ ht)).deriv,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hF_deriv y t ((Set.uIcc_of_le hT.le) ▸ ht))
        (hc0.intervalIntegrable_of_Icc (μ := volume) hT.le)]
    simp only [F, hφT, zero_sub, zero_add, mul_neg]
  rw [intervalIntegral.integral_congr fun y hy ↦
      hftc y ((Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)) ▸ hy),
    intervalIntegral.integral_neg, mul_neg, hsubst ε hε (fun x ↦ φ x 0)]
  ring

end PDE

/-! ### 4. Integrated Shifted ZKB Solution -/

section Antideriv

/-- Spatial antiderivative `v_ε(x, t; θ) = ∫_{-∞}^x Û(y, t + ε; θ) dy` of the time-shifted
1D ZKB profile. -/
def zkbAntiderivEps (m θ ε x t : ℝ) : ℝ :=
  ∫ y in Iic x, zkbProfile m θ y (t + ε)

theorem zkbAntiderivEps_def (m θ ε x t : ℝ) :
    zkbAntiderivEps m θ ε x t = ∫ y in Iic x, zkbProfile m θ y (t + ε) := rfl

/-- Nonnegativity of `zkbAntiderivEps`. -/
theorem zkbAntiderivEps_nonneg (m θ ε x t : ℝ) : 0 ≤ zkbAntiderivEps m θ ε x t :=
  setIntegral_nonneg measurableSet_Iic fun y _ ↦ zkbProfile_nonneg m θ y (t + ε)

/-- Upper bound `zkbAntiderivEps m θ ε x t ≤ θ` for `m > 0`, `θ > 0`, `ε > 0`, `t ≥ 0`. -/
theorem zkbAntiderivEps_le {m θ ε x t : ℝ} (hm : 0 < m) (hθ : 0 < θ) (hε : 0 < ε) (ht : 0 ≤ t) :
    zkbAntiderivEps m θ ε x t ≤ θ := by
  have hte : 0 < t + ε := by linarith
  rw [zkbAntiderivEps_def]; conv_rhs => rw [← integral_zkbProfile hm hθ hte]
  exact setIntegral_le_integral (integrable_zkbProfile hm hθ hte)
    (ae_of_all _ fun y ↦ zkbProfile_nonneg m θ y (t + ε))

/-- Left tail vanishing: `zkbAntiderivEps m θ ε x t = 0` for `x ≤ -Π^θ(t + ε)`. -/
theorem zkbAntiderivEps_eq_zero_of_le {m θ ε x t : ℝ} (hm : 0 < m) (hθ : 0 < θ) (hε : 0 < ε)
    (ht : 0 ≤ t) (hx : x ≤ -zkbRadius m θ (t + ε)) : zkbAntiderivEps m θ ε x t = 0 := by
  have hte : 0 < t + ε := by linarith
  have hR := zkbRadius_pos hm hθ hte
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ (zkbProfile_eq_zero_iff hm hθ hte).mp ?_
  have hyx : y ≤ -zkbRadius m θ (t + ε) := le_trans hy hx
  rw [abs_of_nonpos (by linarith)]; linarith

/-- Right tail constancy: `zkbAntiderivEps m θ ε x t = θ` for `Π^θ(t + ε) ≤ x`. -/
theorem zkbAntiderivEps_eq_of_le {m θ ε x t : ℝ} (hm : 0 < m) (hθ : 0 < θ) (hε : 0 < ε)
    (ht : 0 ≤ t) (hx : zkbRadius m θ (t + ε) ≤ x) : zkbAntiderivEps m θ ε x t = θ := by
  have hte : 0 < t + ε := by linarith
  have hR := zkbRadius_pos hm hθ hte
  have hcompl : ∫ y in (Iic x)ᶜ, zkbProfile m θ y (t + ε) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ (zkbProfile_eq_zero_iff hm hθ hte).mp (by
      have hyx : x < y := not_le.mp hy
      rw [abs_of_pos (by linarith)]; linarith)
  have hsum := integral_add_compl (measurableSet_Iic (a := x)) (integrable_zkbProfile hm hθ hte)
  rwa [hcompl, add_zero, integral_zkbProfile hm hθ hte] at hsum

/-- Spatial monotonicity of `x ↦ zkbAntiderivEps m θ ε x t`. -/
theorem monotone_zkbAntiderivEps_space {m θ ε t : ℝ} (hm : 0 < m) (hθ : 0 < θ) (hε : 0 < ε)
    (ht : 0 ≤ t) : Monotone (fun x ↦ zkbAntiderivEps m θ ε x t) := fun _ _ hle ↦
  setIntegral_mono_set (integrable_zkbProfile hm hθ (by linarith)).integrableOn
    (ae_of_all _ fun y ↦ zkbProfile_nonneg m θ y (t + ε))
    (Eventually.of_forall fun _ hy ↦ le_trans hy hle)

/-- Uniform spatial Lipschitz inequality on `ℝ × [0, ∞)` with constant `zkbProfile m θ 0 ε`. -/
theorem abs_zkbAntiderivEps_sub_le {m θ ε x₁ x₂ t : ℝ} (hm : 0 < m) (hθ : 0 < θ) (hε : 0 < ε)
    (ht : 0 ≤ t) :
    |zkbAntiderivEps m θ ε x₁ t - zkbAntiderivEps m θ ε x₂ t| ≤
      zkbProfile m θ 0 ε * |x₁ - x₂| := by
  wlog hle : x₁ ≤ x₂
  · rw [abs_sub_comm, abs_sub_comm x₁ x₂]; exact this hm hθ hε ht (le_of_not_ge hle)
  have hi := integrable_zkbProfile hm hθ (by linarith : 0 < t + ε)
  have hmono : zkbAntiderivEps m θ ε x₁ t ≤ zkbAntiderivEps m θ ε x₂ t :=
    monotone_zkbAntiderivEps_space hm hθ hε ht hle
  rw [abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub,
    zkbAntiderivEps_def, zkbAntiderivEps_def, ← Iic_union_Ioc_eq_Iic hle,
    setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hi.integrableOn hi.integrableOn,
    add_sub_cancel_left]
  calc ∫ y in Ioc x₁ x₂, zkbProfile m θ y (t + ε)
      ≤ ∫ _ in Ioc x₁ x₂, zkbProfile m θ 0 ε :=
        setIntegral_mono_on hi.integrableOn (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc fun y _ ↦ zkbProfile_le_zero_of_le hm hε (by linarith)
    _ = zkbProfile m θ 0 ε * (x₂ - x₁) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hle, smul_eq_mul, mul_comm]

/-- Global spatial Lipschitz continuity of `x ↦ zkbAntiderivEps m θ ε x t` for `t ∈ [0, T]`. -/
theorem lipschitzWith_zkbAntiderivEps_space {m θ ε T : ℝ} (hm : 0 < m) (hθ : 0 < θ) (hε : 0 < ε)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    LipschitzWith ⟨zkbProfile m θ 0 ε, zkbProfile_nonneg m θ 0 ε⟩
      (fun x ↦ zkbAntiderivEps m θ ε x t) :=
  LipschitzWith.of_dist_le_mul fun _ _ ↦ by
    rw [Real.dist_eq, Real.dist_eq]; exact abs_zkbAntiderivEps_sub_le hm hθ hε ht.1

/-- Joint continuity of `(x, t) ↦ zkbAntiderivEps m θ ε x t` on `ℝ × [0, ∞)`. -/
theorem continuousOn_zkbAntiderivEps {m θ ε : ℝ} (hm : 0 < m) (hθ : 0 < θ) (hε : 0 < ε) :
    ContinuousOn (fun p : ℝ × ℝ ↦ zkbAntiderivEps m θ ε p.1 p.2) (Set.univ ×ˢ Set.Ici 0) := by
  intro ⟨x₀, t₀⟩ ⟨_, ht₀⟩
  refine Metric.tendsto_nhdsWithin_nhds.2 fun δ hδ ↦ ?_
  have hC : 0 ≤ zkbProfile m θ 0 ε := zkbProfile_nonneg m θ 0 ε
  obtain ⟨η, hη, hη_bd⟩ := (Metric.tendsto_nhdsWithin_nhds.1
    (tendsto_integral_abs_sub_zkbProfile (m := m) (θ := θ) hm hθ hε ht₀)) (δ / 2) (half_pos hδ)
  refine ⟨min η (δ / (2 * (zkbProfile m θ 0 ε + 1))), lt_min hη (div_pos hδ (by positivity)),
    fun ⟨x, t⟩ ⟨_, ht⟩ hdist ↦ ?_⟩
  have hdx : |x - x₀| < δ / (2 * (zkbProfile m θ 0 ε + 1)) :=
    (le_max_left _ _ |>.trans_lt hdist).trans_le (min_le_right _ _)
  have hdt : dist t t₀ < η := (le_max_right _ _ |>.trans_lt hdist).trans_le (min_le_left _ _)
  have h1 : |zkbAntiderivEps m θ ε x t - zkbAntiderivEps m θ ε x₀ t| < δ / 2 := calc
    |zkbAntiderivEps m θ ε x t - zkbAntiderivEps m θ ε x₀ t|
      ≤ zkbProfile m θ 0 ε * |x - x₀| := abs_zkbAntiderivEps_sub_le hm hθ hε ht
    _ < (zkbProfile m θ 0 ε + 1) * (δ / (2 * (zkbProfile m θ 0 ε + 1))) := by
        nlinarith [abs_nonneg (x - x₀)]
    _ = δ / 2 := by field_simp
  have h2 : |zkbAntiderivEps m θ ε x₀ t - zkbAntiderivEps m θ ε x₀ t₀| < δ / 2 := by
    have hte : 0 < t + ε := by linarith [mem_Ici.mp ht]
    have ht0e : 0 < t₀ + ε := by linarith [mem_Ici.mp ht₀]
    have hL := hη_bd ht hdt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hL
    have hsub : zkbAntiderivEps m θ ε x₀ t - zkbAntiderivEps m θ ε x₀ t₀ =
        ∫ y in Iic x₀, (zkbProfile m θ y (t + ε) - zkbProfile m θ y (t₀ + ε)) := by
      rw [zkbAntiderivEps_def, zkbAntiderivEps_def,
        ← integral_sub (integrable_zkbProfile hm hθ hte).integrableOn
          (integrable_zkbProfile hm hθ ht0e).integrableOn]
    exact ((hsub ▸ abs_integral_le_integral_abs).trans (setIntegral_le_integral
      ((integrable_zkbProfile hm hθ hte).sub (integrable_zkbProfile hm hθ ht0e)).abs
      (ae_of_all _ fun _ ↦ abs_nonneg _))).trans_lt hL
  rw [Real.dist_eq]
  calc |zkbAntiderivEps m θ ε x t - zkbAntiderivEps m θ ε x₀ t₀|
      = |(zkbAntiderivEps m θ ε x t - zkbAntiderivEps m θ ε x₀ t) +
          (zkbAntiderivEps m θ ε x₀ t - zkbAntiderivEps m θ ε x₀ t₀)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add h1 h2
    _ = δ := add_halves δ

/-- Small-time-shift convergence at unit mass and unit time:
`zkbAntiderivEps m 1 ε x 1 → ∫_{-∞}^x Û(y, 1; 1) dy` as `ε → 0⁺`. -/
theorem tendsto_zkbAntiderivEps_nhdsGT_zero {m : ℝ} (hm : 0 < m) (x : ℝ) :
    Tendsto (fun ε ↦ zkbAntiderivEps m 1 ε x 1) (𝓝[>] 0)
      (𝓝 (∫ y in Iic x, zkbProfile m 1 y 1)) := by
  let R := zkbRadius m 1 2
  let bound : ℝ → ℝ := (Icc (-R) R).indicator (fun _ ↦ zkbProfile m 1 0 1)
  have hbound : Integrable bound (volume.restrict (Iic x)) :=
    ((integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (hs := measure_Icc_lt_top.ne))).integrableOn
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := mem_Ioi.mp hε
    exact (integrable_zkbProfile hm one_pos (by linarith)).integrableOn.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε ⟨hε0, hε1⟩
    filter_upwards with y
    rw [Real.norm_of_nonneg (zkbProfile_nonneg m 1 y (1 + ε))]
    by_cases hy : y ∈ Icc (-R) R
    · dsimp only [bound]; rw [indicator_of_mem hy]
      exact zkbProfile_le_zero_of_le hm one_pos (by linarith)
    · dsimp only [bound]; rw [indicator_of_notMem hy]
      have hyR : R < |y| := by by_contra hle; exact hy (abs_le.mp (not_lt.mp hle))
      have hRle : zkbRadius m 1 (1 + ε) ≤ R := by
        dsimp only [R]; rw [zkbRadius_eq_mul_rpow m 1 (1 + ε), zkbRadius_eq_mul_rpow m 1 2]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith)
          (one_div_pos.mpr (by linarith)).le) (zkbRadius_pos hm one_pos one_pos).le
      rw [(zkbProfile_eq_zero_iff hm one_pos (by linarith)).mp (hRle.trans hyR.le)]
  · filter_upwards with y
    have hc0 : ContinuousAt (fun p : ℝ × ℝ ↦ zkbProfile m 1 p.1 p.2) (y, (1 : ℝ) + 0) :=
      (continuousOn_zkbProfile (θ := 1) hm).continuousAt
        ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, by norm_num⟩)
    have hc : ContinuousAt (fun ε ↦ zkbProfile m 1 y (1 + ε)) 0 :=
      hc0.comp (f := fun ε : ℝ ↦ (y, (1 : ℝ) + ε)) (by fun_prop)
    simpa only [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds

end Antideriv

/-! ### 5. Concrete Witnesses -/

section Witnesses

/-- Concrete value `zkbRho 1 = 1 / 6`. -/
@[simp] theorem zkbRho_one : zkbRho 1 = 1 / 6 := by rw [zkbRho_def]; norm_num

/-- Concrete value `zkbRho 2 = 1 / 4`. -/
@[simp] theorem zkbRho_two : zkbRho 2 = 1 / 4 := by rw [zkbRho_def]; norm_num

/-- Non-vacuity witness: `zkbProfile 1 1 0 1 > 0` (interior of support at `m = 1`). -/
theorem zkbProfile_one_one_zero_one_pos : 0 < zkbProfile 1 1 0 1 :=
  (zkbProfile_pos_iff one_pos one_pos one_pos).mp
    (by simpa using zkbRadius_pos one_pos one_pos one_pos)

/-- Non-vacuity witness: `zkbProfile 2 1 0 1 > 0` (interior of support at `m = 2`). -/
theorem zkbProfile_two_one_zero_one_pos : 0 < zkbProfile 2 1 0 1 :=
  (zkbProfile_pos_iff two_pos one_pos one_pos).mp
    (by simpa using zkbRadius_pos two_pos one_pos one_pos)

/-- Boundary vanishing witness: `zkbProfile 1 1 (zkbRadius 1 1 1) 1 = 0`. -/
theorem zkbProfile_one_one_boundary_eq_zero : zkbProfile 1 1 (zkbRadius 1 1 1) 1 = 0 :=
  (zkbProfile_eq_zero_iff one_pos one_pos one_pos).mp
    (by rw [abs_of_pos (zkbRadius_pos one_pos one_pos one_pos)])

/-- Exterior vanishing witness: `zkbProfile 1 1 (zkbRadius 1 1 1 + 1) 1 = 0`. -/
theorem zkbProfile_one_one_outside_eq_zero : zkbProfile 1 1 (zkbRadius 1 1 1 + 1) 1 = 0 :=
  (zkbProfile_eq_zero_iff one_pos one_pos one_pos).mp
    (by rw [abs_of_pos (by linarith [zkbRadius_pos one_pos one_pos one_pos])]; linarith)

/-- PDE witness at `m = 1, θ = 1, x = 0, t = 1`. -/
theorem zkbProfile_pde_one_witness :
    deriv (fun s ↦ zkbProfile 1 1 0 s) 1 =
      (1 / 2) * deriv (deriv (fun y ↦ (zkbProfile 1 1 y 1) ^ ((1 : ℝ) + 1))) 0 :=
  zkbProfile_pde one_pos one_pos one_pos (by simpa using zkbRadius_pos one_pos one_pos one_pos)

end Witnesses

end PorousMedium

