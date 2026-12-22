module

public import PaperLib.Analysis.Complex.UnitDisc.AutomorphismBoundary
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Analysis.Complex.Circle.CharacterExtension
import TauCeti.Analysis.Complex.Circle.Conj
import TauCeti.Analysis.Complex.Circle.HalfAngle
import TauCeti.Analysis.Complex.Circle.Path
import TauCeti.Analysis.Complex.Circle.PolarCurve
import TauCeti.Analysis.Complex.Circle.PowerRecurrence
import TauCeti.Analysis.Complex.Circle.Rotation
import TauCeti.Analysis.Complex.Circle.Torsion

/-!
# Normal Forms, Closed-Disc Convergence, and Boundary Orbits of Unit-Disc Automorphisms

Develops explicit conjugation to canonical one-parameter hyperbolic and parabolic normal forms,
bilateral closed-disc iterate convergence, and boundary orbit injectivity for `TauCeti.unitDiscAut`,

## Main declarations

- **Normal forms, fixed-point multipliers, convergence, and boundary orbits**:
  `TauCeti.unitDiscAut.unitDiscAutOfPosMultiplier`, `TauCeti.unitDiscAut.parabolicUnitDiscAut`,
  `TauCeti.unitDiscAut.exists_unitDiscAut_boundary_eq_one_neg_one`,
  `TauCeti.unitDiscAut.exists_conj_fixing_one_neg_one_of_isHyperbolicUnitDiscAut`,
  `TauCeti.unitDiscAut.hyperbolic_normal_form_of_fixes_one_neg_one`,
  `TauCeti.unitDiscAut.exists_conj_fixing_one_of_isParabolicUnitDiscAut`,
  `TauCeti.unitDiscAut.parabolic_normal_form_of_fixes_one`,
  `TauCeti.unitDiscAut.existsUnique_attracting_repelling_of_isHyperbolicUnitDiscAut`,
  `TauCeti.unitDiscAut.existsUnique_fixedPt_of_isParabolicUnitDiscAut`,
  `TauCeti.unitDiscAut.zpow_ne_one_of_not_elliptic`,
  `TauCeti.unitDiscAut.eq_one_of_three_fixedPts_boundary`,
  `TauCeti.unitDiscAut.ncard_fixedPts_boundary_zpow_le_two_of_not_elliptic`,
  `TauCeti.unitDiscAut.ncard_fixedPts_boundary_zpow_eq_one_of_isParabolicUnitDiscAut`,
  `TauCeti.unitDiscAut.injective_orbit_of_not_isFixedPt_of_not_elliptic`.

## References

* V. A. Anjali, P. Muthukumar, P. Shankar, *Singular inner eigenfunctions of composition
  operators*, arXiv:2608.29722 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set TauCeti Topology
open scoped ComplexConjugate

namespace TauCeti.unitDiscAut

/-! ### Section 3: Boundary Two-Transitivity, One-Parameter Subgroups, and Normal Forms -/

section NormalForms

private lemma re_add_div_sub_of_norm_eq_one {u z : ℂ} (hu : ‖u‖ = 1) :
    ((u + z) / (u - z)).re = (1 - ‖z‖ ^ 2) / ‖u - z‖ ^ 2 := by
  rw [Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]; congr 1
  have hu2 := Complex.normSq_apply u; rw [Complex.normSq_eq_norm_sq, hu] at hu2
  have hz2 := Complex.normSq_apply z; rw [Complex.normSq_eq_norm_sq] at hz2
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; nlinarith

private lemma sub_ne_zero_of_norm_eq_one_of_mem_ball {u z : ℂ} (hu : ‖u‖ = 1)
    (hz : z ∈ ball (0 : ℂ) 1) : u - z ≠ 0 :=
  fun h ↦ (mem_ball_zero_iff.mp hz).ne (by rw [← sub_eq_zero.mp h, hu])

private lemma moeb_boundary_conj_im {x y ε σ : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) (hy0 : y ≠ 0)
    (hε2 : ε ^ 2 = 1) (hσ2 : σ ^ 2 = 1) (habs : |y| = ε * y) :
    ((ε : ℂ) * Complex.I) *
        ((((x : ℂ) + (σ : ℂ) * (y : ℂ) * Complex.I) - ((x / (1 + |y|) : ℝ) : ℂ)) /
          (1 - ((x / (1 + |y|) : ℝ) : ℂ) * ((x : ℂ) + (σ : ℂ) * (y : ℂ) * Complex.I))) =
      -(σ : ℂ) := by
  have hxy_c : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = 1 := by exact_mod_cast hxy
  have hε2_c : (ε : ℂ) ^ 2 = 1 := by exact_mod_cast hε2
  have hσ2_c : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
  have h1y_pos : 0 < 1 + ε * y := by rw [← habs]; positivity
  have h1y_c : (1 : ℂ) + (ε : ℂ) * (y : ℂ) ≠ 0 := by exact_mod_cast h1y_pos.ne'
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0
  rw [habs]
  have hd_ne : 1 - ((x / (1 + ε * y) : ℝ) : ℂ) *
      ((x : ℂ) + (σ : ℂ) * (y : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have h0m : (x : ℂ) * ((x : ℂ) + (σ : ℂ) * (y : ℂ) * Complex.I) =
        (1 : ℂ) + (ε : ℂ) * (y : ℂ) := by
      push_cast at h0
      rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, sub_eq_zero] at h0
      have hdiv := (div_eq_iff h1y_c).mp h0.symm
      simpa [one_mul] using hdiv
    have h0' : (y : ℂ) * ((y : ℂ) + (ε : ℂ) - (σ : ℂ) * (x : ℂ) * Complex.I) = 0 := by
      have hid : ((x : ℂ) ^ 2 + (y : ℂ) ^ 2 - 1) -
          ((x : ℂ) * ((x : ℂ) + (σ : ℂ) * (y : ℂ) * Complex.I) -
            (1 + (ε : ℂ) * (y : ℂ))) =
          (y : ℂ) * ((y : ℂ) + (ε : ℂ) - (σ : ℂ) * (x : ℂ) * Complex.I) := by ring
      rw [← hid, hxy_c, h0m, sub_self, sub_self, sub_self]
    rcases mul_eq_zero.mp h0' with h1 | h2
    · exact hy_ne h1
    · have hre := congrArg Complex.re (congrArg ((ε : ℂ) * ·) h2)
      simp only [mul_sub, mul_add, mul_zero, ← Complex.ofReal_mul, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.add_re, Complex.zero_re] at hre
      have : ε * ε = 1 := by nlinarith [hε2]
      linarith [h1y_pos]
  have hmul_c : ((ε : ℂ) * Complex.I) * ((x : ℂ) + (σ : ℂ) * (y : ℂ) * Complex.I -
      (x : ℂ) / (1 + (ε : ℂ) * (y : ℂ))) * (1 + (ε : ℂ) * (y : ℂ)) =
      -(σ : ℂ) * (1 - (x : ℂ) / (1 + (ε : ℂ) * (y : ℂ)) *
        ((x : ℂ) + (σ : ℂ) * (y : ℂ) * Complex.I)) * (1 + (ε : ℂ) * (y : ℂ)) := by
    field_simp [h1y_c]
    have hx2 : (x : ℂ) ^ 2 = 1 - (y : ℂ) ^ 2 := eq_sub_of_add_eq hxy_c
    calc ((ε : ℂ) * Complex.I) * (((x : ℂ) + Complex.I * (σ : ℂ) * (y : ℂ)) *
          (1 + (ε : ℂ) * (y : ℂ)) - (x : ℂ))
        = (ε : ℂ) ^ 2 * (x : ℂ) * (y : ℂ) * Complex.I +
          (ε : ℂ) * (σ : ℂ) * (y : ℂ) * Complex.I ^ 2 +
          (ε : ℂ) ^ 2 * (σ : ℂ) * (y : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = (x : ℂ) * (y : ℂ) * Complex.I * (σ : ℂ) ^ 2 - (ε : ℂ) * (σ : ℂ) * (y : ℂ) -
          (σ : ℂ) * (y : ℂ) ^ 2 := by rw [Complex.I_sq, hε2_c, hσ2_c]; ring
      _ = -((σ : ℂ) * (1 + (ε : ℂ) * (y : ℂ) - (1 - (y : ℂ) ^ 2) -
          (x : ℂ) * (σ : ℂ) * (y : ℂ) * Complex.I)) := by ring
      _ = -((σ : ℂ) * (1 + (ε : ℂ) * (y : ℂ) -
          (x : ℂ) * ((x : ℂ) + Complex.I * (σ : ℂ) * (y : ℂ)))) := by rw [← hx2]; ring
  rw [mul_div_assoc', div_eq_iff hd_ne]
  push_cast
  exact mul_right_cancel₀ h1y_c (by simpa only [mul_assoc] using hmul_c)

/-- Explicit boundary two-transitivity of `unitDiscAut`: for any `p, q : Circle` with `p ≠ q`,
there exists `g : unitDiscAut` mapping `p ↦ 1` and `q ↦ -1` on `Circle`. -/
theorem exists_unitDiscAut_boundary_eq_one_neg_one {p q : Circle} (hpq : p ≠ q) :
    ∃ g : unitDiscAut, unitDiscAutBoundaryPerm g p = 1 ∧ unitDiscAutBoundaryPerm g q = -1 := by
  have hpq_ne : p⁻¹ * q ≠ 1 := fun h ↦ hpq (inv_mul_eq_one.mp h)
  obtain ⟨s, hs⟩ := Circle.exists_pow_nat_eq (p⁻¹ * q) two_ne_zero
  set x : ℝ := (s : ℂ).re
  set y : ℝ := (s : ℂ).im
  have hxy : x ^ 2 + y ^ 2 = 1 := Circle.re_sq_add_im_sq s
  have hs_eq : (s : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I := (Complex.re_add_im (s : ℂ)).symm
  have hsinv_eq : ((s⁻¹ : Circle) : ℂ) = (x : ℂ) - (y : ℂ) * Complex.I := by
    rw [Circle.coe_inv_eq_conj, hs_eq]; simp [sub_eq_add_neg]
  have hy0 : y ≠ 0 := fun hy ↦ hpq_ne (hs.symm.trans (Circle.ext (by
    rw [Circle.coe_pow, hs_eq, hy, Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_pow,
      show x ^ 2 = 1 by nlinarith, Complex.ofReal_one, Circle.coe_one])))
  set ε : ℝ := if 0 < y then 1 else -1
  have hε2 : ε ^ 2 = 1 := by dsimp only [ε]; split_ifs <;> norm_num
  have habs : |y| = ε * y := by
    dsimp only [ε]; split_ifs with h
    · simp [abs_of_pos h]
    · simp [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hy0)]
  have hden_r : 0 < 1 + |y| := by positivity
  have hr_lt : ‖((x / (1 + |y|) : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hden_r, div_lt_one hden_r,
      ← sq_lt_sq₀ (abs_nonneg x) hden_r.le, sq_abs]
    nlinarith [sq_abs y, abs_pos.mpr hy0]
  let a₀ : Complex.UnitDisc := Complex.UnitDisc.mk ((x / (1 + |y|) : ℝ) : ℂ) hr_lt
  have hvp : (p * s)⁻¹ * p = s⁻¹ := by rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have hvq : (p * s)⁻¹ * q = s := by
    rw [show q = p * s ^ 2 by rw [hs, mul_inv_cancel_left], sq, mul_inv_rev, mul_assoc s⁻¹ p⁻¹,
      ← mul_assoc p⁻¹ p, inv_mul_cancel, one_mul, inv_mul_cancel_left]
  let w₀ : Circle := Circle.homeomorphSphere.symm ⟨(ε : ℂ) * Complex.I,
    mem_sphere_zero_iff_norm.mpr (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        ← Real.sqrt_sq_eq_abs, hε2, Real.sqrt_one])⟩
  refine ⟨unitDiscAutEquivProd.symm (w₀, 0) * unitDiscAutEquivProd.symm (1, a₀) *
      unitDiscAutEquivProd.symm ((p * s)⁻¹, 0), Subtype.ext ?_, Subtype.ext ?_⟩
  · simp only [unitDiscAutBoundaryPerm_mul, Equiv.Perm.mul_apply, coe_unitDiscAutBoundaryPerm_apply,
      unitDiscAutFormula_symm_apply, Complex.UnitDisc.coe_zero, sub_zero, map_zero, zero_mul,
      div_one, ← Circle.coe_mul, hvp, Circle.coe_one, one_mul, w₀, a₀,
      Circle.coe_homeomorphSphere_symm_apply, Complex.UnitDisc.coe_mk, Complex.conj_ofReal,
      hsinv_eq]
    simpa [sub_eq_add_neg] using moeb_boundary_conj_im hxy hy0 hε2 (σ := -1) (by norm_num) habs
  · simp only [unitDiscAutBoundaryPerm_mul, Equiv.Perm.mul_apply, coe_unitDiscAutBoundaryPerm_apply,
      unitDiscAutFormula_symm_apply, Complex.UnitDisc.coe_zero, sub_zero, map_zero, zero_mul,
      div_one, ← Circle.coe_mul, hvq, Circle.coe_one, one_mul, w₀, a₀,
      Circle.coe_homeomorphSphere_symm_apply, Complex.UnitDisc.coe_mk, Complex.conj_ofReal,
      hs_eq, Circle.coe_neg]
    simpa using moeb_boundary_conj_im hxy hy0 hε2 (σ := 1) (by norm_num) habs

/-- Canonical real-axis unit-disc automorphism fixing `1` and `-1` with positive boundary
multiplier `d > 0` at `1` (`z ↦ ((1 + d) z + (1 - d)) / ((1 + d) + (1 - d) z)`). -/
noncomputable def unitDiscAutOfPosMultiplier {d : ℝ} (hd : 0 < d) : unitDiscAut :=
  unitDiscAutEquivProd.symm (1, Complex.UnitDisc.mk (((d - 1) / (d + 1) : ℝ) : ℂ) (by
    have hd1_pos : (0 : ℝ) < d + 1 := by linarith
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hd1_pos, div_lt_one hd1_pos,
      abs_lt]
    constructor <;> linarith))

/-- Explicit formula for `unitDiscAutFormula (unitDiscAutOfPosMultiplier hd) z` for all `z : ℂ`. -/
theorem unitDiscAutFormula_unitDiscAutOfPosMultiplier {d : ℝ} (hd : 0 < d) (z : ℂ) :
    unitDiscAutFormula (unitDiscAutOfPosMultiplier hd) z =
      ((1 + (d : ℂ)) * z + (1 - (d : ℂ))) / ((1 + (d : ℂ)) + (1 - (d : ℂ)) * z) := by
  rw [unitDiscAutOfPosMultiplier, unitDiscAutFormula_symm_apply]
  simp only [Circle.coe_one, one_mul, Complex.UnitDisc.coe_mk, Complex.conj_ofReal]
  have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : d + 1 ≠ 0)
  rw [show z - (((d - 1) / (d + 1) : ℝ) : ℂ) = ((1 + (d : ℂ)) * z + (1 - (d : ℂ))) /
        ((d : ℂ) + 1) by push_cast; field_simp [hd1]; ring,
    show (1 : ℂ) - (((d - 1) / (d + 1) : ℝ) : ℂ) * z = ((1 + (d : ℂ)) + (1 - (d : ℂ)) * z) /
        ((d : ℂ) + 1) by push_cast; field_simp [hd1]; ring,
    div_div_div_cancel_right₀ hd1]

@[simp]
theorem unitDiscAutOfPosMultiplier_one : unitDiscAutOfPosMultiplier one_pos = 1 := by
  apply unitDiscAutEquivProd.injective
  rw [unitDiscAutEquivProd_one, unitDiscAutOfPosMultiplier, Equiv.apply_symm_apply]
  exact Prod.ext rfl (Complex.UnitDisc.coe_injective (by simp [Complex.UnitDisc.coe_zero]))

private lemma den_posMultiplier_ne_zero {d : ℝ} (hd : 0 < d) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (1 + (d : ℂ)) + (1 - (d : ℂ)) * z ≠ 0 := by
  have h1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : d + 1 ≠ 0)
  rw [show (1 + (d : ℂ)) + (1 - (d : ℂ)) * z =
      ((d : ℂ) + 1) * (1 - (((d - 1) / (d + 1) : ℝ) : ℂ) * z) by
      push_cast; field_simp [h1]; ring]
  refine mul_ne_zero h1 ?_
  have hr : ‖(((d - 1) / (d + 1) : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (show (0 : ℝ) < d + 1 by linarith), div_lt_one (by linarith), abs_lt]
    constructor <;> linarith
  simpa using one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz hr

/-- Multiplicativity of `unitDiscAutOfPosMultiplier`: `h_{d₁ d₂} = h_{d₁} * h_{d₂}`. -/
theorem unitDiscAutOfPosMultiplier_mul {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    unitDiscAutOfPosMultiplier (mul_pos hd₁ hd₂) =
      unitDiscAutOfPosMultiplier hd₁ * unitDiscAutOfPosMultiplier hd₂ := by
  apply Subtype.ext; ext z
  rw [coe_apply_eq_unitDiscAutFormula, Subgroup.coe_mul, Equiv.Perm.mul_apply,
    coe_apply_eq_unitDiscAutFormula, coe_apply_eq_unitDiscAutFormula,
    unitDiscAutFormula_unitDiscAutOfPosMultiplier (mul_pos hd₁ hd₂),
    unitDiscAutFormula_unitDiscAutOfPosMultiplier hd₁,
    unitDiscAutFormula_unitDiscAutOfPosMultiplier hd₂]
  have hne₂ := den_posMultiplier_ne_zero hd₂ z.norm_lt_one.le
  have hnum_alg :
      (1 + (d₁ : ℂ)) * (((1 + (d₂ : ℂ)) * (z : ℂ) + (1 - (d₂ : ℂ))) /
          ((1 + (d₂ : ℂ)) + (1 - (d₂ : ℂ)) * (z : ℂ))) + (1 - (d₁ : ℂ)) =
        2 * ((1 + (d₁ : ℂ) * (d₂ : ℂ)) * (z : ℂ) + (1 - (d₁ : ℂ) * (d₂ : ℂ))) /
          ((1 + (d₂ : ℂ)) + (1 - (d₂ : ℂ)) * (z : ℂ)) := by
    rw [mul_div_assoc', div_add' _ _ _ hne₂, div_eq_div_iff hne₂ hne₂]; ring
  have hden_alg :
      (1 + (d₁ : ℂ)) + (1 - (d₁ : ℂ)) *
          (((1 + (d₂ : ℂ)) * (z : ℂ) + (1 - (d₂ : ℂ))) /
            ((1 + (d₂ : ℂ)) + (1 - (d₂ : ℂ)) * (z : ℂ))) =
        2 * ((1 + (d₁ : ℂ) * (d₂ : ℂ)) + (1 - (d₁ : ℂ) * (d₂ : ℂ)) * (z : ℂ)) /
          ((1 + (d₂ : ℂ)) + (1 - (d₂ : ℂ)) * (z : ℂ)) := by
    rw [mul_div_assoc', add_div' _ _ _ hne₂, div_eq_div_iff hne₂ hne₂]; ring
  push_cast
  rw [hnum_alg, hden_alg, div_div_div_cancel_right₀ hne₂, mul_div_mul_left _ _ two_ne_zero]

/-- Integer-power law `(unitDiscAutOfPosMultiplier hd) ^ n = unitDiscAutOfPosMultiplier (d ^ n)`. -/
theorem unitDiscAutOfPosMultiplier_zpow {d : ℝ} (hd : 0 < d) (n : ℤ) :
    unitDiscAutOfPosMultiplier hd ^ n = unitDiscAutOfPosMultiplier (zpow_pos hd n) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, ih, ← unitDiscAutOfPosMultiplier_mul]; congr 1
  | pred k ih =>
      have hmul : unitDiscAutOfPosMultiplier (zpow_pos hd (-k - 1)) *
          unitDiscAutOfPosMultiplier hd = unitDiscAutOfPosMultiplier (zpow_pos hd (-k)) := by
        rw [← unitDiscAutOfPosMultiplier_mul]; congr 1
        rw [← zpow_add_one₀ hd.ne']; congr 1; ring
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ih, mul_inv_eq_iff_eq_mul]
      simpa [sub_eq_add_neg] using hmul.symm

/-- Boundary fixed points and derivatives of `unitDiscAutOfPosMultiplier hd` at `1` and `-1`. -/
theorem deriv_and_fixedPts_unitDiscAutOfPosMultiplier {d : ℝ} (hd : 0 < d) :
    unitDiscAutBoundaryPerm (unitDiscAutOfPosMultiplier hd) 1 = 1 ∧
      unitDiscAutBoundaryPerm (unitDiscAutOfPosMultiplier hd) (-1) = -1 ∧
      deriv (unitDiscAutFormula (unitDiscAutOfPosMultiplier hd)) 1 = (d : ℂ) ∧
      deriv (unitDiscAutFormula (unitDiscAutOfPosMultiplier hd)) (-1) = (d⁻¹ : ℂ) := by
  have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have h1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : d + 1 ≠ 0)
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, ?_, ?_⟩
  · rw [coe_unitDiscAutBoundaryPerm_apply, unitDiscAutFormula_unitDiscAutOfPosMultiplier hd]
    simp [Circle.coe_one]
  · rw [coe_unitDiscAutBoundaryPerm_apply, unitDiscAutFormula_unitDiscAutOfPosMultiplier hd]
    simp only [Circle.coe_neg, Circle.coe_one, mul_neg, mul_one]
    rw [show -((1 : ℂ) + (d : ℂ)) + (1 - (d : ℂ)) = -(2 * (d : ℂ)) by ring,
      show (1 : ℂ) + (d : ℂ) + -((1 : ℂ) - (d : ℂ)) = 2 * (d : ℂ) by ring,
      neg_div, div_self (mul_ne_zero two_ne_zero hd0)]
  · rw [deriv_unitDiscAutFormula _ norm_one.le, unitDiscAutOfPosMultiplier]
    simp only [Equiv.apply_symm_apply, Circle.coe_one, one_mul, Complex.UnitDisc.coe_mk,
      Complex.conj_ofReal, mul_one]
    have h2 : (1 : ℂ) - (((d - 1) / (d + 1) : ℝ) : ℂ) ≠ 0 := by
      rw [show (1 : ℂ) - (((d - 1) / (d + 1) : ℝ) : ℂ) = 2 / ((d : ℂ) + 1) by
        push_cast; field_simp [h1]; ring]
      exact div_ne_zero two_ne_zero h1
    push_cast; field_simp [h1, h2]; ring
  · rw [deriv_unitDiscAutFormula _ (by simp : ‖(-1 : ℂ)‖ ≤ 1), unitDiscAutOfPosMultiplier]
    simp only [Equiv.apply_symm_apply, Circle.coe_one, one_mul, Complex.UnitDisc.coe_mk,
      Complex.conj_ofReal, mul_neg, mul_one, sub_neg_eq_add]
    have h2 : (1 : ℂ) + (((d - 1) / (d + 1) : ℝ) : ℂ) ≠ 0 := by
      rw [show (1 : ℂ) + (((d - 1) / (d + 1) : ℝ) : ℂ) = 2 * (d : ℂ) / ((d : ℂ) + 1) by
        push_cast; field_simp [h1]; ring]
      exact div_ne_zero (mul_ne_zero two_ne_zero hd0) h1
    push_cast; field_simp [h1, h2, hd0]; ring

/-- When `d ≠ 1`, `unitDiscAutOfPosMultiplier hd` is hyperbolic with closed-disc fixed points `±1`.
-/
theorem isHyperbolicUnitDiscAut_unitDiscAutOfPosMultiplier {d : ℝ} (hd : 0 < d) (hd1 : d ≠ 1) :
    IsHyperbolicUnitDiscAut (unitDiscAutOfPosMultiplier hd) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1,
        unitDiscAutFormula (unitDiscAutOfPosMultiplier hd) z = z ↔ z = 1 ∨ z = -1 := by
  obtain ⟨hf1, hf_neg1, _, _⟩ := deriv_and_fixedPts_unitDiscAutOfPosMultiplier hd
  have hne1 : unitDiscAutOfPosMultiplier hd ≠ 1 := fun h ↦ by
    have h0 := congrArg (fun e ↦ unitDiscAutFormula e 0) h
    rw [unitDiscAutFormula_unitDiscAutOfPosMultiplier hd, unitDiscAutFormula_one, mul_zero,
      zero_add, div_eq_zero_iff] at h0
    rcases h0 with hnum | hden
    · exact hd1 (Complex.ofReal_injective (sub_eq_zero.mp hnum).symm)
    · exact (den_posMultiplier_ne_zero hd (by norm_num : ‖(0 : ℂ)‖ ≤ 1)) (by simpa using hden)
  have h1_ne_neg1 : (1 : Circle) ≠ -1 := fun h ↦ by
    have := congrArg Subtype.val h; norm_num at this
  refine ⟨isHyperbolicUnitDiscAut_iff.mpr ⟨fun hell ↦
    let ⟨_, hz⟩ := isEllipticUnitDiscAut_iff.mp hell
    hne1 (eq_one_of_fixedPt_unitDisc_of_fixedPt_boundary hz hf1), 1, -1, h1_ne_neg1, hf1, hf_neg1⟩,
    fun z hz ↦ ⟨fun hfix ↦ ?_, ?_⟩⟩
  · rw [unitDiscAutFormula_unitDiscAutOfPosMultiplier hd,
      div_eq_iff (den_posMultiplier_ne_zero hd (mem_closedBall_zero_iff.mp hz))] at hfix
    have hsq : ((1 : ℂ) - (d : ℂ)) * (z ^ 2 - 1) = 0 := by linear_combination -hfix
    exact sq_eq_one_iff.mp (sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left
      (sub_ne_zero.mpr (Complex.ofReal_injective.ne hd1.symm))))
  · rintro (rfl | rfl)
    · simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hf1
    · simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hf_neg1

/-- Canonical parabolic unit-disc automorphism fixing `1 : Circle` with imaginary Cayley shift
`β : ℝ` (`Γ(φ(z)) = Γ(z) + i β` where `Γ(z) = (1 + z) / (1 - z)`). -/
noncomputable def parabolicUnitDiscAut (β : ℝ) : unitDiscAut :=
  unitDiscAutEquivProd.symm
    (Circle.homeomorphSphere.symm ⟨(2 - Complex.I * (β : ℂ)) / (2 + Complex.I * (β : ℂ)),
        mem_sphere_zero_iff_norm.mpr (by
          have h1 : ‖(2 : ℂ) - Complex.I * (β : ℂ)‖ = Real.sqrt (4 + β ^ 2) := by
            rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
              Complex.sq_norm, Complex.normSq_apply]; simp; ring
          have h2 : ‖(2 : ℂ) + Complex.I * (β : ℂ)‖ = Real.sqrt (4 + β ^ 2) := by
            rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
              Complex.sq_norm, Complex.normSq_apply]; simp; ring
          rw [norm_div, h1, h2, div_self (Real.sqrt_pos.mpr (by positivity)).ne'])⟩,
     Complex.UnitDisc.mk (-Complex.I * (β : ℂ) / (2 - Complex.I * (β : ℂ))) (by
        have hden : 0 < ‖(2 : ℂ) - Complex.I * (β : ℂ)‖ :=
          norm_pos_iff.mpr fun h0 ↦ by have := congrArg Complex.re h0; simp at this
        rw [norm_div, div_lt_one hden, ← sq_lt_sq₀ (norm_nonneg _) hden.le, Complex.sq_norm,
          Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; simp))

private lemma two_sub_mul_one_sub_ne_zero (β : ℝ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    2 * Complex.I - (β : ℂ) * (1 - z) ≠ 0 := by
  by_cases hz1 : z = 1
  · subst hz1; simp
  · intro h0
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    have hdiv : (1 + z) / (1 - z) + 1 + (β : ℂ) * Complex.I = 0 := by
      rw [show (1 + z) / (1 - z) + 1 + (β : ℂ) * Complex.I =
          (-Complex.I) * (2 * Complex.I - (β : ℂ) * (1 - z)) / (1 - z) by
        field_simp [h1z]; ring_nf; simp [Complex.I_sq]; ring, h0, mul_zero, zero_div]
    have hre := congrArg Complex.re hdiv
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.zero_re] at hre
    have hpos : 0 ≤ ((1 + z) / (1 - z)).re := by
      rw [re_add_div_sub_of_norm_eq_one norm_one]
      have hz_le : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
      exact div_nonneg (sub_nonneg.mpr (by nlinarith [norm_nonneg z])) (sq_nonneg _)
    linarith

/-- Explicit rational formula for `unitDiscAutFormula (parabolicUnitDiscAut β) z` on
`closedBall (0 : ℂ) 1`. -/
theorem unitDiscAutFormula_parabolicUnitDiscAut (β : ℝ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    unitDiscAutFormula (parabolicUnitDiscAut β) z =
      1 - 2 * Complex.I * (1 - z) / (2 * Complex.I - (β : ℂ) * (1 - z)) := by
  rw [parabolicUnitDiscAut, unitDiscAutFormula_symm_apply]
  simp only [Circle.coe_homeomorphSphere_symm_apply, Complex.UnitDisc.coe_mk, map_div₀, map_mul,
    map_neg, Complex.conj_I, Complex.conj_ofReal, map_sub, Complex.conj_ofNat, neg_neg]
  have hm : (2 : ℂ) - Complex.I * (β : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hp : (2 : ℂ) + Complex.I * (β : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hd : 2 * Complex.I - (β : ℂ) * (1 - z) ≠ 0 := two_sub_mul_one_sub_ne_zero β hz
  rw [show (2 : ℂ) - -Complex.I * (β : ℂ) = 2 + Complex.I * (β : ℂ) by ring]
  have hs' : 2 + Complex.I * (β : ℂ) - Complex.I * (β : ℂ) * z ≠ 0 := by
    rw [show 2 + Complex.I * (β : ℂ) - Complex.I * (β : ℂ) * z =
        (-Complex.I) * (2 * Complex.I - (β : ℂ) * (1 - z)) by
      calc 2 + Complex.I * (β : ℂ) - Complex.I * (β : ℂ) * z
          = (-2) * Complex.I ^ 2 + Complex.I * (β : ℂ) * (1 - z) := by rw [Complex.I_sq]; ring
        _ = (-Complex.I) * (2 * Complex.I - (β : ℂ) * (1 - z)) := by ring]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hd
  have hden_ne : 1 - Complex.I * (β : ℂ) / (2 + Complex.I * (β : ℂ)) * z ≠ 0 := by
    rw [div_mul_eq_mul_div, one_sub_div hp]
    exact div_ne_zero hs' hp
  rw [mul_div_assoc', div_eq_iff hden_ne]
  field_simp [hm, hp, hd]; ring_nf; simp [Complex.I_sq]; ring

/-- Right-half-plane Cayley translation identity for `parabolicUnitDiscAut β` on `ball (0 : ℂ) 1`.
-/
theorem cayley_parabolicUnitDiscAut (β : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 + unitDiscAutFormula (parabolicUnitDiscAut β) z) /
        (1 - unitDiscAutFormula (parabolicUnitDiscAut β) z) =
      (1 + z) / (1 - z) + (β : ℂ) * Complex.I := by
  have hz_cl : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have h1z : 1 - z ≠ 0 := sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one hz
  have hd : 2 * Complex.I - (β : ℂ) * (1 - z) ≠ 0 := two_sub_mul_one_sub_ne_zero β hz_cl
  rw [unitDiscAutFormula_parabolicUnitDiscAut β hz_cl]
  have h1 : 1 + (1 - 2 * Complex.I * (1 - z) / (2 * Complex.I - (β : ℂ) * (1 - z))) =
      (2 * (2 * Complex.I - (β : ℂ) * (1 - z)) - 2 * Complex.I * (1 - z)) /
        (2 * Complex.I - (β : ℂ) * (1 - z)) := by
    rw [← add_sub_assoc, one_add_one_eq_two, sub_div, mul_div_cancel_right₀ _ hd]
  have h2 : 1 - (1 - 2 * Complex.I * (1 - z) / (2 * Complex.I - (β : ℂ) * (1 - z))) =
      (2 * Complex.I * (1 - z)) / (2 * Complex.I - (β : ℂ) * (1 - z)) := by
    rw [sub_sub_cancel]
  rw [h1, h2, div_div_div_cancel_right₀ hd]
  field_simp [h1z]; ring_nf; simp [Complex.I_sq]; ring

@[simp]
theorem parabolicUnitDiscAut_zero : parabolicUnitDiscAut 0 = 1 := by
  apply unitDiscAutEquivProd.injective
  rw [unitDiscAutEquivProd_one, parabolicUnitDiscAut, Equiv.apply_symm_apply]
  exact Prod.ext (Circle.ext (by simp [Circle.coe_homeomorphSphere_symm_apply]))
    (Complex.UnitDisc.coe_injective (by simp [Complex.UnitDisc.coe_zero]))

/-- Additivity of the parabolic one-parameter subgroup: `p_{β₁ + β₂} = p_{β₁} * p_{β₂}`. -/
theorem parabolicUnitDiscAut_add (β₁ β₂ : ℝ) :
    parabolicUnitDiscAut (β₁ + β₂) = parabolicUnitDiscAut β₁ * parabolicUnitDiscAut β₂ := by
  apply Subtype.ext; ext z
  have hz : (z : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr z.norm_lt_one
  have hw₂ := mapsTo_unitDiscAutFormula_ball (parabolicUnitDiscAut β₂) hz
  have heq_cayley :
      (1 + unitDiscAutFormula (parabolicUnitDiscAut (β₁ + β₂)) (z : ℂ)) /
        (1 - unitDiscAutFormula (parabolicUnitDiscAut (β₁ + β₂)) (z : ℂ)) =
      (1 + unitDiscAutFormula (parabolicUnitDiscAut β₁)
          (unitDiscAutFormula (parabolicUnitDiscAut β₂) (z : ℂ))) /
        (1 - unitDiscAutFormula (parabolicUnitDiscAut β₁)
          (unitDiscAutFormula (parabolicUnitDiscAut β₂) (z : ℂ))) := by
    rw [cayley_parabolicUnitDiscAut (β₁ + β₂) hz, cayley_parabolicUnitDiscAut β₁ hw₂,
      cayley_parabolicUnitDiscAut β₂ hz]
    push_cast; ring
  rw [div_eq_div_iff
    (sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one (mapsTo_unitDiscAutFormula_ball _ hz))
    (sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one (mapsTo_unitDiscAutFormula_ball _ hw₂))]
    at heq_cayley
  rw [coe_apply_eq_unitDiscAutFormula, Subgroup.coe_mul, Equiv.Perm.mul_apply,
    coe_apply_eq_unitDiscAutFormula, coe_apply_eq_unitDiscAutFormula]
  linear_combination (1 / 2 : ℂ) * heq_cayley

/-- Integer-power law `(parabolicUnitDiscAut β) ^ n = parabolicUnitDiscAut (n * β)`. -/
theorem parabolicUnitDiscAut_zpow (β : ℝ) (n : ℤ) :
    parabolicUnitDiscAut β ^ n = parabolicUnitDiscAut ((n : ℝ) * β) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
      rw [zpow_add_one, ih, ← parabolicUnitDiscAut_add]; congr 1; push_cast; ring
  | pred k ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ih, mul_inv_eq_iff_eq_mul,
        ← parabolicUnitDiscAut_add]; congr 1; push_cast; ring

/-- When `β ≠ 0`, `parabolicUnitDiscAut β` is parabolic with unique closed-disc fixed point `1`
and `deriv (unitDiscAutFormula (parabolicUnitDiscAut β)) 1 = 1`. -/
theorem isParabolicUnitDiscAut_parabolicUnitDiscAut {β : ℝ} (hβ : β ≠ 0) :
    IsParabolicUnitDiscAut (parabolicUnitDiscAut β) ∧
      deriv (unitDiscAutFormula (parabolicUnitDiscAut β)) 1 = 1 ∧
      ∀ z ∈ closedBall (0 : ℂ) 1,
        unitDiscAutFormula (parabolicUnitDiscAut β) z = z ↔ z = 1 := by
  have hfix1 : unitDiscAutBoundaryPerm (parabolicUnitDiscAut β) 1 = 1 := Subtype.ext (by
    rw [coe_unitDiscAutBoundaryPerm_apply,
      unitDiscAutFormula_parabolicUnitDiscAut β (sphere_subset_closedBall (1 : Circle).property)]
    simp [Circle.coe_one])
  have hfix_cl : ∀ z ∈ closedBall (0 : ℂ) 1,
      unitDiscAutFormula (parabolicUnitDiscAut β) z = z ↔ z = 1 := fun z hz ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ by
      simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hfix1⟩
    by_contra hz1
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    have hd : 2 * Complex.I - (β : ℂ) * (1 - z) ≠ 0 := two_sub_mul_one_sub_ne_zero β hz
    rw [unitDiscAutFormula_parabolicUnitDiscAut β hz] at h
    have h' : 2 * Complex.I * (1 - z) / (2 * Complex.I - (β : ℂ) * (1 - z)) = 1 - z := by
      linear_combination -h
    rw [div_eq_iff hd] at h'
    rcases mul_eq_zero.mp (show (β : ℂ) * (1 - z) ^ 2 = 0 by linear_combination h') with hb0 | hsq
    · exact hβ (Complex.ofReal_eq_zero.mp hb0)
    · exact h1z (sq_eq_zero_iff.mp hsq)
  have hne1 : parabolicUnitDiscAut β ≠ 1 := fun h ↦ zero_ne_one
    ((hfix_cl 0 (mem_closedBall_zero_iff.mpr (by norm_num))).mp (by rw [h, unitDiscAutFormula_one]))
  have hderiv1 : deriv (unitDiscAutFormula (parabolicUnitDiscAut β)) 1 = 1 := by
    rw [deriv_unitDiscAutFormula _ norm_one.le, parabolicUnitDiscAut]
    simp only [Equiv.apply_symm_apply, Circle.coe_homeomorphSphere_symm_apply,
      Complex.UnitDisc.coe_mk, map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      map_sub, Complex.conj_ofNat, mul_one, neg_neg]
    have hm : (2 : ℂ) - Complex.I * (β : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    have hp : (2 : ℂ) + Complex.I * (β : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    rw [show (2 : ℂ) - -Complex.I * (β : ℂ) = 2 + Complex.I * (β : ℂ) by ring]
    have h1n : (1 : ℂ) - Complex.I * (β : ℂ) / (2 + Complex.I * (β : ℂ)) *
        (-Complex.I * (β : ℂ) / (2 - Complex.I * (β : ℂ))) =
        4 / ((2 + Complex.I * (β : ℂ)) * (2 - Complex.I * (β : ℂ))) := by
      rw [div_mul_div_comm, one_sub_div (mul_ne_zero hp hm),
        div_eq_div_iff (mul_ne_zero hp hm) (mul_ne_zero hp hm)]
      ring_nf
    have h1d : (1 : ℂ) - Complex.I * (β : ℂ) / (2 + Complex.I * (β : ℂ)) =
        2 / (2 + Complex.I * (β : ℂ)) := by
      rw [one_sub_div hp]; ring
    rw [h1n, h1d, div_pow, show (2 : ℂ) ^ 2 = 4 by norm_num]
    field_simp [hp, hm]
  exact ⟨isParabolicUnitDiscAut_iff.mpr
      ⟨fun hell ↦ let ⟨_, hz⟩ := isEllipticUnitDiscAut_iff.mp hell
        hne1 (eq_one_of_fixedPt_unitDisc_of_fixedPt_boundary hz hfix1),
        1, hfix1, fun p hp ↦ Subtype.ext
          ((hfix_cl (p : ℂ) (sphere_subset_closedBall p.property)).mp (by
            simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hp))⟩,
    hderiv1, hfix_cl⟩

/-- Classification of automorphisms fixing both `1 : Circle` and `-1 : Circle`: every such
automorphism equals `unitDiscAutOfPosMultiplier hd` for some `d > 0`. -/
theorem exists_eq_unitDiscAutOfPosMultiplier_of_fixes_one_neg_one {e : unitDiscAut}
    (h1 : unitDiscAutBoundaryPerm e 1 = 1) (hneg1 : unitDiscAutBoundaryPerm e (-1) = -1) :
    ∃ d : ℝ, ∃ hd : 0 < d, e = unitDiscAutOfPosMultiplier hd := by
  set u : Circle := (unitDiscAutEquivProd e).1
  set a : ℂ := ((unitDiscAutEquivProd e).2 : ℂ)
  have ha_lt : ‖a‖ < 1 := (unitDiscAutEquivProd e).2.norm_lt_one
  have hd1 : 1 - starRingEnd ℂ a ≠ 0 := by
    simpa using one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one norm_one.le ha_lt
  have hd2 : 1 + starRingEnd ℂ a ≠ 0 := by
    simpa [sub_neg_eq_add] using one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (by simp : ‖(-1 : ℂ)‖ ≤ 1) ha_lt
  have hc1 : (u : ℂ) * (1 - a) = 1 - starRingEnd ℂ a := by
    have h := congrArg Subtype.val h1
    rw [coe_unitDiscAutBoundaryPerm_apply, unitDiscAutFormula_apply, Circle.coe_one, mul_one,
      mul_div_assoc', div_eq_iff hd1, one_mul] at h; exact h
  have hc2 : (u : ℂ) * (1 + a) = 1 + starRingEnd ℂ a := by
    have h := congrArg Subtype.val hneg1
    rw [coe_unitDiscAutBoundaryPerm_apply, unitDiscAutFormula_apply, Circle.coe_neg,
      Circle.coe_one, mul_neg, mul_one, sub_neg_eq_add, mul_div_assoc', div_eq_iff hd2] at h
    linear_combination -h
  have hu : (u : ℂ) = 1 := by linear_combination (1 / 2 : ℂ) * (hc1 + hc2)
  have ha_im : a.im = 0 := Complex.conj_eq_iff_im.mp (by rw [hu] at hc1; linear_combination hc1)
  have ha_eq : a = (a.re : ℂ) := by apply Complex.ext <;> simp [ha_im]
  have hare_bounds := abs_lt.mp (show |a.re| < 1 by
    rwa [ha_eq, Complex.norm_real, Real.norm_eq_abs] at ha_lt)
  let d : ℝ := (1 + a.re) / (1 - a.re)
  have hd_pos : 0 < d := div_pos (by linarith) (by linarith)
  refine ⟨d, hd_pos, unitDiscAutEquivProd.injective ?_⟩
  rw [unitDiscAutOfPosMultiplier, Equiv.apply_symm_apply]
  refine Prod.ext (Circle.ext hu) (Complex.UnitDisc.coe_injective ?_)
  have hd_val : (((d - 1) / (d + 1) : ℝ) : ℂ) = a := by
    rw [ha_eq]; congr 1; dsimp only [d]
    have h1a : 1 - a.re ≠ 0 := by linarith
    have h2 : (1 + a.re) / (1 - a.re) + 1 ≠ 0 := by
      rw [show (1 + a.re) / (1 - a.re) + 1 = 2 / (1 - a.re) by field_simp [h1a]; ring]; positivity
    field_simp [h1a, h2]; ring
  exact hd_val.symm

/-- **Hyperbolic normal form and explicit iterate formula**: if `e` fixes `1` and `-1` on `Circle`
and satisfies `‖deriv (unitDiscAutFormula e) 1‖ < 1`, then there is a unique `d ∈ Ioo (0 : ℝ) 1`
such that for all `n : ℤ` and `z : ℂ`,
`unitDiscAutFormula (e ^ n) z = ((1 + d ^ n) * z + (1 - d ^ n)) / ((1 + d ^ n) + (1 - d ^ n) * z)`.
-/
theorem hyperbolic_normal_form_of_fixes_one_neg_one {e : unitDiscAut}
    (h1 : unitDiscAutBoundaryPerm e 1 = 1) (hneg1 : unitDiscAutBoundaryPerm e (-1) = -1)
    (hd_lt : ‖deriv (unitDiscAutFormula e) 1‖ < 1) :
    ∃! d : ℝ, d ∈ Ioo (0 : ℝ) 1 ∧
      ∀ (n : ℤ) (z : ℂ),
        unitDiscAutFormula (e ^ n) z =
          ((1 + (d : ℂ) ^ n) * z + (1 - (d : ℂ) ^ n)) /
            ((1 + (d : ℂ) ^ n) + (1 - (d : ℂ) ^ n) * z) := by
  obtain ⟨d, hd_pos, rfl⟩ := exists_eq_unitDiscAutOfPosMultiplier_of_fixes_one_neg_one h1 hneg1
  obtain ⟨_, _, hderiv1, _⟩ := deriv_and_fixedPts_unitDiscAutOfPosMultiplier hd_pos
  have hd_lt1 : d < 1 := by rwa [hderiv1, Complex.norm_real, Real.norm_of_nonneg hd_pos.le] at hd_lt
  refine ⟨d, ⟨⟨hd_pos, hd_lt1⟩, fun n z ↦ ?_⟩, fun d' ⟨hd'_mem, hd'_eq⟩ ↦ ?_⟩
  · rw [unitDiscAutOfPosMultiplier_zpow hd_pos n,
      unitDiscAutFormula_unitDiscAutOfPosMultiplier (zpow_pos hd_pos n)]
    simp [Complex.ofReal_zpow]
  · have h0 := hd'_eq 1 0
    rw [zpow_one, unitDiscAutFormula_unitDiscAutOfPosMultiplier hd_pos] at h0
    simp only [zpow_one, mul_zero, zero_add, add_zero] at h0
    have hden1 : (1 : ℂ) + (d : ℂ) ≠ 0 := by
      simpa using (Complex.ofReal_ne_zero.mpr (by linarith) : ((1 + d : ℝ) : ℂ) ≠ 0)
    have hden2 : (1 : ℂ) + (d' : ℂ) ≠ 0 := by
      simpa using (Complex.ofReal_ne_zero.mpr (by linarith [hd'_mem.1]) : ((1 + d' : ℝ) : ℂ) ≠ 0)
    rw [div_eq_div_iff hden1 hden2] at h0
    exact Complex.ofReal_injective (sub_eq_zero.mp
      ((mul_eq_zero.mp (show (2 : ℂ) * ((d' : ℂ) - (d : ℂ)) = 0 by linear_combination h0))
        |>.resolve_left two_ne_zero))

/-- Every hyperbolic `e : unitDiscAut` is conjugate in `unitDiscAut` to a hyperbolic automorphism
fixing `1` and `-1` on `Circle` with `‖deriv (unitDiscAutFormula (g * e * g⁻¹)) 1‖ < 1`. -/
theorem exists_conj_fixing_one_neg_one_of_isHyperbolicUnitDiscAut {e : unitDiscAut}
    (he : IsHyperbolicUnitDiscAut e) :
    ∃ g : unitDiscAut,
      IsHyperbolicUnitDiscAut (g * e * g⁻¹) ∧
        unitDiscAutBoundaryPerm (g * e * g⁻¹) 1 = 1 ∧
        unitDiscAutBoundaryPerm (g * e * g⁻¹) (-1) = -1 ∧
        ‖deriv (unitDiscAutFormula (g * e * g⁻¹)) 1‖ < 1 := by
  obtain ⟨_, p, q, hpq, hp, hq⟩ := isHyperbolicUnitDiscAut_iff.mp he
  obtain ⟨g₀, hg₀p, hg₀q⟩ := exists_unitDiscAut_boundary_eq_one_neg_one hpq
  let e₀ : unitDiscAut := g₀ * e * g₀⁻¹
  have he₀_hyp : IsHyperbolicUnitDiscAut e₀ := (isHyperbolicUnitDiscAut_conj_iff g₀ e).mpr he
  have he₀_1 : unitDiscAutBoundaryPerm e₀ 1 = 1 := by
    rw [← hg₀p]; simp only [e₀, unitDiscAutBoundaryPerm_mul, Equiv.Perm.mul_apply]
    rw [← unitDiscAutBoundaryPerm_symm, Equiv.symm_apply_apply, hp]
  have he₀_neg1 : unitDiscAutBoundaryPerm e₀ (-1) = -1 := by
    rw [← hg₀q]; simp only [e₀, unitDiscAutBoundaryPerm_mul, Equiv.Perm.mul_apply]
    rw [← unitDiscAutBoundaryPerm_symm, Equiv.symm_apply_apply, hq]
  obtain ⟨d, hd_pos, he₀_eq⟩ :=
    exists_eq_unitDiscAutOfPosMultiplier_of_fixes_one_neg_one he₀_1 he₀_neg1
  have hd_ne1 : d ≠ 1 := fun hd1 ↦ by
    subst hd1; rw [unitDiscAutOfPosMultiplier_one] at he₀_eq
    exact (ne_one_of_not_elliptic (isHyperbolicUnitDiscAut_iff.mp he₀_hyp).1) he₀_eq
  obtain ⟨_, _, hd1_val, hd_neg1_val⟩ := deriv_and_fixedPts_unitDiscAutOfPosMultiplier hd_pos
  rcases lt_or_gt_of_ne hd_ne1 with hlt | hgt
  · refine ⟨g₀, he₀_hyp, he₀_1, he₀_neg1, ?_⟩
    change ‖deriv (unitDiscAutFormula e₀) 1‖ < 1
    rw [he₀_eq, hd1_val, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]; exact hlt
  · obtain ⟨g₁, hg₁q, hg₁p⟩ := exists_unitDiscAut_boundary_eq_one_neg_one hpq.symm
    let e₁ : unitDiscAut := g₁ * e * g₁⁻¹
    have he₁_hyp : IsHyperbolicUnitDiscAut e₁ := (isHyperbolicUnitDiscAut_conj_iff g₁ e).mpr he
    have he₁_1 : unitDiscAutBoundaryPerm e₁ 1 = 1 := by
      rw [← hg₁q]; simp only [e₁, unitDiscAutBoundaryPerm_mul, Equiv.Perm.mul_apply]
      rw [← unitDiscAutBoundaryPerm_symm, Equiv.symm_apply_apply, hq]
    have he₁_neg1 : unitDiscAutBoundaryPerm e₁ (-1) = -1 := by
      rw [← hg₁p]; simp only [e₁, unitDiscAutBoundaryPerm_mul, Equiv.Perm.mul_apply]
      rw [← unitDiscAutBoundaryPerm_symm, Equiv.symm_apply_apply, hp]
    let h : unitDiscAut := g₁ * g₀⁻¹
    have hh_neg1 : unitDiscAutFormula h (-1) = 1 := by
      simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val
        (show unitDiscAutBoundaryPerm h (-1) = 1 by
          rw [← hg₀q]; simp only [h, unitDiscAutBoundaryPerm_mul, Equiv.Perm.mul_apply]
          rw [← unitDiscAutBoundaryPerm_symm, Equiv.symm_apply_apply, hg₁q])
    have hh_inv1 : unitDiscAutFormula h⁻¹ 1 = -1 := by
      conv_lhs => rw [← hh_neg1]
      exact unitDiscAutFormula_inv h (by simp)
    have hh_inv_d := deriv_unitDiscAutFormula_inv h (by simp : ‖(-1 : ℂ)‖ ≤ 1)
    rw [hh_neg1] at hh_inv_d
    have h_conj_deriv : deriv (unitDiscAutFormula e₁) 1 = (d⁻¹ : ℂ) := by
      have he₁_h : e₁ = h * e₀ * h⁻¹ := by simp [e₁, e₀, h, mul_assoc]
      have he₀_neg1_c : unitDiscAutFormula e₀ (-1) = -1 := by
        simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val he₀_neg1
      have hh_d_ne : deriv (unitDiscAutFormula h) (-1) ≠ 0 :=
        norm_pos_iff.mp (norm_deriv_unitDiscAutFormula_pos h (by simp : ‖(-1 : ℂ)‖ ≤ 1))
      have hd_ne_c : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
      rw [he₁_h, deriv_unitDiscAutFormula_mul (h * e₀) h⁻¹ norm_one.le, hh_inv1,
        deriv_unitDiscAutFormula_mul h e₀ (by simp : ‖(-1 : ℂ)‖ ≤ 1), he₀_neg1_c,
        hh_inv_d, he₀_eq, hd_neg1_val]
      field_simp [hh_d_ne, hd_ne_c]
    refine ⟨g₁, he₁_hyp, he₁_1, he₁_neg1, ?_⟩
    rw [h_conj_deriv, norm_inv, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
    exact inv_lt_one_of_one_lt₀ hgt

/-- Every parabolic `e : unitDiscAut` is conjugate in `unitDiscAut` to a parabolic automorphism
fixing `1 : Circle`. -/
theorem exists_conj_fixing_one_of_isParabolicUnitDiscAut {e : unitDiscAut}
    (he : IsParabolicUnitDiscAut e) :
    ∃ g : unitDiscAut,
      IsParabolicUnitDiscAut (g * e * g⁻¹) ∧ unitDiscAutBoundaryPerm (g * e * g⁻¹) 1 = 1 := by
  obtain ⟨_, p, hp, _⟩ := isParabolicUnitDiscAut_iff.mp he
  let g : unitDiscAut := unitDiscAutEquivProd.symm (p⁻¹, 0)
  have hgp : unitDiscAutBoundaryPerm g p = 1 := Subtype.ext (by
    rw [coe_unitDiscAutBoundaryPerm_apply, Circle.coe_one]; simp [g])
  refine ⟨g, (isParabolicUnitDiscAut_conj_iff g e).mpr he, ?_⟩
  rw [← hgp]; simp only [unitDiscAutBoundaryPerm_mul, Equiv.Perm.mul_apply]
  rw [← unitDiscAutBoundaryPerm_symm, Equiv.symm_apply_apply, hp]

/-- Classification of parabolic automorphisms fixing `1 : Circle`: every such `e` equals
`parabolicUnitDiscAut β` for some `β ≠ 0`. -/
theorem exists_eq_parabolicUnitDiscAut_of_fixes_one {e : unitDiscAut}
    (he : IsParabolicUnitDiscAut e) (h1 : unitDiscAutBoundaryPerm e 1 = 1) :
    ∃ β : ℝ, β ≠ 0 ∧ e = parabolicUnitDiscAut β := by
  set u : Circle := (unitDiscAutEquivProd e).1
  set a : Complex.UnitDisc := (unitDiscAutEquivProd e).2
  have he_ne_ell : ¬ IsEllipticUnitDiscAut e := (isParabolicUnitDiscAut_iff.mp he).1
  have he_ne1 : e ≠ 1 := ne_one_of_not_elliptic he_ne_ell
  have ha0 : a ≠ 0 := fun h0 ↦ by
    have h1c := congrArg Subtype.val h1
    rw [coe_unitDiscAutBoundaryPerm_apply, unitDiscAutFormula_apply] at h1c
    change ((unitDiscAutEquivProd e).1 : ℂ) *
      ((1 - ((unitDiscAutEquivProd e).2 : ℂ)) /
        (1 - starRingEnd ℂ ((unitDiscAutEquivProd e).2 : ℂ) * 1)) = (1 : Circle) at h1c
    rw [show (unitDiscAutEquivProd e).2 = a from rfl, h0] at h1c
    simp only [Circle.coe_one, Complex.UnitDisc.coe_zero, sub_zero, map_zero, div_one,
      mul_one] at h1c
    exact he_ne1 (unitDiscAutEquivProd.injective
      ((Prod.ext (Circle.ext h1c) h0).trans unitDiscAutEquivProd_one.symm))
  obtain ⟨s, hs⟩ := Circle.exists_pow_nat_eq u two_ne_zero
  have ha_pos : 0 < ‖(a : ℂ)‖ := norm_pos_iff.mpr (Complex.UnitDisc.coe_eq_zero.not.mpr ha0)
  have hca_ne : starRingEnd ℂ (a : ℂ) ≠ 0 :=
    star_ne_zero.mpr (Complex.UnitDisc.coe_eq_zero.not.mpr ha0)
  have hdisc : ‖(a : ℂ)‖ ^ 2 - (s : ℂ).im ^ 2 = 0 := by
    rcases lt_trichotomy (‖(a : ℂ)‖ ^ 2 - (s : ℂ).im ^ 2) 0 with hlt | heq | hgt
    · exact (he_ne_ell (isElliptic_of_disc_lt hs ha0 hlt)).elim
    · exact heq
    · exact (not_parabolic_of_hyperbolic (isHyperbolic_of_disc_gt he_ne1 hs ha0 hgt) he).elim
  have h1_sq := (fixedPt_unitDiscAutFormula_iff_sq_eq hs ha0
    (sphere_subset_closedBall (1 : Circle).property)).mp (by
      simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val h1)
  rw [Circle.coe_one, hdisc, Complex.ofReal_zero, zero_mul, sq_eq_zero_iff] at h1_sq
  have hca_eq : starRingEnd ℂ (a : ℂ) = -Complex.I * ((s : ℂ).im : ℂ) * (s : ℂ) := by
    have h1_sq' : 1 + Complex.I * ((s : ℂ).im : ℂ) * (s : ℂ) / starRingEnd ℂ (a : ℂ) = 0 := h1_sq
    have hmul := (div_eq_iff hca_ne).mp (eq_neg_of_add_eq_zero_right h1_sq')
    rw [neg_one_mul] at hmul
    linear_combination hmul
  let sc : ℂ := (s : ℂ)
  have ha_eq : (a : ℂ) = Complex.I * ((s : ℂ).im : ℂ) * starRingEnd ℂ sc := by
    simpa [sc, map_mul, map_neg] using congrArg (starRingEnd ℂ) hca_eq
  have hs_re_ne : (s : ℂ).re ≠ 0 := fun h0 ↦ by
    have : (s : ℂ).re ^ 2 = 1 - ‖(a : ℂ)‖ ^ 2 := by nlinarith [Circle.re_sq_add_im_sq s, hdisc]
    rw [h0] at this; linarith [one_sub_sq_norm_pos_of_norm_lt_one a.norm_lt_one]
  have hs_im_ne : (s : ℂ).im ≠ 0 := fun h0 ↦ by rw [h0] at hdisc; nlinarith [sq_pos_of_pos ha_pos]
  let β : ℝ := -2 * (s : ℂ).im / (s : ℂ).re
  refine ⟨β, div_ne_zero (mul_ne_zero (by norm_num) hs_im_ne) hs_re_ne,
    unitDiscAutEquivProd.injective ?_⟩
  rw [parabolicUnitDiscAut, Equiv.apply_symm_apply]
  have hc_ne : ((s : ℂ).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_re_ne
  have hs_decomp : sc = ((s : ℂ).re : ℂ) + ((s : ℂ).im : ℂ) * Complex.I :=
    (Complex.re_add_im sc).symm
  have hcs_decomp : starRingEnd ℂ sc = ((s : ℂ).re : ℂ) - ((s : ℂ).im : ℂ) * Complex.I := by
    conv_lhs => rw [hs_decomp]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_eq_add_neg]
  have hsc_ne : sc ≠ 0 := s.coe_ne_zero
  have hcsc_ne : starRingEnd ℂ sc ≠ 0 := star_ne_zero.mpr hsc_ne
  have hsc_mul : sc * starRingEnd ℂ sc = 1 := by
    dsimp only [sc]; rw [mul_comm, Complex.conj_mul', Circle.norm_coe]; norm_num
  have h2m : (2 : ℂ) - Complex.I * (β : ℂ) = 2 * sc / ((s : ℂ).re : ℂ) := by
    dsimp only [β]; push_cast; field_simp [hc_ne]
    rw [hs_decomp]; ring_nf
  have h2p : (2 : ℂ) + Complex.I * (β : ℂ) = 2 * starRingEnd ℂ sc / ((s : ℂ).re : ℂ) := by
    dsimp only [β]; push_cast; field_simp [hc_ne]
    rw [hcs_decomp]; ring_nf
  refine Prod.ext (Circle.ext ?_) (Complex.UnitDisc.coe_injective ?_)
  · have hu_eq : (u : ℂ) = (2 - Complex.I * (β : ℂ)) / (2 + Complex.I * (β : ℂ)) := by
      rw [show (u : ℂ) = sc ^ 2 by dsimp only [sc]; rw [← hs, Circle.coe_pow], h2m, h2p,
        div_div_div_cancel_right₀ hc_ne]
      field_simp [hcsc_ne]
      exact hsc_mul
    change (u : ℂ) = (Circle.homeomorphSphere.symm ⟨(2 - Complex.I * (β : ℂ)) /
        (2 + Complex.I * (β : ℂ)), _⟩ : ℂ)
    rw [Circle.coe_homeomorphSphere_symm_apply]
    exact hu_eq
  · have ha_rhs : (a : ℂ) = -Complex.I * (β : ℂ) / (2 - Complex.I * (β : ℂ)) := by
      rw [ha_eq, h2m]; dsimp only [β]; push_cast
      field_simp [hc_ne, hsc_ne]
      linear_combination hsc_mul
    change (a : ℂ) = (Complex.UnitDisc.mk (-Complex.I * (β : ℂ) / (2 - Complex.I * (β : ℂ)))
      (ha_rhs ▸ a.norm_lt_one) : ℂ)
    rw [Complex.UnitDisc.coe_mk]
    exact ha_rhs

/-- **Parabolic normal form, Cayley translation, explicit iterate formula, and defect identity**
for a parabolic automorphism `e : unitDiscAut` fixing `1 : Circle`. -/
theorem parabolic_normal_form_of_fixes_one {e : unitDiscAut}
    (he : IsParabolicUnitDiscAut e) (h1 : unitDiscAutBoundaryPerm e 1 = 1) :
    let Γ : ℂ → ℂ := fun z ↦ (1 + z) / (1 - z)
    ∃! β : ℝ, β ≠ 0 ∧
      (∀ (n : ℤ), ∀ z ∈ ball (0 : ℂ) 1,
        Γ (unitDiscAutFormula (e ^ n) z) = Γ z + (n : ℂ) * (β : ℂ) * Complex.I) ∧
      (∀ (n : ℤ), ∀ z ∈ closedBall (0 : ℂ) 1,
        unitDiscAutFormula (e ^ n) z =
          1 - 2 * Complex.I * (1 - z) / (2 * Complex.I - (n : ℂ) * (β : ℂ) * (1 - z))) ∧
      (∀ (n : ℤ), ∀ z ∈ ball (0 : ℂ) 1,
        1 - ‖unitDiscAutFormula (e ^ n) z‖ ^ 2 =
          4 * (Γ z).re / (((n : ℝ) * β + (Γ z).im) ^ 2 + (1 + (Γ z).re) ^ 2)) := by
  intro Γ
  obtain ⟨β, hβ, rfl⟩ := exists_eq_parabolicUnitDiscAut_of_fixes_one he h1
  refine ⟨β, ⟨hβ, fun n z hz ↦ ?_, fun n z hz ↦ ?_, fun n z hz ↦ ?_⟩,
    fun β' ⟨_, hcay', _, _⟩ ↦ ?_⟩
  · rw [parabolicUnitDiscAut_zpow]
    simpa [Γ, mul_assoc] using cayley_parabolicUnitDiscAut ((n : ℝ) * β) hz
  · rw [parabolicUnitDiscAut_zpow]
    simpa [mul_assoc] using unitDiscAutFormula_parabolicUnitDiscAut ((n : ℝ) * β) hz
  · set w : ℂ := unitDiscAutFormula (parabolicUnitDiscAut β ^ n) z
    have h1w : 1 - w ≠ 0 :=
      sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one (mapsTo_unitDiscAutFormula_ball _ hz)
    set W : ℂ := Γ w
    have hW_eq : W = Γ z + (((n : ℝ) * β : ℝ) : ℂ) * Complex.I := by
      dsimp only [W, w, Γ]; rw [parabolicUnitDiscAut_zpow]
      exact cayley_parabolicUnitDiscAut ((n : ℝ) * β) hz
    have hW_re : W.re = (Γ z).re := by rw [hW_eq]; simp
    have hW_im : W.im = (n : ℝ) * β + (Γ z).im := by rw [hW_eq]; simp [add_comm]
    have hw_inv : w = (W - 1) / (W + 1) := by
      dsimp only [W, Γ]
      have hden : (1 + w) / (1 - w) + 1 ≠ 0 := by
        rw [show (1 + w) / (1 - w) + 1 = 2 / (1 - w) by field_simp [h1w]; ring]
        exact div_ne_zero two_ne_zero h1w
      field_simp [h1w, hden]; ring
    have hWp1_sq : ‖W + 1‖ ^ 2 = W.im ^ 2 + (1 + W.re) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hWm1_sq : ‖W - 1‖ ^ 2 = (W.re - 1) ^ 2 + W.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hΓ_re_nn : 0 ≤ (Γ z).re := by
      dsimp only [Γ]; rw [re_add_div_sub_of_norm_eq_one norm_one]
      exact div_nonneg
        (sub_nonneg.mpr (by nlinarith [(mem_ball_zero_iff.mp hz).le, norm_nonneg z]))
        (sq_nonneg _)
    have hWp1_pos : 0 < ‖W + 1‖ ^ 2 := by rw [hWp1_sq, hW_re]; positivity
    rw [hw_inv, norm_div, div_pow, one_sub_div hWp1_pos.ne', hWp1_sq, hWm1_sq, hW_re, hW_im]
    congr 1; ring
  · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have him := congrArg Complex.im (hcay' 1 0 h0)
    dsimp only [Γ] at him
    rw [zpow_one, cayley_parabolicUnitDiscAut β h0] at him
    simp at him; exact him.symm

end NormalForms

/-! ### Section 4: Fixed Points, Closed-Disc Convergence, and Boundary Orbits -/

section DynamicsAndOrbits

private lemma conj_zpow_apply (g h : unitDiscAut) (n : ℤ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    unitDiscAutFormula ((g⁻¹ * h * g) ^ n) z =
      unitDiscAutFormula g⁻¹ (unitDiscAutFormula (h ^ n) (unitDiscAutFormula g z)) := by
  have hconj : (g⁻¹ * h * g) ^ n = g⁻¹ * (h ^ n) * g := by
    simpa [MulAut.conj_apply] using (map_zpow (MulAut.conj g⁻¹) h n).symm
  rw [hconj, unitDiscAutFormula_mul (g⁻¹ * h ^ n) g hz,
    unitDiscAutFormula_mul g⁻¹ (h ^ n) (mapsTo_unitDiscAutFormula_closedBall g hz)]

private lemma tendsto_zpow_atTop_zero {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    Tendsto (fun n : ℤ ↦ (d : ℂ) ^ n) atTop (𝓝 0) := by
  have hnat : Tendsto (fun k : ℕ ↦ (d : ℂ) ^ k) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ ↦ ((d ^ k : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one hd0.le hd1)
    simpa only [Complex.ofReal_zero, Complex.ofReal_pow] using ht
  have htoNat : Tendsto Int.toNat atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨(b : ℤ), fun a ha ↦ by omega⟩
  refine (hnat.comp htoNat).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with n hn
  simp only [Function.comp_apply]
  conv_rhs => rw [← Int.toNat_of_nonneg hn]
  rw [zpow_natCast]

private lemma tendsto_hyperbolic_model_atTop {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    {z : ℂ} (hz : z ≠ -1) :
    Tendsto (fun n : ℤ ↦ unitDiscAutFormula (unitDiscAutOfPosMultiplier hd0 ^ n) z)
      atTop (𝓝 1) := by
  have h1z : (1 : ℂ) + z ≠ 0 := fun h ↦ hz (by linear_combination h)
  have hdn := tendsto_zpow_atTop_zero hd0 hd1
  have hnum : Tendsto (fun n : ℤ ↦ (1 + (d : ℂ) ^ n) * z + (1 - (d : ℂ) ^ n))
      atTop (𝓝 ((1 + 0) * z + (1 - 0))) :=
    (((tendsto_const_nhds.add hdn).mul_const z).add (tendsto_const_nhds.sub hdn))
  have hden : Tendsto (fun n : ℤ ↦ (1 + (d : ℂ) ^ n) + (1 - (d : ℂ) ^ n) * z)
      atTop (𝓝 ((1 + 0) + (1 - 0) * z)) :=
    ((tendsto_const_nhds.add hdn).add ((tendsto_const_nhds.sub hdn).mul_const z))
  rw [add_zero, sub_zero, one_mul] at hnum hden
  have hdiv : Tendsto (fun n : ℤ ↦ ((1 + (d : ℂ) ^ n) * z + (1 - (d : ℂ) ^ n)) /
      ((1 + (d : ℂ) ^ n) + (1 - (d : ℂ) ^ n) * z)) atTop (𝓝 ((z + 1) / (1 + z))) :=
    hnum.div hden h1z
  rw [add_comm z 1, div_self h1z] at hdiv
  exact hdiv.congr fun n ↦ by
    rw [unitDiscAutOfPosMultiplier_zpow hd0 n,
      unitDiscAutFormula_unitDiscAutOfPosMultiplier (zpow_pos hd0 n), Complex.ofReal_zpow]

private lemma tendsto_hyperbolic_model_atBot {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    {z : ℂ} (hz : z ≠ 1) :
    Tendsto (fun n : ℤ ↦ unitDiscAutFormula (unitDiscAutOfPosMultiplier hd0 ^ n) z)
      atBot (𝓝 (-1)) := by
  have hdn : Tendsto (fun n : ℤ ↦ (d : ℂ) ^ (-n)) atBot (𝓝 0) :=
    (tendsto_zpow_atTop_zero hd0 hd1).comp tendsto_neg_atBot_atTop
  have hnum : Tendsto (fun n : ℤ ↦ ((d : ℂ) ^ (-n) + 1) * z + ((d : ℂ) ^ (-n) - 1))
      atBot (𝓝 ((0 + 1) * z + (0 - 1))) :=
    ((hdn.add tendsto_const_nhds).mul_const z).add (hdn.sub tendsto_const_nhds)
  have hden : Tendsto (fun n : ℤ ↦ ((d : ℂ) ^ (-n) + 1) + ((d : ℂ) ^ (-n) - 1) * z)
      atBot (𝓝 ((0 + 1) + (0 - 1) * z)) :=
    (hdn.add tendsto_const_nhds).add ((hdn.sub tendsto_const_nhds).mul_const z)
  simp only [zero_add, zero_sub, one_mul] at hnum hden
  rw [show z + -1 = z - 1 by ring] at hnum
  rw [show (1 : ℂ) + -1 * z = 1 - z by ring] at hden
  have h1z' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hdiv : Tendsto (fun n : ℤ ↦ (((d : ℂ) ^ (-n) + 1) * z + ((d : ℂ) ^ (-n) - 1)) /
      (((d : ℂ) ^ (-n) + 1) + ((d : ℂ) ^ (-n) - 1) * z)) atBot (𝓝 ((z - 1) / (1 - z))) :=
    hnum.div hden h1z'
  rw [show (z - 1) / (1 - z) = (-1 : ℂ) by field_simp [h1z']; ring] at hdiv
  refine hdiv.congr fun n ↦ ?_
  rw [unitDiscAutOfPosMultiplier_zpow hd0 n,
    unitDiscAutFormula_unitDiscAutOfPosMultiplier (zpow_pos hd0 n), Complex.ofReal_zpow]
  have hd_ne : (d : ℂ) ^ (-n) ≠ 0 := zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr hd0.ne')
  have hp_mul : (d : ℂ) ^ (-n) * (d : ℂ) ^ n = 1 := by
    rw [← zpow_add₀ (Complex.ofReal_ne_zero.mpr hd0.ne'), neg_add_cancel, zpow_zero]
  rw [show ((d : ℂ) ^ (-n) + 1) * z + ((d : ℂ) ^ (-n) - 1) =
        (d : ℂ) ^ (-n) * ((1 + (d : ℂ) ^ n) * z + (1 - (d : ℂ) ^ n)) by
        linear_combination (1 - z) * hp_mul,
      show ((d : ℂ) ^ (-n) + 1) + ((d : ℂ) ^ (-n) - 1) * z =
        (d : ℂ) ^ (-n) * ((1 + (d : ℂ) ^ n) + (1 - (d : ℂ) ^ n) * z) by
        linear_combination (z - 1) * hp_mul,
      mul_div_mul_left _ _ hd_ne]

private lemma tendsto_parabolic_model_atTop {β : ℝ} (hβ : β ≠ 0) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    Tendsto (fun n : ℤ ↦ unitDiscAutFormula (parabolicUnitDiscAut β ^ n) z) atTop (𝓝 1) := by
  by_cases hz1 : z = 1
  · subst hz1
    exact tendsto_const_nhds.congr fun n ↦ by
      rw [parabolicUnitDiscAut_zpow, unitDiscAutFormula_parabolicUnitDiscAut _ hz]; simp
  · set c₁ : ℂ := 2 * Complex.I * (1 - z)
    set c₃ : ℂ := (β : ℂ) * (1 - z)
    have hc₃_pos : 0 < ‖c₃‖ := norm_pos_iff.mpr
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hβ) (sub_ne_zero.mpr (Ne.symm hz1)))
    have hdiv0 : Tendsto (fun n : ℤ ↦ c₁ / (2 * Complex.I - (n : ℂ) * c₃)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N : ℕ, hN⟩ := exists_nat_gt ((‖c₁‖ / ε + 3) / ‖c₃‖)
      refine ⟨(N : ℤ), fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_div]
      have hn_nn : 0 ≤ n := le_trans (Int.natCast_nonneg N) hn
      have hn_ge : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hN_mul : ‖c₁‖ / ε + 3 < (N : ℝ) * ‖c₃‖ := (div_lt_iff₀ hc₃_pos).mp hN
      have hn_norm : ‖(n : ℂ) * c₃‖ = (n : ℝ) * ‖c₃‖ := by
        rw [norm_mul, Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast hn_nn)]
      have h2I : ‖(2 : ℂ) * Complex.I‖ = 2 := by simp
      have htri : ‖(n : ℂ) * c₃‖ - ‖(2 : ℂ) * Complex.I‖ ≤ ‖2 * Complex.I - (n : ℂ) * c₃‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      have hden_gt : ‖c₁‖ / ε < ‖2 * Complex.I - (n : ℂ) * c₃‖ := by
        linarith [mul_le_mul_of_nonneg_right hn_ge hc₃_pos.le,
          div_nonneg (norm_nonneg c₁) hε.le]
      have hden_pos : 0 < ‖2 * Complex.I - (n : ℂ) * c₃‖ :=
        lt_of_le_of_lt (div_nonneg (norm_nonneg c₁) hε.le) hden_gt
      rw [div_lt_iff₀ hden_pos]
      linarith [(div_lt_iff₀ hε).mp hden_gt]
    exact (show Tendsto (fun n : ℤ ↦ 1 - c₁ / (2 * Complex.I - (n : ℂ) * c₃)) atTop (𝓝 1) by
      simpa using tendsto_const_nhds.sub hdiv0).congr fun n ↦ by
        rw [parabolicUnitDiscAut_zpow, unitDiscAutFormula_parabolicUnitDiscAut _ hz]
        dsimp only [c₁, c₃]; push_cast; ring_nf

private lemma tendsto_parabolic_model_atBot {β : ℝ} (hβ : β ≠ 0) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    Tendsto (fun n : ℤ ↦ unitDiscAutFormula (parabolicUnitDiscAut β ^ n) z) atBot (𝓝 1) :=
  ((tendsto_parabolic_model_atTop (neg_ne_zero.mpr hβ) hz).comp tendsto_neg_atBot_atTop).congr
    fun n ↦ by simp only [Function.comp_apply, parabolicUnitDiscAut_zpow]; congr 2; push_cast; ring

private lemma tendstoLocallyUniformlyOn_of_tendsto_zero {e : unitDiscAut}
    (hne : ¬ IsEllipticUnitDiscAut e) {w₀ : ℂ}
    (ht0 : Tendsto (fun n : ℕ ↦ (unitDiscAutFormula e)^[n] 0) atTop (𝓝 w₀)) :
    TendstoLocallyUniformlyOn (fun (n : ℕ) z ↦ (unitDiscAutFormula e)^[n] z)
      (fun _ ↦ w₀) atTop (ball 0 1) := by
  obtain ⟨w, ⟨_, hconv, _, _⟩, _⟩ := Complex.denjoy_wolff
    (differentiableOn_unitDiscAutFormula_ball e) (mapsTo_unitDiscAutFormula_ball e)
    (mt (isEllipticUnitDiscAut_iff_isEllipticAut e).mpr hne)
  have hw_eq : w = w₀ := tendsto_nhds_unique (hconv.tendsto_at (mem_ball_self one_pos)) ht0
  exact hw_eq ▸ hconv

/-- **Hyperbolic fixed points, multipliers, and closed-disc iteration**: every hyperbolic
`e : unitDiscAut` has a unique ordered pair `(p, q)` of boundary fixed points with
`‖deriv (unitDiscAutFormula e) p‖ < 1 < ‖deriv (unitDiscAutFormula e) q‖`; `p` and `q` are the
Denjoy–Wolff points of `e` and `e⁻¹` respectively, there are no other fixed points in
`closedBall (0 : ℂ) 1`, and `unitDiscAutFormula (e ^ n) z` converges to `p` as `n → +∞` on
`closedBall (0 : ℂ) 1 \ {q}` and to `q` as `n → -∞` on `closedBall (0 : ℂ) 1 \ {p}`. -/
theorem existsUnique_attracting_repelling_of_isHyperbolicUnitDiscAut {e : unitDiscAut}
    (he : IsHyperbolicUnitDiscAut e) :
    ∃! pq : Circle × Circle,
      unitDiscAutBoundaryPerm e pq.1 = pq.1 ∧
      ‖deriv (unitDiscAutFormula e) (pq.1 : ℂ)‖ < 1 ∧
      unitDiscAutBoundaryPerm e pq.2 = pq.2 ∧
      1 < ‖deriv (unitDiscAutFormula e) (pq.2 : ℂ)‖ ∧
      pq.1 ≠ pq.2 ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        unitDiscAutFormula e z = z ↔ z = (pq.1 : ℂ) ∨ z = (pq.2 : ℂ)) ∧
      TendstoLocallyUniformlyOn (fun (n : ℕ) z ↦ (unitDiscAutFormula e)^[n] z)
        (fun _ ↦ (pq.1 : ℂ)) atTop (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun (n : ℕ) z ↦ (unitDiscAutFormula e⁻¹)^[n] z)
        (fun _ ↦ (pq.2 : ℂ)) atTop (ball 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, z ≠ (pq.2 : ℂ) →
        Tendsto (fun n : ℤ ↦ unitDiscAutFormula (e ^ n) z) atTop (𝓝 (pq.1 : ℂ))) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, z ≠ (pq.1 : ℂ) →
        Tendsto (fun n : ℤ ↦ unitDiscAutFormula (e ^ n) z) atBot (𝓝 (pq.2 : ℂ))) := by
  have he_ne_ell : ¬ IsEllipticUnitDiscAut e := (isHyperbolicUnitDiscAut_iff.mp he).1
  obtain ⟨g, _, hg1, hg_neg1, hgd_lt⟩ :=
    exists_conj_fixing_one_neg_one_of_isHyperbolicUnitDiscAut he
  obtain ⟨d, hd_pos, he'_eq⟩ :=
    exists_eq_unitDiscAutOfPosMultiplier_of_fixes_one_neg_one hg1 hg_neg1
  obtain ⟨hmod_1, hmod_neg1, hd1_val, hd_neg1_val⟩ :=
    deriv_and_fixedPts_unitDiscAutOfPosMultiplier hd_pos
  have hd_lt1 : d < 1 := by
    rwa [he'_eq, hd1_val, Complex.norm_real, Real.norm_of_nonneg hd_pos.le] at hgd_lt
  let p : Circle := unitDiscAutBoundaryPerm g⁻¹ 1
  let q : Circle := unitDiscAutBoundaryPerm g⁻¹ (-1)
  have hgp : unitDiscAutBoundaryPerm g p = 1 := by
    dsimp only [p]
    rw [← Equiv.Perm.mul_apply, ← unitDiscAutBoundaryPerm_mul, mul_inv_cancel,
      unitDiscAutBoundaryPerm_one, Equiv.Perm.one_apply]
  have hgq : unitDiscAutBoundaryPerm g q = -1 := by
    dsimp only [q]
    rw [← Equiv.Perm.mul_apply, ← unitDiscAutBoundaryPerm_mul, mul_inv_cancel,
      unitDiscAutBoundaryPerm_one, Equiv.Perm.one_apply]
  have hp_c : unitDiscAutFormula g⁻¹ 1 = (p : ℂ) := by
    dsimp only [p]; exact (coe_unitDiscAutBoundaryPerm_apply g⁻¹ 1).symm.trans (by simp)
  have hq_c : unitDiscAutFormula g⁻¹ (-1) = (q : ℂ) := by
    dsimp only [q]; exact (coe_unitDiscAutBoundaryPerm_apply g⁻¹ (-1)).symm.trans (by simp)
  have hpq : p ≠ q := fun h ↦ by
    have hc := congrArg Subtype.val (hgp.symm.trans ((congrArg _ h).trans hgq)); norm_num at hc
  have he_eq : e = g⁻¹ * unitDiscAutOfPosMultiplier hd_pos * g := by
    simpa [mul_assoc] using congrArg (fun x ↦ g⁻¹ * x * g) he'_eq
  have hp_fix : unitDiscAutBoundaryPerm e p = p := by
    rw [he_eq]
    simp only [unitDiscAutBoundaryPerm_mul, Equiv.Perm.mul_apply, hgp, hmod_1, p]
  have hq_fix : unitDiscAutBoundaryPerm e q = q := by
    rw [he_eq]
    simp only [unitDiscAutBoundaryPerm_mul, Equiv.Perm.mul_apply, hgq, hmod_neg1, q]
  have hderiv_conj : ∀ w : Circle, unitDiscAutBoundaryPerm e w = w →
      deriv (unitDiscAutFormula e) (w : ℂ) =
        deriv (unitDiscAutFormula (unitDiscAutOfPosMultiplier hd_pos))
          (unitDiscAutFormula g (w : ℂ)) := fun w hw ↦ by
    have hgw_norm : ‖unitDiscAutFormula g (w : ℂ)‖ ≤ 1 :=
      (mem_sphere_zero_iff_norm.mp (mapsTo_unitDiscAutFormula_sphere g w.property)).le
    have hfix_gw : unitDiscAutFormula (unitDiscAutOfPosMultiplier hd_pos)
        (unitDiscAutFormula g (w : ℂ)) = unitDiscAutFormula g (w : ℂ) := by
      have hperm : unitDiscAutBoundaryPerm (g * e * g⁻¹) (unitDiscAutBoundaryPerm g w) =
          unitDiscAutBoundaryPerm g w := by
        rw [unitDiscAutBoundaryPerm_mul, unitDiscAutBoundaryPerm_mul, Equiv.Perm.mul_apply,
          Equiv.Perm.mul_apply, ← unitDiscAutBoundaryPerm_symm, Equiv.symm_apply_apply, hw]
      rw [he'_eq] at hperm
      simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hperm
    rw [he_eq, deriv_unitDiscAutFormula_mul (g⁻¹ * unitDiscAutOfPosMultiplier hd_pos) g
        w.norm_coe.le,
      deriv_unitDiscAutFormula_mul g⁻¹ (unitDiscAutOfPosMultiplier hd_pos) hgw_norm,
      hfix_gw, deriv_unitDiscAutFormula_inv g w.norm_coe.le]
    field_simp [norm_ne_zero_iff.mp (norm_deriv_unitDiscAutFormula_pos g w.norm_coe.le).ne']
  have hp_deriv : ‖deriv (unitDiscAutFormula e) (p : ℂ)‖ < 1 := by
    have hgp_c : unitDiscAutFormula g (p : ℂ) = 1 := by
      simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hgp
    rw [hderiv_conj p hp_fix, hgp_c,
      hd1_val, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
    exact hd_lt1
  have hq_deriv : 1 < ‖deriv (unitDiscAutFormula e) (q : ℂ)‖ := by
    have hgq_c : unitDiscAutFormula g (q : ℂ) = -1 := by
      simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hgq
    rw [hderiv_conj q hq_fix, hgq_c,
      hd_neg1_val, norm_inv, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
    exact (one_lt_inv₀ hd_pos).mpr hd_lt1
  have hfix_cl : ∀ z ∈ closedBall (0 : ℂ) 1,
      unitDiscAutFormula e z = z ↔ z = (p : ℂ) ∨ z = (q : ℂ) := fun z hz ↦ by
    obtain ⟨_, hmod_fix⟩ := isHyperbolicUnitDiscAut_unitDiscAutOfPosMultiplier hd_pos hd_lt1.ne
    refine ⟨fun hfz ↦ ?_, ?_⟩
    · have hgz_cl := mapsTo_unitDiscAutFormula_closedBall g hz
      have hmod : unitDiscAutFormula (unitDiscAutOfPosMultiplier hd_pos)
          (unitDiscAutFormula g z) = unitDiscAutFormula g z := by
        rw [← he'_eq, unitDiscAutFormula_mul (g * e) g⁻¹ hgz_cl, unitDiscAutFormula_inv g hz,
          unitDiscAutFormula_mul g e hz, hfz]
      rcases (hmod_fix _ hgz_cl).mp hmod with h1_eq | hneg1_eq
      · left; rw [← unitDiscAutFormula_inv g hz, h1_eq, hp_c]
      · right; rw [← unitDiscAutFormula_inv g hz, hneg1_eq, hq_c]
    · rintro (rfl | rfl)
      · simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hp_fix
      · simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hq_fix
  have hconv_top : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ (q : ℂ) →
      Tendsto (fun n : ℤ ↦ unitDiscAutFormula (e ^ n) z) atTop (𝓝 (p : ℂ)) := fun z hz hzq ↦ by
    have hgz_ne : unitDiscAutFormula g z ≠ -1 := fun h ↦ hzq (by
      rw [← unitDiscAutFormula_inv g hz, h, hq_c])
    have hcont : ContinuousAt (unitDiscAutFormula g⁻¹) 1 :=
      (analyticOnNhd_unitDiscAutFormula_closedBall g⁻¹ 1 (by simp)).continuousAt
    have hlim := (hcont.tendsto.comp (tendsto_hyperbolic_model_atTop hd_pos hd_lt1 hgz_ne))
    exact hp_c ▸ hlim.congr fun n ↦ by
      rw [he_eq, conj_zpow_apply g (unitDiscAutOfPosMultiplier hd_pos) n hz]; rfl
  have hconv_bot : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ (p : ℂ) →
      Tendsto (fun n : ℤ ↦ unitDiscAutFormula (e ^ n) z) atBot (𝓝 (q : ℂ)) := fun z hz hzp ↦ by
    have hgz_ne : unitDiscAutFormula g z ≠ 1 := fun h ↦ hzp (by
      rw [← unitDiscAutFormula_inv g hz, h, hp_c])
    have hcont : ContinuousAt (unitDiscAutFormula g⁻¹) (-1) :=
      (analyticOnNhd_unitDiscAutFormula_closedBall g⁻¹ (-1) (by simp)).continuousAt
    have hlim := (hcont.tendsto.comp (tendsto_hyperbolic_model_atBot hd_pos hd_lt1 hgz_ne))
    exact hq_c ▸ hlim.congr fun n ↦ by
      rw [he_eq, conj_zpow_apply g (unitDiscAutOfPosMultiplier hd_pos) n hz]; rfl
  have h0_cl : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr (by norm_num)
  have hlu_e := tendstoLocallyUniformlyOn_of_tendsto_zero he_ne_ell
    (((hconv_top 0 h0_cl q.coe_ne_zero.symm).comp tendsto_natCast_atTop_atTop).congr fun n ↦ by
      simp only [Function.comp_apply]
      rw [zpow_natCast, unitDiscAutFormula_pow e n h0_cl])
  have hlu_inv := tendstoLocallyUniformlyOn_of_tendsto_zero
    (mt (isEllipticUnitDiscAut_inv_iff e).mp he_ne_ell)
    ((((hconv_bot 0 h0_cl p.coe_ne_zero.symm).comp tendsto_neg_atTop_atBot).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ by
        simp only [Function.comp_apply]
        rw [zpow_neg, zpow_natCast, ← inv_pow, unitDiscAutFormula_pow e⁻¹ n h0_cl])
  refine ⟨(p, q), ⟨hp_fix, hp_deriv, hq_fix, hq_deriv, hpq, hfix_cl, hlu_e, hlu_inv,
    hconv_top, hconv_bot⟩, fun ⟨p', q'⟩ ⟨hp'_f, hp'_d, hq'_f, hq'_d, _⟩ ↦ Prod.ext ?_ ?_⟩
  · have hp'_c : unitDiscAutFormula e (p' : ℂ) = (p' : ℂ) := by
      simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hp'_f
    rcases (hfix_cl (p' : ℂ) (sphere_subset_closedBall p'.property)).mp hp'_c with
      h_eq | h_eq
    · exact Circle.ext h_eq
    · rw [h_eq] at hp'_d; linarith
  · have hq'_c : unitDiscAutFormula e (q' : ℂ) = (q' : ℂ) := by
      simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hq'_f
    rcases (hfix_cl (q' : ℂ) (sphere_subset_closedBall q'.property)).mp hq'_c with
      h_eq | h_eq
    · rw [h_eq] at hq'_d; linarith
    · exact Circle.ext h_eq

/-- **Parabolic fixed point, multiplier, and bilateral closed-disc iteration**: every parabolic
`e : unitDiscAut` has a unique boundary fixed point `p : Circle`, which is the unique fixed point
of `unitDiscAutFormula e` in `closedBall (0 : ℂ) 1`, satisfies
`deriv (unitDiscAutFormula e) p = 1` and `‖deriv (unitDiscAutFormula e) p‖ = 1`, and attracts all
closed-disc orbits `unitDiscAutFormula (e ^ n) z → p` as `n → ±∞`. -/
theorem existsUnique_fixedPt_of_isParabolicUnitDiscAut {e : unitDiscAut}
    (he : IsParabolicUnitDiscAut e) :
    ∃! p : Circle,
      unitDiscAutBoundaryPerm e p = p ∧
      deriv (unitDiscAutFormula e) (p : ℂ) = 1 ∧
      ‖deriv (unitDiscAutFormula e) (p : ℂ)‖ = 1 ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, unitDiscAutFormula e z = z ↔ z = (p : ℂ)) ∧
      TendstoLocallyUniformlyOn (fun (n : ℕ) z ↦ (unitDiscAutFormula e)^[n] z)
        (fun _ ↦ (p : ℂ)) atTop (ball 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        Tendsto (fun n : ℤ ↦ unitDiscAutFormula (e ^ n) z) atTop (𝓝 (p : ℂ))) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        Tendsto (fun n : ℤ ↦ unitDiscAutFormula (e ^ n) z) atBot (𝓝 (p : ℂ))) := by
  have he_ne_ell : ¬ IsEllipticUnitDiscAut e := (isParabolicUnitDiscAut_iff.mp he).1
  obtain ⟨g, hg_par, hg1⟩ := exists_conj_fixing_one_of_isParabolicUnitDiscAut he
  obtain ⟨β, hβ, he'_eq⟩ := exists_eq_parabolicUnitDiscAut_of_fixes_one hg_par hg1
  obtain ⟨_, hmod_d1, hmod_fix⟩ := isParabolicUnitDiscAut_parabolicUnitDiscAut hβ
  let p : Circle := unitDiscAutBoundaryPerm g⁻¹ 1
  have hgp : unitDiscAutBoundaryPerm g p = 1 := by
    dsimp only [p]
    rw [← Equiv.Perm.mul_apply, ← unitDiscAutBoundaryPerm_mul, mul_inv_cancel,
      unitDiscAutBoundaryPerm_one, Equiv.Perm.one_apply]
  have hp_c : unitDiscAutFormula g⁻¹ 1 = (p : ℂ) := by
    dsimp only [p]; exact (coe_unitDiscAutBoundaryPerm_apply g⁻¹ 1).symm.trans (by simp)
  have he_eq : e = g⁻¹ * parabolicUnitDiscAut β * g := by
    simpa [mul_assoc] using congrArg (fun x ↦ g⁻¹ * x * g) he'_eq
  have hmod_1 : unitDiscAutBoundaryPerm (parabolicUnitDiscAut β) 1 = 1 :=
    Subtype.ext (by
      rw [coe_unitDiscAutBoundaryPerm_apply, Circle.coe_one]
      exact (hmod_fix 1 (by simp)).mpr rfl)
  have hp_fix : unitDiscAutBoundaryPerm e p = p := by
    rw [he_eq]
    simp only [unitDiscAutBoundaryPerm_mul, Equiv.Perm.mul_apply, hgp, hmod_1, p]
  have hp_deriv : deriv (unitDiscAutFormula e) (p : ℂ) = 1 := by
    have hgp_c : unitDiscAutFormula g (p : ℂ) = 1 := by
      simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hgp
    have hgp_d_ne : deriv (unitDiscAutFormula g) (p : ℂ) ≠ 0 :=
      norm_pos_iff.mp (norm_deriv_unitDiscAutFormula_pos g p.norm_coe.le)
    rw [he_eq, deriv_unitDiscAutFormula_mul (g⁻¹ * parabolicUnitDiscAut β) g p.norm_coe.le,
      deriv_unitDiscAutFormula_mul g⁻¹ (parabolicUnitDiscAut β)
        (by rw [hgp_c]; exact norm_one.le),
      hgp_c, (hmod_fix 1 (by simp)).mpr rfl, hmod_d1, mul_one,
      ← hgp_c, deriv_unitDiscAutFormula_inv g p.norm_coe.le, inv_mul_cancel₀ hgp_d_ne]
    exact hgp_c.symm
  have hfix_cl : ∀ z ∈ closedBall (0 : ℂ) 1, unitDiscAutFormula e z = z ↔ z = (p : ℂ) :=
    fun z hz ↦ by
      refine ⟨fun hfz ↦ ?_, fun h ↦ h ▸ by
        simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hp_fix⟩
      have hgz_cl := mapsTo_unitDiscAutFormula_closedBall g hz
      have hmod : unitDiscAutFormula (parabolicUnitDiscAut β) (unitDiscAutFormula g z) =
          unitDiscAutFormula g z := by
        rw [← he'_eq, unitDiscAutFormula_mul (g * e) g⁻¹ hgz_cl, unitDiscAutFormula_inv g hz,
          unitDiscAutFormula_mul g e hz, hfz]
      rw [← unitDiscAutFormula_inv g hz, (hmod_fix _ hgz_cl).mp hmod, hp_c]
  have hcont : ContinuousAt (unitDiscAutFormula g⁻¹) 1 :=
    (analyticOnNhd_unitDiscAutFormula_closedBall g⁻¹ 1 (by simp)).continuousAt
  have hconv_top : ∀ z ∈ closedBall (0 : ℂ) 1,
      Tendsto (fun n : ℤ ↦ unitDiscAutFormula (e ^ n) z) atTop (𝓝 (p : ℂ)) := fun z hz ↦
    hp_c ▸
      (hcont.tendsto.comp (tendsto_parabolic_model_atTop hβ
        (mapsTo_unitDiscAutFormula_closedBall g hz))).congr fun n ↦ by
          rw [he_eq, conj_zpow_apply g (parabolicUnitDiscAut β) n hz]; rfl
  have hconv_bot : ∀ z ∈ closedBall (0 : ℂ) 1,
      Tendsto (fun n : ℤ ↦ unitDiscAutFormula (e ^ n) z) atBot (𝓝 (p : ℂ)) := fun z hz ↦
    hp_c ▸
      (hcont.tendsto.comp (tendsto_parabolic_model_atBot hβ
        (mapsTo_unitDiscAutFormula_closedBall g hz))).congr fun n ↦ by
          rw [he_eq, conj_zpow_apply g (parabolicUnitDiscAut β) n hz]; rfl
  have h0_cl : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr (by norm_num)
  have hlu := tendstoLocallyUniformlyOn_of_tendsto_zero he_ne_ell
    (((hconv_top 0 h0_cl).comp tendsto_natCast_atTop_atTop).congr fun n ↦ by
      simp only [Function.comp_apply]
      rw [zpow_natCast, unitDiscAutFormula_pow e n h0_cl])
  exact ⟨p, ⟨hp_fix, hp_deriv, by rw [hp_deriv, norm_one], hfix_cl, hlu, hconv_top, hconv_bot⟩,
    fun p' hp' ↦ Circle.ext ((hfix_cl (p' : ℂ) (sphere_subset_closedBall p'.property)).mp (by
      simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hp'.1))⟩

private lemma tendsto_neg_mul_neg_atTop {n : ℤ} (hn : n < 0) :
    Tendsto (fun k : ℤ ↦ -k * n) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b, fun k hk ↦ by
    have hk0 : 0 ≤ k := le_trans (le_max_left _ _) hk
    have hkb : b ≤ k := le_trans (le_max_right _ _) hk
    have hn1 : 1 ≤ -n := by omega
    have h1 : k ≤ k * (-n) := le_mul_of_one_le_right hk0 hn1
    nlinarith⟩

private lemma tendsto_mul_pos_atTop {n : ℤ} (hn : 0 < n) :
    Tendsto (fun k : ℤ ↦ k * n) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b, fun k hk ↦ by
    have hk0 : 0 ≤ k := le_trans (le_max_left _ _) hk
    have hkb : b ≤ k := le_trans (le_max_right _ _) hk
    have hn1 : 1 ≤ n := by omega
    have h1 : k ≤ k * n := le_mul_of_one_le_right hk0 hn1
    linarith⟩

/-- Every non-elliptic unit-disc automorphism has infinite order: `e ^ n ≠ 1` for all `n : ℤ` with
`n ≠ 0`. -/
theorem zpow_ne_one_of_not_elliptic {e : unitDiscAut} (he : ¬ IsEllipticUnitDiscAut e)
    {n : ℤ} (hn : n ≠ 0) : e ^ n ≠ 1 := by
  rcases trichotomy_of_ne_one (ne_one_of_not_elliptic he) with hell | hhyp | hpar
  · exact (he hell).elim
  · obtain ⟨pq, ⟨_, _, _, _, hpq, _, _, _, htop, _⟩, _⟩ :=
      existsUnique_attracting_repelling_of_isHyperbolicUnitDiscAut hhyp
    intro h1
    have hper : ∀ k : ℤ, unitDiscAutFormula (e ^ (k * n)) 0 = 0 := fun k ↦ by
      rw [mul_comm, zpow_mul, h1, one_zpow, unitDiscAutFormula_one]
    have h0_cl : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr (by norm_num)
    have h0q : (0 : ℂ) ≠ (pq.2 : ℂ) := pq.2.coe_ne_zero.symm
    rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
    · have hlim := (htop 0 h0_cl h0q).comp (tendsto_neg_mul_neg_atTop hn_neg)
      exact pq.1.coe_ne_zero (tendsto_nhds_unique hlim
        (tendsto_const_nhds.congr fun k ↦ (hper (-k)).symm))
    · have hlim := (htop 0 h0_cl h0q).comp (tendsto_mul_pos_atTop hn_pos)
      exact pq.1.coe_ne_zero (tendsto_nhds_unique hlim
        (tendsto_const_nhds.congr fun k ↦ (hper k).symm))
  · obtain ⟨p, ⟨_, _, _, _, _, htop, _⟩, _⟩ := existsUnique_fixedPt_of_isParabolicUnitDiscAut hpar
    intro h1
    have hper : ∀ k : ℤ, unitDiscAutFormula (e ^ (k * n)) 0 = 0 := fun k ↦ by
      rw [mul_comm, zpow_mul, h1, one_zpow, unitDiscAutFormula_one]
    have h0_cl : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr (by norm_num)
    rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
    · exact p.coe_ne_zero (tendsto_nhds_unique
        ((htop 0 h0_cl).comp (tendsto_neg_mul_neg_atTop hn_neg))
        (tendsto_const_nhds.congr fun k ↦ (hper (-k)).symm))
    · exact p.coe_ne_zero (tendsto_nhds_unique
        ((htop 0 h0_cl).comp (tendsto_mul_pos_atTop hn_pos))
        (tendsto_const_nhds.congr fun k ↦ (hper k).symm))

/-- Natural-power specialization of `zpow_ne_one_of_not_elliptic`. -/
theorem pow_ne_one_of_not_elliptic {e : unitDiscAut} (he : ¬ IsEllipticUnitDiscAut e)
    {n : ℕ} (hn : n ≠ 0) : e ^ n ≠ 1 := by
  simpa using zpow_ne_one_of_not_elliptic he (Int.natCast_ne_zero.mpr hn)

/-- Every finite-order unit-disc automorphism is elliptic. -/
theorem isEllipticUnitDiscAut_of_pow_eq_one {e : unitDiscAut} {n : ℕ} (hn : n ≠ 0)
    (hpow : e ^ n = 1) : IsEllipticUnitDiscAut e := by
  by_contra hne
  exact pow_ne_one_of_not_elliptic hne hn hpow

/-- Characterization of `IsRationalEllipticUnitDiscAut e n` purely via `0 < n ∧ orderOf e = n`. -/
theorem isRationalEllipticUnitDiscAut_iff_orderOf {e : unitDiscAut} {n : ℕ} :
    IsRationalEllipticUnitDiscAut e n ↔ 0 < n ∧ orderOf e = n := by
  rw [isRationalEllipticUnitDiscAut_iff]
  exact ⟨fun h ↦ h.2, fun ⟨hn, hord⟩ ↦
    ⟨isEllipticUnitDiscAut_of_pow_eq_one hn.ne' (hord ▸ pow_orderOf_eq_one e), hn, hord⟩⟩

private lemma zpow_fixedPt_boundary_of_fixedPt {e : unitDiscAut} {w : Circle}
    (hw : unitDiscAutBoundaryPerm e w = w) (n : ℤ) :
    unitDiscAutBoundaryPerm (e ^ n) w = w := by
  rw [unitDiscAutBoundaryPerm_zpow]
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
      rw [zpow_add_one, Equiv.Perm.mul_apply, hw, ih]
  | pred k ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
        Equiv.Perm.inv_eq_iff_eq.mpr hw.symm, ih]

/-- For any non-elliptic `e : unitDiscAut` and nonzero `n : ℤ`, `e ^ n` has the exact same boundary
fixed points on `Circle` as `e`. -/
theorem fixedPt_boundary_zpow_iff_of_not_elliptic {e : unitDiscAut}
    (he : ¬ IsEllipticUnitDiscAut e) {n : ℤ} (hn : n ≠ 0) (w : Circle) :
    unitDiscAutBoundaryPerm (e ^ n) w = w ↔ unitDiscAutBoundaryPerm e w = w := by
  refine ⟨fun hwn ↦ ?_, fun hw ↦ zpow_fixedPt_boundary_of_fixedPt hw n⟩
  have hen_ne1 : e ^ n ≠ 1 := zpow_ne_one_of_not_elliptic he hn
  rcases trichotomy_of_ne_one (ne_one_of_not_elliptic he) with hell | hhyp | hpar
  · exact (he hell).elim
  · obtain ⟨_, p, q, hpq, hp, hq⟩ := isHyperbolicUnitDiscAut_iff.mp hhyp
    by_contra hnw
    have hwp : w ≠ p := fun h ↦ hnw (h ▸ hp)
    have hwq : w ≠ q := fun h ↦ hnw (h ▸ hq)
    exact hen_ne1 (eq_one_of_three_fixedPts_boundary hpq hwp.symm hwq.symm
      (zpow_fixedPt_boundary_of_fixedPt hp n) (zpow_fixedPt_boundary_of_fixedPt hq n) hwn)
  · obtain ⟨g, hg_par, hg1⟩ := exists_conj_fixing_one_of_isParabolicUnitDiscAut hpar
    obtain ⟨β, hβ, he'_eq⟩ := exists_eq_parabolicUnitDiscAut_of_fixes_one hg_par hg1
    have hnβ : (n : ℝ) * β ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) hβ
    obtain ⟨_, _, hmod_n⟩ := isParabolicUnitDiscAut_parabolicUnitDiscAut hnβ
    obtain ⟨_, _, hmod_1⟩ := isParabolicUnitDiscAut_parabolicUnitDiscAut hβ
    have he_eq : e = g⁻¹ * parabolicUnitDiscAut β * g := by
      simpa [mul_assoc] using congrArg (fun x ↦ g⁻¹ * x * g) he'_eq
    have hwn_c : unitDiscAutFormula (e ^ n) (w : ℂ) = (w : ℂ) := by
      simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hwn
    have hgw_n : unitDiscAutFormula (parabolicUnitDiscAut ((n : ℝ) * β))
        (unitDiscAutFormula g (w : ℂ)) = unitDiscAutFormula g (w : ℂ) := by
      have hc := congrArg (unitDiscAutFormula g) hwn_c
      rw [he_eq, conj_zpow_apply g (parabolicUnitDiscAut β) n (sphere_subset_closedBall w.property),
        unitDiscAutFormula_apply_inv g
          (mapsTo_unitDiscAutFormula_closedBall _
            (mapsTo_unitDiscAutFormula_closedBall g (sphere_subset_closedBall w.property))),
        parabolicUnitDiscAut_zpow] at hc
      exact hc
    have hgw1 := (hmod_n _ (mapsTo_unitDiscAutFormula_closedBall g
      (sphere_subset_closedBall w.property))).mp hgw_n
    apply Subtype.ext
    rw [coe_unitDiscAutBoundaryPerm_apply, he_eq,
      unitDiscAutFormula_mul (g⁻¹ * parabolicUnitDiscAut β) g (sphere_subset_closedBall w.property),
      unitDiscAutFormula_mul g⁻¹ (parabolicUnitDiscAut β)
        (mapsTo_unitDiscAutFormula_closedBall g (sphere_subset_closedBall w.property)),
      (hmod_1 _ (mapsTo_unitDiscAutFormula_closedBall g
        (sphere_subset_closedBall w.property))).mpr hgw1,
      unitDiscAutFormula_inv g (sphere_subset_closedBall w.property)]

/-- For non-elliptic `e : unitDiscAut` and `n : ℤ` with `n ≠ 0`, `e ^ n` has at most `2` fixed
points on `Circle`. -/
theorem ncard_fixedPts_boundary_zpow_le_two_of_not_elliptic {e : unitDiscAut}
    (he : ¬ IsEllipticUnitDiscAut e) {n : ℤ} (hn : n ≠ 0) :
    {w : Circle | unitDiscAutBoundaryPerm (e ^ n) w = w}.ncard ≤ 2 := by
  have hset : {w : Circle | unitDiscAutBoundaryPerm (e ^ n) w = w} =
      {w : Circle | unitDiscAutBoundaryPerm e w = w} := by
    ext w; exact fixedPt_boundary_zpow_iff_of_not_elliptic he hn w
  rw [hset]
  rcases trichotomy_of_ne_one (ne_one_of_not_elliptic he) with hell | hhyp | hpar
  · exact (he hell).elim
  · obtain ⟨pq, ⟨_, _, _, _, hpq, hfix_cl, _⟩, _⟩ :=
      existsUnique_attracting_repelling_of_isHyperbolicUnitDiscAut hhyp
    have hsub : {w : Circle | unitDiscAutBoundaryPerm e w = w} ⊆ {pq.1, pq.2} := fun w hw ↦ by
      have hw_c : unitDiscAutFormula e (w : ℂ) = (w : ℂ) := by
        simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hw
      rcases (hfix_cl (w : ℂ) (sphere_subset_closedBall w.property)).mp hw_c with h1 | h2
      · exact Or.inl (Circle.ext h1)
      · exact Or.inr (Circle.ext h2)
    exact (ncard_le_ncard hsub (toFinite _)).trans (by rw [ncard_pair hpq])
  · obtain ⟨_, p, hp, huniq⟩ := isParabolicUnitDiscAut_iff.mp hpar
    have hsub : {w : Circle | unitDiscAutBoundaryPerm e w = w} = {p} := by
      ext w; exact ⟨fun hw ↦ huniq w hw, fun hw ↦ hw.symm ▸ hp⟩
    rw [hsub, ncard_singleton]; norm_num

/-- For parabolic `e : unitDiscAut` and `n : ℤ` with `n ≠ 0`, `e ^ n` has a unique fixed point on
`Circle` (`ncard = 1`). -/
theorem ncard_fixedPts_boundary_zpow_eq_one_of_isParabolicUnitDiscAut {e : unitDiscAut}
    (he : IsParabolicUnitDiscAut e) {n : ℤ} (hn : n ≠ 0) :
    {w : Circle | unitDiscAutBoundaryPerm (e ^ n) w = w}.ncard = 1 := by
  obtain ⟨he_ne_ell, p, hp, huniq⟩ := isParabolicUnitDiscAut_iff.mp he
  have hset : {w : Circle | unitDiscAutBoundaryPerm (e ^ n) w = w} = {p} := by
    ext w
    rw [Set.mem_ofPred_eq, fixedPt_boundary_zpow_iff_of_not_elliptic he_ne_ell hn,
      Set.mem_singleton_iff]
    exact ⟨fun hw ↦ huniq w hw, fun h ↦ h ▸ hp⟩
  rw [hset, ncard_singleton]

/-- **Injectivity of non-fixed boundary orbits**: for any non-elliptic `e : unitDiscAut` and
`a : Circle` with `unitDiscAutBoundaryPerm e a ≠ a`, the bilateral boundary orbit
`k : ℤ ↦ unitDiscAutBoundaryPerm (e ^ k) a` is injective. -/
theorem injective_orbit_of_not_isFixedPt_of_not_elliptic {e : unitDiscAut} {a : Circle}
    (he : ¬ IsEllipticUnitDiscAut e) (ha : unitDiscAutBoundaryPerm e a ≠ a) :
    Injective (fun k : ℤ ↦ unitDiscAutBoundaryPerm (e ^ k) a) := by
  intro k₁ k₂ hk
  by_contra hne
  have hfix : unitDiscAutBoundaryPerm (e ^ (k₁ - k₂)) a = a := by
    have h := congrArg (unitDiscAutBoundaryPerm (e ^ (-k₂))) hk
    rw [← Equiv.Perm.mul_apply, ← unitDiscAutBoundaryPerm_mul, ← zpow_add,
      ← Equiv.Perm.mul_apply, ← unitDiscAutBoundaryPerm_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, unitDiscAutBoundaryPerm_one, Equiv.Perm.one_apply,
      add_comm (-k₂) k₁, ← sub_eq_add_neg] at h
    exact h
  exact ha ((fixedPt_boundary_zpow_iff_of_not_elliptic he (sub_ne_zero.mpr hne) a).mp hfix)

/-- For a rational elliptic automorphism `e` of order `n`, every boundary `Fin n`-orbit on `Circle`
consists of `n` pairwise distinct points. -/
theorem injective_fin_orbit_of_isRationalEllipticUnitDiscAut {e : unitDiscAut} {n : ℕ}
    (he : IsRationalEllipticUnitDiscAut e n) (a : Circle) :
    Injective (fun k : Fin n ↦ unitDiscAutBoundaryPerm (e ^ (k : ℕ)) a) := by
  obtain ⟨hell, _, hord⟩ := isRationalEllipticUnitDiscAut_iff.mp he
  obtain ⟨z₀, hz₀⟩ := isEllipticUnitDiscAut_iff.mp hell
  have hz₀_pow : ∀ m : ℕ, ((e ^ m : unitDiscAut) : Equiv.Perm Complex.UnitDisc) z₀ = z₀ :=
    Nat.rec rfl fun m ih ↦ by
      rw [pow_succ', Subgroup.coe_mul, Equiv.Perm.mul_apply]
      exact (congrArg _ ih).trans hz₀
  intro i j hij
  by_contra hne
  wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
  · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne).symm)
  let d : ℕ := (j : ℕ) - (i : ℕ)
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
  have hd_lt : d < orderOf e := by have := j.isLt; omega
  have hj_eq : (j : ℕ) = d + (i : ℕ) := (Nat.sub_add_cancel hlt.le).symm
  have hfix_d : unitDiscAutBoundaryPerm (e ^ d)
      (unitDiscAutBoundaryPerm (e ^ (i : ℕ)) a) =
        unitDiscAutBoundaryPerm (e ^ (i : ℕ)) a := by
    rw [← Equiv.Perm.mul_apply, ← unitDiscAutBoundaryPerm_mul, ← pow_add, ← hj_eq]
    exact hij.symm
  have hed_eq1 : e ^ d = 1 :=
    eq_one_of_fixedPt_unitDisc_of_fixedPt_boundary (hz₀_pow d) hfix_d
  exact pow_ne_one_of_lt_orderOf hd_pos.ne' hd_lt hed_eq1

/-- For an infinite-order elliptic automorphism `e`, every bilateral boundary orbit on `Circle` is
injective. -/
theorem injective_orbit_of_isEllipticUnitDiscAut_of_not_isOfFinOrder {e : unitDiscAut}
    (he : IsEllipticUnitDiscAut e) (hinf : ¬ IsOfFinOrder e) (a : Circle) :
    Injective (fun k : ℤ ↦ unitDiscAutBoundaryPerm (e ^ k) a) := by
  obtain ⟨z₀, hz₀⟩ := isEllipticUnitDiscAut_iff.mp he
  have hz₀_zpow : ∀ m : ℤ, ((e ^ m : unitDiscAut) : Equiv.Perm Complex.UnitDisc) z₀ = z₀ := by
    intro m
    induction m using Int.induction_on with
    | zero => rfl
    | succ k ih =>
        rw [zpow_add_one, Subgroup.coe_mul, Equiv.Perm.mul_apply,
          show ((e : Equiv.Perm Complex.UnitDisc) z₀) = z₀ from hz₀, ih]
    | pred k ih =>
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Subgroup.coe_mul,
          Equiv.Perm.mul_apply, show ((e⁻¹ : unitDiscAut) : Equiv.Perm Complex.UnitDisc) z₀ = z₀
            from (Equiv.symm_apply_eq _).mpr hz₀.symm, ih]
  intro k₁ k₂ hk
  by_contra hne
  have hfix : unitDiscAutBoundaryPerm (e ^ (k₁ - k₂)) a = a := by
    have h := congrArg (unitDiscAutBoundaryPerm (e ^ (-k₂))) hk
    rw [← Equiv.Perm.mul_apply, ← unitDiscAutBoundaryPerm_mul, ← zpow_add,
      ← Equiv.Perm.mul_apply, ← unitDiscAutBoundaryPerm_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, unitDiscAutBoundaryPerm_one, Equiv.Perm.one_apply,
      add_comm (-k₂) k₁, ← sub_eq_add_neg] at h
    exact h
  have h1 : e ^ (k₁ - k₂) = 1 :=
    eq_one_of_fixedPt_unitDisc_of_fixedPt_boundary (hz₀_zpow (k₁ - k₂)) hfix
  have hn0 : (k₁ - k₂).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hpow1 : e ^ (k₁ - k₂).natAbs = 1 := by
    rcases Int.natAbs_eq (k₁ - k₂) with h_eq | h_eq
    · exact zpow_natCast e (k₁ - k₂).natAbs ▸ h_eq ▸ h1
    · have := inv_eq_one.mpr (h_eq ▸ h1)
      rwa [← zpow_neg, neg_neg, zpow_natCast] at this
  exact hinf (isOfFinOrder_iff_pow_eq_one.mpr ⟨(k₁ - k₂).natAbs, Nat.pos_of_ne_zero hn0, hpow1⟩)

/-! ### Concrete Non-Degenerate Benchmarks -/

/-- Explicit hyperbolic witness `unitDiscAutOfPosMultiplier` with multiplier `1 / 3`. -/
theorem isHyperbolicUnitDiscAut_one_third :
    IsHyperbolicUnitDiscAut (unitDiscAutOfPosMultiplier (by norm_num : (0 : ℝ) < 1 / 3)) :=
  (isHyperbolicUnitDiscAut_unitDiscAutOfPosMultiplier (by norm_num) (by norm_num)).1

/-- Explicit parabolic witness `parabolicUnitDiscAut 2`. -/
theorem isParabolicUnitDiscAut_two :
    IsParabolicUnitDiscAut (parabolicUnitDiscAut 2) :=
  (isParabolicUnitDiscAut_parabolicUnitDiscAut (by norm_num)).1

/-- Explicit rational-elliptic order-`2` witness fixing a non-origin disc point:
`z ↦ -(z - 1/2) / (1 - z/2)` is an involution (`e ^ 2 = 1`, `e ≠ 1`) in `unitDiscAut`. -/
theorem isRationalEllipticUnitDiscAut_involution_half :
    IsRationalEllipticUnitDiscAut
      (unitDiscAutEquivProd.symm (-1, Complex.UnitDisc.mk (1 / 2 : ℂ) (by norm_num))) 2 := by
  let e : unitDiscAut :=
    unitDiscAutEquivProd.symm (-1, Complex.UnitDisc.mk (1 / 2 : ℂ) (by norm_num))
  have he_ne1 : e ≠ 1 := fun h ↦ by
    have hpair := congrArg unitDiscAutEquivProd h
    rw [unitDiscAutEquivProd_one] at hpair
    dsimp only [e] at hpair; rw [Equiv.apply_symm_apply] at hpair
    have hu := congrArg (fun p : Circle × Complex.UnitDisc ↦ (p.1 : ℂ)) hpair
    norm_num at hu
  have he2 : e ^ 2 = 1 := by
    apply Subtype.ext; ext z
    have hz : 1 - (1 / 2 : ℂ) * (z : ℂ) ≠ 0 := by
      simpa [map_div₀, map_one, Complex.conj_ofNat] using
        one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one z.norm_lt_one.le
          (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)
    rw [sq, Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_apply_eq_unitDiscAutFormula,
      coe_apply_eq_unitDiscAutFormula, Subgroup.coe_one, Equiv.Perm.one_apply]
    simp only [e, unitDiscAutFormula_symm_apply, Circle.coe_neg, Circle.coe_one, neg_mul, one_mul,
      Complex.UnitDisc.coe_mk, map_div₀, map_one, Complex.conj_ofNat]
    have hdiv_cancel := div_mul_cancel₀ ((z : ℂ) - 1 / 2) hz
    have hnum_eq : -(-(((z : ℂ) - 1 / 2) / (1 - 1 / 2 * (z : ℂ))) - 1 / 2) =
        (3 / 4 : ℂ) * (z : ℂ) / (1 - 1 / 2 * (z : ℂ)) := by
      rw [eq_div_iff hz]; linear_combination hdiv_cancel
    have hden_eq : 1 - (1 / 2 : ℂ) * -(((z : ℂ) - 1 / 2) / (1 - 1 / 2 * (z : ℂ))) =
        (3 / 4 : ℂ) / (1 - 1 / 2 * (z : ℂ)) := by
      rw [eq_div_iff hz]; linear_combination (1 / 2 : ℂ) * hdiv_cancel
    rw [← neg_div, hnum_eq, hden_eq, div_div_div_cancel_right₀ hz]; ring
  exact isRationalEllipticUnitDiscAut_iff_orderOf.mpr ⟨by norm_num, orderOf_eq_prime he2 he_ne1⟩
end DynamicsAndOrbits
end TauCeti.unitDiscAut
