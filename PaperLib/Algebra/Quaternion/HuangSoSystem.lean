module

public import PaperLib.Algebra.Quaternion.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Negative-Parameter Division Quaternions and the Huang–So Coupled System

This module develops negative-parameter ordered-field and real division quaternion algebras
`ℍ[K,α,β] = QuaternionAlgebra K α 0 β` (`α < 0`, `β < 0`) together with the Huang–So auxiliary
cubic and coupled real polynomial system over `ℝ`:

1. **Negative-parameter division quaternion algebras**: totalized norm-inversion
   `QuaternionAlgebra.normInv`, unit criteria (via `QuaternionAlgebra.posDef_normForm_of_neg`),
   explicit `ℝ`-algebra isomorphism `QuaternionAlgebra.realDivEquiv : ℍ[ℝ,α,β] ≃ₐ[ℝ] ℍ[ℝ]`
   (and agreement with `TauCeti`'s generator-rescaling equivalences), split zero-norm witnesses
   for `0 < α` or `0 < β`, and non-commutativity when `(2 : R) ≠ 0`.
2. **Huang–So auxiliary cubic and coupled real system**: `QuaternionAlgebra.huangSoCubic`,
   existence and uniqueness of its positive root `QuaternionAlgebra.huangSoCubicPosRoot` with
   interval certification bounds, full three-branch characterization
   `QuaternionAlgebra.isHuangSoSystemSol_and_nonneg_iff` of non-negative-`Y` solutions to
   `QuaternionAlgebra.IsHuangSoSystemSol`, finiteness, and cardinality bound `≤ 2`.

## Main declarations

* `QuaternionAlgebra.isUnit_of_ne_zero_of_neg`, `QuaternionAlgebra.isUnit_iff_ne_zero_of_neg`,
  `QuaternionAlgebra.normInv`, `QuaternionAlgebra.mul_normInv_of_ne_zero`,
  `QuaternionAlgebra.normInv_mul_of_ne_zero`, `QuaternionAlgebra.realDivEquiv`,
  `QuaternionAlgebra.realDivEquiv_eq_rescale`,
  `QuaternionAlgebra.exists_ne_zero_normForm_eq_zero_of_pos_left`,
  `QuaternionAlgebra.exists_ne_zero_normForm_eq_zero_of_pos_right`,
  `QuaternionAlgebra.exists_mul_ne_comm`
* `QuaternionAlgebra.huangSoCubic`, `QuaternionAlgebra.existsUnique_pos_root_huangSoCubic`,
  `QuaternionAlgebra.huangSoCubicPosRoot`, `QuaternionAlgebra.huangSoCubicPosRoot_pos`,
  `QuaternionAlgebra.huangSoCubicPosRoot_eval`,
  `QuaternionAlgebra.huangSoCubicPosRoot_eq_of_pos_root`,
  `QuaternionAlgebra.huangSoCubicPosRoot_lt_of_eval_pos`,
  `QuaternionAlgebra.lt_huangSoCubicPosRoot_of_eval_neg`, `QuaternionAlgebra.IsHuangSoSystemSol`,
  `QuaternionAlgebra.isHuangSoSystemSol_and_nonneg_iff`,
  `QuaternionAlgebra.ncard_isHuangSoSystemSol_le_two`,
  `QuaternionAlgebra.finite_isHuangSoSystemSol`

## References

* Geanina Zaharia, Diana-Rodica Munteanu, *A Method for Solving quadratic Equations in Real
  Quaternion Algebra by using Scilab software*, arXiv:2304.08930 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open Polynomial
open scoped Quaternion

namespace QuaternionAlgebra

/-! ### 1. Negative-parameter division quaternion algebras -/

section FieldNormInv

variable {K : Type*} [Field K]

/-- Totalized multiplicative norm-inverse `(normForm α 0 β q)⁻¹ • star q` in `ℍ[K,α,β]`. -/
def normInv (α β : K) (q : ℍ[K,α,β]) : ℍ[K,α,β] := (normForm α 0 β q)⁻¹ • star q

/-- Definitional expansion of `QuaternionAlgebra.normInv`. -/
theorem normInv_def (α β : K) (q : ℍ[K,α,β]) :
    normInv α β q = (normForm α 0 β q)⁻¹ • star q := by rfl

/-- Real coordinate of `QuaternionAlgebra.normInv α β q`. -/
@[simp, grind =] theorem re_normInv (α β : K) (q : ℍ[K,α,β]) :
    (normInv α β q).re = (normForm α 0 β q)⁻¹ * q.re := by simp [normInv_def]

/-- First imaginary coordinate of `QuaternionAlgebra.normInv α β q`. -/
@[simp, grind =] theorem imI_normInv (α β : K) (q : ℍ[K,α,β]) :
    (normInv α β q).imI = -(normForm α 0 β q)⁻¹ * q.imI := by simp [normInv_def]

/-- Second imaginary coordinate of `QuaternionAlgebra.normInv α β q`. -/
@[simp, grind =] theorem imJ_normInv (α β : K) (q : ℍ[K,α,β]) :
    (normInv α β q).imJ = -(normForm α 0 β q)⁻¹ * q.imJ := by simp [normInv_def]

/-- Third imaginary coordinate of `QuaternionAlgebra.normInv α β q`. -/
@[simp, grind =] theorem imK_normInv (α β : K) (q : ℍ[K,α,β]) :
    (normInv α β q).imK = -(normForm α 0 β q)⁻¹ * q.imK := by simp [normInv_def]

/-- Totalized norm-inverse of `0` is `0`. -/
@[simp, grind =] theorem normInv_zero (α β : K) :
    normInv α β (0 : ℍ[K,α,β]) = 0 := by simp [normInv_def]

/-- Right multiplication by `normInv α β q` yields `1` whenever `normForm α 0 β q ≠ 0`. -/
theorem mul_normInv_of_ne_zero {α β : K} {q : ℍ[K,α,β]} (hq : normForm α 0 β q ≠ 0) :
    q * normInv α β q = 1 := by
  rw [normInv_def, Algebra.mul_smul_comm, self_mul_star, smul_coe, inv_mul_cancel₀ hq, coe_one]

/-- Left multiplication by `normInv α β q` yields `1` whenever `normForm α 0 β q ≠ 0`. -/
theorem normInv_mul_of_ne_zero {α β : K} {q : ℍ[K,α,β]} (hq : normForm α 0 β q ≠ 0) :
    normInv α β q * q = 1 := by
  rw [normInv_def, Algebra.smul_mul_assoc, star_mul_self, smul_coe, inv_mul_cancel₀ hq, coe_one]

/-- Reduced norm of `normInv α β q` equals `(normForm α 0 β q)⁻¹` when `normForm α 0 β q ≠ 0`. -/
theorem normForm_normInv_of_ne_zero {α β : K} {q : ℍ[K,α,β]} (hq : normForm α 0 β q ≠ 0) :
    normForm α 0 β (normInv α β q) = (normForm α 0 β q)⁻¹ :=
  eq_inv_of_mul_eq_one_right <| by
    rw [← normForm_mul, mul_normInv_of_ne_zero hq, ← coe_one, normForm_coe, one_pow]

end FieldNormInv

section OrderedFieldDivision

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Over a strict linearly ordered field with `α < 0` and `β < 0`, every nonzero quaternion
in `ℍ[K,α,β]` is a unit. -/
theorem isUnit_of_ne_zero_of_neg {α β : K} (hα : α < 0) (hβ : β < 0) {q : ℍ[K,α,β]}
    (hq : q ≠ 0) : IsUnit q := by
  rw [isUnit_iff_normForm_isUnit, isUnit_iff_ne_zero]
  exact (posDef_normForm_of_neg hα hβ q hq).ne'

/-- Over a strict linearly ordered field with `α < 0` and `β < 0`, `q` is a unit if and only if
`q ≠ 0`. -/
theorem isUnit_iff_ne_zero_of_neg {α β : K} (hα : α < 0) (hβ : β < 0) (q : ℍ[K,α,β]) :
    IsUnit q ↔ q ≠ 0 :=
  ⟨fun h h0 ↦ by subst h0; exact not_isUnit_zero h, isUnit_of_ne_zero_of_neg hα hβ⟩

/-- Over a strict linearly ordered field with `α < 0` and `β < 0`, `q * normInv α β q = 1` for
every nonzero quaternion `q`. -/
theorem mul_normInv_of_neg {α β : K} (hα : α < 0) (hβ : β < 0) {q : ℍ[K,α,β]}
    (hq : q ≠ 0) : q * normInv α β q = 1 :=
  mul_normInv_of_ne_zero (posDef_normForm_of_neg hα hβ q hq).ne'

/-- Over a strict linearly ordered field with `α < 0` and `β < 0`, `normInv α β q * q = 1` for
every nonzero quaternion `q`. -/
theorem normInv_mul_of_neg {α β : K} (hα : α < 0) (hβ : β < 0) {q : ℍ[K,α,β]}
    (hq : q ≠ 0) : normInv α β q * q = 1 :=
  normInv_mul_of_ne_zero (posDef_normForm_of_neg hα hβ q hq).ne'

end OrderedFieldDivision

section RealEquivAndWitnesses

/-- Explicit `ℝ`-algebra isomorphism `ℍ[ℝ,α,β] ≃ₐ[ℝ] ℍ[ℝ]` when `α < 0` and `β < 0`, rescaling
the imaginary generators by `√(-α)` and `√(-β)`. -/
noncomputable def realDivEquiv (α β : ℝ) (hα : α < 0) (hβ : β < 0) :
    ℍ[ℝ,α,β] ≃ₐ[ℝ] ℍ[ℝ] where
  toFun q := ⟨q.re, Real.sqrt (-α) * q.imI, Real.sqrt (-β) * q.imJ,
    Real.sqrt (-α) * Real.sqrt (-β) * q.imK⟩
  invFun q := ⟨q.re, (Real.sqrt (-α))⁻¹ * q.imI, (Real.sqrt (-β))⁻¹ * q.imJ,
    (Real.sqrt (-α))⁻¹ * (Real.sqrt (-β))⁻¹ * q.imK⟩
  left_inv q := by
    have ha := (Real.sqrt_pos.mpr (neg_pos.mpr hα)).ne'
    have hb := (Real.sqrt_pos.mpr (neg_pos.mpr hβ)).ne'
    ext <;> simp [ha, hb, mul_assoc, mul_left_comm]
  right_inv q := by
    have ha := (Real.sqrt_pos.mpr (neg_pos.mpr hα)).ne'
    have hb := (Real.sqrt_pos.mpr (neg_pos.mpr hβ)).ne'
    ext <;> simp [ha, hb, mul_assoc, mul_left_comm]
  map_mul' p q := by
    have hsa : Real.sqrt (-α) ^ 2 = -α := Real.sq_sqrt (neg_pos.mpr hα).le
    have hsb : Real.sqrt (-β) ^ 2 = -β := Real.sq_sqrt (neg_pos.mpr hβ).le
    ext <;> simp <;> ring_nf <;> simp only [hsa, hsb] <;> ring
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' r q := by ext <;> simp <;> ring

/-- Coordinate evaluation formula for `QuaternionAlgebra.realDivEquiv`. -/
theorem realDivEquiv_apply (α β : ℝ) (hα : α < 0) (hβ : β < 0) (q : ℍ[ℝ,α,β]) :
    realDivEquiv α β hα hβ q = ⟨q.re, Real.sqrt (-α) * q.imI, Real.sqrt (-β) * q.imJ,
      Real.sqrt (-α) * Real.sqrt (-β) * q.imK⟩ := by rfl

/-- Coordinate evaluation formula for `(QuaternionAlgebra.realDivEquiv α β hα hβ).symm`. -/
theorem realDivEquiv_symm_apply (α β : ℝ) (hα : α < 0) (hβ : β < 0) (q : ℍ[ℝ]) :
    (realDivEquiv α β hα hβ).symm q =
      ⟨q.re, (Real.sqrt (-α))⁻¹ * q.imI, (Real.sqrt (-β))⁻¹ * q.imJ,
        (Real.sqrt (-α))⁻¹ * (Real.sqrt (-β))⁻¹ * q.imK⟩ := by rfl

/-- Agreement of `realDivEquiv` with `TauCeti`'s `rescaleIEquiv` and `rescaleJEquiv`. -/
theorem realDivEquiv_eq_rescale (α β : ℝ) (hα : α < 0) (hβ : β < 0) :
    let u : ℝˣ := Units.mk0 (Real.sqrt (-α)) (Real.sqrt_pos.mpr (neg_pos.mpr hα)).ne'
    let v : ℝˣ := Units.mk0 (Real.sqrt (-β)) (Real.sqrt_pos.mpr (neg_pos.mpr hβ)).ne'
    have hu : α = (u : ℝ) ^ 2 * (-1 : ℝ) := by simp [u, Real.sq_sqrt (neg_pos.mpr hα).le]
    have hv : β = (v : ℝ) ^ 2 * (-1 : ℝ) := by simp [v, Real.sq_sqrt (neg_pos.mpr hβ).le]
    realDivEquiv α β hα hβ = ((AlgEquiv.cast (A := fun t ↦ ℍ[ℝ,t,β]) hu).trans
      (TauCeti.QuaternionAlgebra.rescaleIEquiv (-1) β u)).trans
      ((AlgEquiv.cast (A := fun s ↦ ℍ[ℝ,(-1 : ℝ),s]) hv).trans
        (TauCeti.QuaternionAlgebra.rescaleJEquiv (-1) 0 (-1) v)) := by
  intro u v hu hv
  have hcastI : ∀ {t s : ℝ} (h : t = s) (a b c d : ℝ),
      AlgEquiv.cast (R := ℝ) (A := fun r ↦ ℍ[ℝ,r,β]) h ⟨a, b, c, d⟩ = ⟨a, b, c, d⟩ := by
    rintro _ _ rfl _ _ _ _; rfl
  have hcastJ : ∀ {t s : ℝ} (h : t = s) (a b c d : ℝ),
      AlgEquiv.cast (R := ℝ) (A := fun r ↦ ℍ[ℝ,(-1 : ℝ),r]) h ⟨a, b, c, d⟩ = ⟨a, b, c, d⟩ := by
    rintro _ _ rfl _ _ _ _; rfl
  refine AlgEquiv.ext fun q ↦ ?_
  have hdecomp : q = (q.re : ℍ[ℝ,α,β]) + q.imI • ⟨0, 1, 0, 0⟩ +
      q.imJ • ⟨0, 0, 1, 0⟩ + q.imK • ⟨0, 0, 0, 1⟩ := by ext <;> simp
  conv_rhs => rw [hdecomp]
  simp only [AlgEquiv.trans_apply, map_add, map_smul, ← coe_algebraMap, AlgEquiv.commutes]
  rw [hcastI hu 0 1 0 0, TauCeti.QuaternionAlgebra.rescaleIEquiv_apply_i,
    hcastI hu 0 0 1 0, TauCeti.QuaternionAlgebra.rescaleIEquiv_apply_j,
    hcastI hu 0 0 0 1, TauCeti.QuaternionAlgebra.rescaleIEquiv_apply_k,
    hcastJ hv 0 (u : ℝ) 0 0, hcastJ hv 0 0 1 0, hcastJ hv 0 0 0 (u : ℝ)]
  have hs1 : (⟨0, (u : ℝ), 0, 0⟩ : ℍ[ℝ,(-1 : ℝ),((v : ℝ) ^ 2 * (-1 : ℝ))]) =
      (u : ℝ) • ⟨0, 1, 0, 0⟩ := by ext <;> simp
  have hs3 : (⟨0, 0, 0, (u : ℝ)⟩ : ℍ[ℝ,(-1 : ℝ),((v : ℝ) ^ 2 * (-1 : ℝ))]) =
      (u : ℝ) • ⟨0, 0, 0, 1⟩ := by ext <;> simp
  rw [hs1, hs3, map_smul, map_smul, TauCeti.QuaternionAlgebra.rescaleJEquiv_apply_i,
    TauCeti.QuaternionAlgebra.rescaleJEquiv_apply_j,
    TauCeti.QuaternionAlgebra.rescaleJEquiv_apply_k]
  ext <;> simp [realDivEquiv_apply, u, v, mul_comm]

/-- Image of the first imaginary generator `i` under `QuaternionAlgebra.realDivEquiv`. -/
@[simp, grind =] theorem realDivEquiv_i (α β : ℝ) (hα : α < 0) (hβ : β < 0) :
    realDivEquiv α β hα hβ ⟨0, 1, 0, 0⟩ = ⟨0, Real.sqrt (-α), 0, 0⟩ := by
  rw [realDivEquiv_apply]; simp

/-- Image of the second imaginary generator `j` under `QuaternionAlgebra.realDivEquiv`. -/
@[simp, grind =] theorem realDivEquiv_j (α β : ℝ) (hα : α < 0) (hβ : β < 0) :
    realDivEquiv α β hα hβ ⟨0, 0, 1, 0⟩ = ⟨0, 0, Real.sqrt (-β), 0⟩ := by
  rw [realDivEquiv_apply]; simp

/-- Image of the third imaginary generator `k` under `QuaternionAlgebra.realDivEquiv`. -/
@[simp, grind =] theorem realDivEquiv_k (α β : ℝ) (hα : α < 0) (hβ : β < 0) :
    realDivEquiv α β hα hβ ⟨0, 0, 0, 1⟩ = ⟨0, 0, 0, Real.sqrt (-α) * Real.sqrt (-β)⟩ := by
  rw [realDivEquiv_apply]; simp

/-- `QuaternionAlgebra.realDivEquiv` preserves the real part. -/
@[simp] theorem re_realDivEquiv (α β : ℝ) (hα : α < 0) (hβ : β < 0) (q : ℍ[ℝ,α,β]) :
    (realDivEquiv α β hα hβ q).re = q.re := by rw [realDivEquiv_apply]

/-- First imaginary coordinate of `QuaternionAlgebra.realDivEquiv α β hα hβ q`. -/
@[simp] theorem imI_realDivEquiv (α β : ℝ) (hα : α < 0) (hβ : β < 0) (q : ℍ[ℝ,α,β]) :
    (realDivEquiv α β hα hβ q).imI = Real.sqrt (-α) * q.imI := by rw [realDivEquiv_apply]

/-- Second imaginary coordinate of `QuaternionAlgebra.realDivEquiv α β hα hβ q`. -/
@[simp] theorem imJ_realDivEquiv (α β : ℝ) (hα : α < 0) (hβ : β < 0) (q : ℍ[ℝ,α,β]) :
    (realDivEquiv α β hα hβ q).imJ = Real.sqrt (-β) * q.imJ := by rw [realDivEquiv_apply]

/-- Third imaginary coordinate of `QuaternionAlgebra.realDivEquiv α β hα hβ q`. -/
@[simp] theorem imK_realDivEquiv (α β : ℝ) (hα : α < 0) (hβ : β < 0) (q : ℍ[ℝ,α,β]) :
    (realDivEquiv α β hα hβ q).imK = Real.sqrt (-α) * Real.sqrt (-β) * q.imK := by
  rw [realDivEquiv_apply]

/-- `QuaternionAlgebra.realDivEquiv` commutes with quaternion conjugation `star`. -/
@[simp] theorem star_realDivEquiv (α β : ℝ) (hα : α < 0) (hβ : β < 0) (q : ℍ[ℝ,α,β]) :
    realDivEquiv α β hα hβ (star q) = star (realDivEquiv α β hα hβ q) :=
  map_star_of_algEquiv (IsRegular.of_ne_zero (by norm_num)) (realDivEquiv α β hα hβ) q

/-- `QuaternionAlgebra.realDivEquiv` preserves the reduced norm. -/
@[simp] theorem normForm_realDivEquiv (α β : ℝ) (hα : α < 0) (hβ : β < 0) (q : ℍ[ℝ,α,β]) :
    normForm (-1) 0 (-1) (realDivEquiv α β hα hβ q) = normForm α 0 β q :=
  normForm_eq_of_algEquiv (IsRegular.of_ne_zero (by norm_num)) (realDivEquiv α β hα hβ) q

/-- Split zero-norm witness over `ℝ` when `0 < α`: `√α + i` is nonzero with zero norm. -/
theorem exists_ne_zero_normForm_eq_zero_of_pos_left {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃ q : ℍ[ℝ,α,β], q ≠ 0 ∧ normForm α 0 β q = 0 := by
  refine ⟨⟨Real.sqrt α, 1, 0, 0⟩, fun h ↦ by simpa using congrArg imI h, ?_⟩
  rw [normForm_apply_coordinates]; simp [Real.sq_sqrt hα.le]

/-- Split zero-norm witness over `ℝ` when `0 < β`: `√β + j` is nonzero with zero norm. -/
theorem exists_ne_zero_normForm_eq_zero_of_pos_right (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃ q : ℍ[ℝ,α,β], q ≠ 0 ∧ normForm α 0 β q = 0 := by
  refine ⟨⟨Real.sqrt β, 0, 1, 0⟩, fun h ↦ by simpa using congrArg imJ h, ?_⟩
  rw [normForm_apply_coordinates]; simp [Real.sq_sqrt hβ.le]

/-- Non-commutativity witness for `ℍ[R,α,β]` whenever `(2 : R) ≠ 0`: `i * j ≠ j * i`. -/
theorem exists_mul_ne_comm {R : Type*} [CommRing R] [NeZero (2 : R)] (α β : R) :
    ∃ x y : ℍ[R,α,β], x * y ≠ y * x := by
  refine ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, fun h ↦ ?_⟩
  have hk := congrArg imK h
  simp only [imK_mul, mul_zero, add_zero, sub_zero, mul_one, zero_add, zero_sub] at hk
  exact NeZero.ne (2 : R) (by rw [← one_add_one_eq_two]; linear_combination hk)

end RealEquivAndWitnesses

/-! ### 2. Huang–So auxiliary cubic and coupled real system -/

section HuangSoCubic

/-- Huang–So auxiliary cubic polynomial
`X ^ 3 + C (2 * A) * X ^ 2 + C (A ^ 2 - 4 * B) * X - C (C ^ 2)` over `ℝ`. -/
noncomputable def huangSoCubic (A B C : ℝ) : Polynomial ℝ :=
  X ^ 3 + Polynomial.C (2 * A) * X ^ 2 + Polynomial.C (A ^ 2 - 4 * B) * X - Polynomial.C (C ^ 2)

/-- Definitional expansion of `QuaternionAlgebra.huangSoCubic`. -/
theorem huangSoCubic_def (A B C : ℝ) :
    huangSoCubic A B C = X ^ 3 + Polynomial.C (2 * A) * X ^ 2 +
      Polynomial.C (A ^ 2 - 4 * B) * X - Polynomial.C (C ^ 2) := by rfl

/-- Evaluation formula `(huangSoCubic A B C).eval y = y ^ 3 + 2 * A * y ^ 2 + (A ^ 2 - 4 * B) * y
- C ^ 2`. -/
@[simp, grind =] theorem eval_huangSoCubic (A B C y : ℝ) :
    (huangSoCubic A B C).eval y = y ^ 3 + 2 * A * y ^ 2 + (A ^ 2 - 4 * B) * y - C ^ 2 := by
  rw [huangSoCubic_def]; simp only [eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C]

/-- Factored evaluation `(huangSoCubic A B C).eval y = y * ((y + A) ^ 2 - 4 * B) - C ^ 2`. -/
theorem huangSoCubic_eval_factor (A B C y : ℝ) :
    (huangSoCubic A B C).eval y = y * ((y + A) ^ 2 - 4 * B) - C ^ 2 := by
  rw [eval_huangSoCubic]; ring

/-- Formal derivative of `QuaternionAlgebra.huangSoCubic`. -/
theorem derivative_huangSoCubic (A B C : ℝ) :
    Polynomial.derivative (huangSoCubic A B C) =
      Polynomial.C 3 * X ^ 2 + Polynomial.C (4 * A) * X + Polynomial.C (A ^ 2 - 4 * B) := by
  rw [huangSoCubic_def]
  simp only [derivative_sub, derivative_add, derivative_X_pow, derivative_C_mul_X_sq,
    derivative_C_mul_X, derivative_C, sub_zero, Nat.cast_ofNat]
  rw [show Polynomial.C (2 * A * 2) = Polynomial.C (4 * A) by congr 1; ring]

private lemma huangSoCubic_factor_pos {A B C y : ℝ} (hC : C ≠ 0)
    (hAB : A < 0 → A ^ 2 < 4 * B) (hy : 0 < y) (heval : 0 ≤ (huangSoCubic A B C).eval y) :
    0 < y + A ∧ 0 < (y + A) ^ 2 - 4 * B := by
  rw [huangSoCubic_eval_factor] at heval
  have hCsq : 0 < C ^ 2 := sq_pos_of_ne_zero hC
  have hfac : 0 < (y + A) ^ 2 - 4 * B := (mul_pos_iff_of_pos_left hy).mp (by linarith)
  refine ⟨?_, hfac⟩
  by_cases hA : 0 ≤ A
  · linarith
  · have h4B := hAB (lt_of_not_ge hA)
    by_contra hyA; have hyA' : y + A ≤ 0 := le_of_not_gt hyA
    have hsq : (y + A) ^ 2 < A ^ 2 := by nlinarith
    linarith

private lemma huangSoCubic_eval_lt_of_lt {A B C y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₁₂ : y₁ < y₂)
    (hyA : 0 < y₁ + A) (hfac : 0 < (y₁ + A) ^ 2 - 4 * B) :
    (huangSoCubic A B C).eval y₁ < (huangSoCubic A B C).eval y₂ := by
  rw [huangSoCubic_eval_factor, huangSoCubic_eval_factor]
  have hsq : (y₁ + A) ^ 2 < (y₂ + A) ^ 2 := by nlinarith
  nlinarith

/-- Under `C ≠ 0` and `A < 0 → A ^ 2 < 4 * B`, the Huang–So cubic has a unique positive root. -/
theorem existsUnique_pos_root_huangSoCubic {A B C : ℝ} (hC : C ≠ 0)
    (hAB : A < 0 → A ^ 2 < 4 * B) :
    ∃! y : ℝ, 0 < y ∧ y ^ 3 + 2 * A * y ^ 2 + (A ^ 2 - 4 * B) * y - C ^ 2 = 0 := by
  let M : ℝ := 2 + |A| + |B| + C ^ 2
  have hMA : 2 + |B| ≤ M + A := by have := neg_abs_le A; dsimp only [M]; linarith [sq_nonneg C]
  have hMB : 4 ≤ (M + A) ^ 2 - 4 * B := by
    have hBabs : B ≤ |B| := le_abs_self B
    have hsq : (2 + |B|) ^ 2 ≤ (M + A) ^ 2 := by nlinarith [abs_nonneg B]
    nlinarith [sq_nonneg |B|]
  have hMpos : 0 < (huangSoCubic A B C).eval M := by
    rw [huangSoCubic_eval_factor]
    have hMC : 1 + C ^ 2 ≤ M := by dsimp only [M]; linarith [abs_nonneg A, abs_nonneg B]
    nlinarith
  have h0neg : (huangSoCubic A B C).eval 0 < 0 := by
    rw [eval_huangSoCubic]; linarith [sq_pos_of_ne_zero hC]
  obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc (by positivity : 0 ≤ M)
    (huangSoCubic A B C).continuous.continuousOn ⟨h0neg.le, hMpos.le⟩
  dsimp only at hr0
  have hrpos : 0 < r := lt_of_le_of_ne hrIcc.1 fun h0 ↦ by rw [← h0] at hr0; linarith
  refine ⟨r, ⟨hrpos, by rwa [← eval_huangSoCubic]⟩, fun y ⟨hypos, hy⟩ ↦ ?_⟩
  have hy' : (huangSoCubic A B C).eval y = 0 := by rwa [eval_huangSoCubic]
  rcases lt_trichotomy y r with hlt | rfl | hgt
  · obtain ⟨hyA, hfac⟩ := huangSoCubic_factor_pos hC hAB hypos hy'.ge
    linarith [huangSoCubic_eval_lt_of_lt (C := C) hypos hlt hyA hfac]
  · rfl
  · obtain ⟨hrA, hfac⟩ := huangSoCubic_factor_pos hC hAB hrpos hr0.ge
    linarith [huangSoCubic_eval_lt_of_lt (C := C) hrpos hgt hrA hfac]

/-- Unique strictly positive real root of `huangSoCubic A B C`. -/
noncomputable def huangSoCubicPosRoot (A B C : ℝ) : ℝ :=
  sSup {y : ℝ | 0 < y ∧ (huangSoCubic A B C).eval y = 0}

/-- Definitional expansion of `QuaternionAlgebra.huangSoCubicPosRoot`. -/
theorem huangSoCubicPosRoot_def (A B C : ℝ) :
    huangSoCubicPosRoot A B C = sSup {y : ℝ | 0 < y ∧ (huangSoCubic A B C).eval y = 0} := by rfl

private lemma huangSoCubicPosRoot_spec {A B C : ℝ} (hC : C ≠ 0)
    (hAB : A < 0 → A ^ 2 < 4 * B) :
    0 < huangSoCubicPosRoot A B C ∧
      (huangSoCubic A B C).eval (huangSoCubicPosRoot A B C) = 0 := by
  obtain ⟨r, ⟨hrpos, hr⟩, huniq⟩ := existsUnique_pos_root_huangSoCubic hC hAB
  have hset : {y : ℝ | 0 < y ∧ (huangSoCubic A B C).eval y = 0} = {r} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, eval_huangSoCubic]
    exact ⟨fun hy ↦ huniq y hy, fun hy ↦ hy ▸ ⟨hrpos, hr⟩⟩
  rw [huangSoCubicPosRoot_def, hset, csSup_singleton]
  exact ⟨hrpos, by rw [eval_huangSoCubic]; exact hr⟩

/-- Positivity of `huangSoCubicPosRoot A B C` when `C ≠ 0` and `A < 0 → A ^ 2 < 4 * B`. -/
theorem huangSoCubicPosRoot_pos {A B C : ℝ} (hC : C ≠ 0) (hAB : A < 0 → A ^ 2 < 4 * B) :
    0 < huangSoCubicPosRoot A B C := (huangSoCubicPosRoot_spec hC hAB).1

/-- Root property `(huangSoCubic A B C).eval (huangSoCubicPosRoot A B C) = 0`. -/
theorem huangSoCubicPosRoot_eval {A B C : ℝ} (hC : C ≠ 0) (hAB : A < 0 → A ^ 2 < 4 * B) :
    (huangSoCubic A B C).eval (huangSoCubicPosRoot A B C) = 0 :=
  (huangSoCubicPosRoot_spec hC hAB).2

/-- Uniqueness of positive roots: any positive root of `huangSoCubic A B C` equals
`huangSoCubicPosRoot A B C`. -/
theorem huangSoCubicPosRoot_eq_of_pos_root {A B C : ℝ} (hC : C ≠ 0)
    (hAB : A < 0 → A ^ 2 < 4 * B) {y : ℝ} (hy : 0 < y)
    (heval : (huangSoCubic A B C).eval y = 0) : huangSoCubicPosRoot A B C = y := by
  obtain ⟨_, _, huniq⟩ := existsUnique_pos_root_huangSoCubic hC hAB
  have hr := huangSoCubicPosRoot_eval hC hAB; rw [eval_huangSoCubic] at hr heval
  exact (huniq _ ⟨huangSoCubicPosRoot_pos hC hAB, hr⟩).trans (huniq y ⟨hy, heval⟩).symm

/-- Interval upper bound: `0 < y → 0 < eval y → huangSoCubicPosRoot A B C < y`. -/
theorem huangSoCubicPosRoot_lt_of_eval_pos {A B C : ℝ} (hC : C ≠ 0)
    (hAB : A < 0 → A ^ 2 < 4 * B) {y : ℝ} (hy : 0 < y)
    (heval : 0 < (huangSoCubic A B C).eval y) : huangSoCubicPosRoot A B C < y := by
  by_contra hle
  rcases eq_or_lt_of_le (le_of_not_gt hle) with heq | hlt
  · rw [heq, huangSoCubicPosRoot_eval hC hAB] at heval; exact (lt_irrefl 0) heval
  · obtain ⟨hyA, hfac⟩ := huangSoCubic_factor_pos hC hAB hy heval.le
    have hlt' := huangSoCubic_eval_lt_of_lt (C := C) hy hlt hyA hfac
    rw [huangSoCubicPosRoot_eval hC hAB] at hlt'; linarith

/-- Interval lower bound: `eval y < 0 → y < huangSoCubicPosRoot A B C`. -/
theorem lt_huangSoCubicPosRoot_of_eval_neg {A B C : ℝ} (hC : C ≠ 0)
    (hAB : A < 0 → A ^ 2 < 4 * B) {y : ℝ}
    (heval : (huangSoCubic A B C).eval y < 0) : y < huangSoCubicPosRoot A B C := by
  by_contra hle
  rcases eq_or_lt_of_le (le_of_not_gt hle) with heq | hlt
  · rw [← heq, huangSoCubicPosRoot_eval hC hAB] at heval; exact (lt_irrefl 0) heval
  · have hrpos := huangSoCubicPosRoot_pos hC hAB; have hreval := huangSoCubicPosRoot_eval hC hAB
    obtain ⟨hrA, hfac⟩ := huangSoCubic_factor_pos hC hAB hrpos hreval.ge
    have hlt' := huangSoCubic_eval_lt_of_lt (C := C) hrpos hlt hrA hfac
    rw [hreval] at hlt'; linarith

end HuangSoCubic

section HuangSoSystem

/-- Coupled Huang–So polynomial system on `(W, Y) ∈ ℝ × ℝ`:
`Y ^ 2 - (A + W ^ 2) * Y + B = 0` and `W ^ 3 + (A - 2 * Y) * W + C = 0`. -/
def IsHuangSoSystemSol (A B C W Y : ℝ) : Prop :=
  Y ^ 2 - (A + W ^ 2) * Y + B = 0 ∧ W ^ 3 + (A - 2 * Y) * W + C = 0

/-- Definitional unfolding lemma for `QuaternionAlgebra.IsHuangSoSystemSol`. -/
theorem isHuangSoSystemSol_def (A B C W Y : ℝ) :
    IsHuangSoSystemSol A B C W Y ↔
      Y ^ 2 - (A + W ^ 2) * Y + B = 0 ∧ W ^ 3 + (A - 2 * Y) * W + C = 0 := by rfl

/-- Characterization of `QuaternionAlgebra.IsHuangSoSystemSol`. -/
@[simp, grind =] theorem isHuangSoSystemSol_iff (A B C W Y : ℝ) :
    IsHuangSoSystemSol A B C W Y ↔
      Y ^ 2 - (A + W ^ 2) * Y + B = 0 ∧ W ^ 3 + (A - 2 * Y) * W + C = 0 := by rfl

private lemma huangSoSystem_sq_eval (A B C W Y : ℝ) :
    (W ^ 3 + (A - 2 * Y) * W) ^ 2 - C ^ 2 =
      (huangSoCubic A B C).eval (W ^ 2) + 4 * W ^ 2 * (Y ^ 2 - (A + W ^ 2) * Y + B) := by
  rw [eval_huangSoCubic]; ring

private lemma huangSoSystem_branch1_iff {A B W Y : ℝ} (hB : 0 ≤ B)
    (hAB : A < 0 → A ^ 2 < 4 * B) (hdisc : 4 * B ≤ A ^ 2) :
    (0 ≤ Y ∧ IsHuangSoSystemSol A B 0 W Y) ↔
      W = 0 ∧ (Y = (A + Real.sqrt (A ^ 2 - 4 * B)) / 2 ∨
        Y = (A - Real.sqrt (A ^ 2 - 4 * B)) / 2) := by
  have hA0 : 0 ≤ A := by by_contra hlt; exact (not_lt_of_ge hdisc) (hAB (lt_of_not_ge hlt))
  have hdsq : Real.sqrt (A ^ 2 - 4 * B) ^ 2 = A ^ 2 - 4 * B := Real.sq_sqrt (sub_nonneg.mpr hdisc)
  constructor
  · rintro ⟨hY0, hEq1, hEq2⟩
    have hW0 : W = 0 := by
      by_contra hWne
      have hW2Y : W ^ 2 + A = 2 * Y := by
        linarith [(mul_eq_zero.mp (show W * (W ^ 2 + A - 2 * Y) = 0 by linarith)).resolve_left hWne]
      have hYB : Y ^ 2 = B := by nlinarith
      have hYsq : Y = Real.sqrt B := by rw [← hYB, Real.sqrt_sq hY0]
      have h4 : (2 * Real.sqrt B) ^ 2 ≤ A ^ 2 := by nlinarith [Real.sq_sqrt hB]
      have hle : 2 * Real.sqrt B ≤ A := by nlinarith [Real.sqrt_nonneg B]
      exact hWne (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg W)))
    refine ⟨hW0, ?_⟩; rw [hW0] at hEq1
    have hsq : (2 * Y - A) ^ 2 = Real.sqrt (A ^ 2 - 4 * B) ^ 2 := by rw [hdsq]; linarith
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).imp (fun h ↦ by linarith) (fun h ↦ by linarith)
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨by linarith [Real.sqrt_nonneg (A ^ 2 - 4 * B)], by nlinarith [hdsq], by ring⟩
    · have hleA : Real.sqrt (A ^ 2 - 4 * B) ≤ A := by nlinarith [Real.sqrt_nonneg (A ^ 2 - 4 * B)]
      exact ⟨by linarith, by nlinarith [hdsq], by ring⟩

private lemma huangSoSystem_branch2_iff {A B W Y : ℝ} (hB : 0 ≤ B) (hdisc : A ^ 2 < 4 * B) :
    (0 ≤ Y ∧ IsHuangSoSystemSol A B 0 W Y) ↔
      (W = Real.sqrt (2 * Real.sqrt B - A) ∨ W = -Real.sqrt (2 * Real.sqrt B - A)) ∧
        Y = Real.sqrt B := by
  have hpos : 0 < 2 * Real.sqrt B - A := by
    by_cases hA : A < 0
    · linarith [Real.sqrt_nonneg B]
    · have hA0 : 0 ≤ A := le_of_not_gt hA
      have hsq : A ^ 2 < (2 * Real.sqrt B) ^ 2 := by nlinarith [Real.sq_sqrt hB]
      nlinarith [Real.sqrt_nonneg B]
  have hBsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
  constructor
  · rintro ⟨hY0, hEq1, hEq2⟩
    have hWne : W ≠ 0 := fun hW0 ↦ by rw [hW0] at hEq1; nlinarith [sq_nonneg (2 * Y - A)]
    have hW2Y : W ^ 2 + A = 2 * Y := by
      linarith [(mul_eq_zero.mp (show W * (W ^ 2 + A - 2 * Y) = 0 by linarith)).resolve_left hWne]
    have hYB : Y ^ 2 = B := by nlinarith
    have hYeq : Y = Real.sqrt B := by rw [← hYB, Real.sqrt_sq hY0]
    have hWsq : W ^ 2 = Real.sqrt (2 * Real.sqrt B - A) ^ 2 := by
      rw [Real.sq_sqrt hpos.le]; linarith
    exact ⟨sq_eq_sq_iff_eq_or_eq_neg.mp hWsq, hYeq⟩
  · rintro ⟨hW | hW, rfl⟩
    · have hWsq : W ^ 2 = 2 * Real.sqrt B - A := by rw [hW, Real.sq_sqrt hpos.le]
      exact ⟨Real.sqrt_nonneg B, by linear_combination -hBsq - Real.sqrt B * hWsq,
        by linear_combination W * hWsq⟩
    · have hWsq : W ^ 2 = 2 * Real.sqrt B - A := by rw [hW, neg_sq, Real.sq_sqrt hpos.le]
      exact ⟨Real.sqrt_nonneg B, by linear_combination -hBsq - Real.sqrt B * hWsq,
        by linear_combination W * hWsq⟩

private lemma huangSoSystem_branch3_check {A B C r W Y : ℝ} (hrpos : 0 < r)
    (hrfac : r * ((r + A) ^ 2 - 4 * B) = C ^ 2)
    (hWsq : W ^ 2 = r) (hY : Y = (r + A + C / W) / 2) :
    IsHuangSoSystemSol A B C W Y := by
  have hWne : W ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hWsq; linarith
  have hW3 : W ^ 3 = W * r := by rw [show W ^ 3 = W * W ^ 2 by ring, hWsq]
  refine ⟨?_, ?_⟩
  · rw [hY, hWsq]
    have hdiv : (C / W) ^ 2 = C ^ 2 / r := by rw [div_pow, hWsq]
    have hC2 : C ^ 2 / r = (r + A) ^ 2 - 4 * B := by field_simp [hrpos.ne']; linarith
    nlinarith [hdiv, hC2]
  · rw [hY, hW3]; field_simp [hWne]; ring

private lemma huangSoSystem_branch3_iff {A B C W Y : ℝ} (hB : 0 ≤ B) (hC : C ≠ 0)
    (hAB : A < 0 → A ^ 2 < 4 * B) :
    (0 ≤ Y ∧ IsHuangSoSystemSol A B C W Y) ↔
      (W = Real.sqrt (huangSoCubicPosRoot A B C) ∧
        Y = (huangSoCubicPosRoot A B C + A + C / Real.sqrt (huangSoCubicPosRoot A B C)) / 2) ∨
      (W = -Real.sqrt (huangSoCubicPosRoot A B C) ∧
        Y = (huangSoCubicPosRoot A B C + A - C / Real.sqrt (huangSoCubicPosRoot A B C)) / 2) := by
  set r := huangSoCubicPosRoot A B C
  have hrpos := huangSoCubicPosRoot_pos hC hAB
  have hreval := huangSoCubicPosRoot_eval hC hAB
  have hspos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
  have hssq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hrpos.le
  obtain ⟨hrA, _⟩ := huangSoCubic_factor_pos hC hAB hrpos hreval.ge
  have hrfac : r * ((r + A) ^ 2 - 4 * B) = C ^ 2 := by
    rw [huangSoCubic_eval_factor] at hreval; linarith
  constructor
  · rintro ⟨_, hEq1, hEq2⟩
    have hWne : W ≠ 0 := fun hW0 ↦ by rw [hW0] at hEq2; apply hC; linarith
    have hWeval : (huangSoCubic A B C).eval (W ^ 2) = 0 := by
      have hsq := huangSoSystem_sq_eval A B C W Y
      have hlin : W ^ 3 + (A - 2 * Y) * W = -C := by linarith
      rw [hlin, neg_sq, sub_self, hEq1] at hsq; linarith
    have hW2r : W ^ 2 = r :=
      (huangSoCubicPosRoot_eq_of_pos_root hC hAB (sq_pos_of_ne_zero hWne) hWeval).symm
    have hYeq : Y = (r + A + C / W) / 2 := by
      have hWmul : W * (r + A - 2 * Y) = -C := by
        rw [show W ^ 3 = W * r by rw [← hW2r]; ring] at hEq2; linarith
      field_simp [hWne]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hW2r.trans hssq.symm) with hWp | hWm
    · exact Or.inl ⟨hWp, by rw [hYeq, hWp]⟩
    · exact Or.inr ⟨hWm, by rw [hYeq, hWm, div_neg]; ring⟩
  · have hcsq : (C / Real.sqrt r) ^ 2 = (r + A) ^ 2 - 4 * B := by
      field_simp [hspos.ne', hrpos.ne']; rw [hssq]; linarith [hrfac]
    have hprod : ((r + A + C / Real.sqrt r) / 2) * ((r + A - C / Real.sqrt r) / 2) = B := by
      nlinarith
    have hsum : (r + A + C / Real.sqrt r) / 2 + (r + A - C / Real.sqrt r) / 2 = r + A := by ring
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by nlinarith, huangSoSystem_branch3_check hrpos hrfac hssq rfl⟩
    · exact ⟨by nlinarith, huangSoSystem_branch3_check hrpos hrfac (by rw [neg_sq, hssq])
        (by rw [div_neg]; ring)⟩

/-- Complete three-branch characterization of non-negative-`Y` solutions `(W, Y)` of
`IsHuangSoSystemSol A B C W Y` under `0 ≤ B` and `A < 0 → A ^ 2 < 4 * B`. -/
theorem isHuangSoSystemSol_and_nonneg_iff {A B C : ℝ} (hB : 0 ≤ B)
    (hAB : A < 0 → A ^ 2 < 4 * B) (W Y : ℝ) :
    (0 ≤ Y ∧ IsHuangSoSystemSol A B C W Y) ↔
      (C = 0 ∧ 4 * B ≤ A ^ 2 ∧ W = 0 ∧
        (Y = (A + Real.sqrt (A ^ 2 - 4 * B)) / 2 ∨
          Y = (A - Real.sqrt (A ^ 2 - 4 * B)) / 2)) ∨
      (C = 0 ∧ A ^ 2 < 4 * B ∧
        (W = Real.sqrt (2 * Real.sqrt B - A) ∨ W = -Real.sqrt (2 * Real.sqrt B - A)) ∧
          Y = Real.sqrt B) ∨
      (C ≠ 0 ∧
        ((W = Real.sqrt (huangSoCubicPosRoot A B C) ∧
          Y = (huangSoCubicPosRoot A B C + A +
            C / Real.sqrt (huangSoCubicPosRoot A B C)) / 2) ∨
        (W = -Real.sqrt (huangSoCubicPosRoot A B C) ∧
          Y = (huangSoCubicPosRoot A B C + A -
            C / Real.sqrt (huangSoCubicPosRoot A B C)) / 2))) := by
  by_cases hC : C = 0
  · subst hC
    by_cases hdisc : 4 * B ≤ A ^ 2
    · rw [huangSoSystem_branch1_iff hB hAB hdisc]
      refine ⟨fun h ↦ Or.inl ⟨rfl, hdisc, h⟩, ?_⟩
      rintro (⟨_, _, h⟩ | ⟨_, hlt, _⟩ | ⟨hne, _⟩)
      exacts [h, absurd hdisc hlt.not_ge, absurd rfl hne]
    · have hlt : A ^ 2 < 4 * B := lt_of_not_ge hdisc
      rw [huangSoSystem_branch2_iff hB hlt]
      refine ⟨fun h ↦ Or.inr (Or.inl ⟨rfl, hlt, h⟩), ?_⟩
      rintro (⟨_, hle, _⟩ | ⟨_, _, h⟩ | ⟨hne, _⟩)
      exacts [absurd hle hlt.not_ge, h, absurd rfl hne]
  · rw [huangSoSystem_branch3_iff hB hC hAB]
    refine ⟨fun h ↦ Or.inr (Or.inr ⟨hC, h⟩), ?_⟩
    rintro (⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h⟩); exacts [absurd h0 hC, absurd h0 hC, h]

private lemma isHuangSoSystemSol_finite_and_ncard_le_two {A B C : ℝ} (hB : 0 ≤ B)
    (hAB : A < 0 → A ^ 2 < 4 * B) :
    let S : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ IsHuangSoSystemSol A B C p.1 p.2}
    S.Finite ∧ S.ncard ≤ 2 := by
  intro S
  have hpair : ∀ a b : ℝ × ℝ, S ⊆ {a, b} → S.Finite ∧ S.ncard ≤ 2 := fun a b hs ↦
    let hf : ({a, b} : Set (ℝ × ℝ)).Finite := Set.Finite.insert a (Set.finite_singleton b)
    ⟨hf.subset hs, (Set.ncard_le_ncard hs hf).trans ((Set.ncard_insert_le a {b}).trans (by simp))⟩
  by_cases hC : C = 0
  · subst hC
    by_cases hdisc : 4 * B ≤ A ^ 2
    · refine hpair (0, (A + Real.sqrt (A ^ 2 - 4 * B)) / 2)
        (0, (A - Real.sqrt (A ^ 2 - 4 * B)) / 2) fun ⟨W, Y⟩ hp ↦ ?_
      rw [Set.mem_ofPred_eq] at hp
      rcases (huangSoSystem_branch1_iff hB hAB hdisc).mp hp with ⟨rfl, rfl | rfl⟩ <;> simp
    · have hlt : A ^ 2 < 4 * B := lt_of_not_ge hdisc
      refine hpair (Real.sqrt (2 * Real.sqrt B - A), Real.sqrt B)
        (-Real.sqrt (2 * Real.sqrt B - A), Real.sqrt B) fun ⟨W, Y⟩ hp ↦ ?_
      rw [Set.mem_ofPred_eq] at hp
      rcases (huangSoSystem_branch2_iff hB hlt).mp hp with ⟨rfl | rfl, rfl⟩ <;> simp
  · refine hpair (Real.sqrt (huangSoCubicPosRoot A B C),
        (huangSoCubicPosRoot A B C + A + C / Real.sqrt (huangSoCubicPosRoot A B C)) / 2)
      (-Real.sqrt (huangSoCubicPosRoot A B C),
        (huangSoCubicPosRoot A B C + A - C / Real.sqrt (huangSoCubicPosRoot A B C)) / 2)
      fun ⟨W, Y⟩ hp ↦ ?_
    rw [Set.mem_ofPred_eq] at hp
    rcases (huangSoSystem_branch3_iff hB hC hAB).mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Cardinality bound `≤ 2` for non-negative-`Y` solutions `(W, Y)` of
`IsHuangSoSystemSol A B C W Y` when `0 ≤ B` and `A < 0 → A ^ 2 < 4 * B`. -/
theorem ncard_isHuangSoSystemSol_le_two {A B C : ℝ} (hB : 0 ≤ B)
    (hAB : A < 0 → A ^ 2 < 4 * B) :
    {p : ℝ × ℝ | 0 ≤ p.2 ∧ IsHuangSoSystemSol A B C p.1 p.2}.ncard ≤ 2 :=
  (isHuangSoSystemSol_finite_and_ncard_le_two hB hAB).2

/-- Finiteness of the set of non-negative-`Y` solutions `(W, Y)` of `IsHuangSoSystemSol A B C W Y`
when `0 ≤ B` and `A < 0 → A ^ 2 < 4 * B`. -/
theorem finite_isHuangSoSystemSol {A B C : ℝ} (hB : 0 ≤ B) (hAB : A < 0 → A ^ 2 < 4 * B) :
    {p : ℝ × ℝ | 0 ≤ p.2 ∧ IsHuangSoSystemSol A B C p.1 p.2}.Finite :=
  (isHuangSoSystemSol_finite_and_ncard_le_two hB hAB).1

end HuangSoSystem

end QuaternionAlgebra
