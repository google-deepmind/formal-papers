/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
public import PaperLib.NumberTheory.AlgebraicIntegers.SalemTrace

/-!
# Real Algebraic Units, Pisot Units, and Salem Units

This module specializes `PaperLib.NumberTheory.IsAlgebraicUnit` to real numbers
(`Real.IsAlgebraicUnit`), defines Pisot units (`Real.IsPisotUnit`) and Salem units
(`Real.IsSalemUnit`) on top of `TauCeti.IsPisot` and `Real.IsSalem`, establishes their unit-group
characterization in `integralClosure ℤ ℝ`, their integer minimal-polynomial constant-term criterion
`IsUnit ((minpoly ℤ x).coeff 0)`, membership of inverses and integer powers in
`Algebra.adjoin ℤ {x}`, and explicit quadratic/quartic witnesses (`1 + Real.sqrt 2`, `2`, `0`, and
`salemBeta1`).

## Main declarations

* `Real.IsAlgebraicUnit`, `Real.isAlgebraicUnit_def`, `Real.isAlgebraicUnit_iff`,
  `Real.IsAlgebraicUnit.inv`, `Real.isAlgebraicUnit_iff_mem_units_integralClosure`,
  `Real.isAlgebraicUnit_iff_isUnit_minpoly_coeff_zero`.
* `Real.mem_adjoin_int_inv_of_isAlgebraicUnit`, `Real.mem_adjoin_int_zpow_of_isAlgebraicUnit`.
* `Real.IsPisotUnit`, `Real.isPisotUnit_def`, `Real.isPisotUnit_iff`,
  `Real.isPisotUnit_one_add_sqrt_two`, `Real.not_isPisotUnit_two`.
* `Real.IsSalemUnit`, `Real.isSalemUnit_def`, `Real.isSalemUnit_iff`,
  `Real.isSalemUnit_salemBeta1`, `Real.IsPisotUnit.not_isSalemUnit`.

## References

* Zuzana Masáková, Edita Pelantová, *Periodicity and pure periodicity in alternate base
  systems*, arXiv:2402.01367 (2024) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace Real

private lemma aeval_mem_adjoin_int (x : ℝ) (P : ℤ[X]) :
    aeval x P ∈ Algebra.adjoin ℤ ({x} : Set ℝ) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨P, rfl⟩

/-- A real number `x` is an *algebraic unit* if it is an algebraic unit in `ℝ`
(`PaperLib.NumberTheory.IsAlgebraicUnit x`), equivalently `x ≠ 0` and both `x` and `x⁻¹` are
integral over `ℤ`. -/
abbrev IsAlgebraicUnit (x : ℝ) : Prop :=
  PaperLib.NumberTheory.IsAlgebraicUnit x

/-- Definitional expansion of `Real.IsAlgebraicUnit`. -/
theorem isAlgebraicUnit_def {x : ℝ} :
    x.IsAlgebraicUnit ↔ x ≠ 0 ∧ IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ :=
  PaperLib.NumberTheory.isAlgebraicUnit_iff

/-- Characterization of `Real.IsAlgebraicUnit` in terms of integrality of `x` and `x⁻¹`. -/
@[grind =] theorem isAlgebraicUnit_iff {x : ℝ} :
    x.IsAlgebraicUnit ↔ x ≠ 0 ∧ IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ :=
  PaperLib.NumberTheory.isAlgebraicUnit_iff

/-- Every real algebraic unit is nonzero. -/
theorem IsAlgebraicUnit.ne_zero {x : ℝ} (h : x.IsAlgebraicUnit) : x ≠ 0 :=
  PaperLib.NumberTheory.IsAlgebraicUnit.ne_zero h

/-- Every real algebraic unit is integral over `ℤ`. -/
theorem IsAlgebraicUnit.isIntegral {x : ℝ} (h : x.IsAlgebraicUnit) : IsIntegral ℤ x :=
  PaperLib.NumberTheory.IsAlgebraicUnit.isIntegral h

/-- The multiplicative inverse of a real algebraic unit is integral over `ℤ`. -/
theorem IsAlgebraicUnit.isIntegral_inv {x : ℝ} (h : x.IsAlgebraicUnit) : IsIntegral ℤ x⁻¹ :=
  PaperLib.NumberTheory.IsAlgebraicUnit.isIntegral_inv h

/-- The multiplicative inverse of a real algebraic unit is a real algebraic unit. -/
theorem IsAlgebraicUnit.inv {x : ℝ} (h : x.IsAlgebraicUnit) : x⁻¹.IsAlgebraicUnit :=
  PaperLib.NumberTheory.IsAlgebraicUnit.inv h

/-- A real number `x` is an algebraic unit if and only if it is the coercion of a unit in the ring
of real algebraic integers `integralClosure ℤ ℝ`. -/
theorem isAlgebraicUnit_iff_mem_units_integralClosure {x : ℝ} :
    x.IsAlgebraicUnit ↔ ∃ u : (integralClosure ℤ ℝ)ˣ, (u : ℝ) = x :=
  ⟨fun ⟨_, u, hu⟩ ↦ ⟨u, congrArg Subtype.val hu⟩,
    fun ⟨u, hu⟩ ↦ ⟨hu ▸ u.val.property, u, Subtype.ext hu⟩⟩

private lemma exists_poly_mul_eq_one_of_isUnit_minpoly_coeff_zero {x : ℝ}
    (hu : IsUnit ((minpoly ℤ x).coeff 0)) :
    ∃ Q : ℤ[X], x * aeval x Q = 1 := by
  obtain ⟨v, hv⟩ := hu
  let p := minpoly ℤ x
  refine ⟨-C (↑v⁻¹ : ℤ) * p.divX, ?_⟩
  have hp : aeval x (X * p.divX + C (p.coeff 0)) = 0 := by
    rw [X_mul_divX_add]
    exact minpoly.aeval ℤ x
  simp only [map_add, map_mul, aeval_X, eq_intCast, map_intCast] at hp
  have hxdiv : x * aeval x p.divX = -((p.coeff 0 : ℤ) : ℝ) := eq_neg_of_add_eq_zero_left hp
  have hv_inv : ((↑v⁻¹ : ℤ) : ℝ) * ((v : ℤ) : ℝ) = 1 := by
    exact_mod_cast v.inv_val
  calc x * aeval x (-C (↑v⁻¹ : ℤ) * p.divX)
      = -((↑v⁻¹ : ℤ) : ℝ) * (x * aeval x p.divX) := by
          simp only [map_mul, map_neg, eq_intCast, map_intCast]; ring
    _ = ((↑v⁻¹ : ℤ) : ℝ) * ((v : ℤ) : ℝ) := by rw [hxdiv, ← hv]; ring
    _ = 1 := hv_inv

/-- A real number `x` is an algebraic unit if and only if `x` is integral over `ℤ` and the constant
coefficient `(minpoly ℤ x).coeff 0` of its integer minimal polynomial is a unit in `ℤ` (i.e.,
`± 1`). -/
theorem isAlgebraicUnit_iff_isUnit_minpoly_coeff_zero {x : ℝ} :
    x.IsAlgebraicUnit ↔ IsIntegral ℤ x ∧ IsUnit ((minpoly ℤ x).coeff 0) :=
  ⟨fun hx ↦ ⟨hx.isIntegral,
      (PaperLib.NumberTheory.isAlgebraicUnit_iff_isUnit_coeff_zero_minpoly hx.isIntegral).mp hx⟩,
    fun ⟨hx, hu⟩ ↦
      (PaperLib.NumberTheory.isAlgebraicUnit_iff_isUnit_coeff_zero_minpoly hx).mpr hu⟩

/-- If `x : ℝ` is an algebraic unit, then `x⁻¹` belongs to the subalgebra `Algebra.adjoin ℤ {x}`
generated by `x` over `ℤ`. -/
theorem mem_adjoin_int_inv_of_isAlgebraicUnit {x : ℝ} (hx : x.IsAlgebraicUnit) :
    x⁻¹ ∈ Algebra.adjoin ℤ ({x} : Set ℝ) := by
  obtain ⟨_, hu⟩ := isAlgebraicUnit_iff_isUnit_minpoly_coeff_zero.mp hx
  obtain ⟨Q, hQ⟩ := exists_poly_mul_eq_one_of_isUnit_minpoly_coeff_zero hu
  rw [inv_eq_of_mul_eq_one_right hQ]
  exact aeval_mem_adjoin_int x Q

/-- If `x : ℝ` is an algebraic unit, then every integer power `x ^ n` (`n : ℤ`) belongs to
`Algebra.adjoin ℤ {x}`. -/
theorem mem_adjoin_int_zpow_of_isAlgebraicUnit {x : ℝ} (hx : x.IsAlgebraicUnit) (n : ℤ) :
    x ^ n ∈ Algebra.adjoin ℤ ({x} : Set ℝ) := by
  rcases n with k | k
  · rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact pow_mem (Algebra.self_mem_adjoin_singleton ℤ x) k
  · rw [zpow_negSucc, ← inv_pow]
    exact pow_mem (mem_adjoin_int_inv_of_isAlgebraicUnit hx) (k + 1)

/-- Zero is not a real algebraic unit. -/
theorem not_isAlgebraicUnit_zero : ¬ (0 : ℝ).IsAlgebraicUnit :=
  PaperLib.NumberTheory.not_isAlgebraicUnit_zero

/-- The integer `2` is not a real algebraic unit. -/
theorem not_isAlgebraicUnit_two : ¬ (2 : ℝ).IsAlgebraicUnit :=
  PaperLib.NumberTheory.not_isAlgebraicUnit_two_real

/-- The quadratic algebraic integer `1 + Real.sqrt 2` is a real algebraic unit. -/
theorem isAlgebraicUnit_one_add_sqrt_two : (1 + Real.sqrt 2).IsAlgebraicUnit := by
  rw [isAlgebraicUnit_iff_isUnit_minpoly_coeff_zero]
  refine ⟨TauCeti.isPisot_one_add_sqrt_two.isIntegral, ?_⟩
  rw [minpoly_int_one_add_sqrt_two]
  simp

/-- A real number `x` is a *Pisot unit* if it is both a Pisot number (`TauCeti.IsPisot x`) and an
algebraic unit (`x.IsAlgebraicUnit`). -/
@[expose] def IsPisotUnit (x : ℝ) : Prop :=
  TauCeti.IsPisot x ∧ x.IsAlgebraicUnit

/-- Definitional expansion of `Real.IsPisotUnit`. -/
theorem isPisotUnit_def {x : ℝ} : x.IsPisotUnit ↔ TauCeti.IsPisot x ∧ x.IsAlgebraicUnit := Iff.rfl

@[simp, grind =] theorem isPisotUnit_iff {x : ℝ} :
    x.IsPisotUnit ↔ TauCeti.IsPisot x ∧ x ≠ 0 ∧ IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ := by
  simp [IsPisotUnit]

/-- Every Pisot unit is a Pisot number. -/
theorem IsPisotUnit.isPisot {x : ℝ} (h : x.IsPisotUnit) : TauCeti.IsPisot x := h.1

/-- Every Pisot unit is an algebraic unit. -/
theorem IsPisotUnit.isAlgebraicUnit {x : ℝ} (h : x.IsPisotUnit) : x.IsAlgebraicUnit := h.2

/-- Every Pisot unit is strictly greater than `1`. -/
theorem IsPisotUnit.one_lt {x : ℝ} (h : x.IsPisotUnit) : 1 < x := h.isPisot.one_lt

/-- Every Pisot unit is integral over `ℤ`. -/
theorem IsPisotUnit.isIntegral {x : ℝ} (h : x.IsPisotUnit) : IsIntegral ℤ x :=
  h.isPisot.isIntegral

/-- The quadratic unit `1 + Real.sqrt 2` is a Pisot unit. -/
theorem isPisotUnit_one_add_sqrt_two : (1 + Real.sqrt 2).IsPisotUnit :=
  ⟨TauCeti.isPisot_one_add_sqrt_two, isAlgebraicUnit_one_add_sqrt_two⟩

/-- The Pisot number `2` is not a Pisot unit. -/
theorem not_isPisotUnit_two : ¬ (2 : ℝ).IsPisotUnit :=
  fun h ↦ not_isAlgebraicUnit_two h.isAlgebraicUnit

/-- A real number `x` is a *Salem unit* if it is both a Salem number (`x.IsSalem`) and an algebraic
unit (`x.IsAlgebraicUnit`). -/
@[expose] def IsSalemUnit (x : ℝ) : Prop :=
  x.IsSalem ∧ x.IsAlgebraicUnit

/-- Definitional expansion of `Real.IsSalemUnit`. -/
theorem isSalemUnit_def {x : ℝ} : x.IsSalemUnit ↔ x.IsSalem ∧ x.IsAlgebraicUnit := Iff.rfl

@[simp, grind =] theorem isSalemUnit_iff {x : ℝ} :
    x.IsSalemUnit ↔
      (1 < x ∧ (IsIntegral ℤ x ∧ ∀ γ ∈ (minpoly ℚ x).rootSet ℂ, γ ≠ (x : ℂ) → ‖γ‖ ≤ 1) ∧
          ∃ γ ∈ (minpoly ℚ x).rootSet ℂ, ‖γ‖ = 1) ∧
        x ≠ 0 ∧ IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ := by
  simp [IsSalemUnit]

/-- Every Salem unit is a Salem number. -/
theorem IsSalemUnit.isSalem {x : ℝ} (h : x.IsSalemUnit) : x.IsSalem := h.1

/-- Every Salem unit is an algebraic unit. -/
theorem IsSalemUnit.isAlgebraicUnit {x : ℝ} (h : x.IsSalemUnit) : x.IsAlgebraicUnit := h.2

/-- Every Salem unit is strictly greater than `1`. -/
theorem IsSalemUnit.one_lt {x : ℝ} (h : x.IsSalemUnit) : 1 < x := h.isSalem.one_lt

/-- Every Salem unit is integral over `ℤ`. -/
theorem IsSalemUnit.isIntegral {x : ℝ} (h : x.IsSalemUnit) : IsIntegral ℤ x :=
  h.isSalem.isIntegral

/-- No Pisot unit is a Salem unit. -/
theorem IsPisotUnit.not_isSalemUnit {x : ℝ} (h : x.IsPisotUnit) : ¬ x.IsSalemUnit :=
  fun hs ↦ h.isPisot.not_isSalem hs.isSalem

/-- The degree-`4` Salem number `salemBeta1` (dominant real root of
`X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 - 4 * X + 1`) is a Salem unit. -/
theorem isSalemUnit_salemBeta1 : salemBeta1.IsSalemUnit :=
  ⟨isSalem_salemBeta1, PaperLib.NumberTheory.isAlgebraicUnit_salemBeta1⟩

end Real
