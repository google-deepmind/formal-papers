/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Formal Laurent Series at Infinity and Drinfeld Polynomials for Yangians

This module develops formal Laurent series at infinity `ℂ((u⁻¹))` (modeled canonically via
`LaurentSeries ℂ` with indeterminate `T = u⁻¹`), including the polynomial embedding `u ↦ T⁻¹`,
the shift and scaling `ℂ`-algebra automorphisms `u ↦ u + c` and `u ↦ u / d`, highest-weight
generating series, the Drinfeld polynomial predicate `HasDrinfeldPoly`, the scaling lemma, and
the unique Laurent factorization with explicit coefficient recurrences.

## Main declarations

* `Yangian.polyToLaurent`: `ℂ`-algebra embedding `ℂ[u] →ₐ[ℂ] ℂ((u⁻¹))` sending `X ↦ T⁻¹`.
* `Yangian.laurentShift`: `ℂ`-algebra automorphism of `LaurentSeries ℂ` sending `u ↦ u + c`,
  with explicit coefficient formulas for `laurentShift 1` and compatibility with `polyToLaurent`.
* `Yangian.laurentScale`: `ℂ`-algebra automorphism of `LaurentSeries ℂ` sending `u ↦ u / d`
  (`d ≠ 0`), compatible with `laurentShift` and `polyToLaurent`.
* `Yangian.weightSeries`, `Yangian.weightMul`: generating series
  `1 + ∑ r ≥ 0, μ r * u⁻¹ ^ (r + 1)` and convolution of highest-weight sequences.
* `Yangian.HasDrinfeldPoly`, `Yangian.hasDrinfeldPoly_unique`,
  `Yangian.hasDrinfeldPoly_natDegree`, `Yangian.hasDrinfeldPoly_scale`: Drinfeld polynomial
  predicate, uniqueness, degree identity `μ 0 = d * P.natDegree`, and scaling equivalence.
* `Yangian.IsMonicLaurentOfDeg`, `Yangian.existsUnique_drinfeldLaurent`,
  `Yangian.drinfeldLaurent_coeff_nonneg`, `Yangian.drinfeldLaurent_coeff_pos`,
  `Yangian.hasDrinfeldPoly_iff_coeff_pos_eq_zero`: unique monic degree-`n` Laurent series
  factorization of `weightSeries μ` when `μ 0 = n`, explicit coefficient recurrences, and
  polynomiality criterion.

## References

* Mikhail Gradov, Aleksei Ilin, *Finite-dimensional irreducible representations of Yangians*,
  arXiv:2610.39589 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Yangian

open HahnSeries

/-! ### Polynomial Embedding into Formal Laurent Series at Infinity -/

/-- The `ℂ`-algebra homomorphism `ℂ[u] →ₐ[ℂ] ℂ((u⁻¹))` embedding a polynomial in `u` as a
formal Laurent series at infinity via `u ↦ T⁻¹ = HahnSeries.single (-1) 1`. -/
noncomputable def polyToLaurent : Polynomial ℂ →ₐ[ℂ] LaurentSeries ℂ :=
  Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : ℂ))

theorem polyToLaurent_def :
    polyToLaurent = Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : ℂ)) := rfl

@[simp]
theorem polyToLaurent_X :
    polyToLaurent Polynomial.X = HahnSeries.single (-1 : ℤ) (1 : ℂ) := Polynomial.aeval_X _

private lemma algebraMap_laurent_eq_C (c : ℂ) :
    algebraMap ℂ (LaurentSeries ℂ) c = HahnSeries.C c := by
  change HahnSeries.ofPowerSeries ℤ ℂ (algebraMap ℂ (PowerSeries ℂ) c) = HahnSeries.C c
  rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    HahnSeries.ofPowerSeries_C]

@[simp]
theorem polyToLaurent_C (c : ℂ) : polyToLaurent (Polynomial.C c) = HahnSeries.C c := by
  rw [polyToLaurent_def, Polynomial.aeval_C, algebraMap_laurent_eq_C]

@[simp]
theorem polyToLaurent_X_pow (k : ℕ) :
    polyToLaurent (Polynomial.X ^ k) = HahnSeries.single (-(k : ℤ)) (1 : ℂ) := by
  rw [map_pow, polyToLaurent_X, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_neg_one]

theorem polyToLaurent_coeff_eq (P : Polynomial ℂ) (m : ℤ) :
    (polyToLaurent P).coeff m = ∑ k ∈ P.support, if m = -(k : ℤ) then P.coeff k else 0 := by
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  rw [map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, polyToLaurent_C, polyToLaurent_X_pow, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, HahnSeries.coeff_single, smul_eq_mul]
  split_ifs <;> simp

@[simp]
theorem polyToLaurent_coeff_neg_nat (P : Polynomial ℂ) (k : ℕ) :
    (polyToLaurent P).coeff (-(k : ℤ)) = P.coeff k := by
  rw [polyToLaurent_coeff_eq]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [show (-(k : ℤ)) ≠ -(b : ℤ) by omega])
      (fun h ↦ absurd hk h)]; simp
  · rw [Polynomial.mem_support_iff, not_not] at hk; rw [hk]
    exact Finset.sum_eq_zero fun b hb ↦ by
      have : b ≠ k := by rintro rfl; exact Polynomial.mem_support_iff.mp hb hk
      simp [show (-(k : ℤ)) ≠ -(b : ℤ) by omega]

@[simp]
theorem polyToLaurent_coeff_pos (P : Polynomial ℂ) {k : ℤ} (hk : 0 < k) :
    (polyToLaurent P).coeff k = 0 := by
  rw [polyToLaurent_coeff_eq]
  exact Finset.sum_eq_zero fun b _ ↦ by simp [show k ≠ -(b : ℤ) by omega]

@[simp]
theorem polyToLaurent_injective : Function.Injective polyToLaurent := fun _ _ hPQ ↦ by
  ext k; simpa using congrArg (fun F : LaurentSeries ℂ ↦ F.coeff (-(k : ℤ))) hPQ

@[simp]
theorem polyToLaurent_ne_zero_of_monic {P : Polynomial ℂ} (hP : P.Monic) :
    polyToLaurent P ≠ 0 :=
  fun h ↦ hP.ne_zero (polyToLaurent_injective (h.trans (map_zero _).symm))

/-! ### Shift Automorphism `u ↦ u + c` on `LaurentSeries ℂ` -/

/-- The generating power series `T / (1 + c T)` substituted for `T = u⁻¹` under `u ↦ u + c`. -/
noncomputable def shiftGen (c : ℂ) : PowerSeries ℂ :=
  PowerSeries.X * (1 + PowerSeries.C c * PowerSeries.X)⁻¹

private lemma inv_one_add_C_mul_X_eq_geom (c : ℂ) :
    (1 + PowerSeries.C c * PowerSeries.X)⁻¹ = PowerSeries.mk fun k ↦ (-c) ^ k := by
  symm; rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (PowerSeries.mk fun k ↦ (-c) ^ k) *
      PowerSeries.coeff j (1 + PowerSeries.C c * PowerSeries.X))]
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m)]
    have hcoeff : ∀ j : ℕ, PowerSeries.coeff j (1 + PowerSeries.C c * PowerSeries.X) =
        if j = 0 then 1 else if j = 1 then c else 0 := fun j ↦ by
      match j with
      | 0 | 1 => simp
      | j'' + 2 =>
        rw [map_add, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right (by omega), mul_zero]; simp
    simp_rw [PowerSeries.coeff_mk, hcoeff]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero fun x hx ↦ by
      rw [Finset.mem_range] at hx
      simp [show m + 1 - x ≠ 0 by omega, show m + 1 - x ≠ 1 by omega], zero_add]
    simp [show m + 1 - m = 1 by omega, pow_succ]

private lemma coeff_shiftGen (c : ℂ) (k : ℕ) :
    PowerSeries.coeff k (shiftGen c) = if k = 0 then 0 else (-c) ^ (k - 1) := by
  rw [shiftGen, inv_one_add_C_mul_X_eq_geom]
  cases k with
  | zero => simp
  | succ k' => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]; simp

private lemma constantCoeff_shiftGen (c : ℂ) : PowerSeries.constantCoeff (shiftGen c) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_shiftGen]; simp

/-- `shiftGen c` has vanishing constant term and therefore admits formal power series
substitution. -/
theorem hasSubst_shiftGen (c : ℂ) : PowerSeries.HasSubst (shiftGen c) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_shiftGen c)

/-- The `ℂ`-algebra endomorphism of `PowerSeries ℂ` substituting `T ↦ shiftGen c`. -/
noncomputable def powerSeriesShiftHom (c : ℂ) : PowerSeries ℂ →ₐ[ℂ] PowerSeries ℂ :=
  PowerSeries.substAlgHom (hasSubst_shiftGen c)

private lemma powerSeriesShiftHom_shiftGen (c₁ c₂ : ℂ) :
    powerSeriesShiftHom c₂ (shiftGen c₁) = shiftGen (c₁ + c₂) := by
  have hsg : ∀ c : ℂ, shiftGen c * (1 + PowerSeries.C c * PowerSeries.X) = PowerSeries.X :=
    fun c ↦ by rw [shiftGen, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]
  have hX : powerSeriesShiftHom c₂ PowerSeries.X = shiftGen c₂ :=
    PowerSeries.substAlgHom_X (hasSubst_shiftGen c₂)
  have hC : ∀ a, powerSeriesShiftHom c₂ (PowerSeries.C a) = PowerSeries.C a := fun a ↦ by
    rw [powerSeriesShiftHom, PowerSeries.coe_substAlgHom]; exact PowerSeries.subst_C a
  have hmul : (1 + PowerSeries.C c₁ * shiftGen c₂) * (1 + PowerSeries.C c₂ * PowerSeries.X) =
      1 + PowerSeries.C (c₁ + c₂) * PowerSeries.X := by
    calc (1 + PowerSeries.C c₁ * shiftGen c₂) * (1 + PowerSeries.C c₂ * PowerSeries.X)
        = (1 + PowerSeries.C c₂ * PowerSeries.X) +
            PowerSeries.C c₁ * (shiftGen c₂ * (1 + PowerSeries.C c₂ * PowerSeries.X)) := by ring
      _ = 1 + PowerSeries.C c₂ * PowerSeries.X + PowerSeries.C c₁ * PowerSeries.X := by rw [hsg]
      _ = 1 + PowerSeries.C (c₁ + c₂) * PowerSeries.X := by rw [map_add]; ring
  have hunit : (1 + PowerSeries.C c₁ * shiftGen c₂) *
      powerSeriesShiftHom c₂ (1 + PowerSeries.C c₁ * PowerSeries.X)⁻¹ = 1 := by
    have h1 := congrArg (powerSeriesShiftHom c₂)
      (PowerSeries.mul_inv_cancel (1 + PowerSeries.C c₁ * PowerSeries.X) (by simp))
    rwa [map_mul, map_one, map_add, map_one, map_mul, hC, hX] at h1
  have h1 : powerSeriesShiftHom c₂ (shiftGen c₁) * (1 + PowerSeries.C (c₁ + c₂) * PowerSeries.X) =
      PowerSeries.X := by
    rw [shiftGen, map_mul, hX, ← hmul]
    calc shiftGen c₂ * powerSeriesShiftHom c₂ (1 + PowerSeries.C c₁ * PowerSeries.X)⁻¹ *
            ((1 + PowerSeries.C c₁ * shiftGen c₂) * (1 + PowerSeries.C c₂ * PowerSeries.X))
        = (shiftGen c₂ * (1 + PowerSeries.C c₂ * PowerSeries.X)) *
          ((1 + PowerSeries.C c₁ * shiftGen c₂) *
            powerSeriesShiftHom c₂ (1 + PowerSeries.C c₁ * PowerSeries.X)⁻¹) := by ring
      _ = PowerSeries.X := by rw [hsg, hunit, mul_one]
  calc powerSeriesShiftHom c₂ (shiftGen c₁)
      = powerSeriesShiftHom c₂ (shiftGen c₁) *
        ((1 + PowerSeries.C (c₁ + c₂) * PowerSeries.X) *
          (1 + PowerSeries.C (c₁ + c₂) * PowerSeries.X)⁻¹) := by
            rw [PowerSeries.mul_inv_cancel _ (by simp), mul_one]
    _ = (powerSeriesShiftHom c₂ (shiftGen c₁) *
          (1 + PowerSeries.C (c₁ + c₂) * PowerSeries.X)) *
        (1 + PowerSeries.C (c₁ + c₂) * PowerSeries.X)⁻¹ := by ring
    _ = shiftGen (c₁ + c₂) := by rw [h1]; rfl

private lemma powerSeriesShiftHom_comp (c₁ c₂ : ℂ) :
    (powerSeriesShiftHom c₂).comp (powerSeriesShiftHom c₁) = powerSeriesShiftHom (c₁ + c₂) := by
  refine AlgHom.ext fun f ↦ ?_
  have hsg := powerSeriesShiftHom_shiftGen c₁ c₂
  rw [powerSeriesShiftHom, PowerSeries.coe_substAlgHom] at hsg
  simp only [AlgHom.comp_apply, powerSeriesShiftHom, PowerSeries.coe_substAlgHom]
  rw [PowerSeries.subst_comp_subst_apply (hasSubst_shiftGen c₁) (hasSubst_shiftGen c₂), hsg]

private lemma powerSeriesShiftHom_zero :
    powerSeriesShiftHom 0 = AlgHom.id ℂ (PowerSeries ℂ) := by
  ext f
  have h0 : shiftGen 0 = PowerSeries.X := by
    rw [shiftGen, map_zero, zero_mul, add_zero, inv_one, mul_one]
  simp [powerSeriesShiftHom, PowerSeries.coe_substAlgHom, h0]

/-- `shiftGen c` becomes invertible when embedded in the field `LaurentSeries ℂ`. -/
theorem isUnit_ofPowerSeries_shiftGen (c : ℂ) :
    IsUnit (HahnSeries.ofPowerSeries ℤ ℂ (shiftGen c)) := by
  refine isUnit_iff_ne_zero.mpr fun h ↦ ?_
  have h1 := congrArg (fun F : LaurentSeries ℂ ↦ F.coeff 1) h
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
    coeff_shiftGen] at h1
  simp at h1

/-- Underlying ring endomorphism for `laurentShift`. -/
noncomputable def laurentShiftRingHom (c : ℂ) : LaurentSeries ℂ →+* LaurentSeries ℂ :=
  IsLocalization.Away.lift (R := PowerSeries ℂ) (S := LaurentSeries ℂ) (P := LaurentSeries ℂ)
    PowerSeries.X (g := (HahnSeries.ofPowerSeries ℤ ℂ).comp (powerSeriesShiftHom c).toRingHom)
    (by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        powerSeriesShiftHom, PowerSeries.substAlgHom_X]
      exact isUnit_ofPowerSeries_shiftGen c)

/-- Underlying `ℂ`-algebra endomorphism for `laurentShift`. -/
noncomputable def laurentShiftHom (c : ℂ) : LaurentSeries ℂ →ₐ[ℂ] LaurentSeries ℂ where
  __ := laurentShiftRingHom c
  commutes' a := by
    change laurentShiftRingHom c (algebraMap ℂ (LaurentSeries ℂ) a) =
      algebraMap ℂ (LaurentSeries ℂ) a
    rw [algebraMap_laurent_eq_C, ← HahnSeries.ofPowerSeries_C,
      show HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C a) =
        algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) (PowerSeries.C a) from rfl,
      laurentShiftRingHom, IsLocalization.Away.lift_eq]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      powerSeriesShiftHom, PowerSeries.coe_substAlgHom, PowerSeries.subst_C]
    rfl

private lemma laurentShiftHom_ofPowerSeries (c : ℂ) (f : PowerSeries ℂ) :
    laurentShiftHom c (HahnSeries.ofPowerSeries ℤ ℂ f) =
      HahnSeries.ofPowerSeries ℤ ℂ (powerSeriesShiftHom c f) := by
  change laurentShiftRingHom c (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) f) = _
  rw [laurentShiftRingHom, IsLocalization.Away.lift_eq]; rfl

private lemma laurentShiftHom_comp (c₁ c₂ : ℂ) :
    (laurentShiftHom c₂).comp (laurentShiftHom c₁) = laurentShiftHom (c₁ + c₂) := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : PowerSeries ℂ))
  refine RingHom.ext fun f ↦ ?_
  simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.comp_apply, LaurentSeries.coe_algebraMap]
  rw [laurentShiftHom_ofPowerSeries, laurentShiftHom_ofPowerSeries, laurentShiftHom_ofPowerSeries,
    ← AlgHom.comp_apply, powerSeriesShiftHom_comp]

private lemma laurentShiftHom_zero : laurentShiftHom 0 = AlgHom.id ℂ (LaurentSeries ℂ) := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : PowerSeries ℂ))
  refine RingHom.ext fun f ↦ ?_
  simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.id_apply, LaurentSeries.coe_algebraMap]
  rw [laurentShiftHom_ofPowerSeries, powerSeriesShiftHom_zero, AlgHom.id_apply]

/-- The `ℂ`-algebra automorphism of `LaurentSeries ℂ` implementing the shift `u ↦ u + c`,
i.e. `T ↦ T / (1 + c T)`. -/
noncomputable def laurentShift (c : ℂ) : LaurentSeries ℂ ≃ₐ[ℂ] LaurentSeries ℂ where
  __ := AlgEquiv.ofAlgHom (laurentShiftHom c) (laurentShiftHom (-c))
    (by rw [laurentShiftHom_comp, neg_add_cancel, laurentShiftHom_zero])
    (by rw [laurentShiftHom_comp, add_neg_cancel, laurentShiftHom_zero])
  map_smul' a F := by
    change laurentShiftHom c (a • F) = a • laurentShiftHom c F
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul,
      ← algebraMap_laurent_eq_C, AlgHom.commutes]

theorem laurentShift_def (c : ℂ) (F : LaurentSeries ℂ) :
    laurentShift c F = laurentShiftHom c F := rfl

@[simp]
theorem laurentShift_symm (c : ℂ) : (laurentShift c).symm = laurentShift (-c) := by ext F; rfl

@[simp]
theorem laurentShift_zero (F : LaurentSeries ℂ) : laurentShift 0 F = F := by
  rw [laurentShift_def, laurentShiftHom_zero, AlgHom.id_apply]

theorem laurentShift_comp_apply (c₁ c₂ : ℂ) (F : LaurentSeries ℂ) :
    laurentShift c₂ (laurentShift c₁ F) = laurentShift (c₁ + c₂) F := by
  rw [laurentShift_def, laurentShift_def, laurentShift_def, ← AlgHom.comp_apply,
    laurentShiftHom_comp]

theorem laurentShift_ofPowerSeries (c : ℂ) (f : PowerSeries ℂ) :
    laurentShift c (HahnSeries.ofPowerSeries ℤ ℂ f) =
      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.subst (shiftGen c) f) := by
  rw [laurentShift_def, laurentShiftHom_ofPowerSeries, powerSeriesShiftHom,
    PowerSeries.coe_substAlgHom]

theorem laurentShift_C (c a : ℂ) : laurentShift c (HahnSeries.C a) = HahnSeries.C a := by
  rw [laurentShift_def, ← algebraMap_laurent_eq_C, AlgHom.commutes]

@[simp]
theorem laurentShift_single_zero (c a : ℂ) :
    laurentShift c (HahnSeries.single 0 a) = HahnSeries.single 0 a := by
  simpa only [HahnSeries.C_apply] using laurentShift_C c a

@[simp]
theorem laurentShift_single_neg_one (c : ℂ) :
    laurentShift c (HahnSeries.single (-1 : ℤ) (1 : ℂ)) =
      HahnSeries.single (-1 : ℤ) (1 : ℂ) + HahnSeries.C c := by
  have hT : laurentShift c (HahnSeries.single (1 : ℤ) (1 : ℂ)) *
      (1 + HahnSeries.C c * HahnSeries.single (1 : ℤ) (1 : ℂ)) =
      HahnSeries.single (1 : ℤ) (1 : ℂ) := by
    rw [← HahnSeries.ofPowerSeries_X, laurentShift_ofPowerSeries,
      PowerSeries.subst_X (hasSubst_shiftGen c)]
    have h := congrArg (HahnSeries.ofPowerSeries ℤ ℂ)
      (show shiftGen c * (1 + PowerSeries.C c * PowerSeries.X) = PowerSeries.X by
        rw [shiftGen, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one])
    simpa [map_mul, map_add, map_one, HahnSeries.ofPowerSeries_C,
      HahnSeries.ofPowerSeries_X] using h
  have h1 : laurentShift c (HahnSeries.single (-1 : ℤ) (1 : ℂ)) *
      laurentShift c (HahnSeries.single (1 : ℤ) (1 : ℂ)) = 1 := by
    rw [← map_mul, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
      ← HahnSeries.C_apply, map_one, map_one]
  have hTne : laurentShift c (HahnSeries.single (1 : ℤ) (1 : ℂ)) ≠ 0 :=
    fun h0 ↦ zero_ne_one (by rw [h0, mul_zero] at h1; exact h1)
  refine mul_left_cancel₀ hTne (by
    rw [mul_comm, h1]
    calc (1 : LaurentSeries ℂ)
        = HahnSeries.single (1 : ℤ) (1 : ℂ) * HahnSeries.single (-1 : ℤ) (1 : ℂ) := by simp
      _ = laurentShift c (HahnSeries.single (1 : ℤ) (1 : ℂ)) *
          (1 + HahnSeries.C c * HahnSeries.single (1 : ℤ) (1 : ℂ)) *
          HahnSeries.single (-1 : ℤ) (1 : ℂ) := by rw [hT]
      _ = laurentShift c (HahnSeries.single (1 : ℤ) (1 : ℂ)) *
          (HahnSeries.single (-1 : ℤ) (1 : ℂ) + HahnSeries.C c) := by
            rw [mul_assoc, add_mul, one_mul, mul_assoc, HahnSeries.single_mul_single,
              add_neg_cancel, mul_one]; simp [HahnSeries.C_apply])

/-- Compatibility of `laurentShift` with the polynomial embedding `polyToLaurent`. -/
theorem laurentShift_polyToLaurent (c : ℂ) (P : Polynomial ℂ) :
    laurentShift c (polyToLaurent P) =
      polyToLaurent (P.comp (Polynomial.X + Polynomial.C c)) := by
  have hcomp :
      (laurentShiftHom c).comp polyToLaurent =
        polyToLaurent.comp (Polynomial.aeval (Polynomial.X + Polynomial.C c)) := by
    apply Polynomial.algHom_ext
    simp [← laurentShift_def]
  simpa [laurentShift_def, Polynomial.comp_eq_aeval] using AlgHom.congr_fun hcomp P

/-! ### Explicit Coefficient Formulas for `laurentShift 1` -/
private lemma sum_range_choose_add (a k : ℕ) :
    ∑ x ∈ Finset.range (k + 1), Nat.choose (a + x) x = Nat.choose (a + k + 1) k := by
  induction k with
  | zero => simp
  | succ k' ih =>
    rw [Finset.sum_range_succ, ih, show a + (k' + 1) + 1 = (a + k' + 1) + 1 by omega,
      Nat.choose_succ_succ (a + k' + 1) k', show a + (k' + 1) = a + k' + 1 by omega, add_comm]

private lemma coeff_inv_one_add_X_pow (t k : ℕ) (ht : 1 ≤ t) :
    PowerSeries.coeff k (((1 + PowerSeries.X : PowerSeries ℂ)⁻¹) ^ t) =
      (-1 : ℂ) ^ k * (Nat.choose (t + k - 1) k : ℂ) := by
  have h1 : (1 + PowerSeries.X : PowerSeries ℂ)⁻¹ = PowerSeries.mk fun m ↦ (-1 : ℂ) ^ m := by
    simpa [map_one, one_mul] using inv_one_add_C_mul_X_eq_geom 1
  induction t generalizing k with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => rw [pow_one, h1, PowerSeries.coeff_mk]; simp
    | succ t' =>
      rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (((1 + PowerSeries.X : PowerSeries ℂ)⁻¹) ^ (t' + 1)) *
          PowerSeries.coeff j (1 + PowerSeries.X)⁻¹)]
      calc ∑ x ∈ Finset.range (k + 1),
              PowerSeries.coeff x (((1 + PowerSeries.X : PowerSeries ℂ)⁻¹) ^ (t' + 1)) *
                PowerSeries.coeff (k - x) (1 + PowerSeries.X)⁻¹
          = ∑ x ∈ Finset.range (k + 1), (-1 : ℂ) ^ k * (Nat.choose (t' + x) x : ℂ) :=
              Finset.sum_congr rfl fun x hx ↦ by
                rw [Finset.mem_range] at hx
                rw [ih x (by omega), h1, PowerSeries.coeff_mk,
                  show t' + 1 + x - 1 = t' + x by omega]
                have hpow : (-1 : ℂ) ^ x * (-1 : ℂ) ^ (k - x) = (-1 : ℂ) ^ k := by
                  rw [← pow_add, Nat.add_sub_of_le (by omega)]
                linear_combination (Nat.choose (t' + x) x : ℂ) * hpow
        _ = (-1 : ℂ) ^ k * ∑ x ∈ Finset.range (k + 1), (Nat.choose (t' + x) x : ℂ) := by
              rw [Finset.mul_sum]
        _ = (-1 : ℂ) ^ k * (Nat.choose (t' + 1 + 1 + k - 1) k : ℂ) := by
              rw [show t' + 1 + 1 + k - 1 = t' + k + 1 by omega]; congr 1
              exact_mod_cast sum_range_choose_add t' k

private lemma coeff_shiftGen_one_pow (t r : ℕ) (ht : 1 ≤ t) :
    PowerSeries.coeff r (shiftGen 1 ^ t) =
      if t ≤ r then (-1 : ℂ) ^ (r - t) * (Nat.choose (r - 1) (r - t) : ℂ) else 0 := by
  have hdef : shiftGen 1 = PowerSeries.X * (1 + PowerSeries.X : PowerSeries ℂ)⁻¹ := by
    simp [shiftGen]
  rw [hdef, mul_pow, PowerSeries.coeff_X_pow_mul']
  split_ifs with htr
  · rw [coeff_inv_one_add_X_pow t (r - t) ht, show t + (r - t) - 1 = r - 1 by omega]
  · rfl

private lemma coeff_laurentShift_one_ofPowerSeries (f : PowerSeries ℂ) (r : ℕ) (hr : 1 ≤ r) :
    (laurentShift 1 (HahnSeries.ofPowerSeries ℤ ℂ f)).coeff (r : ℤ) =
      ∑ t ∈ Finset.Icc 1 r,
        (-1 : ℂ) ^ (r - t) * PowerSeries.coeff t f * (Nat.choose (r - 1) (r - t) : ℂ) := by
  rw [laurentShift_ofPowerSeries, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_subst' (hasSubst_shiftGen 1),
    finsum_eq_sum_of_support_subset (s := Finset.Icc 1 r)]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_Icc] at ht
    rw [smul_eq_mul, coeff_shiftGen_one_pow t r ht.1, ite_eq_left ht.2]; ring
  · intro t ht
    rw [Function.mem_support] at ht; rw [Finset.coe_Icc, Set.mem_Icc]
    cases t with
    | zero =>
      simp only [pow_zero, PowerSeries.coeff_one, ite_eq_right (by omega : r ≠ 0), smul_zero,
        ne_eq, not_true_eq_false] at ht
    | succ t' =>
      refine ⟨by omega, ?_⟩
      by_contra hlt; push Not at hlt
      rw [smul_eq_mul, coeff_shiftGen_one_pow (t' + 1) r (by omega), ite_eq_right (by omega),
        mul_zero] at ht
      exact ht rfl

private lemma coeff_poly_trunc (n : ℕ) (f : ℕ → ℂ) (k : ℕ) :
    (∑ t ∈ Finset.range (n + 1), Polynomial.C (f t) * Polynomial.X ^ t).coeff k =
      if k ≤ n then f k else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hkn
  · rw [Finset.sum_eq_single k (fun _ _ hbk ↦ by simp [Ne.symm hbk])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; simp
  · exact Finset.sum_eq_zero fun b hb ↦ by
      rw [Finset.mem_range] at hb; simp [show k ≠ b by omega]

private noncomputable def polyPart (n : ℕ) (F : LaurentSeries ℂ) : Polynomial ℂ :=
  ∑ t ∈ Finset.range (n + 1), Polynomial.C (F.coeff (-(t : ℤ))) * Polynomial.X ^ t

private noncomputable def posPart (F : LaurentSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ if k = 0 then 0 else F.coeff (k : ℤ)

private lemma laurentShift_one_decomp (n : ℕ) (F : LaurentSeries ℂ)
    (hF : ∀ k : ℤ, k < -(n : ℤ) → F.coeff k = 0) :
    F = polyToLaurent (polyPart n F) + HahnSeries.ofPowerSeries ℤ ℂ (posPart F) := by
  ext m; rw [HahnSeries.coeff_add]
  by_cases hm : 0 < m
  · rw [polyToLaurent_coeff_pos _ hm, zero_add]
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hm)
    rw [HahnSeries.ofPowerSeries_apply_coeff, posPart, PowerSeries.coeff_mk,
      ite_eq_right (by omega)]
  · push Not at hm
    have hps : (HahnSeries.ofPowerSeries ℤ ℂ (posPart F)).coeff m = 0 := by
      cases m with
      | ofNat k =>
        rw [Int.ofNat_eq_natCast] at hm ⊢
        obtain rfl : k = 0 := by omega
        rw [HahnSeries.ofPowerSeries_apply_coeff, posPart, PowerSeries.coeff_mk, ite_eq_left rfl]
      | negSucc k => rw [PowerSeries.coeff_coe, ite_eq_left (Int.negSucc_lt_zero k)]
    rw [hps, add_zero]
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hm)
    rw [show m = -(k : ℤ) by omega, polyToLaurent_coeff_neg_nat, polyPart, coeff_poly_trunc]
    split_ifs with hkn
    · rfl
    · exact hF (-(k : ℤ)) (by omega)

/-- Nonnegative-degree (`u^k`, `0 ≤ k ≤ n`) coefficient formula for `laurentShift 1 F`
when `F` has no terms of degree greater than `n` in `u`. -/
theorem laurentShift_one_coeff_neg_nat {n : ℕ} {F : LaurentSeries ℂ}
    (hF : ∀ k : ℤ, k < -(n : ℤ) → F.coeff k = 0) {k : ℕ} (hk : k ≤ n) :
    (laurentShift 1 F).coeff (-(k : ℤ)) =
      ∑ t ∈ Finset.Icc k n, F.coeff (-(t : ℤ)) * (Nat.choose t k : ℂ) := by
  conv_lhs => rw [laurentShift_one_decomp n F hF]
  rw [map_add, HahnSeries.coeff_add, laurentShift_polyToLaurent, polyToLaurent_coeff_neg_nat,
    laurentShift_ofPowerSeries]
  have hQ0 : (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.subst (shiftGen 1) (posPart F))).coeff
      (-(k : ℤ)) = 0 := by
    cases k with
    | zero =>
      rw [Nat.cast_zero, neg_zero, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
        HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff]
      exact PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_shiftGen 1) (posPart F)
        (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, posPart, PowerSeries.coeff_mk]
            simp)
    | succ k' => rw [PowerSeries.coeff_coe, ite_eq_left (by omega)]
  rw [hQ0, add_zero]
  have hcomp : (polyPart n F).comp (Polynomial.X + Polynomial.C 1) =
      ∑ t ∈ Finset.range (n + 1),
        Polynomial.C (F.coeff (-(t : ℤ))) * (Polynomial.X + 1) ^ t := by
    simp [polyPart, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp]
  rw [hcomp, Polynomial.finsetSum_coeff]
  have hterm : ∀ t ∈ Finset.range (n + 1),
      (Polynomial.C (F.coeff (-(t : ℤ))) * (Polynomial.X + 1) ^ t).coeff k =
        if k ≤ t then F.coeff (-(t : ℤ)) * (Nat.choose t k : ℂ) else 0 := fun t _ ↦ by
    rw [Polynomial.coeff_C_mul, add_pow, Polynomial.finsetSum_coeff]
    simp only [one_pow, mul_one, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow,
      ite_mul, one_mul, zero_mul]
    split_ifs with hkt
    · rw [Finset.sum_eq_single k (fun _ _ hbk ↦ by simp [Ne.symm hbk])
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; simp
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        rw [Finset.mem_range] at hb; simp [show k ≠ b by omega]]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega

/-- Negative-degree (`u^(-r)`, `r ≥ 1`) coefficient formula for `laurentShift 1 F`
when `F` has no terms of degree greater than `n` in `u`. -/
theorem laurentShift_one_coeff_pos {n : ℕ} {F : LaurentSeries ℂ}
    (hF : ∀ k : ℤ, k < -(n : ℤ) → F.coeff k = 0) {r : ℕ} (hr : 1 ≤ r) :
    (laurentShift 1 F).coeff (r : ℤ) =
      ∑ t ∈ Finset.Icc 1 r,
        (-1 : ℂ) ^ (r - t) * F.coeff (t : ℤ) * (Nat.choose (r - 1) (r - t) : ℂ) := by
  conv_lhs => rw [laurentShift_one_decomp n F hF]
  rw [map_add, HahnSeries.coeff_add, laurentShift_polyToLaurent,
    polyToLaurent_coeff_pos _ (by omega), zero_add,
    coeff_laurentShift_one_ofPowerSeries (posPart F) r hr]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_Icc] at ht; simp [posPart, show t ≠ 0 by omega]

/-- Vanishing of coefficients below `-(n : ℤ)` is preserved under `laurentShift 1`. -/
theorem laurentShift_one_coeff_lt {n : ℕ} {F : LaurentSeries ℂ}
    (hF : ∀ k : ℤ, k < -(n : ℤ) → F.coeff k = 0) {m : ℤ} (hm : m < -(n : ℤ)) :
    (laurentShift 1 F).coeff m = 0 := by
  conv_lhs => rw [laurentShift_one_decomp n F hF]
  rw [map_add, HahnSeries.coeff_add, laurentShift_polyToLaurent, laurentShift_ofPowerSeries,
    show (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.subst (shiftGen 1) (posPart F))).coeff m = 0
      by rw [PowerSeries.coeff_coe, ite_eq_left (by omega)], add_zero]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
  rw [show m = -(k : ℤ) by omega, polyToLaurent_coeff_neg_nat]
  have hdegP : (polyPart n F).natDegree ≤ n := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN; rw [polyPart, coeff_poly_trunc, ite_eq_right (by omega)]
  have hdegComp : ((polyPart n F).comp (Polynomial.X + Polynomial.C 1)).natDegree ≤ n :=
    (Polynomial.natDegree_comp_le).trans
      (by rw [Polynomial.natDegree_X_add_C, mul_one]; exact hdegP)
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-! ### Scaling Automorphism `u ↦ u / d` on `LaurentSeries ℂ` -/

/-- Underlying `ℂ`-algebra endomorphism for `laurentScale`. -/
noncomputable def laurentScaleHom (d : ℂ) (hd : d ≠ 0) :
    LaurentSeries ℂ →ₐ[ℂ] LaurentSeries ℂ where
  toFun F := HahnSeries.ofSuppBddBelow (fun k : ℤ ↦ d ^ k * F.coeff k) <| by
    refine ⟨F.order, fun k hk ↦ ?_⟩
    rw [Function.mem_support] at hk
    exact HahnSeries.order_le_of_coeff_ne_zero (right_ne_zero_of_mul hk)
  map_one' := by
    ext k; simp only [HahnSeries.coeff_ofSuppBddBelow, HahnSeries.coeff_one]
    split_ifs with hk
    · subst hk; simp
    · simp
  map_mul' F G := by
    ext k
    simp only [HahnSeries.coeff_ofSuppBddBelow, HahnSeries.coeff_mul]
    rw [Finset.mul_sum]
    have hsum : ∀ x : ℤ × ℤ,
        x ∈ Finset.antidiagonal F.isPWO_support G.isPWO_support k →
        d ^ k * (F.coeff x.1 * G.coeff x.2) =
          (d ^ x.1 * F.coeff x.1) * (d ^ x.2 * G.coeff x.2) := fun x hx ↦ by
      rw [Finset.mem_antidiagonal] at hx; rw [← hx.2.2, zpow_add₀ hd]; ring
    rw [Finset.sum_congr rfl hsum]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, HahnSeries.coeff_ofSuppBddBelow,
      mul_ne_zero_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨zpow_ne_zero _ hd, h1⟩, ⟨zpow_ne_zero _ hd, h2⟩, h3⟩,
      fun ⟨⟨_, h1⟩, ⟨_, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  map_zero' := by ext k; simp
  map_add' F G := by ext k; simp [mul_add]
  commutes' c := by
    ext k; rw [HahnSeries.coeff_ofSuppBddBelow, algebraMap_laurent_eq_C, HahnSeries.C_apply,
      HahnSeries.coeff_single]
    split_ifs with hk
    · subst hk; simp
    · simp

private lemma laurentScaleHom_coeff (d : ℂ) (hd : d ≠ 0) (F : LaurentSeries ℂ) (k : ℤ) :
    (laurentScaleHom d hd F).coeff k = d ^ k * F.coeff k := rfl

private lemma laurentScaleHom_comp (d₁ d₂ : ℂ) (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0) :
    (laurentScaleHom d₁ h₁).comp (laurentScaleHom d₂ h₂) =
      laurentScaleHom (d₁ * d₂) (mul_ne_zero h₁ h₂) := by
  ext F k; simp only [AlgHom.comp_apply, laurentScaleHom_coeff, mul_zpow]; ring

private lemma laurentScaleHom_one :
    laurentScaleHom 1 one_ne_zero = AlgHom.id ℂ (LaurentSeries ℂ) := by
  ext F k; simp [laurentScaleHom_coeff]

/-- The `ℂ`-algebra automorphism of `LaurentSeries ℂ` implementing the scaling `u ↦ u / d`,
i.e. `T ↦ d * T`, with `k`-th coefficient multiplied by `d ^ k`. -/
noncomputable def laurentScale (d : ℂ) (hd : d ≠ 0) :
    LaurentSeries ℂ ≃ₐ[ℂ] LaurentSeries ℂ where
  __ := AlgEquiv.ofAlgHom (laurentScaleHom d hd) (laurentScaleHom d⁻¹ (inv_ne_zero hd))
    (by rw [laurentScaleHom_comp]; convert laurentScaleHom_one using 1; simp [mul_inv_cancel₀ hd])
    (by rw [laurentScaleHom_comp]; convert laurentScaleHom_one using 1; simp [inv_mul_cancel₀ hd])
  map_smul' a F := by
    change laurentScaleHom d hd (a • F) = a • laurentScaleHom d hd F
    ext k
    simp only [laurentScaleHom_coeff, HahnSeries.coeff_smul, smul_eq_mul]
    ring

theorem laurentScale_def (d : ℂ) (hd : d ≠ 0) (F : LaurentSeries ℂ) :
    laurentScale d hd F = laurentScaleHom d hd F := rfl

@[simp]
theorem laurentScale_coeff (d : ℂ) (hd : d ≠ 0) (F : LaurentSeries ℂ) (k : ℤ) :
    (laurentScale d hd F).coeff k = d ^ k * F.coeff k := rfl

@[simp]
theorem laurentScale_symm (d : ℂ) (hd : d ≠ 0) :
    (laurentScale d hd).symm = laurentScale d⁻¹ (inv_ne_zero hd) := by ext F k; rfl

@[simp]
theorem laurentScale_one (F : LaurentSeries ℂ) : laurentScale 1 one_ne_zero F = F := by
  ext k; simp

theorem laurentScale_single (d : ℂ) (hd : d ≠ 0) (k : ℤ) (a : ℂ) :
    laurentScale d hd (HahnSeries.single k a) = HahnSeries.single k (d ^ k * a) := by
  ext m; simp only [laurentScale_coeff, HahnSeries.coeff_single]
  split_ifs with h
  · subst h; rfl
  · simp

/-- Compatibility of `laurentScale` with the polynomial embedding `polyToLaurent`. -/
theorem laurentScale_polyToLaurent (d : ℂ) (hd : d ≠ 0) (P : Polynomial ℂ) :
    laurentScale d hd (polyToLaurent P) =
      polyToLaurent (P.comp (Polynomial.C d⁻¹ * Polynomial.X)) := by
  have hcomp :
      (laurentScaleHom d hd).comp polyToLaurent =
        polyToLaurent.comp (Polynomial.aeval (Polynomial.C d⁻¹ * Polynomial.X)) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, polyToLaurent_X, Polynomial.aeval_X,
      map_mul, polyToLaurent_C, ← laurentScale_def, laurentScale_single, zpow_neg_one, mul_one,
      HahnSeries.C_mul_eq_smul]
    ext m; simp only [HahnSeries.coeff_smul, HahnSeries.coeff_single, smul_eq_mul]
    split_ifs <;> simp
  simpa [laurentScale_def, Polynomial.comp_eq_aeval] using AlgHom.congr_fun hcomp P

/-- Intertwining relation between `laurentScale` and `laurentShift`. -/
theorem laurentScale_laurentShift (d : ℂ) (hd : d ≠ 0) (c : ℂ) (F : LaurentSeries ℂ) :
    laurentScale d hd (laurentShift c F) =
      laurentShift (c * d) (laurentScale d hd F) := by
  have hcomp :
      (laurentScaleHom d hd).toRingHom.comp (laurentShiftHom c).toRingHom =
        (laurentShiftHom (c * d)).toRingHom.comp (laurentScaleHom d hd).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : PowerSeries ℂ))
    refine RingHom.ext fun f ↦ ?_
    change laurentScale d hd (laurentShift c (HahnSeries.ofPowerSeries ℤ ℂ f)) =
      laurentShift (c * d) (laurentScale d hd (HahnSeries.ofPowerSeries ℤ ℂ f))
    have hscale_ofPS : ∀ g : PowerSeries ℂ,
        laurentScale d hd (HahnSeries.ofPowerSeries ℤ ℂ g) =
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale d g) := fun g ↦ by
      ext m
      cases m with
      | ofNat k =>
        rw [Int.ofNat_eq_natCast, laurentScale_coeff, HahnSeries.ofPowerSeries_apply_coeff,
          HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_rescale, zpow_natCast]
      | negSucc k =>
        rw [laurentScale_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe,
          ite_eq_left (Int.negSucc_lt_zero k), ite_eq_left (Int.negSucc_lt_zero k), mul_zero]
    rw [laurentShift_ofPowerSeries, hscale_ofPS, hscale_ofPS, laurentShift_ofPowerSeries]
    congr 1
    rw [PowerSeries.rescale_eq_subst, PowerSeries.rescale_eq_subst,
      PowerSeries.subst_comp_subst_apply (hasSubst_shiftGen c) (PowerSeries.HasSubst.smul_X' d),
      PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' d)
        (hasSubst_shiftGen (c * d))]
    congr 1
    rw [← PowerSeries.rescale_eq_subst, PowerSeries.subst_smul (hasSubst_shiftGen (c * d)),
      PowerSeries.subst_X (hasSubst_shiftGen (c * d))]
    ext k
    rw [PowerSeries.coeff_rescale, coeff_shiftGen, PowerSeries.coeff_smul, coeff_shiftGen]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, smul_eq_mul]
      rw [show -(c * d) = (-c) * d by ring, mul_pow, pow_succ]; ring
  exact RingHom.congr_fun hcomp F

/-! ### Weight Generating Series and Drinfeld Polynomials -/

/-- The weight generating series `1 + ∑ r ≥ 0, μ r * u⁻¹ ^ (r + 1)` in `LaurentSeries ℂ`. -/
noncomputable def weightSeries (μ : ℕ → ℂ) : LaurentSeries ℂ :=
  HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun k ↦
    match k with
    | 0 => 1
    | r + 1 => μ r)

theorem weightSeries_def (μ : ℕ → ℂ) :
    weightSeries μ =
      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun k ↦
        match k with
        | 0 => 1
        | r + 1 => μ r) := rfl

@[simp]
theorem weightSeries_coeff_zero (μ : ℕ → ℂ) : (weightSeries μ).coeff 0 = 1 := by
  rw [weightSeries_def, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
    HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

theorem weightSeries_coeff_succ (μ : ℕ → ℂ) (r : ℕ) :
    (weightSeries μ).coeff ((r + 1 : ℕ) : ℤ) = μ r := by
  rw [weightSeries_def, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

@[simp]
theorem weightSeries_coeff_add_one (μ : ℕ → ℂ) (r : ℕ) :
    (weightSeries μ).coeff ((r : ℤ) + 1) = μ r := by
  simpa only [Nat.cast_add, Nat.cast_one] using weightSeries_coeff_succ μ r

@[simp]
theorem weightSeries_coeff_neg (μ : ℕ → ℂ) {k : ℤ} (hk : k < 0) :
    (weightSeries μ).coeff k = 0 := by
  rw [weightSeries_def, PowerSeries.coeff_coe, ite_eq_left hk]

@[simp]
theorem weightSeries_ne_zero (μ : ℕ → ℂ) : weightSeries μ ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun F : LaurentSeries ℂ ↦ F.coeff 0) h; simp at h0

/-- Convolution product of highest-weight sequences corresponding to multiplication of
weight generating series `weightSeries μ₁ * weightSeries μ₂`. -/
def weightMul (μ₁ μ₂ : ℕ → ℂ) : ℕ → ℂ :=
  fun r ↦ μ₁ r + μ₂ r + ∑ s ∈ Finset.range r, μ₁ s * μ₂ (r - 1 - s)

theorem weightMul_def (μ₁ μ₂ : ℕ → ℂ) (r : ℕ) :
    weightMul μ₁ μ₂ r = μ₁ r + μ₂ r + ∑ s ∈ Finset.range r, μ₁ s * μ₂ (r - 1 - s) := rfl

/-- `weightSeries` intertwines `weightMul` with Laurent series multiplication. -/
theorem weightSeries_weightMul (μ₁ μ₂ : ℕ → ℂ) :
    weightSeries (weightMul μ₁ μ₂) = weightSeries μ₁ * weightSeries μ₂ := by
  rw [weightSeries_def, weightSeries_def, weightSeries_def, ← map_mul]; congr 1
  ext k
  let f₁ : PowerSeries ℂ := PowerSeries.mk fun a ↦ match a with | 0 => 1 | r + 1 => μ₁ r
  let f₂ : PowerSeries ℂ := PowerSeries.mk fun a ↦ match a with | 0 => 1 | r + 1 => μ₂ r
  change (PowerSeries.mk fun a ↦ match a with | 0 => 1 | r + 1 => weightMul μ₁ μ₂ r).coeff k =
    (f₁ * f₂).coeff k
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f₁.coeff i * f₂.coeff j)]
  cases k with
  | zero => simp [f₁, f₂]
  | succ r =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [f₁, f₂, PowerSeries.coeff_mk, Nat.sub_self, mul_one, Nat.sub_zero, one_mul,
      weightMul_def]
    have hsum : ∑ s ∈ Finset.range r,
          (match s + 1 with | 0 => (1 : ℂ) | a + 1 => μ₁ a) *
            (match r + 1 - (s + 1) with | 0 => (1 : ℂ) | b + 1 => μ₂ b) =
        ∑ s ∈ Finset.range r, μ₁ s * μ₂ (r - 1 - s) :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [Finset.mem_range] at hs; rw [show r + 1 - (s + 1) = (r - 1 - s) + 1 by omega]
    rw [hsum]; ring

/-- Predicate asserting that `P ∈ ℂ[u]` is a monic Drinfeld polynomial of shift parameter `d`
for the weight sequence `μ`, meaning `weightSeries μ = P(u + d) / P(u)` in `ℂ((u⁻¹))`. -/
def HasDrinfeldPoly (d : ℂ) (μ : ℕ → ℂ) (P : Polynomial ℂ) : Prop :=
  P.Monic ∧ weightSeries μ = laurentShift d (polyToLaurent P) / polyToLaurent P

theorem hasDrinfeldPoly_def (d : ℂ) (μ : ℕ → ℂ) (P : Polynomial ℂ) :
    HasDrinfeldPoly d μ P ↔
      P.Monic ∧ weightSeries μ = laurentShift d (polyToLaurent P) / polyToLaurent P := Iff.rfl

theorem hasDrinfeldPoly_iff_mul (d : ℂ) (μ : ℕ → ℂ) (P : Polynomial ℂ) :
    HasDrinfeldPoly d μ P ↔
      P.Monic ∧ laurentShift d (polyToLaurent P) = polyToLaurent P * weightSeries μ := by
  constructor
  · rintro ⟨hmon, heq⟩
    exact ⟨hmon, by rw [heq, mul_div_cancel₀ _ (polyToLaurent_ne_zero_of_monic hmon)]⟩
  · rintro ⟨hmon, heq⟩
    exact ⟨hmon, by rw [heq, mul_div_cancel_left₀ _ (polyToLaurent_ne_zero_of_monic hmon)]⟩

/-- The zero weight sequence admits the trivial Drinfeld polynomial `1` at any shift `d`. -/
theorem hasDrinfeldPoly_one (d : ℂ) : HasDrinfeldPoly d (fun _ ↦ 0) 1 := by
  rw [hasDrinfeldPoly_iff_mul]
  refine ⟨Polynomial.monic_one, ?_⟩
  rw [map_one, map_one, one_mul]
  ext m
  cases m with
  | ofNat k =>
    cases k with
    | zero => simp
    | succ r =>
      rw [Int.ofNat_eq_natCast, weightSeries_coeff_succ, HahnSeries.coeff_one,
        ite_eq_right (by omega)]
  | negSucc k =>
    rw [weightSeries_coeff_neg _ (Int.negSucc_lt_zero k), HahnSeries.coeff_one,
      ite_eq_right (Int.negSucc_ne_zero k)]

/-- Fundamental weight sequence `r ↦ a ^ r` has linear Drinfeld polynomial `X - C a` at
shift `1`. -/
theorem hasDrinfeldPoly_linear (a : ℂ) :
    HasDrinfeldPoly 1 (fun r ↦ a ^ r) (Polynomial.X - Polynomial.C a) := by
  rw [hasDrinfeldPoly_iff_mul]
  refine ⟨Polynomial.monic_X_sub_C a, ?_⟩
  have hL : laurentShift 1 (polyToLaurent (Polynomial.X - Polynomial.C a)) =
      HahnSeries.single (-1 : ℤ) (1 : ℂ) + HahnSeries.single (0 : ℤ) (1 - a) := by
    rw [map_sub, polyToLaurent_X, polyToLaurent_C, map_sub, laurentShift_single_neg_one,
      laurentShift_C]
    ext m
    simp only [HahnSeries.C_apply, HahnSeries.coeff_sub, HahnSeries.coeff_add,
      HahnSeries.coeff_single]
    split_ifs <;> ring
  have hR : polyToLaurent (Polynomial.X - Polynomial.C a) =
      HahnSeries.single (-1 : ℤ) (1 : ℂ) - HahnSeries.single (0 : ℤ) a := by
    rw [map_sub, polyToLaurent_X, polyToLaurent_C, HahnSeries.C_apply]
  rw [hL, hR]
  ext m
  rw [sub_mul, HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_single,
    HahnSeries.coeff_single, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    one_mul, sub_neg_eq_add, sub_zero]
  by_cases hm1 : m = -1
  · subst hm1; simp
  · by_cases hm0 : m = 0
    · subst hm0
      rw [ite_eq_right (by omega), ite_eq_left rfl, zero_add, zero_add,
        show (1 : ℤ) = ((0 + 1 : ℕ) : ℤ) from rfl, weightSeries_coeff_succ,
        weightSeries_coeff_zero, pow_zero, mul_one]
    · by_cases hpos : 0 < m
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hpos)
        cases k with
        | zero => omega
        | succ r =>
          rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero,
            show ((r + 1 : ℕ) : ℤ) + 1 = ((r + 1 + 1 : ℕ) : ℤ) by omega,
            weightSeries_coeff_succ, weightSeries_coeff_succ, pow_succ]; ring
      · rw [ite_eq_right hm1, ite_eq_right hm0, add_zero,
          weightSeries_coeff_neg _ (by omega), weightSeries_coeff_neg _ (by omega)]; ring

/-- Drinfeld polynomials multiply under `weightMul`. -/
theorem hasDrinfeldPoly_mul {d : ℂ} {μ₁ μ₂ : ℕ → ℂ} {P₁ P₂ : Polynomial ℂ}
    (h₁ : HasDrinfeldPoly d μ₁ P₁) (h₂ : HasDrinfeldPoly d μ₂ P₂) :
    HasDrinfeldPoly d (weightMul μ₁ μ₂) (P₁ * P₂) := by
  rw [hasDrinfeldPoly_iff_mul] at h₁ h₂ ⊢
  refine ⟨h₁.1.mul h₂.1, ?_⟩
  rw [map_mul, map_mul, h₁.2, h₂.2, weightSeries_weightMul]; ring

/-- Scaling lemma: `P̃(u + 1) / P̃(u) = 1 + ∑ d^(-r-1) μ_r u^(-r-1)` holds if and only if
`P(u) = d^(deg P̃) P̃(u / d)` satisfies `P(u + d) / P(u) = 1 + ∑ μ_r u^(-r-1)`. -/
theorem hasDrinfeldPoly_scale {d : ℂ} (hd : d ≠ 0) (μ : ℕ → ℂ) (Ptilde : Polynomial ℂ) :
    HasDrinfeldPoly 1 (fun r ↦ d⁻¹ ^ (r + 1) * μ r) Ptilde ↔
      HasDrinfeldPoly d μ
        (d ^ Ptilde.natDegree • Ptilde.comp (Polynomial.C d⁻¹ * Polynomial.X)) := by
  let P : Polynomial ℂ := d ^ Ptilde.natDegree • Ptilde.comp (Polynomial.C d⁻¹ * Polynomial.X)
  have hcomp_deg : (Ptilde.comp (Polynomial.C d⁻¹ * Polynomial.X)).natDegree =
      Ptilde.natDegree := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ (inv_ne_zero hd), mul_one]
  have hPlead : P.leadingCoeff = Ptilde.leadingCoeff := by
    have hPdeg : P.natDegree = Ptilde.natDegree := by
      rw [show P = d ^ Ptilde.natDegree • Ptilde.comp (Polynomial.C d⁻¹ * Polynomial.X) from rfl,
        Polynomial.natDegree_smul _ (pow_ne_zero _ hd), hcomp_deg]
    rw [Polynomial.leadingCoeff, hPdeg, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      show Ptilde.natDegree = (Ptilde.comp (Polynomial.C d⁻¹ * Polynomial.X)).natDegree from
        hcomp_deg.symm,
      ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_comp (by
        rw [Polynomial.natDegree_C_mul_X _ (inv_ne_zero hd)]; exact one_ne_zero),
      Polynomial.leadingCoeff_C_mul_X, hcomp_deg]
    calc d ^ Ptilde.natDegree * (Ptilde.leadingCoeff * d⁻¹ ^ Ptilde.natDegree)
        = Ptilde.leadingCoeff * (d * d⁻¹) ^ Ptilde.natDegree := by rw [mul_pow]; ring
      _ = Ptilde.leadingCoeff := by rw [mul_inv_cancel₀ hd, one_pow, mul_one]
  have hmon_iff : Ptilde.Monic ↔ P.Monic := by rw [Polynomial.Monic, Polynomial.Monic, hPlead]
  have hws : laurentScale d hd (weightSeries (fun r ↦ d⁻¹ ^ (r + 1) * μ r)) =
      weightSeries μ := by
    ext m
    cases m with
    | ofNat k =>
      cases k with
      | zero => simp
      | succ r =>
        rw [Int.ofNat_eq_natCast, laurentScale_coeff, weightSeries_coeff_succ,
          weightSeries_coeff_succ, zpow_natCast, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hd, one_pow, one_mul]
    | negSucc k =>
      rw [laurentScale_coeff, weightSeries_coeff_neg _ (Int.negSucc_lt_zero k),
        weightSeries_coeff_neg _ (Int.negSucc_lt_zero k), mul_zero]
  have hP_laurent : polyToLaurent P =
      HahnSeries.C (d ^ Ptilde.natDegree) * laurentScale d hd (polyToLaurent Ptilde) := by
    rw [show P = Polynomial.C (d ^ Ptilde.natDegree) *
        Ptilde.comp (Polynomial.C d⁻¹ * Polynomial.X) by rw [← Polynomial.smul_eq_C_mul],
      map_mul, polyToLaurent_C, laurentScale_polyToLaurent]
  have hshift_P : laurentShift d (polyToLaurent P) =
      HahnSeries.C (d ^ Ptilde.natDegree) *
        laurentScale d hd (laurentShift 1 (polyToLaurent Ptilde)) := by
    rw [hP_laurent, map_mul, laurentShift_C, laurentScale_laurentShift, one_mul]
  rw [hasDrinfeldPoly_iff_mul, hasDrinfeldPoly_iff_mul]
  constructor
  · rintro ⟨hmon, heq⟩
    refine ⟨hmon_iff.mp hmon, ?_⟩
    have h1 := congrArg (laurentScale d hd) heq
    rw [map_mul, hws] at h1; rw [hshift_P, hP_laurent, h1, mul_assoc]
  · rintro ⟨hmon, heq⟩
    refine ⟨hmon_iff.mpr hmon, ?_⟩
    rw [hshift_P, hP_laurent, ← hws, mul_assoc, ← map_mul] at heq
    have hc : HahnSeries.C (d ^ Ptilde.natDegree) ≠ (0 : LaurentSeries ℂ) := fun h0 ↦ by
      have hc0 := congrArg (fun F : LaurentSeries ℂ ↦ F.coeff 0) h0
      simp only [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at hc0
      exact pow_ne_zero _ hd hc0
    exact (laurentScale d hd).injective (mul_left_cancel₀ hc heq)

/-! ### Existence, Uniqueness, and Coefficient Recurrences for Monic Laurent Factorizations -/

/-- Predicate asserting that `P ∈ ℂ((u⁻¹))` is monic of degree `n` in `u`, i.e.,
`P(u) = u^n + p_{n-1} u^{n-1} + ...` with no terms of degree strictly exceeding `n`. -/
def IsMonicLaurentOfDeg (n : ℕ) (P : LaurentSeries ℂ) : Prop :=
  P.coeff (-(n : ℤ)) = 1 ∧ ∀ k : ℤ, k < -(n : ℤ) → P.coeff k = 0

theorem isMonicLaurentOfDeg_def (n : ℕ) (P : LaurentSeries ℂ) :
    IsMonicLaurentOfDeg n P ↔
      P.coeff (-(n : ℤ)) = 1 ∧ ∀ k : ℤ, k < -(n : ℤ) → P.coeff k = 0 := Iff.rfl

theorem isMonicLaurentOfDeg_ne_zero {n : ℕ} {P : LaurentSeries ℂ}
    (h : IsMonicLaurentOfDeg n P) : P ≠ 0 := fun h0 ↦ by
  have hc := h.1; rw [h0, HahnSeries.coeff_zero] at hc; exact zero_ne_one hc

private lemma isMonicLaurentOfDeg_polyToLaurent {P : Polynomial ℂ} (hP : P.Monic) :
    IsMonicLaurentOfDeg P.natDegree (polyToLaurent P) :=
  ⟨by rw [polyToLaurent_coeff_neg_nat, ← Polynomial.leadingCoeff, hP.leadingCoeff],
   fun k hk ↦ by
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
    rw [show k = -(m : ℤ) by omega, polyToLaurent_coeff_neg_nat]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩

private lemma coeff_mul_weightSeries_of_sub {P : LaurentSeries ℂ} {μ : ℕ → ℂ} {m : ℤ}
    {S : Finset (ℤ × ℤ)} (hsum : ∀ x ∈ S, x.1 + x.2 = m)
    (hsub : ∀ x : ℤ × ℤ, P.coeff x.1 ≠ 0 → (weightSeries μ).coeff x.2 ≠ 0 →
      x.1 + x.2 = m → x ∈ S) :
    (P * weightSeries μ).coeff m = ∑ x ∈ S, P.coeff x.1 * (weightSeries μ).coeff x.2 := by
  rw [HahnSeries.coeff_mul, Finset.sum_subset
    (fun x hx ↦ by
      rw [Finset.mem_antidiagonal] at hx; exact hsub x hx.1 hx.2.1 hx.2.2)
    (fun x hxS hxnot ↦ by
      rw [Finset.mem_antidiagonal] at hxnot
      by_cases h1 : P.coeff x.1 = 0
      · rw [h1, zero_mul]
      · by_cases h2 : (weightSeries μ).coeff x.2 = 0
        · rw [h2, mul_zero]
        · exact False.elim (hxnot ⟨h1, h2, hsum x hxS⟩))]

private lemma coeff_mul_weightSeries_neg_nat {n : ℕ} {P : LaurentSeries ℂ}
    (hP : ∀ k : ℤ, k < -(n : ℤ) → P.coeff k = 0) (μ : ℕ → ℂ) {r : ℕ} (hr : r ≤ n) :
    (P * weightSeries μ).coeff (-(r : ℤ)) =
      P.coeff (-(r : ℤ)) +
        ∑ t ∈ Finset.Icc (r + 1) n, P.coeff (-(t : ℤ)) * μ (t - r - 1) := by
  let S := (Finset.Icc r n).image (fun t : ℕ ↦ (-(t : ℤ), ((t - r : ℕ) : ℤ)))
  rw [coeff_mul_weightSeries_of_sub (S := S)
    (fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩; rw [Finset.mem_Icc] at ht; omega)
    (fun x hx1 hx2 hsum ↦ by
      have ha : -(n : ℤ) ≤ x.1 := by by_contra h; push Not at h; exact hx1 (hP x.1 h)
      have hb : 0 ≤ x.2 := by by_contra h; push Not at h; exact hx2 (weightSeries_coeff_neg μ h)
      obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -x.1 by omega)
      exact Finset.mem_image.mpr
        ⟨t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Prod.ext (by omega) (by omega)⟩),
    Finset.sum_image (fun a _ b _ hab ↦ by
      have : (-(a : ℤ)) = -(b : ℤ) := congrArg Prod.fst hab; omega),
    show Finset.Icc r n = insert r (Finset.Icc (r + 1) n) by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp)]
  simp only [Nat.sub_self, Nat.cast_zero, weightSeries_coeff_zero, mul_one]; congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_Icc] at ht
  rw [show ((t - r : ℕ) : ℤ) = (((t - r - 1) + 1 : ℕ) : ℤ) by omega, weightSeries_coeff_succ]

private lemma coeff_mul_weightSeries_pos {n : ℕ} {P : LaurentSeries ℂ}
    (hP : ∀ k : ℤ, k < -(n : ℤ) → P.coeff k = 0) (μ : ℕ → ℂ) {r : ℕ} (hr : 1 ≤ r) :
    (P * weightSeries μ).coeff (r : ℤ) =
      P.coeff (r : ℤ) + (∑ t ∈ Finset.Ico 1 r, P.coeff (t : ℤ) * μ (r - t - 1)) +
        ∑ t ∈ Finset.range (n + 1), P.coeff (-(t : ℤ)) * μ (t + r - 1) := by
  let S₁ := (Finset.Icc 1 r).image (fun t : ℕ ↦ ((t : ℤ), ((r - t : ℕ) : ℤ)))
  let S₂ := (Finset.range (n + 1)).image (fun t : ℕ ↦ (-(t : ℤ), ((t + r : ℕ) : ℤ)))
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rcases Finset.mem_image.mp hx1 with ⟨t1, ht1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨t2, _, heq⟩
    rw [Finset.mem_Icc] at ht1
    have : (-(t2 : ℤ)) = (t1 : ℤ) := congrArg Prod.fst heq; omega
  rw [coeff_mul_weightSeries_of_sub (S := S₁ ∪ S₂)
    (fun x hx ↦ by
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨t, ht, rfl⟩; rw [Finset.mem_Icc] at ht; omega
      · rcases Finset.mem_image.mp hx2 with ⟨t, _, rfl⟩; omega)
    (fun x hx1 hx2 hsum ↦ by
      have ha : -(n : ℤ) ≤ x.1 := by by_contra h; push Not at h; exact hx1 (hP x.1 h)
      have hb : 0 ≤ x.2 := by by_contra h; push Not at h; exact hx2 (weightSeries_coeff_neg μ h)
      rw [Finset.mem_union]
      by_cases hpos : 0 < x.1
      · left; obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hpos)
        exact Finset.mem_image.mpr
          ⟨t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Prod.ext (by omega) (by omega)⟩
      · right; obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -x.1 by omega)
        exact Finset.mem_image.mpr
          ⟨t, Finset.mem_range.mpr (by omega), Prod.ext (by omega) (by omega)⟩),
    Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ hab ↦ by
      have : (a : ℤ) = (b : ℤ) := congrArg Prod.fst hab; omega),
    Finset.sum_image (fun a _ b _ hab ↦ by
      have : (-(a : ℤ)) = -(b : ℤ) := congrArg Prod.fst hab; omega),
    show Finset.Icc 1 r = insert r (Finset.Ico 1 r) by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp)]
  simp only [Nat.sub_self, Nat.cast_zero, weightSeries_coeff_zero, mul_one]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_; rw [Finset.mem_Ico] at ht
    rw [show ((r - t : ℕ) : ℤ) = (((r - t - 1) + 1 : ℕ) : ℤ) by omega, weightSeries_coeff_succ]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show ((t + r : ℕ) : ℤ) = (((t + r - 1) + 1 : ℕ) : ℤ) by omega, weightSeries_coeff_succ]

private lemma eq_mul_inv_iff_of_ne_zero {a x b : ℂ} (ha : a ≠ 0) :
    x = a⁻¹ * b ↔ a * x = b :=
  ⟨fun h ↦ by rw [h, mul_inv_cancel_left₀ ha], fun h ↦ by rw [← h, inv_mul_cancel_left₀ ha]⟩

private lemma eq_mul_coeff_neg_nat_iff {n : ℕ} {μ : ℕ → ℂ} (h0 : μ 0 = n)
    {P : LaurentSeries ℂ} (hdeg : IsMonicLaurentOfDeg n P) {r' : ℕ} (hr : r' + 1 < n) :
    (laurentShift 1 P).coeff (-(r' : ℤ)) = (P * weightSeries μ).coeff (-(r' : ℤ)) ↔
      P.coeff (-((r' + 1 : ℕ) : ℤ)) =
        (((r' + 1 : ℕ) : ℂ) - n)⁻¹ *
          ∑ t ∈ Finset.Icc (r' + 2) n,
            P.coeff (-(t : ℤ)) * (μ (t - (r' + 1)) - (Nat.choose t r' : ℂ)) := by
  have hrn_ne : (((r' + 1 : ℕ) : ℂ) - n) ≠ 0 := fun hz ↦ by
    have : r' + 1 = n := Nat.cast_injective (sub_eq_zero.mp hz); omega
  rw [eq_mul_inv_iff_of_ne_zero hrn_ne, laurentShift_one_coeff_neg_nat hdeg.2 (by omega),
    coeff_mul_weightSeries_neg_nat hdeg.2 μ (by omega),
    show Finset.Icc r' n = insert r' (insert (r' + 1) (Finset.Icc (r' + 2) n)) by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    show Finset.Icc (r' + 1) n = insert (r' + 1) (Finset.Icc (r' + 2) n) by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Nat.choose_self, Nat.cast_one, mul_one, Nat.choose_succ_self_right,
    show r' + 1 - r' - 1 = 0 by omega, h0]
  have hsub : ∑ t ∈ Finset.Icc (r' + 2) n, P.coeff (-(t : ℤ)) * μ (t - r' - 1) =
      ∑ t ∈ Finset.Icc (r' + 2) n, P.coeff (-(t : ℤ)) * μ (t - (r' + 1)) :=
    Finset.sum_congr rfl fun t ht ↦ by
      rw [Finset.mem_Icc] at ht; rw [show t - r' - 1 = t - (r' + 1) by omega]
  have hdiff : ∑ t ∈ Finset.Icc (r' + 2) n,
        P.coeff (-(t : ℤ)) * (μ (t - (r' + 1)) - (Nat.choose t r' : ℂ)) =
      (∑ t ∈ Finset.Icc (r' + 2) n, P.coeff (-(t : ℤ)) * μ (t - (r' + 1))) -
        (∑ t ∈ Finset.Icc (r' + 2) n, P.coeff (-(t : ℤ)) * (Nat.choose t r' : ℂ)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsub, hdiff]
  exact ⟨fun hc ↦ by linear_combination hc, fun hlin ↦ by linear_combination hlin⟩

private lemma eq_mul_coeff_one_iff {n : ℕ} {μ : ℕ → ℂ} (h0 : μ 0 = n)
    {P : LaurentSeries ℂ} (hdeg : IsMonicLaurentOfDeg n P) (hn : 0 < n) :
    (laurentShift 1 P).coeff (1 : ℤ) = (P * weightSeries μ).coeff (1 : ℤ) ↔
      P.coeff 0 = ((0 : ℂ) - n)⁻¹ * ∑ t ∈ Finset.Icc 1 n, P.coeff (-(t : ℤ)) * μ t := by
  have hrn_ne : ((0 : ℂ) - n) ≠ 0 := fun hz ↦ by
    have hre := congrArg Complex.re hz
    simp only [Complex.sub_re, Complex.zero_re, Complex.natCast_re] at hre
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [eq_mul_inv_iff_of_ne_zero hrn_ne, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
    laurentShift_one_coeff_pos hdeg.2 le_rfl, coeff_mul_weightSeries_pos hdeg.2 μ le_rfl]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul,
    Nat.choose_zero_right, Nat.cast_one, mul_one, Finset.Ico_self, Finset.sum_empty,
    add_zero, Nat.add_sub_cancel]
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n), Nat.cast_zero, neg_zero, h0,
    show Finset.Ico 1 (n + 1) = Finset.Icc 1 n by
      ext t; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
  exact ⟨fun hc ↦ by linear_combination hc, fun hlin ↦ by linear_combination hlin⟩

private lemma eq_mul_coeff_succ_iff {n : ℕ} {μ : ℕ → ℂ} (h0 : μ 0 = n)
    {P : LaurentSeries ℂ} (hdeg : IsMonicLaurentOfDeg n P) {r : ℕ} (hr : 1 ≤ r) :
    (laurentShift 1 P).coeff ((r + 1 : ℕ) : ℤ) =
        (P * weightSeries μ).coeff ((r + 1 : ℕ) : ℤ) ↔
      P.coeff (r : ℤ) =
        ((r : ℂ) + n)⁻¹ *
          ((∑ t ∈ Finset.Ico 1 r,
              P.coeff (t : ℤ) *
                ((-1 : ℂ) ^ (r - t - 1) * (Nat.choose r (r + 1 - t) : ℂ) - μ (r - t))) -
            ∑ t ∈ Finset.range (n + 1), P.coeff (-(t : ℤ)) * μ (t + r)) := by
  have hrn_ne : ((r : ℂ) + n) ≠ 0 := fun hz ↦ by
    have hre := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  rw [eq_mul_inv_iff_of_ne_zero hrn_ne, laurentShift_one_coeff_pos hdeg.2 (by omega),
    coeff_mul_weightSeries_pos hdeg.2 μ (by omega),
    show Finset.Icc 1 (r + 1) = insert (r + 1) (insert r (Finset.Ico 1 r)) by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
    show Finset.Ico 1 (r + 1) = insert r (Finset.Ico 1 r) by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.add_sub_cancel, show r + 1 - r = 1 by omega, pow_one, Nat.choose_one_right, h0]
  have hsumL :
      ∑ t ∈ Finset.Ico 1 r,
        (-1 : ℂ) ^ (r + 1 - t) * P.coeff (t : ℤ) * (Nat.choose r (r + 1 - t) : ℂ) =
      ∑ t ∈ Finset.Ico 1 r,
        P.coeff (t : ℤ) * ((-1 : ℂ) ^ (r - t - 1) * (Nat.choose r (r + 1 - t) : ℂ)) :=
    Finset.sum_congr rfl fun t ht ↦ by
      rw [Finset.mem_Ico] at ht
      rw [show r + 1 - t = (r - t - 1) + 2 by omega, pow_add]; norm_num; ring
  have hsumR : ∑ t ∈ Finset.Ico 1 r, P.coeff (t : ℤ) * μ (r + 1 - t - 1) =
      ∑ t ∈ Finset.Ico 1 r, P.coeff (t : ℤ) * μ (r - t) :=
    Finset.sum_congr rfl fun t ht ↦ by
      rw [Finset.mem_Ico] at ht; rw [show r + 1 - t - 1 = r - t by omega]
  have hsumN : ∑ t ∈ Finset.range (n + 1), P.coeff (-(t : ℤ)) * μ (t + (r + 1) - 1) =
      ∑ t ∈ Finset.range (n + 1), P.coeff (-(t : ℤ)) * μ (t + r) :=
    Finset.sum_congr rfl fun t _ ↦ by rw [show t + (r + 1) - 1 = t + r by omega]
  have hdiff : ∑ t ∈ Finset.Ico 1 r,
        P.coeff (t : ℤ) *
          ((-1 : ℂ) ^ (r - t - 1) * (Nat.choose r (r + 1 - t) : ℂ) - μ (r - t)) =
      (∑ t ∈ Finset.Ico 1 r,
          P.coeff (t : ℤ) * ((-1 : ℂ) ^ (r - t - 1) * (Nat.choose r (r + 1 - t) : ℂ))) -
        (∑ t ∈ Finset.Ico 1 r, P.coeff (t : ℤ) * μ (r - t)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsumL, hsumR, hsumN, hdiff]
  exact ⟨fun hc ↦ by linear_combination -hc, fun hlin ↦ by linear_combination -hlin⟩

/-- Recursive formula for the nonnegative-degree coefficients `p_r` (`0 ≤ r < n`) of the
unique monic degree-`n` Laurent series solving `weightSeries μ = laurentShift 1 P / P`. -/
theorem drinfeldLaurent_coeff_nonneg (n : ℕ) (μ : ℕ → ℂ) (h0 : μ 0 = n)
    {P : LaurentSeries ℂ} (hdeg : IsMonicLaurentOfDeg n P)
    (heq : weightSeries μ = laurentShift 1 P / P) {r : ℕ} (hr : r < n) :
    P.coeff (-(r : ℤ)) =
      ((r : ℂ) - n)⁻¹ *
        ∑ t ∈ Finset.Icc (r + 1) n,
          P.coeff (-(t : ℤ)) * (μ (t - r) - if r = 0 then 0 else (Nat.choose t (r - 1) : ℂ)) := by
  have hmul : laurentShift 1 P = P * weightSeries μ := by
    rw [heq, mul_div_cancel₀ _ (isMonicLaurentOfDeg_ne_zero hdeg)]
  cases r with
  | zero =>
    simpa using (eq_mul_coeff_one_iff h0 hdeg hr).mp
      (congrArg (fun F : LaurentSeries ℂ ↦ F.coeff (1 : ℤ)) hmul)
  | succ r' =>
    simpa using (eq_mul_coeff_neg_nat_iff h0 hdeg hr).mp
      (congrArg (fun F : LaurentSeries ℂ ↦ F.coeff (-(r' : ℤ))) hmul)

/-- Recursive formula for the negative-degree coefficients `p_{-r}` (`r ≥ 1`) of the
unique monic degree-`n` Laurent series solving `weightSeries μ = laurentShift 1 P / P`. -/
theorem drinfeldLaurent_coeff_pos (n : ℕ) (μ : ℕ → ℂ) (h0 : μ 0 = n)
    {P : LaurentSeries ℂ} (hdeg : IsMonicLaurentOfDeg n P)
    (heq : weightSeries μ = laurentShift 1 P / P) {r : ℕ} (hr : 1 ≤ r) :
    P.coeff (r : ℤ) =
      ((r : ℂ) + n)⁻¹ *
        ((∑ t ∈ Finset.Ico 1 r,
            P.coeff (t : ℤ) *
              ((-1 : ℂ) ^ (r - t - 1) * (Nat.choose r (r + 1 - t) : ℂ) - μ (r - t))) -
          ∑ t ∈ Finset.range (n + 1), P.coeff (-(t : ℤ)) * μ (t + r)) := by
  have hmul : laurentShift 1 P = P * weightSeries μ := by
    rw [heq, mul_div_cancel₀ _ (isMonicLaurentOfDeg_ne_zero hdeg)]
  exact (eq_mul_coeff_succ_iff h0 hdeg hr).mp
    (congrArg (fun F : LaurentSeries ℂ ↦ F.coeff ((r + 1 : ℕ) : ℤ)) hmul)

private noncomputable def drinfeldCoeffNonneg (n : ℕ) (μ : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | d' + 1 =>
    let r := n - (d' + 1)
    ((r : ℂ) - n)⁻¹ *
      ∑ j : Fin (d' + 1),
        drinfeldCoeffNonneg n μ j.val *
          (μ ((n - j.val) - r) - if r = 0 then 0 else (Nat.choose (n - j.val) (r - 1) : ℂ))
termination_by d => d
decreasing_by exact j.isLt

private noncomputable def drinfeldCoeffPos (n : ℕ) (μ : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | r' + 1 =>
    (((r' + 1 : ℕ) : ℂ) + n)⁻¹ *
      ((∑ t : Fin (r' + 1),
          if 1 ≤ t.val then
            drinfeldCoeffPos n μ t.val *
              ((-1 : ℂ) ^ (r' + 1 - t.val - 1) * (Nat.choose (r' + 1) (r' + 1 + 1 - t.val) : ℂ) -
                μ (r' + 1 - t.val))
          else 0) -
        ∑ t ∈ Finset.range (n + 1), drinfeldCoeffNonneg n μ (n - t) * μ (t + (r' + 1)))
termination_by r => r
decreasing_by exact t.isLt

private noncomputable def drinfeldLaurent (n : ℕ) (μ : ℕ → ℂ) : LaurentSeries ℂ :=
  HahnSeries.ofSuppBddBelow
    (fun k : ℤ ↦
      if k < -(n : ℤ) then 0
      else if k ≤ 0 then drinfeldCoeffNonneg n μ (n - k.natAbs)
      else drinfeldCoeffPos n μ k.natAbs)
    ⟨-(n : ℤ), fun k hk ↦ by
      rw [Function.mem_support] at hk; by_contra hlt; push Not at hlt; simp [hlt] at hk⟩

private lemma drinfeldLaurent_isMonic (n : ℕ) (μ : ℕ → ℂ) :
    IsMonicLaurentOfDeg n (drinfeldLaurent n μ) :=
  ⟨by change (if -(n : ℤ) < -(n : ℤ) then _ else _) = 1
      rw [ite_eq_right (lt_irrefl _), ite_eq_left (by omega)]
      simp [drinfeldCoeffNonneg],
   fun k hk ↦ by change (if k < -(n : ℤ) then 0 else _) = 0; rw [ite_eq_left hk]⟩

private lemma drinfeldLaurent_coeff_neg_nat_eq (n : ℕ) (μ : ℕ → ℂ) {r : ℕ} (hr : r ≤ n) :
    (drinfeldLaurent n μ).coeff (-(r : ℤ)) = drinfeldCoeffNonneg n μ (n - r) := by
  change (if -(r : ℤ) < -(n : ℤ) then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]; simp

private lemma drinfeldLaurent_coeff_pos_eq (n : ℕ) (μ : ℕ → ℂ) {r : ℕ} (hr : 1 ≤ r) :
    (drinfeldLaurent n μ).coeff (r : ℤ) = drinfeldCoeffPos n μ r := by
  change (if (r : ℤ) < -(n : ℤ) then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp

private lemma drinfeldLaurent_coeff_nonneg_rec (n : ℕ) (μ : ℕ → ℂ) {r : ℕ} (hr : r < n) :
    (drinfeldLaurent n μ).coeff (-(r : ℤ)) =
      ((r : ℂ) - n)⁻¹ *
        ∑ t ∈ Finset.Icc (r + 1) n,
          (drinfeldLaurent n μ).coeff (-(t : ℤ)) *
            (μ (t - r) - if r = 0 then 0 else (Nat.choose t (r - 1) : ℂ)) := by
  rw [drinfeldLaurent_coeff_neg_nat_eq n μ (le_of_lt hr),
    show n - r = (n - r - 1) + 1 by omega, drinfeldCoeffNonneg]
  rw [show n - (n - r - 1 + 1) = r by omega]
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    drinfeldCoeffNonneg n μ j *
      (μ (n - j - r) - if r = 0 then 0 else (Nat.choose (n - j) (r - 1) : ℂ))) (n - r - 1 + 1)]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ n - j) (fun j hj ↦ by rw [Finset.mem_range] at hj; simp; omega)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
    (fun t ht ↦ by
      rw [Finset.mem_Icc] at ht; exact ⟨n - t, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [drinfeldLaurent_coeff_neg_nat_eq n μ (by omega), show n - (n - j) = j by omega])

private lemma drinfeldLaurent_coeff_pos_rec (n : ℕ) (μ : ℕ → ℂ) {r : ℕ} (hr : 1 ≤ r) :
    (drinfeldLaurent n μ).coeff (r : ℤ) =
      ((r : ℂ) + n)⁻¹ *
        ((∑ t ∈ Finset.Ico 1 r,
            (drinfeldLaurent n μ).coeff (t : ℤ) *
              ((-1 : ℂ) ^ (r - t - 1) * (Nat.choose r (r + 1 - t) : ℂ) - μ (r - t))) -
          ∑ t ∈ Finset.range (n + 1), (drinfeldLaurent n μ).coeff (-(t : ℤ)) * μ (t + r)) := by
  cases r with
  | zero => omega
  | succ r' =>
    rw [drinfeldLaurent_coeff_pos_eq n μ hr, drinfeldCoeffPos]
    congr 1; congr 1
    · rw [Fin.sum_univ_eq_sum_range (fun t ↦
        if 1 ≤ t then
          drinfeldCoeffPos n μ t *
            ((-1 : ℂ) ^ (r' + 1 - t - 1) * (Nat.choose (r' + 1) (r' + 1 + 1 - t) : ℂ) -
              μ (r' + 1 - t))
        else 0) (r' + 1), ← Finset.sum_filter,
        show (Finset.range (r' + 1)).filter (fun t ↦ 1 ≤ t) = Finset.Ico 1 (r' + 1) by
          ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_Ico] at ht; rw [drinfeldLaurent_coeff_pos_eq n μ ht.1]
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_range] at ht; rw [drinfeldLaurent_coeff_neg_nat_eq n μ (by omega)]

private lemma drinfeldLaurent_eq_mul (n : ℕ) (μ : ℕ → ℂ) (h0 : μ 0 = n) :
    laurentShift 1 (drinfeldLaurent n μ) = drinfeldLaurent n μ * weightSeries μ := by
  let P := drinfeldLaurent n μ
  have hdeg : IsMonicLaurentOfDeg n P := drinfeldLaurent_isMonic n μ
  ext m
  by_cases hlt : m < -(n : ℤ)
  · rw [laurentShift_one_coeff_lt hdeg.2 hlt]
    symm; rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx; rcases hx with ⟨hx1, hx2, hsum⟩
    have ha : -(n : ℤ) ≤ x.1 := by by_contra h; push Not at h; exact hx1 (hdeg.2 x.1 h)
    have hb : 0 ≤ x.2 := by by_contra h; push Not at h; exact hx2 (weightSeries_coeff_neg μ h)
    omega
  · push Not at hlt
    by_cases hle : m ≤ 0
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hle)
      rw [show m = -(k : ℤ) by omega]
      by_cases hkn : k = n
      · subst hkn
        rw [laurentShift_one_coeff_neg_nat hdeg.2 le_rfl,
          coeff_mul_weightSeries_neg_nat hdeg.2 μ le_rfl]; simp [Finset.Icc_self]
      · by_cases hk1 : k + 1 = n
        · rw [laurentShift_one_coeff_neg_nat hdeg.2 (by omega),
            coeff_mul_weightSeries_neg_nat hdeg.2 μ (by omega),
            show Finset.Icc k n = insert k {n} by
              ext t; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega,
            show Finset.Icc (k + 1) n = {n} by rw [hk1, Finset.Icc_self],
            Finset.sum_insert (by simp; omega), Finset.sum_singleton, Finset.sum_singleton,
            Nat.choose_self, Nat.cast_one, mul_one, ← hk1, Nat.choose_succ_self_right,
            show k + 1 - k - 1 = 0 by omega, h0, hk1]
        · exact (eq_mul_coeff_neg_nat_iff h0 hdeg (by omega)).mpr
            (by simpa using drinfeldLaurent_coeff_nonneg_rec n μ (r := k + 1) (by omega))
    · push Not at hle
      obtain ⟨r0, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hle)
      cases r0 with
      | zero => omega
      | succ r' =>
        cases r' with
        | zero =>
          cases n with
          | zero =>
            rw [show ((0 + 1 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) from rfl,
              laurentShift_one_coeff_pos hdeg.2 le_rfl,
              coeff_mul_weightSeries_pos hdeg.2 μ le_rfl]; simp [h0]
          | succ n' =>
            have hrec := drinfeldLaurent_coeff_nonneg_rec (n' + 1) μ (r := 0) (Nat.succ_pos n')
            exact (eq_mul_coeff_one_iff h0 hdeg (Nat.succ_pos n')).mpr (by simpa using hrec)
        | succ r'' =>
          exact (eq_mul_coeff_succ_iff h0 hdeg (Nat.succ_pos r'')).mpr
            (drinfeldLaurent_coeff_pos_rec n μ (r := r'' + 1) (Nat.succ_pos r''))

/-- Existence and uniqueness of the monic degree-`n` formal Laurent series `P ∈ ℂ((u⁻¹))`
satisfying `weightSeries μ = laurentShift 1 P / P` whenever `μ 0 = n`. -/
theorem existsUnique_drinfeldLaurent (n : ℕ) (μ : ℕ → ℂ) (h0 : μ 0 = n) :
    ∃! P : LaurentSeries ℂ,
      IsMonicLaurentOfDeg n P ∧ weightSeries μ = laurentShift 1 P / P := by
  have hPdeg := drinfeldLaurent_isMonic n μ
  have hPeq : weightSeries μ = laurentShift 1 (drinfeldLaurent n μ) / drinfeldLaurent n μ := by
    rw [drinfeldLaurent_eq_mul n μ h0, mul_div_cancel_left₀ _ (isMonicLaurentOfDeg_ne_zero hPdeg)]
  refine ⟨drinfeldLaurent n μ, ⟨hPdeg, hPeq⟩, fun Q ⟨hQdeg, hQeq⟩ ↦ ?_⟩
  have hnonneg : ∀ d : ℕ, d ≤ n →
      Q.coeff (-((n - d : ℕ) : ℤ)) = (drinfeldLaurent n μ).coeff (-((n - d : ℕ) : ℤ)) := fun d ↦ by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      cases d with
      | zero => rw [Nat.sub_zero, hQdeg.1, hPdeg.1]
      | succ d' =>
        have hr : n - (d' + 1) < n := by omega
        rw [drinfeldLaurent_coeff_nonneg n μ h0 hQdeg hQeq hr,
          drinfeldLaurent_coeff_nonneg n μ h0 hPdeg hPeq hr]
        congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_; rw [Finset.mem_Icc] at ht
        congr 1; rw [show t = n - (n - t) by omega]; exact ih (n - t) (by omega) (by omega)
  have hpos : ∀ r : ℕ, 1 ≤ r → Q.coeff (r : ℤ) = (drinfeldLaurent n μ).coeff (r : ℤ) := fun r ↦ by
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro hr
      rw [drinfeldLaurent_coeff_pos n μ h0 hQdeg hQeq hr,
        drinfeldLaurent_coeff_pos n μ h0 hPdeg hPeq hr]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.mem_Ico] at ht; rw [ih t ht.2 ht.1]
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.mem_range] at ht
        rw [show t = n - (n - t) by omega, hnonneg (n - t) (by omega)]
  ext m
  by_cases hlt : m < -(n : ℤ)
  · rw [hQdeg.2 m hlt, hPdeg.2 m hlt]
  · push Not at hlt
    by_cases hle : m ≤ 0
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hle)
      rw [show m = -(k : ℤ) by omega, show k = n - (n - k) by omega]
      exact hnonneg (n - k) (by omega)
    · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by omega)
      exact hpos r (by omega)

/-! ### Degree Identity, Uniqueness, Witnesses, and Polynomiality Criterion -/
private lemma hasDrinfeldPoly_natDegree_one {μ : ℕ → ℂ} {P : Polynomial ℂ}
    (h : HasDrinfeldPoly 1 μ P) : μ 0 = P.natDegree := by
  rw [hasDrinfeldPoly_iff_mul] at h; rcases h with ⟨hmon, heq⟩
  cases hn : P.natDegree with
  | zero =>
    obtain rfl : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hn
    rw [map_one, map_one, one_mul] at heq
    have h1 := congrArg (fun F : LaurentSeries ℂ ↦ F.coeff (1 : ℤ)) heq
    rw [show (1 : ℤ) = ((0 + 1 : ℕ) : ℤ) from rfl, weightSeries_coeff_succ,
      HahnSeries.coeff_one, ite_eq_right (by omega)] at h1
    simpa using h1.symm
  | succ m =>
    have hdeg : IsMonicLaurentOfDeg (m + 1) (polyToLaurent P) := by
      simpa [hn] using isMonicLaurentOfDeg_polyToLaurent hmon
    have hc := congrArg (fun F : LaurentSeries ℂ ↦ F.coeff (-(m : ℤ))) heq
    rw [laurentShift_one_coeff_neg_nat hdeg.2 (Nat.le_succ m),
      coeff_mul_weightSeries_neg_nat hdeg.2 μ (Nat.le_succ m),
      show Finset.Icc m (m + 1) = insert m {m + 1} by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega,
      Finset.Icc_self, Finset.sum_insert (by simp), Finset.sum_singleton, Finset.sum_singleton,
      Nat.choose_self, Nat.cast_one, mul_one, Nat.choose_succ_self_right,
      show m + 1 - m - 1 = 0 by omega, hdeg.1, one_mul] at hc
    linear_combination -hc

private noncomputable def unscalePoly (d : ℂ) (P : Polynomial ℂ) : Polynomial ℂ :=
  d⁻¹ ^ P.natDegree • P.comp (Polynomial.C d * Polynomial.X)

private lemma unscalePoly_spec {d : ℂ} (hd : d ≠ 0) (P : Polynomial ℂ) :
    (unscalePoly d P).natDegree = P.natDegree ∧
      d ^ (unscalePoly d P).natDegree •
        (unscalePoly d P).comp (Polynomial.C d⁻¹ * Polynomial.X) = P := by
  have hdeg : (unscalePoly d P).natDegree = P.natDegree := by
    rw [unscalePoly, Polynomial.natDegree_smul _ (pow_ne_zero _ (inv_ne_zero hd)),
      Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ hd, mul_one]
  refine ⟨hdeg, ?_⟩
  have hdef : unscalePoly d P =
      Polynomial.C (d⁻¹ ^ P.natDegree) * P.comp (Polynomial.C d * Polynomial.X) := by
    rw [unscalePoly, Polynomial.smul_eq_C_mul]
  rw [hdeg, hdef, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc,
    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul,
    mul_inv_cancel₀ hd, map_one, one_mul, Polynomial.comp_X, Polynomial.smul_eq_C_mul, ← mul_assoc,
    ← Polynomial.C_mul, ← mul_pow, mul_inv_cancel₀ hd, one_pow, map_one, one_mul]

/-- The degree of a Drinfeld polynomial determines the leading weight coefficient
`μ 0 = d * P.natDegree`. -/
theorem hasDrinfeldPoly_natDegree {d : ℂ} {μ : ℕ → ℂ} {P : Polynomial ℂ}
    (h : HasDrinfeldPoly d μ P) : μ 0 = d * (P.natDegree : ℂ) := by
  by_cases hd : d = 0
  · subst hd
    rw [hasDrinfeldPoly_iff_mul, laurentShift_zero] at h
    have hws : weightSeries μ = 1 :=
      mul_left_cancel₀ (polyToLaurent_ne_zero_of_monic h.1) (by rw [mul_one]; exact h.2.symm)
    have h1 := congrArg (fun F : LaurentSeries ℂ ↦ F.coeff (1 : ℤ)) hws
    rw [show (1 : ℤ) = ((0 + 1 : ℕ) : ℤ) from rfl, weightSeries_coeff_succ,
      HahnSeries.coeff_one, ite_eq_right (by omega)] at h1
    simp [h1]
  · obtain ⟨hdeg, hinv⟩ := unscalePoly_spec hd P
    have htilde : HasDrinfeldPoly 1 (fun r ↦ d⁻¹ ^ (r + 1) * μ r) (unscalePoly d P) :=
      (hasDrinfeldPoly_scale hd μ (unscalePoly d P)).mpr (by rwa [hinv])
    have h0 := hasDrinfeldPoly_natDegree_one htilde
    simp only [zero_add, pow_one, hdeg] at h0
    calc μ 0 = d * (d⁻¹ * μ 0) := by rw [mul_inv_cancel_left₀ hd]
      _ = d * (P.natDegree : ℂ) := by rw [h0]

/-- Uniqueness of the monic Drinfeld polynomial when `d ≠ 0`. -/
theorem hasDrinfeldPoly_unique {d : ℂ} (hd : d ≠ 0) {μ : ℕ → ℂ} {P₁ P₂ : Polynomial ℂ}
    (h₁ : HasDrinfeldPoly d μ P₁) (h₂ : HasDrinfeldPoly d μ P₂) : P₁ = P₂ := by
  obtain ⟨_, hinv₁⟩ := unscalePoly_spec hd P₁
  obtain ⟨_, hinv₂⟩ := unscalePoly_spec hd P₂
  have hQ₁ : HasDrinfeldPoly 1 (fun r ↦ d⁻¹ ^ (r + 1) * μ r) (unscalePoly d P₁) :=
    (hasDrinfeldPoly_scale hd μ (unscalePoly d P₁)).mpr (by rwa [hinv₁])
  have hQ₂ : HasDrinfeldPoly 1 (fun r ↦ d⁻¹ ^ (r + 1) * μ r) (unscalePoly d P₂) :=
    (hasDrinfeldPoly_scale hd μ (unscalePoly d P₂)).mpr (by rwa [hinv₂])
  have h0₁ := hasDrinfeldPoly_natDegree_one hQ₁
  have h0₂ := hasDrinfeldPoly_natDegree_one hQ₂
  have hQdeg : (unscalePoly d P₁).natDegree = (unscalePoly d P₂).natDegree :=
    Nat.cast_injective (h0₁.symm.trans h0₂)
  obtain ⟨_, _, huniq⟩ :=
    existsUnique_drinfeldLaurent (unscalePoly d P₁).natDegree (fun r ↦ d⁻¹ ^ (r + 1) * μ r) h0₁
  have hL : polyToLaurent (unscalePoly d P₁) = polyToLaurent (unscalePoly d P₂) :=
    (huniq _ ⟨isMonicLaurentOfDeg_polyToLaurent hQ₁.1, hQ₁.2⟩).trans
      (huniq _ ⟨hQdeg ▸ isMonicLaurentOfDeg_polyToLaurent hQ₂.1, hQ₂.2⟩).symm
  rw [← hinv₁, ← hinv₂, polyToLaurent_injective hL]

/-- Non-vacuity witness: the constant weight sequence `μ = 1` admits the Drinfeld polynomial
`X - 1` at shift `1`. -/
theorem hasDrinfeldPoly_witness_pos :
    HasDrinfeldPoly 1 (fun _ ↦ 1) (Polynomial.X - Polynomial.C 1) := by
  simpa using hasDrinfeldPoly_linear 1

/-- Negative witness: a weight sequence with `μ 0 = -1` admits no Drinfeld polynomial at shift
`1`. -/
theorem not_hasDrinfeldPoly_witness_neg :
    ∀ P : Polynomial ℂ, ¬ HasDrinfeldPoly 1 (fun _ ↦ -1) P := by
  intro P hP
  have hdeg := hasDrinfeldPoly_natDegree hP; rw [one_mul] at hdeg
  have hre := congrArg Complex.re hdeg
  simp only [Complex.neg_re, Complex.one_re, Complex.natCast_re] at hre
  have hnonneg : (0 : ℝ) ≤ (P.natDegree : ℝ) := Nat.cast_nonneg _
  linarith

/-- A monic degree-`n` Laurent solution `P` of `weightSeries μ = laurentShift 1 P / P`
is a Drinfeld polynomial if and only if all strictly negative-degree coefficients `P.coeff r`
(`r ≥ 1`) vanish. -/
theorem hasDrinfeldPoly_iff_coeff_pos_eq_zero {n : ℕ} {μ : ℕ → ℂ} {P : LaurentSeries ℂ}
    (hdeg : IsMonicLaurentOfDeg n P) (heq : weightSeries μ = laurentShift 1 P / P) :
    (∀ r : ℕ, 1 ≤ r → P.coeff (r : ℤ) = 0) ↔
      HasDrinfeldPoly 1 μ
        (∑ k ∈ Finset.range (n + 1), Polynomial.C (P.coeff (-(k : ℤ))) * Polynomial.X ^ k) := by
  change (∀ r : ℕ, 1 ≤ r → P.coeff (r : ℤ) = 0) ↔ HasDrinfeldPoly 1 μ (polyPart n P)
  have hQcoeff : ∀ k : ℕ, (polyPart n P).coeff k = if k ≤ n then P.coeff (-(k : ℤ)) else 0 :=
    coeff_poly_trunc n (fun k ↦ P.coeff (-(k : ℤ)))
  have hQdeg : (polyPart n P).natDegree = n := le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [hQcoeff, ite_eq_right (by omega)])
    (Polynomial.le_natDegree_of_ne_zero (by
      rw [hQcoeff, ite_eq_left le_rfl, hdeg.1]; exact one_ne_zero))
  have hQmon : (polyPart n P).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hQdeg, hQcoeff, ite_eq_left le_rfl, hdeg.1]
  have hQeq_iff : polyToLaurent (polyPart n P) = P ↔ ∀ r : ℕ, 1 ≤ r → P.coeff (r : ℤ) = 0 :=
    ⟨fun hQP r hr ↦ by rw [← hQP, polyToLaurent_coeff_pos _ (by omega)], fun hzero ↦ by
      have hdec := laurentShift_one_decomp n P hdeg.2
      have hps0 : posPart P = 0 := by
        ext k; rw [posPart, PowerSeries.coeff_mk, map_zero]
        cases k with
        | zero => simp
        | succ r => rw [ite_eq_right (Nat.succ_ne_zero r)]; exact hzero (r + 1) (Nat.succ_pos r)
      rw [hps0, map_zero, add_zero] at hdec; exact hdec.symm⟩
  refine ⟨fun hzero ↦ ⟨hQmon, by rw [hQeq_iff.mpr hzero, heq]⟩, fun hDrin ↦ ?_⟩
  have h0 : μ 0 = n := by have hd := hasDrinfeldPoly_natDegree hDrin; rwa [one_mul, hQdeg] at hd
  have hQmonL : IsMonicLaurentOfDeg n (polyToLaurent (polyPart n P)) := by
    have hm := isMonicLaurentOfDeg_polyToLaurent hQmon; rwa [hQdeg] at hm
  obtain ⟨_, _, huniq⟩ := existsUnique_drinfeldLaurent n μ h0
  exact hQeq_iff.mp ((huniq _ ⟨hQmonL, hDrin.2⟩).trans (huniq P ⟨hdeg, heq⟩).symm)
end Yangian
