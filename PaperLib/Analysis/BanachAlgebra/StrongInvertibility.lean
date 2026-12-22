/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.SimpleRing.JordanPrime
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Algebra.Polynomial.Basis

/-!
# Strong Invertibility Preservers on Rings and Complete Normed Algebras

Strong invertibility preservers (`IsStrongInvertibilityPreserving`, sending every unit `u` and
`↑u⁻¹` to two-sided multiplicative inverses in the target) satisfy a pure-ring Hua pair identity
whenever both `u` and `1 - u` are units, yielding `f (u ^ 2) = f u ^ 2` without any norm,
continuity, or commutativity assumptions. On any complete normed `𝕜`-algebra `A` (with no
continuity, surjectivity, target norm, or `[NormOneClass A]` hypothesis), scalar shifts
`a + c • 1` with `‖a‖ + 1 < ‖c‖` make both `a + c • 1` and `1 - (a + c • 1)` invertible via
Neumann series, forcing `ψ (a ^ 2) = ψ a ^ 2` for every unital `𝕜`-linear strong invertibility
preserver (and every unital additive strong invertibility preserver when `[RCLike 𝕜]`). When the
target is `2`-torsion-free, `ψ` is a Jordan ring homomorphism, and a bijective `𝕜`-linear strong
invertibility preserver onto a prime `𝕜`-algebra is either an algebra equivalence or an
anti-equivalence.

## Main declarations

* `AddMonoidHom.map_mul_one_sub_of_isStrongInvertibilityPreserving`,
  `AddMonoidHom.map_sq_of_isUnit_of_isUnit_one_sub`: pure-ring Hua pair identity and square
  preservation for additive strong invertibility preservers at units `u` with `IsUnit (1 - u)`.
* `LinearMap.map_sq_of_isStrongInvertibilityPreserving`,
  `AddMonoidHom.map_sq_of_isStrongInvertibilityPreserving`: scalar-shift square preservation on
  complete normed algebras.
* `IsJordanRingHom.of_isStrongInvertibilityPreserving`,
  `LinearMap.isJordanRingHom_of_isStrongInvertibilityPreserving`,
  `LinearMap.isJordanRingHom_of_isStrongInvertibilityPreserving_of_two_torsion_free`,
  `LinearMap.isStrongInvertibilityPreserving_iff_isJordanRingHom`: Jordan homomorphism criteria for
  unital strong invertibility preservers on complete normed algebras.
* `LinearMap.mul_or_mul_swap_of_surjective_of_isStrongInvertibilityPreserving`,
  `LinearMap.algEquiv_or_mulOpposite_of_bijective_isStrongInvertibilityPreserving`:
  Herstein–Smiley prime-target classification for surjective/bijective strong invertibility
  preservers on complete normed algebras.
* Witnesses and sharpness counterexamples:
  `Matrix.transpose_isStrongInvertibilityPreserving_complex`,
  `exists_bijective_unitPreserving_not_isStrongInvertibilityPreserving`,
  `ContinuousMap.idIccComplex`, `polynomialContinuousSubalgebra`,
  `aeval_idIccComplex_injective`, `polynomialContinuousSubalgebraAlgEquiv`,
  `polynomialContinuousSubalgebra_not_completeSpace`,
  `exists_bijective_isStrongInvertibilityPreserving_not_map_sq_incomplete`.

## References

* Hayden Julius, *Fixed product preserving mappings on Banach algebras*, arXiv:2201.12912 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Topology

/-! ### 1. Pure-ring Hua pair for `IsStrongInvertibilityPreserving` -/

namespace AddMonoidHom

section PureRingHua

/-- **Pure-ring Hua pair identity**: if `f : R →+ S` is a unital additive strong invertibility
preserver (`f 1 = 1`) and both `u : Rˣ` and `1 - (u : R)` are units in `R`, then
`f ((u : R) * (1 - (u : R))) = f (u : R) * (1 - f (u : R))`. -/
theorem map_mul_one_sub_of_isStrongInvertibilityPreserving {R S : Type*} [Ring R] [Ring S]
    (f : R →+ S) (h1 : f 1 = 1) (hf : IsStrongInvertibilityPreserving f) {u : Rˣ}
    (h1u : IsUnit (1 - (u : R))) :
    f ((u : R) * (1 - (u : R))) = f (u : R) * (1 - f (u : R)) := by
  obtain ⟨v, hv⟩ := h1u
  have huv_comm : (u : R) * (v : R) = (v : R) * (u : R) := by rw [hv]; noncomm_ring
  let uv : Rˣ := u * v
  have huv_mul : (uv : R) * ((↑u⁻¹ : R) + (↑v⁻¹ : R)) = 1 := by
    calc
      (uv : R) * ((↑u⁻¹ : R) + (↑v⁻¹ : R))
          = (u : R) * (v : R) * (↑u⁻¹ : R) + (u : R) * (v : R) * (↑v⁻¹ : R) := by
            rw [Units.val_mul, mul_add]
      _ = (v : R) * (u : R) * (↑u⁻¹ : R) + (u : R) * ((v : R) * (↑v⁻¹ : R)) := by
            nth_rw 1 [huv_comm]
            rw [mul_assoc (u : R) (v : R)]
      _ = (v : R) + (u : R) := by
            rw [mul_assoc (v : R), Units.mul_inv, mul_one, Units.mul_inv, mul_one]
      _ = 1 := by rw [hv]; abel
  have huv_inv : (↑uv⁻¹ : R) = (↑u⁻¹ : R) + (↑v⁻¹ : R) := by
    calc
      (↑uv⁻¹ : R) = (↑uv⁻¹ : R) * 1 := (mul_one _).symm
      _ = (↑uv⁻¹ : R) * ((uv : R) * ((↑u⁻¹ : R) + (↑v⁻¹ : R))) := by rw [huv_mul]
      _ = (↑u⁻¹ : R) + (↑v⁻¹ : R) := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have hfv : f (v : R) = 1 - f (u : R) := by rw [hv, map_sub, h1]
  have hSf_comm : f (u : R) * f (v : R) = f (v : R) * f (u : R) := by rw [hfv]; noncomm_ring
  let w : S := f (↑u⁻¹ : R) + f (↑v⁻¹ : R)
  have hw_mul : w * (f (u : R) * f (v : R)) = 1 := by
    calc
      w * (f (u : R) * f (v : R))
          = f (↑u⁻¹ : R) * (f (u : R) * f (v : R)) +
              f (↑v⁻¹ : R) * (f (u : R) * f (v : R)) := by simp [w, add_mul]
      _ = (f (↑u⁻¹ : R) * f (u : R)) * f (v : R) +
              (f (↑v⁻¹ : R) * f (v : R)) * f (u : R) := by
            rw [mul_assoc, hSf_comm, mul_assoc]
      _ = f (v : R) + f (u : R) := by
            rw [hf.map_units_inv_mul u, hf.map_units_inv_mul v, one_mul, one_mul]
      _ = 1 := by rw [hfv]; abel
  have hfw : f (uv : R) * w = 1 := by
    have h := hf.mul_map_units_inv uv
    rwa [huv_inv, map_add] at h
  calc
    f ((u : R) * (1 - (u : R))) = f (uv : R) := by rw [← hv]; rfl
    _ = f (uv : R) * 1 := (mul_one _).symm
    _ = f (uv : R) * (w * (f (u : R) * f (v : R))) := by rw [hw_mul]
    _ = (f (uv : R) * w) * (f (u : R) * f (v : R)) := (mul_assoc _ _ _).symm
    _ = 1 * (f (u : R) * f (v : R)) := by rw [hfw]
    _ = f (u : R) * (1 - f (u : R)) := by rw [one_mul, hfv]

/-- **Pure-ring square preservation at unit pairs**: if `f : R →+ S` is a unital additive strong
invertibility preserver (`f 1 = 1`) and both `u : Rˣ` and `1 - (u : R)` are units in `R`, then
`f ((u : R) ^ 2) = f (u : R) ^ 2`. -/
theorem map_sq_of_isUnit_of_isUnit_one_sub {R S : Type*} [Ring R] [Ring S]
    (f : R →+ S) (h1 : f 1 = 1) (hf : IsStrongInvertibilityPreserving f) {u : Rˣ}
    (h1u : IsUnit (1 - (u : R))) :
    f ((u : R) ^ 2) = f (u : R) ^ 2 := by
  have hmul := f.map_mul_one_sub_of_isStrongInvertibilityPreserving h1 hf h1u
  have hL : (u : R) * (1 - (u : R)) = (u : R) - (u : R) ^ 2 := by rw [sq]; noncomm_ring
  have hR : f (u : R) * (1 - f (u : R)) = f (u : R) - f (u : R) ^ 2 := by rw [sq]; noncomm_ring
  rw [hL, map_sub, hR] at hmul
  exact sub_right_inj.mp hmul

end PureRingHua

end AddMonoidHom

/-! ### 2. Scalar-shift square preservation and Jordan–prime theorems on complete normed algebras -/

section CompleteNormedAlgebra

private lemma isUnit_add_smul_one_and_one_sub {𝕜 A : Type*} [NormedField 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] [CompleteSpace A] (a : A) {c : 𝕜} (hc : ‖a‖ + 1 < ‖c‖) :
    ∃ u : Aˣ, (u : A) = a + c • (1 : A) ∧ IsUnit (1 - (u : A)) := by
  have hc_pos : 0 < ‖c‖ := lt_of_le_of_lt (by positivity) hc
  have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
  have htr : ‖c‖ ≤ 1 + ‖1 - c‖ := by
    simpa [norm_one] using norm_sub_le (1 : 𝕜) (1 - c)
  have h1c_gt : ‖a‖ < ‖1 - c‖ := by linarith
  have h1c_pos : 0 < ‖1 - c‖ := lt_of_le_of_lt (norm_nonneg a) h1c_gt
  have h1c_ne : 1 - c ≠ 0 := norm_pos_iff.mp h1c_pos
  have hnorm1 : ‖(-c⁻¹) • a‖ < 1 := by
    rw [norm_smul, norm_neg, norm_inv]
    exact (inv_mul_lt_iff₀ hc_pos).mpr (by linarith)
  have hnorm2 : ‖(1 - c)⁻¹ • a‖ < 1 := by
    rw [norm_smul, norm_inv]
    exact (inv_mul_lt_iff₀ h1c_pos).mpr (by linarith)
  let uc : Aˣ :=
    { val := c • (1 : A)
      inv := c⁻¹ • (1 : A)
      val_inv := by
        rw [Algebra.smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
      inv_val := by
        rw [Algebra.smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] }
  let u1c : Aˣ :=
    { val := (1 - c) • (1 : A)
      inv := (1 - c)⁻¹ • (1 : A)
      val_inv := by
        rw [Algebra.smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ h1c_ne, one_smul]
      inv_val := by
        rw [Algebra.smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ h1c_ne, one_smul] }
  let u : Aˣ := uc * Units.oneSub ((-c⁻¹) • a) hnorm1
  have hu_val : (u : A) = a + c • (1 : A) := by
    rw [Units.val_mul, Units.val_oneSub]
    change (c • (1 : A)) * (1 - (-c⁻¹) • a) = a + c • (1 : A)
    rw [mul_sub, mul_one, Algebra.smul_mul_assoc, one_mul, smul_smul, mul_neg,
      mul_inv_cancel₀ hc_ne, neg_smul, sub_neg_eq_add, add_comm, one_smul]
  have h1u_val : ((u1c * Units.oneSub ((1 - c)⁻¹ • a) hnorm2 : Aˣ) : A) = 1 - (u : A) := by
    rw [hu_val, Units.val_mul, Units.val_oneSub]
    change ((1 - c) • (1 : A)) * (1 - (1 - c)⁻¹ • a) = 1 - (a + c • (1 : A))
    rw [mul_sub, mul_one, Algebra.smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ h1c_ne,
      one_smul, sub_smul, one_smul]
    abel
  exact ⟨u, hu_val, ⟨u1c * Units.oneSub ((1 - c)⁻¹ • a) hnorm2, h1u_val⟩⟩

end CompleteNormedAlgebra

namespace LinearMap

/-- **Scalar-shift square preservation (linear form)**: on a complete normed `𝕜`-algebra `A`
over a nontrivially normed field `𝕜`, every unital `𝕜`-linear strong invertibility preserver
`ψ : A →ₗ[𝕜] B` (with no continuity, surjectivity, target norm, or `‖1‖ = 1` assumption)
preserves squares: `ψ (a ^ 2) = ψ a ^ 2`. -/
theorem map_sq_of_isStrongInvertibilityPreserving {𝕜 A B : Type*} [NontriviallyNormedField 𝕜]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] [Ring B] [Algebra 𝕜 B]
    (ψ : A →ₗ[𝕜] B) (h1 : ψ 1 = 1) (hinv : IsStrongInvertibilityPreserving ψ) (a : A) :
    ψ (a ^ 2) = ψ a ^ 2 := by
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (‖a‖ + 1)
  obtain ⟨u, hu_val, h1u⟩ := isUnit_add_smul_one_and_one_sub a hc
  have hsq := ψ.toAddMonoidHom.map_sq_of_isUnit_of_isUnit_one_sub h1 hinv h1u
  change ψ ((u : A) ^ 2) = ψ (u : A) ^ 2 at hsq
  rw [hu_val] at hsq
  have hA : (a + c • (1 : A)) ^ 2 = a ^ 2 + (c • a + c • a) + (c ^ 2) • (1 : A) := by
    rw [sq, add_mul, mul_add, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, mul_one, one_mul, one_mul, smul_smul, ← sq a, ← sq c]
    abel
  have hB : (ψ a + c • (1 : B)) ^ 2 = ψ a ^ 2 + (c • ψ a + c • ψ a) + (c ^ 2) • (1 : B) := by
    rw [sq, add_mul, mul_add, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, mul_one, one_mul, one_mul, smul_smul, ← sq (ψ a), ← sq c]
    abel
  rw [hA, map_add, map_add, map_add, map_smul, map_smul, h1, map_add, map_smul, h1, hB] at hsq
  exact add_right_cancel (add_right_cancel hsq)

end LinearMap

namespace AddMonoidHom

/-- **Scalar-shift square preservation (additive form)**: over an `RCLike` field `𝕜`, on any
complete normed `𝕜`-algebra `A`, every unital additive strong invertibility preserver `f : A →+ B`
into an arbitrary ring `B` preserves squares: `f (a ^ 2) = f a ^ 2`. -/
theorem map_sq_of_isStrongInvertibilityPreserving {𝕜 A B : Type*} [RCLike 𝕜]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] [Ring B] (f : A →+ B) (h1 : f 1 = 1)
    (hinv : IsStrongInvertibilityPreserving f) (a : A) :
    f (a ^ 2) = f a ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (‖a‖ + 1)
  have hnc : ‖a‖ + 1 < ‖(n : 𝕜)‖ := by
    have hnorm : ‖(n : 𝕜)‖ = (n : ℝ) := by
      rw [← RCLike.ofReal_natCast, RCLike.norm_ofReal, abs_of_nonneg (Nat.cast_nonneg n)]
    rwa [hnorm]
  obtain ⟨u, hu_val, h1u⟩ := isUnit_add_smul_one_and_one_sub a hnc
  have hu_nsmul : (u : A) = a + n • (1 : A) := by
    rwa [Nat.cast_smul_eq_nsmul] at hu_val
  have hsq := f.map_sq_of_isUnit_of_isUnit_one_sub h1 hinv h1u
  rw [hu_nsmul] at hsq
  have hA : (a + n • (1 : A)) ^ 2 = a ^ 2 + (n • a + n • a) + (n ^ 2) • (1 : A) := by
    simp only [nsmul_eq_mul, mul_one, sq, add_mul, mul_add, (Nat.cast_commute n a).eq.symm,
      Nat.cast_mul]
    abel
  have hB : (f a + n • (1 : B)) ^ 2 = f a ^ 2 + (n • f a + n • f a) + (n ^ 2) • (1 : B) := by
    simp only [nsmul_eq_mul, mul_one, sq, add_mul, mul_add, (Nat.cast_commute n (f a)).eq.symm,
      Nat.cast_mul]
    abel
  rw [hA, map_add, map_add, map_add, map_nsmul, map_nsmul, h1, map_add, map_nsmul, h1, hB] at hsq
  exact add_right_cancel (add_right_cancel hsq)

end AddMonoidHom

namespace IsJordanRingHom

/-- An additive unital strong invertibility preserver `f : A →+ B` from a complete normed
`RCLike`-algebra `A` into a `2`-torsion-free ring `B` is a Jordan ring homomorphism. -/
theorem of_isStrongInvertibilityPreserving {𝕜 A B : Type*} [RCLike 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] [CompleteSpace A] [Ring B] (h2 : ∀ x : B, (2 : ℕ) • x = 0 → x = 0)
    (f : A →+ B) (h1 : f 1 = 1) (hinv : IsStrongInvertibilityPreserving f) :
    IsJordanRingHom f :=
  of_map_sq h2 h1 f.map_add (f.map_sq_of_isStrongInvertibilityPreserving (𝕜 := 𝕜) h1 hinv)

end IsJordanRingHom

namespace LinearMap

section JordanAndPrime

/-- On a complete normed `𝕜`-algebra `A` over a characteristic-zero nontrivially normed field `𝕜`,
every unital `𝕜`-linear strong invertibility preserver `ψ : A →ₗ[𝕜] B` is a Jordan ring
homomorphism. -/
theorem isJordanRingHom_of_isStrongInvertibilityPreserving {𝕜 A B : Type*}
    [NontriviallyNormedField 𝕜] [CharZero 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    [Ring B] [Algebra 𝕜 B] (ψ : A →ₗ[𝕜] B) (h1 : ψ 1 = 1)
    (hinv : IsStrongInvertibilityPreserving ψ) : IsJordanRingHom ψ :=
  IsJordanRingHom.of_map_sq
    (Ring.two_torsion_free_of_isUnit_two (R := 𝕜) (isUnit_iff_ne_zero.mpr two_ne_zero))
    h1 (map_add ψ) (ψ.map_sq_of_isStrongInvertibilityPreserving h1 hinv)

/-- Characteristic-free variant of `LinearMap.isJordanRingHom_of_isStrongInvertibilityPreserving`
taking explicit `2`-torsion-freeness of the target ring `B`. -/
theorem isJordanRingHom_of_isStrongInvertibilityPreserving_of_two_torsion_free {𝕜 A B : Type*}
    [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    [Ring B] [Algebra 𝕜 B] (h2 : ∀ x : B, (2 : ℕ) • x = 0 → x = 0) (ψ : A →ₗ[𝕜] B)
    (h1 : ψ 1 = 1) (hinv : IsStrongInvertibilityPreserving ψ) : IsJordanRingHom ψ :=
  IsJordanRingHom.of_map_sq h2 h1 (map_add ψ) (ψ.map_sq_of_isStrongInvertibilityPreserving h1 hinv)

/-- A unital `𝕜`-linear map `ψ : A →ₗ[𝕜] B` from a complete normed algebra over a
characteristic-zero nontrivially normed field strongly preserves invertibility if and only if it is
a Jordan ring homomorphism. -/
theorem isStrongInvertibilityPreserving_iff_isJordanRingHom {𝕜 A B : Type*}
    [NontriviallyNormedField 𝕜] [CharZero 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    [Ring B] [Algebra 𝕜 B] {ψ : A →ₗ[𝕜] B} (h1 : ψ 1 = 1) :
    IsStrongInvertibilityPreserving ψ ↔ IsJordanRingHom ψ :=
  ⟨ψ.isJordanRingHom_of_isStrongInvertibilityPreserving h1,
    IsJordanRingHom.isStrongInvertibilityPreserving⟩

/-- **Surjective prime-target dichotomy**: a surjective unital `𝕜`-linear strong invertibility
preserver `ψ : A →ₗ[𝕜] B` from a complete normed `𝕜`-algebra (`[CharZero 𝕜]`) onto a prime
`𝕜`-algebra `B` is either multiplicative or anti-multiplicative. -/
theorem mul_or_mul_swap_of_surjective_of_isStrongInvertibilityPreserving {𝕜 A B : Type*}
    [NontriviallyNormedField 𝕜] [CharZero 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    [Ring B] [Algebra 𝕜 B] [IsPrimeRing B] (ψ : A →ₗ[𝕜] B) (hsurj : Function.Surjective ψ)
    (h1 : ψ 1 = 1) (hinv : IsStrongInvertibilityPreserving ψ) :
    (∀ a b : A, ψ (a * b) = ψ a * ψ b) ∨ (∀ a b : A, ψ (a * b) = ψ b * ψ a) :=
  (ψ.isJordanRingHom_of_isStrongInvertibilityPreserving h1
      hinv).mul_or_mul_swap_of_surjective_of_isPrimeRing
    (Ring.two_torsion_free_of_isUnit_two (R := 𝕜) (isUnit_iff_ne_zero.mpr two_ne_zero)) hsurj

/-- **Bijective prime-target classification**: a bijective unital `𝕜`-linear strong invertibility
preserver `ψ : A →ₗ[𝕜] B` from a complete normed `𝕜`-algebra (`[CharZero 𝕜]`) onto a prime
`𝕜`-algebra `B` is either an algebra equivalence `A ≃ₐ[𝕜] B` or an algebra anti-equivalence
`A ≃ₐ[𝕜] Bᵐᵒᵖ`. -/
theorem algEquiv_or_mulOpposite_of_bijective_isStrongInvertibilityPreserving {𝕜 A B : Type*}
    [NontriviallyNormedField 𝕜] [CharZero 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    [Ring B] [Algebra 𝕜 B] [IsPrimeRing B] (ψ : A →ₗ[𝕜] B) (hbij : Function.Bijective ψ)
    (h1 : ψ 1 = 1) (hinv : IsStrongInvertibilityPreserving ψ) :
    (∃ Φ : A ≃ₐ[𝕜] B, ∀ x : A, Φ x = ψ x) ∨
      (∃ Φ : A ≃ₐ[𝕜] Bᵐᵒᵖ, ∀ x : A, (Φ x).unop = ψ x) :=
  algEquiv_or_mulOpposite_of_bijective_isJordanRingHom
    (Ring.two_torsion_free_of_isUnit_two (R := 𝕜) (isUnit_iff_ne_zero.mpr two_ne_zero))
    ψ (ψ.isJordanRingHom_of_isStrongInvertibilityPreserving h1 hinv) hbij

end JordanAndPrime

end LinearMap

/-! ### 3. domain-authentic witnesses and hypothesis-sharpness counterexamples (under standard Lean
  axioms) -/

section Witnesses

section MatrixWitness

open scoped Matrix.Norms.Operator in
/-- **Positive anti-equivalence witness on `Matrix (Fin 2) (Fin 2) ℂ`**: matrix transposition
is a bijective unital `ℂ`-linear strong invertibility preserver on the complete normed prime
algebra `M₂(ℂ)` satisfying `ψ (M ^ 2) = ψ M ^ 2`, realizing an anti-equivalence
`M₂(ℂ) ≃ₐ[ℂ] M₂(ℂ)ᵐᵒᵖ` and failing multiplicativity. -/
theorem Matrix.transpose_isStrongInvertibilityPreserving_complex :
    let ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
      (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).toLinearMap
    Nontrivial (Matrix (Fin 2) (Fin 2) ℂ) ∧
      CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ) ∧
      IsPrimeRing (Matrix (Fin 2) (Fin 2) ℂ) ∧
      Function.Bijective ψ ∧
      ψ 1 = 1 ∧
      IsStrongInvertibilityPreserving ψ ∧
      (∀ M : Matrix (Fin 2) (Fin 2) ℂ, ψ (M ^ 2) = ψ M ^ 2) ∧
      (¬ ∀ M N : Matrix (Fin 2) (Fin 2) ℂ, ψ (M * N) = ψ M * ψ N) ∧
      ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] (Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ,
        ∀ M : Matrix (Fin 2) (Fin 2) ℂ, (Φ M).unop = ψ M := by
  let e := Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ
  let ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := e.toLinearMap
  have h1 : ψ 1 = 1 := Matrix.transpose_one
  have hinv : IsStrongInvertibilityPreserving ψ := fun U ↦ by
    change (U : Matrix (Fin 2) (Fin 2) ℂ).transpose *
        (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℂ).transpose = 1 ∧
      (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℂ).transpose *
        (U : Matrix (Fin 2) (Fin 2) ℂ).transpose = 1
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, Units.inv_mul, Units.mul_inv,
      Matrix.transpose_one]
    exact ⟨rfl, rfl⟩
  have hsq : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, ψ (M ^ 2) = ψ M ^ 2 :=
    ψ.map_sq_of_isStrongInvertibilityPreserving h1 hinv
  have hnm : ¬ ∀ M N : Matrix (Fin 2) (Fin 2) ℂ, ψ (M * N) = ψ M * ψ N := fun hm ↦ by
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0)
      (hm (Matrix.single 0 0 1) (Matrix.single 0 1 1))
    simp [ψ, e, Matrix.mul_apply] at h0
  refine ⟨inferInstance, inferInstance, inferInstance, e.bijective, h1, hinv, hsq, hnm, ?_⟩
  rcases ψ.algEquiv_or_mulOpposite_of_bijective_isStrongInvertibilityPreserving
      e.bijective h1 hinv with ⟨Φ, hΦ⟩ | ⟨Φ, hΦ⟩
  · exact False.elim (hnm fun M N ↦ by rw [← hΦ (M * N), map_mul, hΦ M, hΦ N])
  · exact ⟨Φ, hΦ⟩

end MatrixWitness

section DualNumbersSharpness

/-- Explicit `ℂ`-linear shear equivalence `(ℂ × ℂ) ≃ₗ[ℂ] TrivSqZeroExt ℂ ℂ` mapping
`(z, w)` to `inl z + inr (w - z)`. -/
def dualNumberShearLinearEquiv : (ℂ × ℂ) ≃ₗ[ℂ] TrivSqZeroExt ℂ ℂ where
  toFun p := TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr (p.2 - p.1)
  map_add' p q := by ext <;> simp; ring
  map_smul' c p := by ext <;> simp; ring
  invFun x := (x.fst, x.fst + x.snd)
  left_inv p := by ext <;> simp
  right_inv x := by ext <;> simp

/-- Definitional formula for `dualNumberShearLinearEquiv`. -/
theorem dualNumberShearLinearEquiv_def (p : ℂ × ℂ) :
    dualNumberShearLinearEquiv p = TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr (p.2 - p.1) := rfl

@[simp, grind =]
theorem dualNumberShearLinearEquiv_apply (p : ℂ × ℂ) :
    dualNumberShearLinearEquiv p = TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr (p.2 - p.1) := rfl

@[simp, grind =]
theorem dualNumberShearLinearEquiv_symm_apply (x : TrivSqZeroExt ℂ ℂ) :
    dualNumberShearLinearEquiv.symm x = (x.fst, x.fst + x.snd) := rfl

/-- **Sharpness of strong invertibility preservation (`InvertibilityPreserving ≠ Strong`)**:
`dualNumberShearLinearEquiv.toLinearMap : ℂ × ℂ →ₗ[ℂ] TrivSqZeroExt ℂ ℂ` is a bijective
`ℂ`-linear map between complete normed `ℂ`-algebras sending `1 ↦ 1` and every unit to a unit,
yet it fails `IsStrongInvertibilityPreserving` (at `(1, 2)`) and fails `φ (a ^ 2) = φ a ^ 2`. -/
theorem exists_bijective_unitPreserving_not_isStrongInvertibilityPreserving :
    let φ : (ℂ × ℂ) →ₗ[ℂ] TrivSqZeroExt ℂ ℂ := dualNumberShearLinearEquiv.toLinearMap
    Nontrivial (ℂ × ℂ) ∧
      CompleteSpace (ℂ × ℂ) ∧
      Nontrivial (TrivSqZeroExt ℂ ℂ) ∧
      CompleteSpace (TrivSqZeroExt ℂ ℂ) ∧
      Function.Bijective φ ∧
      φ 1 = 1 ∧
      (∀ u : ℂ × ℂ, IsUnit u → IsUnit (φ u)) ∧
      ¬ IsStrongInvertibilityPreserving φ ∧
      ∃ a : ℂ × ℂ, φ (a ^ 2) ≠ φ a ^ 2 := by
  let φ : (ℂ × ℂ) →ₗ[ℂ] TrivSqZeroExt ℂ ℂ := dualNumberShearLinearEquiv.toLinearMap
  have h1 : φ 1 = 1 := by ext <;> simp [φ]
  have hunit : ∀ u : ℂ × ℂ, IsUnit u → IsUnit (φ u) := fun u hu ↦ by
    have hz : u.1 ≠ 0 := isUnit_iff_ne_zero.mp (Prod.isUnit_iff.mp hu).1
    let d : ℂ := u.2 - u.1
    let inv : TrivSqZeroExt ℂ ℂ :=
      TrivSqZeroExt.inl u.1⁻¹ + TrivSqZeroExt.inr (-(u.1⁻¹ * d * u.1⁻¹))
    have hmul : (TrivSqZeroExt.inl u.1 + TrivSqZeroExt.inr d) * inv = 1 := by
      rw [add_mul, mul_add, mul_add, TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inl_mul_inr,
        TrivSqZeroExt.inr_mul_inl, TrivSqZeroExt.inr_mul_inr, add_zero, mul_inv_cancel₀ hz,
        TrivSqZeroExt.inl_one, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, add_assoc, ← TrivSqZeroExt.inr_add]
      have hzero : u.1 * -(u.1⁻¹ * d * u.1⁻¹) + d * u.1⁻¹ = 0 := by
        rw [mul_neg, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hz, one_mul, neg_add_cancel]
      rw [hzero, TrivSqZeroExt.inr_zero, add_zero]
    have hφu : φ u = TrivSqZeroExt.inl u.1 + TrivSqZeroExt.inr d := rfl
    exact ⟨⟨φ u, inv, hφu ▸ hmul, mul_comm inv (φ u) ▸ hφu ▸ hmul⟩, rfl⟩
  have hnstrong : ¬ IsStrongInvertibilityPreserving φ := fun hs ↦ by
    let u : (ℂ × ℂ)ˣ :=
      ⟨(1, 2), (1, 2⁻¹), by ext <;> norm_num, by ext <;> norm_num⟩
    have hprod := congrArg TrivSqZeroExt.snd (hs.mul_map_units_inv u)
    have hL : (φ (u : ℂ × ℂ) * φ (↑u⁻¹ : ℂ × ℂ)).snd = (2 : ℂ)⁻¹ := by
      have h1u : φ (u : ℂ × ℂ) = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1 := by
        ext
        · simp [φ, u]
        · simp [φ, u]; norm_num
      have h2u : φ (↑u⁻¹ : ℂ × ℂ) = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (2⁻¹ - 1) := rfl
      rw [h1u, h2u]
      simp [add_mul, mul_add]
    rw [hL, TrivSqZeroExt.snd_one] at hprod
    norm_num at hprod
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    dualNumberShearLinearEquiv.bijective, h1, hunit, hnstrong, ((0 : ℂ), (1 : ℂ)), fun hsq ↦ ?_⟩
  have hsnd := congrArg TrivSqZeroExt.snd hsq
  have ha2 : ((0 : ℂ), (1 : ℂ)) ^ 2 = (0, 1) := by ext <;> norm_num
  rw [ha2] at hsnd
  have hlhs : (φ (0, 1)).snd = 1 := by simp [φ]
  have hrhs : (φ (0, 1) ^ 2).snd = 0 := by
    have h01 : φ (0, 1) = TrivSqZeroExt.inr (1 : ℂ) := by ext <;> simp [φ]
    rw [h01, sq, TrivSqZeroExt.inr_mul_inr, TrivSqZeroExt.snd_zero]
  rw [hlhs, hrhs] at hsnd
  exact one_ne_zero hsnd

end DualNumbersSharpness

section CompletenessSharpness

/-- The coordinate inclusion `t ↦ (t : ℂ)` on `[0, 1]`, as an element of
`C(Set.Icc (0 : ℝ) 1, ℂ)`. -/
def ContinuousMap.idIccComplex : C(Set.Icc (0 : ℝ) 1, ℂ) where
  toFun t := ((t : ℝ) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp continuous_subtypeVal

/-- Definitional formula for `ContinuousMap.idIccComplex`. -/
theorem ContinuousMap.idIccComplex_def (t : Set.Icc (0 : ℝ) 1) :
    ContinuousMap.idIccComplex t = ((t : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem ContinuousMap.idIccComplex_apply (t : Set.Icc (0 : ℝ) 1) :
    ContinuousMap.idIccComplex t = ((t : ℝ) : ℂ) := rfl

/-- The normed `ℂ`-subalgebra of polynomial functions inside `C(Set.Icc (0 : ℝ) 1, ℂ)`,
defined as the range of `Polynomial.aeval ContinuousMap.idIccComplex`. -/
noncomputable def polynomialContinuousSubalgebra : Subalgebra ℂ C(Set.Icc (0 : ℝ) 1, ℂ) :=
  (Polynomial.aeval ContinuousMap.idIccComplex).range

/-- Definitional equality for `polynomialContinuousSubalgebra`. -/
theorem polynomialContinuousSubalgebra_def :
    polynomialContinuousSubalgebra = (Polynomial.aeval ContinuousMap.idIccComplex).range := rfl

@[simp, grind =]
theorem mem_polynomialContinuousSubalgebra_iff {f : C(Set.Icc (0 : ℝ) 1, ℂ)} :
    f ∈ polynomialContinuousSubalgebra ↔
      ∃ p : Polynomial ℂ, Polynomial.aeval ContinuousMap.idIccComplex p = f :=
  Iff.rfl

/-- Evaluation of complex polynomials on `[0, 1]` is injective because a nonzero polynomial has
only finitely many complex roots. -/
theorem aeval_idIccComplex_injective :
    Function.Injective (Polynomial.aeval (R := ℂ) ContinuousMap.idIccComplex) := by
  refine (injective_iff_map_eq_zero
    (Polynomial.aeval (R := ℂ) ContinuousMap.idIccComplex).toAddMonoidHom).mpr fun p hp ↦ ?_
  have hroots : Set.range (fun t : Set.Icc (0 : ℝ) 1 ↦ ((t : ℝ) : ℂ)) ⊆
      {z : ℂ | p.IsRoot z} := by
    rintro z ⟨t, rfl⟩
    change p.eval ((t : ℝ) : ℂ) = 0
    have heval := congrArg (ContinuousMap.evalAlgHom ℂ ℂ t) hp
    change (ContinuousMap.evalAlgHom ℂ ℂ t)
      (Polynomial.aeval ContinuousMap.idIccComplex p) = 0 at heval
    rw [← Polynomial.aeval_algHom_apply] at heval
    simpa [Polynomial.coe_aeval_eq_eval] using heval
  have hinf_icc : Infinite (Set.Icc (0 : ℝ) 1) :=
    Set.infinite_coe_iff.mpr (Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1))
  have hinj : Function.Injective (fun t : Set.Icc (0 : ℝ) 1 ↦ ((t : ℝ) : ℂ)) :=
    Complex.ofReal_injective.comp Subtype.val_injective
  exact Polynomial.eq_zero_of_infinite_isRoot p
    ((Set.infinite_range_of_injective hinj).mono hroots)

/-- Canonical `ℂ`-algebra equivalence `Polynomial ℂ ≃ₐ[ℂ] polynomialContinuousSubalgebra`. -/
noncomputable def polynomialContinuousSubalgebraAlgEquiv :
    Polynomial ℂ ≃ₐ[ℂ] polynomialContinuousSubalgebra :=
  AlgEquiv.ofInjective (Polynomial.aeval ContinuousMap.idIccComplex)
    aeval_idIccComplex_injective

@[simp, grind =]
theorem polynomialContinuousSubalgebraAlgEquiv_apply (p : Polynomial ℂ) :
    (polynomialContinuousSubalgebraAlgEquiv p : C(Set.Icc (0 : ℝ) 1, ℂ)) =
      Polynomial.aeval ContinuousMap.idIccComplex p := rfl

@[simp, grind =]
theorem polynomialContinuousSubalgebraAlgEquiv_symm_apply (p : Polynomial ℂ) :
    polynomialContinuousSubalgebraAlgEquiv.symm
        (⟨Polynomial.aeval ContinuousMap.idIccComplex p, ⟨p, rfl⟩⟩) = p :=
  polynomialContinuousSubalgebraAlgEquiv.symm_apply_apply p

/-- `polynomialContinuousSubalgebra` is not complete: the geometric partial sums
`∑ k < n, (t / 2) ^ k` form a Cauchy sequence converging in `C([0, 1], ℂ)` to `(1 - t / 2)⁻¹`,
which cannot represent any polynomial because `1 - X / 2` is not a unit in `ℂ[X]`. -/
theorem polynomialContinuousSubalgebra_not_completeSpace :
    ¬ CompleteSpace polynomialContinuousSubalgebra := by
  intro hcomp
  let r : C(Set.Icc (0 : ℝ) 1, ℂ) := (2 : ℂ)⁻¹ • ContinuousMap.idIccComplex
  have hr_norm : ‖r‖ ≤ (1 / 2 : ℝ) := by
    refine (ContinuousMap.norm_le _ (by norm_num)).mpr fun t ↦ ?_
    have ht0 : 0 ≤ t.val := t.property.1
    have ht1 : t.val ≤ 1 := t.property.2
    simp only [r, smul_apply, ContinuousMap.idIccComplex_apply, smul_eq_mul,
      norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg ht0]
    linarith
  have hne : ∀ t : Set.Icc (0 : ℝ) 1, (1 - (t : ℂ) / 2) ≠ 0 := fun t h0 ↦ by
    have hre := congrArg Complex.re h0
    have ht1 : t.val ≤ 1 := t.property.2
    simp at hre
    linarith
  let g : C(Set.Icc (0 : ℝ) 1, ℂ) :=
    ⟨fun t ↦ (1 - ((t : ℝ) : ℂ) / 2)⁻¹, Continuous.inv₀ (by fun_prop) hne⟩
  have hgr : g * (1 - r) = 1 := by
    ext t
    have ht : 1 - ((t : ℝ) : ℂ) / 2 ≠ 0 := hne t
    simp only [g, r, mul_apply, ContinuousMap.coe_mk, sub_apply,
      one_apply, smul_apply, ContinuousMap.idIccComplex_apply,
      smul_eq_mul, div_eq_mul_inv, mul_comm (2 : ℂ)⁻¹]
    exact inv_mul_cancel₀ ht
  let rSub : polynomialContinuousSubalgebra :=
    polynomialContinuousSubalgebraAlgEquiv (Polynomial.C (2 : ℂ)⁻¹ * Polynomial.X)
  have hrSub_val : (rSub : C(Set.Icc (0 : ℝ) 1, ℂ)) = r := by
    simp [rSub, r, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one]
  let s : ℕ → polynomialContinuousSubalgebra := fun n ↦ ∑ k ∈ Finset.range n, rSub ^ k
  have hgeom : ∀ n : ℕ, (s n : C(Set.Icc (0 : ℝ) 1, ℂ)) - g = -(g * r ^ n) := fun n ↦ by
    have hsval : (s n : C(Set.Icc (0 : ℝ) 1, ℂ)) = ∑ k ∈ Finset.range n, r ^ k := by
      simp [s, hrSub_val]
    rw [hsval]
    have hmul : (1 - r) * (∑ k ∈ Finset.range n, r ^ k) = 1 - r ^ n := by
      rw [← neg_sub r 1, neg_mul (r - 1), mul_geom_sum r n, neg_sub]
    calc
      (∑ k ∈ Finset.range n, r ^ k) - g
          = g * ((1 - r) * ∑ k ∈ Finset.range n, r ^ k) - g * 1 := by
            rw [← mul_assoc, hgr, one_mul, mul_one]
      _ = g * (1 - r ^ n) - g * 1 := by rw [hmul]
      _ = -(g * r ^ n) := by rw [mul_sub, mul_one]; abel
  have htend : Filter.Tendsto (fun n ↦ (s n : C(Set.Icc (0 : ℝ) 1, ℂ))) Filter.atTop (𝓝 g) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (f := fun n ↦ ‖(s n : C(Set.Icc (0 : ℝ) 1, ℂ)) - g‖)
      (g := fun n ↦ ‖g‖ * (1 / 2 : ℝ) ^ n) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · rw [hgeom n, norm_neg]
      calc
        ‖g * r ^ n‖ ≤ ‖g‖ * ‖r ^ n‖ := norm_mul_le g (r ^ n)
        _ ≤ ‖g‖ * ‖r‖ ^ n := by gcongr; exact norm_pow_le r n
        _ ≤ ‖g‖ * (1 / 2 : ℝ) ^ n := by gcongr
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul ‖g‖
  have hcauchy : CauchySeq s :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp htend.cauchySeq ε hε
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hLg : (L : C(Set.Icc (0 : ℝ) 1, ℂ)) = g :=
    tendsto_nhds_unique (continuous_subtypeVal.continuousAt.tendsto.comp hL) htend
  have h1L : (1 - rSub) * L = 1 := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_one, hrSub_val, hLg]
    rw [mul_comm] at hgr
    exact hgr
  have hunit : IsUnit ((1 : Polynomial ℂ) - Polynomial.C (2 : ℂ)⁻¹ * Polynomial.X) := by
    have hmap := congrArg polynomialContinuousSubalgebraAlgEquiv.symm h1L
    rw [map_mul polynomialContinuousSubalgebraAlgEquiv.symm,
      map_sub polynomialContinuousSubalgebraAlgEquiv.symm,
      map_one polynomialContinuousSubalgebraAlgEquiv.symm] at hmap
    have hr_symm : polynomialContinuousSubalgebraAlgEquiv.symm rSub =
        Polynomial.C (2 : ℂ)⁻¹ * Polynomial.X :=
      polynomialContinuousSubalgebraAlgEquiv.symm_apply_apply _
    rw [hr_symm] at hmap
    exact isUnit_iff_exists_inv.mpr ⟨_, hmap⟩
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hunit
  have hdeg := congrArg Polynomial.natDegree hc
  rw [Polynomial.natDegree_C] at hdeg
  have hdeg_rhs : ((1 : Polynomial ℂ) - Polynomial.C (2 : ℂ)⁻¹ * Polynomial.X).natDegree = 1 := by
    rw [sub_eq_add_neg, add_comm, ← neg_mul, ← Polynomial.C_neg, ← Polynomial.C_1,
      Polynomial.natDegree_linear (by norm_num)]
  omega

/-- **Sharpness of `[CompleteSpace A]`**: the incomplete normed `ℂ`-algebra
`polynomialContinuousSubalgebra` admits a bijective unital `ℂ`-linear strong invertibility
preserver `φ` (`φ 1 = 1`) that fails `φ (a ^ 2) = φ a ^ 2`. Thus completeness in
`LinearMap.map_sq_of_isStrongInvertibilityPreserving` cannot be omitted. -/
theorem exists_bijective_isStrongInvertibilityPreserving_not_map_sq_incomplete :
    Nontrivial polynomialContinuousSubalgebra ∧
      ¬ CompleteSpace polynomialContinuousSubalgebra ∧
      ∃ φ : polynomialContinuousSubalgebra →ₗ[ℂ] polynomialContinuousSubalgebra,
        Function.Bijective φ ∧ φ 1 = 1 ∧ IsStrongInvertibilityPreserving φ ∧
          ∃ a : polynomialContinuousSubalgebra, φ (a ^ 2) ≠ φ a ^ 2 := by
  let e : Polynomial ℂ ≃ₐ[ℂ] polynomialContinuousSubalgebra :=
    polynomialContinuousSubalgebraAlgEquiv
  let b := Polynomial.basisMonomials ℂ
  let ψPoly : Polynomial ℂ ≃ₗ[ℂ] Polynomial ℂ := b.equiv b (Equiv.swap 1 2)
  let ψ : polynomialContinuousSubalgebra ≃ₗ[ℂ] polynomialContinuousSubalgebra :=
    e.symm.toLinearEquiv.trans (ψPoly.trans e.toLinearEquiv)
  let φ : polynomialContinuousSubalgebra →ₗ[ℂ] polynomialContinuousSubalgebra := ψ.toLinearMap
  have hb0 : b 0 = 1 := by simp [b]
  have hb1 : b 1 = Polynomial.X := by
    rw [Polynomial.coe_basisMonomials]; simpa using (Polynomial.X_pow_eq_monomial (R := ℂ) 1).symm
  have hb2 : b 2 = Polynomial.X ^ 2 := by
    rw [Polynomial.coe_basisMonomials, Polynomial.X_pow_eq_monomial]
  have hψ1 : ψPoly 1 = 1 := by
    rw [← hb0]; simp [ψPoly, Equiv.swap_apply_of_ne_of_ne]
  have hψX : ψPoly Polynomial.X = Polynomial.X ^ 2 := by
    rw [← hb2, ← hb1]; simp [ψPoly, Equiv.swap_apply_left]
  have hψX2 : ψPoly (Polynomial.X ^ 2) = Polynomial.X := by
    rw [← hb2, ← hb1]; simp [ψPoly, Equiv.swap_apply_right]
  have h1 : φ 1 = 1 := by
    simp [φ, ψ, map_one, hψ1]
  have hinv : IsStrongInvertibilityPreserving φ := fun u ↦ by
    let up : (Polynomial ℂ)ˣ := u.map e.symm.toMonoidHom
    obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp (up.isUnit)
    obtain ⟨d, _, hd⟩ := Polynomial.isUnit_iff.mp (up⁻¹.isUnit)
    have hcd : c * d = 1 ∧ d * c = 1 := by
      have hmul := up.mul_inv
      have hinv := up.inv_mul
      rw [← hc, ← hd] at hmul hinv
      exact ⟨by simpa using congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) hmul,
        by simpa using congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) hinv⟩
    have hu_eq : (u : polynomialContinuousSubalgebra) =
        c • (1 : polynomialContinuousSubalgebra) := by
      apply e.symm.injective
      rw [map_smul, map_one, ← Algebra.algebraMap_eq_smul_one, Polynomial.algebraMap_eq]
      exact hc.symm
    have hiu_eq : (↑u⁻¹ : polynomialContinuousSubalgebra) =
        d • (1 : polynomialContinuousSubalgebra) := by
      apply e.symm.injective
      rw [map_smul, map_one, ← Algebra.algebraMap_eq_smul_one, Polynomial.algebraMap_eq]
      exact hd.symm
    rw [hu_eq, hiu_eq, map_smul, map_smul, h1]
    simp only [Algebra.smul_mul_assoc, one_mul, smul_smul, hcd.1, hcd.2, one_smul]
    exact ⟨trivial, trivial⟩
  have hnt : Nontrivial polynomialContinuousSubalgebra := e.symm.nontrivial
  refine ⟨hnt, polynomialContinuousSubalgebra_not_completeSpace, φ, ψ.bijective, h1, hinv,
    e Polynomial.X, fun hsq ↦ ?_⟩
  have hL : φ ((e Polynomial.X) ^ 2) = e Polynomial.X := by
    change e (ψPoly (e.symm ((e Polynomial.X) ^ 2))) = e Polynomial.X
    rw [map_pow, e.symm_apply_apply, hψX2]
  have hR : φ (e Polynomial.X) = (e Polynomial.X) ^ 2 := by
    change e (ψPoly (e.symm (e Polynomial.X))) = (e Polynomial.X) ^ 2
    rw [e.symm_apply_apply, hψX, map_pow]
  rw [hL, hR] at hsq
  have hpoly := congrArg e.symm hsq
  rw [e.symm_apply_apply, map_pow, map_pow, e.symm_apply_apply, ← pow_mul] at hpoly
  have hdeg := congrArg Polynomial.natDegree hpoly
  simp at hdeg

end CompletenessSharpness

end Witnesses
