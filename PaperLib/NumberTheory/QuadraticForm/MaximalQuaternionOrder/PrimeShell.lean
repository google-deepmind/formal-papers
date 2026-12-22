/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.QuadraticForm.MaximalQuaternionOrder.Eisenstein
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.FieldTheory.Finite.Basic

/-!
# Prime Norm-Shell Orbits and Counts in the Eisenstein Quaternion Order

This module establishes the left unit-orbit structure of prime right factors and the exact
cardinality of prime norm shells in the Eisenstein maximal quaternion order `EisensteinQuaternion`:
for every prime `p` and element `v : EisensteinQuaternion` with `p ∣ v.normSq` and
`¬ CoordDvd p v`, the elements `π ∈ normShell p` satisfying `CoordDvd p (v * star π)` form a single
left `normShell 1`-orbit and therefore number exactly `12`. Combining the `p = 2` dyadic shell count
with an explicit `ZMod p`-algebra isomorphism `ℍ[ZMod p,-1,-1,-1] ≃ M₂(ZMod p)` (for primes
`p ≠ 2, 3`) and a double-counting argument on nonzero singular elements yields the prime norm-shell
cardinality formula `(normShell p).card = 12 * (p + 1)` for every prime `p ≠ 3`.

## Main results

* `EisensteinQuaternion.exists_normShell_orbit_of_prime_dvd_normSq`: left `normShell 1`-orbit
  characterization of prime right factors `π ∈ normShell p` satisfying `CoordDvd p (v * star π)`
  when `p ∣ v.normSq` and `¬ CoordDvd p v`.
* `EisensteinQuaternion.card_normShell_filter_coordDvd_mul_star`: exact count `12` of elements
  `π ∈ normShell p` satisfying `CoordDvd p (v * star π)` for prime `p` with `p ∣ v.normSq` and
  `¬ CoordDvd p v`.
* `EisensteinQuaternion.card_normShell_of_prime_ne_three`: exact prime norm-shell cardinality
  `(normShell p).card = 12 * (p + 1)` for every prime `p ≠ 3`.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021,
  DOI `10.1007/978-3-030-56694-4`.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, DOI `10.1007/978-1-4757-6568-7`.
* H. Cohen, *A Course in Computational Algebraic Number Theory*, Graduate Texts in Mathematics 138,
  Springer, 1993, DOI `10.1007/978-3-662-02945-9`.
* Dandan Chen, Rong Chen, *Congruence modulo 4 for Andrews' integer partition with even parts
  below odd parts*, arXiv:2110.12682 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Quaternion

namespace EisensteinQuaternion

/-! ### Prime norm-shell orbits and counts in `EisensteinQuaternion` -/

private lemma eq_of_intCast_mul_eq {m : ℤ} (hm : m ≠ 0) {x y : EisensteinQuaternion}
    (h : (m : EisensteinQuaternion) * x = (m : EisensteinQuaternion) * y) : x = y := by
  ext
  · exact mul_left_cancel₀ hm (by
      simpa only [a_mul, a_intCast, b_intCast, c_intCast, d_intCast,
        zero_mul, sub_zero, add_zero] using congrArg a h)
  · exact mul_left_cancel₀ hm (by
      simpa only [b_mul, a_intCast, b_intCast, c_intCast, d_intCast,
        zero_mul, sub_zero, add_zero] using congrArg b h)
  · exact mul_left_cancel₀ hm (by
      simpa only [c_mul, a_intCast, b_intCast, c_intCast, d_intCast,
        zero_mul, sub_zero, add_zero] using congrArg c h)
  · exact mul_left_cancel₀ hm (by
      simpa only [d_mul, a_intCast, b_intCast, c_intCast, d_intCast,
        zero_mul, sub_zero, add_zero] using congrArg d h)

/-- Left `normShell 1`-orbit characterization of prime right factors: for prime `p` and `v` with
`p ∣ v.normSq` and `¬ CoordDvd p v`, there exists `π₀ ∈ normShell p` with `CoordDvd p (v * star π₀)`
such that the elements `π ∈ normShell p` satisfying `CoordDvd p (v * star π)` are precisely the
left unit multiples `u * π₀` for `u ∈ normShell 1`. -/
theorem exists_normShell_orbit_of_prime_dvd_normSq {p : ℕ} (hp : p.Prime)
    {v : EisensteinQuaternion} (hdvd : (p : ℤ) ∣ v.normSq) (hndvd : ¬ CoordDvd p v) :
    ∃ π₀ ∈ normShell p, CoordDvd p (v * star π₀) ∧
      ∀ π : EisensteinQuaternion,
        (π ∈ normShell p ∧ CoordDvd p (v * star π)) ↔ ∃ u ∈ normShell 1, π = u * π₀ := by
  -- Step 1: Extract a right GCD `π₀` of `v` and `p` with a left Bézout identity.
  obtain ⟨π₀, u₀, w₀, hbez, ⟨v', hv'⟩, ⟨p', hp'⟩⟩ :=
    exists_right_gcd_bezout v ((p : ℤ) : EisensteinQuaternion)
  have hnorm_p' : p'.normSq * π₀.normSq = (p : ℤ) ^ 2 := by
    have h := congrArg normSq hp'; rw [normSq_intCast, normSq_mul] at h; exact h.symm
  have hπ₀_pos : 0 < π₀.normSq := by
    by_contra hle
    have h0 : π₀ = 0 := normSq_eq_zero_iff.mp (by have := normSq_nonneg π₀; omega)
    rw [h0, mul_zero] at hp'
    have ha0 := congrArg a hp'; rw [a_intCast, a_zero] at ha0
    exact hp.ne_zero (Int.ofNat.inj ha0)
  -- Step 2: Rule out `π₀.normSq = 1` and `π₀.normSq = p ^ 2`, forcing `π₀.normSq = p`.
  have hπ₀_nat : π₀.normSq.toNat ∣ p ^ 2 := by
    refine ⟨p'.normSq.toNat, ?_⟩; have hp'_nn := normSq_nonneg p'
    zify; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hp'_nn]; linarith
  have hπ₀_eq_p : π₀.normSq = p := by
    rcases (Nat.dvd_prime_pow hp).mp hπ₀_nat with ⟨k, hk_le, hk_eq⟩
    have hk_int : π₀.normSq = (p : ℤ) ^ k := by
      have := Int.toNat_of_nonneg (le_of_lt hπ₀_pos)
      rw [hk_eq] at this; exact_mod_cast this.symm
    interval_cases k
    · exfalso; simp only [pow_zero] at hk_int
      have hcov : CoordDvd p (v * star v) := by
        rw [mul_star_self]; obtain ⟨m, hm⟩ := hdvd
        exact coordDvd_iff_exists_mul.mpr ⟨m, by ext <;> simp [hm]⟩
      have hbez_v : u₀ * (v * star v) + w₀ * (((p : ℤ) : EisensteinQuaternion) * star v) =
          π₀ * star v := by rw [← mul_assoc, ← mul_assoc, ← add_mul, hbez]
      have hdvd_rhs : CoordDvd p (π₀ * star v) := by
        rw [← hbez_v]
        exact (hcov.mul_left u₀).add
          ((coordDvd_iff_exists_mul.mpr ⟨1, by simp⟩).mul_right (star v) |>.mul_left w₀)
      have hdvd_star : CoordDvd p (star v) := by
        have h1 : star π₀ * (π₀ * star v) = star v := by
          rw [← mul_assoc, star_mul_self, hk_int, Int.cast_one, one_mul]
        rw [← h1]; exact hdvd_rhs.mul_left (star π₀)
      exact hndvd (by simpa using hdvd_star.star)
    · simpa using hk_int
    · exfalso
      have hp'_one : p'.normSq = 1 := by nlinarith
      have hπ₀_dvd : CoordDvd p π₀ := coordDvd_iff_exists_mul.mpr ⟨star p', by
        calc
          π₀ = (star p' * p') * π₀ := by rw [star_mul_self, hp'_one, Int.cast_one, one_mul]
          _ = star p' * (p' * π₀) := mul_assoc _ _ _
          _ = ((p : ℤ) : EisensteinQuaternion) * star p' := by rw [← hp', intCast_mul_comm]⟩
      rw [hv'] at hndvd; exact hndvd (hπ₀_dvd.mul_left v')
  have hmem_π₀ : π₀ ∈ normShell p := mem_normShell_iff.mpr hπ₀_eq_p
  have hdvd_π₀ : CoordDvd p (v * star π₀) := coordDvd_iff_exists_mul.mpr
    ⟨v', by rw [hv', mul_assoc, mul_star_self, hπ₀_eq_p, intCast_mul_comm]⟩
  -- Step 3: Characterize all `π ∈ normShell p` with `CoordDvd p (v * star π)` as `u * π₀`.
  refine ⟨π₀, hmem_π₀, hdvd_π₀, fun π ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hπ_mem, hπ_dvd⟩
    have hπ_norm : π.normSq = p := mem_normShell_iff.mp hπ_mem
    have hp_dvd_prod : CoordDvd p (π₀ * star π) := by
      have hprod : π₀ * star π =
          u₀ * (v * star π) + ((p : ℤ) : EisensteinQuaternion) * (w₀ * star π) := by
        rw [← hbez, add_mul, mul_assoc, ← intCast_mul_comm (p : ℤ) w₀, mul_assoc]
      rw [hprod]
      exact (hπ_dvd.mul_left u₀).add (coordDvd_iff_exists_mul.mpr ⟨w₀ * star π, rfl⟩)
    obtain ⟨u', hu'⟩ := coordDvd_iff_exists_mul.mp hp_dvd_prod
    have hu'_norm : u'.normSq = 1 := by
      have h := congrArg normSq hu'
      rw [normSq_mul, normSq_star, normSq_mul, normSq_intCast, hπ₀_eq_p, hπ_norm] at h
      have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
      nlinarith [hp_pos]
    refine ⟨star u', mem_normShell_iff.mpr (by rw [normSq_star, hu'_norm]; rfl), ?_⟩
    have hmul : ((p : ℤ) : EisensteinQuaternion) * π =
        ((p : ℤ) : EisensteinQuaternion) * (star u' * π₀) := by
      calc
        ((p : ℤ) : EisensteinQuaternion) * π
            = π * (star π₀ * π₀) := by rw [star_mul_self, hπ₀_eq_p, intCast_mul_comm]
        _ = star (π₀ * star π) * π₀ := by simp [mul_assoc]
        _ = star (((p : ℤ) : EisensteinQuaternion) * u') * π₀ := by rw [hu']
        _ = ((p : ℤ) : EisensteinQuaternion) * (star u' * π₀) := by
              rw [star_mul, show star ((p : ℤ) : EisensteinQuaternion) = (p : ℤ) by ext <;> simp,
                ← mul_assoc, intCast_mul_comm (p : ℤ) (star u'), mul_assoc]
    exact eq_of_intCast_mul_eq (Int.natCast_ne_zero.mpr hp.ne_zero) hmul
  · rintro ⟨u, hu_mem, rfl⟩
    have hu_norm : u.normSq = 1 := mem_normShell_iff.mp hu_mem
    refine ⟨mem_normShell_iff.mpr
      (by rw [normSq_mul, hu_norm, one_mul, mem_normShell_iff.mp hmem_π₀]), ?_⟩
    rw [star_mul, ← mul_assoc]; exact hdvd_π₀.mul_right (star u)

/-- For every prime `p` and `v : EisensteinQuaternion` with `p ∣ v.normSq` and `¬ CoordDvd p v`,
there are exactly `12` elements `π ∈ normShell p` satisfying `CoordDvd p (v * star π)`. -/
theorem card_normShell_filter_coordDvd_mul_star {p : ℕ} (hp : p.Prime)
    {v : EisensteinQuaternion} (hdvd : (p : ℤ) ∣ v.normSq) (hndvd : ¬ CoordDvd p v) :
    ((normShell p).filter fun π ↦ CoordDvd p (v * star π)).card = 12 := by
  obtain ⟨π₀, hπ₀_mem, _, horbit⟩ := exists_normShell_orbit_of_prime_dvd_normSq hp hdvd hndvd
  have hπ₀_ne : π₀ ≠ 0 := normSq_pos_iff.mp (by
    rw [mem_normShell_iff.mp hπ₀_mem]; exact Int.natCast_pos.mpr hp.pos)
  have heq : ((normShell p).filter fun π ↦ CoordDvd p (v * star π)) =
      (normShell 1).image (fun u ↦ u * π₀) := by
    ext π; simp only [Finset.mem_filter, Finset.mem_image, horbit]
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, h.symm⟩, fun ⟨u, hu, h⟩ ↦ ⟨u, hu, h.symm⟩⟩
  have hinj : Function.Injective (fun u : EisensteinQuaternion ↦ u * π₀) := by
    intro u₁ u₂ (h : u₁ * π₀ = u₂ * π₀)
    have hmul : ((π₀.normSq : EisensteinQuaternion) * (u₁ - u₂)) =
        ((π₀.normSq : EisensteinQuaternion) * 0) := by
      rw [mul_zero, intCast_mul_comm, ← mul_star_self, ← mul_assoc, sub_mul, h, sub_self, zero_mul]
    have h0 := eq_of_intCast_mul_eq (normSq_eq_zero_iff.not.mpr hπ₀_ne) hmul
    exact sub_eq_zero.mp h0
  rw [heq, Finset.card_image_of_injective _ hinj, card_normShell_one]

section PrimeShellCount

open Polynomial

private instance instFintypeQuaternionAlgebraZMod {p : ℕ} [Fact p.Prime] :
    Fintype ℍ[ZMod p,-1,-1,-1] :=
  Fintype.ofEquiv _ (QuaternionAlgebra.equivTuple (-1) (-1) (-1)).symm

private lemma zmod_two_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h; have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left (Fact.out : p.Prime).ne_one)

private lemma zmod_three_ne_zero {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  intro h; have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
  exact hp3 ((Nat.dvd_prime Nat.prime_three).mp hdvd |>.resolve_left (Fact.out : p.Prime).ne_one)

private lemma exists_sq_add_three_mul_sq_eq_neg_one {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) : ∃ s t : ZMod p, s ^ 2 + 3 * t ^ 2 = -1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n p]; exact hp2
  have h1 : degree (C (1 : ZMod p) * X ^ 2 + C (1 : ZMod p)) = 2 := by
    rw [degree_add_C (by rw [degree_C_mul_X_pow 2 one_ne_zero]; norm_num),
      degree_C_mul_X_pow 2 one_ne_zero]; rfl
  have h3 : degree (C (3 : ZMod p) * X ^ 2 + C (0 : ZMod p)) = 2 := by
    rw [degree_add_C (by rw [degree_C_mul_X_pow 2 (zmod_three_ne_zero hp3)]; norm_num),
      degree_C_mul_X_pow 2 (zmod_three_ne_zero hp3)]; rfl
  obtain ⟨s, t, hst⟩ := FiniteField.exists_root_sum_quadratic h1 h3
    (FiniteField.odd_card_of_char_ne_two hchar)
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, map_one, map_zero, eval_one,
    one_mul, add_zero] at hst
  exact ⟨s, t, by linear_combination hst⟩

private abbrev Mat2 (p : ℕ) := (ZMod p × ZMod p) × (ZMod p × ZMod p)

private def matMul {p : ℕ} (A B : Mat2 p) : Mat2 p :=
  ((A.1.1 * B.1.1 + A.1.2 * B.2.1, A.1.1 * B.1.2 + A.1.2 * B.2.2),
   (A.2.1 * B.1.1 + A.2.2 * B.2.1, A.2.1 * B.1.2 + A.2.2 * B.2.2))

private def matDet {p : ℕ} (A : Mat2 p) : ZMod p := A.1.1 * A.2.2 - A.1.2 * A.2.1

private def matAdj {p : ℕ} (A : Mat2 p) : Mat2 p := ((A.2.2, -A.1.2), (-A.2.1, A.1.1))

private def quatToMat2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) {s t : ZMod p}
    (hst : s ^ 2 + 3 * t ^ 2 = -1) : ℍ[ZMod p,-1,-1,-1] ≃ Mat2 p where
  toFun q :=
    ((q.re - q.imI / 2 + s * q.imJ - (s + 3 * t) * q.imK / 2,
      -3 * q.imI / 2 + 3 * t * q.imJ + 3 * (s - t) * q.imK / 2),
     (q.imI / 2 + t * q.imJ + (s - t) * q.imK / 2,
      q.re - q.imI / 2 - s * q.imJ + (s + 3 * t) * q.imK / 2))
  invFun M :=
    let q1 := M.2.1 - M.1.2 / 3
    let u := M.1.1 - M.2.2
    let v := M.2.1 + M.1.2 / 3
    ⟨(M.1.1 + M.2.2 + q1) / 2, q1, -((s - t) * u + (s + 3 * t) * v) / 2, t * u - s * v⟩
  left_inv q := by
    have h2 := zmod_two_ne_zero hp2; have h3 := zmod_three_ne_zero hp3
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> dsimp <;> field_simp
    · ring
    · ring
    · linear_combination -4 * q.imJ * hst
    · linear_combination -2 * q.imK * hst
  right_inv M := by
    have h2 := zmod_two_ne_zero hp2; have h3 := zmod_three_ne_zero hp3
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp <;> field_simp
    · linear_combination -3 * (M.1.1 - M.2.2) * hst
    · linear_combination -(3 * M.2.1 + M.1.2) * hst
    · linear_combination -(3 * M.2.1 + M.1.2) * hst
    · linear_combination 3 * (M.1.1 - M.2.2) * hst

private lemma quatToMat2_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) {s t : ZMod p}
    (hst : s ^ 2 + 3 * t ^ 2 = -1) : quatToMat2 hp2 hp3 hst 0 = ((0, 0), (0, 0)) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp [quatToMat2]

private lemma quatToMat2_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) {s t : ZMod p}
    (hst : s ^ 2 + 3 * t ^ 2 = -1) (x y : ℍ[ZMod p,-1,-1,-1]) :
    quatToMat2 hp2 hp3 hst (x * y) =
      matMul (quatToMat2 hp2 hp3 hst x) (quatToMat2 hp2 hp3 hst y) := by
  have h2 := zmod_two_ne_zero hp2
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [quatToMat2, matMul, Equiv.coe_fn_mk, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;>
    field_simp
  · linear_combination -((2 * x.imJ - x.imK) * (2 * y.imJ - y.imK) + 3 * x.imK * y.imK) * hst
  · linear_combination -3 * ((2 * x.imJ - x.imK) * y.imK - x.imK * (2 * y.imJ - y.imK)) * hst
  · linear_combination ((2 * x.imJ - x.imK) * y.imK - x.imK * (2 * y.imJ - y.imK)) * hst
  · linear_combination -((2 * x.imJ - x.imK) * (2 * y.imJ - y.imK) + 3 * x.imK * y.imK) * hst

private lemma quatToMat2_star {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) {s t : ZMod p}
    (hst : s ^ 2 + 3 * t ^ 2 = -1) (x : ℍ[ZMod p,-1,-1,-1]) :
    quatToMat2 hp2 hp3 hst (star x) = matAdj (quatToMat2 hp2 hp3 hst x) := by
  have h2 := zmod_two_ne_zero hp2
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [quatToMat2, matAdj, Equiv.coe_fn_mk, QuaternionAlgebra.re_star,
      QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star] <;>
    field_simp <;> ring

private def normSqZMod {p : ℕ} (q : ℍ[ZMod p,-1,-1,-1]) : ZMod p :=
  q.re ^ 2 - q.re * q.imI + q.imI ^ 2 + q.imJ ^ 2 - q.imJ * q.imK + q.imK ^ 2

private lemma matDet_quatToMat2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) {s t : ZMod p}
    (hst : s ^ 2 + 3 * t ^ 2 = -1) (x : ℍ[ZMod p,-1,-1,-1]) :
    matDet (quatToMat2 hp2 hp3 hst x) = normSqZMod x := by
  have h2 := zmod_two_ne_zero hp2
  simp only [quatToMat2, matDet, normSqZMod, Equiv.coe_fn_mk]; field_simp
  linear_combination -((2 * x.imJ - x.imK) ^ 2 + 3 * x.imK ^ 2) * hst

private lemma card_mul_eq_zmod {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    (Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 * x.2 = c).card =
      if c = 0 then 2 * p - 1 else p - 1 := by
  have hpart := (Finset.card_filter_add_card_filter_not
    (s := (Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 * x.2 = c))
    (p := fun x : ZMod p × ZMod p ↦ x.1 = 0)).symm
  simp only [Finset.filter_filter] at hpart; rw [hpart]
  split_ifs with hc
  · subst hc
    have h0 : (Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 * x.2 = 0 ∧ x.1 = 0).card = p := by
      have heq : (Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 * x.2 = 0 ∧ x.1 = 0) =
          Finset.univ.image (fun y : ZMod p ↦ (0, y)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨_, hx⟩ ↦ ⟨y, hx.symm, rfl⟩, fun ⟨_, hx, _⟩ ↦ ⟨by rw [← hx, zero_mul], hx.symm⟩⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_univ, ZMod.card]
    have h1 : (Finset.univ.filter fun x : ZMod p × ZMod p ↦
        x.1 * x.2 = 0 ∧ ¬ x.1 = 0).card = p - 1 := by
      have heq : (Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 * x.2 = 0 ∧ ¬ x.1 = 0) =
          (Finset.univ.erase (0 : ZMod p)).image (fun x : ZMod p ↦ (x, 0)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_erase, Prod.mk.injEq, mul_eq_zero]
        constructor
        · rintro ⟨hxy, hx⟩; exact ⟨x, ⟨hx, trivial⟩, rfl, (hxy.resolve_left hx).symm⟩
        · rintro ⟨a, ⟨ha, _⟩, rfl, hy⟩; exact ⟨Or.inr hy.symm, ha⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [h0, h1]; have := (Fact.out : p.Prime).pos; omega
  · have h0 : (Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 * x.2 = c ∧ x.1 = 0) = ∅ := by
      ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]; rintro hxy rfl; rw [zero_mul] at hxy; exact hc hxy.symm
    have h1 : (Finset.univ.filter fun x : ZMod p × ZMod p ↦
        x.1 * x.2 = c ∧ ¬ x.1 = 0).card = p - 1 := by
      have heq : (Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 * x.2 = c ∧ ¬ x.1 = 0) =
          (Finset.univ.erase (0 : ZMod p)).image (fun x : ZMod p ↦ (x, x⁻¹ * c)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_erase, Prod.mk.injEq]
        constructor
        · rintro ⟨hxy, hx⟩; exact ⟨x, ⟨hx, trivial⟩, rfl, by rw [← hxy, inv_mul_cancel_left₀ hx]⟩
        · rintro ⟨a, ⟨ha, _⟩, rfl, rfl⟩; exact ⟨mul_inv_cancel_left₀ ha c, ha⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [h0, Finset.card_empty, zero_add, h1]

private lemma card_matDet_eq_zero {p : ℕ} [Fact p.Prime] :
    (Finset.univ.filter fun A : Mat2 p ↦ A ≠ ((0, 0), (0, 0)) ∧ matDet A = 0).card =
      (p + 1) * (p ^ 2 - 1) := by
  let swap : Mat2 p ≃ Mat2 p :=
    { toFun u := ((u.1.1, u.2.2), (u.1.2, u.2.1))
      invFun v := ((v.1.1, v.2.1), (v.2.2, v.1.2))
      left_inv _ := rfl
      right_inv _ := rfl }
  have hall : (Finset.univ.filter fun A : Mat2 p ↦ matDet A = 0).card = p ^ 3 + p ^ 2 - p := by
    have hswap : (Finset.univ.filter fun A : Mat2 p ↦ matDet A = 0).card =
        (Finset.univ.filter fun v : Mat2 p ↦ v.1.1 * v.1.2 = v.2.1 * v.2.2).card :=
      Finset.card_bij (fun u _ ↦ swap u)
        (fun u hu ↦ by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, swap,
          matDet, Equiv.coe_fn_mk, sub_eq_zero] using hu)
        (fun _ _ _ _ h ↦ swap.injective h)
        (fun v hv ↦ ⟨swap.symm v, by
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and, swap, matDet,
            Equiv.coe_fn_symm_mk, sub_eq_zero] using hv, swap.apply_symm_apply v⟩)
    rw [hswap]
    have hprod : (Finset.univ.filter fun v : Mat2 p ↦ v.1.1 * v.1.2 = v.2.1 * v.2.2) =
        Finset.univ.biUnion (fun x₂ : ZMod p × ZMod p ↦
          (Finset.univ.filter fun x₁ : ZMod p × ZMod p ↦ x₁.1 * x₁.2 = x₂.1 * x₂.2).image
            (fun x₁ ↦ (x₁, x₂))) := by
      ext ⟨x₁, x₂⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨x₂, ⟨x₁, h, rfl, rfl⟩⟩, fun ⟨_, ⟨_, h, rfl, rfl⟩⟩ ↦ h⟩
    rw [hprod, Finset.card_biUnion]
    · have hsum : (∑ x₂ : ZMod p × ZMod p,
          ((Finset.univ.filter fun x₁ : ZMod p × ZMod p ↦ x₁.1 * x₁.2 = x₂.1 * x₂.2).image
            (fun x₁ ↦ (x₁, x₂))).card) =
          ∑ x₂ : ZMod p × ZMod p, if x₂.1 * x₂.2 = 0 then 2 * p - 1 else p - 1 := by
        refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), card_mul_eq_zmod]
      rw [hsum, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have h0 := card_mul_eq_zmod (p := p) 0; simp only [↓reduceIte] at h0
      have hcompl : (Finset.univ.filter fun x : ZMod p × ZMod p ↦ ¬ x.1 * x.2 = 0).card =
          (p - 1) * (p - 1) := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (ZMod p × ZMod p))) (p := fun x ↦ x.1 * x.2 = 0)
        rw [h0, Finset.card_univ, Fintype.card_prod, ZMod.card] at htot
        have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
        have hsq : (p - 1) * (p - 1) + (2 * p - 1) = p * p := by
          zify [show 1 ≤ p by omega, show 1 ≤ 2 * p by omega]; ring
        omega
      rw [h0, hcompl]
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      zify [show 1 ≤ p by omega, show 1 ≤ 2 * p by omega, show p ≤ p ^ 3 + p ^ 2 by nlinarith]; ring
    · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨_, _, heq⟩
      exact hab (Prod.mk.inj heq).2.symm
  have herase : (Finset.univ.filter fun A : Mat2 p ↦ A ≠ ((0, 0), (0, 0)) ∧ matDet A = 0) =
      (Finset.univ.filter fun A : Mat2 p ↦ matDet A = 0).erase ((0, 0), (0, 0)) := by ext A; simp
  have hmem0 : (((0 : ZMod p), (0 : ZMod p)), ((0 : ZMod p), (0 : ZMod p))) ∈
      Finset.univ.filter (fun A : Mat2 p ↦ matDet A = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [matDet]⟩
  rw [herase, Finset.card_erase_of_mem hmem0, hall]
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hsub1 : 1 ≤ p ^ 2 := by nlinarith
  have hsub3 : p + 1 ≤ p ^ 3 + p ^ 2 := by nlinarith
  zify [hsub1, show p ≤ p ^ 3 + p ^ 2 by omega, show 1 ≤ p ^ 3 + p ^ 2 - p by omega]; ring

private lemma card_pair_linear_eq_zero {p : ℕ} [Fact p.Prime] {a b c d : ZMod p}
    (ha : a ≠ 0) (hdet : a * d - b * c = 0) :
    (Finset.univ.filter fun r : ZMod p × ZMod p ↦
      r.1 * a + r.2 * b = 0 ∧ r.1 * c + r.2 * d = 0).card = p := by
  have heq : (Finset.univ.filter fun r : ZMod p × ZMod p ↦
        r.1 * a + r.2 * b = 0 ∧ r.1 * c + r.2 * d = 0) =
      Finset.univ.image (fun y : ZMod p ↦ (-y * b / a, y)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    refine ⟨fun ⟨h1, _⟩ ↦ ⟨y, by field_simp; linear_combination -h1, rfl⟩, ?_⟩
    rintro ⟨t, rfl, rfl⟩
    exact ⟨by field_simp; ring, by field_simp; linear_combination t * hdet⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    Finset.card_univ, ZMod.card]

private lemma card_pair_linear_eq_zero_snd {p : ℕ} [Fact p.Prime] {a b c d : ZMod p}
    (hb : b ≠ 0) (hdet : a * d - b * c = 0) :
    (Finset.univ.filter fun r : ZMod p × ZMod p ↦
      r.1 * a + r.2 * b = 0 ∧ r.1 * c + r.2 * d = 0).card = p := by
  refine Eq.trans ?_
    (card_pair_linear_eq_zero hb (show b * c - a * d = 0 by linear_combination -hdet))
  refine Finset.card_bij (fun r _ ↦ (r.2, r.1))
    (fun ⟨_, _⟩ h ↦ by simpa [add_comm] using h)
    (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    (fun ⟨y, x⟩ h ↦ ⟨(x, y), by simpa [add_comm] using h, rfl⟩)

private lemma card_row_mul_zero {p : ℕ} [Fact p.Prime] {B : Mat2 p}
    (hB : B ≠ ((0, 0), (0, 0))) (hdet : matDet B = 0) :
    (Finset.univ.filter fun r : ZMod p × ZMod p ↦
      r.1 * B.1.1 + r.2 * B.2.1 = 0 ∧ r.1 * B.1.2 + r.2 * B.2.2 = 0).card = p := by
  have hentry : B.1.1 ≠ 0 ∨ B.1.2 ≠ 0 ∨ B.2.1 ≠ 0 ∨ B.2.2 ≠ 0 := by
    by_contra hall; push Not at hall
    exact hB (Prod.ext (Prod.ext hall.1 hall.2.1) (Prod.ext hall.2.2.1 hall.2.2.2))
  simp only [matDet] at hdet
  rcases hentry with h11 | h12 | h21 | h22
  · exact card_pair_linear_eq_zero h11 (by linear_combination hdet)
  · have heq : (Finset.univ.filter fun r : ZMod p × ZMod p ↦
        r.1 * B.1.1 + r.2 * B.2.1 = 0 ∧ r.1 * B.1.2 + r.2 * B.2.2 = 0) =
        Finset.univ.filter fun r : ZMod p × ZMod p ↦
          r.1 * B.1.2 + r.2 * B.2.2 = 0 ∧ r.1 * B.1.1 + r.2 * B.2.1 = 0 := by
      ext r; simp [and_comm]
    rw [heq]; exact card_pair_linear_eq_zero h12 (by linear_combination -hdet)
  · exact card_pair_linear_eq_zero_snd h21 (by linear_combination hdet)
  · have heq : (Finset.univ.filter fun r : ZMod p × ZMod p ↦
        r.1 * B.1.1 + r.2 * B.2.1 = 0 ∧ r.1 * B.1.2 + r.2 * B.2.2 = 0) =
        Finset.univ.filter fun r : ZMod p × ZMod p ↦
          r.1 * B.1.2 + r.2 * B.2.2 = 0 ∧ r.1 * B.1.1 + r.2 * B.2.1 = 0 := by
      ext r; simp [and_comm]
    rw [heq]; exact card_pair_linear_eq_zero_snd h22 (by linear_combination -hdet)

private lemma card_matMul_eq_zero {p : ℕ} [Fact p.Prime] {B : Mat2 p}
    (hB : B ≠ ((0, 0), (0, 0))) (hdet : matDet B = 0) :
    (Finset.univ.filter fun A : Mat2 p ↦ A ≠ ((0, 0), (0, 0)) ∧ matMul A B = ((0, 0), (0, 0))).card
      = p ^ 2 - 1 := by
  let R := Finset.univ.filter fun r : ZMod p × ZMod p ↦
    r.1 * B.1.1 + r.2 * B.2.1 = 0 ∧ r.1 * B.1.2 + r.2 * B.2.2 = 0
  have hprod : (Finset.univ.filter fun A : Mat2 p ↦ matMul A B = ((0, 0), (0, 0))) = R ×ˢ R := by
    ext ⟨r₁, r₂⟩; simp [R, matMul, Prod.ext_iff, and_assoc]
  have herase : (Finset.univ.filter fun A : Mat2 p ↦
      A ≠ ((0, 0), (0, 0)) ∧ matMul A B = ((0, 0), (0, 0))) =
      (R ×ˢ R).erase ((0, 0), (0, 0)) := by ext A; simp [← hprod]
  have h0 : (((0 : ZMod p), (0 : ZMod p)), ((0 : ZMod p), (0 : ZMod p))) ∈ R ×ˢ R := by simp [R]
  rw [herase, Finset.card_erase_of_mem h0, Finset.card_product, card_row_mul_zero hB hdet, sq]

private lemma eq_zero_of_matMul_eq_zero_of_matDet_ne_zero {p : ℕ} [Fact p.Prime] {A B : Mat2 p}
    (hdet : matDet A ≠ 0) (hAB : matMul A B = ((0, 0), (0, 0))) : B = ((0, 0), (0, 0)) := by
  have hinv : matMul (matAdj A) (matMul A B) = ((0, 0), (0, 0)) := by rw [hAB]; simp [matMul]
  have cancel_entry : ∀ {f : Mat2 p → ZMod p}
      (_ : f ((0, 0), (0, 0)) = 0)
      (_ : matDet A * f B = f (matMul (matAdj A) (matMul A B))), f B = 0 := fun hf0 hf ↦
    (mul_eq_zero.mp (hf.trans (by rw [hinv, hf0]))).resolve_left hdet
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · exact cancel_entry (f := fun M ↦ M.1.1) rfl (by dsimp [matMul, matAdj, matDet]; ring)
  · exact cancel_entry (f := fun M ↦ M.1.2) rfl (by dsimp [matMul, matAdj, matDet]; ring)
  · exact cancel_entry (f := fun M ↦ M.2.1) rfl (by dsimp [matMul, matAdj, matDet]; ring)
  · exact cancel_entry (f := fun M ↦ M.2.2) rfl (by dsimp [matMul, matAdj, matDet]; ring)

private def modPRingHom (p : ℕ) : EisensteinQuaternion →+* ℍ[ZMod p,-1,-1,-1] where
  toFun x := ⟨x.a, x.b, x.c, x.d⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

private lemma modPRingHom_star (p : ℕ) (x : EisensteinQuaternion) :
    modPRingHom p (star x) = star (modPRingHom p x) := by
  ext <;> simp [modPRingHom, sub_eq_add_neg]

private lemma modPRingHom_eq_zero_iff {p : ℕ} (x : EisensteinQuaternion) :
    modPRingHom p x = 0 ↔ CoordDvd p x := by
  rw [QuaternionAlgebra.ext_iff]; simp [modPRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma normSqZMod_modPRingHom (p : ℕ) (x : EisensteinQuaternion) :
    normSqZMod (modPRingHom p x) = (x.normSq : ZMod p) := by
  simp [normSqZMod, modPRingHom, normSq_def]

private def zmodLift (p : ℕ) (q : ℍ[ZMod p,-1,-1,-1]) : EisensteinQuaternion :=
  ⟨q.re.val, q.imI.val, q.imJ.val, q.imK.val⟩

private lemma modPRingHom_zmodLift {p : ℕ} [NeZero p] (q : ℍ[ZMod p,-1,-1,-1]) :
    modPRingHom p (zmodLift p q) = q := by ext <;> simp [modPRingHom, zmodLift]

/-- Prime norm-shell cardinality in `EisensteinQuaternion`: for every prime `p ≠ 3`,
`(normShell p).card = 12 * (p + 1)`. -/
theorem card_normShell_of_prime_ne_three {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    (normShell p).card = 12 * (p + 1) := by
  by_cases hp2 : p = 2
  · subst hp2; exact card_normShell_two
  · -- Step 1: Split `ℍ[ZMod p,-1,-1,-1] ≃ M₂(ZMod p)` using `s^2 + 3 t^2 = -1`.
    have _ : Fact p.Prime := ⟨hp⟩
    have _ : NeZero p := ⟨hp.ne_zero⟩
    let _ : DecidableEq ℍ[ZMod p,-1,-1,-1] :=
      (QuaternionAlgebra.equivTuple (-1) (-1) (-1)).decidableEq
    obtain ⟨s, t, hst⟩ := exists_sq_add_three_mul_sq_eq_neg_one (p := p) hp2 hp3
    let φ := quatToMat2 hp2 hp3 hst
    let V : Finset ℍ[ZMod p,-1,-1,-1] := Finset.univ.filter fun q ↦ q ≠ 0 ∧ normSqZMod q = 0
    have hφ0 : ∀ q, q = 0 ↔ φ q = ((0, 0), (0, 0)) := fun q ↦
      ⟨fun h ↦ h ▸ quatToMat2_zero hp2 hp3 hst,
       fun h ↦ φ.injective (h.trans (quatToMat2_zero hp2 hp3 hst).symm)⟩
    -- Step 2: Count nonzero zero-norm elements `V` in `ℍ[ZMod p,-1,-1,-1]` via `M₂(ZMod p)`.
    have hV_card : V.card = (p + 1) * (p ^ 2 - 1) := by
      rw [← card_matDet_eq_zero (p := p)]
      exact Finset.card_bij (fun q _ ↦ φ q)
        (fun q hq ↦ by
          obtain ⟨_, hq0, hqn⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hφ0 q).not.mp hq0,
            (matDet_quatToMat2 hp2 hp3 hst q).trans hqn⟩)
        (fun _ _ _ _ h ↦ φ.injective h)
        (fun A hA ↦ ⟨φ.symm A, by
          obtain ⟨_, hA0, hAd⟩ := Finset.mem_filter.mp hA
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [ne_eq, hφ0, φ.apply_symm_apply]; exact hA0
          · rw [← matDet_quatToMat2 hp2 hp3 hst, φ.apply_symm_apply]; exact hAd,
          φ.apply_symm_apply A⟩)
    -- Step 3: Double-count pairs `(q, π) ∈ V × normShell p` with `q * star (modPRingHom p π) = 0`.
    have hdouble :
        (∑ q ∈ V, ((normShell p).filter fun π ↦ q * star (modPRingHom p π) = 0).card) =
        ∑ π ∈ normShell p, (V.filter fun q ↦ q * star (modPRingHom p π) = 0).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    -- Step 4: Count the `12` prime right factors of each `q ∈ V`.
    have hlhs :
        (∑ q ∈ V, ((normShell p).filter fun π ↦ q * star (modPRingHom p π) = 0).card) =
        V.card * 12 := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      obtain ⟨_, hq0, hqnorm⟩ := Finset.mem_filter.mp hq
      set v := zmodLift p q
      have hv_mod : modPRingHom p v = q := modPRingHom_zmodLift q
      have hv_ndvd : ¬ CoordDvd p v := by rw [← modPRingHom_eq_zero_iff, hv_mod]; exact hq0
      have hv_dvd : (p : ℤ) ∣ v.normSq := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← normSqZMod_modPRingHom, hv_mod, hqnorm]
      have hfilt : ((normShell p).filter fun π ↦ q * star (modPRingHom p π) = 0) =
          (normShell p).filter (fun π ↦ CoordDvd p (v * star π)) := by
        ext π
        simp only [Finset.mem_filter, ← modPRingHom_eq_zero_iff, map_mul, modPRingHom_star, hv_mod]
      rw [hfilt, card_normShell_filter_coordDvd_mul_star hp hv_dvd hv_ndvd]
    -- Step 5: Each `π ∈ normShell p` annihilates `p ^ 2 - 1` elements `q ∈ V` on the right.
    have hrhs :
        (∑ π ∈ normShell p, (V.filter fun q ↦ q * star (modPRingHom p π) = 0).card) =
        (normShell p).card * (p ^ 2 - 1) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun π hπ ↦ ?_
      have hπ_norm : π.normSq = p := mem_normShell_iff.mp hπ
      set x := modPRingHom p π
      have hx_ne : x ≠ 0 := by
        intro hx0
        obtain ⟨u, rfl⟩ := coordDvd_iff_exists_mul.mp ((modPRingHom_eq_zero_iff π).mp hx0)
        rw [normSq_mul, normSq_intCast] at hπ_norm
        have hp_ge2 := hp.two_le; have hu_nn := normSq_nonneg u
        by_cases hu0 : u.normSq = 0
        · rw [hu0, mul_zero] at hπ_norm; omega
        · have hu1 : 1 ≤ u.normSq := by omega
          nlinarith
      have hstar_ne : star x ≠ 0 := star_ne_zero.mpr hx_ne
      have hB_ne : φ (star x) ≠ ((0, 0), (0, 0)) := (hφ0 (star x)).not.mp hstar_ne
      have hB_det : matDet (φ (star x)) = 0 := by
        rw [quatToMat2_star hp2 hp3 hst]
        have h := normSqZMod_modPRingHom p π
        rw [hπ_norm] at h
        have hx_det : matDet (φ x) = 0 := by
          rw [matDet_quatToMat2 hp2 hp3 hst, h]; simp
        simp only [matDet, matAdj] at hx_det ⊢; linear_combination hx_det
      rw [← card_matMul_eq_zero hB_ne hB_det]
      refine Finset.card_bij (fun q _ ↦ φ q)
        (fun q hq ↦ ?_) (fun _ _ _ _ h ↦ φ.injective h)
        (fun A hA ↦ ⟨φ.symm A, ?_, φ.apply_symm_apply A⟩)
      · obtain ⟨hqV, hqx⟩ := Finset.mem_filter.mp hq
        have hq0 := (Finset.mem_filter.mp hqV).2.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hφ0 q).not.mp hq0, ?_⟩
        rw [← quatToMat2_mul hp2 hp3 hst, hqx]; exact quatToMat2_zero hp2 hp3 hst
      · obtain ⟨_, hA0, hAB⟩ := Finset.mem_filter.mp hA
        have hq0 : φ.symm A ≠ 0 := by rw [ne_eq, hφ0, φ.apply_symm_apply]; exact hA0
        have hqx : φ.symm A * star x = 0 := by
          rw [hφ0, quatToMat2_mul hp2 hp3 hst, φ.apply_symm_apply]; exact hAB
        have hqn : normSqZMod (φ.symm A) = 0 := by
          rw [← matDet_quatToMat2 hp2 hp3 hst, φ.apply_symm_apply]
          by_contra hdetA
          exact hB_ne (eq_zero_of_matMul_eq_zero_of_matDet_ne_zero hdetA hAB)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq0, hqn⟩, hqx⟩
    rw [hlhs, hrhs, hV_card] at hdouble
    have hp_ge2 : 2 ≤ p := hp.two_le
    have h4le : 4 ≤ p ^ 2 := by nlinarith
    have hpos : 0 < p ^ 2 - 1 := by omega
    exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)

end PrimeShellCount

end EisensteinQuaternion
