/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix

import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Adjugate Polynomial Identities for Companion Matrices

This module proves polynomial congruence identities linking the classical adjugate and determinant
of a polynomial evaluated at a Frobenius companion matrix `PaperLib.Matrix.companion` over an
arbitrary commutative ring `R`. All results are proved under standard Lean axioms.

Given a monic polynomial `p : R[X]` of degree `d + 1` and any `β : R[X]`, lifting the first column
of the classical adjugate `(Polynomial.aeval (companion (d + 1) p) β).adjugate` through the cyclic
vector `Pi.single 0 1` produces a polynomial `η : R[X]` of strictly smaller degree than `p` such
that `p ∣ β * η - Polynomial.C (Polynomial.aeval (companion (d + 1) p) β).det`.

## Main results

- `PaperLib.Matrix.charpoly_companion_natDegree`: for any monic polynomial `p : R[X]`, the
  characteristic polynomial of `companion p.natDegree p` equals `p`.
- `PaperLib.Matrix.exists_mul_sub_C_det_companion`: for a monic polynomial `p : R[X]` of degree
  `d + 1` and any `β : R[X]`, there exists `η : R[X]` with `η.degree < p.degree` such that
  `p ∣ β * η - Polynomial.C (Polynomial.aeval (companion (d + 1) p) β).det`.
- `PaperLib.Matrix.exists_mul_sub_C_det_companion_natDegree`: the corresponding statement indexed
  directly by `p.natDegree` whenever `1 ≤ p.natDegree`.

## References

- Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2012, DOI: 10.1017/cbo9781139020411.
- Serge Lang, *Algebra*, revised 3rd ed., Graduate Texts in Mathematics, vol. 211,
  Springer-Verlag, New York, 2002, DOI: 10.1007/978-1-4613-0041-0.
* Juemin Lin, Jianchun Wu, *Deciding whether a mapping torus is of full rank*, arXiv:2306.07602
  (2023) (source licensed under CC BY 4.0).

## Tags

companion matrix, adjugate, determinant, Cayley-Hamilton, polynomial division
-/

public section

open Polynomial Matrix

namespace PaperLib.Matrix

section CommRing

variable {R : Type*} [CommRing R]

/-- For any monic polynomial `p : R[X]` over a commutative ring `R`, the characteristic polynomial
of `companion p.natDegree p` equals `p`. -/
theorem charpoly_companion_natDegree {p : R[X]} (hp : p.Monic) :
    (companion p.natDegree p).charpoly = p :=
  charpoly_companion_of_coeff hp.leadingCoeff Polynomial.degree_le_natDegree

/-- Over any commutative ring `R`, given a monic polynomial `p : R[X]` with `p.degree = d + 1`
and any polynomial `β : R[X]`, there exists `η : R[X]` with `η.degree < p.degree` such that
`p ∣ β * η - Polynomial.C (Polynomial.aeval (companion (d + 1) p) β).det`. -/
theorem exists_mul_sub_C_det_companion {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) (β : R[X]) :
    ∃ η : R[X], η.degree < p.degree ∧
      p ∣ β * η - Polynomial.C (Polynomial.aeval (companion (d + 1) p) β).det := by
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) R := companion (d + 1) p
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) R := Polynomial.aeval A β
  let e₀ : Fin (d + 1) → R := Pi.single 0 1
  let v : Fin (d + 1) → R := B.adjugate *ᵥ e₀
  let η : R[X] := ∑ j : Fin (d + 1), Polynomial.C (v j) * Polynomial.X ^ j.val
  have hη_deg : η.degree < (d + 1 : ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sum_fin_C_mul_X_pow, dite_eq_right (Nat.not_lt.mpr hm)]
  have hη_eval : Polynomial.aeval A η *ᵥ e₀ = v := by
    ext i
    rw [aeval_companion_mulVec_single_zero_of_degree_lt p hη_deg i,
      coeff_sum_fin_C_mul_X_pow, dite_eq_left i.isLt]
  have hβη_eval : Polynomial.aeval A (β * η) *ᵥ e₀ = B.det • e₀ := by
    calc Polynomial.aeval A (β * η) *ᵥ e₀
        = (B * Polynomial.aeval A η) *ᵥ e₀ := by rw [map_mul]
      _ = B *ᵥ (Polynomial.aeval A η *ᵥ e₀) := by rw [mulVec_mulVec]
      _ = B *ᵥ (B.adjugate *ᵥ e₀) := by rw [hη_eval]
      _ = (B * B.adjugate) *ᵥ e₀ := by rw [← mulVec_mulVec]
      _ = (B.det • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) R)) *ᵥ e₀ := by
            rw [Matrix.mul_adjugate]
      _ = B.det • e₀ := by rw [smul_mulVec, one_mulVec]
  have hp_eval : Polynomial.aeval A p = 0 := by
    have hch := Matrix.aeval_self_charpoly A
    rwa [charpoly_companion hp hdeg] at hch
  have hrem_eval : Polynomial.aeval A ((β * η) %ₘ p) *ᵥ e₀ = B.det • e₀ := by
    have hdiv := congrArg (Polynomial.aeval A) (Polynomial.modByMonic_add_div (β * η) p)
    rw [map_add, map_mul, hp_eval, zero_mul, add_zero] at hdiv
    rw [hdiv, hβη_eval]
  have hC_eval : Polynomial.aeval A (Polynomial.C B.det) *ᵥ e₀ = B.det • e₀ := by
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
  have hrem_deg : ((β * η) %ₘ p).degree < (d + 1 : ℕ) := by
    nontriviality R
    exact hdeg ▸ Polynomial.degree_modByMonic_lt (β * η) hp
  have hC_deg : (Polynomial.C B.det).degree < (d + 1 : ℕ) :=
    Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (Nat.succ_pos d))
  have hrem_eq : (β * η) %ₘ p = Polynomial.C B.det := by
    ext m
    by_cases hm : m < d + 1
    · have h1 := aeval_companion_mulVec_single_zero_of_degree_lt p hrem_deg ⟨m, hm⟩
      have h2 := aeval_companion_mulVec_single_zero_of_degree_lt p hC_deg ⟨m, hm⟩
      rw [← h1, ← h2]
      exact congrFun (hrem_eval.trans hC_eval.symm) ⟨m, hm⟩
    · have hm_ge : (d + 1 : ℕ) ≤ m := Nat.not_lt.mp hm
      rw [Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_lt_of_le hrem_deg (WithBot.coe_le_coe.mpr hm_ge)),
          Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_lt_of_le hC_deg (WithBot.coe_le_coe.mpr hm_ge))]
  refine ⟨η, hdeg.symm ▸ hη_deg, ⟨(β * η) /ₘ p, ?_⟩⟩
  have hdiv := Polynomial.modByMonic_add_div (β * η) p
  rw [hrem_eq] at hdiv
  exact sub_eq_of_eq_add' hdiv.symm

/-- Over any commutative ring `R`, given a monic polynomial `p : R[X]` with `1 ≤ p.natDegree`
and any polynomial `β : R[X]`, there exists `η : R[X]` with `η.degree < p.degree` such that
`p ∣ β * η - Polynomial.C (Polynomial.aeval (companion p.natDegree p) β).det`. -/
theorem exists_mul_sub_C_det_companion_natDegree {p : R[X]} (hp : p.Monic)
    (hd : 1 ≤ p.natDegree) (β : R[X]) :
    ∃ η : R[X], η.degree < p.degree ∧
      p ∣ β * η - Polynomial.C (Polynomial.aeval (companion p.natDegree p) β).det := by
  obtain ⟨d, hd_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p.natDegree ≠ 0)
  have hdeg : p.degree = (d + 1 : ℕ) := by
    rw [p.degree_eq_natDegree (by intro h0; simp [h0] at hd), hd_eq]
  rw [hd_eq]
  exact exists_mul_sub_C_det_companion hp hdeg β

end CommRing

section Examples

example :
    ∃ η : ℤ[X], η.degree < (X ^ 2 + C (1 : ℤ)).degree ∧
      (X ^ 2 + C (1 : ℤ)) ∣
        (X + C (2 : ℤ)) * η -
          Polynomial.C
            (Polynomial.aeval (companion 2 (X ^ 2 + C (1 : ℤ))) (X + C (2 : ℤ))).det := by
  have hlt : (C (1 : ℤ)).degree < (X ^ 2 : ℤ[X]).degree :=
    Polynomial.degree_C_le.trans_lt (by rw [Polynomial.degree_X_pow]; decide)
  have hp : (X ^ 2 + C (1 : ℤ)).Monic := (Polynomial.monic_X_pow 2).add_of_left hlt
  have hdeg : (X ^ 2 + C (1 : ℤ)).degree = ((1 + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
  exact exists_mul_sub_C_det_companion hp hdeg (X + C 2)

end Examples

end PaperLib.Matrix
