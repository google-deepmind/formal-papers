/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.AlgebraicGeometry.Enumerative.QuantumKTheory.RatFuncPolarization
public import PaperLib.RingTheory.LaurentSeries.PolarDecomposition

import PaperLib.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# Cyclotomic Partial Fractions, Root-of-Unity Evaluations, and Shifted Pole Projections

Reusable cyclotomic partial-fraction and root-of-unity evaluation infrastructure on `K[X]`,
`RatFunc K`, and `LaurentSeries K`, proved under standard Lean axioms:

1. **Cyclotomic non-unit root products**: factorizations of `1 - X ^ r` and `∑_{j < r} X ^ j` over
   `IsPrimitiveRoot ζ r`, evaluation `∏_{1 ≤ k < r} (1 - ζ ^ k) = r`, and inverse-power evaluation.
2. **Root-of-unity power sums at `q = 1`**: closed forms for `∑_{1 ≤ k < r} (1 - ζ^k)⁻¹`,
   `∑_{1 ≤ k < r} ((1 - ζ^k)^2)⁻¹`, and `∑_{1 ≤ k < r} ζ^k / (1 - ζ^k)^2`.
3. **Partial fractions of `(1 - X ^ r)^{-m}` (`m = 1, 2, 3`) and multiple-cover kernels**:
   `PaperLib.RatFunc.quadraticMultipleCoverKernel`, `PaperLib.RatFunc.cubicMultipleCoverKernel`,
   and `PaperLib.RatFunc.reducedSubmodule K` membership.
4. **Shifted `(1 - X)` multiplication and `locAtOneHom` projections**: arbitrary-order pole-order
   reduction, `PaperLib.RatFunc.polarPlusProj`/`PaperLib.RatFunc.polarMinusProj` splitting, and
   `LaurentSeries.integralProj` constant-term extraction.

## Main definitions

- `PaperLib.RatFunc.quadraticMultipleCoverKernel`, `PaperLib.RatFunc.cubicMultipleCoverKernel`:
  quadratic and cubic universal multiple-cover kernels in `RatFunc K`.

## Main results

- `PaperLib.IsPrimitiveRoot.one_sub_X_pow_eq_prod`,
  `PaperLib.IsPrimitiveRoot.geom_sum_X_eq_prod_Ico`,
  `PaperLib.IsPrimitiveRoot.prod_Ico_one_sub_pow`,
  `PaperLib.IsPrimitiveRoot.prod_Ico_inv_one_sub_pow_pow`,
  `PaperLib.IsPrimitiveRoot.sum_Ico_inv_one_sub_pow`,
  `PaperLib.IsPrimitiveRoot.sum_Ico_inv_one_sub_pow_sq`,
  `PaperLib.IsPrimitiveRoot.sum_Ico_pow_div_one_sub_pow_sq`.
- `PaperLib.RatFunc.inv_one_sub_C_mul_X_pow_mem_reducedSubmodule`,
  `PaperLib.RatFunc.inv_one_sub_X_pow_pow_mem_reducedSubmodule`,
  `PaperLib.RatFunc.inv_one_sub_X_pow_eq_sum`,
  `PaperLib.RatFunc.inv_one_sub_X_pow_sq_eq_sum`,
  `PaperLib.RatFunc.inv_one_sub_X_pow_cube_eq_sum`,
  `PaperLib.RatFunc.quadraticMultipleCoverKernel_one`,
  `PaperLib.RatFunc.quadraticMultipleCoverKernel_mem_reducedSubmodule`,
  `PaperLib.RatFunc.quadraticMultipleCoverKernel_eq_sum`,
  `PaperLib.RatFunc.cubicMultipleCoverKernel_one`,
  `PaperLib.RatFunc.cubicMultipleCoverKernel_mem_reducedSubmodule`,
  `PaperLib.RatFunc.cubicMultipleCoverKernel_eq_sum`.
- `PaperLib.RatFunc.one_sub_X_mul_inv_one_sub_C_mul_X_pow`,
  `PaperLib.RatFunc.one_sub_X_mul_inv_one_sub_C_mul_X_pow_mem_reducedSubmodule`,
  `PaperLib.RatFunc.polarPlusProj_one_sub_X_mul_inv_one_sub_C_mul_X`,
  `PaperLib.RatFunc.polarMinusProj_one_sub_X_mul_inv_one_sub_C_mul_X`,
  `PaperLib.RatFunc.polarPlusProj_one_sub_X_mul_inv_one_sub_C_mul_X_pow`,
  `PaperLib.RatFunc.polarMinusProj_one_sub_X_mul_inv_one_sub_C_mul_X_pow`,
  `PaperLib.RatFunc.polarPlusProj_one_sub_X_mul_poleSum`,
  `PaperLib.RatFunc.polarMinusProj_one_sub_X_mul_poleSum`,
  `PaperLib.RatFunc.locAtOneHom_inv_one_sub_C_mul_X_pow_mem_lattice_zero`,
  `PaperLib.RatFunc.locAtOneHom_polarMinusProj_one_sub_X_mul_poleSum`,
  `PaperLib.RatFunc.one_sub_X_mul_poleSum_at_one`,
  `PaperLib.RatFunc.coeff_zero_integralProj_locAtOneHom_sum_poleSum`.

## References

- T. Coates and A. Givental (2007), *Quantum Riemann-Roch, Lefschetz and Serre*, Annals of
  Mathematics, DOI: 10.4007/annals.2007.165.15.
- A. Givental (2000), *On the WDVV equation in quantum K-theory*, Michigan Mathematical Journal,
  DOI: 10.1307/mmj/1030132720.
- Y.-P. Lee (2004), *Quantum K-theory, I: Foundations*, Duke Mathematical Journal,
  DOI: 10.1215/s0012-7094-04-12131-1.
- S. Lang (2002), *Algebra*, Springer, DOI: 10.1007/978-1-4613-0041-0.
- R. P. Stanley (1999), *Enumerative Combinatorics*, Cambridge University Press,
  DOI: 10.1017/cbo9780511609589.
* You-Cheng Chou, Y. -P. Lee, *Quantum K-invariants and Gopakumar-Vafa invariants II. Calabi-Yau
  threefolds at genus zero*, arXiv:2305.08480 (2023) (source licensed under CC BY 4.0).

## Tags

cyclotomic polynomials, roots of unity, partial fractions, rational functions, Laurent series,
quantum K-theory
-/

public section

open scoped LaurentSeries PowerSeries Polynomial

/-! ### Section 1: Cyclotomic non-unit root products and power-sum evaluations at `q = 1` -/

namespace PaperLib.IsPrimitiveRoot

section RootProducts

variable {K : Type*} [Field K] {r : ℕ} {ζ : K}

/-- Cyclotomic factorization `1 - X ^ r = ∏ k ∈ range r, (1 - C (ζ ^ k) * X)` in `K[X]`. -/
theorem one_sub_X_pow_eq_prod (hr : 1 ≤ r) (hζ : IsPrimitiveRoot ζ r) :
    (1 - Polynomial.X ^ r : K[X]) =
      ∏ k ∈ Finset.range r, (1 - Polynomial.C (ζ ^ k) * Polynomial.X) := by
  have : NeZero r := ⟨by omega⟩
  have hζP : IsPrimitiveRoot (Polynomial.C ζ : K[X]) r := hζ.map_of_injective Polynomial.C_injective
  refine (hζP.prod_one_sub_mul_pow_eq_one_sub_pow (Polynomial.X : K[X])).symm.trans
    (Finset.prod_congr rfl fun k _ ↦ by rw [← map_pow, mul_comm])

/-- Cyclotomic factorization `∑ j ∈ range r, X ^ j = ∏ k ∈ Ico 1 r, (1 - C (ζ ^ k) * X)`. -/
theorem geom_sum_X_eq_prod_Ico (hr : 1 ≤ r) (hζ : IsPrimitiveRoot ζ r) :
    (∑ j ∈ Finset.range r, (Polynomial.X : K[X]) ^ j) =
      ∏ k ∈ Finset.Ico 1 r, (1 - Polynomial.C (ζ ^ k) * Polynomial.X) := by
  have hrange : Finset.range r = insert 0 (Finset.Ico 1 r) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hprod := one_sub_X_pow_eq_prod hr hζ
  rw [hrange, Finset.prod_insert (by simp), pow_zero, map_one, one_mul] at hprod
  have hgeom : (1 - Polynomial.X : K[X]) * ∑ j ∈ Finset.range r, Polynomial.X ^ j =
      1 - Polynomial.X ^ r := by simpa [mul_comm] using mul_neg_geom_sum (Polynomial.X : K[X]) r
  have hne : (1 - Polynomial.X : K[X]) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (fun p : K[X] ↦ p.coeff 0) h0
  exact mul_left_cancel₀ hne (hgeom.trans hprod)

/-- Non-unit root product evaluation at `q = 1`: `∏ k ∈ Ico 1 r, (1 - ζ ^ k) = (r : K)`. -/
theorem prod_Ico_one_sub_pow (hr : 1 ≤ r) (hζ : IsPrimitiveRoot ζ r) :
    ∏ k ∈ Finset.Ico 1 r, (1 - ζ ^ k) = (r : K) := by
  simpa [Polynomial.eval_geom_sum, Polynomial.eval_prod] using
    (congrArg (Polynomial.eval 1) (geom_sum_X_eq_prod_Ico hr hζ)).symm

/-- Inverse-power root product: `(∏ k ∈ Ico 1 r, (1 - ζ ^ k)⁻¹) ^ n = ((r : K) ^ n)⁻¹`. -/
theorem prod_Ico_inv_one_sub_pow_pow (hr : 1 ≤ r) (hζ : IsPrimitiveRoot ζ r)
    (n : ℕ) : (∏ k ∈ Finset.Ico 1 r, (1 - ζ ^ k)⁻¹) ^ n = ((r : K) ^ n)⁻¹ := by
  rw [Finset.prod_inv_distrib, prod_Ico_one_sub_pow hr hζ, inv_pow]

end RootProducts

section RootPowerSums

variable {K : Type*} [Field K] [CharZero K] {r : ℕ} {ζ : K}

/-- First-order punctured root sum: `∑ k ∈ Ico 1 r, (1 - ζ ^ k)⁻¹ = ((r : K) - 1) / 2`. -/
theorem sum_Ico_inv_one_sub_pow (hr : 1 ≤ r) (hζ : IsPrimitiveRoot ζ r) :
    ∑ k ∈ Finset.Ico 1 r, (1 - ζ ^ k)⁻¹ = ((r : K) - 1) / 2 := by
  have : NeZero r := ⟨by omega⟩
  have h1 : ∀ k ∈ Finset.Ico 1 r, (1 - ζ ^ k)⁻¹ = -(ζ ^ k - 1)⁻¹ := fun k _ ↦ by
    rw [show 1 - ζ ^ k = -(ζ ^ k - 1) by ring, inv_neg]
  rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib,
    hζ.sum_Ico_inv_pow_sub_one (two_ne_zero : (2 : K) ≠ 0)]; ring

/-- Second-order punctured root sum:
`∑ k ∈ Ico 1 r, ((1 - ζ ^ k) ^ 2)⁻¹ = -(((r : K) - 1) * ((r : K) - 5)) / 12`. -/
theorem sum_Ico_inv_one_sub_pow_sq (hr : 1 ≤ r) (hζ : IsPrimitiveRoot ζ r) :
    ∑ k ∈ Finset.Ico 1 r, ((1 - ζ ^ k) ^ 2)⁻¹ = -(((r : K) - 1) * ((r : K) - 5)) / 12 := by
  have : NeZero r := ⟨by omega⟩
  have hsq : ∀ k ∈ Finset.Ico 1 r, ((1 - ζ ^ k) ^ 2)⁻¹ = ((ζ ^ k - 1) ^ 2)⁻¹ := fun k _ ↦ by
    rw [show (1 - ζ ^ k) ^ 2 = (ζ ^ k - 1) ^ 2 by ring]
  rw [Finset.sum_congr rfl hsq, eq_div_iff (by norm_num : (12 : K) ≠ 0), mul_comm]
  exact hζ.twelve_mul_sum_Ico_inv_pow_sub_one_sq

/-- Weighted second-order punctured root sum:
`∑ k ∈ Ico 1 r, ζ ^ k / (1 - ζ ^ k) ^ 2 = -(((r : K) ^ 2 - 1) / 12)`. -/
theorem sum_Ico_pow_div_one_sub_pow_sq (hr : 1 ≤ r) (hζ : IsPrimitiveRoot ζ r) :
    ∑ k ∈ Finset.Ico 1 r, ζ ^ k / (1 - ζ ^ k) ^ 2 = -(((r : K) ^ 2 - 1) / 12) := by
  have : NeZero r := ⟨by omega⟩
  have hsq : ∀ k ∈ Finset.Ico 1 r, ζ ^ k / (1 - ζ ^ k) ^ 2 = ζ ^ k / (ζ ^ k - 1) ^ 2 :=
    fun k _ ↦ by rw [show (1 - ζ ^ k) ^ 2 = (ζ ^ k - 1) ^ 2 by ring]
  rw [Finset.sum_congr rfl hsq, ← neg_div, eq_div_iff (by norm_num : (12 : K) ≠ 0), mul_comm]
  simpa [neg_sub] using hζ.twelve_mul_sum_Ico_pow_div_pow_sub_one_sq

end RootPowerSums

end PaperLib.IsPrimitiveRoot

/-! ### Section 2: Exact partial-fraction expansions of `(1 - X ^ r)^{-m}` (`m = 1, 2, 3`) -/

namespace PaperLib.RatFunc

open _root_.RatFunc

section ReducedMembership

variable {K : Type*} [Field K]

/-- For `m ≥ 1` and nonzero `ξ : K`, `((1 - C ξ * X) ^ m)⁻¹` lies in `reducedSubmodule K`. -/
theorem inv_one_sub_C_mul_X_pow_mem_reducedSubmodule {ξ : K} (hξ : ξ ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    (((1 - C ξ * X) ^ m)⁻¹ : RatFunc K) ∈ reducedSubmodule K := by
  rw [mem_reducedSubmodule_iff_exists_div]
  set q : K[X] := (1 - Polynomial.C ξ * Polynomial.X) ^ m
  have hq0 : q.coeff 0 ≠ 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; simp [q]
  have hlin_deg : (1 - Polynomial.C ξ * Polynomial.X : K[X]).natDegree = 1 := by
    rw [show (1 - Polynomial.C ξ * Polynomial.X : K[X]) =
      -(Polynomial.C ξ * Polynomial.X - Polynomial.C 1) by simp [map_one],
      Polynomial.natDegree_neg, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X ξ hξ
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X ξ hξ]; exact Nat.zero_lt_one
  refine ⟨1, q, hq0, ?_, by simp [q, algebraMap_C, algebraMap_X]⟩
  rw [Polynomial.natDegree_one, Polynomial.natDegree_pow, hlin_deg, mul_one]; exact hm

/-- For `1 ≤ r` and `1 ≤ m`, `((1 - X ^ r) ^ m)⁻¹` lies in `reducedSubmodule K`. -/
theorem inv_one_sub_X_pow_pow_mem_reducedSubmodule {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    (((1 - X ^ r) ^ m)⁻¹ : RatFunc K) ∈ reducedSubmodule K := by
  rcases m with _ | m
  · omega
  · induction m with
    | zero => simpa using inv_one_sub_X_pow_mem_reducedSubmodule K hr
    | succ m ih =>
      rw [pow_succ, mul_inv]
      exact reducedSubmodule_mul_mem (ih (Nat.succ_pos m))
        (by simpa using inv_one_sub_X_pow_mem_reducedSubmodule K hr)

end ReducedMembership

section CyclotomicPartialFractions

variable {K : Type*} [Field K]

private noncomputable def geomShiftTaylor (r : ℕ) : K[X] :=
  ∑ j ∈ Finset.range r, (1 - Polynomial.X : K[X]) ^ j

private lemma one_sub_X_pow_taylor_cube [CharZero K] (n : ℕ) :
    ∃ R : K[X], (1 - Polynomial.X : K[X]) ^ n = 1 - Polynomial.C (n : K) * Polynomial.X +
      Polynomial.C ((n : K) * ((n : K) - 1) / 2) * Polynomial.X ^ 2 + Polynomial.X ^ 3 * R := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ m ihm =>
    obtain ⟨R, hR⟩ := ihm
    refine ⟨R * (1 - Polynomial.X) - Polynomial.C ((m : K) * ((m : K) - 1) / 2), ?_⟩
    rw [pow_succ, hR, Nat.cast_add, Nat.cast_one, map_add, map_one,
      show Polynomial.C (((m : K) + 1) * ((m : K) + 1 - 1) / 2) =
        Polynomial.C ((m : K) * ((m : K) - 1) / 2) + Polynomial.C (m : K) by
          rw [← map_add]; congr 1; ring]; ring

private lemma geomShiftTaylor_taylor_cube [CharZero K] (r : ℕ) :
    ∃ Q : K[X], geomShiftTaylor (K := K) r =
      Polynomial.C (r : K) - Polynomial.C ((r : K) * ((r : K) - 1) / 2) * Polynomial.X +
        Polynomial.C ((r : K) * ((r : K) - 1) * ((r : K) - 2) / 6) * Polynomial.X ^ 2 +
        Polynomial.X ^ 3 * Q := by
  induction r with
  | zero => exact ⟨0, by simp [geomShiftTaylor]⟩
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih; obtain ⟨R, hR⟩ := one_sub_X_pow_taylor_cube (K := K) n
    refine ⟨Q + R, ?_⟩
    rw [geomShiftTaylor, Finset.sum_range_succ, ← geomShiftTaylor, hQ, hR,
      Nat.cast_add, Nat.cast_one, map_add, map_one,
      show Polynomial.C (((n : K) + 1) * ((n : K) + 1 - 1) / 2) =
        Polynomial.C ((n : K) * ((n : K) - 1) / 2) + Polynomial.C (n : K) by
          rw [← map_add]; congr 1; ring,
      show Polynomial.C (((n : K) + 1) * ((n : K) + 1 - 1) * ((n : K) + 1 - 2) / 6) =
        Polynomial.C ((n : K) * ((n : K) - 1) * ((n : K) - 2) / 6) +
          Polynomial.C ((n : K) * ((n : K) - 1) / 2) by rw [← map_add]; congr 1; ring]; ring

private lemma dvd_geom_sum_cube_mul_cubic [CharZero K] {r : ℕ} (hr : 1 ≤ r) :
    ((1 - Polynomial.X : K[X]) ^ 3) ∣
      (1 - (∑ j ∈ Finset.range r, (Polynomial.X : K[X]) ^ j) ^ 3 *
        (Polynomial.C (((r : K) ^ 3)⁻¹) +
          Polynomial.C (3 * ((r : K) - 1) / (2 * (r : K) ^ 3)) * (1 - Polynomial.X) +
          Polynomial.C (((r : K) - 1) * (2 * (r : K) - 1) / (2 * (r : K) ^ 3)) *
            (1 - Polynomial.X) ^ 2)) := by
  have hr_ne : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨Q, hQ⟩ := geomShiftTaylor_taylor_cube (K := K) r
  set u : K[X] := 1 - Polynomial.X
  have hGu : (∑ j ∈ Finset.range r, (Polynomial.X : K[X]) ^ j) =
      Polynomial.C (r : K) - Polynomial.C ((r : K) * ((r : K) - 1) / 2) * u +
        Polynomial.C ((r : K) * ((r : K) - 1) * ((r : K) - 2) / 6) * u ^ 2 + u ^ 3 * Q.comp u := by
    have hsub : (∑ j ∈ Finset.range r, (Polynomial.X : K[X]) ^ j) =
        (geomShiftTaylor (K := K) r).comp u := by
      rw [geomShiftTaylor, Polynomial.sum_comp]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
      dsimp only [u]; ring
    rw [hsub, hQ]; simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp]
  set A0 : K := (r : K); set A1 : K := (r : K) * ((r : K) - 1) / 2
  set A2 : K := (r : K) * ((r : K) - 1) * ((r : K) - 2) / 6; set c3 : K := ((r : K) ^ 3)⁻¹
  set c2 : K := 3 * ((r : K) - 1) / (2 * (r : K) ^ 3)
  set c1 : K := ((r : K) - 1) * (2 * (r : K) - 1) / (2 * (r : K) ^ 3)
  have hrel0 : A0 ^ 3 * c3 = 1 := mul_inv_cancel₀ (pow_ne_zero 3 hr_ne)
  have hrel1 : A0 ^ 3 * c2 - 3 * A0 ^ 2 * A1 * c3 = 0 := by
    dsimp only [A0, A1, c2, c3]; field_simp [hr_ne]; ring
  have hrel2 : A0 ^ 3 * c1 - 3 * A0 ^ 2 * A1 * c2 +
      (3 * A0 ^ 2 * A2 + 3 * A0 * A1 ^ 2) * c3 = 0 := by
    dsimp only [A0, A1, A2, c1, c2, c3]; field_simp [hr_ne]; ring
  rw [hGu]
  set P0 : K[X] := Polynomial.C A0 - Polynomial.C A1 * u + Polynomial.C A2 * u ^ 2
  set W : K[X] := Polynomial.C c3 + Polynomial.C c2 * u + Polynomial.C c1 * u ^ 2
  change u ^ 3 ∣ 1 - (P0 + u ^ 3 * Q.comp u) ^ 3 * W
  rw [show 1 - (P0 + u ^ 3 * Q.comp u) ^ 3 * W = (1 - P0 ^ 3 * W) - u ^ 3 *
    (Q.comp u * (3 * P0 ^ 2 + 3 * P0 * (u ^ 3 * Q.comp u) + (u ^ 3 * Q.comp u) ^ 2) * W) by ring]
  refine dvd_sub ?_ (dvd_mul_right (u ^ 3) _)
  have hP0W : 1 - P0 ^ 3 * W = Polynomial.C (1 - A0 ^ 3 * c3) -
      Polynomial.C (A0 ^ 3 * c2 - 3 * A0 ^ 2 * A1 * c3) * u -
      Polynomial.C (A0 ^ 3 * c1 - 3 * A0 ^ 2 * A1 * c2 +
        (3 * A0 ^ 2 * A2 + 3 * A0 * A1 ^ 2) * c3) * u ^ 2 -
      u ^ 3 * (Polynomial.C (3 * A0 ^ 2 * A2 * c2 + 3 * A0 * A1 ^ 2 * c2 - 3 * A0 ^ 2 * A1 * c1 -
          (6 * A0 * A1 * A2 + A1 ^ 3) * c3) + Polynomial.C ((3 * A0 ^ 2 * A2 + 3 * A0 * A1 ^ 2) *
          c1 - (6 * A0 * A1 * A2 + A1 ^ 3) * c2 + (3 * A0 * A2 ^ 2 + 3 * A1 ^ 2 * A2) * c3) * u +
        Polynomial.C (-(6 * A0 * A1 * A2 + A1 ^ 3) * c1 + (3 * A0 * A2 ^ 2 + 3 * A1 ^ 2 * A2) * c2 -
          3 * A1 * A2 ^ 2 * c3) * u ^ 2 + Polynomial.C ((3 * A0 * A2 ^ 2 + 3 * A1 ^ 2 * A2) * c1 -
          3 * A1 * A2 ^ 2 * c2 + A2 ^ 3 * c3) * u ^ 3 +
        Polynomial.C (-3 * A1 * A2 ^ 2 * c1 + A2 ^ 3 * c2) * u ^ 4 +
        Polynomial.C (A2 ^ 3 * c1) * u ^ 5) := by
    dsimp only [P0, W]; simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat]
    ring
  rw [hP0W, hrel0, sub_self, map_zero, hrel1, map_zero, zero_mul, sub_zero,
    hrel2, map_zero, zero_mul, sub_zero, zero_sub]
  exact (dvd_mul_right (u ^ 3) _).neg_right

private lemma isCoprime_one_sub_C_mul_X {a b : K} (hab : a ≠ b) :
    IsCoprime (1 - Polynomial.C a * Polynomial.X) (1 - Polynomial.C b * Polynomial.X) := by
  have hdiff : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨Polynomial.C (b / (b - a)), Polynomial.C (-a / (b - a)), ?_⟩
  have h1 : b / (b - a) + -a / (b - a) = 1 := by field_simp [hdiff]; ring
  have h2 : b / (b - a) * a + -a / (b - a) * b = 0 := by field_simp [hdiff]; ring
  rw [show Polynomial.C (b / (b - a)) * (1 - Polynomial.C a * Polynomial.X) +
      Polynomial.C (-a / (b - a)) * (1 - Polynomial.C b * Polynomial.X) =
    Polynomial.C (b / (b - a) + -a / (b - a)) -
      Polynomial.C (b / (b - a) * a + -a / (b - a) * b) * Polynomial.X by
    simp only [map_add, map_mul]; ring, h1, h2, map_one, map_zero, zero_mul, sub_zero]

private lemma add_mod_of_ge_lt {n r : ℕ} (hge : r ≤ n) (hlt : n < 2 * r) : n % r = n - r := by
  conv_lhs => rw [show n = (n - r) + r by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma prod_other_roots_eq_comp {r : ℕ} (hr : 1 ≤ r) {ζ : K} (hζ : IsPrimitiveRoot ζ r)
    {k : ℕ} (hk : k < r) :
    (∏ j ∈ (Finset.range r).erase k, (1 - Polynomial.C (ζ ^ j) * Polynomial.X : K[X])) =
      (∑ j ∈ Finset.range r, (Polynomial.X : K[X]) ^ j).comp
        (Polynomial.C (ζ ^ k) * Polynomial.X) := by
  rw [PaperLib.IsPrimitiveRoot.geom_sum_X_eq_prod_Ico hr hζ, Polynomial.prod_comp]; symm
  refine Finset.prod_bij (fun i _ ↦ (i + k) % r) (fun i hi ↦ ?_)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun j hj ↦ ?_) (fun i _ ↦ ?_)
  · rw [Finset.mem_Ico] at hi; rw [Finset.mem_erase, Finset.mem_range]
    refine ⟨fun hmod ↦ ?_, Nat.mod_lt _ (by omega)⟩
    rcases lt_or_ge (i + k) r with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · rw [add_mod_of_ge_lt hge (by omega)] at hmod; omega
  · rw [Finset.mem_Ico] at hi₁ hi₂
    rcases lt_or_ge (i₁ + k) r with hlt1 | hge1 <;> rcases lt_or_ge (i₂ + k) r with hlt2 | hge2
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at heq; omega
    · rw [Nat.mod_eq_of_lt hlt1, add_mod_of_ge_lt hge2 (by omega)] at heq; omega
    · rw [add_mod_of_ge_lt hge1 (by omega), Nat.mod_eq_of_lt hlt2] at heq; omega
    · rw [add_mod_of_ge_lt hge1 (by omega), add_mod_of_ge_lt hge2 (by omega)] at heq; omega
  · rw [Finset.mem_erase, Finset.mem_range] at hj; rcases hj with ⟨hjk, hjr⟩
    refine ⟨(j + r - k) % r, Finset.mem_Ico.mpr ⟨?_, Nat.mod_lt _ (by omega)⟩, ?_⟩
    · by_contra h0; have hm0 : (j + r - k) % r = 0 := by omega
      rcases lt_or_ge j k with hlt | hge
      · rw [Nat.mod_eq_of_lt (by omega)] at hm0; omega
      · rw [add_mod_of_ge_lt (by omega) (by omega)] at hm0; omega
    · rw [Nat.mod_add_mod, show j + r - k + k = j + r by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hjr]
  · simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul, ← pow_add]
    congr 3; rw [← pow_mod_orderOf, hζ.eq_orderOf]

private lemma degree_one_sub_C_mul_X_pow {ξ : K} (hξ : ξ ≠ 0) (m : ℕ) :
    ((1 - Polynomial.C ξ * Polynomial.X : K[X]) ^ m).degree = (m : WithBot ℕ) := by
  have hlin : (1 - Polynomial.C ξ * Polynomial.X : K[X]).degree = 1 := by
    rw [show (1 - Polynomial.C ξ * Polynomial.X : K[X]) =
      -(Polynomial.C ξ * Polynomial.X - Polynomial.C 1) by simp [map_one],
      Polynomial.degree_neg, Polynomial.degree_sub_eq_left_of_degree_lt]
    · exact Polynomial.degree_C_mul_X hξ
    · rw [Polynomial.degree_C_mul_X hξ]; exact Polynomial.degree_C_lt.trans_le (by simp)
  rw [Polynomial.degree_pow, hlin, nsmul_one]

private lemma eq_of_dvd_prod_pow_of_degree_lt {r : ℕ} (m : ℕ) (hr : 1 ≤ r) {ζ : K}
    (hζ : IsPrimitiveRoot ζ r) {A B : K[X]} (hA : A.degree < ((m * r : ℕ) : WithBot ℕ))
    (hB : B.degree < ((m * r : ℕ) : WithBot ℕ))
    (hdvd : ∀ k ∈ Finset.range r,
      ((1 - Polynomial.C (ζ ^ k) * Polynomial.X : K[X]) ^ m) ∣ (A - B)) : A = B := by
  have hcop : (Finset.range r : Set ℕ).Pairwise (Function.onFun IsCoprime fun k : ℕ ↦
      (1 - Polynomial.C (ζ ^ k) * Polynomial.X : K[X]) ^ m) := fun i hi j hj hij ↦ by
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    exact (isCoprime_one_sub_C_mul_X fun heq ↦ hij (hζ.pow_inj hi hj heq)).pow
  have hprod_dvd := Finset.prod_dvd_of_coprime hcop hdvd
  rw [Finset.prod_pow, ← PaperLib.IsPrimitiveRoot.one_sub_X_pow_eq_prod hr hζ] at hprod_dvd
  have hdeg_denom : ((1 - Polynomial.X ^ r : K[X]) ^ m).degree = ((m * r : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_pow, show (1 - Polynomial.X ^ r : K[X]) =
      -(Polynomial.X ^ r - Polynomial.C 1) by simp [map_one], Polynomial.degree_neg,
      Polynomial.degree_X_pow_sub_C (by omega) 1]; rfl
  by_contra hne
  have hle := Polynomial.degree_le_of_dvd hprod_dvd (sub_ne_zero.mpr hne)
  rw [hdeg_denom] at hle
  exact not_lt_of_ge hle ((Polynomial.degree_sub_le A B).trans_lt (max_lt hA hB))

private lemma one_eq_sum_comp_prod_other_pow {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) {ζ : K}
    (hζ : IsPrimitiveRoot ζ r) {W : K[X]} (hWdeg : W.degree < (m : WithBot ℕ))
    (hdvd0 : (1 - Polynomial.X : K[X]) ^ m ∣
      (1 - (∑ j ∈ Finset.range r, (Polynomial.X : K[X]) ^ j) ^ m * W)) :
    (1 : K[X]) = ∑ k ∈ Finset.range r, (∏ j ∈ (Finset.range r).erase k,
      (1 - Polynomial.C (ζ ^ j) * Polynomial.X : K[X])) ^ m *
        W.comp (Polynomial.C (ζ ^ k) * Polynomial.X) := by
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero (by omega)
  set P : ℕ → K[X] := fun k ↦ 1 - Polynomial.C (ζ ^ k) * Polynomial.X
  set Q_k : ℕ → K[X] := fun k ↦ ∏ j ∈ (Finset.range r).erase k, P j
  set N : K[X] := ∑ k ∈ Finset.range r, (Q_k k) ^ m * W.comp (Polynomial.C (ζ ^ k) * Polynomial.X)
  refine eq_of_dvd_prod_pow_of_degree_lt m hr hζ ?_ ?_ fun k hk ↦ ?_
  · rw [Polynomial.degree_one]; exact WithBot.coe_lt_coe.mpr (Nat.mul_pos hm hr)
  · refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe (m * r))).mpr fun k hk ↦ ?_)
    have hdegQ : (Q_k k).degree = (((r - 1 : ℕ) : WithBot ℕ)) := by
      dsimp only [Q_k]; rw [Polynomial.degree_prod, Finset.sum_congr rfl fun j _ ↦ by
        simpa [P] using degree_one_sub_C_mul_X_pow (pow_ne_zero j hζ_ne) 1,
        Finset.sum_const, Finset.card_erase_of_mem hk, Finset.card_range, nsmul_one]
    have hdeg_lin : (Polynomial.C (ζ ^ k) * Polynomial.X : K[X]).degree = 1 :=
      Polynomial.degree_C_mul_X (pow_ne_zero k hζ_ne)
    have hdegWcomp : (W.comp (Polynomial.C (ζ ^ k) * Polynomial.X)).degree < (m : WithBot ℕ) := by
      rw [Polynomial.degree_comp, hdeg_lin, mul_one]; · exact hWdeg
      · rw [hdeg_lin]; exact zero_lt_one
    refine (Polynomial.degree_mul_le _ _).trans_lt ?_
    rw [Polynomial.degree_pow, hdegQ, show (m • (((r - 1 : ℕ) : WithBot ℕ))) =
      (((m * (r - 1) : ℕ) : WithBot ℕ)) from rfl]
    refine (WithBot.add_lt_add_left (x := ((m * (r - 1) : ℕ) : WithBot ℕ))
      WithBot.coe_ne_bot hdegWcomp).trans_eq ?_
    rw [← Nat.cast_add]; exact congrArg Nat.cast (by rw [← Nat.mul_succ]; congr 1; omega)
  · have hdvd_rest : (P k) ^ m ∣ ∑ i ∈ (Finset.range r).erase k,
        (Q_k i) ^ m * W.comp (Polynomial.C (ζ ^ i) * Polynomial.X) :=
      Finset.dvd_sum fun i hi ↦ dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd
        (Finset.dvd_prod_of_mem P (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, hk⟩)) m) _
    obtain ⟨U, hU⟩ := hdvd0
    have hcomp := congrArg (fun p : K[X] ↦ p.comp (Polynomial.C (ζ ^ k) * Polynomial.X)) hU
    simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.X_comp] at hcomp
    have hdvd_main : (P k) ^ m ∣
        (1 - (Q_k k) ^ m * W.comp (Polynomial.C (ζ ^ k) * Polynomial.X)) := by
      dsimp only [P, Q_k]; rw [prod_other_roots_eq_comp hr hζ (Finset.mem_range.mp hk), hcomp]
      exact ⟨U.comp (Polynomial.C (ζ ^ k) * Polynomial.X), rfl⟩
    rw [show 1 - N = (1 - (Q_k k) ^ m * W.comp (Polynomial.C (ζ ^ k) * Polynomial.X)) -
      ∑ i ∈ (Finset.range r).erase k, (Q_k i) ^ m * W.comp (Polynomial.C (ζ ^ i) * Polynomial.X) by
      dsimp only [N]; rw [← Finset.add_sum_erase _ _ hk]; ring]
    exact dvd_sub hdvd_main hdvd_rest

private lemma ratFunc_one_sub_C_mul_X_ne_zero (ξ : K) : (1 - C ξ * X : RatFunc K) ≠ 0 := by
  have hp : (1 - Polynomial.C ξ * Polynomial.X : K[X]) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : K[X] ↦ p.coeff 0) h0; simp at hc
  simpa [algebraMap_C, algebraMap_X] using
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hp

private lemma ratFunc_one_sub_X_pow_ne_zero {r : ℕ} (hr : 1 ≤ r) :
    (1 - (X : RatFunc K) ^ r) ≠ 0 := by
  have hp : (1 - Polynomial.X ^ r : K[X]) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : K[X] ↦ p.coeff 0) h0
    simp [Polynomial.coeff_X_pow, show (0 : ℕ) ≠ r by omega] at hc
  simpa [algebraMap_X] using
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hp

private lemma inv_one_sub_X_pow_m_eq_sum_comp {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) {ζ : K}
    (hζ : IsPrimitiveRoot ζ r) {W : K[X]} (hWdeg : W.degree < (m : WithBot ℕ))
    (hdvd0 : (1 - Polynomial.X : K[X]) ^ m ∣
      (1 - (∑ j ∈ Finset.range r, (Polynomial.X : K[X]) ^ j) ^ m * W)) :
    (((1 - (X : RatFunc K) ^ r) ^ m)⁻¹) = ∑ k ∈ Finset.range r,
      algebraMap K[X] (RatFunc K) (W.comp (Polynomial.C (ζ ^ k) * Polynomial.X)) *
        (((1 - C (ζ ^ k) * X) ^ m)⁻¹) := by
  have hden_ne : ((1 - (X : RatFunc K) ^ r) ^ m) ≠ 0 :=
    pow_ne_zero m (ratFunc_one_sub_X_pow_ne_zero hr)
  have hprod_rat : (1 - (X : RatFunc K) ^ r) = ∏ j ∈ Finset.range r, (1 - C (ζ ^ j) * X) := by
    simpa [map_prod, algebraMap_C, algebraMap_X] using
      congrArg (algebraMap K[X] (RatFunc K))
        (PaperLib.IsPrimitiveRoot.one_sub_X_pow_eq_prod hr hζ)
  apply mul_left_cancel₀ hden_ne; rw [mul_inv_cancel₀ hden_ne, Finset.mul_sum]
  have hmap := congrArg (algebraMap K[X] (RatFunc K))
    (one_eq_sum_comp_prod_other_pow hr hm hζ hWdeg hdvd0)
  rw [map_one, map_sum] at hmap; refine hmap.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hk_ne : ((1 - C (ζ ^ k) * X : RatFunc K) ^ m) ≠ 0 :=
    pow_ne_zero m (ratFunc_one_sub_C_mul_X_ne_zero (ζ ^ k))
  rw [map_mul, map_pow, map_prod, hprod_rat, ← Finset.prod_erase_mul _ _ hk, mul_pow,
    show (∏ x ∈ (Finset.range r).erase k,
        algebraMap K[X] (RatFunc K) (1 - Polynomial.C (ζ ^ x) * Polynomial.X)) =
      ∏ j ∈ (Finset.range r).erase k, (1 - C (ζ ^ j) * X) from
      Finset.prod_congr rfl fun j _ ↦ by simp [algebraMap_C, algebraMap_X]]
  calc (∏ j ∈ (Finset.range r).erase k, (1 - C (ζ ^ j) * X)) ^ m *
        algebraMap K[X] (RatFunc K) (W.comp (Polynomial.C (ζ ^ k) * Polynomial.X))
      = (∏ j ∈ (Finset.range r).erase k, (1 - C (ζ ^ j) * X)) ^ m *
          ((1 - C (ζ ^ k) * X) ^ m * ((1 - C (ζ ^ k) * X) ^ m)⁻¹) *
          algebraMap K[X] (RatFunc K) (W.comp (Polynomial.C (ζ ^ k) * Polynomial.X)) := by
        rw [mul_inv_cancel₀ hk_ne, mul_one]
    _ = (∏ j ∈ (Finset.range r).erase k, (1 - C (ζ ^ j) * X)) ^ m * (1 - C (ζ ^ k) * X) ^ m *
          (algebraMap K[X] (RatFunc K) (W.comp (Polynomial.C (ζ ^ k) * Polynomial.X)) *
            ((1 - C (ζ ^ k) * X) ^ m)⁻¹) := by ring

/-- Exact Order-1 cyclotomic partial-fraction expansion in `RatFunc K`. -/
theorem inv_one_sub_X_pow_eq_sum [CharZero K] {r : ℕ} (hr : 1 ≤ r) {ζ : K}
    (hζ : IsPrimitiveRoot ζ r) :
    (1 - (X : RatFunc K) ^ r)⁻¹ = ∑ k ∈ Finset.range r, ((r : K)⁻¹ • (1 - C (ζ ^ k) * X)⁻¹) := by
  have hr_ne : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζR : IsPrimitiveRoot (C ζ : RatFunc K) r :=
    hζ.map_of_injective (RingHom.injective (C : K →+* RatFunc K))
  have hy : (X : RatFunc K) ^ r ≠ 1 := fun h ↦
    ratFunc_one_sub_X_pow_ne_zero hr (by rw [h, sub_self])
  have hsum : ∑ i ∈ Finset.range r, ((C ζ : RatFunc K) ^ i * X - 1)⁻¹ =
      (r : RatFunc K) / (X ^ r - 1) := by
    simpa using hζR.sum_pow_mul_inv_pow_mul_sub_one hy (m := 0) (by omega)
  rw [← Finset.smul_sum, Algebra.smul_def, show ∑ k ∈ Finset.range r,
      (1 - C (ζ ^ k) * X : RatFunc K)⁻¹ = -∑ i ∈ Finset.range r, ((C ζ) ^ i * X - 1)⁻¹ by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← map_pow, show (1 - C (ζ ^ i) * X : RatFunc K) = -(C (ζ ^ i) * X - 1) by ring, inv_neg],
    hsum, show algebraMap K (RatFunc K) (r : K)⁻¹ = C (r : K)⁻¹ from rfl, map_inv₀, map_natCast]
  have hrR : (r : RatFunc K) ≠ 0 := by exact_mod_cast hr_ne
  field_simp [hrR, sub_ne_zero.mpr hy, ratFunc_one_sub_X_pow_ne_zero (K := K) hr]; ring

/-- Exact Order-2 cyclotomic partial-fraction expansion in `RatFunc K`. -/
theorem inv_one_sub_X_pow_sq_eq_sum [CharZero K] {r : ℕ} (hr : 1 ≤ r) {ζ : K}
    (hζ : IsPrimitiveRoot ζ r) :
    (((1 - (X : RatFunc K) ^ r) ^ 2)⁻¹) = ∑ k ∈ Finset.range r,
      (((r : K) ^ 2)⁻¹ • ((1 - C (ζ ^ k) * X) ^ 2)⁻¹ +
        (((r : K) - 1) / (r : K) ^ 2) • (1 - C (ζ ^ k) * X)⁻¹) := by
  have hr_ne : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζR : IsPrimitiveRoot (C ζ : RatFunc K) r :=
    hζ.map_of_injective (RingHom.injective (C : K →+* RatFunc K))
  have hy : (X : RatFunc K) ^ r ≠ 1 := fun h ↦
    ratFunc_one_sub_X_pow_ne_zero hr (by rw [h, sub_self])
  have h1 := inv_one_sub_X_pow_eq_sum hr hζ; rw [← Finset.smul_sum] at h1
  have hsum1 : ∑ k ∈ Finset.range r, (1 - C (ζ ^ k) * X : RatFunc K)⁻¹ =
      (r : K) • (1 - (X : RatFunc K) ^ r)⁻¹ := by
    rw [h1, smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
    show ∑ k ∈ Finset.range r, (((1 - C (ζ ^ k) * X : RatFunc K) ^ 2)⁻¹) =
      ∑ i ∈ Finset.range r, (((C ζ : RatFunc K) ^ i * X - 1) ^ 2)⁻¹ from
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← map_pow, show (1 - C (ζ ^ i) * X : RatFunc K) ^ 2 = (C (ζ ^ i) * X - 1) ^ 2 by ring],
    hζR.sum_inv_pow_mul_sub_one_sq hy, hsum1, smul_smul, Algebra.smul_def, Algebra.smul_def]
  change _ = algebraMap K (RatFunc K) (((r : K) ^ 2)⁻¹) * _ +
    algebraMap K (RatFunc K) ((((r : K) - 1) / (r : K) ^ 2) * (r : K)) * _
  simp only [show ∀ a : K, algebraMap K (RatFunc K) a = C a from fun _ ↦ rfl,
    map_inv₀, map_pow, map_mul, map_div₀, map_sub, map_one, map_natCast]
  have hrR : (r : RatFunc K) ≠ 0 := by exact_mod_cast hr_ne
  field_simp [hrR, sub_ne_zero.mpr hy, ratFunc_one_sub_X_pow_ne_zero (K := K) hr]; ring

/-- Exact Order-3 cyclotomic partial-fraction expansion in `RatFunc K`. -/
theorem inv_one_sub_X_pow_cube_eq_sum [CharZero K] {r : ℕ} (hr : 1 ≤ r) {ζ : K}
    (hζ : IsPrimitiveRoot ζ r) :
    (((1 - (X : RatFunc K) ^ r) ^ 3)⁻¹) = ∑ k ∈ Finset.range r,
      (((r : K) ^ 3)⁻¹ • ((1 - C (ζ ^ k) * X) ^ 3)⁻¹ +
        (3 * ((r : K) - 1) / (2 * (r : K) ^ 3)) • ((1 - C (ζ ^ k) * X) ^ 2)⁻¹ +
        (((r : K) - 1) * (2 * (r : K) - 1) / (2 * (r : K) ^ 3)) • (1 - C (ζ ^ k) * X)⁻¹) := by
  set c3 : K := ((r : K) ^ 3)⁻¹; set c2 : K := 3 * ((r : K) - 1) / (2 * (r : K) ^ 3)
  set c1 : K := ((r : K) - 1) * (2 * (r : K) - 1) / (2 * (r : K) ^ 3)
  set W : K[X] := Polynomial.C c3 + Polynomial.C c2 * (1 - Polynomial.X) +
    Polynomial.C c1 * (1 - Polynomial.X) ^ 2
  have h1X_deg : (1 - Polynomial.X : K[X]).degree = 1 := by
    rw [show (1 - Polynomial.X : K[X]) = -(Polynomial.X - Polynomial.C 1) by simp [map_one],
      Polynomial.degree_neg, Polynomial.degree_X_sub_C]
  have hdeg : W.degree < (3 : WithBot ℕ) := by
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt
      ((Polynomial.degree_add_le _ _).trans_lt (max_lt (Polynomial.degree_C_lt.trans_le (by simp))
        ((Polynomial.degree_mul_le _ _).trans_lt
          ((add_le_add Polynomial.degree_C_le (by rw [h1X_deg])).trans_lt (by decide)))))
      ((Polynomial.degree_mul_le _ _).trans_lt ((add_le_add Polynomial.degree_C_le
        (by rw [Polynomial.degree_pow, h1X_deg])).trans_lt (by decide))))
  refine (inv_one_sub_X_pow_m_eq_sum_comp hr (m := 3) (by omega) hζ hdeg
    (dvd_geom_sum_cube_mul_cubic (K := K) hr)).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  set u : RatFunc K := 1 - C (ζ ^ k) * X
  have hu : u ≠ 0 := ratFunc_one_sub_C_mul_X_ne_zero (ζ ^ k)
  have hWcomp : algebraMap K[X] (RatFunc K) (W.comp (Polynomial.C (ζ ^ k) * Polynomial.X)) =
      C c3 + C c2 * u + C c1 * u ^ 2 := by
    dsimp only [W, u]; simp [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.sub_comp, Polynomial.C_comp, Polynomial.one_comp, Polynomial.X_comp,
      algebraMap_C, algebraMap_X]
  rw [hWcomp, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
  change (C c3 + C c2 * u + C c1 * u ^ 2) * (u ^ 3)⁻¹ =
    C c3 * (u ^ 3)⁻¹ + C c2 * (u ^ 2)⁻¹ + C c1 * u⁻¹
  field_simp [hu]

/-- Quadratic universal multiple-cover kernel
`((r : K) - 1) • (1 - X ^ r)⁻¹ + ((1 - X ^ r) ^ 2)⁻¹` in `RatFunc K`. -/
noncomputable def quadraticMultipleCoverKernel (r : ℕ) : RatFunc K :=
  ((r : K) - 1) • (1 - X ^ r)⁻¹ + ((1 - X ^ r) ^ 2)⁻¹

theorem quadraticMultipleCoverKernel_def (r : ℕ) :
    quadraticMultipleCoverKernel (K := K) r =
      ((r : K) - 1) • (1 - X ^ r)⁻¹ + ((1 - X ^ r) ^ 2)⁻¹ := by rfl

@[simp, grind =] theorem quadraticMultipleCoverKernel_one :
    quadraticMultipleCoverKernel (K := K) 1 = ((1 - X) ^ 2)⁻¹ := by
  simp [quadraticMultipleCoverKernel_def]

/-- For `1 ≤ r`, `quadraticMultipleCoverKernel r` lies in `reducedSubmodule K`. -/
theorem quadraticMultipleCoverKernel_mem_reducedSubmodule {r : ℕ} (hr : 1 ≤ r) :
    quadraticMultipleCoverKernel (K := K) r ∈ reducedSubmodule K :=
  Submodule.add_mem _
    (Submodule.smul_mem _ _
      (by simpa using inv_one_sub_X_pow_pow_mem_reducedSubmodule (K := K) hr (m := 1) le_rfl))
    (inv_one_sub_X_pow_pow_mem_reducedSubmodule hr (by omega))

/-- Closed-form cyclotomic partial-fraction expansion of `quadraticMultipleCoverKernel`. -/
theorem quadraticMultipleCoverKernel_eq_sum [CharZero K] {r : ℕ} (hr : 1 ≤ r) {ζ : K}
    (hζ : IsPrimitiveRoot ζ r) :
    quadraticMultipleCoverKernel (K := K) r = ∑ k ∈ Finset.range r,
      (((r : K) ^ 2)⁻¹ • ((1 - C (ζ ^ k) * X) ^ 2)⁻¹ +
        (((r : K) ^ 2 - 1) / (r : K) ^ 2) • (1 - C (ζ ^ k) * X)⁻¹) := by
  have hr_ne : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [quadraticMultipleCoverKernel_def, inv_one_sub_X_pow_eq_sum hr hζ,
    inv_one_sub_X_pow_sq_eq_sum hr hζ, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, add_comm (((r : K) ^ 2)⁻¹ • _), ← add_assoc, ← add_smul, add_comm]
  congr 2; field_simp [hr_ne]; ring

/-- Cubic universal multiple-cover kernel
`((r : K) ^ 2 - 1) • (1 - X ^ r)⁻¹ + (3 : K) • ((1 - X ^ r) ^ 2)⁻¹ -
  (2 : K) • ((1 - X ^ r) ^ 3)⁻¹` in `RatFunc K`. -/
noncomputable def cubicMultipleCoverKernel (r : ℕ) : RatFunc K :=
  ((r : K) ^ 2 - 1) • (1 - X ^ r)⁻¹ + (3 : K) • ((1 - X ^ r) ^ 2)⁻¹ - (2 : K) • ((1 - X ^ r) ^ 3)⁻¹

theorem cubicMultipleCoverKernel_def (r : ℕ) :
    cubicMultipleCoverKernel (K := K) r = ((r : K) ^ 2 - 1) • (1 - X ^ r)⁻¹ +
      (3 : K) • ((1 - X ^ r) ^ 2)⁻¹ - (2 : K) • ((1 - X ^ r) ^ 3)⁻¹ := by rfl

@[simp, grind =] theorem cubicMultipleCoverKernel_one :
    cubicMultipleCoverKernel (K := K) 1 =
      (3 : K) • ((1 - X) ^ 2)⁻¹ - (2 : K) • ((1 - X) ^ 3)⁻¹ := by
  simp [cubicMultipleCoverKernel_def]

/-- For `1 ≤ r`, `cubicMultipleCoverKernel r` lies in `reducedSubmodule K`. -/
theorem cubicMultipleCoverKernel_mem_reducedSubmodule {r : ℕ} (hr : 1 ≤ r) :
    cubicMultipleCoverKernel (K := K) r ∈ reducedSubmodule K :=
  Submodule.sub_mem _
    (Submodule.add_mem _
      (Submodule.smul_mem _ _
        (by simpa using inv_one_sub_X_pow_pow_mem_reducedSubmodule (K := K) hr (m := 1) le_rfl))
      (Submodule.smul_mem _ _ (inv_one_sub_X_pow_pow_mem_reducedSubmodule hr (by omega))))
    (Submodule.smul_mem _ _ (inv_one_sub_X_pow_pow_mem_reducedSubmodule hr (by omega)))

/-- Closed-form cyclotomic partial-fraction expansion of `cubicMultipleCoverKernel` (with
simple-pole coefficient `((r : K) ^ 4 - 1) / (r : K) ^ 3`). -/
theorem cubicMultipleCoverKernel_eq_sum [CharZero K] {r : ℕ} (hr : 1 ≤ r) {ζ : K}
    (hζ : IsPrimitiveRoot ζ r) :
    cubicMultipleCoverKernel (K := K) r = ∑ k ∈ Finset.range r,
      ((-2 / (r : K) ^ 3) • ((1 - C (ζ ^ k) * X) ^ 3)⁻¹ +
        (3 / (r : K) ^ 3) • ((1 - C (ζ ^ k) * X) ^ 2)⁻¹ +
        (((r : K) ^ 4 - 1) / (r : K) ^ 3) • (1 - C (ζ ^ k) * X)⁻¹) := by
  have hr_ne : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cubicMultipleCoverKernel_def, inv_one_sub_X_pow_eq_sum hr hζ,
    inv_one_sub_X_pow_sq_eq_sum hr hζ, inv_one_sub_X_pow_cube_eq_sum hr hζ, Finset.smul_sum,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc3 : -(2 : K) * ((r : K) ^ 3)⁻¹ = -2 / (r : K) ^ 3 := by field_simp [hr_ne]
  have hc2 : (3 : K) * ((r : K) ^ 2)⁻¹ - (2 : K) * (3 * ((r : K) - 1) / (2 * (r : K) ^ 3)) =
      3 / (r : K) ^ 3 := by field_simp [hr_ne]; ring
  have hc1 : ((r : K) ^ 2 - 1) * (r : K)⁻¹ + (3 : K) * (((r : K) - 1) / (r : K) ^ 2) -
      (2 : K) * (((r : K) - 1) * (2 * (r : K) - 1) / (2 * (r : K) ^ 3)) =
      ((r : K) ^ 4 - 1) / (r : K) ^ 3 := by field_simp [hr_ne]; ring
  rw [← hc3, ← hc2, ← hc1]; module

end CyclotomicPartialFractions

/-! ### Section 3: Shifted `(1 - X)` multiplication and `locAtOneHom` projections -/

section ShiftedPoleReduction

open HahnSeries (single)

variable {K : Type*} [Field K]

/-- Exact shifted `(1 - X)` pole-reduction identity on `((1 - C ξ * X) ^ (m + 1))⁻¹` (`ξ ≠ 0`). -/
theorem one_sub_X_mul_inv_one_sub_C_mul_X_pow {ξ : K} (hξ : ξ ≠ 0) (m : ℕ) :
    (1 - (X : RatFunc K)) * ((1 - C ξ * X) ^ (m + 1))⁻¹ =
      ξ⁻¹ • ((1 - C ξ * X) ^ m)⁻¹ + (1 - ξ⁻¹) • ((1 - C ξ * X) ^ (m + 1))⁻¹ := by
  set u : RatFunc K := 1 - C ξ * X
  have hu : u ≠ 0 := ratFunc_one_sub_C_mul_X_ne_zero ξ
  have h1X : (1 - (X : RatFunc K)) = C ξ⁻¹ * u + C (1 - ξ⁻¹) := by
    dsimp only [u]; rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hξ, map_one,
      one_mul, map_sub, map_one]; ring
  rw [h1X, add_mul, pow_succ, mul_inv, Algebra.smul_def, Algebra.smul_def]
  change C ξ⁻¹ * u * ((u ^ m)⁻¹ * u⁻¹) + C (1 - ξ⁻¹) * ((u ^ m)⁻¹ * u⁻¹) =
    C ξ⁻¹ * (u ^ m)⁻¹ + C (1 - ξ⁻¹) * ((u ^ m)⁻¹ * u⁻¹)
  congr 1; field_simp [hu]

/-- For `ξ ≠ 0` and `2 ≤ m`, `(1 - X) * ((1 - C ξ * X) ^ m)⁻¹` lies in `reducedSubmodule K`. -/
theorem one_sub_X_mul_inv_one_sub_C_mul_X_pow_mem_reducedSubmodule {ξ : K} (hξ : ξ ≠ 0)
    {m : ℕ} (hm : 2 ≤ m) :
    (1 - (X : RatFunc K)) * ((1 - C ξ * X) ^ m)⁻¹ ∈ reducedSubmodule K := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [one_sub_X_mul_inv_one_sub_C_mul_X_pow hξ k]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (inv_one_sub_C_mul_X_pow_mem_reducedSubmodule hξ (by omega)))
    (Submodule.smul_mem _ _ (inv_one_sub_C_mul_X_pow_mem_reducedSubmodule hξ (by omega)))

/-- `polarPlusProj K` of `(1 - X) * (1 - C ξ * X)⁻¹` (`ξ ≠ 0`) equals `C ξ⁻¹`. -/
theorem polarPlusProj_one_sub_X_mul_inv_one_sub_C_mul_X {ξ : K} (hξ : ξ ≠ 0) :
    polarPlusProj K ((1 - (X : RatFunc K)) * (1 - C ξ * X)⁻¹) = C ξ⁻¹ := by
  have h := one_sub_X_mul_inv_one_sub_C_mul_X_pow (K := K) hξ 0
  simp only [pow_zero, inv_one, Algebra.smul_def, mul_one] at h
  have hC : (C ξ⁻¹ : RatFunc K) ∈ laurentPolySubmodule K := by
    rw [← algebraMap_C]; exact algebraMap_mem_laurentPolySubmodule _
  have hred : ((1 - ξ⁻¹) • (1 - C ξ * (X : RatFunc K))⁻¹) ∈ reducedSubmodule K :=
    Submodule.smul_mem _ _
      (by simpa using inv_one_sub_C_mul_X_pow_mem_reducedSubmodule hξ (m := 1) le_rfl)
  rw [show (1 - (X : RatFunc K)) * (1 - C ξ * X)⁻¹ = C ξ⁻¹ + (1 - ξ⁻¹) • (1 - C ξ * X)⁻¹ by
    simpa [Algebra.smul_def] using h, map_add, polarPlusProj_of_mem K hC,
    polarPlusProj_of_mem_reduced K hred, add_zero]

/-- `polarMinusProj K` of `(1 - X) * (1 - C ξ * X)⁻¹` (`ξ ≠ 0`) equals
`(1 - ξ⁻¹) • (1 - C ξ * X)⁻¹`. -/
theorem polarMinusProj_one_sub_X_mul_inv_one_sub_C_mul_X {ξ : K} (hξ : ξ ≠ 0) :
    polarMinusProj K ((1 - (X : RatFunc K)) * (1 - C ξ * X)⁻¹) =
      (1 - ξ⁻¹) • (1 - C ξ * X)⁻¹ := by
  have h := one_sub_X_mul_inv_one_sub_C_mul_X_pow (K := K) hξ 0
  simp only [pow_zero, inv_one, Algebra.smul_def, mul_one] at h
  have hC : (C ξ⁻¹ : RatFunc K) ∈ laurentPolySubmodule K := by
    rw [← algebraMap_C]; exact algebraMap_mem_laurentPolySubmodule _
  have hred : ((1 - ξ⁻¹) • (1 - C ξ * (X : RatFunc K))⁻¹) ∈ reducedSubmodule K :=
    Submodule.smul_mem _ _
      (by simpa using inv_one_sub_C_mul_X_pow_mem_reducedSubmodule hξ (m := 1) le_rfl)
  rw [show (1 - (X : RatFunc K)) * (1 - C ξ * X)⁻¹ = C ξ⁻¹ + (1 - ξ⁻¹) • (1 - C ξ * X)⁻¹ by
    simpa [Algebra.smul_def] using h, map_add, polarMinusProj_of_mem_laurentPoly K hC,
    polarMinusProj_of_mem K hred, zero_add]

/-- `polarPlusProj K` annihilates `(1 - X) * ((1 - C ξ * X) ^ m)⁻¹` for `ξ ≠ 0` and `2 ≤ m`. -/
theorem polarPlusProj_one_sub_X_mul_inv_one_sub_C_mul_X_pow {ξ : K} (hξ : ξ ≠ 0)
    {m : ℕ} (hm : 2 ≤ m) :
    polarPlusProj K ((1 - (X : RatFunc K)) * ((1 - C ξ * X) ^ m)⁻¹) = 0 :=
  polarPlusProj_of_mem_reduced K
    (one_sub_X_mul_inv_one_sub_C_mul_X_pow_mem_reducedSubmodule hξ hm)

/-- `polarMinusProj K` fixes `(1 - X) * ((1 - C ξ * X) ^ m)⁻¹` for `ξ ≠ 0` and `2 ≤ m`. -/
theorem polarMinusProj_one_sub_X_mul_inv_one_sub_C_mul_X_pow {ξ : K} (hξ : ξ ≠ 0)
    {m : ℕ} (hm : 2 ≤ m) :
    polarMinusProj K ((1 - (X : RatFunc K)) * ((1 - C ξ * X) ^ m)⁻¹) =
      (1 - (X : RatFunc K)) * ((1 - C ξ * X) ^ m)⁻¹ :=
  polarMinusProj_of_mem K
    (one_sub_X_mul_inv_one_sub_C_mul_X_pow_mem_reducedSubmodule hξ hm)

/-- `polarPlusProj K` of `(1 - X)` times an arbitrary finite pole sum at `ξ ≠ 0` extracts
`C (ξ⁻¹ * c 0)`. -/
theorem polarPlusProj_one_sub_X_mul_poleSum {ξ : K} (hξ : ξ ≠ 0) (N : ℕ) (c : ℕ → K) :
    polarPlusProj K ((1 - (X : RatFunc K)) *
        ∑ m ∈ Finset.range (N + 1), c m • ((1 - C ξ * X) ^ (m + 1))⁻¹) =
      C (ξ⁻¹ * c 0) := by
  rw [Finset.mul_sum, map_sum, Finset.sum_range_succ']
  have htail : ∑ k ∈ Finset.range N,
      polarPlusProj K ((1 - (X : RatFunc K)) * (c (k + 1) • ((1 - C ξ * X) ^ (k + 2))⁻¹)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [mul_smul_comm, map_smul,
      polarPlusProj_one_sub_X_mul_inv_one_sub_C_mul_X_pow hξ (by omega), smul_zero]
  rw [htail, zero_add, zero_add, pow_one, mul_smul_comm, map_smul,
    polarPlusProj_one_sub_X_mul_inv_one_sub_C_mul_X hξ, Algebra.smul_def]
  change C (c 0) * C ξ⁻¹ = C (ξ⁻¹ * c 0)
  rw [← map_mul, mul_comm]

/-- `polarMinusProj K` of `(1 - X)` times an arbitrary finite pole sum at `ξ ≠ 0`. -/
theorem polarMinusProj_one_sub_X_mul_poleSum {ξ : K} (hξ : ξ ≠ 0) (N : ℕ) (c : ℕ → K) :
    polarMinusProj K ((1 - (X : RatFunc K)) *
        ∑ m ∈ Finset.range (N + 1), c m • ((1 - C ξ * X) ^ (m + 1))⁻¹) =
      ((1 - ξ⁻¹) * c 0) • (1 - C ξ * X)⁻¹ +
        ∑ m ∈ Finset.range N, c (m + 1) • ((1 - X) * ((1 - C ξ * X) ^ (m + 2))⁻¹) := by
  rw [Finset.mul_sum, map_sum, Finset.sum_range_succ', add_comm]
  congr 1
  · rw [zero_add, pow_one, mul_smul_comm, map_smul,
      polarMinusProj_one_sub_X_mul_inv_one_sub_C_mul_X hξ, smul_smul, mul_comm]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm, map_smul,
      polarMinusProj_one_sub_X_mul_inv_one_sub_C_mul_X_pow hξ (by omega)]

/-- For `ξ ≠ 1`, `locAtOneHom (((1 - C ξ * X) ^ m)⁻¹)` lies in `lattice K K 0` with constant term
`((1 - ξ) ^ m)⁻¹`. -/
theorem locAtOneHom_inv_one_sub_C_mul_X_pow_mem_lattice_zero {ξ : K} (hξ1 : ξ ≠ 1) (m : ℕ) :
    locAtOneHom (((1 - C ξ * (X : RatFunc K)) ^ m)⁻¹) ∈ TauCeti.LaurentSeries.lattice K K 0 ∧
      (locAtOneHom (((1 - C ξ * (X : RatFunc K)) ^ m)⁻¹)).coeff 0 = ((1 - ξ) ^ m)⁻¹ := by
  have hg1 : ((1 - Polynomial.C ξ * Polynomial.X : K[X]) ^ m).eval (1 : K)⁻¹ ≠ 0 := by
    simp [sub_ne_zero, hξ1.symm]
  have hrat : (((1 - C ξ * (X : RatFunc K)) ^ m)⁻¹) = algebraMap K[X] (RatFunc K) 1 /
      algebraMap K[X] (RatFunc K) ((1 - Polynomial.C ξ * Polynomial.X) ^ m) := by
    simp [algebraMap_C, algebraMap_X]
  obtain ⟨s, hs, hc⟩ := shiftLaurentHom_div_mem_powerSeries (K := K) one_ne_zero (p := 1) hg1
  rw [hrat, locAtOneHom_def, ← hs]
  refine ⟨TauCeti.LaurentSeries.coe_powerSeries_mem_lattice_zero s, ?_⟩
  rw [show (0 : ℤ) = (0 : ℕ) from rfl, LaurentSeries.coeff_coe_powerSeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hc]; simp

private lemma locAtOneHom_one_sub_X :
    locAtOneHom (1 - (X : RatFunc K)) = single (1 : ℤ) (-1 : K) := by
  rw [map_sub, map_one, locAtOneHom_X, sub_add_eq_sub_sub, sub_self, zero_sub,
    ← HahnSeries.single_neg]

private lemma single_one_mul_mem_lattice_zero {s : K⸨X⸩}
    (hs : s ∈ TauCeti.LaurentSeries.lattice K K 0) :
    single (1 : ℤ) (-1 : K) * s ∈ TauCeti.LaurentSeries.lattice K K 0 ∧
      (single (1 : ℤ) (-1 : K) * s).coeff 0 = 0 := by
  have hs0 : ∀ n : ℤ, n < 0 → s.coeff n = 0 := by
    intro n hn; exact (TauCeti.LaurentSeries.mem_lattice_iff.mp hs) n hn
  refine ⟨TauCeti.LaurentSeries.mem_lattice_iff.mpr fun n hn ↦ ?_, ?_⟩
  · rw [HahnSeries.coeff_single_mul, hs0 (n - 1) (by omega), mul_zero]
  · rw [HahnSeries.coeff_single_mul, hs0 (0 - 1) (by omega), mul_zero]

/-- Non-unit pole cancellation at `q = 1`: for `ξ ≠ 0` and `ξ ≠ 1` and any finite pole order
`N + 1`, `locAtOneHom (polarMinusProj K f)` lies in `lattice K K 0` with `coeff 0 = -ξ⁻¹ * c 0`. -/
theorem locAtOneHom_polarMinusProj_one_sub_X_mul_poleSum {ξ : K} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1)
    (N : ℕ) (c : ℕ → K) :
    let f : RatFunc K := (1 - X) *
      ∑ m ∈ Finset.range (N + 1), c m • ((1 - C ξ * X) ^ (m + 1))⁻¹
    locAtOneHom (polarMinusProj K f) ∈ TauCeti.LaurentSeries.lattice K K 0 ∧
      (locAtOneHom (polarMinusProj K f)).coeff 0 = -ξ⁻¹ * c 0 ∧
      (LaurentSeries.integralProj K (locAtOneHom (polarMinusProj K f))).coeff 0 = -ξ⁻¹ * c 0 ∧
      (locAtOneHom f).coeff 0 = 0 := by
  intro f
  obtain ⟨hm1, hc1⟩ := locAtOneHom_inv_one_sub_C_mul_X_pow_mem_lattice_zero hξ1 1
  rw [pow_one] at hm1 hc1
  have hterm : ∀ m : ℕ,
      locAtOneHom ((1 - (X : RatFunc K)) * ((1 - C ξ * X) ^ (m + 2))⁻¹) ∈
        TauCeti.LaurentSeries.lattice K K 0 ∧
      (locAtOneHom ((1 - (X : RatFunc K)) * ((1 - C ξ * X) ^ (m + 2))⁻¹)).coeff 0 = 0 := by
    intro m
    rw [map_mul, locAtOneHom_one_sub_X]
    exact single_one_mul_mem_lattice_zero
      (locAtOneHom_inv_one_sub_C_mul_X_pow_mem_lattice_zero hξ1 (m + 2)).1
  have hminus : locAtOneHom (polarMinusProj K f) =
      ((1 - ξ⁻¹) * c 0) • locAtOneHom ((1 - C ξ * X)⁻¹) +
        ∑ m ∈ Finset.range N,
          c (m + 1) • locAtOneHom ((1 - X) * ((1 - C ξ * X) ^ (m + 2))⁻¹) := by
    dsimp only [f]
    rw [polarMinusProj_one_sub_X_mul_poleSum hξ0 N c, map_add, locAtOneHom_smul, map_sum]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ locAtOneHom_smul _ _
  have hmem : locAtOneHom (polarMinusProj K f) ∈ TauCeti.LaurentSeries.lattice K K 0 := by
    rw [hminus]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hm1)
      (Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (hterm m).1)
  have hcoeff : (locAtOneHom (polarMinusProj K f)).coeff 0 = -ξ⁻¹ * c 0 := by
    rw [hminus, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul, hc1,
      HahnSeries.coeff_sum, Finset.sum_eq_zero fun m _ ↦ by
        rw [HahnSeries.coeff_smul, smul_eq_mul, (hterm m).2, mul_zero], add_zero]
    field_simp [hξ0, sub_ne_zero.mpr hξ1.symm]; ring
  refine ⟨hmem, hcoeff, by rw [LaurentSeries.coeff_integralProj, ite_eq_left le_rfl, hcoeff], ?_⟩
  rw [← polarPlusProj_add_polarMinusProj K f, map_add, HahnSeries.coeff_add, hcoeff]
  dsimp only [f]; rw [polarPlusProj_one_sub_X_mul_poleSum hξ0 N c, locAtOneHom_C,
    HahnSeries.C_apply, HahnSeries.coeff_single_same]; ring

/-- Unit-root (`ξ = 1`) pole reduction and polar localization into `polarSubmodule K K` for any
finite pole order `N + 1`. -/
theorem one_sub_X_mul_poleSum_at_one (N : ℕ) (c : ℕ → K) :
    let f : RatFunc K := (1 - X) * ∑ m ∈ Finset.range (N + 1), c m • ((1 - X) ^ (m + 1))⁻¹
    f = C (c 0) + ∑ m ∈ Finset.range N, c (m + 1) • ((1 - X) ^ (m + 1))⁻¹ ∧
      polarPlusProj K f = C (c 0) ∧
      polarMinusProj K f = ∑ m ∈ Finset.range N, c (m + 1) • ((1 - X) ^ (m + 1))⁻¹ ∧
      locAtOneHom (polarMinusProj K f) ∈ LaurentSeries.polarSubmodule K K ∧
      LaurentSeries.integralProj K (locAtOneHom (polarMinusProj K f)) = 0 := by
  intro f
  have hshift : ∀ m : ℕ, (1 - (X : RatFunc K)) * ((1 - X) ^ (m + 1))⁻¹ = ((1 - X) ^ m)⁻¹ := by
    intro m
    have h := one_sub_X_mul_inv_one_sub_C_mul_X_pow (K := K) one_ne_zero m
    simpa [inv_one, sub_self, zero_smul, add_zero, one_smul] using h
  have hf_eq : f = C (c 0) + ∑ m ∈ Finset.range N, c (m + 1) • ((1 - X) ^ (m + 1))⁻¹ := by
    dsimp only [f]
    rw [Finset.mul_sum, Finset.sum_range_succ', add_comm]
    congr 1
    · rw [zero_add, mul_smul_comm, hshift 0, pow_zero, inv_one, Algebra.smul_def, mul_one]; rfl
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_smul_comm, hshift (m + 1)]
  have hp : polarPlusProj K f = C (c 0) := by
    have h := polarPlusProj_one_sub_X_mul_poleSum (K := K) one_ne_zero N c
    simpa [map_one, one_mul, inv_one] using h
  have hm : polarMinusProj K f = ∑ m ∈ Finset.range N, c (m + 1) • ((1 - X) ^ (m + 1))⁻¹ := by
    have h := polarMinusProj_one_sub_X_mul_poleSum (K := K) one_ne_zero N c
    simpa [map_one, one_mul, inv_one, sub_self, zero_mul, zero_smul, zero_add, hshift] using h
  have hinv_u : locAtOneHom ((1 - (X : RatFunc K))⁻¹) = single (-1 : ℤ) (-1 : K) := by
    rw [map_inv₀, locAtOneHom_one_sub_X]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [HahnSeries.single_mul_single, show (1 : ℤ) + -1 = 0 by omega, neg_mul_neg, one_mul]; rfl
  have hinv_pow : ∀ m : ℕ,
      locAtOneHom (((1 - (X : RatFunc K)) ^ (m + 1))⁻¹) =
        single (-((m + 1 : ℕ) : ℤ)) ((-1 : K) ^ (m + 1)) := by
    intro m
    rw [← inv_pow, map_pow, hinv_u, HahnSeries.single_pow, nsmul_eq_mul, mul_neg_one]
  have hpol : locAtOneHom (polarMinusProj K f) ∈ LaurentSeries.polarSubmodule K K := by
    rw [hm, map_sum]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    rw [locAtOneHom_smul, hinv_pow m]
    exact Submodule.smul_mem _ _ (LaurentSeries.single_mem_polarSubmodule (by omega) _)
  exact ⟨hf_eq, hp, hm, hpol, by rwa [← LinearMap.mem_ker, LaurentSeries.ker_integralProj]⟩

/-- Global `K_-` arm evaluation at `q = 1` for arbitrary finite pole order `N + 1` when
`∑ ξ ∈ S, ξ⁻¹ * c ξ 0 = 0` (`0 ∉ S`, `1 ∈ S`). -/
theorem coeff_zero_integralProj_locAtOneHom_sum_poleSum {S : Finset K} (h0 : (0 : K) ∉ S)
    (h1 : (1 : K) ∈ S) (N : ℕ) (c : K → ℕ → K) (hsum : ∑ ξ ∈ S, ξ⁻¹ * c ξ 0 = 0) :
    let F : RatFunc K := ∑ ξ ∈ S,
      ∑ m ∈ Finset.range (N + 1), c ξ m • ((1 - C ξ * X) ^ (m + 1))⁻¹
    polarPlusProj K ((1 - X) * F) = 0 ∧
      (LaurentSeries.integralProj K (locAtOneHom (polarMinusProj K ((1 - X) * F)))).coeff 0 =
        c 1 0 := by
  classical
  intro F
  have hdist : (1 - (X : RatFunc K)) * F = ∑ ξ ∈ S, (1 - X) *
      ∑ m ∈ Finset.range (N + 1), c ξ m • ((1 - C ξ * X) ^ (m + 1))⁻¹ :=
    Finset.mul_sum _ _ _
  have hplus : polarPlusProj K ((1 - X) * F) = 0 := by
    rw [hdist, map_sum, Finset.sum_congr rfl fun ξ hξ ↦
      polarPlusProj_one_sub_X_mul_poleSum (fun h ↦ h0 (h ▸ hξ)) N (c ξ),
      ← map_sum, hsum, map_zero]
  refine ⟨hplus, ?_⟩
  rw [hdist, map_sum, map_sum, map_sum, HahnSeries.coeff_sum, ← Finset.add_sum_erase _ _ h1]
  have h_at_one : (LaurentSeries.integralProj K (locAtOneHom (polarMinusProj K ((1 - X) *
      ∑ m ∈ Finset.range (N + 1), c 1 m • ((1 - C 1 * X) ^ (m + 1))⁻¹)))).coeff 0 = 0 := by
    simp only [map_one, one_mul]
    rw [(one_sub_X_mul_poleSum_at_one N (c 1)).2.2.2.2, HahnSeries.coeff_zero]
  have h_rest : ∀ ξ ∈ S.erase 1, (LaurentSeries.integralProj K (locAtOneHom (polarMinusProj K
      ((1 - X) * ∑ m ∈ Finset.range (N + 1),
        c ξ m • ((1 - C ξ * X) ^ (m + 1))⁻¹)))).coeff 0 = -ξ⁻¹ * c ξ 0 := fun ξ hξ ↦
    (locAtOneHom_polarMinusProj_one_sub_X_mul_poleSum
      (fun h ↦ h0 (h ▸ Finset.mem_of_mem_erase hξ)) (Finset.ne_of_mem_erase hξ) N (c ξ)).2.2.1
  rw [h_at_one, zero_add, Finset.sum_congr rfl h_rest]
  have hsum_split := Finset.add_sum_erase S (fun ξ ↦ ξ⁻¹ * c ξ 0) h1
  rw [hsum, inv_one, one_mul] at hsum_split
  rw [show ∑ x ∈ S.erase 1, -x⁻¹ * c x 0 = -∑ x ∈ S.erase 1, x⁻¹ * c x 0 by simp [neg_mul]]
  linear_combination -hsum_split

end ShiftedPoleReduction

end PaperLib.RatFunc
