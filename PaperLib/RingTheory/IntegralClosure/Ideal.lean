/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Filtration.IntegralClosure
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Polynomial.IsIntegral
import TauCeti.RingTheory.Valuation.Integral.OfValuationLeOne
import TauCeti.RingTheory.Valuation.ValuativeRel.Comap

/-!
# Integral Closure of Ideals, Northcott–Rees Reductions, and Valuative Criteria

For an ideal `I` of a commutative ring `R`, an element `x : R` is integral over `I` when it
satisfies a monic homogeneous equation `x ^ (n + 1) + ∑ k ∈ range (n + 1), a k * x ^ (n - k) = 0`
with `a k ∈ I ^ (k + 1)`. Extending `Ideal.integralClosureIdeal` and
`Ideal.IsIntegrallyClosedIdeal` from `PaperLib.RingTheory.Filtration.IntegralClosure`, this
module establishes the equivalence between homogeneous integral equations over `I` and integrality
of `Polynomial.monomial 1 x` over `reesAlgebra I`, proves radical, preimage, and multiplicative
containment laws for ideal integral closures, develops Northcott–Rees ideal reductions and their
equivalence with integral closure equality for finitely generated ideals, proves the Rees–Wedhorn
valuative criterion via `ValuativeRel`, and constructs the bivariate monomial witness in
`MvPolynomial (Fin 2) ℚ` separating `J ⊂ J.integralClosureIdeal ⊂ J.radical`.

## Main declarations

* `Ideal.IsIntegralOverIdeal`, `Ideal.isIntegralOverIdeal_iff_isIntegral_reesAlgebra`,
  `Ideal.mem_integralClosureIdeal_iff_isIntegralOverIdeal`: homogeneous polynomial integral
  dependence over an ideal and its equivalence with Rees algebra integrality.
* `Ideal.integralClosureIdeal_le_radical`, `Ideal.IsRadical.isIntegrallyClosedIdeal`,
  `Ideal.IsPrime.isIntegrallyClosedIdeal`, `Ideal.isIntegrallyClosedIdeal_radical`,
  `Ideal.map_integralClosureIdeal_le_integralClosureIdeal_map`,
  `Ideal.integralClosureIdeal_comap_le`, `Ideal.IsIntegrallyClosedIdeal.comap`,
  `Ideal.integralClosureIdeal_mul_le`, `Ideal.mul_integralClosureIdeal_le`,
  `Ideal.integralClosureIdeal_mul_integralClosureIdeal_le`, `Ideal.integralClosureIdeal_pow_le`:
  radical, preimage, and multiplicative closure laws for `Ideal.integralClosureIdeal`.
* `Ideal.IsReduction`, `Ideal.IsReduction.refl`, `Ideal.IsReduction.trans`,
  `Ideal.IsReduction.map`, `Ideal.isReduction_iff_le_and_le_integralClosureIdeal`,
  `Ideal.isReduction_iff_integralClosureIdeal_eq`: Northcott–Rees reductions, transitivity without
  finiteness assumptions, ring-homomorphism functoriality, and equivalence with integral closure
  for finitely generated ideals.
* `Ideal.mem_integralClosureIdeal_iff_forall_valuativeRel`: Rees–Wedhorn valuative criterion
  characterizing `x ∈ I.integralClosureIdeal` across all `ValuativeRel R`.
* `Ideal.monomialSquareIdeal`, `Ideal.monomialQuadIdeal`,
  `Ideal.monomialSquareIdeal_lt_monomialQuadIdeal`,
  `Ideal.monomialSquareIdeal_mul_monomialQuadIdeal`,
  `Ideal.isReduction_monomialSquareIdeal_monomialQuadIdeal`,
  `Ideal.not_isIntegrallyClosedIdeal_monomialSquareIdeal`,
  `Ideal.isIntegrallyClosedIdeal_monomialQuadIdeal`,
  `Ideal.integralClosureIdeal_monomialSquareIdeal`,
  `Ideal.monomialSquareIdeal_lt_integralClosureIdeal`,
  `Ideal.integralClosureIdeal_monomialSquareIdeal_lt_radical`: bivariate monomial reduction and
  strict separation witnesses in `MvPolynomial (Fin 2) ℚ`.

## References

* Shiya Duan, Guangjun Zhu, Yijun Cui, Jiaxin Li, *Integral closure and normality of edge ideals
  of some edge-weighted graphs*, arXiv:2308.06016 (2023) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace Ideal

/-! ### Homogeneous integral dependence, Rees algebra correspondence, and permanence -/

section ReesCorrespondenceAndPermanence

variable {R : Type*} [CommRing R]

/-- An element `x : R` is integral over an ideal `I : Ideal R` if it satisfies a monic homogeneous
relation `x ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), a k * x ^ (n - k) = 0` with
`a k ∈ I ^ (k + 1)` for every `k ≤ n`. -/
def IsIntegralOverIdeal (I : Ideal R) (x : R) : Prop :=
  ∃ (n : ℕ) (a : ℕ → R), (∀ k ≤ n, a k ∈ I ^ (k + 1)) ∧
    x ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), a k * x ^ (n - k) = 0

/-- Definitional unfolding of `Ideal.IsIntegralOverIdeal`. -/
lemma isIntegralOverIdeal_def (I : Ideal R) (x : R) :
    I.IsIntegralOverIdeal x =
      (∃ (n : ℕ) (a : ℕ → R), (∀ k ≤ n, a k ∈ I ^ (k + 1)) ∧
        x ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), a k * x ^ (n - k) = 0) := (rfl)

/-- Characterization of `Ideal.IsIntegralOverIdeal` via monic homogeneous integral equations. -/
@[simp, grind =]
lemma isIntegralOverIdeal_iff (I : Ideal R) (x : R) :
    I.IsIntegralOverIdeal x ↔
      ∃ (n : ℕ) (a : ℕ → R), (∀ k ≤ n, a k ∈ I ^ (k + 1)) ∧
        x ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), a k * x ^ (n - k) = 0 := Iff.rfl

/-- An element `x : R` satisfies a monic homogeneous integral equation over `I` if and only if the
linear monomial `Polynomial.monomial 1 x` is integral over `reesAlgebra I`. -/
theorem isIntegralOverIdeal_iff_isIntegral_reesAlgebra (I : Ideal R) (x : R) :
    I.IsIntegralOverIdeal x ↔ IsIntegral (reesAlgebra I) (Polynomial.monomial 1 x) := by
  rw [isIntegralOverIdeal_iff]
  refine ⟨fun ⟨n, a, ha, heq⟩ ↦ ?_, fun ⟨P, hPmonic, hPeval⟩ ↦ ?_⟩
  · let b : Fin (n + 1) → reesAlgebra I := fun j ↦
      ⟨Polynomial.monomial (n - j.val + 1) (a (n - j.val)),
        reesAlgebra.monomial_mem.mpr (ha (n - j.val) (Nat.sub_le n j.val))⟩
    refine ⟨X ^ (n + 1) + ∑ j : Fin (n + 1), C (b j) * X ^ (j : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt b), ?_⟩
    have hfinsum := Fin.sum_univ_eq_sum_range
      (fun j ↦ Polynomial.eval₂ (algebraMap (reesAlgebra I) R[X]) (Polynomial.monomial 1 x)
        (C ⟨Polynomial.monomial (n - j + 1) (a (n - j)),
          reesAlgebra.monomial_mem.mpr (ha (n - j) (Nat.sub_le n j))⟩ * X ^ j)) (n + 1)
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
    change (Polynomial.monomial 1 x) ^ (n + 1) + _ = 0
    rw [hfinsum, Polynomial.monomial_pow, one_mul]
    have hsum :
        ∑ j ∈ Finset.range (n + 1),
          Polynomial.eval₂ (algebraMap (reesAlgebra I) R[X]) (Polynomial.monomial 1 x)
            (C ⟨Polynomial.monomial (n - j + 1) (a (n - j)),
              reesAlgebra.monomial_mem.mpr (ha (n - j) (Nat.sub_le n j))⟩ * X ^ j) =
        Polynomial.monomial (n + 1) (∑ k ∈ Finset.range (n + 1), a k * x ^ (n - k)) := by
      rw [map_sum,
        ← Finset.sum_range_reflect
          (fun k ↦ Polynomial.monomial (n + 1) (a k * x ^ (n - k))) (n + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
        Subalgebra.algebraMap_apply, Polynomial.monomial_pow, one_mul,
        Polynomial.monomial_mul_monomial]
      have hidx1 : n - j + 1 + j = n + 1 := by omega
      have hidx2 : n + 1 - 1 - j = n - j := rfl
      have hidx3 : n - (n - j) = j := by omega
      rw [hidx1, hidx2, hidx3]
    rw [hsum, ← map_add, heq, map_zero]
  · by_cases hsub : Subsingleton R
    · exact ⟨0, 0, fun k _ ↦ zero_mem _, Subsingleton.elim _ 0⟩
    · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsub
      let m := P.natDegree
      have h0 := congr_arg (fun f : R[X] ↦ f.coeff m) hPeval
      rw [Polynomial.coeff_zero, Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff,
        Finset.sum_range_succ] at h0
      have hlead :
          ((algebraMap (reesAlgebra I) R[X] (P.coeff m)) * (Polynomial.monomial 1 x) ^ m).coeff m =
            x ^ m := by
        rw [Subalgebra.algebraMap_apply, hPmonic.coeff_natDegree, OneMemClass.coe_one, one_mul,
          Polynomial.monomial_pow, one_mul, Polynomial.coeff_monomial_same]
      have hsum :
          ∑ i ∈ Finset.range m,
            ((algebraMap (reesAlgebra I) R[X] (P.coeff i)) *
              (Polynomial.monomial 1 x) ^ i).coeff m =
          ∑ i ∈ Finset.range m, ((P.coeff i : R[X]).coeff (m - i)) * x ^ i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        conv_lhs => rw [← Nat.sub_add_cancel (Finset.mem_range.mp hi).le]
        rw [Subalgebra.algebraMap_apply, Polynomial.monomial_pow, one_mul,
          ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, Polynomial.coeff_mul_X_pow,
          Polynomial.coeff_mul_C]
      rw [hlead, hsum] at h0
      have hm0 : m ≠ 0 := by
        intro hm
        rw [hm, Finset.range_zero, Finset.sum_empty, pow_zero, zero_add] at h0
        exact one_ne_zero h0
      obtain ⟨n, hm⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      refine ⟨n, fun k ↦ (P.coeff (n - k) : R[X]).coeff (k +
          1), fun k _ ↦ (P.coeff (n - k)).property _,
        ?_⟩
      have hrefl := Finset.sum_range_reflect
        (fun i ↦ ((P.coeff i : R[X]).coeff (n + 1 - i)) * x ^ i) (n + 1)
      rw [hm] at h0
      rw [add_comm, ← h0]
      congr 1
      rw [← hrefl]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub1 : n + 1 - 1 - k = n - k := rfl
      have hsub2 : n + 1 - (n - k) = k + 1 := by omega
      rw [hsub1, hsub2]

/-- Membership in `I.integralClosureIdeal` is equivalent to `I.IsIntegralOverIdeal`. -/
theorem mem_integralClosureIdeal_iff_isIntegralOverIdeal (I : Ideal R) (x : R) :
    x ∈ I.integralClosureIdeal ↔ I.IsIntegralOverIdeal x := by
  rw [mem_integralClosureIdeal_iff, isIntegralOverIdeal_iff_isIntegral_reesAlgebra]

/-- Every ideal integral closure is contained in the radical: `I.integralClosureIdeal ≤ I.radical`.
-/
theorem integralClosureIdeal_le_radical (I : Ideal R) :
    I.integralClosureIdeal ≤ I.radical := fun x hx ↦ by
  obtain ⟨n, a, ha, heq⟩ := (mem_integralClosureIdeal_iff_isIntegralOverIdeal I x).mp hx
  rw [Ideal.mem_radical_iff]
  refine ⟨n + 1, ?_⟩
  rw [eq_neg_of_add_eq_zero_left heq]
  refine I.neg_mem (Submodule.sum_mem I fun k hk ↦ ?_)
  have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact I.mul_mem_right (x ^ (n - k)) (Ideal.pow_le_self (Nat.succ_ne_zero k) (ha k hkle))

/-- Every radical ideal is integrally closed. -/
theorem IsRadical.isIntegrallyClosedIdeal {I : Ideal R} (hI : I.IsRadical) :
    I.IsIntegrallyClosedIdeal := by
  rw [isIntegrallyClosedIdeal_iff_le]
  exact (integralClosureIdeal_le_radical I).trans hI

/-- Every prime ideal is integrally closed. -/
theorem IsPrime.isIntegrallyClosedIdeal {I : Ideal R} [hI : I.IsPrime] :
    I.IsIntegrallyClosedIdeal :=
  hI.isRadical.isIntegrallyClosedIdeal

/-- For every ideal `I : Ideal R`, its radical `I.radical` is integrally closed. -/
theorem isIntegrallyClosedIdeal_radical (I : Ideal R) : I.radical.IsIntegrallyClosedIdeal :=
  (Ideal.radical_isRadical I).isIntegrallyClosedIdeal

/-- Extending an ideal integral closure along a ring homomorphism `φ : R →+* S` is contained in the
integral closure of the extended ideal. -/
theorem map_integralClosureIdeal_le_integralClosureIdeal_map {S : Type*} [CommRing S]
    (φ : R →+* S) (I : Ideal R) :
    I.integralClosureIdeal.map φ ≤ (I.map φ).integralClosureIdeal := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, mem_integralClosureIdeal_iff_isIntegralOverIdeal]
  obtain ⟨n, a, ha, heq⟩ := (mem_integralClosureIdeal_iff_isIntegralOverIdeal I x).mp hx
  refine ⟨n, fun k ↦ φ (a k), fun k hk ↦ ?_, ?_⟩
  · rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem φ (ha k hk)
  · have hφ := congr_arg φ heq
    simpa only [map_zero, map_add, map_pow, map_sum, map_mul] using hφ

/-- The integral closure of a preimage ideal `K.comap φ` is contained in the preimage of
`K.integralClosureIdeal`. -/
theorem integralClosureIdeal_comap_le {S : Type*} [CommRing S] (φ : R →+* S) (K : Ideal S) :
    (K.comap φ).integralClosureIdeal ≤ K.integralClosureIdeal.comap φ := by
  rw [← Ideal.map_le_iff_le_comap]
  exact (map_integralClosureIdeal_le_integralClosureIdeal_map φ (K.comap φ)).trans
    (integralClosureIdeal_mono Ideal.map_comap_le)

/-- Integrally closed ideals are closed under preimages along arbitrary ring homomorphisms. -/
theorem IsIntegrallyClosedIdeal.comap {S : Type*} [CommRing S] (φ : R →+* S) (K : Ideal S)
    [hK : K.IsIntegrallyClosedIdeal] :
    (K.comap φ).IsIntegrallyClosedIdeal := by
  rw [isIntegrallyClosedIdeal_iff_le]
  exact (integralClosureIdeal_comap_le φ K).trans_eq (by rw [hK.integralClosureIdeal_eq])

/-- Left-hand multiplicative containment `I.integralClosureIdeal * J ≤ (I * J).integralClosureIdeal`
for ideals `I, J : Ideal R`. -/
theorem integralClosureIdeal_mul_le (I J : Ideal R) :
    I.integralClosureIdeal * J ≤ (I * J).integralClosureIdeal := by
  rw [Submodule.mul_le]
  intro x hx y hy
  rw [mem_integralClosureIdeal_iff_isIntegralOverIdeal] at hx ⊢
  obtain ⟨n, a, ha, heq⟩ := hx
  refine ⟨n, fun k ↦ a k * y ^ (k + 1), fun k hk ↦ ?_, ?_⟩
  · rw [mul_pow]
    exact Ideal.mul_mem_mul (ha k hk) (Ideal.pow_mem_pow hy (k + 1))
  · calc
      (x * y) ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), a k * y ^ (k + 1) * (x * y) ^ (n - k)
        = (x ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), a k * x ^ (n - k)) * y ^ (n + 1) := by
          rw [add_mul, mul_pow, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hypow : y ^ (n + 1) = y ^ (k + 1) * y ^ (n - k) := by
            rw [← pow_add]
            congr 1
            omega
          rw [mul_pow, hypow]
          ring
      _ = 0 := by rw [heq, zero_mul]

/-- Right-hand multiplicative containment
`I * J.integralClosureIdeal ≤ (I * J).integralClosureIdeal` for ideals `I, J : Ideal R`. -/
theorem mul_integralClosureIdeal_le (I J : Ideal R) :
    I * J.integralClosureIdeal ≤ (I * J).integralClosureIdeal := by
  rw [mul_comm I, mul_comm I J]
  exact integralClosureIdeal_mul_le J I

/-- Multiplicative submultiplicativity of ideal integral closure:
`I.integralClosureIdeal * J.integralClosureIdeal ≤ (I * J).integralClosureIdeal`. -/
theorem integralClosureIdeal_mul_integralClosureIdeal_le (I J : Ideal R) :
    I.integralClosureIdeal * J.integralClosureIdeal ≤ (I * J).integralClosureIdeal :=
  calc
    I.integralClosureIdeal * J.integralClosureIdeal
      ≤ (I * J.integralClosureIdeal).integralClosureIdeal :=
        integralClosureIdeal_mul_le I J.integralClosureIdeal
    _ ≤ (I * J).integralClosureIdeal.integralClosureIdeal :=
        integralClosureIdeal_mono (mul_integralClosureIdeal_le I J)
    _ = (I * J).integralClosureIdeal := integralClosureIdeal_idem (I * J)

/-- Power containment for ideal integral closure:
`I.integralClosureIdeal ^ n ≤ (I ^ n).integralClosureIdeal` for every `n : ℕ`. -/
theorem integralClosureIdeal_pow_le (I : Ideal R) (n : ℕ) :
    I.integralClosureIdeal ^ n ≤ (I ^ n).integralClosureIdeal := by
  induction n with
  | zero => simp [Ideal.one_eq_top]
  | succ n ih =>
    calc
      I.integralClosureIdeal ^ (n + 1)
        = I.integralClosureIdeal ^ n * I.integralClosureIdeal := pow_succ _ _
      _ ≤ (I ^ n).integralClosureIdeal * I.integralClosureIdeal := Ideal.mul_mono_left ih
      _ ≤ (I ^ n * I).integralClosureIdeal :=
          integralClosureIdeal_mul_integralClosureIdeal_le (I ^ n) I
      _ = (I ^ (n + 1)).integralClosureIdeal := by rw [← pow_succ]

end ReesCorrespondenceAndPermanence

/-! ### Northcott–Rees reductions and integral closure equivalence -/

section NorthcottReesReductions

variable {R : Type*} [CommRing R]

/-- An ideal `J` is a Northcott–Rees reduction of `I` if `J ≤ I` and `J * I ^ n = I ^ (n + 1)` for
some `n : ℕ`. -/
def IsReduction (J I : Ideal R) : Prop :=
  J ≤ I ∧ ∃ n : ℕ, J * I ^ n = I ^ (n + 1)

/-- Definitional unfolding of `Ideal.IsReduction`. -/
lemma isReduction_def (J I : Ideal R) :
    J.IsReduction I = (J ≤ I ∧ ∃ n : ℕ, J * I ^ n = I ^ (n + 1)) := (rfl)

/-- Unfolding characterization of `Ideal.IsReduction`. -/
@[simp, grind =]
lemma isReduction_iff (J I : Ideal R) :
    J.IsReduction I ↔ J ≤ I ∧ ∃ n : ℕ, J * I ^ n = I ^ (n + 1) := Iff.rfl

/-- If `J` is a reduction of `I`, then `J ≤ I`. -/
lemma IsReduction.le {J I : Ideal R} (h : J.IsReduction I) : J ≤ I := h.1

/-- If `J` is a reduction of `I`, then `J * I ^ n = I ^ (n + 1)` for some `n : ℕ`. -/
lemma IsReduction.exists_mul_pow_eq {J I : Ideal R} (h : J.IsReduction I) :
    ∃ n : ℕ, J * I ^ n = I ^ (n + 1) := h.2

/-- Every ideal `I : Ideal R` is a reduction of itself. -/
theorem IsReduction.refl (I : Ideal R) : I.IsReduction I :=
  ⟨le_rfl, 0, by simp⟩

/-- Persistence of reduction stabilization: if `J * I ^ n₀ = I ^ (n₀ + 1)`, then
`J * I ^ n = I ^ (n + 1)` for every `n ≥ n₀`. -/
theorem IsReduction.mul_pow_eq_of_ge {J I : Ideal R} {n₀ : ℕ}
    (hn₀ : J * I ^ n₀ = I ^ (n₀ + 1)) {n : ℕ} (hn : n ≥ n₀) :
    J * I ^ n = I ^ (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  calc
    J * I ^ (n₀ + k) = J * I ^ n₀ * I ^ k := by rw [pow_add, mul_assoc]
    _ = I ^ (n₀ + 1 + k) := by rw [hn₀, ← pow_add]
    _ = I ^ (n₀ + k + 1) := by congr 1; omega

/-- Iterated reduction identity: if `J * I ^ n₀ = I ^ (n₀ + 1)`, then
`J ^ m * I ^ n₀ = I ^ (n₀ + m)` for every `m : ℕ`. -/
theorem IsReduction.pow_mul_pow_eq {J I : Ideal R} {n₀ : ℕ}
    (hn₀ : J * I ^ n₀ = I ^ (n₀ + 1)) (m : ℕ) :
    J ^ m * I ^ n₀ = I ^ (n₀ + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, IsReduction.mul_pow_eq_of_ge hn₀ (Nat.le_add_right n₀ m),
      add_assoc]

/-- Any intermediate ideal `J ≤ K ≤ I` above a reduction `J` of `I` is also a reduction of `I`. -/
theorem IsReduction.of_le_of_le {J K I : Ideal R} (hJ : J.IsReduction I) (hJK : J ≤ K)
    (hKI : K ≤ I) : K.IsReduction I := by
  obtain ⟨n, hn⟩ := hJ.exists_mul_pow_eq
  refine ⟨hKI, n, le_antisymm ?_ ?_⟩
  · calc
      K * I ^ n ≤ I * I ^ n := Ideal.mul_mono_left hKI
      _ = I ^ (n + 1) := (pow_succ' I n).symm
  · rw [← hn]
    exact Ideal.mul_mono_left hJK

/-- Transitivity of Northcott–Rees ideal reductions over arbitrary commutative rings (without any
finite-generation hypothesis). -/
theorem IsReduction.trans {J K I : Ideal R} (hJK : J.IsReduction K) (hKI : K.IsReduction I) :
    J.IsReduction I := by
  obtain ⟨m, hm⟩ := hJK.exists_mul_pow_eq
  obtain ⟨n, hn⟩ := hKI.exists_mul_pow_eq
  have hJI : J ≤ I := hJK.le.trans hKI.le
  refine ⟨hJI, n + m, le_antisymm ?_ ?_⟩
  · calc
      J * I ^ (n + m) ≤ I * I ^ (n + m) := Ideal.mul_mono_left hJI
      _ = I ^ (n + m + 1) := (pow_succ' I (n + m)).symm
  · calc
      I ^ (n + m + 1) = K ^ (m + 1) * I ^ n :=
        (IsReduction.pow_mul_pow_eq hn (m + 1)).symm
      _ = J * K ^ m * I ^ n := by rw [hm]
      _ ≤ J * I ^ m * I ^ n :=
        Ideal.mul_mono_left (Ideal.mul_mono_right (Ideal.pow_right_mono hKI.le m))
      _ = J * I ^ (n + m) := by rw [mul_assoc, ← pow_add, add_comm m n]

/-- Extending a reduction `J.IsReduction I` along a ring homomorphism `φ : R →+* S` yields a
reduction `(J.map φ).IsReduction (I.map φ)`. -/
theorem IsReduction.map {S : Type*} [CommRing S] (φ : R →+* S) {J I : Ideal R}
    (h : J.IsReduction I) :
    (J.map φ).IsReduction (I.map φ) := by
  obtain ⟨hle, n, hn⟩ := h
  refine ⟨Ideal.map_mono hle, n, ?_⟩
  rw [← Ideal.map_pow, ← Ideal.map_mul, hn, Ideal.map_pow]

/-- Northcott–Rees theorem: when `I : Ideal R` is finitely generated, `J` is a reduction of `I` if
and only if `J ≤ I` and `I ≤ J.integralClosureIdeal`. -/
theorem isReduction_iff_le_and_le_integralClosureIdeal {J I : Ideal R} (hI : I.FG) :
    J.IsReduction I ↔ J ≤ I ∧ I ≤ J.integralClosureIdeal := by
  refine ⟨fun h ↦ ⟨h.le, ?_⟩, fun ⟨hJI, hIJ⟩ ↦ ?_⟩
  · obtain ⟨n₀, hn₀⟩ := h.exists_mul_pow_eq
    let F : ℕ → Ideal R := fun n ↦ I ^ n
    have hstable : IsStableMulFiltration J F :=
      { toIsMulFiltration := inferInstance
        le_one := by simpa only [F, pow_one] using h.le
        exists_mul_eq := ⟨n₀, fun n hn ↦ IsReduction.mul_pow_eq_of_ge hn₀ hn⟩ }
    have h1 := @IsStableMulFiltration.one_le_integralClosureIdeal_of_fg R _ J F hstable
      (fun i ↦ hI.pow)
    simpa only [F, pow_one] using h1
  · let F : ℕ → Ideal R := fun n ↦ I ^ n
    have hJI1 : J ≤ F 1 := by simpa only [F, pow_one] using hJI
    let A : Subalgebra (reesAlgebra J) R[X] := reesSubalgebraOver F hJI1
    obtain ⟨s, hs⟩ := hI
    let S : Set R[X] := (Polynomial.monomial 1) '' (s : Set R)
    have hA_eq : Algebra.adjoin (reesAlgebra J) S = A := by
      refine le_antisymm (Algebra.adjoin_le ?_) (fun f hf ↦ ?_)
      · rintro _ ⟨a, ha, rfl⟩
        rw [SetLike.mem_coe, monomial_mem_reesSubalgebraOver_iff]
        dsimp only [F]
        rw [pow_one, ← hs]
        exact Ideal.subset_span ha
      · have hf_rees : f ∈ reesAlgebra I := (mem_reesSubalgebraOver_iff F hJI1 f).mp hf
        have hR_le : reesAlgebra I ≤ (Algebra.adjoin (reesAlgebra J) S).restrictScalars R := by
          have hmap : (Submodule.map (Polynomial.monomial 1 : R →ₗ[R] R[X])
              (Ideal.span (s : Set R)) : Set R[X]) = ↑(Submodule.span R S) := by
            rw [Ideal.span, Submodule.map_span]
          rw [← adjoin_monomial_eq_reesAlgebra, ← hs, hmap, Algebra.adjoin_span,
            Algebra.adjoin_le_iff]
          exact Algebra.subset_adjoin
        exact hR_le hf_rees
    have hS_int : ∀ g ∈ S, IsIntegral (reesAlgebra J) g := by
      rintro _ ⟨a, ha, rfl⟩
      exact (mem_integralClosureIdeal_iff J a).mp (hIJ (hs ▸ Ideal.subset_span ha))
    have hA_fg : A.toSubmodule.FG := by
      rw [← hA_eq]
      exact fg_adjoin_of_finite (s.finite_toSet.image (Polynomial.monomial 1)) hS_int
    obtain ⟨T, hT⟩ := hA_fg
    let N : ℕ := T.sup Polynomial.natDegree
    refine ⟨hJI, N, le_antisymm ?_ (fun y hy ↦ ?_)⟩
    · exact (Ideal.mul_mono_left hJI).trans_eq (pow_succ' I N).symm
    · have hy_mem : Polynomial.monomial (N + 1) y ∈ Submodule.span (reesAlgebra J) (T : Set R[X]) :=
        by
        rw [hT, Subalgebra.mem_toSubmodule, monomial_mem_reesSubalgebraOver_iff]
        exact hy
      have hcoeff : ∀ {p : R[X]}, p ∈ Submodule.span (reesAlgebra J) (T : Set R[X]) →
          p.coeff (N + 1) ∈ J * I ^ N := fun {p} hp ↦ by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
        · intro g hg
          have hdeg : g.natDegree < N + 1 :=
            Nat.lt_succ_of_le (Finset.le_sup (f := Polynomial.natDegree) hg)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
          exact zero_mem _
        · rw [Polynomial.coeff_zero]
          exact zero_mem _
        · intro p₁ p₂ _ _ hp₁ hp₂
          rw [Polynomial.coeff_add]
          exact add_mem hp₁ hp₂
        · intro q p hpA hp_ih
          rw [Subalgebra.smul_def, smul_eq_mul, Polynomial.coeff_mul]
          refine Submodule.sum_mem _ fun ab hab ↦ ?_
          have hab_eq : ab.1 + ab.2 = N + 1 := Finset.mem_antidiagonal.mp hab
          rcases eq_or_ne ab.1 0 with ha0 | ha_pos
          · have hb : ab.2 = N + 1 := by omega
            rw [hb]
            exact (J * I ^ N).mul_mem_left (q.val.coeff ab.1) hp_ih
          · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ha_pos
            have hq_mem : q.val.coeff ab.1 ∈ J * I ^ k := by
              have hqk : q.val.coeff (k + 1) ∈ J * J ^ k := by
                rw [← pow_succ']
                exact q.property (k + 1)
              rw [hk]
              exact Ideal.mul_mono_right (Ideal.pow_right_mono hJI k) hqk
            have hp_mem : p.coeff ab.2 ∈ I ^ ab.2 := by
              rw [hT, Subalgebra.mem_toSubmodule, mem_reesSubalgebraOver_iff] at hpA
              exact hpA ab.2
            have hmul : q.val.coeff ab.1 * p.coeff ab.2 ∈ J * I ^ k * I ^ ab.2 :=
              Ideal.mul_mem_mul hq_mem hp_mem
            have hsum_idx : k + ab.2 = N := by omega
            rwa [mul_assoc, ← pow_add, hsum_idx] at hmul
      simpa only [Polynomial.coeff_monomial_same] using hcoeff hy_mem

/-- For `J ≤ I` with `I : Ideal R` finitely generated, `J` is a reduction of `I` if and only if
`J.integralClosureIdeal = I.integralClosureIdeal`. -/
theorem isReduction_iff_integralClosureIdeal_eq {J I : Ideal R} (hJI : J ≤ I) (hI : I.FG) :
    J.IsReduction I ↔ J.integralClosureIdeal = I.integralClosureIdeal := by
  rw [isReduction_iff_le_and_le_integralClosureIdeal hI, and_iff_right hJI]
  refine ⟨fun hIJ ↦ le_antisymm (integralClosureIdeal_mono hJI) ?_, fun heq ↦ ?_⟩
  · exact (integralClosureIdeal_mono hIJ).trans_eq (integralClosureIdeal_idem J)
  · exact (le_integralClosureIdeal I).trans_eq heq.symm

end NorthcottReesReductions

/-! ### Rees–Wedhorn valuative criterion for integral closure of ideals -/

section ValuativeCriterion

variable {R : Type*} [CommRing R]

private lemma exists_mem_and_valuation_le_pow {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (w : Valuation R Γ₀) (I : Ideal R) {m : ℕ} {c : R} (hc : c ∈ I ^ (m + 1)) :
    ∃ b ∈ I, w c ≤ w b ^ (m + 1) := by
  induction m generalizing c with
  | zero =>
    simp_rw [zero_add, pow_one] at hc ⊢
    exact ⟨c, hc, le_rfl⟩
  | succ m ih =>
    rw [pow_succ'] at hc
    refine Submodule.mul_induction_on hc (fun r hr s hs ↦ ?_) (fun s₁ s₂ ih₁ ih₂ ↦ ?_)
    · obtain ⟨b, hb, hws⟩ := ih hs
      rcases le_total (w r) (w b) with hrb | hbr
      · refine ⟨b, hb, ?_⟩
        calc
          w (r * s) = w r * w s := w.map_mul r s
          _ ≤ w b * w b ^ (m + 1) := mul_le_mul' hrb hws
          _ = w b ^ (m + 2) := (pow_succ' (w b) (m + 1)).symm
      · refine ⟨r, hr, ?_⟩
        calc
          w (r * s) = w r * w s := w.map_mul r s
          _ ≤ w r * w b ^ (m + 1) := mul_le_mul' le_rfl hws
          _ ≤ w r * w r ^ (m + 1) := mul_le_mul' le_rfl (pow_le_pow_left hbr (m + 1))
          _ = w r ^ (m + 2) := (pow_succ' (w r) (m + 1)).symm
    · obtain ⟨b₁, hb₁, hw₁⟩ := ih₁
      obtain ⟨b₂, hb₂, hw₂⟩ := ih₂
      rcases le_total (w b₁) (w b₂) with hb₁₂ | hb₂₁
      · exact ⟨b₂, hb₂, w.map_add_le (hw₁.trans (pow_le_pow_left hb₁₂ (m + 2))) hw₂⟩
      · exact ⟨b₁, hb₁, w.map_add_le hw₁ (hw₂.trans (pow_le_pow_left hb₂₁ (m + 2)))⟩

/-- Rees–Wedhorn valuative criterion: an element `x : R` belongs to `I.integralClosureIdeal` if and
only if for every valuative relation `v : ValuativeRel R` there exists `a ∈ I` with `v.vle x a`. -/
theorem mem_integralClosureIdeal_iff_forall_valuativeRel (I : Ideal R) (x : R) :
    x ∈ I.integralClosureIdeal ↔ ∀ v : ValuativeRel R, ∃ a ∈ I, v.vle x a := by
  refine ⟨fun hx v ↦ ?_, fun hv ↦ ?_⟩
  · let _ : ValuativeRel R := v
    let w := ValuativeRel.valuation R
    obtain ⟨n, c, hc, heq⟩ := (mem_integralClosureIdeal_iff_isIntegralOverIdeal I x).mp hx
    choose b hb hwb using fun k : Fin (n + 1) ↦
      exists_mem_and_valuation_le_pow w I (hc k.val (Nat.lt_succ_iff.mp k.isLt))
    obtain ⟨k₀, -, hk₀⟩ :=
      Finset.exists_max_image Finset.univ (fun k : Fin (n + 1) ↦ w (b k)) ⟨0, Finset.mem_univ 0⟩
    refine ⟨b k₀, hb k₀, w.vle_iff_le.mpr ?_⟩
    by_contra! hlt
    have hwx_pos : 0 < w x := zero_le.trans_lt hlt
    have hsum_lt :
        w (∑ k ∈ Finset.range (n + 1), c k * x ^ (n - k)) < w x ^ (n + 1) := by
      refine w.map_sum_lt' (pow_pos hwx_pos (n + 1)) fun k hk ↦ ?_
      let k' : Fin (n + 1) := ⟨k, Finset.mem_range.mp hk⟩
      have hkle : k ≤ n := Nat.lt_succ_iff.mp k'.isLt
      have hbk_le : w (b k') ≤ w (b k₀) := hk₀ k' (Finset.mem_univ k')
      have hpow_lt : w (b k₀) ^ (k + 1) < w x ^ (k + 1) :=
        pow_lt_pow_left₀ hlt zero_le (Nat.succ_ne_zero k)
      calc
        w (c k * x ^ (n - k)) = w (c k) * w x ^ (n - k) := by rw [w.map_mul, w.map_pow]
        _ ≤ w (b k₀) ^ (k + 1) * w x ^ (n - k) :=
          mul_le_mul' ((hwb k').trans (pow_le_pow_left hbk_le (k + 1))) le_rfl
        _ < w x ^ (k + 1) * w x ^ (n - k) :=
          mul_lt_mul_of_pos_right hpow_lt (pow_pos hwx_pos (n - k))
        _ = w x ^ (n + 1) := by
          rw [← pow_add]
          congr 1
          omega
    have hwx_eq :
        w x ^ (n + 1) = w (∑ k ∈ Finset.range (n + 1), c k * x ^ (n - k)) := by
      rw [← w.map_pow, eq_neg_of_add_eq_zero_left heq, w.map_neg]
    exact lt_irrefl _ (hwx_eq.trans_lt hsum_lt)
  · rw [mem_integralClosureIdeal_iff]
    exact TauCeti.isIntegral_of_forall_valuation_le_one (B := (reesAlgebra I).toSubring)
      fun w hw ↦ by
        obtain ⟨a, ha, hxa⟩ := hv (ValuativeRel.comap Polynomial.C w)
        rw [ValuativeRel.comap_vle] at hxa
        have hxaX : w.vle (Polynomial.monomial 1 x) (Polynomial.monomial 1 a) := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
          exact w.mul_vle_mul_left hxa Polynomial.X
        have ha1 : w.vle (Polynomial.monomial 1 a) 1 :=
          hw _ (reesAlgebra.monomial_mem.mpr (by rwa [pow_one]))
        exact w.vle_trans hxaX ha1

end ValuativeCriterion

/-! ### Monomial reduction and strict separation witnesses in `MvPolynomial (Fin 2) ℚ` -/

section MonomialWitnesses

/-- The square-monomial ideal `(X₀², X₁²)` in `MvPolynomial (Fin 2) ℚ`. -/
noncomputable def monomialSquareIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2}

/-- Definitional unfolding of `Ideal.monomialSquareIdeal`. -/
lemma monomialSquareIdeal_def :
    monomialSquareIdeal =
      Ideal.span {MvPolynomial.X (0 : Fin 2) ^ 2, MvPolynomial.X (1 : Fin 2) ^ 2} := (rfl)

/-- The homogeneous degree-two monomial ideal `(X₀², X₀ X₁, X₁²)` in `MvPolynomial (Fin 2) ℚ`. -/
noncomputable def monomialQuadIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2}

/-- Definitional unfolding of `Ideal.monomialQuadIdeal`. -/
lemma monomialQuadIdeal_def :
    monomialQuadIdeal =
      Ideal.span
        {MvPolynomial.X (0 : Fin 2) ^ 2,
         MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2),
         MvPolynomial.X (1 : Fin 2) ^ 2} := (rfl)

/-- Inclusion `(X₀², X₁²) ≤ (X₀², X₀ X₁, X₁²)` in `MvPolynomial (Fin 2) ℚ`. -/
theorem monomialSquareIdeal_le_monomialQuadIdeal :
    monomialSquareIdeal ≤ monomialQuadIdeal :=
  Ideal.span_mono
    (by intro f hf; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf ⊢; tauto)

/-- The mixed quadratic monomial `X₀ X₁` does not belong to `monomialSquareIdeal = (X₀², X₁²)`. -/
theorem X_zero_mul_X_one_notMem_monomialSquareIdeal :
    MvPolynomial.X 0 * MvPolynomial.X 1 ∉ monomialSquareIdeal := by
  intro hmem
  rw [monomialSquareIdeal_def, Ideal.mem_span_pair] at hmem
  obtain ⟨f, g, hfg⟩ := hmem
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hd0 : (f * MvPolynomial.X 0 ^ 2).coeff d = 0 := by
    have hmem0 : (0 : Fin 2) ∈ d.support := by simp [d]
    have hsub0 : d - Finsupp.single 0 1 = Finsupp.single 1 1 := add_tsub_cancel_left _ _
    rw [sq, ← mul_assoc, MvPolynomial.coeff_mul_X', ite_eq_left hmem0, hsub0,
      MvPolynomial.coeff_mul_X']
    simp
  have hd1 : (g * MvPolynomial.X 1 ^ 2).coeff d = 0 := by
    have hmem1 : (1 : Fin 2) ∈ d.support := by simp [d]
    have hsub1 : d - Finsupp.single 1 1 = Finsupp.single 0 1 := add_tsub_cancel_right _ _
    rw [sq, ← mul_assoc, MvPolynomial.coeff_mul_X', ite_eq_left hmem1, hsub1,
      MvPolynomial.coeff_mul_X']
    simp
  have hd : (f * MvPolynomial.X 0 ^ 2 + g * MvPolynomial.X 1 ^ 2).coeff d = 0 := by
    rw [← MvPolynomial.lcoeff_apply, map_add, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply,
      hd0, hd1, add_zero]
  have hxy : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ).coeff d = 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]
  rw [hfg, hxy] at hd
  exact one_ne_zero hd

/-- Strict inclusion `monomialSquareIdeal < monomialQuadIdeal` in `MvPolynomial (Fin 2) ℚ`. -/
theorem monomialSquareIdeal_lt_monomialQuadIdeal :
    monomialSquareIdeal < monomialQuadIdeal :=
  lt_of_le_of_ne monomialSquareIdeal_le_monomialQuadIdeal fun heq ↦
    X_zero_mul_X_one_notMem_monomialSquareIdeal
      (heq ▸ Ideal.subset_span (by simp))

/-- Reduction relation `monomialSquareIdeal * monomialQuadIdeal = monomialQuadIdeal ^ 2`. -/
theorem monomialSquareIdeal_mul_monomialQuadIdeal :
    monomialSquareIdeal * monomialQuadIdeal = monomialQuadIdeal ^ 2 := by
  refine le_antisymm ?_ ?_
  · rw [sq]
    exact Ideal.mul_mono_left monomialSquareIdeal_le_monomialQuadIdeal
  · conv_lhs => rw [sq, monomialQuadIdeal_def, Ideal.span_mul_span]
    rw [Ideal.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    dsimp only
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    have hx0 : MvPolynomial.X 0 ^ 2 ∈ monomialSquareIdeal := Ideal.subset_span (by simp)
    have hx1 : MvPolynomial.X 1 ^ 2 ∈ monomialSquareIdeal := Ideal.subset_span (by simp)
    have hxyQ : MvPolynomial.X 0 * MvPolynomial.X 1 ∈ monomialQuadIdeal :=
      Ideal.subset_span (by simp)
    have hbQ : b ∈ monomialQuadIdeal := by
      rcases hb with rfl | rfl | rfl <;> exact Ideal.subset_span (by simp)
    rcases ha with rfl | rfl | rfl
    · exact Ideal.mul_mem_mul hx0 hbQ
    · rcases hb with rfl | rfl | rfl
      · rw [mul_comm (MvPolynomial.X (R := ℚ) (0 : Fin 2) * MvPolynomial.X 1)]
        exact Ideal.mul_mem_mul hx0 hxyQ
      · have hsq :
            (MvPolynomial.X (R := ℚ) (0 : Fin 2) * MvPolynomial.X 1) *
              (MvPolynomial.X 0 * MvPolynomial.X 1) =
              MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 := by ring
        rw [hsq]
        exact Ideal.mul_mem_mul hx0 (monomialSquareIdeal_le_monomialQuadIdeal hx1)
      · rw [mul_comm (MvPolynomial.X (R := ℚ) (0 : Fin 2) * MvPolynomial.X 1)]
        exact Ideal.mul_mem_mul hx1 hxyQ
    · exact Ideal.mul_mem_mul hx1 hbQ

/-- `monomialSquareIdeal` is a Northcott–Rees reduction of `monomialQuadIdeal`. -/
theorem isReduction_monomialSquareIdeal_monomialQuadIdeal :
    monomialSquareIdeal.IsReduction monomialQuadIdeal :=
  ⟨monomialSquareIdeal_le_monomialQuadIdeal, 1,
    by rw [pow_one, monomialSquareIdeal_mul_monomialQuadIdeal]⟩

/-- The mixed monomial `X₀ X₁` belongs to `monomialSquareIdeal.integralClosureIdeal`. -/
theorem X_zero_mul_X_one_mem_integralClosureIdeal_monomialSquareIdeal :
    MvPolynomial.X 0 * MvPolynomial.X 1 ∈ monomialSquareIdeal.integralClosureIdeal := by
  refine pow_mem_pow_imp_mem_integralClosureIdeal (n := 2) (by decide) ?_
  rw [mul_pow, sq]
  exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))

/-- Positive witness for `Ideal.IsIntegralOverIdeal`: `X₀ X₁` is integral over
`monomialSquareIdeal`. -/
theorem isIntegralOverIdeal_X_zero_mul_X_one_monomialSquareIdeal :
    monomialSquareIdeal.IsIntegralOverIdeal (MvPolynomial.X 0 * MvPolynomial.X 1) :=
  (mem_integralClosureIdeal_iff_isIntegralOverIdeal _ _).mp
    X_zero_mul_X_one_mem_integralClosureIdeal_monomialSquareIdeal

/-- The ideal `monomialSquareIdeal = (X₀², X₁²)` is not integrally closed. -/
theorem not_isIntegrallyClosedIdeal_monomialSquareIdeal :
    ¬ monomialSquareIdeal.IsIntegrallyClosedIdeal := fun h ↦
  X_zero_mul_X_one_notMem_monomialSquareIdeal
    (h.integralClosureIdeal_eq ▸ X_zero_mul_X_one_mem_integralClosureIdeal_monomialSquareIdeal)

private lemma monomialQuadIdeal_eq_comap_inf :
    monomialQuadIdeal =
      (Ideal.span {(Polynomial.X ^ 2 : ℚ[X])}).comap
          (MvPolynomial.aeval (R := ℚ) (![Polynomial.X, 0] : Fin 2 → ℚ[X])).toRingHom ⊓
        (Ideal.span {(Polynomial.X ^ 2 : ℚ[X])}).comap
          (MvPolynomial.aeval (R := ℚ) (![0, Polynomial.X] : Fin 2 → ℚ[X])).toRingHom := by
  let ψ₀ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ[X] := MvPolynomial.aeval ![Polynomial.X, 0]
  let ψ₁ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ[X] := MvPolynomial.aeval ![0, Polynomial.X]
  let Jt : Ideal ℚ[X] := Ideal.span {Polynomial.X ^ 2}
  have hle : monomialQuadIdeal ≤ Jt.comap ψ₀.toRingHom ⊓ Jt.comap ψ₁.toRingHom := by
    refine le_inf ?_ ?_ <;>
    · rw [monomialQuadIdeal_def, Ideal.span_le]
      rintro _ (rfl | rfl | rfl) <;>
        simp [ψ₀, ψ₁, Jt]
  refine le_antisymm hle fun f hf ↦ ?_
  let l : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.C (f.coeff 0) +
      MvPolynomial.C (f.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
      MvPolynomial.C (f.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1
  let r : MvPolynomial (Fin 2) ℚ := f - l
  have h10_ne_01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
    have h0 := Finsupp.ext_iff.mp h 0
    simp at h0
  have hr_mem : r ∈ monomialQuadIdeal := by
    rw [r.as_sum]
    refine Submodule.sum_mem _ fun d hd ↦ ?_
    have hd_ne : r.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have h0_ne_10 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := Ne.symm (by simp)
    have h0_ne_01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := Ne.symm (by simp)
    have hd0 : d ≠ 0 := by
      rintro rfl
      refine hd_ne ?_
      simp [r, l, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        h0_ne_10, h0_ne_01]
    have hd10 : d ≠ Finsupp.single 0 1 := by
      rintro rfl
      refine hd_ne ?_
      simp [r, l, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        h10_ne_01]
    have hd01 : d ≠ Finsupp.single 1 1 := by
      rintro rfl
      refine hd_ne ?_
      simp [r, l, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        h10_ne_01.symm]
    let c : ℚ := r.coeff d
    change MvPolynomial.monomial d c ∈ monomialQuadIdeal
    by_cases h0 : 2 ≤ d 0
    · have hle0 : Finsupp.single (0 : Fin 2) 2 ≤ d := by
        rw [Finsupp.le_def, Fin.forall_fin_two]
        refine ⟨by simpa only [Finsupp.single_eq_same] using h0, ?_⟩
        rw [Finsupp.single_eq_of_ne (by decide)]
        exact Nat.zero_le _
      have hsplit : d = Finsupp.single 0 2 + (d - Finsupp.single 0 2) :=
        (add_tsub_cancel_of_le hle0).symm
      rw [hsplit, ← one_mul c, ← MvPolynomial.monomial_mul_monomial]
      have hx0_sq :
          MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2) (1 : ℚ) = MvPolynomial.X 0 ^ 2 := by
        rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← Finsupp.single_add]
      rw [hx0_sq]
      exact monomialQuadIdeal.mul_mem_right _ (Ideal.subset_span (by simp))
    · by_cases h1 : 2 ≤ d 1
      · have hle1 : Finsupp.single (1 : Fin 2) 2 ≤ d := by
          rw [Finsupp.le_def, Fin.forall_fin_two]
          refine ⟨?_, by simpa only [Finsupp.single_eq_same] using h1⟩
          rw [Finsupp.single_eq_of_ne (by decide)]
          exact Nat.zero_le _
        have hsplit : d = Finsupp.single 1 2 + (d - Finsupp.single 1 2) :=
          (add_tsub_cancel_of_le hle1).symm
        rw [hsplit, ← one_mul c, ← MvPolynomial.monomial_mul_monomial]
        have hx1_sq :
            MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 2) (1 : ℚ) =
              MvPolynomial.X 1 ^ 2 := by
          rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← Finsupp.single_add]
        rw [hx1_sq]
        exact monomialQuadIdeal.mul_mem_right _ (Ideal.subset_span (by simp))
      · have hd11 : d = Finsupp.single 0 1 + Finsupp.single 1 1 := by
          have hcases : d 0 = 1 ∧ d 1 = 1 := by
            by_contra hnot
            rcases eq_or_ne (d 0) 0 with hz0 | hnz0
            · rcases eq_or_ne (d 1) 0 with hz1 | hnz1
              · exact hd0 (Finsupp.ext_iff.mpr (Fin.forall_fin_two.mpr ⟨hz0, hz1⟩))
              · have hd1_eq : d 1 = 1 := by omega
                exact hd01 (Finsupp.ext_iff.mpr (Fin.forall_fin_two.mpr
                  ⟨by rw [hz0, Finsupp.single_eq_of_ne (by decide)],
                   by rw [hd1_eq, Finsupp.single_eq_same]⟩))
            · rcases eq_or_ne (d 1) 0 with hz1 | hnz1
              · have hd0_eq : d 0 = 1 := by omega
                exact hd10 (Finsupp.ext_iff.mpr (Fin.forall_fin_two.mpr
                  ⟨by rw [hd0_eq, Finsupp.single_eq_same],
                   by rw [hz1, Finsupp.single_eq_of_ne (by decide)]⟩))
              · exact hnot ⟨by omega, by omega⟩
          refine Finsupp.ext_iff.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
          · simp [hcases.1]
          · simp [hcases.2]
        rw [hd11, ← mul_one c, ← zero_add (Finsupp.single 0 1 + Finsupp.single 1 1),
          ← MvPolynomial.monomial_mul_monomial, ← MvPolynomial.C_apply]
        have hxy :
            MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) (1 : ℚ) =
              MvPolynomial.X 0 * MvPolynomial.X 1 := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        rw [hxy]
        exact monomialQuadIdeal.mul_mem_left _ (Ideal.subset_span (by simp))
  have hl_mem : l ∈ Jt.comap ψ₀.toRingHom ⊓ Jt.comap ψ₁.toRingHom := by
    have hsub : l = f - r := by simp [r]
    rw [hsub]
    exact sub_mem hf (hle hr_mem)
  obtain ⟨q₀, hq₀⟩ := Ideal.mem_span_singleton.mp hl_mem.1
  obtain ⟨q₁, hq₁⟩ := Ideal.mem_span_singleton.mp hl_mem.2
  have hc0 : f.coeff 0 = 0 := by
    have h := congr_arg (fun p : ℚ[X] ↦ p.coeff 0) hq₀
    simpa [ψ₀, l, mul_comm (Polynomial.X ^ 2) q₀] using h
  have hc10 : f.coeff (Finsupp.single 0 1) = 0 := by
    have h := congr_arg (fun p : ℚ[X] ↦ p.coeff 1) hq₀
    simpa [ψ₀, l, mul_comm (Polynomial.X ^ 2) q₀, Polynomial.coeff_mul_X_pow'] using h
  have hc01 : f.coeff (Finsupp.single 1 1) = 0 := by
    have h := congr_arg (fun p : ℚ[X] ↦ p.coeff 1) hq₁
    simpa [ψ₁, l, mul_comm (Polynomial.X ^ 2) q₁, Polynomial.coeff_mul_X_pow'] using h
  have hl0 : l = 0 := by simp [l, hc0, hc10, hc01]
  have hfeq : f = r := by simp [r, hl0]
  exact hfeq ▸ hr_mem

/-- The homogeneous degree-two monomial ideal `monomialQuadIdeal = (X₀², X₀ X₁, X₁²)` is integrally
closed in `MvPolynomial (Fin 2) ℚ`. -/
theorem isIntegrallyClosedIdeal_monomialQuadIdeal :
    monomialQuadIdeal.IsIntegrallyClosedIdeal := by
  rw [monomialQuadIdeal_eq_comap_inf]
  let Jt : Ideal ℚ[X] := Ideal.span {Polynomial.X ^ 2}
  let ψ₀ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ[X] := MvPolynomial.aeval ![Polynomial.X, 0]
  let ψ₁ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ[X] := MvPolynomial.aeval ![0, Polynomial.X]
  have : Jt.IsIntegrallyClosedIdeal :=
    isIntegrallyClosedIdeal_span_singleton (Polynomial.X ^ 2 : ℚ[X])
  have : (Jt.comap ψ₀.toRingHom).IsIntegrallyClosedIdeal :=
    IsIntegrallyClosedIdeal.comap ψ₀.toRingHom Jt
  have : (Jt.comap ψ₁.toRingHom).IsIntegrallyClosedIdeal :=
    IsIntegrallyClosedIdeal.comap ψ₁.toRingHom Jt
  exact IsIntegrallyClosedIdeal.inf

/-- The integral closure of `monomialSquareIdeal = (X₀², X₁²)` equals
`monomialQuadIdeal = (X₀², X₀ X₁, X₁²)`. -/
theorem integralClosureIdeal_monomialSquareIdeal :
    monomialSquareIdeal.integralClosureIdeal = monomialQuadIdeal := by
  have hfg : monomialQuadIdeal.FG := Submodule.fg_span (Set.toFinite _)
  rw [(isReduction_iff_integralClosureIdeal_eq monomialSquareIdeal_le_monomialQuadIdeal hfg).mp
    isReduction_monomialSquareIdeal_monomialQuadIdeal]
  exact isIntegrallyClosedIdeal_monomialQuadIdeal.integralClosureIdeal_eq

/-- The linear variable `X₀` belongs to `monomialSquareIdeal.radical`. -/
theorem X_zero_mem_radical_monomialSquareIdeal :
    MvPolynomial.X 0 ∈ monomialSquareIdeal.radical :=
  ⟨2, Ideal.subset_span (by simp)⟩

/-- The linear variable `X₀` does not belong to `monomialSquareIdeal.integralClosureIdeal`. -/
theorem X_zero_notMem_integralClosureIdeal_monomialSquareIdeal :
    MvPolynomial.X 0 ∉ monomialSquareIdeal.integralClosureIdeal := by
  rw [integralClosureIdeal_monomialSquareIdeal, monomialQuadIdeal_eq_comap_inf]
  intro hmem
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem.1
  have hcoeff := congr_arg (fun p : ℚ[X] ↦ p.coeff 1) hq
  simp [mul_comm (Polynomial.X ^ 2) q, Polynomial.coeff_mul_X_pow'] at hcoeff

/-- Negative witness for `Ideal.IsIntegralOverIdeal`: `X₀` is not integral over
`monomialSquareIdeal`. -/
theorem not_isIntegralOverIdeal_X_zero_monomialSquareIdeal :
    ¬ monomialSquareIdeal.IsIntegralOverIdeal (MvPolynomial.X 0) :=
  mt (mem_integralClosureIdeal_iff_isIntegralOverIdeal _ _).mpr
    X_zero_notMem_integralClosureIdeal_monomialSquareIdeal

/-- Strict inclusion `monomialSquareIdeal < monomialSquareIdeal.integralClosureIdeal`. -/
theorem monomialSquareIdeal_lt_integralClosureIdeal :
    monomialSquareIdeal < monomialSquareIdeal.integralClosureIdeal := by
  rw [integralClosureIdeal_monomialSquareIdeal]
  exact monomialSquareIdeal_lt_monomialQuadIdeal

/-- Strict inclusion `monomialSquareIdeal.integralClosureIdeal < monomialSquareIdeal.radical`. -/
theorem integralClosureIdeal_monomialSquareIdeal_lt_radical :
    monomialSquareIdeal.integralClosureIdeal < monomialSquareIdeal.radical :=
  lt_of_le_of_ne (integralClosureIdeal_le_radical monomialSquareIdeal) fun heq ↦
    X_zero_notMem_integralClosureIdeal_monomialSquareIdeal
      (heq ▸ X_zero_mem_radical_monomialSquareIdeal)

/-- Negative witness for `Ideal.IsReduction`: `monomialSquareIdeal` is not a reduction of the
maximal homogeneous ideal `Ideal.span {X₀, X₁}`. -/
theorem not_isReduction_monomialSquareIdeal_span_vars :
    ¬ monomialSquareIdeal.IsReduction (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}) := by
  have hfg : (Ideal.span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1} :
      Ideal (MvPolynomial (Fin 2) ℚ)).FG := Submodule.fg_span (Set.toFinite _)
  rw [isReduction_iff_le_and_le_integralClosureIdeal hfg]
  rintro ⟨-, hle⟩
  exact X_zero_notMem_integralClosureIdeal_monomialSquareIdeal
    (hle (Ideal.subset_span (by simp)))

end MonomialWitnesses

end Ideal
