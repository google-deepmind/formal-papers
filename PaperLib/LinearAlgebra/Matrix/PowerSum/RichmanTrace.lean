module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.LinearAlgebra.Matrix.PowerSum.WittTrace

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Companion-Matrix Trace Realization for Witt Ghost Subrings

This module develops the companion-matrix trace-matching construction needed for Richman's theorem
on matrix `k`-th power sums:

* `Ring.intCast_mem_wittGhostSubring` and `Ring.forall_mem_wittGhostSubring_prime_one_int`: integer
  casts always lie in Richman's Witt ghost subring `Ring.wittGhostSubring p s R`, and over `ℤ` at
  level `s = 1` every integer belongs to `Ring.wittGhostSubring p 1 ℤ`.
* `Matrix.exists_companion_trace_pow_eq_of_mem_wittGhostSubring`: for `2 ≤ k`, any commutative
  ring `R`, and any `c : R` lying in `Ring.wittGhostSubring p (k.factorization p) R` for every
  prime `p ∣ k`, there exists `A : Matrix (Fin k) (Fin k) R` such that `(A ^ k).trace = c`.

## References

* Rakesh Barai, Anuradha S. Garge, *Trace and discriminant criteria for a matrix to be a sum of
  sixth and eighth powers of matrices*, arXiv:2012.13855 (2020) (source licensed under CC BY
  4.0).
-/

public section


open PaperLib PaperLib.Matrix
open BigOperators Finset Polynomial PowerSeries

section GhostInteger

namespace Ring

/-- Every integer cast belongs to `Ring.wittGhostSubring p s R`. -/
theorem intCast_mem_wittGhostSubring (p s : ℕ) {R : Type*} [CommRing R] [Fact p.Prime] (z : ℤ) :
    (z : R) ∈ wittGhostSubring p s R :=
  _root_.intCast_mem (wittGhostSubring p s R) z

/-- For a prime `p`, every integer belongs to `Ring.wittGhostSubring p 1 ℤ`. -/
theorem forall_mem_wittGhostSubring_prime_one_int (p : ℕ) [Fact p.Prime] (z : ℤ) :
    z ∈ wittGhostSubring p 1 ℤ := by
  have hpow : (z : ZMod p) ^ p = (z : ZMod p) := ZMod.pow_card (z : ZMod p)
  have hsub : ((z - z ^ p : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hpow, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
  obtain ⟨y₁, hy₁⟩ := hsub
  rw [mem_wittGhostSubring_iff]
  refine ⟨![z, y₁], ?_⟩
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, Nat.sub_zero, pow_one, one_mul, Matrix.cons_val_zero,
    Fin.val_one, Nat.sub_self, Matrix.cons_val_one]
  linarith

end Ring

end GhostInteger

section CompanionLogDeriv

private noncomputable def revPolySeries {R : Type*} [CommRing R] (k : ℕ) (f : ℕ → R) : R⟦X⟧ :=
  PowerSeries.C 1 + ∑ j ∈ Finset.Icc 1 k, PowerSeries.C (f j) * PowerSeries.X ^ j

private noncomputable def companionPolyFromSeq {R : Type*} [CommRing R] (k : ℕ) (f : ℕ → R) :
    R[X] :=
  Polynomial.X ^ k + ∑ i ∈ Finset.range k, Polynomial.C (f (k - i)) * Polynomial.X ^ i

private lemma companionPolyFromSeq_coeff_of_lt {R : Type*} [CommRing R] (k : ℕ) (f : ℕ → R)
    {i : ℕ} (hi : i < k) :
    (companionPolyFromSeq k f).coeff i = f (k - i) := by
  rw [companionPolyFromSeq, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    ite_eq_right hi.ne, zero_add, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact ite_eq_right hji.symm
  · intro hnot
    exact absurd (Finset.mem_range.mpr hi) hnot

private lemma companionPolyFromSeq_coeff_self {R : Type*} [CommRing R] (k : ℕ) (f : ℕ → R) :
    (companionPolyFromSeq k f).coeff k = 1 := by
  rw [companionPolyFromSeq, Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_left rfl,
    Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  have hzero : (∑ j ∈ Finset.range k, if k = j then f (k - j) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    exact ite_eq_right hj_lt.ne'
  rw [hzero, add_zero]

private lemma companionPolyFromSeq_coeff_of_gt {R : Type*} [CommRing R] (k : ℕ) (f : ℕ → R)
    {i : ℕ} (hi : k < i) :
    (companionPolyFromSeq k f).coeff i = 0 := by
  rw [companionPolyFromSeq, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    ite_eq_right hi.ne', zero_add, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_lt : j < k := Finset.mem_range.mp hj
  exact ite_eq_right (by omega)

private lemma companionPolyFromSeq_degree_le {R : Type*} [CommRing R] (k : ℕ) (f : ℕ → R) :
    (companionPolyFromSeq k f).degree ≤ (k : ℕ) := by
  rw [companionPolyFromSeq]
  refine le_trans (Polynomial.degree_add_le _ _) (max_le (Polynomial.degree_X_pow_le k) ?_)
  refine le_trans (Polynomial.degree_sum_le _ _) (Finset.sup_le fun i hi ↦ ?_)
  have hi_lt : i < k := Finset.mem_range.mp hi
  refine le_trans (Polynomial.degree_C_mul_X_pow_le _ _) ?_
  exact_mod_cast hi_lt.le

private lemma companionPolyFromSeq_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    (k : ℕ) (f : ℕ → R) :
    (companionPolyFromSeq k f).natDegree = k :=
  le_antisymm (Polynomial.natDegree_le_of_degree_le (companionPolyFromSeq_degree_le k f))
    (Polynomial.le_natDegree_of_ne_zero
      (by rw [companionPolyFromSeq_coeff_self]; exact one_ne_zero))

private lemma companionPolyFromSeq_monic {R : Type*} [CommRing R] (k : ℕ) (f : ℕ → R) :
    (companionPolyFromSeq k f).Monic := by
  by_cases hnt : Nontrivial R
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, companionPolyFromSeq_natDegree k f,
      companionPolyFromSeq_coeff_self]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

private lemma companionPolyFromSeq_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (k : ℕ) (f : ℕ → R) :
    (companionPolyFromSeq k f).map φ = companionPolyFromSeq k (fun j ↦ φ (f j)) := by
  simp [companionPolyFromSeq, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X]

private lemma revPolySeries_constantCoeff {R : Type*} [CommRing R] (k : ℕ) (f : ℕ → R) :
    PowerSeries.constantCoeff (revPolySeries k f) = 1 := by
  rw [revPolySeries, map_add, PowerSeries.constantCoeff_C, map_sum]
  have hzero : (∑ j ∈ Finset.Icc 1 k, PowerSeries.constantCoeff
      (PowerSeries.C (f j) * PowerSeries.X ^ j)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero]
  rw [hzero, add_zero]

private noncomputable def revPolyUnit {R : Type*} [CommRing R] (k : ℕ) (f : ℕ → R) : R⟦X⟧ˣ :=
  Units.mkOfMulEqOne (revPolySeries k f) (PowerSeries.invOfUnit (revPolySeries k f) 1)
    (PowerSeries.mul_invOfUnit _ 1 (revPolySeries_constantCoeff k f))

private lemma revPolyUnit_val {R : Type*} [CommRing R] (k : ℕ) (f : ℕ → R) :
    ((revPolyUnit k f : R⟦X⟧ˣ) : R⟦X⟧) = revPolySeries k f :=
  rfl

private noncomputable def powerSeriesNegXDerivDiv {R : Type*} [CommRing R] (u : R⟦X⟧ˣ) : R⟦X⟧ :=
  -PowerSeries.X * PowerSeries.derivative (u : R⟦X⟧) * ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)

private lemma powerSeriesNegXDerivDiv_mul {R : Type*} [CommRing R] (u v : R⟦X⟧ˣ) :
    powerSeriesNegXDerivDiv (u * v) = powerSeriesNegXDerivDiv u + powerSeriesNegXDerivDiv v := by
  dsimp only [powerSeriesNegXDerivDiv]
  rw [Units.val_mul, mul_inv, Units.val_mul, Derivation.leibniz]
  have hu : ((u : R⟦X⟧ˣ) : R⟦X⟧) * ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hv : ((v : R⟦X⟧ˣ) : R⟦X⟧) * ((v⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  simp only [smul_eq_mul]
  linear_combination
    (-PowerSeries.X * PowerSeries.derivative (v : R⟦X⟧) * ((v⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) * hu +
    (-PowerSeries.X * PowerSeries.derivative (u : R⟦X⟧) * ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) * hv

private lemma powerSeriesNegXDerivDiv_inv {R : Type*} [CommRing R] (u : R⟦X⟧ˣ) :
    powerSeriesNegXDerivDiv u⁻¹ = -powerSeriesNegXDerivDiv u := by
  apply eq_neg_of_add_eq_zero_left
  rw [← powerSeriesNegXDerivDiv_mul, inv_mul_cancel]
  simp [powerSeriesNegXDerivDiv]

private lemma powerSeriesNegXDerivDiv_pow {R : Type*} [CommRing R] (u : R⟦X⟧ˣ) (m : ℕ) :
    powerSeriesNegXDerivDiv (u ^ m) = (m : R⟦X⟧) * powerSeriesNegXDerivDiv u := by
  induction m with
  | zero => simp [powerSeriesNegXDerivDiv]
  | succ m ih =>
    rw [pow_succ, powerSeriesNegXDerivDiv_mul, ih, Nat.cast_succ]
    ring

private lemma powerSeriesNegXDerivDiv_zpow {R : Type*} [CommRing R] (u : R⟦X⟧ˣ) (m : ℤ) :
    powerSeriesNegXDerivDiv (u ^ m) = (m : R⟦X⟧) * powerSeriesNegXDerivDiv u := by
  cases m with
  | ofNat m => simpa using powerSeriesNegXDerivDiv_pow u m
  | negSucc m =>
    rw [zpow_negSucc, powerSeriesNegXDerivDiv_inv, powerSeriesNegXDerivDiv_pow]
    push_cast
    ring

private lemma powerSeriesNegXDerivDiv_prod {ι R : Type*} [CommRing R] (s : Finset ι)
    (u : ι → R⟦X⟧ˣ) :
    powerSeriesNegXDerivDiv (∏ i ∈ s, u i) = ∑ i ∈ s, powerSeriesNegXDerivDiv (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [powerSeriesNegXDerivDiv]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, powerSeriesNegXDerivDiv_mul, ih, Finset.sum_insert ha]

private lemma powerSeriesNegXDerivDiv_multiset_prod {R : Type*} [CommRing R]
    (s : Multiset R⟦X⟧ˣ) :
    powerSeriesNegXDerivDiv s.prod = (s.map powerSeriesNegXDerivDiv).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [powerSeriesNegXDerivDiv]
  | cons a s ih =>
    rw [Multiset.prod_cons, powerSeriesNegXDerivDiv_mul, ih, Multiset.map_cons, Multiset.sum_cons]

private lemma coeff_revPolySeries {R : Type*} [CommRing R] (k : ℕ) (f : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (revPolySeries k f) =
      if n = 0 then 1 else if n ≤ k then f n else 0 := by
  rw [revPolySeries, map_add, PowerSeries.coeff_C, map_sum]
  by_cases hn0 : n = 0
  · subst hn0
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hzero : (∑ j ∈ Finset.Icc 1 k,
        PowerSeries.coeff 0 (PowerSeries.C (f j) * PowerSeries.X ^ j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, PowerSeries.constantCoeff_X,
        zero_pow (by omega), mul_zero]
    rw [hzero, add_zero]
  · rw [ite_eq_right hn0, ite_eq_right hn0, zero_add]
    have hterm : ∀ j : ℕ,
        PowerSeries.coeff n (PowerSeries.C (f j) * PowerSeries.X ^ j) =
          if n = j then f j else 0 := by
      intro j
      rw [PowerSeries.coeff_C_mul_X_pow]
    simp_rw [hterm]
    by_cases hnk : n ≤ k
    · have hn_mem : n ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, hnk⟩
      rw [Finset.sum_eq_single n]
      · simp [hnk]
      · intro j _ hjn
        exact ite_eq_right fun hnj ↦ hjn hnj.symm
      · intro hnot
        exact absurd hn_mem hnot
    · rw [ite_eq_right hnk]
      refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right ?_
      intro hnj
      have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2
      omega

private lemma coeff_map_powerSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (g : R⟦X⟧) :
    PowerSeries.coeff n (g.map φ) = φ (PowerSeries.coeff n g) :=
  rfl

private lemma coeff_mul_congr_le {R : Type*} [CommRing R] {N : ℕ} {f₁ f₂ g₁ g₂ : R⟦X⟧}
    (hf : ∀ j ≤ N, PowerSeries.coeff j f₁ = PowerSeries.coeff j f₂)
    (hg : ∀ j ≤ N, PowerSeries.coeff j g₁ = PowerSeries.coeff j g₂)
    (m : ℕ) (hm : m ≤ N) :
    PowerSeries.coeff m (f₁ * g₁) = PowerSeries.coeff m (f₂ * g₂) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hij_sum := Finset.mem_antidiagonal.mp hij
  rw [hf ij.1 (by omega), hg ij.2 (by omega)]

private lemma coeff_inv_eq_of_coeff_eq_le {R : Type*} [CommRing R] {N : ℕ} (u v : R⟦X⟧ˣ)
    (h : ∀ j ≤ N, PowerSeries.coeff j (u : R⟦X⟧) = PowerSeries.coeff j (v : R⟦X⟧)) :
    ∀ j ≤ N, PowerSeries.coeff j ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      PowerSeries.coeff j ((v⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjN
    have hmul_c : ∀ x : R⟦X⟧ˣ,
        PowerSeries.coeff 0 (x : R⟦X⟧) * PowerSeries.coeff 0 ((x⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
      intro x
      have hx : PowerSeries.constantCoeff ((x : R⟦X⟧) * ((x⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      rwa [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply] at hx
    by_cases hj0 : j = 0
    · subst hj0
      have hu := hmul_c u
      have hv := hmul_c v
      have hu_eq := h 0 (Nat.zero_le N)
      linear_combination
        PowerSeries.coeff 0 ((v⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * hu -
        PowerSeries.coeff 0 ((v⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) *
          PowerSeries.coeff 0 ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * hu_eq -
        PowerSeries.coeff 0 ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * hv
    · have hu_mul : PowerSeries.coeff j ((u : R⟦X⟧) * ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) = 0 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, PowerSeries.coeff_one,
          ite_eq_right hj0]
      have hv_mul : PowerSeries.coeff j ((v : R⟦X⟧) * ((v⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) = 0 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, PowerSeries.coeff_one,
          ite_eq_right hj0]
      have hsum_eq :
          (∑ ab ∈ Finset.antidiagonal j,
            PowerSeries.coeff ab.1 (u : R⟦X⟧) *
              PowerSeries.coeff ab.2 ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) =
          (∑ ab ∈ Finset.antidiagonal j,
            PowerSeries.coeff ab.1 (v : R⟦X⟧) *
              PowerSeries.coeff ab.2 ((v⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
        rw [← PowerSeries.coeff_mul, ← PowerSeries.coeff_mul, hu_mul, hv_mul]
      have hrest :
          (∑ ab ∈ (Finset.antidiagonal j).erase (0, j),
            PowerSeries.coeff ab.1 (u : R⟦X⟧) *
              PowerSeries.coeff ab.2 ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) =
          (∑ ab ∈ (Finset.antidiagonal j).erase (0, j),
            PowerSeries.coeff ab.1 (v : R⟦X⟧) *
              PowerSeries.coeff ab.2 ((v⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
        refine Finset.sum_congr rfl fun ab hab ↦ ?_
        have hmem := Finset.mem_erase.mp hab
        have hsum := Finset.mem_antidiagonal.mp hmem.2
        have hlt : ab.2 < j := by
          by_contra hge
          have hge' : j ≤ ab.2 := Nat.le_of_not_lt hge
          have hab0 : ab.1 = 0 := by omega
          have habj : ab.2 = j := by omega
          exact hmem.1 (Prod.ext hab0 habj)
        rw [h ab.1 (by omega), ih ab.2 hlt (by omega)]
      have h0j : (0, j) ∈ Finset.antidiagonal j := Finset.mem_antidiagonal.mpr (zero_add j)
      have hsplit_u := Finset.add_sum_erase (Finset.antidiagonal j)
        (fun ab ↦ PowerSeries.coeff ab.1 (u : R⟦X⟧) *
          PowerSeries.coeff ab.2 ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) h0j
      have hsplit_v := Finset.add_sum_erase (Finset.antidiagonal j)
        (fun ab ↦ PowerSeries.coeff ab.1 (v : R⟦X⟧) *
          PowerSeries.coeff ab.2 ((v⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) h0j
      have hhead :
          PowerSeries.coeff 0 (u : R⟦X⟧) * PowerSeries.coeff j ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
            PowerSeries.coeff 0 (v : R⟦X⟧) * PowerSeries.coeff j ((v⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
        dsimp only at hsplit_u hsplit_v
        linear_combination hsplit_u + hsum_eq - hsplit_v - hrest
      have h0_eq := h 0 (Nat.zero_le N)
      have hv0_inv := hmul_c v
      linear_combination
        PowerSeries.coeff 0 ((v⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * hhead -
        PowerSeries.coeff 0 ((v⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) *
          PowerSeries.coeff j ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * h0_eq -
        PowerSeries.coeff j ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * hv0_inv +
        PowerSeries.coeff j ((v⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * hv0_inv

private lemma coeff_powerSeriesNegXDerivDiv_congr_le {R : Type*} [CommRing R] {N : ℕ}
    (u v : R⟦X⟧ˣ)
    (h : ∀ j ≤ N, PowerSeries.coeff j (u : R⟦X⟧) = PowerSeries.coeff j (v : R⟦X⟧)) :
    PowerSeries.coeff N (powerSeriesNegXDerivDiv u) =
      PowerSeries.coeff N (powerSeriesNegXDerivDiv v) := by
  dsimp only [powerSeriesNegXDerivDiv]
  by_cases hN0 : N = 0
  · subst hN0
    have hconst : ∀ g : R⟦X⟧,
        PowerSeries.coeff 0 (-PowerSeries.X * g) = 0 := by
      intro g
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_neg, PowerSeries.constantCoeff_X,
        neg_zero, zero_mul]
    rw [mul_assoc, mul_assoc, hconst, hconst]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hN0
    have hmul_u :
        -PowerSeries.X * PowerSeries.derivative (u : R⟦X⟧) * ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
          -(PowerSeries.X * (PowerSeries.derivative (u : R⟦X⟧) * ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))) := by
      ring
    have hmul_v :
        -PowerSeries.X * PowerSeries.derivative (v : R⟦X⟧) * ((v⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
          -(PowerSeries.X * (PowerSeries.derivative (v : R⟦X⟧) * ((v⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))) := by
      ring
    rw [hmul_u, hmul_v, map_neg, map_neg, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul]
    congr 1
    refine coeff_mul_congr_le ?_ ?_ m le_rfl
    · intro j hj
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, h (j + 1) (by omega)]
    · intro j hj
      exact coeff_inv_eq_of_coeff_eq_le u v h j (by omega)

private noncomputable def oneSubMulXPowSeries {R : Type*} [CommRing R] (a : R) (d : ℕ) : R⟦X⟧ :=
  1 - PowerSeries.C a * PowerSeries.X ^ d

private noncomputable def oneSubMulXPowInvSeries {R : Type*} [CommRing R] (a : R) (d : ℕ) :
    R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n % d = 0 then a ^ (n / d) else 0

private lemma oneSubMulXPow_mul_inv {R : Type*} [CommRing R] (a : R) {d : ℕ} (hd : 1 ≤ d) :
    oneSubMulXPowSeries a d * oneSubMulXPowInvSeries a d = 1 := by
  ext n
  rw [oneSubMulXPowSeries, oneSubMulXPowInvSeries, PowerSeries.coeff_mul, PowerSeries.coeff_one]
  have hterm : ∀ xy ∈ Finset.antidiagonal n,
      PowerSeries.coeff xy.1 (1 - PowerSeries.C a * PowerSeries.X ^ d) *
        PowerSeries.coeff xy.2 (PowerSeries.mk fun m ↦ if m % d = 0 then a ^ (m / d) else 0) =
      (if xy.1 = 0 then if xy.2 % d = 0 then a ^ (xy.2 / d) else 0 else 0) -
      (if xy.1 = d then if xy.2 % d = 0 then a ^ (xy.2 / d + 1) else 0 else 0) := by
    intro xy _
    rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_mk]
    split_ifs with h0 hmod hd_eq
    · rw [pow_succ']
      ring
    · simp
    · simp
    · simp
    · ring
    · simp
    · ring
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hsum1 :
      (∑ xy ∈ Finset.antidiagonal n,
        if xy.1 = 0 then if xy.2 % d = 0 then a ^ (xy.2 / d) else 0 else 0) =
        if n % d = 0 then a ^ (n / d) else 0 := by
    rw [Finset.sum_eq_single (0, n)]
    · simp
    · intro xy hxy hne
      have hsum := Finset.mem_antidiagonal.mp hxy
      have h1 : xy.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
      simp [h1]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) hmem
  have hsum2 :
      (∑ xy ∈ Finset.antidiagonal n,
        if xy.1 = d then if xy.2 % d = 0 then a ^ (xy.2 / d + 1) else 0 else 0) =
        if d ≤ n then if (n - d) % d = 0 then a ^ ((n - d) / d + 1) else 0 else 0 := by
    by_cases hdn : d ≤ n
    · rw [Finset.sum_eq_single (d, n - d)]
      · simp [hdn]
      · intro xy hxy hne
        have hsum := Finset.mem_antidiagonal.mp hxy
        have h1 : xy.1 ≠ d := fun hd1 ↦ hne (Prod.ext hd1 (by omega))
        simp [h1]
      · intro hmem
        exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le hdn)) hmem
    · rw [ite_eq_right hdn]
      refine Finset.sum_eq_zero fun xy hxy ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hxy
      have h1 : xy.1 ≠ d := fun hd1 ↦ hdn (by omega)
      simp [h1]
  rw [hsum1, hsum2]
  by_cases hn0 : n = 0
  · subst hn0
    have hnd : ¬ d ≤ 0 := by omega
    simp [hnd]
  · rw [ite_eq_right hn0]
    by_cases hdn : d ≤ n
    · rw [ite_eq_left hdn]
      have hd0 : 0 < d := by omega
      have hmod_iff : (n - d) % d = 0 ↔ n % d = 0 := by
        rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
        exact ⟨fun h ↦ by
          have := dvd_add h (dvd_refl d)
          rwa [Nat.sub_add_cancel hdn] at this,
          fun h ↦ Nat.dvd_sub h (dvd_refl d)⟩
      by_cases hmod : n % d = 0
      · have hmod' : (n - d) % d = 0 := hmod_iff.mpr hmod
        have hdiv : (n - d) / d + 1 = n / d := by
          have hq := Nat.div_add_mod (n - d) d
          have hq' := Nat.div_add_mod n d
          rw [hmod', add_zero] at hq
          rw [hmod, add_zero] at hq'
          have hm : d * ((n - d) / d + 1) = d * (n / d) := by
            rw [mul_add, hq, mul_one, hq', Nat.sub_add_cancel hdn]
          exact Nat.eq_of_mul_eq_mul_left hd0 hm
        rw [ite_eq_left hmod, ite_eq_left hmod', hdiv, sub_self]
      · have hmod' : (n - d) % d ≠ 0 := mt hmod_iff.mp hmod
        rw [ite_eq_right hmod, ite_eq_right hmod', sub_self]
    · rw [ite_eq_right hdn, sub_zero]
      have hmod : n % d ≠ 0 := by
        intro h
        have hlt := Nat.lt_of_not_le hdn
        rw [Nat.mod_eq_of_lt hlt] at h
        exact hn0 h
      exact ite_eq_right hmod

private noncomputable def oneSubMulXPowUnit {R : Type*} [CommRing R] (a : R) {d : ℕ} (hd : 1 ≤ d) :
    R⟦X⟧ˣ :=
  Units.mkOfMulEqOne (oneSubMulXPowSeries a d) (oneSubMulXPowInvSeries a d)
    (oneSubMulXPow_mul_inv a hd)

private lemma oneSubMulXPowUnit_val {R : Type*} [CommRing R] (a : R) {d : ℕ} (hd : 1 ≤ d) :
    ((oneSubMulXPowUnit a hd : R⟦X⟧ˣ) : R⟦X⟧) = 1 - PowerSeries.C a * PowerSeries.X ^ d :=
  rfl

private lemma oneSubMulXPowUnit_inv_val {R : Type*} [CommRing R] (a : R) {d : ℕ} (hd : 1 ≤ d) :
    (((oneSubMulXPowUnit a hd)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = oneSubMulXPowInvSeries a d :=
  rfl

private lemma derivative_oneSubMulXPow {R : Type*} [CommRing R] (a : R) (d : ℕ) :
    PowerSeries.derivative (1 - PowerSeries.C a * PowerSeries.X ^ d) =
      -((d : R⟦X⟧) * PowerSeries.C a * PowerSeries.X ^ (d - 1)) := by
  have hzero : PowerSeries.derivative (1 : R⟦X⟧) = 0 := PowerSeries.derivative_one
  have hc : PowerSeries.derivative (PowerSeries.C a : R⟦X⟧) = 0 := PowerSeries.derivative_C
  rw [map_sub, hzero, zero_sub, Derivation.leibniz, hc, smul_zero, add_zero,
    PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one, smul_eq_mul]
  ring

private lemma coeff_powerSeriesNegXDerivDiv_oneSubMulXPow {R : Type*} [CommRing R]
    (a : R) {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    PowerSeries.coeff n (powerSeriesNegXDerivDiv (oneSubMulXPowUnit a hd)) =
      if n = 0 then 0 else if n % d = 0 then (d : R) * a ^ (n / d) else 0 := by
  dsimp only [powerSeriesNegXDerivDiv]
  rw [oneSubMulXPowUnit_val, oneSubMulXPowUnit_inv_val, derivative_oneSubMulXPow a d]
  have hprod :
      -PowerSeries.X * -((d : R⟦X⟧) * PowerSeries.C a * PowerSeries.X ^ (d - 1)) =
        PowerSeries.C ((d : R) * a) * PowerSeries.X ^ d := by
    have hexp : (PowerSeries.X : R⟦X⟧) * PowerSeries.X ^ (d - 1) = PowerSeries.X ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    rw [neg_mul_neg]
    calc
      PowerSeries.X * ((d : R⟦X⟧) * PowerSeries.C a * PowerSeries.X ^ (d - 1))
        = (d : R⟦X⟧) * PowerSeries.C a * ((PowerSeries.X : R⟦X⟧) * PowerSeries.X ^ (d - 1)) := by
        ring
      _ = PowerSeries.C ((d : R) * a) * PowerSeries.X ^ d := by
        rw [hexp, map_mul, map_natCast]
  rw [hprod, oneSubMulXPowInvSeries, PowerSeries.coeff_mul]
  have hterm : ∀ xy ∈ Finset.antidiagonal n,
      PowerSeries.coeff xy.1 (PowerSeries.C ((d : R) * a) * PowerSeries.X ^ d) *
        PowerSeries.coeff xy.2 (PowerSeries.mk fun m ↦ if m % d = 0 then a ^ (m / d) else 0) =
      if xy.1 = d then
        if xy.2 % d = 0 then (d : R) * a ^ (xy.2 / d + 1) else 0
      else 0 := by
    intro xy _
    rw [PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_mk]
    split_ifs with h1 hmod
    · rw [pow_succ']
      ring
    · simp
    · simp
    · simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hdn : d ≤ n
  · rw [Finset.sum_eq_single (d, n - d)]
    · have hn0 : n ≠ 0 := by omega
      rw [ite_eq_right hn0]
      have hd0 : 0 < d := by omega
      have hmod_iff : (n - d) % d = 0 ↔ n % d = 0 := by
        rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
        exact ⟨fun h ↦ by
          have := dvd_add h (dvd_refl d)
          rwa [Nat.sub_add_cancel hdn] at this,
          fun h ↦ Nat.dvd_sub h (dvd_refl d)⟩
      by_cases hmod : n % d = 0
      · have hmod' : (n - d) % d = 0 := hmod_iff.mpr hmod
        have hdiv : (n - d) / d + 1 = n / d := by
          have hq := Nat.div_add_mod (n - d) d
          have hq' := Nat.div_add_mod n d
          rw [hmod', add_zero] at hq
          rw [hmod, add_zero] at hq'
          have hm : d * ((n - d) / d + 1) = d * (n / d) := by
            rw [mul_add, hq, mul_one, hq', Nat.sub_add_cancel hdn]
          exact Nat.eq_of_mul_eq_mul_left hd0 hm
        rw [ite_eq_left rfl, ite_eq_left hmod', ite_eq_left hmod, hdiv]
      · have hmod' : (n - d) % d ≠ 0 := mt hmod_iff.mp hmod
        rw [ite_eq_left rfl, ite_eq_right hmod', ite_eq_right hmod]
    · intro xy hxy hne
      have hsum := Finset.mem_antidiagonal.mp hxy
      have h1 : xy.1 ≠ d := fun hd1 ↦ hne (Prod.ext hd1 (by omega))
      simp [h1]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le hdn)) hmem
  · have hzero : (∑ xy ∈ Finset.antidiagonal n,
        if xy.1 = d then if xy.2 % d = 0 then (d : R) * a ^ (xy.2 / d + 1) else 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun xy hxy ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hxy
      have h1 : xy.1 ≠ d := fun hd1 ↦ hdn (by omega)
      simp [h1]
    rw [hzero]
    by_cases hn0 : n = 0
    · simp [hn0]
    · rw [ite_eq_right hn0]
      have hmod : n % d ≠ 0 := by
        intro h
        have hlt := Nat.lt_of_not_le hdn
        rw [Nat.mod_eq_of_lt hlt] at h
        exact hn0 h
      exact (ite_eq_right hmod).symm

private lemma prod_oneSubMulXPow_eq_revPolySeries_of_splits {F : Type*} [Field F] {k : ℕ}
    (f : ℕ → F) (hsplit : (companionPolyFromSeq k f).Splits) :
    ((companionPolyFromSeq k f).roots.map fun r : F ↦
        oneSubMulXPowUnit r (by omega : 1 ≤ 1)).prod =
      revPolyUnit k f := by
  apply Units.ext
  rw [revPolyUnit_val]
  let p := companionPolyFromSeq k f
  have hp_monic : p.Monic := companionPolyFromSeq_monic k f
  have hdeg : p.natDegree = k := companionPolyFromSeq_natDegree k f
  have hp_prod : p = (p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    have h := Polynomial.Splits.eq_prod_roots hsplit
    rwa [hp_monic.leadingCoeff, map_one, one_mul] at h
  have hrev_factor : ∀ r : F, (Polynomial.X - Polynomial.C r).reverse =
      1 - Polynomial.C r * Polynomial.X := by
    intro r
    have hdeg1 : (Polynomial.X - Polynomial.C r).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C r
    ext n
    rw [Polynomial.coeff_reverse, hdeg1]
    rcases lt_trichotomy n 1 with hn0 | rfl | hn1
    · have hn : n = 0 := by omega
      subst hn
      rw [Polynomial.revAt_le (by omega : 0 ≤ 1)]
      simp [Polynomial.coeff_X, Polynomial.coeff_C]
    · rw [Polynomial.revAt_le (by omega : 1 ≤ 1), Nat.sub_self]
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
        Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right (by omega : (1 : ℕ) ≠ 0),
        zero_sub, Polynomial.coeff_C_mul_X, ite_eq_left rfl]
    · rw [Polynomial.revAt_eq_self_of_lt hn1]
      have hl : (Polynomial.X - Polynomial.C r).coeff n = 0 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X, ite_eq_right (by omega : n ≠ 1),
          Polynomial.coeff_C, ite_eq_right (by omega : n ≠ 0), sub_zero]
      have hr : (1 - Polynomial.C r * Polynomial.X).coeff n = 0 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right (by omega : n ≠ 0),
          Polynomial.coeff_C_mul_X, ite_eq_right (by omega : n ≠ 1), sub_zero]
      rw [hl, hr]
  have hp_rev_prod :
      p.reverse = (p.roots.map fun r ↦ 1 - Polynomial.C r * Polynomial.X).prod := by
    conv_lhs => rw [hp_prod]
    induction p.roots using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero, Multiset.prod_zero]
      ext n
      rw [Polynomial.coeff_reverse, Polynomial.natDegree_one, Polynomial.coeff_one]
      by_cases hn0 : n = 0
      · subst hn0; simp [Polynomial.revAt_le (le_refl 0)]
      · rw [Polynomial.revAt_eq_self_of_lt (by omega), Polynomial.coeff_one, ite_eq_right hn0]
    | cons r s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        Polynomial.reverse_mul_of_domain, hrev_factor r, ih]
  have hp_rev_eq : ((p.reverse : F[X]) : F⟦X⟧) = revPolySeries k f := by
    ext n
    rw [Polynomial.coeff_coe, Polynomial.coeff_reverse, hdeg, coeff_revPolySeries]
    by_cases hn0 : n = 0
    · subst hn0
      rw [ite_eq_left rfl, Polynomial.revAt_le (Nat.zero_le k), Nat.sub_zero]
      exact companionPolyFromSeq_coeff_self k f
    · rw [ite_eq_right hn0]
      by_cases hnk : n ≤ k
      · rw [ite_eq_left hnk, Polynomial.revAt_le hnk]
        have hlt : k - n < k := by omega
        rw [companionPolyFromSeq_coeff_of_lt k f hlt]
        exact congrArg f (by omega)
      · rw [ite_eq_right hnk, Polynomial.revAt_eq_self_of_lt (by omega)]
        exact companionPolyFromSeq_coeff_of_gt k f (by omega)
  have hcoe_prod : ∀ s : Multiset F,
      ((s.map fun r ↦ oneSubMulXPowUnit r (by omega : 1 ≤ 1)).prod : F⟦X⟧) =
        (((s.map fun r ↦ (1 - Polynomial.C r * Polynomial.X : F[X])).prod : F[X]) : F⟦X⟧) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Units.val_mul, ih, Multiset.map_cons,
        Multiset.prod_cons, Polynomial.coe_mul]
      congr 1
      ext m
      rw [oneSubMulXPowUnit_val, Polynomial.coeff_coe]
      change PowerSeries.coeff m (1 - PowerSeries.C r * PowerSeries.X ^ 1) =
        ((1 - Polynomial.C r * Polynomial.X : F[X])).coeff m
      rw [map_sub, Polynomial.coeff_sub, PowerSeries.coeff_one, Polynomial.coeff_one,
        PowerSeries.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]
  rw [hcoe_prod p.roots, ← hp_rev_prod, hp_rev_eq]

private lemma trace_companion_pow_eq_coeff_of_splits {F : Type*} [Field F] {k : ℕ}
    (hk : 1 ≤ k) (f : ℕ → F) (hsplit : (companionPolyFromSeq k f).Splits) :
    ((Matrix.companion k (companionPolyFromSeq k f)) ^ k).trace =
      PowerSeries.coeff k (powerSeriesNegXDerivDiv (revPolyUnit k f)) := by
  have hunit := prod_oneSubMulXPow_eq_revPolySeries_of_splits f hsplit
  rw [← hunit, powerSeriesNegXDerivDiv_multiset_prod, Multiset.map_map]
  have hmap_coeff :
      PowerSeries.coeff k
          (((companionPolyFromSeq k f).roots.map
            (powerSeriesNegXDerivDiv ∘ fun r : F ↦
              oneSubMulXPowUnit r (by omega : 1 ≤ 1))).sum) =
        ((companionPolyFromSeq k f).roots.map fun r : F ↦ r ^ k).sum := by
    clear hunit
    induction (companionPolyFromSeq k f).roots using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, map_add, ih, Multiset.map_cons, Multiset.sum_cons]
      congr 1
      rw [Function.comp_apply, coeff_powerSeriesNegXDerivDiv_oneSubMulXPow,
        ite_eq_right (by omega : k ≠ 0), ite_eq_left (Nat.mod_one k), Nat.div_one, Nat.cast_one,
        one_mul]
  rw [hmap_coeff]
  have hcp : (Matrix.companion k (companionPolyFromSeq k f)).charpoly = companionPolyFromSeq k f :=
    Matrix.charpoly_companion (companionPolyFromSeq_monic k f)
      (by rw [Polynomial.degree_eq_natDegree (companionPolyFromSeq_monic k f).ne_zero,
        companionPolyFromSeq_natDegree])
  have htr := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits (by rwa [hcp])
    (Polynomial.X ^ k)
  simp only [map_pow, Polynomial.aeval_X, Polynomial.eval_pow, Polynomial.eval_X, hcp] at htr
  exact htr

private lemma ringHom_map_trace {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    φ A.trace = (A.map φ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, map_sum, Matrix.map_apply]

private lemma ringHom_map_companionPoly_trace {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (k : ℕ) (f : ℕ → R) :
    φ ((Matrix.companion k (companionPolyFromSeq k f) ^ k).trace) =
      ((Matrix.companion k (companionPolyFromSeq k (fun j ↦ φ (f j))) ^ k).trace) := by
  rw [ringHom_map_trace, ← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply,
    Matrix.companion_map, companionPolyFromSeq_map]

private lemma coeff_map_powerSeriesNegXDerivDiv_revPolyUnit {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (k : ℕ) (f : ℕ → R) (n : ℕ) :
    φ (PowerSeries.coeff n (powerSeriesNegXDerivDiv (revPolyUnit k f))) =
      PowerSeries.coeff n (powerSeriesNegXDerivDiv (revPolyUnit k fun j ↦ φ (f j))) := by
  have hmap_unit :
      Units.map (PowerSeries.map φ).toMonoidHom (revPolyUnit k f) =
        revPolyUnit k (fun j ↦ φ (f j)) := by
    apply Units.ext
    ext j
    change PowerSeries.coeff j ((revPolySeries k f).map φ) =
      PowerSeries.coeff j (revPolySeries k fun i ↦ φ (f i))
    rw [coeff_map_powerSeries, coeff_revPolySeries, coeff_revPolySeries]
    split_ifs <;> simp
  have hderiv :
      ∀ g : R⟦X⟧, (PowerSeries.derivative g).map φ = PowerSeries.derivative (g.map φ) := by
    intro g
    ext m
    change φ (PowerSeries.coeff m (PowerSeries.derivative g)) =
      PowerSeries.coeff m (PowerSeries.derivative (g.map φ))
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, map_mul, map_add,
      map_natCast, map_one, coeff_map_powerSeries]
  have hX : (PowerSeries.X : R⟦X⟧).map φ = PowerSeries.X := PowerSeries.map_X φ
  have hmap_deriv :
      (powerSeriesNegXDerivDiv (revPolyUnit k f)).map φ =
        powerSeriesNegXDerivDiv (revPolyUnit k fun j ↦ φ (f j)) := by
    rw [← hmap_unit]
    dsimp only [powerSeriesNegXDerivDiv]
    simp only [map_mul, map_neg, hX, hderiv, Units.coe_map, Units.coe_map_inv]
    rfl
  rw [← coeff_map_powerSeries, hmap_deriv]

private lemma trace_companionPoly_pow_eq_coeff_neg_mul_deriv_div {R : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) (f : ℕ → R) :
    ((Matrix.companion k (companionPolyFromSeq k f)) ^ k).trace =
      PowerSeries.coeff k (powerSeriesNegXDerivDiv (revPolyUnit k f)) := by
  classical
  let S := MvPolynomial (Fin k) ℤ
  let fUniv : ℕ → S := fun j ↦
    if hj : 1 ≤ j ∧ j ≤ k then MvPolynomial.X ⟨j - 1, by omega⟩ else 0
  let K := AlgebraicClosure (FractionRing S)
  let ι : S →+* K := (algebraMap (FractionRing S) K).comp (algebraMap S (FractionRing S))
  have hι_inj : Function.Injective ι :=
    (RingHom.injective (algebraMap (FractionRing S) K)).comp
      (IsFractionRing.injective S (FractionRing S))
  have hK :
      ((Matrix.companion k (companionPolyFromSeq k (fun j ↦ ι (fUniv j))) ^ k).trace) =
        PowerSeries.coeff k (powerSeriesNegXDerivDiv (revPolyUnit k fun j ↦ ι (fUniv j))) :=
    trace_companion_pow_eq_coeff_of_splits hk (fun j ↦ ι (fUniv j)) (IsAlgClosed.splits _)
  have hS :
      ((Matrix.companion k (companionPolyFromSeq k fUniv) ^ k).trace) =
        PowerSeries.coeff k (powerSeriesNegXDerivDiv (revPolyUnit k fUniv)) := by
    apply hι_inj
    rw [ringHom_map_companionPoly_trace, coeff_map_powerSeriesNegXDerivDiv_revPolyUnit]
    exact hK
  let ev : S →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) fun i : Fin k ↦ f (i.val + 1)
  have hev_f : ∀ j ∈ Finset.Icc 1 k, ev (fUniv j) = f j := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hj1 : 1 ≤ j ∧ j ≤ k := hj'
    dsimp [fUniv, ev]
    rw [dite_eq_left hj1, MvPolynomial.eval₂Hom_X']
    exact congrArg f (by dsimp only; omega)
  have hcp_ev : companionPolyFromSeq k (fun j ↦ ev (fUniv j)) = companionPolyFromSeq k f := by
    dsimp [companionPolyFromSeq]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < k := Finset.mem_range.mp hi
    rw [hev_f (k - i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  have hrev_ev : revPolyUnit k (fun j ↦ ev (fUniv j)) = revPolyUnit k f := by
    apply Units.ext
    dsimp [revPolyUnit_val, revPolySeries]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hev_f j hj]
  have hR := congrArg ev hS
  rw [ringHom_map_companionPoly_trace, coeff_map_powerSeriesNegXDerivDiv_revPolyUnit,
    hcp_ev, hrev_ev] at hR
  exact hR

private lemma exists_int_bezout_finset {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    ∃ u : ι → ℤ, ((s.gcd g : ℕ) : ℤ) = ∑ i ∈ s, u i * (g i : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨u, hu⟩ := ih
    rw [Finset.gcd_insert]
    have hgcd_nat : GCDMonoid.gcd (g a) (s.gcd g) = Nat.gcd (g a) (s.gcd g) := rfl
    rw [hgcd_nat]
    have hbez := Nat.gcd_eq_gcd_ab (g a) (s.gcd g)
    let x := Nat.gcdA (g a) (s.gcd g)
    let y := Nat.gcdB (g a) (s.gcd g)
    refine ⟨fun i ↦ if i = a then x else y * u i, ?_⟩
    rw [Finset.sum_insert ha]
    dsimp only
    rw [ite_eq_left rfl, hbez]
    have hsum : (∑ i ∈ s, (if i = a then x else y * u i) * (g i : ℤ)) =
        y * (∑ i ∈ s, u i * (g i : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
      rw [ite_eq_right hne]
      ring
    rw [hsum, ← hu]
    ring

private lemma coeff_zero_oneSubMulXPow {R : Type*} [CommRing R] (a : R) {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.coeff 0 ((oneSubMulXPowUnit a hd : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
  rw [oneSubMulXPowUnit_val, map_sub, PowerSeries.coeff_one, ite_eq_left rfl,
    PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by omega), sub_zero]

private lemma coeff_zero_unit_of_one {R : Type*} [CommRing R] {u v : R⟦X⟧ˣ}
    (hu : PowerSeries.coeff 0 (u : R⟦X⟧) = 1) (hv : PowerSeries.coeff 0 (v : R⟦X⟧) = 1) :
    PowerSeries.coeff 0 ((u * v : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
  rw [Units.val_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hu, hv, mul_one]

private lemma coeff_zero_unit_inv_of_one {R : Type*} [CommRing R] {u : R⟦X⟧ˣ}
    (hu : PowerSeries.coeff 0 (u : R⟦X⟧) = 1) :
    PowerSeries.coeff 0 ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
  have hmul : PowerSeries.coeff 0 (u : R⟦X⟧) * PowerSeries.coeff 0 ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
    have hx : PowerSeries.constantCoeff ((u : R⟦X⟧) * ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rwa [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply] at hx
  rw [hu, one_mul] at hmul
  exact hmul

private lemma coeff_zero_unit_pow_of_one {R : Type*} [CommRing R] {u : R⟦X⟧ˣ}
    (hu : PowerSeries.coeff 0 (u : R⟦X⟧) = 1) (m : ℕ) :
    PowerSeries.coeff 0 ((u ^ m : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    exact coeff_zero_unit_of_one ih hu

private lemma coeff_zero_unit_zpow_of_one {R : Type*} [CommRing R] {u : R⟦X⟧ˣ}
    (hu : PowerSeries.coeff 0 (u : R⟦X⟧) = 1) (m : ℤ) :
    PowerSeries.coeff 0 ((u ^ m : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
  cases m with
  | ofNat m => simpa using coeff_zero_unit_pow_of_one hu m
  | negSucc m =>
    rw [zpow_negSucc]
    exact coeff_zero_unit_inv_of_one (coeff_zero_unit_pow_of_one hu (m + 1))

private lemma coeff_zero_unit_prod_of_one {ι R : Type*} [CommRing R] (s : Finset ι)
    (u : ι → R⟦X⟧ˣ) (hu : ∀ i ∈ s, PowerSeries.coeff 0 (u i : R⟦X⟧) = 1) :
    PowerSeries.coeff 0 ((∏ i ∈ s, u i : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeff_zero_unit_of_one (hu a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma coeff_intCast_mul_ps {R : Type*} [CommRing R] (n : ℕ) (m : ℤ) (g : R⟦X⟧) :
    PowerSeries.coeff n ((m : R⟦X⟧) * g) = (m : R) * PowerSeries.coeff n g := by
  have hm : (m : R⟦X⟧) = PowerSeries.C (m : R) := by
    rw [map_intCast]
  rw [hm, PowerSeries.coeff_C_mul]

namespace Matrix

/-- **Richman trace-witness construction**: for any `2 ≤ k`, any commutative ring `R`, and any
element `c : R` belonging to `Ring.wittGhostSubring p (k.factorization p) R` for every prime
`p ∣ k`, there exists a `k × k` matrix `A : Matrix (Fin k) (Fin k) R` whose `k`-th power has
trace `c`. -/
theorem exists_companion_trace_pow_eq_of_mem_wittGhostSubring {R : Type*} [CommRing R]
    {k : ℕ} (hk : 2 ≤ k) (c : R)
    (hc : ∀ p : ℕ, (hp : Nat.Prime p) → p ∣ k →
      have : Fact p.Prime := ⟨hp⟩
      c ∈ Ring.wittGhostSubring p (k.factorization p) R) :
    ∃ A : Matrix (Fin k) (Fin k) R, (A ^ k).trace = c := by
  classical
  let P : Finset ℕ := k.primeFactors
  have hk0 : k ≠ 0 := by omega
  let e : ℕ → ℕ := fun p ↦ k.factorization p
  let M : ℕ → ℕ := fun p ↦ k / p ^ e p
  have hM_mul : ∀ p ∈ P, p ^ e p * M p = k := by
    intro p hp
    have hdvd : p ^ e p ∣ k := Nat.ordProj_dvd k p
    exact Nat.mul_div_cancel' hdvd
  have hM_pos : ∀ p ∈ P, 1 ≤ M p := by
    intro p hp
    have hdvd : p ^ e p ∣ k := Nat.ordProj_dvd k p
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hdvd)
      (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
  have hgcd_one : P.gcd M = 1 := by
    by_contra hne
    obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨p₀, hp₀⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < k)
    have hq_dvd_M0 : q ∣ M p₀ := dvd_trans hq_dvd (Finset.gcd_dvd hp₀)
    have hM0_dvd_k : M p₀ ∣ k := Nat.div_dvd_of_dvd (Nat.ordProj_dvd k p₀)
    have hq_dvd_k : q ∣ k := dvd_trans hq_dvd_M0 hM0_dvd_k
    have hqP : q ∈ P := Nat.mem_primeFactors.mpr ⟨hq, hq_dvd_k, hk0⟩
    have hq_dvd_Mq : q ∣ M q := dvd_trans hq_dvd (Finset.gcd_dvd hqP)
    exact Nat.not_dvd_ordCompl hq hk0 hq_dvd_Mq
  obtain ⟨u, hu⟩ := exists_int_bezout_finset P M
  rw [hgcd_one, Nat.cast_one] at hu
  have hx : ∀ p : P, ∃ x : Fin (e p + 1) → R,
      c = ∑ i : Fin (e p + 1), (p.val : R) ^ (i : ℕ) * x i ^ p.val ^ (e p - (i : ℕ)) := by
    rintro ⟨p, hp⟩
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ k := Nat.dvd_of_mem_primeFactors hp
    let _ : Fact p.Prime := ⟨hp_prime⟩
    have hmem := hc p hp_prime hp_dvd
    exact (Ring.mem_wittGhostSubring_iff p (e p) c).mp hmem
  choose x hx_eq using hx
  let Q_unit : P → R⟦X⟧ˣ := fun p ↦
    ∏ i : Fin (e p.val + 1),
      oneSubMulXPowUnit (x p i)
        (d := p.val ^ (i : ℕ) * M p.val)
        (Nat.mul_pos (pow_pos (Nat.prime_of_mem_primeFactors p.property).pos (i : ℕ))
          (hM_pos p.val p.property))
  let U : R⟦X⟧ˣ := ∏ p : P, Q_unit p ^ u p.val
  have hQ_const : ∀ p : P, PowerSeries.coeff 0 (Q_unit p : R⟦X⟧) = 1 := by
    intro p
    refine coeff_zero_unit_prod_of_one Finset.univ _ fun i _ ↦ ?_
    exact coeff_zero_oneSubMulXPow (x p i) _
  have hU_const : PowerSeries.coeff 0 (U : R⟦X⟧) = 1 := by
    refine coeff_zero_unit_prod_of_one Finset.univ _ fun p _ ↦ ?_
    exact coeff_zero_unit_zpow_of_one (hQ_const p) (u p.val)
  let f : ℕ → R := fun j ↦ PowerSeries.coeff j (U : R⟦X⟧)
  have hf_congr : ∀ j ≤ k, PowerSeries.coeff j (revPolyUnit k f : R⟦X⟧) =
      PowerSeries.coeff j (U : R⟦X⟧) := by
    intro j hj
    rw [revPolyUnit_val, coeff_revPolySeries]
    by_cases hj0 : j = 0
    · subst hj0
      rw [ite_eq_left rfl, hU_const]
    · rw [ite_eq_right hj0, ite_eq_left hj]
  let A : Matrix (Fin k) (Fin k) R := Matrix.companion k (companionPolyFromSeq k f)
  refine ⟨A, ?_⟩
  rw [trace_companionPoly_pow_eq_coeff_neg_mul_deriv_div (by omega : 1 ≤ k) f,
    coeff_powerSeriesNegXDerivDiv_congr_le (revPolyUnit k f) U hf_congr]
  dsimp only [U]
  rw [powerSeriesNegXDerivDiv_prod, map_sum]
  have hterm_p : ∀ p : P,
      PowerSeries.coeff k (powerSeriesNegXDerivDiv (Q_unit p ^ u p.val)) =
        (u p.val : R) * (M p.val : R) * c := by
    intro ⟨p, hp⟩
    rw [powerSeriesNegXDerivDiv_zpow, coeff_intCast_mul_ps]
    dsimp only [Q_unit]
    rw [powerSeriesNegXDerivDiv_prod, map_sum]
    have hsum_i :
        (∑ i : Fin (e p + 1),
          PowerSeries.coeff k
            (powerSeriesNegXDerivDiv
              (oneSubMulXPowUnit (x ⟨p, hp⟩ i)
                (d := p ^ (i : ℕ) * M p)
                (Nat.mul_pos (pow_pos (Nat.prime_of_mem_primeFactors hp).pos (i : ℕ))
                  (hM_pos p hp))))) =
          (M p : R) * c := by
      have hterm_i : ∀ i : Fin (e p + 1),
          PowerSeries.coeff k
            (powerSeriesNegXDerivDiv
              (oneSubMulXPowUnit (x ⟨p, hp⟩ i)
                (d := p ^ (i : ℕ) * M p)
                (Nat.mul_pos (pow_pos (Nat.prime_of_mem_primeFactors hp).pos (i : ℕ))
                  (hM_pos p hp)))) =
            (M p : R) * ((p : R) ^ (i : ℕ) * (x ⟨p, hp⟩ i) ^ p ^ (e p - (i : ℕ))) := by
        intro i
        rw [coeff_powerSeriesNegXDerivDiv_oneSubMulXPow, ite_eq_right (by omega : k ≠ 0)]
        have hi_le : (i : ℕ) ≤ e p := Nat.lt_succ_iff.mp i.isLt
        have hmul_k : (p ^ (i : ℕ) * M p) * p ^ (e p - (i : ℕ)) = k := by
          calc
            (p ^ (i : ℕ) * M p) * p ^ (e p - (i : ℕ))
              = (p ^ (i : ℕ) * p ^ (e p - (i : ℕ))) * M p := by ring
            _ = p ^ e p * M p := by rw [← pow_add, Nat.add_sub_cancel' hi_le]
            _ = k := hM_mul p hp
        have hd_dvd : p ^ (i : ℕ) * M p ∣ k := ⟨p ^ (e p - (i : ℕ)), hmul_k.symm⟩
        have hmod0 : k % (p ^ (i : ℕ) * M p) = 0 := Nat.mod_eq_zero_of_dvd hd_dvd
        have hdiv : k / (p ^ (i : ℕ) * M p) = p ^ (e p - (i : ℕ)) := by
          have hd_pos : 0 < p ^ (i : ℕ) * M p :=
            Nat.mul_pos (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _) (hM_pos p hp)
          exact Nat.div_eq_of_eq_mul_right hd_pos hmul_k.symm
        rw [ite_eq_left hmod0, hdiv]
        push_cast
        ring
      simp_rw [hterm_i, ← Finset.mul_sum, ← hx_eq ⟨p, hp⟩]
    rw [hsum_i, ← mul_assoc]
  simp_rw [hterm_p]
  have hsum_attach :
      (∑ p : P, (u p.val : R) * (M p.val : R) * c) = (∑ p ∈ P, (u p : R) * (M p : R)) * c := by
    rw [Finset.sum_mul]
    rw [← Finset.sum_attach P fun p ↦ (u p : R) * (M p : R) * c]
    rfl
  rw [hsum_attach]
  have hu_R : (∑ p ∈ P, (u p : R) * (M p : R)) = 1 := by
    have hcast := congrArg (Int.cast : ℤ → R) hu
    push_cast at hcast
    exact hcast.symm
  rw [hu_R, one_mul]

end Matrix

end CompanionLogDeriv
