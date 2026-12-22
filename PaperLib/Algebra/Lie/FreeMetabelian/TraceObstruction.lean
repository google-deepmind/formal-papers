/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.FreeMetabelian.CyclicTrace
public import PaperLib.Algebra.Lie.FreeMetabelian.FreeLieJacobian

import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# Bryant--Drensky Trace Obstruction for Tame Automorphisms

This module proves the Bryant--Drensky trace condition for tame `IAut` automorphisms of
`FreeLieAlgebra K (Fin n)` over an arbitrary field `K` (of characteristic zero or positive
characteristic `p > 0`).

## Main results

* `FreeLieAlgebra.sum_leftFoxDeriv_mem_commutatorSubspace_of_mem_TAut_inter_IAut`: for any field
  `K`, any `n : ℕ`, any `k ≥ 1`, and any
  `φ ∈ FreeLieAlgebra.TAut K (Fin n) ∩ LieEquiv.IAut K (FreeLieAlgebra K (Fin n)) k`, the sum of
  left Fox derivatives of the degree-`(k + 1)` leading perturbation of `φ` lies in
  `FreeAlgebra.commutatorSubspace K (Fin n)`.

## References

* R. M. Bryant and V. Drensky, *Obstructions to lifting automorphisms of free algebras*,
  Communications in Algebra (1993), `doi:10.1080/00927879308824804`.
* U. U. Umirbaev, *Partial derivatives and endomorphisms of some relatively free Lie algebras*,
  Siberian Mathematical Journal (1993), `doi:10.1007/bf00973481`.
* Y. A. Bahturin, *Identical Relations in Lie Algebras*, De Gruyter, Berlin, 2021,
  `doi:10.1515/9783110566659`.
* Ualbai Umirbaev, *Erroneous proofs of the wildness of some automorphisms of free metabelian
  Lie algebras*, arXiv:2401.07182 (2024) (source licensed under CC BY 4.0).

## Tags

free Lie algebra, tame automorphism, Fox derivative, Bryant--Drensky trace, Witt vectors
-/

public section

open scoped DirectSum Matrix

noncomputable section

private def factorMat {R : Type*} [CommRing R] {n : ℕ}
    (factors : List ((Fin n → R) × (Fin n → FreeAlgebra R (Fin n)))) :
    Matrix (Fin n) (Fin n) (FreeAlgebra R (Fin n)) :=
  (factors.map fun p ↦
    1 + Matrix.vecMulVec (algebraMap R (FreeAlgebra R (Fin n)) ∘ p.1) p.2).prod

private def factorPoly {R : Type*} [CommRing R] {n : ℕ}
    (factors : List ((Fin n → R) × (Fin n → FreeAlgebra R (Fin n)))) :
    Polynomial (Matrix (Fin n) (Fin n) (FreeAlgebra R (Fin n))) :=
  (factors.map fun p ↦
    1 + Polynomial.C (Matrix.vecMulVec (algebraMap R (FreeAlgebra R (Fin n)) ∘ p.1) p.2) *
      Polynomial.X).prod

private def truncLogPoly {F : Type*} [Field F] {n : ℕ}
    (factors : List ((Fin n → F) × (Fin n → FreeAlgebra F (Fin n)))) (k : ℕ) :
    Polynomial (Matrix (Fin n) (Fin n) (FreeAlgebra F (Fin n))) :=
  ∑ r ∈ Finset.Icc 1 k,
    Polynomial.C (((-1 : F) ^ (r - 1) * (r : F)⁻¹) •
      (1 : Matrix (Fin n) (Fin n) (FreeAlgebra F (Fin n)))) * ((factorPoly factors - 1) ^ r)

private lemma factorMat_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (σ : R →+* S) (factors : List ((Fin n → R) × (Fin n → FreeAlgebra R (Fin n)))) :
    (factorMat factors).map (FreeAlgebra.baseChangeRingHom σ) =
      factorMat (factors.map fun q ↦ (σ ∘ q.1, FreeAlgebra.baseChangeRingHom σ ∘ q.2)) := by
  let f := FreeAlgebra.baseChangeRingHom (X := Fin n) σ
  change f.mapMatrix (factorMat factors) = _
  induction factors with
  | nil => simp [factorMat]
  | cons q rest ih =>
    simp only [factorMat, List.map_cons, List.prod_cons] at ih ⊢
    rw [map_mul, ih]
    congr 1
    ext a b
    by_cases hab : a = b <;>
      simp [f, hab, Matrix.vecMulVec_apply, map_add, map_mul,
        FreeAlgebra.baseChangeRingHom_algebraMap]

/-! ### 1. Characteristic Zero Trace Vanishing -/

section CharZeroTrace

private lemma vecMulVec_sq_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (u v : Fin n → FreeAlgebra R (Fin n)) (hdot : v ⬝ᵥ u = 0) :
    Matrix.vecMulVec u v * Matrix.vecMulVec u v = 0 := by
  ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
  calc ∑ k : Fin n, (u i * v k) * (u k * v j)
    _ = ∑ k : Fin n, u i * (v k * u k) * v j := Finset.sum_congr rfl fun k _ ↦ by simp [mul_assoc]
    _ = u i * (v ⬝ᵥ u) * v j := by simp [dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = 0 := by rw [hdot, mul_zero, zero_mul]

private lemma poly_trace_mul_sub_mul_mem {R : Type*} [CommRing R] {n : ℕ}
    (P Q : Polynomial (Matrix (Fin n) (Fin n) (FreeAlgebra R (Fin n)))) (j : ℕ) :
    Matrix.trace ((P * Q).coeff j) - Matrix.trace ((Q * P).coeff j) ∈
      FreeAlgebra.commutatorSubspace R (Fin n) := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul, Matrix.trace_sum, Matrix.trace_sum]
  have hswap : (∑ p ∈ Finset.antidiagonal j, Matrix.trace (Q.coeff p.1 * P.coeff p.2)) =
      ∑ p ∈ Finset.antidiagonal j, Matrix.trace (Q.coeff p.2 * P.coeff p.1) :=
    Finset.sum_equiv (Equiv.prodComm ℕ ℕ)
      (fun p ↦ by simp [Finset.mem_antidiagonal, add_comm]) (fun _ _ ↦ rfl)
  rw [hswap, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun p _ ↦
    FreeAlgebra.matrix_trace_mul_sub_mul_mem_commutatorSubspace (P.coeff p.1) (Q.coeff p.2)

private lemma poly_derivative_pow {R : Type*} [Ring R] (P : Polynomial R) (r : ℕ) :
    Polynomial.derivative (P ^ r) =
      ∑ j ∈ Finset.range r, P ^ j * Polynomial.derivative P * P ^ (r - 1 - j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Polynomial.derivative_mul, ih, Finset.sum_mul, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [mul_assoc (P ^ j * Polynomial.derivative P), ← pow_succ,
        show r - 1 - j + 1 = r - j by omega, Nat.add_sub_cancel]
    · simp

private lemma poly_factor_mul_inv {R : Type*} [CommRing R] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) (FreeAlgebra R (Fin n))) (hN : N * N = 0) :
    (1 + Polynomial.C N * Polynomial.X) * (1 - Polynomial.C N * Polynomial.X) = 1 ∧
    (1 - Polynomial.C N * Polynomial.X) * (1 + Polynomial.C N * Polynomial.X) = 1 := by
  have hsq : (Polynomial.C N * Polynomial.X) * (Polynomial.C N * Polynomial.X) = 0 :=
    calc (Polynomial.C N * Polynomial.X) * (Polynomial.C N * Polynomial.X)
      _ = Polynomial.C N * (Polynomial.X * Polynomial.C N) * Polynomial.X := by
          simp only [mul_assoc]
      _ = Polynomial.C N * (Polynomial.C N * Polynomial.X) * Polynomial.X := by
          rw [Polynomial.X_mul_C]
      _ = (Polynomial.C N * Polynomial.C N) * Polynomial.X * Polynomial.X := by
          simp only [mul_assoc]
      _ = 0 := by rw [← Polynomial.C_mul, hN, Polynomial.C_0, zero_mul, zero_mul]
  constructor <;> · simp only [mul_sub, mul_add, add_mul, sub_mul, one_mul, mul_one, hsq]; abel

private def factorPolyInv {R : Type*} [CommRing R] {n : ℕ}
    (factors : List ((Fin n → R) × (Fin n → FreeAlgebra R (Fin n)))) :
    Polynomial (Matrix (Fin n) (Fin n) (FreeAlgebra R (Fin n))) :=
  (factors.reverse.map fun p ↦
    1 - Polynomial.C (Matrix.vecMulVec (algebraMap R (FreeAlgebra R (Fin n)) ∘ p.1) p.2) *
      Polynomial.X).prod

private lemma poly_prod_mul_inv {R : Type*} [CommRing R] {n : ℕ}
    (factors : List ((Fin n → R) × (Fin n → FreeAlgebra R (Fin n))))
    (hfactors : ∀ p ∈ factors, p.2 ⬝ᵥ (algebraMap R (FreeAlgebra R (Fin n)) ∘ p.1) = 0) :
    factorPoly factors * factorPolyInv factors = 1 ∧
    factorPolyInv factors * factorPoly factors = 1 := by
  induction factors with
  | nil => simp [factorPoly, factorPolyInv]
  | cons p rest ih =>
    obtain ⟨ih1, ih2⟩ := ih fun q hq ↦ hfactors q (by simp [hq])
    let N := Matrix.vecMulVec (algebraMap R (FreeAlgebra R (Fin n)) ∘ p.1) p.2
    obtain ⟨hPQ, hQP⟩ := poly_factor_mul_inv N (vecMulVec_sq_eq_zero _ _ (hfactors p (by simp)))
    simp only [factorPoly, factorPolyInv, List.map_cons, List.reverse_cons, List.map_append,
      List.map_nil, List.prod_cons, List.prod_append, List.prod_nil, mul_one] at ih1 ih2 ⊢
    refine ⟨?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc _ _ (1 - _), ih1, one_mul, hPQ]
    · rw [mul_assoc, ← mul_assoc (1 - Polynomial.C N * Polynomial.X), hQP, one_mul, ih2]

private def polyAugDeg {R : Type*} [CommRing R] {n : ℕ}
    (P : Polynomial (Matrix (Fin n) (Fin n) (FreeAlgebra R (Fin n)))) (d : ℕ) : Prop :=
  ∀ j a b, P.coeff j a b ∈ FreeAlgebra.wordGeIdeal R (Fin n) d

private lemma polyAugDeg_add {R : Type*} [CommRing R] {n : ℕ}
    {P Q : Polynomial (Matrix (Fin n) (Fin n) (FreeAlgebra R (Fin n)))} {d : ℕ}
    (hP : polyAugDeg P d) (hQ : polyAugDeg Q d) : polyAugDeg (P + Q) d := fun j a b ↦ by
  rw [Polynomial.coeff_add, Matrix.add_apply]; exact Ideal.add_mem _ (hP j a b) (hQ j a b)

private lemma polyAugDeg_neg {R : Type*} [CommRing R] {n : ℕ}
    {P : Polynomial (Matrix (Fin n) (Fin n) (FreeAlgebra R (Fin n)))} {d : ℕ}
    (hP : polyAugDeg P d) : polyAugDeg (-P) d := fun j a b ↦ by
  rw [Polynomial.coeff_neg, Matrix.neg_apply]
  exact Submodule.neg_mem _ (hP j a b)

private lemma polyAugDeg_mul {R : Type*} [CommRing R] {n : ℕ}
    {P Q : Polynomial (Matrix (Fin n) (Fin n) (FreeAlgebra R (Fin n)))} {d e : ℕ}
    (hP : polyAugDeg P d) (hQ : polyAugDeg Q e) : polyAugDeg (P * Q) (d + e) := fun j a b ↦ by
  simp only [Polynomial.coeff_mul, Matrix.sum_apply, Matrix.mul_apply]
  exact Ideal.sum_mem _ fun p _ ↦ Ideal.sum_mem _ fun c _ ↦
    FreeAlgebra.mul_mem_wordGeIdeal (hP p.1 a c) (hQ p.2 c b)

private lemma polyAugDeg_pow {R : Type*} [CommRing R] {n : ℕ}
    {P : Polynomial (Matrix (Fin n) (Fin n) (FreeAlgebra R (Fin n)))} {d : ℕ}
    (hP : polyAugDeg P d) (r : ℕ) : polyAugDeg (P ^ r) (r * d) := by
  induction r with
  | zero => rw [pow_zero, Nat.zero_mul]; intro _ _ _ _ hw; exact False.elim (Nat.not_lt_zero _ hw)
  | succ r ih => rw [pow_succ, Nat.succ_mul]; exact polyAugDeg_mul ih hP

private lemma poly_trace_dlog_factor_mem {R : Type*} [CommRing R] {n : ℕ}
    (factors : List ((Fin n → R) × (Fin n → FreeAlgebra R (Fin n))))
    (hfactors : ∀ p ∈ factors, p.2 ⬝ᵥ (algebraMap R (FreeAlgebra R (Fin n)) ∘ p.1) = 0)
    (j : ℕ) :
    Matrix.trace ((Polynomial.derivative (factorPoly factors) * factorPolyInv factors).coeff j) ∈
      FreeAlgebra.commutatorSubspace R (Fin n) := by
  induction factors generalizing j with
  | nil => simp [factorPoly, factorPolyInv]
  | cons p rest ih =>
    have hp_dot := hfactors p (by simp)
    have hrest_dot : ∀ q ∈ rest, q.2 ⬝ᵥ (algebraMap R (FreeAlgebra R (Fin n)) ∘ q.1) = 0 :=
      fun q hq ↦ hfactors q (by simp [hq])
    let N := Matrix.vecMulVec (algebraMap R (FreeAlgebra R (Fin n)) ∘ p.1) p.2
    have hN_sq : N * N = 0 := vecMulVec_sq_eq_zero _ _ hp_dot
    have hN_tr : Matrix.trace N = 0 := by
      calc ∑ i : Fin n, algebraMap R (FreeAlgebra R (Fin n)) (p.1 i) * p.2 i
        _ = ∑ i : Fin n, p.2 i * algebraMap R (FreeAlgebra R (Fin n)) (p.1 i) :=
            Finset.sum_congr rfl fun i _ ↦ Algebra.commutes (p.1 i) (p.2 i)
        _ = 0 := hp_dot
    let P₀ := (1 : Polynomial (Matrix (Fin n) (Fin n) (FreeAlgebra R (Fin n)))) +
      Polynomial.C N * Polynomial.X
    let Q₀ := (1 : Polynomial (Matrix (Fin n) (Fin n) (FreeAlgebra R (Fin n)))) -
      Polynomial.C N * Polynomial.X
    obtain ⟨_, hQP₀⟩ := poly_factor_mul_inv N hN_sq
    obtain ⟨hM_inv, _⟩ := poly_prod_mul_inv rest hrest_dot
    have hP₀'Q₀ : Polynomial.derivative P₀ * Q₀ = Polynomial.C N := by
      have hP₀' : Polynomial.derivative P₀ = Polynomial.C N := by
        simp [P₀, Polynomial.derivative_mul]
      rw [hP₀']; simp only [Q₀, mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, hN_sq,
        Polynomial.C_0, zero_mul, sub_zero]
    have hcons : factorPoly (p :: rest) = P₀ * factorPoly rest := by
      simp [factorPoly, P₀, N]
    have hinv_cons : factorPolyInv (p :: rest) = factorPolyInv rest * Q₀ := by
      simp [factorPolyInv, Q₀, N]
    rw [hcons, hinv_cons, Polynomial.derivative_mul, add_mul,
      show (Polynomial.derivative P₀ * factorPoly rest) * (factorPolyInv rest * Q₀) =
        Polynomial.derivative P₀ * (factorPoly rest * factorPolyInv rest) * Q₀ by
        simp [mul_assoc],
      hM_inv, mul_one, hP₀'Q₀,
      show (P₀ * Polynomial.derivative (factorPoly rest)) * (factorPolyInv rest * Q₀) =
        P₀ * (Polynomial.derivative (factorPoly rest) * factorPolyInv rest) * Q₀ by
        simp [mul_assoc],
      Polynomial.coeff_add, Matrix.trace_add]
    refine Submodule.add_mem _ ?_ ?_
    · rw [Polynomial.coeff_C]; split_ifs <;> simp [hN_tr]
    · have hih := ih hrest_dot j
      have hcyc := poly_trace_mul_sub_mul_mem
        (P₀ * (Polynomial.derivative (factorPoly rest) * factorPolyInv rest)) Q₀ j
      rw [← mul_assoc Q₀ P₀, hQP₀, one_mul] at hcyc
      simpa [sub_add_cancel] using Submodule.add_mem _ hcyc hih

private lemma poly_mul_C_smul_one {F : Type*} [Field F] {n : ℕ} (c : F)
    (P : Polynomial (Matrix (Fin n) (Fin n) (FreeAlgebra F (Fin n)))) :
    P * Polynomial.C (c • (1 : Matrix (Fin n) (Fin n) (FreeAlgebra F (Fin n)))) =
      Polynomial.C (c • (1 : Matrix (Fin n) (Fin n) (FreeAlgebra F (Fin n)))) * P := by
  ext j
  simp only [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, mul_smul_comm, mul_one,
    smul_mul_assoc, one_mul]

private lemma polyEvalOne_mul {R : Type*} [Ring R] (P Q : Polynomial R) :
    (P * Q).eval 1 = P.eval 1 * Q.eval 1 :=
  Polynomial.eval₂_mul_noncomm (RingHom.id R) 1 fun _ ↦ Commute.one_right _

private lemma polyEvalOne_pow {R : Type*} [Ring R] (P : Polynomial R) (r : ℕ) :
    (P ^ r).eval 1 = (P.eval 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, polyEvalOne_mul, ih, pow_succ]

private lemma poly_neg_pow_eq {F : Type*} [Field F] {n : ℕ}
    (Δ : Polynomial (Matrix (Fin n) (Fin n) (FreeAlgebra F (Fin n)))) (m : ℕ) :
    (-Δ) ^ m =
      Polynomial.C (((-1 : F) ^ m) • (1 : Matrix (Fin n) (Fin n) (FreeAlgebra F (Fin n)))) *
        Δ ^ m := by
  let c : Matrix (Fin n) (Fin n) (FreeAlgebra F (Fin n)) := (-1 : F) • 1
  have hc_neg : -Δ = Polynomial.C c * Δ := by
    ext j; rw [Polynomial.coeff_neg, Polynomial.coeff_C_mul]
    simp [c, one_mul]
  have hcomm : Commute (Polynomial.C c) Δ := (poly_mul_C_smul_one (-1 : F) Δ).symm
  rw [hc_neg, hcomm.mul_pow]; congr 1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, ← Polynomial.C_mul, pow_succ]
    congr 1; dsimp only [c]; rw [smul_mul_assoc, one_mul, smul_smul]

private lemma poly_coeff_zero_prod_eq_one {F : Type*} [Field F] {n : ℕ}
    (factors : List ((Fin n → F) × (Fin n → FreeAlgebra F (Fin n)))) :
    (factorPoly factors).coeff 0 = 1 := by
  induction factors with
  | nil => simp [factorPoly]
  | cons p rest ih =>
    simp only [factorPoly, List.map_cons, List.prod_cons] at ih ⊢
    rw [Polynomial.mul_coeff_zero, Polynomial.coeff_add, AddMonoidAlgebra.coeff_one_zero,
      Polynomial.coeff_mul_X_zero, add_zero, ih, one_mul]

private lemma polyAugDeg_prod_sub_one {F : Type*} [Field F] {n : ℕ}
    (factors : List ((Fin n → F) × (Fin n → FreeAlgebra F (Fin n))))
    (hfactors : ∀ p ∈ factors, ∀ j, FreeAlgebra.algebraMapInv (p.2 j) = 0) :
    polyAugDeg (factorPoly factors - 1) 1 := by
  induction factors with
  | nil => simp only [factorPoly, List.map_nil, List.prod_nil, sub_self]; intro j a b w _; simp
  | cons p rest ih =>
    have hp_aug := hfactors p (by simp)
    have hrest := ih fun q hq ↦ hfactors q (by simp [hq])
    let N := Matrix.vecMulVec (algebraMap F (FreeAlgebra F (Fin n)) ∘ p.1) p.2
    have hCNX : polyAugDeg (Polynomial.C N * Polynomial.X) 1 := fun j a b ↦ by
      cases j with
      | zero => simp
      | succ j =>
        rw [Polynomial.coeff_mul_X, Polynomial.coeff_C]; split_ifs
        · simp only [N, Matrix.vecMulVec_apply, Function.comp_apply]
          exact (FreeAlgebra.wordGeIdeal F (Fin n) 1).mul_mem_left _
            (FreeAlgebra.algebraMapInv_eq_zero_iff_mem_wordGeIdeal_one.mp (hp_aug b))
        · simp
    have hP_sub : ∀ (X Y : Polynomial (Matrix (Fin n) (Fin n) (FreeAlgebra F (Fin n)))),
        (1 + X) * Y - 1 = X * Y + (Y - 1) := fun X Y ↦ by simp only [add_mul, one_mul]; abel
    simp only [factorPoly, List.map_cons, List.prod_cons] at hrest ⊢; rw [hP_sub]
    refine polyAugDeg_add ?_ hrest
    rw [show (1 : ℕ) = 1 + 0 from rfl]
    exact polyAugDeg_mul hCNX (fun _ _ _ _ hw ↦ False.elim (Nat.not_lt_zero _ hw))

private lemma polyAugDeg_deriv_of_aug {F : Type*} [Field F] {n : ℕ}
    {Δ : Polynomial (Matrix (Fin n) (Fin n) (FreeAlgebra F (Fin n)))}
    (hΔ : polyAugDeg Δ 1) : polyAugDeg (Polynomial.derivative Δ) 1 := fun j a b ↦ by
  rw [Polynomial.coeff_derivative]
  have hm : (Δ.coeff (j + 1) * ((j : Matrix (Fin n) (Fin n) (FreeAlgebra F (Fin n))) + 1)) a b =
      ((j + 1 : ℕ) : FreeAlgebra F (Fin n)) * Δ.coeff (j + 1) a b := by
    rw [show (j : Matrix (Fin n) (Fin n) (FreeAlgebra F (Fin n))) + 1 =
        (j + 1) • (1 : Matrix (Fin n) (Fin n) (FreeAlgebra F (Fin n))) by
        rw [← Nat.cast_add_one, nsmul_one],
      mul_smul_comm, mul_one, Matrix.smul_apply, nsmul_eq_mul]
  rw [hm]
  exact (FreeAlgebra.wordGeIdeal F (Fin n) 1).mul_mem_left _ (hΔ (j + 1) a b)

private lemma poly_geom_inv_eq {F : Type*} [Field F] {n : ℕ}
    (M_poly M_inv : Polynomial (Matrix (Fin n) (Fin n) (FreeAlgebra F (Fin n))))
    (hinv_l : M_inv * M_poly = 1) (k : ℕ) :
    (∑ r ∈ Finset.Icc 1 k,
      Polynomial.C (((-1 : F) ^ (r - 1)) • (1 : Matrix (Fin n) (Fin n) (FreeAlgebra F (Fin n)))) *
        ((M_poly - 1) ^ (r - 1))) =
      M_inv * (1 - (-(M_poly - 1)) ^ k) := by
  let Δ := M_poly - 1
  have hgeom' : (1 + Δ) * ∑ r ∈ Finset.range k, (-Δ) ^ r = 1 - (-Δ) ^ k := by
    have h : (1 - (-Δ)) * ∑ r ∈ Finset.range k, (-Δ) ^ r = 1 - (-Δ) ^ k := by
      clear hinv_l; induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, pow_succ']; abel
    simpa [sub_neg_eq_add] using h
  rw [show (1 : Polynomial (Matrix (Fin n) (Fin n) (FreeAlgebra F (Fin n)))) + Δ = M_poly by
    simp [Δ]] at hgeom'
  have hmul := congrArg (M_inv * ·) hgeom'
  rw [← mul_assoc, hinv_l, one_mul] at hmul
  rw [← hmul, Finset.range_eq_Ico]
  refine Finset.sum_bij (fun r _ ↦ r - 1)
    (fun r hr ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hr ⊢; omega)
    (fun r₁ hr₁ r₂ hr₂ h ↦ by simp only [Finset.mem_Icc] at hr₁ hr₂; omega)
    (fun b hb ↦ ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Ico.mp hb).2⟩, by omega⟩)
    (fun r _ ↦ (poly_neg_pow_eq Δ (r - 1)).symm)

private lemma poly_deriv_pow_trace_sub_mem {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (Δ : Polynomial (Matrix (Fin n) (Fin n) (FreeAlgebra F (Fin n))))
    {r : ℕ} (hr1 : 1 ≤ r) (j : ℕ) :
    let coeffScale := fun (c : F)
        (P : Polynomial (Matrix (Fin n) (Fin n) (FreeAlgebra F (Fin n)))) ↦
      Polynomial.C (c • (1 : Matrix (Fin n) (Fin n) (FreeAlgebra F (Fin n)))) * P
    Matrix.trace ((Polynomial.derivative
      (coeffScale ((-1 : F) ^ (r - 1) * (r : F)⁻¹) (Δ ^ r))).coeff j) -
    Matrix.trace ((coeffScale ((-1 : F) ^ (r - 1))
      (Polynomial.derivative Δ * Δ ^ (r - 1))).coeff j) ∈
      FreeAlgebra.commutatorSubspace F (Fin n) := by
  intro coeffScale
  have hcs : ∀ c P j, (coeffScale c P).coeff j = c • P.coeff j := fun c P j ↦ by
    simp only [coeffScale, Polynomial.coeff_C_mul, smul_mul_assoc, one_mul]
  rw [show Polynomial.derivative (coeffScale ((-1 : F) ^ (r - 1) * (r : F)⁻¹) (Δ ^ r)) =
      coeffScale ((-1 : F) ^ (r - 1) * (r : F)⁻¹) (Polynomial.derivative (Δ ^ r)) from by
      simp [coeffScale],
    hcs, hcs, poly_derivative_pow]
  have hsum_tr : Matrix.trace ((∑ s ∈ Finset.range r,
      Δ ^ s * Polynomial.derivative Δ * Δ ^ (r - 1 - s)).coeff j) -
      (r : F) • Matrix.trace ((Polynomial.derivative Δ * Δ ^ (r - 1)).coeff j) ∈
      FreeAlgebra.commutatorSubspace F (Fin n) := by
    change Matrix.trace ((Polynomial.lcoeff _ j) _) - _ ∈ _
    rw [map_sum, Matrix.trace_sum,
      show (r : F) • Matrix.trace ((Polynomial.derivative Δ * Δ ^ (r - 1)).coeff j) =
        ∑ _s ∈ Finset.range r, Matrix.trace ((Polynomial.derivative Δ * Δ ^ (r - 1)).coeff j) by
        rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul],
      ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    have hs' : s < r := Finset.mem_range.mp hs
    have h1 := poly_trace_mul_sub_mul_mem (Δ ^ s * Polynomial.derivative Δ) (Δ ^ (r - 1 - s)) j
    have hpow : Δ ^ (r - 1 - s) * Δ ^ s = Δ ^ (r - 1) := by
      rw [← pow_add, show r - 1 - s + s = r - 1 by omega]
    rw [← mul_assoc (Δ ^ (r - 1 - s)), hpow] at h1
    have h2 := poly_trace_mul_sub_mul_mem (Δ ^ (r - 1)) (Polynomial.derivative Δ) j
    simpa [sub_add_sub_cancel] using Submodule.add_mem _ h1 h2
  have hr0 : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsmul := Submodule.smul_mem (FreeAlgebra.commutatorSubspace F (Fin n))
    ((-1 : F) ^ (r - 1) * (r : F)⁻¹) hsum_tr
  rw [smul_sub, smul_smul,
    show (-1 : F) ^ (r - 1) * (r : F)⁻¹ * (r : F) = (-1 : F) ^ (r - 1) by
      rw [mul_assoc, inv_mul_cancel₀ hr0, mul_one],
    ← Matrix.trace_smul, ← Matrix.trace_smul] at hsmul
  exact hsmul

private lemma charZero_truncLog_deriv_proj_mem {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (factors : List ((Fin n → F) × (Fin n → FreeAlgebra F (Fin n))))
    (hfactors : ∀ p ∈ factors,
      (∀ j, FreeAlgebra.algebraMapInv (p.2 j) = 0) ∧
      p.2 ⬝ᵥ (algebraMap F (FreeAlgebra F (Fin n)) ∘ p.1) = 0)
    (k j : ℕ) :
    FreeAlgebra.wordProj F (Fin n) k
      (Matrix.trace ((Polynomial.derivative (truncLogPoly factors k)).coeff j)) ∈
      FreeAlgebra.commutatorSubspace F (Fin n) := by
  let A := FreeAlgebra F (Fin n)
  let M_poly := factorPoly factors
  let Δ := M_poly - 1
  let M_inv := factorPolyInv factors
  obtain ⟨_, hinv_l⟩ := poly_prod_mul_inv factors (fun q hq ↦ (hfactors q hq).2)
  have hΔ_aug : polyAugDeg Δ 1 :=
    polyAugDeg_prod_sub_one factors (fun q hq ↦ (hfactors q hq).1)
  have hΔ'_aug : polyAugDeg (Polynomial.derivative Δ) 1 := polyAugDeg_deriv_of_aug hΔ_aug
  have hgeom := poly_geom_inv_eq M_poly M_inv hinv_l k
  let coeffScale (c : F) (P : Polynomial (Matrix (Fin n) (Fin n) A)) :=
    Polynomial.C (c • (1 : Matrix (Fin n) (Fin n) A)) * P
  have hL'_step : Matrix.trace ((Polynomial.derivative (truncLogPoly factors k)).coeff j) -
      Matrix.trace ((Polynomial.derivative Δ * (M_inv * (1 - (-Δ) ^ k))).coeff j) ∈
      FreeAlgebra.commutatorSubspace F (Fin n) := by
    have hL_eq : Matrix.trace ((Polynomial.derivative (truncLogPoly factors k)).coeff j) =
        ∑ r ∈ Finset.Icc 1 k, Matrix.trace ((Polynomial.derivative
          (coeffScale ((-1 : F) ^ (r - 1) * (r : F)⁻¹) (Δ ^ r))).coeff j) := by
      simp only [truncLogPoly, Polynomial.derivative_sum, ← Matrix.trace_sum]
      congr 1; exact map_sum (Polynomial.lcoeff _ j) _ _
    have hR_eq : Matrix.trace ((Polynomial.derivative Δ * (M_inv * (1 - (-Δ) ^ k))).coeff j) =
        ∑ r ∈ Finset.Icc 1 k, Matrix.trace ((coeffScale ((-1 : F) ^ (r - 1))
          (Polynomial.derivative Δ * Δ ^ (r - 1))).coeff j) := by
      rw [← hgeom, Finset.mul_sum, ← Matrix.trace_sum]
      congr 1; change (Polynomial.lcoeff _ j) _ = _
      rw [map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Polynomial.lcoeff_apply, coeffScale]
      rw [← mul_assoc, poly_mul_C_smul_one, mul_assoc]
    rw [hL_eq, hR_eq, ← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun r hr ↦
      poly_deriv_pow_trace_sub_mem Δ (Finset.mem_Icc.mp hr).1 j
  have hrem_aug : polyAugDeg (Polynomial.derivative Δ * M_inv * (-Δ) ^ k) (k + 1) := by
    rw [show k + 1 = (1 + 0) + k * 1 by omega]
    exact polyAugDeg_mul
      (polyAugDeg_mul hΔ'_aug (fun _ _ _ _ hw ↦ False.elim (Nat.not_lt_zero _ hw)))
      (polyAugDeg_pow (polyAugDeg_neg hΔ_aug) k)
  have hrem_proj : FreeAlgebra.wordProj F (Fin n) k
      (Matrix.trace ((Polynomial.derivative Δ * M_inv * (-Δ) ^ k).coeff j)) = 0 := by
    change FreeAlgebra.wordProj F (Fin n) k
      (∑ i, ((Polynomial.derivative Δ * M_inv * (-Δ) ^ k).coeff j) i i) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ ↦
      FreeAlgebra.wordProj_eq_zero_of_mem_wordGeIdeal (Nat.lt_succ_self k) (hrem_aug j i i)
  have hM'_inv := poly_trace_dlog_factor_mem factors (fun q hq ↦ (hfactors q hq).2) j
  rw [show Polynomial.derivative (factorPoly factors) = Polynomial.derivative Δ by
    simp [Δ, M_poly]] at hM'_inv
  have hsplit : Polynomial.derivative Δ * (M_inv * (1 - (-Δ) ^ k)) =
      Polynomial.derivative Δ * M_inv - Polynomial.derivative Δ * M_inv * (-Δ) ^ k := by
    rw [mul_sub M_inv, mul_one, mul_sub (Polynomial.derivative Δ), mul_assoc]
  rw [hsplit, Polynomial.coeff_sub, Matrix.trace_sub] at hL'_step
  have hcomb := Submodule.add_mem _ (FreeAlgebra.wordProj_commutatorSubspace k hL'_step)
    (FreeAlgebra.wordProj_commutatorSubspace k hM'_inv)
  rw [map_sub, map_sub, hrem_proj, sub_zero, sub_add_cancel] at hcomb
  exact hcomb

private lemma charZero_truncated_log_trace_mem {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (factors : List ((Fin n → F) × (Fin n → FreeAlgebra F (Fin n))))
    (hfactors : ∀ p ∈ factors,
      (∀ j, FreeAlgebra.algebraMapInv (p.2 j) = 0) ∧
      p.2 ⬝ᵥ (algebraMap F (FreeAlgebra F (Fin n)) ∘ p.1) = 0)
    (k : ℕ) :
    FreeAlgebra.wordProj F (Fin n) k (Matrix.trace
      (∑ r ∈ Finset.Icc 1 k,
        (((-1 : F) ^ (r - 1) * (r : F)⁻¹) • ((factorMat factors - 1) ^ r)))) ∈
      FreeAlgebra.commutatorSubspace F (Fin n) := by
  classical
  let A := FreeAlgebra F (Fin n)
  let M_poly := factorPoly factors
  let Δ := M_poly - 1
  have hΔ0 : Δ.coeff 0 = 0 := by
    simp [Δ, M_poly, poly_coeff_zero_prod_eq_one]
  let L := truncLogPoly factors k
  have hL0 : L.coeff 0 = 0 := by
    change (Polynomial.lcoeff (Matrix (Fin n) (Fin n) A) 0) L = 0
    simp only [L, truncLogPoly, map_sum]; refine Finset.sum_eq_zero fun r hr ↦ ?_
    obtain ⟨r', rfl⟩ :=
      Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hr).1)
    change (Polynomial.C (((-1 : F) ^ (r'.succ - 1) * (r'.succ : F)⁻¹) •
      (1 : Matrix (Fin n) (Fin n) A)) * Δ ^ (r' + 1)).coeff 0 = 0
    rw [Polynomial.coeff_C_mul, pow_succ, Polynomial.mul_coeff_zero, hΔ0, mul_zero, mul_zero]
  have hL_coeff : ∀ m : ℕ, FreeAlgebra.wordProj F (Fin n) k (Matrix.trace (L.coeff m)) ∈
      FreeAlgebra.commutatorSubspace F (Fin n) := fun m ↦ by
    cases m with
    | zero => simp [hL0]
    | succ m =>
      have hd := charZero_truncLog_deriv_proj_mem factors hfactors k m
      change FreeAlgebra.wordProj F (Fin n) k (Matrix.trace ((Polynomial.derivative L).coeff m)) ∈
        FreeAlgebra.commutatorSubspace F (Fin n) at hd
      rw [Polynomial.coeff_derivative] at hd
      have hmul : L.coeff (m + 1) * ((m : Matrix (Fin n) (Fin n) A) + 1) =
          (m + 1) • L.coeff (m + 1) := by
        rw [show (m : Matrix (Fin n) (Fin n) A) + 1 =
            (m + 1) • (1 : Matrix (Fin n) (Fin n) A) by rw [← Nat.cast_succ, nsmul_one],
          mul_smul_comm, mul_one]
      rw [hmul, Matrix.trace_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul F] at hd
      have hm0 : ((m + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hsm := Submodule.smul_mem (FreeAlgebra.commutatorSubspace F (Fin n))
        (((m + 1 : ℕ) : F)⁻¹) hd
      rwa [smul_smul, inv_mul_cancel₀ hm0, one_smul] at hsm
  have hLeval : FreeAlgebra.wordProj F (Fin n) k (Matrix.trace (L.eval 1)) ∈
      FreeAlgebra.commutatorSubspace F (Fin n) := by
    rw [Polynomial.eval_eq_sum_range, Matrix.trace_sum, map_sum]
    exact Submodule.sum_mem _ fun m _ ↦ by simpa using hL_coeff m
  have hLeval_eq : L.eval 1 = ∑ r ∈ Finset.Icc 1 k,
      ((-1 : F) ^ (r - 1) * (r : F)⁻¹) • ((M_poly.eval 1 - 1) ^ r) := by
    change (Polynomial.eval₂AddMonoidHom (RingHom.id _) 1) L = _
    simp only [L, truncLogPoly, map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    change (Polynomial.C (((-1 : F) ^ (r - 1) * (r : F)⁻¹) •
      (1 : Matrix (Fin n) (Fin n) A)) * (Δ ^ r)).eval 1 = _
    rw [polyEvalOne_mul, Polynomial.eval_C, polyEvalOne_pow, smul_mul_assoc, one_mul]
    dsimp only [Δ]; rw [Polynomial.eval_sub, Polynomial.eval_one]
  have hMeval : M_poly.eval 1 = factorMat factors := by
    clear hL0 hL_coeff hLeval hLeval_eq hΔ0 Δ L
    induction factors with
    | nil => simp [M_poly, factorPoly, factorMat]
    | cons p rest ih =>
      have hrest := ih fun q hq ↦ hfactors q (by simp [hq])
      simp only [M_poly, factorPoly, factorMat, List.map_cons, List.prod_cons] at hrest ⊢
      rw [polyEvalOne_mul, hrest]; simp
  rwa [hLeval_eq, hMeval] at hLeval

private lemma charZero_trace_mem_of_factors {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (factors : List ((Fin n → K) × (Fin n → FreeAlgebra K (Fin n))))
    (hfactors : ∀ p ∈ factors,
      (∀ j, FreeAlgebra.algebraMapInv (p.2 j) = 0) ∧
      p.2 ⬝ᵥ (algebraMap K (FreeAlgebra K (Fin n)) ∘ p.1) = 0)
    {k : ℕ} (hk : 1 ≤ k)
    (hvan : ∀ d < k, ∀ a b : Fin n,
      FreeAlgebra.wordProj K (Fin n) d ((factorMat factors - 1) a b) = 0) :
    FreeAlgebra.wordProj K (Fin n) k (Matrix.trace (factorMat factors - 1)) ∈
      FreeAlgebra.commutatorSubspace K (Fin n) := by
  let M := factorMat factors
  have hM_aug : ∀ a b, (M - 1) a b ∈ FreeAlgebra.wordGeIdeal K (Fin n) k := fun a b w hw ↦ by
    have h0 := congrArg (fun x ↦ (FreeAlgebra.equivMonoidAlgebraFreeMonoid x).coeff w)
      (hvan w.toList.length hw a b)
    simpa [FreeAlgebra.coeff_wordProj] using h0
  have hpow_aug : ∀ r : ℕ, 2 ≤ r → ∀ a b,
      ((M - 1) ^ r) a b ∈ FreeAlgebra.wordGeIdeal K (Fin n) (k + 1) := by
    intro r hr a b
    have hge : ∀ s : ℕ, 1 ≤ s → ∀ p q,
        ((M - 1) ^ s) p q ∈ FreeAlgebra.wordGeIdeal K (Fin n) (s * k) := by
      intro s _; induction s with
      | zero => intro p q _ hw; simp at hw
      | succ s ih =>
        intro p q
        by_cases hs : s = 0
        · subst hs; simpa using hM_aug p q
        · rw [pow_succ, Nat.succ_mul]; simp only [Matrix.mul_apply]
          exact Ideal.sum_mem _ fun c _ ↦
            FreeAlgebra.mul_mem_wordGeIdeal (ih (Nat.pos_of_ne_zero hs) p c) (hM_aug c q)
    exact FreeAlgebra.wordGeIdeal_antitone (by nlinarith) (hge r (by omega) a b)
  have hlog := charZero_truncated_log_trace_mem factors hfactors k
  have hIcc : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
    ext r; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hsplit : FreeAlgebra.wordProj K (Fin n) k (Matrix.trace
      (∑ r ∈ Finset.Icc 1 k, (((-1 : K) ^ (r - 1) * (r : K)⁻¹) • ((M - 1) ^ r)))) =
      FreeAlgebra.wordProj K (Fin n) k (Matrix.trace (M - 1)) := by
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, pow_zero, Nat.cast_one, inv_one, mul_one, one_smul, pow_one,
      Matrix.trace_add, map_add]
    have hrest0 : FreeAlgebra.wordProj K (Fin n) k (Matrix.trace
        (∑ r ∈ Finset.Icc 2 k, (((-1 : K) ^ (r - 1) * (r : K)⁻¹) • ((M - 1) ^ r)))) = 0 := by
      rw [Matrix.trace_sum, map_sum]; refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Matrix.trace_smul, map_smul]
      have h0 : FreeAlgebra.wordProj K (Fin n) k (Matrix.trace ((M - 1) ^ r)) = 0 := by
        change FreeAlgebra.wordProj K (Fin n) k (∑ i, ((M - 1) ^ r) i i) = 0
        rw [map_sum]
        exact Finset.sum_eq_zero fun i _ ↦ FreeAlgebra.wordProj_eq_zero_of_mem_wordGeIdeal
          (Nat.lt_succ_self k) (hpow_aug r (Finset.mem_Icc.mp hr).1 i i)
      rw [h0, smul_zero]
    rw [hrest0, add_zero]
  rwa [hsplit] at hlog

end CharZeroTrace

/-! ### 2. Positive Characteristic Witt Descent -/

section CharPTrace

private lemma witt_p_dvd_of_constantCoeff_eq_zero {K : Type*} [CommRing K] (p : ℕ)
    [Fact p.Prime] [CharP K p] [PerfectRing K p] {x : WittVector p K}
    (hx : WittVector.constantCoeff x = 0) : (p : WittVector p K) ∣ x := by
  by_cases hx0 : x = 0
  · subst hx0; exact dvd_zero _
  · obtain ⟨m, b, hb0, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx0
    have hm : 1 ≤ m := by
      by_contra h0; have hm0 : m = 0 := by omega
      subst hm0; simp only [pow_zero, one_mul, WittVector.constantCoeff_apply] at hx
      exact hb0 hx
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
    rw [pow_succ', mul_assoc]; exact dvd_mul_right _ _

private lemma witt_charZero {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    CharZero (WittVector p K) := by
  constructor; intro m n hmn
  have hsub : ((m : ℤ) - (n : ℤ) : WittVector p K) = 0 := by
    simp only [Int.cast_natCast, hmn, sub_self]
  by_contra hne
  wlog hlt : m < n
  · exact this p hmn.symm (by simpa using neg_eq_zero.mpr hsub) (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 1 ≤ k ∧ n = m + k := ⟨n - m, by omega, by omega⟩
  have hk0 : (k : WittVector p K) = 0 := by
    have h1 : (m : WittVector p K) + 0 = (m : WittVector p K) + (k : WittVector p K) := by
      calc (m : WittVector p K) + 0 = (m : WittVector p K) := add_zero _
        _ = (n : WittVector p K) := hmn
        _ = ((m + k : ℕ) : WittVector p K) := congrArg Nat.cast hk.2
        _ = (m : WittVector p K) + (k : WittVector p K) := Nat.cast_add m k
    exact (add_left_cancel h1).symm
  have hnd : ¬ p ∣ k / p ^ k.factorization p := Nat.not_dvd_ordCompl Fact.out (by omega)
  have hk_eq : k = p ^ k.factorization p * (k / p ^ k.factorization p) :=
    (Nat.ordProj_mul_ordCompl_eq_self k p).symm
  rw [hk_eq, Nat.cast_mul, Nat.cast_pow, mul_eq_zero] at hk0
  rcases hk0 with ha0 | hb0
  · exact pow_ne_zero _ (WittVector.p_ne_zero p K) ha0
  · have hc0 : (WittVector.constantCoeff : WittVector p K →+* K)
        ((k / p ^ k.factorization p : ℕ) : WittVector p K) = 0 := by
      rw [hb0, map_zero]
    rw [map_natCast, CharP.cast_eq_zero_iff K p] at hc0
    exact hnd hc0

private lemma baseChange_factors_spec {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (σ : R →+* S) (factors : List ((Fin n → R) × (Fin n → FreeAlgebra R (Fin n))))
    (hfactors : ∀ q ∈ factors,
      (∀ j, FreeAlgebra.algebraMapInv (q.2 j) = 0) ∧
      q.2 ⬝ᵥ (algebraMap R (FreeAlgebra R (Fin n)) ∘ q.1) = 0) :
    ∀ q ∈ factors.map fun q ↦ (σ ∘ q.1, FreeAlgebra.baseChangeRingHom σ ∘ q.2),
      (∀ j, FreeAlgebra.algebraMapInv (q.2 j) = 0) ∧
      q.2 ⬝ᵥ (algebraMap S (FreeAlgebra S (Fin n)) ∘ q.1) = 0 := by
  rintro ⟨φ, ψ⟩ hq
  obtain ⟨q₀, hq₀, hq_eq⟩ := List.mem_map.mp hq
  obtain ⟨haug, hdot⟩ := hfactors q₀ hq₀
  have h1 : σ ∘ q₀.1 = φ := congrArg Prod.fst hq_eq
  have h2 : FreeAlgebra.baseChangeRingHom σ ∘ q₀.2 = ψ := congrArg Prod.snd hq_eq
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hj : FreeAlgebra.baseChangeRingHom σ (q₀.2 j) = ψ j := congrFun h2 j
    dsimp only; rw [← hj]; simp [FreeAlgebra.algebraMapInv_baseChangeRingHom, haug j]
  · have hdot' := congrArg (FreeAlgebra.baseChangeRingHom σ) hdot
    rw [map_zero, dotProduct, map_sum] at hdot'
    dsimp only; rw [← h1, ← h2, dotProduct]
    refine Eq.trans ?_ hdot'
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Function.comp_apply, map_mul, FreeAlgebra.baseChangeRingHom_algebraMap]

private lemma liftSingleFactorWitt {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {n : ℕ}
    (φ : Fin n → K) (ψ : Fin n → FreeAlgebra K (Fin n))
    (haug : ∀ j, FreeAlgebra.algebraMapInv (ψ j) = 0)
    (hdot : ψ ⬝ᵥ (algebraMap K (FreeAlgebra K (Fin n)) ∘ φ) = 0) :
    ∃ qw : (Fin n → WittVector p K) × (Fin n → FreeAlgebra (WittVector p K) (Fin n)),
      ((∀ j, FreeAlgebra.algebraMapInv (qw.2 j) = 0) ∧
        qw.2 ⬝ᵥ (algebraMap (WittVector p K) (FreeAlgebra (WittVector p K) (Fin n)) ∘ qw.1) = 0) ∧
      (∀ j, WittVector.constantCoeff (qw.1 j) = φ j) ∧
      (∀ j, FreeAlgebra.baseChangeRingHom WittVector.constantCoeff (qw.2 j) = ψ j) := by
  classical
  let W := WittVector p K
  let π : W →+* K := WittVector.constantCoeff
  let liftS (x : K) : W := WittVector.mk p fun m ↦ if m = 0 then x else 0
  have hπ_liftS : ∀ x : K, π (liftS x) = x := fun _ ↦ rfl
  have hliftS_zero : liftS 0 = 0 := by ext m; simp [liftS, WittVector.zero_coeff]
  let liftFA (f : FreeAlgebra K (Fin n)) : FreeAlgebra W (Fin n) :=
    FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm
      (MonoidAlgebra.ofCoeff ((FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.mapRange
        liftS hliftS_zero))
  have hπ_liftFA : ∀ f, FreeAlgebra.baseChangeRingHom π (liftFA f) = f := fun f ↦ by
    apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective; ext w
    simp only [FreeAlgebra.coeff_baseChangeRingHom, liftFA, AlgEquiv.apply_symm_apply,
      MonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply, hπ_liftS]
  have haug_liftFA : ∀ {f}, FreeAlgebra.algebraMapInv f = 0 →
      FreeAlgebra.algebraMapInv (liftFA f) = 0 := fun {f} hf ↦ by
    rw [FreeAlgebra.algebraMapInv_eq_zero_iff_mem_wordGeIdeal_one] at hf ⊢
    intro w hw
    simp only [liftFA, AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_ofCoeff,
      Finsupp.mapRange_apply]
    rw [hf w hw, hliftS_zero]
  let φw : Fin n → W := fun j ↦ liftS (φ j)
  by_cases hex : ∃ i₀ : Fin n, φ i₀ ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hex
    have hu_unit : IsUnit (φw i₀) :=
      WittVector.isUnit_of_coeff_zero_ne_zero (φw i₀) (by simpa [φw, liftS] using hi₀)
    let u : Wˣ := hu_unit.unit
    let S_rem : FreeAlgebra W (Fin n) :=
      ∑ m ∈ Finset.univ.erase i₀, liftFA (ψ m) * algebraMap W (FreeAlgebra W (Fin n)) (φw m)
    let ψw : Fin n → FreeAlgebra W (Fin n) := fun j ↦
      if j = i₀ then -((↑u⁻¹ : W) • S_rem) else liftFA (ψ j)
    refine ⟨(φw, ψw), ⟨fun j ↦ ?_, ?_⟩, fun j ↦ hπ_liftS _, fun j ↦ ?_⟩
    · by_cases hj : j = i₀
      · subst hj; simp only [ψw, ite_eq_left rfl]
        rw [FreeAlgebra.algebraMapInv_eq_zero_iff_mem_wordGeIdeal_one, Algebra.smul_def]
        refine Submodule.neg_mem _ ((FreeAlgebra.wordGeIdeal W (Fin n) 1).mul_mem_left _
          (Ideal.sum_mem _ fun m _ ↦ FreeAlgebra.mul_mem_wordGeIdeal_right
            (FreeAlgebra.algebraMapInv_eq_zero_iff_mem_wordGeIdeal_one.mp
              (haug_liftFA (haug m))) _))
      · simp only [ψw, ite_eq_right hj]; exact haug_liftFA (haug j)
    · rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp only [ψw, ite_eq_left rfl, Function.comp_apply]
      rw [← hu_unit.unit_spec, neg_mul, smul_mul_assoc, ← Algebra.commutes (u : W) S_rem,
        ← Algebra.smul_def, smul_smul, Units.inv_mul, one_smul]
      have hrem_eq : (∑ m ∈ Finset.univ.erase i₀,
          (if m = i₀ then -((↑u⁻¹ : W) • S_rem) else liftFA (ψ m)) *
            algebraMap W (FreeAlgebra W (Fin n)) (φw m)) = S_rem :=
        Finset.sum_congr rfl fun m hm ↦ by simp [(Finset.mem_erase.mp hm).1]
      rw [hrem_eq, neg_add_cancel]
    · by_cases hj : j = i₀
      · subst hj; simp only [ψw, ite_eq_left rfl, map_neg, FreeAlgebra.baseChangeRingHom_smul]
        have hπu : π (u : W) = φ j := by
          dsimp only [u]; rw [hu_unit.unit_spec]; exact hπ_liftS (φ j)
        have hπ_inv : π (↑u⁻¹ : W) = (φ j)⁻¹ := by
          have h1 : π (u : W) * π (↑u⁻¹ : W) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
          rw [hπu] at h1
          calc π (↑u⁻¹ : W) = (φ j)⁻¹ * (φ j * π (↑u⁻¹ : W)) := by
                rw [← mul_assoc, inv_mul_cancel₀ hi₀, one_mul]
            _ = (φ j)⁻¹ := by rw [h1, mul_one]
        have hS : FreeAlgebra.baseChangeRingHom π S_rem =
            ∑ m ∈ Finset.univ.erase j, ψ m * algebraMap K (FreeAlgebra K (Fin n)) (φ m) := by
          simp only [S_rem, map_sum, map_mul, hπ_liftFA,
            FreeAlgebra.baseChangeRingHom_algebraMap, φw, hπ_liftS]
        have hdot' : ψ j * algebraMap K (FreeAlgebra K (Fin n)) (φ j) +
            ∑ m ∈ Finset.univ.erase j, ψ m * algebraMap K (FreeAlgebra K (Fin n)) (φ m) = 0 := by
          rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hdot
          exact hdot
        have hS' : (∑ m ∈ Finset.univ.erase j, ψ m *
            algebraMap K (FreeAlgebra K (Fin n)) (φ m)) = -(φ j • ψ j) := by
          rw [← Algebra.commutes (φ j) (ψ j), ← Algebra.smul_def] at hdot'
          exact eq_neg_of_add_eq_zero_right hdot'
        rw [hπ_inv, hS, hS', smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hi₀, one_smul]
      · simp only [ψw, ite_eq_right hj]; exact hπ_liftFA (ψ j)
  · push Not at hex
    refine ⟨(φw, fun j ↦ liftFA (ψ j)), ⟨fun j ↦ haug_liftFA (haug j), ?_⟩,
      fun j ↦ hπ_liftS _, fun j ↦ hπ_liftFA _⟩
    exact Finset.sum_eq_zero fun j _ ↦ by simp [φw, hex j, hliftS_zero]

private lemma exists_lift_factors_to_witt {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {n : ℕ}
    (factors : List ((Fin n → K) × (Fin n → FreeAlgebra K (Fin n))))
    (hfactors : ∀ q ∈ factors,
      (∀ j, FreeAlgebra.algebraMapInv (q.2 j) = 0) ∧
      q.2 ⬝ᵥ (algebraMap K (FreeAlgebra K (Fin n)) ∘ q.1) = 0) :
    ∃ factors_W : List ((Fin n → WittVector p K) ×
        (Fin n → FreeAlgebra (WittVector p K) (Fin n))),
      (∀ qw ∈ factors_W,
        (∀ j, FreeAlgebra.algebraMapInv (qw.2 j) = 0) ∧
        qw.2 ⬝ᵥ (algebraMap (WittVector p K) (FreeAlgebra (WittVector p K) (Fin n)) ∘ qw.1) = 0) ∧
      (factorMat factors_W).map (FreeAlgebra.baseChangeRingHom WittVector.constantCoeff) =
        factorMat factors := by
  induction factors with
  | nil => exact ⟨[], fun _ h ↦ by simp at h, by simp [factorMat]⟩
  | cons q rest ih =>
    obtain ⟨φ, ψ⟩ := q
    obtain ⟨hφψ_aug, hφψ_dot⟩ := hfactors (φ, ψ) (by simp)
    obtain ⟨rest_W, hrest_W, hrest_prod⟩ := ih fun r hr ↦ hfactors r (by simp [hr])
    obtain ⟨qw, hqw_prop, hqw1, hqw2⟩ := liftSingleFactorWitt p φ ψ hφψ_aug hφψ_dot
    refine ⟨qw :: rest_W, fun r hr ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hqw_prop
      · exact hrest_W r hr
    · let f := FreeAlgebra.baseChangeRingHom (X := Fin n)
        (WittVector.constantCoeff : WittVector p K →+* K)
      change f.mapMatrix ((1 + _) * factorMat rest_W) = (1 + _) * factorMat rest
      rw [map_mul]
      change _ * (factorMat rest_W).map (FreeAlgebra.baseChangeRingHom WittVector.constantCoeff) = _
      rw [hrest_prod]
      congr 1
      ext a b
      by_cases hab : a = b <;>
        simp [f, hab, Matrix.vecMulVec_apply, map_add, map_mul, hqw1, hqw2,
          FreeAlgebra.baseChangeRingHom_algebraMap]

private lemma prod_factors_sub_one_mem_wordGeIdeal {R : Type*} [CommRing R] {n : ℕ}
    (factors : List ((Fin n → R) × (Fin n → FreeAlgebra R (Fin n))))
    (hfactors : ∀ q ∈ factors, ∀ j, FreeAlgebra.algebraMapInv (q.2 j) = 0) (a b : Fin n) :
    (factorMat factors - 1) a b ∈ FreeAlgebra.wordGeIdeal R (Fin n) 1 := by
  induction factors generalizing a b with
  | nil => simp [factorMat]
  | cons q rest ih =>
    have hq := hfactors q (by simp)
    have hrest : ∀ r ∈ rest, ∀ j, FreeAlgebra.algebraMapInv (r.2 j) = 0 :=
      fun r hr ↦ hfactors r (by simp [hr])
    let N := Matrix.vecMulVec (algebraMap R (FreeAlgebra R (Fin n)) ∘ q.1) q.2
    let Y := factorMat rest
    have hN : ∀ p s, N p s ∈ FreeAlgebra.wordGeIdeal R (Fin n) 1 := fun p s ↦ by
      simp only [N, Matrix.vecMulVec_apply, Function.comp_apply]
      exact (FreeAlgebra.wordGeIdeal R (Fin n) 1).mul_mem_left _
        (FreeAlgebra.algebraMapInv_eq_zero_iff_mem_wordGeIdeal_one.mp (hq s))
    have hsplit : (1 + N) * Y - 1 = N * Y + (Y - 1) := by simp only [add_mul, one_mul]; abel
    simp only [factorMat, List.map_cons, List.prod_cons]
    change ((1 + N) * Y - 1) a b ∈ _
    rw [hsplit, Matrix.add_apply]; refine Ideal.add_mem _ ?_ (ih hrest a b)
    rw [Matrix.mul_apply]
    exact Ideal.sum_mem _ fun c _ ↦ FreeAlgebra.mul_mem_wordGeIdeal_right (hN a c) _

private lemma pow_add_smul_sub_mem {R : Type*} [CommRing R] {n k : ℕ} (hk : 1 ≤ k)
    (c : R) (E B_ge : Matrix (Fin n) (Fin n) (FreeAlgebra R (Fin n)))
    (hE : ∀ a b, E a b ∈ FreeAlgebra.wordGeIdeal R (Fin n) 1)
    (hB : ∀ a b, B_ge a b ∈ FreeAlgebra.wordGeIdeal R (Fin n) k) :
    ∀ r : ℕ, 1 ≤ r → ∀ a b,
      (((c • E + B_ge) ^ r) - c ^ r • (E ^ r)) a b ∈
        FreeAlgebra.wordGeIdeal R (Fin n) (k + r - 1) := by
  have hcE : ∀ a b, (c • E) a b ∈ FreeAlgebra.wordGeIdeal R (Fin n) 1 := fun a b ↦ by
    rw [Matrix.smul_apply, Algebra.smul_def]
    exact (FreeAlgebra.wordGeIdeal R (Fin n) 1).mul_mem_left _ (hE a b)
  have hbase : ∀ a b, (c • E + B_ge) a b ∈ FreeAlgebra.wordGeIdeal R (Fin n) 1 := fun a b ↦ by
    rw [Matrix.add_apply]
    exact Ideal.add_mem _ (hcE a b) (FreeAlgebra.wordGeIdeal_antitone hk (hB a b))
  have hpow : ∀ s : ℕ, ∀ a b, ((c • E + B_ge) ^ s) a b ∈ FreeAlgebra.wordGeIdeal R (Fin n) s := by
    intro s; induction s with
    | zero => intro a b _ hw; exact False.elim (Nat.not_lt_zero _ hw)
    | succ s ih =>
      intro a b; rw [pow_succ, Matrix.mul_apply]
      exact Ideal.sum_mem _ fun d _ ↦ FreeAlgebra.mul_mem_wordGeIdeal (ih a d) (hbase d b)
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    intro a b
    by_cases hr0 : r = 0
    · subst hr0; simpa using hB a b
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hrec : (c • E + B_ge) ^ (r + 1) - c ^ (r + 1) • (E ^ (r + 1)) =
          (c • E + B_ge) ^ r * B_ge +
            (((c • E + B_ge) ^ r - c ^ r • (E ^ r)) * (c • E)) := by
        rw [pow_succ, pow_succ E]
        rw [show c ^ (r + 1) • (E ^ r * E) = (c ^ r • E ^ r) * (c • E) by
          rw [pow_succ', mul_smul_comm, smul_mul_assoc, smul_smul]]
        simp only [mul_add, sub_mul]; abel
      rw [hrec, Matrix.add_apply]; refine Ideal.add_mem _ ?_ ?_
      · rw [Matrix.mul_apply]; refine Ideal.sum_mem _ fun d _ ↦ ?_
        rw [show k + (r + 1) - 1 = r + k by omega]
        exact FreeAlgebra.mul_mem_wordGeIdeal (hpow r a d) (hB d b)
      · rw [Matrix.mul_apply]; refine Ideal.sum_mem _ fun d _ ↦ ?_
        rw [show k + (r + 1) - 1 = (k + r - 1) + 1 by omega]
        exact FreeAlgebra.mul_mem_wordGeIdeal (ih hr1 a d) (hcE d b)

private lemma wittFactorsSplit {Kp : Type*} [Field Kp] (p : ℕ) [Fact p.Prime]
    [CharP Kp p] [PerfectRing Kp p] {n k : ℕ} (hk : 1 ≤ k)
    (factors_W : List ((Fin n → WittVector p Kp) ×
      (Fin n → FreeAlgebra (WittVector p Kp) (Fin n))))
    (hfactors_W : ∀ qw ∈ factors_W,
      (∀ j, FreeAlgebra.algebraMapInv (qw.2 j) = 0) ∧
      qw.2 ⬝ᵥ (algebraMap (WittVector p Kp) (FreeAlgebra (WittVector p Kp) (Fin n)) ∘ qw.1) = 0)
    (M_Kp : Matrix (Fin n) (Fin n) (FreeAlgebra Kp (Fin n)))
    (hMW_red : (factorMat factors_W).map
        (FreeAlgebra.baseChangeRingHom WittVector.constantCoeff) = M_Kp)
    (hvan_Kp : ∀ d < k, ∀ a b : Fin n, FreeAlgebra.wordProj Kp (Fin n) d ((M_Kp - 1) a b) = 0) :
    ∃ E_lt : Matrix (Fin n) (Fin n) (FreeAlgebra (WittVector p Kp) (Fin n)),
      ∀ r : ℕ, 2 ≤ r →
        FreeAlgebra.wordProj (WittVector p Kp) (Fin n) k
          (Matrix.trace ((factorMat factors_W - 1) ^ r)) =
          (p : WittVector p Kp) ^ r •
            FreeAlgebra.wordProj (WittVector p Kp) (Fin n) k (Matrix.trace (E_lt ^ r)) := by
  classical
  let π : WittVector p Kp →+* Kp := WittVector.constantCoeff
  let B := factorMat factors_W - 1
  let B_lt : Matrix (Fin n) (Fin n) (FreeAlgebra (WittVector p Kp) (Fin n)) :=
    B.map fun x ↦ ∑ d ∈ Finset.range k, FreeAlgebra.wordProj (WittVector p Kp) (Fin n) d x
  let B_ge : Matrix (Fin n) (Fin n) (FreeAlgebra (WittVector p Kp) (Fin n)) := B - B_lt
  have hB_ge_mem : ∀ a b, B_ge a b ∈ FreeAlgebra.wordGeIdeal (WittVector p Kp) (Fin n) k :=
    fun a b ↦ FreeAlgebra.sum_wordProj_mem_wordGeIdeal k (B a b)
  have hB_aug : ∀ a b, B a b ∈ FreeAlgebra.wordGeIdeal (WittVector p Kp) (Fin n) 1 :=
    prod_factors_sub_one_mem_wordGeIdeal factors_W (fun q hq ↦ (hfactors_W q hq).1)
  have hBmap : B.map (FreeAlgebra.baseChangeRingHom π) = M_Kp - 1 := by
    let f := FreeAlgebra.baseChangeRingHom (X := Fin n) π
    change f.mapMatrix B = M_Kp - 1
    dsimp only [B]
    rw [map_sub, map_one]
    change (factorMat factors_W).map (FreeAlgebra.baseChangeRingHom π) - 1 = _
    rw [hMW_red]
  have hB_lt_red : ∀ a b, FreeAlgebra.baseChangeRingHom π (B_lt a b) = 0 := fun a b ↦ by
    simp only [B_lt, Matrix.map_apply, map_sum]; refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hsub : FreeAlgebra.baseChangeRingHom π (B a b) = (M_Kp - 1) a b := by
      rw [← hBmap, Matrix.map_apply]
    rw [← FreeAlgebra.wordProj_baseChangeRingHom, hsub, hvan_Kp d (Finset.mem_range.mp hd) a b]
  let divC (x : WittVector p Kp) : WittVector p Kp :=
    if x = 0 then 0 else
      if h : π x = 0 then Classical.choose (witt_p_dvd_of_constantCoeff_eq_zero p h) else 0
  have hdivC_zero : divC 0 = 0 := ite_eq_left rfl
  let divFA (f : FreeAlgebra (WittVector p Kp) (Fin n)) :
      FreeAlgebra (WittVector p Kp) (Fin n) :=
    FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm
      (MonoidAlgebra.ofCoeff ((FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.mapRange
        divC hdivC_zero))
  let E_lt : Matrix (Fin n) (Fin n) (FreeAlgebra (WittVector p Kp) (Fin n)) := B_lt.map divFA
  have hB_lt_eq : B_lt = (p : WittVector p Kp) • E_lt := by
    ext a b; simp only [E_lt, Matrix.smul_apply, Matrix.map_apply]
    apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
    apply congrArg MonoidAlgebra.ofCoeff
    refine Finsupp.ext fun w ↦ ?_
    change ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (B_lt a b)).coeff w) =
      ((FreeAlgebra.equivMonoidAlgebraFreeMonoid ((p : WittVector p Kp) • divFA (B_lt a b))).coeff
        w)
    simp only [map_smul, MonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, divFA, AlgEquiv.apply_symm_apply, Finsupp.mapRange_apply]
    have hπw : π ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (B_lt a b)).coeff w) = 0 := by
      rw [← FreeAlgebra.coeff_baseChangeRingHom π (B_lt a b) w, hB_lt_red a b]; simp
    by_cases hw0 : (FreeAlgebra.equivMonoidAlgebraFreeMonoid (B_lt a b)).coeff w = 0
    · simp [hw0, hdivC_zero]
    · simp only [divC, ite_eq_right hw0, dite_eq_left hπw]
      exact Classical.choose_spec (witt_p_dvd_of_constantCoeff_eq_zero p hπw)
  have hE_aug : ∀ a b, E_lt a b ∈ FreeAlgebra.wordGeIdeal (WittVector p Kp) (Fin n) 1 :=
    fun a b w hw ↦ by
      have h0 : (FreeAlgebra.equivMonoidAlgebraFreeMonoid (B_lt a b)).coeff w = 0 := by
        simp only [B_lt, Matrix.map_apply, map_sum, MonoidAlgebra.coeff_sum]
        change FunLike.evalAddMonoidHom (FreeMonoid (Fin n) →₀ WittVector p Kp) w _ = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        change (FreeAlgebra.equivMonoidAlgebraFreeMonoid
          (FreeAlgebra.wordProj (WittVector p Kp) (Fin n) d (B a b))).coeff w = 0
        rw [FreeAlgebra.coeff_wordProj]
        split_ifs with hlen
        · exact hB_aug a b w hw
        · rfl
      simp [E_lt, divFA, Finsupp.mapRange_apply, h0, hdivC_zero]
  refine ⟨E_lt, fun r hr ↦ ?_⟩
  have hpow_diff : ∀ a b,
      ((factorMat factors_W - 1) ^ r - (p : WittVector p Kp) ^ r • (E_lt ^ r)) a b ∈
        FreeAlgebra.wordGeIdeal (WittVector p Kp) (Fin n) (k + 1) :=
    fun a b ↦ by
      have heq : factorMat factors_W - 1 = (p : WittVector p Kp) • E_lt + B_ge := by
        change B = (p : WittVector p Kp) • E_lt + (B - B_lt); rw [← hB_lt_eq]; abel
      rw [heq]
      exact FreeAlgebra.wordGeIdeal_antitone (by omega)
        (pow_add_smul_sub_mem hk (p : WittVector p Kp) E_lt B_ge hE_aug hB_ge_mem r (by omega) a b)
  have hsub0 : FreeAlgebra.wordProj (WittVector p Kp) (Fin n) k
      (Matrix.trace ((factorMat factors_W - 1) ^ r - (p : WittVector p Kp) ^ r • (E_lt ^ r))) =
      0 := by
    change FreeAlgebra.wordProj (WittVector p Kp) (Fin n) k
      (∑ i, ((factorMat factors_W - 1) ^ r - (p : WittVector p Kp) ^ r • (E_lt ^ r)) i i) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ FreeAlgebra.wordProj_eq_zero_of_mem_wordGeIdeal
      (Nat.lt_succ_self k) (hpow_diff i i)
  rw [Matrix.trace_sub, map_sub, sub_eq_zero] at hsub0
  simpa [Matrix.trace_smul, map_smul] using hsub0

private lemma wittFractionDescent {Kp : Type*} [Field Kp] (p : ℕ) [hp : Fact p.Prime]
    [CharP Kp p] {n k : ℕ} (hk : 1 ≤ k)
    (factors_W : List ((Fin n → WittVector p Kp) ×
      (Fin n → FreeAlgebra (WittVector p Kp) (Fin n))))
    (hfactors_W : ∀ qw ∈ factors_W,
      (∀ j, FreeAlgebra.algebraMapInv (qw.2 j) = 0) ∧
      qw.2 ⬝ᵥ (algebraMap (WittVector p Kp) (FreeAlgebra (WittVector p Kp) (Fin n)) ∘ qw.1) = 0)
    (M_Kp : Matrix (Fin n) (Fin n) (FreeAlgebra Kp (Fin n)))
    (hMW_red : (factorMat factors_W).map
        (FreeAlgebra.baseChangeRingHom WittVector.constantCoeff) = M_Kp)
    (E_lt : Matrix (Fin n) (Fin n) (FreeAlgebra (WittVector p Kp) (Fin n)))
    (hpow_tr : ∀ r : ℕ, 2 ≤ r →
      FreeAlgebra.wordProj (WittVector p Kp) (Fin n) k
          (Matrix.trace ((factorMat factors_W - 1) ^ r)) =
        (p : WittVector p Kp) ^ r •
          FreeAlgebra.wordProj (WittVector p Kp) (Fin n) k (Matrix.trace (E_lt ^ r))) :
    FreeAlgebra.wordProj Kp (Fin n) k (Matrix.trace (M_Kp - 1)) ∈
      FreeAlgebra.commutatorSubspace Kp (Fin n) := by
  classical
  let π : WittVector p Kp →+* Kp := WittVector.constantCoeff
  let M_W := factorMat factors_W
  let ι_WF : WittVector p Kp →+* FractionRing (WittVector p Kp) :=
    algebraMap (WittVector p Kp) (FractionRing (WittVector p Kp))
  have : CharZero (WittVector p Kp) := witt_charZero p
  have : CharZero (FractionRing (WittVector p Kp)) :=
    charZero_of_injective_ringHom (IsFractionRing.injective (WittVector p Kp) _)
  let factors_F :=
    factors_W.map fun q ↦ (ι_WF ∘ q.1, FreeAlgebra.baseChangeRingHom ι_WF ∘ q.2)
  have hfactors_F := baseChange_factors_spec ι_WF factors_W hfactors_W
  let M_F := factorMat factors_F
  have hMF_eq : M_W.map (FreeAlgebra.baseChangeRingHom ι_WF) = M_F := factorMat_map ι_WF factors_W
  have hlog := charZero_truncated_log_trace_mem factors_F hfactors_F k
  -- Step 1: Factor each denominator `r ∈ [2, k]` as `p ^ fac_r r * m_r r` with `p ∤ m_r r`.
  let fac_r (r : ℕ) := r.factorization p
  let m_r (r : ℕ) := r / p ^ fac_r r
  have hfac_spec : ∀ r : ℕ, 1 ≤ r →
      r = p ^ fac_r r * m_r r ∧ ¬ p ∣ m_r r ∧ p ^ fac_r r ≤ r := fun r hr ↦
    ⟨(Nat.ordProj_mul_ordCompl_eq_self r p).symm,
     Nat.not_dvd_ordCompl hp.out (by omega),
     Nat.ordProj_le p (by omega)⟩
  have ha_le : ∀ r : ℕ, 2 ≤ r → fac_r r + 1 ≤ r := fun r hr ↦
    le_trans (Nat.lt_pow_self hp.out.one_lt) (hfac_spec r (by omega)).2.2
  let M_denom : ℕ := ∏ r ∈ Finset.Icc 2 k, m_r r
  have hM_nd : ¬ p ∣ M_denom :=
    Prime.not_dvd_finsetProd (Nat.Prime.prime hp.out) fun r hr ↦
      (hfac_spec r (by have := (Finset.mem_Icc.mp hr).1; omega)).2.1
  let q_r (r : ℕ) : ℕ := ∏ s ∈ (Finset.Icc 2 k).erase r, m_r s
  have hmq : ∀ r ∈ Finset.Icc 2 k, m_r r * q_r r = M_denom := fun r hr ↦
    Finset.mul_prod_erase (Finset.Icc 2 k) m_r hr
  -- Step 2: Clear prime-to-`p` denominators in the Witt-ring truncated logarithm sum.
  let u_W : FreeAlgebra (WittVector p Kp) (Fin n) :=
    ∑ r ∈ Finset.Icc 2 k,
      ((-1 : WittVector p Kp) ^ (r - 1) * (q_r r : WittVector p Kp) *
        (p : WittVector p Kp) ^ (r - fac_r r - 1)) •
        FreeAlgebra.wordProj (WittVector p Kp) (Fin n) k (Matrix.trace (E_lt ^ r))
  have hlog_scaled := Submodule.smul_mem
    (FreeAlgebra.commutatorSubspace (FractionRing (WittVector p Kp)) (Fin n))
    (M_denom : FractionRing (WittVector p Kp)) hlog
  have hcomb_F : FreeAlgebra.baseChangeRingHom ι_WF
      ((M_denom : WittVector p Kp) •
          FreeAlgebra.wordProj (WittVector p Kp) (Fin n) k (Matrix.trace (M_W - 1)) +
        (p : WittVector p Kp) • u_W) =
      (M_denom : FractionRing (WittVector p Kp)) •
        FreeAlgebra.wordProj (FractionRing (WittVector p Kp)) (Fin n) k (Matrix.trace
          (∑ r ∈ Finset.Icc 1 k,
            (((-1 : FractionRing (WittVector p Kp)) ^ (r - 1) *
              (r : FractionRing (WittVector p Kp))⁻¹) • ((M_F - 1) ^ r)))) := by
    have hM_tr_F : ∀ s : ℕ,
        FreeAlgebra.wordProj (FractionRing (WittVector p Kp)) (Fin n) k
          (Matrix.trace ((M_F - 1) ^ s)) =
          FreeAlgebra.baseChangeRingHom ι_WF
            (FreeAlgebra.wordProj (WittVector p Kp) (Fin n) k (Matrix.trace ((M_W - 1) ^ s))) :=
      fun s ↦ by
        rw [← FreeAlgebra.wordProj_baseChangeRingHom]
        congr 1; simp only [Matrix.trace, Matrix.diag_apply, map_sum]; congr 1; ext i
        have hpow_map : ((M_W - 1) ^ s).map (FreeAlgebra.baseChangeRingHom ι_WF) =
            (M_F - 1) ^ s := by
          let f := FreeAlgebra.baseChangeRingHom (X := Fin n) ι_WF
          change f.mapMatrix ((M_W - 1) ^ s) = _
          rw [map_pow, map_sub, map_one]
          change (M_W.map (FreeAlgebra.baseChangeRingHom ι_WF) - 1) ^ s = _
          rw [hMF_eq]
        rw [← hpow_map, Matrix.map_apply]
    have hM_tr_F1 := hM_tr_F 1
    rw [pow_one, pow_one] at hM_tr_F1
    have hIcc : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
      ext r; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, pow_zero, Nat.cast_one, inv_one, mul_one, one_smul, pow_one,
      Matrix.trace_add, Matrix.trace_sum, map_add, map_sum, smul_add, Finset.smul_sum]
    rw [FreeAlgebra.baseChangeRingHom_smul, FreeAlgebra.baseChangeRingHom_smul, map_natCast,
      hM_tr_F1]
    congr 1
    simp only [u_W, map_sum, Finset.smul_sum, FreeAlgebra.baseChangeRingHom_smul, map_mul,
      map_neg, map_one, map_pow, map_natCast]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    obtain ⟨hr_eq, hm_nd, _⟩ := hfac_spec r (by omega)
    have ha_le_r := ha_le r hr2
    have hm0 : (m_r r : FractionRing (WittVector p Kp)) ≠ 0 := by
      rw [Nat.cast_ne_zero]; intro hm0; exact hm_nd (hm0 ▸ dvd_zero _)
    have hp0 : (p : FractionRing (WittVector p Kp)) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hr_cast : (r : FractionRing (WittVector p Kp)) =
        (p : FractionRing (WittVector p Kp)) ^ (fac_r r) *
          (m_r r : FractionRing (WittVector p Kp)) := by exact_mod_cast hr_eq
    have hmq_cast : (m_r r : FractionRing (WittVector p Kp)) *
        (q_r r : FractionRing (WittVector p Kp)) =
        (M_denom : FractionRing (WittVector p Kp)) := by exact_mod_cast hmq r hr
    have hpow_p : (p : FractionRing (WittVector p Kp)) ^ r =
        (p : FractionRing (WittVector p Kp)) ^ (fac_r r) *
          ((p : FractionRing (WittVector p Kp)) *
            (p : FractionRing (WittVector p Kp)) ^ (r - fac_r r - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hscalar : (p : FractionRing (WittVector p Kp)) *
          ((-1 : FractionRing (WittVector p Kp)) ^ (r - 1) *
            (q_r r : FractionRing (WittVector p Kp)) *
            (p : FractionRing (WittVector p Kp)) ^ (r - fac_r r - 1)) =
        (M_denom : FractionRing (WittVector p Kp)) *
          ((-1 : FractionRing (WittVector p Kp)) ^ (r - 1) *
            (r : FractionRing (WittVector p Kp))⁻¹) *
          (p : FractionRing (WittVector p Kp)) ^ r := by
      rw [← hmq_cast, hr_cast, hpow_p]
      field_simp
    rw [Matrix.trace_smul, map_smul, hM_tr_F r, hpow_tr r hr2,
      FreeAlgebra.baseChangeRingHom_smul, map_pow, map_natCast,
      ← mul_smul, ← mul_smul, ← mul_smul, hscalar]
  rw [← hcomb_F] at hlog_scaled
  have hmem_W := FreeAlgebra.mem_commutatorSubspace_of_baseChangeRingHom
    (IsFractionRing.injective (WittVector p Kp) _) hlog_scaled
  have hmem_Kp := FreeAlgebra.baseChangeRingHom_mem_commutatorSubspace π hmem_W
  have hπ_p : π (p : WittVector p Kp) = 0 := by rw [map_natCast, CharP.cast_eq_zero Kp p]
  rw [map_add, FreeAlgebra.baseChangeRingHom_smul, FreeAlgebra.baseChangeRingHom_smul, hπ_p,
    zero_smul, add_zero, map_natCast, ← FreeAlgebra.wordProj_baseChangeRingHom] at hmem_Kp
  have hred_sub : FreeAlgebra.baseChangeRingHom π (Matrix.trace (M_W - 1)) =
      Matrix.trace (M_Kp - 1) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, map_sum, map_sub,
      Matrix.one_apply_eq, map_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hMW_red, Matrix.map_apply]
  rw [hred_sub] at hmem_Kp
  have hMd_ne : (M_denom : Kp) ≠ 0 := by rwa [Ne, CharP.cast_eq_zero_iff Kp p]
  have hmem_Kp' := Submodule.smul_mem (FreeAlgebra.commutatorSubspace Kp (Fin n))
    (M_denom : Kp)⁻¹ hmem_Kp
  rwa [smul_smul, inv_mul_cancel₀ hMd_ne, one_smul] at hmem_Kp'

private lemma charP_trace_mem_of_factors {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {n : ℕ}
    (factors : List ((Fin n → K) × (Fin n → FreeAlgebra K (Fin n))))
    (hfactors : ∀ q ∈ factors,
      (∀ j, FreeAlgebra.algebraMapInv (q.2 j) = 0) ∧
      q.2 ⬝ᵥ (algebraMap K (FreeAlgebra K (Fin n)) ∘ q.1) = 0)
    {k : ℕ} (hk : 1 ≤ k)
    (hvan : ∀ d < k, ∀ a b : Fin n,
      FreeAlgebra.wordProj K (Fin n) d ((factorMat factors - 1) a b) = 0) :
    FreeAlgebra.wordProj K (Fin n) k (Matrix.trace (factorMat factors - 1)) ∈
      FreeAlgebra.commutatorSubspace K (Fin n) := by
  classical
  let Kp := PerfectClosure K p
  let σ₀ : K →+* Kp := PerfectClosure.of K p
  let factors_Kp := factors.map fun q ↦ (σ₀ ∘ q.1, FreeAlgebra.baseChangeRingHom σ₀ ∘ q.2)
  have hfactors_Kp := baseChange_factors_spec σ₀ factors hfactors
  obtain ⟨factors_W, hfactors_W, hMW_red⟩ :=
    exists_lift_factors_to_witt p factors_Kp hfactors_Kp
  let M_K := factorMat factors
  let M_Kp := factorMat factors_Kp
  have hMK_red : M_K.map (FreeAlgebra.baseChangeRingHom σ₀) = M_Kp := factorMat_map σ₀ factors
  have hvan_Kp : ∀ d < k, ∀ a b : Fin n,
      FreeAlgebra.wordProj Kp (Fin n) d ((M_Kp - 1) a b) = 0 := fun d hd a b ↦ by
    have hsub : (M_Kp - 1) a b = FreeAlgebra.baseChangeRingHom σ₀ ((M_K - 1) a b) := by
      rw [← hMK_red, Matrix.sub_apply, Matrix.sub_apply, Matrix.map_apply, map_sub]
      by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
    rw [hsub, FreeAlgebra.wordProj_baseChangeRingHom, hvan d hd a b, map_zero]
  obtain ⟨E_lt, hpow_tr⟩ :=
    wittFactorsSplit p hk factors_W hfactors_W M_Kp hMW_red hvan_Kp
  have hmem_Kp := wittFractionDescent p hk factors_W hfactors_W M_Kp hMW_red E_lt hpow_tr
  have hsub_K : FreeAlgebra.wordProj Kp (Fin n) k (Matrix.trace (M_Kp - 1)) =
      FreeAlgebra.baseChangeRingHom σ₀
        (FreeAlgebra.wordProj K (Fin n) k (Matrix.trace (M_K - 1))) := by
    rw [← FreeAlgebra.wordProj_baseChangeRingHom]
    congr 1; simp only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, map_sum, map_sub,
      Matrix.one_apply_eq, map_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hMK_red, Matrix.map_apply]
  rw [hsub_K] at hmem_Kp
  exact FreeAlgebra.mem_commutatorSubspace_of_baseChangeRingHom (RingHom.injective σ₀) hmem_Kp

end CharPTrace

/-! ### 3. Bryant--Drensky Trace Condition -/

namespace FreeLieAlgebra

/-- **Bryant--Drensky trace condition**: for any field `K`, any `n : ℕ`, any `k ≥ 1`, and any
`φ ∈ FreeLieAlgebra.TAut K (Fin n) ∩ LieEquiv.IAut K (FreeLieAlgebra K (Fin n)) k`, the left Fox
trace of the degree-`(k + 1)` leading perturbation of `φ` lies in
`FreeAlgebra.commutatorSubspace K (Fin n)`. -/
theorem sum_leftFoxDeriv_mem_commutatorSubspace_of_mem_TAut_inter_IAut
    {K : Type*} [Field K] {n k : ℕ} (hk : 1 ≤ k)
    {φ : FreeLieAlgebra K (Fin n) ≃ₗ⁅K⁆ FreeLieAlgebra K (Fin n)}
    (hTame : φ ∈ TAut K (Fin n))
    (hIAut : φ ∈ LieEquiv.IAut K (FreeLieAlgebra K (Fin n)) k) :
    ∑ i : Fin n, FreeAlgebra.leftFoxDeriv K i
        (toFreeAlgebra K (Fin n)
          (DirectSum.decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule K (Fin n))
            (φ (of K i) - of K i) (k + 1) : FreeLieAlgebra K (Fin n))) ∈
      FreeAlgebra.commutatorSubspace K (Fin n) := by
  have hIAut_1 : φ ∈ LieEquiv.IAut K (FreeLieAlgebra K (Fin n)) 1 :=
    LieEquiv.IAut_antitone hk hIAut
  obtain ⟨factors, hfactors, hJ⟩ :=
    exists_jacobian_eq_prod_rankOne_of_mem_TAut_inter_IAut_one hTame hIAut_1
  let M : Matrix (Fin n) (Fin n) (FreeAlgebra K (Fin n)) := factorMat factors
  have hM_sub : ∀ a b : Fin n,
      (M - 1) a b =
        FreeAlgebra.leftFoxDeriv K b (toFreeAlgebra K (Fin n) (φ (of K a) - of K a)) :=
    fun a b ↦ by
      have hMa : M a b = FreeAlgebra.leftFoxDeriv K b (toFreeAlgebra K (Fin n) (φ (of K a))) := by
        have hent := congrArg (fun X : Matrix (Fin n) (Fin n) (FreeAlgebra K (Fin n)) ↦ X a b) hJ
        rw [FreeAlgebra.jacobian_apply, toFreeAlgebraAlgHom_ι] at hent
        exact hent.symm
      rw [Matrix.sub_apply, hMa, map_sub, map_sub, Matrix.one_apply, toFreeAlgebra_of,
        FreeAlgebra.leftFoxDeriv_ι]
      by_cases hab : a = b <;> simp [hab, eq_comm]
  have hvan : ∀ d < k, ∀ a b : Fin n, FreeAlgebra.wordProj K (Fin n) d ((M - 1) a b) = 0 := by
    intro d hd a b
    rw [hM_sub a b, FreeAlgebra.wordProj_leftFoxDeriv]
    have htail : φ (of K a) - of K a ∈ tailSubmodule K (Fin n) k :=
      (mem_IAut_iff_of.mp hIAut) a
    rw [FreeAlgebra.wordProj_eq_zero_of_mem_wordGeIdeal (by omega)
      (toFreeAlgebra_mem_wordGeIdeal htail), map_zero]
  have hsum_eq : FreeAlgebra.wordProj K (Fin n) k (Matrix.trace (M - 1)) =
      ∑ i : Fin n, FreeAlgebra.leftFoxDeriv K i
        (toFreeAlgebra K (Fin n)
          (DirectSum.decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule K (Fin n))
            (φ (of K i) - of K i) (k + 1) : FreeLieAlgebra K (Fin n))) := by
    change FreeAlgebra.wordProj K (Fin n) k (∑ i, (M - 1) i i) = _
    rw [map_sum (FreeAlgebra.wordProj K (Fin n) k)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hM_sub i i, FreeAlgebra.wordProj_leftFoxDeriv, wordProj_toFreeAlgebra]
  rw [← hsum_eq]
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hp_prime | rfl
  · have : Fact p.Prime := ⟨hp_prime⟩
    exact charP_trace_mem_of_factors p factors hfactors hk hvan
  · have : CharZero K := CharP.charP_to_charZero K
    exact charZero_trace_mem_of_factors factors hfactors hk hvan

end FreeLieAlgebra

end
