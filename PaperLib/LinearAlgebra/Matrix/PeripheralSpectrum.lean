/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import Mathlib.Analysis.Complex.Basic
import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Frobenius-Block Spectral Decomposition and Peripheral Spectrum

Block-triangular characteristic polynomial factorization on exit-closed index subsets, reduction of
nonzero complex eigenvalues of finite nonnegative real matrices to irreducible communicating-class
principal submatrices, attainment of positive Perron roots on basic communicating classes, and the
Perron–Frobenius root-of-unity theorem for peripheral eigenvalues, proved under standard Lean
axioms:

* **Block-triangular spectral reduction**: `Matrix.charpoly_map_ofReal_eq_mul_of_closed` and
  `Matrix.mem_spectrum_of_closed_subset` factor the complex characteristic polynomial across any
  exit-closed subset `S ⊆ ι` (`A a b = 0` for `a ∈ S, b ∉ S`).
* **Communicating-class and basic-class realization**:
  `Matrix.exists_communicatingClass_mem_spectrum_of_ne_zero` locates every nonzero complex
  eigenvalue of a nonnegative matrix `A` in the spectrum of a communicating-class principal
  submatrix, and `Matrix.exists_isBasicClass_mem_spectrum_of_perronRoot_pos` realizes a positive
  Perron root and a peripheral eigenvalue of modulus `perronRoot A` on a basic class.
* **Peripheral eigenvalues as roots of unity**:
  `Matrix.is_root_of_unity_of_isIrreducible_perronRoot_one`,
  `Matrix.is_root_of_unity_of_nonneg_perronRoot_one`, and
  `Matrix.is_root_of_unity_div_perronRoot_of_nonneg` show that every eigenvalue `μ` with
  `‖μ‖ = perronRoot A > 0` satisfies `(μ / perronRoot A) ^ N = 1` for some `N ≥ 1`.
* **Cyclic Perron–Frobenius peripheral eigenvalue theorem (Minc 1988, Theorem 4.3.2)**:
  `PaperLib.Matrix.pow_matrixPeriod_eq_one_of_isIrreducible_perronRoot_one`,
  `PaperLib.Matrix.div_perronRoot_pow_matrixPeriod_eq_one_of_isIrreducible`,
  `PaperLib.Matrix.pow_matrixPeriod_eq_perronRoot_pow_of_isIrreducible`,
  `PaperLib.Matrix.exists_root_of_unity_mul_perronRoot_of_isIrreducible`,
  `PaperLib.Matrix.cyclic_perron_frobenius_peripheral_eigenvalue`, and
  `PaperLib.Matrix.cyclic_perron_frobenius_peripheral_eigenvalue_mulVec` sharpen the root-of-unity
  exponent to the exact matrix period (index of imprimitivity) `Matrix.matrixPeriod A`.
* **Sharpness counterexamples**: `Matrix.exists_nonneg_perronRoot_one_interior_eigenvalue`,
  plus private `Fin 2` cyclic and `Fin 3` reducible-eigenvector sharpness witnesses.

## Main results

* `Matrix.charpoly_map_ofReal_eq_mul_of_closed`, `Matrix.mem_spectrum_of_closed_subset`.
* `Matrix.exists_communicatingClass_mem_spectrum_of_ne_zero`,
  `Matrix.exists_isBasicClass_mem_spectrum_of_perronRoot_pos`.
* `Matrix.is_root_of_unity_of_isIrreducible_perronRoot_one`,
  `Matrix.is_root_of_unity_of_nonneg_perronRoot_one`,
  `Matrix.is_root_of_unity_div_perronRoot_of_nonneg`.
* `Matrix.exists_nonneg_perronRoot_one_interior_eigenvalue`.
* `PaperLib.Matrix.isIrreducible_smul_of_pos`, `PaperLib.Matrix.statePeriod_smul_of_pos`,
  `PaperLib.Matrix.matrixPeriod_smul_of_pos`.
* `PaperLib.Matrix.pow_matrixPeriod_eq_one_of_isIrreducible_perronRoot_one`,
  `PaperLib.Matrix.div_perronRoot_pow_matrixPeriod_eq_one_of_isIrreducible`,
  `PaperLib.Matrix.pow_matrixPeriod_eq_perronRoot_pow_of_isIrreducible`,
  `PaperLib.Matrix.exists_root_of_unity_mul_perronRoot_of_isIrreducible`,
  `PaperLib.Matrix.cyclic_perron_frobenius_peripheral_eigenvalue`,
  `PaperLib.Matrix.cyclic_perron_frobenius_peripheral_eigenvalue_mulVec`.

## References

* Henryk Minc, *Nonnegative Matrices*, Wiley-Interscience, New York, 1988, Section 4.3,
  Theorem 4.3.2, ISBN `978-0-471-83966-8`.
* Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2013, Chapter 8, DOI `10.1017/cbo9781139020411`, ISBN `978-0-521-83940-2`.
* Eugene Seneta, *Non-negative Matrices and Markov Chains*, rev. ed., Springer, 2006.
* Abraham Berman and Robert J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*,
  SIAM, 1994, DOI `10.1137/1.9781611971262`, ISBN `978-0-89871-321-3`.
* Oscar Peralta, *Rational arrival processes with strictly positive densities need not be
  Markovian*, arXiv:2603.28047 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Matrix Topology ENNReal
open Filter

private theorem map_ofReal_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

/-! ### 1. Block-triangular reduction on exit-closed subsets -/

/-- If `S ⊆ ι` has no outgoing edges (`A a b = 0` for `a ∈ S, b ∉ S`), then the complex
characteristic polynomial of `A` factors as the product of the characteristic polynomials of the
principal submatrices on `S` and `Sᶜ`. -/
theorem charpoly_map_ofReal_eq_mul_of_closed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (S : Set ι)
    [Fintype S] [Fintype (↥Sᶜ)] [DecidableEq S] [DecidableEq (↥Sᶜ)]
    (hclosed : ∀ a ∈ S, ∀ b, b ∉ S → A a b = 0) :
    (A.map Complex.ofReal).charpoly =
      ((submatrixClass A S).map Complex.ofReal).charpoly *
        ((submatrixClass A Sᶜ).map Complex.ofReal).charpoly := by
  classical
  let e : (↥S ⊕ ↥Sᶜ) ≃ ι := Equiv.Set.sumCompl S
  have hblocks :
      reindex e.symm e.symm (A.map Complex.ofReal) =
        fromBlocks
          ((submatrixClass A S).map Complex.ofReal) 0
          ((A.map Complex.ofReal).submatrix Subtype.val Subtype.val)
          ((submatrixClass A Sᶜ).map Complex.ofReal) := by
    ext i j
    rcases i with a | a <;> rcases j with b | b
    · simp [e, Equiv.Set.sumCompl_apply_inl]
    · simp only [reindex_apply, submatrix_apply, Equiv.symm_symm,
        fromBlocks_apply₁₂, map_apply, e, Equiv.Set.sumCompl_apply_inl,
        Equiv.Set.sumCompl_apply_inr]
      rw [hclosed a.val a.property b.val b.property, Complex.ofReal_zero]
      rfl
    · simp [e, Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr]
    · simp [e, Equiv.Set.sumCompl_apply_inr]
  have hchar := charpoly_reindex e.symm (A.map Complex.ofReal)
  rw [hblocks, charpoly_fromBlocks_zero₁₂] at hchar
  exact hchar.symm

/-- Every complex eigenvalue of `submatrixClass A S` on an exit-closed subset `S` is a complex
eigenvalue of `A`. -/
theorem mem_spectrum_of_closed_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (S : Set ι) [Fintype S] [DecidableEq S]
    (hclosed : ∀ a ∈ S, ∀ b, b ∉ S → A a b = 0) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((submatrixClass A S).map Complex.ofReal)) :
    μ ∈ spectrum ℂ (A.map Complex.ofReal) := by
  classical
  rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot] at hμ ⊢
  rw [charpoly_map_ofReal_eq_mul_of_closed A S hclosed, Polynomial.eval_mul, hμ, zero_mul]

private theorem pow_apply_eq_zero_of_closed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (S : Set ι) (hclosed : ∀ a ∈ S, ∀ b, b ∉ S → A a b = 0)
    (m : ℕ) {a b : ι} (ha : a ∈ S) (hb : b ∉ S) : (A ^ m) a b = 0 := by
  induction m generalizing a b with
  | zero =>
    have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
    simp [one_apply_ne hne]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hz : z ∈ S
    · rw [ih hz hb, mul_zero]
    · rw [hclosed a ha z hz, zero_mul]

private theorem pow_submatrixClass_eq_of_closed_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (S : Set ι) [Fintype S] [DecidableEq S]
    (hclosed : ∀ a ∈ S, ∀ b, b ∉ S → A a b = 0) (m : ℕ) (x y : S) :
    ((submatrixClass A S) ^ m) x y = (A ^ m) x.val y.val := by
  induction m generalizing x y with
  | zero =>
    by_cases h : x = y
    · subst h; simp
    · have hne : x.val ≠ y.val := fun h1 ↦ h (Subtype.ext h1)
      simp [h, hne]
  | succ m ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    have hmap :
        ∑ z : S, ((submatrixClass A S) ^ m) x z * submatrixClass A S z y =
          ∑ z ∈ (Finset.univ : Finset S).map ⟨Subtype.val, Subtype.coe_injective⟩,
            (A ^ m) x.val z * A z y.val := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [ih x z, submatrixClass_apply]; rfl
    rw [hmap]
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
    have hzS : z ∉ S := fun hzS ↦ hz (Finset.mem_map.mpr ⟨⟨z, hzS⟩, Finset.mem_univ _, rfl⟩)
    rw [pow_apply_eq_zero_of_closed A S hclosed m x.property hzS, zero_mul]

private theorem pow_submatrixClass_eq_of_closed_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (S : Set ι) [Fintype (↥Sᶜ)] [DecidableEq (↥Sᶜ)]
    (hclosed : ∀ a ∈ S, ∀ b, b ∉ S → A a b = 0) (m : ℕ) (x y : ↥Sᶜ) :
    ((submatrixClass A Sᶜ) ^ m) x y = (A ^ m) x.val y.val := by
  induction m generalizing x y with
  | zero =>
    by_cases h : x = y
    · subst h; simp
    · have hne : x.val ≠ y.val := fun h1 ↦ h (Subtype.ext h1)
      simp [h, hne]
  | succ m ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    have hmap :
        ∑ z : ↥Sᶜ, submatrixClass A Sᶜ x z * ((submatrixClass A Sᶜ) ^ m) z y =
          ∑ z ∈ (Finset.univ : Finset (↥Sᶜ)).map ⟨Subtype.val, Subtype.coe_injective⟩,
            A x.val z * (A ^ m) z y.val := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [ih z y, submatrixClass_apply]; rfl
    rw [hmap]
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
    have hzS : z ∈ S := by
      by_contra hzc
      exact hz (Finset.mem_map.mpr ⟨⟨z, hzc⟩, Finset.mem_univ _, rfl⟩)
    rw [pow_apply_eq_zero_of_closed A S hclosed m hzS y.property, mul_zero]

private theorem isCommunicatingClass_image_of_closed_left {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (S : Set ι) [Fintype S] [DecidableEq S]
    (hclosed : ∀ a ∈ S, ∀ b, b ∉ S → A a b = 0)
    {J' : Set S} (hJ' : IsCommunicatingClass (submatrixClass A S) J') :
    IsCommunicatingClass A (Subtype.val '' J') := by
  have hacc : ∀ x y : S, HasAccess (submatrixClass A S) x y ↔ HasAccess A x.val y.val :=
      fun x y ↦ by
    simp only [hasAccess_def, pow_submatrixClass_eq_of_closed_left A S hclosed]
  have hcomm : ∀ x y : S, Communicates (submatrixClass A S) x y ↔
      Communicates A x.val y.val := fun x y ↦ by
    simp only [communicates_def, hacc]
  refine ⟨hJ'.1.image Subtype.val, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hcomm x y).mp (hJ'.2.1 x hx y hy)
  · rintro _ ⟨x, hx, rfl⟩ k hk hxk
    by_cases hkS : k ∈ S
    · have hkJ' : (⟨k, hkS⟩ : S) ∉ J' := fun hmem ↦ hk ⟨⟨k, hkS⟩, hmem, rfl⟩
      exact hJ'.2.2 x hx ⟨k, hkS⟩ hkJ' ((hcomm x ⟨k, hkS⟩).mpr hxk)
    · obtain ⟨m, _, hm⟩ := hxk.1
      have h0 : (A ^ m) x.val k = 0 := pow_apply_eq_zero_of_closed A S hclosed m x.property hkS
      linarith

private theorem isCommunicatingClass_image_of_closed_right {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (S : Set ι) [Fintype (↥Sᶜ)] [DecidableEq (↥Sᶜ)]
    (hclosed : ∀ a ∈ S, ∀ b, b ∉ S → A a b = 0)
    {J' : Set (↥Sᶜ)} (hJ' : IsCommunicatingClass (submatrixClass A Sᶜ) J') :
    IsCommunicatingClass A (Subtype.val '' J') := by
  have hacc : ∀ x y : ↥Sᶜ, HasAccess (submatrixClass A Sᶜ) x y ↔
      HasAccess A x.val y.val := fun x y ↦ by
    simp only [hasAccess_def, pow_submatrixClass_eq_of_closed_right A S hclosed]
  have hcomm : ∀ x y : ↥Sᶜ, Communicates (submatrixClass A Sᶜ) x y ↔
      Communicates A x.val y.val := fun x y ↦ by
    simp only [communicates_def, hacc]
  refine ⟨hJ'.1.image Subtype.val, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hcomm x y).mp (hJ'.2.1 x hx y hy)
  · rintro _ ⟨x, hx, rfl⟩ k hk hxk
    by_cases hkS : k ∈ S
    · obtain ⟨m, _, hm⟩ := hxk.2
      have h0 : (A ^ m) k x.val = 0 := pow_apply_eq_zero_of_closed A S hclosed m hkS x.property
      linarith
    · have hkJ' : (⟨k, hkS⟩ : ↥Sᶜ) ∉ J' := fun hmem ↦ hk ⟨⟨k, hkS⟩, hmem, rfl⟩
      exact hJ'.2.2 x hx ⟨k, hkS⟩ hkJ' ((hcomm x ⟨k, hkS⟩).mpr hxk)

private theorem spectrum_submatrixClass_image_eq {ι κ : Type*}
    (A : Matrix ι ι ℝ) (f : κ → ι) (hf : Function.Injective f) (J' : Set κ)
    [Fintype J'] [DecidableEq J'] [Fintype (↥(f '' J'))] [DecidableEq (↥(f '' J'))] :
    spectrum ℂ ((submatrixClass A (f '' J')).map Complex.ofReal) =
      spectrum ℂ ((submatrixClass (A.submatrix f f) J').map Complex.ofReal) := by
  let e : J' ≃ ↥(f '' J') :=
    { toFun := fun x ↦ ⟨f x.val, ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y ↦ ⟨Classical.choose y.property, (Classical.choose_spec y.property).1⟩
      left_inv := fun x ↦ Subtype.ext <| hf <| by
        simpa using (Classical.choose_spec (⟨x.val, x.property, rfl⟩ : f x.val ∈ f '' J')).2
      right_inv := fun y ↦ Subtype.ext <| (Classical.choose_spec y.property).2 }
  have hmat :
      reindex e.symm e.symm ((submatrixClass A (f '' J')).map Complex.ofReal) =
        (submatrixClass (A.submatrix f f) J').map Complex.ofReal := by
    ext x y
    simp [e]
  have hchar :
      ((submatrixClass A (f '' J')).map Complex.ofReal).charpoly =
        ((submatrixClass (A.submatrix f f) J').map Complex.ofReal).charpoly := by
    rw [← hmat, charpoly_reindex]
  ext μ
  simp only [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hchar]

/-! ### 2. Frobenius-block reduction for nonzero eigenvalues and basic classes -/

private theorem exists_nontrivial_closed_subset_of_not_isIrreducible
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hnotIrr : ¬ A.IsIrreducible)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hμ0 : μ ≠ 0) :
    ∃ S : Set ι, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ a ∈ S, ∀ b, b ∉ S → A a b = 0 := by
  have hnot : ¬ ∀ i j : ι, HasAccess A i j := by
    rwa [← isIrreducible_iff_forall_hasAccess hA]
  push Not at hnot
  obtain ⟨i₀, j₀, hno⟩ := hnot
  by_cases hrow : ∃ k : ι, 0 < A i₀ k
  · obtain ⟨k, hk⟩ := hrow
    refine ⟨{x : ι | HasAccess A i₀ x}, ⟨k, hasAccess_of_pos hk⟩,
      ⟨j₀, hno⟩, fun a ha b hb ↦ ?_⟩
    by_contra hab
    have hpos : 0 < A a b := lt_of_le_of_ne (hA a b) (Ne.symm hab)
    exact hb (ha.trans hA (hasAccess_of_pos hpos))
  · push Not at hrow
    have hrow0 : ∀ k : ι, A i₀ k = 0 := fun k ↦ le_antisymm (hrow k) (hA i₀ k)
    rcases Nat.lt_or_ge (Fintype.card ι) 2 with hn2 | hn2
    · have h1 : Fintype.card ι = 1 := by
        have hpos : 0 < Fintype.card ι := Fintype.card_pos
        omega
      rw [Fintype.card_eq_one_iff_nonempty_unique] at h1
      obtain ⟨_⟩ := h1
      have hA0 : A = 0 := by
        ext a b
        rw [Unique.eq_default a, Unique.eq_default i₀] at *
        exact hrow0 b
      have hAmap0 : A.map Complex.ofReal = 0 := by
        ext a b
        simp [hA0]
      rw [mem_spectrum_iff_isRoot_charpoly, hAmap0, charpoly_zero] at hμ
      simp only [Polynomial.IsRoot, Polynomial.eval_X, Fintype.card_unique, pow_one] at hμ
      exact (hμ0 hμ).elim
    · have hcomp_ne : ∃ x : ι, x ≠ i₀ := by
        by_contra hall
        push Not at hall
        have hle : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦
          (hall a).trans (hall b).symm
        omega
      obtain ⟨x, hx⟩ := hcomp_ne
      refine ⟨{i₀}, ⟨i₀, Set.mem_singleton i₀⟩, ⟨x, hx⟩, fun a ha b _ ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp ha]
      exact hrow0 b

private theorem exists_communicatingClass_mem_spectrum_of_ne_zero_aux :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι],
      Fintype.card ι = n →
      ∀ {A : Matrix ι ι ℝ}, (∀ i j, 0 ≤ A i j) →
      ∀ {μ : ℂ}, μ ∈ spectrum ℂ (A.map Complex.ofReal) → μ ≠ 0 →
      ∃ J : Set ι, IsCommunicatingClass A J ∧
        ∀ [Fintype J], μ ∈ spectrum ℂ ((submatrixClass A J).map Complex.ofReal) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ _ hcard A hA μ hμ hμ0
    have hne_ι : Nonempty ι := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      rw [spectrum.mem_iff] at hμ
      apply hμ
      rw [isUnit_iff_isUnit_det, det_isEmpty]
      exact isUnit_one
    by_cases hIrr : A.IsIrreducible
    · refine ⟨Set.univ, ⟨⟨Classical.arbitrary ι, Set.mem_univ _⟩,
        fun i _ j _ ↦ hIrr.communicates i j, fun _ _ _ hk ↦ (hk (Set.mem_univ _)).elim⟩, ?_⟩
      intro _
      let e : ↥(Set.univ : Set ι) ≃ ι := Equiv.Set.univ ι
      have hmat :
          reindex e e ((submatrixClass A Set.univ).map Complex.ofReal) =
            A.map Complex.ofReal := by
        ext i j
        simp [e]
      have hchar :
          ((submatrixClass A Set.univ).map Complex.ofReal).charpoly =
            (A.map Complex.ofReal).charpoly := by
        rw [← hmat, charpoly_reindex]
      rwa [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hchar,
        ← Polynomial.IsRoot, ← mem_spectrum_iff_isRoot_charpoly]
    · obtain ⟨S, ⟨s₀, hs₀⟩, ⟨t₀, ht₀⟩, hclosed⟩ :=
        exists_nontrivial_closed_subset_of_not_isIrreducible hA hIrr hμ hμ0
      classical
      have hcardS : Fintype.card S < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt ht₀
      have hcardSc : Fintype.card (↥Sᶜ) < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (by simpa using hs₀)
      have hsplit := charpoly_map_ofReal_eq_mul_of_closed A S hclosed
      rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hsplit,
        Polynomial.eval_mul, mul_eq_zero] at hμ
      rcases hμ with hS | hSc
      · have hμS : μ ∈ spectrum ℂ ((submatrixClass A S).map Complex.ofReal) := by
          rwa [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot]
        obtain ⟨J', hJ', hmemJ'⟩ := ih (Fintype.card S) hcardS rfl
          (fun a b ↦ hA a.val b.val) hμS hμ0
        refine ⟨Subtype.val '' J', isCommunicatingClass_image_of_closed_left A S hclosed hJ', ?_⟩
        intro _
        rw [spectrum_submatrixClass_image_eq A Subtype.val Subtype.coe_injective J']
        exact hmemJ'
      · have hμSc : μ ∈ spectrum ℂ ((submatrixClass A Sᶜ).map Complex.ofReal) := by
          rwa [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot]
        obtain ⟨J', hJ', hmemJ'⟩ := ih (Fintype.card (↥Sᶜ)) hcardSc rfl
          (fun a b ↦ hA a.val b.val) hμSc hμ0
        refine ⟨Subtype.val '' J', isCommunicatingClass_image_of_closed_right A S hclosed hJ', ?_⟩
        intro _
        rw [spectrum_submatrixClass_image_eq A Subtype.val Subtype.coe_injective J']
        exact hmemJ'

/-- Every nonzero complex eigenvalue of a finite nonnegative real matrix `A` is an eigenvalue of
the principal submatrix on some communicating class `J` of `A`. -/
theorem exists_communicatingClass_mem_spectrum_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hμ0 : μ ≠ 0) :
    ∃ J : Set ι, IsCommunicatingClass A J ∧
      ∀ [Fintype J], μ ∈ spectrum ℂ ((submatrixClass A J).map Complex.ofReal) :=
  exists_communicatingClass_mem_spectrum_of_ne_zero_aux (Fintype.card ι) rfl hA hμ hμ0

private theorem norm_le_perronRoot_of_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) :
    ‖μ‖ ≤ perronRoot A := by
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_trans (le_iSup (fun _ : μ ∈ spectrum ℂ (A.map Complex.ofReal) ↦ (‖μ‖₊ : ℝ≥0∞)) hμ)
      (le_iSup (fun k : ℂ ↦ ⨆ (_ : k ∈ spectrum ℂ (A.map Complex.ofReal)), (‖k‖₊ : ℝ≥0∞)) μ)
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hle
  have hnorm_nn : (‖μ‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖μ‖ := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rwa [hnorm_nn, ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg A)] at hle

private theorem exists_spectrum_norm_eq_perronRoot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hρ : 0 < perronRoot A) :
    ∃ μ ∈ spectrum ℂ (A.map Complex.ofReal), ‖μ‖ = perronRoot A := by
  let Aℂ := A.map Complex.ofReal
  have hchar_ne : Aℂ.charpoly ≠ 0 := (charpoly_monic Aℂ).ne_zero
  have hspec_roots : ∀ μ : ℂ, μ ∈ spectrum ℂ Aℂ ↔ μ ∈ Aℂ.charpoly.roots.toFinset := fun μ ↦ by
    rw [mem_spectrum_iff_isRoot_charpoly, Multiset.mem_toFinset, Polynomial.mem_roots hchar_ne]
  have hne : Aℂ.charpoly.roots.toFinset.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsp_empty : ∀ μ : ℂ, μ ∉ spectrum ℂ Aℂ := fun μ hμ ↦ by
      have hm := (hspec_roots μ).mp hμ
      simp [hemp] at hm
    have hrad0 : spectralRadius ℂ Aℂ = 0 := by
      rw [spectralRadius_eq_of_unital]
      simp [hsp_empty]
    have hρ0 : perronRoot A = 0 := by
      rw [perronRoot_def, hrad0, ENNReal.toReal_zero]
    linarith
  obtain ⟨μ₀, hμ₀_mem, hμ₀_max⟩ :=
    Finset.exists_max_image Aℂ.charpoly.roots.toFinset (fun μ ↦ ‖μ‖) hne
  have hspec₀ : μ₀ ∈ spectrum ℂ Aℂ := (hspec_roots μ₀).mpr hμ₀_mem
  have hle : spectralRadius ℂ Aℂ ≤ (‖μ₀‖₊ : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (hμ₀_max μ ((hspec_roots μ).mp hμ)))
  have hge : (‖μ₀‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ Aℂ := by
    rw [spectralRadius_eq_of_unital]
    exact le_trans (le_iSup (fun _ : μ₀ ∈ spectrum ℂ Aℂ ↦ (‖μ₀‖₊ : ℝ≥0∞)) hspec₀)
      (le_iSup (fun k : ℂ ↦ ⨆ (_ : k ∈ spectrum ℂ Aℂ), (‖k‖₊ : ℝ≥0∞)) μ₀)
  have heq : spectralRadius ℂ Aℂ = (‖μ₀‖₊ : ℝ≥0∞) := le_antisymm hle hge
  refine ⟨μ₀, hspec₀, ?_⟩
  rw [perronRoot_def, heq, ENNReal.coe_toReal]
  rfl

/-- Any finite nonnegative real matrix with strictly positive Perron root admits a basic
communicating class `J` and a peripheral eigenvalue `μ` with `‖μ‖ = perronRoot A` lying in the
spectrum of the principal submatrix `submatrixClass A J`. -/
theorem exists_isBasicClass_mem_spectrum_of_perronRoot_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hρ : 0 < perronRoot A) :
    ∃ J : Set ι, IsBasicClass A J ∧
      ∃ μ ∈ spectrum ℂ (A.map Complex.ofReal),
        ‖μ‖ = perronRoot A ∧
        ∀ [Fintype J], μ ∈ spectrum ℂ ((submatrixClass A J).map Complex.ofReal) := by
  obtain ⟨μ, hμ, hnorm⟩ := exists_spectrum_norm_eq_perronRoot A hρ
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    linarith
  obtain ⟨J, hJ, hmemJ⟩ := exists_communicatingClass_mem_spectrum_of_ne_zero hA hμ hμ0
  refine ⟨J, ⟨hJ, ?_⟩, μ, hμ, hnorm, hmemJ⟩
  intro _
  have hle : perronRoot (submatrixClass A J) ≤ perronRoot A := perronRoot_submatrixClass_le hA J
  have hge : perronRoot A ≤ perronRoot (submatrixClass A J) := by
    rw [← hnorm]
    exact norm_le_perronRoot_of_mem_spectrum (submatrixClass A J) hmemJ
  exact le_antisymm hle hge

/-! ### 3. Peripheral eigenvalues as roots of unity -/

private theorem tendsto_finset_sum_seq {α : Type*} (s : Finset α) {f : α → ℕ → ℂ} {L : α → ℂ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (L a))) :
    Tendsto (fun n ↦ ∑ a ∈ s, f a n) atTop (𝓝 (∑ a ∈ s, L a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem pow_matrixPeriod_eq_one_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : D.IsIrreducible) (hρ : perronRoot D = 1)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (D.map Complex.ofReal)) (hnorm : ‖μ‖ = 1) :
    1 ≤ matrixPeriod D ∧ μ ^ matrixPeriod D = 1 := by
  -- Step 1: Extract a complex eigenvector `w` for `μ` and positive left/right Perron vectors.
  obtain ⟨w, hw0, hDw⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hne : Nonempty ι := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hw0 (funext fun x ↦ IsEmpty.elim hemp x)
  obtain ⟨r, u, v, hr, hu, hv, hDu, hvD, hvu⟩ := exists_left_right_perron_eigenvectors hD
  have hr1 : r = 1 := by
    have := perronRoot_eq_of_isIrreducible_mulVec hD hr.le hu hDu
    linarith
  rw [hr1] at hDu hvD
  -- Step 2: Apply cyclic Perron–Frobenius convergence along steps of size `ϱ = matrixPeriod D`.
  set ϱ := matrixPeriod D
  have hϱ_pos : 1 ≤ ϱ := one_le_matrixPeriod_of_isIrreducible hD
  have hentry : ∀ i j : ι, ∃ L : ℝ,
      Tendsto (fun q : ℕ ↦ (D ^ (q * ϱ)) i j) atTop (𝓝 L) := by
    intro i j
    by_cases hpos : ∃ q₀ : ℕ, 0 < (D ^ (q₀ * ϱ + 0)) i j
    · refine ⟨(ϱ : ℝ) * u i * v j, ?_⟩
      have ht := tendsto_pow_cyclic_of_isIrreducible hD one_pos hu hv hDu hvD hvu i j 0 hpos
      simpa using ht
    · have hnot : ¬ ((0 : ℤ) ≡ (firstPassageTime D i j : ℤ) [ZMOD (ϱ : ℤ)]) := by
        intro hmod
        exact hpos ((exists_pow_cyclic_pos_iff_modEq hD i j 0).mpr hmod)
      refine ⟨0, ?_⟩
      have h0 : ∀ q : ℕ, (D ^ (q * ϱ)) i j = 0 := fun q ↦ by
        simpa using pow_cyclic_eq_zero_of_not_modEq hD i j 0 hnot q
      simp_rw [h0]
      exact tendsto_const_nhds
  choose L hL using hentry
  -- Step 3: Pass to the limit on a nonzero coordinate `w i₀ ≠ 0` to deduce `μ ^ ϱ = 1`.
  have hpow_eig : ∀ k : ℕ, ((D ^ k).map Complex.ofReal) *ᵥ w = (μ ^ k) • w := by
    intro k
    rw [← map_ofReal_pow]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hDw, smul_smul, ← pow_succ]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw0
  have hsum_lim :
      Tendsto (fun q : ℕ ↦ ∑ j : ι, ((D ^ (q * ϱ)) i₀ j : ℂ) * w j) atTop
        (𝓝 (∑ j : ι, (L i₀ j : ℂ) * w j)) := by
    refine tendsto_finset_sum_seq Finset.univ fun j _ ↦ ?_
    exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hL i₀ j)).mul_const (w j))
  have hcoord : ∀ q : ℕ,
      ∑ j : ι, ((D ^ (q * ϱ)) i₀ j : ℂ) * w j = (μ ^ ϱ) ^ q * w i₀ := fun q ↦ by
    have hq := congrFun (hpow_eig (q * ϱ)) i₀
    simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul] at hq
    rw [hq, ← pow_mul, mul_comm ϱ q]
  simp_rw [hcoord] at hsum_lim
  have hpow_lim :
      Tendsto (fun q : ℕ ↦ (μ ^ ϱ) ^ q) atTop
        (𝓝 ((∑ j : ι, (L i₀ j : ℂ) * w j) * (w i₀)⁻¹)) := by
    have hmul := hsum_lim.mul_const (w i₀)⁻¹
    simpa [mul_assoc, mul_inv_cancel₀ hi₀, mul_one] using hmul
  set ζ : ℂ := μ ^ ϱ
  set l : ℂ := (∑ j : ι, (L i₀ j : ℂ) * w j) * (w i₀)⁻¹
  have hζ_norm : ‖ζ‖ = 1 := by
    simp only [ζ, norm_pow, hnorm, one_pow]
  have hl_norm : ‖l‖ = 1 := by
    have h1 : Tendsto (fun q : ℕ ↦ ‖ζ ^ q‖) atTop (𝓝 ‖l‖) := hpow_lim.norm
    have h2 : (fun q : ℕ ↦ ‖ζ ^ q‖) = fun _ ↦ (1 : ℝ) := funext fun q ↦ by
      rw [norm_pow, hζ_norm, one_pow]
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hl_ne : l ≠ 0 := by
    intro hl0
    rw [hl0, norm_zero] at hl_norm
    norm_num at hl_norm
  have hshift1 : Tendsto (fun q : ℕ ↦ ζ ^ (q + 1)) atTop (𝓝 l) :=
    (tendsto_add_atTop_iff_nat 1).mpr hpow_lim
  have hshift2 : Tendsto (fun q : ℕ ↦ ζ ^ (q + 1)) atTop (𝓝 (ζ * l)) := by
    simpa [pow_succ'] using hpow_lim.const_mul ζ
  have hmul_eq : ζ * l = l := tendsto_nhds_unique hshift2 hshift1
  exact ⟨hϱ_pos, (mul_eq_right₀ hl_ne).mp hmul_eq⟩

/-- By cyclic Perron–Frobenius theory (`Matrix.tendsto_pow_cyclic_of_isIrreducible`), every
unit-modulus eigenvalue of an irreducible nonnegative matrix with Perron root `1` is a root of
unity (with exponent `Matrix.matrixPeriod D`). -/
theorem is_root_of_unity_of_isIrreducible_perronRoot_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {D : Matrix ι ι ℝ} (hD : D.IsIrreducible) (hρ : perronRoot D = 1)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (D.map Complex.ofReal)) (hnorm : ‖μ‖ = 1) :
    ∃ N : ℕ, 1 ≤ N ∧ μ ^ N = 1 :=
  ⟨matrixPeriod D, pow_matrixPeriod_eq_one_aux hD hρ hμ hnorm⟩

/-- Every unit-modulus eigenvalue of an arbitrary finite nonnegative real matrix with Perron root
`1` is a root of unity. -/
theorem is_root_of_unity_of_nonneg_perronRoot_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hρ : perronRoot A = 1)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hnorm : ‖μ‖ = 1) :
    ∃ N : ℕ, 1 ≤ N ∧ μ ^ N = 1 := by
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  obtain ⟨J, hJ, hmemJ⟩ := exists_communicatingClass_mem_spectrum_of_ne_zero hA hμ hμ0
  classical
  have hDJ : (submatrixClass A J).IsIrreducible := isIrreducible_submatrixClass hA hJ
  have hρJ : perronRoot (submatrixClass A J) = 1 := by
    have hle : perronRoot (submatrixClass A J) ≤ 1 :=
      (perronRoot_submatrixClass_le hA J).trans_eq hρ
    have hge : 1 ≤ perronRoot (submatrixClass A J) := by
      rw [← hnorm]
      exact norm_le_perronRoot_of_mem_spectrum (submatrixClass A J) hmemJ
    exact le_antisymm hle hge
  exact is_root_of_unity_of_isIrreducible_perronRoot_one hDJ hρJ hmemJ hnorm

private theorem map_ofReal_smul {ι : Type*} (c : ℝ) (A : Matrix ι ι ℝ) :
    (c • A).map Complex.ofReal = (c : ℂ) • (A.map Complex.ofReal) := by
  ext i j
  simp [Complex.ofReal_mul]

private theorem smul_mem_spectrum_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (A : Matrix ι ι ℝ) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) :
    (c : ℂ) * μ ∈ spectrum ℂ ((c • A).map Complex.ofReal) := by
  obtain ⟨v, hv0, hAv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv0, ?_⟩
  rw [map_ofReal_smul, smul_mulVec, hAv, smul_smul]

private theorem perronRoot_smul_of_pos {ι : Type*} [Fintype ι]
    {c : ℝ} (hc : 0 < c) (A : Matrix ι ι ℝ) (hρ : 0 < perronRoot A) :
    perronRoot (c • A) = c * perronRoot A := by
  classical
  obtain ⟨μ₀, hμ₀, hnorm₀⟩ := exists_spectrum_norm_eq_perronRoot A hρ
  have hge : c * perronRoot A ≤ perronRoot (c • A) := by
    have hle := norm_le_perronRoot_of_mem_spectrum (c • A) (smul_mem_spectrum_map_ofReal c A hμ₀)
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, hnorm₀] at hle
  have hρc : 0 < perronRoot (c • A) := by
    linarith [mul_pos hc hρ]
  obtain ⟨ν, hν, hnormν⟩ := exists_spectrum_norm_eq_perronRoot (c • A) hρc
  have hle : perronRoot (c • A) ≤ c * perronRoot A := by
    have hν' : ((c⁻¹ : ℝ) : ℂ) * ν ∈ spectrum ℂ (A.map Complex.ofReal) := by
      have h1 := smul_mem_spectrum_map_ofReal c⁻¹ (c • A) hν
      rwa [inv_smul_smul₀ hc.ne'] at h1
    have hbound := norm_le_perronRoot_of_mem_spectrum A hν'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), hnormν] at hbound
    exact (inv_mul_le_iff₀ hc).mp hbound
  exact le_antisymm hle hge

/-- Every peripheral complex eigenvalue `μ` (`‖μ‖ = perronRoot A`) of a finite nonnegative real
matrix `A` with strictly positive Perron root satisfies `(μ / perronRoot A) ^ N = 1` for some
`N ≥ 1`. -/
theorem is_root_of_unity_div_perronRoot_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hρ : 0 < perronRoot A)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hnorm : ‖μ‖ = perronRoot A) :
    ∃ N : ℕ, 1 ≤ N ∧ (μ / (perronRoot A : ℂ)) ^ N = 1 := by
  set ρ : ℝ := perronRoot A
  set B : Matrix ι ι ℝ := ρ⁻¹ • A
  have hB : ∀ i j, 0 ≤ B i j := fun i j ↦ mul_nonneg (inv_nonneg.mpr hρ.le) (hA i j)
  have hρB : perronRoot B = 1 := by
    rw [perronRoot_smul_of_pos (inv_pos.mpr hρ) A hρ, inv_mul_cancel₀ hρ.ne']
  have hμB : μ / (ρ : ℂ) ∈ spectrum ℂ (B.map Complex.ofReal) := by
    rw [div_eq_inv_mul]
    simpa [B] using smul_mem_spectrum_map_ofReal ρ⁻¹ A hμ
  have hnormB : ‖μ / (ρ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, hnorm, div_self hρ.ne']
  exact is_root_of_unity_of_nonneg_perronRoot_one hB hρB hμB hnormB

/-! ### 4. Concrete non-vacuity and sharpness witness -/

/-- Concrete `2 × 2` sharpness witness: `Matrix.diagonal ![(1 : ℝ), 1 / 2]` is entrywise
nonnegative with Perron root `1` and complex eigenvalue `1 / 2` in the interior of the unit disk,
no positive integer power of which equals `1`. -/
theorem exists_nonneg_perronRoot_one_interior_eigenvalue :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, 0 ≤ A i j) ∧ perronRoot A = 1 ∧
        (1 / 2 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
        ∀ N : ℕ, 1 ≤ N → ((1 / 2 : ℂ)) ^ N ≠ 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 1 / 2]
  have hnn : ∀ i j, 0 ≤ A i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hspec1 : (1 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨![1, 0], ?_, ?_⟩
    · intro h0
      have h := congrFun h0 0
      simp at h
    · ext i
      fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hρ : perronRoot A = 1 := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hrow : ∀ i : Fin 2, ∑ j : Fin 2, (A ^ 1) i j < 1 + ε := by
        rw [Fin.forall_fin_two]
        refine ⟨?_, ?_⟩
        · have h0 : ∑ j : Fin 2, (A ^ 1) 0 j = 1 := by simp [A, Fin.sum_univ_two]
          linarith
        · have h1 : ∑ j : Fin 2, (A ^ 1) 1 j = 1 / 2 := by simp [A, Fin.sum_univ_two]
          linarith
      have hlt := perronRoot_lt_of_pow_rowSum_lt hnn one_pos hrow
      simpa using hlt.le
    · have hle := norm_le_perronRoot_of_mem_spectrum A hspec1
      simpa using hle
  have hspec_half : (1 / 2 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨![0, 1], ?_, ?_⟩
    · intro h0
      have h := congrFun h0 1
      simp at h
    · ext i
      fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hnot_root : ∀ N : ℕ, 1 ≤ N → ((1 / 2 : ℂ)) ^ N ≠ 1 := by
    intro N hN hpow
    have hnorm : ‖((1 / 2 : ℂ)) ^ N‖ = 1 := by
      rw [hpow, norm_one]
    rw [norm_pow] at hnorm
    have hhalf_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf_norm] at hnorm
    have hle : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
    linarith
  exact ⟨A, hnn, hρ, hspec_half, hnot_root⟩

end Matrix

/-! ### 5. Cyclic Perron–Frobenius peripheral eigenvalue theorem (Minc 1988, Theorem 4.3.2) -/

namespace PaperLib.Matrix

open _root_.Matrix

section CyclicPeripheral

private theorem nonempty_of_mem_spectrum_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {δ : ℂ} (hδ : δ ∈ spectrum ℂ (A.map Complex.ofReal)) :
    Nonempty ι := by
  obtain ⟨w, hw0, _⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hδ
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  exact hw0 (funext fun x ↦ IsEmpty.elim hemp x)

private theorem smul_pow_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (c : R) (A : Matrix ι ι R) (k : ℕ) (i j : ι) :
    ((c • A) ^ k) i j = c ^ k * (A ^ k) i j := by
  have hpow : (c • A) ^ k = c ^ k • A ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, smul_mul_smul_comm, ← pow_succ, ← pow_succ]
  rw [hpow]
  rfl

/-- Positive scalar multiplication preserves matrix irreducibility. -/
theorem isIrreducible_smul_of_pos {ι : Type*}
    {c : ℝ} (hc : 0 < c) {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    (c • A).IsIrreducible := by
  refine ⟨fun i j ↦ mul_nonneg hc.le (hA.nonneg i j), ?_⟩
  let _ : Quiver ι := toQuiver A
  intro i j
  obtain ⟨p, hp⟩ := hA.connected i j
  have hmap : ∀ {k : ι} (q : @Quiver.Path ι (toQuiver A) i k),
      0 < @Quiver.Path.length ι (toQuiver A) i k q →
      ∃ q' : @Quiver.Path ι (toQuiver (c • A)) i k,
        0 < @Quiver.Path.length ι (toQuiver (c • A)) i k q' := by
    intro k q hq
    induction q with
    | nil => cases hq
    | @cons k l q e ih =>
      have he : 0 < (c • A) k l := mul_pos hc e.down
      cases q with
      | nil =>
        exact ⟨@Quiver.Path.cons ι (toQuiver (c • A)) i i l
          (@Quiver.Path.nil ι (toQuiver (c • A)) i) ⟨he⟩, Nat.succ_pos _⟩
      | @cons k₀ k₁ q₀ e₀ =>
        obtain ⟨q', _⟩ := ih (Nat.succ_pos _)
        exact ⟨@Quiver.Path.cons ι (toQuiver (c • A)) i k l q' ⟨he⟩, Nat.succ_pos _⟩
  exact hmap p hp

/-- Positive scalar multiplication preserves every state period of a nonnegative real matrix. -/
theorem statePeriod_smul_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 < c) {A : Matrix ι ι ℝ} (i : ι) :
    statePeriod (c • A) i = statePeriod A i := by
  apply Nat.dvd_antisymm
  · rw [dvd_statePeriod_iff]
    intro k hk1 hk
    refine statePeriod_dvd_of_pow_pos hk1 ?_
    rw [smul_pow_apply]
    exact mul_pos (pow_pos hc k) hk
  · rw [dvd_statePeriod_iff]
    intro k hk1 hk
    refine statePeriod_dvd_of_pow_pos hk1 ?_
    rw [smul_pow_apply] at hk
    exact (mul_pos_iff_of_pos_left (pow_pos hc k)).mp hk

/-- Positive scalar multiplication preserves the matrix period of a nonnegative real matrix. -/
theorem matrixPeriod_smul_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 < c) {A : Matrix ι ι ℝ} :
    matrixPeriod (c • A) = matrixPeriod A := by
  simp only [matrixPeriod_def]
  congr 1
  ext i
  exact statePeriod_smul_of_pos hc i

/-- Every unit-modulus complex eigenvalue `μ` of an irreducible nonnegative real matrix `D` with
Perron root `1` satisfies `μ ^ matrixPeriod D = 1`. -/
theorem pow_matrixPeriod_eq_one_of_isIrreducible_perronRoot_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {D : Matrix ι ι ℝ} (hD : D.IsIrreducible) (hρ : perronRoot D = 1)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (D.map Complex.ofReal)) (hnorm : ‖μ‖ = 1) :
    μ ^ matrixPeriod D = 1 :=
  (pow_matrixPeriod_eq_one_aux hD hρ hμ hnorm).2

/-- Every peripheral complex eigenvalue `δ` (`‖δ‖ = perronRoot A`) of an irreducible nonnegative
real matrix `A` satisfies `(δ / perronRoot A) ^ matrixPeriod A = 1`. -/
theorem div_perronRoot_pow_matrixPeriod_eq_one_of_isIrreducible {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {δ : ℂ} (hδ : δ ∈ spectrum ℂ (A.map Complex.ofReal)) (hnorm : ‖δ‖ = perronRoot A) :
    (δ / (perronRoot A : ℂ)) ^ matrixPeriod A = 1 := by
  have hne : Nonempty ι := nonempty_of_mem_spectrum_map_ofReal hδ
  have hρ : 0 < perronRoot A := perronRoot_pos_of_isIrreducible hA
  set ρ : ℝ := perronRoot A
  set B : Matrix ι ι ℝ := ρ⁻¹ • A
  have hB : B.IsIrreducible := isIrreducible_smul_of_pos (inv_pos.mpr hρ) hA
  have hperB : matrixPeriod B = matrixPeriod A := matrixPeriod_smul_of_pos (inv_pos.mpr hρ)
  have hρB : perronRoot B = 1 := by
    rw [perronRoot_smul_of_pos (inv_pos.mpr hρ) A hρ, inv_mul_cancel₀ hρ.ne']
  have hδB : δ / (ρ : ℂ) ∈ spectrum ℂ (B.map Complex.ofReal) := by
    rw [div_eq_inv_mul]
    simpa [B] using smul_mem_spectrum_map_ofReal ρ⁻¹ A hδ
  have hnormB : ‖δ / (ρ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, hnorm, div_self hρ.ne']
  have hpow := pow_matrixPeriod_eq_one_of_isIrreducible_perronRoot_one hB hρB hδB hnormB
  rwa [hperB] at hpow

/-- Every peripheral complex eigenvalue `δ` (`‖δ‖ = perronRoot A`) of an irreducible nonnegative
real matrix `A` satisfies `δ ^ matrixPeriod A = (perronRoot A : ℂ) ^ matrixPeriod A`. -/
theorem pow_matrixPeriod_eq_perronRoot_pow_of_isIrreducible {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {δ : ℂ} (hδ : δ ∈ spectrum ℂ (A.map Complex.ofReal)) (hnorm : ‖δ‖ = perronRoot A) :
    δ ^ matrixPeriod A = (perronRoot A : ℂ) ^ matrixPeriod A := by
  have hne : Nonempty ι := nonempty_of_mem_spectrum_map_ofReal hδ
  have hρ : 0 < perronRoot A := perronRoot_pos_of_isIrreducible hA
  have hρC : (perronRoot A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hdiv := div_perronRoot_pow_matrixPeriod_eq_one_of_isIrreducible hA hδ hnorm
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hρC)] at hdiv
  exact hdiv

/-- Every peripheral complex eigenvalue `δ` (`‖δ‖ = perronRoot A`) of an irreducible nonnegative
real matrix `A` satisfies `1 ≤ matrixPeriod A` and `δ = perronRoot A * γ` for a
`(matrixPeriod A)`-th root of unity `γ` (`γ ^ matrixPeriod A = 1`). -/
theorem exists_root_of_unity_mul_perronRoot_of_isIrreducible {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {δ : ℂ} (hδ : δ ∈ spectrum ℂ (A.map Complex.ofReal)) (hnorm : ‖δ‖ = perronRoot A) :
    1 ≤ matrixPeriod A ∧ ∃ γ : ℂ, δ = (perronRoot A : ℂ) * γ ∧ γ ^ matrixPeriod A = 1 := by
  have hne : Nonempty ι := nonempty_of_mem_spectrum_map_ofReal hδ
  have hρ : 0 < perronRoot A := perronRoot_pos_of_isIrreducible hA
  have hρC : (perronRoot A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  refine ⟨one_le_matrixPeriod_of_isIrreducible hA, δ / (perronRoot A : ℂ), ?_, ?_⟩
  · exact (mul_div_cancel₀ δ hρC).symm
  · exact div_perronRoot_pow_matrixPeriod_eq_one_of_isIrreducible hA hδ hnorm

/-- **Cyclic Perron–Frobenius peripheral eigenvalue theorem** (Minc, *Nonnegative Matrices*, 1988,
Section 4.3, Theorem 4.3.2): let `A` be an irreducible (entrywise nonnegative) real square matrix
with Perron–Frobenius spectral radius `ρ > 0`, strictly positive right eigenvector `A *ᵥ v = ρ • v`,
and matrix period (index of imprimitivity) `d = matrixPeriod A`. Then `1 ≤ d`, and every complex
eigenvalue `δ` of `A` satisfying `‖δ‖ = ρ` has the form `δ = ρ * γ` with `γ ^ d = 1`
(equivalently `δ ^ d = ρ ^ d`). -/
theorem cyclic_perron_frobenius_peripheral_eigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {ρ : ℝ} (hρ : 0 < ρ)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = ρ • v)
    {δ : ℂ} (hδ : δ ∈ spectrum ℂ (A.map Complex.ofReal)) (hnorm : ‖δ‖ = ρ) :
    1 ≤ matrixPeriod A ∧
      (∃ γ : ℂ, δ = (ρ : ℂ) * γ ∧ γ ^ matrixPeriod A = 1) ∧
      δ ^ matrixPeriod A = (ρ : ℂ) ^ matrixPeriod A := by
  have hne : Nonempty ι := nonempty_of_mem_spectrum_map_ofReal hδ
  have hρeq : perronRoot A = ρ := perronRoot_eq_of_isIrreducible_mulVec hA hρ.le hv hAv
  have hnorm' : ‖δ‖ = perronRoot A := hnorm.trans hρeq.symm
  obtain ⟨hd, hγ⟩ := exists_root_of_unity_mul_perronRoot_of_isIrreducible hA hδ hnorm'
  have hpow := pow_matrixPeriod_eq_perronRoot_pow_of_isIrreducible hA hδ hnorm'
  rw [hρeq] at hγ hpow
  exact ⟨hd, hγ, hpow⟩

/-- Complex-eigenvector variant of `cyclic_perron_frobenius_peripheral_eigenvalue`: for an
irreducible real matrix `A` with strictly positive right eigenpair `A *ᵥ v = ρ • v` (`ρ > 0`), any
complex eigenpair `(A.map Complex.ofReal) *ᵥ w = δ • w` with `w ≠ 0` and `‖δ‖ = ρ` satisfies
`1 ≤ matrixPeriod A`, `∃ γ, δ = ρ * γ ∧ γ ^ matrixPeriod A = 1`, and
`δ ^ matrixPeriod A = ρ ^ matrixPeriod A`. -/
theorem cyclic_perron_frobenius_peripheral_eigenvalue_mulVec {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {ρ : ℝ} (hρ : 0 < ρ)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = ρ • v)
    {δ : ℂ} {w : ι → ℂ} (hw : w ≠ 0) (hAw : (A.map Complex.ofReal) *ᵥ w = δ • w)
    (hnorm : ‖δ‖ = ρ) :
    1 ≤ matrixPeriod A ∧
      (∃ γ : ℂ, δ = (ρ : ℂ) * γ ∧ γ ^ matrixPeriod A = 1) ∧
      δ ^ matrixPeriod A = (ρ : ℂ) ^ matrixPeriod A :=
  cyclic_perron_frobenius_peripheral_eigenvalue hA hρ hv hAv
    (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, hw, hAw⟩) hnorm

end CyclicPeripheral

/-! ### 6. Concrete cyclic and reducible sharpness witnesses -/

section CyclicWitnesses

/-- Concrete non-vacuity witness for `cyclic_perron_frobenius_peripheral_eigenvalue`: the
`2 × 2` irreducible matrix `![![0, 4], ![1, 0]]` has Perron root `2` with strictly positive right
eigenvector `![2, 1]`, matrix period `2`, and peripheral eigenvalue `-2 = 2 * (-1)` with
`(-1) ^ 2 = 1`, `(-2) ^ 2 = 2 ^ 2`, and `-2 ≠ 2`. -/
private theorem exists_isIrreducible_cyclic_peripheral_eigenvalue_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      A.IsIrreducible ∧ (∀ i, 0 < v i) ∧ A *ᵥ v = (2 : ℝ) • v ∧
        matrixPeriod A = 2 ∧
        (-2 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
        ‖(-2 : ℂ)‖ = (2 : ℝ) ∧
        ((-2 : ℂ) = (2 : ℂ) * (-1 : ℂ) ∧ ((-1 : ℂ)) ^ 2 = 1) ∧
        (-2 : ℂ) ^ 2 = (2 : ℂ) ^ 2 ∧
        (-2 : ℂ) ≠ (2 : ℂ) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 4], ![1, 0]]
  let v : Fin 2 → ℝ := ![2, 1]
  have hnn : ∀ i j, 0 ≤ A i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hA_irr : A.IsIrreducible := by
    rw [isIrreducible_iff_forall_hasAccess hnn]
    intro i j
    fin_cases i <;> fin_cases j
    · refine ⟨2, by norm_num, ?_⟩
      simp [A, pow_two]
    · refine ⟨1, le_rfl, ?_⟩
      simp [A]
    · refine ⟨1, le_rfl, ?_⟩
      simp [A]
    · refine ⟨2, by norm_num, ?_⟩
      simp [A, pow_two]
  have hv : ∀ i, 0 < v i := by
    intro i
    fin_cases i <;> simp [v]
  have hAv : A *ᵥ v = (2 : ℝ) • v := by
    ext i
    fin_cases i <;> simp [A, v, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hA_sq : A ^ 2 = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, pow_two]
  have hper0 : statePeriod A 0 = 2 := by
    apply Nat.dvd_antisymm
    · refine statePeriod_dvd_of_pow_pos (k := 2) (by norm_num) ?_
      simp [hA_sq]
    · rw [dvd_statePeriod_iff]
      intro k hk1 hk
      by_contra hnot
      have hodd : k % 2 = 1 := by omega
      have hpow_even : ∀ m : ℕ, A ^ (2 * m) = (4 ^ m : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        intro m
        rw [pow_mul, hA_sq, smul_pow, one_pow]
      have hk0 : (A ^ k) 0 0 = 0 := by
        rw [← Nat.div_add_mod k 2, hodd, pow_add, pow_one, hpow_even (k / 2)]
        simp [A]
      linarith
  have hper : matrixPeriod A = 2 := by
    rw [matrixPeriod_eq_statePeriod hA_irr 0, hper0]
  have hspec : (-2 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨![2, -1], ?_, ?_⟩
    · intro h0
      have h := congrFun h0 1
      simp at h
    · ext i
      fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  refine ⟨A, v, hA_irr, hv, hAv, hper, hspec, by norm_num, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num⟩

/-- Sharpness witness for irreducibility in `cyclic_perron_frobenius_peripheral_eigenvalue`:
the `3 × 3` reducible nonnegative matrix `diag(1, ![![0, 1], ![1, 0]])` admits a strictly positive
right eigenvector `![1, 1, 1]` with `B *ᵥ v = 1 • v` and has `matrixPeriod B = 1`, yet admits
`-1` as a complex eigenvalue of modulus `1` with `(-1) ^ matrixPeriod B = -1 ≠ 1`. -/
private theorem exists_reducible_nonneg_pos_eigenvector_peripheral_sharpness :
    ∃ (B : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ),
      (∀ i j, 0 ≤ B i j) ∧ ¬ B.IsIrreducible ∧
        (∀ i, 0 < v i) ∧ B *ᵥ v = (1 : ℝ) • v ∧
        matrixPeriod B = 1 ∧
        (-1 : ℂ) ∈ spectrum ℂ (B.map Complex.ofReal) ∧
        ‖(-1 : ℂ)‖ = (1 : ℝ) ∧
        (-1 : ℂ) ^ matrixPeriod B ≠ (1 : ℂ) ^ matrixPeriod B := by
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
  let v : Fin 3 → ℝ := ![1, 1, 1]
  have hnn : ∀ i j, 0 ≤ B i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hnot_irr : ¬ B.IsIrreducible := by
    rw [isIrreducible_iff_forall_hasAccess hnn]
    push Not
    refine ⟨0, 1, ?_⟩
    rintro ⟨m, -, hm⟩
    have h0 : ∀ k : ℕ, (B ^ k) 0 1 = 0 ∧ (B ^ k) 0 2 = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        refine ⟨?_, ?_⟩
        · rw [Matrix.mul_apply, Fin.sum_univ_three, ih.1, ih.2]
          simp [B]
        · rw [Matrix.mul_apply, Fin.sum_univ_three, ih.1, ih.2]
          simp [B]
    linarith [(h0 m).1]
  have hv : ∀ i, 0 < v i := by
    intro i
    fin_cases i <;> simp [v]
  have hBv : B *ᵥ v = (1 : ℝ) • v := by
    ext i
    fin_cases i <;> simp [B, v, mulVec, dotProduct, Fin.sum_univ_three]
  have hper : matrixPeriod B = 1 := by
    have hsp0 : statePeriod B 0 = 1 := by
      apply Nat.dvd_one.mp
      refine statePeriod_dvd_of_pow_pos le_rfl ?_
      simp [B]
    have hdvd : matrixPeriod B ∣ statePeriod B 0 := by
      rw [matrixPeriod_def]
      exact Finset.gcd_dvd (Finset.mem_univ 0)
    rw [hsp0] at hdvd
    exact Nat.dvd_one.mp hdvd
  have hspec : (-1 : ℂ) ∈ spectrum ℂ (B.map Complex.ofReal) := by
    refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨![0, 1, -1], ?_, ?_⟩
    · intro h0
      have h := congrFun h0 1
      simp at h
    · ext i
      fin_cases i <;> simp [B, mulVec, dotProduct, Fin.sum_univ_three]
  have hne_pow : (-1 : ℂ) ^ matrixPeriod B ≠ (1 : ℂ) ^ matrixPeriod B := by
    rw [hper]
    norm_num
  exact ⟨B, v, hnn, hnot_irr, hv, hBv, hper, hspec, by norm_num, hne_pow⟩

end CyclicWitnesses

end PaperLib.Matrix

