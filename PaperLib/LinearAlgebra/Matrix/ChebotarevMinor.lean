/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.CirculantDFT
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.LinearAlgebra.Vandermonde

/-!
# Chebotarev's Theorem on Minors of the Discrete Fourier Transform Matrix

This module defines `Matrix.AllMinorsNeZero` (all square minors of any order have nonzero
determinant), develops its structural API, and proves **Chebotarev's theorem** for the normalized
discrete Fourier transform matrix `Matrix.dftMatrix d` via the Frenkel–Tao polynomial-method
proof: for `2 ≤ d`, `Matrix.dftMatrix d` has all minors nonzero if and only if `d` is prime
(while `d = 0` and `d = 1` also satisfy `Matrix.AllMinorsNeZero` vacuously/trivially).

## Main declarations

- `Matrix.AllMinorsNeZero` (`_def`, `allMinorsNeZero_iff`, `.submatrix_det_ne_zero`, `.submatrix`,
  `.apply_ne_zero`, `.nontrivial`, `.transpose`, `allMinorsNeZero_transpose_iff`, `.conjTranspose`,
  `allMinorsNeZero_conjTranspose_iff`, `.smul`, `allMinorsNeZero_smul`,
  `allMinorsNeZero_smul_of_ne_zero`, `allMinorsNeZero_iff_strictMono`): predicate asserting that
  every `k × k` minor of a matrix has nonzero determinant.
- `Matrix.allMinorsNeZero_dftMatrix_zero`, `Matrix.allMinorsNeZero_dftMatrix_one`: low-order base
  cases `d = 0` and `d = 1`.
- `Matrix.allMinorsNeZero_dftMatrix_of_prime`: **Chebotarev's theorem** — for any prime `p`, every
  minor of `Matrix.dftMatrix p` is nonzero.
- `Matrix.not_allMinorsNeZero_dftMatrix_of_not_prime`: composite converse — for `2 ≤ d` nonprime,
  `Matrix.dftMatrix d` admits a singular `2 × 2` minor.
- `Matrix.allMinorsNeZero_dftMatrix_iff`: for `2 ≤ d`, `(dftMatrix d).AllMinorsNeZero ↔ d.Prime`.
- `Matrix.allMinorsNeZero_dftMatrix_finTwo`, `Matrix.allMinorsNeZero_dftMatrix_finThree`,
  `Matrix.not_allMinorsNeZero_dftMatrix_finFour`: concrete `d = 2, 3, 4` witnesses.

## References

* Christopher Langrenez, Stephan De Bièvre, David R. M. Arvidsson-Shukur, *Convex roofs
  witnessing Kirkwood-Dirac nonpositivity*, arXiv:2407.04558 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators Matrix

namespace Matrix

/-! ### Nonvanishing Minors Predicate and Structural API -/

section AllMinorsNeZeroAPI

/-- A matrix `U : Matrix m n K` over a commutative ring `K` has all minors nonzero if every
square submatrix `U.submatrix r c` indexed by injective row and column maps `r : Fin k ↪ m` and
`c : Fin k ↪ n` has nonzero determinant. -/
def AllMinorsNeZero {m n K : Type*} [CommRing K] (U : Matrix m n K) : Prop :=
  ∀ (k : ℕ) (r : Fin k ↪ m) (c : Fin k ↪ n), (U.submatrix r c).det ≠ 0

theorem allMinorsNeZero_def {m n K : Type*} [CommRing K] (U : Matrix m n K) :
    U.AllMinorsNeZero =
      ∀ (k : ℕ) (r : Fin k ↪ m) (c : Fin k ↪ n), (U.submatrix r c).det ≠ 0 := by
  rw [AllMinorsNeZero]

theorem allMinorsNeZero_iff {m n K : Type*} [CommRing K] (U : Matrix m n K) :
    U.AllMinorsNeZero ↔
      ∀ (k : ℕ) (r : Fin k ↪ m) (c : Fin k ↪ n), (U.submatrix r c).det ≠ 0 := by
  rw [allMinorsNeZero_def]

/-- Applying `AllMinorsNeZero` to a specific `k × k` submatrix yields nonzero determinant. -/
theorem AllMinorsNeZero.submatrix_det_ne_zero {m n K : Type*} [CommRing K] {U : Matrix m n K}
    (hU : U.AllMinorsNeZero) {k : ℕ} (r : Fin k ↪ m) (c : Fin k ↪ n) :
    (U.submatrix r c).det ≠ 0 :=
  hU k r c

/-- Passing to a submatrix along row and column embeddings preserves `AllMinorsNeZero`. -/
theorem AllMinorsNeZero.submatrix {m n m' n' K : Type*} [CommRing K] {U : Matrix m n K}
    (hU : U.AllMinorsNeZero) (f : m' ↪ m) (g : n' ↪ n) :
    (U.submatrix f g).AllMinorsNeZero :=
  fun k r c ↦ by
    rw [Matrix.submatrix_submatrix]
    exact hU k (r.trans f) (c.trans g)

/-- Every entry (`1 × 1` minor) of a matrix with `AllMinorsNeZero` is nonzero. -/
theorem AllMinorsNeZero.apply_ne_zero {m n K : Type*} [CommRing K] {U : Matrix m n K}
    (hU : U.AllMinorsNeZero) (i : m) (j : n) : U i j ≠ 0 := by
  let r : Fin 1 ↪ m := ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
  let c : Fin 1 ↪ n := ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩
  have h := hU 1 r c
  rwa [Matrix.det_fin_one, Matrix.submatrix_apply] at h

/-- Having all minors nonzero (in particular the empty `0 × 0` minor) forces `K` to be
nontrivial. -/
theorem AllMinorsNeZero.nontrivial {m n K : Type*} [CommRing K] {U : Matrix m n K}
    (hU : U.AllMinorsNeZero) : Nontrivial K := by
  have h0 := hU 0 ⟨Fin.elim0, fun a ↦ a.elim0⟩ ⟨Fin.elim0, fun a ↦ a.elim0⟩
  rw [Matrix.det_isEmpty] at h0
  exact nontrivial_of_ne 1 0 h0

/-- Transposition preserves `AllMinorsNeZero`. -/
theorem AllMinorsNeZero.transpose {m n K : Type*} [CommRing K] {U : Matrix m n K}
    (hU : U.AllMinorsNeZero) : Uᵀ.AllMinorsNeZero := fun k r c ↦ by
  rw [← Matrix.det_transpose, Matrix.transpose_submatrix]
  exact hU k c r

@[simp]
theorem allMinorsNeZero_transpose_iff {m n K : Type*} [CommRing K] (U : Matrix m n K) :
    Uᵀ.AllMinorsNeZero ↔ U.AllMinorsNeZero :=
  ⟨fun h ↦ by simpa only [Matrix.transpose_transpose] using h.transpose, fun h ↦ h.transpose⟩

/-- Conjugate transposition preserves `AllMinorsNeZero` over any `[StarRing K]`. -/
theorem AllMinorsNeZero.conjTranspose {m n K : Type*} [CommRing K] [StarRing K]
    {U : Matrix m n K} (hU : U.AllMinorsNeZero) : Uᴴ.AllMinorsNeZero := fun k r c ↦ by
  rw [show Uᴴ.submatrix r c = (U.submatrix c r)ᴴ from rfl, Matrix.det_conjTranspose,
    ne_eq, star_eq_zero]
  exact hU k c r

@[simp]
theorem allMinorsNeZero_conjTranspose_iff {m n K : Type*} [CommRing K] [StarRing K]
    (U : Matrix m n K) : Uᴴ.AllMinorsNeZero ↔ U.AllMinorsNeZero :=
  ⟨fun h ↦ by simpa only [Matrix.conjTranspose_conjTranspose] using h.conjTranspose,
    fun h ↦ h.conjTranspose⟩

/-- Scaling by a regular scalar preserves `AllMinorsNeZero`. -/
theorem AllMinorsNeZero.smul {m n K : Type*} [CommRing K] {U : Matrix m n K}
    (hU : U.AllMinorsNeZero) {a : K} (ha : IsRegular a) : (a • U).AllMinorsNeZero := by
  intro k r c
  rw [show (a • U).submatrix r c = a • U.submatrix r c from rfl,
    Matrix.det_smul, Fintype.card_fin]
  intro h
  exact hU k r c ((ha.pow k).left (by simpa only [mul_zero] using h))

/-- Scaling by a regular scalar `a` preserves and reflects `AllMinorsNeZero`. -/
theorem allMinorsNeZero_smul {m n K : Type*} [CommRing K] (U : Matrix m n K) {a : K}
    (ha : IsRegular a) : (a • U).AllMinorsNeZero ↔ U.AllMinorsNeZero :=
  ⟨fun h k r c h0 ↦ by
    have hdet := h k r c
    rw [show (a • U).submatrix r c = a • U.submatrix r c from rfl,
      Matrix.det_smul, Fintype.card_fin, h0, mul_zero] at hdet
    exact hdet rfl,
   fun h ↦ h.smul ha⟩

/-- Over an integral domain, scaling by a nonzero scalar preserves and reflects
`AllMinorsNeZero`. -/
theorem allMinorsNeZero_smul_of_ne_zero {m n K : Type*} [CommRing K] [IsDomain K]
    (U : Matrix m n K) {a : K} (ha : a ≠ 0) : (a • U).AllMinorsNeZero ↔ U.AllMinorsNeZero :=
  allMinorsNeZero_smul U
    ⟨fun _ _ h ↦ mul_left_cancel₀ ha h, fun _ _ h ↦ mul_right_cancel₀ ha h⟩

private lemma exists_strictMono_perm_of_embedding {k : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin k ↪ α) :
    ∃ (f' : Fin k → α) (σ : Equiv.Perm (Fin k)), StrictMono f' ∧ ⇑f = f' ∘ σ := by
  let s : Finset α := Finset.univ.map f
  have hs : s.card = k := by simp [s]
  let o : Fin k ≃o s := s.orderIsoOfFin hs
  let e : Fin k ≃ s := Equiv.ofBijective
    (fun i ↦ ⟨f i, Finset.mem_map_of_mem f (Finset.mem_univ i)⟩)
    ⟨fun _ _ h ↦ f.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hy
      exact ⟨i, Subtype.ext hi⟩⟩
  refine ⟨fun i ↦ (o i).val, e.trans o.toEquiv.symm, fun _ _ hij ↦ o.strictMono hij, ?_⟩
  ext i
  change f i = (o (o.symm (e i))).val
  rw [o.apply_symm_apply]
  rfl

/-- Over linearly ordered index types, `AllMinorsNeZero` reduces to strictly increasing row and
column index maps `Fin k → m` and `Fin k → n`. -/
theorem allMinorsNeZero_iff_strictMono {m n K : Type*} [CommRing K]
    [LinearOrder m] [LinearOrder n] (U : Matrix m n K) :
    U.AllMinorsNeZero ↔
      ∀ (k : ℕ) (r : Fin k → m) (c : Fin k → n),
        StrictMono r → StrictMono c → (U.submatrix r c).det ≠ 0 := by
  refine ⟨fun h k r c hr hc ↦ h k ⟨r, hr.injective⟩ ⟨c, hc.injective⟩, fun h k r c h0 ↦ ?_⟩
  obtain ⟨r', σ, hr', hr_eq⟩ := exists_strictMono_perm_of_embedding r
  obtain ⟨c', τ, hc', hc_eq⟩ := exists_strictMono_perm_of_embedding c
  have hsub : U.submatrix r c =
      ((U.submatrix r' c').submatrix σ id).submatrix id τ := by
    ext i j
    simp [hr_eq, hc_eq]
  rw [hsub, Matrix.det_permute', Matrix.det_permute] at h0
  let u : Kˣ := Units.map (Int.castRingHom K).toMonoidHom (Equiv.Perm.sign τ * Equiv.Perm.sign σ)
  have hu : (u : K) * (U.submatrix r' c').det = 0 := by
    simpa [u, Units.smul_def, mul_assoc] using h0
  exact h k r' c' hr' hc' (u.isUnit.mul_right_eq_zero.mp hu)

end AllMinorsNeZeroAPI

/-! ### Generalized Vandermonde Polynomials and Frenkel–Tao Specialization -/

section FrenkelTaoHelpers

private lemma mvPolynomial_X_sub_X_dvd_sub_eval {k : ℕ} (a b : Fin k)
    (Q : MvPolynomial (Fin k) ℤ) :
    (MvPolynomial.X b - MvPolynomial.X a : MvPolynomial (Fin k) ℤ) ∣
      Q - MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i ↦ if i = b then MvPolynomial.X a else MvPolynomial.X i) Q := by
  let σ : MvPolynomial (Fin k) ℤ →+* MvPolynomial (Fin k) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i ↦ if i = b then MvPolynomial.X a else MvPolynomial.X i)
  change (MvPolynomial.X b - MvPolynomial.X a) ∣ Q - σ Q
  induction Q using MvPolynomial.induction_on with
  | C r =>
    simp [σ]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    have hsplit : p * MvPolynomial.X i - σ (p * MvPolynomial.X i) =
        (p - σ p) * MvPolynomial.X i + σ p * (MvPolynomial.X i - σ (MvPolynomial.X i)) := by
      rw [map_mul]
      ring
    rw [hsplit]
    refine dvd_add (hp.mul_right _) ?_
    by_cases hib : i = b
    · subst hib
      simp only [σ, MvPolynomial.eval₂Hom_X', ↓reduceIte]
      exact dvd_mul_left _ _
    · simp only [σ, MvPolynomial.eval₂Hom_X', hib, ↓reduceIte, sub_self, mul_zero, dvd_zero]

private lemma mvPolynomial_X_sub_X_dvd_of_eval_eq_zero {k : ℕ} (a b : Fin k)
    {Q : MvPolynomial (Fin k) ℤ}
    (hQ : MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i ↦ if i = b then MvPolynomial.X a else MvPolynomial.X i) Q = 0) :
    (MvPolynomial.X b - MvPolynomial.X a : MvPolynomial (Fin k) ℤ) ∣ Q := by
  have h := mvPolynomial_X_sub_X_dvd_sub_eval a b Q
  rwa [hQ, sub_zero] at h

private lemma dvd_det_pow_of_subset {k : ℕ} (c : Fin k → ℕ) :
    ∀ s : Finset (Fin k × Fin k), (∀ p ∈ s, p.1 < p.2) →
      (∏ p ∈ s, (MvPolynomial.X p.2 - MvPolynomial.X p.1 : MvPolynomial (Fin k) ℤ)) ∣
        (Matrix.of fun i j : Fin k ↦ (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ c j).det := by
  classical
  intro s hs
  induction s using Finset.induction with
  | empty => simp
  | @insert ab s hab_mem ih =>
    rcases ab with ⟨a, b⟩
    have hab : a < b := hs (a, b) (Finset.mem_insert_self _ _)
    have hs' : ∀ p ∈ s, p.1 < p.2 := fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
    obtain ⟨Q, hQ⟩ := ih hs'
    let σ : MvPolynomial (Fin k) ℤ →+* MvPolynomial (Fin k) ℤ :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i ↦ if i = b then MvPolynomial.X a else MvPolynomial.X i)
    have hP_zero : σ ((Matrix.of fun i j : Fin k ↦
        (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ c j).det) = 0 := by
      rw [RingHom.map_det]
      exact Matrix.det_zero_of_row_eq hab.ne (funext fun j ↦ by simp [σ])
    have hQ_mul := congrArg σ hQ
    rw [hP_zero, map_mul] at hQ_mul
    have hprod_ne :
        σ (∏ p ∈ s, (MvPolynomial.X p.2 - MvPolynomial.X p.1 : MvPolynomial (Fin k) ℤ)) ≠ 0 := by
      rw [map_prod, Finset.prod_ne_zero_iff]
      intro p hp hzero
      have hind_eq := (MvPolynomial.X_inj _ _).mp (by
        rw [apply_ite MvPolynomial.X, apply_ite MvPolynomial.X]
        simpa [σ, sub_eq_zero] using hzero :
          (MvPolynomial.X (if p.2 = b then a else p.2) : MvPolynomial (Fin k) ℤ) =
            MvPolynomial.X (if p.1 = b then a else p.1))
      by_cases h2 : p.2 = b <;> by_cases h1 : p.1 = b
      · exact absurd (hs' p hp) (by omega)
      · simp only [h2, ↓reduceIte, h1] at hind_eq
        exact hab_mem (by rw [show (a, b) = p from Prod.ext hind_eq h2.symm]; exact hp)
      · simp only [h2, ↓reduceIte, h1] at hind_eq
        exact absurd (hs' p hp) (by omega)
      · simp only [h2, ↓reduceIte, h1] at hind_eq
        exact (hs' p hp).ne hind_eq.symm
    obtain ⟨Q', hQ'⟩ := mvPolynomial_X_sub_X_dvd_of_eval_eq_zero a b
      ((mul_eq_zero.mp hQ_mul.symm).resolve_left hprod_ne)
    rw [Finset.prod_insert hab_mem]
    exact ⟨Q', by rw [hQ, hQ']; ring⟩

private lemma prod_Ioi_lt_eq_prod_filter {k : ℕ} {R : Type*} [CommMonoid R]
    (f : Fin k → Fin k → R) :
    (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, f a b) =
      ∏ p ∈ (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2), f p.1 p.2 := by
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun p _ ↦ (p.1, p.2)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
    (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  · cases p₁; cases p₂; cases h; rfl
  · refine ⟨⟨p.1, p.2⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and]
    exact (Finset.mem_filter.mp hp).2

private lemma sum_card_Ioi_eq_sum_val (k : ℕ) :
    ∑ i : Fin k, (Finset.Ioi i).card = ∑ i : Fin k, (i : ℕ) := by
  have hcard : ∀ i : Fin k, (Finset.Ioi i).card = (i.rev : ℕ) := by
    intro i
    rw [Fin.card_Ioi, Fin.val_rev]
    omega
  simp_rw [hcard]
  exact Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ _ fun _ ↦ rfl

private lemma nat_le_of_strictMono {k : ℕ} {f : Fin k → ℕ} (hf : StrictMono f) (i : Fin k) :
    (i : ℕ) ≤ f i := by
  rcases i with ⟨n, hn⟩
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hprev := ih (Nat.lt_of_succ_lt hn)
    have hlt : f ⟨n, Nat.lt_of_succ_lt hn⟩ < f ⟨n + 1, hn⟩ :=
      hf (by simp [Fin.lt_def])
    simp only at hprev ⊢
    omega

private lemma exists_perm_of_injective_sum_eq {k : ℕ} {m : Fin k → ℕ}
    (hm : Function.Injective m) (hsum : ∑ j : Fin k, m j = ∑ j : Fin k, (j : ℕ)) :
    ∃ σ : Equiv.Perm (Fin k), ∀ j : Fin k, m j = (σ j : ℕ) := by
  classical
  let s : Finset ℕ := Finset.univ.image m
  have hs : s.card = k := by
    rw [Finset.card_image_of_injective _ hm, Finset.card_fin]
  let o : Fin k ≃o s := s.orderIsoOfFin hs
  let m' : Fin k → ℕ := fun i ↦ (o i).val
  have hm' : StrictMono m' := fun _ _ hij ↦ o.strictMono hij
  have hsum_eq : ∑ i : Fin k, m' i = ∑ i : Fin k, (i : ℕ) := by
    calc ∑ i : Fin k, m' i
        = ∑ x ∈ s, x := by
          rw [← Finset.sum_coe_sort s]
          exact Fintype.sum_equiv o.toEquiv _ _ fun _ ↦ rfl
      _ = ∑ j : Fin k, m j := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ hm h]
      _ = ∑ i : Fin k, (i : ℕ) := hsum
  have hm'_id : ∀ i : Fin k, m' i = (i : ℕ) := by
    intro i
    exact (Finset.sum_eq_sum_iff_of_le (fun a _ ↦ nat_le_of_strictMono hm' a)).mp
      hsum_eq.symm i (Finset.mem_univ i) |>.symm
  have hm_lt : ∀ j : Fin k, m j < k := by
    intro j
    have hmem : m j ∈ s := Finset.mem_image_of_mem m (Finset.mem_univ j)
    let i := o.symm ⟨m j, hmem⟩
    have hi : m' i = m j := congrArg Subtype.val (o.apply_symm_apply ⟨m j, hmem⟩)
    rw [← hi, hm'_id i]
    exact i.isLt
  have hbij : Function.Bijective (fun j : Fin k ↦ (⟨m j, hm_lt j⟩ : Fin k)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h ↦ hm (congrArg Fin.val h), rfl⟩
  exact ⟨Equiv.ofBijective _ hbij, fun j ↦ rfl⟩

private lemma generalized_vandermonde_factor_and_eval_one {k : ℕ} (c : Fin k → ℕ) :
    ∃ S : MvPolynomial (Fin k) ℤ,
      (Matrix.of fun i j : Fin k ↦ (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ c j).det =
        (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)) * S ∧
      MvPolynomial.eval (fun _ ↦ (1 : ℤ)) S =
        (Matrix.of fun i j : Fin k ↦ (Nat.choose (c j) i.val : ℤ)).det := by
  classical
  obtain ⟨S, hS⟩ := dvd_det_pow_of_subset c
    (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2)
    (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
  rw [← prod_Ioi_lt_eq_prod_filter (fun a b ↦ (MvPolynomial.X b - MvPolynomial.X a))] at hS
  refine ⟨S, hS, ?_⟩
  let T : Polynomial ℤ := Polynomial.X
  let φ : MvPolynomial (Fin k) ℤ →+* Polynomial ℤ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin k ↦ 1 + Polynomial.C (i : ℤ) * T)
  let N : ℕ := ∑ i : Fin k, (Finset.Ioi i).card
  have hN : N = ∑ i : Fin k, (i : ℕ) := sum_card_Ioi_eq_sum_val k
  have hφ := congrArg φ hS
  have hV_φ : φ (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)) =
      Polynomial.C (Matrix.vandermonde (fun i : Fin k ↦ (i : ℤ))).det * T ^ N := by
    have hfac (i j : Fin k) : φ (MvPolynomial.X j - MvPolynomial.X i) =
        Polynomial.C ((j : ℤ) - (i : ℤ)) * T := by
      simp only [φ, map_sub, MvPolynomial.eval₂Hom_X']
      ring
    rw [map_prod]
    simp_rw [map_prod, hfac, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_pow_eq_pow_sum, ← map_prod, ← Matrix.det_vandermonde]
    rfl
  have hF_φ : φ ((Matrix.of fun i j : Fin k ↦
      (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ c j).det) =
      ∑ m ∈ Fintype.piFinset (fun j : Fin k ↦ Finset.range (c j + 1)),
        Polynomial.C ((∏ j : Fin k, (Nat.choose (c j) (m j) : ℤ)) *
          (Matrix.of fun j i : Fin k ↦ (i : ℤ) ^ (m j)).det) * T ^ (∑ j : Fin k, m j) := by
    rw [RingHom.map_det, ← Matrix.det_transpose]
    let g : Fin k → ℕ → Fin k → Polynomial ℤ := fun j m i ↦
      Polynomial.C ((Nat.choose (c j) m : ℤ) * (i : ℤ) ^ m) * T ^ m
    have hrow (j i : Fin k) :
        (∑ m ∈ Finset.range (c j + 1), g j m) i =
          φ ((MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ c j) := by
      simp only [Finset.sum_apply, g, map_pow]
      have hX : φ (MvPolynomial.X i) = 1 + Polynomial.C (i : ℤ) * T := MvPolynomial.eval₂_X _ _ _
      rw [hX, add_comm (1 : Polynomial ℤ), add_pow]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [one_pow, mul_one, mul_pow, map_mul, map_pow, map_natCast]
      ring
    have hmulti :
        (Matrix.of fun j i : Fin k ↦ (∑ m ∈ Finset.range (c j + 1), g j m) i).det =
          ∑ m ∈ Fintype.piFinset (fun j : Fin k ↦ Finset.range (c j + 1)),
            (Matrix.of fun j i : Fin k ↦ g j (m j) i).det :=
      (Matrix.detRowAlternating (R := Polynomial ℤ) (n := Fin k)).toMultilinearMap
        |>.map_sum_finset (A := fun j : Fin k ↦ Finset.range (c j + 1)) g
    have hmat_eq : (φ.mapMatrix (Matrix.of fun i j : Fin k ↦
          (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ c j))ᵀ =
        Matrix.of fun j i : Fin k ↦ (∑ m ∈ Finset.range (c j + 1), g j m) i := by
      apply Matrix.ext
      intro j i
      simp only [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.of_apply]
      exact (hrow j i).symm
    rw [hmat_eq, hmulti]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    let A : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun j i : Fin k ↦ (i : ℤ) ^ (m j)
    let B : Matrix (Fin k) (Fin k) (Polynomial ℤ) :=
      (Polynomial.C : ℤ →+* Polynomial ℤ).mapMatrix A
    have hmat : (Matrix.of fun j i : Fin k ↦ g j (m j) i) =
        Matrix.of fun j i : Fin k ↦
          (Polynomial.C (Nat.choose (c j) (m j) : ℤ) * T ^ (m j)) * B j i := by
      apply Matrix.ext
      intro j i
      simp only [g, B, A, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        Polynomial.C_mul]
      ring
    have hB_det : B.det = Polynomial.C A.det := (RingHom.map_det Polynomial.C A).symm
    rw [hmat, Matrix.det_mul_column
      (fun j : Fin k ↦ Polynomial.C (Nat.choose (c j) (m j) : ℤ) * T ^ (m j)) B, hB_det]
    simp only [A, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← map_prod]
    rw [map_mul]
    ring
  have hcoeff := congrArg (fun p : Polynomial ℤ ↦ (Polynomial.lcoeff ℤ N) p) hφ
  rw [hF_φ, map_mul, hV_φ, mul_assoc, map_sum] at hcoeff
  change (∑ m ∈ Fintype.piFinset (fun j : Fin k ↦ Finset.range (c j + 1)),
      (Polynomial.C ((∏ j : Fin k, (Nat.choose (c j) (m j) : ℤ)) *
        (Matrix.of fun j i : Fin k ↦ (i : ℤ) ^ (m j)).det) * T ^ (∑ j : Fin k, m j)).coeff N) =
      (Polynomial.C (Matrix.vandermonde (fun i : Fin k ↦ (i : ℤ))).det *
        (T ^ N * φ S)).coeff N at hcoeff
  have hrhs_coeff : (Polynomial.C (Matrix.vandermonde (fun i : Fin k ↦ (i : ℤ))).det *
      (T ^ N * φ S)).coeff N =
      (Matrix.vandermonde (fun i : Fin k ↦ (i : ℤ))).det *
        MvPolynomial.eval (fun _ ↦ (1 : ℤ)) S := by
    rw [Polynomial.coeff_C_mul, mul_comm (T ^ N) (φ S)]
    simp only [T, Polynomial.coeff_mul_X_pow', le_refl, ↓reduceIte, tsub_self,
      Polynomial.coeff_zero_eq_eval_zero]
    have hev : (φ S).eval 0 = MvPolynomial.eval (fun _ ↦ (1 : ℤ)) S := by
      have hcomp : (Polynomial.evalRingHom (0 : ℤ)).comp φ =
          MvPolynomial.eval (fun _ : Fin k ↦ (1 : ℤ)) :=
        MvPolynomial.ringHom_ext (fun n ↦ by simp [φ]) (fun i ↦ by simp [φ, T])
      exact RingHom.congr_fun hcomp S
    rw [hev]
  have hlhs_coeff :
      (∑ m ∈ Fintype.piFinset (fun j : Fin k ↦ Finset.range (c j + 1)),
        (Polynomial.C ((∏ j : Fin k, (Nat.choose (c j) (m j) : ℤ)) *
          (Matrix.of fun j i : Fin k ↦ (i : ℤ) ^ (m j)).det) * T ^ (∑ j : Fin k, m j)).coeff N) =
      (Matrix.of fun i j : Fin k ↦ (Nat.choose (c j) i.val : ℤ)).det *
        (Matrix.vandermonde (fun i : Fin k ↦ (i : ℤ))).det := by
    dsimp only [T]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    let f : (Fin k → ℕ) → ℤ := fun m ↦
      if N = ∑ j : Fin k, m j then
        (∏ j : Fin k, (Nat.choose (c j) (m j) : ℤ)) *
          (Matrix.of fun j i : Fin k ↦ (i : ℤ) ^ (m j)).det
      else 0
    let s₁ : Finset (Fin k → ℕ) :=
      Fintype.piFinset (fun j : Fin k ↦ Finset.range (c j + 1))
    let toFun : Equiv.Perm (Fin k) → (Fin k → ℕ) := fun σ j ↦ (σ j : ℕ)
    let s₂ : Finset (Fin k → ℕ) := Finset.univ.image toFun
    have h_union_left : ∑ m ∈ s₁, f m = ∑ m ∈ s₁ ∪ s₂, f m := by
      refine Finset.sum_subset Finset.subset_union_left fun m _ hm₁ ↦ ?_
      change f m = 0
      dsimp only [f]
      split_ifs with hsum
      · rw [Fintype.mem_piFinset, not_forall] at hm₁
        obtain ⟨j₀, hj₀⟩ := hm₁
        have hc_lt : c j₀ < m j₀ := by
          simp only [Finset.mem_range, not_lt] at hj₀
          omega
        have hprod0 : (∏ j : Fin k, (Nat.choose (c j) (m j) : ℤ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀)
            (by simp [Nat.choose_eq_zero_of_lt hc_lt])
        rw [hprod0, zero_mul]
      · rfl
    have h_union_right : ∑ m ∈ s₂, f m = ∑ m ∈ s₁ ∪ s₂, f m := by
      refine Finset.sum_subset Finset.subset_union_right fun m _ hm₂ ↦ ?_
      change f m = 0
      by_contra hne
      dsimp only [f] at hne
      have hsum : ∑ j : Fin k, m j = ∑ j : Fin k, (j : ℕ) := by
        rw [← hN]
        by_contra hne_sum
        exact hne (by simp [Ne.symm hne_sum])
      have hm_ne : (Matrix.of fun j i : Fin k ↦ (i : ℤ) ^ (m j)).det ≠ 0 := by
        intro hd
        apply hne
        simp [hd]
      have hm_inj : Function.Injective m := fun j₁ j₂ h ↦ by
        by_contra hne_j
        exact hm_ne (Matrix.det_zero_of_row_eq hne_j
          (funext fun i ↦ by simp only [Matrix.of_apply, h]))
      obtain ⟨σ, hσ⟩ := exists_perm_of_injective_sum_eq hm_inj hsum
      have hm_eq : toFun σ = m := funext fun j ↦ (hσ j).symm
      exact hm₂ (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, hm_eq⟩)
    have hsplit : ∑ m ∈ s₁, f m =
        ∑ σ : Equiv.Perm (Fin k),
          (∏ j : Fin k, (Nat.choose (c j) (σ j : ℕ) : ℤ)) *
            (Matrix.of fun j i : Fin k ↦ (i : ℤ) ^ (σ j : ℕ)).det := by
      rw [h_union_left, ← h_union_right, Finset.sum_image]
      · refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hsum_σ : N = ∑ j : Fin k, (toFun σ j) := by
          rw [hN]
          exact (Fintype.sum_equiv σ _ _ fun _ ↦ rfl).symm
        simp only [f, toFun, hsum_σ, ↓reduceIte]
      · intro σ₁ _ σ₂ _ h
        exact Equiv.ext fun j ↦ Fin.ext (congrFun h j)
    change ∑ m ∈ s₁, f m = _
    rw [hsplit]
    have hdet_perm (σ : Equiv.Perm (Fin k)) :
        (Matrix.of fun j i : Fin k ↦ (i : ℤ) ^ (σ j : ℕ)).det =
          ((Equiv.Perm.sign σ : ℤ) : ℤ) *
            (Matrix.vandermonde (fun i : Fin k ↦ (i : ℤ))).det := by
      have hsub : (Matrix.of fun j i : Fin k ↦ (i : ℤ) ^ (σ j : ℕ)) =
          ((Matrix.vandermonde (fun i : Fin k ↦ (i : ℤ)))ᵀ).submatrix σ id := by
        ext j i
        rfl
      rw [hsub, Matrix.det_permute, Matrix.det_transpose]
      rfl
    simp_rw [hdet_perm, ← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.of_apply, Int.cast_id]
    ring
  rw [hlhs_coeff, hrhs_coeff, mul_comm (Matrix.vandermonde (fun i : Fin k ↦ (i : ℤ))).det]
    at hcoeff
  have hv_ne : (Matrix.vandermonde (fun i : Fin k ↦ (i : ℤ))).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr fun a b h ↦ Fin.ext (Int.ofNat.inj h)
  exact mul_right_cancel₀ hv_ne hcoeff.symm

private lemma prod_factorial_mul_det_choose_eq {k : ℕ} (c : Fin k → ℕ) :
    (∏ i : Fin k, (i.val.factorial : ℤ)) *
        (Matrix.of fun i j : Fin k ↦ (Nat.choose (c j) i.val : ℤ)).det =
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((c j : ℤ) - (c i : ℤ)) := by
  have hrow : (∏ i : Fin k, (i.val.factorial : ℤ)) *
        (Matrix.of fun i j : Fin k ↦ (Nat.choose (c j) i.val : ℤ)).det =
      (Matrix.of fun j i : Fin k ↦ (descPochhammer ℤ i.val).eval (c j : ℤ)).det := by
    rw [← Matrix.det_transpose, ← Matrix.det_mul_row (fun i : Fin k ↦ (i.val.factorial : ℤ))]
    congr 1
    ext j i
    simp only [Matrix.of_apply, Matrix.transpose_apply, descPochhammer_eval_eq_descFactorial]
    norm_cast
    exact (Nat.descFactorial_eq_factorial_mul_choose (c j) i.val).symm
  rw [hrow, ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun j : Fin k ↦ (c j : ℤ)) (fun i : Fin k ↦ descPochhammer ℤ i.val)
    (fun i ↦ descPochhammer_natDegree ℤ i.val) (fun i ↦ monic_descPochhammer ℤ i.val),
    Matrix.det_vandermonde]

end FrenkelTaoHelpers

/-! ### Chebotarev's Theorem and Composite Sharpness for the DFT Matrix -/

section ChebotarevDFT

/-- For `d = 0`, `dftMatrix 0` trivially has all minors nonzero (only the empty `0 × 0` minor
exists, with determinant `1`). -/
theorem allMinorsNeZero_dftMatrix_zero : (dftMatrix 0).AllMinorsNeZero := by
  intro k r c
  have : IsEmpty (Fin k) := Function.isEmpty r
  rw [Matrix.det_isEmpty]
  exact one_ne_zero

/-- For `d = 1`, `dftMatrix 1` trivially has all minors nonzero (`det = 1`). -/
theorem allMinorsNeZero_dftMatrix_one : (dftMatrix 1).AllMinorsNeZero := by
  intro k r c
  have hk : k ≤ 1 := by simpa using Fintype.card_le_of_injective r r.injective
  interval_cases k
  · rw [Matrix.det_isEmpty]
    exact one_ne_zero
  · rw [Matrix.det_fin_one, Matrix.submatrix_apply, Subsingleton.elim (r 0) 0,
      Subsingleton.elim (c 0) 0, dftMatrix_apply]
    simp

/-- **Chebotarev's theorem for the DFT matrix**: for every prime `p`, every square submatrix of
`Matrix.dftMatrix p` has nonzero determinant. -/
theorem allMinorsNeZero_dftMatrix_of_prime {p : ℕ} (hp : p.Prime) :
    (dftMatrix p).AllMinorsNeZero := by
  rw [allMinorsNeZero_iff_strictMono]
  intro k r c hr hc
  let ω : ℂ := Complex.exp (-2 * Real.pi * Complex.I / (p : ℂ))
  have hω_eq : ω = (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)))⁻¹ := by
    rw [← Complex.exp_neg]
    dsimp only [ω]
    congr 1
    ring
  have hω : IsPrimitiveRoot ω p := by
    rw [hω_eq]
    exact (Complex.isPrimitiveRoot_exp p hp.ne_zero).inv
  have hsqrt_ne : ((Real.sqrt p : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)).ne')
  have hsub : (dftMatrix p).submatrix r c =
      ((Real.sqrt p : ℂ)⁻¹) • Matrix.of (fun i j : Fin k ↦ ω ^ ((r i).val * (c j).val)) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      dftMatrix_apply, ω, ← Complex.exp_natCast_mul]
    congr 2
    push_cast
    ring
  rw [hsub, Matrix.det_smul, Fintype.card_fin]
  refine mul_ne_zero (pow_ne_zero k hsqrt_ne) ?_
  intro hdet
  obtain ⟨S, hS_eq, hS_eval⟩ :=
    generalized_vandermonde_factor_and_eval_one (fun j : Fin k ↦ (c j).val)
  let ψ : MvPolynomial (Fin k) ℤ →+* ℂ :=
    (MvPolynomial.aeval (fun i : Fin k ↦ ω ^ (r i).val)).toRingHom
  have hψ := congrArg ψ hS_eq
  have hlhs : ψ ((Matrix.of fun i j : Fin k ↦
      (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ (c j).val).det) =
      (Matrix.of fun i j : Fin k ↦ ω ^ ((r i).val * (c j).val)).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ψ,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, MvPolynomial.aeval_X, ← pow_mul]
  rw [hlhs, hdet, map_mul, map_prod] at hψ
  have hV_ne : (∏ i : Fin k, ψ (∏ j ∈ Finset.Ioi i,
      (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin k) ℤ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro j hj
    simp only [map_sub, ψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
      sub_ne_zero]
    intro heq
    have hij_val : (r j).val = (r i).val :=
      hω.pow_inj (r j).isLt (r i).isLt heq
    exact (Finset.mem_Ioi.mp hj).ne' (hr.injective (Fin.ext hij_val))
  have hψS : ψ S = 0 := (mul_eq_zero.mp hψ.symm).resolve_left hV_ne
  let sPoly : Polynomial ℤ := MvPolynomial.eval₂ Polynomial.C (fun i ↦ Polynomial.X ^ (r i).val) S
  have hsPoly_ω : Polynomial.aeval ω sPoly = 0 := by
    have hcomp : (Polynomial.aeval (R := ℤ) ω).toRingHom.comp
        (MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin k ↦ Polynomial.X ^ (r i).val)) = ψ :=
      MvPolynomial.ringHom_ext (fun n ↦ by simp [ψ]) (fun i ↦ by simp [ψ])
    change ((Polynomial.aeval (R := ℤ) ω).toRingHom.comp
      (MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin k ↦ Polynomial.X ^ (r i).val))) S = 0
    rw [hcomp]
    exact hψS
  have hcyc_dvd : Polynomial.cyclotomic p ℤ ∣ sPoly := by
    rw [Polynomial.cyclotomic_eq_minpoly hω hp.pos]
    exact minpoly.isIntegrallyClosed_dvd (hω.isIntegral hp.pos) hsPoly_ω
  have hcyc_one : (Polynomial.cyclotomic p ℤ).eval 1 = (p : ℤ) := by
    have : Fact p.Prime := ⟨hp⟩
    rw [Polynomial.cyclotomic_prime, Polynomial.eval_finsetSum]
    simp
  have hsPoly_one : sPoly.eval 1 = MvPolynomial.eval (fun _ ↦ (1 : ℤ)) S := by
    have hcomp : (Polynomial.evalRingHom (1 : ℤ)).comp
        (MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin k ↦ Polynomial.X ^ (r i).val)) =
        MvPolynomial.eval (fun _ : Fin k ↦ (1 : ℤ)) :=
      MvPolynomial.ringHom_ext (fun n ↦ by simp) (fun i ↦ by simp)
    exact RingHom.congr_fun hcomp S
  have hp_dvd_S : (p : ℤ) ∣ MvPolynomial.eval (fun _ ↦ (1 : ℤ)) S := by
    rw [← hcyc_one, ← hsPoly_one]
    exact map_dvd (Polynomial.evalRingHom 1) hcyc_dvd
  have hp_dvd_prod : (p : ℤ) ∣
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (((c j).val : ℤ) - ((c i).val : ℤ)) := by
    rw [← prod_factorial_mul_det_choose_eq (fun j ↦ (c j).val), ← hS_eval]
    exact dvd_mul_of_dvd_right hp_dvd_S _
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [Prime.dvd_finsetProd_iff hp_int] at hp_dvd_prod
  obtain ⟨i, _, hi⟩ := hp_dvd_prod
  rw [Prime.dvd_finsetProd_iff hp_int] at hi
  obtain ⟨j, hj, hdvd⟩ := hi
  have hij : i < j := Finset.mem_Ioi.mp hj
  have hci_lt_j : (c i).val < (c j).val := hc hij
  have hdiff_pos : (0 : ℤ) < ((c j).val : ℤ) - ((c i).val : ℤ) := by omega
  have hle : (p : ℤ) ≤ ((c j).val : ℤ) - ((c i).val : ℤ) := Int.le_of_dvd hdiff_pos hdvd
  have hcj_lt : (c j).val < p := (c j).isLt
  omega

/-- Composite converse: for every nonprime `d ≥ 2`, `Matrix.dftMatrix d` has a singular `2 × 2`
submatrix and hence fails `Matrix.AllMinorsNeZero`. -/
theorem not_allMinorsNeZero_dftMatrix_of_not_prime {d : ℕ} (hd : 2 ≤ d) (hnp : ¬ d.Prime) :
    ¬ (dftMatrix d).AllMinorsNeZero := by
  obtain ⟨a, hadvd, ha2, had⟩ := Nat.exists_dvd_of_not_prime2 hd hnp
  let b : ℕ := d / a
  have hab : a * b = d := Nat.mul_div_cancel' hadvd
  have hb_pos : 0 < b := Nat.div_pos had.le (by omega)
  have hb_lt : b < d := by nlinarith
  let r : Fin 2 ↪ Fin d :=
    ⟨fun i ↦ if i = 0 then ⟨0, by omega⟩ else ⟨a, had⟩, fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso
        have hval := congrArg Fin.val hij
        dsimp at hval
        omega
      · exfalso
        have hval := congrArg Fin.val hij
        dsimp at hval
        omega
      · rfl⟩
  let c : Fin 2 ↪ Fin d :=
    ⟨fun j ↦ if j = 0 then ⟨0, by omega⟩ else ⟨b, hb_lt⟩, fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso
        have hval := congrArg Fin.val hij
        dsimp at hval
        omega
      · exfalso
        have hval := congrArg Fin.val hij
        dsimp at hval
        omega
      · rfl⟩
  intro hAll
  refine hAll 2 r c ?_
  have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrow : ((dftMatrix d).submatrix r c) 0 = ((dftMatrix d).submatrix r c) 1 := by
    ext j
    fin_cases j
    · simp [r, c, dftMatrix_apply]
    · change dftMatrix d ⟨0, by omega⟩ ⟨b, hb_lt⟩ = dftMatrix d ⟨a, had⟩ ⟨b, hb_lt⟩
      rw [dftMatrix_apply, dftMatrix_apply]
      have hexp0 : Complex.exp (-2 * Real.pi * Complex.I * ((⟨0, by omega⟩ : Fin d) : ℂ) *
          ((⟨b, hb_lt⟩ : Fin d) : ℂ) / (d : ℂ)) = 1 := by
        simp
      have hexp1 : Complex.exp (-2 * Real.pi * Complex.I * ((⟨a, had⟩ : Fin d) : ℂ) *
          ((⟨b, hb_lt⟩ : Fin d) : ℂ) / (d : ℂ)) = 1 := by
        have habc : (a : ℂ) * (b : ℂ) = (d : ℂ) := by exact_mod_cast hab
        have harg : -2 * Real.pi * Complex.I * ((⟨a, had⟩ : Fin d) : ℂ) *
            ((⟨b, hb_lt⟩ : Fin d) : ℂ) / (d : ℂ) =
            ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          calc -2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (d : ℂ)
              = -2 * Real.pi * Complex.I * ((a : ℂ) * (b : ℂ)) / (d : ℂ) := by ring
            _ = -2 * Real.pi * Complex.I * (d : ℂ) / (d : ℂ) := by rw [habc]
            _ = ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
                field_simp [hdne]
                ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      rw [hexp0, hexp1]
  exact Matrix.det_zero_of_row_eq (by decide : (0 : Fin 2) ≠ 1) hrow

/-- **Full prime characterization of DFT minor invertibility**: for `2 ≤ d`, `Matrix.dftMatrix d`
has all minors nonzero if and only if `d` is prime. -/
theorem allMinorsNeZero_dftMatrix_iff {d : ℕ} (hd : 2 ≤ d) :
    (dftMatrix d).AllMinorsNeZero ↔ d.Prime :=
  ⟨fun h ↦ by_contra fun hnp ↦ not_allMinorsNeZero_dftMatrix_of_not_prime hd hnp h,
   fun hp ↦ allMinorsNeZero_dftMatrix_of_prime hp⟩

end ChebotarevDFT

/-! ### Low-Order Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive `d = 2` witness: the `2 × 2` unitary DFT matrix has all minors nonzero. -/
theorem allMinorsNeZero_dftMatrix_finTwo : (dftMatrix 2).AllMinorsNeZero :=
  allMinorsNeZero_dftMatrix_of_prime Nat.prime_two

/-- Positive `d = 3` witness: the `3 × 3` unitary DFT matrix has all minors nonzero. -/
theorem allMinorsNeZero_dftMatrix_finThree : (dftMatrix 3).AllMinorsNeZero :=
  allMinorsNeZero_dftMatrix_of_prime Nat.prime_three

/-- Negative `d = 4` witness: the composite `4 × 4` unitary DFT matrix fails `AllMinorsNeZero`. -/
theorem not_allMinorsNeZero_dftMatrix_finFour : ¬ (dftMatrix 4).AllMinorsNeZero :=
  not_allMinorsNeZero_dftMatrix_of_not_prime (by decide) (by decide)

end Witnesses

end Matrix
