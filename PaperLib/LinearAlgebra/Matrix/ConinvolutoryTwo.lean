/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.Coninvolutory
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import PaperLib.LinearAlgebra.Matrix.JordanNormalForm
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Fitting–Sylvester Decomposition and the Abara–Merino–Paras Theorem

This module builds on complex Jordan normal form (`PaperLib.LinearAlgebra.Matrix.JordanNormalForm`)
and the basic theory of coninvolutory matrices (`PaperLib.LinearAlgebra.Matrix.Coninvolutory`) to
establish:

1. The Fitting eigenvalue-$1$ block decomposition of any $A \in \mathrm{GL}_n(\mathbb{C})$ into an
   invertible block $T$ with $1 \notin \sigma(T)$ and a unipotent block $U$, together with the
   corresponding Sylvester intertwining vanishing lemmas over arbitrary rings.
2. Kernel-power dimension formulas for shifted Jordan matrices and the Jordan-block multiplicity
   pairing of $c$-reversible matrices in $\mathrm{GL}_n(\mathbb{C})$.
3. The Abara–Merino–Paras theorem (2007): a complex matrix $A \in M_n(\mathbb{C})$ is
   $c$-reversible in $\mathrm{GL}_n(\mathbb{C})$ if and only if it is strongly $c$-reversible, if
   and only if it is a product of two coninvolutory matrices.
4. Concrete non-vacuity witnesses for unit-modulus Jordan blocks and reciprocal diagonal pairs.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

- **Jordan shifts, nilpotence, Fitting decomposition, and Sylvester vanishing**:
  `PaperLib.Matrix.jordanBlock_sub_smul`, `PaperLib.Matrix.jordanMatrix_sub_smul_one`,
  `PaperLib.Matrix.isNilpotent_jordanMatrix_zero`,
  `PaperLib.Matrix.exists_isConj_fromBlocks_no_eig_one_unipotent`,
  `PaperLib.Matrix.eq_zero_of_mul_eq_mul_of_isUnit_sub_one_of_isNilpotent_sub_one`,
  `PaperLib.Matrix.eq_zero_of_mul_eq_mul_of_isNilpotent_sub_one_of_isUnit_sub_one`.
- **Jordan kernel-power dimensions and elementary strongly $c$-reversible blocks**:
  `PaperLib.Matrix.finrank_ker_pow_jordanMatrix_sub_smul_one`,
  `PaperLib.Matrix.exists_isConj_inv_map_star_jordanMatrix`,
  `PaperLib.Matrix.isStronglyConjReversible_jordanBlock_of_norm_eq_one`,
  `PaperLib.Matrix.isStronglyConjReversible_fromBlocks_jordanBlock_pair`.
- **Abara–Merino–Paras theorem**:
  `PaperLib.Matrix.card_jordanBlock_eq_of_isConjReversible`,
  `PaperLib.Matrix.isStronglyConjReversible_jordanMatrix_of_card_eq`,
  `PaperLib.Matrix.isConjReversible_iff_isStronglyConjReversible`,
  `PaperLib.Matrix.isConjReversible_iff_isProdConinvolutory_two`.
- **Concrete non-vacuity witnesses**:
  `PaperLib.Matrix.isStronglyConjReversible_jordanBlock_I_two`,
  `PaperLib.Matrix.isProdConinvolutory_two_diag_two_half`.

## References

- M. N. M. Abara, D. I. Merino, and A. T. Paras, *Skew-coninvolutory matrices*, Linear Algebra Appl.
  **426** (2007), no. 2–3, 540–557, doi:10.1016/j.laa.2007.05.037.
- Y. Hong and R. A. Horn, *A canonical form for matrices under consimilarity*, Linear Algebra Appl.
  **102** (1988), 143–168, doi:10.1016/0024-3795(88)90324-2.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  doi:10.1017/cbo9781139020411.
* Sandipan Dutta, Krishnendu Gongopadhyay, Rahul Mondal, *On the Product of Coninvolutory Affine
  Transformations*, arXiv:2603.10719 (2026) (source licensed under CC BY 4.0).

## Tags

coninvolutory matrix, c-reversible matrix, strongly c-reversible matrix, Jordan normal form,
Fitting decomposition, Sylvester equation, Abara–Merino–Paras theorem
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Private entrywise conjugation, reindexing, and Jordan-block splitting helpers -/

section PrivateHelpers

private lemma map_star_inv {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : IsUnit A) : A⁻¹.map star = (A.map star)⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [Complex.star_def, ← Matrix.map_mul (f := starRingEnd ℂ), Matrix.mul_nonsing_inv A hdet,
    Matrix.map_one _ (map_zero _) (map_one _)]

private lemma inv_star_eq_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : (star z)⁻¹ = z := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hmul : z * star z = 1 := by
    have h1 : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj z
    rw [h1, hz]
    norm_num
  have hstar_ne : star z ≠ 0 := star_ne_zero.mpr hz_ne
  exact mul_right_cancel₀ hstar_ne ((inv_mul_cancel₀ hstar_ne).trans hmul.symm)

private lemma jordanMatrix_split {r r₁ r₂ m m₁ m₂ : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e₀ : (Σ b : Fin r, Fin (s b)) ≃ Fin m) (ePart : (Fin r₁ ⊕ Fin r₂) ≃ Fin r)
    (e₁ : (Σ b : Fin r₁, Fin (s (ePart (Sum.inl b)))) ≃ Fin m₁)
    (e₂ : (Σ b : Fin r₂, Fin (s (ePart (Sum.inr b)))) ≃ Fin m₂) :
    ∃ e : (Fin m₁ ⊕ Fin m₂) ≃ Fin m,
      jordanMatrix μ s e₀ =
        (Matrix.fromBlocks
          (jordanMatrix (fun b ↦ μ (ePart (Sum.inl b))) (fun b ↦ s (ePart (Sum.inl b))) e₁)
          0 0
          (jordanMatrix (fun b ↦ μ (ePart (Sum.inr b))) (fun b ↦ s (ePart (Sum.inr b))) e₂)).reindex
          e e := by
  let eSum : ((Σ b : Fin r₁, Fin (s (ePart (Sum.inl b)))) ⊕
      (Σ b : Fin r₂, Fin (s (ePart (Sum.inr b))))) ≃
      (Σ x : Fin r₁ ⊕ Fin r₂, Fin (s (ePart x))) :=
    (Equiv.sumSigmaDistrib (fun x ↦ Fin (s (ePart x)))).symm
  let e : (Fin m₁ ⊕ Fin m₂) ≃ Fin m :=
    ((e₁.symm.sumCongr e₂.symm).trans eSum).trans ((Equiv.sigmaCongrLeft ePart).trans e₀)
  have hL (b : Fin r₁) (p : Fin (s (ePart (Sum.inl b)))) :
      e (Sum.inl (e₁ ⟨b, p⟩)) = e₀ ⟨ePart (Sum.inl b), p⟩ := by simp [e, eSum]
  have hR (b : Fin r₂) (p : Fin (s (ePart (Sum.inr b)))) :
      e (Sum.inr (e₂ ⟨b, p⟩)) = e₀ ⟨ePart (Sum.inr b), p⟩ := by simp [e, eSum]
  refine ⟨e, ?_⟩
  ext i j
  obtain ⟨x, rfl⟩ := e.surjective i
  obtain ⟨y, rfl⟩ := e.surjective j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  rcases x with x₁ | x₂ <;> rcases y with y₁ | y₂
  · obtain ⟨⟨b₁, p₁⟩, rfl⟩ := e₁.surjective x₁
    obtain ⟨⟨b₂, p₂⟩, rfl⟩ := e₁.surjective y₁
    rw [hL, hL, Matrix.fromBlocks_apply₁₁]
    rcases eq_or_ne b₁ b₂ with rfl | hb
    · rw [jordanMatrix_apply_equiv, jordanMatrix_apply_equiv]
    · exact (jordanMatrix_apply_equiv_of_ne μ s e₀ (fun h ↦ hb (Sum.inl.inj (ePart.injective h)))
        p₁ p₂).trans (jordanMatrix_apply_equiv_of_ne _ _ e₁ hb p₁ p₂).symm
  · obtain ⟨⟨b₁, p₁⟩, rfl⟩ := e₁.surjective x₁
    obtain ⟨⟨b₂, p₂⟩, rfl⟩ := e₂.surjective y₂
    rw [hL, hR, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    exact jordanMatrix_apply_equiv_of_ne μ s e₀
      (fun h ↦ by cases ePart.injective h) p₁ p₂
  · obtain ⟨⟨b₁, p₁⟩, rfl⟩ := e₂.surjective x₂
    obtain ⟨⟨b₂, p₂⟩, rfl⟩ := e₁.surjective y₁
    rw [hR, hL, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact jordanMatrix_apply_equiv_of_ne μ s e₀
      (fun h ↦ by cases ePart.injective h) p₁ p₂
  · obtain ⟨⟨b₁, p₁⟩, rfl⟩ := e₂.surjective x₂
    obtain ⟨⟨b₂, p₂⟩, rfl⟩ := e₂.surjective y₂
    rw [hR, hR, Matrix.fromBlocks_apply₂₂]
    rcases eq_or_ne b₁ b₂ with rfl | hb
    · rw [jordanMatrix_apply_equiv, jordanMatrix_apply_equiv]
    · exact (jordanMatrix_apply_equiv_of_ne μ s e₀ (fun h ↦ hb (Sum.inr.inj (ePart.injective h)))
        p₁ p₂).trans (jordanMatrix_apply_equiv_of_ne _ _ e₂ hb p₁ p₂).symm

end PrivateHelpers

/-! ### 2. Fitting eigenvalue-1 decomposition and Sylvester intertwining vanishing -/

section FittingSylvester

/-- Subtracting a scalar multiple `μ • 1` from a Jordan block shifts its diagonal eigenvalue
from `lam` to `lam - μ`. -/
theorem jordanBlock_sub_smul (lam μ : ℂ) (m : ℕ) :
    jordanBlock lam m - μ • (1 : Matrix (Fin m) (Fin m) ℂ) = jordanBlock (lam - μ) m := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, jordanBlock_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Subtracting `lam • 1` from a `jordanMatrix` shifts every block eigenvalue `μ b` to
`μ b - lam`. -/
theorem jordanMatrix_sub_smul_one {r m : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) (lam : ℂ) :
    jordanMatrix μ s e - lam • (1 : Matrix (Fin m) (Fin m) ℂ) =
      jordanMatrix (fun b ↦ μ b - lam) s e := by
  ext i j
  obtain ⟨⟨b₁, p₁⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨b₂, p₂⟩, rfl⟩ := e.surjective j
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rcases eq_or_ne b₁ b₂ with rfl | hb
  · rw [jordanMatrix_apply_equiv, jordanMatrix_apply_equiv]
    by_cases hp : p₁ = p₂
    · subst hp
      simp [jordanBlock_apply]
    · have hne : e ⟨b₁, p₁⟩ ≠ e ⟨b₁, p₂⟩ := fun h ↦
        hp (eq_of_heq (Sigma.mk.inj (e.injective h)).2)
      simp [hp, hne, jordanBlock_apply]
  · have hne : e ⟨b₁, p₁⟩ ≠ e ⟨b₂, p₂⟩ := fun h ↦
      hb (congrArg Sigma.fst (e.injective h))
    rw [jordanMatrix_apply_equiv_of_ne μ s e hb,
      jordanMatrix_apply_equiv_of_ne (fun b ↦ μ b - lam) s e hb, ite_eq_right hne, mul_zero,
      sub_zero]

/-- Any `jordanMatrix` whose block eigenvalues are all `0` is nilpotent. -/
theorem isNilpotent_jordanMatrix_zero {r m : ℕ} (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) :
    IsNilpotent (jordanMatrix (fun _ ↦ 0) s e) := by
  let K : ℕ := Finset.univ.sup s
  refine ⟨K, ?_⟩
  let φ := Matrix.reindexAlgEquiv ℂ ℂ e
  rw [jordanMatrix_eq_reindex_blockDiagonal']
  change (φ (Matrix.blockDiagonal' fun b : Fin r ↦ jordanBlock 0 (s b))) ^ K = 0
  rw [← map_pow, ← Matrix.blockDiagonal'_pow]
  have hzero : ((fun b : Fin r ↦ jordanBlock 0 (s b)) ^ K) = 0 := by
    funext b
    rw [Pi.pow_apply, Pi.zero_apply]
    exact pow_eq_zero_of_le (Finset.le_sup (Finset.mem_univ b)) (jordanBlock_zero_pow_self (s b))
  rw [hzero, Matrix.blockDiagonal'_zero, map_zero]

/-- **Fitting eigenvalue-$1$ block decomposition**: every invertible matrix `A ∈ GL n ℂ` is
conjugate in `GL n ℂ` to a block-diagonal matrix `fromBlocks T.val 0 0 U.val` (reindexed along an
equivalence `(Fin m₁ ⊕ Fin m₂) ≃ Fin n`) where `T - 1` is invertible and `U - 1` is nilpotent. -/
theorem exists_isConj_fromBlocks_no_eig_one_unipotent {n : ℕ}
    (A : GeneralLinearGroup (Fin n) ℂ) :
    ∃ (m₁ m₂ : ℕ) (e : (Fin m₁ ⊕ Fin m₂) ≃ Fin n)
      (T : GeneralLinearGroup (Fin m₁) ℂ) (U : GeneralLinearGroup (Fin m₂) ℂ)
      (P : GeneralLinearGroup (Fin n) ℂ),
      IsUnit (T.val - 1) ∧ IsNilpotent (U.val - 1) ∧
      P.val * A.val * P⁻¹.val = (Matrix.fromBlocks T.val 0 0 U.val).reindex e e := by
  -- Step 1: Conjugate `A.1` into Jordan normal form with all block eigenvalues nonzero.
  obtain ⟨r, μ, s, e₀, P, hs, hP⟩ := exists_isConj_jordanMatrix A.val
  have hJunit : IsUnit (jordanMatrix μ s e₀) := by
    rw [← hP]
    exact (P.isUnit.mul A.isUnit).mul P⁻¹.isUnit
  have hμ : ∀ b, μ b ≠ 0 := (isUnit_jordanMatrix_iff hs e₀).mp hJunit
  classical
  -- Step 2: Partition Jordan block indices into `μ b ≠ 1` (`I₁`) and `μ b = 1` (`I₂`).
  let I₁ := {b : Fin r // μ b ≠ 1}
  let I₂ := {b : Fin r // μ b = 1}
  let r₁ : ℕ := Fintype.card I₁
  let r₂ : ℕ := Fintype.card I₂
  let σ₁ : Fin r₁ ≃ I₁ := (Fintype.equivFin I₁).symm
  let σ₂ : Fin r₂ ≃ I₂ := (Fintype.equivFin I₂).symm
  let ePart : (Fin r₁ ⊕ Fin r₂) ≃ Fin r :=
    { toFun := Sum.elim (fun b ↦ (σ₁ b).val) (fun b ↦ (σ₂ b).val)
      invFun := fun b ↦
        if h : μ b = 1 then Sum.inr (σ₂.symm ⟨b, h⟩) else Sum.inl (σ₁.symm ⟨b, h⟩)
      left_inv := fun x ↦ by
        rcases x with b | b
        · simp [(σ₁ b).property]
        · simp [(σ₂ b).property]
      right_inv := fun b ↦ by
        by_cases h : μ b = 1 <;> simp [h] }
  -- Step 3: Build invertible Jordan blocks `T` (eigenvalues `≠ 1`) and `U` (eigenvalues `= 1`).
  let μ₁ : Fin r₁ → ℂ := fun b ↦ μ (ePart (Sum.inl b))
  let s₁ : Fin r₁ → ℕ := fun b ↦ s (ePart (Sum.inl b))
  let μ₂ : Fin r₂ → ℂ := fun b ↦ μ (ePart (Sum.inr b))
  let s₂ : Fin r₂ → ℕ := fun b ↦ s (ePart (Sum.inr b))
  let m₁ : ℕ := Fintype.card (Σ b : Fin r₁, Fin (s₁ b))
  let m₂ : ℕ := Fintype.card (Σ b : Fin r₂, Fin (s₂ b))
  let e₁ : (Σ b : Fin r₁, Fin (s₁ b)) ≃ Fin m₁ := Fintype.equivFin _
  let e₂ : (Σ b : Fin r₂, Fin (s₂ b)) ≃ Fin m₂ := Fintype.equivFin _
  let Tmat : Matrix (Fin m₁) (Fin m₁) ℂ := jordanMatrix μ₁ s₁ e₁
  let Umat : Matrix (Fin m₂) (Fin m₂) ℂ := jordanMatrix μ₂ s₂ e₂
  have hTunit : IsUnit Tmat :=
    (isUnit_jordanMatrix_iff (fun b ↦ hs (ePart (Sum.inl b))) e₁).mpr
      (fun b ↦ hμ (ePart (Sum.inl b)))
  have hUunit : IsUnit Umat :=
    (isUnit_jordanMatrix_iff (fun b ↦ hs (ePart (Sum.inr b))) e₂).mpr
      (fun b ↦ hμ (ePart (Sum.inr b)))
  let T : GeneralLinearGroup (Fin m₁) ℂ := hTunit.unit
  let U : GeneralLinearGroup (Fin m₂) ℂ := hUunit.unit
  -- Step 4: Verify `IsUnit (T - 1)`, `IsNilpotent (U - 1)`, and split the Jordan matrix.
  have hTsub : IsUnit (T.val - 1) := by
    change IsUnit (Tmat - 1)
    rw [show Tmat - (1 : Matrix (Fin m₁) (Fin m₁) ℂ) = Tmat - (1 : ℂ) • 1 by simp,
      jordanMatrix_sub_smul_one, isUnit_jordanMatrix_iff (fun b ↦ hs (ePart (Sum.inl b))) e₁]
    intro b
    exact sub_ne_zero.mpr (σ₁ b).property
  have hUsub : IsNilpotent (U.val - 1) := by
    change IsNilpotent (Umat - 1)
    rw [show Umat - (1 : Matrix (Fin m₂) (Fin m₂) ℂ) = Umat - (1 : ℂ) • 1 by simp,
      jordanMatrix_sub_smul_one]
    have hzero : (fun b : Fin r₂ ↦ μ₂ b - 1) = fun _ ↦ 0 := by
      funext b
      exact sub_eq_zero.mpr (σ₂ b).property
    rw [hzero]
    exact isNilpotent_jordanMatrix_zero s₂ e₂
  obtain ⟨e, he⟩ := jordanMatrix_split μ s e₀ ePart e₁ e₂
  exact ⟨m₁, m₂, e, T, U, P, hTsub, hUsub, hP.trans he⟩

/-- **Sylvester intertwining vanishing (left unit, right unipotent)**: if `M - 1` is a unit,
`U - 1` is nilpotent, and `X * U = M * X`, then `X = 0`. -/
theorem eq_zero_of_mul_eq_mul_of_isUnit_sub_one_of_isNilpotent_sub_one
    {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Ring R]
    {M : Matrix m m R} {U : Matrix n n R} {X : Matrix m n R}
    (hM : IsUnit (M - 1)) (hU : IsNilpotent (U - 1)) (hX : X * U = M * X) :
    X = 0 := by
  have hsub : (M - 1) * X = X * (U - 1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hX]
  have hpow : ∀ k : ℕ, (M - 1) ^ k * X = X * (U - 1) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc (M - 1) ^ (k + 1) * X
          = ((M - 1) ^ k * (M - 1)) * X := by rw [pow_succ]
        _ = (M - 1) ^ k * ((M - 1) * X) := by rw [Matrix.mul_assoc]
        _ = (M - 1) ^ k * (X * (U - 1)) := by rw [hsub]
        _ = ((M - 1) ^ k * X) * (U - 1) := by rw [← Matrix.mul_assoc]
        _ = (X * (U - 1) ^ k) * (U - 1) := by rw [ih]
        _ = X * (U - 1) ^ (k + 1) := by rw [Matrix.mul_assoc, ← pow_succ]
  rcases hU with ⟨k, hk⟩
  obtain ⟨V, hV⟩ := (hM.pow k).exists_left_inv
  calc X = 1 * X := (Matrix.one_mul X).symm
    _ = (V * (M - 1) ^ k) * X := by rw [hV]
    _ = V * ((M - 1) ^ k * X) := by rw [Matrix.mul_assoc]
    _ = V * (X * (U - 1) ^ k) := by rw [hpow k]
    _ = 0 := by rw [hk, Matrix.mul_zero, Matrix.mul_zero]

/-- **Sylvester intertwining vanishing (left unipotent, right unit)**: if `N - 1` is nilpotent,
`T - 1` is a unit, and `Y * T = N * Y`, then `Y = 0`. -/
theorem eq_zero_of_mul_eq_mul_of_isNilpotent_sub_one_of_isUnit_sub_one
    {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Ring R]
    {N : Matrix m m R} {T : Matrix n n R} {Y : Matrix m n R}
    (hN : IsNilpotent (N - 1)) (hT : IsUnit (T - 1)) (hY : Y * T = N * Y) :
    Y = 0 := by
  have hsub : Y * (T - 1) = (N - 1) * Y := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hY]
  have hpow : ∀ k : ℕ, Y * (T - 1) ^ k = (N - 1) ^ k * Y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc Y * (T - 1) ^ (k + 1)
          = Y * ((T - 1) ^ k * (T - 1)) := by rw [pow_succ]
        _ = (Y * (T - 1) ^ k) * (T - 1) := by rw [← Matrix.mul_assoc]
        _ = ((N - 1) ^ k * Y) * (T - 1) := by rw [ih]
        _ = (N - 1) ^ k * (Y * (T - 1)) := by rw [Matrix.mul_assoc]
        _ = (N - 1) ^ k * ((N - 1) * Y) := by rw [hsub]
        _ = (N - 1) ^ (k + 1) * Y := by rw [← Matrix.mul_assoc, ← pow_succ]
  rcases hN with ⟨k, hk⟩
  obtain ⟨W, hW⟩ := (hT.pow k).exists_right_inv
  calc Y = Y * 1 := (Matrix.mul_one Y).symm
    _ = Y * ((T - 1) ^ k * W) := by rw [hW]
    _ = (Y * (T - 1) ^ k) * W := by rw [← Matrix.mul_assoc]
    _ = ((N - 1) ^ k * Y) * W := by rw [hpow k]
    _ = 0 := by rw [hk, Matrix.zero_mul, Matrix.zero_mul]

end FittingSylvester

/-! ### 3. Kernel-power dimensions and elementary strongly $c$-reversible blocks -/

section JordanKernelsAndBlocks

private lemma finrank_ker_pow_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (M : Matrix α α ℂ) (k : ℕ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (M.reindex e e) ^ k)) =
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' M ^ k)) := by
  let φ := Matrix.reindexAlgEquiv ℂ ℂ e
  have hpow : (M.reindex e e) ^ k = (M ^ k).reindex e e := (map_pow φ M k).symm
  have hmulVec (v : β → ℂ) (x : α) :
      ((M ^ k).reindex e e).mulVec v (e x) = (M ^ k).mulVec (v ∘ e) x := by
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Function.comp_apply]
    have hcomp := Equiv.sum_comp e fun y : β ↦ (M ^ k) x (e.symm y) * v y
    simpa only [Equiv.symm_apply_apply] using hcomp.symm
  have hmem (v : β → ℂ) :
      v ∈ LinearMap.ker (Matrix.toLin' (M.reindex e e) ^ k) ↔
        v ∘ e ∈ LinearMap.ker (Matrix.toLin' M ^ k) := by
    change v ∈ LinearMap.ker ((M.reindex e e).mulVecLin ^ k) ↔
      v ∘ e ∈ LinearMap.ker (M.mulVecLin ^ k)
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← Matrix.mulVecLin_pow, ← Matrix.mulVecLin_pow, hpow,
      Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    constructor
    · intro hv
      ext x
      rw [← hmulVec v x, hv]
      rfl
    · intro hv
      ext y
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [hmulVec v x, hv]
      rfl
  let ψ : LinearMap.ker (Matrix.toLin' (M.reindex e e) ^ k) ≃ₗ[ℂ]
      LinearMap.ker (Matrix.toLin' M ^ k) :=
    { toFun := fun v ↦ ⟨v.val ∘ e, (hmem v.val).mp v.property⟩
      invFun := fun w ↦ ⟨w.val ∘ e.symm, (hmem _).mpr (by
        have hcomp : (w.val ∘ e.symm) ∘ e = w.val := by ext x; simp
        rw [hcomp]
        exact w.property)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ Subtype.ext (funext fun y ↦ by simp)
      right_inv := fun w ↦ Subtype.ext (funext fun x ↦ by simp) }
  exact ψ.finrank_eq

/-- The kernel dimension of `(toLin' (jordanMatrix μ s e - lam • 1)) ^ k` equals the sum of
`min k (s b)` over all Jordan blocks `b` with eigenvalue `μ b = lam`. -/
theorem finrank_ker_pow_jordanMatrix_sub_smul_one {r m : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) (lam : ℂ) (k : ℕ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (jordanMatrix μ s e - lam • 1) ^ k)) =
      ∑ b ∈ Finset.univ.filter (fun b : Fin r ↦ μ b = lam), min k (s b) := by
  classical
  -- Step 1: Shift block eigenvalues and drop the ambient reindexing via `finrank_ker_pow_reindex`.
  let D : ∀ b : Fin r, Matrix (Fin (s b)) (Fin (s b)) ℂ :=
    fun b ↦ jordanBlock (μ b - lam) (s b)
  rw [jordanMatrix_sub_smul_one, jordanMatrix_eq_reindex_blockDiagonal', finrank_ker_pow_reindex]
  -- Step 2: Identify the kernel of `(Matrix.blockDiagonal' D) ^ k` with the blockwise product.
  have hmulVec (v : (Σ b : Fin r, Fin (s b)) → ℂ) (b : Fin r) (i : Fin (s b)) :
      (Matrix.blockDiagonal' D ^ k).mulVec v ⟨b, i⟩ =
        (D b ^ k).mulVec (fun p ↦ v ⟨b, p⟩) i := by
    rw [← Matrix.blockDiagonal'_pow, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
    rw [Finset.sum_eq_single b]
    · simp [Matrix.mulVec, dotProduct]
    · intro c _ hcb
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hcb), zero_mul]
    · intro hb
      exact (hb (Finset.mem_univ b)).elim
  have hmem (v : (Σ b : Fin r, Fin (s b)) → ℂ) :
      v ∈ LinearMap.ker (Matrix.toLin' (Matrix.blockDiagonal' D) ^ k) ↔
        ∀ b : Fin r, (fun p ↦ v ⟨b, p⟩) ∈ LinearMap.ker (Matrix.toLin' (D b) ^ k) := by
    change v ∈ LinearMap.ker ((Matrix.blockDiagonal' D).mulVecLin ^ k) ↔
      ∀ b : Fin r, (fun p ↦ v ⟨b, p⟩) ∈ LinearMap.ker ((D b).mulVecLin ^ k)
    simp only [LinearMap.mem_ker, ← Matrix.mulVecLin_pow, Matrix.mulVecLin_apply]
    constructor
    · intro hv b
      ext i
      rw [← hmulVec v b i, hv]
      rfl
    · intro hv
      ext ⟨b, i⟩
      rw [hmulVec v b i, hv b]
      rfl
  let θ : LinearMap.ker (Matrix.toLin' (Matrix.blockDiagonal' D) ^ k) ≃ₗ[ℂ]
      (∀ b : Fin r, LinearMap.ker (Matrix.toLin' (D b) ^ k)) :=
    { toFun := fun v b ↦ ⟨fun p ↦ v.val ⟨b, p⟩, (hmem v.val).mp v.property b⟩
      invFun := fun w ↦ ⟨fun x ↦ (w x.1).val x.2, (hmem _).mpr fun b ↦ (w b).property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)
      right_inv := fun w ↦ funext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  -- Step 3: Evaluate each block kernel dimension: `min k (s b)` if `μ b = lam`, else `0`.
  rw [θ.finrank_eq, Module.finrank_pi_fintype, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hμ : μ b = lam
  · rw [ite_eq_left hμ]
    have hD : D b = jordanBlock 0 (s b) := by simp [D, hμ]
    have hker : LinearMap.ker (Matrix.toLin' (D b) ^ k) =
        LinearMap.ker (Matrix.toLin' (jordanBlock 0 (s b)) ^ k) :=
      congrArg (fun M ↦ LinearMap.ker (Matrix.toLin' M ^ k)) hD
    exact (LinearEquiv.ofEq _ _ hker).finrank_eq.trans (finrank_ker_pow_jordanBlock_zero (s b) k)
  · rw [ite_eq_right hμ]
    have hdet : IsUnit (D b).det := by
      rw [det_jordanBlock, isUnit_iff_ne_zero]
      exact pow_ne_zero (s b) (sub_ne_zero.mpr hμ)
    have hunit : IsUnit ((D b).mulVecLin ^ k) := by
      rw [← Matrix.mulVecLin_pow]
      exact Matrix.isUnit_mulVecLin_iff.mpr (((Matrix.isUnit_iff_isUnit_det _).mpr hdet).pow k)
    have hinj : Function.Injective (Matrix.toLin' (D b) ^ k) :=
      ((Module.End.isUnit_iff _).mp hunit).1
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]

/-- For a `jordanMatrix` with all block eigenvalues nonzero, its conjugate-inverse
`(jordanMatrix μ s e)⁻¹.map star` is conjugate in `GL m ℂ` to the Jordan matrix with eigenvalues
`(star (μ b))⁻¹` and the same block sizes `s`. -/
theorem exists_isConj_inv_map_star_jordanMatrix {r m : ℕ} {μ : Fin r → ℂ} {s : Fin r → ℕ}
    (hμ : ∀ b, μ b ≠ 0) (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) :
    ∃ P : GeneralLinearGroup (Fin m) ℂ,
      P.val * (jordanMatrix μ s e)⁻¹.map star * P⁻¹.val =
        jordanMatrix (fun b ↦ (star (μ b))⁻¹) s e := by
  -- Step 1: Assemble the block-diagonal conjugator `P` from blockwise conjugators `Q b`.
  choose Q hQ using fun b : Fin r ↦ exists_isConj_inv_map_star_jordanBlock (hμ b) (s b)
  let φ := Matrix.reindexAlgEquiv ℂ ℂ e
  let Pmat : Matrix (Fin m) (Fin m) ℂ := φ (Matrix.blockDiagonal' fun b ↦ (Q b).val)
  let Pinv : Matrix (Fin m) (Fin m) ℂ := φ (Matrix.blockDiagonal' fun b ↦ (Q b)⁻¹.val)
  have hPP : Pmat * Pinv = 1 := by
    dsimp only [Pmat, Pinv]
    rw [← map_mul, ← Matrix.blockDiagonal'_mul]
    have h1 : (fun b : Fin r ↦ (Q b).val * (Q b)⁻¹.val) = 1 := by
      funext b
      exact Units.mul_inv (Q b)
    rw [h1, Matrix.blockDiagonal'_one, map_one]
  have hPP' : Pinv * Pmat = 1 := by
    dsimp only [Pmat, Pinv]
    rw [← map_mul, ← Matrix.blockDiagonal'_mul]
    have h1 : (fun b : Fin r ↦ (Q b)⁻¹.val * (Q b).val) = 1 := by
      funext b
      exact Units.inv_mul (Q b)
    rw [h1, Matrix.blockDiagonal'_one, map_one]
  let P : GeneralLinearGroup (Fin m) ℂ := ⟨Pmat, Pinv, hPP, hPP'⟩
  refine ⟨P, ?_⟩
  -- Step 2: Push inversion and entrywise conjugation inside `blockDiagonal'` and `reindex`.
  let D : ∀ b : Fin r, Matrix (Fin (s b)) (Fin (s b)) ℂ := fun b ↦ jordanBlock (μ b) (s b)
  have hDdet (b : Fin r) : IsUnit (D b).det := by
    rw [det_jordanBlock, isUnit_iff_ne_zero]
    exact pow_ne_zero (s b) (hμ b)
  have hDinv_mul : Matrix.blockDiagonal' D * Matrix.blockDiagonal' (fun b ↦ (D b)⁻¹) = 1 := by
    rw [← Matrix.blockDiagonal'_mul]
    have h1 : (fun b : Fin r ↦ D b * (D b)⁻¹) = 1 := by
      funext b
      exact Matrix.mul_nonsing_inv (D b) (hDdet b)
    rw [h1, Matrix.blockDiagonal'_one]
  have hDinv : (Matrix.blockDiagonal' D)⁻¹ = Matrix.blockDiagonal' fun b ↦ (D b)⁻¹ :=
    Matrix.inv_eq_right_inv hDinv_mul
  have hJinv : (jordanMatrix μ s e)⁻¹.map star =
      φ (Matrix.blockDiagonal' fun b ↦ (D b)⁻¹.map star) := by
    rw [jordanMatrix_eq_reindex_blockDiagonal', Matrix.inv_reindex, hDinv]
    ext i j
    obtain ⟨⟨b₁, p₁⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨b₂, p₂⟩, rfl⟩ := e.surjective j
    simp only [φ, Matrix.coe_reindexAlgEquiv, Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases eq_or_ne b₁ b₂ with rfl | hb
    · simp [Matrix.blockDiagonal'_apply_eq]
    · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hb]
  -- Step 3: Apply `hQ b` blockwise.
  change Pmat * (jordanMatrix μ s e)⁻¹.map star * Pinv = _
  rw [hJinv, jordanMatrix_eq_reindex_blockDiagonal']
  dsimp only [Pmat, Pinv]
  rw [← map_mul, ← map_mul, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  change φ (Matrix.blockDiagonal' fun b ↦ (Q b).val * (D b)⁻¹.map star * (Q b)⁻¹.val) =
    φ (Matrix.blockDiagonal' fun b ↦ jordanBlock (star (μ b))⁻¹ (s b))
  congr 1
  congr 1
  funext b
  exact hQ b

/-- Every Jordan block `jordanBlock lam m` with unit-modulus eigenvalue `‖lam‖ = 1` is strongly
$c$-reversible in `GL m ℂ`. -/
theorem isStronglyConjReversible_jordanBlock_of_norm_eq_one {lam : ℂ} (hlam : ‖lam‖ = 1) (m : ℕ) :
    (jordanBlock lam m).IsStronglyConjReversible := by
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by simp [h0] at hlam
  obtain ⟨P, hP⟩ := exists_isConj_smul_jordanBlock hlam_ne m
  rw [← hP, isStronglyConjReversible_conj_iff]
  have hJ1_det : IsUnit (jordanBlock 1 m).det := by rw [det_jordanBlock, one_pow]; exact isUnit_one
  have hJ1_unit : IsUnit (jordanBlock 1 m) := (Matrix.isUnit_iff_isUnit_det _).mpr hJ1_det
  have hA_unit : IsUnit (lam • jordanBlock 1 m) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_smul, Fintype.card_fin,
      det_jordanBlock, one_pow, mul_one]
    exact pow_ne_zero m hlam_ne
  have hA_inv : (lam • jordanBlock 1 m)⁻¹ = lam⁻¹ • (jordanBlock 1 m)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam_ne, one_smul,
      Matrix.mul_nonsing_inv _ hJ1_det]
  have hstar_lam_inv : star lam⁻¹ = lam := by
    rw [star_inv₀, inv_star_eq_self_of_norm_eq_one hlam]
  have hJ1_inv_star : (jordanBlock 1 m)⁻¹.map star = (jordanBlock 1 m)⁻¹ := by
    rw [map_star_inv hJ1_unit, jordanBlock_map_star, star_one]
  have hA_inv_star : (lam • jordanBlock 1 m)⁻¹.map star = lam • (jordanBlock 1 m)⁻¹ := by
    rw [hA_inv]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, star_mul', hstar_lam_inv]
    have hij := congrFun (congrFun hJ1_inv_star i) j
    simp only [Matrix.map_apply] at hij
    rw [hij]
  let B : GeneralLinearGroup (Fin m) ℂ :=
    ⟨pascalInvolution m, pascalInvolution m,
      pascalInvolution_mul_self m, pascalInvolution_mul_self m⟩
  refine ⟨hA_unit, B, ?_, isConinvolutory_pascalInvolution m⟩
  rw [hA_inv_star]
  change pascalInvolution m * (lam • jordanBlock 1 m) * pascalInvolution m = _
  rw [Matrix.mul_smul, Matrix.smul_mul, pascalInvolution_mul_jordanBlock_one_mul_self]

/-- For any nonzero `lam : ℂ` and `m : ℕ`, the direct sum of paired Jordan blocks
`fromBlocks (jordanBlock lam m) 0 0 (jordanBlock (star lam)⁻¹ m)` is strongly $c$-reversible. -/
theorem isStronglyConjReversible_fromBlocks_jordanBlock_pair {lam : ℂ} (hlam : lam ≠ 0) (m : ℕ) :
    (Matrix.fromBlocks (jordanBlock lam m) 0 0
      (jordanBlock (star lam)⁻¹ m)).IsStronglyConjReversible := by
  -- Step 1: Form `X = jordanBlock lam m` and `Y = X⁻¹.map star`, then invert `fromBlocks X 0 0 Y`.
  let X : Matrix (Fin m) (Fin m) ℂ := jordanBlock lam m
  let Y : Matrix (Fin m) (Fin m) ℂ := X⁻¹.map star
  have hXdet : IsUnit X.det := by
    rw [det_jordanBlock, isUnit_iff_ne_zero]
    exact pow_ne_zero m hlam
  have hYXstar : Y * X.map star = 1 := by
    dsimp only [Y]
    rw [Complex.star_def, ← Matrix.map_mul (f := starRingEnd ℂ), Matrix.nonsing_inv_mul X hXdet,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hYunit : IsUnit Y := isUnit_iff_exists_inv.mpr ⟨X.map star, hYXstar⟩
  have hYdet : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).mp hYunit
  have hYinv : Y⁻¹ = X.map star := Matrix.inv_eq_right_inv hYXstar
  have hXY_unit : IsUnit (Matrix.fromBlocks X 0 0 Y) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁]
    exact hXdet.mul hYdet
  have hXY_inv : (Matrix.fromBlocks X 0 0 Y)⁻¹ = Matrix.fromBlocks X⁻¹ 0 0 Y⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_nonsing_inv X hXdet, Matrix.mul_nonsing_inv Y hYdet, Matrix.fromBlocks_one]
  have hXY_inv_star : (Matrix.fromBlocks X 0 0 Y)⁻¹.map star = Matrix.fromBlocks Y 0 0 X := by
    rw [hXY_inv, hYinv]
    ext (i | i) (j | j) <;> simp [Y]
  -- Step 2: Reversing `fromBlocks X 0 0 Y` via the coninvolutory swap involution `Q`.
  let Qmat : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks 0 1 1 0
  have hQQ : Qmat * Qmat = 1 := by simp [Qmat, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hQstar : Qmat.map star = Qmat := by ext (i | i) (j | j) <;> simp [Qmat, Matrix.one_apply]
  have hQcon : Qmat.IsConinvolutory := by rw [isConinvolutory_iff, hQstar, hQQ]
  let Q : GeneralLinearGroup (Fin m ⊕ Fin m) ℂ := ⟨Qmat, Qmat, hQQ, hQQ⟩
  have hXY_scr : (Matrix.fromBlocks X 0 0 Y).IsStronglyConjReversible := by
    refine ⟨hXY_unit, Q, ?_, hQcon⟩
    rw [hXY_inv_star]
    change Qmat * Matrix.fromBlocks X 0 0 Y * Qmat = Matrix.fromBlocks Y 0 0 X
    simp [Qmat, Matrix.fromBlocks_multiply]
  -- Step 3: Conjugate the bottom-right block `Y` to `jordanBlock (star lam)⁻¹ m`.
  obtain ⟨P, hP⟩ := exists_isConj_inv_map_star_jordanBlock hlam m
  let Rmat : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks 1 0 0 P.val
  let Rinv : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks 1 0 0 P⁻¹.val
  have hRR : Rmat * Rinv = 1 := by
    simp [Rmat, Rinv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hRR' : Rinv * Rmat = 1 := by
    simp [Rmat, Rinv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  let R : GeneralLinearGroup (Fin m ⊕ Fin m) ℂ := ⟨Rmat, Rinv, hRR, hRR'⟩
  have hconj : R.val * Matrix.fromBlocks X 0 0 Y * R⁻¹.val =
      Matrix.fromBlocks (jordanBlock lam m) 0 0 (jordanBlock (star lam)⁻¹ m) := by
    change Rmat * Matrix.fromBlocks X 0 0 Y * Rinv = _
    simp only [Rmat, Rinv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
    congr 1
  rw [← hconj]
  exact (isStronglyConjReversible_conj_iff R (Matrix.fromBlocks X 0 0 Y)).mpr hXY_scr

end JordanKernelsAndBlocks

/-! ### 4. Abara–Merino–Paras theorem -/

section AbaraMerinoParas

private lemma finrank_ker_pow_conj_eq {n : ℕ} (B : GeneralLinearGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (k : ℕ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (B.val * A * B⁻¹.val - lam • 1) ^ k)) =
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (A - lam • 1) ^ k)) := by
  have hshift : B.val * A * B⁻¹.val - lam • (1 : Matrix (Fin n) (Fin n) ℂ) =
      B.val * (A - lam • 1) * B⁻¹.val := by
    simp [mul_sub, sub_mul]
  rw [hshift]
  let X := A - lam • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hmem (v : Fin n → ℂ) :
      v ∈ LinearMap.ker (Matrix.toLin' (B.val * X * B⁻¹.val) ^ k) ↔
        B⁻¹.val.mulVec v ∈ LinearMap.ker (Matrix.toLin' X ^ k) := by
    change v ∈ LinearMap.ker ((B.val * X * B⁻¹.val).mulVecLin ^ k) ↔
      B⁻¹.val.mulVec v ∈ LinearMap.ker (X.mulVecLin ^ k)
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← Matrix.mulVecLin_pow, ← Matrix.mulVecLin_pow,
      Units.conj_pow B X k, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    constructor
    · intro hv
      have h1 := congrArg (B⁻¹.val.mulVec) hv
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    · intro hv
      rw [hv, Matrix.mulVec_zero]
  let ψ : LinearMap.ker (Matrix.toLin' (B.val * X * B⁻¹.val) ^ k) ≃ₗ[ℂ]
      LinearMap.ker (Matrix.toLin' X ^ k) :=
    { toFun := fun v ↦ ⟨B⁻¹.val.mulVec v.val, (hmem v.val).mp v.property⟩
      invFun := fun w ↦ ⟨B.val.mulVec w.val, (hmem _).mpr (by
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
        exact w.property)⟩
      map_add' := fun u v ↦ Subtype.ext (Matrix.mulVec_add B⁻¹.val u.val v.val)
      map_smul' := fun c u ↦ Subtype.ext (Matrix.mulVec_smul B⁻¹.val c u.val)
      left_inv := fun v ↦ Subtype.ext (by
        dsimp only
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec])
      right_inv := fun w ↦ Subtype.ext (by
        dsimp only
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]) }
  exact ψ.finrank_eq

private lemma sum_min_two_mul_eq {r : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ) (lam : ℂ) {m : ℕ}
    (hm : 1 ≤ m) :
    (∑ b ∈ Finset.univ.filter (fun b : Fin r ↦ μ b = lam), min m (s b)) +
      (∑ b ∈ Finset.univ.filter (fun b : Fin r ↦ μ b = lam), min m (s b)) =
      (∑ b ∈ Finset.univ.filter (fun b : Fin r ↦ μ b = lam), min (m - 1) (s b)) +
      (∑ b ∈ Finset.univ.filter (fun b : Fin r ↦ μ b = lam), min (m + 1) (s b)) +
      (Finset.univ.filter fun b : Fin r ↦ μ b = lam ∧ s b = m).card := by
  classical
  have hcard : (Finset.univ.filter fun b : Fin r ↦ μ b = lam ∧ s b = m).card =
      ∑ b ∈ Finset.univ.filter (fun b : Fin r ↦ μ b = lam), if s b = m then 1 else 0 := by
    rw [← Finset.card_filter, Finset.filter_filter]
  rw [hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> omega

private lemma inv_star_eq_iff (z lam : ℂ) : (star z)⁻¹ = lam ↔ z = (star lam)⁻¹ := by
  constructor
  · intro h
    have h1 := congrArg star h
    rw [star_inv₀, star_star] at h1
    rw [← h1, inv_inv]
  · rintro rfl
    rw [star_inv₀, star_star, inv_inv]

/-- **Jordan-block multiplicity symmetry for $c$-reversible matrices**: if `A` is $c$-reversible
and conjugate to `jordanMatrix μ s e` with positive block sizes `s b ≥ 1`, then for every
eigenvalue `lam : ℂ` and every size `m ≥ 1`, the number of Jordan blocks of eigenvalue `lam` and
size `m` equals the number of Jordan blocks of eigenvalue `(star lam)⁻¹` and size `m`. -/
theorem card_jordanBlock_eq_of_isConjReversible {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {μ : Fin r → ℂ} {s : Fin r → ℕ} {e : (Σ b : Fin r, Fin (s b)) ≃ Fin n}
    {P : GeneralLinearGroup (Fin n) ℂ}
    (hA : A.IsConjReversible) (hs : ∀ b, 1 ≤ s b)
    (hP : P.val * A * P⁻¹.val = jordanMatrix μ s e)
    (lam : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter fun b : Fin r ↦ μ b = lam ∧ s b = m).card =
      (Finset.univ.filter fun b : Fin r ↦ μ b = (star lam)⁻¹ ∧ s b = m).card := by
  -- Step 1: Transfer `c`-reversibility to `J = jordanMatrix μ s e` and conjugate to inverted stars.
  let J := jordanMatrix μ s e
  have hJrev : J.IsConjReversible := by
    dsimp only [J]
    rw [← hP]
    exact (isConjReversible_conj_iff P A).mpr hA
  have hμ : ∀ b, μ b ≠ 0 := (isUnit_jordanMatrix_iff hs e).mp hJrev.isUnit
  rcases hJrev with ⟨_, B, hB⟩
  obtain ⟨Q, hQ⟩ := exists_isConj_inv_map_star_jordanMatrix hμ e
  have hQB : (Q * B).val * J * (Q * B)⁻¹.val = jordanMatrix (fun b ↦ (star (μ b))⁻¹) s e := by
    have hinv : ((Q * B)⁻¹ : GeneralLinearGroup (Fin n) ℂ).val = B⁻¹.val * Q⁻¹.val := by
      simp
    rw [Units.val_mul, hinv]
    calc Q.val * B.val * J * (B⁻¹.val * Q⁻¹.val)
        = Q.val * (B.val * J * B⁻¹.val) * Q⁻¹.val := by simp only [Matrix.mul_assoc]
      _ = Q.val * J⁻¹.map star * Q⁻¹.val := by rw [hB]
      _ = jordanMatrix (fun b ↦ (star (μ b))⁻¹) s e := hQ
  -- Step 2: Equate kernel-power sums at `lam` and `(star lam)⁻¹`.
  have hsum (k : ℕ) :
      (∑ b ∈ Finset.univ.filter (fun b : Fin r ↦ μ b = lam), min k (s b)) =
        ∑ b ∈ Finset.univ.filter (fun b : Fin r ↦ μ b = (star lam)⁻¹), min k (s b) := by
    have hfin := finrank_ker_pow_conj_eq (Q * B) J lam k
    rw [hQB, finrank_ker_pow_jordanMatrix_sub_smul_one,
      finrank_ker_pow_jordanMatrix_sub_smul_one] at hfin
    have hfilt : Finset.univ.filter (fun b : Fin r ↦ (star (μ b))⁻¹ = lam) =
        Finset.univ.filter (fun b : Fin r ↦ μ b = (star lam)⁻¹) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact inv_star_eq_iff (μ b) lam
    rw [hfilt] at hfin
    exact hfin.symm
  -- Step 3: Recover exact Jordan-block multiplicities via the discrete second-difference identity.
  have h1 := sum_min_two_mul_eq μ s lam hm
  have h2 := sum_min_two_mul_eq μ s (star lam)⁻¹ hm
  rw [hsum m, hsum (m - 1), hsum (m + 1)] at h1
  omega

private lemma peel_unit_modulus_block {r' n : ℕ} (μ : Fin (r' + 1) → ℂ) (s : Fin (r' + 1) → ℕ)
    (e : (Σ b : Fin (r' + 1), Fin (s b)) ≃ Fin n) (hμ : ∀ b, μ b ≠ 0) (hs : ∀ b, 1 ≤ s b)
    (hcard : ∀ (lam : ℂ) {m : ℕ}, 1 ≤ m →
      (Finset.univ.filter fun b : Fin (r' + 1) ↦ μ b = lam ∧ s b = m).card =
        (Finset.univ.filter fun b : Fin (r' + 1) ↦ μ b = (star lam)⁻¹ ∧ s b = m).card)
    (hnorm : ‖μ 0‖ = 1)
    (hih : ∀ {n₂ : ℕ} (μ₂ : Fin r' → ℂ) (s₂ : Fin r' → ℕ)
      (e₂ : (Σ b : Fin r', Fin (s₂ b)) ≃ Fin n₂),
      (∀ b, μ₂ b ≠ 0) → (∀ b, 1 ≤ s₂ b) →
      (∀ (lam : ℂ) {m : ℕ}, 1 ≤ m →
        (Finset.univ.filter fun b : Fin r' ↦ μ₂ b = lam ∧ s₂ b = m).card =
          (Finset.univ.filter fun b : Fin r' ↦ μ₂ b = (star lam)⁻¹ ∧ s₂ b = m).card) →
      (jordanMatrix μ₂ s₂ e₂).IsStronglyConjReversible) :
    (jordanMatrix μ s e).IsStronglyConjReversible := by
  -- Step 1: Split off block `0` of unit-modulus eigenvalue `μ 0`.
  have hfix : (star (μ 0))⁻¹ = μ 0 := inv_star_eq_self_of_norm_eq_one hnorm
  let ePart : (Fin 1 ⊕ Fin r') ≃ Fin (r' + 1) :=
    { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
      invFun := Fin.cases (Sum.inl 0) Sum.inr
      left_inv := fun x ↦ by
        rcases x with i | j
        · fin_cases i; rfl
        · rfl
      right_inv := fun b ↦ Fin.cases rfl (fun _ ↦ rfl) b }
  let e₁ : (Σ b : Fin 1, Fin (s (ePart (Sum.inl b)))) ≃ Fin (s 0) :=
    Equiv.uniqueSigma fun _ : Fin 1 ↦ Fin (s 0)
  let m₂ : ℕ := Fintype.card (Σ b : Fin r', Fin (s (ePart (Sum.inr b))))
  let e₂ : (Σ b : Fin r', Fin (s (ePart (Sum.inr b)))) ≃ Fin m₂ := Fintype.equivFin _
  obtain ⟨e', he'⟩ := jordanMatrix_split μ s e ePart e₁ e₂
  rw [he', isStronglyConjReversible_reindex_iff]
  -- Step 2: Prove strong `c`-reversibility of the singleton block and the remaining `r'` blocks.
  have hleft_eq : jordanMatrix (fun b : Fin 1 ↦ μ (ePart (Sum.inl b)))
      (fun b : Fin 1 ↦ s (ePart (Sum.inl b))) e₁ = jordanBlock (μ 0) (s 0) := by
    ext i j; simp [e₁, ePart]
  have hleft : (jordanMatrix (fun b : Fin 1 ↦ μ (ePart (Sum.inl b)))
      (fun b : Fin 1 ↦ s (ePart (Sum.inl b))) e₁).IsStronglyConjReversible := by
    rw [hleft_eq]; exact isStronglyConjReversible_jordanBlock_of_norm_eq_one hnorm (s 0)
  have hright : (jordanMatrix (fun b : Fin r' ↦ μ (ePart (Sum.inr b)))
      (fun b : Fin r' ↦ s (ePart (Sum.inr b))) e₂).IsStronglyConjReversible := by
    refine hih _ _ e₂ (fun b ↦ hμ _) (fun b ↦ hs _) ?_
    intro lam m hm
    have h0iff : (μ 0 = lam ∧ s 0 = m) ↔ (μ 0 = (star lam)⁻¹ ∧ s 0 = m) :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ hfix.symm, h2⟩,
       fun ⟨h1, h2⟩ ↦ ⟨(((inv_star_eq_iff lam (μ 0)).mp h1.symm).trans hfix).symm, h2⟩⟩
    have htot := hcard lam hm
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_succ] at htot
    rw [Finset.card_filter, Finset.card_filter]
    have hite : (if μ 0 = lam ∧ s 0 = m then 1 else 0) =
        (if μ 0 = (star lam)⁻¹ ∧ s 0 = m then 1 else 0) := if_congr h0iff rfl rfl
    have hsum (z : ℂ) : (∑ j : Fin r',
          if μ (ePart (Sum.inr j)) = z ∧ s (ePart (Sum.inr j)) = m then 1 else 0) =
        ∑ j : Fin r', if μ j.succ = z ∧ s j.succ = m then 1 else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ if_congr Iff.rfl rfl rfl
    rw [hsum lam, hsum (star lam)⁻¹]
    omega
  exact isStronglyConjReversible_fromBlocks hleft hright

private lemma peel_paired_blocks {r' n : ℕ} (μ : Fin (r' + 1) → ℂ) (s : Fin (r' + 1) → ℕ)
    (e : (Σ b : Fin (r' + 1), Fin (s b)) ≃ Fin n) (hμ : ∀ b, μ b ≠ 0) (hs : ∀ b, 1 ≤ s b)
    (hcard : ∀ (lam : ℂ) {m : ℕ}, 1 ≤ m →
      (Finset.univ.filter fun b : Fin (r' + 1) ↦ μ b = lam ∧ s b = m).card =
        (Finset.univ.filter fun b : Fin (r' + 1) ↦ μ b = (star lam)⁻¹ ∧ s b = m).card)
    (hnorm : ‖μ 0‖ ≠ 1)
    (hih : ∀ {r'' : ℕ}, r'' < r' + 1 →
      ∀ {n₂ : ℕ} (μ₂ : Fin r'' → ℂ) (s₂ : Fin r'' → ℕ)
        (e₂ : (Σ b : Fin r'', Fin (s₂ b)) ≃ Fin n₂),
        (∀ b, μ₂ b ≠ 0) → (∀ b, 1 ≤ s₂ b) →
        (∀ (lam : ℂ) {m : ℕ}, 1 ≤ m →
          (Finset.univ.filter fun b : Fin r'' ↦ μ₂ b = lam ∧ s₂ b = m).card =
            (Finset.univ.filter fun b : Fin r'' ↦ μ₂ b = (star lam)⁻¹ ∧ s₂ b = m).card) →
        (jordanMatrix μ₂ s₂ e₂).IsStronglyConjReversible) :
    (jordanMatrix μ s e).IsStronglyConjReversible := by
  -- Step 1: Locate a distinct partner block `b₁ ≠ 0` with `μ b₁ = (star (μ 0))⁻¹` and `s b₁ = s 0`.
  have hne_pair : μ 0 ≠ (star (μ 0))⁻¹ := by
    intro hEq
    apply hnorm
    have hstar_ne : star (μ 0) ≠ 0 := star_ne_zero.mpr (hμ 0)
    have hmul : μ 0 * star (μ 0) = 1 :=
      (congrArg (· * star (μ 0)) hEq).trans (inv_mul_cancel₀ hstar_ne)
    have hsq : ‖μ 0‖ * ‖μ 0‖ = 1 := by
      calc ‖μ 0‖ * ‖μ 0‖ = ‖μ 0‖ * ‖star (μ 0)‖ := by rw [norm_star]
        _ = ‖μ 0 * star (μ 0)‖ := (norm_mul _ _).symm
        _ = 1 := by rw [hmul, norm_one]
    nlinarith [norm_nonneg (μ 0)]
  have hpos : 0 < (Finset.univ.filter fun b : Fin (r' + 1) ↦
      μ b = (star (μ 0))⁻¹ ∧ s b = s 0).card := by
    rw [← hcard (μ 0) (hs 0)]
    exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl, rfl⟩⟩
  obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp hpos
  rcases (Finset.mem_filter.mp hb₁).2 with ⟨hb₁_μ, hb₁_s⟩
  have hb₁_ne : b₁ ≠ 0 := fun h0 ↦ hne_pair (by rwa [h0] at hb₁_μ)
  -- Step 2: Partition the block indices into `{0, b₁}` and its complement `Rest`.
  let Rest := {b : Fin (r' + 1) // b ≠ 0 ∧ b ≠ b₁}
  let r'' : ℕ := Fintype.card Rest
  let eRest : Fin r'' ≃ Rest := (Fintype.equivFin Rest).symm
  let ePart : (Fin 2 ⊕ Fin r'') ≃ Fin (r' + 1) :=
    { toFun := Sum.elim (fun i : Fin 2 ↦ if i = 0 then 0 else b₁) (fun j ↦ (eRest j).val)
      invFun := fun b ↦
        if h0 : b = 0 then Sum.inl 0
        else if h1 : b = b₁ then Sum.inl 1
        else Sum.inr (eRest.symm ⟨b, h0, h1⟩)
      left_inv := fun x ↦ by
        rcases x with i | j
        · fin_cases i <;> simp [hb₁_ne]
        · simp [(eRest j).property.1, (eRest j).property.2]
      right_inv := fun b ↦ by
        by_cases h0 : b = 0
        · subst h0; simp
        · by_cases h1 : b = b₁
          · subst h1; simp [h0]
          · simp [h0, h1] }
  have hr''_lt : r'' < r' + 1 := by
    have hc := Fintype.card_congr ePart
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  -- Step 3: Split `jordanMatrix μ s e` into the paired blocks `{0, b₁}` and the remaining `r''`.
  let s₁ : Fin 2 → ℕ := fun i ↦ s (ePart (Sum.inl i))
  let μ₁ : Fin 2 → ℂ := fun i ↦ μ (ePart (Sum.inl i))
  have hs₁_0 : s₁ 0 = s 0 := rfl
  have hs₁_1 : s₁ 1 = s 0 := by simpa [s₁, ePart] using hb₁_s
  have hμ₁_0 : μ₁ 0 = μ 0 := rfl
  have hμ₁_1 : μ₁ 1 = (star (μ 0))⁻¹ := by simpa [μ₁, ePart] using hb₁_μ
  let ePair : (Σ i : Fin 2, Fin (s₁ i)) ≃ (Fin (s 0) ⊕ Fin (s 0)) :=
    { toFun := fun ⟨i, p⟩ ↦
        if h0 : i = 0 then Sum.inl (Fin.cast (by subst h0; exact hs₁_0) p)
        else Sum.inr (Fin.cast (by
          have hi : i = 1 := by fin_cases i <;> tauto
          subst hi; exact hs₁_1) p)
      invFun := Sum.elim (fun p ↦ ⟨0, Fin.cast hs₁_0.symm p⟩)
        (fun p ↦ ⟨1, Fin.cast hs₁_1.symm p⟩)
      left_inv := fun ⟨i, p⟩ ↦ by fin_cases i <;> simp
      right_inv := fun x ↦ by rcases x with p | p <;> simp }
  let e₁ : (Σ i : Fin 2, Fin (s₁ i)) ≃ Fin (s 0 + s 0) := ePair.trans finSumFinEquiv
  let m₂ : ℕ := Fintype.card (Σ j : Fin r'', Fin (s (ePart (Sum.inr j))))
  let e₂ : (Σ j : Fin r'', Fin (s (ePart (Sum.inr j)))) ≃ Fin m₂ := Fintype.equivFin _
  obtain ⟨e', he'⟩ := jordanMatrix_split μ s e ePart e₁ e₂
  rw [he', isStronglyConjReversible_reindex_iff]
  -- Step 4: Verify strong `c`-reversibility of the pair and invoke `hih` on the complement.
  have hleft_eq : jordanMatrix μ₁ s₁ e₁ =
      (Matrix.fromBlocks (jordanBlock (μ 0) (s 0)) 0 0
        (jordanBlock (star (μ 0))⁻¹ (s 0))).reindex finSumFinEquiv finSumFinEquiv := by
    ext i j
    obtain ⟨⟨a₁, p₁⟩, rfl⟩ := e₁.surjective i
    obtain ⟨⟨a₂, p₂⟩, rfl⟩ := e₁.surjective j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hsymm1 : finSumFinEquiv.symm (e₁ ⟨a₁, p₁⟩) = ePair ⟨a₁, p₁⟩ := by simp [e₁]
    have hsymm2 : finSumFinEquiv.symm (e₁ ⟨a₂, p₂⟩) = ePair ⟨a₂, p₂⟩ := by simp [e₁]
    rw [hsymm1, hsymm2]
    fin_cases a₁ <;> fin_cases a₂
    · rw [jordanMatrix_apply_equiv]
      simp [ePair, hμ₁_0, jordanBlock_apply]
    · rw [jordanMatrix_apply_equiv_of_ne μ₁ s₁ e₁ (by decide)]
      simp [ePair]
    · rw [jordanMatrix_apply_equiv_of_ne μ₁ s₁ e₁ (by decide)]
      simp [ePair]
    · rw [jordanMatrix_apply_equiv]
      simp [ePair, hμ₁_1, jordanBlock_apply]
  have hleft : (jordanMatrix μ₁ s₁ e₁).IsStronglyConjReversible := by
    rw [hleft_eq, isStronglyConjReversible_reindex_iff]
    exact isStronglyConjReversible_fromBlocks_jordanBlock_pair (hμ 0) (s 0)
  have hright : (jordanMatrix (fun j : Fin r'' ↦ μ (ePart (Sum.inr j)))
      (fun j : Fin r'' ↦ s (ePart (Sum.inr j))) e₂).IsStronglyConjReversible := by
    refine hih hr''_lt _ _ e₂ (fun j ↦ hμ _) (fun j ↦ hs _) ?_
    intro lam m hm
    have hsplit (z : ℂ) :
        (Finset.univ.filter fun b : Fin (r' + 1) ↦ μ b = z ∧ s b = m).card =
          (if μ 0 = z ∧ s 0 = m then 1 else 0) + (if μ b₁ = z ∧ s b₁ = m then 1 else 0) +
          (Finset.univ.filter fun j : Fin r'' ↦
            μ (ePart (Sum.inr j)) = z ∧ s (ePart (Sum.inr j)) = m).card := by
      rw [Finset.card_filter, Finset.card_filter,
        ← Equiv.sum_comp ePart fun b ↦ if μ b = z ∧ s b = m then 1 else 0,
        Fintype.sum_sum_type, Fin.sum_univ_two]
      simp [ePart, add_assoc]
    have hiff1 : (μ 0 = lam ∧ s 0 = m) ↔ (μ b₁ = (star lam)⁻¹ ∧ s b₁ = m) := by
      rw [hb₁_μ, hb₁_s]
      constructor <;> rintro ⟨h1, h2⟩
      · exact ⟨by rw [h1], h2⟩
      · have hstar := congrArg (fun z ↦ (star z)⁻¹) h1
        exact ⟨by simpa [star_inv₀] using hstar, h2⟩
    have hiff2 : (μ b₁ = lam ∧ s b₁ = m) ↔ (μ 0 = (star lam)⁻¹ ∧ s 0 = m) := by
      rw [hb₁_μ, hb₁_s, inv_star_eq_iff]
    have htot := hcard lam hm
    rw [hsplit lam, hsplit (star lam)⁻¹] at htot
    have hite1 : (if μ 0 = lam ∧ s 0 = m then 1 else 0) =
        (if μ b₁ = (star lam)⁻¹ ∧ s b₁ = m then 1 else 0) := if_congr hiff1 rfl rfl
    have hite2 : (if μ b₁ = lam ∧ s b₁ = m then 1 else 0) =
        (if μ 0 = (star lam)⁻¹ ∧ s 0 = m then 1 else 0) := if_congr hiff2 rfl rfl
    omega
  exact isStronglyConjReversible_fromBlocks hleft hright

/-- Every invertible Jordan matrix whose block multiplicities are symmetric under
`lam ↦ (star lam)⁻¹` is strongly $c$-reversible. -/
theorem isStronglyConjReversible_jordanMatrix_of_card_eq :
    ∀ {r n : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ) (e : (Σ b : Fin r, Fin (s b)) ≃ Fin n),
      (∀ b, μ b ≠ 0) → (∀ b, 1 ≤ s b) →
      (∀ (lam : ℂ) {m : ℕ}, 1 ≤ m →
        (Finset.univ.filter fun b : Fin r ↦ μ b = lam ∧ s b = m).card =
          (Finset.univ.filter fun b : Fin r ↦ μ b = (star lam)⁻¹ ∧ s b = m).card) →
      (jordanMatrix μ s e).IsStronglyConjReversible := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro n μ s e hμ hs hcard
    rcases r with _ | r'
    · have hempty : IsEmpty (Fin n) := e.symm.isEmpty
      have h1 : jordanMatrix μ s e = 1 := Subsingleton.elim _ _
      rw [h1]
      exact ⟨isUnit_one, 1, Subsingleton.elim _ _, isConinvolutory_one⟩
    · by_cases hnorm : ‖μ 0‖ = 1
      · exact peel_unit_modulus_block μ s e hμ hs hcard hnorm (ih r' (Nat.lt_succ_self r'))
      · exact peel_paired_blocks μ s e hμ hs hcard hnorm (fun {r''} hr'' ↦ ih r'' hr'')

/-- **Abara–Merino–Paras theorem (strong $c$-reversibility)**: a complex square matrix `A` is
$c$-reversible in `GL n ℂ` if and only if it is strongly $c$-reversible. -/
theorem isConjReversible_iff_isStronglyConjReversible {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    A.IsConjReversible ↔ A.IsStronglyConjReversible := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  rw [← isConjReversible_reindex_iff e A, ← isStronglyConjReversible_reindex_iff e A]
  let M : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := A.reindex e e
  refine ⟨fun hM ↦ ?_, IsStronglyConjReversible.isConjReversible⟩
  obtain ⟨r, μ, s, eJ, P, hs, hP⟩ := exists_isConj_jordanMatrix M
  have hJrev : (jordanMatrix μ s eJ).IsConjReversible := by
    rw [← hP]
    exact (isConjReversible_conj_iff P M).mpr hM
  have hμ : ∀ b, μ b ≠ 0 := (isUnit_jordanMatrix_iff hs eJ).mp hJrev.isUnit
  have hJscr : (jordanMatrix μ s eJ).IsStronglyConjReversible :=
    isStronglyConjReversible_jordanMatrix_of_card_eq μ s eJ hμ hs
      (fun lam {_} hm ↦ card_jordanBlock_eq_of_isConjReversible hM hs hP lam hm)
  rw [← hP, isStronglyConjReversible_conj_iff] at hJscr
  exact hJscr

/-- **Abara–Merino–Paras theorem (two coninvolutions)**: a complex square matrix `A` is
$c$-reversible in `GL n ℂ` if and only if it is a product of two coninvolutory matrices. -/
theorem isConjReversible_iff_isProdConinvolutory_two {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    A.IsConjReversible ↔ A.IsProdConinvolutory 2 :=
  (isConjReversible_iff_isStronglyConjReversible A).trans
    (isStronglyConjReversible_iff_isProdConinvolutory_two A)

end AbaraMerinoParas

/-! ### 5. Concrete non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witness: the non-diagonalizable unit-modulus Jordan block `jordanBlock I 2` is
strongly $c$-reversible. -/
theorem isStronglyConjReversible_jordanBlock_I_two :
    (jordanBlock Complex.I 2).IsStronglyConjReversible :=
  isStronglyConjReversible_jordanBlock_of_norm_eq_one Complex.norm_I 2

/-- Non-vacuity witness: the diagonal matrix `diag(2, 2⁻¹)` is a product of two coninvolutory
matrices. -/
theorem isProdConinvolutory_two_diag_two_half :
    (Matrix.diagonal ![(2 : ℂ), (2 : ℂ)⁻¹]).IsProdConinvolutory 2 := by
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 : ℂ), (2 : ℂ)⁻¹]
  have hD_eq : D = (Matrix.fromBlocks (jordanBlock 2 1) 0 0
      (jordanBlock (star (2 : ℂ))⁻¹ 1)).reindex finSumFinEquiv finSumFinEquiv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv, Fin.addCases]
  rw [← isStronglyConjReversible_iff_isProdConinvolutory_two]
  change D.IsStronglyConjReversible
  rw [hD_eq, isStronglyConjReversible_reindex_iff]
  exact isStronglyConjReversible_fromBlocks_jordanBlock_pair (by norm_num) 1

end Witnesses

end PaperLib.Matrix
