/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.Unitary
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Generalized Gell-Mann Basis of the Special Unitary Lie Algebra

This module constructs the canonical generalized Gell-Mann generators of the special unitary Lie
algebra `su(N)` (`LieAlgebra.Unitary.su (Fin N)`), relates traceless Hermitian matrices to
traceless skew-Hermitian matrices, proves trace-form orthonormality and basis completeness, and
bridges the `N = 2` generators to `TauCeti.pauli`.

## Main definitions

* `LieAlgebra.Unitary.tracelessHermitian`: the real submodule of traceless Hermitian matrices.
* `LieAlgebra.Unitary.tracelessHermitianEquivSu`: the real-linear equivalence `H ↦ -i • H` from
  traceless Hermitian matrices onto `LieAlgebra.Unitary.su`.
* `LieAlgebra.Unitary.GellMannLabel`: index type of the `N ^ 2 - 1` generalized Gell-Mann
  generators (`symm`, `asymm`, `diag`).
* `LieAlgebra.Unitary.gellMannGenerator`: the trace-normalized Hermitian generators `T_α` satisfying
  `trace (T_α * T_β) = (1 / 2) δ_{αβ}`.
* `LieAlgebra.Unitary.gellMannSu`: the corresponding skew-Hermitian basis elements `-i • T_α` of
  `LieAlgebra.Unitary.su (Fin N)`.
* `LieAlgebra.Unitary.gellMannBasis`: the `ℝ`-basis of `LieAlgebra.Unitary.su (Fin N)` indexed by
  `GellMannLabel N`.

## Main results

* `LieAlgebra.Unitary.card_gellMannLabel`: `Fintype.card (GellMannLabel N) = N ^ 2 - 1`.
* `LieAlgebra.Unitary.isHermitian_gellMannGenerator`, `LieAlgebra.Unitary.trace_gellMannGenerator`,
  and `LieAlgebra.Unitary.trace_gellMannGenerator_mul`: Hermiticity, tracelessness, and trace
  orthonormality of the generalized Gell-Mann generators.
* `LieAlgebra.Unitary.matrix_eq_tracelessProj_add_sum_gellMannGenerator`: complete trace-orthogonal
  expansion of arbitrary complex `N × N` matrices.
* `LieAlgebra.Unitary.finrank_su`: `Module.finrank ℝ (su (Fin N)) = N ^ 2 - 1`.
* `LieAlgebra.Unitary.gellMannGenerator_finTwo_eq_pauli`: explicit equivalence between the `N = 2`
  Gell-Mann generators and `TauCeti.pauli`.

## References

* Duncan Bossion, Pengfei Huo, *General Formulas of the Structure Constants in the
  $\mathfrak{su}(N)$ Lie Algebra*, arXiv:2108.07219 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace LieAlgebra.Unitary

open Matrix Complex
open scoped ComplexConjugate Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Private real-scalar and matrix helpers -/

private lemma conjTranspose_real_smul' {M : Type*} (r : ℝ) (A : Matrix M M ℂ) :
    (r • A)ᴴ = r • Aᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Complex.real_smul]

private lemma trace_real_smul' {M : Type*} [Fintype M] (r : ℝ) (A : Matrix M M ℂ) :
    Matrix.trace (r • A) = (r : ℂ) * Matrix.trace A := by
  have h : r • A = (r : ℂ) • A := by
    ext i j
    simp [Complex.real_smul]
  rw [h, Matrix.trace_smul, smul_eq_mul]

private lemma isHermitian_neg_I_smul_iff {M : Type*} (A : Matrix M M ℂ) :
    ((-Complex.I) • A)ᴴ = -((-Complex.I) • A) ↔ A.IsHermitian := by
  rw [Matrix.conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  constructor
  · intro h
    have h1 := congrArg (fun X : Matrix M M ℂ ↦ (-Complex.I) • X) h
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, smul_neg, smul_smul,
      neg_mul_neg, Complex.I_mul_I, neg_one_smul, neg_neg] at h1
    rw [Matrix.IsHermitian]
    exact h1
  · intro h
    rw [h.eq, neg_smul, neg_neg]

/-! ### Traceless Hermitian matrices and equivalence with `su(M)` -/

/-- The real submodule of traceless Hermitian `M × M` complex matrices. -/
def tracelessHermitian (M : Type*) [Fintype M] :
    Submodule ℝ (Matrix M M ℂ) where
  carrier := {A : Matrix M M ℂ | A.IsHermitian ∧ Matrix.trace A = 0}
  zero_mem' := ⟨Matrix.isHermitian_zero, Matrix.trace_zero M ℂ⟩
  add_mem' {A B} hA hB := ⟨hA.1.add hB.1, by rw [Matrix.trace_add, hA.2, hB.2, add_zero]⟩
  smul_mem' r {A} hA :=
    ⟨hA.1.smul (IsSelfAdjoint.all r), by rw [trace_real_smul', hA.2, mul_zero]⟩

/-- Definitional carrier characterization of `tracelessHermitian`. -/
theorem tracelessHermitian_def (M : Type*) [Fintype M] :
    (tracelessHermitian M : Set (Matrix M M ℂ)) =
      {A : Matrix M M ℂ | A.IsHermitian ∧ Matrix.trace A = 0} :=
  (rfl)

/-- Membership in `tracelessHermitian M` is equivalent to Hermiticity and vanishing trace. -/
@[simp, grind =]
theorem mem_tracelessHermitian {M : Type*} [Fintype M] {A : Matrix M M ℂ} :
    A ∈ tracelessHermitian M ↔ A.IsHermitian ∧ Matrix.trace A = 0 :=
  Iff.rfl

section TracelessHermitianEquiv

variable {M : Type*} [Fintype M] [DecidableEq M]

private theorem neg_I_smul_mem_su_of_mem_tracelessHermitian {A : Matrix M M ℂ}
    (hA : A ∈ tracelessHermitian M) : (-Complex.I) • A ∈ su M := by
  rw [mem_su]
  refine ⟨(isHermitian_neg_I_smul_iff A).mpr hA.1, ?_⟩
  rw [Matrix.trace_smul, hA.2, smul_zero]

private theorem I_smul_mem_tracelessHermitian_of_mem_su {A : Matrix M M ℂ} (hA : A ∈ su M) :
    Complex.I • A ∈ tracelessHermitian M := by
  rw [mem_tracelessHermitian]
  rw [mem_su] at hA
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, hA.1,
      neg_smul, smul_neg, neg_neg]
  · rw [Matrix.trace_smul, hA.2, smul_zero]

variable (M) in
/-- Real-linear isomorphism `H ↦ -i • H` from `tracelessHermitian M` onto `su M`. -/
def tracelessHermitianEquivSu : tracelessHermitian M ≃ₗ[ℝ] su M where
  toFun H := ⟨(-Complex.I) •
      (H : Matrix M M ℂ), neg_I_smul_mem_su_of_mem_tracelessHermitian H.property⟩
  map_add' H₁ H₂ := by
    apply Subtype.ext
    change (-Complex.I) • ((H₁ : Matrix M M ℂ) + H₂) =
      (-Complex.I) • (H₁ : Matrix M M ℂ) + (-Complex.I) • (H₂ : Matrix M M ℂ)
    rw [smul_add]
  map_smul' r H := by
    apply Subtype.ext
    change (-Complex.I) • (r • (H : Matrix M M ℂ)) = r • ((-Complex.I) • (H : Matrix M M ℂ))
    rw [smul_comm]
  invFun A := ⟨Complex.I • (A : Matrix M M ℂ), I_smul_mem_tracelessHermitian_of_mem_su A.property⟩
  left_inv H := by
    apply Subtype.ext
    change Complex.I • ((-Complex.I) • (H : Matrix M M ℂ)) = H
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  right_inv A := by
    apply Subtype.ext
    change (-Complex.I) • (Complex.I • (A : Matrix M M ℂ)) = A
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- Underlying matrix of `tracelessHermitianEquivSu M H`. -/
@[simp]
theorem coe_tracelessHermitianEquivSu_apply (H : tracelessHermitian M) :
    (tracelessHermitianEquivSu M H : Matrix M M ℂ) = (-Complex.I) • (H : Matrix M M ℂ) :=
  (rfl)

/-- Underlying matrix of `(tracelessHermitianEquivSu M).symm A`. -/
@[simp]
theorem coe_tracelessHermitianEquivSu_symm_apply (A : su M) :
    ((tracelessHermitianEquivSu M).symm A : Matrix M M ℂ) = Complex.I • (A : Matrix M M ℂ) :=
  (rfl)

/-- Compatibility of `tracelessHermitianEquivSu` with the Lie bracket on `su M`. -/
theorem coe_bracket_tracelessHermitianEquivSu (X Y : tracelessHermitian M) :
    (⁅tracelessHermitianEquivSu M X, tracelessHermitianEquivSu M Y⁆ : Matrix M M ℂ) =
      -⁅(X : Matrix M M ℂ), (Y : Matrix M M ℂ)⁆ := by
  change ((-Complex.I) • (X : Matrix M M ℂ)) * ((-Complex.I) • (Y : Matrix M M ℂ)) -
      ((-Complex.I) • (Y : Matrix M M ℂ)) * ((-Complex.I) • (X : Matrix M M ℂ)) =
    -((X : Matrix M M ℂ) * Y - Y * X)
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul_neg, Complex.I_mul_I,
    neg_one_smul]
  abel

end TracelessHermitianEquiv

/-! ### Generalized Gell-Mann Labels -/

/-- Label type indexing the `N ^ 2 - 1` generalized Gell-Mann generators of `su(N)`:
off-diagonal symmetric (`symm`), off-diagonal antisymmetric (`asymm`), and Cartan diagonal
(`diag`). -/
inductive GellMannLabel (N : ℕ) : Type
  | symm (m n : Fin N) (h : m < n)
  | asymm (m n : Fin N) (h : m < n)
  | diag (n : Fin N) (hn : 0 < n.val)
  deriving DecidableEq

/-- Equivalence partitioning `GellMannLabel N` into distinct off-diagonal matrix positions
`(m, n)` (`m ≠ n`) and nonzero diagonal positions `n` (`0 < n.val`). -/
def gellMannLabelEquiv (N : ℕ) :
    GellMannLabel N ≃ {p : Fin N × Fin N // p.1 ≠ p.2} ⊕ {n : Fin N // 0 < n.val} where
  toFun
    | .symm m n h => Sum.inl ⟨(m, n), h.ne⟩
    | .asymm m n h => Sum.inl ⟨(n, m), h.ne'⟩
    | .diag n hn => Sum.inr ⟨n, hn⟩
  invFun
    | Sum.inl ⟨(m, n), hne⟩ =>
        if hlt : m < n then .symm m n hlt
        else .asymm n m (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    | Sum.inr ⟨n, hn⟩ => .diag n hn
  left_inv α := by
    cases α with
    | symm m n h => simp [h]
    | asymm m n h => simp [not_lt_of_gt h]
    | diag n hn => rfl
  right_inv x := by
    rcases x with ⟨⟨m, n⟩, hne⟩ | ⟨n, hn⟩
    · dsimp only
      split_ifs with hlt
      · rfl
      · rfl
    · rfl

instance instFintypeGellMannLabel (N : ℕ) : Fintype (GellMannLabel N) :=
  Fintype.ofEquiv _ (gellMannLabelEquiv N).symm

/-- For `N = 0`, `GellMannLabel 0` is empty. -/
instance instIsEmptyGellMannLabelZero : IsEmpty (GellMannLabel 0) :=
  ⟨fun α ↦ by cases α with
    | symm m _ _ => exact Fin.elim0 m
    | asymm m _ _ => exact Fin.elim0 m
    | diag n _ => exact Fin.elim0 n⟩

/-- For `N = 1`, `GellMannLabel 1` is empty. -/
instance instIsEmptyGellMannLabelOne : IsEmpty (GellMannLabel 1) :=
  ⟨fun α ↦ by cases α with
    | symm m n h => omega
    | asymm m n h => omega
    | diag n hn => omega⟩

/-- The cardinality of `GellMannLabel N` is `N ^ 2 - 1`. -/
@[simp]
theorem card_gellMannLabel (N : ℕ) : Fintype.card (GellMannLabel N) = N ^ 2 - 1 := by
  rw [Fintype.card_congr (gellMannLabelEquiv N), Fintype.card_sum]
  have h1 : Fintype.card {p : Fin N × Fin N // p.1 ≠ p.2} = N ^ 2 - N := by
    have hcompl := Fintype.card_subtype_compl (fun p : Fin N × Fin N ↦ p.1 = p.2)
    have heq : {p : Fin N × Fin N // ¬p.1 = p.2} ≃ {p : Fin N × Fin N // p.1 ≠ p.2} :=
      Equiv.refl _
    have hdiag : {p : Fin N × Fin N // p.1 = p.2} ≃ Fin N :=
      { toFun := fun p ↦ p.val.1
        invFun := fun i ↦ ⟨(i, i), rfl⟩
        left_inv := fun ⟨⟨_, _⟩, hij⟩ ↦ Subtype.ext (Prod.ext rfl hij)
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr heq] at hcompl
    rw [Fintype.card_congr hdiag, Fintype.card_prod, Fintype.card_fin] at hcompl
    rw [hcompl, sq]
  have h2 : Fintype.card {n : Fin N // 0 < n.val} = N - 1 := by
    cases N with
    | zero =>
      simp only [Nat.zero_sub]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun n ↦ Fin.elim0 n.val⟩
    | succ k =>
      have hsucc : {n : Fin (k + 1) // 0 < n.val} ≃ Fin k :=
        { toFun := fun n ↦ ⟨n.val.val - 1, by have := n.val.isLt; have := n.property; omega⟩
          invFun := fun i ↦ ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, Nat.succ_pos _⟩
          left_inv := fun ⟨⟨a, ha⟩, h0⟩ ↦ Subtype.ext (Fin.ext (Nat.sub_add_cancel h0))
          right_inv := fun ⟨a, ha⟩ ↦ Fin.ext (Nat.add_sub_cancel a 1) }
      rw [Fintype.card_congr hsucc, Fintype.card_fin, Nat.add_sub_cancel]
  rw [h1, h2]
  cases N with
  | zero => rfl
  | succ k =>
    have hk : k + 1 ≤ (k + 1) ^ 2 := Nat.le_self_pow (by decide) (k + 1)
    omega

/-! ### Generalized Gell-Mann Generators -/

private noncomputable def diagCoeff (n : ℕ) : ℝ :=
  1 / Real.sqrt (2 * ((n : ℝ) + 1) * (n : ℝ))

private lemma diagCoeff_pos {n : ℕ} (hn : 0 < n) : 0 < diagCoeff n := by
  unfold diagCoeff
  apply div_pos one_pos
  apply Real.sqrt_pos.mpr
  positivity

private lemma diagCoeff_sq {n : ℕ} (hn : 0 < n) :
    (diagCoeff n) ^ 2 = 1 / (2 * ((n : ℝ) + 1) * (n : ℝ)) := by
  unfold diagCoeff
  rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]

private lemma diagWeight_sum_sq {N : ℕ} (n : Fin N) (hn : 0 < n.val) :
    ∑ k : Fin N, (if k.val < n.val then (1 : ℝ) else if k = n then -(n.val : ℝ) else 0) ^ 2 =
      ((n.val : ℝ) + 1) * (n.val : ℝ) := by
  have h1 : ∀ k : Fin N,
      (if k.val < n.val then (1 : ℝ) else if k = n then -(n.val : ℝ) else 0) ^ 2 =
        (if k.val < n.val then (1 : ℝ) else 0) +
          (if k = n then (n.val : ℝ) ^ 2 else 0) := by
    intro k
    by_cases hk : k.val < n.val
    · have hne : k ≠ n := fun h ↦ by subst h; omega
      simp [hk, hne]
    · by_cases heq : k = n
      · subst heq; simp
      · simp [hk, heq]
  simp_rw [h1, Finset.sum_add_distrib]
  have hlt_card : (Finset.univ.filter fun k : Fin N ↦ k.val < n.val).card = n.val := by
    rw [← Fintype.card_coe]
    refine (Fintype.card_congr
      { toFun := fun k ↦ ⟨k.val.val, (Finset.mem_filter.mp k.property).2⟩
        invFun := fun i ↦ ⟨⟨i.val, lt_trans i.isLt n.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }).trans (Fintype.card_fin n.val)
  have hne_sum : (∑ k : Fin N, if k.val < n.val then (1 : ℝ) else 0) = n.val := by
    rw [Finset.sum_boole, hlt_card]
  have heq_sum : (∑ k : Fin N, if k = n then (n.val : ℝ) ^ 2 else 0) = (n.val : ℝ) ^ 2 := by
    simp
  rw [hne_sum, heq_sum]
  ring

/-- The trace-normalized generalized Gell-Mann generator `T_α` in `Matrix (Fin N) (Fin N) ℂ`,
satisfying `T_αᴴ = T_α`, `trace T_α = 0`, and `trace (T_α * T_β) = (1 / 2) δ_{αβ}`. -/
noncomputable def gellMannGenerator {N : ℕ} : GellMannLabel N → Matrix (Fin N) (Fin N) ℂ
  | .symm m n _ => (1 / 2 : ℂ) • (Matrix.single m n 1 + Matrix.single n m 1)
  | .asymm m n _ => (-Complex.I / 2) • (Matrix.single m n 1 - Matrix.single n m 1)
  | .diag n _ =>
      ((1 / Real.sqrt (2 * ((n.val : ℝ) + 1) * (n.val : ℝ)) : ℝ) : ℂ) •
        Matrix.diagonal fun k : Fin N ↦
          if k.val < n.val then (1 : ℂ) else if k = n then -(n.val : ℂ) else 0

/-- Definitional formula for `gellMannGenerator`. -/
theorem gellMannGenerator_def {N : ℕ} (α : GellMannLabel N) :
    gellMannGenerator α = match α with
      | .symm m n _ => (1 / 2 : ℂ) • (Matrix.single m n 1 + Matrix.single n m 1)
      | .asymm m n _ => (-Complex.I / 2) • (Matrix.single m n 1 - Matrix.single n m 1)
      | .diag n _ =>
          ((1 / Real.sqrt (2 * ((n.val : ℝ) + 1) * (n.val : ℝ)) : ℝ) : ℂ) •
            Matrix.diagonal fun k : Fin N ↦
              if k.val < n.val then (1 : ℂ) else if k = n then -(n.val : ℂ) else 0 := by
  cases α <;> rfl

/-- Entrywise evaluation of a symmetric Gell-Mann generator. -/
@[simp]
theorem gellMannGenerator_symm_apply {N : ℕ} {m n : Fin N} (h : m < n) (i j : Fin N) :
    gellMannGenerator (.symm m n h) i j =
      if (i = m ∧ j = n) ∨ (i = n ∧ j = m) then (1 / 2 : ℂ) else 0 := by
  rw [gellMannGenerator_def]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
  by_cases h1 : i = m ∧ j = n
  · rcases h1 with ⟨rfl, rfl⟩
    simp [h.ne, h.ne']
  · by_cases h2 : i = n ∧ j = m
    · rcases h2 with ⟨rfl, rfl⟩
      simp [h.ne, h.ne']
    · have h1' : ¬(m = i ∧ n = j) := fun ⟨a, b⟩ ↦ h1 ⟨a.symm, b.symm⟩
      have h2' : ¬(n = i ∧ m = j) := fun ⟨a, b⟩ ↦ h2 ⟨a.symm, b.symm⟩
      simp [h1, h2, h1', h2']

/-- Entrywise evaluation of an antisymmetric Gell-Mann generator. -/
@[simp]
theorem gellMannGenerator_asymm_apply {N : ℕ} {m n : Fin N} (h : m < n) (i j : Fin N) :
    gellMannGenerator (.asymm m n h) i j =
      if i = m ∧ j = n then -Complex.I / 2
      else if i = n ∧ j = m then Complex.I / 2
      else 0 := by
  rw [gellMannGenerator_def]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
  by_cases h1 : i = m ∧ j = n
  · rcases h1 with ⟨rfl, rfl⟩
    simp [h.ne]
  · by_cases h2 : i = n ∧ j = m
    · rcases h2 with ⟨rfl, rfl⟩
      simp [h.ne']
      ring
    · have h1' : ¬(m = i ∧ n = j) := fun ⟨a, b⟩ ↦ h1 ⟨a.symm, b.symm⟩
      have h2' : ¬(n = i ∧ m = j) := fun ⟨a, b⟩ ↦ h2 ⟨a.symm, b.symm⟩
      simp [h1, h2, h1', h2']

/-- Entrywise evaluation of a diagonal (Cartan) Gell-Mann generator. -/
@[simp]
theorem gellMannGenerator_diag_apply {N : ℕ} {n : Fin N} (hn : 0 < n.val) (i j : Fin N) :
    gellMannGenerator (.diag n hn) i j =
      if i = j then
        if i.val < n.val then
          ((1 / Real.sqrt (2 * ((n.val : ℝ) + 1) * (n.val : ℝ)) : ℝ) : ℂ)
        else if i = n then
          ((-(n.val : ℝ) / Real.sqrt (2 * ((n.val : ℝ) + 1) * (n.val : ℝ)) : ℝ) : ℂ)
        else 0
      else 0 := by
  rw [gellMannGenerator_def]
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    by_cases hlt : i.val < n.val
    · simp [hlt]
    · by_cases heq : i = n
      · subst heq; simp; ring
      · simp [hlt, heq]
  · simp [hij]

/-- Every generalized Gell-Mann generator is Hermitian. -/
theorem isHermitian_gellMannGenerator {N : ℕ} (α : GellMannLabel N) :
    (gellMannGenerator α).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  cases α with
  | symm m n h =>
    simp only [gellMannGenerator_symm_apply, Complex.star_def]
    by_cases h1 : (j = m ∧ i = n) ∨ (j = n ∧ i = m)
    · have h2 : (i = m ∧ j = n) ∨ (i = n ∧ j = m) := by tauto
      simp [h1, h2, map_ofNat]
    · have h2 : ¬((i = m ∧ j = n) ∨ (i = n ∧ j = m)) := by tauto
      simp [h1, h2]
  | asymm m n h =>
    simp only [gellMannGenerator_asymm_apply, Complex.star_def]
    by_cases h1 : i = m ∧ j = n
    · rcases h1 with ⟨rfl, rfl⟩
      simp [h.ne, h.ne', map_div₀, Complex.conj_I, map_ofNat]
    · by_cases h2 : i = n ∧ j = m
      · rcases h2 with ⟨rfl, rfl⟩
        simp [h.ne, h.ne', map_div₀, Complex.conj_I, map_ofNat]
      · have h1' : ¬(j = m ∧ i = n) := fun ⟨a, b⟩ ↦ h2 ⟨b, a⟩
        have h2' : ¬(j = n ∧ i = m) := fun ⟨a, b⟩ ↦ h1 ⟨b, a⟩
        simp [h1, h2, h1', h2']
  | diag n hn =>
    simp only [gellMannGenerator_diag_apply, Complex.star_def]
    by_cases hij : i = j
    · subst hij
      split_ifs <;> simp [Complex.conj_ofReal]
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]

/-- Every generalized Gell-Mann generator has trace zero. -/
@[simp]
theorem trace_gellMannGenerator {N : ℕ} (α : GellMannLabel N) :
    (gellMannGenerator α).trace = 0 := by
  cases α with
  | symm m n h =>
    rw [gellMannGenerator_def, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_single_eq_of_ne m n _ h.ne, Matrix.trace_single_eq_of_ne n m _ h.ne',
      add_zero, smul_zero]
  | asymm m n h =>
    rw [gellMannGenerator_def, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_single_eq_of_ne m n _ h.ne, Matrix.trace_single_eq_of_ne n m _ h.ne',
      sub_zero, smul_zero]
  | diag n hn =>
    rw [gellMannGenerator_def, Matrix.trace_smul, Matrix.trace_diagonal]
    have hsplit : ∀ k : Fin N,
        (if k.val < n.val then (1 : ℂ) else if k = n then -(n.val : ℂ) else 0) =
          (if k.val < n.val then (1 : ℂ) else 0) + (if k = n then -(n.val : ℂ) else 0) := by
      intro k
      by_cases hk : k.val < n.val
      · have hne : k ≠ n := fun h ↦ by subst h; omega
        simp [hk, hne]
      · by_cases heq : k = n
        · subst heq; simp
        · simp [hk, heq]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hlt_card : (Finset.univ.filter fun k : Fin N ↦ k.val < n.val).card = n.val := by
      rw [← Fintype.card_coe]
      refine (Fintype.card_congr
        { toFun := fun k ↦ ⟨k.val.val, (Finset.mem_filter.mp k.property).2⟩
          invFun := fun i ↦ ⟨⟨i.val, lt_trans i.isLt n.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }).trans (Fintype.card_fin n.val)
    have hsum1 : (∑ k : Fin N, if k.val < n.val then (1 : ℂ) else 0) = n.val := by
      rw [Finset.sum_boole, hlt_card]
    rw [hsum1]
    simp

/-- Every generalized Gell-Mann generator lies in `tracelessHermitian (Fin N)`. -/
theorem gellMannGenerator_mem_tracelessHermitian {N : ℕ} (α : GellMannLabel N) :
    gellMannGenerator α ∈ tracelessHermitian (Fin N) :=
  ⟨isHermitian_gellMannGenerator α, trace_gellMannGenerator α⟩

private lemma trace_gellMannGenerator_mul_symm_left {N : ℕ} {m n : Fin N} (h : m < n)
    (X : Matrix (Fin N) (Fin N) ℂ) :
    (gellMannGenerator (.symm m n h) * X).trace = (1 / 2 : ℂ) * (X n m + X m n) := by
  rw [gellMannGenerator_def, Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul, Matrix.trace_add,
    Matrix.trace_single_mul, Matrix.trace_single_mul]
  simp only [smul_eq_mul, one_mul]

private lemma trace_gellMannGenerator_mul_asymm_left {N : ℕ} {m n : Fin N} (h : m < n)
    (X : Matrix (Fin N) (Fin N) ℂ) :
    (gellMannGenerator (.asymm m n h) * X).trace = (-Complex.I / 2 : ℂ) * (X n m - X m n) := by
  rw [gellMannGenerator_def, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub,
    Matrix.trace_single_mul, Matrix.trace_single_mul]
  simp only [smul_eq_mul, one_mul]

private lemma trace_gellMannGenerator_mul_diag_left {N : ℕ} {n : Fin N} (hn : 0 < n.val)
    (X : Matrix (Fin N) (Fin N) ℂ) :
    (gellMannGenerator (.diag n hn) * X).trace =
      ((diagCoeff n.val : ℝ) : ℂ) *
        (∑ k : Fin N, (if k.val < n.val then (1 : ℂ) else if k = n then -(n.val : ℂ) else 0) *
          X k k) := by
  rw [gellMannGenerator_def, Matrix.smul_mul, Matrix.trace_smul]
  simp [Matrix.trace, Matrix.diagonal_mul, smul_eq_mul, diagCoeff]

/-- Trace orthonormality of the generalized Gell-Mann generators:
`trace (T_α * T_β) = (1 / 2) δ_{αβ}`. -/
theorem trace_gellMannGenerator_mul {N : ℕ} (α β : GellMannLabel N) :
    (gellMannGenerator α * gellMannGenerator β).trace = if α = β then (1 / 2 : ℂ) else 0 := by
  cases α with
  | symm m n h =>
    rw [trace_gellMannGenerator_mul_symm_left h]
    cases β with
    | symm m' n' h' =>
      by_cases heq : m = m' ∧ n = n'
      · rcases heq with ⟨rfl, rfl⟩
        simp [gellMannGenerator_symm_apply h, h.ne']
        ring
      · have hne : GellMannLabel.symm m n h ≠ GellMannLabel.symm m' n' h' := by
          intro hc; cases hc; exact heq ⟨rfl, rfl⟩
        simp only [hne, ↓reduceIte, gellMannGenerator_symm_apply h']
        have h1 : ¬((n = m' ∧ m = n') ∨ (n = n' ∧ m = m')) := fun hc ↦ by
          rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact lt_asymm h h'
          · exact heq ⟨rfl, rfl⟩
        have h2 : ¬((m = m' ∧ n = n') ∨ (m = n' ∧ n = m')) := fun hc ↦ by
          rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact heq ⟨rfl, rfl⟩
          · exact lt_asymm h h'
        simp [h1, h2]
    | asymm m' n' h' =>
      have hne : GellMannLabel.symm m n h ≠ GellMannLabel.asymm m' n' h' := by simp
      simp only [hne, ↓reduceIte, gellMannGenerator_asymm_apply h']
      by_cases heq : m = m' ∧ n = n'
      · rcases heq with ⟨rfl, rfl⟩
        simp [h.ne, h.ne']
        ring
      · have h1 : ¬(n = m' ∧ m = n') := fun ⟨hm, hn⟩ ↦ by subst hm hn; exact lt_asymm h h'
        have h2 : ¬(n = n' ∧ m = m') := fun hc ↦ heq ⟨hc.2, hc.1⟩
        have h3 : ¬(m = m' ∧ n = n') := heq
        have h4 : ¬(m = n' ∧ n = m') := fun ⟨hm, hn⟩ ↦ by subst hm hn; exact lt_asymm h h'
        simp [h1, h2, h3, h4]
    | diag n' hn' =>
      have hne : GellMannLabel.symm m n h ≠ GellMannLabel.diag n' hn' := by simp
      simp [hne, gellMannGenerator_diag_apply hn', h.ne, h.ne']
  | asymm m n h =>
    rw [trace_gellMannGenerator_mul_asymm_left h]
    cases β with
    | symm m' n' h' =>
      have hne : GellMannLabel.asymm m n h ≠ GellMannLabel.symm m' n' h' := by simp
      simp only [hne, ↓reduceIte, gellMannGenerator_symm_apply h']
      by_cases heq : m = m' ∧ n = n'
      · rcases heq with ⟨rfl, rfl⟩
        simp [h.ne, h.ne']
      · have h1 : ¬((n = m' ∧ m = n') ∨ (n = n' ∧ m = m')) := fun hc ↦ by
          rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact lt_asymm h h'
          · exact heq ⟨rfl, rfl⟩
        have h2 : ¬((m = m' ∧ n = n') ∨ (m = n' ∧ n = m')) := fun hc ↦ by
          rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact heq ⟨rfl, rfl⟩
          · exact lt_asymm h h'
        simp [h1, h2]
    | asymm m' n' h' =>
      by_cases heq : m = m' ∧ n = n'
      · rcases heq with ⟨rfl, rfl⟩
        simp only [↓reduceIte, gellMannGenerator_asymm_apply h, h.ne', false_and, ↓reduceIte,
          true_and, h.ne]
        ring_nf
        rw [Complex.I_sq]
        norm_num
      · have hne : GellMannLabel.asymm m n h ≠ GellMannLabel.asymm m' n' h' := by
          intro hc; cases hc; exact heq ⟨rfl, rfl⟩
        simp only [hne, ↓reduceIte, gellMannGenerator_asymm_apply h']
        have h1 : ¬(n = m' ∧ m = n') := fun ⟨hm, hn⟩ ↦ by subst hm hn; exact lt_asymm h h'
        have h2 : ¬(n = n' ∧ m = m') := fun hc ↦ heq ⟨hc.2, hc.1⟩
        have h3 : ¬(m = m' ∧ n = n') := heq
        have h4 : ¬(m = n' ∧ n = m') := fun ⟨hm, hn⟩ ↦ by subst hm hn; exact lt_asymm h h'
        simp [h1, h2, h3, h4]
    | diag n' hn' =>
      have hne : GellMannLabel.asymm m n h ≠ GellMannLabel.diag n' hn' := by simp
      simp [hne, gellMannGenerator_diag_apply hn', h.ne, h.ne']
  | diag n hn =>
    rw [trace_gellMannGenerator_mul_diag_left hn]
    cases β with
    | symm m' n' h' =>
      have hne : GellMannLabel.diag n hn ≠ GellMannLabel.symm m' n' h' := by simp
      have hz1 : ∀ k : Fin N, ¬(k = m' ∧ k = n') := fun k ⟨h1, h2⟩ ↦ h'.ne (h1.symm.trans h2)
      have hz2 : ∀ k : Fin N, ¬(k = n' ∧ k = m') := fun k ⟨h1, h2⟩ ↦ h'.ne' (h1.symm.trans h2)
      simp [hne, gellMannGenerator_symm_apply h', hz1, hz2]
    | asymm m' n' h' =>
      have hne : GellMannLabel.diag n hn ≠ GellMannLabel.asymm m' n' h' := by simp
      have hz1 : ∀ k : Fin N, ¬(k = m' ∧ k = n') := fun k ⟨h1, h2⟩ ↦ h'.ne (h1.symm.trans h2)
      have hz2 : ∀ k : Fin N, ¬(k = n' ∧ k = m') := fun k ⟨h1, h2⟩ ↦ h'.ne' (h1.symm.trans h2)
      simp [hne, gellMannGenerator_asymm_apply h', hz1, hz2]
    | diag n' hn' =>
      by_cases heq : n = n'
      · subst heq
        simp only [↓reduceIte, gellMannGenerator_diag_apply hn]
        have hmul : ∀ k : Fin N,
            (if k.val < n.val then (1 : ℂ) else if k = n then -(n.val : ℂ) else 0) *
              (if k.val < n.val then
                  ((1 / Real.sqrt (2 * ((n.val : ℝ) + 1) * (n.val : ℝ)) : ℝ) : ℂ)
                else if k = n then
                  ((-(n.val : ℝ) / Real.sqrt (2 * ((n.val : ℝ) + 1) * (n.val : ℝ)) : ℝ) : ℂ)
                else 0) =
              ((diagCoeff n.val *
                (if k.val < n.val then (1 : ℝ) else if k = n then -(n.val : ℝ) else 0) ^ 2 : ℝ) :
                  ℂ) := by
          intro k
          by_cases hlt : k.val < n.val
          · simp [hlt, diagCoeff]
          · by_cases heq' : k = n
            · subst heq'
              simp only [lt_self_iff_false, ↓reduceIte, diagCoeff]
              push_cast
              ring
            · simp [hlt, heq']
        simp_rw [hmul, ← Complex.ofReal_sum, ← Finset.mul_sum, diagWeight_sum_sq n hn]
        have hsum_cast : ((diagCoeff n.val : ℝ) : ℂ) *
            ((diagCoeff n.val * (((n.val : ℝ) + 1) * (n.val : ℝ)) : ℝ) : ℂ) =
              (((diagCoeff n.val) ^ 2 * (((n.val : ℝ) + 1) * (n.val : ℝ)) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hsum_cast, diagCoeff_sq hn]
        have hden : (2 * ((n.val : ℝ) + 1) * (n.val : ℝ)) ≠ 0 := by positivity
        have hreal : (1 / (2 * ((n.val : ℝ) + 1) * (n.val : ℝ))) *
            (((n.val : ℝ) + 1) * (n.val : ℝ)) = 1 / 2 := by
          field_simp [hden]
        rw [hreal]
        norm_num
      · have hne : GellMannLabel.diag n hn ≠ GellMannLabel.diag n' hn' := fun hc ↦
          heq (by cases hc; rfl)
        simp only [hne, ↓reduceIte]
        suffices hsum : (∑ k : Fin N,
            (if k.val < n.val then (1 : ℂ) else if k = n then -(n.val : ℂ) else 0) *
              gellMannGenerator (.diag n' hn') k k) = 0 by
          rw [hsum, mul_zero]
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · have hzero : ∀ k : Fin N,
              (if k.val < n.val then (1 : ℂ) else if k = n then -(n.val : ℂ) else 0) *
                gellMannGenerator (.diag n' hn') k k =
                  ((1 / Real.sqrt (2 * ((n'.val : ℝ) + 1) * (n'.val : ℝ)) : ℝ) : ℂ) *
                    (if k.val < n.val then (1 : ℂ) else if k = n then -(n.val : ℂ) else 0) := by
            intro k
            by_cases hk : k.val ≤ n.val
            · have hkn' : k.val < n'.val := lt_of_le_of_lt hk hlt
              simp [gellMannGenerator_diag_apply hn', hkn', mul_comm]
            · have hk1 : ¬k.val < n.val := by omega
              have hk2 : k ≠ n := fun hc ↦ by subst hc; omega
              simp [hk1, hk2]
          simp_rw [hzero, ← Finset.mul_sum]
          have htr := trace_gellMannGenerator (.diag n hn)
          rw [gellMannGenerator_def, Matrix.trace_smul, Matrix.trace_diagonal, smul_eq_mul] at htr
          have hdc : ((diagCoeff n.val : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (diagCoeff_pos hn).ne'
          rw [(mul_eq_zero.mp htr).resolve_left hdc, mul_zero]
        · have hzero : ∀ k : Fin N,
              (if k.val < n.val then (1 : ℂ) else if k = n then -(n.val : ℂ) else 0) *
                gellMannGenerator (.diag n' hn') k k =
                  gellMannGenerator (.diag n' hn') k k := by
            intro k
            by_cases hk : k.val ≤ n'.val
            · have hkn : k.val < n.val := lt_of_le_of_lt hk hgt
              simp [hkn]
            · have hkn' : ¬k.val < n'.val := by omega
              have hne' : k ≠ n' := fun hc ↦ by subst hc; omega
              simp [gellMannGenerator_diag_apply hn', hkn', hne']
          simp_rw [hzero]
          have htr := trace_gellMannGenerator (.diag n' hn')
          simpa [Matrix.trace] using htr

/-- Squared trace norm of a generalized Gell-Mann generator is `1 / 2`. -/
@[simp]
theorem trace_gellMannGenerator_mul_self {N : ℕ} (α : GellMannLabel N) :
    (gellMannGenerator α * gellMannGenerator α).trace = 1 / 2 := by
  simp [trace_gellMannGenerator_mul]

/-- Distinct generalized Gell-Mann generators are trace-orthogonal. -/
theorem trace_gellMannGenerator_mul_of_ne {N : ℕ} {α β : GellMannLabel N} (h : α ≠ β) :
    (gellMannGenerator α * gellMannGenerator β).trace = 0 := by
  simp [trace_gellMannGenerator_mul, h]

/-- Skew-Hermitian Gell-Mann basis element `-i • T_α` in `su (Fin N)`. -/
noncomputable def gellMannSu {N : ℕ} (α : GellMannLabel N) : su (Fin N) :=
  tracelessHermitianEquivSu (Fin N)
    ⟨gellMannGenerator α, gellMannGenerator_mem_tracelessHermitian α⟩

/-- Underlying matrix of `gellMannSu α`. -/
@[simp]
theorem coe_gellMannSu {N : ℕ} (α : GellMannLabel N) :
    (gellMannSu α : Matrix (Fin N) (Fin N) ℂ) = -Complex.I • gellMannGenerator α := by
  rw [gellMannSu, coe_tracelessHermitianEquivSu_apply]

/-! ### Completeness, Expansion, and Basis of `su(N)` -/

/-- For Hermitian `A`, `trace (A * T_α)` is real. -/
theorem trace_mul_gellMannGenerator_im_eq_zero {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (α : GellMannLabel N) :
    (A * gellMannGenerator α).trace.im = 0 := by
  have hconj : star (A * gellMannGenerator α).trace = (A * gellMannGenerator α).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq,
      (isHermitian_gellMannGenerator α).eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Twice `trace (A * T_α).re` equals twice the trace bilinear form `traceBilinForm`. -/
theorem two_trace_mul_gellMannGenerator_re {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (α : GellMannLabel N) :
    2 * (A * gellMannGenerator α).trace.re =
      2 * traceBilinForm (Fin N) (-Complex.I • gellMannGenerator α) (-Complex.I • A) := by
  rw [traceBilinForm_apply, Matrix.conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I,
    neg_neg, (isHermitian_gellMannGenerator α).eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_neg, Complex.I_mul_I, neg_neg, one_smul, Matrix.trace_mul_comm (gellMannGenerator α) A]

private lemma eq_zero_of_diag_of_trace_eq_zero_of_diag_ortho {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hdiag : ∀ i j : Fin N, i ≠ j → A i j = 0)
    (htr : A.trace = 0)
    (hgm : ∀ (n : Fin N) (hn : 0 < n.val), (gellMannGenerator (.diag n hn) * A).trace = 0) :
    A = 0 := by
  have hkill : ∀ m : ℕ, ∀ k : Fin N, N - m ≤ k.val → A k k = 0 := by
    intro m
    induction m with
    | zero =>
      intro k hk
      exact absurd hk (by omega)
    | succ m ih =>
      intro k hk
      by_cases hkm : N - m ≤ k.val
      · exact ih k hkm
      · have hk_eq : k.val = N - (m + 1) := by omega
        by_cases hk0 : k.val = 0
        · have hrest : ∀ j : Fin N, j ≠ k → A j j = 0 := by
            intro j hj
            have hjk : N - m ≤ j.val := by
              have hval : j.val ≠ k.val := fun hv ↦ hj (Fin.ext hv)
              omega
            exact ih j hjk
          have hsum : A.trace = A k k := by
            rw [Matrix.trace, Finset.sum_eq_single k]
            · rfl
            · intro j _ hj; exact hrest j hj
            · intro hmem; exact absurd (Finset.mem_univ k) hmem
          rw [← hsum, htr]
        · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
          have hsum_tail : ∑ j : Fin N,
              (if j.val < k.val then A j j else if j = k then A k k else 0) = 0 := by
            have hsplit : ∀ j : Fin N, A j j =
                (if j.val < k.val then A j j else if j = k then A k k else 0) +
                  (if k.val < j.val then A j j else 0) := by
              intro j
              by_cases hlt : j.val < k.val
              · have hgt : ¬(k.val < j.val) := by omega
                simp [hlt, hgt]
              · by_cases heq : j = k
                · subst heq; simp
                · have hgt : k.val < j.val := by
                    have hv : j.val ≠ k.val := fun hv ↦ heq (Fin.ext hv)
                    omega
                  simp [hlt, heq, hgt]
            have htr' : (∑ j : Fin N, A j j) = 0 := htr
            have htr_split : (∑ j : Fin N,
                ((if j.val < k.val then A j j else if j = k then A k k else 0) +
                  (if k.val < j.val then A j j else 0))) = 0 :=
              (Finset.sum_congr rfl fun j _ ↦ (hsplit j).symm).trans htr'
            rw [Finset.sum_add_distrib] at htr_split
            have htail : (∑ j : Fin N, if k.val < j.val then A j j else 0) = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              split_ifs with hkj
              · exact ih j (by omega)
              · rfl
            rw [htail, add_zero] at htr_split
            exact htr_split
          have hdiag_eq : ∑ j : Fin N,
              (if j.val < k.val then A j j else if j = k then -(k.val : ℂ) * A k k else 0) =
                0 := by
            have h0 := hgm k hkpos
            rw [trace_gellMannGenerator_mul_diag_left hkpos] at h0
            have hdc : ((diagCoeff k.val : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (diagCoeff_pos hkpos).ne'
            have h1 := (mul_eq_zero.mp h0).resolve_left hdc
            refine Eq.trans ?_ h1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hlt : j.val < k.val
            · simp [hlt]
            · by_cases heq : j = k
              · subst heq; simp
              · simp [hlt, heq]
          have hdiff := sub_eq_zero.mpr (hsum_tail.trans hdiag_eq.symm)
          rw [← Finset.sum_sub_distrib] at hdiff
          have hterm : ∀ j : Fin N,
              (if j.val < k.val then A j j else if j = k then A k k else 0) -
                (if j.val < k.val then A j j else if j = k then -(k.val : ℂ) * A k k else 0) =
                  if j = k then ((k.val : ℂ) + 1) * A k k else 0 := by
            intro j
            by_cases hlt : j.val < k.val
            · have hne : j ≠ k := fun hc ↦ by subst hc; omega
              simp [hlt, hne]
            · by_cases heq : j = k
              · subst heq; simp; ring
              · simp [hlt, heq]
          simp_rw [hterm] at hdiff
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hdiff
          have hk1_ne : (k.val : ℂ) + 1 ≠ 0 := by
            exact_mod_cast (Nat.succ_ne_zero k.val)
          exact (mul_eq_zero.mp hdiff).resolve_left hk1_ne
  ext i j
  by_cases hij : i = j
  · subst hij; exact hkill N i (by rw [Nat.sub_self]; exact Nat.zero_le _)
  · exact hdiag i j hij

/-- A matrix whose trace and Gell-Mann trace pairings all vanish must be the zero matrix. -/
theorem eq_zero_of_trace_eq_zero_of_trace_mul_gellMannGenerator {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (htr : A.trace = 0)
    (hgm : ∀ α : GellMannLabel N, (A * gellMannGenerator α).trace = 0) : A = 0 := by
  have hgm' : ∀ α : GellMannLabel N, (gellMannGenerator α * A).trace = 0 := fun α ↦ by
    rw [Matrix.trace_mul_comm]; exact hgm α
  have hoff : ∀ i j : Fin N, i ≠ j → A i j = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hs := hgm' (.symm i j hlt)
      have ha := hgm' (.asymm i j hlt)
      rw [trace_gellMannGenerator_mul_symm_left hlt] at hs
      rw [trace_gellMannGenerator_mul_asymm_left hlt] at ha
      have hsum : A j i + A i j = 0 := (mul_eq_zero.mp hs).resolve_left (by norm_num)
      have hsub : A j i - A i j = 0 :=
        (mul_eq_zero.mp ha).resolve_left
          (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num))
      linear_combination (hsum - hsub) / 2
    · have hs := hgm' (.symm j i hgt)
      have ha := hgm' (.asymm j i hgt)
      rw [trace_gellMannGenerator_mul_symm_left hgt] at hs
      rw [trace_gellMannGenerator_mul_asymm_left hgt] at ha
      have hsum : A i j + A j i = 0 := (mul_eq_zero.mp hs).resolve_left (by norm_num)
      have hsub : A i j - A j i = 0 :=
        (mul_eq_zero.mp ha).resolve_left
          (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num))
      linear_combination (hsum + hsub) / 2
  exact eq_zero_of_diag_of_trace_eq_zero_of_diag_ortho hoff htr (fun n hn ↦ hgm' (.diag n hn))

/-- Every complex `N × N` matrix expands uniquely in `{1} ∪ {T_α}` via its trace and generalized
Gell-Mann trace pairings. -/
theorem matrix_eq_tracelessProj_add_sum_gellMannGenerator {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) :
    A = (Matrix.trace A / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
      ∑ α : GellMannLabel N, (2 * (A * gellMannGenerator α).trace) • gellMannGenerator α := by
  let R : Matrix (Fin N) (Fin N) ℂ :=
    A - ((Matrix.trace A / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
      ∑ α : GellMannLabel N, (2 * (A * gellMannGenerator α).trace) • gellMannGenerator α)
  suffices hR : R = 0 from (sub_eq_zero.mp hR)
  apply eq_zero_of_trace_eq_zero_of_trace_mul_gellMannGenerator
  · simp only [R, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, Matrix.trace_sum, trace_gellMannGenerator, smul_zero, Finset.sum_const_zero,
      add_zero]
    by_cases hN : N = 0
    · subst hN; simp
    · have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      simp only [smul_eq_mul, div_mul_cancel₀ _ hNc, sub_self]
  · intro β
    simp only [R, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.sum_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum,
      trace_gellMannGenerator, smul_zero, zero_add, trace_gellMannGenerator_mul]
    simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

/-- Expansion of a traceless Hermitian matrix in the generalized Gell-Mann generators with real
coefficients. -/
theorem tracelessHermitian_eq_sum_gellMannGenerator {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A ∈ tracelessHermitian (Fin N)) :
    A = ∑ α : GellMannLabel N,
      (2 * (A * gellMannGenerator α).trace.re : ℝ) • gellMannGenerator α := by
  have h := matrix_eq_tracelessProj_add_sum_gellMannGenerator A
  rw [hA.2, zero_div, zero_smul, zero_add] at h
  conv_lhs => rw [h]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have him : (A * gellMannGenerator α).trace.im = 0 :=
    trace_mul_gellMannGenerator_im_eq_zero hA.1 α
  have hreal : ((2 * (A * gellMannGenerator α).trace.re : ℝ) : ℂ) =
      2 * (A * gellMannGenerator α).trace := by
    apply Complex.ext
    · simp
    · simp [him]
  rw [← hreal]
  ext i j
  simp [Complex.real_smul]

/-- Expansion of an arbitrary element of `su (Fin N)` in the basis `gellMannSu`. -/
theorem su_eq_sum_gellMannSu {N : ℕ} (A : su (Fin N)) :
    A = ∑ α : GellMannLabel N,
      (2 * traceFormOfLeU (su_le_u (Fin N)) (gellMannSu α) A) • gellMannSu α := by
  apply Subtype.ext
  have hH : ((tracelessHermitianEquivSu (Fin N)).symm A : Matrix (Fin N) (Fin N) ℂ) ∈
      tracelessHermitian (Fin N) :=
    ((tracelessHermitianEquivSu (Fin N)).symm A).property
  have hexp := tracelessHermitian_eq_sum_gellMannGenerator hH
  have hA : (A : Matrix (Fin N) (Fin N) ℂ) =
      -Complex.I • ((tracelessHermitianEquivSu (Fin N)).symm A : Matrix (Fin N) (Fin N) ℂ) := by
    have hinv := (tracelessHermitianEquivSu (Fin N)).apply_symm_apply A
    exact (congrArg Subtype.val hinv).symm
  rw [hA]
  conv_lhs => rw [hexp]
  rw [Finset.smul_sum]
  push_cast
  rw [Finset.sum_congr rfl]
  intro α _
  rw [smul_comm]
  congr 1
  rw [traceFormOfLeU_apply, coe_gellMannSu, coe_tracelessHermitianEquivSu_symm_apply]
  have htr : Matrix.trace ((-Complex.I • gellMannGenerator α)ᴴ * (A : Matrix (Fin N) (Fin N) ℂ)) =
      Matrix.trace ((Complex.I • (A : Matrix (Fin N) (Fin N) ℂ)) * gellMannGenerator α) := by
    rw [Matrix.conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
      (isHermitian_gellMannGenerator α).eq, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm]
  rw [htr]

/-- Real linear independence of `gellMannSu` in `su (Fin N)`. -/
theorem linearIndependent_gellMannSu (N : ℕ) :
    LinearIndependent ℝ (gellMannSu (N := N)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc β
  have hcoe : (∑ α : GellMannLabel N, c α • (gellMannSu α : Matrix (Fin N) (Fin N) ℂ)) = 0 := by
    have h0 := congrArg ((su (Fin N)).incl.toLinearMap) hc
    rw [map_sum, map_zero] at h0
    simpa [map_smul] using h0
  have hmat := congrArg (fun X : Matrix (Fin N) (Fin N) ℂ ↦
    ((Complex.I • X) * gellMannGenerator β).trace) hcoe
  rw [Finset.smul_sum, Matrix.sum_mul, Matrix.trace_sum] at hmat
  have hterm : ∀ α : GellMannLabel N,
      ((Complex.I • (c α • (gellMannSu α : Matrix (Fin N) (Fin N) ℂ))) *
        gellMannGenerator β).trace =
          if α = β then ((c α : ℂ) / 2) else 0 := by
    intro α
    have hmul : Complex.I • (-Complex.I • gellMannGenerator α) = gellMannGenerator α := by
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rw [smul_comm Complex.I (c α), Matrix.smul_mul, Matrix.trace_smul, coe_gellMannSu, hmul,
      trace_gellMannGenerator_mul]
    split_ifs with h
    · simp [Complex.real_smul, div_eq_mul_inv]
    · simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_zero, Matrix.zero_mul,
    Matrix.trace_zero] at hmat
  have hre := congrArg Complex.re hmat
  simp at hre
  linarith

/-- The canonical generalized Gell-Mann `ℝ`-basis of `LieAlgebra.Unitary.su (Fin N)`. -/
noncomputable def gellMannBasis (N : ℕ) : Module.Basis (GellMannLabel N) ℝ (su (Fin N)) :=
  Module.Basis.mk (linearIndependent_gellMannSu N) (by
    intro A _
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨fun α ↦ 2 * traceFormOfLeU (su_le_u (Fin N)) (gellMannSu α) A,
      (su_eq_sum_gellMannSu A).symm⟩)

/-- The basis vectors of `gellMannBasis N` are `gellMannSu`. -/
@[simp]
theorem gellMannBasis_apply {N : ℕ} (α : GellMannLabel N) :
    gellMannBasis N α = gellMannSu α := by
  simp [gellMannBasis]

/-- Real dimension of the special unitary Lie algebra `su (Fin N)` is `N ^ 2 - 1`. -/
theorem finrank_su (N : ℕ) : Module.finrank ℝ (su (Fin N)) = N ^ 2 - 1 := by
  rw [Module.finrank_eq_card_basis (gellMannBasis N), card_gellMannLabel]

/-! ### Pauli Bridge for `N = 2` -/

/-- Twice the symmetric `N = 2` Gell-Mann generator equals the Pauli matrix `σ₁`. -/
theorem two_smul_gellMannGenerator_finTwo_symm :
    (2 : ℂ) • gellMannGenerator (N := 2) (.symm 0 1 (by decide)) =
      TauCeti.pauli (Pi.single 0 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

/-- Twice the antisymmetric `N = 2` Gell-Mann generator equals the Pauli matrix `σ₂`. -/
theorem two_smul_gellMannGenerator_finTwo_asymm :
    (2 : ℂ) • gellMannGenerator (N := 2) (.asymm 0 1 (by decide)) =
      TauCeti.pauli (Pi.single 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply] <;> ring

/-- Twice the diagonal `N = 2` Gell-Mann generator equals the Pauli matrix `σ₃`. -/
theorem two_smul_gellMannGenerator_finTwo_diag :
    (2 : ℂ) • gellMannGenerator (N := 2) (.diag 1 (by decide)) =
      TauCeti.pauli (Pi.single 2 1) := by
  have hsqrt : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j
  · simp [TauCeti.pauli_apply]
    norm_num
    field_simp
    exact hsqrt.symm
  · simp [TauCeti.pauli_apply]
  · simp [TauCeti.pauli_apply]
  · simp [TauCeti.pauli_apply]
    norm_num
    field_simp
    rw [hsqrt]

/-- Expansion of `TauCeti.pauli x` in the `N = 2` Gell-Mann generators. -/
theorem gellMannGenerator_finTwo_eq_pauli (x : Fin 3 → ℝ) :
    TauCeti.pauli x =
      (2 : ℂ) • (x 0 • gellMannGenerator (N := 2) (.symm 0 1 (by decide)) +
        x 1 • gellMannGenerator (N := 2) (.asymm 0 1 (by decide)) +
        x 2 • gellMannGenerator (N := 2) (.diag 1 (by decide))) := by
  have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hx, map_add, map_add, map_smul, map_smul, map_smul,
    ← two_smul_gellMannGenerator_finTwo_symm,
    ← two_smul_gellMannGenerator_finTwo_asymm,
    ← two_smul_gellMannGenerator_finTwo_diag]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.real_smul]
  ring

end LieAlgebra.Unitary
