module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation.Basic
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation.Class

import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Tropical $Y$-Seeds, $c$-Matrix Unimodularity, and Sign-Coherent Patterns

This module develops tropical $Y$-seed and $c$-matrix dynamics for cluster algebras and cluster
scattering diagrams on top of `TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation`.

1. **Tropical $c$-vector signs and sign coherence**: `TauCeti.cVectorSign c ∈ {1, -1}` records
   whether `c : I → ℤ` has a positive entry; `TauCeti.IsSignCoherentVec c` asserts all entries are
   nonnegative or all nonpositive, flipping `TauCeti.cVectorSign` under negation when `c ≠ 0`.
2. **Square exchange and $c$-matrix mutation**: `TauCeti.squareMatrixMutation` specializes
   `TauCeti.matrixMutation` to `Function.Embedding.refl I`, commutes with transposition, and
   preserves skew-symmetrizers; `TauCeti.cMatrixMutation` is involutive at nonzero sign-coherent
   pivot rows.
3. **Tropical $Y$-seeds, transvection unimodularity, and reduced words**: `TauCeti.cMatrixMutation`
   factors through `TauCeti.rowTransvectionNegMatrix` (`E_k(b)^2 = 1`, `det = -1`), giving
   `det C = (-1) ^ w.length`, `TauCeti.ySeedCMatrixLinearEquiv`, `ℤ`-basis properties, nonvanishing
   $c$-vectors, equivalence of reduced-word (`TauCeti.HasSignCoherentYSeedPattern`) and all-word
   sign coherence, and positive/negative witnesses on `[Nontrivial I]`.

## Main declarations

- `TauCeti.cVectorSign`, `TauCeti.IsSignCoherentVec`, `TauCeti.cVectorSign_neg_of_isSignCoherentVec`
- `TauCeti.squareMatrixMutation`, `TauCeti.squareMatrixMutation_transpose`,
  `Matrix.IsSkewSymmetrizer.squareMatrixMutation`, `TauCeti.cMatrixMutation`,
  `TauCeti.cMatrixMutation_cMatrixMutation_of_isSignCoherentVec`
- `TauCeti.TropicalYSeed`, `TauCeti.initialYSeed`, `TauCeti.TropicalYSeed.mutate`,
  `TauCeti.ySeedAtWord`, `TauCeti.ySeedAtWord_singleton`, `TauCeti.matrixAtWord`,
  `TauCeti.matrixAtWord_cons`, `TauCeti.IsReducedWord`, `TauCeti.isReducedWord_pair`,
  `TauCeti.TropicalYSeed.IsSignCoherent`, `TauCeti.HasSignCoherentYSeedPattern`,
  `TauCeti.hasSignCoherentYSeedPattern_iff_forall_word`, `TauCeti.hasSignCoherentYSeedPattern_zero`
- `TauCeti.nonSkewSymmetrizablePairMatrix`, `TauCeti.nonSkewSymmetrizablePairMatrix_apply_self`,
  `TauCeti.not_isSkewSymmetrizer_nonSkewSymmetrizablePairMatrix`,
  `TauCeti.cMatrix_ySeedAtWord_nonSkewSymmetrizablePairMatrix`,
  `TauCeti.not_isSignCoherentVec_cMatrix_nonSkewSymmetrizablePairMatrix`,
  `TauCeti.not_hasSignCoherentYSeedPattern_nonSkewSymmetrizablePairMatrix`,
  `TauCeti.exists_not_hasSignCoherentYSeedPattern`
- `TauCeti.rowTransvectionNegMatrix`, `TauCeti.rowTransvectionNegMatrix_mul_self`,
  `TauCeti.det_rowTransvectionNegMatrix`, `TauCeti.det_cMatrix_ySeedAtWord`,
  `TauCeti.unimodularRowLinearEquiv`, `TauCeti.ySeedCMatrixLinearEquiv`,
  `TauCeti.linearIndependent_ySeedAtWord_cMatrix`, `TauCeti.span_ySeedAtWord_cMatrix_eq_top`,
  `TauCeti.ySeedAtWord_cMatrix_ne_zero`

## Source correspondence

- `subsec:cs-tropical-cmatrix`: `TauCeti.cVectorSign`, `TauCeti.IsSignCoherentVec`,
  `TauCeti.cVectorSign_neg_of_isSignCoherentVec`, `TauCeti.squareMatrixMutation`,
  `TauCeti.squareMatrixMutation_transpose`, `Matrix.IsSkewSymmetrizer.squareMatrixMutation`,
  `TauCeti.cMatrixMutation`, `TauCeti.cMatrixMutation_cMatrixMutation_of_isSignCoherentVec`.
- `def:cs-tropical-yseed`: `TauCeti.TropicalYSeed`, `TauCeti.initialYSeed`,
  `TauCeti.TropicalYSeed.mutate`, `TauCeti.mutate_mutate_of_isSignCoherentVec`,
  `TauCeti.ySeedAtWord`, `TauCeti.ySeedAtWord_singleton`, `TauCeti.matrixAtWord`,
  `TauCeti.matrixAtWord_cons`, `TauCeti.IsReducedWord`, `TauCeti.isReducedWord_pair`,
  `TauCeti.TropicalYSeed.IsSignCoherent`, `TauCeti.HasSignCoherentYSeedPattern`,
  `TauCeti.hasSignCoherentYSeedPattern_iff_forall_word`, `TauCeti.hasSignCoherentYSeedPattern_zero`.
- `prop:cs-transvection-unimodularity`: `TauCeti.rowTransvectionNegMatrix`,
  `TauCeti.rowTransvectionNegMatrix_mul_self`, `TauCeti.det_rowTransvectionNegMatrix`,
  `TauCeti.cMatrixMutation_eq_rowTransvectionNegMatrix_mul`, `TauCeti.det_cMatrixMutation`,
  `TauCeti.det_cMatrix_ySeedAtWord`, `TauCeti.isUnit_det_cMatrix_ySeedAtWord`,
  `TauCeti.unimodularRowLinearEquiv`, `TauCeti.ySeedCMatrixLinearEquiv`,
  `TauCeti.linearIndependent_ySeedAtWord_cMatrix`, `TauCeti.span_ySeedAtWord_cMatrix_eq_top`,
  `TauCeti.ySeedAtWord_cMatrix_ne_zero`.
- `thm:cs-framed-tropical-alignment`: `TauCeti.nonSkewSymmetrizablePairMatrix`,
  `TauCeti.nonSkewSymmetrizablePairMatrix_apply_self`,
  `TauCeti.not_isSkewSymmetrizer_nonSkewSymmetrizablePairMatrix`,
  `TauCeti.cMatrix_ySeedAtWord_nonSkewSymmetrizablePairMatrix`,
  `TauCeti.not_isSignCoherentVec_cMatrix_nonSkewSymmetrizablePairMatrix`,
  `TauCeti.not_hasSignCoherentYSeedPattern_nonSkewSymmetrizablePairMatrix`,
  `TauCeti.exists_not_hasSignCoherentYSeedPattern`.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace TauCeti

/-! ### 1. Tropical `c`-Vector Signs and Sign Coherence -/

section CVectorSign

variable {I : Type*} [Fintype I]

/-- The computable tropical sign of an integer `c`-vector: `1` if some entry is positive, `-1`
otherwise. -/
def cVectorSign (c : I → ℤ) : ℤ := if ∃ j : I, 0 < c j then 1 else -1

theorem cVectorSign_def (c : I → ℤ) : cVectorSign c = if ∃ j : I, 0 < c j then 1 else -1 := rfl

@[simp, grind =]
theorem cVectorSign_eq_one_iff {c : I → ℤ} : cVectorSign c = 1 ↔ ∃ j : I, 0 < c j := by
  by_cases h : ∃ j : I, 0 < c j <;> simp [cVectorSign_def, h]

@[simp, grind =]
theorem cVectorSign_eq_neg_one_iff {c : I → ℤ} : cVectorSign c = -1 ↔ ∀ j : I, c j ≤ 0 := by
  by_cases h : ∃ j : I, 0 < c j
  · simp only [cVectorSign_def, h, ↓reduceIte]
    refine ⟨fun _ ↦ by omega, fun hle ↦ ?_⟩
    obtain ⟨j, hj⟩ := h; exact absurd (hle j) (not_le.mpr hj)
  · simp only [cVectorSign_def, h, ↓reduceIte, true_iff]
    exact fun j ↦ not_lt.mp fun hj ↦ h ⟨j, hj⟩

/-- The tropical sign of any `c`-vector is `1` or `-1`. -/
theorem cVectorSign_eq_one_or_neg_one (c : I → ℤ) : cVectorSign c = 1 ∨ cVectorSign c = -1 := by
  by_cases h : ∃ j : I, 0 < c j
  · exact Or.inl (cVectorSign_eq_one_iff.mpr h)
  · exact Or.inr (cVectorSign_eq_neg_one_iff.mpr fun j ↦ not_lt.mp fun hj ↦ h ⟨j, hj⟩)

@[simp, grind =] theorem cVectorSign_mul_self (c : I → ℤ) : cVectorSign c * cVectorSign c = 1 := by
  rcases cVectorSign_eq_one_or_neg_one c with h | h <;> simp [h]

/-- The standard unit vector in direction `k` has tropical sign `1`. -/
theorem cVectorSign_single_one [DecidableEq I] (k : I) :
    cVectorSign (Pi.single k (1 : ℤ)) = 1 := cVectorSign_eq_one_iff.mpr ⟨k, by simp⟩

/-- The negated standard unit vector in direction `k` has tropical sign `-1`. -/
theorem cVectorSign_neg_single_one [DecidableEq I] (k : I) :
    cVectorSign (-Pi.single k (1 : ℤ)) = -1 := by
  rw [cVectorSign_eq_neg_one_iff]; intro j; by_cases h : j = k <;> simp [h]

end CVectorSign

section SignCoherentVec

variable {I : Type*}

/-- An integer vector `c : I → ℤ` is *sign-coherent* if all coordinates are nonnegative or all
coordinates are nonpositive. -/
def IsSignCoherentVec (c : I → ℤ) : Prop := (∀ j, 0 ≤ c j) ∨ (∀ j, c j ≤ 0)

theorem isSignCoherentVec_def (c : I → ℤ) :
    IsSignCoherentVec c = ((∀ j, 0 ≤ c j) ∨ (∀ j, c j ≤ 0)) := rfl

/-- Equivalence unfolding `IsSignCoherentVec c` into all-nonnegative or all-nonpositive
coordinates. -/
@[grind =] theorem isSignCoherentVec_iff {c : I → ℤ} :
    IsSignCoherentVec c ↔ (∀ j, 0 ≤ c j) ∨ (∀ j, c j ≤ 0) := Iff.rfl

@[simp, grind =]
theorem isSignCoherentVec_neg {c : I → ℤ} : IsSignCoherentVec (-c) ↔ IsSignCoherentVec c := by
  simp [isSignCoherentVec_def, or_comm]

/-- The zero vector is sign-coherent. -/
@[simp] theorem isSignCoherentVec_zero : IsSignCoherentVec (0 : I → ℤ) := Or.inl fun _ ↦ le_rfl

/-- Every coordinate multiple of a standard basis vector is sign-coherent. -/
@[simp] theorem isSignCoherentVec_single [DecidableEq I] (k : I) (a : ℤ) :
    IsSignCoherentVec (Pi.single k a) := by
  rcases le_total 0 a with ha | ha
  · refine Or.inl fun j ↦ ?_; by_cases h : j = k <;> simp [h, ha]
  · refine Or.inr fun j ↦ ?_; by_cases h : j = k <;> simp [h, ha]

/-- For a nonzero sign-coherent vector `c`, negating `c` negates its tropical sign. -/
theorem cVectorSign_neg_of_isSignCoherentVec [Fintype I] {c : I → ℤ} (hc0 : c ≠ 0)
    (hc : IsSignCoherentVec c) : cVectorSign (-c) = -cVectorSign c := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc0
  rcases hc with hpos | hneg
  · rw [cVectorSign_eq_one_iff.mpr ⟨j₀, lt_of_le_of_ne (hpos j₀) (Ne.symm hj₀)⟩,
      cVectorSign_eq_neg_one_iff.mpr fun j ↦ by simp [hpos j]]
  · rw [cVectorSign_eq_neg_one_iff.mpr hneg,
      cVectorSign_eq_one_iff.mpr ⟨j₀, by simp [lt_of_le_of_ne (hneg j₀) hj₀]⟩, neg_neg]

/-- Nontrivial positive witness on `Fin 2 → ℤ` for `TauCeti.IsSignCoherentVec`. -/
theorem exists_ne_zero_isSignCoherentVec_fin_two :
    ∃ c : Fin 2 → ℤ, c ≠ 0 ∧ IsSignCoherentVec c := by
  refine ⟨fun _ ↦ 1, fun h ↦ ?_, Or.inl fun _ ↦ by norm_num⟩
  have h0 : (1 : ℤ) = 0 := congr_fun h 0; omega

/-- Nontrivial negative witness on `Fin 2 → ℤ` showing not every integer vector is sign-coherent. -/
theorem exists_not_isSignCoherentVec_fin_two : ∃ c : Fin 2 → ℤ, ¬ IsSignCoherentVec c := by
  refine ⟨fun i ↦ if i = 0 then 1 else -1, ?_⟩
  rw [isSignCoherentVec_iff]; rintro (hpos | hneg)
  · exact absurd (hpos 1) (by decide)
  · exact absurd (hneg 0) (by decide)

end SignCoherentVec

/-! ### 2. Square Exchange Mutation and Tropical `c`-Matrix Mutation -/

section SquareMatrixMutation

variable {I : Type*} [DecidableEq I]

/-- Mutation of a square integer exchange matrix `B` in direction `k` along
`Function.Embedding.refl I`. -/
def squareMatrixMutation (B : Matrix I I ℤ) (k : I) : Matrix I I ℤ :=
  matrixMutation (Function.Embedding.refl I) B k

theorem squareMatrixMutation_def (B : Matrix I I ℤ) (k : I) :
    squareMatrixMutation B k = matrixMutation (Function.Embedding.refl I) B k := rfl

@[simp, grind =] theorem squareMatrixMutation_apply_row (B : Matrix I I ℤ) (k j : I) :
    squareMatrixMutation B k k j = -B k j := matrixMutation_refl_apply_row B k j

@[simp, grind =] theorem squareMatrixMutation_apply_col (B : Matrix I I ℤ) (k i : I) :
    squareMatrixMutation B k i k = -B i k := matrixMutation_apply_col i

/-- Entrywise formula for `TauCeti.squareMatrixMutation` away from row `k` and column `k`. -/
theorem squareMatrixMutation_apply_of_ne {B : Matrix I I ℤ} {k i j : I} (hi : i ≠ k) (hj : j ≠ k) :
    squareMatrixMutation B k i j = B i j + (B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻ :=
  matrixMutation_refl_apply_of_ne hi hj

@[simp, grind =] theorem squareMatrixMutation_squareMatrixMutation (B : Matrix I I ℤ) (k : I) :
    squareMatrixMutation (squareMatrixMutation B k) k = B :=
  matrixMutation_matrixMutation (Function.Embedding.refl I) B k

private theorem squareMatrixMutation_zero (k : I) :
    squareMatrixMutation (0 : Matrix I I ℤ) k = 0 := by
  ext i j; simp [squareMatrixMutation_def, matrixMutation_apply]

/-- Square matrix mutation commutes with matrix transposition. -/
theorem squareMatrixMutation_transpose (B : Matrix I I ℤ) (k : I) :
    (squareMatrixMutation B k)ᵀ = squareMatrixMutation Bᵀ k := by
  ext i j; by_cases hi : i = k
  · subst hi; simp
  · by_cases hj : j = k
    · subst hj; simp
    · simp only [transpose_apply, squareMatrixMutation_apply_of_ne hj hi,
        squareMatrixMutation_apply_of_ne hi hj]; ring

/-- Skew-symmetrizers of square matrices are preserved by `TauCeti.squareMatrixMutation`. -/
protected theorem _root_.Matrix.IsSkewSymmetrizer.squareMatrixMutation {B : Matrix I I ℤ}
    {s : I → ℤ} (h : B.IsSkewSymmetrizer s) (k : I) :
    (TauCeti.squareMatrixMutation B k).IsSkewSymmetrizer s := h.matrixMutation k

end SquareMatrixMutation

section CMatrixMutation

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Tropical `c`-matrix mutation in direction `k`: row `k` is negated and row `i ≠ k` gains
`(cVectorSign (C k) * B k i)⁺ • C k`. -/
def cMatrixMutation (C B : Matrix I I ℤ) (k : I) : Matrix I I ℤ :=
  Matrix.of fun i j ↦ if i = k then -C k j else C i j + (cVectorSign (C k) * B k i)⁺ * C k j

theorem cMatrixMutation_def (C B : Matrix I I ℤ) (k : I) :
    cMatrixMutation C B k = Matrix.of fun i j ↦
      if i = k then -C k j else C i j + (cVectorSign (C k) * B k i)⁺ * C k j := rfl

@[simp, grind =] theorem cMatrixMutation_apply (C B : Matrix I I ℤ) (k i j : I) :
    cMatrixMutation C B k i j =
      if i = k then -C k j else C i j + (cVectorSign (C k) * B k i)⁺ * C k j := rfl

@[simp, grind =] theorem cMatrixMutation_apply_same (C B : Matrix I I ℤ) (k : I) :
    cMatrixMutation C B k k = -C k := by ext j; simp

/-- Entrywise formula for `TauCeti.cMatrixMutation` away from pivot row `k`. -/
theorem cMatrixMutation_apply_of_ne {C B : Matrix I I ℤ} {k i : I} (hi : i ≠ k) (j : I) :
    cMatrixMutation C B k i j = C i j + (cVectorSign (C k) * B k i)⁺ * C k j := by simp [hi]

/-- Conditional involutivity of `TauCeti.cMatrixMutation` at a nonzero sign-coherent pivot row. -/
theorem cMatrixMutation_cMatrixMutation_of_isSignCoherentVec {C B : Matrix I I ℤ} {k : I}
    (hc0 : C k ≠ 0) (hc : IsSignCoherentVec (C k)) :
    cMatrixMutation (cMatrixMutation C B k) (squareMatrixMutation B k) k = C := by
  have hsign : cVectorSign (cMatrixMutation C B k k) = -cVectorSign (C k) := by
    rw [cMatrixMutation_apply_same]; exact cVectorSign_neg_of_isSignCoherentVec hc0 hc
  ext i j
  by_cases hi : i = k
  · subst hi; simp
  · rw [cMatrixMutation_apply_of_ne hi, hsign, squareMatrixMutation_apply_row,
      cMatrixMutation_apply_same, cMatrixMutation_apply_of_ne hi]
    rw [neg_mul_neg]; simp only [Pi.neg_apply]; ring

end CMatrixMutation

/-! ### 3. Tropical `Y`-Seeds and Mutation Words -/

/-- A tropical `Y`-seed on index set `I`, pairing a square integer exchange matrix `exchange` with
a square integer `c`-matrix `cMatrix` whose rows are the tropical `c`-vectors. -/
@[ext] structure TropicalYSeed (I : Type*) where
  /-- The square `I × I` integer exchange matrix of the seed. -/
  exchange : Matrix I I ℤ
  /-- The square `I × I` integer `c`-matrix whose `i`-th row is the `i`-th `c`-vector. -/
  cMatrix : Matrix I I ℤ

section MatrixAtWord

variable {I : Type*} [DecidableEq I]

/-- The initial tropical `Y`-seed associated to `B₀`, with `cMatrix = 1`. -/
def initialYSeed (B₀ : Matrix I I ℤ) : TropicalYSeed I := ⟨B₀, 1⟩

theorem initialYSeed_def (B₀ : Matrix I I ℤ) : initialYSeed B₀ = ⟨B₀, 1⟩ := rfl

@[simp, grind =]
theorem initialYSeed_exchange (B₀ : Matrix I I ℤ) : (initialYSeed B₀).exchange = B₀ := rfl

@[simp, grind =]
theorem initialYSeed_cMatrix (B₀ : Matrix I I ℤ) : (initialYSeed B₀).cMatrix = 1 := rfl

/-- The square exchange matrix obtained by mutating `B₀` left-to-right along `w`. -/
def matrixAtWord (B₀ : Matrix I I ℤ) (w : List I) : Matrix I I ℤ := w.foldl squareMatrixMutation B₀

theorem matrixAtWord_def (B₀ : Matrix I I ℤ) (w : List I) :
    matrixAtWord B₀ w = w.foldl squareMatrixMutation B₀ := rfl

@[simp, grind =] theorem matrixAtWord_nil (B₀ : Matrix I I ℤ) : matrixAtWord B₀ [] = B₀ := rfl

/-- Prepending `k` to `w` mutates `B₀` in direction `k` before evaluating along `w`. -/
@[simp, grind =] theorem matrixAtWord_cons (B₀ : Matrix I I ℤ) (k : I) (w : List I) :
    matrixAtWord B₀ (k :: w) = matrixAtWord (squareMatrixMutation B₀ k) w := rfl

/-- Evaluating `matrixAtWord B₀` at a singleton word `[k]` mutates `B₀` in direction `k`. -/
theorem matrixAtWord_singleton (B₀ : Matrix I I ℤ) (k : I) :
    matrixAtWord B₀ [k] = squareMatrixMutation B₀ k := rfl

/-- Mutating `B₀` along `w₁ ++ w₂` mutates `matrixAtWord B₀ w₁` along `w₂`. -/
@[simp, grind =] theorem matrixAtWord_append (B₀ : Matrix I I ℤ) (w₁ w₂ : List I) :
    matrixAtWord B₀ (w₁ ++ w₂) = matrixAtWord (matrixAtWord B₀ w₁) w₂ := List.foldl_append

/-- Mutating `matrixAtWord B₀ w` along `w.reverse` recovers `B₀`. -/
@[simp, grind =] theorem matrixAtWord_reverse_matrixAtWord (B₀ : Matrix I I ℤ) (w : List I) :
    matrixAtWord (matrixAtWord B₀ w) w.reverse = B₀ := by
  induction w generalizing B₀ with
  | nil => rfl
  | cons k w ih =>
    rw [matrixAtWord_cons, List.reverse_cons, matrixAtWord_append, ih, matrixAtWord_singleton,
      squareMatrixMutation_squareMatrixMutation]

private theorem matrixAtWord_zero (w : List I) : matrixAtWord (0 : Matrix I I ℤ) w = 0 := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u k ih =>
    rw [matrixAtWord_append, ih, matrixAtWord_singleton, squareMatrixMutation_zero]

/-- Skew-symmetrizers of `B₀` persist to `matrixAtWord B₀ w` for every word `w`. -/
protected theorem _root_.Matrix.IsSkewSymmetrizer.matrixAtWord {B₀ : Matrix I I ℤ} {s : I → ℤ}
    (h : B₀.IsSkewSymmetrizer s) (w : List I) :
    (TauCeti.matrixAtWord B₀ w).IsSkewSymmetrizer s := by
  induction w using List.reverseRecOn with
  | nil => exact h
  | append_singleton u k ih =>
    rw [matrixAtWord_append, matrixAtWord_singleton]; exact ih.squareMatrixMutation k

end MatrixAtWord

section YSeedAtWord

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Mutate a tropical `Y`-seed `S` in direction `k`. -/
def TropicalYSeed.mutate (S : TropicalYSeed I) (k : I) : TropicalYSeed I :=
  ⟨squareMatrixMutation S.exchange k, cMatrixMutation S.cMatrix S.exchange k⟩

theorem TropicalYSeed.mutate_def (S : TropicalYSeed I) (k : I) :
    S.mutate k = ⟨squareMatrixMutation S.exchange k, cMatrixMutation S.cMatrix S.exchange k⟩ := rfl

@[simp, grind =] theorem TropicalYSeed.mutate_exchange (S : TropicalYSeed I) (k : I) :
    (S.mutate k).exchange = squareMatrixMutation S.exchange k := rfl

@[simp, grind =] theorem TropicalYSeed.mutate_cMatrix (S : TropicalYSeed I) (k : I) :
    (S.mutate k).cMatrix = cMatrixMutation S.cMatrix S.exchange k := rfl

/-- Mutating a tropical `Y`-seed twice in direction `k` is the identity when `S.cMatrix k` is
nonzero and sign-coherent. -/
theorem mutate_mutate_of_isSignCoherentVec (S : TropicalYSeed I) {k : I} (hk0 : S.cMatrix k ≠ 0)
    (hk : IsSignCoherentVec (S.cMatrix k)) : (S.mutate k).mutate k = S := by
  ext : 1 <;> [simp; exact cMatrixMutation_cMatrixMutation_of_isSignCoherentVec hk0 hk]

/-- The tropical `Y`-seed obtained by mutating `initialYSeed B₀` left-to-right along `w`. -/
def ySeedAtWord (B₀ : Matrix I I ℤ) (w : List I) : TropicalYSeed I :=
  w.foldl TropicalYSeed.mutate (initialYSeed B₀)

theorem ySeedAtWord_def (B₀ : Matrix I I ℤ) (w : List I) :
    ySeedAtWord B₀ w = w.foldl TropicalYSeed.mutate (initialYSeed B₀) := rfl

@[simp, grind =]
theorem ySeedAtWord_nil (B₀ : Matrix I I ℤ) : ySeedAtWord B₀ [] = initialYSeed B₀ := rfl

/-- Evaluating `ySeedAtWord B₀` at a singleton word `[k]` mutates `initialYSeed B₀` at `k`. -/
@[simp, grind =] theorem ySeedAtWord_singleton (B₀ : Matrix I I ℤ) (k : I) :
    ySeedAtWord B₀ [k] = (initialYSeed B₀).mutate k := rfl

/-- Mutating along `w₁ ++ w₂` folds `TropicalYSeed.mutate` over `w₂` from `ySeedAtWord B₀ w₁`. -/
theorem ySeedAtWord_append (B₀ : Matrix I I ℤ) (w₁ w₂ : List I) :
    ySeedAtWord B₀ (w₁ ++ w₂) = w₂.foldl TropicalYSeed.mutate (ySeedAtWord B₀ w₁) :=
  List.foldl_append

@[simp, grind =] theorem ySeedAtWord_append_singleton (B₀ : Matrix I I ℤ) (w : List I) (k : I) :
    ySeedAtWord B₀ (w ++ [k]) = (ySeedAtWord B₀ w).mutate k := by
  rw [ySeedAtWord_append, List.foldl_cons, List.foldl_nil]

private theorem foldl_mutate_exchange (S : TropicalYSeed I) (w : List I) :
    (w.foldl TropicalYSeed.mutate S).exchange = matrixAtWord S.exchange w := by
  induction w generalizing S with
  | nil => rfl
  | cons k w ih => exact ih (S.mutate k)

@[simp, grind =] theorem ySeedAtWord_exchange (B₀ : Matrix I I ℤ) (w : List I) :
    (ySeedAtWord B₀ w).exchange = matrixAtWord B₀ w := foldl_mutate_exchange (initialYSeed B₀) w

end YSeedAtWord

/-! ### 4. Row Transvections with Negation and `c`-Matrix Unimodularity -/

section RowTransvectionRing

variable {I R : Type*} [DecidableEq I] [Ring R]

/-- The `I × I` matrix over `R` that negates row `k` and adds `b i` times row `k` to row `i ≠ k`,
realized as `1 - vecMulVec (Function.update (-b) k 2) (Pi.single k 1)`. -/
def rowTransvectionNegMatrix (k : I) (b : I → R) : Matrix I I R :=
  1 - vecMulVec (Function.update (-b) k 2) (Pi.single k 1)

theorem rowTransvectionNegMatrix_def (k : I) (b : I → R) :
    rowTransvectionNegMatrix k b = 1 - vecMulVec (Function.update (-b) k 2) (Pi.single k 1) := rfl

/-- Entrywise formula for `TauCeti.rowTransvectionNegMatrix k b`. -/
theorem rowTransvectionNegMatrix_apply (k : I) (b : I → R) (i j : I) :
    rowTransvectionNegMatrix k b i j =
      (1 : Matrix I I R) i j - Function.update (-b) k 2 i * (Pi.single k 1 : I → R) j := rfl

/-- Left multiplication by `TauCeti.rowTransvectionNegMatrix k b` negates row `k` and adds `b i`
times row `k` to every row `i ≠ k`. -/
theorem rowTransvectionNegMatrix_mul_apply [Fintype I] (k : I) (b : I → R) (M : Matrix I I R)
    (i j : I) :
    (rowTransvectionNegMatrix k b * M) i j =
      if i = k then -M k j else M i j + b i * M k j := by
  rw [rowTransvectionNegMatrix_def, sub_mul, one_mul, Matrix.sub_apply, Matrix.mul_apply]
  have hsum : ∑ m : I, vecMulVec (Function.update (-b) k 2) (Pi.single k 1 : I → R) i m * M m j =
      Function.update (-b) k 2 i * M k j := by
    rw [Finset.sum_eq_single k]
    · simp [vecMulVec_apply]
    · intro m _ hm; simp [vecMulVec_apply, hm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hsum]; by_cases hi : i = k
  · subst hi; simp [two_mul]
  · simp [hi, sub_neg_eq_add]

/-- Every elementary row-transvection-negation matrix is involutive (`E_k(b) * E_k(b) = 1`). -/
@[simp, grind =] theorem rowTransvectionNegMatrix_mul_self [Fintype I] (k : I) (b : I → R) :
    rowTransvectionNegMatrix k b * rowTransvectionNegMatrix k b = 1 := by
  have hdot : (Pi.single k 1 : I → R) ⬝ᵥ Function.update (-b) k 2 = ((1 : Rˣ) : R) + 1 := by
    simp [one_add_one_eq_two]
  simpa [rowTransvectionNegMatrix_def] using one_sub_vecMulVec_mul_inv (1 : Rˣ) hdot

end RowTransvectionRing

section UnimodularRows

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- The determinant of `TauCeti.rowTransvectionNegMatrix k b` is `-1` over any commutative ring. -/
@[simp, grind =] theorem det_rowTransvectionNegMatrix (k : I) (b : I → R) :
    (rowTransvectionNegMatrix k b).det = -1 := by
  rw [rowTransvectionNegMatrix_def, det_one_sub_vecMulVec]; simp; ring

/-- Explicit `R`-linear automorphism `(I → R) ≃ₗ[R] (I → R)` induced by row multiplication
`x ↦ x ᵥ* M` of a unimodular matrix `M`, with explicit inverse `x ↦ x ᵥ* M⁻¹`. -/
noncomputable def unimodularRowLinearEquiv (M : Matrix I I R) (h : IsUnit M.det) :
    (I → R) ≃ₗ[R] (I → R) where
  toFun x := x ᵥ* M
  map_add' x y := add_vecMul M x y
  map_smul' r x := by simp [smul_vecMul]
  invFun x := x ᵥ* M⁻¹
  left_inv x := by dsimp only; rw [vecMul_vecMul, mul_nonsing_inv M h, vecMul_one]
  right_inv x := by dsimp only; rw [vecMul_vecMul, nonsing_inv_mul M h, vecMul_one]

theorem unimodularRowLinearEquiv_def (M : Matrix I I R) (h : IsUnit M.det) :
    (unimodularRowLinearEquiv M h : (I → R) → (I → R)) = fun x ↦ x ᵥ* M := rfl

@[simp, grind =]
theorem unimodularRowLinearEquiv_apply (M : Matrix I I R) (h : IsUnit M.det) (x : I → R) :
    unimodularRowLinearEquiv M h x = x ᵥ* M := rfl

@[simp, grind =]
theorem unimodularRowLinearEquiv_symm_apply (M : Matrix I I R) (h : IsUnit M.det) (x : I → R) :
    (unimodularRowLinearEquiv M h).symm x = x ᵥ* M⁻¹ := rfl

/-- `unimodularRowLinearEquiv M h` sends the `i`-th standard basis vector `Pi.single i 1` to row `i`
of `M`. -/
@[grind =]
theorem unimodularRowLinearEquiv_single_one (M : Matrix I I R) (h : IsUnit M.det) (i : I) :
    unimodularRowLinearEquiv M h (Pi.single i 1) = M i := by
  rw [unimodularRowLinearEquiv_apply, single_vecMul, one_smul]; rfl

@[simp, grind =] theorem unimodularRowLinearEquiv_one (h : IsUnit (1 : Matrix I I R).det) :
    unimodularRowLinearEquiv (1 : Matrix I I R) h = LinearEquiv.refl R (I → R) := by ext x j; simp

/-- Row linear equivalences compose covariantly under matrix multiplication. -/
theorem unimodularRowLinearEquiv_mul (M N : Matrix I I R) (hM : IsUnit M.det) (hN : IsUnit N.det)
    (hMN : IsUnit (M * N).det) :
    unimodularRowLinearEquiv (M * N) hMN =
      (unimodularRowLinearEquiv M hM).trans (unimodularRowLinearEquiv N hN) := by
  ext x j; simp [vecMul_vecMul]

/-- The rows of any unimodular square matrix over a commutative ring are linearly independent. -/
theorem linearIndependent_rows_of_isUnit_det {M : Matrix I I R} (h : IsUnit M.det) :
    LinearIndependent R (fun i : I ↦ M i) := by
  let b := (Pi.basisFun R I).map (unimodularRowLinearEquiv M h)
  have hb : (fun i : I ↦ M i) = fun i : I ↦ b i := by ext i j; simp [b, Pi.basisFun_apply]
  rw [hb]; exact b.linearIndependent

/-- The rows of any unimodular square matrix over a commutative ring span `I → R`. -/
theorem span_rows_eq_top_of_isUnit_det {M : Matrix I I R} (h : IsUnit M.det) :
    Submodule.span R (Set.range fun i : I ↦ M i) = ⊤ := by
  let b := (Pi.basisFun R I).map (unimodularRowLinearEquiv M h)
  have hb : (fun i : I ↦ M i) = fun i : I ↦ b i := by ext i j; simp [b, Pi.basisFun_apply]
  rw [hb]; exact b.span_eq

end UnimodularRows

section CMatrixUnimodularity

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Tropical `c`-matrix mutation factors as left multiplication by `rowTransvectionNegMatrix`. -/
theorem cMatrixMutation_eq_rowTransvectionNegMatrix_mul (C B : Matrix I I ℤ) (k : I) :
    cMatrixMutation C B k =
      rowTransvectionNegMatrix k (fun i ↦ (cVectorSign (C k) * B k i)⁺) * C := by
  ext i j; rw [cMatrixMutation_apply, rowTransvectionNegMatrix_mul_apply]

/-- Mutating a tropical `c`-matrix in any direction negates its determinant. -/
@[simp, grind =] theorem det_cMatrixMutation (C B : Matrix I I ℤ) (k : I) :
    (cMatrixMutation C B k).det = -C.det := by
  rw [cMatrixMutation_eq_rowTransvectionNegMatrix_mul, det_mul, det_rowTransvectionNegMatrix,
    neg_one_mul]

/-- Along any mutation word `w`, `(ySeedAtWord B₀ w).cMatrix` has determinant `(-1) ^ w.length`. -/
@[simp, grind =] theorem det_cMatrix_ySeedAtWord (B₀ : Matrix I I ℤ) (w : List I) :
    (ySeedAtWord B₀ w).cMatrix.det = (-1 : ℤ) ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u k ih =>
    rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, det_cMatrixMutation, ih,
      List.length_append, List.length_singleton, pow_add, pow_one, mul_neg_one]

/-- The determinant of `(ySeedAtWord B₀ w).cMatrix` is `1` or `-1`. -/
theorem det_cMatrix_ySeedAtWord_eq_one_or_neg_one (B₀ : Matrix I I ℤ) (w : List I) :
    (ySeedAtWord B₀ w).cMatrix.det = 1 ∨ (ySeedAtWord B₀ w).cMatrix.det = -1 := by
  rw [det_cMatrix_ySeedAtWord]; exact neg_one_pow_eq_or ℤ w.length

/-- The determinant of `(ySeedAtWord B₀ w).cMatrix` is a unit in `ℤ`. -/
theorem isUnit_det_cMatrix_ySeedAtWord (B₀ : Matrix I I ℤ) (w : List I) :
    IsUnit (ySeedAtWord B₀ w).cMatrix.det := by
  rw [det_cMatrix_ySeedAtWord]; exact IsUnit.pow w.length isUnit_neg_one

/-- Canonical `ℤ`-linear automorphism `(I → ℤ) ≃ₗ[ℤ] (I → ℤ)` induced by the rows of
`(ySeedAtWord B₀ w).cMatrix`. -/
noncomputable def ySeedCMatrixLinearEquiv (B₀ : Matrix I I ℤ) (w : List I) :
    (I → ℤ) ≃ₗ[ℤ] (I → ℤ) :=
  unimodularRowLinearEquiv (ySeedAtWord B₀ w).cMatrix (isUnit_det_cMatrix_ySeedAtWord B₀ w)

theorem ySeedCMatrixLinearEquiv_def (B₀ : Matrix I I ℤ) (w : List I) :
    ySeedCMatrixLinearEquiv B₀ w = unimodularRowLinearEquiv (ySeedAtWord B₀ w).cMatrix
      (isUnit_det_cMatrix_ySeedAtWord B₀ w) := rfl

@[simp, grind =]
theorem ySeedCMatrixLinearEquiv_apply (B₀ : Matrix I I ℤ) (w : List I) (x : I → ℤ) :
    ySeedCMatrixLinearEquiv B₀ w x = x ᵥ* (ySeedAtWord B₀ w).cMatrix := rfl

@[simp, grind =]
theorem ySeedCMatrixLinearEquiv_symm_apply (B₀ : Matrix I I ℤ) (w : List I) (x : I → ℤ) :
    (ySeedCMatrixLinearEquiv B₀ w).symm x = x ᵥ* (ySeedAtWord B₀ w).cMatrix⁻¹ := rfl

/-- `ySeedCMatrixLinearEquiv B₀ w` sends `Pi.single i 1` to the `i`-th `c`-vector of
`ySeedAtWord B₀ w`. -/
@[grind =] theorem ySeedCMatrixLinearEquiv_single_one (B₀ : Matrix I I ℤ) (w : List I) (i : I) :
    ySeedCMatrixLinearEquiv B₀ w (Pi.single i 1) = (ySeedAtWord B₀ w).cMatrix i :=
  unimodularRowLinearEquiv_single_one _ _ i

/-- For every word `w`, the rows of `(ySeedAtWord B₀ w).cMatrix` are `ℤ`-linearly independent. -/
theorem linearIndependent_ySeedAtWord_cMatrix (B₀ : Matrix I I ℤ) (w : List I) :
    LinearIndependent ℤ (fun i : I ↦ (ySeedAtWord B₀ w).cMatrix i) :=
  linearIndependent_rows_of_isUnit_det (isUnit_det_cMatrix_ySeedAtWord B₀ w)

/-- For every word `w`, the rows of `(ySeedAtWord B₀ w).cMatrix` span `I → ℤ` over `ℤ`. -/
theorem span_ySeedAtWord_cMatrix_eq_top (B₀ : Matrix I I ℤ) (w : List I) :
    Submodule.span ℤ (Set.range fun i : I ↦ (ySeedAtWord B₀ w).cMatrix i) = ⊤ :=
  span_rows_eq_top_of_isUnit_det (isUnit_det_cMatrix_ySeedAtWord B₀ w)

/-- No `c`-vector of `ySeedAtWord B₀ w` ever vanishes. -/
theorem ySeedAtWord_cMatrix_ne_zero (B₀ : Matrix I I ℤ) (w : List I) (i : I) :
    (ySeedAtWord B₀ w).cMatrix i ≠ 0 := (linearIndependent_ySeedAtWord_cMatrix B₀ w).ne_zero i

end CMatrixUnimodularity

/-! ### 5. Reduced Words and Sign-Coherent `Y`-Seed Patterns -/

section ReducedWord

variable {I : Type*}

/-- A mutation word `w : List I` is *reduced* if no two adjacent mutation directions are equal. -/
def IsReducedWord (w : List I) : Prop := w.IsChain (· ≠ ·)

theorem isReducedWord_def (w : List I) : IsReducedWord w = w.IsChain (· ≠ ·) := rfl

/-- Equivalence unfolding `IsReducedWord w` into adjacent inequality along `w`. -/
@[grind =] theorem isReducedWord_iff {w : List I} : IsReducedWord w ↔ w.IsChain (· ≠ ·) := Iff.rfl

@[simp] theorem isReducedWord_nil : IsReducedWord ([] : List I) := List.isChain_nil

@[simp] theorem isReducedWord_singleton (k : I) : IsReducedWord [k] := List.isChain_singleton k

@[simp, grind =] theorem isReducedWord_cons_cons {a b : I} {w : List I} :
    IsReducedWord (a :: b :: w) ↔ a ≠ b ∧ IsReducedWord (b :: w) := List.isChain_cons_cons

/-- Any two-letter word `[u, v]` with `u ≠ v` is reduced. -/
theorem isReducedWord_pair {u v : I} (huv : u ≠ v) : IsReducedWord [u, v] :=
  isReducedWord_cons_cons.mpr ⟨huv, isReducedWord_singleton v⟩

/-- Every non-reduced word decomposes as `u ++ k :: k :: v`. -/
theorem exists_append_cons_cons_of_not_isReducedWord {w : List I} (hw : ¬ IsReducedWord w) :
    ∃ (u : List I) (k : I) (v : List I), w = u ++ k :: k :: v := by
  induction w with
  | nil => exact absurd isReducedWord_nil hw
  | cons a rest ih =>
    cases rest with
    | nil => exact absurd (isReducedWord_singleton a) hw
    | cons b tail =>
      rw [isReducedWord_cons_cons] at hw
      by_cases hab : a = b
      · subst hab; exact ⟨[], a, tail, rfl⟩
      · obtain ⟨u, k, v, huv⟩ := ih fun hbt ↦ hw ⟨hab, hbt⟩
        exact ⟨a :: u, k, v, by simp [huv]⟩

/-- A tropical `Y`-seed `S` is *sign-coherent* if every row of `S.cMatrix` is sign-coherent. -/
def TropicalYSeed.IsSignCoherent (S : TropicalYSeed I) : Prop :=
  ∀ i : I, IsSignCoherentVec (S.cMatrix i)

theorem TropicalYSeed.isSignCoherent_def (S : TropicalYSeed I) :
    S.IsSignCoherent = ∀ i : I, IsSignCoherentVec (S.cMatrix i) := rfl

/-- Equivalence characterizing `TropicalYSeed.IsSignCoherent S` as rowwise sign coherence of
`S.cMatrix`. -/
@[grind =] theorem TropicalYSeed.isSignCoherent_iff {S : TropicalYSeed I} :
    S.IsSignCoherent ↔ ∀ i : I, IsSignCoherentVec (S.cMatrix i) := Iff.rfl

@[simp] theorem isSignCoherent_initialYSeed [DecidableEq I] (B₀ : Matrix I I ℤ) :
    (initialYSeed B₀).IsSignCoherent := by
  intro i; refine Or.inl fun j ↦ ?_; by_cases hij : i = j <;> simp [hij]

end ReducedWord

section SignCoherentPattern

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An initial exchange matrix `B₀` has a *sign-coherent tropical `Y`-seed pattern* if
`ySeedAtWord B₀ w` is sign-coherent at every reduced mutation word `w`. -/
def HasSignCoherentYSeedPattern (B₀ : Matrix I I ℤ) : Prop :=
  ∀ w : List I, IsReducedWord w → (ySeedAtWord B₀ w).IsSignCoherent

theorem hasSignCoherentYSeedPattern_def (B₀ : Matrix I I ℤ) :
    HasSignCoherentYSeedPattern B₀ =
      ∀ w : List I, IsReducedWord w → (ySeedAtWord B₀ w).IsSignCoherent := rfl

/-- Equivalence unfolding `HasSignCoherentYSeedPattern B₀` into sign coherence at every reduced
mutation word. -/
@[grind =] theorem hasSignCoherentYSeedPattern_iff {B₀ : Matrix I I ℤ} :
    HasSignCoherentYSeedPattern B₀ ↔
      ∀ w : List I, IsReducedWord w → (ySeedAtWord B₀ w).IsSignCoherent := Iff.rfl

/-- Adjacent equal steps `k :: k` cancel in `ySeedAtWord` when `(ySeedAtWord B₀ u).cMatrix k` is
sign-coherent. -/
theorem ySeedAtWord_append_cons_cons_of_isSignCoherentVec {B₀ : Matrix I I ℤ} {u : List I}
    {k : I} (hk : IsSignCoherentVec ((ySeedAtWord B₀ u).cMatrix k)) (v : List I) :
    ySeedAtWord B₀ (u ++ k :: k :: v) = ySeedAtWord B₀ (u ++ v) := by
  rw [ySeedAtWord_append, List.foldl_cons, List.foldl_cons,
    mutate_mutate_of_isSignCoherentVec (ySeedAtWord B₀ u) (ySeedAtWord_cMatrix_ne_zero B₀ u k) hk,
    ← ySeedAtWord_append]

/-- Sign coherence over reduced words is equivalent to sign coherence over all words, proved by
strong induction on word length canceling adjacent equal steps. -/
theorem hasSignCoherentYSeedPattern_iff_forall_word (B₀ : Matrix I I ℤ) :
    HasSignCoherentYSeedPattern B₀ ↔ ∀ w : List I, (ySeedAtWord B₀ w).IsSignCoherent := by
  refine ⟨fun hRed ↦ ?_, fun hAll w _ ↦ hAll w⟩
  suffices hBound : ∀ n : ℕ, ∀ w : List I, w.length ≤ n → (ySeedAtWord B₀ w).IsSignCoherent from
    fun w ↦ hBound w.length w le_rfl
  intro n; induction n with
  | zero =>
    intro w hw; obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)
    exact hRed [] isReducedWord_nil
  | succ n ih =>
    intro w hw; by_cases hred : IsReducedWord w
    · exact hRed w hred
    · obtain ⟨u, k, v, rfl⟩ := exists_append_cons_cons_of_not_isReducedWord hred
      have hlen_u : u.length ≤ n := by simp at hw; omega
      have hlen_uv : (u ++ v).length ≤ n := by simp at hw ⊢; omega
      rw [ySeedAtWord_append_cons_cons_of_isSignCoherentVec (ih u hlen_u k) v]
      exact ih (u ++ v) hlen_uv


/-- The zero exchange matrix has a sign-coherent tropical `Y`-seed pattern on any `Fintype`. -/
@[simp]
theorem hasSignCoherentYSeedPattern_zero : HasSignCoherentYSeedPattern (0 : Matrix I I ℤ) := by
  rw [hasSignCoherentYSeedPattern_iff_forall_word]
  intro w; induction w using List.reverseRecOn with
  | nil => exact isSignCoherent_initialYSeed 0
  | append_singleton u k ih =>
    intro i; rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange,
      matrixAtWord_zero]
    by_cases hik : i = k
    · subst hik; rw [cMatrixMutation_apply_same, isSignCoherentVec_neg]; exact ih i
    · have hrow : cMatrixMutation (ySeedAtWord (0 : Matrix I I ℤ) u).cMatrix 0 k i =
          (ySeedAtWord (0 : Matrix I I ℤ) u).cMatrix i := by ext j; simp [hik]
      rw [hrow]; exact ih i

end SignCoherentPattern

/-! ### 6. Non-Skew-Symmetrizable Failure of Sign Coherence -/

section NonSkewSymmetrizablePairDecidable

variable {I : Type*} [DecidableEq I]

/-- The symmetric square integer matrix with `-1` at `(u, v)` and `(v, u)` and `0` elsewhere,
providing an explicit zero-diagonal non-skew-symmetrizable matrix for any distinct `u ≠ v`. -/
def nonSkewSymmetrizablePairMatrix (u v : I) : Matrix I I ℤ :=
  Matrix.of fun i j ↦ if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then -1 else 0

theorem nonSkewSymmetrizablePairMatrix_def (u v : I) :
    nonSkewSymmetrizablePairMatrix u v =
      Matrix.of fun i j ↦ if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then -1 else 0 := rfl

@[simp, grind =] theorem nonSkewSymmetrizablePairMatrix_apply (u v i j : I) :
    nonSkewSymmetrizablePairMatrix u v i j =
      if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then -1 else 0 := rfl

/-- For distinct indices `u ≠ v`, `nonSkewSymmetrizablePairMatrix u v` has zero diagonal. -/
theorem nonSkewSymmetrizablePairMatrix_apply_self {u v : I} (huv : u ≠ v) (i : I) :
    nonSkewSymmetrizablePairMatrix u v i i = 0 := by
  simp only [nonSkewSymmetrizablePairMatrix_apply, ite_eq_right_iff]
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact absurd rfl huv

/-- For distinct indices `u ≠ v`, `nonSkewSymmetrizablePairMatrix u v` admits no positive integer
skew-symmetrizer `d`. -/
theorem not_isSkewSymmetrizer_nonSkewSymmetrizablePairMatrix {u v : I} (huv : u ≠ v)
    (d : I → ℤ) : ¬ (nonSkewSymmetrizablePairMatrix u v).IsSkewSymmetrizer d := by
  intro hd
  have hu := hd.pos u
  have hv := hd.pos v
  have huv_eq := hd.mul_apply u v
  simp only [nonSkewSymmetrizablePairMatrix_apply, huv, huv.symm, and_self, or_false, or_true,
    ↓reduceIte] at huv_eq
  omega

end NonSkewSymmetrizablePairDecidable

section NonSkewSymmetrizablePairFintype

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Mutating `initialYSeed (nonSkewSymmetrizablePairMatrix u v)` along `[u, v]` for `u ≠ v` yields
`-Pi.single u 1 + Pi.single v 1` as the `u`-th row of `cMatrix`. -/
theorem cMatrix_ySeedAtWord_nonSkewSymmetrizablePairMatrix {u v : I} (huv : u ≠ v) :
    (ySeedAtWord (nonSkewSymmetrizablePairMatrix u v) [u, v]).cMatrix u =
      -Pi.single u 1 + Pi.single v 1 := by
  set B₀ := nonSkewSymmetrizablePairMatrix u v
  have hword : ySeedAtWord B₀ [u, v] = ((initialYSeed B₀).mutate u).mutate v := rfl
  have h1u : cVectorSign ((1 : Matrix I I ℤ) u) = 1 :=
    cVectorSign_eq_one_iff.mpr ⟨u, by simp⟩
  have hC1_v : ((initialYSeed B₀).mutate u).cMatrix v = Pi.single v 1 := by
    ext j
    rw [TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply_of_ne huv.symm, initialYSeed_cMatrix,
      initialYSeed_exchange, h1u]
    have hBuv : B₀ u v = -1 := by simp [B₀]
    have hpos : ((1 : ℤ) * B₀ u v)⁺ = 0 := by rw [hBuv]; rfl
    rw [hpos, zero_mul, add_zero]
    by_cases hvj : v = j <;> simp [Matrix.one_apply, hvj, eq_comm]
  have hCv_sign : cVectorSign (((initialYSeed B₀).mutate u).cMatrix v) = 1 := by
    rw [hC1_v]; exact cVectorSign_single_one v
  have hB1_vu : ((initialYSeed B₀).mutate u).exchange v u = 1 := by
    rw [TropicalYSeed.mutate_exchange, squareMatrixMutation_apply_col, initialYSeed_exchange]
    simp [B₀, huv.symm]
  ext j
  rw [hword, TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply_of_ne huv, hCv_sign, hB1_vu]
  have h1 : ((1 : ℤ) * 1)⁺ = 1 := rfl
  rw [h1, one_mul, hC1_v, TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply_same,
    initialYSeed_cMatrix, Pi.add_apply, Pi.neg_apply, Pi.neg_apply]
  by_cases huj : u = j <;> simp [Matrix.one_apply, huj, eq_comm]

/-- For distinct indices `u ≠ v`, the `u`-th `c`-vector of
`ySeedAtWord (nonSkewSymmetrizablePairMatrix u v) [u, v]` is not sign-coherent. -/
theorem not_isSignCoherentVec_cMatrix_nonSkewSymmetrizablePairMatrix {u v : I} (huv : u ≠ v) :
    ¬ IsSignCoherentVec
      ((ySeedAtWord (nonSkewSymmetrizablePairMatrix u v) [u, v]).cMatrix u) := by
  rw [cMatrix_ySeedAtWord_nonSkewSymmetrizablePairMatrix huv, isSignCoherentVec_iff]
  rintro (hpos | hneg)
  · have hu := hpos u
    simp [huv] at hu
  · have hv := hneg v
    simp [huv.symm] at hv

/-- For distinct indices `u ≠ v`, `nonSkewSymmetrizablePairMatrix u v` does not have a
sign-coherent tropical `Y`-seed pattern. -/
theorem not_hasSignCoherentYSeedPattern_nonSkewSymmetrizablePairMatrix {u v : I} (huv : u ≠ v) :
    ¬ HasSignCoherentYSeedPattern (nonSkewSymmetrizablePairMatrix u v) :=
  fun hpat ↦ not_isSignCoherentVec_cMatrix_nonSkewSymmetrizablePairMatrix huv
    (hpat [u, v] (isReducedWord_pair huv) u)

end NonSkewSymmetrizablePairFintype

/-- On every nontrivial finite index type `I`, there exists a zero-diagonal non-skew-symmetrizable
square integer matrix `B₀` whose tropical `Y`-seed pattern fails to be sign-coherent at a reduced
word of length `2`. -/
theorem exists_not_hasSignCoherentYSeedPattern {I : Type*} [Fintype I] [DecidableEq I]
    [Nontrivial I] :
    ∃ B₀ : Matrix I I ℤ,
      (∀ i : I, B₀ i i = 0) ∧
      (∀ d : I → ℤ, ¬ B₀.IsSkewSymmetrizer d) ∧
      ¬ HasSignCoherentYSeedPattern B₀ := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne I
  exact ⟨nonSkewSymmetrizablePairMatrix u v,
    nonSkewSymmetrizablePairMatrix_apply_self huv,
    not_isSkewSymmetrizer_nonSkewSymmetrizablePairMatrix huv,
    not_hasSignCoherentYSeedPattern_nonSkewSymmetrizablePairMatrix huv⟩

end TauCeti
