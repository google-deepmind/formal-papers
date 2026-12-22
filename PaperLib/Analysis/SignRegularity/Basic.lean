module

public import PaperLib.Analysis.TotalPositivity.Basic

import TauCeti.GroupTheory.Perm.Inversion

/-!
# Sign-Regular and Strictly Sign-Regular Matrices

Sign-regular (`Matrix.IsSignRegularWith`, `Matrix.IsSignRegular`) and strictly sign-regular
(`Matrix.IsStrictlySignRegularWith`, `Matrix.IsStrictlySignRegular`) matrices over ordered
commutative rings, their basic closure and sign properties, bridges to rectangular total positivity
and total nonnegativity, exchange-matrix and order-reversal symmetries, zero-padding invariance, and
`Fin 2` / `Fin 3` characterizations and separation witnesses.

## Main declarations

* Predicates & basic API: `Matrix.IsSignRegularWith`, `Matrix.IsSignRegular`,
  `Matrix.IsStrictlySignRegularWith`, `Matrix.IsStrictlySignRegular` (`_def`, `.isSignRegularWith`,
  `.isSignRegular`, `.isStrictlySignRegular`, `.congr_pattern`, `.submatrix`, `.transpose`,
  `isSignRegularWith_transpose_iff`, `isSignRegular_transpose_iff`,
  `isStrictlySignRegularWith_transpose_iff`, `isStrictlySignRegular_transpose_iff`, `.entry_sign`,
  `.entry_nonneg`, `.entry_nonpos`, `.entry_pos`, `.entry_neg`, `.entry_ne_zero`, `.pairMinor_sign`,
  `.det_sign`, `.det_ne_zero`, `.neg`, `isSignRegularWith_neg_iff`,
  `isStrictlySignRegularWith_neg_iff`, `isSignRegular_neg_iff`, `isStrictlySignRegular_neg_iff`).
* Bridges & diagonal scaling: `Matrix.isSignRegularWith_one_iff_isTotallyNonnegRect`,
  `Matrix.isStrictlySignRegularWith_one_iff_isTotallyPositive`,
  `Matrix.IsTotallyNonnegRect.isSignRegular`, `Matrix.IsTotallyPositive.isStrictlySignRegular`,
  `Matrix.isSignRegularWith_diagonal_mul_mul_diagonal_iff`,
  `Matrix.isStrictlySignRegularWith_diagonal_mul_mul_diagonal_iff`,
  `Matrix.isSignRegular_diagonal_mul_mul_diagonal_iff`,
  `Matrix.isStrictlySignRegular_diagonal_mul_mul_diagonal_iff`.
* Exchange matrix & order reversal: `Matrix.exchangeMatrix`, `Matrix.mul_exchangeMatrix`,
  `Matrix.exchangeMatrix_mul`, `Matrix.exchangeMatrix_mul_exchangeMatrix`,
  `Matrix.det_exchangeMatrix`, `Matrix.revSignPattern`, `Matrix.revSignPattern_revSignPattern`,
  `Matrix.det_submatrix_id_rev`, `Matrix.det_submatrix_rev_id`,
  `Matrix.isSignRegularWith_submatrix_id_rev_iff`,
  `Matrix.isStrictlySignRegularWith_submatrix_id_rev_iff`,
  `Matrix.isSignRegularWith_submatrix_rev_id_iff`,
  `Matrix.isStrictlySignRegularWith_submatrix_rev_id_iff`,
  `Matrix.isSignRegularWith_mul_exchangeMatrix_iff`,
  `Matrix.isStrictlySignRegularWith_mul_exchangeMatrix_iff`,
  `Matrix.isSignRegularWith_exchangeMatrix_mul_iff`,
  `Matrix.isStrictlySignRegularWith_exchangeMatrix_mul_iff`,
  `Matrix.isSignRegularWith_rev_iff`, `Matrix.isStrictlySignRegularWith_rev_iff`,
  `Matrix.isSignRegular_submatrix_id_rev_iff`,
  `Matrix.isStrictlySignRegular_submatrix_id_rev_iff`,
  `Matrix.isSignRegular_mul_exchangeMatrix_iff`,
  `Matrix.isStrictlySignRegular_mul_exchangeMatrix_iff`.
* Zero-padding, `Fin 2` characterization, & witnesses: `Matrix.padZero`,
  `Matrix.padZero_submatrix_castAdd`, `Matrix.padZero_submatrix_finSumFinEquiv`,
  `Matrix.isSignRegularWith_padZero_iff`, `Matrix.isSignRegular_padZero_iff`,
  `Matrix.isSignRegularWith_finTwo_iff`, `Matrix.isStrictlySignRegularWith_finTwo_iff`,
  `Matrix.exists_isStrictlySignRegularWith_alt_finTwo`,
  `Matrix.exists_isSignRegular_not_isStrictlySignRegular_finTwo`,
  `Matrix.exists_isStrictlySignRegularWith_alt_finThree`.

## References

* John R. Britnell, Mark Wildon, *Involutive random walks on total orders and the anti-diagonal
  eigenvalue property*, arXiv:2102.08469 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Sign-regular and strictly sign-regular predicates and basic API -/

section Predicates

variable {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ] [CommRing R] [PartialOrder R]

/-- `A : Matrix ι κ R` is **sign-regular with sign pattern `ε : ℕ → ℤˣ`** if for every `k ≥ 1`,
every `k × k` minor with strictly increasing row and column indices satisfies
`0 ≤ (ε k : R) * det`. -/
def IsSignRegularWith (ε : ℕ → ℤˣ) (A : Matrix ι κ R) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
    StrictMono rows → StrictMono cols → 0 ≤ (ε k : R) * (A.submatrix rows cols).det

theorem isSignRegularWith_def (ε : ℕ → ℤˣ) (A : Matrix ι κ R) :
    A.IsSignRegularWith ε ↔
      ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
        StrictMono rows → StrictMono cols → 0 ≤ (ε k : R) * (A.submatrix rows cols).det :=
  Iff.rfl

/-- `A : Matrix ι κ R` is **sign-regular** if it is sign-regular with respect to some sign pattern
`ε : ℕ → ℤˣ`. -/
def IsSignRegular (A : Matrix ι κ R) : Prop :=
  ∃ ε : ℕ → ℤˣ, A.IsSignRegularWith ε

theorem isSignRegular_def (A : Matrix ι κ R) :
    A.IsSignRegular ↔ ∃ ε : ℕ → ℤˣ, A.IsSignRegularWith ε := Iff.rfl

/-- `A : Matrix ι κ R` is **strictly sign-regular with sign pattern `ε : ℕ → ℤˣ`** if for every
`k ≥ 1`, every `k × k` minor with strictly increasing row and column indices satisfies
`0 < (ε k : R) * det`. -/
def IsStrictlySignRegularWith (ε : ℕ → ℤˣ) (A : Matrix ι κ R) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
    StrictMono rows → StrictMono cols → 0 < (ε k : R) * (A.submatrix rows cols).det

theorem isStrictlySignRegularWith_def (ε : ℕ → ℤˣ) (A : Matrix ι κ R) :
    A.IsStrictlySignRegularWith ε ↔
      ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
        StrictMono rows → StrictMono cols → 0 < (ε k : R) * (A.submatrix rows cols).det :=
  Iff.rfl

/-- `A : Matrix ι κ R` is **strictly sign-regular** if it is strictly sign-regular with respect to
some sign pattern `ε : ℕ → ℤˣ`. -/
def IsStrictlySignRegular (A : Matrix ι κ R) : Prop :=
  ∃ ε : ℕ → ℤˣ, A.IsStrictlySignRegularWith ε

theorem isStrictlySignRegular_def (A : Matrix ι κ R) :
    A.IsStrictlySignRegular ↔ ∃ ε : ℕ → ℤˣ, A.IsStrictlySignRegularWith ε := Iff.rfl

theorem IsStrictlySignRegularWith.isSignRegularWith {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularWith ε) : A.IsSignRegularWith ε :=
  fun _ hk _ _ hr hc ↦ (hA hk hr hc).le

theorem IsSignRegularWith.isSignRegular {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsSignRegularWith ε) : A.IsSignRegular := ⟨ε, hA⟩

theorem IsStrictlySignRegularWith.isStrictlySignRegular {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularWith ε) : A.IsStrictlySignRegular := ⟨ε, hA⟩

theorem IsStrictlySignRegularWith.isSignRegular {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularWith ε) : A.IsSignRegular :=
  hA.isSignRegularWith.isSignRegular

theorem IsStrictlySignRegular.isSignRegular {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegular) : A.IsSignRegular :=
  let ⟨ε, hε⟩ := hA; ⟨ε, hε.isSignRegularWith⟩

/-- Congruence of `IsSignRegularWith` under agreement of sign patterns on indices `k ≥ 1`. -/
theorem IsSignRegularWith.congr_pattern {ε ε' : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hε : ∀ k, 1 ≤ k → ε k = ε' k) (hA : A.IsSignRegularWith ε) : A.IsSignRegularWith ε' :=
  fun k hk _ _ hr hc ↦ hε k hk ▸ hA hk hr hc

/-- Congruence of `IsStrictlySignRegularWith` under agreement of sign patterns on indices
`k ≥ 1`. -/
theorem IsStrictlySignRegularWith.congr_pattern {ε ε' : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hε : ∀ k, 1 ≤ k → ε k = ε' k) (hA : A.IsStrictlySignRegularWith ε) :
    A.IsStrictlySignRegularWith ε' :=
  fun k hk _ _ hr hc ↦ hε k hk ▸ hA hk hr hc

protected theorem IsSignRegularWith.submatrix {ι' κ' : Type*} [PartialOrder ι'] [PartialOrder κ']
    {ε : ℕ → ℤˣ} {A : Matrix ι κ R} (hA : A.IsSignRegularWith ε) {f : ι' → ι} {g : κ' → κ}
    (hf : StrictMono f) (hg : StrictMono g) : (A.submatrix f g).IsSignRegularWith ε :=
  fun _ hk _ _ hr hc ↦ by simpa [submatrix_submatrix] using hA hk (hf.comp hr) (hg.comp hc)

protected theorem IsSignRegular.submatrix {ι' κ' : Type*} [PartialOrder ι'] [PartialOrder κ']
    {A : Matrix ι κ R} (hA : A.IsSignRegular) {f : ι' → ι} {g : κ' → κ}
    (hf : StrictMono f) (hg : StrictMono g) : (A.submatrix f g).IsSignRegular :=
  let ⟨ε, hε⟩ := hA; ⟨ε, hε.submatrix hf hg⟩

protected theorem IsStrictlySignRegularWith.submatrix {ι' κ' : Type*} [PartialOrder ι']
    [PartialOrder κ'] {ε : ℕ → ℤˣ} {A : Matrix ι κ R} (hA : A.IsStrictlySignRegularWith ε)
    {f : ι' → ι} {g : κ' → κ} (hf : StrictMono f) (hg : StrictMono g) :
    (A.submatrix f g).IsStrictlySignRegularWith ε :=
  fun _ hk _ _ hr hc ↦ by simpa [submatrix_submatrix] using hA hk (hf.comp hr) (hg.comp hc)

protected theorem IsStrictlySignRegular.submatrix {ι' κ' : Type*} [PartialOrder ι']
    [PartialOrder κ'] {A : Matrix ι κ R} (hA : A.IsStrictlySignRegular) {f : ι' → ι} {g : κ' → κ}
    (hf : StrictMono f) (hg : StrictMono g) : (A.submatrix f g).IsStrictlySignRegular :=
  let ⟨ε, hε⟩ := hA; ⟨ε, hε.submatrix hf hg⟩

protected theorem IsSignRegularWith.transpose {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsSignRegularWith ε) : Aᵀ.IsSignRegularWith ε :=
  fun _ hk _ _ hr hc ↦ by simpa [← transpose_submatrix, det_transpose] using hA hk hc hr

@[simp, grind =] theorem isSignRegularWith_transpose_iff (ε : ℕ → ℤˣ) (A : Matrix ι κ R) :
    Aᵀ.IsSignRegularWith ε ↔ A.IsSignRegularWith ε :=
  ⟨fun h ↦ by simpa using h.transpose, IsSignRegularWith.transpose⟩

protected theorem IsSignRegular.transpose {A : Matrix ι κ R} (hA : A.IsSignRegular) :
    Aᵀ.IsSignRegular :=
  let ⟨ε, hε⟩ := hA; ⟨ε, hε.transpose⟩

@[simp, grind =] theorem isSignRegular_transpose_iff (A : Matrix ι κ R) :
    Aᵀ.IsSignRegular ↔ A.IsSignRegular :=
  ⟨fun h ↦ by simpa using h.transpose, IsSignRegular.transpose⟩

protected theorem IsStrictlySignRegularWith.transpose {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularWith ε) : Aᵀ.IsStrictlySignRegularWith ε :=
  fun _ hk _ _ hr hc ↦ by simpa [← transpose_submatrix, det_transpose] using hA hk hc hr

@[simp, grind =] theorem isStrictlySignRegularWith_transpose_iff (ε : ℕ → ℤˣ) (A : Matrix ι κ R) :
    Aᵀ.IsStrictlySignRegularWith ε ↔ A.IsStrictlySignRegularWith ε :=
  ⟨fun h ↦ by simpa using h.transpose, IsStrictlySignRegularWith.transpose⟩

protected theorem IsStrictlySignRegular.transpose {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegular) : Aᵀ.IsStrictlySignRegular :=
  let ⟨ε, hε⟩ := hA; ⟨ε, hε.transpose⟩

@[simp, grind =] theorem isStrictlySignRegular_transpose_iff (A : Matrix ι κ R) :
    Aᵀ.IsStrictlySignRegular ↔ A.IsStrictlySignRegular :=
  ⟨fun h ↦ by simpa using h.transpose, IsStrictlySignRegular.transpose⟩

private lemma strictMono_finOne {α : Type*} [Preorder α] (a : α) :
    StrictMono (fun _ : Fin 1 ↦ a) :=
  fun i j hij ↦ absurd hij (by omega)

private lemma strictMono_finTwo_of_lt {α : Type*} [PartialOrder α] {a b : α} (hab : a < b) :
    StrictMono (fun u : Fin 2 ↦ if u = 0 then a else b) := fun u v huv ↦ by
  fin_cases u <;> fin_cases v <;> simp_all

/-- Entry sign bound for a sign-regular matrix: `0 ≤ (ε 1 : R) * A i j`. -/
theorem IsSignRegularWith.entry_sign {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsSignRegularWith ε) (i : ι) (j : κ) : 0 ≤ (ε 1 : R) * A i j := by
  simpa [det_fin_one] using hA (k := 1) le_rfl (strictMono_finOne i) (strictMono_finOne j)

/-- Entry strict sign bound for a strictly sign-regular matrix: `0 < (ε 1 : R) * A i j`. -/
theorem IsStrictlySignRegularWith.entry_sign {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularWith ε) (i : ι) (j : κ) : 0 < (ε 1 : R) * A i j := by
  simpa [det_fin_one] using hA (k := 1) le_rfl (strictMono_finOne i) (strictMono_finOne j)

theorem IsSignRegularWith.entry_nonneg {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsSignRegularWith ε) (hε : ε 1 = 1) (i : ι) (j : κ) : 0 ≤ A i j := by
  simpa [hε] using hA.entry_sign i j

theorem IsSignRegularWith.entry_nonpos [IsOrderedAddMonoid R] {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsSignRegularWith ε) (hε : ε 1 = -1) (i : ι) (j : κ) : A i j ≤ 0 := by
  have h := hA.entry_sign i j
  rw [hε] at h
  simpa using h

theorem IsStrictlySignRegularWith.entry_pos {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularWith ε) (hε : ε 1 = 1) (i : ι) (j : κ) : 0 < A i j := by
  simpa [hε] using hA.entry_sign i j

theorem IsStrictlySignRegularWith.entry_neg [IsOrderedAddMonoid R] {ε : ℕ → ℤˣ}
    {A : Matrix ι κ R} (hA : A.IsStrictlySignRegularWith ε) (hε : ε 1 = -1) (i : ι) (j : κ) :
    A i j < 0 := by
  have h := hA.entry_sign i j
  rw [hε] at h
  simpa using h

theorem IsStrictlySignRegularWith.entry_ne_zero {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularWith ε) (i : ι) (j : κ) : A i j ≠ 0 := by
  intro h0
  have hpos := hA.entry_sign i j
  rw [h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

theorem IsStrictlySignRegular.entry_ne_zero {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegular) (i : ι) (j : κ) : A i j ≠ 0 :=
  let ⟨_, hε⟩ := hA; hε.entry_ne_zero i j

/-- Two-by-two minor sign bound for a sign-regular matrix. -/
theorem IsSignRegularWith.pairMinor_sign {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsSignRegularWith ε) {i₁ i₂ : ι} {j₁ j₂ : κ} (hi : i₁ < i₂) (hj : j₁ < j₂) :
    0 ≤ (ε 2 : R) * (A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁) := by
  have h2 := hA (k := 2) (by decide) (strictMono_finTwo_of_lt hi) (strictMono_finTwo_of_lt hj)
  rwa [det_fin_two] at h2

/-- Two-by-two minor strict sign bound for a strictly sign-regular matrix. -/
theorem IsStrictlySignRegularWith.pairMinor_sign {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularWith ε) {i₁ i₂ : ι} {j₁ j₂ : κ} (hi : i₁ < i₂) (hj : j₁ < j₂) :
    0 < (ε 2 : R) * (A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁) := by
  have h2 := hA (k := 2) (by decide) (strictMono_finTwo_of_lt hi) (strictMono_finTwo_of_lt hj)
  rwa [det_fin_two] at h2

/-- Full-determinant sign bound for a square `Fin n` sign-regular matrix with `n ≥ 1`. -/
theorem IsSignRegularWith.det_sign {n : ℕ} (hn : 1 ≤ n) {ε : ℕ → ℤˣ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSignRegularWith ε) : 0 ≤ (ε n : R) * A.det := by
  simpa [submatrix_id_id] using hA (rows := id) (cols := id) hn strictMono_id strictMono_id

/-- Full-determinant strict sign bound for a square `Fin n` strictly sign-regular matrix with
`n ≥ 1`. -/
theorem IsStrictlySignRegularWith.det_sign {n : ℕ} (hn : 1 ≤ n) {ε : ℕ → ℤˣ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsStrictlySignRegularWith ε) :
    0 < (ε n : R) * A.det := by
  simpa [submatrix_id_id] using hA (rows := id) (cols := id) hn strictMono_id strictMono_id

theorem IsStrictlySignRegularWith.det_ne_zero {n : ℕ} (hn : 1 ≤ n) {ε : ℕ → ℤˣ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsStrictlySignRegularWith ε) : A.det ≠ 0 := by
  intro h0
  have hpos := hA.det_sign hn
  rw [h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

theorem IsStrictlySignRegular.det_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsStrictlySignRegular) : A.det ≠ 0 :=
  let ⟨_, hε⟩ := hA; hε.det_ne_zero hn

omit [PartialOrder R] in
private lemma neg_signPattern_det_mul {k : ℕ} (ε : ℕ → ℤˣ) (M : Matrix (Fin k) (Fin k) R) :
    (((-1 : ℤˣ) ^ k * ε k : ℤˣ) : R) * (-M).det = (ε k : R) * M.det := by
  rw [det_neg, Fintype.card_fin]
  push_cast
  have hsq : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : R) ^ k * ((ε k : ℤ) : R) * ((-1 : R) ^ k * M.det)
        = ((-1 : R) ^ k * (-1 : R) ^ k) * (((ε k : ℤ) : R) * M.det) := by ring
    _ = ((ε k : ℤ) : R) * M.det := by rw [hsq, one_mul]

/-- Negating a matrix flips the `k`-th sign in `IsSignRegularWith` by `(-1) ^ k`. -/
protected theorem IsSignRegularWith.neg {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsSignRegularWith ε) : (-A).IsSignRegularWith (fun k ↦ (-1) ^ k * ε k) :=
  fun k hk rows cols hr hc ↦ by
    have hsub : (-A).submatrix rows cols = -(A.submatrix rows cols) := rfl
    dsimp only
    rw [hsub, neg_signPattern_det_mul]
    exact hA hk hr hc

/-- Negating a matrix flips the `k`-th sign in `IsStrictlySignRegularWith` by `(-1) ^ k`. -/
protected theorem IsStrictlySignRegularWith.neg {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularWith ε) :
    (-A).IsStrictlySignRegularWith (fun k ↦ (-1) ^ k * ε k) :=
  fun k hk rows cols hr hc ↦ by
    have hsub : (-A).submatrix rows cols = -(A.submatrix rows cols) := rfl
    dsimp only
    rw [hsub, neg_signPattern_det_mul]
    exact hA hk hr hc

theorem isSignRegularWith_neg_iff (ε : ℕ → ℤˣ) (A : Matrix ι κ R) :
    (-A).IsSignRegularWith (fun k ↦ (-1) ^ k * ε k) ↔ A.IsSignRegularWith ε := by
  refine ⟨fun h ↦ ?_, IsSignRegularWith.neg⟩
  have h' := h.neg
  rw [neg_neg] at h'
  refine h'.congr_pattern fun k _ ↦ ?_
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

theorem isStrictlySignRegularWith_neg_iff (ε : ℕ → ℤˣ) (A : Matrix ι κ R) :
    (-A).IsStrictlySignRegularWith (fun k ↦ (-1) ^ k * ε k) ↔ A.IsStrictlySignRegularWith ε := by
  refine ⟨fun h ↦ ?_, IsStrictlySignRegularWith.neg⟩
  have h' := h.neg
  rw [neg_neg] at h'
  refine h'.congr_pattern fun k _ ↦ ?_
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

protected theorem IsSignRegular.neg {A : Matrix ι κ R} (hA : A.IsSignRegular) :
    (-A).IsSignRegular :=
  let ⟨_, hε⟩ := hA; ⟨_, hε.neg⟩

@[simp, grind =] theorem isSignRegular_neg_iff (A : Matrix ι κ R) :
    (-A).IsSignRegular ↔ A.IsSignRegular :=
  ⟨fun h ↦ by simpa using h.neg, IsSignRegular.neg⟩

protected theorem IsStrictlySignRegular.neg {A : Matrix ι κ R} (hA : A.IsStrictlySignRegular) :
    (-A).IsStrictlySignRegular :=
  let ⟨_, hε⟩ := hA; ⟨_, hε.neg⟩

@[simp, grind =] theorem isStrictlySignRegular_neg_iff (A : Matrix ι κ R) :
    (-A).IsStrictlySignRegular ↔ A.IsStrictlySignRegular :=
  ⟨fun h ↦ by simpa using h.neg, IsStrictlySignRegular.neg⟩

end Predicates

/-! ### 2. Bridges to total positivity and two-sided positive diagonal scaling -/

section TotalPositivityBridges

variable {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ] [CommRing R] [PartialOrder R]

/-- Rectangular total nonnegativity agrees with sign-regularity for the constant-`1` pattern. -/
theorem isSignRegularWith_one_iff_isTotallyNonnegRect [ZeroLEOneClass R] (A : Matrix ι κ R) :
    A.IsSignRegularWith 1 ↔ A.IsTotallyNonnegRect := by
  constructor
  · intro hA k rows cols hr hc
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [det_isEmpty, zero_le_one]
    · simpa using hA hk hr hc
  · intro hA k _ rows cols hr hc
    simpa using hA hr hc

/-- Total positivity agrees with strict sign-regularity for the constant-`1` pattern. -/
theorem isStrictlySignRegularWith_one_iff_isTotallyPositive [ZeroLEOneClass R] [NeZero (1 : R)]
    (A : Matrix ι κ R) :
    A.IsStrictlySignRegularWith 1 ↔ A.IsTotallyPositive := by
  constructor
  · intro hA k rows cols hr hc
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [det_isEmpty, zero_lt_one]
    · simpa using hA hk hr hc
  · intro hA k _ rows cols hr hc
    simpa using hA hr hc

theorem IsTotallyNonnegRect.isSignRegular {A : Matrix ι κ R} (hA : A.IsTotallyNonnegRect) :
    A.IsSignRegular :=
  ⟨1, fun _ _ _ _ hr hc ↦ by simpa using hA hr hc⟩

theorem IsTotallyPositive.isStrictlySignRegular {A : Matrix ι κ R} (hA : A.IsTotallyPositive) :
    A.IsStrictlySignRegular :=
  ⟨1, fun _ _ _ _ hr hc ↦ by simpa using hA hr hc⟩

end TotalPositivityBridges

section DiagonalScaling

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma det_submatrix_diagonal_sign_nonneg_iff (A : Matrix ι κ R) (ε : ℕ → ℤˣ)
    {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j)
    {k : ℕ} (rows : Fin k → ι) (cols : Fin k → κ) :
    0 ≤ (ε k : R) * ((diagonal d₁ * A * diagonal d₂).submatrix rows cols).det ↔
      0 ≤ (ε k : R) * (A.submatrix rows cols).det := by
  rw [det_submatrix_diagonal_mul_mul_diagonal]
  have hp1 : 0 < ∏ a, d₁ (rows a) := Finset.prod_pos fun a _ ↦ hd₁ (rows a)
  have hp2 : 0 < ∏ b, d₂ (cols b) := Finset.prod_pos fun b _ ↦ hd₂ (cols b)
  have hmul : (ε k : R) * ((∏ a, d₁ (rows a)) * (A.submatrix rows cols).det * ∏ b, d₂ (cols b)) =
      (∏ a, d₁ (rows a)) * ((ε k : R) * (A.submatrix rows cols).det) * ∏ b, d₂ (cols b) := by ring
  rw [hmul]
  exact ⟨fun h ↦ nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left h hp2) hp1,
    fun h ↦ mul_nonneg (mul_nonneg hp1.le h) hp2.le⟩

private lemma det_submatrix_diagonal_sign_pos_iff (A : Matrix ι κ R) (ε : ℕ → ℤˣ)
    {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j)
    {k : ℕ} (rows : Fin k → ι) (cols : Fin k → κ) :
    0 < (ε k : R) * ((diagonal d₁ * A * diagonal d₂).submatrix rows cols).det ↔
      0 < (ε k : R) * (A.submatrix rows cols).det := by
  rw [det_submatrix_diagonal_mul_mul_diagonal]
  have hp1 : 0 < ∏ a, d₁ (rows a) := Finset.prod_pos fun a _ ↦ hd₁ (rows a)
  have hp2 : 0 < ∏ b, d₂ (cols b) := Finset.prod_pos fun b _ ↦ hd₂ (cols b)
  have hmul : (ε k : R) * ((∏ a, d₁ (rows a)) * (A.submatrix rows cols).det * ∏ b, d₂ (cols b)) =
      (∏ a, d₁ (rows a)) * ((ε k : R) * (A.submatrix rows cols).det) * ∏ b, d₂ (cols b) := by ring
  rw [hmul]
  exact ⟨fun h ↦ pos_of_mul_pos_right (pos_of_mul_pos_left h hp2.le) hp1.le,
    fun h ↦ mul_pos (mul_pos hp1 h) hp2⟩

variable [PartialOrder ι] [PartialOrder κ]

/-- Two-sided positive diagonal scaling preserves `IsSignRegularWith`. -/
theorem isSignRegularWith_diagonal_mul_mul_diagonal_iff (ε : ℕ → ℤˣ) (A : Matrix ι κ R)
    {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    (diagonal d₁ * A * diagonal d₂).IsSignRegularWith ε ↔ A.IsSignRegularWith ε :=
  ⟨fun h _ hk r c hr hc ↦ (det_submatrix_diagonal_sign_nonneg_iff A ε hd₁ hd₂ r c).mp (h hk hr hc),
   fun h _ hk r c hr hc ↦ (det_submatrix_diagonal_sign_nonneg_iff A ε hd₁ hd₂ r c).mpr (h hk hr hc)⟩

/-- Two-sided positive diagonal scaling preserves `IsStrictlySignRegularWith`. -/
theorem isStrictlySignRegularWith_diagonal_mul_mul_diagonal_iff (ε : ℕ → ℤˣ) (A : Matrix ι κ R)
    {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    (diagonal d₁ * A * diagonal d₂).IsStrictlySignRegularWith ε ↔ A.IsStrictlySignRegularWith ε :=
  ⟨fun h _ hk r c hr hc ↦ (det_submatrix_diagonal_sign_pos_iff A ε hd₁ hd₂ r c).mp (h hk hr hc),
   fun h _ hk r c hr hc ↦ (det_submatrix_diagonal_sign_pos_iff A ε hd₁ hd₂ r c).mpr (h hk hr hc)⟩

theorem isSignRegular_diagonal_mul_mul_diagonal_iff (A : Matrix ι κ R)
    {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    (diagonal d₁ * A * diagonal d₂).IsSignRegular ↔ A.IsSignRegular :=
  exists_congr fun ε ↦ isSignRegularWith_diagonal_mul_mul_diagonal_iff ε A hd₁ hd₂

theorem isStrictlySignRegular_diagonal_mul_mul_diagonal_iff (A : Matrix ι κ R)
    {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    (diagonal d₁ * A * diagonal d₂).IsStrictlySignRegular ↔ A.IsStrictlySignRegular :=
  exists_congr fun ε ↦ isStrictlySignRegularWith_diagonal_mul_mul_diagonal_iff ε A hd₁ hd₂

end DiagonalScaling

/-! ### 3. Exchange matrix and order-reversal symmetries -/

section ExchangeMatrix

/-- The `n × n` exchange (anti-diagonal identity) matrix over `R`, with `1` at `(i, Fin.rev i)`
and `0` elsewhere. -/
def exchangeMatrix (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if j = Fin.rev i then 1 else 0

theorem exchangeMatrix_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    exchangeMatrix n R = Matrix.of fun i j ↦ if j = Fin.rev i then 1 else 0 := rfl

@[simp, grind =] theorem exchangeMatrix_apply (n : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin n) :
    exchangeMatrix n R i j = if j = Fin.rev i then 1 else 0 := rfl

@[simp] theorem exchangeMatrix_transpose (n : ℕ) (R : Type*) [Zero R] [One R] :
    (exchangeMatrix n R)ᵀ = exchangeMatrix n R := by
  ext i j
  simp only [transpose_apply, exchangeMatrix_apply]
  refine if_congr ?_ rfl rfl
  rw [eq_comm, Fin.rev_eq_iff]

/-- Right multiplication by `exchangeMatrix n R` reverses the column order. -/
theorem mul_exchangeMatrix {m n : ℕ} {R : Type*} [NonAssocSemiring R]
    (A : Matrix (Fin m) (Fin n) R) :
    A * exchangeMatrix n R = A.submatrix id Fin.rev := by
  ext i j
  simp only [Matrix.mul_apply, exchangeMatrix_apply, submatrix_apply, id_eq]
  rw [Finset.sum_eq_single (Fin.rev j)]
  · simp
  · intro l _ hl
    have hne : j ≠ Fin.rev l := fun h ↦ hl (Fin.rev_eq_iff.mp h.symm)
    simp [hne]
  · intro hj; exact absurd (Finset.mem_univ (Fin.rev j)) hj

/-- Left multiplication by `exchangeMatrix m R` reverses the row order. -/
theorem exchangeMatrix_mul {m n : ℕ} {R : Type*} [NonAssocSemiring R]
    (A : Matrix (Fin m) (Fin n) R) :
    exchangeMatrix m R * A = A.submatrix Fin.rev id := by
  ext i j
  simp only [Matrix.mul_apply, exchangeMatrix_apply, submatrix_apply, id_eq]
  rw [Finset.sum_eq_single (Fin.rev i)]
  · simp
  · intro l _ hl
    simp [hl]
  · intro hi; exact absurd (Finset.mem_univ (Fin.rev i)) hi

/-- The exchange matrix is an involution: `exchangeMatrix n R * exchangeMatrix n R = 1`. -/
@[simp] theorem exchangeMatrix_mul_exchangeMatrix (n : ℕ) (R : Type*) [NonAssocSemiring R] :
    exchangeMatrix n R * exchangeMatrix n R = 1 := by
  rw [mul_exchangeMatrix]
  ext i j
  simp [Matrix.one_apply, Fin.rev_eq_iff, eq_comm]

private lemma neg_one_pow_choose_two (n : ℕ) : (-1 : ℤˣ) ^ n.choose 2 = (-1 : ℤˣ) ^ (n / 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have hchoose : (k + 2).choose 2 = k.choose 2 + 2 * k + 1 := by
        rw [Nat.choose_succ_succ (k + 1) 1, Nat.choose_succ_succ k 1, Nat.choose_one_right,
          Nat.choose_one_right]
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd]
        omega
      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      rw [hchoose, hdiv, pow_add, pow_add, pow_mul, neg_one_sq, one_pow, mul_one,
        pow_add, pow_one, ih k (by omega)]

/-- The determinant of the `n × n` exchange matrix is `(-1 : R) ^ (n / 2)`. -/
@[simp] theorem det_exchangeMatrix (n : ℕ) (R : Type*) [CommRing R] :
    (exchangeMatrix n R).det = (-1 : R) ^ (n / 2) := by
  have hex : exchangeMatrix n R = (1 : Matrix (Fin n) (Fin n) R).submatrix Fin.revPerm id := by
    ext i j
    simp [Matrix.one_apply, Fin.revPerm_apply, eq_comm]
  rw [hex, det_permute, det_one, mul_one, Fin.sign_revPerm, neg_one_pow_choose_two]
  push_cast
  rfl

end ExchangeMatrix

section OrderReversal

/-- Sign pattern obtained by multiplying the `k`-th sign by `(-1) ^ (k / 2)`, corresponding to
reversing rows or columns once. -/
def revSignPattern (ε : ℕ → ℤˣ) (k : ℕ) : ℤˣ := (-1) ^ (k / 2) * ε k

theorem revSignPattern_def (ε : ℕ → ℤˣ) :
    revSignPattern ε = fun k ↦ (-1) ^ (k / 2) * ε k := rfl

@[simp, grind =] theorem revSignPattern_apply (ε : ℕ → ℤˣ) (k : ℕ) :
    revSignPattern ε k = (-1) ^ (k / 2) * ε k := rfl

@[simp, grind =] theorem revSignPattern_revSignPattern (ε : ℕ → ℤˣ) :
    revSignPattern (revSignPattern ε) = ε := by
  ext k
  simp only [revSignPattern_apply, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]

private lemma strictMono_rev_comp_rev {m k : ℕ} {f : Fin k → Fin m} (hf : StrictMono f) :
    StrictMono (Fin.rev ∘ f ∘ Fin.rev) := fun _ _ hab ↦
  Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hab))

/-- Reversing all columns of `A` scales a `k × k` minor determinant by `(-1) ^ (k / 2)` after
reversing the column selection. -/
theorem det_submatrix_id_rev {m n k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (rows : Fin k → Fin m) (cols : Fin k → Fin n) :
    ((A.submatrix id Fin.rev).submatrix rows cols).det =
      (-1 : R) ^ (k / 2) * (A.submatrix rows (Fin.rev ∘ cols ∘ Fin.rev)).det := by
  have hsub : (A.submatrix id Fin.rev).submatrix rows cols =
      (A.submatrix rows (Fin.rev ∘ cols ∘ Fin.rev)).submatrix id Fin.revPerm := by
    ext i j; simp [Fin.revPerm_apply]
  rw [hsub, det_permute', Fin.sign_revPerm, neg_one_pow_choose_two]
  push_cast
  rfl

/-- Reversing all rows of `A` scales a `k × k` minor determinant by `(-1) ^ (k / 2)` after
reversing the row selection. -/
theorem det_submatrix_rev_id {m n k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (rows : Fin k → Fin m) (cols : Fin k → Fin n) :
    ((A.submatrix Fin.rev id).submatrix rows cols).det =
      (-1 : R) ^ (k / 2) * (A.submatrix (Fin.rev ∘ rows ∘ Fin.rev) cols).det := by
  have hsub : (A.submatrix Fin.rev id).submatrix rows cols =
      (A.submatrix (Fin.rev ∘ rows ∘ Fin.rev) cols).submatrix Fin.revPerm id := by
    ext i j; simp [Fin.revPerm_apply]
  rw [hsub, det_permute, Fin.sign_revPerm, neg_one_pow_choose_two]
  push_cast
  rfl

variable {m n : ℕ} {R : Type*} [CommRing R]

private lemma rev_id_sign_mul {k : ℕ} (ε : ℕ → ℤˣ) (d : R) :
    ((revSignPattern ε k : ℤ) : R) * ((-1 : R) ^ (k / 2) * d) = ((ε k : ℤ) : R) * d := by
  rw [revSignPattern_apply]
  push_cast
  have hsq : (-1 : R) ^ (k / 2) * (-1 : R) ^ (k / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : R) ^ (k / 2) * ((ε k : ℤ) : R) * ((-1 : R) ^ (k / 2) * d)
        = ((-1 : R) ^ (k / 2) * (-1 : R) ^ (k / 2)) * (((ε k : ℤ) : R) * d) := by ring
    _ = ((ε k : ℤ) : R) * d := by rw [hsq, one_mul]

private lemma id_rev_minor_iff {P : R → Prop} (A : Matrix (Fin m) (Fin n) R) (ε : ℕ → ℤˣ) :
    (∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃r : Fin k → Fin m⦄ ⦃c : Fin k → Fin n⦄, StrictMono r → StrictMono c →
        P (((ε k : ℤ) : R) * ((A.submatrix id Fin.rev).submatrix r c).det)) ↔
      (∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃r : Fin k → Fin m⦄ ⦃c : Fin k → Fin n⦄, StrictMono r → StrictMono c →
        P (((revSignPattern ε k : ℤ) : R) * (A.submatrix r c).det)) := by
  have fwd : ∀ (B : Matrix (Fin m) (Fin n) R) (η : ℕ → ℤˣ),
      (∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃r : Fin k → Fin m⦄ ⦃c : Fin k → Fin n⦄, StrictMono r → StrictMono c →
        P (((η k : ℤ) : R) * (B.submatrix r c).det)) →
      (∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃r : Fin k → Fin m⦄ ⦃c : Fin k → Fin n⦄, StrictMono r → StrictMono c →
        P (((revSignPattern η k : ℤ) : R) * ((B.submatrix id Fin.rev).submatrix r c).det)) :=
    fun B η hB k hk r c hr hc ↦ by
      rw [det_submatrix_id_rev, rev_id_sign_mul]
      exact hB hk hr (strictMono_rev_comp_rev hc)
  constructor
  · intro h
    have h1 := fwd (A.submatrix id Fin.rev) ε h
    have hsub : (A.submatrix id Fin.rev).submatrix id Fin.rev = A := by ext i j; simp
    simpa only [hsub] using h1
  · intro h
    have h1 := fwd A (revSignPattern ε) h
    rwa [revSignPattern_revSignPattern] at h1

private lemma rev_id_minor_iff {P : R → Prop} (A : Matrix (Fin m) (Fin n) R) (ε : ℕ → ℤˣ) :
    (∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃r : Fin k → Fin m⦄ ⦃c : Fin k → Fin n⦄, StrictMono r → StrictMono c →
        P (((ε k : ℤ) : R) * ((A.submatrix Fin.rev id).submatrix r c).det)) ↔
      (∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃r : Fin k → Fin m⦄ ⦃c : Fin k → Fin n⦄, StrictMono r → StrictMono c →
        P (((revSignPattern ε k : ℤ) : R) * (A.submatrix r c).det)) := by
  have fwd : ∀ (B : Matrix (Fin m) (Fin n) R) (η : ℕ → ℤˣ),
      (∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃r : Fin k → Fin m⦄ ⦃c : Fin k → Fin n⦄, StrictMono r → StrictMono c →
        P (((η k : ℤ) : R) * (B.submatrix r c).det)) →
      (∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃r : Fin k → Fin m⦄ ⦃c : Fin k → Fin n⦄, StrictMono r → StrictMono c →
        P (((revSignPattern η k : ℤ) : R) * ((B.submatrix Fin.rev id).submatrix r c).det)) :=
    fun B η hB k hk r c hr hc ↦ by
      rw [det_submatrix_rev_id, rev_id_sign_mul]
      exact hB hk (strictMono_rev_comp_rev hr) hc
  constructor
  · intro h
    have h1 := fwd (A.submatrix Fin.rev id) ε h
    have hsub : (A.submatrix Fin.rev id).submatrix Fin.rev id = A := by ext i j; simp
    simpa only [hsub] using h1
  · intro h
    have h1 := fwd A (revSignPattern ε) h
    rwa [revSignPattern_revSignPattern] at h1

variable [PartialOrder R]

/-- Reversing columns transforms `IsSignRegularWith ε` by `revSignPattern`. -/
theorem isSignRegularWith_submatrix_id_rev_iff (ε : ℕ → ℤˣ) (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix id Fin.rev).IsSignRegularWith ε ↔ A.IsSignRegularWith (revSignPattern ε) :=
  id_rev_minor_iff (P := (0 ≤ ·)) A ε

/-- Reversing columns transforms `IsStrictlySignRegularWith ε` by `revSignPattern`. -/
theorem isStrictlySignRegularWith_submatrix_id_rev_iff (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix id Fin.rev).IsStrictlySignRegularWith ε ↔
      A.IsStrictlySignRegularWith (revSignPattern ε) :=
  id_rev_minor_iff (P := (0 < ·)) A ε

/-- Reversing rows transforms `IsSignRegularWith ε` by `revSignPattern`. -/
theorem isSignRegularWith_submatrix_rev_id_iff (ε : ℕ → ℤˣ) (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev id).IsSignRegularWith ε ↔ A.IsSignRegularWith (revSignPattern ε) :=
  rev_id_minor_iff (P := (0 ≤ ·)) A ε

/-- Reversing rows transforms `IsStrictlySignRegularWith ε` by `revSignPattern`. -/
theorem isStrictlySignRegularWith_submatrix_rev_id_iff (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev id).IsStrictlySignRegularWith ε ↔
      A.IsStrictlySignRegularWith (revSignPattern ε) :=
  rev_id_minor_iff (P := (0 < ·)) A ε

/-- Right multiplication by the exchange matrix transforms `IsSignRegularWith ε` by
`revSignPattern`. -/
theorem isSignRegularWith_mul_exchangeMatrix_iff (ε : ℕ → ℤˣ) (A : Matrix (Fin m) (Fin n) R) :
    (A * exchangeMatrix n R).IsSignRegularWith ε ↔ A.IsSignRegularWith (revSignPattern ε) := by
  rw [mul_exchangeMatrix, isSignRegularWith_submatrix_id_rev_iff]

/-- Right multiplication by the exchange matrix transforms `IsStrictlySignRegularWith ε` by
`revSignPattern`. -/
theorem isStrictlySignRegularWith_mul_exchangeMatrix_iff (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A * exchangeMatrix n R).IsStrictlySignRegularWith ε ↔
      A.IsStrictlySignRegularWith (revSignPattern ε) := by
  rw [mul_exchangeMatrix, isStrictlySignRegularWith_submatrix_id_rev_iff]

/-- Left multiplication by the exchange matrix transforms `IsSignRegularWith ε` by
`revSignPattern`. -/
theorem isSignRegularWith_exchangeMatrix_mul_iff (ε : ℕ → ℤˣ) (A : Matrix (Fin m) (Fin n) R) :
    (exchangeMatrix m R * A).IsSignRegularWith ε ↔ A.IsSignRegularWith (revSignPattern ε) := by
  rw [exchangeMatrix_mul, isSignRegularWith_submatrix_rev_id_iff]

/-- Left multiplication by the exchange matrix transforms `IsStrictlySignRegularWith ε` by
`revSignPattern`. -/
theorem isStrictlySignRegularWith_exchangeMatrix_mul_iff (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    (exchangeMatrix m R * A).IsStrictlySignRegularWith ε ↔
      A.IsStrictlySignRegularWith (revSignPattern ε) := by
  rw [exchangeMatrix_mul, isStrictlySignRegularWith_submatrix_rev_id_iff]

@[simp] theorem isSignRegularWith_rev_iff (ε : ℕ → ℤˣ) (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev Fin.rev).IsSignRegularWith ε ↔ A.IsSignRegularWith ε := by
  have h : A.submatrix Fin.rev Fin.rev = (A.submatrix id Fin.rev).submatrix Fin.rev id := by
    ext i j; simp
  rw [h, isSignRegularWith_submatrix_rev_id_iff, isSignRegularWith_submatrix_id_rev_iff,
    revSignPattern_revSignPattern]

@[simp] theorem isStrictlySignRegularWith_rev_iff (ε : ℕ → ℤˣ) (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev Fin.rev).IsStrictlySignRegularWith ε ↔ A.IsStrictlySignRegularWith ε := by
  have h : A.submatrix Fin.rev Fin.rev = (A.submatrix id Fin.rev).submatrix Fin.rev id := by
    ext i j; simp
  rw [h, isStrictlySignRegularWith_submatrix_rev_id_iff,
    isStrictlySignRegularWith_submatrix_id_rev_iff, revSignPattern_revSignPattern]

@[simp] theorem isSignRegular_submatrix_id_rev_iff (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix id Fin.rev).IsSignRegular ↔ A.IsSignRegular := by
  refine ⟨fun ⟨ε, hε⟩ ↦ ⟨revSignPattern ε,
      (isSignRegularWith_submatrix_id_rev_iff ε A).mp hε⟩,
    fun ⟨ε, hε⟩ ↦ ⟨revSignPattern ε,
      (isSignRegularWith_submatrix_id_rev_iff (revSignPattern ε) A).mpr (by simpa using hε)⟩⟩

@[simp] theorem isStrictlySignRegular_submatrix_id_rev_iff (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix id Fin.rev).IsStrictlySignRegular ↔ A.IsStrictlySignRegular := by
  refine ⟨fun ⟨ε, hε⟩ ↦ ⟨revSignPattern ε,
      (isStrictlySignRegularWith_submatrix_id_rev_iff ε A).mp hε⟩,
    fun ⟨ε, hε⟩ ↦ ⟨revSignPattern ε,
      (isStrictlySignRegularWith_submatrix_id_rev_iff (revSignPattern ε) A).mpr
        (by simpa using hε)⟩⟩

@[simp] theorem isSignRegular_mul_exchangeMatrix_iff (A : Matrix (Fin m) (Fin n) R) :
    (A * exchangeMatrix n R).IsSignRegular ↔ A.IsSignRegular := by
  rw [mul_exchangeMatrix, isSignRegular_submatrix_id_rev_iff]

@[simp] theorem isStrictlySignRegular_mul_exchangeMatrix_iff (A : Matrix (Fin m) (Fin n) R) :
    (A * exchangeMatrix n R).IsStrictlySignRegular ↔ A.IsStrictlySignRegular := by
  rw [mul_exchangeMatrix, isStrictlySignRegular_submatrix_id_rev_iff]

@[simp] theorem isSignRegular_submatrix_rev_id_iff (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev id).IsSignRegular ↔ A.IsSignRegular := by
  refine ⟨fun ⟨ε, hε⟩ ↦ ⟨revSignPattern ε,
      (isSignRegularWith_submatrix_rev_id_iff ε A).mp hε⟩,
    fun ⟨ε, hε⟩ ↦ ⟨revSignPattern ε,
      (isSignRegularWith_submatrix_rev_id_iff (revSignPattern ε) A).mpr (by simpa using hε)⟩⟩

@[simp] theorem isStrictlySignRegular_submatrix_rev_id_iff (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev id).IsStrictlySignRegular ↔ A.IsStrictlySignRegular := by
  refine ⟨fun ⟨ε, hε⟩ ↦ ⟨revSignPattern ε,
      (isStrictlySignRegularWith_submatrix_rev_id_iff ε A).mp hε⟩,
    fun ⟨ε, hε⟩ ↦ ⟨revSignPattern ε,
      (isStrictlySignRegularWith_submatrix_rev_id_iff (revSignPattern ε) A).mpr
        (by simpa using hε)⟩⟩

@[simp] theorem isSignRegular_exchangeMatrix_mul_iff (A : Matrix (Fin m) (Fin n) R) :
    (exchangeMatrix m R * A).IsSignRegular ↔ A.IsSignRegular := by
  rw [exchangeMatrix_mul, isSignRegular_submatrix_rev_id_iff]

@[simp] theorem isStrictlySignRegular_exchangeMatrix_mul_iff (A : Matrix (Fin m) (Fin n) R) :
    (exchangeMatrix m R * A).IsStrictlySignRegular ↔ A.IsStrictlySignRegular := by
  rw [exchangeMatrix_mul, isStrictlySignRegular_submatrix_rev_id_iff]

@[simp] theorem isSignRegular_rev_iff (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev Fin.rev).IsSignRegular ↔ A.IsSignRegular :=
  exists_congr fun ε ↦ isSignRegularWith_rev_iff ε A

@[simp] theorem isStrictlySignRegular_rev_iff (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev Fin.rev).IsStrictlySignRegular ↔ A.IsStrictlySignRegular :=
  exists_congr fun ε ↦ isStrictlySignRegularWith_rev_iff ε A

end OrderReversal

/-! ### 4. Zero-padding, `Fin 2` characterization, and nontrivial witnesses -/

section ZeroPadding

variable {m n p q : ℕ} {R : Type*}

/-- Embed `A : Matrix (Fin m) (Fin n) R` into `Matrix (Fin (m + p)) (Fin (n + q)) R` by padding
with `p` trailing zero rows and `q` trailing zero columns. -/
def padZero [Zero R] (p q : ℕ) (A : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin (m + p)) (Fin (n + q)) R :=
  Matrix.of fun i j ↦
    if hi : i.val < m then if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0

theorem padZero_def [Zero R] (p q : ℕ) (A : Matrix (Fin m) (Fin n) R) :
    A.padZero p q = Matrix.of fun i j ↦
      if hi : i.val < m then if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0 := rfl

@[simp, grind =] theorem padZero_apply [Zero R] (p q : ℕ) (A : Matrix (Fin m) (Fin n) R)
    (i : Fin (m + p)) (j : Fin (n + q)) :
    A.padZero p q i j =
      if hi : i.val < m then if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0 := rfl

@[grind =] theorem padZero_castAdd [Zero R] (p q : ℕ) (A : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    A.padZero p q (Fin.castAdd p i) (Fin.castAdd q j) = A i j := by
  simp [i.isLt, j.isLt]

@[simp, grind =] theorem padZero_submatrix_castAdd [Zero R] (p q : ℕ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A.padZero p q).submatrix (Fin.castAdd p) (Fin.castAdd q) = A := by
  ext i j; simp

theorem padZero_natAdd_left [Zero R] (p q : ℕ) (A : Matrix (Fin m) (Fin n) R)
    (i : Fin p) (j : Fin (n + q)) :
    A.padZero p q (Fin.natAdd m i) j = 0 := by
  simp [padZero_apply]

theorem padZero_natAdd_right [Zero R] (p q : ℕ) (A : Matrix (Fin m) (Fin n) R)
    (i : Fin (m + p)) (j : Fin q) :
    A.padZero p q i (Fin.natAdd n j) = 0 := by
  simp [padZero_apply]

/-- Reindexing `padZero` along `finSumFinEquiv` yields the block matrix
`Matrix.fromBlocks A 0 0 0`. -/
theorem padZero_submatrix_finSumFinEquiv [Zero R] (p q : ℕ) (A : Matrix (Fin m) (Fin n) R) :
    (A.padZero p q).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks A (0 : Matrix (Fin m) (Fin q) R) (0 : Matrix (Fin p) (Fin n) R) 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp

/-- Padding a matrix with trailing zero rows and columns preserves `IsSignRegularWith ε`. -/
theorem isSignRegularWith_padZero_iff [CommRing R] [PartialOrder R] (ε : ℕ → ℤˣ) (p q : ℕ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A.padZero p q).IsSignRegularWith ε ↔ A.IsSignRegularWith ε := by
  constructor
  · intro hA
    have hsub := hA.submatrix (Fin.strictMono_castAdd p) (Fin.strictMono_castAdd q)
    rwa [padZero_submatrix_castAdd] at hsub
  · intro hA k hk rows cols hrows hcols
    by_cases hm : ∀ a, (rows a).val < m
    · by_cases hn : ∀ b, (cols b).val < n
      · let rows' : Fin k → Fin m := fun a ↦ ⟨(rows a).val, hm a⟩
        let cols' : Fin k → Fin n := fun b ↦ ⟨(cols b).val, hn b⟩
        have hsub : (A.padZero p q).submatrix rows cols = A.submatrix rows' cols' := by
          ext a b; simp [rows', cols', hm a, hn b]
        rw [hsub]
        exact hA hk (fun _ _ hab ↦ hrows hab) (fun _ _ hab ↦ hcols hab)
      · push Not at hn
        obtain ⟨b, hb⟩ := hn
        have hzero : ∀ a, ((A.padZero p q).submatrix rows cols) a b = 0 := fun a ↦ by
          simp only [submatrix_apply, padZero_apply, dite_eq_right_iff]
          intro _ hlt; omega
        rw [det_eq_zero_of_column_eq_zero b hzero, mul_zero]
    · push Not at hm
      obtain ⟨a, ha⟩ := hm
      have hzero : ∀ b, ((A.padZero p q).submatrix rows cols) a b = 0 := fun b ↦ by
        simp only [submatrix_apply, padZero_apply, dite_eq_right_iff]
        intro hlt; omega
      rw [det_eq_zero_of_row_eq_zero a hzero, mul_zero]

/-- Padding a matrix with trailing zero rows and columns preserves `IsSignRegular`. -/
theorem isSignRegular_padZero_iff [CommRing R] [PartialOrder R] (p q : ℕ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A.padZero p q).IsSignRegular ↔ A.IsSignRegular :=
  exists_congr fun ε ↦ isSignRegularWith_padZero_iff ε p q A

end ZeroPadding

section FinTwoAndWitnesses

private lemma strictMono_finTwo_eq_id (f : Fin 2 → Fin 2) (hf : StrictMono f) : f = id := by
  have hlt : (f 0).val < (f 1).val := hf (by decide)
  have h0 : f 0 = 0 := Fin.ext (by omega)
  have h1 : f 1 = 1 := Fin.ext (by omega)
  ext i; fin_cases i <;> simp [h0, h1]

/-- Characterization of `IsSignRegularWith` on `2 × 2` matrices via the four entries and the
determinant. -/
theorem isSignRegularWith_finTwo_iff {R : Type*} [CommRing R] [PartialOrder R]
    (ε : ℕ → ℤˣ) (A : Matrix (Fin 2) (Fin 2) R) :
    A.IsSignRegularWith ε ↔ (∀ i j : Fin 2, 0 ≤ (ε 1 : R) * A i j) ∧ 0 ≤ (ε 2 : R) * A.det := by
  refine ⟨fun h ↦ ⟨fun i j ↦ h.entry_sign i j, h.det_sign (by decide)⟩, ?_⟩
  rintro ⟨h1, h2⟩ k hk rows cols hrows hcols
  have hkle : k ≤ 2 := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hrows.injective
  interval_cases k
  · simpa [det_fin_one] using h1 (rows 0) (cols 0)
  · rw [strictMono_finTwo_eq_id rows hrows, strictMono_finTwo_eq_id cols hcols, submatrix_id_id]
    exact h2

/-- Characterization of `IsStrictlySignRegularWith` on `2 × 2` matrices via the four entries and
the determinant. -/
theorem isStrictlySignRegularWith_finTwo_iff {R : Type*} [CommRing R] [PartialOrder R]
    (ε : ℕ → ℤˣ) (A : Matrix (Fin 2) (Fin 2) R) :
    A.IsStrictlySignRegularWith ε ↔
      (∀ i j : Fin 2, 0 < (ε 1 : R) * A i j) ∧ 0 < (ε 2 : R) * A.det := by
  refine ⟨fun h ↦ ⟨fun i j ↦ h.entry_sign i j, h.det_sign (by decide)⟩, ?_⟩
  rintro ⟨h1, h2⟩ k hk rows cols hrows hcols
  have hkle : k ≤ 2 := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hrows.injective
  interval_cases k
  · simpa [det_fin_one] using h1 (rows 0) (cols 0)
  · rw [strictMono_finTwo_eq_id rows hrows, strictMono_finTwo_eq_id cols hcols, submatrix_id_id]
    exact h2

/-- Nontrivial `Fin 2` witness: a real `2 × 2` matrix that is strictly sign-regular with
alternating sign pattern `(1, -1)` and not totally positive. -/
theorem exists_isStrictlySignRegularWith_alt_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsStrictlySignRegularWith (fun k ↦ (-1) ^ (k - 1)) ∧ ¬ A.IsTotallyPositive := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
  have hSSR : A.IsStrictlySignRegularWith (fun k ↦ (-1) ^ (k - 1)) := by
    rw [isStrictlySignRegularWith_finTwo_iff]
    refine ⟨fun i j ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [A]
    · rw [det_fin_two]; norm_num [A]
  refine ⟨A, hSSR, fun hTP ↦ ?_⟩
  have hpos := hTP.det_pos
  rw [det_fin_two] at hpos
  norm_num [A] at hpos

/-- Separation witness on `Fin 2`: the identity matrix is sign-regular (and totally nonnegative)
but not strictly sign-regular. -/
theorem exists_isSignRegular_not_isStrictlySignRegular_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSignRegular ∧ ¬ A.IsStrictlySignRegular := by
  refine ⟨1, IsTotallyNonnegRect.isSignRegular (isTotallyNonnegRect_iff_isTotallyNonneg _ |>.mpr
    IsTotallyNonneg.one), fun hSSR ↦ ?_⟩
  have hne := hSSR.entry_ne_zero 0 1
  simp at hne

private lemma strictMono_finThree_pair (f : Fin 2 → Fin 3) (hf : StrictMono f) :
    (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 0 ∧ f 1 = 2) ∨ (f 0 = 1 ∧ f 1 = 2) := by
  have hlt : (f 0).val < (f 1).val := hf (by decide)
  have h0 : (f 0).val < 3 := (f 0).isLt
  have h1 : (f 1).val < 3 := (f 1).isLt
  omega

private lemma strictMono_finThree_eq_id (f : Fin 3 → Fin 3) (hf : StrictMono f) : f = id := by
  have h01 : (f 0).val < (f 1).val := hf (by decide)
  have h12 : (f 1).val < (f 2).val := hf (by decide)
  have h2 : (f 2).val < 3 := (f 2).isLt
  ext i; fin_cases i <;> simp <;> omega

/-- Nontrivial `Fin 3` witness: a real `3 × 3` matrix that is strictly sign-regular with
alternating sign pattern `(1, -1, 1)` (`(-1) ^ (k - 1)`) and not totally positive. -/
theorem exists_isStrictlySignRegularWith_alt_finThree :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsStrictlySignRegularWith (fun k ↦ (-1) ^ (k - 1)) ∧ ¬ A.IsTotallyPositive := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 10
    | 1, 0 => 3 | 1, 1 => 1 | 1, 2 => 3
    | 2, 0 => 10 | 2, 1 => 3 | _, _ => 1
  have hSSR : A.IsStrictlySignRegularWith (fun k ↦ (-1) ^ (k - 1)) := by
    intro k hk rows cols hrows hcols
    have hkle : k ≤ 3 := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hrows.injective
    interval_cases k
    · rw [det_fin_one]
      have hi : (rows 0).val < 3 := (rows 0).isLt
      have hj : (cols 0).val < 3 := (cols 0).isLt
      interval_cases hri : (rows 0).val <;> interval_cases hcj : (cols 0).val <;>
        norm_num [A, hri, hcj]
    · rw [det_fin_two]
      rcases strictMono_finThree_pair rows hrows with ⟨r0, r1⟩ | ⟨r0, r1⟩ | ⟨r0, r1⟩ <;>
        rcases strictMono_finThree_pair cols hcols with ⟨c0, c1⟩ | ⟨c0, c1⟩ | ⟨c0, c1⟩ <;>
        norm_num [A, r0, r1, c0, c1]
    · rw [strictMono_finThree_eq_id rows hrows, strictMono_finThree_eq_id cols hcols,
        submatrix_id_id, det_fin_three]
      norm_num [A]
  refine ⟨A, hSSR, fun hTP ↦ ?_⟩
  have hpos := hTP.pairMinor_pos (show (0 : Fin 3) < 1 by decide) (show (0 : Fin 3) < 1 by decide)
  norm_num [A] at hpos

end FinTwoAndWitnesses

end Matrix
