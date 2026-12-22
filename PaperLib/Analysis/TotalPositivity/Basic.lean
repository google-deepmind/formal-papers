module

public import PaperLib.Analysis.Polynomial.ExpPolynomial.Basic
public import PaperLib.Analysis.TotalPositivity.PosDefCriterion
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg

import PaperLib.LinearAlgebra.Determinant.Condensation
import TauCeti.LinearAlgebra.ExteriorPower.Plucker

/-!
# Total Positivity, Cauchy–Binet Closure, Fekete's Criterion, and Exponential Kernels

Rectangular and order-bounded total positivity (`Matrix.IsTotallyPositive`,
`Matrix.IsTotallyPositiveOfOrder`, `Matrix.IsTotallyNonnegRect`,
`Matrix.IsTotallyNonnegOfOrder`), bridge to Mathlib's square `Matrix.IsTotallyNonneg`,
symmetries (transposition, two-sided positive diagonal scaling, `Fin.rev` order reversal, and
order-`2` Hadamard powers), the general Cauchy–Binet minor formula and multiplicative closure,
Fekete's contiguous-minor criterion via Desnanot–Jacobi condensation, total positivity of real
exponential kernels $(\exp(x_i y_j))$, and nontrivial `Fin 2` / `Fin 3` witnesses.

## Main declarations

* Predicates & bridges: `Matrix.IsTotallyPositive`, `Matrix.IsTotallyPositiveOfOrder`,
  `Matrix.IsTotallyNonnegRect`, `Matrix.IsTotallyNonnegOfOrder` (`_def`, `.mono`, `.ofOrder`,
  `.submatrix`, `.entry_pos`, `.pairMinor_pos`, `.det_pos`, `.posDef`),
  `Matrix.isTotallyNonnegRect_iff_isTotallyNonneg`, `Matrix.isTotallyPositive_iff_ofOrder`,
  `Matrix.isTotallyNonnegRect_iff_ofOrder`
* Symmetries: transpose (`isTotally*_transpose_iff`), two-sided positive diagonal scaling
  (`det_submatrix_diagonal_mul_mul_diagonal`, `isTotally*_diagonal_mul_mul_diagonal_iff`),
  order reversal (`det_submatrix_rev`, `isTotally*_rev_iff`), and order-`2` Hadamard powers
  (`isTotallyPositiveOfOrder_two_hadamardPow_iff`, `isTotallyNonnegOfOrder_two_hadamardPow_iff`)
* Cauchy–Binet & products: `Matrix.det_submatrix_mul_eq_sum_powersetCard`,
  `Matrix.IsTotallyNonnegRect.mul`, `Matrix.IsTotallyNonneg.mul`,
  `Matrix.IsTotallyNonnegOfOrder.mul`, `Matrix.IsTotallyPositiveOfOrder.mul`,
  `Matrix.IsTotallyPositive.mul`, `Matrix.IsTotallyPositive.mul_square`
* Fekete's criterion & kernels: `Matrix.contiguousSubmatrix`, `Matrix.HasPosContiguousMinors`,
  `Matrix.HasPosContiguousMinorsOfOrder`,
  `Matrix.isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder`,
  `Matrix.isTotallyPositive_iff_hasPosContiguousMinors`, `Matrix.isTotallyPositive_exp_mul`
* Witnesses: `Matrix.exists_isTotallyPositive_finTwo`,
  `Matrix.exists_isTotallyNonneg_not_isTotallyPositive_finTwo`,
  `Matrix.exists_isTotallyPositiveOfOrder_two_not_three_finThree`

## References

* Projesh Nath Choudhury, *Characterizing total positivity: Single vector tests via linear
  complementarity, sign non‐reversal and variation diminution*, arXiv:2103.05624 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Rectangular and order-bounded total positivity and total nonnegativity -/

section Predicates

variable {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ] [CommRing R] [PartialOrder R]

/-- `A : Matrix ι κ R` is **totally positive** if every finite minor with strictly increasing
row and column indices has strictly positive determinant. -/
def IsTotallyPositive (A : Matrix ι κ R) : Prop :=
  ∀ ⦃k : ℕ⦄ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
    StrictMono rows → StrictMono cols → 0 < (A.submatrix rows cols).det

theorem isTotallyPositive_def (A : Matrix ι κ R) :
    A.IsTotallyPositive ↔ ∀ ⦃k : ℕ⦄ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
      StrictMono rows → StrictMono cols → 0 < (A.submatrix rows cols).det := Iff.rfl

/-- `A : Matrix ι κ R` is **totally positive of order `r`** if every minor of size `k ≤ r` with
strictly increasing row and column indices has strictly positive determinant. -/
def IsTotallyPositiveOfOrder (r : ℕ) (A : Matrix ι κ R) : Prop :=
  ∀ ⦃k : ℕ⦄, k ≤ r → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
    StrictMono rows → StrictMono cols → 0 < (A.submatrix rows cols).det

theorem isTotallyPositiveOfOrder_def (r : ℕ) (A : Matrix ι κ R) :
    A.IsTotallyPositiveOfOrder r ↔ ∀ ⦃k : ℕ⦄, k ≤ r → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
      StrictMono rows → StrictMono cols → 0 < (A.submatrix rows cols).det := Iff.rfl

/-- `A : Matrix ι κ R` is **totally nonnegative** if every finite minor with strictly increasing
row and column indices has nonnegative determinant (rectangular extension of
`Matrix.IsTotallyNonneg`). -/
def IsTotallyNonnegRect (A : Matrix ι κ R) : Prop :=
  ∀ ⦃k : ℕ⦄ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
    StrictMono rows → StrictMono cols → 0 ≤ (A.submatrix rows cols).det

theorem isTotallyNonnegRect_def (A : Matrix ι κ R) :
    A.IsTotallyNonnegRect ↔ ∀ ⦃k : ℕ⦄ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
      StrictMono rows → StrictMono cols → 0 ≤ (A.submatrix rows cols).det := Iff.rfl

/-- `A : Matrix ι κ R` is **totally nonnegative of order `r`** if every minor of size `k ≤ r`
with strictly increasing row and column indices has nonnegative determinant. -/
def IsTotallyNonnegOfOrder (r : ℕ) (A : Matrix ι κ R) : Prop :=
  ∀ ⦃k : ℕ⦄, k ≤ r → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
    StrictMono rows → StrictMono cols → 0 ≤ (A.submatrix rows cols).det

theorem isTotallyNonnegOfOrder_def (r : ℕ) (A : Matrix ι κ R) :
    A.IsTotallyNonnegOfOrder r ↔ ∀ ⦃k : ℕ⦄, k ≤ r → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
      StrictMono rows → StrictMono cols → 0 ≤ (A.submatrix rows cols).det := Iff.rfl

/-- On square matrices, rectangular total nonnegativity agrees with `Matrix.IsTotallyNonneg`. -/
@[simp, grind =]
theorem isTotallyNonnegRect_iff_isTotallyNonneg (A : Matrix ι ι R) :
    A.IsTotallyNonnegRect ↔ A.IsTotallyNonneg := Iff.rfl

theorem IsTotallyPositiveOfOrder.mono {r₁ r₂ : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyPositiveOfOrder r₂) (hr : r₁ ≤ r₂) : A.IsTotallyPositiveOfOrder r₁ :=
  fun _ hk _ _ hr' hc' ↦ hA (hk.trans hr) hr' hc'

theorem IsTotallyNonnegOfOrder.mono {r₁ r₂ : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyNonnegOfOrder r₂) (hr : r₁ ≤ r₂) : A.IsTotallyNonnegOfOrder r₁ :=
  fun _ hk _ _ hr' hc' ↦ hA (hk.trans hr) hr' hc'

theorem IsTotallyPositive.ofOrder {A : Matrix ι κ R} (hA : A.IsTotallyPositive) (r : ℕ) :
    A.IsTotallyPositiveOfOrder r := fun _ _ _ _ hr hc ↦ hA hr hc

theorem IsTotallyNonnegRect.ofOrder {A : Matrix ι κ R} (hA : A.IsTotallyNonnegRect) (r : ℕ) :
    A.IsTotallyNonnegOfOrder r := fun _ _ _ _ hr hc ↦ hA hr hc

theorem IsTotallyPositive.isTotallyNonnegRect {A : Matrix ι κ R} (hA : A.IsTotallyPositive) :
    A.IsTotallyNonnegRect := fun _ _ _ hr hc ↦ (hA hr hc).le

theorem IsTotallyPositive.isTotallyNonneg {A : Matrix ι ι R} (hA : A.IsTotallyPositive) :
    A.IsTotallyNonneg := hA.isTotallyNonnegRect

theorem IsTotallyPositiveOfOrder.isTotallyNonnegOfOrder {r : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyPositiveOfOrder r) : A.IsTotallyNonnegOfOrder r :=
  fun _ hk _ _ hr hc ↦ (hA hk hr hc).le

protected theorem IsTotallyPositive.submatrix {ι' κ' : Type*} [PartialOrder ι'] [PartialOrder κ']
    {A : Matrix ι κ R} (hA : A.IsTotallyPositive) {f : ι' → ι} {g : κ' → κ}
    (hf : StrictMono f) (hg : StrictMono g) : (A.submatrix f g).IsTotallyPositive :=
  fun _ _ _ hr hc ↦ by simpa [submatrix_submatrix] using hA (hf.comp hr) (hg.comp hc)

protected theorem IsTotallyPositiveOfOrder.submatrix {ι' κ' : Type*} [PartialOrder ι']
    [PartialOrder κ'] {r : ℕ} {A : Matrix ι κ R} (hA : A.IsTotallyPositiveOfOrder r)
    {f : ι' → ι} {g : κ' → κ} (hf : StrictMono f) (hg : StrictMono g) :
    (A.submatrix f g).IsTotallyPositiveOfOrder r :=
  fun _ hk _ _ hr hc ↦ by simpa [submatrix_submatrix] using hA hk (hf.comp hr) (hg.comp hc)

protected theorem IsTotallyNonnegRect.submatrix {ι' κ' : Type*} [PartialOrder ι'] [PartialOrder κ']
    {A : Matrix ι κ R} (hA : A.IsTotallyNonnegRect) {f : ι' → ι} {g : κ' → κ}
    (hf : StrictMono f) (hg : StrictMono g) : (A.submatrix f g).IsTotallyNonnegRect :=
  fun _ _ _ hr hc ↦ by simpa [submatrix_submatrix] using hA (hf.comp hr) (hg.comp hc)

protected theorem IsTotallyNonnegOfOrder.submatrix {ι' κ' : Type*} [PartialOrder ι']
    [PartialOrder κ'] {r : ℕ} {A : Matrix ι κ R} (hA : A.IsTotallyNonnegOfOrder r)
    {f : ι' → ι} {g : κ' → κ} (hf : StrictMono f) (hg : StrictMono g) :
    (A.submatrix f g).IsTotallyNonnegOfOrder r :=
  fun _ hk _ _ hr hc ↦ by simpa [submatrix_submatrix] using hA hk (hf.comp hr) (hg.comp hc)

theorem IsTotallyPositiveOfOrder.entry_pos {r : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyPositiveOfOrder r) (hr : 1 ≤ r) (i : ι) (j : κ) : 0 < A i j := by
  simpa [det_fin_one] using hA (k := 1) hr (rows := fun _ ↦ i) (cols := fun _ ↦ j)
    (fun a b hab ↦ absurd hab (by omega)) (fun a b hab ↦ absurd hab (by omega))

theorem IsTotallyPositive.entry_pos {A : Matrix ι κ R} (hA : A.IsTotallyPositive) (i : ι)
    (j : κ) : 0 < A i j := (hA.ofOrder 1).entry_pos le_rfl i j

theorem IsTotallyNonnegOfOrder.entry_nonneg {r : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyNonnegOfOrder r) (hr : 1 ≤ r) (i : ι) (j : κ) : 0 ≤ A i j := by
  simpa [det_fin_one] using hA (k := 1) hr (rows := fun _ ↦ i) (cols := fun _ ↦ j)
    (fun a b hab ↦ absurd hab (by omega)) (fun a b hab ↦ absurd hab (by omega))

theorem IsTotallyNonnegRect.entry_nonneg {A : Matrix ι κ R} (hA : A.IsTotallyNonnegRect) (i : ι)
    (j : κ) : 0 ≤ A i j := (hA.ofOrder 1).entry_nonneg le_rfl i j

private lemma strictMono_finTwo_of_lt {α : Type*} [PartialOrder α] {a b : α} (hab : a < b) :
    StrictMono (fun u : Fin 2 ↦ if u = 0 then a else b) := fun u v huv ↦ by
  fin_cases u <;> fin_cases v <;> simp_all

theorem IsTotallyPositiveOfOrder.pairMinor_pos [IsOrderedAddMonoid R] {r : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyPositiveOfOrder r) (hr : 2 ≤ r) {i₁ i₂ : ι} {j₁ j₂ : κ}
    (hi : i₁ < i₂) (hj : j₁ < j₂) : A i₁ j₂ * A i₂ j₁ < A i₁ j₁ * A i₂ j₂ := by
  have h2 := hA (k := 2) hr (strictMono_finTwo_of_lt hi) (strictMono_finTwo_of_lt hj)
  rw [det_fin_two] at h2; simpa [sub_pos] using h2

theorem IsTotallyPositive.pairMinor_pos [IsOrderedAddMonoid R] {A : Matrix ι κ R}
    (hA : A.IsTotallyPositive) {i₁ i₂ : ι} {j₁ j₂ : κ} (hi : i₁ < i₂) (hj : j₁ < j₂) :
    A i₁ j₂ * A i₂ j₁ < A i₁ j₁ * A i₂ j₂ := (hA.ofOrder 2).pairMinor_pos le_rfl hi hj

theorem IsTotallyNonnegOfOrder.pairMinor_nonneg [IsOrderedAddMonoid R] {r : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyNonnegOfOrder r) (hr : 2 ≤ r) {i₁ i₂ : ι} {j₁ j₂ : κ}
    (hi : i₁ < i₂) (hj : j₁ < j₂) : A i₁ j₂ * A i₂ j₁ ≤ A i₁ j₁ * A i₂ j₂ := by
  have h2 := hA (k := 2) hr (strictMono_finTwo_of_lt hi) (strictMono_finTwo_of_lt hj)
  rw [det_fin_two] at h2; simpa [sub_nonneg] using h2

private lemma card_le_min_of_strictMono {m n k : ℕ} {r : Fin k → Fin m} {c : Fin k → Fin n}
    (hr : StrictMono r) (hc : StrictMono c) : k ≤ min m n :=
  le_min (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective r hr.injective)
    (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective c hc.injective)

/-- On `Fin m × Fin n` matrices, total positivity agrees with order-`r` total positivity for
`r ≥ min m n`. -/
theorem isTotallyPositive_iff_ofOrder {m n r : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (hr : min m n ≤ r) : A.IsTotallyPositive ↔ A.IsTotallyPositiveOfOrder r :=
  ⟨fun h ↦ h.ofOrder r, fun h _ _ _ hr' hc' ↦
    h ((card_le_min_of_strictMono hr' hc').trans hr) hr' hc'⟩

/-- On `Fin m × Fin n` matrices, rectangular total nonnegativity agrees with order-`r` total
nonnegativity for `r ≥ min m n`. -/
theorem isTotallyNonnegRect_iff_ofOrder {m n r : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (hr : min m n ≤ r) : A.IsTotallyNonnegRect ↔ A.IsTotallyNonnegOfOrder r :=
  ⟨fun h ↦ h.ofOrder r, fun h _ _ _ hr' hc' ↦
    h ((card_le_min_of_strictMono hr' hc').trans hr) hr' hc'⟩

/-- A square totally positive matrix on `Fin n` has strictly positive determinant. -/
theorem IsTotallyPositive.det_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyPositive) : 0 < A.det := by
  simpa [submatrix_id_id] using hA (rows := id) (cols := id) strictMono_id strictMono_id

/-- Every real symmetric totally positive matrix on `Fin n` is positive definite. -/
theorem IsTotallyPositive.posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyPositive) (hH : A.IsHermitian) : A.PosDef := by
  rw [hH.posDef_iff_leadingPrincipalMinor_pos]; intro p hp
  rw [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_def]
  exact hA (fun _ _ hab ↦ hab) (fun _ _ hab ↦ hab)

end Predicates

/-! ### 2. Symmetries: transpose, diagonal scaling, order reversal, order-2 Hadamard powers -/

section Symmetries

section Transpose

variable {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ] [CommRing R] [PartialOrder R]

protected theorem IsTotallyPositive.transpose {A : Matrix ι κ R} (hA : A.IsTotallyPositive) :
    Aᵀ.IsTotallyPositive :=
  fun _ _ _ hr hc ↦ by simpa [← transpose_submatrix, det_transpose] using hA hc hr

@[simp, grind =] theorem isTotallyPositive_transpose_iff (A : Matrix ι κ R) :
    Aᵀ.IsTotallyPositive ↔ A.IsTotallyPositive :=
  ⟨fun h ↦ by simpa using h.transpose, IsTotallyPositive.transpose⟩

protected theorem IsTotallyPositiveOfOrder.transpose {r : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyPositiveOfOrder r) : Aᵀ.IsTotallyPositiveOfOrder r :=
  fun _ hk _ _ hr hc ↦ by simpa [← transpose_submatrix, det_transpose] using hA hk hc hr

@[simp, grind =] theorem isTotallyPositiveOfOrder_transpose_iff (r : ℕ) (A : Matrix ι κ R) :
    Aᵀ.IsTotallyPositiveOfOrder r ↔ A.IsTotallyPositiveOfOrder r :=
  ⟨fun h ↦ by simpa using h.transpose, IsTotallyPositiveOfOrder.transpose⟩

protected theorem IsTotallyNonnegRect.transpose {A : Matrix ι κ R} (hA : A.IsTotallyNonnegRect) :
    Aᵀ.IsTotallyNonnegRect :=
  fun _ _ _ hr hc ↦ by simpa [← transpose_submatrix, det_transpose] using hA hc hr

@[simp, grind =] theorem isTotallyNonnegRect_transpose_iff (A : Matrix ι κ R) :
    Aᵀ.IsTotallyNonnegRect ↔ A.IsTotallyNonnegRect :=
  ⟨fun h ↦ by simpa using h.transpose, IsTotallyNonnegRect.transpose⟩

protected theorem IsTotallyNonnegOfOrder.transpose {r : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyNonnegOfOrder r) : Aᵀ.IsTotallyNonnegOfOrder r :=
  fun _ hk _ _ hr hc ↦ by simpa [← transpose_submatrix, det_transpose] using hA hk hc hr

@[simp, grind =] theorem isTotallyNonnegOfOrder_transpose_iff (r : ℕ) (A : Matrix ι κ R) :
    Aᵀ.IsTotallyNonnegOfOrder r ↔ A.IsTotallyNonnegOfOrder r :=
  ⟨fun h ↦ by simpa using h.transpose, IsTotallyNonnegOfOrder.transpose⟩

end Transpose

section DiagonalScaling

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]

/-- Determinant of a minor of a two-sided diagonally scaled matrix. -/
theorem det_submatrix_diagonal_mul_mul_diagonal (A : Matrix ι κ R) (d₁ : ι → R) (d₂ : κ → R)
    {k : ℕ} (rows : Fin k → ι) (cols : Fin k → κ) :
    ((diagonal d₁ * A * diagonal d₂).submatrix rows cols).det =
      (∏ a, d₁ (rows a)) * (A.submatrix rows cols).det * ∏ b, d₂ (cols b) := by
  have hsub : (diagonal d₁ * A * diagonal d₂).submatrix rows cols =
      diagonal (d₁ ∘ rows) * A.submatrix rows cols * diagonal (d₂ ∘ cols) := by
    ext a b; simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hsub, det_mul, det_mul, det_diagonal, det_diagonal]; rfl

variable [LinearOrder R] [IsStrictOrderedRing R]

private lemma det_submatrix_diagonal_pos_iff (A : Matrix ι κ R) {d₁ : ι → R} {d₂ : κ → R}
    (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) {k : ℕ} (rows : Fin k → ι) (cols : Fin k → κ) :
    0 < ((diagonal d₁ * A * diagonal d₂).submatrix rows cols).det ↔
      0 < (A.submatrix rows cols).det := by
  rw [det_submatrix_diagonal_mul_mul_diagonal]
  have hp1 : 0 < ∏ a, d₁ (rows a) := Finset.prod_pos fun a _ ↦ hd₁ (rows a)
  have hp2 : 0 < ∏ b, d₂ (cols b) := Finset.prod_pos fun b _ ↦ hd₂ (cols b)
  exact ⟨fun h ↦ pos_of_mul_pos_right (pos_of_mul_pos_left h hp2.le) hp1.le,
    fun h ↦ mul_pos (mul_pos hp1 h) hp2⟩

private lemma det_submatrix_diagonal_nonneg_iff (A : Matrix ι κ R) {d₁ : ι → R} {d₂ : κ → R}
    (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) {k : ℕ} (rows : Fin k → ι) (cols : Fin k → κ) :
    0 ≤ ((diagonal d₁ * A * diagonal d₂).submatrix rows cols).det ↔
      0 ≤ (A.submatrix rows cols).det := by
  rw [det_submatrix_diagonal_mul_mul_diagonal]
  have hp1 : 0 < ∏ a, d₁ (rows a) := Finset.prod_pos fun a _ ↦ hd₁ (rows a)
  have hp2 : 0 < ∏ b, d₂ (cols b) := Finset.prod_pos fun b _ ↦ hd₂ (cols b)
  exact ⟨fun h ↦ nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left h hp2) hp1,
    fun h ↦ mul_nonneg (mul_nonneg hp1.le h) hp2.le⟩

variable [PartialOrder ι] [PartialOrder κ]

theorem isTotallyPositive_diagonal_mul_mul_diagonal_iff (A : Matrix ι κ R) {d₁ : ι → R}
    {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    (diagonal d₁ * A * diagonal d₂).IsTotallyPositive ↔ A.IsTotallyPositive :=
  ⟨fun h _ r c hr hc ↦ (det_submatrix_diagonal_pos_iff A hd₁ hd₂ r c).mp (h hr hc),
   fun h _ r c hr hc ↦ (det_submatrix_diagonal_pos_iff A hd₁ hd₂ r c).mpr (h hr hc)⟩

theorem isTotallyPositiveOfOrder_diagonal_mul_mul_diagonal_iff (r : ℕ) (A : Matrix ι κ R)
    {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    (diagonal d₁ * A * diagonal d₂).IsTotallyPositiveOfOrder r ↔ A.IsTotallyPositiveOfOrder r :=
  ⟨fun h _ hk s c hr hc ↦ (det_submatrix_diagonal_pos_iff A hd₁ hd₂ s c).mp (h hk hr hc),
   fun h _ hk s c hr hc ↦ (det_submatrix_diagonal_pos_iff A hd₁ hd₂ s c).mpr (h hk hr hc)⟩

theorem isTotallyNonnegRect_diagonal_mul_mul_diagonal_iff (A : Matrix ι κ R) {d₁ : ι → R}
    {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    (diagonal d₁ * A * diagonal d₂).IsTotallyNonnegRect ↔ A.IsTotallyNonnegRect :=
  ⟨fun h _ r c hr hc ↦ (det_submatrix_diagonal_nonneg_iff A hd₁ hd₂ r c).mp (h hr hc),
   fun h _ r c hr hc ↦ (det_submatrix_diagonal_nonneg_iff A hd₁ hd₂ r c).mpr (h hr hc)⟩

theorem isTotallyNonnegOfOrder_diagonal_mul_mul_diagonal_iff (r : ℕ) (A : Matrix ι κ R)
    {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    (diagonal d₁ * A * diagonal d₂).IsTotallyNonnegOfOrder r ↔ A.IsTotallyNonnegOfOrder r :=
  ⟨fun h _ hk s c hr hc ↦ (det_submatrix_diagonal_nonneg_iff A hd₁ hd₂ s c).mp (h hk hr hc),
   fun h _ hk s c hr hc ↦ (det_submatrix_diagonal_nonneg_iff A hd₁ hd₂ s c).mpr (h hk hr hc)⟩

end DiagonalScaling

section OrderReversal

variable {m n : ℕ} {R : Type*}

private lemma strictMono_rev_comp_rev {k : ℕ} {f : Fin k → Fin m} (hf : StrictMono f) :
    StrictMono (Fin.rev ∘ f ∘ Fin.rev) := fun _ _ hab ↦
  Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hab))

private lemma submatrix_rev_rev (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev Fin.rev).submatrix Fin.rev Fin.rev = A := by ext i j; simp

variable [CommRing R]

/-- Simultaneous row and column reversal leaves minor determinants invariant after reversing
the selected indices. -/
theorem det_submatrix_rev (A : Matrix (Fin m) (Fin n) R) {k : ℕ} (rows : Fin k → Fin m)
    (cols : Fin k → Fin n) :
    ((A.submatrix Fin.rev Fin.rev).submatrix rows cols).det =
      (A.submatrix (Fin.rev ∘ rows ∘ Fin.rev) (Fin.rev ∘ cols ∘ Fin.rev)).det := by
  rw [← det_submatrix_equiv_self Fin.revPerm]; congr 1

private lemma rev_iff_of_minor_prop {P : R → Prop} (A : Matrix (Fin m) (Fin n) R)
    (Q : ℕ → Prop) :
    (∀ ⦃k : ℕ⦄, Q k → ∀ ⦃r : Fin k → Fin m⦄ ⦃c : Fin k → Fin n⦄, StrictMono r → StrictMono c →
        P (((A.submatrix Fin.rev Fin.rev).submatrix r c).det)) ↔
      (∀ ⦃k : ℕ⦄, Q k → ∀ ⦃r : Fin k → Fin m⦄ ⦃c : Fin k → Fin n⦄, StrictMono r → StrictMono c →
        P ((A.submatrix r c).det)) := by
  have fwd : ∀ B : Matrix (Fin m) (Fin n) R,
      (∀ ⦃k : ℕ⦄, Q k → ∀ ⦃r : Fin k → Fin m⦄ ⦃c : Fin k → Fin n⦄, StrictMono r → StrictMono c →
        P ((B.submatrix r c).det)) →
      (∀ ⦃k : ℕ⦄, Q k → ∀ ⦃r : Fin k → Fin m⦄ ⦃c : Fin k → Fin n⦄, StrictMono r → StrictMono c →
        P (((B.submatrix Fin.rev Fin.rev).submatrix r c).det)) :=
    fun B hB _ hk _ _ hr hc ↦ by
      rw [det_submatrix_rev]; exact hB hk (strictMono_rev_comp_rev hr) (strictMono_rev_comp_rev hc)
  exact ⟨fun h ↦ submatrix_rev_rev A ▸ fwd _ h, fwd A⟩

variable [PartialOrder R]

@[simp] theorem isTotallyPositive_rev_iff (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev Fin.rev).IsTotallyPositive ↔ A.IsTotallyPositive := by
  simpa [IsTotallyPositive] using rev_iff_of_minor_prop (P := (0 < ·)) A (fun _ ↦ True)

@[simp] theorem isTotallyPositiveOfOrder_rev_iff (r : ℕ) (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev Fin.rev).IsTotallyPositiveOfOrder r ↔ A.IsTotallyPositiveOfOrder r :=
  rev_iff_of_minor_prop (P := (0 < ·)) A (· ≤ r)

@[simp] theorem isTotallyNonnegRect_rev_iff (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev Fin.rev).IsTotallyNonnegRect ↔ A.IsTotallyNonnegRect := by
  simpa [IsTotallyNonnegRect] using rev_iff_of_minor_prop (P := (0 ≤ ·)) A (fun _ ↦ True)

@[simp] theorem isTotallyNonnegOfOrder_rev_iff (r : ℕ) (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev Fin.rev).IsTotallyNonnegOfOrder r ↔ A.IsTotallyNonnegOfOrder r :=
  rev_iff_of_minor_prop (P := (0 ≤ ·)) A (· ≤ r)

end OrderReversal

section HadamardPowOrderTwo

variable {ι κ : Type*} [PartialOrder ι] [PartialOrder κ]

/-- Positive Hadamard powers preserve order-`2` total positivity for entrywise positive matrices. -/
theorem isTotallyPositiveOfOrder_two_hadamardPow_iff {A : Matrix ι κ ℝ}
    (hpos : ∀ i j, 0 < A i j) {t : ℝ} (ht : 0 < t) :
    (A.hadamardPow t).IsTotallyPositiveOfOrder 2 ↔ A.IsTotallyPositiveOfOrder 2 := by
  have fwd : ∀ {B : Matrix ι κ ℝ}, (∀ i j, 0 < B i j) → ∀ {s : ℝ}, 0 < s →
      B.IsTotallyPositiveOfOrder 2 → (B.hadamardPow s).IsTotallyPositiveOfOrder 2 := by
    intro B hBpos s hs hB k hk rows cols hrows hcols
    interval_cases k
    · simp [det_isEmpty]
    · rw [det_fin_one]; exact Real.rpow_pos_of_pos (hBpos _ _) s
    · rw [det_fin_two]; simp only [submatrix_apply, hadamardPow_apply]
      rw [← Real.mul_rpow (hBpos _ _).le (hBpos _ _).le,
        ← Real.mul_rpow (hBpos _ _).le (hBpos _ _).le, sub_pos]
      exact Real.rpow_lt_rpow (mul_pos (hBpos _ _) (hBpos _ _)).le
        (hB.pairMinor_pos le_rfl (hrows (show (0 : Fin 2) < 1 by decide))
          (hcols (show (0 : Fin 2) < 1 by decide))) hs
  refine ⟨fun h ↦ ?_, fwd hpos ht⟩
  have hback : ((A.hadamardPow t).hadamardPow t⁻¹).IsTotallyPositiveOfOrder 2 :=
    fwd (B := A.hadamardPow t) (fun i j ↦ Real.rpow_pos_of_pos (hpos i j) t) (inv_pos.mpr ht) h
  rwa [hadamardPow_hadamardPow (fun i j ↦ (hpos i j).le), mul_inv_cancel₀ ht.ne',
    hadamardPow_one] at hback

/-- Nonnegative Hadamard powers preserve order-`2` total nonnegativity. -/
theorem IsTotallyNonnegOfOrder.hadamardPow_two {A : Matrix ι κ ℝ}
    (hA : A.IsTotallyNonnegOfOrder 2) (hnn : ∀ i j, 0 ≤ A i j) {t : ℝ} (ht : 0 ≤ t) :
    (A.hadamardPow t).IsTotallyNonnegOfOrder 2 := by
  intro k hk rows cols hrows hcols
  interval_cases k
  · simp [det_isEmpty]
  · rw [det_fin_one]; exact Real.rpow_nonneg (hnn _ _) t
  · rw [det_fin_two]; simp only [submatrix_apply, hadamardPow_apply]
    rw [← Real.mul_rpow (hnn _ _) (hnn _ _), ← Real.mul_rpow (hnn _ _) (hnn _ _), sub_nonneg]
    exact Real.rpow_le_rpow (mul_nonneg (hnn _ _) (hnn _ _))
      (hA.pairMinor_nonneg le_rfl (hrows (show (0 : Fin 2) < 1 by decide))
        (hcols (show (0 : Fin 2) < 1 by decide))) ht

/-- Positive Hadamard powers preserve order-`2` total nonnegativity (iff form). -/
theorem isTotallyNonnegOfOrder_two_hadamardPow_iff {A : Matrix ι κ ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) {t : ℝ} (ht : 0 < t) :
    (A.hadamardPow t).IsTotallyNonnegOfOrder 2 ↔ A.IsTotallyNonnegOfOrder 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.hadamardPow_two hnn ht.le⟩
  have hback : ((A.hadamardPow t).hadamardPow t⁻¹).IsTotallyNonnegOfOrder 2 :=
    h.hadamardPow_two (fun i j ↦ Real.rpow_nonneg (hnn i j) t) (inv_pos.mpr ht).le
  rwa [hadamardPow_hadamardPow hnn, mul_inv_cancel₀ ht.ne', hadamardPow_one] at hback

end HadamardPowOrderTwo

end Symmetries

/-! ### 3. Cauchy–Binet minor formula and multiplicative closure -/

section CauchyBinet

/-- **Cauchy–Binet formula for arbitrary minors**: over any commutative ring `R`, the `k × k` minor
of `A * B` on `rows` and `cols` is the sum over `k`-element subsets `s` of `Fin p` of the product
of the corresponding `k × k` minors of `A` and `B`. -/
theorem det_submatrix_mul_eq_sum_powersetCard {ι κ R : Type*} [CommRing R] {p k : ℕ}
    (A : Matrix ι (Fin p) R) (B : Matrix (Fin p) κ R)
    (rows : Fin k → ι) (cols : Fin k → κ) :
    ((A * B).submatrix rows cols).det =
      ∑ s : {s : Finset (Fin p) // s.card = k},
        (A.submatrix rows (s.val.orderEmbOfFin s.property)).det *
          (B.submatrix (s.val.orderEmbOfFin s.property) cols).det := by
  let x : Fin k → Fin p → R := fun i r ↦ A (rows i) r
  let y : Fin k → Fin p → R := fun j r ↦ B r (cols j)
  have hmul : (A * B).submatrix rows cols = Matrix.of x * (Matrix.of y)ᵀ := by
    ext i j; simp [x, y, Matrix.mul_apply]
  rw [hmul, TauCeti.det_mul_transpose_eq_sum_plucker_mul x y]
  let e : Set.powersetCard (Fin p) k ≃ {s : Finset (Fin p) // s.card = k} :=
    ⟨fun s ↦ ⟨s.val, Set.powersetCard.card_eq s⟩, fun s ↦ ⟨s.val, by simp [Set.powersetCard]⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine Fintype.sum_equiv e _ _ fun s ↦ ?_
  have hemb : (Set.powersetCard.ofFinEmbEquiv.symm s : Fin k → Fin p) =
      (e s).val.orderEmbOfFin (e s).property := by
    refine (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono.eq_of_range_eq
      ((e s).val.orderEmbOfFin (e s).property).strictMono ?_
    ext r; rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
    simp [e, Finset.range_orderEmbOfFin]
  have hA : TauCeti.plucker x s =
      (A.submatrix rows ((e s).val.orderEmbOfFin (e s).property)).det := by
    rw [TauCeti.plucker_apply]
    exact congrArg Matrix.det (Matrix.ext fun i j ↦ by simp [x, hemb])
  have hB : TauCeti.plucker y s =
      (B.submatrix ((e s).val.orderEmbOfFin (e s).property) cols).det := by
    rw [TauCeti.plucker_apply, ← det_transpose]
    exact congrArg Matrix.det (Matrix.ext fun i j ↦ by simp [y, hemb])
  rw [hA, hB]

variable {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ] [CommRing R]
  [LinearOrder R] [IsStrictOrderedRing R]

theorem IsTotallyNonnegRect.mul {p : ℕ} {A : Matrix ι (Fin p) R} {B : Matrix (Fin p) κ R}
    (hA : A.IsTotallyNonnegRect) (hB : B.IsTotallyNonnegRect) : (A * B).IsTotallyNonnegRect := by
  intro k rows cols hrows hcols; rw [det_submatrix_mul_eq_sum_powersetCard]
  exact Finset.sum_nonneg fun s _ ↦
    mul_nonneg (hA hrows (s.val.orderEmbOfFin s.property).strictMono)
      (hB (s.val.orderEmbOfFin s.property).strictMono hcols)

theorem IsTotallyNonneg.mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyNonneg) (hB : B.IsTotallyNonneg) : (A * B).IsTotallyNonneg :=
  IsTotallyNonnegRect.mul hA hB

theorem IsTotallyNonnegOfOrder.mul {p r : ℕ} {A : Matrix ι (Fin p) R} {B : Matrix (Fin p) κ R}
    (hA : A.IsTotallyNonnegOfOrder r) (hB : B.IsTotallyNonnegOfOrder r) :
    (A * B).IsTotallyNonnegOfOrder r := by
  intro k hk rows cols hrows hcols; rw [det_submatrix_mul_eq_sum_powersetCard]
  exact Finset.sum_nonneg fun s _ ↦
    mul_nonneg (hA hk hrows (s.val.orderEmbOfFin s.property).strictMono)
      (hB hk (s.val.orderEmbOfFin s.property).strictMono hcols)

/-- If `r ≤ p`, the product of two matrices totally positive of order `r` is totally positive of
order `r`. -/
theorem IsTotallyPositiveOfOrder.mul {p r : ℕ} {A : Matrix ι (Fin p) R} {B : Matrix (Fin p) κ R}
    (hrp : r ≤ p) (hA : A.IsTotallyPositiveOfOrder r) (hB : B.IsTotallyPositiveOfOrder r) :
    (A * B).IsTotallyPositiveOfOrder r := by
  intro k hk rows cols hrows hcols; rw [det_submatrix_mul_eq_sum_powersetCard]
  have hkp : k ≤ p := hk.trans hrp
  let s₀ : Finset (Fin p) := (Finset.univ : Finset (Fin k)).map
    ⟨Fin.castLE hkp, Fin.castLE_injective hkp⟩
  exact Finset.sum_pos (fun s _ ↦
    mul_pos (hA hk hrows (s.val.orderEmbOfFin s.property).strictMono)
      (hB hk (s.val.orderEmbOfFin s.property).strictMono hcols)) ⟨⟨s₀, by simp [s₀]⟩,
          Finset.mem_univ _⟩

/-- If `min m n ≤ p`, the product of totally positive `m × p` and `p × n` matrices is totally
positive. -/
theorem IsTotallyPositive.mul {m p n : ℕ} {A : Matrix (Fin m) (Fin p) R}
    {B : Matrix (Fin p) (Fin n) R} (hmn : min m n ≤ p)
    (hA : A.IsTotallyPositive) (hB : B.IsTotallyPositive) : (A * B).IsTotallyPositive :=
  (isTotallyPositive_iff_ofOrder (A * B) le_rfl).mpr
    ((hA.ofOrder (min m n)).mul hmn (hB.ofOrder (min m n)))

theorem IsTotallyPositive.mul_square {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyPositive) (hB : B.IsTotallyPositive) : (A * B).IsTotallyPositive :=
  hA.mul (by simp) hB

end CauchyBinet

/-! ### 4. Fekete's contiguous-minor criterion and total positivity of exponential kernels -/

section Fekete

section ContiguousDefs

variable {m n : ℕ} {R : Type*}

/-- The contiguous `k × k` submatrix of `A : Matrix (Fin m) (Fin n) R` starting at `(i₀, j₀)`. -/
def contiguousSubmatrix (A : Matrix (Fin m) (Fin n) R) (k : ℕ) {i₀ j₀ : ℕ}
    (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n) : Matrix (Fin k) (Fin k) R :=
  A.submatrix (fun a ↦ ⟨i₀ + a.val, by omega⟩) (fun b ↦ ⟨j₀ + b.val, by omega⟩)

theorem contiguousSubmatrix_def (A : Matrix (Fin m) (Fin n) R) (k : ℕ) {i₀ j₀ : ℕ}
    (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n) :
    A.contiguousSubmatrix k hi hj =
      A.submatrix (fun a ↦ ⟨i₀ + a.val, by omega⟩) (fun b ↦ ⟨j₀ + b.val, by omega⟩) := rfl

@[simp, grind =] theorem contiguousSubmatrix_apply (A : Matrix (Fin m) (Fin n) R) (k : ℕ)
    {i₀ j₀ : ℕ} (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n) (a b : Fin k) :
    A.contiguousSubmatrix k hi hj a b = A ⟨i₀ + a.val, by omega⟩ ⟨j₀ + b.val, by omega⟩ := rfl

/-- Every contiguous `k × k` minor of `A` has strictly positive determinant. -/
def HasPosContiguousMinors [CommRing R] [PartialOrder R] (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ ⦃k i₀ j₀ : ℕ⦄ (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n), 0 < (A.contiguousSubmatrix k hi hj).det

theorem hasPosContiguousMinors_def [CommRing R] [PartialOrder R] (A : Matrix (Fin m) (Fin n) R) :
    A.HasPosContiguousMinors ↔
      ∀ ⦃k i₀ j₀ : ℕ⦄ (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n),
        0 < (A.contiguousSubmatrix k hi hj).det := Iff.rfl

/-- Every contiguous `k × k` minor of `A` of order `k ≤ r` has strictly positive determinant. -/
def HasPosContiguousMinorsOfOrder [CommRing R] [PartialOrder R] (r : ℕ)
    (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ ⦃k : ℕ⦄, k ≤ r → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n),
    0 < (A.contiguousSubmatrix k hi hj).det

theorem hasPosContiguousMinorsOfOrder_def [CommRing R] [PartialOrder R] (r : ℕ)
    (A : Matrix (Fin m) (Fin n) R) :
    A.HasPosContiguousMinorsOfOrder r ↔
      ∀ ⦃k : ℕ⦄, k ≤ r → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n),
        0 < (A.contiguousSubmatrix k hi hj).det := Iff.rfl

end ContiguousDefs

section PluckerThreeTerm

private lemma det_appendSingleLastCol {R : Type*} [CommRing R] {t : ℕ}
    (C : Matrix (Fin (t + 1)) (Fin t) R) (p : Fin (t + 1)) :
    (Matrix.of fun i : Fin (t + 1) ↦ Fin.snoc (C i) (if i = p then (1 : R) else 0)).det =
      (-1 : R) ^ (p.val + t) * (C.submatrix p.succAbove id).det := by
  let M : Matrix (Fin (t + 1)) (Fin (t + 1)) R :=
    Matrix.of fun i ↦ Fin.snoc (C i) (if i = p then (1 : R) else 0)
  change M.det = _
  rw [Matrix.det_succ_column M (Fin.last t), Finset.sum_eq_single p]
  · have hsub : M.submatrix p.succAbove (Fin.last t).succAbove = C.submatrix p.succAbove id := by
      ext i j; simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
    rw [hsub]; simp [M, Fin.snoc_last]
  · intro i _ hip; simp [M, Fin.snoc_last, hip]
  · intro hp; exact (hp (Finset.mem_univ p)).elim

private lemma submatrix_appendSingle_dropFirstCol {R : Type*} [CommRing R] {s : ℕ}
    (B : Matrix (Fin (s + 3)) (Fin (s + 2)) R) (p : Fin (s + 3))
    (f : Fin (s + 2) → Fin (s + 3)) (q' : Fin (s + 2)) (hiff : ∀ i, f i = p ↔ i = q') :
    (Matrix.of fun i : Fin (s + 3) ↦ Fin.snoc (B i) (if i = p then (1 : R) else 0)).submatrix
        f (0 : Fin (s + 3)).succAbove =
      Matrix.of fun i : Fin (s + 2) ↦
        Fin.snoc ((B.submatrix f Fin.succ) i) (if i = q' then (1 : R) else 0) := by
  ext i j; simp only [submatrix_apply, Fin.zero_succAbove, Matrix.of_apply]
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · have hlast : (Fin.last (s + 1)).succ = Fin.last (s + 2) := rfl
    rw [hlast, Fin.snoc_last, Fin.snoc_last]; simp [hiff]
  · have hcast : j'.castSucc.succ = j'.succ.castSucc := (Fin.succ_castSucc j').symm
    change Fin.snoc (α := fun _ ↦ R) (B (f i)) _ j'.castSucc.succ =
      Fin.snoc (α := fun _ ↦ R) (B.submatrix f Fin.succ i) _ j'.castSucc
    rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl

/-- Three-term positive-sign Plücker identity for an `(s + 3) × (s + 2)` matrix `B` and an interior
row index `p = q.castSucc.succ` (`q : Fin (s + 1)`), derived from Desnanot–Jacobi condensation. -/
private lemma fekete_three_term_identity {R : Type*} [CommRing R] {s : ℕ}
    (B : Matrix (Fin (s + 3)) (Fin (s + 2)) R) (q : Fin (s + 1)) :
    (B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det *
        (B.submatrix q.castSucc.succ.succAbove id).det =
      (B.submatrix Fin.castSucc id).det *
          ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det +
        (B.submatrix Fin.succ id).det *
          ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det := by
  let p : Fin (s + 3) := q.castSucc.succ
  let M : Matrix (Fin (s + 3)) (Fin (s + 3)) R :=
    Matrix.of fun i ↦ Fin.snoc (B i) (if i = p then (1 : R) else 0)
  have hDJ := Matrix.det_interiorCore_mul_det M
  have hcore : interiorCore M = B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ := by
    ext i j; simp only [interiorCore_apply, M, Matrix.of_apply, submatrix_apply]
    have hcast : j.castSucc.succ = j.succ.castSucc := (Fin.succ_castSucc j).symm
    change Fin.snoc (α := fun _ ↦ R) (B i.castSucc.succ) _ j.castSucc.succ = _
    rw [hcast, Fin.snoc_castSucc]
  have hdetM : M.det = (-1 : R) ^ (q.val + 1 + (s + 2)) * (B.submatrix p.succAbove id).det := by
    simpa [M, p] using det_appendSingleLastCol B p
  have hTL : M.submatrix (Fin.last (s + 2)).succAbove (Fin.last (s + 2)).succAbove =
      B.submatrix Fin.castSucc id := by ext i j; simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
  have hBL : M.submatrix (0 : Fin (s + 3)).succAbove (Fin.last (s + 2)).succAbove =
      B.submatrix Fin.succ id := by ext i j; simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
  have hBR : (M.submatrix (0 : Fin (s + 3)).succAbove (0 : Fin (s + 3)).succAbove).det =
      (-1 : R) ^ (q.val + (s + 1)) *
        ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det := by
    rw [show M.submatrix (0 : Fin (s + 3)).succAbove (0 : Fin (s + 3)).succAbove =
        M.submatrix Fin.succ (0 : Fin (s + 3)).succAbove from rfl,
      submatrix_appendSingle_dropFirstCol B p Fin.succ q.castSucc (fun _ ↦ by simp [p])]
    simpa using det_appendSingleLastCol (B.submatrix Fin.succ Fin.succ) q.castSucc
  have hTR : (M.submatrix (Fin.last (s + 2)).succAbove (0 : Fin (s + 3)).succAbove).det =
      (-1 : R) ^ (q.val + 1 + (s + 1)) *
        ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det := by
    rw [show M.submatrix (Fin.last (s + 2)).succAbove (0 : Fin (s + 3)).succAbove =
        M.submatrix Fin.castSucc (0 : Fin (s + 3)).succAbove by
        ext i j; simp [Fin.succAbove_last],
      submatrix_appendSingle_dropFirstCol B p Fin.castSucc q.succ
        (fun _ ↦ by simp [p, Fin.ext_iff])]
    simpa using det_appendSingleLastCol (B.submatrix Fin.castSucc Fin.succ) q.succ
  rw [hcore, hdetM, hTL, hBL, hBR, hTR] at hDJ
  set σ : R := (-1 : R) ^ (q.val + (s + 1))
  have hσ_sq : σ * σ = 1 := by
    dsimp [σ]; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h1 : (-1 : R) ^ (q.val + 1 + (s + 2)) = σ := by
    dsimp [σ]
    rw [show q.val + 1 + (s + 2) = q.val + (s + 1) + 2 by omega, pow_add, neg_one_sq, mul_one]
  have h2 : (-1 : R) ^ (q.val + 1 + (s + 1)) = -σ := by
    dsimp [σ]
    rw [show q.val + 1 + (s + 1) = q.val + (s + 1) + 1 by omega, pow_add, pow_one, mul_neg_one]
  rw [h1, h2] at hDJ
  have hmul := congrArg (σ * ·) hDJ
  calc (B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det *
        (B.submatrix p.succAbove id).det
      = (σ * σ) * _ := by rw [hσ_sq, one_mul]
    _ = σ * ((B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det *
          (σ * (B.submatrix p.succAbove id).det)) := by ring
    _ = σ * ((B.submatrix Fin.castSucc id).det *
          (σ * ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det) -
        (-σ * ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det) *
          (B.submatrix Fin.succ id).det) := hmul
    _ = (σ * σ) * ((B.submatrix Fin.castSucc id).det *
            ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det +
          (B.submatrix Fin.succ id).det *
            ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det) := by ring
    _ = _ := by rw [hσ_sq, one_mul]

end PluckerThreeTerm

section FeketeCriterion

private lemma strictMono_fin_step_le {m k : ℕ} {f : Fin (k + 1) → Fin m} (hf : StrictMono f)
    {a b : ℕ} (ha : a ≤ b) (hb : b ≤ k) : (f ⟨a, by omega⟩).val + (b - a) ≤
        (f ⟨b, by omega⟩).val := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha; rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have hlt := hf (show (⟨a + d, by omega⟩ : Fin (k + 1)) < ⟨a + (d + 1), by omega⟩ by
      change a + d < a + (d + 1); omega)
    exact Nat.le_trans (Nat.succ_le_succ h1) hlt

private lemma exists_insert_strictMono {m s : ℕ} {rows : Fin (s + 2) → Fin m}
    (hrows : StrictMono rows) (hspan : s + 1 < (rows (Fin.last (s + 1))).val - (rows 0).val) :
    ∃ (rows' : Fin (s + 3) → Fin m) (q : Fin (s + 1)),
      StrictMono rows' ∧ rows' 0 = rows 0 ∧
      rows' (Fin.last (s + 2)) = rows (Fin.last (s + 1)) ∧
      rows' ∘ q.castSucc.succ.succAbove = rows := by
  have hgap : ∃ a : Fin (s + 1), (rows a.castSucc).val + 1 < (rows a.succ).val := by
    by_contra hall; push Not at hall
    have hle : ∀ t : ℕ, (ht : t ≤ s + 1) → (rows ⟨t, by omega⟩).val ≤ (rows 0).val + t := by
      intro t ht; induction t with
      | zero => simp
      | succ t ih =>
        have hstep := hall ⟨t, by omega⟩; have hprev := ih (by omega)
        change (rows ⟨t + 1, by omega⟩).val ≤ (rows ⟨t, by omega⟩).val + 1 at hstep; omega
    have hlast := hle (s + 1) le_rfl
    change (rows (Fin.last (s + 1))).val ≤ (rows 0).val + (s + 1) at hlast; omega
  obtain ⟨q, hq⟩ := hgap
  let rows' : Fin (s + 3) → Fin m := fun i ↦
    if hlt : i.val < q.val + 1 then rows ⟨i.val, by omega⟩
    else if heq : i.val = q.val + 1 then ⟨(rows q.castSucc).val + 1, by omega⟩
    else rows ⟨i.val - 1, by omega⟩
  have hmono : StrictMono rows' := fun i j hij ↦ by
    have hval : i.val < j.val := hij
    simp only [rows']
    split_ifs with hi1 hj1 hj2 hi2 hj3 hj4
    · exact hrows (show (⟨i.val, _⟩ : Fin (s + 2)) < ⟨j.val, _⟩ from hval)
    · have : (rows ⟨i.val, by omega⟩).val ≤ (rows q.castSucc).val :=
        hrows.monotone (Nat.le_of_lt_succ hi1)
      change (rows ⟨i.val, by omega⟩).val < (rows q.castSucc).val + 1; omega
    · exact hrows (show (⟨i.val, _⟩ : Fin (s +
        2)) < ⟨j.val - 1, _⟩ by change i.val < j.val - 1; omega)
    · omega
    · omega
    · have := hrows.monotone (show q.succ ≤ (⟨j.val - 1, by omega⟩ : Fin (s + 2)) by
        change q.val + 1 ≤ j.val - 1; omega)
      change (rows q.castSucc).val + 1 < (rows ⟨j.val - 1, by omega⟩).val; omega
    · omega
    · omega
    · exact hrows (show (⟨i.val - 1, _⟩ : Fin (s + 2)) < ⟨j.val - 1, _⟩ by
        change i.val - 1 < j.val - 1; omega)
  refine ⟨rows', q, hmono, by simp [rows'], ?_, ?_⟩
  · simp only [rows', Fin.val_last]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]; rfl
  · ext i; simp only [Function.comp_apply, rows']
    by_cases hlt : i.castSucc < q.castSucc.succ
    · have hval : i.val < q.val + 1 := hlt
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp [hval]
    · have hge : q.castSucc.succ ≤ i.castSucc := not_lt.mp hlt
      rw [Fin.succAbove_of_le_castSucc _ _ hge]
      have hval : q.val + 1 ≤ i.val := hge
      rw [dite_eq_right (by simp; omega), dite_eq_right (by simp; omega)]; simp

private lemma fekete_rows_step {m n s : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hsmall : ∀ ⦃rows : Fin (s + 1) → Fin m⦄ ⦃j₀ : ℕ⦄ (hj : j₀ + (s + 1) ≤ n),
      StrictMono rows → 0 < (A.submatrix rows (fun b : Fin (s + 1) ↦ ⟨j₀ + b.val, by omega⟩)).det)
    (hcontig : ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + (s + 2) ≤ m) (hj : j₀ + (s + 2) ≤ n),
      0 < (A.contiguousSubmatrix (s + 2) hi hj).det) :
    ∀ ⦃rows : Fin (s + 2) → Fin m⦄ ⦃j₀ : ℕ⦄ (hj : j₀ + (s + 2) ≤ n),
      StrictMono rows →
        0 < (A.submatrix rows (fun b : Fin (s + 2) ↦ ⟨j₀ + b.val, by omega⟩)).det := by
  have haux : ∀ (d : ℕ) ⦃rows : Fin (s + 2) → Fin m⦄ ⦃j₀ : ℕ⦄ (hj : j₀ + (s + 2) ≤ n),
      StrictMono rows → (rows (Fin.last (s + 1))).val - (rows 0).val = d →
      0 < (A.submatrix rows (fun b : Fin (s + 2) ↦ ⟨j₀ + b.val, by omega⟩)).det := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro rows j₀ hj hrows hspan
      have hge : s + 1 ≤ (rows (Fin.last (s + 1))).val - (rows 0).val := by
        have hstep := strictMono_fin_step_le hrows (Nat.zero_le (s + 1)) le_rfl
        change (rows 0).val + (s + 1 - 0) ≤ (rows (Fin.last (s + 1))).val at hstep; omega
      by_cases hgt : s + 1 < (rows (Fin.last (s + 1))).val - (rows 0).val
      · obtain ⟨rows', q, hrows', h0', hlast', hcomp⟩ := exists_insert_strictMono hrows hgt
        let cols : Fin (s + 2) → Fin n := fun b ↦ ⟨j₀ + b.val, by omega⟩
        let B : Matrix (Fin (s + 3)) (Fin (s + 2)) ℝ := A.submatrix rows' cols
        have hid := fekete_three_term_identity B q
        have hLHS2 : B.submatrix q.castSucc.succ.succAbove id = A.submatrix rows cols := by
          ext i j; simp only [B, submatrix_apply, id_eq]
          rw [← Function.comp_apply (f := rows'), hcomp]
        have hsmall_B (f : Fin (s + 1) → Fin (s + 3)) (hf : StrictMono f) :
            0 < (B.submatrix f Fin.succ).det := by
          have hsub : B.submatrix f Fin.succ =
              A.submatrix (rows' ∘ f) (fun b : Fin (s + 1) ↦ ⟨(j₀ + 1) + b.val, by omega⟩) := by
            ext i j; simp only [B, submatrix_apply, Function.comp_apply, cols]
            congr 1; ext; simp; omega
          rw [hsub]; exact hsmall (by omega) (hrows'.comp hf)
        have hcore_pos := hsmall_B _ (Fin.strictMono_succ.comp Fin.strictMono_castSucc)
        have hBR_pos := hsmall_B _ (Fin.strictMono_succ.comp q.castSucc.strictMono_succAbove)
        have hTR_pos := hsmall_B _ (Fin.strictMono_castSucc.comp q.succ.strictMono_succAbove)
        have hTL_pos : 0 < (B.submatrix Fin.castSucc id).det := by
          have hlt_span : ((rows' ∘ Fin.castSucc) (Fin.last (s + 1))).val -
              ((rows' ∘ Fin.castSucc) 0).val < d := by
            have hlt_last :
                (rows' (Fin.last (s + 1)).castSucc).val < (rows (Fin.last (s + 1))).val := by
              rw [← hlast']; exact hrows' (show (Fin.last (s + 1)).castSucc < Fin.last (s + 2) by
                change s + 1 < s + 2; omega)
            have hle0 : (rows 0).val ≤ (rows' (Fin.last (s + 1)).castSucc).val := by
              rw [← h0']; exact hrows'.monotone (Fin.zero_le _)
            change (rows' (Fin.last (s + 1)).castSucc).val - (rows' 0).val < d
            rw [h0']; omega
          exact ih _ hlt_span hj (hrows'.comp Fin.strictMono_castSucc) rfl
        have hBL_pos : 0 < (B.submatrix Fin.succ id).det := by
          have hlt_span : ((rows' ∘ Fin.succ) (Fin.last (s + 1))).val -
              ((rows' ∘ Fin.succ) 0).val < d := by
            have hgt0 : (rows 0).val < (rows' (0 : Fin (s + 2)).succ).val := by
              rw [← h0']; exact hrows' (Fin.succ_pos 0)
            have hle_last : (rows' (0 : Fin (s + 2)).succ).val ≤ (rows (Fin.last (s + 1))).val := by
              rw [← hlast']; exact hrows'.monotone (Fin.le_last _)
            change (rows' (Fin.last (s + 2))).val - (rows' (0 : Fin (s + 2)).succ).val < d
            rw [hlast']; omega
          exact ih _ hlt_span hj (hrows'.comp Fin.strictMono_succ) rfl
        rw [hLHS2] at hid
        exact pos_of_mul_pos_right
          (hid ▸ add_pos (mul_pos hTL_pos hBR_pos) (mul_pos hBL_pos hTR_pos)) hcore_pos.le
      · have hrows_eq : ∀ a : Fin (s + 2), (rows a).val = (rows 0).val + a.val := fun a ↦ by
          have h1 := strictMono_fin_step_le hrows (Nat.zero_le a.val) (by omega)
          have h2 := strictMono_fin_step_le hrows (show a.val ≤ s + 1 by omega) le_rfl
          change (rows 0).val + (a.val - 0) ≤ (rows a).val at h1
          change (rows a).val + (s + 1 - a.val) ≤ (rows (Fin.last (s + 1))).val at h2; omega
        have hi : (rows 0).val + (s + 2) ≤ m := by
          have := hrows_eq (Fin.last (s + 1)); have hlt := (rows (Fin.last (s + 1))).isLt
          simp only [Fin.val_last] at this; omega
        have hmat : A.submatrix rows (fun b : Fin (s + 2) ↦ ⟨j₀ + b.val, by omega⟩) =
            A.contiguousSubmatrix (s + 2) hi hj := by
          ext a b; simp only [submatrix_apply, contiguousSubmatrix_apply]
          congr 1; ext; exact hrows_eq a
        rw [hmat]; exact hcontig hi hj
  exact fun _ _ hj hrows ↦ haux _ hj hrows rfl

/-- **Fekete's criterion (order-bounded form, 1912)**: a real `m × n` matrix is totally positive of
order `r` if and only if all of its contiguous minors of size `k ≤ r` are strictly positive. -/
theorem isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder {m n : ℕ} (r : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    A.IsTotallyPositiveOfOrder r ↔ A.HasPosContiguousMinorsOfOrder r := by
  constructor
  · intro hA k hk i₀ j₀ hi hj; rw [contiguousSubmatrix_def]
    exact hA hk (fun a b hab ↦ by change i₀ + a.val < i₀ + b.val; omega)
      (fun a b hab ↦ by change j₀ + a.val < j₀ + b.val; omega)
  · intro hcontig
    induction r with
    | zero =>
      intro k hk _ _ _ _
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0; simp [det_isEmpty]
    | succ r ih =>
      have hprev : A.IsTotallyPositiveOfOrder r := ih fun k hk ↦ hcontig (hk.trans (Nat.le_succ r))
      intro k hk rows cols hrows hcols
      rcases lt_or_eq_of_le hk with hlt | rfl
      · exact hprev (Nat.lt_succ_iff.mp hlt) hrows hcols
      · match r with
        | 0 =>
          have hi : (rows 0).val + 1 ≤ m := by omega
          have hj : (cols 0).val + 1 ≤ n := by omega
          have hmat : A.submatrix rows cols = A.contiguousSubmatrix 1 hi hj := by
            ext a b; fin_cases a; fin_cases b; simp [contiguousSubmatrix_apply]
          rw [hmat]; exact hcontig le_rfl hi hj
        | s + 1 =>
          have hstep1 := fekete_rows_step
            (fun _ j₀ _ hr' ↦ hprev le_rfl hr' (fun a b hab ↦ by
              change j₀ + a.val < j₀ + b.val; omega))
            (fun _ _ hi hj ↦ hcontig le_rfl hi hj)
          let B : Matrix (Fin n) (Fin (s + 2)) ℝ := (A.submatrix rows id)ᵀ
          have hB_small : ∀ ⦃c' : Fin (s + 1) → Fin n⦄ ⦃i₀ : ℕ⦄ (hi : i₀ + (s + 1) ≤ s + 2),
              StrictMono c' →
              0 < (B.submatrix c' (fun b : Fin (s + 1) ↦ ⟨i₀ + b.val, by omega⟩)).det := by
            intro c' i₀ hi hc'; rw [← det_transpose]
            have hsub : (B.submatrix c' (fun b : Fin (s + 1) ↦ ⟨i₀ + b.val, by omega⟩))ᵀ =
                A.submatrix (fun b : Fin (s + 1) ↦ rows ⟨i₀ + b.val, by omega⟩) c' := by
              ext a b; simp [B]
            rw [hsub]
            exact hprev le_rfl (hrows.comp fun a b hab ↦ by
              change i₀ + a.val < i₀ + b.val; omega) hc'
          have hB_contig : ∀ ⦃j₀ i₀ : ℕ⦄ (hj : j₀ + (s + 2) ≤ n) (hi : i₀ + (s + 2) ≤ s + 2),
              0 < (B.contiguousSubmatrix (s + 2) hj hi).det := by
            intro j₀ i₀ hj hi; have hi0 : i₀ = 0 := by omega
            subst hi0; rw [← det_transpose]
            have hsub : (B.contiguousSubmatrix (s + 2) hj hi)ᵀ =
                A.submatrix rows (fun b : Fin (s + 2) ↦ ⟨j₀ + b.val, by omega⟩) := by
              ext a b; simp [B, contiguousSubmatrix_apply]
            rw [hsub]; exact hstep1 hj hrows
          have hres := fekete_rows_step hB_small hB_contig (rows := cols) (j₀ := 0)
            (by omega) hcols
          rw [← det_transpose] at hres
          have hsub : (B.submatrix cols (fun b : Fin (s + 2) ↦ ⟨0 + b.val, by omega⟩))ᵀ =
              A.submatrix rows cols := by ext a b; simp [B]
          rwa [hsub] at hres

/-- **Fekete's criterion (1912)**: a real `m × n` matrix is totally positive if and only if all of
its contiguous minors are strictly positive. -/
theorem isTotallyPositive_iff_hasPosContiguousMinors {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.IsTotallyPositive ↔ A.HasPosContiguousMinors := by
  rw [isTotallyPositive_iff_ofOrder A le_rfl,
    isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder]
  exact ⟨fun h k i₀ j₀ hi hj ↦ h (by omega) hi hj, fun h k _ i₀ j₀ hi hj ↦ h hi hj⟩

/-- **Total positivity of the exponential kernel**: for strictly increasing real sequences
`x : Fin m → ℝ` and `y : Fin n → ℝ`, the matrix `(exp (x i * y j))` is totally positive. -/
theorem isTotallyPositive_exp_mul {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) :
    (Matrix.of fun i j ↦ Real.exp (x i * y j)).IsTotallyPositive := fun _ _ _ hrows hcols ↦
  PaperLib.Real.det_exp_mul_pos (hx.comp hrows) (hy.comp hcols)

end FeketeCriterion

end Fekete

/-! ### 5. Non-vacuity and separation witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- Active positive witness on `Fin 2`: the exponential kernel matrix `(exp (i * j))` is totally
positive, hence symmetric positive definite. -/
theorem exists_isTotallyPositive_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsTotallyPositive ∧ A.PosDef := by
  let x : Fin 2 → ℝ := fun i ↦ (i.val : ℝ)
  have hx : StrictMono x := fun i j hij ↦ Nat.cast_lt.mpr hij
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ Real.exp (x i * x j)
  have hTP : A.IsTotallyPositive := isTotallyPositive_exp_mul hx hx
  exact ⟨A, hTP, hTP.posDef (by ext i j; simp [A, mul_comm])⟩

/-- Separation witness on `Fin 2`: the identity matrix is totally nonnegative
(`Matrix.IsTotallyNonneg`) but not totally positive (it has zero off-diagonal entries). -/
theorem exists_isTotallyNonneg_not_isTotallyPositive_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsTotallyNonneg ∧ ¬ A.IsTotallyPositive :=
  ⟨1, IsTotallyNonneg.one, fun hTP ↦ by have hpos := hTP.entry_pos 0 1; simp at hpos⟩

/-- Order-separation witness on `Fin 3`: a real `3 × 3` matrix that is totally positive of order `2`
but not totally positive of order `3` (its determinant is zero). -/
theorem exists_isTotallyPositiveOfOrder_two_not_three_finThree :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsTotallyPositiveOfOrder 2 ∧ ¬ A.IsTotallyPositiveOfOrder 3 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 3 | 0, 1 => 2 | 0, 2 => 1
    | 1, 0 => 2 | 1, 1 => 2 | 1, 2 => 2
    | 2, 0 => 1 | 2, 1 => 2 | _, _ => 3
  have hdet : A.det = 0 := by rw [det_fin_three]; norm_num [A]
  have hTP2 : A.IsTotallyPositiveOfOrder 2 := by
    rw [isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder]
    intro k hk i₀ j₀ hi hj
    interval_cases k
    · simp [contiguousSubmatrix_def, det_isEmpty]
    · rw [contiguousSubmatrix_def, det_fin_one]
      have : i₀ < 3 := by omega
      have : j₀ < 3 := by omega
      interval_cases i₀ <;> interval_cases j₀ <;> norm_num [A]
    · rw [contiguousSubmatrix_def, det_fin_two]
      have : i₀ < 2 := by omega
      have : j₀ < 2 := by omega
      interval_cases i₀ <;> interval_cases j₀ <;> norm_num [A]
  refine ⟨A, hTP2, fun hTP3 ↦ ?_⟩
  have hpos := hTP3 (k := 3) le_rfl (rows := id) (cols := id) strictMono_id strictMono_id
  rw [submatrix_id_id, hdet] at hpos; exact lt_irrefl 0 hpos
end Witnesses
end Matrix
