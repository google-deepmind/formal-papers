module

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import PaperLib.Algebra.Order.SimplicialDimensionGroup.Unimodular

import Mathlib.Tactic.Positivity

/-!
# Multidimensional Jacobi–Perron Continued Fractions

Foundational matrix-algebraic, algorithmic, and ordered-group theory of multidimensional
Jacobi–Perron continued fractions in dimension `m + 2` (`m : ℕ`) after Perron (1907) and
Bernstein (1971):

1. **Partial-quotient companion matrices**: `JacobiPerron.partialMatrix b` over any semiring `R`,
   explicit inverse `partialInvMatrix b`, bundled `partialMatrixGL b` and
   `partialMatrixTransposeGL b` in `GL (Fin (m + 2)) R`, `det (partialMatrix b) = (-1)^(m+1)`,
   and `m = 0` conjugation by `swapTwoMatrix` to `GenContFract.simpStepMatrix`.
2. **Cumulative products and Bernstein recurrence**: `JacobiPerron.cumulMatrix B k`, bundled
   `cumulMatrixGL B k`, determinant `((-1)^(m+1))^k`, column-shift law, Bernstein's `(m + 2)`-term
   recurrence, denominator positivity and monotonicity for admissible nonnegative digits, and the
   `m = 0` bridge to `GenContFract.continuantMatrix`.
3. **Guarded floor algorithm**: `floorDigits`, `IsStepActive`, `jpStep` (returning `0` on
   termination), `jpRem`, `jpDigits`, `jpScale`, `IsTerminating`, `IsNonTerminating`, Perron's
   digit admissibility inequalities, and the projective identity
   `jpScale v k • P_k · (1, jpRem v k) = (1, v)`.
4. **Simplicial dimension-group and dual-cone bridge**: identification of
   `Order.unimodularCumul` with `(cumulMatrix B k)ᵀ`, dimension-group and order-unit structure on
   `Order.unimodularUnionCone`, and `(1, v) ∈ Order.unimodularDualConeInter` for nonnegative
   non-terminating `v`.
5. **Nontrivial witnesses**: `m = 0` Fibonacci specialization, golden-ratio fixed point
   `![(1 + √5) / 2]`, two-step terminating rational `![3 / 2]`, and `3 × 3` determinant and
   non-commutativity witnesses over `ℤ`.

## Main declarations

- `JacobiPerron.partialMatrix`, `JacobiPerron.partialInvMatrix`, `JacobiPerron.partialMatrixGL`,
  `JacobiPerron.partialMatrixTransposeGL`, `JacobiPerron.det_partialMatrix`,
  `JacobiPerron.isUnit_det_partialMatrix`, `JacobiPerron.swapTwoMatrix`,
  `JacobiPerron.swapTwoMatrix_mul_partialMatrix_mul_swapTwoMatrix`
- `JacobiPerron.cumulMatrix`, `JacobiPerron.cumulMatrixGL`, `JacobiPerron.det_cumulMatrix`,
  `JacobiPerron.cumulMatrix_col_eq_add_zero`, `JacobiPerron.cumulMatrix_bernstein_recurrence`,
  `JacobiPerron.one_le_cumulMatrix_zero_last`, `JacobiPerron.cumulMatrix_zero_last_pos`,
  `JacobiPerron.swapTwoMatrix_mul_cumulMatrix_mul_swapTwoMatrix`
- `JacobiPerron.floorDigits`, `JacobiPerron.IsStepActive`, `JacobiPerron.jpStep`,
  `JacobiPerron.jpRem`, `JacobiPerron.jpDigits`, `JacobiPerron.jpScale`,
  `JacobiPerron.IsTerminating`, `JacobiPerron.IsNonTerminating`,
  `JacobiPerron.one_le_jpDigits_succ_last`, `JacobiPerron.jpDigits_succ_le_last`,
  `JacobiPerron.cumulMatrix_mulVec_jpRem`, `JacobiPerron.jpScale_smul_cumulMatrix_mulVec_jpRem`
- `JacobiPerron.val_unimodularCumul_partialMatrixTransposeGL`,
  `JacobiPerron.transpose_val_unimodularCumul_partialMatrixTransposeGL`,
  `JacobiPerron.isDimensionGroup_jacobiPerron`, `JacobiPerron.isOrderUnit_jacobiPerron`,
  `JacobiPerron.mem_unimodularDualConeInter_jacobiPerron_iff`,
  `JacobiPerron.cons_one_mem_unimodularDualConeInter`
- `JacobiPerron.cumulMatrix_const_one_dim_two_zero_one`,
  `JacobiPerron.cumulMatrix_const_one_dim_two_one_one`, `JacobiPerron.jpStep_goldenRatio`,
  `JacobiPerron.isNonTerminating_goldenRatio`, `JacobiPerron.isStepActive_three_halves`,
  `JacobiPerron.isTerminating_three_halves`, `JacobiPerron.partialMatrix_three_mul_ne_comm`

Cites Following O. Perron (*Math. Ann.* 64,
1907) and L. Bernstein (*The Jacobi–Perron Algorithm — Its Theory and Application*, LNM 207,
1971), Chapters 1–2.
-/

public section

namespace JacobiPerron

/-! ### Partial-Quotient Companion Matrices -/

section PartialMatrixSemiring

variable {R : Type*} [Semiring R]

/-- The `(m + 2) × (m + 2)` Jacobi–Perron partial-quotient companion matrix `B(b)` for
`b : Fin (m + 1) → R`, with lower shift block `(0; I_{m+1})` and last column `(1, b)ᵀ`. -/
def partialMatrix {m : ℕ} (b : Fin (m + 1) → R) : Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
  Matrix.of fun i j ↦
    if j = Fin.last (m + 1) then Fin.cons (α := fun _ ↦ R) 1 b i
    else if i.val = j.val + 1 then 1 else 0

/-- Defining entry formula for `JacobiPerron.partialMatrix`. -/
theorem partialMatrix_def {m : ℕ} (b : Fin (m + 1) → R) :
    partialMatrix b = Matrix.of fun i j ↦
      if j = Fin.last (m + 1) then Fin.cons (α := fun _ ↦ R) 1 b i
      else if i.val = j.val + 1 then 1 else 0 := by rfl

@[simp, grind =] theorem partialMatrix_last {m : ℕ} (b : Fin (m + 1) → R) (i : Fin (m + 2)) :
    partialMatrix b i (Fin.last (m + 1)) = Fin.cons (α := fun _ ↦ R) 1 b i := by
  simp [partialMatrix]

@[simp, grind =] theorem partialMatrix_castSucc {m : ℕ} (b : Fin (m + 1) → R) (i : Fin (m + 2))
    (j : Fin (m + 1)) : partialMatrix b i j.castSucc = if j.succ = i then 1 else 0 := by
  have hne : j.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last j
  have hiff : i.val = j.val + 1 ↔ j.succ = i := by simp [Fin.ext_iff, eq_comm]
  simp [partialMatrix, hne, hiff]

/-- Semiring homomorphisms commute entrywise with `JacobiPerron.partialMatrix`. -/
theorem partialMatrix_map {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) {m : ℕ} (b : Fin (m + 1) → R) : (partialMatrix b).map f = partialMatrix (f ∘ b) := by
  ext i j
  refine Fin.lastCases ?_ (fun j' ↦ by by_cases hi : j'.succ = i <;> simp [hi]) j
  refine Fin.cases (by simp) (fun i' ↦ by simp) i

@[simp, grind =] theorem partialMatrix_mulVec_zero {m : ℕ} (b : Fin (m + 1) → R)
    (v : Fin (m + 2) → R) : (partialMatrix b).mulVec v 0 = v (Fin.last (m + 1)) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

@[simp, grind =] theorem partialMatrix_mulVec_succ {m : ℕ} (b : Fin (m + 1) → R)
    (v : Fin (m + 2) → R) (i : Fin (m + 1)) :
    (partialMatrix b).mulVec v i.succ = v i.castSucc + b i * v (Fin.last (m + 1)) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

/-- The `2 × 2` coordinate-swap matrix `[[0, 1], [1, 0]]` over a semiring `R`. -/
def swapTwoMatrix : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Defining entry formula for `JacobiPerron.swapTwoMatrix`. -/
theorem swapTwoMatrix_def :
    (swapTwoMatrix : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of fun i j ↦ if i = j then 0 else 1 := by rfl

@[simp, grind =] theorem swapTwoMatrix_zero_zero :
    (swapTwoMatrix : Matrix (Fin 2) (Fin 2) R) 0 0 = 0 := by rfl

@[simp, grind =] theorem swapTwoMatrix_zero_one :
    (swapTwoMatrix : Matrix (Fin 2) (Fin 2) R) 0 1 = 1 := by rfl

@[simp, grind =] theorem swapTwoMatrix_one_zero :
    (swapTwoMatrix : Matrix (Fin 2) (Fin 2) R) 1 0 = 1 := by rfl

@[simp, grind =] theorem swapTwoMatrix_one_one :
    (swapTwoMatrix : Matrix (Fin 2) (Fin 2) R) 1 1 = 0 := by rfl

@[simp] theorem swapTwoMatrix_mul_self :
    (swapTwoMatrix : Matrix (Fin 2) (Fin 2) R) * swapTwoMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- In dimension `2` (`m = 0`), `partialMatrix b` has the classical form `[[0, 1], [1, b 0]]`. -/
theorem partialMatrix_dim_two (b : Fin 1 → R) :
    partialMatrix b = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => b 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [partialMatrix]

/-- Conjugating the `m = 0` companion matrix `partialMatrix b` by `swapTwoMatrix` recovers
`GenContFract.simpStepMatrix (b 0)`. -/
theorem swapTwoMatrix_mul_partialMatrix_mul_swapTwoMatrix (b : Fin 1 → R) :
    swapTwoMatrix * partialMatrix b * swapTwoMatrix = GenContFract.simpStepMatrix (b 0) := by
  ext i j; rw [partialMatrix_dim_two]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end PartialMatrixSemiring

section PartialMatrixOrdered

variable {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- When every digit `b i` is nonnegative, every entry of `partialMatrix b` is nonnegative. -/
theorem partialMatrix_nonneg {m : ℕ} {b : Fin (m + 1) → R} (hb : ∀ i, 0 ≤ b i) :
    ∀ i j, 0 ≤ partialMatrix b i j := fun i j ↦ by
  refine Fin.lastCases ?_ (fun j' ↦ by by_cases hi : j'.succ = i <;> simp [hi]) j
  exact Fin.cases (by simp) (fun i' ↦ by simpa using hb i') i

end PartialMatrixOrdered

section PartialMatrixRing

variable {R : Type*} [Ring R]

/-- Explicit inverse `B(b)⁻¹` of `JacobiPerron.partialMatrix b` over any ring `R`: its first
`m + 1` rows are `(-b, I_{m+1})` and its last row is `(1, 0, …, 0)`. -/
def partialInvMatrix {m : ℕ} (b : Fin (m + 1) → R) : Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
  Matrix.of fun i j ↦
    Fin.lastCases (if j = 0 then 1 else 0)
      (fun i' ↦ Fin.cases (-b i') (fun j' ↦ if i' = j' then 1 else 0) j) i

/-- Defining entry formula for `JacobiPerron.partialInvMatrix`. -/
theorem partialInvMatrix_def {m : ℕ} (b : Fin (m + 1) → R) :
    partialInvMatrix b = Matrix.of fun i j ↦
      Fin.lastCases (if j = 0 then 1 else 0)
        (fun i' ↦ Fin.cases (-b i') (fun j' ↦ if i' = j' then 1 else 0) j) i := by rfl

@[simp, grind =] theorem partialInvMatrix_last {m : ℕ} (b : Fin (m + 1) → R) (j : Fin (m + 2)) :
    partialInvMatrix b (Fin.last (m + 1)) j = if j = 0 then 1 else 0 := by simp [partialInvMatrix]

@[simp, grind =] theorem partialInvMatrix_castSucc_zero {m : ℕ} (b : Fin (m + 1) → R)
    (i : Fin (m + 1)) : partialInvMatrix b i.castSucc 0 = -b i := by simp [partialInvMatrix]

@[simp, grind =] theorem partialInvMatrix_castSucc_succ {m : ℕ} (b : Fin (m + 1) → R)
    (i j : Fin (m + 1)) :
    partialInvMatrix b i.castSucc j.succ = if i = j then 1 else 0 := by simp [partialInvMatrix]

@[simp] theorem partialMatrix_mul_partialInvMatrix {m : ℕ} (b : Fin (m + 1) → R) :
    partialMatrix b * partialInvMatrix b = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · exact Fin.cases (by simp) (fun j' ↦ by simp [eq_comm, Fin.succ_ne_zero]) j
  · exact Fin.cases (by simp [Fin.succ_ne_zero]) (fun j' ↦ by simp [Matrix.one_apply, eq_comm]) j

@[simp] theorem partialInvMatrix_mul_partialMatrix {m : ℕ} (b : Fin (m + 1) → R) :
    partialInvMatrix b * partialMatrix b = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · exact Fin.lastCases (by simp) (fun j' ↦ by simp [(Fin.castSucc_ne_last j').symm]) j
  · exact Fin.lastCases (by simp [Fin.castSucc_ne_last]) (fun j' ↦ by simp [Matrix.one_apply]) j

/-- Bundled unimodular companion matrix `B(b) ∈ GL (Fin (m + 2)) R` over any ring `R`. -/
def partialMatrixGL {m : ℕ} (b : Fin (m + 1) → R) :
    Matrix.GeneralLinearGroup (Fin (m + 2)) R where
  val := partialMatrix b
  inv := partialInvMatrix b
  val_inv := partialMatrix_mul_partialInvMatrix b
  inv_val := partialInvMatrix_mul_partialMatrix b

@[simp, grind =] theorem partialMatrixGL_val {m : ℕ} (b : Fin (m + 1) → R) :
    (partialMatrixGL b).val = partialMatrix b := by rfl

@[simp, grind =] theorem partialMatrixGL_inv_val {m : ℕ} (b : Fin (m + 1) → R) :
    ((partialMatrixGL b)⁻¹).val = partialInvMatrix b := by rfl

end PartialMatrixRing

section PartialMatrixCommRing

variable {R : Type*} [CommRing R]

/-- Bundled transposed companion matrix `B(b)ᵀ ∈ GL (Fin (m + 2)) R` over a commutative ring `R`,
matching the transition-matrix convention of `Order.unimodularCumul`. -/
def partialMatrixTransposeGL {m : ℕ} (b : Fin (m + 1) → R) :
    Matrix.GeneralLinearGroup (Fin (m + 2)) R where
  val := (partialMatrix b).transpose
  inv := (partialInvMatrix b).transpose
  val_inv := by
    rw [← Matrix.transpose_mul, partialInvMatrix_mul_partialMatrix, Matrix.transpose_one]
  inv_val := by
    rw [← Matrix.transpose_mul, partialMatrix_mul_partialInvMatrix, Matrix.transpose_one]

@[simp, grind =] theorem partialMatrixTransposeGL_val {m : ℕ} (b : Fin (m + 1) → R) :
    (partialMatrixTransposeGL b).val = (partialMatrix b).transpose := by rfl

@[grind =] theorem partialMatrixTransposeGL_inv_val {m : ℕ} (b : Fin (m + 1) → R) :
    ((partialMatrixTransposeGL b)⁻¹).val = (partialInvMatrix b).transpose := by rfl

/-- Determinant formula `det (partialMatrix b) = (-1) ^ (m + 1)` over any commutative ring `R`. -/
@[simp] theorem det_partialMatrix {m : ℕ} (b : Fin (m + 1) → R) :
    (partialMatrix b).det = (-1 : R) ^ (m + 1) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_castSucc]
  have hzero :
      ∑ j : Fin (m + 1), (-1 : R) ^ (j.castSucc : ℕ) * partialMatrix b 0 j.castSucc *
          ((partialMatrix b).submatrix Fin.succ j.castSucc.succAbove).det = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp
  have hsub : (partialMatrix b).submatrix Fin.succ (Fin.last (m + 1)).succAbove = 1 := by
    ext i j; simp [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.one_apply, eq_comm]
  rw [hzero, zero_add, hsub, Matrix.det_one]; simp

/-- Over any commutative ring `R`, `partialMatrix b` is unimodular. -/
theorem isUnit_det_partialMatrix {m : ℕ} (b : Fin (m + 1) → R) : IsUnit (partialMatrix b).det := by
  rw [det_partialMatrix]; exact isUnit_one.neg.pow (m + 1)

end PartialMatrixCommRing

/-! ### Cumulative Product Matrices, Bernstein Recurrence, and Denominator Growth -/

section CumulMatrixSemiring

variable {R : Type*} [Semiring R]

/-- The `k`-th Jacobi–Perron cumulative product matrix `P_k(B) = B(0) · B(1) ⋯ B(k - 1)` over
a semiring `R`. -/
def cumulMatrix {m : ℕ} (B : ℕ → Fin (m + 1) → R) :
    ℕ → Matrix (Fin (m + 2)) (Fin (m + 2)) R
  | 0 => 1
  | k + 1 => cumulMatrix B k * partialMatrix (B k)

/-- Recursive defining equation for `JacobiPerron.cumulMatrix`. -/
theorem cumulMatrix_def {m : ℕ} (B : ℕ → Fin (m + 1) → R) (k : ℕ) :
    cumulMatrix B k =
      match k with | 0 => 1 | n + 1 => cumulMatrix B n * partialMatrix (B n) := by cases k <;> rfl

@[simp, grind =] theorem cumulMatrix_zero {m : ℕ} (B : ℕ → Fin (m + 1) → R) :
    cumulMatrix B 0 = 1 := by rfl

@[simp, grind =] theorem cumulMatrix_succ {m : ℕ} (B : ℕ → Fin (m + 1) → R) (k : ℕ) :
    cumulMatrix B (k + 1) = cumulMatrix B k * partialMatrix (B k) := by rfl

@[simp] theorem cumulMatrix_const {m : ℕ} (b : Fin (m + 1) → R) (k : ℕ) :
    cumulMatrix (fun _ ↦ b) k = partialMatrix b ^ k := by
  induction k with | zero => rfl | succ k ih => rw [cumulMatrix_succ, ih, pow_succ]

/-- Semiring homomorphisms commute with `JacobiPerron.cumulMatrix`. -/
theorem cumulMatrix_map {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) {m : ℕ} (B : ℕ → Fin (m + 1) → R) (k : ℕ) :
    (cumulMatrix B k).map f = cumulMatrix (fun j ↦ f ∘ B j) k := by
  induction k with
  | zero => rw [cumulMatrix_zero, cumulMatrix_zero]; exact Matrix.map_one f (map_zero f) (map_one f)
  | succ k ih =>
    have hmul : (cumulMatrix B k * partialMatrix (B k)).map f =
        (cumulMatrix B k).map f * (partialMatrix (B k)).map f := by
      ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
    rw [cumulMatrix_succ, cumulMatrix_succ, hmul, ih, partialMatrix_map]

/-- Additive cocycle identity `P_{k + n}(B) = P_k(B) * P_n(B(k + ·))`. -/
theorem cumulMatrix_add {m : ℕ} (B : ℕ → Fin (m + 1) → R) (k n : ℕ) :
    cumulMatrix B (k + n) = cumulMatrix B k * cumulMatrix (fun j ↦ B (k + j)) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, cumulMatrix_succ, ih, cumulMatrix_succ, Matrix.mul_assoc]

@[simp, grind =] theorem cumulMatrix_succ_castSucc {m : ℕ} (B : ℕ → Fin (m + 1) → R) (k : ℕ)
    (i : Fin (m + 2)) (j : Fin (m + 1)) :
    cumulMatrix B (k + 1) i j.castSucc = cumulMatrix B k i j.succ := by
  simp [cumulMatrix_succ, Matrix.mul_apply]

/-- Last-column recurrence for `cumulMatrix B (k + 1)`. -/
theorem cumulMatrix_succ_last {m : ℕ} (B : ℕ → Fin (m + 1) → R) (k : ℕ) (i : Fin (m + 2)) :
    cumulMatrix B (k + 1) i (Fin.last (m + 1)) =
      cumulMatrix B k i 0 + ∑ j : Fin (m + 1), cumulMatrix B k i j.succ * B k j := by
  rw [cumulMatrix_succ, Matrix.mul_apply, Fin.sum_univ_succ]; simp

/-- Column-index shift identity: entry `(i, j)` of `P_k` equals entry `(i, 0)` of `P_{k + j}`. -/
theorem cumulMatrix_col_eq_add_zero {m : ℕ} (B : ℕ → Fin (m + 1) → R) (k : ℕ)
    (i j : Fin (m + 2)) : cumulMatrix B k i j = cumulMatrix B (k + j.val) i 0 := by
  rcases j with ⟨r, hr⟩
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    have hr' : r < m + 1 := Nat.lt_of_succ_lt_succ hr
    have hshift :
        cumulMatrix B (k + 1) i ⟨r, Nat.lt_succ_of_lt hr'⟩ = cumulMatrix B k i ⟨r + 1, hr⟩ :=
      cumulMatrix_succ_castSucc B k i ⟨r, hr'⟩
    rw [← hshift, ih (k + 1) (Nat.lt_succ_of_lt hr'), Nat.add_right_comm, Nat.add_assoc]

/-- Bernstein's `(m + 2)`-term recurrence for `A_i^(k) = cumulMatrix B k i 0`. -/
theorem cumulMatrix_bernstein_recurrence {m : ℕ} (B : ℕ → Fin (m + 1) → R) (k : ℕ)
    (i : Fin (m + 2)) :
    cumulMatrix B (k + (m + 2)) i 0 =
      cumulMatrix B k i 0 +
        ∑ j : Fin (m + 1), cumulMatrix B (k + (j.val + 1)) i 0 * B k j := by
  have hlhs : cumulMatrix B (k + (m + 2)) i 0 = cumulMatrix B (k + 1) i (Fin.last (m + 1)) := by
    rw [cumulMatrix_col_eq_add_zero B (k + 1) i (Fin.last (m + 1)), Fin.val_last]; congr 1; omega
  rw [hlhs, cumulMatrix_succ_last]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [cumulMatrix_col_eq_add_zero B k i j.succ]; rfl

@[simp] theorem cumulMatrix_one_zero_last {m : ℕ} (B : ℕ → Fin (m + 1) → R) :
    cumulMatrix B 1 0 (Fin.last (m + 1)) = 1 := by simp

/-- In dimension `2` (`m = 0`), conjugating `cumulMatrix B k` by `swapTwoMatrix` yields
`GenContFract.continuantMatrix` of the first `k` digits. -/
theorem swapTwoMatrix_mul_cumulMatrix_mul_swapTwoMatrix (B : ℕ → Fin 1 → R) (k : ℕ) :
    swapTwoMatrix * cumulMatrix B k * swapTwoMatrix =
      GenContFract.continuantMatrix (List.ofFn fun j : Fin k ↦ B j 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, GenContFract.continuantMatrix_append,
      GenContFract.continuantMatrix_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih, ← swapTwoMatrix_mul_partialMatrix_mul_swapTwoMatrix (B k), cumulMatrix_succ]
    calc swapTwoMatrix * (cumulMatrix B k * partialMatrix (B k)) * swapTwoMatrix
        = swapTwoMatrix * cumulMatrix B k * (swapTwoMatrix * swapTwoMatrix) *
            partialMatrix (B k) * swapTwoMatrix := by
          rw [swapTwoMatrix_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = swapTwoMatrix * cumulMatrix B k * swapTwoMatrix *
            (swapTwoMatrix * partialMatrix (B k) * swapTwoMatrix) := by
          simp only [Matrix.mul_assoc]

end CumulMatrixSemiring

section CumulMatrixRing

variable {R : Type*} [Ring R]

/-- Bundled cumulative product `P_k(B) ∈ GL (Fin (m + 2)) R` over any ring `R`. -/
def cumulMatrixGL {m : ℕ} (B : ℕ → Fin (m + 1) → R) :
    ℕ → Matrix.GeneralLinearGroup (Fin (m + 2)) R
  | 0 => 1
  | k + 1 => cumulMatrixGL B k * partialMatrixGL (B k)

@[simp, grind =] theorem cumulMatrixGL_zero {m : ℕ} (B : ℕ → Fin (m + 1) → R) :
    cumulMatrixGL B 0 = 1 := by rfl

@[simp, grind =] theorem cumulMatrixGL_succ {m : ℕ} (B : ℕ → Fin (m + 1) → R) (k : ℕ) :
    cumulMatrixGL B (k + 1) = cumulMatrixGL B k * partialMatrixGL (B k) := by rfl

@[simp, grind =] theorem cumulMatrixGL_val {m : ℕ} (B : ℕ → Fin (m + 1) → R) (k : ℕ) :
    (cumulMatrixGL B k).val = cumulMatrix B k := by
  induction k with | zero => rfl | succ k ih => simp [ih]

end CumulMatrixRing

section CumulMatrixCommRing

variable {R : Type*} [CommRing R]

/-- Determinant formula `det (cumulMatrix B k) = ((-1) ^ (m + 1)) ^ k` over a commutative ring `R`.
-/
@[simp] theorem det_cumulMatrix {m : ℕ} (B : ℕ → Fin (m + 1) → R) (k : ℕ) :
    (cumulMatrix B k).det = ((-1 : R) ^ (m + 1)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [cumulMatrix_succ, Matrix.det_mul, ih, det_partialMatrix, ← pow_succ]

end CumulMatrixCommRing

section CumulMatrixOrdered

variable {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- When all digits `B k j` are nonnegative, every entry of `cumulMatrix B k` is nonnegative. -/
theorem cumulMatrix_nonneg {m : ℕ} {B : ℕ → Fin (m + 1) → R} (hB : ∀ k j, 0 ≤ B k j) (k : ℕ) :
    ∀ i j, 0 ≤ cumulMatrix B k i j := by
  induction k with
  | zero => intro i j; by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    intro i j; rw [cumulMatrix_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (ih i r) (partialMatrix_nonneg (hB k) r j)

/-- For nonnegative digits with `1 ≤ B k (Fin.last m)`, the denominator entry `(0, last)` is
nondecreasing from stage `k` to stage `k + 1`. -/
theorem cumulMatrix_zero_last_le_succ {m : ℕ} {B : ℕ → Fin (m + 1) → R}
    (hB : ∀ k j, 0 ≤ B k j) {k : ℕ} (hlast : 1 ≤ B k (Fin.last m)) :
    cumulMatrix B k 0 (Fin.last (m + 1)) ≤ cumulMatrix B (k + 1) 0 (Fin.last (m + 1)) := by
  rw [cumulMatrix_succ_last]
  have hmul : cumulMatrix B k 0 (Fin.last (m + 1)) ≤
      cumulMatrix B k 0 (Fin.last m).succ * B k (Fin.last m) := by
    rw [Fin.succ_last]
    simpa using mul_le_mul_of_nonneg_left hlast (cumulMatrix_nonneg hB k 0 (Fin.last (m + 1)))
  have hterm : cumulMatrix B k 0 (Fin.last m).succ * B k (Fin.last m) ≤
      ∑ j : Fin (m + 1), cumulMatrix B k 0 j.succ * B k j :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (cumulMatrix_nonneg hB k 0 j.succ) (hB k j))
      (Finset.mem_univ (Fin.last m))
  exact (hmul.trans hterm).trans (le_add_of_nonneg_left (cumulMatrix_nonneg hB k 0 0))

/-- For admissible nonnegative digit sequences (`1 ≤ B k (Fin.last m)` for all `k ≥ 1`), the
denominator entry `(0, last)` of `cumulMatrix B k` is at least `1` for every `k ≥ 1`. -/
theorem one_le_cumulMatrix_zero_last {m : ℕ} {B : ℕ → Fin (m + 1) → R}
    (hB : ∀ k j, 0 ≤ B k j) (hlast : ∀ k, 1 ≤ k → 1 ≤ B k (Fin.last m)) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ cumulMatrix B k 0 (Fin.last (m + 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction n with
  | zero => simp
  | succ n ih => exact ih.trans (cumulMatrix_zero_last_le_succ hB (hlast (n + 1) (Nat.succ_pos n)))

/-- Over a strictly ordered semiring, the denominator entry `(0, last)` of `cumulMatrix B k` is
strictly positive for every `k ≥ 1` under `1 ≤ B k (Fin.last m)`. -/
theorem cumulMatrix_zero_last_pos {R' : Type*} [Semiring R'] [PartialOrder R']
    [IsStrictOrderedRing R'] {m : ℕ} {B : ℕ → Fin (m + 1) → R'} (hB : ∀ k j, 0 ≤ B k j)
    (hlast : ∀ k, 1 ≤ k → 1 ≤ B k (Fin.last m)) {k : ℕ} (hk : 1 ≤ k) :
    0 < cumulMatrix B k 0 (Fin.last (m + 1)) :=
  zero_lt_one.trans_le (one_le_cumulMatrix_zero_last hB hlast hk)

end CumulMatrixOrdered

/-! ### Jacobi–Perron Floor Algorithm on `Fin (m + 1) → ℝ` -/

section FloorAlgorithm

/-- Coordinatewise integer floor digit vector `i ↦ ⌊v i⌋` of `v : Fin (m + 1) → ℝ`. -/
noncomputable def floorDigits {m : ℕ} (v : Fin (m + 1) → ℝ) : Fin (m + 1) → ℤ := fun i ↦ ⌊v i⌋

/-- Defining formula for `JacobiPerron.floorDigits`. -/
theorem floorDigits_def {m : ℕ} (v : Fin (m + 1) → ℝ) : floorDigits v = fun i ↦ ⌊v i⌋ := by rfl

@[simp, grind =] theorem floorDigits_apply {m : ℕ} (v : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    floorDigits v i = ⌊v i⌋ := by rfl

/-- Nonnegative real vectors have nonnegative integer floor digits. -/
theorem floorDigits_nonneg {m : ℕ} {v : Fin (m + 1) → ℝ} (hv : ∀ i, 0 ≤ v i) (i : Fin (m + 1)) :
    0 ≤ floorDigits v i := Int.floor_nonneg.mpr (hv i)

/-- A vector `v : Fin (m + 1) → ℝ` is step-active when `Int.fract (v 0) ≠ 0`. -/
def IsStepActive {m : ℕ} (v : Fin (m + 1) → ℝ) : Prop := Int.fract (v 0) ≠ 0

@[simp, grind =] theorem isStepActive_iff {m : ℕ} {v : Fin (m + 1) → ℝ} :
    IsStepActive v ↔ Int.fract (v 0) ≠ 0 := Iff.rfl

/-- `IsStepActive v` is equivalent to `0 < Int.fract (v 0)`. -/
theorem isStepActive_iff_fract_pos {m : ℕ} {v : Fin (m + 1) → ℝ} :
    IsStepActive v ↔ 0 < Int.fract (v 0) :=
  ⟨fun h ↦ lt_of_le_of_ne (Int.fract_nonneg (v 0)) h.symm, fun h ↦ h.ne'⟩

theorem not_isStepActive_zero {m : ℕ} : ¬ IsStepActive (0 : Fin (m + 1) → ℝ) := by
  simp [IsStepActive]

/-- One step of the Jacobi–Perron floor algorithm on `Fin (m + 1) → ℝ`, guarded by
`Int.fract (v 0) = 0` so termination maps cleanly to `0` without unguarded division. -/
noncomputable def jpStep {m : ℕ} (v : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  if Int.fract (v 0) = 0 then 0
  else Fin.snoc (fun i : Fin m ↦ Int.fract (v i.succ) / Int.fract (v 0)) (1 / Int.fract (v 0))

/-- Defining formula for `JacobiPerron.jpStep`. -/
theorem jpStep_def {m : ℕ} (v : Fin (m + 1) → ℝ) :
    jpStep v =
      if Int.fract (v 0) = 0 then 0
      else Fin.snoc (fun i : Fin m ↦ Int.fract (v i.succ) / Int.fract (v 0))
        (1 / Int.fract (v 0)) := by rfl

@[grind =] theorem jpStep_of_not_active {m : ℕ} {v : Fin (m + 1) → ℝ}
    (hv : ¬ IsStepActive v) : jpStep v = 0 := by simp [jpStep, not_not.mp hv]

@[grind =] theorem jpStep_zero {m : ℕ} : jpStep (0 : Fin (m + 1) → ℝ) = 0 :=
  jpStep_of_not_active not_isStepActive_zero

@[grind =] theorem jpStep_castSucc {m : ℕ} {v : Fin (m + 1) → ℝ} (hv : IsStepActive v)
    (i : Fin m) : jpStep v i.castSucc = Int.fract (v i.succ) / Int.fract (v 0) := by
  simp [jpStep, isStepActive_iff.mp hv]

@[grind =] theorem jpStep_last {m : ℕ} {v : Fin (m + 1) → ℝ} (hv : IsStepActive v) :
    jpStep v (Fin.last m) = 1 / Int.fract (v 0) := by simp [jpStep, isStepActive_iff.mp hv]

/-- Every coordinate of `jpStep v` is nonnegative for arbitrary `v : Fin (m + 1) → ℝ`. -/
theorem jpStep_nonneg {m : ℕ} (v : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : 0 ≤ jpStep v i := by
  by_cases hv : IsStepActive v
  · have hpos : 0 < Int.fract (v 0) := isStepActive_iff_fract_pos.mp hv
    refine Fin.lastCases (by rw [jpStep_last hv]; positivity)
      (fun i' ↦ by rw [jpStep_castSucc hv]; exact div_nonneg (Int.fract_nonneg _) hpos.le) i
  · simp [jpStep_of_not_active hv]

/-- For every step-active vector `v`, the last coordinate of `jpStep v` strictly exceeds `1`. -/
theorem one_lt_jpStep_last {m : ℕ} {v : Fin (m + 1) → ℝ} (hv : IsStepActive v) :
    1 < jpStep v (Fin.last m) := by
  rw [jpStep_last hv]; exact one_lt_one_div (isStepActive_iff_fract_pos.mp hv) (Int.fract_lt_one _)

/-- For every step-active `v`, every non-last coordinate of `jpStep v` is strictly smaller than the
last coordinate. -/
theorem jpStep_castSucc_lt_last {m : ℕ} {v : Fin (m + 1) → ℝ} (hv : IsStepActive v) (i : Fin m) :
    jpStep v i.castSucc < jpStep v (Fin.last m) := by
  rw [jpStep_castSucc hv, jpStep_last hv]
  exact div_lt_div_of_pos_right (Int.fract_lt_one (v i.succ)) (isStepActive_iff_fract_pos.mp hv)

/-- Perron's last-digit lower bound: for any step-active `v`,
`1 ≤ floorDigits (jpStep v) (Fin.last m)`. -/
theorem one_le_floorDigits_jpStep_last {m : ℕ} {v : Fin (m + 1) → ℝ} (hv : IsStepActive v) :
    1 ≤ floorDigits (jpStep v) (Fin.last m) := by
  rw [floorDigits_apply, Int.le_floor]; exact_mod_cast (one_lt_jpStep_last hv).le

/-- Perron's digit dominance inequality: for any step-active `v`, every floor digit of `jpStep v`
is bounded above by the last floor digit. -/
theorem floorDigits_jpStep_le_last {m : ℕ} {v : Fin (m + 1) → ℝ} (hv : IsStepActive v)
    (i : Fin (m + 1)) : floorDigits (jpStep v) i ≤ floorDigits (jpStep v) (Fin.last m) :=
  Fin.lastCases le_rfl (fun i' ↦ Int.floor_mono (jpStep_castSucc_lt_last hv i').le) i

/-- One-step projective identity: for any step-active `v : Fin (m + 1) → ℝ`,
`B(⌊v⌋) · (1, jpStep v) = (Int.fract (v 0))⁻¹ • (1, v)`. -/
theorem partialMatrix_mulVec_jpStep {m : ℕ} {v : Fin (m + 1) → ℝ} (hv : IsStepActive v) :
    ((partialMatrix (floorDigits v)).map (Int.cast : ℤ → ℝ)).mulVec (Fin.cons 1 (jpStep v)) =
      (Int.fract (v 0))⁻¹ • Fin.cons 1 v := by
  have hne : Int.fract (v 0) ≠ 0 := isStepActive_iff.mp hv
  rw [show (partialMatrix (floorDigits v)).map (Int.cast : ℤ → ℝ) =
      partialMatrix ((Int.cast : ℤ → ℝ) ∘ floorDigits v) from
    partialMatrix_map (Int.castRingHom ℝ) (floorDigits v)]
  ext i
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · rw [partialMatrix_mulVec_zero, ← Fin.succ_last, Fin.cons_succ, jpStep_last hv,
      Pi.smul_apply, Fin.cons_zero, smul_eq_mul, mul_one, one_div]
  · rw [partialMatrix_mulVec_succ, ← Fin.succ_last, Fin.cons_succ, jpStep_last hv,
      Pi.smul_apply, Fin.cons_succ, smul_eq_mul]
    refine Fin.cases ?_ (fun j ↦ ?_) i'
    · rw [Fin.castSucc_zero, Fin.cons_zero]
      simp only [Function.comp_apply, floorDigits_apply]
      have hdecomp : (⌊v 0⌋ : ℝ) + Int.fract (v 0) = v 0 := Int.floor_add_fract (v 0)
      field_simp [hne]; linarith
    · rw [Fin.castSucc_succ, Fin.cons_succ, jpStep_castSucc hv j]
      simp only [Function.comp_apply, floorDigits_apply]
      have hdecomp : (⌊v j.succ⌋ : ℝ) + Int.fract (v j.succ) = v j.succ :=
        Int.floor_add_fract (v j.succ)
      field_simp [hne]; linarith

/-- Scaled one-step projective identity `Int.fract (v 0) • B(⌊v⌋) · (1, jpStep v) = (1, v)`. -/
theorem fract_smul_partialMatrix_mulVec_jpStep {m : ℕ} {v : Fin (m + 1) → ℝ}
    (hv : IsStepActive v) :
    Int.fract (v 0) •
      ((partialMatrix (floorDigits v)).map (Int.cast : ℤ → ℝ)).mulVec (Fin.cons 1 (jpStep v)) =
      Fin.cons 1 v := by
  rw [partialMatrix_mulVec_jpStep hv, smul_smul, mul_inv_cancel₀ (isStepActive_iff.mp hv), one_smul]

/-- The `k`-th remainder vector of the Jacobi–Perron floor algorithm starting at `v`. -/
noncomputable def jpRem {m : ℕ} (v : Fin (m + 1) → ℝ) : ℕ → Fin (m + 1) → ℝ
  | 0 => v
  | k + 1 => jpStep (jpRem v k)

/-- Recursive defining equation for `JacobiPerron.jpRem`. -/
theorem jpRem_def {m : ℕ} (v : Fin (m + 1) → ℝ) (k : ℕ) :
    jpRem v k = match k with | 0 => v | n + 1 => jpStep (jpRem v n) := by cases k <;> rfl

@[simp, grind =] theorem jpRem_zero {m : ℕ} (v : Fin (m + 1) → ℝ) : jpRem v 0 = v := by rfl

@[simp, grind =] theorem jpRem_succ {m : ℕ} (v : Fin (m + 1) → ℝ) (k : ℕ) :
    jpRem v (k + 1) = jpStep (jpRem v k) := by rfl

/-- Every positive-step remainder `jpRem v (k + 1)` is entrywise nonnegative. -/
theorem jpRem_succ_nonneg {m : ℕ} (v : Fin (m + 1) → ℝ) (k : ℕ) (i : Fin (m + 1)) :
    0 ≤ jpRem v (k + 1) i := jpStep_nonneg (jpRem v k) i

/-- Once `jpRem v k` is not step-active, all strictly later remainders vanish. -/
theorem jpRem_eq_zero_of_not_active {m : ℕ} {v : Fin (m + 1) → ℝ} {k : ℕ}
    (hk : ¬ IsStepActive (jpRem v k)) : ∀ {n : ℕ}, k < n → jpRem v n = 0 := by
  intro n hkn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hkn
  induction d with
  | zero => exact jpStep_of_not_active hk
  | succ d ih =>
    rw [show k + (d + 1) + 1 = (k + d + 1) + 1 by omega, jpRem_succ, ih (by omega), jpStep_zero]

/-- Step-activity propagates backward along a Jacobi–Perron orbit. -/
theorem isStepActive_jpRem_of_le {m : ℕ} {v : Fin (m + 1) → ℝ} {j k : ℕ}
    (hk : IsStepActive (jpRem v k)) (hjk : j ≤ k) : IsStepActive (jpRem v j) := by
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact hk
  · by_contra hj; rw [jpRem_eq_zero_of_not_active hj hlt] at hk; exact not_isStepActive_zero hk

/-- The `k`-th integer floor digit vector `⌊jpRem v k⌋` of the Jacobi–Perron algorithm. -/
noncomputable def jpDigits {m : ℕ} (v : Fin (m + 1) → ℝ) (k : ℕ) : Fin (m + 1) → ℤ :=
  floorDigits (jpRem v k)

/-- Defining formula for `JacobiPerron.jpDigits`. -/
theorem jpDigits_def {m : ℕ} (v : Fin (m + 1) → ℝ) (k : ℕ) :
    jpDigits v k = floorDigits (jpRem v k) := by rfl

@[simp, grind =] theorem jpDigits_apply {m : ℕ} (v : Fin (m + 1) → ℝ) (k : ℕ) (i : Fin (m + 1)) :
    jpDigits v k i = ⌊jpRem v k i⌋ := by rfl

/-- All digits from stage `1` onward are nonnegative. -/
theorem jpDigits_succ_nonneg {m : ℕ} (v : Fin (m + 1) → ℝ) (k : ℕ) (i : Fin (m + 1)) :
    0 ≤ jpDigits v (k + 1) i := floorDigits_nonneg (jpRem_succ_nonneg v k) i

/-- For a nonnegative vector `v`, all floor digits `jpDigits v k i` are nonnegative. -/
theorem jpDigits_nonneg {m : ℕ} {v : Fin (m + 1) → ℝ} (hv : ∀ i, 0 ≤ v i) (k : ℕ)
    (i : Fin (m + 1)) : 0 ≤ jpDigits v k i := by
  cases k with
  | zero => exact floorDigits_nonneg hv i
  | succ k => exact jpDigits_succ_nonneg v k i

/-- Perron's last-digit lower bound along an orbit: whenever `jpRem v k` is step-active,
`1 ≤ jpDigits v (k + 1) (Fin.last m)`. -/
theorem one_le_jpDigits_succ_last {m : ℕ} {v : Fin (m + 1) → ℝ} {k : ℕ}
    (hk : IsStepActive (jpRem v k)) : 1 ≤ jpDigits v (k + 1) (Fin.last m) :=
  one_le_floorDigits_jpStep_last hk

/-- Perron's digit dominance inequality along an orbit: whenever `jpRem v k` is step-active, every
digit at stage `k + 1` is bounded by the last digit. -/
theorem jpDigits_succ_le_last {m : ℕ} {v : Fin (m + 1) → ℝ} {k : ℕ}
    (hk : IsStepActive (jpRem v k)) (i : Fin (m + 1)) :
    jpDigits v (k + 1) i ≤ jpDigits v (k + 1) (Fin.last m) := floorDigits_jpStep_le_last hk i

/-- Cumulative projective scale factor `∏_{j < k} Int.fract (jpRem v j 0)`. -/
noncomputable def jpScale {m : ℕ} (v : Fin (m + 1) → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, Int.fract (jpRem v j 0)

/-- Defining product formula for `JacobiPerron.jpScale`. -/
theorem jpScale_def {m : ℕ} (v : Fin (m + 1) → ℝ) (k : ℕ) :
    jpScale v k = ∏ j ∈ Finset.range k, Int.fract (jpRem v j 0) := by rfl

@[simp, grind =] theorem jpScale_zero {m : ℕ} (v : Fin (m + 1) → ℝ) : jpScale v 0 = 1 := by
  simp [jpScale]

@[simp, grind =] theorem jpScale_succ {m : ℕ} (v : Fin (m + 1) → ℝ) (k : ℕ) :
    jpScale v (k + 1) = jpScale v k * Int.fract (jpRem v k 0) := by
  simp [jpScale, Finset.prod_range_succ]

/-- Whenever the orbit is step-active at all stages `j < k`, `jpScale v k` is strictly positive. -/
theorem jpScale_pos {m : ℕ} {v : Fin (m + 1) → ℝ} {k : ℕ}
    (hv : ∀ j < k, IsStepActive (jpRem v j)) : 0 < jpScale v k :=
  Finset.prod_pos fun j hj ↦ isStepActive_iff_fract_pos.mp (hv j (Finset.mem_range.mp hj))

/-- The Jacobi–Perron floor algorithm on `v` terminates if some stage fails to be step-active. -/
def IsTerminating {m : ℕ} (v : Fin (m + 1) → ℝ) : Prop := ∃ k : ℕ, ¬ IsStepActive (jpRem v k)

/-- The Jacobi–Perron floor algorithm on `v` is non-terminating if every stage is step-active. -/
def IsNonTerminating {m : ℕ} (v : Fin (m + 1) → ℝ) : Prop := ∀ k : ℕ, IsStepActive (jpRem v k)

@[simp, grind =] theorem isTerminating_iff {m : ℕ} {v : Fin (m + 1) → ℝ} :
    IsTerminating v ↔ ∃ k : ℕ, ¬ IsStepActive (jpRem v k) := Iff.rfl

@[simp, grind =] theorem isNonTerminating_iff {m : ℕ} {v : Fin (m + 1) → ℝ} :
    IsNonTerminating v ↔ ∀ k : ℕ, IsStepActive (jpRem v k) := Iff.rfl

/-- `IsNonTerminating v` is the negation of `IsTerminating v`. -/
theorem isNonTerminating_iff_not_isTerminating {m : ℕ} {v : Fin (m + 1) → ℝ} :
    IsNonTerminating v ↔ ¬ IsTerminating v := by simp [IsNonTerminating, IsTerminating]

/-- Fundamental projective identity: if the Jacobi–Perron algorithm on `v` is step-active at all
stages `j < k`, then `P_k(jpDigits v) · (1, jpRem v k) = (jpScale v k)⁻¹ • (1, v)`. -/
theorem cumulMatrix_mulVec_jpRem {m : ℕ} {v : Fin (m + 1) → ℝ} {k : ℕ}
    (hv : ∀ j < k, IsStepActive (jpRem v j)) :
    ((cumulMatrix (jpDigits v) k).map (Int.cast : ℤ → ℝ)).mulVec (Fin.cons 1 (jpRem v k)) =
      (jpScale v k)⁻¹ • Fin.cons 1 v := by
  induction k with
  | zero =>
    rw [cumulMatrix_zero, jpRem_zero, jpScale_zero, inv_one, one_smul,
      Matrix.map_one (Int.cast : ℤ → ℝ) Int.cast_zero Int.cast_one, Matrix.one_mulVec]
  | succ k ih =>
    have hmul :
        (cumulMatrix (jpDigits v) k * partialMatrix (jpDigits v k)).map (Int.cast : ℤ → ℝ) =
          (cumulMatrix (jpDigits v) k).map Int.cast * (partialMatrix (jpDigits v k)).map Int.cast :=
      Matrix.map_mul (f := Int.castRingHom ℝ)
    rw [cumulMatrix_succ, hmul, ← Matrix.mulVec_mulVec, jpRem_succ, jpDigits_def,
      partialMatrix_mulVec_jpStep (hv k (Nat.lt_succ_self k)), Matrix.mulVec_smul,
      ih fun j hj ↦ hv j (Nat.lt_succ_of_lt hj), smul_smul, jpScale_succ, mul_inv_rev]

/-- Scaled fundamental projective identity:
`jpScale v k • P_k(jpDigits v) · (1, jpRem v k) = (1, v)`. -/
theorem jpScale_smul_cumulMatrix_mulVec_jpRem {m : ℕ} {v : Fin (m + 1) → ℝ} {k : ℕ}
    (hv : ∀ j < k, IsStepActive (jpRem v j)) :
    jpScale v k •
      ((cumulMatrix (jpDigits v) k).map (Int.cast : ℤ → ℝ)).mulVec (Fin.cons 1 (jpRem v k)) =
      Fin.cons 1 v := by
  rw [cumulMatrix_mulVec_jpRem hv, smul_smul, mul_inv_cancel₀ (jpScale_pos hv).ne', one_smul]

/-- For a nonnegative vector `v` active through stage `k - 1`, the denominator entry `(0, last)` of
`cumulMatrix (jpDigits v) k` is at least `1` for every `k ≥ 1`. -/
theorem one_le_cumulMatrix_jpDigits_zero_last {m : ℕ} {v : Fin (m + 1) → ℝ}
    (hv_nn : ∀ i, 0 ≤ v i) {k : ℕ} (hk : 1 ≤ k)
    (hv_act : ∀ j < k - 1, IsStepActive (jpRem v j)) :
    1 ≤ cumulMatrix (jpDigits v) k 0 (Fin.last (m + 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction n with
  | zero => simp
  | succ n ih =>
    exact (ih fun j hj ↦ hv_act j (by omega)).trans
      (cumulMatrix_zero_last_le_succ (jpDigits_nonneg hv_nn)
        (one_le_jpDigits_succ_last (hv_act n (by omega))))

end FloorAlgorithm

/-! ### Bridge to Simplicial Dimension Groups and Dual-Cone Intersections -/

section SimplicialBridge

/-- Nonnegativity of `k ↦ partialMatrixTransposeGL (B k)` when every digit `B k i : ℤ` is
nonnegative. -/
theorem partialMatrixTransposeGL_nonneg {m : ℕ} {B : ℕ → Fin (m + 1) → ℤ}
    (hB : ∀ k i, 0 ≤ B k i) :
    ∀ k i j, 0 ≤ (partialMatrixTransposeGL (B k)).val i j := fun k i j ↦
  partialMatrix_nonneg (hB k) j i

/-- `Order.unimodularCumul` of the transposed companion matrices `B(k)ᵀ` equals
`(cumulMatrix B k)ᵀ`. -/
theorem val_unimodularCumul_partialMatrixTransposeGL {m : ℕ} (B : ℕ → Fin (m + 1) → ℤ) (k : ℕ) :
    (Order.unimodularCumul (fun j ↦ partialMatrixTransposeGL (B j)) k).val =
      (cumulMatrix B k).transpose := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Order.unimodularCumul_succ, Units.val_mul, ih, partialMatrixTransposeGL_val,
      cumulMatrix_succ, Matrix.transpose_mul]

/-- Transposing `Order.unimodularCumul (partialMatrixTransposeGL ∘ B) k` recovers
`cumulMatrix B k`. -/
@[simp] theorem transpose_val_unimodularCumul_partialMatrixTransposeGL {m : ℕ}
    (B : ℕ → Fin (m + 1) → ℤ) (k : ℕ) :
    (Order.unimodularCumul (fun j ↦ partialMatrixTransposeGL (B j)) k).val.transpose =
      cumulMatrix B k := by
  rw [val_unimodularCumul_partialMatrixTransposeGL, Matrix.transpose_transpose]

/-- Transposing the inverse of `Order.unimodularCumul (partialMatrixTransposeGL ∘ B) k` recovers
`(cumulMatrixGL B k)⁻¹`. -/
theorem transpose_inv_val_unimodularCumul_partialMatrixTransposeGL {m : ℕ}
    (B : ℕ → Fin (m + 1) → ℤ) (k : ℕ) :
    ((Order.unimodularCumul (fun j ↦ partialMatrixTransposeGL (B j)) k)⁻¹).val.transpose =
      ((cumulMatrixGL B k)⁻¹).val := by
  set C := Order.unimodularCumul (fun j ↦ partialMatrixTransposeGL (B j)) k
  have hmul : (C⁻¹).val.transpose * cumulMatrix B k = 1 := by
    rw [← transpose_val_unimodularCumul_partialMatrixTransposeGL B k]
    change (C⁻¹).val.transpose * C.val.transpose = 1
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  calc (C⁻¹).val.transpose
      = (C⁻¹).val.transpose * ((cumulMatrixGL B k).val * ((cumulMatrixGL B k)⁻¹).val) := by
        rw [Units.mul_inv, Matrix.mul_one]
    _ = ((C⁻¹).val.transpose * cumulMatrix B k) * ((cumulMatrixGL B k)⁻¹).val := by
        rw [cumulMatrixGL_val, Matrix.mul_assoc]
    _ = ((cumulMatrixGL B k)⁻¹).val := by rw [hmul, Matrix.one_mul]

/-- Every nonnegative integer digit sequence `B : ℕ → Fin (m + 1) → ℤ` induces a dimension group
on `ℤ^{m+2}` via `Order.unimodularUnionCone`. -/
theorem isDimensionGroup_jacobiPerron {m : ℕ} (B : ℕ → Fin (m + 1) → ℤ) (hB : ∀ k i, 0 ≤ B k i) :
    Order.IsDimensionGroup
      (Order.WithCone (Order.unimodularUnionCone (fun k ↦ partialMatrixTransposeGL (B k))
        (partialMatrixTransposeGL_nonneg hB))) :=
  Order.isDimensionGroup_withCone_unimodularUnionCone _ (partialMatrixTransposeGL_nonneg hB)

/-- Every strictly positive integer vector `u₀ ∈ ℤ_{>0}^{m+2}` is an order unit in the
Jacobi–Perron unimodular dimension group. -/
theorem isOrderUnit_jacobiPerron {m : ℕ} (B : ℕ → Fin (m + 1) → ℤ) (hB : ∀ k i, 0 ≤ B k i)
    {u₀ : Fin (m + 2) → ℤ} (hu₀ : ∀ i, 1 ≤ u₀ i) :
    Order.IsOrderUnit
      (Order.WithCone.toCone
        (Order.unimodularUnionCone (fun k ↦ partialMatrixTransposeGL (B k))
          (partialMatrixTransposeGL_nonneg hB))
        u₀) :=
  Order.isOrderUnit_unimodularUnionCone _ (partialMatrixTransposeGL_nonneg hB) hu₀

/-- Cone-intersection characterization: `w ∈ Order.unimodularDualConeInter` iff
`w ∈ P_k(B)(ℝ_{≥ 0}^{m+2})` for every `k : ℕ`. -/
theorem mem_unimodularDualConeInter_jacobiPerron_iff {m : ℕ} (B : ℕ → Fin (m + 1) → ℤ)
    {w : Fin (m + 2) → ℝ} :
    w ∈ Order.unimodularDualConeInter (fun k ↦ partialMatrixTransposeGL (B k)) ↔
      ∀ k : ℕ, ∃ q : Fin (m + 2) → ℝ,
        (∀ i, 0 ≤ q i) ∧ ((cumulMatrix B k).map (Int.cast : ℤ → ℝ)).mulVec q = w := by
  rw [Order.unimodularDualConeInter_def, Set.mem_iInter]
  refine forall_congr' fun k ↦ ?_
  rw [transpose_val_unimodularCumul_partialMatrixTransposeGL]; simp [Set.mem_image]

/-- Coordinatewise inverse characterization of `Order.unimodularDualConeInter` via
`(cumulMatrixGL B k)⁻¹`. -/
theorem mem_unimodularDualConeInter_jacobiPerron_inv_iff {m : ℕ} (B : ℕ → Fin (m + 1) → ℤ)
    {w : Fin (m + 2) → ℝ} :
    w ∈ Order.unimodularDualConeInter (fun k ↦ partialMatrixTransposeGL (B k)) ↔
      ∀ (k : ℕ) (i : Fin (m + 2)),
        0 ≤ (((cumulMatrixGL B k)⁻¹).val.map (Int.cast : ℤ → ℝ)).mulVec w i := by
  rw [Order.mem_unimodularDualConeInter_iff]
  refine forall_congr' fun k ↦ forall_congr' fun i ↦ ?_
  rw [transpose_inv_val_unimodularCumul_partialMatrixTransposeGL]

/-- Every nonnegative vector `v : Fin (m + 1) → ℝ` with a non-terminating Jacobi–Perron floor
orbit satisfies `(1, v) ∈ Order.unimodularDualConeInter (partialMatrixTransposeGL ∘ jpDigits v)`.
-/
theorem cons_one_mem_unimodularDualConeInter {m : ℕ} {v : Fin (m + 1) → ℝ}
    (hv_nn : ∀ i, 0 ≤ v i) (hv : IsNonTerminating v) :
    Fin.cons 1 v ∈
      Order.unimodularDualConeInter (fun k ↦ partialMatrixTransposeGL (jpDigits v k)) := by
  rw [mem_unimodularDualConeInter_jacobiPerron_iff]
  intro k
  have hact : ∀ j < k, IsStepActive (jpRem v j) := fun j _ ↦ hv j
  refine ⟨jpScale v k • Fin.cons 1 (jpRem v k), fun i ↦ ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul]
    refine mul_nonneg (jpScale_pos hact).le (Fin.cases zero_le_one (fun i' ↦ ?_) i)
    cases k with | zero => exact hv_nn i' | succ k => exact jpRem_succ_nonneg v k i'
  · rw [Matrix.mulVec_smul, jpScale_smul_cumulMatrix_mulVec_jpRem hact]

end SimplicialBridge

/-! ### Domain-Authentic `[Nontrivial]` Witnesses -/

section Witnesses

/-- In dimension `2`, the `(1, 1)` numerator entry of the `k`-th all-ones cumulative matrix is
`Nat.fib (k + 1)`. -/
theorem cumulMatrix_const_one_dim_two_one_one (k : ℕ) :
    cumulMatrix (fun _ (_ : Fin 1) ↦ (1 : ℕ)) k 1 1 = Nat.fib (k + 1) := by
  have h00 := congrFun (congrFun
    (swapTwoMatrix_mul_cumulMatrix_mul_swapTwoMatrix (fun _ (_ : Fin 1) ↦ (1 : ℕ)) k) 0) 0
  have hrep : (List.ofFn fun _ : Fin k ↦ (1 : ℕ)) = List.replicate k 1 := by simp [List.ofFn_const]
  rw [hrep, GenContFract.continuantMatrix_zero_zero, GenContFract.continuant_replicate_one] at h00
  simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00

/-- In dimension `2`, the `(0, 1)` denominator entry of the `k`-th all-ones cumulative matrix is
`Nat.fib k`. -/
theorem cumulMatrix_const_one_dim_two_zero_one (k : ℕ) :
    cumulMatrix (fun _ (_ : Fin 1) ↦ (1 : ℕ)) k 0 1 = Nat.fib k := by
  cases k with
  | zero => simp
  | succ k =>
    have h10 := congrFun (congrFun
      (swapTwoMatrix_mul_cumulMatrix_mul_swapTwoMatrix (fun _ (_ : Fin 1) ↦ (1 : ℕ)) (k + 1)) 1) 0
    have hrep : (List.ofFn fun _ : Fin (k + 1) ↦ (1 : ℕ)) = 1 :: List.replicate k 1 := by
      simp [List.ofFn_const]
    rw [hrep, GenContFract.continuantMatrix_one_zero, GenContFract.continuant_replicate_one] at h10
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h10

private lemma goldenRatio_floor_fract :
    ⌊(1 + Real.sqrt 5) / 2⌋ = 1 ∧
      Int.fract ((1 + Real.sqrt 5) / 2) = (Real.sqrt 5 - 1) / 2 ∧
      0 < (Real.sqrt 5 - 1) / 2 := by
  have h2lt : (2 : ℝ) < Real.sqrt 5 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt3 : Real.sqrt 5 < 3 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hfl : ⌊(1 + Real.sqrt 5) / 2⌋ = 1 := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  refine ⟨hfl, ?_, by linarith⟩; rw [Int.fract, hfl]; norm_num; ring

/-- The golden ratio `φ = (1 + √5) / 2` is a fixed point of `jpStep` in dimension `2`. -/
theorem jpStep_goldenRatio :
    jpStep ![(1 + Real.sqrt 5) / 2] = ![(1 + Real.sqrt 5) / 2] := by
  obtain ⟨_, hfract, hpos⟩ := goldenRatio_floor_fract
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hact : IsStepActive ![(1 + Real.sqrt 5) / 2] := by
    rw [isStepActive_iff, Matrix.cons_val_zero, hfract]; exact hpos.ne'
  ext i; fin_cases i
  change jpStep ![(1 + Real.sqrt 5) / 2] (Fin.last 0) = (1 + Real.sqrt 5) / 2
  rw [jpStep_last hact, Matrix.cons_val_zero, hfract, one_div_div,
    div_eq_div_iff (by linarith : Real.sqrt 5 - 1 ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  linear_combination -hsq

/-- Positive `[Nontrivial]` witness: `![(1 + √5) / 2]` has a non-terminating floor orbit. -/
theorem isNonTerminating_goldenRatio : IsNonTerminating ![(1 + Real.sqrt 5) / 2] := by
  obtain ⟨_, hfract, hpos⟩ := goldenRatio_floor_fract
  have hrem : ∀ k : ℕ, jpRem ![(1 + Real.sqrt 5) / 2] k = ![(1 + Real.sqrt 5) / 2] := fun k ↦ by
    induction k with | zero => rfl | succ k ih => rw [jpRem_succ, ih, jpStep_goldenRatio]
  intro k; rw [hrem k, isStepActive_iff, Matrix.cons_val_zero, hfract]; exact hpos.ne'

/-- Positive `[Nontrivial]` witness for `IsStepActive`: `![(3 / 2 : ℝ)]` is active at step `0`. -/
theorem isStepActive_three_halves : IsStepActive ![(3 / 2 : ℝ)] := by
  rw [isStepActive_iff, Matrix.cons_val_zero]
  have hfl : ⌊(3 / 2 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [Int.fract, hfl]; norm_num

/-- Negative `[Nontrivial]` witness for `IsNonTerminating`: `![(3 / 2 : ℝ)]` terminates at step
`1` after one active step. -/
theorem isTerminating_three_halves : IsTerminating ![(3 / 2 : ℝ)] := by
  refine ⟨1, ?_⟩
  have hfl : ⌊(3 / 2 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfr : Int.fract (3 / 2 : ℝ) = 1 / 2 := by rw [Int.fract, hfl]; norm_num
  have hstep : jpRem ![(3 / 2 : ℝ)] 1 = ![(2 : ℝ)] := by
    ext i; fin_cases i
    change jpStep ![(3 / 2 : ℝ)] (Fin.last 0) = 2
    rw [jpStep_last isStepActive_three_halves, Matrix.cons_val_zero, hfr]; norm_num
  rw [hstep, isStepActive_iff, Matrix.cons_val_zero]; norm_num

/-- Concrete `3 × 3` (`m = 1`) witness over `ℤ`: two companion matrices have determinant `1` and do
not commute. -/
theorem partialMatrix_three_mul_ne_comm :
    (partialMatrix ![(1 : ℤ), 2]).det = 1 ∧
      (partialMatrix ![(1 : ℤ), 2] * partialMatrix ![(0 : ℤ), 1]).det = 1 ∧
      partialMatrix ![(1 : ℤ), 2] * partialMatrix ![(0 : ℤ), 1] ≠
        partialMatrix ![(0 : ℤ), 1] * partialMatrix ![(1 : ℤ), 2] := by
  refine ⟨by simp, by simp [Matrix.det_mul], fun h ↦ ?_⟩
  have h12 := congrFun (congrFun h 1) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, partialMatrix] at h12

end Witnesses

end JacobiPerron
