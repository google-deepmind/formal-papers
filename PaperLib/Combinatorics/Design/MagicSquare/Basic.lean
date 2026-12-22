module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.LinearAlgebra.Matrix.Antitranspose

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Magic Squares: Semimagic, Magic, and Shifted Normal Magic Squares

Foundational algebraic and combinatorial theory of semimagic squares, magic squares, and shifted
(and normal) magic squares on `Matrix (Fin n) (Fin n) R`:

- **Antidiagonal trace (`PaperLib.Matrix.antiDiagTrace`)**: sum of entries along
  `∑ i : Fin n, A i i.rev`, bundled as `PaperLib.Matrix.antiDiagTraceAddMonoidHom` and
  `PaperLib.Matrix.antiDiagTraceLinearMap`, with linearity, `Matrix.map`, transpose, and
  antitranspose identities (`PaperLib.Matrix.trace_antitranspose`,
  `PaperLib.Matrix.antiDiagTrace_transpose`, `PaperLib.Matrix.antiDiagTrace_antitranspose`).
- **Semimagic and magic squares (`PaperLib.Matrix.IsSemimagicSquareWith`,
  `PaperLib.Matrix.IsMagicSquareWith`)**: constant row/column sums and constant `Matrix.trace` /
  `PaperLib.Matrix.antiDiagTrace` over additive commutative monoids; closure under `+`, `•`, `-`,
  additive homomorphisms, constant shifts, transpose, and antitranspose; uniqueness of the constant
  for `1 ≤ n`; and `3 • A 1 1 = c` on `Fin 3` over cancellative additive commutative monoids.
- **Magic constants (`PaperLib.Matrix.shiftedMagicConstant`, `PaperLib.Matrix.magicConstant`)**:
  unrestricted `n * (n ^ 2 - 1) / 2 + n * aMin` for all `n aMin : ℕ` (agreeing for `1 ≤ aMin` with
  `M(n, aMin) = n * (n ^ 2 + 1) / 2 + n * (aMin - 1)`), `PaperLib.Matrix.two_dvd_mul_sq_sub_one`,
  `PaperLib.Matrix.two_dvd_mul_sq_add_one`, `PaperLib.Matrix.two_mul_shiftedMagicConstant`,
  `PaperLib.Matrix.sum_Ico_eq_mul_shiftedMagicConstant`, and
  `PaperLib.Matrix.sum_Icc_eq_mul_magicConstant`.
- **Consecutive, shifted, and normal magic squares (`PaperLib.Matrix.IsConsecutiveMagicSquare`,
  `PaperLib.Matrix.IsShiftedMagicSquare`, `PaperLib.Matrix.IsNormalMagicSquare`)**: magic squares
  on `ℕ` bijecting onto `Set.Ico aMin (aMin + n ^ 2)` (unrestricted `aMin : ℕ`) or
  `Set.Icc aMin (aMin + n ^ 2 - 1)` (`1 ≤ aMin`), characterizations via injectivity and bounds
  (`PaperLib.Matrix.isConsecutiveMagicSquare_iff_injective_mem_Ico`,
  `PaperLib.Matrix.isShiftedMagicSquare_iff_injective_mem_Icc`,
  `PaperLib.Matrix.isShiftedMagicSquare_iff_injective_bounds_attained`), dihedral symmetries, affine
  entry shifting/unshifting (`PaperLib.Matrix.IsConsecutiveMagicSquare.map_add_right`,
  `PaperLib.Matrix.IsConsecutiveMagicSquare.map_sub_right`,
  `PaperLib.Matrix.IsNormalMagicSquare.shift`, `PaperLib.Matrix.IsShiftedMagicSquare.unshift`),
  nonexistence at order `2`, and order-`3` witnesses (`PaperLib.Matrix.loShuMatrix`,
  `PaperLib.Matrix.swappedLoShuMatrix`,
  `PaperLib.Matrix.exists_isNormalMagicSquare_and_not_finThree`).

## Main definitions

- `PaperLib.Matrix.antiDiagTrace`, `PaperLib.Matrix.antiDiagTraceAddMonoidHom`,
  `PaperLib.Matrix.antiDiagTraceLinearMap`
- `PaperLib.Matrix.IsSemimagicSquareWith`, `PaperLib.Matrix.IsMagicSquareWith`
- `PaperLib.Matrix.shiftedMagicConstant`, `PaperLib.Matrix.magicConstant`
- `PaperLib.Matrix.IsConsecutiveMagicSquare`, `PaperLib.Matrix.IsShiftedMagicSquare`,
  `PaperLib.Matrix.IsNormalMagicSquare`
- `PaperLib.Matrix.loShuMatrix`, `PaperLib.Matrix.swappedLoShuMatrix`

## Main results

- `PaperLib.Matrix.two_dvd_mul_sq_sub_one`, `PaperLib.Matrix.two_dvd_mul_sq_add_one`,
  `PaperLib.Matrix.two_mul_shiftedMagicConstant`, `PaperLib.Matrix.two_mul_magicConstant`,
  `PaperLib.Matrix.sum_Ico_eq_mul_shiftedMagicConstant`,
  `PaperLib.Matrix.sum_Icc_eq_mul_magicConstant`
- `PaperLib.Matrix.isConsecutiveMagicSquare_iff_isShiftedMagicSquare`,
  `PaperLib.Matrix.isConsecutiveMagicSquare_iff_injective_mem_Ico`,
  `PaperLib.Matrix.isShiftedMagicSquare_iff_injective_mem_Icc`,
  `PaperLib.Matrix.isShiftedMagicSquare_iff_injective_bounds_attained`
- `PaperLib.Matrix.IsConsecutiveMagicSquare.map_add_right`,
  `PaperLib.Matrix.IsConsecutiveMagicSquare.map_sub_right`,
  `PaperLib.Matrix.IsNormalMagicSquare.shift`, `PaperLib.Matrix.IsShiftedMagicSquare.unshift`
- `PaperLib.Matrix.not_isConsecutiveMagicSquare_fin_two`,
  `PaperLib.Matrix.not_isShiftedMagicSquare_fin_two`,
  `PaperLib.Matrix.not_isNormalMagicSquare_fin_two`
- `PaperLib.Matrix.isNormalMagicSquare_loShuMatrix`,
  `PaperLib.Matrix.exists_isNormalMagicSquare_and_not_finThree`,
  `PaperLib.Matrix.exists_isConsecutiveMagicSquare_fin_three`

## References

- R. P. Stanley, *Linear homogeneous Diophantine equations and magic labelings of graphs*,
  Duke Math. J. 40 (1973), 607–632, `doi:10.1215/s0012-7094-73-04054-4`.
- R. P. Stanley, *Combinatorics and Commutative Algebra*, 2nd ed., Birkhäuser, 1996,
  `doi:10.1007/b139094`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`.
- P. Diaconis and A. Gamburd, *Random matrices, magic squares and matching polynomials*,
  Electron. J. Combin. 11 (2004), no. 2, #R2, `doi:10.37236/1859`.
- M. Beck and S. Robins, *Computing the Continuous Discretely*, 2nd ed., Springer, 2015,
  `doi:10.1007/978-1-4939-2969-6`.
* João Vitor Pamplona, Maria Eduarda Pinheiro, Luiz-Rafael Santos, *Constructing Magic Squares:
  an integer constraint satisfaction problem and a fast approach*, arXiv:2504.20017 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Antidiagonal trace and dihedral matrix reflections -/

section AntiDiagTrace

variable {n : ℕ} {ι α R S : Type*}

section AddCommMonoid

variable [AddCommMonoid R]

/-- The antidiagonal trace of a square matrix indexed by `Fin n`: `∑ i : Fin n, A i i.rev`. -/
def antiDiagTrace (A : Matrix (Fin n) (Fin n) R) : R := ∑ i : Fin n, A i i.rev

/-- Definitional unfolding of `PaperLib.Matrix.antiDiagTrace`. -/
theorem antiDiagTrace_def (A : Matrix (Fin n) (Fin n) R) :
    antiDiagTrace A = ∑ i : Fin n, A i i.rev := by rfl

@[simp, grind =] theorem antiDiagTrace_zero : antiDiagTrace (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  simp [antiDiagTrace]

@[simp, grind =] theorem antiDiagTrace_fin_zero (A : Matrix (Fin 0) (Fin 0) R) :
    antiDiagTrace A = 0 := by simp [antiDiagTrace]

@[simp, grind =] theorem antiDiagTrace_fin_one (A : Matrix (Fin 1) (Fin 1) R) :
    antiDiagTrace A = A 0 0 := by simp [antiDiagTrace]

/-- Explicit expansion of `PaperLib.Matrix.antiDiagTrace` for a `2 × 2` matrix. -/
theorem antiDiagTrace_fin_two (A : Matrix (Fin 2) (Fin 2) R) :
    antiDiagTrace A = A 0 1 + A 1 0 := by rw [antiDiagTrace_def, Fin.sum_univ_two]; rfl

/-- Explicit expansion of `PaperLib.Matrix.antiDiagTrace` for a `3 × 3` matrix. -/
theorem antiDiagTrace_fin_three (A : Matrix (Fin 3) (Fin 3) R) :
    antiDiagTrace A = A 0 2 + A 1 1 + A 2 0 := by rw [antiDiagTrace_def, Fin.sum_univ_three]; rfl

@[simp, grind =] theorem antiDiagTrace_add (A B : Matrix (Fin n) (Fin n) R) :
    antiDiagTrace (A + B) = antiDiagTrace A + antiDiagTrace B := Finset.sum_add_distrib

@[simp, grind =] theorem antiDiagTrace_smul [DistribSMul α R] (r : α)
    (A : Matrix (Fin n) (Fin n) R) : antiDiagTrace (r • A) = r • antiDiagTrace A :=
  Finset.smul_sum.symm

variable (n α R)

/-- `PaperLib.Matrix.antiDiagTrace` bundled as an `AddMonoidHom`. -/
@[expose, simps]
def antiDiagTraceAddMonoidHom : Matrix (Fin n) (Fin n) R →+ R where
  toFun := antiDiagTrace
  map_zero' := antiDiagTrace_zero
  map_add' := antiDiagTrace_add

/-- `PaperLib.Matrix.antiDiagTrace` bundled as a `LinearMap`. -/
@[expose, simps]
def antiDiagTraceLinearMap [Semiring α] [Module α R] : Matrix (Fin n) (Fin n) R →ₗ[α] R where
  toFun := antiDiagTrace
  map_add' := antiDiagTrace_add
  map_smul' := antiDiagTrace_smul

variable {n α R}

@[simp, grind =] theorem antiDiagTrace_sum (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) R) :
    antiDiagTrace (∑ a ∈ s, f a) = ∑ a ∈ s, antiDiagTrace (f a) :=
  map_sum (antiDiagTraceAddMonoidHom n R) f s

@[simp, grind =] theorem antiDiagTrace_transpose (A : Matrix (Fin n) (Fin n) R) :
    antiDiagTrace Aᵀ = antiDiagTrace A := by
  simp only [antiDiagTrace, transpose_apply]
  exact (Finset.sum_congr rfl fun i _ ↦ by simp).trans
    (Equiv.sum_comp Fin.revPerm (fun i ↦ A i i.rev))

@[simp, grind =] theorem antiDiagTrace_antitranspose (A : Matrix (Fin n) (Fin n) R) :
    antiDiagTrace A.antitranspose = antiDiagTrace A := by simp [antiDiagTrace]

/-- The main diagonal trace is invariant under `Matrix.antitranspose`. -/
@[simp, grind =] theorem trace_antitranspose (A : Matrix (Fin n) (Fin n) R) :
    A.antitranspose.trace = A.trace := by
  simp only [trace, diag_apply, antitranspose_apply]
  exact (Finset.sum_congr rfl fun i _ ↦ by simp).trans
    (Equiv.sum_comp Fin.revPerm (fun i ↦ A i i))

@[simp] theorem antiDiagTrace_const (c : R) :
    antiDiagTrace (of (fun (_ _ : Fin n) ↦ c)) = n • c := by simp [antiDiagTrace]

@[simp, grind =] theorem antiDiagTrace_map (A : Matrix (Fin n) (Fin n) α) (f : α → R) :
    antiDiagTrace (A.map f) = ∑ i : Fin n, f (A i i.rev) := by rfl

/-- An additive monoid homomorphism commutes with `PaperLib.Matrix.antiDiagTrace`. -/
theorem map_antiDiagTrace [AddCommMonoid S] {F : Type*} [FunLike F R S] [AddMonoidHomClass F R S]
    (f : F) (A : Matrix (Fin n) (Fin n) R) : f (antiDiagTrace A) = antiDiagTrace (A.map f) :=
  map_sum f (fun i ↦ A i i.rev) Finset.univ

end AddCommMonoid

section AddCommGroup

variable [AddCommGroup R]

@[simp, grind =] theorem antiDiagTrace_neg (A : Matrix (Fin n) (Fin n) R) :
    antiDiagTrace (-A) = -(antiDiagTrace A) :=
  Finset.sum_neg_distrib ..

@[simp, grind =] theorem antiDiagTrace_sub (A B : Matrix (Fin n) (Fin n) R) :
    antiDiagTrace (A - B) = antiDiagTrace A - antiDiagTrace B :=
  Finset.sum_sub_distrib ..

end AddCommGroup

end AntiDiagTrace

/-! ### Semimagic squares over additive commutative monoids and groups -/

section Semimagic

variable {α R S : Type*} {n : ℕ}

section AddCommMonoid

variable [AddCommMonoid R]

/-- A square matrix `A` indexed by `Fin n` is **semimagic** with constant `c` if every row sum and
every column sum of `A` equals `c`. -/
def IsSemimagicSquareWith (A : Matrix (Fin n) (Fin n) R) (c : R) : Prop :=
  (∀ i : Fin n, ∑ j : Fin n, A i j = c) ∧ (∀ j : Fin n, ∑ i : Fin n, A i j = c)

/-- Definitional unfolding of `PaperLib.Matrix.IsSemimagicSquareWith`. -/
theorem isSemimagicSquareWith_def (A : Matrix (Fin n) (Fin n) R) (c : R) :
    IsSemimagicSquareWith A c =
      ((∀ i : Fin n, ∑ j : Fin n, A i j = c) ∧ (∀ j : Fin n, ∑ i : Fin n, A i j = c)) := by rfl

@[grind =] theorem isSemimagicSquareWith_iff (A : Matrix (Fin n) (Fin n) R) (c : R) :
    IsSemimagicSquareWith A c ↔
      (∀ i : Fin n, ∑ j : Fin n, A i j = c) ∧ (∀ j : Fin n, ∑ i : Fin n, A i j = c) := Iff.rfl

/-- Row-sum projection for a semimagic square. -/
theorem IsSemimagicSquareWith.row_sum {A : Matrix (Fin n) (Fin n) R} {c : R}
    (h : IsSemimagicSquareWith A c) (i : Fin n) : ∑ j : Fin n, A i j = c := h.1 i

/-- Column-sum projection for a semimagic square. -/
theorem IsSemimagicSquareWith.col_sum {A : Matrix (Fin n) (Fin n) R} {c : R}
    (h : IsSemimagicSquareWith A c) (j : Fin n) : ∑ i : Fin n, A i j = c := h.2 j

/-- The sum of all entries of an `n × n` semimagic square with constant `c` equals `n • c`. -/
theorem IsSemimagicSquareWith.sum_univ_eq {A : Matrix (Fin n) (Fin n) R} {c : R}
    (h : IsSemimagicSquareWith A c) : ∑ i : Fin n, ∑ j : Fin n, A i j = n • c := by
  simp [h.row_sum]

/-- Product-indexed sum of all entries of an `n × n` semimagic square with constant `c`. -/
theorem IsSemimagicSquareWith.sum_prod_eq {A : Matrix (Fin n) (Fin n) R} {c : R}
    (h : IsSemimagicSquareWith A c) : ∑ p : Fin n × Fin n, A p.1 p.2 = n • c := by
  rw [Fintype.sum_prod_type, h.sum_univ_eq]

/-- For `1 ≤ n`, the semimagic constant of a matrix is unique. -/
theorem IsSemimagicSquareWith.eq_of_one_le {A : Matrix (Fin n) (Fin n) R} {c₁ c₂ : R}
    (h₁ : IsSemimagicSquareWith A c₁) (h₂ : IsSemimagicSquareWith A c₂) (hn : 1 ≤ n) :
    c₁ = c₂ := by rw [← h₁.row_sum ⟨0, hn⟩, h₂.row_sum ⟨0, hn⟩]

/-- Transposition preserves `PaperLib.Matrix.IsSemimagicSquareWith`. -/
theorem IsSemimagicSquareWith.transpose {A : Matrix (Fin n) (Fin n) R} {c : R}
    (h : IsSemimagicSquareWith A c) : IsSemimagicSquareWith Aᵀ c := ⟨h.2, h.1⟩

/-- Equivalence of `PaperLib.Matrix.IsSemimagicSquareWith` under transposition. -/
theorem isSemimagicSquareWith_transpose_iff (A : Matrix (Fin n) (Fin n) R) (c : R) :
    IsSemimagicSquareWith Aᵀ c ↔ IsSemimagicSquareWith A c :=
  ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

/-- Arbitrary row and column permutations preserve `PaperLib.Matrix.IsSemimagicSquareWith`. -/
theorem IsSemimagicSquareWith.submatrix_perm {A : Matrix (Fin n) (Fin n) R} {c : R}
    (h : IsSemimagicSquareWith A c) (σ τ : Equiv.Perm (Fin n)) :
    IsSemimagicSquareWith (A.submatrix σ τ) c := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa [submatrix_apply] using (Equiv.sum_comp τ (fun j ↦ A (σ i) j)).trans (h.row_sum (σ i))
  · simpa [submatrix_apply] using (Equiv.sum_comp σ (fun i ↦ A i (τ j))).trans (h.col_sum (τ j))

/-- Antitransposition preserves `PaperLib.Matrix.IsSemimagicSquareWith`. -/
theorem IsSemimagicSquareWith.antitranspose {A : Matrix (Fin n) (Fin n) R} {c : R}
    (h : IsSemimagicSquareWith A c) : IsSemimagicSquareWith A.antitranspose c := by
  have heq : A.antitranspose = Aᵀ.submatrix Fin.revPerm Fin.revPerm := by ext i j; simp
  rw [heq]; exact h.transpose.submatrix_perm Fin.revPerm Fin.revPerm

/-- Equivalence of `PaperLib.Matrix.IsSemimagicSquareWith` under antitransposition. -/
theorem isSemimagicSquareWith_antitranspose_iff (A : Matrix (Fin n) (Fin n) R) (c : R) :
    IsSemimagicSquareWith A.antitranspose c ↔ IsSemimagicSquareWith A c :=
  ⟨fun h ↦ by simpa using h.antitranspose, fun h ↦ h.antitranspose⟩

/-- The zero matrix is semimagic with constant `0`. -/
theorem isSemimagicSquareWith_zero : IsSemimagicSquareWith (0 : Matrix (Fin n) (Fin n) R) 0 := by
  simp [isSemimagicSquareWith_iff]

/-- The constant matrix with entry `c` is semimagic with constant `n • c`. -/
theorem isSemimagicSquareWith_const (c : R) :
    IsSemimagicSquareWith (of (fun (_ _ : Fin n) ↦ c)) (n • c) := by
  simp [isSemimagicSquareWith_iff]

/-- Pointwise addition of semimagic squares adds their constants. -/
theorem IsSemimagicSquareWith.add {A B : Matrix (Fin n) (Fin n) R} {c₁ c₂ : R}
    (hA : IsSemimagicSquareWith A c₁) (hB : IsSemimagicSquareWith B c₂) :
    IsSemimagicSquareWith (A + B) (c₁ + c₂) :=
  ⟨fun i ↦ by simp [Finset.sum_add_distrib, hA.row_sum i, hB.row_sum i],
   fun j ↦ by simp [Finset.sum_add_distrib, hA.col_sum j, hB.col_sum j]⟩

/-- Scalar multiplication of a semimagic square scales its constant. -/
theorem IsSemimagicSquareWith.smul [DistribSMul α R] {A : Matrix (Fin n) (Fin n) R} {c : R}
    (hA : IsSemimagicSquareWith A c) (r : α) : IsSemimagicSquareWith (r • A) (r • c) :=
  ⟨fun i ↦ by simp [← Finset.smul_sum, hA.row_sum i],
   fun j ↦ by simp [← Finset.smul_sum, hA.col_sum j]⟩

/-- Applying an additive monoid homomorphism to a semimagic square maps its constant. -/
theorem IsSemimagicSquareWith.map_addMonoidHom [AddCommMonoid S] {F : Type*} [FunLike F R S]
    [AddMonoidHomClass F R S] {A : Matrix (Fin n) (Fin n) R} {c : R}
    (hA : IsSemimagicSquareWith A c) (f : F) : IsSemimagicSquareWith (A.map f) (f c) :=
  ⟨fun i ↦ by simp [← map_sum, hA.row_sum i], fun j ↦ by simp [← map_sum, hA.col_sum j]⟩

/-- Adding a constant `d` on the right to every entry shifts the semimagic constant by `n • d`. -/
theorem IsSemimagicSquareWith.map_add_right {A : Matrix (Fin n) (Fin n) R} {c : R}
    (hA : IsSemimagicSquareWith A c) (d : R) :
    IsSemimagicSquareWith (A.map (· + d)) (c + n • d) :=
  ⟨fun i ↦ by simp [Finset.sum_add_distrib, hA.row_sum i],
   fun j ↦ by simp [Finset.sum_add_distrib, hA.col_sum j]⟩

end AddCommMonoid

section AddCommGroup

variable [AddCommGroup R]

/-- Negation of a semimagic square negates its constant. -/
theorem IsSemimagicSquareWith.neg {A : Matrix (Fin n) (Fin n) R} {c : R}
    (hA : IsSemimagicSquareWith A c) : IsSemimagicSquareWith (-A) (-c) :=
  ⟨fun i ↦ by simp [hA.row_sum i], fun j ↦ by simp [hA.col_sum j]⟩

/-- Subtraction of semimagic squares subtracts their constants. -/
theorem IsSemimagicSquareWith.sub {A B : Matrix (Fin n) (Fin n) R} {c₁ c₂ : R}
    (hA : IsSemimagicSquareWith A c₁) (hB : IsSemimagicSquareWith B c₂) :
    IsSemimagicSquareWith (A - B) (c₁ - c₂) := by
  simpa [sub_eq_add_neg] using hA.add hB.neg

end AddCommGroup

end Semimagic

/-! ### Magic squares over additive commutative monoids and groups -/

section Magic

variable {α R S : Type*} {n : ℕ}

section AddCommMonoid

variable [AddCommMonoid R]

/-- A square matrix `A` indexed by `Fin n` is **magic** with constant `c` if it is semimagic with
constant `c` and both its main diagonal sum (`Matrix.trace`) and main antidiagonal sum
(`PaperLib.Matrix.antiDiagTrace`) equal `c`. -/
def IsMagicSquareWith (A : Matrix (Fin n) (Fin n) R) (c : R) : Prop :=
  IsSemimagicSquareWith A c ∧ A.trace = c ∧ antiDiagTrace A = c

/-- Definitional unfolding of `PaperLib.Matrix.IsMagicSquareWith`. -/
theorem isMagicSquareWith_def (A : Matrix (Fin n) (Fin n) R) (c : R) :
    IsMagicSquareWith A c =
      (IsSemimagicSquareWith A c ∧ A.trace = c ∧ antiDiagTrace A = c) := by rfl

@[grind =] theorem isMagicSquareWith_iff (A : Matrix (Fin n) (Fin n) R) (c : R) :
    IsMagicSquareWith A c ↔ IsSemimagicSquareWith A c ∧ A.trace = c ∧ antiDiagTrace A = c :=
  Iff.rfl

/-- Every magic square with constant `c` is semimagic with constant `c`. -/
theorem IsMagicSquareWith.isSemimagicSquareWith {A : Matrix (Fin n) (Fin n) R} {c : R}
    (h : IsMagicSquareWith A c) : IsSemimagicSquareWith A c := h.1

/-- Row-sum projection for a magic square. -/
theorem IsMagicSquareWith.row_sum {A : Matrix (Fin n) (Fin n) R} {c : R}
    (h : IsMagicSquareWith A c) (i : Fin n) : ∑ j : Fin n, A i j = c := h.1.row_sum i

/-- Column-sum projection for a magic square. -/
theorem IsMagicSquareWith.col_sum {A : Matrix (Fin n) (Fin n) R} {c : R}
    (h : IsMagicSquareWith A c) (j : Fin n) : ∑ i : Fin n, A i j = c := h.1.col_sum j

/-- Main-diagonal trace projection for a magic square. -/
theorem IsMagicSquareWith.trace_eq {A : Matrix (Fin n) (Fin n) R} {c : R}
    (h : IsMagicSquareWith A c) : A.trace = c := h.2.1

/-- Main-antidiagonal trace projection for a magic square. -/
theorem IsMagicSquareWith.antiDiagTrace_eq {A : Matrix (Fin n) (Fin n) R} {c : R}
    (h : IsMagicSquareWith A c) : antiDiagTrace A = c := h.2.2

/-- For `1 ≤ n`, the magic constant of a magic square is unique. -/
theorem IsMagicSquareWith.eq_of_one_le {A : Matrix (Fin n) (Fin n) R} {c₁ c₂ : R}
    (h₁ : IsMagicSquareWith A c₁) (h₂ : IsMagicSquareWith A c₂) (hn : 1 ≤ n) : c₁ = c₂ :=
  h₁.1.eq_of_one_le h₂.1 hn

/-- Transposition preserves `PaperLib.Matrix.IsMagicSquareWith`. -/
theorem IsMagicSquareWith.transpose {A : Matrix (Fin n) (Fin n) R} {c : R}
    (h : IsMagicSquareWith A c) : IsMagicSquareWith Aᵀ c :=
  ⟨h.1.transpose, by rw [trace_transpose, h.trace_eq],
   by rw [antiDiagTrace_transpose, h.antiDiagTrace_eq]⟩

theorem isMagicSquareWith_transpose_iff (A : Matrix (Fin n) (Fin n) R) (c : R) :
    IsMagicSquareWith Aᵀ c ↔ IsMagicSquareWith A c :=
  ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

/-- Antitransposition preserves `PaperLib.Matrix.IsMagicSquareWith`. -/
theorem IsMagicSquareWith.antitranspose {A : Matrix (Fin n) (Fin n) R} {c : R}
    (h : IsMagicSquareWith A c) : IsMagicSquareWith A.antitranspose c :=
  ⟨h.1.antitranspose, by rw [trace_antitranspose, h.trace_eq],
   by rw [antiDiagTrace_antitranspose, h.antiDiagTrace_eq]⟩

theorem isMagicSquareWith_antitranspose_iff (A : Matrix (Fin n) (Fin n) R) (c : R) :
    IsMagicSquareWith A.antitranspose c ↔ IsMagicSquareWith A c :=
  ⟨fun h ↦ by simpa using h.antitranspose, fun h ↦ h.antitranspose⟩

/-- The zero matrix is magic with constant `0`. -/
theorem isMagicSquareWith_zero : IsMagicSquareWith (0 : Matrix (Fin n) (Fin n) R) 0 :=
  ⟨isSemimagicSquareWith_zero, trace_zero (Fin n) R, antiDiagTrace_zero⟩

/-- The constant matrix with entry `c` is magic with constant `n • c`. -/
theorem isMagicSquareWith_const (c : R) :
    IsMagicSquareWith (of (fun (_ _ : Fin n) ↦ c)) (n • c) :=
  ⟨isSemimagicSquareWith_const c, by simp [trace], antiDiagTrace_const c⟩

/-- Pointwise addition of magic squares adds their constants. -/
theorem IsMagicSquareWith.add {A B : Matrix (Fin n) (Fin n) R} {c₁ c₂ : R}
    (hA : IsMagicSquareWith A c₁) (hB : IsMagicSquareWith B c₂) :
    IsMagicSquareWith (A + B) (c₁ + c₂) :=
  ⟨hA.1.add hB.1, by rw [trace_add, hA.trace_eq, hB.trace_eq],
   by rw [antiDiagTrace_add, hA.antiDiagTrace_eq, hB.antiDiagTrace_eq]⟩

/-- Scalar multiplication of a magic square scales its constant. -/
theorem IsMagicSquareWith.smul [DistribSMul α R] {A : Matrix (Fin n) (Fin n) R} {c : R}
    (hA : IsMagicSquareWith A c) (r : α) : IsMagicSquareWith (r • A) (r • c) :=
  ⟨hA.1.smul r, by rw [trace_smul, hA.trace_eq], by rw [antiDiagTrace_smul, hA.antiDiagTrace_eq]⟩

/-- Applying an additive monoid homomorphism to a magic square maps its constant. -/
theorem IsMagicSquareWith.map_addMonoidHom [AddCommMonoid S] {F : Type*} [FunLike F R S]
    [AddMonoidHomClass F R S] {A : Matrix (Fin n) (Fin n) R} {c : R}
    (hA : IsMagicSquareWith A c) (f : F) : IsMagicSquareWith (A.map f) (f c) :=
  ⟨hA.1.map_addMonoidHom f, by rw [← AddMonoidHom.map_trace, hA.trace_eq],
   by rw [← map_antiDiagTrace, hA.antiDiagTrace_eq]⟩

/-- Adding a constant `d` on the right to every entry shifts the magic constant by `n • d`. -/
theorem IsMagicSquareWith.map_add_right {A : Matrix (Fin n) (Fin n) R} {c : R}
    (hA : IsMagicSquareWith A c) (d : R) : IsMagicSquareWith (A.map (· + d)) (c + n • d) :=
  ⟨hA.1.map_add_right d, by simp [trace, Finset.sum_add_distrib, ← hA.trace_eq],
   by simp [Finset.sum_add_distrib, ← antiDiagTrace_def, hA.antiDiagTrace_eq]⟩

/-- Cancelling a right constant shift from `PaperLib.Matrix.IsMagicSquareWith` over a cancellative
additive commutative monoid. -/
theorem isMagicSquareWith_of_map_add_right [IsCancelAdd R] {A : Matrix (Fin n) (Fin n) R}
    {c d : R} (h : IsMagicSquareWith (A.map (· + d)) (c + n • d)) : IsMagicSquareWith A c := by
  refine ⟨⟨fun i ↦ add_right_cancel (b := n • d) ?_, fun j ↦ add_right_cancel (b := n • d) ?_⟩,
    add_right_cancel (b := n • d) ?_, add_right_cancel (b := n • d) ?_⟩
  · simpa [Finset.sum_add_distrib] using h.row_sum i
  · simpa [Finset.sum_add_distrib] using h.col_sum j
  · simpa [trace, Finset.sum_add_distrib] using h.trace_eq
  · simpa [antiDiagTrace_def, Finset.sum_add_distrib] using h.antiDiagTrace_eq

/-- In any `3 × 3` magic square with constant `c` over an additive commutative monoid with
cancellative addition, three times the center entry `A 1 1` equals `c`. -/
theorem IsMagicSquareWith.three_nsmul_apply_one_one [IsCancelAdd R]
    {A : Matrix (Fin 3) (Fin 3) R} {c : R} (h : IsMagicSquareWith A c) : 3 • A 1 1 = c := by
  have hr0 : A 0 0 + A 0 1 + A 0 2 = c := by simpa [Fin.sum_univ_three] using h.row_sum 0
  have hr1 : A 1 0 + A 1 1 + A 1 2 = c := by simpa [Fin.sum_univ_three] using h.row_sum 1
  have hr2 : A 2 0 + A 2 1 + A 2 2 = c := by simpa [Fin.sum_univ_three] using h.row_sum 2
  have hc1 : A 0 1 + A 1 1 + A 2 1 = c := by simpa [Fin.sum_univ_three] using h.col_sum 1
  have htr : A 0 0 + A 1 1 + A 2 2 = c := by simpa [trace, Fin.sum_univ_three] using h.trace_eq
  have had : A 0 2 + A 1 1 + A 2 0 = c := by
    simpa [antiDiagTrace_fin_three] using h.antiDiagTrace_eq
  refine add_left_cancel (a := c + c + c) ?_
  calc (c + c + c) + 3 • A 1 1
      = (A 0 0 + A 0 1 + A 0 2) + (A 1 0 + A 1 1 + A 1 2) + (A 2 0 + A 2 1 + A 2 2) +
          3 • A 1 1 := by rw [hr0, hr1, hr2]
    _ = (A 0 0 + A 1 1 + A 2 2) + (A 0 2 + A 1 1 + A 2 0) +
          (A 1 0 + A 1 1 + A 1 2) + (A 0 1 + A 1 1 + A 2 1) := by rw [three_nsmul]; abel
    _ = (c + c + c) + c := by rw [htr, had, hr1, hc1]

end AddCommMonoid

section AddCommGroup

variable [AddCommGroup R]

/-- Negation of a magic square negates its constant. -/
theorem IsMagicSquareWith.neg {A : Matrix (Fin n) (Fin n) R} {c : R}
    (hA : IsMagicSquareWith A c) : IsMagicSquareWith (-A) (-c) :=
  ⟨hA.1.neg, by rw [trace_neg, hA.trace_eq], by rw [antiDiagTrace_neg, hA.antiDiagTrace_eq]⟩

/-- Subtraction of magic squares subtracts their constants. -/
theorem IsMagicSquareWith.sub {A B : Matrix (Fin n) (Fin n) R} {c₁ c₂ : R}
    (hA : IsMagicSquareWith A c₁) (hB : IsMagicSquareWith B c₂) :
    IsMagicSquareWith (A - B) (c₁ - c₂) := by
  simpa [sub_eq_add_neg] using hA.add hB.neg

end AddCommGroup

end Magic

/-! ### Magic constants and consecutive integer intervals -/

section MagicConstant

/-- For every natural number `n`, the integer `n * (n ^ 2 + 1)` is even. -/
theorem two_dvd_mul_sq_add_one (n : ℕ) : 2 ∣ n * (n ^ 2 + 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * ((k + k) ^ 2 + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (2 * k ^ 2 + 2 * k + 1), by ring⟩

/-- For every natural number `n`, the integer `n * (n ^ 2 - 1)` is even. -/
theorem two_dvd_mul_sq_sub_one (n : ℕ) : 2 ∣ n * (n ^ 2 - 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * ((k + k) ^ 2 - 1), by ring⟩
  · have hsq : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
    rw [hsq, Nat.add_sub_cancel]
    exact ⟨(2 * k + 1) * (2 * k ^ 2 + 2 * k), by ring⟩

/-- The **magic constant** `M(n, aMin) = n * (n ^ 2 + 1) / 2 + n * (aMin - 1)` of a shifted
magic square of order `n` whose consecutive integer entries start at `aMin ≥ 1`. Because this
formula uses `ℕ`-truncated subtraction `aMin - 1`, it evaluates to `n * (n ^ 2 + 1) / 2` at
`aMin = 0`; for an unrestricted `0`-safe formula on all `aMin : ℕ`, see
`PaperLib.Matrix.shiftedMagicConstant`. -/
def magicConstant (n aMin : ℕ) : ℕ := n * (n ^ 2 + 1) / 2 + n * (aMin - 1)

theorem magicConstant_def (n aMin : ℕ) :
    magicConstant n aMin = n * (n ^ 2 + 1) / 2 + n * (aMin - 1) := by rfl

@[simp, grind =] theorem magicConstant_zero_left (aMin : ℕ) : magicConstant 0 aMin = 0 := by
  simp [magicConstant]

@[simp, grind =] theorem magicConstant_one (n : ℕ) : magicConstant n 1 = n * (n ^ 2 + 1) / 2 := by
  simp [magicConstant]

/-- At order `1` and `1 ≤ aMin`, the magic constant equals `aMin`. -/
theorem magicConstant_one_left {aMin : ℕ} (ha : 1 ≤ aMin) : magicConstant 1 aMin = aMin := by
  simp [magicConstant]; omega

/-- Shifting `aMin ≥ 1` by `d` increases `PaperLib.Matrix.magicConstant` by `n * d`. -/
theorem magicConstant_add_right {n aMin : ℕ} (ha : 1 ≤ aMin) (d : ℕ) :
    magicConstant n (aMin + d) = magicConstant n aMin + n * d := by
  have hsub : aMin + d - 1 = (aMin - 1) + d := by omega
  rw [magicConstant_def, magicConstant_def, hsub]; ring

/-- Exact doubled formula for `PaperLib.Matrix.magicConstant` without integer division. -/
theorem two_mul_magicConstant (n aMin : ℕ) :
    2 * magicConstant n aMin = n * (n ^ 2 + 1) + 2 * n * (aMin - 1) := by
  rw [magicConstant_def, Nat.mul_add, Nat.mul_div_cancel' (two_dvd_mul_sq_add_one n), Nat.mul_assoc]

/-- Closed-form doubled identity `2 * magicConstant n aMin = n * (n ^ 2 + 2 * aMin - 1)` when
`1 ≤ aMin`. -/
theorem two_mul_magicConstant_eq_mul_sub {n aMin : ℕ} (ha : 1 ≤ aMin) :
    2 * magicConstant n aMin = n * (n ^ 2 + 2 * aMin - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  have h1 : 1 + k - 1 = k := by omega
  have h2 : n ^ 2 + 2 * (1 + k) - 1 = n ^ 2 + 1 + 2 * k := by omega
  rw [two_mul_magicConstant, h1, h2]; ring

private theorem Icc_add_sq_sub_one_eq_Ico {aMin : ℕ} (n : ℕ) (ha : 1 ≤ aMin) :
    Finset.Icc aMin (aMin + n ^ 2 - 1) = Finset.Ico aMin (aMin + n ^ 2) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

private theorem card_Icc_add_sq_sub_one {n : ℕ} (hn : 1 ≤ n) (aMin : ℕ) :
    (Finset.Icc aMin (aMin + n ^ 2 - 1)).card = n ^ 2 := by
  have hpos : 1 ≤ n ^ 2 := by nlinarith
  rw [Nat.card_Icc]; omega

private theorem card_Icc_add_sq_sub_one_of_one_le {aMin : ℕ} (n : ℕ) (ha : 1 ≤ aMin) :
    (Finset.Icc aMin (aMin + n ^ 2 - 1)).card = n ^ 2 := by
  rw [Icc_add_sq_sub_one_eq_Ico n ha, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- The unrestricted **shifted magic constant** `n * (n ^ 2 - 1) / 2 + n * aMin` of a magic square
of order `n` whose consecutive natural-number entries occupy `[aMin, aMin + n ^ 2)`. Unlike
`PaperLib.Matrix.magicConstant`, this avoids `ℕ`-truncated subtraction `aMin - 1` and is exact for
all `n aMin : ℕ`, including `aMin = 0`. -/
def shiftedMagicConstant (n aMin : ℕ) : ℕ := n * (n ^ 2 - 1) / 2 + n * aMin

/-- Definitional unfolding of `PaperLib.Matrix.shiftedMagicConstant`. -/
theorem shiftedMagicConstant_def (n aMin : ℕ) :
    shiftedMagicConstant n aMin = n * (n ^ 2 - 1) / 2 + n * aMin := by rfl

@[simp, grind =] theorem shiftedMagicConstant_zero_left (aMin : ℕ) :
    shiftedMagicConstant 0 aMin = 0 := by simp [shiftedMagicConstant]

@[simp, grind =] theorem shiftedMagicConstant_zero_right (n : ℕ) :
    shiftedMagicConstant n 0 = n * (n ^ 2 - 1) / 2 := by simp [shiftedMagicConstant]

@[simp, grind =] theorem shiftedMagicConstant_one_left (aMin : ℕ) :
    shiftedMagicConstant 1 aMin = aMin := by simp [shiftedMagicConstant]

/-- Exact doubled formula for `PaperLib.Matrix.shiftedMagicConstant` without integer division. -/
theorem two_mul_shiftedMagicConstant (n aMin : ℕ) :
    2 * shiftedMagicConstant n aMin = n * (n ^ 2 - 1) + 2 * n * aMin := by
  rw [shiftedMagicConstant_def, Nat.mul_add, Nat.mul_div_cancel' (two_dvd_mul_sq_sub_one n),
    Nat.mul_assoc]

/-- Shifting `aMin` by `d` increases `PaperLib.Matrix.shiftedMagicConstant` by `n * d`. -/
theorem shiftedMagicConstant_add_right (n aMin d : ℕ) :
    shiftedMagicConstant n (aMin + d) = shiftedMagicConstant n aMin + n * d := by
  rw [shiftedMagicConstant_def, shiftedMagicConstant_def]; ring

/-- For `1 ≤ aMin`, `PaperLib.Matrix.shiftedMagicConstant` agrees with
`PaperLib.Matrix.magicConstant`. -/
theorem shiftedMagicConstant_eq_magicConstant {n aMin : ℕ} (ha : 1 ≤ aMin) :
    shiftedMagicConstant n aMin = magicConstant n aMin := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · apply Nat.eq_of_mul_eq_mul_left zero_lt_two
    have hpos : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (Nat.pos_of_ne_zero hn)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hpos
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
    have hsub1 : 1 + k - 1 = k := by omega
    have hsub2 : n ^ 2 - 1 = m := by omega
    rw [two_mul_shiftedMagicConstant, two_mul_magicConstant, hsub1, hsub2, hm]
    ring

@[simp, grind =] theorem shiftedMagicConstant_one (n : ℕ) :
    shiftedMagicConstant n 1 = n * (n ^ 2 + 1) / 2 := by
  rw [shiftedMagicConstant_eq_magicConstant le_rfl, magicConstant_one]

/-- For all `n aMin : ℕ`, the sum of the `n ^ 2` consecutive natural numbers in
`[aMin, aMin + n ^ 2)` equals `n * shiftedMagicConstant n aMin`. -/
theorem sum_Ico_eq_mul_shiftedMagicConstant (n aMin : ℕ) :
    ∑ x ∈ Finset.Ico aMin (aMin + n ^ 2), x = n * shiftedMagicConstant n aMin := by
  have hbij : Finset.Ico aMin (aMin + n ^ 2) =
      (Finset.range (n ^ 2)).map (addLeftEmbedding aMin) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
    exact ⟨fun h ↦ ⟨x - aMin, by omega, by omega⟩, by rintro ⟨k, hk, rfl⟩; omega⟩
  rw [hbij, Finset.sum_map]
  simp only [addLeftEmbedding_apply]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  apply Nat.eq_of_mul_eq_mul_left zero_lt_two
  have hsum : 2 * ∑ i ∈ Finset.range (n ^ 2), i = n ^ 2 * (n ^ 2 - 1) := by
    rw [Nat.mul_comm, Finset.sum_range_id_mul_two (n ^ 2)]
  calc 2 * (n ^ 2 * aMin + ∑ x ∈ Finset.range (n ^ 2), x)
      = 2 * (n ^ 2 * aMin) + n ^ 2 * (n ^ 2 - 1) := by rw [Nat.mul_add, hsum]
    _ = n * (n * (n ^ 2 - 1) + 2 * n * aMin) := by ring
    _ = n * (2 * shiftedMagicConstant n aMin) := by rw [two_mul_shiftedMagicConstant]
    _ = 2 * (n * shiftedMagicConstant n aMin) := by ring

/-- For `1 ≤ aMin`, the sum of the `n ^ 2` consecutive integers in `[aMin, aMin + n ^ 2 - 1]`
equals `n * magicConstant n aMin`. -/
theorem sum_Icc_eq_mul_magicConstant {n aMin : ℕ} (ha : 1 ≤ aMin) :
    ∑ x ∈ Finset.Icc aMin (aMin + n ^ 2 - 1), x = n * magicConstant n aMin := by
  rw [Icc_add_sq_sub_one_eq_Ico n ha, sum_Ico_eq_mul_shiftedMagicConstant,
    shiftedMagicConstant_eq_magicConstant ha]

end MagicConstant

/-! ### Shifted and normal magic squares -/

section ShiftedMagicSquare

/-- A square matrix `A` of natural numbers indexed by `Fin n` is a **shifted magic square** with
minimum entry `aMin` if it is a magic square with constant `magicConstant n aMin` and its entries
form a bijection from `Fin n × Fin n` onto `Set.Icc aMin (aMin + n ^ 2 - 1)`. Because this uses
`ℕ`-truncated subtraction, it is intended for `1 ≤ aMin` and is vacuously false at `aMin = 0`;
for an unrestricted `0`-safe predicate on `Set.Ico aMin (aMin + n ^ 2)`, see
`PaperLib.Matrix.IsConsecutiveMagicSquare`. -/
def IsShiftedMagicSquare {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (aMin : ℕ) : Prop :=
  IsMagicSquareWith A (magicConstant n aMin) ∧
    Set.BijOn (fun p : Fin n × Fin n ↦ A p.1 p.2) Set.univ (Set.Icc aMin (aMin + n ^ 2 - 1))

/-- Definitional unfolding of `PaperLib.Matrix.IsShiftedMagicSquare`. -/
theorem isShiftedMagicSquare_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (aMin : ℕ) :
    IsShiftedMagicSquare A aMin =
      (IsMagicSquareWith A (magicConstant n aMin) ∧
        Set.BijOn (fun p : Fin n × Fin n ↦ A p.1 p.2) Set.univ
          (Set.Icc aMin (aMin + n ^ 2 - 1))) := by rfl

@[grind =] theorem isShiftedMagicSquare_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (aMin : ℕ) : IsShiftedMagicSquare A aMin ↔
      IsMagicSquareWith A (magicConstant n aMin) ∧
        Set.BijOn (fun p : Fin n × Fin n ↦ A p.1 p.2) Set.univ
          (Set.Icc aMin (aMin + n ^ 2 - 1)) := Iff.rfl

/-- A square matrix `A` of natural numbers indexed by `Fin n` is a **normal magic square** if it is
a shifted magic square with minimum entry `1` (so its entries biject onto `1, ..., n ^ 2` and its
magic constant is `n * (n ^ 2 + 1) / 2`). -/
abbrev IsNormalMagicSquare {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  IsShiftedMagicSquare A 1

theorem isNormalMagicSquare_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    IsNormalMagicSquare A = IsShiftedMagicSquare A 1 := rfl

theorem isNormalMagicSquare_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    IsNormalMagicSquare A ↔
      IsMagicSquareWith A (n * (n ^ 2 + 1) / 2) ∧
        Set.BijOn (fun p : Fin n × Fin n ↦ A p.1 p.2) Set.univ (Set.Icc 1 (n ^ 2)) := by
  simp [IsNormalMagicSquare, isShiftedMagicSquare_iff]

/-- Magic-square projection for `PaperLib.Matrix.IsShiftedMagicSquare`. -/
theorem IsShiftedMagicSquare.isMagicSquareWith {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : IsShiftedMagicSquare A aMin) : IsMagicSquareWith A (magicConstant n aMin) := h.1

/-- Entry-bijection projection for `PaperLib.Matrix.IsShiftedMagicSquare`. -/
theorem IsShiftedMagicSquare.bijOn {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : IsShiftedMagicSquare A aMin) :
    Set.BijOn (fun p : Fin n × Fin n ↦ A p.1 p.2) Set.univ (Set.Icc aMin (aMin + n ^ 2 - 1)) := h.2

/-- All entries of a shifted magic square are pairwise distinct. -/
theorem IsShiftedMagicSquare.injective {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : IsShiftedMagicSquare A aMin) : Function.Injective (fun p : Fin n × Fin n ↦ A p.1 p.2) :=
  Set.injOn_univ.mp h.2.injOn

/-- Every entry of a shifted magic square lies in `Set.Icc aMin (aMin + n ^ 2 - 1)`. -/
theorem IsShiftedMagicSquare.mem_Icc {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : IsShiftedMagicSquare A aMin) (i j : Fin n) :
    A i j ∈ Set.Icc aMin (aMin + n ^ 2 - 1) := h.2.mapsTo (Set.mem_univ (i, j))

/-- Lower bound `aMin ≤ A i j` on entries of a shifted magic square. -/
theorem IsShiftedMagicSquare.le_apply {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : IsShiftedMagicSquare A aMin) (i j : Fin n) : aMin ≤ A i j := (h.mem_Icc i j).1

/-- Upper bound `A i j ≤ aMin + n ^ 2 - 1` on entries of a shifted magic square. -/
theorem IsShiftedMagicSquare.apply_le {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : IsShiftedMagicSquare A aMin) (i j : Fin n) : A i j ≤ aMin + n ^ 2 - 1 :=
  (h.mem_Icc i j).2

/-- For `1 ≤ n`, a shifted magic square attains its minimum entry `aMin`. -/
theorem IsShiftedMagicSquare.exists_eq_min {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : IsShiftedMagicSquare A aMin) (hn : 1 ≤ n) : ∃ i j : Fin n, A i j = aMin := by
  have hpos : 1 ≤ n ^ 2 := by nlinarith
  obtain ⟨⟨i, j⟩, -, hij⟩ := h.2.surjOn ⟨le_rfl, by omega⟩
  exact ⟨i, j, hij⟩

/-- For `1 ≤ n`, a shifted magic square attains its maximum entry `aMin + n ^ 2 - 1`. -/
theorem IsShiftedMagicSquare.exists_eq_max {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : IsShiftedMagicSquare A aMin) (hn : 1 ≤ n) :
    ∃ i j : Fin n, A i j = aMin + n ^ 2 - 1 := by
  have hpos : 1 ≤ n ^ 2 := by nlinarith
  obtain ⟨⟨i, j⟩, -, hij⟩ := h.2.surjOn ⟨by omega, le_rfl⟩
  exact ⟨i, j, hij⟩

/-- Sum of entries of a matrix whose entries biject onto `Set.Icc aMin (aMin + n ^ 2 - 1)`. -/
theorem sum_prod_eq_sum_Icc_of_bijOn {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hbij : Set.BijOn (fun p : Fin n × Fin n ↦ A p.1 p.2) Set.univ
      (Set.Icc aMin (aMin + n ^ 2 - 1))) :
    ∑ p : Fin n × Fin n, A p.1 p.2 = ∑ x ∈ Finset.Icc aMin (aMin + n ^ 2 - 1), x := by
  refine Finset.sum_bij (fun p _ ↦ A p.1 p.2)
    (fun p _ ↦ Finset.mem_Icc.mpr (hbij.mapsTo (Set.mem_univ p)))
    (fun p₁ _ p₂ _ h ↦ hbij.injOn (Set.mem_univ p₁) (Set.mem_univ p₂) h) ?_ (fun _ _ ↦ rfl)
  intro x hx
  obtain ⟨p, -, rfl⟩ := hbij.surjOn (Finset.mem_Icc.mp hx)
  exact ⟨p, Finset.mem_univ p, rfl⟩

/-- Any semimagic square of order `1 ≤ n` whose entries biject onto `[aMin, aMin + n ^ 2 - 1]` with
`1 ≤ aMin` necessarily has constant `magicConstant n aMin`. -/
theorem eq_magicConstant_of_isSemimagicSquareWith_of_bijOn {n aMin c : ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} (hn : 1 ≤ n) (ha : 1 ≤ aMin)
    (hsemi : IsSemimagicSquareWith A c)
    (hbij : Set.BijOn (fun p : Fin n × Fin n ↦ A p.1 p.2) Set.univ
      (Set.Icc aMin (aMin + n ^ 2 - 1))) : c = magicConstant n aMin := by
  have h1 := hsemi.sum_prod_eq
  rw [smul_eq_mul, sum_prod_eq_sum_Icc_of_bijOn hbij, sum_Icc_eq_mul_magicConstant ha] at h1
  exact Nat.eq_of_mul_eq_mul_left hn h1.symm

/-- Every shifted magic square of positive order `1 ≤ n` satisfies `1 ≤ aMin`. -/
theorem IsShiftedMagicSquare.one_le_min {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : IsShiftedMagicSquare A aMin) (hn : 1 ≤ n) : 1 ≤ aMin := by
  rcases Nat.eq_zero_or_pos aMin with rfl | ha
  · exfalso
    have hsum1 := h.1.1.sum_prod_eq
    have hpos : n ^ 2 ≠ 0 := by positivity
    have hIcc : Finset.Icc 0 (0 + n ^ 2 - 1) = Finset.range (n ^ 2) := by
      rw [zero_add, ← Nat.range_eq_Icc_zero_sub_one (n ^ 2) hpos]
    rw [smul_eq_mul, sum_prod_eq_sum_Icc_of_bijOn h.2, hIcc] at hsum1
    have hrange := Finset.sum_range_id_mul_two (n ^ 2)
    have hmc : 2 * magicConstant n 0 = n * (n ^ 2 + 1) := by simpa using two_mul_magicConstant n 0
    have h2 : n ^ 2 * (n ^ 2 - 1) = n ^ 2 * (n ^ 2 + 1) := by
      calc n ^ 2 * (n ^ 2 - 1)
          = (∑ i ∈ Finset.range (n ^ 2), i) * 2 := hrange.symm
        _ = n * (2 * magicConstant n 0) := by rw [hsum1]; ring
        _ = n ^ 2 * (n ^ 2 + 1) := by rw [hmc]; ring
    have hsq : 1 ≤ n ^ 2 := by nlinarith
    have heq := Nat.eq_of_mul_eq_mul_left hsq h2
    omega
  · exact ha

private theorem bijOn_Icc_iff_of_card_eq {n aMin : ℕ}
    (hcard : (Finset.Icc aMin (aMin + n ^ 2 - 1)).card = n ^ 2)
    (f : Fin n × Fin n → ℕ) :
    Set.BijOn f Set.univ (Set.Icc aMin (aMin + n ^ 2 - 1)) ↔
      Function.Injective f ∧ ∀ i j : Fin n, aMin ≤ f (i, j) ∧ f (i, j) ≤ aMin + n ^ 2 - 1 := by
  refine ⟨fun h ↦ ⟨Set.injOn_univ.mp h.injOn,
    fun i j ↦ Set.mem_Icc.mp (h.mapsTo (Set.mem_univ (i, j)))⟩, ?_⟩
  rintro ⟨hinj, hmem⟩
  refine ⟨fun ⟨i, j⟩ _ ↦ Set.mem_Icc.mpr (hmem i j), Set.injOn_univ.mpr hinj, ?_⟩
  have hsub : Finset.univ.image f ⊆ Finset.Icc aMin (aMin + n ^ 2 - 1) := by
    intro y hy
    obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Icc.mpr (hmem i j)
  have himg_card : (Finset.univ.image f).card = n ^ 2 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, sq]
  have himg_eq : Finset.univ.image f = Finset.Icc aMin (aMin + n ^ 2 - 1) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [himg_card, hcard])
  intro y hy
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp (himg_eq ▸ Finset.mem_Icc.mpr hy)
  exact ⟨p, Set.mem_univ p, rfl⟩

/-- For `1 ≤ n`, entry bijectivity onto `Set.Icc aMin (aMin + n ^ 2 - 1)` is equivalent to
injectivity together with entrywise bounds `aMin ≤ A i j ≤ aMin + n ^ 2 - 1`. -/
theorem isShiftedMagicSquare_iff_injective_mem_Icc {n aMin : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℕ) :
    IsShiftedMagicSquare A aMin ↔
      IsMagicSquareWith A (magicConstant n aMin) ∧
        Function.Injective (fun p : Fin n × Fin n ↦ A p.1 p.2) ∧
        ∀ i j : Fin n, aMin ≤ A i j ∧ A i j ≤ aMin + n ^ 2 - 1 := by
  rw [isShiftedMagicSquare_iff,
    bijOn_Icc_iff_of_card_eq (card_Icc_add_sq_sub_one hn aMin) (fun p ↦ A p.1 p.2)]

/-- For `1 ≤ aMin` and arbitrary `n : ℕ`, `PaperLib.Matrix.IsShiftedMagicSquare` is equivalent to
`IsMagicSquareWith`, injectivity, and entrywise bounds `aMin ≤ A i j ≤ aMin + n ^ 2 - 1`. -/
theorem isShiftedMagicSquare_iff_injective_mem_Icc_of_one_le {n aMin : ℕ} (ha : 1 ≤ aMin)
    (A : Matrix (Fin n) (Fin n) ℕ) :
    IsShiftedMagicSquare A aMin ↔
      IsMagicSquareWith A (magicConstant n aMin) ∧
        Function.Injective (fun p : Fin n × Fin n ↦ A p.1 p.2) ∧
        ∀ i j : Fin n, aMin ≤ A i j ∧ A i j ≤ aMin + n ^ 2 - 1 := by
  rw [isShiftedMagicSquare_iff,
    bijOn_Icc_iff_of_card_eq (card_Icc_add_sq_sub_one_of_one_le n ha) (fun p ↦ A p.1 p.2)]

/-- Characterization of `PaperLib.Matrix.IsNormalMagicSquare` via `IsMagicSquareWith`,
injectivity, and entrywise bounds `1 ≤ A i j ≤ n ^ 2`. -/
theorem isNormalMagicSquare_iff_injective_mem_Icc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    IsNormalMagicSquare A ↔
      IsMagicSquareWith A (n * (n ^ 2 + 1) / 2) ∧
        Function.Injective (fun p : Fin n × Fin n ↦ A p.1 p.2) ∧
        ∀ i j : Fin n, 1 ≤ A i j ∧ A i j ≤ n ^ 2 := by
  simpa [IsNormalMagicSquare] using
    isShiftedMagicSquare_iff_injective_mem_Icc_of_one_le (n := n) (aMin := 1) le_rfl A

/-- For `1 ≤ n`, `PaperLib.Matrix.IsShiftedMagicSquare` is equivalent to `IsMagicSquareWith`,
injectivity, entrywise lower and upper bounds, and attainment of both `aMin` and
`aMin + n ^ 2 - 1`. -/
theorem isShiftedMagicSquare_iff_injective_bounds_attained {n aMin : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℕ) :
    IsShiftedMagicSquare A aMin ↔
      IsMagicSquareWith A (magicConstant n aMin) ∧
        Function.Injective (fun p : Fin n × Fin n ↦ A p.1 p.2) ∧
        (∀ i j : Fin n, aMin ≤ A i j) ∧ (∀ i j : Fin n, A i j ≤ aMin + n ^ 2 - 1) ∧
        (∃ i j : Fin n, A i j = aMin) ∧ (∃ i j : Fin n, A i j = aMin + n ^ 2 - 1) :=
  ⟨fun h ↦ ⟨h.isMagicSquareWith, h.injective, h.le_apply, h.apply_le,
      h.exists_eq_min hn, h.exists_eq_max hn⟩,
   fun ⟨hm, hi, hl, hu, _, _⟩ ↦
      (isShiftedMagicSquare_iff_injective_mem_Icc hn A).mpr ⟨hm, hi, fun i j ↦ ⟨hl i j, hu i j⟩⟩⟩

private theorem bijOn_comp_equiv {n : ℕ} {s : Set ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : Set.BijOn (fun p : Fin n × Fin n ↦ A p.1 p.2) Set.univ s)
    (e : Fin n × Fin n ≃ Fin n × Fin n) :
    Set.BijOn (fun p : Fin n × Fin n ↦ A (e p).1 (e p).2) Set.univ s :=
  h.comp (Equiv.bijOn' e (fun _ _ ↦ trivial) (fun _ _ ↦ trivial))

/-- Transposition preserves `PaperLib.Matrix.IsShiftedMagicSquare`. -/
theorem IsShiftedMagicSquare.transpose {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : IsShiftedMagicSquare A aMin) : IsShiftedMagicSquare Aᵀ aMin :=
  ⟨h.1.transpose, bijOn_comp_equiv h.2 (Equiv.prodComm (Fin n) (Fin n))⟩

/-- Equivalence of `PaperLib.Matrix.IsShiftedMagicSquare` under transposition. -/
theorem isShiftedMagicSquare_transpose_iff {n aMin : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    IsShiftedMagicSquare Aᵀ aMin ↔ IsShiftedMagicSquare A aMin :=
  ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

/-- Antitransposition preserves `PaperLib.Matrix.IsShiftedMagicSquare`. -/
theorem IsShiftedMagicSquare.antitranspose {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : IsShiftedMagicSquare A aMin) : IsShiftedMagicSquare A.antitranspose aMin := by
  refine ⟨h.1.antitranspose, ?_⟩
  have hfun : (fun p : Fin n × Fin n ↦ A.antitranspose p.1 p.2) =
      fun p : Fin n × Fin n ↦
        A (((Equiv.prodComm (Fin n) (Fin n)).trans (Fin.revPerm.prodCongr Fin.revPerm)) p).1
          (((Equiv.prodComm (Fin n) (Fin n)).trans (Fin.revPerm.prodCongr Fin.revPerm)) p).2 := by
    ext p; simp
  rw [hfun]
  exact bijOn_comp_equiv h.2
    ((Equiv.prodComm (Fin n) (Fin n)).trans (Fin.revPerm.prodCongr Fin.revPerm))

/-- Equivalence of `PaperLib.Matrix.IsShiftedMagicSquare` under antitransposition. -/
theorem isShiftedMagicSquare_antitranspose_iff {n aMin : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    IsShiftedMagicSquare A.antitranspose aMin ↔ IsShiftedMagicSquare A aMin :=
  ⟨fun h ↦ by simpa using h.antitranspose, fun h ↦ h.antitranspose⟩

/-- Transposition preserves `PaperLib.Matrix.IsNormalMagicSquare`. -/
theorem IsNormalMagicSquare.transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : IsNormalMagicSquare A) : IsNormalMagicSquare Aᵀ := IsShiftedMagicSquare.transpose h

/-- Antitransposition preserves `PaperLib.Matrix.IsNormalMagicSquare`. -/
theorem IsNormalMagicSquare.antitranspose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : IsNormalMagicSquare A) : IsNormalMagicSquare A.antitranspose :=
  IsShiftedMagicSquare.antitranspose h

/-- Adding a constant `d : ℕ` to every entry of a shifted magic square with `1 ≤ aMin` yields a
shifted magic square with minimum entry `aMin + d`. -/
theorem IsShiftedMagicSquare.map_add_right {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsShiftedMagicSquare A aMin) (ha : 1 ≤ aMin) (d : ℕ) :
    IsShiftedMagicSquare (A.map (· + d)) (aMin + d) := by
  have ha' : 1 ≤ aMin + d := by omega
  rw [isShiftedMagicSquare_iff_injective_mem_Icc_of_one_le ha']
  obtain ⟨hmagic, hinj, hbounds⟩ :=
    (isShiftedMagicSquare_iff_injective_mem_Icc_of_one_le ha A).mp hA
  refine ⟨by simpa [smul_eq_mul, ← magicConstant_add_right ha d] using hmagic.map_add_right d,
    fun p₁ p₂ hp ↦ ?_, fun i j ↦ ?_⟩
  · dsimp only [map_apply] at hp
    have hp' : A p₁.1 p₁.2 = A p₂.1 p₂.2 := by omega
    exact hinj hp'
  · obtain ⟨hl, hu⟩ := hbounds i j
    dsimp only [map_apply]; omega

/-- Adding `aMin - 1` (for `1 ≤ aMin`) to every entry of a normal magic square yields a shifted
magic square with minimum entry `aMin`. -/
theorem IsNormalMagicSquare.shift {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsNormalMagicSquare A) (ha : 1 ≤ aMin) :
    IsShiftedMagicSquare (A.map (· + (aMin - 1))) aMin := by
  have h := IsShiftedMagicSquare.map_add_right hA le_rfl (aMin - 1)
  have heq : 1 + (aMin - 1) = aMin := by omega
  rwa [heq] at h

/-- Subtracting `aMin - 1` from every entry of a shifted magic square with `1 ≤ aMin` yields a
normal magic square. -/
theorem IsShiftedMagicSquare.unshift {n aMin : ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
    (hB : IsShiftedMagicSquare B aMin) (ha : 1 ≤ aMin) :
    IsNormalMagicSquare (B.map (· - (aMin - 1))) := by
  rw [isNormalMagicSquare_iff_injective_mem_Icc]
  obtain ⟨hmagic, hinj, hbounds⟩ :=
    (isShiftedMagicSquare_iff_injective_mem_Icc_of_one_le ha B).mp hB
  have hrec : (B.map (· - (aMin - 1))).map (· + (aMin - 1)) = B := by
    ext i j; have hl := (hbounds i j).1; simp only [map_apply]; omega
  refine ⟨isMagicSquareWith_of_map_add_right (d := aMin - 1) ?_, ?_, fun i j ↦ ?_⟩
  · rwa [hrec, smul_eq_mul, ← magicConstant_def]
  · intro p₁ p₂ hp
    have h1 := (hbounds p₁.1 p₁.2).1
    have h2 := (hbounds p₂.1 p₂.2).1
    simp only [map_apply] at hp
    have hp' : B p₁.1 p₁.2 = B p₂.1 p₂.2 := by omega
    exact hinj hp'
  · obtain ⟨hl, hu⟩ := hbounds i j
    simp only [map_apply]; omega

/-- For `1 ≤ aMin`, `IsShiftedMagicSquare (A.map (· + (aMin - 1))) aMin` holds if and only if `A`
is a normal magic square. -/
theorem isShiftedMagicSquare_map_add_sub_one_iff {n aMin : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (ha : 1 ≤ aMin) :
    IsShiftedMagicSquare (A.map (· + (aMin - 1))) aMin ↔ IsNormalMagicSquare A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.shift ha⟩
  have hun := h.unshift ha
  have hcancel : (A.map (· + (aMin - 1))).map (· - (aMin - 1)) = A := by ext i j; simp
  rwa [hcancel] at hun

/-- A square matrix `A` of natural numbers indexed by `Fin n` is a **consecutive magic square**
with minimum entry `aMin` if it is a magic square with constant `shiftedMagicConstant n aMin` and
its entries form a bijection from `Fin n × Fin n` onto `Set.Ico aMin (aMin + n ^ 2)`. Unlike
`PaperLib.Matrix.IsShiftedMagicSquare`, this handles all `n aMin : ℕ` uniformly, including
`aMin = 0` and `n = 0`. -/
def IsConsecutiveMagicSquare {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (aMin : ℕ) : Prop :=
  IsMagicSquareWith A (shiftedMagicConstant n aMin) ∧
    Set.BijOn (fun p : Fin n × Fin n ↦ A p.1 p.2) Set.univ (Set.Ico aMin (aMin + n ^ 2))

/-- Definitional unfolding of `PaperLib.Matrix.IsConsecutiveMagicSquare`. -/
theorem isConsecutiveMagicSquare_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (aMin : ℕ) :
    IsConsecutiveMagicSquare A aMin =
      (IsMagicSquareWith A (shiftedMagicConstant n aMin) ∧
        Set.BijOn (fun p : Fin n × Fin n ↦ A p.1 p.2) Set.univ
          (Set.Ico aMin (aMin + n ^ 2))) := by rfl

/-- Characterization of `PaperLib.Matrix.IsConsecutiveMagicSquare`. -/
theorem isConsecutiveMagicSquare_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (aMin : ℕ) :
    IsConsecutiveMagicSquare A aMin ↔
      IsMagicSquareWith A (shiftedMagicConstant n aMin) ∧
        Set.BijOn (fun p : Fin n × Fin n ↦ A p.1 p.2) Set.univ
          (Set.Ico aMin (aMin + n ^ 2)) := Iff.rfl

/-- Magic-square projection for `PaperLib.Matrix.IsConsecutiveMagicSquare`. -/
theorem IsConsecutiveMagicSquare.isMagicSquareWith {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : IsConsecutiveMagicSquare A aMin) :
    IsMagicSquareWith A (shiftedMagicConstant n aMin) := h.1

/-- Entry-bijection projection for `PaperLib.Matrix.IsConsecutiveMagicSquare`. -/
theorem IsConsecutiveMagicSquare.bijOn {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : IsConsecutiveMagicSquare A aMin) :
    Set.BijOn (fun p : Fin n × Fin n ↦ A p.1 p.2) Set.univ (Set.Ico aMin (aMin + n ^ 2)) := h.2

/-- All entries of a consecutive magic square are pairwise distinct. -/
theorem IsConsecutiveMagicSquare.injective {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : IsConsecutiveMagicSquare A aMin) :
    Function.Injective (fun p : Fin n × Fin n ↦ A p.1 p.2) :=
  Set.injOn_univ.mp h.2.injOn

/-- Every entry of a consecutive magic square lies in `Set.Ico aMin (aMin + n ^ 2)`. -/
theorem IsConsecutiveMagicSquare.mem_Ico {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : IsConsecutiveMagicSquare A aMin) (i j : Fin n) :
    A i j ∈ Set.Ico aMin (aMin + n ^ 2) := h.2.mapsTo (Set.mem_univ (i, j))

/-- For `1 ≤ aMin`, `PaperLib.Matrix.IsConsecutiveMagicSquare` is equivalent to
`PaperLib.Matrix.IsShiftedMagicSquare`. -/
theorem isConsecutiveMagicSquare_iff_isShiftedMagicSquare {n aMin : ℕ} (ha : 1 ≤ aMin)
    (A : Matrix (Fin n) (Fin n) ℕ) :
    IsConsecutiveMagicSquare A aMin ↔ IsShiftedMagicSquare A aMin := by
  have hset : Set.Ico aMin (aMin + n ^ 2) = Set.Icc aMin (aMin + n ^ 2 - 1) := by
    ext x; simp only [Set.mem_Ico, Set.mem_Icc]; omega
  rw [isConsecutiveMagicSquare_iff, isShiftedMagicSquare_iff,
    shiftedMagicConstant_eq_magicConstant ha, hset]

/-- At `aMin = 1`, `PaperLib.Matrix.IsConsecutiveMagicSquare` is equivalent to
`PaperLib.Matrix.IsNormalMagicSquare`. -/
theorem isConsecutiveMagicSquare_one_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    IsConsecutiveMagicSquare A 1 ↔ IsNormalMagicSquare A :=
  isConsecutiveMagicSquare_iff_isShiftedMagicSquare le_rfl A

/-- Sum of entries of a matrix whose entries biject onto `Set.Ico aMin (aMin + n ^ 2)`. -/
theorem sum_prod_eq_sum_Ico_of_bijOn {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hbij : Set.BijOn (fun p : Fin n × Fin n ↦ A p.1 p.2) Set.univ
      (Set.Ico aMin (aMin + n ^ 2))) :
    ∑ p : Fin n × Fin n, A p.1 p.2 = ∑ x ∈ Finset.Ico aMin (aMin + n ^ 2), x := by
  refine Finset.sum_bij (fun p _ ↦ A p.1 p.2)
    (fun p _ ↦ Finset.mem_Ico.mpr (hbij.mapsTo (Set.mem_univ p)))
    (fun p₁ _ p₂ _ h ↦ hbij.injOn (Set.mem_univ p₁) (Set.mem_univ p₂) h) ?_ (fun _ _ ↦ rfl)
  intro x hx
  obtain ⟨p, -, rfl⟩ := hbij.surjOn (Finset.mem_Ico.mp hx)
  exact ⟨p, Finset.mem_univ p, rfl⟩

/-- Any semimagic square of order `1 ≤ n` whose entries biject onto `[aMin, aMin + n ^ 2)`
necessarily has constant `shiftedMagicConstant n aMin` (for arbitrary `aMin : ℕ`). -/
theorem eq_shiftedMagicConstant_of_isSemimagicSquareWith_of_bijOn_Ico {n aMin c : ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} (hn : 1 ≤ n) (hsemi : IsSemimagicSquareWith A c)
    (hbij : Set.BijOn (fun p : Fin n × Fin n ↦ A p.1 p.2) Set.univ
      (Set.Ico aMin (aMin + n ^ 2))) : c = shiftedMagicConstant n aMin := by
  have h1 := hsemi.sum_prod_eq
  rw [smul_eq_mul, sum_prod_eq_sum_Ico_of_bijOn hbij, sum_Ico_eq_mul_shiftedMagicConstant] at h1
  exact Nat.eq_of_mul_eq_mul_left hn h1.symm

/-- For all `n aMin : ℕ`, `PaperLib.Matrix.IsConsecutiveMagicSquare` is equivalent to
`IsMagicSquareWith`, injectivity, and entrywise bounds `aMin ≤ A i j < aMin + n ^ 2`. -/
theorem isConsecutiveMagicSquare_iff_injective_mem_Ico {n aMin : ℕ}
    (A : Matrix (Fin n) (Fin n) ℕ) :
    IsConsecutiveMagicSquare A aMin ↔
      IsMagicSquareWith A (shiftedMagicConstant n aMin) ∧
        Function.Injective (fun p : Fin n × Fin n ↦ A p.1 p.2) ∧
        ∀ i j : Fin n, aMin ≤ A i j ∧ A i j < aMin + n ^ 2 := by
  rw [isConsecutiveMagicSquare_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨Set.injOn_univ.mp h.injOn,
    fun i j ↦ Set.mem_Ico.mp (h.mapsTo (Set.mem_univ (i, j)))⟩, ?_⟩
  rintro ⟨hinj, hmem⟩
  refine ⟨fun ⟨i, j⟩ _ ↦ Set.mem_Ico.mpr (hmem i j), Set.injOn_univ.mpr hinj, ?_⟩
  have hsub : Finset.univ.image (fun p : Fin n × Fin n ↦ A p.1 p.2) ⊆
      Finset.Ico aMin (aMin + n ^ 2) := by
    intro y hy
    obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Ico.mpr (hmem i j)
  have himg_card : (Finset.univ.image (fun p : Fin n × Fin n ↦ A p.1 p.2)).card = n ^ 2 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, sq]
  have hcard : (Finset.Ico aMin (aMin + n ^ 2)).card = n ^ 2 := by
    rw [Nat.card_Ico, Nat.add_sub_cancel_left]
  have himg_eq : Finset.univ.image (fun p : Fin n × Fin n ↦ A p.1 p.2) =
      Finset.Ico aMin (aMin + n ^ 2) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [himg_card, hcard])
  intro y hy
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp (himg_eq ▸ Finset.mem_Ico.mpr hy)
  exact ⟨p, Set.mem_univ p, rfl⟩

/-- Transposition preserves `PaperLib.Matrix.IsConsecutiveMagicSquare`. -/
theorem IsConsecutiveMagicSquare.transpose {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : IsConsecutiveMagicSquare A aMin) : IsConsecutiveMagicSquare Aᵀ aMin :=
  ⟨h.1.transpose, bijOn_comp_equiv h.2 (Equiv.prodComm (Fin n) (Fin n))⟩

/-- Equivalence of `PaperLib.Matrix.IsConsecutiveMagicSquare` under transposition. -/
theorem isConsecutiveMagicSquare_transpose_iff {n aMin : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    IsConsecutiveMagicSquare Aᵀ aMin ↔ IsConsecutiveMagicSquare A aMin :=
  ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

/-- Antitransposition preserves `PaperLib.Matrix.IsConsecutiveMagicSquare`. -/
theorem IsConsecutiveMagicSquare.antitranspose {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : IsConsecutiveMagicSquare A aMin) : IsConsecutiveMagicSquare A.antitranspose aMin := by
  refine ⟨h.1.antitranspose, ?_⟩
  let e := (Equiv.prodComm (Fin n) (Fin n)).trans (Fin.revPerm.prodCongr Fin.revPerm)
  have hfun : (fun p : Fin n × Fin n ↦ A.antitranspose p.1 p.2) =
      fun p : Fin n × Fin n ↦ A (e p).1 (e p).2 := by
    ext p; simp [e]
  rw [hfun]
  exact bijOn_comp_equiv h.2 e

/-- Equivalence of `PaperLib.Matrix.IsConsecutiveMagicSquare` under antitransposition. -/
theorem isConsecutiveMagicSquare_antitranspose_iff {n aMin : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    IsConsecutiveMagicSquare A.antitranspose aMin ↔ IsConsecutiveMagicSquare A aMin :=
  ⟨fun h ↦ by simpa using h.antitranspose, fun h ↦ h.antitranspose⟩

/-- Adding a constant `d : ℕ` to every entry of a consecutive magic square shifts its minimum
entry from `aMin` to `aMin + d` (for arbitrary `aMin d : ℕ`, including `aMin = 0`). -/
theorem IsConsecutiveMagicSquare.map_add_right {n aMin : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsConsecutiveMagicSquare A aMin) (d : ℕ) :
    IsConsecutiveMagicSquare (A.map (· + d)) (aMin + d) := by
  rw [isConsecutiveMagicSquare_iff_injective_mem_Ico]
  obtain ⟨hmagic, hinj, hbounds⟩ := (isConsecutiveMagicSquare_iff_injective_mem_Ico A).mp hA
  refine ⟨by simpa [smul_eq_mul, ← shiftedMagicConstant_add_right n aMin d] using
      hmagic.map_add_right d, fun p₁ p₂ hp ↦ ?_, fun i j ↦ ?_⟩
  · dsimp only [map_apply] at hp
    have hp' : A p₁.1 p₁.2 = A p₂.1 p₂.2 := by omega
    exact hinj hp'
  · obtain ⟨hl, hu⟩ := hbounds i j
    dsimp only [map_apply]; omega

/-- Subtracting `d ≤ aMin` from every entry of a consecutive magic square shifts its minimum
entry from `aMin` to `aMin - d` (in particular, subtracting `aMin` yields a `0`-based square). -/
theorem IsConsecutiveMagicSquare.map_sub_right {n aMin d : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsConsecutiveMagicSquare A aMin) (hd : d ≤ aMin) :
    IsConsecutiveMagicSquare (A.map (· - d)) (aMin - d) := by
  rw [isConsecutiveMagicSquare_iff_injective_mem_Ico]
  obtain ⟨hmagic, hinj, hbounds⟩ := (isConsecutiveMagicSquare_iff_injective_mem_Ico A).mp hA
  have hrec : (A.map (· - d)).map (· + d) = A := by
    ext i j; have hl := (hbounds i j).1; simp only [map_apply]; omega
  have hconst : shiftedMagicConstant n (aMin - d) + n * d = shiftedMagicConstant n aMin := by
    rw [← shiftedMagicConstant_add_right, Nat.sub_add_cancel hd]
  refine ⟨isMagicSquareWith_of_map_add_right (d := d) ?_, ?_, fun i j ↦ ?_⟩
  · rwa [hrec, smul_eq_mul, hconst]
  · intro p₁ p₂ hp
    have h1 := (hbounds p₁.1 p₁.2).1
    have h2 := (hbounds p₂.1 p₂.2).1
    simp only [map_apply] at hp
    have hp' : A p₁.1 p₁.2 = A p₂.1 p₂.2 := by omega
    exact hinj hp'
  · obtain ⟨hl, hu⟩ := hbounds i j
    simp only [map_apply]; omega

end ShiftedMagicSquare

/-! ### Small orders and order-`3` witnesses (`loShuMatrix`) -/

section SmallOrdersAndWitnesses

/-- At order `1` and `1 ≤ aMin`, a `1 × 1` matrix is a shifted magic square with minimum `aMin` if
and only if its sole entry equals `aMin`. -/
theorem isShiftedMagicSquare_fin_one_iff {aMin : ℕ} (ha : 1 ≤ aMin)
    (A : Matrix (Fin 1) (Fin 1) ℕ) : IsShiftedMagicSquare A aMin ↔ A 0 0 = aMin := by
  rw [isShiftedMagicSquare_iff_injective_mem_Icc (by decide) A, magicConstant_one_left ha]
  refine ⟨fun ⟨_, _, h⟩ ↦ by have h0 := h 0 0; omega, fun h0 ↦ ?_⟩
  refine ⟨⟨⟨fun i ↦ by fin_cases i; simp [h0], fun j ↦ by fin_cases j; simp [h0]⟩,
    by simp [trace, h0], by simp [h0]⟩, ?_, fun i j ↦ by fin_cases i; fin_cases j; simp [h0]⟩
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ _
  fin_cases i₁; fin_cases j₁; fin_cases i₂; fin_cases j₂; rfl

/-- A `1 × 1` matrix is a normal magic square if and only if its sole entry equals `1`. -/
theorem isNormalMagicSquare_fin_one_iff (A : Matrix (Fin 1) (Fin 1) ℕ) :
    IsNormalMagicSquare A ↔ A 0 0 = 1 :=
  isShiftedMagicSquare_fin_one_iff le_rfl A

/-- No `2 × 2` magic square over an additive commutative monoid with cancellative addition can have
injective entries. -/
theorem not_injective_of_isMagicSquareWith_fin_two {R : Type*} [AddCommMonoid R] [IsCancelAdd R]
    {A : Matrix (Fin 2) (Fin 2) R} {c : R} (h : IsMagicSquareWith A c) :
    ¬ Function.Injective (fun p : Fin 2 × Fin 2 ↦ A p.1 p.2) := by
  intro hinj
  have hr0 : A 0 0 + A 0 1 = c := by simpa [Fin.sum_univ_two] using h.row_sum 0
  have htr : A 0 0 + A 1 1 = c := by simpa [trace, Fin.sum_univ_two] using h.trace_eq
  have hp : ((0 : Fin 2), (1 : Fin 2)) = (1, 1) := hinj (add_left_cancel (hr0.trans htr.symm))
  exact absurd (congrArg Prod.fst hp) (by decide)

/-- There is no shifted magic square of order `2`. -/
theorem not_isShiftedMagicSquare_fin_two (A : Matrix (Fin 2) (Fin 2) ℕ) (aMin : ℕ) :
    ¬ IsShiftedMagicSquare A aMin :=
  fun h ↦ not_injective_of_isMagicSquareWith_fin_two h.isMagicSquareWith h.injective

/-- There is no normal magic square of order `2`. -/
theorem not_isNormalMagicSquare_fin_two (A : Matrix (Fin 2) (Fin 2) ℕ) :
    ¬ IsNormalMagicSquare A :=
  not_isShiftedMagicSquare_fin_two A 1

/-- In every shifted magic square of order `3`, the center entry `A 1 1` equals `aMin + 4`. -/
theorem IsShiftedMagicSquare.apply_one_one {aMin : ℕ} {A : Matrix (Fin 3) (Fin 3) ℕ}
    (h : IsShiftedMagicSquare A aMin) : A 1 1 = aMin + 4 := by
  have ha : 1 ≤ aMin := h.one_le_min (by decide)
  have hcenter := h.isMagicSquareWith.three_nsmul_apply_one_one
  rw [smul_eq_mul, magicConstant_def] at hcenter
  omega

/-- In every normal magic square of order `3`, the center entry `A 1 1` equals `5`. -/
theorem IsNormalMagicSquare.apply_one_one {A : Matrix (Fin 3) (Fin 3) ℕ}
    (h : IsNormalMagicSquare A) : A 1 1 = 5 :=
  IsShiftedMagicSquare.apply_one_one h

/-- The classical `3 × 3` **Lo Shu** normal magic square with rows `(4, 9, 2)`, `(3, 5, 7)`, and
`(8, 1, 6)`. -/
@[expose] def loShuMatrix : Matrix (Fin 3) (Fin 3) ℕ :=
  of ![![4, 9, 2], ![3, 5, 7], ![8, 1, 6]]

/-- The Lo Shu matrix `PaperLib.Matrix.loShuMatrix` is a normal magic square of order `3`. -/
theorem isNormalMagicSquare_loShuMatrix : IsNormalMagicSquare loShuMatrix := by
  rw [isNormalMagicSquare_iff_injective_mem_Icc]
  refine ⟨⟨⟨fun i ↦ by fin_cases i <;> decide, fun j ↦ by fin_cases j <;> decide⟩,
    by decide, by decide⟩, by decide, fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩

/-- `PaperLib.Matrix.loShuMatrix` is non-symmetric (`loShuMatrixᵀ ≠ loShuMatrix`), yielding at
least two distinct normal magic squares of order `3`. -/
theorem transpose_loShuMatrix_ne : loShuMatrixᵀ ≠ loShuMatrix := by
  intro h
  have h01 : loShuMatrixᵀ 0 1 = loShuMatrix 0 1 := congrFun (congrFun h 0) 1
  revert h01; decide

/-- The matrix obtained by swapping the first two rows of `PaperLib.Matrix.loShuMatrix`: its
entries still biject onto `{1, ..., 9}` and all row and column sums equal `15`, but its main
diagonal sum is `18`. -/
@[expose] def swappedLoShuMatrix : Matrix (Fin 3) (Fin 3) ℕ :=
  of ![![3, 5, 7], ![4, 9, 2], ![8, 1, 6]]

/-- `PaperLib.Matrix.swappedLoShuMatrix` is semimagic with constant `15`. -/
theorem isSemimagicSquareWith_swappedLoShuMatrix :
    IsSemimagicSquareWith swappedLoShuMatrix 15 :=
  ⟨fun i ↦ by fin_cases i <;> decide, fun j ↦ by fin_cases j <;> decide⟩

/-- The entries of `PaperLib.Matrix.swappedLoShuMatrix` biject onto `Set.Icc 1 9`. -/
theorem bijOn_swappedLoShuMatrix :
    Set.BijOn (fun p : Fin 3 × Fin 3 ↦ swappedLoShuMatrix p.1 p.2) Set.univ (Set.Icc 1 9) := by
  have h9 : (9 : ℕ) = 1 + 3 ^ 2 - 1 := rfl
  rw [h9, bijOn_Icc_iff_of_card_eq (card_Icc_add_sq_sub_one (by decide) 1)]
  exact ⟨by decide, fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩

/-- `PaperLib.Matrix.swappedLoShuMatrix` is not a magic square for any constant `c`. -/
theorem not_isMagicSquareWith_swappedLoShuMatrix (c : ℕ) :
    ¬ IsMagicSquareWith swappedLoShuMatrix c := by
  intro h
  have hr0 : ∑ j : Fin 3, swappedLoShuMatrix 0 j = 15 := by decide
  have htr : swappedLoShuMatrix.trace = 18 := by decide
  have hc1 : c = 15 := (h.row_sum 0).symm.trans hr0
  have hc2 : c = 18 := h.trace_eq.symm.trans htr
  omega

/-- `PaperLib.Matrix.swappedLoShuMatrix` is not a normal magic square. -/
theorem not_isNormalMagicSquare_swappedLoShuMatrix :
    ¬ IsNormalMagicSquare swappedLoShuMatrix :=
  fun h ↦ not_isMagicSquareWith_swappedLoShuMatrix _ h.isMagicSquareWith

/-- Positive and negative witnesses for `PaperLib.Matrix.IsNormalMagicSquare` on `Fin 3`, where
the negative witness is semimagic with constant `15` and bijects onto `{1, ..., 9}` yet fails the
diagonal condition. -/
theorem exists_isNormalMagicSquare_and_not_finThree :
    (∃ A : Matrix (Fin 3) (Fin 3) ℕ, IsNormalMagicSquare A) ∧
      ∃ B : Matrix (Fin 3) (Fin 3) ℕ,
        IsSemimagicSquareWith B (magicConstant 3 1) ∧
          Set.BijOn (fun p : Fin 3 × Fin 3 ↦ B p.1 p.2) Set.univ (Set.Icc 1 9) ∧
          ¬ IsNormalMagicSquare B :=
  ⟨⟨loShuMatrix, isNormalMagicSquare_loShuMatrix⟩,
   ⟨swappedLoShuMatrix, isSemimagicSquareWith_swappedLoShuMatrix, bijOn_swappedLoShuMatrix,
    not_isNormalMagicSquare_swappedLoShuMatrix⟩⟩

/-- For every `1 ≤ aMin`, there exist both a shifted magic square and a non-shifted-magic square of
order `3` with minimum entry `aMin`. -/
theorem exists_isShiftedMagicSquare_and_not_finThree {aMin : ℕ} (ha : 1 ≤ aMin) :
    (∃ A : Matrix (Fin 3) (Fin 3) ℕ, IsShiftedMagicSquare A aMin) ∧
      ∃ B : Matrix (Fin 3) (Fin 3) ℕ, ¬ IsShiftedMagicSquare B aMin :=
  ⟨⟨loShuMatrix.map (· + (aMin - 1)), isNormalMagicSquare_loShuMatrix.shift ha⟩,
   ⟨swappedLoShuMatrix, fun h ↦ not_isMagicSquareWith_swappedLoShuMatrix _ h.isMagicSquareWith⟩⟩

/-- Every `0 × 0` matrix is a consecutive magic square for arbitrary `aMin : ℕ`
(including `aMin = 0`). -/
theorem isConsecutiveMagicSquare_fin_zero (aMin : ℕ) (A : Matrix (Fin 0) (Fin 0) ℕ) :
    IsConsecutiveMagicSquare A aMin := by
  rw [isConsecutiveMagicSquare_iff_injective_mem_Ico]
  exact ⟨⟨⟨fun i ↦ i.elim0, fun j ↦ j.elim0⟩, by simp [trace], by simp⟩,
    fun p ↦ p.1.elim0, fun i ↦ i.elim0⟩

/-- At order `1`, a `1 × 1` matrix is a consecutive magic square with minimum `aMin` if and only
if its sole entry equals `aMin` (for arbitrary `aMin : ℕ`, including `aMin = 0`). -/
theorem isConsecutiveMagicSquare_fin_one_iff (aMin : ℕ) (A : Matrix (Fin 1) (Fin 1) ℕ) :
    IsConsecutiveMagicSquare A aMin ↔ A 0 0 = aMin := by
  rw [isConsecutiveMagicSquare_iff_injective_mem_Ico, shiftedMagicConstant_one_left]
  refine ⟨fun ⟨_, _, h⟩ ↦ by have h0 := h 0 0; omega, fun h0 ↦ ?_⟩
  refine ⟨⟨⟨fun i ↦ by fin_cases i; simp [h0], fun j ↦ by fin_cases j; simp [h0]⟩,
    by simp [trace, h0], by simp [h0]⟩, ?_, fun i j ↦ ?_⟩
  · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ _
    fin_cases i₁; fin_cases j₁; fin_cases i₂; fin_cases j₂; rfl
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h0, one_pow]
    exact ⟨le_rfl, Nat.lt_succ_self aMin⟩

/-- There is no consecutive magic square of order `2`. -/
theorem not_isConsecutiveMagicSquare_fin_two (A : Matrix (Fin 2) (Fin 2) ℕ) (aMin : ℕ) :
    ¬ IsConsecutiveMagicSquare A aMin :=
  fun h ↦ not_injective_of_isMagicSquareWith_fin_two h.isMagicSquareWith h.injective

/-- In every consecutive magic square of order `3`, the center entry `A 1 1` equals `aMin + 4`
(for arbitrary `aMin : ℕ`, including `aMin = 0`). -/
theorem IsConsecutiveMagicSquare.apply_one_one {aMin : ℕ} {A : Matrix (Fin 3) (Fin 3) ℕ}
    (h : IsConsecutiveMagicSquare A aMin) : A 1 1 = aMin + 4 := by
  have hcenter := h.isMagicSquareWith.three_nsmul_apply_one_one
  rw [smul_eq_mul, shiftedMagicConstant_def] at hcenter
  omega

/-- For every `aMin : ℕ` (including `aMin = 0`), there exists a consecutive magic square of
order `3` with minimum entry `aMin`. -/
theorem exists_isConsecutiveMagicSquare_fin_three (aMin : ℕ) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℕ, IsConsecutiveMagicSquare A aMin := by
  have h0 : IsConsecutiveMagicSquare (loShuMatrix.map (· - 1)) 0 :=
    ((isConsecutiveMagicSquare_one_iff loShuMatrix).mpr
      isNormalMagicSquare_loShuMatrix).map_sub_right (d := 1) le_rfl
  exact ⟨(loShuMatrix.map (· - 1)).map (· + aMin), by simpa using h0.map_add_right aMin⟩

end SmallOrdersAndWitnesses

end PaperLib.Matrix
