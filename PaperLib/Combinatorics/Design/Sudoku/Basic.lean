module

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Rectangular Sudokus, Block Decomposition, and Partial Sudoku Grids

Foundational combinatorics of `l × m` rectangular Sudoku grids on `Fin (l * m)` (with `l` rows and
`m` columns per subgrid block): triangular unit symbol sums `PaperLib.unitSymbolSum`, the explicit
block-coordinate bijection `PaperLib.sudokuBlockCell` and `PaperLib.sudokuBlockEquiv`, unbundled
and bundled Sudoku predicates and structures (`PaperLib.IsSudoku`, `PaperLib.Sudoku`), finite
injectivity and surjectivity criteria, row, column, and block symbol sums in `ℕ` and commutative
rings, the canonical shift construction `PaperLib.Sudoku.standard`, partial Sudoku grids
(`PaperLib.IsPartialSudoku`), and separation witnesses.

## Main definitions

- `PaperLib.unitSymbolSum`: triangular unit symbol sum $1 + 2 + \dots + n = n(n + 1)/2$.
- `PaperLib.sudokuBlockCell`, `PaperLib.sudokuBlockEquiv`: block-coordinate decomposition on
  `Fin (l * m) × Fin (l * m)`.
- `PaperLib.IsSudoku`, `PaperLib.Sudoku`: unbundled `l × m` Sudoku predicate and bundled structure
  with `PaperLib.Sudoku.toLatinSquare`, `PaperLib.Sudoku.rowEquiv`, `PaperLib.Sudoku.colEquiv`,
  `PaperLib.Sudoku.blockEquiv`, and `PaperLib.Sudoku.standard`.
- `PaperLib.IsPartialSudoku`: partial `l × m` Sudoku grids on `Option (Fin (l * m))`.

## Main results

- `PaperLib.unitSymbolSum_def`, `PaperLib.unitSymbolSum_zero`, `PaperLib.unitSymbolSum_one`,
  `PaperLib.two_mul_unitSymbolSum`, `PaperLib.unitSymbolSum_succ`,
  `PaperLib.unitSymbolSum_eq_sum_range`, `PaperLib.sum_fin_val_add_one`,
  `PaperLib.sum_fin_val_add_one_ring`: triangular unit symbol sum identities and `Fin n` sums.
- `PaperLib.sudokuBlockCell_def`, `PaperLib.sudokuBlockCell_fst`, `PaperLib.sudokuBlockCell_snd`,
  `PaperLib.sudokuBlockCell_fst_eq_sub_mod`, `PaperLib.sudokuBlockEquiv_apply`,
  `PaperLib.sudokuBlockEquiv_symm_apply`: block-coordinate formulas and equivalence evaluations.
- `PaperLib.isSudoku_def`, `PaperLib.isSudoku_iff`, `PaperLib.IsSudoku.isLatinSquare`,
  `PaperLib.IsSudoku.row_bijective`, `PaperLib.IsSudoku.col_bijective`,
  `PaperLib.IsSudoku.block_bijective`, `PaperLib.isSudoku_iff_injective`,
  `PaperLib.isSudoku_iff_surjective`: Sudoku characterization, projections, and finite criteria.
- `PaperLib.IsLatinSquare.row_sum_eq`, `PaperLib.IsLatinSquare.col_sum_eq`,
  `PaperLib.IsLatinSquare.row_sum_eq_ring`, `PaperLib.IsLatinSquare.col_sum_eq_ring`,
  `PaperLib.IsSudoku.row_sum_eq`, `PaperLib.IsSudoku.col_sum_eq`,
  `PaperLib.IsSudoku.block_sum_eq`, `PaperLib.IsSudoku.row_sum_eq_ring`,
  `PaperLib.IsSudoku.col_sum_eq_ring`, `PaperLib.IsSudoku.block_sum_eq_ring`: unit symbol-sum
  identities in `ℕ` and commutative rings.
- `PaperLib.Sudoku.isSudoku`, `PaperLib.Sudoku.toLatinSquare_injective`,
  `PaperLib.Sudoku.isSudoku_standard`, `PaperLib.Sudoku.instNonempty`,
  `PaperLib.Sudoku.instNontrivialThree`: bundled Sudoku API, standard cyclic-shift validity,
  nonemptiness, and nontriviality at `3 × 3`.
- `PaperLib.isPartialSudoku_def`, `PaperLib.isPartialSudoku_iff`,
  `PaperLib.IsPartialSudoku.isPartialLatinSquare`, `PaperLib.isPartialSudoku_none`,
  `PaperLib.Sudoku.isPartialSudoku_some`, `PaperLib.IsPartialSudoku.of_partialExtends`,
  `PaperLib.PartialExtends.isPartialSudoku`: partial Sudoku grid properties and extension laws.
- `PaperLib.exists_isSudoku_and_not_two`, `PaperLib.exists_isPartialSudoku_and_not_two`:
  non-vacuity and separation witnesses against Latin squares.

## References

- R. A. Bailey, P. J. Cameron, and R. Connelly,
  *Sudoku, Gerechte Designs, Resolutions, Affine Space, Spreads, Reguli, and Hamming Codes*,
  The American Mathematical Monthly, 2008, `doi:10.1080/00029890.2008.11920542`.
- R. M. Pedersen and T. L. Vis, *Sets of Mutually Orthogonal Sudoku Latin Squares*,
  The College Mathematics Journal, 2009, `doi:10.1080/07468342.2009.11922356`.
- G. McGuire, B. Tugemann, and G. Civario,
  *There Is No 16-Clue Sudoku: Solving the Sudoku Minimum Number of Clues Problem via Hitting Set
  Enumeration*, Experimental Mathematics, 2014, `doi:10.1080/10586458.2013.870056`.
- R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*,
  Cambridge University Press, 1991, `doi:10.1017/cbo9781107325708`.
- R. P. Stanley and S. Fomin, *Enumerative Combinatorics*,
  Cambridge University Press, 1999, `doi:10.1017/cbo9780511609589`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed.,
  Cambridge University Press, 2012, `doi:10.1017/cbo9781139020411`.
* Ralf Pöppel, *Linear Equations for Solving Partial Latin Squares and Sudokus*,
  arXiv:2509.10472 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### Triangular unit symbol sum -/

section UnitSymbolSum

/-- The triangular sum `1 + 2 + ... + n = n * (n + 1) / 2` of the unit symbols `1, ..., n`. -/
def unitSymbolSum (n : ℕ) : ℕ := n * (n + 1) / 2

/-- Definitional unfolding of `unitSymbolSum`. -/
theorem unitSymbolSum_def (n : ℕ) : unitSymbolSum n = n * (n + 1) / 2 := by rfl

/-- The unit symbol sum on `0` symbols is `0`. -/
@[simp] theorem unitSymbolSum_zero : unitSymbolSum 0 = 0 := by rfl

/-- The unit symbol sum on `1` symbol is `1`. -/
@[simp] theorem unitSymbolSum_one : unitSymbolSum 1 = 1 := by rfl

/-- Twice the triangular unit symbol sum `unitSymbolSum n` equals `n * (n + 1)`. -/
theorem two_mul_unitSymbolSum (n : ℕ) : 2 * unitSymbolSum n = n * (n + 1) := by
  rw [unitSymbolSum_def]
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

/-- Step recurrence `unitSymbolSum (n + 1) = unitSymbolSum n + (n + 1)`. -/
theorem unitSymbolSum_succ (n : ℕ) : unitSymbolSum (n + 1) = unitSymbolSum n + (n + 1) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  calc
    2 * unitSymbolSum (n + 1) = (n + 1) * (n + 2) := two_mul_unitSymbolSum (n + 1)
    _ = n * (n + 1) + 2 * (n + 1) := by ring
    _ = 2 * unitSymbolSum n + 2 * (n + 1) := by rw [two_mul_unitSymbolSum]
    _ = 2 * (unitSymbolSum n + (n + 1)) := by ring

/-- Expression of `unitSymbolSum n` as the range sum `∑ k ∈ Finset.range n, (k + 1)`. -/
theorem unitSymbolSum_eq_sum_range (n : ℕ) :
    unitSymbolSum n = ∑ k ∈ Finset.range n, (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [unitSymbolSum_succ, Finset.sum_range_succ, ih]

/-- The sum of `k.1 + 1` over `k : Fin n` equals `unitSymbolSum n`. -/
theorem sum_fin_val_add_one (n : ℕ) : (∑ k : Fin n, (k.val + 1)) = unitSymbolSum n := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ k + 1) n, unitSymbolSum_eq_sum_range]

/-- Over any semiring `R`, the sum of `((k.1 + 1 : ℕ) : R)` over `k : Fin n` equals
`(unitSymbolSum n : R)`. -/
theorem sum_fin_val_add_one_ring (n : ℕ) (R : Type*) [Semiring R] :
    (∑ k : Fin n, ((k.val + 1 : ℕ) : R)) = (unitSymbolSum n : R) := by
  rw [← Nat.cast_sum, sum_fin_val_add_one]

end UnitSymbolSum

/-! ### Block decomposition on `Fin (l * m)` -/

section BlockDecomposition

/-- Arithmetic bound `(a / l) * l + b < l * m` whenever `a < l * m` and `b < l`. -/
lemma div_mul_add_lt_of_lt {a b l m : ℕ} (ha : a < l * m) (hb : b < l) :
    (a / l) * l + b < l * m := by
  have h1 : a / l + 1 ≤ m := Nat.div_lt_of_lt_mul ha
  calc
    (a / l) * l + b < (a / l) * l + l := Nat.add_lt_add_left hb _
    _ = (a / l + 1) * l := (Nat.add_one_mul (a / l) l).symm
    _ ≤ m * l := Nat.mul_le_mul_right l h1
    _ = l * m := mul_comm m l

/-- Arithmetic bound `(a % l) * m + b < l * m` whenever `0 < l` and `b < m`. -/
lemma mod_mul_add_lt_of_lt {a b l m : ℕ} (hl : 0 < l) (hb : b < m) :
    (a % l) * m + b < l * m := by
  have h1 : a % l + 1 ≤ l := Nat.mod_lt a hl
  calc
    (a % l) * m + b < (a % l) * m + m := Nat.add_lt_add_left hb _
    _ = (a % l + 1) * m := (Nat.add_one_mul (a % l) m).symm
    _ ≤ l * m := Nat.mul_le_mul_right m h1

/-- Positivity of the row-block factor `l` when `Fin (l * m)` is inhabited. -/
lemma pos_left_of_fin_mul {l m : ℕ} (i : Fin (l * m)) : 0 < l := by
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  cases h
  exact Nat.not_lt_zero i.val (by simpa using i.isLt)

/-- Positivity of the column-block factor `m` when `Fin (l * m)` is inhabited. -/
lemma pos_right_of_fin_mul {l m : ℕ} (i : Fin (l * m)) : 0 < m := by
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  cases h
  exact Nat.not_lt_zero i.val (by simpa using i.isLt)

/-- Maps block index `k : Fin (l * m)` and intra-block offset `p : Fin l × Fin m` to the global
row-column coordinates in `Fin (l * m) × Fin (l * m)` of an `l × m` Sudoku grid (with `l` rows and
`m` columns per block). -/
def sudokuBlockCell (l m : ℕ) (k : Fin (l * m)) (p : Fin l × Fin m) :
    Fin (l * m) × Fin (l * m) :=
  (⟨(k.val / l) * l + p.1.val, div_mul_add_lt_of_lt k.isLt p.1.isLt⟩,
   ⟨(k.val % l) * m + p.2.val, mod_mul_add_lt_of_lt (Nat.zero_lt_of_lt p.1.isLt) p.2.isLt⟩)

/-- Definitional unfolding of `sudokuBlockCell`. -/
theorem sudokuBlockCell_def (l m : ℕ) (k : Fin (l * m)) (p : Fin l × Fin m) :
    sudokuBlockCell l m k p =
      (⟨(k.val / l) * l + p.1.val, div_mul_add_lt_of_lt k.isLt p.1.isLt⟩,
       ⟨(k.val % l) * m +
           p.2.val, mod_mul_add_lt_of_lt (Nat.zero_lt_of_lt p.1.isLt) p.2.isLt⟩) := by
  rfl

/-- Row coordinate of `sudokuBlockCell l m k p`. -/
@[simp, grind =]
theorem sudokuBlockCell_fst (l m : ℕ) (k : Fin (l * m)) (p : Fin l × Fin m) :
    (sudokuBlockCell l m k p).1 =
      ⟨(k.val / l) * l + p.1.val, div_mul_add_lt_of_lt k.isLt p.1.isLt⟩ := by
  rfl

/-- Column coordinate of `sudokuBlockCell l m k p`. -/
@[simp, grind =]
theorem sudokuBlockCell_snd (l m : ℕ) (k : Fin (l * m)) (p : Fin l × Fin m) :
    (sudokuBlockCell l m k p).2 =
      ⟨(k.val % l) * m + p.2.val, mod_mul_add_lt_of_lt (Nat.zero_lt_of_lt p.1.isLt) p.2.isLt⟩ := by
  rfl

/-- Subtraction-modulo formula `(sudokuBlockCell l m k p).1.1 = k.1 - k.1 % l + p.1.1` for the row
index of a block cell. -/
theorem sudokuBlockCell_fst_eq_sub_mod (l m : ℕ) (k : Fin (l * m)) (p : Fin l × Fin m) :
    (sudokuBlockCell l m k p).1.val = k.val - k.val % l + p.1.val := by
  have hdiv : (k.val / l) * l + k.val % l = k.val := by
    rw [mul_comm (k.val / l) l]; exact Nat.div_add_mod k.val l
  change (k.val / l) * l + p.1.val = k.val - k.val % l + p.1.val
  omega

/-- Canonical bijection `Fin (l * m) × (Fin l × Fin m) ≃ Fin (l * m) × Fin (l * m)` between
`(block, intra-block offset)` pairs and `(row, column)` grid coordinates. -/
def sudokuBlockEquiv (l m : ℕ) :
    Fin (l * m) × (Fin l × Fin m) ≃ Fin (l * m) × Fin (l * m) where
  toFun kp := sudokuBlockCell l m kp.1 kp.2
  invFun ij :=
    (⟨(ij.1.val / l) * l + ij.2.val / m,
        div_mul_add_lt_of_lt ij.1.isLt (Nat.div_lt_of_lt_mul (Nat.mul_comm l m ▸ ij.2.isLt))⟩,
      (⟨ij.1.val % l, Nat.mod_lt ij.1.val (pos_left_of_fin_mul ij.1)⟩,
       ⟨ij.2.val % m, Nat.mod_lt ij.2.val (pos_right_of_fin_mul ij.2)⟩))
  left_inv kp := by
    rcases kp with ⟨k, p₁, p₂⟩
    have hl : 0 < l := Nat.zero_lt_of_lt p₁.isLt
    have hm : 0 < m := Nat.zero_lt_of_lt p₂.isLt
    have hi_div : ((k.val / l) * l + p₁.val) / l = k.val / l := by
      rw [mul_comm (k.val / l) l, Nat.mul_add_div hl, Nat.div_eq_of_lt p₁.isLt, add_zero]
    have hi_mod : ((k.val / l) * l + p₁.val) % l = p₁.val := by
      rw [mul_comm (k.val / l) l, Nat.mul_add_mod, Nat.mod_eq_of_lt p₁.isLt]
    have hj_div : ((k.val % l) * m + p₂.val) / m = k.val % l := by
      rw [mul_comm (k.val % l) m, Nat.mul_add_div hm, Nat.div_eq_of_lt p₂.isLt, add_zero]
    have hj_mod : ((k.val % l) * m + p₂.val) % m = p₂.val := by
      rw [mul_comm (k.val % l) m, Nat.mul_add_mod, Nat.mod_eq_of_lt p₂.isLt]
    ext
    · simp only [sudokuBlockCell_fst, sudokuBlockCell_snd, hi_div, hj_div]
      rw [mul_comm (k.val / l) l]; exact Nat.div_add_mod k.val l
    · exact hi_mod
    · exact hj_mod
  right_inv ij := by
    rcases ij with ⟨i, j⟩
    have hl : 0 < l := pos_left_of_fin_mul i
    have hj_lt : j.val / m < l := Nat.div_lt_of_lt_mul (Nat.mul_comm l m ▸ j.isLt)
    have hk_div : ((i.val / l) * l + j.val / m) / l = i.val / l := by
      rw [mul_comm (i.val / l) l, Nat.mul_add_div hl, Nat.div_eq_of_lt hj_lt, add_zero]
    have hk_mod : ((i.val / l) * l + j.val / m) % l = j.val / m := by
      rw [mul_comm (i.val / l) l, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
    ext
    · simp only [sudokuBlockCell_fst, hk_div]
      rw [mul_comm (i.val / l) l]; exact Nat.div_add_mod i.val l
    · simp only [sudokuBlockCell_snd, hk_mod]
      rw [mul_comm (j.val / m) m]; exact Nat.div_add_mod j.val m

/-- Evaluating `sudokuBlockEquiv l m` at `(k, p)` returns `sudokuBlockCell l m k p`. -/
@[simp] theorem sudokuBlockEquiv_apply (l m : ℕ) (k : Fin (l * m)) (p : Fin l × Fin m) :
    sudokuBlockEquiv l m (k, p) = sudokuBlockCell l m k p := by rfl

/-- Evaluating `(sudokuBlockEquiv l m).symm` at `(i, j)` returns the block index and intra-block
offset of cell `(i, j)`. -/
@[simp] theorem sudokuBlockEquiv_symm_apply (l m : ℕ) (i j : Fin (l * m)) :
    (sudokuBlockEquiv l m).symm (i, j) =
      (⟨(i.val / l) * l + j.val / m,
          div_mul_add_lt_of_lt i.isLt (Nat.div_lt_of_lt_mul (Nat.mul_comm l m ▸ j.isLt))⟩,
        (⟨i.val % l, Nat.mod_lt i.val (pos_left_of_fin_mul i)⟩,
         ⟨j.val % m, Nat.mod_lt j.val (pos_right_of_fin_mul j)⟩)) := by
  rfl

end BlockDecomposition

/-! ### Unbundled Sudoku predicate, finite criteria, and symbol-sum identities -/

section UnbundledSudoku

/-- An `(l * m) × (l * m)` grid `S` is an `l × m` Sudoku when `S` is a Latin square and every
`l × m` block `k : Fin (l * m)` is bijective onto `Fin (l * m)`. -/
def IsSudoku (l m : ℕ) (S : Fin (l * m) → Fin (l * m) → Fin (l * m)) : Prop :=
  IsLatinSquare S ∧
    ∀ k : Fin (l * m),
      Function.Bijective
        (fun p : Fin l × Fin m ↦ S (sudokuBlockCell l m k p).1 (sudokuBlockCell l m k p).2)

/-- Definitional unfolding of `IsSudoku`. -/
theorem isSudoku_def (l m : ℕ) (S : Fin (l * m) → Fin (l * m) → Fin (l * m)) :
    IsSudoku l m S =
      (IsLatinSquare S ∧
        ∀ k : Fin (l * m),
          Function.Bijective
            (fun p : Fin l × Fin m ↦ S (sudokuBlockCell l m k p).1 (sudokuBlockCell l m k p).2))
              := by
  rfl

/-- Characterization of `IsSudoku l m S` by the Latin square property and block bijectivity. -/
@[grind =]
theorem isSudoku_iff {l m : ℕ} {S : Fin (l * m) → Fin (l * m) → Fin (l * m)} :
    IsSudoku l m S ↔
      IsLatinSquare S ∧
        ∀ k : Fin (l * m),
          Function.Bijective
            (fun p : Fin l × Fin m ↦ S (sudokuBlockCell l m k p).1 (sudokuBlockCell l m k p).2) :=
  Iff.rfl

/-- Every `l × m` Sudoku is a Latin square. -/
theorem IsSudoku.isLatinSquare {l m : ℕ} {S : Fin (l * m) → Fin (l * m) → Fin (l * m)}
    (hS : IsSudoku l m S) : IsLatinSquare S :=
  hS.1

/-- Every row of an `l × m` Sudoku is bijective onto `Fin (l * m)`. -/
theorem IsSudoku.row_bijective {l m : ℕ} {S : Fin (l * m) → Fin (l * m) → Fin (l * m)}
    (hS : IsSudoku l m S) (i : Fin (l * m)) : Function.Bijective (S i) :=
  hS.1.1 i

/-- Every column of an `l × m` Sudoku is bijective onto `Fin (l * m)`. -/
theorem IsSudoku.col_bijective {l m : ℕ} {S : Fin (l * m) → Fin (l * m) → Fin (l * m)}
    (hS : IsSudoku l m S) (j : Fin (l * m)) : Function.Bijective (fun i ↦ S i j) :=
  hS.1.2 j

/-- Every `l × m` block of an `l × m` Sudoku is bijective onto `Fin (l * m)`. -/
theorem IsSudoku.block_bijective {l m : ℕ} {S : Fin (l * m) → Fin (l * m) → Fin (l * m)}
    (hS : IsSudoku l m S) (k : Fin (l * m)) :
    Function.Bijective
      (fun p : Fin l × Fin m ↦ S (sudokuBlockCell l m k p).1 (sudokuBlockCell l m k p).2) :=
  hS.2 k

/-- Finite injectivity criterion: `S` is an `l × m` Sudoku if and only if every row, column, and
`l × m` block of `S` is injective. -/
theorem isSudoku_iff_injective {l m : ℕ} {S : Fin (l * m) → Fin (l * m) → Fin (l * m)} :
    IsSudoku l m S ↔
      (∀ i, Function.Injective (S i)) ∧
        (∀ j, Function.Injective (fun i ↦ S i j)) ∧
          ∀ k : Fin (l * m),
            Function.Injective
              (fun p : Fin l × Fin m ↦
                S (sudokuBlockCell l m k p).1 (sudokuBlockCell l m k p).2) := by
  rw [isSudoku_iff, LatinSquare.isLatinSquare_iff_isLatinRectangle, isLatinRectangle_iff,
    and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  exact (Fintype.bijective_iff_injective_and_card _).trans (and_iff_left (by simp))

/-- Finite surjectivity criterion: `S` is an `l × m` Sudoku if and only if every row, column, and
`l × m` block of `S` is surjective. -/
theorem isSudoku_iff_surjective {l m : ℕ} {S : Fin (l * m) → Fin (l * m) → Fin (l * m)} :
    IsSudoku l m S ↔
      (∀ i, Function.Surjective (S i)) ∧
        (∀ j, Function.Surjective (fun i ↦ S i j)) ∧
          ∀ k : Fin (l * m),
            Function.Surjective
              (fun p : Fin l × Fin m ↦
                S (sudokuBlockCell l m k p).1 (sudokuBlockCell l m k p).2) := by
  rw [isSudoku_iff, LatinSquare.isLatinSquare_iff_surjective, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  exact (Fintype.bijective_iff_surjective_and_card _).trans (and_iff_left (by simp))

/-- Every row of a Latin square on `Fin n` has 1-based symbol sum `unitSymbolSum n`. -/
theorem IsLatinSquare.row_sum_eq {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) (i : Fin n) :
    (∑ j : Fin n, ((L i j).val + 1)) = unitSymbolSum n := by
  refine (Fintype.sum_bijective (L i) (hL.1 i)
    (fun j ↦ (L i j).val + 1) (fun k ↦ k.val + 1) fun _ ↦ rfl).trans ?_
  exact sum_fin_val_add_one n

/-- Every column of a Latin square on `Fin n` has 1-based symbol sum `unitSymbolSum n`. -/
theorem IsLatinSquare.col_sum_eq {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) (j : Fin n) :
    (∑ i : Fin n, ((L i j).val + 1)) = unitSymbolSum n := by
  refine (Fintype.sum_bijective (fun i ↦ L i j) (hL.2 j)
    (fun i ↦ (L i j).val + 1) (fun k ↦ k.val + 1) fun _ ↦ rfl).trans ?_
  exact sum_fin_val_add_one n

/-- Over any commutative ring `R`, every row of a Latin square on `Fin n` has 1-based symbol sum
`(unitSymbolSum n : R)`. -/
theorem IsLatinSquare.row_sum_eq_ring {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) (R : Type*) [CommRing R] (i : Fin n) :
    (∑ j : Fin n, ((L i j).val + 1 : R)) = (unitSymbolSum n : R) := by
  have hsum : (∑ j : Fin n, ((L i j).val + 1 : R)) =
      ((∑ j : Fin n, ((L i j).val + 1) : ℕ) : R) := by
    push_cast; rfl
  rw [hsum, IsLatinSquare.row_sum_eq hL i]

/-- Over any commutative ring `R`, every column of a Latin square on `Fin n` has 1-based symbol sum
`(unitSymbolSum n : R)`. -/
theorem IsLatinSquare.col_sum_eq_ring {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) (R : Type*) [CommRing R] (j : Fin n) :
    (∑ i : Fin n, ((L i j).val + 1 : R)) = (unitSymbolSum n : R) := by
  have hsum : (∑ i : Fin n, ((L i j).val + 1 : R)) =
      ((∑ i : Fin n, ((L i j).val + 1) : ℕ) : R) := by
    push_cast; rfl
  rw [hsum, IsLatinSquare.col_sum_eq hL j]

/-- Every row of an `l × m` Sudoku has 1-based symbol sum `unitSymbolSum (l * m)`. -/
theorem IsSudoku.row_sum_eq {l m : ℕ} {S : Fin (l * m) → Fin (l * m) → Fin (l * m)}
    (hS : IsSudoku l m S) (i : Fin (l * m)) :
    (∑ j : Fin (l * m), ((S i j).val + 1)) = unitSymbolSum (l * m) :=
  IsLatinSquare.row_sum_eq hS.isLatinSquare i

/-- Every column of an `l × m` Sudoku has 1-based symbol sum `unitSymbolSum (l * m)`. -/
theorem IsSudoku.col_sum_eq {l m : ℕ} {S : Fin (l * m) → Fin (l * m) → Fin (l * m)}
    (hS : IsSudoku l m S) (j : Fin (l * m)) :
    (∑ i : Fin (l * m), ((S i j).val + 1)) = unitSymbolSum (l * m) :=
  IsLatinSquare.col_sum_eq hS.isLatinSquare j

/-- Every `l × m` block of an `l × m` Sudoku has 1-based symbol sum `unitSymbolSum (l * m)`. -/
theorem IsSudoku.block_sum_eq {l m : ℕ} {S : Fin (l * m) → Fin (l * m) → Fin (l * m)}
    (hS : IsSudoku l m S) (k : Fin (l * m)) :
    (∑ p : Fin l × Fin m,
      ((S (sudokuBlockCell l m k p).1 (sudokuBlockCell l m k p).2).val + 1)) =
      unitSymbolSum (l * m) := by
  refine (Fintype.sum_bijective
    (fun p : Fin l × Fin m ↦ S (sudokuBlockCell l m k p).1 (sudokuBlockCell l m k p).2)
    (hS.block_bijective k) _ (fun s : Fin (l * m) ↦ s.val + 1) fun _ ↦ rfl).trans ?_
  exact sum_fin_val_add_one (l * m)

/-- Over any commutative ring `R`, every row of an `l × m` Sudoku has 1-based symbol sum
`(unitSymbolSum (l * m) : R)`. -/
theorem IsSudoku.row_sum_eq_ring {l m : ℕ} {S : Fin (l * m) → Fin (l * m) → Fin (l * m)}
    (hS : IsSudoku l m S) (R : Type*) [CommRing R] (i : Fin (l * m)) :
    (∑ j : Fin (l * m), ((S i j).val + 1 : R)) = (unitSymbolSum (l * m) : R) :=
  IsLatinSquare.row_sum_eq_ring hS.isLatinSquare R i

/-- Over any commutative ring `R`, every column of an `l × m` Sudoku has 1-based symbol sum
`(unitSymbolSum (l * m) : R)`. -/
theorem IsSudoku.col_sum_eq_ring {l m : ℕ} {S : Fin (l * m) → Fin (l * m) → Fin (l * m)}
    (hS : IsSudoku l m S) (R : Type*) [CommRing R] (j : Fin (l * m)) :
    (∑ i : Fin (l * m), ((S i j).val + 1 : R)) = (unitSymbolSum (l * m) : R) :=
  IsLatinSquare.col_sum_eq_ring hS.isLatinSquare R j

/-- Over any commutative ring `R`, every `l × m` block of an `l × m` Sudoku has 1-based symbol sum
`(unitSymbolSum (l * m) : R)`. -/
theorem IsSudoku.block_sum_eq_ring {l m : ℕ} {S : Fin (l * m) → Fin (l * m) → Fin (l * m)}
    (hS : IsSudoku l m S) (R : Type*) [CommRing R] (k : Fin (l * m)) :
    (∑ p : Fin l × Fin m,
      ((S (sudokuBlockCell l m k p).1 (sudokuBlockCell l m k p).2).val + 1 : R)) =
      (unitSymbolSum (l * m) : R) := by
  have hsum : (∑ p : Fin l × Fin m,
      ((S (sudokuBlockCell l m k p).1 (sudokuBlockCell l m k p).2).val + 1 : R)) =
      ((∑ p : Fin l × Fin m,
        ((S (sudokuBlockCell l m k p).1 (sudokuBlockCell l m k p).2).val + 1) : ℕ) : R) := by
    push_cast; rfl
  rw [hsum, hS.block_sum_eq k]

end UnbundledSudoku

/-! ### Bundled `Sudoku` structure and standard construction -/

/-- A bundled `l × m` Sudoku grid on `Fin (l * m)`, whose rows, columns, and `l × m` blocks are
all bijective onto `Fin (l * m)`. -/
@[ext]
structure Sudoku (l m : ℕ) where
  /-- The underlying `(l * m) × (l * m)` grid `Fin (l * m) → Fin (l * m) → Fin (l * m)`. -/
  toFun : Fin (l * m) → Fin (l * m) → Fin (l * m)
  /-- Proof that `toFun` satisfies `IsSudoku l m`. -/
  isSudoku' : IsSudoku l m toFun

namespace Sudoku

section Basic

variable {l m : ℕ}

/-- Coercion of a bundled `Sudoku l m` to its underlying `(l * m) × (l * m)` table. -/
instance instCoeFun :
    CoeFun (Sudoku l m) (fun _ ↦ Fin (l * m) → Fin (l * m) → Fin (l * m)) :=
  ⟨Sudoku.toFun⟩

/-- Evaluating a bundled `Sudoku l m` constructed from `f` returns `f i j`. -/
@[simp] theorem mk_apply (f : Fin (l * m) → Fin (l * m) → Fin (l * m)) (hf : IsSudoku l m f)
    (i j : Fin (l * m)) : (⟨f, hf⟩ : Sudoku l m) i j = f i j := by rfl

/-- The underlying grid of a bundled `Sudoku l m` satisfies `IsSudoku l m`. -/
theorem isSudoku (S : Sudoku l m) : IsSudoku l m S := S.isSudoku'

/-- View a bundled `Sudoku l m` as a bundled `LatinSquare (Fin (l * m))`. -/
def toLatinSquare (S : Sudoku l m) : LatinSquare (Fin (l * m)) where
  toFun := S
  row_bijective := S.isSudoku.row_bijective
  col_bijective := S.isSudoku.col_bijective

/-- Definitional unfolding of `Sudoku.toLatinSquare`. -/
theorem toLatinSquare_def (S : Sudoku l m) :
    S.toLatinSquare = ⟨S, S.isSudoku.row_bijective, S.isSudoku.col_bijective⟩ := by rfl

/-- Evaluating `S.toLatinSquare` at `(i, j)` returns `S i j`. -/
@[simp, grind =] theorem toLatinSquare_apply (S : Sudoku l m) (i j : Fin (l * m)) :
    S.toLatinSquare i j = S i j := by rfl

/-- The map `Sudoku.toLatinSquare` is injective. -/
theorem toLatinSquare_injective (l m : ℕ) :
    Function.Injective (toLatinSquare (l := l) (m := m)) := by
  intro S₁ S₂ h
  ext i j
  exact congrArg Fin.val (congrFun (congrFun (congrArg LatinSquare.toFun h) i) j)

/-- Two `Sudoku l m` grids are equal if and only if their underlying Latin squares are equal. -/
@[simp] theorem toLatinSquare_inj {S₁ S₂ : Sudoku l m} :
    S₁.toLatinSquare = S₂.toLatinSquare ↔ S₁ = S₂ :=
  (toLatinSquare_injective l m).eq_iff

/-- The `i`-th row of a Sudoku `S` packaged as a permutation of `Fin (l * m)`. -/
noncomputable def rowEquiv (S : Sudoku l m) (i : Fin (l * m)) : Equiv.Perm (Fin (l * m)) :=
  Equiv.ofBijective (S i) (S.isSudoku.row_bijective i)

/-- Definitional unfolding of `Sudoku.rowEquiv`. -/
theorem rowEquiv_def (S : Sudoku l m) (i : Fin (l * m)) :
    S.rowEquiv i = Equiv.ofBijective (S i) (S.isSudoku.row_bijective i) := by rfl

/-- Evaluating `S.rowEquiv i` at `j` returns `S i j`. -/
@[simp, grind =] theorem rowEquiv_apply (S : Sudoku l m) (i j : Fin (l * m)) :
    S.rowEquiv i j = S i j := by rfl

/-- The `j`-th column of a Sudoku `S` packaged as a permutation of `Fin (l * m)`. -/
noncomputable def colEquiv (S : Sudoku l m) (j : Fin (l * m)) : Equiv.Perm (Fin (l * m)) :=
  Equiv.ofBijective (fun i ↦ S i j) (S.isSudoku.col_bijective j)

/-- Definitional unfolding of `Sudoku.colEquiv`. -/
theorem colEquiv_def (S : Sudoku l m) (j : Fin (l * m)) :
    S.colEquiv j = Equiv.ofBijective (fun i ↦ S i j) (S.isSudoku.col_bijective j) := by rfl

/-- Evaluating `S.colEquiv j` at `i` returns `S i j`. -/
@[simp, grind =] theorem colEquiv_apply (S : Sudoku l m) (j i : Fin (l * m)) :
    S.colEquiv j i = S i j := by rfl

/-- The `k`-th `l × m` block of a Sudoku `S` packaged as a bijection
`Fin l × Fin m ≃ Fin (l * m)`. -/
noncomputable def blockEquiv (S : Sudoku l m) (k : Fin (l * m)) :
    Fin l × Fin m ≃ Fin (l * m) :=
  Equiv.ofBijective
    (fun p : Fin l × Fin m ↦ S (sudokuBlockCell l m k p).1 (sudokuBlockCell l m k p).2)
    (S.isSudoku.block_bijective k)

/-- Definitional unfolding of `Sudoku.blockEquiv`. -/
theorem blockEquiv_def (S : Sudoku l m) (k : Fin (l * m)) :
    S.blockEquiv k =
      Equiv.ofBijective
        (fun p : Fin l × Fin m ↦ S (sudokuBlockCell l m k p).1 (sudokuBlockCell l m k p).2)
        (S.isSudoku.block_bijective k) := by rfl

/-- Evaluating `S.blockEquiv k` at `p` returns
`S (sudokuBlockCell l m k p).1 (sudokuBlockCell l m k p).2`. -/
@[simp, grind =] theorem blockEquiv_apply (S : Sudoku l m) (k : Fin (l * m)) (p : Fin l × Fin m) :
    S.blockEquiv k p = S (sudokuBlockCell l m k p).1 (sudokuBlockCell l m k p).2 := by rfl

end Basic

section Standard

private lemma mod_add_eq_of_lt {r b n : ℕ} (hr : r < n) (hb : b < n) :
    (r + b) % n = if r + b < n then r + b else r + b - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have h1 : n ≤ r + b := Nat.not_lt.mp h
    have h2 : r + b - n < n := Nat.sub_lt_left_of_lt_add h1 (Nat.add_lt_add hr hb)
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h2]

private lemma mod_eq_mod_add_cancel {a b c n : ℕ} (hb : b < n) (hc : c < n)
    (h : (a + b) % n = (a + c) % n) : b = c := by
  have hn : 0 < n := Nat.zero_lt_of_lt hb
  rw [← Nat.mod_add_mod a n b, ← Nat.mod_add_mod a n c,
    mod_add_eq_of_lt (Nat.mod_lt a hn) hb, mod_add_eq_of_lt (Nat.mod_lt a hn) hc] at h
  split_ifs at h <;> omega

/-- Verification that the standard cyclic-shift formula defines an `l × m` Sudoku. -/
lemma isSudoku_standard (l m : ℕ) :
    IsSudoku l m fun i j : Fin (l * m) ↦
      ⟨((i.val % l) * m + i.val / l + j.val) % (l * m),
        Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
  rw [isSudoku_iff_injective]
  refine ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_, fun k p q h ↦ ?_⟩
  · have hv := congrArg Fin.val h
    dsimp only at hv
    exact Fin.ext (mod_eq_mod_add_cancel j₁.isLt j₂.isLt hv)
  · have hl : 0 < l := pos_left_of_fin_mul i₁
    have hm : 0 < m := pos_right_of_fin_mul i₁
    have hdiv₁ : i₁.val / l < m := Nat.div_lt_of_lt_mul i₁.isLt
    have hdiv₂ : i₂.val / l < m := Nat.div_lt_of_lt_mul i₂.isLt
    have hs₁ : (i₁.val % l) * m + i₁.val / l < l * m := mod_mul_add_lt_of_lt hl hdiv₁
    have hs₂ : (i₂.val % l) * m + i₂.val / l < l * m := mod_mul_add_lt_of_lt hl hdiv₂
    have hv := congrArg Fin.val h
    dsimp only at hv
    rw [add_comm _ j.val, add_comm _ j.val] at hv
    have hs := mod_eq_mod_add_cancel hs₁ hs₂ hv
    have hmod_eq : i₁.val % l = i₂.val % l := by
      have hd := congrArg (· / m) hs
      rwa [mul_comm (i₁.val % l) m, Nat.mul_add_div hm, Nat.div_eq_of_lt hdiv₁, add_zero,
        mul_comm (i₂.val % l) m, Nat.mul_add_div hm, Nat.div_eq_of_lt hdiv₂, add_zero] at hd
    have hdiv_eq : i₁.val / l = i₂.val / l := by
      have hrm := congrArg (· % m) hs
      rwa [mul_comm (i₁.val % l) m, Nat.mul_add_mod, Nat.mod_eq_of_lt hdiv₁,
        mul_comm (i₂.val % l) m, Nat.mul_add_mod, Nat.mod_eq_of_lt hdiv₂] at hrm
    ext
    rw [← Nat.div_add_mod i₁.val l, ← Nat.div_add_mod i₂.val l, hdiv_eq, hmod_eq]
  · rcases p with ⟨p₁, p₂⟩
    rcases q with ⟨q₁, q₂⟩
    have hl : 0 < l := Nat.zero_lt_of_lt p₁.isLt
    have hm : 0 < m := Nat.zero_lt_of_lt p₂.isLt
    have hv := congrArg Fin.val h
    simp only [sudokuBlockCell_fst, sudokuBlockCell_snd] at hv
    rw [mul_comm (k.val / l) l, Nat.mul_add_mod, Nat.mod_eq_of_lt p₁.isLt,
      Nat.mul_add_div hl, Nat.div_eq_of_lt p₁.isLt, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt q₁.isLt,
      Nat.mul_add_div hl, Nat.div_eq_of_lt q₁.isLt, add_zero] at hv
    have hrearr : ∀ a b c d : ℕ, a * m + b + (c * m + d) = (b + c * m) + (a * m + d) := by
      intros; ring
    rw [hrearr p₁.val (k.val / l) (k.val % l) p₂.val, hrearr q₁.val (k.val / l)
        (k.val % l) q₂.val] at hv
    have hp_lt : p₁.val * m + p₂.val < l * m := by
      have hp1 : p₁.val + 1 ≤ l := p₁.isLt
      have hmul : (p₁.val + 1) * m ≤ l * m := Nat.mul_le_mul_right m hp1
      rw [Nat.add_one_mul] at hmul
      exact lt_of_lt_of_le (Nat.add_lt_add_left p₂.isLt _) hmul
    have hq_lt : q₁.val * m + q₂.val < l * m := by
      have hq1 : q₁.val + 1 ≤ l := q₁.isLt
      have hmul : (q₁.val + 1) * m ≤ l * m := Nat.mul_le_mul_right m hq1
      rw [Nat.add_one_mul] at hmul
      exact lt_of_lt_of_le (Nat.add_lt_add_left q₂.isLt _) hmul
    have hpq := mod_eq_mod_add_cancel hp_lt hq_lt hv
    have h1 : p₁.val = q₁.val := by
      have hd := congrArg (· / m) hpq
      rwa [mul_comm p₁.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt p₂.isLt, add_zero,
        mul_comm q₁.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt q₂.isLt, add_zero] at hd
    have h2 : p₂.val = q₂.val := by
      have hrm := congrArg (· % m) hpq
      rwa [mul_comm p₁.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt p₂.isLt,
        mul_comm q₁.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt q₂.isLt] at hrm
    ext <;> assumption

/-- The standard cyclic-shift `l × m` Sudoku on `Fin (l * m)`, with `(i, j)`-entry
`((i.1 % l) * m + i.1 / l + j.1) % (l * m)`. -/
def standard (l m : ℕ) : Sudoku l m where
  toFun i j :=
    ⟨((i.val % l) * m + i.val / l + j.val) % (l * m), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  isSudoku' := isSudoku_standard l m

/-- Definitional unfolding of `Sudoku.standard`. -/
theorem standard_def (l m : ℕ) :
    Sudoku.standard l m =
      ⟨fun i j ↦ ⟨((i.val % l) * m + i.val / l + j.val) % (l * m),
        Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩, isSudoku_standard l m⟩ := by rfl

/-- Evaluating `Sudoku.standard l m` at `(i, j)` returns
`⟨((i.1 % l) * m + i.1 / l + j.1) % (l * m), ...⟩`. -/
@[simp, grind =] theorem standard_apply (l m : ℕ) (i j : Fin (l * m)) :
    Sudoku.standard l m i j =
      ⟨((i.val % l) * m + i.val / l +
          j.val) % (l * m), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
  rfl

/-- Every `l × m` Sudoku type `Sudoku l m` is inhabited by `Sudoku.standard l m`. -/
instance instNonempty (l m : ℕ) : Nonempty (Sudoku l m) :=
  ⟨Sudoku.standard l m⟩

end Standard

end Sudoku

/-! ### Partial Sudoku grids -/

section PartialSudoku

/-- A partial `(l * m) × (l * m)` grid `P : Fin (l * m) → Fin (l * m) → Option (Fin (l * m))` is
a partial `l × m` Sudoku when `P` is a partial Latin square and no filled symbol appears twice in
the same `l × m` block. -/
def IsPartialSudoku (l m : ℕ)
    (P : Fin (l * m) → Fin (l * m) → Option (Fin (l * m))) : Prop :=
  IsPartialLatinSquare P ∧
    ∀ (k : Fin (l * m)) (p₁ p₂ : Fin l × Fin m) (s : Fin (l * m)),
      P (sudokuBlockCell l m k p₁).1 (sudokuBlockCell l m k p₁).2 = some s →
      P (sudokuBlockCell l m k p₂).1 (sudokuBlockCell l m k p₂).2 = some s →
      p₁ = p₂

/-- Definitional unfolding of `IsPartialSudoku`. -/
theorem isPartialSudoku_def (l m : ℕ)
    (P : Fin (l * m) → Fin (l * m) → Option (Fin (l * m))) :
    IsPartialSudoku l m P =
      (IsPartialLatinSquare P ∧
        ∀ (k : Fin (l * m)) (p₁ p₂ : Fin l × Fin m) (s : Fin (l * m)),
          P (sudokuBlockCell l m k p₁).1 (sudokuBlockCell l m k p₁).2 = some s →
          P (sudokuBlockCell l m k p₂).1 (sudokuBlockCell l m k p₂).2 = some s →
          p₁ = p₂) := by
  rfl

/-- Characterization of `IsPartialSudoku l m P` by `IsPartialLatinSquare P` and block uniqueness of
filled entries. -/
@[grind =]
theorem isPartialSudoku_iff {l m : ℕ} {P : Fin (l * m) → Fin (l * m) → Option (Fin (l * m))} :
    IsPartialSudoku l m P ↔
      IsPartialLatinSquare P ∧
        ∀ (k : Fin (l * m)) (p₁ p₂ : Fin l × Fin m) (s : Fin (l * m)),
          P (sudokuBlockCell l m k p₁).1 (sudokuBlockCell l m k p₁).2 = some s →
          P (sudokuBlockCell l m k p₂).1 (sudokuBlockCell l m k p₂).2 = some s →
          p₁ = p₂ :=
  Iff.rfl

/-- Every partial `l × m` Sudoku is a partial Latin square. -/
theorem IsPartialSudoku.isPartialLatinSquare {l m : ℕ}
    {P : Fin (l * m) → Fin (l * m) → Option (Fin (l * m))} (hP : IsPartialSudoku l m P) :
    IsPartialLatinSquare P :=
  hP.1

/-- The completely empty `Option`-valued grid on `Fin (l * m)` is a partial `l × m` Sudoku. -/
theorem isPartialSudoku_none (l m : ℕ) :
    IsPartialSudoku l m (fun _ _ ↦ none) :=
  ⟨isPartialLatinSquare_none, fun _ _ _ _ h _ ↦ nomatch h⟩

/-- Viewing a bundled `Sudoku l m` as an `Option`-valued grid yields a partial `l × m` Sudoku. -/
theorem Sudoku.isPartialSudoku_some {l m : ℕ} (S : Sudoku l m) :
    IsPartialSudoku l m (fun i j ↦ some (S i j)) := by
  refine ⟨S.toLatinSquare.isLatinRectangle.isPartialLatinSquare_some, fun k _ _ _ h₁ h₂ ↦ ?_⟩
  exact (S.isSudoku.block_bijective k).injective
    ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)

/-- Any partial grid `P` extended by an unbundled `l × m` Sudoku `S` is a partial `l × m`
Sudoku. -/
theorem IsPartialSudoku.of_partialExtends {l m : ℕ}
    {P : Fin (l * m) → Fin (l * m) → Option (Fin (l * m))}
    {S : Fin (l * m) → Fin (l * m) → Fin (l * m)}
    (hExt : PartialExtends P S) (hS : IsSudoku l m S) : IsPartialSudoku l m P := by
  rw [isPartialSudoku_iff, isPartialLatinSquare_iff]
  rw [partialExtends_iff] at hExt
  refine ⟨⟨fun r c₁ c₂ s h₁ h₂ ↦ (hS.row_bijective r).injective
      ((hExt r c₁ s h₁).trans (hExt r c₂ s h₂).symm),
    fun c r₁ r₂ s h₁ h₂ ↦ (hS.col_bijective c).injective
      ((hExt r₁ c s h₁).trans (hExt r₂ c s h₂).symm)⟩,
    fun k p₁ p₂ s h₁ h₂ ↦ (hS.block_bijective k).injective
      ((hExt _ _ s h₁).trans (hExt _ _ s h₂).symm)⟩

/-- Any partial grid `P` extended by a bundled `Sudoku l m` is a partial `l × m` Sudoku. -/
theorem PartialExtends.isPartialSudoku {l m : ℕ}
    {P : Fin (l * m) → Fin (l * m) → Option (Fin (l * m))} {S : Sudoku l m}
    (hExt : PartialExtends P S) : IsPartialSudoku l m P :=
  IsPartialSudoku.of_partialExtends hExt S.isSudoku

end PartialSudoku

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Standard `3 × 3` Sudoku grids (`Sudoku 3 3`) form a nontrivial type with at least two
distinct elements. -/
instance Sudoku.instNontrivialThree : Nontrivial (Sudoku 3 3) := by
  let S₀ : Sudoku 3 3 := Sudoku.standard 3 3
  let σ : Equiv.Perm (Fin (3 * 3)) := Equiv.swap 0 1
  let S₁ : Sudoku 3 3 :=
    { toFun := fun i j ↦ σ (S₀ i j)
      isSudoku' :=
        ⟨⟨fun i ↦ σ.bijective.comp (S₀.isSudoku.row_bijective i),
          fun j ↦ σ.bijective.comp (S₀.isSudoku.col_bijective j)⟩,
         fun k ↦ σ.bijective.comp (S₀.isSudoku.block_bijective k)⟩ }
  refine ⟨⟨S₀, S₁, fun h ↦ ?_⟩⟩
  have h00 := congrArg Fin.val (congrFun (congrFun (congrArg Sudoku.toFun h) 0) 0)
  revert h00
  decide

/-- Positive and negative separation witnesses for `IsSudoku 2 2`: `Sudoku.standard 2 2` is a
`2 × 2` Sudoku, whereas `LatinSquare.add (Fin (2 * 2))` is a Latin square that is not a `2 × 2`
Sudoku. -/
theorem exists_isSudoku_and_not_two :
    (∃ S : Fin (2 * 2) → Fin (2 * 2) → Fin (2 * 2), IsSudoku 2 2 S) ∧
      ∃ L : Fin (2 * 2) → Fin (2 * 2) → Fin (2 * 2), IsLatinSquare L ∧ ¬ IsSudoku 2 2 L := by
  refine ⟨⟨Sudoku.standard 2 2, (Sudoku.standard 2 2).isSudoku⟩,
    ⟨LatinSquare.add (Fin (2 * 2)), (LatinSquare.add (Fin (2 * 2))).isLatinSquare, fun h ↦ ?_⟩⟩
  have hinj := (h.block_bijective 0).injective
  have heq : ((0 : Fin 2), (1 : Fin 2)) = (1, 0) := by
    apply hinj
    decide
  exact absurd (congrArg Prod.fst heq) (by decide)

/-- Positive and negative separation witnesses for `IsPartialSudoku 2 2`, including a partial Latin
square that violates `2 × 2` block uniqueness. -/
theorem exists_isPartialSudoku_and_not_two :
    (∃ P : Fin (2 * 2) → Fin (2 * 2) → Option (Fin (2 * 2)),
        P 0 0 = some 0 ∧ P 0 1 = none ∧ IsPartialSudoku 2 2 P) ∧
      ∃ P : Fin (2 * 2) → Fin (2 * 2) → Option (Fin (2 * 2)),
        IsPartialLatinSquare P ∧ ¬ IsPartialSudoku 2 2 P := by
  refine ⟨⟨fun r c ↦ if r = 0 ∧ c = 0 then some 0 else none, by simp, by decide,
      PartialExtends.isPartialSudoku (S := Sudoku.standard 2 2) ?_⟩,
    ⟨fun r c ↦ if (r = 0 ∧ c = 1) ∨ (r = 1 ∧ c = 0) then some 0 else none,
      ⟨fun r c₁ c₂ s h₁ h₂ ↦ ?_, fun c r₁ r₂ s h₁ h₂ ↦ ?_⟩, fun h ↦ ?_⟩⟩
  · rw [partialExtends_iff]
    intro r c s h
    split_ifs at h with hrc
    obtain ⟨rfl, rfl⟩ := hrc
    cases Option.some.inj h
    rfl
  · dsimp only at h₁ h₂
    split_ifs at h₁ h₂ with hc₁ hc₂
    rcases hc₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc₂ with ⟨h0, rfl⟩ | ⟨h1, rfl⟩ <;>
      first | rfl | exact absurd h0 (by decide) | exact absurd h1 (by decide)
  · dsimp only at h₁ h₂
    split_ifs at h₁ h₂ with hr₁ hr₂
    rcases hr₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr₂ with ⟨rfl, h1⟩ | ⟨rfl, h0⟩ <;>
      first | rfl | exact absurd h1 (by decide) | exact absurd h0 (by decide)
  · have heq := h.2 0 (0, 1) (1, 0) 0 (by decide) (by decide)
    exact absurd (congrArg Prod.fst heq) (by decide)

end Witnesses

end PaperLib
