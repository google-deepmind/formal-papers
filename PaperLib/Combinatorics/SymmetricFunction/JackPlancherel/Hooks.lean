module

public import PaperLib.Combinatorics.SymmetricFunction.JackPlancherel.CornerInterlacing
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Combinatorics.Young.HookLength.Erase
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Homogenized Jack Hook Lengths and the Jack–Plancherel Weight

This module develops homogenized upper and lower Jack hook lengths and the homogenized
Jack–Plancherel weight on `YoungDiagram`:

1. **Homogenized Jack hook lengths** (`PaperLib.YoungDiagram.upperHookLength`,
   `PaperLib.YoungDiagram.lowerHookLength`): $h^*_\mu(c) = u\,\ell_\mu(c) + v(a_\mu(c) + 1)$ and
   $h_*^\mu(c) = u(\ell_\mu(c) + 1) + v\,a_\mu(c)$ over any `Semiring`, specializing to
   `YoungDiagram.hookLength` at $(1, 1)$, swapping under `transpose`, and evaluating to $(v, u)$
   at corners.
2. **Pointwise corner-erasure formulas**: exact arm, leg, and upper/lower hook-length shifts
   between `μ.erase c` and `μ` for a corner `c` across row `c.1`, column `c.2`, and exterior
   cells, with constant-`colLen` / `rowLen` shifts and signed `Ring` formulas.
3. **Homogenized Jack–Plancherel weight and plateau telescoping**
   (`PaperLib.YoungDiagram.jackPlancherelWeight`, `PaperLib.YoungDiagram.jackRatioFactor`):
   $w_{\mathrm{Jack}}(u, v; \mu) = \bigl(\prod_{c \in \mu} h^*_\mu(c) h_*^\mu(c)\bigr)^{-1}$ over
   any `Semifield`, transposition duality, nonvanishing when $p u + q v \neq 0$ on
   $\mathbb{N}^2 \setminus \{(0, 0)\}$ (including ordered fields with $u, v > 0$),
   corner-erasure ratio reduction, and
   `PaperLib.YoungDiagram.jackPlancherelWeight_div_eq_prod_corners`.
4. **Bivariate rational function indeterminates and `(3, 2)` benchmark**: `ℤ`-linear independence
   of $X_0, X_1$ in `MvPolynomial (Fin 2) K` and `FractionRing (MvPolynomial (Fin 2) K)` for
   `CharZero K`, plus explicit hook and weight evaluations on `μ = (3, 2)`.

## Main declarations

- `PaperLib.YoungDiagram.upperHookLength`, `PaperLib.YoungDiagram.lowerHookLength`,
  `PaperLib.YoungDiagram.upperHookLength_one_one`, `PaperLib.YoungDiagram.lowerHookLength_one_one`,
  `PaperLib.YoungDiagram.upperHookLength_transpose`,
  `PaperLib.YoungDiagram.lowerHookLength_transpose`,
  `PaperLib.YoungDiagram.map_upperHookLength`, `PaperLib.YoungDiagram.map_lowerHookLength`,
  `PaperLib.YoungDiagram.IsCorner.upperHookLength_eq`,
  `PaperLib.YoungDiagram.IsCorner.lowerHookLength_eq`,
  `PaperLib.YoungDiagram.upperHookLength_of_mem`, `PaperLib.YoungDiagram.lowerHookLength_of_mem`.
- `PaperLib.YoungDiagram.IsCorner.upperHookLength_erase_of_same_row`,
  `PaperLib.YoungDiagram.IsCorner.lowerHookLength_erase_of_same_row`,
  `PaperLib.YoungDiagram.IsCorner.upperHookLength_erase_of_same_col`,
  `PaperLib.YoungDiagram.IsCorner.lowerHookLength_erase_of_same_col`,
  `PaperLib.YoungDiagram.IsCorner.upperHookLength_erase_of_ne_row_of_ne_col`,
  `PaperLib.YoungDiagram.IsCorner.lowerHookLength_erase_of_ne_row_of_ne_col`.
- `PaperLib.YoungDiagram.jackPlancherelWeight`, `PaperLib.YoungDiagram.jackPlancherelWeight_bot`,
  `PaperLib.YoungDiagram.jackPlancherelWeight_transpose`,
  `PaperLib.YoungDiagram.jackPlancherelWeight_ne_zero_of_linearIndep`,
  `PaperLib.YoungDiagram.jackPlancherelWeight_ne_zero_of_pos`,
  `PaperLib.YoungDiagram.IsCorner.jackPlancherelWeight_div_erase_sub`,
  `PaperLib.YoungDiagram.jackRatioFactor`, `PaperLib.YoungDiagram.jackRatioFactor_ne_zero`,
  `PaperLib.YoungDiagram.jackPlancherelWeight_div_eq_prod_corners`,
  `PaperLib.YoungDiagram.jackPlancherelWeight_div_eq_prod_corners_of_pos`.
- `PaperLib.JackPlancherel.mvPolynomial_intCast_mul_X_add_eq_zero_iff`,
  `PaperLib.JackPlancherel.fractionRing_mvPolynomial_intCast_mul_X_add_eq_zero_iff`,
  `PaperLib.JackPlancherel.fractionRing_mvPolynomial_intCast_mul_X_sub_eq_zero_iff`,
  `PaperLib.JackPlancherel.fractionRing_mvPolynomial_natCast_mul_X_add_ne_zero`,
  `PaperLib.JackPlancherel.natLinearIndep_of_pos`,
  `PaperLib.YoungDiagram.jackPlancherelWeight_fractionRing_mvPolynomial_ne_zero`,
  `PaperLib.YoungDiagram.jackPlancherelWeight_three_two`,
  `PaperLib.YoungDiagram.jackPlancherelWeight_one_one_three_two`.

## References

- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995. DOI: `10.1093/oso/9780198534891.001.0001`.
- R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. **77**
  (1989), 76–115. DOI: `10.1016/0001-8708(89)90015-7`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999.
  DOI: `10.1017/cbo9780511609589`.
- S. V. Kerov, *Anisotropic Young diagrams and Jack symmetric functions*, Funct. Anal. Appl.
  **34** (2000), 41–51. DOI: `10.1007/bf02467066`.
* Kyla Pohl, Ben Young, *Jack combinatorics of the equivariant edge measure*, arXiv:2410.03912
  (2024) (source licensed under CC BY 4.0).
-/

public section

open YoungDiagram

namespace PaperLib.YoungDiagram

/-! ### Homogenized upper and lower Jack hook lengths -/

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S]

/-- The **homogenized upper Jack hook length** $h^*_\mu(c) = u \cdot \ell_\mu(c) + v (a_\mu(c) + 1)$
of a cell `c` in a Young diagram `μ` with parameters `u v : R`. -/
@[expose] def upperHookLength (u v : R) (μ : YoungDiagram) (c : ℕ × ℕ) : R :=
  u * (μ.legLength c : R) + v * ((μ.armLength c + 1 : ℕ) : R)

/-- The **homogenized lower Jack hook length** $h_*^\mu(c) = u (\ell_\mu(c) + 1) + v \cdot a_\mu(c)$
of a cell `c` in a Young diagram `μ` with parameters `u v : R`. -/
@[expose] def lowerHookLength (u v : R) (μ : YoungDiagram) (c : ℕ × ℕ) : R :=
  u * ((μ.legLength c + 1 : ℕ) : R) + v * (μ.armLength c : R)

/-- Defining formula for `PaperLib.YoungDiagram.upperHookLength`. -/
theorem upperHookLength_def (u v : R) (μ : YoungDiagram) (c : ℕ × ℕ) :
    upperHookLength u v μ c = u * (μ.legLength c : R) + v * ((μ.armLength c + 1 : ℕ) : R) := by
  rfl

/-- Defining formula for `PaperLib.YoungDiagram.lowerHookLength`. -/
theorem lowerHookLength_def (u v : R) (μ : YoungDiagram) (c : ℕ × ℕ) :
    lowerHookLength u v μ c = u * ((μ.legLength c + 1 : ℕ) : R) + v * (μ.armLength c : R) := by
  rfl

/-- At `u = 1` and `v = 1`, the upper Jack hook length specializes to `μ.hookLength c`. -/
@[simp, grind =]
theorem upperHookLength_one_one (μ : YoungDiagram) (c : ℕ × ℕ) :
    upperHookLength (1 : R) 1 μ c = (μ.hookLength c : R) := by
  rw [upperHookLength_def, hookLength_def]; push_cast; simp only [one_mul]
  rw [add_comm (μ.legLength c : R), add_assoc, add_comm (1 : R), ← add_assoc]

/-- At `u = 1` and `v = 1`, the lower Jack hook length specializes to `μ.hookLength c`. -/
@[simp, grind =]
theorem lowerHookLength_one_one (μ : YoungDiagram) (c : ℕ × ℕ) :
    lowerHookLength (1 : R) 1 μ c = (μ.hookLength c : R) := by
  rw [lowerHookLength_def, hookLength_def]; push_cast; simp only [one_mul]
  rw [add_comm ((μ.legLength c : R) + 1), ← add_assoc]

/-- At `u = 0` and `v = 0`, the upper Jack hook length vanishes. -/
@[simp, grind =]
theorem upperHookLength_zero_zero (μ : YoungDiagram) (c : ℕ × ℕ) :
    upperHookLength (0 : R) 0 μ c = 0 := by simp [upperHookLength_def]

/-- At `u = 0` and `v = 0`, the lower Jack hook length vanishes. -/
@[simp, grind =]
theorem lowerHookLength_zero_zero (μ : YoungDiagram) (c : ℕ × ℕ) :
    lowerHookLength (0 : R) 0 μ c = 0 := by simp [lowerHookLength_def]

/-- Left homogeneity of `PaperLib.YoungDiagram.upperHookLength` with respect to `(u, v)`. -/
theorem mul_upperHookLength (r u v : R) (μ : YoungDiagram) (c : ℕ × ℕ) :
    r * upperHookLength u v μ c = upperHookLength (r * u) (r * v) μ c := by
  simp only [upperHookLength_def, mul_add, mul_assoc]

/-- Left homogeneity of `PaperLib.YoungDiagram.lowerHookLength` with respect to `(u, v)`. -/
theorem mul_lowerHookLength (r u v : R) (μ : YoungDiagram) (c : ℕ × ℕ) :
    r * lowerHookLength u v μ c = lowerHookLength (r * u) (r * v) μ c := by
  simp only [lowerHookLength_def, mul_add, mul_assoc]

/-- Transposing `μ` swaps upper and lower Jack hook lengths while swapping `(u, v)` and `c`. -/
@[simp, grind =]
theorem upperHookLength_transpose (u v : R) (μ : YoungDiagram) (c : ℕ × ℕ) :
    upperHookLength u v μ.transpose c = lowerHookLength v u μ c.swap := by
  rw [upperHookLength_def, lowerHookLength_def, legLength_transpose, armLength_transpose, add_comm]

/-- Transposing `μ` swaps lower and upper Jack hook lengths while swapping `(u, v)` and `c`. -/
@[simp, grind =]
theorem lowerHookLength_transpose (u v : R) (μ : YoungDiagram) (c : ℕ × ℕ) :
    lowerHookLength u v μ.transpose c = upperHookLength v u μ c.swap := by
  rw [lowerHookLength_def, upperHookLength_def, legLength_transpose, armLength_transpose, add_comm]

/-- Ring homomorphisms preserve `PaperLib.YoungDiagram.upperHookLength`. -/
@[simp, grind =]
theorem map_upperHookLength {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (u v : R) (μ : YoungDiagram) (c : ℕ × ℕ) :
    f (upperHookLength u v μ c) = upperHookLength (f u) (f v) μ c := by simp [upperHookLength_def]

/-- Ring homomorphisms preserve `PaperLib.YoungDiagram.lowerHookLength`. -/
@[simp, grind =]
theorem map_lowerHookLength {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (u v : R) (μ : YoungDiagram) (c : ℕ × ℕ) :
    f (lowerHookLength u v μ c) = lowerHookLength (f u) (f v) μ c := by simp [lowerHookLength_def]

/-- A cell `c` is a corner of `μ` if and only if `c ∈ μ` and its arm and leg lengths vanish. -/
theorem isCorner_iff_armLength_and_legLength_eq_zero (μ : YoungDiagram) (c : ℕ × ℕ) :
    μ.IsCorner c ↔ c ∈ μ ∧ μ.armLength c = 0 ∧ μ.legLength c = 0 := by
  rw [isCorner_def, armLength_eq_zero_iff, legLength_eq_zero_iff]

namespace IsCorner

/-- A corner of `μ` has arm length `0`. -/
theorem armLength_eq_zero {μ : YoungDiagram} {c : ℕ × ℕ} (h : μ.IsCorner c) :
    μ.armLength c = 0 := armLength_eq_zero_iff.mpr h.right_notMem

/-- A corner of `μ` has leg length `0`. -/
theorem legLength_eq_zero {μ : YoungDiagram} {c : ℕ × ℕ} (h : μ.IsCorner c) :
    μ.legLength c = 0 := legLength_eq_zero_iff.mpr h.below_notMem

/-- At any corner `c` of `μ`, the upper Jack hook length equals `v`. -/
theorem upperHookLength_eq {u v : R} {μ : YoungDiagram} {c : ℕ × ℕ} (h : μ.IsCorner c) :
    upperHookLength u v μ c = v := by
  simp [upperHookLength_def, armLength_eq_zero h, legLength_eq_zero h]

/-- At any corner `c` of `μ`, the lower Jack hook length equals `u`. -/
theorem lowerHookLength_eq {u v : R} {μ : YoungDiagram} {c : ℕ × ℕ} (h : μ.IsCorner c) :
    lowerHookLength u v μ c = u := by
  simp [lowerHookLength_def, armLength_eq_zero h, legLength_eq_zero h]

end IsCorner

end Semiring

section OrderedSemiringPos

variable {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]

/-- Over a strict ordered semiring `R`, `0 ≤ u` and `0 < v` yield `0 < upperHookLength u v μ c`.
-/
theorem upperHookLength_pos {u v : R} (hu : 0 ≤ u) (hv : 0 < v)
    (μ : YoungDiagram) (c : ℕ × ℕ) : 0 < upperHookLength u v μ c := by
  rw [upperHookLength_def]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hu (Nat.cast_nonneg _))
    (mul_pos hv (Nat.cast_pos.mpr (Nat.succ_pos _)))

/-- Over a strict ordered semiring `R`, `0 < u` and `0 ≤ v` yield `0 < lowerHookLength u v μ c`.
-/
theorem lowerHookLength_pos {u v : R} (hu : 0 < u) (hv : 0 ≤ v)
    (μ : YoungDiagram) (c : ℕ × ℕ) : 0 < lowerHookLength u v μ c := by
  rw [lowerHookLength_def]
  exact add_pos_of_pos_of_nonneg (mul_pos hu (Nat.cast_pos.mpr (Nat.succ_pos _)))
    (mul_nonneg hv (Nat.cast_nonneg _))

end OrderedSemiringPos

/-! ### Pointwise corner-erasure formulas -/

namespace IsCorner

section ErasureSemiring

variable {R : Type*} [Semiring R] {u v : R} {μ : YoungDiagram} {c d : ℕ × ℕ} {i j : ℕ}

/-- Erasing a corner `c` leaves unchanged the arm length of any cell outside row `c.1`. -/
theorem armLength_erase_of_ne_row (hc : μ.IsCorner c) (hrow : d.1 ≠ c.1) :
    (μ.erase c).armLength d = μ.armLength d := by simp [armLength_def, hc.rowLen_erase, hrow.symm]

/-- Erasing a corner `c` leaves unchanged the leg length of any cell outside column `c.2`. -/
theorem legLength_erase_of_ne_col (hc : μ.IsCorner c) (hcol : d.2 ≠ c.2) :
    (μ.erase c).legLength d = μ.legLength d := by simp [legLength_def, hc.colLen_erase, hcol.symm]

/-- Erasing a corner `c` preserves `upperHookLength` outside row `c.1` and column `c.2`. -/
theorem upperHookLength_erase_of_ne_row_of_ne_col (hc : μ.IsCorner c)
    (hrow : d.1 ≠ c.1) (hcol : d.2 ≠ c.2) :
    upperHookLength u v (μ.erase c) d = upperHookLength u v μ d := by
  simp [upperHookLength_def, armLength_erase_of_ne_row hc hrow, legLength_erase_of_ne_col hc hcol]

/-- Erasing a corner `c` preserves `lowerHookLength` outside row `c.1` and column `c.2`. -/
theorem lowerHookLength_erase_of_ne_row_of_ne_col (hc : μ.IsCorner c)
    (hrow : d.1 ≠ c.1) (hcol : d.2 ≠ c.2) :
    lowerHookLength u v (μ.erase c) d = lowerHookLength u v μ d := by
  simp [lowerHookLength_def, armLength_erase_of_ne_row hc hrow, legLength_erase_of_ne_col hc hcol]

/-- Every cell of `μ.erase c` lying in row `c.1` sits strictly to the left of `c`. -/
theorem snd_lt_of_mem_erase_of_same_row (hc : μ.IsCorner c) (hd : d ∈ μ.erase c)
    (hrow : d.1 = c.1) : d.2 < c.2 := by
  have hdmem := mem_iff_lt_rowLen.mp (mem_of_mem_erase hd)
  have hsnd : d.2 ≠ c.2 := fun hsnd ↦ (hc.mem_erase_iff.mp hd).2 (Prod.ext hrow hsnd)
  rw [hrow, hc.rowLen_eq_snd_add_one] at hdmem; omega

/-- Every cell `(c.1, j)` strictly to the left of a corner `c` (`j < c.2`) lies in `μ.erase c`. -/
theorem mem_erase_of_lt_snd (hc : μ.IsCorner c) (hj : j < c.2) : (c.1, j) ∈ μ.erase c :=
  hc.mem_erase_iff.mpr ⟨mem_iff_lt_rowLen.mpr
    (by rw [hc.rowLen_eq_snd_add_one]; omega), fun h ↦ hj.ne (congrArg Prod.snd h)⟩

/-- For `j < c.2`, the arm length of `(c.1, j)` in `μ` is `c.2 - j`. -/
theorem armLength_of_lt_snd (hc : μ.IsCorner c) (hj : j < c.2) :
    μ.armLength (c.1, j) = c.2 - j := by rw [armLength_def, hc.rowLen_eq_snd_add_one]; omega

/-- For `j < c.2`, the arm length of `(c.1, j)` in `μ.erase c` is `c.2 - 1 - j`. -/
theorem armLength_erase_of_lt_snd (hc : μ.IsCorner c) (hj : j < c.2) :
    (μ.erase c).armLength (c.1, j) = c.2 - 1 - j := by
  simp only [armLength_def, hc.rowLen_erase, ↓reduceIte, hc.rowLen_eq_snd_add_one]; omega

/-- For `j < c.2`, erasing the corner `c` preserves the leg length of `(c.1, j)`. -/
theorem legLength_erase_of_lt_snd (hc : μ.IsCorner c) (hj : j < c.2) :
    (μ.erase c).legLength (c.1, j) = μ.legLength (c.1, j) := legLength_erase_of_ne_col hc hj.ne

/-- Erasing a corner `c` decreases by `1` the arm length of every surviving cell in row `c.1`. -/
theorem armLength_erase_of_same_row (hc : μ.IsCorner c) (hd : d ∈ μ.erase c)
    (hrow : d.1 = c.1) : (μ.erase c).armLength d + 1 = μ.armLength d := by
  have hj := snd_lt_of_mem_erase_of_same_row hc hd hrow
  obtain ⟨r, j⟩ := d; subst hrow
  rw [armLength_erase_of_lt_snd hc hj, armLength_of_lt_snd hc hj]; omega

/-- Erasing a corner `c` preserves the leg length of every surviving cell in row `c.1`. -/
theorem legLength_erase_of_same_row (hc : μ.IsCorner c) (hd : d ∈ μ.erase c)
    (hrow : d.1 = c.1) : (μ.erase c).legLength d = μ.legLength d :=
  legLength_erase_of_ne_col hc (snd_lt_of_mem_erase_of_same_row hc hd hrow).ne

/-- Erasing a corner `c` decreases by `v` the upper Jack hook length of cells in row `c.1`. -/
theorem upperHookLength_erase_of_same_row (hc : μ.IsCorner c) (hd : d ∈ μ.erase c)
    (hrow : d.1 = c.1) : upperHookLength u v (μ.erase c) d + v = upperHookLength u v μ d := by
  rw [upperHookLength_def, upperHookLength_def, legLength_erase_of_same_row hc hd hrow,
    armLength_erase_of_same_row hc hd hrow]
  push_cast; rw [mul_add, mul_one, add_assoc]

/-- Erasing a corner `c` decreases by `v` the lower Jack hook length of cells in row `c.1`. -/
theorem lowerHookLength_erase_of_same_row (hc : μ.IsCorner c) (hd : d ∈ μ.erase c)
    (hrow : d.1 = c.1) : lowerHookLength u v (μ.erase c) d + v = lowerHookLength u v μ d := by
  rw [lowerHookLength_def, lowerHookLength_def, legLength_erase_of_same_row hc hd hrow,
    ← armLength_erase_of_same_row hc hd hrow]
  push_cast; simp only [mul_add, mul_one, add_assoc]

/-- Along `j < c.2` with `μ.colLen (j + 1) = μ.colLen j`, `upperHookLength` in `μ.erase c` at
`(c.1, j)` equals `upperHookLength` in `μ` at `(c.1, j + 1)`. -/
theorem upperHookLength_erase_eq_succ_col (hc : μ.IsCorner c) (hj : j < c.2)
    (hcol : μ.colLen (j + 1) = μ.colLen j) :
    upperHookLength u v (μ.erase c) (c.1, j) = upperHookLength u v μ (c.1, j + 1) := by
  rw [upperHookLength_def, upperHookLength_def,
    show (μ.erase c).armLength (c.1, j) = μ.armLength (c.1, j + 1) by
      rw [armLength_erase_of_lt_snd hc hj, armLength_def, hc.rowLen_eq_snd_add_one]; omega,
    show (μ.erase c).legLength (c.1, j) = μ.legLength (c.1, j + 1) by
      rw [legLength_erase_of_lt_snd hc hj, legLength_def, legLength_def, hcol]]

/-- Along `j < c.2` with `μ.colLen (j + 1) = μ.colLen j`, `lowerHookLength` in `μ.erase c` at
`(c.1, j)` equals `lowerHookLength` in `μ` at `(c.1, j + 1)`. -/
theorem lowerHookLength_erase_eq_succ_col (hc : μ.IsCorner c) (hj : j < c.2)
    (hcol : μ.colLen (j + 1) = μ.colLen j) :
    lowerHookLength u v (μ.erase c) (c.1, j) = lowerHookLength u v μ (c.1, j + 1) := by
  rw [lowerHookLength_def, lowerHookLength_def,
    show (μ.erase c).armLength (c.1, j) = μ.armLength (c.1, j + 1) by
      rw [armLength_erase_of_lt_snd hc hj, armLength_def, hc.rowLen_eq_snd_add_one]; omega,
    show (μ.erase c).legLength (c.1, j) = μ.legLength (c.1, j + 1) by
      rw [legLength_erase_of_lt_snd hc hj, legLength_def, legLength_def, hcol]]

private theorem transpose_swap (hc : μ.IsCorner c) : μ.transpose.IsCorner c.swap :=
  isCorner_transpose.mpr hc

private theorem mem_erase_transpose_swap (hd : d ∈ μ.erase c) :
    d.swap ∈ μ.transpose.erase c.swap := by simpa using hd

/-- Every cell of `μ.erase c` lying in column `c.2` sits strictly above `c`. -/
theorem fst_lt_of_mem_erase_of_same_col (hc : μ.IsCorner c) (hd : d ∈ μ.erase c)
    (hcol : d.2 = c.2) : d.1 < c.1 :=
  snd_lt_of_mem_erase_of_same_row (transpose_swap hc) (mem_erase_transpose_swap hd) hcol

/-- Every cell `(i, c.2)` strictly above a corner `c` (`i < c.1`) belongs to `μ.erase c`. -/
theorem mem_erase_of_lt_fst (hc : μ.IsCorner c) (hi : i < c.1) : (i, c.2) ∈ μ.erase c := by
  simpa using mem_erase_of_lt_snd (transpose_swap hc) hi

/-- For `i < c.1`, the leg length of `(i, c.2)` in `μ` is `c.1 - i`. -/
theorem legLength_of_lt_fst (hc : μ.IsCorner c) (hi : i < c.1) :
    μ.legLength (i, c.2) = c.1 - i := by simpa using armLength_of_lt_snd (transpose_swap hc) hi

/-- For `i < c.1`, the leg length of `(i, c.2)` in `μ.erase c` is `c.1 - 1 - i`. -/
theorem legLength_erase_of_lt_fst (hc : μ.IsCorner c) (hi : i < c.1) :
    (μ.erase c).legLength (i, c.2) = c.1 - 1 - i := by
  simpa using armLength_erase_of_lt_snd (transpose_swap hc) hi

/-- For `i < c.1`, erasing the corner `c` preserves the arm length of `(i, c.2)`. -/
theorem armLength_erase_of_lt_fst (hc : μ.IsCorner c) (hi : i < c.1) :
    (μ.erase c).armLength (i, c.2) = μ.armLength (i, c.2) := armLength_erase_of_ne_row hc hi.ne

/-- Erasing a corner `c` preserves the arm length of every surviving cell in column `c.2`. -/
theorem armLength_erase_of_same_col (hc : μ.IsCorner c) (hd : d ∈ μ.erase c)
    (hcol : d.2 = c.2) : (μ.erase c).armLength d = μ.armLength d :=
  armLength_erase_of_ne_row hc (fst_lt_of_mem_erase_of_same_col hc hd hcol).ne

/-- Erasing a corner `c` decreases by `1` the leg length of every surviving cell in column `c.2`. -/
theorem legLength_erase_of_same_col (hc : μ.IsCorner c) (hd : d ∈ μ.erase c)
    (hcol : d.2 = c.2) : (μ.erase c).legLength d + 1 = μ.legLength d := by
  simpa using armLength_erase_of_same_row (transpose_swap hc) (mem_erase_transpose_swap hd) hcol

/-- Erasing a corner `c` decreases by `u` the upper Jack hook length of cells in column `c.2`. -/
theorem upperHookLength_erase_of_same_col (hc : μ.IsCorner c) (hd : d ∈ μ.erase c)
    (hcol : d.2 = c.2) : upperHookLength u v (μ.erase c) d + u = upperHookLength u v μ d := by
  simpa using lowerHookLength_erase_of_same_row (transpose_swap hc)
    (u := v) (v := u) (mem_erase_transpose_swap hd) hcol

/-- Erasing a corner `c` decreases by `u` the lower Jack hook length of cells in column `c.2`. -/
theorem lowerHookLength_erase_of_same_col (hc : μ.IsCorner c) (hd : d ∈ μ.erase c)
    (hcol : d.2 = c.2) : lowerHookLength u v (μ.erase c) d + u = lowerHookLength u v μ d := by
  simpa using upperHookLength_erase_of_same_row (transpose_swap hc)
    (u := v) (v := u) (mem_erase_transpose_swap hd) hcol

/-- Along `i < c.1` with `μ.rowLen (i + 1) = μ.rowLen i`, `upperHookLength` in `μ.erase c` at
`(i, c.2)` equals `upperHookLength` in `μ` at `(i + 1, c.2)`. -/
theorem upperHookLength_erase_eq_succ_row (hc : μ.IsCorner c) (hi : i < c.1)
    (hrow : μ.rowLen (i + 1) = μ.rowLen i) :
    upperHookLength u v (μ.erase c) (i, c.2) = upperHookLength u v μ (i + 1, c.2) := by
  simpa using lowerHookLength_erase_eq_succ_col (transpose_swap hc) (u := v) (v := u) hi
    (by simpa using hrow)

/-- Along `i < c.1` with `μ.rowLen (i + 1) = μ.rowLen i`, `lowerHookLength` in `μ.erase c` at
`(i, c.2)` equals `lowerHookLength` in `μ` at `(i + 1, c.2)`. -/
theorem lowerHookLength_erase_eq_succ_row (hc : μ.IsCorner c) (hi : i < c.1)
    (hrow : μ.rowLen (i + 1) = μ.rowLen i) :
    lowerHookLength u v (μ.erase c) (i, c.2) = lowerHookLength u v μ (i + 1, c.2) := by
  simpa using upperHookLength_erase_eq_succ_col (transpose_swap hc) (u := v) (v := u) hi
    (by simpa using hrow)

/-- Decomposition of a product over `(μ.erase c).cells` for a corner `c` of `μ` when factors
outside row `c.1` and column `c.2` equal `1`. -/
theorem prod_cells_erase_of_eq_one {M : Type*} [CommMonoid M] (hc : μ.IsCorner c)
    (g : ℕ × ℕ → M) (hg : ∀ d ∈ μ.erase c, d.1 ≠ c.1 → d.2 ≠ c.2 → g d = 1) :
    ∏ d ∈ (μ.erase c).cells, g d =
      (∏ j ∈ Finset.range c.2, g (c.1, j)) * (∏ i ∈ Finset.range c.1, g (i, c.2)) := by
  let rowSet := (Finset.range c.2).map ⟨fun j ↦ (c.1, j), fun _ _ h ↦ by simpa using h⟩
  let colSet := (Finset.range c.1).map ⟨fun i ↦ (i, c.2), fun _ _ h ↦ by simpa using h⟩
  have hdisj : Disjoint rowSet colSet := Finset.disjoint_left.mpr fun d h₁ h₂ ↦ by
    rcases Finset.mem_map.mp h₁ with ⟨j, hj, rfl⟩
    rcases Finset.mem_map.mp h₂ with ⟨i, _, heq⟩
    exact (Finset.mem_range.mp hj).ne (congrArg Prod.snd heq.symm)
  have hsub : rowSet ∪ colSet ⊆ (μ.erase c).cells := fun d hd ↦ by
    rw [mem_cells]
    rcases Finset.mem_union.mp hd with hd | hd
    · rcases Finset.mem_map.mp hd with ⟨j, hj, rfl⟩
      exact mem_erase_of_lt_snd hc (Finset.mem_range.mp hj)
    · rcases Finset.mem_map.mp hd with ⟨i, hi, rfl⟩
      exact mem_erase_of_lt_fst hc (Finset.mem_range.mp hi)
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]; rfl
  · intro d hd hnot; rw [mem_cells] at hd; rw [Finset.mem_union, not_or] at hnot
    refine hg d hd (fun hrow ↦ hnot.1 (Finset.mem_map.mpr ⟨d.2, Finset.mem_range.mpr
      (snd_lt_of_mem_erase_of_same_row hc hd hrow), Prod.ext hrow.symm rfl⟩))
      (fun hcol ↦ hnot.2 (Finset.mem_map.mpr ⟨d.1, Finset.mem_range.mpr
        (fst_lt_of_mem_erase_of_same_col hc hd hcol), Prod.ext rfl hcol.symm⟩))

end ErasureSemiring

end IsCorner

section ErasureRing

variable {R : Type*} [Ring R] {u v : R} {μ : YoungDiagram} {c d : ℕ × ℕ} {i j : ℕ}

/-- Over a `Ring`, `upperHookLength u v μ d` for `d ∈ μ` equals
`u * (μ.colLen d.2 - d.1 - 1) + v * (μ.rowLen d.1 - d.2)` without truncated subtraction. -/
theorem upperHookLength_of_mem (u v : R) (hd : d ∈ μ) :
    upperHookLength u v μ d =
      u * ((μ.colLen d.2 : R) - (d.1 : R) - 1) + v * ((μ.rowLen d.1 : R) - (d.2 : R)) := by
  have hrow := mem_iff_lt_rowLen.mp hd
  have hcol := mem_iff_lt_colLen.mp hd
  have harm : ((μ.armLength d + 1 : ℕ) : R) = (μ.rowLen d.1 : R) - (d.2 : R) := by
    have := congrArg (Nat.cast (R := R)) (show μ.armLength d + 1 + d.2 = μ.rowLen d.1 by
      rw [armLength_def]; omega)
    rw [Nat.cast_add] at this; exact eq_sub_of_add_eq this
  have hleg : (μ.legLength d : R) = (μ.colLen d.2 : R) - (d.1 : R) - 1 := by
    have := congrArg (Nat.cast (R := R)) (show μ.legLength d + (d.1 + 1) = μ.colLen d.2 by
      rw [legLength_def]; omega)
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at this
    rw [sub_sub]; exact eq_sub_of_add_eq this
  rw [upperHookLength_def, hleg, harm]

/-- Over a `Ring`, `lowerHookLength u v μ d` for `d ∈ μ` equals
`u * (μ.colLen d.2 - d.1) + v * (μ.rowLen d.1 - d.2 - 1)` without truncated subtraction. -/
theorem lowerHookLength_of_mem (u v : R) (hd : d ∈ μ) :
    lowerHookLength u v μ d =
      u * ((μ.colLen d.2 : R) - (d.1 : R)) + v * ((μ.rowLen d.1 : R) - (d.2 : R) - 1) := by
  simpa [add_comm] using
    upperHookLength_of_mem (μ := μ.transpose) (d := d.swap) v u
      (mem_transpose.mpr hd)

namespace IsCorner

/-- Signed coordinate formula for `upperHookLength u v μ (c.1, j)` when `j < c.2`. -/
theorem upperHookLength_of_lt_snd (hc : μ.IsCorner c) (hj : j < c.2) :
    upperHookLength u v μ (c.1, j) =
      u * ((μ.colLen j : R) - (c.1 : R) - 1) + v * ((c.2 : R) + 1 - (j : R)) := by
  rw [upperHookLength_of_mem u v (mem_of_mem_erase (mem_erase_of_lt_snd hc hj)),
    hc.rowLen_eq_snd_add_one]; push_cast; rfl

/-- Signed coordinate formula for `lowerHookLength u v μ (c.1, j)` when `j < c.2`. -/
theorem lowerHookLength_of_lt_snd (hc : μ.IsCorner c) (hj : j < c.2) :
    lowerHookLength u v μ (c.1, j) =
      u * ((μ.colLen j : R) - (c.1 : R)) + v * ((c.2 : R) - (j : R)) := by
  rw [lowerHookLength_of_mem u v (mem_of_mem_erase (mem_erase_of_lt_snd hc hj)),
    hc.rowLen_eq_snd_add_one]; push_cast; rw [add_sub_right_comm, add_sub_cancel_right]

/-- Signed coordinate formula for `upperHookLength u v (μ.erase c) (c.1, j)` when `j < c.2`. -/
theorem upperHookLength_erase_of_lt_snd (hc : μ.IsCorner c) (hj : j < c.2) :
    upperHookLength u v (μ.erase c) (c.1, j) =
      u * ((μ.colLen j : R) - (c.1 : R) - 1) + v * ((c.2 : R) - (j : R)) := by
  have h := eq_sub_of_add_eq (upperHookLength_erase_of_same_row hc (u := u) (v := v)
    (mem_erase_of_lt_snd hc hj) rfl)
  rw [h, upperHookLength_of_lt_snd hc hj, add_sub_assoc,
    show v * ((c.2 : R) + 1 - (j : R)) - v = v * ((c.2 : R) - (j : R)) by
      rw [add_sub_right_comm, mul_add, mul_one, add_sub_cancel_right]]

/-- Signed coordinate formula for `lowerHookLength u v (μ.erase c) (c.1, j)` when `j < c.2`. -/
theorem lowerHookLength_erase_of_lt_snd (hc : μ.IsCorner c) (hj : j < c.2) :
    lowerHookLength u v (μ.erase c) (c.1, j) =
      u * ((μ.colLen j : R) - (c.1 : R)) + v * ((c.2 : R) - (j : R) - 1) := by
  have h := eq_sub_of_add_eq (lowerHookLength_erase_of_same_row hc (u := u) (v := v)
    (mem_erase_of_lt_snd hc hj) rfl)
  rw [h, lowerHookLength_of_lt_snd hc hj, add_sub_assoc, ← mul_sub_one]

/-- Signed coordinate formula for `upperHookLength u v μ (i, c.2)` when `i < c.1`. -/
theorem upperHookLength_of_lt_fst (hc : μ.IsCorner c) (hi : i < c.1) :
    upperHookLength u v μ (i, c.2) =
      u * ((c.1 : R) - (i : R)) + v * ((μ.rowLen i : R) - (c.2 : R)) := by
  simpa [add_comm] using lowerHookLength_of_lt_snd (transpose_swap hc) (u := v) (v := u) hi

/-- Signed coordinate formula for `lowerHookLength u v μ (i, c.2)` when `i < c.1`. -/
theorem lowerHookLength_of_lt_fst (hc : μ.IsCorner c) (hi : i < c.1) :
    lowerHookLength u v μ (i, c.2) =
      u * ((c.1 : R) + 1 - (i : R)) + v * ((μ.rowLen i : R) - (c.2 : R) - 1) := by
  simpa [add_comm] using upperHookLength_of_lt_snd (transpose_swap hc) (u := v) (v := u) hi

/-- Signed coordinate formula for `upperHookLength u v (μ.erase c) (i, c.2)` when `i < c.1`. -/
theorem upperHookLength_erase_of_lt_fst (hc : μ.IsCorner c) (hi : i < c.1) :
    upperHookLength u v (μ.erase c) (i, c.2) =
      u * ((c.1 : R) - (i : R) - 1) + v * ((μ.rowLen i : R) - (c.2 : R)) := by
  simpa [add_comm] using lowerHookLength_erase_of_lt_snd (transpose_swap hc) (u := v) (v := u) hi

/-- Signed coordinate formula for `lowerHookLength u v (μ.erase c) (i, c.2)` when `i < c.1`. -/
theorem lowerHookLength_erase_of_lt_fst (hc : μ.IsCorner c) (hi : i < c.1) :
    lowerHookLength u v (μ.erase c) (i, c.2) =
      u * ((c.1 : R) - (i : R)) + v * ((μ.rowLen i : R) - (c.2 : R) - 1) := by
  simpa [add_comm] using upperHookLength_erase_of_lt_snd (transpose_swap hc) (u := v) (v := u) hi

end IsCorner

end ErasureRing

/-! ### Homogenized Jack–Plancherel weight -/

section JackPlancherelWeightSemifield

variable {F : Type*} [Semifield F]

/-- The **homogenized Jack–Plancherel weight**
$w_{\mathrm{Jack}}(u, v; \mu) = \bigl(\prod_{c \in \mu} h^*_\mu(c)\, h_*^\mu(c)\bigr)^{-1}$
of a Young diagram `μ` with parameters `u v : F`. -/
def jackPlancherelWeight (u v : F) (μ : YoungDiagram) : F :=
  (∏ c ∈ μ.cells, upperHookLength u v μ c * lowerHookLength u v μ c)⁻¹

/-- Defining formula for `PaperLib.YoungDiagram.jackPlancherelWeight`. -/
theorem jackPlancherelWeight_def (u v : F) (μ : YoungDiagram) :
    jackPlancherelWeight u v μ =
      (∏ c ∈ μ.cells, upperHookLength u v μ c * lowerHookLength u v μ c)⁻¹ := by
  rfl

/-- The homogenized Jack–Plancherel weight of the empty Young diagram `⊥` is `1`. -/
@[simp, grind =]
theorem jackPlancherelWeight_bot (u v : F) : jackPlancherelWeight u v ⊥ = 1 := by
  simp [jackPlancherelWeight_def]

/-- Transposing `μ` swaps the parameters `u` and `v` in
`PaperLib.YoungDiagram.jackPlancherelWeight`. -/
@[simp, grind =]
theorem jackPlancherelWeight_transpose (u v : F) (μ : YoungDiagram) :
    jackPlancherelWeight u v μ.transpose = jackPlancherelWeight v u μ := by
  rw [jackPlancherelWeight_def, jackPlancherelWeight_def]
  exact congrArg Inv.inv (Finset.prod_equiv (Equiv.prodComm ℕ ℕ) (by simp) (by simp [mul_comm]))

/-- At `u = 1` and `v = 1`, `jackPlancherelWeight` equals the inverse square of the hook product. -/
theorem jackPlancherelWeight_one_one (μ : YoungDiagram) :
    jackPlancherelWeight (1 : F) 1 μ = ((∏ c ∈ μ.cells, (μ.hookLength c : F)) ^ 2)⁻¹ := by
  simp [jackPlancherelWeight_def, sq, Finset.prod_mul_distrib]

end JackPlancherelWeightSemifield

end PaperLib.YoungDiagram

namespace PaperLib.JackPlancherel

/-! ### Canonical bivariate rational function indeterminates and ordered-field nonvanishing -/

section BivariateIndeterminates

variable {K : Type*} [Field K] [CharZero K]

/-- Over a characteristic-zero field `K`, `(a : MvPolynomial (Fin 2) K) * X 0 + b * X 1 = 0` holds
if and only if `(a, b) = (0, 0)`. -/
theorem mvPolynomial_intCast_mul_X_add_eq_zero_iff (a b : ℤ) :
    (a : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 +
        (b : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 = 0 ↔
      (a, b) = (0, 0) := by
  constructor
  · intro h
    have ha : (a : K) = 0 := by
      simpa using congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (1 : K) else 0)) h
    have hb : (b : K) = 0 := by
      simpa using congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (0 : K) else 1)) h
    exact Prod.ext (Int.cast_eq_zero.mp ha) (Int.cast_eq_zero.mp hb)
  · rintro ⟨rfl, rfl⟩; simp

/-- Over a characteristic-zero field `K`, `(a : MvPolynomial (Fin 2) K) * X 0 - b * X 1 = 0` holds
if and only if `(a, b) = (0, 0)`. -/
theorem mvPolynomial_intCast_mul_X_sub_eq_zero_iff (a b : ℤ) :
    (a : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 -
        (b : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 = 0 ↔
      (a, b) = (0, 0) := by
  have heq : (a : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 -
        (b : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 =
      (a : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 +
        ((-b : ℤ) : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 := by push_cast; ring
  rw [heq, mvPolynomial_intCast_mul_X_add_eq_zero_iff (K := K) a (-b),
    Prod.ext_iff, Prod.ext_iff, neg_eq_zero]

/-- Over a characteristic-zero field `K`, the rational-function indeterminates
`u = algebraMap _ _ (X 0)` and `v = algebraMap _ _ (X 1)` in
`FractionRing (MvPolynomial (Fin 2) K)` satisfy `a * u + b * v = 0 ↔ (a, b) = (0, 0)`. -/
theorem fractionRing_mvPolynomial_intCast_mul_X_add_eq_zero_iff (a b : ℤ) :
    (a : FractionRing (MvPolynomial (Fin 2) K)) *
          algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
            (MvPolynomial.X 0) +
        (b : FractionRing (MvPolynomial (Fin 2) K)) *
          algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
            (MvPolynomial.X 1) = 0 ↔
      (a, b) = (0, 0) := by
  let φ := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  have hmap : (a : FractionRing (MvPolynomial (Fin 2) K)) * φ (MvPolynomial.X 0) +
      (b : FractionRing (MvPolynomial (Fin 2) K)) * φ (MvPolynomial.X 1) =
      φ ((a : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 +
        (b : MvPolynomial (Fin 2) K) * MvPolynomial.X 1) := by simp [φ]
  rw [hmap, map_eq_zero_iff φ hinj]
  exact mvPolynomial_intCast_mul_X_add_eq_zero_iff (K := K) a b

/-- Over a characteristic-zero field `K`, `a * u - b * v = 0 ↔ (a, b) = (0, 0)` in
`FractionRing (MvPolynomial (Fin 2) K)`. -/
theorem fractionRing_mvPolynomial_intCast_mul_X_sub_eq_zero_iff (a b : ℤ) :
    (a : FractionRing (MvPolynomial (Fin 2) K)) *
          algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
            (MvPolynomial.X 0) -
        (b : FractionRing (MvPolynomial (Fin 2) K)) *
          algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
            (MvPolynomial.X 1) = 0 ↔
      (a, b) = (0, 0) := by
  let φ := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have heq : (a : FractionRing (MvPolynomial (Fin 2) K)) * φ (MvPolynomial.X 0) -
      (b : FractionRing (MvPolynomial (Fin 2) K)) * φ (MvPolynomial.X 1) =
      (a : FractionRing (MvPolynomial (Fin 2) K)) * φ (MvPolynomial.X 0) +
        ((-b : ℤ) : FractionRing (MvPolynomial (Fin 2) K)) * φ (MvPolynomial.X 1) := by
    push_cast; ring
  rw [heq, fractionRing_mvPolynomial_intCast_mul_X_add_eq_zero_iff (K := K) a (-b),
    Prod.ext_iff, Prod.ext_iff, neg_eq_zero]

/-- Additive `ℤ`-linear independence `a * u + b * v ≠ 0` in
`FractionRing (MvPolynomial (Fin 2) K)` over a characteristic-zero field `K`. -/
theorem fractionRing_mvPolynomial_intCast_mul_X_add_ne_zero (a b : ℤ) (hab : (a, b) ≠ (0, 0)) :
    (a : FractionRing (MvPolynomial (Fin 2) K)) *
          algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
            (MvPolynomial.X 0) +
        (b : FractionRing (MvPolynomial (Fin 2) K)) *
          algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
            (MvPolynomial.X 1) ≠ 0 :=
  mt (fractionRing_mvPolynomial_intCast_mul_X_add_eq_zero_iff (K := K) a b).mp hab

/-- Nonvanishing of `p * u + q * v` for `(p, q) ∈ ℕ² \ {(0, 0)}` in
`FractionRing (MvPolynomial (Fin 2) K)` over a characteristic-zero field `K`. -/
theorem fractionRing_mvPolynomial_natCast_mul_X_add_ne_zero (p q : ℕ) (hpq : (p, q) ≠ (0, 0)) :
    (p : FractionRing (MvPolynomial (Fin 2) K)) *
          algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
            (MvPolynomial.X 0) +
        (q : FractionRing (MvPolynomial (Fin 2) K)) *
          algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
            (MvPolynomial.X 1) ≠ 0 := by
  simpa using fractionRing_mvPolynomial_intCast_mul_X_add_ne_zero (K := K) (p : ℤ) (q : ℤ)
    fun h ↦ hpq (Prod.ext (Int.ofNat.inj (congrArg Prod.fst h))
      (Int.ofNat.inj (congrArg Prod.snd h)))

/-- Subtractive `ℤ`-linear independence `a * u - b * v ≠ 0` in
`FractionRing (MvPolynomial (Fin 2) K)` over a characteristic-zero field `K`. -/
theorem fractionRing_mvPolynomial_intCast_mul_X_sub_ne_zero (a b : ℤ) (hab : (a, b) ≠ (0, 0)) :
    (a : FractionRing (MvPolynomial (Fin 2) K)) *
          algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
            (MvPolynomial.X 0) -
        (b : FractionRing (MvPolynomial (Fin 2) K)) *
          algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
            (MvPolynomial.X 1) ≠ 0 :=
  mt (fractionRing_mvPolynomial_intCast_mul_X_sub_eq_zero_iff (K := K) a b).mp hab

/-- The indeterminate `u = algebraMap _ _ (X 0)` is nonzero in
`FractionRing (MvPolynomial (Fin 2) K)`. -/
theorem fractionRing_mvPolynomial_X_zero_ne_zero :
    algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
      (MvPolynomial.X 0) ≠ 0 := by simp

/-- The indeterminate `v = algebraMap _ _ (X 1)` is nonzero in
`FractionRing (MvPolynomial (Fin 2) K)`. -/
theorem fractionRing_mvPolynomial_X_one_ne_zero :
    algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
      (MvPolynomial.X 1) ≠ 0 := by simp

/-- The product `u * v` of the indeterminates is nonzero in
`FractionRing (MvPolynomial (Fin 2) K)`. -/
theorem fractionRing_mvPolynomial_X_mul_ne_zero :
    algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.X 0) *
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.X 1) ≠ 0 :=
  mul_ne_zero (fractionRing_mvPolynomial_X_zero_ne_zero (K := K))
    (fractionRing_mvPolynomial_X_one_ne_zero (K := K))

end BivariateIndeterminates

/-- Positive elements `u, v > 0` in a strict ordered semiring satisfy `p * u + q * v ≠ 0` for all
`(p, q) ∈ ℕ² \ {(0, 0)}`. -/
theorem natLinearIndep_of_pos {K : Type*} [Semiring K] [LinearOrder K] [IsStrictOrderedRing K]
    {u v : K} (hu : 0 < u) (hv : 0 < v) :
    ∀ p q : ℕ, (p, q) ≠ (0, 0) → (p : K) * u + (q : K) * v ≠ 0 := by
  intro p q hpq
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hq : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ hpq (Prod.ext rfl hq0)
    exact ne_of_gt (by simpa using mul_pos (Nat.cast_pos.mpr hq) hv)
  · exact ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos (Nat.cast_pos.mpr hp) hu)
      (mul_nonneg (Nat.cast_nonneg q) hv.le))

end PaperLib.JackPlancherel

namespace PaperLib.YoungDiagram

open PaperLib.JackPlancherel

/-! ### Nonvanishing, row/column cancellation, and plateau telescoping over fields -/

section JackPlancherelWeightField

variable {K : Type*} [Field K]

private lemma left_ne_zero_of_linearIndep {u v : K}
    (huv : ∀ p q : ℕ, (p, q) ≠ (0, 0) → (p : K) * u + (q : K) * v ≠ 0) : u ≠ 0 := by
  simpa using huv 1 0 (by decide)

private lemma right_ne_zero_of_linearIndep {u v : K}
    (huv : ∀ p q : ℕ, (p, q) ≠ (0, 0) → (p : K) * u + (q : K) * v ≠ 0) : v ≠ 0 := by
  simpa using huv 0 1 (by decide)

private lemma add_ne_of_nonneg {u v : K}
    (huv : ∀ p q : ℕ, (p, q) ≠ (0, 0) → (p : K) * u + (q : K) * v ≠ 0)
    {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ 0 ∨ b ≠ 0) :
    (a : K) * u + (b : K) * v ≠ 0 := by
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le hb
  rw [hp, hq, Int.cast_natCast, Int.cast_natCast]
  exact huv p q fun h ↦ by
    rcases hab with h0 | h0
    · have := congrArg Prod.fst h; dsimp at this; omega
    · have := congrArg Prod.snd h; dsimp at this; omega

private lemma sub_ne_neg_fst {u v : K}
    (huv : ∀ p q : ℕ, (p, q) ≠ (0, 0) → (p : K) * u + (q : K) * v ≠ 0)
    {a b : ℤ} (ha : a < 0) (hb : 0 ≤ b) : (a : K) * u - (b : K) * v ≠ 0 := by
  rw [show (a : K) * u - (b : K) * v = -(((-a : ℤ) : K) * u + (b : K) * v) by push_cast; ring]
  exact neg_ne_zero.mpr (add_ne_of_nonneg huv (by omega) hb (Or.inl (by omega)))

private lemma sub_ne_nonneg_nonpos {u v : K}
    (huv : ∀ p q : ℕ, (p, q) ≠ (0, 0) → (p : K) * u + (q : K) * v ≠ 0)
    {a b : ℤ} (ha : 0 ≤ a) (hb : b ≤ 0) (hab : a ≠ 0 ∨ b ≠ 0) :
    (a : K) * u - (b : K) * v ≠ 0 := by
  rw [show (a : K) * u - (b : K) * v = (a : K) * u + ((-b : ℤ) : K) * v by push_cast; ring]
  exact add_ne_of_nonneg huv ha (by omega) (hab.imp id fun h ↦ by omega)

/-- Whenever `p * u + q * v ≠ 0` for all `(p, q) ∈ ℕ² \ {(0, 0)}`, every upper Jack hook length
is nonzero. -/
theorem upperHookLength_ne_zero_of_linearIndep {u v : K}
    (huv : ∀ p q : ℕ, (p, q) ≠ (0, 0) → (p : K) * u + (q : K) * v ≠ 0)
    (μ : YoungDiagram) (c : ℕ × ℕ) :
    upperHookLength u v μ c ≠ 0 := by
  convert huv (μ.legLength c) (μ.armLength c + 1) (by simp) using 1
  rw [upperHookLength_def]; push_cast; rw [mul_comm u, mul_comm v]

/-- Whenever `p * u + q * v ≠ 0` for all `(p, q) ∈ ℕ² \ {(0, 0)}`, every lower Jack hook length
is nonzero. -/
theorem lowerHookLength_ne_zero_of_linearIndep {u v : K}
    (huv : ∀ p q : ℕ, (p, q) ≠ (0, 0) → (p : K) * u + (q : K) * v ≠ 0)
    (μ : YoungDiagram) (c : ℕ × ℕ) :
    lowerHookLength u v μ c ≠ 0 := by
  convert huv (μ.legLength c + 1) (μ.armLength c) (by simp) using 1
  rw [lowerHookLength_def]; push_cast; rw [mul_comm u, mul_comm v]

/-- Whenever `p * u + q * v ≠ 0` for all `(p, q) ∈ ℕ² \ {(0, 0)}`,
`jackPlancherelWeight u v μ ≠ 0`. -/
theorem jackPlancherelWeight_ne_zero_of_linearIndep {u v : K}
    (huv : ∀ p q : ℕ, (p, q) ≠ (0, 0) → (p : K) * u + (q : K) * v ≠ 0)
    (μ : YoungDiagram) :
    jackPlancherelWeight u v μ ≠ 0 := by
  rw [jackPlancherelWeight_def]
  exact inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun c _ ↦
    mul_ne_zero (upperHookLength_ne_zero_of_linearIndep huv μ c)
      (lowerHookLength_ne_zero_of_linearIndep huv μ c))

/-- In `FractionRing (MvPolynomial (Fin 2) K)` over a characteristic-zero field `K`, the
homogenized Jack–Plancherel weight at `u = X 0`, `v = X 1` is nonzero for every `μ`. -/
theorem jackPlancherelWeight_fractionRing_mvPolynomial_ne_zero [CharZero K] (μ : YoungDiagram) :
    jackPlancherelWeight
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.X 0))
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.X 1)) μ ≠ 0 :=
  jackPlancherelWeight_ne_zero_of_linearIndep
    (JackPlancherel.fractionRing_mvPolynomial_natCast_mul_X_add_ne_zero (K := K)) μ

section OrderedFieldNonvanishing

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Over an ordered field `K`, positive parameters `0 < u, 0 < v` yield nonzero
`upperHookLength u v μ c`. -/
theorem upperHookLength_ne_zero_of_pos {u v : K} (hu : 0 < u) (hv : 0 < v)
    (μ : YoungDiagram) (c : ℕ × ℕ) : upperHookLength u v μ c ≠ 0 :=
  upperHookLength_ne_zero_of_linearIndep (JackPlancherel.natLinearIndep_of_pos hu hv) μ c

/-- Over an ordered field `K`, positive parameters `0 < u, 0 < v` yield nonzero
`lowerHookLength u v μ c`. -/
theorem lowerHookLength_ne_zero_of_pos {u v : K} (hu : 0 < u) (hv : 0 < v)
    (μ : YoungDiagram) (c : ℕ × ℕ) : lowerHookLength u v μ c ≠ 0 :=
  lowerHookLength_ne_zero_of_linearIndep (JackPlancherel.natLinearIndep_of_pos hu hv) μ c

/-- Over an ordered field `K`, positive parameters `0 < u, 0 < v` yield nonzero
`jackPlancherelWeight u v μ`. -/
theorem jackPlancherelWeight_ne_zero_of_pos {u v : K} (hu : 0 < u) (hv : 0 < v)
    (μ : YoungDiagram) : jackPlancherelWeight u v μ ≠ 0 :=
  jackPlancherelWeight_ne_zero_of_linearIndep (JackPlancherel.natLinearIndep_of_pos hu hv) μ

end OrderedFieldNonvanishing

namespace IsCorner

/-- **Row/column cancellation reduction for the Jack–Plancherel weight ratio.**
For any corner `c` of `μ` and parameters `u, v ∈ K` satisfying `p * u + q * v ≠ 0` on
`ℕ² \ {(0, 0)}`, the ratio `jackPlancherelWeight u v μ / jackPlancherelWeight u v (μ.erase c)`
reduces to `(u * v)⁻¹` times the hook ratios along `Finset.range c.2` and `Finset.range c.1`. -/
theorem jackPlancherelWeight_div_erase {u v : K} {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : μ.IsCorner c)
    (huv : ∀ p q : ℕ, (p, q) ≠ (0, 0) → (p : K) * u + (q : K) * v ≠ 0) :
    jackPlancherelWeight u v μ / jackPlancherelWeight u v (μ.erase c) =
      (u * v)⁻¹ *
        (∏ j ∈ Finset.range c.2,
          (upperHookLength u v (μ.erase c) (c.1, j) * lowerHookLength u v (μ.erase c) (c.1, j)) /
          (upperHookLength u v μ (c.1, j) * lowerHookLength u v μ (c.1, j))) *
        (∏ i ∈ Finset.range c.1,
          (upperHookLength u v (μ.erase c) (i, c.2) * lowerHookLength u v (μ.erase c) (i, c.2)) /
          (upperHookLength u v μ (i, c.2) * lowerHookLength u v μ (i, c.2))) := by
  let f : YoungDiagram → ℕ × ℕ → K := fun ν d ↦
    upperHookLength u v ν d * lowerHookLength u v ν d
  have hfc : f μ c = u * v := by
    dsimp [f]; rw [upperHookLength_eq hc, lowerHookLength_eq hc, mul_comm]
  rw [jackPlancherelWeight_def, jackPlancherelWeight_def, inv_div_inv]
  change (∏ d ∈ (μ.erase c).cells, f (μ.erase c) d) / (∏ d ∈ μ.cells, f μ d) = _
  rw [← Finset.mul_prod_erase μ.cells (f μ) hc.mem, hfc, ← hc.cells_erase]
  have hdiv :
      (∏ d ∈ (μ.erase c).cells, f (μ.erase c) d) /
          ((u * v) * ∏ d ∈ (μ.erase c).cells, f μ d) =
        (u * v)⁻¹ * ∏ d ∈ (μ.erase c).cells, (f (μ.erase c) d / f μ d) := by
    rw [Finset.prod_div_distrib]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hdiv, prod_cells_erase_of_eq_one hc (fun d ↦ f (μ.erase c) d / f μ d) ?_, mul_assoc]
  intro d _ hrow hcol
  have hd_eq : f (μ.erase c) d = f μ d := by
    dsimp [f]
    rw [upperHookLength_erase_of_ne_row_of_ne_col hc hrow hcol,
      lowerHookLength_erase_of_ne_row_of_ne_col hc hrow hcol]
  have hd_ne : f μ d ≠ 0 :=
    mul_ne_zero (upperHookLength_ne_zero_of_linearIndep huv μ d)
      (lowerHookLength_ne_zero_of_linearIndep huv μ d)
  rw [hd_eq, div_self hd_ne]

/-- **Single-diagram row/column ratio formula for the Jack–Plancherel weight.**
Rewriting every numerator factor of `IsCorner.jackPlancherelWeight_div_erase` in terms of `μ`
subtracts `v` along row `c.1` (`j < c.2`) and `u` along column `c.2` (`i < c.1`). -/
theorem jackPlancherelWeight_div_erase_sub {u v : K} {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : μ.IsCorner c)
    (huv : ∀ p q : ℕ, (p, q) ≠ (0, 0) → (p : K) * u + (q : K) * v ≠ 0) :
    jackPlancherelWeight u v μ / jackPlancherelWeight u v (μ.erase c) =
      (u * v)⁻¹ *
        (∏ j ∈ Finset.range c.2,
          ((upperHookLength u v μ (c.1, j) - v) * (lowerHookLength u v μ (c.1, j) - v)) /
          (upperHookLength u v μ (c.1, j) * lowerHookLength u v μ (c.1, j))) *
        (∏ i ∈ Finset.range c.1,
          ((upperHookLength u v μ (i, c.2) - u) * (lowerHookLength u v μ (i, c.2) - u)) /
          (upperHookLength u v μ (i, c.2) * lowerHookLength u v μ (i, c.2))) := by
  rw [jackPlancherelWeight_div_erase hc huv]
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hmem := mem_erase_of_lt_snd hc (Finset.mem_range.mp hj)
    rw [eq_sub_of_add_eq (upperHookLength_erase_of_same_row hc (u := u) (v := v) hmem rfl),
      eq_sub_of_add_eq (lowerHookLength_erase_of_same_row hc (u := u) (v := v) hmem rfl)]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hmem := mem_erase_of_lt_fst hc (Finset.mem_range.mp hi)
    rw [eq_sub_of_add_eq (upperHookLength_erase_of_same_col hc (u := u) (v := v) hmem rfl),
      eq_sub_of_add_eq (lowerHookLength_erase_of_same_col hc (u := u) (v := v) hmem rfl)]

/-- Ordered-field specialization (`0 < u, 0 < v`) of `IsCorner.jackPlancherelWeight_div_erase_sub`.
-/
theorem jackPlancherelWeight_div_erase_sub_of_pos [LinearOrder K] [IsStrictOrderedRing K]
    {u v : K} {μ : YoungDiagram} {c : ℕ × ℕ} (hc : μ.IsCorner c) (hu : 0 < u) (hv : 0 < v) :
    jackPlancherelWeight u v μ / jackPlancherelWeight u v (μ.erase c) =
      (u * v)⁻¹ *
        (∏ j ∈ Finset.range c.2,
          ((upperHookLength u v μ (c.1, j) - v) * (lowerHookLength u v μ (c.1, j) - v)) /
          (upperHookLength u v μ (c.1, j) * lowerHookLength u v μ (c.1, j))) *
        (∏ i ∈ Finset.range c.1,
          ((upperHookLength u v μ (i, c.2) - u) * (lowerHookLength u v μ (i, c.2) - u)) /
          (upperHookLength u v μ (i, c.2) * lowerHookLength u v μ (i, c.2))) :=
  jackPlancherelWeight_div_erase_sub hc (JackPlancherel.natLinearIndep_of_pos hu hv)

end IsCorner

section PlateauTelescoping

/-- Parametric corner-indexed factor $A_\ell(k)$ in the single-box Jack–Plancherel ratio formula
for a Young diagram `lam`, removed corner index `ℓ`, and corner index `k`. -/
noncomputable def jackRatioFactor (u v : K) (lam : YoungDiagram) (ℓ k : ℕ) : K :=
  if k < ℓ then
    (((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
        ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v) *
      (((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
        ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v) /
      ((((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
          ((cornerColZ lam ℓ - cornerColZ lam (k - 1) - 1 : ℤ) : K) * v) *
        (((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
          ((cornerColZ lam ℓ - cornerColZ lam (k - 1) : ℤ) : K) * v))
  else if ℓ < k then
    (((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
        ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v) *
      (((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
        ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v) /
      ((((cornerRowZ lam ℓ - cornerRowZ lam (k + 1) : ℤ) : K) * u -
          ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v) *
        (((cornerRowZ lam ℓ - cornerRowZ lam (k + 1) - 1 : ℤ) : K) * u -
          ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v))
  else
    (1 / (((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) : ℤ) : K) * u *
        (((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) - 1 : ℤ) : K) * u + v))) *
      ((u * v) / ((u + ((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) - 1 : ℤ) : K) * v) *
        (((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) : ℤ) : K) * v)))

/-- Defining equation for `PaperLib.YoungDiagram.jackRatioFactor`. -/
theorem jackRatioFactor_def (u v : K) (lam : YoungDiagram) (ℓ k : ℕ) :
    jackRatioFactor u v lam ℓ k =
      if k < ℓ then
        (((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v) *
          (((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v) /
          ((((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
              ((cornerColZ lam ℓ - cornerColZ lam (k - 1) - 1 : ℤ) : K) * v) *
            (((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
              ((cornerColZ lam ℓ - cornerColZ lam (k - 1) : ℤ) : K) * v))
      else if ℓ < k then
        (((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v) *
          (((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v) /
          ((((cornerRowZ lam ℓ - cornerRowZ lam (k + 1) : ℤ) : K) * u -
              ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v) *
            (((cornerRowZ lam ℓ - cornerRowZ lam (k + 1) - 1 : ℤ) : K) * u -
              ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v))
      else
        (1 / (((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) : ℤ) : K) * u *
            (((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) - 1 : ℤ) : K) * u + v))) *
          ((u * v) / ((u + ((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) - 1 : ℤ) : K) * v) *
            (((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) : ℤ) : K) * v))) := by
  rfl

/-- Evaluation of `PaperLib.YoungDiagram.jackRatioFactor` in the regime `k < ℓ`. -/
theorem jackRatioFactor_of_lt (u v : K) (lam : YoungDiagram) {ℓ k : ℕ} (h : k < ℓ) :
    jackRatioFactor u v lam ℓ k =
      (((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
          ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v) *
        (((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
          ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v) /
        ((((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam (k - 1) - 1 : ℤ) : K) * v) *
          (((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam (k - 1) : ℤ) : K) * v)) := by
  rw [jackRatioFactor_def, ite_eq_left h]

/-- Evaluation of `PaperLib.YoungDiagram.jackRatioFactor` in the regime `ℓ < k`. -/
theorem jackRatioFactor_of_gt (u v : K) (lam : YoungDiagram) {ℓ k : ℕ} (h : ℓ < k) :
    jackRatioFactor u v lam ℓ k =
      (((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
          ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v) *
        (((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
          ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v) /
        ((((cornerRowZ lam ℓ - cornerRowZ lam (k + 1) : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v) *
          (((cornerRowZ lam ℓ - cornerRowZ lam (k + 1) - 1 : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v)) := by
  rw [jackRatioFactor_def, ite_eq_right (Nat.not_lt.mpr h.le), ite_eq_left h]

/-- Evaluation of `PaperLib.YoungDiagram.jackRatioFactor` at the removed corner `k = ℓ`. -/
@[simp, grind =]
theorem jackRatioFactor_of_eq (u v : K) (lam : YoungDiagram) (ℓ : ℕ) :
    jackRatioFactor u v lam ℓ ℓ =
      (1 / (((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) : ℤ) : K) * u *
          (((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) - 1 : ℤ) : K) * u + v))) *
        ((u * v) / ((u + ((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) - 1 : ℤ) : K) * v) *
          (((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) : ℤ) : K) * v))) := by
  rw [jackRatioFactor_def, ite_eq_right (lt_irrefl ℓ), ite_eq_right (lt_irrefl ℓ)]

/-- Single-fraction presentation of `PaperLib.YoungDiagram.jackRatioFactor` at `k = ℓ`. -/
theorem jackRatioFactor_of_eq_div (u v : K) (lam : YoungDiagram) (ℓ : ℕ) :
    jackRatioFactor u v lam ℓ ℓ =
      (u * v) / ((((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) : ℤ) : K) * u) *
        (((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) - 1 : ℤ) : K) * u + v) *
        (u + ((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) - 1 : ℤ) : K) * v) *
        (((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) : ℤ) : K) * v)) := by
  rw [jackRatioFactor_of_eq, div_mul_div_comm, one_mul]; congr 1; ring

/-- When the adjacent corner steps satisfy $\rho_{\ell+1} = \rho_\ell - 1$ and
$\gamma_{\ell-1} = \gamma_\ell - 1$, `jackRatioFactor u v lam ℓ ℓ` simplifies to `(u * v)⁻¹`. -/
theorem jackRatioFactor_eq_inv_mul_of_adj {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    {lam : YoungDiagram} {ℓ : ℕ}
    (hrow : cornerRowZ lam (ℓ + 1) = cornerRowZ lam ℓ - 1)
    (hcol : cornerColZ lam (ℓ - 1) = cornerColZ lam ℓ - 1) :
    jackRatioFactor u v lam ℓ ℓ = (u * v)⁻¹ := by
  have hr1 : cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) = 1 := by omega
  have hc1 : cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) = 1 := by omega
  rw [jackRatioFactor_of_eq, hr1, hc1]; push_cast
  rw [one_mul, zero_mul, zero_add, zero_mul, add_zero, one_mul, div_self (mul_ne_zero hu hv),
    mul_one, one_div]

/-- Whenever `p * u + q * v ≠ 0` on `ℕ² \ {(0, 0)}`, every factor
`jackRatioFactor u v lam ℓ k` with `ℓ, k ∈ Finset.Icc 1 (cornerCount lam)` is nonzero. -/
theorem jackRatioFactor_ne_zero {u v : K}
    (huv : ∀ p q : ℕ, (p, q) ≠ (0, 0) → (p : K) * u + (q : K) * v ≠ 0)
    {lam : YoungDiagram} {ℓ k : ℕ}
    (hℓ : ℓ ∈ Finset.Icc 1 (cornerCount lam)) (hk : k ∈ Finset.Icc 1 (cornerCount lam)) :
    jackRatioFactor u v lam ℓ k ≠ 0 := by
  obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Icc.mp hℓ
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  rcases lt_trichotomy k ℓ with hlt | rfl | hgt
  · have hrow := cornerRowZ_lt_cornerRowZ (μ := lam) hk1 hlt (by omega)
    have hcol := cornerColZ_lt_cornerColZ (μ := lam) hlt hℓ2
    have hcol0 := cornerColZ_lt_cornerColZ (μ := lam) (k₁ := k - 1) (k₂ := ℓ) (by omega) hℓ2
    rw [jackRatioFactor_of_lt u v lam hlt]
    exact div_ne_zero
      (mul_ne_zero (sub_ne_neg_fst huv (by omega) (by omega))
        (sub_ne_neg_fst huv (by omega) (by omega)))
      (mul_ne_zero (sub_ne_neg_fst huv (by omega) (by omega))
        (sub_ne_neg_fst huv (by omega) (by omega)))
  · have hrow := cornerRowZ_lt_cornerRowZ (μ := lam) hk1 (show k < k + 1 by omega) (by omega)
    have hcol := cornerColZ_lt_cornerColZ (μ := lam) (k₁ := k - 1) (k₂ := k) (by omega) hk2
    have hd1 : ((cornerRowZ lam k - cornerRowZ lam (k + 1) : ℤ) : K) * u ≠ 0 := by
      simpa using add_ne_of_nonneg huv (a := cornerRowZ lam k - cornerRowZ lam (k + 1)) (b := 0)
        (by omega) le_rfl (Or.inl (by omega))
    have hd2 : ((cornerRowZ lam k - cornerRowZ lam (k + 1) - 1 : ℤ) : K) * u + v ≠ 0 := by
      simpa using add_ne_of_nonneg huv (a := cornerRowZ lam k - cornerRowZ lam (k + 1) - 1) (b := 1)
        (by omega) zero_le_one (Or.inr one_ne_zero)
    have hd3 : u + ((cornerColZ lam k - cornerColZ lam (k - 1) - 1 : ℤ) : K) * v ≠ 0 := by
      simpa using add_ne_of_nonneg huv (a := 1) (b := cornerColZ lam k - cornerColZ lam (k - 1) - 1)
        zero_le_one (by omega) (Or.inl one_ne_zero)
    have hd4 : ((cornerColZ lam k - cornerColZ lam (k - 1) : ℤ) : K) * v ≠ 0 := by
      simpa using add_ne_of_nonneg huv (a := 0) (b := cornerColZ lam k - cornerColZ lam (k - 1))
        le_rfl (by omega) (Or.inr (by omega))
    rw [jackRatioFactor_of_eq]
    exact mul_ne_zero (div_ne_zero one_ne_zero (mul_ne_zero hd1 hd2))
      (div_ne_zero (mul_ne_zero (left_ne_zero_of_linearIndep huv)
        (right_ne_zero_of_linearIndep huv)) (mul_ne_zero hd3 hd4))
  · have hrow1 := cornerRowZ_lt_cornerRowZ (μ := lam) hℓ1 hgt (by omega)
    have hrow2 := cornerRowZ_lt_cornerRowZ (μ := lam) hk1 (show k < k + 1 by omega) (by omega)
    have hcol := cornerColZ_lt_cornerColZ (μ := lam) hgt hk2
    rw [jackRatioFactor_of_gt u v lam hgt]
    exact div_ne_zero
      (mul_ne_zero (sub_ne_nonneg_nonpos huv (by omega) (by omega) (Or.inl (by omega)))
        (sub_ne_nonneg_nonpos huv (by omega) (by omega) (Or.inr (by omega))))
      (mul_ne_zero (sub_ne_nonneg_nonpos huv (by omega) (by omega) (Or.inl (by omega)))
        (sub_ne_nonneg_nonpos huv (by omega) (by omega) (Or.inl (by omega))))

private lemma prod_Ico_div_step_sub (A B : K) (a b : ℕ) (hab : a ≤ b)
    (h1 : ∀ t, a ≤ t → t ≤ b → A - (t : K) * B ≠ 0) :
    ∏ t ∈ Finset.Ico a b, ((A - ((t : K) + 1) * B) / (A - (t : K) * B)) =
      (A - (b : K) * B) / (A - (a : K) * B) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction n with
  | zero => simp [div_self (h1 a le_rfl le_rfl)]
  | succ n ih =>
    have hn : A - ((a + n : ℕ) : K) * B ≠ 0 := h1 (a + n) (by omega) (by omega)
    rw [show a + (n + 1) = (a + n) + 1 by omega, Finset.prod_Ico_succ_top (by omega),
      ih (by omega) (fun t h1t h2t ↦ h1 t h1t (by omega)), div_mul_div_cancel₀' hn]
    push_cast; ring_nf

private lemma prod_Ico_two_div_step_sub (A₁ A₂ B : K) (a b : ℕ) (hab : a ≤ b)
    (h1 : ∀ t, a ≤ t → t ≤ b → A₁ - (t : K) * B ≠ 0)
    (h2 : ∀ t, a ≤ t → t ≤ b → A₂ - (t : K) * B ≠ 0) {g : ℕ → K}
    (hg : ∀ t ∈ Finset.Ico a b,
      g t = ((A₁ - ((t : K) + 1) * B) / (A₁ - (t : K) * B)) *
        ((A₂ - ((t : K) + 1) * B) / (A₂ - (t : K) * B))) :
    ∏ t ∈ Finset.Ico a b, g t =
      ((A₁ - (b : K) * B) * (A₂ - (b : K) * B)) /
        ((A₁ - (a : K) * B) * (A₂ - (a : K) * B)) := by
  rw [Finset.prod_congr rfl hg, Finset.prod_mul_distrib,
    prod_Ico_div_step_sub A₁ B a b hab h1, prod_Ico_div_step_sub A₂ B a b hab h2,
    div_mul_div_comm]

private lemma prod_Icc_split_at {M : Type*} [CommMonoid M] {m ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ m) (f : ℕ → M) :
    ∏ k ∈ Finset.Icc 1 m, f k =
      (∏ k ∈ Finset.Icc 1 (ℓ - 1), f k) * f ℓ * (∏ k ∈ Finset.Icc (ℓ + 1) m, f k) := by
  have h1 : Finset.Icc 1 m = Finset.Icc 1 ℓ ∪ Finset.Icc (ℓ + 1) m := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd1 : Disjoint (Finset.Icc 1 ℓ) (Finset.Icc (ℓ + 1) m) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have h2 : Finset.Icc 1 ℓ = insert ℓ (Finset.Icc 1 (ℓ - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.prod_union hd1, h2,
    Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), mul_comm (f ℓ)]

private lemma int_cast_eq {n : ℕ} {z : ℤ} (h : (n : ℤ) = z) : (n : K) = (z : K) := by
  simpa using congrArg (Int.cast (R := K)) h

private lemma prod_row_plateau_lt {u v : K}
    (huv : ∀ p q : ℕ, (p, q) ≠ (0, 0) → (p : K) * u + (q : K) * v ≠ 0)
    {lam : YoungDiagram} {c : ℕ × ℕ} (hc : lam.IsCorner c)
    {ℓ k : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ cornerCount lam)
    (hc1 : (c.1 : ℤ) = cornerRowZ lam ℓ) (hc2 : (c.2 : ℤ) = cornerColZ lam ℓ)
    (hk1 : 1 ≤ k) (hklt : k < ℓ) :
    ∏ j ∈ Finset.Ico (cornerColZ lam (k - 1) + 1).toNat ((cornerColZ lam k).toNat + 1),
        ((upperHookLength u v lam (c.1, j) - v) * (lowerHookLength u v lam (c.1, j) - v)) /
          (upperHookLength u v lam (c.1, j) * lowerHookLength u v lam (c.1, j)) =
      jackRatioFactor u v lam ℓ k := by
  have hcol_k := cornerColZ_lt_cornerColZ (μ := lam) (k₁ := k - 1) (k₂ := k) (by omega) (by omega)
  have hcol_ℓ := cornerColZ_lt_cornerColZ (μ := lam) hklt hℓ2
  have hrow_k := cornerRowZ_lt_cornerRowZ (μ := lam) hk1 hklt (by omega)
  have hge_km1 := cornerColZ_ge_neg_one lam (k - 1)
  have hcast_k := toNat_cornerColZ_cast (μ := lam) hk1 (by omega)
  have hcast_ℓ := toNat_cornerColZ_cast (μ := lam) hℓ1 hℓ2
  set a := (cornerColZ lam (k - 1) + 1).toNat
  set b := (cornerColZ lam k).toNat + 1
  have ha_z : (a : ℤ) = cornerColZ lam (k - 1) + 1 := Int.toNat_of_nonneg (by omega)
  have hb_z : (b : ℤ) = cornerColZ lam k + 1 := by omega
  let A₁ : K := ((cornerRowZ lam k - cornerRowZ lam ℓ : ℤ) : K) * u +
    ((cornerColZ lam ℓ + 1 : ℤ) : K) * v
  let A₂ : K := ((cornerRowZ lam k - cornerRowZ lam ℓ + 1 : ℤ) : K) * u +
    (cornerColZ lam ℓ : K) * v
  rw [prod_Ico_two_div_step_sub A₁ A₂ v a b (by omega)
    (fun t _ htb ↦ by
      convert add_ne_of_nonneg huv (a := cornerRowZ lam k - cornerRowZ lam ℓ)
        (b := cornerColZ lam ℓ + 1 - (t : ℤ)) (by omega) (by omega) (Or.inl (by omega)) using 1
      dsimp only [A₁]; push_cast; ring)
    (fun t _ htb ↦ by
      convert add_ne_of_nonneg huv (a := cornerRowZ lam k - cornerRowZ lam ℓ + 1)
        (b := cornerColZ lam ℓ - (t : ℤ)) (by omega) (by omega) (Or.inl (by omega)) using 1
      dsimp only [A₂]; push_cast; ring)]
  · rw [int_cast_eq ha_z, int_cast_eq hb_z, jackRatioFactor_of_lt u v lam hklt]
    dsimp only [A₁, A₂]; push_cast; congr 1 <;> ring
  · intro j hj; obtain ⟨hja, hjb⟩ := Finset.mem_Ico.mp hj
    have hp := int_cast_eq (K := K)
      (natCast_colLen_eq_of_cornerColZ_lt_of_le (μ := lam) (j :=
        j) hk1 (by omega) (by omega) (by omega))
    rw [IsCorner.upperHookLength_of_lt_snd hc (by omega),
      IsCorner.lowerHookLength_of_lt_snd hc (by omega),
      hp, int_cast_eq hc1, int_cast_eq hc2, mul_div_mul_comm]
    dsimp only [A₁, A₂]; push_cast; congr 1 <;> congr 1 <;> ring

private lemma prod_col_plateau_gt {u v : K}
    (huv : ∀ p q : ℕ, (p, q) ≠ (0, 0) → (p : K) * u + (q : K) * v ≠ 0)
    {lam : YoungDiagram} {c : ℕ × ℕ} (hc : lam.IsCorner c)
    {ℓ k : ℕ} (hℓ1 : 1 ≤ ℓ) (hk2 : k ≤ cornerCount lam)
    (hc1 : (c.1 : ℤ) = cornerRowZ lam ℓ) (hc2 : (c.2 : ℤ) = cornerColZ lam ℓ)
    (hkgt : ℓ < k) :
    ∏ i ∈ Finset.Ico (cornerRowZ lam (k + 1) + 1).toNat ((cornerRowZ lam k).toNat + 1),
        ((upperHookLength u v lam (i, c.2) - u) * (lowerHookLength u v lam (i, c.2) - u)) /
          (upperHookLength u v lam (i, c.2) * lowerHookLength u v lam (i, c.2)) =
      jackRatioFactor u v lam ℓ k := by
  have hk1 : 1 ≤ k := by omega
  have hrow_k1 := cornerRowZ_lt_cornerRowZ (μ := lam) hk1 (show k < k + 1 by omega) (by omega)
  have hrow_ℓ := cornerRowZ_lt_cornerRowZ (μ := lam) hℓ1 hkgt (by omega)
  have hcol_k := cornerColZ_lt_cornerColZ (μ := lam) hkgt hk2
  have hge_kp1 := cornerRowZ_ge_neg_one lam (k + 1)
  have hcast_k := toNat_cornerRowZ_cast (μ := lam) hk1 hk2
  have hcast_ℓ := toNat_cornerRowZ_cast (μ := lam) hℓ1 (by omega)
  set a := (cornerRowZ lam (k + 1) + 1).toNat
  set b := (cornerRowZ lam k).toNat + 1
  have ha_z : (a : ℤ) = cornerRowZ lam (k + 1) + 1 := Int.toNat_of_nonneg (by omega)
  have hb_z : (b : ℤ) = cornerRowZ lam k + 1 := by omega
  let A₁ : K := (cornerRowZ lam ℓ : K) * u +
    ((cornerColZ lam k + 1 - cornerColZ lam ℓ : ℤ) : K) * v
  let A₂ : K := ((cornerRowZ lam ℓ + 1 : ℤ) : K) * u +
    ((cornerColZ lam k - cornerColZ lam ℓ : ℤ) : K) * v
  rw [prod_Ico_two_div_step_sub A₁ A₂ u a b (by omega)
    (fun t _ htb ↦ by
      convert add_ne_of_nonneg huv (a := cornerRowZ lam ℓ - (t : ℤ))
        (b := cornerColZ lam k + 1 - cornerColZ lam ℓ) (by omega) (by omega) (Or.inr (by omega))
        using 1
      dsimp only [A₁]; push_cast; ring)
    (fun t _ htb ↦ by
      convert add_ne_of_nonneg huv (a := cornerRowZ lam ℓ + 1 - (t : ℤ))
        (b := cornerColZ lam k - cornerColZ lam ℓ) (by omega) (by omega) (Or.inr (by omega))
        using 1
      dsimp only [A₂]; push_cast; ring)]
  · rw [int_cast_eq ha_z, int_cast_eq hb_z, jackRatioFactor_of_gt u v lam hkgt]
    dsimp only [A₁, A₂]; push_cast; congr 1 <;> ring
  · intro i hi; obtain ⟨hia, hib⟩ := Finset.mem_Ico.mp hi
    have hp := int_cast_eq (K := K)
      (natCast_rowLen_eq_of_cornerRowZ_lt_of_le (μ := lam) (i := i) hk1 hk2 (by omega) (by omega))
    rw [IsCorner.upperHookLength_of_lt_fst hc (by omega),
      IsCorner.lowerHookLength_of_lt_fst hc (by omega),
      hp, int_cast_eq hc1, int_cast_eq hc2, mul_div_mul_comm]
    dsimp only [A₁, A₂]; push_cast; congr 1 <;> congr 1 <;> ring

private lemma prod_row_col_plateau_eq {u v : K}
    (huv : ∀ p q : ℕ, (p, q) ≠ (0, 0) → (p : K) * u + (q : K) * v ≠ 0)
    {lam : YoungDiagram} {c : ℕ × ℕ} (hc : lam.IsCorner c)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ cornerCount lam)
    (hc1 : (c.1 : ℤ) = cornerRowZ lam ℓ) (hc2 : (c.2 : ℤ) = cornerColZ lam ℓ) :
    (u * v)⁻¹ *
      (∏ j ∈ Finset.Ico (cornerColZ lam (ℓ - 1) + 1).toNat c.2,
        ((upperHookLength u v lam (c.1, j) - v) * (lowerHookLength u v lam (c.1, j) - v)) /
          (upperHookLength u v lam (c.1, j) * lowerHookLength u v lam (c.1, j))) *
      (∏ i ∈ Finset.Ico (cornerRowZ lam (ℓ + 1) + 1).toNat c.1,
        ((upperHookLength u v lam (i, c.2) - u) * (lowerHookLength u v lam (i, c.2) - u)) /
          (upperHookLength u v lam (i, c.2) * lowerHookLength u v lam (i, c.2))) =
      jackRatioFactor u v lam ℓ ℓ := by
  have hcol := cornerColZ_lt_cornerColZ (μ := lam) (k₁ := ℓ - 1) (k₂ := ℓ) (by omega) hℓ2
  have hrow := cornerRowZ_lt_cornerRowZ (μ := lam) hℓ1 (show ℓ < ℓ + 1 by omega) (by omega)
  have hge_col := cornerColZ_ge_neg_one lam (ℓ - 1)
  have hge_row := cornerRowZ_ge_neg_one lam (ℓ + 1)
  set aCol := (cornerColZ lam (ℓ - 1) + 1).toNat
  set aRow := (cornerRowZ lam (ℓ + 1) + 1).toNat
  have haCol_z : (aCol : ℤ) = cornerColZ lam (ℓ - 1) + 1 := Int.toNat_of_nonneg (by omega)
  have haRow_z : (aRow : ℤ) = cornerRowZ lam (ℓ + 1) + 1 := Int.toNat_of_nonneg (by omega)
  let C₁ : K := ((cornerColZ lam ℓ + 1 : ℤ) : K) * v
  let C₂ : K := u + (cornerColZ lam ℓ : K) * v
  have hColProd :
      ∏ j ∈ Finset.Ico aCol c.2,
        ((upperHookLength u v lam (c.1, j) - v) * (lowerHookLength u v lam (c.1, j) - v)) /
          (upperHookLength u v lam (c.1, j) * lowerHookLength u v lam (c.1, j)) =
      (u * v) / ((u + ((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) - 1 : ℤ) : K) * v) *
        (((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) : ℤ) : K) * v)) := by
    rw [prod_Ico_two_div_step_sub C₁ C₂ v aCol c.2 (by omega)
      (fun j _ hjc ↦ by
        convert add_ne_of_nonneg huv (a := 0) (b := cornerColZ lam ℓ + 1 - (j : ℤ))
          le_rfl (by omega) (Or.inr (by omega)) using 1
        dsimp only [C₁]; push_cast; ring)
      (fun j _ hjc ↦ by
        convert add_ne_of_nonneg huv (a := 1) (b := cornerColZ lam ℓ - (j : ℤ))
          zero_le_one (by omega) (Or.inl one_ne_zero) using 1
        dsimp only [C₂]; push_cast; ring)]
    · rw [int_cast_eq haCol_z, int_cast_eq hc2]; dsimp only [C₁, C₂]; push_cast; congr 1 <;> ring
    · intro j hj; obtain ⟨hja, hjc2⟩ := Finset.mem_Ico.mp hj
      have hp := int_cast_eq (K := K)
        (natCast_colLen_eq_of_cornerColZ_lt_of_le (μ := lam) (j := j) hℓ1 hℓ2 (by omega) (by omega))
      rw [IsCorner.upperHookLength_of_lt_snd hc hjc2, IsCorner.lowerHookLength_of_lt_snd hc hjc2,
        hp, int_cast_eq hc1, int_cast_eq hc2, mul_div_mul_comm]
      dsimp only [C₁, C₂]; push_cast; congr 1 <;> congr 1 <;> ring
  let R₁ : K := (cornerRowZ lam ℓ : K) * u + v
  let R₂ : K := ((cornerRowZ lam ℓ + 1 : ℤ) : K) * u
  have hRowProd :
      ∏ i ∈ Finset.Ico aRow c.1,
        ((upperHookLength u v lam (i, c.2) - u) * (lowerHookLength u v lam (i, c.2) - u)) /
          (upperHookLength u v lam (i, c.2) * lowerHookLength u v lam (i, c.2)) =
      (u * v) / (((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) : ℤ) : K) * u *
        (((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) - 1 : ℤ) : K) * u + v)) := by
    rw [prod_Ico_two_div_step_sub R₁ R₂ u aRow c.1 (by omega)
      (fun i _ hic ↦ by
        convert add_ne_of_nonneg huv (a := cornerRowZ lam ℓ - (i : ℤ)) (b := 1)
          (by omega) zero_le_one (Or.inr one_ne_zero) using 1
        dsimp only [R₁]; push_cast; ring)
      (fun i _ hic ↦ by
        convert add_ne_of_nonneg huv (a := cornerRowZ lam ℓ + 1 - (i : ℤ)) (b := 0)
          (by omega) le_rfl (Or.inl (by omega)) using 1
        dsimp only [R₂]; push_cast; ring)]
    · rw [int_cast_eq haRow_z, int_cast_eq hc1]; dsimp only [R₁, R₂]; push_cast; congr 1 <;> ring
    · intro i hi; obtain ⟨hia, hic1⟩ := Finset.mem_Ico.mp hi
      have hp := int_cast_eq (K := K)
        (natCast_rowLen_eq_of_cornerRowZ_lt_of_le (μ := lam) (i := i) hℓ1 hℓ2 (by omega) (by omega))
      rw [IsCorner.upperHookLength_of_lt_fst hc hic1, IsCorner.lowerHookLength_of_lt_fst hc hic1,
        hp, int_cast_eq hc1, int_cast_eq hc2, mul_div_mul_comm]
      dsimp only [R₁, R₂]; push_cast; congr 1 <;> congr 1 <;> ring
  have huv_ne : u * v ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_linearIndep huv) (right_ne_zero_of_linearIndep huv)
  rw [hColProd, hRowProd, jackRatioFactor_of_eq]
  rw [div_eq_mul_inv (u * v), ← mul_assoc (u * v)⁻¹ (u * v), inv_mul_cancel₀ huv_ne, one_mul,
    ← one_div]
  ring

private lemma prod_Ico_chain {M : Type*} [CommMonoid M] (a b : ℕ) (hab : a ≤ b) (g : ℕ → ℕ)
    (hmono : ∀ k, a ≤ k → k < b → g k ≤ g (k + 1)) (f : ℕ → M) :
    ∏ k ∈ Finset.Ico a b, ∏ t ∈ Finset.Ico (g k) (g (k + 1)), f t =
      ∏ t ∈ Finset.Ico (g a) (g b), f t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : g a ≤ g (a + n) := by
      clear ih hab
      induction n with
      | zero => exact le_rfl
      | succ m ihm =>
        exact (ihm (fun k hk1 hk2 ↦ hmono k hk1 (by omega))).trans
          (hmono (a + m) (by omega) (by omega))
    have h2 : g (a + n) ≤ g (a + n + 1) := hmono (a + n) (by omega) (by omega)
    rw [show a + (n + 1) = (a + n) + 1 by omega, Finset.prod_Ico_succ_top (by omega),
      ih (by omega) (fun k hk1 hk2 ↦ hmono k hk1 (by omega)), Finset.prod_Ico_consecutive f h1 h2]

private lemma prod_range_col_split {M : Type*} [CommMonoid M] {lam : YoungDiagram} {ℓ c2 : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ cornerCount lam) (hc2 : (c2 : ℤ) = cornerColZ lam ℓ) (f : ℕ → M) :
    ∏ j ∈ Finset.range c2, f j =
      (∏ k ∈ Finset.Icc 1 (ℓ - 1),
        ∏ j ∈ Finset.Ico (cornerColZ lam (k - 1) + 1).toNat ((cornerColZ lam k).toNat + 1), f j) *
      (∏ j ∈ Finset.Ico (cornerColZ lam (ℓ - 1) + 1).toNat c2, f j) := by
  let g : ℕ → ℕ := fun k ↦ (cornerColZ lam (k - 1) + 1).toNat
  have hg_succ : ∀ k ∈ Finset.Icc 1 (ℓ - 1), g (k + 1) = (cornerColZ lam k).toNat + 1 := by
    intro k hk; obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have := cornerColZ_nonneg (μ := lam) hk1 (by omega); have := toNat_cornerColZ_cast (μ :=
      lam) hk1 (by omega)
    dsimp only [g]; rw [Nat.add_sub_cancel]; omega
  have hmono : ∀ k, 1 ≤ k → k < ℓ → g k ≤ g (k + 1) := fun k hk1 hklt ↦ by
    have := cornerColZ_lt_cornerColZ (μ := lam) (k₁ := k - 1) (k₂ := k) (by omega) (by omega)
    have := cornerColZ_ge_neg_one lam (k - 1); have := cornerColZ_ge_neg_one lam k
    dsimp only [g]; rw [Nat.add_sub_cancel]; omega
  have hIcc : Finset.Icc 1 (ℓ - 1) = Finset.Ico 1 ℓ := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hle_c2 : g ℓ ≤ c2 := by
    have := cornerColZ_lt_cornerColZ (μ := lam) (k₁ := ℓ - 1) (k₂ := ℓ) (by omega) hℓ2
    have := cornerColZ_ge_neg_one lam (ℓ - 1); dsimp only [g]; omega
  rw [Finset.prod_congr hIcc (fun k hk ↦ by rw [← hg_succ k (hIcc ▸ hk)]),
    prod_Ico_chain 1 ℓ hℓ1 g hmono f, show g 1 = 0 by simp [g],
    Finset.prod_Ico_consecutive f (Nat.zero_le _) hle_c2, Nat.Ico_zero_eq_range]

private lemma prod_range_row_split {M : Type*} [CommMonoid M] {lam : YoungDiagram} {ℓ c1 : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ cornerCount lam) (hc1 : (c1 : ℤ) = cornerRowZ lam ℓ) (f : ℕ → M) :
    ∏ i ∈ Finset.range c1, f i =
      (∏ i ∈ Finset.Ico (cornerRowZ lam (ℓ + 1) + 1).toNat c1, f i) *
      (∏ k ∈ Finset.Icc (ℓ + 1) (cornerCount lam),
        ∏ i ∈ Finset.Ico (cornerRowZ lam (k + 1) + 1).toNat ((cornerRowZ lam k).toNat + 1),
          f i) := by
  set m := cornerCount lam
  let g : ℕ → ℕ := fun t ↦ (cornerRowZ lam (m + 1 - t) + 1).toNat
  have hmono : ∀ t, 0 ≤ t → t < m - ℓ → g t ≤ g (t + 1) := fun t _ ht ↦ by
    have := cornerRowZ_lt_cornerRowZ (μ := lam) (k₁ := m + 1 - (t + 1)) (k₂ := m + 1 - t)
      (by omega) (by omega) (by omega)
    have := cornerRowZ_ge_neg_one lam (m + 1 - t)
    have := cornerRowZ_ge_neg_one lam (m + 1 - (t + 1)); dsimp only [g]; omega
  have hbij :
      (∏ k ∈ Finset.Icc (ℓ + 1) m,
        ∏ i ∈ Finset.Ico (cornerRowZ lam (k + 1) + 1).toNat ((cornerRowZ lam k).toNat + 1), f i) =
      ∏ t ∈ Finset.Ico 0 (m - ℓ), ∏ i ∈ Finset.Ico (g t) (g (t + 1)), f i := by
    symm
    refine Finset.prod_bij (fun t _ ↦ m - t)
      (fun t ht ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp ht).2; omega, by omega⟩)
      (fun t₁ ht₁ t₂ ht₂ h ↦ by
        have := (Finset.mem_Ico.mp ht₁).2; have := (Finset.mem_Ico.mp ht₂).2; omega)
      (fun k hk ↦ by
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
        exact ⟨m - k, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩)
      (fun t ht ↦ ?_)
    have ht_lt := (Finset.mem_Ico.mp ht).2
    have := toNat_cornerRowZ_cast (μ := lam) (k := m - t) (by omega) (by omega)
    have := cornerRowZ_nonneg (μ := lam) (k := m - t) (by omega) (by omega)
    rw [show g t = (cornerRowZ lam (m - t + 1) + 1).toNat by
        dsimp only [g]; rw [show m + 1 - t = m - t + 1 by omega],
      show g (t + 1) = (cornerRowZ lam (m - t)).toNat + 1 by
        dsimp only [g]; rw [show m + 1 - (t + 1) = m - t by omega]; omega]
  have hg_top : g (m - ℓ) = (cornerRowZ lam (ℓ + 1) + 1).toNat := by
    dsimp only [g]; rw [show m + 1 - (m - ℓ) = ℓ + 1 by omega]
  have hle_c1 : (cornerRowZ lam (ℓ + 1) + 1).toNat ≤ c1 := by
    have := cornerRowZ_lt_cornerRowZ (μ := lam) hℓ1 (show ℓ < ℓ + 1 by omega) (by omega)
    have := cornerRowZ_ge_neg_one lam (ℓ + 1); omega
  rw [hbij, prod_Ico_chain 0 (m - ℓ) (Nat.zero_le _) g hmono f,
    show g 0 = 0 by simp [g, m], hg_top, mul_comm,
    Finset.prod_Ico_consecutive f (Nat.zero_le _) hle_c1, Nat.Ico_zero_eq_range]

/-- **Corner-plateau telescoping of the single-box Jack–Plancherel weight ratio.**
For Young diagrams `μ ≤ lam` with `μ.card + 1 = lam.card` and field parameters `u, v ∈ K`
satisfying `p * u + q * v ≠ 0` on `ℕ² \ {(0, 0)}`,
$$\frac{w_{\mathrm{Jack}}(u, v; \lambda)}{w_{\mathrm{Jack}}(u, v; \mu)} =
  \prod_{k=1}^{\mathrm{cornerCount}(\lambda)} A_\ell(k).$$ -/
theorem jackPlancherelWeight_div_eq_prod_corners {u v : K}
    (huv : ∀ p q : ℕ, (p, q) ≠ (0, 0) → (p : K) * u + (q : K) * v ≠ 0)
    {μ lam : YoungDiagram} (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    jackPlancherelWeight u v lam / jackPlancherelWeight u v μ =
      ∏ k ∈ Finset.Icc 1 (cornerCount lam),
        jackRatioFactor u v lam (removedCornerIdx μ lam) k := by
  set c := removedCornerCell μ lam
  set ℓ := removedCornerIdx μ lam
  have hc : lam.IsCorner c := isCorner_removedCornerCell hcard hle
  obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Icc.mp (removedCornerIdx_mem_Icc hcard hle)
  have hc1 : (c.1 : ℤ) = cornerRowZ lam ℓ := fst_removedCornerCell_cast hcard hle
  have hc2 : (c.2 : ℤ) = cornerColZ lam ℓ := snd_removedCornerCell_cast hcard hle
  rw [← erase_removedCornerCell hcard hle, IsCorner.jackPlancherelWeight_div_erase_sub hc huv,
    prod_range_col_split hℓ1 hℓ2 hc2, prod_range_row_split hℓ1 hℓ2 hc1]
  have hlt_prod := Finset.prod_congr (rfl : Finset.Icc 1 (ℓ - 1) = _) fun k hk ↦
    prod_row_plateau_lt huv hc hℓ1 hℓ2 hc1 hc2 (Finset.mem_Icc.mp hk).1
      (by have := (Finset.mem_Icc.mp hk).2; omega)
  have hgt_prod := Finset.prod_congr (rfl : Finset.Icc (ℓ + 1) (cornerCount lam) = _) fun k hk ↦
    prod_col_plateau_gt huv hc hℓ1 (Finset.mem_Icc.mp hk).2 hc1 hc2
      (by have := (Finset.mem_Icc.mp hk).1; omega)
  rw [hlt_prod, hgt_prod, prod_Icc_split_at hℓ1 hℓ2,
    ← prod_row_col_plateau_eq huv hc hℓ1 hℓ2 hc1 hc2]
  ring

/-- Ordered-field specialization (`0 < u, 0 < v`) of
`PaperLib.YoungDiagram.jackPlancherelWeight_div_eq_prod_corners`. -/
theorem jackPlancherelWeight_div_eq_prod_corners_of_pos [LinearOrder K] [IsStrictOrderedRing K]
    {u v : K} (hu : 0 < u) (hv : 0 < v)
    {μ lam : YoungDiagram} (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    jackPlancherelWeight u v lam / jackPlancherelWeight u v μ =
      ∏ k ∈ Finset.Icc 1 (cornerCount lam),
        jackRatioFactor u v lam (removedCornerIdx μ lam) k :=
  jackPlancherelWeight_div_eq_prod_corners (JackPlancherel.natLinearIndep_of_pos hu hv) hcard hle

end PlateauTelescoping

end JackPlancherelWeightField

/-! ### Benchmark check on `μ = (3, 2)` -/

section BenchmarkThreeTwo

variable {R : Type*} [CommSemiring R]

private theorem colLen_eq_of_mem_of_notMem {μ : YoungDiagram} {i j : ℕ}
    (hmem : (i, j) ∈ μ) (hnot : (i + 1, j) ∉ μ) : μ.colLen j = i + 1 := by
  have := mem_iff_lt_colLen.mp hmem
  have := mt mem_iff_lt_colLen.mpr hnot; omega

private theorem armLeg_three_two :
    let μ := ofRowLens [3, 2] (by decide)
    μ.armLength (0, 0) = 2 ∧ μ.legLength (0, 0) = 1 ∧
      μ.armLength (0, 1) = 1 ∧ μ.legLength (0, 1) = 1 ∧
      μ.armLength (0, 2) = 0 ∧ μ.legLength (0, 2) = 0 ∧
      μ.armLength (1, 0) = 1 ∧ μ.legLength (1, 0) = 0 ∧
      μ.armLength (1, 1) = 0 ∧ μ.legLength (1, 1) = 0 := by
  intro μ
  have hr0 : μ.rowLen 0 = 3 := rowLen_ofRowLens ⟨0, by decide⟩
  have hr1 : μ.rowLen 1 = 2 := rowLen_ofRowLens ⟨1, by decide⟩
  have hc0 : μ.colLen 0 = 2 := colLen_eq_of_mem_of_notMem (by decide) (by decide)
  have hc1 : μ.colLen 1 = 2 := colLen_eq_of_mem_of_notMem (by decide) (by decide)
  have hc2 : μ.colLen 2 = 1 := colLen_eq_of_mem_of_notMem (by decide) (by decide)
  simp [armLength_def, legLength_def, hr0, hr1, hc0, hc1, hc2]

/-- Explicit benchmark evaluation of `upperHookLength` on all five cells of `μ = (3, 2)`:
`u + 3 * v`, `u + 2 * v`, `v`, `2 * v`, and `v`. -/
theorem upperHookLength_three_two (u v : R) :
    let μ := ofRowLens [3, 2] (by decide)
    upperHookLength u v μ (0, 0) = u + 3 * v ∧ upperHookLength u v μ (0, 1) = u + 2 * v ∧
      upperHookLength u v μ (0, 2) = v ∧ upperHookLength u v μ (1, 0) = 2 * v ∧
      upperHookLength u v μ (1, 1) = v := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := armLeg_three_two
  simp only [upperHookLength_def, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  push_cast; refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Explicit benchmark evaluation of `lowerHookLength` on all five cells of `μ = (3, 2)`:
`2 * u + 2 * v`, `2 * u + v`, `u`, `u + v`, and `u`. -/
theorem lowerHookLength_three_two (u v : R) :
    let μ := ofRowLens [3, 2] (by decide)
    lowerHookLength u v μ (0, 0) = 2 * u + 2 * v ∧ lowerHookLength u v μ (0, 1) = 2 * u + v ∧
      lowerHookLength u v μ (0, 2) = u ∧ lowerHookLength u v μ (1, 0) = u + v ∧
      lowerHookLength u v μ (1, 1) = u := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := armLeg_three_two
  simp only [lowerHookLength_def, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  push_cast; refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Explicit benchmark evaluation of `jackPlancherelWeight u v (3, 2)` in any field `K`:
$$\bigl(2 u^2 v^3 (u + v)(2u + v)(u + 2v)(2u + 2v)(u + 3v)\bigr)^{-1}.$$ -/
theorem jackPlancherelWeight_three_two {K : Type*} [Field K] (u v : K) :
    jackPlancherelWeight u v (ofRowLens [3, 2] (by decide)) =
      (2 * u ^ 2 * v ^ 3 * (u + v) * (2 * u + v) * (u + 2 * v) *
        (2 * u + 2 * v) * (u + 3 * v))⁻¹ := by
  set μ := ofRowLens [3, 2] (by decide)
  have hcells : μ.cells = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)} := by
    ext ⟨r, c⟩; rw [mem_cells, mem_ofRowLens]
    rcases r with _ | _ | r <;> simp <;> omega
  obtain ⟨hu00, hu01, hu02, hu10, hu11⟩ := upperHookLength_three_two u v
  obtain ⟨hl00, hl01, hl02, hl10, hl11⟩ := lowerHookLength_three_two u v
  rw [jackPlancherelWeight_def, hcells, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton,
    hu00, hl00, hu01, hl01, hu02, hl02, hu10, hl10, hu11, hl11]
  congr 1; ring

/-- Specialization of `jackPlancherelWeight` at `u = v = 1` on `(3, 2)`: `1 / 576`. -/
theorem jackPlancherelWeight_one_one_three_two {K : Type*} [Field K] :
    jackPlancherelWeight (1 : K) 1 (ofRowLens [3, 2] (by decide)) = 1 / 576 := by
  rw [jackPlancherelWeight_three_two, one_div]; congr 1; norm_num

end BenchmarkThreeTwo

end PaperLib.YoungDiagram
