/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

import PaperLib.NumberTheory.EulerBrick.PythagoreanProduct
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Init

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The Unit-Square Rational Distance Problem, Dihedral Symmetries, and Conjectures

This module develops the homogeneous integer and rational unit-square carriers for Dodge's (1976)
and Guy's (Problem D19) unit-square rational distance problem, establishes dihedral $D_4$ square
symmetries, scaling invariance, and primitive reduction, formulates the global and fixed
side-ratio open conjectures as `Prop` predicates under standard Lean axioms, and proves concrete
three-vertex integer-distance sharpness witnesses.

## Main definitions

- `PaperLib.Diophantine.IsRationalDistanceSquare`: homogeneous integer formulation of a point
  $(x, y) \in [0, z]^2 \cap \mathbb{Z}^2$ in a square of side $z > 0$ with four integer Euclidean
  distances to the vertices.
- `PaperLib.Diophantine.IsPrimitiveRationalDistanceSquare`: primitive integer solutions with
  $\gcd(\gcd(x, y), z) = 1$.
- `PaperLib.Diophantine.IsUnitSquareRationalDistancePoint`: rational unit-square formulation on
  $[0, 1]^2 \cap \mathbb{Q}^2$.
- `PaperLib.Diophantine.IsThreeVertexDistanceSquare`: primitive interior points in $(0, z)^2$ with
  integer distances to $(0, 0)$, $(z, z)$, and at least one of $(0, z)$ or $(z, 0)$.
- `PaperLib.Diophantine.RationalDistanceSquareConjecture`,
  `PaperLib.Diophantine.RationalDistanceSquareSideRatioConjecture`,
  `PaperLib.Diophantine.RationalDistanceSquarePrimeSideRatioHypothesis`: global, fixed side-ratio,
  and prime side-ratio open conjecture predicates under standard Lean axioms.

## Main results

- `PaperLib.Diophantine.IsRationalDistanceSquare.reflect_x`,
  `PaperLib.Diophantine.IsRationalDistanceSquare.reflect_y`,
  `PaperLib.Diophantine.IsRationalDistanceSquare.swap_xy`,
  `PaperLib.Diophantine.IsPrimitiveRationalDistanceSquare.reflect_x`,
  `PaperLib.Diophantine.IsPrimitiveRationalDistanceSquare.reflect_y`,
  `PaperLib.Diophantine.IsPrimitiveRationalDistanceSquare.swap_xy`,
  `PaperLib.Diophantine.IsUnitSquareRationalDistancePoint.reflect_x`,
  `PaperLib.Diophantine.IsUnitSquareRationalDistancePoint.reflect_y`,
  `PaperLib.Diophantine.IsUnitSquareRationalDistancePoint.swap_xy`: dihedral $D_4$ invariance.
- `PaperLib.Diophantine.IsRationalDistanceSquare.mul_left`,
  `PaperLib.Diophantine.isRationalDistanceSquare_mul_left_iff`,
  `PaperLib.Diophantine.IsRationalDistanceSquare.exists_primitive`,
  `PaperLib.Diophantine.exists_isRationalDistanceSquare_iff_exists_primitive`,
  `PaperLib.Diophantine.IsRationalDistanceSquare.toUnitSquare`,
  `PaperLib.Diophantine.IsUnitSquareRationalDistancePoint.exists_isRationalDistanceSquare`,
  `PaperLib.Diophantine.exists_unitSquareRationalDistancePoint_iff_exists_isRationalDistanceSquare`,
  `PaperLib.Diophantine.exists_unitSquareRationalDistancePoint_iff_exists_primitive`: homogeneous
  scaling, primitive reduction, and unit-square equivalence.
- `PaperLib.Diophantine.rationalDistanceSquareConjecture_iff_not_exists_primitive`,
  `PaperLib.Diophantine.rationalDistanceSquareConjecture_iff_not_exists_unitSquarePoint`,
  `PaperLib.Diophantine.RationalDistanceSquareConjecture.sideRatio`,
  `PaperLib.Diophantine.RationalDistanceSquareConjecture.primeSideRatio`,
  `PaperLib.Diophantine.rationalDistanceSquareSideRatioConjecture_zero`: conjecture reductions and
  unconditional $n = 0$ base case.
- `PaperLib.Diophantine.isThreeVertexDistanceSquare_7_24_52`,
  `PaperLib.Diophantine.not_isRationalDistanceSquare_7_24_52`,
  `PaperLib.Diophantine.isThreeVertexDistanceSquare_297_304_700`,
  `PaperLib.Diophantine.not_isRationalDistanceSquare_297_304_700`,
  `PaperLib.Diophantine.exists_isThreeVertexDistanceSquare`: concrete primitive interior
  three-vertex witnesses and four-vertex non-membership.

## References

- C. W. Dodge, *Problem 966*, Math. Mag. **49** (1976), 43.
- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, 2004, Problem D19,
  doi:10.1007/978-0-387-26677-0.
- P. Brass, W. Moser, and J. Pach, *Research Problems in Discrete Geometry*, Springer, 2005, §5.11,
  doi:10.1007/0-387-29929-7.
* Yasushi Ieno, *Other special cases of a square problem*, arXiv:2111.02888 (2021) (source
  licensed under CC BY 4.0).

## Tags

Diophantine equations, rational distance problem, unit square, open conjectures
-/

public section

namespace PaperLib.Diophantine

/-! ### Carriers for the unit-square rational and integer distance problems -/

/-- An integer triple $(x, y, z) \in \mathbb{Z}^3$ is a *rational-distance square configuration*
(in homogeneous integer coordinates) if $z > 0$, $0 \le x \le z$, $0 \le y \le z$, and all four
squared Euclidean distances $x^2 + y^2$, $x^2 + (z - y)^2$, $(z - x)^2 + (z - y)^2$, and
$(z - x)^2 + y^2$ from $P(x, y)$ to the four vertices $(0, 0), (0, z), (z, z), (z, 0)$ of the
square $[0, z]^2$ are perfect squares in $\mathbb{Z}$. -/
def IsRationalDistanceSquare (x y z : ℤ) : Prop :=
  0 ≤ x ∧ x ≤ z ∧ 0 ≤ y ∧ y ≤ z ∧ 0 < z ∧
    IsSquare (x ^ 2 + y ^ 2) ∧
    IsSquare (x ^ 2 + (z - y) ^ 2) ∧
    IsSquare ((z - x) ^ 2 + (z - y) ^ 2) ∧
    IsSquare ((z - x) ^ 2 + y ^ 2)

/-- Defining formula for `PaperLib.Diophantine.IsRationalDistanceSquare`. -/
theorem isRationalDistanceSquare_def (x y z : ℤ) :
    IsRationalDistanceSquare x y z =
      (0 ≤ x ∧ x ≤ z ∧ 0 ≤ y ∧ y ≤ z ∧ 0 < z ∧
        IsSquare (x ^ 2 + y ^ 2) ∧
        IsSquare (x ^ 2 + (z - y) ^ 2) ∧
        IsSquare ((z - x) ^ 2 + (z - y) ^ 2) ∧
        IsSquare ((z - x) ^ 2 + y ^ 2)) := by
  rfl

/-- Characterization of `PaperLib.Diophantine.IsRationalDistanceSquare`. -/
@[grind =]
theorem isRationalDistanceSquare_iff {x y z : ℤ} :
    IsRationalDistanceSquare x y z ↔
      0 ≤ x ∧ x ≤ z ∧ 0 ≤ y ∧ y ≤ z ∧ 0 < z ∧
        IsSquare (x ^ 2 + y ^ 2) ∧
        IsSquare (x ^ 2 + (z - y) ^ 2) ∧
        IsSquare ((z - x) ^ 2 + (z - y) ^ 2) ∧
        IsSquare ((z - x) ^ 2 + y ^ 2) := by
  rfl

/-- Lower bound $0 \le x$ for a rational-distance square configuration. -/
theorem IsRationalDistanceSquare.nonneg_x {x y z : ℤ} (h : IsRationalDistanceSquare x y z) :
    0 ≤ x := h.1

/-- Upper bound $x \le z$ for a rational-distance square configuration. -/
theorem IsRationalDistanceSquare.le_z_x {x y z : ℤ} (h : IsRationalDistanceSquare x y z) :
    x ≤ z := h.2.1

/-- Lower bound $0 \le y$ for a rational-distance square configuration. -/
theorem IsRationalDistanceSquare.nonneg_y {x y z : ℤ} (h : IsRationalDistanceSquare x y z) :
    0 ≤ y := h.2.2.1

/-- Upper bound $y \le z$ for a rational-distance square configuration. -/
theorem IsRationalDistanceSquare.le_z_y {x y z : ℤ} (h : IsRationalDistanceSquare x y z) :
    y ≤ z := h.2.2.2.1

/-- Side-length positivity $0 < z$ for a rational-distance square configuration. -/
theorem IsRationalDistanceSquare.pos_z {x y z : ℤ} (h : IsRationalDistanceSquare x y z) :
    0 < z := h.2.2.2.2.1

/-- Squared distance $x^2 + y^2$ to $(0, 0)$ is a square in $\mathbb{Z}$. -/
theorem IsRationalDistanceSquare.isSquare_origin {x y z : ℤ}
    (h : IsRationalDistanceSquare x y z) : IsSquare (x ^ 2 + y ^ 2) :=
  h.2.2.2.2.2.1

/-- Squared distance $x^2 + (z - y)^2$ to $(0, z)$ is a square in $\mathbb{Z}$. -/
theorem IsRationalDistanceSquare.isSquare_topLeft {x y z : ℤ}
    (h : IsRationalDistanceSquare x y z) : IsSquare (x ^ 2 + (z - y) ^ 2) :=
  h.2.2.2.2.2.2.1

/-- Squared distance $(z - x)^2 + (z - y)^2$ to $(z, z)$ is a square in $\mathbb{Z}$. -/
theorem IsRationalDistanceSquare.isSquare_topRight {x y z : ℤ}
    (h : IsRationalDistanceSquare x y z) : IsSquare ((z - x) ^ 2 + (z - y) ^ 2) :=
  h.2.2.2.2.2.2.2.1

/-- Squared distance $(z - x)^2 + y^2$ to $(z, 0)$ is a square in $\mathbb{Z}$. -/
theorem IsRationalDistanceSquare.isSquare_bottomRight {x y z : ℤ}
    (h : IsRationalDistanceSquare x y z) : IsSquare ((z - x) ^ 2 + y ^ 2) :=
  h.2.2.2.2.2.2.2.2

/-- A *primitive* rational-distance square configuration in homogeneous integer coordinates is one
with $\gcd(\gcd(x, y), z) = 1$. -/
def IsPrimitiveRationalDistanceSquare (x y z : ℤ) : Prop :=
  IsRationalDistanceSquare x y z ∧ Int.gcd (Int.gcd x y) z = 1

/-- Defining formula for `PaperLib.Diophantine.IsPrimitiveRationalDistanceSquare`. -/
theorem isPrimitiveRationalDistanceSquare_def (x y z : ℤ) :
    IsPrimitiveRationalDistanceSquare x y z =
      (IsRationalDistanceSquare x y z ∧ Int.gcd (Int.gcd x y) z = 1) := by
  rfl

/-- Characterization of `PaperLib.Diophantine.IsPrimitiveRationalDistanceSquare`. -/
@[grind =]
theorem isPrimitiveRationalDistanceSquare_iff {x y z : ℤ} :
    IsPrimitiveRationalDistanceSquare x y z ↔
      IsRationalDistanceSquare x y z ∧ Int.gcd (Int.gcd x y) z = 1 := by
  rfl

/-- Underlying rational-distance square configuration of a primitive triple. -/
theorem IsPrimitiveRationalDistanceSquare.isRationalDistanceSquare {x y z : ℤ}
    (h : IsPrimitiveRationalDistanceSquare x y z) : IsRationalDistanceSquare x y z :=
  h.1

/-- Coprimality $\gcd(\gcd(x, y), z) = 1$ of a primitive triple. -/
theorem IsPrimitiveRationalDistanceSquare.gcd_eq_one {x y z : ℤ}
    (h : IsPrimitiveRationalDistanceSquare x y z) : Int.gcd (Int.gcd x y) z = 1 :=
  h.2

/-- A rational point $(x, y) \in [0, 1]^2 \cap \mathbb{Q}^2$ in the unit square has four rational
Euclidean distances to the vertices $(0, 0), (0, 1), (1, 1), (1, 0)$ if all four squared distances
are squares in $\mathbb{Q}$. -/
def IsUnitSquareRationalDistancePoint (x y : ℚ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
    IsSquare (x ^ 2 + y ^ 2) ∧
    IsSquare (x ^ 2 + (1 - y) ^ 2) ∧
    IsSquare ((1 - x) ^ 2 + (1 - y) ^ 2) ∧
    IsSquare ((1 - x) ^ 2 + y ^ 2)

/-- Defining formula for `PaperLib.Diophantine.IsUnitSquareRationalDistancePoint`. -/
theorem isUnitSquareRationalDistancePoint_def (x y : ℚ) :
    IsUnitSquareRationalDistancePoint x y =
      (0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
        IsSquare (x ^ 2 + y ^ 2) ∧
        IsSquare (x ^ 2 + (1 - y) ^ 2) ∧
        IsSquare ((1 - x) ^ 2 + (1 - y) ^ 2) ∧
        IsSquare ((1 - x) ^ 2 + y ^ 2)) := by
  rfl

/-- Characterization of `PaperLib.Diophantine.IsUnitSquareRationalDistancePoint`. -/
@[grind =]
theorem isUnitSquareRationalDistancePoint_iff {x y : ℚ} :
    IsUnitSquareRationalDistancePoint x y ↔
      0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
        IsSquare (x ^ 2 + y ^ 2) ∧
        IsSquare (x ^ 2 + (1 - y) ^ 2) ∧
        IsSquare ((1 - x) ^ 2 + (1 - y) ^ 2) ∧
        IsSquare ((1 - x) ^ 2 + y ^ 2) := by
  rfl

/-- Lower bound $0 \le x$ for a unit-square rational-distance point. -/
theorem IsUnitSquareRationalDistancePoint.nonneg_x {x y : ℚ}
    (h : IsUnitSquareRationalDistancePoint x y) : 0 ≤ x := h.1

/-- Upper bound $x \le 1$ for a unit-square rational-distance point. -/
theorem IsUnitSquareRationalDistancePoint.le_one_x {x y : ℚ}
    (h : IsUnitSquareRationalDistancePoint x y) : x ≤ 1 := h.2.1

/-- Lower bound $0 \le y$ for a unit-square rational-distance point. -/
theorem IsUnitSquareRationalDistancePoint.nonneg_y {x y : ℚ}
    (h : IsUnitSquareRationalDistancePoint x y) : 0 ≤ y := h.2.2.1

/-- Upper bound $y \le 1$ for a unit-square rational-distance point. -/
theorem IsUnitSquareRationalDistancePoint.le_one_y {x y : ℚ}
    (h : IsUnitSquareRationalDistancePoint x y) : y ≤ 1 := h.2.2.2.1

/-- Squared distance $x^2 + y^2$ to $(0, 0)$ is a square in $\mathbb{Q}$. -/
theorem IsUnitSquareRationalDistancePoint.isSquare_origin {x y : ℚ}
    (h : IsUnitSquareRationalDistancePoint x y) : IsSquare (x ^ 2 + y ^ 2) :=
  h.2.2.2.2.1

/-- Squared distance $x^2 + (1 - y)^2$ to $(0, 1)$ is a square in $\mathbb{Q}$. -/
theorem IsUnitSquareRationalDistancePoint.isSquare_topLeft {x y : ℚ}
    (h : IsUnitSquareRationalDistancePoint x y) : IsSquare (x ^ 2 + (1 - y) ^ 2) :=
  h.2.2.2.2.2.1

/-- Squared distance $(1 - x)^2 + (1 - y)^2$ to $(1, 1)$ is a square in $\mathbb{Q}$. -/
theorem IsUnitSquareRationalDistancePoint.isSquare_topRight {x y : ℚ}
    (h : IsUnitSquareRationalDistancePoint x y) : IsSquare ((1 - x) ^ 2 + (1 - y) ^ 2) :=
  h.2.2.2.2.2.2.1

/-- Squared distance $(1 - x)^2 + y^2$ to $(1, 0)$ is a square in $\mathbb{Q}$. -/
theorem IsUnitSquareRationalDistancePoint.isSquare_bottomRight {x y : ℚ}
    (h : IsUnitSquareRationalDistancePoint x y) : IsSquare ((1 - x) ^ 2 + y ^ 2) :=
  h.2.2.2.2.2.2.2

/-- A primitive interior integer point $(x, y) \in (0, z)^2 \cap \mathbb{Z}^2$ in a square of side
$z > 0$ has *three integer vertex distances* if $\gcd(x, y, z) = 1$, its distances to $(0, 0)$ and
$(z, z)$ are integers, and its distance to at least one of $(0, z)$ or $(z, 0)$ is an integer. -/
def IsThreeVertexDistanceSquare (x y z : ℤ) : Prop :=
  0 < x ∧ x < z ∧ 0 < y ∧ y < z ∧ Int.gcd (Int.gcd x y) z = 1 ∧
    IsSquare (x ^ 2 + y ^ 2) ∧
    IsSquare ((z - x) ^ 2 + (z - y) ^ 2) ∧
    (IsSquare (x ^ 2 + (z - y) ^ 2) ∨ IsSquare ((z - x) ^ 2 + y ^ 2))

/-- Defining formula for `PaperLib.Diophantine.IsThreeVertexDistanceSquare`. -/
theorem isThreeVertexDistanceSquare_def (x y z : ℤ) :
    IsThreeVertexDistanceSquare x y z =
      (0 < x ∧ x < z ∧ 0 < y ∧ y < z ∧ Int.gcd (Int.gcd x y) z = 1 ∧
        IsSquare (x ^ 2 + y ^ 2) ∧
        IsSquare ((z - x) ^ 2 + (z - y) ^ 2) ∧
        (IsSquare (x ^ 2 + (z - y) ^ 2) ∨ IsSquare ((z - x) ^ 2 + y ^ 2))) := by
  rfl

/-- Characterization of `PaperLib.Diophantine.IsThreeVertexDistanceSquare`. -/
@[grind =]
theorem isThreeVertexDistanceSquare_iff {x y z : ℤ} :
    IsThreeVertexDistanceSquare x y z ↔
      0 < x ∧ x < z ∧ 0 < y ∧ y < z ∧ Int.gcd (Int.gcd x y) z = 1 ∧
        IsSquare (x ^ 2 + y ^ 2) ∧
        IsSquare ((z - x) ^ 2 + (z - y) ^ 2) ∧
        (IsSquare (x ^ 2 + (z - y) ^ 2) ∨ IsSquare ((z - x) ^ 2 + y ^ 2)) := by
  rfl

/-- Strict lower bound $0 < x$ for a three-vertex integer-distance square configuration. -/
theorem IsThreeVertexDistanceSquare.pos_x {x y z : ℤ}
    (h : IsThreeVertexDistanceSquare x y z) : 0 < x := h.1

/-- Strict upper bound $x < z$ for a three-vertex integer-distance square configuration. -/
theorem IsThreeVertexDistanceSquare.lt_z_x {x y z : ℤ}
    (h : IsThreeVertexDistanceSquare x y z) : x < z := h.2.1

/-- Strict lower bound $0 < y$ for a three-vertex integer-distance square configuration. -/
theorem IsThreeVertexDistanceSquare.pos_y {x y z : ℤ}
    (h : IsThreeVertexDistanceSquare x y z) : 0 < y := h.2.2.1

/-- Strict upper bound $y < z$ for a three-vertex integer-distance square configuration. -/
theorem IsThreeVertexDistanceSquare.lt_z_y {x y z : ℤ}
    (h : IsThreeVertexDistanceSquare x y z) : y < z := h.2.2.2.1

/-- Side-length positivity $0 < z$ for a three-vertex integer-distance square configuration. -/
theorem IsThreeVertexDistanceSquare.pos_z {x y z : ℤ}
    (h : IsThreeVertexDistanceSquare x y z) : 0 < z :=
  lt_trans h.pos_x h.lt_z_x

/-- Coprimality $\gcd(\gcd(x, y), z) = 1$ of a three-vertex distance configuration. -/
theorem IsThreeVertexDistanceSquare.gcd_eq_one {x y z : ℤ}
    (h : IsThreeVertexDistanceSquare x y z) : Int.gcd (Int.gcd x y) z = 1 :=
  h.2.2.2.2.1

/-- Squared distance $x^2 + y^2$ to $(0, 0)$ is a square in $\mathbb{Z}$. -/
theorem IsThreeVertexDistanceSquare.isSquare_origin {x y z : ℤ}
    (h : IsThreeVertexDistanceSquare x y z) : IsSquare (x ^ 2 + y ^ 2) :=
  h.2.2.2.2.2.1

/-- Squared distance $(z - x)^2 + (z - y)^2$ to $(z, z)$ is a square in $\mathbb{Z}$. -/
theorem IsThreeVertexDistanceSquare.isSquare_topRight {x y z : ℤ}
    (h : IsThreeVertexDistanceSquare x y z) : IsSquare ((z - x) ^ 2 + (z - y) ^ 2) :=
  h.2.2.2.2.2.2.1

/-- At least one of the squared distances to $(0, z)$ or $(z, 0)$ is a square in $\mathbb{Z}$. -/
theorem IsThreeVertexDistanceSquare.isSquare_topLeft_or_bottomRight {x y z : ℤ}
    (h : IsThreeVertexDistanceSquare x y z) :
    IsSquare (x ^ 2 + (z - y) ^ 2) ∨ IsSquare ((z - x) ^ 2 + y ^ 2) :=
  h.2.2.2.2.2.2.2

/-- Any interior primitive rational-distance square configuration is a three-vertex integer-distance
square configuration. -/
theorem IsPrimitiveRationalDistanceSquare.toThreeVertexDistanceSquare {x y z : ℤ}
    (h : IsPrimitiveRationalDistanceSquare x y z)
    (hx0 : 0 < x) (hxz : x < z) (hy0 : 0 < y) (hyz : y < z) :
    IsThreeVertexDistanceSquare x y z :=
  ⟨hx0, hxz, hy0, hyz, h.gcd_eq_one, h.1.isSquare_origin, h.1.isSquare_topRight,
    Or.inl h.1.isSquare_topLeft⟩

/-! ### Dihedral $D_4$ symmetries, scaling invariance, and primitive reduction -/

/-- Horizontal reflection $(x, y, z) \mapsto (z - x, y, z)$ preserves
`PaperLib.Diophantine.IsRationalDistanceSquare`. -/
theorem IsRationalDistanceSquare.reflect_x {x y z : ℤ} (h : IsRationalDistanceSquare x y z) :
    IsRationalDistanceSquare (z - x) y z := by
  rcases h with ⟨hx0, hxz, hy0, hyz, hz, h1, h2, h3, h4⟩
  refine ⟨by linarith, by linarith, hy0, hyz, hz, h4, h3, ?_, ?_⟩
  · convert h2 using 1; ring
  · convert h1 using 1; ring

/-- Invariance equivalence of `PaperLib.Diophantine.IsRationalDistanceSquare` under horizontal
reflection $(x, y, z) \mapsto (z - x, y, z)$. -/
theorem isRationalDistanceSquare_reflect_x_iff {x y z : ℤ} :
    IsRationalDistanceSquare (z - x) y z ↔ IsRationalDistanceSquare x y z :=
  ⟨fun h ↦ by convert h.reflect_x using 1; ring, IsRationalDistanceSquare.reflect_x⟩

/-- Vertical reflection $(x, y, z) \mapsto (x, z - y, z)$ preserves
`PaperLib.Diophantine.IsRationalDistanceSquare`. -/
theorem IsRationalDistanceSquare.reflect_y {x y z : ℤ} (h : IsRationalDistanceSquare x y z) :
    IsRationalDistanceSquare x (z - y) z := by
  rcases h with ⟨hx0, hxz, hy0, hyz, hz, h1, h2, h3, h4⟩
  refine ⟨hx0, hxz, by linarith, by linarith, hz, h2, ?_, ?_, h3⟩
  · convert h1 using 1; ring
  · convert h4 using 1; ring

/-- Invariance equivalence of `PaperLib.Diophantine.IsRationalDistanceSquare` under vertical
reflection $(x, y, z) \mapsto (x, z - y, z)$. -/
theorem isRationalDistanceSquare_reflect_y_iff {x y z : ℤ} :
    IsRationalDistanceSquare x (z - y) z ↔ IsRationalDistanceSquare x y z :=
  ⟨fun h ↦ by convert h.reflect_y using 1; ring, IsRationalDistanceSquare.reflect_y⟩

/-- Diagonal transposition $(x, y, z) \mapsto (y, x, z)$ preserves
`PaperLib.Diophantine.IsRationalDistanceSquare`. -/
theorem IsRationalDistanceSquare.swap_xy {x y z : ℤ} (h : IsRationalDistanceSquare x y z) :
    IsRationalDistanceSquare y x z := by
  rcases h with ⟨hx0, hxz, hy0, hyz, hz, h1, h2, h3, h4⟩
  refine ⟨hy0, hyz, hx0, hxz, hz, ?_, ?_, ?_, ?_⟩
  · convert h1 using 1; ring
  · convert h4 using 1; ring
  · convert h3 using 1; ring
  · convert h2 using 1; ring

/-- Invariance equivalence of `PaperLib.Diophantine.IsRationalDistanceSquare` under diagonal
transposition $(x, y, z) \mapsto (y, x, z)$. -/
theorem isRationalDistanceSquare_swap_xy_iff {x y z : ℤ} :
    IsRationalDistanceSquare y x z ↔ IsRationalDistanceSquare x y z :=
  ⟨IsRationalDistanceSquare.swap_xy, IsRationalDistanceSquare.swap_xy⟩

private lemma gcd_three_reflect_x (x y z : ℤ) :
    Int.gcd (Int.gcd (z - x) y) z = Int.gcd (Int.gcd x y) z := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Int.natCast_dvd.mp (Int.gcd_dvd_right _ _))
    · have h1 : (Int.gcd (Int.gcd (z - x) y) z : ℤ) ∣ z - x :=
        dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
      have h2 : (Int.gcd (Int.gcd (z - x) y) z : ℤ) ∣ z := Int.gcd_dvd_right _ _
      exact Int.natCast_dvd.mp (by convert dvd_sub h2 h1 using 1; ring)
    · exact Int.natCast_dvd.mp
        (dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _))
  · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Int.natCast_dvd.mp (Int.gcd_dvd_right _ _))
    · have h1 : (Int.gcd (Int.gcd x y) z : ℤ) ∣ x :=
        dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
      have h2 : (Int.gcd (Int.gcd x y) z : ℤ) ∣ z := Int.gcd_dvd_right _ _
      exact Int.natCast_dvd.mp (dvd_sub h2 h1)
    · exact Int.natCast_dvd.mp
        (dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _))

private lemma gcd_three_swap_xy (x y z : ℤ) :
    Int.gcd (Int.gcd y x) z = Int.gcd (Int.gcd x y) z := by
  rw [Int.gcd_comm y x]

/-- Horizontal reflection preserves `PaperLib.Diophantine.IsPrimitiveRationalDistanceSquare`. -/
theorem IsPrimitiveRationalDistanceSquare.reflect_x {x y z : ℤ}
    (h : IsPrimitiveRationalDistanceSquare x y z) :
    IsPrimitiveRationalDistanceSquare (z - x) y z :=
  ⟨h.1.reflect_x, by rw [gcd_three_reflect_x, h.2]⟩

/-- Vertical reflection preserves `PaperLib.Diophantine.IsPrimitiveRationalDistanceSquare`. -/
theorem IsPrimitiveRationalDistanceSquare.reflect_y {x y z : ℤ}
    (h : IsPrimitiveRationalDistanceSquare x y z) :
    IsPrimitiveRationalDistanceSquare x (z - y) z := by
  refine ⟨h.1.reflect_y, ?_⟩
  rw [← gcd_three_swap_xy, gcd_three_reflect_x, gcd_three_swap_xy, h.2]

/-- Diagonal transposition preserves `PaperLib.Diophantine.IsPrimitiveRationalDistanceSquare`. -/
theorem IsPrimitiveRationalDistanceSquare.swap_xy {x y z : ℤ}
    (h : IsPrimitiveRationalDistanceSquare x y z) :
    IsPrimitiveRationalDistanceSquare y x z :=
  ⟨h.1.swap_xy, by rw [gcd_three_swap_xy, h.2]⟩

/-- Horizontal reflection $(x, y) \mapsto (1 - x, y)$ preserves
`PaperLib.Diophantine.IsUnitSquareRationalDistancePoint`. -/
theorem IsUnitSquareRationalDistancePoint.reflect_x {x y : ℚ}
    (h : IsUnitSquareRationalDistancePoint x y) :
    IsUnitSquareRationalDistancePoint (1 - x) y := by
  rcases h with ⟨hx0, hx1, hy0, hy1, h1, h2, h3, h4⟩
  refine ⟨by linarith, by linarith, hy0, hy1, h4, h3, ?_, ?_⟩
  · convert h2 using 1; ring
  · convert h1 using 1; ring

/-- Invariance equivalence of `PaperLib.Diophantine.IsUnitSquareRationalDistancePoint` under
horizontal reflection $(x, y) \mapsto (1 - x, y)$. -/
theorem isUnitSquareRationalDistancePoint_reflect_x_iff {x y : ℚ} :
    IsUnitSquareRationalDistancePoint (1 - x) y ↔ IsUnitSquareRationalDistancePoint x y :=
  ⟨fun h ↦ by convert h.reflect_x using 1; ring, IsUnitSquareRationalDistancePoint.reflect_x⟩

/-- Vertical reflection $(x, y) \mapsto (x, 1 - y)$ preserves
`PaperLib.Diophantine.IsUnitSquareRationalDistancePoint`. -/
theorem IsUnitSquareRationalDistancePoint.reflect_y {x y : ℚ}
    (h : IsUnitSquareRationalDistancePoint x y) :
    IsUnitSquareRationalDistancePoint x (1 - y) := by
  rcases h with ⟨hx0, hx1, hy0, hy1, h1, h2, h3, h4⟩
  refine ⟨hx0, hx1, by linarith, by linarith, h2, ?_, ?_, h3⟩
  · convert h1 using 1; ring
  · convert h4 using 1; ring

/-- Invariance equivalence of `PaperLib.Diophantine.IsUnitSquareRationalDistancePoint` under
vertical reflection $(x, y) \mapsto (x, 1 - y)$. -/
theorem isUnitSquareRationalDistancePoint_reflect_y_iff {x y : ℚ} :
    IsUnitSquareRationalDistancePoint x (1 - y) ↔ IsUnitSquareRationalDistancePoint x y :=
  ⟨fun h ↦ by convert h.reflect_y using 1; ring, IsUnitSquareRationalDistancePoint.reflect_y⟩

/-- Diagonal transposition $(x, y) \mapsto (y, x)$ preserves
`PaperLib.Diophantine.IsUnitSquareRationalDistancePoint`. -/
theorem IsUnitSquareRationalDistancePoint.swap_xy {x y : ℚ}
    (h : IsUnitSquareRationalDistancePoint x y) :
    IsUnitSquareRationalDistancePoint y x := by
  rcases h with ⟨hx0, hx1, hy0, hy1, h1, h2, h3, h4⟩
  refine ⟨hy0, hy1, hx0, hx1, ?_, ?_, ?_, ?_⟩
  · convert h1 using 1; ring
  · convert h4 using 1; ring
  · convert h3 using 1; ring
  · convert h2 using 1; ring

/-- Invariance equivalence of `PaperLib.Diophantine.IsUnitSquareRationalDistancePoint` under
diagonal transposition $(x, y) \mapsto (y, x)$. -/
theorem isUnitSquareRationalDistancePoint_swap_xy_iff {x y : ℚ} :
    IsUnitSquareRationalDistancePoint y x ↔ IsUnitSquareRationalDistancePoint x y :=
  ⟨IsUnitSquareRationalDistancePoint.swap_xy, IsUnitSquareRationalDistancePoint.swap_xy⟩

/-- Positive homogeneous scaling $(x, y, z) \mapsto (k x, k y, k z)$ preserves
`PaperLib.Diophantine.IsRationalDistanceSquare`. -/
theorem IsRationalDistanceSquare.mul_left {x y z k : ℤ}
    (h : IsRationalDistanceSquare x y z) (hk : 0 < k) :
    IsRationalDistanceSquare (k * x) (k * y) (k * z) := by
  rcases h with ⟨hx0, hxz, hy0, hyz, hz, ⟨r1, hr1⟩, ⟨r2, hr2⟩, ⟨r3, hr3⟩, ⟨r4, hr4⟩⟩
  refine ⟨mul_nonneg hk.le hx0, mul_le_mul_of_nonneg_left hxz hk.le,
    mul_nonneg hk.le hy0, mul_le_mul_of_nonneg_left hyz hk.le, mul_pos hk hz,
    ⟨k * r1, by linear_combination k ^ 2 * hr1⟩,
    ⟨k * r2, by linear_combination k ^ 2 * hr2⟩,
    ⟨k * r3, by linear_combination k ^ 2 * hr3⟩,
    ⟨k * r4, by linear_combination k ^ 2 * hr4⟩⟩

/-- For $k > 0$, $(k x, k y, k z)$ is a rational-distance square configuration if and only if
$(x, y, z)$ is. -/
theorem isRationalDistanceSquare_mul_left_iff {k x y z : ℤ} (hk : 0 < k) :
    IsRationalDistanceSquare (k * x) (k * y) (k * z) ↔ IsRationalDistanceSquare x y z := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_left hk⟩
  rcases h with ⟨hx0, hxz, hy0, hyz, hz, h1, h2, h3, h4⟩
  refine ⟨nonneg_of_mul_nonneg_right hx0 hk, le_of_mul_le_mul_left hxz hk,
    nonneg_of_mul_nonneg_right hy0 hk, le_of_mul_le_mul_left hyz hk,
    pos_of_mul_pos_right hz hk.le,
    Int.isSquare_of_mul_sq_left hk.ne' (by convert h1 using 1; ring),
    Int.isSquare_of_mul_sq_left hk.ne' (by convert h2 using 1; ring),
    Int.isSquare_of_mul_sq_left hk.ne' (by convert h3 using 1; ring),
    Int.isSquare_of_mul_sq_left hk.ne' (by convert h4 using 1; ring)⟩

/-- Every rational-distance square configuration $(x, y, z)$ factors as
$(g x_0, g y_0, g z_0)$ where $g > 0$ and $(x_0, y_0, z_0)$ is primitive. -/
theorem IsRationalDistanceSquare.exists_primitive {x y z : ℤ}
    (h : IsRationalDistanceSquare x y z) :
    ∃ g x₀ y₀ z₀ : ℤ, 0 < g ∧ x = g * x₀ ∧ y = g * y₀ ∧ z = g * z₀ ∧
      IsPrimitiveRationalDistanceSquare x₀ y₀ z₀ := by
  let d : ℕ := Int.gcd (Int.gcd x y) z
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr h.pos_z.ne')
  let g : ℤ := (d : ℤ)
  have hg_pos : 0 < g := Int.natCast_pos.mpr hd_pos
  have hgx : g ∣ x := dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
  have hgy : g ∣ y := dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
  have hgz : g ∣ z := Int.gcd_dvd_right _ _
  obtain ⟨x₀, hx₀⟩ := hgx
  obtain ⟨y₀, hy₀⟩ := hgy
  obtain ⟨z₀, hz₀⟩ := hgz
  have hprim_sq : IsRationalDistanceSquare x₀ y₀ z₀ := by
    rw [← isRationalDistanceSquare_mul_left_iff hg_pos, ← hx₀, ← hy₀, ← hz₀]
    exact h
  have hgcd : Int.gcd (Int.gcd x₀ y₀) z₀ = 1 := by
    have h1 : Int.gcd (g * x₀) (g * y₀) = d * Int.gcd x₀ y₀ := by
      have hgxy := Int.gcd_mul_left g x₀ y₀
      rwa [Int.natAbs_natCast] at hgxy
    have h2 : Int.gcd (Int.gcd (g * x₀) (g * y₀)) (g * z₀) =
        d * Int.gcd (Int.gcd x₀ y₀) z₀ := by
      rw [h1, Nat.cast_mul]
      have hgxyz := Int.gcd_mul_left g (Int.gcd x₀ y₀ : ℤ) z₀
      rwa [Int.natAbs_natCast] at hgxyz
    have hmul : d * Int.gcd (Int.gcd x₀ y₀) z₀ = d := by
      rw [← h2, ← hx₀, ← hy₀, ← hz₀]
    exact Nat.eq_of_mul_eq_mul_left hd_pos (by linarith)
  exact ⟨g, x₀, y₀, z₀, hg_pos, hx₀, hy₀, hz₀, hprim_sq, hgcd⟩

/-- A rational-distance square configuration exists if and only if a primitive one exists. -/
theorem exists_isRationalDistanceSquare_iff_exists_primitive :
    (∃ x y z : ℤ, IsRationalDistanceSquare x y z) ↔
      ∃ x y z : ℤ, IsPrimitiveRationalDistanceSquare x y z :=
  ⟨fun ⟨_, _, _, h⟩ ↦
    let ⟨_, x₀, y₀, z₀, _, _, _, _, h₀⟩ := h.exists_primitive
    ⟨x₀, y₀, z₀, h₀⟩,
   fun ⟨x, y, z, h⟩ ↦ ⟨x, y, z, h.1⟩⟩

private lemma isSquare_rat_homog {a b z : ℤ} (hz : (z : ℚ) ≠ 0)
    (h : IsSquare (a ^ 2 + b ^ 2)) :
    IsSquare (((a : ℚ) / (z : ℚ)) ^ 2 + ((b : ℚ) / (z : ℚ)) ^ 2) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨(r : ℚ) / (z : ℚ), ?_⟩
  have hq : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 = (r : ℚ) * (r : ℚ) := by exact_mod_cast hr
  field_simp
  linear_combination hq

private lemma one_sub_int_div {a z : ℤ} (hz : (z : ℚ) ≠ 0) :
    (1 : ℚ) - (a : ℚ) / (z : ℚ) = ((z - a : ℤ) : ℚ) / (z : ℚ) := by
  push_cast
  field_simp

/-- Dividing a homogeneous integer solution $(x, y, z)$ by $z > 0$ produces a rational point
$(x / z, y / z) \in [0, 1]^2 \cap \mathbb{Q}^2$ with four rational distances to the unit-square
vertices. -/
theorem IsRationalDistanceSquare.toUnitSquare {x y z : ℤ}
    (h : IsRationalDistanceSquare x y z) :
    IsUnitSquareRationalDistancePoint ((x : ℚ) / (z : ℚ)) ((y : ℚ) / (z : ℚ)) := by
  rcases h with ⟨hx0, hxz, hy0, hyz, hz, h1, h2, h3, h4⟩
  have hz_q : (0 : ℚ) < (z : ℚ) := by exact_mod_cast hz
  have hz_ne : (z : ℚ) ≠ 0 := hz_q.ne'
  have hx0_q : (0 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx0
  have hy0_q : (0 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy0
  refine ⟨div_nonneg hx0_q hz_q.le, (div_le_one hz_q).mpr (by exact_mod_cast hxz),
    div_nonneg hy0_q hz_q.le, (div_le_one hz_q).mpr (by exact_mod_cast hyz), ?_, ?_, ?_, ?_⟩
  · exact isSquare_rat_homog hz_ne h1
  · rw [one_sub_int_div hz_ne]
    exact isSquare_rat_homog hz_ne h2
  · rw [one_sub_int_div hz_ne, one_sub_int_div hz_ne]
    exact isSquare_rat_homog hz_ne h3
  · rw [one_sub_int_div hz_ne]
    exact isSquare_rat_homog hz_ne h4

private lemma intCast_sq_add_sq_eq_mul_of_rat {A B Z R : ℤ} {a b r : ℚ}
    (hA : (A : ℚ) = (Z : ℚ) * a) (hB : (B : ℚ) = (Z : ℚ) * b)
    (hR : (R : ℚ) = (Z : ℚ) * r) (hr : a ^ 2 + b ^ 2 = r * r) :
    A ^ 2 + B ^ 2 = R * R := by
  have hq : ((A ^ 2 + B ^ 2 : ℤ) : ℚ) = ((R * R : ℤ) : ℚ) := by
    push_cast
    rw [hA, hB, hR]
    linear_combination (Z : ℚ) ^ 2 * hr
  exact_mod_cast hq

/-- Clearing denominators in a unit-square rational-distance point $(x, y) \in [0, 1]^2 \cap
\mathbb{Q}^2$ yields a homogeneous integer rational-distance square configuration $(X, Y, Z)$
with $x = X / Z$ and $y = Y / Z$. -/
theorem IsUnitSquareRationalDistancePoint.exists_isRationalDistanceSquare
    {x y : ℚ} (h : IsUnitSquareRationalDistancePoint x y) :
    ∃ X Y Z : ℤ, IsRationalDistanceSquare X Y Z ∧
      x = (X : ℚ) / (Z : ℚ) ∧ y = (Y : ℚ) / (Z : ℚ) := by
  rcases h with ⟨hx0, hx1, hy0, hy1, ⟨r1, hr1⟩, ⟨r2, hr2⟩, ⟨r3, hr3⟩, ⟨r4, hr4⟩⟩
  let D : ℕ := x.den * y.den * r1.den * r2.den * r3.den * r4.den
  have hD_pos : 0 < D :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.pos_of_ne_zero x.den_nz) (Nat.pos_of_ne_zero y.den_nz))
      (Nat.pos_of_ne_zero r1.den_nz)) (Nat.pos_of_ne_zero r2.den_nz))
      (Nat.pos_of_ne_zero r3.den_nz)) (Nat.pos_of_ne_zero r4.den_nz)
  let Z : ℤ := (D : ℤ)
  have hZ_pos : 0 < Z := Int.natCast_pos.mpr hD_pos
  have hZ_q : (0 : ℚ) < (Z : ℚ) := by exact_mod_cast hZ_pos
  let X : ℤ := x.num * ((y.den * r1.den * r2.den * r3.den * r4.den : ℕ) : ℤ)
  let Y : ℤ := y.num * ((x.den * r1.den * r2.den * r3.den * r4.den : ℕ) : ℤ)
  let R1 : ℤ := r1.num * ((x.den * y.den * r2.den * r3.den * r4.den : ℕ) : ℤ)
  let R2 : ℤ := r2.num * ((x.den * y.den * r1.den * r3.den * r4.den : ℕ) : ℤ)
  let R3 : ℤ := r3.num * ((x.den * y.den * r1.den * r2.den * r4.den : ℕ) : ℤ)
  let R4 : ℤ := r4.num * ((x.den * y.den * r1.den * r2.den * r3.den : ℕ) : ℤ)
  have hX : (X : ℚ) = (Z : ℚ) * x := by
    dsimp [X, Z, D]; push_cast; rw [← Rat.mul_den_eq_num x]; ring
  have hY : (Y : ℚ) = (Z : ℚ) * y := by
    dsimp [Y, Z, D]; push_cast; rw [← Rat.mul_den_eq_num y]; ring
  have hR1 : (R1 : ℚ) = (Z : ℚ) * r1 := by
    dsimp [R1, Z, D]; push_cast; rw [← Rat.mul_den_eq_num r1]; ring
  have hR2 : (R2 : ℚ) = (Z : ℚ) * r2 := by
    dsimp [R2, Z, D]; push_cast; rw [← Rat.mul_den_eq_num r2]; ring
  have hR3 : (R3 : ℚ) = (Z : ℚ) * r3 := by
    dsimp [R3, Z, D]; push_cast; rw [← Rat.mul_den_eq_num r3]; ring
  have hR4 : (R4 : ℚ) = (Z : ℚ) * r4 := by
    dsimp [R4, Z, D]; push_cast; rw [← Rat.mul_den_eq_num r4]; ring
  have hZX : ((Z - X : ℤ) : ℚ) = (Z : ℚ) * (1 - x) := by
    push_cast; rw [hX]; ring
  have hZY : ((Z - Y : ℤ) : ℚ) = (Z : ℚ) * (1 - y) := by
    push_cast; rw [hY]; ring
  have hX0 : 0 ≤ X := by
    have : (0 : ℚ) ≤ (X : ℚ) := by rw [hX]; exact mul_nonneg hZ_q.le hx0
    exact_mod_cast this
  have hXZ : X ≤ Z := by
    have : (X : ℚ) ≤ (Z : ℚ) := by
      rw [hX]; exact mul_le_of_le_one_right hZ_q.le hx1
    exact_mod_cast this
  have hY0 : 0 ≤ Y := by
    have : (0 : ℚ) ≤ (Y : ℚ) := by rw [hY]; exact mul_nonneg hZ_q.le hy0
    exact_mod_cast this
  have hYZ : Y ≤ Z := by
    have : (Y : ℚ) ≤ (Z : ℚ) := by
      rw [hY]; exact mul_le_of_le_one_right hZ_q.le hy1
    exact_mod_cast this
  refine ⟨X, Y, Z, ⟨hX0, hXZ, hY0, hYZ, hZ_pos,
    ⟨R1, intCast_sq_add_sq_eq_mul_of_rat hX hY hR1 hr1⟩,
    ⟨R2, intCast_sq_add_sq_eq_mul_of_rat hX hZY hR2 hr2⟩,
    ⟨R3, intCast_sq_add_sq_eq_mul_of_rat hZX hZY hR3 hr3⟩,
    ⟨R4, intCast_sq_add_sq_eq_mul_of_rat hZX hY hR4 hr4⟩⟩, ?_, ?_⟩
  · exact (eq_div_iff hZ_q.ne').mpr (by rw [mul_comm, hX])
  · exact (eq_div_iff hZ_q.ne').mpr (by rw [mul_comm, hY])

/-- A unit-square rational-distance point in $[0, 1]^2 \cap \mathbb{Q}^2$ exists if and only if
a homogeneous integer rational-distance square configuration exists. -/
theorem exists_unitSquareRationalDistancePoint_iff_exists_isRationalDistanceSquare :
    (∃ x y : ℚ, IsUnitSquareRationalDistancePoint x y) ↔
      ∃ x y z : ℤ, IsRationalDistanceSquare x y z :=
  ⟨fun ⟨_, _, h⟩ ↦
    let ⟨X, Y, Z, hsq, _, _⟩ := h.exists_isRationalDistanceSquare
    ⟨X, Y, Z, hsq⟩,
   fun ⟨x, y, z, h⟩ ↦ ⟨(x : ℚ) / (z : ℚ), (y : ℚ) / (z : ℚ), h.toUnitSquare⟩⟩

/-- A unit-square rational-distance point in $[0, 1]^2 \cap \mathbb{Q}^2$ exists if and only if
a primitive homogeneous integer rational-distance square configuration exists. -/
theorem exists_unitSquareRationalDistancePoint_iff_exists_primitive :
    (∃ x y : ℚ, IsUnitSquareRationalDistancePoint x y) ↔
      ∃ x y z : ℤ, IsPrimitiveRationalDistanceSquare x y z :=
  exists_unitSquareRationalDistancePoint_iff_exists_isRationalDistanceSquare.trans
    exists_isRationalDistanceSquare_iff_exists_primitive

/-! ### Canonical open conjectures and concrete three-vertex sharpness witnesses -/

/-- **The Unit-Square Rational Distance Conjecture** (C. W. Dodge, 1976, *Math. Mag.* 49, 43;
R. K. Guy, 2004, *Unsolved Problems in Number Theory*, Problem D19; P. Brass, W. Moser, and
J. Pach, 2005, *Research Problems in Discrete Geometry*, §5.11): no point in a square with
positive integer side-length $z$ has integer Euclidean distances to all four vertices. -/
def RationalDistanceSquareConjecture : Prop :=
  ∀ x y z : ℤ, ¬ IsRationalDistanceSquare x y z

/-- Defining formula for `PaperLib.Diophantine.RationalDistanceSquareConjecture`. -/
theorem rationalDistanceSquareConjecture_def :
    RationalDistanceSquareConjecture = ∀ x y z : ℤ, ¬ IsRationalDistanceSquare x y z := by
  rfl

/-- Characterization of `PaperLib.Diophantine.RationalDistanceSquareConjecture`. -/
@[grind =]
theorem rationalDistanceSquareConjecture_iff :
    RationalDistanceSquareConjecture ↔ ∀ x y z : ℤ, ¬ IsRationalDistanceSquare x y z := by
  rfl

/-- `PaperLib.Diophantine.RationalDistanceSquareConjecture` is equivalent to the non-existence
of a primitive rational-distance square configuration. -/
theorem rationalDistanceSquareConjecture_iff_not_exists_primitive :
    RationalDistanceSquareConjecture ↔
      ∀ x y z : ℤ, ¬ IsPrimitiveRationalDistanceSquare x y z := by
  rw [rationalDistanceSquareConjecture_iff]
  constructor
  · intro h x y z hprim
    exact h x y z hprim.1
  · intro h x y z hsq
    obtain ⟨_, x₀, y₀, z₀, _, _, _, _, hprim⟩ := hsq.exists_primitive
    exact h x₀ y₀ z₀ hprim

/-- `PaperLib.Diophantine.RationalDistanceSquareConjecture` is equivalent to the non-existence
of a unit-square rational-distance point in $[0, 1]^2 \cap \mathbb{Q}^2$. -/
theorem rationalDistanceSquareConjecture_iff_not_exists_unitSquarePoint :
    RationalDistanceSquareConjecture ↔
      ∀ x y : ℚ, ¬ IsUnitSquareRationalDistancePoint x y := by
  have heq := exists_unitSquareRationalDistancePoint_iff_exists_isRationalDistanceSquare
  rw [rationalDistanceSquareConjecture_iff]
  constructor
  · intro h x y hp
    obtain ⟨X, Y, Z, hsq⟩ := heq.mp ⟨x, y, hp⟩
    exact h X Y Z hsq
  · intro h x y z hsq
    obtain ⟨xq, yq, hp⟩ := heq.mpr ⟨x, y, z, hsq⟩
    exact h xq yq hp

/-- **Fixed side-to-margin ratio $n$ sub-conjecture** of the unit-square rational distance problem:
no point $(x, y)$ in a square of positive integer side-length $z$ whose side-length $z$ is $n$
times the distance from $(x, y)$ to one of the four sides ($x$, $z - x$, $y$, or $z - y$) has four
integer distances to the vertices. -/
def RationalDistanceSquareSideRatioConjecture (n : ℕ) : Prop :=
  ∀ x y z : ℤ,
    (z = (n : ℤ) * x ∨ z = (n : ℤ) * (z - x) ∨ z = (n : ℤ) * y ∨ z = (n : ℤ) * (z - y)) →
      ¬ IsRationalDistanceSquare x y z

/-- Defining formula for `PaperLib.Diophantine.RationalDistanceSquareSideRatioConjecture`. -/
theorem rationalDistanceSquareSideRatioConjecture_def (n : ℕ) :
    RationalDistanceSquareSideRatioConjecture n =
      (∀ x y z : ℤ,
        (z = (n : ℤ) * x ∨ z = (n : ℤ) * (z - x) ∨ z = (n : ℤ) * y ∨ z = (n : ℤ) * (z - y)) →
          ¬ IsRationalDistanceSquare x y z) := by
  rfl

/-- Characterization of `PaperLib.Diophantine.RationalDistanceSquareSideRatioConjecture`. -/
@[grind =]
theorem rationalDistanceSquareSideRatioConjecture_iff {n : ℕ} :
    RationalDistanceSquareSideRatioConjecture n ↔
      ∀ x y z : ℤ,
        (z = (n : ℤ) * x ∨ z = (n : ℤ) * (z - x) ∨ z = (n : ℤ) * y ∨ z = (n : ℤ) * (z - y)) →
          ¬ IsRationalDistanceSquare x y z := by
  rfl

/-- **Prime side-to-margin ratio hypothesis**: for every natural number $n$ such that both $n$ and
$n^2 + 4$ are prime, no rational-distance square configuration $(x, y, z)$ has side-length $z$
equal to $n$ times one of the four margins $x$, $z - x$, $y$, or $z - y$. -/
def RationalDistanceSquarePrimeSideRatioHypothesis : Prop :=
  ∀ n : ℕ, Nat.Prime n → Nat.Prime (n ^ 2 + 4) → RationalDistanceSquareSideRatioConjecture n

/-- Defining formula for
`PaperLib.Diophantine.RationalDistanceSquarePrimeSideRatioHypothesis`. -/
theorem rationalDistanceSquarePrimeSideRatioHypothesis_def :
    RationalDistanceSquarePrimeSideRatioHypothesis =
      ∀ n : ℕ, Nat.Prime n → Nat.Prime (n ^ 2 + 4) →
        RationalDistanceSquareSideRatioConjecture n := by
  rfl

/-- Characterization of
`PaperLib.Diophantine.RationalDistanceSquarePrimeSideRatioHypothesis`. -/
@[grind =]
theorem rationalDistanceSquarePrimeSideRatioHypothesis_iff :
    RationalDistanceSquarePrimeSideRatioHypothesis ↔
      ∀ n : ℕ, Nat.Prime n → Nat.Prime (n ^ 2 + 4) →
        RationalDistanceSquareSideRatioConjecture n := by
  rfl

/-- `PaperLib.Diophantine.RationalDistanceSquareConjecture` implies
`PaperLib.Diophantine.RationalDistanceSquareSideRatioConjecture n` for every $n \in \mathbb{N}$. -/
theorem RationalDistanceSquareConjecture.sideRatio
    (h : RationalDistanceSquareConjecture) (n : ℕ) :
    RationalDistanceSquareSideRatioConjecture n :=
  fun x y z _ ↦ h x y z

/-- `PaperLib.Diophantine.RationalDistanceSquareConjecture` implies
`PaperLib.Diophantine.RationalDistanceSquarePrimeSideRatioHypothesis`. -/
theorem RationalDistanceSquareConjecture.primeSideRatio
    (h : RationalDistanceSquareConjecture) :
    RationalDistanceSquarePrimeSideRatioHypothesis :=
  fun n _ _ ↦ h.sideRatio n

/-- Unconditional base case $n = 0$: `RationalDistanceSquareSideRatioConjecture 0`
holds unconditionally since $z > 0$ in every rational-distance square configuration. -/
theorem rationalDistanceSquareSideRatioConjecture_zero :
    RationalDistanceSquareSideRatioConjecture 0 := by
  intro x y z hratio hsq
  have hz : 0 < z := hsq.pos_z
  rcases hratio with h | h | h | h <;> simp only [Nat.cast_zero, zero_mul] at h <;> omega

private lemma not_isSquare_int_of_between_sq {m n : ℤ} (hm : 0 ≤ m)
    (h1 : m ^ 2 < n) (h2 : n < (m + 1) ^ 2) : ¬ IsSquare n := by
  rintro ⟨r, hr⟩
  have hr2 : |r| * |r| = n := by rw [abs_mul_abs_self, ← hr]
  have hle : |r| ≤ m := by nlinarith [abs_nonneg r]
  have hge : m + 1 ≤ |r| := by nlinarith [abs_nonneg r]
  omega

/-- The triple $(7, 24, 52)$ is a primitive interior three-vertex integer-distance square point
with vertex distances $25$, $53$, and $51$. -/
theorem isThreeVertexDistanceSquare_7_24_52 :
    IsThreeVertexDistanceSquare 7 24 52 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    ⟨25, by decide⟩, ⟨53, by decide⟩, Or.inr ⟨51, by decide⟩⟩

/-- The three-vertex distance witness $(7, 24, 52)$ is not a four-vertex rational-distance square
configuration because $7^2 + (52 - 24)^2 = 833$ is not a square ($28^2 < 833 < 29^2$). -/
theorem not_isRationalDistanceSquare_7_24_52 :
    ¬ IsRationalDistanceSquare 7 24 52 :=
  fun h ↦ not_isSquare_int_of_between_sq (m := 28) (by decide) (by decide) (by decide)
    h.isSquare_topLeft

/-- The triple $(297, 304, 700)$ is a primitive interior three-vertex integer-distance square
point with vertex distances $425$, $565$, and $495$. -/
theorem isThreeVertexDistanceSquare_297_304_700 :
    IsThreeVertexDistanceSquare 297 304 700 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    ⟨425, by decide⟩, ⟨565, by decide⟩, Or.inl ⟨495, by decide⟩⟩

/-- The three-vertex distance witness $(297, 304, 700)$ is not a four-vertex rational-distance
square configuration because $(700 - 297)^2 + 304^2 = 254825$ is not a square
($504^2 < 254825 < 505^2$). -/
theorem not_isRationalDistanceSquare_297_304_700 :
    ¬ IsRationalDistanceSquare 297 304 700 :=
  fun h ↦ not_isSquare_int_of_between_sq (m := 504) (by decide) (by decide) (by decide)
    h.isSquare_bottomRight

/-- Non-vacuity witness: there exists a primitive interior point in an integer-side square with
integer Euclidean distances to three of the four vertices. -/
theorem exists_isThreeVertexDistanceSquare :
    ∃ x y z : ℤ, IsThreeVertexDistanceSquare x y z ∧ ¬ IsRationalDistanceSquare x y z :=
  ⟨7, 24, 52, isThreeVertexDistanceSquare_7_24_52, not_isRationalDistanceSquare_7_24_52⟩

end PaperLib.Diophantine

end
