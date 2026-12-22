module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Combinatorics.Grid.UnitCube

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Generalized Integer Rectangles, Coordinate Projections, and Grid Division

This module develops reusable infrastructure for $n$-dimensional generalized integer rectangles
$R = \prod_{i=0}^{n-1} [a_i, b_i] \subseteq \mathbb{Z}^n$ (`Fin n → ℤ`) with $a_i \le b_i$,
including side cardinalities and side lengths, nondegeneracy, extreme points (corners) and their
canonical binary enumeration, coordinate projection and insertion operators ($\sigma_i$, $\pi_i$),
$\ell_\infty$-distance between subsets of $\mathbb{Z}^n$ valued in $\mathbb{N}_\infty$, 1D integer
interval refinement, and the $n$-dimensional generalized rectangle grid division lemma.

## Main declarations

- `Combinatorics.Grid.GenIntRect`, `Combinatorics.Grid.GenIntRect.toSet`,
  `Combinatorics.Grid.GenIntRect.toFinset`, `Combinatorics.Grid.GenIntRect.ofLInfBall`:
  nonempty axis-aligned generalized integer rectangles in $\mathbb{Z}^n$ and their underlying
  sets, finsets (via `Combinatorics.Grid.gridBox`), and $\ell_\infty$-ball specialization.
- `Combinatorics.Grid.GenIntRect.sideCard`, `Combinatorics.Grid.GenIntRect.sideLen`,
  `Combinatorics.Grid.GenIntRect.card_toFinset`, `Combinatorics.Grid.GenIntRect.IsNondegen`:
  per-coordinate cardinality, side length, exact finset cardinality formula, and nondegeneracy.
- `Combinatorics.Grid.GenIntRect.corner`, `Combinatorics.Grid.GenIntRect.canonicalCorner`,
  `Combinatorics.Grid.GenIntRect.mem_toSet_iff_le_corner`: extreme points of a generalized
  rectangle, their canonical $2^n$-element binary enumeration, and corner-order characterization.
- `Combinatorics.Grid.dropCoord`, `Combinatorics.Grid.insertCoord`,
  `Combinatorics.Grid.GenIntRect.dropCoord`, `Combinatorics.Grid.GenIntRect.insertCoord`,
  `Combinatorics.Grid.GenIntRect.updateCoord`, `Combinatorics.Grid.intLInfDist_insertCoord`:
  coordinate deletion/insertion maps on $\mathbb{Z}^{n+1}$ and generalized rectangles, together
  with exact $\ell_\infty$-distance and side-cardinality formulas.
- `Combinatorics.Grid.setLInfDist`, `Combinatorics.Grid.le_setLInfDist_iff`,
  `Combinatorics.Grid.GenIntRect.le_setLInfDist_of_coord_sep`: $\mathbb{N}_\infty$-valued
  $\ell_\infty$-distance between subsets of $\mathbb{Z}^n$ and coordinatewise separation bounds.
- `Combinatorics.Grid.exists_interval_grid_partition`,
  `Combinatorics.Grid.exists_genIntRect_grid_partition`,
  `Combinatorics.Grid.exists_partition_sdiff_genIntRect`,
  `Combinatorics.Grid.exists_partition_sdiff_genIntRect_finset`: 1D interval refinement into at
  most $2L + 1$ pairwise disjoint generalized intervals and $n$-D rectangle grid division into at
  most $(2L + 1)^n$ pairwise disjoint generalized rectangles.

## References

* Thomas Garrison, Marijn J. H. Heule, Bernardo Subercaseaux, *PackIt! Gamified Rectangle
  Packing*, arXiv:2403.12195 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.Grid

section GenIntRectCore

/-- A nonempty generalized $n$-dimensional integer rectangle
$R = \prod_{i=0}^{n-1} [a_i, b_i] \subseteq \mathbb{Z}^n$ with $a_i \le b_i$ for all
$i : \mathrm{Fin}\,n$. -/
@[ext]
structure GenIntRect (n : ℕ) where
  /-- Coordinatewise lower endpoints $a_i$ of the rectangle. -/
  lower : Fin n → ℤ
  /-- Coordinatewise upper endpoints $b_i$ of the rectangle. -/
  upper : Fin n → ℤ
  /-- Nonemptiness condition $a_i \le b_i$ in every coordinate $i$. -/
  le : ∀ i : Fin n, lower i ≤ upper i

/-- Decidable equality on `Combinatorics.Grid.GenIntRect`. -/
instance instDecidableEqGenIntRect (n : ℕ) : DecidableEq (GenIntRect n) :=
  fun R₁ R₂ ↦ decidable_of_iff (R₁.lower = R₂.lower ∧ R₁.upper = R₂.upper) GenIntRect.ext_iff.symm

/-- The underlying set of lattice points of a generalized integer rectangle $R \subseteq
\mathbb{Z}^n$. -/
def GenIntRect.toSet {n : ℕ} (R : GenIntRect n) : Set (Fin n → ℤ) :=
  {x | ∀ i : Fin n, R.lower i ≤ x i ∧ x i ≤ R.upper i}

/-- Definitional unfolding of `Combinatorics.Grid.GenIntRect.toSet`. -/
lemma GenIntRect.toSet_def {n : ℕ} (R : GenIntRect n) :
    R.toSet = {x | ∀ i : Fin n, R.lower i ≤ x i ∧ x i ≤ R.upper i} := rfl

/-- Coordinatewise membership characterization for `Combinatorics.Grid.GenIntRect.toSet`. -/
@[simp, grind =] lemma GenIntRect.mem_toSet {n : ℕ} {R : GenIntRect n} {x : Fin n → ℤ} :
    x ∈ R.toSet ↔ ∀ i : Fin n, R.lower i ≤ x i ∧ x i ≤ R.upper i := Iff.rfl

/-- `Combinatorics.Grid.GenIntRect.toSet` coincides with the product order interval `Set.Icc`. -/
lemma GenIntRect.toSet_eq_Icc {n : ℕ} (R : GenIntRect n) :
    R.toSet = Set.Icc R.lower R.upper := by
  ext x; simp only [GenIntRect.mem_toSet, Set.mem_Icc, Pi.le_def, forall_and]

/-- The underlying finite set of lattice points of a generalized integer rectangle, defined via
`Combinatorics.Grid.gridBox`. -/
def GenIntRect.toFinset {n : ℕ} (R : GenIntRect n) : Finset (Fin n → ℤ) :=
  gridBox n R.lower R.upper

/-- Definitional unfolding of `Combinatorics.Grid.GenIntRect.toFinset`. -/
lemma GenIntRect.toFinset_def {n : ℕ} (R : GenIntRect n) :
    R.toFinset = gridBox n R.lower R.upper := rfl

/-- Coordinatewise membership characterization for `Combinatorics.Grid.GenIntRect.toFinset`. -/
@[simp, grind =] lemma GenIntRect.mem_toFinset {n : ℕ} {R : GenIntRect n} {x : Fin n → ℤ} :
    x ∈ R.toFinset ↔ ∀ i : Fin n, R.lower i ≤ x i ∧ x i ≤ R.upper i := mem_gridBox

/-- The coercion of `Combinatorics.Grid.GenIntRect.toFinset` to `Set` equals
`Combinatorics.Grid.GenIntRect.toSet`. -/
@[simp, grind =] lemma GenIntRect.coe_toFinset {n : ℕ} (R : GenIntRect n) :
    (R.toFinset : Set (Fin n → ℤ)) = R.toSet := by
  ext x; simp only [Finset.mem_coe, GenIntRect.mem_toFinset, GenIntRect.mem_toSet]

/-- The lower corner `R.lower` belongs to `R.toSet`. -/
lemma GenIntRect.lower_mem_toSet {n : ℕ} (R : GenIntRect n) : R.lower ∈ R.toSet :=
  fun i ↦ ⟨le_rfl, R.le i⟩

/-- The upper corner `R.upper` belongs to `R.toSet`. -/
lemma GenIntRect.upper_mem_toSet {n : ℕ} (R : GenIntRect n) : R.upper ∈ R.toSet :=
  fun i ↦ ⟨R.le i, le_rfl⟩

/-- Every generalized integer rectangle has nonempty underlying set. -/
@[simp] lemma GenIntRect.nonempty_toSet {n : ℕ} (R : GenIntRect n) : R.toSet.Nonempty :=
  ⟨R.lower, R.lower_mem_toSet⟩

/-- Every generalized integer rectangle has nonempty underlying finset. -/
@[simp] lemma GenIntRect.nonempty_toFinset {n : ℕ} (R : GenIntRect n) : R.toFinset.Nonempty :=
  ⟨R.lower, GenIntRect.mem_toFinset.mpr fun i ↦ ⟨le_rfl, R.le i⟩⟩

/-- Coordinatewise characterization of inclusion between generalized integer rectangles. -/
lemma GenIntRect.subset_toSet_iff {n : ℕ} {R₁ R₂ : GenIntRect n} :
    R₁.toSet ⊆ R₂.toSet ↔ ∀ i : Fin n, R₂.lower i ≤ R₁.lower i ∧ R₁.upper i ≤ R₂.upper i :=
  ⟨fun h i ↦ ⟨(h R₁.lower_mem_toSet i).1, (h R₁.upper_mem_toSet i).2⟩,
    fun h _ hx i ↦ ⟨(h i).1.trans (hx i).1, (hx i).2.trans (h i).2⟩⟩

/-- A generalized integer rectangle is uniquely determined by its underlying set of lattice
points. -/
lemma GenIntRect.toSet_injective (n : ℕ) : Function.Injective (@GenIntRect.toSet n) := by
  intro R₁ R₂ h
  have h12 := GenIntRect.subset_toSet_iff.mp h.subset
  have h21 := GenIntRect.subset_toSet_iff.mp h.symm.subset
  ext i
  · exact le_antisymm (h21 i).1 (h12 i).1
  · exact le_antisymm (h12 i).2 (h21 i).2

/-- The generalized integer rectangle realizing the closed $\ell_\infty$-ball $B^\infty_r(c) =
\prod_{i=0}^{n-1} [c_i - r, c_i + r]$. -/
def GenIntRect.ofLInfBall {n : ℕ} (c : Fin n → ℤ) (r : ℕ) : GenIntRect n where
  lower := fun i ↦ c i - (r : ℤ)
  upper := fun i ↦ c i + (r : ℤ)
  le := fun i ↦ by omega

/-- Lower endpoint of `Combinatorics.Grid.GenIntRect.ofLInfBall`. -/
@[simp, grind =] lemma GenIntRect.ofLInfBall_lower {n : ℕ} (c : Fin n → ℤ) (r : ℕ) (i : Fin n) :
    (GenIntRect.ofLInfBall c r).lower i = c i - (r : ℤ) := rfl

/-- Upper endpoint of `Combinatorics.Grid.GenIntRect.ofLInfBall`. -/
@[simp, grind =] lemma GenIntRect.ofLInfBall_upper {n : ℕ} (c : Fin n → ℤ) (r : ℕ) (i : Fin n) :
    (GenIntRect.ofLInfBall c r).upper i = c i + (r : ℤ) := rfl

/-- The finset of lattice points of `GenIntRect.ofLInfBall c r` coincides with
`Combinatorics.Grid.intLInfBall c r`. -/
@[simp, grind =] lemma GenIntRect.toFinset_ofLInfBall {n : ℕ} (c : Fin n → ℤ) (r : ℕ) :
    (GenIntRect.ofLInfBall c r).toFinset = intLInfBall c r := rfl

end GenIntRectCore

section SideLengthAndNondegen

/-- The number of integer points along coordinate $i$ of a generalized rectangle $R$, equal to
$b_i - a_i + 1 \ge 1$. -/
def GenIntRect.sideCard {n : ℕ} (R : GenIntRect n) (i : Fin n) : ℕ :=
  (R.upper i - R.lower i + 1).toNat

/-- Definitional unfolding of `Combinatorics.Grid.GenIntRect.sideCard`. -/
lemma GenIntRect.sideCard_def {n : ℕ} (R : GenIntRect n) (i : Fin n) :
    R.sideCard i = (R.upper i - R.lower i + 1).toNat := rfl

/-- Every coordinate interval of a generalized rectangle contains at least one integer point. -/
lemma GenIntRect.one_le_sideCard {n : ℕ} (R : GenIntRect n) (i : Fin n) :
    1 ≤ R.sideCard i := by
  have hle := R.le i; rw [GenIntRect.sideCard_def]; omega

/-- Integer coercion of `Combinatorics.Grid.GenIntRect.sideCard`. -/
lemma GenIntRect.natCast_sideCard {n : ℕ} (R : GenIntRect n) (i : Fin n) :
    (R.sideCard i : ℤ) = R.upper i - R.lower i + 1 := by
  have hle := R.le i; rw [GenIntRect.sideCard_def]; omega

/-- The cardinality of a generalized integer rectangle equals the product of its per-coordinate
side cardinalities. -/
lemma GenIntRect.card_toFinset {n : ℕ} (R : GenIntRect n) :
    R.toFinset.card = ∏ i : Fin n, R.sideCard i := by
  rw [GenIntRect.toFinset_def, gridBox_def, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Int.card_Icc, GenIntRect.sideCard_def]; congr 1; omega

/-- The side length $b_i - a_i \in \mathbb{N}$ of a generalized rectangle $R$ in coordinate $i$. -/
def GenIntRect.sideLen {n : ℕ} (R : GenIntRect n) (i : Fin n) : ℕ :=
  (R.upper i - R.lower i).toNat

/-- Definitional unfolding of `Combinatorics.Grid.GenIntRect.sideLen`. -/
lemma GenIntRect.sideLen_def {n : ℕ} (R : GenIntRect n) (i : Fin n) :
    R.sideLen i = (R.upper i - R.lower i).toNat := rfl

/-- Integer coercion of `Combinatorics.Grid.GenIntRect.sideLen`. -/
lemma GenIntRect.natCast_sideLen {n : ℕ} (R : GenIntRect n) (i : Fin n) :
    (R.sideLen i : ℤ) = R.upper i - R.lower i := by
  have hle := R.le i; rw [GenIntRect.sideLen_def]; omega

/-- Relation between side cardinality and side length: $\mathrm{sideCard}_i = \mathrm{sideLen}_i +
1$. -/
lemma GenIntRect.sideCard_eq_sideLen_add_one {n : ℕ} (R : GenIntRect n) (i : Fin n) :
    R.sideCard i = R.sideLen i + 1 := by
  have hle := R.le i; rw [GenIntRect.sideCard_def, GenIntRect.sideLen_def]; omega

/-- A generalized integer rectangle is nondegenerate ($n$-dimensional) if $a_i < b_i$ in every
coordinate $i$. -/
def GenIntRect.IsNondegen {n : ℕ} (R : GenIntRect n) : Prop :=
  ∀ i : Fin n, R.lower i < R.upper i

/-- Definitional unfolding of `Combinatorics.Grid.GenIntRect.IsNondegen`. -/
lemma GenIntRect.isNondegen_def {n : ℕ} (R : GenIntRect n) :
    R.IsNondegen = ∀ i : Fin n, R.lower i < R.upper i := rfl

/-- Characterization of `Combinatorics.Grid.GenIntRect.IsNondegen`. -/
@[simp, grind =] lemma GenIntRect.isNondegen_iff {n : ℕ} {R : GenIntRect n} :
    R.IsNondegen ↔ ∀ i : Fin n, R.lower i < R.upper i := Iff.rfl

/-- A generalized rectangle is nondegenerate if and only if every coordinate has side cardinality
at least $2$. -/
lemma GenIntRect.isNondegen_iff_two_le_sideCard {n : ℕ} {R : GenIntRect n} :
    R.IsNondegen ↔ ∀ i : Fin n, 2 ≤ R.sideCard i :=
  forall_congr' fun i ↦ by have hle := R.le i; rw [GenIntRect.sideCard_def]; omega

/-- A generalized rectangle is nondegenerate if and only if every coordinate has side length at
least $1$. -/
lemma GenIntRect.isNondegen_iff_one_le_sideLen {n : ℕ} {R : GenIntRect n} :
    R.IsNondegen ↔ ∀ i : Fin n, 1 ≤ R.sideLen i :=
  forall_congr' fun i ↦ by have hle := R.le i; rw [GenIntRect.sideLen_def]; omega

end SideLengthAndNondegen

section ExtremePoints

/-- The extreme point (corner) of a generalized integer rectangle $R$ indexed by a Boolean mask
$m : \mathrm{Fin}\,n \to \mathrm{Bool}$, taking $b_i$ when $m_i = \mathrm{true}$ and $a_i$ when
$m_i = \mathrm{false}$. -/
def GenIntRect.corner {n : ℕ} (R : GenIntRect n) (mask : Fin n → Bool) : Fin n → ℤ :=
  fun i ↦ if mask i then R.upper i else R.lower i

/-- Definitional unfolding of `Combinatorics.Grid.GenIntRect.corner`. -/
lemma GenIntRect.corner_def {n : ℕ} (R : GenIntRect n) (mask : Fin n → Bool) :
    R.corner mask = fun i ↦ if mask i then R.upper i else R.lower i := rfl

/-- Coordinate evaluation of `Combinatorics.Grid.GenIntRect.corner`. -/
@[simp, grind =] lemma GenIntRect.corner_apply {n : ℕ} (R : GenIntRect n) (mask : Fin n → Bool)
    (i : Fin n) : R.corner mask i = if mask i then R.upper i else R.lower i := rfl

/-- Every corner of $R$ belongs to `R.toSet`. -/
lemma GenIntRect.corner_mem_toSet {n : ℕ} (R : GenIntRect n) (mask : Fin n → Bool) :
    R.corner mask ∈ R.toSet := fun i ↦ by cases h : mask i <;> simp [h, R.le i]

/-- The all-false corner equals `R.lower`. -/
@[simp, grind =] lemma GenIntRect.corner_false {n : ℕ} (R : GenIntRect n) :
    R.corner (fun _ ↦ false) = R.lower := by ext i; simp

/-- The all-true corner equals `R.upper`. -/
@[simp, grind =] lemma GenIntRect.corner_true {n : ℕ} (R : GenIntRect n) :
    R.corner (fun _ ↦ true) = R.upper := by ext i; simp

/-- For a nondegenerate rectangle $R$, distinct Boolean masks give distinct corners. -/
lemma GenIntRect.corner_injective_of_isNondegen {n : ℕ} {R : GenIntRect n}
    (hR : R.IsNondegen) : Function.Injective R.corner := by
  intro m₁ m₂ h
  funext i
  have hi := congr_fun h i; have hlt := hR i
  cases hm₁ : m₁ i <;> cases hm₂ : m₂ i <;> simp [hm₁, hm₂] at hi ⊢ <;> omega

/-- The $k$-th corner in the canonical binary enumeration of the $2^n$ extreme points of $R$:
coordinate $i$ equals $b_i$ if bit $i$ of $k$ is $1$, and $a_i$ otherwise. -/
def GenIntRect.canonicalCorner {n : ℕ} (R : GenIntRect n) (k : Fin (2 ^ n)) : Fin n → ℤ :=
  R.corner (fun i ↦ Nat.testBit k.val i.val)

/-- Definitional unfolding of `Combinatorics.Grid.GenIntRect.canonicalCorner`. -/
lemma GenIntRect.canonicalCorner_def {n : ℕ} (R : GenIntRect n) (k : Fin (2 ^ n)) :
    R.canonicalCorner k = R.corner (fun i ↦ Nat.testBit k.val i.val) := rfl

/-- Coordinate evaluation of `Combinatorics.Grid.GenIntRect.canonicalCorner`. -/
@[simp, grind =] lemma GenIntRect.canonicalCorner_apply {n : ℕ} (R : GenIntRect n)
    (k : Fin (2 ^ n)) (i : Fin n) :
    R.canonicalCorner k i = if Nat.testBit k.val i.val then R.upper i else R.lower i := rfl

/-- Every canonical corner of $R$ belongs to `R.toSet`. -/
lemma GenIntRect.canonicalCorner_mem_toSet {n : ℕ} (R : GenIntRect n) (k : Fin (2 ^ n)) :
    R.canonicalCorner k ∈ R.toSet := R.corner_mem_toSet _

/-- Membership in `R.toSet` is equivalent to being bounded coordinatewise between the minimum
corner and the maximum corner. -/
lemma GenIntRect.mem_toSet_iff_le_corner {n : ℕ} {R : GenIntRect n} {x : Fin n → ℤ} :
    x ∈ R.toSet ↔ R.corner (fun _ ↦ false) ≤ x ∧ x ≤ R.corner (fun _ ↦ true) := by
  simp only [GenIntRect.corner_false, GenIntRect.corner_true, GenIntRect.mem_toSet, Pi.le_def,
    forall_and]

/-- For a nondegenerate rectangle $R$, the canonical corner enumeration is injective on
$\mathrm{Fin}\,(2^n)$. -/
lemma GenIntRect.canonicalCorner_injective_of_isNondegen {n : ℕ} {R : GenIntRect n}
    (hR : R.IsNondegen) : Function.Injective R.canonicalCorner := by
  intro k₁ k₂ h
  have hm := R.corner_injective_of_isNondegen hR h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < n
  · exact congr_fun hm ⟨j, hj⟩
  · have hlt₁ : k₁.val < 2 ^ j :=
      lt_of_lt_of_le k₁.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt₂ : k₂.val < 2 ^ j :=
      lt_of_lt_of_le k₂.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt₁, Nat.testBit_lt_two_pow hlt₂]

end ExtremePoints

section CoordinateProjections

/-- The coordinate-forgetting projection $\sigma_i : \mathbb{Z}^{n+1} \to \mathbb{Z}^n$ deleting
coordinate $i$. -/
def dropCoord {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → ℤ) : Fin n → ℤ :=
  fun j ↦ x (i.succAbove j)

/-- Definitional unfolding of `Combinatorics.Grid.dropCoord`. -/
lemma dropCoord_def {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → ℤ) :
    dropCoord i x = fun j ↦ x (i.succAbove j) := rfl

/-- Coordinate evaluation of `Combinatorics.Grid.dropCoord`. -/
@[simp, grind =] lemma dropCoord_apply {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → ℤ)
    (j : Fin n) : dropCoord i x j = x (i.succAbove j) := rfl

/-- The coordinate-insertion map $\mathbb{Z}^n \times \mathbb{Z} \to \mathbb{Z}^{n+1}$ inserting
scalar $t$ at coordinate $i$. -/
def insertCoord {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℤ) (t : ℤ) : Fin (n + 1) → ℤ :=
  Fin.insertNth (α := fun _ ↦ ℤ) i t y

/-- Definitional unfolding of `Combinatorics.Grid.insertCoord`. -/
lemma insertCoord_def {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℤ) (t : ℤ) :
    insertCoord i y t = Fin.insertNth (α := fun _ ↦ ℤ) i t y := rfl

/-- Evaluating `Combinatorics.Grid.insertCoord` at the inserted coordinate $i$ returns $t$. -/
@[simp, grind =] lemma insertCoord_self {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℤ) (t : ℤ) :
    insertCoord i y t i = t := Fin.insertNth_apply_same (α := fun _ ↦ ℤ) i t y

/-- Evaluating `Combinatorics.Grid.insertCoord` at `i.succAbove j` returns `y j`. -/
@[simp, grind =] lemma insertCoord_succAbove {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℤ) (t : ℤ)
    (j : Fin n) : insertCoord i y t (i.succAbove j) = y j :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ ℤ) i t y j

/-- Dropping coordinate $i$ after inserting at coordinate $i$ recovers the original vector. -/
@[simp, grind =] lemma dropCoord_insertCoord {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℤ) (t : ℤ) :
    dropCoord i (insertCoord i y t) = y := by ext j; simp

/-- Reinserting coordinate $x_i$ after dropping coordinate $i$ recovers $x$. -/
@[simp, grind =] lemma insertCoord_dropCoord {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → ℤ) :
    insertCoord i (dropCoord i x) (x i) = x := by
  ext k; refine Fin.succAboveCases i (by simp) (fun j ↦ by simp) k

/-- Shifting the inserted coordinate by $k \in \mathbb{Z}$ translates by $k \cdot \mathbf{e}_i$. -/
lemma insertCoord_add {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℤ) (t k : ℤ) :
    insertCoord i y (t + k) = insertCoord i y t + k • stdBasisVec (n + 1) i := by
  ext m
  refine Fin.succAboveCases i (by simp [stdBasisVec_self]) (fun j ↦ ?_) m
  simp [stdBasisVec_ne (Fin.succAbove_ne i j)]

/-- Exact $\ell_\infty$-distance between two vectors formed by `Combinatorics.Grid.insertCoord` at
the same coordinate $i$. -/
lemma intLInfDist_insertCoord {n : ℕ} (i : Fin (n + 1)) (y₁ y₂ : Fin n → ℤ) (t₁ t₂ : ℤ) :
    intLInfDist (insertCoord i y₁ t₁) (insertCoord i y₂ t₂) =
      max (intLInfDist y₁ y₂) (t₁ - t₂).natAbs := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [intLInfDist_le_iff]
    intro k
    refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k
    · simpa only [insertCoord_self] using le_max_right (intLInfDist y₁ y₂) (t₁ - t₂).natAbs
    · simpa only [insertCoord_succAbove, intLInfDist_def, Pi.sub_apply] using
        (natAbs_le_intLInfNorm (y₁ - y₂) j).trans (le_max_left _ _)
  · rw [intLInfDist_le_iff]
    intro j
    simpa only [intLInfDist_def, Pi.sub_apply, insertCoord_succAbove] using
      natAbs_le_intLInfNorm (insertCoord i y₁ t₁ - insertCoord i y₂ t₂) (i.succAbove j)
  · simpa only [intLInfDist_def, Pi.sub_apply, insertCoord_self] using
      natAbs_le_intLInfNorm (insertCoord i y₁ t₁ - insertCoord i y₂ t₂) i

/-- Coordinate projection does not increase $\ell_\infty$-distance. -/
lemma intLInfDist_dropCoord_le {n : ℕ} (i : Fin (n + 1)) (x₁ x₂ : Fin (n + 1) → ℤ) :
    intLInfDist (dropCoord i x₁) (dropCoord i x₂) ≤ intLInfDist x₁ x₂ :=
  intLInfDist_le_iff.mpr fun j ↦ natAbs_le_intLInfNorm (x₁ - x₂) (i.succAbove j)

/-- The coordinate-forgetting projection $\sigma_i(R)$ of a generalized $(n+1)$-dimensional
rectangle $R$. -/
def GenIntRect.dropCoord {n : ℕ} (i : Fin (n + 1)) (R : GenIntRect (n + 1)) : GenIntRect n where
  lower := Combinatorics.Grid.dropCoord i R.lower
  upper := Combinatorics.Grid.dropCoord i R.upper
  le := fun j ↦ R.le (i.succAbove j)

/-- Lower endpoint of `Combinatorics.Grid.GenIntRect.dropCoord`. -/
@[simp, grind =] lemma GenIntRect.dropCoord_lower {n : ℕ} (i : Fin (n + 1))
    (R : GenIntRect (n + 1)) (j : Fin n) :
    (GenIntRect.dropCoord i R).lower j = R.lower (i.succAbove j) := rfl

/-- Upper endpoint of `Combinatorics.Grid.GenIntRect.dropCoord`. -/
@[simp, grind =] lemma GenIntRect.dropCoord_upper {n : ℕ} (i : Fin (n + 1))
    (R : GenIntRect (n + 1)) (j : Fin n) :
    (GenIntRect.dropCoord i R).upper j = R.upper (i.succAbove j) := rfl

/-- Lifting a generalized $n$-dimensional rectangle $P$ by inserting an integer interval $[a, b]$
at coordinate $i$. -/
def GenIntRect.insertCoord {n : ℕ} (i : Fin (n + 1)) (P : GenIntRect n) (a b : ℤ)
    (hab : a ≤ b) : GenIntRect (n + 1) where
  lower := Combinatorics.Grid.insertCoord i P.lower a
  upper := Combinatorics.Grid.insertCoord i P.upper b
  le := fun k ↦ Fin.succAboveCases i (by simpa only [insertCoord_self] using hab)
    (fun j ↦ by simpa only [insertCoord_succAbove] using P.le j) k

/-- Lower endpoint vector of `Combinatorics.Grid.GenIntRect.insertCoord`. -/
@[simp, grind =] lemma GenIntRect.insertCoord_lower {n : ℕ} (i : Fin (n + 1)) (P : GenIntRect n)
    (a b : ℤ) (hab : a ≤ b) :
    (GenIntRect.insertCoord i P a b hab).lower = Combinatorics.Grid.insertCoord i P.lower a := rfl

/-- Upper endpoint vector of `Combinatorics.Grid.GenIntRect.insertCoord`. -/
@[simp, grind =] lemma GenIntRect.insertCoord_upper {n : ℕ} (i : Fin (n + 1)) (P : GenIntRect n)
    (a b : ℤ) (hab : a ≤ b) :
    (GenIntRect.insertCoord i P a b hab).upper = Combinatorics.Grid.insertCoord i P.upper b := rfl

/-- Replacing coordinate $i$ of a generalized rectangle $R$ with the interval $[a, b]$. -/
def GenIntRect.updateCoord {n : ℕ} (R : GenIntRect n) (i : Fin n) (a b : ℤ)
    (hab : a ≤ b) : GenIntRect n where
  lower := Function.update R.lower i a
  upper := Function.update R.upper i b
  le := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using hab
    · simpa only [Function.update_of_ne hji] using R.le j

/-- Lower endpoint vector of `Combinatorics.Grid.GenIntRect.updateCoord`. -/
@[simp, grind =] lemma GenIntRect.updateCoord_lower {n : ℕ} (R : GenIntRect n) (i : Fin n)
    (a b : ℤ) (hab : a ≤ b) :
    (R.updateCoord i a b hab).lower = Function.update R.lower i a := rfl

/-- Upper endpoint vector of `Combinatorics.Grid.GenIntRect.updateCoord`. -/
@[simp, grind =] lemma GenIntRect.updateCoord_upper {n : ℕ} (R : GenIntRect n) (i : Fin n)
    (a b : ℤ) (hab : a ≤ b) :
    (R.updateCoord i a b hab).upper = Function.update R.upper i b := rfl

/-- Membership characterization for `Combinatorics.Grid.GenIntRect.insertCoord`. -/
lemma GenIntRect.mem_insertCoord_toSet_iff {n : ℕ} {i : Fin (n + 1)} {P : GenIntRect n}
    {a b : ℤ} {hab : a ≤ b} {x : Fin (n + 1) → ℤ} :
    x ∈ (GenIntRect.insertCoord i P a b hab).toSet ↔
      Combinatorics.Grid.dropCoord i x ∈ P.toSet ∧ a ≤ x i ∧ x i ≤ b := by
  refine ⟨fun hx ↦ ⟨fun j ↦ ?_, ?_⟩, fun ⟨hP, hxi⟩ k ↦ ?_⟩
  · simpa only [GenIntRect.insertCoord_lower, GenIntRect.insertCoord_upper,
      insertCoord_succAbove, dropCoord_apply] using hx (i.succAbove j)
  · simpa only [GenIntRect.insertCoord_lower, GenIntRect.insertCoord_upper,
      insertCoord_self] using hx i
  · refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k
    · simpa only [GenIntRect.insertCoord_lower, GenIntRect.insertCoord_upper,
        insertCoord_self] using hxi
    · simpa only [GenIntRect.insertCoord_lower, GenIntRect.insertCoord_upper,
        insertCoord_succAbove, dropCoord_apply] using hP j

/-- Membership characterization for `Combinatorics.Grid.GenIntRect.dropCoord`. -/
lemma GenIntRect.mem_dropCoord_toSet_iff {n : ℕ} {i : Fin (n + 1)} {R : GenIntRect (n + 1)}
    {y : Fin n → ℤ} :
    y ∈ (GenIntRect.dropCoord i R).toSet ↔
      ∀ j : Fin n, R.lower (i.succAbove j) ≤ y j ∧ y j ≤ R.upper (i.succAbove j) := Iff.rfl

/-- The underlying set of $\sigma_i(R)$ equals the image of $R$ under the coordinate projection
`Combinatorics.Grid.dropCoord`. -/
lemma GenIntRect.dropCoord_toSet_eq_image {n : ℕ} (i : Fin (n + 1)) (R : GenIntRect (n + 1)) :
    (GenIntRect.dropCoord i R).toSet = Combinatorics.Grid.dropCoord i '' R.toSet := by
  ext y
  refine ⟨fun hy ↦ ⟨Combinatorics.Grid.insertCoord i y (R.lower i), ?_, ?_⟩, ?_⟩
  · intro k
    refine Fin.succAboveCases i (by simpa only [insertCoord_self] using ⟨le_rfl, R.le i⟩)
      (fun j ↦ by simpa only [insertCoord_succAbove, GenIntRect.dropCoord_lower,
        GenIntRect.dropCoord_upper] using hy j) k
  · exact Combinatorics.Grid.dropCoord_insertCoord i y (R.lower i)
  · rintro ⟨x, hx, rfl⟩ j; exact hx (i.succAbove j)

/-- Membership characterization for `Combinatorics.Grid.GenIntRect.updateCoord`. -/
lemma GenIntRect.mem_updateCoord_toSet_iff {n : ℕ} {R : GenIntRect n} {i : Fin n}
    {a b : ℤ} {hab : a ≤ b} {x : Fin n → ℤ} :
    x ∈ (R.updateCoord i a b hab).toSet ↔
      (a ≤ x i ∧ x i ≤ b) ∧ ∀ j : Fin n, j ≠ i → R.lower j ≤ x j ∧ x j ≤ R.upper j := by
  refine ⟨fun hx ↦ ⟨?_, fun j hji ↦ ?_⟩, fun ⟨hxi, hrest⟩ j ↦ ?_⟩
  · simpa only [GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
      Function.update_self] using hx i
  · simpa only [GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
      Function.update_of_ne hji] using hx j
  · by_cases hji : j = i
    · subst hji; simpa only [GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
        Function.update_self] using hxi
    · simpa only [GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
        Function.update_of_ne hji] using hrest j hji

/-- Projecting coordinate $i$ after inserting an interval at coordinate $i$ recovers $P$. -/
@[simp, grind =] lemma GenIntRect.dropCoord_insertCoord {n : ℕ} (i : Fin (n + 1))
    (P : GenIntRect n) (a b : ℤ) (hab : a ≤ b) :
    GenIntRect.dropCoord i (GenIntRect.insertCoord i P a b hab) = P := by ext j <;> simp

/-- Reinserting coordinate $i$'s interval after projecting coordinate $i$ recovers $R$. -/
@[simp, grind =] lemma GenIntRect.insertCoord_dropCoord {n : ℕ} (i : Fin (n + 1))
    (R : GenIntRect (n + 1)) :
    GenIntRect.insertCoord i (GenIntRect.dropCoord i R) (R.lower i) (R.upper i) (R.le i) = R := by
  ext k
  · exact congr_fun (Combinatorics.Grid.insertCoord_dropCoord i R.lower) k
  · exact congr_fun (Combinatorics.Grid.insertCoord_dropCoord i R.upper) k

/-- Side cardinality of `GenIntRect.dropCoord i R` at coordinate $j$. -/
@[simp, grind =] lemma GenIntRect.sideCard_dropCoord {n : ℕ} (i : Fin (n + 1))
    (R : GenIntRect (n + 1)) (j : Fin n) :
    (GenIntRect.dropCoord i R).sideCard j = R.sideCard (i.succAbove j) := rfl

/-- Side cardinality of `GenIntRect.insertCoord i P a b hab` at the inserted coordinate $i$. -/
@[simp, grind =] lemma GenIntRect.sideCard_insertCoord_self {n : ℕ} (i : Fin (n + 1))
    (P : GenIntRect n) (a b : ℤ) (hab : a ≤ b) :
    (GenIntRect.insertCoord i P a b hab).sideCard i = (b - a + 1).toNat := by
  simp [GenIntRect.sideCard_def]

/-- Side cardinality of `GenIntRect.insertCoord i P a b hab` at `i.succAbove j`. -/
@[simp, grind =] lemma GenIntRect.sideCard_insertCoord_succAbove {n : ℕ} (i : Fin (n + 1))
    (P : GenIntRect n) (a b : ℤ) (hab : a ≤ b) (j : Fin n) :
    (GenIntRect.insertCoord i P a b hab).sideCard (i.succAbove j) = P.sideCard j := by
  simp [GenIntRect.sideCard_def]

/-- Side length of `GenIntRect.dropCoord i R` at coordinate $j$. -/
@[simp, grind =] lemma GenIntRect.sideLen_dropCoord {n : ℕ} (i : Fin (n + 1))
    (R : GenIntRect (n + 1)) (j : Fin n) :
    (GenIntRect.dropCoord i R).sideLen j = R.sideLen (i.succAbove j) := rfl

/-- Side length of `GenIntRect.insertCoord i P a b hab` at the inserted coordinate $i$. -/
@[simp, grind =] lemma GenIntRect.sideLen_insertCoord_self {n : ℕ} (i : Fin (n + 1))
    (P : GenIntRect n) (a b : ℤ) (hab : a ≤ b) :
    (GenIntRect.insertCoord i P a b hab).sideLen i = (b - a).toNat := by
  simp [GenIntRect.sideLen_def]

/-- Side length of `GenIntRect.insertCoord i P a b hab` at `i.succAbove j`. -/
@[simp, grind =] lemma GenIntRect.sideLen_insertCoord_succAbove {n : ℕ} (i : Fin (n + 1))
    (P : GenIntRect n) (a b : ℤ) (hab : a ≤ b) (j : Fin n) :
    (GenIntRect.insertCoord i P a b hab).sideLen (i.succAbove j) = P.sideLen j := by
  simp [GenIntRect.sideLen_def]

end CoordinateProjections

section SetLInfDist

/-- The $\ell_\infty$-distance $\rho(A, B) = \inf\{\|x - y\|_\infty \mid x \in A, y \in B\}$
between two subsets $A, B \subseteq \mathbb{Z}^n$, valued in $\mathbb{N}_\infty$ (taking value
$\top$ when either set is empty). -/
noncomputable def setLInfDist {n : ℕ} (A B : Set (Fin n → ℤ)) : ℕ∞ :=
  ⨅ x ∈ A, ⨅ y ∈ B, (intLInfDist x y : ℕ∞)

/-- Definitional unfolding of `Combinatorics.Grid.setLInfDist`. -/
lemma setLInfDist_def {n : ℕ} (A B : Set (Fin n → ℤ)) :
    setLInfDist A B = ⨅ x ∈ A, ⨅ y ∈ B, (intLInfDist x y : ℕ∞) := rfl

/-- Lower-bound characterization of `Combinatorics.Grid.setLInfDist` for natural numbers $d$. -/
lemma le_setLInfDist_iff {n : ℕ} {A B : Set (Fin n → ℤ)} {d : ℕ} :
    (d : ℕ∞) ≤ setLInfDist A B ↔ ∀ x ∈ A, ∀ y ∈ B, d ≤ intLInfDist x y := by
  simp only [setLInfDist_def, le_iInf_iff, Nat.cast_le]

/-- Upper bound on `Combinatorics.Grid.setLInfDist` witnessed by any pair of points $x \in A$ and
$y \in B$. -/
lemma setLInfDist_le_of_mem {n : ℕ} {A B : Set (Fin n → ℤ)} {x y : Fin n → ℤ}
    (hx : x ∈ A) (hy : y ∈ B) :
    setLInfDist A B ≤ (intLInfDist x y : ℕ∞) := iInf₂_le_of_le x hx (iInf₂_le y hy)

/-- Symmetry of `Combinatorics.Grid.setLInfDist`. -/
lemma setLInfDist_symm {n : ℕ} (A B : Set (Fin n → ℤ)) :
    setLInfDist A B = setLInfDist B A := by
  refine le_antisymm ?_ ?_ <;>
  · simp only [setLInfDist_def, le_iInf_iff]
    intro x hx y hy
    rw [intLInfDist_comm]
    exact iInf₂_le_of_le y hy (iInf₂_le x hx)

/-- Antitonicity of `Combinatorics.Grid.setLInfDist` with respect to set inclusion. -/
lemma setLInfDist_mono {n : ℕ} {A₁ A₂ B₁ B₂ : Set (Fin n → ℤ)}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    setLInfDist A₂ B₂ ≤ setLInfDist A₁ B₁ := by
  simp only [setLInfDist_def, le_iInf_iff]
  intro x hx y hy
  exact iInf₂_le_of_le x (hA hx) (iInf₂_le y (hB hy))

/-- The $\ell_\infty$-distance from the empty set is $\top$. -/
@[simp, grind =] lemma setLInfDist_eq_top_of_empty_left {n : ℕ} (B : Set (Fin n → ℤ)) :
    setLInfDist (∅ : Set (Fin n → ℤ)) B = ⊤ := by simp [setLInfDist_def]

/-- The $\ell_\infty$-distance to the empty set is $\top$. -/
@[simp, grind =] lemma setLInfDist_eq_top_of_empty_right {n : ℕ} (A : Set (Fin n → ℤ)) :
    setLInfDist A (∅ : Set (Fin n → ℤ)) = ⊤ := by
  rw [setLInfDist_symm, setLInfDist_eq_top_of_empty_left]

/-- Two subsets at $\ell_\infty$-distance at least $1$ are disjoint. -/
lemma disjoint_of_one_le_setLInfDist {n : ℕ} {A B : Set (Fin n → ℤ)}
    (h : (1 : ℕ∞) ≤ setLInfDist A B) : Disjoint A B := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  have h1 : 1 ≤ intLInfDist x x := (le_setLInfDist_iff (d := 1)).mp h x hxA x hxB
  simp only [intLInfDist_self] at h1; omega

/-- Coordinatewise separation bound for generalized integer rectangles: if $R$ and $Q$ are
separated by at least $d$ along some coordinate $i$, then $\rho(R, Q) \ge d$. -/
lemma GenIntRect.le_setLInfDist_of_coord_sep {n : ℕ} {R Q : GenIntRect n} {d : ℕ}
    (i : Fin n) (h : R.upper i + (d : ℤ) ≤ Q.lower i ∨ Q.upper i + (d : ℤ) ≤ R.lower i) :
    (d : ℕ∞) ≤ setLInfDist R.toSet Q.toSet := by
  rw [le_setLInfDist_iff]
  intro x hx y hy
  have hxi := hx i; have hyi := hy i
  exact (show d ≤ (x i - y i).natAbs by omega).trans (natAbs_le_intLInfNorm (x - y) i)

end SetLInfDist

section GridDivision

/-- Splitting a pairwise-disjoint finset of nonempty closed integer intervals at a single cut
point $k \in \mathbb{Z}$ increases the cardinality by at most $1$, preserves pairwise disjointness
and the union, refines every original interval, and separates every resulting interval from $k$. -/
private lemma exists_interval_split_at (P : Finset { p : ℤ × ℤ // p.1 ≤ p.2 })
    (hdisj : (P : Set { p : ℤ × ℤ // p.1 ≤ p.2 }).PairwiseDisjoint
      (fun p ↦ Set.Icc p.val.1 p.val.2)) (k : ℤ) :
    ∃ P' : Finset { p : ℤ × ℤ // p.1 ≤ p.2 },
      P'.card ≤ P.card + 1 ∧
      (P' : Set { p : ℤ × ℤ // p.1 ≤ p.2 }).PairwiseDisjoint (fun p ↦ Set.Icc p.val.1 p.val.2) ∧
      (⋃ p ∈ P', Set.Icc p.val.1 p.val.2) = (⋃ p ∈ P, Set.Icc p.val.1 p.val.2) ∧
      (∀ q ∈ P', ∃ p ∈ P, Set.Icc q.val.1 q.val.2 ⊆ Set.Icc p.val.1 p.val.2) ∧
      (∀ q ∈ P', q.val.2 < k ∨ k ≤ q.val.1) := by
  classical
  by_cases hsplit : ∃ p ∈ P, p.val.1 < k ∧ k ≤ p.val.2
  · obtain ⟨p₀, hp₀, hlt, hle⟩ := hsplit
    have huniq : ∀ q ∈ P, q ≠ p₀ → ¬ (q.val.1 < k ∧ k ≤ q.val.2) := fun q hq hne ⟨hq1, hq2⟩ ↦
      Set.disjoint_left.mp (hdisj hq hp₀ hne) ⟨le_of_lt hq1, hq2⟩ ⟨le_of_lt hlt, hle⟩
    let pL : { p : ℤ × ℤ // p.1 ≤ p.2 } := ⟨(p₀.val.1, k - 1), by omega⟩
    let pR : { p : ℤ × ℤ // p.1 ≤ p.2 } := ⟨(k, p₀.val.2), hle⟩
    let P' : Finset { p : ℤ × ℤ // p.1 ≤ p.2 } := insert pL (insert pR (P.erase p₀))
    have hpL_sub : Set.Icc pL.val.1 pL.val.2 ⊆ Set.Icc p₀.val.1 p₀.val.2 := fun x hx ↦ by
      simp only [Set.mem_Icc, pL] at hx ⊢; omega
    have hpR_sub : Set.Icc pR.val.1 pR.val.2 ⊆ Set.Icc p₀.val.1 p₀.val.2 := fun x hx ↦ by
      simp only [Set.mem_Icc, pR] at hx ⊢; omega
    have hdisjLR : Disjoint (Set.Icc pL.val.1 pL.val.2) (Set.Icc pR.val.1 pR.val.2) := by
      rw [Set.disjoint_left]; intro x hxL hxR; simp only [Set.mem_Icc, pL, pR] at hxL hxR; omega
    have hcard : P'.card ≤ P.card + 1 := by
      have hpos : 1 ≤ P.card := Finset.one_le_card.mpr ⟨p₀, hp₀⟩
      have h1 : P'.card ≤ (insert pR (P.erase p₀)).card + 1 := Finset.card_insert_le _ _
      have h2 := Finset.card_insert_le pR (P.erase p₀)
      have h3 := Finset.card_erase_of_mem hp₀
      omega
    have hdisj' : (P' : Set { p : ℤ × ℤ // p.1 ≤ p.2 }).PairwiseDisjoint
        (fun p ↦ Set.Icc p.val.1 p.val.2) := by
      intro q₁ hq₁ q₂ hq₂ hne
      simp only [Finset.mem_coe, P', Finset.mem_insert, Finset.mem_erase] at hq₁ hq₂
      rcases hq₁ with rfl | rfl | ⟨hne₁, hq₁P⟩ <;> rcases hq₂ with rfl | rfl | ⟨hne₂, hq₂P⟩
      · exact (hne rfl).elim
      · exact hdisjLR
      · exact (hdisj hp₀ hq₂P (Ne.symm hne₂)).mono_left hpL_sub
      · exact hdisjLR.symm
      · exact (hne rfl).elim
      · exact (hdisj hp₀ hq₂P (Ne.symm hne₂)).mono_left hpR_sub
      · exact (hdisj hq₁P hp₀ hne₁).mono_right hpL_sub
      · exact (hdisj hq₁P hp₀ hne₁).mono_right hpR_sub
      · exact hdisj hq₁P hq₂P hne
    have hunion : (⋃ p ∈ P', Set.Icc p.val.1 p.val.2) = (⋃ p ∈ P, Set.Icc p.val.1 p.val.2) := by
      ext x
      simp only [Set.mem_iUnion, exists_prop, P', Finset.mem_insert, Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro ⟨q, rfl | rfl | ⟨_, hqP⟩, hx⟩
        · exact ⟨p₀, hp₀, hpL_sub hx⟩
        · exact ⟨p₀, hp₀, hpR_sub hx⟩
        · exact ⟨q, hqP, hx⟩
      · rintro ⟨p, hpP, hx⟩
        by_cases hpeq : p = p₀
        · subst hpeq
          by_cases hxk : x < k
          · exact ⟨pL, Or.inl rfl, by simp only [Set.mem_Icc, pL] at hx ⊢; omega⟩
          · exact ⟨pR, Or.inr (Or.inl rfl), by simp only [Set.mem_Icc, pR] at hx ⊢; omega⟩
        · exact ⟨p, Or.inr (Or.inr ⟨hpeq, hpP⟩), hx⟩
    have href : ∀ q ∈ P', ∃ p ∈ P, Set.Icc q.val.1 q.val.2 ⊆ Set.Icc p.val.1 p.val.2 := by
      intro q hq; simp only [P', Finset.mem_insert, Finset.mem_erase] at hq
      rcases hq with rfl | rfl | ⟨_, hqP⟩
      · exact ⟨p₀, hp₀, hpL_sub⟩
      · exact ⟨p₀, hp₀, hpR_sub⟩
      · exact ⟨q, hqP, subset_rfl⟩
    have hsep : ∀ q ∈ P', q.val.2 < k ∨ k ≤ q.val.1 := by
      intro q hq; simp only [P', Finset.mem_insert, Finset.mem_erase] at hq
      rcases hq with rfl | rfl | ⟨hne, hqP⟩
      · left; simp only [pL]; omega
      · right; simp only [pR]; omega
      · have := huniq q hqP hne; omega
    exact ⟨P', hcard, hdisj', hunion, href, hsep⟩
  · refine ⟨P, Nat.le_succ P.card, hdisj, rfl, fun q hq ↦ ⟨q, hq, subset_rfl⟩, fun q hq ↦ ?_⟩
    push Not at hsplit; have := hsplit q hq; omega

/-- 1D integer interval grid partition: given a nonempty integer interval $[A, B]$ and $L$
intervals $I_0, \dots, I_{L-1}$, there exists a partition of $[A, B]$ into at most $2L + 1$
pairwise disjoint nonempty integer intervals, each of which is either contained in or disjoint
from every $I_\ell$. -/
theorem exists_interval_grid_partition (A B : ℤ) (hAB : A ≤ B) (L : ℕ)
    (I : Fin L → ℤ × ℤ) :
    ∃ P : Finset { p : ℤ × ℤ // p.1 ≤ p.2 },
      P.card ≤ 2 * L + 1 ∧
      (P : Set { p : ℤ × ℤ // p.1 ≤ p.2 }).PairwiseDisjoint (fun p ↦ Set.Icc p.val.1 p.val.2) ∧
      (⋃ p ∈ P, Set.Icc p.val.1 p.val.2) = Set.Icc A B ∧
      ∀ ℓ : Fin L, ∀ p ∈ P,
        Set.Icc p.val.1 p.val.2 ⊆ Set.Icc (I ℓ).1 (I ℓ).2 ∨
        Disjoint (Set.Icc p.val.1 p.val.2) (Set.Icc (I ℓ).1 (I ℓ).2) := by
  induction L with
  | zero => exact ⟨{⟨(A, B), hAB⟩}, by simp, by simp, by simp, fun ℓ ↦ Fin.elim0 ℓ⟩
  | succ L ih =>
    obtain ⟨P₀, hcard₀, hdisj₀, hunion₀, halign₀⟩ := ih (fun ℓ ↦ I ℓ.castSucc)
    let c := (I (Fin.last L)).1; let d := (I (Fin.last L)).2
    obtain ⟨P₁, hcard₁, hdisj₁, hunion₁, href₁, hsep₁⟩ := exists_interval_split_at P₀ hdisj₀ c
    obtain ⟨P₂, hcard₂, hdisj₂, hunion₂, href₂, hsep₂⟩ := exists_interval_split_at P₁ hdisj₁ (d + 1)
    refine ⟨P₂, by omega, hdisj₂, hunion₂.trans (hunion₁.trans hunion₀), fun ℓ p hp₂ ↦ ?_⟩
    obtain ⟨q, hq₁, hpq⟩ := href₂ p hp₂
    obtain ⟨r, hr₀, hqr⟩ := href₁ q hq₁
    refine Fin.lastCases ?_ (fun ℓ' ↦ ?_) ℓ
    · have hsep_c : p.val.2 < c ∨ c ≤ p.val.1 := by
        have hp_low : q.val.1 ≤ p.val.1 := (hpq ⟨le_rfl, p.property⟩).1
        have hp_high : p.val.2 ≤ q.val.2 := (hpq ⟨p.property, le_rfl⟩).2
        rcases hsep₁ q hq₁ with h1 | h2 <;> [left; right] <;> omega
      rcases hsep_c with hlt_c | hge_c
      · right; rw [Set.disjoint_left]; intro x hx₁ hx₂
        simp only [Set.mem_Icc] at hx₁ hx₂; change c ≤ x ∧ x ≤ d at hx₂; omega
      · rcases hsep₂ p hp₂ with hle_d | hgt_d
        · left; intro x hx; simp only [Set.mem_Icc] at hx ⊢; change c ≤ x ∧ x ≤ d; omega
        · right; rw [Set.disjoint_left]; intro x hx₁ hx₂
          simp only [Set.mem_Icc] at hx₁ hx₂; change c ≤ x ∧ x ≤ d at hx₂; omega
    · rcases halign₀ ℓ' r hr₀ with hsub | hdisj
      · exact Or.inl (hpq.trans (hqr.trans hsub))
      · exact Or.inr (hdisj.mono_left (hpq.trans hqr))

/-- In any interval partition of $[A, B]$ aligned with an interval $[c, d]$, the intersection
$[c, d] \cap [A, B]$ equals the union of the partition pieces contained in $[c, d]$. -/
lemma biUnion_filter_subset_eq_inter {A B c d : ℤ}
    {P : Finset { p : ℤ × ℤ // p.1 ≤ p.2 }}
    (hunion : (⋃ p ∈ P, Set.Icc p.val.1 p.val.2) = Set.Icc A B)
    (halign : ∀ p ∈ P,
      Set.Icc p.val.1 p.val.2 ⊆ Set.Icc c d ∨ Disjoint (Set.Icc p.val.1 p.val.2) (Set.Icc c d)) :
    (⋃ p ∈ P, ⋃ (_ : Set.Icc p.val.1 p.val.2 ⊆ Set.Icc c d), Set.Icc p.val.1 p.val.2) =
      Set.Icc c d ∩ Set.Icc A B := by
  ext x
  simp only [Set.mem_iUnion, exists_prop, Set.mem_inter_iff]
  refine ⟨fun ⟨p, hpP, hsub, hxp⟩ ↦ ⟨hsub hxp, hunion ▸ Set.mem_biUnion hpP hxp⟩, ?_⟩
  rintro ⟨hxcd, hxAB⟩
  rw [← hunion] at hxAB
  obtain ⟨p, hpP, hxp⟩ := Set.mem_iUnion₂.mp hxAB
  rcases halign p hpP with hsub | hdisj
  · exact ⟨p, hpP, hsub, hxp⟩
  · exact (Set.disjoint_left.mp hdisj hxp hxcd).elim

/-- $n$-dimensional rectangle grid division: given a generalized integer rectangle $R$ and $L$
generalized integer rectangles $S_0, \dots, S_{L-1}$, there exists a partition of $R$ into at
most $(2L + 1)^n$ pairwise disjoint generalized integer rectangles, each of which is either
contained in or disjoint from every $S_\ell$. -/
theorem exists_genIntRect_grid_partition {n : ℕ} (R : GenIntRect n) (L : ℕ)
    (S : Fin L → GenIntRect n) :
    ∃ P : Finset (GenIntRect n),
      P.card ≤ (2 * L + 1) ^ n ∧
      (P : Set (GenIntRect n)).PairwiseDisjoint GenIntRect.toSet ∧
      (⋃ Q ∈ P, Q.toSet) = R.toSet ∧
      ∀ Q ∈ P, ∀ ℓ : Fin L, Q.toSet ⊆ (S ℓ).toSet ∨ Disjoint Q.toSet (S ℓ).toSet := by
  classical
  have h1D : ∀ i : Fin n, ∃ Pi : Finset { p : ℤ × ℤ // p.1 ≤ p.2 },
      Pi.card ≤ 2 * L + 1 ∧
      (Pi : Set { p : ℤ × ℤ // p.1 ≤ p.2 }).PairwiseDisjoint (fun p ↦ Set.Icc p.val.1 p.val.2) ∧
      (⋃ p ∈ Pi, Set.Icc p.val.1 p.val.2) = Set.Icc (R.lower i) (R.upper i) ∧
      ∀ ℓ : Fin L, ∀ p ∈ Pi,
        Set.Icc p.val.1 p.val.2 ⊆ Set.Icc ((S ℓ).lower i) ((S ℓ).upper i) ∨
        Disjoint (Set.Icc p.val.1 p.val.2) (Set.Icc ((S ℓ).lower i) ((S ℓ).upper i)) :=
    fun i ↦ exists_interval_grid_partition (R.lower i) (R.upper i) (R.le i) L
      (fun ℓ ↦ ((S ℓ).lower i, (S ℓ).upper i))
  let Pi : Fin n → Finset { p : ℤ × ℤ // p.1 ≤ p.2 } := fun i ↦ (h1D i).choose
  have hPi_card : ∀ i, (Pi i).card ≤ 2 * L + 1 := fun i ↦ (h1D i).choose_spec.1
  have hPi_disj : ∀ i, (Pi i : Set { p : ℤ × ℤ // p.1 ≤ p.2 }).PairwiseDisjoint
      (fun p ↦ Set.Icc p.val.1 p.val.2) := fun i ↦ (h1D i).choose_spec.2.1
  have hPi_union : ∀ i, (⋃ p ∈ Pi i, Set.Icc p.val.1 p.val.2) = Set.Icc (R.lower i) (R.upper i) :=
    fun i ↦ (h1D i).choose_spec.2.2.1
  have hPi_align : ∀ i ℓ, ∀ p ∈ Pi i,
      Set.Icc p.val.1 p.val.2 ⊆ Set.Icc ((S ℓ).lower i) ((S ℓ).upper i) ∨
      Disjoint (Set.Icc p.val.1 p.val.2) (Set.Icc ((S ℓ).lower i) ((S ℓ).upper i)) :=
    fun i ↦ (h1D i).choose_spec.2.2.2
  let toRect : (Fin n → { p : ℤ × ℤ // p.1 ≤ p.2 }) → GenIntRect n :=
    fun f ↦ ⟨fun i ↦ (f i).val.1, fun i ↦ (f i).val.2, fun i ↦ (f i).property⟩
  let P : Finset (GenIntRect n) := (Fintype.piFinset Pi).image toRect
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · calc
      P.card ≤ (Fintype.piFinset Pi).card := Finset.card_image_le
      _ = ∏ i : Fin n, (Pi i).card := Fintype.card_piFinset Pi
      _ ≤ ∏ _i : Fin n, (2 * L + 1) := Finset.prod_le_prod fun i _ ↦ hPi_card i
      _ = (2 * L + 1) ^ n := by simp
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    simp only [Finset.mem_coe, P, Finset.mem_image, Fintype.mem_piFinset] at hQ₁ hQ₂
    obtain ⟨f₁, hf₁, rfl⟩ := hQ₁; obtain ⟨f₂, hf₂, rfl⟩ := hQ₂
    have hex : ∃ i : Fin n, f₁ i ≠ f₂ i := by
      by_contra hall; push Not at hall; exact hne (congr_arg toRect (funext hall))
    obtain ⟨i, hi⟩ := hex
    change Disjoint (toRect f₁).toSet (toRect f₂).toSet
    rw [Set.disjoint_left]
    exact fun x hx₁ hx₂ ↦ Set.disjoint_left.mp (hPi_disj i (hf₁ i) (hf₂ i) hi) (hx₁ i) (hx₂ i)
  · ext x
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨?_, fun hxR ↦ ?_⟩
    · rintro ⟨Q, hQP, hxQ⟩
      simp only [P, Finset.mem_image, Fintype.mem_piFinset] at hQP
      obtain ⟨f, hf, rfl⟩ := hQP
      intro i
      exact Set.mem_Icc.mp (hPi_union i ▸ Set.mem_biUnion (hf i) (hxQ i))
    · have hex : ∀ i : Fin n, ∃ p ∈ Pi i, x i ∈ Set.Icc p.val.1 p.val.2 := by
        intro i
        have hxi : x i ∈ Set.Icc (R.lower i) (R.upper i) := hxR i
        rw [← hPi_union i] at hxi
        obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hxi
        exact ⟨p, hp, hxp⟩
      let f : Fin n → { p : ℤ × ℤ // p.1 ≤ p.2 } := fun i ↦ (hex i).choose
      refine ⟨toRect f, ?_, fun i ↦ (hex i).choose_spec.2⟩
      exact Finset.mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr fun i ↦ (hex i).choose_spec.1, rfl⟩
  · intro Q hQP ℓ
    simp only [P, Finset.mem_image, Fintype.mem_piFinset] at hQP
    obtain ⟨f, hf, rfl⟩ := hQP
    by_cases hall : ∀ i : Fin n,
        Set.Icc (f i).val.1 (f i).val.2 ⊆ Set.Icc ((S ℓ).lower i) ((S ℓ).upper i)
    · exact Or.inl fun x hx i ↦ hall i (hx i)
    · right
      push Not at hall; obtain ⟨i, hi⟩ := hall
      have hdisj_i := (hPi_align i ℓ (f i) (hf i)).resolve_left hi
      rw [Set.disjoint_left]
      exact fun x hxQ hxS ↦ Set.disjoint_left.mp hdisj_i (hxQ i) (hxS i)

/-- Set-difference rectangle division: removing the union of $L$ generalized $n$-dimensional
rectangles $S_0, \dots, S_{L-1}$ from a generalized $n$-dimensional rectangle $R$ leaves a union
of at most $(2L + 1)^n$ pairwise disjoint generalized $n$-dimensional rectangles. -/
theorem exists_partition_sdiff_genIntRect {n : ℕ} (R : GenIntRect n) (L : ℕ)
    (S : Fin L → GenIntRect n) :
    ∃ P : Finset (GenIntRect n),
      P.card ≤ (2 * L + 1) ^ n ∧
      (P : Set (GenIntRect n)).PairwiseDisjoint GenIntRect.toSet ∧
      (⋃ Q ∈ P, Q.toSet) = R.toSet \ ⋃ ℓ : Fin L, (S ℓ).toSet := by
  classical
  obtain ⟨P, hcard, hdisj, hunion, halign⟩ := exists_genIntRect_grid_partition R L S
  let P' : Finset (GenIntRect n) := P.filter (fun Q ↦ ∀ ℓ : Fin L, Disjoint Q.toSet (S ℓ).toSet)
  refine ⟨P', (Finset.card_filter_le P _).trans hcard,
    hdisj.subset fun Q hQ ↦ Finset.mem_of_mem_filter Q hQ, ?_⟩
  ext x
  simp only [Set.mem_iUnion, exists_prop, Set.mem_sdiff, not_exists, P', Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, ⟨hQP, hQdisj⟩, hxQ⟩
    exact ⟨hunion ▸ Set.mem_biUnion hQP hxQ, fun ℓ hxS ↦ Set.disjoint_left.mp (hQdisj ℓ) hxQ hxS⟩
  · rintro ⟨hxR, hxnotS⟩
    rw [← hunion] at hxR
    obtain ⟨Q, hQP, hxQ⟩ := Set.mem_iUnion₂.mp hxR
    exact ⟨Q, ⟨hQP, fun ℓ ↦ (halign Q hQP ℓ).resolve_left fun hsub ↦ hxnotS ℓ (hsub hxQ)⟩, hxQ⟩

/-- Finset-indexed set-difference rectangle division: removing the union of a finite collection
$\mathcal{S}$ of generalized $n$-dimensional rectangles from $R$ leaves a union of at most
$(2|\mathcal{S}| + 1)^n$ pairwise disjoint generalized $n$-dimensional rectangles. -/
theorem exists_partition_sdiff_genIntRect_finset {n : ℕ} (R : GenIntRect n)
    (S : Finset (GenIntRect n)) :
    ∃ P : Finset (GenIntRect n),
      P.card ≤ (2 * S.card + 1) ^ n ∧
      (P : Set (GenIntRect n)).PairwiseDisjoint GenIntRect.toSet ∧
      (⋃ Q ∈ P, Q.toSet) = R.toSet \ ⋃ T ∈ S, T.toSet := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  obtain ⟨P, hcard, hdisj, hunion⟩ :=
    exists_partition_sdiff_genIntRect R S.card (fun ℓ ↦ (e ℓ).val)
  refine ⟨P, hcard, hdisj, hunion.trans ?_⟩
  congr 1; ext x; simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨ℓ, hx⟩ ↦ ⟨(e ℓ).val, (e ℓ).property, hx⟩, fun ⟨T, hTS, hx⟩ ↦ ⟨e.symm ⟨T, hTS⟩, ?_⟩⟩
  simpa only [Equiv.apply_symm_apply] using hx

end GridDivision

section Witnesses

/-- Helper pairing two integers into a vector in $\mathbb{Z}^2$. -/
private def pairVec (a b : ℤ) : Fin 2 → ℤ := fun i ↦ if i.val = 0 then a else b

/-- Non-vacuity witness: the concrete $2$-dimensional integer rectangle $[0, 3] \times [1, 5]$ is
nondegenerate, has exact finset cardinality $20$, and has $4$ distinct canonical corners. -/
lemma exists_nondegen_genIntRect_two_dim :
    ∃ R : GenIntRect 2,
      R.IsNondegen ∧ R.toFinset.card = 20 ∧ Function.Injective R.canonicalCorner := by
  let R : GenIntRect 2 :=
    { lower := pairVec 0 1
      upper := pairVec 3 5
      le := fun ⟨k, hk⟩ ↦ by dsimp only [pairVec]; split_ifs <;> omega }
  have hnd : R.IsNondegen := fun ⟨k, hk⟩ ↦ by dsimp only [R, pairVec]; split_ifs <;> omega
  have hcard : R.toFinset.card = 20 := by
    rw [GenIntRect.card_toFinset]
    decide
  exact ⟨R, hnd, hcard, R.canonicalCorner_injective_of_isNondegen hnd⟩

/-- Sharpness witness for coordinate separation: $[0, 1] \times [0, 2]$ and $[4, 5] \times [0, 2]$
have exact $\ell_\infty$-distance $3$. -/
lemma exists_genIntRect_pair_setLInfDist_three :
    ∃ R Q : GenIntRect 2, setLInfDist R.toSet Q.toSet = 3 := by
  let R : GenIntRect 2 :=
    ⟨pairVec 0 0, pairVec 1 2, fun ⟨k, hk⟩ ↦ by dsimp only [pairVec]; split_ifs <;> omega⟩
  let Q : GenIntRect 2 :=
    ⟨pairVec 4 0, pairVec 5 2, fun ⟨k, hk⟩ ↦ by dsimp only [pairVec]; split_ifs <;> omega⟩
  refine ⟨R, Q, le_antisymm ?_ ?_⟩
  · have hmemR : pairVec 1 0 ∈ R.toSet := fun ⟨k, hk⟩ ↦ by
      dsimp only [R, pairVec]; split_ifs <;> omega
    have hmemQ : pairVec 4 0 ∈ Q.toSet := fun ⟨k, hk⟩ ↦ by
      dsimp only [Q, pairVec]; split_ifs <;> omega
    have hdist : intLInfDist (pairVec 1 0) (pairVec 4 0) = 3 := by
      refine le_antisymm ?_ ?_
      · rw [intLInfDist_le_iff]; intro ⟨k, hk⟩; dsimp only [pairVec]; split_ifs <;> omega
      · simpa [intLInfDist_def, pairVec] using
          natAbs_le_intLInfNorm (pairVec 1 0 - pairVec 4 0) 0
    simpa only [hdist, Nat.cast_ofNat] using setLInfDist_le_of_mem hmemR hmemQ
  · exact GenIntRect.le_setLInfDist_of_coord_sep (d := 3) (0 : Fin 2)
      (Or.inl (by dsimp only [R, Q, pairVec]; omega))

/-- Non-vacuity witness for set-difference rectangle division: removing the interior square
$[1, 3] \times [1, 3]$ from $[0, 4] \times [0, 4]$ yields a partition into at least $2$ and at
most $9$ pairwise disjoint generalized rectangles whose union is the exact difference. -/
lemma exists_nontrivial_partition_sdiff_two_dim :
    ∃ (R S : GenIntRect 2) (P : Finset (GenIntRect 2)),
      2 ≤ P.card ∧ P.card ≤ 9 ∧
      (P : Set (GenIntRect 2)).PairwiseDisjoint GenIntRect.toSet ∧
      (⋃ Q ∈ P, Q.toSet) = R.toSet \ S.toSet := by
  let R : GenIntRect 2 := ⟨fun _ ↦ 0, fun _ ↦ 4, fun _ ↦ by omega⟩
  let S : GenIntRect 2 := ⟨fun _ ↦ 1, fun _ ↦ 3, fun _ ↦ by omega⟩
  obtain ⟨P, hcard, hdisj, hunion⟩ := exists_partition_sdiff_genIntRect R 1 (fun _ ↦ S)
  have hunion' : (⋃ Q ∈ P, Q.toSet) = R.toSet \ S.toSet := by
    simpa only [Set.iUnion_const] using hunion
  have h00 : (fun _ : Fin 2 ↦ (0 : ℤ)) ∈ R.toSet \ S.toSet :=
    ⟨fun _ ↦ by dsimp only [R]; omega, fun h ↦ by have := h 0; dsimp only [S] at this; omega⟩
  have h44 : (fun _ : Fin 2 ↦ (4 : ℤ)) ∈ R.toSet \ S.toSet :=
    ⟨fun _ ↦ by dsimp only [R]; omega, fun h ↦ by have := h 0; dsimp only [S] at this; omega⟩
  rw [← hunion'] at h00 h44
  obtain ⟨Q₁, hQ₁P, h00Q₁⟩ := Set.mem_iUnion₂.mp h00
  obtain ⟨Q₂, hQ₂P, h44Q₂⟩ := Set.mem_iUnion₂.mp h44
  have hne : Q₁ ≠ Q₂ := by
    intro heq; subst heq
    have h22Q₁ : (fun _ : Fin 2 ↦ (2 : ℤ)) ∈ Q₁.toSet := fun i ↦ by
      have h0i := h00Q₁ i; have h4i := h44Q₂ i; dsimp only at h0i h4i ⊢; omega
    have h22diff : (fun _ : Fin 2 ↦ (2 : ℤ)) ∈ R.toSet \ S.toSet :=
      hunion' ▸ Set.mem_biUnion hQ₁P h22Q₁
    exact h22diff.2 fun _ ↦ by dsimp only [S]; omega
  exact ⟨R, S, P, Finset.one_lt_card.mpr ⟨Q₁, hQ₁P, Q₂, hQ₂P, hne⟩,
    by simpa using hcard, hdisj, hunion'⟩

end Witnesses

end Combinatorics.Grid
