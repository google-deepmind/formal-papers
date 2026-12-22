module

public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.RationalQuintuple
public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.RegularQuadruple

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Commutative-Ring Regularity, Nonzero Tuples, and Dujella's Quadruple Gap Bound

This module extends Diophantine sets and $m$-tuples in three directions:
1. **Nonzero Diophantine sets and $m$-tuples over commutative semirings**: for a commutative
   semiring $R$ and $q \in R$, `PaperLib.Finset.IsNonzeroDiophantineSet S q` requires $x \ne 0$ for
   all $x \in S$ and `IsSquare (x * y + q)` for distinct $x, y \in S$, with
   `PaperLib.Finset.IsNonzeroDiophantineTuple S q m` adding $|S| = m$. We prove heredity,
   small-tuple criteria ($0 \le m \le 4$), bridges to `PaperLib.Finset.IsRatDiophantineSet` /
   `PaperLib.Finset.IsRatDiophantineTuple` and `PaperLib.Finset.IsDiophantineSet` /
   `PaperLib.Finset.IsDiophantineTuple` via `Nat.cast : ℕ → ℚ`, Gibbs's positive rational sextuple
   $\{11/192, 35/192, 155/27, 512/27, 1235/48, 180873/16\}$, and the signed rational triple
   $\{1, 312/529, -152880/165649\}$ separating `PaperLib.Finset.IsNonzeroDiophantineTuple` from
   `PaperLib.Finset.IsRatDiophantineTuple`.
2. **Commutative-ring regularity polynomials $r_3$ and $r_4$**: over a commutative ring $R$, we
   study `PaperLib.diophantineRegTriplePoly` and `PaperLib.diophantineRegQuadPoly`, prove $S_3$ and
   $S_4$ invariance, agreement over `ℤ` with `PaperLib.Int.diophantineRegPoly`, and specialization
   at $d = 0$, and deduce square-forcing identities over fields of characteristic different from
   $2$.
3. **Dujella's gap bound for classical integer $D(1)$-quadruples**: for any classical integer
   $D(1)$-quadruple $\{x_1, a, b, c\}$ ordered $x_1 < a < b < c$ with $ab + 1 = r^2$, we prove
   $a + b + 2r < c$ (excluding Euler-regular top triples), deduce $c = d_+(a, b, d)$ for some
   $0 < d < c$ with $\{a, b, d\}$ a classical $D(1)$-triple, and conclude $a + b + 1 + 4ab < c$
   and $4ab < c$.

## Main declarations

- `PaperLib.Finset.IsNonzeroDiophantineSet`, `PaperLib.Finset.IsNonzeroDiophantineTuple`,
  `PaperLib.Finset.isRatDiophantineSet_iff_pos_and_isNonzeroDiophantineSet`,
  `PaperLib.Finset.isRatDiophantineTuple_iff_pos_and_isNonzeroDiophantineTuple`,
  `PaperLib.Finset.isNonzeroDiophantineSet_image_natCast_rat_iff`,
  `PaperLib.Finset.isNonzeroDiophantineTuple_image_natCast_rat_iff`,
  `PaperLib.Finset.isRatDiophantineTuple_gibbs`, `PaperLib.Finset.isNonzeroDiophantineTuple_gibbs`,
  `PaperLib.Finset.isNonzeroDiophantineTuple_rat_neg_triple`,
  `PaperLib.Finset.not_isRatDiophantineTuple_rat_neg_triple`.
- `PaperLib.diophantineRegTriplePoly`, `PaperLib.diophantineRegTriplePoly_perm`,
  `PaperLib.diophantineRegQuadPoly`, `PaperLib.diophantineRegQuadPoly_one`,
  `PaperLib.diophantineRegQuadPoly_zero_fourth`, `PaperLib.int_diophantineRegQuadPoly_eq`,
  `PaperLib.diophantineRegQuadPoly_perm`, `PaperLib.eq_sq_of_diophantineRegTriplePoly_eq_zero`,
  `PaperLib.isSquare_of_diophantineRegTriplePoly_eq_zero`,
  `PaperLib.isSquare_of_diophantineRegQuadPoly_one_eq_zero`,
  `PaperLib.isSquare_of_diophantineRegQuadPoly_one_eq_zero_of_isSquare`.
- `PaperLib.Nat.add_four_mul_lt_diophantineDPlus`,
  `PaperLib.Finset.euler_lt_of_isDiophantineTuple_one_four`,
  `PaperLib.Finset.not_isEulerRegularTriple_of_isDiophantineTuple_one_four`,
  `PaperLib.Finset.exists_downward_dplus_of_isDiophantineTuple_one_four`,
  `PaperLib.Finset.add_one_add_four_mul_lt_of_isDiophantineTuple_one_four`,
  `PaperLib.Finset.four_mul_lt_of_isDiophantineTuple_one_four`.

## References

* Andrej Dujella, Matija Kazalicki, Vinko Petričević, *Seven squares from three numbers*,
  arXiv:2604.08729 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Finset

/-! ### Nonzero Diophantine sets and $m$-tuples over commutative semirings -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- A finite subset $S \subseteq R$ of a commutative semiring $R$ is a nonzero Diophantine set with
shift $q \in R$ if every element of $S$ is nonzero and $xy + q$ is a square in $R$ for all distinct
$x, y \in S$. -/
@[expose]
def IsNonzeroDiophantineSet (S : Finset R) (q : R) : Prop :=
  (∀ x ∈ S, x ≠ 0) ∧ (S : Set R).Pairwise fun x y ↦ IsSquare (x * y + q)

/-- Defining formula for `PaperLib.Finset.IsNonzeroDiophantineSet`. -/
theorem isNonzeroDiophantineSet_def (S : Finset R) (q : R) :
    IsNonzeroDiophantineSet S q =
      ((∀ x ∈ S, x ≠ 0) ∧ (S : Set R).Pairwise fun x y ↦ IsSquare (x * y + q)) := rfl

/-- Unfolding characterization of `PaperLib.Finset.IsNonzeroDiophantineSet`. -/
@[grind =]
theorem isNonzeroDiophantineSet_iff {S : Finset R} {q : R} :
    IsNonzeroDiophantineSet S q ↔
      (∀ x ∈ S, x ≠ 0) ∧ (S : Set R).Pairwise fun x y ↦ IsSquare (x * y + q) := Iff.rfl

/-- Every element of a nonzero Diophantine set is nonzero. -/
theorem IsNonzeroDiophantineSet.ne_zero {S : Finset R} {q : R}
    (h : IsNonzeroDiophantineSet S q) {x : R} (hx : x ∈ S) : x ≠ 0 := h.1 x hx

/-- Zero never belongs to a nonzero Diophantine set. -/
theorem IsNonzeroDiophantineSet.zero_notMem {S : Finset R} {q : R}
    (h : IsNonzeroDiophantineSet S q) : (0 : R) ∉ S := fun h0 ↦ h.ne_zero h0 rfl

/-- Pairwise squareness condition extracted from `PaperLib.Finset.IsNonzeroDiophantineSet`. -/
theorem IsNonzeroDiophantineSet.pairwise {S : Finset R} {q : R} (h : IsNonzeroDiophantineSet S q) :
    (S : Set R).Pairwise fun x y ↦ IsSquare (x * y + q) := h.2

/-- Distinct elements $x, y$ of a nonzero Diophantine set satisfy `IsSquare (x * y + q)`. -/
theorem IsNonzeroDiophantineSet.isSquare_of_ne {S : Finset R} {q : R}
    (h : IsNonzeroDiophantineSet S q) {x y : R} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    IsSquare (x * y + q) := h.2 hx hy hxy

/-- A finite subset $S \subseteq R$ of a commutative semiring $R$ is a nonzero Diophantine
$m$-tuple with shift $q \in R$ if $S$ is a nonzero Diophantine set with shift $q$ and $|S| = m$. -/
@[expose]
def IsNonzeroDiophantineTuple (S : Finset R) (q : R) (m : ℕ) : Prop :=
  IsNonzeroDiophantineSet S q ∧ S.card = m

/-- Defining formula for `PaperLib.Finset.IsNonzeroDiophantineTuple`. -/
theorem isNonzeroDiophantineTuple_def (S : Finset R) (q : R) (m : ℕ) :
    IsNonzeroDiophantineTuple S q m = (IsNonzeroDiophantineSet S q ∧ S.card = m) := rfl

/-- Unfolding characterization of `PaperLib.Finset.IsNonzeroDiophantineTuple`. -/
@[grind =]
theorem isNonzeroDiophantineTuple_iff {S : Finset R} {q : R} {m : ℕ} :
    IsNonzeroDiophantineTuple S q m ↔ IsNonzeroDiophantineSet S q ∧ S.card = m := Iff.rfl

/-- Underlying `PaperLib.Finset.IsNonzeroDiophantineSet` of a nonzero Diophantine $m$-tuple. -/
theorem IsNonzeroDiophantineTuple.isNonzeroDiophantineSet {S : Finset R} {q : R} {m : ℕ}
    (h : IsNonzeroDiophantineTuple S q m) : IsNonzeroDiophantineSet S q := h.1

/-- Cardinality equality `S.card = m` of a nonzero Diophantine $m$-tuple. -/
theorem IsNonzeroDiophantineTuple.card_eq {S : Finset R} {q : R} {m : ℕ}
    (h : IsNonzeroDiophantineTuple S q m) : S.card = m := h.2

/-- Every element of a nonzero Diophantine $m$-tuple is nonzero. -/
theorem IsNonzeroDiophantineTuple.ne_zero {S : Finset R} {q : R} {m : ℕ}
    (h : IsNonzeroDiophantineTuple S q m) {x : R} (hx : x ∈ S) : x ≠ 0 :=
  h.isNonzeroDiophantineSet.ne_zero hx

/-- Zero never belongs to a nonzero Diophantine $m$-tuple. -/
theorem IsNonzeroDiophantineTuple.zero_notMem {S : Finset R} {q : R} {m : ℕ}
    (h : IsNonzeroDiophantineTuple S q m) : (0 : R) ∉ S := h.isNonzeroDiophantineSet.zero_notMem

/-- Distinct elements $x, y$ of a nonzero Diophantine $m$-tuple satisfy `IsSquare (x * y + q)`. -/
theorem IsNonzeroDiophantineTuple.isSquare_of_ne {S : Finset R} {q : R} {m : ℕ}
    (h : IsNonzeroDiophantineTuple S q m) {x y : R} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    IsSquare (x * y + q) := h.isNonzeroDiophantineSet.isSquare_of_ne hx hy hxy

/-- The empty set is vacuously a nonzero Diophantine set for every shift $q \in R$. -/
@[simp]
theorem isNonzeroDiophantineSet_empty (q : R) : IsNonzeroDiophantineSet (∅ : Finset R) q := by
  simp [isNonzeroDiophantineSet_def]

/-- A singleton $\{x\}$ is a nonzero Diophantine set if and only if $x \ne 0$. -/
@[simp, grind =]
theorem isNonzeroDiophantineSet_singleton {x q : R} :
    IsNonzeroDiophantineSet ({x} : Finset R) q ↔ x ≠ 0 := by simp [isNonzeroDiophantineSet_def]

/-- Downward closure of `PaperLib.Finset.IsNonzeroDiophantineSet` under subset inclusion. -/
theorem IsNonzeroDiophantineSet.mono {S T : Finset R} {q : R} (hST : S ⊆ T)
    (hT : IsNonzeroDiophantineSet T q) : IsNonzeroDiophantineSet S q :=
  ⟨fun x hx ↦ hT.1 x (hST hx), hT.pairwise.mono (Finset.coe_subset.mpr hST)⟩

/-- Removing an element preserves `PaperLib.Finset.IsNonzeroDiophantineSet`. -/
theorem IsNonzeroDiophantineSet.erase [DecidableEq R] {S : Finset R} {q : R}
    (hS : IsNonzeroDiophantineSet S q) (x : R) : IsNonzeroDiophantineSet (S.erase x) q :=
  hS.mono (Finset.erase_subset x S)

/-- Adjoining a fresh element $x \notin S$ preserves `PaperLib.Finset.IsNonzeroDiophantineSet` if
and only if $x \ne 0$, $S$ is a nonzero Diophantine set, and $xy + q$ is a square for every
$y \in S$. -/
theorem isNonzeroDiophantineSet_insert [DecidableEq R] {x : R} {S : Finset R} {q : R}
    (hx : x ∉ S) : IsNonzeroDiophantineSet (insert x S) q ↔
      x ≠ 0 ∧ IsNonzeroDiophantineSet S q ∧ ∀ y ∈ S, IsSquare (x * y + q) := by
  rw [isNonzeroDiophantineSet_def, isNonzeroDiophantineSet_def, Finset.forall_mem_insert,
    Finset.coe_insert, Set.pairwise_insert]
  simp only [Finset.mem_coe]
  refine ⟨fun ⟨⟨hx_ne, hne⟩, hpair, hins⟩ ↦
    ⟨hx_ne, ⟨hne, hpair⟩, fun y hy ↦ (hins y hy (fun h ↦ hx (h ▸ hy))).1⟩, ?_⟩
  rintro ⟨hx_ne, ⟨hne, hpair⟩, hins⟩
  exact ⟨⟨hx_ne, hne⟩, hpair, fun y hy _ ↦ ⟨hins y hy, by rw [mul_comm]; exact hins y hy⟩⟩

/-- For $x \ne y$, $\{x, y\}$ is a nonzero Diophantine set if and only if $x \ne 0$, $y \ne 0$,
and $xy + q$ is a square in $R$. -/
theorem isNonzeroDiophantineSet_pair [DecidableEq R] {x y q : R} (hxy : x ≠ y) :
    IsNonzeroDiophantineSet ({x, y} : Finset R) q ↔ x ≠ 0 ∧ y ≠ 0 ∧ IsSquare (x * y + q) := by
  have hx : x ∉ ({y} : Finset R) := by simpa using hxy
  rw [isNonzeroDiophantineSet_insert hx, isNonzeroDiophantineSet_singleton]; simp

/-- Every subset $T \subseteq S$ of a nonzero Diophantine set is a nonzero Diophantine
$|T|$-tuple. -/
theorem IsNonzeroDiophantineSet.isNonzeroDiophantineTuple_card {S T : Finset R} {q : R}
    (hS : IsNonzeroDiophantineSet S q) (hTS : T ⊆ S) :
    IsNonzeroDiophantineTuple T q T.card := ⟨hS.mono hTS, rfl⟩

/-- Every subset $T \subseteq S$ of a nonzero Diophantine $m$-tuple is a nonzero Diophantine
$|T|$-tuple. -/
theorem IsNonzeroDiophantineTuple.mono_card {S T : Finset R} {q : R} {m : ℕ}
    (hS : IsNonzeroDiophantineTuple S q m) (hTS : T ⊆ S) :
    IsNonzeroDiophantineTuple T q T.card :=
  hS.isNonzeroDiophantineSet.isNonzeroDiophantineTuple_card hTS

/-- The empty set is a nonzero Diophantine $m$-tuple if and only if $m = 0$. -/
@[simp]
theorem isNonzeroDiophantineTuple_empty {q : R} {m : ℕ} :
    IsNonzeroDiophantineTuple (∅ : Finset R) q m ↔ m = 0 := by
  simp [isNonzeroDiophantineTuple_def, eq_comm]

/-- A finite set $S$ is a nonzero Diophantine $0$-tuple if and only if $S = \emptyset$. -/
@[simp]
theorem isNonzeroDiophantineTuple_zero_right {S : Finset R} {q : R} :
    IsNonzeroDiophantineTuple S q 0 ↔ S = ∅ :=
  ⟨fun h ↦ Finset.card_eq_zero.mp h.card_eq, fun h ↦ h ▸ ⟨isNonzeroDiophantineSet_empty q, rfl⟩⟩

/-- When $|S| \le m$, adjoining $x$ yields a nonzero Diophantine $(m + 1)$-tuple if and only if
$x \notin S$, $x \ne 0$, $S$ is a nonzero Diophantine $m$-tuple, and $xy + q$ is a square for all
$y \in S$. -/
theorem isNonzeroDiophantineTuple_insert_succ_iff [DecidableEq R] {x : R} {S : Finset R} {q : R}
    {m : ℕ} (hcard : S.card ≤ m) : IsNonzeroDiophantineTuple (insert x S) q (m + 1) ↔
      x ∉ S ∧ x ≠ 0 ∧ IsNonzeroDiophantineTuple S q m ∧ ∀ y ∈ S, IsSquare (x * y + q) := by
  by_cases hx : x ∈ S
  · simp only [Finset.insert_eq_of_mem hx, isNonzeroDiophantineTuple_def, hx, not_true_eq_false,
      false_and, iff_false]
    rintro ⟨_, h⟩; omega
  · rw [isNonzeroDiophantineTuple_def, isNonzeroDiophantineTuple_def,
      isNonzeroDiophantineSet_insert hx, Finset.card_insert_of_notMem hx, Nat.add_right_cancel_iff]
    tauto

/-- A singleton $\{x\}$ is a nonzero Diophantine $1$-tuple if and only if $x \ne 0$. -/
theorem isNonzeroDiophantineTuple_singleton_iff {x q : R} :
    IsNonzeroDiophantineTuple ({x} : Finset R) q 1 ↔ x ≠ 0 := by
  simp [isNonzeroDiophantineTuple_def]

/-- Characterization of nonzero Diophantine pairs $\{x, y\}$ of cardinality $2$. -/
theorem isNonzeroDiophantineTuple_pair_iff [DecidableEq R] {x y q : R} :
    IsNonzeroDiophantineTuple ({x, y} : Finset R) q 2 ↔
      x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ IsSquare (x * y + q) := by
  rw [isNonzeroDiophantineTuple_insert_succ_iff (by simp : ({y} : Finset R).card ≤ 1),
    isNonzeroDiophantineTuple_singleton_iff]
  simp only [Finset.mem_singleton, forall_eq]; tauto

/-- Characterization of nonzero Diophantine triples $\{x, y, z\}$ of cardinality $3$. -/
theorem isNonzeroDiophantineTuple_triple_iff [DecidableEq R] {x y z q : R} :
    IsNonzeroDiophantineTuple ({x, y, z} : Finset R) q 3 ↔
      x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        IsSquare (x * y + q) ∧ IsSquare (x * z + q) ∧ IsSquare (y * z + q) := by
  have hle : ({y, z} : Finset R).card ≤ 2 := (Finset.card_insert_le y {z}).trans (by simp)
  rw [isNonzeroDiophantineTuple_insert_succ_iff hle, isNonzeroDiophantineTuple_pair_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, forall_eq_or_imp, forall_eq]; tauto

/-- Characterization of nonzero Diophantine quadruples $\{a, b, c, d\}$ of cardinality $4$. -/
theorem isNonzeroDiophantineTuple_quadruple_iff [DecidableEq R] {a b c d q : R} :
    IsNonzeroDiophantineTuple ({a, b, c, d} : Finset R) q 4 ↔
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        IsSquare (a * b + q) ∧ IsSquare (a * c + q) ∧ IsSquare (a * d + q) ∧
        IsSquare (b * c + q) ∧ IsSquare (b * d + q) ∧ IsSquare (c * d + q) := by
  have hle : ({b, c, d} : Finset R).card ≤ 3 :=
    (Finset.card_insert_le b {c, d}).trans
      (Nat.add_le_add_right ((Finset.card_insert_le c {d}).trans (by simp)) 1)
  rw [isNonzeroDiophantineTuple_insert_succ_iff hle, isNonzeroDiophantineTuple_triple_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, forall_eq_or_imp, forall_eq]; tauto

end CommSemiring

/-! ### Positivity bridges on `Finset ℚ`, `ℕ ↪ ℚ` compatibility, and rational benchmarks -/

/-- A finite subset $S \subseteq \mathbb{Q}$ is a positive rational Diophantine set if and only if
every element of $S$ is strictly positive and $S$ is a nonzero Diophantine set over $\mathbb{Q}$. -/
theorem isRatDiophantineSet_iff_pos_and_isNonzeroDiophantineSet {S : Finset ℚ} {q : ℚ} :
    IsRatDiophantineSet S q ↔ (∀ x ∈ S, 0 < x) ∧ IsNonzeroDiophantineSet S q := by
  rw [isRatDiophantineSet_iff, isNonzeroDiophantineSet_iff]
  exact ⟨fun ⟨hpos, hpair⟩ ↦ ⟨hpos, fun x hx ↦ (hpos x hx).ne', hpair⟩,
    fun ⟨hpos, _, hpair⟩ ↦ ⟨hpos, hpair⟩⟩

/-- A finite subset $S \subseteq \mathbb{Q}$ is a positive rational Diophantine $m$-tuple if and
only if every element of $S$ is strictly positive and $S$ is a nonzero Diophantine $m$-tuple. -/
theorem isRatDiophantineTuple_iff_pos_and_isNonzeroDiophantineTuple {S : Finset ℚ} {q : ℚ}
    {m : ℕ} : IsRatDiophantineTuple S q m ↔
      (∀ x ∈ S, 0 < x) ∧ IsNonzeroDiophantineTuple S q m := by
  rw [isRatDiophantineTuple_iff, isNonzeroDiophantineTuple_iff,
    isRatDiophantineSet_iff_pos_and_isNonzeroDiophantineSet, and_assoc]

/-- Every positive rational Diophantine set is a nonzero Diophantine set over $\mathbb{Q}$. -/
theorem IsRatDiophantineSet.isNonzeroDiophantineSet {S : Finset ℚ} {q : ℚ}
    (h : IsRatDiophantineSet S q) : IsNonzeroDiophantineSet S q :=
  (isRatDiophantineSet_iff_pos_and_isNonzeroDiophantineSet.mp h).2

/-- Every positive rational Diophantine $m$-tuple is a nonzero Diophantine $m$-tuple over
$\mathbb{Q}$. -/
theorem IsRatDiophantineTuple.isNonzeroDiophantineTuple {S : Finset ℚ} {q : ℚ} {m : ℕ}
    (h : IsRatDiophantineTuple S q m) : IsNonzeroDiophantineTuple S q m :=
  (isRatDiophantineTuple_iff_pos_and_isNonzeroDiophantineTuple.mp h).2

/-- Exact embedding equivalence between integer $D(n)$-sets (`Finset ℕ`) and nonzero Diophantine
sets over $\mathbb{Q}$ with shift $(n : \mathbb{Q})$ under `Nat.cast : ℕ → ℚ`. -/
theorem isNonzeroDiophantineSet_image_natCast_rat_iff {S : Finset ℕ} {n : ℤ} :
    IsNonzeroDiophantineSet (S.image (Nat.cast : ℕ → ℚ)) (n : ℚ) ↔ IsDiophantineSet S n := by
  rw [← isRatDiophantineSet_image_natCast_iff,
    isRatDiophantineSet_iff_pos_and_isNonzeroDiophantineSet]
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, h⟩, And.right⟩
  rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
  exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp (h.ne_zero hx)))

/-- Casting an integer $D(n)$-set to `Finset ℚ` yields a nonzero Diophantine set with shift
$(n : \mathbb{Q})$. -/
theorem IsDiophantineSet.isNonzeroDiophantineSet_image_natCast_rat {S : Finset ℕ} {n : ℤ}
    (hS : IsDiophantineSet S n) :
    IsNonzeroDiophantineSet (S.image (Nat.cast : ℕ → ℚ)) (n : ℚ) :=
  isNonzeroDiophantineSet_image_natCast_rat_iff.mpr hS

/-- Exact embedding equivalence between integer $D(n)$-$m$-tuples (`Finset ℕ`) and nonzero
Diophantine $m$-tuples over $\mathbb{Q}$ with shift $(n : \mathbb{Q})$ under `Nat.cast : ℕ → ℚ`. -/
theorem isNonzeroDiophantineTuple_image_natCast_rat_iff {S : Finset ℕ} {n : ℤ} {m : ℕ} :
    IsNonzeroDiophantineTuple (S.image (Nat.cast : ℕ → ℚ)) (n : ℚ) m ↔
      IsDiophantineTuple S n m := by
  rw [isNonzeroDiophantineTuple_iff, isDiophantineTuple_iff,
    isNonzeroDiophantineSet_image_natCast_rat_iff,
    Finset.card_image_of_injective S Nat.cast_injective]

/-- Casting an integer $D(n)$-$m$-tuple to `Finset ℚ` yields a nonzero Diophantine $m$-tuple with
shift $(n : \mathbb{Q})$. -/
theorem IsDiophantineTuple.isNonzeroDiophantineTuple_image_natCast_rat {S : Finset ℕ} {n : ℤ}
    {m : ℕ} (hS : IsDiophantineTuple S n m) :
    IsNonzeroDiophantineTuple (S.image (Nat.cast : ℕ → ℚ)) (n : ℚ) m :=
  isNonzeroDiophantineTuple_image_natCast_rat_iff.mpr hS

/-- Gibbs's classical positive rational Diophantine sextuple
$\{11/192, 35/192, 155/27, 512/27, 1235/48, 180873/16\}$. -/
theorem isRatDiophantineTuple_gibbs :
    IsRatDiophantineTuple
      ({11 / 192, 35 / 192, 155 / 27, 512 / 27, 1235 / 48, 180873 / 16} : Finset ℚ) 1 6 := by
  have h4 : IsRatDiophantineTuple
      ({155 / 27, 512 / 27, 1235 / 48, 180873 / 16} : Finset ℚ) 1 4 := by
    rw [isRatDiophantineTuple_quadruple_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num,
      ⟨283 / 27, by norm_num⟩, ⟨439 / 36, by norm_num⟩, ⟨1019 / 4, by norm_num⟩,
      ⟨199 / 9, by norm_num⟩, ⟨463, by norm_num⟩, ⟨8629 / 16, by norm_num⟩⟩
  have h5 : IsRatDiophantineTuple
      ({35 / 192, 155 / 27, 512 / 27, 1235 / 48, 180873 / 16} : Finset ℚ) 1 5 := by
    rw [isRatDiophantineTuple_insert_succ_iff h4.card_eq.le]
    refine ⟨by norm_num, by norm_num, h4, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨⟨103 / 72, by norm_num⟩, ⟨19 / 9, by norm_num⟩,
      ⟨229 / 96, by norm_num⟩, ⟨1453 / 32, by norm_num⟩⟩
  rw [isRatDiophantineTuple_insert_succ_iff h5.card_eq.le]
  refine ⟨by norm_num, by norm_num, h5, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨⟨193 / 192, by norm_num⟩, ⟨83 / 72, by norm_num⟩, ⟨13 / 9, by norm_num⟩,
    ⟨151 / 96, by norm_num⟩, ⟨815 / 32, by norm_num⟩⟩

/-- Gibbs's classical rational Diophantine sextuple is a nonzero Diophantine $6$-tuple over
$\mathbb{Q}$ with shift $1$. -/
theorem isNonzeroDiophantineTuple_gibbs :
    IsNonzeroDiophantineTuple
      ({11 / 192, 35 / 192, 155 / 27, 512 / 27, 1235 / 48, 180873 / 16} : Finset ℚ) 1 6 :=
  isRatDiophantineTuple_gibbs.isNonzeroDiophantineTuple

/-- Signed rational classical Diophantine triple $\{1, 312/529, -152880/165649\}$, satisfying
$1 \cdot (312/529) + 1 = (29/23)^2$, $1 \cdot (-152880/165649) + 1 = (113/407)^2$, and
$(312/529)(-152880/165649) + 1 = (6319/9361)^2$. -/
theorem isNonzeroDiophantineTuple_rat_neg_triple :
    IsNonzeroDiophantineTuple ({1, 312 / 529, -152880 / 165649} : Finset ℚ) 1 3 := by
  rw [isNonzeroDiophantineTuple_triple_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨29 / 23, by norm_num⟩, ⟨113 / 407, by norm_num⟩, ⟨6319 / 9361, by norm_num⟩⟩

/-- Negative benchmark separating `PaperLib.Finset.IsNonzeroDiophantineTuple` from
`PaperLib.Finset.IsRatDiophantineTuple`: $\{1, 312/529, -152880/165649\}$ is not a positive rational
Diophantine triple. -/
theorem not_isRatDiophantineTuple_rat_neg_triple :
    ¬ IsRatDiophantineTuple ({1, 312 / 529, -152880 / 165649} : Finset ℚ) 1 3 := by
  intro h; have hpos : (0 : ℚ) < -152880 / 165649 := h.pos (by simp); norm_num at hpos

end PaperLib.Finset

/-! ### Commutative-ring regularity polynomials $r_3$ and $r_4$ -/

namespace PaperLib

section CommRing

variable {R : Type*} [CommRing R]

/-- The triple Diophantine regularity polynomial $r_3(q; a, b, c) = (a + b - c)^2 - 4(ab + q)$
over a commutative ring $R$. -/
@[expose]
def diophantineRegTriplePoly (q a b c : R) : R := (a + b - c) ^ 2 - 4 * (a * b + q)

/-- Defining formula for `PaperLib.diophantineRegTriplePoly`. -/
theorem diophantineRegTriplePoly_def (q a b c : R) :
    diophantineRegTriplePoly q a b c = (a + b - c) ^ 2 - 4 * (a * b + q) := rfl

/-- Symmetric expanded form $a^2 + b^2 + c^2 - 2(ab + ac + bc) - 4q$ of
`PaperLib.diophantineRegTriplePoly`. -/
theorem diophantineRegTriplePoly_eq_expanded (q a b c : R) :
    diophantineRegTriplePoly q a b c =
      a ^ 2 + b ^ 2 + c ^ 2 - 2 * (a * b + a * c + b * c) - 4 * q := by
  rw [diophantineRegTriplePoly_def]; ring

/-- Full $S_3$ permutation invariance of `PaperLib.diophantineRegTriplePoly`. -/
theorem diophantineRegTriplePoly_perm (q : R) (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → R) :
    diophantineRegTriplePoly q (v (σ 0)) (v (σ 1)) (v (σ 2)) =
      diophantineRegTriplePoly q (v 0) (v 1) (v 2) := by
  have hEq (u : Fin 3 → R) : diophantineRegTriplePoly q (u 0) (u 1) (u 2) =
      2 * ∑ i : Fin 3, u i ^ 2 - (∑ i : Fin 3, u i) ^ 2 - 4 * q := by
    simp only [Fin.sum_univ_three, diophantineRegTriplePoly]; ring
  refine (hEq (v ∘ σ)).trans ((?_ : _ = _).trans (hEq v).symm)
  simp only [Function.comp_apply, Equiv.sum_comp σ (fun i ↦ v i ^ 2), Equiv.sum_comp σ v]

/-- Invariance of `PaperLib.diophantineRegTriplePoly` under swapping the first and second
variables. -/
theorem diophantineRegTriplePoly_swap_ab (q a b c : R) :
    diophantineRegTriplePoly q b a c = diophantineRegTriplePoly q a b c := by
  simp only [diophantineRegTriplePoly]; ring

/-- Invariance of `PaperLib.diophantineRegTriplePoly` under swapping the first and third
variables. -/
theorem diophantineRegTriplePoly_swap_ac (q a b c : R) :
    diophantineRegTriplePoly q c b a = diophantineRegTriplePoly q a b c := by
  simp only [diophantineRegTriplePoly]; ring

/-- Invariance of `PaperLib.diophantineRegTriplePoly` under swapping the second and third
variables. -/
theorem diophantineRegTriplePoly_swap_bc (q a b c : R) :
    diophantineRegTriplePoly q a c b = diophantineRegTriplePoly q a b c := by
  simp only [diophantineRegTriplePoly]; ring

/-- The quadruple Diophantine regularity polynomial
$r_4(q; a, b, c, d) = q^2 (a + b - c - d)^2 - 4q(ab + q)(cd + q)$ over a commutative ring $R$. -/
@[expose]
def diophantineRegQuadPoly (q a b c d : R) : R :=
  q ^ 2 * (a + b - c - d) ^ 2 - 4 * q * (a * b + q) * (c * d + q)

/-- Defining formula for `PaperLib.diophantineRegQuadPoly`. -/
theorem diophantineRegQuadPoly_def (q a b c d : R) :
    diophantineRegQuadPoly q a b c d =
      q ^ 2 * (a + b - c - d) ^ 2 - 4 * q * (a * b + q) * (c * d + q) := rfl

/-- Symmetric expanded form
$q^2\bigl(a^2 + b^2 + c^2 + d^2 - 2(ab + ac + ad + bc + bd + cd)\bigr) - 4qabcd - 4q^3$ of
`PaperLib.diophantineRegQuadPoly`. -/
theorem diophantineRegQuadPoly_eq_expanded (q a b c d : R) :
    diophantineRegQuadPoly q a b c d =
      q ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 -
        2 * (a * b + a * c + a * d + b * c + b * d + c * d)) -
        4 * q * a * b * c * d - 4 * q ^ 3 := by
  rw [diophantineRegQuadPoly_def]; ring

/-- At shift $q = 0$, `PaperLib.diophantineRegQuadPoly` vanishes identically. -/
theorem diophantineRegQuadPoly_zero_left (a b c d : R) :
    diophantineRegQuadPoly 0 a b c d = 0 := by simp [diophantineRegQuadPoly]

/-- At shift $q = 1$, `PaperLib.diophantineRegQuadPoly` simplifies to
$(a + b - c - d)^2 - 4(ab + 1)(cd + 1)$. -/
@[simp, grind =]
theorem diophantineRegQuadPoly_one (a b c d : R) :
    diophantineRegQuadPoly 1 a b c d = (a + b - c - d) ^ 2 - 4 * (a * b + 1) * (c * d + 1) := by
  rw [diophantineRegQuadPoly_def]; ring

/-- Setting the fourth variable to $0$ factors `PaperLib.diophantineRegQuadPoly` as
$q^2 r_3(q; a, b, c)$. -/
@[simp, grind =]
theorem diophantineRegQuadPoly_zero_fourth (q a b c : R) :
    diophantineRegQuadPoly q a b c 0 = q ^ 2 * diophantineRegTriplePoly q a b c := by
  rw [diophantineRegQuadPoly_def, diophantineRegTriplePoly_def]; ring

/-- Full $S_4$ permutation invariance of `PaperLib.diophantineRegQuadPoly`. -/
theorem diophantineRegQuadPoly_perm (q : R) (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → R) :
    diophantineRegQuadPoly q (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) =
      diophantineRegQuadPoly q (v 0) (v 1) (v 2) (v 3) := by
  have hEq (u : Fin 4 → R) : diophantineRegQuadPoly q (u 0) (u 1) (u 2) (u 3) =
      q ^ 2 * (2 * ∑ i : Fin 4, u i ^ 2 - (∑ i : Fin 4, u i) ^ 2) -
        4 * q * (∏ i : Fin 4, u i) - 4 * q ^ 3 := by
    simp only [Fin.sum_univ_four, Fin.prod_univ_four, diophantineRegQuadPoly]; ring
  refine (hEq (v ∘ σ)).trans ((?_ : _ = _).trans (hEq v).symm)
  simp only [Function.comp_apply, Equiv.sum_comp σ (fun i ↦ v i ^ 2), Equiv.sum_comp σ v,
    Equiv.prod_comp σ v]

/-- Invariance of `PaperLib.diophantineRegQuadPoly` under swapping the first and second
variables. -/
theorem diophantineRegQuadPoly_swap_ab (q a b c d : R) :
    diophantineRegQuadPoly q b a c d = diophantineRegQuadPoly q a b c d := by
  simp only [diophantineRegQuadPoly]; ring

/-- Invariance of `PaperLib.diophantineRegQuadPoly` under swapping the first and third
variables. -/
theorem diophantineRegQuadPoly_swap_ac (q a b c d : R) :
    diophantineRegQuadPoly q c b a d = diophantineRegQuadPoly q a b c d := by
  simp only [diophantineRegQuadPoly]; ring

/-- Invariance of `PaperLib.diophantineRegQuadPoly` under swapping the first and fourth
variables. -/
theorem diophantineRegQuadPoly_swap_ad (q a b c d : R) :
    diophantineRegQuadPoly q d b c a = diophantineRegQuadPoly q a b c d := by
  simp only [diophantineRegQuadPoly]; ring

/-- Invariance of `PaperLib.diophantineRegQuadPoly` under swapping the second and third
variables. -/
theorem diophantineRegQuadPoly_swap_bc (q a b c d : R) :
    diophantineRegQuadPoly q a c b d = diophantineRegQuadPoly q a b c d := by
  simp only [diophantineRegQuadPoly]; ring

/-- Invariance of `PaperLib.diophantineRegQuadPoly` under swapping the second and fourth
variables. -/
theorem diophantineRegQuadPoly_swap_bd (q a b c d : R) :
    diophantineRegQuadPoly q a d c b = diophantineRegQuadPoly q a b c d := by
  simp only [diophantineRegQuadPoly]; ring

/-- Invariance of `PaperLib.diophantineRegQuadPoly` under swapping the third and fourth
variables. -/
theorem diophantineRegQuadPoly_swap_cd (q a b c d : R) :
    diophantineRegQuadPoly q a b d c = diophantineRegQuadPoly q a b c d := by
  simp only [diophantineRegQuadPoly]; ring

end CommRing

/-- Over $\mathbb{Z}$, `PaperLib.diophantineRegQuadPoly` agrees identically with
`PaperLib.Int.diophantineRegPoly`. -/
theorem int_diophantineRegQuadPoly_eq (n x y z w : ℤ) :
    diophantineRegQuadPoly n x y z w = PaperLib.Int.diophantineRegPoly n x y z w := by
  rw [diophantineRegQuadPoly_eq_expanded, PaperLib.Int.diophantineRegPoly_def]

section Field

variable {K : Type*} [Field K]

private lemma eq_div_two_sq_of_regTriple_zero (h2 : (2 : K) ≠ 0) {q x y z : K}
    (h : diophantineRegTriplePoly q x y z = 0) : x * y + q = ((x + y - z) / 2) ^ 2 := by
  rw [div_pow, eq_div_iff (pow_ne_zero 2 h2)]
  rw [diophantineRegTriplePoly_def, sub_eq_zero] at h; rw [h]; ring

/-- Over any field $K$ with $2 \ne 0$, vanishing of $r_3(q; a, b, c)$ expresses all three shifted
products $ab + q$, $ac + q$, and $bc + q$ as explicit squares in $K$. -/
theorem eq_sq_of_diophantineRegTriplePoly_eq_zero (h2 : (2 : K) ≠ 0) {q a b c : K}
    (h : diophantineRegTriplePoly q a b c = 0) :
    a * b + q = ((a + b - c) / 2) ^ 2 ∧ a * c + q = ((a + c - b) / 2) ^ 2 ∧
      b * c + q = ((b + c - a) / 2) ^ 2 := by
  have hac : diophantineRegTriplePoly q a c b = 0 := by rwa [diophantineRegTriplePoly_swap_bc]
  have hbc : diophantineRegTriplePoly q b c a = 0 := by
    rwa [diophantineRegTriplePoly_swap_bc, diophantineRegTriplePoly_swap_ab]
  exact ⟨eq_div_two_sq_of_regTriple_zero h2 h, eq_div_two_sq_of_regTriple_zero h2 hac,
    eq_div_two_sq_of_regTriple_zero h2 hbc⟩

/-- Over any field $K$ with $2 \ne 0$, if $r_3(q; a, b, c) = 0$, then $ab + q$, $ac + q$, and
$bc + q$ are all squares in $K$. -/
theorem isSquare_of_diophantineRegTriplePoly_eq_zero (h2 : (2 : K) ≠ 0) {q a b c : K}
    (h : diophantineRegTriplePoly q a b c = 0) :
    IsSquare (a * b + q) ∧ IsSquare (a * c + q) ∧ IsSquare (b * c + q) := by
  obtain ⟨hab, hac, hbc⟩ := eq_sq_of_diophantineRegTriplePoly_eq_zero h2 h
  exact ⟨⟨(a + b - c) / 2, by rw [hab, sq]⟩, ⟨(a + c - b) / 2, by rw [hac, sq]⟩,
    ⟨(b + c - a) / 2, by rw [hbc, sq]⟩⟩

/-- Over any field $K$ with $2 \ne 0$, if $r_4(1; a, b, c, d) = 0$ and $ab + 1 = r^2$ with
$r \ne 0$, then $cd + 1 = ((a + b - c - d) / (2r))^2$ and $cd + 1$ is a square in $K$. -/
theorem isSquare_of_diophantineRegQuadPoly_one_eq_zero (h2 : (2 : K) ≠ 0) {a b c d r : K}
    (h : diophantineRegQuadPoly 1 a b c d = 0) (hr : a * b + 1 = r ^ 2) (hr0 : r ≠ 0) :
    c * d + 1 = ((a + b - c - d) / (2 * r)) ^ 2 ∧ IsSquare (c * d + 1) := by
  have hcd : c * d + 1 = ((a + b - c - d) / (2 * r)) ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 (mul_ne_zero h2 hr0))]
    rw [diophantineRegQuadPoly_one, hr, sub_eq_zero] at h; rw [h]; ring
  exact ⟨hcd, ⟨(a + b - c - d) / (2 * r), by rw [hcd, sq]⟩⟩

/-- Over any field $K$ with $2 \ne 0$, if $r_4(1; a, b, c, d) = 0$ and $ab + 1$ is a nonzero
square in $K$, then $cd + 1$ is a square in $K$. -/
theorem isSquare_of_diophantineRegQuadPoly_one_eq_zero_of_isSquare (h2 : (2 : K) ≠ 0)
    {a b c d : K} (h : diophantineRegQuadPoly 1 a b c d = 0) (hab : IsSquare (a * b + 1))
    (hab0 : a * b + 1 ≠ 0) : IsSquare (c * d + 1) := by
  obtain ⟨r, hr⟩ := hab
  have hr_sq : a * b + 1 = r ^ 2 := by rw [hr, sq]
  have hr0 : r ≠ 0 := fun h0 ↦ hab0 (by rw [hr_sq, h0, zero_pow (by decide : 2 ≠ 0)])
  exact (isSquare_of_diophantineRegQuadPoly_one_eq_zero h2 h hr_sq hr0).2

end Field

end PaperLib

/-! ### Dujella's quadruple gap bound for classical integer $D(1)$-quadruples -/

private lemma nat_lt_of_sq_lt_sq {u v : ℕ} (h : u ^ 2 < v ^ 2) : u < v := by
  by_contra! hle; exact h.not_ge (Nat.pow_le_pow_left hle 2)

namespace PaperLib.Nat

/-- For any classical $D(1)$-triple $\{a, b, d\}$, the upward regular root $d_+(a, b, d)$ strictly
exceeds $a + b + d + 4abd$. -/
theorem add_four_mul_lt_diophantineDPlus {a b d : ℕ}
    (hT : PaperLib.Finset.IsDiophantineTuple ({a, b, d} : Finset ℕ) 1 3) :
    a + b + d + 4 * a * b * d < diophantineDPlus a b d := by
  have hS : PaperLib.Finset.IsDiophantineSet ({a, b, d} : Finset ℕ) (1 : ℕ) := hT.isDiophantineSet
  obtain ⟨_, _, _, hab, had, hbd, _, _, _⟩ := PaperLib.Finset.isDiophantineTuple_triple_iff.mp hT
  obtain ⟨r, hr⟩ := hS.exists_nat_sq_natCast_of_ne (by simp) (by simp) hab
  obtain ⟨p, hp⟩ := hS.exists_nat_sq_natCast_of_ne (by simp) (by simp) had
  obtain ⟨q, hq⟩ := hS.exists_nat_sq_natCast_of_ne (by simp) (by simp) hbd
  rw [diophantineDPlus_eq_of_sq hr hp hq]
  have hsq : (a * b * d) ^ 2 < (r * p * q) ^ 2 := by
    have hEq : (r * p * q) ^ 2 = (a * b * d) ^ 2 +
        (a * b * (a * d) + a * b * (b * d) + a * d * (b * d) + a * b + a * d + b * d + 1) := by
      calc (r * p * q) ^ 2 = r ^ 2 * p ^ 2 * q ^ 2 := by ring
        _ = (a * b + 1) * (a * d + 1) * (b * d + 1) := by rw [← hr, ← hp, ← hq]
        _ = _ := by ring
    omega
  have hlt : a * b * d + 1 ≤ r * p * q := nat_lt_of_sq_lt_sq hsq
  have h2 : 2 * (a * b * d) + 2 ≤ 2 * (r * p * q) := by omega
  linarith [show 4 * a * b * d = 2 * a * b * d + 2 * (a * b * d) by ring,
    show 2 * r * p * q = 2 * (r * p * q) by ring]

end PaperLib.Nat

namespace PaperLib.Finset

private lemma cast_sq_one_int {x y u : ℕ} (h : x * y + 1 = u ^ 2) :
    (x : ℤ) * (y : ℤ) + 1 = (u : ℤ) ^ 2 := by exact_mod_cast h

private lemma euler_gap_quad_lt_aux {x₁ a b r : ℤ}
    (hx₁ : 1 ≤ x₁) (hxa : x₁ < a) (hab : a < b) (hr : 0 ≤ r) :
    (a - x₁) * (a - x₁ + 4 * r + 4 * b) < 4 * a * b + 4 * b ^ 2 + 8 * b * r := by nlinarith

private lemma subtriple_of_ordered_quadruple {x₁ a b c : ℕ}
    (hx₁a : x₁ < a) (hab : a < b) (hbc : b < c)
    (hQ : IsDiophantineTuple ({x₁, a, b, c} : Finset ℕ) 1 4) :
    IsDiophantineTuple ({a, b, c} : Finset ℕ) 1 3 ∧
      IsDiophantineTuple ({x₁, b, c} : Finset ℕ) 1 3 := by
  have habc_sub : ({a, b, c} : Finset ℕ) ⊆ {x₁, a, b, c} := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
  have hxbc_sub : ({x₁, b, c} : Finset ℕ) ⊆ {x₁, a, b, c} := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
  have habc_card : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  have hxbc_card : ({x₁, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  exact ⟨habc_card ▸ hQ.mono_card habc_sub, hxbc_card ▸ hQ.mono_card hxbc_sub⟩

/-- Dujella's strict Euler gap bound for classical integer $D(1)$-quadruples: if $\{x_1, a, b, c\}$
is a classical $D(1)$-quadruple ordered as $x_1 < a < b < c$ with $ab + 1 = r^2$, then
$a + b + 2r < c$. -/
theorem euler_lt_of_isDiophantineTuple_one_four {x₁ a b c r : ℕ}
    (hx₁a : x₁ < a) (hab : a < b) (hbc : b < c) (hr : a * b + 1 = r ^ 2)
    (hQ : IsDiophantineTuple ({x₁, a, b, c} : Finset ℕ) 1 4) : a + b + 2 * r < c := by
  obtain ⟨hT_abc, hT_xbc⟩ := subtriple_of_ordered_quadruple hx₁a hab hbc hQ
  rcases eq_or_lt_of_le (euler_le_of_isDiophantineTuple_one_three hab hbc hr hT_abc) with
    hc_eq | hlt
  · exfalso
    have hx₁ : 0 < x₁ := hQ.pos (by simp)
    have hxb : x₁ < b := hx₁a.trans hab
    have hxc : x₁ < c := hxb.trans hbc
    have hS_xbc : IsDiophantineSet ({x₁, b, c} : Finset ℕ) (1 : ℕ) := hT_xbc.isDiophantineSet
    obtain ⟨y, hy⟩ := hS_xbc.exists_nat_sq_natCast_of_ne (by simp) (by simp) hxb.ne
    obtain ⟨z, hz⟩ := hS_xbc.exists_nat_sq_natCast_of_ne (by simp) (by simp) hxc.ne
    obtain ⟨t, ht⟩ := hS_xbc.exists_nat_sq_natCast_of_ne (by simp) (by simp) hbc.ne
    have hy_lt_r : y < r := nat_lt_of_sq_lt_sq (by
      calc y ^ 2 = x₁ * b + 1 := hy.symm
        _ < a * b + 1 := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hx₁a (hx₁.trans hxb)) 1
        _ = r ^ 2 := hr)
    have hd_minus_pos : 0 < PaperLib.Int.diophantineDualRoot 1 x₁ b c y z t (-1) :=
      diophantineDualRoot_neg_one_pos_of_lt hx₁ hxb (by omega) hy hz ht
    have hfac := PaperLib.Int.diophantineDualRoot_mul_neg_one_factored
      (cast_sq_one_int hy) (cast_sq_one_int hz) (cast_sq_one_int ht)
    have hrZ := cast_sq_one_int hr; have hyZ := cast_sq_one_int hy
    have hcZ : (c : ℤ) = (a : ℤ) + b + 2 * r := by exact_mod_cast hc_eq.symm
    have hprod_eq : PaperLib.Int.diophantineDualRoot 1 x₁ b c y z t 1 *
        PaperLib.Int.diophantineDualRoot 1 x₁ b c y z t (-1) =
          ((a : ℤ) - x₁) * ((a : ℤ) - x₁ + 4 * r + 4 * b) := by
      calc PaperLib.Int.diophantineDualRoot 1 x₁ b c y z t 1 *
            PaperLib.Int.diophantineDualRoot 1 x₁ b c y z t (-1)
        _ = 1 ^ 2 * ((c : ℤ) - x₁ - b - 2 * y) * ((c : ℤ) - x₁ - b + 2 * y) := hfac
        _ = ((a : ℤ) - x₁) ^ 2 + 4 * ((a : ℤ) - x₁) * r + 4 * (r : ℤ) ^ 2 - 4 * (y : ℤ) ^ 2 := by
            rw [hcZ]; ring
        _ = ((a : ℤ) - x₁) * ((a : ℤ) - x₁ + 4 * r + 4 * b) := by rw [← hrZ, ← hyZ]; ring
    have hyzt_sq : (x₁ * b * c) ^ 2 < (y * z * t) ^ 2 := by
      have hEq : (y * z * t) ^ 2 = (x₁ * b * c) ^ 2 +
          (x₁ * b * (x₁ * c) + x₁ * b * (b * c) + x₁ * c * (b * c) +
            x₁ * b + x₁ * c + b * c + 1) := by
        calc (y * z * t) ^ 2 = y ^ 2 * z ^ 2 * t ^ 2 := by ring
          _ = (x₁ * b + 1) * (x₁ * c + 1) * (b * c + 1) := by rw [← hy, ← hz, ← ht]
          _ = _ := by ring
      omega
    have hyzt_gt : (x₁ : ℤ) * b * c < (y : ℤ) * z * t := by
      exact_mod_cast nat_lt_of_sq_lt_sq hyzt_sq
    have hd_plus_gt : 4 * (a : ℤ) * b + 4 * (b : ℤ) ^ 2 + 8 * (b : ℤ) * r <
        PaperLib.Int.diophantineDualRoot 1 x₁ b c y z t 1 := by
      rw [PaperLib.Int.diophantineDualRoot_one]
      have hbc_le : (b : ℤ) * c ≤ (x₁ : ℤ) * b * c := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ x₁ by omega)
          (by positivity : (0 : ℤ) ≤ (b : ℤ) * c)
      have h4bc : 4 * (a : ℤ) * b + 4 * (b : ℤ) ^ 2 + 8 * (b : ℤ) * r = 4 * (b : ℤ) * c := by
        rw [hcZ]; ring
      linarith [show (0 : ℤ) < (x₁ : ℤ) + b + c by omega]
    have hprod_lt := euler_gap_quad_lt_aux (x₁ := (x₁ : ℤ)) (a := (a : ℤ)) (b := (b : ℤ))
      (r := (r : ℤ)) (by omega) (by omega) (by omega) (by positivity)
    have hd_plus_nonneg : 0 ≤ PaperLib.Int.diophantineDualRoot 1 x₁ b c y z t 1 := by
      linarith [show (0 : ℤ) ≤ 4 * (a : ℤ) * b + 4 * (b : ℤ) ^ 2 + 8 * (b : ℤ) * r by positivity]
    have hle_mul : PaperLib.Int.diophantineDualRoot 1 x₁ b c y z t 1 ≤
        PaperLib.Int.diophantineDualRoot 1 x₁ b c y z t 1 *
          PaperLib.Int.diophantineDualRoot 1 x₁ b c y z t (-1) :=
      le_mul_of_one_le_right hd_plus_nonneg (by omega)
    linarith
  · exact hlt

/-- In any classical integer $D(1)$-quadruple $\{x_1, a, b, c\}$ ordered as $x_1 < a < b < c$, the
top three-element subset $\{a, b, c\}$ is never an Euler-regular classical $D(1)$-triple. -/
theorem not_isEulerRegularTriple_of_isDiophantineTuple_one_four {x₁ a b c : ℕ}
    (hx₁a : x₁ < a) (hab : a < b) (hbc : b < c)
    (hQ : IsDiophantineTuple ({x₁, a, b, c} : Finset ℕ) 1 4) :
    ¬ IsEulerRegularTriple ({a, b, c} : Finset ℕ) 1 := by
  intro hReg
  have ha : 0 < a := (hQ.pos (by simp : x₁ ∈ ({x₁, a, b, c} : Finset ℕ))).trans hx₁a
  obtain ⟨r, hrZ, hc⟩ := (isEulerRegularTriple_triple_iff_of_lt ha hab hbc).mp hReg
  have hr : a * b + 1 = r ^ 2 := by exact_mod_cast hrZ
  have hlt := euler_lt_of_isDiophantineTuple_one_four hx₁a hab hbc hr hQ
  omega

/-- Downward $d_+$-presentation of the largest element of a classical integer $D(1)$-quadruple:
for any classical $D(1)$-quadruple $\{x_1, a, b, c\}$ ordered as $x_1 < a < b < c$, there exists
$d \in \mathbb{N}$ with $0 < d < c$ such that $\{a, b, d\}$ is a classical $D(1)$-triple and
$c = d_+(a, b, d)$. -/
theorem exists_downward_dplus_of_isDiophantineTuple_one_four {x₁ a b c : ℕ}
    (hx₁a : x₁ < a) (hab : a < b) (hbc : b < c)
    (hQ : IsDiophantineTuple ({x₁, a, b, c} : Finset ℕ) 1 4) :
    ∃ d : ℕ, 0 < d ∧ d < c ∧ IsDiophantineTuple ({a, b, d} : Finset ℕ) 1 3 ∧
      c = PaperLib.Nat.diophantineDPlus a b d := by
  obtain ⟨hT_abc, _⟩ := subtriple_of_ordered_quadruple hx₁a hab hbc hQ
  have hS_abc : IsDiophantineSet ({a, b, c} : Finset ℕ) (1 : ℕ) := hT_abc.isDiophantineSet
  have ha : 0 < a := hS_abc.pos (by simp)
  obtain ⟨r, hr⟩ := hS_abc.exists_nat_sq_natCast_of_ne (by simp) (by simp) hab.ne
  obtain ⟨s, hs⟩ := hS_abc.exists_nat_sq_natCast_of_ne (by simp) (by simp) (hab.trans hbc).ne
  obtain ⟨t, ht⟩ := hS_abc.exists_nat_sq_natCast_of_ne (by simp) (by simp) hbc.ne
  have hlt := euler_lt_of_isDiophantineTuple_one_four hx₁a hab hbc hr hQ
  obtain ⟨d, _, hd0, hdc, _, _, hT_abd, _, _, hc_eq⟩ :=
    exists_downward_regularQuadruple_of_lt ha hab hlt hr hs ht
  exact ⟨d, hd0, hdc, hT_abd, hc_eq⟩

/-- Strengthened Dujella fourth-element gap bound: for any classical integer $D(1)$-quadruple
$\{x_1, a, b, c\}$ ordered as $x_1 < a < b < c$, one has $a + b + 1 + 4ab < c$. -/
theorem add_one_add_four_mul_lt_of_isDiophantineTuple_one_four {x₁ a b c : ℕ}
    (hx₁a : x₁ < a) (hab : a < b) (hbc : b < c)
    (hQ : IsDiophantineTuple ({x₁, a, b, c} : Finset ℕ) 1 4) :
    a + b + 1 + 4 * a * b < c := by
  obtain ⟨d, hd_pos, _, hT_abd, rfl⟩ :=
    exists_downward_dplus_of_isDiophantineTuple_one_four hx₁a hab hbc hQ
  have hlt := PaperLib.Nat.add_four_mul_lt_diophantineDPlus hT_abd
  have hmul : 4 * a * b ≤ 4 * a * b * d := by simpa using Nat.mul_le_mul_left (4 * a * b) hd_pos
  omega

/-- Dujella's multiplicative fourth-element gap bound: for any classical integer $D(1)$-quadruple
$\{x_1, a, b, c\}$ ordered as $x_1 < a < b < c$, one has $4ab < c$. -/
theorem four_mul_lt_of_isDiophantineTuple_one_four {x₁ a b c : ℕ}
    (hx₁a : x₁ < a) (hab : a < b) (hbc : b < c)
    (hQ : IsDiophantineTuple ({x₁, a, b, c} : Finset ℕ) 1 4) : 4 * a * b < c := by
  have h := add_one_add_four_mul_lt_of_isDiophantineTuple_one_four hx₁a hab hbc hQ
  omega

end PaperLib.Finset
