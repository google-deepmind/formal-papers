module

public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.Basic
public import Mathlib.Algebra.Ring.Int.Defs

import Mathlib.Algebra.GroupWithZero.Regular
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-!
# Diophantine Sets in Commutative Rings and Conic–Hyperbola Finiteness

This module extends Diophantine sets and Diophantine $m$-tuples with property $D(n)$ from positive
integers (`Finset ℕ`) to nonzero elements of an arbitrary commutative ring $R$ (`Finset R`),
formulates differences of two squares and the Franušić–Jadrijević finiteness property on $R$, and
establishes finiteness of integer intersections of a diagonal conic and a rectangular hyperbola.

Over any commutative ring $R$ and shift $n \in R$, a finite subset $S \subseteq R \setminus \{0\}$
is a ring $D(n)$-set (`PaperLib.Finset.IsRingDiophantineSet`) if $ab + n$ is a square in $R$ for
all distinct $a, b \in S$, and is a ring $D(n)$-$m$-tuple (`PaperLib.Finset.IsRingDiophantineTuple`)
if additionally $|S| = m$. We prove downward heredity, single-element insertion, explicit
characterizations for $0 \le m \le 4$, compatibility with classical integer $D(n)$-tuples via
`Nat.cast : ℕ → ℤ`, scaling $S \mapsto w \cdot S$ ($D(n) \to D(w^2 n)$) along any left-regular
element $w \in R$ (and any nonzero $w$ in an integral domain), and the universal Euler-type
quadruple completion $(a, b, a + b + 2r, a + 4b + 4r)$ whenever $ab + n = r^2$ and
$3n = (a + 2r + \alpha)(a + 2r - \alpha)$. We then characterize differences of two squares in
$\mathbb{Z}$ (`n % 4 ≠ 2`), establish the infinitary refutation criterion for
`PaperLib.Ring.HasFranusicJadrijevicProperty`, and prove
`PaperLib.Int.finite_quad_hyperbola_solutions`.

## Main declarations

- `PaperLib.Finset.IsRingDiophantineSet`, `PaperLib.Finset.isRingDiophantineSet_def`,
  `PaperLib.Finset.isRingDiophantineSet_iff`, `PaperLib.Finset.IsRingDiophantineSet.ne_zero`,
  `PaperLib.Finset.IsRingDiophantineSet.zero_notMem`,
  `PaperLib.Finset.IsRingDiophantineSet.pairwise`,
  `PaperLib.Finset.IsRingDiophantineSet.isSquare_of_ne`,
  `PaperLib.Finset.isRingDiophantineSet_iff_exists_sq`,
  `PaperLib.Finset.IsRingDiophantineSet.exists_sq_of_ne`:
  Diophantine sets with property $D(n)$ in commutative rings and square-root characterizations.
- `PaperLib.Finset.IsRingDiophantineTuple`, `PaperLib.Finset.isRingDiophantineTuple_def`,
  `PaperLib.Finset.isRingDiophantineTuple_iff`,
  `PaperLib.Finset.IsRingDiophantineTuple.isRingDiophantineSet`,
  `PaperLib.Finset.IsRingDiophantineTuple.card_eq`,
  `PaperLib.Finset.IsRingDiophantineTuple.ne_zero`,
  `PaperLib.Finset.IsRingDiophantineTuple.zero_notMem`,
  `PaperLib.Finset.IsRingDiophantineTuple.isSquare_of_ne`,
  `PaperLib.Finset.IsRingDiophantineTuple.exists_sq_of_ne`:
  Diophantine $m$-tuples with property $D(n)$ in commutative rings.
- `PaperLib.Finset.isRingDiophantineSet_empty`, `PaperLib.Finset.isRingDiophantineSet_singleton`,
  `PaperLib.Finset.IsRingDiophantineSet.mono`, `PaperLib.Finset.isRingDiophantineSet_insert`,
  `PaperLib.Finset.isRingDiophantineSet_pair`, `PaperLib.Finset.isRingDiophantineTuple_empty`,
  `PaperLib.Finset.isRingDiophantineTuple_zero_right`,
  `PaperLib.Finset.IsRingDiophantineTuple.exists_subset_isRingDiophantineTuple`,
  `PaperLib.Finset.not_exists_isRingDiophantineTuple_of_le`,
  `PaperLib.Finset.isRingDiophantineTuple_insert_succ_iff`,
  `PaperLib.Finset.isRingDiophantineTuple_singleton_iff`,
  `PaperLib.Finset.isRingDiophantineTuple_pair_iff`,
  `PaperLib.Finset.isRingDiophantineTuple_triple_iff`,
  `PaperLib.Finset.isRingDiophantineTuple_quadruple_iff`:
  subset heredity, structural API, and small-cardinality characterizations.
- `PaperLib.Finset.IsDiophantineSet.isRingDiophantineSet_image_natCast`,
  `PaperLib.Finset.IsDiophantineTuple.isRingDiophantineTuple_image_natCast`,
  `PaperLib.Finset.isRingDiophantineTuple_fermat_int`,
  `PaperLib.Finset.not_isRingDiophantineTuple_one_two_three_four_int`:
  embedding of classical `Finset ℕ` $D(n)$-tuples into `Finset ℤ` and positive/negative witnesses.
- `PaperLib.Finset.IsRingDiophantineSet.image_mul_left_of_isLeftRegular`,
  `PaperLib.Finset.IsRingDiophantineTuple.image_mul_left_of_isLeftRegular`,
  `PaperLib.Finset.IsRingDiophantineTuple.quadruple_mul_left_of_isLeftRegular`,
  `PaperLib.Finset.IsRingDiophantineSet.image_mul_left`,
  `PaperLib.Finset.IsRingDiophantineTuple.image_mul_left`,
  `PaperLib.Finset.IsRingDiophantineTuple.quadruple_mul_left`,
  `PaperLib.Finset.eulerQuadruple_sq_identities`,
  `PaperLib.Finset.isRingDiophantineTuple_eulerQuadruple`:
  left-regular and domain scaling and universal Euler-type quadruple completion.
- `PaperLib.Ring.IsDiffOfSquares`, `PaperLib.Ring.isDiffOfSquares_def`,
  `PaperLib.Ring.isDiffOfSquares_iff`, `PaperLib.Ring.IsDiffOfSquares.zero`,
  `PaperLib.Ring.IsDiffOfSquares.neg`, `PaperLib.Ring.IsDiffOfSquares.mul_sq`,
  `PaperLib.Int.isDiffOfSquares_iff`, `PaperLib.Int.isDiffOfSquares_three`,
  `PaperLib.Int.not_isDiffOfSquares_two`, `PaperLib.Ring.HasFranusicJadrijevicProperty`,
  `PaperLib.Ring.hasFranusicJadrijevicProperty_def`,
  `PaperLib.Ring.hasFranusicJadrijevicProperty_iff`,
  `PaperLib.Ring.hasFranusicJadrijevicProperty_of_finite`,
  `PaperLib.Ring.not_hasFranusicJadrijevicProperty_of_infinite`:
  differences of two squares and the Franušić–Jadrijević finiteness property.
- `PaperLib.Int.finite_quad_hyperbola_solutions`,
  `PaperLib.Int.finite_quad_hyperbola_solutions_of_ne_zero`,
  `PaperLib.Int.infinite_quad_hyperbola_solutions_zero_b₁`:
  finiteness of integer intersections of a diagonal conic and a rectangular hyperbola and sharpness
  of the coefficient nonvanishing condition.

## References

* Shubham Gupta, *Infinitely Many Counter Examples of a Conjecture of Franušić and Jadrijević*,
  arXiv:2504.07026 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Finset

/-! ### Diophantine sets and $m$-tuples in commutative rings -/

section CommRing

variable {R : Type*} [CommRing R]

/-- A finite subset $S \subseteq R$ of a commutative ring $R$ is a ring Diophantine set with
property $D(n)$ ($n \in R$) if every element of $S$ is nonzero and $ab + n$ is a square in $R$ for
all distinct $a, b \in S$. -/
@[expose]
def IsRingDiophantineSet (S : Finset R) (n : R) : Prop :=
  (∀ a ∈ S, a ≠ 0) ∧ (S : Set R).Pairwise fun a b ↦ IsSquare (a * b + n)

/-- Defining formula for `PaperLib.Finset.IsRingDiophantineSet`. -/
theorem isRingDiophantineSet_def (S : Finset R) (n : R) :
    IsRingDiophantineSet S n =
      ((∀ a ∈ S, a ≠ 0) ∧ (S : Set R).Pairwise fun a b ↦ IsSquare (a * b + n)) :=
  rfl

/-- Unfolding characterization of `PaperLib.Finset.IsRingDiophantineSet`. -/
@[grind =]
theorem isRingDiophantineSet_iff {S : Finset R} {n : R} :
    IsRingDiophantineSet S n ↔
      (∀ a ∈ S, a ≠ 0) ∧ (S : Set R).Pairwise fun a b ↦ IsSquare (a * b + n) :=
  Iff.rfl

/-- Every element of a ring $D(n)$-set is nonzero. -/
theorem IsRingDiophantineSet.ne_zero {S : Finset R} {n : R} (h : IsRingDiophantineSet S n)
    {a : R} (ha : a ∈ S) : a ≠ 0 :=
  h.1 a ha

/-- Zero never belongs to a ring $D(n)$-set. -/
theorem IsRingDiophantineSet.zero_notMem {S : Finset R} {n : R} (h : IsRingDiophantineSet S n) :
    (0 : R) ∉ S :=
  fun h0 ↦ h.ne_zero h0 rfl

/-- Pairwise squareness condition extracted from `PaperLib.Finset.IsRingDiophantineSet`. -/
theorem IsRingDiophantineSet.pairwise {S : Finset R} {n : R} (h : IsRingDiophantineSet S n) :
    (S : Set R).Pairwise fun a b ↦ IsSquare (a * b + n) :=
  h.2

/-- Distinct elements $a, b$ of a ring $D(n)$-set satisfy `IsSquare (a * b + n)`. -/
theorem IsRingDiophantineSet.isSquare_of_ne {S : Finset R} {n : R} (h : IsRingDiophantineSet S n)
    {a b : R} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    IsSquare (a * b + n) :=
  h.2 ha hb hab

/-- Characterization of `PaperLib.Finset.IsRingDiophantineSet` via explicit square roots $r \in R$
satisfying $ab + n = r^2$. -/
theorem isRingDiophantineSet_iff_exists_sq {S : Finset R} {n : R} :
    IsRingDiophantineSet S n ↔
      (∀ a ∈ S, a ≠ 0) ∧ (S : Set R).Pairwise fun a b ↦ ∃ r : R, a * b + n = r ^ 2 := by
  rw [isRingDiophantineSet_def]
  refine and_congr_right' ⟨fun h a ha b hb hab ↦ ?_, fun h a ha b hb hab ↦ ?_⟩
  · rcases h ha hb hab with ⟨r, hr⟩
    exact ⟨r, by rw [hr, sq]⟩
  · rcases h ha hb hab with ⟨r, hr⟩
    exact ⟨r, by rw [hr, sq]⟩

/-- Distinct elements $a, b$ of a ring $D(n)$-set admit $r \in R$ with $ab + n = r^2$. -/
theorem IsRingDiophantineSet.exists_sq_of_ne {S : Finset R} {n : R} (h : IsRingDiophantineSet S n)
    {a b : R} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃ r : R, a * b + n = r ^ 2 := by
  rcases h.isSquare_of_ne ha hb hab with ⟨r, hr⟩
  exact ⟨r, by rw [hr, sq]⟩

/-- A finite subset $S \subseteq R$ of a commutative ring $R$ is a Diophantine $m$-tuple with
property $D(n)$ if $S$ is a ring $D(n)$-set of cardinality $m$. -/
@[expose]
def IsRingDiophantineTuple (S : Finset R) (n : R) (m : ℕ) : Prop :=
  IsRingDiophantineSet S n ∧ S.card = m

/-- Defining formula for `PaperLib.Finset.IsRingDiophantineTuple`. -/
theorem isRingDiophantineTuple_def (S : Finset R) (n : R) (m : ℕ) :
    IsRingDiophantineTuple S n m = (IsRingDiophantineSet S n ∧ S.card = m) :=
  rfl

/-- Unfolding characterization of `PaperLib.Finset.IsRingDiophantineTuple`. -/
@[grind =]
theorem isRingDiophantineTuple_iff {S : Finset R} {n : R} {m : ℕ} :
    IsRingDiophantineTuple S n m ↔ IsRingDiophantineSet S n ∧ S.card = m :=
  Iff.rfl

/-- Underlying `PaperLib.Finset.IsRingDiophantineSet` of a ring $D(n)$-$m$-tuple. -/
theorem IsRingDiophantineTuple.isRingDiophantineSet {S : Finset R} {n : R} {m : ℕ}
    (h : IsRingDiophantineTuple S n m) : IsRingDiophantineSet S n :=
  h.1

/-- Cardinality equality `S.card = m` of a ring $D(n)$-$m$-tuple. -/
theorem IsRingDiophantineTuple.card_eq {S : Finset R} {n : R} {m : ℕ}
    (h : IsRingDiophantineTuple S n m) : S.card = m :=
  h.2

/-- Every element of a ring $D(n)$-$m$-tuple is nonzero. -/
theorem IsRingDiophantineTuple.ne_zero {S : Finset R} {n : R} {m : ℕ}
    (h : IsRingDiophantineTuple S n m) {a : R} (ha : a ∈ S) : a ≠ 0 :=
  h.isRingDiophantineSet.ne_zero ha

/-- Zero never belongs to a ring $D(n)$-$m$-tuple. -/
theorem IsRingDiophantineTuple.zero_notMem {S : Finset R} {n : R} {m : ℕ}
    (h : IsRingDiophantineTuple S n m) : (0 : R) ∉ S :=
  h.isRingDiophantineSet.zero_notMem

/-- Distinct elements $a, b$ of a ring $D(n)$-$m$-tuple satisfy `IsSquare (a * b + n)`. -/
theorem IsRingDiophantineTuple.isSquare_of_ne {S : Finset R} {n : R} {m : ℕ}
    (h : IsRingDiophantineTuple S n m) {a b : R} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    IsSquare (a * b + n) :=
  h.isRingDiophantineSet.isSquare_of_ne ha hb hab

/-- Distinct elements $a, b$ of a ring $D(n)$-$m$-tuple admit $r \in R$ with $ab + n = r^2$. -/
theorem IsRingDiophantineTuple.exists_sq_of_ne {S : Finset R} {n : R} {m : ℕ}
    (h : IsRingDiophantineTuple S n m) {a b : R} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃ r : R, a * b + n = r ^ 2 :=
  h.isRingDiophantineSet.exists_sq_of_ne ha hb hab

/-! ### Structural properties and small-tuple criteria -/

/-- The empty set is vacuously a ring $D(n)$-set for every $n \in R$. -/
@[simp]
theorem isRingDiophantineSet_empty (n : R) : IsRingDiophantineSet (∅ : Finset R) n := by
  simp [isRingDiophantineSet_def]

/-- A singleton $\{a\}$ is a ring $D(n)$-set if and only if $a \ne 0$. -/
@[simp, grind =]
theorem isRingDiophantineSet_singleton {a n : R} :
    IsRingDiophantineSet ({a} : Finset R) n ↔ a ≠ 0 := by
  simp [isRingDiophantineSet_def]

/-- Downward closure of `PaperLib.Finset.IsRingDiophantineSet` under subset inclusion. -/
theorem IsRingDiophantineSet.mono {S T : Finset R} {n : R} (hST : S ⊆ T)
    (hT : IsRingDiophantineSet T n) : IsRingDiophantineSet S n :=
  ⟨fun a ha ↦ hT.1 a (hST ha), hT.pairwise.mono (Finset.coe_subset.mpr hST)⟩

/-- The empty set is a ring $D(n)$-$m$-tuple if and only if $m = 0$. -/
@[simp]
theorem isRingDiophantineTuple_empty {n : R} {m : ℕ} :
    IsRingDiophantineTuple (∅ : Finset R) n m ↔ m = 0 := by
  simp [isRingDiophantineTuple_def, eq_comm]

/-- A finite set $S \subseteq R$ is a ring $D(n)$-$0$-tuple if and only if $S = \emptyset$. -/
@[simp]
theorem isRingDiophantineTuple_zero_right {S : Finset R} {n : R} :
    IsRingDiophantineTuple S n 0 ↔ S = ∅ := by
  refine ⟨fun h ↦ Finset.card_eq_zero.mp h.card_eq, ?_⟩
  rintro rfl
  exact ⟨isRingDiophantineSet_empty n, Finset.card_empty⟩

/-- Every ring $D(n)$-$m$-tuple $S$ with $k \le m$ contains a $k$-element subset $T \subseteq S$
that is a ring $D(n)$-$k$-tuple. -/
theorem IsRingDiophantineTuple.exists_subset_isRingDiophantineTuple {S : Finset R} {n : R}
    {m k : ℕ} (hS : IsRingDiophantineTuple S n m) (hkm : k ≤ m) :
    ∃ T ⊆ S, IsRingDiophantineTuple T n k := by
  obtain ⟨T, hTS, hTcard⟩ :=
    Finset.le_card_iff_exists_subset_card.mp (hkm.trans_eq hS.card_eq.symm)
  exact ⟨T, hTS, hS.isRingDiophantineSet.mono hTS, hTcard⟩

/-- If no ring $D(n)$-$k$-tuple exists in $R$ and $k \le m$, then no ring $D(n)$-$m$-tuple exists
in $R$. -/
theorem not_exists_isRingDiophantineTuple_of_le {n : R} {k m : ℕ}
    (hk : ¬ ∃ T : Finset R, IsRingDiophantineTuple T n k) (hkm : k ≤ m) :
    ¬ ∃ S : Finset R, IsRingDiophantineTuple S n m := by
  rintro ⟨S, hS⟩
  obtain ⟨T, _, hT⟩ := hS.exists_subset_isRingDiophantineTuple hkm
  exact hk ⟨T, hT⟩

/-- A singleton $\{a\}$ is a ring $D(n)$-$1$-tuple if and only if $a \ne 0$. -/
theorem isRingDiophantineTuple_singleton_iff {a n : R} :
    IsRingDiophantineTuple ({a} : Finset R) n 1 ↔ a ≠ 0 := by
  simp [isRingDiophantineTuple_def]

/-- Universal Euler-type quadruple square identities over an arbitrary commutative ring $R$:
if $ab + n = r^2$ and $3n = (a + 2r + \alpha)(a + 2r - \alpha)$, then the six pairwise products
plus $n$ among $(a, b, a + b + 2r, a + 4b + 4r)$ equal $r^2$, $(a + r)^2$, $(b + r)^2$,
$\alpha^2$, $(2b + r)^2$, and $(a + 2b + 3r)^2$. -/
theorem eulerQuadruple_sq_identities {a b r α n : R}
    (hr : a * b + n = r ^ 2)
    (h3n : 3 * n = (a + 2 * r + α) * (a + 2 * r - α)) :
    a * b + n = r ^ 2 ∧
      a * (a + b + 2 * r) + n = (a + r) ^ 2 ∧
      b * (a + b + 2 * r) + n = (b + r) ^ 2 ∧
      a * (a + 4 * b + 4 * r) + n = α ^ 2 ∧
      b * (a + 4 * b + 4 * r) + n = (2 * b + r) ^ 2 ∧
      (a + b + 2 * r) * (a + 4 * b + 4 * r) + n = (a + 2 * b + 3 * r) ^ 2 := by
  refine ⟨hr, ?_, ?_, ?_, ?_, ?_⟩
  · calc a * (a + b + 2 * r) + n
      _ = a ^ 2 + 2 * a * r + (a * b + n) := by ring
      _ = a ^ 2 + 2 * a * r + r ^ 2 := by rw [hr]
      _ = (a + r) ^ 2 := by ring
  · calc b * (a + b + 2 * r) + n
      _ = b ^ 2 + 2 * b * r + (a * b + n) := by ring
      _ = b ^ 2 + 2 * b * r + r ^ 2 := by rw [hr]
      _ = (b + r) ^ 2 := by ring
  · calc a * (a + 4 * b + 4 * r) + n
      _ = a ^ 2 + 4 * a * r + 4 * (a * b + n) - 3 * n := by ring
      _ = a ^ 2 + 4 * a * r + 4 * r ^ 2 - (a + 2 * r + α) * (a + 2 * r - α) := by rw [hr, h3n]
      _ = α ^ 2 := by ring
  · calc b * (a + 4 * b + 4 * r) + n
      _ = 4 * b ^ 2 + 4 * b * r + (a * b + n) := by ring
      _ = 4 * b ^ 2 + 4 * b * r + r ^ 2 := by rw [hr]
      _ = (2 * b + r) ^ 2 := by ring
  · calc (a + b + 2 * r) * (a + 4 * b + 4 * r) + n
      _ = a ^ 2 + 4 * a * b + 4 * b ^ 2 + 6 * a * r + 12 * b * r + 8 * r ^ 2 + (a * b + n) := by
          ring
      _ = a ^ 2 + 4 * a * b + 4 * b ^ 2 + 6 * a * r + 12 * b * r + 9 * r ^ 2 := by rw [hr]; ring
      _ = (a + 2 * b + 3 * r) ^ 2 := by ring

end CommRing

section DecidableEq

variable {R : Type*} [CommRing R] [DecidableEq R]

/-- Adjoining a fresh element $a \notin S$ preserves `PaperLib.Finset.IsRingDiophantineSet` if and
only if $a \ne 0$, $S$ is a ring $D(n)$-set, and $ab + n$ is a square in $R$ for every $b \in S$. -/
theorem isRingDiophantineSet_insert {a : R} {S : Finset R} {n : R} (ha : a ∉ S) :
    IsRingDiophantineSet (insert a S) n ↔
      a ≠ 0 ∧ IsRingDiophantineSet S n ∧ ∀ b ∈ S, IsSquare (a * b + n) := by
  rw [isRingDiophantineSet_def, isRingDiophantineSet_def, Finset.forall_mem_insert,
    Finset.coe_insert, Set.pairwise_insert]
  simp only [Finset.mem_coe]
  refine ⟨fun ⟨⟨ha_ne, hne⟩, hpair, hins⟩ ↦
    ⟨ha_ne, ⟨hne, hpair⟩, fun b hb ↦ (hins b hb (fun h ↦ ha (h ▸ hb))).1⟩, ?_⟩
  rintro ⟨ha_ne, ⟨hne, hpair⟩, hins⟩
  exact ⟨⟨ha_ne, hne⟩, hpair, fun b hb _ ↦ ⟨hins b hb, by rw [mul_comm]; exact hins b hb⟩⟩

/-- For $a \ne b$, $\{a, b\}$ is a ring $D(n)$-set if and only if $a \ne 0$, $b \ne 0$, and
$ab + n$ is a square in $R$. -/
theorem isRingDiophantineSet_pair {a b n : R} (hab : a ≠ b) :
    IsRingDiophantineSet ({a, b} : Finset R) n ↔
      a ≠ 0 ∧ b ≠ 0 ∧ IsSquare (a * b + n) := by
  have ha : a ∉ ({b} : Finset R) := by simpa using hab
  rw [isRingDiophantineSet_insert ha, isRingDiophantineSet_singleton]
  simp

/-- When $|S| \le m$, adjoining $a$ yields a ring $D(n)$-$(m + 1)$-tuple if and only if
$a \notin S$, $a \ne 0$, $S$ is a ring $D(n)$-$m$-tuple, and $ab + n$ is a square in $R$ for every
$b \in S$. -/
theorem isRingDiophantineTuple_insert_succ_iff {a : R} {S : Finset R} {n : R} {m : ℕ}
    (hcard : S.card ≤ m) :
    IsRingDiophantineTuple (insert a S) n (m + 1) ↔
      a ∉ S ∧ a ≠ 0 ∧ IsRingDiophantineTuple S n m ∧ ∀ b ∈ S, IsSquare (a * b + n) := by
  by_cases ha : a ∈ S
  · simp only [Finset.insert_eq_of_mem ha, isRingDiophantineTuple_def, ha, not_true_eq_false,
      false_and, iff_false]
    rintro ⟨_, h⟩
    omega
  · rw [isRingDiophantineTuple_def, isRingDiophantineTuple_def, isRingDiophantineSet_insert ha,
      Finset.card_insert_of_notMem ha, Nat.add_right_cancel_iff]
    tauto

/-- Characterization of ring $D(n)$-pairs $\{a, b\}$ of cardinality $2$. -/
theorem isRingDiophantineTuple_pair_iff {a b n : R} :
    IsRingDiophantineTuple ({a, b} : Finset R) n 2 ↔
      a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ IsSquare (a * b + n) := by
  rw [isRingDiophantineTuple_insert_succ_iff (by simp : ({b} : Finset R).card ≤ 1),
    isRingDiophantineTuple_singleton_iff]
  simp only [Finset.mem_singleton, forall_eq]
  tauto

/-- Characterization of ring $D(n)$-triples $\{a, b, c\}$ of cardinality $3$. -/
theorem isRingDiophantineTuple_triple_iff {a b c n : R} :
    IsRingDiophantineTuple ({a, b, c} : Finset R) n 3 ↔
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        IsSquare (a * b + n) ∧ IsSquare (a * c + n) ∧ IsSquare (b * c + n) := by
  have hle : ({b, c} : Finset R).card ≤ 2 := (Finset.card_insert_le b {c}).trans (by simp)
  rw [isRingDiophantineTuple_insert_succ_iff hle, isRingDiophantineTuple_pair_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, forall_eq_or_imp, forall_eq]
  tauto

/-- Characterization of ring $D(n)$-quadruples $\{a, b, c, d\}$ of cardinality $4$. -/
theorem isRingDiophantineTuple_quadruple_iff {a b c d n : R} :
    IsRingDiophantineTuple ({a, b, c, d} : Finset R) n 4 ↔
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        IsSquare (a * b + n) ∧ IsSquare (a * c + n) ∧ IsSquare (a * d + n) ∧
        IsSquare (b * c + n) ∧ IsSquare (b * d + n) ∧ IsSquare (c * d + n) := by
  have hle : ({b, c, d} : Finset R).card ≤ 3 :=
    (Finset.card_insert_le b {c, d}).trans
      (Nat.add_le_add_right ((Finset.card_insert_le c {d}).trans (by simp)) 1)
  rw [isRingDiophantineTuple_insert_succ_iff hle, isRingDiophantineTuple_triple_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, forall_eq_or_imp, forall_eq]
  tauto

/-! ### Left-regular and domain scaling, and Euler-type quadruple completion -/

/-- Scaling every element of a ring $D(n)$-set $S$ by a left-regular element $w \in R$ yields a
ring $D(w^2 n)$-set. -/
theorem IsRingDiophantineSet.image_mul_left_of_isLeftRegular {S : Finset R} {n w : R}
    (hS : IsRingDiophantineSet S n) (hw : IsLeftRegular w) :
    IsRingDiophantineSet (S.image (w * ·)) (w ^ 2 * n) := by
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact mt hw.mul_left_eq_zero_iff.mp (hS.ne_zero ha)
  · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h ↦ hxy (congrArg (w * ·) h)
    rcases hS.isSquare_of_ne ha hb hab with ⟨r, hr⟩
    refine ⟨w * r, ?_⟩
    calc w * a * (w * b) + w ^ 2 * n
      _ = w ^ 2 * (a * b + n) := by ring
      _ = w ^ 2 * (r * r) := by rw [hr]
      _ = w * r * (w * r) := by ring

/-- Scaling every element of a ring $D(n)$-$m$-tuple $S$ by a left-regular element $w \in R$ yields
a ring $D(w^2 n)$-$m$-tuple. -/
theorem IsRingDiophantineTuple.image_mul_left_of_isLeftRegular {S : Finset R} {n w : R} {m : ℕ}
    (hS : IsRingDiophantineTuple S n m) (hw : IsLeftRegular w) :
    IsRingDiophantineTuple (S.image (w * ·)) (w ^ 2 * n) m :=
  ⟨hS.isRingDiophantineSet.image_mul_left_of_isLeftRegular hw,
    (Finset.card_image_of_injective S hw).trans hS.card_eq⟩

/-- Scaling an explicit 4-element ring $D(n)$-quadruple $\{a_1, a_2, a_3, a_4\}$ by a left-regular
element $w \in R$ yields the ring $D(w^2 n)$-quadruple $\{w a_1, w a_2, w a_3, w a_4\}$. -/
theorem IsRingDiophantineTuple.quadruple_mul_left_of_isLeftRegular {a₁ a₂ a₃ a₄ n w : R}
    (hS : IsRingDiophantineTuple ({a₁, a₂, a₃, a₄} : Finset R) n 4) (hw : IsLeftRegular w) :
    IsRingDiophantineTuple ({w * a₁, w * a₂, w * a₃, w * a₄} : Finset R) (w ^ 2 * n) 4 := by
  simpa using hS.image_mul_left_of_isLeftRegular hw

/-- Universal Euler-type quadruple completion in a commutative ring $R$: if $ab + n = r^2$,
$3n = (a + 2r + \alpha)(a + 2r - \alpha)$, and the four elements
$(a, b, a + b + 2r, a + 4b + 4r)$ are nonzero and pairwise distinct, then
$\{a, b, a + b + 2r, a + 4b + 4r\}$ is a ring $D(n)$-quadruple. -/
theorem isRingDiophantineTuple_eulerQuadruple {a b r α n : R}
    (hr : a * b + n = r ^ 2)
    (h3n : 3 * n = (a + 2 * r + α) * (a + 2 * r - α))
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : a + b + 2 * r ≠ 0) (hd : a + 4 * b + 4 * r ≠ 0)
    (hab : a ≠ b) (hac : a ≠ a + b + 2 * r) (had : a ≠ a + 4 * b + 4 * r)
    (hbc : b ≠ a + b + 2 * r) (hbd : b ≠ a + 4 * b + 4 * r)
    (hcd : a + b + 2 * r ≠ a + 4 * b + 4 * r) :
    IsRingDiophantineTuple ({a, b, a + b + 2 * r, a + 4 * b + 4 * r} : Finset R) n 4 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := eulerQuadruple_sq_identities hr h3n
  exact isRingDiophantineTuple_quadruple_iff.mpr
    ⟨ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd,
      ⟨r, by rw [h₁, sq]⟩, ⟨a + r, by rw [h₂, sq]⟩, ⟨α, by rw [h₄, sq]⟩,
      ⟨b + r, by rw [h₃, sq]⟩, ⟨2 * b + r, by rw [h₅, sq]⟩,
      ⟨a + 2 * b + 3 * r, by rw [h₆, sq]⟩⟩

end DecidableEq

section IsDomain

variable {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]

/-- In an integral domain $R$, scaling a ring $D(n)$-set $S$ by any nonzero element $w \ne 0$
produces a ring $D(w^2 n)$-set. -/
theorem IsRingDiophantineSet.image_mul_left {S : Finset R} {n w : R}
    (hS : IsRingDiophantineSet S n) (hw : w ≠ 0) :
    IsRingDiophantineSet (S.image (w * ·)) (w ^ 2 * n) :=
  hS.image_mul_left_of_isLeftRegular (IsRegular.of_ne_zero hw).left

/-- In an integral domain $R$, scaling a ring $D(n)$-$m$-tuple $S$ by any nonzero element $w \ne 0$
produces a ring $D(w^2 n)$-$m$-tuple. -/
theorem IsRingDiophantineTuple.image_mul_left {S : Finset R} {n w : R} {m : ℕ}
    (hS : IsRingDiophantineTuple S n m) (hw : w ≠ 0) :
    IsRingDiophantineTuple (S.image (w * ·)) (w ^ 2 * n) m :=
  hS.image_mul_left_of_isLeftRegular (IsRegular.of_ne_zero hw).left

/-- In an integral domain $R$, scaling a 4-element ring $D(n)$-quadruple $\{a_1, a_2, a_3, a_4\}$
by any nonzero element $w \ne 0$ yields the ring $D(w^2 n)$-quadruple
$\{w a_1, w a_2, w a_3, w a_4\}$. -/
theorem IsRingDiophantineTuple.quadruple_mul_left {a₁ a₂ a₃ a₄ n w : R}
    (hS : IsRingDiophantineTuple ({a₁, a₂, a₃, a₄} : Finset R) n 4) (hw : w ≠ 0) :
    IsRingDiophantineTuple ({w * a₁, w * a₂, w * a₃, w * a₄} : Finset R) (w ^ 2 * n) 4 :=
  hS.quadruple_mul_left_of_isLeftRegular (IsRegular.of_ne_zero hw).left

end IsDomain

/-! ### Bridge from classical `Finset ℕ` $D(n)$-tuples and concrete witnesses in $\mathbb{Z}$ -/

/-- Casting every element of a positive-integer $D(n)$-set (`Finset ℕ`) into $\mathbb{Z}$ produces
a ring $D(n)$-set in $\mathbb{Z}$. -/
theorem IsDiophantineSet.isRingDiophantineSet_image_natCast {S : Finset ℕ} {n : ℤ}
    (hS : IsDiophantineSet S n) :
    IsRingDiophantineSet (S.image (Nat.cast : ℕ → ℤ)) n := by
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact Nat.cast_ne_zero.mpr (hS.ne_zero ha)
  · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    exact hS.isSquare_of_ne ha hb (fun hab ↦ hxy (congrArg Nat.cast hab))

/-- Casting every element of a positive-integer $D(n)$-$m$-tuple (`Finset ℕ`) into $\mathbb{Z}$
produces a ring $D(n)$-$m$-tuple in $\mathbb{Z}$. -/
theorem IsDiophantineTuple.isRingDiophantineTuple_image_natCast {S : Finset ℕ} {n : ℤ} {m : ℕ}
    (hS : IsDiophantineTuple S n m) :
    IsRingDiophantineTuple (S.image (Nat.cast : ℕ → ℤ)) n m :=
  ⟨hS.isDiophantineSet.isRingDiophantineSet_image_natCast,
    (Finset.card_image_of_injective S Nat.cast_injective).trans hS.card_eq⟩

/-- Positive witness in $\mathbb{Z}$: Fermat's set $\{1, 3, 8, 120\}$ is a ring $D(1)$-quadruple in
$\mathbb{Z}$. -/
theorem isRingDiophantineTuple_fermat_int :
    IsRingDiophantineTuple ({1, 3, 8, 120} : Finset ℤ) 1 4 := by
  simpa using isDiophantineTuple_fermat.isRingDiophantineTuple_image_natCast

/-- Negative witness in $\mathbb{Z}$: $\{1, 2, 3, 4\}$ is not a ring $D(1)$-quadruple in
$\mathbb{Z}$ because $1 \cdot 2 + 1 = 3$ is not an integer square. -/
theorem not_isRingDiophantineTuple_one_two_three_four_int :
    ¬ IsRingDiophantineTuple ({1, 2, 3, 4} : Finset ℤ) 1 4 := by
  intro h
  rcases h.isSquare_of_ne (a := 1) (b := 2) (by decide) (by decide) (by decide) with ⟨r, hr⟩
  have hmod : (r * r) % 4 = 3 := by rw [← hr]; decide
  rcases (by omega : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3) with hr4 | hr4 | hr4 | hr4 <;>
    rw [Int.mul_emod, hr4] at hmod <;> omega

/-- Concrete witness for `PaperLib.Finset.isRingDiophantineTuple_eulerQuadruple` at
$(a, b, r, \alpha, n) = (1, 6, 5, 8, 19)$: $\{1, 6, 17, 45\}$ is a ring $D(19)$-quadruple in
$\mathbb{Z}$. -/
private theorem isRingDiophantineTuple_euler_witness_int :
    IsRingDiophantineTuple ({1, 6, 17, 45} : Finset ℤ) 19 4 := by
  simpa using isRingDiophantineTuple_eulerQuadruple
    (a := (1 : ℤ)) (b := 6) (r := 5) (α := 8) (n := 19)
    (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end PaperLib.Finset

/-! ### Differences of two squares and the Franušić–Jadrijević property -/

namespace PaperLib.Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- An element $n$ of a commutative ring $R$ is a difference of two squares if
$n = \alpha^2 - \beta^2$ for some $\alpha, \beta \in R$. -/
@[expose]
def IsDiffOfSquares (n : R) : Prop :=
  ∃ α β : R, n = α ^ 2 - β ^ 2

/-- Defining formula for `PaperLib.Ring.IsDiffOfSquares`. -/
theorem isDiffOfSquares_def (n : R) :
    IsDiffOfSquares n = (∃ α β : R, n = α ^ 2 - β ^ 2) :=
  rfl

/-- Unfolding characterization of `PaperLib.Ring.IsDiffOfSquares`. -/
@[grind =]
theorem isDiffOfSquares_iff {n : R} :
    IsDiffOfSquares n ↔ ∃ α β : R, n = α ^ 2 - β ^ 2 :=
  Iff.rfl

/-- Zero is a difference of two squares in every commutative ring ($0 = 0^2 - 0^2$). -/
@[simp]
theorem IsDiffOfSquares.zero : IsDiffOfSquares (0 : R) :=
  ⟨0, 0, by simp⟩

/-- If $n$ is a difference of two squares in $R$, then $-n$ is also a difference of two squares in
$R$ ($-(\alpha^2 - \beta^2) = \beta^2 - \alpha^2$). -/
theorem IsDiffOfSquares.neg {n : R} (h : IsDiffOfSquares n) : IsDiffOfSquares (-n) := by
  rcases h with ⟨α, β, rfl⟩
  exact ⟨β, α, by ring⟩

/-- Scaling a difference of two squares $n = \alpha^2 - \beta^2$ by any square $w^2$ preserves
`PaperLib.Ring.IsDiffOfSquares` ($w^2 n = (w \alpha)^2 - (w \beta)^2$). -/
theorem IsDiffOfSquares.mul_sq {n : R} (h : IsDiffOfSquares n) (w : R) :
    IsDiffOfSquares (w ^ 2 * n) := by
  rcases h with ⟨α, β, rfl⟩
  exact ⟨w * α, w * β, by ring⟩

end CommRing

/-- A commutative ring $R$ satisfies the Franušić–Jadrijević property if there are only finitely
many nonzero elements $n \in R \setminus \{0\}$ for which the existence of a ring $D(n)$-quadruple
in $R$ is not equivalent to $n$ being a difference of two squares in $R$. -/
@[expose]
def HasFranusicJadrijevicProperty (R : Type*) [CommRing R] : Prop :=
  {n : R | n ≠ 0 ∧
    ¬ ((∃ S : Finset R, PaperLib.Finset.IsRingDiophantineTuple S n 4) ↔
      IsDiffOfSquares n)}.Finite

/-- Defining formula for `PaperLib.Ring.HasFranusicJadrijevicProperty`. -/
theorem hasFranusicJadrijevicProperty_def (R : Type*) [CommRing R] :
    HasFranusicJadrijevicProperty R =
      {n : R | n ≠ 0 ∧
        ¬ ((∃ S : Finset R, PaperLib.Finset.IsRingDiophantineTuple S n 4) ↔
          IsDiffOfSquares n)}.Finite :=
  rfl

section FranusicJadrijevic

variable {R : Type*} [CommRing R]

/-- Unfolding characterization of `PaperLib.Ring.HasFranusicJadrijevicProperty`. -/
@[grind =]
theorem hasFranusicJadrijevicProperty_iff :
    HasFranusicJadrijevicProperty R ↔
      {n : R | n ≠ 0 ∧
        ¬ ((∃ S : Finset R, PaperLib.Finset.IsRingDiophantineTuple S n 4) ↔
          IsDiffOfSquares n)}.Finite :=
  Iff.rfl

/-- Every finite commutative ring trivially satisfies
`PaperLib.Ring.HasFranusicJadrijevicProperty`. -/
theorem hasFranusicJadrijevicProperty_of_finite [Finite R] : HasFranusicJadrijevicProperty R :=
  Set.toFinite _

/-- Infinitary refutation criterion: if infinitely many nonzero elements $n \in R \setminus \{0\}$
admit a ring $D(n)$-quadruple in $R$ yet are not differences of two squares in $R$, then
`PaperLib.Ring.HasFranusicJadrijevicProperty R` fails. -/
theorem not_hasFranusicJadrijevicProperty_of_infinite
    (h : {n : R | n ≠ 0 ∧ (∃ S : Finset R, PaperLib.Finset.IsRingDiophantineTuple S n 4) ∧
      ¬ IsDiffOfSquares n}.Infinite) :
    ¬ HasFranusicJadrijevicProperty R := by
  rw [hasFranusicJadrijevicProperty_iff]
  intro hfin
  exact h (hfin.subset fun _ hn ↦ ⟨hn.1, fun hiff ↦ hn.2.2 (hiff.mp hn.2.1)⟩)

end FranusicJadrijevic

end PaperLib.Ring

/-! ### Integer differences of two squares and conic–hyperbola finiteness -/

namespace PaperLib.Int

private lemma sq_emod_four_eq_zero_or_one (z : ℤ) : z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
  rw [sq, Int.mul_emod]
  rcases (by omega : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3) with h | h | h | h <;>
    rw [h] <;> decide

/-- An integer $n \in \mathbb{Z}$ is a difference of two integer squares if and only if
$n \bmod 4 \ne 2$. -/
theorem isDiffOfSquares_iff {n : ℤ} : PaperLib.Ring.IsDiffOfSquares n ↔ n % 4 ≠ 2 := by
  refine ⟨?_, fun hn ↦ ?_⟩
  · rintro ⟨α, β, rfl⟩ hmod
    have hα := sq_emod_four_eq_zero_or_one α
    have hβ := sq_emod_four_eq_zero_or_one β
    omega
  · let q : ℤ := n / 4
    have hdiv : 4 * q + n % 4 = n := by omega
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 3) with h0 | h1 | h3
    · refine ⟨q + 1, q - 1, ?_⟩
      have hn0 : n = 4 * q := by omega
      rw [hn0]; ring
    · refine ⟨2 * q + 1, 2 * q, ?_⟩
      have hn1 : n = 4 * q + 1 := by omega
      rw [hn1]; ring
    · refine ⟨2 * q + 2, 2 * q + 1, ?_⟩
      have hn3 : n = 4 * q + 3 := by omega
      rw [hn3]; ring

/-- Positive check in $\mathbb{Z}$: $3 = 2^2 - 1^2$ is a difference of two integer squares. -/
theorem isDiffOfSquares_three : PaperLib.Ring.IsDiffOfSquares (3 : ℤ) := by
  rw [isDiffOfSquares_iff]; decide

/-- Negative check in $\mathbb{Z}$: $2$ is not a difference of two integer squares. -/
theorem not_isDiffOfSquares_two : ¬ PaperLib.Ring.IsDiffOfSquares (2 : ℤ) := by
  rw [isDiffOfSquares_iff]; decide

private lemma finite_prod_natAbs_le (M : ℕ) :
    {p : ℤ × ℤ | p.1.natAbs ≤ M ∧ p.2.natAbs ≤ M}.Finite := by
  let S₀ : Finset ℤ :=
    (Finset.range (M + 1)).image (Nat.cast : ℕ → ℤ) ∪
      (Finset.range (M + 1)).image fun k : ℕ ↦ -(k : ℤ)
  have hmem : ∀ z : ℤ, z.natAbs ≤ M → z ∈ S₀ := fun z hz ↦ by
    have hlt : z.natAbs ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hz)
    rcases Int.natAbs_eq z with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z.natAbs, hlt, h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z.natAbs, hlt, h.symm⟩)
  refine (S₀ ×ˢ S₀).finite_toSet.subset fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_
  exact Finset.mem_product.mpr ⟨hmem x hx, hmem y hy⟩

private lemma natAbs_le_of_mul_ne_zero {a x : ℤ} (ha : a ≠ 0) :
    x.natAbs ≤ (a * x).natAbs := by
  rw [Int.natAbs_mul]
  exact Nat.le_mul_of_pos_left x.natAbs (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha))

private lemma natAbs_le_of_dvd_ne_zero_aux {d n : ℤ} (hdvd : d ∣ n) (hn : n ≠ 0) :
    d.natAbs ≤ n.natAbs := by
  rcases hdvd with ⟨q, rfl⟩
  rw [Int.natAbs_mul]
  exact Nat.le_mul_of_pos_right d.natAbs
    (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (right_ne_zero_of_mul hn)))

private lemma natAbs_le_of_quad_eq_zero {B D E t : ℤ} (hB : B ≠ 0)
    (ht : B * t ^ 2 + D * t + E = 0) :
    t.natAbs ≤ D.natAbs + E.natAbs := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have ht_pos : 0 < t.natAbs := Int.natAbs_pos.mpr ht0
    have hB_pos : 1 ≤ B.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hB)
    have hEq : B * t ^ 2 = -(D * t + E) := by
      calc B * t ^ 2 = B * t ^ 2 + D * t + E - (D * t + E) := by ring
        _ = -(D * t + E) := by rw [ht, zero_sub]
    have hAbs : B.natAbs * (t.natAbs * t.natAbs) ≤ (D.natAbs + E.natAbs) * t.natAbs := by
      have h1 : (B * t ^ 2).natAbs = B.natAbs * (t.natAbs * t.natAbs) := by
        rw [sq, Int.natAbs_mul, Int.natAbs_mul]
      have h2 : (-(D * t + E)).natAbs ≤ D.natAbs * t.natAbs + E.natAbs := by
        rw [Int.natAbs_neg, ← Int.natAbs_mul]
        exact Int.natAbs_add_le (D * t) E
      have h3 : D.natAbs * t.natAbs + E.natAbs ≤ (D.natAbs + E.natAbs) * t.natAbs := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right E.natAbs ht_pos) _
      exact (h1 ▸ hEq ▸ h2).trans h3
    have hsq : t.natAbs * t.natAbs ≤ B.natAbs * (t.natAbs * t.natAbs) :=
      Nat.le_mul_of_pos_left _ hB_pos
    exact Nat.le_of_mul_le_mul_right (hsq.trans hAbs) ht_pos

private lemma natAbs_quad_le {A C E x : ℤ} {M : ℕ} (hx : x.natAbs ≤ M) :
    (A * x ^ 2 + C * x + E).natAbs ≤ A.natAbs * M ^ 2 + C.natAbs * M + E.natAbs := by
  have h1 : (A * x ^ 2 + C * x + E).natAbs ≤
      (A * x ^ 2).natAbs + (C * x).natAbs + E.natAbs := by
    exact (Int.natAbs_add_le (A * x ^ 2 + C * x) E).trans
      (Nat.add_le_add_right (Int.natAbs_add_le (A * x ^ 2) (C * x)) _)
  have hAx : (A * x ^ 2).natAbs ≤ A.natAbs * M ^ 2 := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 2)
  have hCx : (C * x).natAbs ≤ C.natAbs * M := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ hx
  exact h1.trans (Nat.add_le_add (Nat.add_le_add hAx hCx) le_rfl)

/-- If $a_1 a_2 b_1 \ne 0$, the simultaneous Diophantine system
$a_1 x^2 + b_1 y^2 + c_1 x + d_1 y + e_1 = 0$ and $a_2 x y + b_2 x + c_2 y + d_2 = 0$ has at most
finitely many integer solutions $(x, y) \in \mathbb{Z}^2$. -/
theorem finite_quad_hyperbola_solutions {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ : ℤ}
    (h : a₁ * a₂ * b₁ ≠ 0) :
    {p : ℤ × ℤ | a₁ * p.1 ^ 2 + b₁ * p.2 ^ 2 + c₁ * p.1 + d₁ * p.2 + e₁ = 0 ∧
      a₂ * p.1 * p.2 + b₂ * p.1 + c₂ * p.2 + d₂ = 0}.Finite := by
  have ha₁₂ : a₁ * a₂ ≠ 0 := left_ne_zero_of_mul h
  have hb₁ : b₁ ≠ 0 := right_ne_zero_of_mul h
  have ha₁ : a₁ ≠ 0 := left_ne_zero_of_mul ha₁₂
  have ha₂ : a₂ ≠ 0 := right_ne_zero_of_mul ha₁₂
  let Δ : ℤ := b₂ * c₂ - a₂ * d₂
  let Mx : ℕ := Δ.natAbs + c₂.natAbs +
    (c₁.natAbs + (b₁.natAbs * b₂.natAbs ^ 2 + d₁.natAbs * b₂.natAbs + e₁.natAbs))
  let My : ℕ := Δ.natAbs + b₂.natAbs +
    (d₁.natAbs + (a₁.natAbs * c₂.natAbs ^ 2 + c₁.natAbs * c₂.natAbs + e₁.natAbs))
  let M : ℕ := max Mx My
  refine (finite_prod_natAbs_le M).subset fun ⟨x, y⟩ ⟨h1, h2⟩ ↦ ?_
  have hprod : (a₂ * x + c₂) * (a₂ * y + b₂) = Δ := by
    calc (a₂ * x + c₂) * (a₂ * y + b₂)
      _ = a₂ * (a₂ * x * y + b₂ * x + c₂ * y + d₂) + (b₂ * c₂ - a₂ * d₂) := by ring
      _ = Δ := by rw [h2]; ring
  by_cases hΔ : Δ = 0
  · rw [hΔ] at hprod
    rcases mul_eq_zero.mp hprod with hx0 | hy0
    · have hx_le : x.natAbs ≤ c₂.natAbs := by
        have hax : a₂ * x = -c₂ := by omega
        exact (natAbs_le_of_mul_ne_zero ha₂).trans (by rw [hax, Int.natAbs_neg])
      have hy_eq : b₁ * y ^ 2 + d₁ * y + (a₁ * x ^ 2 + c₁ * x + e₁) = 0 := by
        calc b₁ * y ^ 2 + d₁ * y + (a₁ * x ^ 2 + c₁ * x + e₁)
          _ = a₁ * x ^ 2 + b₁ * y ^ 2 + c₁ * x + d₁ * y + e₁ := by ring
          _ = 0 := h1
      have hy_le : y.natAbs ≤ d₁.natAbs +
          (a₁.natAbs * c₂.natAbs ^ 2 + c₁.natAbs * c₂.natAbs + e₁.natAbs) :=
        (natAbs_le_of_quad_eq_zero hb₁ hy_eq).trans
          (Nat.add_le_add_left (natAbs_quad_le hx_le) _)
      exact ⟨(hx_le.trans (by dsimp only [Mx]; omega)).trans (le_max_left Mx My),
        (hy_le.trans (by dsimp only [My]; omega)).trans (le_max_right Mx My)⟩
    · have hy_le : y.natAbs ≤ b₂.natAbs := by
        have hay : a₂ * y = -b₂ := by omega
        exact (natAbs_le_of_mul_ne_zero ha₂).trans (by rw [hay, Int.natAbs_neg])
      have hx_eq : a₁ * x ^ 2 + c₁ * x + (b₁ * y ^ 2 + d₁ * y + e₁) = 0 := by
        calc a₁ * x ^ 2 + c₁ * x + (b₁ * y ^ 2 + d₁ * y + e₁)
          _ = a₁ * x ^ 2 + b₁ * y ^ 2 + c₁ * x + d₁ * y + e₁ := by ring
          _ = 0 := h1
      have hx_le : x.natAbs ≤ c₁.natAbs +
          (b₁.natAbs * b₂.natAbs ^ 2 + d₁.natAbs * b₂.natAbs + e₁.natAbs) :=
        (natAbs_le_of_quad_eq_zero ha₁ hx_eq).trans
          (Nat.add_le_add_left (natAbs_quad_le hy_le) _)
      exact ⟨(hx_le.trans (by dsimp only [Mx]; omega)).trans (le_max_left Mx My),
        (hy_le.trans (by dsimp only [My]; omega)).trans (le_max_right Mx My)⟩
  · have hx_dvd : (a₂ * x + c₂).natAbs ≤ Δ.natAbs :=
      natAbs_le_of_dvd_ne_zero_aux ⟨a₂ * y + b₂, hprod.symm⟩ hΔ
    have hy_dvd : (a₂ * y + b₂).natAbs ≤ Δ.natAbs :=
      natAbs_le_of_dvd_ne_zero_aux ⟨a₂ * x + c₂, by rw [← hprod, mul_comm]⟩ hΔ
    have hx_le : x.natAbs ≤ Δ.natAbs + c₂.natAbs := by
      refine (natAbs_le_of_mul_ne_zero ha₂).trans ?_
      have hsub : a₂ * x = (a₂ * x + c₂) + (-c₂) := by ring
      rw [hsub]
      exact (Int.natAbs_add_le _ _).trans
        (by rw [Int.natAbs_neg]; exact Nat.add_le_add_right hx_dvd _)
    have hy_le : y.natAbs ≤ Δ.natAbs + b₂.natAbs := by
      refine (natAbs_le_of_mul_ne_zero ha₂).trans ?_
      have hsub : a₂ * y = (a₂ * y + b₂) + (-b₂) := by ring
      rw [hsub]
      exact (Int.natAbs_add_le _ _).trans
        (by rw [Int.natAbs_neg]; exact Nat.add_le_add_right hy_dvd _)
    exact ⟨(hx_le.trans (by dsimp only [Mx]; omega)).trans (le_max_left Mx My),
      (hy_le.trans (by dsimp only [My]; omega)).trans (le_max_right Mx My)⟩

/-- Factored-hypothesis form of `PaperLib.Int.finite_quad_hyperbola_solutions` under $a_1 \ne 0$,
$a_2 \ne 0$, and $b_1 \ne 0$. -/
theorem finite_quad_hyperbola_solutions_of_ne_zero {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ : ℤ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) :
    {p : ℤ × ℤ | a₁ * p.1 ^ 2 + b₁ * p.2 ^ 2 + c₁ * p.1 + d₁ * p.2 + e₁ = 0 ∧
      a₂ * p.1 * p.2 + b₂ * p.1 + c₂ * p.2 + d₂ = 0}.Finite :=
  finite_quad_hyperbola_solutions (mul_ne_zero (mul_ne_zero ha₁ ha₂) hb₁)

/-- Sharpness of `a₁ * a₂ * b₁ ≠ 0` in `PaperLib.Int.finite_quad_hyperbola_solutions`: when
$b_1 = 0$ (with $a_1 = a_2 = 1$ and remaining coefficients $0$), $(0, y)$ solves
$1 \cdot x^2 + 0 \cdot y^2 = 0$ and $1 \cdot x y = 0$ for every $y \in \mathbb{Z}$, yielding
infinitely many solutions. -/
theorem infinite_quad_hyperbola_solutions_zero_b₁ :
    {p : ℤ × ℤ | (1 : ℤ) * p.1 ^ 2 + 0 * p.2 ^ 2 = 0 ∧ (1 : ℤ) * p.1 * p.2 = 0}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun y : ℤ ↦ ((0 : ℤ), y))
    (fun _ _ h ↦ (Prod.mk.inj h).2) fun y ↦ ?_
  simp

end PaperLib.Int
