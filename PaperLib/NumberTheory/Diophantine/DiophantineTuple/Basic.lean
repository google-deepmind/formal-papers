module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Tactic.Ring

/-!
# Diophantine $m$-Tuples, Regular Extensions, and Brown's Congruence Obstruction

This module develops the foundational arithmetic theory of Diophantine sets and Diophantine
$m$-tuples with property $D(n)$ ($n \in \mathbb{Z}$) on finite subsets $S \subseteq \mathbb{N}$ of
positive integers. A finite set $S$ of positive integers has property $D(n)$ if $ab + n$ is an
integer square for all distinct $a, b \in S$, and is a $D(n)$-$m$-tuple if additionally
$|S| = m$.

We establish subset heredity, structural characterizations for cardinalities $0 \le m \le 4$, and
invariance under positive integer scaling $S \mapsto k \cdot S$ ($D(n) \leftrightarrow D(k^2 n)$),
Euler's regular pair-to-triple extension $c = a + b + 2r$ showing that every $D(n)$-pair extends to
a $D(n)$-triple and that infinitely many $D(n)$-pairs and $D(n)$-triples exist for every
$n \in \mathbb{Z}$, the Arkin--Hoggatt--Bergum regular triple-to-quadruple extension
$d = a + b + c + 2abc + 2rst$ for $D(1)$-triples together with Fermat's quadruple
$\{1, 3, 8, 120\}$ and infinitely many $D(m^2)$-quadruples for every $m > 0$, and Brown's
congruence obstruction ruling out $D(n)$-quadruples whenever $n \equiv 2 \pmod{4}$ and establishing
$\max\{|S| : S \text{ is a } D(n)\text{-set}\} = 3$ (with witness $\{1, 2, 7\}$ at $n = 2$).

## Main declarations

- `PaperLib.Finset.IsDiophantineSet`, `PaperLib.Finset.isDiophantineSet_def`,
  `PaperLib.Finset.isDiophantineSet_iff`, `PaperLib.Finset.IsDiophantineSet.pos`,
  `PaperLib.Finset.IsDiophantineSet.ne_zero`, `PaperLib.Finset.IsDiophantineSet.zero_notMem`,
  `PaperLib.Finset.IsDiophantineSet.pairwise`, `PaperLib.Finset.IsDiophantineSet.isSquare_of_ne`,
  `PaperLib.Finset.isDiophantineSet_iff_exists_nat_sq`,
  `PaperLib.Finset.IsDiophantineSet.exists_nat_sq_of_ne`,
  `PaperLib.Finset.IsDiophantineSet.exists_nat_sq_natCast_of_ne`:
  Diophantine sets with property $D(n)$ on `Finset ℕ` and square-witness characterizations.
- `PaperLib.Finset.IsDiophantineTuple`, `PaperLib.Finset.isDiophantineTuple_def`,
  `PaperLib.Finset.isDiophantineTuple_iff`, `PaperLib.Finset.IsDiophantineTuple.isDiophantineSet`,
  `PaperLib.Finset.IsDiophantineTuple.card_eq`, `PaperLib.Finset.IsDiophantineTuple.pos`,
  `PaperLib.Finset.IsDiophantineTuple.zero_notMem`,
  `PaperLib.Finset.IsDiophantineTuple.isSquare_of_ne`,
  `PaperLib.Finset.IsDiophantineTuple.exists_nat_sq_of_ne`:
  Diophantine $m$-tuples with property $D(n)$.
- `PaperLib.Finset.isDiophantineSet_empty`, `PaperLib.Finset.isDiophantineSet_singleton`,
  `PaperLib.Finset.IsDiophantineSet.mono`, `PaperLib.Finset.IsDiophantineSet.erase`,
  `PaperLib.Finset.IsDiophantineSet.isDiophantineTuple_card`,
  `PaperLib.Finset.IsDiophantineTuple.mono_card`,
  `PaperLib.Finset.IsDiophantineTuple.exists_subset_isDiophantineTuple`,
  `PaperLib.Finset.not_exists_isDiophantineTuple_of_le`,
  `PaperLib.Finset.isDiophantineSet_insert`, `PaperLib.Finset.isDiophantineSet_pair`,
  `PaperLib.Finset.isDiophantineTuple_empty`, `PaperLib.Finset.isDiophantineTuple_zero_right`,
  `PaperLib.Finset.isDiophantineTuple_insert_succ_iff`,
  `PaperLib.Finset.isDiophantineTuple_singleton_iff`,
  `PaperLib.Finset.isDiophantineTuple_pair_iff`,
  `PaperLib.Finset.isDiophantineTuple_triple_iff`,
  `PaperLib.Finset.isDiophantineTuple_quadruple_iff`,
  `PaperLib.Finset.IsDiophantineSet.image_mul_left`,
  `PaperLib.Finset.isDiophantineSet_image_mul_left_iff`,
  `PaperLib.Finset.IsDiophantineTuple.image_mul_left`,
  `PaperLib.Finset.isDiophantineTuple_image_mul_left_iff`:
  subset heredity, structural API, small-tuple characterizations, and positive-integer scaling.
- `PaperLib.Finset.max_lt_euler_triple`, `PaperLib.Finset.mul_euler_triple_add_eq_sq_left`,
  `PaperLib.Finset.mul_euler_triple_add_eq_sq_right`,
  `PaperLib.Finset.isDiophantineTuple_euler_triple`,
  `PaperLib.Finset.IsDiophantineTuple.exists_superset_triple`,
  `PaperLib.Finset.isDiophantineTuple_one_sq_sub`,
  `PaperLib.Finset.infinite_isDiophantineTuple_pair`,
  `PaperLib.Finset.exists_isDiophantineTuple_three`,
  `PaperLib.Finset.infinite_isDiophantineTuple_triple`:
  Euler's regular pair-to-triple extension, explicit square completions, and infinitude of
  $D(n)$-pairs and $D(n)$-triples for every $n \in \mathbb{Z}$.
- `PaperLib.Finset.isDiophantineTuple_arkin_hoggatt_bergum`,
  `PaperLib.Finset.IsDiophantineTuple.exists_superset_quadruple_one`,
  `PaperLib.Finset.isDiophantineTuple_fermat`,
  `PaperLib.Finset.isDiophantineTuple_quadruple_family`,
  `PaperLib.Finset.infinite_isDiophantineTuple_quadruple_one`,
  `PaperLib.Finset.infinite_isDiophantineTuple_quadruple_sq`:
  the Arkin--Hoggatt--Bergum regular $D(1)$-quadruple extension, Fermat's quadruple
  $\{1, 3, 8, 120\}$, and infinite families of $D(m^2)$-quadruples.
- `PaperLib.Finset.not_isDiophantineTuple_four_of_emod_four_eq_two`,
  `PaperLib.Finset.not_isDiophantineTuple_four_of_modEq_four`,
  `PaperLib.Finset.IsDiophantineSet.card_le_three_of_emod_four_eq_two`,
  `PaperLib.Finset.IsDiophantineSet.card_le_three_of_modEq_four`,
  `PaperLib.Finset.not_isDiophantineTuple_of_emod_four_eq_two`,
  `PaperLib.Finset.not_isDiophantineTuple_of_modEq_four`,
  `PaperLib.Finset.isDiophantineTuple_one_two_seven`,
  `PaperLib.Finset.isGreatest_card_isDiophantineSet_of_emod_four_eq_two`,
  `PaperLib.Finset.isGreatest_card_isDiophantineSet_of_modEq_four`:
  Brown's modulo-$4$ congruence obstruction, sharpness witness $\{1, 2, 7\}$ for $D(2)$, and
  maximum $D(n)$-set cardinality $3$ whenever $n \equiv 2 \pmod{4}$.

## References

* Marija Bliznac Trebješanin, *On Diophantine triples containing a triangular number*,
  arXiv:2510.26617 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Finset

/-! ### Core definitions and square-witness characterizations -/

private lemma isSquare_int_iff_exists_nat_sq {z : ℤ} :
    IsSquare z ↔ ∃ r : ℕ, z = (r : ℤ) ^ 2 := by
  refine ⟨?_, fun ⟨r, hr⟩ ↦ ⟨(r : ℤ), by rw [hr]; ring⟩⟩
  rintro ⟨k, rfl⟩
  cases k with
  | ofNat m =>
    refine ⟨m, ?_⟩
    change (m : ℤ) * m = (m : ℤ) ^ 2
    ring
  | negSucc m =>
    refine ⟨m + 1, ?_⟩
    rw [Int.negSucc_eq]
    push_cast
    ring

/-- A finite set $S \subseteq \mathbb{N}$ is a Diophantine set with property $D(n)$
($n \in \mathbb{Z}$) if every element of $S$ is positive and
$(a : \mathbb{Z})(b : \mathbb{Z}) + n$ is an integer square for all distinct $a, b \in S$. -/
@[expose]
def IsDiophantineSet (S : Finset ℕ) (n : ℤ) : Prop :=
  (∀ a ∈ S, 0 < a) ∧ (S : Set ℕ).Pairwise fun a b ↦ IsSquare ((a : ℤ) * (b : ℤ) + n)

/-- Defining formula for `PaperLib.Finset.IsDiophantineSet`. -/
theorem isDiophantineSet_def (S : Finset ℕ) (n : ℤ) :
    IsDiophantineSet S n =
      ((∀ a ∈ S, 0 < a) ∧ (S : Set ℕ).Pairwise fun a b ↦ IsSquare ((a : ℤ) * (b : ℤ) + n)) :=
  rfl

/-- Unfolding characterization of `PaperLib.Finset.IsDiophantineSet`. -/
@[grind =]
theorem isDiophantineSet_iff {S : Finset ℕ} {n : ℤ} :
    IsDiophantineSet S n ↔
      (∀ a ∈ S, 0 < a) ∧ (S : Set ℕ).Pairwise fun a b ↦ IsSquare ((a : ℤ) * (b : ℤ) + n) :=
  Iff.rfl

/-- Every element of a $D(n)$-set is strictly positive. -/
theorem IsDiophantineSet.pos {S : Finset ℕ} {n : ℤ} (h : IsDiophantineSet S n) {a : ℕ}
    (ha : a ∈ S) : 0 < a :=
  h.1 a ha

/-- Every element of a $D(n)$-set is nonzero. -/
theorem IsDiophantineSet.ne_zero {S : Finset ℕ} {n : ℤ} (h : IsDiophantineSet S n) {a : ℕ}
    (ha : a ∈ S) : a ≠ 0 :=
  (h.pos ha).ne'

/-- Zero never belongs to a $D(n)$-set. -/
theorem IsDiophantineSet.zero_notMem {S : Finset ℕ} {n : ℤ} (h : IsDiophantineSet S n) :
    0 ∉ S :=
  fun h0 ↦ Nat.lt_irrefl 0 (h.pos h0)

/-- Pairwise squareness condition extracted from `PaperLib.Finset.IsDiophantineSet`. -/
theorem IsDiophantineSet.pairwise {S : Finset ℕ} {n : ℤ} (h : IsDiophantineSet S n) :
    (S : Set ℕ).Pairwise fun a b ↦ IsSquare ((a : ℤ) * (b : ℤ) + n) :=
  h.2

/-- Distinct elements $a, b$ of a $D(n)$-set satisfy `IsSquare ((a : ℤ) * (b : ℤ) + n)`. -/
theorem IsDiophantineSet.isSquare_of_ne {S : Finset ℕ} {n : ℤ} (h : IsDiophantineSet S n)
    {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    IsSquare ((a : ℤ) * (b : ℤ) + n) :=
  h.2 ha hb hab

/-- Characterization of `PaperLib.Finset.IsDiophantineSet` via nonnegative integer square roots
$r \in \mathbb{N}$ satisfying $(a : \mathbb{Z})(b : \mathbb{Z}) + n = r^2$. -/
theorem isDiophantineSet_iff_exists_nat_sq {S : Finset ℕ} {n : ℤ} :
    IsDiophantineSet S n ↔
      (∀ a ∈ S, 0 < a) ∧
        (S : Set ℕ).Pairwise fun a b ↦ ∃ r : ℕ, (a : ℤ) * (b : ℤ) + n = (r : ℤ) ^ 2 := by
  rw [isDiophantineSet_def]
  refine and_congr_right' ⟨fun h a ha b hb hab ↦ ?_, fun h a ha b hb hab ↦ ?_⟩
  · exact isSquare_int_iff_exists_nat_sq.mp (h ha hb hab)
  · exact isSquare_int_iff_exists_nat_sq.mpr (h ha hb hab)

/-- Distinct elements $a, b$ of a $D(n)$-set admit $r \in \mathbb{N}$ with
$(a : \mathbb{Z})(b : \mathbb{Z}) + n = (r : \mathbb{Z})^2$. -/
theorem IsDiophantineSet.exists_nat_sq_of_ne {S : Finset ℕ} {n : ℤ} (h : IsDiophantineSet S n)
    {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃ r : ℕ, (a : ℤ) * (b : ℤ) + n = (r : ℤ) ^ 2 :=
  isSquare_int_iff_exists_nat_sq.mp (h.isSquare_of_ne ha hb hab)

/-- For $k \in \mathbb{N}$, distinct elements $a, b$ of a $D(k)$-set admit $r \in \mathbb{N}$ with
$ab + k = r^2$ in $\mathbb{N}$. -/
theorem IsDiophantineSet.exists_nat_sq_natCast_of_ne {S : Finset ℕ} {k : ℕ}
    (h : IsDiophantineSet S k) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃ r : ℕ, a * b + k = r ^ 2 := by
  obtain ⟨r, hr⟩ := h.exists_nat_sq_of_ne ha hb hab
  exact ⟨r, by exact_mod_cast hr⟩

/-- A finite set $S \subseteq \mathbb{N}$ is a Diophantine $m$-tuple with property $D(n)$
(a $D(n)$-$m$-tuple) if $S$ is a $D(n)$-set of cardinality $m$. -/
@[expose]
def IsDiophantineTuple (S : Finset ℕ) (n : ℤ) (m : ℕ) : Prop :=
  IsDiophantineSet S n ∧ S.card = m

/-- Defining formula for `PaperLib.Finset.IsDiophantineTuple`. -/
theorem isDiophantineTuple_def (S : Finset ℕ) (n : ℤ) (m : ℕ) :
    IsDiophantineTuple S n m = (IsDiophantineSet S n ∧ S.card = m) :=
  rfl

/-- Unfolding characterization of `PaperLib.Finset.IsDiophantineTuple`. -/
@[grind =]
theorem isDiophantineTuple_iff {S : Finset ℕ} {n : ℤ} {m : ℕ} :
    IsDiophantineTuple S n m ↔ IsDiophantineSet S n ∧ S.card = m :=
  Iff.rfl

/-- Underlying `PaperLib.Finset.IsDiophantineSet` of a $D(n)$-$m$-tuple. -/
theorem IsDiophantineTuple.isDiophantineSet {S : Finset ℕ} {n : ℤ} {m : ℕ}
    (h : IsDiophantineTuple S n m) : IsDiophantineSet S n :=
  h.1

/-- Cardinality equality `S.card = m` of a $D(n)$-$m$-tuple. -/
theorem IsDiophantineTuple.card_eq {S : Finset ℕ} {n : ℤ} {m : ℕ}
    (h : IsDiophantineTuple S n m) : S.card = m :=
  h.2

/-- Every element of a $D(n)$-$m$-tuple is strictly positive. -/
theorem IsDiophantineTuple.pos {S : Finset ℕ} {n : ℤ} {m : ℕ}
    (h : IsDiophantineTuple S n m) {a : ℕ} (ha : a ∈ S) : 0 < a :=
  h.isDiophantineSet.pos ha

/-- Zero never belongs to a $D(n)$-$m$-tuple. -/
theorem IsDiophantineTuple.zero_notMem {S : Finset ℕ} {n : ℤ} {m : ℕ}
    (h : IsDiophantineTuple S n m) : 0 ∉ S :=
  h.isDiophantineSet.zero_notMem

/-- Distinct elements $a, b$ of a $D(n)$-$m$-tuple satisfy `IsSquare ((a : ℤ) * (b : ℤ) + n)`. -/
theorem IsDiophantineTuple.isSquare_of_ne {S : Finset ℕ} {n : ℤ} {m : ℕ}
    (h : IsDiophantineTuple S n m) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    IsSquare ((a : ℤ) * (b : ℤ) + n) :=
  h.isDiophantineSet.isSquare_of_ne ha hb hab

/-- Distinct elements $a, b$ of a $D(n)$-$m$-tuple admit $r \in \mathbb{N}$ with
$(a : \mathbb{Z})(b : \mathbb{Z}) + n = (r : \mathbb{Z})^2$. -/
theorem IsDiophantineTuple.exists_nat_sq_of_ne {S : Finset ℕ} {n : ℤ} {m : ℕ}
    (h : IsDiophantineTuple S n m) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃ r : ℕ, (a : ℤ) * (b : ℤ) + n = (r : ℤ) ^ 2 :=
  h.isDiophantineSet.exists_nat_sq_of_ne ha hb hab

/-! ### Structural properties, small tuples, and positive scaling -/

/-- The empty set is vacuously a $D(n)$-set for every $n \in \mathbb{Z}$. -/
@[simp]
theorem isDiophantineSet_empty (n : ℤ) : IsDiophantineSet (∅ : Finset ℕ) n := by
  simp [isDiophantineSet_def]

/-- A singleton $\{a\}$ is a $D(n)$-set if and only if $0 < a$. -/
@[simp, grind =]
theorem isDiophantineSet_singleton {a : ℕ} {n : ℤ} :
    IsDiophantineSet ({a} : Finset ℕ) n ↔ 0 < a := by
  simp [isDiophantineSet_def]

/-- Downward closure of `PaperLib.Finset.IsDiophantineSet` under subset inclusion. -/
theorem IsDiophantineSet.mono {S T : Finset ℕ} {n : ℤ} (hST : S ⊆ T)
    (hT : IsDiophantineSet T n) : IsDiophantineSet S n :=
  ⟨fun a ha ↦ hT.1 a (hST ha), hT.pairwise.mono (Finset.coe_subset.mpr hST)⟩

/-- Removing an element preserves `PaperLib.Finset.IsDiophantineSet`. -/
theorem IsDiophantineSet.erase {S : Finset ℕ} {n : ℤ} (hS : IsDiophantineSet S n) (a : ℕ) :
    IsDiophantineSet (S.erase a) n :=
  hS.mono (Finset.erase_subset a S)

/-- Adjoining a fresh element $a \notin S$ preserves `PaperLib.Finset.IsDiophantineSet` if and only
if $0 < a$, $S$ is a $D(n)$-set, and $ab + n$ is a square for every $b \in S$. -/
theorem isDiophantineSet_insert {a : ℕ} {S : Finset ℕ} {n : ℤ} (ha : a ∉ S) :
    IsDiophantineSet (insert a S) n ↔
      0 < a ∧ IsDiophantineSet S n ∧ ∀ b ∈ S, IsSquare ((a : ℤ) * (b : ℤ) + n) := by
  rw [isDiophantineSet_def, isDiophantineSet_def, Finset.forall_mem_insert, Finset.coe_insert,
    Set.pairwise_insert]
  simp only [Finset.mem_coe]
  refine ⟨fun ⟨⟨ha_pos, hpos⟩, hpair, hins⟩ ↦
    ⟨ha_pos, ⟨hpos, hpair⟩, fun b hb ↦ (hins b hb (fun h ↦ ha (h ▸ hb))).1⟩, ?_⟩
  rintro ⟨ha_pos, ⟨hpos, hpair⟩, hins⟩
  refine ⟨⟨ha_pos, hpos⟩, hpair, fun b hb _ ↦ ⟨hins b hb, ?_⟩⟩
  rw [mul_comm]
  exact hins b hb

/-- For $a \ne b$, $\{a, b\}$ is a $D(n)$-set if and only if $0 < a$, $0 < b$, and $ab + n$ is an
integer square. -/
theorem isDiophantineSet_pair {a b : ℕ} {n : ℤ} (hab : a ≠ b) :
    IsDiophantineSet ({a, b} : Finset ℕ) n ↔
      0 < a ∧ 0 < b ∧ IsSquare ((a : ℤ) * (b : ℤ) + n) := by
  have ha : a ∉ ({b} : Finset ℕ) := by simpa using hab
  rw [isDiophantineSet_insert ha, isDiophantineSet_singleton]
  simp

/-- The empty set is a $D(n)$-$m$-tuple if and only if $m = 0$. -/
@[simp]
theorem isDiophantineTuple_empty {n : ℤ} {m : ℕ} :
    IsDiophantineTuple (∅ : Finset ℕ) n m ↔ m = 0 := by
  simp [isDiophantineTuple_def, eq_comm]

/-- A finite set $S$ is a $D(n)$-$0$-tuple if and only if $S = \emptyset$. -/
@[simp]
theorem isDiophantineTuple_zero_right {S : Finset ℕ} {n : ℤ} :
    IsDiophantineTuple S n 0 ↔ S = ∅ := by
  refine ⟨fun h ↦ Finset.card_eq_zero.mp h.card_eq, ?_⟩
  rintro rfl
  exact ⟨isDiophantineSet_empty n, Finset.card_empty⟩

/-- Every subset $T \subseteq S$ of a $D(n)$-set $S$ is a $D(n)$-$|T|$-tuple. -/
theorem IsDiophantineSet.isDiophantineTuple_card {S T : Finset ℕ} {n : ℤ}
    (hS : IsDiophantineSet S n) (hTS : T ⊆ S) :
    IsDiophantineTuple T n T.card :=
  ⟨hS.mono hTS, rfl⟩

/-- Every subset $T \subseteq S$ of a $D(n)$-$m$-tuple $S$ is a $D(n)$-$|T|$-tuple. -/
theorem IsDiophantineTuple.mono_card {S T : Finset ℕ} {n : ℤ} {m : ℕ}
    (hS : IsDiophantineTuple S n m) (hTS : T ⊆ S) :
    IsDiophantineTuple T n T.card :=
  hS.isDiophantineSet.isDiophantineTuple_card hTS

/-- Every $D(n)$-$m$-tuple $S$ with $k \le m$ has a $k$-element subset $T \subseteq S$ that is a
$D(n)$-$k$-tuple. -/
theorem IsDiophantineTuple.exists_subset_isDiophantineTuple {S : Finset ℕ} {n : ℤ} {m k : ℕ}
    (hS : IsDiophantineTuple S n m) (hkm : k ≤ m) :
    ∃ T ⊆ S, IsDiophantineTuple T n k := by
  obtain ⟨T, hTS, hTcard⟩ :=
    Finset.le_card_iff_exists_subset_card.mp (hkm.trans_eq hS.card_eq.symm)
  exact ⟨T, hTS, hS.isDiophantineSet.mono hTS, hTcard⟩

/-- If no $D(n)$-$k$-tuple exists and $k \le m$, then no $D(n)$-$m$-tuple exists. -/
theorem not_exists_isDiophantineTuple_of_le {n : ℤ} {k m : ℕ}
    (hk : ¬ ∃ T : Finset ℕ, IsDiophantineTuple T n k) (hkm : k ≤ m) :
    ¬ ∃ S : Finset ℕ, IsDiophantineTuple S n m := by
  rintro ⟨S, hS⟩
  obtain ⟨T, _, hT⟩ := hS.exists_subset_isDiophantineTuple hkm
  exact hk ⟨T, hT⟩

/-- When $|S| \le m$, adjoining $a$ yields a $D(n)$-$(m + 1)$-tuple if and only if $a \notin S$,
$0 < a$, $S$ is a $D(n)$-$m$-tuple, and $ab + n$ is an integer square for every $b \in S$. -/
theorem isDiophantineTuple_insert_succ_iff {a : ℕ} {S : Finset ℕ} {n : ℤ} {m : ℕ}
    (hcard : S.card ≤ m) :
    IsDiophantineTuple (insert a S) n (m + 1) ↔
      a ∉ S ∧ 0 < a ∧ IsDiophantineTuple S n m ∧
        ∀ b ∈ S, IsSquare ((a : ℤ) * (b : ℤ) + n) := by
  by_cases ha : a ∈ S
  · simp only [Finset.insert_eq_of_mem ha, isDiophantineTuple_def, ha, not_true_eq_false, false_and,
      iff_false]
    rintro ⟨_, h⟩
    omega
  · rw [isDiophantineTuple_def, isDiophantineTuple_def, isDiophantineSet_insert ha,
      Finset.card_insert_of_notMem ha, Nat.add_right_cancel_iff]
    tauto

/-- A singleton $\{a\}$ is a $D(n)$-$1$-tuple if and only if $0 < a$. -/
theorem isDiophantineTuple_singleton_iff {a : ℕ} {n : ℤ} :
    IsDiophantineTuple ({a} : Finset ℕ) n 1 ↔ 0 < a := by
  simp [isDiophantineTuple_def]

/-- Characterization of $D(n)$-pairs $\{a, b\}$ of cardinality $2$. -/
theorem isDiophantineTuple_pair_iff {a b : ℕ} {n : ℤ} :
    IsDiophantineTuple ({a, b} : Finset ℕ) n 2 ↔
      0 < a ∧ 0 < b ∧ a ≠ b ∧ IsSquare ((a : ℤ) * (b : ℤ) + n) := by
  rw [isDiophantineTuple_insert_succ_iff (by simp : ({b} : Finset ℕ).card ≤ 1),
    isDiophantineTuple_singleton_iff]
  simp only [Finset.mem_singleton, forall_eq]
  tauto

/-- Characterization of $D(n)$-triples $\{a, b, c\}$ of cardinality $3$. -/
theorem isDiophantineTuple_triple_iff {a b c : ℕ} {n : ℤ} :
    IsDiophantineTuple ({a, b, c} : Finset ℕ) n 3 ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        IsSquare ((a : ℤ) * (b : ℤ) + n) ∧
        IsSquare ((a : ℤ) * (c : ℤ) + n) ∧
        IsSquare ((b : ℤ) * (c : ℤ) + n) := by
  have hle : ({b, c} : Finset ℕ).card ≤ 2 :=
    (Finset.card_insert_le b {c}).trans (by simp)
  rw [isDiophantineTuple_insert_succ_iff hle, isDiophantineTuple_pair_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, forall_eq_or_imp, forall_eq]
  tauto

/-- Characterization of $D(n)$-quadruples $\{a, b, c, d\}$ of cardinality $4$. -/
theorem isDiophantineTuple_quadruple_iff {a b c d : ℕ} {n : ℤ} :
    IsDiophantineTuple ({a, b, c, d} : Finset ℕ) n 4 ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        IsSquare ((a : ℤ) * (b : ℤ) + n) ∧
        IsSquare ((a : ℤ) * (c : ℤ) + n) ∧
        IsSquare ((a : ℤ) * (d : ℤ) + n) ∧
        IsSquare ((b : ℤ) * (c : ℤ) + n) ∧
        IsSquare ((b : ℤ) * (d : ℤ) + n) ∧
        IsSquare ((c : ℤ) * (d : ℤ) + n) := by
  have hle : ({b, c, d} : Finset ℕ).card ≤ 3 :=
    (Finset.card_insert_le b {c, d}).trans
      (Nat.add_le_add_right ((Finset.card_insert_le c {d}).trans (by simp)) 1)
  rw [isDiophantineTuple_insert_succ_iff hle, isDiophantineTuple_triple_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, forall_eq_or_imp, forall_eq]
  tauto

private lemma isSquare_mul_sq_iff {k : ℕ} (hk : 0 < k) {z : ℤ} :
    IsSquare ((k : ℤ) ^ 2 * z) ↔ IsSquare z := by
  refine ⟨?_, fun ⟨r, hr⟩ ↦ ⟨(k : ℤ) * r, by rw [hr]; ring⟩⟩
  rintro ⟨r, hr⟩
  have hsq : r ^ 2 = (k : ℤ) ^ 2 * z := by rw [sq, ← hr]
  have hdvd_sq : (k : ℤ) ^ 2 ∣ r ^ 2 := ⟨z, hsq⟩
  obtain ⟨q, rfl⟩ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdvd_sq
  have hk_sq_ne : (k : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hk.ne')
  refine ⟨q, ?_⟩
  apply mul_left_cancel₀ hk_sq_ne
  rw [hr]
  ring

/-- Scaling every element of a $D(n)$-set by a positive integer $k$ produces a $D(k^2 n)$-set. -/
theorem IsDiophantineSet.image_mul_left {S : Finset ℕ} {n : ℤ} (hS : IsDiophantineSet S n)
    {k : ℕ} (hk : 0 < k) :
    IsDiophantineSet (S.image (k * ·)) ((k : ℤ) ^ 2 * n) := by
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact Nat.mul_pos hk (hS.pos ha)
  · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h ↦ hxy (congrArg (k * ·) h)
    have hEq : ((k * a : ℕ) : ℤ) * ((k * b : ℕ) : ℤ) + (k : ℤ) ^ 2 * n =
        (k : ℤ) ^ 2 * ((a : ℤ) * (b : ℤ) + n) := by
      push_cast
      ring
    rw [hEq, isSquare_mul_sq_iff hk]
    exact hS.isSquare_of_ne ha hb hab

/-- Exact equivalence of `PaperLib.Finset.IsDiophantineSet` under scaling by a positive integer
$k$. -/
theorem isDiophantineSet_image_mul_left_iff {S : Finset ℕ} {n : ℤ} {k : ℕ} (hk : 0 < k) :
    IsDiophantineSet (S.image (k * ·)) ((k : ℤ) ^ 2 * n) ↔ IsDiophantineSet S n := by
  refine ⟨fun h ↦ ⟨fun a ha ↦ ?_, fun a ha b hb hab ↦ ?_⟩, fun h ↦ h.image_mul_left hk⟩
  · have hka : 0 < k * a := h.pos (Finset.mem_image_of_mem (k * ·) ha)
    exact Nat.pos_of_mul_pos_left hka
  · have hinj : Function.Injective (k * · : ℕ → ℕ) := mul_right_injective₀ hk.ne'
    have hsq := h.isSquare_of_ne
      (Finset.mem_image_of_mem (k * ·) ha)
      (Finset.mem_image_of_mem (k * ·) hb)
      (hinj.ne hab)
    have hEq : ((k * a : ℕ) : ℤ) * ((k * b : ℕ) : ℤ) + (k : ℤ) ^ 2 * n =
        (k : ℤ) ^ 2 * ((a : ℤ) * (b : ℤ) + n) := by
      push_cast
      ring
    rwa [hEq, isSquare_mul_sq_iff hk] at hsq

/-- Scaling every element of a $D(n)$-$m$-tuple by a positive integer $k$ produces a
$D(k^2 n)$-$m$-tuple. -/
theorem IsDiophantineTuple.image_mul_left {S : Finset ℕ} {n : ℤ} {m : ℕ}
    (hS : IsDiophantineTuple S n m) {k : ℕ} (hk : 0 < k) :
    IsDiophantineTuple (S.image (k * ·)) ((k : ℤ) ^ 2 * n) m :=
  ⟨hS.isDiophantineSet.image_mul_left hk,
    (Finset.card_image_of_injective S (mul_right_injective₀ hk.ne')).trans hS.card_eq⟩

/-- Exact equivalence of `PaperLib.Finset.IsDiophantineTuple` under scaling by a positive integer
$k$. -/
theorem isDiophantineTuple_image_mul_left_iff {S : Finset ℕ} {n : ℤ} {m : ℕ} {k : ℕ}
    (hk : 0 < k) :
    IsDiophantineTuple (S.image (k * ·)) ((k : ℤ) ^ 2 * n) m ↔ IsDiophantineTuple S n m := by
  rw [isDiophantineTuple_def, isDiophantineTuple_def, isDiophantineSet_image_mul_left_iff hk,
    Finset.card_image_of_injective S (mul_right_injective₀ hk.ne')]

/-! ### Euler's regular pair-to-triple extension -/

private lemma injective_finset_of_strictMono_max {g : ℕ → Finset ℕ} {M : ℕ → ℕ}
    (hM : StrictMono M) (hmem : ∀ j, M j ∈ g j) (hle : ∀ j, ∀ x ∈ g j, x ≤ M j) :
    Function.Injective g := by
  intro i j hij
  have h1 : M i ≤ M j := hle j (M i) (hij ▸ hmem i)
  have h2 : M j ≤ M i := hle i (M j) (hij.symm ▸ hmem j)
  exact hM.injective (Nat.le_antisymm h1 h2)

/-- For positive integers $a, b$ and any $r \in \mathbb{N}$, Euler's regular extension element
$a + b + 2r$ strictly exceeds $\max(a, b)$. -/
theorem max_lt_euler_triple {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (r : ℕ) :
    max a b < a + b + 2 * r := by
  omega

/-- Left square-completion identity for Euler's regular extension $c = a + b + 2r$: if
$ab + n = r^2$, then $a(a + b + 2r) + n = (a + r)^2$. -/
theorem mul_euler_triple_add_eq_sq_left {a b r : ℕ} {n : ℤ}
    (hr : (a : ℤ) * (b : ℤ) + n = (r : ℤ) ^ 2) :
    (a : ℤ) * ((a + b + 2 * r : ℕ) : ℤ) + n = ((a : ℤ) + r) ^ 2 := by
  calc (a : ℤ) * ((a + b + 2 * r : ℕ) : ℤ) + n
    _ = ((a : ℤ) * (b : ℤ) + n) + (a : ℤ) ^ 2 + 2 * a * r := by push_cast; ring
    _ = (r : ℤ) ^ 2 + (a : ℤ) ^ 2 + 2 * a * r := by rw [hr]
    _ = ((a : ℤ) + r) ^ 2 := by ring

/-- Right square-completion identity for Euler's regular extension $c = a + b + 2r$: if
$ab + n = r^2$, then $b(a + b + 2r) + n = (b + r)^2$. -/
theorem mul_euler_triple_add_eq_sq_right {a b r : ℕ} {n : ℤ}
    (hr : (a : ℤ) * (b : ℤ) + n = (r : ℤ) ^ 2) :
    (b : ℤ) * ((a + b + 2 * r : ℕ) : ℤ) + n = ((b : ℤ) + r) ^ 2 := by
  calc (b : ℤ) * ((a + b + 2 * r : ℕ) : ℤ) + n
    _ = ((a : ℤ) * (b : ℤ) + n) + (b : ℤ) ^ 2 + 2 * b * r := by push_cast; ring
    _ = (r : ℤ) ^ 2 + (b : ℤ) ^ 2 + 2 * b * r := by rw [hr]
    _ = ((b : ℤ) + r) ^ 2 := by ring

/-- Euler's regular pair-to-triple extension: for any distinct positive integers $a, b$ and
$r \in \mathbb{N}$ with $ab + n = r^2$, $\{a, b, a + b + 2r\}$ is a $D(n)$-triple. -/
theorem isDiophantineTuple_euler_triple {a b r : ℕ} {n : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hr : (a : ℤ) * (b : ℤ) + n = (r : ℤ) ^ 2) :
    IsDiophantineTuple ({a, b, a + b + 2 * r} : Finset ℕ) n 3 := by
  rw [isDiophantineTuple_triple_iff]
  refine ⟨ha, hb, by omega, hab, by omega, by omega, ⟨(r : ℤ), by rw [hr]; ring⟩,
    ⟨(a : ℤ) + r, by rw [mul_euler_triple_add_eq_sq_left hr]; ring⟩,
    ⟨(b : ℤ) + r, by rw [mul_euler_triple_add_eq_sq_right hr]; ring⟩⟩

/-- Every $D(n)$-pair $S$ extends to a $D(n)$-triple $S \cup \{c\}$ with $c \notin S$. -/
theorem IsDiophantineTuple.exists_superset_triple {S : Finset ℕ} {n : ℤ}
    (hS : IsDiophantineTuple S n 2) :
    ∃ c : ℕ, c ∉ S ∧ IsDiophantineTuple (insert c S) n 3 := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS.card_eq
  obtain ⟨ha, hb, _, hsq⟩ := isDiophantineTuple_pair_iff.mp hS
  obtain ⟨r, hr⟩ := isSquare_int_iff_exists_nat_sq.mp hsq
  refine ⟨a + b + 2 * r, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  · have hset : insert (a + b + 2 * r) ({a, b} : Finset ℕ) = {a, b, a + b + 2 * r} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hset]
    exact isDiophantineTuple_euler_triple ha hb hab hr

private lemma infinite_euler_triple_of_seq {n : ℤ} (b r : ℕ → ℕ)
    (hb_gt : ∀ j, 1 < b j) (hmono : StrictMono fun j ↦ 1 + b j + 2 * r j)
    (hsq : ∀ j, (1 : ℤ) * (b j : ℤ) + n = (r j : ℤ) ^ 2) :
    {S : Finset ℕ | IsDiophantineTuple S n 3}.Infinite := by
  let g : ℕ → Finset ℕ := fun j ↦ {1, b j, 1 + b j + 2 * r j}
  refine Set.infinite_of_injective_forall_mem
    (f := g)
    (injective_finset_of_strictMono_max hmono (fun j ↦ by simp [g]) fun j x hx ↦ ?_)
    fun j ↦ ?_
  · have hbj := hb_gt j
    rcases Finset.mem_insert.mp hx with rfl | hx
    · omega
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · omega
      · rw [Finset.mem_singleton.mp hx]
  · have hbj := hb_gt j
    exact isDiophantineTuple_euler_triple (by decide) (by omega) (by omega) (hsq j)

/-- Every integer $n \in \mathbb{Z}$ admits an infinite family of $D(n)$-triples. -/
theorem infinite_isDiophantineTuple_triple (n : ℤ) :
    {S : Finset ℕ | IsDiophantineTuple S n 3}.Infinite := by
  cases n with
  | ofNat k =>
    refine infinite_euler_triple_of_seq
      (fun j ↦ k ^ 2 + 2 * k * j + 3 * k + (j + 2) ^ 2)
      (fun j ↦ k + j + 2)
      (fun j ↦ ?_) (fun i j hij ↦ ?_) (fun j ↦ ?_)
    · have h4 : 2 ^ 2 ≤ (j + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    · dsimp only
      have hmul : 2 * k * i ≤ 2 * k * j := Nat.mul_le_mul_left (2 * k) hij.le
      have hsq : (i + 2) ^ 2 < (j + 2) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
      omega
    · change (1 : ℤ) * ((k ^ 2 + 2 * k * j + 3 * k + (j + 2) ^ 2 : ℕ) : ℤ) + (k : ℤ) =
        ((k + j + 2 : ℕ) : ℤ) ^ 2
      push_cast
      ring
  | negSucc k =>
    refine infinite_euler_triple_of_seq
      (fun j ↦ (j + 1) ^ 2 + k + 1)
      (fun j ↦ j + 1)
      (fun j ↦ ?_) (fun i j hij ↦ ?_) (fun j ↦ ?_)
    · have h1 : 1 ≤ (j + 1) ^ 2 := Nat.one_le_pow 2 (j + 1) (by omega)
      omega
    · dsimp only
      have hsq : (i + 1) ^ 2 < (j + 1) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
      omega
    · rw [Int.negSucc_eq]
      push_cast
      ring

/-- Every integer $n \in \mathbb{Z}$ admits at least one $D(n)$-triple. -/
theorem exists_isDiophantineTuple_three (n : ℤ) :
    ∃ S : Finset ℕ, IsDiophantineTuple S n 3 :=
  (infinite_isDiophantineTuple_triple n).nonempty

/-- For any $n \in \mathbb{Z}$ and $r \in \mathbb{N}$ with $n + 2 \le r^2$, the three-element set
$\{1, r^2 - n, r^2 + 2r + 1 - n\}$ (cast to `ℕ` via `Int.toNat`) is a $D(n)$-triple. -/
theorem isDiophantineTuple_one_sq_sub {n : ℤ} {r : ℕ} (hr : n + 2 ≤ (r : ℤ) ^ 2) :
    IsDiophantineTuple
      ({1, ((r : ℤ) ^ 2 - n).toNat, ((r : ℤ) ^ 2 + 2 * (r : ℤ) + 1 - n).toNat} : Finset ℕ)
      n 3 := by
  have hc : ((r : ℤ) ^ 2 + 2 * (r : ℤ) + 1 - n).toNat =
      1 + ((r : ℤ) ^ 2 - n).toNat + 2 * r := by omega
  rw [hc]
  exact isDiophantineTuple_euler_triple (by decide) (by omega) (by omega) (by omega)

/-- Every integer $n \in \mathbb{Z}$ admits an infinite family of $D(n)$-pairs. -/
theorem infinite_isDiophantineTuple_pair (n : ℤ) :
    {S : Finset ℕ | IsDiophantineTuple S n 2}.Infinite := by
  let r : ℕ → ℕ := fun j ↦ n.natAbs + j + 2
  let b : ℕ → ℕ := fun j ↦ ((r j : ℤ) ^ 2 - n).toNat
  have hr_ge : ∀ j, n + 2 ≤ (r j : ℤ) ^ 2 := by
    intro j
    have hpow : r j ≤ (r j) ^ 2 := Nat.le_self_pow (by decide) (r j)
    have hpowZ : (r j : ℤ) ≤ (r j : ℤ) ^ 2 := by exact_mod_cast hpow
    dsimp only [r] at hpowZ ⊢
    omega
  refine Set.infinite_of_injective_forall_mem
    (f := fun j ↦ ({1, b j} : Finset ℕ))
    (injective_finset_of_strictMono_max (M := b) ?_ (fun j ↦ by simp) ?_)
    fun j ↦ ?_
  · intro i j hij
    have hlt_r : r i < r j := by dsimp only [r]; omega
    have hlt_sq : (r i) ^ 2 < (r j) ^ 2 := Nat.pow_lt_pow_left hlt_r (by decide)
    have hlt_sqZ : (r i : ℤ) ^ 2 < (r j : ℤ) ^ 2 := by exact_mod_cast hlt_sq
    have hi_ge := hr_ge i
    have hj_ge := hr_ge j
    dsimp only [b]
    omega
  · intro j x hx
    have hj_ge := hr_ge j
    rcases Finset.mem_insert.mp hx with rfl | hx
    · dsimp only [b]; omega
    · rw [Finset.mem_singleton.mp hx]
  · have hj_ge := hr_ge j
    rw [Set.mem_ofPred_eq, isDiophantineTuple_pair_iff]
    refine ⟨by decide, ?_, ?_, ⟨(r j : ℤ), ?_⟩⟩
    · dsimp only [b]; omega
    · dsimp only [b]; omega
    · have hbZ : (b j : ℤ) = (r j : ℤ) ^ 2 - n := by dsimp only [b]; omega
      rw [hbZ]
      ring

/-! ### Arkin--Hoggatt--Bergum regular triple-to-quadruple extension and Fermat's quadruple -/

private lemma arkin_hoggatt_bergum_sq_aux {x y z u v w : ℤ}
    (hu : x * y + 1 = u ^ 2) (hv : x * z + 1 = v ^ 2) (hw : y * z + 1 = w ^ 2) :
    x * (x + y + z + 2 * x * y * z + 2 * u * v * w) + 1 =
      (x * w + u * v) * (x * w + u * v) := by
  calc x * (x + y + z + 2 * x * y * z + 2 * u * v * w) + 1
    _ = x ^ 2 * (y * z + 1) + (x * y + 1) * (x * z + 1) + 2 * x * u * v * w := by ring
    _ = x ^ 2 * w ^ 2 + u ^ 2 * v ^ 2 + 2 * x * u * v * w := by rw [hu, hv, hw]
    _ = (x * w + u * v) * (x * w + u * v) := by ring

/-- Arkin--Hoggatt--Bergum regular extension: for any distinct positive integers $a, b, c$ and
$r, s, t \in \mathbb{N}$ satisfying $ab + 1 = r^2$, $ac + 1 = s^2$, and $bc + 1 = t^2$, the
four-element set $\{a, b, c, a + b + c + 2abc + 2rst\}$ is a $D(1)$-quadruple. -/
theorem isDiophantineTuple_arkin_hoggatt_bergum {a b c r s t : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    IsDiophantineTuple ({a, b, c, a + b + c + 2 * a * b * c + 2 * r * s * t} : Finset ℕ) 1 4 := by
  have hrZ : (a : ℤ) * (b : ℤ) + 1 = (r : ℤ) ^ 2 := by exact_mod_cast hr
  have hsZ : (a : ℤ) * (c : ℤ) + 1 = (s : ℤ) ^ 2 := by exact_mod_cast hs
  have htZ : (b : ℤ) * (c : ℤ) + 1 = (t : ℤ) ^ 2 := by exact_mod_cast ht
  rw [isDiophantineTuple_quadruple_iff]
  refine ⟨ha, hb, hc, by omega, hab, hac, by omega, hbc, by omega, by omega,
    ⟨(r : ℤ), by rw [hrZ]; ring⟩, ⟨(s : ℤ), by rw [hsZ]; ring⟩,
    ⟨(a : ℤ) * t + (r : ℤ) * s, ?_⟩, ⟨(t : ℤ), by rw [htZ]; ring⟩,
    ⟨(b : ℤ) * s + (r : ℤ) * t, ?_⟩, ⟨(c : ℤ) * r + (s : ℤ) * t, ?_⟩⟩
  · push_cast
    exact arkin_hoggatt_bergum_sq_aux hrZ hsZ htZ
  · have hrZ' : (b : ℤ) * (a : ℤ) + 1 = (r : ℤ) ^ 2 := by rw [mul_comm, hrZ]
    have hstep := arkin_hoggatt_bergum_sq_aux hrZ' htZ hsZ
    calc (b : ℤ) * ((a + b + c + 2 * a * b * c + 2 * r * s * t : ℕ) : ℤ) + 1
      _ = (b : ℤ) * ((b : ℤ) + a + c + 2 * b * a * c + 2 * r * t * s) + 1 := by push_cast; ring
      _ = ((b : ℤ) * s + (r : ℤ) * t) * ((b : ℤ) * s + (r : ℤ) * t) := hstep
  · have hsZ' : (c : ℤ) * (a : ℤ) + 1 = (s : ℤ) ^ 2 := by rw [mul_comm, hsZ]
    have htZ' : (c : ℤ) * (b : ℤ) + 1 = (t : ℤ) ^ 2 := by rw [mul_comm, htZ]
    have hstep := arkin_hoggatt_bergum_sq_aux hsZ' htZ' hrZ
    calc (c : ℤ) * ((a + b + c + 2 * a * b * c + 2 * r * s * t : ℕ) : ℤ) + 1
      _ = (c : ℤ) * ((c : ℤ) + a + b + 2 * c * a * b + 2 * s * t * r) + 1 := by push_cast; ring
      _ = ((c : ℤ) * r + (s : ℤ) * t) * ((c : ℤ) * r + (s : ℤ) * t) := hstep

/-- Every $D(1)$-triple $S$ extends to a $D(1)$-quadruple $S \cup \{d\}$ with $d \notin S$. -/
theorem IsDiophantineTuple.exists_superset_quadruple_one {S : Finset ℕ}
    (hS : IsDiophantineTuple S 1 3) :
    ∃ d : ℕ, d ∉ S ∧ IsDiophantineTuple (insert d S) 1 4 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS.card_eq
  have hS_set : IsDiophantineSet ({a, b, c} : Finset ℕ) (1 : ℕ) := hS.isDiophantineSet
  have ha : 0 < a := hS_set.pos (by simp)
  have hb : 0 < b := hS_set.pos (by simp)
  have hc : 0 < c := hS_set.pos (by simp)
  obtain ⟨r, hr⟩ := hS_set.exists_nat_sq_natCast_of_ne (by simp) (by simp) hab
  obtain ⟨s, hs⟩ := hS_set.exists_nat_sq_natCast_of_ne (by simp) (by simp) hac
  obtain ⟨t, ht⟩ := hS_set.exists_nat_sq_natCast_of_ne (by simp) (by simp) hbc
  let d := a + b + c + 2 * a * b * c + 2 * r * s * t
  refine ⟨d, ?_, ?_⟩
  · simp only [d, Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  · have hset : insert d ({a, b, c} : Finset ℕ) = {a, b, c, d} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hset]
    exact isDiophantineTuple_arkin_hoggatt_bergum ha hb hc hab hac hbc hr hs ht

/-- Fermat's classical $D(1)$-quadruple $\{1, 3, 8, 120\}$. -/
theorem isDiophantineTuple_fermat :
    IsDiophantineTuple ({1, 3, 8, 120} : Finset ℕ) 1 4 := by
  simpa using isDiophantineTuple_arkin_hoggatt_bergum
    (a := 1) (b := 3) (c := 8) (r := 2) (s := 3) (t := 5)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Parametric infinite family $\{k, k + 2, 4k + 4, 16k^3 + 48k^2 + 44k + 12\}$ of
$D(1)$-quadruples for every positive integer $k$ (recovering Fermat's quadruple $\{1, 3, 8, 120\}$
at $k = 1$). -/
theorem isDiophantineTuple_quadruple_family {k : ℕ} (hk : 0 < k) :
    IsDiophantineTuple
      ({k, k + 2, 4 * k + 4, 16 * k ^ 3 + 48 * k ^ 2 + 44 * k + 12} : Finset ℕ) 1 4 := by
  have hd : k + (k + 2) + (4 * k + 4) + 2 * k * (k + 2) * (4 * k + 4) +
      2 * (k + 1) * (2 * k + 1) * (2 * k + 3) =
        16 * k ^ 3 + 48 * k ^ 2 + 44 * k + 12 := by ring
  rw [← hd]
  exact isDiophantineTuple_arkin_hoggatt_bergum
    hk (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by ring) (by ring) (by ring)

/-- For every positive integer $m$, there are infinitely many $D(m^2)$-quadruples. -/
theorem infinite_isDiophantineTuple_quadruple_sq {m : ℕ} (hm : 0 < m) :
    {S : Finset ℕ | IsDiophantineTuple S ((m : ℤ) ^ 2) 4}.Infinite := by
  let d : ℕ → ℕ := fun j ↦
    16 * (j + 1) ^ 3 + 48 * (j + 1) ^ 2 + 44 * (j + 1) + 12
  let f : ℕ → Finset ℕ := fun j ↦
    ({j + 1, j + 3, 4 * (j + 1) + 4, d j} : Finset ℕ).image (m * ·)
  refine Set.infinite_of_injective_forall_mem
    (f := f)
    (injective_finset_of_strictMono_max (M := fun j ↦ m * d j) ?_ ?_ ?_)
    fun j ↦ ?_
  · intro i j hij
    have hd_lt : d i < d j := by
      dsimp only [d]
      have h3 : (i + 1) ^ 3 < (j + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by decide)
      have h2 : (i + 1) ^ 2 ≤ (j + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    exact Nat.mul_lt_mul_of_pos_left hd_lt hm
  · intro j
    exact Finset.mem_image_of_mem (m * ·) (by simp)
  · intro j x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    refine Nat.mul_le_mul_left m ?_
    dsimp only [d] at hy ⊢
    rcases Finset.mem_insert.mp hy with rfl | hy
    · omega
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · omega
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · omega
        · rw [Finset.mem_singleton.mp hy]
  · have h1 := (isDiophantineTuple_quadruple_family (Nat.succ_pos j)).image_mul_left hm
    simpa [f, d, show j + 1 + 2 = j + 3 by omega] using h1

/-- There are infinitely many $D(1)$-quadruples. -/
theorem infinite_isDiophantineTuple_quadruple_one :
    {S : Finset ℕ | IsDiophantineTuple S 1 4}.Infinite := by
  simpa using infinite_isDiophantineTuple_quadruple_sq (m := 1) (by decide)

/-! ### Brown's modulo-4 congruence obstruction -/

private lemma mul_self_emod_four (x : ℤ) : (x * x) % 4 = 0 ∨ (x * x) % 4 = 1 := by
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;>
    rw [Int.mul_emod, h] <;> decide

private lemma emod_four_obstruction_pair {a b : ℕ} {n : ℤ} (hn : n % 4 = 2)
    (hsq : IsSquare ((a : ℤ) * (b : ℤ) + n)) :
    1 ≤ a % 4 ∧ a % 4 ≤ 3 ∧ a % 4 ≠ b % 4 := by
  rcases hsq with ⟨r, hr⟩
  have hmod : (r * r) % 4 = ((a : ℤ) % 4 * ((b : ℤ) % 4) % 4 + 2) % 4 := by
    rw [← hr, Int.add_emod, Int.mul_emod, hn]
  have hr4 := mul_self_emod_four r
  rcases (by omega : (a : ℤ) % 4 = 0 ∨ (a : ℤ) % 4 = 1 ∨ (a : ℤ) % 4 = 2 ∨ (a : ℤ) % 4 = 3) with
    ha | ha | ha | ha <;>
  rcases (by omega : (b : ℤ) % 4 = 0 ∨ (b : ℤ) % 4 = 1 ∨ (b : ℤ) % 4 = 2 ∨ (b : ℤ) % 4 = 3) with
    hb | hb | hb | hb <;>
  rw [ha, hb] at hmod <;> omega

/-- Brown's congruence obstruction: if $n \bmod 4 = 2$, no $D(n)$-quadruple exists. -/
theorem not_isDiophantineTuple_four_of_emod_four_eq_two {S : Finset ℕ} {n : ℤ}
    (hn : n % 4 = 2) : ¬ IsDiophantineTuple S n 4 := by
  intro hS
  obtain ⟨a, b, c, d, _, _, _, _, _, _, rfl⟩ := Finset.card_eq_four.mp hS.card_eq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h_ab, h_ac, h_ad, h_bc, h_bd, h_cd⟩ :=
    isDiophantineTuple_quadruple_iff.mp hS
  have p_ab := emod_four_obstruction_pair hn h_ab
  have p_ac := emod_four_obstruction_pair hn h_ac
  have p_ad := emod_four_obstruction_pair hn h_ad
  have p_bc := emod_four_obstruction_pair hn h_bc
  have p_bd := emod_four_obstruction_pair hn h_bd
  have p_cd := emod_four_obstruction_pair hn h_cd
  have p_dc := emod_four_obstruction_pair hn (by rwa [mul_comm])
  omega

/-- Modulo-$4$ `Int.ModEq` form of Brown's congruence obstruction: if $n \equiv 2 \pmod{4}$, no
$D(n)$-quadruple exists. -/
theorem not_isDiophantineTuple_four_of_modEq_four {S : Finset ℕ} {n : ℤ}
    (hn : n ≡ 2 [ZMOD 4]) : ¬ IsDiophantineTuple S n 4 :=
  not_isDiophantineTuple_four_of_emod_four_eq_two hn

/-- Every $D(n)$-set with $n \bmod 4 = 2$ has cardinality at most $3$. -/
theorem IsDiophantineSet.card_le_three_of_emod_four_eq_two {S : Finset ℕ} {n : ℤ}
    (hS : IsDiophantineSet S n) (hn : n % 4 = 2) : S.card ≤ 3 := by
  by_contra hgt
  obtain ⟨T, hTS, hTcard⟩ := Finset.le_card_iff_exists_subset_card.mp (show 4 ≤ S.card by omega)
  exact not_isDiophantineTuple_four_of_emod_four_eq_two hn ⟨hS.mono hTS, hTcard⟩

/-- Modulo-$4$ `Int.ModEq` form of the cardinality bound $|S| \le 3$ for $D(n)$-sets when
$n \equiv 2 \pmod{4}$. -/
theorem IsDiophantineSet.card_le_three_of_modEq_four {S : Finset ℕ} {n : ℤ}
    (hS : IsDiophantineSet S n) (hn : n ≡ 2 [ZMOD 4]) : S.card ≤ 3 :=
  hS.card_le_three_of_emod_four_eq_two hn

/-- If $n \bmod 4 = 2$ and $4 \le m$, no $D(n)$-$m$-tuple exists. -/
theorem not_isDiophantineTuple_of_emod_four_eq_two {S : Finset ℕ} {n : ℤ} {m : ℕ}
    (hn : n % 4 = 2) (hm : 4 ≤ m) : ¬ IsDiophantineTuple S n m := by
  rintro ⟨hS, rfl⟩
  have hle := hS.card_le_three_of_emod_four_eq_two hn
  omega

/-- If $n \equiv 2 \pmod{4}$ and $4 \le m$, no $D(n)$-$m$-tuple exists. -/
theorem not_isDiophantineTuple_of_modEq_four {S : Finset ℕ} {n : ℤ} {m : ℕ}
    (hn : n ≡ 2 [ZMOD 4]) (hm : 4 ≤ m) : ¬ IsDiophantineTuple S n m :=
  not_isDiophantineTuple_of_emod_four_eq_two hn hm

/-- Sharpness witness for Brown's obstruction at $n = 2$: $\{1, 2, 7\}$ is a $D(2)$-triple
($1 \cdot 2 + 2 = 2^2$, $1 \cdot 7 + 2 = 3^2$, $2 \cdot 7 + 2 = 4^2$), showing that cardinality $3$
is achieved at $n = 2$ whereas cardinality $4$ is impossible. -/
theorem isDiophantineTuple_one_two_seven :
    IsDiophantineTuple ({1, 2, 7} : Finset ℕ) 2 3 := by
  simpa using isDiophantineTuple_euler_triple
    (a := 1) (b := 2) (r := 2) (n := 2)
    (by decide) (by decide) (by decide) (by decide)

/-- For every integer $n$ with $n \bmod 4 = 2$, the maximum cardinality of a $D(n)$-set is $3$. -/
theorem isGreatest_card_isDiophantineSet_of_emod_four_eq_two {n : ℤ} (hn : n % 4 = 2) :
    IsGreatest (Finset.card '' {S : Finset ℕ | IsDiophantineSet S n}) 3 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hS⟩ := exists_isDiophantineTuple_three n
    exact ⟨S, hS.isDiophantineSet, hS.card_eq⟩
  · rintro _ ⟨S, hS, rfl⟩
    exact hS.card_le_three_of_emod_four_eq_two hn

/-- Modulo-$4$ `Int.ModEq` form: for every integer $n$ with $n \equiv 2 \pmod{4}$, the maximum
cardinality of a $D(n)$-set is $3$. -/
theorem isGreatest_card_isDiophantineSet_of_modEq_four {n : ℤ} (hn : n ≡ 2 [ZMOD 4]) :
    IsGreatest (Finset.card '' {S : Finset ℕ | IsDiophantineSet S n}) 3 :=
  isGreatest_card_isDiophantineSet_of_emod_four_eq_two hn

end PaperLib.Finset
