module

public import PaperLib.Combinatorics.CoxeterPoset.WeakOrder
public import PaperLib.GroupTheory.Perm.LehmerCode
public import PaperLib.Order.Lattice.AntichainBirkhoff

import PaperLib.GroupTheory.Perm.BruhatTableau.Basic
import PaperLib.GroupTheory.Perm.LehmerSpectrum

/-!
# Denoncourt's Distributive Lattice on Weak-Order Lehmer Code Intervals

This module establishes Denoncourt's inequality characterization and distributive lattice
structure on the Lehmer code image of lower intervals in the left weak Bruhat order of
`Equiv.Perm (Fin n)`:

1. **Interval and tail inversion sets and counts**: for $\omega \in \mathrm{Perm}(\mathrm{Fin}\,n)$
   and indices $i, j \in \mathrm{Fin}\,n$, `Equiv.Perm.intervalInvSet ω i j` collects
   $\{k \mid i < k < j \wedge \omega(k) < \omega(i)\}$ with cardinality
   `Equiv.Perm.intervalInvCount ω i j` ($c_{i,j}(\omega)$), and `Equiv.Perm.tailInvSet ω i j`
   collects $\{k \mid j < k \wedge \omega(k) < \omega(i)\}$ with cardinality
   `Equiv.Perm.tailInvCount ω i j`. These decompose `ω.lehmerCode i` at any $j > i$, satisfy the
   subadditivity bound `intervalInvCount_le_add`, and bound `lehmerCode i` via
   `lehmerCode j + intervalInvCount i j` when $i < j$ and $\omega(i) < \omega(j)$.
2. **Left weak Bruhat order bridge**: connecting right reflection inversions of
   `TauCeti.permCoxeterSystem n` to `Finset.univ.inversions`, proving
   `Finset.univ.inversions σ ⊆ Finset.univ.inversions ω ↔
   (TauCeti.permCoxeterSystem n).LeftWeakLE σ ω`.
3. **Weak-order intervals and Lehmer code intervals**: `Equiv.Perm.weakOrderInterval ω`
   ($\Lambda_\omega$) and `Equiv.Perm.lehmerCodeInterval ω` ($\mathbf{c}(\Lambda_\omega)$), with
   exact extreme intervals (`1`, `Fin.revPerm`) and equal cardinalities via injectivity of
   `lehmerCode`.
4. **Denoncourt's inequality characterization**: a permutation $\sigma$ satisfies
   `Finset.univ.inversions σ ⊆ Finset.univ.inversions ω` if and only if
   `σ.lehmerCode i ≤ σ.lehmerCode j + ω.intervalInvCount i j` for all $i < j$ with
   $\omega(i) < \omega(j)$, proved by a maximal-index argument; consequently
   `v ∈ ω.lehmerCodeInterval` iff $v(i) \le \mathbf{c}(\omega)(i)$ for all $i$ and
   $v(i) \le v(j) + c_{i,j}(\omega)$ whenever $i < j$ and $\omega(i) < \omega(j)$.
5. **Distributive lattice and Birkhoff representation**: `ω.lehmerCodeInterval` is closed under
   pointwise `⊔` and `⊓` in `Fin n → ℕ`, inheriting a bounded distributive lattice structure
   extending `Subtype.partialOrder` without instance diamonds, and admitting Birkhoff's
   order-ideal representation `lehmerCodeIntervalIsoLowerSetSupIrred`.
6. **Concrete `[Nontrivial]` witnesses**: exact interval cardinalities on `Fin 3` for `1`,
   `finRotate 3`, and `Fin.revPerm`, plus a negative witness showing that pointwise Lehmer code
   order does not imply left weak order inclusion.

## Main declarations

- `Equiv.Perm.intervalInvSet`, `Equiv.Perm.intervalInvCount`, `Equiv.Perm.tailInvSet`,
  `Equiv.Perm.tailInvCount`, `Equiv.Perm.lehmerCode_eq_intervalInvCount_add_tailInvCount`,
  `Equiv.Perm.lehmerCode_eq_intervalInvCount_add_one_add_tailInvCount`,
  `Equiv.Perm.intervalInvSet_subset_union`, `Equiv.Perm.intervalInvSet_eq_union_filter`,
  `Equiv.Perm.intervalInvCount_le_add`, `Equiv.Perm.tailInvSet_subset_tailInvSet_self`,
  `Equiv.Perm.tailInvCount_le_lehmerCode`,
  `Equiv.Perm.lehmerCode_le_lehmerCode_add_intervalInvCount`,
  `Equiv.Perm.tailInvCount_pos_iff`, `Equiv.Perm.two_le_tailInvCount_iff`.
- `Equiv.Perm.mem_rightInversions_permCoxeterSystem_swap_iff`,
  `Equiv.Perm.inversions_subset_iff_leftWeakLE`.
- `Equiv.Perm.weakOrderInterval`, `Equiv.Perm.weakOrderInterval_one`,
  `Equiv.Perm.weakOrderInterval_revPerm`, `Equiv.Perm.lehmerCodeInterval`,
  `Equiv.Perm.card_lehmerCodeInterval`, `Equiv.Perm.card_lehmerCodeInterval_one`,
  `Equiv.Perm.card_lehmerCodeInterval_revPerm`,
  `Equiv.Perm.weakOrderIntervalEquivLehmerCodeInterval`.
- `Equiv.Perm.inversions_subset_iff_forall_lt_lehmerCode_le`,
  `Equiv.Perm.mem_lehmerCodeInterval_iff`.
- `Equiv.Perm.sup_mem_lehmerCodeInterval`, `Equiv.Perm.inf_mem_lehmerCodeInterval`,
  `Equiv.Perm.instDistribLatticeLehmerCodeInterval`,
  `Equiv.Perm.instBoundedOrderLehmerCodeInterval`,
  `Equiv.Perm.lehmerCodeIntervalIsoLowerSetSupIrred`.
- `Equiv.Perm.lehmerCodeInterval_finRotate_three`,
  `Equiv.Perm.card_weakOrderInterval_finRotate_three`,
  `Equiv.Perm.card_lehmerCodeInterval_finRotate_three`,
  `Equiv.Perm.card_lehmerCodeInterval_one_three`,
  `Equiv.Perm.card_lehmerCodeInterval_revPerm_three`,
  `Equiv.Perm.not_inversions_subset_of_lehmerCode_le_witness`.
-/

@[expose] public section

namespace Equiv.Perm

section IntervalAndTailInversions

variable {n : ℕ}

/-- The interval inversion set of `ω : Perm (Fin n)` between indices `i` and `j`:
`{k | i < k ∧ k < j ∧ ω k < ω i}`. -/
def intervalInvSet (ω : Perm (Fin n)) (i j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n ↦ i < k ∧ k < j ∧ ω k < ω i

theorem intervalInvSet_def (ω : Perm (Fin n)) (i j : Fin n) :
    ω.intervalInvSet i j = Finset.univ.filter fun k : Fin n ↦ i < k ∧ k < j ∧ ω k < ω i := rfl

/-- The interval inversion count `c_{i,j}(ω) = |{k | i < k < j ∧ ω k < ω i}|`. -/
def intervalInvCount (ω : Perm (Fin n)) (i j : Fin n) : ℕ :=
  (ω.intervalInvSet i j).card

theorem intervalInvCount_def (ω : Perm (Fin n)) (i j : Fin n) :
    ω.intervalInvCount i j = (ω.intervalInvSet i j).card := rfl

/-- The tail inversion set of `ω : Perm (Fin n)` for index `i` past threshold `j`:
`{k | j < k ∧ ω k < ω i}`. -/
def tailInvSet (ω : Perm (Fin n)) (i j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n ↦ j < k ∧ ω k < ω i

theorem tailInvSet_def (ω : Perm (Fin n)) (i j : Fin n) :
    ω.tailInvSet i j = Finset.univ.filter fun k : Fin n ↦ j < k ∧ ω k < ω i := rfl

/-- The tail inversion count `|{k | j < k ∧ ω k < ω i}|`. -/
def tailInvCount (ω : Perm (Fin n)) (i j : Fin n) : ℕ :=
  (ω.tailInvSet i j).card

theorem tailInvCount_def (ω : Perm (Fin n)) (i j : Fin n) :
    ω.tailInvCount i j = (ω.tailInvSet i j).card := rfl

@[simp, grind =]
theorem mem_intervalInvSet {ω : Perm (Fin n)} {i j k : Fin n} :
    k ∈ ω.intervalInvSet i j ↔ i < k ∧ k < j ∧ ω k < ω i := by simp [intervalInvSet_def]

@[simp, grind =]
theorem mem_tailInvSet {ω : Perm (Fin n)} {i j k : Fin n} :
    k ∈ ω.tailInvSet i j ↔ j < k ∧ ω k < ω i := by simp [tailInvSet_def]

/-- When `j ≤ i`, the interval inversion set `ω.intervalInvSet i j` is empty. -/
theorem intervalInvSet_eq_empty_of_le {ω : Perm (Fin n)} {i j : Fin n} (hji : j ≤ i) :
    ω.intervalInvSet i j = ∅ := by
  ext k; simp only [mem_intervalInvSet, Finset.notMem_empty, iff_false, not_and]
  exact fun hik hkj _ ↦ (lt_trans hik hkj).not_ge hji

@[simp, grind =]
theorem intervalInvSet_self (ω : Perm (Fin n)) (i : Fin n) : ω.intervalInvSet i i = ∅ :=
  intervalInvSet_eq_empty_of_le le_rfl

/-- When `j ≤ i`, the interval inversion count `ω.intervalInvCount i j` is zero. -/
theorem intervalInvCount_eq_zero_of_le {ω : Perm (Fin n)} {i j : Fin n} (hji : j ≤ i) :
    ω.intervalInvCount i j = 0 := by
  rw [intervalInvCount_def, intervalInvSet_eq_empty_of_le hji, Finset.card_empty]

@[simp, grind =]
theorem intervalInvCount_self (ω : Perm (Fin n)) (i : Fin n) : ω.intervalInvCount i i = 0 :=
  intervalInvCount_eq_zero_of_le le_rfl

/-- The interval inversion set is monotone in its right endpoint. -/
theorem intervalInvSet_mono_right (ω : Perm (Fin n)) (i : Fin n) {j₁ j₂ : Fin n}
    (h : j₁ ≤ j₂) : ω.intervalInvSet i j₁ ⊆ ω.intervalInvSet i j₂ := fun _ hk ↦ by
  rw [mem_intervalInvSet] at hk ⊢; exact ⟨hk.1, lt_of_lt_of_le hk.2.1 h, hk.2.2⟩

/-- The interval inversion count is monotone in its right endpoint. -/
theorem intervalInvCount_mono_right (ω : Perm (Fin n)) (i : Fin n) {j₁ j₂ : Fin n}
    (h : j₁ ≤ j₂) : ω.intervalInvCount i j₁ ≤ ω.intervalInvCount i j₂ :=
  Finset.card_le_card (ω.intervalInvSet_mono_right i h)

/-- The diagonal tail inversion count `ω.tailInvCount i i` equals `ω.lehmerCode i`. -/
@[simp, grind =]
theorem tailInvCount_self_eq_lehmerCode (ω : Perm (Fin n)) (i : Fin n) :
    ω.tailInvCount i i = ω.lehmerCode i := by
  rw [tailInvCount_def, tailInvSet_def, lehmerCode_def]

/-- Every interval inversion count at `i` is bounded above by `ω.lehmerCode i`. -/
theorem intervalInvCount_le_lehmerCode (ω : Perm (Fin n)) (i j : Fin n) :
    ω.intervalInvCount i j ≤ ω.lehmerCode i := by
  rw [← ω.tailInvCount_self_eq_lehmerCode i, intervalInvCount_def, tailInvCount_def]
  exact Finset.card_le_card fun _ hk ↦ by
    rw [mem_intervalInvSet] at hk; exact mem_tailInvSet.mpr ⟨hk.1, hk.2.2⟩

/-- The tail inversion set is antitone in its threshold index. -/
theorem tailInvSet_anti_right (ω : Perm (Fin n)) (i : Fin n) {j₁ j₂ : Fin n}
    (h : j₁ ≤ j₂) : ω.tailInvSet i j₂ ⊆ ω.tailInvSet i j₁ := fun _ hk ↦ by
  rw [mem_tailInvSet] at hk ⊢; exact ⟨lt_of_le_of_lt h hk.1, hk.2⟩

/-- The tail inversion count is antitone in its threshold index. -/
theorem tailInvCount_anti_right (ω : Perm (Fin n)) (i : Fin n) {j₁ j₂ : Fin n}
    (h : j₁ ≤ j₂) : ω.tailInvCount i j₂ ≤ ω.tailInvCount i j₁ :=
  Finset.card_le_card (ω.tailInvSet_anti_right i h)

/-- `ω.intervalInvSet i j` and `ω.tailInvSet i j` are always disjoint. -/
theorem disjoint_intervalInvSet_tailInvSet (ω : Perm (Fin n)) (i j : Fin n) :
    _root_.Disjoint (ω.intervalInvSet i j) (ω.tailInvSet i j) := by
  rw [Finset.disjoint_left]; intro k hk1 hk2
  rw [mem_intervalInvSet] at hk1; rw [mem_tailInvSet] at hk2
  exact lt_asymm hk1.2.1 hk2.1

/-- Decomposition of `ω.lehmerCode i` at a right non-inversion `i < j`, `ω i < ω j`. -/
theorem lehmerCode_eq_intervalInvCount_add_tailInvCount {ω : Perm (Fin n)} {i j : Fin n}
    (hij : i < j) (hω : ω i < ω j) :
    ω.lehmerCode i = ω.intervalInvCount i j + ω.tailInvCount i j := by
  rw [← ω.tailInvCount_self_eq_lehmerCode i, tailInvCount_def, intervalInvCount_def,
    tailInvCount_def, ← Finset.card_union_of_disjoint (disjoint_intervalInvSet_tailInvSet ω i j)]
  congr 1; ext k; simp only [mem_tailInvSet, Finset.mem_union, mem_intervalInvSet]
  constructor
  · rintro ⟨hik, hlt⟩
    rcases lt_trichotomy k j with hkj | rfl | hjk
    · exact Or.inl ⟨hik, hkj, hlt⟩
    · exact absurd hlt (lt_asymm hω)
    · exact Or.inr ⟨hjk, hlt⟩
  · rintro (⟨hik, _, hlt⟩ | ⟨hjk, hlt⟩)
    · exact ⟨hik, hlt⟩
    · exact ⟨lt_trans hij hjk, hlt⟩

/-- Decomposition of `ω.lehmerCode i` at a right inversion `i < j`, `ω j < ω i`. -/
theorem lehmerCode_eq_intervalInvCount_add_one_add_tailInvCount {ω : Perm (Fin n)} {i j : Fin n}
    (hij : i < j) (hω : ω j < ω i) :
    ω.lehmerCode i = ω.intervalInvCount i j + 1 + ω.tailInvCount i j := by
  have hjnot : j ∉ ω.intervalInvSet i j ∪ ω.tailInvSet i j := by
    simp only [Finset.mem_union, mem_intervalInvSet, mem_tailInvSet, lt_self_iff_false,
      false_and, and_false, or_self, not_false_eq_true]
  have heq : ω.tailInvSet i i = insert j (ω.intervalInvSet i j ∪ ω.tailInvSet i j) := by
    ext k; simp only [mem_tailInvSet, Finset.mem_insert, Finset.mem_union, mem_intervalInvSet]
    constructor
    · rintro ⟨hik, hlt⟩
      rcases lt_trichotomy k j with hkj | rfl | hjk
      · exact Or.inr (Or.inl ⟨hik, hkj, hlt⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hjk, hlt⟩)
    · rintro (rfl | ⟨hik, _, hlt⟩ | ⟨hjk, hlt⟩)
      · exact ⟨hij, hω⟩
      · exact ⟨hik, hlt⟩
      · exact ⟨lt_trans hij hjk, hlt⟩
  have hcard := congrArg Finset.card heq
  rw [Finset.card_insert_of_notMem hjnot,
    Finset.card_union_of_disjoint (disjoint_intervalInvSet_tailInvSet ω i j)] at hcard
  rw [← ω.tailInvCount_self_eq_lehmerCode i, tailInvCount_def, intervalInvCount_def,
    tailInvCount_def, hcard]
  omega

/-- Adjacent interval inversion sets `ω.intervalInvSet i a` and `ω.intervalInvSet a b` are
disjoint. -/
theorem disjoint_intervalInvSet_right (ω : Perm (Fin n)) (i a b : Fin n) :
    _root_.Disjoint (ω.intervalInvSet i a) (ω.intervalInvSet a b) := by
  rw [Finset.disjoint_left]; intro k hk1 hk2
  rw [mem_intervalInvSet] at hk1 hk2; exact lt_asymm hk1.2.1 hk2.1

/-- Whenever `ω i < ω a`, every index in `ω.intervalInvSet i b` lies in either
`ω.intervalInvSet i a` or `ω.intervalInvSet a b`. -/
theorem intervalInvSet_subset_union {ω : Perm (Fin n)} {i a b : Fin n} (hω : ω i < ω a) :
    ω.intervalInvSet i b ⊆ ω.intervalInvSet i a ∪ ω.intervalInvSet a b := by
  intro k hk; rw [mem_intervalInvSet] at hk
  rw [Finset.mem_union, mem_intervalInvSet, mem_intervalInvSet]
  rcases lt_trichotomy k a with hka | rfl | hak
  · exact Or.inl ⟨hk.1, hka, hk.2.2⟩
  · exact absurd hk.2.2 (lt_asymm hω)
  · exact Or.inr ⟨hak, hk.2.1, lt_trans hk.2.2 hω⟩

/-- For `i ≤ a ≤ b` and `ω i < ω a`, `ω.intervalInvSet i b` equals the union of
`ω.intervalInvSet i a` and the subset of `ω.intervalInvSet a b` with values below `ω i`. -/
theorem intervalInvSet_eq_union_filter {ω : Perm (Fin n)} {i a b : Fin n} (hia : i ≤ a)
    (hab : a ≤ b) (hω : ω i < ω a) :
    ω.intervalInvSet i b =
      ω.intervalInvSet i a ∪ (ω.intervalInvSet a b).filter fun k ↦ ω k < ω i := by
  ext k; simp only [mem_intervalInvSet, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hik, hkb, hki⟩
    rcases lt_trichotomy k a with hka | rfl | hak
    · exact Or.inl ⟨hik, hka, hki⟩
    · exact absurd hki (lt_asymm hω)
    · exact Or.inr ⟨⟨hak, hkb, lt_trans hki hω⟩, hki⟩
  · rintro (⟨hik, hka, hki⟩ | ⟨⟨hak, hkb, _⟩, hki⟩)
    · exact ⟨hik, lt_of_lt_of_le hka hab, hki⟩
    · exact ⟨lt_of_le_of_lt hia hak, hkb, hki⟩

/-- Subadditivity of interval inversion counts: whenever `ω i < ω a`,
`ω.intervalInvCount i b ≤ ω.intervalInvCount i a + ω.intervalInvCount a b`. -/
theorem intervalInvCount_le_add {ω : Perm (Fin n)} {i a b : Fin n} (hω : ω i < ω a) :
    ω.intervalInvCount i b ≤ ω.intervalInvCount i a + ω.intervalInvCount a b := by
  rw [intervalInvCount_def, intervalInvCount_def, intervalInvCount_def]
  exact le_trans (Finset.card_le_card (intervalInvSet_subset_union hω)) (Finset.card_union_le _ _)

/-- When `ω i < ω j`, every tail inversion of `i` past `j` is a right inversion of `j`. -/
theorem tailInvSet_subset_tailInvSet_self {ω : Perm (Fin n)} {i j : Fin n} (hω : ω i < ω j) :
    ω.tailInvSet i j ⊆ ω.tailInvSet j j := fun _ hk ↦ by
  rw [mem_tailInvSet] at hk ⊢; exact ⟨hk.1, lt_trans hk.2 hω⟩

/-- When `ω i < ω j`, the tail inversion count past `j` is at most `ω.lehmerCode j`. -/
theorem tailInvCount_le_lehmerCode {ω : Perm (Fin n)} {i j : Fin n} (hω : ω i < ω j) :
    ω.tailInvCount i j ≤ ω.lehmerCode j := by
  rw [← ω.tailInvCount_self_eq_lehmerCode j, tailInvCount_def, tailInvCount_def]
  exact Finset.card_le_card (tailInvSet_subset_tailInvSet_self hω)

/-- Fundamental Lehmer code inequality at a non-inversion pair `i < j`, `ω i < ω j`:
`ω.lehmerCode i ≤ ω.lehmerCode j + ω.intervalInvCount i j`. -/
theorem lehmerCode_le_lehmerCode_add_intervalInvCount {ω : Perm (Fin n)} {i j : Fin n}
    (hij : i < j) (hω : ω i < ω j) :
    ω.lehmerCode i ≤ ω.lehmerCode j + ω.intervalInvCount i j := by
  rw [lehmerCode_eq_intervalInvCount_add_tailInvCount hij hω]
  have := tailInvCount_le_lehmerCode hω; omega

/-- Positivity characterization for `ω.tailInvCount i j`. -/
theorem tailInvCount_pos_iff {ω : Perm (Fin n)} {i j : Fin n} :
    0 < ω.tailInvCount i j ↔ ∃ k : Fin n, j < k ∧ ω k < ω i := by
  rw [tailInvCount_def, Finset.card_pos]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, mem_tailInvSet.mp hk⟩,
    fun ⟨k, hjk, hω⟩ ↦ ⟨k, mem_tailInvSet.mpr ⟨hjk, hω⟩⟩⟩

/-- Existence of at least two tail inversions past `j` for `i`. -/
theorem two_le_tailInvCount_iff {ω : Perm (Fin n)} {i j : Fin n} :
    2 ≤ ω.tailInvCount i j ↔
      ∃ k l : Fin n, j < k ∧ k < l ∧ ω k < ω i ∧ ω l < ω i := by
  rw [tailInvCount_def, show (2 ≤ (ω.tailInvSet i j).card) ↔ 1 < (ω.tailInvSet i j).card by omega,
    Finset.one_lt_card_iff]
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    rw [mem_tailInvSet] at ha hb
    rcases hab.lt_or_gt with hlt | hgt
    · exact ⟨a, b, ha.1, hlt, ha.2, hb.2⟩
    · exact ⟨b, a, hb.1, hgt, hb.2, ha.2⟩
  · rintro ⟨k, l, hjk, hkl, hωk, hωl⟩
    exact ⟨k, l, mem_tailInvSet.mpr ⟨hjk, hωk⟩, mem_tailInvSet.mpr ⟨lt_trans hjk hkl, hωl⟩, hkl.ne⟩

end IntervalAndTailInversions

section WeakOrderBridge

variable {n : ℕ}

/-- For `i < j`, `Equiv.swap i j` is a right reflection inversion of `ω` in
`TauCeti.permCoxeterSystem n` if and only if `(i, j)` is an inversion of `ω`. -/
theorem mem_rightInversions_permCoxeterSystem_swap_iff {ω : Perm (Fin n)} {i j : Fin n}
    (hij : i < j) :
    Equiv.swap i j ∈ (TauCeti.permCoxeterSystem n).rightInversions ω ↔
      (i, j) ∈ Finset.univ.inversions ω := by
  rw [CoxeterSystem.mem_rightInversions, Finset.mem_inversions]
  simp only [Finset.mem_univ, true_and, hij]
  constructor
  · intro h
    have hlt : (TauCeti.permCoxeterSystem n).length (ω * Equiv.swap i j) <
        (TauCeti.permCoxeterSystem n).length ω := h.2
    rcases (ω.injective.ne hij.ne).lt_or_gt with hω | hω
    · exfalso; have := length_mul_swap_eq ω hij hω; omega
    · exact hω
  · intro hω
    refine ⟨isReflection_permCoxeterSystem_swap hij.ne, ?_⟩
    have hσ : (ω * Equiv.swap i j) i < (ω * Equiv.swap i j) j := by simpa using hω
    have hlen := length_mul_swap_eq (ω * Equiv.swap i j) hij hσ
    rw [Equiv.mul_swap_mul_self] at hlen; omega

/-- Inclusion of inversion sets on `Finset.univ` is equivalent to the left weak Bruhat order
relation on `TauCeti.permCoxeterSystem n`. -/
theorem inversions_subset_iff_leftWeakLE {σ ω : Perm (Fin n)} :
    Finset.univ.inversions σ ⊆ Finset.univ.inversions ω ↔
      (TauCeti.permCoxeterSystem n).LeftWeakLE σ ω := by
  rw [(TauCeti.permCoxeterSystem n).leftWeakLE_iff_rightInversions_subset]
  constructor
  · intro hsub t ht
    obtain ⟨i, j, hij, rfl⟩ := isReflection_permCoxeterSystem_iff.mp
      ((TauCeti.permCoxeterSystem n).isReflection_of_mem_rightInversions ht)
    rw [mem_rightInversions_permCoxeterSystem_swap_iff hij] at ht ⊢
    exact hsub ht
  · intro hsub ⟨i, j⟩ hp
    have hij : i < j := (Finset.mem_inversions.mp hp).2.2.1
    rw [← mem_rightInversions_permCoxeterSystem_swap_iff hij] at hp ⊢
    exact hsub hp

end WeakOrderBridge

section WeakOrderAndLehmerCodeIntervals

variable {n : ℕ}

/-- The lower interval $\Lambda_\omega = \{\sigma \in S_n \mid \mathrm{Inv}(\sigma) \subseteq
\mathrm{Inv}(\omega)\}$ in the left weak Bruhat order below `ω`. -/
def weakOrderInterval (ω : Perm (Fin n)) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun σ : Perm (Fin n) ↦
    Finset.univ.inversions σ ⊆ Finset.univ.inversions ω

theorem weakOrderInterval_def (ω : Perm (Fin n)) :
    ω.weakOrderInterval =
      Finset.univ.filter fun σ : Perm (Fin n) ↦
        Finset.univ.inversions σ ⊆ Finset.univ.inversions ω := rfl

@[simp, grind =]
theorem mem_weakOrderInterval_iff {ω σ : Perm (Fin n)} :
    σ ∈ ω.weakOrderInterval ↔ Finset.univ.inversions σ ⊆ Finset.univ.inversions ω := by
  simp [weakOrderInterval_def]

/-- Membership in `ω.weakOrderInterval` is equivalent to `(TauCeti.permCoxeterSystem n).LeftWeakLE
σ ω`. -/
theorem mem_weakOrderInterval_iff_leftWeakLE {ω σ : Perm (Fin n)} :
    σ ∈ ω.weakOrderInterval ↔ (TauCeti.permCoxeterSystem n).LeftWeakLE σ ω := by
  rw [mem_weakOrderInterval_iff, inversions_subset_iff_leftWeakLE]

/-- The identity permutation belongs to every weak-order interval `ω.weakOrderInterval`. -/
theorem one_mem_weakOrderInterval (ω : Perm (Fin n)) :
    (1 : Perm (Fin n)) ∈ ω.weakOrderInterval := by
  rw [mem_weakOrderInterval_iff_leftWeakLE]; exact (TauCeti.permCoxeterSystem n).one_leftWeakLE ω

/-- Every permutation `ω` belongs to its own weak-order interval `ω.weakOrderInterval`. -/
theorem self_mem_weakOrderInterval (ω : Perm (Fin n)) : ω ∈ ω.weakOrderInterval := by
  rw [mem_weakOrderInterval_iff]

/-- The weak-order interval below the identity permutation is the singleton `{1}`. -/
@[simp, grind =]
theorem weakOrderInterval_one (n : ℕ) : (1 : Perm (Fin n)).weakOrderInterval = {1} := by
  ext σ; rw [mem_weakOrderInterval_iff_leftWeakLE, Finset.mem_singleton,
    (TauCeti.permCoxeterSystem n).leftWeakLE_one_iff]

/-- The weak-order interval below `Fin.revPerm` is all of `Perm (Fin n)`. -/
@[simp, grind =]
theorem weakOrderInterval_revPerm (n : ℕ) :
    (Fin.revPerm : Perm (Fin n)).weakOrderInterval = Finset.univ := by
  ext σ; simp only [mem_weakOrderInterval_iff, Finset.mem_univ, iff_true]
  intro p hp
  have hij := (Finset.mem_inversions.mp hp).2.2.1
  exact Finset.mem_inversions.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _, hij, Fin.rev_lt_rev.mpr hij⟩

/-- The image $\mathbf{c}(\Lambda_\omega)$ of the lower left weak-order interval below `ω`
under the Lehmer code map `Equiv.Perm.lehmerCode`. -/
def lehmerCodeInterval (ω : Perm (Fin n)) : Finset (Fin n → ℕ) :=
  ω.weakOrderInterval.image lehmerCode

theorem lehmerCodeInterval_def (ω : Perm (Fin n)) :
    ω.lehmerCodeInterval = ω.weakOrderInterval.image lehmerCode := rfl

theorem mem_lehmerCodeInterval_iff_exists {ω : Perm (Fin n)} {v : Fin n → ℕ} :
    v ∈ ω.lehmerCodeInterval ↔ ∃ σ : Perm (Fin n), σ ∈ ω.weakOrderInterval ∧ σ.lehmerCode = v := by
  simp [lehmerCodeInterval_def]

/-- The zero function belongs to every Lehmer code interval `ω.lehmerCodeInterval`. -/
theorem zero_mem_lehmerCodeInterval (ω : Perm (Fin n)) :
    (0 : Fin n → ℕ) ∈ ω.lehmerCodeInterval :=
  mem_lehmerCodeInterval_iff_exists.mpr
    ⟨1, one_mem_weakOrderInterval ω, funext fun i ↦ lehmerCode_one i⟩

/-- The Lehmer code `ω.lehmerCode` belongs to `ω.lehmerCodeInterval`. -/
theorem lehmerCode_mem_lehmerCodeInterval (ω : Perm (Fin n)) :
    ω.lehmerCode ∈ ω.lehmerCodeInterval :=
  mem_lehmerCodeInterval_iff_exists.mpr ⟨ω, self_mem_weakOrderInterval ω, rfl⟩

/-- Because `Equiv.Perm.lehmerCode` is injective, `ω.lehmerCodeInterval` and
`ω.weakOrderInterval` have the same cardinality. -/
theorem card_lehmerCodeInterval (ω : Perm (Fin n)) :
    ω.lehmerCodeInterval.card = ω.weakOrderInterval.card := by
  rw [lehmerCodeInterval_def, Finset.card_image_of_injective _ lehmerCode_injective]

/-- The Lehmer code interval below the identity permutation has cardinality `1`. -/
theorem card_lehmerCodeInterval_one (n : ℕ) :
    (1 : Perm (Fin n)).lehmerCodeInterval.card = 1 := by
  rw [card_lehmerCodeInterval, weakOrderInterval_one, Finset.card_singleton]

/-- The Lehmer code interval below `Fin.revPerm` has cardinality `n!`. -/
theorem card_lehmerCodeInterval_revPerm (n : ℕ) :
    (Fin.revPerm : Perm (Fin n)).lehmerCodeInterval.card = n.factorial := by
  rw [card_lehmerCodeInterval, weakOrderInterval_revPerm, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]

/-- If `Finset.univ.inversions σ ⊆ Finset.univ.inversions ω`, then `σ.lehmerCode ≤ ω.lehmerCode`
pointwise. -/
theorem lehmerCode_le_of_inversions_subset {σ ω : Perm (Fin n)}
    (h : Finset.univ.inversions σ ⊆ Finset.univ.inversions ω) (i : Fin n) :
    σ.lehmerCode i ≤ ω.lehmerCode i := by
  rw [← σ.tailInvCount_self_eq_lehmerCode i, ← ω.tailInvCount_self_eq_lehmerCode i,
    tailInvCount_def, tailInvCount_def]
  refine Finset.card_le_card fun k hk ↦ ?_
  rw [mem_tailInvSet] at hk ⊢
  exact ⟨hk.1, (Finset.mem_inversions.mp (h ((Finset.mem_inversions (p := (i, k))).mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _, hk.1, hk.2⟩))).2.2.2⟩

/-- Inversion-set inclusion implies inclusion of corresponding interval inversion sets. -/
theorem intervalInvSet_subset_of_inversions_subset {σ ω : Perm (Fin n)}
    (h : Finset.univ.inversions σ ⊆ Finset.univ.inversions ω) (i j : Fin n) :
    σ.intervalInvSet i j ⊆ ω.intervalInvSet i j := fun k hk ↦ by
  rw [mem_intervalInvSet] at hk ⊢
  exact ⟨hk.1, hk.2.1, (Finset.mem_inversions.mp (h ((Finset.mem_inversions (p := (i, k))).mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _, hk.1, hk.2.2⟩))).2.2.2⟩

/-- Inversion-set inclusion implies pointwise monotonicity of interval inversion counts. -/
theorem intervalInvCount_le_of_inversions_subset {σ ω : Perm (Fin n)}
    (h : Finset.univ.inversions σ ⊆ Finset.univ.inversions ω) (i j : Fin n) :
    σ.intervalInvCount i j ≤ ω.intervalInvCount i j :=
  Finset.card_le_card (intervalInvSet_subset_of_inversions_subset h i j)

end WeakOrderAndLehmerCodeIntervals

section DenoncourtCharacterization

variable {n : ℕ}

/-- **Denoncourt's inequality characterization of left weak order**:
`Finset.univ.inversions σ ⊆ Finset.univ.inversions ω` holds if and only if for every
non-inversion pair `i < j` with `ω i < ω j`,
`σ.lehmerCode i ≤ σ.lehmerCode j + ω.intervalInvCount i j`. -/
theorem inversions_subset_iff_forall_lt_lehmerCode_le {σ ω : Perm (Fin n)} :
    Finset.univ.inversions σ ⊆ Finset.univ.inversions ω ↔
      ∀ i j : Fin n, i < j → ω i < ω j →
        σ.lehmerCode i ≤ σ.lehmerCode j + ω.intervalInvCount i j := by
  constructor
  · intro hsub i j hij hω
    have hσnot : (i, j) ∉ Finset.univ.inversions σ := fun hmem ↦
      lt_asymm hω (Finset.mem_inversions.mp (hsub hmem)).2.2.2
    have hσ : σ i < σ j := (σ.injective.ne hij.ne).lt_or_gt.resolve_right fun h ↦
      hσnot (Finset.mem_inversions.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij, h⟩)
    have := lehmerCode_le_lehmerCode_add_intervalInvCount hij hσ
    have := intervalInvCount_le_of_inversions_subset hsub i j
    omega
  · intro hineq; by_contra hnot
    set S : Finset (Fin n × Fin n) := Finset.univ.inversions σ \ Finset.univ.inversions ω
    have hS : S.Nonempty := by
      obtain ⟨p, hpσ, hpω⟩ := Finset.not_subset.mp hnot
      exact ⟨p, Finset.mem_sdiff.mpr ⟨hpσ, hpω⟩⟩
    obtain ⟨⟨i, j⟩, hijS, hmax⟩ := Finset.exists_max_image S Prod.fst hS
    rw [Finset.mem_sdiff] at hijS
    have hσinv := Finset.mem_inversions.mp hijS.1
    have hij : i < j := hσinv.2.2.1
    have hσji : σ j < σ i := hσinv.2.2.2
    have hωij : ω i < ω j := (ω.injective.ne hij.ne).lt_or_gt.resolve_right fun h ↦
      hijS.2 (Finset.mem_inversions.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij, h⟩)
    have hdecomp := lehmerCode_eq_intervalInvCount_add_one_add_tailInvCount hij hσji
    have htail : σ.lehmerCode j ≤ σ.tailInvCount i j := by
      rw [← σ.tailInvCount_self_eq_lehmerCode j, tailInvCount_def, tailInvCount_def]
      exact Finset.card_le_card fun k hk ↦ by
        rw [mem_tailInvSet] at hk ⊢; exact ⟨hk.1, lt_trans hk.2 hσji⟩
    have hbound := hineq i j hij hωij
    have hlt_card : σ.intervalInvCount i j < ω.intervalInvCount i j := by omega
    obtain ⟨k, hkω, hkσ⟩ := Finset.not_subset.mp fun hs : ω.intervalInvSet i j ⊆
        σ.intervalInvSet i j ↦ lt_irrefl _ (lt_of_lt_of_le hlt_card (Finset.card_le_card hs))
    rw [mem_intervalInvSet] at hkω
    have hσik : σ i < σ k := (σ.injective.ne hkω.1.ne).lt_or_gt.resolve_right fun h ↦
      hkσ (mem_intervalInvSet.mpr ⟨hkω.1, hkω.2.1, h⟩)
    have hkjS : (k, j) ∈ S := Finset.mem_sdiff.mpr
      ⟨Finset.mem_inversions.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _, hkω.2.1, lt_trans hσji hσik⟩,
        fun hmem ↦ lt_asymm (lt_trans hkω.2.2 hωij) (Finset.mem_inversions.mp hmem).2.2.2⟩
    exact absurd (hmax (k, j) hkjS) (not_le_of_gt hkω.1)

/-- **Characterization of Lehmer code intervals**: a function `v : Fin n → ℕ` belongs to
`ω.lehmerCodeInterval` if and only if `v i ≤ ω.lehmerCode i` for all `i` and
`v i ≤ v j + ω.intervalInvCount i j` whenever `i < j` and `ω i < ω j`. -/
theorem mem_lehmerCodeInterval_iff {ω : Perm (Fin n)} {v : Fin n → ℕ} :
    v ∈ ω.lehmerCodeInterval ↔
      (∀ i : Fin n, v i ≤ ω.lehmerCode i) ∧
        ∀ i j : Fin n, i < j → ω i < ω j → v i ≤ v j + ω.intervalInvCount i j := by
  constructor
  · intro hv
    obtain ⟨σ, hσ, rfl⟩ := mem_lehmerCodeInterval_iff_exists.mp hv
    rw [mem_weakOrderInterval_iff] at hσ
    exact ⟨lehmerCode_le_of_inversions_subset hσ,
      inversions_subset_iff_forall_lt_lehmerCode_le.mp hσ⟩
  · rintro ⟨hle, hineq⟩
    have hvlt : ∀ i : Fin n, v i < n - i.val := fun i ↦ lt_of_le_of_lt (hle i) (ω.lehmerCode_lt i)
    set σ : Perm (Fin n) := (lehmerCodeEquiv n).symm ⟨v, hvlt⟩
    have hcode : σ.lehmerCode = v := lehmerCode_lehmerCodeEquiv_symm ⟨v, hvlt⟩
    refine mem_lehmerCodeInterval_iff_exists.mpr ⟨σ, ?_, hcode⟩
    rw [mem_weakOrderInterval_iff, inversions_subset_iff_forall_lt_lehmerCode_le]
    simpa only [hcode] using hineq

/-- Canonical bijection between the lower left weak-order interval `ω.weakOrderInterval` and
its Lehmer code image `ω.lehmerCodeInterval`. -/
noncomputable def weakOrderIntervalEquivLehmerCodeInterval (ω : Perm (Fin n)) :
    ↥(ω.weakOrderInterval) ≃ ↥(ω.lehmerCodeInterval) :=
  Equiv.ofBijective
    (fun σ ↦ ⟨σ.val.lehmerCode, mem_lehmerCodeInterval_iff_exists.mpr ⟨σ.val, σ.property, rfl⟩⟩)
    (by
      refine ⟨fun _ _ h ↦ Subtype.ext (lehmerCode_injective (congrArg Subtype.val h)), fun v ↦ ?_⟩
      obtain ⟨σ, hσ, heq⟩ := mem_lehmerCodeInterval_iff_exists.mp v.property
      exact ⟨⟨σ, hσ⟩, Subtype.ext heq⟩)

@[simp, grind =]
theorem weakOrderIntervalEquivLehmerCodeInterval_apply (ω : Perm (Fin n))
    (σ : ↥(ω.weakOrderInterval)) :
    (ω.weakOrderIntervalEquivLehmerCodeInterval σ).val = σ.val.lehmerCode := rfl

@[simp, grind =]
theorem lehmerCode_weakOrderIntervalEquivLehmerCodeInterval_symm (ω : Perm (Fin n))
    (v : ↥(ω.lehmerCodeInterval)) :
    (ω.weakOrderIntervalEquivLehmerCodeInterval.symm v).val.lehmerCode = v.val :=
  congrArg Subtype.val (ω.weakOrderIntervalEquivLehmerCodeInterval.apply_symm_apply v)

end DenoncourtCharacterization

section DistributiveLatticeAndBirkhoff

variable {n : ℕ}

/-- Pointwise join (`⊔`) preserves membership in `ω.lehmerCodeInterval`. -/
theorem sup_mem_lehmerCodeInterval {ω : Perm (Fin n)} {u v : Fin n → ℕ}
    (hu : u ∈ ω.lehmerCodeInterval) (hv : v ∈ ω.lehmerCodeInterval) :
    u ⊔ v ∈ ω.lehmerCodeInterval := by
  rw [mem_lehmerCodeInterval_iff] at hu hv ⊢
  refine ⟨fun i ↦ sup_le (hu.1 i) (hv.1 i), fun i j hij hω ↦ ?_⟩
  exact max_le (le_trans (hu.2 i j hij hω) (Nat.add_le_add_right (le_max_left _ _) _))
    (le_trans (hv.2 i j hij hω) (Nat.add_le_add_right (le_max_right _ _) _))

/-- Pointwise meet (`⊓`) preserves membership in `ω.lehmerCodeInterval`. -/
theorem inf_mem_lehmerCodeInterval {ω : Perm (Fin n)} {u v : Fin n → ℕ}
    (hu : u ∈ ω.lehmerCodeInterval) (hv : v ∈ ω.lehmerCodeInterval) :
    u ⊓ v ∈ ω.lehmerCodeInterval := by
  rw [mem_lehmerCodeInterval_iff] at hu hv ⊢
  refine ⟨fun i ↦ le_trans (min_le_left _ _) (hu.1 i), fun i j hij hω ↦ ?_⟩
  change min (u i) (v i) ≤ min (u j) (v j) + ω.intervalInvCount i j
  rcases le_total (u j) (v j) with hle | hle
  · rw [min_eq_left hle]; exact le_trans (min_le_left _ _) (hu.2 i j hij hω)
  · rw [min_eq_right hle]; exact le_trans (min_le_right _ _) (hv.2 i j hij hω)

/-- The distributive lattice structure on `↥(ω.lehmerCodeInterval)` given by pointwise join and
meet in `Fin n → ℕ`, extending `Subtype.partialOrder` without instance diamonds. -/
instance instDistribLatticeLehmerCodeInterval (ω : Perm (Fin n)) :
    DistribLattice ↥(ω.lehmerCodeInterval) :=
  { Subtype.partialOrder (· ∈ ω.lehmerCodeInterval) with
    sup := fun u v ↦ ⟨u.val ⊔ v.val, sup_mem_lehmerCodeInterval u.property v.property⟩
    le_sup_left := fun u v ↦ le_sup_left (a := u.val) (b := v.val)
    le_sup_right := fun u v ↦ le_sup_right (a := u.val) (b := v.val)
    sup_le := fun _ _ _ hu hv ↦ sup_le (α := Fin n → ℕ) hu hv
    inf := fun u v ↦ ⟨u.val ⊓ v.val, inf_mem_lehmerCodeInterval u.property v.property⟩
    inf_le_left := fun u v ↦ inf_le_left (a := u.val) (b := v.val)
    inf_le_right := fun u v ↦ inf_le_right (a := u.val) (b := v.val)
    le_inf := fun _ _ _ hu hv ↦ le_inf (α := Fin n → ℕ) hu hv
    le_sup_inf := fun u v w ↦ le_sup_inf (x := u.val) (y := v.val) (z := w.val) }

@[simp, grind =]
theorem val_sup_lehmerCodeInterval {ω : Perm (Fin n)} (u v : ↥(ω.lehmerCodeInterval)) :
    (u ⊔ v).val = u.val ⊔ v.val := rfl

@[simp, grind =]
theorem val_inf_lehmerCodeInterval {ω : Perm (Fin n)} (u v : ↥(ω.lehmerCodeInterval)) :
    (u ⊓ v).val = u.val ⊓ v.val := rfl

/-- The bounded order structure on `↥(ω.lehmerCodeInterval)`, with bottom element `0` and top
element `ω.lehmerCode`. -/
instance instBoundedOrderLehmerCodeInterval (ω : Perm (Fin n)) :
    BoundedOrder ↥(ω.lehmerCodeInterval) where
  top := ⟨ω.lehmerCode, lehmerCode_mem_lehmerCodeInterval ω⟩
  le_top u := (mem_lehmerCodeInterval_iff.mp u.property).1
  bot := ⟨0, zero_mem_lehmerCodeInterval ω⟩
  bot_le _ _ := Nat.zero_le _

@[simp]
theorem val_bot_lehmerCodeInterval (ω : Perm (Fin n)) :
    ((⊥ : ↥(ω.lehmerCodeInterval)) : Fin n → ℕ) = 0 := rfl

@[simp]
theorem val_top_lehmerCodeInterval (ω : Perm (Fin n)) :
    ((⊤ : ↥(ω.lehmerCodeInterval)) : Fin n → ℕ) = ω.lehmerCode := rfl

/-- Birkhoff order-ideal representation for the finite distributive lattice
`↥(ω.lehmerCodeInterval)`, identifying it with the lower sets of its join-irreducible
elements. -/
noncomputable def lehmerCodeIntervalIsoLowerSetSupIrred (ω : Perm (Fin n)) :
    ↥(ω.lehmerCodeInterval) ≃o LowerSet {v : ↥(ω.lehmerCodeInterval) // SupIrred v} :=
  OrderIso.lowerSetSupIrredOfFinite ↥(ω.lehmerCodeInterval)

theorem lehmerCodeIntervalIsoLowerSetSupIrred_def (ω : Perm (Fin n)) :
    ω.lehmerCodeIntervalIsoLowerSetSupIrred =
      OrderIso.lowerSetSupIrredOfFinite ↥(ω.lehmerCodeInterval) := rfl

@[simp, grind =]
theorem mem_lehmerCodeIntervalIsoLowerSetSupIrred_iff {ω : Perm (Fin n)}
    (u : ↥(ω.lehmerCodeInterval)) (v : {v : ↥(ω.lehmerCodeInterval) // SupIrred v}) :
    v ∈ ω.lehmerCodeIntervalIsoLowerSetSupIrred u ↔ v.val ≤ u := Iff.rfl

/-- Inverse formula for `Equiv.Perm.lehmerCodeIntervalIsoLowerSetSupIrred`: a lower set of
join-irreducibles maps to the join of its elements. -/
theorem lehmerCodeIntervalIsoLowerSetSupIrred_symm_apply (ω : Perm (Fin n))
    (I : LowerSet {v : ↥(ω.lehmerCodeInterval) // SupIrred v}) :
    ω.lehmerCodeIntervalIsoLowerSetSupIrred.symm I =
      (I : Set {v : ↥(ω.lehmerCodeInterval) // SupIrred v}).toFinite.toFinset.sup Subtype.val :=
  OrderIso.lowerSetSupIrredOfFinite_symm_apply _ I

end DistributiveLatticeAndBirkhoff

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 3`: the Lehmer code interval of `finRotate 3`
(`231`) consists of the three codes `(0, 0, 0)`, `(0, 1, 0)`, and `(1, 1, 0)`. -/
theorem lehmerCodeInterval_finRotate_three :
    (finRotate 3).lehmerCodeInterval =
      {(0 : Fin 3 → ℕ), (Equiv.swap (1 : Fin 3) 2).lehmerCode, (finRotate 3).lehmerCode} := by
  have hc0 : (finRotate 3).lehmerCode 0 = 1 := lehmerCode_finRotate_three.1
  have hc1 : (finRotate 3).lehmerCode 1 = 1 := lehmerCode_finRotate_three.2.1
  have hc2 : (finRotate 3).lehmerCode 2 = 0 := lehmerCode_finRotate_three.2.2
  have hs0 : (Equiv.swap (1 : Fin 3) 2).lehmerCode 0 = 0 := by decide
  have hs1 : (Equiv.swap (1 : Fin 3) 2).lehmerCode 1 = 1 := by decide
  have hs2 : (Equiv.swap (1 : Fin 3) 2).lehmerCode 2 = 0 := by decide
  have hc01 : (finRotate 3).intervalInvCount 0 1 = 0 := by decide
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hv
    rw [mem_lehmerCodeInterval_iff] at hv
    have hv0 : v 0 ≤ 1 := hc0 ▸ hv.1 0
    have hv1 : v 1 ≤ 1 := hc1 ▸ hv.1 1
    have hv2 : v 2 = 0 := Nat.eq_zero_of_le_zero (hc2 ▸ hv.1 2)
    have h01 : v 0 ≤ v 1 := by have := hv.2 0 1 (by decide) (by decide); omega
    have hcases : (v 0 = 0 ∧ v 1 = 0) ∨ (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 1 ∧ v 1 = 1) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; ext i; fin_cases i <;> simp [h0, h1, hv2]
    · right; left; ext i; fin_cases i <;> simp [h0, h1, hv2, hs0, hs1, hs2]
    · right; right; ext i; fin_cases i <;> simp [h0, h1, hv2, hc0, hc1, hc2]
  · rintro (rfl | rfl | rfl)
    · exact zero_mem_lehmerCodeInterval _
    · refine mem_lehmerCodeInterval_iff_exists.mpr ⟨Equiv.swap 1 2, ?_, rfl⟩
      rw [mem_weakOrderInterval_iff]
      rintro ⟨a, b⟩ hab
      rw [Finset.mem_inversions] at hab ⊢
      have h1 := hab.2.2.1; have h2 := hab.2.2.2
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, h1, ?_⟩
      revert h1 h2; fin_cases a <;> fin_cases b <;> decide
    · exact lehmerCode_mem_lehmerCodeInterval _

/-- Concrete `[Nontrivial]` witness on `Fin 3`: the Lehmer code interval of `finRotate 3`
has cardinality `3`. -/
theorem card_lehmerCodeInterval_finRotate_three :
    (finRotate 3).lehmerCodeInterval.card = 3 := by
  rw [lehmerCodeInterval_finRotate_three]
  have h1 : (0 : Fin 3 → ℕ) ≠ (Equiv.swap (1 : Fin 3) 2).lehmerCode := fun h ↦
    absurd (congrFun h 1) (by decide)
  have h2 : (0 : Fin 3 → ℕ) ≠ (finRotate 3).lehmerCode := fun h ↦
    absurd (congrFun h 0) (by decide)
  have h3 : (Equiv.swap (1 : Fin 3) 2).lehmerCode ≠ (finRotate 3).lehmerCode := fun h ↦
    absurd (congrFun h 0) (by decide)
  simp [Finset.card_insert_of_notMem, h1, h2, h3]

/-- Concrete `[Nontrivial]` witness on `Fin 3`: the lower left weak-order interval below
`finRotate 3` (`231`) has cardinality `3`. -/
theorem card_weakOrderInterval_finRotate_three :
    (finRotate 3).weakOrderInterval.card = 3 := by
  rw [← card_lehmerCodeInterval, card_lehmerCodeInterval_finRotate_three]

/-- Concrete `[Nontrivial]` witness on `Fin 3`: the Lehmer code interval of `1` has
cardinality `1`. -/
theorem card_lehmerCodeInterval_one_three :
    (1 : Perm (Fin 3)).lehmerCodeInterval.card = 1 :=
  card_lehmerCodeInterval_one 3

/-- Concrete `[Nontrivial]` witness on `Fin 3`: the Lehmer code interval of `Fin.revPerm`
(`321`) contains all `6` Lehmer codes of `Perm (Fin 3)`. -/
theorem card_lehmerCodeInterval_revPerm_three :
    (Fin.revPerm : Perm (Fin 3)).lehmerCodeInterval.card = 6 :=
  card_lehmerCodeInterval_revPerm 3

/-- Negative witness on `Fin 3`: pointwise inequality of Lehmer codes does not imply left weak
order inclusion. For `σ = Equiv.swap 0 1` (`213`, code `(1, 0, 0)`) and `ω = finRotate 3`
(`231`, code `(1, 1, 0)`), `σ.lehmerCode ≤ ω.lehmerCode` pointwise, yet
`σ ∉ ω.weakOrderInterval` (so `¬ Finset.univ.inversions σ ⊆ Finset.univ.inversions ω`). -/
theorem not_inversions_subset_of_lehmerCode_le_witness :
    (Equiv.swap (0 : Fin 3) 1).lehmerCode ≤ (finRotate 3).lehmerCode ∧
      Equiv.swap (0 : Fin 3) 1 ∉ (finRotate 3).weakOrderInterval := by
  refine ⟨fun i ↦ by fin_cases i <;> decide, fun hmem ↦ ?_⟩
  rw [mem_weakOrderInterval_iff] at hmem
  have h01 : ((0 : Fin 3), (1 : Fin 3)) ∈ Finset.univ.inversions (Equiv.swap (0 : Fin 3) 1) :=
    Finset.mem_inversions.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, by decide, by decide⟩
  exact absurd (Finset.mem_inversions.mp (hmem h01)).2.2.2 (by decide)

end Witnesses

end Equiv.Perm
