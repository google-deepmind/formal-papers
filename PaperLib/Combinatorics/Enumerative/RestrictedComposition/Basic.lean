module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Nat.ModEq
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Restricted Compositions: Definitions, Boundary Cases, and Generating Series

This module defines the restricted composition sets appearing in the enumeration theorems of
Munagi (2012) and Huang (2020), establishes their boundary cases at `k = 0` and `m = 1`, and
provides a reusable formal power series framework over `PowerSeries ℤ` for predicates on
composition block lists.

## Main declarations

- `Composition.IsHuangSmallIndex`, `Composition.IsHuangValidSmallIndex`: index-level predicates
  identifying parts `< m` and Huang's adjacency condition on `Composition N`.
- `Composition.huangLeft`, `Composition.huangLeft_def`, `Composition.mem_huangLeft`,
  `Composition.huangLeft_zero_eq`: finite sets of compositions of `n` with modular/size bounds.
- `Composition.huangRight`, `Composition.huangRight_def`, `Composition.mem_huangRight`,
  `Composition.huangRight_zero_eq`: finite sets of compositions of `n + m - 1` with small-part
  adjacency bounds.
- `Composition.huangLeft_one_zero`, `Composition.huangLeft_one_succ`,
  `Composition.huangRight_one_zero`, `Composition.huangRight_one_succ`: `m = 1` boundary lemmas.
- `Composition.filteredFinset`, `Composition.generatingSeries`, `Composition.SingleBlock`: formal
  power series counting compositions satisfying a decidable block-list predicate, together with
  congruence, disjoint-union, single-block, concatenation-splitting, and `takeWhile`-splitting
  identities.

## References

* Hunter Waldron, *A combinatorial proof of a partition perimeter inequality*, arXiv:2302.00645
  (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Composition

/-! ### Predicates, Finsets, and Boundary API -/

/-- Index `i` is a small-block index of `c` with threshold `m` if `i < c.length` and
`c.blocks[i] < m`. -/
def IsHuangSmallIndex (m : ℕ) {N : ℕ} (c : Composition N) (i : ℕ) : Prop :=
  ∃ hi : i < c.length, c.blocks[i] < m

/-- Definitional characterization of `Composition.IsHuangSmallIndex`. -/
theorem isHuangSmallIndex_def (m : ℕ) {N : ℕ} (c : Composition N) (i : ℕ) :
    IsHuangSmallIndex m c i = ∃ hi : i < c.length, c.blocks[i] < m := by rfl

/-- Characterization of `Composition.IsHuangSmallIndex`. -/
@[simp]
theorem isHuangSmallIndex_iff {m N : ℕ} {c : Composition N} {i : ℕ} :
    IsHuangSmallIndex m c i ↔ ∃ hi : i < c.length, c.blocks[i] < m := by rfl

private instance decIsHuangSmallIndex (m : ℕ) {N : ℕ} (c : Composition N) (i : ℕ) :
    Decidable (∃ hi : i < c.length, c.blocks[i] < m) :=
  if hi : i < c.length then
    if hlt : c.blocks[i] < m then isTrue ⟨hi, hlt⟩
    else isFalse fun ⟨_, h⟩ ↦ hlt h
  else isFalse fun ⟨h, _⟩ ↦ hi h

/-- Decidability instance for `Composition.IsHuangSmallIndex`. -/
instance instDecidableIsHuangSmallIndex (m : ℕ) {N : ℕ} (c : Composition N) (i : ℕ) :
    Decidable (IsHuangSmallIndex m c i) :=
  decidable_of_iff _ isHuangSmallIndex_iff.symm

/-- Index `i` satisfies Huang's adjacency condition in `c` with threshold `m` when `i` is an
interior index (`0 < i` and `i + 1 < c.length`), the preceding part satisfies
`m ≤ c.blocks[i - 1]`, and the following part is either the last block (`i + 1 = c.length - 1`)
or strictly larger than `m` (`m < c.blocks[i + 1]`). -/
def IsHuangValidSmallIndex (m : ℕ) {N : ℕ} (c : Composition N) (i : ℕ) : Prop :=
  0 < i ∧ i + 1 < c.length ∧ ∃ hprev : i - 1 < c.length, ∃ hnext : i + 1 < c.length,
    m ≤ c.blocks[i - 1] ∧ (i + 1 = c.length - 1 ∨ m < c.blocks[i + 1])

/-- Definitional characterization of `Composition.IsHuangValidSmallIndex`. -/
theorem isHuangValidSmallIndex_def (m : ℕ) {N : ℕ} (c : Composition N) (i : ℕ) :
    IsHuangValidSmallIndex m c i =
      (0 < i ∧ i + 1 < c.length ∧ ∃ hprev : i - 1 < c.length, ∃ hnext : i + 1 < c.length,
        m ≤ c.blocks[i - 1] ∧ (i + 1 = c.length - 1 ∨ m < c.blocks[i + 1])) := by rfl

/-- Characterization of `Composition.IsHuangValidSmallIndex`. -/
@[simp]
theorem isHuangValidSmallIndex_iff {m N : ℕ} {c : Composition N} {i : ℕ} :
    IsHuangValidSmallIndex m c i ↔
      0 < i ∧ i + 1 < c.length ∧ ∃ hprev : i - 1 < c.length, ∃ hnext : i + 1 < c.length,
        m ≤ c.blocks[i - 1] ∧ (i + 1 = c.length - 1 ∨ m < c.blocks[i + 1]) := by rfl

private instance decIsHuangValidSmallIndex (m : ℕ) {N : ℕ} (c : Composition N) (i : ℕ) :
    Decidable (0 < i ∧ i + 1 < c.length ∧ ∃ hprev : i - 1 < c.length, ∃ hnext : i + 1 < c.length,
      m ≤ c.blocks[i - 1] ∧ (i + 1 = c.length - 1 ∨ m < c.blocks[i + 1])) :=
  if h0 : 0 < i then
    if h1 : i + 1 < c.length then
      have hp : i - 1 < c.length := by omega
      if hadj : m ≤ c.blocks[i - 1] ∧ (i + 1 = c.length - 1 ∨ m < c.blocks[i + 1]) then
        isTrue ⟨h0, h1, hp, h1, hadj⟩
      else isFalse fun ⟨_, _, _, _, h⟩ ↦ hadj h
    else isFalse fun ⟨_, h, _⟩ ↦ h1 h
  else isFalse fun ⟨h, _⟩ ↦ h0 h

/-- Decidability instance for `Composition.IsHuangValidSmallIndex`. -/
instance instDecidableIsHuangValidSmallIndex (m : ℕ) {N : ℕ} (c : Composition N) (i : ℕ) :
    Decidable (IsHuangValidSmallIndex m c i) :=
  decidable_of_iff _ isHuangValidSmallIndex_iff.symm

/-- The finset of compositions of `n` whose parts satisfy `x ≡ 1 [MOD m]` or `m < x`, with
exactly `k` parts not congruent to `1` modulo `m`. -/
def huangLeft (n m k : ℕ) : Finset (Composition n) :=
  Finset.univ.filter fun c : Composition n ↦
    (∀ x ∈ c.blocks, x ≡ 1 [MOD m] ∨ m < x) ∧
      c.blocks.countP (fun x ↦ decide (¬ x ≡ 1 [MOD m])) = k

/-- Definitional unfolding of `Composition.huangLeft`. -/
theorem huangLeft_def (n m k : ℕ) :
    huangLeft n m k =
      Finset.univ.filter fun c : Composition n ↦
        (∀ x ∈ c.blocks, x ≡ 1 [MOD m] ∨ m < x) ∧
          c.blocks.countP (fun x ↦ decide (¬ x ≡ 1 [MOD m])) = k := by rfl

/-- Membership criterion for `Composition.huangLeft`. -/
@[simp]
theorem mem_huangLeft {n m k : ℕ} {c : Composition n} :
    c ∈ huangLeft n m k ↔
      (∀ x ∈ c.blocks, x ≡ 1 [MOD m] ∨ m < x) ∧
        c.blocks.countP (fun x ↦ decide (¬ x ≡ 1 [MOD m])) = k := by
  simp [huangLeft]

/-- At `k = 0`, `Composition.huangLeft n m 0` consists of all compositions of `n` whose parts are
all congruent to `1` modulo `m`. -/
@[simp]
theorem huangLeft_zero_eq (n m : ℕ) :
    huangLeft n m 0 =
      Finset.univ.filter fun c : Composition n ↦ ∀ x ∈ c.blocks, x ≡ 1 [MOD m] := by
  ext c
  simp only [mem_huangLeft, Finset.mem_filter, Finset.mem_univ, true_and, List.countP_eq_zero,
    decide_eq_true_eq, not_not]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun x hx ↦ Or.inl (h x hx), h⟩⟩

/-- Membership criterion for `Composition.huangLeft` at `k = 0`. -/
theorem mem_huangLeft_zero {n m : ℕ} {c : Composition n} :
    c ∈ huangLeft n m 0 ↔ ∀ x ∈ c.blocks, x ≡ 1 [MOD m] := by simp

/-- The finset of compositions of `n + m - 1` containing exactly `k` small parts `< m`, all of
which satisfy `Composition.IsHuangValidSmallIndex`. -/
def huangRight (n m k : ℕ) : Finset (Composition (n + m - 1)) :=
  Finset.univ.filter fun c : Composition (n + m - 1) ↦
    c.blocks.countP (fun x ↦ decide (x < m)) = k ∧
      ∀ i : Fin c.length, c.blocks[i.val] < m → IsHuangValidSmallIndex m c i.val

/-- Definitional unfolding of `Composition.huangRight`. -/
theorem huangRight_def (n m k : ℕ) :
    huangRight n m k =
      Finset.univ.filter fun c : Composition (n + m - 1) ↦
        c.blocks.countP (fun x ↦ decide (x < m)) = k ∧
          ∀ i : Fin c.length, c.blocks[i.val] < m → IsHuangValidSmallIndex m c i.val := by rfl

/-- Membership criterion for `Composition.huangRight`. -/
@[simp]
theorem mem_huangRight {n m k : ℕ} {c : Composition (n + m - 1)} :
    c ∈ huangRight n m k ↔
      c.blocks.countP (fun x ↦ decide (x < m)) = k ∧
        ∀ i (hi : i < c.length), c.blocks[i] < m → IsHuangValidSmallIndex m c i := by
  simp only [huangRight, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hc, hv⟩ ↦ ⟨hc, fun i hi hlt ↦ hv ⟨i, hi⟩ hlt⟩,
    fun ⟨hc, hv⟩ ↦ ⟨hc, fun i hlt ↦ hv i.val i.isLt hlt⟩⟩

/-- Membership criterion for `Composition.huangRight` phrased via
`Composition.IsHuangSmallIndex`. -/
theorem mem_huangRight_iff_isHuangSmallIndex {n m k : ℕ} {c : Composition (n + m - 1)} :
    c ∈ huangRight n m k ↔
      c.blocks.countP (fun x ↦ decide (x < m)) = k ∧
        ∀ i, IsHuangSmallIndex m c i → IsHuangValidSmallIndex m c i := by
  simp only [mem_huangRight, isHuangSmallIndex_iff]
  exact ⟨fun ⟨hc, hv⟩ ↦ ⟨hc, fun i ⟨hi, hlt⟩ ↦ hv i hi hlt⟩,
    fun ⟨hc, hv⟩ ↦ ⟨hc, fun i hi hlt ↦ hv i ⟨hi, hlt⟩⟩⟩

/-- At `k = 0`, `Composition.huangRight n m 0` consists of all compositions of `n + m - 1` whose
parts are all at least `m`. -/
@[simp]
theorem huangRight_zero_eq (n m : ℕ) :
    huangRight n m 0 =
      Finset.univ.filter fun c : Composition (n + m - 1) ↦ ∀ x ∈ c.blocks, m ≤ x := by
  ext c
  simp only [mem_huangRight, Finset.mem_filter, Finset.mem_univ, true_and, List.countP_eq_zero,
    decide_eq_true_eq, not_lt]
  refine ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, fun i hi hlt ↦ ?_⟩⟩
  exact absurd hlt (not_lt.mpr (h _ (List.getElem_mem hi)))

/-- Membership criterion for `Composition.huangRight` at `k = 0`. -/
theorem mem_huangRight_zero {n m : ℕ} {c : Composition (n + m - 1)} :
    c ∈ huangRight n m 0 ↔ ∀ x ∈ c.blocks, m ≤ x := by simp

/-- For `m = 1` and `k = 0`, every composition of `n` belongs to `Composition.huangLeft n 1 0`. -/
theorem huangLeft_one_zero (n : ℕ) : huangLeft n 1 0 = Finset.univ := by
  ext c; simp [Nat.ModEq, Nat.mod_one]

/-- For `m = 1` and `k + 1`, `Composition.huangLeft n 1 (k + 1)` is empty. -/
theorem huangLeft_one_succ (n k : ℕ) : huangLeft n 1 (k + 1) = ∅ := by
  ext c; simp [Nat.ModEq, Nat.mod_one]

/-- For `m = 1` and `k = 0`, every composition of `n` belongs to
`Composition.huangRight n 1 0`. -/
theorem huangRight_one_zero (n : ℕ) : huangRight n 1 0 = Finset.univ := by
  ext c
  simp only [huangRight_zero_eq, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact fun x hx ↦ c.one_le_blocks hx

/-- For `m = 1` and `k + 1`, `Composition.huangRight n 1 (k + 1)` is empty. -/
theorem huangRight_one_succ (n k : ℕ) : huangRight n 1 (k + 1) = ∅ := by
  ext c
  simp only [mem_huangRight, Finset.notMem_empty, iff_false, not_and]
  intro h _
  have h0 : c.blocks.countP (fun x ↦ decide (x < 1)) = 0 := by
    rw [List.countP_eq_zero]; intro x hx; simp [Nat.not_lt.mpr (c.one_le_blocks hx)]
  omega

/-! ### Formal Power Series Framework -/

/-- The finite set of compositions of `n` whose block list satisfies `P`. -/
def filteredFinset (P : List ℕ → Prop) [DecidablePred P] (n : ℕ) :
    Finset (Composition n) :=
  Finset.univ.filter fun c : Composition n ↦ P c.blocks

/-- Definitional unfolding of `Composition.filteredFinset`. -/
theorem filteredFinset_def (P : List ℕ → Prop) [DecidablePred P] (n : ℕ) :
    filteredFinset P n = Finset.univ.filter fun c : Composition n ↦ P c.blocks := by rfl

/-- Membership criterion for `Composition.filteredFinset`. -/
@[simp]
theorem mem_filteredFinset {P : List ℕ → Prop} [DecidablePred P] {n : ℕ}
    {c : Composition n} :
    c ∈ filteredFinset P n ↔ P c.blocks := by
  simp [filteredFinset]

/-- The formal power series over `ℤ` whose `n`-th coefficient is the number of compositions of
`n` whose block list satisfies `P`. -/
noncomputable def generatingSeries (P : List ℕ → Prop) [DecidablePred P] : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ ((filteredFinset P n).card : ℤ)

/-- Definitional unfolding of `Composition.generatingSeries`. -/
theorem generatingSeries_def (P : List ℕ → Prop) [DecidablePred P] :
    generatingSeries P = PowerSeries.mk fun n ↦ ((filteredFinset P n).card : ℤ) := by rfl

/-- Coefficient extraction for `Composition.generatingSeries`. -/
@[simp]
theorem coeff_generatingSeries (P : List ℕ → Prop) [DecidablePred P] (n : ℕ) :
    PowerSeries.coeff n (generatingSeries P) = ((filteredFinset P n).card : ℤ) := by
  simp [generatingSeries]

/-- Two predicates that agree on all lists of positive integers determine the same generating
series. -/
theorem generatingSeries_congr {P Q : List ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ l, (∀ x ∈ l, 0 < x) → (P l ↔ Q l)) :
    generatingSeries P = generatingSeries Q := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [coeff_generatingSeries]
  congr 2; ext c; simp only [mem_filteredFinset]
  exact h c.blocks fun _ hx ↦ c.blocks_pos hx

/-- A predicate satisfied on positive-integer lists iff the list is empty has generating series
equal to `1`. -/
theorem generatingSeries_eq_one {P : List ℕ → Prop} [DecidablePred P]
    (h : ∀ l, (∀ x ∈ l, 0 < x) → (P l ↔ l = [])) : generatingSeries P = 1 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_generatingSeries]
  cases n with
  | zero =>
    have huniv : filteredFinset P 0 = Finset.univ := by
      ext c; simp only [mem_filteredFinset, Finset.mem_univ, iff_true]
      exact (h c.blocks fun _ hx ↦ c.blocks_pos hx).mpr (c.blocks_eq_nil.mpr rfl)
    rw [huniv, Finset.card_univ, composition_card 0]
    simp
  | succ n =>
    have hempty : filteredFinset P (n + 1) = ∅ := by
      ext c
      simp only [mem_filteredFinset, Finset.notMem_empty, iff_false]
      intro hc
      exact Nat.succ_ne_zero n
        (c.blocks_eq_nil.mp ((h c.blocks fun _ hx ↦ c.blocks_pos hx).mp hc))
    simp [hempty]

/-- If `R` partitions on positive-integer lists into the disjoint union of `P` and `Q`, then
`generatingSeries R = generatingSeries P + generatingSeries Q`. -/
theorem generatingSeries_disjoint_union {P Q R : List ℕ → Prop}
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hPQ : ∀ l, (∀ x ∈ l, 0 < x) → ¬ (P l ∧ Q l))
    (hR : ∀ l, (∀ x ∈ l, 0 < x) → (R l ↔ P l ∨ Q l)) :
    generatingSeries R = generatingSeries P + generatingSeries Q := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_add, coeff_generatingSeries, coeff_generatingSeries, coeff_generatingSeries]
  have hunion : filteredFinset R n = filteredFinset P n ∪ filteredFinset Q n := by
    ext c; simp only [mem_filteredFinset, Finset.mem_union]
    exact hR c.blocks fun _ hx ↦ c.blocks_pos hx
  have hdisj : Disjoint (filteredFinset P n) (filteredFinset Q n) := by
    rw [Finset.disjoint_left]
    intro c hcP hcQ
    simp only [mem_filteredFinset] at hcP hcQ
    exact hPQ c.blocks (fun _ hx ↦ c.blocks_pos hx) ⟨hcP, hcQ⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]

/-- Predicate holding on singleton lists `[x]` satisfying `Q x`, and false on all other lists. -/
def SingleBlock (Q : ℕ → Prop) (l : List ℕ) : Prop :=
  match l with
  | [x] => Q x
  | _ => False

/-- Definitional characterization of `Composition.SingleBlock`. -/
theorem singleBlock_def (Q : ℕ → Prop) (l : List ℕ) :
    SingleBlock Q l = match l with | [x] => Q x | _ => False := by rfl

/-- Characterization of `Composition.SingleBlock`. -/
@[simp]
theorem singleBlock_iff {Q : ℕ → Prop} {l : List ℕ} :
    SingleBlock Q l ↔ ∃ x, l = [x] ∧ Q x := by
  rcases l with - | ⟨x, - | ⟨y, ys⟩⟩ <;> simp [SingleBlock]

/-- Decidability instance for `Composition.SingleBlock`. -/
instance instDecidableSingleBlock (Q : ℕ → Prop) [DecidablePred Q] :
    DecidablePred (SingleBlock Q) :=
  fun l ↦ match l with
  | [x] =>
    if hx : Q x then isTrue (singleBlock_iff.mpr ⟨x, rfl, hx⟩)
    else isFalse fun h ↦ by obtain ⟨y, hy, hyQ⟩ := singleBlock_iff.mp h; simp_all
  | [] => isFalse fun h ↦ by obtain ⟨_, hy, _⟩ := singleBlock_iff.mp h; simp at hy
  | _ :: _ :: _ => isFalse fun h ↦ by obtain ⟨_, hy, _⟩ := singleBlock_iff.mp h; simp at hy

/-- Coefficient formula for the generating series of a single-block predicate. -/
theorem coeff_generatingSeries_singleBlock (Q : ℕ → Prop) [DecidablePred Q] (n : ℕ) :
    PowerSeries.coeff n (generatingSeries (SingleBlock Q)) = if 0 < n ∧ Q n then 1 else 0 := by
  rw [coeff_generatingSeries]
  cases n with
  | zero =>
    have hempty : filteredFinset (SingleBlock Q) 0 = ∅ := by
      ext c
      simp only [mem_filteredFinset, Finset.notMem_empty, iff_false]
      rw [c.blocks_eq_nil.mpr rfl]; exact id
    simp [hempty]
  | succ m =>
    set n := m + 1
    have hn : 0 < n := Nat.succ_pos m
    by_cases hQ : Q n
    · have hsing : filteredFinset (SingleBlock Q) n = {Composition.single n hn} := by
        ext c; simp only [mem_filteredFinset, Finset.mem_singleton]
        constructor
        · intro hc
          rcases hbl : c.blocks with - | ⟨x, - | ⟨y, ys⟩⟩
          · rw [hbl] at hc; exact hc.elim
          · have hs := c.blocks_sum; rw [hbl] at hs
            ext1; simp [hbl, show x = n by simpa using hs, Composition.single_blocks]
          · rw [hbl] at hc; exact hc.elim
        · rintro rfl; simpa [Composition.single_blocks] using hQ
      simp [hn, hQ, hsing]
    · have hempty : filteredFinset (SingleBlock Q) n = ∅ := by
        ext c
        simp only [mem_filteredFinset, Finset.notMem_empty, iff_false]
        intro hc
        rcases hbl : c.blocks with - | ⟨x, - | ⟨y, ys⟩⟩
        · rw [hbl] at hc; exact hc
        · have hs := c.blocks_sum; rw [hbl] at hs hc
          exact hQ ((show x = n by simpa using hs) ▸ hc)
        · rw [hbl] at hc; exact hc
      simp [hn, hQ, hempty]

/-- The generating series of the single composition block `[m]` (`0 < m`) is `X ^ m`. -/
theorem generatingSeries_single_eq (m : ℕ) (hm : 0 < m) :
    generatingSeries (fun l ↦ l = [m]) = PowerSeries.X ^ m := by
  have heq :
      generatingSeries (fun l ↦ l = [m]) = generatingSeries (SingleBlock fun x ↦ x = m) := by
    refine generatingSeries_congr fun l _ ↦ ?_
    rcases l with - | ⟨x, - | ⟨y, ys⟩⟩ <;> simp [SingleBlock]
  rw [heq]
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_generatingSeries_singleBlock, PowerSeries.coeff_X_pow]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.2 h2
  · exact absurd ⟨h2 ▸ hm, h2⟩ h1
  · rfl

/-- Concatenation multiplication rule: if `split` bijectively splits `R`-lists into pairs of
`P`-lists and `Q`-lists, then `generatingSeries P * generatingSeries Q = generatingSeries R`. -/
theorem generatingSeries_mul_eq {P Q R : List ℕ → Prop}
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (split : List ℕ → List ℕ × List ℕ)
    (happend : ∀ l₁ l₂, (∀ x ∈ l₁, 0 < x) → (∀ x ∈ l₂, 0 < x) → P l₁ → Q l₂ → R (l₁ ++ l₂))
    (hsplit : ∀ l, (∀ x ∈ l, 0 < x) → R l →
      (split l).1 ++ (split l).2 = l ∧ P (split l).1 ∧ Q (split l).2)
    (hleft : ∀ l₁ l₂, (∀ x ∈ l₁, 0 < x) → (∀ x ∈ l₂, 0 < x) →
      P l₁ → Q l₂ → split (l₁ ++ l₂) = (l₁, l₂)) :
    generatingSeries P * generatingSeries Q = generatingSeries R := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_mul, coeff_generatingSeries]
  simp only [coeff_generatingSeries]
  have hcast :
      ∑ p ∈ Finset.antidiagonal n,
        ((filteredFinset P p.1).card : ℤ) * ((filteredFinset Q p.2).card : ℤ) =
      (((Finset.antidiagonal n).sigma
        fun p ↦ filteredFinset P p.1 ×ˢ filteredFinset Q p.2).card : ℤ) := by
    rw [Finset.card_sigma]; push_cast
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.card_product]; push_cast; rfl
  rw [hcast]
  congr 1
  refine Finset.card_bij
    (fun a ha ↦
      ⟨a.2.1.blocks ++ a.2.2.blocks,
        fun {x} hx ↦ (List.mem_append.mp hx).elim a.2.1.blocks_pos a.2.2.blocks_pos,
        by rw [List.sum_append, a.2.1.blocks_sum, a.2.2.blocks_sum]
           exact Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp ha).1⟩)
    (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_) (fun c hc ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_product, mem_filteredFinset] at ha ⊢
    exact happend _ _ (fun _ hx ↦ a.2.1.blocks_pos hx) (fun _ hx ↦ a.2.2.blocks_pos hx)
      ha.2.1 ha.2.2
  · rcases a₁ with ⟨⟨u₁, v₁⟩, ⟨c₁, c₂⟩⟩
    rcases a₂ with ⟨⟨u₂, v₂⟩, ⟨d₁, d₂⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_product, mem_filteredFinset] at ha₁ ha₂
    have hs := congrArg split (congrArg Composition.blocks heq)
    rw [hleft _ _ (fun _ hx ↦ c₁.blocks_pos hx) (fun _ hx ↦ c₂.blocks_pos hx) ha₁.2.1 ha₁.2.2,
      hleft _ _ (fun _ hx ↦ d₁.blocks_pos hx) (fun _ hx ↦ d₂.blocks_pos hx) ha₂.2.1 ha₂.2.2]
      at hs
    have hc₁ : c₁.blocks = d₁.blocks := congrArg Prod.fst hs
    have hc₂ : c₂.blocks = d₂.blocks := congrArg Prod.snd hs
    have hs1 := c₁.blocks_sum; have hs1' := d₁.blocks_sum; dsimp only at hs1 hs1'
    have hs2 := c₂.blocks_sum; have hs2' := d₂.blocks_sum; dsimp only at hs2 hs2'
    have hu : u₁ = u₂ := by rw [← hs1, ← hs1', hc₁]
    have hv : v₁ = v₂ := by rw [← hs2, ← hs2', hc₂]
    subst hu hv
    congr 1; exact Prod.ext (Composition.ext hc₁) (Composition.ext hc₂)
  · simp only [mem_filteredFinset] at hc
    obtain ⟨happ, hP, hQ⟩ := hsplit c.blocks (fun _ hx ↦ c.blocks_pos hx) hc
    set l₁ := (split c.blocks).1; set l₂ := (split c.blocks).2
    let c₁ : Composition l₁.sum :=
      ⟨l₁, fun hx ↦ c.blocks_pos (happ ▸ List.mem_append_left l₂ hx), rfl⟩
    let c₂ : Composition l₂.sum :=
      ⟨l₂, fun hx ↦ c.blocks_pos (happ ▸ List.mem_append_right l₁ hx), rfl⟩
    refine ⟨⟨(l₁.sum, l₂.sum), (c₁, c₂)⟩, ?_, Composition.ext happ⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product, mem_filteredFinset]
    exact ⟨by rw [← List.sum_append, happ, c.blocks_sum], hP, hQ⟩

/-- Head-block splitting rule: detaching the first block gives
`generatingSeries (SingleBlock Q₁) * generatingSeries Q₂ = generatingSeries R`. -/
theorem generatingSeries_cons_mul {Q₁ : ℕ → Prop} {Q₂ : List ℕ → Prop} {R : List ℕ → Prop}
    [DecidablePred Q₁] [DecidablePred Q₂] [DecidablePred R]
    (hR : ∀ l, (∀ x ∈ l, 0 < x) →
      (R l ↔ match l with | [] => False | x :: xs => Q₁ x ∧ Q₂ xs)) :
    generatingSeries (SingleBlock Q₁) * generatingSeries Q₂ = generatingSeries R := by
  refine generatingSeries_mul_eq (fun l ↦ match l with | [] => ([], []) | x :: xs => ([x], xs))
    ?_ ?_ ?_
  · intro l₁ l₂ hpos₁ hpos₂ h₁ h₂
    rcases l₁ with - | ⟨x, - | ⟨y, ys⟩⟩
    · exact False.elim h₁
    · exact (hR _ fun _ hz ↦ (List.mem_append.mp hz).elim (fun h ↦ hpos₁ _ h)
        (fun h ↦ hpos₂ _ h)).mpr ⟨h₁, h₂⟩
    · exact False.elim h₁
  · intro l hpos hl
    have hl' := (hR l hpos).mp hl
    rcases l with - | ⟨x, xs⟩ <;> [exact hl'.elim; exact ⟨rfl, hl'.1, hl'.2⟩]
  · intro l₁ l₂ _ _ h₁ _
    rcases l₁ with - | ⟨x, - | ⟨y, ys⟩⟩ <;> [exact False.elim h₁; rfl; exact False.elim h₁]

private lemma takeWhile_append_of_forall (p : ℕ → Bool) (l₁ l₂ : List ℕ)
    (h₁ : ∀ x ∈ l₁, p x = true) (h₂ : ∀ hl : 0 < l₂.length, p (l₂[0]'hl) = false) :
    (l₁ ++ l₂).takeWhile p = l₁ ∧ (l₁ ++ l₂).dropWhile p = l₂ := by
  induction l₁ with
  | nil =>
    rcases l₂ with - | ⟨y, ys⟩
    · simp
    · have hy : p y = false := h₂ (by simp)
      simp [hy]
  | cons x xs ih =>
    have hx : p x = true := h₁ x List.mem_cons_self
    have ih' := ih fun z hz ↦ h₁ z (List.mem_cons_of_mem x hz)
    simp [hx, ih'.1, ih'.2]

/-- Prefix-splitting rule via `List.takeWhile` and `List.dropWhile`. -/
theorem generatingSeries_takeWhile_mul (p : ℕ → Bool) {P Q R : List ℕ → Prop}
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hP : ∀ l, (∀ x ∈ l, 0 < x) → P l → ∀ x ∈ l, p x = true)
    (hQ : ∀ l, (∀ x ∈ l, 0 < x) → Q l → ∀ hl : 0 < l.length, p (l[0]'hl) = false)
    (happend : ∀ l₁ l₂, (∀ x ∈ l₁, 0 < x) → (∀ x ∈ l₂, 0 < x) → P l₁ → Q l₂ → R (l₁ ++ l₂))
    (hsplit : ∀ l, (∀ x ∈ l, 0 < x) → R l → P (l.takeWhile p) ∧ Q (l.dropWhile p)) :
    generatingSeries P * generatingSeries Q = generatingSeries R := by
  refine generatingSeries_mul_eq (fun l ↦ (l.takeWhile p, l.dropWhile p)) happend
    (fun l hpos hl ↦ ⟨List.takeWhile_append_dropWhile, hsplit l hpos hl⟩) ?_
  intro l₁ l₂ hpos₁ hpos₂ hP₁ hQ₂
  have ht := takeWhile_append_of_forall p l₁ l₂ (hP l₁ hpos₁ hP₁) (hQ l₂ hpos₂ hQ₂)
  exact Prod.ext ht.1 ht.2

end Composition
