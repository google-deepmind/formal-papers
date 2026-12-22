module

public import PaperLib.Combinatorics.Young.BetaSet

import Mathlib.Algebra.Group.Submonoid.Membership
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# Core Partitions and Step-Complement Order Ideals

This module develops single-row horizontal and single-column vertical Young diagrams, the theory
of $t$-core, $(s, t)$-core, and simultaneous $A$-core Young diagrams and integer partitions, and
Anderson's step-complement order-ideal characterization and bijection:

1. **Horizontal and vertical Young diagrams**: `YoungDiagram.horizontal` and
   `YoungDiagram.vertical` construct the single-row diagram of width $n$ and its transposed
   single-column diagram of height $n$, with explicit cell membership, row/column lengths,
   cardinalities, hook lengths, and bridges to `Nat.Partition.indiscrete` and
   `TauCeti.Nat.Partition.ones`.
2. **Core Young diagrams and integer partitions**: `YoungDiagram.IsCore`,
   `YoungDiagram.IsPairCore`, `YoungDiagram.IsMultiCore`, `Nat.Partition.IsCore`,
   `Nat.Partition.IsPairCore`, and `Nat.Partition.IsMultiCore` formalize $t$-cores, $(s, t)$-cores,
   and simultaneous $A$-cores, equipped with decidability instances, divisor monotonicity,
   transposition and conjugation invariance, the James–Kerber $\beta$-set characterization
   `YoungDiagram.isCore_iff_betaSet`, and non-vacuity and non-tautology witnesses on nontrivial
   carriers.
3. **Anderson's step-complement set and simultaneous $A$-core bijection**:
   `YoungDiagram.stepComplementSet` ($P_A = \mathbb{N}_{>0} \setminus \langle A \rangle_+$) and
   `YoungDiagram.IsStepOrderIdeal` characterize simultaneous $A$-cores unconditionally for every
   step set $A \subseteq \mathbb{N}$ (`YoungDiagram.isMultiCore_iff_isStepOrderIdeal`, without
   requiring $0 \notin A$), yielding Anderson's canonical equivalence
   `YoungDiagram.multiCoreEquivStepOrderIdeal` between simultaneous $A$-core Young diagrams and
   finite step order ideals of $P_A$.

## Main declarations

- `YoungDiagram.horizontal`, `YoungDiagram.vertical`, `YoungDiagram.hookLength_horizontal`,
  `YoungDiagram.ofPartition_indiscrete_eq_horizontal`, `YoungDiagram.ofPartition_ones_eq_vertical`:
  single-row and single-column Young diagrams and their partition bridges.
- `YoungDiagram.IsCore`, `YoungDiagram.IsPairCore`, `YoungDiagram.IsMultiCore`,
  `Nat.Partition.IsCore`, `Nat.Partition.IsPairCore`, `Nat.Partition.IsMultiCore`:
  core predicates on Young diagrams and integer partitions, with decidability instances,
  divisor monotonicity (`YoungDiagram.IsCore.of_dvd`), transpose/conjugate invariance, and
  `YoungDiagram.isCore_iff_betaSet`.
- `YoungDiagram.instNontrivial`, `Nat.Partition.instNontrivialTwo`: nontriviality instances on
  `YoungDiagram` and `Nat.Partition 2` supporting positive and negative witnesses.
- `YoungDiagram.stepComplementSet`, `YoungDiagram.IsStepOrderIdeal`,
  `YoungDiagram.sub_mem_stepComplementSet`, `YoungDiagram.isMultiCore_iff_isStepOrderIdeal`,
  `YoungDiagram.multiCoreEquivStepOrderIdeal`: Anderson's step-complement set, finite step order
  ideals, unconditional simultaneous $A$-core characterization, and canonical equivalence.
-/

@[expose] public section

namespace YoungDiagram

/-! ### Single-row horizontal and single-column vertical Young diagrams -/

/-- The **single-row horizontal Young diagram** $\mathrm{Hor}(n)$ of width $n$, with cell set
$\{(0, j) \mid 0 \le j < n\}$. -/
def horizontal (n : ℕ) : YoungDiagram :=
  ofRowLensFin (fun _ : Fin 1 ↦ n) antitone_const

/-- Definitional formula for `YoungDiagram.horizontal`. -/
theorem horizontal_def (n : ℕ) :
    horizontal n = ofRowLensFin (fun _ : Fin 1 ↦ n) antitone_const := rfl

/-- The $0$-th row of `YoungDiagram.horizontal` at $n$ has length $n$. -/
@[simp, grind =]
theorem rowLen_horizontal_zero (n : ℕ) : (horizontal n).rowLen 0 = n :=
  rowLen_ofRowLensFin (fun _ : Fin 1 ↦ n) antitone_const 0

/-- Every row of positive index $i + 1$ in `YoungDiagram.horizontal` at $n$ has length $0$. -/
@[simp, grind =]
theorem rowLen_horizontal_succ (n i : ℕ) : (horizontal n).rowLen (i + 1) = 0 :=
  rowLen_ofRowLensFin_eq_zero_of_le (fun _ : Fin 1 ↦ n) antitone_const (Nat.succ_pos i)

/-- A cell $c$ belongs to `YoungDiagram.horizontal` at $n$ if and only if $c.1 = 0$ and
$c.2 < n$. -/
@[simp, grind =]
theorem mem_horizontal {n : ℕ} {c : ℕ × ℕ} :
    c ∈ horizontal n ↔ c.1 = 0 ∧ c.2 < n := by
  rcases c with ⟨i, j⟩
  rw [mem_iff_lt_rowLen]
  rcases i with _ | i
  · rw [rowLen_horizontal_zero]; simp
  · rw [rowLen_horizontal_succ]; simp

/-- Column lengths of `YoungDiagram.horizontal`: column $j$ has length $1$ if $j < n$ and $0$
otherwise. -/
@[simp, grind =]
theorem colLen_horizontal (n j : ℕ) : (horizontal n).colLen j = if j < n then 1 else 0 := by
  split_ifs with hj
  · apply le_antisymm
    · by_contra! hgt
      have hmem : (1, j) ∈ horizontal n := mem_iff_lt_colLen.mpr hgt
      rw [mem_horizontal] at hmem
      exact one_ne_zero hmem.1
    · exact mem_iff_lt_colLen.mp (mem_horizontal.mpr ⟨rfl, hj⟩)
  · rw [← Nat.le_zero, ← not_lt, ← mem_iff_lt_colLen, mem_horizontal]
    exact fun ⟨_, h⟩ ↦ hj h

/-- For $j < n$, column $j$ of `YoungDiagram.horizontal` at $n$ has length $1$. -/
theorem colLen_horizontal_of_lt {n j : ℕ} (hj : j < n) : (horizontal n).colLen j = 1 := by
  rw [colLen_horizontal, ite_eq_left hj]

/-- For $n \le j$, column $j$ of `YoungDiagram.horizontal` at $n$ has length $0$. -/
theorem colLen_horizontal_of_le {n j : ℕ} (hj : n ≤ j) : (horizontal n).colLen j = 0 := by
  rw [colLen_horizontal, ite_eq_right (not_lt_of_ge hj)]

/-- The number of cells of `YoungDiagram.horizontal` at $n$ equals $n$. -/
@[simp, grind =]
theorem card_horizontal (n : ℕ) : (horizontal n).card = n := by
  simp [horizontal]

/-- At width $0$, `YoungDiagram.horizontal` is the empty diagram $\bot$. -/
@[simp, grind =]
theorem horizontal_zero : horizontal 0 = ⊥ := by
  ext c
  simp

/-- For $n \ne 0$, `YoungDiagram.horizontal` at $n$ is non-empty. -/
theorem horizontal_ne_bot {n : ℕ} (hn : n ≠ 0) : horizontal n ≠ ⊥ := by
  intro h
  have hmem : (0, 0) ∈ horizontal n := mem_horizontal.mpr ⟨rfl, Nat.pos_of_ne_zero hn⟩
  exact notMem_bot (0, 0) (h ▸ hmem)

/-- `YoungDiagram` is nontrivial, witnessed by $\bot$ and `YoungDiagram.horizontal` at $1$. -/
instance instNontrivial : Nontrivial YoungDiagram :=
  ⟨⟨⊥, horizontal 1, (horizontal_ne_bot one_ne_zero).symm⟩⟩

/-- For $j < n$, the cell $(0, j)$ in `YoungDiagram.horizontal` at $n$ has hook length $n - j$. -/
@[simp, grind =]
theorem hookLength_horizontal {n j : ℕ} (hj : j < n) :
    (horizontal n).hookLength (0, j) = n - j := by
  have hcol : (horizontal n).colLen 0 ≤ 1 := by rw [colLen_horizontal]; split_ifs <;> omega
  rw [hookLength_eq_rowLen_sub_of_colLen_le_one hcol (by simpa using hj), rowLen_horizontal_zero]

/-- The **single-column vertical Young diagram** $\mathrm{Ver}(n) = \mathrm{Hor}(n)^t$ of height
$n$, with cell set $\{(i, 0) \mid 0 \le i < n\}$. -/
def vertical (n : ℕ) : YoungDiagram :=
  (horizontal n).transpose

/-- Definitional formula for `YoungDiagram.vertical`. -/
theorem vertical_def (n : ℕ) : vertical n = (horizontal n).transpose := rfl

/-- Transposing `YoungDiagram.horizontal` gives `YoungDiagram.vertical`. -/
@[simp, grind =]
theorem transpose_horizontal (n : ℕ) : (horizontal n).transpose = vertical n := rfl

/-- Transposing `YoungDiagram.vertical` gives `YoungDiagram.horizontal`. -/
@[simp, grind =]
theorem transpose_vertical (n : ℕ) : (vertical n).transpose = horizontal n :=
  transpose_transpose (horizontal n)

/-- Column $0$ of `YoungDiagram.vertical` at $n$ has length $n$. -/
@[simp, grind =]
theorem colLen_vertical_zero (n : ℕ) : (vertical n).colLen 0 = n := by
  rw [vertical, colLen_transpose, rowLen_horizontal_zero]

/-- Every column of positive index $j + 1$ in `YoungDiagram.vertical` at $n$ has length $0$. -/
@[simp, grind =]
theorem colLen_vertical_succ (n j : ℕ) : (vertical n).colLen (j + 1) = 0 := by
  rw [vertical, colLen_transpose, rowLen_horizontal_succ]

/-- Row lengths of `YoungDiagram.vertical`: row $i$ has length $1$ if $i < n$ and $0$ otherwise. -/
@[simp, grind =]
theorem rowLen_vertical (n i : ℕ) : (vertical n).rowLen i = if i < n then 1 else 0 := by
  rw [vertical, rowLen_transpose, colLen_horizontal]

/-- A cell $c$ belongs to `YoungDiagram.vertical` at $n$ if and only if $c.1 < n$ and
$c.2 = 0$. -/
@[simp, grind =]
theorem mem_vertical {n : ℕ} {c : ℕ × ℕ} :
    c ∈ vertical n ↔ c.1 < n ∧ c.2 = 0 := by
  rw [vertical, mem_transpose, mem_horizontal, and_comm]
  rfl

/-- The number of cells of `YoungDiagram.vertical` at $n$ equals $n$. -/
@[simp, grind =]
theorem card_vertical (n : ℕ) : (vertical n).card = n := by
  rw [vertical, card_transpose, card_horizontal]

/-- At height $0$, `YoungDiagram.vertical` is the empty diagram $\bot$. -/
@[simp, grind =]
theorem vertical_zero : vertical 0 = ⊥ := by
  ext c
  simp

/-- For every $n \in \mathbb{N}$ (including $n = 0$, where both sides equal $\bot$; in particular
for $n \ne 0$), the Young diagram of `Nat.Partition.indiscrete` at $n$ is
`YoungDiagram.horizontal` at $n$. -/
@[grind =]
theorem ofPartition_indiscrete_eq_horizontal (n : ℕ) :
    ofPartition (Nat.Partition.indiscrete n) = horizontal n := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases i with _ | i <;> simp
  · rcases i with _ | i
    · rw [rowLen_ofPartition, Nat.Partition.indiscrete_parts hn.ne', Multiset.sort_singleton,
        rowLen_horizontal_zero]
      rfl
    · rw [rowLen_ofPartition, Nat.Partition.indiscrete_parts hn.ne', Multiset.sort_singleton,
        rowLen_horizontal_succ]
      rfl

/-- The Young diagram of the all-ones partition `TauCeti.Nat.Partition.ones` at $n$ is
`YoungDiagram.vertical` at $n$. -/
@[grind =]
theorem ofPartition_ones_eq_vertical (n : ℕ) :
    ofPartition (TauCeti.Nat.Partition.ones n) = vertical n := by
  ext ⟨i, j⟩
  rw [mem_cells, mem_cells, mem_iff_of_rowLen_le_one (rowLen_ofPartition_ones_le_one n 0),
    colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate,
    mem_vertical]

/-! ### $t$-core, $(s, t)$-core, and simultaneous $A$-core Young diagrams -/

/-- A Young diagram `μ` is a **$t$-core** (`YoungDiagram.IsCore`) if no cell $c \in \mu$ has hook
length divisible by $t$. -/
def IsCore (t : ℕ) (μ : YoungDiagram) : Prop :=
  ∀ c ∈ μ, ¬ (t ∣ μ.hookLength c)

/-- Defining characterization of `YoungDiagram.IsCore`: no cell $c \in \mu$ has hook length
divisible by $t$. -/
@[simp, grind =]
theorem isCore_iff {t : ℕ} {μ : YoungDiagram} :
    μ.IsCore t ↔ ∀ c ∈ μ, ¬ (t ∣ μ.hookLength c) :=
  Iff.rfl

/-- `YoungDiagram.IsCore` is decidable for every $t \in \mathbb{N}$ and Young diagram `μ`. -/
instance instDecidableIsCore (t : ℕ) (μ : YoungDiagram) : Decidable (μ.IsCore t) :=
  decidable_of_iff (∀ c ∈ μ.cells, ¬ (t ∣ μ.hookLength c)) (by simp [IsCore])

/-- A Young diagram `μ` is an **$(s, t)$-core** (`YoungDiagram.IsPairCore`) if it is simultaneously
an $s$-core and a $t$-core. -/
def IsPairCore (s t : ℕ) (μ : YoungDiagram) : Prop :=
  μ.IsCore s ∧ μ.IsCore t

/-- Defining characterization of `YoungDiagram.IsPairCore`: `μ` is simultaneously an $s$-core and a
$t$-core. -/
@[simp, grind =]
theorem isPairCore_iff {s t : ℕ} {μ : YoungDiagram} :
    μ.IsPairCore s t ↔ μ.IsCore s ∧ μ.IsCore t :=
  Iff.rfl

/-- `YoungDiagram.IsPairCore` is decidable for all $s, t \in \mathbb{N}$ and Young diagram `μ`. -/
instance instDecidableIsPairCore (s t : ℕ) (μ : YoungDiagram) : Decidable (μ.IsPairCore s t) :=
  instDecidableAnd

/-- A Young diagram `μ` is a **simultaneous $A$-core** (`YoungDiagram.IsMultiCore`) for a step set
$A \subseteq \mathbb{N}$ if `μ` is a $t$-core for every $t \in A$. -/
def IsMultiCore (A : Set ℕ) (μ : YoungDiagram) : Prop :=
  ∀ t ∈ A, μ.IsCore t

/-- Defining characterization of `YoungDiagram.IsMultiCore`: `μ` is a $t$-core for every
$t \in A$. -/
@[simp, grind =]
theorem isMultiCore_iff {A : Set ℕ} {μ : YoungDiagram} :
    μ.IsMultiCore A ↔ ∀ t ∈ A, μ.IsCore t :=
  Iff.rfl

/-- Every Young diagram is a simultaneous $\emptyset$-core. -/
theorem isMultiCore_empty (μ : YoungDiagram) : μ.IsMultiCore ∅ := by
  simp [IsMultiCore]

/-- A Young diagram `μ` is a simultaneous $\{s\}$-core if and only if `μ` is an $s$-core. -/
@[grind =]
theorem isMultiCore_singleton_iff {s : ℕ} {μ : YoungDiagram} :
    μ.IsMultiCore ({s} : Set ℕ) ↔ μ.IsCore s := by
  simp [IsMultiCore]

/-- A Young diagram `μ` is a simultaneous $(A \cup \{s\})$-core if and only if `μ` is an $s$-core
and a simultaneous $A$-core. -/
@[grind =]
theorem isMultiCore_insert_iff {s : ℕ} {A : Set ℕ} {μ : YoungDiagram} :
    μ.IsMultiCore (insert s A) ↔ μ.IsCore s ∧ μ.IsMultiCore A := by
  simp [IsMultiCore]

/-- A Young diagram `μ` is a simultaneous $\{s, t\}$-core if and only if `μ` is an
$(s, t)$-core. -/
theorem isMultiCore_pair_iff {s t : ℕ} {μ : YoungDiagram} :
    μ.IsMultiCore ({s, t} : Set ℕ) ↔ μ.IsPairCore s t := by
  simp [IsPairCore]

/-- Every Young diagram is a $0$-core, since every cell hook length is strictly positive. -/
theorem isCore_zero (μ : YoungDiagram) : μ.IsCore 0 :=
  fun c _ h0 ↦ (μ.hookLength_pos c).ne' (zero_dvd_iff.mp h0)

/-- Removing $0$ from a step set $A \subseteq \mathbb{N}$ leaves `YoungDiagram.IsMultiCore`
unchanged: `μ` is a simultaneous $(A \setminus \{0\})$-core iff `μ` is a simultaneous $A$-core. -/
@[grind =]
theorem isMultiCore_diff_singleton_zero_iff {A : Set ℕ} {μ : YoungDiagram} :
    μ.IsMultiCore (A \ {0}) ↔ μ.IsMultiCore A := by
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ h t ht.1⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · exact μ.isCore_zero
  · exact h t ⟨ht, ht0⟩

/-- **Divisor monotonicity**: if $t \mid s$ and `μ` is a $t$-core, then `μ` is also an $s$-core. -/
theorem IsCore.of_dvd {t s : ℕ} {μ : YoungDiagram} (h : μ.IsCore t) (hdvd : t ∣ s) :
    μ.IsCore s :=
  fun c hc hs ↦ h c hc (dvd_trans hdvd hs)

/-- When $t \mid s$, `μ` is a $(t, s)$-core if and only if `μ` is a $t$-core. -/
theorem isPairCore_iff_isCore_left_of_dvd {t s : ℕ} (hdvd : t ∣ s) {μ : YoungDiagram} :
    μ.IsPairCore t s ↔ μ.IsCore t :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.of_dvd hdvd⟩⟩

/-- When $t \mid s$, `μ` is an $(s, t)$-core if and only if `μ` is a $t$-core. -/
theorem isPairCore_iff_isCore_right_of_dvd {s t : ℕ} (hdvd : t ∣ s) {μ : YoungDiagram} :
    μ.IsPairCore s t ↔ μ.IsCore t :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.of_dvd hdvd, h⟩⟩

/-- The empty Young diagram $\bot$ is a $t$-core for every $t \in \mathbb{N}$. -/
theorem isCore_bot (t : ℕ) : (⊥ : YoungDiagram).IsCore t :=
  fun _ hc ↦ False.elim (notMem_bot _ hc)

/-- A Young diagram `μ` is a $1$-core if and only if $\mu = \bot$. -/
@[grind =]
theorem isCore_one_iff {μ : YoungDiagram} : μ.IsCore 1 ↔ μ = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isCore_bot 1⟩
  ext c
  exact ⟨fun hc ↦ False.elim (h c hc (one_dvd _)), fun hc ↦ False.elim (notMem_bot c hc)⟩

/-- For $n < t$, `YoungDiagram.horizontal` of width $n$ is a $t$-core. -/
theorem isCore_horizontal {n t : ℕ} (ht : n < t) : (horizontal n).IsCore t := by
  intro ⟨i, j⟩ hc
  obtain ⟨rfl, hj⟩ := mem_horizontal.mp hc
  rw [hookLength_horizontal hj]
  intro hdvd
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

/-- For $1 \le t \le n$, `YoungDiagram.horizontal` of width $n$ is not a $t$-core. -/
theorem not_isCore_horizontal {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    ¬ (horizontal n).IsCore t := by
  intro h
  have hj : n - t < n := by omega
  have hcell := h (0, n - t) (mem_horizontal.mpr ⟨rfl, hj⟩)
  rw [hookLength_horizontal hj, Nat.sub_sub_self htn] at hcell
  exact hcell dvd_rfl

/-- **Transposition invariance of $t$-cores**: $\mu^t$ is a $t$-core if and only if `μ` is a
$t$-core. -/
@[grind =]
theorem isCore_transpose_iff {t : ℕ} {μ : YoungDiagram} :
    μ.transpose.IsCore t ↔ μ.IsCore t := by
  refine ⟨fun h ⟨i, j⟩ hc ↦ ?_, fun h ⟨i, j⟩ hc ↦ ?_⟩
  · simpa [hookLength_transpose] using h (j, i) (mem_transpose.mpr hc)
  · simpa [hookLength_transpose] using h (j, i) (mem_transpose.mp hc)

/-- **Transposition invariance of $(s, t)$-cores**: $\mu^t$ is an $(s, t)$-core if and only if `μ`
is an $(s, t)$-core. -/
@[grind =]
theorem isPairCore_transpose_iff {s t : ℕ} {μ : YoungDiagram} :
    μ.transpose.IsPairCore s t ↔ μ.IsPairCore s t := by
  rw [isPairCore_iff, isPairCore_iff, isCore_transpose_iff, isCore_transpose_iff]

/-- **Transposition invariance of simultaneous $A$-cores**: $\mu^t$ is a simultaneous $A$-core if
and only if `μ` is a simultaneous $A$-core. -/
@[grind =]
theorem isMultiCore_transpose_iff {A : Set ℕ} {μ : YoungDiagram} :
    μ.transpose.IsMultiCore A ↔ μ.IsMultiCore A := by
  simp only [isMultiCore_iff, isCore_transpose_iff]

private theorem betaSet_sub_mul_mem_of_isCore_cond {μ : YoungDiagram} {t : ℕ} (ht : 0 < t)
    (hndvd : ∀ h ∈ μ.betaSet, ¬ (t ∣ h))
    (hsub : ∀ h ∈ μ.betaSet, t < h → h - t ∈ μ.betaSet) :
    ∀ k : ℕ, 1 ≤ k → ∀ h ∈ μ.betaSet, h ≠ k * t ∧ (k * t < h → h - k * t ∈ μ.betaSet) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro h hh
    rw [one_mul]
    exact ⟨fun heq ↦ hndvd h hh (heq ▸ dvd_rfl), hsub h hh⟩
  | succ k _ ih =>
    intro h hh
    have hkt : k * t < (k + 1) * t := by rw [Nat.add_mul, one_mul]; omega
    refine ⟨fun heq ↦ ?_, fun hlt ↦ ?_⟩
    · have hmem : h - k * t ∈ μ.betaSet := (ih h hh).2 (heq ▸ hkt)
      have hdiff : h - k * t = t := by rw [heq, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
      exact hndvd t (hdiff ▸ hmem) dvd_rfl
    · have hmem : h - k * t ∈ μ.betaSet := (ih h hh).2 (hkt.trans hlt)
      have hlt' : t < h - k * t := by rw [Nat.add_mul, one_mul] at hlt; omega
      have hsub' := hsub (h - k * t) hmem hlt'
      have heq : h - k * t - t = h - (k + 1) * t := by rw [Nat.add_mul, one_mul, Nat.sub_sub]
      rwa [← heq]

/-- **$\beta$-set characterization of $t$-cores**: for $0 < t$, a Young diagram `μ` is a $t$-core
if and only if no element of $\beta(\mu)$ is divisible by $t$ and for every $h \in \beta(\mu)$ with
$t < h$, one has $h - t \in \beta(\mu)$. -/
theorem isCore_iff_betaSet {μ : YoungDiagram} {t : ℕ} (ht : 0 < t) :
    μ.IsCore t ↔
      (∀ h ∈ μ.betaSet, ¬ (t ∣ h)) ∧ (∀ h ∈ μ.betaSet, t < h → h - t ∈ μ.betaSet) := by
  constructor
  · intro hcore
    refine ⟨fun h hh hdvd ↦ ?_, fun h hh hlt ↦ ?_⟩
    · rcases mem_betaSet_iff.mp hh with ⟨i, hi, rfl⟩
      exact hcore (i, 0) (mem_iff_lt_colLen.mpr hi) hdvd
    · by_contra hnot
      obtain ⟨c, hc, heq⟩ :=
        (exists_mem_hookLength_eq_iff_betaSet ht).mpr ⟨h, hh, hlt.le, hnot⟩
      exact hcore c hc (heq ▸ dvd_rfl)
  · rintro ⟨hndvd, hsub⟩ ⟨i, j⟩ hc ⟨k, hk⟩
    have hpos : 0 < μ.hookLength (i, j) := μ.hookLength_pos (i, j)
    have hk1 : 1 ≤ k := by rcases Nat.eq_zero_or_pos k with rfl | hkpos <;> omega
    have hi : i < μ.colLen 0 := lt_colLen_zero_of_mem hc
    have hh : μ.firstColHook i ∈ μ.betaSet := firstColHook_mem_betaSet hi
    have hle : k * t ≤ μ.firstColHook i := by
      rw [mul_comm, ← hk]
      exact hookLength_le_firstColHook hc
    have hnot : μ.firstColHook i - k * t ∉ μ.betaSet := by
      have hnot' := firstColHook_sub_hookLength_notMem_betaSet hc
      rwa [hk, mul_comm] at hnot'
    obtain ⟨hne, himp⟩ :=
      betaSet_sub_mul_mem_of_isCore_cond ht hndvd hsub k hk1 (μ.firstColHook i) hh
    exact hnot (himp (lt_of_le_of_ne hle hne.symm))

/-- Non-vacuity witness on `YoungDiagram`: there exists a non-empty $3$-core Young diagram. -/
theorem exists_isCore_three : ∃ μ : YoungDiagram, μ ≠ ⊥ ∧ μ.IsCore 3 :=
  ⟨horizontal 2, horizontal_ne_bot (by decide), isCore_horizontal (by decide)⟩

/-- Non-tautology witness on `YoungDiagram`: there exists a Young diagram that is not a $2$-core. -/
theorem exists_not_isCore_two : ∃ μ : YoungDiagram, ¬ μ.IsCore 2 :=
  ⟨horizontal 2, not_isCore_horizontal (by decide) le_rfl⟩

/-- Non-vacuity witness on `YoungDiagram` for `IsPairCore`: `horizontal 2` is a $(3, 5)$-core. -/
theorem exists_isPairCore_three_five : ∃ μ : YoungDiagram, μ ≠ ⊥ ∧ μ.IsPairCore 3 5 :=
  ⟨horizontal 2, horizontal_ne_bot (by decide),
    isCore_horizontal (by decide), isCore_horizontal (by decide)⟩

/-- Non-tautology witness on `YoungDiagram` for `IsPairCore`: `horizontal 2` is not a
$(2, 3)$-core. -/
theorem exists_not_isPairCore_two_three : ∃ μ : YoungDiagram, ¬ μ.IsPairCore 2 3 :=
  ⟨horizontal 2, fun h ↦ not_isCore_horizontal (by decide) le_rfl h.1⟩

/-- Non-vacuity witness on `YoungDiagram` for `IsMultiCore`: `horizontal 2` is a simultaneous
$\{3, 5\}$-core. -/
theorem exists_isMultiCore_three_five :
    ∃ μ : YoungDiagram, μ ≠ ⊥ ∧ μ.IsMultiCore ({3, 5} : Set ℕ) :=
  ⟨horizontal 2, horizontal_ne_bot (by decide),
    isMultiCore_pair_iff.mpr ⟨isCore_horizontal (by decide), isCore_horizontal (by decide)⟩⟩

/-- Non-tautology witness on `YoungDiagram` for `IsMultiCore`: `horizontal 2` is not a simultaneous
$\{2, 3\}$-core. -/
theorem exists_not_isMultiCore_two_three :
    ∃ μ : YoungDiagram, ¬ μ.IsMultiCore ({2, 3} : Set ℕ) :=
  ⟨horizontal 2, fun h ↦
    not_isCore_horizontal (by decide) le_rfl (h 2 (Set.mem_insert 2 {3}))⟩

end YoungDiagram

/-! ### Core integer partitions and nontrivial witnesses on `Nat.Partition 2` -/

namespace Nat.Partition

/-- An integer partition $p \vdash n$ is a **$t$-core** (`Nat.Partition.IsCore`) if its Young
diagram `YoungDiagram.ofPartition p` is a $t$-core. -/
def IsCore {n : ℕ} (t : ℕ) (p : n.Partition) : Prop :=
  (YoungDiagram.ofPartition p).IsCore t

/-- Defining characterization of `Nat.Partition.IsCore`: an integer partition $p \vdash n$ is a
$t$-core if and only if `YoungDiagram.ofPartition p` is a $t$-core. -/
@[simp, grind =]
theorem isCore_iff {n t : ℕ} {p : n.Partition} :
    p.IsCore t ↔ (YoungDiagram.ofPartition p).IsCore t :=
  Iff.rfl

/-- `Nat.Partition.IsCore` is decidable for every $t \in \mathbb{N}$ and partition $p \vdash n$. -/
instance instDecidableIsCore {n : ℕ} (t : ℕ) (p : n.Partition) : Decidable (p.IsCore t) :=
  YoungDiagram.instDecidableIsCore t (YoungDiagram.ofPartition p)

/-- An integer partition $p \vdash n$ is an **$(s, t)$-core** (`Nat.Partition.IsPairCore`) if its
Young diagram `YoungDiagram.ofPartition p` is an $(s, t)$-core. -/
def IsPairCore {n : ℕ} (s t : ℕ) (p : n.Partition) : Prop :=
  (YoungDiagram.ofPartition p).IsPairCore s t

/-- Defining characterization of `Nat.Partition.IsPairCore`: an integer partition $p \vdash n$ is
an $(s, t)$-core if and only if `YoungDiagram.ofPartition p` is an $(s, t)$-core. -/
@[simp, grind =]
theorem isPairCore_iff {n s t : ℕ} {p : n.Partition} :
    p.IsPairCore s t ↔ (YoungDiagram.ofPartition p).IsPairCore s t :=
  Iff.rfl

/-- `Nat.Partition.IsPairCore` is decidable for all $s, t \in \mathbb{N}$ and $p \vdash n$. -/
instance instDecidableIsPairCore {n : ℕ} (s t : ℕ) (p : n.Partition) :
    Decidable (p.IsPairCore s t) :=
  YoungDiagram.instDecidableIsPairCore s t (YoungDiagram.ofPartition p)

/-- An integer partition $p \vdash n$ is a **simultaneous $A$-core** (`Nat.Partition.IsMultiCore`)
if its Young diagram `YoungDiagram.ofPartition p` is a simultaneous $A$-core. -/
def IsMultiCore {n : ℕ} (A : Set ℕ) (p : n.Partition) : Prop :=
  (YoungDiagram.ofPartition p).IsMultiCore A

/-- Defining characterization of `Nat.Partition.IsMultiCore`: an integer partition $p \vdash n$ is
a simultaneous $A$-core if and only if `YoungDiagram.ofPartition p` is a simultaneous $A$-core. -/
@[simp, grind =]
theorem isMultiCore_iff {n : ℕ} {A : Set ℕ} {p : n.Partition} :
    p.IsMultiCore A ↔ (YoungDiagram.ofPartition p).IsMultiCore A :=
  Iff.rfl

/-- Every integer partition $p \vdash n$ is a simultaneous $\emptyset$-core. -/
theorem isMultiCore_empty {n : ℕ} (p : n.Partition) : p.IsMultiCore ∅ := by
  simp [IsMultiCore]

/-- An integer partition $p \vdash n$ is a simultaneous $\{s\}$-core if and only if it is an
$s$-core. -/
@[grind =]
theorem isMultiCore_singleton_iff {n s : ℕ} {p : n.Partition} :
    p.IsMultiCore ({s} : Set ℕ) ↔ p.IsCore s := by
  simp [IsMultiCore, IsCore]

/-- An integer partition $p \vdash n$ is a simultaneous $(A \cup \{s\})$-core if and only if it is
an $s$-core and a simultaneous $A$-core. -/
@[grind =]
theorem isMultiCore_insert_iff {n s : ℕ} {A : Set ℕ} {p : n.Partition} :
    p.IsMultiCore (insert s A) ↔ p.IsCore s ∧ p.IsMultiCore A := by
  simp [IsMultiCore, IsCore]

/-- An integer partition $p \vdash n$ is a simultaneous $\{s, t\}$-core if and only if it is an
$(s, t)$-core. -/
theorem isMultiCore_pair_iff {n s t : ℕ} {p : n.Partition} :
    p.IsMultiCore ({s, t} : Set ℕ) ↔ p.IsPairCore s t := by
  simp [IsMultiCore, IsPairCore]

/-- Every integer partition $p \vdash n$ is a $0$-core. -/
theorem isCore_zero {n : ℕ} (p : n.Partition) : p.IsCore 0 :=
  (YoungDiagram.ofPartition p).isCore_zero

/-- If $t \mid s$ and $p \vdash n$ is a $t$-core, then $p$ is also an $s$-core. -/
theorem IsCore.of_dvd {n t s : ℕ} {p : n.Partition} (hp : p.IsCore t) (hdvd : t ∣ s) :
    p.IsCore s :=
  YoungDiagram.IsCore.of_dvd hp hdvd

/-- **Conjugation invariance of $t$-core partitions**: $p^{\mathrm{conj}}$ is a $t$-core if and
only if $p$ is a $t$-core. -/
@[grind =]
theorem isCore_conjugate_iff {n t : ℕ} {p : n.Partition} :
    p.conjugate.IsCore t ↔ p.IsCore t := by
  rw [isCore_iff, isCore_iff, YoungDiagram.ofPartition_conjugate, YoungDiagram.isCore_transpose_iff]

/-- **Conjugation invariance of $(s, t)$-core partitions**: $p^{\mathrm{conj}}$ is an $(s, t)$-core
if and only if $p$ is an $(s, t)$-core. -/
@[grind =]
theorem isPairCore_conjugate_iff {n s t : ℕ} {p : n.Partition} :
    p.conjugate.IsPairCore s t ↔ p.IsPairCore s t := by
  rw [isPairCore_iff, isPairCore_iff, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.isPairCore_transpose_iff]

/-- **Conjugation invariance of simultaneous $A$-core partitions**: $p^{\mathrm{conj}}$ is a
simultaneous $A$-core if and only if $p$ is a simultaneous $A$-core. -/
@[grind =]
theorem isMultiCore_conjugate_iff {n : ℕ} {A : Set ℕ} {p : n.Partition} :
    p.conjugate.IsMultiCore A ↔ p.IsMultiCore A := by
  rw [isMultiCore_iff, isMultiCore_iff, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.isMultiCore_transpose_iff]

/-- Every partition of $0$ is a $p$-core for all $p \in \mathbb{N}$. -/
theorem isCore_of_zero (p : ℕ) (π : Nat.Partition 0) : π.IsCore p := by
  rw [Subsingleton.elim π (Nat.Partition.indiscrete 0), isCore_iff,
    YoungDiagram.ofPartition_indiscrete_eq_horizontal, YoungDiagram.horizontal_zero]
  exact YoungDiagram.isCore_bot p

/-- For $n < p$, the single-part indiscrete partition $(n) \vdash n$ is a $p$-core. -/
theorem isCore_indiscrete {n p : ℕ} (hp : n < p) : (Nat.Partition.indiscrete n).IsCore p := by
  rw [isCore_iff, YoungDiagram.ofPartition_indiscrete_eq_horizontal]
  exact YoungDiagram.isCore_horizontal hp

/-- For $2 \le p$, every partition of $1$ is a $p$-core. -/
theorem isCore_of_one {p : ℕ} (hp : 2 ≤ p) (π : Nat.Partition 1) : π.IsCore p :=
  Subsingleton.elim π (Nat.Partition.indiscrete 1) ▸ isCore_indiscrete hp

/-- For $1 \le p \le n$, the single-part indiscrete partition $(n) \vdash n$ is not a $p$-core. -/
theorem not_isCore_indiscrete {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ n) :
    ¬ (Nat.Partition.indiscrete n).IsCore p := by
  rw [isCore_iff, YoungDiagram.ofPartition_indiscrete_eq_horizontal]
  exact YoungDiagram.not_isCore_horizontal hp1 hpn

/-- The carrier `Nat.Partition 2` is nontrivial, witnessed by $(2)$ and $(1, 1)$. -/
instance instNontrivialTwo : Nontrivial (Nat.Partition 2) := by
  refine ⟨⟨Nat.Partition.indiscrete 2, TauCeti.Nat.Partition.ones 2, fun h ↦ ?_⟩⟩
  have hcard := congrArg (fun p : Nat.Partition 2 ↦ p.parts.card) h
  rw [Nat.Partition.indiscrete_parts (by decide), TauCeti.Nat.Partition.ones_parts] at hcard
  simp at hcard

/-- For any $n, p \in \mathbb{N}$ with $n < p$, there exists a $p$-core partition of $n$. -/
theorem exists_isCore {n p : ℕ} (hp : n < p) : ∃ π : Nat.Partition n, π.IsCore p :=
  ⟨Nat.Partition.indiscrete n, isCore_indiscrete hp⟩

/-- For any $n, p \in \mathbb{N}$ with $1 \le p \le n$, there exists a partition of $n$ that is not
a $p$-core. -/
theorem exists_not_isCore {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ n) :
    ∃ π : Nat.Partition n, ¬ π.IsCore p :=
  ⟨Nat.Partition.indiscrete n, not_isCore_indiscrete hp1 hpn⟩

/-- Non-vacuity witness on nontrivial `Nat.Partition 2`: $(2) \vdash 2$ is a $(3, 5)$-core. -/
theorem exists_isPairCore_three_five_two : ∃ p : Nat.Partition 2, p.IsPairCore 3 5 :=
  ⟨Nat.Partition.indiscrete 2, isCore_indiscrete (by decide), isCore_indiscrete (by decide)⟩

/-- Non-tautology witness on nontrivial `Nat.Partition 2`: $(2) \vdash 2$ is not a $(2, 3)$-core. -/
theorem exists_not_isPairCore_two_three_two : ∃ p : Nat.Partition 2, ¬ p.IsPairCore 2 3 :=
  ⟨Nat.Partition.indiscrete 2, fun h ↦ not_isCore_indiscrete (by decide) le_rfl h.1⟩

/-- Non-vacuity witness on nontrivial `Nat.Partition 2`: $(2) \vdash 2$ is a simultaneous
$\{3, 5\}$-core. -/
theorem exists_isMultiCore_three_five_two :
    ∃ p : Nat.Partition 2, p.IsMultiCore ({3, 5} : Set ℕ) :=
  ⟨Nat.Partition.indiscrete 2,
    isMultiCore_pair_iff.mpr ⟨isCore_indiscrete (by decide), isCore_indiscrete (by decide)⟩⟩

/-- Non-tautology witness on nontrivial `Nat.Partition 2`: $(2) \vdash 2$ is not a simultaneous
$\{2, 3\}$-core. -/
theorem exists_not_isMultiCore_two_three_two :
    ∃ p : Nat.Partition 2, ¬ p.IsMultiCore ({2, 3} : Set ℕ) :=
  ⟨Nat.Partition.indiscrete 2, fun h ↦
    not_isCore_indiscrete (by decide) le_rfl (h 2 (Set.mem_insert 2 {3}))⟩

end Nat.Partition

/-! ### Anderson's step-complement set and simultaneous $A$-core bijection -/

namespace YoungDiagram

/-- **Anderson's step-complement set**
$P_A = \{m \in \mathbb{N} \mid 0 < m \wedge m \notin \langle A \rangle_+\}$ associated with an
arbitrary step set $A \subseteq \mathbb{N}$. -/
def stepComplementSet (A : Set ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ m ∉ AddSubmonoid.closure A}

/-- Definitional formula for `YoungDiagram.stepComplementSet`. -/
theorem stepComplementSet_def (A : Set ℕ) :
    stepComplementSet A = {m : ℕ | 0 < m ∧ m ∉ AddSubmonoid.closure A} :=
  rfl

/-- Membership characterization for `YoungDiagram.stepComplementSet`: $m \in P_A$ if and only if
$0 < m$ and $m \notin \langle A \rangle_+$. -/
@[simp, grind =]
theorem mem_stepComplementSet_iff {A : Set ℕ} {m : ℕ} :
    m ∈ stepComplementSet A ↔ 0 < m ∧ m ∉ AddSubmonoid.closure A :=
  Iff.rfl

/-- Every element of `YoungDiagram.stepComplementSet` is strictly positive. -/
theorem pos_of_mem_stepComplementSet {A : Set ℕ} {m : ℕ} (hm : m ∈ stepComplementSet A) :
    0 < m :=
  hm.1

/-- Zero never belongs to `YoungDiagram.stepComplementSet`. -/
theorem zero_notMem_stepComplementSet (A : Set ℕ) : 0 ∉ stepComplementSet A :=
  fun h ↦ Nat.lt_irrefl 0 h.1

private theorem closure_diff_singleton_zero (A : Set ℕ) :
    AddSubmonoid.closure (A \ {0}) = AddSubmonoid.closure A := by
  apply le_antisymm (AddSubmonoid.closure_mono Set.sdiff_subset)
  rw [AddSubmonoid.closure_le]
  intro a ha
  rcases eq_or_ne a 0 with rfl | ha0
  · exact zero_mem _
  · exact AddSubmonoid.subset_closure ⟨ha, ha0⟩

/-- Removing $0$ from $A$ leaves `YoungDiagram.stepComplementSet` unchanged. -/
@[simp, grind =]
theorem stepComplementSet_diff_singleton_zero (A : Set ℕ) :
    stepComplementSet (A \ {0}) = stepComplementSet A := by
  simp only [stepComplementSet_def, closure_diff_singleton_zero]

/-- Explicit characterization of $P_{\{s\}}$: $m \in P_{\{s\}}$ if and only if $0 < m$ and
$s \nmid m$. -/
theorem mem_stepComplementSet_singleton_iff {s m : ℕ} :
    m ∈ stepComplementSet ({s} : Set ℕ) ↔ 0 < m ∧ ¬ (s ∣ m) := by
  simp [mem_stepComplementSet_iff, AddSubmonoid.mem_closure_singleton,
    dvd_iff_exists_eq_mul_left, eq_comm]

/-- **Downward step closure of $P_A$**: if $y \in P_A$, $a \in A$, and $a < y$, then
$y - a \in P_A$. -/
theorem sub_mem_stepComplementSet {A : Set ℕ} {y a : ℕ} (hy : y ∈ stepComplementSet A)
    (ha : a ∈ A) (hlt : a < y) :
    y - a ∈ stepComplementSet A := by
  refine ⟨by omega, fun hmem ↦ hy.2 ?_⟩
  have hadd := add_mem hmem (AddSubmonoid.subset_closure ha)
  rwa [Nat.sub_add_cancel hlt.le] at hadd

/-- A finite subset $B \subset \mathbb{N}$ is a **step order ideal** of $P_A$
(`YoungDiagram.IsStepOrderIdeal`) if $B \subseteq P_A$ and for all $y \in B$ and $a \in A$ with
$a < y$, one has $y - a \in B$. -/
def IsStepOrderIdeal (A : Set ℕ) (B : Finset ℕ) : Prop :=
  (↑B : Set ℕ) ⊆ stepComplementSet A ∧ ∀ y ∈ B, ∀ a ∈ A, a < y → y - a ∈ B

/-- Defining characterization of `YoungDiagram.IsStepOrderIdeal`: $B \subseteq P_A$ and $B$ is
closed under subtracting any $a \in A$ strictly smaller than $y \in B$. -/
@[simp, grind =]
theorem isStepOrderIdeal_iff {A : Set ℕ} {B : Finset ℕ} :
    IsStepOrderIdeal A B ↔
      (↑B : Set ℕ) ⊆ stepComplementSet A ∧ ∀ y ∈ B, ∀ a ∈ A, a < y → y - a ∈ B :=
  Iff.rfl

/-- Removing $0$ from $A$ leaves `YoungDiagram.IsStepOrderIdeal` unchanged. -/
@[grind =]
theorem isStepOrderIdeal_diff_singleton_zero_iff {A : Set ℕ} {B : Finset ℕ} :
    IsStepOrderIdeal (A \ {0}) B ↔ IsStepOrderIdeal A B := by
  rw [isStepOrderIdeal_iff, isStepOrderIdeal_iff, stepComplementSet_diff_singleton_zero]
  refine and_congr_right fun _ ↦ ⟨fun h y hy a ha hlt ↦ ?_, fun h y hy a ha hlt ↦ h y hy a ha.1 hlt⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa using hy
  · exact h y hy a ⟨ha, ha0⟩ hlt

/-- The empty finite set $\emptyset$ is a step order ideal of $P_A$ for every $A \subseteq
\mathbb{N}$. -/
theorem isStepOrderIdeal_empty (A : Set ℕ) : IsStepOrderIdeal A ∅ := by
  simp [IsStepOrderIdeal]

/-- Active-step non-vacuity witness on nontrivial `Finset ℕ`: $\{1, 3\}$ is a step order ideal of
$P_{\{2\}}$ (with $3 \in \{1, 3\}$, $2 \in \{2\}$, $2 < 3$, and $3 - 2 = 1 \in \{1, 3\}$). -/
theorem isStepOrderIdeal_pair_one_three : IsStepOrderIdeal ({2} : Set ℕ) {1, 3} := by
  rw [isStepOrderIdeal_iff]
  refine ⟨fun x hx ↦ ?_, fun y hy a ha hlt ↦ ?_⟩
  · rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_stepComplementSet_singleton_iff]
    rcases hx with rfl | rfl <;> exact ⟨by omega, by decide⟩
  · rw [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
    rw [Set.mem_singleton_iff] at ha
    omega

/-- Non-tautology witness on nontrivial `Finset ℕ`: $\{2\}$ is not a step order ideal of
$P_{\{2\}}$. -/
theorem not_isStepOrderIdeal_singleton_two : ¬ IsStepOrderIdeal ({2} : Set ℕ) {2} := by
  intro h
  have hmem : 2 ∈ stepComplementSet ({2} : Set ℕ) := h.1 (Finset.mem_singleton_self 2)
  rw [mem_stepComplementSet_singleton_iff] at hmem
  exact hmem.2 dvd_rfl

private theorem notMem_of_mem_closure_of_sub_closed {A : Set ℕ} {B : Finset ℕ} (h0 : 0 ∉ B)
    (hnotA : ∀ a ∈ A, a ∉ B) (hsub : ∀ y ∈ B, ∀ a ∈ A, a < y → y - a ∈ B) :
    ∀ n ∈ AddSubmonoid.closure A, n ∉ B ∧ ∀ h ∈ B, n < h → h - n ∈ B := by
  intro n hn
  induction hn using AddSubmonoid.closure_induction with
  | mem a ha => exact ⟨hnotA a ha, fun h hh hlt ↦ hsub h hh a ha hlt⟩
  | zero => exact ⟨h0, fun h hh _ ↦ by simpa using hh⟩
  | add x y _ _ ihx ihy =>
    refine ⟨fun hxy ↦ ?_, fun h hh hlt ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · exact ihy.1 (by simpa using hxy)
      · have hy_lt : y < x + y := by omega
        have hxB : x ∈ B := by simpa [Nat.add_sub_cancel] using ihy.2 (x + y) hxy hy_lt
        exact ihx.1 hxB
    · rcases Nat.eq_zero_or_pos y with rfl | hypos
      · simpa using ihx.2 h hh (by omega)
      · have hxB : h - x ∈ B := ihx.2 h hh (by omega)
        have hxyB : h - x - y ∈ B := ihy.2 (h - x) hxB (by omega)
        rwa [Nat.sub_sub] at hxyB

/-- **Anderson's unconditional simultaneous $A$-core characterization**: for every step set
$A \subseteq \mathbb{N}$, a Young diagram `μ` is a simultaneous $A$-core if and only if its
$\beta$-set $\beta(\mu)$ is a step order ideal of $P_A$. -/
theorem isMultiCore_iff_isStepOrderIdeal {A : Set ℕ} {μ : YoungDiagram} :
    μ.IsMultiCore A ↔ IsStepOrderIdeal A μ.betaSet := by
  rw [← isMultiCore_diff_singleton_zero_iff, ← isStepOrderIdeal_diff_singleton_zero_iff,
    isStepOrderIdeal_iff]
  set Apos : Set ℕ := A \ {0}
  have hApos : ∀ a ∈ Apos, 0 < a := fun a ha ↦ Nat.pos_of_ne_zero ha.2
  constructor
  · intro hcore
    have hchar : ∀ a ∈ Apos, (∀ h ∈ μ.betaSet, ¬ (a ∣ h)) ∧
        (∀ h ∈ μ.betaSet, a < h → h - a ∈ μ.betaSet) :=
      fun a ha ↦ (isCore_iff_betaSet (hApos a ha)).mp (hcore a ha)
    have hclosed : ∀ y ∈ μ.betaSet, ∀ a ∈ Apos, a < y → y - a ∈ μ.betaSet :=
      fun y hy a ha hlt ↦ (hchar a ha).2 y hy hlt
    have hnotA : ∀ a ∈ Apos, a ∉ μ.betaSet := fun a ha haB ↦ (hchar a ha).1 a haB dvd_rfl
    refine ⟨fun h hh ↦ ⟨pos_of_mem_betaSet hh, fun hcl ↦ ?_⟩, hclosed⟩
    exact (notMem_of_mem_closure_of_sub_closed (zero_notMem_betaSet μ) hnotA hclosed h hcl).1 hh
  · rintro ⟨hsubP, hclosed⟩ a ha
    rw [isCore_iff_betaSet (hApos a ha)]
    refine ⟨fun h hh ⟨k, hk⟩ ↦ ?_, fun h hh hlt ↦ hclosed h hh a ha hlt⟩
    subst hk
    have hmemP : a * k ∈ stepComplementSet Apos := hsubP hh
    apply hmemP.2
    rw [mul_comm, ← smul_eq_mul]
    exact nsmul_mem (AddSubmonoid.subset_closure ha) k

/-- Unconditional step-order-ideal characterization of $s$-core Young diagrams (valid for every
$s \in \mathbb{N}$, including $s = 0$). -/
theorem isCore_iff_isStepOrderIdeal {s : ℕ} {μ : YoungDiagram} :
    μ.IsCore s ↔ IsStepOrderIdeal ({s} : Set ℕ) μ.betaSet := by
  rw [← isMultiCore_singleton_iff, isMultiCore_iff_isStepOrderIdeal]

/-- Unconditional step-order-ideal characterization of $(s, t)$-core Young diagrams (valid for all
$s, t \in \mathbb{N}$). -/
theorem isPairCore_iff_isStepOrderIdeal {s t : ℕ} {μ : YoungDiagram} :
    μ.IsPairCore s t ↔ IsStepOrderIdeal ({s, t} : Set ℕ) μ.betaSet := by
  rw [← isMultiCore_pair_iff, isMultiCore_iff_isStepOrderIdeal]

/-- For any finite set $B \subseteq \mathbb{N}_{>0}$ of positive integers and any step set
$A \subseteq \mathbb{N}$, the reconstructed Young diagram `YoungDiagram.ofBetaSet` at $B$ is a
simultaneous $A$-core if and only if $B$ is a step order ideal of $P_A$. -/
theorem isMultiCore_ofBetaSet_iff_isStepOrderIdeal {A : Set ℕ} {B : Finset ℕ}
    (hB : ∀ x ∈ B, 0 < x) :
    (ofBetaSet B).IsMultiCore A ↔ IsStepOrderIdeal A B := by
  rw [isMultiCore_iff_isStepOrderIdeal, betaSet_ofBetaSet hB]

/-- **Anderson's simultaneous $A$-core bijection**: for every step set $A \subseteq \mathbb{N}$,
`YoungDiagram.betaSet` and `YoungDiagram.ofBetaSet` restrict to a canonical equivalence between
simultaneous $A$-core Young diagrams and finite step order ideals of $P_A$. -/
def multiCoreEquivStepOrderIdeal (A : Set ℕ) :
    {μ : YoungDiagram // μ.IsMultiCore A} ≃ {B : Finset ℕ // IsStepOrderIdeal A B} where
  toFun μ := ⟨μ.val.betaSet, isMultiCore_iff_isStepOrderIdeal.mp μ.property⟩
  invFun B := ⟨ofBetaSet B.val, (isMultiCore_ofBetaSet_iff_isStepOrderIdeal
    (fun _ hx ↦ pos_of_mem_stepComplementSet (B.property.1 hx))).mpr B.property⟩
  left_inv μ := Subtype.ext (ofBetaSet_betaSet μ.val)
  right_inv B := Subtype.ext (betaSet_ofBetaSet
    (fun _ hx ↦ pos_of_mem_stepComplementSet (B.property.1 hx)))

/-- Forward evaluation of `YoungDiagram.multiCoreEquivStepOrderIdeal`: the underlying finite set of
the image of `μ` is `μ.1.betaSet`. -/
@[simp, grind =]
theorem multiCoreEquivStepOrderIdeal_apply (A : Set ℕ)
    (μ : {μ : YoungDiagram // μ.IsMultiCore A}) :
    (multiCoreEquivStepOrderIdeal A μ : Finset ℕ) = μ.val.betaSet :=
  rfl

/-- Inverse evaluation of `YoungDiagram.multiCoreEquivStepOrderIdeal`: the underlying Young diagram
of the inverse image of `B` is `YoungDiagram.ofBetaSet B.1`. -/
@[simp, grind =]
theorem multiCoreEquivStepOrderIdeal_symm_apply (A : Set ℕ)
    (B : {B : Finset ℕ // IsStepOrderIdeal A B}) :
    ((multiCoreEquivStepOrderIdeal A).symm B : YoungDiagram) = ofBetaSet B.val :=
  rfl

end YoungDiagram

namespace Nat.Partition

/-- Unconditional step-order-ideal characterization of $s$-core integer partitions (valid for all
$s \in \mathbb{N}$). -/
theorem isCore_iff_isStepOrderIdeal {n s : ℕ} {p : n.Partition} :
    p.IsCore s ↔ YoungDiagram.IsStepOrderIdeal ({s} : Set ℕ) p.betaSet :=
  YoungDiagram.isCore_iff_isStepOrderIdeal

/-- Unconditional step-order-ideal characterization of $(s, t)$-core integer partitions (valid for
all $s, t \in \mathbb{N}$). -/
theorem isPairCore_iff_isStepOrderIdeal {n s t : ℕ} {p : n.Partition} :
    p.IsPairCore s t ↔ YoungDiagram.IsStepOrderIdeal ({s, t} : Set ℕ) p.betaSet :=
  YoungDiagram.isPairCore_iff_isStepOrderIdeal

/-- Unconditional step-order-ideal characterization of simultaneous $A$-core integer partitions
(valid for every $A \subseteq \mathbb{N}$). -/
theorem isMultiCore_iff_isStepOrderIdeal {n : ℕ} {A : Set ℕ} {p : n.Partition} :
    p.IsMultiCore A ↔ YoungDiagram.IsStepOrderIdeal A p.betaSet :=
  YoungDiagram.isMultiCore_iff_isStepOrderIdeal

end Nat.Partition

end
