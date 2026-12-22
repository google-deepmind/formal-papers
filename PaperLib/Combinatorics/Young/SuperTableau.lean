module

public import PaperLib.RepresentationTheory.SchurSuperalgebra.HookWeight
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram

import PaperLib.Combinatorics.Young.CorePartition
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# $(m \mid n)$-Hook Partitions, Super-Semistandard Tableaux, and the Berele–Regev Theorem

This module formalizes $(m \mid n)$-hook Young diagrams and integer partitions,
$\mathbb{Z}/2\mathbb{Z}$-graded $(m \mid n)$-super-semistandard Young tableaux
(`SuperYoungTableau`), their decidable equality and finite-type structure, the canonical
Berele–Regev hook tableau (`SuperYoungTableau.canonical`), and the Berele–Regev Hook-Partition
Theorem (`SuperYoungTableau.nonempty_iff_isHookPartition`):

1. **$(m \mid n)$-Hook Young Diagrams and Partitions**:
   - `YoungDiagram.IsHookPartition m n μ` ($\mu_m \le n$), cell-exclusion characterization
     `YoungDiagram.isHookPartition_iff_notMem` ($(m, n) \notin \mu$), column-length
     characterization `YoungDiagram.isHookPartition_iff_colLen_le` ($\mu'_n \le m$), transpose
     duality `YoungDiagram.isHookPartition_transpose_iff`, bridge
     `YoungDiagram.isHookPartition_iff_isHookWeight` to
     `PaperLib.SchurSuperalgebra.IsHookWeight m n μ.rowLen`, and the four-way equivalence
     `YoungDiagram.isHookPartition_tfae`, together with explicit nontrivial positive and negative
     witnesses.
   - `Nat.Partition.IsHookPartition m n λ`, equivalence with `YoungDiagram.IsHookPartition` on
     `YoungDiagram.ofPartition λ`, conjugate duality `Nat.Partition.isHookPartition_conjugate_iff`,
     and nontrivial positive and negative witnesses on `Nat.Partition 2`.
2. **$(m \mid n)$-Super-Semistandard Young Tableaux and the Berele–Regev Theorem**:
   - `SuperYoungTableau m n μ`: fillings of a Young diagram $\mu$ over the $(m \mid n)$-super
     alphabet $\{0, \dots, m + n - 1\}$ (with even letters $< m$ and odd letters $\ge m$) that
     vanish outside $\mu$, increase weakly along rows and columns, increase strictly along rows on
     odd letters, and increase strictly down columns on even letters.
   - `SuperYoungTableau.cellFilling`, `SuperYoungTableau.IsSuperCellFilling`,
     `SuperYoungTableau.cellFillingEquiv`, `SuperYoungTableau.instDecidableEq`, and
     `SuperYoungTableau.instFintype`: equivalence with valid cell fillings
     $\mu.\mathrm{cells} \to \mathrm{Fin}\,(m + n)$, decidable equality, and finite-type structure.
   - `SuperYoungTableau.canonical`: the canonical Berele–Regev super-tableau of an $(m \mid n)$-hook
     Young diagram $\mu$, filling $(i, j) \in \mu$ with $i$ for $i < m$ and $m + j$ for $m \le i$.
   - Inductive row-and-column lower bounds (`SuperYoungTableau.row_le_entry_of_lt`,
     `SuperYoungTableau.le_entry_row`, `SuperYoungTableau.add_col_le_entry_row`), the
     **Berele–Regev Hook-Partition Theorem** (`SuperYoungTableau.nonempty_iff_isHookPartition`,
     `SuperYoungTableau.card_pos_iff_isHookPartition`), and an explicit `[Nontrivial]` witness on
     the single-box shape at grading $(1 \mid 1)$.

## Main declarations

- `YoungDiagram.IsHookPartition`, `YoungDiagram.isHookPartition_iff`,
  `YoungDiagram.isHookPartition_iff_notMem`, `YoungDiagram.isHookPartition_iff_colLen_le`,
  `YoungDiagram.isHookPartition_transpose_iff`, `YoungDiagram.isHookPartition_iff_isHookWeight`,
  `YoungDiagram.isHookPartition_tfae`:
  $(m \mid n)$-hook condition on Young diagrams and equivalent characterizations.
- `Nat.Partition.IsHookPartition`, `Nat.Partition.isHookPartition_iff`,
  `Nat.Partition.isHookPartition_iff_rowLen_le`, `Nat.Partition.isHookPartition_conjugate_iff`:
  $(m \mid n)$-hook condition on integer partitions $\lambda \vdash N$.
- `SuperYoungTableau`, `SuperYoungTableau.instFunLike`, `SuperYoungTableau.ext`,
  `SuperYoungTableau.copy`, `SuperYoungTableau.cellFilling`,
  `SuperYoungTableau.IsSuperCellFilling`, `SuperYoungTableau.cellFillingEquiv`,
  `SuperYoungTableau.instDecidableEq`, `SuperYoungTableau.instFintype`:
  $(m \mid n)$-super-semistandard Young tableaux of shape $\mu$, cell-filling equivalence,
  decidable equality, and finite-type structure.
- `SuperYoungTableau.canonical`, `SuperYoungTableau.canonical_apply`,
  `SuperYoungTableau.row_le_entry_of_lt`, `SuperYoungTableau.le_entry_row`,
  `SuperYoungTableau.add_col_le_entry_row`, `SuperYoungTableau.isHookPartition`,
  `SuperYoungTableau.nonempty_iff_isHookPartition`,
  `SuperYoungTableau.card_pos_iff_isHookPartition`:
  canonical Berele–Regev super-tableau, inductive lower bounds, and the Berele–Regev theorem.
-/

@[expose] public section

section HookPartitions

namespace YoungDiagram

/-- A Young diagram $\mu$ is an $(m \mid n)$-hook Young diagram (or $(m \mid n)$-hook partition)
if its $m$-th row ($0$-indexed) has length at most $n$: $\mu.\mathrm{rowLen}(m) \le n$. -/
def IsHookPartition (m n : ℕ) (μ : YoungDiagram) : Prop :=
  μ.rowLen m ≤ n

/-- Defining equivalence for `YoungDiagram.IsHookPartition`. -/
@[simp, grind =]
theorem isHookPartition_iff {m n : ℕ} {μ : YoungDiagram} :
    μ.IsHookPartition m n ↔ μ.rowLen m ≤ n :=
  Iff.rfl

/-- A Young diagram $\mu$ is an $(m \mid n)$-hook partition if and only if the cell $(m, n)$ does
not belong to $\mu$. -/
theorem isHookPartition_iff_notMem {m n : ℕ} {μ : YoungDiagram} :
    μ.IsHookPartition m n ↔ (m, n) ∉ μ := by
  rw [isHookPartition_iff, mem_iff_lt_rowLen, not_lt]

/-- Decidability of `YoungDiagram.IsHookPartition` at $(m, n)$ for $\mu$ via $(m, n) \notin \mu$. -/
instance instDecidableIsHookPartition (m n : ℕ) (μ : YoungDiagram) :
    Decidable (μ.IsHookPartition m n) :=
  decidable_of_iff ((m, n) ∉ μ.cells) isHookPartition_iff_notMem.symm

/-- A Young diagram $\mu$ is an $(m \mid n)$-hook partition if and only if its $n$-th column
($0$-indexed) has length at most $m$. -/
theorem isHookPartition_iff_colLen_le {m n : ℕ} {μ : YoungDiagram} :
    μ.IsHookPartition m n ↔ μ.colLen n ≤ m := by
  rw [isHookPartition_iff_notMem, mem_iff_lt_colLen, not_lt]

/-- Transpose duality for hook partitions: $\mu^t$ is an $(n \mid m)$-hook partition if and only if
$\mu$ is an $(m \mid n)$-hook partition. -/
@[grind =]
theorem isHookPartition_transpose_iff {m n : ℕ} {μ : YoungDiagram} :
    μ.transpose.IsHookPartition n m ↔ μ.IsHookPartition m n := by
  rw [isHookPartition_iff, rowLen_transpose, isHookPartition_iff_colLen_le]

/-- Bridge between `YoungDiagram.IsHookPartition` and `PaperLib.SchurSuperalgebra.IsHookWeight`:
a Young diagram $\mu$ is an $(m \mid n)$-hook partition if and only if its row-length sequence
`μ.rowLen` is an $(m \mid n)$-hook weight. -/
theorem isHookPartition_iff_isHookWeight {m n : ℕ} {μ : YoungDiagram} :
    μ.IsHookPartition m n ↔ PaperLib.SchurSuperalgebra.IsHookWeight m n μ.rowLen := by
  rw [PaperLib.SchurSuperalgebra.isHookWeight_iff, PaperLib.SchurSuperalgebra.isPartitionSeq_iff]
  refine ⟨fun h ↦ ⟨⟨μ.rowLen_anti, μ.colLen 0, fun i hi ↦ ?_⟩, h⟩, fun h ↦ h.2⟩
  by_contra hne
  exact absurd (μ.mem_iff_lt_colLen.mp (μ.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)))
    (not_lt_of_ge hi)

/-- Four-way equivalence for $(m \mid n)$-hook Young diagrams: $\mu$ is an $(m \mid n)$-hook
partition, $(m, n) \notin \mu$, column $n$ of $\mu$ has length at most $m$, and `μ.rowLen`
satisfies `PaperLib.SchurSuperalgebra.IsHookWeight m n`. -/
theorem isHookPartition_tfae (μ : YoungDiagram) (m n : ℕ) :
    [μ.IsHookPartition m n, (m, n) ∉ μ, μ.colLen n ≤ m,
      PaperLib.SchurSuperalgebra.IsHookWeight m n μ.rowLen].TFAE := by
  tfae_have 1 ↔ 2 := μ.isHookPartition_iff_notMem
  tfae_have 1 ↔ 3 := μ.isHookPartition_iff_colLen_le
  tfae_have 1 ↔ 4 := μ.isHookPartition_iff_isHookWeight
  tfae_finish

/-- The empty Young diagram $\bot$ is an $(m \mid n)$-hook partition for every
$m, n \in \mathbb{N}$. -/
theorem isHookPartition_bot (m n : ℕ) : (⊥ : YoungDiagram).IsHookPartition m n := by
  rw [isHookPartition_iff_notMem]
  exact notMem_bot _

/-- Subdiagrams of an $(m \mid n)$-hook partition are $(m \mid n)$-hook partitions. -/
theorem IsHookPartition.mono_diagram {m n : ℕ} {μ ν : YoungDiagram} (hμν : μ ≤ ν)
    (hν : ν.IsHookPartition m n) : μ.IsHookPartition m n :=
  isHookPartition_iff_notMem.mpr fun h ↦ isHookPartition_iff_notMem.mp hν (hμν h)

/-- Monotonicity of `YoungDiagram.IsHookPartition` in the grading parameters $(m, n)$. -/
theorem IsHookPartition.mono {m₁ m₂ n₁ n₂ : ℕ} {μ : YoungDiagram} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂)
    (h : μ.IsHookPartition m₁ n₁) : μ.IsHookPartition m₂ n₂ :=
  (μ.rowLen_anti m₁ m₂ hm).trans (h.trans hn)

/-- In an $(m \mid n)$-hook partition $\mu$, every cell $(i, j) \in \mu$ with $m \le i$ satisfies
$j < n$. -/
theorem col_lt_of_isHookPartition_of_le_row {m n i j : ℕ} {μ : YoungDiagram}
    (hμ : μ.IsHookPartition m n) (hc : (i, j) ∈ μ) (hi : m ≤ i) : j < n :=
  lt_of_lt_of_le (mem_iff_lt_rowLen.mp hc) ((μ.rowLen_anti m i hi).trans hμ)

/-- In an $(m \mid n)$-hook partition $\mu$, every cell $(i, j) \in \mu$ with $n \le j$ satisfies
$i < m$. -/
theorem row_lt_of_isHookPartition_of_le_col {m n i j : ℕ} {μ : YoungDiagram}
    (hμ : μ.IsHookPartition m n) (hc : (i, j) ∈ μ) (hj : n ≤ j) : i < m :=
  lt_of_lt_of_le (mem_iff_lt_colLen.mp hc)
    ((μ.colLen_anti n j hj).trans (isHookPartition_iff_colLen_le.mp hμ))

/-- Nontrivial positive witness for `YoungDiagram.IsHookPartition` on `YoungDiagram`
(`YoungDiagram.instNontrivial`). -/
theorem exists_isHookPartition :
    ∃ μ : YoungDiagram, (0, 0) ∈ μ ∧ μ.IsHookPartition 1 0 :=
  ⟨horizontal 1, by simp, by simp⟩

/-- Nontrivial negative witness for `YoungDiagram.IsHookPartition` on `YoungDiagram`
(`YoungDiagram.instNontrivial`). -/
theorem exists_not_isHookPartition :
    ∃ μ : YoungDiagram, ¬ μ.IsHookPartition 0 0 :=
  ⟨horizontal 1, by simp⟩

end YoungDiagram

namespace Nat.Partition

variable {N : ℕ}

/-- An integer partition $\lambda \vdash N$ is an $(m \mid n)$-hook partition if its associated
Young diagram `YoungDiagram.ofPartition λ` is an $(m \mid n)$-hook Young diagram. -/
def IsHookPartition (m n : ℕ) (p : N.Partition) : Prop :=
  (YoungDiagram.ofPartition p).IsHookPartition m n

/-- Defining equivalence for `Nat.Partition.IsHookPartition`. -/
@[simp, grind =]
theorem isHookPartition_iff {m n : ℕ} {p : N.Partition} :
    p.IsHookPartition m n ↔ (YoungDiagram.ofPartition p).IsHookPartition m n :=
  Iff.rfl

/-- Decidability of `Nat.Partition.IsHookPartition`. -/
instance instDecidableIsHookPartition (m n : ℕ) (p : N.Partition) :
    Decidable (p.IsHookPartition m n) :=
  inferInstanceAs (Decidable ((YoungDiagram.ofPartition p).IsHookPartition m n))

/-- Row-length characterization of `Nat.Partition.IsHookPartition`. -/
theorem isHookPartition_iff_rowLen_le {m n : ℕ} {p : N.Partition} :
    p.IsHookPartition m n ↔ (YoungDiagram.ofPartition p).rowLen m ≤ n :=
  Iff.rfl

/-- Cell-exclusion characterization of `Nat.Partition.IsHookPartition`. -/
theorem isHookPartition_iff_notMem {m n : ℕ} {p : N.Partition} :
    p.IsHookPartition m n ↔ (m, n) ∉ YoungDiagram.ofPartition p :=
  YoungDiagram.isHookPartition_iff_notMem

/-- Column-length characterization of `Nat.Partition.IsHookPartition`. -/
theorem isHookPartition_iff_colLen_le {m n : ℕ} {p : N.Partition} :
    p.IsHookPartition m n ↔ (YoungDiagram.ofPartition p).colLen n ≤ m :=
  YoungDiagram.isHookPartition_iff_colLen_le

/-- Conjugate duality for hook partitions: the conjugate partition $\lambda^t \vdash N$ is an
$(n \mid m)$-hook partition if and only if $\lambda \vdash N$ is an $(m \mid n)$-hook partition. -/
@[grind =]
theorem isHookPartition_conjugate_iff {m n : ℕ} {p : N.Partition} :
    p.conjugate.IsHookPartition n m ↔ p.IsHookPartition m n := by
  rw [isHookPartition_iff, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.isHookPartition_transpose_iff, isHookPartition_iff]

/-- A partition constructed from a Young diagram $\mu$ via `YoungDiagram.toPartition` is an
$(m \mid n)$-hook partition if and only if $\mu$ is an $(m \mid n)$-hook Young diagram. -/
@[grind =]
theorem isHookPartition_toPartition_iff {m n : ℕ} (μ : YoungDiagram) (h : μ.card = N) :
    (μ.toPartition h).IsHookPartition m n ↔ μ.IsHookPartition m n := by
  rw [isHookPartition_iff, YoungDiagram.ofPartition_toPartition]

/-- Nontrivial positive witness for `Nat.Partition.IsHookPartition` on `Nat.Partition 2`
(`Nat.Partition.instNontrivialTwo`). -/
theorem exists_isHookPartition :
    ∃ p : (2 : ℕ).Partition, p.IsHookPartition 1 0 :=
  ⟨Nat.Partition.indiscrete 2, by
    rw [isHookPartition_iff_rowLen_le, YoungDiagram.ofPartition_indiscrete_eq_horizontal,
      YoungDiagram.rowLen_horizontal_succ]⟩

/-- Nontrivial negative witness for `Nat.Partition.IsHookPartition` on `Nat.Partition 2`
(`Nat.Partition.instNontrivialTwo`). -/
theorem exists_not_isHookPartition :
    ∃ p : (2 : ℕ).Partition, ¬ p.IsHookPartition 1 0 :=
  ⟨TauCeti.Nat.Partition.ones 2, by
    rw [isHookPartition_iff_rowLen_le, YoungDiagram.ofPartition_ones_eq_vertical,
      YoungDiagram.rowLen_vertical]
    decide⟩

end Nat.Partition

end HookPartitions

section SuperYoungTableaux

/-- An $(m \mid n)$-super-semistandard Young tableau of shape $\mu$ is a filling of the cells of a
Young diagram $\mu$ by natural numbers in $\{0, \dots, m + n - 1\}$ (with even symbols $< m$ and
odd symbols $\ge m$), represented as a function $\mathbb{N} \to \mathbb{N} \to \mathbb{N}$
vanishing outside $\mu$, such that:
- entries in $\mu$ are strictly less than $m + n$;
- entries increase weakly from left to right along each row and from top to bottom down each column;
- odd entries ($\ge m$) increase strictly from left to right along each row;
- even entries ($< m$) increase strictly from top to bottom down each column. -/
structure SuperYoungTableau (m n : ℕ) (μ : YoungDiagram) where
  /-- `entry i j` is the value of the $(i, j)$ entry of the super-tableau. -/
  entry : ℕ → ℕ → ℕ
  /-- Every entry inside $\mu$ belongs to the $(m \mid n)$-super-alphabet
  $\{0, \dots, m + n - 1\}$. -/
  entry_lt' : ∀ {i j : ℕ}, (i, j) ∈ μ → entry i j < m + n
  /-- Entries in each row are weakly increasing from left to right. -/
  row_weak' : ∀ {i j₁ j₂ : ℕ}, j₁ < j₂ → (i, j₂) ∈ μ → entry i j₁ ≤ entry i j₂
  /-- Entries in each column are weakly increasing from top to bottom. -/
  col_weak' : ∀ {i₁ i₂ j : ℕ}, i₁ < i₂ → (i₂, j) ∈ μ → entry i₁ j ≤ entry i₂ j
  /-- Odd entries ($\ge m$) in each row are strictly increasing from left to right. -/
  row_strict_odd' : ∀ {i j₁ j₂ : ℕ},
    j₁ < j₂ → (i, j₂) ∈ μ → m ≤ entry i j₁ → entry i j₁ < entry i j₂
  /-- Even entries ($< m$) in each column are strictly increasing from top to bottom. -/
  col_strict_even' : ∀ {i₁ i₂ j : ℕ},
    i₁ < i₂ → (i₂, j) ∈ μ → entry i₂ j < m → entry i₁ j < entry i₂ j
  /-- `entry` is required to be zero for all pairs $(i, j) \notin \mu$. -/
  zeros' : ∀ {i j : ℕ}, (i, j) ∉ μ → entry i j = 0

namespace SuperYoungTableau

variable {m n : ℕ} {μ : YoungDiagram}

/-- `FunLike` instance coercing a `SuperYoungTableau m n μ` to its entry function
$\mathbb{N} \to \mathbb{N} \to \mathbb{N}$. -/
@[macro_inline]
instance instFunLike : FunLike (SuperYoungTableau m n μ) ℕ (ℕ → ℕ) where
  coe := SuperYoungTableau.entry
  coe_injective T T' h := by
    cases T
    cases T'
    congr

/-- Coercing `T` to a function agrees with `SuperYoungTableau.entry`. -/
@[simp, grind =]
theorem to_fun_eq_coe (T : SuperYoungTableau m n μ) :
    T.entry = (T : ℕ → ℕ → ℕ) :=
  rfl

/-- Evaluating a constructed `SuperYoungTableau` at $(i, j)$ returns `entry i j`. -/
@[simp, grind =]
theorem mk_apply (entry : ℕ → ℕ → ℕ)
    (h₁ : ∀ {i j : ℕ}, (i, j) ∈ μ → entry i j < m + n)
    (h₂ : ∀ {i j₁ j₂ : ℕ}, j₁ < j₂ → (i, j₂) ∈ μ → entry i j₁ ≤ entry i j₂)
    (h₃ : ∀ {i₁ i₂ j : ℕ}, i₁ < i₂ → (i₂, j) ∈ μ → entry i₁ j ≤ entry i₂ j)
    (h₄ : ∀ {i j₁ j₂ : ℕ}, j₁ < j₂ → (i, j₂) ∈ μ → m ≤ entry i j₁ → entry i j₁ < entry i j₂)
    (h₅ : ∀ {i₁ i₂ j : ℕ}, i₁ < i₂ → (i₂, j) ∈ μ → entry i₂ j < m → entry i₁ j < entry i₂ j)
    (h₆ : ∀ {i j : ℕ}, (i, j) ∉ μ → entry i j = 0) (i j : ℕ) :
    (⟨entry, h₁, h₂, h₃, h₄, h₅, h₆⟩ : SuperYoungTableau m n μ) i j = entry i j :=
  rfl

/-- Two $(m \mid n)$-super-semistandard Young tableaux of shape $\mu$ are equal if and only if all
of their entries agree. -/
@[ext]
theorem ext {T T' : SuperYoungTableau m n μ} (h : ∀ i j, T i j = T' i j) :
    T = T' :=
  DFunLike.ext T T' fun _ ↦ by
    funext
    apply h

/-- Copy of a `SuperYoungTableau m n μ` with a new `entry` equal to the old one. -/
protected def copy (T : SuperYoungTableau m n μ) (entry' : ℕ → ℕ → ℕ)
    (h : entry' = T) : SuperYoungTableau m n μ where
  entry := entry'
  entry_lt' := h.symm ▸ T.entry_lt'
  row_weak' := h.symm ▸ T.row_weak'
  col_weak' := h.symm ▸ T.col_weak'
  row_strict_odd' := h.symm ▸ T.row_strict_odd'
  col_strict_even' := h.symm ▸ T.col_strict_even'
  zeros' := h.symm ▸ T.zeros'

/-- Coercing `SuperYoungTableau.copy` to a function yields the replacement function `entry'`. -/
@[simp]
theorem coe_copy (T : SuperYoungTableau m n μ) (entry' : ℕ → ℕ → ℕ) (h : entry' = T) :
    ⇑(T.copy entry' h) = entry' :=
  rfl

/-- `SuperYoungTableau.copy` returns a tableau equal to the original tableau. -/
theorem copy_eq (T : SuperYoungTableau m n μ) (entry' : ℕ → ℕ → ℕ) (h : entry' = T) :
    T.copy entry' h = T :=
  DFunLike.ext' h

/-- Every cell $(i, j) \in \mu$ of $T \in \mathrm{SSYT}_{(m \mid n)}(\mu)$ has entry
$T(i, j) < m + n$. -/
theorem entry_lt (T : SuperYoungTableau m n μ) {i j : ℕ} (hcell : (i, j) ∈ μ) :
    T i j < m + n :=
  T.entry_lt' hcell

/-- Entries of $T$ increase weakly from left to right along each row. -/
theorem row_weak (T : SuperYoungTableau m n μ) {i j₁ j₂ : ℕ} (hj : j₁ < j₂)
    (hcell : (i, j₂) ∈ μ) : T i j₁ ≤ T i j₂ :=
  T.row_weak' hj hcell

/-- Entries of $T$ increase weakly from top to bottom down each column. -/
theorem col_weak (T : SuperYoungTableau m n μ) {i₁ i₂ j : ℕ} (hi : i₁ < i₂)
    (hcell : (i₂, j) ∈ μ) : T i₁ j ≤ T i₂ j :=
  T.col_weak' hi hcell

/-- Odd entries ($\ge m$) of $T$ increase strictly from left to right along each row. -/
theorem row_strict_odd (T : SuperYoungTableau m n μ) {i j₁ j₂ : ℕ} (hj : j₁ < j₂)
    (hcell : (i, j₂) ∈ μ) (hodd : m ≤ T i j₁) : T i j₁ < T i j₂ :=
  T.row_strict_odd' hj hcell hodd

/-- Even entries ($< m$) of $T$ increase strictly from top to bottom down each column. -/
theorem col_strict_even (T : SuperYoungTableau m n μ) {i₁ i₂ j : ℕ} (hi : i₁ < i₂)
    (hcell : (i₂, j) ∈ μ) (heven : T i₂ j < m) : T i₁ j < T i₂ j :=
  T.col_strict_even' hi hcell heven

/-- Entries of $T$ vanish outside $\mu$. -/
@[simp]
theorem zeros (T : SuperYoungTableau m n μ) {i j : ℕ} (not_cell : (i, j) ∉ μ) :
    T i j = 0 :=
  T.zeros' not_cell

/-- Two $(m \mid n)$-super-semistandard Young tableaux of shape $\mu$ are equal if and only if
their entries agree on every cell $(i, j) \in \mu$. -/
theorem ext_iff_cells {T T' : SuperYoungTableau m n μ} :
    T = T' ↔ ∀ c : μ.cells, T c.val.1 c.val.2 = T' c.val.1 c.val.2 := by
  constructor
  · rintro rfl _
    rfl
  · intro h
    ext i j
    by_cases hij : (i, j) ∈ μ
    · exact h ⟨(i, j), hij⟩
    · rw [T.zeros hij, T'.zeros hij]

/-- Decidable equality on `SuperYoungTableau m n μ` via cellwise comparison on `μ.cells`. -/
@[instance_reducible]
def instDecidableEq (m n : ℕ) (μ : YoungDiagram) : DecidableEq (SuperYoungTableau m n μ) :=
  fun T T' ↦ decidable_of_iff (∀ c : μ.cells, T c.val.1 c.val.2 =
      T' c.val.1 c.val.2) ext_iff_cells.symm

attribute [instance] instDecidableEq

/-- The restricted cell filling $\mu.\mathrm{cells} \to \mathrm{Fin}\,(m + n)$ associated to an
$(m \mid n)$-super-semistandard Young tableau $T$. -/
def cellFilling (T : SuperYoungTableau m n μ) (c : μ.cells) : Fin (m + n) :=
  ⟨T c.val.1 c.val.2, T.entry_lt c.property⟩

/-- Definitional unfolding of `SuperYoungTableau.cellFilling`. -/
theorem cellFilling_def (T : SuperYoungTableau m n μ) (c : μ.cells) :
    T.cellFilling c = ⟨T c.val.1 c.val.2, T.entry_lt c.property⟩ :=
  rfl

/-- Evaluating `SuperYoungTableau.cellFilling` as a natural number returns `T c.1.1 c.1.2`. -/
@[simp, grind =]
theorem cellFilling_apply (T : SuperYoungTableau m n μ) (c : μ.cells) :
    (T.cellFilling c : ℕ) = T c.val.1 c.val.2 :=
  rfl

/-- A cell filling $f : \mu.\mathrm{cells} \to \mathrm{Fin}\,(m + n)$ is an
$(m \mid n)$-super-semistandard cell filling if it is weakly increasing along rows and columns,
strictly increasing along rows on odd entries ($\ge m$), and strictly increasing down columns on
even entries ($< m$). -/
def IsSuperCellFilling (m n : ℕ) (μ : YoungDiagram) (f : μ.cells → Fin (m + n)) : Prop :=
  (∀ c₁ c₂ : μ.cells, c₁.val.1 = c₂.val.1 → c₁.val.2 < c₂.val.2 → f c₁ ≤ f c₂) ∧
    (∀ c₁ c₂ : μ.cells, c₁.val.2 = c₂.val.2 → c₁.val.1 < c₂.val.1 → f c₁ ≤ f c₂) ∧
    (∀ c₁ c₂ : μ.cells, c₁.val.1 = c₂.val.1 → c₁.val.2 < c₂.val.2 → m ≤ (f c₁ : ℕ) → f c₁ < f c₂) ∧
    (∀ c₁ c₂ : μ.cells, c₁.val.2 = c₂.val.2 → c₁.val.1 < c₂.val.1 → (f c₂ : ℕ) < m → f c₁ < f c₂)

/-- Defining equivalence for `SuperYoungTableau.IsSuperCellFilling`. -/
@[simp, grind =]
theorem isSuperCellFilling_iff {f : μ.cells → Fin (m + n)} :
    IsSuperCellFilling m n μ f ↔
      (∀ c₁ c₂ : μ.cells, c₁.val.1 = c₂.val.1 → c₁.val.2 < c₂.val.2 → f c₁ ≤ f c₂) ∧
        (∀ c₁ c₂ : μ.cells, c₁.val.2 = c₂.val.2 → c₁.val.1 < c₂.val.1 → f c₁ ≤ f c₂) ∧
        (∀ c₁ c₂ : μ.cells, c₁.val.1 = c₂.val.1 → c₁.val.2 < c₂.val.2 → m ≤ (f c₁ : ℕ) →
            f c₁ < f c₂) ∧
        (∀ c₁ c₂ : μ.cells, c₁.val.2 = c₂.val.2 → c₁.val.1 < c₂.val.1 → (f c₂ : ℕ) < m →
            f c₁ < f c₂) :=
  Iff.rfl

/-- Decidability of `SuperYoungTableau.IsSuperCellFilling`. -/
instance instDecidablePredIsSuperCellFilling (m n : ℕ) (μ : YoungDiagram) :
    DecidablePred (IsSuperCellFilling m n μ) := fun f ↦
  inferInstanceAs (Decidable
    ((∀ c₁ c₂ : μ.cells, c₁.val.1 = c₂.val.1 → c₁.val.2 < c₂.val.2 → f c₁ ≤ f c₂) ∧
      (∀ c₁ c₂ : μ.cells, c₁.val.2 = c₂.val.2 → c₁.val.1 < c₂.val.1 → f c₁ ≤ f c₂) ∧
      (∀ c₁ c₂ : μ.cells, c₁.val.1 = c₂.val.1 → c₁.val.2 < c₂.val.2 → m ≤ (f c₁ : ℕ) →
          f c₁ < f c₂) ∧
      (∀ c₁ c₂ : μ.cells, c₁.val.2 = c₂.val.2 → c₁.val.1 < c₂.val.1 → (f c₂ : ℕ) < m →
          f c₁ < f c₂)))

/-- For every $T \in \mathrm{SSYT}_{(m \mid n)}(\mu)$, its restricted cell filling
`T.cellFilling` satisfies `SuperYoungTableau.IsSuperCellFilling`. -/
theorem isSuperCellFilling_cellFilling (T : SuperYoungTableau m n μ) :
    IsSuperCellFilling m n μ T.cellFilling := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨i₁, j₁⟩, hc₁⟩ ⟨⟨i₂, j₂⟩, hc₂⟩ rfl hj
    exact Fin.le_iff_val_le_val.mpr (T.row_weak hj hc₂)
  · rintro ⟨⟨i₁, j₁⟩, hc₁⟩ ⟨⟨i₂, j₂⟩, hc₂⟩ rfl hi
    exact Fin.le_iff_val_le_val.mpr (T.col_weak hi hc₂)
  · rintro ⟨⟨i₁, j₁⟩, hc₁⟩ ⟨⟨i₂, j₂⟩, hc₂⟩ rfl hj hodd
    exact Fin.lt_def.mpr (T.row_strict_odd hj hc₂ hodd)
  · rintro ⟨⟨i₁, j₁⟩, hc₁⟩ ⟨⟨i₂, j₂⟩, hc₂⟩ rfl hi heven
    exact Fin.lt_def.mpr (T.col_strict_even hi hc₂ heven)

/-- Canonical equivalence between `SuperYoungTableau m n μ` and the subtype of cell fillings
$\mu.\mathrm{cells} \to \mathrm{Fin}\,(m + n)$ satisfying `SuperYoungTableau.IsSuperCellFilling`. -/
def cellFillingEquiv (m n : ℕ) (μ : YoungDiagram) :
    SuperYoungTableau m n μ ≃ {f : μ.cells → Fin (m + n) // IsSuperCellFilling m n μ f} where
  toFun T := ⟨T.cellFilling, T.isSuperCellFilling_cellFilling⟩
  invFun f :=
    { entry := fun i j ↦ if h : (i, j) ∈ μ then (f.val ⟨(i, j), h⟩ : ℕ) else 0
      entry_lt' := fun {i j} hcell ↦ by
        rw [dite_eq_left hcell]
        exact (f.val ⟨(i, j), hcell⟩).isLt
      row_weak' := fun {i j₁ j₂} hj hcell ↦ by
        have hcell₁ : (i, j₁) ∈ μ := μ.up_left_mem le_rfl hj.le hcell
        rw [dite_eq_left hcell₁, dite_eq_left hcell]
        exact Fin.le_iff_val_le_val.mp (f.property.1 ⟨(i, j₁), hcell₁⟩ ⟨(i, j₂), hcell⟩ rfl hj)
      col_weak' := fun {i₁ i₂ j} hi hcell ↦ by
        have hcell₁ : (i₁, j) ∈ μ := μ.up_left_mem hi.le le_rfl hcell
        rw [dite_eq_left hcell₁, dite_eq_left hcell]
        exact Fin.le_iff_val_le_val.mp (f.property.2.1 ⟨(i₁, j), hcell₁⟩ ⟨(i₂, j), hcell⟩ rfl hi)
      row_strict_odd' := fun {i j₁ j₂} hj hcell hodd ↦ by
        have hcell₁ : (i, j₁) ∈ μ := μ.up_left_mem le_rfl hj.le hcell
        rw [dite_eq_left hcell₁] at hodd ⊢
        rw [dite_eq_left hcell]
        exact Fin.lt_def.mp (f.property.2.2.1 ⟨(i, j₁), hcell₁⟩ ⟨(i, j₂), hcell⟩ rfl hj hodd)
      col_strict_even' := fun {i₁ i₂ j} hi hcell heven ↦ by
        have hcell₁ : (i₁, j) ∈ μ := μ.up_left_mem hi.le le_rfl hcell
        rw [dite_eq_left hcell] at heven ⊢
        rw [dite_eq_left hcell₁]
        exact Fin.lt_def.mp (f.property.2.2.2 ⟨(i₁, j), hcell₁⟩ ⟨(i₂, j), hcell⟩ rfl hi heven)
      zeros' := fun not_cell ↦ dite_eq_right not_cell }
  left_inv T := by
    ext i j
    rw [mk_apply]
    by_cases hij : (i, j) ∈ μ
    · exact dite_eq_left hij
    · rw [dite_eq_right hij, T.zeros hij]
  right_inv f := by
    apply Subtype.ext
    funext ⟨⟨i, j⟩, hij⟩
    apply Fin.ext
    change (if h : (i, j) ∈ μ then (f.val ⟨(i, j), h⟩ : ℕ) else 0) = (f.val ⟨(i, j), hij⟩ : ℕ)
    exact dite_eq_left hij

/-- Forward evaluation of `SuperYoungTableau.cellFillingEquiv`. -/
@[simp, grind =]
theorem cellFillingEquiv_apply (T : SuperYoungTableau m n μ) :
    cellFillingEquiv m n μ T = ⟨T.cellFilling, T.isSuperCellFilling_cellFilling⟩ :=
  rfl

/-- Inverse evaluation of `SuperYoungTableau.cellFillingEquiv` inside $\mu$. -/
@[simp, grind =]
theorem cellFillingEquiv_symm_apply_of_mem
    (f : {f : μ.cells → Fin (m + n) // IsSuperCellFilling m n μ f}) {i j : ℕ} (h : (i, j) ∈ μ) :
    (cellFillingEquiv m n μ).symm f i j = (f.val ⟨(i, j), h⟩ : ℕ) :=
  dite_eq_left h

/-- Inverse evaluation of `SuperYoungTableau.cellFillingEquiv` outside $\mu$. -/
@[grind =]
theorem cellFillingEquiv_symm_apply_of_notMem
    (f : {f : μ.cells → Fin (m + n) // IsSuperCellFilling m n μ f}) {i j : ℕ} (h : (i, j) ∉ μ) :
    (cellFillingEquiv m n μ).symm f i j = 0 :=
  dite_eq_right h

/-- Finite type instance on `SuperYoungTableau m n μ` via `SuperYoungTableau.cellFillingEquiv`. -/
instance instFintype (m n : ℕ) (μ : YoungDiagram) : Fintype (SuperYoungTableau m n μ) :=
  Fintype.ofEquiv _ (cellFillingEquiv m n μ).symm

/-- Reflexive-transitive row weak monotonicity for $j_1 \le j_2$. -/
theorem row_weak_of_le (T : SuperYoungTableau m n μ) {i j₁ j₂ : ℕ}
    (hj : j₁ ≤ j₂) (hcell : (i, j₂) ∈ μ) : T i j₁ ≤ T i j₂ := by
  rcases eq_or_lt_of_le hj with rfl | h
  · rfl
  · exact T.row_weak h hcell

/-- Reflexive-transitive column weak monotonicity for $i_1 \le i_2$. -/
theorem col_weak_of_le (T : SuperYoungTableau m n μ) {i₁ i₂ j : ℕ}
    (hi : i₁ ≤ i₂) (hcell : (i₂, j) ∈ μ) : T i₁ j ≤ T i₂ j := by
  rcases eq_or_lt_of_le hi with rfl | h
  · rfl
  · exact T.col_weak h hcell

/-- Entries of a super-semistandard Young tableau increase weakly to the right and downwards. -/
theorem entry_le_of_le (T : SuperYoungTableau m n μ) {i₁ i₂ j₁ j₂ : ℕ}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) (hcell : (i₂, j₂) ∈ μ) : T i₁ j₁ ≤ T i₂ j₂ :=
  (T.row_weak_of_le hj (μ.up_left_mem hi le_rfl hcell)).trans (T.col_weak_of_le hi hcell)

/-- **Column induction bound on even entries**: if $(i, j) \in \mu$ and $T(i, j) < m$, then
$i \le T(i, j)$. -/
theorem row_le_entry_of_lt (T : SuperYoungTableau m n μ) {i j : ℕ}
    (hcell : (i, j) ∈ μ) (heven : T i j < m) : i ≤ T i j := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hcell_up : (i, j) ∈ μ := μ.up_left_mem (Nat.le_succ i) le_rfl hcell
    have hlt : T i j < T (i + 1) j := T.col_strict_even (Nat.lt_succ_self i) hcell heven
    exact Nat.succ_le_of_lt ((ih hcell_up (hlt.trans heven)).trans_lt hlt)

/-- **Row $m$ parity lower bound**: for every cell $(m, j) \in \mu$ in row $m$, the entry $T(m, j)$
is odd ($m \le T(m, j)$). -/
theorem le_entry_row (T : SuperYoungTableau m n μ) {j : ℕ} (hcell : (m, j) ∈ μ) :
    m ≤ T m j := by
  by_contra! hlt
  have hle : m ≤ T m j := T.row_le_entry_of_lt hcell hlt
  omega

/-- **Row $m$ column-shift lower bound**: for every cell $(m, j) \in \mu$ in row $m$,
$m + j \le T(m, j)$. -/
theorem add_col_le_entry_row (T : SuperYoungTableau m n μ) {j : ℕ} (hcell : (m, j) ∈ μ) :
    m + j ≤ T m j := by
  induction j with
  | zero =>
    simpa using T.le_entry_row hcell
  | succ j ih =>
    have hcell_left : (m, j) ∈ μ := μ.up_left_mem le_rfl (Nat.le_succ j) hcell
    have hih : m + j ≤ T m j := ih hcell_left
    have hodd : m ≤ T m j := (Nat.le_add_right m j).trans hih
    have hlt : T m j < T m (j + 1) := T.row_strict_odd (Nat.lt_succ_self j) hcell hodd
    omega

/-- Any Young diagram $\mu$ admitting a `SuperYoungTableau m n μ` is an $(m \mid n)$-hook
partition ($\mu_m \le n$). -/
theorem isHookPartition (T : SuperYoungTableau m n μ) : μ.IsHookPartition m n := by
  rw [YoungDiagram.isHookPartition_iff_notMem]
  intro hmn
  have hge : m + n ≤ T m n := T.add_col_le_entry_row hmn
  have hlt : T m n < m + n := T.entry_lt hmn
  omega

/-- If $\mu$ is not an $(m \mid n)$-hook partition (i.e., $(m, n) \in \mu$), then
`SuperYoungTableau m n μ` is empty. -/
theorem isEmpty_of_not_isHookPartition (h : ¬ μ.IsHookPartition m n) :
    IsEmpty (SuperYoungTableau m n μ) :=
  ⟨fun T ↦ h T.isHookPartition⟩

/-- The **canonical Berele–Regev super-tableau** of an $(m \mid n)$-hook Young diagram $\mu$,
filling each cell $(i, j) \in \mu$ with the even letter $i$ when $i < m$, with the odd letter
$m + j$ when $m \le i$, and with $0$ outside $\mu$. -/
def canonical (m n : ℕ) (μ : YoungDiagram) (hμ : μ.IsHookPartition m n) :
    SuperYoungTableau m n μ where
  entry i j := if (i, j) ∈ μ then (if i < m then i else m + j) else 0
  entry_lt' {i j} hcell := by
    rw [ite_eq_left hcell]
    split_ifs with hi
    · omega
    · have hj : j < n := μ.col_lt_of_isHookPartition_of_le_row hμ hcell (not_lt.mp hi)
      omega
  row_weak' {i j₁ j₂} hj hcell := by
    have hcell₁ : (i, j₁) ∈ μ := μ.up_left_mem le_rfl hj.le hcell
    rw [ite_eq_left hcell₁, ite_eq_left hcell]
    split_ifs <;> omega
  col_weak' {i₁ i₂ j} hi hcell := by
    have hcell₁ : (i₁, j) ∈ μ := μ.up_left_mem hi.le le_rfl hcell
    rw [ite_eq_left hcell₁, ite_eq_left hcell]
    split_ifs <;> omega
  row_strict_odd' {i j₁ j₂} hj hcell hodd := by
    have hcell₁ : (i, j₁) ∈ μ := μ.up_left_mem le_rfl hj.le hcell
    rw [ite_eq_left hcell₁] at hodd ⊢
    rw [ite_eq_left hcell]
    split_ifs at hodd ⊢ <;> omega
  col_strict_even' {i₁ i₂ j} hi hcell heven := by
    have hcell₁ : (i₁, j) ∈ μ := μ.up_left_mem hi.le le_rfl hcell
    rw [ite_eq_left hcell] at heven ⊢
    rw [ite_eq_left hcell₁]
    split_ifs at heven ⊢ <;> omega
  zeros' not_cell := ite_eq_right not_cell

/-- Pointwise evaluation of `SuperYoungTableau.canonical`. -/
@[simp, grind =]
theorem canonical_apply (m n : ℕ) (μ : YoungDiagram) (hμ : μ.IsHookPartition m n) (i j : ℕ) :
    canonical m n μ hμ i j = if (i, j) ∈ μ then (if i < m then i else m + j) else 0 :=
  rfl

/-- Evaluation of `SuperYoungTableau.canonical` at a cell $(i, j) \in \mu$ in row $i < m$. -/
@[grind =]
theorem canonical_apply_of_lt {m n : ℕ} {μ : YoungDiagram} (hμ : μ.IsHookPartition m n)
    {i j : ℕ} (hcell : (i, j) ∈ μ) (hi : i < m) :
    canonical m n μ hμ i j = i := by
  simp [canonical_apply, hcell, hi]

/-- Evaluation of `SuperYoungTableau.canonical` at a cell $(i, j) \in \mu$ in row $m \le i$. -/
@[grind =]
theorem canonical_apply_of_le {m n : ℕ} {μ : YoungDiagram} (hμ : μ.IsHookPartition m n)
    {i j : ℕ} (hcell : (i, j) ∈ μ) (hi : m ≤ i) :
    canonical m n μ hμ i j = m + j := by
  have hnot : ¬ i < m := not_lt.mpr hi
  simp [canonical_apply, hcell, hnot]

/-- Evaluation of `SuperYoungTableau.canonical` outside $\mu$. -/
@[grind =]
theorem canonical_apply_of_notMem {m n : ℕ} {μ : YoungDiagram} (hμ : μ.IsHookPartition m n)
    {i j : ℕ} (hcell : (i, j) ∉ μ) :
    canonical m n μ hμ i j = 0 := by
  simp [hcell]

/-- The empty Young diagram $\bot$ always admits the zero $(m \mid n)$-super-semistandard Young
tableau. -/
instance instInhabitedBot (m n : ℕ) : Inhabited (SuperYoungTableau m n ⊥) :=
  ⟨canonical m n ⊥ (YoungDiagram.isHookPartition_bot m n)⟩

/-- **Berele–Regev Hook-Partition Theorem**: a Young diagram $\mu$ admits an
$(m \mid n)$-super-semistandard Young tableau if and only if $\mu$ is an $(m \mid n)$-hook
partition ($\mu_m \le n$). -/
theorem nonempty_iff_isHookPartition (m n : ℕ) (μ : YoungDiagram) :
    Nonempty (SuperYoungTableau m n μ) ↔ μ.IsHookPartition m n :=
  ⟨fun ⟨T⟩ ↦ T.isHookPartition, fun hμ ↦ ⟨canonical m n μ hμ⟩⟩

/-- Enumeration form of the Berele–Regev theorem: the number of $(m \mid n)$-super-semistandard
Young tableaux of shape $\mu$ is positive if and only if $\mu$ is an $(m \mid n)$-hook partition. -/
theorem card_pos_iff_isHookPartition (m n : ℕ) (μ : YoungDiagram) :
    0 < Fintype.card (SuperYoungTableau m n μ) ↔ μ.IsHookPartition m n := by
  rw [Fintype.card_pos_iff, nonempty_iff_isHookPartition]

/-- Vanishing form of the Berele–Regev theorem: the number of $(m \mid n)$-super-semistandard Young
tableaux of shape $\mu$ is zero if and only if $\mu$ is not an $(m \mid n)$-hook partition. -/
theorem card_eq_zero_iff_not_isHookPartition (m n : ℕ) (μ : YoungDiagram) :
    Fintype.card (SuperYoungTableau m n μ) = 0 ↔ ¬ μ.IsHookPartition m n := by
  rw [Fintype.card_eq_zero_iff, ← not_nonempty_iff, nonempty_iff_isHookPartition]

/-- At grading $(1 \mid 1)$, the single-box Young diagram associated to
`Nat.Partition.indiscrete 1` admits at least two distinct super-semistandard Young tableaux
(filling the single box $(0, 0)$ with the even symbol $0$ or the odd symbol $1$). -/
instance instNontrivialOfPartitionIndiscreteOne :
    Nontrivial (SuperYoungTableau 1 1 (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1))) := by
  set μ := YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)
  have hμ_eq : μ = YoungDiagram.horizontal 1 :=
    YoungDiagram.ofPartition_indiscrete_eq_horizontal 1
  have hmem_iff : ∀ {i j : ℕ}, (i, j) ∈ μ ↔ i = 0 ∧ j = 0 := fun {i j} ↦ by
    rw [hμ_eq, YoungDiagram.mem_horizontal]; omega
  have hmem00 : (0, 0) ∈ μ := hmem_iff.mpr ⟨rfl, rfl⟩
  have hμ : μ.IsHookPartition 1 1 := by simp [hμ_eq]
  let T₀ : SuperYoungTableau 1 1 μ := canonical 1 1 μ hμ
  let T₁ : SuperYoungTableau 1 1 μ :=
    { entry := fun i j ↦ if (i, j) ∈ μ then 1 else 0
      entry_lt' := fun hcell ↦ by rw [ite_eq_left hcell]; decide
      row_weak' := fun hj hcell ↦ by have := hmem_iff.mp hcell; omega
      col_weak' := fun hi hcell ↦ by have := hmem_iff.mp hcell; omega
      row_strict_odd' := fun hj hcell ↦ by have := hmem_iff.mp hcell; omega
      col_strict_even' := fun hi hcell ↦ by have := hmem_iff.mp hcell; omega
      zeros' := fun not_cell ↦ ite_eq_right not_cell }
  refine ⟨⟨T₀, T₁, fun h ↦ ?_⟩⟩
  have h00 : T₀ 0 0 = T₁ 0 0 := congr_fun (congr_fun (congr_arg DFunLike.coe h) 0) 0
  have hT₀ : T₀ 0 0 = 0 := canonical_apply_of_lt hμ hmem00 (by decide)
  have hT₁ : T₁ 0 0 = 1 := ite_eq_left hmem00
  omega

/-- Explicit `[Nontrivial]` witness for `SuperYoungTableau`. -/
theorem exists_nontrivial :
    ∃ μ : YoungDiagram, Nontrivial (SuperYoungTableau 1 1 μ) :=
  ⟨YoungDiagram.ofPartition (Nat.Partition.indiscrete 1), inferInstance⟩

end SuperYoungTableau

end SuperYoungTableaux
