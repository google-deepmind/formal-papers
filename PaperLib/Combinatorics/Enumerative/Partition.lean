module

public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.Data.Int.Interval
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Durfee Squares, Cauchy--Durfee Decomposition, and Euler's Pentagonal Recurrence

This module develops the Durfee square decomposition of Young diagrams and integer partitions,
together with the generating-series reciprocity and Euler pentagonal recurrence for the partition
numbers $p(n)$:

- **Durfee squares and the Cauchy--Durfee decomposition (`YoungDiagram`, `Nat.Partition`)**:
  The Durfee square side length `YoungDiagram.durfee` (and `Nat.Partition.durfee`) counts main
  diagonal cells $(i, i) \in \mu$, characterized by `i < μ.durfee ↔ (i, i) ∈ μ`
  (`YoungDiagram.lt_durfee_iff`) and for partitions by
  `d ≤ p.durfee ↔ d ≤ (p.parts.filter (d ≤ ·)).card` (`Nat.Partition.le_durfee_iff`). It is
  invariant under transposition and conjugation (`YoungDiagram.durfee_transpose`,
  `Nat.Partition.durfee_conjugate`) and satisfies `p.durfee ^ 2 ≤ n` (`Nat.Partition.durfee_sq_le`).
  Slicing a Young diagram of Durfee size $d$ into its $d \times d$ leading square, transposed right
  arm `YoungDiagram.durfeeRightArm`, and bottom leg `YoungDiagram.durfeeBottomLeg` yields an
  explicit size-preserving equivalence `YoungDiagram.durfeeDecompEquiv` (inverse to
  `YoungDiagram.ofDurfeeDecomp`) and the Cauchy--Durfee partition identity
  `Nat.Partition.card_partition_eq_sum_durfee`.
- **Partition generating series and Euler's pentagonal recurrence (`Nat.Partition`)**:
  The ordinary partition generating series `Nat.Partition.partitionSeries` specializes
  `Nat.Partition.genFun` at constant weight $1$ (`Nat.Partition.partitionSeries_eq_genFun`), admits
  the Euler infinite product `Nat.Partition.hasProd_partitionSeries`, and is the multiplicative
  inverse of `PowerSeries.pentagonalSeries` in $R\llbracket X \rrbracket$ over every commutative
  ring $R$ (`Nat.Partition.partitionSeries_mul_pentagonalSeries`,
  `Nat.Partition.pentagonalSeries_mul_partitionSeries`). Extracting coefficients yields Euler's
  pentagonal number recurrence (`Nat.Partition.sum_Icc_pentagonal_card_partition`,
  `Nat.Partition.card_partition_eq_sum_pentagonal`,
  `Nat.Partition.card_partition_eq_sum_neg_negOnePow`).

## Main declarations

- `YoungDiagram.durfee`, `YoungDiagram.lt_durfee_iff`, `YoungDiagram.le_durfee_iff_subset`,
  `YoungDiagram.durfee_transpose`, `YoungDiagram.durfee_sq_le_card`,
  `YoungDiagram.durfeeRightArm`, `YoungDiagram.durfeeBottomLeg`, `YoungDiagram.ofDurfeeDecomp`,
  `YoungDiagram.durfeeDecompEquiv`, `YoungDiagram.card_eq_durfee_sq_add`:
  Durfee square side length and bijective arm-leg decomposition of Young diagrams.
- `Nat.Partition.durfee`, `Nat.Partition.le_durfee_iff`, `Nat.Partition.durfee_conjugate`,
  `Nat.Partition.durfee_sq_le`, `Nat.Partition.durfee_eq_zero_iff`,
  `Nat.Partition.card_partition_eq_sum_durfee`:
  Durfee square side length and Cauchy--Durfee counting identity for integer partitions.
- `natAbs_le_of_pentagonal_le`, `Nat.Partition.partitionSeries`,
  `Nat.Partition.partitionSeries_eq_genFun`, `Nat.Partition.hasProd_partitionSeries`,
  `Nat.Partition.partitionSeries_mul_pentagonalSeries`,
  `Nat.Partition.pentagonalSeries_mul_partitionSeries`,
  `Nat.Partition.sum_Icc_pentagonal_card_partition`,
  `Nat.Partition.card_partition_eq_sum_pentagonal`,
  `Nat.Partition.card_partition_eq_sum_neg_negOnePow`:
  partition generating series, pentagonal reciprocity, and Euler's pentagonal recurrence.

## References

* Isaac Konan, *A Bijective Proof of a Generalization of the Non-Negative Crank-Odd Mex
  Identity*, arXiv:2203.04267 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Durfee Squares and the Bijective Cauchy–Durfee Decomposition -/

namespace YoungDiagram

/-- The Durfee square side length `μ.durfee` of a Young diagram `μ`, defined as the number of main
diagonal cells `(i, i)` belonging to `μ`. -/
def durfee (μ : YoungDiagram) : ℕ :=
  #{i ∈ Finset.range μ.card | (i, i) ∈ μ}

/-- Definitional unfolding of `YoungDiagram.durfee`. -/
theorem durfee_def (μ : YoungDiagram) :
    μ.durfee = #{i ∈ Finset.range μ.card | (i, i) ∈ μ} :=
  rfl

private theorem lt_card_of_diag_mem {μ : YoungDiagram} {i : ℕ} (hi : (i, i) ∈ μ) :
    i < μ.card := by
  have hsub : (Finset.range (i + 1)).map
      ⟨fun k ↦ (k, k), fun a b h ↦ (Prod.mk.inj h).1⟩ ⊆ μ.cells := by
    intro c hc
    simp only [Finset.mem_map, Finset.mem_range] at hc
    obtain ⟨k, hk, rfl⟩ := hc
    exact μ.up_left_mem (by omega) (by omega) hi
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_map, Finset.card_range] at hcard
  exact hcard

/-- The set of indices `i` with `(i, i) ∈ μ` is the contiguous initial range
`Finset.range μ.durfee`. -/
theorem filter_diag_eq_range_durfee (μ : YoungDiagram) :
    {i ∈ Finset.range μ.card | (i, i) ∈ μ} = Finset.range μ.durfee := by
  set S := {i ∈ Finset.range μ.card | (i, i) ∈ μ}
  change S = Finset.range #S
  have hdown : ∀ i ∈ S, ∀ k < i, k ∈ S := by
    intro i hi k hki
    simp only [S, Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨hki.trans hi.1, μ.up_left_mem hki.le hki.le hi.2⟩
  by_cases hsub : Finset.range #S ⊆ S
  · exact (Finset.eq_of_subset_of_card_le hsub (by simp)).symm
  · exfalso
    rw [Finset.subset_iff] at hsub
    push Not at hsub
    obtain ⟨k, hk_lt, hk_not⟩ := hsub
    rw [Finset.mem_range] at hk_lt
    have hS_sub : S ⊆ Finset.range k := by
      intro i hi
      rw [Finset.mem_range]
      by_contra! hki
      rcases eq_or_lt_of_le hki with rfl | hlt
      · exact hk_not hi
      · exact hk_not (hdown i hi k hlt)
    have hcard := Finset.card_le_card hS_sub
    rw [Finset.card_range] at hcard
    omega

/-- A main-diagonal cell `(i, i)` lies in `μ` if and only if `i < μ.durfee`. -/
@[simp, grind =]
theorem lt_durfee_iff {μ : YoungDiagram} {i : ℕ} :
    i < μ.durfee ↔ (i, i) ∈ μ := by
  rw [← Finset.mem_range, ← filter_diag_eq_range_durfee, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h ↦ ⟨lt_card_of_diag_mem h, h⟩⟩

/-- A `d × d` leading square `{0, ..., d - 1}²` fits inside `μ` if and only if `d ≤ μ.durfee`. -/
theorem le_durfee_iff_subset {μ : YoungDiagram} {d : ℕ} :
    d ≤ μ.durfee ↔ ∀ i < d, ∀ j < d, (i, j) ∈ μ := by
  constructor
  · intro hd i hi j hj
    have hm : max i j < μ.durfee := (max_lt hi hj).trans_le hd
    exact μ.up_left_mem (le_max_left i j) (le_max_right i j) (lt_durfee_iff.mp hm)
  · intro h
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact Nat.zero_le _
    · have hmem : (d - 1, d - 1) ∈ μ := h (d - 1) (by omega) (d - 1) (by omega)
      have hlt : d - 1 < μ.durfee := lt_durfee_iff.mpr hmem
      omega

/-- The empty Young diagram has Durfee square side length `0`. -/
@[simp]
theorem durfee_bot : (⊥ : YoungDiagram).durfee = 0 := by
  simp [durfee_def]

/-- `YoungDiagram.durfee` is monotone with respect to diagram containment. -/
@[gcongr, mono]
theorem durfee_mono : Monotone YoungDiagram.durfee := by
  intro μ ν h
  rw [le_durfee_iff_subset]
  intro i hi j hj
  exact h (le_durfee_iff_subset.mp le_rfl i hi j hj)

private theorem durfee_transpose_le (μ : YoungDiagram) : μ.transpose.durfee ≤ μ.durfee := by
  rw [le_durfee_iff_subset]
  intro i hi j hj
  exact mem_transpose.mp (le_durfee_iff_subset.mp le_rfl j hj i hi)

/-- Transposing a Young diagram preserves its Durfee square side length. -/
@[simp]
theorem durfee_transpose (μ : YoungDiagram) : μ.transpose.durfee = μ.durfee :=
  le_antisymm (durfee_transpose_le μ) (by simpa using durfee_transpose_le μ.transpose)

/-- The area `μ.durfee ^ 2` of the Durfee square is bounded above by the cell count `μ.card`. -/
theorem durfee_sq_le_card (μ : YoungDiagram) : μ.durfee ^ 2 ≤ μ.card := by
  have hsub : Finset.range μ.durfee ×ˢ Finset.range μ.durfee ⊆ μ.cells := by
    rintro ⟨i, j⟩ hij
    simp only [Finset.mem_product, Finset.mem_range] at hij
    exact le_durfee_iff_subset.mp le_rfl i hij.1 j hij.2
  have hcard := Finset.card_le_card hsub
  simpa [sq] using hcard

/-- A Young diagram has Durfee square side length `0` if and only if it is empty. -/
@[simp]
theorem durfee_eq_zero_iff {μ : YoungDiagram} : μ.durfee = 0 ↔ μ = ⊥ := by
  constructor
  · intro h
    ext ⟨i, j⟩
    simp only [mem_cells, notMem_bot, iff_false]
    intro hij
    have h00 : (0, 0) ∈ μ := μ.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hij
    have hpos : 0 < μ.durfee := lt_durfee_iff.mpr h00
    omega
  · rintro rfl
    exact durfee_bot

private theorem lt_durfee_and_lt_card_of_right {μ : YoungDiagram} {i j : ℕ}
    (h : (i, μ.durfee + j) ∈ μ) : i < μ.durfee ∧ j < μ.card := by
  refine ⟨?_, ?_⟩
  · by_contra! hle
    have hdd : (μ.durfee, μ.durfee) ∈ μ := μ.up_left_mem hle (by omega) h
    exact lt_irrefl μ.durfee (lt_durfee_iff.mpr hdd)
  · have hrow : μ.row i ⊆ μ.cells := Finset.filter_subset _ _
    have hcard : #(μ.row i) ≤ μ.card := Finset.card_le_card hrow
    rw [← μ.rowLen_eq_card] at hcard
    have hj : μ.durfee + j < μ.rowLen i := mem_iff_lt_rowLen.mp h
    omega

private theorem lt_durfee_and_lt_card_of_bottom {μ : YoungDiagram} {i j : ℕ}
    (h : (μ.durfee + i, j) ∈ μ) : j < μ.durfee ∧ i < μ.card := by
  have h' : (j, μ.transpose.durfee + i) ∈ μ.transpose := by
    simpa [durfee_transpose] using h
  simpa [durfee_transpose] using lt_durfee_and_lt_card_of_right h'

/-- The transposed right arm of `μ` outside its Durfee square, with cells `(j, i)` where
`(i, μ.durfee + j) ∈ μ` (transposed so that all row lengths are at most `μ.durfee`). -/
def durfeeRightArm (μ : YoungDiagram) : YoungDiagram where
  cells := (Finset.range μ.card ×ˢ Finset.range μ.durfee).filter
    fun c ↦ (c.2, μ.durfee + c.1) ∈ μ
  isLowerSet := by
    rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ ⟨hj : j₂ ≤ j₁, hi : i₂ ≤ i₁⟩ hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc ⊢
    have hmem : (i₂, μ.durfee + j₂) ∈ μ := μ.up_left_mem hi (by omega) hc.2
    exact ⟨⟨by omega, by omega⟩, hmem⟩

/-- Definitional description of the cells of `YoungDiagram.durfeeRightArm`. -/
theorem durfeeRightArm_def (μ : YoungDiagram) :
    μ.durfeeRightArm.cells =
      (Finset.range μ.card ×ˢ Finset.range μ.durfee).filter
        fun c ↦ (c.2, μ.durfee + c.1) ∈ μ :=
  rfl

/-- Cell membership characterization for the transposed right arm `μ.durfeeRightArm`. -/
@[simp, grind =]
theorem mem_durfeeRightArm {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ μ.durfeeRightArm ↔ (c.2, μ.durfee + c.1) ∈ μ := by
  simp only [← mem_cells, durfeeRightArm_def, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  exact ⟨And.right, fun h ↦
    let ⟨hi, hj⟩ := lt_durfee_and_lt_card_of_right h
    ⟨⟨hj, hi⟩, h⟩⟩

/-- The bottom leg of `μ` below its Durfee square, with cells `(i, j)` where
`(μ.durfee + i, j) ∈ μ` (all row lengths at most `μ.durfee`). -/
def durfeeBottomLeg (μ : YoungDiagram) : YoungDiagram where
  cells := (Finset.range μ.card ×ˢ Finset.range μ.durfee).filter
    fun c ↦ (μ.durfee + c.1, c.2) ∈ μ
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi : i₂ ≤ i₁, hj : j₂ ≤ j₁⟩ hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc ⊢
    have hmem : (μ.durfee + i₂, j₂) ∈ μ := μ.up_left_mem (by omega) hj hc.2
    exact ⟨⟨by omega, by omega⟩, hmem⟩

/-- Definitional description of the cells of `YoungDiagram.durfeeBottomLeg`. -/
theorem durfeeBottomLeg_def (μ : YoungDiagram) :
    μ.durfeeBottomLeg.cells =
      (Finset.range μ.card ×ˢ Finset.range μ.durfee).filter
        fun c ↦ (μ.durfee + c.1, c.2) ∈ μ :=
  rfl

/-- Cell membership characterization for the bottom leg `μ.durfeeBottomLeg`. -/
@[simp, grind =]
theorem mem_durfeeBottomLeg {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ μ.durfeeBottomLeg ↔ (μ.durfee + c.1, c.2) ∈ μ := by
  simp only [← mem_cells, durfeeBottomLeg_def, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  exact ⟨And.right, fun h ↦
    let ⟨hj, hi⟩ := lt_durfee_and_lt_card_of_bottom h
    ⟨⟨hi, hj⟩, h⟩⟩

/-- The transposed right arm of `μ.transpose` equals the bottom leg of `μ`. -/
@[simp]
theorem durfeeRightArm_transpose (μ : YoungDiagram) :
    μ.transpose.durfeeRightArm = μ.durfeeBottomLeg := by
  ext ⟨i, j⟩
  simp

/-- The bottom leg of `μ.transpose` equals the transposed right arm of `μ`. -/
@[simp]
theorem durfeeBottomLeg_transpose (μ : YoungDiagram) :
    μ.transpose.durfeeBottomLeg = μ.durfeeRightArm := by
  ext ⟨i, j⟩
  simp

/-- Every row of `μ.durfeeRightArm` has length at most `μ.durfee`. -/
theorem durfeeRightArm_rowLen_le (μ : YoungDiagram) (k : ℕ) :
    μ.durfeeRightArm.rowLen k ≤ μ.durfee := by
  by_contra! hlt
  have hmem : (k, μ.durfee) ∈ μ.durfeeRightArm :=
    mem_iff_lt_rowLen.mpr hlt
  rw [mem_durfeeRightArm] at hmem
  have hdd : (μ.durfee, μ.durfee) ∈ μ := μ.up_left_mem le_rfl (by omega) hmem
  exact lt_irrefl μ.durfee (lt_durfee_iff.mpr hdd)

/-- The top row of `μ.durfeeRightArm` has length at most `μ.durfee`. -/
theorem durfeeRightArm_rowLen_zero_le (μ : YoungDiagram) :
    μ.durfeeRightArm.rowLen 0 ≤ μ.durfee :=
  μ.durfeeRightArm_rowLen_le 0

/-- Every row of `μ.durfeeBottomLeg` has length at most `μ.durfee`. -/
theorem durfeeBottomLeg_rowLen_le (μ : YoungDiagram) (k : ℕ) :
    μ.durfeeBottomLeg.rowLen k ≤ μ.durfee := by
  rw [← durfeeRightArm_transpose]
  simpa using μ.transpose.durfeeRightArm_rowLen_le k

/-- The top row of `μ.durfeeBottomLeg` has length at most `μ.durfee`. -/
theorem durfeeBottomLeg_rowLen_zero_le (μ : YoungDiagram) :
    μ.durfeeBottomLeg.rowLen 0 ≤ μ.durfee :=
  μ.durfeeBottomLeg_rowLen_le 0

private theorem snd_lt_of_rowLen_zero_le {α : YoungDiagram} {d : ℕ}
    (hα : α.rowLen 0 ≤ d) {c : ℕ × ℕ} (hc : c ∈ α) : c.2 < d :=
  (mem_iff_lt_rowLen.mp hc).trans_le ((α.rowLen_anti 0 c.1 (Nat.zero_le _)).trans hα)

/-- Reconstructs a Young diagram of Durfee size `d` by gluing a `d × d` square, a transposed right
arm `α` with `α.rowLen 0 ≤ d`, and a bottom leg `β` with `β.rowLen 0 ≤ d`. -/
def ofDurfeeDecomp (d : ℕ) (α β : YoungDiagram)
    (hα : α.rowLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d) : YoungDiagram where
  cells :=
    Finset.range d ×ˢ Finset.range d ∪
      α.cells.map ⟨fun c ↦ (c.2, d + c.1), fun a b h ↦ by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (Nat.add_left_cancel h2) h1⟩ ∪
      β.cells.map ⟨fun c ↦ (d + c.1, c.2), fun a b h ↦ by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (Nat.add_left_cancel h1) h2⟩
  isLowerSet := by
    rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ ⟨hr : r₂ ≤ r₁, hc : c₂ ≤ c₁⟩ hmem
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_product, Finset.mem_range,
      Finset.mem_map, mem_cells] at hmem ⊢
    rcases hmem with ((⟨hr₁, hc₁⟩ | ⟨⟨j, i⟩, hji, hrc⟩) | ⟨⟨i, j⟩, hij, hrc⟩)
    · left; left; exact ⟨by omega, by omega⟩
    · change (i, d + j) = (r₁, c₁) at hrc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrc
      have hi : i < d := snd_lt_of_rowLen_zero_le hα hji
      rcases lt_or_ge c₂ d with hc₂ | hc₂
      · left; left; exact ⟨by omega, hc₂⟩
      · left; right
        refine ⟨(c₂ - d, r₂), α.up_left_mem (by omega) hr hji, ?_⟩
        change (r₂, d + (c₂ - d)) = (r₂, c₂)
        exact Prod.ext rfl (by dsimp; omega)
    · change (d + i, j) = (r₁, c₁) at hrc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrc
      have hj : j < d := snd_lt_of_rowLen_zero_le hβ hij
      rcases lt_or_ge r₂ d with hr₂ | hr₂
      · left; left; exact ⟨hr₂, by omega⟩
      · right
        refine ⟨(r₂ - d, c₂), β.up_left_mem (by omega) hc hij, ?_⟩
        change (d + (r₂ - d), c₂) = (r₂, c₂)
        exact Prod.ext (by dsimp; omega) rfl

/-- Definitional description of the cells of `YoungDiagram.ofDurfeeDecomp`. -/
theorem ofDurfeeDecomp_def (d : ℕ) (α β : YoungDiagram)
    (hα : α.rowLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d) :
    (ofDurfeeDecomp d α β hα hβ).cells =
      Finset.range d ×ˢ Finset.range d ∪
        α.cells.map ⟨fun c ↦ (c.2, d + c.1), fun a b h ↦ by
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact Prod.ext (Nat.add_left_cancel h2) h1⟩ ∪
        β.cells.map ⟨fun c ↦ (d + c.1, c.2), fun a b h ↦ by
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact Prod.ext (Nat.add_left_cancel h1) h2⟩ :=
  rfl

/-- Cell membership characterization for `YoungDiagram.ofDurfeeDecomp`, decomposing into the
leading `d × d` square, right arm `α`, and bottom leg `β`. -/
@[simp, grind =]
theorem mem_ofDurfeeDecomp {d : ℕ} {α β : YoungDiagram}
    {hα : α.rowLen 0 ≤ d} {hβ : β.rowLen 0 ≤ d} {c : ℕ × ℕ} :
    c ∈ ofDurfeeDecomp d α β hα hβ ↔
      (c.1 < d ∧ c.2 < d) ∨ (d ≤ c.2 ∧ (c.2 - d, c.1) ∈ α) ∨ (d ≤ c.1 ∧ (c.1 - d, c.2) ∈ β) := by
  rw [← mem_cells, ofDurfeeDecomp_def]
  simp only [Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_map, mem_cells]
  constructor
  · rintro ((h | ⟨⟨j, i⟩, hji, hrc⟩) | ⟨⟨i, j⟩, hij, hrc⟩)
    · exact Or.inl h
    · change (i, d + j) = c at hrc
      subst hrc
      exact Or.inr (Or.inl ⟨by omega, by simpa using hji⟩)
    · change (d + i, j) = c at hrc
      subst hrc
      exact Or.inr (Or.inr ⟨by omega, by simpa using hij⟩)
  · rintro (h | ⟨hc₂, hα'⟩ | ⟨hc₁, hβ'⟩)
    · exact Or.inl (Or.inl h)
    · refine Or.inl (Or.inr ⟨(c.2 - d, c.1), hα', ?_⟩)
      change (c.1, d + (c.2 - d)) = c
      exact Prod.ext rfl (by dsimp; omega)
    · refine Or.inr ⟨(c.1 - d, c.2), hβ', ?_⟩
      change (d + (c.1 - d), c.2) = c
      exact Prod.ext (by dsimp; omega) rfl

/-- The Durfee square side length of `ofDurfeeDecomp d α β hα hβ` is `d`. -/
@[simp]
theorem durfee_ofDurfeeDecomp (d : ℕ) (α β : YoungDiagram)
    (hα : α.rowLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d) :
    (ofDurfeeDecomp d α β hα hβ).durfee = d := by
  apply le_antisymm
  · rw [← not_lt, lt_durfee_iff, mem_ofDurfeeDecomp]
    rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · exact lt_irrefl d h
    · exact lt_irrefl d (snd_lt_of_rowLen_zero_le hα h)
    · exact lt_irrefl d (snd_lt_of_rowLen_zero_le hβ h)
  · rw [le_durfee_iff_subset]
    intro i hi j hj
    rw [mem_ofDurfeeDecomp]
    exact Or.inl ⟨hi, hj⟩

/-- Extracting the transposed right arm from `ofDurfeeDecomp d α β hα hβ` recovers `α`. -/
@[simp]
theorem durfeeRightArm_ofDurfeeDecomp (d : ℕ) (α β : YoungDiagram)
    (hα : α.rowLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d) :
    (ofDurfeeDecomp d α β hα hβ).durfeeRightArm = α := by
  ext ⟨j, i⟩
  rw [mem_cells, mem_cells, mem_durfeeRightArm, durfee_ofDurfeeDecomp, mem_ofDurfeeDecomp]
  dsimp
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · omega
    · simpa using h
    · exfalso
      have hlt := snd_lt_of_rowLen_zero_le hβ h
      dsimp at hlt
      omega
  · intro h
    exact Or.inr (Or.inl ⟨by omega, by simpa using h⟩)

/-- Extracting the bottom leg from `ofDurfeeDecomp d α β hα hβ` recovers `β`. -/
@[simp]
theorem durfeeBottomLeg_ofDurfeeDecomp (d : ℕ) (α β : YoungDiagram)
    (hα : α.rowLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d) :
    (ofDurfeeDecomp d α β hα hβ).durfeeBottomLeg = β := by
  ext ⟨i, j⟩
  rw [mem_cells, mem_cells, mem_durfeeBottomLeg, durfee_ofDurfeeDecomp, mem_ofDurfeeDecomp]
  dsimp
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · omega
    · exfalso
      have hlt := snd_lt_of_rowLen_zero_le hα h
      dsimp at hlt
      omega
    · simpa using h
  · intro h
    exact Or.inr (Or.inr ⟨by omega, by simpa using h⟩)

/-- Reassembling a Young diagram `μ` from its Durfee size, right arm, and bottom leg recovers
`μ`. -/
@[simp]
theorem ofDurfeeDecomp_durfee (μ : YoungDiagram) :
    ofDurfeeDecomp μ.durfee μ.durfeeRightArm μ.durfeeBottomLeg
      μ.durfeeRightArm_rowLen_zero_le μ.durfeeBottomLeg_rowLen_zero_le = μ := by
  ext ⟨r, c⟩
  rw [mem_cells, mem_cells, mem_ofDurfeeDecomp]
  simp only [mem_durfeeRightArm, mem_durfeeBottomLeg]
  constructor
  · rintro (⟨hr, hc⟩ | ⟨hc, hmem⟩ | ⟨hr, hmem⟩)
    · exact le_durfee_iff_subset.mp le_rfl r hr c hc
    · simpa [Nat.add_sub_of_le hc] using hmem
    · simpa [Nat.add_sub_of_le hr] using hmem
  · intro hrc
    rcases lt_or_ge r μ.durfee with hr | hr
    · rcases lt_or_ge c μ.durfee with hc | hc
      · exact Or.inl ⟨hr, hc⟩
      · exact Or.inr (Or.inl ⟨hc, by simpa [Nat.add_sub_of_le hc] using hrc⟩)
    · rcases lt_or_ge c μ.durfee with hc | hc
      · exact Or.inr (Or.inr ⟨hr, by simpa [Nat.add_sub_of_le hr] using hrc⟩)
      · exfalso
        have hdd : (μ.durfee, μ.durfee) ∈ μ := μ.up_left_mem hr hc hrc
        exact lt_irrefl μ.durfee (lt_durfee_iff.mpr hdd)

/-- The cell count of `ofDurfeeDecomp d α β hα hβ` is `d ^ 2 + α.card + β.card`. -/
@[simp]
theorem card_ofDurfeeDecomp (d : ℕ) (α β : YoungDiagram)
    (hα : α.rowLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d) :
    (ofDurfeeDecomp d α β hα hβ).card = d ^ 2 + α.card + β.card := by
  let embR : ℕ × ℕ ↪ ℕ × ℕ :=
    ⟨fun c ↦ (c.2, d + c.1), fun a b h ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (Nat.add_left_cancel h2) h1⟩
  let embB : ℕ × ℕ ↪ ℕ × ℕ :=
    ⟨fun c ↦ (d + c.1, c.2), fun a b h ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (Nat.add_left_cancel h1) h2⟩
  change #(Finset.range d ×ˢ Finset.range d ∪ α.cells.map embR ∪ β.cells.map embB) =
    d ^ 2 + α.card + β.card
  have hdisj1 : Disjoint (Finset.range d ×ˢ Finset.range d) (α.cells.map embR) := by
    rw [Finset.disjoint_left]
    rintro ⟨r, c⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_range] at h1
    simp only [Finset.mem_map, embR] at h2
    obtain ⟨⟨j, i⟩, _, hrc⟩ := h2
    change (i, d + j) = (r, c) at hrc
    obtain ⟨_, rfl⟩ := Prod.mk.inj hrc
    omega
  have hdisj2 : Disjoint (Finset.range d ×ˢ Finset.range d ∪ α.cells.map embR)
      (β.cells.map embB) := by
    rw [Finset.disjoint_left]
    rintro ⟨r, c⟩ h1 h2
    simp only [Finset.mem_map, embB] at h2
    obtain ⟨⟨i, j⟩, _, hrc⟩ := h2
    change (d + i, j) = (r, c) at hrc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrc
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_map,
      mem_cells, embR] at h1
    rcases h1 with ⟨hr, _⟩ | ⟨⟨j', i'⟩, hji', hrc'⟩
    · omega
    · change (i', d + j') = (d + i, j) at hrc'
      obtain ⟨heq, _⟩ := Prod.mk.inj hrc'
      have hi' : i' < d := snd_lt_of_rowLen_zero_le hα hji'
      omega
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    Finset.card_product, Finset.card_range, Finset.card_map, Finset.card_map, sq]

/-- The cell count of any Young diagram decomposes as the area `μ.durfee ^ 2` of its Durfee square
plus the cell counts of its right arm and bottom leg. -/
theorem card_eq_durfee_sq_add (μ : YoungDiagram) :
    μ.card = μ.durfee ^ 2 + μ.durfeeRightArm.card + μ.durfeeBottomLeg.card := by
  conv_lhs => rw [← ofDurfeeDecomp_durfee μ]
  exact card_ofDurfeeDecomp _ _ _ _ _

/-- Bijective Durfee decomposition: Young diagrams of Durfee square side length `d` correspond
bijectively to pairs `(α, β)` of Young diagrams whose top row lengths are at most `d`. -/
def durfeeDecompEquiv (d : ℕ) :
    {μ : YoungDiagram // μ.durfee = d} ≃
      {α : YoungDiagram // α.rowLen 0 ≤ d} × {β : YoungDiagram // β.rowLen 0 ≤ d} where
  toFun μ :=
    (⟨μ.val.durfeeRightArm, μ.val.durfeeRightArm_rowLen_zero_le.trans_eq μ.property⟩,
     ⟨μ.val.durfeeBottomLeg, μ.val.durfeeBottomLeg_rowLen_zero_le.trans_eq μ.property⟩)
  invFun p :=
    ⟨ofDurfeeDecomp d p.1.val p.2.val p.1.property p.2.property,
     durfee_ofDurfeeDecomp d p.1.val p.2.val p.1.property p.2.property⟩
  left_inv := by
    rintro ⟨μ, rfl⟩
    ext1
    exact ofDurfeeDecomp_durfee μ
  right_inv := by
    rintro ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩
    ext1 <;> ext1
    · exact durfeeRightArm_ofDurfeeDecomp d α β hα hβ
    · exact durfeeBottomLeg_ofDurfeeDecomp d α β hα hβ

/-- Forward evaluation of `YoungDiagram.durfeeDecompEquiv`. -/
@[simp]
theorem durfeeDecompEquiv_apply (d : ℕ) (μ : {μ : YoungDiagram // μ.durfee = d}) :
    durfeeDecompEquiv d μ =
      (⟨μ.val.durfeeRightArm, μ.val.durfeeRightArm_rowLen_zero_le.trans_eq μ.property⟩,
       ⟨μ.val.durfeeBottomLeg, μ.val.durfeeBottomLeg_rowLen_zero_le.trans_eq μ.property⟩) :=
  rfl

/-- Inverse evaluation of `YoungDiagram.durfeeDecompEquiv`. -/
@[simp]
theorem durfeeDecompEquiv_symm_apply (d : ℕ)
    (p : {α : YoungDiagram // α.rowLen 0 ≤ d} × {β : YoungDiagram // β.rowLen 0 ≤ d}) :
    (durfeeDecompEquiv d).symm p =
      ⟨ofDurfeeDecomp d p.1.val p.2.val p.1.property p.2.property,
       durfee_ofDurfeeDecomp d p.1.val p.2.val p.1.property p.2.property⟩ :=
  rfl

end YoungDiagram

namespace Nat.Partition

/-- The Durfee square side length `p.durfee` of a partition `p : n.Partition`, defined as the
Durfee square side length of its Young diagram `YoungDiagram.ofPartition p`. -/
def durfee {n : ℕ} (p : n.Partition) : ℕ :=
  (YoungDiagram.ofPartition p).durfee

/-- Definitional unfolding of `Nat.Partition.durfee`. -/
theorem durfee_def {n : ℕ} (p : n.Partition) :
    p.durfee = (YoungDiagram.ofPartition p).durfee :=
  rfl

/-- The Durfee square side length of `YoungDiagram.ofPartition p` is `p.durfee`. -/
@[simp]
theorem durfee_ofPartition {n : ℕ} (p : n.Partition) :
    (YoungDiagram.ofPartition p).durfee = p.durfee :=
  rfl

/-- Threshold characterization of the Durfee square of a partition: `d ≤ p.durfee` holds if and
only if `p` has at least `d` parts (counted with multiplicity) of size at least `d`. -/
@[simp, grind =]
theorem le_durfee_iff {n d : ℕ} {p : n.Partition} :
    d ≤ p.durfee ↔ d ≤ (p.parts.filter (d ≤ ·)).card := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hd' : d ≤ p.durfee ↔ d - 1 < (YoungDiagram.ofPartition p).durfee := by
      rw [durfee_def]
      omega
    rw [hd', YoungDiagram.lt_durfee_iff, YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.colLen_ofPartition]
    have hflt : p.parts.filter (d - 1 < ·) = p.parts.filter (d ≤ ·) := by
      refine Multiset.filter_congr fun x _ ↦ ?_
      omega
    rw [hflt]
    omega

/-- Conjugate partitions have equal Durfee square side lengths. -/
@[simp]
theorem durfee_conjugate {n : ℕ} (p : n.Partition) :
    p.conjugate.durfee = p.durfee := by
  rw [durfee_def, YoungDiagram.ofPartition_conjugate, YoungDiagram.durfee_transpose, ← durfee_def]

/-- For every partition `p` of `n`, the square of its Durfee side length satisfies
`p.durfee ^ 2 ≤ n`. -/
theorem durfee_sq_le {n : ℕ} (p : n.Partition) : p.durfee ^ 2 ≤ n := by
  simpa using (YoungDiagram.ofPartition p).durfee_sq_le_card

/-- A partition `p : n.Partition` has Durfee square side length `0` if and only if `n = 0`. -/
@[simp]
theorem durfee_eq_zero_iff {n : ℕ} (p : n.Partition) : p.durfee = 0 ↔ n = 0 := by
  rw [durfee_def, YoungDiagram.durfee_eq_zero_iff]
  constructor
  · intro h
    have hc := YoungDiagram.card_ofPartition p
    rw [h] at hc
    exact hc.symm
  · rintro rfl
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
    intro hij
    have hlt := YoungDiagram.lt_card_of_diag_mem
      ((YoungDiagram.ofPartition p).up_left_mem (Nat.zero_le i) (Nat.zero_le j) hij)
    simp at hlt

/-- The all-ones partition `ones n` has Durfee square side length `0` if `n = 0` and `1`
otherwise. -/
@[simp]
theorem durfee_ones (n : ℕ) :
    (TauCeti.Nat.Partition.ones n).durfee = if n = 0 then 0 else 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp only [hn.ne', ↓reduceIte]
    have hne : (TauCeti.Nat.Partition.ones n).durfee ≠ 0 := by
      rw [ne_eq, durfee_eq_zero_iff]
      exact hn.ne'
    have hle : ¬ 1 < (TauCeti.Nat.Partition.ones n).durfee := by
      rw [durfee_def, YoungDiagram.lt_durfee_iff, YoungDiagram.mem_iff_lt_rowLen]
      have h1 := YoungDiagram.rowLen_ofPartition_ones_le_one n 1
      omega
    omega

/-- The single-part partition `indiscrete n` has Durfee square side length `0` if `n = 0` and `1`
otherwise. -/
@[simp]
theorem durfee_indiscrete (n : ℕ) :
    (Nat.Partition.indiscrete n).durfee = if n = 0 then 0 else 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp only [hn.ne', ↓reduceIte]
    have hne : (Nat.Partition.indiscrete n).durfee ≠ 0 := by
      rw [ne_eq, durfee_eq_zero_iff]
      exact hn.ne'
    have hle : ¬ 1 < (Nat.Partition.indiscrete n).durfee := by
      rw [durfee_def, YoungDiagram.lt_durfee_iff, YoungDiagram.mem_iff_lt_colLen]
      have h0 := YoungDiagram.colLen_ofPartition_indiscrete_le_one n
      have h1 := (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).colLen_anti 0 1
        (Nat.zero_le 1)
      omega
    omega

private theorem mem_restricted_le_iff_rowLen_zero_le {m d : ℕ} (p : m.Partition) :
    p ∈ restricted m (· ≤ d) ↔ (YoungDiagram.ofPartition p).rowLen 0 ≤ d := by
  simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hp
    by_contra! hgt
    have hmem : (0, 0) ∈ YoungDiagram.ofPartition p :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have hlen : 0 < (YoungDiagram.ofPartition p).rowLens.length := by
      rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen]
      exact hmem
    have hget : (YoungDiagram.ofPartition p).rowLen 0 ∈
        (YoungDiagram.ofPartition p).rowLens := by
      rw [← YoungDiagram.get_rowLens (h := hlen)]
      exact List.getElem_mem hlen
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.mem_sort] at hget
    exact hgt.not_ge (hp _ hget)
  · intro hle x hx
    have hx' : x ∈ (YoungDiagram.ofPartition p).rowLens := by
      rwa [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.mem_sort]
    rw [YoungDiagram.rowLens, List.mem_map] at hx'
    obtain ⟨i, _, rfl⟩ := hx'
    exact ((YoungDiagram.ofPartition p).rowLen_anti 0 i (Nat.zero_le i)).trans hle

private def durfeeFiberEquiv {n d a b : ℕ} (hab : d ^ 2 + a + b = n) :
    {p : n.Partition // p.durfee = d ∧
      (YoungDiagram.ofPartition p).durfeeRightArm.card = a ∧
      (YoungDiagram.ofPartition p).durfeeBottomLeg.card = b} ≃
    ↥(restricted a (· ≤ d)) × ↥(restricted b (· ≤ d)) where
  toFun := fun ⟨p, hp, ha, hb⟩ ↦
    (⟨(YoungDiagram.ofPartition p).durfeeRightArm.toPartition ha, by
        rw [mem_restricted_le_iff_rowLen_zero_le, YoungDiagram.ofPartition_toPartition]
        exact (YoungDiagram.ofPartition p).durfeeRightArm_rowLen_zero_le.trans_eq hp⟩,
     ⟨(YoungDiagram.ofPartition p).durfeeBottomLeg.toPartition hb, by
        rw [mem_restricted_le_iff_rowLen_zero_le, YoungDiagram.ofPartition_toPartition]
        exact (YoungDiagram.ofPartition p).durfeeBottomLeg_rowLen_zero_le.trans_eq hp⟩)
  invFun := fun ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩ ↦
    let α := YoungDiagram.ofPartition p₁
    let β := YoungDiagram.ofPartition p₂
    have hα : α.rowLen 0 ≤ d := (mem_restricted_le_iff_rowLen_zero_le p₁).mp hp₁
    have hβ : β.rowLen 0 ≤ d := (mem_restricted_le_iff_rowLen_zero_le p₂).mp hp₂
    let μ := YoungDiagram.ofDurfeeDecomp d α β hα hβ
    have hμcard : μ.card = n := by
      rw [YoungDiagram.card_ofDurfeeDecomp, YoungDiagram.card_ofPartition,
        YoungDiagram.card_ofPartition, hab]
    ⟨μ.toPartition hμcard,
     by rw [durfee_def, YoungDiagram.ofPartition_toPartition, YoungDiagram.durfee_ofDurfeeDecomp],
     by rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.durfeeRightArm_ofDurfeeDecomp,
          YoungDiagram.card_ofPartition],
     by rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp,
          YoungDiagram.card_ofPartition]⟩
  left_inv := by
    rintro ⟨p, rfl, rfl, rfl⟩
    ext1
    apply YoungDiagram.ofPartition_injective
    dsimp
    rw [YoungDiagram.ofPartition_toPartition]
    simp only [YoungDiagram.ofPartition_toPartition]
    exact YoungDiagram.ofDurfeeDecomp_durfee (YoungDiagram.ofPartition p)
  right_inv := by
    rintro ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩
    ext1 <;> ext1 <;> apply YoungDiagram.ofPartition_injective
    · dsimp
      rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition,
        YoungDiagram.durfeeRightArm_ofDurfeeDecomp]
    · dsimp
      rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition,
        YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp]

/-- For `d ^ 2 ≤ n`, the number of partitions of `n` of Durfee square side length `d` decomposes
over pairs `(a, b)` summing to `n - d ^ 2` into products of counts of partitions into
parts `≤ d`. -/
theorem card_filter_durfee_eq {n d : ℕ} (hd : d ^ 2 ≤ n) :
    #{p : n.Partition | p.durfee = d} =
      ∑ ab ∈ Finset.antidiagonal (n - d ^ 2),
        #(restricted ab.1 (· ≤ d)) * #(restricted ab.2 (· ≤ d)) := by
  let armLeg (p : n.Partition) : ℕ × ℕ :=
    ((YoungDiagram.ofPartition p).durfeeRightArm.card,
     (YoungDiagram.ofPartition p).durfeeBottomLeg.card)
  have hmaps : ∀ p ∈ ({p : n.Partition | p.durfee = d} : Finset n.Partition),
      armLeg p ∈ Finset.antidiagonal (n - d ^ 2) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_antidiagonal]
    have hc := (YoungDiagram.ofPartition p).card_eq_durfee_sq_add
    rw [YoungDiagram.card_ofPartition, durfee_ofPartition, hp] at hc
    dsimp [armLeg]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
  have hab' : d ^ 2 + a + b = n := by
    rw [Finset.mem_antidiagonal] at hab
    omega
  have hfib : #(
      (({p : n.Partition | p.durfee = d} : Finset n.Partition).filter fun p ↦ armLeg p = (a, b))) =
      Fintype.card {p : n.Partition // p.durfee = d ∧
        (YoungDiagram.ofPartition p).durfeeRightArm.card = a ∧
        (YoungDiagram.ofPartition p).durfeeBottomLeg.card = b} := by
    rw [Fintype.card_subtype]
    congr 1
    ext p
    simp [armLeg, Prod.ext_iff]
  rw [hfib, Fintype.card_congr (durfeeFiberEquiv hab'), Fintype.card_prod,
    Fintype.card_coe, Fintype.card_coe]

/-- **Cauchy–Durfee partition identity**: the partition number `p(n)` equals the sum over all
Durfee sizes `d` (`d ^ 2 ≤ n`) and `a + b = n - d ^ 2` of `p_{≤ d}(a) * p_{≤ d}(b)`. -/
theorem card_partition_eq_sum_durfee (n : ℕ) :
    Fintype.card n.Partition =
      ∑ d ∈ (Finset.range (n + 1)).filter (fun d ↦ d ^ 2 ≤ n),
        ∑ ab ∈ Finset.antidiagonal (n - d ^ 2),
          #(restricted ab.1 (· ≤ d)) * #(restricted ab.2 (· ≤ d)) := by
  rw [← Finset.card_univ]
  have hmaps : ∀ p ∈ (Finset.univ : Finset n.Partition),
      p.durfee ∈ (Finset.range (n + 1)).filter (fun d ↦ d ^ 2 ≤ n) := by
    intro p _
    simp only [Finset.mem_filter, Finset.mem_range]
    have hsq := p.durfee_sq_le
    have hle : p.durfee ≤ p.durfee ^ 2 := Nat.le_self_pow two_ne_zero _
    exact ⟨by omega, hsq⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  simp only [Finset.mem_filter] at hd
  exact card_filter_durfee_eq hd.2

/-- Non-vacuity witness: `Nat.Partition 4` is nontrivial and contains partitions of Durfee square
side lengths both `1` (`ones 4`) and `2` (`{2, 2}`). -/
theorem exists_durfee_one_and_two_four :
    Nontrivial (Nat.Partition 4) ∧
      ∃ p₁ p₂ : Nat.Partition 4, p₁.durfee = 1 ∧ p₂.durfee = 2 := by
  let p₁ : Nat.Partition 4 := TauCeti.Nat.Partition.ones 4
  let p₂ : Nat.Partition 4 := ofSums 4 {2, 2} rfl
  have hp₁ : p₁.durfee = 1 := by simp [p₁]
  have hp₂ : p₂.durfee = 2 := by
    apply le_antisymm
    · by_contra! hlt
      have hsq := p₂.durfee_sq_le
      nlinarith
    · rw [le_durfee_iff]
      decide
  exact ⟨⟨⟨p₁, p₂, fun h ↦ by have := congrArg durfee h; omega⟩⟩, p₁, p₂, hp₁, hp₂⟩

end Nat.Partition

/-! ### Partition Generating Series, Pentagonal Reciprocity, and Euler's Recurrence -/

/-- If the generalized pentagonal number `pentagonal k` is at most `n`, then
`-(n : ℤ) ≤ k ∧ k ≤ n`. -/
theorem neg_le_and_le_of_pentagonal_le {k : ℤ} {n : ℕ} (h : pentagonal k ≤ n) :
    -(n : ℤ) ≤ k ∧ k ≤ n := by
  have h2 : k * (3 * k - 1) ≤ 2 * (n : ℤ) := by
    rw [← two_mul_natCast_pentagonal]
    exact_mod_cast Nat.mul_le_mul_left 2 h
  constructor <;> by_contra! hlt <;> nlinarith

/-- If `pentagonal k ≤ n`, then `|k| ≤ n`. -/
theorem natAbs_le_of_pentagonal_le {k : ℤ} {n : ℕ} (h : pentagonal k ≤ n) :
    k.natAbs ≤ n := by
  have ⟨h1, h2⟩ := neg_le_and_le_of_pentagonal_le h
  omega

namespace Nat.Partition

/-- Ordinary generating formal power series
$\sum_{n=0}^{\infty} p(n) X^n \in R\llbracket X \rrbracket$
of the integer partition numbers `Fintype.card n.Partition`. -/
noncomputable def partitionSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (Fintype.card n.Partition : R)

/-- Definitional unfolding of `Nat.Partition.partitionSeries`. -/
theorem partitionSeries_def (R : Type*) [Semiring R] :
    partitionSeries R = PowerSeries.mk fun n ↦ (Fintype.card n.Partition : R) :=
  rfl

/-- The `n`-th coefficient of `partitionSeries R` is the partition number `p(n)`. -/
@[simp, grind =]
theorem coeff_partitionSeries (R : Type*) [Semiring R] (n : ℕ) :
    (partitionSeries R).coeff n = (Fintype.card n.Partition : R) :=
  PowerSeries.coeff_mk n _

/-- The constant term of `partitionSeries R` is `1`. -/
@[simp]
theorem constantCoeff_partitionSeries (R : Type*) [Semiring R] :
    (partitionSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_partitionSeries]
  simp

/-- Applying a semiring homomorphism `φ : R →+* S` coefficientwise maps `partitionSeries R` to
`partitionSeries S`. -/
@[simp]
theorem map_partitionSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    PowerSeries.map φ (partitionSeries R) = partitionSeries S := by
  ext n
  simp

/-- Over any commutative semiring `R`, `partitionSeries R` agrees with `Nat.Partition.genFun`
evaluated at the constant weight `(i, c) ↦ 1`. -/
theorem partitionSeries_eq_genFun (R : Type*) [CommSemiring R] :
    partitionSeries R = Nat.Partition.genFun fun _ _ ↦ (1 : R) := by
  ext n
  simp [Finsupp.prod]

/-- **Euler's infinite product for the partition generating series**: in the coefficientwise
topology on `R⟦X⟧` over any Hausdorff topological commutative semiring `R`, `partitionSeries R` is
the infinite product $\prod_{m=1}^{\infty} \sum_{j=0}^{\infty} X^{m j}$. -/
theorem hasProd_partitionSeries (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalSemiring R] :
    HasProd (fun i : ℕ ↦ ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * j))
      (partitionSeries R) := by
  convert hasProd_powerSeriesMk_card_restricted R (fun _ ↦ True) using 1
  · ext i
    simp
  · ext n
    simp [restricted]

/-- Multipliability of the geometric factors in Euler's partition infinite product. -/
theorem multipliable_partitionSeries (R : Type*) [CommSemiring R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalSemiring R] :
    Multipliable (fun i : ℕ ↦ ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * j)) :=
  (hasProd_partitionSeries R).multipliable

/-- Equality form of Euler's infinite product for `Nat.Partition.partitionSeries`. -/
theorem partitionSeries_eq_tprod (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalSemiring R] :
    partitionSeries R = ∏' i : ℕ, ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * j) :=
  (hasProd_partitionSeries R).tprod_eq.symm

/-- **Pentagonal reciprocity**: over every commutative ring `R`, the partition generating series
`partitionSeries R` and Euler's pentagonal series `PowerSeries.pentagonalSeries R` satisfy
`partitionSeries R * PowerSeries.pentagonalSeries R = 1`. -/
theorem partitionSeries_mul_pentagonalSeries (R : Type*) [CommRing R] :
    partitionSeries R * PowerSeries.pentagonalSeries R = 1 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hmul := (hasProd_partitionSeries R).mul (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R)
  have h1 : (fun i : ℕ ↦ (∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * j)) *
      (1 - PowerSeries.X ^ (i + 1))) = fun _ ↦ (1 : R⟦X⟧) := by
    ext1 i
    simp_rw [pow_mul]
    exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  rw [h1] at hmul
  exact hmul.unique hasProd_one

/-- **Pentagonal reciprocity (commuted)**: over every commutative ring `R`,
`PowerSeries.pentagonalSeries R * partitionSeries R = 1`. -/
theorem pentagonalSeries_mul_partitionSeries (R : Type*) [CommRing R] :
    PowerSeries.pentagonalSeries R * partitionSeries R = 1 := by
  rw [mul_comm, partitionSeries_mul_pentagonalSeries]

/-- **Euler's pentagonal number identity for partition counts**: for every `n : ℕ`, summing
`(-1)^k * p(n - pentagonal k)` over `k ∈ [-n, n]` with `pentagonal k ≤ n` yields `1` if `n = 0`
and `0` otherwise. -/
theorem sum_Icc_pentagonal_card_partition (n : ℕ) :
    ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ pentagonal k ≤ n),
      Int.negOnePow k * (Fintype.card (n - pentagonal k).Partition : ℤ) =
      if n = 0 then 1 else 0 := by
  have hcoeff := congrArg (PowerSeries.coeff n) (pentagonalSeries_mul_partitionSeries ℤ)
  rw [PowerSeries.coeff_one, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  simp only [coeff_partitionSeries] at hcoeff
  rw [← hcoeff]
  refine Finset.sum_of_injOn pentagonal pentagonal_injective.injOn ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk ⊢
    omega
  · intro j hj hnot
    simp only [Finset.mem_range] at hj
    have hj_not : j ∉ Set.range pentagonal := by
      rintro ⟨k, rfl⟩
      apply hnot
      refine ⟨k, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨neg_le_and_le_of_pentagonal_le (by omega), by omega⟩
    rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hj_not, zero_mul]
  · intro k _
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.cast_id]

/-- **Euler's pentagonal recurrence for `p(n)`** (`-Int.negOnePow k` sign form): for `1 ≤ n`,
`p(n) = ∑_{k ∈ [-n, n] \ {0}, pentagonal k ≤ n} -(-1)^k p(n - pentagonal k)`. -/
theorem card_partition_eq_sum_neg_negOnePow {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card n.Partition : ℤ) =
      ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n),
        -Int.negOnePow k * (Fintype.card (n - pentagonal k).Partition : ℤ) := by
  have hsum := sum_Icc_pentagonal_card_partition n
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ↓reduceIte] at hsum
  have h0mem : (0 : ℤ) ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ pentagonal k ≤ n) := by
    simp [pentagonal_def]
  rw [← Finset.add_sum_erase _ _ h0mem] at hsum
  have h0term : Int.negOnePow 0 * (Fintype.card (n - pentagonal 0).Partition : ℤ) =
      (Fintype.card n.Partition : ℤ) := by
    simp [pentagonal_def]
  rw [h0term] at hsum
  have herase : ((Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ pentagonal k ≤ n)).erase 0 =
      (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n) := by
    ext k
    simp only [Finset.mem_erase, ne_eq, Finset.mem_filter, Finset.mem_Icc]
    tauto
  rw [herase] at hsum
  have heq : (Fintype.card n.Partition : ℤ) =
      -∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n),
        Int.negOnePow k * (Fintype.card (n - pentagonal k).Partition : ℤ) :=
    eq_neg_of_add_eq_zero_left hsum
  rw [heq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **Euler's pentagonal recurrence for `p(n)`** (`Int.negOnePow (k - 1)` sign form): for `1 ≤ n`,
`p(n) = ∑_{k ∈ [-n, n] \ {0}, pentagonal k ≤ n} (-1)^(k - 1) p(n - pentagonal k)`. -/
theorem card_partition_eq_sum_pentagonal {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card n.Partition : ℤ) =
      ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n),
        Int.negOnePow (k - 1) * (Fintype.card (n - pentagonal k).Partition : ℤ) := by
  rw [card_partition_eq_sum_neg_negOnePow hn]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : (Int.negOnePow (k - 1) : ℤ) = -Int.negOnePow k := by
    rw [Int.negOnePow_sub, Int.negOnePow_one]
    push_cast
    ring
  rw [hpow]

end Nat.Partition
