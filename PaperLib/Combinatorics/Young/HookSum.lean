module

public import PaperLib.Combinatorics.SymmetricFunction.HookContent
public import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Arm, Leg, and Hook-Length Sums, Diagram Dominance, and Row Operations

This module develops three foundational families of operations and identities on `YoungDiagram`:

1. **Row/column fibrations and arm, leg, and hook-length sum identities**: public row-wise and
   column-wise cell-sum decompositions over arbitrary `AddCommMonoid`s, row arm-length and column
   leg-length binomial evaluations, and global cell sums expressing `armLength`, `legLength`, and
   `hookLength` in terms of `YoungDiagram.rowWeight` ($b(\mu)$ and $b(\mu^t)$), together with the
   integer coincidence $\sum_{u \in \mu} (a_\mu(u) - \ell_\mu(u)) = \sum_{u \in \mu} c(u) =
   b(\mu^t) - b(\mu)$.
2. **Dominance order on Young diagrams (`YoungDiagram.Dominates`)**: partial-sum comparison of row
   lengths aligned with `Nat.Partition.Dominates`, equipped with bounded `Fin`-indexed decidability,
   unconditional partial-order laws (reflexivity, transitivity, antisymmetry), containment
   monotonicity, `YoungDiagram.ofPartition` equivalence, transpose reversal at equal cardinality,
   and strict separation witnesses.
3. **Column-bottom row insertion and first-row erasure (`YoungDiagram.insertRow`,
   `YoungDiagram.eraseFirstRow`)**: appending a cell below each of the first `m` columns versus
   deleting row `0` and shifting rows upward, with complete cell, row-length, column-length,
   cardinality, and exact retraction/section laws.

## Main declarations

- `YoungDiagram.sum_cells_eq_sum_range_colLen_zero`, `YoungDiagram.sum_cells_eq_sum_range_col`,
  `YoungDiagram.sum_cells_eq_sum_range_rowLen_zero`: row-wise and column-wise cell-sum fibrations
  over `AddCommMonoid`s (building on `YoungDiagram.sum_cells_eq_sum_range`).
- `YoungDiagram.sum_row_armLength`, `YoungDiagram.sum_col_legLength`,
  `YoungDiagram.sum_cells_armLength`, `YoungDiagram.sum_cells_legLength`,
  `YoungDiagram.sum_cells_hookLength`, `YoungDiagram.sum_cells_armLength_sub_legLength`,
  `YoungDiagram.sum_cells_armLength_sub_legLength_eq_rowWeight_sub`: exact arm, leg, hook-length,
  and arm-minus-leg sum formulas.
- `YoungDiagram.Dominates`, `YoungDiagram.dominates_iff`, `YoungDiagram.dominates_iff_forall_fin`,
  `YoungDiagram.instDecidableDominates`, `YoungDiagram.Dominates.antisymm`,
  `YoungDiagram.Dominates.of_ge`, `YoungDiagram.dominates_ofPartition_iff`,
  `YoungDiagram.dominates_transpose_iff`, `YoungDiagram.dominates_ofPartition_indiscrete_ones`,
  `YoungDiagram.not_dominates_ofPartition_ones_indiscrete`: dominance partial order on Young
  diagrams, partition bridge, transpose duality, and separation witnesses.
- `YoungDiagram.insertRowCells`, `YoungDiagram.insertRow`, `YoungDiagram.eraseFirstRow`,
  `YoungDiagram.colLen_insertRow`, `YoungDiagram.rowLen_insertRow_zero`,
  `YoungDiagram.rowLen_insertRow_succ_eq_max`, `YoungDiagram.rowLen_insertRow_succ`,
  `YoungDiagram.rowLen_eraseFirstRow`, `YoungDiagram.colLen_eraseFirstRow`,
  `YoungDiagram.card_eraseFirstRow_add_rowLen_zero`, `YoungDiagram.insertRow_eraseFirstRow`,
  `YoungDiagram.eraseFirstRow_insertRow_of_rowLen_zero_le`: column-bottom row insertion, first-row
  erasure, and their inverse laws.

## References

* Darij Grinberg, *Petrie symmetric functions*, arXiv:2004.11194 (2020) (source licensed under
  CC0 1.0).
-/

public section

namespace YoungDiagram

/-! ### Row and column fibrations of cell sums -/

section CellSumFibrations

variable {M : Type*} [AddCommMonoid M]

/-- Row-wise decomposition of a cell sum over the exact row range `Finset.range (μ.colLen 0)`. -/
theorem sum_cells_eq_sum_range_colLen_zero (μ : YoungDiagram) (f : ℕ × ℕ → M) :
    ∑ c ∈ μ.cells, f c =
      ∑ i ∈ Finset.range (μ.colLen 0), ∑ j ∈ Finset.range (μ.rowLen i), f (i, j) :=
  μ.sum_cells_eq_sum_range le_rfl f

/-- **A sum over the cells of a Young diagram, read column by column.** For any column bound
`K ≥ μ.rowLen 0`, fibering `μ.cells` by second coordinate decomposes `∑ c ∈ μ.cells, f c` into
column sums over `j < K` and `i < μ.colLen j`. -/
theorem sum_cells_eq_sum_range_col (μ : YoungDiagram) {K : ℕ} (hK : μ.rowLen 0 ≤ K)
    (f : ℕ × ℕ → M) :
    ∑ c ∈ μ.cells, f c = ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range (μ.colLen j), f (i, j) := by
  have hmaps : ∀ c ∈ μ.cells, c.2 ∈ Finset.range K := fun ⟨a, _⟩ hc ↦
    Finset.mem_range.mpr
      (((mem_iff_lt_rowLen.mp hc).trans_le (μ.rowLen_anti 0 a a.zero_le)).trans_le hK)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← _root_.YoungDiagram.col, _root_.YoungDiagram.col_eq_prod, Finset.sum_product]
  simp only [Finset.sum_singleton]

/-- Column-wise decomposition of a cell sum over the exact column range
`Finset.range (μ.rowLen 0)`. -/
theorem sum_cells_eq_sum_range_rowLen_zero (μ : YoungDiagram) (f : ℕ × ℕ → M) :
    ∑ c ∈ μ.cells, f c =
      ∑ j ∈ Finset.range (μ.rowLen 0), ∑ i ∈ Finset.range (μ.colLen j), f (i, j) :=
  μ.sum_cells_eq_sum_range_col le_rfl f

end CellSumFibrations

/-! ### Arm, leg, and hook-length sum identities -/

/-- Summing the arm lengths across row `i` of `μ` yields `(μ.rowLen i).choose 2`. -/
@[simp, grind =]
theorem sum_row_armLength (μ : YoungDiagram) (i : ℕ) :
    ∑ j ∈ Finset.range (μ.rowLen i), μ.armLength (i, j) = (μ.rowLen i).choose 2 := by
  set L := μ.rowLen i
  rw [Nat.choose_two_right, ← Finset.sum_range_id, ← Finset.sum_range_reflect (fun k ↦ k) L]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < L := Finset.mem_range.mp hj
  rw [armLength_def]
  dsimp only
  omega

/-- Summing the leg lengths down column `j` of `μ` yields `(μ.colLen j).choose 2`. -/
@[simp, grind =]
theorem sum_col_legLength (μ : YoungDiagram) (j : ℕ) :
    ∑ i ∈ Finset.range (μ.colLen j), μ.legLength (i, j) = (μ.colLen j).choose 2 := by
  rw [← μ.rowLen_transpose j, ← μ.transpose.sum_row_armLength j]
  exact Finset.sum_congr rfl fun i _ ↦ (μ.armLength_transpose (j, i)).symm

/-- The sum of arm lengths over all cells of `μ` equals the row weight $b(\mu^t)$ of the transpose
diagram `μ.transpose`. -/
theorem sum_cells_armLength (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, μ.armLength c = μ.transpose.rowWeight := by
  rw [μ.sum_cells_eq_sum_range_colLen_zero, μ.transpose.rowWeight_eq_sum_range_rowLen_zero,
    rowLen_transpose]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_row_armLength, colLen_transpose]

/-- The sum of leg lengths over all cells of `μ` equals the row weight $b(\mu)$ of `μ`. -/
theorem sum_cells_legLength (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, μ.legLength c = μ.rowWeight := by
  rw [μ.sum_cells_eq_sum_range_rowLen_zero, μ.rowWeight_eq_sum_range_rowLen_zero]
  exact Finset.sum_congr rfl fun j _ ↦ μ.sum_col_legLength j

/-- **Global hook-length sum identity.** Summing the hook lengths over all cells of `μ` gives
$|\mu| + b(\mu) + b(\mu^t)$. -/
theorem sum_cells_hookLength (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, μ.hookLength c = μ.card + μ.rowWeight + μ.transpose.rowWeight := by
  simp_rw [hookLength_def]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_cells_armLength, sum_cells_legLength,
    Finset.sum_const, smul_eq_mul, mul_one, ← _root_.YoungDiagram.card]
  omega

/-- Over `ℤ`, the total difference between arm length and leg length across `μ.cells` equals
$b(\mu^t) - b(\mu)$. -/
theorem sum_cells_armLength_sub_legLength_eq_rowWeight_sub (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, ((μ.armLength c : ℤ) - (μ.legLength c : ℤ)) =
      (μ.transpose.rowWeight : ℤ) - (μ.rowWeight : ℤ) := by
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, sum_cells_armLength,
    sum_cells_legLength]

/-- **Arm-minus-leg and content-sum coincidence.** Across all cells of `μ`, the sum of
`(μ.armLength c : ℤ) - (μ.legLength c : ℤ)` equals the sum of cell contents `cellContent c`. -/
theorem sum_cells_armLength_sub_legLength (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, ((μ.armLength c : ℤ) - (μ.legLength c : ℤ)) =
      ∑ c ∈ μ.cells, cellContent c := by
  rw [sum_cells_armLength_sub_legLength_eq_rowWeight_sub, sum_cellContent_cells]

/-! ### Dominance order on Young diagrams -/

/-- A Young diagram `μ` **dominates** `ν` when every partial sum of row lengths of `μ` is at least
the corresponding partial sum of row lengths of `ν`. This matches the orientation of
`Nat.Partition.Dominates`. -/
def Dominates (μ ν : YoungDiagram) : Prop :=
  ∀ k : ℕ, ∑ i ∈ Finset.range k, ν.rowLen i ≤ ∑ i ∈ Finset.range k, μ.rowLen i

/-- Defining partial-sum characterization of `YoungDiagram.Dominates`. -/
@[grind =]
theorem dominates_iff {μ ν : YoungDiagram} :
    μ.Dominates ν ↔
      ∀ k : ℕ, ∑ i ∈ Finset.range k, ν.rowLen i ≤ ∑ i ∈ Finset.range k, μ.rowLen i :=
  Iff.rfl

/-- Partial sums of row lengths stabilize at `max (μ.colLen 0) (ν.colLen 0)`, so dominance of Young
diagrams reduces to `Fin (max (μ.colLen 0) (ν.colLen 0) + 1)`-indexed partial sums. -/
theorem dominates_iff_forall_fin {μ ν : YoungDiagram} :
    μ.Dominates ν ↔
      ∀ k : Fin (max (μ.colLen 0) (ν.colLen 0) + 1),
        ∑ i ∈ Finset.range (k : ℕ), ν.rowLen i ≤ ∑ i ∈ Finset.range (k : ℕ), μ.rowLen i := by
  set M := max (μ.colLen 0) (ν.colLen 0)
  refine ⟨fun h k ↦ h k, fun h k ↦ ?_⟩
  rcases le_or_gt k M with hk | hk
  · exact h ⟨k, Nat.lt_succ_of_le hk⟩
  · have hM := h ⟨M, Nat.lt_succ_self M⟩
    dsimp only at hM
    rw [← card_eq_sum_range_rowLen ν ((le_max_right _ _).trans hk.le),
      ← card_eq_sum_range_rowLen μ ((le_max_left _ _).trans hk.le),
      card_eq_sum_range_rowLen ν (le_max_right _ _),
      card_eq_sum_range_rowLen μ (le_max_left _ _)]
    exact hM

/-- Decidability of `YoungDiagram.Dominates` via the bounded `Fin` characterization. -/
instance instDecidableDominates (μ ν : YoungDiagram) : Decidable (μ.Dominates ν) :=
  decidable_of_iff _ dominates_iff_forall_fin.symm

/-- Dominance implies cardinality inequality `ν.card ≤ μ.card`. -/
theorem Dominates.card_le {μ ν : YoungDiagram} (h : μ.Dominates ν) : ν.card ≤ μ.card := by
  set M := max (μ.colLen 0) (ν.colLen 0)
  rw [card_eq_sum_range_rowLen ν (le_max_right _ _), card_eq_sum_range_rowLen μ (le_max_left _ _)]
  exact h M

/-- Every Young diagram dominates itself. -/
@[simp, refl, grind .]
theorem dominates_refl (μ : YoungDiagram) : μ.Dominates μ :=
  fun _ ↦ le_rfl

/-- Dominance on Young diagrams is transitive. -/
@[trans]
theorem Dominates.trans {μ ν ξ : YoungDiagram} (hμν : μ.Dominates ν) (hνξ : ν.Dominates ξ) :
    μ.Dominates ξ :=
  fun k ↦ (hνξ k).trans (hμν k)

/-- Dominance on Young diagrams is unconditionally antisymmetric: mutual dominance forces equal
partial row sums at every cutoff, hence equal row lengths everywhere. -/
theorem Dominates.antisymm {μ ν : YoungDiagram} (hμν : μ.Dominates ν) (hνμ : ν.Dominates μ) :
    μ = ν := by
  refine rowLen_injective (funext fun i ↦ ?_)
  have hi : ∑ j ∈ Finset.range i, μ.rowLen j = ∑ j ∈ Finset.range i, ν.rowLen j :=
    le_antisymm (hνμ i) (hμν i)
  have hi1 : ∑ j ∈ Finset.range (i + 1), μ.rowLen j = ∑ j ∈ Finset.range (i + 1), ν.rowLen j :=
    le_antisymm (hνμ (i + 1)) (hμν (i + 1))
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hi] at hi1
  omega

/-- Diagram containment implies dominance: if `ν ≤ μ`, then `μ.Dominates ν`. -/
theorem Dominates.of_ge {μ ν : YoungDiagram} (h : ν ≤ μ) : μ.Dominates ν :=
  fun _ ↦ Finset.sum_le_sum fun i _ ↦ rowLen_le_of_le h i

/-- Every Young diagram dominates the empty diagram `⊥`. -/
@[simp, grind .]
theorem dominates_bot (μ : YoungDiagram) : μ.Dominates ⊥ :=
  Dominates.of_ge bot_le

/-- The empty Young diagram `⊥` dominates `μ` if and only if `μ = ⊥`. -/
@[simp, grind =]
theorem bot_dominates_iff {μ : YoungDiagram} : (⊥ : YoungDiagram).Dominates μ ↔ μ = ⊥ :=
  ⟨fun h ↦ μ.dominates_bot.antisymm h, fun h ↦ h ▸ dominates_refl ⊥⟩

private theorem sum_take_rowLens_eq_sum_range_rowLen (μ : YoungDiagram) (k : ℕ) :
    (μ.rowLens.take k).sum = ∑ i ∈ Finset.range k, μ.rowLen i := by
  rw [sum_take_rowLens_eq_card_filter_fst, sum_range_rowLen_eq_card_filter_fst]

/-- `YoungDiagram.ofPartition` intertwines `Nat.Partition.Dominates` and
`YoungDiagram.Dominates`. -/
@[simp, grind =]
theorem dominates_ofPartition_iff {n : ℕ} {μ ν : n.Partition} :
    (ofPartition μ).Dominates (ofPartition ν) ↔ μ.Dominates ν := by
  rw [dominates_iff, Nat.Partition.dominates_iff]
  refine forall_congr' fun k ↦ ?_
  rw [← rowLens_ofPartition_eq_sort_parts, ← rowLens_ofPartition_eq_sort_parts,
    sum_take_rowLens_eq_sum_range_rowLen, sum_take_rowLens_eq_sum_range_rowLen]

/-- **Transposition reverses dominance on Young diagrams of equal cardinality.** -/
theorem Dominates.transpose {μ ν : YoungDiagram} (hcard : μ.card = ν.card) (h : μ.Dominates ν) :
    ν.transpose.Dominates μ.transpose := by
  set p : μ.card.Partition := TauCeti.shapePartition μ
  set q : μ.card.Partition := ν.toPartition hcard.symm
  have hp : ofPartition p = μ := TauCeti.ofPartition_shapePartition μ
  have hq : ofPartition q = ν := ofPartition_toPartition hcard.symm
  have hpq : p.Dominates q := dominates_ofPartition_iff.mp (hp.symm ▸ hq.symm ▸ h)
  have hconj : ofPartition q.conjugate = ν.transpose ∧ ofPartition p.conjugate = μ.transpose :=
    ⟨by rw [ofPartition_conjugate, hq], by rw [ofPartition_conjugate, hp]⟩
  rw [← hconj.1, ← hconj.2, dominates_ofPartition_iff]
  exact hpq.conjugate

/-- For Young diagrams `μ` and `ν` of equal cardinality, `μ.transpose` dominates `ν.transpose` if
and only if `ν` dominates `μ`. -/
theorem dominates_transpose_iff {μ ν : YoungDiagram} (hcard : μ.card = ν.card) :
    μ.transpose.Dominates ν.transpose ↔ ν.Dominates μ :=
  ⟨fun h ↦ by simpa using h.transpose (by simp [hcard]), fun h ↦ h.transpose hcard.symm⟩

/-- Positive dominance witness: the single-row diagram `(n)` dominates the single-column diagram
`(1ⁿ)` for every `n : ℕ`. -/
theorem dominates_ofPartition_indiscrete_ones (n : ℕ) :
    (ofPartition (Nat.Partition.indiscrete n)).Dominates
      (ofPartition (TauCeti.Nat.Partition.ones n)) :=
  dominates_ofPartition_iff.mpr (Nat.Partition.indiscrete_dominates _)

/-- Negative dominance witness: the single-column diagram `(1, 1)` of size `2` does not dominate the
single-row diagram `(2)`. -/
theorem not_dominates_ofPartition_ones_indiscrete :
    ¬ (ofPartition (TauCeti.Nat.Partition.ones 2)).Dominates
        (ofPartition (Nat.Partition.indiscrete 2)) := by
  rw [dominates_ofPartition_iff, Nat.Partition.dominates_indiscrete_iff]
  intro h
  have hcard := congrArg (fun p : (2 : ℕ).Partition ↦ p.parts.card) h
  simp [TauCeti.Nat.Partition.ones_parts, Nat.Partition.indiscrete_parts] at hcard

/-! ### Column-bottom row insertion and first-row erasure -/

/-- The finite cell set obtained from `μ` by appending one cell `(μ.colLen j, j)` at the bottom of
each of the first `m` columns `0 ≤ j < m`. -/
def insertRowCells (μ : YoungDiagram) (m : ℕ) : Finset (ℕ × ℕ) :=
  μ.cells ∪ (Finset.range m).image fun j ↦ (μ.colLen j, j)

/-- Explicit union formula for `YoungDiagram.insertRowCells`. -/
theorem insertRowCells_def (μ : YoungDiagram) (m : ℕ) :
    μ.insertRowCells m = μ.cells ∪ (Finset.range m).image fun j ↦ (μ.colLen j, j) :=
  (rfl)

private theorem isLowerSet_insertRowCells (μ : YoungDiagram) (m : ℕ) :
    IsLowerSet (μ.insertRowCells m : Set (ℕ × ℕ)) := by
  rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi : i₁ ≤ i₂, hj : j₁ ≤ j₂⟩ hmem
  simp only [insertRowCells_def, Finset.coe_union, Finset.coe_image, Finset.coe_range,
    Set.mem_union, Finset.mem_coe, mem_cells, Set.mem_image, Set.mem_Iio, Prod.mk.injEq] at hmem ⊢
  rcases hmem with hμ | ⟨j, hjm, rfl, rfl⟩
  · exact .inl (μ.up_left_mem hi hj hμ)
  · have hcol : i₁ ≤ μ.colLen j₁ := hi.trans (μ.colLen_anti j₁ j hj)
    rcases lt_or_eq_of_le hcol with hlt | rfl
    · exact .inl (mem_iff_lt_colLen.mpr hlt)
    · exact .inr ⟨j₁, hj.trans_lt hjm, rfl, rfl⟩

/-- **Column-bottom row insertion** on a Young diagram `μ`: appends one cell immediately below each
of the first `m` columns `0, …, m - 1`. When `μ.rowLen 0 ≤ m`, this is equivalent to inserting a
new top row of length `m` and shifting all existing rows of `μ` down by one index. -/
def insertRow (μ : YoungDiagram) (m : ℕ) : YoungDiagram where
  cells := μ.insertRowCells m
  isLowerSet := isLowerSet_insertRowCells μ m

/-- Explicit cell-set formula for `YoungDiagram.insertRow`. -/
theorem cells_insertRow (μ : YoungDiagram) (m : ℕ) :
    (μ.insertRow m).cells = μ.insertRowCells m :=
  (rfl)

/-- Cell membership in `μ.insertRow m`: `c` lies in `μ.insertRow m` if and only if `c ∈ μ` or `c`
is the newly appended bottom cell `(μ.colLen c.2, c.2)` of a column `c.2 < m`. -/
@[simp, grind =]
theorem mem_insertRow_iff {μ : YoungDiagram} {m : ℕ} {c : ℕ × ℕ} :
    c ∈ μ.insertRow m ↔ c ∈ μ ∨ (c.2 < m ∧ c.1 = μ.colLen c.2) := by
  obtain ⟨i, j⟩ := c
  rw [← mem_cells, cells_insertRow, insertRowCells_def, Finset.mem_union, mem_cells,
    Finset.mem_image]
  dsimp only
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨k, hk, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact ⟨Finset.mem_range.mp hk, rfl⟩
  · rintro ⟨hj, rfl⟩
    exact ⟨j, Finset.mem_range.mpr hj, rfl⟩

/-- Column-bottom row insertion contains the original Young diagram. -/
theorem le_insertRow (μ : YoungDiagram) (m : ℕ) : μ ≤ μ.insertRow m :=
  fun _ hc ↦ mem_insertRow_iff.mpr (.inl hc)

/-- Appending a row of length `0` leaves any Young diagram `μ` unchanged. -/
@[simp, grind =]
theorem insertRow_zero (μ : YoungDiagram) : μ.insertRow 0 = μ := by
  ext c
  simp

/-- Appending one cell to each of the first `m` columns increases the cell count by `m`. -/
@[simp, grind =]
theorem card_insertRow (μ : YoungDiagram) (m : ℕ) : (μ.insertRow m).card = μ.card + m := by
  have hdisj : Disjoint μ.cells ((Finset.range m).image fun j ↦ (μ.colLen j, j)) := by
    refine Finset.disjoint_right.mpr fun c hc hμ ↦ ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hc
    exact (lt_irrefl (μ.colLen j)) (mem_iff_lt_colLen.mp ((mem_cells _).mp hμ))
  have hinj : Function.Injective (fun j : ℕ ↦ (μ.colLen j, j)) :=
    fun _ _ h ↦ congrArg Prod.snd h
  rw [YoungDiagram.card, cells_insertRow, insertRowCells_def, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- Column lengths of `μ.insertRow m`: each column `j < m` grows by `1` and columns `j ≥ m` are
unchanged. -/
@[simp, grind =]
theorem colLen_insertRow (μ : YoungDiagram) (m j : ℕ) :
    (μ.insertRow m).colLen j = if j < m then μ.colLen j + 1 else μ.colLen j := by
  refine eq_of_forall_lt_iff fun i ↦ ?_
  rw [← mem_iff_lt_colLen, mem_insertRow_iff, mem_iff_lt_colLen]
  split_ifs with hj
  · simp only [hj, true_and]
    omega
  · simp [hj]

/-- Top row length of `μ.insertRow m` for arbitrary `m : ℕ`. -/
@[simp, grind =]
theorem rowLen_insertRow_zero (μ : YoungDiagram) (m : ℕ) :
    (μ.insertRow m).rowLen 0 = max (μ.rowLen 0) m := by
  refine eq_of_forall_lt_iff fun j ↦ ?_
  rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen, colLen_insertRow, lt_max_iff]
  split_ifs with hj
  · simp [hj]
  · simp only [hj, or_false, ← mem_iff_lt_colLen, mem_iff_lt_rowLen]

/-- When `μ.rowLen 0 ≤ m`, `μ.insertRow m` has top row length `m`. -/
theorem rowLen_insertRow_zero_of_le {μ : YoungDiagram} {m : ℕ} (hm : μ.rowLen 0 ≤ m) :
    (μ.insertRow m).rowLen 0 = m := by
  rw [rowLen_insertRow_zero, max_eq_right hm]

/-- Subsequent row lengths of `μ.insertRow m` for arbitrary `m : ℕ`. -/
@[simp, grind =]
theorem rowLen_insertRow_succ_eq_max (μ : YoungDiagram) (m i : ℕ) :
    (μ.insertRow m).rowLen (i + 1) = max (min m (μ.rowLen i)) (μ.rowLen (i + 1)) := by
  refine eq_of_forall_lt_iff fun j ↦ ?_
  have hanti : μ.rowLen (i + 1) ≤ μ.rowLen i := μ.rowLen_anti i (i + 1) (Nat.le_succ i)
  rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen, colLen_insertRow, lt_max_iff, lt_min_iff]
  split_ifs with hj
  · simp only [Nat.add_lt_add_iff_right, ← mem_iff_lt_colLen, mem_iff_lt_rowLen, hj, true_and]
    omega
  · simp only [← mem_iff_lt_colLen, mem_iff_lt_rowLen, hj, false_and, false_or]

/-- When `μ.rowLen 0 ≤ m`, `μ.insertRow m` shifts every row of `μ` down by one index:
`(μ.insertRow m).rowLen (i + 1) = μ.rowLen i`. -/
theorem rowLen_insertRow_succ {μ : YoungDiagram} {m : ℕ} (hm : μ.rowLen 0 ≤ m) (i : ℕ) :
    (μ.insertRow m).rowLen (i + 1) = μ.rowLen i := by
  have hi : μ.rowLen i ≤ m := (μ.rowLen_anti 0 i i.zero_le).trans hm
  have hsucc : μ.rowLen (i + 1) ≤ μ.rowLen i := μ.rowLen_anti i (i + 1) (Nat.le_succ i)
  rw [rowLen_insertRow_succ_eq_max, min_eq_right hi, max_eq_left hsucc]

/-- Antitonicity of the shifted row-length family `i ↦ μ.rowLen (i + 1)` on
`Fin (μ.colLen 0 - 1)`. -/
theorem rowLen_succ_anti_fin (μ : YoungDiagram) :
    Antitone (fun i : Fin (μ.colLen 0 - 1) ↦ μ.rowLen ((i : ℕ) + 1)) :=
  fun _ _ hij ↦ μ.rowLen_anti _ _ (Nat.add_le_add_right hij 1)

/-- **First-row erasure** on a Young diagram `μ`: deletes row `0` and shifts each subsequent row
`i + 1` up to row `i`. -/
def eraseFirstRow (μ : YoungDiagram) : YoungDiagram :=
  ofRowLensFin (fun i : Fin (μ.colLen 0 - 1) ↦ μ.rowLen ((i : ℕ) + 1)) μ.rowLen_succ_anti_fin

/-- Explicit `ofRowLensFin` formula for `YoungDiagram.eraseFirstRow`. -/
theorem eraseFirstRow_def (μ : YoungDiagram) :
    μ.eraseFirstRow =
      ofRowLensFin (fun i : Fin (μ.colLen 0 - 1) ↦ μ.rowLen ((i : ℕ) + 1))
        μ.rowLen_succ_anti_fin :=
  (rfl)

/-- Every row `i` of `μ.eraseFirstRow` has length `μ.rowLen (i + 1)`. -/
@[simp, grind =]
theorem rowLen_eraseFirstRow (μ : YoungDiagram) (i : ℕ) :
    μ.eraseFirstRow.rowLen i = μ.rowLen (i + 1) := by
  rw [eraseFirstRow_def]
  by_cases hi : i < μ.colLen 0 - 1
  · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi),
      rowLen_eq_zero_iff.mpr (by omega : μ.colLen 0 ≤ i + 1)]

/-- Cell membership in `μ.eraseFirstRow`: `c` lies in `μ.eraseFirstRow` if and only if the shifted
cell `(c.1 + 1, c.2)` lies in `μ`. -/
@[simp, grind =]
theorem mem_eraseFirstRow {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ μ.eraseFirstRow ↔ (c.1 + 1, c.2) ∈ μ := by
  obtain ⟨i, j⟩ := c
  rw [mem_iff_lt_rowLen, rowLen_eraseFirstRow, mem_iff_lt_rowLen]

/-- Every column `j` of `μ.eraseFirstRow` has length `μ.colLen j - 1`. -/
@[simp, grind =]
theorem colLen_eraseFirstRow (μ : YoungDiagram) (j : ℕ) :
    μ.eraseFirstRow.colLen j = μ.colLen j - 1 := by
  refine eq_of_forall_lt_iff fun i ↦ ?_
  rw [← mem_iff_lt_colLen, mem_eraseFirstRow]
  dsimp only
  rw [mem_iff_lt_colLen]
  omega

/-- Erasing the first row of the empty Young diagram `⊥` yields `⊥`. -/
@[simp, grind =]
theorem eraseFirstRow_bot : (⊥ : YoungDiagram).eraseFirstRow = ⊥ :=
  rowLen_injective (funext fun i ↦ by simp)

/-- Deleting the top row removes `μ.rowLen 0` cells: `μ.eraseFirstRow.card + μ.rowLen 0 = μ.card`.
-/
@[simp, grind =]
theorem card_eraseFirstRow_add_rowLen_zero (μ : YoungDiagram) :
    μ.eraseFirstRow.card + μ.rowLen 0 = μ.card := by
  rcases Nat.eq_zero_or_pos (μ.colLen 0) with h0 | hpos
  · have hrow0 : μ.rowLen 0 = 0 := rowLen_eq_zero_iff.mpr h0.le
    rw [card_eq_sum_range_rowLen μ h0.le,
      card_eq_sum_range_rowLen μ.eraseFirstRow (by simp [h0] : μ.eraseFirstRow.colLen 0 ≤ 0), hrow0]
    simp
  · obtain ⟨n, hn⟩ : ∃ n, μ.colLen 0 = n + 1 := ⟨μ.colLen 0 - 1, by omega⟩
    rw [card_eq_sum_range_rowLen μ hn.le, Finset.sum_range_succ',
      card_eq_sum_range_rowLen μ.eraseFirstRow (by simp [hn] : μ.eraseFirstRow.colLen 0 ≤ n)]
    simp

/-- **Section/reconstruction identity.** Re-inserting `μ.rowLen 0` into `μ.eraseFirstRow` recovers
`μ` for every Young diagram `μ` (including `⊥`). -/
@[simp, grind =]
theorem insertRow_eraseFirstRow (μ : YoungDiagram) :
    μ.eraseFirstRow.insertRow (μ.rowLen 0) = μ := by
  have hle : μ.eraseFirstRow.rowLen 0 ≤ μ.rowLen 0 := by
    rw [rowLen_eraseFirstRow]
    exact μ.rowLen_anti 0 1 (Nat.zero_le 1)
  refine rowLen_injective (funext fun k ↦ ?_)
  rcases k with _ | i
  · exact rowLen_insertRow_zero_of_le hle
  · rw [rowLen_insertRow_succ hle, rowLen_eraseFirstRow]

/-- **Retraction identity.** Whenever `μ.rowLen 0 ≤ m`, erasing the first row of `μ.insertRow m`
recovers `μ`. -/
theorem eraseFirstRow_insertRow_of_rowLen_zero_le {μ : YoungDiagram} {m : ℕ}
    (hm : μ.rowLen 0 ≤ m) :
    (μ.insertRow m).eraseFirstRow = μ :=
  rowLen_injective (funext fun i ↦ by rw [rowLen_eraseFirstRow, rowLen_insertRow_succ hm])

end YoungDiagram
