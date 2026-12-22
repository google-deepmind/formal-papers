module

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.Combinatorics.Young.BetaSet

/-!
# Hook-Length Multiplicities and Part-Multiplicity Formulas

This module develops the counting theory of cells with prescribed arm, leg, and hook lengths in
Young diagrams (`YoungDiagram`) and integer partitions (`Nat.Partition`):

1. **Arm–leg cell sets and hook-length multiplicities**: defines `YoungDiagram.armLegCells`,
   `YoungDiagram.hookCells`, `YoungDiagram.hookCount`, and `Nat.Partition.hookCount`, together with
   transpose/conjugate invariance, vanishing past the maximal hook length, disjoint decomposition of
   `hookCells` by arm length, and the total cell-count sum identity.
2. **Abacus / $\beta$-set characterization**: derives row-wise strict antitonicity of hook lengths
   from `YoungDiagram.hookLength_lt_hookLength_of_col_lt` and establishes the exact bijection
   between cells of hook length $t$ and gaps $h \in \beta(\mu)$ with $t \le h$ and
   $h - t \notin \beta(\mu)$.
3. **Row multiplicities and the general $(a, l)$ column-fiber theorem**: defines
   `YoungDiagram.rowMult` (matching `p.parts.count` on `YoungDiagram.ofPartition p`), proves the
   column-difference identity $\mu'_m - \mu'_{m + a} = \sum_{d = 1}^a \mathrm{rowMult}(\mu, m + d)$,
   and characterizes the unique cell of arm length $a$ and leg length $l$ in column $m$ by the
   interval inequality
   $\sum_{d=1}^{a} \mathrm{rowMult}(\mu, m + d) \le l <
     \sum_{d=1}^{a+1} \mathrm{rowMult}(\mu, m + d)$.
4. **Small-hook part-multiplicity formulas ($t = 1, 2, 3$) and witnesses**: specializes the general
   $(a, l)$ formula to $t = 1, 2, 3$ on both `YoungDiagram` and `Nat.Partition` (including
   `Nat.Partition.hookCount_one_eq_numDistinctParts` and the four-summand split at $t = 3$), and
   verifies concrete evaluations on $(3, 2, 1) \vdash 6$ and $(2, 2) \vdash 4$.

## Main declarations

- `YoungDiagram.armLegCells`, `YoungDiagram.armLegCells_def`, `YoungDiagram.mem_armLegCells`,
  `YoungDiagram.armLegCells_bot`, `YoungDiagram.armLegCells_transpose`,
  `YoungDiagram.card_armLegCells_transpose`, `YoungDiagram.disjoint_armLegCells`: cells with fixed
  arm and leg lengths.
- `YoungDiagram.hookCells`, `YoungDiagram.hookCells_def`, `YoungDiagram.mem_hookCells`,
  `YoungDiagram.hookCells_zero`, `YoungDiagram.hookCells_bot`, `YoungDiagram.hookCells_transpose`,
  `YoungDiagram.hookCells_eq_biUnion_armLegCells`: cells with fixed hook length and their
  disjoint decomposition into `(a, t - 1 - a)` fibers.
- `YoungDiagram.hookCount`, `YoungDiagram.hookCount_def`, `YoungDiagram.hookCount_zero`,
  `YoungDiagram.hookCount_bot`, `YoungDiagram.hookCount_transpose`,
  `YoungDiagram.hookCount_eq_sum_card_armLegCells`, `YoungDiagram.hookCount_eq_zero_of_gt`,
  `YoungDiagram.sum_hookCount_eq_card_of_le`, `YoungDiagram.sum_hookCount_eq_card`: hook-length
  multiplicity on `YoungDiagram`.
- `YoungDiagram.strictAntiOn_hookLength_row`, `YoungDiagram.injOn_hookLength_row`,
  `YoungDiagram.eq_of_hookLength_eq_row`, `YoungDiagram.hookCount_eq_card_betaSet_filter`:
  row-wise uniqueness and exact $\beta$-set gap formula for `YoungDiagram.hookCount`.
- `YoungDiagram.rowMult`, `YoungDiagram.rowMult_def`, `YoungDiagram.rowMult_zero`,
  `YoungDiagram.rowMult_bot`, `YoungDiagram.rowMult_eq_count_rowLens`,
  `YoungDiagram.rowMult_eq_zero_of_rowLen_zero_lt`, `YoungDiagram.rowMult_ofPartition`: row-length
  multiplicity on `YoungDiagram`.
- `YoungDiagram.colLen_sub_colLen_add_eq_sum_rowMult`, `YoungDiagram.eq_of_mem_armLegCells_col`,
  `YoungDiagram.exists_mem_armLegCells_iff`, `YoungDiagram.card_armLegCells_eq_card_filter`:
  column-difference formula and general $(a, l)$ column-fiber theorem.
- `YoungDiagram.hookCount_one_eq_card_filter`, `YoungDiagram.hookCount_two_eq_card_filter`,
  `YoungDiagram.hookCount_three_eq_card_filter`,
  `YoungDiagram.hookCount_three_eq_card_filter_four`: small-hook multiplicity formulas on
  `YoungDiagram`.
- `Nat.Partition.hookCount`, `Nat.Partition.hookCount_def`, `Nat.Partition.hookCount_zero`,
  `Nat.Partition.hookCount_of_zero`, `Nat.Partition.hookCount_conjugate`,
  `Nat.Partition.sum_hookCount_eq`, `Nat.Partition.hookCount_eq_card_betaSet_filter`,
  `Nat.Partition.hookCount_one_eq_card_filter`, `Nat.Partition.hookCount_one_eq_numDistinctParts`,
  `Nat.Partition.hookCount_two_eq_card_filter`, `Nat.Partition.hookCount_three_eq_card_filter`,
  `Nat.Partition.hookCount_three_eq_card_filter_four`, `Nat.Partition.hookCount_witnesses`:
  partition hook-length multiplicities, part-multiplicity formulas for $t = 1, 2, 3$, and concrete
  witnesses.

## References

* Alexander Berkovich, Aritram Dhar, *Finite analogs of partition bias related to hook length
  two and a variant of Sylvester's map*, arXiv:2503.17571 (2025) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators Finset

namespace YoungDiagram

/-! ### Arm–leg cell sets, hook cell sets, and hook-length multiplicities -/

/-- The finite set of cells of `μ` having arm length `a` and leg length `l`. -/
def armLegCells (μ : YoungDiagram) (a l : ℕ) : Finset (ℕ × ℕ) :=
  μ.cells.filter fun c ↦ μ.armLength c = a ∧ μ.legLength c = l

/-- Definitional formula for `YoungDiagram.armLegCells`. -/
theorem armLegCells_def (μ : YoungDiagram) (a l : ℕ) :
    μ.armLegCells a l = μ.cells.filter fun c ↦ μ.armLength c = a ∧ μ.legLength c = l := by
  rfl

@[simp, grind =]
theorem mem_armLegCells {μ : YoungDiagram} {a l : ℕ} {c : ℕ × ℕ} :
    c ∈ μ.armLegCells a l ↔ c ∈ μ ∧ μ.armLength c = a ∧ μ.legLength c = l := by
  simp [armLegCells_def]

@[simp, grind =]
theorem armLegCells_bot (a l : ℕ) : (⊥ : YoungDiagram).armLegCells a l = ∅ := by
  ext c
  simp

/-- Transposition maps the `(l, a)` arm–leg cells of `μ` onto the `(a, l)` arm–leg cells of
`μ.transpose` by swapping coordinates. -/
theorem armLegCells_transpose (μ : YoungDiagram) (a l : ℕ) :
    μ.transpose.armLegCells a l = (μ.armLegCells l a).map (Equiv.prodComm ℕ ℕ).toEmbedding := by
  ext c
  rw [Finset.mem_map_equiv]
  simp only [mem_armLegCells, mem_transpose, armLength_transpose, legLength_transpose,
    Equiv.prodComm_symm, Equiv.prodComm_apply]
  tauto

@[simp, grind =]
theorem card_armLegCells_transpose (μ : YoungDiagram) (a l : ℕ) :
    (μ.transpose.armLegCells a l).card = (μ.armLegCells l a).card := by
  rw [armLegCells_transpose, Finset.card_map]

/-- Arm–leg cell sets for distinct `(a, l)` pairs are disjoint. -/
theorem disjoint_armLegCells {μ : YoungDiagram} {a₁ a₂ l₁ l₂ : ℕ} (h : a₁ ≠ a₂ ∨ l₁ ≠ l₂) :
    Disjoint (μ.armLegCells a₁ l₁) (μ.armLegCells a₂ l₂) := by
  refine Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ ?_
  rw [mem_armLegCells] at hc₁ hc₂
  rcases h with ha | hl
  · exact ha (hc₁.2.1.symm.trans hc₂.2.1)
  · exact hl (hc₁.2.2.symm.trans hc₂.2.2)

/-- The finite set of cells of `μ` having hook length `t`. -/
def hookCells (μ : YoungDiagram) (t : ℕ) : Finset (ℕ × ℕ) :=
  μ.cells.filter fun c ↦ μ.hookLength c = t

/-- Definitional formula for `YoungDiagram.hookCells`. -/
theorem hookCells_def (μ : YoungDiagram) (t : ℕ) :
    μ.hookCells t = μ.cells.filter fun c ↦ μ.hookLength c = t := by
  rfl

@[simp, grind =]
theorem mem_hookCells {μ : YoungDiagram} {t : ℕ} {c : ℕ × ℕ} :
    c ∈ μ.hookCells t ↔ c ∈ μ ∧ μ.hookLength c = t := by
  simp [hookCells_def]

@[simp, grind =]
theorem hookCells_zero (μ : YoungDiagram) : μ.hookCells 0 = ∅ := by
  ext c
  simp only [mem_hookCells, Finset.notMem_empty, iff_false, not_and]
  exact fun _ ↦ (μ.hookLength_pos c).ne'

@[simp, grind =]
theorem hookCells_bot (t : ℕ) : (⊥ : YoungDiagram).hookCells t = ∅ := by
  ext c
  simp

/-- Transposition maps the cells of hook length `t` in `μ` onto those in `μ.transpose` by swapping
coordinates. -/
theorem hookCells_transpose (μ : YoungDiagram) (t : ℕ) :
    μ.transpose.hookCells t = (μ.hookCells t).map (Equiv.prodComm ℕ ℕ).toEmbedding := by
  ext c
  rw [Finset.mem_map_equiv]
  simp only [mem_hookCells, mem_transpose, hookLength_transpose, Equiv.prodComm_symm,
    Equiv.prodComm_apply]

/-- Decomposition of the cells of hook length `t` into the disjoint arm–leg fibers
`armLegCells μ a (t - 1 - a)` for `0 ≤ a < t` (holding unconditionally for all `t : ℕ`). -/
theorem hookCells_eq_biUnion_armLegCells (μ : YoungDiagram) (t : ℕ) :
    μ.hookCells t = (Finset.range t).biUnion fun a ↦ μ.armLegCells a (t - 1 - a) := by
  ext c
  simp only [mem_hookCells, Finset.mem_biUnion, Finset.mem_range, mem_armLegCells, hookLength_def]
  constructor
  · rintro ⟨hc, ht⟩
    exact ⟨μ.armLength c, by omega, hc, rfl, by omega⟩
  · rintro ⟨a, hat, hc, ha, hl⟩
    exact ⟨hc, by omega⟩

/-- The **hook-length multiplicity** of `t` in a Young diagram `μ`: the number of cells of `μ` whose
hook length equals `t`. -/
def hookCount (μ : YoungDiagram) (t : ℕ) : ℕ :=
  (μ.hookCells t).card

/-- Definitional formula for `YoungDiagram.hookCount`. -/
theorem hookCount_def (μ : YoungDiagram) (t : ℕ) : μ.hookCount t = (μ.hookCells t).card := by
  rfl

@[simp, grind =]
theorem hookCount_zero (μ : YoungDiagram) : μ.hookCount 0 = 0 := by
  rw [hookCount_def, hookCells_zero, Finset.card_empty]

@[simp, grind =]
theorem hookCount_bot (t : ℕ) : (⊥ : YoungDiagram).hookCount t = 0 := by
  rw [hookCount_def, hookCells_bot, Finset.card_empty]

@[simp, grind =]
theorem hookCount_transpose (μ : YoungDiagram) (t : ℕ) :
    μ.transpose.hookCount t = μ.hookCount t := by
  rw [hookCount_def, hookCount_def, hookCells_transpose, Finset.card_map]

/-- Exact arm–leg decomposition of `YoungDiagram.hookCount`:
`μ.hookCount t = ∑ a ∈ Finset.range t, (μ.armLegCells a (t - 1 - a)).card`. -/
theorem hookCount_eq_sum_card_armLegCells (μ : YoungDiagram) (t : ℕ) :
    μ.hookCount t = ∑ a ∈ Finset.range t, (μ.armLegCells a (t - 1 - a)).card := by
  rw [hookCount_def, hookCells_eq_biUnion_armLegCells, Finset.card_biUnion]
  intro a₁ _ a₂ _ hne
  exact disjoint_armLegCells (Or.inl hne)

/-- Every cell of `μ` has hook length strictly less than `μ.rowLen 0 + μ.colLen 0`. -/
theorem hookLength_lt_rowLen_zero_add_colLen_zero {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    μ.hookLength c < μ.rowLen 0 + μ.colLen 0 := by
  have hrow : c.2 < μ.rowLen c.1 := mem_iff_lt_rowLen.mp hc
  have hcol : c.1 < μ.colLen c.2 := mem_iff_lt_colLen.mp hc
  have hrow0 : μ.rowLen c.1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 c.1 c.1.zero_le
  have hcol0 : μ.colLen c.2 ≤ μ.colLen 0 := μ.colLen_anti 0 c.2 c.2.zero_le
  rw [hookLength_def, armLength_def, legLength_def]
  omega

/-- No cell of `μ` has hook length `t ≥ μ.rowLen 0 + μ.colLen 0`. -/
theorem hookCount_eq_zero_of_gt {μ : YoungDiagram} {t : ℕ} (ht : μ.rowLen 0 + μ.colLen 0 ≤ t) :
    μ.hookCount t = 0 := by
  rw [hookCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro c hc
  rw [mem_hookCells] at hc
  have hlt := hookLength_lt_rowLen_zero_add_colLen_zero hc.1
  omega

/-- Summing `μ.hookCount t` over any range `Finset.range M` with `μ.rowLen 0 + μ.colLen 0 ≤ M`
recovers the total cell count `μ.card`. -/
theorem sum_hookCount_eq_card_of_le (μ : YoungDiagram) {M : ℕ}
    (hM : μ.rowLen 0 + μ.colLen 0 ≤ M) :
    ∑ t ∈ Finset.range M, μ.hookCount t = μ.card := by
  have hmaps : ∀ c ∈ μ.cells, μ.hookLength c ∈ Finset.range M := fun c hc ↦
    Finset.mem_range.mpr ((hookLength_lt_rowLen_zero_add_colLen_zero hc).trans_le hM)
  rw [YoungDiagram.card, Finset.card_eq_sum_card_fiberwise hmaps]
  rfl

/-- Summing `μ.hookCount t` over `Finset.range (μ.rowLen 0 + μ.colLen 0)` recovers `μ.card`. -/
theorem sum_hookCount_eq_card (μ : YoungDiagram) :
    ∑ t ∈ Finset.range (μ.rowLen 0 + μ.colLen 0), μ.hookCount t = μ.card :=
  μ.sum_hookCount_eq_card_of_le le_rfl

/-! ### Row-wise strict antitonicity and $\beta$-set characterization of `hookCount` -/

/-- Along any row `i` of `μ`, the hook length `j ↦ μ.hookLength (i, j)` is strictly decreasing on
`{j | j < μ.rowLen i}`. -/
theorem strictAntiOn_hookLength_row (μ : YoungDiagram) (i : ℕ) :
    StrictAntiOn (fun j ↦ μ.hookLength (i, j)) (Set.Iio (μ.rowLen i)) :=
  fun _ _ _ hj₂ hlt ↦ μ.hookLength_lt_hookLength_of_col_lt (mem_iff_lt_rowLen.mpr hj₂) hlt

/-- Along any row `i` of `μ`, the hook length `j ↦ μ.hookLength (i, j)` is injective on
`{j | j < μ.rowLen i}`. -/
theorem injOn_hookLength_row (μ : YoungDiagram) (i : ℕ) :
    Set.InjOn (fun j ↦ μ.hookLength (i, j)) (Set.Iio (μ.rowLen i)) :=
  (μ.strictAntiOn_hookLength_row i).injOn

/-- Each row of a Young diagram contains at most one cell of any given hook length. -/
theorem eq_of_hookLength_eq_row {μ : YoungDiagram} {i j₁ j₂ : ℕ}
    (h₁ : (i, j₁) ∈ μ) (h₂ : (i, j₂) ∈ μ)
    (heq : μ.hookLength (i, j₁) = μ.hookLength (i, j₂)) :
    j₁ = j₂ :=
  μ.injOn_hookLength_row i (mem_iff_lt_rowLen.mp h₁) (mem_iff_lt_rowLen.mp h₂) heq

/-- **Abacus / $\beta$-set characterization of hook-length multiplicity**: for every `t : ℕ`, the
number of cells of `μ` with hook length `t` equals the number of elements `h ∈ μ.betaSet`
satisfying `t ≤ h` and `h - t ∉ μ.betaSet`. -/
theorem hookCount_eq_card_betaSet_filter (μ : YoungDiagram) (t : ℕ) :
    μ.hookCount t = (μ.betaSet.filter fun h ↦ t ≤ h ∧ h - t ∉ μ.betaSet).card := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [hookCount_zero]
    symm
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro h hh
    simp only [Finset.mem_filter, Nat.sub_zero] at hh
    exact hh.2.2 hh.1
  · rw [hookCount_def]
    refine Finset.card_bij (fun c _ ↦ μ.firstColHook c.1) ?_ ?_ ?_
    · intro c hc
      rw [mem_hookCells] at hc
      refine Finset.mem_filter.mpr ⟨firstColHook_mem_betaSet (lt_colLen_zero_of_mem hc.1), ?_, ?_⟩
      · exact hc.2 ▸ hookLength_le_firstColHook hc.1
      · exact hc.2 ▸ firstColHook_sub_hookLength_notMem_betaSet hc.1
    · intro c₁ hc₁ c₂ hc₂ heq
      rw [mem_hookCells] at hc₁ hc₂
      have hi : c₁.1 = c₂.1 :=
        μ.injOn_firstColHook (lt_colLen_zero_of_mem hc₁.1) (lt_colLen_zero_of_mem hc₂.1) heq
      have hj : c₁.2 = c₂.2 := by
        have h₁ : (c₁.1, c₁.2) ∈ μ := hc₁.1
        have h₂ : (c₁.1, c₂.2) ∈ μ := hi ▸ hc₂.1
        have hlen : μ.hookLength (c₁.1, c₁.2) = μ.hookLength (c₁.1, c₂.2) := by
          rw [hc₁.2, ← hc₂.2, hi]
        exact eq_of_hookLength_eq_row h₁ h₂ hlen
      exact Prod.ext hi hj
    · intro h hh
      rw [Finset.mem_filter] at hh
      obtain ⟨hhβ, hle, hnot⟩ := hh
      obtain ⟨i, hi, rfl⟩ := mem_betaSet_iff.mp hhβ
      obtain ⟨j, hj, hlen⟩ := exists_lt_rowLen_hookLength_eq_of_sub_notMem_betaSet hi ht hle hnot
      exact ⟨(i, j), mem_hookCells.mpr ⟨mem_iff_lt_rowLen.mpr hj, hlen⟩, rfl⟩

/-! ### Row multiplicities and the general `(a, l)` column-fiber theorem -/

/-- The **row-length multiplicity** of `k` in a Young diagram `μ`: the number of non-empty rows of
`μ` having length `k`. -/
def rowMult (μ : YoungDiagram) (k : ℕ) : ℕ :=
  ((Finset.range (μ.colLen 0)).filter fun i ↦ μ.rowLen i = k).card

/-- Definitional formula for `YoungDiagram.rowMult`. -/
theorem rowMult_def (μ : YoungDiagram) (k : ℕ) :
    μ.rowMult k = ((Finset.range (μ.colLen 0)).filter fun i ↦ μ.rowLen i = k).card := by
  rfl

@[simp, grind =]
theorem rowMult_zero (μ : YoungDiagram) : μ.rowMult 0 = 0 := by
  rw [rowMult_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rw [Finset.mem_filter, Finset.mem_range] at hi
  have hpos : 0 < μ.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hi.1)
  omega

@[simp, grind =]
theorem rowMult_bot (k : ℕ) : (⊥ : YoungDiagram).rowMult k = 0 := by
  rw [rowMult_def, colLen_bot, Finset.range_zero, Finset.filter_empty, Finset.card_empty]

/-- `YoungDiagram.rowMult μ k` equals the multiplicity of `k` in the multiset of row lengths
`(μ.rowLens : Multiset ℕ)`. -/
theorem rowMult_eq_count_rowLens (μ : YoungDiagram) (k : ℕ) :
    μ.rowMult k = (μ.rowLens : Multiset ℕ).count k := by
  rw [Multiset.count_eq_card_filter_eq, card_filter_coe_rowLens, rowMult_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, eq_comm]

/-- No row of `μ` has length strictly exceeding `μ.rowLen 0`. -/
theorem rowMult_eq_zero_of_rowLen_zero_lt {μ : YoungDiagram} {k : ℕ} (hk : μ.rowLen 0 < k) :
    μ.rowMult k = 0 := by
  rw [rowMult_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rw [Finset.mem_filter] at hi
  have hle : μ.rowLen i ≤ μ.rowLen 0 := μ.rowLen_anti 0 i i.zero_le
  omega

/-- On the Young diagram of a partition `p`, `rowMult` coincides unconditionally with part
multiplicity `p.parts.count` for every `k : ℕ`. -/
@[simp, grind =]
theorem rowMult_ofPartition {n : ℕ} (p : n.Partition) (k : ℕ) :
    (ofPartition p).rowMult k = p.parts.count k := by
  rw [rowMult_eq_count_rowLens, rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]

/-- **Column-difference formula via row multiplicities**: for every `m, a : ℕ`, the drop in column
length `μ.colLen m - μ.colLen (m + a)` equals `∑ d ∈ Finset.Icc 1 a, μ.rowMult (m + d)`. -/
theorem colLen_sub_colLen_add_eq_sum_rowMult (μ : YoungDiagram) (m a : ℕ) :
    μ.colLen m - μ.colLen (m + a) = ∑ d ∈ Finset.Icc 1 a, μ.rowMult (m + d) := by
  have hset :
      Finset.Ico (μ.colLen (m + a)) (μ.colLen m) =
        (Finset.range (μ.colLen 0)).filter fun i ↦ m < μ.rowLen i ∧ μ.rowLen i ≤ m + a := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlo, hhi⟩
      have hmem : (i, m) ∈ μ := mem_iff_lt_colLen.mpr hhi
      have hnot : (i, m + a) ∉ μ := fun h ↦ (not_lt.mpr hlo) (mem_iff_lt_colLen.mp h)
      exact ⟨lt_colLen_zero_of_mem hmem, mem_iff_lt_rowLen.mp hmem,
        not_lt.mp (mt mem_iff_lt_rowLen.mpr hnot)⟩
    · rintro ⟨_, hlo, hhi⟩
      have hmem : (i, m) ∈ μ := mem_iff_lt_rowLen.mpr hlo
      have hnot : (i, m + a) ∉ μ := fun h ↦ (not_lt.mpr hhi) (mem_iff_lt_rowLen.mp h)
      exact ⟨not_lt.mp (mt mem_iff_lt_colLen.mpr hnot), mem_iff_lt_colLen.mp hmem⟩
  rw [← Nat.card_Ico (μ.colLen (m + a)) (μ.colLen m), hset]
  have hmaps :
      ∀ i ∈ (Finset.range (μ.colLen 0)).filter (fun i ↦ m < μ.rowLen i ∧ μ.rowLen i ≤ m + a),
        μ.rowLen i - m ∈ Finset.Icc 1 a := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_Icc]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_Icc] at hd
  rw [rowMult_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨hi0, hlo, _⟩, hsub⟩
    exact ⟨hi0, by omega⟩
  · rintro ⟨hi0, hrow⟩
    exact ⟨⟨hi0, by omega, by omega⟩, by omega⟩

/-- In any fixed column `m`, there is at most one row `i` with `(i, m) ∈ μ.armLegCells a l`. -/
theorem eq_of_mem_armLegCells_col {μ : YoungDiagram} {a l m i₁ i₂ : ℕ}
    (h₁ : (i₁, m) ∈ μ.armLegCells a l) (h₂ : (i₂, m) ∈ μ.armLegCells a l) :
    i₁ = i₂ := by
  rw [mem_armLegCells] at h₁ h₂
  have hcol₁ : i₁ < μ.colLen m := mem_iff_lt_colLen.mp h₁.1
  have hcol₂ : i₂ < μ.colLen m := mem_iff_lt_colLen.mp h₂.1
  have hl₁ := h₁.2.2
  have hl₂ := h₂.2.2
  rw [legLength_def] at hl₁ hl₂
  dsimp only at hl₁ hl₂
  omega

/-- **General `(a, l)` column-fiber criterion**: column `m` of `μ` contains a cell of arm length `a`
and leg length `l` if and only if
`∑ d ∈ Finset.Icc 1 a, μ.rowMult (m + d) ≤ l ∧ l < ∑ d ∈ Finset.Icc 1 (a + 1), μ.rowMult (m + d)`.
-/
theorem exists_mem_armLegCells_iff (μ : YoungDiagram) (a l m : ℕ) :
    (∃ i, (i, m) ∈ μ.armLegCells a l) ↔
      ∑ d ∈ Finset.Icc 1 a, μ.rowMult (m + d) ≤ l ∧
        l < ∑ d ∈ Finset.Icc 1 (a + 1), μ.rowMult (m + d) := by
  rw [← colLen_sub_colLen_add_eq_sum_rowMult μ m a,
    ← colLen_sub_colLen_add_eq_sum_rowMult μ m (a + 1)]
  have hAB : μ.colLen (m + (a + 1)) ≤ μ.colLen (m + a) :=
    μ.colLen_anti (m + a) (m + (a + 1)) (by omega)
  have hAC : μ.colLen (m + a) ≤ μ.colLen m :=
    μ.colLen_anti m (m + a) (Nat.le_add_right m a)
  constructor
  · rintro ⟨i, hi⟩
    rw [mem_armLegCells] at hi
    obtain ⟨hmem, harm, hleg⟩ := hi
    have hrow : m < μ.rowLen i := mem_iff_lt_rowLen.mp hmem
    have hcol : i < μ.colLen m := mem_iff_lt_colLen.mp hmem
    rw [armLength_def] at harm
    rw [legLength_def] at hleg
    dsimp only at harm hleg
    have hrow_eq : μ.rowLen i = m + a + 1 := by omega
    have hiA : i < μ.colLen (m + a) :=
      mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))
    have hiB : μ.colLen (m + (a + 1)) ≤ i := by
      have hnot : (i, m + (a + 1)) ∉ μ := fun h ↦ by
        have := mem_iff_lt_rowLen.mp h
        omega
      exact not_lt.mp (mt mem_iff_lt_colLen.mpr hnot)
    omega
  · rintro ⟨hlo, hhi⟩
    set i := μ.colLen m - 1 - l
    have hlC : l < μ.colLen m := by omega
    have hiC : i < μ.colLen m := by omega
    have hiA : i < μ.colLen (m + a) := by omega
    have hiB : μ.colLen (m + (a + 1)) ≤ i := by omega
    have hmem : (i, m) ∈ μ := mem_iff_lt_colLen.mpr hiC
    have hmemA : (i, m + a) ∈ μ := mem_iff_lt_colLen.mpr hiA
    have hnotB : (i, m + (a + 1)) ∉ μ := fun h ↦ (not_lt.mpr hiB) (mem_iff_lt_colLen.mp h)
    have hrowA : m + a < μ.rowLen i := mem_iff_lt_rowLen.mp hmemA
    have hrowB : μ.rowLen i ≤ m + (a + 1) := not_lt.mp (mt mem_iff_lt_rowLen.mpr hnotB)
    refine ⟨i, mem_armLegCells.mpr ⟨hmem, ?_, ?_⟩⟩
    · rw [armLength_def]
      dsimp only
      omega
    · rw [legLength_def]
      dsimp only
      omega

/-- **General `(a, l)` row-multiplicity counting formula**: for any column bound `M ≥ μ.rowLen 0`,
the number of cells of `μ` with arm length `a` and leg length `l` equals the number of columns
`m < M` satisfying
`∑ d ∈ Finset.Icc 1 a, μ.rowMult (m + d) ≤ l ∧ l < ∑ d ∈ Finset.Icc 1 (a + 1), μ.rowMult (m + d)`.
-/
theorem card_armLegCells_eq_card_filter (μ : YoungDiagram) (a l : ℕ) {M : ℕ}
    (hM : μ.rowLen 0 ≤ M) :
    (μ.armLegCells a l).card =
      ((Finset.range M).filter fun m ↦
        ∑ d ∈ Finset.Icc 1 a, μ.rowMult (m + d) ≤ l ∧
          l < ∑ d ∈ Finset.Icc 1 (a + 1), μ.rowMult (m + d)).card := by
  refine Finset.card_bij (fun c _ ↦ c.2) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter, Finset.mem_range]
    have hmem := (mem_armLegCells.mp hc).1
    have hm : c.2 < M :=
      ((mem_iff_lt_rowLen.mp hmem).trans_le (μ.rowLen_anti 0 c.1 c.1.zero_le)).trans_le hM
    exact ⟨hm, (exists_mem_armLegCells_iff μ a l c.2).mp ⟨c.1, hc⟩⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    have hi : c₁.1 = c₂.1 :=
      eq_of_mem_armLegCells_col hc₁ (heq.symm ▸ hc₂)
    exact Prod.ext hi heq
  · intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨i, hi⟩ := (exists_mem_armLegCells_iff μ a l m).mpr hm.2
    exact ⟨(i, m), hi, rfl⟩

/-! ### Small-hook row-multiplicity formulas (`t = 1, 2, 3`) on `YoungDiagram` -/

private theorem sum_Icc_one_zero (f : ℕ → ℕ) : ∑ d ∈ Finset.Icc 1 0, f d = 0 := by
  simp

private theorem sum_Icc_one_one (f : ℕ → ℕ) : ∑ d ∈ Finset.Icc 1 1, f d = f 1 := by
  simp

private theorem sum_Icc_one_two (f : ℕ → ℕ) : ∑ d ∈ Finset.Icc 1 2, f d = f 1 + f 2 := by
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by omega)]

private theorem sum_Icc_one_three (f : ℕ → ℕ) :
    ∑ d ∈ Finset.Icc 1 3, f d = f 1 + f 2 + f 3 := by
  rw [show Finset.Icc 1 3 = insert 1 {2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by omega), add_assoc]

/-- Row-multiplicity formula for `μ.hookCount 1` over any range `M ≥ μ.rowLen 0`. -/
theorem hookCount_one_eq_card_filter (μ : YoungDiagram) {M : ℕ} (hM : μ.rowLen 0 ≤ M) :
    μ.hookCount 1 = ((Finset.range M).filter fun m ↦ 1 ≤ μ.rowMult (m + 1)).card := by
  rw [hookCount_eq_sum_card_armLegCells, Finset.sum_range_one,
    card_armLegCells_eq_card_filter μ 0 0 hM]
  refine congrArg Finset.card ?_
  ext m
  simp only [Nat.reduceAdd, Finset.mem_filter, Finset.mem_range, sum_Icc_one_zero, sum_Icc_one_one]
  omega

/-- Row-multiplicity formula for `μ.hookCount 2` over any range `M ≥ μ.rowLen 0`. -/
theorem hookCount_two_eq_card_filter (μ : YoungDiagram) {M : ℕ} (hM : μ.rowLen 0 ≤ M) :
    μ.hookCount 2 =
      ((Finset.range M).filter fun m ↦ 1 ≤ μ.rowMult (m + 2) ∧ μ.rowMult (m + 1) = 0).card +
        ((Finset.range M).filter fun m ↦ 2 ≤ μ.rowMult (m + 1)).card := by
  rw [hookCount_eq_sum_card_armLegCells, Finset.sum_range_succ, Finset.sum_range_one, add_comm]
  rw [card_armLegCells_eq_card_filter μ 1 0 hM, card_armLegCells_eq_card_filter μ 0 1 hM]
  refine congrArg₂ (· + ·) (congrArg Finset.card ?_) (congrArg Finset.card ?_)
  · ext m
    simp only [Nat.reduceAdd, Finset.mem_filter, Finset.mem_range, sum_Icc_one_one, sum_Icc_one_two]
    omega
  · ext m
    simp only [Nat.reduceAdd, Finset.mem_filter, Finset.mem_range, sum_Icc_one_zero,
      sum_Icc_one_one]
    omega

/-- Row-multiplicity formula for `μ.hookCount 3` (three arm–leg summands) over any range
`M ≥ μ.rowLen 0`. -/
theorem hookCount_three_eq_card_filter (μ : YoungDiagram) {M : ℕ} (hM : μ.rowLen 0 ≤ M) :
    μ.hookCount 3 =
      ((Finset.range M).filter fun m ↦
          1 ≤ μ.rowMult (m + 3) ∧ μ.rowMult (m + 2) = 0 ∧ μ.rowMult (m + 1) = 0).card +
        ((Finset.range M).filter fun m ↦
          (1 ≤ μ.rowMult (m + 2) ∧ μ.rowMult (m + 1) = 1) ∨
            (2 ≤ μ.rowMult (m + 2) ∧ μ.rowMult (m + 1) = 0)).card +
        ((Finset.range M).filter fun m ↦ 3 ≤ μ.rowMult (m + 1)).card := by
  rw [hookCount_eq_sum_card_armLegCells, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  rw [card_armLegCells_eq_card_filter μ 0 2 hM, card_armLegCells_eq_card_filter μ 1 1 hM,
    card_armLegCells_eq_card_filter μ 2 0 hM]
  have h20 :
      ((Finset.range M).filter fun m ↦
          ∑ d ∈ Finset.Icc 1 2, μ.rowMult (m + d) ≤ 0 ∧
            0 < ∑ d ∈ Finset.Icc 1 (2 + 1), μ.rowMult (m + d)).card =
        ((Finset.range M).filter fun m ↦
          1 ≤ μ.rowMult (m + 3) ∧ μ.rowMult (m + 2) = 0 ∧ μ.rowMult (m + 1) = 0).card := by
    refine congrArg Finset.card ?_
    ext m
    simp only [Nat.reduceAdd, Finset.mem_filter, Finset.mem_range, sum_Icc_one_two,
      sum_Icc_one_three]
    omega
  have h11 :
      ((Finset.range M).filter fun m ↦
          ∑ d ∈ Finset.Icc 1 1, μ.rowMult (m + d) ≤ 1 ∧
            1 < ∑ d ∈ Finset.Icc 1 (1 + 1), μ.rowMult (m + d)).card =
        ((Finset.range M).filter fun m ↦
          (1 ≤ μ.rowMult (m + 2) ∧ μ.rowMult (m + 1) = 1) ∨
            (2 ≤ μ.rowMult (m + 2) ∧ μ.rowMult (m + 1) = 0)).card := by
    refine congrArg Finset.card ?_
    ext m
    simp only [Nat.reduceAdd, Finset.mem_filter, Finset.mem_range, sum_Icc_one_one, sum_Icc_one_two]
    omega
  have h02 :
      ((Finset.range M).filter fun m ↦
          ∑ d ∈ Finset.Icc 1 0, μ.rowMult (m + d) ≤ 2 ∧
            2 < ∑ d ∈ Finset.Icc 1 (0 + 1), μ.rowMult (m + d)).card =
        ((Finset.range M).filter fun m ↦ 3 ≤ μ.rowMult (m + 1)).card := by
    refine congrArg Finset.card ?_
    ext m
    simp only [Nat.reduceAdd, Finset.mem_filter, Finset.mem_range, sum_Icc_one_zero,
      sum_Icc_one_one]
    omega
  rw [h20, h11, h02]
  omega

/-- Four-summand row-multiplicity formula for `μ.hookCount 3`, splitting the `(a, l) = (1, 1)`
fiber into its two disjoint multiplicity patterns. -/
theorem hookCount_three_eq_card_filter_four (μ : YoungDiagram) {M : ℕ} (hM : μ.rowLen 0 ≤ M) :
    μ.hookCount 3 =
      ((Finset.range M).filter fun m ↦
          1 ≤ μ.rowMult (m + 3) ∧ μ.rowMult (m + 2) = 0 ∧ μ.rowMult (m + 1) = 0).card +
        ((Finset.range M).filter fun m ↦
          1 ≤ μ.rowMult (m + 2) ∧ μ.rowMult (m + 1) = 1).card +
        ((Finset.range M).filter fun m ↦
          2 ≤ μ.rowMult (m + 2) ∧ μ.rowMult (m + 1) = 0).card +
        ((Finset.range M).filter fun m ↦ 3 ≤ μ.rowMult (m + 1)).card := by
  rw [hookCount_three_eq_card_filter μ hM]
  have hsplit :
      ((Finset.range M).filter fun m ↦
          (1 ≤ μ.rowMult (m + 2) ∧ μ.rowMult (m + 1) = 1) ∨
            (2 ≤ μ.rowMult (m + 2) ∧ μ.rowMult (m + 1) = 0)).card =
        ((Finset.range M).filter fun m ↦
            1 ≤ μ.rowMult (m + 2) ∧ μ.rowMult (m + 1) = 1).card +
          ((Finset.range M).filter fun m ↦
            2 ≤ μ.rowMult (m + 2) ∧ μ.rowMult (m + 1) = 0).card := by
    rw [Finset.filter_or, Finset.card_union_of_disjoint]
    refine Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ ?_
    rw [Finset.mem_filter] at hm₁ hm₂
    omega
  rw [hsplit]
  omega

end YoungDiagram

/-! ### Hook-length multiplicities and part-multiplicity formulas on `Nat.Partition` -/

namespace Nat.Partition

/-- The **hook-length multiplicity** of `t` in an integer partition `p`: the number of cells of
`YoungDiagram.ofPartition p` having hook length `t`. -/
def hookCount {n : ℕ} (p : n.Partition) (t : ℕ) : ℕ :=
  (YoungDiagram.ofPartition p).hookCount t

/-- Definitional formula for `Nat.Partition.hookCount`. -/
theorem hookCount_def {n : ℕ} (p : n.Partition) (t : ℕ) :
    p.hookCount t = (YoungDiagram.ofPartition p).hookCount t := by
  rfl

@[simp, grind =]
theorem hookCount_zero {n : ℕ} (p : n.Partition) : p.hookCount 0 = 0 := by
  rw [hookCount_def, YoungDiagram.hookCount_zero]

@[simp, grind =]
theorem hookCount_of_zero (p : (0 : ℕ).Partition) (t : ℕ) : p.hookCount t = 0 := by
  have hbot : YoungDiagram.ofPartition p = ⊥ := by
    rw [← YoungDiagram.colLen_zero_eq_zero_iff, YoungDiagram.colLen_zero_ofPartition,
      partition_zero_parts, Multiset.card_zero]
  rw [hookCount_def, hbot, YoungDiagram.hookCount_bot]

@[simp, grind =]
theorem hookCount_conjugate {n : ℕ} (p : n.Partition) (t : ℕ) :
    p.conjugate.hookCount t = p.hookCount t := by
  rw [hookCount_def, hookCount_def, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.hookCount_transpose]

/-- Summing `p.hookCount t` over `0 ≤ t ≤ n` recovers `n`. -/
theorem sum_hookCount_eq {n : ℕ} (p : n.Partition) :
    ∑ t ∈ Finset.range (n + 1), p.hookCount t = n := by
  have hbound :
      (YoungDiagram.ofPartition p).rowLen 0 + (YoungDiagram.ofPartition p).colLen 0 ≤ n + 1 := by
    have h := (YoungDiagram.ofPartition p).rowLen_zero_add_colLen_zero_le
    rwa [YoungDiagram.card_ofPartition] at h
  have hsum := (YoungDiagram.ofPartition p).sum_hookCount_eq_card_of_le hbound
  rwa [YoungDiagram.card_ofPartition] at hsum

/-- **Abacus / $\beta$-set characterization of partition hook-length multiplicity**: for every
`t : ℕ`, `p.hookCount t = (p.betaSet.filter fun h ↦ t ≤ h ∧ h - t ∉ p.betaSet).card`. -/
theorem hookCount_eq_card_betaSet_filter {n : ℕ} (p : n.Partition) (t : ℕ) :
    p.hookCount t = (p.betaSet.filter fun h ↦ t ≤ h ∧ h - t ∉ p.betaSet).card := by
  rw [hookCount_def, betaSet_def, YoungDiagram.hookCount_eq_card_betaSet_filter]

private theorem rowLen_zero_ofPartition_le {n : ℕ} (p : n.Partition) :
    (YoungDiagram.ofPartition p).rowLen 0 ≤ n := by
  rw [← largestPart_eq_rowLen_zero]
  exact p.largestPart_le

/-- Part-multiplicity formula for `p.hookCount 1` over any bound `M ≥ n`. -/
theorem hookCount_one_eq_card_filter {n : ℕ} (p : n.Partition) {M : ℕ} (hM : n ≤ M) :
    p.hookCount 1 = ((Finset.range M).filter fun m ↦ 1 ≤ p.parts.count (m + 1)).card := by
  rw [hookCount_def,
    YoungDiagram.hookCount_one_eq_card_filter _ ((rowLen_zero_ofPartition_le p).trans hM)]
  simp only [YoungDiagram.rowMult_ofPartition]

/-- The number of cells of hook length `1` (corners) in an integer partition `p` equals its number
of distinct part sizes `p.numDistinctParts`. -/
theorem hookCount_one_eq_numDistinctParts {n : ℕ} (p : n.Partition) :
    p.hookCount 1 = p.numDistinctParts := by
  rw [hookCount_one_eq_card_filter p le_rfl, numDistinctParts_def]
  refine Finset.card_bij (fun m _ ↦ m + 1) ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter] at hm
    exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
  · intro m₁ _ m₂ _ heq
    exact Nat.succ.inj heq
  · intro k hk
    have hmem : k ∈ p.parts := Multiset.mem_toFinset.mp hk
    have hpos : 0 < k := p.parts_pos hmem
    have hle : k ≤ n := p.le_of_mem_parts hmem
    have hcnt : 1 ≤ p.parts.count k := Multiset.count_pos.mpr hmem
    refine ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    rwa [Nat.sub_add_cancel hpos]

/-- Part-multiplicity formula for `p.hookCount 2` over any bound `M ≥ n`. -/
theorem hookCount_two_eq_card_filter {n : ℕ} (p : n.Partition) {M : ℕ} (hM : n ≤ M) :
    p.hookCount 2 =
      ((Finset.range M).filter fun m ↦
          1 ≤ p.parts.count (m + 2) ∧ p.parts.count (m + 1) = 0).card +
        ((Finset.range M).filter fun m ↦ 2 ≤ p.parts.count (m + 1)).card := by
  rw [hookCount_def,
    YoungDiagram.hookCount_two_eq_card_filter _ ((rowLen_zero_ofPartition_le p).trans hM)]
  simp only [YoungDiagram.rowMult_ofPartition]

/-- Part-multiplicity formula for `p.hookCount 3` (three arm–leg summands) over any bound
`M ≥ n`. -/
theorem hookCount_three_eq_card_filter {n : ℕ} (p : n.Partition) {M : ℕ} (hM : n ≤ M) :
    p.hookCount 3 =
      ((Finset.range M).filter fun m ↦
          1 ≤ p.parts.count (m + 3) ∧ p.parts.count (m + 2) = 0 ∧ p.parts.count (m + 1) = 0).card +
        ((Finset.range M).filter fun m ↦
          (1 ≤ p.parts.count (m + 2) ∧ p.parts.count (m + 1) = 1) ∨
            (2 ≤ p.parts.count (m + 2) ∧ p.parts.count (m + 1) = 0)).card +
        ((Finset.range M).filter fun m ↦ 3 ≤ p.parts.count (m + 1)).card := by
  rw [hookCount_def,
    YoungDiagram.hookCount_three_eq_card_filter _ ((rowLen_zero_ofPartition_le p).trans hM)]
  simp only [YoungDiagram.rowMult_ofPartition]

/-- Four-summand part-multiplicity formula for `p.hookCount 3` over any bound `M ≥ n`, splitting the
`(a, l) = (1, 1)` term into its two disjoint multiplicity patterns. -/
theorem hookCount_three_eq_card_filter_four {n : ℕ} (p : n.Partition) {M : ℕ} (hM : n ≤ M) :
    p.hookCount 3 =
      ((Finset.range M).filter fun m ↦
          1 ≤ p.parts.count (m + 3) ∧ p.parts.count (m + 2) = 0 ∧ p.parts.count (m + 1) = 0).card +
        ((Finset.range M).filter fun m ↦
          1 ≤ p.parts.count (m + 2) ∧ p.parts.count (m + 1) = 1).card +
        ((Finset.range M).filter fun m ↦
          2 ≤ p.parts.count (m + 2) ∧ p.parts.count (m + 1) = 0).card +
        ((Finset.range M).filter fun m ↦ 3 ≤ p.parts.count (m + 1)).card := by
  rw [hookCount_def,
    YoungDiagram.hookCount_three_eq_card_filter_four _ ((rowLen_zero_ofPartition_le p).trans hM)]
  simp only [YoungDiagram.rowMult_ofPartition]

/-! ### Concrete nontrivial witnesses -/

/-- Concrete hook-length multiplicity evaluations on the staircase partition `(3, 2, 1) ⊢ 6`
(which is a `2`-core with hook-length counts `3, 0, 2, 0, 1` for `t = 1, 2, 3, 4, 5`) and the
`2 × 2` square partition `(2, 2) ⊢ 4` (with hook-length counts `1, 2, 1, 0` for `t = 1, 2, 3, 4`
and symmetric arm–leg fibers `|(1, 0)| = |(0, 1)| = 1`). -/
theorem hookCount_witnesses :
    (∃ p : (6 : ℕ).Partition,
      p.hookCount 1 = 3 ∧ p.hookCount 2 = 0 ∧ p.hookCount 3 = 2 ∧
        p.hookCount 4 = 0 ∧ p.hookCount 5 = 1) ∧
    (∃ q : (4 : ℕ).Partition,
      q.hookCount 1 = 1 ∧ q.hookCount 2 = 2 ∧ q.hookCount 3 = 1 ∧ q.hookCount 4 = 0 ∧
        ((YoungDiagram.ofPartition q).armLegCells 1 0).card = 1 ∧
        ((YoungDiagram.ofPartition q).armLegCells 0 1).card = 1) := by
  let p : (6 : ℕ).Partition :=
    { parts := {3, 2, 1}
      parts_pos := by intro a ha; simp at ha; omega
      parts_sum := by decide }
  let q : (4 : ℕ).Partition :=
    { parts := {2, 2}
      parts_pos := by intro a ha; simp at ha; omega
      parts_sum := by decide }
  have hpβ : p.betaSet = {5, 3, 1} := by
    have hsort : p.parts.sort (· ≥ ·) = [3, 2, 1] := by
      change (([3, 2, 1] : List ℕ) : Multiset ℕ).sort (· ≥ ·) = [3, 2, 1]
      rw [Multiset.coe_sort]
      exact List.mergeSort_eq_self _ (by decide)
    have hcol : (YoungDiagram.ofPartition p).colLen 0 = 3 := by
      rw [YoungDiagram.colLen_zero_ofPartition]
      decide
    have h0 : (YoungDiagram.ofPartition p).firstColHook 0 = 5 := by
      rw [YoungDiagram.firstColHook_eq_rowLen_add (by omega), YoungDiagram.rowLen_ofPartition,
        hsort, hcol]
      rfl
    have h1 : (YoungDiagram.ofPartition p).firstColHook 1 = 3 := by
      rw [YoungDiagram.firstColHook_eq_rowLen_add (by omega), YoungDiagram.rowLen_ofPartition,
        hsort, hcol]
      rfl
    have h2 : (YoungDiagram.ofPartition p).firstColHook 2 = 1 := by
      rw [YoungDiagram.firstColHook_eq_rowLen_add (by omega), YoungDiagram.rowLen_ofPartition,
        hsort, hcol]
      rfl
    rw [betaSet_def, YoungDiagram.betaSet_def, hcol,
      show Finset.range 3 = {0, 1, 2} by decide, Finset.image_insert, Finset.image_insert,
      Finset.image_singleton, h0, h1, h2]
  have hqβ : q.betaSet = {3, 2} := by
    have hsort : q.parts.sort (· ≥ ·) = [2, 2] := by
      change (([2, 2] : List ℕ) : Multiset ℕ).sort (· ≥ ·) = [2, 2]
      rw [Multiset.coe_sort]
      exact List.mergeSort_eq_self _ (by decide)
    have hcol : (YoungDiagram.ofPartition q).colLen 0 = 2 := by
      rw [YoungDiagram.colLen_zero_ofPartition]
      decide
    have h0 : (YoungDiagram.ofPartition q).firstColHook 0 = 3 := by
      rw [YoungDiagram.firstColHook_eq_rowLen_add (by omega), YoungDiagram.rowLen_ofPartition,
        hsort, hcol]
      rfl
    have h1 : (YoungDiagram.ofPartition q).firstColHook 1 = 2 := by
      rw [YoungDiagram.firstColHook_eq_rowLen_add (by omega), YoungDiagram.rowLen_ofPartition,
        hsort, hcol]
      rfl
    rw [betaSet_def, YoungDiagram.betaSet_def, hcol,
      show Finset.range 2 = {0, 1} by decide, Finset.image_insert, Finset.image_singleton, h0, h1]
  refine ⟨⟨p, ?_, ?_, ?_, ?_, ?_⟩, ⟨q, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hookCount_one_eq_card_filter p le_rfl]; decide
  · rw [hookCount_two_eq_card_filter p le_rfl]; decide
  · rw [hookCount_three_eq_card_filter p le_rfl]; decide
  · rw [hookCount_eq_card_betaSet_filter, hpβ]; decide
  · rw [hookCount_eq_card_betaSet_filter, hpβ]; decide
  · rw [hookCount_one_eq_card_filter q le_rfl]; decide
  · rw [hookCount_two_eq_card_filter q le_rfl]; decide
  · rw [hookCount_three_eq_card_filter q le_rfl]; decide
  · rw [hookCount_eq_card_betaSet_filter, hqβ]; decide
  · rw [YoungDiagram.card_armLegCells_eq_card_filter _ 1 0 (rowLen_zero_ofPartition_le q)]
    simp only [YoungDiagram.rowMult_ofPartition]
    decide
  · rw [YoungDiagram.card_armLegCells_eq_card_filter _ 0 1 (rowLen_zero_ofPartition_le q)]
    simp only [YoungDiagram.rowMult_ofPartition]
    decide

end Nat.Partition
