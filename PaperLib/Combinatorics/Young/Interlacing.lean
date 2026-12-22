module

public import Mathlib.Data.ENat.Lattice
public import TauCeti.Combinatorics.Young.Interlacing
import TauCeti.Combinatorics.Young.VerticalStrip
public import TauCeti.Combinatorics.Young.Addable
public import PaperLib.Combinatorics.Young.HookMultiplicity

/-!
# Column-Difference Characterizations and Energy of Interlacing Young Diagrams

This module develops the column-length theory of interlacing Young diagrams
(`YoungDiagram.InterlacedBy`), column-prefix energies, alternating column-difference indices, and
interlacing-preserving single-box column increments. All results are proved under standard Lean
axioms.

1. **Column-length characterization of interlacing and size difference**: proves
   `PaperLib.YoungDiagram.interlacedBy_iff_colLen` (`μ.InterlacedBy ν ↔ ∀ k, ν.colLen k ≤
   μ.colLen k ∧ μ.colLen k ≤ ν.colLen k + 1`), bounds `InterlacedBy.colLen_le` and
   `InterlacedBy.colLen_sub_le_one`, and establishes the column-difference cardinality identity
   `InterlacedBy.card_sub_eq_sum_colLen_sub` (and `card_sub_eq_sum_colLen_sub_of_le`).
2. **Column-prefix energy (`PaperLib.YoungDiagram.colPrefixSum`)**: defines
   `colPrefixSum μ k = ∑ l ∈ Finset.range k, μ.colLen l`, proves boundary, step, monotonicity,
   stabilization (`colPrefixSum_eq_card_of_rowLen_zero_le`), dual row-truncation identities
   (`colPrefixSum_eq_sum_min_rowLen` and `colPrefixSum_eq_sum_min_rowLen_of_le`), and discrete
   second-difference identities equating `(E_k - E_{k-1}) - (E_{k+1} - E_k)` to `μ.rowMult k`
   (`colPrefixSum_secondDiff_eq_rowMult` and `colPrefixSum_succ_secondDiff_eq_rowMult`).
3. **Alternating column-difference indices (`interlacedUpIndex`, `interlacedDownIndex`)**: defines
   the upward column-coincidence index `interlacedUpIndex μ ν : ℕ` and downward column-strictness
   index `interlacedDownIndex μ ν : ℕ∞`, proving coincidence/strictness characterizations,
   `InterlacedBy.interlacedDownIndex_eq_top_iff`, prefix equalities, and unconditional column
   addability at both indices (`InterlacedBy.addable_interlacedUpIndex` and
   `InterlacedBy.addable_of_interlacedDownIndex_eq_coe`).
4. **Single-box column increment (`PaperLib.YoungDiagram.incrementCol`) and interlacing**:
   defines `incrementCol μ k` by adding `(μ.colLen k, k)` when `k = 0 ∨ μ.colLen k < μ.colLen (k-1)`
   (and leaving `μ` unchanged otherwise), computes its column lengths, row lengths, cardinality,
   and `rowMult` update rules, and proves upward and downward preservation of interlacing
   (`InterlacedBy.incrementCol_interlacedBy` and `InterlacedBy.interlacedBy_incrementCol`).

## Main definitions

- `PaperLib.YoungDiagram.colPrefixSum`: the `k`-column partial sum of column lengths.
- `PaperLib.YoungDiagram.interlacedUpIndex`: least `k : ℕ` with `μ.colLen k = ν.colLen k`.
- `PaperLib.YoungDiagram.interlacedDownIndex`: infimum in `ℕ∞` of `k` with
  `ν.colLen k < μ.colLen k`.
- `PaperLib.YoungDiagram.incrementCol`: adds `(μ.colLen k, k)` when column-addable.

## Main results

- `PaperLib.YoungDiagram.interlacedBy_iff_colLen`, `PaperLib.YoungDiagram.InterlacedBy.colLen_le`,
  `PaperLib.YoungDiagram.InterlacedBy.colLen_sub_le_one`,
  `PaperLib.YoungDiagram.InterlacedBy.card_sub_eq_sum_colLen_sub_of_le`,
  `PaperLib.YoungDiagram.InterlacedBy.card_sub_eq_sum_colLen_sub`: column-length characterization
  and column-difference size formula for `YoungDiagram.InterlacedBy`.
- `PaperLib.YoungDiagram.colPrefixSum_eq_card_of_rowLen_zero_le`,
  `PaperLib.YoungDiagram.colPrefixSum_eq_sum_min_rowLen`,
  `PaperLib.YoungDiagram.colPrefixSum_secondDiff_eq_rowMult`: stabilization, dual row-truncation,
  and discrete second-difference identities for `colPrefixSum`.
- `PaperLib.YoungDiagram.colLen_interlacedUpIndex`,
  `PaperLib.YoungDiagram.InterlacedBy.addable_interlacedUpIndex`,
  `PaperLib.YoungDiagram.InterlacedBy.interlacedDownIndex_eq_top_iff`,
  `PaperLib.YoungDiagram.InterlacedBy.addable_of_interlacedDownIndex_eq_coe`: properties of
  `interlacedUpIndex` and `interlacedDownIndex`.
- `PaperLib.YoungDiagram.isAddable_colLen_iff`, `PaperLib.YoungDiagram.colLen_incrementCol`,
  `PaperLib.YoungDiagram.rowMult_incrementCol`,
  `PaperLib.YoungDiagram.InterlacedBy.incrementCol_interlacedBy`,
  `PaperLib.YoungDiagram.InterlacedBy.interlacedBy_incrementCol`: addability, update formulas, and
  preservation of interlacing under `incrementCol`.

## References

- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford Univ. Press, 1995,
  doi:10.1093/oso/9780198534891.001.0001.
- W. Fulton, *Young Tableaux*, Cambridge Univ. Press, 1997, doi:10.1017/cbo9780511626241.
- D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. **34**
  (1970), no. 3, 709–727, doi:10.2140/pjm.1970.34.709.
- A. Nakayashiki and Y. Yamada, *Kostka polynomials and energy functions in solvable lattice
  models*, Selecta Math. (N.S.) **3** (1997), no. 4, 547–599, doi:10.1007/s000290050020.
* Matteo Mucciconi, Makiko Sasada, Tomohiro Sasamoto, Hayate Suda, *Relationships between two
  linearizations of the box-ball system : Kerov-Kirillov-Reshetikhin bijection and slot
  configuration*, arXiv:2301.00132 (2023) (source licensed under CC BY 4.0).

## Tags

Young diagram, interlacing, horizontal strip, column length, Pieri rule
-/

public section

namespace PaperLib.YoungDiagram

/-! ### Column-length characterization of interlacing -/

/-- A column past the top row length of a Young diagram is empty. -/
private theorem colLen_eq_zero_of_rowLen_zero_le {μ : YoungDiagram} {k : ℕ}
    (hk : μ.rowLen 0 ≤ k) : μ.colLen k = 0 := by
  rw [← μ.rowLen_transpose]
  exact YoungDiagram.rowLen_eq_zero_iff.mpr
    (by simpa only [YoungDiagram.colLen_transpose] using hk)

/-- Two Young diagrams are equal as soon as all their column lengths agree. -/
private theorem eq_of_forall_colLen_eq {μ ν : YoungDiagram}
    (h : ∀ k, μ.colLen k = ν.colLen k) : μ = ν := by
  refine YoungDiagram.transpose_eq_iff.mp (YoungDiagram.rowLen_injective (funext fun k ↦ ?_))
  simpa only [YoungDiagram.rowLen_transpose] using h k

/-- The cell count of `μ` equals the sum of its column lengths over any range `K ≥ μ.rowLen 0`. -/
private theorem card_eq_sum_range_colLen (μ : YoungDiagram) {K : ℕ} (hK : μ.rowLen 0 ≤ K) :
    μ.card = ∑ k ∈ Finset.range K, μ.colLen k := by
  rw [← μ.card_transpose, μ.transpose.card_eq_sum_range_rowLen (by simpa using hK)]
  exact Finset.sum_congr rfl fun k _ ↦ μ.rowLen_transpose k

/-- **Column-length characterization of interlacing.** A Young diagram `μ` is interlaced by `ν`
(`μ₀ ≥ ν₀ ≥ μ₁ ≥ ν₁ ≥ ⋯`) if and only if in every column `k`,
`ν.colLen k ≤ μ.colLen k ∧ μ.colLen k ≤ ν.colLen k + 1`. -/
theorem interlacedBy_iff_colLen {μ ν : YoungDiagram} :
    μ.InterlacedBy ν ↔ ∀ k, ν.colLen k ≤ μ.colLen k ∧ μ.colLen k ≤ ν.colLen k + 1 := by
  have htr : μ.InterlacedBy ν ↔ μ.transpose.IsVerticalStrip ν.transpose := by
    rw [YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose,
      YoungDiagram.transpose_transpose, YoungDiagram.transpose_transpose]
  rw [htr, YoungDiagram.isVerticalStrip_iff]
  simp only [YoungDiagram.rowLen_transpose]

/-- If `μ` is interlaced by `ν`, every column of `ν` is at most as long as the corresponding
column of `μ`. -/
theorem InterlacedBy.colLen_le {μ ν : YoungDiagram} (h : μ.InterlacedBy ν) (k : ℕ) :
    ν.colLen k ≤ μ.colLen k :=
  (interlacedBy_iff_colLen.mp h k).1

/-- If `μ` is interlaced by `ν`, every column-length difference `μ.colLen k - ν.colLen k` is at
most `1`. -/
theorem InterlacedBy.colLen_sub_le_one {μ ν : YoungDiagram} (h : μ.InterlacedBy ν) (k : ℕ) :
    μ.colLen k - ν.colLen k ≤ 1 := by
  have hhi := h.colLen_le_colLen_add_one k
  omega

/-- If `μ` is interlaced by `ν`, then `μ.card - ν.card` equals the sum of column-length differences
`μ.colLen k - ν.colLen k` over any column bound `K ≥ μ.rowLen 0`. -/
theorem InterlacedBy.card_sub_eq_sum_colLen_sub_of_le {μ ν : YoungDiagram}
    (h : μ.InterlacedBy ν) {K : ℕ} (hK : μ.rowLen 0 ≤ K) :
    μ.card - ν.card = ∑ k ∈ Finset.range K, (μ.colLen k - ν.colLen k) := by
  have hνK : ν.rowLen 0 ≤ K := (h.rowLen_le 0).trans hK
  rw [card_eq_sum_range_colLen μ hK, card_eq_sum_range_colLen ν hνK]
  exact (Finset.sum_tsub_distrib (Finset.range K) fun k _ ↦ InterlacedBy.colLen_le h k).symm

/-- **Column-difference size formula for interlacing diagrams.** If `μ` is interlaced by `ν`, then
`μ.card - ν.card` equals `∑ k ∈ Finset.range (μ.rowLen 0), (μ.colLen k - ν.colLen k)`. -/
theorem InterlacedBy.card_sub_eq_sum_colLen_sub {μ ν : YoungDiagram} (h : μ.InterlacedBy ν) :
    μ.card - ν.card = ∑ k ∈ Finset.range (μ.rowLen 0), (μ.colLen k - ν.colLen k) :=
  InterlacedBy.card_sub_eq_sum_colLen_sub_of_le h le_rfl

/-! ### Column-prefix energy -/

/-- The **column-prefix energy** (or `k`-column partial sum) $E_k(\mu) = \sum_{l = 0}^{k - 1}
\mu'_l$ of a Young diagram `μ`, counting the cells of `μ` lying in the first `k` columns. -/
@[expose] def colPrefixSum (μ : YoungDiagram) (k : ℕ) : ℕ :=
  ∑ l ∈ Finset.range k, μ.colLen l

/-- Definitional unfolding of `PaperLib.YoungDiagram.colPrefixSum`. -/
theorem colPrefixSum_def (μ : YoungDiagram) (k : ℕ) :
    colPrefixSum μ k = ∑ l ∈ Finset.range k, μ.colLen l :=
  rfl

@[simp, grind =]
theorem colPrefixSum_zero (μ : YoungDiagram) : colPrefixSum μ 0 = 0 := by
  simp [colPrefixSum_def]

@[simp, grind =]
theorem colPrefixSum_bot (k : ℕ) : colPrefixSum ⊥ k = 0 := by
  simp [colPrefixSum_def]

@[simp, grind =]
theorem colPrefixSum_succ (μ : YoungDiagram) (k : ℕ) :
    colPrefixSum μ (k + 1) = colPrefixSum μ k + μ.colLen k := by
  rw [colPrefixSum_def, Finset.sum_range_succ, ← colPrefixSum_def]

/-- Monotonicity of `PaperLib.YoungDiagram.colPrefixSum` in the column cutoff `k`. -/
@[gcongr]
theorem colPrefixSum_mono_right (μ : YoungDiagram) {k m : ℕ} (hkm : k ≤ m) :
    colPrefixSum μ k ≤ colPrefixSum μ m := by
  rw [colPrefixSum_def, colPrefixSum_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hkm)

/-- Monotonicity of `PaperLib.YoungDiagram.colPrefixSum` with respect to diagram containment
`ν ≤ μ`. -/
@[gcongr]
theorem colPrefixSum_mono_left {μ ν : YoungDiagram} (h : ν ≤ μ) (k : ℕ) :
    colPrefixSum ν k ≤ colPrefixSum μ k := by
  rw [colPrefixSum_def, colPrefixSum_def]
  exact Finset.sum_le_sum fun l _ ↦ YoungDiagram.colLen_le_of_le h l

/-- Past the top row length `μ.rowLen 0`, the column-prefix energy stabilizes at `μ.card`. -/
theorem colPrefixSum_eq_card_of_rowLen_zero_le {μ : YoungDiagram} {k : ℕ}
    (hk : μ.rowLen 0 ≤ k) : colPrefixSum μ k = μ.card :=
  (card_eq_sum_range_colLen μ hk).symm

/-- **Dual row-truncation formula for `colPrefixSum` over any row bound `n ≥ μ.colLen 0`.** The sum
of the first `k` column lengths equals `∑ i ∈ Finset.range n, min (μ.rowLen i) k`. -/
theorem colPrefixSum_eq_sum_min_rowLen_of_le (μ : YoungDiagram) (k : ℕ) {n : ℕ}
    (hn : μ.colLen 0 ≤ n) :
    colPrefixSum μ k = ∑ i ∈ Finset.range n, min (μ.rowLen i) k := by
  -- Step 1: Express `colPrefixSum μ k` as the cardinality of `{c ∈ μ | c.2 < k}` via `transpose`.
  have hcol : colPrefixSum μ k = (μ.cells.filter fun c ↦ c.2 < k).card := by
    have htr : (μ.cells.filter fun c ↦ c.2 < k).card =
        (μ.transpose.cells.filter fun c ↦ c.1 < k).card := by
      refine Finset.card_bij (fun c _ ↦ c.swap) ?_ ?_ ?_
      · intro c hc
        rw [Finset.mem_filter, YoungDiagram.mem_cells] at hc ⊢
        exact ⟨YoungDiagram.mem_transpose.mpr (by simpa using hc.1), hc.2⟩
      · intro c₁ _ c₂ _ h
        exact Prod.swap_injective h
      · intro c hc
        rw [Finset.mem_filter, YoungDiagram.mem_cells] at hc
        exact ⟨c.swap, Finset.mem_filter.mpr
          ⟨(YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_transpose.mp hc.1), hc.2⟩,
          Prod.swap_swap c⟩
    rw [htr, ← μ.transpose.sum_range_rowLen_eq_card_filter_fst k, colPrefixSum_def]
    exact Finset.sum_congr rfl fun l _ ↦ (μ.rowLen_transpose l).symm
  -- Step 2: Slice `{c ∈ μ | c.2 < k}` by rows `i < n`.
  rw [hcol, μ.card_filter_cells (fun c ↦ c.2 < k) hn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilter : ((Finset.range (μ.rowLen i)).filter fun j ↦ j < k) =
      Finset.range (min (μ.rowLen i) k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
  rw [hfilter, Finset.card_range]

/-- **Dual row-truncation formula for `colPrefixSum`.** For every `μ` and `k`,
`colPrefixSum μ k = ∑ i ∈ Finset.range (μ.colLen 0), min (μ.rowLen i) k`. -/
theorem colPrefixSum_eq_sum_min_rowLen (μ : YoungDiagram) (k : ℕ) :
    colPrefixSum μ k = ∑ i ∈ Finset.range (μ.colLen 0), min (μ.rowLen i) k :=
  colPrefixSum_eq_sum_min_rowLen_of_le μ k le_rfl

/-- Adjacent column-length drop `μ.colLen (k - 1) - μ.colLen k` equals `μ.rowMult k` for
`1 ≤ k`. -/
private theorem colLen_pred_sub_colLen_eq_rowMult (μ : YoungDiagram) {k : ℕ} (hk : 1 ≤ k) :
    μ.colLen (k - 1) - μ.colLen k = μ.rowMult k := by
  have h := μ.colLen_sub_colLen_add_eq_sum_rowMult (k - 1) 1
  rwa [Nat.sub_add_cancel hk, Finset.Icc_self, Finset.sum_singleton, Nat.sub_add_cancel hk] at h

/-- For `k ≥ 1`, the negative second difference of `colPrefixSum` at `k` equals the adjacent
column-length drop `μ.colLen (k - 1) - μ.colLen k`. -/
theorem colPrefixSum_secondDiff_eq_colLen_sub (μ : YoungDiagram) {k : ℕ} (hk : 1 ≤ k) :
    (colPrefixSum μ k - colPrefixSum μ (k - 1)) -
        (colPrefixSum μ (k + 1) - colPrefixSum μ k) =
      μ.colLen (k - 1) - μ.colLen k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  simp only [Nat.add_sub_cancel, colPrefixSum_succ, Nat.add_sub_cancel_left]

/-- **Discrete concavity of column-prefix energy equals row multiplicity.** For every `k ≥ 1`,
`(E_k(μ) - E_{k-1}(μ)) - (E_{k+1}(μ) - E_k(μ)) = μ.rowMult k`. -/
theorem colPrefixSum_secondDiff_eq_rowMult (μ : YoungDiagram) {k : ℕ} (hk : 1 ≤ k) :
    (colPrefixSum μ k - colPrefixSum μ (k - 1)) -
        (colPrefixSum μ (k + 1) - colPrefixSum μ k) =
      μ.rowMult k := by
  rw [colPrefixSum_secondDiff_eq_colLen_sub μ hk, colLen_pred_sub_colLen_eq_rowMult μ hk]

/-- Successor-indexed form of the discrete second-difference identity for `colPrefixSum`:
`(E_{k+1}(μ) - E_k(μ)) - (E_{k+2}(μ) - E_{k+1}(μ)) = μ.rowMult (k + 1)`. -/
@[grind =]
theorem colPrefixSum_succ_secondDiff_eq_rowMult (μ : YoungDiagram) (k : ℕ) :
    (colPrefixSum μ (k + 1) - colPrefixSum μ k) -
        (colPrefixSum μ (k + 2) - colPrefixSum μ (k + 1)) =
      μ.rowMult (k + 1) :=
  colPrefixSum_secondDiff_eq_rowMult μ (Nat.le_add_left 1 k)

/-! ### Upward and downward column-difference indices -/

/-- The **upward column-coincidence index** $k^\uparrow(\mu, \nu) = \min \{k \in \mathbb{N} \mid
\mu'_k = \nu'_k\}$ of two Young diagrams `μ` and `ν`. -/
noncomputable def interlacedUpIndex (μ ν : YoungDiagram) : ℕ :=
  sInf {k : ℕ | μ.colLen k = ν.colLen k}

/-- Definitional unfolding of `PaperLib.YoungDiagram.interlacedUpIndex`. -/
theorem interlacedUpIndex_def (μ ν : YoungDiagram) :
    interlacedUpIndex μ ν = sInf {k : ℕ | μ.colLen k = ν.colLen k} := by
  rfl

private theorem nonempty_colLen_eq (μ ν : YoungDiagram) :
    ({k : ℕ | μ.colLen k = ν.colLen k} : Set ℕ).Nonempty := by
  refine ⟨max (μ.rowLen 0) (ν.rowLen 0), ?_⟩
  simp only [Set.mem_ofPred_eq]
  rw [colLen_eq_zero_of_rowLen_zero_le (le_max_left _ _),
    colLen_eq_zero_of_rowLen_zero_le (le_max_right _ _)]

/-- At `k = interlacedUpIndex μ ν`, the column lengths of `μ` and `ν` coincide. -/
@[grind =]
theorem colLen_interlacedUpIndex (μ ν : YoungDiagram) :
    μ.colLen (interlacedUpIndex μ ν) = ν.colLen (interlacedUpIndex μ ν) :=
  Nat.sInf_mem (nonempty_colLen_eq μ ν)

/-- An index `l` is strictly less than `interlacedUpIndex μ ν` if and only if `μ.colLen m ≠
ν.colLen m` for every `m ≤ l`. -/
theorem lt_interlacedUpIndex_iff {μ ν : YoungDiagram} {l : ℕ} :
    l < interlacedUpIndex μ ν ↔ ∀ m ≤ l, μ.colLen m ≠ ν.colLen m := by
  rw [interlacedUpIndex_def]
  constructor
  · intro hl m hml
    exact Nat.notMem_of_lt_sInf (lt_of_le_of_lt hml hl)
  · intro hall
    by_contra hge
    have hle : sInf {k : ℕ | μ.colLen k = ν.colLen k} ≤ l := Nat.not_lt.mp hge
    exact hall _ hle (Nat.sInf_mem (nonempty_colLen_eq μ ν))

/-- If `μ` is interlaced by `ν`, then every column `l < interlacedUpIndex μ ν` satisfies
`μ.colLen l = ν.colLen l + 1`. -/
theorem InterlacedBy.colLen_eq_add_one_of_lt_interlacedUpIndex {μ ν : YoungDiagram}
    (h : μ.InterlacedBy ν) {l : ℕ} (hl : l < interlacedUpIndex μ ν) :
    μ.colLen l = ν.colLen l + 1 := by
  have hne : μ.colLen l ≠ ν.colLen l := (lt_interlacedUpIndex_iff.mp hl) l le_rfl
  have hlo := InterlacedBy.colLen_le h l
  have hhi := h.colLen_le_colLen_add_one l
  omega

/-- If `μ` is interlaced by `ν`, then `k = interlacedUpIndex μ ν` satisfies the column-addability
condition `k = 0 ∨ μ.colLen k < μ.colLen (k - 1)`. -/
theorem InterlacedBy.addable_interlacedUpIndex {μ ν : YoungDiagram} (h : μ.InterlacedBy ν) :
    interlacedUpIndex μ ν = 0 ∨
      μ.colLen (interlacedUpIndex μ ν) < μ.colLen (interlacedUpIndex μ ν - 1) := by
  rcases Nat.eq_zero_or_pos (interlacedUpIndex μ ν) with hk0 | hkpos
  · exact .inl hk0
  · right
    have hprev : μ.colLen (interlacedUpIndex μ ν - 1) =
        ν.colLen (interlacedUpIndex μ ν - 1) + 1 :=
      InterlacedBy.colLen_eq_add_one_of_lt_interlacedUpIndex h (Nat.sub_lt hkpos Nat.one_pos)
    have hanti : ν.colLen (interlacedUpIndex μ ν) ≤ ν.colLen (interlacedUpIndex μ ν - 1) :=
      ν.colLen_anti _ _ (Nat.sub_le _ _)
    have heq := colLen_interlacedUpIndex μ ν
    omega

/-- The **downward column-strictness index** $k^\downarrow(\mu, \nu) = \inf \{k \in \mathbb{N} \mid
\nu'_k < \mu'_k\} \in \mathbb{N}_\infty$ of two Young diagrams `μ` and `ν`. -/
noncomputable def interlacedDownIndex (μ ν : YoungDiagram) : ℕ∞ :=
  sInf ((↑) '' {k : ℕ | ν.colLen k < μ.colLen k})

/-- Definitional unfolding of `PaperLib.YoungDiagram.interlacedDownIndex`. -/
theorem interlacedDownIndex_def (μ ν : YoungDiagram) :
    interlacedDownIndex μ ν = sInf ((↑) '' {k : ℕ | ν.colLen k < μ.colLen k}) := by
  rfl

/-- Under `h : μ.InterlacedBy ν`, `interlacedDownIndex μ ν = ⊤` holds if and only if `μ = ν`. -/
@[grind =]
theorem InterlacedBy.interlacedDownIndex_eq_top_iff {μ ν : YoungDiagram}
    (h : μ.InterlacedBy ν) : interlacedDownIndex μ ν = ⊤ ↔ μ = ν := by
  rw [interlacedDownIndex_def, sInf_eq_top]
  simp only [Set.mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ENat.natCast_ne_top, imp_false, not_lt]
  refine ⟨fun hle ↦ eq_of_forall_colLen_eq fun k ↦
    le_antisymm (hle k) (InterlacedBy.colLen_le h k), ?_⟩
  rintro rfl k
  exact le_rfl

private theorem mem_of_sInf_image_natCast_eq_coe {S : Set ℕ} {k₀ : ℕ}
    (hk₀ : sInf ((↑) '' S : Set ℕ∞) = (k₀ : ℕ∞)) :
    k₀ ∈ S ∧ ∀ l < k₀, l ∉ S := by
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.image_empty, sInf_empty] at hk₀
    exact ENat.top_ne_natCast k₀ hk₀
  have hcoe : (↑(sInf S) : ℕ∞) = sInf ((↑) '' S : Set ℕ∞) := by
    rw [ENat.natCast_sInf hne, sInf_image]
  have hsInf : sInf S = k₀ := Nat.cast_injective (R := ℕ∞) (hcoe.trans hk₀)
  exact ⟨hsInf ▸ Nat.sInf_mem hne, fun l hl ↦ Nat.notMem_of_lt_sInf (hsInf.symm ▸ hl)⟩

/-- If `μ` is interlaced by `ν` and `interlacedDownIndex μ ν = (k₀ : ℕ∞)`, then
`μ.colLen k₀ = ν.colLen k₀ + 1`. -/
theorem InterlacedBy.colLen_eq_add_one_of_interlacedDownIndex_eq_coe {μ ν : YoungDiagram}
    {k₀ : ℕ} (h : μ.InterlacedBy ν) (hk₀ : interlacedDownIndex μ ν = (k₀ : ℕ∞)) :
    μ.colLen k₀ = ν.colLen k₀ + 1 := by
  rw [interlacedDownIndex_def] at hk₀
  have hmem := (mem_of_sInf_image_natCast_eq_coe hk₀).1
  simp only [Set.mem_ofPred_eq] at hmem
  have hhi := h.colLen_le_colLen_add_one k₀
  omega

/-- If `μ` is interlaced by `ν` and `interlacedDownIndex μ ν = (k₀ : ℕ∞)`, then
`μ.colLen l = ν.colLen l` for every `l < k₀`. -/
theorem InterlacedBy.colLen_eq_of_lt_of_interlacedDownIndex_eq_coe {μ ν : YoungDiagram}
    {k₀ l : ℕ} (h : μ.InterlacedBy ν) (hk₀ : interlacedDownIndex μ ν = (k₀ : ℕ∞))
    (hl : l < k₀) : μ.colLen l = ν.colLen l := by
  rw [interlacedDownIndex_def] at hk₀
  have hnot := (mem_of_sInf_image_natCast_eq_coe hk₀).2 l hl
  simp only [Set.mem_ofPred_eq, not_lt] at hnot
  exact le_antisymm hnot (InterlacedBy.colLen_le h l)

/-- If `μ` is interlaced by `ν` and `interlacedDownIndex μ ν = (k₀ : ℕ∞)`, then `k₀` satisfies the
column-addability condition `k₀ = 0 ∨ ν.colLen k₀ < ν.colLen (k₀ - 1)` for `ν`. -/
theorem InterlacedBy.addable_of_interlacedDownIndex_eq_coe {μ ν : YoungDiagram} {k₀ : ℕ}
    (h : μ.InterlacedBy ν) (hk₀ : interlacedDownIndex μ ν = (k₀ : ℕ∞)) :
    k₀ = 0 ∨ ν.colLen k₀ < ν.colLen (k₀ - 1) := by
  rcases Nat.eq_zero_or_pos k₀ with rfl | hpos
  · exact .inl rfl
  · right
    have hprev : μ.colLen (k₀ - 1) = ν.colLen (k₀ - 1) :=
      InterlacedBy.colLen_eq_of_lt_of_interlacedDownIndex_eq_coe h hk₀
        (Nat.sub_lt hpos Nat.one_pos)
    have hcur : μ.colLen k₀ = ν.colLen k₀ + 1 :=
      InterlacedBy.colLen_eq_add_one_of_interlacedDownIndex_eq_coe h hk₀
    have hanti : μ.colLen k₀ ≤ μ.colLen (k₀ - 1) := μ.colLen_anti _ _ (Nat.sub_le _ _)
    omega

/-! ### Single-box column increment and preservation of interlacing -/

/-- The cell `(μ.colLen k, k)` at the bottom of column `k` is addable to `μ` if and only if
`k = 0` or `μ.colLen k < μ.colLen (k - 1)`. -/
theorem isAddable_colLen_iff (μ : YoungDiagram) (k : ℕ) :
    μ.IsAddable (μ.colLen k, k) ↔ k = 0 ∨ μ.colLen k < μ.colLen (k - 1) := by
  have htr : μ.IsAddable (μ.colLen k, k) ↔ μ.transpose.IsAddable (k, μ.colLen k) := by
    rw [YoungDiagram.isAddable_transpose, Prod.swap_prod_mk]
  rw [htr, YoungDiagram.isAddable_iff_rowLen, YoungDiagram.rowLen_transpose]
  simp only [true_and, YoungDiagram.rowLen_transpose]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact .inl rfl
    · exact .inr (h (k - 1) (Nat.sub_add_cancel hk).symm)
  · rintro (rfl | hlt) k' hk'
    · cases hk'
    · subst hk'
      simpa only [Nat.add_sub_cancel] using hlt

/-- **Single-box column increment.** Adds the cell `(μ.colLen k, k)` at the bottom of column `k`
when `k = 0 ∨ μ.colLen k < μ.colLen (k - 1)`, and leaves `μ` unchanged otherwise. -/
@[expose] def incrementCol (μ : YoungDiagram) (k : ℕ) : YoungDiagram :=
  if k = 0 ∨ μ.colLen k < μ.colLen (k - 1) then μ.addCell (μ.colLen k, k) else μ

/-- Definitional unfolding of `PaperLib.YoungDiagram.incrementCol`. -/
theorem incrementCol_def (μ : YoungDiagram) (k : ℕ) :
    incrementCol μ k =
      if k = 0 ∨ μ.colLen k < μ.colLen (k - 1) then μ.addCell (μ.colLen k, k) else μ :=
  rfl

/-- When the column-addability condition fails, `incrementCol μ k` equals `μ`. -/
@[simp, grind =]
theorem incrementCol_of_not {μ : YoungDiagram} {k : ℕ}
    (hk : ¬(k = 0 ∨ μ.colLen k < μ.colLen (k - 1))) :
    incrementCol μ k = μ :=
  ite_eq_right hk

/-- Under `hk : k = 0 ∨ μ.colLen k < μ.colLen (k - 1)`, `incrementCol μ k` increments column `k` by
`1` and leaves all other column lengths unchanged. -/
theorem colLen_incrementCol {μ : YoungDiagram} {k : ℕ}
    (hk : k = 0 ∨ μ.colLen k < μ.colLen (k - 1)) (l : ℕ) :
    (incrementCol μ k).colLen l = μ.colLen l + if l = k then 1 else 0 := by
  have hadd : μ.IsAddable (μ.colLen k, k) := (isAddable_colLen_iff μ k).mpr hk
  rw [incrementCol_def, ite_eq_left hk, hadd.colLen_addCell]
  split_ifs with h1 h2 <;> omega

/-- Under `hk : k = 0 ∨ μ.colLen k < μ.colLen (k - 1)`, row `μ.colLen k` of `incrementCol μ k` has
length `k + 1`. -/
theorem rowLen_incrementCol_colLen {μ : YoungDiagram} {k : ℕ}
    (hk : k = 0 ∨ μ.colLen k < μ.colLen (k - 1)) :
    (incrementCol μ k).rowLen (μ.colLen k) = k + 1 := by
  have hadd : μ.IsAddable (μ.colLen k, k) := (isAddable_colLen_iff μ k).mpr hk
  have hrow : μ.rowLen (μ.colLen k) = k := hadd.snd_eq_rowLen.symm
  rw [incrementCol_def, ite_eq_left hk, hadd.rowLen_addCell]
  simp [hrow]

/-- Under `hk : k = 0 ∨ μ.colLen k < μ.colLen (k - 1)`, every row `i ≠ μ.colLen k` has the same
length in `incrementCol μ k` as in `μ`. -/
theorem rowLen_incrementCol_of_ne {μ : YoungDiagram} {k i : ℕ}
    (hk : k = 0 ∨ μ.colLen k < μ.colLen (k - 1)) (hi : i ≠ μ.colLen k) :
    (incrementCol μ k).rowLen i = μ.rowLen i := by
  have hadd : μ.IsAddable (μ.colLen k, k) := (isAddable_colLen_iff μ k).mpr hk
  rw [incrementCol_def, ite_eq_left hk, hadd.rowLen_addCell, ite_eq_right hi.symm]

/-- Under `hk : k = 0 ∨ μ.colLen k < μ.colLen (k - 1)`, `(incrementCol μ k).card = μ.card + 1`. -/
theorem card_incrementCol {μ : YoungDiagram} {k : ℕ}
    (hk : k = 0 ∨ μ.colLen k < μ.colLen (k - 1)) :
    (incrementCol μ k).card = μ.card + 1 := by
  have hadd : μ.IsAddable (μ.colLen k, k) := (isAddable_colLen_iff μ k).mpr hk
  rw [incrementCol_def, ite_eq_left hk, hadd.card_addCell]

/-- When `1 ≤ k` and `μ.colLen k < μ.colLen (k - 1)`, at least one non-empty row of `μ` has length
`k`, so `1 ≤ μ.rowMult k`. -/
theorem pos_rowMult_of_lt_colLen_pred {μ : YoungDiagram} {k : ℕ} (hk1 : 1 ≤ k)
    (hlt : μ.colLen k < μ.colLen (k - 1)) : 1 ≤ μ.rowMult k := by
  have hdiff := colLen_pred_sub_colLen_eq_rowMult μ hk1
  omega

/-- Unified row-multiplicity update formula for `incrementCol μ k` under
`hk : k = 0 ∨ μ.colLen k < μ.colLen (k - 1)`: multiplicity at `k + 1` increases by `1`,
multiplicity at `k` decreases by `1` when `1 ≤ k`, and all other multiplicities are unchanged. -/
theorem rowMult_incrementCol {μ : YoungDiagram} {k : ℕ}
    (hk : k = 0 ∨ μ.colLen k < μ.colLen (k - 1)) (m : ℕ) :
    (incrementCol μ k).rowMult m =
      if m = k + 1 then μ.rowMult (k + 1) + 1
      else if 1 ≤ k ∧ m = k then μ.rowMult k - 1
      else μ.rowMult m := by
  -- Step 1: Handle `m = 0` separately since `rowMult 0 = 0`.
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [YoungDiagram.rowMult_zero]
    rw [ite_eq_right (by omega : 0 ≠ k + 1), ite_eq_right (by omega : ¬(1 ≤ k ∧ 0 = k))]
  -- Step 2: For `1 ≤ m`, rewrite both `rowMult m` values as adjacent column-length drops.
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hdiff_inc := colLen_pred_sub_colLen_eq_rowMult (incrementCol μ k) hm1
    have hdiff_mu := colLen_pred_sub_colLen_eq_rowMult μ hm1
    have hanti : μ.colLen m ≤ μ.colLen (m - 1) := μ.colLen_anti _ _ (Nat.sub_le _ _)
    have hcol1 := colLen_incrementCol hk (m - 1)
    have hcol2 := colLen_incrementCol hk m
    by_cases hm_succ : m = k + 1
    · subst hm_succ
      rw [ite_eq_left rfl, ← hdiff_inc, hcol1, hcol2,
        ite_eq_left (Nat.add_sub_cancel k 1), ite_eq_right (Nat.succ_ne_self k)]
      rw [Nat.add_sub_cancel] at hdiff_mu hanti ⊢
      omega
    · by_cases hm_eq : m = k
      · have hk1 : 1 ≤ k := by omega
        have hlt : μ.colLen k < μ.colLen (k - 1) := hk.resolve_left (by omega)
        rw [ite_eq_right hm_succ, ite_eq_left ⟨hk1, hm_eq⟩, ← hdiff_inc, hcol1, hcol2,
          ite_eq_right (by omega : m - 1 ≠ k), ite_eq_left hm_eq]
        subst hm_eq
        omega
      · rw [ite_eq_right hm_succ, ite_eq_right (fun h ↦ hm_eq h.2), ← hdiff_inc, hcol1, hcol2,
          ite_eq_right (by omega : m - 1 ≠ k), ite_eq_right hm_eq]
        omega

/-- Under `hk : k = 0 ∨ μ.colLen k < μ.colLen (k - 1)`, incrementing column `k` increases
`rowMult (k + 1)` by `1`. -/
theorem rowMult_incrementCol_add_one {μ : YoungDiagram} {k : ℕ}
    (hk : k = 0 ∨ μ.colLen k < μ.colLen (k - 1)) :
    (incrementCol μ k).rowMult (k + 1) = μ.rowMult (k + 1) + 1 := by
  rw [rowMult_incrementCol hk (k + 1), ite_eq_left rfl]

/-- When `1 ≤ k` and `μ.colLen k < μ.colLen (k - 1)`, incrementing column `k` decreases
`rowMult k` by `1`. -/
theorem rowMult_incrementCol_self {μ : YoungDiagram} {k : ℕ} (hk1 : 1 ≤ k)
    (hlt : μ.colLen k < μ.colLen (k - 1)) :
    (incrementCol μ k).rowMult k = μ.rowMult k - 1 := by
  rw [rowMult_incrementCol (.inr hlt) k]
  simp [hk1]

/-- Under `hk : k = 0 ∨ μ.colLen k < μ.colLen (k - 1)`, incrementing column `k` leaves `rowMult m`
unchanged whenever `m ≠ k + 1` and `¬(1 ≤ k ∧ m = k)`. -/
theorem rowMult_incrementCol_of_ne {μ : YoungDiagram} {k m : ℕ}
    (hk : k = 0 ∨ μ.colLen k < μ.colLen (k - 1)) (hm1 : m ≠ k + 1) (hm2 : ¬(1 ≤ k ∧ m = k)) :
    (incrementCol μ k).rowMult m = μ.rowMult m := by
  rw [rowMult_incrementCol hk m, ite_eq_right hm1, ite_eq_right hm2]

/-- **Upward preservation of interlacing.** If `μ` is interlaced by `ν`, then incrementing `μ` at
its upward column-coincidence index `interlacedUpIndex μ ν` preserves being interlaced by `ν`. -/
theorem InterlacedBy.incrementCol_interlacedBy {μ ν : YoungDiagram} (h : μ.InterlacedBy ν) :
    (incrementCol μ (interlacedUpIndex μ ν)).InterlacedBy ν := by
  rw [interlacedBy_iff_colLen]
  intro l
  rw [colLen_incrementCol (InterlacedBy.addable_interlacedUpIndex h) l]
  split_ifs with hl
  · subst hl
    rw [colLen_interlacedUpIndex]
    omega
  · exact ⟨InterlacedBy.colLen_le h l, h.colLen_le_colLen_add_one l⟩

/-- **Downward preservation of interlacing.** If `μ` is interlaced by `ν` and
`interlacedDownIndex μ ν = (k₀ : ℕ∞)`, then `μ` is interlaced by `incrementCol ν k₀`. -/
theorem InterlacedBy.interlacedBy_incrementCol {μ ν : YoungDiagram} {k₀ : ℕ}
    (h : μ.InterlacedBy ν) (hk₀ : interlacedDownIndex μ ν = (k₀ : ℕ∞)) :
    μ.InterlacedBy (incrementCol ν k₀) := by
  rw [interlacedBy_iff_colLen]
  intro l
  rw [colLen_incrementCol (InterlacedBy.addable_of_interlacedDownIndex_eq_coe h hk₀) l]
  split_ifs with hl
  · subst hl
    have heq := InterlacedBy.colLen_eq_add_one_of_interlacedDownIndex_eq_coe h hk₀
    omega
  · exact ⟨by simpa using InterlacedBy.colLen_le h l,
      by simpa using h.colLen_le_colLen_add_one l⟩

/-! ### Non-vacuity and sharpness witnesses -/

/-- Concrete witnesses on nontrivial Young diagrams:
1. For `μ = (2, 1)` and `ν = (1, 1)` (having `3` and `2` cells), `μ.InterlacedBy ν`,
   `interlacedUpIndex μ ν = 0`, `interlacedDownIndex μ ν = 1`, `(incrementCol μ 0).InterlacedBy ν`
   with `(incrementCol μ 0).card = 4`, and `incrementCol ν 1 = μ` with
   `μ.InterlacedBy (incrementCol ν 1)`.
2. For `α = (2, 2)` and `β = (1)`, `¬ α.InterlacedBy β`. -/
private theorem interlaced_incrementCol_witnesses :
    (∃ μ ν : YoungDiagram, μ.card = 3 ∧ ν.card = 2 ∧ μ.InterlacedBy ν ∧
      interlacedUpIndex μ ν = 0 ∧ interlacedDownIndex μ ν = (1 : ℕ∞) ∧
      (incrementCol μ (interlacedUpIndex μ ν)).InterlacedBy ν ∧
      (incrementCol μ (interlacedUpIndex μ ν)).card = 4 ∧
      incrementCol ν 1 = μ ∧ μ.InterlacedBy (incrementCol ν 1)) ∧
    (∃ α β : YoungDiagram, α.card = 4 ∧ β.card = 1 ∧ ¬ α.InterlacedBy β) := by
  refine ⟨?_, ?_⟩
  · have hμ_anti : Antitone (![2, 1] : Fin 2 → ℕ) := Fin.antitone_iff_succ_le.mpr (by decide)
    have hν_anti : Antitone (![1, 1] : Fin 2 → ℕ) := Fin.antitone_iff_succ_le.mpr (by decide)
    let μ := YoungDiagram.ofRowLensFin (![2, 1] : Fin 2 → ℕ) hμ_anti
    let ν := YoungDiagram.ofRowLensFin (![1, 1] : Fin 2 → ℕ) hν_anti
    have hμ0 : μ.rowLen 0 = 2 := YoungDiagram.rowLen_ofRowLensFin _ hμ_anti 0
    have hμ1 : μ.rowLen 1 = 1 := YoungDiagram.rowLen_ofRowLensFin _ hμ_anti 1
    have hν0 : ν.rowLen 0 = 1 := YoungDiagram.rowLen_ofRowLensFin _ hν_anti 0
    have hν1 : ν.rowLen 1 = 1 := YoungDiagram.rowLen_ofRowLensFin _ hν_anti 1
    have hμ_ge : ∀ i ≥ 2, μ.rowLen i = 0 := fun i hi ↦
      YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ hμ_anti hi
    have hν_ge : ∀ i ≥ 2, ν.rowLen i = 0 := fun i hi ↦
      YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ hν_anti hi
    have hint : μ.InterlacedBy ν := by
      rw [YoungDiagram.interlacedBy_iff]
      intro i
      rcases i with _ | _ | i
      · simp [hμ0, hμ1, hν0]
      · rw [show (1 + 1 : ℕ) = 2 from rfl, hμ_ge 2 le_rfl, hν1, hμ1]
        omega
      · rw [hμ_ge (i + 3) (by omega), hν_ge (i + 2) (by omega), hμ_ge (i + 2) (by omega)]
        omega
    have hμ_col0 : μ.colLen 0 = 2 := by
      refine le_antisymm (YoungDiagram.colLen_zero_ofRowLensFin_le _ hμ_anti) ?_
      have hmem : (1, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      exact YoungDiagram.mem_iff_lt_colLen.mp hmem
    have hν_col0 : ν.colLen 0 = 2 := by
      refine le_antisymm (YoungDiagram.colLen_zero_ofRowLensFin_le _ hν_anti) ?_
      have hmem : (1, 0) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      exact YoungDiagram.mem_iff_lt_colLen.mp hmem
    have hμ_col1 : μ.colLen 1 = 1 := by
      have hmem0 : (0, 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      have hnot1 : (1, 1) ∉ μ := by rw [YoungDiagram.mem_iff_lt_rowLen, hμ1]; omega
      have hlt : 0 < μ.colLen 1 := YoungDiagram.mem_iff_lt_colLen.mp hmem0
      have hle : μ.colLen 1 ≤ 1 := not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr hnot1)
      omega
    have hν_col1 : ν.colLen 1 = 0 := colLen_eq_zero_of_rowLen_zero_le (by omega)
    have hup : interlacedUpIndex μ ν = 0 := by
      rw [interlacedUpIndex_def, Nat.sInf_eq_zero]
      left
      simp [hμ_col0, hν_col0]
    have hdown : interlacedDownIndex μ ν = (1 : ℕ∞) := by
      rw [interlacedDownIndex_def]
      apply le_antisymm
      · refine sInf_le ⟨1, ?_, rfl⟩
        simp [hμ_col1, hν_col1]
      · refine le_sInf ?_
        rintro _ ⟨k, hk, rfl⟩
        simp only [Set.mem_ofPred_eq] at hk
        rcases eq_or_ne k 0 with rfl | hk0
        · omega
        · exact Nat.cast_le.mpr (Nat.pos_of_ne_zero hk0)
    have hinc_eq : incrementCol ν 1 = μ := by
      refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
      have hk1 : 1 = 0 ∨ ν.colLen 1 < ν.colLen (1 - 1) := .inr (by simp [hν_col1, hν_col0])
      rcases eq_or_ne i 0 with rfl | hi0
      · have h0 : (incrementCol ν 1).rowLen (ν.colLen 1) = 2 := rowLen_incrementCol_colLen hk1
        rwa [hν_col1, ← hμ0] at h0
      · rw [rowLen_incrementCol_of_ne hk1 (by omega)]
        rcases eq_or_ne i 1 with rfl | hi1
        · rw [hν1, hμ1]
        · rw [hν_ge i (by omega), hμ_ge i (by omega)]
    refine ⟨μ, ν, ?_, ?_, hint, hup, hdown, InterlacedBy.incrementCol_interlacedBy hint, ?_,
      hinc_eq, InterlacedBy.interlacedBy_incrementCol hint hdown⟩
    · simp [μ, YoungDiagram.card_ofRowLensFin, Fin.sum_univ_two]
    · simp [ν, YoungDiagram.card_ofRowLensFin, Fin.sum_univ_two]
    · rw [hup, card_incrementCol (.inl rfl)]
      simp [μ, YoungDiagram.card_ofRowLensFin, Fin.sum_univ_two]
  · have hα_anti : Antitone (![2, 2] : Fin 2 → ℕ) := Fin.antitone_iff_succ_le.mpr (by decide)
    have hβ_anti : Antitone (![1] : Fin 1 → ℕ) := Fin.antitone_iff_succ_le.mpr (by decide)
    let α := YoungDiagram.ofRowLensFin (![2, 2] : Fin 2 → ℕ) hα_anti
    let β := YoungDiagram.ofRowLensFin (![1] : Fin 1 → ℕ) hβ_anti
    refine ⟨α, β, ?_, ?_, ?_⟩
    · simp [α, YoungDiagram.card_ofRowLensFin, Fin.sum_univ_two]
    · simp [β, YoungDiagram.card_ofRowLensFin]
    · intro h
      have h1 : α.rowLen 1 ≤ β.rowLen 0 := h.rowLen_succ_le 0
      have hα1 : α.rowLen 1 = 2 := YoungDiagram.rowLen_ofRowLensFin _ hα_anti 1
      have hβ0 : β.rowLen 0 = 1 := YoungDiagram.rowLen_ofRowLensFin _ hβ_anti 0
      omega

end PaperLib.YoungDiagram
