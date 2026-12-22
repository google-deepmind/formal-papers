module

public import PaperLib.Algebra.MvPolynomial.MultiplicityFree
public import PaperLib.Combinatorics.KeyPolynomial.Basic

/-!
# Skyline Diagrams, Kohnert Moves, and Kohnert Polynomials

This module develops the combinatorics of finite cell diagrams, skyline diagrams, Kohnert moves,
Kohnert diagrams, and Kohnert polynomials associated to weak compositions `α : Fin n → ℕ`.

Rows are indexed by `Fin n` and columns by `ℕ`. The skyline diagram `skylineDiagram α` consists
of all cells `(r, c)` with `c < α r`. A Kohnert move takes the rightmost cell `(r, c)` in some
row `r` and drops it to the highest (largest-index) unoccupied cell `(r', c)` in the same column
with `r' < r`. Every Kohnert step preserves cardinality and column counts, strictly decreases the
sum of row indices, and increases the row-weight composition in dominance order.

## Main declarations

- `KeyPolynomial.Diagram`, `KeyPolynomial.skylineDiagram`, `KeyPolynomial.diagramRowWeight`,
  `KeyPolynomial.diagramColCount`, `KeyPolynomial.diagramRowSet`, `KeyPolynomial.diagramColSet`:
  finite cell diagrams, skyline diagrams, row weights, column counts, and row/column slices.
- `KeyPolynomial.IsRightmostInRow`, `KeyPolynomial.HasEmptyBelow`, `KeyPolynomial.IsKohnertTarget`,
  `KeyPolynomial.existsUnique_isKohnertTarget_of_hasEmptyBelow`, `KeyPolynomial.kohnertMove`,
  `KeyPolynomial.KohnertStep`, `KeyPolynomial.KohnertReach`: Kohnert moves, single steps,
  reachability, and core invariants (cardinality, column counts, column bounds, strict row-sum
  drop, antisymmetry, and dominance monotonicity).
- `KeyPolynomial.kohnertDiagrams`, `KeyPolynomial.mem_kohnertDiagrams_iff`,
  `KeyPolynomial.kohnertDiagrams_of_antitone`: the finite set of Kohnert diagrams of `α`.
- `KeyPolynomial.shiftDiagramRight`, `KeyPolynomial.kohnertDiagrams_compShiftRight`: column
  shift invariance prepending `k` full columns.
- `KeyPolynomial.kohnertPolynomial`, `KeyPolynomial.kohnertPolynomial_of_antitone`,
  `KeyPolynomial.kohnertPolynomial_compShiftRight`, `KeyPolynomial.coeff_kohnertPolynomial_eq_card`,
  `KeyPolynomial.isMultiplicityFree_kohnertPolynomial_iff`: the Kohnert polynomial, its
  monomial-coefficient formula, shift factorization, and multiplicity-freeness characterization.
- `KeyPolynomial.kohnertDiagrams_finTwo_zero_one`,
  `KeyPolynomial.isMultiplicityFree_kohnertPolynomial_finTwo_zero_one`,
  `KeyPolynomial.exists_distinct_kohnertDiagrams_same_weight_finThree`,
  `KeyPolynomial.not_isMultiplicityFree_kohnertPolynomial_finThree_zero_one_two`: concrete
  non-vacuity and multiplicity witnesses.

## References

* Neil J. Y. Fan, Yao Li, *On the Ehrhart Polynomial of Schubert Matroids*, arXiv:2110.11549
  (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace KeyPolynomial

/-! ### Diagrams and Skyline Diagrams -/

section Diagrams

variable {n : ℕ}

/-- A finite cell diagram with row indices in `Fin n` and column indices in `ℕ`. -/
abbrev Diagram (n : ℕ) := Finset (Fin n × ℕ)

/-- The skyline diagram $D(\alpha) = \{(r, c) \mid c < \alpha_r\}$ of a weak composition `α`. -/
def skylineDiagram (α : Fin n → ℕ) : Diagram n :=
  Finset.univ.biUnion fun r : Fin n ↦
    (Finset.range (α r)).map ⟨fun c ↦ (r, c), fun _ _ h ↦ (Prod.mk.inj h).2⟩

/-- Defining equation for `skylineDiagram`. -/
theorem skylineDiagram_def (α : Fin n → ℕ) :
    skylineDiagram α =
      Finset.univ.biUnion fun r : Fin n ↦
        (Finset.range (α r)).map ⟨fun c ↦ (r, c), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := rfl

@[simp, grind =]
lemma mem_skylineDiagram_iff {α : Fin n → ℕ} {r : Fin n} {c : ℕ} :
    (r, c) ∈ skylineDiagram α ↔ c < α r := by
  simp only [skylineDiagram, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
    Finset.mem_range]
  exact ⟨fun ⟨_, _, hc, h⟩ ↦ (Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2 ▸ hc,
    fun hc ↦ ⟨r, c, hc, rfl⟩⟩

/-- Cell-pair membership characterization for `skylineDiagram`. -/
theorem mem_skylineDiagram_prod_iff {α : Fin n → ℕ} {p : Fin n × ℕ} :
    p ∈ skylineDiagram α ↔ p.2 < α p.1 := by
  rcases p with ⟨r, c⟩; exact mem_skylineDiagram_iff

/-- The row-weight weak composition of a diagram `D`, recording the number of cells in each row. -/
def diagramRowWeight (D : Diagram n) : Fin n → ℕ := fun r ↦ (D.filter fun p ↦ p.1 = r).card

/-- Defining equation for `diagramRowWeight`. -/
theorem diagramRowWeight_def (D : Diagram n) :
    diagramRowWeight D = fun r ↦ (D.filter fun p ↦ p.1 = r).card := rfl

/-- Pointwise evaluation of `diagramRowWeight`. -/
theorem diagramRowWeight_apply (D : Diagram n) (r : Fin n) :
    diagramRowWeight D r = (D.filter fun p ↦ p.1 = r).card := rfl

/-- The number of cells of a diagram `D` lying in column `c`. -/
def diagramColCount (D : Diagram n) (c : ℕ) : ℕ := (D.filter fun p ↦ p.2 = c).card

/-- Defining equation for `diagramColCount`. -/
theorem diagramColCount_def (D : Diagram n) (c : ℕ) :
    diagramColCount D c = (D.filter fun p ↦ p.2 = c).card := rfl

/-- The finite set of column indices occupied in row `r` of a diagram `D`. -/
def diagramRowSet (D : Diagram n) (r : Fin n) : Finset ℕ :=
  (D.filter fun p ↦ p.1 = r).image Prod.snd

/-- Defining equation for `diagramRowSet`. -/
theorem diagramRowSet_def (D : Diagram n) (r : Fin n) :
    diagramRowSet D r = (D.filter fun p ↦ p.1 = r).image Prod.snd := rfl

@[simp, grind =]
lemma mem_diagramRowSet_iff {D : Diagram n} {r : Fin n} {c : ℕ} :
    c ∈ diagramRowSet D r ↔ (r, c) ∈ D := by
  simp only [diagramRowSet, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨⟨_, _⟩, ⟨hmem, rfl⟩, rfl⟩ ↦ hmem, fun hmem ↦ ⟨(r, c), ⟨hmem, rfl⟩, rfl⟩⟩

/-- The cardinality of `diagramRowSet D r` equals `diagramRowWeight D r`. -/
theorem card_diagramRowSet (D : Diagram n) (r : Fin n) :
    (diagramRowSet D r).card = diagramRowWeight D r := by
  rw [diagramRowSet_def, diagramRowWeight_apply]
  exact Finset.card_image_of_injOn fun _ hp _ hq hpq ↦
    Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hpq

/-- The finite set of row indices occupied in column `c` of a diagram `D`. -/
def diagramColSet (D : Diagram n) (c : ℕ) : Finset (Fin n) :=
  (D.filter fun p ↦ p.2 = c).image Prod.fst

/-- Defining equation for `diagramColSet`. -/
theorem diagramColSet_def (D : Diagram n) (c : ℕ) :
    diagramColSet D c = (D.filter fun p ↦ p.2 = c).image Prod.fst := rfl

@[simp, grind =]
lemma mem_diagramColSet_iff {D : Diagram n} {c : ℕ} {r : Fin n} :
    r ∈ diagramColSet D c ↔ (r, c) ∈ D := by
  simp only [diagramColSet, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨⟨_, _⟩, ⟨hmem, rfl⟩, rfl⟩ ↦ hmem, fun hmem ↦ ⟨(r, c), ⟨hmem, rfl⟩, rfl⟩⟩

/-- The cardinality of `diagramColSet D c` equals `diagramColCount D c`. -/
theorem card_diagramColSet (D : Diagram n) (c : ℕ) :
    (diagramColSet D c).card = diagramColCount D c := by
  rw [diagramColSet_def, diagramColCount_def]
  exact Finset.card_image_of_injOn fun _ hp _ hq hpq ↦
    Prod.ext hpq ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)

/-- Row `r` of `skylineDiagram α` occupies precisely columns `0, …, α r - 1`. -/
theorem diagramRowSet_skylineDiagram (α : Fin n → ℕ) (r : Fin n) :
    diagramRowSet (skylineDiagram α) r = Finset.range (α r) := by ext c; simp

/-- The row weight of the skyline diagram of `α` recovers `α`. -/
@[simp]
theorem diagramRowWeight_skylineDiagram (α : Fin n → ℕ) :
    diagramRowWeight (skylineDiagram α) = α := by
  ext r; rw [← card_diagramRowSet, diagramRowSet_skylineDiagram, Finset.card_range]

/-- The skyline diagram map `α ↦ skylineDiagram α` is injective. -/
theorem skylineDiagram_injective : Function.Injective (skylineDiagram (n := n)) :=
  fun _ _ h ↦ by simpa using congrArg diagramRowWeight h

/-- The sum of the row weights of a diagram equals its total number of cells. -/
theorem sum_diagramRowWeight (D : Diagram n) : ∑ r : Fin n, diagramRowWeight D r = D.card := by
  simpa only [diagramRowWeight_apply] using
    (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := D) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm

/-- The cardinality of `skylineDiagram α` equals the sum of the entries of `α`. -/
theorem card_skylineDiagram (α : Fin n → ℕ) : (skylineDiagram α).card = ∑ r : Fin n, α r := by
  rw [← sum_diagramRowWeight, diagramRowWeight_skylineDiagram]

/-- Every cell of `skylineDiagram α` has column index strictly below `Finset.univ.sup α`. -/
theorem mem_skylineDiagram_col_lt_sup {α : Fin n → ℕ} {p : Fin n × ℕ}
    (hp : p ∈ skylineDiagram α) : p.2 < Finset.univ.sup α :=
  lt_of_lt_of_le (mem_skylineDiagram_prod_iff.mp hp)
    (Finset.le_sup (f := α) (Finset.mem_univ p.1))

/-- Every skyline diagram lies inside the bounding box `univ ×ˢ range (univ.sup α)`. -/
theorem skylineDiagram_subset_box (α : Fin n → ℕ) :
    skylineDiagram α ⊆ Finset.univ ×ˢ Finset.range (Finset.univ.sup α) := fun p hp ↦
  Finset.mem_product.mpr ⟨Finset.mem_univ p.1, Finset.mem_range.mpr
    (mem_skylineDiagram_col_lt_sup hp)⟩

end Diagrams

/-! ### Kohnert Moves, Steps, and Reachability -/

section KohnertMoves

variable {n : ℕ}

/-- Cell `(r, c)` is the rightmost cell of `D` in row `r`. -/
def IsRightmostInRow (D : Diagram n) (r : Fin n) (c : ℕ) : Prop :=
  (r, c) ∈ D ∧ ∀ c' : ℕ, (r, c') ∈ D → c' ≤ c

/-- Defining equivalence for `IsRightmostInRow`. -/
theorem isRightmostInRow_def (D : Diagram n) (r : Fin n) (c : ℕ) :
    IsRightmostInRow D r c ↔ (r, c) ∈ D ∧ ∀ c' : ℕ, (r, c') ∈ D → c' ≤ c := Iff.rfl

/-- Decidability of `IsRightmostInRow`. -/
instance instDecidableIsRightmostInRow (D : Diagram n) (r : Fin n) (c : ℕ) :
    Decidable (IsRightmostInRow D r c) :=
  decidable_of_iff ((r, c) ∈ D ∧ ∀ p ∈ D, p.1 = r → p.2 ≤ c) <| by
    rw [isRightmostInRow_def]
    exact ⟨fun ⟨h, hle⟩ ↦ ⟨h, fun c' hc' ↦ hle (r, c') hc' rfl⟩,
      fun ⟨h, hle⟩ ↦ ⟨h, fun ⟨_, c'⟩ hp hr ↦ by subst hr; exact hle c' hp⟩⟩

/-- The rightmost cell in a row belongs to the diagram. -/
theorem IsRightmostInRow.mem {D : Diagram n} {r : Fin n} {c : ℕ}
    (h : IsRightmostInRow D r c) : (r, c) ∈ D := h.1

/-- Every cell in row `r` lies weakly to the left of the rightmost cell. -/
theorem IsRightmostInRow.le_of_mem {D : Diagram n} {r : Fin n} {c c' : ℕ}
    (h : IsRightmostInRow D r c) (hc' : (r, c') ∈ D) : c' ≤ c := h.2 c' hc'

/-- Uniqueness of the rightmost cell in a given row. -/
theorem IsRightmostInRow.unique {D : Diagram n} {r : Fin n} {c₁ c₂ : ℕ}
    (h₁ : IsRightmostInRow D r c₁) (h₂ : IsRightmostInRow D r c₂) : c₁ = c₂ :=
  le_antisymm (h₂.le_of_mem h₁.mem) (h₁.le_of_mem h₂.mem)

/-- Any occupied row has a unique rightmost cell. -/
theorem existsUnique_isRightmostInRow_of_mem {D : Diagram n} {r : Fin n} {c₀ : ℕ}
    (hc₀ : (r, c₀) ∈ D) : ∃! c : ℕ, IsRightmostInRow D r c := by
  have hne : (diagramRowSet D r).Nonempty := ⟨c₀, mem_diagramRowSet_iff.mpr hc₀⟩
  have hrm : IsRightmostInRow D r ((diagramRowSet D r).max' hne) :=
    ⟨mem_diagramRowSet_iff.mp (Finset.max'_mem _ hne),
      fun c' hc' ↦ Finset.le_max' _ c' (mem_diagramRowSet_iff.mpr hc')⟩
  exact ⟨_, hrm, fun _ hc ↦ hc.unique hrm⟩

/-- In `skylineDiagram α`, `(r, c)` is rightmost in row `r` iff `c + 1 = α r`. -/
theorem isRightmostInRow_skylineDiagram_iff {α : Fin n → ℕ} {r : Fin n} {c : ℕ} :
    IsRightmostInRow (skylineDiagram α) r c ↔ c + 1 = α r := by
  rw [isRightmostInRow_def]
  constructor
  · rintro ⟨hmem, hmax⟩
    have hc : c < α r := mem_skylineDiagram_iff.mp hmem
    have hpred : α r - 1 ≤ c := hmax (α r - 1) (mem_skylineDiagram_iff.mpr (by omega))
    omega
  · intro heq
    exact ⟨mem_skylineDiagram_iff.mpr (by omega),
      fun c' hc' ↦ by have := mem_skylineDiagram_iff.mp hc'; omega⟩

/-- There exists an unoccupied cell strictly below row `r` in column `c`. -/
def HasEmptyBelow (D : Diagram n) (r : Fin n) (c : ℕ) : Prop :=
  ∃ r' : Fin n, r' < r ∧ (r', c) ∉ D

/-- Defining equivalence for `HasEmptyBelow`. -/
theorem hasEmptyBelow_def (D : Diagram n) (r : Fin n) (c : ℕ) :
    HasEmptyBelow D r c ↔ ∃ r' : Fin n, r' < r ∧ (r', c) ∉ D := Iff.rfl

/-- Decidability of `HasEmptyBelow`. -/
instance instDecidableHasEmptyBelow (D : Diagram n) (r : Fin n) (c : ℕ) :
    Decidable (HasEmptyBelow D r c) :=
  inferInstanceAs (Decidable (∃ r' : Fin n, r' < r ∧ (r', c) ∉ D))

/-- Row `r'` is the Kohnert target for moving `(r, c)` downward in column `c`: `r'` is the
largest row index strictly below `r` such that `(r', c) ∉ D`. -/
def IsKohnertTarget (D : Diagram n) (r r' : Fin n) (c : ℕ) : Prop :=
  r' < r ∧ (r', c) ∉ D ∧ ∀ s : Fin n, r' < s → s < r → (s, c) ∈ D

/-- Defining equivalence for `IsKohnertTarget`. -/
theorem isKohnertTarget_def (D : Diagram n) (r r' : Fin n) (c : ℕ) :
    IsKohnertTarget D r r' c ↔
      r' < r ∧ (r', c) ∉ D ∧ ∀ s : Fin n, r' < s → s < r → (s, c) ∈ D := Iff.rfl

/-- Decidability of `IsKohnertTarget`. -/
instance instDecidableIsKohnertTarget (D : Diagram n) (r r' : Fin n) (c : ℕ) :
    Decidable (IsKohnertTarget D r r' c) :=
  inferInstanceAs (Decidable (r' < r ∧ (r', c) ∉ D ∧ ∀ s : Fin n, r' < s → s < r → (s, c) ∈ D))

/-- Having a Kohnert target implies `HasEmptyBelow`. -/
theorem IsKohnertTarget.hasEmptyBelow {D : Diagram n} {r r' : Fin n} {c : ℕ}
    (h : IsKohnertTarget D r r' c) : HasEmptyBelow D r c := ⟨r', h.1, h.2.1⟩

/-- The Kohnert target row for `(r, c)` in `D` is unique. -/
theorem IsKohnertTarget.unique {D : Diagram n} {r r₁ r₂ : Fin n} {c : ℕ}
    (h₁ : IsKohnertTarget D r r₁ c) (h₂ : IsKohnertTarget D r r₂ c) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact absurd (h₁.2.2 r₂ hlt h₂.1) h₂.2.1
  · rfl
  · exact absurd (h₂.2.2 r₁ hgt h₁.1) h₁.2.1

/-- Whenever there is an empty cell below `(r, c)`, there is a unique Kohnert target row `r'`. -/
theorem existsUnique_isKohnertTarget_of_hasEmptyBelow {D : Diagram n} {r : Fin n} {c : ℕ}
    (h : HasEmptyBelow D r c) : ∃! r' : Fin n, IsKohnertTarget D r r' c := by
  let S : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ s < r ∧ (s, c) ∉ D
  have hne : S.Nonempty := by
    rcases h with ⟨r₀, hr₀, hnot⟩
    exact ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀, hnot⟩⟩
  rcases (Finset.mem_filter.mp (Finset.max'_mem S hne)).2 with ⟨hr'_lt, hr'_not⟩
  have htgt : IsKohnertTarget D r (S.max' hne) c := by
    refine ⟨hr'_lt, hr'_not, fun s hrs hsr ↦ ?_⟩
    by_contra hs_not
    have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsr, hs_not⟩
    exact not_le_of_gt hrs (Finset.le_max' S s hsS)
  exact ⟨S.max' hne, htgt, fun _ hr₂ ↦ hr₂.unique htgt⟩

/-- The diagram obtained from `D` by moving the cell `(r, c)` to `(r', c)` in column `c`. -/
def kohnertMove (D : Diagram n) (r r' : Fin n) (c : ℕ) : Diagram n :=
  insert (r', c) (D.erase (r, c))

/-- Defining equation for `kohnertMove`. -/
theorem kohnertMove_def (D : Diagram n) (r r' : Fin n) (c : ℕ) :
    kohnertMove D r r' c = insert (r', c) (D.erase (r, c)) := rfl

@[simp, grind =]
lemma mem_kohnertMove_iff {D : Diagram n} {r r' : Fin n} {c : ℕ} {p : Fin n × ℕ} :
    p ∈ kohnertMove D r r' c ↔ p = (r', c) ∨ (p ≠ (r, c) ∧ p ∈ D) := by
  simp only [kohnertMove_def, Finset.mem_insert, Finset.mem_erase]

/-- Moving an occupied cell `(r, c)` to an unoccupied cell `(r', c)` preserves cardinality. -/
theorem card_kohnertMove {D : Diagram n} {r r' : Fin n} {c : ℕ}
    (hmem : (r, c) ∈ D) (hnot : (r', c) ∉ D) : (kohnertMove D r r' c).card = D.card := by
  have hnot_e : (r', c) ∉ D.erase (r, c) := fun h ↦ hnot (Finset.mem_of_mem_erase h)
  rw [kohnertMove_def, Finset.card_insert_of_notMem hnot_e, Finset.card_erase_of_mem hmem]
  have hpos : 0 < D.card := Finset.card_pos.mpr ⟨(r, c), hmem⟩
  omega

/-- Moving an occupied cell `(r, c)` to an unoccupied cell `(r', c)` preserves all column counts. -/
theorem diagramColCount_kohnertMove {D : Diagram n} {r r' : Fin n} {c c' : ℕ}
    (hmem : (r, c) ∈ D) (hnot : (r', c) ∉ D) :
    diagramColCount (kohnertMove D r r' c) c' = diagramColCount D c' := by
  rw [← card_diagramColSet, ← card_diagramColSet]
  by_cases hcc' : c' = c
  · subst hcc'
    have hset : diagramColSet (kohnertMove D r r' c') c' =
        insert r' ((diagramColSet D c').erase r) := by ext s; simp [mem_kohnertMove_iff]
    have hmem_s : r ∈ diagramColSet D c' := mem_diagramColSet_iff.mpr hmem
    have hnot_s : r' ∉ (diagramColSet D c').erase r :=
      fun h ↦ hnot (mem_diagramColSet_iff.mp (Finset.mem_of_mem_erase h))
    rw [hset, Finset.card_insert_of_notMem hnot_s, Finset.card_erase_of_mem hmem_s]
    have hpos : 0 < (diagramColSet D c').card := Finset.card_pos.mpr ⟨r, hmem_s⟩
    omega
  · congr 1; ext s; simp [mem_kohnertMove_iff, hcc']

/-- Pointwise row-weight update formula for `kohnertMove`. -/
theorem diagramRowWeight_kohnertMove_apply {D : Diagram n} {r r' s : Fin n} {c : ℕ}
    (hne : r' ≠ r) (hmem : (r, c) ∈ D) (hnot : (r', c) ∉ D) :
    diagramRowWeight (kohnertMove D r r' c) s =
      if s = r' then diagramRowWeight D r' + 1
      else if s = r then diagramRowWeight D r - 1
      else diagramRowWeight D s := by
  rw [← card_diagramRowSet]
  by_cases hsr' : s = r'
  · subst hsr'
    have hset : diagramRowSet (kohnertMove D r s c) s = insert c (diagramRowSet D s) := by
      ext k; simp [mem_kohnertMove_iff, hne]
    rw [hset, Finset.card_insert_of_notMem (by simpa using hnot), card_diagramRowSet]; simp
  · by_cases hsr : s = r
    · subst hsr
      have hset : diagramRowSet (kohnertMove D s r' c) s = (diagramRowSet D s).erase c := by
        ext k; simp [mem_kohnertMove_iff, hne.symm]
      rw [hset, Finset.card_erase_of_mem (mem_diagramRowSet_iff.mpr hmem), card_diagramRowSet]
      simp [hsr']
    · have hset : diagramRowSet (kohnertMove D r r' c) s = diagramRowSet D s := by
        ext k; simp [mem_kohnertMove_iff, hsr', hsr]
      rw [hset, card_diagramRowSet]; simp [hsr', hsr]

/-- Functional row-weight update formula for `kohnertMove`. -/
theorem diagramRowWeight_kohnertMove {D : Diagram n} {r r' : Fin n} {c : ℕ}
    (hne : r' ≠ r) (hmem : (r, c) ∈ D) (hnot : (r', c) ∉ D) :
    diagramRowWeight (kohnertMove D r r' c) =
      Function.update (Function.update (diagramRowWeight D) r (diagramRowWeight D r - 1))
        r' (diagramRowWeight D r' + 1) := by
  ext s
  rw [diagramRowWeight_kohnertMove_apply hne hmem hnot, Function.update_apply,
    Function.update_apply]

/-- Moving an occupied cell downward to an unoccupied cell weakly increases dominance of the
row weight. -/
theorem compDominates_kohnertMove {D : Diagram n} {r r' : Fin n} {c : ℕ}
    (hlt : r' < r) (hmem : (r, c) ∈ D) (hnot : (r', c) ∉ D) :
    CompDominates (diagramRowWeight (kohnertMove D r r' c)) (diagramRowWeight D) := by
  intro k
  have hpos_r : 0 < diagramRowWeight D r := by
    rw [← card_diagramRowSet]; exact Finset.card_pos.mpr ⟨c, mem_diagramRowSet_iff.mpr hmem⟩
  have hwt := fun s ↦ diagramRowWeight_kohnertMove_apply (s := s) hlt.ne hmem hnot
  have hr'_eq : diagramRowWeight (kohnertMove D r r' c) r' = diagramRowWeight D r' + 1 := by
    simp only [hwt r', ite_true]
  have hr_eq : diagramRowWeight (kohnertMove D r r' c) r = diagramRowWeight D r - 1 := by
    simp only [hwt r, hlt.ne', ite_false, ite_true]
  by_cases hkr' : k < r'
  · refine le_of_eq (Finset.sum_congr rfl fun s hs ↦ ?_)
    have hsr' : s ≠ r' := (lt_of_le_of_lt (Finset.mem_Iic.mp hs) hkr').ne
    have hsr : s ≠ r := (lt_of_le_of_lt (Finset.mem_Iic.mp hs) (hkr'.trans hlt)).ne
    simp only [hwt s, hsr', hsr, ite_false]
  · push Not at hkr'
    have hr'_mem : r' ∈ Finset.Iic k := Finset.mem_Iic.mpr hkr'
    by_cases hkr : k < r
    · rw [← Finset.add_sum_erase _ _ hr'_mem, ← Finset.add_sum_erase _ _ hr'_mem, hr'_eq]
      have hrest : ∑ s ∈ (Finset.Iic k).erase r', diagramRowWeight (kohnertMove D r r' c) s =
          ∑ s ∈ (Finset.Iic k).erase r', diagramRowWeight D s :=
        Finset.sum_congr rfl fun s hs ↦ by
          rcases Finset.mem_erase.mp hs with ⟨hsr', hsk⟩
          have hsr : s ≠ r := (lt_of_le_of_lt (Finset.mem_Iic.mp hsk) hkr).ne
          simp only [hwt s, hsr', hsr, ite_false]
      omega
    · push Not at hkr
      have hr_mem : r ∈ (Finset.Iic k).erase r' :=
        Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_Iic.mpr hkr⟩
      rw [← Finset.add_sum_erase _ _ hr'_mem, ← Finset.add_sum_erase _ _ hr'_mem,
        ← Finset.add_sum_erase _ _ hr_mem, ← Finset.add_sum_erase _ _ hr_mem, hr'_eq, hr_eq]
      have hrest :
          ∑ s ∈ ((Finset.Iic k).erase r').erase r, diagramRowWeight (kohnertMove D r r' c) s =
          ∑ s ∈ ((Finset.Iic k).erase r').erase r, diagramRowWeight D s :=
        Finset.sum_congr rfl fun s hs ↦ by
          rcases Finset.mem_erase.mp hs with ⟨hsr, hs'⟩
          rcases Finset.mem_erase.mp hs' with ⟨hsr', _⟩
          simp only [hwt s, hsr', hsr, ite_false]
      omega

/-- Moving an occupied cell downward to an unoccupied cell strictly decreases the sum of row
indices. -/
theorem rowSum_kohnertMove_lt {D : Diagram n} {r r' : Fin n} {c : ℕ}
    (hlt : r' < r) (hmem : (r, c) ∈ D) (hnot : (r', c) ∉ D) :
    ∑ p ∈ kohnertMove D r r' c, (p.1 : ℕ) < ∑ p ∈ D, (p.1 : ℕ) := by
  have hnot_e : (r', c) ∉ D.erase (r, c) := fun h ↦ hnot (Finset.mem_of_mem_erase h)
  rw [kohnertMove_def, Finset.sum_insert hnot_e, ← Finset.add_sum_erase _ _ hmem]
  exact Nat.add_lt_add_right hlt _

/-- Single Kohnert step relation: `D'` is obtained from `D` by applying a valid Kohnert move to
the rightmost cell `(r, c)` of some row `r`, dropping it to its unique Kohnert target `(r', c)`. -/
def KohnertStep (D D' : Diagram n) : Prop :=
  ∃ r r' : Fin n, ∃ c : ℕ,
    IsRightmostInRow D r c ∧ IsKohnertTarget D r r' c ∧ D' = kohnertMove D r r' c

/-- Defining equivalence for `KohnertStep`. -/
theorem kohnertStep_def (D D' : Diagram n) :
    KohnertStep D D' ↔
      ∃ r r' : Fin n, ∃ c : ℕ,
        IsRightmostInRow D r c ∧ IsKohnertTarget D r r' c ∧ D' = kohnertMove D r r' c := Iff.rfl

/-- A single Kohnert step preserves diagram cardinality. -/
theorem KohnertStep.card_eq {D D' : Diagram n} (h : KohnertStep D D') : D'.card = D.card :=
  let ⟨_, _, _, hright, htgt, hD'⟩ := h; hD' ▸ card_kohnertMove hright.mem htgt.2.1

/-- A single Kohnert step preserves every column count. -/
theorem KohnertStep.diagramColCount_eq {D D' : Diagram n} (h : KohnertStep D D') (c' : ℕ) :
    diagramColCount D' c' = diagramColCount D c' :=
  let ⟨_, _, _, hright, htgt, hD'⟩ := h; hD' ▸ diagramColCount_kohnertMove hright.mem htgt.2.1

/-- A single Kohnert step preserves any strict upper bound on column indices. -/
theorem KohnertStep.maxCol_le {D D' : Diagram n} {M : ℕ} (h : KohnertStep D D')
    (hD : ∀ p ∈ D, p.2 < M) : ∀ p ∈ D', p.2 < M := by
  rcases h with ⟨r, _, c, hright, _, rfl⟩
  intro p hp
  rcases mem_kohnertMove_iff.mp hp with rfl | ⟨_, hpD⟩
  · exact hD (r, c) hright.mem
  · exact hD p hpD

/-- A single Kohnert step strictly decreases the sum of row indices. -/
theorem KohnertStep.rowSum_lt {D D' : Diagram n} (h : KohnertStep D D') :
    ∑ p ∈ D', (p.1 : ℕ) < ∑ p ∈ D, (p.1 : ℕ) :=
  let ⟨_, _, _, hright, htgt, hD'⟩ := h; hD' ▸ rowSum_kohnertMove_lt htgt.1 hright.mem htgt.2.1

/-- A single Kohnert step produces a strictly different diagram. -/
theorem KohnertStep.ne {D D' : Diagram n} (h : KohnertStep D D') : D ≠ D' :=
  fun heq ↦ Nat.lt_irrefl _ (heq ▸ h.rowSum_lt)

/-- A single Kohnert step increases the row weight in dominance order. -/
theorem KohnertStep.compDominates {D D' : Diagram n} (h : KohnertStep D D') :
    CompDominates (diagramRowWeight D') (diagramRowWeight D) :=
  let ⟨_, _, _, hright, htgt, hD'⟩ := h; hD' ▸ compDominates_kohnertMove htgt.1 hright.mem htgt.2.1

/-- Reachability by a finite (possibly empty) sequence of Kohnert steps. -/
def KohnertReach (D D' : Diagram n) : Prop := Relation.ReflTransGen KohnertStep D D'

/-- Defining equivalence for `KohnertReach`. -/
theorem kohnertReach_def (D D' : Diagram n) :
    KohnertReach D D' ↔ Relation.ReflTransGen KohnertStep D D' := Iff.rfl

/-- Every diagram is Kohnert-reachable from itself. -/
theorem kohnertReach_refl (D : Diagram n) : KohnertReach D D := Relation.ReflTransGen.refl

/-- A single Kohnert step gives Kohnert reachability. -/
theorem KohnertStep.kohnertReach {D D' : Diagram n} (h : KohnertStep D D') : KohnertReach D D' :=
  Relation.ReflTransGen.single h

/-- Transitivity of `KohnertReach`. -/
theorem KohnertReach.trans {D₁ D₂ D₃ : Diagram n}
    (h₁ : KohnertReach D₁ D₂) (h₂ : KohnertReach D₂ D₃) : KohnertReach D₁ D₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Kohnert reachability preserves diagram cardinality. -/
theorem KohnertReach.card_eq {D D' : Diagram n} (h : KohnertReach D D') : D'.card = D.card := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact hstep.card_eq.trans ih

/-- Kohnert reachability preserves every column count. -/
theorem KohnertReach.diagramColCount_eq {D D' : Diagram n} (h : KohnertReach D D') (c : ℕ) :
    diagramColCount D' c = diagramColCount D c := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact (hstep.diagramColCount_eq c).trans ih

/-- Kohnert reachability preserves any strict upper bound on column indices. -/
theorem KohnertReach.maxCol_le {D D' : Diagram n} {M : ℕ} (h : KohnertReach D D')
    (hD : ∀ p ∈ D, p.2 < M) : ∀ p ∈ D', p.2 < M := by
  induction h with
  | refl => exact hD
  | tail _ hstep ih => exact hstep.maxCol_le ih

/-- Kohnert reachability weakly decreases the sum of row indices. -/
theorem KohnertReach.rowSum_le {D D' : Diagram n} (h : KohnertReach D D') :
    ∑ p ∈ D', (p.1 : ℕ) ≤ ∑ p ∈ D, (p.1 : ℕ) := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact (le_of_lt hstep.rowSum_lt).trans ih

/-- Any nontrivial Kohnert reachability strictly decreases the sum of row indices. -/
theorem KohnertReach.rowSum_lt_of_ne {D D' : Diagram n} (h : KohnertReach D D') (hne : D ≠ D') :
    ∑ p ∈ D', (p.1 : ℕ) < ∑ p ∈ D, (p.1 : ℕ) := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, hstep, hreach⟩
  · exact absurd rfl hne
  · exact lt_of_le_of_lt (KohnertReach.rowSum_le hreach) hstep.rowSum_lt

/-- The Kohnert reachability relation is antisymmetric (hence a partial order on diagrams). -/
theorem KohnertReach.antisymm {D D' : Diagram n}
    (h₁ : KohnertReach D D') (h₂ : KohnertReach D' D) : D = D' := by
  by_contra hne
  have := h₁.rowSum_lt_of_ne hne
  have := h₂.rowSum_le
  omega

/-- Kohnert reachability increases row weights in dominance order. -/
theorem KohnertReach.compDominates {D D' : Diagram n} (h : KohnertReach D D') :
    CompDominates (diagramRowWeight D') (diagramRowWeight D) := by
  induction h with
  | refl => exact compDominates_refl _
  | tail _ hstep ih => exact compDominates_trans hstep.compDominates ih

/-- An antitone skyline diagram admits no Kohnert steps. -/
theorem not_kohnertStep_skylineDiagram_of_antitone {α : Fin n → ℕ} (hα : Antitone α)
    (D' : Diagram n) : ¬ KohnertStep (skylineDiagram α) D' := fun ⟨_, _, _, hright, htgt, _⟩ ↦
  htgt.2.1 (mem_skylineDiagram_iff.mpr
    (lt_of_lt_of_le (mem_skylineDiagram_iff.mp hright.mem) (hα htgt.1.le)))

/-- No diagram other than `skylineDiagram α` is Kohnert-reachable from an antitone skyline
diagram. -/
theorem KohnertReach.eq_of_antitone {α : Fin n → ℕ} (hα : Antitone α) {D : Diagram n}
    (h : KohnertReach (skylineDiagram α) D) : D = skylineDiagram α := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨E, hstep, _⟩
  · rfl
  · exact absurd hstep (not_kohnertStep_skylineDiagram_of_antitone hα E)

end KohnertMoves

/-! ### Kohnert Diagrams -/

section KohnertDiagrams

variable {n : ℕ}

/-- The finite set of all Kohnert diagrams reachable from `skylineDiagram α`. -/
noncomputable def kohnertDiagrams (α : Fin n → ℕ) : Finset (Diagram n) :=
  @Finset.filter _ (KohnertReach (skylineDiagram α)) (Classical.decPred _)
    (Finset.univ ×ˢ Finset.range (Finset.univ.sup α)).powerset

/-- Defining equation for `kohnertDiagrams`. -/
theorem kohnertDiagrams_def (α : Fin n → ℕ) :
    kohnertDiagrams α =
      @Finset.filter _ (KohnertReach (skylineDiagram α)) (Classical.decPred _)
        (Finset.univ ×ˢ Finset.range (Finset.univ.sup α)).powerset := rfl

/-- A diagram belongs to `kohnertDiagrams α` iff it is Kohnert-reachable from `skylineDiagram α`. -/
@[simp]
theorem mem_kohnertDiagrams_iff {α : Fin n → ℕ} {D : Diagram n} :
    D ∈ kohnertDiagrams α ↔ KohnertReach (skylineDiagram α) D := by
  simp only [kohnertDiagrams, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun hreach ↦ ⟨fun p hp ↦ Finset.mem_product.mpr ⟨Finset.mem_univ p.1,
    Finset.mem_range.mpr (hreach.maxCol_le (fun _ hq ↦ mem_skylineDiagram_col_lt_sup hq) p hp)⟩,
    hreach⟩⟩

/-- The skyline diagram of `α` always belongs to `kohnertDiagrams α`. -/
theorem skylineDiagram_mem_kohnertDiagrams (α : Fin n → ℕ) :
    skylineDiagram α ∈ kohnertDiagrams α := mem_kohnertDiagrams_iff.mpr (kohnertReach_refl _)

/-- `kohnertDiagrams α` is always nonempty. -/
theorem kohnertDiagrams_nonempty (α : Fin n → ℕ) : (kohnertDiagrams α).Nonempty :=
  ⟨skylineDiagram α, skylineDiagram_mem_kohnertDiagrams α⟩

/-- `kohnertDiagrams α` is closed under single Kohnert steps. -/
theorem mem_kohnertDiagrams_of_kohnertStep {α : Fin n → ℕ} {D D' : Diagram n}
    (hD : D ∈ kohnertDiagrams α) (hstep : KohnertStep D D') : D' ∈ kohnertDiagrams α :=
  mem_kohnertDiagrams_iff.mpr ((mem_kohnertDiagrams_iff.mp hD).trans hstep.kohnertReach)

/-- `kohnertDiagrams α` is closed under valid Kohnert moves. -/
theorem kohnertMove_mem_kohnertDiagrams {α : Fin n → ℕ} {D : Diagram n} {r r' : Fin n} {c : ℕ}
    (hD : D ∈ kohnertDiagrams α) (hright : IsRightmostInRow D r c)
    (htgt : IsKohnertTarget D r r' c) : kohnertMove D r r' c ∈ kohnertDiagrams α :=
  mem_kohnertDiagrams_of_kohnertStep hD ⟨r, r', c, hright, htgt, rfl⟩

/-- When `α` is weakly decreasing (antitone), `skylineDiagram α` is its sole Kohnert diagram. -/
theorem kohnertDiagrams_of_antitone {α : Fin n → ℕ} (hα : Antitone α) :
    kohnertDiagrams α = {skylineDiagram α} := by
  ext D
  simp only [mem_kohnertDiagrams_iff, Finset.mem_singleton]
  exact ⟨KohnertReach.eq_of_antitone hα, fun h ↦ h ▸ kohnertReach_refl _⟩

end KohnertDiagrams

/-! ### Column Shift Invariance -/

section ShiftInvariance

variable {n : ℕ}

/-- Prepend `k` completely filled columns `0, …, k - 1` and shift all cells of `D` right by `k`. -/
def shiftDiagramRight (D : Diagram n) (k : ℕ) : Diagram n :=
  (Finset.univ ×ˢ Finset.range k) ∪ D.image (fun p ↦ (p.1, p.2 + k))

/-- Defining equation for `shiftDiagramRight`. -/
theorem shiftDiagramRight_def (D : Diagram n) (k : ℕ) :
    shiftDiagramRight D k =
      (Finset.univ ×ˢ Finset.range k) ∪ D.image (fun p ↦ (p.1, p.2 + k)) := rfl

@[simp, grind =]
lemma mem_shiftDiagramRight_iff {D : Diagram n} {k : ℕ} {r : Fin n} {c : ℕ} :
    (r, c) ∈ shiftDiagramRight D k ↔ c < k ∨ ∃ c' : ℕ, c' + k = c ∧ (r, c') ∈ D := by
  simp only [shiftDiagramRight, Finset.mem_union, Finset.mem_product, Finset.mem_univ,
    Finset.mem_range, true_and, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro (h | ⟨⟨_, c'⟩, hmem, rfl, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c', h2, hmem⟩
  · rintro (h | ⟨c', h2, hmem⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(r, c'), hmem, rfl, h2⟩

/-- In the shifted region `c + k`, membership in `shiftDiagramRight D k` coincides with
membership in `D`. -/
theorem mem_shiftDiagramRight_add_iff {D : Diagram n} {k : ℕ} {r : Fin n} {c : ℕ} :
    (r, c + k) ∈ shiftDiagramRight D k ↔ (r, c) ∈ D := by
  rw [mem_shiftDiagramRight_iff]
  exact ⟨fun h ↦ h.elim (fun _ ↦ by omega) fun ⟨c', heq, hmem⟩ ↦
    (show c' = c by omega) ▸ hmem, fun hmem ↦ Or.inr ⟨c, rfl, hmem⟩⟩

/-- Shifting a diagram right by `0` leaves it unchanged. -/
@[simp]
theorem shiftDiagramRight_zero (D : Diagram n) : shiftDiagramRight D 0 = D := by
  ext ⟨r, c⟩; simp

/-- Iterated right shifts add their shift amounts. -/
theorem shiftDiagramRight_add (D : Diagram n) (k l : ℕ) :
    shiftDiagramRight (shiftDiagramRight D k) l = shiftDiagramRight D (k + l) := by
  ext ⟨r, c⟩
  simp only [mem_shiftDiagramRight_iff]
  constructor
  · rintro (hl | ⟨c₁, rfl, hk | ⟨c₂, rfl, hD⟩⟩)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨c₂, by omega, hD⟩
  · rintro (hkl | ⟨c₂, rfl, hD⟩)
    · by_cases hl : c < l
      · exact Or.inl hl
      · exact Or.inr ⟨c - l, by omega, Or.inl (by omega)⟩
    · exact Or.inr ⟨c₂ + k, by omega, Or.inr ⟨c₂, rfl, hD⟩⟩

/-- Shifting diagrams right by a fixed `k` is injective. -/
theorem shiftDiagramRight_injective (k : ℕ) :
    Function.Injective (fun D : Diagram n ↦ shiftDiagramRight D k) := fun _ _ h ↦ by
  ext ⟨r, c⟩
  simpa only [mem_shiftDiagramRight_add_iff, eq_iff_iff] using
    congrArg (fun E : Diagram n ↦ (r, c + k) ∈ E) h

/-- Shifting a skyline diagram right by `k` yields the skyline diagram of `compShiftRight α k`. -/
theorem shiftDiagramRight_skylineDiagram (α : Fin n → ℕ) (k : ℕ) :
    shiftDiagramRight (skylineDiagram α) k = skylineDiagram (compShiftRight α k) := by
  ext ⟨r, c⟩
  simp only [mem_shiftDiagramRight_iff, mem_skylineDiagram_iff, compShiftRight_apply]
  constructor
  · rintro (h | ⟨c', rfl, hc'⟩) <;> omega
  · intro hc
    by_cases hck : c < k
    · exact Or.inl hck
    · exact Or.inr ⟨c - k, by omega, by omega⟩

/-- Shifting a diagram right by `k` adds `k` to every row weight. -/
theorem diagramRowWeight_shiftDiagramRight (D : Diagram n) (k : ℕ) :
    diagramRowWeight (shiftDiagramRight D k) = compShiftRight (diagramRowWeight D) k := by
  ext r
  rw [compShiftRight_apply, ← card_diagramRowSet, ← card_diagramRowSet]
  have hset : diagramRowSet (shiftDiagramRight D k) r =
      Finset.range k ∪ (diagramRowSet D r).image (· + k) := by
    ext c
    simp only [mem_diagramRowSet_iff, mem_shiftDiagramRight_iff, Finset.mem_union,
      Finset.mem_range, Finset.mem_image]
    exact ⟨fun h ↦ h.elim Or.inl fun ⟨c', hc', hmem⟩ ↦ Or.inr ⟨c', hmem, hc'⟩,
      fun h ↦ h.elim Or.inl fun ⟨c', hmem, hc'⟩ ↦ Or.inr ⟨c', hc', hmem⟩⟩
  have hdisj : Disjoint (Finset.range k) ((diagramRowSet D r).image (· + k)) :=
    Finset.disjoint_left.mpr fun _ hc1 hc2 ↦ by
      rw [Finset.mem_range] at hc1
      rcases Finset.mem_image.mp hc2 with ⟨_, _, rfl⟩
      omega
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_range,
    Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h), Nat.add_comm]

private lemma isRightmostInRow_shiftDiagramRight_add_iff {D : Diagram n} {k : ℕ} {r : Fin n}
    {c : ℕ} : IsRightmostInRow (shiftDiagramRight D k) r (c + k) ↔ IsRightmostInRow D r c := by
  simp only [isRightmostInRow_def, mem_shiftDiagramRight_add_iff]
  refine and_congr_right fun _ ↦ ⟨fun h c' hc' ↦ ?_, fun h c' hc' ↦ ?_⟩
  · have := h (c' + k) (mem_shiftDiagramRight_add_iff.mpr hc'); omega
  · rcases mem_shiftDiagramRight_iff.mp hc' with hlt | ⟨c₁, rfl, hc₁⟩
    · omega
    · exact Nat.add_le_add_right (h c₁ hc₁) k

private lemma isKohnertTarget_shiftDiagramRight_add_iff {D : Diagram n} {k : ℕ} {r r' : Fin n}
    {c : ℕ} : IsKohnertTarget (shiftDiagramRight D k) r r' (c + k) ↔ IsKohnertTarget D r r' c := by
  simp only [isKohnertTarget_def, mem_shiftDiagramRight_add_iff]

private lemma kohnertMove_shiftDiagramRight_add (D : Diagram n) (k : ℕ) (r r' : Fin n) (c : ℕ) :
    kohnertMove (shiftDiagramRight D k) r r' (c + k) =
      shiftDiagramRight (kohnertMove D r r' c) k := by
  ext ⟨s, m⟩
  by_cases hmk : m < k
  · have hne1 : (s, m) ≠ (r', c + k) := fun h ↦ by have := (Prod.mk.inj h).2; omega
    have hne2 : (s, m) ≠ (r, c + k) := fun h ↦ by have := (Prod.mk.inj h).2; omega
    simp [mem_kohnertMove_iff, mem_shiftDiagramRight_iff, hmk, hne1, hne2]
  · obtain ⟨m₀, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hmk)
    simp only [mem_kohnertMove_iff, mem_shiftDiagramRight_add_iff, ne_eq, Prod.mk.injEq,
      Nat.add_right_cancel_iff]

private lemma kohnertStep_shiftDiagramRight_of {D₁ D₂ : Diagram n} {k : ℕ}
    (h : KohnertStep D₁ D₂) : KohnertStep (shiftDiagramRight D₁ k) (shiftDiagramRight D₂ k) := by
  rcases h with ⟨r, r', c, hright, htgt, rfl⟩
  exact ⟨r, r', c + k, isRightmostInRow_shiftDiagramRight_add_iff.mpr hright,
    isKohnertTarget_shiftDiagramRight_add_iff.mpr htgt,
    (kohnertMove_shiftDiagramRight_add D₁ k r r' c).symm⟩

private lemma exists_of_kohnertStep_shiftDiagramRight {D₁ E : Diagram n} {k : ℕ}
    (h : KohnertStep (shiftDiagramRight D₁ k) E) :
    ∃ D₂ : Diagram n, E = shiftDiagramRight D₂ k ∧ KohnertStep D₁ D₂ := by
  rcases h with ⟨r, r', c, hright, htgt, rfl⟩
  have hck : k ≤ c := by
    by_contra hlt
    exact htgt.2.1 (mem_shiftDiagramRight_iff.mpr (Or.inl (Nat.lt_of_not_ge hlt)))
  obtain ⟨c₀, rfl⟩ := Nat.exists_eq_add_of_le' hck
  exact ⟨kohnertMove D₁ r r' c₀, kohnertMove_shiftDiagramRight_add D₁ k r r' c₀,
    ⟨r, r', c₀, isRightmostInRow_shiftDiagramRight_add_iff.mp hright,
      isKohnertTarget_shiftDiagramRight_add_iff.mp htgt, rfl⟩⟩

private lemma exists_of_kohnertReach_shiftDiagramRight {D₁ E : Diagram n} {k : ℕ}
    (h : KohnertReach (shiftDiagramRight D₁ k) E) :
    ∃ D₂ : Diagram n, E = shiftDiagramRight D₂ k ∧ KohnertReach D₁ D₂ := by
  induction h with
  | refl => exact ⟨D₁, rfl, kohnertReach_refl D₁⟩
  | tail _ hstep ih =>
    rcases ih with ⟨D₂, rfl, hreach⟩
    rcases exists_of_kohnertStep_shiftDiagramRight hstep with ⟨D₃, rfl, hstep'⟩
    exact ⟨D₃, rfl, hreach.trans hstep'.kohnertReach⟩

/-- Uniform right shifting preserves and reflects `KohnertReach`. -/
theorem KohnertReach.shiftDiagramRight_iff {D₁ D₂ : Diagram n} {k : ℕ} :
    KohnertReach (shiftDiagramRight D₁ k) (shiftDiagramRight D₂ k) ↔ KohnertReach D₁ D₂ := by
  constructor
  · intro h
    rcases exists_of_kohnertReach_shiftDiagramRight h with ⟨_, heq, hreach⟩
    rwa [shiftDiagramRight_injective k heq]
  · intro h
    induction h with
    | refl => exact kohnertReach_refl _
    | tail _ hstep ih => exact ih.trans (kohnertStep_shiftDiagramRight_of hstep).kohnertReach

/-- Shifting `α` right by `k` maps `kohnertDiagrams α` bijectively onto
`kohnertDiagrams (compShiftRight α k)` via `shiftDiagramRight · k`. -/
theorem kohnertDiagrams_compShiftRight (α : Fin n → ℕ) (k : ℕ) :
    kohnertDiagrams (compShiftRight α k) =
      (kohnertDiagrams α).image (fun D ↦ shiftDiagramRight D k) := by
  ext E
  simp only [mem_kohnertDiagrams_iff, Finset.mem_image, ← shiftDiagramRight_skylineDiagram]
  exact ⟨fun h ↦ let ⟨D, hE, hreach⟩ := exists_of_kohnertReach_shiftDiagramRight h
      ⟨D, hreach, hE.symm⟩,
    fun ⟨_, hreach, hE⟩ ↦ hE ▸ KohnertReach.shiftDiagramRight_iff.mpr hreach⟩

end ShiftInvariance

/-! ### Kohnert Polynomials -/

section KohnertPolynomials

variable {n : ℕ}

/-- The Kohnert polynomial of a weak composition `α`, defined as the sum of row-weight monomials
over all Kohnert diagrams of `α`. -/
noncomputable def kohnertPolynomial (R : Type*) [CommSemiring R] (α : Fin n → ℕ) :
    MvPolynomial (Fin n) R :=
  ∑ D ∈ kohnertDiagrams α, compMonomial R (diagramRowWeight D)

/-- Defining equation for `kohnertPolynomial`. -/
theorem kohnertPolynomial_def (R : Type*) [CommSemiring R] (α : Fin n → ℕ) :
    kohnertPolynomial R α = ∑ D ∈ kohnertDiagrams α, compMonomial R (diagramRowWeight D) := rfl

/-- The Kohnert polynomial of an antitone weak composition is a single monomial. -/
theorem kohnertPolynomial_of_antitone (R : Type*) [CommSemiring R] {α : Fin n → ℕ}
    (hα : Antitone α) : kohnertPolynomial R α = compMonomial R α := by
  rw [kohnertPolynomial_def, kohnertDiagrams_of_antitone hα, Finset.sum_singleton,
    diagramRowWeight_skylineDiagram]

/-- Scalar-ring homomorphisms preserve Kohnert polynomials. -/
@[simp]
theorem map_kohnertPolynomial {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (α : Fin n → ℕ) :
    MvPolynomial.map f (kohnertPolynomial R α) = kohnertPolynomial S α := by
  simp only [kohnertPolynomial_def, map_sum, map_compMonomial]

/-- Shifting `α` uniformly by `k` multiplies its Kohnert polynomial by `∏ i, X i ^ k`. -/
theorem kohnertPolynomial_compShiftRight (R : Type*) [CommSemiring R] (α : Fin n → ℕ) (k : ℕ) :
    kohnertPolynomial R (compShiftRight α k) =
      (∏ i : Fin n, MvPolynomial.X i ^ k) * kohnertPolynomial R α := by
  rw [kohnertPolynomial_def, kohnertDiagrams_compShiftRight,
    Finset.sum_image (fun _ _ _ _ h ↦ shiftDiagramRight_injective k h),
    kohnertPolynomial_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun D _ ↦ by
    rw [diagramRowWeight_shiftDiagramRight, compMonomial_compShiftRight]

/-- The coefficient of `x^β` in `kohnertPolynomial R α` counts the Kohnert diagrams of `α` with
row weight `β`. -/
theorem coeff_kohnertPolynomial_eq_card (R : Type*) [CommSemiring R] (α β : Fin n → ℕ) :
    (kohnertPolynomial R α).coeff (compToFinsupp β) =
      (((kohnertDiagrams α).filter fun D ↦ diagramRowWeight D = β).card : R) := by
  rw [kohnertPolynomial_def, MvPolynomial.coeff_sum]
  simp only [coeff_compMonomial, Finset.sum_boole]

/-- If `diagramRowWeight` is injective on `kohnertDiagrams α`, then `kohnertPolynomial R α` is
multiplicity-free over any commutative semiring `R`. -/
theorem isMultiplicityFree_kohnertPolynomial_of_injOn (R : Type*) [CommSemiring R] {α : Fin n → ℕ}
    (hinj : Set.InjOn diagramRowWeight (kohnertDiagrams α : Set (Diagram n))) :
    (kohnertPolynomial R α).IsMultiplicityFree := by
  rw [kohnertPolynomial_def]
  exact MvPolynomial.isMultiplicityFree_sum_monomial_one_of_injOn
    (w := compToFinsupp ∘ diagramRowWeight) fun _ h₁ _ h₂ heq ↦
      hinj h₁ h₂ (compToFinsupp_injective heq)

/-- Over a commutative semiring of characteristic zero, `kohnertPolynomial R α` is
multiplicity-free iff `diagramRowWeight` is injective on `kohnertDiagrams α`. -/
theorem isMultiplicityFree_kohnertPolynomial_iff (R : Type*) [CommSemiring R] [CharZero R]
    (α : Fin n → ℕ) :
    (kohnertPolynomial R α).IsMultiplicityFree ↔
      Set.InjOn diagramRowWeight (kohnertDiagrams α : Set (Diagram n)) := by
  rw [kohnertPolynomial_def]
  have hiff := MvPolynomial.isMultiplicityFree_sum_monomial_one_iff (R := R)
    (s := kohnertDiagrams α) (w := fun D ↦ compToFinsupp (diagramRowWeight D))
  simpa only [compMonomial_def] using hiff.trans
    ⟨fun h _ h₁ _ h₂ heq ↦ h h₁ h₂ (congrArg compToFinsupp heq),
      fun h _ h₁ _ h₂ heq ↦ h h₁ h₂ (compToFinsupp_injective heq)⟩

/-- Uniform right shifting preserves and reflects multiplicity-freeness of Kohnert polynomials. -/
theorem isMultiplicityFree_kohnertPolynomial_compShiftRight_iff (R : Type*) [CommSemiring R]
    (α : Fin n → ℕ) (k : ℕ) :
    (kohnertPolynomial R (compShiftRight α k)).IsMultiplicityFree ↔
      (kohnertPolynomial R α).IsMultiplicityFree := by
  rw [kohnertPolynomial_compShiftRight]
  exact MvPolynomial.isMultiplicityFree_prod_univ_X_pow_mul_iff (fun _ ↦ k) _

end KohnertPolynomials

/-! ### Non-Vacuity and Multiplicity Witnesses -/

section Witnesses

private lemma skylineDiagram_finTwo_zero_one :
    skylineDiagram (![0, 1] : Fin 2 → ℕ) = {((1 : Fin 2), 0)} := by
  ext ⟨r, c⟩; fin_cases r <;> simp

private lemma kohnertStep_finTwo_zero_one :
    KohnertStep ({((1 : Fin 2), 0)} : Diagram 2) ({((0 : Fin 2), 0)} : Diagram 2) :=
  ⟨1, 0, 0, by decide, by decide, by decide⟩

private lemma not_kohnertStep_finTwo_zero_zero (D : Diagram 2) :
    ¬ KohnertStep ({((0 : Fin 2), 0)} : Diagram 2) D := by
  rintro ⟨_, r', _, hright, htgt, _⟩
  rcases Prod.mk.inj (Finset.mem_singleton.mp hright.mem) with ⟨rfl, rfl⟩
  exact absurd htgt.1 (Fin.not_lt_zero r')

/-- Concrete witness: `kohnertDiagrams ![0, 1]` consists of the two single-cell diagrams
`{(1, 0)}` and `{(0, 0)}`. -/
theorem kohnertDiagrams_finTwo_zero_one :
    kohnertDiagrams (![0, 1] : Fin 2 → ℕ) =
      {({((1 : Fin 2), 0)} : Diagram 2), ({((0 : Fin 2), 0)} : Diagram 2)} := by
  ext D
  rw [mem_kohnertDiagrams_iff, skylineDiagram_finTwo_zero_one]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨E, hstep, hreach⟩
    · exact Or.inl rfl
    · have hE : E = {((0 : Fin 2), 0)} := by
        rcases hstep with ⟨_, r', _, hright, htgt, rfl⟩
        rcases Prod.mk.inj (Finset.mem_singleton.mp hright.mem) with ⟨rfl, rfl⟩
        have hr' : r' = 0 := by
          fin_cases r'
          · rfl
          · exact absurd htgt.1 (by decide)
        subst hr'; decide
      subst hE
      rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨F, hstep', _⟩
      · exact Or.inr rfl
      · exact absurd hstep' (not_kohnertStep_finTwo_zero_zero F)
  · rintro (rfl | rfl)
    · exact kohnertReach_refl _
    · exact kohnertStep_finTwo_zero_one.kohnertReach

/-- Concrete witness: `kohnertPolynomial R ![0, 1] = X 0 + X 1`. -/
theorem kohnertPolynomial_finTwo_zero_one (R : Type*) [CommSemiring R] :
    kohnertPolynomial R (![0, 1] : Fin 2 → ℕ) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  have hne : ({((1 : Fin 2), 0)} : Diagram 2) ≠ {((0 : Fin 2), 0)} := by decide
  have hw1 : diagramRowWeight ({((1 : Fin 2), 0)} : Diagram 2) = ![0, 1] := by
    ext r; fin_cases r <;> decide
  have hw0 : diagramRowWeight ({((0 : Fin 2), 0)} : Diagram 2) = ![1, 0] := by
    ext r; fin_cases r <;> decide
  rw [kohnertPolynomial_def, kohnertDiagrams_finTwo_zero_one, Finset.sum_pair hne, hw1, hw0,
    compMonomial_eq_prod_X_pow, compMonomial_eq_prod_X_pow]
  simp [Fin.prod_univ_two, add_comm]

/-- Non-vacuity witness: `kohnertPolynomial R ![0, 1]` is multiplicity-free over every
commutative semiring `R`. -/
theorem isMultiplicityFree_kohnertPolynomial_finTwo_zero_one (R : Type*) [CommSemiring R] :
    (kohnertPolynomial R (![0, 1] : Fin 2 → ℕ)).IsMultiplicityFree := by
  rw [kohnertPolynomial_finTwo_zero_one]
  exact MvPolynomial.isMultiplicityFree_X_add_X_of_ne Fin.zero_ne_one

private lemma skylineDiagram_finThree_zero_one_two :
    skylineDiagram (![0, 1, 2] : Fin 3 → ℕ) =
      {((1 : Fin 3), 0), ((2 : Fin 3), 0), ((2 : Fin 3), 1)} := by
  ext ⟨r, c⟩; fin_cases r <;> simp; omega

/-- Multiplicity witness: `kohnertDiagrams ![0, 1, 2]` contains two distinct Kohnert diagrams
with the same row weight `(1, 1, 1)`. -/
theorem exists_distinct_kohnertDiagrams_same_weight_finThree :
    ∃ D₁ ∈ kohnertDiagrams (![0, 1, 2] : Fin 3 → ℕ),
      ∃ D₂ ∈ kohnertDiagrams (![0, 1, 2] : Fin 3 → ℕ),
        D₁ ≠ D₂ ∧ diagramRowWeight D₁ = diagramRowWeight D₂ := by
  let D₀ : Diagram 3 := {((1 : Fin 3), 0), ((2 : Fin 3), 0), ((2 : Fin 3), 1)}
  let E₁ : Diagram 3 := {((0 : Fin 3), 0), ((2 : Fin 3), 0), ((2 : Fin 3), 1)}
  let D₁ : Diagram 3 := {((0 : Fin 3), 0), ((1 : Fin 3), 1), ((2 : Fin 3), 0)}
  let E₂ : Diagram 3 := {((1 : Fin 3), 0), ((1 : Fin 3), 1), ((2 : Fin 3), 0)}
  let D₂ : Diagram 3 := {((0 : Fin 3), 1), ((1 : Fin 3), 0), ((2 : Fin 3), 0)}
  have hD₀ : D₀ ∈ kohnertDiagrams (![0, 1, 2] : Fin 3 → ℕ) := by
    have hEq : D₀ = skylineDiagram (![0, 1, 2] : Fin 3 → ℕ) :=
      skylineDiagram_finThree_zero_one_two.symm
    rw [hEq]; exact skylineDiagram_mem_kohnertDiagrams _
  have hstep1a : KohnertStep D₀ E₁ := ⟨1, 0, 0, by decide, by decide, by decide⟩
  have hstep1b : KohnertStep E₁ D₁ := ⟨2, 1, 1, by decide, by decide, by decide⟩
  have hstep2a : KohnertStep D₀ E₂ := ⟨2, 1, 1, by decide, by decide, by decide⟩
  have hstep2b : KohnertStep E₂ D₂ := ⟨1, 0, 1, by decide, by decide, by decide⟩
  have hD₁ : D₁ ∈ kohnertDiagrams (![0, 1, 2] : Fin 3 → ℕ) :=
    mem_kohnertDiagrams_of_kohnertStep (mem_kohnertDiagrams_of_kohnertStep hD₀ hstep1a) hstep1b
  have hD₂ : D₂ ∈ kohnertDiagrams (![0, 1, 2] : Fin 3 → ℕ) :=
    mem_kohnertDiagrams_of_kohnertStep (mem_kohnertDiagrams_of_kohnertStep hD₀ hstep2a) hstep2b
  exact ⟨D₁, hD₁, D₂, hD₂, by decide, by ext r; fin_cases r <;> decide⟩

/-- Negative witness: over any commutative semiring of characteristic zero,
`kohnertPolynomial R ![0, 1, 2]` is not multiplicity-free. -/
theorem not_isMultiplicityFree_kohnertPolynomial_finThree_zero_one_two
    (R : Type*) [CommSemiring R] [CharZero R] :
    ¬ (kohnertPolynomial R (![0, 1, 2] : Fin 3 → ℕ)).IsMultiplicityFree := by
  rw [isMultiplicityFree_kohnertPolynomial_iff]
  intro hinj
  rcases exists_distinct_kohnertDiagrams_same_weight_finThree with ⟨_, h₁, _, h₂, hne, hwt⟩
  exact hne (hinj h₁ h₂ hwt)

end Witnesses

end KeyPolynomial
