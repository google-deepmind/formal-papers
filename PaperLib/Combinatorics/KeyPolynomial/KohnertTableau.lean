module

public import PaperLib.Combinatorics.KeyPolynomial.KohnertPlacement

/-!
# Kohnert Tableaux and the Greedy Kohnert Labeling Bijection

This module formalizes Assaf--Searles Kohnert tableaux of weak-composition content `α : Fin n → ℕ`,
proves that the underlying cell diagram of every Kohnert tableau belongs to `kohnertDiagrams α`,
constructs the right-to-left, bottom-to-top greedy Kohnert labeling algorithm `kohnertLabel α D`,
and establishes that `kohnertLabel α` restricts to a bijection between `kohnertDiagrams α` and
`KohnertTableau α`.

Rows are indexed by `Fin n` from bottom (`0`) to top (`n - 1`), and columns are indexed by `ℕ`
from left (`0`) to right. Single-column greedy labeling (`kohnertLabelCandidates`,
`kohnertLabelCol`) and a column-peeling recurrence (`kohnertLabel_peel_col_zero`) are provided so
downstream constructions on Kohnert diagrams can reason directly about how column `0` is labeled
from column `1`.

## Main declarations

- `KeyPolynomial.KohnertTableau`, `KeyPolynomial.KohnertTableau.eq_of_label_eq`,
  `KeyPolynomial.instDecidableEqKohnertTableau`, `KeyPolynomial.skylineKohnertTableau`:
  Kohnert tableaux of content `α`, label extensionality, decidable equality, and the skyline
  Kohnert tableau.
- `KeyPolynomial.KohnertTableau.placement`,
  `KeyPolynomial.KohnertTableau.isKohnertPlacement_placement`,
  `KeyPolynomial.KohnertTableau.diagram_mem_kohnertDiagrams`,
  `KeyPolynomial.KohnertTableau.card_diagramColSet`,
  `KeyPolynomial.KohnertTableau.card_diagramColSet_filter_ge_le`,
  `KeyPolynomial.KohnertTableau.card_diagramColSet_succ_filter_gt_le`:
  canonical Kohnert placement of a Kohnert tableau, membership of its diagram in
  `kohnertDiagrams α`, and column-counting bounds above a row cutoff.
- `KeyPolynomial.kohnertLabelCandidates`, `KeyPolynomial.kohnertLabelCol`,
  `KeyPolynomial.kohnertLabelCol_sound`, `KeyPolynomial.kohnertLabel`,
  `KeyPolynomial.kohnertLabel_diagram_eq`, `KeyPolynomial.kohnertLabel_peel_col_zero`,
  `KeyPolynomial.kohnertLabelCol_eq_of_lt`:
  the greedy Kohnert labeling algorithm, soundness, column-peeling recurrence, and bottom-up
  prefix agreement.
- `KeyPolynomial.kohnertLabel_diagram`, `KeyPolynomial.KohnertTableau.diagram_injective`,
  `KeyPolynomial.isSome_kohnertLabel_iff`, `KeyPolynomial.kohnertDiagramsEquivKohnertTableaux`,
  `KeyPolynomial.kohnertLabelDiagrams`, `KeyPolynomial.instFintypeKohnertTableau`,
  `KeyPolynomial.kohnertDiagrams_finThree_zero_two_one`,
  `KeyPolynomial.card_kohnertTableau_finThree_zero_two_one`:
  uniqueness, termination characterization on `kohnertDiagrams α`, equivalence with
  `kohnertDiagrams α`, finite enumeration, and concrete benchmarks for `![0, 2, 1]`.

## References

* Jianping Pan, Tianyi Yu, *A bijection between $K$-Kohnert diagrams and reverse set-valued
  tableaux*, arXiv:2206.08993 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace KeyPolynomial

/-! ### Kohnert Tableaux and Basic Properties -/

section KohnertTableau

variable {n : ℕ}

/-- A Kohnert tableau with weak-composition content `α : Fin n → ℕ` consists of an underlying cell
diagram `diagram : Diagram n` together with a partial cell labeling
`label : Fin n → ℕ → Option (Fin n)` supported on `diagram` satisfying the four Assaf--Searles
column-content, row-bound, weak-descent, and inversion-resolution conditions. -/
@[ext]
structure KohnertTableau (α : Fin n → ℕ) where
  /-- The underlying finite cell diagram of the Kohnert tableau. -/
  diagram : Diagram n
  /-- The partial assignment of labels in `Fin n` to grid positions `(r, c) : Fin n × ℕ`. -/
  label : Fin n → ℕ → Option (Fin n)
  /-- A grid position carries a label if and only if it belongs to `diagram`. -/
  isSome_iff' : ∀ (r : Fin n) (c : ℕ), (label r c).isSome ↔ (r, c) ∈ diagram
  /-- Column `c` contains each label `i` with `c < α i` at a unique row, and no other labels. -/
  col_content' : ∀ (c : ℕ) (i : Fin n),
    (c < α i ↔ ∃ r : Fin n, label r c = some i) ∧
    (∀ r₁ r₂ : Fin n, label r₁ c = some i → label r₂ c = some i → r₁ = r₂)
  /-- Every label `i` appearing in row `r` satisfies `r ≤ i`. -/
  entry_ge_row' : ∀ (r : Fin n) (c : ℕ) (i : Fin n), label r c = some i → r ≤ i
  /-- If label `i` appears at `(r, c)` and `(r', c + 1)`, then `r' ≤ r`. -/
  row_weak_col' : ∀ (r r' : Fin n) (c : ℕ) (i : Fin n),
    label r c = some i → label r' (c + 1) = some i → r' ≤ r
  /-- If `i < j` both appear in column `c` with `j` strictly below `i` (`r₂ < r₁`), then `i` also
  appears in column `c + 1` strictly above `r₂`. -/
  inversion_above' : ∀ (r₁ r₂ : Fin n) (c : ℕ) (i j : Fin n),
    i < j → r₂ < r₁ → label r₁ c = some i → label r₂ c = some j →
      ∃ r' : Fin n, r₂ < r' ∧ label r' (c + 1) = some i

@[simp, grind =]
lemma KohnertTableau.isSome_label_iff {α : Fin n → ℕ} (T : KohnertTableau α) (r : Fin n) (c : ℕ) :
    (T.label r c).isSome ↔ (r, c) ∈ T.diagram :=
  T.isSome_iff' r c

@[simp, grind =]
lemma KohnertTableau.label_eq_none_iff {α : Fin n → ℕ} (T : KohnertTableau α) (r : Fin n)
    (c : ℕ) : T.label r c = none ↔ (r, c) ∉ T.diagram := by
  rw [← Option.not_isSome_iff_eq_none, T.isSome_label_iff]

/-- Any cell carrying a label `some i` in `T` belongs to `T.diagram`. -/
theorem KohnertTableau.mem_diagram_of_label_eq_some {α : Fin n → ℕ} {T : KohnertTableau α}
    {r : Fin n} {c : ℕ} {i : Fin n} (h : T.label r c = some i) : (r, c) ∈ T.diagram :=
  (T.isSome_label_iff r c).mp (by simp [h])

/-- If label `i` appears in column `c` of `T`, then `c < α i`. -/
theorem KohnertTableau.lt_apply_of_label_eq_some {α : Fin n → ℕ} {T : KohnertTableau α}
    {r : Fin n} {c : ℕ} {i : Fin n} (h : T.label r c = some i) : c < α i :=
  (T.col_content' c i).1.mpr ⟨r, h⟩

/-- Whenever `c < α i`, label `i` appears in some row of column `c` of `T`. -/
theorem KohnertTableau.exists_row_of_lt {α : Fin n → ℕ} (T : KohnertTableau α) {c : ℕ}
    {i : Fin n} (hc : c < α i) : ∃ r : Fin n, T.label r c = some i :=
  (T.col_content' c i).1.mp hc

/-- Each label `i` appears at most once in any column `c` of `T`. -/
theorem KohnertTableau.row_unique {α : Fin n → ℕ} {T : KohnertTableau α} {c : ℕ}
    {i r₁ r₂ : Fin n} (h₁ : T.label r₁ c = some i) (h₂ : T.label r₂ c = some i) : r₁ = r₂ :=
  (T.col_content' c i).2 r₁ r₂ h₁ h₂

/-- Every entry `i` in row `r` of `T` satisfies `r ≤ i`. -/
theorem KohnertTableau.entry_ge_row {α : Fin n → ℕ} {T : KohnertTableau α} {r : Fin n} {c : ℕ}
    {i : Fin n} (h : T.label r c = some i) : r ≤ i :=
  T.entry_ge_row' r c i h

/-- Equal labels in adjacent columns `c` and `c + 1` weakly descend from left to right. -/
theorem KohnertTableau.row_weak_col {α : Fin n → ℕ} {T : KohnertTableau α} {r r' : Fin n} {c : ℕ}
    {i : Fin n} (h : T.label r c = some i) (h' : T.label r' (c + 1) = some i) : r' ≤ r :=
  T.row_weak_col' r r' c i h h'

/-- Inversion resolution in column `c` of `T`: if `i < j` and `j` sits below `i` in column `c`,
then `i` appears strictly above `j` in column `c + 1`. -/
theorem KohnertTableau.inversion_above {α : Fin n → ℕ} {T : KohnertTableau α} {r₁ r₂ : Fin n}
    {c : ℕ} {i j : Fin n} (hij : i < j) (hr : r₂ < r₁) (hi : T.label r₁ c = some i)
    (hj : T.label r₂ c = some j) : ∃ r' : Fin n, r₂ < r' ∧ T.label r' (c + 1) = some i :=
  T.inversion_above' r₁ r₂ c i j hij hr hi hj

/-- Every cell of `T.diagram` has column index strictly less than `Finset.univ.sup α`. -/
theorem KohnertTableau.col_lt_sup_of_mem_diagram {α : Fin n → ℕ} {T : KohnertTableau α}
    {p : Fin n × ℕ} (hp : p ∈ T.diagram) : p.2 < Finset.univ.sup α := by
  rcases Option.isSome_iff_exists.mp ((T.isSome_label_iff p.1 p.2).mpr hp) with ⟨i, hi⟩
  exact lt_of_lt_of_le (T.lt_apply_of_label_eq_some hi) (Finset.le_sup (f := α) (Finset.mem_univ i))

/-- Outside columns `< Finset.univ.sup α`, every label of `T` is `none`. -/
theorem KohnertTableau.label_eq_none_of_sup_le {α : Fin n → ℕ} (T : KohnertTableau α) (r : Fin n)
    {c : ℕ} (hc : Finset.univ.sup α ≤ c) : T.label r c = none :=
  (T.label_eq_none_iff r c).mpr fun hmem ↦ not_lt_of_ge hc (T.col_lt_sup_of_mem_diagram hmem)

/-- Two Kohnert tableaux with the same pointwise `label` function are equal. -/
theorem KohnertTableau.eq_of_label_eq {α : Fin n → ℕ} {T₁ T₂ : KohnertTableau α}
    (h : ∀ r c, T₁.label r c = T₂.label r c) : T₁ = T₂ := by
  refine KohnertTableau.ext ?_ (funext fun r ↦ funext (h r))
  ext ⟨r, c⟩
  rw [← T₁.isSome_label_iff, ← T₂.isSome_label_iff, h r c]

/-- Decidable equality on `KohnertTableau α`, checked on the finite box
`Fin n × range (Finset.univ.sup α)`. -/
instance instDecidableEqKohnertTableau (α : Fin n → ℕ) : DecidableEq (KohnertTableau α) :=
  fun T₁ T₂ ↦
    decidable_of_iff
      (∀ r : Fin n, ∀ c ∈ Finset.range (Finset.univ.sup α), T₁.label r c = T₂.label r c)
      ⟨fun h ↦ KohnertTableau.eq_of_label_eq fun r c ↦ by
        by_cases hc : c < Finset.univ.sup α
        · exact h r c (Finset.mem_range.mpr hc)
        · rw [T₁.label_eq_none_of_sup_le r (Nat.le_of_not_lt hc),
            T₂.label_eq_none_of_sup_le r (Nat.le_of_not_lt hc)],
       fun h _ _ _ ↦ h ▸ rfl⟩

/-- The canonical Kohnert tableau on `skylineDiagram α`, filling every cell `(r, c)` with `c < α r`
by its row index `r`. -/
@[expose]
def skylineKohnertTableau (α : Fin n → ℕ) : KohnertTableau α where
  diagram := skylineDiagram α
  label r c := if c < α r then some r else none
  isSome_iff' r c := by by_cases hc : c < α r <;> simp [hc]
  col_content' c i := by
    refine ⟨⟨fun hc ↦ ⟨i, by simp [hc]⟩, ?_⟩, ?_⟩
    · rintro ⟨r, hr⟩; split_ifs at hr with hc; cases hr; exact hc
    · intro r₁ r₂ h₁ h₂
      split_ifs at h₁ with hc₁; split_ifs at h₂ with hc₂
      cases h₁; cases h₂; rfl
  entry_ge_row' r c i h := by split_ifs at h; cases h; exact le_rfl
  row_weak_col' r r' c i h h' := by
    split_ifs at h; split_ifs at h'; cases h; cases h'; exact le_rfl
  inversion_above' r₁ r₂ c i j hij hr hi hj := by
    split_ifs at hi; split_ifs at hj; cases hi; cases hj
    exact absurd hij (not_lt_of_gt hr)

@[simp]
lemma skylineKohnertTableau_diagram (α : Fin n → ℕ) :
    (skylineKohnertTableau α).diagram = skylineDiagram α := rfl

@[simp, grind =]
lemma skylineKohnertTableau_label (α : Fin n → ℕ) (r : Fin n) (c : ℕ) :
    (skylineKohnertTableau α).label r c = if c < α r then some r else none := rfl

/-- `KohnertTableau α` is always inhabited by `skylineKohnertTableau α`. -/
instance instInhabitedKohnertTableau (α : Fin n → ℕ) : Inhabited (KohnertTableau α) :=
  ⟨skylineKohnertTableau α⟩

end KohnertTableau

/-! ### Underlying Diagram Placement and Membership in `kohnertDiagrams` -/

section UnderlyingDiagram

variable {n : ℕ}

/-- The canonical Kohnert placement extracted from a Kohnert tableau `T`, sending `(i, c)` with
`c < α i` to the unique row of column `c` labeled `i` (and defaulting to `i` when `α i ≤ c`). -/
@[expose]
def KohnertTableau.placement {α : Fin n → ℕ} (T : KohnertTableau α) (i : Fin n) (c : ℕ) : Fin n :=
  if h : (Finset.univ.filter fun r : Fin n ↦ T.label r c = some i).Nonempty then
    (Finset.univ.filter fun r : Fin n ↦ T.label r c = some i).min' h
  else
    i

/-- Defining equation for `KohnertTableau.placement`. -/
theorem KohnertTableau.placement_def {α : Fin n → ℕ} (T : KohnertTableau α) (i : Fin n) (c : ℕ) :
    T.placement i c =
      if h : (Finset.univ.filter fun r : Fin n ↦ T.label r c = some i).Nonempty then
        (Finset.univ.filter fun r : Fin n ↦ T.label r c = some i).min' h
      else
        i := rfl

/-- For `c < α i`, cell `(T.placement i c, c)` carries label `some i` in `T`. -/
@[simp, grind =]
theorem KohnertTableau.label_placement_of_lt {α : Fin n → ℕ} (T : KohnertTableau α) {i : Fin n}
    {c : ℕ} (hc : c < α i) : T.label (T.placement i c) c = some i := by
  rcases T.exists_row_of_lt hc with ⟨r, hr⟩
  have hne : (Finset.univ.filter fun x : Fin n ↦ T.label x c = some i).Nonempty :=
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  simp only [KohnertTableau.placement_def, hne, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

/-- Characterization of `T.placement i c = r` when `c < α i`. -/
theorem KohnertTableau.placement_eq_iff {α : Fin n → ℕ} (T : KohnertTableau α) {i r : Fin n}
    {c : ℕ} (hc : c < α i) : T.placement i c = r ↔ T.label r c = some i :=
  ⟨fun h ↦ h ▸ T.label_placement_of_lt hc,
   fun hr ↦ T.row_unique (T.label_placement_of_lt hc) hr⟩

/-- The placement map `T.placement` of any Kohnert tableau `T` is a valid Kohnert placement of `α`
onto `T.diagram`. -/
theorem KohnertTableau.isKohnertPlacement_placement {α : Fin n → ℕ} (T : KohnertTableau α) :
    IsKohnertPlacement α T.diagram T.placement := by
  refine ⟨fun i c hc ↦ T.mem_diagram_of_label_eq_some (T.label_placement_of_lt hc), ?_, ?_,
    fun i c hc ↦ T.entry_ge_row (T.label_placement_of_lt hc), fun i c hc1 ↦
      T.row_weak_col (T.label_placement_of_lt (Nat.lt_of_succ_lt hc1))
        (T.label_placement_of_lt hc1)⟩
  · intro ⟨r, c⟩ hp
    rcases Option.isSome_iff_exists.mp ((T.isSome_label_iff r c).mpr hp) with ⟨i, hi⟩
    exact ⟨i, T.lt_apply_of_label_eq_some hi,
      (T.placement_eq_iff (T.lt_apply_of_label_eq_some hi)).mpr hi⟩
  · intro c i₁ i₂ h₁ h₂ heq
    exact Option.some.inj
      ((T.label_placement_of_lt h₁).symm.trans (heq ▸ T.label_placement_of_lt h₂))

/-- The underlying diagram of every Kohnert tableau of content `α` is a Kohnert diagram of `α`. -/
theorem KohnertTableau.diagram_mem_kohnertDiagrams {α : Fin n → ℕ} (T : KohnertTableau α) :
    T.diagram ∈ kohnertDiagrams α :=
  mem_kohnertDiagrams_iff_exists_placement.mpr ⟨T.placement, T.isKohnertPlacement_placement⟩

private lemma card_diagramColSet_of_placement {α : Fin n → ℕ} {D : Diagram n}
    {P : Fin n → ℕ → Fin n} (hP : IsKohnertPlacement α D P) (c : ℕ) :
    (diagramColSet D c).card = (Finset.univ.filter (c < α ·)).card := by
  symm
  refine Finset.card_bij (fun i _ ↦ P i c)
    (fun i hi ↦ mem_diagramColSet_iff.mpr (hP.1 i c (Finset.mem_filter.mp hi).2))
    (fun i₁ h₁ i₂ h₂ heq ↦
      hP.2.2.1 c i₁ i₂ (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 heq)
    fun r hr ↦ ?_
  rcases hP.2.1 (r, c) (mem_diagramColSet_iff.mp hr) with ⟨i, hc, hPic⟩
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩, hPic⟩

/-- Column `c` of `T.diagram` contains exactly `(Finset.univ.filter (c < α ·)).card` cells. -/
theorem KohnertTableau.card_diagramColSet {α : Fin n → ℕ} (T : KohnertTableau α) (c : ℕ) :
    (diagramColSet T.diagram c).card = (Finset.univ.filter (c < α ·)).card :=
  card_diagramColSet_of_placement T.isKohnertPlacement_placement c

/-- The number of cells weakly above row `g` in column `c` of a Kohnert tableau `T` is at most the
number of indices `i ≥ g` with `c < α i`. -/
theorem KohnertTableau.card_diagramColSet_filter_ge_le {α : Fin n → ℕ} (T : KohnertTableau α)
    (c : ℕ) (g : Fin n) :
    ((diagramColSet T.diagram c).filter (g ≤ ·)).card ≤
      (Finset.univ.filter fun i : Fin n ↦ g ≤ i ∧ c < α i).card := by
  have hsub :
      (diagramColSet T.diagram c).filter (g ≤ ·) ⊆
        (Finset.univ.filter fun i : Fin n ↦ g ≤ i ∧ c < α i).image (fun i ↦ T.placement i c) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrD, hgr⟩
    rcases T.isKohnertPlacement_placement.2.1 (r, c) (mem_diagramColSet_iff.mp hrD) with
      ⟨i, hci, hpi⟩
    dsimp only at hci hpi
    have hri : r ≤ i := hpi ▸ T.entry_ge_row (T.label_placement_of_lt hci)
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgr.trans hri, hci⟩, hpi⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- In any Kohnert tableau `T`, column `c + 1` has no more cells strictly above row `k` than
column `c` does. -/
theorem KohnertTableau.card_diagramColSet_succ_filter_gt_le {α : Fin n → ℕ} (T : KohnertTableau α)
    (c : ℕ) (k : Fin n) :
    ((diagramColSet T.diagram (c + 1)).filter (k < ·)).card ≤
      ((diagramColSet T.diagram c).filter (k < ·)).card := by
  have hP := T.isKohnertPlacement_placement
  let S : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ c + 1 < α i ∧ k < T.placement i (c + 1)
  have h1 : (diagramColSet T.diagram (c + 1)).filter (k < ·) =
      S.image (fun i ↦ T.placement i (c + 1)) := by
    ext r'
    simp only [Finset.mem_filter, mem_diagramColSet_iff, Finset.mem_image, S, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨hr'D, hkr'⟩ ↦
      let ⟨i, hc1, hpi⟩ := hP.2.1 (r', c + 1) hr'D; ⟨i, ⟨hc1, hpi.symm ▸ hkr'⟩, hpi⟩,
      fun ⟨i, ⟨hc1, hki⟩, hpi⟩ ↦ hpi ▸ ⟨hP.1 i (c + 1) hc1, hki⟩⟩
  have hcard1 : ((diagramColSet T.diagram (c + 1)).filter (k < ·)).card = S.card := by
    rw [h1]
    exact Finset.card_image_of_injOn fun i₁ h₁' i₂ h₂' heq ↦
      hP.2.2.1 (c + 1) i₁ i₂ (Finset.mem_filter.mp h₁').2.1 (Finset.mem_filter.mp h₂').2.1 heq
  have hsub2 : S.image (fun i ↦ T.placement i c) ⊆
      (diagramColSet T.diagram c).filter (k < ·) := fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨i, hiS, rfl⟩
    rcases (Finset.mem_filter.mp hiS).2 with ⟨hc1, hki⟩
    exact Finset.mem_filter.mpr
      ⟨mem_diagramColSet_iff.mpr (hP.1 i c (Nat.lt_of_succ_lt hc1)),
        lt_of_lt_of_le hki (hP.2.2.2.2 i c hc1)⟩
  have hcard2 : S.card = (S.image (fun i ↦ T.placement i c)).card :=
    (Finset.card_image_of_injOn fun i₁ h₁' i₂ h₂' heq ↦
      hP.2.2.1 c i₁ i₂ (Nat.lt_of_succ_lt (Finset.mem_filter.mp h₁').2.1)
        (Nat.lt_of_succ_lt (Finset.mem_filter.mp h₂').2.1) heq).symm
  rw [hcard1, hcard2]
  exact Finset.card_le_card hsub2

end UnderlyingDiagram

/-! ### Greedy Kohnert Labeling Algorithm -/

section GreedyAlgorithm

variable {n : ℕ}

/-- The candidate set of unused labels in `remLabels` eligible to be placed at row `r`, namely
those not appearing strictly above row `r` in the next column to the right. -/
@[expose]
def kohnertLabelCandidates (remLabels : Finset (Fin n)) (nextCol : Fin n → Option (Fin n))
    (r : Fin n) : Finset (Fin n) :=
  remLabels.filter fun i ↦ ∀ r' : Fin n, r < r' → nextCol r' ≠ some i

/-- Defining equation for `kohnertLabelCandidates`. -/
theorem kohnertLabelCandidates_def (remLabels : Finset (Fin n))
    (nextCol : Fin n → Option (Fin n)) (r : Fin n) :
    kohnertLabelCandidates remLabels nextCol r =
      remLabels.filter fun i ↦ ∀ r' : Fin n, r < r' → nextCol r' ≠ some i := rfl

/-- Membership characterization for `kohnertLabelCandidates`: `i` is a candidate at row `r` iff
`i ∈ remLabels` and `i` does not appear strictly above row `r` in `nextCol`. -/
lemma mem_kohnertLabelCandidates_iff {remLabels : Finset (Fin n)}
    {nextCol : Fin n → Option (Fin n)} {r i : Fin n} :
    i ∈ kohnertLabelCandidates remLabels nextCol r ↔
      i ∈ remLabels ∧ ∀ r' : Fin n, r < r' → nextCol r' ≠ some i :=
  Finset.mem_filter

private def kohnertLabelColSteps (nextCol : Fin n → Option (Fin n)) :
    List (Fin n) → Finset (Fin n) → Option (Fin n → Option (Fin n))
  | [], remLabels => if remLabels = ∅ then some (fun _ ↦ none) else none
  | r :: rs, remLabels =>
    let cand := kohnertLabelCandidates remLabels nextCol r
    if h : cand.Nonempty then
      let i := cand.min' h
      if r ≤ i then
        (kohnertLabelColSteps nextCol rs (remLabels.erase i)).map fun col ↦
          Function.update col r (some i)
      else
        none
    else
      none

@[simp]
private lemma kohnertLabelColSteps_nil (nextCol : Fin n → Option (Fin n))
    (remLabels : Finset (Fin n)) :
    kohnertLabelColSteps nextCol [] remLabels =
      if remLabels = ∅ then some (fun _ ↦ none) else none := rfl

@[simp]
private lemma kohnertLabelColSteps_cons (nextCol : Fin n → Option (Fin n)) (r : Fin n)
    (rs : List (Fin n)) (remLabels : Finset (Fin n)) :
    kohnertLabelColSteps nextCol (r :: rs) remLabels =
      let cand := kohnertLabelCandidates remLabels nextCol r
      if h : cand.Nonempty then
        let i := cand.min' h
        if r ≤ i then
          (kohnertLabelColSteps nextCol rs (remLabels.erase i)).map fun col ↦
            Function.update col r (some i)
        else
          none
      else
        none := rfl

/-- Greedy single-column Kohnert labeling: checks `colRows.card = S.card` and scans `r ∈ colRows`
from bottom (`0`) to top (`n - 1`), assigning at each `r` the smallest remaining label `i ∈ S` not
appearing strictly above `r` in `nextCol`, provided `r ≤ i`. -/
def kohnertLabelCol (S : Finset (Fin n)) (nextCol : Fin n → Option (Fin n))
    (colRows : Finset (Fin n)) : Option (Fin n → Option (Fin n)) :=
  if colRows.card = S.card then
    kohnertLabelColSteps nextCol ((List.finRange n).filter (· ∈ colRows)) S
  else
    none

private theorem kohnertLabelCol_def (S : Finset (Fin n)) (nextCol : Fin n → Option (Fin n))
    (colRows : Finset (Fin n)) :
    kohnertLabelCol S nextCol colRows =
      if colRows.card = S.card then
        kohnertLabelColSteps nextCol ((List.finRange n).filter (· ∈ colRows)) S
      else
        none := rfl

private lemma sortedColRows_mem_iff (colRows : Finset (Fin n)) (r : Fin n) :
    r ∈ (List.finRange n).filter (· ∈ colRows) ↔ r ∈ colRows := by
  simp

private lemma sortedColRows_pairwise (colRows : Finset (Fin n)) :
    ((List.finRange n).filter (· ∈ colRows)).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange n).filter _

private lemma kohnertLabelColSteps_sound {nextCol : Fin n → Option (Fin n)} {rs : List (Fin n)}
    (hpw : rs.Pairwise (· < ·)) {remLabels : Finset (Fin n)} {col : Fin n → Option (Fin n)}
    (hstep : kohnertLabelColSteps nextCol rs remLabels = some col) :
    (∀ r : Fin n, (col r).isSome ↔ r ∈ rs) ∧
    (∀ i : Fin n,
      (i ∈ remLabels ↔ ∃ r : Fin n, col r = some i) ∧
      (∀ r₁ r₂ : Fin n, col r₁ = some i → col r₂ = some i → r₁ = r₂)) ∧
    (∀ (r i : Fin n), col r = some i → r ≤ i) ∧
    (∀ (r r' i : Fin n), col r = some i → nextCol r' = some i → r' ≤ r) ∧
    (∀ (r₁ r₂ i j : Fin n),
      i < j → r₂ < r₁ → col r₁ = some i → col r₂ = some j →
        ∃ r' : Fin n, r₂ < r' ∧ nextCol r' = some i) := by
  induction rs generalizing remLabels col with
  | nil =>
    rw [kohnertLabelColSteps_nil] at hstep
    split_ifs at hstep with hempty
    subst hempty; cases hstep; simp
  | cons r rs ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hr_lt, hrs_pw⟩
    have hr_notMem : r ∉ rs := fun hm ↦ lt_irrefl r (hr_lt r hm)
    rw [kohnertLabelColSteps_cons] at hstep
    dsimp only at hstep
    split_ifs at hstep with hcand hri
    set cand := kohnertLabelCandidates remLabels nextCol r
    set i₀ := cand.min' hcand
    rcases mem_kohnertLabelCandidates_iff.mp (Finset.min'_mem cand hcand) with ⟨hi₀_rem, hi₀_above⟩
    rcases Option.map_eq_some_iff.mp hstep with ⟨col', hrec, rfl⟩
    rcases ih hrs_pw hrec with ⟨hsome', hcont', hge', hweak', hinv'⟩
    have hcol'_r : col' r = none := Option.not_isSome_iff_eq_none.mp (mt (hsome' r).mp hr_notMem)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x
      rcases eq_or_ne x r with rfl | hxr
      · simp
      · simp [hsome' x, List.mem_cons, hxr]
    · intro j
      refine ⟨?_, ?_⟩
      · rcases eq_or_ne j i₀ with rfl | hj
        · exact ⟨fun _ ↦ ⟨r, by simp⟩, fun _ ↦ hi₀_rem⟩
        · constructor
          · intro hj_rem
            rcases (hcont' j).1.mp (Finset.mem_erase.mpr ⟨hj, hj_rem⟩) with ⟨x, hx⟩
            have hxr : x ≠ r := fun heq ↦ by rw [heq, hcol'_r] at hx; cases hx
            exact ⟨x, by simp [hxr, hx]⟩
          · rintro ⟨x, hx⟩
            rcases eq_or_ne x r with rfl | hxr
            · simp only [Function.update_self, Option.some.injEq] at hx
              exact absurd hx.symm hj
            · rw [Function.update_of_ne hxr] at hx
              exact Finset.mem_of_mem_erase ((hcont' j).1.mpr ⟨x, hx⟩)
      · intro x₁ x₂ hx₁ hx₂
        by_cases h1 : x₁ = r <;> by_cases h2 : x₂ = r
        · exact h1.trans h2.symm
        · subst x₁
          simp only [Function.update_self, Option.some.injEq] at hx₁
          subst j
          rw [Function.update_of_ne h2] at hx₂
          exact absurd ((hcont' i₀).1.mpr ⟨x₂, hx₂⟩) (Finset.notMem_erase i₀ remLabels)
        · subst x₂
          simp only [Function.update_self, Option.some.injEq] at hx₂
          subst j
          rw [Function.update_of_ne h1] at hx₁
          exact absurd ((hcont' i₀).1.mpr ⟨x₁, hx₁⟩) (Finset.notMem_erase i₀ remLabels)
        · rw [Function.update_of_ne h1] at hx₁
          rw [Function.update_of_ne h2] at hx₂
          exact (hcont' j).2 x₁ x₂ hx₁ hx₂
    · intro x j hx
      rcases eq_or_ne x r with rfl | hxr
      · simp only [Function.update_self, Option.some.injEq] at hx; exact hx ▸ hri
      · rw [Function.update_of_ne hxr] at hx; exact hge' x j hx
    · intro x r' j hx hnext
      rcases eq_or_ne x r with rfl | hxr
      · simp only [Function.update_self, Option.some.injEq] at hx; subst j
        by_contra hlt; exact hi₀_above r' (Nat.lt_of_not_ge hlt) hnext
      · rw [Function.update_of_ne hxr] at hx; exact hweak' x r' j hx hnext
    · intro x₁ x₂ j₁ j₂ hj12 hx21 hx₁ hx₂
      rcases eq_or_ne x₂ r with rfl | hx₂r
      · simp only [Function.update_self, Option.some.injEq] at hx₂; subst j₂
        rw [Function.update_of_ne hx21.ne'] at hx₁
        have hj₁_rem : j₁ ∈ remLabels := Finset.mem_of_mem_erase ((hcont' j₁).1.mpr ⟨x₁, hx₁⟩)
        by_contra hno; push Not at hno
        exact not_le_of_gt hj12
          (Finset.min'_le cand j₁ (mem_kohnertLabelCandidates_iff.mpr ⟨hj₁_rem, hno⟩))
      · have hx₂_mem : x₂ ∈ rs := by
          have hs₂ : (Function.update col' r (some i₀) x₂).isSome := by simp [hx₂]
          rwa [Function.update_of_ne hx₂r, hsome' x₂] at hs₂
        have hx₁r : x₁ ≠ r := (lt_trans (hr_lt x₂ hx₂_mem) hx21).ne'
        rw [Function.update_of_ne hx₁r] at hx₁
        rw [Function.update_of_ne hx₂r] at hx₂
        exact hinv' x₁ x₂ j₁ j₂ hj12 hx21 hx₁ hx₂

/-- Soundness of `kohnertLabelCol`: whenever `kohnertLabelCol S nextCol colRows = some col`, `col`
is supported on `colRows`, places `S` bijectively onto `colRows`, satisfies `r ≤ i`, weakly
descends into `nextCol`, and resolves all inversions via `nextCol`. -/
theorem kohnertLabelCol_sound {S : Finset (Fin n)} {nextCol : Fin n → Option (Fin n)}
    {colRows : Finset (Fin n)} {col : Fin n → Option (Fin n)}
    (h : kohnertLabelCol S nextCol colRows = some col) :
    (∀ r : Fin n, (col r).isSome ↔ r ∈ colRows) ∧
    (∀ i : Fin n,
      (i ∈ S ↔ ∃ r : Fin n, col r = some i) ∧
      (∀ r₁ r₂ : Fin n, col r₁ = some i → col r₂ = some i → r₁ = r₂)) ∧
    (∀ (r i : Fin n), col r = some i → r ≤ i) ∧
    (∀ (r r' i : Fin n), col r = some i → nextCol r' = some i → r' ≤ r) ∧
    (∀ (r₁ r₂ i j : Fin n),
      i < j → r₂ < r₁ → col r₁ = some i → col r₂ = some j →
        ∃ r' : Fin n, r₂ < r' ∧ nextCol r' = some i) := by
  rw [kohnertLabelCol_def] at h
  split_ifs at h with hcard
  obtain ⟨h1, h2, h3, h4, h5⟩ := kohnertLabelColSteps_sound (sortedColRows_pairwise colRows) h
  exact ⟨fun r ↦ (h1 r).trans (sortedColRows_mem_iff colRows r), h2, h3, h4, h5⟩

private lemma kohnertLabelColSteps_eq_of_lt {nextCol : Fin n → Option (Fin n)}
    {rs₁ rs₂ : List (Fin n)} (hpw₁ : rs₁.Pairwise (· < ·)) (hpw₂ : rs₂.Pairwise (· < ·))
    {r₀ : Fin n} (hflt : ∀ x : Fin n, x < r₀ → (x ∈ rs₁ ↔ x ∈ rs₂))
    {remLabels : Finset (Fin n)} {col₁ col₂ : Fin n → Option (Fin n)}
    (h₁ : kohnertLabelColSteps nextCol rs₁ remLabels = some col₁)
    (h₂ : kohnertLabelColSteps nextCol rs₂ remLabels = some col₂) :
    ∀ x : Fin n, x < r₀ → col₁ x = col₂ x := by
  induction rs₁ generalizing rs₂ remLabels col₁ col₂ with
  | nil =>
    obtain ⟨hs₁, _, _, _, _⟩ := kohnertLabelColSteps_sound hpw₁ h₁
    obtain ⟨hs₂, _, _, _, _⟩ := kohnertLabelColSteps_sound hpw₂ h₂
    intro x hx
    have hnot₁ : x ∉ ([] : List (Fin n)) := List.not_mem_nil
    rw [Option.not_isSome_iff_eq_none.mp (mt (hs₁ x).mp hnot₁),
      Option.not_isSome_iff_eq_none.mp (mt (hs₂ x).mp (mt (hflt x hx).mpr hnot₁))]
  | cons r₁ rs₁ ih =>
    by_cases hr₁ : r₁ < r₀
    · have hr₁_mem₂ : r₁ ∈ rs₂ := (hflt r₁ hr₁).mp List.mem_cons_self
      cases rs₂ with
      | nil => cases hr₁_mem₂
      | cons r₂ rs₂ =>
        rcases List.pairwise_cons.mp hpw₁ with ⟨hlt₁, hpw₁'⟩
        rcases List.pairwise_cons.mp hpw₂ with ⟨hlt₂, hpw₂'⟩
        have hr_eq : r₁ = r₂ := by
          rcases List.mem_cons.mp hr₁_mem₂ with heq | hmem_tail
          · exact heq
          · have h21 : r₂ < r₁ := hlt₂ r₁ hmem_tail
            rcases List.mem_cons.mp ((hflt r₂ (lt_trans h21 hr₁)).mpr List.mem_cons_self) with
              heq | hmem_tail₁
            · exact heq.symm
            · exact absurd (lt_trans (hlt₁ r₂ hmem_tail₁) h21) (lt_irrefl _)
        subst r₂
        rw [kohnertLabelColSteps_cons] at h₁ h₂
        dsimp only at h₁ h₂
        split_ifs at h₁ with hcand hle
        simp only [hcand, ↓reduceDIte, hle, ↓reduceIte] at h₂
        rcases Option.map_eq_some_iff.mp h₁ with ⟨col₁', hrec₁, rfl⟩
        rcases Option.map_eq_some_iff.mp h₂ with ⟨col₂', hrec₂, rfl⟩
        have hflt' : ∀ x : Fin n, x < r₀ → (x ∈ rs₁ ↔ x ∈ rs₂) := fun x hx ↦ by
          rcases eq_or_ne x r₁ with rfl | hne
          · exact ⟨fun hm ↦ absurd (hlt₁ x hm) (lt_irrefl x),
              fun hm ↦ absurd (hlt₂ x hm) (lt_irrefl x)⟩
          · simpa [List.mem_cons, hne] using hflt x hx
        intro x hx
        rcases eq_or_ne x r₁ with rfl | hxr
        · simp
        · simp [hxr, ih hpw₁' hpw₂' hflt' hrec₁ hrec₂ x hx]
    · obtain ⟨hs₁, _, _, _, _⟩ := kohnertLabelColSteps_sound hpw₁ h₁
      obtain ⟨hs₂, _, _, _, _⟩ := kohnertLabelColSteps_sound hpw₂ h₂
      rcases List.pairwise_cons.mp hpw₁ with ⟨hlt₁, _⟩
      intro x hx
      have hnot₁ : x ∉ r₁ :: rs₁ := fun hm ↦ by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hr₁ hx
        · exact hr₁ (lt_trans (hlt₁ x hm') hx)
      rw [Option.not_isSome_iff_eq_none.mp (mt (hs₁ x).mp hnot₁),
        Option.not_isSome_iff_eq_none.mp (mt (hs₂ x).mp (mt (hflt x hx).mpr hnot₁))]

/-- Bottom-up prefix agreement for `kohnertLabelCol`: if two row sets `colRows₁` and `colRows₂`
have the same elements strictly below `r₀` and both succeed under `kohnertLabelCol S nextCol`,
then their resulting column labelings agree at every row `< r₀`. -/
theorem kohnertLabelCol_eq_of_lt {S : Finset (Fin n)} {nextCol : Fin n → Option (Fin n)}
    {colRows₁ colRows₂ : Finset (Fin n)} {r₀ : Fin n}
    (hrows : ∀ x : Fin n, x < r₀ → (x ∈ colRows₁ ↔ x ∈ colRows₂))
    {col₁ col₂ : Fin n → Option (Fin n)}
    (h₁ : kohnertLabelCol S nextCol colRows₁ = some col₁)
    (h₂ : kohnertLabelCol S nextCol colRows₂ = some col₂) :
    ∀ x : Fin n, x < r₀ → col₁ x = col₂ x := by
  rw [kohnertLabelCol_def] at h₁ h₂
  split_ifs at h₁
  split_ifs at h₂
  refine kohnertLabelColSteps_eq_of_lt (sortedColRows_pairwise colRows₁)
    (sortedColRows_pairwise colRows₂) (fun x hx ↦ ?_) h₁ h₂
  rw [sortedColRows_mem_iff, sortedColRows_mem_iff]
  exact hrows x hx

private def kohnertLabelFrom (α : Fin n → ℕ) (D : Diagram n) :
    ℕ → ℕ → Option (Fin n → ℕ → Option (Fin n))
  | _, 0 => some (fun _ _ ↦ none)
  | c, k + 1 =>
    (kohnertLabelFrom α D (c + 1) k).bind fun L ↦
      (kohnertLabelCol (Finset.univ.filter (c < α ·)) (fun r ↦ L r (c + 1))
        (diagramColSet D c)).map fun col r m ↦
          if m = c then col r else L r m

@[simp]
private lemma kohnertLabelFrom_zero (α : Fin n → ℕ) (D : Diagram n) (c : ℕ) :
    kohnertLabelFrom α D c 0 = some (fun _ _ ↦ none) := rfl

@[simp]
private lemma kohnertLabelFrom_succ (α : Fin n → ℕ) (D : Diagram n) (c k : ℕ) :
    kohnertLabelFrom α D c (k + 1) =
      (kohnertLabelFrom α D (c + 1) k).bind fun L ↦
        (kohnertLabelCol (Finset.univ.filter (c < α ·)) (fun r ↦ L r (c + 1))
          (diagramColSet D c)).map fun col r m ↦
            if m = c then col r else L r m := rfl

private def kohnertLabelRaw (α : Fin n → ℕ) (D : Diagram n) :
    Option (Fin n → ℕ → Option (Fin n)) :=
  if ∀ p ∈ D, p.2 < Finset.univ.sup α then
    kohnertLabelFrom α D 0 (Finset.univ.sup α)
  else
    none

private theorem kohnertLabelRaw_def (α : Fin n → ℕ) (D : Diagram n) :
    kohnertLabelRaw α D =
      if ∀ p ∈ D, p.2 < Finset.univ.sup α then
        kohnertLabelFrom α D 0 (Finset.univ.sup α)
      else
        none := rfl

private lemma kohnertLabelFrom_sound {α : Fin n → ℕ} {D : Diagram n} {c k : ℕ}
    (hbound : ∀ p ∈ D, c ≤ p.2 → p.2 < c + k)
    (hα_bound : ∀ i : Fin n, α i ≤ c + k)
    {L : Fin n → ℕ → Option (Fin n)} (h : kohnertLabelFrom α D c k = some L) :
    (∀ (r : Fin n) (m : ℕ), c ≤ m → ((L r m).isSome ↔ (r, m) ∈ D)) ∧
    (∀ (m : ℕ) (i : Fin n), c ≤ m →
      (m < α i ↔ ∃ r : Fin n, L r m = some i) ∧
      (∀ r₁ r₂ : Fin n, L r₁ m = some i → L r₂ m = some i → r₁ = r₂)) ∧
    (∀ (r : Fin n) (m : ℕ) (i : Fin n), c ≤ m → L r m = some i → r ≤ i) ∧
    (∀ (r r' : Fin n) (m : ℕ) (i : Fin n), c ≤ m →
      L r m = some i → L r' (m + 1) = some i → r' ≤ r) ∧
    (∀ (r₁ r₂ : Fin n) (m : ℕ) (i j : Fin n), c ≤ m →
      i < j → r₂ < r₁ → L r₁ m = some i → L r₂ m = some j →
        ∃ r' : Fin n, r₂ < r' ∧ L r' (m + 1) = some i) := by
  induction k generalizing c L with
  | zero =>
    simp only [kohnertLabelFrom_zero, Option.some.injEq] at h; subst h
    refine ⟨fun r m hm ↦ ?_, fun m i hm ↦ ?_, fun _ _ _ _ h₁ ↦ (by cases h₁),
      fun _ _ _ _ _ h₁ _ ↦ (by cases h₁),
      fun _ _ _ _ _ _ _ _ h₁ _ ↦ (by cases h₁)⟩
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      exact fun hmem ↦ by have := hbound (r, m) hmem hm; omega
    · have := hα_bound i
      exact ⟨⟨fun _ ↦ by omega, fun ⟨_, hr⟩ ↦ (by cases hr)⟩,
        fun _ _ h₁ _ ↦ (by cases h₁)⟩
  | succ k ih =>
    rw [kohnertLabelFrom_succ, Option.bind_eq_some_iff] at h
    rcases h with ⟨L', htail, hcol_map⟩
    rcases Option.map_eq_some_iff.mp hcol_map with ⟨col, hcol, rfl⟩
    rcases ih (fun p hp _ ↦ by have := hbound p hp (by omega); omega)
      (fun i ↦ by have := hα_bound i; omega) htail with ⟨hsome', hcont', hge', hweak', hinv'⟩
    rcases kohnertLabelCol_sound hcol with ⟨hcsome, hccont, hcge, hcweak, hcinv⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r m hm
      rcases eq_or_ne m c with rfl | hmc
      · simp [hcsome r, mem_diagramColSet_iff]
      · simp [hmc, hsome' r m (by omega)]
    · intro m i hm
      rcases eq_or_ne m c with rfl | hmc
      · simpa only [↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] using hccont i
      · simpa only [hmc, ↓reduceIte] using hcont' m i (by omega)
    · intro r m i hm hlbl
      rcases eq_or_ne m c with rfl | hmc
      · simp only [↓reduceIte] at hlbl; exact hcge r i hlbl
      · simp only [hmc, ↓reduceIte] at hlbl; exact hge' r m i (by omega) hlbl
    · intro r r' m i hm hlbl hlbl'
      have hm1 : m + 1 ≠ c := by omega
      simp only [hm1, ↓reduceIte] at hlbl'
      rcases eq_or_ne m c with rfl | hmc
      · simp only [↓reduceIte] at hlbl; exact hcweak r r' i hlbl hlbl'
      · simp only [hmc, ↓reduceIte] at hlbl; exact hweak' r r' m i (by omega) hlbl hlbl'
    · intro r₁ r₂ m i j hm hij hr h1 h2
      have hm1 : m + 1 ≠ c := by omega
      rcases eq_or_ne m c with rfl | hmc
      · simp only [↓reduceIte] at h1 h2
        simpa only [hm1, ↓reduceIte] using hcinv r₁ r₂ i j hij hr h1 h2
      · simp only [hmc, ↓reduceIte] at h1 h2
        simpa only [hm1, ↓reduceIte] using hinv' r₁ r₂ m i j (by omega) hij hr h1 h2

private theorem kohnertLabelRaw_sound {α : Fin n → ℕ} {D : Diagram n}
    {L : Fin n → ℕ → Option (Fin n)} (h : kohnertLabelRaw α D = some L) :
    (∀ (r : Fin n) (c : ℕ), (L r c).isSome ↔ (r, c) ∈ D) ∧
    (∀ (c : ℕ) (i : Fin n),
      (c < α i ↔ ∃ r : Fin n, L r c = some i) ∧
      (∀ r₁ r₂ : Fin n, L r₁ c = some i → L r₂ c = some i → r₁ = r₂)) ∧
    (∀ (r : Fin n) (c : ℕ) (i : Fin n), L r c = some i → r ≤ i) ∧
    (∀ (r r' : Fin n) (c : ℕ) (i : Fin n),
      L r c = some i → L r' (c + 1) = some i → r' ≤ r) ∧
    (∀ (r₁ r₂ : Fin n) (c : ℕ) (i j : Fin n),
      i < j → r₂ < r₁ → L r₁ c = some i → L r₂ c = some j →
        ∃ r' : Fin n, r₂ < r' ∧ L r' (c + 1) = some i) := by
  rw [kohnertLabelRaw_def] at h
  split_ifs at h with hbox
  rcases kohnertLabelFrom_sound
    (fun p hp _ ↦ by simpa only [Nat.zero_add] using hbox p hp)
    (fun i ↦ by simpa only [Nat.zero_add] using Finset.le_sup (f := α) (Finset.mem_univ i)) h with
    ⟨h1, h2, h3, h4, h5⟩
  exact ⟨fun r c ↦ h1 r c (Nat.zero_le c), fun c i ↦ h2 c i (Nat.zero_le c),
    fun r c i ↦ h3 r c i (Nat.zero_le c), fun r r' c i ↦ h4 r r' c i (Nat.zero_le c),
    fun r₁ r₂ c i j ↦ h5 r₁ r₂ c i j (Nat.zero_le c)⟩

/-- Greedy Kohnert labeling `kohnertLabel α D`, returning `some T` with `T : KohnertTableau α`
and `T.diagram = D` when the greedy algorithm succeeds, and `none` when it terminates without
output. -/
def kohnertLabel (α : Fin n → ℕ) (D : Diagram n) : Option (KohnertTableau α) :=
  (kohnertLabelRaw α D).pmap
    (fun L hL ↦
      let hs := kohnertLabelRaw_sound hL
      { diagram := D
        label := L
        isSome_iff' := hs.1
        col_content' := hs.2.1
        entry_ge_row' := hs.2.2.1
        row_weak_col' := hs.2.2.2.1
        inversion_above' := hs.2.2.2.2 })
    (fun _ h ↦ h)

private theorem kohnertLabel_def (α : Fin n → ℕ) (D : Diagram n) :
    kohnertLabel α D =
      (kohnertLabelRaw α D).pmap
        (fun L hL ↦
          let hs := kohnertLabelRaw_sound hL
          { diagram := D
            label := L
            isSome_iff' := hs.1
            col_content' := hs.2.1
            entry_ge_row' := hs.2.2.1
            row_weak_col' := hs.2.2.2.1
            inversion_above' := hs.2.2.2.2 })
        (fun _ h ↦ h) := rfl

/-- Whenever `kohnertLabel α D = some T`, the underlying diagram of `T` is `D`. -/
theorem kohnertLabel_diagram_eq {α : Fin n → ℕ} {D : Diagram n} {T : KohnertTableau α}
    (h : kohnertLabel α D = some T) : T.diagram = D := by
  rcases Option.pmap_eq_some_iff.mp h with ⟨_, _, _, rfl⟩; rfl

private theorem kohnertLabel_label_eq {α : Fin n → ℕ} {D : Diagram n} {T : KohnertTableau α}
    (h : kohnertLabel α D = some T) : kohnertLabelRaw α D = some T.label := by
  rcases Option.pmap_eq_some_iff.mp h with ⟨_, _, hraw, rfl⟩; exact hraw

private theorem isSome_kohnertLabel_eq_isSome_raw (α : Fin n → ℕ) (D : Diagram n) :
    (kohnertLabel α D).isSome = (kohnertLabelRaw α D).isSome :=
  Option.isSome_pmap

@[simp]
private lemma map_label_kohnertLabel (α : Fin n → ℕ) (D : Diagram n) :
    (kohnertLabel α D).map KohnertTableau.label = kohnertLabelRaw α D := by
  cases h : kohnertLabelRaw α D with
  | none =>
    rw [Option.map_eq_none_iff, kohnertLabel_def, Option.pmap_eq_none_iff]
    exact h
  | some L =>
    obtain ⟨T, hT⟩ : ∃ T, kohnertLabel α D = some T :=
      Option.isSome_iff_exists.mp (by rw [isSome_kohnertLabel_eq_isSome_raw, h]; rfl)
    rw [hT, Option.map_some, ← kohnertLabel_label_eq hT, h]

/-! ### Column-Peeling Recurrence -/

private lemma sup_sub_one_eq (α : Fin n → ℕ) :
    (Finset.univ.sup fun i : Fin n ↦ α i - 1) = Finset.univ.sup α - 1 := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ ↦ ?_
    have := Finset.le_sup (f := α) (Finset.mem_univ i); omega
  · by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne α
      rw [hi]; exact Finset.le_sup (f := fun j : Fin n ↦ α j - 1) (Finset.mem_univ i)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private def shiftLabelRight (Ld : Fin n → ℕ → Option (Fin n)) (r : Fin n) : ℕ → Option (Fin n)
  | 0 => none
  | c + 1 => Ld r c

private lemma kohnertLabelFrom_succ_eq_map {α : Fin n → ℕ} {D d : Diagram n}
    (hd : ∀ (r : Fin n) (c : ℕ), (r, c + 1) ∈ D ↔ (r, c) ∈ d) (c k : ℕ) :
    kohnertLabelFrom α D (c + 1) k =
      (kohnertLabelFrom (fun i ↦ α i - 1) d c k).map shiftLabelRight := by
  induction k generalizing c with
  | zero =>
    simp only [kohnertLabelFrom_zero, Option.map_some, Option.some.injEq]
    funext r m; cases m <;> rfl
  | succ k ih =>
    rw [kohnertLabelFrom_succ, kohnertLabelFrom_succ, ih (c + 1)]
    cases kohnertLabelFrom (fun i ↦ α i - 1) d (c + 1) k with
    | none => rfl
    | some Ld =>
      simp only [Option.map_some, Option.bind_some]
      have hS : Finset.univ.filter (fun i : Fin n ↦ c + 1 < α i) =
          Finset.univ.filter (fun i : Fin n ↦ c < α i - 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hD : diagramColSet D (c + 1) = diagramColSet d c := by
        ext r; simp only [mem_diagramColSet_iff, hd]
      have hnext : (fun r ↦ shiftLabelRight Ld r (c + 1 + 1)) = (fun r ↦ Ld r (c + 1)) := rfl
      rw [hS, hD, hnext]
      cases kohnertLabelCol (Finset.univ.filter (fun i ↦ c < α i - 1)) (fun r ↦ Ld r (c + 1))
          (diagramColSet d c) with
      | none => rfl
      | some col =>
        simp only [Option.map_some, Option.some.injEq]
        funext r m
        cases m with
        | zero => rfl
        | succ m' => simp only [shiftLabelRight, Nat.add_right_cancel_iff]

private theorem kohnertLabelRaw_peel_col_zero {α : Fin n → ℕ} {D d : Diagram n}
    (hd : ∀ (r : Fin n) (c : ℕ), (r, c + 1) ∈ D ↔ (r, c) ∈ d) :
    kohnertLabelRaw α D =
      match kohnertLabelRaw (fun i ↦ α i - 1) d with
      | none => none
      | some Ld =>
        match kohnertLabelCol (Finset.univ.filter (0 < α ·)) (fun r ↦ Ld r 0)
            (diagramColSet D 0) with
        | none => none
        | some col0 =>
          some (fun r c ↦ match c with
            | 0 => col0 r
            | c' + 1 => Ld r c') := by
  have hsup := sup_sub_one_eq α
  rw [kohnertLabelRaw_def, kohnertLabelRaw_def]
  cases hM : Finset.univ.sup α with
  | zero =>
    have hsup_d : (Finset.univ.sup fun i : Fin n ↦ α i - 1) = 0 := by omega
    rw [hsup_d]
    by_cases hd_box : ∀ p ∈ d, p.2 < 0
    · have hS0 : Finset.univ.filter (fun i : Fin n ↦ 0 < α i) = ∅ := by
        ext i
        have := Finset.le_sup (f := α) (Finset.mem_univ i)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      split_ifs with hD_box
      · have hD0 : diagramColSet D 0 = ∅ := by
          ext r; simp only [mem_diagramColSet_iff, Finset.notMem_empty, iff_false]
          exact fun hm ↦ Nat.not_lt_zero _ (hD_box (r, 0) hm)
        have hnil : (List.finRange n).filter (· ∈ (∅ : Finset (Fin n))) = [] := by simp
        simp only [kohnertLabelFrom_zero, hS0, hD0, kohnertLabelCol_def, Finset.card_empty,
          ↓reduceIte, hnil, kohnertLabelColSteps_nil]
        congr 1; funext r c; cases c <;> rfl
      · push Not at hD_box
        rcases hD_box with ⟨⟨r₀, c₀⟩, hp₀, _⟩
        have hc₀ : c₀ = 0 := by
          cases c₀ with
          | zero => rfl
          | succ c' => exact absurd (hd_box (r₀, c') ((hd r₀ c').mp hp₀)) (Nat.not_lt_zero _)
        subst c₀
        have hne : (diagramColSet D 0).card ≠ 0 :=
          Finset.card_ne_zero.mpr ⟨r₀, mem_diagramColSet_iff.mpr hp₀⟩
        simp only [kohnertLabelFrom_zero, hS0, kohnertLabelCol_def, Finset.card_empty, hne,
          ↓reduceIte]
    · have hD_not : ¬ ∀ p ∈ D, p.2 < 0 := by
        push Not at hd_box ⊢
        rcases hd_box with ⟨⟨r₀, c₀⟩, hq₀, _⟩
        exact ⟨(r₀, c₀ + 1), (hd r₀ c₀).mpr hq₀, Nat.zero_le _⟩
      split_ifs
      rfl
  | succ m =>
    have hsup_d : (Finset.univ.sup fun i : Fin n ↦ α i - 1) = m := by omega
    rw [hsup_d]
    have hbox_iff : (∀ p ∈ D, p.2 < m + 1) ↔ (∀ p ∈ d, p.2 < m) :=
      ⟨fun hD ⟨r, c⟩ hq ↦ by have := hD (r, c + 1) ((hd r c).mpr hq); omega,
       fun hd_lt ⟨r, c⟩ hp ↦ by
         cases c with
         | zero => omega
         | succ c' => have := hd_lt (r, c') ((hd r c').mp hp); omega⟩
    by_cases hbox : ∀ p ∈ d, p.2 < m
    · have hD_box : ∀ p ∈ D, p.2 < m + 1 := hbox_iff.mpr hbox
      split_ifs
      simp only [kohnertLabelFrom_succ, kohnertLabelFrom_succ_eq_map hd 0 m]
      cases kohnertLabelFrom (fun i ↦ α i - 1) d 0 m with
      | none => rfl
      | some Ld =>
        simp only [Option.map_some, Option.bind_some]
        have hnext : (fun r ↦ shiftLabelRight Ld r 1) = (fun r ↦ Ld r 0) := rfl
        rw [hnext]
        cases kohnertLabelCol (Finset.univ.filter (0 < α ·)) (fun r ↦ Ld r 0)
            (diagramColSet D 0) with
        | none => rfl
        | some col0 =>
          simp only [Option.map_some]
          congr 1; funext r c; cases c <;> rfl
    · have hD_not : ¬ ∀ p ∈ D, p.2 < m + 1 := mt hbox_iff.mp hbox
      split_ifs
      rfl

/-- Column-peeling characterization for `kohnertLabel`: if `(r, c + 1) ∈ D ↔ (r, c) ∈ d`, then
`(kohnertLabel α D).map KohnertTableau.label` runs `kohnertLabel (fun i ↦ α i - 1) d` on shifted
columns `≥ 1` and `kohnertLabelCol` on column `0`. -/
theorem kohnertLabel_peel_col_zero {α : Fin n → ℕ} {D d : Diagram n}
    (hd : ∀ (r : Fin n) (c : ℕ), (r, c + 1) ∈ D ↔ (r, c) ∈ d) :
    (kohnertLabel α D).map KohnertTableau.label =
      match kohnertLabel (fun i ↦ α i - 1) d with
      | none => none
      | some Td =>
        match kohnertLabelCol (Finset.univ.filter (0 < α ·)) (fun r ↦ Td.label r 0)
            (diagramColSet D 0) with
        | none => none
        | some col0 =>
          some (fun r c ↦ match c with
            | 0 => col0 r
            | c' + 1 => Td.label r c') := by
  rw [map_label_kohnertLabel, kohnertLabelRaw_peel_col_zero hd, ← map_label_kohnertLabel]
  cases kohnertLabel (fun i ↦ α i - 1) d <;> rfl

end GreedyAlgorithm

/-! ### Uniqueness, Existence via Placement Swaps, and Bijection -/

section Bijection

variable {n : ℕ}

private lemma kohnertLabelColSteps_of_tableau {α : Fin n → ℕ} (T : KohnertTableau α) (c : ℕ)
    {rs : List (Fin n)} (hpw : rs.Pairwise (· < ·))
    (hsome : ∀ x ∈ rs, (T.label x c).isSome)
    {remLabels : Finset (Fin n)}
    (hrem : ∀ j : Fin n, j ∈ remLabels ↔ ∃ x ∈ rs, T.label x c = some j) :
    kohnertLabelColSteps (fun r' ↦ T.label r' (c + 1)) rs remLabels =
      some (fun x ↦ if x ∈ rs then T.label x c else none) := by
  induction rs generalizing remLabels with
  | nil =>
    have hempty : remLabels = ∅ := by ext j; simp [hrem j]
    simp [hempty]
  | cons r rs ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hr_lt, hrs_pw⟩
    have hr_notMem : r ∉ rs := fun hm ↦ lt_irrefl r (hr_lt r hm)
    rcases Option.isSome_iff_exists.mp (hsome r List.mem_cons_self) with ⟨i₀, hi₀⟩
    set nextCol : Fin n → Option (Fin n) := fun r' ↦ T.label r' (c + 1)
    set cand := kohnertLabelCandidates remLabels nextCol r
    have hi₀_cand : i₀ ∈ cand := mem_kohnertLabelCandidates_iff.mpr
      ⟨(hrem i₀).mpr ⟨r, List.mem_cons_self, hi₀⟩,
        fun r' hlt hnext ↦ not_le_of_gt hlt (T.row_weak_col hi₀ hnext)⟩
    have hcand : cand.Nonempty := ⟨i₀, hi₀_cand⟩
    have hmin_eq : cand.min' hcand = i₀ := by
      refine le_antisymm (Finset.min'_le cand i₀ hi₀_cand) ?_
      rcases mem_kohnertLabelCandidates_iff.mp (Finset.min'_mem cand hcand) with ⟨hm_rem, hm_above⟩
      by_contra hlt
      replace hlt : cand.min' hcand < i₀ := Nat.lt_of_not_ge hlt
      rcases (hrem (cand.min' hcand)).mp hm_rem with ⟨x, hx_mem, hx_lbl⟩
      have hxr : x ≠ r := fun heq ↦ hlt.ne (Option.some.inj ((heq ▸ hx_lbl).symm.trans hi₀))
      rcases T.inversion_above hlt (hr_lt x ((List.mem_cons.mp hx_mem).resolve_left hxr)) hx_lbl hi₀
        with ⟨r', hr'gt, hr'lbl⟩
      exact hm_above r' hr'gt hr'lbl
    have hrem' : ∀ j : Fin n, j ∈ remLabels.erase i₀ ↔ ∃ x ∈ rs, T.label x c = some j := fun j ↦ by
      rcases eq_or_ne j i₀ with rfl | hji
      · simp only [Finset.notMem_erase, false_iff]
        exact fun ⟨x, hx_rs, hx_lbl⟩ ↦ hr_notMem (T.row_unique hx_lbl hi₀ ▸ hx_rs)
      · rw [Finset.mem_erase, and_iff_right hji, hrem j]
        exact ⟨fun ⟨x, hx_mem, hx_lbl⟩ ↦
            ⟨x, (List.mem_cons.mp hx_mem).resolve_left
              (fun heq ↦ hji (Option.some.inj (hx_lbl.symm.trans (heq ▸ hi₀)))), hx_lbl⟩,
          fun ⟨x, hx_rs, hx_lbl⟩ ↦ ⟨x, List.mem_cons_of_mem r hx_rs, hx_lbl⟩⟩
    have hrec := ih hrs_pw (fun x hx ↦ hsome x (List.mem_cons_of_mem r hx)) hrem'
    rw [kohnertLabelColSteps_cons]
    dsimp only
    simp only [cand, hcand, ↓reduceDIte, hmin_eq, T.entry_ge_row hi₀, ↓reduceIte, hrec,
      Option.map_some, Option.some.injEq]
    funext x
    rcases eq_or_ne x r with rfl | hxr
    · simp [hi₀]
    · simp [hxr]

/-- On column `c` of any Kohnert tableau `T`, `kohnertLabelCol` recovers `fun r ↦ T.label r c`
from `fun r ↦ T.label r (c + 1)`. -/
theorem KohnertTableau.kohnertLabelCol_eq_some {α : Fin n → ℕ} (T : KohnertTableau α) (c : ℕ) :
    kohnertLabelCol (Finset.univ.filter (c < α ·)) (fun r ↦ T.label r (c + 1))
        (diagramColSet T.diagram c) =
      some (fun r ↦ T.label r c) := by
  simp only [kohnertLabelCol_def, T.card_diagramColSet c, ↓reduceIte]
  let rs := (List.finRange n).filter (· ∈ diagramColSet T.diagram c)
  have hsome : ∀ x ∈ rs, (T.label x c).isSome := fun x hx ↦ by
    rwa [sortedColRows_mem_iff, mem_diagramColSet_iff, ← T.isSome_label_iff] at hx
  have hrem : ∀ j : Fin n, j ∈ Finset.univ.filter (c < α ·) ↔ ∃ x ∈ rs, T.label x c = some j := by
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hcj ↦ ?_, fun ⟨_, _, hx⟩ ↦ T.lt_apply_of_label_eq_some hx⟩
    rcases T.exists_row_of_lt hcj with ⟨x, hx⟩
    exact ⟨x, (sortedColRows_mem_iff _ _).mpr (mem_diagramColSet_iff.mpr
      (T.mem_diagram_of_label_eq_some hx)), hx⟩
  rw [kohnertLabelColSteps_of_tableau T c (sortedColRows_pairwise _) hsome hrem]
  congr 1; funext x
  split_ifs with hx
  · rfl
  · rw [sortedColRows_mem_iff, mem_diagramColSet_iff, ← T.label_eq_none_iff] at hx
    exact hx.symm

private lemma kohnertLabelFrom_of_tableau {α : Fin n → ℕ} (T : KohnertTableau α) (c k : ℕ)
    (hsup : Finset.univ.sup α ≤ c + k) :
    kohnertLabelFrom α T.diagram c k =
      some (fun r m ↦ if c ≤ m then T.label r m else none) := by
  induction k generalizing c with
  | zero =>
    simp only [kohnertLabelFrom_zero, Option.some.injEq]
    funext r m
    by_cases hcm : c ≤ m
    · simp only [hcm, ↓reduceIte]
      exact (T.label_eq_none_of_sup_le r (by omega)).symm
    · simp only [hcm, ↓reduceIte]
  | succ k ih =>
    rw [kohnertLabelFrom_succ, ih (c + 1) (by omega), Option.bind_some]
    have hnext : (fun r ↦ if c + 1 ≤ c + 1 then T.label r (c + 1) else none) =
        (fun r ↦ T.label r (c + 1)) := by funext r; simp
    rw [hnext, T.kohnertLabelCol_eq_some c, Option.map_some, Option.some.injEq]
    funext r m
    rcases eq_or_ne m c with rfl | hmc
    · simp
    · by_cases hcm : c ≤ m
      · have hcm1 : c + 1 ≤ m := by omega
        simp [hmc, hcm, hcm1]
      · have hncm1 : ¬ c + 1 ≤ m := by omega
        simp [hmc, hcm, hncm1]

private theorem kohnertLabelRaw_diagram {α : Fin n → ℕ} (T : KohnertTableau α) :
    kohnertLabelRaw α T.diagram = some T.label := by
  have hbox : ∀ p ∈ T.diagram, p.2 < Finset.univ.sup α := fun _ hp ↦ T.col_lt_sup_of_mem_diagram hp
  rw [kohnertLabelRaw_def]
  split_ifs
  rw [kohnertLabelFrom_of_tableau T 0 (Finset.univ.sup α) (by omega)]
  congr 1

/-- Uniqueness of Kohnert labeling: running `kohnertLabel α` on `T.diagram` recovers `some T`. -/
@[simp]
theorem kohnertLabel_diagram {α : Fin n → ℕ} (T : KohnertTableau α) :
    kohnertLabel α T.diagram = some T := by
  rw [kohnertLabel_def, Option.pmap_eq_some_iff]
  exact ⟨T.label, kohnertLabelRaw_diagram T, kohnertLabelRaw_diagram T,
    KohnertTableau.eq_of_label_eq fun _ _ ↦ rfl⟩

/-- At most one Kohnert tableau of content `α` can have a given underlying diagram: the projection
`KohnertTableau.diagram` is injective. -/
theorem KohnertTableau.diagram_injective {α : Fin n → ℕ} :
    Function.Injective (KohnertTableau.diagram (α := α)) := fun T₁ T₂ hD ↦ by
  have h1 := kohnertLabel_diagram T₁
  rw [hD, kohnertLabel_diagram T₂] at h1
  exact Option.some.inj h1.symm

@[simp]
lemma KohnertTableau.diagram_inj {α : Fin n → ℕ} {T₁ T₂ : KohnertTableau α} :
    T₁.diagram = T₂.diagram ↔ T₁ = T₂ :=
  KohnertTableau.diagram_injective.eq_iff

/-- If two Kohnert tableaux `T₁, T₂ : KohnertTableau α` have the same occupied cells in all
columns `≥ c₀`, then their labels agree in all columns `≥ c₀`. -/
theorem KohnertTableau.label_eq_of_diagram_eq_ge {α : Fin n → ℕ} {T₁ T₂ : KohnertTableau α}
    {c₀ : ℕ} (h : ∀ (r : Fin n) (c : ℕ), c₀ ≤ c → ((r, c) ∈ T₁.diagram ↔ (r, c) ∈ T₂.diagram)) :
    ∀ (r : Fin n) (c : ℕ), c₀ ≤ c → T₁.label r c = T₂.label r c := by
  intro r₀ c hc₀
  by_cases hlt : c < Finset.univ.sup α
  · suffices ∀ (k m : ℕ), c₀ ≤ m → m + k = Finset.univ.sup α →
        ∀ x : Fin n, T₁.label x m = T₂.label x m from
      this (Finset.univ.sup α - c) c hc₀ (by omega) r₀
    intro k
    induction k with
    | zero =>
      intro m _ _ x
      rw [T₁.label_eq_none_of_sup_le x (by omega), T₂.label_eq_none_of_sup_le x (by omega)]
    | succ k ih =>
      intro m hm_ge _ x
      have hnext : (fun r ↦ T₁.label r (m + 1)) = (fun r ↦ T₂.label r (m + 1)) :=
        funext (ih (m + 1) (by omega) (by omega))
      have hcolSet : diagramColSet T₁.diagram m = diagramColSet T₂.diagram m := by
        ext r; simp only [mem_diagramColSet_iff, h r m hm_ge]
      have hcol1 := T₁.kohnertLabelCol_eq_some m
      rw [hnext, hcolSet, T₂.kohnertLabelCol_eq_some m] at hcol1
      exact congrFun (Option.some.inj hcol1).symm x
  · rw [T₁.label_eq_none_of_sup_le r₀ (Nat.le_of_not_lt hlt),
      T₂.label_eq_none_of_sup_le r₀ (Nat.le_of_not_lt hlt)]

/-- If two Kohnert tableaux `T₁, T₂ : KohnertTableau α` agree in all columns `> c` and have the
same occupied cells strictly below row `r₀` in column `c`, then their labels agree strictly below
row `r₀` in column `c`. -/
theorem KohnertTableau.label_eq_of_lt_of_diagram_eq {α : Fin n → ℕ} {T₁ T₂ : KohnertTableau α}
    {c : ℕ} {r₀ : Fin n}
    (hgt : ∀ (r : Fin n) (m : ℕ), c < m → ((r, m) ∈ T₁.diagram ↔ (r, m) ∈ T₂.diagram))
    (hlt : ∀ r : Fin n, r < r₀ → ((r, c) ∈ T₁.diagram ↔ (r, c) ∈ T₂.diagram)) :
    ∀ r : Fin n, r < r₀ → T₁.label r c = T₂.label r c := by
  have hnext : (fun r ↦ T₁.label r (c + 1)) = (fun r ↦ T₂.label r (c + 1)) :=
    funext fun r ↦ KohnertTableau.label_eq_of_diagram_eq_ge
      (c₀ := c + 1) (fun x m hm ↦ hgt x m (by omega)) r (c + 1) le_rfl
  have h₁ := T₁.kohnertLabelCol_eq_some c
  rw [hnext] at h₁
  exact kohnertLabelCol_eq_of_lt
    (fun x hx ↦ by simp only [mem_diagramColSet_iff, hlt x hx])
    h₁ (T₂.kohnertLabelCol_eq_some c)

private lemma exists_swap_placement_step {α : Fin n → ℕ} {D : Diagram n} {c : ℕ}
    {P : Fin n → ℕ → Fin n} (hP : IsKohnertPlacement α D P)
    {r : Fin n} {rs : List (Fin n)} (hr_notMem : r ∉ rs)
    {remLabels : Finset (Fin n)} {i₀ j : Fin n}
    (hi₀_rem : i₀ ∈ remLabels) (hj_rem : j ∈ remLabels)
    (hi₀_le_j : i₀ ≤ j) (hci₀ : c < α i₀) (hcj : c < α j)
    (hPjc : P j c = r) (hPi₀_mem : P i₀ c ∈ r :: rs)
    (hr_le_r₁ : r ≤ P i₀ c) (hr_le_i₀ : r ≤ i₀)
    (hi₀_succ_le : c + 1 < α i₀ → P i₀ (c + 1) ≤ r)
    (hbij : ∀ k : Fin n, k ∈ remLabels ↔ c < α k ∧ P k c ∈ r :: rs) :
    ∃ P₁ : Fin n → ℕ → Fin n,
      IsKohnertPlacement α D P₁ ∧
      (∀ (s : Fin n) (m : ℕ), c < m → P₁ s m = P s m) ∧
      (∀ s : Fin n, s ∉ remLabels → P₁ s c = P s c) ∧
      P₁ i₀ c = r ∧
      (∀ k : Fin n, k ∈ remLabels.erase i₀ ↔ c < α k ∧ P₁ k c ∈ rs) := by
  rcases eq_or_lt_of_le hi₀_le_j with h_eq | hi₀_lt_j
  · subst j
    refine ⟨P, hP, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, hPjc, fun k ↦ ?_⟩
    rcases eq_or_ne k i₀ with rfl | hki
    · simp [hPjc, hr_notMem]
    · rw [Finset.mem_erase, and_iff_right hki, hbij k]
      refine and_congr_right fun hck ↦ ?_
      have hne_r : P k c ≠ r := fun heq ↦ hki (hP.2.2.1 c k i₀ hck hcj (heq.trans hPjc.symm))
      simp [List.mem_cons, hne_r]
  · have hij_ne : i₀ ≠ j := hi₀_lt_j.ne
    have hr₁_ne_r : P i₀ c ≠ r := fun heq ↦
      hij_ne (hP.2.2.1 c i₀ j hci₀ hcj (heq.trans hPjc.symm))
    have hr₁_rs : P i₀ c ∈ rs := (List.mem_cons.mp hPi₀_mem).resolve_left hr₁_ne_r
    have hr_lt_r₁ : P j c < P i₀ c := hPjc.symm ▸ lt_of_le_of_ne hr_le_r₁ hr₁_ne_r.symm
    let Swap : ℕ → Prop := fun m ↦ m ≤ c ∧ P j m < P i₀ m
    let P₁ : Fin n → ℕ → Fin n :=
      fun s m ↦ if Swap m then P (Equiv.swap i₀ j s) m else P s m
    have hsc : Swap c := ⟨le_rfl, hr_lt_r₁⟩
    have hP₁ : IsKohnertPlacement α D P₁ := by
      refine isKohnertPlacement_of_swap_pair hP Swap
        (fun m hm ↦ ⟨lt_of_le_of_lt hm.1 hci₀, lt_of_le_of_lt hm.1 hcj⟩) ?_ ?_
      · intro s m hms
        by_cases hsm : Swap m
        · simp only [hsm, ↓reduceIte]
          by_cases hsi : s = i₀
          · rw [hsi, Equiv.swap_apply_left]
            exact hsm.2.le.trans (hP.2.2.2.1 i₀ m (lt_of_le_of_lt hsm.1 hci₀))
          · by_cases hsj : s = j
            · rw [hsj, Equiv.swap_apply_right]
              exact (hP.2.2.2.1 i₀ m (lt_of_le_of_lt hsm.1 hci₀)).trans hi₀_lt_j.le
            · rw [Equiv.swap_apply_of_ne_of_ne hsi hsj]
              exact hP.2.2.2.1 s m hms
        · simp only [hsm, ↓reduceIte]
          exact hP.2.2.2.1 s m hms
      · intro s m hm1s
        have hmin_eq : ∀ q : ℕ, q ≤ c →
            (if Swap q then P (Equiv.swap i₀ j i₀) q else P i₀ q) = min (P i₀ q) (P j q) := by
          intro q hqc; rw [Equiv.swap_apply_left]
          by_cases hltq : P j q < P i₀ q
          · have hsq : Swap q := ⟨hqc, hltq⟩
            simp only [hsq, ↓reduceIte, min_eq_right hltq.le]
          · have hnsq : ¬ Swap q := fun h ↦ hltq h.2
            simp only [hnsq, ↓reduceIte, min_eq_left (le_of_not_gt hltq)]
        have hmax_eq : ∀ q : ℕ, q ≤ c →
            (if Swap q then P (Equiv.swap i₀ j j) q else P j q) = max (P i₀ q) (P j q) := by
          intro q hqc; rw [Equiv.swap_apply_right]
          by_cases hltq : P j q < P i₀ q
          · have hsq : Swap q := ⟨hqc, hltq⟩
            simp only [hsq, ↓reduceIte, max_eq_left hltq.le]
          · have hnsq : ¬ Swap q := fun h ↦ hltq h.2
            simp only [hnsq, ↓reduceIte, max_eq_right (le_of_not_gt hltq)]
        by_cases hsi : s = i₀
        · rw [hsi] at hm1s ⊢
          rcases lt_trichotomy m c with hmc | rfl | hcm
          · rw [hmin_eq (m + 1) (by omega), hmin_eq m (by omega)]
            exact inf_le_inf (hP.2.2.2.2 i₀ m hm1s) (hP.2.2.2.2 j m (by omega))
          · have hn1 : ¬ Swap (m + 1) := fun h ↦ by have := h.1; omega
            simp only [hn1, ↓reduceIte, hsc, Equiv.swap_apply_left, hPjc]
            exact hi₀_succ_le hm1s
          · have hn1 : ¬ Swap (m + 1) := fun h ↦ by have := h.1; omega
            have hn0 : ¬ Swap m := fun h ↦ by have := h.1; omega
            simp only [hn1, hn0, ↓reduceIte]
            exact hP.2.2.2.2 i₀ m hm1s
        · by_cases hsj : s = j
          · rw [hsj] at hm1s ⊢
            rcases lt_trichotomy m c with hmc | rfl | hcm
            · rw [hmax_eq (m + 1) (by omega), hmax_eq m (by omega)]
              exact sup_le_sup (hP.2.2.2.2 i₀ m (by omega)) (hP.2.2.2.2 j m hm1s)
            · have hn1 : ¬ Swap (m + 1) := fun h ↦ by have := h.1; omega
              simp only [hn1, ↓reduceIte, hsc, Equiv.swap_apply_right]
              exact (hP.2.2.2.2 j m hm1s).trans (hPjc ▸ hr_le_r₁)
            · have hn1 : ¬ Swap (m + 1) := fun h ↦ by have := h.1; omega
              have hn0 : ¬ Swap m := fun h ↦ by have := h.1; omega
              simp only [hn1, hn0, ↓reduceIte]
              exact hP.2.2.2.2 j m hm1s
          · simp only [Equiv.swap_apply_of_ne_of_ne hsi hsj, ite_self]
            exact hP.2.2.2.2 s m hm1s
    refine ⟨P₁, hP₁, ?_, ?_, by simp [P₁, hsc, hPjc], ?_⟩
    · intro s m hcm
      have hn : ¬ Swap m := fun h ↦ not_lt_of_ge h.1 hcm
      simp only [P₁, hn, ↓reduceIte]
    · intro s hs_not
      have hsi : s ≠ i₀ := fun heq ↦ hs_not (heq ▸ hi₀_rem)
      have hsj : s ≠ j := fun heq ↦ hs_not (heq ▸ hj_rem)
      simp only [P₁, Equiv.swap_apply_of_ne_of_ne hsi hsj, ite_self]
    · intro k
      by_cases hki : k = i₀
      · rw [hki]; simp [P₁, hsc, hPjc, hr_notMem]
      · by_cases hkj : k = j
        · rw [hkj]
          exact ⟨fun _ ↦ ⟨hcj, by simp [P₁, hsc, hr₁_rs]⟩,
            fun _ ↦ Finset.mem_erase.mpr ⟨hij_ne.symm, hj_rem⟩⟩
        · rw [Finset.mem_erase, and_iff_right hki, hbij k]
          have hP₁k : P₁ k c = P k c := by
            simp only [P₁, hsc, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hki hkj]
          rw [hP₁k]
          refine and_congr_right fun hck ↦ ?_
          have hne_r : P k c ≠ r := fun heq ↦
            hkj (hP.2.2.1 c k j hck hcj (heq.trans hPjc.symm))
          simp [List.mem_cons, hne_r]

private lemma exists_colSteps_of_placement {α : Fin n → ℕ} {D : Diagram n} {c : ℕ}
    {nextCol : Fin n → Option (Fin n)} {rs : List (Fin n)} (hpw : rs.Pairwise (· < ·))
    (hrs_mem : ∀ x ∈ rs, (x, c) ∈ D)
    {remLabels : Finset (Fin n)} {P : Fin n → ℕ → Fin n}
    (hP : IsKohnertPlacement α D P)
    (hnext : ∀ (r' i : Fin n), nextCol r' = some i ↔ c + 1 < α i ∧ P i (c + 1) = r')
    (hbij : ∀ i : Fin n, i ∈ remLabels ↔ c < α i ∧ P i c ∈ rs) :
    ∃ (col : Fin n → Option (Fin n)) (P' : Fin n → ℕ → Fin n),
      kohnertLabelColSteps nextCol rs remLabels = some col ∧
      IsKohnertPlacement α D P' ∧
      (∀ (s : Fin n) (m : ℕ), c < m → P' s m = P s m) ∧
      (∀ s : Fin n, s ∉ remLabels → P' s c = P s c) ∧
      (∀ (x i : Fin n), col x = some i ↔ i ∈ remLabels ∧ P' i c = x) := by
  induction rs generalizing remLabels P with
  | nil =>
    have hempty : remLabels = ∅ := by ext i; simp [hbij i]
    subst hempty
    exact ⟨fun _ ↦ none, P, by simp, hP, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩
  | cons r rs ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hr_lt, hrs_pw⟩
    have hr_notMem : r ∉ rs := fun hm ↦ lt_irrefl r (hr_lt r hm)
    rcases hP.2.1 (r, c) (hrs_mem r List.mem_cons_self) with ⟨j, hcj, hPjc⟩
    dsimp only at hcj hPjc
    have hj_rem : j ∈ remLabels := (hbij j).mpr ⟨hcj, hPjc ▸ List.mem_cons_self⟩
    set cand := kohnertLabelCandidates remLabels nextCol r
    have hj_cand : j ∈ cand := mem_kohnertLabelCandidates_iff.mpr
      ⟨hj_rem, fun r' hrr' hnc ↦ by
        rcases (hnext r' j).mp hnc with ⟨hc1j, hPj1⟩
        exact not_le_of_gt hrr' (hPj1 ▸ hPjc ▸ hP.2.2.2.2 j c hc1j)⟩
    have hcand : cand.Nonempty := ⟨j, hj_cand⟩
    set i₀ := cand.min' hcand
    rcases mem_kohnertLabelCandidates_iff.mp (Finset.min'_mem cand hcand) with ⟨hi₀_rem, hi₀_above⟩
    rcases (hbij i₀).mp hi₀_rem with ⟨hci₀, hPi₀_mem⟩
    have hr_le_r₁ : r ≤ P i₀ c := by
      rcases List.mem_cons.mp hPi₀_mem with heq | htail
      · exact heq.ge
      · exact (hr_lt _ htail).le
    have hr_le_i₀ : r ≤ i₀ := hr_le_r₁.trans (hP.2.2.2.1 i₀ c hci₀)
    have hi₀_succ_le : c + 1 < α i₀ → P i₀ (c + 1) ≤ r := fun hm1s ↦ by
      by_contra hgt
      exact hi₀_above (P i₀ (c + 1)) (Nat.lt_of_not_ge hgt) ((hnext _ i₀).mpr ⟨hm1s, rfl⟩)
    obtain ⟨P₁, hP₁, hP₁_gt, hP₁_out, hP₁_i₀, hbij₁⟩ :=
      exists_swap_placement_step hP hr_notMem hi₀_rem hj_rem (Finset.min'_le cand j hj_cand)
        hci₀ hcj hPjc hPi₀_mem hr_le_r₁ hr_le_i₀ hi₀_succ_le hbij
    have hnext₁ : ∀ (r' i : Fin n), nextCol r' = some i ↔ c + 1 < α i ∧ P₁ i (c + 1) = r' := by
      intro r' i; rw [hnext r' i, hP₁_gt i (c + 1) (Nat.lt_succ_self c)]
    obtain ⟨col', P', hcol'_eq, hP', hP'_gt, hP'_out, hcol'_iff⟩ :=
      ih hrs_pw (fun x hx ↦ hrs_mem x (List.mem_cons_of_mem r hx)) hP₁ hnext₁ hbij₁
    have hP'_i₀ : P' i₀ c = r :=
      (hP'_out i₀ (Finset.notMem_erase i₀ remLabels)).trans hP₁_i₀
    refine ⟨Function.update col' r (some i₀), P', ?_, hP',
      fun s m hcm ↦ (hP'_gt s m hcm).trans (hP₁_gt s m hcm),
      fun s hs ↦ (hP'_out s (fun hm ↦ hs (Finset.mem_of_mem_erase hm))).trans (hP₁_out s hs), ?_⟩
    · rw [kohnertLabelColSteps_cons]
      dsimp only
      simp only [cand, hcand, ↓reduceDIte, i₀, hr_le_i₀, ↓reduceIte, hcol'_eq, Option.map_some]
    · intro x i
      rcases eq_or_ne x r with rfl | hxr
      · simp only [Function.update_self, Option.some.injEq]
        refine ⟨fun h ↦ h ▸ ⟨hi₀_rem, hP'_i₀⟩, fun ⟨hi_rem, hP'ic⟩ ↦ ?_⟩
        by_contra hne
        have hi_er : i ∈ remLabels.erase i₀ := Finset.mem_erase.mpr ⟨Ne.symm hne, hi_rem⟩
        obtain ⟨hs_col', _, _, _, _⟩ := kohnertLabelColSteps_sound hrs_pw hcol'_eq
        exact hr_notMem ((hs_col' x).mp (Option.isSome_iff_exists.mpr
          ⟨i, (hcol'_iff x i).mpr ⟨hi_er, hP'ic⟩⟩))
      · rw [Function.update_of_ne hxr, hcol'_iff x i]
        by_cases hii : i = i₀
        · rw [hii]; simp [hP'_i₀, Ne.symm hxr]
        · rw [Finset.mem_erase, and_iff_right hii]

private lemma exists_kohnertLabelFrom_of_placement {α : Fin n → ℕ} {D : Diagram n}
    (c k : ℕ) (hsup : Finset.univ.sup α ≤ c + k)
    {P₀ : Fin n → ℕ → Fin n} (hP₀ : IsKohnertPlacement α D P₀) :
    ∃ (L : Fin n → ℕ → Option (Fin n)) (P : Fin n → ℕ → Fin n),
      kohnertLabelFrom α D c k = some L ∧
      IsKohnertPlacement α D P ∧
      (∀ (m : ℕ), c ≤ m → ∀ (r' i : Fin n), L r' m = some i ↔ m < α i ∧ P i m = r') := by
  induction k generalizing c with
  | zero =>
    refine ⟨fun _ _ ↦ none, P₀, rfl, hP₀, fun m hm r' i ↦ ?_⟩
    have := Finset.le_sup (f := α) (Finset.mem_univ i)
    simp only [reduceCtorEq, false_iff, not_and]; intro; omega
  | succ k ih =>
    obtain ⟨L', P₁, hL', hP₁, hL'_iff⟩ := ih (c + 1) (by omega)
    let rs := (List.finRange n).filter (· ∈ diagramColSet D c)
    have hrs_mem : ∀ x ∈ rs, (x, c) ∈ D := fun x hx ↦ by
      rwa [sortedColRows_mem_iff, mem_diagramColSet_iff] at hx
    have hbij : ∀ i : Fin n, i ∈ Finset.univ.filter (c < α ·) ↔ c < α i ∧ P₁ i c ∈ rs := fun i ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hc ↦ ⟨hc, (sortedColRows_mem_iff _ _).mpr
        (mem_diagramColSet_iff.mpr (hP₁.1 i c hc))⟩, And.left⟩
    obtain ⟨col, P', hcol_steps, hP', hP'_gt, _, hcol_iff⟩ :=
      exists_colSteps_of_placement (sortedColRows_pairwise _) hrs_mem hP₁
        (hL'_iff (c + 1) le_rfl) hbij
    have hcol : kohnertLabelCol (Finset.univ.filter (c < α ·)) (fun r ↦ L' r (c + 1))
        (diagramColSet D c) = some col := by
      simp only [kohnertLabelCol_def, card_diagramColSet_of_placement hP₁ c, ↓reduceIte, hcol_steps]
    refine ⟨fun r m ↦ if m = c then col r else L' r m, P', ?_, hP', fun m hm r' i ↦ ?_⟩
    · rw [kohnertLabelFrom_succ, hL', Option.bind_some, hcol, Option.map_some]
    · rcases eq_or_ne m c with rfl | hmc
      · simp only [↓reduceIte, hcol_iff r' i, Finset.mem_filter, Finset.mem_univ, true_and]
      · simp only [hmc, ↓reduceIte, hL'_iff m (by omega) r' i, hP'_gt i m (by omega)]

private theorem isSome_kohnertLabelRaw_of_mem_kohnertDiagrams {α : Fin n → ℕ} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) : (kohnertLabelRaw α D).isSome := by
  rcases mem_kohnertDiagrams_iff_exists_placement.mp hD with ⟨P₀, hP₀⟩
  have hbox : ∀ p ∈ D, p.2 < Finset.univ.sup α := fun ⟨r, c⟩ hp ↦ by
    rcases hP₀.2.1 (r, c) hp with ⟨i, hci, _⟩
    exact lt_of_lt_of_le hci (Finset.le_sup (f := α) (Finset.mem_univ i))
  obtain ⟨L, _, hL, _, _⟩ :=
    exists_kohnertLabelFrom_of_placement 0 (Finset.univ.sup α) (by omega) hP₀
  rw [kohnertLabelRaw_def]
  split_ifs
  rw [hL]; rfl

/-- Every Kohnert diagram `D ∈ kohnertDiagrams α` succeeds under `kohnertLabel α`. -/
theorem isSome_kohnertLabel_of_mem_kohnertDiagrams {α : Fin n → ℕ} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) : (kohnertLabel α D).isSome := by
  rw [isSome_kohnertLabel_eq_isSome_raw]
  exact isSome_kohnertLabelRaw_of_mem_kohnertDiagrams hD

/-- Termination characterization of greedy Kohnert labeling: `kohnertLabel α D` produces an output
if and only if `D ∈ kohnertDiagrams α`. -/
@[simp, grind =]
theorem isSome_kohnertLabel_iff {α : Fin n → ℕ} {D : Diagram n} :
    (kohnertLabel α D).isSome ↔ D ∈ kohnertDiagrams α :=
  ⟨fun h ↦ let ⟨T, hT⟩ := Option.isSome_iff_exists.mp h
    kohnertLabel_diagram_eq hT ▸ T.diagram_mem_kohnertDiagrams,
   isSome_kohnertLabel_of_mem_kohnertDiagrams⟩

private theorem isSome_kohnertLabelRaw_iff {α : Fin n → ℕ} {D : Diagram n} :
    (kohnertLabelRaw α D).isSome ↔ D ∈ kohnertDiagrams α := by
  rw [← isSome_kohnertLabel_eq_isSome_raw, isSome_kohnertLabel_iff]

/-- `kohnertLabel α D` returns `none` if and only if `D ∉ kohnertDiagrams α`. -/
@[simp]
theorem kohnertLabel_eq_none_iff {α : Fin n → ℕ} {D : Diagram n} :
    kohnertLabel α D = none ↔ D ∉ kohnertDiagrams α := by
  rw [← Option.not_isSome_iff_eq_none, isSome_kohnertLabel_iff]

/-- The Assaf--Searles bijection between Kohnert diagrams `kohnertDiagrams α` and Kohnert tableaux
`KohnertTableau α`, given forward by greedy Kohnert labeling `kohnertLabel α` and backward by
forgetting the cell labels (`KohnertTableau.diagram`). -/
def kohnertDiagramsEquivKohnertTableaux (α : Fin n → ℕ) :
    {D // D ∈ kohnertDiagrams α} ≃ KohnertTableau α where
  toFun D := (kohnertLabel α D.val).get (isSome_kohnertLabel_iff.mpr D.property)
  invFun T := ⟨T.diagram, T.diagram_mem_kohnertDiagrams⟩
  left_inv D := Subtype.ext
    (kohnertLabel_diagram_eq (Option.some_get (isSome_kohnertLabel_iff.mpr D.property)).symm)
  right_inv T := Option.some.inj ((Option.some_get _).trans (kohnertLabel_diagram T))

/-- Defining equation for the forward direction of `kohnertDiagramsEquivKohnertTableaux`. -/
theorem kohnertDiagramsEquivKohnertTableaux_apply (α : Fin n → ℕ)
    (D : {D // D ∈ kohnertDiagrams α}) :
    kohnertDiagramsEquivKohnertTableaux α D =
      (kohnertLabel α D.val).get (isSome_kohnertLabel_iff.mpr D.property) := by rfl

/-- The underlying diagram of `kohnertDiagramsEquivKohnertTableaux α D` is `D.1`. -/
@[simp]
theorem kohnertDiagramsEquivKohnertTableaux_apply_diagram (α : Fin n → ℕ)
    (D : {D // D ∈ kohnertDiagrams α}) :
    (kohnertDiagramsEquivKohnertTableaux α D).diagram = D.val :=
  kohnertLabel_diagram_eq (Option.some_get _).symm

/-- Defining equation for `(kohnertDiagramsEquivKohnertTableaux α).symm`. -/
@[simp]
theorem kohnertDiagramsEquivKohnertTableaux_symm_apply (α : Fin n → ℕ) (T : KohnertTableau α) :
    (kohnertDiagramsEquivKohnertTableaux α).symm T =
      ⟨T.diagram, T.diagram_mem_kohnertDiagrams⟩ := by
  rfl

/-- For `D ∈ kohnertDiagrams α`, `kohnertLabel α D` evaluates to
`some (kohnertDiagramsEquivKohnertTableaux α ⟨D, hD⟩)`. -/
theorem kohnertLabel_eq_some_equiv {α : Fin n → ℕ} {D : Diagram n} (hD : D ∈ kohnertDiagrams α) :
    kohnertLabel α D = some (kohnertDiagramsEquivKohnertTableaux α ⟨D, hD⟩) :=
  (Option.some_get _).symm

/-- Computable finite set of all Kohnert diagrams of `α`, enumerated inside the bounding box via
`kohnertLabel α`. -/
def kohnertLabelDiagrams (α : Fin n → ℕ) : Finset (Diagram n) :=
  ((Finset.univ ×ˢ Finset.range (Finset.univ.sup α)).powerset).filter fun D ↦
    (kohnertLabel α D).isSome

/-- Defining equation for `kohnertLabelDiagrams`. -/
theorem kohnertLabelDiagrams_def (α : Fin n → ℕ) :
    kohnertLabelDiagrams α =
      ((Finset.univ ×ˢ Finset.range (Finset.univ.sup α)).powerset).filter fun D ↦
        (kohnertLabel α D).isSome := by rfl

@[simp]
lemma mem_kohnertLabelDiagrams_iff {α : Fin n → ℕ} {D : Diagram n} :
    D ∈ kohnertLabelDiagrams α ↔ (kohnertLabel α D).isSome := by
  simp only [kohnertLabelDiagrams_def, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rcases Option.isSome_iff_exists.mp h with ⟨T, hT⟩
  have hD : D = T.diagram := (kohnertLabel_diagram_eq hT).symm
  subst hD
  exact fun p hp ↦ Finset.mem_product.mpr
    ⟨Finset.mem_univ p.1, Finset.mem_range.mpr (T.col_lt_sup_of_mem_diagram hp)⟩

/-- `kohnertLabelDiagrams α` coincides with `kohnertDiagrams α`. -/
theorem kohnertLabelDiagrams_eq_kohnertDiagrams (α : Fin n → ℕ) :
    kohnertLabelDiagrams α = kohnertDiagrams α := by
  ext D; rw [mem_kohnertLabelDiagrams_iff, isSome_kohnertLabel_iff]

/-- Computable equivalence between `{D // D ∈ kohnertLabelDiagrams α}` and `KohnertTableau α`. -/
def kohnertLabelDiagramsEquiv (α : Fin n → ℕ) :
    {D // D ∈ kohnertLabelDiagrams α} ≃ KohnertTableau α where
  toFun D := (kohnertLabel α D.val).get (mem_kohnertLabelDiagrams_iff.mp D.property)
  invFun T := ⟨T.diagram, mem_kohnertLabelDiagrams_iff.mpr (by simp)⟩
  left_inv D := Subtype.ext
    (kohnertLabel_diagram_eq (Option.some_get (mem_kohnertLabelDiagrams_iff.mp D.property)).symm)
  right_inv T := Option.some.inj ((Option.some_get _).trans (kohnertLabel_diagram T))

/-- Computable `Fintype` instance on `KohnertTableau α` constructed via `Fintype.ofEquiv` from
`kohnertLabelDiagrams α`. -/
instance instFintypeKohnertTableau (α : Fin n → ℕ) : Fintype (KohnertTableau α) :=
  Fintype.ofEquiv {D // D ∈ kohnertLabelDiagrams α} (kohnertLabelDiagramsEquiv α)

/-- The number of Kohnert tableaux of content `α` equals the number of Kohnert diagrams of `α`. -/
theorem card_kohnertTableau (α : Fin n → ℕ) :
    Fintype.card (KohnertTableau α) = (kohnertDiagrams α).card := by
  rw [← Fintype.card_coe (kohnertDiagrams α)]
  exact (Fintype.card_congr (kohnertDiagramsEquivKohnertTableaux α)).symm

/-- Explicit enumeration of the five Kohnert diagrams of `![0, 2, 1] : Fin 3 → ℕ`. -/
theorem kohnertDiagrams_finThree_zero_two_one :
    kohnertDiagrams (![0, 2, 1] : Fin 3 → ℕ) =
      {{(1, 0), (1, 1), (2, 0)},
       {(1, 0), (0, 1), (2, 0)},
       {(0, 0), (1, 0), (1, 1)},
       {(0, 0), (1, 0), (0, 1)},
       {(0, 0), (0, 1), (2, 0)}} := by
  rw [← kohnertLabelDiagrams_eq_kohnertDiagrams]; decide

/-- Concrete benchmark check: there are exactly `5` Kohnert tableaux of content `![0, 2, 1]`. -/
theorem card_kohnertTableau_finThree_zero_two_one :
    Fintype.card (KohnertTableau ![0, 2, 1]) = 5 := by
  rw [card_kohnertTableau, kohnertDiagrams_finThree_zero_two_one]; decide

end Bijection

end KeyPolynomial
