module

public import PaperLib.Combinatorics.Young.FerrersChain
public import PaperLib.Order.Partition.ArcDiagram
public import TauCeti.Combinatorics.Young.Addable
public import TauCeti.Combinatorics.Young.VerticalStrip

/-!
# Vacillating Tableaux and the Chen–Deng–Du–Stanley–Yan Bijection

This module develops vacillating sequences of Young diagrams and formalizes the
Chen–Deng–Du–Stanley–Yan (2007) bijection between set partitions of `{0, …, n}` and vacillating
tableaux of length `2n`, together with the resulting symmetry and equinumerosity between
`k`-noncrossing and `k`-nonnesting partitions of `Fin m`.

A vacillating sequence of length `2n` is a sequence `V : Fin (2 * n + 1) → YoungDiagram`
starting and ending at `⊥` such that each even-to-odd step adds at most one cell
(`YoungDiagram.IsAddAtMostOne (V (2 * i)) (V (2 * i + 1))`) and each odd-to-next-even step
removes at most one cell (`YoungDiagram.IsAddAtMostOne (V (2 * i + 2)) (V (2 * i + 1))`).
Under the linear arc-diagram representation of set partitions (`Finpartition.equivArcSet`),
identifying each arc `(i, j)` (`i < j`) with cell `(i, n - j)` in the staircase diagram
`YoungDiagram.staircase n` produces a normalized `01`-filling with at most one `1` in every
row and every column. Transporting along Krattenthaler's Ferrers growth bijection
(`YoungDiagram.ferrersGrowthEquiv`) and boundary step conservation (`FerrersChain`) yields an
explicit bijection `Finpartition.equivVacillating` onto vacillating sequences.

Using the Ferrers NE-chain and boxed SE-chain boundary characterizations
(`YoungDiagram.exists_isFerrersNEChain_length_iff` and
`YoungDiagram.exists_isFerrersSEChain_box_length_iff`), the maximal first-row length across `V`
detects `k`-nestings while the maximal first-column height detects `k`-crossings. Diagram
transposition therefore induces an involution `Finpartition.transposeArcDual` exchanging
`k`-crossings and `k`-nestings, yielding `Finpartition.isKNoncrossingEquivIsKNonnesting` and
`Finpartition.card_isKNoncrossing_eq_isKNonnesting`.

## Main declarations

- `YoungDiagram.IsAddAtMostOne`, `YoungDiagram.IsVacillatingSeq`, `YoungDiagram.VacillatingSeq`:
  single-step inclusion/cardinality relation and vacillating Young-diagram sequences.
- `YoungDiagram.transposeVacillating`: diagram-transpose involution on vacillating sequences.
- `Finpartition.equivVacillating`: bijection between
  `Finpartition (Finset.univ : Finset (Fin (n + 1)))` and `YoungDiagram.VacillatingSeq n`.
- `Finpartition.hasKNesting_iff_exists_le_rowLen_equivVacillating`,
  `Finpartition.hasKCrossing_iff_exists_le_colLen_equivVacillating`: first-row and first-column
  characterizations of `k`-nestings and `k`-crossings.
- `Finpartition.transposeArcDual`, `Finpartition.isKNoncrossingEquivIsKNonnesting`,
  `Finpartition.card_isKNoncrossing_eq_isKNonnesting`: crossing/nesting involution, explicit
  bijection, and cardinality equality for all `m, k : ℕ`.

## References

* Sherry H. F. Yan, *Ascent sequences and 3-nonnesting set partitions*, arXiv:1208.1915 (2012)
  (source licensed under CC BY 3.0).
-/

public section

namespace YoungDiagram

section StepRelation

/-- A single vacillating-step relation `prev ≤ next` adding at most one box: `prev` is contained
in `next` and `next.card ≤ prev.card + 1`. -/
def IsAddAtMostOne (prev next : YoungDiagram) : Prop :=
  prev ≤ next ∧ next.card ≤ prev.card + 1

/-- Definitional characterization of `YoungDiagram.IsAddAtMostOne`. -/
theorem isAddAtMostOne_def (prev next : YoungDiagram) :
    IsAddAtMostOne prev next = (prev ≤ next ∧ next.card ≤ prev.card + 1) := by
  rfl

/-- Characterization of `YoungDiagram.IsAddAtMostOne`. -/
@[simp, grind =]
theorem isAddAtMostOne_iff (prev next : YoungDiagram) :
    IsAddAtMostOne prev next ↔ prev ≤ next ∧ next.card ≤ prev.card + 1 := by
  rfl

/-- Containment of Young diagrams from `IsAddAtMostOne`. -/
theorem IsAddAtMostOne.le {prev next : YoungDiagram} (h : IsAddAtMostOne prev next) :
    prev ≤ next := by
  exact h.1

/-- Cell-count bound from `IsAddAtMostOne`. -/
theorem IsAddAtMostOne.card_le {prev next : YoungDiagram} (h : IsAddAtMostOne prev next) :
    next.card ≤ prev.card + 1 := by
  exact h.2

/-- `IsAddAtMostOne` is reflexive. -/
theorem isAddAtMostOne_refl (μ : YoungDiagram) : IsAddAtMostOne μ μ := by
  exact ⟨le_rfl, Nat.le_succ _⟩

/-- `IsAddAtMostOne ⊥ μ` holds if and only if `μ` has at most one cell. -/
theorem isAddAtMostOne_bot_iff {μ : YoungDiagram} : IsAddAtMostOne ⊥ μ ↔ μ.card ≤ 1 := by
  rw [isAddAtMostOne_iff]
  have hle : (⊥ : YoungDiagram) ≤ μ := bot_le
  have hbot : (⊥ : YoungDiagram).card = 0 := rfl
  simp [hle, hbot]

/-- A diagram `next` extends `prev` by at most one cell if and only if either `next = prev` or
`next` is a single-square addition of `prev`. -/
theorem isAddAtMostOne_iff_eq_or_isSingleSquareAdd {prev next : YoungDiagram} :
    IsAddAtMostOne prev next ↔ next = prev ∨ IsSingleSquareAdd prev next := by
  rw [isAddAtMostOne_iff, isSingleSquareAdd_iff]
  constructor
  · rintro ⟨hle, hcard⟩
    have hsub : prev.cells ⊆ next.cells := hle
    have hle_card : prev.cells.card ≤ next.cells.card := Finset.card_le_card hsub
    have hcard_cells : next.cells.card ≤ prev.cells.card + 1 := hcard
    rcases Nat.eq_or_lt_of_le hle_card with h_eq | h_lt
    · exact Or.inl (YoungDiagram.ext (Finset.eq_of_subset_of_card_le hsub h_eq.symm.le).symm)
    · exact Or.inr ⟨hle, by change next.cells.card = prev.cells.card + 1; omega⟩
  · rintro (rfl | ⟨hle, hcard⟩)
    · exact ⟨le_rfl, Nat.le_succ _⟩
    · exact ⟨hle, by omega⟩

/-- A diagram `next` extends `prev` by at most one cell if and only if either `next = prev` or
erasing a corner of `next` yields `prev`. -/
theorem isAddAtMostOne_iff_eq_or_exists_erase {prev next : YoungDiagram} :
    IsAddAtMostOne prev next ↔ next = prev ∨ ∃ c, next.IsCorner c ∧ next.erase c = prev := by
  rw [isAddAtMostOne_iff_eq_or_isSingleSquareAdd, isSingleSquareAdd_iff_exists_erase]

/-- Equivalently, `next` extends `prev` by at most one cell if and only if either `next = prev` or
`next` is obtained from `prev` by adding an addable cell. -/
theorem isAddAtMostOne_iff_eq_or_exists_addCell {prev next : YoungDiagram} :
    IsAddAtMostOne prev next ↔ next = prev ∨ ∃ c, prev.IsAddable c ∧ prev.addCell c = next := by
  rw [isAddAtMostOne_iff_eq_or_isSingleSquareAdd, isSingleSquareAdd_iff_exists_addCell]

/-- Diagram transposition preserves `IsAddAtMostOne`. -/
theorem isAddAtMostOne_transpose_iff {prev next : YoungDiagram} :
    IsAddAtMostOne prev.transpose next.transpose ↔ IsAddAtMostOne prev next := by
  simp [isAddAtMostOne_iff, transpose_le_iff, card_transpose]

/-- Adding at most one cell forms a vertical strip. -/
theorem IsAddAtMostOne.isVerticalStrip {prev next : YoungDiagram}
    (h : IsAddAtMostOne prev next) : next.IsVerticalStrip prev := by
  rcases isAddAtMostOne_iff_eq_or_isSingleSquareAdd.mp h with rfl | hs
  · exact isVerticalStrip_iff.mpr fun i ↦ ⟨le_rfl, Nat.le_succ _⟩
  · exact hs.isVerticalStrip

/-- Adding at most one cell forms a horizontal strip (interlacing). -/
theorem IsAddAtMostOne.interlacedBy {prev next : YoungDiagram}
    (h : IsAddAtMostOne prev next) : next.InterlacedBy prev := by
  rcases isAddAtMostOne_iff_eq_or_isSingleSquareAdd.mp h with rfl | hs
  · exact interlacedBy_iff.mpr fun i ↦ ⟨rowLen_anti _ i (i + 1) (Nat.le_succ i), le_rfl⟩
  · exact hs.interlacedBy

/-- If `IsAddAtMostOne prev next` and `next ≠ prev`, there is a unique row in which `next` is
strictly longer than `prev`. -/
theorem IsAddAtMostOne.exists_unique_rowLen_lt {prev next : YoungDiagram}
    (h : IsAddAtMostOne prev next) (hne : next ≠ prev) :
    ∃! i : ℕ, prev.rowLen i < next.rowLen i := by
  rcases isAddAtMostOne_iff_eq_or_isSingleSquareAdd.mp h with rfl | hs
  · exact (hne rfl).elim
  · exact hs.exists_unique_rowLen_lt

/-- If `IsAddAtMostOne prev next` and `prev.rowLen r < next.rowLen r`, then `next` lengthens row
`r` by `1` and leaves every other row unchanged. -/
theorem IsAddAtMostOne.rowLen_eq_add_ite {prev next : YoungDiagram}
    (h : IsAddAtMostOne prev next) {r : ℕ} (hr : prev.rowLen r < next.rowLen r) (i : ℕ) :
    next.rowLen i = prev.rowLen i + if i = r then 1 else 0 := by
  have hne : next ≠ prev := fun heq ↦ by rw [heq] at hr; exact lt_irrefl _ hr
  rcases isAddAtMostOne_iff_eq_or_isSingleSquareAdd.mp h with rfl | hs
  · exact (hne rfl).elim
  · exact hs.rowLen_eq_add_ite hr i

/-- If `next` has one extra cell at the end of row `r` compared to `prev`, then
`IsAddAtMostOne prev next`. -/
theorem isAddAtMostOne_of_rowLen_eq_add_ite {prev next : YoungDiagram} (r : ℕ)
    (h : ∀ i, next.rowLen i = prev.rowLen i + if i = r then 1 else 0) :
    IsAddAtMostOne prev next :=
  isAddAtMostOne_iff_eq_or_isSingleSquareAdd.mpr
    (Or.inr (isSingleSquareAdd_of_rowLen_eq_add_ite r h))

/-- When `IsAddAtMostOne prev next` and `prev.rowLen r < next.rowLen r`, `(r, prev.rowLen r)` is a
corner of `next` whose erasure is `prev`. -/
theorem IsAddAtMostOne.isCorner_of_rowLen_lt {prev next : YoungDiagram}
    (h : IsAddAtMostOne prev next) {r : ℕ} (hr : prev.rowLen r < next.rowLen r) :
    next.IsCorner (r, prev.rowLen r) ∧ next.erase (r, prev.rowLen r) = prev := by
  have hne : next ≠ prev := fun heq ↦ by rw [heq] at hr; exact lt_irrefl _ hr
  rcases isAddAtMostOne_iff_eq_or_isSingleSquareAdd.mp h with rfl | hs
  · exact (hne rfl).elim
  · exact hs.isCorner_of_rowLen_lt hr

/-- When `IsAddAtMostOne prev next` and `prev.rowLen r < next.rowLen r`, row `r + 1` of `next` is
strictly shorter than row `r` of `next`. -/
theorem IsAddAtMostOne.rowLen_succ_lt_of_rowLen_lt {prev next : YoungDiagram}
    (h : IsAddAtMostOne prev next) {r : ℕ} (hr : prev.rowLen r < next.rowLen r) :
    next.rowLen (r + 1) < next.rowLen r := by
  have hne : next ≠ prev := fun heq ↦ by rw [heq] at hr; exact lt_irrefl _ hr
  rcases isAddAtMostOne_iff_eq_or_isSingleSquareAdd.mp h with rfl | hs
  · exact (hne rfl).elim
  · exact hs.rowLen_succ_lt_of_rowLen_lt hr

end StepRelation

section VacillatingSequences

/-- A **vacillating sequence** of length `2 * n` is a sequence `V : Fin (2 * n + 1) → YoungDiagram`
starting and ending at `⊥` such that each step from `2 * i` to `2 * i + 1` adds at most one cell
and each step from `2 * i + 1` to `2 * i + 2` removes at most one cell. -/
def IsVacillatingSeq (n : ℕ) (V : Fin (2 * n + 1) → YoungDiagram) : Prop :=
  V 0 = ⊥ ∧ V (Fin.last (2 * n)) = ⊥ ∧
    ∀ i : Fin n,
      IsAddAtMostOne (V ⟨2 * i.val, by omega⟩) (V ⟨2 * i.val + 1, by omega⟩) ∧
      IsAddAtMostOne (V ⟨2 * i.val + 2, by omega⟩) (V ⟨2 * i.val + 1, by omega⟩)

/-- Definitional characterization of `YoungDiagram.IsVacillatingSeq`. -/
theorem isVacillatingSeq_def (n : ℕ) (V : Fin (2 * n + 1) → YoungDiagram) :
    IsVacillatingSeq n V =
      (V 0 = ⊥ ∧ V (Fin.last (2 * n)) = ⊥ ∧
        ∀ i : Fin n,
          IsAddAtMostOne (V ⟨2 * i.val, by omega⟩) (V ⟨2 * i.val + 1, by omega⟩) ∧
          IsAddAtMostOne (V ⟨2 * i.val + 2, by omega⟩) (V ⟨2 * i.val + 1, by omega⟩)) := by
  rfl

/-- Characterization of `YoungDiagram.IsVacillatingSeq`. -/
@[simp, grind =]
theorem isVacillatingSeq_iff (n : ℕ) (V : Fin (2 * n + 1) → YoungDiagram) :
    IsVacillatingSeq n V ↔
      V 0 = ⊥ ∧ V (Fin.last (2 * n)) = ⊥ ∧
        ∀ i : Fin n,
          IsAddAtMostOne (V ⟨2 * i.val, by omega⟩) (V ⟨2 * i.val + 1, by omega⟩) ∧
          IsAddAtMostOne (V ⟨2 * i.val + 2, by omega⟩) (V ⟨2 * i.val + 1, by omega⟩) := by
  rfl

/-- The type of vacillating Young-diagram sequences of length `2 * n`. -/
abbrev VacillatingSeq (n : ℕ) : Type :=
  {V : Fin (2 * n + 1) → YoungDiagram // IsVacillatingSeq n V}

/-- The trivial vacillating sequence staying identically at `⊥`. -/
def emptyVacillatingSeq (n : ℕ) : VacillatingSeq n :=
  ⟨fun _ ↦ ⊥, ⟨rfl, rfl, fun _ ↦ ⟨isAddAtMostOne_refl ⊥, isAddAtMostOne_refl ⊥⟩⟩⟩

/-- Evaluation of `YoungDiagram.emptyVacillatingSeq` at any index `t`. -/
@[simp]
theorem emptyVacillatingSeq_apply_coe (n : ℕ) (t : Fin (2 * n + 1)) :
    (emptyVacillatingSeq n).val t = ⊥ := by
  rfl

private theorem transpose_bot : (⊥ : YoungDiagram).transpose = ⊥ := by
  ext ⟨a, b⟩
  simp

private theorem transpose_eq_bot_iff {μ : YoungDiagram} : μ.transpose = ⊥ ↔ μ = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← transpose_transpose μ, h, transpose_bot]
  · rw [h, transpose_bot]

/-- Componentwise diagram transposition preserves `IsVacillatingSeq`. -/
theorem isVacillatingSeq_transpose_iff (n : ℕ) (V : Fin (2 * n + 1) → YoungDiagram) :
    IsVacillatingSeq n (fun t ↦ (V t).transpose) ↔ IsVacillatingSeq n V := by
  simp [isVacillatingSeq_iff, transpose_eq_bot_iff]

/-- Diagram transposition induces a canonical involution on vacillating sequences of length
`2 * n`. -/
def transposeVacillating (n : ℕ) : VacillatingSeq n ≃ VacillatingSeq n where
  toFun V := ⟨fun t ↦ (V.val t).transpose, (isVacillatingSeq_transpose_iff n V.val).mpr V.property⟩
  invFun V := ⟨fun t ↦ (V.val t).transpose, (isVacillatingSeq_transpose_iff n V.val).mpr V.property⟩
  left_inv V := Subtype.ext (funext fun t ↦ transpose_transpose (V.val t))
  right_inv V := Subtype.ext (funext fun t ↦ transpose_transpose (V.val t))

/-- Evaluation of `YoungDiagram.transposeVacillating` at index `t`. -/
@[simp]
theorem transposeVacillating_apply_coe (n : ℕ) (V : VacillatingSeq n) (t : Fin (2 * n + 1)) :
    (transposeVacillating n V).val t = (V.val t).transpose := by
  rfl

/-- `YoungDiagram.transposeVacillating` is self-inverse. -/
@[simp]
theorem transposeVacillating_symm_eq (n : ℕ) :
    (transposeVacillating n).symm = transposeVacillating n := by
  rfl

end VacillatingSequences

end YoungDiagram

namespace Finpartition

section StaircaseFillingBridge

private def IsStaircaseZeroOneArcMatrix (n : ℕ) (M : ℕ → ℕ → ℕ) : Prop :=
  (YoungDiagram.staircase n).IsFerrersFilling M ∧
    (∀ x : ℕ, ∑ y ∈ Finset.range (n - x), M x y ≤ 1) ∧
    (∀ y : ℕ, ∑ x ∈ Finset.range (n - y), M x y ≤ 1)

private def arcSetToFilling (n : ℕ)
    (A : Finset (Fin (n + 1) × Fin (n + 1))) (x y : ℕ) : ℕ :=
  if h : x + y < n then
    if (⟨x, by omega⟩, ⟨n - y, by omega⟩) ∈ A then 1 else 0
  else 0

private def fillingToArcSet (n : ℕ) (M : ℕ → ℕ → ℕ) :
    Finset (Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ M p.1.val (n - p.2.val) = 1

private lemma arcSetToFilling_eq_one_iff {n : ℕ}
    {A : Finset (Fin (n + 1) × Fin (n + 1))} {x y : ℕ} :
    arcSetToFilling n A x y = 1 ↔
      ∃ h : x + y < n, (⟨x, by omega⟩, ⟨n - y, by omega⟩) ∈ A := by
  dsimp only [arcSetToFilling]
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ rfl⟩
  · constructor
    · intro h0; cases h0
    · rintro ⟨_, ha⟩; exact (h2 ha).elim
  · constructor
    · intro h0; cases h0
    · rintro ⟨hx, _⟩; exact (h1 hx).elim

private lemma arcSetToFilling_eq_zero_iff {n : ℕ}
    {A : Finset (Fin (n + 1) × Fin (n + 1))} {x y : ℕ} :
    arcSetToFilling n A x y = 0 ↔
      ¬ (x + y < n ∧ ∀ h : x + y < n, (⟨x, by omega⟩, ⟨n - y, by omega⟩) ∈ A) := by
  dsimp only [arcSetToFilling]
  split_ifs with h1 h2
  · constructor
    · intro h0; cases h0
    · intro hnot; exact (hnot ⟨h1, fun _ ↦ h2⟩).elim
  · constructor
    · rintro _ ⟨_, ha⟩; exact h2 (ha h1)
    · intro _; rfl
  · constructor
    · rintro _ ⟨hx, _⟩; exact h1 hx
    · intro _; rfl

private lemma arcSetToFilling_le_one (n : ℕ)
    (A : Finset (Fin (n + 1) × Fin (n + 1))) (x y : ℕ) :
    arcSetToFilling n A x y ≤ 1 := by
  dsimp only [arcSetToFilling]
  split_ifs <;> omega

private lemma mem_fillingToArcSet {n : ℕ} {M : ℕ → ℕ → ℕ}
    {p : Fin (n + 1) × Fin (n + 1)} :
    p ∈ fillingToArcSet n M ↔ p.1 < p.2 ∧ M p.1.val (n - p.2.val) = 1 := by
  simp [fillingToArcSet]

private lemma sum_range_le_one_of_pairwise_eq {k : ℕ} {f : ℕ → ℕ}
    (hle : ∀ i, f i ≤ 1)
    (huniq : ∀ i₁ < k, ∀ i₂ < k, f i₁ = 1 → f i₂ = 1 → i₁ = i₂) :
    ∑ i ∈ Finset.range k, f i ≤ 1 := by
  by_cases hex : ∃ i ∈ Finset.range k, f i = 1
  · obtain ⟨i, hi, hfi⟩ := hex
    have hsum : ∑ j ∈ Finset.range k, f j = ∑ j ∈ Finset.range k, if j = i then 1 else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hik : i < k := Finset.mem_range.mp hi
      by_cases hji : j = i
      · subst hji; simp [hfi]
      · have h0 : f j = 0 := by
          have hj1 : f j ≠ 1 := fun hfj ↦ hji (huniq j hjk i hik hfj hfi)
          have := hle j
          omega
        simp [hji, h0]
    rw [hsum, Finset.sum_ite_eq']
    simp [hi]
  · push Not at hex
    have hsum : ∑ j ∈ Finset.range k, f j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : f j ≠ 1 := hex j hj
      have := hle j
      omega
    omega

private lemma eq_of_sum_range_le_one {k : ℕ} {f : ℕ → ℕ}
    (hsum : ∑ i ∈ Finset.range k, f i ≤ 1)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < k) (hi₂ : i₂ < k) (hf₁ : f i₁ = 1) (hf₂ : f i₂ = 1) :
    i₁ = i₂ := by
  by_contra hne
  have h1 : f i₁ + f i₂ ≤ ∑ i ∈ Finset.range k, f i := by
    have hsub : {i₁, i₂} ⊆ Finset.range k := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact Finset.mem_range.mpr hi₁
      · rw [Finset.mem_singleton.mp hx2]
        exact Finset.mem_range.mpr hi₂
    have hsum_pair : ∑ i ∈ ({i₁, i₂} : Finset ℕ), f i = f i₁ + f i₂ := by
      rw [Finset.sum_pair hne]
    rw [← hsum_pair]
    exact Finset.sum_le_sum_of_subset hsub
  omega

private lemma arcSetToFilling_isStaircaseMatrix (n : ℕ)
    (A : {A : Finset (Fin (n + 1) × Fin (n + 1)) //
      IsArcSet (Finset.univ : Finset (Fin (n + 1))) A}) :
    IsStaircaseZeroOneArcMatrix n (arcSetToFilling n A.val) := by
  refine ⟨(YoungDiagram.isFerrersFilling_iff).mpr ⟨arcSetToFilling_le_one n A.val, ?_, ?_⟩, ?_, ?_⟩
  · intro x y h
    obtain ⟨hxy, -⟩ := arcSetToFilling_eq_one_iff.mp h
    exact YoungDiagram.mem_staircase.mpr (by omega)
  · intro x y hnot
    rw [arcSetToFilling_eq_zero_iff]
    rintro ⟨hxy, -⟩
    exact hnot (YoungDiagram.mem_staircase.mpr (by omega))
  · intro x
    refine sum_range_le_one_of_pairwise_eq (arcSetToFilling_le_one n A.val x)
      fun y₁ hy₁ y₂ hy₂ h1 h2 ↦ ?_
    obtain ⟨hx1, ha1⟩ := arcSetToFilling_eq_one_iff.mp h1
    obtain ⟨hx2, ha2⟩ := arcSetToFilling_eq_one_iff.mp h2
    have hjeq := A.property.right_unique ha1 ha2
    have hval := congrArg Fin.val hjeq
    dsimp only at hval
    omega
  · intro y
    refine sum_range_le_one_of_pairwise_eq (fun x ↦ arcSetToFilling_le_one n A.val x y)
      fun x₁ hx₁ x₂ hx₂ h1 h2 ↦ ?_
    obtain ⟨hx1, ha1⟩ := arcSetToFilling_eq_one_iff.mp h1
    obtain ⟨hx2, ha2⟩ := arcSetToFilling_eq_one_iff.mp h2
    have hieq := A.property.left_unique ha1 ha2
    exact congrArg Fin.val hieq

private lemma fillingToArcSet_isArcSet (n : ℕ)
    (M : {M : ℕ → ℕ → ℕ // IsStaircaseZeroOneArcMatrix n M}) :
    IsArcSet (Finset.univ : Finset (Fin (n + 1))) (fillingToArcSet n M.val) := by
  refine (isArcSet_iff _ _).mpr ⟨fun p hp ↦ ?_, fun i j₁ j₂ h₁ h₂ ↦ ?_, fun i₁ i₂ j h₁ h₂ ↦ ?_⟩
  · exact ⟨Finset.mem_univ _, Finset.mem_univ _, (mem_fillingToArcSet.mp hp).1⟩
  · obtain ⟨hij₁, hm₁⟩ := mem_fillingToArcSet.mp h₁
    obtain ⟨hij₂, hm₂⟩ := mem_fillingToArcSet.mp h₂
    have hj₁_lt : j₁.val ≤ n := Nat.lt_succ_iff.mp j₁.isLt
    have hj₂_lt : j₂.val ≤ n := Nat.lt_succ_iff.mp j₂.isLt
    have hlt₁ : i.val < j₁.val := hij₁
    have hlt₂ : i.val < j₂.val := hij₂
    have hy := eq_of_sum_range_le_one (M.property.2.1 i.val) (i₁ := n - j₁.val) (i₂ := n - j₂.val)
      (by omega) (by omega) hm₁ hm₂
    exact Fin.ext (by omega)
  · obtain ⟨hi₁j, hm₁⟩ := mem_fillingToArcSet.mp h₁
    obtain ⟨hi₂j, hm₂⟩ := mem_fillingToArcSet.mp h₂
    have hj_lt : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
    have hlt₁ : i₁.val < j.val := hi₁j
    have hlt₂ : i₂.val < j.val := hi₂j
    have hx := eq_of_sum_range_le_one (M.property.2.2 (n - j.val)) (i₁ := i₁.val) (i₂ := i₂.val)
      (by omega) (by omega) hm₁ hm₂
    exact Fin.ext hx

private noncomputable def arcSetMatrixEquiv (n : ℕ) :
    {A : Finset (Fin (n + 1) × Fin (n + 1)) //
        IsArcSet (Finset.univ : Finset (Fin (n + 1))) A} ≃
      {M : ℕ → ℕ → ℕ // IsStaircaseZeroOneArcMatrix n M} where
  toFun A := ⟨arcSetToFilling n A.val, arcSetToFilling_isStaircaseMatrix n A⟩
  invFun M := ⟨fillingToArcSet n M.val, fillingToArcSet_isArcSet n M⟩
  left_inv A := by
    apply Subtype.ext
    ext ⟨i, j⟩
    rw [mem_fillingToArcSet, arcSetToFilling_eq_one_iff]
    constructor
    · rintro ⟨hij, hx, ha⟩
      have hj_le : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
      have hij' : i.val < j.val := hij
      have h_eq : (⟨i.val, by omega⟩, ⟨n - (n - j.val), by omega⟩) = (i, j) := by
        exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))
      rwa [← h_eq]
    · intro hijA
      have hij : i < j := A.property.lt hijA
      have hj_le : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
      have hij' : i.val < j.val := hij
      dsimp only
      refine ⟨hij, by omega, ?_⟩
      have h_eq : (⟨i.val, by omega⟩, ⟨n - (n - j.val), by omega⟩) = (i, j) := by
        exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))
      rwa [h_eq]
  right_inv M := by
    apply Subtype.ext
    funext x y
    change arcSetToFilling n (fillingToArcSet n M.val) x y = M.val x y
    have hM := M.property.1
    by_cases h1 : M.val x y = 1
    · have hmem := YoungDiagram.mem_staircase.mp (hM.mem_of_eq_one h1)
      have hlt : (⟨x, by omega⟩ : Fin (n + 1)) < ⟨n - y, by omega⟩ := by
        change x < n - y; omega
      have hsub : n - (n - y) = y := by omega
      have ha : arcSetToFilling n (fillingToArcSet n M.val) x y = 1 := by
        rw [arcSetToFilling_eq_one_iff]
        refine ⟨by omega, mem_fillingToArcSet.mpr ⟨hlt, ?_⟩⟩
        dsimp only
        rwa [hsub]
      rw [h1, ha]
    · have h0 : M.val x y = 0 := by have := hM.le_one x y; omega
      have ha : arcSetToFilling n (fillingToArcSet n M.val) x y = 0 := by
        rw [arcSetToFilling_eq_zero_iff]
        rintro ⟨hxy, ha⟩
        have hm := (mem_fillingToArcSet.mp (ha hxy)).2
        dsimp only at hm
        have hsub : n - (n - y) = y := by omega
        rw [hsub] at hm
        exact h1 hm
      rw [h0, ha]

private abbrev castBoundaryIdx (n : ℕ) (t : Fin (2 * n + 1)) :
    Fin ((YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length + 1) :=
  t.cast (by rw [YoungDiagram.length_ferrersWord_staircase])

private abbrev uncastBoundaryIdx (n : ℕ)
    (i : Fin ((YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length + 1)) :
    Fin (2 * n + 1) :=
  i.cast (by rw [YoungDiagram.length_ferrersWord_staircase])

private lemma castBoundaryIdx_uncastBoundaryIdx (n : ℕ)
    (i : Fin ((YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length + 1)) :
    castBoundaryIdx n (uncastBoundaryIdx n i) = i :=
  Fin.ext rfl

private lemma uncastBoundaryIdx_castBoundaryIdx (n : ℕ) (t : Fin (2 * n + 1)) :
    uncastBoundaryIdx n (castBoundaryIdx n t) = t :=
  Fin.ext rfl

private lemma matrix_to_vacillating_spec (n : ℕ)
    (M : {M : ℕ → ℕ → ℕ // IsStaircaseZeroOneArcMatrix n M}) :
    YoungDiagram.IsVacillatingSeq n
      (fun t ↦ YoungDiagram.ferrersGrowthBoundary (YoungDiagram.staircase n) M.val
        (castBoundaryIdx n t)) := by
  have hM := M.property.1
  have hcol := M.property.2.1
  have hrow := M.property.2.2
  refine (YoungDiagram.isVacillatingSeq_iff n _).mpr ⟨?_, ?_, fun k ↦ ⟨?_, ?_⟩⟩
  · have h0 : castBoundaryIdx n 0 = 0 := Fin.ext rfl
    rw [h0]
    exact YoungDiagram.ferrersGrowthBoundary_zero (YoungDiagram.staircase n) M.val
  · have hl : castBoundaryIdx n (Fin.last (2 * n)) =
        Fin.last (YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length := by
      ext
      simp only [castBoundaryIdx, Fin.val_cast, Fin.val_last,
        YoungDiagram.length_ferrersWord_staircase]
    rw [hl]
    exact YoungDiagram.ferrersGrowthBoundary_last (YoungDiagram.staircase n) M.val
  · let i : Fin (YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length :=
      ⟨2 * k.val, by rw [YoungDiagram.length_ferrersWord_staircase]; omega⟩
    have hi : (YoungDiagram.ferrersWord (YoungDiagram.staircase n))[i] = .right :=
      YoungDiagram.ferrersWord_staircase_even n k.val k.isLt
    have hcorner : ((YoungDiagram.ferrersBoundaryCorners (YoungDiagram.staircase n))[i.val]'(
        Nat.lt_succ_of_lt i.isLt |>.trans_eq
          (by rw [YoungDiagram.length_ferrersBoundaryCorners,
            YoungDiagram.length_ferrersWord]))).1 = k.val := by
      dsimp only [i]
      rw [YoungDiagram.ferrersBoundaryCorners_staircase_even n k.val k.isLt.le]
    have hsum_eq : ∑ y' ∈ Finset.range ((YoungDiagram.staircase n).colLen k.val), M.val k.val y' =
        ∑ y' ∈ Finset.range (n - k.val), M.val k.val y' := by
      rw [YoungDiagram.colLen_staircase_eq]
    have hbound := hcol k.val
    have hcast0 : castBoundaryIdx n ⟨2 * k.val, by omega⟩ = i.castSucc := Fin.ext rfl
    have hcast1 : castBoundaryIdx n ⟨2 * k.val + 1, by omega⟩ = i.succ := Fin.ext rfl
    rw [hcast0, hcast1]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbound with h0 | h1
    · have heq := (YoungDiagram.ferrersGrowthBoundary_succ_eq_castSucc_of_right_iff
        hM.le_one hi).mpr (by rw [hcorner, hsum_eq]; exact h0)
      rw [heq]
      exact YoungDiagram.isAddAtMostOne_refl _
    · have hsingle := (YoungDiagram.isSingleSquareAdd_ferrersGrowthBoundary_of_right_iff
        hM.le_one hi).mpr (by rw [hcorner, hsum_eq]; exact h1)
      exact YoungDiagram.isAddAtMostOne_iff_eq_or_isSingleSquareAdd.mpr (Or.inr hsingle)
  · let i : Fin (YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length :=
      ⟨2 * k.val + 1, by rw [YoungDiagram.length_ferrersWord_staircase]; omega⟩
    have hi : (YoungDiagram.ferrersWord (YoungDiagram.staircase n))[i] = .down :=
      YoungDiagram.ferrersWord_staircase_odd n k.val k.isLt
    have hcorner : ((YoungDiagram.ferrersBoundaryCorners (YoungDiagram.staircase n))[i.val]'(
        Nat.lt_succ_of_lt i.isLt |>.trans_eq
          (by rw [YoungDiagram.length_ferrersBoundaryCorners,
            YoungDiagram.length_ferrersWord]))).2 - 1 = n - (k.val + 1) := by
      dsimp only [i]
      rw [YoungDiagram.ferrersBoundaryCorners_staircase_odd n k.val k.isLt]
      dsimp only
      omega
    have hsum_eq :
        ∑ x' ∈ Finset.range ((YoungDiagram.staircase n).rowLen (n - (k.val + 1))),
          M.val x' (n - (k.val + 1)) =
        ∑ x' ∈ Finset.range (n - (n - (k.val + 1))), M.val x' (n - (k.val + 1)) := by
      rw [YoungDiagram.rowLen_staircase_eq]
    have hbound := hrow (n - (k.val + 1))
    have hcast1 : castBoundaryIdx n ⟨2 * k.val + 1, by omega⟩ = i.castSucc := Fin.ext rfl
    have hcast2 : castBoundaryIdx n ⟨2 * k.val + 2, by omega⟩ = i.succ := Fin.ext rfl
    rw [hcast1, hcast2]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbound with h0 | h1
    · have heq := (YoungDiagram.ferrersGrowthBoundary_succ_eq_castSucc_of_down_iff
        hM.le_one hi).mpr (by rw [hcorner, hsum_eq]; exact h0)
      rw [heq]
      exact YoungDiagram.isAddAtMostOne_refl _
    · have hsingle := (YoungDiagram.isSingleSquareAdd_ferrersGrowthBoundary_of_down_iff
        hM.le_one hi).mpr (by rw [hcorner, hsum_eq]; exact h1)
      exact YoungDiagram.isAddAtMostOne_iff_eq_or_isSingleSquareAdd.mpr (Or.inr hsingle)

private lemma vacillating_to_ferrersGrowthSeq (n : ℕ) (V : YoungDiagram.VacillatingSeq n) :
    YoungDiagram.IsFerrersGrowthSeq (YoungDiagram.ferrersWord (YoungDiagram.staircase n))
      (fun i ↦ V.val (uncastBoundaryIdx n i)) := by
  refine YoungDiagram.isFerrersGrowthSeq_iff.mpr ⟨?_, ?_, fun i ↦ ?_⟩
  · have h0 : uncastBoundaryIdx n 0 = 0 := Fin.ext rfl
    rw [h0]
    exact V.property.1
  · have hl : uncastBoundaryIdx n
        (Fin.last (YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length) =
        Fin.last (2 * n) := by
      ext
      simp only [uncastBoundaryIdx, Fin.val_cast, Fin.val_last,
        YoungDiagram.length_ferrersWord_staircase]
    rw [hl]
    exact V.property.2.1
  · have hi_lt : i.val < 2 * n := i.isLt.trans_eq (YoungDiagram.length_ferrersWord_staircase n)
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' i.val
    · have hkn : k < n := by omega
      have hstep : (YoungDiagram.ferrersWord (YoungDiagram.staircase n))[i] = .right := by
        change (YoungDiagram.ferrersWord (YoungDiagram.staircase n))[i.val] = .right
        convert YoungDiagram.ferrersWord_staircase_even n k hkn using 2
      have hvac := (V.property.2.2 ⟨k, hkn⟩).1.interlacedBy
      have h0 : uncastBoundaryIdx n i.castSucc = ⟨2 * k, by omega⟩ := Fin.ext hk
      have h1 : uncastBoundaryIdx n i.succ = ⟨2 * k + 1, by omega⟩ := by
        ext; change i.val + 1 = 2 * k + 1; omega
      rw [hstep, h0, h1]
      exact hvac
    · have hkn : k < n := by omega
      have hstep : (YoungDiagram.ferrersWord (YoungDiagram.staircase n))[i] = .down := by
        change (YoungDiagram.ferrersWord (YoungDiagram.staircase n))[i.val] = .down
        convert YoungDiagram.ferrersWord_staircase_odd n k hkn using 2
      have hvac := (V.property.2.2 ⟨k, hkn⟩).2.isVerticalStrip
      have h0 : uncastBoundaryIdx n i.castSucc = ⟨2 * k + 1, by omega⟩ := Fin.ext hk
      have h1 : uncastBoundaryIdx n i.succ = ⟨2 * k + 2, by omega⟩ := by
        ext; change i.val + 1 = 2 * k + 2; omega
      rw [hstep, h0, h1]
      exact hvac

private lemma vacillating_inverse_isStaircaseMatrix (n : ℕ) (V : YoungDiagram.VacillatingSeq n) :
    let F := YoungDiagram.staircase n
    let lam : {l : Fin ((YoungDiagram.ferrersWord F).length + 1) → YoungDiagram //
        YoungDiagram.IsFerrersGrowthSeq (YoungDiagram.ferrersWord F) l} :=
      ⟨fun i ↦ V.val (uncastBoundaryIdx n i), vacillating_to_ferrersGrowthSeq n V⟩
    IsStaircaseZeroOneArcMatrix n ((YoungDiagram.ferrersGrowthEquiv F).symm lam).val := by
  intro F lam
  let M_sub := (YoungDiagram.ferrersGrowthEquiv F).symm lam
  have hM : F.IsFerrersFilling M_sub.val := M_sub.property
  have hbound : YoungDiagram.ferrersGrowthBoundary F M_sub.val = lam.val :=
    YoungDiagram.ferrersGrowthBoundary_symm_ferrersGrowthEquiv F lam
  refine ⟨hM, fun x ↦ ?_, fun y ↦ ?_⟩
  · by_cases hx : x < n
    · let i : Fin (YoungDiagram.ferrersWord F).length :=
        ⟨2 * x, by rw [YoungDiagram.length_ferrersWord_staircase]; omega⟩
      have hstep : (YoungDiagram.ferrersWord F)[i] = .right :=
        YoungDiagram.ferrersWord_staircase_even n x hx
      have hvac : YoungDiagram.IsAddAtMostOne
          (YoungDiagram.ferrersGrowthBoundary F M_sub.val i.castSucc)
          (YoungDiagram.ferrersGrowthBoundary F M_sub.val i.succ) := by
        rw [hbound]
        have h0 : uncastBoundaryIdx n i.castSucc = ⟨2 * x, by omega⟩ := Fin.ext rfl
        have h1 : uncastBoundaryIdx n i.succ = ⟨2 * x + 1, by omega⟩ := Fin.ext rfl
        dsimp only [lam]
        rw [h0, h1]
        exact (V.property.2.2 ⟨x, hx⟩).1
      rcases YoungDiagram.isAddAtMostOne_iff_eq_or_isSingleSquareAdd.mp hvac with heq | hs
      · have hs0 := (YoungDiagram.ferrersGrowthBoundary_succ_eq_castSucc_of_right_iff
          hM.le_one hstep).mp heq
        dsimp only [i, F, M_sub] at hs0
        rw [YoungDiagram.ferrersBoundaryCorners_staircase_even n x hx.le] at hs0
        dsimp only at hs0
        rw [YoungDiagram.colLen_staircase_eq] at hs0
        dsimp only [F, M_sub]
        omega
      · have hs1 := (YoungDiagram.isSingleSquareAdd_ferrersGrowthBoundary_of_right_iff
          hM.le_one hstep).mp hs
        dsimp only [i, F, M_sub] at hs1
        rw [YoungDiagram.ferrersBoundaryCorners_staircase_even n x hx.le] at hs1
        dsimp only at hs1
        rw [YoungDiagram.colLen_staircase_eq] at hs1
        dsimp only [F, M_sub]
        omega
    · have hnx : n - x = 0 := by omega
      simp [hnx]
  · by_cases hy : y < n
    · let k := n - (y + 1)
      have hkn : k < n := by omega
      let i : Fin (YoungDiagram.ferrersWord F).length :=
        ⟨2 * k + 1, by rw [YoungDiagram.length_ferrersWord_staircase]; omega⟩
      have hstep : (YoungDiagram.ferrersWord F)[i] = .down :=
        YoungDiagram.ferrersWord_staircase_odd n k hkn
      have hvac : YoungDiagram.IsAddAtMostOne
          (YoungDiagram.ferrersGrowthBoundary F M_sub.val i.succ)
          (YoungDiagram.ferrersGrowthBoundary F M_sub.val i.castSucc) := by
        rw [hbound]
        have h0 : uncastBoundaryIdx n i.castSucc = ⟨2 * k + 1, by omega⟩ := Fin.ext rfl
        have h1 : uncastBoundaryIdx n i.succ = ⟨2 * k + 2, by omega⟩ := Fin.ext rfl
        dsimp only [lam]
        rw [h0, h1]
        exact (V.property.2.2 ⟨k, hkn⟩).2
      rcases YoungDiagram.isAddAtMostOne_iff_eq_or_isSingleSquareAdd.mp hvac with heq | hs
      · have hs0 := (YoungDiagram.ferrersGrowthBoundary_succ_eq_castSucc_of_down_iff
          hM.le_one hstep).mp heq.symm
        dsimp only [i, F, M_sub] at hs0
        rw [YoungDiagram.ferrersBoundaryCorners_staircase_odd n k hkn] at hs0
        dsimp only at hs0
        have hsub : n - k - 1 = y := by omega
        rw [hsub, YoungDiagram.rowLen_staircase_eq] at hs0
        dsimp only [F, M_sub]
        omega
      · have hs1 := (YoungDiagram.isSingleSquareAdd_ferrersGrowthBoundary_of_down_iff
          hM.le_one hstep).mp hs
        dsimp only [i, F, M_sub] at hs1
        rw [YoungDiagram.ferrersBoundaryCorners_staircase_odd n k hkn] at hs1
        dsimp only at hs1
        have hsub : n - k - 1 = y := by omega
        rw [hsub, YoungDiagram.rowLen_staircase_eq] at hs1
        dsimp only [F, M_sub]
        omega
    · have hny : n - y = 0 := by omega
      simp [hny]

private noncomputable def staircaseMatrixVacillatingEquiv (n : ℕ) :
    {M : ℕ → ℕ → ℕ // IsStaircaseZeroOneArcMatrix n M} ≃ YoungDiagram.VacillatingSeq n where
  toFun M :=
    ⟨fun t ↦ YoungDiagram.ferrersGrowthBoundary (YoungDiagram.staircase n) M.val
        (castBoundaryIdx n t),
      matrix_to_vacillating_spec n M⟩
  invFun V :=
    let lam : {l : Fin ((YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length + 1) →
        YoungDiagram //
        YoungDiagram.IsFerrersGrowthSeq (YoungDiagram.ferrersWord (YoungDiagram.staircase n)) l} :=
      ⟨fun i ↦ V.val (uncastBoundaryIdx n i), vacillating_to_ferrersGrowthSeq n V⟩
    ⟨((YoungDiagram.ferrersGrowthEquiv (YoungDiagram.staircase n)).symm lam).val,
      vacillating_inverse_isStaircaseMatrix n V⟩
  left_inv M := by
    apply Subtype.ext
    let F := YoungDiagram.staircase n
    let M_sub : {m : ℕ → ℕ → ℕ // F.IsFerrersFilling m} := ⟨M.val, M.property.1⟩
    let lam : {l : Fin ((YoungDiagram.ferrersWord F).length + 1) → YoungDiagram //
        YoungDiagram.IsFerrersGrowthSeq (YoungDiagram.ferrersWord F) l} :=
      ⟨fun i ↦ YoungDiagram.ferrersGrowthBoundary F M.val (castBoundaryIdx n
          (uncastBoundaryIdx n i)),
        vacillating_to_ferrersGrowthSeq n
          ⟨fun t ↦ YoungDiagram.ferrersGrowthBoundary F M.val (castBoundaryIdx n t),
            matrix_to_vacillating_spec n M⟩⟩
    have hlam_eq : YoungDiagram.ferrersGrowthEquiv F M_sub = lam := by
      apply Subtype.ext
      funext i
      dsimp only [lam]
      rw [YoungDiagram.ferrersGrowthEquiv_apply_coe, castBoundaryIdx_uncastBoundaryIdx]
    have hinv := (YoungDiagram.ferrersGrowthEquiv F).left_inv M_sub
    change ((YoungDiagram.ferrersGrowthEquiv F).symm lam).val = M.val
    rw [← hlam_eq]
    exact congrArg Subtype.val hinv
  right_inv V := by
    apply Subtype.ext
    funext t
    let F := YoungDiagram.staircase n
    let lam : {l : Fin ((YoungDiagram.ferrersWord F).length + 1) → YoungDiagram //
        YoungDiagram.IsFerrersGrowthSeq (YoungDiagram.ferrersWord F) l} :=
      ⟨fun i ↦ V.val (uncastBoundaryIdx n i), vacillating_to_ferrersGrowthSeq n V⟩
    have hbound := YoungDiagram.ferrersGrowthBoundary_symm_ferrersGrowthEquiv F lam
    have hval := congrFun hbound (castBoundaryIdx n t)
    dsimp only [lam] at hval
    rwa [uncastBoundaryIdx_castBoundaryIdx] at hval

end StaircaseFillingBridge

section VacillatingBijection

/-- The Chen–Deng–Du–Stanley–Yan (2007) bijection between set partitions of `Fin (n + 1)` and
vacillating sequences of Young diagrams of length `2 * n`. -/
noncomputable def equivVacillating (n : ℕ) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) ≃ YoungDiagram.VacillatingSeq n :=
  (equivArcSet Finset.univ).trans
    ((arcSetMatrixEquiv n).trans (staircaseMatrixVacillatingEquiv n))

private lemma equivVacillating_apply_coe (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) (t : Fin (2 * n + 1)) :
    (equivVacillating n P).val t =
      YoungDiagram.ferrersGrowthBoundary (YoungDiagram.staircase n) (arcSetToFilling n P.arcs)
        (castBoundaryIdx n t) := by
  dsimp [equivVacillating, staircaseMatrixVacillatingEquiv, arcSetMatrixEquiv]
  rw [equivArcSet_apply]

/-- `equivVacillating` maps the discrete partition `⊥` of `Fin (n + 1)` to the constant empty
vacillating sequence. -/
@[simp]
theorem equivVacillating_bot (n : ℕ) :
    equivVacillating n (⊥ : Finpartition (Finset.univ : Finset (Fin (n + 1)))) =
      YoungDiagram.emptyVacillatingSeq n := by
  apply Subtype.ext
  funext t
  rw [equivVacillating_apply_coe, YoungDiagram.emptyVacillatingSeq_apply_coe]
  let M := arcSetToFilling n (⊥ : Finpartition (Finset.univ : Finset (Fin (n + 1)))).arcs
  have hM0 : ∀ x y, M x y = 0 := fun x y ↦ by
    rw [arcSetToFilling_eq_zero_iff]
    rintro ⟨hxy, ha⟩
    have hmem := ha hxy
    rw [arcs_bot] at hmem
    exact Finset.notMem_empty _ hmem
  have hM_le : ∀ x y, M x y ≤ 1 := fun x y ↦ by rw [hM0]; omega
  suffices h : ∀ k : ℕ, ∀ hk : k ≤ (YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length,
      YoungDiagram.ferrersGrowthBoundary (YoungDiagram.staircase n) M ⟨k, by omega⟩ = ⊥ by
    exact h (castBoundaryIdx n t).val (Nat.le_of_lt_succ (castBoundaryIdx n t).isLt)
  intro k
  induction k with
  | zero =>
    intro hk
    exact YoungDiagram.ferrersGrowthBoundary_zero (YoungDiagram.staircase n) M
  | succ k ih =>
    intro hk
    have hk_lt : k < (YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length := by omega
    let i : Fin (YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length := ⟨k, hk_lt⟩
    have ih_k := ih (Nat.le_of_lt hk_lt)
    have hsucc : (⟨k + 1, by omega⟩ :
        Fin ((YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length + 1)) = i.succ := rfl
    have hcast : (⟨k, by omega⟩ :
        Fin ((YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length + 1)) = i.castSucc := rfl
    rw [hsucc]
    cases hstep : (YoungDiagram.ferrersWord (YoungDiagram.staircase n))[i]
    · have heq := (YoungDiagram.ferrersGrowthBoundary_succ_eq_castSucc_of_down_iff
        hM_le hstep).mpr (by simp [hM0])
      rw [heq, ← hcast, ih_k]
    · have heq := (YoungDiagram.ferrersGrowthBoundary_succ_eq_castSucc_of_right_iff
        hM_le hstep).mpr (by simp [hM0])
      rw [heq, ← hcast, ih_k]

/-- On `Fin 2`, `equivVacillating` sends the indiscrete top partition `⊤` to a nontrivial
vacillating sequence. -/
theorem equivVacillating_one_top_ne_empty :
    equivVacillating 1 (⊤ : Finpartition (Finset.univ : Finset (Fin 2))) ≠
      YoungDiagram.emptyVacillatingSeq 1 := by
  intro heq
  have h1 := congrArg (fun V : YoungDiagram.VacillatingSeq 1 ↦ (V.val 1).card) heq
  rw [equivVacillating_apply_coe, YoungDiagram.emptyVacillatingSeq_apply_coe] at h1
  let M := arcSetToFilling 1 (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).arcs
  have hM_le : ∀ x y, M x y ≤ 1 := arcSetToFilling_le_one 1 _
  have harc : (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).IsArc 0 1 := by
    refine (isArc_iff _ _ _).mpr ⟨Fin.zero_lt_one,
      sameBlock_top (Finset.mem_univ _) (Finset.mem_univ _), fun z _ h0z hz1 _ ↦ by omega⟩
  have hM00 : M 0 0 = 1 := by
    refine arcSetToFilling_eq_one_iff.mpr ⟨by omega, ?_⟩
    exact mem_arcs.mpr harc
  let i : Fin (YoungDiagram.ferrersWord (YoungDiagram.staircase 1)).length :=
    ⟨0, by rw [YoungDiagram.length_ferrersWord_staircase]; omega⟩
  have hstep : (YoungDiagram.ferrersWord (YoungDiagram.staircase 1))[i] = .right :=
    YoungDiagram.ferrersWord_staircase_even 1 0 Nat.zero_lt_one
  have hc := YoungDiagram.card_ferrersGrowthBoundary_succ_of_right hM_le hstep
  have hcorner : ((YoungDiagram.ferrersBoundaryCorners (YoungDiagram.staircase 1))[i.val]'(
      Nat.lt_succ_of_lt i.isLt |>.trans_eq
        (by rw [YoungDiagram.length_ferrersBoundaryCorners,
          YoungDiagram.length_ferrersWord]))).1 = 0 := by
    dsimp only [i]
    rw [YoungDiagram.ferrersBoundaryCorners_staircase_even 1 0 (Nat.zero_le 1)]
  dsimp only at hc
  rw [hcorner, YoungDiagram.colLen_staircase_eq, Nat.sub_zero, Finset.range_one,
    Finset.sum_singleton, hM00] at hc
  have hi0 : i.castSucc = 0 := Fin.ext rfl
  have hi1 : i.succ = castBoundaryIdx 1 1 := Fin.ext rfl
  rw [hi0, YoungDiagram.ferrersGrowthBoundary_zero, hi1] at hc
  change (YoungDiagram.ferrersGrowthBoundary (YoungDiagram.staircase 1) M
    (castBoundaryIdx 1 1)).card = (⊥ : YoungDiagram).card at h1
  have hbot : (⊥ : YoungDiagram).card = 0 := rfl
  rw [hc, hbot] at h1
  omega

end VacillatingBijection

section CrossingNestingCharacterization

private lemma fin_strictMono_of_lt_succ {k : ℕ} {α : Type*} [Preorder α] {f : Fin k → α}
    (h : ∀ r (hr : r + 1 < k), f ⟨r, by omega⟩ < f ⟨r + 1, hr⟩) : StrictMono f := by
  intro a b hab
  obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + (d + 1) := ⟨b.val - a.val - 1, by omega⟩
  induction d generalizing a b with
  | zero =>
    have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
    have ha : a = ⟨a.val, a.isLt⟩ := rfl
    rw [ha, hb]
    exact h a.val (by omega)
  | succ d ih =>
    let m : Fin k := ⟨a.val + (d + 1), by omega⟩
    have hm_lt : a < m := by change a.val < a.val + (d + 1); omega
    have hmb : m.val + 1 < k := by change a.val + (d + 1) + 1 < k; omega
    have hb : b = ⟨m.val + 1, hmb⟩ := Fin.ext (by change b.val = a.val + (d + 1) + 1; omega)
    exact (ih hm_lt rfl).trans (hb ▸ h m.val hmb)

private lemma fin_strictAnti_of_succ_lt {k : ℕ} {α : Type*} [Preorder α] {f : Fin k → α}
    (h : ∀ r (hr : r + 1 < k), f ⟨r + 1, hr⟩ < f ⟨r, by omega⟩) : StrictAnti f := by
  intro a b hab
  obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + (d + 1) := ⟨b.val - a.val - 1, by omega⟩
  induction d generalizing a b with
  | zero =>
    have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
    have ha : a = ⟨a.val, a.isLt⟩ := rfl
    rw [ha, hb]
    exact h a.val (by omega)
  | succ d ih =>
    let m : Fin k := ⟨a.val + (d + 1), by omega⟩
    have hm_lt : a < m := by change a.val < a.val + (d + 1); omega
    have hmb : m.val + 1 < k := by change a.val + (d + 1) + 1 < k; omega
    have hb : b = ⟨m.val + 1, hmb⟩ := Fin.ext (by change b.val = a.val + (d + 1) + 1; omega)
    exact (hb ▸ h m.val hmb).trans (ih hm_lt rfl)

/-- A set partition `P` of `Fin (n + 1)` has a `k`-nesting if and only if some Young diagram in its
vacillating sequence `equivVacillating n P` has first-row length at least `k`. -/
theorem hasKNesting_iff_exists_le_rowLen_equivVacillating {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) (k : ℕ) :
    P.HasKNesting k ↔
      ∃ t : Fin (2 * n + 1), k ≤ ((equivVacillating n P).val t).rowLen 0 := by
  let M := arcSetToFilling n P.arcs
  have hM : IsStaircaseZeroOneArcMatrix n M :=
    arcSetToFilling_isStaircaseMatrix n ⟨P.arcs, isArcSet_arcs P⟩
  have hchain := YoungDiagram.exists_isFerrersNEChain_length_iff hM.1 k
  have hiff : P.HasKNesting k ↔ ∃ c, YoungDiagram.IsFerrersNEChain (YoungDiagram.staircase n) M c ∧
      c.length = k := by
    constructor
    · intro hnest
      obtain ⟨f, g, hf, hg, harc⟩ := (P.hasKNesting_iff k).mp hnest
      refine ⟨List.ofFn fun r : Fin k ↦ ((f r).val, n - (g r).val), ?_, by simp⟩
      refine YoungDiagram.isFerrersNEChain_iff.mpr ⟨fun p hp ↦ ?_, ?_⟩
      · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hp
        have hlt := (harc r).lt
        have hgj : (g r).val ≤ n := Nat.lt_succ_iff.mp (g r).isLt
        have hmemA : (f r, g r) ∈ P.arcs := mem_arcs.mpr (harc r)
        have hm1 : M (f r).val (n - (g r).val) = 1 := by
          refine arcSetToFilling_eq_one_iff.mpr ⟨by omega, ?_⟩
          have h_eq : (⟨(f r).val, by omega⟩, ⟨n - (n - (g r).val), by omega⟩) = (f r, g r) := by
            exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))
          rwa [h_eq]
        exact ⟨YoungDiagram.mem_staircase.mpr (by omega), hm1⟩
      · refine List.isChain_iff_getElem.mpr fun r hr ↦ ?_
        have hr0 : r < k := by simp only [List.length_ofFn] at hr; omega
        have hr1 : r + 1 < k := by simp only [List.length_ofFn] at hr; omega
        simp only [List.getElem_ofFn]
        have hf_lt : (f ⟨r, hr0⟩).val < (f ⟨r + 1, hr1⟩).val := hf (by simp)
        have hg_lt : (g ⟨r + 1, hr1⟩).val < (g ⟨r, hr0⟩).val := hg (by simp)
        have hgj : (g ⟨r, hr0⟩).val ≤ n := Nat.lt_succ_iff.mp (g ⟨r, hr0⟩).isLt
        exact ⟨hf_lt.le, by omega⟩
    · rintro ⟨c, hc, hlen⟩
      rw [YoungDiagram.isFerrersNEChain_iff] at hc
      have hget_lt : ∀ r (hr : r + 1 < c.length),
          c[r].1 < c[r + 1].1 ∧ c[r].2 < c[r + 1].2 := by
        intro r hr
        have hrel := List.isChain_iff_getElem.mp hc.2 r hr
        have hm0 := hc.1 c[r] (List.getElem_mem _)
        have hm1 := hc.1 c[r + 1] (List.getElem_mem _)
        have hstair0 := YoungDiagram.mem_staircase.mp hm0.1
        have hstair1 := YoungDiagram.mem_staircase.mp hm1.1
        have hne : c[r].1 ≠ c[r + 1].1 := by
          intro heq
          have hm1' : M c[r].1 c[r + 1].2 = 1 := by rw [heq]; exact hm1.2
          have heq_y := eq_of_sum_range_le_one (hM.2.1 c[r].1) (i₁ := c[r].2)
            (i₂ := c[r + 1].2) (by omega) (by omega) hm0.2 hm1'
          omega
        exact ⟨by omega, hrel.2⟩
      have hmem_fst : ∀ r (hr : r < k), (c[r]'(hr.trans_eq hlen.symm)).1 < n + 1 := by
        intro r hr
        have hm := YoungDiagram.mem_staircase.mp
          (hc.1 (c[r]'(hr.trans_eq hlen.symm)) (List.getElem_mem _)).1
        omega
      have hmem_snd : ∀ r (hr : r < k), n - (c[r]'(hr.trans_eq hlen.symm)).2 < n + 1 := by
        intro r hr
        omega
      have hf_mono : StrictMono fun r : Fin k ↦
          (⟨(c[r.val]'(r.isLt.trans_eq hlen.symm)).1, hmem_fst r.val r.isLt⟩ : Fin (n + 1)) :=
        fin_strictMono_of_lt_succ fun r hr ↦ (hget_lt r (by omega)).1
      have hg_anti : StrictAnti fun r : Fin k ↦
          (⟨n - (c[r.val]'(r.isLt.trans_eq hlen.symm)).2, hmem_snd r.val r.isLt⟩ : Fin (n +
              1)) := by
        refine fin_strictAnti_of_succ_lt fun r hr ↦ ?_
        have hlt := (hget_lt r (by omega)).2
        have hm := YoungDiagram.mem_staircase.mp
          (hc.1 (c[r]'(by omega)) (List.getElem_mem _)).1
        change n - c[r + 1].2 < n - c[r].2
        omega
      refine (P.hasKNesting_iff k).mpr ⟨_, _, hf_mono, hg_anti, fun r ↦ ?_⟩
      have hm := hc.1 (c[r.val]'(r.isLt.trans_eq hlen.symm)) (List.getElem_mem _)
      obtain ⟨hxy, ha⟩ := arcSetToFilling_eq_one_iff.mp hm.2
      exact mem_arcs.mp ha
  rw [hiff, hchain]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨uncastBoundaryIdx n i, ?_⟩
    rw [equivVacillating_apply_coe, castBoundaryIdx_uncastBoundaryIdx]
    exact hi
  · rintro ⟨t, ht⟩
    rw [equivVacillating_apply_coe] at ht
    exact ⟨castBoundaryIdx n t, ht⟩

/-- A set partition `P` of `Fin (n + 1)` has a `k`-crossing if and only if some Young diagram in its
vacillating sequence `equivVacillating n P` has first-column height at least `k`. -/
theorem hasKCrossing_iff_exists_le_colLen_equivVacillating {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) (k : ℕ) :
    P.HasKCrossing k ↔
      ∃ t : Fin (2 * n + 1), k ≤ ((equivVacillating n P).val t).colLen 0 := by
  let M := arcSetToFilling n P.arcs
  have hM : IsStaircaseZeroOneArcMatrix n M :=
    arcSetToFilling_isStaircaseMatrix n ⟨P.arcs, isArcSet_arcs P⟩
  have hchain := YoungDiagram.exists_isFerrersSEChain_box_length_iff hM.1 k
  have hiff : P.HasKCrossing k ↔
      ∃ c, YoungDiagram.IsFerrersSEChain (YoungDiagram.staircase n) M c ∧
        (∀ p ∈ c, ∀ q ∈ c, (p.2, q.1) ∈ YoungDiagram.staircase n) ∧ c.length = k := by
    constructor
    · intro hcross
      obtain ⟨f, g, hf, hg, harc, hlt⟩ := (P.hasKCrossing_iff k).mp hcross
      refine ⟨List.ofFn fun r : Fin k ↦ ((f r).val, n - (g r).val), ?_, fun p hp q hq ↦ ?_, by simp⟩
      · refine YoungDiagram.isFerrersSEChain_iff.mpr ⟨fun p hp ↦ ?_, ?_⟩
        · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hp
          have harc_lt := (harc r).lt
          have hgj : (g r).val ≤ n := Nat.lt_succ_iff.mp (g r).isLt
          have hmemA : (f r, g r) ∈ P.arcs := mem_arcs.mpr (harc r)
          have hm1 : M (f r).val (n - (g r).val) = 1 := by
            refine arcSetToFilling_eq_one_iff.mpr ⟨by omega, ?_⟩
            have h_eq : (⟨(f r).val, by omega⟩, ⟨n - (n - (g r).val), by omega⟩) = (f r, g r) := by
              exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))
            rwa [h_eq]
          exact ⟨YoungDiagram.mem_staircase.mpr (by omega), hm1⟩
        · refine List.isChain_iff_getElem.mpr fun r hr ↦ ?_
          have hr0 : r < k := by simp only [List.length_ofFn] at hr; omega
          have hr1 : r + 1 < k := by simp only [List.length_ofFn] at hr; omega
          simp only [List.getElem_ofFn]
          have hf_lt : (f ⟨r, hr0⟩).val < (f ⟨r + 1, hr1⟩).val := hf (by simp)
          have hg_lt : (g ⟨r, hr0⟩).val < (g ⟨r + 1, hr1⟩).val := hg (by simp)
          exact ⟨hf_lt, by omega⟩
      · obtain ⟨r₁, rfl⟩ := List.mem_ofFn.mp hp
        obtain ⟨r₂, rfl⟩ := List.mem_ofFn.mp hq
        have hfg : (f r₂).val < (g r₁).val := hlt r₂ r₁
        have hgj : (g r₁).val ≤ n := Nat.lt_succ_iff.mp (g r₁).isLt
        exact YoungDiagram.mem_staircase.mpr (by dsimp only; omega)
    · rintro ⟨c, hc, hbox, hlen⟩
      rw [YoungDiagram.isFerrersSEChain_iff] at hc
      have hget_lt : ∀ r (hr : r + 1 < c.length),
          c[r].1 < c[r + 1].1 ∧ c[r + 1].2 < c[r].2 := by
        intro r hr
        have hrel := List.isChain_iff_getElem.mp hc.2 r hr
        have hm0 := hc.1 c[r] (List.getElem_mem _)
        have hm1 := hc.1 c[r + 1] (List.getElem_mem _)
        have hstair0 := YoungDiagram.mem_staircase.mp hm0.1
        have hstair1 := YoungDiagram.mem_staircase.mp hm1.1
        have hne : c[r + 1].2 ≠ c[r].2 := by
          intro heq
          have hm1' : M c[r + 1].1 c[r].2 = 1 := by rw [← heq]; exact hm1.2
          have heq_x := eq_of_sum_range_le_one (hM.2.2 c[r].2) (i₁ := c[r].1)
            (i₂ := c[r + 1].1) (by omega) (by omega) hm0.2 hm1'
          omega
        exact ⟨hrel.1, by omega⟩
      have hmem_fst : ∀ r (hr : r < k), (c[r]'(hr.trans_eq hlen.symm)).1 < n + 1 := by
        intro r hr
        have hm := YoungDiagram.mem_staircase.mp
          (hc.1 (c[r]'(hr.trans_eq hlen.symm)) (List.getElem_mem _)).1
        omega
      have hmem_snd : ∀ r (hr : r < k), n - (c[r]'(hr.trans_eq hlen.symm)).2 < n + 1 := by
        intro r hr
        omega
      have hf_mono : StrictMono fun r : Fin k ↦
          (⟨(c[r.val]'(r.isLt.trans_eq hlen.symm)).1, hmem_fst r.val r.isLt⟩ : Fin (n + 1)) :=
        fin_strictMono_of_lt_succ fun r hr ↦ (hget_lt r (by omega)).1
      have hg_mono : StrictMono fun r : Fin k ↦
          (⟨n - (c[r.val]'(r.isLt.trans_eq hlen.symm)).2, hmem_snd r.val r.isLt⟩ : Fin (n +
              1)) := by
        refine fin_strictMono_of_lt_succ fun r hr ↦ ?_
        have hlt := (hget_lt r (by omega)).2
        have hm := YoungDiagram.mem_staircase.mp
          (hc.1 (c[r]'(by omega)) (List.getElem_mem _)).1
        change n - c[r].2 < n - c[r + 1].2
        omega
      refine (P.hasKCrossing_iff k).mpr ⟨_, _, hf_mono, hg_mono, fun r ↦ ?_, fun r₁ r₂ ↦ ?_⟩
      · have hm := hc.1 (c[r.val]'(r.isLt.trans_eq hlen.symm)) (List.getElem_mem _)
        obtain ⟨hxy, ha⟩ := arcSetToFilling_eq_one_iff.mp hm.2
        exact mem_arcs.mp ha
      · have hstair := YoungDiagram.mem_staircase.mp
          (hbox (c[r₂.val]'(r₂.isLt.trans_eq hlen.symm)) (List.getElem_mem _)
            (c[r₁.val]'(r₁.isLt.trans_eq hlen.symm)) (List.getElem_mem _))
        change c[r₁.val].1 < n - c[r₂.val].2
        omega
  rw [hiff, hchain]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨uncastBoundaryIdx n i, ?_⟩
    rw [equivVacillating_apply_coe, castBoundaryIdx_uncastBoundaryIdx]
    exact hi
  · rintro ⟨t, ht⟩
    rw [equivVacillating_apply_coe] at ht
    exact ⟨castBoundaryIdx n t, ht⟩

/-- A set partition `P` of `Fin (n + 1)` is `k`-nonnesting if and only if every Young diagram in
`equivVacillating n P` has first-row length strictly less than `k`. -/
theorem isKNonnesting_iff_forall_rowLen_lt_equivVacillating {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) (k : ℕ) :
    P.IsKNonnesting k ↔
      ∀ t : Fin (2 * n + 1), ((equivVacillating n P).val t).rowLen 0 < k := by
  rw [isKNonnesting_iff, hasKNesting_iff_exists_le_rowLen_equivVacillating]
  push Not
  rfl

/-- A set partition `P` of `Fin (n + 1)` is `k`-noncrossing if and only if every Young diagram in
`equivVacillating n P` has first-column height strictly less than `k`. -/
theorem isKNoncrossing_iff_forall_colLen_lt_equivVacillating {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) (k : ℕ) :
    P.IsKNoncrossing k ↔
      ∀ t : Fin (2 * n + 1), ((equivVacillating n P).val t).colLen 0 < k := by
  rw [isKNoncrossing_iff, hasKCrossing_iff_exists_le_colLen_equivVacillating]
  push Not
  rfl

end CrossingNestingCharacterization

section CrossingNestingSymmetry

/-- Involution on set partitions of `Fin m` induced by conjugating vacillating-sequence
transposition across `equivVacillating` (and the identity for `m = 0`). -/
noncomputable def transposeArcDual :
    (m : ℕ) →
      Finpartition (Finset.univ : Finset (Fin m)) ≃
        Finpartition (Finset.univ : Finset (Fin m))
  | 0 => Equiv.refl _
  | n + 1 =>
    ((equivVacillating n).trans (YoungDiagram.transposeVacillating n)).trans
      (equivVacillating n).symm

/-- `Finpartition.transposeArcDual` is self-inverse. -/
@[simp]
theorem transposeArcDual_symm_eq (m : ℕ) :
    (transposeArcDual m).symm = transposeArcDual m := by
  cases m with
  | zero => rfl
  | succ n =>
    ext P
    dsimp [transposeArcDual]
    rw [YoungDiagram.transposeVacillating_symm_eq]

/-- `Finpartition.transposeArcDual` fixes the discrete partition `⊥`. -/
@[simp]
theorem transposeArcDual_bot (m : ℕ) :
    transposeArcDual m (⊥ : Finpartition (Finset.univ : Finset (Fin m))) = ⊥ := by
  cases m with
  | zero => rfl
  | succ n =>
    dsimp [transposeArcDual]
    rw [equivVacillating_bot]
    have hbot : (⊥ : YoungDiagram).transpose = ⊥ := by
      ext ⟨a, b⟩
      simp
    have htr : YoungDiagram.transposeVacillating n (YoungDiagram.emptyVacillatingSeq n) =
        YoungDiagram.emptyVacillatingSeq n := by
      apply Subtype.ext
      funext t
      rw [YoungDiagram.transposeVacillating_apply_coe,
        YoungDiagram.emptyVacillatingSeq_apply_coe, hbot]
    rw [htr]
    exact (equivVacillating n).symm_apply_eq.mpr (equivVacillating_bot n).symm

private lemma fin0_isKNoncrossing_iff_pos {P : Finpartition (Finset.univ : Finset (Fin 0))}
    {k : ℕ} : P.IsKNoncrossing k ↔ 0 < k := by
  rw [isKNoncrossing_iff]
  cases k with
  | zero =>
    exact ⟨fun h ↦ (h (hasKCrossing_zero P)).elim, fun h ↦ absurd h (Nat.lt_irrefl 0)⟩
  | succ k =>
    refine ⟨fun _ ↦ Nat.succ_pos k, ?_⟩
    intro _ h
    obtain ⟨f, -, -, -, -, -⟩ := (P.hasKCrossing_iff (k + 1)).mp h
    exact (f 0).elim0

private lemma fin0_isKNonnesting_iff_pos {P : Finpartition (Finset.univ : Finset (Fin 0))}
    {k : ℕ} : P.IsKNonnesting k ↔ 0 < k := by
  rw [isKNonnesting_iff]
  cases k with
  | zero =>
    exact ⟨fun h ↦ (h (hasKNesting_zero P)).elim, fun h ↦ absurd h (Nat.lt_irrefl 0)⟩
  | succ k =>
    refine ⟨fun _ ↦ Nat.succ_pos k, ?_⟩
    intro _ h
    obtain ⟨f, -, -, -, -⟩ := (P.hasKNesting_iff (k + 1)).mp h
    exact (f 0).elim0

/-- `transposeArcDual m` sends `k`-noncrossing partitions to `k`-nonnesting partitions (and vice
versa) for all `m, k : ℕ`. -/
theorem isKNoncrossing_transposeArcDual_iff {m : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin m))) (k : ℕ) :
    (transposeArcDual m P).IsKNoncrossing k ↔ P.IsKNonnesting k := by
  cases m with
  | zero =>
    rw [fin0_isKNoncrossing_iff_pos, fin0_isKNonnesting_iff_pos]
  | succ n =>
    rw [isKNoncrossing_iff_forall_colLen_lt_equivVacillating,
      isKNonnesting_iff_forall_rowLen_lt_equivVacillating]
    refine forall_congr' fun t ↦ ?_
    have heq : equivVacillating n (transposeArcDual (n + 1) P) =
        YoungDiagram.transposeVacillating n (equivVacillating n P) := by
      dsimp [transposeArcDual]
      simp
    rw [heq, YoungDiagram.transposeVacillating_apply_coe, YoungDiagram.colLen_transpose]

/-- `transposeArcDual m` sends `k`-nonnesting partitions to `k`-noncrossing partitions (and vice
versa) for all `m, k : ℕ`. -/
theorem isKNonnesting_transposeArcDual_iff {m : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin m))) (k : ℕ) :
    (transposeArcDual m P).IsKNonnesting k ↔ P.IsKNoncrossing k := by
  have h := isKNoncrossing_transposeArcDual_iff (transposeArcDual m P) k
  have hinv : transposeArcDual m (transposeArcDual m P) = P := by
    have ha := (transposeArcDual m).apply_symm_apply P
    rwa [transposeArcDual_symm_eq] at ha
  rw [hinv] at h
  exact h.symm

/-- Explicit Chen–Deng–Du–Stanley–Yan bijection between `k`-noncrossing and `k`-nonnesting set
partitions of `Fin m`. -/
noncomputable def isKNoncrossingEquivIsKNonnesting (m k : ℕ) :
    {P : Finpartition (Finset.univ : Finset (Fin m)) // P.IsKNoncrossing k} ≃
      {P : Finpartition (Finset.univ : Finset (Fin m)) // P.IsKNonnesting k} where
  toFun P := ⟨transposeArcDual m P.val, (isKNonnesting_transposeArcDual_iff P.val k).mpr P.property⟩
  invFun P := ⟨transposeArcDual m P.val,
      (isKNoncrossing_transposeArcDual_iff P.val k).mpr P.property⟩
  left_inv P := by
    apply Subtype.ext
    have ha := (transposeArcDual m).apply_symm_apply P.val
    rwa [transposeArcDual_symm_eq] at ha
  right_inv P := by
    apply Subtype.ext
    have ha := (transposeArcDual m).apply_symm_apply P.val
    rwa [transposeArcDual_symm_eq] at ha

/-- Underlying partition of `Finpartition.isKNoncrossingEquivIsKNonnesting`. -/
@[simp]
theorem isKNoncrossingEquivIsKNonnesting_apply_coe (m k : ℕ)
    (P : {P : Finpartition (Finset.univ : Finset (Fin m)) // P.IsKNoncrossing k}) :
    (isKNoncrossingEquivIsKNonnesting m k P :
      Finpartition (Finset.univ : Finset (Fin m))) = transposeArcDual m P.val := by
  rfl

/-- Underlying partition of `(Finpartition.isKNoncrossingEquivIsKNonnesting m k).symm`. -/
@[simp]
theorem isKNoncrossingEquivIsKNonnesting_symm_apply_coe (m k : ℕ)
    (P : {P : Finpartition (Finset.univ : Finset (Fin m)) // P.IsKNonnesting k}) :
    ((isKNoncrossingEquivIsKNonnesting m k).symm P :
      Finpartition (Finset.univ : Finset (Fin m))) = transposeArcDual m P.val := by
  rfl

/-- `k`-noncrossing and `k`-nonnesting set partitions of `Fin m` are equinumerous for all
`m, k : ℕ`. -/
theorem card_isKNoncrossing_eq_isKNonnesting (m k : ℕ) :
    Fintype.card {P : Finpartition (Finset.univ : Finset (Fin m)) // P.IsKNoncrossing k} =
      Fintype.card {P : Finpartition (Finset.univ : Finset (Fin m)) // P.IsKNonnesting k} :=
  Fintype.card_congr (isKNoncrossingEquivIsKNonnesting m k)

/-- Dualizing `Finpartition.rainbowFin6` yields a concrete `2`-nonnesting partition of `Fin 6` that
fails to be `3`-noncrossing. -/
theorem exists_isKNonnesting_two_and_not_isKNoncrossing_three :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 6)),
      P.IsKNonnesting 2 ∧ ¬ P.IsKNoncrossing 3 := by
  refine ⟨transposeArcDual 6 rainbowFin6, ?_, ?_⟩
  · exact (isKNonnesting_transposeArcDual_iff rainbowFin6 2).mpr isKNoncrossing_two_rainbowFin6
  · rw [isKNoncrossing_transposeArcDual_iff]
    exact not_isKNonnesting_three_rainbowFin6

end CrossingNestingSymmetry

end Finpartition
