module

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Defining Sets, Critical Sets, and Minimal Critical-Set Size for Latin Squares

Defining sets, critical sets, and minimal critical-set sizes for Latin squares: finiteness of
`LatinSquare α`, filled-cell counting and cell erasure, completion counts, characterizations of
defining and critical sets, minimal critical-set sizes (`scs`, `scsOrder`), isotopism invariance,
general lower bounds, and exact small-order evaluations (`n ≤ 3`).

## Main declarations

- `LatinSquare.instFinite`, `LatinSquare.filledCells`, `LatinSquare.filledCellCount`,
  `LatinSquare.eraseCell`, `IsPartialLatinSquare.eraseCell`, `PartialExtends.eraseCell`,
  `PartialExtends.isPartialLatinSquare`, `LatinSquare.isPartialLatinSquare_of_partialExtends`.
- `LatinSquare.completionCount`, `LatinSquare.completionCount_congr_equiv`,
  `LatinSquare.completionCount_eq_zero_iff`, `LatinSquare.completionCount_pos_iff`,
  `LatinSquare.completionCount_eq_one_iff`, `LatinSquare.one_lt_completionCount_iff`,
  `LatinSquare.completionCount_le_completionCount_eraseCell`.
- `LatinSquare.IsDefiningSet`, `LatinSquare.isDefiningSet_iff_partialExtends`,
  `LatinSquare.isDefiningSet_iff_completionCount_eq_one`, `LatinSquare.isDefiningSet_some`,
  `LatinSquare.IsCriticalSet`, `LatinSquare.isCriticalSet_iff_completionCount`,
  `LatinSquare.isCriticalSet_of_min_isDefiningSet`, `LatinSquare.exists_isCriticalSet`.
- `LatinSquare.scs`, `LatinSquare.scsOrder`,
  `LatinSquare.exists_isCriticalSet_filledCellCount_eq_scs`,
  `LatinSquare.scs_eq_sInf_isDefiningSet`, `LatinSquare.exists_latinSquare_scs_eq_scsOrder`,
  `LatinSquare.le_scsOrder_iff`, `LatinSquare.Isotopism.mapPartial`,
  `LatinSquare.Isotopism.completionCount_eq`, `LatinSquare.Isotopism.isDefiningSet_iff`,
  `LatinSquare.Isotopism.isCriticalSet_iff`, `LatinSquare.Isotopism.scs_eq`,
  `LatinSquare.Isotopic.scs_eq`.
- `LatinSquare.one_le_scs_of_nontrivial`, `LatinSquare.two_le_scs_of_three_le_card`,
  `LatinSquare.isCriticalSet_none_fin_one`, `LatinSquare.scsOrder_zero`, `LatinSquare.scsOrder_one`,
  `LatinSquare.not_isDefiningSet_none_fin_two`, `LatinSquare.isCriticalSet_single_fin_two`,
  `LatinSquare.scsOrder_two`, `LatinSquare.criticalWitnessFinThree`,
  `LatinSquare.isCriticalSet_criticalWitnessFinThree`, `LatinSquare.scs_add_fin_three`,
  `LatinSquare.scsOrder_three`.

## References

* Richard Bean, *A counting proof for the smallest critical set in a Latin square*,
  arXiv:2610.18199 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LatinSquare

/-! ### Finiteness of `LatinSquare` -/

/-- A Latin square type `LatinSquare α` over a finite carrier `α` is finite. -/
instance instFinite {α : Type*} [Finite α] : Finite (LatinSquare α) :=
  Finite.of_injective LatinSquare.toFun fun _ _ h ↦ ext fun i j ↦ congrFun (congrFun h i) j

/-! ### Filled cells and cell erasure -/

section FilledCells

/-- The finset of coordinates `(r, c) : α × β` at which `P : α → β → Option γ` is filled. -/
def filledCells {α β γ : Type*} [Fintype α] [Fintype β] (P : α → β → Option γ) :
    Finset (α × β) :=
  Finset.univ.filter fun p : α × β ↦ (P p.1 p.2).isSome

/-- Definitional unfolding of `LatinSquare.filledCells`. -/
lemma filledCells_def {α β γ : Type*} [Fintype α] [Fintype β] (P : α → β → Option γ) :
    filledCells P = Finset.univ.filter fun p : α × β ↦ (P p.1 p.2).isSome := rfl

/-- Membership in `filledCells P` holds iff `(P p.1 p.2).isSome`. -/
@[simp, grind =]
lemma mem_filledCells_iff {α β γ : Type*} [Fintype α] [Fintype β] {P : α → β → Option γ}
    {p : α × β} : p ∈ filledCells P ↔ (P p.1 p.2).isSome := by simp [filledCells_def]

/-- The number of filled cells of a partial array `P : α → β → Option γ`. -/
def filledCellCount {α β γ : Type*} [Fintype α] [Fintype β] (P : α → β → Option γ) : ℕ :=
  (filledCells P).card

/-- Definitional unfolding of `LatinSquare.filledCellCount`. -/
lemma filledCellCount_def {α β γ : Type*} [Fintype α] [Fintype β] (P : α → β → Option γ) :
    filledCellCount P = (filledCells P).card := rfl

/-- The empty partial array has `0` filled cells. -/
@[simp] theorem filledCellCount_none {α β γ : Type*} [Fintype α] [Fintype β] :
    filledCellCount (fun (_ : α) (_ : β) ↦ (none : Option γ)) = 0 := by
  simp [filledCellCount_def, filledCells_def]

/-- A completely filled table `fun r c ↦ some (L r c)` has `Fintype.card α * Fintype.card β`
filled cells. -/
@[simp] theorem filledCellCount_some {α β γ : Type*} [Fintype α] [Fintype β] (L : α → β → γ) :
    filledCellCount (fun r c ↦ some (L r c)) = Fintype.card α * Fintype.card β := by
  simp [filledCellCount_def, filledCells_def, Fintype.card_prod]

/-- Any single-cell partial array supported on `{(r₀, c₀)}` has `1` filled cell. -/
theorem filledCellCount_single {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (r₀ : α) (c₀ : β) (s₀ : γ) :
    filledCellCount (fun r c ↦ if r = r₀ ∧ c = c₀ then some s₀ else none) = 1 := by
  rw [filledCellCount_def]
  have hsing : filledCells (fun r c ↦ if r = r₀ ∧ c = c₀ then some s₀ else none) =
      {(r₀, c₀)} := by
    ext ⟨r, c⟩; simp only [mem_filledCells_iff, Finset.mem_singleton, Prod.mk.injEq]
    split_ifs with h <;> simp [h]
  rw [hsing, Finset.card_singleton]

/-- Any partial array `P` has at most `Fintype.card α * Fintype.card β` filled cells. -/
theorem filledCellCount_le_card_mul {α β γ : Type*} [Fintype α] [Fintype β]
    (P : α → β → Option γ) : filledCellCount P ≤ Fintype.card α * Fintype.card β := by
  simpa [filledCellCount_def, Fintype.card_prod] using Finset.card_le_univ (filledCells P)

/-- The filled-cell count of `P` equals the row-wise sum of filled cell counts. -/
theorem filledCellCount_eq_sum_row {α β γ : Type*} [Fintype α] [Fintype β]
    (P : α → β → Option γ) :
    filledCellCount P = ∑ r, (Finset.univ.filter fun c ↦ (P r c).isSome).card := by
  simp only [filledCellCount_def, filledCells_def, Finset.card_filter]
  exact Fintype.sum_prod_type _

end FilledCells

section EraseCell

/-- Erase entry `(r₀, c₀)` from a partial array `P`, leaving all other cells unchanged. -/
def eraseCell {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (P : α → β → Option γ) (r₀ : α) (c₀ : β) : α → β → Option γ :=
  fun r c ↦ if r = r₀ ∧ c = c₀ then none else P r c

/-- Definitional unfolding of `LatinSquare.eraseCell`. -/
lemma eraseCell_def {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (P : α → β → Option γ) (r₀ : α) (c₀ : β) :
    eraseCell P r₀ c₀ = fun r c ↦ if r = r₀ ∧ c = c₀ then none else P r c := rfl

/-- Evaluating `eraseCell P r₀ c₀` at `(r, c)`. -/
@[simp, grind =]
lemma eraseCell_apply {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (P : α → β → Option γ) (r₀ : α) (c₀ : β) (r : α) (c : β) :
    eraseCell P r₀ c₀ r c = if r = r₀ ∧ c = c₀ then none else P r c := rfl

/-- Evaluating `eraseCell P r₀ c₀` at `(r₀, c₀)` returns `none`. -/
theorem eraseCell_self {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (P : α → β → Option γ) (r₀ : α) (c₀ : β) : eraseCell P r₀ c₀ r₀ c₀ = none := by simp

/-- Evaluating `eraseCell P r₀ c₀` at any cell `(r, c) ≠ (r₀, c₀)` returns `P r c`. -/
theorem eraseCell_ne {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (P : α → β → Option γ) {r₀ r : α} {c₀ c : β} (h : (r, c) ≠ (r₀, c₀)) :
    eraseCell P r₀ c₀ r c = P r c :=
  ite_eq_right_iff.mpr fun hrc ↦ absurd (Prod.ext hrc.1 hrc.2) h

/-- Erasing a cell produces a partial array refined by `P`. -/
theorem partialRefines_eraseCell {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (P : α → β → Option γ) (r₀ : α) (c₀ : β) : PartialRefines (eraseCell P r₀ c₀) P := by
  intro r c s hs; simp only [eraseCell_apply] at hs; split_ifs at hs; exact hs

/-- Erasing a cell from a partial Latin square preserves `IsPartialLatinSquare`. -/
theorem _root_.IsPartialLatinSquare.eraseCell {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    {P : α → β → Option γ} (hP : IsPartialLatinSquare P) (r₀ : α) (c₀ : β) :
    IsPartialLatinSquare (eraseCell P r₀ c₀) := by
  rw [isPartialLatinSquare_iff] at hP ⊢
  refine ⟨fun r c₁ c₂ s h₁ h₂ ↦ ?_, fun c r₁ r₂ s h₁ h₂ ↦ ?_⟩ <;>
    simp only [eraseCell_apply] at h₁ h₂ <;> split_ifs at h₁ h₂
  exacts [hP.1 r c₁ c₂ s h₁ h₂, hP.2 c r₁ r₂ s h₁ h₂]

/-- Any total array extending `P` also extends `eraseCell P r₀ c₀`. -/
theorem _root_.PartialExtends.eraseCell {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    {P : α → β → Option γ} {L : α → β → γ} (hExt : PartialExtends P L) (r₀ : α) (c₀ : β) :
    PartialExtends (eraseCell P r₀ c₀) L :=
  (partialRefines_eraseCell P r₀ c₀).partialExtends hExt

/-- Erasing `(r₀, c₀)` from `P` erases `(r₀, c₀)` from `filledCells P`. -/
theorem filledCells_eraseCell {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (P : α → β → Option γ) (r₀ : α) (c₀ : β) :
    filledCells (eraseCell P r₀ c₀) = (filledCells P).erase (r₀, c₀) := by
  ext ⟨r, c⟩
  simp only [mem_filledCells_iff, eraseCell_apply, Finset.mem_erase, ne_eq, Prod.mk.injEq]
  split_ifs with h <;> simp [h]

/-- Erasing a filled cell decreases `filledCellCount P` by `1`. -/
theorem filledCellCount_eraseCell_of_isSome {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {P : α → β → Option γ} {r₀ : α} {c₀ : β}
    (h : (P r₀ c₀).isSome) : filledCellCount (eraseCell P r₀ c₀) = filledCellCount P - 1 := by
  rw [filledCellCount_def, filledCells_eraseCell,
    Finset.card_erase_of_mem (mem_filledCells_iff.mpr h), filledCellCount_def]

/-- If `(r₀, c₀)` is filled in `P`, `filledCellCount (eraseCell P r₀ c₀) + 1 = filledCellCount P`.
-/
theorem filledCellCount_eraseCell_add_one_of_isSome {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {P : α → β → Option γ} {r₀ : α} {c₀ : β}
    (h : (P r₀ c₀).isSome) : filledCellCount (eraseCell P r₀ c₀) + 1 = filledCellCount P := by
  rw [filledCellCount_def, filledCells_eraseCell,
    Finset.card_erase_add_one (mem_filledCells_iff.mpr h), filledCellCount_def]

/-- Erasing an empty cell leaves `filledCellCount P` unchanged. -/
theorem filledCellCount_eraseCell_eq_self_of_none {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {P : α → β → Option γ} {r₀ : α} {c₀ : β}
    (h : P r₀ c₀ = none) : filledCellCount (eraseCell P r₀ c₀) = filledCellCount P := by
  rw [filledCellCount_def, filledCells_eraseCell, Finset.erase_eq_of_notMem, filledCellCount_def]
  simp [h]

end EraseCell

/-! ### Extensible partial arrays and completion counts -/

section CompletionCount

/-- Any partial array `P` extending to a Latin rectangle `L` is a partial Latin square. -/
theorem _root_.PartialExtends.isPartialLatinSquare {α β γ : Type*} {P : α → β → Option γ}
    {L : α → β → γ} (hL : IsLatinRectangle L) (hExt : PartialExtends P L) :
    IsPartialLatinSquare P := by
  refine ⟨fun r c₁ c₂ s h₁ h₂ ↦ hL.row_injective r ?_, fun c r₁ r₂ s h₁ h₂ ↦ hL.col_injective c ?_⟩
  · exact (hExt r c₁ s h₁).trans (hExt r c₂ s h₂).symm
  · exact (hExt r₁ c s h₁).trans (hExt r₂ c s h₂).symm

/-- Any partial array extending to a bundled `LatinSquare α` is a partial Latin square. -/
theorem isPartialLatinSquare_of_partialExtends {α : Type*} {P : α → α → Option α}
    (L : LatinSquare α) (hExt : PartialExtends P L) : IsPartialLatinSquare P :=
  hExt.isPartialLatinSquare L.isLatinRectangle

private def equivOfEquivs {α β : Type*} (σR σC σS : α ≃ β) : LatinSquare α ≃ LatinSquare β where
  toFun L :=
    { toFun := fun u v ↦ σS (L (σR.symm u) (σC.symm v))
      row_bijective := fun u ↦
        σS.bijective.comp ((L.row_bijective (σR.symm u)).comp σC.symm.bijective)
      col_bijective := fun v ↦
        σS.bijective.comp ((L.col_bijective (σC.symm v)).comp σR.symm.bijective) }
  invFun L' :=
    { toFun := fun i j ↦ σS.symm (L' (σR i) (σC j))
      row_bijective := fun i ↦
        σS.symm.bijective.comp ((L'.row_bijective (σR i)).comp σC.bijective)
      col_bijective := fun j ↦
        σS.symm.bijective.comp ((L'.col_bijective (σC j)).comp σR.bijective) }
  left_inv L := by ext i j; simp
  right_inv L' := by ext u v; simp

private lemma partialExtends_equivOfEquivs_iff {α β : Type*} {P : α → α → Option α}
    {Q : β → β → Option β} (σR σC σS : α ≃ β)
    (hmap : ∀ r c, (P r c).map σS = Q (σR r) (σC c)) (L : LatinSquare α) :
    PartialExtends P L ↔ PartialExtends Q (equivOfEquivs σR σC σS L) := by
  rw [partialExtends_iff, partialExtends_iff]
  constructor
  · intro h u v s hQ
    have hPm : (P (σR.symm u) (σC.symm v)).map σS = some s :=
      (hmap _ _).trans (by simpa using hQ)
    rcases Option.map_eq_some_iff.mp hPm with ⟨a, haP, has⟩
    simpa [equivOfEquivs, h _ _ _ haP] using has
  · intro h r c a hP
    have hQ : Q (σR r) (σC c) = some (σS a) := (hmap r c).symm.trans (by simp [hP])
    exact σS.injective (by simpa [equivOfEquivs] using h _ _ _ hQ)

/-- The number of bundled `LatinSquare α` completions extending `P : α → α → Option α`. -/
noncomputable def completionCount {α : Type*} (P : α → α → Option α) : ℕ :=
  Nat.card {L : LatinSquare α // PartialExtends P L}

/-- Definitional unfolding of `LatinSquare.completionCount`. -/
lemma completionCount_def {α : Type*} (P : α → α → Option α) :
    completionCount P = Nat.card {L : LatinSquare α // PartialExtends P L} := rfl

/-- Equivalent partial arrays under row, column, and symbol bijections have equal completion
counts. -/
theorem completionCount_congr_equiv {α β : Type*}
    {P : α → α → Option α} {Q : β → β → Option β} (σR σC σS : α ≃ β)
    (hmap : ∀ r c, (P r c).map σS = Q (σR r) (σC c)) :
    completionCount P = completionCount Q := by
  rw [completionCount_def, completionCount_def]
  exact Nat.card_congr
    { toFun := fun ⟨L, hL⟩ ↦
        ⟨equivOfEquivs σR σC σS L, (partialExtends_equivOfEquivs_iff σR σC σS hmap L).mp hL⟩
      invFun := fun ⟨L', hL'⟩ ↦
        ⟨(equivOfEquivs σR σC σS).symm L',
          (partialExtends_equivOfEquivs_iff σR σC σS hmap _).mpr (by simpa using hL')⟩
      left_inv := fun ⟨L, _⟩ ↦ Subtype.ext ((equivOfEquivs σR σC σS).symm_apply_apply L)
      right_inv := fun ⟨L', _⟩ ↦ Subtype.ext ((equivOfEquivs σR σC σS).apply_symm_apply L') }

/-- `completionCount P = 0` iff `P` admits no Latin square completion. -/
theorem completionCount_eq_zero_iff {α : Type*} [Finite α] {P : α → α → Option α} :
    completionCount P = 0 ↔ ¬ ∃ L : LatinSquare α, PartialExtends P L := by
  rw [completionCount_def, Nat.card_eq_zero]
  have hfin : Finite {L : LatinSquare α // PartialExtends P L} := Subtype.finite
  rw [or_iff_left hfin.not_infinite, isEmpty_subtype]; simp

/-- `0 < completionCount P` iff `P` admits a Latin square completion. -/
theorem completionCount_pos_iff {α : Type*} [Finite α] {P : α → α → Option α} :
    0 < completionCount P ↔ ∃ L : LatinSquare α, PartialExtends P L := by
  rw [Nat.pos_iff_ne_zero, ne_eq, completionCount_eq_zero_iff, not_not]

/-- Any partial array extended by a Latin square on a finite carrier has positive completion count.
-/
theorem completionCount_pos_of_partialExtends {α : Type*} [Finite α] {P : α → α → Option α}
    {L : LatinSquare α} (h : PartialExtends P L) : 0 < completionCount P :=
  completionCount_pos_iff.mpr ⟨L, h⟩

/-- `completionCount P = 1` iff `P` admits a unique Latin square completion. -/
theorem completionCount_eq_one_iff {α : Type*} {P : α → α → Option α} :
    completionCount P = 1 ↔ ∃! L : LatinSquare α, PartialExtends P L := by
  rw [completionCount_def, Nat.card_eq_one_iff_unique]
  refine ⟨fun ⟨hSub, ⟨L, hL⟩⟩ ↦
      ⟨L, hL, fun L' hL' ↦ congrArg Subtype.val (hSub.elim ⟨L', hL'⟩ ⟨L, hL⟩)⟩,
    fun ⟨L, hL, hUniq⟩ ↦
      ⟨⟨fun ⟨L₁, h₁⟩ ⟨L₂, h₂⟩ ↦ Subtype.ext ((hUniq L₁ h₁).trans (hUniq L₂ h₂).symm)⟩, ⟨⟨L, hL⟩⟩⟩⟩

/-- `1 < completionCount P` iff `P` admits at least two distinct Latin square completions. -/
theorem one_lt_completionCount_iff {α : Type*} [Finite α] {P : α → α → Option α} :
    1 < completionCount P ↔
      ∃ L₁ L₂ : LatinSquare α, L₁ ≠ L₂ ∧ PartialExtends P L₁ ∧ PartialExtends P L₂ := by
  have hfin : Finite {L : LatinSquare α // PartialExtends P L} := Subtype.finite
  rw [completionCount_def]
  constructor
  · intro hgt; by_contra hnone; push Not at hnone
    have hsub : Subsingleton {L : LatinSquare α // PartialExtends P L} :=
      ⟨fun ⟨L₁, h₁⟩ ⟨L₂, h₂⟩ ↦ Subtype.ext (by_contra fun hne ↦ hnone L₁ L₂ hne h₁ h₂)⟩
    rcases isEmpty_or_nonempty {L : LatinSquare α // PartialExtends P L} with he | hne
    · have := Nat.card_eq_zero.mpr (Or.inl he); omega
    · have := Nat.card_eq_one_iff_unique.mpr ⟨hsub, hne⟩; omega
  · rintro ⟨L₁, L₂, hne, h₁, h₂⟩
    have hpos : 0 < Nat.card {L : LatinSquare α // PartialExtends P L} :=
      Nat.card_pos_iff.mpr ⟨⟨⟨L₁, h₁⟩⟩, hfin⟩
    have hne1 : Nat.card {L : LatinSquare α // PartialExtends P L} ≠ 1 := fun h1 ↦
      hne (congrArg Subtype.val ((Nat.card_eq_one_iff_unique.mp h1).1.elim ⟨L₁, h₁⟩ ⟨L₂, h₂⟩))
    omega

/-- Erasing a cell cannot decrease the completion count on a finite carrier `α`. -/
theorem completionCount_le_completionCount_eraseCell {α : Type*} [Finite α] [DecidableEq α]
    (P : α → α → Option α) (r₀ c₀ : α) :
    completionCount P ≤ completionCount (eraseCell P r₀ c₀) := by
  rw [completionCount_def, completionCount_def]
  exact Nat.card_le_card_of_injective
    (fun (x : {L : LatinSquare α // PartialExtends P L}) ↦
      (⟨x.val, x.property.eraseCell r₀ c₀⟩ : {L : LatinSquare α // PartialExtends
          (eraseCell P r₀ c₀) L}))
    fun _ _ h ↦ Subtype.ext
      (congrArg (Subtype.val : {L : LatinSquare α // PartialExtends (eraseCell P r₀ c₀) L} → _) h)

end CompletionCount

/-! ### Defining sets and critical sets -/

section DefiningAndCriticalSets

/-- `P` is a defining set of `L` when `P` is a partial Latin square extending uniquely to `L`. -/
def IsDefiningSet {α : Type*} (P : α → α → Option α) (L : LatinSquare α) : Prop :=
  IsPartialLatinSquare P ∧ PartialExtends P L ∧ ∀ L' : LatinSquare α, PartialExtends P L' → L' = L

/-- Definitional unfolding of `LatinSquare.IsDefiningSet`. -/
lemma isDefiningSet_def {α : Type*} (P : α → α → Option α) (L : LatinSquare α) :
    IsDefiningSet P L = (IsPartialLatinSquare P ∧ PartialExtends P L ∧
      ∀ L' : LatinSquare α, PartialExtends P L' → L' = L) := rfl

/-- Characterization of `IsDefiningSet P L`. -/
@[simp, grind =]
lemma isDefiningSet_iff {α : Type*} {P : α → α → Option α} {L : LatinSquare α} :
    IsDefiningSet P L ↔ IsPartialLatinSquare P ∧ PartialExtends P L ∧
      ∀ L' : LatinSquare α, PartialExtends P L' → L' = L := Iff.rfl

/-- `IsDefiningSet P L` reduces to `PartialExtends P L` together with unique completion. -/
theorem isDefiningSet_iff_partialExtends {α : Type*} {P : α → α → Option α} {L : LatinSquare α} :
    IsDefiningSet P L ↔ PartialExtends P L ∧ ∀ L' : LatinSquare α, PartialExtends P L' → L' = L :=
  ⟨fun h ↦ ⟨h.2.1, h.2.2⟩,
    fun ⟨hExt, hUniq⟩ ↦ ⟨L.isPartialLatinSquare_of_partialExtends hExt, hExt, hUniq⟩⟩

/-- `IsDefiningSet P L` iff `PartialExtends P L` and `completionCount P = 1`. -/
theorem isDefiningSet_iff_completionCount_eq_one {α : Type*}
    {P : α → α → Option α} {L : LatinSquare α} :
    IsDefiningSet P L ↔ PartialExtends P L ∧ completionCount P = 1 := by
  rw [isDefiningSet_iff_partialExtends, completionCount_eq_one_iff]
  refine ⟨fun ⟨hExt, hUniq⟩ ↦ ⟨hExt, L, hExt, hUniq⟩, fun ⟨hExt, L₀, _, hUniq₀⟩ ↦ ⟨hExt, ?_⟩⟩
  have hL : L = L₀ := hUniq₀ L hExt
  exact fun L' hL' ↦ (hUniq₀ L' hL').trans hL.symm

/-- The completely filled table `fun r c ↦ some (L r c)` is a defining set for `L`. -/
theorem isDefiningSet_some {α : Type*} (L : LatinSquare α) :
    IsDefiningSet (fun r c ↦ some (L r c)) L := by
  rw [isDefiningSet_iff_partialExtends]
  exact ⟨fun _ _ _ h ↦ Option.some.inj h, fun L' hExt ↦ ext fun i j ↦ hExt i j (L i j) rfl⟩

/-- `P` is a critical set of `L` when `P` is a defining set of `L` and erasing any filled cell
allows a completion `L' ≠ L`. -/
def IsCriticalSet {α : Type*} [DecidableEq α] (P : α → α → Option α) (L : LatinSquare α) :
    Prop :=
  IsDefiningSet P L ∧ ∀ r c, (P r c).isSome →
    ∃ L' : LatinSquare α, L' ≠ L ∧ PartialExtends (eraseCell P r c) L'

/-- Definitional unfolding of `LatinSquare.IsCriticalSet`. -/
lemma isCriticalSet_def {α : Type*} [DecidableEq α] (P : α → α → Option α) (L : LatinSquare α) :
    IsCriticalSet P L = (IsDefiningSet P L ∧ ∀ r c, (P r c).isSome →
      ∃ L' : LatinSquare α, L' ≠ L ∧ PartialExtends (eraseCell P r c) L') := rfl

/-- Characterization of `IsCriticalSet P L`. -/
@[simp, grind =]
lemma isCriticalSet_iff {α : Type*} [DecidableEq α] {P : α → α → Option α} {L : LatinSquare α} :
    IsCriticalSet P L ↔ IsDefiningSet P L ∧ ∀ r c, (P r c).isSome →
      ∃ L' : LatinSquare α, L' ≠ L ∧ PartialExtends (eraseCell P r c) L' := Iff.rfl

/-- Every critical set of `L` is a defining set of `L`. -/
theorem IsCriticalSet.isDefiningSet {α : Type*} [DecidableEq α] {P : α → α → Option α}
    {L : LatinSquare α} (h : IsCriticalSet P L) : IsDefiningSet P L := h.1

/-- On a finite carrier `α`, `IsCriticalSet P L` iff `PartialExtends P L`, `completionCount P = 1`,
and `1 < completionCount (eraseCell P r c)` for every filled cell `(r, c)`. -/
theorem isCriticalSet_iff_completionCount {α : Type*} [Finite α] [DecidableEq α]
    {P : α → α → Option α} {L : LatinSquare α} :
    IsCriticalSet P L ↔ PartialExtends P L ∧ completionCount P = 1 ∧
      ∀ r c, (P r c).isSome → 1 < completionCount (eraseCell P r c) := by
  rw [isCriticalSet_iff, isDefiningSet_iff_completionCount_eq_one]
  refine ⟨fun ⟨⟨hExt, hCnt⟩, hCrit⟩ ↦ ⟨hExt, hCnt, fun r c hrc ↦ ?_⟩,
    fun ⟨hExt, hCnt, hCrit⟩ ↦ ⟨⟨hExt, hCnt⟩, fun r c hrc ↦ ?_⟩⟩
  · obtain ⟨L', hne, hExt'⟩ := hCrit r c hrc
    exact one_lt_completionCount_iff.mpr ⟨L', L, hne, hExt', hExt.eraseCell r c⟩
  · obtain ⟨L₁, L₂, hne, h₁, h₂⟩ := one_lt_completionCount_iff.mp (hCrit r c hrc)
    by_cases h1L : L₁ = L
    · exact ⟨L₂, fun h2L ↦ hne (h1L.trans h2L.symm), h₂⟩
    · exact ⟨L₁, h1L, h₁⟩

/-- Any minimum-size defining set of `L` on a finite carrier `α` is a critical set of `L`. -/
theorem isCriticalSet_of_min_isDefiningSet {α : Type*} [Fintype α] [DecidableEq α]
    {P : α → α → Option α} {L : LatinSquare α} (hP : IsDefiningSet P L)
    (hmin : ∀ Q, IsDefiningSet Q L → filledCellCount P ≤ filledCellCount Q) :
    IsCriticalSet P L := by
  refine ⟨hP, fun r c hrc ↦ ?_⟩
  by_contra hnone; push Not at hnone
  have hEraseDef : IsDefiningSet (eraseCell P r c) L :=
    isDefiningSet_iff_partialExtends.mpr
      ⟨hP.2.1.eraseCell r c, fun L' hL' ↦ by_contra fun hne ↦ hnone L' hne hL'⟩
  have hle := hmin (eraseCell P r c) hEraseDef
  have hadd := filledCellCount_eraseCell_add_one_of_isSome hrc
  omega

/-- Every defining set `P` of a finite Latin square `L` contains a critical set `Q` of `L` with
`PartialRefines Q P` and `filledCellCount Q ≤ filledCellCount P`. -/
theorem IsDefiningSet.exists_partialRefines_isCriticalSet {α : Type*} [Fintype α] [DecidableEq α]
    {P : α → α → Option α} {L : LatinSquare α} (hP : IsDefiningSet P L) :
    ∃ Q, PartialRefines Q P ∧ IsCriticalSet Q L ∧ filledCellCount Q ≤ filledCellCount P := by
  suffices ∀ n : ℕ, ∀ R : α → α → Option α, filledCellCount R = n → IsDefiningSet R L →
      ∃ Q, PartialRefines Q R ∧ IsCriticalSet Q L ∧ filledCellCount Q ≤ filledCellCount R from
    this (filledCellCount P) P rfl hP
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R hcard hR
    by_cases hCrit : IsCriticalSet R L
    · exact ⟨R, PartialRefines.refl R, hCrit, le_rfl⟩
    · rw [isCriticalSet_iff] at hCrit; push Not at hCrit
      obtain ⟨r, c, hrc, huniq⟩ := hCrit hR
      have hEraseDef : IsDefiningSet (eraseCell R r c) L :=
        isDefiningSet_iff_partialExtends.mpr
          ⟨hR.2.1.eraseCell r c, fun L' hL' ↦ by_contra fun hne ↦ huniq L' hne hL'⟩
      have hadd : filledCellCount (eraseCell R r c) + 1 = n :=
        hcard ▸ filledCellCount_eraseCell_add_one_of_isSome hrc
      obtain ⟨Q, hQref, hQcrit, hQle⟩ := ih _ (by omega) (eraseCell R r c) rfl hEraseDef
      exact ⟨Q, hQref.trans (partialRefines_eraseCell R r c), hQcrit, hQle.trans (by omega)⟩

/-- Every Latin square `L` on a finite carrier `α` admits at least one critical set. -/
theorem exists_isCriticalSet {α : Type*} [Finite α] [DecidableEq α] (L : LatinSquare α) :
    ∃ P, IsCriticalSet P L := by
  cases nonempty_fintype α
  obtain ⟨Q, _, hQcrit, _⟩ := (isDefiningSet_some L).exists_partialRefines_isCriticalSet
  exact ⟨Q, hQcrit⟩

end DefiningAndCriticalSets

/-! ### Minimal critical-set sizes `scs` and `scsOrder` -/

section SmallestCriticalSet

/-- The smallest critical-set size `scs(L)` of a Latin square `L` on a finite carrier `α`. -/
noncomputable def scs {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α) : ℕ :=
  sInf {m : ℕ | ∃ P, IsCriticalSet P L ∧ filledCellCount P = m}

/-- Definitional unfolding of `LatinSquare.scs`. -/
lemma scs_def {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α) :
    L.scs = sInf {m : ℕ | ∃ P, IsCriticalSet P L ∧ filledCellCount P = m} := rfl

/-- Every finite Latin square `L` admits a critical set attaining `filledCellCount P = L.scs`. -/
theorem exists_isCriticalSet_filledCellCount_eq_scs {α : Type*} [Fintype α] [DecidableEq α]
    (L : LatinSquare α) : ∃ P, IsCriticalSet P L ∧ filledCellCount P = L.scs := by
  have hne : {m : ℕ | ∃ P, IsCriticalSet P L ∧ filledCellCount P = m}.Nonempty := by
    obtain ⟨P, hP⟩ := exists_isCriticalSet L
    exact ⟨filledCellCount P, P, hP, rfl⟩
  exact Nat.sInf_mem hne

/-- Every critical set `P` of `L` satisfies `L.scs ≤ filledCellCount P`. -/
theorem scs_le_filledCellCount_of_isCriticalSet {α : Type*} [Fintype α] [DecidableEq α]
    {P : α → α → Option α} {L : LatinSquare α} (hP : IsCriticalSet P L) :
    L.scs ≤ filledCellCount P := Nat.sInf_le ⟨P, hP, rfl⟩

/-- Every defining set `P` of `L` satisfies `L.scs ≤ filledCellCount P`. -/
theorem scs_le_filledCellCount_of_isDefiningSet {α : Type*} [Fintype α] [DecidableEq α]
    {P : α → α → Option α} {L : LatinSquare α} (hP : IsDefiningSet P L) :
    L.scs ≤ filledCellCount P := by
  obtain ⟨Q, _, hQcrit, hQle⟩ := hP.exists_partialRefines_isCriticalSet
  exact (scs_le_filledCellCount_of_isCriticalSet hQcrit).trans hQle

/-- `L.scs` equals the minimum filled-cell count among all defining sets of `L`. -/
theorem scs_eq_sInf_isDefiningSet {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α) :
    L.scs = sInf {m : ℕ | ∃ P, IsDefiningSet P L ∧ filledCellCount P = m} := by
  apply le_antisymm
  · refine le_csInf ⟨filledCellCount (fun r c ↦ some (L r c)), _, isDefiningSet_some L, rfl⟩ ?_
    rintro m ⟨P, hP, rfl⟩; exact scs_le_filledCellCount_of_isDefiningSet hP
  · obtain ⟨P, hP, hcard⟩ := exists_isCriticalSet_filledCellCount_eq_scs L
    exact Nat.sInf_le ⟨P, hP.isDefiningSet, hcard⟩

private lemma exists_latinSquare_fin (n : ℕ) : Nonempty (LatinSquare (Fin n)) := by
  cases n with
  | zero => exact ⟨⟨fun x ↦ Fin.elim0 x, fun x ↦ Fin.elim0 x, fun x ↦ Fin.elim0 x⟩⟩
  | succ k => exact ⟨LatinSquare.add (Fin (k + 1))⟩

/-- The minimum critical-set size `scs(n)` over all Latin squares of order `n`. -/
noncomputable def scsOrder (n : ℕ) : ℕ := sInf {m : ℕ | ∃ L : LatinSquare (Fin n), L.scs = m}

/-- Definitional unfolding of `LatinSquare.scsOrder`. -/
lemma scsOrder_def (n : ℕ) :
    scsOrder n = sInf {m : ℕ | ∃ L : LatinSquare (Fin n), L.scs = m} := rfl

/-- For every `n : ℕ`, some `L : LatinSquare (Fin n)` attains `L.scs = scsOrder n`. -/
theorem exists_latinSquare_scs_eq_scsOrder (n : ℕ) :
    ∃ L : LatinSquare (Fin n), L.scs = scsOrder n := by
  have hne : {m : ℕ | ∃ L : LatinSquare (Fin n), L.scs = m}.Nonempty := by
    obtain ⟨L⟩ := exists_latinSquare_fin n; exact ⟨L.scs, L, rfl⟩
  exact Nat.sInf_mem hne

/-- Every Latin square `L : LatinSquare (Fin n)` satisfies `scsOrder n ≤ L.scs`. -/
theorem scsOrder_le_scs {n : ℕ} (L : LatinSquare (Fin n)) : scsOrder n ≤ L.scs :=
  Nat.sInf_le ⟨L, rfl⟩

/-- `k ≤ scsOrder n` iff `k ≤ L.scs` for every `L : LatinSquare (Fin n)`. -/
theorem le_scsOrder_iff {n k : ℕ} : k ≤ scsOrder n ↔ ∀ L : LatinSquare (Fin n), k ≤ L.scs := by
  rw [scsOrder_def]
  refine ⟨fun hk L ↦ hk.trans (Nat.sInf_le ⟨L, rfl⟩), fun h ↦ ?_⟩
  obtain ⟨L₀⟩ := exists_latinSquare_fin n
  refine le_csInf ⟨L₀.scs, L₀, rfl⟩ ?_; rintro m ⟨L, rfl⟩; exact h L

end SmallestCriticalSet

/-! ### Isotopism invariance -/

section IsotopismInvariance

/-- Pushforward of a partial array `P : α → α → Option α` along `φ : Isotopism L₁ L₂`. -/
def Isotopism.mapPartial {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) (P : α → α → Option α) : β → β → Option β :=
  fun r c ↦ (P (φ.rowEquiv.symm r) (φ.colEquiv.symm c)).map φ.symEquiv

/-- Definitional unfolding of `Isotopism.mapPartial`. -/
lemma Isotopism.mapPartial_def {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) (P : α → α → Option α) :
    φ.mapPartial P = fun r c ↦ (P (φ.rowEquiv.symm r) (φ.colEquiv.symm c)).map φ.symEquiv := rfl

/-- Evaluating `φ.mapPartial P` at `(r, c)`. -/
@[simp, grind =]
lemma Isotopism.mapPartial_apply {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) (P : α → α → Option α) (r c : β) :
    φ.mapPartial P r c = (P (φ.rowEquiv.symm r) (φ.colEquiv.symm c)).map φ.symEquiv := rfl

/-- Mapping a partial array along `φ` and then `φ.symm` recovers `P`. -/
@[simp]
lemma Isotopism.symm_mapPartial {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) (P : α → α → Option α) : φ.symm.mapPartial (φ.mapPartial P) = P := by
  funext r c; simp [Isotopism.mapPartial_apply]

/-- Mapping a partial array along `φ.symm` and then `φ` recovers `Q`. -/
@[simp]
lemma Isotopism.mapPartial_symm {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) (Q : β → β → Option β) : φ.mapPartial (φ.symm.mapPartial Q) = Q := by
  funext r c; simp [Isotopism.mapPartial_apply]

private lemma Isotopism.equivOfEquivs_eq {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) : equivOfEquivs φ.rowEquiv φ.colEquiv φ.symEquiv L₁ = L₂ := by
  ext u v; simpa [equivOfEquivs] using φ.map_apply (φ.rowEquiv.symm u) (φ.colEquiv.symm v)

private lemma Isotopism.mapPartial_eraseCell {α β : Type*} [DecidableEq α] [DecidableEq β]
    {L₁ : LatinSquare α} {L₂ : LatinSquare β} (φ : Isotopism L₁ L₂) (P : α → α → Option α)
    (r₀ c₀ : α) :
    φ.mapPartial (eraseCell P r₀ c₀) =
      eraseCell (φ.mapPartial P) (φ.rowEquiv r₀) (φ.colEquiv c₀) := by
  funext r c
  by_cases h : r = φ.rowEquiv r₀ ∧ c = φ.colEquiv c₀
  · simp [Isotopism.mapPartial_apply, eraseCell_apply, h]
  · have h' : ¬ (φ.rowEquiv.symm r = r₀ ∧ φ.colEquiv.symm c = c₀) := by
      simpa [Equiv.symm_apply_eq] using h
    simp [Isotopism.mapPartial_apply, eraseCell_apply, h, h']

private lemma Isotopism.filledCellCount_mapPartial {α β : Type*} [Fintype α] [Fintype β]
    {L₁ : LatinSquare α} {L₂ : LatinSquare β} (φ : Isotopism L₁ L₂) (P : α → α → Option α) :
    filledCellCount (φ.mapPartial P) = filledCellCount P := by
  rw [filledCellCount_def, filledCellCount_def]
  refine Finset.card_equiv (φ.rowEquiv.symm.prodCongr φ.colEquiv.symm) fun ⟨r, c⟩ ↦ ?_
  simp [Isotopism.mapPartial_apply]

/-- Transporting a partial array along an isotopism preserves its completion count. -/
theorem Isotopism.completionCount_eq {α β : Type*}
    {L₁ : LatinSquare α} {L₂ : LatinSquare β} (φ : Isotopism L₁ L₂) (P : α → α → Option α) :
    completionCount (φ.mapPartial P) = completionCount P :=
  (completionCount_congr_equiv φ.rowEquiv φ.colEquiv φ.symEquiv fun r c ↦ by
    simp [Isotopism.mapPartial_apply]).symm

private lemma Isotopism.isDefiningSet_of {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) {P : α → α → Option α} (hP : IsDefiningSet P L₁) :
    IsDefiningSet (φ.mapPartial P) L₂ := by
  have hmap : ∀ r c, (P r c).map φ.symEquiv = φ.mapPartial P (φ.rowEquiv r) (φ.colEquiv c) :=
    fun r c ↦ by simp [Isotopism.mapPartial_apply]
  have heq : equivOfEquivs φ.rowEquiv φ.colEquiv φ.symEquiv L₁ = L₂ := φ.equivOfEquivs_eq
  rw [isDefiningSet_iff_partialExtends] at hP ⊢
  refine ⟨?_, fun L₂' hExt₂ ↦ ?_⟩
  · have hExt₁ :=
      (partialExtends_equivOfEquivs_iff φ.rowEquiv φ.colEquiv φ.symEquiv hmap L₁).mp hP.1
    intro u v s hs
    exact (congrFun (congrFun (congrArg LatinSquare.toFun heq.symm) u) v).trans (hExt₁ u v s hs)
  · let L₁' := (equivOfEquivs φ.rowEquiv φ.colEquiv φ.symEquiv).symm L₂'
    have hExt₁ : PartialExtends P L₁' :=
      (partialExtends_equivOfEquivs_iff φ.rowEquiv φ.colEquiv φ.symEquiv hmap L₁').mpr
        (by simpa [L₁'] using hExt₂)
    have h2 : equivOfEquivs φ.rowEquiv φ.colEquiv φ.symEquiv L₁' =
        equivOfEquivs φ.rowEquiv φ.colEquiv φ.symEquiv L₁ := congrArg _ (hP.2 L₁' hExt₁)
    simpa [L₁', heq] using h2

/-- Transporting a partial array along `φ : Isotopism L₁ L₂` preserves `IsDefiningSet`. -/
theorem Isotopism.isDefiningSet_iff {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) {P : α → α → Option α} :
    IsDefiningSet (φ.mapPartial P) L₂ ↔ IsDefiningSet P L₁ :=
  ⟨fun h ↦ by simpa using φ.symm.isDefiningSet_of h, φ.isDefiningSet_of⟩

private lemma Isotopism.isCriticalSet_of {α β : Type*} [DecidableEq α] [DecidableEq β]
    {L₁ : LatinSquare α} {L₂ : LatinSquare β} (φ : Isotopism L₁ L₂) {P : α → α → Option α}
    (hP : IsCriticalSet P L₁) : IsCriticalSet (φ.mapPartial P) L₂ := by
  refine ⟨φ.isDefiningSet_of hP.1, fun r c hrc ↦ ?_⟩
  have hrc' : (P (φ.rowEquiv.symm r) (φ.colEquiv.symm c)).isSome := by
    simpa [Isotopism.mapPartial_apply] using hrc
  obtain ⟨L₁', hne, hExt₁⟩ := hP.2 (φ.rowEquiv.symm r) (φ.colEquiv.symm c) hrc'
  let e := equivOfEquivs φ.rowEquiv φ.colEquiv φ.symEquiv
  refine ⟨e L₁', fun heq ↦ hne (e.injective (heq.trans φ.equivOfEquivs_eq.symm)), ?_⟩
  have her := φ.mapPartial_eraseCell P (φ.rowEquiv.symm r) (φ.colEquiv.symm c)
  simp only [Equiv.apply_symm_apply] at her; rw [← her]
  exact (partialExtends_equivOfEquivs_iff φ.rowEquiv φ.colEquiv φ.symEquiv
    (fun a b ↦ by simp [Isotopism.mapPartial_apply]) L₁').mp hExt₁

/-- Transporting a partial array along `φ : Isotopism L₁ L₂` preserves `IsCriticalSet`. -/
theorem Isotopism.isCriticalSet_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {L₁ : LatinSquare α} {L₂ : LatinSquare β} (φ : Isotopism L₁ L₂) {P : α → α → Option α} :
    IsCriticalSet (φ.mapPartial P) L₂ ↔ IsCriticalSet P L₁ :=
  ⟨fun h ↦ by simpa using φ.symm.isCriticalSet_of h, φ.isCriticalSet_of⟩

/-- Isotopic Latin squares linked by `φ : Isotopism L₁ L₂` satisfy `L₁.scs = L₂.scs`. -/
theorem Isotopism.scs_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {L₁ : LatinSquare α} {L₂ : LatinSquare β} (φ : Isotopism L₁ L₂) : L₁.scs = L₂.scs := by
  rw [scs_def, scs_def]; congr 1; ext m
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨φ.mapPartial P, φ.isCriticalSet_iff.mpr hP, φ.filledCellCount_mapPartial P⟩
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨φ.symm.mapPartial Q, φ.symm.isCriticalSet_iff.mpr hQ,
      φ.symm.filledCellCount_mapPartial Q⟩

/-- Isotopic Latin squares satisfy `L₁.scs = L₂.scs`. -/
theorem Isotopic.scs_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {L₁ : LatinSquare α} {L₂ : LatinSquare β} (h : L₁.Isotopic L₂) : L₁.scs = L₂.scs :=
  let ⟨φ⟩ := h; φ.scs_eq

/-- For any finite Latin square `L : LatinSquare α`, `scsOrder (Fintype.card α) ≤ L.scs`. -/
theorem scsOrder_card_le_scs {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α) :
    scsOrder (Fintype.card α) ≤ L.scs := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let L' : LatinSquare (Fin (Fintype.card α)) := equivOfEquivs e e e L
  let φ : Isotopism L L' := ⟨e, e, e, fun i j ↦ by simp [L', equivOfEquivs]⟩
  rw [φ.scs_eq]; exact scsOrder_le_scs L'

end IsotopismInvariance

/-! ### Lower bounds, small-order evaluations, and non-vacuity witnesses -/

section SmallOrdersAndWitnesses

/-- The empty partial array is never a defining set on a nontrivial carrier. -/
theorem not_isDefiningSet_none_of_nontrivial {α : Type*} [Nontrivial α] (L : LatinSquare α) :
    ¬ IsDefiningSet (fun (_ _ : α) ↦ (none : Option α)) L := by
  intro h; classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let L' : LatinSquare α := L.isotopicMap (Equiv.refl α) (Equiv.refl α) (Equiv.swap a b)
  have hEq : L' = L := h.2.2 L' (partialExtends_none L')
  obtain ⟨c, hc⟩ := L.row_surjective a a
  have hval : L' a c = L a c := congrFun (congrFun (congrArg LatinSquare.toFun hEq) a) c
  simp only [L', isotopicMap_apply, Equiv.refl_symm, Equiv.refl_apply, hc] at hval
  exact hab (by simpa using hval.symm)

/-- Every Latin square on a nontrivial finite carrier satisfies `1 ≤ L.scs`. -/
theorem one_le_scs_of_nontrivial {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (L : LatinSquare α) : 1 ≤ L.scs := by
  by_contra hlt
  have hzero : L.scs = 0 := by omega
  obtain ⟨P, hP, hcard⟩ := exists_isCriticalSet_filledCellCount_eq_scs L
  rw [hzero, filledCellCount_def, Finset.card_eq_zero] at hcard
  have hnone : P = fun _ _ ↦ none := by
    funext r c; by_contra hne
    have hmem : (r, c) ∈ filledCells P :=
      mem_filledCells_iff.mpr (Option.isSome_iff_ne_none.mpr hne)
    rw [hcard] at hmem; exact Finset.notMem_empty _ hmem
  rw [hnone] at hP
  exact not_isDefiningSet_none_of_nontrivial L hP.isDefiningSet

/-- Every Latin square on a finite carrier of cardinality at least `3` satisfies `2 ≤ L.scs`. -/
theorem two_le_scs_of_three_le_card {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 3 ≤ Fintype.card α) (L : LatinSquare α) : 2 ≤ L.scs := by
  by_contra hlt
  obtain ⟨P, hP, hcnt⟩ := exists_isCriticalSet_filledCellCount_eq_scs L
  have hle : (filledCells P).card ≤ 1 := by rw [← filledCellCount_def, hcnt]; omega
  have hrow : ∃ r₀ : α, ∀ r c, (P r c).isSome → r = r₀ := by
    rw [Nat.le_one_iff_eq_zero_or_eq_one] at hle
    rcases hle with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      obtain ⟨r₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
      exact ⟨r₀, fun r c hrc ↦
        (Finset.notMem_empty _ (h0 ▸ (mem_filledCells_iff (p := (r, c))).mpr hrc)).elim⟩
    · obtain ⟨⟨r₀, c₀⟩, hset⟩ := Finset.card_eq_one.mp h1
      refine ⟨r₀, fun r c hrc ↦ ?_⟩
      have hmem := (mem_filledCells_iff (p := (r, c))).mpr hrc
      rw [hset, Finset.mem_singleton] at hmem; exact (Prod.mk.inj hmem).1
  obtain ⟨r₀, hr₀⟩ := hrow
  have hcard_erase : 1 < (Finset.univ.erase r₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ]; omega
  obtain ⟨r₁, hr₁, r₂, hr₂, hr₁₂⟩ := Finset.one_lt_card.mp hcard_erase
  have h10 : r₁ ≠ r₀ := (Finset.mem_erase.mp hr₁).1
  have h20 : r₂ ≠ r₀ := (Finset.mem_erase.mp hr₂).1
  let L' : LatinSquare α := L.isotopicMap (Equiv.swap r₁ r₂) (Equiv.refl α) (Equiv.refl α)
  have hExt : PartialExtends P L' := by
    intro r c s hrs
    have hreq : r = r₀ := hr₀ r c (by simp [hrs])
    have hsw : (Equiv.swap r₁ r₂).symm r₀ = r₀ :=
      Equiv.swap_apply_of_ne_of_ne h10.symm h20.symm
    rw [hreq, isotopicMap_apply, hsw, Equiv.refl_symm, Equiv.refl_apply]
    exact hP.1.2.1 r₀ c s (hreq ▸ hrs)
  have hval : L' r₁ r₀ = L r₁ r₀ :=
    congrFun (congrFun (congrArg LatinSquare.toFun (hP.1.2.2 L' hExt)) r₁) r₀
  simp only [L', isotopicMap_apply, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.refl_symm,
    Equiv.refl_apply] at hval
  exact hr₁₂ (L.col_injective r₀ hval).symm

/-- On `Fin 1`, the empty partial array is a critical set for every Latin square. -/
theorem isCriticalSet_none_fin_one (L : LatinSquare (Fin 1)) :
    IsCriticalSet (fun (_ _ : Fin 1) ↦ (none : Option (Fin 1))) L :=
  ⟨⟨isPartialLatinSquare_none, partialExtends_none L,
      fun _ _ ↦ ext fun _ _ ↦ Subsingleton.elim _ _⟩,
    fun _ _ h ↦ absurd h (by simp)⟩

/-- Every Latin square of order `1` has smallest critical-set size `0`. -/
theorem scs_fin_one (L : LatinSquare (Fin 1)) : L.scs = 0 :=
  Nat.le_zero.mp ((scs_le_filledCellCount_of_isCriticalSet (isCriticalSet_none_fin_one L)).trans_eq
    filledCellCount_none)

/-- The minimum critical-set size over Latin squares of order `1` is `0`. -/
theorem scsOrder_one : scsOrder 1 = 0 := by
  obtain ⟨L, hL⟩ := exists_latinSquare_scs_eq_scsOrder 1; rw [← hL, scs_fin_one L]

/-- The minimum critical-set size over Latin squares of order `0` is `0`. -/
theorem scsOrder_zero : scsOrder 0 = 0 := by
  obtain ⟨L⟩ := exists_latinSquare_fin 0
  have hle : scsOrder 0 ≤ L.scs := scsOrder_le_scs L
  have hL : L.scs ≤ 0 := by
    simpa using scs_le_filledCellCount_of_isDefiningSet (isDefiningSet_some L)
  omega

/-- Negative non-defining witness on `Fin 2`: `none` is not a defining set on `Fin 2`. -/
theorem not_isDefiningSet_none_fin_two (L : LatinSquare (Fin 2)) :
    ¬ IsDefiningSet (fun (_ _ : Fin 2) ↦ (none : Option (Fin 2))) L :=
  not_isDefiningSet_none_of_nontrivial L

private lemma fin2_eq_of_ne {x y z : Fin 2} (hx : x ≠ z) (hy : y ≠ z) : x = y := by ext; omega

/-- Every single-cell partial table on `Fin 2` agreeing with `L` is a critical set for `L`. -/
theorem isCriticalSet_single_fin_two (L : LatinSquare (Fin 2)) (r₀ c₀ : Fin 2) :
    IsCriticalSet (fun r c ↦ if r = r₀ ∧ c = c₀ then some (L r₀ c₀) else none) L := by
  rw [isCriticalSet_iff, isDefiningSet_iff_partialExtends]
  refine ⟨⟨fun r c s h ↦ ?_, fun L' hExt ↦ ?_⟩, fun r c hrc ↦ ?_⟩
  · dsimp only at h; split_ifs at h with hrc; rw [hrc.1, hrc.2, Option.some.inj h]
  · have h0 : L' r₀ c₀ = L r₀ c₀ := hExt r₀ c₀ (L r₀ c₀) (by simp)
    have hrow : ∀ c : Fin 2, L' r₀ c = L r₀ c := fun c ↦ by
      by_cases hc : c = c₀
      · exact hc ▸ h0
      · exact fin2_eq_of_ne (fun heq ↦ hc (L'.row_injective r₀ (heq.trans h0.symm)))
          (fun heq ↦ hc (L.row_injective r₀ heq))
    refine ext fun r c ↦ ?_
    by_cases hr : r = r₀
    · exact hr ▸ hrow c
    · have hcol : L' r c₀ = L r c₀ :=
        fin2_eq_of_ne (fun heq ↦ hr (L'.col_injective c₀ (heq.trans h0.symm)))
          (fun heq ↦ hr (L.col_injective c₀ heq))
      by_cases hc : c = c₀
      · exact hc ▸ hcol
      · exact fin2_eq_of_ne (fun heq ↦ hc (L'.row_injective r (heq.trans hcol.symm)))
          (fun heq ↦ hc (L.row_injective r heq))
  · split_ifs at hrc with hrcc
    · rcases hrcc with ⟨rfl, rfl⟩
      let L' : LatinSquare (Fin 2) :=
        L.isotopicMap (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) (Equiv.swap 0 1)
      refine ⟨L', fun heq ↦ ?_, fun u v s hs ↦ ?_⟩
      · have h0 : L' r c = L r c := congrFun (congrFun (congrArg LatinSquare.toFun heq) r) c
        simp only [L', isotopicMap_apply, Equiv.refl_symm, Equiv.refl_apply] at h0
        exact (by decide : ∀ x : Fin 2, Equiv.swap (0 : Fin 2) 1 x ≠ x) (L r c) h0
      · simp only [eraseCell_apply] at hs; split_ifs at hs
    · simp at hrc

/-- Every Latin square of order `2` has smallest critical-set size `1`. -/
theorem scs_fin_two (L : LatinSquare (Fin 2)) : L.scs = 1 := by
  have h1 : 1 ≤ L.scs := one_le_scs_of_nontrivial L
  have hle : L.scs ≤ 1 :=
    (scs_le_filledCellCount_of_isCriticalSet (isCriticalSet_single_fin_two L 0 0)).trans_eq
      (filledCellCount_single 0 0 (L 0 0))
  omega

/-- The minimum critical-set size over Latin squares of order `2` is `1`. -/
theorem scsOrder_two : scsOrder 2 = 1 := by
  obtain ⟨L, hL⟩ := exists_latinSquare_scs_eq_scsOrder 2; rw [← hL, scs_fin_two L]

/-- Concrete `2`-cell partial array `{(0, 0) ↦ 0, (2, 2) ↦ 1}` on `Fin 3`. -/
def criticalWitnessFinThree : Fin 3 → Fin 3 → Option (Fin 3) :=
  fun r c ↦ if r = 0 ∧ c = 0 then some 0 else if r = 2 ∧ c = 2 then some 1 else none

/-- Definitional unfolding of `LatinSquare.criticalWitnessFinThree`. -/
lemma criticalWitnessFinThree_def :
    criticalWitnessFinThree =
      fun r c ↦ if r = 0 ∧ c = 0 then some 0 else if r = 2 ∧ c = 2 then some 1 else none := rfl

/-- Evaluating `criticalWitnessFinThree` at `(r, c)`. -/
@[simp, grind =]
lemma criticalWitnessFinThree_apply (r c : Fin 3) :
    criticalWitnessFinThree r c =
      if r = 0 ∧ c = 0 then some 0 else if r = 2 ∧ c = 2 then some 1 else none := rfl

/-- `criticalWitnessFinThree` has exactly `2` filled cells. -/
theorem filledCellCount_criticalWitnessFinThree :
    filledCellCount criticalWitnessFinThree = 2 := by decide

private lemma fin3_eq_of_ne {x y a b : Fin 3} (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) : x = y := by ext; omega

private lemma fin3_row_col_step (L' : LatinSquare (Fin 3)) {r c a b s c' r' : Fin 3}
    (h1 : L' r c' = a) (h2 : L' r' c = b) (hc : c ≠ c') (hr : r ≠ r')
    (hab : a ≠ b) (hsa : s ≠ a) (hsb : s ≠ b) : L' r c = s :=
  fin3_eq_of_ne hab (fun h ↦ hc (L'.row_injective r (h.trans h1.symm)))
    (fun h ↦ hr (L'.col_injective c (h.trans h2.symm))) hsa hsb

private lemma fin3_row_step (L' : LatinSquare (Fin 3)) {r c c₁ c₂ a b s : Fin 3}
    (h1 : L' r c₁ = a) (h2 : L' r c₂ = b) (hc₁ : c ≠ c₁) (hc₂ : c ≠ c₂)
    (hab : a ≠ b) (hsa : s ≠ a) (hsb : s ≠ b) : L' r c = s :=
  fin3_eq_of_ne hab (fun h ↦ hc₁ (L'.row_injective r (h.trans h1.symm)))
    (fun h ↦ hc₂ (L'.row_injective r (h.trans h2.symm))) hsa hsb

private lemma fin3_col_step (L' : LatinSquare (Fin 3)) {r r₁ r₂ c a b s : Fin 3}
    (h1 : L' r₁ c = a) (h2 : L' r₂ c = b) (hr₁ : r ≠ r₁) (hr₂ : r ≠ r₂)
    (hab : a ≠ b) (hsa : s ≠ a) (hsb : s ≠ b) : L' r c = s :=
  fin3_eq_of_ne hab (fun h ↦ hr₁ (L'.col_injective c (h.trans h1.symm)))
    (fun h ↦ hr₂ (L'.col_injective c (h.trans h2.symm))) hsa hsb

/-- `criticalWitnessFinThree` is a critical set for `LatinSquare.add (Fin 3)`. -/
theorem isCriticalSet_criticalWitnessFinThree :
    IsCriticalSet criticalWitnessFinThree (LatinSquare.add (Fin 3)) := by
  rw [isCriticalSet_iff, isDefiningSet_iff_partialExtends]
  refine ⟨⟨fun r c s h ↦ ?_, fun L' hExt ↦ ?_⟩, fun r c hrc ↦ ?_⟩
  · simp only [criticalWitnessFinThree_apply] at h; split_ifs at h with h1 h2
    · rw [h1.1, h1.2, ← Option.some.inj h]; rfl
    · rw [h2.1, h2.2, ← Option.some.inj h]; rfl
  · have h00 : L' 0 0 = 0 := hExt 0 0 0 (by decide)
    have h22 : L' 2 2 = 1 := hExt 2 2 1 (by decide)
    have h02 : L' 0 2 = 2 :=
      fin3_row_col_step L' h00 h22 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h01 : L' 0 1 = 1 :=
      fin3_row_step L' h00 h02 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h12 : L' 1 2 = 0 :=
      fin3_col_step L' h02 h22 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h20 : L' 2 0 = 2 :=
      fin3_row_col_step L' h22 h00 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h21 : L' 2 1 = 0 :=
      fin3_row_step L' h20 h22 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h10 : L' 1 0 = 1 :=
      fin3_col_step L' h00 h20 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h11 : L' 1 1 = 2 :=
      fin3_row_step L' h10 h12 (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ext fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_
    match i, j with
    | 0, 0 => exact h00 | 0, 1 => exact h01 | 0, 2 => exact h02
    | 1, 0 => exact h10 | 1, 1 => exact h11 | 1, 2 => exact h12
    | 2, 0 => exact h20 | 2, 1 => exact h21 | 2, 2 => exact h22
    | _ + 3, _ | _, _ + 3 => omega
  · simp only [criticalWitnessFinThree_apply] at hrc; split_ifs at hrc with h00 h22
    · rcases h00 with ⟨rfl, rfl⟩
      let L₁ := (LatinSquare.add (Fin 3)).isotopicMap (Equiv.swap 0 1) (Equiv.refl _) (Equiv.refl _)
      refine ⟨L₁, fun heq ↦ ?_, fun u v s hs ↦ ?_⟩
      · have hv := congrFun (congrFun (congrArg LatinSquare.toFun heq) 0) 0
        revert hv; simp [L₁, isotopicMap_apply, add_apply]
      · simp only [eraseCell_apply, criticalWitnessFinThree_apply] at hs
        by_cases h0 : u = 0 ∧ v = 0
        · simp [h0] at hs
        · by_cases h2 : u = 2 ∧ v = 2
          · simp only [h2] at hs; rw [← Option.some.inj hs, h2.1, h2.2]
            simp only [L₁, isotopicMap_apply, Equiv.symm_swap, Equiv.refl_symm,
              Equiv.refl_apply, add_apply]; decide
          · simp [h0, h2] at hs
    · rcases h22 with ⟨rfl, rfl⟩
      let L₂ := (LatinSquare.add (Fin 3)).isotopicMap (Equiv.swap 1 2) (Equiv.refl _) (Equiv.refl _)
      refine ⟨L₂, fun heq ↦ ?_, fun u v s hs ↦ ?_⟩
      · have hv := congrFun (congrFun (congrArg LatinSquare.toFun heq) 2) 2
        revert hv; simp [L₂, isotopicMap_apply, add_apply]
      · simp only [eraseCell_apply, criticalWitnessFinThree_apply] at hs
        by_cases h2 : u = 2 ∧ v = 2
        · simp [h2] at hs
        · by_cases h0 : u = 0 ∧ v = 0
          · simp only [h0] at hs; rw [← Option.some.inj hs, h0.1, h0.2]
            simp only [L₂, isotopicMap_apply, Equiv.symm_swap, Equiv.refl_symm,
              Equiv.refl_apply, add_apply]; decide
          · simp [h2, h0] at hs
    · simp at hrc

/-- `LatinSquare.add (Fin 3)` has smallest critical-set size `2`. -/
theorem scs_add_fin_three : (LatinSquare.add (Fin 3)).scs = 2 := by
  have hlo := two_le_scs_of_three_le_card (by simp) (LatinSquare.add (Fin 3))
  have hhi := (scs_le_filledCellCount_of_isCriticalSet
    isCriticalSet_criticalWitnessFinThree).trans_eq filledCellCount_criticalWitnessFinThree
  omega

/-- The minimum critical-set size over Latin squares of order `3` is `2`. -/
theorem scsOrder_three : scsOrder 3 = 2 := by
  refine le_antisymm ?_ ?_
  · exact (scsOrder_le_scs (LatinSquare.add (Fin 3))).trans_eq scs_add_fin_three
  · rw [le_scsOrder_iff]
    exact fun L ↦ two_le_scs_of_three_le_card (by simp) L

end SmallOrdersAndWitnesses

end LatinSquare
