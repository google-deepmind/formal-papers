module

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Latin Trades, Intercalate Blocks, and Circulant Base Rows

Foundational combinatorics of partial array shapes and volumes, `I`-way and `k`-homogeneous Latin
trades, `|ι|`-intercalate blocks and partitions, and circulant base-row constructions under
standard Lean axioms.

## Main declarations

- `LatinTrade.partialShape`, `LatinTrade.partialShapeFinset`, `LatinTrade.partialVolume`,
  `LatinTrade.partialRowSymbols`, `LatinTrade.partialRowSymbolFinset`,
  `LatinTrade.partialColSymbols`, `LatinTrade.partialColSymbolFinset`: filled shape, volume, and
  row/column symbol sets.
- `LatinTrade.IsLatinTrade`, `LatinTrade.IsHomogeneousLatinTrade`,
  `LatinTrade.ExistsHomogeneousLatinTrade`, `LatinTrade.ExistsHomogeneousLatinTradeOn`: Latin trade
  predicates, transport, volume `k * |α|`, and degree bound `|ι| ≤ k`.
- `LatinTrade.restrictBlock`, `LatinTrade.IsIntercalateBlock`,
  `LatinTrade.IsLatinTrade.isIntercalateBlock_of_card`, `LatinTrade.HasIntercalatePartition`,
  `LatinTrade.HasIntercalatePartition.dvd_card`: `|ι|`-intercalate blocks and block partitions.
- `LatinTrade.circulantTrade`, `LatinTrade.isHomogeneousLatinTrade_circulantTrade`,
  `LatinTrade.not_isPartialLatinSquare_circulantTrade_of_missing_inj`,
  `LatinTrade.existsHomogeneousLatinTrade_two_of_consecSums`: circulant base-row criterion,
  sharpness counterexample, and consecutive-sums bitrades.
- `LatinTrade.intercalateFinThree`, `LatinTrade.hasIntercalatePartition_intercalateFinThree`,
  `LatinTrade.not_isIntercalateBlock_const_finThree`,
  `LatinTrade.not_existsHomogeneousLatinTrade_three_two_three`: finite witnesses.

## References

* Behrooz Bagheri Gh., Diane Donovan, E. S. Mahmoodian, *On the existence of 3-way k-homogeneous
  Latin trades*, arXiv:1207.1969 (2012) (source licensed under CC BY 3.0).
-/

public section

namespace LatinTrade

/-! ### Partial array shapes, volumes, and symbol sets -/

section PartialShapes
variable {α β γ : Type*}

/-- The filled domain (shape) `{(i, j) | (P i j).isSome}` of a partial array `P`. -/
@[expose] def partialShape (P : α → β → Option γ) : Set (α × β) := {p | (P p.1 p.2).isSome}

/-- Definitional unfolding of `partialShape`. -/
lemma partialShape_def (P : α → β → Option γ) : partialShape P = {p | (P p.1 p.2).isSome} := rfl

/-- Membership in `partialShape P` holds iff `(P p.1 p.2).isSome`. -/
@[simp, grind =] lemma mem_partialShape_iff {P : α → β → Option γ} {p : α × β} :
    p ∈ partialShape P ↔ (P p.1 p.2).isSome := Iff.rfl

/-- Finite filled domain `partialShapeFinset P` of a partial array `P` on finite index types. -/
@[expose] def partialShapeFinset [Fintype α] [Fintype β] (P : α → β → Option γ) : Finset (α × β) :=
  Finset.univ.filter fun p ↦ (P p.1 p.2).isSome

/-- Definitional unfolding of `partialShapeFinset`. -/
lemma partialShapeFinset_def [Fintype α] [Fintype β] (P : α → β → Option γ) :
    partialShapeFinset P = Finset.univ.filter fun p ↦ (P p.1 p.2).isSome := rfl

/-- Membership in `partialShapeFinset P` holds iff `(P p.1 p.2).isSome`. -/
@[simp, grind =] lemma mem_partialShapeFinset_iff [Fintype α] [Fintype β]
    {P : α → β → Option γ} {p : α × β} :
    p ∈ partialShapeFinset P ↔ (P p.1 p.2).isSome := by simp [partialShapeFinset_def]

/-- Coercion of `partialShapeFinset P` to `Set (α × β)` equals `partialShape P`. -/
@[simp, grind =] lemma coe_partialShapeFinset [Fintype α] [Fintype β] (P : α → β → Option γ) :
    (partialShapeFinset P : Set (α × β)) = partialShape P := by ext p; simp

/-- Volume (number of filled cells) `(partialShapeFinset P).card` of a partial array `P`. -/
@[expose] def partialVolume [Fintype α] [Fintype β] (P : α → β → Option γ) : ℕ :=
  (partialShapeFinset P).card

/-- Definitional unfolding of `partialVolume`. -/
lemma partialVolume_def [Fintype α] [Fintype β] (P : α → β → Option γ) :
    partialVolume P = (partialShapeFinset P).card := rfl

/-- The volume of a partial array `P` is at most `Fintype.card α * Fintype.card β`. -/
theorem partialVolume_le_card_mul [Fintype α] [Fintype β] (P : α → β → Option γ) :
    partialVolume P ≤ Fintype.card α * Fintype.card β := by
  rw [partialVolume_def, ← Fintype.card_prod]; exact Finset.card_le_univ (partialShapeFinset P)

/-- Row decomposition of `partialVolume`: sum over rows of filled-cell counts. -/
theorem partialVolume_eq_sum_row [Fintype α] [Fintype β] (P : α → β → Option γ) :
    partialVolume P = ∑ i : α, (Finset.univ.filter fun j ↦ (P i j).isSome).card := by
  rw [partialVolume_def, ← Finset.card_sigma]
  exact (Finset.card_equiv (Equiv.sigmaEquivProd α β) fun _ ↦ by simp).symm

/-- Column decomposition of `partialVolume`: sum over columns of filled-cell counts. -/
theorem partialVolume_eq_sum_col [Fintype α] [Fintype β] (P : α → β → Option γ) :
    partialVolume P = ∑ j : β, (Finset.univ.filter fun i ↦ (P i j).isSome).card := by
  rw [← partialVolume_eq_sum_row (fun j i ↦ P i j), partialVolume_def, partialVolume_def]
  exact Finset.card_equiv (Equiv.prodComm α β) fun _ ↦ by simp

/-- Set `{s | ∃ j, P i j = some s}` of symbols occurring in row `i` of a partial array `P`. -/
@[expose] def partialRowSymbols (P : α → β → Option γ) (i : α) : Set γ := {s | ∃ j, P i j = some s}

/-- Definitional unfolding of `partialRowSymbols`. -/
lemma partialRowSymbols_def (P : α → β → Option γ) (i : α) :
    partialRowSymbols P i = {s | ∃ j, P i j = some s} := rfl

/-- A symbol `s` belongs to `partialRowSymbols P i` iff `P i j = some s` for some `j`. -/
@[simp, grind =] lemma mem_partialRowSymbols_iff {P : α → β → Option γ} {i : α} {s : γ} :
    s ∈ partialRowSymbols P i ↔ ∃ j, P i j = some s := Iff.rfl

/-- `Finset` of symbols occurring in row `i` of a partial array `P`. -/
@[expose] def partialRowSymbolFinset [Fintype β] [DecidableEq γ]
    (P : α → β → Option γ) (i : α) : Finset γ := Finset.univ.biUnion fun j ↦ (P i j).toFinset

/-- Definitional unfolding of `partialRowSymbolFinset`. -/
lemma partialRowSymbolFinset_def [Fintype β] [DecidableEq γ] (P : α → β → Option γ) (i : α) :
    partialRowSymbolFinset P i = Finset.univ.biUnion fun j ↦ (P i j).toFinset := rfl

/-- Membership in `partialRowSymbolFinset P i` holds iff `P i j = some s` for some `j`. -/
@[simp, grind =] lemma mem_partialRowSymbolFinset_iff [Fintype β] [DecidableEq γ]
    {P : α → β → Option γ} {i : α} {s : γ} :
    s ∈ partialRowSymbolFinset P i ↔ ∃ j, P i j = some s := by simp [partialRowSymbolFinset_def]

/-- Coercion of `partialRowSymbolFinset P i` to `Set γ` equals `partialRowSymbols P i`. -/
@[simp, grind =] lemma coe_partialRowSymbolFinset [Fintype β] [DecidableEq γ]
    (P : α → β → Option γ) (i : α) :
    (partialRowSymbolFinset P i : Set γ) = partialRowSymbols P i := by ext s; simp

/-- In a partial Latin square `P`, `(partialRowSymbolFinset P i).card` equals the filled count of
row `i`. -/
theorem card_partialRowSymbolFinset [Fintype β] [DecidableEq γ]
    {P : α → β → Option γ} (hP : IsPartialLatinSquare P) (i : α) :
    (partialRowSymbolFinset P i).card = (Finset.univ.filter fun j ↦ (P i j).isSome).card := by
  symm; refine Finset.card_bij (fun j hj ↦ (P i j).get (Finset.mem_filter.mp hj).2)
    (fun j _ ↦ mem_partialRowSymbolFinset_iff.mpr ⟨j, (Option.some_get _).symm⟩)
    (fun j₁ _ j₂ _ heq ↦ (isPartialLatinSquare_iff.mp hP).1 i j₁ j₂ _ (Option.some_get _).symm
      (by rw [heq, Option.some_get]))
    (fun s hs ↦ let ⟨j, hj⟩ := mem_partialRowSymbolFinset_iff.mp hs
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Option.isSome_iff_exists.mpr ⟨s, hj⟩⟩,
        by simp [hj]⟩)

/-- Set `{s | ∃ i, P i j = some s}` of symbols occurring in column `j` of a partial array `P`. -/
@[expose] def partialColSymbols (P : α → β → Option γ) (j : β) : Set γ := {s | ∃ i, P i j = some s}

/-- Definitional unfolding of `partialColSymbols`. -/
lemma partialColSymbols_def (P : α → β → Option γ) (j : β) :
    partialColSymbols P j = {s | ∃ i, P i j = some s} := rfl

/-- A symbol `s` belongs to `partialColSymbols P j` iff `P i j = some s` for some `i`. -/
@[simp, grind =] lemma mem_partialColSymbols_iff {P : α → β → Option γ} {j : β} {s : γ} :
    s ∈ partialColSymbols P j ↔ ∃ i, P i j = some s := Iff.rfl

/-- `Finset` of symbols occurring in column `j` of a partial array `P`. -/
@[expose] def partialColSymbolFinset [Fintype α] [DecidableEq γ]
    (P : α → β → Option γ) (j : β) : Finset γ := Finset.univ.biUnion fun i ↦ (P i j).toFinset

/-- Definitional unfolding of `partialColSymbolFinset`. -/
lemma partialColSymbolFinset_def [Fintype α] [DecidableEq γ] (P : α → β → Option γ) (j : β) :
    partialColSymbolFinset P j = Finset.univ.biUnion fun i ↦ (P i j).toFinset := rfl

/-- Membership in `partialColSymbolFinset P j` holds iff `P i j = some s` for some `i`. -/
@[simp, grind =] lemma mem_partialColSymbolFinset_iff [Fintype α] [DecidableEq γ]
    {P : α → β → Option γ} {j : β} {s : γ} :
    s ∈ partialColSymbolFinset P j ↔ ∃ i, P i j = some s := by simp [partialColSymbolFinset_def]

/-- Coercion of `partialColSymbolFinset P j` to `Set γ` equals `partialColSymbols P j`. -/
@[simp, grind =] lemma coe_partialColSymbolFinset [Fintype α] [DecidableEq γ]
    (P : α → β → Option γ) (j : β) :
    (partialColSymbolFinset P j : Set γ) = partialColSymbols P j := by ext s; simp

/-- In a partial Latin square `P`, `(partialColSymbolFinset P j).card` equals the filled count of
column `j`. -/
theorem card_partialColSymbolFinset [Fintype α] [DecidableEq γ]
    {P : α → β → Option γ} (hP : IsPartialLatinSquare P) (j : β) :
    (partialColSymbolFinset P j).card = (Finset.univ.filter fun i ↦ (P i j).isSome).card :=
  card_partialRowSymbolFinset (P := fun b a ↦ P a b) ⟨hP.2, hP.1⟩ j

private lemma partialRowInj_comp_equiv {α' β' γ' : Type*} {P : α → β → Option γ}
    (h : ∀ r c₁ c₂ s, P r c₁ = some s → P r c₂ = some s → c₁ = c₂)
    (eα : α' ≃ α) (eβ : β' ≃ β) (eγ : γ ≃ γ') (r : α') (c₁ c₂ : β') (s : γ')
    (h₁ : (P (eα r) (eβ c₁)).map eγ = some s) (h₂ : (P (eα r) (eβ c₂)).map eγ = some s) :
    c₁ = c₂ := by
  obtain ⟨s₁, hs₁, hes₁⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨s₂, hs₂, hes₂⟩ := Option.map_eq_some_iff.mp h₂
  exact eβ.injective (h (eα r) (eβ c₁) (eβ c₂) s₁ hs₁ (eγ.injective (hes₁.trans hes₂.symm) ▸ hs₂))

/-- Transporting `IsPartialLatinSquare` along row, column, and symbol equivalences. -/
theorem isPartialLatinSquare_comp_equiv {α' β' γ' : Type*} {P : α → β → Option γ}
    (hP : IsPartialLatinSquare P) (eα : α' ≃ α) (eβ : β' ≃ β) (eγ : γ ≃ γ') :
    IsPartialLatinSquare (fun i j ↦ (P (eα i) (eβ j)).map eγ) :=
  ⟨partialRowInj_comp_equiv hP.1 eα eβ eγ,
    partialRowInj_comp_equiv (P := fun c r ↦ P r c) hP.2 eβ eα eγ⟩
end PartialShapes

/-! ### `I`-way and `k`-homogeneous Latin trades -/

/-- An `ι`-indexed family `T : ι → α → β → Option γ` is an `ι`-way Latin trade when each component
is a partial Latin square, all components share the same filled shape, distinct components disagree
on filled cells, and row and column symbol sets agree across components. -/
@[expose] def IsLatinTrade {ι α β γ : Type*} (T : ι → α → β → Option γ) : Prop :=
  (∀ r, IsPartialLatinSquare (T r)) ∧ (∀ r₁ r₂ i j, (T r₁ i j).isSome ↔ (T r₂ i j).isSome) ∧
    (∀ r₁ r₂, r₁ ≠ r₂ → ∀ i j s, T r₁ i j = some s → T r₂ i j ≠ some s) ∧
    (∀ r₁ r₂ i, partialRowSymbols (T r₁) i = partialRowSymbols (T r₂) i) ∧
    (∀ r₁ r₂ j, partialColSymbols (T r₁) j = partialColSymbols (T r₂) j)

/-- Characterization of `IsLatinTrade T` by its five defining conditions. -/
@[simp, grind =] lemma isLatinTrade_iff {ι α β γ : Type*} {T : ι → α → β → Option γ} :
    IsLatinTrade T ↔ (∀ r, IsPartialLatinSquare (T r)) ∧
      (∀ r₁ r₂ i j, (T r₁ i j).isSome ↔ (T r₂ i j).isSome) ∧
      (∀ r₁ r₂, r₁ ≠ r₂ → ∀ i j s, T r₁ i j = some s → T r₂ i j ≠ some s) ∧
      (∀ r₁ r₂ i, partialRowSymbols (T r₁) i = partialRowSymbols (T r₂) i) ∧
      (∀ r₁ r₂ j, partialColSymbols (T r₁) j = partialColSymbols (T r₂) j) := Iff.rfl

section IsLatinTradeAPI

variable {ι α β γ : Type*} {T : ι → α → β → Option γ}

/-- Every component `T r` of a Latin trade is a partial Latin square. -/
theorem IsLatinTrade.isPartialLatinSquare (hT : IsLatinTrade T) (r : ι) :
    IsPartialLatinSquare (T r) := hT.1 r

/-- All components of a Latin trade agree on which cells are filled. -/
theorem IsLatinTrade.isSome_iff (hT : IsLatinTrade T) (r₁ r₂ : ι) (i : α) (j : β) :
    (T r₁ i j).isSome ↔ (T r₂ i j).isSome := hT.2.1 r₁ r₂ i j

/-- Distinct components of a Latin trade disagree at every filled cell. -/
theorem IsLatinTrade.ne_of_ne (hT : IsLatinTrade T) {r₁ r₂ : ι} (hr : r₁ ≠ r₂)
    {i : α} {j : β} {s : γ} (hs : T r₁ i j = some s) : T r₂ i j ≠ some s :=
  hT.2.2.1 r₁ r₂ hr i j s hs

/-- All components of a Latin trade have the same symbol set in every row `i`. -/
theorem IsLatinTrade.partialRowSymbols_eq (hT : IsLatinTrade T) (r₁ r₂ : ι) (i : α) :
    partialRowSymbols (T r₁) i = partialRowSymbols (T r₂) i := hT.2.2.2.1 r₁ r₂ i

/-- All components of a Latin trade have the same symbol set in every column `j`. -/
theorem IsLatinTrade.partialColSymbols_eq (hT : IsLatinTrade T) (r₁ r₂ : ι) (j : β) :
    partialColSymbols (T r₁) j = partialColSymbols (T r₂) j := hT.2.2.2.2 r₁ r₂ j

/-- The completely empty `ι`-indexed family is a Latin trade. -/
theorem isLatinTrade_none : IsLatinTrade (fun (_ : ι) (_ : α) (_ : β) ↦ (none : Option γ)) :=
  ⟨fun _ ↦ isPartialLatinSquare_none, fun _ _ _ _ ↦ Iff.rfl, fun _ _ _ _ _ _ h ↦ (nomatch h),
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Any `ι`-indexed family on an empty index type `[IsEmpty ι]` is vacuously a Latin trade. -/
theorem isLatinTrade_of_isEmpty [IsEmpty ι] (T : ι → α → β → Option γ) : IsLatinTrade T :=
  ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩

/-- Restricting the component index along an injection preserves `IsLatinTrade`. -/
theorem IsLatinTrade.comp_injective {ι' : Type*} (hT : IsLatinTrade T) {f : ι' → ι}
    (hf : Function.Injective f) : IsLatinTrade (T ∘ f) :=
  ⟨fun r ↦ hT.1 (f r), fun r₁ r₂ i j ↦ hT.2.1 (f r₁) (f r₂) i j,
    fun _ _ hr ↦ hT.2.2.1 _ _ (hf.ne hr), fun r₁ r₂ i ↦ hT.2.2.2.1 (f r₁) (f r₂) i,
    fun r₁ r₂ j ↦ hT.2.2.2.2 (f r₁) (f r₂) j⟩

/-- Transporting a Latin trade along row, column, and symbol equivalences preserves
`IsLatinTrade`. -/
theorem IsLatinTrade.comp_equiv {α' β' γ' : Type*} (hT : IsLatinTrade T)
    (eα : α' ≃ α) (eβ : β' ≃ β) (eγ : γ ≃ γ') :
    IsLatinTrade (fun r i j ↦ (T r (eα i) (eβ j)).map eγ) := by
  have hrow : ∀ r i, partialRowSymbols (fun a b ↦ (T r (eα a) (eβ b)).map eγ) i =
      eγ '' partialRowSymbols (T r) (eα i) := fun r i ↦ by
    ext s'; simp [Option.map_eq_some_iff, eβ.exists_congr_left, ← eγ.eq_symm_apply]
  have hcol : ∀ r j, partialColSymbols (fun a b ↦ (T r (eα a) (eβ b)).map eγ) j =
      eγ '' partialColSymbols (T r) (eβ j) := fun r j ↦ by
    ext s'; simp [Option.map_eq_some_iff, eα.exists_congr_left, ← eγ.eq_symm_apply]
  refine ⟨fun r ↦ isPartialLatinSquare_comp_equiv (hT.1 r) eα eβ eγ,
    fun r₁ r₂ i j ↦ by simp only [Option.isSome_map]; exact hT.2.1 r₁ r₂ (eα i) (eβ j),
    fun r₁ r₂ hr i j s hs₁ hs₂ ↦ ?_,
    fun r₁ r₂ i ↦ by rw [hrow, hrow, hT.partialRowSymbols_eq],
    fun r₁ r₂ j ↦ by rw [hcol, hcol, hT.partialColSymbols_eq]⟩
  obtain ⟨s₁, h₁, he₁⟩ := Option.map_eq_some_iff.mp hs₁
  obtain ⟨s₂, h₂, he₂⟩ := Option.map_eq_some_iff.mp hs₂
  exact hT.2.2.1 r₁ r₂ hr (eα i) (eβ j) s₁ h₁ (eγ.injective (he₁.trans he₂.symm) ▸ h₂)

end IsLatinTradeAPI

/-- An `ι`-way Latin trade `T` on a finite carrier `α` is `k`-homogeneous when `k ≤ |α|` and, in
every component `T r`, every row, every column, and every symbol occurs in exactly `k` cells. -/
@[expose] def IsHomogeneousLatinTrade {ι α : Type*} [Fintype α] (k : ℕ)
    (T : ι → α → α → Option α) : Prop :=
  IsLatinTrade T ∧ k ≤ Fintype.card α ∧
    (∀ r i, (Finset.univ.filter fun j ↦ (T r i j).isSome).card = k) ∧
    (∀ r j, (Finset.univ.filter fun i ↦ (T r i j).isSome).card = k) ∧
    (∀ r s, (@Finset.filter (α × α) (fun p ↦ T r p.1 p.2 = some s)
      (Classical.decPred _) Finset.univ).card = k)

/-- Characterization of `IsHomogeneousLatinTrade k T` by Latin trade axioms and `k`-regularity. -/
@[simp, grind =] lemma isHomogeneousLatinTrade_iff {ι α : Type*} [Fintype α] {k : ℕ}
    {T : ι → α → α → Option α} :
    IsHomogeneousLatinTrade k T ↔ IsLatinTrade T ∧ k ≤ Fintype.card α ∧
      (∀ r i, (Finset.univ.filter fun j ↦ (T r i j).isSome).card = k) ∧
      (∀ r j, (Finset.univ.filter fun i ↦ (T r i j).isSome).card = k) ∧
      (∀ r s, (@Finset.filter (α × α) (fun p ↦ T r p.1 p.2 = some s)
        (Classical.decPred _) Finset.univ).card = k) := Iff.rfl

/-- Characterization of `IsHomogeneousLatinTrade k T` with explicit `[DecidableEq α]`. -/
lemma isHomogeneousLatinTrade_iff_decidableEq {ι α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {T : ι → α → α → Option α} :
    IsHomogeneousLatinTrade k T ↔ IsLatinTrade T ∧ k ≤ Fintype.card α ∧
      (∀ r i, (Finset.univ.filter fun j ↦ (T r i j).isSome).card = k) ∧
      (∀ r j, (Finset.univ.filter fun i ↦ (T r i j).isSome).card = k) ∧
      (∀ r s, (Finset.univ.filter fun p : α × α ↦ T r p.1 p.2 = some s).card = k) := by
  rw [isHomogeneousLatinTrade_iff]; convert Iff.rfl

section IsHomogeneousLatinTradeAPI

variable {ι α : Type*} [Fintype α] {k : ℕ} {T : ι → α → α → Option α}

/-- Every `k`-homogeneous Latin trade is a Latin trade. -/
theorem IsHomogeneousLatinTrade.isLatinTrade (hT : IsHomogeneousLatinTrade k T) :
    IsLatinTrade T := hT.1

/-- The homogeneity degree `k` cannot exceed `Fintype.card α`. -/
theorem IsHomogeneousLatinTrade.le_card (hT : IsHomogeneousLatinTrade k T) :
    k ≤ Fintype.card α := hT.2.1

/-- Every row `i` of every component `T r` contains `k` filled cells. -/
theorem IsHomogeneousLatinTrade.row_card (hT : IsHomogeneousLatinTrade k T) (r : ι) (i : α) :
    (Finset.univ.filter fun j ↦ (T r i j).isSome).card = k := hT.2.2.1 r i

/-- Every column `j` of every component `T r` contains `k` filled cells. -/
theorem IsHomogeneousLatinTrade.col_card (hT : IsHomogeneousLatinTrade k T) (r : ι) (j : α) :
    (Finset.univ.filter fun i ↦ (T r i j).isSome).card = k := hT.2.2.2.1 r j

/-- Every symbol `s` occurs in `k` cells of `T r` (classical filter). -/
theorem IsHomogeneousLatinTrade.sym_card_classical (hT : IsHomogeneousLatinTrade k T)
    (r : ι) (s : α) :
    (@Finset.filter (α × α) (fun p ↦ T r p.1 p.2 = some s)
      (Classical.decPred _) Finset.univ).card = k := hT.2.2.2.2 r s

/-- Every symbol `s` occurs in `k` cells of `T r`. -/
theorem IsHomogeneousLatinTrade.sym_card [DecidableEq α] (hT : IsHomogeneousLatinTrade k T)
    (r : ι) (s : α) :
    (Finset.univ.filter fun p : α × α ↦ T r p.1 p.2 = some s).card = k := by
  convert hT.sym_card_classical r s

/-- Every component of a `k`-homogeneous Latin trade on `α` has volume `k * Fintype.card α`. -/
theorem IsHomogeneousLatinTrade.volume_eq_mul (hT : IsHomogeneousLatinTrade k T) (r : ι) :
    partialVolume (T r) = k * Fintype.card α := by
  rw [partialVolume_eq_sum_row]; simp_rw [hT.row_card r]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- For `0 < k`, the number of components of a `k`-homogeneous Latin trade satisfies
`Fintype.card ι ≤ k`. -/
theorem IsHomogeneousLatinTrade.card_le_of_pos [Fintype ι] (hT : IsHomogeneousLatinTrade k T)
    (hk : 0 < k) : Fintype.card ι ≤ k := by
  classical
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨r₀⟩⟩
  · rw [Fintype.card_eq_zero]; exact Nat.zero_le k
  · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le hk hT.le_card)
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (hT.row_card r₀ i₀ ▸ hk)
    have hsome : ∀ r : ι, ∃ s : α, T r i₀ j₀ = some s := fun r ↦
      Option.isSome_iff_exists.mp
        ((hT.isLatinTrade.isSome_iff r₀ r i₀ j₀).mp (Finset.mem_filter.mp hj₀).2)
    let f : ι → α := fun r ↦ (hsome r).choose
    have hf_spec : ∀ r, T r i₀ j₀ = some (f r) := fun r ↦ (hsome r).choose_spec
    have hf_inj : Function.Injective f := fun r₁ r₂ heq ↦ by
      by_contra hne; exact hT.isLatinTrade.ne_of_ne hne (hf_spec r₁) (heq ▸ hf_spec r₂)
    have hf_mem : ∀ r : ι, f r ∈ partialRowSymbolFinset (T r₀) i₀ := fun r ↦
      mem_partialRowSymbolFinset_iff.mpr (mem_partialRowSymbols_iff.mp
        (hT.isLatinTrade.partialRowSymbols_eq r r₀ i₀ ▸
          mem_partialRowSymbols_iff.mpr ⟨j₀, hf_spec r⟩))
    calc Fintype.card ι = (Finset.univ : Finset ι).card := Finset.card_univ.symm
      _ ≤ (partialRowSymbolFinset (T r₀) i₀).card :=
        Finset.card_le_card_of_injOn f (fun r _ ↦ hf_mem r) (fun _ _ _ _ h ↦ hf_inj h)
      _ = (Finset.univ.filter fun j ↦ (T r₀ i₀ j).isSome).card :=
        card_partialRowSymbolFinset (hT.isLatinTrade.isPartialLatinSquare r₀) i₀
      _ = k := hT.row_card r₀ i₀

/-- The empty partial array family is a `0`-homogeneous Latin trade on any finite carrier `α`. -/
theorem isHomogeneousLatinTrade_none :
    IsHomogeneousLatinTrade 0 (fun (_ : ι) (_ : α) (_ : α) ↦ (none : Option α)) :=
  ⟨isLatinTrade_none, Nat.zero_le _, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ ↦ by simp [Finset.filter_false]⟩

/-- Any family on `[IsEmpty ι]` is `k`-homogeneous whenever `k ≤ Fintype.card α`. -/
theorem isHomogeneousLatinTrade_of_isEmpty [IsEmpty ι] (hk : k ≤ Fintype.card α)
    (T : ι → α → α → Option α) : IsHomogeneousLatinTrade k T :=
  ⟨isLatinTrade_of_isEmpty T, hk, isEmptyElim, isEmptyElim, isEmptyElim⟩

/-- Restricting the component index along an injection preserves `IsHomogeneousLatinTrade k`. -/
theorem IsHomogeneousLatinTrade.comp_injective {ι' : Type*}
    (hT : IsHomogeneousLatinTrade k T) {f : ι' → ι} (hf : Function.Injective f) :
    IsHomogeneousLatinTrade k (T ∘ f) :=
  ⟨hT.isLatinTrade.comp_injective hf, hT.le_card, fun r ↦ hT.row_card (f r),
    fun r ↦ hT.col_card (f r), fun r ↦ hT.sym_card_classical (f r)⟩

/-- Transporting a `k`-homogeneous Latin trade along row, column, and symbol equivalences
preserves `IsHomogeneousLatinTrade k`. -/
theorem IsHomogeneousLatinTrade.comp_equiv {β : Type*} [Fintype β]
    (hT : IsHomogeneousLatinTrade k T) (eR eC : β ≃ α) (eS : α ≃ β) :
    IsHomogeneousLatinTrade k (fun r i j ↦ (T r (eR i) (eC j)).map eS) := by
  refine ⟨hT.isLatinTrade.comp_equiv eR eC eS, Fintype.card_congr eR ▸ hT.le_card,
    fun r i ↦ ?_, fun r j ↦ ?_, fun r s ↦ ?_⟩
  · rw [← hT.row_card r (eR i)]; exact Finset.card_equiv eC fun _ ↦ by simp
  · rw [← hT.col_card r (eC j)]; exact Finset.card_equiv eR fun _ ↦ by simp
  · rw [← hT.sym_card_classical r (eS.symm s)]
    exact Finset.card_equiv (eR.prodCongr eC) fun p ↦ by
      simp [Option.map_eq_some_iff, ← eS.eq_symm_apply]

end IsHomogeneousLatinTradeAPI

/-- Existence of a `(μ, k, m)` homogeneous Latin trade on `Fin μ` components and `Fin m`. -/
@[expose] def ExistsHomogeneousLatinTrade (μ k m : ℕ) : Prop :=
  ∃ T : Fin μ → Fin m → Fin m → Option (Fin m), IsHomogeneousLatinTrade k T

/-- Characterization of `ExistsHomogeneousLatinTrade μ k m`. -/
@[simp, grind =] lemma existsHomogeneousLatinTrade_iff {μ k m : ℕ} :
    ExistsHomogeneousLatinTrade μ k m ↔
      ∃ T : Fin μ → Fin m → Fin m → Option (Fin m), IsHomogeneousLatinTrade k T := Iff.rfl

/-- Existence of a `k`-homogeneous `ι`-way Latin trade on an arbitrary finite carrier `α`. -/
@[expose] def ExistsHomogeneousLatinTradeOn (ι α : Type*) [Fintype α] (k : ℕ) : Prop :=
  ∃ T : ι → α → α → Option α, IsHomogeneousLatinTrade k T

/-- Characterization of `ExistsHomogeneousLatinTradeOn ι α k`. -/
@[simp, grind =] lemma existsHomogeneousLatinTradeOn_iff_exists {ι α : Type*} [Fintype α] {k : ℕ} :
    ExistsHomogeneousLatinTradeOn ι α k ↔
      ∃ T : ι → α → α → Option α, IsHomogeneousLatinTrade k T := Iff.rfl

/-- Monotonicity of `ExistsHomogeneousLatinTrade` in `μ' ≤ μ`. -/
theorem ExistsHomogeneousLatinTrade.of_le {μ' μ k m : ℕ} (hμ : μ' ≤ μ)
    (h : ExistsHomogeneousLatinTrade μ k m) : ExistsHomogeneousLatinTrade μ' k m :=
  let ⟨T, hT⟩ := h; ⟨T ∘ Fin.castLE hμ, hT.comp_injective (Fin.castLE_injective hμ)⟩

/-- For every `μ` and `m`, a `(μ, 0, m)` homogeneous Latin trade exists (the empty trade). -/
theorem isHomogeneousLatinTrade_zero (μ m : ℕ) : ExistsHomogeneousLatinTrade μ 0 m :=
  ⟨fun _ _ _ ↦ none, isHomogeneousLatinTrade_none⟩

/-- For `0 < k`, existence of a `(μ, k, m)` Latin trade implies `μ ≤ k`. -/
theorem ExistsHomogeneousLatinTrade.le_of_pos {μ k m : ℕ} (hk : 0 < k)
    (h : ExistsHomogeneousLatinTrade μ k m) : μ ≤ k :=
  let ⟨_, hT⟩ := h; by simpa using hT.card_le_of_pos hk

/-- Transporting `ExistsHomogeneousLatinTradeOn ι α k` to `ExistsHomogeneousLatinTrade μ k m`. -/
theorem existsHomogeneousLatinTrade_of_card_eq {ι α : Type*} [Fintype ι] [Fintype α]
    {μ k m : ℕ} (hι : Fintype.card ι = μ) (hα : Fintype.card α = m)
    (h : ExistsHomogeneousLatinTradeOn ι α k) : ExistsHomogeneousLatinTrade μ k m := by
  obtain ⟨T, hT⟩ := h
  let eι := (Fintype.equivFinOfCardEq hι).symm; let eα := (Fintype.equivFinOfCardEq hα).symm
  exact ⟨fun r i j ↦ (T (eι r) (eα i) (eα j)).map eα.symm,
    (hT.comp_equiv eα eα eα.symm).comp_injective eι.injective⟩

/-- `ExistsHomogeneousLatinTradeOn ι α k` holds iff `ExistsHomogeneousLatinTrade` holds for the
cardinalities `Fintype.card ι` and `Fintype.card α`. -/
theorem existsHomogeneousLatinTradeOn_iff {ι α : Type*} [Fintype ι] [Fintype α] {k : ℕ} :
    ExistsHomogeneousLatinTradeOn ι α k ↔
      ExistsHomogeneousLatinTrade (Fintype.card ι) k (Fintype.card α) :=
  ⟨existsHomogeneousLatinTrade_of_card_eq rfl rfl, fun ⟨T, hT⟩ ↦
    let eι := Fintype.equivFin ι; let eα := Fintype.equivFin α
    ⟨fun r i j ↦ (T (eι r) (eα i) (eα j)).map eα.symm,
      (hT.comp_equiv eα eα eα.symm).comp_injective eι.injective⟩⟩

/-- Any concrete `k`-homogeneous Latin trade on finite `ι` and `α` yields
`ExistsHomogeneousLatinTrade μ k m` whenever `Fintype.card ι = μ` and `Fintype.card α = m`. -/
theorem IsHomogeneousLatinTrade.existsHomogeneousLatinTrade {ι α : Type*} [Fintype ι] [Fintype α]
    {μ k m : ℕ} {T : ι → α → α → Option α} (hT : IsHomogeneousLatinTrade k T)
    (hι : Fintype.card ι = μ) (hα : Fintype.card α = m) : ExistsHomogeneousLatinTrade μ k m :=
  existsHomogeneousLatinTrade_of_card_eq hι hα ⟨T, hT⟩

/-! ### Intercalate subarray restrictions, intercalate blocks, and partitions -/

/-- Restriction of `T : ι → α → α → Option α` to `R × C` with symbols in `S`. -/
@[expose] noncomputable def restrictBlock {ι α : Type*} (T : ι → α → α → Option α)
    (R C S : Finset α) : ι → R → C → Option S :=
  fun r i j ↦ (T r i.val j.val).bind fun s ↦
    @dite (Option S) (s ∈ S) (Classical.propDecidable _) (fun hs ↦ some ⟨s, hs⟩) (fun _ ↦ none)

/-- Definitional unfolding of `restrictBlock`. -/
lemma restrictBlock_def {ι α : Type*} (T : ι → α → α → Option α) (R C S : Finset α) :
    restrictBlock T R C S = fun r i j ↦ (T r i.val j.val).bind fun s ↦
      @dite (Option S) (s ∈ S) (Classical.propDecidable _)
        (fun hs ↦ some ⟨s, hs⟩) (fun _ ↦ none) := rfl

/-- Evaluating `restrictBlock T R C S r i j` yields `some s` iff `T r i.1 j.1 = some s.1`. -/
@[simp, grind =] lemma restrictBlock_eq_some_iff {ι α : Type*} {T : ι → α → α → Option α}
    {R C S : Finset α} {r : ι} {i : R} {j : C} {s : S} :
    restrictBlock T R C S r i j = some s ↔ T r i.val j.val = some s.val := by
  dsimp only [restrictBlock_def]; rw [Option.bind_eq_some_iff]
  refine ⟨fun ⟨x, hx, hd⟩ ↦ ?_, fun h ↦ ⟨s.val, h, dite_eq_left_of_eq_true (eq_true s.property)⟩⟩
  split_ifs at hd with hmem; simp only [Option.some.injEq] at hd; exact congrArg (·.val) hd ▸ hx

/-- A cell `(i, j) ∈ R × C` is filled in `restrictBlock T R C S r` iff `T r i.1 j.1 = some s` for
some `s ∈ S`. -/
@[simp, grind =] lemma restrictBlock_isSome_iff {ι α : Type*} {T : ι → α → α → Option α}
    {R C S : Finset α} {r : ι} {i : R} {j : C} :
    (restrictBlock T R C S r i j).isSome ↔ ∃ s ∈ S, T r i.val j.val = some s := by
  rw [Option.isSome_iff_exists]; exact ⟨fun ⟨s, hs⟩ ↦ ⟨s.val, s.property,
      restrictBlock_eq_some_iff.mp hs⟩,
    fun ⟨s, hs, heq⟩ ↦ ⟨⟨s, hs⟩, restrictBlock_eq_some_iff.mpr heq⟩⟩

/-- A triple `(R, C, S)` of `Finset α` is a `|ι|`-intercalate block for `T : ι → α → α → Option α`
when `|R| = |C| = |S| = |ι|`, every cell in `R × C` carries a symbol in `S`, and
`restrictBlock T R C S : ι → R → C → Option S` is an `ι`-way Latin trade. -/
@[expose] def IsIntercalateBlock {ι α : Type*} [Fintype ι] (T : ι → α → α → Option α)
    (R C S : Finset α) : Prop :=
  R.card = Fintype.card ι ∧ C.card = Fintype.card ι ∧ S.card = Fintype.card ι ∧
    (∀ r, ∀ i ∈ R, ∀ j ∈ C, ∃ s ∈ S, T r i j = some s) ∧ IsLatinTrade (restrictBlock T R C S)

/-- Characterization of `IsIntercalateBlock T R C S`. -/
@[simp, grind =] lemma isIntercalateBlock_iff {ι α : Type*} [Fintype ι]
    {T : ι → α → α → Option α} {R C S : Finset α} : IsIntercalateBlock T R C S ↔
      R.card = Fintype.card ι ∧ C.card = Fintype.card ι ∧ S.card = Fintype.card ι ∧
        (∀ r, ∀ i ∈ R, ∀ j ∈ C, ∃ s ∈ S, T r i j = some s) ∧
        IsLatinTrade (restrictBlock T R C S) := Iff.rfl

/-- Row cardinality `|R| = |ι|` of an intercalate block. -/
theorem IsIntercalateBlock.card_row {ι α : Type*} [Fintype ι] {T : ι → α → α → Option α}
    {R C S : Finset α} (h : IsIntercalateBlock T R C S) : R.card = Fintype.card ι := h.1

/-- Column cardinality `|C| = |ι|` of an intercalate block. -/
theorem IsIntercalateBlock.card_col {ι α : Type*} [Fintype ι] {T : ι → α → α → Option α}
    {R C S : Finset α} (h : IsIntercalateBlock T R C S) : C.card = Fintype.card ι := h.2.1

/-- Symbol cardinality `|S| = |ι|` of an intercalate block. -/
theorem IsIntercalateBlock.card_sym {ι α : Type*} [Fintype ι] {T : ι → α → α → Option α}
    {R C S : Finset α} (h : IsIntercalateBlock T R C S) : S.card = Fintype.card ι := h.2.2.1

/-- Every cell `(i, j) ∈ R × C` of an intercalate block carries a symbol in `S`. -/
theorem IsIntercalateBlock.exists_mem_eq_some {ι α : Type*} [Fintype ι]
    {T : ι → α → α → Option α} {R C S : Finset α} (h : IsIntercalateBlock T R C S)
    (r : ι) {i : α} (hi : i ∈ R) {j : α} (hj : j ∈ C) : ∃ s ∈ S, T r i j = some s :=
  h.2.2.2.1 r i hi j hj

/-- The subarray restriction `restrictBlock T R C S` of an intercalate block is a Latin trade. -/
theorem IsIntercalateBlock.isLatinTrade_restrictBlock {ι α : Type*} [Fintype ι]
    {T : ι → α → α → Option α} {R C S : Finset α} (h : IsIntercalateBlock T R C S) :
    IsLatinTrade (restrictBlock T R C S) := h.2.2.2.2

private lemma partialRowSymbols_eq_univ_of_card {α β γ : Type*} [Fintype β] [Fintype γ]
    {P : α → β → Option γ} (hP : IsPartialLatinSquare P) (hcard : Fintype.card β = Fintype.card γ)
    (i : α) (hsome : ∀ j, (P i j).isSome) : partialRowSymbols P i = Set.univ := by
  let f : β → γ := fun j ↦ (P i j).get (hsome j)
  have hf_eq : ∀ j, P i j = some (f j) := fun j ↦ (Option.some_get (hsome j)).symm
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
    (isPartialLatinSquare_iff.mp hP).1 i j₁ j₂ (f j₁) (hf_eq j₁) (h ▸ hf_eq j₂)
  have hf_surj := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩).2
  exact Set.eq_univ_of_forall fun s ↦
    let ⟨j, hj⟩ := hf_surj s; ⟨j, (hf_eq j).trans (congrArg some hj)⟩

/-- If `T` is an `ι`-way Latin trade, `|R| = |C| = |S| = |ι|`, and every cell in `R × C` carries a
symbol in `S`, then `(R, C, S)` is an intercalate block for `T`. -/
theorem IsLatinTrade.isIntercalateBlock_of_card {ι α : Type*} [Fintype ι]
    {T : ι → α → α → Option α} (hT : IsLatinTrade T) {R C S : Finset α}
    (hR : R.card = Fintype.card ι) (hC : C.card = Fintype.card ι) (hS : S.card = Fintype.card ι)
    (hfill : ∀ r, ∀ i ∈ R, ∀ j ∈ C, ∃ s ∈ S, T r i j = some s) : IsIntercalateBlock T R C S := by
  have hpart : ∀ r, IsPartialLatinSquare (restrictBlock T R C S r) := fun r ↦
    ⟨fun i j₁ j₂ s h₁ h₂ ↦ Subtype.ext ((hT.isPartialLatinSquare r).1 i.val j₁.val j₂.val s.val
        (restrictBlock_eq_some_iff.mp h₁) (restrictBlock_eq_some_iff.mp h₂)),
      fun j i₁ i₂ s h₁ h₂ ↦ Subtype.ext ((hT.isPartialLatinSquare r).2 j.val i₁.val i₂.val s.val
        (restrictBlock_eq_some_iff.mp h₁) (restrictBlock_eq_some_iff.mp h₂))⟩
  have hsome : ∀ r (i : R) (j : C), (restrictBlock T R C S r i j).isSome := fun r i j ↦
    restrictBlock_isSome_iff.mpr (hfill r i.val i.property j.val j.property)
  have hrow : ∀ r i, partialRowSymbols (restrictBlock T R C S r) i = Set.univ := fun r i ↦
    partialRowSymbols_eq_univ_of_card (hpart r) (by simp [hC, hS]) i (hsome r i)
  have hcol : ∀ r j, partialColSymbols (restrictBlock T R C S r) j = Set.univ := fun r j ↦
    partialRowSymbols_eq_univ_of_card (P := fun b a ↦ restrictBlock T R C S r a b)
      ⟨(hpart r).2, (hpart r).1⟩ (by simp [hR, hS]) j (fun i ↦ hsome r i j)
  exact ⟨hR, hC, hS, hfill, hpart, fun r₁ r₂ i j ↦ ⟨fun _ ↦ hsome r₂ i j, fun _ ↦ hsome r₁ i j⟩,
    fun r₁ r₂ hr i j s h₁ h₂ ↦
      hT.ne_of_ne hr (restrictBlock_eq_some_iff.mp h₁) (restrictBlock_eq_some_iff.mp h₂),
    fun r₁ r₂ i ↦ (hrow r₁ i).trans (hrow r₂ i).symm,
    fun r₁ r₂ j ↦ (hcol r₁ j).trans (hcol r₂ j).symm⟩

/-- An `ι`-way partial array family `T` on `α` admits an intercalate partition when `α` partitions
into `q` disjoint row, column, and symbol blocks `(R b, C b, S b)`, each a `|ι|`-intercalate block
for `T`, covering exactly the filled domain of `T`. -/
@[expose] def HasIntercalatePartition {ι α : Type*} [Fintype ι]
    (T : ι → α → α → Option α) : Prop :=
  ∃ (q : ℕ) (R C S : Fin q → Finset α),
    Pairwise (fun a b ↦ Disjoint (R a) (R b)) ∧ Pairwise (fun a b ↦ Disjoint (C a) (C b)) ∧
    Pairwise (fun a b ↦ Disjoint (S a) (S b)) ∧ (∀ i : α, ∃ b, i ∈ R b) ∧
    (∀ j : α, ∃ b, j ∈ C b) ∧ (∀ s : α, ∃ b, s ∈ S b) ∧
    (∀ b, IsIntercalateBlock T (R b) (C b) (S b)) ∧
    (∀ r i j, (T r i j).isSome ↔ ∃ b, i ∈ R b ∧ j ∈ C b)

/-- Characterization of `HasIntercalatePartition T`. -/
@[simp, grind =] lemma hasIntercalatePartition_iff {ι α : Type*} [Fintype ι]
    {T : ι → α → α → Option α} : HasIntercalatePartition T ↔
      ∃ (q : ℕ) (R C S : Fin q → Finset α),
        Pairwise (fun a b ↦ Disjoint (R a) (R b)) ∧ Pairwise (fun a b ↦ Disjoint (C a) (C b)) ∧
        Pairwise (fun a b ↦ Disjoint (S a) (S b)) ∧ (∀ i : α, ∃ b, i ∈ R b) ∧
        (∀ j : α, ∃ b, j ∈ C b) ∧ (∀ s : α, ∃ b, s ∈ S b) ∧
        (∀ b, IsIntercalateBlock T (R b) (C b) (S b)) ∧
        (∀ r i j, (T r i j).isSome ↔ ∃ b, i ∈ R b ∧ j ∈ C b) := Iff.rfl

/-- If `T : ι → α → α → Option α` on finite `α` admits an intercalate partition, `|ι| ∣ |α|`. -/
theorem HasIntercalatePartition.dvd_card {ι α : Type*} [Fintype ι] [Fintype α]
    {T : ι → α → α → Option α} (h : HasIntercalatePartition T) :
    Fintype.card ι ∣ Fintype.card α := by
  classical
  obtain ⟨q, R, _, _, hdR, _, _, hcR, _, _, hblk, _⟩ := h
  have huniv : (Finset.univ : Finset α) = Finset.univ.biUnion R := by ext i; simpa using hcR i
  refine ⟨q, ?_⟩; rw [← Finset.card_univ, huniv, Finset.card_biUnion (fun _ _ _ _ hne ↦ hdR hne)]
  simp_rw [(hblk _).card_row]; simp [mul_comm]

/-! ### Circulant base-row trades and consecutive-sums bitrades -/

/-- The circulant partial array family `T^circ(col, sym)` on `ZMod m` associated with column
offsets `col : Fin k → ZMod m` and base-row symbols `sym : Fin μ → Fin k → ZMod m`. -/
@[expose] def circulantTrade {μ k m : ℕ} (col : Fin k → ZMod m) (sym : Fin μ → Fin k → ZMod m) :
    Fin μ → ZMod m → ZMod m → Option (ZMod m) :=
  fun r i j ↦ ((List.finRange k).find? fun l ↦ decide (col l + i = j)).map fun l ↦ sym r l + i

/-- Definitional unfolding of `circulantTrade`. -/
lemma circulantTrade_def {μ k m : ℕ} (col : Fin k → ZMod m) (sym : Fin μ → Fin k → ZMod m) :
    circulantTrade col sym = fun r i j ↦
      ((List.finRange k).find? fun l ↦ decide (col l + i = j)).map fun l ↦ sym r l + i := rfl

/-- If `circulantTrade col sym r i j = some s`, then `col l + i = j` and `sym r l + i = s`. -/
lemma circulantTrade_eq_some_imp {μ k m : ℕ} {col : Fin k → ZMod m}
    {sym : Fin μ → Fin k → ZMod m} {r : Fin μ} {i j s : ZMod m}
    (h : circulantTrade col sym r i j = some s) :
    ∃ l : Fin k, col l + i = j ∧ sym r l + i = s := by
  rw [circulantTrade_def] at h; obtain ⟨l, hl, hls⟩ := Option.map_eq_some_iff.mp h
  exact ⟨l, of_decide_eq_true (List.find?_some (p := fun l' ↦ decide (col l' + i = j)) hl), hls⟩

/-- A cell `(i, j)` is filled in `circulantTrade col sym r` iff `j = col l + i` for some `l`. -/
lemma circulantTrade_isSome_iff {μ k m : ℕ} {col : Fin k → ZMod m}
    {sym : Fin μ → Fin k → ZMod m} {r : Fin μ} {i j : ZMod m} :
    (circulantTrade col sym r i j).isSome ↔ ∃ l : Fin k, col l + i = j := by
  refine ⟨fun h ↦ let ⟨_, hs⟩ := Option.isSome_iff_exists.mp h
    let ⟨l, hl, _⟩ := circulantTrade_eq_some_imp hs; ⟨l, hl⟩, fun ⟨l, hl⟩ ↦ ?_⟩
  rw [circulantTrade_def, Option.isSome_map, List.find?_isSome]
  exact ⟨l, List.mem_finRange l, decide_eq_true hl⟩

/-- When `col` is injective, `circulantTrade col sym r i (col l + i) = some (sym r l + i)`. -/
@[simp] lemma circulantTrade_apply_add {μ k m : ℕ} {col : Fin k → ZMod m}
    (hcol : Function.Injective col) (sym : Fin μ → Fin k → ZMod m) (r : Fin μ) (i : ZMod m)
    (l : Fin k) : circulantTrade col sym r i (col l + i) = some (sym r l + i) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (circulantTrade_isSome_iff.mpr ⟨l, rfl⟩)
  obtain ⟨l', hl', hls⟩ := circulantTrade_eq_some_imp hs
  rw [hs, ← hls, hcol (add_right_cancel hl')]

/-- When `col` is injective, `circulantTrade col sym r i j = some s` iff `col l + i = j` and
`sym r l + i = s` for some `l`. -/
lemma circulantTrade_eq_some_iff {μ k m : ℕ} {col : Fin k → ZMod m}
    (hcol : Function.Injective col) {sym : Fin μ → Fin k → ZMod m} {r : Fin μ} {i j s : ZMod m} :
    circulantTrade col sym r i j = some s ↔ ∃ l : Fin k, col l + i = j ∧ sym r l + i = s :=
  ⟨circulantTrade_eq_some_imp,
    fun ⟨l, hcl, hsl⟩ ↦ hcl ▸ hsl ▸ circulantTrade_apply_add hcol sym r i l⟩

private lemma injective_of_range_eq_fin {k : ℕ} {α : Type*} {f g : Fin k → α}
    (hrng : Set.range f = Set.range g) (hg : Function.Injective g) : Function.Injective f := by
  classical
  have himg : Finset.univ.image f = Finset.univ.image g := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact Set.ext_iff.mp hrng x
  have hcard : (Finset.univ.image f).card = (Finset.univ : Finset (Fin k)).card := by
    rw [himg, Finset.card_image_of_injective Finset.univ hg]
  exact fun l₁ l₂ h ↦ Finset.card_image_iff.mp hcard (Finset.mem_univ l₁) (Finset.mem_univ l₂) h

/-- Vacuous `k`-homogeneous `0`-way circulant Latin trade for injective `col : Fin k → ZMod m`. -/
theorem isHomogeneousLatinTrade_circulantTrade_zero {k m : ℕ} [NeZero m]
    {col : Fin k → ZMod m} (hcol : Function.Injective col) (sym : Fin 0 → Fin k → ZMod m) :
    IsHomogeneousLatinTrade k (circulantTrade col sym) :=
  isHomogeneousLatinTrade_of_isEmpty
    (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective col hcol)
    (circulantTrade col sym)

/-- **Circulant Base-Row Criterion**: for `m ≥ 1` and a base index `r₀ : Fin μ`, if `col` is
injective, rows of `sym` are pairwise distinct columnwise, `sym r₀` and `l ↦ sym r₀ l - col l`
are injective, and every component `r` has the same symbol image and difference image as `r₀`,
then `circulantTrade col sym` is a `k`-homogeneous `Fin μ`-way Latin trade on `ZMod m`. -/
theorem isHomogeneousLatinTrade_circulantTrade {μ k m : ℕ} [NeZero m] (r₀ : Fin μ)
    {col : Fin k → ZMod m} {sym : Fin μ → Fin k → ZMod m}
    (hcol : Function.Injective col) (hdisj : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ l, sym r₁ l ≠ sym r₂ l)
    (hsym₀ : Function.Injective (sym r₀)) (hdiff₀ : Function.Injective fun l ↦ sym r₀ l - col l)
    (hsym_range : ∀ r, Set.range (sym r) = Set.range (sym r₀))
    (hdiff_range : ∀ r, Set.range (fun l ↦ sym r l - col l) =
      Set.range (fun l ↦ sym r₀ l - col l)) :
    IsHomogeneousLatinTrade k (circulantTrade col sym) := by
  have hsym : ∀ r, Function.Injective (sym r) := fun r ↦
    injective_of_range_eq_fin (hsym_range r) hsym₀
  have hdiff : ∀ r, Function.Injective (fun l ↦ sym r l - col l) := fun r ↦
    injective_of_range_eq_fin (hdiff_range r) hdiff₀
  rw [isHomogeneousLatinTrade_iff_decidableEq]
  refine ⟨⟨fun r ↦ ?_, fun _ _ _ _ ↦ by simp only [circulantTrade_isSome_iff],
      fun r₁ r₂ hr i j s hs₁ hs₂ ↦ ?_, fun r₁ r₂ i ↦ ?_, fun r₁ r₂ j ↦ ?_⟩,
    by simpa [Fintype.card_fin] using Fintype.card_le_of_injective col hcol,
    fun r i ↦ ?_, fun r j ↦ ?_, fun r s ↦ ?_⟩
  · refine ⟨fun i j₁ j₂ s h₁ h₂ ↦ ?_, fun j i₁ i₂ s h₁ h₂ ↦ ?_⟩
    · obtain ⟨l₁, hl₁, hs₁⟩ := (circulantTrade_eq_some_iff hcol).mp h₁
      obtain ⟨l₂, hl₂, hs₂⟩ := (circulantTrade_eq_some_iff hcol).mp h₂
      rw [← hl₁, ← hl₂, hsym r (add_right_cancel (hs₁.trans hs₂.symm))]
    · obtain ⟨l₁, hl₁, hs₁⟩ := (circulantTrade_eq_some_iff hcol).mp h₁
      obtain ⟨l₂, hl₂, hs₂⟩ := (circulantTrade_eq_some_iff hcol).mp h₂
      rw [eq_sub_of_add_eq' hl₁, eq_sub_of_add_eq' hl₂, hdiff r
        ((by rw [← hs₁, ← hl₁]; ring : sym r l₁ - col l₁ = s - j).trans
          (by rw [← hs₂, ← hl₂]; ring : sym r l₂ - col l₂ = s - j).symm)]
  · obtain ⟨l₁, hl₁, hsym₁⟩ := (circulantTrade_eq_some_iff hcol).mp hs₁
    obtain ⟨l₂, hl₂, hsym₂⟩ := (circulantTrade_eq_some_iff hcol).mp hs₂
    have hl : l₁ = l₂ := hcol (add_right_cancel (hl₁.trans hl₂.symm))
    exact hdisj r₁ r₂ hr l₁ (add_right_cancel (hsym₁.trans (hl ▸ hsym₂).symm))
  · ext s; simp only [mem_partialRowSymbols_iff, circulantTrade_eq_some_iff hcol]
    have hkey : ∀ r, (∃ j l, col l + i = j ∧ sym r l + i = s) ↔ s - i ∈ Set.range (sym r) :=
      fun r ↦ ⟨fun ⟨_, l, _, hsl⟩ ↦ ⟨l, eq_sub_of_add_eq hsl⟩,
        fun ⟨l, hl⟩ ↦ ⟨col l + i, l, rfl, add_eq_of_eq_sub hl⟩⟩
    rw [hkey r₁, hkey r₂, hsym_range r₁, hsym_range r₂]
  · ext s; simp only [mem_partialColSymbols_iff, circulantTrade_eq_some_iff hcol]
    have hkey : ∀ r, (∃ i l, col l + i = j ∧ sym r l + i = s) ↔
        s - j ∈ Set.range (fun l ↦ sym r l - col l) := fun r ↦
      ⟨fun ⟨i, l, hcl, hsl⟩ ↦ ⟨l, by rw [← hsl, ← hcl]; ring⟩, fun ⟨l, hl⟩ ↦ ⟨j - col l, l, by ring,
        (by ring : sym r l + (j - col l) = (sym r l - col l) + j).trans (add_eq_of_eq_sub hl)⟩⟩
    rw [hkey r₁, hkey r₂, hdiff_range r₁, hdiff_range r₂]
  · have heq : (Finset.univ.filter fun j ↦ (circulantTrade col sym r i j).isSome) =
        Finset.univ.image (fun l ↦ col l + i) := by ext j; simp [circulantTrade_isSome_iff]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ hcol (add_right_cancel h)),
      Finset.card_fin]
  · have heq : (Finset.univ.filter fun i ↦ (circulantTrade col sym r i j).isSome) =
        Finset.univ.image (fun l ↦ j - col l) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, circulantTrade_isSome_iff,
        Finset.mem_image]
      exact ⟨fun ⟨l, hl⟩ ↦ ⟨l, (eq_sub_of_add_eq' hl).symm⟩, fun ⟨l, hl⟩ ↦ ⟨l, by rw [← hl]; ring⟩⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ hcol (sub_right_injective h)),
      Finset.card_fin]
  · have heq : (Finset.univ.filter fun p : ZMod m × ZMod m ↦
        circulantTrade col sym r p.1 p.2 = some s) =
        Finset.univ.image (fun l ↦ (s - sym r l, col l + (s - sym r l))) := by
      ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        circulantTrade_eq_some_iff hcol, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨l, hcl, hsl⟩ ↦
          ⟨l, (eq_sub_of_add_eq' hsl).symm, by rw [← hcl, eq_sub_of_add_eq' hsl]⟩,
        fun ⟨l, hi, hj⟩ ↦ ⟨l, by rw [← hj, hi], by rw [← hi, add_sub_cancel]⟩⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ hsym r
      (sub_right_injective (Prod.mk.inj h).1)), Finset.card_fin]

/-- Sharpness of base-row injectivity in `isHomogeneousLatinTrade_circulantTrade` at `(2, 4, 4)`. -/
theorem not_isPartialLatinSquare_circulantTrade_of_missing_inj :
    let col : Fin 4 → ZMod 4 := ![0, 1, 2, 3]
    let sym : Fin 2 → Fin 4 → ZMod 4 := ![ ![0, 2, 1, 0], ![1, 0, 2, 2] ]
    Function.Injective col ∧ (∀ r₁ r₂ l, r₁ ≠ r₂ → sym r₁ l ≠ sym r₂ l) ∧
      (∀ r, Set.range (sym r) = Set.range (sym 0)) ∧
      (∀ r, Set.range (fun l ↦ sym r l - col l) = Set.range (fun l ↦ sym 0 l - col l)) ∧
      ¬ IsPartialLatinSquare (circulantTrade col sym 0) := by
  intro col sym
  refine ⟨by decide, by decide,
    fun r ↦ by ext x; simp only [Set.mem_range]; revert r x; decide,
    fun r ↦ by ext x; simp only [Set.mem_range]; revert r x; decide, fun hP ↦ ?_⟩
  have h03 : (0 : ZMod 4) = 3 := hP.1 0 0 3 0
    (by decide : circulantTrade col sym 0 0 0 = some 0)
    (by decide : circulantTrade col sym 0 0 3 = some 0)
  revert h03; decide

/-- **Consecutive-sums bitrades**: if `3 ≤ k`, `m ≥ 1`, and `a : Fin k → ZMod m` is an injective
map whose cyclic consecutive-sum map `l ↦ a l + a (l + 1)` is also injective, then a `(2, k, m)`
homogeneous Latin bitrade exists. -/
theorem existsHomogeneousLatinTrade_two_of_consecSums {k m : ℕ} [NeZero k] [NeZero m]
    (hk : 3 ≤ k) {a : Fin k → ZMod m} (ha : Function.Injective a)
    (hsum : Function.Injective fun l : Fin k ↦ a l + a (l + 1)) :
    ExistsHomogeneousLatinTrade 2 k m := by
  let col : Fin k → ZMod m := fun l ↦ a l + a (l + 1)
  let sym : Fin 2 → Fin k → ZMod m := ![a, fun l ↦ a (l + 1)]
  have hsucc : Function.Bijective (fun l : Fin k ↦ l + 1) := (Equiv.addRight (1 : Fin k)).bijective
  have hne_succ : ∀ l : Fin k, l ≠ l + 1 := fun l hl ↦ by
    have h1 : (1 : Fin k) = 0 := by simpa using (congrArg (· - l) hl).symm
    have hv : (1 : Fin k).val = 0 := congrArg Fin.val h1
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hdiff0 : (fun l ↦ sym 0 l - col l) = fun l ↦ -a (l + 1) := by ext l; simp [sym, col]
  have htrade : IsHomogeneousLatinTrade k (circulantTrade col sym) := by
    refine isHomogeneousLatinTrade_circulantTrade 0 hsum ?_ ha (hdiff0 ▸
      neg_injective.comp (ha.comp hsucc.injective)) ?_ ?_
    · intro r₁ r₂ hr l; fin_cases r₁ <;> fin_cases r₂
      exacts [(hr rfl).elim, ha.ne (hne_succ l), ha.ne (hne_succ l).symm, (hr rfl).elim]
    · intro r; fin_cases r; exacts [rfl, hsucc.surjective.range_comp a]
    · intro r; fin_cases r
      · rfl
      · change Set.range (fun l ↦ sym 1 l - col l) = Set.range (fun l ↦ sym 0 l - col l)
        have hdiff1 : (fun l ↦ sym 1 l - col l) = fun l ↦ -a l := by ext l; simp [sym, col]
        rw [hdiff0, hdiff1]; exact (hsucc.surjective.range_comp (fun x ↦ -a x)).symm
  exact htrade.existsHomogeneousLatinTrade (Fintype.card_fin 2) (ZMod.card m)

/-! ### Concrete positive and negative witnesses on nontrivial carriers -/

/-- Concrete `(3, 3, 3)` intercalate trade on `Fin 3`, given by `T r i j = some (r + i + j)`. -/
@[expose] def intercalateFinThree : Fin 3 → Fin 3 → Fin 3 → Option (Fin 3) :=
  fun r i j ↦ some (r + i + j)

/-- Definitional unfolding of `intercalateFinThree`. -/
lemma intercalateFinThree_def : intercalateFinThree = fun r i j ↦ some (r + i + j) := rfl

/-- Evaluating `intercalateFinThree` at `(r, i, j)`. -/
@[simp, grind =] lemma intercalateFinThree_apply (r i j : Fin 3) :
    intercalateFinThree r i j = some (r + i + j) := rfl

/-- `intercalateFinThree` is a `3`-homogeneous `3`-way Latin trade on `Fin 3`. -/
theorem isHomogeneousLatinTrade_intercalateFinThree :
    IsHomogeneousLatinTrade 3 intercalateFinThree := by
  rw [isHomogeneousLatinTrade_iff_decidableEq, isLatinTrade_iff]
  exact ⟨⟨fun r ↦ by rw [isPartialLatinSquare_iff]; revert r; decide, by decide, by decide,
    fun r₁ r₂ i ↦ by ext s; simp only [mem_partialRowSymbols_iff]; revert r₁ r₂ i s; decide,
    fun r₁ r₂ j ↦ by ext s; simp only [mem_partialColSymbols_iff]; revert r₁ r₂ j s; decide⟩,
    by decide, by decide, by decide, by decide⟩

/-- `intercalateFinThree` admits a `1`-block intercalate partition on `Fin 3`. -/
theorem hasIntercalatePartition_intercalateFinThree :
    HasIntercalatePartition intercalateFinThree :=
  ⟨1, fun _ ↦ Finset.univ, fun _ ↦ Finset.univ, fun _ ↦ Finset.univ,
    fun a b h ↦ (h (Subsingleton.elim a b)).elim, fun a b h ↦ (h (Subsingleton.elim a b)).elim,
    fun a b h ↦ (h (Subsingleton.elim a b)).elim, fun i ↦ ⟨0, Finset.mem_univ i⟩,
    fun j ↦ ⟨0, Finset.mem_univ j⟩, fun s ↦ ⟨0, Finset.mem_univ s⟩,
    fun _ ↦ isHomogeneousLatinTrade_intercalateFinThree.isLatinTrade.isIntercalateBlock_of_card
      (by simp) (by simp) (by simp) (fun r i _ j _ ↦ ⟨r + i + j, Finset.mem_univ _, rfl⟩),
    fun _ i j ↦ ⟨fun _ ↦ ⟨0, Finset.mem_univ i, Finset.mem_univ j⟩, fun _ ↦ by simp⟩⟩

/-- Concrete `(3, 3, 3)` positive witness for `ExistsHomogeneousLatinTrade`. -/
theorem existsHomogeneousLatinTrade_three_three_three : ExistsHomogeneousLatinTrade 3 3 3 :=
  ⟨intercalateFinThree, isHomogeneousLatinTrade_intercalateFinThree⟩

/-- Concrete non-full `(2, 3, 4)` homogeneous Latin bitrade constructed from `![0, 1, 2]`. -/
theorem existsHomogeneousLatinTrade_two_three_four : ExistsHomogeneousLatinTrade 2 3 4 :=
  existsHomogeneousLatinTrade_two_of_consecSums (by decide)
    (a := (![0, 1, 2] : Fin 3 → ZMod 4)) (by decide) (by decide)

/-- Negative witness on `Fin 3`: repeating the addition Latin square twice fails `IsLatinTrade`. -/
theorem not_isLatinTrade_const_finThree :
    ¬ IsLatinTrade (fun (_ : Fin 2) (i j : Fin 3) ↦ some (i + j)) := fun h ↦
  h.ne_of_ne (by decide : (0 : Fin 2) ≠ 1) (rfl : some ((0 : Fin 3) + 0) = some 0) rfl

/-- Negative witness on `Fin 3`: repeating the addition Latin square three times fails
`IsIntercalateBlock` on `(univ, univ, univ)` because `restrictBlock` is not a Latin trade. -/
theorem not_isIntercalateBlock_const_finThree :
    ¬ IsIntercalateBlock (fun (_ : Fin 3) (i j : Fin 3) ↦ some (i + j))
      Finset.univ Finset.univ Finset.univ := fun h ↦
  h.isLatinTrade_restrictBlock.ne_of_ne (by decide : (0 : Fin 3) ≠ 1)
    ((restrictBlock_eq_some_iff (i := ⟨0, Finset.mem_univ 0⟩) (j := ⟨0, Finset.mem_univ 0⟩)
      (s := ⟨0, Finset.mem_univ 0⟩)).mpr rfl) (restrictBlock_eq_some_iff.mpr rfl)

/-- Negative witness for `ExistsHomogeneousLatinTrade 3 2 3` via the upper bound `μ ≤ k`. -/
theorem not_existsHomogeneousLatinTrade_three_two_three :
    ¬ ExistsHomogeneousLatinTrade 3 2 3 :=
  fun h ↦ absurd (h.le_of_pos (by decide)) (by decide)

end LatinTrade

end
