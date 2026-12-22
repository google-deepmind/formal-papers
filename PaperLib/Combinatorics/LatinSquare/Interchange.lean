module

public import PaperLib.Combinatorics.LatinSquare.Basic
public import PaperLib.Combinatorics.LatinSquare.CriticalSet
public import PaperLib.Combinatorics.LatinSquare.LatinTrade
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Latin Interchanges, Parastrophy of Partial Latin Squares, and Largest Critical Sets

Combinatorial infrastructure for symbol-position counting, partial-array parastrophy, symmetry and
total symmetry, largest critical-set sizes (`lcs`, `lcsOrder`), Latin interchanges (disjoint mates),
the interchange characterization of critical sets, and minimum degree/volume bounds. All results are
proved under standard Lean axioms.

## Main declarations

- `LatinSquare.symbolCells`, `LatinSquare.card_symbolCells_le`,
  `LatinSquare.sum_card_symbolCells_eq_filledCellCount`, `LatinSquare.rowColSymbolUnionCard`.
- `LatinSquare.partialTripleSet`, `LatinSquare.parastrophyPartial`,
  `LatinSquare.IsPartialLatinSquare.parastrophyPartial_eq_some_iff`,
  `LatinSquare.IsPartialLatinSquare.parastrophyPartial`,
  `LatinSquare.PartialExtends.parastrophyPartial`, `LatinSquare.parastrophyPartial_one`,
  `LatinSquare.parastrophyPartial_mul`,
  `LatinSquare.IsPartialLatinSquare.filledCellCount_parastrophyPartial`,
  `LatinSquare.parastrophy_isDefiningSet_iff`, `LatinSquare.parastrophy_isCriticalSet_iff`.
- `LatinSquare.IsSymmetric`, `LatinSquare.isSymmetric_iff_transpose_eq`,
  `LatinSquare.isSymmetric_add`, `LatinSquare.IsTotallySymmetric`,
  `LatinSquare.isTotallySymmetric_iff_forall`, `LatinSquare.IsTotallySymmetricPartial`.
- `LatinSquare.lcs`, `LatinSquare.lcsOrder`, `LatinSquare.lcs_le_card_sq`,
  `LatinSquare.filledCellCount_le_lcs_of_isCriticalSet`,
  `LatinSquare.exists_isCriticalSet_filledCellCount_eq_lcs`, `LatinSquare.scs_le_lcs`,
  `LatinSquare.Isotopism.lcs_eq`, `LatinSquare.Isotopic.lcs_eq`, `LatinSquare.parastrophy_lcs`,
  `LatinSquare.lcs_le_lcsOrder`, `LatinSquare.lcs_le_lcsOrder_card`,
  `LatinSquare.exists_latinSquare_lcs_eq_lcsOrder`, `LatinSquare.le_lcsOrder_of_isCriticalSet`,
  `LatinSquare.scsOrder_le_lcsOrder`, `LatinSquare.lcsOrder_zero`, `LatinSquare.lcsOrder_one`,
  `LatinSquare.lcsOrder_two`.
- `LatinSquare.IsDisjointMate`, `LatinSquare.IsDisjointMate.symm`,
  `LatinSquare.isDisjointMate_iff_isLatinTrade`, `LatinSquare.IsLatinInterchange`,
  `LatinSquare.diffPartial`, `LatinSquare.overridePartial`, `LatinSquare.IsLatinInterchangeIn`,
  `LatinSquare.isDisjointMate_diffPartial`, `LatinSquare.isLatinSquare_overridePartial`,
  `LatinSquare.overridePartial_ne_of_isSome`, `LatinSquare.diffPartial_overridePartial`,
  `LatinSquare.isLatinInterchangeIn_iff_exists_ne_diffPartial`,
  `LatinSquare.isCriticalSet_iff_interchange`, `LatinSquare.two_le_card_row_of_isDisjointMate`,
  `LatinSquare.two_le_card_col_of_isDisjointMate`,
  `LatinSquare.two_le_card_symbolCells_of_isDisjointMate`,
  `LatinSquare.four_le_filledCellCount_of_isLatinInterchange`.

## References

* Manuel González-Regadera, Raúl M. Falcón, María Dolores Frau, *Critical sets of Latin squares
  based on autoparatopisms*, arXiv:2609.21532 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace LatinSquare

/-! ### Symbol-position finsets and row-column union cardinality -/

section SymbolCells
variable {α β γ : Type*}

/-- The finset of cell positions `(i, j)` in a partial array `P` whose entry equals `some k`. -/
def symbolCells [Fintype α] [Fintype β] [DecidableEq γ]
    (P : α → β → Option γ) (k : γ) : Finset (α × β) :=
  Finset.univ.filter fun p ↦ P p.1 p.2 = some k

/-- Definitional unfolding of `LatinSquare.symbolCells`. -/
lemma symbolCells_def [Fintype α] [Fintype β] [DecidableEq γ]
    (P : α → β → Option γ) (k : γ) :
    symbolCells P k = Finset.univ.filter fun p ↦ P p.1 p.2 = some k := by rfl

/-- Membership characterization for `LatinSquare.symbolCells`. -/
@[simp, grind =]
lemma mem_symbolCells_iff [Fintype α] [Fintype β] [DecidableEq γ]
    {P : α → β → Option γ} {k : γ} {p : α × β} :
    p ∈ symbolCells P k ↔ P p.1 p.2 = some k := by simp [symbolCells_def]

/-- In a partial Latin square, each symbol occurs at most `min |α| |β|` times. -/
theorem card_symbolCells_le [Fintype α] [Fintype β] [DecidableEq γ]
    {P : α → β → Option γ} (hP : IsPartialLatinSquare P) (k : γ) :
    (symbolCells P k).card ≤ min (Fintype.card α) (Fintype.card β) := by
  classical
  refine le_min ?_ ?_
  · calc (symbolCells P k).card
        = ((symbolCells P k).image Prod.fst).card :=
          (Finset.card_image_of_injOn fun p hp q hq h ↦ by
            rw [Finset.mem_coe, mem_symbolCells_iff] at hp hq
            exact Prod.ext h (hP.1 p.1 p.2 q.2 k hp (h ▸ hq))).symm
      _ ≤ Fintype.card α := Finset.card_le_univ _
  · calc (symbolCells P k).card
        = ((symbolCells P k).image Prod.snd).card :=
          (Finset.card_image_of_injOn fun p hp q hq h ↦ by
            rw [Finset.mem_coe, mem_symbolCells_iff] at hp hq
            exact Prod.ext (hP.2 p.2 p.1 q.1 k hp (h ▸ hq)) h).symm
      _ ≤ Fintype.card β := Finset.card_le_univ _

/-- Summing `(symbolCells P k).card` over all symbols `k : γ` yields `filledCellCount P`. -/
theorem sum_card_symbolCells_eq_filledCellCount [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq γ] (P : α → β → Option γ) :
    ∑ k : γ, (symbolCells P k).card = filledCellCount P := by
  simp_rw [symbolCells_def, filledCellCount_def, filledCells_def, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  cases h : P p.1 p.2 with
  | none => simp
  | some s => simp [Finset.sum_ite_eq Finset.univ s]

/-- Cardinality of the union of symbols appearing in row `i` and column `j` of `P`. -/
def rowColSymbolUnionCard [Fintype α] [Fintype β] [DecidableEq γ]
    (P : α → β → Option γ) (i : α) (j : β) : ℕ :=
  (LatinTrade.partialRowSymbolFinset P i ∪ LatinTrade.partialColSymbolFinset P j).card

/-- Definitional unfolding of `LatinSquare.rowColSymbolUnionCard`. -/
lemma rowColSymbolUnionCard_def [Fintype α] [Fintype β] [DecidableEq γ]
    (P : α → β → Option γ) (i : α) (j : β) :
    rowColSymbolUnionCard P i j =
      (LatinTrade.partialRowSymbolFinset P i ∪ LatinTrade.partialColSymbolFinset P j).card := by rfl

end SymbolCells

/-! ### Partial Latin square triples and parastrophy -/

section ParastrophyPartial
variable {α : Type*}

private lemma finThree_eq_iff {t s : Fin 3 → α} :
    t = s ↔ t 0 = s 0 ∧ t 1 = s 1 ∧ t 2 = s 2 := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  ext ⟨k, hk⟩
  match k with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | _ + 3 => omega

private lemma vec_self_finThree (t : Fin 3 → α) : ![t 0, t 1, t 2] = t :=
  finThree_eq_iff.mpr ⟨rfl, rfl, rfl⟩

/-- The set of `(row, column, symbol)` triples `{t : Fin 3 → α | P (t 0) (t 1) = some (t 2)}`
determined by a partial array `P : α → α → Option α`. -/
def partialTripleSet (P : α → α → Option α) : Set (Fin 3 → α) :=
  {t | P (t 0) (t 1) = some (t 2)}

/-- Definitional unfolding of `LatinSquare.partialTripleSet`. -/
lemma partialTripleSet_def (P : α → α → Option α) :
    partialTripleSet P = {t | P (t 0) (t 1) = some (t 2)} := by rfl

/-- Membership characterization for `LatinSquare.partialTripleSet`. -/
@[simp, grind =]
lemma mem_partialTripleSet_iff {P : α → α → Option α} {t : Fin 3 → α} :
    t ∈ partialTripleSet P ↔ P (t 0) (t 1) = some (t 2) := Iff.rfl

private lemma triple_eq_of_eq_of_eq {P : α → α → Option α} (hP : IsPartialLatinSquare P)
    {t₁ t₂ : Fin 3 → α} (h₁ : t₁ ∈ partialTripleSet P) (h₂ : t₂ ∈ partialTripleSet P)
    {i j : Fin 3} (hij : i ≠ j) (hi : t₁ i = t₂ i) (hj : t₁ j = t₂ j) : t₁ = t₂ := by
  rw [mem_partialTripleSet_iff] at h₁ h₂; rw [finThree_eq_iff]
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 => exact (hij rfl).elim
  | 0, 1 => exact ⟨hi, hj, Option.some.inj ((hi ▸ hj ▸ h₁).symm.trans h₂)⟩
  | 0, 2 => exact ⟨hi, hP.1 (t₂ 0) (t₁ 1) (t₂ 1) (t₂ 2) (hi ▸ hj ▸ h₁) h₂, hj⟩
  | 1, 0 => exact ⟨hj, hi, Option.some.inj ((hj ▸ hi ▸ h₁).symm.trans h₂)⟩
  | 1, 2 => exact ⟨hP.2 (t₂ 1) (t₁ 0) (t₂ 0) (t₂ 2) (hi ▸ hj ▸ h₁) h₂, hi, hj⟩
  | 2, 0 => exact ⟨hj, hP.1 (t₂ 0) (t₁ 1) (t₂ 1) (t₂ 2) (hj ▸ hi ▸ h₁) h₂, hi⟩
  | 2, 1 => exact ⟨hP.2 (t₂ 1) (t₁ 0) (t₂ 0) (t₂ 2) (hj ▸ hi ▸ h₁) h₂, hj, hi⟩

/-- The `π`-parastrophic (conjugate) partial array of `P : α → α → Option α` for
`π : Equiv.Perm (Fin 3)`. -/
noncomputable def parastrophyPartial (π : Equiv.Perm (Fin 3))
    (P : α → α → Option α) (x y : α) : Option α :=
  @dite (Option α)
    (∃ z : α, P (![x, y, z] (π 0)) (![x, y, z] (π 1)) = some (![x, y, z] (π 2)))
    (Classical.propDecidable _) (fun h ↦ some (Classical.choose h)) (fun _ ↦ none)

/-- Definitional unfolding of `LatinSquare.parastrophyPartial`. -/
lemma parastrophyPartial_def (π : Equiv.Perm (Fin 3)) (P : α → α → Option α) :
    parastrophyPartial π P = fun x y ↦
      @dite (Option α)
        (∃ z : α, P (![x, y, z] (π 0)) (![x, y, z] (π 1)) = some (![x, y, z] (π 2)))
        (Classical.propDecidable _) (fun h ↦ some (Classical.choose h)) (fun _ ↦ none) := by rfl

/-- Pointwise evaluation of `LatinSquare.parastrophyPartial`. -/
lemma parastrophyPartial_apply (π : Equiv.Perm (Fin 3)) (P : α → α → Option α) (x y : α) :
    parastrophyPartial π P x y =
      @dite (Option α)
        (∃ z : α, P (![x, y, z] (π 0)) (![x, y, z] (π 1)) = some (![x, y, z] (π 2)))
        (Classical.propDecidable _) (fun h ↦ some (Classical.choose h)) (fun _ ↦ none) := by rfl

private lemma parastrophyPartial_unique {P : α → α → Option α} (hP : IsPartialLatinSquare P)
    (π : Equiv.Perm (Fin 3)) {x y z₁ z₂ : α}
    (h₁ : P (![x, y, z₁] (π 0)) (![x, y, z₁] (π 1)) = some (![x, y, z₁] (π 2)))
    (h₂ : P (![x, y, z₂] (π 0)) (![x, y, z₂] (π 1)) = some (![x, y, z₂] (π 2))) : z₁ = z₂ := by
  have heq : (![x, y, z₁] ∘ π) = (![x, y, z₂] ∘ π) :=
    triple_eq_of_eq_of_eq hP h₁ h₂ (π.symm.injective.ne (by decide : (0 : Fin 3) ≠ 1))
      (by simp) (by simp)
  simpa using congrFun heq (π.symm 2)

/-- For a partial Latin square `P`, `parastrophyPartial π P x y = some z` holds if and only if
`P` maps the `π 0` and `π 1` coordinates of `![x, y, z]` to its `π 2` coordinate. -/
theorem IsPartialLatinSquare.parastrophyPartial_eq_some_iff {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (π : Equiv.Perm (Fin 3)) (x y z : α) :
    LatinSquare.parastrophyPartial π P x y = some z ↔
      P (![x, y, z] (π 0)) (![x, y, z] (π 1)) = some (![x, y, z] (π 2)) := by
  rw [parastrophyPartial_apply]
  split_ifs with h
  · exact ⟨fun hEq ↦ (Option.some.inj hEq) ▸ Classical.choose_spec h,
      fun hz ↦ congrArg some (parastrophyPartial_unique hP π (Classical.choose_spec h) hz)⟩
  · exact ⟨fun hEq ↦ hEq.elim, fun hz ↦ (h ⟨z, hz⟩).elim⟩

/-- The triple set of `parastrophyPartial π P` is `{t | (t ∘ π) ∈ partialTripleSet P}` for every
partial Latin square `P`. -/
theorem IsPartialLatinSquare.partialTripleSet_parastrophyPartial {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (π : Equiv.Perm (Fin 3)) :
    partialTripleSet (LatinSquare.parastrophyPartial π P) =
      {t : Fin 3 → α | (t ∘ π) ∈ partialTripleSet P} := by
  ext t
  rw [mem_partialTripleSet_iff, IsPartialLatinSquare.parastrophyPartial_eq_some_iff hP]
  simp only [Set.mem_ofPred_eq, mem_partialTripleSet_iff, Function.comp_apply, vec_self_finThree]

/-- Parastrophy preserves the partial Latin square property. -/
theorem IsPartialLatinSquare.parastrophyPartial {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (π : Equiv.Perm (Fin 3)) :
    IsPartialLatinSquare (LatinSquare.parastrophyPartial π P) := by
  rw [isPartialLatinSquare_iff]
  refine ⟨fun r c₁ c₂ s h₁ h₂ ↦ ?_, fun c r₁ r₂ s h₁ h₂ ↦ ?_⟩
  · rw [IsPartialLatinSquare.parastrophyPartial_eq_some_iff hP] at h₁ h₂
    have heq : (![r, c₁, s] ∘ π) = (![r, c₂, s] ∘ π) :=
      triple_eq_of_eq_of_eq hP h₁ h₂ (π.symm.injective.ne (by decide : (0 : Fin 3) ≠ 2))
        (by simp) (by simp)
    simpa using congrFun heq (π.symm 1)
  · rw [IsPartialLatinSquare.parastrophyPartial_eq_some_iff hP] at h₁ h₂
    have heq : (![r₁, c, s] ∘ π) = (![r₂, c, s] ∘ π) :=
      triple_eq_of_eq_of_eq hP h₁ h₂ (π.symm.injective.ne (by decide : (1 : Fin 3) ≠ 2))
        (by simp) (by simp)
    simpa using congrFun heq (π.symm 0)

/-- If a Latin square `L` extends `P`, then `parastrophy π L` extends `parastrophyPartial π P`. -/
theorem PartialExtends.parastrophyPartial {P : α → α → Option α} {L : LatinSquare α}
    (hExt : PartialExtends P L) (π : Equiv.Perm (Fin 3)) :
    PartialExtends (LatinSquare.parastrophyPartial π P) (parastrophy π L) := by
  have hP := L.isPartialLatinSquare_of_partialExtends hExt
  intro x y z hz
  rw [IsPartialLatinSquare.parastrophyPartial_eq_some_iff hP] at hz
  exact (parastrophy_apply_eq_iff π L x y z).mpr (hExt _ _ _ hz)

/-- The identity permutation in `Equiv.Perm (Fin 3)` acts trivially on every partial array. -/
@[simp]
theorem parastrophyPartial_one (P : α → α → Option α) : parastrophyPartial 1 P = P := by
  funext x y; rw [parastrophyPartial_apply]
  cases hxy : P x y with
  | none =>
    split_ifs with h
    · obtain ⟨z, hz⟩ := h; simp [hxy] at hz
    · rfl
  | some s =>
    split_ifs with h
    · have hspec : P x y = some (Classical.choose h) := by simpa using Classical.choose_spec h
      rw [hxy] at hspec; exact congrArg some (Option.some.inj hspec.symm)
    · exact (h ⟨s, by simpa using hxy⟩).elim

/-- Parastrophy of partial Latin squares respects multiplication in `Equiv.Perm (Fin 3)`. -/
theorem parastrophyPartial_mul {P : α → α → Option α} (hP : IsPartialLatinSquare P)
    (π₁ π₂ : Equiv.Perm (Fin 3)) :
    parastrophyPartial (π₁ * π₂) P = parastrophyPartial π₁ (parastrophyPartial π₂ P) := by
  funext x y; apply Option.ext; intro z
  have hP₂ := IsPartialLatinSquare.parastrophyPartial hP π₂
  rw [IsPartialLatinSquare.parastrophyPartial_eq_some_iff hP,
    IsPartialLatinSquare.parastrophyPartial_eq_some_iff hP₂,
    IsPartialLatinSquare.parastrophyPartial_eq_some_iff hP]
  have hvec : ![![x, y, z] (π₁ 0), ![x, y, z] (π₁ 1), ![x, y, z] (π₁ 2)] = ![x, y, z] ∘ π₁ :=
    vec_self_finThree (![x, y, z] ∘ π₁)
  rw [hvec]; rfl

private lemma partialExtends_parastrophyPartial_iff {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (π : Equiv.Perm (Fin 3)) (L : LatinSquare α) :
    PartialExtends (parastrophyPartial π P) (parastrophy π L) ↔ PartialExtends P L := by
  refine ⟨fun h ↦ ?_, fun h ↦ PartialExtends.parastrophyPartial h π⟩
  have h' := PartialExtends.parastrophyPartial h π⁻¹
  rwa [← parastrophyPartial_mul hP, ← parastrophy_mul, inv_mul_cancel,
    parastrophyPartial_one, parastrophy_one] at h'

/-- Parastrophy preserves the number of filled cells of a partial Latin square. -/
theorem IsPartialLatinSquare.filledCellCount_parastrophyPartial [Fintype α]
    {P : α → α → Option α} (hP : IsPartialLatinSquare P) (π : Equiv.Perm (Fin 3)) :
    filledCellCount (LatinSquare.parastrophyPartial π P) = filledCellCount P := by
  rw [filledCellCount_def, filledCellCount_def]
  refine Finset.card_bij
    (fun p hp ↦
      let z := Option.get (LatinSquare.parastrophyPartial π P p.1 p.2) (mem_filledCells_iff.mp hp)
      (![p.1, p.2, z] (π 0), ![p.1, p.2, z] (π 1))) ?_ ?_ ?_
  · intro p hp
    have hget : LatinSquare.parastrophyPartial π P p.1 p.2 =
        some (Option.get _ (mem_filledCells_iff.mp hp)) := (Option.some_get _).symm
    rw [IsPartialLatinSquare.parastrophyPartial_eq_some_iff hP] at hget
    rw [mem_filledCells_iff]; simp [hget]
  · intro p₁ hp₁ p₂ hp₂ heq
    set z₁ := Option.get (LatinSquare.parastrophyPartial π P p₁.1 p₁.2) (mem_filledCells_iff.mp hp₁)
    set z₂ := Option.get (LatinSquare.parastrophyPartial π P p₂.1 p₂.2) (mem_filledCells_iff.mp hp₂)
    have h₁ : LatinSquare.parastrophyPartial π P p₁.1 p₁.2 = some z₁ := (Option.some_get _).symm
    have h₂ : LatinSquare.parastrophyPartial π P p₂.1 p₂.2 = some z₂ := (Option.some_get _).symm
    rw [IsPartialLatinSquare.parastrophyPartial_eq_some_iff hP] at h₁ h₂
    have htr : (![p₁.1, p₁.2, z₁] ∘ π) = (![p₂.1, p₂.2, z₂] ∘ π) :=
      triple_eq_of_eq_of_eq hP h₁ h₂ (by decide : (0 : Fin 3) ≠ 1)
        (Prod.mk.inj heq).1 (Prod.mk.inj heq).2
    have h0 := congrFun htr (π.symm 0); have h1 := congrFun htr (π.symm 1)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    exact Prod.ext h0 h1
  · intro q hq
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (mem_filledCells_iff.mp hq)
    let t : Fin 3 → α := ![q.1, q.2, w] ∘ π.symm
    have ht : LatinSquare.parastrophyPartial π P (t 0) (t 1) = some (t 2) := by
      rw [IsPartialLatinSquare.parastrophyPartial_eq_some_iff hP, vec_self_finThree]
      simpa [t] using hw
    have hmem : (t 0, t 1) ∈ filledCells (LatinSquare.parastrophyPartial π P) :=
      mem_filledCells_iff.mpr (by rw [ht]; rfl)
    refine ⟨(t 0, t 1), hmem, ?_⟩
    have hz : Option.get (LatinSquare.parastrophyPartial π P (t 0) (t 1))
        (mem_filledCells_iff.mp hmem) = t 2 :=
      Option.some.inj ((Option.some_get _).trans ht)
    dsimp only; rw [hz, vec_self_finThree]; exact Prod.ext (by simp [t]) (by simp [t])

/-- Parastrophy preserves defining sets of partial Latin squares. -/
theorem parastrophy_isDefiningSet_iff {P : α → α → Option α} (hP : IsPartialLatinSquare P)
    (π : Equiv.Perm (Fin 3)) (L : LatinSquare α) :
    IsDefiningSet (parastrophyPartial π P) (parastrophy π L) ↔ IsDefiningSet P L := by
  rw [isDefiningSet_iff_partialExtends, isDefiningSet_iff_partialExtends,
    partialExtends_parastrophyPartial_iff hP]
  refine and_congr_right fun _ ↦ ⟨fun h L' hExt ↦ ?_, fun h L' hExt ↦ ?_⟩
  · have hEq := congrArg (parastrophy π⁻¹)
      (h (parastrophy π L') (PartialExtends.parastrophyPartial hExt π))
    simpa [← parastrophy_mul] using hEq
  · have hExt' : PartialExtends P (parastrophy π⁻¹ L') := by
      rw [← partialExtends_parastrophyPartial_iff hP π]; simpa [← parastrophy_mul] using hExt
    simpa [← parastrophy_mul] using congrArg (parastrophy π) (h (parastrophy π⁻¹ L') hExt')

private lemma eraseCell_parastrophyPartial [DecidableEq α] {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (π : Equiv.Perm (Fin 3)) {x y z : α}
    (hxyz : parastrophyPartial π P x y = some z) :
    eraseCell (parastrophyPartial π P) x y =
      parastrophyPartial π (eraseCell P (![x, y, z] (π 0)) (![x, y, z] (π 1))) := by
  have hP' := hP.eraseCell (![x, y, z] (π 0)) (![x, y, z] (π 1))
  have hxyz' := (IsPartialLatinSquare.parastrophyPartial_eq_some_iff hP π x y z).mp hxyz
  funext a b; apply Option.ext; intro c
  rw [eraseCell_apply, IsPartialLatinSquare.parastrophyPartial_eq_some_iff hP', eraseCell_apply]
  split_ifs with hab hπ₁ hπ₂
  · simp
  · simp only [false_iff]
    intro hmem
    have heq : (![a, b, c] ∘ π) = (![x, y, z] ∘ π) :=
      triple_eq_of_eq_of_eq hP hmem hxyz' (π.symm.injective.ne (by decide : (0 : Fin 3) ≠ 1))
        (by simp [hab.1]) (by simp [hab.2])
    exact hπ₁ ⟨congrFun heq 0, congrFun heq 1⟩
  · rw [IsPartialLatinSquare.parastrophyPartial_eq_some_iff hP]
    simp only [iff_false]
    intro hmem
    have heq : (![a, b, c] ∘ π) = (![x, y, z] ∘ π) :=
      triple_eq_of_eq_of_eq hP hmem hxyz' (by decide : (0 : Fin 3) ≠ 1) hπ₂.1 hπ₂.2
    have h0 := congrFun heq (π.symm 0); have h1 := congrFun heq (π.symm 1)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    exact hab ⟨h0, h1⟩
  · exact IsPartialLatinSquare.parastrophyPartial_eq_some_iff hP π a b c

private lemma parastrophy_isCriticalSet_of [DecidableEq α] {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (π : Equiv.Perm (Fin 3)) (L : LatinSquare α)
    (hCrit : IsCriticalSet P L) :
    IsCriticalSet (parastrophyPartial π P) (parastrophy π L) := by
  rw [isCriticalSet_iff] at hCrit ⊢
  refine ⟨(parastrophy_isDefiningSet_iff hP π L).mpr hCrit.1, fun x y hxy ↦ ?_⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hxy
  have hPuv := (IsPartialLatinSquare.parastrophyPartial_eq_some_iff hP π x y z).mp hz
  obtain ⟨L', hne, hExt'⟩ := hCrit.2 (![x, y, z] (π 0)) (![x, y, z] (π 1)) (by simp [hPuv])
  refine ⟨parastrophy π L', fun hEq ↦ hne ?_, ?_⟩
  · simpa [← parastrophy_mul] using congrArg (parastrophy π⁻¹) hEq
  · rw [eraseCell_parastrophyPartial hP π hz]; exact PartialExtends.parastrophyPartial hExt' π

/-- Parastrophy preserves critical sets of partial Latin squares. -/
theorem parastrophy_isCriticalSet_iff [DecidableEq α] {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (π : Equiv.Perm (Fin 3)) (L : LatinSquare α) :
    IsCriticalSet (parastrophyPartial π P) (parastrophy π L) ↔ IsCriticalSet P L := by
  refine ⟨fun h ↦ ?_, parastrophy_isCriticalSet_of hP π L⟩
  have h' := parastrophy_isCriticalSet_of (IsPartialLatinSquare.parastrophyPartial hP π) π⁻¹
    (parastrophy π L) h
  rwa [← parastrophyPartial_mul hP, ← parastrophy_mul, inv_mul_cancel,
    parastrophyPartial_one, parastrophy_one] at h'

end ParastrophyPartial

/-! ### Symmetry and total symmetry -/

section Symmetry
variable {α : Type*}

/-- A Latin square `L` is symmetric when `L i j = L j i` for all `i, j`. -/
def IsSymmetric (L : LatinSquare α) : Prop := ∀ i j, L i j = L j i

/-- Definitional unfolding of `LatinSquare.IsSymmetric`. -/
lemma isSymmetric_def (L : LatinSquare α) : L.IsSymmetric = ∀ i j, L i j = L j i := by rfl

/-- Characterization of `LatinSquare.IsSymmetric`. -/
@[simp, grind =]
lemma isSymmetric_iff {L : LatinSquare α} : L.IsSymmetric ↔ ∀ i j, L i j = L j i := Iff.rfl

/-- A Latin square is symmetric if and only if it equals its transpose. -/
theorem isSymmetric_iff_transpose_eq {L : LatinSquare α} : L.IsSymmetric ↔ L.transpose = L := by
  rw [isSymmetric_iff]
  refine ⟨fun h ↦ ext fun i j ↦ (h i j).symm, fun h i j ↦ ?_⟩
  simpa [transpose_apply] using congrFun (congrFun (congrArg LatinSquare.toFun h.symm) i) j

/-- The addition Latin square of an abelian group is symmetric. -/
theorem isSymmetric_add {A : Type*} [AddCommGroup A] : (LatinSquare.add A).IsSymmetric :=
  fun i j ↦ add_comm i j

/-- A Latin square `L` is totally symmetric when it is fixed by every parastrophy
`π : Equiv.Perm (Fin 3)`. -/
def IsTotallySymmetric (L : LatinSquare α) : Prop := ∀ π : Equiv.Perm (Fin 3), parastrophy π L = L

/-- Definitional unfolding of `LatinSquare.IsTotallySymmetric`. -/
lemma isTotallySymmetric_def (L : LatinSquare α) :
    L.IsTotallySymmetric = ∀ π : Equiv.Perm (Fin 3), parastrophy π L = L := by rfl

/-- Characterization of `LatinSquare.IsTotallySymmetric`. -/
@[simp, grind =]
lemma isTotallySymmetric_iff {L : LatinSquare α} :
    L.IsTotallySymmetric ↔ ∀ π : Equiv.Perm (Fin 3), parastrophy π L = L := Iff.rfl

/-- Entrywise characterization of total symmetry across all six coordinate permutations. -/
theorem isTotallySymmetric_iff_forall {L : LatinSquare α} :
    L.IsTotallySymmetric ↔
      ∀ i j k, L i j = k → L j i = k ∧ L i k = j ∧ L j k = i ∧ L k i = j ∧ L k j = i := by
  rw [isTotallySymmetric_iff]; constructor
  · intro h i j k hijk
    have hperm : ∀ π : Equiv.Perm (Fin 3),
        L (![i, j, k] (π 0)) (![i, j, k] (π 1)) = ![i, j, k] (π 2) := fun π ↦
      (parastrophy_apply_eq_iff π L i j k).mp (by rw [h π, hijk])
    let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
    have hσ₁ : σ₁ 0 = 1 ∧ σ₁ 1 = 2 ∧ σ₁ 2 = 0 := by decide
    have hσ₂ : σ₂ 0 = 2 ∧ σ₂ 1 = 0 ∧ σ₂ 2 = 1 := by decide
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [Equiv.swap_apply_of_ne_of_ne] using hperm (Equiv.swap 0 1)
    · simpa [Equiv.swap_apply_of_ne_of_ne] using hperm (Equiv.swap 1 2)
    · simpa [hσ₁.1, hσ₁.2.1, hσ₁.2.2] using hperm σ₁
    · simpa [hσ₂.1, hσ₂.2.1, hσ₂.2.2] using hperm σ₂
    · simpa [Equiv.swap_apply_of_ne_of_ne] using hperm (Equiv.swap 0 2)
  · intro h π; ext i j; rw [parastrophy_apply_eq_iff]
    have h5 := h i j (L i j) rfl
    have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
    have h02 : π 0 ≠ π 2 := π.injective.ne (by decide)
    have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
    generalize π 0 = a at h01 h02 ⊢; generalize π 1 = b at h01 h12 ⊢
    generalize π 2 = c at h02 h12 ⊢
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
    match a, b, c with
    | 0, 1, 2 => rfl
    | 1, 0, 2 => exact h5.1
    | 0, 2, 1 => exact h5.2.1
    | 1, 2, 0 => exact h5.2.2.1
    | 2, 0, 1 => exact h5.2.2.2.1
    | 2, 1, 0 => exact h5.2.2.2.2
    | 0, 0, _ | 1, 1, _ | 2, 2, _ => exact (h01 rfl).elim
    | 0, _, 0 | 1, _, 1 | 2, _, 2 => exact (h02 rfl).elim
    | _, 0, 0 | _, 1, 1 | _, 2, 2 => exact (h12 rfl).elim
    | _ + 3, _, _ | _, _ + 3, _ | _, _, _ + 3 => omega

/-- A partial array `P` is totally symmetric when every filled entry `P i j = some k` persists
under all permutations of `(i, j, k)`. -/
def IsTotallySymmetricPartial (P : α → α → Option α) : Prop :=
  ∀ i j k, P i j = some k →
    P j i = some k ∧ P i k = some j ∧ P j k = some i ∧ P k i = some j ∧ P k j = some i

/-- Definitional unfolding of `LatinSquare.IsTotallySymmetricPartial`. -/
lemma isTotallySymmetricPartial_def (P : α → α → Option α) :
    IsTotallySymmetricPartial P =
      ∀ i j k, P i j = some k →
        P j i = some k ∧ P i k = some j ∧ P j k = some i ∧ P k i = some j ∧ P k j = some i := by
  rfl

/-- Characterization of `LatinSquare.IsTotallySymmetricPartial`. -/
@[simp, grind =]
lemma isTotallySymmetricPartial_iff {P : α → α → Option α} :
    IsTotallySymmetricPartial P ↔
      ∀ i j k, P i j = some k →
        P j i = some k ∧ P i k = some j ∧ P j k = some i ∧ P k i = some j ∧ P k j = some i :=
  Iff.rfl

end Symmetry

/-! ### Largest critical-set size `lcs` and `lcsOrder` -/

section LargestCriticalSet

/-- The largest critical-set size `lcs(L)` of a finite Latin square `L`. -/
noncomputable def lcs {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α) : ℕ :=
  sSup {m : ℕ | ∃ P, IsCriticalSet P L ∧ filledCellCount P = m}

/-- Definitional unfolding of `LatinSquare.lcs`. -/
lemma lcs_def {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α) :
    L.lcs = sSup {m : ℕ | ∃ P, IsCriticalSet P L ∧ filledCellCount P = m} := by rfl

private lemma bddAbove_criticalSizes {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α) :
    BddAbove {m : ℕ | ∃ P, IsCriticalSet P L ∧ filledCellCount P = m} := by
  refine ⟨Fintype.card α ^ 2, ?_⟩
  rintro m ⟨P, _, rfl⟩; rw [sq]; exact filledCellCount_le_card_mul P

private lemma nonempty_criticalSizes {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α) :
    {m : ℕ | ∃ P, IsCriticalSet P L ∧ filledCellCount P = m}.Nonempty := by
  obtain ⟨P, hP⟩ := exists_isCriticalSet L; exact ⟨filledCellCount P, P, hP, rfl⟩

/-- The largest critical-set size of a Latin square on `α` is at most `(Fintype.card α) ^ 2`. -/
theorem lcs_le_card_sq {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α) :
    L.lcs ≤ Fintype.card α ^ 2 := by
  rw [lcs_def]; refine csSup_le (nonempty_criticalSizes L) ?_
  rintro m ⟨P, _, rfl⟩; rw [sq]; exact filledCellCount_le_card_mul P

/-- Every critical set `P` of `L` satisfies `filledCellCount P ≤ L.lcs`. -/
theorem filledCellCount_le_lcs_of_isCriticalSet {α : Type*} [Fintype α] [DecidableEq α]
    {P : α → α → Option α} {L : LatinSquare α} (hP : IsCriticalSet P L) :
    filledCellCount P ≤ L.lcs := le_csSup (bddAbove_criticalSizes L) ⟨P, hP, rfl⟩

/-- Every finite Latin square `L` admits a critical set attaining `filledCellCount P = L.lcs`. -/
theorem exists_isCriticalSet_filledCellCount_eq_lcs {α : Type*} [Fintype α] [DecidableEq α]
    (L : LatinSquare α) : ∃ P, IsCriticalSet P L ∧ filledCellCount P = L.lcs :=
  Nat.sSup_mem (nonempty_criticalSizes L) (bddAbove_criticalSizes L)

/-- The smallest critical-set size of `L` is at most the largest critical-set size of `L`. -/
theorem scs_le_lcs {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α) : L.scs ≤ L.lcs := by
  obtain ⟨P, hP, hcard⟩ := exists_isCriticalSet_filledCellCount_eq_scs L
  rw [← hcard]; exact filledCellCount_le_lcs_of_isCriticalSet hP

private lemma filledCellCount_mapPartial {α β : Type*} [Fintype α] [Fintype β]
    {L₁ : LatinSquare α} {L₂ : LatinSquare β} (φ : Isotopism L₁ L₂) (P : α → α → Option α) :
    filledCellCount (φ.mapPartial P) = filledCellCount P := by
  rw [filledCellCount_def, filledCellCount_def]
  refine Finset.card_equiv (φ.rowEquiv.symm.prodCongr φ.colEquiv.symm) fun ⟨r, c⟩ ↦ ?_
  simp [Isotopism.mapPartial_apply]

/-- Isotopic Latin squares linked by `φ : Isotopism L₁ L₂` satisfy `L₁.lcs = L₂.lcs`. -/
theorem Isotopism.lcs_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {L₁ : LatinSquare α} {L₂ : LatinSquare β} (φ : Isotopism L₁ L₂) : L₁.lcs = L₂.lcs := by
  rw [lcs_def, lcs_def]; congr 1; ext m; constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨φ.mapPartial P, φ.isCriticalSet_iff.mpr hP, filledCellCount_mapPartial φ P⟩
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨φ.symm.mapPartial Q, φ.symm.isCriticalSet_iff.mpr hQ,
      filledCellCount_mapPartial φ.symm Q⟩

/-- Isotopic Latin squares satisfy `L₁.lcs = L₂.lcs`. -/
theorem Isotopic.lcs_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {L₁ : LatinSquare α} {L₂ : LatinSquare β} (h : L₁.Isotopic L₂) : L₁.lcs = L₂.lcs :=
  let ⟨φ⟩ := h; φ.lcs_eq

/-- Parastrophy preserves the largest critical-set size of a finite Latin square. -/
theorem parastrophy_lcs {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm (Fin 3)) (L : LatinSquare α) : (parastrophy π L).lcs = L.lcs := by
  rw [lcs_def, lcs_def]; congr 1; ext m; constructor
  · rintro ⟨Q, hQ, rfl⟩
    have hQpls := hQ.isDefiningSet.1
    have hCrit : IsCriticalSet (parastrophyPartial π⁻¹ Q) L := by
      have h := (parastrophy_isCriticalSet_iff hQpls π⁻¹ (parastrophy π L)).mpr hQ
      simpa [← parastrophy_mul] using h
    exact ⟨parastrophyPartial π⁻¹ Q, hCrit,
      IsPartialLatinSquare.filledCellCount_parastrophyPartial hQpls π⁻¹⟩
  · rintro ⟨P, hP, rfl⟩
    have hPpls := hP.isDefiningSet.1
    exact ⟨parastrophyPartial π P, (parastrophy_isCriticalSet_iff hPpls π L).mpr hP,
      IsPartialLatinSquare.filledCellCount_parastrophyPartial hPpls π⟩

private lemma exists_latinSquare_fin (n : ℕ) : Nonempty (LatinSquare (Fin n)) := by
  cases n with
  | zero => exact ⟨⟨fun x ↦ Fin.elim0 x, fun x ↦ Fin.elim0 x, fun x ↦ Fin.elim0 x⟩⟩
  | succ k => exact ⟨LatinSquare.add (Fin (k + 1))⟩

/-- The maximum critical-set size `lcs(n)` over all Latin squares of order `n`. -/
noncomputable def lcsOrder (n : ℕ) : ℕ := sSup {m : ℕ | ∃ L : LatinSquare (Fin n), L.lcs = m}

/-- Definitional unfolding of `LatinSquare.lcsOrder`. -/
lemma lcsOrder_def (n : ℕ) :
    lcsOrder n = sSup {m : ℕ | ∃ L : LatinSquare (Fin n), L.lcs = m} := by rfl

private lemma bddAbove_lcsOrderSet (n : ℕ) :
    BddAbove {m : ℕ | ∃ L : LatinSquare (Fin n), L.lcs = m} := by
  refine ⟨n ^ 2, ?_⟩; rintro m ⟨L, rfl⟩; simpa using lcs_le_card_sq L

private lemma nonempty_lcsOrderSet (n : ℕ) :
    {m : ℕ | ∃ L : LatinSquare (Fin n), L.lcs = m}.Nonempty := by
  obtain ⟨L⟩ := exists_latinSquare_fin n; exact ⟨L.lcs, L, rfl⟩

/-- Every Latin square `L : LatinSquare (Fin n)` satisfies `L.lcs ≤ lcsOrder n`. -/
theorem lcs_le_lcsOrder {n : ℕ} (L : LatinSquare (Fin n)) : L.lcs ≤ lcsOrder n :=
  le_csSup (bddAbove_lcsOrderSet n) ⟨L, rfl⟩

/-- Every finite Latin square `L : LatinSquare α` satisfies `L.lcs ≤ lcsOrder (Fintype.card α)`. -/
theorem lcs_le_lcsOrder_card {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α) :
    L.lcs ≤ lcsOrder (Fintype.card α) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let L' : LatinSquare (Fin (Fintype.card α)) :=
    { toFun := fun u v ↦ e (L (e.symm u) (e.symm v))
      row_bijective := fun u ↦ e.bijective.comp ((L.row_bijective (e.symm u)).comp e.symm.bijective)
      col_bijective := fun v ↦
        e.bijective.comp ((L.col_bijective (e.symm v)).comp e.symm.bijective) }
  let φ : Isotopism L L' := ⟨e, e, e, fun i j ↦ by simp [L']⟩
  rw [φ.lcs_eq]; exact lcs_le_lcsOrder L'

/-- For every `n : ℕ`, some `L : LatinSquare (Fin n)` attains `L.lcs = lcsOrder n`. -/
theorem exists_latinSquare_lcs_eq_lcsOrder (n : ℕ) :
    ∃ L : LatinSquare (Fin n), L.lcs = lcsOrder n :=
  Nat.sSup_mem (nonempty_lcsOrderSet n) (bddAbove_lcsOrderSet n)

/-- Every critical set `P` of a finite Latin square `L` satisfies
`filledCellCount P ≤ lcsOrder (Fintype.card α)`. -/
theorem le_lcsOrder_of_isCriticalSet {α : Type*} [Fintype α] [DecidableEq α]
    {P : α → α → Option α} {L : LatinSquare α} (hP : IsCriticalSet P L) :
    filledCellCount P ≤ lcsOrder (Fintype.card α) :=
  (filledCellCount_le_lcs_of_isCriticalSet hP).trans (lcs_le_lcsOrder_card L)

/-- For every order `n`, the smallest critical-set size `scsOrder n` is at most `lcsOrder n`. -/
theorem scsOrder_le_lcsOrder (n : ℕ) : scsOrder n ≤ lcsOrder n := by
  obtain ⟨L, hL⟩ := exists_latinSquare_scs_eq_scsOrder n
  rw [← hL]; exact (scs_le_lcs L).trans (lcs_le_lcsOrder L)

/-- The maximum critical-set size over Latin squares of order `0` is `0`. -/
theorem lcsOrder_zero : lcsOrder 0 = 0 := by
  obtain ⟨L, hL⟩ := exists_latinSquare_lcs_eq_lcsOrder 0
  have hle : L.lcs ≤ 0 := by simpa using lcs_le_card_sq L
  omega

/-- The maximum critical-set size over Latin squares of order `1` is `0`. -/
theorem lcsOrder_one : lcsOrder 1 = 0 := by
  obtain ⟨L, hL⟩ := exists_latinSquare_lcs_eq_lcsOrder 1
  obtain ⟨P, hP, hcard⟩ := exists_isCriticalSet_filledCellCount_eq_lcs L
  have hnone : filledCells P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
    obtain ⟨L', hne, _⟩ := (isCriticalSet_iff.mp hP).2 p.1 p.2 (mem_filledCells_iff.mp hp)
    exact hne (ext fun _ _ ↦ Subsingleton.elim _ _)
  rw [← hL, ← hcard, filledCellCount_def, hnone, Finset.card_empty]

/-- The maximum critical-set size over Latin squares of order `2` is `1`. -/
theorem lcsOrder_two : lcsOrder 2 = 1 := by
  have hge : 1 ≤ lcsOrder 2 := by rw [← scsOrder_two]; exact scsOrder_le_lcsOrder 2
  have hle : lcsOrder 2 ≤ 1 := by
    obtain ⟨L, hL⟩ := exists_latinSquare_lcs_eq_lcsOrder 2
    obtain ⟨P, hP, hcard⟩ := exists_isCriticalSet_filledCellCount_eq_lcs L
    rw [← hL, ← hcard, filledCellCount_def]
    refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
    by_contra hne; rw [isCriticalSet_iff] at hP
    obtain ⟨L', hLne, hExt'⟩ := hP.2 p₁.1 p₁.2 (mem_filledCells_iff.mp hp₁)
    obtain ⟨s₂, hs₂⟩ := Option.isSome_iff_exists.mp (mem_filledCells_iff.mp hp₂)
    have hL'2 : L' p₂.1 p₂.2 = L p₂.1 p₂.2 := by
      have her : eraseCell P p₁.1 p₁.2 p₂.1 p₂.2 = some s₂ := by
        rw [eraseCell_ne P (Ne.symm hne), hs₂]
      exact (hExt' p₂.1 p₂.2 s₂ her).trans (hP.1.2.1 p₂.1 p₂.2 s₂ hs₂).symm
    refine hLne ((isCriticalSet_single_fin_two L p₂.1 p₂.2).isDefiningSet.2.2 L' fun r c s hs ↦ ?_)
    dsimp only at hs; split_ifs at hs with hrc
    rw [hrc.1, hrc.2, ← Option.some.inj hs]; exact hL'2
  omega

end LargestCriticalSet

/-! ### Latin interchanges (disjoint mates) and critical-set characterization -/

section LatinInterchange
variable {α β γ : Type*}

/-- Two partial Latin squares `P` and `P'` form a disjoint mate pair when they occupy the same
cells, disagree on every filled cell, and contain the same symbols in every row and every column. -/
def IsDisjointMate (P P' : α → β → Option γ) : Prop :=
  IsPartialLatinSquare P ∧ IsPartialLatinSquare P' ∧
    (∀ i j, (P i j).isSome ↔ (P' i j).isSome) ∧
    (∀ i j s, P i j = some s → P' i j ≠ some s) ∧
    (∀ i, LatinTrade.partialRowSymbols P i = LatinTrade.partialRowSymbols P' i) ∧
    (∀ j, LatinTrade.partialColSymbols P j = LatinTrade.partialColSymbols P' j)

/-- Definitional unfolding of `LatinSquare.IsDisjointMate`. -/
lemma isDisjointMate_def (P P' : α → β → Option γ) :
    IsDisjointMate P P' =
      (IsPartialLatinSquare P ∧ IsPartialLatinSquare P' ∧
        (∀ i j, (P i j).isSome ↔ (P' i j).isSome) ∧
        (∀ i j s, P i j = some s → P' i j ≠ some s) ∧
        (∀ i, LatinTrade.partialRowSymbols P i = LatinTrade.partialRowSymbols P' i) ∧
        (∀ j, LatinTrade.partialColSymbols P j = LatinTrade.partialColSymbols P' j)) := by rfl

/-- Characterization of `LatinSquare.IsDisjointMate`. -/
@[simp, grind =]
lemma isDisjointMate_iff {P P' : α → β → Option γ} :
    IsDisjointMate P P' ↔
      IsPartialLatinSquare P ∧ IsPartialLatinSquare P' ∧
        (∀ i j, (P i j).isSome ↔ (P' i j).isSome) ∧
        (∀ i j s, P i j = some s → P' i j ≠ some s) ∧
        (∀ i, LatinTrade.partialRowSymbols P i = LatinTrade.partialRowSymbols P' i) ∧
        (∀ j, LatinTrade.partialColSymbols P j = LatinTrade.partialColSymbols P' j) := Iff.rfl

/-- Symmetry of the disjoint-mate relation. -/
theorem IsDisjointMate.symm {P P' : α → β → Option γ} (h : IsDisjointMate P P') :
    IsDisjointMate P' P := by
  rw [isDisjointMate_iff] at h ⊢
  exact ⟨h.2.1, h.1, fun i j ↦ (h.2.2.1 i j).symm, fun i j s h' hP ↦ h.2.2.2.1 i j s hP h',
    fun i ↦ (h.2.2.2.2.1 i).symm, fun j ↦ (h.2.2.2.2.2 j).symm⟩

/-- `IsDisjointMate P P'` is equivalent to `(P, P')` forming a `2`-way `LatinTrade.IsLatinTrade`
indexed by `Bool`. -/
theorem isDisjointMate_iff_isLatinTrade {P P' : α → β → Option γ} :
    IsDisjointMate P P' ↔ LatinTrade.IsLatinTrade (fun b : Bool ↦ cond b P' P) := by
  rw [isDisjointMate_iff, LatinTrade.isLatinTrade_iff]; constructor
  · rintro ⟨hP, hP', hshape, hdisj, hrow, hcol⟩
    refine ⟨fun b ↦ by cases b <;> simpa,
      fun b₁ b₂ i j ↦ by cases b₁ <;> cases b₂ <;> simp [hshape],
      fun b₁ b₂ hne i j s hs ↦ ?_,
      fun b₁ b₂ i ↦ by cases b₁ <;> cases b₂ <;> simp [hrow],
      fun b₁ b₂ j ↦ by cases b₁ <;> cases b₂ <;> simp [hcol]⟩
    cases b₁ <;> cases b₂
    · exact (hne rfl).elim
    · exact hdisj i j s hs
    · exact fun hPs ↦ hdisj i j s hPs hs
    · exact (hne rfl).elim
  · rintro ⟨hpls, hshape, hdisj, hrow, hcol⟩
    exact ⟨hpls false, hpls true, hshape false true,
      fun i j s hs ↦ hdisj false true (by decide) i j s hs, hrow false true, hcol false true⟩

/-- A partial array `I` is a Latin interchange when it is nonempty and admits a disjoint mate. -/
def IsLatinInterchange (I : α → β → Option γ) : Prop :=
  (∃ r c, (I r c).isSome) ∧ ∃ I', IsDisjointMate I I'

/-- Definitional unfolding of `LatinSquare.IsLatinInterchange`. -/
lemma isLatinInterchange_def (I : α → β → Option γ) :
    IsLatinInterchange I = ((∃ r c, (I r c).isSome) ∧ ∃ I', IsDisjointMate I I') := by rfl

/-- Characterization of `LatinSquare.IsLatinInterchange`. -/
@[simp, grind =]
lemma isLatinInterchange_iff {I : α → β → Option γ} :
    IsLatinInterchange I ↔ (∃ r c, (I r c).isSome) ∧ ∃ I', IsDisjointMate I I' := Iff.rfl

/-- The difference partial array of `L₁` relative to `L₂`: keeps `some (L₁ r c)` at cells where
`L₁ r c ≠ L₂ r c` and `none` where they agree. -/
def diffPartial [DecidableEq α] (L₁ L₂ : α → α → α) (r c : α) : Option α :=
  if L₁ r c = L₂ r c then none else some (L₁ r c)

/-- Definitional unfolding of `LatinSquare.diffPartial`. -/
lemma diffPartial_def [DecidableEq α] (L₁ L₂ : α → α → α) :
    diffPartial L₁ L₂ = fun r c ↦ if L₁ r c = L₂ r c then none else some (L₁ r c) := by rfl

/-- Pointwise evaluation of `LatinSquare.diffPartial`. -/
@[simp, grind =]
lemma diffPartial_apply [DecidableEq α] (L₁ L₂ : α → α → α) (r c : α) :
    diffPartial L₁ L₂ r c = if L₁ r c = L₂ r c then none else some (L₁ r c) := by rfl

/-- Overriding a total array `L` with a partial array `Q` replaces each filled cell of `Q` by its
entry in `Q` and leaves empty cells of `Q` unchanged. -/
def overridePartial (L : α → α → α) (Q : α → α → Option α) (r c : α) : α :=
  (Q r c).getD (L r c)

/-- Definitional unfolding of `LatinSquare.overridePartial`. -/
lemma overridePartial_def (L : α → α → α) (Q : α → α → Option α) :
    overridePartial L Q = fun r c ↦ (Q r c).getD (L r c) := by rfl

/-- Pointwise evaluation of `LatinSquare.overridePartial`. -/
@[simp, grind =]
lemma overridePartial_apply (L : α → α → α) (Q : α → α → Option α) (r c : α) :
    overridePartial L Q r c = (Q r c).getD (L r c) := by rfl

/-- A partial array `I` is a Latin interchange in `L` when `L` extends `I` and `I` is a Latin
interchange. -/
def IsLatinInterchangeIn (I : α → α → Option α) (L : LatinSquare α) : Prop :=
  PartialExtends I L ∧ IsLatinInterchange I

/-- Definitional unfolding of `LatinSquare.IsLatinInterchangeIn`. -/
lemma isLatinInterchangeIn_def (I : α → α → Option α) (L : LatinSquare α) :
    IsLatinInterchangeIn I L = (PartialExtends I L ∧ IsLatinInterchange I) := by rfl

/-- Characterization of `LatinSquare.IsLatinInterchangeIn`. -/
@[simp, grind =]
lemma isLatinInterchangeIn_iff {I : α → α → Option α} {L : LatinSquare α} :
    IsLatinInterchangeIn I L ↔ PartialExtends I L ∧ IsLatinInterchange I := Iff.rfl

private lemma partialExtends_diffPartial [DecidableEq α] (L₁ L₂ : α → α → α) :
    PartialExtends (diffPartial L₁ L₂) L₁ := by
  intro r c s h; simp only [diffPartial_apply] at h; split_ifs at h; exact Option.some.inj h

private lemma partialRowSymbols_diffPartial_subset [DecidableEq α] (L₁ L₂ : LatinSquare α) (i : α) :
    LatinTrade.partialRowSymbols (diffPartial L₁ L₂) i ⊆
      LatinTrade.partialRowSymbols (diffPartial L₂ L₁) i := by
  intro s hs; obtain ⟨j, hj⟩ := LatinTrade.mem_partialRowSymbols_iff.mp hs
  simp only [diffPartial_apply] at hj; split_ifs at hj with hEq
  have h1 : L₁ i j = s := Option.some.inj hj
  obtain ⟨j', hj'⟩ := L₂.row_surjective i s
  refine LatinTrade.mem_partialRowSymbols_iff.mpr ⟨j', ?_⟩
  have hne : L₂ i j' ≠ L₁ i j' := fun heq ↦
    hEq (h1.trans (hj'.symm.trans
      (by rw [L₁.row_injective i (heq.symm.trans (hj'.trans h1.symm))])))
  rw [diffPartial_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, hj']

private lemma partialColSymbols_diffPartial_subset [DecidableEq α] (L₁ L₂ : LatinSquare α) (j : α) :
    LatinTrade.partialColSymbols (diffPartial L₁ L₂) j ⊆
      LatinTrade.partialColSymbols (diffPartial L₂ L₁) j := by
  intro s hs; obtain ⟨i, hi⟩ := LatinTrade.mem_partialColSymbols_iff.mp hs
  simp only [diffPartial_apply] at hi; split_ifs at hi with hEq
  have h1 : L₁ i j = s := Option.some.inj hi
  obtain ⟨i', hi'⟩ := L₂.col_surjective j s; dsimp only at hi'
  refine LatinTrade.mem_partialColSymbols_iff.mpr ⟨i', ?_⟩
  have hne : L₂ i' j ≠ L₁ i' j := fun heq ↦
    hEq (h1.trans (hi'.symm.trans
      (by rw [L₁.col_injective j (heq.symm.trans (hi'.trans h1.symm))])))
  rw [diffPartial_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, hi']

/-- For any two Latin squares `L₁, L₂`, their difference partial arrays `diffPartial L₁ L₂` and
`diffPartial L₂ L₁` are disjoint mates. -/
theorem isDisjointMate_diffPartial [DecidableEq α] (L₁ L₂ : LatinSquare α) :
    IsDisjointMate (diffPartial L₁ L₂) (diffPartial L₂ L₁) := by
  rw [isDisjointMate_iff]
  refine ⟨L₁.isPartialLatinSquare_of_partialExtends (partialExtends_diffPartial L₁ L₂),
    L₂.isPartialLatinSquare_of_partialExtends (partialExtends_diffPartial L₂ L₁),
    fun i j ↦ ?_, fun i j s h₁ h₂ ↦ ?_,
    fun i ↦ Set.Subset.antisymm (partialRowSymbols_diffPartial_subset L₁ L₂ i)
      (partialRowSymbols_diffPartial_subset L₂ L₁ i),
    fun j ↦ Set.Subset.antisymm (partialColSymbols_diffPartial_subset L₁ L₂ j)
      (partialColSymbols_diffPartial_subset L₂ L₁ j)⟩
  · by_cases h : L₁ i j = L₂ i j <;> simp [diffPartial_apply, h, eq_comm]
  · simp only [diffPartial_apply] at h₁ h₂; split_ifs at h₁ h₂ with hEq₁
    exact hEq₁ ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)

private lemma row_bijective_overridePartial {L : LatinSquare α} {I I' : α → α → Option α}
    (hExt : PartialExtends I L) (hMate : IsDisjointMate I I') (i : α) :
    Function.Bijective (overridePartial L I' i) := by
  rw [isDisjointMate_iff] at hMate
  refine ⟨fun j₁ j₂ hEq ↦ ?_, fun s ↦ ?_⟩
  · simp only [overridePartial_apply] at hEq
    cases h₁ : I' i j₁ with
    | none =>
      cases h₂ : I' i j₂ with
      | none => rw [h₁, h₂] at hEq; exact L.row_injective i hEq
      | some s₂ =>
        rw [h₁, h₂] at hEq
        have hs₂ : s₂ ∈ LatinTrade.partialRowSymbols I i := by
          rw [hMate.2.2.2.2.1 i]; exact ⟨j₂, h₂⟩
        obtain ⟨j₃, hj₃⟩ := LatinTrade.mem_partialRowSymbols_iff.mp hs₂
        have hj13 : j₃ = j₁ := L.row_injective i ((hExt i j₃ s₂ hj₃).trans hEq.symm)
        have hsome := (hMate.2.2.1 i j₁).mp (by simp [← hj13, hj₃])
        simp [h₁] at hsome
    | some s₁ =>
      cases h₂ : I' i j₂ with
      | none =>
        rw [h₁, h₂] at hEq
        have hs₁ : s₁ ∈ LatinTrade.partialRowSymbols I i := by
          rw [hMate.2.2.2.2.1 i]; exact ⟨j₁, h₁⟩
        obtain ⟨j₃, hj₃⟩ := LatinTrade.mem_partialRowSymbols_iff.mp hs₁
        have hj23 : j₃ = j₂ := L.row_injective i ((hExt i j₃ s₁ hj₃).trans hEq)
        have hsome := (hMate.2.2.1 i j₂).mp (by simp [← hj23, hj₃])
        simp [h₂] at hsome
      | some s₂ =>
        rw [h₁, h₂] at hEq; simp only [Option.getD_some] at hEq
        exact hMate.2.1.1 i j₁ j₂ s₁ h₁ (hEq ▸ h₂)
  · obtain ⟨j, hj⟩ := L.row_surjective i s
    cases h' : I' i j with
    | none => exact ⟨j, by simp [overridePartial_apply, h', hj]⟩
    | some _ =>
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ((hMate.2.2.1 i j).mpr (by simp [h']))
      have hts : t = s := (hExt i j t ht).symm.trans hj
      have hs : s ∈ LatinTrade.partialRowSymbols I' i := by
        rw [← hMate.2.2.2.2.1 i]; exact ⟨j, hts ▸ ht⟩
      obtain ⟨j', hj'⟩ := LatinTrade.mem_partialRowSymbols_iff.mp hs
      exact ⟨j', by simp [overridePartial_apply, hj']⟩

/-- Overriding a Latin square `L` with a disjoint mate `I'` of a partial subtable `I` of `L` yields
a Latin square. -/
theorem isLatinSquare_overridePartial {L : LatinSquare α} {I I' : α → α → Option α}
    (hExt : PartialExtends I L) (hMate : IsDisjointMate I I') :
    IsLatinSquare (overridePartial L I') := by
  refine ⟨row_bijective_overridePartial hExt hMate, fun j ↦ ?_⟩
  have hExtT : PartialExtends (fun r c ↦ I c r) L.transpose := fun r c s h ↦ hExt c r s h
  have hMateT : IsDisjointMate (fun r c ↦ I c r) (fun r c ↦ I' c r) := by
    rw [isDisjointMate_iff] at hMate ⊢
    exact ⟨⟨hMate.1.2, hMate.1.1⟩, ⟨hMate.2.1.2, hMate.2.1.1⟩, fun i k ↦ hMate.2.2.1 k i,
      fun i k s h ↦ hMate.2.2.2.1 k i s h,
      fun i ↦ hMate.2.2.2.2.2 i, fun k ↦ hMate.2.2.2.2.1 k⟩
  exact row_bijective_overridePartial hExtT hMateT j

/-- Overriding `L` with a nonempty disjoint mate `I'` produces a table distinct from `L`. -/
theorem overridePartial_ne_of_isSome {L : LatinSquare α} {I I' : α → α → Option α}
    (hExt : PartialExtends I L) (hMate : IsDisjointMate I I')
    (hne : ∃ r c, (I r c).isSome) : overridePartial L I' ≠ L := by
  obtain ⟨r, c, hrc⟩ := hne
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hrc
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp ((hMate.2.2.1 r c).mp hrc)
  intro hEq
  have hval := congrFun (congrFun hEq r) c
  simp only [overridePartial_apply, hs', Option.getD_some] at hval
  exact hMate.2.2.2.1 r c s hs (by rw [hs', hval, hExt r c s hs])

/-- Taking the difference between `L` and `overridePartial L I'` recovers `I`. -/
theorem diffPartial_overridePartial [DecidableEq α] {L : LatinSquare α} {I I' : α → α → Option α}
    (hExt : PartialExtends I L) (hMate : IsDisjointMate I I') :
    diffPartial L (overridePartial L I') = I := by
  funext r c; rw [diffPartial_apply, overridePartial_apply]
  cases h : I r c with
  | none =>
    have h' : I' r c = none := by
      cases h2 : I' r c with
      | none => rfl
      | some s' => have := (hMate.2.2.1 r c).mpr (by simp [h2]); simp [h] at this
    simp [h']
  | some s =>
    have hL : L r c = s := hExt r c s h
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp ((hMate.2.2.1 r c).mp (by simp [h]))
    have hne : L r c ≠ s' := fun hEq ↦ hMate.2.2.2.1 r c s h (by rw [hs', ← hEq, hL])
    rw [hs', Option.getD_some, ite_eq_right_iff.mpr fun hEq ↦ (hne hEq).elim, hL]

/-- A partial array `I` is a Latin interchange in `L` if and only if `I = diffPartial L L'` for
some Latin square `L' ≠ L`. -/
theorem isLatinInterchangeIn_iff_exists_ne_diffPartial [DecidableEq α]
    {I : α → α → Option α} {L : LatinSquare α} :
    IsLatinInterchangeIn I L ↔ ∃ L' : LatinSquare α, L' ≠ L ∧ I = diffPartial L L' := by
  rw [isLatinInterchangeIn_iff, isLatinInterchange_iff]; constructor
  · rintro ⟨hExt, hne, I', hMate⟩
    have hLS := isLatinSquare_overridePartial hExt hMate
    exact ⟨⟨overridePartial L I', hLS.1, hLS.2⟩,
      fun hEq ↦ overridePartial_ne_of_isSome hExt hMate hne (congrArg LatinSquare.toFun hEq),
      (diffPartial_overridePartial hExt hMate).symm⟩
  · rintro ⟨L', hne, rfl⟩
    refine ⟨partialExtends_diffPartial L L', ?_, diffPartial L' L, isDisjointMate_diffPartial L L'⟩
    have hex : ∃ r c, L r c ≠ L' r c := by
      by_contra h; push Not at h; exact hne (ext fun r c ↦ (h r c).symm)
    obtain ⟨r, c, hrc⟩ := hex; exact ⟨r, c, by simp [diffPartial_apply, hrc]⟩

/-- Critical-set characterization via Latin interchanges: a partial subtable `P` of `L` is a
critical set of `L` if and only if `P` meets every Latin interchange in `L` and every filled cell
of `P` is the unique intersection of `P` with some Latin interchange in `L`. -/
theorem isCriticalSet_iff_interchange [DecidableEq α] {P : α → α → Option α} {L : LatinSquare α}
    (hExt : PartialExtends P L) :
    IsCriticalSet P L ↔
      (∀ I, IsLatinInterchangeIn I L → ∃ r c, (P r c).isSome ∧ (I r c).isSome) ∧
      (∀ r c, (P r c).isSome →
        ∃ I, IsLatinInterchangeIn I L ∧ (I r c).isSome ∧
          ∀ r' c', (P r' c').isSome → (I r' c').isSome → r' = r ∧ c' = c) := by
  have hExt_iff : ∀ L' : LatinSquare α,
      PartialExtends P L' ↔ ¬ ∃ r c, (P r c).isSome ∧ (diffPartial L L' r c).isSome := fun L' ↦ by
    refine ⟨fun hP' ⟨r, c, hrc, hdiff⟩ ↦ ?_, fun hnot r c s hs ↦ ?_⟩
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hrc
      simp [diffPartial_apply, hExt r c s hs, hP' r c s hs] at hdiff
    · by_contra hne
      exact hnot ⟨r, c, by simp [hs], by simp [diffPartial_apply, hExt r c s hs, Ne.symm hne]⟩
  rw [isCriticalSet_iff, isDefiningSet_iff_partialExtends]; constructor
  · rintro ⟨⟨_, huniq⟩, hmin⟩
    refine ⟨fun I hI ↦ ?_, fun r c hrc ↦ ?_⟩
    · obtain ⟨L', hne, rfl⟩ := isLatinInterchangeIn_iff_exists_ne_diffPartial.mp hI
      by_contra hnot; exact hne (huniq L' ((hExt_iff L').mpr hnot))
    · obtain ⟨L', hne, hExt'⟩ := hmin r c hrc
      have hI := isLatinInterchangeIn_iff_exists_ne_diffPartial.mpr ⟨L', hne, rfl⟩
      have huniqRC : ∀ r' c', (P r' c').isSome → (diffPartial L L' r' c').isSome →
          r' = r ∧ c' = c := fun r' c' hP' hdiff ↦ by
        by_contra hpair; obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp hP'
        have her : eraseCell P r c r' c' = some s' := by
          rw [eraseCell_ne P (fun h ↦ hpair (Prod.mk.inj h)), hs']
        simp [diffPartial_apply, (hExt r' c' s' hs').trans (hExt' r' c' s' her).symm] at hdiff
      have hmeet : ∃ r' c', (P r' c').isSome ∧ (diffPartial L L' r' c').isSome := by
        by_contra hnot; exact hne (huniq L' ((hExt_iff L').mpr hnot))
      obtain ⟨r', c', hP', hdiff⟩ := hmeet
      obtain ⟨rfl, rfl⟩ := huniqRC r' c' hP' hdiff
      exact ⟨diffPartial L L', hI, hdiff, huniqRC⟩
  · rintro ⟨hhit, hsole⟩
    refine ⟨⟨hExt, fun L' hP' ↦ ?_⟩, fun r c hrc ↦ ?_⟩
    · by_contra hne
      exact ((hExt_iff L').mp hP')
        (hhit _ (isLatinInterchangeIn_iff_exists_ne_diffPartial.mpr ⟨L', hne, rfl⟩))
    · obtain ⟨I, hI, _, huniqRC⟩ := hsole r c hrc
      obtain ⟨L', hne, rfl⟩ := isLatinInterchangeIn_iff_exists_ne_diffPartial.mp hI
      refine ⟨L', hne, fun r' c' s' hs' ↦ ?_⟩
      rw [eraseCell_apply] at hs'; split_ifs at hs' with hpair
      have hEq : L r' c' = L' r' c' := by
        by_contra hne'
        exact hpair (huniqRC r' c' (by simp [hs']) (by simp [diffPartial_apply, hne']))
      exact hEq.symm.trans (hExt r' c' s' hs')

/-! ### Minimum degree and volume bounds for Latin interchanges -/

/-- Every nonempty row of a disjoint mate contains at least `2` symbols. -/
theorem two_le_card_row_of_isDisjointMate [Fintype β] [DecidableEq γ]
    {I I' : α → β → Option γ} (hMate : IsDisjointMate I I')
    {i : α} {j : β} (hij : (I i j).isSome) :
    2 ≤ (LatinTrade.partialRowSymbolFinset I i).card := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hij
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp ((hMate.2.2.1 i j).mp hij)
  have hne : s ≠ s' := fun hEq ↦ hMate.2.2.2.1 i j s hs (hEq ▸ hs')
  have hs'Mem : s' ∈ LatinTrade.partialRowSymbolFinset I i := by
    have hset : s' ∈ LatinTrade.partialRowSymbols I i := by
      rw [hMate.2.2.2.2.1 i]; exact ⟨j, hs'⟩
    exact LatinTrade.mem_partialRowSymbolFinset_iff.mpr
      (LatinTrade.mem_partialRowSymbols_iff.mp hset)
  exact Finset.one_lt_card.mpr
    ⟨s, LatinTrade.mem_partialRowSymbolFinset_iff.mpr ⟨j, hs⟩, s', hs'Mem, hne⟩

/-- Every nonempty column of a disjoint mate contains at least `2` symbols. -/
theorem two_le_card_col_of_isDisjointMate [Fintype α] [DecidableEq γ]
    {I I' : α → β → Option γ} (hMate : IsDisjointMate I I')
    {i : α} {j : β} (hij : (I i j).isSome) :
    2 ≤ (LatinTrade.partialColSymbolFinset I j).card := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hij
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp ((hMate.2.2.1 i j).mp hij)
  have hne : s ≠ s' := fun hEq ↦ hMate.2.2.2.1 i j s hs (hEq ▸ hs')
  have hs'Mem : s' ∈ LatinTrade.partialColSymbolFinset I j := by
    have hset : s' ∈ LatinTrade.partialColSymbols I j := by
      rw [hMate.2.2.2.2.2 j]; exact ⟨i, hs'⟩
    exact LatinTrade.mem_partialColSymbolFinset_iff.mpr
      (LatinTrade.mem_partialColSymbols_iff.mp hset)
  exact Finset.one_lt_card.mpr
    ⟨s, LatinTrade.mem_partialColSymbolFinset_iff.mpr ⟨i, hs⟩, s', hs'Mem, hne⟩

/-- Every symbol occurring in a disjoint mate occurs in at least `2` cells. -/
theorem two_le_card_symbolCells_of_isDisjointMate [Fintype α] [Fintype β] [DecidableEq γ]
    {I I' : α → β → Option γ} (hMate : IsDisjointMate I I')
    {i : α} {j : β} {s : γ} (h : I i j = some s) :
    2 ≤ (symbolCells I s).card := by
  have hsRow : s ∈ LatinTrade.partialRowSymbols I' i := by
    rw [← hMate.2.2.2.2.1 i]; exact ⟨j, h⟩
  obtain ⟨j', hj'⟩ := LatinTrade.mem_partialRowSymbols_iff.mp hsRow
  have hjne : j ≠ j' := fun hEq ↦ hMate.2.2.2.1 i j s h (hEq ▸ hj')
  have hsCol : s ∈ LatinTrade.partialColSymbols I j' := by
    rw [hMate.2.2.2.2.2 j']; exact ⟨i, hj'⟩
  obtain ⟨i', hi'⟩ := LatinTrade.mem_partialColSymbols_iff.mp hsCol
  exact Finset.one_lt_card.mpr ⟨(i, j), mem_symbolCells_iff.mpr h, (i', j'),
    mem_symbolCells_iff.mpr hi', fun hEq ↦ hjne (Prod.mk.inj hEq).2⟩

/-- Every finite Latin interchange has at least `4` filled cells. -/
theorem four_le_filledCellCount_of_isLatinInterchange [Fintype α] [Fintype β]
    {I : α → β → Option γ} (hI : IsLatinInterchange I) :
    4 ≤ filledCellCount I := by
  classical
  obtain ⟨⟨i₀, j₀, hij₀⟩, I', hMate⟩ := hI
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hij₀
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp ((hMate.2.2.1 i₀ j₀).mp hij₀)
  have hss' : s ≠ s' := fun hEq ↦ hMate.2.2.2.1 i₀ j₀ s hs (hEq ▸ hs')
  have hs'Col : s' ∈ LatinTrade.partialColSymbols I j₀ := by
    rw [hMate.2.2.2.2.2 j₀]; exact ⟨i₀, hs'⟩
  obtain ⟨i₁, hi₁⟩ := LatinTrade.mem_partialColSymbols_iff.mp hs'Col
  have hi01 : i₀ ≠ i₁ := fun hEq ↦ hss' (Option.some.inj (hs.symm.trans (hEq ▸ hi₁)))
  have hrow₀ : 2 ≤ (Finset.univ.filter fun j ↦ (I i₀ j).isSome).card := by
    rw [← LatinTrade.card_partialRowSymbolFinset hMate.1 i₀]
    exact two_le_card_row_of_isDisjointMate hMate hij₀
  have hrow₁ : 2 ≤ (Finset.univ.filter fun j ↦ (I i₁ j).isSome).card := by
    rw [← LatinTrade.card_partialRowSymbolFinset hMate.1 i₁]
    exact two_le_card_row_of_isDisjointMate hMate (by rw [hi₁]; rfl)
  rw [filledCellCount_eq_sum_row]
  have hsdiff := Finset.sum_sdiff (Finset.subset_univ ({i₀, i₁} : Finset α))
    (f := fun i ↦ (Finset.univ.filter fun j ↦ (I i j).isSome).card)
  calc 4 = 2 + 2 := rfl
    _ ≤ (Finset.univ.filter fun j ↦ (I i₀ j).isSome).card +
          (Finset.univ.filter fun j ↦ (I i₁ j).isSome).card := Nat.add_le_add hrow₀ hrow₁
    _ = ∑ i ∈ ({i₀, i₁} : Finset α), (Finset.univ.filter fun j ↦ (I i j).isSome).card := by
          rw [Finset.sum_pair hi01]
    _ ≤ ∑ i : α, (Finset.univ.filter fun j ↦ (I i j).isSome).card := hsdiff ▸ Nat.le_add_left _ _

end LatinInterchange

end LatinSquare
