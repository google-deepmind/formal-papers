module

public import Mathlib.Data.Finset.Sort
public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.RepresentationTheory.Symmetric.RowColumnSubgroup

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Finiteness.Quotient

/-!
# Column-Tabloid Space and Fulton's Garnir Presentation

This module develops the column-tabloid representation $M^\mu_R$ of the symmetric group
$S_n = \mathrm{Equiv.Perm}(\mathrm{Fin}\, n)$ over an arbitrary commutative ring $R$, together with
Fulton's Garnir elements $g^t_{c,k}$ and the associated Garnir submodules, subrepresentations, and
quotient representations.

1. **Column-strict tableaux**: A `μ`-tableau `t` is column-strict
   (`TauCeti.YoungTableau.IsColumnStrict`) when its entries increase strictly down every column.
   Sorting each column yields the unique column-strict representative `TauCeti.YoungTableau.sortCol`
   in the column-group orbit of `t`, realized by `TauCeti.YoungTableau.colSortPerm t`.
2. **Column-tabloid space $M^\mu_R$**: Quotienting `YoungTableau μ →₀ R` by the alternating
   column-transposition relations (`SymmetricGroup.columnRelationSubmodule`) gives
   `SymmetricGroup.columnTabloidSpace R μ` with representation
   `SymmetricGroup.columnTabloidRep R μ` and partition-indexed `FDRep` bundle
   `SymmetricGroup.columnTabloidModule`. Over every commutative ring $R$, the column tabloids of
   column-strict tableaux form a free $R$-basis (`SymmetricGroup.columnTabloidBasis`), giving
   `SymmetricGroup.finrank_columnTabloidSpace` over any field.
3. **Fulton's Garnir elements and submodules**: For adjacent columns $c, c + 1$ and
   $k \le \mu.\mathrm{colLen}(c + 1)$, `SymmetricGroup.colExchangeCellPerm` exchanges a $k$-subset
   of column $c$ in increasing order with the top $k$ cells of column $c + 1$, defining
   `TauCeti.YoungTableau.colExchange` and `TauCeti.YoungTableau.fultonGarnir`, with relabeling
   equivariance, swap antisymmetry, maximal column-group equivariance, and `FDRep` quotients.

## Main declarations

* `TauCeti.YoungTableau.IsColumnStrict`, `TauCeti.YoungTableau.sortCol`,
  `TauCeti.YoungTableau.colSortPerm`,
  `TauCeti.YoungTableau.eq_of_isColumnStrict_of_mem_colSubgroup`.
* `SymmetricGroup.columnRelationSubmodule`, `SymmetricGroup.columnTabloidSpace`,
  `SymmetricGroup.columnTabloid`, `SymmetricGroup.columnTabloidRep`,
  `SymmetricGroup.columnTabloidModule`, `SymmetricGroup.columnTabloidCoord`,
  `SymmetricGroup.columnTabloidBasisEquiv`, `SymmetricGroup.columnTabloidBasis`,
  `SymmetricGroup.finrank_columnTabloidSpace`.
* `SymmetricGroup.colExchangeCellPerm`, `TauCeti.YoungTableau.colExchange`,
  `TauCeti.YoungTableau.fultonGarnir`, `SymmetricGroup.columnTabloidRep_fultonGarnir`,
  `TauCeti.YoungTableau.fultonGarnir_max_relabel_of_mem_colSubgroup`.
* `SymmetricGroup.garnirColSubmodule`, `SymmetricGroup.garnirMinColSubmodule`,
  `SymmetricGroup.garnirMaxColSubmodule`, `SymmetricGroup.garnirSubmodule`,
  `SymmetricGroup.garnirMinSubmodule`, `SymmetricGroup.garnirMaxSubmodule`,
  `SymmetricGroup.garnirColSubrepresentation`, `SymmetricGroup.garnirSubrepresentation`,
  `SymmetricGroup.garnirMinSubrepresentation`, `SymmetricGroup.garnirMaxSubrepresentation`,
  `SymmetricGroup.garnirMaxColSubmodule_eq_span_columnStrict`,
  `SymmetricGroup.garnirMaxSubmodule_eq_span_columnStrict`, `SymmetricGroup.garnirQuotientModule`,
  `SymmetricGroup.garnirMinQuotientModule`, `SymmetricGroup.garnirMaxQuotientModule`.

## References

* Tamar Friedmann, Phil Hanlon, Michelle L. Wachs, *A New Presentation for Specht Modules with
  Distinct Parts*, arXiv:2307.00587 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

/-! ## Column-strict tableaux and column sorting -/

namespace TauCeti.YoungTableau

open TauCeti

variable {μ : YoungDiagram}

/-- A `μ`-tableau `t` is **column-strict** if its labels increase strictly from top to bottom
within every column of `μ`. -/
def IsColumnStrict (t : YoungTableau μ) : Prop :=
  ∀ c₁ c₂ : ↥μ.cells,
    (c₁ : ℕ × ℕ).2 = (c₂ : ℕ × ℕ).2 → (c₁ : ℕ × ℕ).1 < (c₂ : ℕ × ℕ).1 → t c₁ < t c₂

/-- Definitional unfolding of `TauCeti.YoungTableau.IsColumnStrict`. -/
theorem isColumnStrict_def (t : YoungTableau μ) :
    t.IsColumnStrict = ∀ c₁ c₂ : ↥μ.cells,
      (c₁ : ℕ × ℕ).2 = (c₂ : ℕ × ℕ).2 → (c₁ : ℕ × ℕ).1 < (c₂ : ℕ × ℕ).1 → t c₁ < t c₂ := (rfl)

/-- Pointwise characterization of `TauCeti.YoungTableau.IsColumnStrict`. -/
@[simp, grind =]
theorem isColumnStrict_iff {t : YoungTableau μ} :
    t.IsColumnStrict ↔ ∀ c₁ c₂ : ↥μ.cells,
      (c₁ : ℕ × ℕ).2 = (c₂ : ℕ × ℕ).2 → (c₁ : ℕ × ℕ).1 < (c₂ : ℕ × ℕ).1 → t c₁ < t c₂ := Iff.rfl

/-- Decidability of column-strictness for a tableau on a finite Young diagram. -/
instance instDecidableIsColumnStrict (t : YoungTableau μ) : Decidable t.IsColumnStrict :=
  decidable_of_iff _ isColumnStrict_iff.symm

/-- Every standard Young tableau is column-strict. -/
theorem isColumnStrict_of_standardYoungTableau (t : StandardYoungTableau μ) :
    t.toTableau.IsColumnStrict := by
  rintro ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩ hcol hrow; dsimp only at hcol hrow; subst hcol
  simpa only [StandardYoungTableau.toTableau_apply] using
    t.col_strict hrow ((YoungDiagram.mem_cells _).mp h₂)

private def colLabels (t : YoungTableau μ) (j : ℕ) : Finset (Fin μ.card) :=
  Finset.univ.filter fun k ↦ colIndex t k = j

private theorem card_colLabels (t : YoungTableau μ) (j : ℕ) :
    (colLabels t j).card = μ.colLen j :=
  card_filter_colIndex_eq t j

private theorem mem_colLabels {t : YoungTableau μ} {j : ℕ} {k : Fin μ.card} :
    k ∈ colLabels t j ↔ colIndex t k = j := by
  simp [colLabels]

private theorem colLabels_relabel_of_mem_colSubgroup {t : YoungTableau μ}
    {β : Equiv.Perm (Fin μ.card)} (hβ : β ∈ colSubgroup t) (j : ℕ) :
    colLabels (relabel β t) j = colLabels t j := by
  ext k; rw [mem_colLabels, mem_colLabels, colIndex_relabel, mem_colSubgroup.mp (inv_mem hβ) k]

private theorem fst_lt_colLen_snd (c : ↥μ.cells) : (c : ℕ × ℕ).1 < μ.colLen (c : ℕ × ℕ).2 :=
  YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp c.property)

private theorem orderIsoOfFin_symm_val_congr {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    {k₁ k₂ : ℕ} (h₁ : s₁.card = k₁) (h₂ : s₂.card = k₂) (hs : s₁ = s₂) {x : α}
    (hx₁ : x ∈ s₁) (hx₂ : x ∈ s₂) :
    ((s₁.orderIsoOfFin h₁).symm ⟨x, hx₁⟩ : ℕ) = ((s₂.orderIsoOfFin h₂).symm ⟨x, hx₂⟩ : ℕ) := by
  subst hs; cases h₁.symm.trans h₂; rfl

private theorem orderEmbOfFin_congr {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    {k : ℕ} (h₁ : s₁.card = k) (h₂ : s₂.card = k) (hs : s₁ = s₂) (i : Fin k) :
    s₁.orderEmbOfFin h₁ i = s₂.orderEmbOfFin h₂ i := by
  subst hs; rfl

private def sortColFun (t : YoungTableau μ) (c : ↥μ.cells) : Fin μ.card :=
  (colLabels t (c : ℕ × ℕ).2).orderEmbOfFin (card_colLabels t (c : ℕ × ℕ).2)
    ⟨(c : ℕ × ℕ).1, fst_lt_colLen_snd c⟩

private def sortColInv (t : YoungTableau μ) (k : Fin μ.card) : ↥μ.cells :=
  let j := colIndex t k
  let r := ((colLabels t j).orderIsoOfFin (card_colLabels t j)).symm ⟨k, mem_colLabels.mpr rfl⟩
  ⟨(r.val, j), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr r.isLt)⟩

private theorem colIndex_sortColFun (t : YoungTableau μ) (c : ↥μ.cells) :
    colIndex t (sortColFun t c) = (c : ℕ × ℕ).2 :=
  mem_colLabels.mp (Finset.orderEmbOfFin_mem (colLabels t (c : ℕ × ℕ).2)
    (card_colLabels t (c : ℕ × ℕ).2) ⟨(c : ℕ × ℕ).1, fst_lt_colLen_snd c⟩)

private theorem sortColInv_sortColFun (t : YoungTableau μ) (c : ↥μ.cells) :
    sortColInv t (sortColFun t c) = c := by
  have hj : colIndex t (sortColFun t c) = (c : ℕ × ℕ).2 := colIndex_sortColFun t c
  refine Subtype.ext (Prod.ext ?_ hj)
  have hmem' : sortColFun t c ∈ colLabels t (c : ℕ × ℕ).2 := mem_colLabels.mpr hj
  change (((colLabels t (colIndex t (sortColFun t c))).orderIsoOfFin
    (card_colLabels t (colIndex t (sortColFun t c)))).symm
      ⟨sortColFun t c, mem_colLabels.mpr rfl⟩ : ℕ) = (c : ℕ × ℕ).1
  rw [orderIsoOfFin_symm_val_congr (card_colLabels t _) (card_colLabels t _)
    (congrArg (colLabels t) hj) (mem_colLabels.mpr rfl) hmem']
  have hval : (⟨sortColFun t c, hmem'⟩ : ↥(colLabels t (c : ℕ × ℕ).2)) =
      (colLabels t (c : ℕ × ℕ).2).orderIsoOfFin (card_colLabels t (c : ℕ × ℕ).2)
        ⟨(c : ℕ × ℕ).1, fst_lt_colLen_snd c⟩ := Subtype.ext rfl
  rw [hval, OrderIso.symm_apply_apply]

private theorem sortColFun_sortColInv (t : YoungTableau μ) (k : Fin μ.card) :
    sortColFun t (sortColInv t k) = k := by
  set j := colIndex t k
  set r := ((colLabels t j).orderIsoOfFin (card_colLabels t j)).symm ⟨k, mem_colLabels.mpr rfl⟩
  change (colLabels t j).orderEmbOfFin (card_colLabels t j) ⟨r.val, _⟩ = k
  rw [show (⟨r.val, fst_lt_colLen_snd (sortColInv t k)⟩ : Fin (μ.colLen j)) = r from Fin.ext rfl,
    ← Finset.coe_orderIsoOfFin_apply]
  exact congrArg Subtype.val (OrderIso.apply_symm_apply
    ((colLabels t j).orderIsoOfFin (card_colLabels t j)) ⟨k, mem_colLabels.mpr rfl⟩)

/-- The unique column-strict tableau obtained by sorting each column of `t` in strictly increasing
order. -/
def sortCol (t : YoungTableau μ) : YoungTableau μ :=
  ⟨sortColFun t, sortColInv t, sortColInv_sortColFun t, sortColFun_sortColInv t⟩

/-- Evaluating `sortCol t` on a cell `c` returns the `c.1`-th smallest label in column `c.2`. -/
theorem sortCol_apply (t : YoungTableau μ) (c : ↥μ.cells) :
    sortCol t c = (Finset.univ.filter fun k ↦ colIndex t k = (c : ℕ × ℕ).2).orderEmbOfFin
      (card_filter_colIndex_eq t (c : ℕ × ℕ).2)
      ⟨(c : ℕ × ℕ).1,
        YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp c.property)⟩ := by
  rfl

/-- Sorting every column of `t` produces a column-strict tableau. -/
theorem sortCol_isColumnStrict (t : YoungTableau μ) : (sortCol t).IsColumnStrict := by
  rintro ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩ hcol hrow; dsimp only at hcol hrow; subst hcol
  rw [sortCol_apply, sortCol_apply]
  exact ((Finset.univ.filter fun k ↦ colIndex t k = j₁).orderEmbOfFin
    (card_filter_colIndex_eq t j₁)).lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hrow)

/-- The unique permutation in `colSubgroup t` carrying `t` to `sortCol t`. -/
def colSortPerm (t : YoungTableau μ) : Equiv.Perm (Fin μ.card) := relabelPerm t (sortCol t)

/-- Definitional unfolding of `TauCeti.YoungTableau.colSortPerm`. -/
theorem colSortPerm_def (t : YoungTableau μ) : colSortPerm t = relabelPerm t (sortCol t) := (rfl)

/-- `colSortPerm t` preserves every column of `t`. -/
theorem colSortPerm_mem_colSubgroup (t : YoungTableau μ) : colSortPerm t ∈ colSubgroup t :=
  mem_colSubgroup.mpr fun k ↦ by
    rw [colSortPerm_def, relabelPerm_apply]
    exact (colIndex_sortColFun t (t.symm k)).trans (colIndex_def t k).symm

/-- Relabeling `t` by `colSortPerm t` yields `sortCol t`. -/
@[simp]
theorem relabel_colSortPerm (t : YoungTableau μ) : relabel (colSortPerm t) t = sortCol t :=
  relabel_relabelPerm t (sortCol t)

/-- Sorting the columns of a column-strict tableau leaves it unchanged. -/
theorem sortCol_of_isColumnStrict {t : YoungTableau μ} (ht : t.IsColumnStrict) :
    sortCol t = t := Equiv.ext fun c ↦ by
  set j := (c : ℕ × ℕ).2
  let f : Fin (μ.colLen j) → Fin μ.card := fun r ↦
    t ⟨(r.val, j), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr r.isLt)⟩
  have hfs : ∀ r, f r ∈ Finset.univ.filter fun k ↦ colIndex t k = j := fun r ↦ by simp [f]
  have hmono : StrictMono f := fun r₁ r₂ hlt ↦ ht _ _ rfl hlt
  rw [sortCol_apply]
  exact (congrFun (Finset.orderEmbOfFin_unique (card_filter_colIndex_eq t j) hfs hmono)
    ⟨(c : ℕ × ℕ).1, fst_lt_colLen_snd c⟩).symm

/-- Relabeling `t` by an element of its column group does not change `sortCol t`. -/
theorem sortCol_relabel_of_mem_colSubgroup {t : YoungTableau μ}
    {β : Equiv.Perm (Fin μ.card)} (hβ : β ∈ colSubgroup t) :
    sortCol (relabel β t) = sortCol t := Equiv.ext fun c ↦ by
  rw [sortCol_apply, sortCol_apply]
  exact orderEmbOfFin_congr (card_filter_colIndex_eq (relabel β t) (c : ℕ × ℕ).2)
    (card_filter_colIndex_eq t (c : ℕ × ℕ).2)
    (colLabels_relabel_of_mem_colSubgroup hβ (c : ℕ × ℕ).2) _

/-- Two column-strict tableaux in the same column-group orbit are equal, and the witnessing
column permutation is the identity. -/
theorem eq_of_isColumnStrict_of_mem_colSubgroup {t u : YoungTableau μ}
    (ht : t.IsColumnStrict) (hu : u.IsColumnStrict)
    {β : Equiv.Perm (Fin μ.card)} (hβ : β ∈ colSubgroup t) (hrel : relabel β t = u) :
    β = 1 ∧ t = u := by
  have htu : t = u := (sortCol_of_isColumnStrict ht).symm.trans
    ((sortCol_relabel_of_mem_colSubgroup hβ).symm.trans
      ((congrArg sortCol hrel).trans (sortCol_of_isColumnStrict hu)))
  refine ⟨Equiv.ext fun k ↦ ?_, htu⟩
  simpa only [relabel_apply, Equiv.apply_symm_apply, Equiv.Perm.one_apply] using
    congrFun (congrArg DFunLike.coe (hrel.trans htu.symm)) (t.symm k)

/-- The column-sorting permutation of a column-strict tableau is the identity. -/
theorem colSortPerm_of_isColumnStrict {t : YoungTableau μ} (ht : t.IsColumnStrict) :
    colSortPerm t = 1 :=
  Equiv.ext fun k ↦ by
    rw [colSortPerm_def, relabelPerm_apply, sortCol_of_isColumnStrict ht,
      Equiv.apply_symm_apply, Equiv.Perm.one_apply]

/-- Relabeling `t` by `β ∈ colSubgroup t` right-multiplies `colSortPerm t` by `β⁻¹`. -/
theorem colSortPerm_relabel_of_mem_colSubgroup {t : YoungTableau μ}
    {β : Equiv.Perm (Fin μ.card)} (hβ : β ∈ colSubgroup t) :
    colSortPerm (relabel β t) = colSortPerm t * β⁻¹ :=
  Equiv.ext fun k ↦ by
    rw [colSortPerm_def, relabelPerm_apply, sortCol_relabel_of_mem_colSubgroup hβ,
      relabel_symm_apply, Equiv.Perm.mul_apply, colSortPerm_def, relabelPerm_apply]

/-- The sign of `colSortPerm (relabel β t)` for `β ∈ colSubgroup t` multiplies by `sign β`. -/
theorem sign_colSortPerm_relabel_of_mem_colSubgroup {t : YoungTableau μ}
    {β : Equiv.Perm (Fin μ.card)} (hβ : β ∈ colSubgroup t) :
    Equiv.Perm.sign (colSortPerm (relabel β t)) =
      Equiv.Perm.sign β * Equiv.Perm.sign (colSortPerm t) := by
  rw [colSortPerm_relabel_of_mem_colSubgroup hβ, map_mul, Equiv.Perm.sign_inv, mul_comm]

private theorem colSubgroup_swap_induction (t : YoungTableau μ)
    {P : Equiv.Perm (Fin μ.card) → Prop} (h1 : P 1)
    (hswap : ∀ {σ : Equiv.Perm (Fin μ.card)} {x y : Fin μ.card},
      σ ∈ colSubgroup t → x ≠ y → colIndex t x = colIndex t y → P σ → P (Equiv.swap x y * σ))
    {β : Equiv.Perm (Fin μ.card)} (hβ : β ∈ colSubgroup t) : P β := by
  classical
  suffices ∀ n : ℕ, ∀ σ : Equiv.Perm (Fin μ.card),
      σ ∈ colSubgroup t → σ.supportFinset.card = n → P σ from this β.supportFinset.card β hβ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro σ hσ hcard
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rwa [Equiv.Perm.supportFinset_eq_empty_iff.mp (Finset.card_eq_zero.mp hcard)]
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (hcard.symm ▸ hpos)
      have hxne : σ x ≠ x := Equiv.Perm.mem_supportFinset_iff.mp hx
      have hcol : colIndex t x = colIndex t (σ x) := (mem_colSubgroup.mp hσ x).symm
      set τ := Equiv.swap x (σ x)
      set σ' := τ * σ
      have hσ' : σ' ∈ colSubgroup t := mul_mem (swap_mem_colSubgroup hcol) hσ
      have hsub : σ'.supportFinset ⊆ σ.supportFinset.erase x := fun z hz ↦ by
        rw [Finset.mem_erase, Equiv.Perm.mem_supportFinset_iff]
        have hz' : τ (σ z) ≠ z := Equiv.Perm.mem_supportFinset_iff.mp hz
        refine ⟨by rintro rfl; exact hz' (by simp [τ]), fun hfix ↦ hz' ?_⟩
        rw [hfix]
        have hzx : z ≠ x := fun h ↦ hxne (h ▸ hfix)
        exact Equiv.swap_apply_of_ne_of_ne hzx (fun h ↦ hzx (σ.injective (hfix.trans h)))
      have hlt : σ'.supportFinset.card < n :=
        hcard ▸ (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hx)
      have hmul : τ * σ' = σ := by simp [σ', τ, ← mul_assoc]
      rw [← hmul]
      exact hswap hσ' hxne.symm hcol (ih σ'.supportFinset.card hlt σ' hσ' rfl)

end TauCeti.YoungTableau

/-! ## The column-tabloid space and its symmetric-group representation -/

namespace SymmetricGroup

open TauCeti

section ColumnTabloid

variable (R : Type*) [CommRing R]

/-- The submodule of `YoungTableau μ →₀ R` generated by the alternating column-transposition
relations `[t] + [(x y)·t]` for distinct labels `x ≠ y` in the same column of `t`. -/
noncomputable def columnRelationSubmodule (μ : YoungDiagram) :
    Submodule R (YoungTableau μ →₀ R) :=
  Submodule.span R
    { v | ∃ (t : YoungTableau μ) (x y : Fin μ.card),
      x ≠ y ∧ YoungTableau.colIndex t x = YoungTableau.colIndex t y ∧
      v = Finsupp.single t 1 + Finsupp.single (YoungTableau.relabel (Equiv.swap x y) t) 1 }

/-- Definitional unfolding of `SymmetricGroup.columnRelationSubmodule`. -/
theorem columnRelationSubmodule_def (μ : YoungDiagram) :
    columnRelationSubmodule R μ =
      Submodule.span R
        { v | ∃ (t : YoungTableau μ) (x y : Fin μ.card),
          x ≠ y ∧ YoungTableau.colIndex t x = YoungTableau.colIndex t y ∧
          v = Finsupp.single t 1 + Finsupp.single (YoungTableau.relabel (Equiv.swap x y) t) 1 } :=
  (rfl)

/-- The **column-tabloid space** $M^\mu_R$, defined as the quotient of the free $R$-module on
`YoungTableau μ` by the alternating column-transposition relations. -/
abbrev columnTabloidSpace (μ : YoungDiagram) :=
  (YoungTableau μ →₀ R) ⧸ columnRelationSubmodule R μ

/-- The column tabloid `[t]` represented by a `μ`-tableau `t` inside `columnTabloidSpace R μ`. -/
noncomputable def columnTabloid {μ : YoungDiagram} (t : YoungTableau μ) :
    columnTabloidSpace R μ :=
  Submodule.Quotient.mk (Finsupp.single t 1)

/-- Definitional unfolding of `SymmetricGroup.columnTabloid`. -/
theorem columnTabloid_def {μ : YoungDiagram} (t : YoungTableau μ) :
    columnTabloid R t = Submodule.Quotient.mk (Finsupp.single t 1) := (rfl)

/-- Swapping two distinct labels in the same column negates the column tabloid. -/
theorem columnTabloid_relabel_swap_of_colIndex_eq {μ : YoungDiagram} {t : YoungTableau μ}
    {x y : Fin μ.card} (hxy : x ≠ y)
    (hcol : YoungTableau.colIndex t x = YoungTableau.colIndex t y) :
    columnTabloid R (YoungTableau.relabel (Equiv.swap x y) t) = - columnTabloid R t := by
  have hzero :
      columnTabloid R t + columnTabloid R (YoungTableau.relabel (Equiv.swap x y) t) = 0 := by
    rw [columnTabloid_def, columnTabloid_def, ← Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_eq_zero, columnRelationSubmodule_def]
    exact Submodule.subset_span ⟨t, x, y, hxy, hcol, rfl⟩
  exact eq_neg_of_add_eq_zero_right hzero

/-- Relabeling a tableau by an element of its column group scales its column tabloid by the sign
of the permutation. -/
theorem columnTabloid_relabel_of_mem_colSubgroup {μ : YoungDiagram} {t : YoungTableau μ}
    {β : Equiv.Perm (Fin μ.card)} (hβ : β ∈ YoungTableau.colSubgroup t) :
    columnTabloid R (YoungTableau.relabel β t) =
      ((Equiv.Perm.sign β : ℤ) : R) • columnTabloid R t := by
  refine YoungTableau.colSubgroup_swap_induction t
    (P := fun γ ↦ columnTabloid R (YoungTableau.relabel γ t) =
      ((Equiv.Perm.sign γ : ℤ) : R) • columnTabloid R t) ?_ ?_ hβ
  · rw [YoungTableau.relabel_one, map_one, Units.val_one, Int.cast_one, one_smul]
  · intro σ x y hσ hxy hcol ih
    have hcol' : YoungTableau.colIndex (YoungTableau.relabel σ t) x =
        YoungTableau.colIndex (YoungTableau.relabel σ t) y := by
      rw [YoungTableau.colIndex_relabel, YoungTableau.colIndex_relabel,
        YoungTableau.mem_colSubgroup.mp (inv_mem hσ) x,
        YoungTableau.mem_colSubgroup.mp (inv_mem hσ) y, hcol]
    rw [← YoungTableau.relabel_relabel,
      columnTabloid_relabel_swap_of_colIndex_eq R hxy hcol', ih, map_mul,
      Equiv.Perm.sign_swap hxy, Units.val_mul, Units.val_neg, Units.val_one,
      Int.cast_mul, Int.cast_neg, Int.cast_one, neg_one_mul, neg_smul]

/-- Every column tabloid equals the sign of its column-sorting permutation times the column
tabloid of its column-sorted representative. -/
theorem columnTabloid_eq_sign_smul_sortCol {μ : YoungDiagram} (t : YoungTableau μ) :
    columnTabloid R t =
      ((Equiv.Perm.sign (YoungTableau.colSortPerm t) : ℤ) : R) •
        columnTabloid R (YoungTableau.sortCol t) := by
  have h := columnTabloid_relabel_of_mem_colSubgroup R (YoungTableau.colSortPerm_mem_colSubgroup t)
  rw [YoungTableau.relabel_colSortPerm] at h
  rw [h, smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

/-- The column tabloids span `columnTabloidSpace R μ`. -/
theorem span_range_columnTabloid_eq_top (μ : YoungDiagram) :
    Submodule.span R (Set.range (columnTabloid R (μ := μ))) = ⊤ := by
  rw [eq_top_iff]
  rintro v -
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (p := columnRelationSubmodule R μ) v
  induction f using Finsupp.induction_linear with
  | zero => simpa only [Submodule.Quotient.mk_zero] using Submodule.zero_mem _
  | add g h hg hh => simpa only [Submodule.Quotient.mk_add] using Submodule.add_mem _ hg hh
  | single t r =>
    have hsingle : Finsupp.single t r = r • Finsupp.single t (1 : R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsingle, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨t, rfl⟩)

/-- Two $R$-linear maps out of `columnTabloidSpace R μ` agree if and only if they agree on every
column tabloid. -/
theorem columnTabloidSpace_linearMap_ext {μ : YoungDiagram} {M : Type*} [AddCommMonoid M]
    [Module R M] {f g : columnTabloidSpace R μ →ₗ[R] M}
    (h : ∀ t : YoungTableau μ, f (columnTabloid R t) = g (columnTabloid R t)) : f = g := by
  have htop : LinearMap.eqLocus f g = ⊤ := by
    rw [eq_top_iff, ← span_range_columnTabloid_eq_top R μ, Submodule.span_le]
    rintro _ ⟨t, rfl⟩; exact h t
  refine LinearMap.ext fun v ↦ ?_
  have hv : v ∈ LinearMap.eqLocus f g := htop ▸ Submodule.mem_top
  exact hv

private noncomputable def relabelFreeMap (μ : YoungDiagram) (σ : Equiv.Perm (Fin μ.card)) :
    (YoungTableau μ →₀ R) →ₗ[R] (YoungTableau μ →₀ R) :=
  Finsupp.lmapDomain R R (YoungTableau.relabel σ)

private theorem relabelFreeMap_mem_columnRelationSubmodule (μ : YoungDiagram)
    (σ : Equiv.Perm (Fin μ.card)) :
    columnRelationSubmodule R μ ≤
      (columnRelationSubmodule R μ).comap (relabelFreeMap R μ σ) := by
  rw [columnRelationSubmodule_def, Submodule.span_le]
  rintro _ ⟨t, x, y, hxy, hcol, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, relabelFreeMap, map_add,
    Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  have hconj : σ * Equiv.swap x y = Equiv.swap (σ x) (σ y) * σ := Equiv.ext fun k ↦ by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    rcases eq_or_ne k x with rfl | hkx
    · simp
    · rcases eq_or_ne k y with rfl | hky
      · simp
      · rw [Equiv.swap_apply_of_ne_of_ne hkx hky,
          Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hkx) (σ.injective.ne hky)]
  have hrel : YoungTableau.relabel σ (YoungTableau.relabel (Equiv.swap x y) t) =
      YoungTableau.relabel (Equiv.swap (σ x) (σ y)) (YoungTableau.relabel σ t) := by
    rw [YoungTableau.relabel_relabel, YoungTableau.relabel_relabel, hconj]
  rw [hrel]
  refine Submodule.subset_span
    ⟨YoungTableau.relabel σ t, σ x, σ y, σ.injective.ne hxy, ?_, rfl⟩
  rw [YoungTableau.colIndex_relabel, YoungTableau.colIndex_relabel,
    Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hcol]

private noncomputable def columnTabloidAction (μ : YoungDiagram) (σ : Equiv.Perm (Fin μ.card)) :
    columnTabloidSpace R μ →ₗ[R] columnTabloidSpace R μ :=
  Submodule.mapQ (columnRelationSubmodule R μ) (columnRelationSubmodule R μ)
    (relabelFreeMap R μ σ) (relabelFreeMap_mem_columnRelationSubmodule R μ σ)

private theorem columnTabloidAction_apply_columnTabloid {μ : YoungDiagram}
    (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) :
    columnTabloidAction R μ σ (columnTabloid R t) = columnTabloid R (YoungTableau.relabel σ t) := by
  rw [columnTabloid_def, columnTabloid_def, columnTabloidAction, Submodule.mapQ_apply,
    relabelFreeMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The left permutation representation of `Equiv.Perm (Fin μ.card)` on `columnTabloidSpace R μ`,
acting on column tabloids by `σ · [t] = [relabel σ t]`. -/
noncomputable def columnTabloidRep (μ : YoungDiagram) :
    Representation R (Equiv.Perm (Fin μ.card)) (columnTabloidSpace R μ) where
  toFun := columnTabloidAction R μ
  map_one' := columnTabloidSpace_linearMap_ext R fun t ↦ by
    rw [columnTabloidAction_apply_columnTabloid, YoungTableau.relabel_one, one_apply_eq_self]
  map_mul' σ τ := columnTabloidSpace_linearMap_ext R fun t ↦ by
    rw [mul_apply_eq_comp, columnTabloidAction_apply_columnTabloid,
      columnTabloidAction_apply_columnTabloid, columnTabloidAction_apply_columnTabloid,
      YoungTableau.relabel_relabel]

/-- Applying `columnTabloidRep` to a column tabloid relabels the underlying tableau. -/
@[simp, grind =]
theorem columnTabloidRep_apply_columnTabloid {μ : YoungDiagram}
    (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) :
    columnTabloidRep R μ σ (columnTabloid R t) = columnTabloid R (YoungTableau.relabel σ t) :=
  columnTabloidAction_apply_columnTabloid R σ t

/-- `columnTabloidSpace R μ` is a finitely generated $R$-module over every commutative ring `R`. -/
instance instModuleFiniteColumnTabloidSpace (μ : YoungDiagram) :
    Module.Finite R (columnTabloidSpace R μ) := by
  infer_instance

/-- The partition-indexed column-tabloid representation $M^\lambda_R$ of `Equiv.Perm (Fin n)`
bundled as an `FDRep`. -/
noncomputable abbrev columnTabloidModule {n : ℕ} (lam : n.Partition) :
    FDRep R (Equiv.Perm (Fin n)) :=
  FDRep.of ((columnTabloidRep R (YoungDiagram.ofPartition lam)).comp
    (finCongr (YoungDiagram.card_ofPartition lam).symm).permCongrHom.toMonoidHom)

private noncomputable def columnTabloidFreeCoord (μ : YoungDiagram) :
    (YoungTableau μ →₀ R) →ₗ[R] ({t : YoungTableau μ // t.IsColumnStrict} →₀ R) :=
  Finsupp.linearCombination R fun t : YoungTableau μ ↦
    ((Equiv.Perm.sign (YoungTableau.colSortPerm t) : ℤ) : R) •
      Finsupp.single ⟨YoungTableau.sortCol t, YoungTableau.sortCol_isColumnStrict t⟩ (1 : R)

private theorem columnRelationSubmodule_le_ker_freeCoord (μ : YoungDiagram) :
    columnRelationSubmodule R μ ≤ LinearMap.ker (columnTabloidFreeCoord R μ) := by
  rw [columnRelationSubmodule_def, Submodule.span_le]
  rintro _ ⟨t, x, y, hxy, hcol, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, columnTabloidFreeCoord, map_add,
    Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul]
  have hswap : Equiv.swap x y ∈ YoungTableau.colSubgroup t := YoungTableau.swap_mem_colSubgroup hcol
  have hsign : Equiv.Perm.sign (YoungTableau.colSortPerm (YoungTableau.relabel (Equiv.swap x y) t))
      = - Equiv.Perm.sign (YoungTableau.colSortPerm t) := by
    rw [YoungTableau.sign_colSortPerm_relabel_of_mem_colSubgroup hswap,
      Equiv.Perm.sign_swap hxy, neg_one_mul]
  have hsub : (⟨YoungTableau.sortCol (YoungTableau.relabel (Equiv.swap x y) t),
      YoungTableau.sortCol_isColumnStrict _⟩ : {u : YoungTableau μ // u.IsColumnStrict}) =
      ⟨YoungTableau.sortCol t, YoungTableau.sortCol_isColumnStrict t⟩ :=
    Subtype.ext (YoungTableau.sortCol_relabel_of_mem_colSubgroup hswap)
  rw [hsub, hsign, Units.val_neg, Int.cast_neg, neg_smul, add_neg_cancel]

/-- The coordinate linear map from `columnTabloidSpace R μ` to the free $R$-module on
column-strict tableaux, sending `[t]` to `sign (colSortPerm t) • single (sortCol t) 1`. -/
noncomputable def columnTabloidCoord (μ : YoungDiagram) :
    columnTabloidSpace R μ →ₗ[R] ({t : YoungTableau μ // t.IsColumnStrict} →₀ R) :=
  Submodule.liftQ (columnRelationSubmodule R μ) (columnTabloidFreeCoord R μ)
    (columnRelationSubmodule_le_ker_freeCoord R μ)

/-- Evaluating `columnTabloidCoord` on a column tabloid `[t]`. -/
@[simp, grind =]
theorem columnTabloidCoord_apply_columnTabloid {μ : YoungDiagram} (t : YoungTableau μ) :
    columnTabloidCoord R μ (columnTabloid R t) =
      ((Equiv.Perm.sign (YoungTableau.colSortPerm t) : ℤ) : R) •
        Finsupp.single ⟨YoungTableau.sortCol t, YoungTableau.sortCol_isColumnStrict t⟩ 1 := by
  rw [columnTabloid_def, columnTabloidCoord, Submodule.liftQ_apply, columnTabloidFreeCoord,
    Finsupp.linearCombination_single, one_smul]

/-- The linear equivalence identifying `columnTabloidSpace R μ` with the free $R$-module on
column-strict tableaux over any commutative ring `R`. -/
noncomputable def columnTabloidBasisEquiv (μ : YoungDiagram) :
    columnTabloidSpace R μ ≃ₗ[R] ({t : YoungTableau μ // t.IsColumnStrict} →₀ R) :=
  LinearEquiv.ofLinearMap (columnTabloidCoord R μ)
    (Finsupp.linearCombination R fun s : {t : YoungTableau μ // t.IsColumnStrict} ↦
      columnTabloid R s.val)
    (Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply,
        Finsupp.linearCombination_single, map_smul, columnTabloidCoord_apply_columnTabloid]
      have hsort : (⟨YoungTableau.sortCol s.val, YoungTableau.sortCol_isColumnStrict s.val⟩ :
          {t : YoungTableau μ // t.IsColumnStrict}) = s :=
        Subtype.ext (YoungTableau.sortCol_of_isColumnStrict s.property)
      rw [hsort, YoungTableau.colSortPerm_of_isColumnStrict s.property, map_one, Units.val_one,
        Int.cast_one, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one])
    (columnTabloidSpace_linearMap_ext R fun t ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply,
        columnTabloidCoord_apply_columnTabloid, map_smul, Finsupp.linearCombination_single,
        one_smul]
      exact (columnTabloid_eq_sign_smul_sortCol R t).symm)

/-- Applying `columnTabloidBasisEquiv` agrees with `columnTabloidCoord`. -/
@[simp]
theorem columnTabloidBasisEquiv_apply {μ : YoungDiagram} (v : columnTabloidSpace R μ) :
    columnTabloidBasisEquiv R μ v = columnTabloidCoord R μ v := by
  rfl

/-- Applying `(columnTabloidBasisEquiv R μ).symm` to a basis vector `single s 1` gives `[s]`. -/
@[simp]
theorem columnTabloidBasisEquiv_symm_single {μ : YoungDiagram}
    (s : {t : YoungTableau μ // t.IsColumnStrict}) :
    (columnTabloidBasisEquiv R μ).symm (Finsupp.single s 1) = columnTabloid R s.val := by
  change Finsupp.linearCombination R (fun u : {t : YoungTableau μ // t.IsColumnStrict} ↦
    columnTabloid R u.val) (Finsupp.single s 1) = columnTabloid R s.val
  rw [Finsupp.linearCombination_single, one_smul]

/-- The free $R$-basis of `columnTabloidSpace R μ` indexed by column-strict `μ`-tableaux. -/
noncomputable def columnTabloidBasis (μ : YoungDiagram) :
    Module.Basis {t : YoungTableau μ // t.IsColumnStrict} R (columnTabloidSpace R μ) :=
  Module.Basis.ofRepr (columnTabloidBasisEquiv R μ)

/-- The basis vector of `columnTabloidBasis R μ` at a column-strict tableau `s` is `[s]`. -/
@[simp]
theorem columnTabloidBasis_apply {μ : YoungDiagram}
    (s : {t : YoungTableau μ // t.IsColumnStrict}) :
    columnTabloidBasis R μ s = columnTabloid R s.val := by
  change (columnTabloidBasisEquiv R μ).symm (Finsupp.single s 1) = columnTabloid R s.val
  exact columnTabloidBasisEquiv_symm_single R s

/-- The coordinates of an arbitrary column tabloid `[t]` in `columnTabloidBasis R μ`. -/
theorem columnTabloidBasis_repr_columnTabloid {μ : YoungDiagram} (t : YoungTableau μ) :
    (columnTabloidBasis R μ).repr (columnTabloid R t) =
      ((Equiv.Perm.sign (YoungTableau.colSortPerm t) : ℤ) : R) •
        Finsupp.single ⟨YoungTableau.sortCol t, YoungTableau.sortCol_isColumnStrict t⟩ 1 := by
  change columnTabloidBasisEquiv R μ (columnTabloid R t) = _
  rw [columnTabloidBasisEquiv_apply, columnTabloidCoord_apply_columnTabloid]

end ColumnTabloid

/-- Over any field `k`, the dimension of `columnTabloidSpace k μ` equals the number of
column-strict `μ`-tableaux. -/
theorem finrank_columnTabloidSpace (k : Type*) [Field k] (μ : YoungDiagram) :
    Module.finrank k (columnTabloidSpace k μ) =
      Fintype.card {t : YoungTableau μ // t.IsColumnStrict} :=
  Module.finrank_eq_card_basis (columnTabloidBasis k μ)

/-! ## Column-exchange involutions and Fulton's Garnir elements -/

section ColExchange

private def mkCell (μ : YoungDiagram) {r c : ℕ} (hr : r < μ.colLen c) : ↥μ.cells :=
  ⟨(r, c), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr hr)⟩

private def colExchangeCellFun (μ : YoungDiagram) (c k : ℕ) (hk : k ≤ μ.colLen (c + 1))
    (I : Finset (Fin (μ.colLen c))) (hI : I.card = k) (x : ↥μ.cells) : ↥μ.cells :=
  if hcol : (x : ℕ × ℕ).2 = c then
    have hr : (x : ℕ × ℕ).1 < μ.colLen c := by
      rw [← hcol]
      exact YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp x.property)
    if hrI : (⟨(x : ℕ × ℕ).1, hr⟩ : Fin (μ.colLen c)) ∈ I then
      mkCell μ (((I.orderIsoOfFin hI).symm ⟨⟨(x : ℕ × ℕ).1, hr⟩, hrI⟩).isLt.trans_le hk)
    else x
  else if (x : ℕ × ℕ).2 = c + 1 then
    if hrk : (x : ℕ × ℕ).1 < k then mkCell μ (I.orderEmbOfFin hI ⟨(x : ℕ × ℕ).1, hrk⟩).isLt else x
  else x

private theorem colExchangeCellFun_apply_mem (μ : YoungDiagram) (c k : ℕ)
    (hk : k ≤ μ.colLen (c + 1)) (I : Finset (Fin (μ.colLen c))) (hI : I.card = k)
    (r : Fin (μ.colLen c)) (hr : r ∈ I) :
    colExchangeCellFun μ c k hk I hI (mkCell μ r.isLt) =
      mkCell μ (((I.orderIsoOfFin hI).symm ⟨r, hr⟩).isLt.trans_le hk) := by
  simp only [colExchangeCellFun, mkCell, ↓reduceDIte, Fin.eta, hr]

private theorem colExchangeCellFun_apply_col_succ (μ : YoungDiagram) (c k : ℕ)
    (hk : k ≤ μ.colLen (c + 1)) (I : Finset (Fin (μ.colLen c))) (hI : I.card = k) (j : Fin k) :
    colExchangeCellFun μ c k hk I hI (mkCell μ (j.isLt.trans_le hk)) =
      mkCell μ (I.orderEmbOfFin hI j).isLt := by
  have hne : c + 1 ≠ c := Nat.succ_ne_self c
  simp only [colExchangeCellFun, mkCell, hne, ↓reduceDIte, ↓reduceIte, j.isLt, Fin.eta]

private theorem colExchangeCellFun_apply_other (μ : YoungDiagram) (c k : ℕ)
    (hk : k ≤ μ.colLen (c + 1)) (I : Finset (Fin (μ.colLen c))) (hI : I.card = k)
    (x : ↥μ.cells)
    (hc : (x : ℕ × ℕ).2 = c → ∀ hr : (x : ℕ × ℕ).1 < μ.colLen c,
      (⟨(x : ℕ × ℕ).1, hr⟩ : Fin (μ.colLen c)) ∉ I)
    (hc1 : (x : ℕ × ℕ).2 = c + 1 → k ≤ (x : ℕ × ℕ).1) :
    colExchangeCellFun μ c k hk I hI x = x := by
  rw [colExchangeCellFun]
  by_cases hcol : (x : ℕ × ℕ).2 = c
  · have hr : (x : ℕ × ℕ).1 < μ.colLen c := by
      rw [← hcol]; exact YoungDiagram.mem_iff_lt_colLen.mp
        ((YoungDiagram.mem_cells _).mp x.property)
    rw [dite_eq_left hcol, dite_eq_right (hc hcol hr)]
  · rw [dite_eq_right hcol]
    by_cases hcol1 : (x : ℕ × ℕ).2 = c + 1
    · rw [ite_eq_left hcol1, dite_eq_right (not_lt.mpr (hc1 hcol1))]
    · rw [ite_eq_right hcol1]

private theorem colExchangeCellFun_involutive (μ : YoungDiagram) (c k : ℕ)
    (hk : k ≤ μ.colLen (c + 1)) (I : Finset (Fin (μ.colLen c))) (hI : I.card = k) :
    Function.Involutive (colExchangeCellFun μ c k hk I hI) := fun x ↦ by
  by_cases hcol : (x : ℕ × ℕ).2 = c
  · have hr : (x : ℕ × ℕ).1 < μ.colLen c :=
      hcol ▸ YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp x.property)
    set r : Fin (μ.colLen c) := ⟨(x : ℕ × ℕ).1, hr⟩
    by_cases hrI : r ∈ I
    · rw [show x = mkCell μ r.isLt from Subtype.ext (Prod.ext rfl hcol),
        colExchangeCellFun_apply_mem μ c k hk I hI r hrI,
        colExchangeCellFun_apply_col_succ μ c k hk I hI ((I.orderIsoOfFin hI).symm ⟨r, hrI⟩)]
      refine Subtype.ext (Prod.ext ?_ rfl)
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact congrArg (fun a : ↥I ↦ (a.val : ℕ)) (OrderIso.apply_symm_apply (I.orderIsoOfFin hI) _)
    · have hfix := colExchangeCellFun_apply_other μ c k hk I hI x (fun _ _ ↦ hrI)
        (fun h1 ↦ absurd (hcol.symm.trans h1) (Nat.ne_of_lt (Nat.lt_succ_self c)))
      rw [hfix, hfix]
  · by_cases hcol1 : (x : ℕ × ℕ).2 = c + 1
    · by_cases hrk : (x : ℕ × ℕ).1 < k
      · set j : Fin k := ⟨(x : ℕ × ℕ).1, hrk⟩
        have hmem : I.orderEmbOfFin hI j ∈ I := Finset.orderEmbOfFin_mem I hI j
        rw [show x = mkCell μ (j.isLt.trans_le hk) from Subtype.ext (Prod.ext rfl hcol1),
          colExchangeCellFun_apply_col_succ μ c k hk I hI j,
          colExchangeCellFun_apply_mem μ c k hk I hI (I.orderEmbOfFin hI j) hmem]
        refine Subtype.ext (Prod.ext ?_ rfl)
        rw [show (⟨I.orderEmbOfFin hI j, hmem⟩ : ↥I) = I.orderIsoOfFin hI j from Subtype.ext rfl,
          OrderIso.symm_apply_apply]
      · have hfix := colExchangeCellFun_apply_other μ c k hk I hI x
          (fun hc _ ↦ absurd hc hcol) (fun _ ↦ not_lt.mp hrk)
        rw [hfix, hfix]
    · have hfix := colExchangeCellFun_apply_other μ c k hk I hI x
        (fun hc _ ↦ absurd hc hcol) (fun hc1 ↦ absurd hc1 hcol1)
      rw [hfix, hfix]

/-- The cell involution on `↥μ.cells` swapping cell `((I.orderEmbOfFin hI j : ℕ), c)` with
cell `((j : ℕ), c + 1)` for each `j : Fin k` and fixing all other cells of `μ`. -/
def colExchangeCellPerm (μ : YoungDiagram) (c k : ℕ) (hk : k ≤ μ.colLen (c + 1))
    (I : Finset (Fin (μ.colLen c))) (hI : I.card = k) : Equiv.Perm ↥μ.cells :=
  (colExchangeCellFun_involutive μ c k hk I hI).toPerm (colExchangeCellFun μ c k hk I hI)

/-- `colExchangeCellPerm` is an involution: its square is the identity. -/
theorem colExchangeCellPerm_sq (μ : YoungDiagram) (c k : ℕ) (hk : k ≤ μ.colLen (c + 1))
    (I : Finset (Fin (μ.colLen c))) (hI : I.card = k) :
    colExchangeCellPerm μ c k hk I hI * colExchangeCellPerm μ c k hk I hI = 1 :=
  Equiv.ext fun x ↦ colExchangeCellFun_involutive μ c k hk I hI x

/-- `colExchangeCellPerm` equals its own inverse. -/
@[simp]
theorem colExchangeCellPerm_symm (μ : YoungDiagram) (c k : ℕ) (hk : k ≤ μ.colLen (c + 1))
    (I : Finset (Fin (μ.colLen c))) (hI : I.card = k) :
    (colExchangeCellPerm μ c k hk I hI).symm = colExchangeCellPerm μ c k hk I hI := by
  rfl

/-- Evaluating `colExchangeCellPerm` on a cell `(r, c)` with `r ∈ I` sends it to column `c + 1`
at its rank in `I`. -/
theorem colExchangeCellPerm_apply_mem (μ : YoungDiagram) (c k : ℕ) (hk : k ≤ μ.colLen (c + 1))
    (I : Finset (Fin (μ.colLen c))) (hI : I.card = k)
    (r : Fin (μ.colLen c)) (hr : r ∈ I) :
    colExchangeCellPerm μ c k hk I hI
        ⟨(r.val, c), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr r.isLt)⟩ =
      ⟨(((I.orderIsoOfFin hI).symm ⟨r, hr⟩ : ℕ), c + 1),
        (YoungDiagram.mem_cells _).mpr
          (YoungDiagram.mem_iff_lt_colLen.mpr
            (((I.orderIsoOfFin hI).symm ⟨r, hr⟩).isLt.trans_le hk))⟩ :=
  colExchangeCellFun_apply_mem μ c k hk I hI r hr

/-- Evaluating `colExchangeCellPerm` on the `j`-th selected cell of column `c` returns cell
`(j, c + 1)`. -/
theorem colExchangeCellPerm_apply_orderEmb (μ : YoungDiagram) (c k : ℕ)
    (hk : k ≤ μ.colLen (c + 1)) (I : Finset (Fin (μ.colLen c))) (hI : I.card = k) (j : Fin k) :
    colExchangeCellPerm μ c k hk I hI
        ⟨((I.orderEmbOfFin hI j : ℕ), c),
          (YoungDiagram.mem_cells _).mpr
            (YoungDiagram.mem_iff_lt_colLen.mpr (I.orderEmbOfFin hI j).isLt)⟩ =
      ⟨((j : ℕ), c + 1),
        (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr (j.isLt.trans_le hk))⟩
          := by
  rw [colExchangeCellPerm_apply_mem μ c k hk I hI (I.orderEmbOfFin hI j)
    (Finset.orderEmbOfFin_mem I hI j)]
  refine Subtype.ext (Prod.ext ?_ rfl)
  have hsub : (⟨I.orderEmbOfFin hI j, Finset.orderEmbOfFin_mem I hI j⟩ : ↥I) =
      I.orderIsoOfFin hI j := Subtype.ext rfl
  rw [hsub, OrderIso.symm_apply_apply]

/-- Evaluating `colExchangeCellPerm` on cell `(j, c + 1)` with `j < k` returns the `j`-th
selected cell of column `c`. -/
theorem colExchangeCellPerm_apply_col_succ (μ : YoungDiagram) (c k : ℕ)
    (hk : k ≤ μ.colLen (c + 1)) (I : Finset (Fin (μ.colLen c))) (hI : I.card = k) (j : Fin k) :
    colExchangeCellPerm μ c k hk I hI
        ⟨((j : ℕ), c + 1),
          (YoungDiagram.mem_cells _).mpr
            (YoungDiagram.mem_iff_lt_colLen.mpr (j.isLt.trans_le hk))⟩ =
      ⟨((I.orderEmbOfFin hI j : ℕ), c),
        (YoungDiagram.mem_cells _).mpr
          (YoungDiagram.mem_iff_lt_colLen.mpr (I.orderEmbOfFin hI j).isLt)⟩ :=
  colExchangeCellFun_apply_col_succ μ c k hk I hI j

/-- `colExchangeCellPerm` fixes every cell outside the selected cells of column `c` and the top
`k` cells of column `c + 1`. -/
theorem colExchangeCellPerm_apply_other (μ : YoungDiagram) (c k : ℕ)
    (hk : k ≤ μ.colLen (c + 1)) (I : Finset (Fin (μ.colLen c))) (hI : I.card = k)
    (x : ↥μ.cells)
    (hc : (x : ℕ × ℕ).2 = c → ∀ hr : (x : ℕ × ℕ).1 < μ.colLen c,
      (⟨(x : ℕ × ℕ).1, hr⟩ : Fin (μ.colLen c)) ∉ I)
    (hc1 : (x : ℕ × ℕ).2 = c + 1 → k ≤ (x : ℕ × ℕ).1) :
    colExchangeCellPerm μ c k hk I hI x = x :=
  colExchangeCellFun_apply_other μ c k hk I hI x hc hc1

/-- The sign of `colExchangeCellPerm μ c k hk I hI` is `(-1) ^ k`, since it is a product of `k`
disjoint transpositions. -/
theorem sign_colExchangeCellPerm (μ : YoungDiagram) (c k : ℕ) (hk : k ≤ μ.colLen (c + 1))
    (I : Finset (Fin (μ.colLen c))) (hI : I.card = k) :
    Equiv.Perm.sign (colExchangeCellPerm μ c k hk I hI) = (-1 : ℤˣ) ^ k := by
  let a : Fin k → ↥μ.cells := fun j ↦ mkCell μ (I.orderEmbOfFin hI j).isLt
  let b : Fin k → ↥μ.cells := fun j ↦ mkCell μ (j.isLt.trans_le hk)
  have hab : ∀ i j : Fin k, a i ≠ b j := fun i j h ↦
    Nat.ne_of_lt (Nat.lt_succ_self c) (congrArg (fun x : ↥μ.cells ↦ (x : ℕ × ℕ).2) h)
  have hainj : Function.Injective a := fun i j h ↦
    (I.orderEmbOfFin hI).injective (Fin.ext (congrArg (fun x : ↥μ.cells ↦ (x : ℕ × ℕ).1) h))
  have hbinj : Function.Injective b := fun i j h ↦
    Fin.ext (congrArg (fun x : ↥μ.cells ↦ (x : ℕ × ℕ).1) h)
  suffices ∀ m : ℕ, m ≤ k → ∃ p : Equiv.Perm ↥μ.cells,
      Equiv.Perm.sign p = (-1 : ℤˣ) ^ m ∧
      (∀ j : Fin k, (j : ℕ) < m → p (a j) = b j ∧ p (b j) = a j) ∧
      (∀ x : ↥μ.cells, (∀ j : Fin k, (j : ℕ) < m → x ≠ a j ∧ x ≠ b j) → p x = x) by
    obtain ⟨p, hsign, hswap, hfix⟩ := this k le_rfl
    have hp : p = colExchangeCellPerm μ c k hk I hI := Equiv.ext fun x ↦ by
      by_cases hcol : (x : ℕ × ℕ).2 = c
      · have hr : (x : ℕ × ℕ).1 < μ.colLen c :=
          hcol ▸ YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp x.property)
        by_cases hrI : (⟨(x : ℕ × ℕ).1, hr⟩ : Fin (μ.colLen c)) ∈ I
        · set j := (I.orderIsoOfFin hI).symm ⟨⟨(x : ℕ × ℕ).1, hr⟩, hrI⟩
          have hx : x = a j := Subtype.ext (Prod.ext (by
            have hfin : I.orderEmbOfFin hI j = ⟨(x : ℕ × ℕ).1, hr⟩ := by
              rw [← Finset.coe_orderIsoOfFin_apply]
              exact congrArg Subtype.val
                (OrderIso.apply_symm_apply (I.orderIsoOfFin hI) ⟨⟨(x : ℕ × ℕ).1, hr⟩, hrI⟩)
            exact congrArg Fin.val hfin.symm) hcol)
          rw [hx, (hswap j j.isLt).1]
          exact (colExchangeCellPerm_apply_orderEmb μ c k hk I hI j).symm
        · rw [hfix x fun j _ ↦ ⟨fun h ↦ hrI <|
              (Fin.ext (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).1) h) :
                (⟨(x : ℕ × ℕ).1, hr⟩ : Fin (μ.colLen c)) = I.orderEmbOfFin hI j) ▸
                Finset.orderEmbOfFin_mem I hI j,
            fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self c)
              (hcol.symm.trans (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).2) h))⟩]
          exact (colExchangeCellPerm_apply_other μ c k hk I hI x (fun _ _ ↦ hrI)
            (fun h1 ↦ absurd (hcol.symm.trans h1) (Nat.ne_of_lt (Nat.lt_succ_self c)))).symm
      · by_cases hcol1 : (x : ℕ × ℕ).2 = c + 1
        · by_cases hrk : (x : ℕ × ℕ).1 < k
          · set j : Fin k := ⟨(x : ℕ × ℕ).1, hrk⟩
            have hx : x = b j := Subtype.ext (Prod.ext rfl hcol1)
            rw [hx, (hswap j j.isLt).2]
            exact (colExchangeCellPerm_apply_col_succ μ c k hk I hI j).symm
          · rw [hfix x fun j _ ↦ ⟨fun h ↦ hcol (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).2) h),
              fun h ↦ hrk (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).1) h ▸ j.isLt)⟩]
            exact (colExchangeCellPerm_apply_other μ c k hk I hI x
              (fun hc _ ↦ absurd hc hcol) (fun _ ↦ not_lt.mp hrk)).symm
        · rw [hfix x fun j _ ↦ ⟨fun h ↦ hcol (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).2) h),
            fun h ↦ hcol1 (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).2) h)⟩]
          exact (colExchangeCellPerm_apply_other μ c k hk I hI x
            (fun hc _ ↦ absurd hc hcol) (fun hc1 ↦ absurd hc1 hcol1)).symm
    rw [← hp, hsign]
  intro m hm
  induction m with
  | zero => exact ⟨1, by simp, fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
  | succ m ih =>
    obtain ⟨p, hsign, hswap, hfix⟩ := ih (Nat.le_of_succ_le hm)
    set j₀ : Fin k := ⟨m, hm⟩
    refine ⟨Equiv.swap (a j₀) (b j₀) * p, ?_, ?_, fun x hx ↦ ?_⟩
    · rw [map_mul, Equiv.Perm.sign_swap (hab j₀ j₀), hsign, pow_succ']
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · have hjne : j ≠ j₀ := fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val h)
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, (hswap j hlt).1, (hswap j hlt).2]
        exact ⟨Equiv.swap_apply_of_ne_of_ne (hab j₀ j).symm (hbinj.ne hjne),
          Equiv.swap_apply_of_ne_of_ne (hainj.ne hjne) (hab j j₀)⟩
      · rw [show j = j₀ from Fin.ext heq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          hfix (a j₀) (fun i hi ↦ ⟨hainj.ne (fun h ↦ Nat.ne_of_gt hi (congrArg Fin.val h)),
            hab j₀ i⟩),
          hfix (b j₀) (fun i hi ↦ ⟨(hab i j₀).symm,
            hbinj.ne (fun h ↦ Nat.ne_of_gt hi (congrArg Fin.val h))⟩),
          Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact ⟨rfl, rfl⟩
    · have hx0 := hx j₀ (Nat.lt_succ_self m)
      rw [Equiv.Perm.mul_apply, hfix x (fun j hj ↦ hx j (Nat.lt_succ_of_lt hj)),
        Equiv.swap_apply_of_ne_of_ne hx0.1 hx0.2]

end ColExchange

end SymmetricGroup

namespace TauCeti.YoungTableau

open TauCeti SymmetricGroup

variable {μ : YoungDiagram}

/-- The tableau obtained from `t` by exchanging the `k` entries in rows `I` of column `c`
(preserving their vertical order) with the top `k` entries of column `c + 1`. -/
def colExchange (t : YoungTableau μ) (c k : ℕ) (hk : k ≤ μ.colLen (c + 1))
    (I : Finset (Fin (μ.colLen c))) (hI : I.card = k) : YoungTableau μ :=
  (colExchangeCellPerm μ c k hk I hI).trans t

/-- Definitional unfolding of `TauCeti.YoungTableau.colExchange`. -/
theorem colExchange_def (t : YoungTableau μ) (c k : ℕ) (hk : k ≤ μ.colLen (c + 1))
    (I : Finset (Fin (μ.colLen c))) (hI : I.card = k) :
    colExchange t c k hk I hI = (colExchangeCellPerm μ c k hk I hI).trans t := (rfl)

/-- Evaluating `colExchange t` on a cell `x` applies `t` to `colExchangeCellPerm ... x`. -/
@[simp]
theorem colExchange_apply (t : YoungTableau μ) (c k : ℕ) (hk : k ≤ μ.colLen (c + 1))
    (I : Finset (Fin (μ.colLen c))) (hI : I.card = k) (x : ↥μ.cells) :
    colExchange t c k hk I hI x = t (colExchangeCellPerm μ c k hk I hI x) := by
  rfl

/-- Inverse evaluation of `colExchange t` on a label `w`. -/
@[simp]
theorem colExchange_symm_apply (t : YoungTableau μ) (c k : ℕ) (hk : k ≤ μ.colLen (c + 1))
    (I : Finset (Fin (μ.colLen c))) (hI : I.card = k) (w : Fin μ.card) :
    (colExchange t c k hk I hI).symm w = colExchangeCellPerm μ c k hk I hI (t.symm w) := by
  rw [colExchange_def, Equiv.symm_trans_apply, colExchangeCellPerm_symm]

/-- Relabeling commutes with `colExchange`. -/
@[simp]
theorem relabel_colExchange (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) (c k : ℕ)
    (hk : k ≤ μ.colLen (c + 1)) (I : Finset (Fin (μ.colLen c))) (hI : I.card = k) :
    relabel σ (colExchange t c k hk I hI) = colExchange (relabel σ t) c k hk I hI :=
  Equiv.ext fun x ↦ by simp only [relabel_apply, colExchange_apply]

/-- Fulton's Garnir element $g^t_{c,k} \in M^\mu_R$ attached to adjacent columns $c$ and $c + 1$
and subset size $k \le \mu.\mathrm{colLen}(c + 1)$. -/
noncomputable def fultonGarnir (R : Type*) [CommRing R] (t : YoungTableau μ) (c k : ℕ)
    (hk : k ≤ μ.colLen (c + 1)) : columnTabloidSpace R μ :=
  columnTabloid R t -
    ∑ I : {I : Finset (Fin (μ.colLen c)) // I.card = k},
      columnTabloid R (colExchange t c k hk I.val I.property)

/-- Definitional unfolding of `TauCeti.YoungTableau.fultonGarnir`. -/
theorem fultonGarnir_def (R : Type*) [CommRing R] (t : YoungTableau μ) (c k : ℕ)
    (hk : k ≤ μ.colLen (c + 1)) :
    fultonGarnir R t c k hk =
      columnTabloid R t -
        ∑ I : {I : Finset (Fin (μ.colLen c)) // I.card = k},
          columnTabloid R (colExchange t c k hk I.val I.property) := (rfl)

end TauCeti.YoungTableau

namespace SymmetricGroup

open TauCeti

/-- The column-tabloid representation acts equivariantly on Fulton's Garnir elements. -/
@[simp]
theorem columnTabloidRep_fultonGarnir (R : Type*) [CommRing R] {μ : YoungDiagram}
    (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) (c k : ℕ) (hk : k ≤ μ.colLen (c + 1)) :
    columnTabloidRep R μ σ (YoungTableau.fultonGarnir R t c k hk) =
      YoungTableau.fultonGarnir R (YoungTableau.relabel σ t) c k hk := by
  rw [YoungTableau.fultonGarnir_def, YoungTableau.fultonGarnir_def, map_sub, map_sum,
    columnTabloidRep_apply_columnTabloid]
  congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [columnTabloidRep_apply_columnTabloid, YoungTableau.relabel_colExchange]

end SymmetricGroup

namespace TauCeti.YoungTableau

open TauCeti SymmetricGroup

variable {μ : YoungDiagram}

private theorem fultonGarnir_relabel_swap_of_forall_colIndex_eq (R : Type*) [CommRing R]
    (t : YoungTableau μ) (c k : ℕ) (hk : k ≤ μ.colLen (c + 1))
    {x y : Fin μ.card} (hxy : x ≠ y) (hcol : colIndex t x = colIndex t y)
    (hIcol : ∀ I : {I : Finset (Fin (μ.colLen c)) // I.card = k},
      colIndex (colExchange t c k hk I.val I.property) x =
        colIndex (colExchange t c k hk I.val I.property) y) :
    fultonGarnir R (relabel (Equiv.swap x y) t) c k hk = - fultonGarnir R t c k hk := by
  rw [fultonGarnir_def, fultonGarnir_def, columnTabloid_relabel_swap_of_colIndex_eq R hxy hcol]
  have hsum :
      ∑ I : {I : Finset (Fin (μ.colLen c)) // I.card = k},
          columnTabloid R (colExchange (relabel (Equiv.swap x y) t) c k hk I.val I.property) =
        - ∑ I : {I : Finset (Fin (μ.colLen c)) // I.card = k},
            columnTabloid R (colExchange t c k hk I.val I.property) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [← relabel_colExchange, columnTabloid_relabel_swap_of_colIndex_eq R hxy (hIcol I)]
  rw [hsum, neg_sub, sub_neg_eq_add, neg_add_eq_sub]

/-- Swapping two distinct labels in a common column other than `c` and `c + 1` negates
`fultonGarnir`. -/
theorem fultonGarnir_relabel_swap_of_col_eq_other (R : Type*) [CommRing R]
    (t : YoungTableau μ) (c k : ℕ) (hk : k ≤ μ.colLen (c + 1))
    {x y : Fin μ.card} (hxy : x ≠ y) (hcol : colIndex t x = colIndex t y)
    (hc : colIndex t x ≠ c) (hc1 : colIndex t x ≠ c + 1) :
    fultonGarnir R (relabel (Equiv.swap x y) t) c k hk = - fultonGarnir R t c k hk := by
  refine fultonGarnir_relabel_swap_of_forall_colIndex_eq R t c k hk hxy hcol fun I ↦ ?_
  have hx : colExchangeCellPerm μ c k hk I.val I.property (t.symm x) = t.symm x :=
    colExchangeCellPerm_apply_other μ c k hk I.val I.property (t.symm x)
      (fun h _ ↦ absurd ((colIndex_def t x).trans h) hc)
      (fun h ↦ absurd ((colIndex_def t x).trans h) hc1)
  have hy : colExchangeCellPerm μ c k hk I.val I.property (t.symm y) = t.symm y :=
    colExchangeCellPerm_apply_other μ c k hk I.val I.property (t.symm y)
      (fun h _ ↦ absurd (hcol.trans ((colIndex_def t y).trans h)) hc)
      (fun h ↦ absurd (hcol.trans ((colIndex_def t y).trans h)) hc1)
  rw [colIndex_def, colIndex_def, colExchange_symm_apply, colExchange_symm_apply, hx, hy,
    ← colIndex_def, ← colIndex_def, hcol]

/-- Swapping two distinct labels in column `c + 1` above row `k` negates `fultonGarnir`. -/
theorem fultonGarnir_relabel_swap_in_col_succ_lt (R : Type*) [CommRing R]
    (t : YoungTableau μ) (c k : ℕ) (hk : k ≤ μ.colLen (c + 1))
    {x y : Fin μ.card} (hxy : x ≠ y)
    (hx : colIndex t x = c + 1) (hy : colIndex t y = c + 1)
    (hrx : rowIndex t x < k) (hry : rowIndex t y < k) :
    fultonGarnir R (relabel (Equiv.swap x y) t) c k hk = - fultonGarnir R t c k hk := by
  refine fultonGarnir_relabel_swap_of_forall_colIndex_eq R t c k hk hxy (hx.trans hy.symm)
    fun I ↦ ?_
  have htx : t.symm x = ⟨(rowIndex t x, c + 1),
      (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr (hrx.trans_le hk))⟩ :=
    Subtype.ext (Prod.ext (rowIndex_def t x).symm ((colIndex_def t x).symm.trans hx))
  have hty : t.symm y = ⟨(rowIndex t y, c + 1),
      (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr (hry.trans_le hk))⟩ :=
    Subtype.ext (Prod.ext (rowIndex_def t y).symm ((colIndex_def t y).symm.trans hy))
  rw [colIndex_def, colIndex_def, colExchange_symm_apply, colExchange_symm_apply, htx, hty,
    colExchangeCellPerm_apply_col_succ μ c k hk I.val I.property ⟨rowIndex t x, hrx⟩,
    colExchangeCellPerm_apply_col_succ μ c k hk I.val I.property ⟨rowIndex t y, hry⟩]

/-- Swapping two distinct labels in column `c + 1` at or below row `k` negates `fultonGarnir`. -/
theorem fultonGarnir_relabel_swap_in_col_succ_ge (R : Type*) [CommRing R]
    (t : YoungTableau μ) (c k : ℕ) (hk : k ≤ μ.colLen (c + 1))
    {x y : Fin μ.card} (hxy : x ≠ y)
    (hx : colIndex t x = c + 1) (hy : colIndex t y = c + 1)
    (hrx : k ≤ rowIndex t x) (hry : k ≤ rowIndex t y) :
    fultonGarnir R (relabel (Equiv.swap x y) t) c k hk = - fultonGarnir R t c k hk := by
  refine fultonGarnir_relabel_swap_of_forall_colIndex_eq R t c k hk hxy (hx.trans hy.symm)
    fun I ↦ ?_
  have hne : c + 1 ≠ c := Nat.succ_ne_self c
  have hpx : colExchangeCellPerm μ c k hk I.val I.property (t.symm x) = t.symm x :=
    colExchangeCellPerm_apply_other μ c k hk I.val I.property (t.symm x)
      (fun h _ ↦ absurd (hx.symm.trans ((colIndex_def t x).trans h)) hne)
      (fun _ ↦ by rwa [← rowIndex_def])
  have hpy : colExchangeCellPerm μ c k hk I.val I.property (t.symm y) = t.symm y :=
    colExchangeCellPerm_apply_other μ c k hk I.val I.property (t.symm y)
      (fun h _ ↦ absurd (hy.symm.trans ((colIndex_def t y).trans h)) hne)
      (fun _ ↦ by rwa [← rowIndex_def])
  rw [colIndex_def, colIndex_def, colExchange_symm_apply, colExchange_symm_apply, hpx, hpy,
    ← colIndex_def, ← colIndex_def, hx, hy]

private theorem colExchangeCellPerm_swap_col_preserves_col (μ : YoungDiagram) (c k : ℕ)
    (hk : k ≤ μ.colLen (c + 1)) (r₁ r₂ : Fin (μ.colLen c))
    (I : Finset (Fin (μ.colLen c))) (hI : I.card = k) :
    let τ : Equiv.Perm (Fin (μ.colLen c)) := Equiv.swap r₁ r₂
    let J : Finset (Fin (μ.colLen c)) := I.map τ.toEmbedding
    let hJ : J.card = k := by rw [Finset.card_map, hI]
    let q : Equiv.Perm ↥μ.cells :=
      colExchangeCellPerm μ c k hk J hJ *
        Equiv.swap (mkCell μ r₁.isLt) (mkCell μ r₂.isLt) *
        colExchangeCellPerm μ c k hk I hI
    ∀ z : ↥μ.cells, (q z : ℕ × ℕ).2 = (z : ℕ × ℕ).2 := by
  intro τ J hJ q z
  set a : ↥μ.cells := mkCell μ r₁.isLt
  set b : ↥μ.cells := mkCell μ r₂.isLt
  set pI := colExchangeCellPerm μ c k hk I hI
  set pJ := colExchangeCellPerm μ c k hk J hJ
  have hswap_cell : ∀ r : Fin (μ.colLen c),
      Equiv.swap a b (mkCell μ r.isLt) = mkCell μ (τ r).isLt := fun r ↦ by
    rcases eq_or_ne r r₁ with rfl | hr1
    · rw [Equiv.swap_apply_left]; exact Subtype.ext (by simp [b, τ, mkCell])
    · rcases eq_or_ne r r₂ with rfl | hr2
      · rw [Equiv.swap_apply_right]; exact Subtype.ext (by simp [a, τ, mkCell])
      · have hna : mkCell μ r.isLt ≠ a := fun h ↦
          hr1 (Fin.ext (congrArg (fun w : ↥μ.cells ↦ (w : ℕ × ℕ).1) h))
        have hnb : mkCell μ r.isLt ≠ b := fun h ↦
          hr2 (Fin.ext (congrArg (fun w : ↥μ.cells ↦ (w : ℕ × ℕ).1) h))
        rw [Equiv.swap_apply_of_ne_of_ne hna hnb]
        exact Subtype.ext (by simp [τ, mkCell, Equiv.swap_apply_of_ne_of_ne hr1 hr2])
  have hne_col : ∀ w : ↥μ.cells, (w : ℕ × ℕ).2 ≠ c → Equiv.swap a b w = w := fun w hw ↦
    Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ hw (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).2) h))
      (fun h ↦ hw (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).2) h))
  by_cases hcz : (z : ℕ × ℕ).2 = c
  · have hrz : (z : ℕ × ℕ).1 < μ.colLen c := by
      rw [← hcz]; exact YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp z.property)
    set rz : Fin (μ.colLen c) := ⟨(z : ℕ × ℕ).1, hrz⟩
    have hz : z = mkCell μ rz.isLt := Subtype.ext (Prod.ext rfl hcz)
    by_cases hrzI : rz ∈ I
    · set j := (I.orderIsoOfFin hI).symm ⟨rz, hrzI⟩
      have hpIz : pI z = mkCell μ (j.isLt.trans_le hk) :=
        hz ▸ colExchangeCellPerm_apply_mem μ c k hk I hI rz hrzI
      have hqz : q z = mkCell μ (J.orderEmbOfFin hJ j).isLt := by
        change pJ (Equiv.swap a b (pI z)) = _
        rw [hpIz, hne_col _ (Nat.succ_ne_self c)]
        exact colExchangeCellPerm_apply_col_succ μ c k hk J hJ j
      rw [hqz, hcz]; rfl
    · have hpIz : pI z = z := colExchangeCellPerm_apply_other μ c k hk I hI z (fun _ _ ↦ hrzI)
        (fun h1 ↦ absurd (hcz.symm.trans h1) (Nat.ne_of_lt (Nat.lt_succ_self c)))
      have hnotJ : τ rz ∉ J := fun hmem ↦ hrzI (by simpa [J, τ] using hmem)
      have hqz : q z = mkCell μ (τ rz).isLt := by
        change pJ (Equiv.swap a b (pI z)) = _
        rw [hpIz, hz, hswap_cell rz]
        exact colExchangeCellPerm_apply_other μ c k hk J hJ _
          (fun _ _ ↦ by simpa [mkCell] using hnotJ)
          (fun h1 ↦ absurd h1 (Nat.ne_of_lt (Nat.lt_succ_self c)))
      rw [hqz, hcz]; rfl
  · by_cases hcz1 : (z : ℕ × ℕ).2 = c + 1
    · by_cases hrzk : (z : ℕ × ℕ).1 < k
      · set j : Fin k := ⟨(z : ℕ × ℕ).1, hrzk⟩
        have hz : z = mkCell μ (j.isLt.trans_le hk) := Subtype.ext (Prod.ext rfl hcz1)
        set r' : Fin (μ.colLen c) := I.orderEmbOfFin hI j
        have hpIz : pI z = mkCell μ r'.isLt :=
          hz ▸ colExchangeCellPerm_apply_col_succ μ c k hk I hI j
        have hr'J : τ r' ∈ J :=
          Finset.mem_map.mpr ⟨r', Finset.orderEmbOfFin_mem I hI j, rfl⟩
        have hqz : q z = mkCell μ (((J.orderIsoOfFin hJ).symm ⟨τ r', hr'J⟩).isLt.trans_le hk) := by
          change pJ (Equiv.swap a b (pI z)) = _
          rw [hpIz, hswap_cell]
          exact colExchangeCellPerm_apply_mem μ c k hk J hJ (τ r') hr'J
        rw [hqz, hcz1]; rfl
      · have hpIz : pI z = z := colExchangeCellPerm_apply_other μ c k hk I hI z
          (fun hc _ ↦ absurd hc hcz) (fun _ ↦ not_lt.mp hrzk)
        have hpJz : pJ z = z := colExchangeCellPerm_apply_other μ c k hk J hJ z
          (fun hc _ ↦ absurd hc hcz) (fun _ ↦ not_lt.mp hrzk)
        change (pJ (Equiv.swap a b (pI z)) : ℕ × ℕ).2 = _
        rw [hpIz, hne_col z hcz, hpJz]
    · have hpIz : pI z = z := colExchangeCellPerm_apply_other μ c k hk I hI z
        (fun hc _ ↦ absurd hc hcz) (fun hc1 ↦ absurd hc1 hcz1)
      have hpJz : pJ z = z := colExchangeCellPerm_apply_other μ c k hk J hJ z
        (fun hc _ ↦ absurd hc hcz) (fun hc1 ↦ absurd hc1 hcz1)
      change (pJ (Equiv.swap a b (pI z)) : ℕ × ℕ).2 = _
      rw [hpIz, hne_col z hcz, hpJz]

/-- Swapping two distinct labels in column `c` negates `fultonGarnir`. -/
theorem fultonGarnir_relabel_swap_in_col (R : Type*) [CommRing R]
    (t : YoungTableau μ) (c k : ℕ) (hk : k ≤ μ.colLen (c + 1))
    {x y : Fin μ.card} (hxy : x ≠ y) (hx : colIndex t x = c) (hy : colIndex t y = c) :
    fultonGarnir R (relabel (Equiv.swap x y) t) c k hk = - fultonGarnir R t c k hk := by
  have hrx : rowIndex t x < μ.colLen c :=
    hx ▸ YoungDiagram.mem_iff_lt_colLen.mp (rowIndex_colIndex_mem t x)
  have hry : rowIndex t y < μ.colLen c :=
    hy ▸ YoungDiagram.mem_iff_lt_colLen.mp (rowIndex_colIndex_mem t y)
  set r₁ : Fin (μ.colLen c) := ⟨rowIndex t x, hrx⟩
  set r₂ : Fin (μ.colLen c) := ⟨rowIndex t y, hry⟩
  have htx : t.symm x = mkCell μ r₁.isLt :=
    Subtype.ext (Prod.ext (rowIndex_def t x).symm ((colIndex_def t x).symm.trans hx))
  have hty : t.symm y = mkCell μ r₂.isLt :=
    Subtype.ext (Prod.ext (rowIndex_def t y).symm ((colIndex_def t y).symm.trans hy))
  have hab : mkCell μ r₁.isLt ≠ mkCell μ r₂.isLt := htx ▸ hty ▸ t.symm.injective.ne hxy
  set τ : Equiv.Perm (Fin (μ.colLen c)) := Equiv.swap r₁ r₂
  let e : {I : Finset (Fin (μ.colLen c)) // I.card = k} ≃
      {I : Finset (Fin (μ.colLen c)) // I.card = k} :=
    { toFun := fun I ↦ ⟨I.val.map τ.toEmbedding, by rw [Finset.card_map, I.property]⟩
      invFun := fun I ↦ ⟨I.val.map τ.toEmbedding, by rw [Finset.card_map, I.property]⟩
      left_inv := fun I ↦ Subtype.ext (by ext r; simp [τ])
      right_inv := fun I ↦ Subtype.ext (by ext r; simp [τ]) }
  have hterm : ∀ I : {I : Finset (Fin (μ.colLen c)) // I.card = k},
      columnTabloid R (colExchange (relabel (Equiv.swap x y) t) c k hk I.val I.property) =
        - columnTabloid R (colExchange t c k hk (e I).val (e I).property) := by
    intro I
    set J := e I
    set pI := colExchangeCellPerm μ c k hk I.val I.property
    set pJ := colExchangeCellPerm μ c k hk J.val J.property
    set u := colExchange t c k hk J.val J.property
    set v := colExchange (relabel (Equiv.swap x y) t) c k hk I.val I.property
    set q : Equiv.Perm ↥μ.cells := pJ * Equiv.swap (mkCell μ r₁.isLt) (mkCell μ r₂.isLt) * pI
    set β : Equiv.Perm (Fin μ.card) := u.permCongr q
    have hq_col := colExchangeCellPerm_swap_col_preserves_col μ c k hk r₁ r₂ I.val I.property
    have hβ_mem : β ∈ colSubgroup u := mem_colSubgroup.mpr fun w ↦ by
      rw [colIndex_def, colIndex_def]
      change (u.symm (u (q (u.symm w))) : ℕ × ℕ).2 = (u.symm w : ℕ × ℕ).2
      rw [Equiv.symm_apply_apply]
      exact hq_col (u.symm w)
    have hrel_uv : relabel β u = v := Equiv.ext fun z ↦ by
      rw [relabel_apply]
      have hβuz : β (u z) = u (q z) := by simp [β]
      have hpJ2 : pJ (pJ (Equiv.swap (mkCell μ r₁.isLt) (mkCell μ r₂.isLt) (pI z))) =
          Equiv.swap (mkCell μ r₁.isLt) (mkCell μ r₂.isLt) (pI z) :=
        congrFun (congrArg DFunLike.coe (colExchangeCellPerm_sq μ c k hk J.val J.property)) _
      have htswap : ∀ w : ↥μ.cells,
          t (Equiv.swap (mkCell μ r₁.isLt) (mkCell μ r₂.isLt) w) = Equiv.swap x y (t w) :=
            fun w ↦ by
        rw [← htx, ← hty]
        rcases eq_or_ne w (t.symm x) with rfl | hwa
        · simp
        · rcases eq_or_ne w (t.symm y) with rfl | hwb
          · simp
          · rw [Equiv.swap_apply_of_ne_of_ne hwa hwb,
              Equiv.swap_apply_of_ne_of_ne (fun h ↦ hwa (t.injective (by simpa using h)))
                (fun h ↦ hwb (t.injective (by simpa using h)))]
      rw [hβuz]
      calc
        u (q z) = t (pJ (pJ (Equiv.swap (mkCell μ r₁.isLt) (mkCell μ r₂.isLt) (pI z)))) := rfl
        _ = t (Equiv.swap (mkCell μ r₁.isLt) (mkCell μ r₂.isLt) (pI z)) := by rw [hpJ2]
        _ = Equiv.swap x y (t (pI z)) := htswap (pI z)
        _ = v z := by rw [colExchange_apply, relabel_apply]
    have hsignβ : Equiv.Perm.sign β = -1 := by
      rw [Equiv.Perm.sign_permCongr, map_mul, map_mul, sign_colExchangeCellPerm,
        sign_colExchangeCellPerm, Equiv.Perm.sign_swap hab,
        mul_comm ((-1 : ℤˣ) ^ k) (-1), mul_assoc, ← mul_pow]
      simp
    rw [← hrel_uv, columnTabloid_relabel_of_mem_colSubgroup R hβ_mem, hsignβ,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul]
  rw [fultonGarnir_def, fultonGarnir_def,
    columnTabloid_relabel_swap_of_colIndex_eq R hxy (hx.trans hy.symm)]
  have hsum :
      ∑ I : {I : Finset (Fin (μ.colLen c)) // I.card = k},
          columnTabloid R (colExchange (relabel (Equiv.swap x y) t) c k hk I.val I.property) =
        - ∑ I : {I : Finset (Fin (μ.colLen c)) // I.card = k},
            columnTabloid R (colExchange t c k hk I.val I.property) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl fun I _ ↦ hterm I]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  rw [hsum, neg_sub, sub_neg_eq_add, neg_add_eq_sub]

/-- For maximal subset size `k = μ.colLen (c + 1)`, relabeling by any element `β ∈ colSubgroup t`
scales Fulton's Garnir element by `sign β`. -/
theorem fultonGarnir_max_relabel_of_mem_colSubgroup (R : Type*) [CommRing R]
    (t : YoungTableau μ) (c : ℕ) {β : Equiv.Perm (Fin μ.card)} (hβ : β ∈ colSubgroup t) :
    fultonGarnir R (relabel β t) c (μ.colLen (c + 1)) le_rfl =
      ((Equiv.Perm.sign β : ℤ) : R) • fultonGarnir R t c (μ.colLen (c + 1)) le_rfl := by
  refine colSubgroup_swap_induction t
    (P := fun γ ↦ fultonGarnir R (relabel γ t) c (μ.colLen (c + 1)) le_rfl =
      ((Equiv.Perm.sign γ : ℤ) : R) • fultonGarnir R t c (μ.colLen (c + 1)) le_rfl) ?_ ?_ hβ
  · rw [relabel_one, map_one, Units.val_one, Int.cast_one, one_smul]
  · intro σ x y hσ hxy hcol ih
    set u := relabel σ t
    have hcolu : colIndex u x = colIndex u y := by
      rw [colIndex_relabel, colIndex_relabel,
        mem_colSubgroup.mp (inv_mem hσ) x, mem_colSubgroup.mp (inv_mem hσ) y, hcol]
    have hstep : fultonGarnir R (relabel (Equiv.swap x y) u) c (μ.colLen (c + 1)) le_rfl =
        - fultonGarnir R u c (μ.colLen (c + 1)) le_rfl := by
      by_cases hxc : colIndex u x = c
      · exact fultonGarnir_relabel_swap_in_col R u c (μ.colLen (c + 1)) le_rfl hxy hxc
          (hcolu.symm.trans hxc)
      · by_cases hxc1 : colIndex u x = c + 1
        · have hyc1 : colIndex u y = c + 1 := hcolu.symm.trans hxc1
          have hrx : rowIndex u x < μ.colLen (c + 1) :=
            hxc1 ▸ YoungDiagram.mem_iff_lt_colLen.mp (rowIndex_colIndex_mem u x)
          have hry : rowIndex u y < μ.colLen (c + 1) :=
            hyc1 ▸ YoungDiagram.mem_iff_lt_colLen.mp (rowIndex_colIndex_mem u y)
          exact fultonGarnir_relabel_swap_in_col_succ_lt R u c (μ.colLen (c + 1)) le_rfl hxy
            hxc1 hyc1 hrx hry
        · exact fultonGarnir_relabel_swap_of_col_eq_other R u c (μ.colLen (c + 1)) le_rfl hxy
            hcolu hxc hxc1
    rw [← relabel_relabel, hstep, ih, map_mul, Equiv.Perm.sign_swap hxy, Units.val_mul,
      Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one, neg_one_mul, neg_smul]

end TauCeti.YoungTableau

/-! ## Garnir submodules, subrepresentations, and quotient modules -/

namespace SymmetricGroup

open TauCeti

section GarnirSubmodules

variable (R : Type*) [CommRing R]

/-- The submodule of `columnTabloidSpace R μ` spanned by all Fulton Garnir elements at column `c`
with `1 ≤ k ≤ μ.colLen (c + 1)`. -/
noncomputable def garnirColSubmodule (μ : YoungDiagram) (c : ℕ) :
    Submodule R (columnTabloidSpace R μ) :=
  Submodule.span R
    { v | ∃ (t : YoungTableau μ) (k : ℕ) (_ : 1 ≤ k) (hk : k ≤ μ.colLen (c + 1)),
      v = YoungTableau.fultonGarnir R t c k hk }

/-- Definitional unfolding of `SymmetricGroup.garnirColSubmodule`. -/
theorem garnirColSubmodule_def (μ : YoungDiagram) (c : ℕ) :
    garnirColSubmodule R μ c =
      Submodule.span R
        { v | ∃ (t : YoungTableau μ) (k : ℕ) (_ : 1 ≤ k) (hk : k ≤ μ.colLen (c + 1)),
          v = YoungTableau.fultonGarnir R t c k hk } := (rfl)

/-- The submodule of `columnTabloidSpace R μ` spanned by the minimal (`k = 1`) Fulton Garnir
elements at column `c`. -/
noncomputable def garnirMinColSubmodule (μ : YoungDiagram) (c : ℕ) :
    Submodule R (columnTabloidSpace R μ) :=
  Submodule.span R
    { v | ∃ (t : YoungTableau μ) (hk : 1 ≤ μ.colLen (c + 1)),
      v = YoungTableau.fultonGarnir R t c 1 hk }

/-- Definitional unfolding of `SymmetricGroup.garnirMinColSubmodule`. -/
theorem garnirMinColSubmodule_def (μ : YoungDiagram) (c : ℕ) :
    garnirMinColSubmodule R μ c =
      Submodule.span R
        { v | ∃ (t : YoungTableau μ) (hk : 1 ≤ μ.colLen (c + 1)),
          v = YoungTableau.fultonGarnir R t c 1 hk } := (rfl)

/-- The submodule of `columnTabloidSpace R μ` spanned by the maximal (`k = μ.colLen (c + 1)`)
Fulton Garnir elements at column `c`. -/
noncomputable def garnirMaxColSubmodule (μ : YoungDiagram) (c : ℕ) :
    Submodule R (columnTabloidSpace R μ) :=
  Submodule.span R
    { v | ∃ (t : YoungTableau μ) (_ : 1 ≤ μ.colLen (c + 1)),
      v = YoungTableau.fultonGarnir R t c (μ.colLen (c + 1)) le_rfl }

/-- Definitional unfolding of `SymmetricGroup.garnirMaxColSubmodule`. -/
theorem garnirMaxColSubmodule_def (μ : YoungDiagram) (c : ℕ) :
    garnirMaxColSubmodule R μ c =
      Submodule.span R
        { v | ∃ (t : YoungTableau μ) (_ : 1 ≤ μ.colLen (c + 1)),
          v = YoungTableau.fultonGarnir R t c (μ.colLen (c + 1)) le_rfl } := (rfl)

/-- The full Garnir submodule $G^\mu_R \le M^\mu_R$, generated across all columns `c`. -/
noncomputable def garnirSubmodule (μ : YoungDiagram) : Submodule R (columnTabloidSpace R μ) :=
  ⨆ c : ℕ, garnirColSubmodule R μ c

/-- Definitional unfolding of `SymmetricGroup.garnirSubmodule`. -/
theorem garnirSubmodule_def (μ : YoungDiagram) :
    garnirSubmodule R μ = ⨆ c : ℕ, garnirColSubmodule R μ c := (rfl)

/-- The minimal (`k = 1`) Garnir submodule $G^{\mu,\mathrm{min}}_R \le M^\mu_R$. -/
noncomputable def garnirMinSubmodule (μ : YoungDiagram) : Submodule R (columnTabloidSpace R μ) :=
  ⨆ c : ℕ, garnirMinColSubmodule R μ c

/-- Definitional unfolding of `SymmetricGroup.garnirMinSubmodule`. -/
theorem garnirMinSubmodule_def (μ : YoungDiagram) :
    garnirMinSubmodule R μ = ⨆ c : ℕ, garnirMinColSubmodule R μ c := (rfl)

/-- The maximal (`k = μ.colLen (c + 1)`) Garnir submodule $G^{\mu,\mathrm{max}}_R \le M^\mu_R$. -/
noncomputable def garnirMaxSubmodule (μ : YoungDiagram) : Submodule R (columnTabloidSpace R μ) :=
  ⨆ c : ℕ, garnirMaxColSubmodule R μ c

/-- Definitional unfolding of `SymmetricGroup.garnirMaxSubmodule`. -/
theorem garnirMaxSubmodule_def (μ : YoungDiagram) :
    garnirMaxSubmodule R μ = ⨆ c : ℕ, garnirMaxColSubmodule R μ c := (rfl)

/-- Minimal Garnir relations at column `c` are contained in the full Garnir relations at `c`. -/
theorem garnirMinColSubmodule_le_garnirColSubmodule (μ : YoungDiagram) (c : ℕ) :
    garnirMinColSubmodule R μ c ≤ garnirColSubmodule R μ c :=
  Submodule.span_mono fun _ ⟨t, hk, h⟩ ↦ ⟨t, 1, le_rfl, hk, h⟩

/-- Maximal Garnir relations at column `c` are contained in the full Garnir relations at `c`. -/
theorem garnirMaxColSubmodule_le_garnirColSubmodule (μ : YoungDiagram) (c : ℕ) :
    garnirMaxColSubmodule R μ c ≤ garnirColSubmodule R μ c :=
  Submodule.span_mono fun _ ⟨t, hc, h⟩ ↦ ⟨t, μ.colLen (c + 1), hc, le_rfl, h⟩

/-- The minimal Garnir submodule is contained in the full Garnir submodule. -/
theorem garnirMinSubmodule_le_garnirSubmodule (μ : YoungDiagram) :
    garnirMinSubmodule R μ ≤ garnirSubmodule R μ :=
  iSup_mono fun c ↦ garnirMinColSubmodule_le_garnirColSubmodule R μ c

/-- The maximal Garnir submodule is contained in the full Garnir submodule. -/
theorem garnirMaxSubmodule_le_garnirSubmodule (μ : YoungDiagram) :
    garnirMaxSubmodule R μ ≤ garnirSubmodule R μ :=
  iSup_mono fun c ↦ garnirMaxColSubmodule_le_garnirColSubmodule R μ c

/-- When column `c + 1` of `μ` is empty, the column-`c` Garnir submodule is `⊥`. -/
theorem garnirColSubmodule_eq_bot_of_colLen_eq_zero (μ : YoungDiagram) (c : ℕ)
    (h : μ.colLen (c + 1) = 0) : garnirColSubmodule R μ c = ⊥ := by
  rw [garnirColSubmodule_def, Submodule.span_eq_bot]; rintro _ ⟨_, k, hk1, hk, _⟩; omega

/-- When column `c + 1` of `μ` is empty, the column-`c` minimal Garnir submodule is `⊥`. -/
theorem garnirMinColSubmodule_eq_bot_of_colLen_eq_zero (μ : YoungDiagram) (c : ℕ)
    (h : μ.colLen (c + 1) = 0) : garnirMinColSubmodule R μ c = ⊥ :=
  le_bot_iff.mp ((garnirMinColSubmodule_le_garnirColSubmodule R μ c).trans
    (garnirColSubmodule_eq_bot_of_colLen_eq_zero R μ c h).le)

/-- When column `c + 1` of `μ` is empty, the column-`c` maximal Garnir submodule is `⊥`. -/
theorem garnirMaxColSubmodule_eq_bot_of_colLen_eq_zero (μ : YoungDiagram) (c : ℕ)
    (h : μ.colLen (c + 1) = 0) : garnirMaxColSubmodule R μ c = ⊥ :=
  le_bot_iff.mp ((garnirMaxColSubmodule_le_garnirColSubmodule R μ c).trans
    (garnirColSubmodule_eq_bot_of_colLen_eq_zero R μ c h).le)

private theorem colLen_succ_eq_zero_of_not_mem_range (μ : YoungDiagram) {c : ℕ}
    (hc : c ∉ Finset.range (μ.rowLen 0 - 1)) : μ.colLen (c + 1) = 0 := by
  by_contra hne
  have hlt : c + 1 < μ.rowLen 0 :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne))
  exact hc (Finset.mem_range.mpr (by omega))

private theorem iSup_eq_iSup_range_of_eq_bot {μ : YoungDiagram}
    (S : ℕ → Submodule R (columnTabloidSpace R μ))
    (hbot : ∀ c, μ.colLen (c + 1) = 0 → S c = ⊥) :
    (⨆ c : ℕ, S c) = ⨆ c ∈ Finset.range (μ.rowLen 0 - 1), S c := by
  refine le_antisymm (iSup_le fun c ↦ ?_) (iSup₂_le fun c _ ↦ le_iSup S c)
  by_cases hc : c ∈ Finset.range (μ.rowLen 0 - 1)
  · exact le_biSup S hc
  · rw [hbot c (colLen_succ_eq_zero_of_not_mem_range μ hc)]; exact bot_le

/-- The full Garnir submodule is the supremum over columns `c ∈ Finset.range (μ.rowLen 0 - 1)`. -/
theorem garnirSubmodule_eq_iSup_range (μ : YoungDiagram) :
    garnirSubmodule R μ = ⨆ c ∈ Finset.range (μ.rowLen 0 - 1), garnirColSubmodule R μ c :=
  iSup_eq_iSup_range_of_eq_bot R _ (garnirColSubmodule_eq_bot_of_colLen_eq_zero R μ)

/-- The minimal Garnir submodule is the supremum over `c ∈ Finset.range (μ.rowLen 0 - 1)`. -/
theorem garnirMinSubmodule_eq_iSup_range (μ : YoungDiagram) :
    garnirMinSubmodule R μ = ⨆ c ∈ Finset.range (μ.rowLen 0 - 1), garnirMinColSubmodule R μ c :=
  iSup_eq_iSup_range_of_eq_bot R _ (garnirMinColSubmodule_eq_bot_of_colLen_eq_zero R μ)

/-- The maximal Garnir submodule is the supremum over `c ∈ Finset.range (μ.rowLen 0 - 1)`. -/
theorem garnirMaxSubmodule_eq_iSup_range (μ : YoungDiagram) :
    garnirMaxSubmodule R μ = ⨆ c ∈ Finset.range (μ.rowLen 0 - 1), garnirMaxColSubmodule R μ c :=
  iSup_eq_iSup_range_of_eq_bot R _ (garnirMaxColSubmodule_eq_bot_of_colLen_eq_zero R μ)

private theorem span_comap_columnTabloidRep {μ : YoungDiagram}
    (S : Set (columnTabloidSpace R μ)) (hS : ∀ σ, ∀ v ∈ S, columnTabloidRep R μ σ v ∈ S)
    (σ : Equiv.Perm (Fin μ.card)) ⦃v : columnTabloidSpace R μ⦄ (hv : v ∈ Submodule.span R S) :
    columnTabloidRep R μ σ v ∈ Submodule.span R S :=
  (Submodule.span_le.mpr fun w hw ↦ Submodule.subset_span (hS σ w hw) :
    Submodule.span R S ≤ (Submodule.span R S).comap (columnTabloidRep R μ σ)) hv

private theorem iSup_apply_mem {μ : YoungDiagram}
    (S : ℕ → Submodule R (columnTabloidSpace R μ))
    (hS : ∀ c σ, ∀ ⦃v : columnTabloidSpace R μ⦄, v ∈ S c → columnTabloidRep R μ σ v ∈ S c)
    (σ : Equiv.Perm (Fin μ.card)) ⦃v : columnTabloidSpace R μ⦄ (hv : v ∈ ⨆ c, S c) :
    columnTabloidRep R μ σ v ∈ ⨆ c, S c :=
  (iSup_le fun c _ hw ↦ Submodule.mem_comap.mpr (le_iSup S c (hS c σ hw)) :
    (⨆ c, S c) ≤ (⨆ c, S c).comap (columnTabloidRep R μ σ)) hv

/-- The column-`c` Garnir submodule as a subrepresentation of `columnTabloidRep R μ`. -/
noncomputable def garnirColSubrepresentation (μ : YoungDiagram) (c : ℕ) :
    Subrepresentation (columnTabloidRep R μ) where
  toSubmodule := garnirColSubmodule R μ c
  apply_mem_toSubmodule σ _ hv := span_comap_columnTabloidRep R
    { v | ∃ (t : YoungTableau μ) (k : ℕ) (_ : 1 ≤ k) (hk : k ≤ μ.colLen (c + 1)),
      v = YoungTableau.fultonGarnir R t c k hk }
    (fun τ _ ⟨t, k, hk1, hk, h⟩ ↦ ⟨YoungTableau.relabel τ t, k, hk1, hk,
      by rw [h, columnTabloidRep_fultonGarnir]⟩) σ hv

/-- The underlying submodule of `garnirColSubrepresentation` is `garnirColSubmodule`. -/
@[simp] theorem garnirColSubrepresentation_toSubmodule (μ : YoungDiagram) (c : ℕ) :
    (garnirColSubrepresentation R μ c).toSubmodule = garnirColSubmodule R μ c := (rfl)

/-- The full Garnir submodule as a subrepresentation of `columnTabloidRep R μ`. -/
noncomputable def garnirSubrepresentation (μ : YoungDiagram) :
    Subrepresentation (columnTabloidRep R μ) where
  toSubmodule := garnirSubmodule R μ
  apply_mem_toSubmodule σ := iSup_apply_mem R (garnirColSubmodule R μ)
    (fun c τ ↦ (garnirColSubrepresentation R μ c).apply_mem_toSubmodule τ) σ

/-- The underlying submodule of `garnirSubrepresentation` is `garnirSubmodule`. -/
@[simp] theorem garnirSubrepresentation_toSubmodule (μ : YoungDiagram) :
    (garnirSubrepresentation R μ).toSubmodule = garnirSubmodule R μ := (rfl)

/-- The minimal Garnir submodule as a subrepresentation of `columnTabloidRep R μ`. -/
noncomputable def garnirMinSubrepresentation (μ : YoungDiagram) :
    Subrepresentation (columnTabloidRep R μ) where
  toSubmodule := garnirMinSubmodule R μ
  apply_mem_toSubmodule σ := iSup_apply_mem R (garnirMinColSubmodule R μ)
    (fun c τ _ hw ↦ span_comap_columnTabloidRep R
      { v | ∃ (t : YoungTableau μ) (hk : 1 ≤ μ.colLen (c + 1)),
        v = YoungTableau.fultonGarnir R t c 1 hk }
      (fun ρ _ ⟨t, hk, h⟩ ↦
        ⟨YoungTableau.relabel ρ t, hk, by rw [h, columnTabloidRep_fultonGarnir]⟩) τ hw) σ

/-- The underlying submodule of `garnirMinSubrepresentation` is `garnirMinSubmodule`. -/
@[simp] theorem garnirMinSubrepresentation_toSubmodule (μ : YoungDiagram) :
    (garnirMinSubrepresentation R μ).toSubmodule = garnirMinSubmodule R μ := (rfl)

/-- The maximal Garnir submodule as a subrepresentation of `columnTabloidRep R μ`. -/
noncomputable def garnirMaxSubrepresentation (μ : YoungDiagram) :
    Subrepresentation (columnTabloidRep R μ) where
  toSubmodule := garnirMaxSubmodule R μ
  apply_mem_toSubmodule σ := iSup_apply_mem R (garnirMaxColSubmodule R μ)
    (fun c τ _ hw ↦ span_comap_columnTabloidRep R
      { v | ∃ (t : YoungTableau μ) (_ : 1 ≤ μ.colLen (c + 1)),
        v = YoungTableau.fultonGarnir R t c (μ.colLen (c + 1)) le_rfl }
      (fun ρ _ ⟨t, hc, h⟩ ↦
        ⟨YoungTableau.relabel ρ t, hc, by rw [h, columnTabloidRep_fultonGarnir]⟩) τ hw) σ

/-- The underlying submodule of `garnirMaxSubrepresentation` is `garnirMaxSubmodule`. -/
@[simp] theorem garnirMaxSubrepresentation_toSubmodule (μ : YoungDiagram) :
    (garnirMaxSubrepresentation R μ).toSubmodule = garnirMaxSubmodule R μ := (rfl)

/-- The maximal Garnir submodule at column `c` is already spanned by the maximal Garnir elements
indexed by column-strict tableaux. -/
theorem garnirMaxColSubmodule_eq_span_columnStrict (μ : YoungDiagram) (c : ℕ) :
    garnirMaxColSubmodule R μ c = Submodule.span R
      { v | ∃ (t : YoungTableau μ) (_ : t.IsColumnStrict) (_ : 1 ≤ μ.colLen (c + 1)),
        v = YoungTableau.fultonGarnir R t c (μ.colLen (c + 1)) le_rfl } := by
  rw [garnirMaxColSubmodule_def]
  refine le_antisymm ?_ (Submodule.span_mono fun _ ⟨t, _, hc, h⟩ ↦ ⟨t, hc, h⟩)
  rw [Submodule.span_le]; rintro _ ⟨t, hc, rfl⟩
  have hsort := YoungTableau.fultonGarnir_max_relabel_of_mem_colSubgroup R t c
    (YoungTableau.colSortPerm_mem_colSubgroup t)
  rw [YoungTableau.relabel_colSortPerm] at hsort
  have heq : YoungTableau.fultonGarnir R t c (μ.colLen (c + 1)) le_rfl =
      ((Equiv.Perm.sign (YoungTableau.colSortPerm t) : ℤ) : R) •
        YoungTableau.fultonGarnir R (YoungTableau.sortCol t) c (μ.colLen (c + 1)) le_rfl := by
    rw [hsort, smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  rw [SetLike.mem_coe, heq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨YoungTableau.sortCol t, YoungTableau.sortCol_isColumnStrict t, hc, rfl⟩)

/-- The maximal Garnir submodule is already spanned by the maximal Garnir elements indexed by
column-strict tableaux. -/
theorem garnirMaxSubmodule_eq_span_columnStrict (μ : YoungDiagram) :
    garnirMaxSubmodule R μ = Submodule.span R
      { v | ∃ (c : ℕ) (t : YoungTableau μ) (_ : t.IsColumnStrict) (_ : 1 ≤ μ.colLen (c + 1)),
        v = YoungTableau.fultonGarnir R t c (μ.colLen (c + 1)) le_rfl } := by
  rw [garnirMaxSubmodule_def]; simp_rw [garnirMaxColSubmodule_eq_span_columnStrict R μ]
  rw [← Submodule.span_iUnion]; congr 1; ext v; simp

/-- The partition-indexed full Garnir quotient representation $M^\lambda_R / G^\lambda_R$ bundled
as an `FDRep`. -/
noncomputable abbrev garnirQuotientModule {n : ℕ} (lam : n.Partition) :
    FDRep R (Equiv.Perm (Fin n)) :=
  FDRep.of ((garnirSubrepresentation R (YoungDiagram.ofPartition lam)).quotient.comp
    (finCongr (YoungDiagram.card_ofPartition lam).symm).permCongrHom.toMonoidHom)

/-- The partition-indexed minimal Garnir quotient representation
$M^\lambda_R / G^{\lambda,\mathrm{min}}_R$ bundled as an `FDRep`. -/
noncomputable abbrev garnirMinQuotientModule {n : ℕ} (lam : n.Partition) :
    FDRep R (Equiv.Perm (Fin n)) :=
  FDRep.of ((garnirMinSubrepresentation R (YoungDiagram.ofPartition lam)).quotient.comp
    (finCongr (YoungDiagram.card_ofPartition lam).symm).permCongrHom.toMonoidHom)

/-- The partition-indexed maximal Garnir quotient representation
$M^\lambda_R / G^{\lambda,\mathrm{max}}_R$ bundled as an `FDRep`. -/
noncomputable abbrev garnirMaxQuotientModule {n : ℕ} (lam : n.Partition) :
    FDRep R (Equiv.Perm (Fin n)) :=
  FDRep.of ((garnirMaxSubrepresentation R (YoungDiagram.ofPartition lam)).quotient.comp
    (finCongr (YoungDiagram.card_ofPartition lam).symm).permCongrHom.toMonoidHom)

end GarnirSubmodules
end SymmetricGroup
