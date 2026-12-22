/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Extension.LinearExtension
public import TauCeti.Combinatorics.Young.Corner
public import Mathlib.Logic.Relation

/-!
# Skew Cell Posets, Skew Standard Young Tableaux, and Excited Diagrams

This module provides the combinatorial poset and excited-diagram infrastructure underlying skew
standard Young tableaux and Naruse's hook-length formula, proved under standard Lean axioms:

1. **Skew shape poset and skew standard Young tableaux**:
   - `PaperLib.YoungDiagram.SkewCell`: the induced subposet of cells in
     `outer.cells \ inner.cells` under the coordinatewise partial order on `ℕ × ℕ`.
   - `PaperLib.YoungDiagram.SkewSYT`: bijective strictly monotone labelings
     `SkewCell inner outer ≃ Fin (Fintype.card (SkewCell inner outer))`, canonically equivalent to
     linear extensions of `SkewCell inner outer`
     (`PaperLib.YoungDiagram.SkewSYT.equivLinearExtension`).
   - Corner recursion for `Order.linearExtensionCount (SkewCell inner outer)`:
     `PaperLib.YoungDiagram.linearExtensionCount_skewCell_self` and
     `PaperLib.YoungDiagram.linearExtensionCount_skewCell_eq_sum_corners`.
2. **Excited diagrams and their corner decomposition**:
   - `PaperLib.YoungDiagram.ExcitedStep`, `PaperLib.YoungDiagram.IsExcitedDiagram`, and
     `PaperLib.YoungDiagram.excitedDiagrams`: elementary excited moves `(i, j) ↦ (i + 1, j + 1)`
     inside `outer`, their reflexive-transitive closure starting from `inner`, and the resulting
     finite set of excited diagrams.
   - Corner decomposition (`PaperLib.YoungDiagram.filter_notMem_excitedDiagrams`,
     `PaperLib.YoungDiagram.filter_mem_excitedDiagrams_of_isCorner`,
     `PaperLib.YoungDiagram.filter_mem_excitedDiagrams_eq_empty`): partitioning excited diagrams by
     membership of a corner `c ∈ outer.corners \ inner.cells`.

## Main declarations

- `PaperLib.YoungDiagram.SkewCell`, `PaperLib.YoungDiagram.card_skewCell`,
  `PaperLib.YoungDiagram.card_skewCell_eq_sub`
- `PaperLib.YoungDiagram.SkewSYT`, `PaperLib.YoungDiagram.SkewSYT.equivLinearExtension`,
  `PaperLib.YoungDiagram.card_skewSYT_eq_linearExtensionCount`
- `PaperLib.YoungDiagram.linearExtensionCount_skewCell_self`,
  `PaperLib.YoungDiagram.linearExtensionCount_skewCell_eq_sum_corners`
- `PaperLib.YoungDiagram.ExcitedStep`, `PaperLib.YoungDiagram.IsExcitedDiagram`,
  `PaperLib.YoungDiagram.excitedDiagrams`, `PaperLib.YoungDiagram.mem_excitedDiagrams_iff`,
  `PaperLib.YoungDiagram.subset_of_isExcitedDiagram`,
  `PaperLib.YoungDiagram.card_of_isExcitedDiagram`, `PaperLib.YoungDiagram.excitedDiagrams_self`,
  `PaperLib.YoungDiagram.excitedDiagrams_bot`
- `PaperLib.YoungDiagram.filter_notMem_excitedDiagrams`,
  `PaperLib.YoungDiagram.filter_mem_excitedDiagrams_of_isCorner`,
  `PaperLib.YoungDiagram.filter_mem_excitedDiagrams_eq_empty`

## References

* T. Ikeda and H. Naruse, *Excited Young diagrams and equivariant Schubert calculus*,
  Trans. Amer. Math. Soc. **361** (2009), no. 10, doi:10.1090/s0002-9947-09-04879-x.
* A. H. Morales, I. Pak, and G. Panova, *Hook formulas for skew shapes I. $q$-analogues and
  bijections*, J. Combin. Theory Ser. A **154** (2018), 350–405, doi:10.1016/j.jcta.2017.09.002.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge Univ. Press, Cambridge (1999),
  doi:10.1017/cbo9780511609589.
* W. Fulton, *Young Tableaux*, Cambridge Univ. Press, Cambridge (1996),
  doi:10.1017/cbo9780511626241.
* Dylan Heuer, Sara Solhjem, Jessica Striker, *On nu Faces of Partial Alternating Sign Matrix
  Polytopes*, arXiv:2403.02204 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.YoungDiagram

open Finset Nat
open _root_.YoungDiagram

/-! ### 1. Skew shape poset and skew standard Young tableaux -/

section SkewPoset

/-- The induced subposet of cells of the skew Young diagram `outer / inner`, equipped with the
coordinatewise partial order inherited from `ℕ × ℕ`. -/
abbrev SkewCell (inner outer : YoungDiagram) : Type :=
  ↥(outer.cells \ inner.cells)

/-- The cardinality of `SkewCell inner outer` equals `(outer.cells \ inner.cells).card`. -/
lemma card_skewCell (inner outer : YoungDiagram) :
    Fintype.card (SkewCell inner outer) = (outer.cells \ inner.cells).card :=
  Fintype.card_coe _

/-- When `inner ≤ outer`, the cardinality of `SkewCell inner outer` is `outer.card - inner.card`. -/
theorem card_skewCell_eq_sub {inner outer : YoungDiagram} (h : inner ≤ outer) :
    Fintype.card (SkewCell inner outer) = outer.card - inner.card := by
  rw [card_skewCell, Finset.card_sdiff_of_subset (cells_subset_iff.mpr h)]

/-- A standard Young tableau of skew shape `outer / inner`: a strictly monotone bijection from the
skew cell poset `SkewCell inner outer` to `Fin (Fintype.card (SkewCell inner outer))`. -/
@[ext]
structure SkewSYT (inner outer : YoungDiagram) where
  /-- The underlying bijection from skew cells to `Fin |outer / inner|`. -/
  toEquiv : SkewCell inner outer ≃ Fin (Fintype.card (SkewCell inner outer))
  /-- Labels strictly increase in the coordinatewise order (along rows and down columns). -/
  strictMono : StrictMono toEquiv

namespace SkewSYT

/-- Canonical equivalence between skew standard Young tableaux and linear extensions of
`SkewCell inner outer`. -/
@[expose] def equivLinearExtension (inner outer : YoungDiagram) :
    SkewSYT inner outer ≃
      {e : Fin (Fintype.card (SkewCell inner outer)) ≃ SkewCell inner outer //
        e.IsLinearExtension} where
  toFun T := ⟨T.toEquiv.symm, Equiv.isLinearExtension_iff_strictMono_symm.mpr (by
    simpa only [Equiv.symm_symm] using T.strictMono)⟩
  invFun e := ⟨e.val.symm, Equiv.isLinearExtension_iff_strictMono_symm.mp e.property⟩
  left_inv T := by
    ext c
    rfl
  right_inv e := by
    apply Subtype.ext
    ext i : 1
    rfl

/-- The underlying bijection of `equivLinearExtension inner outer T` is `T.toEquiv.symm`. -/
@[simp, grind =]
lemma equivLinearExtension_apply_coe {inner outer : YoungDiagram} (T : SkewSYT inner outer) :
    (equivLinearExtension inner outer T).val = T.toEquiv.symm :=
  rfl

/-- The underlying bijection of `(equivLinearExtension inner outer).symm e` is `e.1.symm`. -/
@[simp, grind =]
lemma equivLinearExtension_symm_apply_toEquiv {inner outer : YoungDiagram}
    (e : {e : Fin (Fintype.card (SkewCell inner outer)) ≃ SkewCell inner outer //
      e.IsLinearExtension}) :
    ((equivLinearExtension inner outer).symm e).toEquiv = e.val.symm :=
  rfl

/-- `SkewSYT inner outer` is finite. -/
noncomputable instance instFintype (inner outer : YoungDiagram) :
    Fintype (SkewSYT inner outer) := by
  classical
  let _ : Fintype {e : Fin (Fintype.card (SkewCell inner outer)) ≃ SkewCell inner outer //
      e.IsLinearExtension} := Fintype.ofFinite _
  exact Fintype.ofEquiv _ (equivLinearExtension inner outer).symm

end SkewSYT

/-- The number of skew standard Young tableaux of shape `outer / inner` equals the number of linear
extensions of the skew cell poset `SkewCell inner outer`. -/
theorem card_skewSYT_eq_linearExtensionCount (inner outer : YoungDiagram) :
    Fintype.card (SkewSYT inner outer) = Order.linearExtensionCount (SkewCell inner outer) := by
  classical
  have _ : Fintype {e : Fin (Fintype.card (SkewCell inner outer)) ≃ SkewCell inner outer //
      e.IsLinearExtension} := Fintype.ofFinite _
  rw [Order.linearExtensionCount_eq_card]
  exact Fintype.card_congr (SkewSYT.equivLinearExtension inner outer)

/-- The empty skew shape `outer / outer` has exactly one linear extension. -/
theorem linearExtensionCount_skewCell_self (outer : YoungDiagram) :
    Order.linearExtensionCount (SkewCell outer outer) = 1 := by
  have : IsEmpty (SkewCell outer outer) := ⟨fun c ↦ by simpa using c.property⟩
  exact Order.linearExtensionCount_of_isEmpty _

/-- In `SkewCell inner outer`, a cell is maximal if and only if it is a corner of `outer`. -/
private lemma isMax_skewCell_iff {inner outer : YoungDiagram} (c : SkewCell inner outer) :
    IsMax c ↔ IsCorner outer c.val := by
  have hc_mem : c.val ∈ outer := (Finset.mem_sdiff.mp c.property).1
  have hc_not : c.val ∉ inner := (Finset.mem_sdiff.mp c.property).2
  constructor
  · intro hmax
    rw [isCorner_def]
    refine ⟨hc_mem, fun hright ↦ ?_, fun hbelow ↦ ?_⟩
    · have hnot : (c.val.1, c.val.2 + 1) ∉ inner := fun hi ↦
        hc_not (inner.up_left_mem le_rfl (Nat.le_succ _) hi)
      let d : SkewCell inner outer :=
        ⟨(c.val.1, c.val.2 + 1), Finset.mem_sdiff.mpr ⟨hright, hnot⟩⟩
      have hdc : d ≤ c := hmax ⟨le_rfl, Nat.le_succ _⟩
      have hle : c.val.2 + 1 ≤ c.val.2 := hdc.2
      omega
    · have hnot : (c.val.1 + 1, c.val.2) ∉ inner := fun hi ↦
        hc_not (inner.up_left_mem (Nat.le_succ _) le_rfl hi)
      let d : SkewCell inner outer :=
        ⟨(c.val.1 + 1, c.val.2), Finset.mem_sdiff.mpr ⟨hbelow, hnot⟩⟩
      have hdc : d ≤ c := hmax ⟨Nat.le_succ _, le_rfl⟩
      have hle : c.val.1 + 1 ≤ c.val.1 := hdc.1
      omega
  · intro hcor d hcd
    exact (hcor.eq_of_le (Finset.mem_sdiff.mp d.property).1 hcd).le

/-- Deleting a corner `c` of `outer` outside `inner` from `SkewCell inner outer` is order-isomorphic
to `SkewCell inner (outer.erase c)`. -/
private def skewCellNeOrderIso {inner outer : YoungDiagram} {c : SkewCell inner outer}
    (hc : IsCorner outer c.val) :
    {x : SkewCell inner outer // x ≠ c} ≃o SkewCell inner (outer.erase c.val) where
  toFun x := ⟨x.val.val, by
    rw [hc.cells_erase]
    have hx := Finset.mem_sdiff.mp x.val.property
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun h ↦ x.property
        (Subtype.ext h), hx.1⟩, hx.2⟩⟩
  invFun y := ⟨⟨y.val, by
    have hy := Finset.mem_sdiff.mp y.property
    have hy1 : y.val ∈ outer.cells.erase c.val := hc.cells_erase ▸ hy.1
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hy1, hy.2⟩⟩, fun h ↦ by
    have hy1 : y.val ∈ outer.cells.erase c.val :=
        hc.cells_erase ▸ (Finset.mem_sdiff.mp y.property).1
    exact (Finset.mem_erase.mp hy1).1 (congrArg Subtype.val h)⟩
  left_inv x := Subtype.ext (Subtype.ext rfl)
  right_inv y := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

/-- Corner recursion for the number of linear extensions of a nonempty skew shape `outer / inner`:
partitioning by the position of the largest label gives the sum over corners of `outer` outside
`inner`. -/
theorem linearExtensionCount_skewCell_eq_sum_corners {inner outer : YoungDiagram}
    (h : inner < outer) :
    Order.linearExtensionCount (SkewCell inner outer) =
      ∑ c ∈ outer.corners \ inner.cells,
        Order.linearExtensionCount (SkewCell inner (outer.erase c)) := by
  have hne_sdiff : (outer.cells \ inner.cells).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact h.not_ge (cells_subset_iff.mp hsub)
  have : Nonempty (SkewCell inner outer) :=
    let ⟨c, hc⟩ := hne_sdiff
    ⟨⟨c, hc⟩⟩
  rw [Order.linearExtensionCount_eq_sum_isMax (SkewCell inner outer)]
  refine Finset.sum_bij (fun u _ ↦ u.val) ?_ ?_ ?_ ?_
  · intro u hu
    have hcor : IsCorner outer u.val :=
        (isMax_skewCell_iff u).mp ((Set.Finite.mem_toFinset _).mp hu)
    exact Finset.mem_sdiff.mpr ⟨mem_corners.mpr hcor, (Finset.mem_sdiff.mp u.property).2⟩
  · intro u₁ _ u₂ _ hEq
    exact Subtype.ext hEq
  · intro c hc
    have hcs := Finset.mem_sdiff.mp hc
    have hcor : IsCorner outer c := mem_corners.mp hcs.1
    refine ⟨⟨c, Finset.mem_sdiff.mpr ⟨hcor.mem, hcs.2⟩⟩, ?_, rfl⟩
    exact (Set.Finite.mem_toFinset _).mpr ((isMax_skewCell_iff _).mpr hcor)
  · intro u hu
    have hcor : IsCorner outer u.val :=
        (isMax_skewCell_iff u).mp ((Set.Finite.mem_toFinset _).mp hu)
    exact (skewCellNeOrderIso hcor).linearExtensionCount_eq

end SkewPoset

/-! ### 2. Excited diagrams and corner decomposition -/

section ExcitedDiagrams

/-- An elementary excited move inside `outer`: moving a cell `(i, j) ∈ D` diagonally down-right to
`(i + 1, j + 1) ∈ outer` when `(i + 1, j)`, `(i, j + 1)`, and `(i + 1, j + 1)` are unoccupied in
`D`. -/
@[expose] def ExcitedStep (outer : YoungDiagram) (D D' : Finset (ℕ × ℕ)) : Prop :=
  ∃ i j : ℕ, (i, j) ∈ D ∧ (i + 1, j) ∉ D ∧ (i, j + 1) ∉ D ∧ (i + 1, j + 1) ∉ D ∧
    (i + 1, j + 1) ∈ outer ∧ D' = insert (i + 1, j + 1) (D.erase (i, j))

/-- Unfolding lemma for `PaperLib.YoungDiagram.ExcitedStep`. -/
lemma excitedStep_def (outer : YoungDiagram) (D D' : Finset (ℕ × ℕ)) :
    ExcitedStep outer D D' ↔
      ∃ i j : ℕ, (i, j) ∈ D ∧ (i + 1, j) ∉ D ∧ (i, j + 1) ∉ D ∧ (i + 1, j + 1) ∉ D ∧
        (i + 1, j + 1) ∈ outer ∧ D' = insert (i + 1, j + 1) (D.erase (i, j)) :=
  Iff.rfl

/-- A set of cells `D` is an **excited diagram** of the skew shape `outer / inner` if it is
reachable from `inner.cells` by a finite sequence of elementary excited moves inside `outer`. -/
@[expose] def IsExcitedDiagram (inner outer : YoungDiagram) (D : Finset (ℕ × ℕ)) : Prop :=
  Relation.ReflTransGen (ExcitedStep outer) inner.cells D

/-- Unfolding lemma for `PaperLib.YoungDiagram.IsExcitedDiagram`. -/
lemma isExcitedDiagram_def (inner outer : YoungDiagram) (D : Finset (ℕ × ℕ)) :
    IsExcitedDiagram inner outer D ↔ Relation.ReflTransGen (ExcitedStep outer) inner.cells D :=
  Iff.rfl

/-- An elementary excited step preserves containment inside `outer.cells`. -/
lemma ExcitedStep.subset {outer : YoungDiagram} {D D' : Finset (ℕ × ℕ)}
    (hstep : ExcitedStep outer D D') (hsub : D ⊆ outer.cells) :
    D' ⊆ outer.cells := by
  obtain ⟨i, j, -, -, -, -, hmem, rfl⟩ := hstep
  exact Finset.insert_subset hmem ((Finset.erase_subset _ _).trans hsub)

/-- An elementary excited step preserves cardinality. -/
lemma ExcitedStep.card_eq {outer : YoungDiagram} {D D' : Finset (ℕ × ℕ)}
    (hstep : ExcitedStep outer D D') :
    D'.card = D.card := by
  obtain ⟨i, j, hij, -, -, hij', -, rfl⟩ := hstep
  have hnot : (i + 1, j + 1) ∉ D.erase (i, j) := fun h ↦ hij' (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hij]
  exact Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨(i, j), hij⟩)

/-- Every excited diagram of `outer / inner` (for `inner ≤ outer`) is contained in `outer.cells`. -/
theorem subset_of_isExcitedDiagram {inner outer : YoungDiagram} (h : inner ≤ outer)
    {D : Finset (ℕ × ℕ)} (hD : IsExcitedDiagram inner outer D) :
    D ⊆ outer.cells := by
  induction hD with
  | refl => exact cells_subset_iff.mpr h
  | tail _ hstep ih => exact hstep.subset ih

/-- Every excited diagram of `outer / inner` has cardinality `inner.card`. -/
theorem card_of_isExcitedDiagram {inner outer : YoungDiagram} {D : Finset (ℕ × ℕ)}
    (hD : IsExcitedDiagram inner outer D) :
    D.card = inner.card := by
  induction hD with
  | refl => rfl
  | tail _ hstep ih => exact hstep.card_eq.trans ih

/-- The finite set of all excited diagrams of the skew shape `outer / inner`, cut out from the
powerset of `outer.cells`. -/
@[expose] noncomputable def excitedDiagrams (inner outer : YoungDiagram) :
    Finset (Finset (ℕ × ℕ)) :=
  let _ := Classical.decPred (IsExcitedDiagram inner outer)
  outer.cells.powerset.filter (IsExcitedDiagram inner outer)

/-- Characterization of membership in `PaperLib.YoungDiagram.excitedDiagrams` when
`inner ≤ outer`. -/
@[simp, grind =]
theorem mem_excitedDiagrams_iff {inner outer : YoungDiagram} (h : inner ≤ outer)
    {D : Finset (ℕ × ℕ)} :
    D ∈ excitedDiagrams inner outer ↔ IsExcitedDiagram inner outer D := by
  classical
  simp only [excitedDiagrams, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  exact subset_of_isExcitedDiagram h

/-- For `inner = outer`, no excited move can leave `outer.cells`, so the only excited diagram is
`outer.cells` itself. -/
@[simp, grind =]
theorem excitedDiagrams_self (outer : YoungDiagram) :
    excitedDiagrams outer outer = {outer.cells} := by
  ext D
  rw [mem_excitedDiagrams_iff le_rfl, Finset.mem_singleton]
  constructor
  · intro hD
    exact Finset.eq_of_subset_of_card_le (subset_of_isExcitedDiagram le_rfl hD)
      (card_of_isExcitedDiagram hD).ge
  · rintro rfl
    exact Relation.ReflTransGen.refl

/-- For `inner = ⊥`, the only excited diagram is the empty set `∅`. -/
@[simp, grind =]
theorem excitedDiagrams_bot (outer : YoungDiagram) :
    excitedDiagrams ⊥ outer = {∅} := by
  ext D
  rw [mem_excitedDiagrams_iff bot_le, Finset.mem_singleton]
  constructor
  · intro hD
    have hcard := card_of_isExcitedDiagram hD
    exact Finset.card_eq_zero.mp (by simpa [YoungDiagram.card] using hcard)
  · rintro rfl
    exact Relation.ReflTransGen.refl

/-- Monotonicity of `ExcitedStep` in the outer diagram. -/
private lemma ExcitedStep.mono {outer₁ outer₂ : YoungDiagram} (h : outer₁ ≤ outer₂)
    {D D' : Finset (ℕ × ℕ)} (hstep : ExcitedStep outer₁ D D') :
    ExcitedStep outer₂ D D' := by
  obtain ⟨i, j, h1, h2, h3, h4, h5, rfl⟩ := hstep
  exact ⟨i, j, h1, h2, h3, h4, h h5, rfl⟩

/-- Monotonicity of `IsExcitedDiagram` in the outer diagram. -/
private lemma IsExcitedDiagram.mono_outer {inner outer₁ outer₂ : YoungDiagram}
    (h : outer₁ ≤ outer₂) {D : Finset (ℕ × ℕ)} (hD : IsExcitedDiagram inner outer₁ D) :
    IsExcitedDiagram inner outer₂ D := by
  induction hD with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (hstep.mono h)

/-- A cell placed at a corner `c` of `outer` can never leave `c` in any excited move in `outer`. -/
private lemma ExcitedStep.mem_of_isCorner {outer : YoungDiagram} {c : ℕ × ℕ}
    (hc : IsCorner outer c) {D D' : Finset (ℕ × ℕ)} (hstep : ExcitedStep outer D D')
    (hmem : c ∈ D) :
    c ∈ D' := by
  obtain ⟨i, j, -, -, -, -, hdest, rfl⟩ := hstep
  refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hmem⟩)
  rintro rfl
  exact hc.below_notMem (outer.up_left_mem le_rfl (Nat.le_succ _) hdest)

/-- Part 1 of the corner decomposition: excited diagrams of `outer / inner` avoiding a corner `c` of
`outer` outside `inner` are precisely the excited diagrams of `(outer.erase c) / inner`. -/
theorem filter_notMem_excitedDiagrams {inner outer : YoungDiagram} (hle : inner ≤ outer)
    {c : ℕ × ℕ} (hc : IsCorner outer c) (hc_not : c ∉ inner) :
    (excitedDiagrams inner outer).filter (fun D ↦ c ∉ D) =
      excitedDiagrams inner (outer.erase c) := by
  have hle' : inner ≤ outer.erase c := fun d hd ↦
    hc.mem_erase_iff.mpr ⟨hle hd, fun hEq ↦ hc_not (hEq ▸ hd)⟩
  ext D
  simp only [Finset.mem_filter, mem_excitedDiagrams_iff hle, mem_excitedDiagrams_iff hle']
  constructor
  · rintro ⟨hD, hcD⟩
    induction hD with
    | refl => exact Relation.ReflTransGen.refl
    | @tail D₁ D₂ hpath hstep ih =>
      have hcD₁ : c ∉ D₁ := fun h ↦ hcD (hstep.mem_of_isCorner hc h)
      refine (ih hcD₁).tail ?_
      obtain ⟨i, j, h1, h2, h3, h4, h5, rfl⟩ := hstep
      have hne : (i + 1, j + 1) ≠ c := fun hEq ↦ hcD (hEq ▸ Finset.mem_insert_self _ _)
      exact ⟨i, j, h1, h2, h3, h4, hc.mem_erase_iff.mpr ⟨h5, hne⟩, rfl⟩
  · intro hD
    refine ⟨hD.mono_outer (outer.erase_le c), ?_⟩
    have hsub := subset_of_isExcitedDiagram hle' hD
    exact fun hmem ↦ notMem_erase (hsub hmem)

/-- Sliding a single cell `(a, b)` down the diagonal to `(a + k, b + k)` while keeping a disjoint
base set `B` fixed, provided `B` has no cells weakly below-and-right of `(a, b)`. -/
private lemma reflTransGen_slide_diag {outer : YoungDiagram} {B : Finset (ℕ × ℕ)}
    {a b : ℕ} (hB : ∀ x ∈ B, ¬ (a ≤ x.1 ∧ b ≤ x.2)) :
    ∀ k : ℕ, (a + k, b + k) ∈ outer →
      Relation.ReflTransGen (ExcitedStep outer)
        (insert (a, b) B) (insert (a + k, b + k) B)
  | 0, _ => Relation.ReflTransGen.refl
  | k + 1, hmem => by
    have hmem_k : (a + k, b + k) ∈ outer :=
      outer.up_left_mem (Nat.le_succ _) (Nat.le_succ _) hmem
    have hih := reflTransGen_slide_diag hB k hmem_k
    refine hih.tail ?_
    refine ⟨a + k, b + k, Finset.mem_insert_self _ _, ?_, ?_, ?_, hmem, ?_⟩
    · simp only [Finset.mem_insert, Prod.mk.injEq, not_or]
      exact ⟨by omega, fun h ↦ hB _ h ⟨by omega, by omega⟩⟩
    · simp only [Finset.mem_insert, Prod.mk.injEq, not_or]
      exact ⟨by omega, fun h ↦ hB _ h ⟨by omega, by omega⟩⟩
    · simp only [Finset.mem_insert, Prod.mk.injEq, not_or]
      exact ⟨by omega, fun h ↦ hB _ h ⟨by omega, by omega⟩⟩
    · have hnot : (a + k, b + k) ∉ B := fun h ↦ hB _ h ⟨by omega, by omega⟩
      rw [Finset.erase_insert hnot]
      rfl

/-- Inserting a corner `c` of `outer` preserves any excited step inside `outer.erase c`. -/
private lemma ExcitedStep.insert_corner {outer : YoungDiagram} {c : ℕ × ℕ}
    (hc : IsCorner outer c) {D D' : Finset (ℕ × ℕ)}
    (hstep : ExcitedStep (outer.erase c) D D') (hsub : D ⊆ (outer.erase c).cells) :
    ExcitedStep outer (insert c D) (insert c D') := by
  obtain ⟨i, j, h1, h2, h3, h4, h5, rfl⟩ := hstep
  have hc_ne_ij : (i, j) ≠ c := fun hEq ↦ notMem_erase (hsub (hEq ▸ h1))
  have hc_ne_dest : (i + 1, j + 1) ≠ c := (hc.mem_erase_iff.mp h5).2
  have hc_ne_down : (i + 1, j) ≠ c := by
    intro hEq
    have hmem : (i + 1, j + 1) ∈ outer := (hc.mem_erase_iff.mp h5).1
    have hc_right : (c.1, c.2 + 1) = (i + 1, j + 1) := by rw [← hEq]
    exact hc.right_notMem (hc_right ▸ hmem)
  have hc_ne_right : (i, j + 1) ≠ c := by
    intro hEq
    have hmem : (i + 1, j + 1) ∈ outer := (hc.mem_erase_iff.mp h5).1
    have hc_below : (c.1 + 1, c.2) = (i + 1, j + 1) := by rw [← hEq]
    exact hc.below_notMem (hc_below ▸ hmem)
  refine ⟨i, j, Finset.mem_insert_of_mem h1, ?_, ?_, ?_, (hc.mem_erase_iff.mp h5).1, ?_⟩
  · simp [Finset.mem_insert, hc_ne_down, h2]
  · simp [Finset.mem_insert, hc_ne_right, h3]
  · simp [Finset.mem_insert, hc_ne_dest, h4]
  · rw [Finset.erase_insert_of_ne hc_ne_ij.symm, Finset.insert_comm]

/-- Particle-tracking invariant for excited paths: each initial cell of `inner` moves along its own
diagonal without crossing cells from adjacent diagonals. -/
private structure ExcitedTrace (inner outer : YoungDiagram) (D : Finset (ℕ × ℕ)) where
  pos : ↥inner.cells → ℕ × ℕ
  inj : Function.Injective pos
  image_eq : Finset.univ.image pos = D
  diag : ∀ u : ↥inner.cells, (pos u).2 + u.val.1 = u.val.2 + (pos u).1
  row_le : ∀ (u v : ↥inner.cells), u.val.1 = v.val.1 → u.val.2 + 1 = v.val.2 →
    (pos u).1 ≤ (pos v).1
  col_le : ∀ (u v : ↥inner.cells), u.val.2 = v.val.2 → u.val.1 + 1 = v.val.1 →
    (pos u).2 ≤ (pos v).2

private def excitedTraceRefl (inner outer : YoungDiagram) :
    ExcitedTrace inner outer inner.cells where
  pos u := u.val
  inj := Subtype.val_injective
  image_eq := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
  diag u := by omega
  row_le u v h1 _ := by omega
  col_le u v h2 _ := by omega

private lemma excitedTrace_step {inner outer : YoungDiagram} {D D' : Finset (ℕ × ℕ)}
    (T : ExcitedTrace inner outer D) (hstep : ExcitedStep outer D D') :
    ∃ (T' : ExcitedTrace inner outer D') (u₀ : ↥inner.cells) (i j : ℕ),
      (∀ u, u ≠ u₀ → T'.pos u = T.pos u) ∧
      T.pos u₀ = (i, j) ∧ T'.pos u₀ = (i + 1, j + 1) ∧
      (i, j) ∈ D ∧ (i + 1, j) ∉ D ∧ (i, j + 1) ∉ D ∧ (i + 1, j + 1) ∉ D ∧
      (i + 1, j + 1) ∈ outer ∧ D' = insert (i + 1, j + 1) (D.erase (i, j)) := by
  classical
  obtain ⟨i, j, hij, hdown, hright, hdest, hmem_outer, hD'⟩ := hstep
  have hij_img : (i, j) ∈ Finset.univ.image T.pos := T.image_eq.symm ▸ hij
  obtain ⟨u₀, -, hu₀⟩ := Finset.mem_image.mp hij_img
  let pos' : ↥inner.cells → ℕ × ℕ := Function.update T.pos u₀ (i + 1, j + 1)
  have hinj' : Function.Injective pos' := by
    intro u v huv
    by_cases hu : u = u₀ <;> by_cases hv : v = u₀
    · exact hu.trans hv.symm
    · exfalso
      have h1 : pos' u = (i + 1, j + 1) := by simp [pos', hu]
      have h2 : pos' v = T.pos v := Function.update_of_ne hv _ _
      have hv_eq : T.pos v = (i + 1, j + 1) := h2.symm.trans (huv.symm.trans h1)
      exact hdest (T.image_eq ▸ Finset.mem_image.mpr ⟨v, Finset.mem_univ _, hv_eq⟩)
    · exfalso
      have h1 : pos' v = (i + 1, j + 1) := by simp [pos', hv]
      have h2 : pos' u = T.pos u := Function.update_of_ne hu _ _
      have hu_eq : T.pos u = (i + 1, j + 1) := h2.symm.trans (huv.trans h1)
      exact hdest (T.image_eq ▸ Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu_eq⟩)
    · have h1 : pos' u = T.pos u := Function.update_of_ne hu _ _
      have h2 : pos' v = T.pos v := Function.update_of_ne hv _ _
      exact T.inj (h1.symm.trans (huv.trans h2))
  have himg' : Finset.univ.image pos' = D' := by
    rw [hD', ← T.image_eq]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨u, rfl⟩
      by_cases hu : u = u₀
      · left; simp [pos', hu]
      · right
        refine ⟨?_, u, ?_⟩
        · rw [show pos' u = T.pos u from Function.update_of_ne hu _ _]
          intro hEq
          exact hu (T.inj (hEq.trans hu₀.symm))
        · exact (Function.update_of_ne hu _ _).symm
    · rintro (rfl | ⟨hne, u, rfl⟩)
      · exact ⟨u₀, by simp [pos']⟩
      · have hu : u ≠ u₀ := fun h ↦ hne (h ▸ hu₀)
        exact ⟨u, Function.update_of_ne hu _ _⟩
  have hdiag' : ∀ u, (pos' u).2 + u.val.1 = u.val.2 + (pos' u).1 := by
    intro u
    by_cases hu : u = u₀
    · subst hu
      have hd := T.diag u
      rw [hu₀] at hd
      simp only [pos', Function.update_self]
      omega
    · rw [show pos' u = T.pos u from Function.update_of_ne hu _ _]
      exact T.diag u
  have hrow' : ∀ u v, u.val.1 = v.val.1 → u.val.2 + 1 = v.val.2 → (pos' u).1 ≤ (pos' v).1 := by
    intro u v h1 h2
    have hold := T.row_le u v h1 h2
    by_cases hu : u = u₀ <;> by_cases hv : v = u₀
    · subst hu; subst hv; omega
    · subst hu
      rw [show pos' u = (i + 1, j + 1) from Function.update_self _ _ _,
        show pos' v = T.pos v from Function.update_of_ne hv _ _]
      rw [hu₀] at hold
      have hdv := T.diag v
      have hdu := T.diag u
      rw [hu₀] at hdu
      by_contra hlt
      have hfst : (T.pos v).1 = i := by omega
      have hsnd : (T.pos v).2 = j + 1 := by omega
      have hv_eq : T.pos v = (i, j + 1) := Prod.ext hfst hsnd
      exact hright (T.image_eq ▸ Finset.mem_image.mpr ⟨v, Finset.mem_univ _, hv_eq⟩)
    · subst hv
      rw [show pos' v = (i + 1, j + 1) from Function.update_self _ _ _,
        show pos' u = T.pos u from Function.update_of_ne hu _ _]
      rw [hu₀] at hold
      omega
    · rw [show pos' u = T.pos u from Function.update_of_ne hu _ _,
        show pos' v = T.pos v from Function.update_of_ne hv _ _]
      exact hold
  have hcol' : ∀ u v, u.val.2 = v.val.2 → u.val.1 + 1 = v.val.1 → (pos' u).2 ≤ (pos' v).2 := by
    intro u v h2 h1
    have hold := T.col_le u v h2 h1
    by_cases hu : u = u₀ <;> by_cases hv : v = u₀
    · subst hu; subst hv; omega
    · subst hu
      rw [show pos' u = (i + 1, j + 1) from Function.update_self _ _ _,
        show pos' v = T.pos v from Function.update_of_ne hv _ _]
      rw [hu₀] at hold
      have hdv := T.diag v
      have hdu := T.diag u
      rw [hu₀] at hdu
      by_contra hlt
      have hsnd : (T.pos v).2 = j := by omega
      have hfst : (T.pos v).1 = i + 1 := by omega
      have hv_eq : T.pos v = (i + 1, j) := Prod.ext hfst hsnd
      exact hdown (T.image_eq ▸ Finset.mem_image.mpr ⟨v, Finset.mem_univ _, hv_eq⟩)
    · subst hv
      rw [show pos' v = (i + 1, j + 1) from Function.update_self _ _ _,
        show pos' u = T.pos u from Function.update_of_ne hu _ _]
      rw [hu₀] at hold
      omega
    · rw [show pos' u = T.pos u from Function.update_of_ne hu _ _,
        show pos' v = T.pos v from Function.update_of_ne hv _ _]
      exact hold
  exact ⟨⟨pos', hinj', himg', hdiag', hrow', hcol'⟩, u₀, i, j,
    fun u hu ↦ Function.update_of_ne hu _ _, hu₀, Function.update_self _ _ _,
    hij, hdown, hright, hdest, hmem_outer, hD'⟩

/-- Given an excited path from `inner` to `D` inside `outer` and a corner `c ∈ outer.corners` with
`c ∈ D`, there exists a corner `c' ∈ inner.corners` on the same diagonal as `c` such that
`D.erase c` is an excited diagram of `(outer.erase c) / (inner.erase c')`. -/
private lemma exists_inner_corner_and_erase_isExcited {inner outer : YoungDiagram}
    (hle : inner ≤ outer) {c : ℕ × ℕ} (hc : IsCorner outer c) {D : Finset (ℕ × ℕ)}
    (hD : IsExcitedDiagram inner outer D) (hcD : c ∈ D) :
    ∃ c' : ℕ × ℕ, IsCorner inner c' ∧ c'.2 + c.1 = c.2 + c'.1 ∧
      IsExcitedDiagram (inner.erase c') (outer.erase c) (D.erase c) := by
  have hmain : ∀ {E : Finset (ℕ × ℕ)},
      Relation.ReflTransGen (ExcitedStep outer) inner.cells E →
      ∃ T : ExcitedTrace inner outer E,
        ∀ (u : ↥inner.cells), IsCorner inner u.val →
          Relation.ReflTransGen (ExcitedStep outer)
            (inner.erase u.val).cells (E.erase (T.pos u)) := by
    intro E hE
    induction hE with
    | refl =>
      refine ⟨excitedTraceRefl inner outer, fun u hu_cor ↦ ?_⟩
      rw [hu_cor.cells_erase]
      exact Relation.ReflTransGen.refl
    | @tail E₁ E₂ hpath hstep ih =>
      obtain ⟨T₁, hT₁⟩ := ih
      obtain ⟨T₂, u₀, i, j, hsame, hu₀_old, hu₀_new, hij, hdown, hright, hdest, hmem_outer, hE₂⟩ :=
        excitedTrace_step T₁ hstep
      refine ⟨T₂, fun u hu_cor ↦ ?_⟩
      have hprev := hT₁ u hu_cor
      by_cases hu : u = u₀
      · subst hu
        have hEq : E₂.erase (T₂.pos u) = E₁.erase (T₁.pos u) := by
          rw [hu₀_new, hu₀_old, hE₂, Finset.erase_insert]
          exact fun h ↦ hdest (Finset.mem_of_mem_erase h)
        rwa [hEq]
      · have hpos_eq : T₂.pos u = T₁.pos u := hsame u hu
        rw [hpos_eq]
        have hu_ne_ij : T₁.pos u ≠ (i, j) := fun hEq ↦ hu (T₁.inj (hEq.trans hu₀_old.symm))
        have hu_ne_dest : T₁.pos u ≠ (i + 1, j + 1) := by
          intro hEq
          have hmem : T₁.pos u ∈ Finset.univ.image T₁.pos :=
            Finset.mem_image_of_mem _ (Finset.mem_univ _)
          rw [T₁.image_eq, hEq] at hmem
          exact hdest hmem
        refine hprev.tail ⟨i, j, Finset.mem_erase.mpr ⟨hu_ne_ij.symm, hij⟩,
          fun h ↦ hdown (Finset.mem_of_mem_erase h),
          fun h ↦ hright (Finset.mem_of_mem_erase h),
          fun h ↦ hdest (Finset.mem_of_mem_erase h),
          hmem_outer, ?_⟩
        rw [hE₂, Finset.erase_insert_of_ne hu_ne_dest.symm, Finset.erase_right_comm]
  obtain ⟨T, hT⟩ := hmain hD
  have hc_img : c ∈ Finset.univ.image T.pos := T.image_eq.symm ▸ hcD
  obtain ⟨u, -, hu⟩ := Finset.mem_image.mp hc_img
  have hdiag : u.val.2 + c.1 = c.2 + u.val.1 := by
    have := T.diag u; rw [hu] at this; omega
  have hu_cor : IsCorner inner u.val := by
    rw [isCorner_def]
    refine ⟨u.property, fun hright ↦ ?_, fun hbelow ↦ ?_⟩
    · let v : ↥inner.cells := ⟨(u.val.1, u.val.2 + 1), hright⟩
      have hrow : (T.pos u).1 ≤ (T.pos v).1 := T.row_le u v rfl rfl
      rw [hu] at hrow
      have hdv : (T.pos v).2 + u.val.1 = (u.val.2 + 1) + (T.pos v).1 := T.diag v
      have hv_inD : T.pos v ∈ D := by
        have hv_img : T.pos v ∈ Finset.univ.image T.pos :=
          Finset.mem_image_of_mem _ (Finset.mem_univ v)
        rwa [T.image_eq] at hv_img
      have hv_mem : T.pos v ∈ outer := subset_of_isExcitedDiagram hle hD hv_inD
      have hle_right : (c.1, c.2 + 1) ≤ T.pos v := ⟨hrow, by omega⟩
      exact hc.right_notMem (outer.isLowerSet hle_right hv_mem)
    · let v : ↥inner.cells := ⟨(u.val.1 + 1, u.val.2), hbelow⟩
      have hcol : (T.pos u).2 ≤ (T.pos v).2 := T.col_le u v rfl rfl
      rw [hu] at hcol
      have hdv : (T.pos v).2 + (u.val.1 + 1) = u.val.2 + (T.pos v).1 := T.diag v
      have hv_inD : T.pos v ∈ D := by
        have hv_img : T.pos v ∈ Finset.univ.image T.pos :=
          Finset.mem_image_of_mem _ (Finset.mem_univ v)
        rwa [T.image_eq] at hv_img
      have hv_mem : T.pos v ∈ outer := subset_of_isExcitedDiagram hle hD hv_inD
      have hle_below : (c.1 + 1, c.2) ≤ T.pos v := ⟨by omega, hcol⟩
      exact hc.below_notMem (outer.isLowerSet hle_below hv_mem)
  have hpath_outer : IsExcitedDiagram (inner.erase u.val) outer (D.erase c) := by
    rw [← hu]
    exact hT u hu_cor
  have hle_erase : inner.erase u.val ≤ outer := (inner.erase_le u.val).trans hle
  have hc_not_in : c ∉ inner.erase u.val := by
    intro hmem
    have hstep_c : ∀ {E : Finset (ℕ × ℕ)},
        Relation.ReflTransGen (ExcitedStep outer) (inner.erase u.val).cells E →
        c ∈ E := by
      intro E hE
      induction hE with
      | refl => exact hmem
      | tail _ hs ihE => exact hs.mem_of_isCorner hc ihE
    exact Finset.notMem_erase c D (hstep_c hpath_outer)
  have hmem_filt : D.erase c ∈ (excitedDiagrams (inner.erase u.val) outer).filter (fun E ↦ c ∉ E) :=
    Finset.mem_filter.mpr ⟨(mem_excitedDiagrams_iff hle_erase).mpr hpath_outer,
      Finset.notMem_erase c D⟩
  rw [filter_notMem_excitedDiagrams hle_erase hc hc_not_in,
    mem_excitedDiagrams_iff (fun d hd ↦
      hc.mem_erase_iff.mpr ⟨hle_erase hd, fun hEq ↦ hc_not_in (hEq ▸ hd)⟩)] at hmem_filt
  exact ⟨u.val, hu_cor, hdiag, hmem_filt⟩

/-- Two corners of a Young diagram on the same diagonal must coincide. -/
private lemma isCorner_eq_of_diag_eq {μ : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (h₁ : IsCorner μ c₁) (h₂ : IsCorner μ c₂) (hdiag : c₁.2 + c₂.1 = c₂.2 + c₁.1) :
    c₁ = c₂ := by
  rcases lt_trichotomy c₁.1 c₂.1 with hlt | heq | hgt
  · exact (h₁.eq_of_le h₂.mem ⟨hlt.le, by omega⟩).symm
  · exact h₁.eq_of_fst_eq h₂ heq
  · exact h₂.eq_of_le h₁.mem ⟨hgt.le, by omega⟩

/-- Part 2a of the corner decomposition: if `inner` has a corner `c'` on the same diagonal as
`c ∈ outer.corners \ inner.cells`, then the excited diagrams of `outer / inner` containing `c` are
precisely `insert c` applied to the excited diagrams of `(outer.erase c) / (inner.erase c')`. -/
theorem filter_mem_excitedDiagrams_of_isCorner {inner outer : YoungDiagram} (hle : inner ≤ outer)
    {c c' : ℕ × ℕ} (hc : IsCorner outer c) (hc_not : c ∉ inner)
    (hc' : IsCorner inner c') (hdiag : c'.2 + c.1 = c.2 + c'.1) :
    (excitedDiagrams inner outer).filter (fun D ↦ c ∈ D) =
      (excitedDiagrams (inner.erase c') (outer.erase c)).image (insert c) := by
  have hle' : inner.erase c' ≤ outer.erase c := fun d hd ↦
    hc.mem_erase_iff.mpr ⟨hle (mem_of_mem_erase hd), fun hEq ↦ hc_not (hEq ▸ mem_of_mem_erase hd)⟩
  ext D
  simp only [Finset.mem_filter, Finset.mem_image, mem_excitedDiagrams_iff hle,
    mem_excitedDiagrams_iff hle']
  constructor
  · rintro ⟨hD, hcD⟩
    obtain ⟨c'', hc'', hdiag'', hpath⟩ := exists_inner_corner_and_erase_isExcited hle hc hD hcD
    have heq_c : c'' = c' := isCorner_eq_of_diag_eq hc'' hc' (by omega)
    subst heq_c
    exact ⟨D.erase c, hpath, Finset.insert_erase hcD⟩
  · rintro ⟨D', hD', rfl⟩
    refine ⟨?_, Finset.mem_insert_self _ _⟩
    have hc'_le_c : c'.1 ≤ c.1 ∧ c'.2 ≤ c.2 := by
      by_contra hcon
      have hgt : c.1 < c'.1 ∧ c.2 < c'.2 := by omega
      exact hc_not (inner.up_left_mem hgt.1.le hgt.2.le hc'.mem)
    let k : ℕ := c.1 - c'.1
    have hck : (c'.1 + k, c'.2 + k) = c := Prod.ext (by omega) (by omega)
    have hB : ∀ x ∈ (inner.erase c').cells, ¬ (c'.1 ≤ x.1 ∧ c'.2 ≤ x.2) := by
      intro x hx hle_x
      have hx' := hc'.mem_erase_iff.mp hx
      exact hx'.2 (hc'.eq_of_le hx'.1 hle_x)
    have hslide : Relation.ReflTransGen (ExcitedStep outer)
        (insert c' (inner.erase c').cells) (insert c (inner.erase c').cells) := by
      rw [← hck]
      exact reflTransGen_slide_diag hB k (hck.symm ▸ hc.mem)
    have hinit : insert c' (inner.erase c').cells = inner.cells := by
      rw [hc'.cells_erase, Finset.insert_erase hc'.mem]
    rw [hinit] at hslide
    have hlift : ∀ {E : Finset (ℕ × ℕ)},
        Relation.ReflTransGen (ExcitedStep (outer.erase c)) (inner.erase c').cells E →
        Relation.ReflTransGen (ExcitedStep outer)
          (insert c (inner.erase c').cells) (insert c E) := by
      intro E hE
      induction hE with
      | refl => exact Relation.ReflTransGen.refl
      | @tail E₁ E₂ hpath hstep ih =>
        exact ih.tail (hstep.insert_corner hc (subset_of_isExcitedDiagram hle' hpath))
    exact hslide.trans (hlift hD')

/-- Part 2b of the corner decomposition: if `inner` has no corner on the diagonal of
`c ∈ outer.corners \ inner.cells`, then no excited diagram of `outer / inner` contains `c`. -/
theorem filter_mem_excitedDiagrams_eq_empty {inner outer : YoungDiagram} (hle : inner ≤ outer)
    {c : ℕ × ℕ} (hc : IsCorner outer c)
    (hno : ∀ c' ∈ inner.corners, c'.2 + c.1 ≠ c.2 + c'.1) :
    (excitedDiagrams inner outer).filter (fun D ↦ c ∈ D) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro D hD hcD
  obtain ⟨c', hc', hdiag, -⟩ :=
    exists_inner_corner_and_erase_isExcited hle hc ((mem_excitedDiagrams_iff hle).mp hD) hcD
  exact hno c' (mem_corners.mpr hc') hdiag

end ExcitedDiagrams

end PaperLib.YoungDiagram
