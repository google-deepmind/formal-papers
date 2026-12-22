/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Young.SuperPlactic.Tableau
public import TauCeti.Combinatorics.Young.SkewTableau

/-!
# Skew Super Young Tableaux and Skew Concatenation

This module formalizes diagram-indexed skew super-semistandard Young tableaux
`SuperPlactic.SuperSkewTableau ε inner outer` over an arbitrary signed totally ordered alphabet
$(\alpha, \varepsilon)$:

1. **Core API**: `FunLike`, `@[ext]`, `DecidableEq`, `Fintype` (via `cellFillingEquiv`), total entry
   lookup `get`, row/column relations (`rowRel`, `colRel`), transpose duality (`transpose`), and the
   canonical equivalence `botEquiv` identifying `SuperSkewTableau ε ⊥ μ` with `SuperTableau ε μ`.
2. **Column reading and content**: bottom-to-top left-to-right column reading word
   (`colWord`, `colReading`), multiset content (`content`), length formula (`length_colReading`),
   and equivalence `equivSkewSemistandardYoungTableau` with TauCeti's
   `SkewSemistandardYoungTableau` when $\varepsilon \equiv 0$.
3. **Skew concatenation `[S₁, S₂]` (`concat`)**: places `S₂` above and to the right of `S₁` so that
   `(S₁.concat S₂).colReading = S₁.colReading ++ S₂.colReading` (`colReading_concat`).

## Main declarations

- `SuperPlactic.SuperSkewTableau`, `SuperPlactic.SuperSkewTableau.get`,
  `SuperPlactic.SuperSkewTableau.cellFillingEquiv`, `SuperPlactic.SuperSkewTableau.botEquiv`,
  `SuperPlactic.SuperSkewTableau.transpose`: skew super tableaux and core equivalences.
- `SuperPlactic.SuperSkewTableau.colWord`, `SuperPlactic.SuperSkewTableau.colReading`,
  `SuperPlactic.SuperSkewTableau.content`,
  `SuperPlactic.SuperSkewTableau.equivSkewSemistandardYoungTableau`: reading word, content, and even
  bridge.
- `SuperPlactic.SuperSkewTableau.concatInner`, `SuperPlactic.SuperSkewTableau.concatOuter`,
  `SuperPlactic.SuperSkewTableau.concat`, `SuperPlactic.SuperSkewTableau.colReading_concat`: skew
  concatenation and reading-word additivity.

## References

* Nohra Hage, *A super Robinson-Schensted-Knuth correspondence with symmetry and the super
  Littlewood-Richardson rule*, arXiv:2206.15451 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SuperPlactic

open TauCeti

section SkewLocalHelpers

private theorem count_filterMap_eq_countP {α β : Type*} [BEq β] [LawfulBEq β]
    (f : α → Option β) (L : List α) (b : β) :
    (L.filterMap f).count b = L.countP (fun a ↦ f a == some b) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases h : f a with
    | none => simp [h, ih]
    | some v =>
      by_cases hv : v = b
      · subst hv; simp [h, ih]
      · simp [h, ih, hv]

private theorem length_filterMap_eq_countP {α β : Type*} (f : α → Option β) (L : List α) :
    (L.filterMap f).length = L.countP (fun a ↦ (f a).isSome) := by
  induction L with
  | nil => simp
  | cons a L ih => cases h : f a <;> simp [h, ih]

private theorem sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private theorem countP_range_eq_card_filter {N : ℕ} (p : ℕ → Bool) :
    (List.range N).countP p = ((Finset.range N).filter (fun i ↦ p i = true)).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil,
      Finset.range_add_one, Finset.filter_insert]
    split_ifs with hp <;> simp [ih, hp, Finset.mem_range]

private theorem card_filter_cells_col (μ : YoungDiagram) (p : ℕ × ℕ → Prop) [DecidablePred p]
    {M : ℕ} (hM : μ.rowLen 0 ≤ M) :
    (μ.cells.filter p).card =
      ∑ j ∈ Finset.range M, ((Finset.range (μ.colLen j)).filter fun i ↦ p (i, j)).card := by
  have hswap : (μ.cells.filter p).card =
      (μ.transpose.cells.filter fun c ↦ p c.swap).card := by
    refine Finset.card_bij (fun c _ ↦ c.swap) (fun c hc ↦ ?_)
      (fun a _ b _ h ↦ Prod.swap_injective h) fun c hc ↦ ?_
    · simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
        Prod.swap_swap] at hc ⊢
      exact hc
    · simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_transpose] at hc
      exact ⟨c.swap, Finset.mem_filter.mpr ⟨hc.1, by simpa using hc.2⟩, by simp⟩
  rw [hswap, YoungDiagram.card_filter_cells μ.transpose (fun c ↦ p c.swap)
    (by simpa [YoungDiagram.colLen_transpose] using hM)]
  simp only [YoungDiagram.rowLen_transpose, Prod.swap]

end SkewLocalHelpers

/-! ### Diagram-indexed skew super tableaux -/

/-- A skew super tableau of shape `outer / inner` over a signed totally ordered alphabet `(α, ε)`:
a filling of `outer \ inner` by `Option α` (`some` on `outer \ inner`, `none` elsewhere) satisfying
`superRowRel ε` along rows and `superColRel ε` down columns. -/
structure SuperSkewTableau {α : Type*} [LinearOrder α] (ε : α → ZMod 2)
    (inner outer : YoungDiagram) where
  /-- `entry i j` holds `some a` on skew cells `(i, j) ∈ outer \ inner` and `none` elsewhere. -/
  entry : ℕ → ℕ → Option α
  /-- Containment `inner ≤ outer`. -/
  le : inner ≤ outer
  /-- Every skew cell carries `some`. -/
  isSome' : ∀ {i j : ℕ}, (i, j) ∉ inner → (i, j) ∈ outer → (entry i j).isSome
  /-- Inner cells carry `none`. -/
  none_inner' : ∀ {i j : ℕ}, (i, j) ∈ inner → entry i j = none
  /-- Cells outside `outer` carry `none`. -/
  none_outer' : ∀ {i j : ℕ}, (i, j) ∉ outer → entry i j = none
  /-- Row entries satisfy `superRowRel ε`. -/
  row_rel' : ∀ {i j₁ j₂ : ℕ} {x y : α}, j₁ < j₂ → (i, j₁) ∉ inner → (i, j₂) ∈ outer →
    entry i j₁ = some x → entry i j₂ = some y → superRowRel ε x y
  /-- Column entries satisfy `superColRel ε`. -/
  col_rel' : ∀ {i₁ i₂ j : ℕ} {x y : α}, i₁ < i₂ → (i₁, j) ∉ inner → (i₂, j) ∈ outer →
    entry i₁ j = some x → entry i₂ j = some y → superColRel ε x y

namespace SuperSkewTableau

variable {α : Type*} [LinearOrder α] {ε : α → ZMod 2} {inner outer : YoungDiagram}

@[macro_inline]
instance instFunLike : FunLike (SuperSkewTableau ε inner outer) ℕ (ℕ → Option α) where
  coe := SuperSkewTableau.entry
  coe_injective T T' h := by
    cases T
    cases T'
    congr

@[ext]
theorem ext {T T' : SuperSkewTableau ε inner outer} (h : ∀ i j, T i j = T' i j) : T = T' :=
  DFunLike.ext T T' fun _ ↦ funext (h _)

theorem isSome (T : SuperSkewTableau ε inner outer) {i j : ℕ}
    (h₁ : (i, j) ∉ inner) (h₂ : (i, j) ∈ outer) : (T i j).isSome :=
  T.isSome' h₁ h₂

@[simp]
theorem none_of_mem_inner (T : SuperSkewTableau ε inner outer) {i j : ℕ} (h : (i, j) ∈ inner) :
    T i j = none :=
  T.none_inner' h

@[simp]
theorem none_of_notMem_outer (T : SuperSkewTableau ε inner outer) {i j : ℕ} (h : (i, j) ∉ outer) :
    T i j = none :=
  T.none_outer' h

theorem none_of_notMem_sdiff (T : SuperSkewTableau ε inner outer) {i j : ℕ}
    (h : (i, j) ∉ outer.cells \ inner.cells) : T i j = none := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, not_and_not_right] at h
  by_cases ho : (i, j) ∈ outer
  · exact T.none_of_mem_inner (h ho)
  · exact T.none_of_notMem_outer ho

@[simp]
theorem isSome_iff (T : SuperSkewTableau ε inner outer) {i j : ℕ} :
    (T i j).isSome ↔ (i, j) ∈ outer.cells \ inner.cells := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
  by_cases ho : (i, j) ∈ outer
  · by_cases hi : (i, j) ∈ inner
    · simp [ho, hi, T.none_of_mem_inner hi]
    · simp [ho, hi, T.isSome hi ho]
  · simp [ho, T.none_of_notMem_outer ho]

/-- Total value in `α` of `T` at a skew cell `(i, j) ∈ outer \ inner`. -/
def get (T : SuperSkewTableau ε inner outer) (i j : ℕ)
    (hin : (i, j) ∉ inner) (hout : (i, j) ∈ outer) : α :=
  (T i j).get (T.isSome hin hout)

@[simp, grind =]
theorem some_get (T : SuperSkewTableau ε inner outer) {i j : ℕ}
    (hin : (i, j) ∉ inner) (hout : (i, j) ∈ outer) :
    some (T.get i j hin hout) = T i j :=
  Option.some_get (T.isSome hin hout)

theorem eq_some_get (T : SuperSkewTableau ε inner outer) {i j : ℕ}
    (hin : (i, j) ∉ inner) (hout : (i, j) ∈ outer) :
    T i j = some (T.get i j hin hout) :=
  (T.some_get hin hout).symm

theorem get_eq_of_eq_some (T : SuperSkewTableau ε inner outer) {i j : ℕ}
    (hin : (i, j) ∉ inner) (hout : (i, j) ∈ outer) {x : α} (hx : T i j = some x) :
    T.get i j hin hout = x :=
  Option.some.inj (by rw [T.some_get hin hout, hx])

theorem rowRel (T : SuperSkewTableau ε inner outer) {i j₁ j₂ : ℕ} (hj : j₁ < j₂)
    (h₁ : (i, j₁) ∉ inner) (h₂ : (i, j₂) ∈ outer) :
    superRowRel ε (T.get i j₁ h₁ (outer.up_left_mem le_rfl hj.le h₂))
      (T.get i j₂ (fun hc ↦ h₁ (inner.up_left_mem le_rfl hj.le hc)) h₂) :=
  T.row_rel' hj h₁ h₂ (T.eq_some_get _ _) (T.eq_some_get _ _)

theorem colRel (T : SuperSkewTableau ε inner outer) {i₁ i₂ j : ℕ} (hi : i₁ < i₂)
    (h₁ : (i₁, j) ∉ inner) (h₂ : (i₂, j) ∈ outer) :
    superColRel ε (T.get i₁ j h₁ (outer.up_left_mem hi.le le_rfl h₂))
      (T.get i₂ j (fun hc ↦ h₁ (inner.up_left_mem hi.le le_rfl hc)) h₂) :=
  T.col_rel' hi h₁ h₂ (T.eq_some_get _ _) (T.eq_some_get _ _)

theorem ext_iff_cells {T T' : SuperSkewTableau ε inner outer} :
    T = T' ↔ ∀ c : ↥(outer.cells \ inner.cells), T c.val.1 c.val.2 = T' c.val.1 c.val.2 := by
  refine ⟨fun h c ↦ by rw [h], fun h ↦ ext fun i j ↦ ?_⟩
  by_cases hc : (i, j) ∈ outer.cells \ inner.cells
  · exact h ⟨(i, j), hc⟩
  · rw [T.none_of_notMem_sdiff hc, T'.none_of_notMem_sdiff hc]

@[instance_reducible]
def instDecidableEq (ε : α → ZMod 2) (inner outer : YoungDiagram) :
    DecidableEq (SuperSkewTableau ε inner outer) := fun T T' ↦
  decidable_of_iff
    (∀ c : ↥(outer.cells \ inner.cells), T c.val.1 c.val.2 = T' c.val.1 c.val.2) ext_iff_cells.symm

attribute [instance] instDecidableEq

/-- Predicate characterizing valid skew cell fillings on `outer.cells \ inner.cells`. -/
def IsSuperSkewCellFilling (ε : α → ZMod 2) (inner outer : YoungDiagram)
    (f : ↥(outer.cells \ inner.cells) → α) : Prop :=
  (∀ c₁ c₂ : ↥(outer.cells \ inner.cells),
    c₁.val.1 = c₂.val.1 → c₁.val.2 < c₂.val.2 → superRowRel ε (f c₁) (f c₂)) ∧
    (∀ c₁ c₂ : ↥(outer.cells \ inner.cells),
      c₁.val.2 = c₂.val.2 → c₁.val.1 < c₂.val.1 → superColRel ε (f c₁) (f c₂))

instance instDecidablePredIsSuperSkewCellFilling (ε : α → ZMod 2) (inner outer : YoungDiagram) :
    DecidablePred (IsSuperSkewCellFilling ε inner outer) := fun f ↦
  inferInstanceAs (Decidable
    ((∀ c₁ c₂ : ↥(outer.cells \ inner.cells),
      c₁.val.1 = c₂.val.1 → c₁.val.2 < c₂.val.2 → superRowRel ε (f c₁) (f c₂)) ∧
      (∀ c₁ c₂ : ↥(outer.cells \ inner.cells),
        c₁.val.2 = c₂.val.2 → c₁.val.1 < c₂.val.1 → superColRel ε (f c₁) (f c₂))))

/-- Equivalence between `SuperSkewTableau ε inner outer` and valid skew cell fillings. -/
def cellFillingEquiv (hle : inner ≤ outer) :
    SuperSkewTableau ε inner outer ≃
      { f : ↥(outer.cells \ inner.cells) → α // IsSuperSkewCellFilling ε inner outer f } where
  toFun T :=
    ⟨fun c ↦ T.get c.val.1 c.val.2 (Finset.mem_sdiff.mp c.property).2
        (Finset.mem_sdiff.mp c.property).1,
      ⟨fun ⟨⟨i₁, j₁⟩, hc₁⟩ ⟨⟨i₂, j₂⟩, hc₂⟩ hrow hcol ↦ by
        dsimp at hrow hcol
        subst hrow
        exact T.rowRel hcol (Finset.mem_sdiff.mp hc₁).2 (Finset.mem_sdiff.mp hc₂).1,
      fun ⟨⟨i₁, j₁⟩, hc₁⟩ ⟨⟨i₂, j₂⟩, hc₂⟩ hcol hrow ↦ by
        dsimp at hrow hcol
        subst hcol
        exact T.colRel hrow (Finset.mem_sdiff.mp hc₁).2 (Finset.mem_sdiff.mp hc₂).1⟩⟩
  invFun f :=
    { entry := fun i j ↦
        if h : (i, j) ∈ outer.cells \ inner.cells then some (f.val ⟨(i, j), h⟩) else none
      le := hle
      isSome' := fun {i j} hin hout ↦ by
        simp [Finset.mem_sdiff.mpr ⟨hout, hin⟩]
      none_inner' := fun h ↦ dite_eq_right (by simp [h])
      none_outer' := fun h ↦ dite_eq_right (by simp [h])
      row_rel' := fun {i j₁ j₂ x y} hj hin₁ hout₂ hx hy ↦ by
        have hout₁ : (i, j₁) ∈ outer := outer.up_left_mem le_rfl hj.le hout₂
        have hin₂ : (i, j₂) ∉ inner := fun hc ↦ hin₁ (inner.up_left_mem le_rfl hj.le hc)
        have h₁ : (i, j₁) ∈ outer.cells \ inner.cells := Finset.mem_sdiff.mpr ⟨hout₁, hin₁⟩
        have h₂ : (i, j₂) ∈ outer.cells \ inner.cells := Finset.mem_sdiff.mpr ⟨hout₂, hin₂⟩
        rw [dite_eq_left h₁] at hx
        rw [dite_eq_left h₂] at hy
        cases hx
        cases hy
        exact f.property.1 ⟨(_, _), h₁⟩ ⟨(_, _), h₂⟩ rfl hj
      col_rel' := fun {i₁ i₂ j x y} hi hin₁ hout₂ hx hy ↦ by
        have hout₁ : (i₁, j) ∈ outer := outer.up_left_mem hi.le le_rfl hout₂
        have hin₂ : (i₂, j) ∉ inner := fun hc ↦ hin₁ (inner.up_left_mem hi.le le_rfl hc)
        have h₁ : (i₁, j) ∈ outer.cells \ inner.cells := Finset.mem_sdiff.mpr ⟨hout₁, hin₁⟩
        have h₂ : (i₂, j) ∈ outer.cells \ inner.cells := Finset.mem_sdiff.mpr ⟨hout₂, hin₂⟩
        rw [dite_eq_left h₁] at hx
        rw [dite_eq_left h₂] at hy
        cases hx
        cases hy
        exact f.property.2 ⟨(_, _), h₁⟩ ⟨(_, _), h₂⟩ rfl hi }
  left_inv T := ext fun i j ↦ by
    change (if h : (i, j) ∈ outer.cells \ inner.cells then
      some (T.get i j (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp h).1) else none) = T i j
    split_ifs with h
    · exact T.eq_some_get _ _ |>.symm
    · exact (T.none_of_notMem_sdiff h).symm
  right_inv f := Subtype.ext <| funext fun c ↦ by
    apply Option.some.inj
    rw [SuperSkewTableau.some_get _ (Finset.mem_sdiff.mp c.property).2
        (Finset.mem_sdiff.mp c.property).1]
    change (if h : (c.val.1, c.val.2) ∈ outer.cells \ inner.cells then
      some (f.val ⟨(c.val.1, c.val.2), h⟩) else none) = some (f.val c)
    rw [dite_eq_left c.property]

noncomputable instance instFintype [Fintype α] (ε : α → ZMod 2) (inner outer : YoungDiagram) :
    Fintype (SuperSkewTableau ε inner outer) := by
  classical
  exact if h : inner ≤ outer then Fintype.ofEquiv _ (cellFillingEquiv (ε := ε) h).symm
  else ⟨∅, fun T ↦ absurd T.le h⟩

theorem isEmpty_of_not_le (h : ¬ inner ≤ outer) :
    IsEmpty (SuperSkewTableau ε inner outer) :=
  ⟨fun T ↦ h T.le⟩

/-- Straight super tableaux `SuperTableau ε μ` are canonically equivalent to
`SuperSkewTableau ε ⊥ μ`. -/
def botEquiv (ε : α → ZMod 2) (μ : YoungDiagram) :
    SuperSkewTableau ε ⊥ μ ≃ SuperTableau ε μ where
  toFun T :=
    { entry := T
      isSome' := fun h ↦ T.isSome (YoungDiagram.notMem_bot _) h
      zeros' := fun h ↦ T.none_of_notMem_outer h
      row_rel' := fun hj h₂ hx hy ↦ T.row_rel' hj (YoungDiagram.notMem_bot _) h₂ hx hy
      col_rel' := fun hi h₂ hx hy ↦ T.col_rel' hi (YoungDiagram.notMem_bot _) h₂ hx hy }
  invFun T :=
    { entry := T
      le := bot_le
      isSome' := fun _ h ↦ T.isSome h
      none_inner' := fun h ↦ absurd h (YoungDiagram.notMem_bot _)
      none_outer' := fun h ↦ T.zeros h
      row_rel' := fun hj _ h₂ hx hy ↦ T.row_rel' hj h₂ hx hy
      col_rel' := fun hi _ h₂ hx hy ↦ T.col_rel' hi h₂ hx hy }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem botEquiv_apply {μ : YoungDiagram} (T : SuperSkewTableau ε ⊥ μ) (i j : ℕ) :
    botEquiv ε μ T i j = T i j :=
  rfl

@[simp]
theorem botEquiv_symm_apply {μ : YoungDiagram} (T : SuperTableau ε μ) (i j : ℕ) :
    (botEquiv ε μ).symm T i j = T i j :=
  rfl

/-- Transpose a skew super tableau over `ε` into
`SuperSkewTableau (flipParity ε) inner.transpose outer.transpose`. -/
def transpose (T : SuperSkewTableau ε inner outer) :
    SuperSkewTableau (flipParity ε) inner.transpose outer.transpose where
  entry i j := T j i
  le := YoungDiagram.transpose_mono T.le
  isSome' h₁ h₂ := T.isSome (fun hc ↦ h₁ (YoungDiagram.mem_transpose.mpr hc))
    (YoungDiagram.mem_transpose.mp h₂)
  none_inner' h := T.none_of_mem_inner (YoungDiagram.mem_transpose.mp h)
  none_outer' h := T.none_of_notMem_outer fun hc ↦ h (YoungDiagram.mem_transpose.mpr hc)
  row_rel' hj h₁ h₂ hx hy := by
    rw [superRowRel_flipParity_iff]
    exact T.col_rel' hj (fun hc ↦ h₁ (YoungDiagram.mem_transpose.mpr hc))
      (YoungDiagram.mem_transpose.mp h₂) hx hy
  col_rel' hi h₁ h₂ hx hy := by
    rw [superColRel_flipParity_iff]
    exact T.row_rel' hi (fun hc ↦ h₁ (YoungDiagram.mem_transpose.mpr hc))
      (YoungDiagram.mem_transpose.mp h₂) hx hy

@[simp]
theorem transpose_apply (T : SuperSkewTableau ε inner outer) (i j : ℕ) :
    T.transpose i j = T j i :=
  rfl

@[simp]
theorem transpose_get (T : SuperSkewTableau ε inner outer) {i j : ℕ}
    (hin : (i, j) ∉ inner.transpose) (hout : (i, j) ∈ outer.transpose) :
    T.transpose.get i j hin hout =
      T.get j i (fun hc ↦ hin (YoungDiagram.mem_transpose.mpr hc))
        (YoungDiagram.mem_transpose.mp hout) :=
  rfl

/-- The `j`-th column reading word of `T : SuperSkewTableau ε inner outer`, bottom to top. -/
def colWord (T : SuperSkewTableau ε inner outer) (j : ℕ) : List α :=
  (List.range (outer.colLen 0)).reverse.filterMap fun i ↦ T i j

/-- Explicit unfolding of `SuperPlactic.SuperSkewTableau.colWord`. -/
theorem colWord_def (T : SuperSkewTableau ε inner outer) (j : ℕ) :
    T.colWord j = (List.range (outer.colLen 0)).reverse.filterMap fun i ↦ T i j :=
  rfl

/-- The column reading word `\R(T)` of a skew super tableau `T`. -/
def colReading (T : SuperSkewTableau ε inner outer) : List α :=
  (List.range (outer.rowLen 0)).flatMap T.colWord

/-- Explicit unfolding of `SuperPlactic.SuperSkewTableau.colReading`. -/
theorem colReading_def (T : SuperSkewTableau ε inner outer) :
    T.colReading = (List.range (outer.rowLen 0)).flatMap T.colWord :=
  rfl

/-- The multiset content of a skew super tableau `T`. -/
def content (T : SuperSkewTableau ε inner outer) : Multiset α :=
  ↑T.colReading

theorem coe_colReading (T : SuperSkewTableau ε inner outer) :
    (T.colReading : Multiset α) = T.content :=
  rfl

@[simp]
theorem count_colReading (T : SuperSkewTableau ε inner outer) (a : α) :
    T.colReading.count a =
      ((outer.cells \ inner.cells).filter fun c ↦ T c.1 c.2 = some a).card := by
  rw [colReading, List.count_flatMap, sum_map_range]
  dsimp only [Function.comp_def]
  have hrow : ∀ j ∈ Finset.range (outer.rowLen 0),
      (T.colWord j).count a =
        ((Finset.range (outer.colLen j)).filter fun i ↦ (i, j) ∉ inner ∧ T i j = some a).card := by
    intro j _
    rw [colWord, count_filterMap_eq_countP, List.countP_reverse, countP_range_eq_card_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨_, hij⟩
      have hmem := T.isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨a, hij⟩)
      rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hmem
      exact ⟨YoungDiagram.mem_iff_lt_colLen.mp hmem.1, hmem.2, hij⟩
    · rintro ⟨hi, _, hij⟩
      have hmem : (i, j) ∈ outer := YoungDiagram.mem_iff_lt_colLen.mpr hi
      exact ⟨(YoungDiagram.mem_iff_lt_colLen.mp hmem).trans_le
        (outer.colLen_anti 0 j (Nat.zero_le _)), hij⟩
  rw [Finset.sum_congr rfl hrow]
  have hsdiff : ((outer.cells \ inner.cells).filter fun c ↦ T c.1 c.2 = some a) =
      outer.cells.filter fun c ↦ c ∉ inner ∧ T c.1 c.2 = some a := by
    ext c
    simp [and_assoc]
  rw [hsdiff, card_filter_cells_col outer _ le_rfl]

@[simp]
theorem count_content (T : SuperSkewTableau ε inner outer) (a : α) :
    T.content.count a =
      ((outer.cells \ inner.cells).filter fun c ↦ T c.1 c.2 = some a).card := by
  rw [content, Multiset.coe_count, count_colReading]

@[simp]
theorem colReading_botEquiv {μ : YoungDiagram} (T : SuperSkewTableau ε ⊥ μ) :
    (botEquiv ε μ T).colReading = T.colReading :=
  rfl

@[simp]
theorem length_colReading (T : SuperSkewTableau ε inner outer) :
    T.colReading.length = outer.card - inner.card := by
  rw [colReading, List.length_flatMap, sum_map_range]
  have hrow : ∀ j ∈ Finset.range (outer.rowLen 0),
      (T.colWord j).length =
        ((Finset.range (outer.colLen j)).filter fun i ↦ (i, j) ∉ inner).card := by
    intro j _
    rw [colWord, length_filterMap_eq_countP, List.countP_reverse, countP_range_eq_card_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, isSome_iff, Finset.mem_sdiff,
      YoungDiagram.mem_cells]
    constructor
    · rintro ⟨_, ho, hi⟩
      exact ⟨YoungDiagram.mem_iff_lt_colLen.mp ho, hi⟩
    · rintro ⟨hi, hin⟩
      have hmem : (i, j) ∈ outer := YoungDiagram.mem_iff_lt_colLen.mpr hi
      exact ⟨(YoungDiagram.mem_iff_lt_colLen.mp hmem).trans_le
        (outer.colLen_anti 0 j (Nat.zero_le _)), hmem, hin⟩
  rw [Finset.sum_congr rfl hrow, ← card_filter_cells_col outer (fun c ↦ c ∉ inner) le_rfl]
  have hsub : outer.cells.filter (fun c ↦ c ∉ inner) = outer.cells \ inner.cells := by
    ext c
    simp [Finset.mem_sdiff]
  rw [hsub, Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr T.le)]

@[simp]
theorem card_content (T : SuperSkewTableau ε inner outer) :
    T.content.card = outer.card - inner.card := by
  rw [content, Multiset.coe_card, length_colReading]

/-- Equivalence between purely even skew super tableaux (`ε ≡ 0`) over `ℕ` and TauCeti's
`SkewSemistandardYoungTableau inner outer`. -/
def equivSkewSemistandardYoungTableau (inner outer : YoungDiagram) :
    SuperSkewTableau (fun _ : ℕ ↦ (0 : ZMod 2)) inner outer ≃
      SkewSemistandardYoungTableau inner outer where
  toFun T :=
    { entry := fun i j ↦ (T i j).getD 0
      le := T.le
      row_weak' := fun hj h₁ h₂ ↦ by
        have hout₁ : (_, _) ∈ outer := outer.up_left_mem le_rfl hj.le h₂
        have hin₂ : (_, _) ∉ inner := fun hc ↦ h₁ (inner.up_left_mem le_rfl hj.le hc)
        have hrel := (superRowRel_iff_le_of_eq_zero (ε := fun _ : ℕ ↦ (0 : ZMod 2)) rfl).mp
          (T.rowRel hj h₁ h₂)
        change (T _ _).getD 0 ≤ (T _ _).getD 0
        rwa [← T.some_get h₁ hout₁, ← T.some_get hin₂ h₂, Option.getD_some, Option.getD_some]
      col_strict' := fun hi h₁ h₂ ↦ by
        have hout₁ : (_, _) ∈ outer := outer.up_left_mem hi.le le_rfl h₂
        have hin₂ : (_, _) ∉ inner := fun hc ↦ h₁ (inner.up_left_mem hi.le le_rfl hc)
        have hrel := (superColRel_iff_lt_of_eq_zero (ε := fun _ : ℕ ↦ (0 : ZMod 2)) rfl).mp
          (T.colRel hi h₁ h₂)
        change (T _ _).getD 0 < (T _ _).getD 0
        rwa [← T.some_get h₁ hout₁, ← T.some_get hin₂ h₂, Option.getD_some, Option.getD_some]
      zeros_inner' := fun h ↦ by simp [T.none_of_mem_inner h]
      zeros' := fun h ↦ by simp [T.none_of_notMem_outer h] }
  invFun S :=
    { entry := fun i j ↦ if (i, j) ∈ outer ∧ (i, j) ∉ inner then some (S i j) else none
      le := S.le
      isSome' := fun h₁ h₂ ↦ by simp [h₁, h₂]
      none_inner' := fun h ↦ ite_eq_right fun h' ↦ h'.2 h
      none_outer' := fun h ↦ ite_eq_right fun h' ↦ h h'.1
      row_rel' := fun hj h₁ h₂ hx hy ↦ by
        have hout₁ : (_, _) ∈ outer := outer.up_left_mem le_rfl hj.le h₂
        have hin₂ : (_, _) ∉ inner := fun hc ↦ h₁ (inner.up_left_mem le_rfl hj.le hc)
        rw [ite_eq_left ⟨hout₁, h₁⟩] at hx
        rw [ite_eq_left ⟨h₂, hin₂⟩] at hy
        cases hx
        cases hy
        exact (superRowRel_iff_le_of_eq_zero (ε := fun _ : ℕ ↦ (0 : ZMod 2)) rfl).mpr
          (S.row_weak' hj h₁ h₂)
      col_rel' := fun hi h₁ h₂ hx hy ↦ by
        have hout₁ : (_, _) ∈ outer := outer.up_left_mem hi.le le_rfl h₂
        have hin₂ : (_, _) ∉ inner := fun hc ↦ h₁ (inner.up_left_mem hi.le le_rfl hc)
        rw [ite_eq_left ⟨hout₁, h₁⟩] at hx
        rw [ite_eq_left ⟨h₂, hin₂⟩] at hy
        cases hx
        cases hy
        exact (superColRel_iff_lt_of_eq_zero (ε := fun _ : ℕ ↦ (0 : ZMod 2)) rfl).mpr
          (S.col_strict' hi h₁ h₂) }
  left_inv T := ext fun i j ↦ by
    change (if (i, j) ∈ outer ∧ (i, j) ∉ inner then some ((T i j).getD 0) else none) = T i j
    by_cases hc : (i, j) ∈ outer ∧ (i, j) ∉ inner
    · rw [ite_eq_left hc, ← T.some_get hc.2 hc.1, Option.getD_some]
    · rw [ite_eq_right hc, T.none_of_notMem_sdiff (by simpa [Finset.mem_sdiff] using hc)]
  right_inv S := SkewSemistandardYoungTableau.ext fun i j ↦ by
    change (if (i, j) ∈ outer ∧ (i, j) ∉ inner then some (S i j) else none).getD 0 = S i j
    by_cases hc : (i, j) ∈ outer ∧ (i, j) ∉ inner
    · rw [ite_eq_left hc, Option.getD_some]
    · rw [ite_eq_right hc, Option.getD_none]
      by_cases ho : (i, j) ∈ outer
      · have hi : (i, j) ∈ inner := Classical.by_contradiction fun hn ↦ hc ⟨ho, hn⟩
        exact (S.zeros_of_mem_inner hi).symm
      · exact (S.zeros ho).symm

/-! ### Concatenation `[S₁, S₂]` of skew super tableaux -/

/-- The outer Young diagram of the skew concatenation `[S₁, S₂]`, placing `S₂` to the upper-right
of `S₁`. -/
def concatOuter (outer₁ outer₂ : YoungDiagram) : YoungDiagram where
  cells := (Finset.range (outer₂.colLen 0 + outer₁.colLen 0)).biUnion fun i ↦
    {i} ×ˢ Finset.range (if i < outer₂.colLen 0 then outer₂.rowLen i + outer₁.rowLen 0
      else outer₁.rowLen (i - outer₂.colLen 0))
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi : i₁ ≤ i₂, hj : j₁ ≤ j₂⟩ hcell
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
      Finset.mem_singleton] at hcell ⊢
    rcases hcell with ⟨i', hi', rfl, hj₂⟩
    refine ⟨i₁, hi.trans_lt hi', rfl, hj.trans_lt (hj₂.trans_le ?_)⟩
    split_ifs with h₂ h₁ h₁
    · exact Nat.add_le_add_right (outer₂.rowLen_anti i₁ i₂ hi) _
    · exact absurd (hi.trans_lt h₂) h₁
    · exact (outer₁.rowLen_anti 0 _ (Nat.zero_le _)).trans (Nat.le_add_left _ _)
    · exact outer₁.rowLen_anti _ _ (Nat.sub_le_sub_right hi _)

@[simp]
theorem mem_concatOuter_iff {outer₁ outer₂ : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ concatOuter outer₁ outer₂ ↔
      j < if i < outer₂.colLen 0 then outer₂.rowLen i + outer₁.rowLen 0
        else outer₁.rowLen (i - outer₂.colLen 0) := by
  change (i, j) ∈ (concatOuter outer₁ outer₂).cells ↔ _
  dsimp only [concatOuter]
  rw [Finset.mem_biUnion]
  simp only [Finset.mem_range, Finset.mem_product, Finset.mem_singleton]
  refine ⟨fun ⟨_, _, rfl, hj⟩ ↦ hj, fun hj ↦ ⟨i, ?_, rfl, hj⟩⟩
  by_contra hi
  have hge : outer₂.colLen 0 + outer₁.colLen 0 ≤ i := not_lt.mp hi
  rw [ite_eq_right (not_lt.mpr ((Nat.le_add_right _ _).trans hge)),
    YoungDiagram.rowLen_eq_zero_iff.mpr (Nat.le_sub_of_add_le' hge)] at hj
  exact Nat.not_lt_zero _ hj

/-- Aligned inner Young diagram for skew concatenation `[S₁, S₂]`, using `outer₂.colLen 0` as the
vertical shift so row boundaries match `concatOuter`. -/
def concatInner (inner₁ outer₁ inner₂ outer₂ : YoungDiagram) (hle₁ : inner₁ ≤ outer₁) :
    YoungDiagram where
  cells := (Finset.range (outer₂.colLen 0 + outer₁.colLen 0)).biUnion fun i ↦
    {i} ×ˢ Finset.range (if i < outer₂.colLen 0 then inner₂.rowLen i + outer₁.rowLen 0
      else inner₁.rowLen (i - outer₂.colLen 0))
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi : i₁ ≤ i₂, hj : j₁ ≤ j₂⟩ hcell
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
      Finset.mem_singleton] at hcell ⊢
    rcases hcell with ⟨i', hi', rfl, hj₂⟩
    refine ⟨i₁, hi.trans_lt hi', rfl, hj.trans_lt (hj₂.trans_le ?_)⟩
    split_ifs with h₂ h₁ h₁
    · exact Nat.add_le_add_right (inner₂.rowLen_anti i₁ i₂ hi) _
    · exact absurd (hi.trans_lt h₂) h₁
    · exact (inner₁.rowLen_anti 0 _ (Nat.zero_le _)).trans
        ((YoungDiagram.rowLen_le_of_le hle₁ 0).trans (Nat.le_add_left _ _))
    · exact inner₁.rowLen_anti _ _ (Nat.sub_le_sub_right hi _)

@[simp]
theorem mem_concatInner_iff {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (hle₁ : inner₁ ≤ outer₁) {i j : ℕ} :
    (i, j) ∈ concatInner inner₁ outer₁ inner₂ outer₂ hle₁ ↔
      j < if i < outer₂.colLen 0 then inner₂.rowLen i + outer₁.rowLen 0
        else inner₁.rowLen (i - outer₂.colLen 0) := by
  change (i, j) ∈ (concatInner inner₁ outer₁ inner₂ outer₂ hle₁).cells ↔ _
  dsimp only [concatInner]
  rw [Finset.mem_biUnion]
  simp only [Finset.mem_range, Finset.mem_product, Finset.mem_singleton]
  refine ⟨fun ⟨_, _, rfl, hj⟩ ↦ hj, fun hj ↦ ⟨i, ?_, rfl, hj⟩⟩
  by_contra hi
  have hge : outer₂.colLen 0 + outer₁.colLen 0 ≤ i := not_lt.mp hi
  rw [ite_eq_right (not_lt.mpr ((Nat.le_add_right _ _).trans hge))] at hj
  have hzero : inner₁.rowLen (i - outer₂.colLen 0) = 0 :=
    Nat.eq_zero_of_le_zero ((YoungDiagram.rowLen_le_of_le hle₁ _).trans
      (YoungDiagram.rowLen_eq_zero_iff.mpr (Nat.le_sub_of_add_le' hge)).le)
  rw [hzero] at hj
  exact Nat.not_lt_zero _ hj

theorem concatInner_le_concatOuter {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (hle₁ : inner₁ ≤ outer₁) (hle₂ : inner₂ ≤ outer₂) :
    concatInner inner₁ outer₁ inner₂ outer₂ hle₁ ≤ concatOuter outer₁ outer₂ := by
  rintro ⟨i, j⟩ h
  rw [mem_concatInner_iff hle₁] at h
  rw [mem_concatOuter_iff]
  split_ifs at h ⊢ with hi
  · exact h.trans_le (Nat.add_le_add_right (YoungDiagram.rowLen_le_of_le hle₂ i) _)
  · exact h.trans_le (YoungDiagram.rowLen_le_of_le hle₁ _)

/-- Skew concatenation `[S₁, S₂]` placing `S₂` to the upper-right of `S₁`, so its column reading
word equals `S₁.colReading ++ S₂.colReading`. -/
def concat {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (S₁ : SuperSkewTableau ε inner₁ outer₁) (S₂ : SuperSkewTableau ε inner₂ outer₂) :
    SuperSkewTableau ε (concatInner inner₁ outer₁ inner₂ outer₂ S₁.le)
      (concatOuter outer₁ outer₂) where
  entry i j :=
    if i < outer₂.colLen 0 then
      if j < outer₁.rowLen 0 then none else S₂ i (j - outer₁.rowLen 0)
    else S₁ (i - outer₂.colLen 0) j
  le := concatInner_le_concatOuter S₁.le S₂.le
  isSome' {i j} hin hout := by
    rw [mem_concatInner_iff S₁.le, not_lt] at hin
    rw [mem_concatOuter_iff] at hout
    by_cases hi : i < outer₂.colLen 0
    · rw [ite_eq_left hi] at hin hout ⊢
      by_cases hj : j < outer₁.rowLen 0
      · exact absurd (hj.trans_le (Nat.le_add_left _ _)) (not_lt.mpr hin)
      · rw [ite_eq_right hj]
        have hj' : outer₁.rowLen 0 ≤ j := not_lt.mp hj
        exact S₂.isSome (by rw [YoungDiagram.mem_iff_lt_rowLen]; omega)
          (by rw [YoungDiagram.mem_iff_lt_rowLen]; omega)
    · rw [ite_eq_right hi] at hin hout ⊢
      exact S₁.isSome (by rw [YoungDiagram.mem_iff_lt_rowLen]; exact not_lt.mpr hin)
        (by rw [YoungDiagram.mem_iff_lt_rowLen]; exact hout)
  none_inner' {i j} hin := by
    rw [mem_concatInner_iff S₁.le] at hin
    by_cases hi : i < outer₂.colLen 0
    · rw [ite_eq_left hi] at hin ⊢
      by_cases hj : j < outer₁.rowLen 0
      · rw [ite_eq_left hj]
      · rw [ite_eq_right hj]
        exact S₂.none_of_mem_inner (by rw [YoungDiagram.mem_iff_lt_rowLen]; omega)
    · rw [ite_eq_right hi] at hin ⊢
      exact S₁.none_of_mem_inner (by rw [YoungDiagram.mem_iff_lt_rowLen]; exact hin)
  none_outer' {i j} hout := by
    rw [mem_concatOuter_iff, not_lt] at hout
    by_cases hi : i < outer₂.colLen 0
    · rw [ite_eq_left hi] at hout ⊢
      by_cases hj : j < outer₁.rowLen 0
      · rw [ite_eq_left hj]
      · rw [ite_eq_right hj]
        exact S₂.none_of_notMem_outer (by rw [YoungDiagram.mem_iff_lt_rowLen]; omega)
    · rw [ite_eq_right hi] at hout ⊢
      exact S₁.none_of_notMem_outer (by rw [YoungDiagram.mem_iff_lt_rowLen]; exact not_lt.mpr hout)
  row_rel' {i j₁ j₂ x y} hj hin₁ hout₂ hx hy := by
    rw [mem_concatInner_iff S₁.le, not_lt] at hin₁
    rw [mem_concatOuter_iff] at hout₂
    by_cases hi : i < outer₂.colLen 0
    · rw [ite_eq_left hi] at hin₁ hout₂ hx hy
      by_cases hj₁ : j₁ < outer₁.rowLen 0
      · rw [ite_eq_left hj₁] at hx
        cases hx
      · by_cases hj₂ : j₂ < outer₁.rowLen 0
        · exact absurd (hj.trans hj₂) hj₁
        · rw [ite_eq_right hj₁] at hx
          rw [ite_eq_right hj₂] at hy
          exact S₂.row_rel' (by omega) (by rw [YoungDiagram.mem_iff_lt_rowLen]; omega)
            (by rw [YoungDiagram.mem_iff_lt_rowLen]; omega) hx hy
    · rw [ite_eq_right hi] at hin₁ hout₂ hx hy
      exact S₁.row_rel' hj (by rw [YoungDiagram.mem_iff_lt_rowLen]; exact not_lt.mpr hin₁)
        (by rw [YoungDiagram.mem_iff_lt_rowLen]; exact hout₂) hx hy
  col_rel' {i₁ i₂ j x y} hi hin₁ hout₂ hx hy := by
    rw [mem_concatInner_iff S₁.le, not_lt] at hin₁
    rw [mem_concatOuter_iff] at hout₂
    by_cases hi₁ : i₁ < outer₂.colLen 0
    · rw [ite_eq_left hi₁] at hin₁ hx
      by_cases hj : j < outer₁.rowLen 0
      · rw [ite_eq_left hj] at hx
        cases hx
      · rw [ite_eq_right hj] at hx
        by_cases hi₂ : i₂ < outer₂.colLen 0
        · rw [ite_eq_left hi₂] at hout₂ hy
          rw [ite_eq_right hj] at hy
          exact S₂.col_rel' hi (by rw [YoungDiagram.mem_iff_lt_rowLen]; omega)
            (by rw [YoungDiagram.mem_iff_lt_rowLen]; omega) hx hy
        · rw [ite_eq_right hi₂] at hout₂ hy
          have hmem : (i₂ - outer₂.colLen 0, j) ∈ outer₁ :=
            YoungDiagram.mem_iff_lt_rowLen.mpr hout₂
          have hjlt : j < outer₁.rowLen 0 :=
            (YoungDiagram.mem_iff_lt_rowLen.mp hmem).trans_le
              (outer₁.rowLen_anti 0 _ (Nat.zero_le _))
          exact absurd hjlt hj
    · have hi₂ : ¬ i₂ < outer₂.colLen 0 := fun hc ↦ hi₁ (hi.trans hc)
      rw [ite_eq_right hi₁] at hin₁ hx
      rw [ite_eq_right hi₂] at hout₂ hy
      exact S₁.col_rel' (by omega)
        (by rw [YoungDiagram.mem_iff_lt_rowLen]; exact not_lt.mpr hin₁)
        (by rw [YoungDiagram.mem_iff_lt_rowLen]; exact hout₂) hx hy

@[simp]
theorem concat_apply {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (S₁ : SuperSkewTableau ε inner₁ outer₁) (S₂ : SuperSkewTableau ε inner₂ outer₂)
    (i j : ℕ) :
    (S₁.concat S₂) i j =
      if i < outer₂.colLen 0 then
        if j < outer₁.rowLen 0 then none else S₂ i (j - outer₁.rowLen 0)
      else S₁ (i - outer₂.colLen 0) j :=
  rfl

@[simp]
theorem colReading_concat {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (S₁ : SuperSkewTableau ε inner₁ outer₁) (S₂ : SuperSkewTableau ε inner₂ outer₂) :
    (S₁.concat S₂).colReading = S₁.colReading ++ S₂.colReading := by
  have hrow0 : (concatOuter outer₁ outer₂).rowLen 0 = outer₁.rowLen 0 + outer₂.rowLen 0 := by
    rw [YoungDiagram.rowLen, Nat.find_eq_iff]
    refine ⟨fun h ↦ ?_, fun j hj ↦ ?_⟩
    · rw [mem_concatOuter_iff] at h
      split_ifs at h with h₀
      · omega
      · simp [YoungDiagram.rowLen_eq_zero_iff.mpr (not_lt.mp h₀)] at h
    · rw [Classical.not_not, mem_concatOuter_iff]
      split_ifs with h₀
      · omega
      · have hzero : outer₂.rowLen 0 = 0 :=
          YoungDiagram.rowLen_eq_zero_iff.mpr (not_lt.mp h₀)
        rw [hzero, Nat.add_zero] at hj
        simpa using hj
  have hcol0 : (concatOuter outer₁ outer₂).colLen 0 = outer₂.colLen 0 + outer₁.colLen 0 := by
    rw [YoungDiagram.colLen, Nat.find_eq_iff]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · change ¬ ((outer₂.colLen 0 + outer₁.colLen 0, 0) ∈ concatOuter outer₁ outer₂)
      rw [mem_concatOuter_iff]
      simp [YoungDiagram.rowLen_eq_zero_iff]
    · rw [Classical.not_not, YoungDiagram.mem_cells, mem_concatOuter_iff]
      split_ifs with h₂
      · have ho2 : 0 < outer₂.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp
          (YoungDiagram.mem_iff_lt_colLen.mpr h₂)
        omega
      · have h1 : i - outer₂.colLen 0 < outer₁.colLen 0 := by omega
        exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h1)
  have hword₁ : ∀ j ∈ List.range (outer₁.rowLen 0), (S₁.concat S₂).colWord j = S₁.colWord j := by
    intro j hj
    have hjlt : j < outer₁.rowLen 0 := List.mem_range.mp hj
    rw [colWord, hcol0, List.range_add, List.reverse_append, List.filterMap_append]
    have hbot : ((List.range (outer₁.colLen 0)).map (outer₂.colLen 0 + ·)).reverse.filterMap
        (fun i ↦ (S₁.concat S₂) i j) = S₁.colWord j := by
      rw [← List.map_reverse, List.filterMap_map]
      exact List.filterMap_congr rfl fun i _ ↦ by rw [Function.comp_apply, concat_apply]; simp
    have htop : (List.range (outer₂.colLen 0)).reverse.filterMap
        (fun i ↦ (S₁.concat S₂) i j) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro i hi
      have hii : i < outer₂.colLen 0 := List.mem_range.mp (List.mem_reverse.mp hi)
      rw [concat_apply, ite_eq_left hii, ite_eq_left hjlt]
    rw [hbot, htop, List.append_nil]
  have hword₂ : ∀ j ∈ List.range (outer₂.rowLen 0),
      (S₁.concat S₂).colWord (outer₁.rowLen 0 + j) = S₂.colWord j := by
    intro j _
    rw [colWord, hcol0, List.range_add, List.reverse_append, List.filterMap_append]
    have hbot : ((List.range (outer₁.colLen 0)).map (outer₂.colLen 0 + ·)).reverse.filterMap
        (fun i ↦ (S₁.concat S₂) i (outer₁.rowLen 0 + j)) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro i hi
      obtain ⟨i', _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hi)
      have hnone : S₁ i' (outer₁.rowLen 0 + j) = none := S₁.none_of_notMem_outer (by
        rw [YoungDiagram.mem_iff_lt_rowLen]
        exact not_lt.mpr ((outer₁.rowLen_anti 0 i' (Nat.zero_le _)).trans (Nat.le_add_right _ _)))
      rw [concat_apply, ite_eq_right (by omega), Nat.add_sub_cancel_left]
      exact hnone
    have htop : (List.range (outer₂.colLen 0)).reverse.filterMap
        (fun i ↦ (S₁.concat S₂) i (outer₁.rowLen 0 + j)) = S₂.colWord j := by
      rw [SuperSkewTableau.colWord]
      refine List.filterMap_congr rfl fun i hi ↦ ?_
      have hii : i < outer₂.colLen 0 := List.mem_range.mp (List.mem_reverse.mp hi)
      rw [concat_apply, ite_eq_left hii, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    rw [hbot, htop, List.nil_append]
  rw [colReading, hrow0, List.range_add, List.flatMap_append, List.flatMap_map]
  have hpart₁ : (List.range (outer₁.rowLen 0)).flatMap (S₁.concat S₂).colWord = S₁.colReading := by
    rw [colReading]
    exact List.flatMap_congr hword₁
  have hpart₂ : (List.range (outer₂.rowLen 0)).flatMap
      (fun j ↦ (S₁.concat S₂).colWord (outer₁.rowLen 0 + j)) = S₂.colReading := by
    rw [colReading]
    exact List.flatMap_congr fun j hj ↦ hword₂ j hj
  rw [hpart₁]
  exact congrArg (S₁.colReading ++ ·) hpart₂

@[simp]
theorem content_concat {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (S₁ : SuperSkewTableau ε inner₁ outer₁) (S₂ : SuperSkewTableau ε inner₂ outer₂) :
    (S₁.concat S₂).content = S₁.content + S₂.content := by
  simp only [content, colReading_concat, Multiset.coe_add]

end SuperSkewTableau

end SuperPlactic
