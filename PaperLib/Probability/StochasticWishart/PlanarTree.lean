module

public import PaperLib.Probability.StochasticWishart.NarayanaWeight
public import PaperLib.Probability.StochasticWishart.WalkAction

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Planar Bipartite Rooted Trees and Cycle Excursion Forests

Combinatorial infrastructure for planar bipartite rooted tree walks and cycle-attached excursion
forests:

1. `PlanarTree R C b k` (`b = true` row-rooted, `b = false` column-rooted) with `k` edges (`2k`
   steps), together with exact `Fintype` enumeration via `rowRootedTreeCount` and
   `colRootedTreeCount`.
2. Shape-and-label decomposition (`newRows`, `newCols`, `shape`, `fill`) and DFS walk visit lists
   (`rowsFromRow`, `rowsFromCol`, `colsFromRow`, `colsFromCol`, `treeEdgesRow`, `treeEdgesCol`)
   with exact edge-multiset `List.Perm` identities and excursion parsing (`parseRow`, `parseCol`).
3. `CycleTreeForest R C r m`, connecting exact cardinality to `narayanaWalkWeight`, and proving the
   exact falling-factorial formula `card_filter_isDistinctOn_cycleTreeForest` for forests with
   pairwise distinct new vertex labels drawn from given pools.

## Main declarations

* `ProbabilityTheory.PlanarTree`, `ProbabilityTheory.PlanarTree.card_planarTree_true`,
  `ProbabilityTheory.PlanarTree.card_planarTree_false`.
* `ProbabilityTheory.PlanarTree.rowsFromRow`, `rowsFromCol`, `colsFromRow`, `colsFromCol`,
  `treeEdgesRow`, `treeEdgesCol`, `parseRow`, `parseCol`, `parseRow_rowsFrom_colsFrom`,
  `parseCol_rowsFrom_colsFrom`.
* `ProbabilityTheory.CycleTreeForest`, `ProbabilityTheory.CycleTreeForest.IsDistinctOn`,
  `ProbabilityTheory.CycleTreeForest.card_cycleTreeForest_eq_narayanaWalkWeight`,
  `ProbabilityTheory.CycleTreeForest.card_filter_isDistinctOn_cycleTreeForest`.

## References

* Jeffrey Kuan, Zhengye Zhou, *Three-dimensional Gaussian fluctuations of spectra of overlapping
  stochastic Wishart matrices*, arXiv:2112.13728 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open Finset SimpleGraph

/-- Planar bipartite rooted tree walk of `k` edges (`2 * k` steps), rooted on side `b`
(`true` = row-rooted, `false` = column-rooted) with labels in `(R, C)`. -/
inductive PlanarTree (R C : Type*) : Bool → ℕ → Type _
  | nil (b : Bool) : PlanarTree R C b 0
  | consRow {k : ℕ} (j : Fin (k + 1)) (child : C)
      (sub : PlanarTree R C false j.val) (rest : PlanarTree R C true (k - j.val)) :
      PlanarTree R C true (k + 1)
  | consCol {k : ℕ} (j : Fin (k + 1)) (child : R)
      (sub : PlanarTree R C true j.val) (rest : PlanarTree R C false (k - j.val)) :
      PlanarTree R C false (k + 1)

namespace PlanarTree

variable {R C : Type*}

/-- Equivalence characterizing `PlanarTree R C b 0` as `Unit`. -/
def zeroEquiv (R C : Type*) (b : Bool) : PlanarTree R C b 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .nil b
  left_inv t := by cases t; rfl
  right_inv u := by cases u; rfl

/-- First-return decomposition equivalence for row-rooted trees `PlanarTree R C true (k + 1)`. -/
def succRowEquiv (R C : Type*) (k : ℕ) :
    PlanarTree R C true (k + 1) ≃
      Σ j : Fin (k + 1), C × PlanarTree R C false j.val × PlanarTree R C true (k - j.val) where
  toFun | .consRow j child sub rest => ⟨j, child, sub, rest⟩
  invFun x := .consRow x.1 x.2.1 x.2.2.1 x.2.2.2
  left_inv t := by cases t; rfl
  right_inv _ := rfl

/-- First-return decomposition equivalence for column-rooted trees `PlanarTree R C false (k + 1)`.
-/
def succColEquiv (R C : Type*) (k : ℕ) :
    PlanarTree R C false (k + 1) ≃
      Σ j : Fin (k + 1), R × PlanarTree R C true j.val × PlanarTree R C false (k - j.val) where
  toFun | .consCol j child sub rest => ⟨j, child, sub, rest⟩
  invFun x := .consCol x.1 x.2.1 x.2.2.1 x.2.2.2
  left_inv t := by cases t; rfl
  right_inv _ := rfl

/-- Bounded recursive `Fintype` instance constructor for `PlanarTree R C b m` (`m ≤ bound`). -/
@[instance_reducible]
def fintypeLe (R C : Type*) [Fintype R] [Fintype C] :
    (bound : ℕ) → ∀ m ≤ bound, ∀ b : Bool, Fintype (PlanarTree R C b m)
  | 0, m, hm, b =>
    match m, hm with | 0, _ => Fintype.ofEquiv Unit (zeroEquiv R C b).symm
  | bound + 1, m, hm, b =>
    match b, m with
    | b, 0 => Fintype.ofEquiv Unit (zeroEquiv R C b).symm
    | true, n + 1 =>
      let _i1 : ∀ j : Fin (n + 1), Fintype (PlanarTree R C false j.val) :=
        fun j ↦ fintypeLe R C bound j.val (by omega) false
      let _i2 : ∀ j : Fin (n + 1), Fintype (PlanarTree R C true (n - j.val)) :=
        fun j ↦ fintypeLe R C bound (n - j.val) (by omega) true
      Fintype.ofEquiv _ (succRowEquiv R C n).symm
    | false, n + 1 =>
      let _i1 : ∀ j : Fin (n + 1), Fintype (PlanarTree R C true j.val) :=
        fun j ↦ fintypeLe R C bound j.val (by omega) true
      let _i2 : ∀ j : Fin (n + 1), Fintype (PlanarTree R C false (n - j.val)) :=
        fun j ↦ fintypeLe R C bound (n - j.val) (by omega) false
      Fintype.ofEquiv _ (succColEquiv R C n).symm

instance instFintypePlanarTree [Fintype R] [Fintype C] (b : Bool) (k : ℕ) :
    Fintype (PlanarTree R C b k) :=
  fintypeLe R C k k le_rfl b

private lemma card_planarTree_aux [Fintype R] [Fintype C] (k : ℕ) :
    Fintype.card (PlanarTree R C true k) =
        rowRootedTreeCount (Fintype.card R) (Fintype.card C) k ∧
      Fintype.card (PlanarTree R C false k) =
        colRootedTreeCount (Fintype.card R) (Fintype.card C) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      simp only [rowRootedTreeCount_zero, colRootedTreeCount_zero]
      exact ⟨Fintype.card_congr (zeroEquiv R C true), Fintype.card_congr (zeroEquiv R C false)⟩
    | succ m =>
      constructor
      · rw [Fintype.card_congr (succRowEquiv R C m), Fintype.card_sigma, rowRootedTreeCount]
        simp_rw [Fintype.card_prod, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := j.isLt; rw [(ih j.val (by omega)).2, (ih (m - j.val) (by omega)).1]
      · rw [Fintype.card_congr (succColEquiv R C m), Fintype.card_sigma, colRootedTreeCount]
        simp_rw [Fintype.card_prod, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := j.isLt; rw [(ih j.val (by omega)).1, (ih (m - j.val) (by omega)).2]

/-- `Fintype.card (PlanarTree R C true k) = rowRootedTreeCount |R| |C| k`. -/
theorem card_planarTree_true [Fintype R] [Fintype C] (k : ℕ) :
    Fintype.card (PlanarTree R C true k) =
      rowRootedTreeCount (Fintype.card R) (Fintype.card C) k :=
  (card_planarTree_aux k).1

/-- `Fintype.card (PlanarTree R C false k) = colRootedTreeCount |R| |C| k`. -/
theorem card_planarTree_false [Fintype R] [Fintype C] (k : ℕ) :
    Fintype.card (PlanarTree R C false k) =
      colRootedTreeCount (Fintype.card R) (Fintype.card C) k :=
  (card_planarTree_aux k).2

/-- List of non-root row labels occurring in `t : PlanarTree R C b k` in DFS pre-order. -/
def newRows : {b : Bool} → {k : ℕ} → PlanarTree R C b k → List R
  | _, _, .nil _ => []
  | _, _, .consRow _ _ sub rest => sub.newRows ++ rest.newRows
  | _, _, .consCol _ child sub rest => child :: (sub.newRows ++ rest.newRows)

/-- List of non-root column labels occurring in `t : PlanarTree R C b k` in DFS pre-order. -/
def newCols : {b : Bool} → {k : ℕ} → PlanarTree R C b k → List C
  | _, _, .nil _ => []
  | _, _, .consRow _ child sub rest => child :: (sub.newCols ++ rest.newCols)
  | _, _, .consCol _ _ sub rest => sub.newCols ++ rest.newCols

@[simp] lemma newRows_nil (b : Bool) : (nil b : PlanarTree R C b 0).newRows = [] := rfl

@[simp] lemma newCols_nil (b : Bool) : (nil b : PlanarTree R C b 0).newCols = [] := rfl

@[simp] lemma newRows_consRow {k : ℕ} (j : Fin (k + 1)) (child : C)
    (sub : PlanarTree R C false j.val) (rest : PlanarTree R C true (k - j.val)) :
    (consRow j child sub rest).newRows = sub.newRows ++ rest.newRows := rfl

@[simp] lemma newRows_consCol {k : ℕ} (j : Fin (k + 1)) (child : R)
    (sub : PlanarTree R C true j.val) (rest : PlanarTree R C false (k - j.val)) :
    (consCol j child sub rest).newRows = child :: (sub.newRows ++ rest.newRows) := rfl

@[simp] lemma newCols_consRow {k : ℕ} (j : Fin (k + 1)) (child : C)
    (sub : PlanarTree R C false j.val) (rest : PlanarTree R C true (k - j.val)) :
    (consRow j child sub rest).newCols = child :: (sub.newCols ++ rest.newCols) := rfl

@[simp] lemma newCols_consCol {k : ℕ} (j : Fin (k + 1)) (child : R)
    (sub : PlanarTree R C true j.val) (rest : PlanarTree R C false (k - j.val)) :
    (consCol j child sub rest).newCols = sub.newCols ++ rest.newCols := rfl

lemma length_newRows_add_length_newCols {b : Bool} {k : ℕ} (t : PlanarTree R C b k) :
    t.newRows.length + t.newCols.length = k := by
  induction t with
  | nil _ => simp
  | consRow j _ _ _ ih_sub ih_rest =>
    simp only [newRows_consRow, newCols_consRow, List.length_cons, List.length_append]
    have hj := j.isLt; omega
  | consCol j _ _ _ ih_sub ih_rest =>
    simp only [newRows_consCol, newCols_consCol, List.length_cons, List.length_append]
    have hj := j.isLt; omega

/-- Erase vertex labels to extract the unlabeled planar tree shape. -/
def shape : {b : Bool} → {k : ℕ} → PlanarTree R C b k → PlanarTree Unit Unit b k
  | _, _, .nil b => .nil b
  | _, _, .consRow j _ sub rest => .consRow j () sub.shape rest.shape
  | _, _, .consCol j _ sub rest => .consCol j () sub.shape rest.shape

@[simp] lemma shape_nil (b : Bool) : (nil b : PlanarTree R C b 0).shape = .nil b := rfl

@[simp] lemma shape_consRow {k : ℕ} (j : Fin (k + 1)) (child : C)
    (sub : PlanarTree R C false j.val) (rest : PlanarTree R C true (k - j.val)) :
    (consRow j child sub rest).shape = .consRow j () sub.shape rest.shape := rfl

@[simp] lemma shape_consCol {k : ℕ} (j : Fin (k + 1)) (child : R)
    (sub : PlanarTree R C true j.val) (rest : PlanarTree R C false (k - j.val)) :
    (consCol j child sub rest).shape = .consCol j () sub.shape rest.shape := rfl

@[simp]
lemma length_newRows_shape {b : Bool} {k : ℕ} (t : PlanarTree R C b k) :
    t.shape.newRows.length = t.newRows.length := by induction t <;> simp [*]

@[simp]
lemma length_newCols_shape {b : Bool} {k : ℕ} (t : PlanarTree R C b k) :
    t.shape.newCols.length = t.newCols.length := by induction t <;> simp [*]

/-- Populate an unlabeled planar tree shape `s` with explicit row and column label lists. -/
def fill : {b : Bool} → {k : ℕ} → (s : PlanarTree Unit Unit b k) →
    (rs : List R) → (cs : List C) → rs.length = s.newRows.length →
    cs.length = s.newCols.length → PlanarTree R C b k
  | _, _, .nil b, _, _, _, _ => .nil b
  | _, _, .consRow j _ sub rest, rs, cs, hrs, hcs =>
    have hne : cs ≠ [] := fun h ↦ by simp [h] at hcs
    have hrs' : rs.length = sub.newRows.length + rest.newRows.length := by simpa using hrs
    have hcs' : cs.tail.length = sub.newCols.length + rest.newCols.length := by
      cases cs with | nil => exact False.elim (hne rfl) | cons _ _ => simpa using hcs
    .consRow j (cs.head hne)
      (fill sub (rs.take sub.newRows.length) (cs.tail.take sub.newCols.length)
        (by simp [hrs']) (by simp [hcs']))
      (fill rest (rs.drop sub.newRows.length) (cs.tail.drop sub.newCols.length)
        (by simp [hrs']) (by rw [List.length_drop, hcs']; omega))
  | _, _, .consCol j _ sub rest, rs, cs, hrs, hcs =>
    have hne : rs ≠ [] := fun h ↦ by simp [h] at hrs
    have hrs' : rs.tail.length = sub.newRows.length + rest.newRows.length := by
      cases rs with | nil => exact False.elim (hne rfl) | cons _ _ => simpa using hrs
    have hcs' : cs.length = sub.newCols.length + rest.newCols.length := by simpa using hcs
    .consCol j (rs.head hne)
      (fill sub (rs.tail.take sub.newRows.length) (cs.take sub.newCols.length)
        (by simp [hrs']) (by simp [hcs']))
      (fill rest (rs.tail.drop sub.newRows.length) (cs.drop sub.newCols.length)
        (by rw [List.length_drop, hrs']; omega) (by simp [hcs']))

lemma fill_congr {b : Bool} {k : ℕ} (s : PlanarTree Unit Unit b k)
    {rs₁ rs₂ : List R} {cs₁ cs₂ : List C} (hrs : rs₁ = rs₂) (hcs : cs₁ = cs₂)
    (h1 : rs₁.length = s.newRows.length) (h2 : cs₁.length = s.newCols.length)
    (h3 : rs₂.length = s.newRows.length) (h4 : cs₂.length = s.newCols.length) :
    fill s rs₁ cs₁ h1 h2 = fill s rs₂ cs₂ h3 h4 := by subst hrs hcs; rfl

@[simp]
lemma shape_fill {b : Bool} {k : ℕ} (s : PlanarTree Unit Unit b k) (rs : List R) (cs : List C)
    (hrs : rs.length = s.newRows.length) (hcs : cs.length = s.newCols.length) :
    (fill s rs cs hrs hcs).shape = s := by
  induction s generalizing rs cs with
  | nil _ => rfl
  | consRow j _ _ _ ih_sub ih_rest =>
    exact congrArg₂ (consRow j ()) (ih_sub _ _ _ _) (ih_rest _ _ _ _)
  | consCol j _ _ _ ih_sub ih_rest =>
    exact congrArg₂ (consCol j ()) (ih_sub _ _ _ _) (ih_rest _ _ _ _)

@[simp]
lemma newRows_fill {b : Bool} {k : ℕ} (s : PlanarTree Unit Unit b k) (rs : List R) (cs : List C)
    (hrs : rs.length = s.newRows.length) (hcs : cs.length = s.newCols.length) :
    (fill s rs cs hrs hcs).newRows = rs := by
  induction s generalizing rs cs with
  | nil _ => dsimp only [fill, newRows]; exact (List.eq_nil_of_length_eq_zero hrs).symm
  | consRow _ _ _ _ ih_sub ih_rest =>
    simp only [fill, newRows_consRow, ih_sub, ih_rest, List.take_append_drop]
  | consCol _ _ _ _ ih_sub ih_rest =>
    rcases rs with _ | ⟨r, rs'⟩
    · exact False.elim (by simp at hrs)
    · simp only [fill, newRows_consCol, List.head_cons, List.tail_cons, ih_sub, ih_rest,
        List.take_append_drop]

@[simp]
lemma newCols_fill {b : Bool} {k : ℕ} (s : PlanarTree Unit Unit b k) (rs : List R) (cs : List C)
    (hrs : rs.length = s.newRows.length) (hcs : cs.length = s.newCols.length) :
    (fill s rs cs hrs hcs).newCols = cs := by
  induction s generalizing rs cs with
  | nil _ => dsimp only [fill, newCols]; exact (List.eq_nil_of_length_eq_zero hcs).symm
  | consRow _ _ _ _ ih_sub ih_rest =>
    rcases cs with _ | ⟨c, cs'⟩
    · exact False.elim (by simp at hcs)
    · simp only [fill, newCols_consRow, List.head_cons, List.tail_cons, ih_sub, ih_rest,
        List.take_append_drop]
  | consCol _ _ _ _ ih_sub ih_rest =>
    simp only [fill, newCols_consCol, ih_sub, ih_rest, List.take_append_drop]

lemma fill_newRows_newCols {b : Bool} {k : ℕ} (t : PlanarTree R C b k) :
    fill t.shape t.newRows t.newCols (t.length_newRows_shape).symm
      (t.length_newCols_shape).symm = t := by
  induction t with
  | nil _ => rfl
  | consRow j child sub rest ih_sub ih_rest =>
    dsimp only [shape, newRows, newCols, fill]
    refine congrArg₂ (consRow j child) ?_ ?_
    · refine (fill_congr sub.shape ?_ ?_ _ _ _ _).trans ih_sub
      · rw [length_newRows_shape, List.take_left]
      · rw [List.tail_cons, length_newCols_shape, List.take_left]
    · refine (fill_congr rest.shape ?_ ?_ _ _ _ _).trans ih_rest
      · rw [length_newRows_shape, List.drop_left]
      · rw [List.tail_cons, length_newCols_shape, List.drop_left]
  | consCol j child sub rest ih_sub ih_rest =>
    dsimp only [shape, newRows, newCols, fill]
    refine congrArg₂ (consCol j child) ?_ ?_
    · refine (fill_congr sub.shape ?_ ?_ _ _ _ _).trans ih_sub
      · rw [List.tail_cons, length_newRows_shape, List.take_left]
      · rw [length_newCols_shape, List.take_left]
    · refine (fill_congr rest.shape ?_ ?_ _ _ _ _).trans ih_rest
      · rw [List.tail_cons, length_newRows_shape, List.drop_left]
      · rw [length_newCols_shape, List.drop_left]

mutual
/-- Sequence of row vertices visited by a row-rooted tree `t` starting from `r₀`. -/
def rowsFromRow (r₀ : R) : {k : ℕ} → PlanarTree R C true k → List R
  | _, .nil _ => []
  | _, .consRow _ child sub rest => rowsFromCol child sub ++ r₀ :: rowsFromRow r₀ rest

/-- Sequence of row vertices visited by a column-rooted tree `t` starting from `c₀`. -/
def rowsFromCol (c₀ : C) : {k : ℕ} → PlanarTree R C false k → List R
  | _, .nil _ => []
  | _, .consCol _ child sub rest => child :: (rowsFromRow child sub ++ rowsFromCol c₀ rest)
end

mutual
/-- Sequence of column vertices visited by a row-rooted tree `t` starting from `r₀`. -/
def colsFromRow (r₀ : R) : {k : ℕ} → PlanarTree R C true k → List C
  | _, .nil _ => []
  | _, .consRow _ child sub rest => child :: (colsFromCol child sub ++ colsFromRow r₀ rest)

/-- Sequence of column vertices visited by a column-rooted tree `t` starting from `c₀`. -/
def colsFromCol (c₀ : C) : {k : ℕ} → PlanarTree R C false k → List C
  | _, .nil _ => []
  | _, .consCol _ child sub rest => colsFromRow child sub ++ c₀ :: colsFromCol c₀ rest
end

mutual
/-- List of `(row, col)` edges in a row-rooted tree `t` rooted at `r₀`. -/
def treeEdgesRow (r₀ : R) : {k : ℕ} → PlanarTree R C true k → List (R × C)
  | _, .nil _ => []
  | _, .consRow _ child sub rest => (r₀, child) :: (treeEdgesCol child sub ++ treeEdgesRow r₀ rest)

/-- List of `(row, col)` edges in a column-rooted tree `t` rooted at `c₀`. -/
def treeEdgesCol (c₀ : C) : {k : ℕ} → PlanarTree R C false k → List (R × C)
  | _, .nil _ => []
  | _, .consCol _ child sub rest => (child, c₀) :: (treeEdgesRow child sub ++ treeEdgesCol c₀ rest)
end

@[simp] lemma rowsFromRow_nil (r₀ : R) :
    rowsFromRow r₀ (.nil true : PlanarTree R C true 0) = [] := by rw [rowsFromRow]

@[simp] lemma rowsFromRow_consRow (r₀ : R) {k : ℕ} (j : Fin (k + 1)) (child : C)
    (sub : PlanarTree R C false j.val) (rest : PlanarTree R C true (k - j.val)) :
    rowsFromRow r₀ (.consRow j child sub rest) =
      rowsFromCol child sub ++ r₀ :: rowsFromRow r₀ rest := by rw [rowsFromRow]

@[simp] lemma rowsFromCol_nil (c₀ : C) :
    rowsFromCol c₀ (.nil false : PlanarTree R C false 0) = [] := by rw [rowsFromCol]

@[simp] lemma rowsFromCol_consCol (c₀ : C) {k : ℕ} (j : Fin (k + 1)) (child : R)
    (sub : PlanarTree R C true j.val) (rest : PlanarTree R C false (k - j.val)) :
    rowsFromCol c₀ (.consCol j child sub rest) =
      child :: (rowsFromRow child sub ++ rowsFromCol c₀ rest) := by rw [rowsFromCol]

@[simp] lemma colsFromRow_nil (r₀ : R) :
    colsFromRow r₀ (.nil true : PlanarTree R C true 0) = [] := by rw [colsFromRow]

@[simp] lemma colsFromRow_consRow (r₀ : R) {k : ℕ} (j : Fin (k + 1)) (child : C)
    (sub : PlanarTree R C false j.val) (rest : PlanarTree R C true (k - j.val)) :
    colsFromRow r₀ (.consRow j child sub rest) =
      child :: (colsFromCol child sub ++ colsFromRow r₀ rest) := by rw [colsFromRow]

@[simp] lemma colsFromCol_nil (c₀ : C) :
    colsFromCol c₀ (.nil false : PlanarTree R C false 0) = [] := by rw [colsFromCol]

@[simp] lemma colsFromCol_consCol (c₀ : C) {k : ℕ} (j : Fin (k + 1)) (child : R)
    (sub : PlanarTree R C true j.val) (rest : PlanarTree R C false (k - j.val)) :
    colsFromCol c₀ (.consCol j child sub rest) =
      colsFromRow child sub ++ c₀ :: colsFromCol c₀ rest := by rw [colsFromCol]

@[simp] lemma treeEdgesRow_nil (r₀ : R) :
    treeEdgesRow r₀ (.nil true : PlanarTree R C true 0) = [] := by rw [treeEdgesRow]

@[simp] lemma treeEdgesRow_consRow (r₀ : R) {k : ℕ} (j : Fin (k + 1)) (child : C)
    (sub : PlanarTree R C false j.val) (rest : PlanarTree R C true (k - j.val)) :
    treeEdgesRow r₀ (.consRow j child sub rest) =
      (r₀, child) :: (treeEdgesCol child sub ++ treeEdgesRow r₀ rest) := by rw [treeEdgesRow]

@[simp] lemma treeEdgesCol_nil (c₀ : C) :
    treeEdgesCol c₀ (.nil false : PlanarTree R C false 0) = [] := by rw [treeEdgesCol]

@[simp] lemma treeEdgesCol_consCol (c₀ : C) {k : ℕ} (j : Fin (k + 1)) (child : R)
    (sub : PlanarTree R C true j.val) (rest : PlanarTree R C false (k - j.val)) :
    treeEdgesCol c₀ (.consCol j child sub rest) =
      (child, c₀) :: (treeEdgesRow child sub ++ treeEdgesCol c₀ rest) := by rw [treeEdgesCol]

private lemma length_visit_aux :
    ∀ k : ℕ,
      (∀ (r₀ : R) (t : PlanarTree R C true k),
        (rowsFromRow r₀ t).length = k ∧ (colsFromRow r₀ t).length = k ∧
          (treeEdgesRow r₀ t).length = k) ∧
      (∀ (c₀ : C) (t : PlanarTree R C false k),
        (rowsFromCol c₀ t).length = k ∧ (colsFromCol c₀ t).length = k ∧
          (treeEdgesCol c₀ t).length = k) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => refine ⟨fun r₀ t ↦ by cases t; simp, fun c₀ t ↦ by cases t; simp⟩
    | succ m =>
      refine ⟨fun r₀ t ↦ ?_, fun c₀ t ↦ ?_⟩
      · cases t with | consRow j child sub rest =>
        have hs := (ih j.val j.isLt).2 child sub; have hr := (ih (m - j.val) (by omega)).1 r₀ rest
        have hj := j.isLt
        simp only [rowsFromRow, colsFromRow, treeEdgesRow, List.length_append, List.length_cons]
        omega
      · cases t with | consCol j child sub rest =>
        have hs := (ih j.val j.isLt).1 child sub; have hr := (ih (m - j.val) (by omega)).2 c₀ rest
        have hj := j.isLt
        simp only [rowsFromCol, colsFromCol, treeEdgesCol, List.length_append, List.length_cons]
        omega

@[simp] lemma length_rowsFromRow (r₀ : R) {k : ℕ} (t : PlanarTree R C true k) :
    (rowsFromRow r₀ t).length = k := (length_visit_aux k).1 r₀ t |>.1

@[simp] lemma length_colsFromRow (r₀ : R) {k : ℕ} (t : PlanarTree R C true k) :
    (colsFromRow r₀ t).length = k := (length_visit_aux k).1 r₀ t |>.2.1

@[simp] lemma length_treeEdgesRow (r₀ : R) {k : ℕ} (t : PlanarTree R C true k) :
    (treeEdgesRow r₀ t).length = k := (length_visit_aux k).1 r₀ t |>.2.2

@[simp] lemma length_rowsFromCol (c₀ : C) {k : ℕ} (t : PlanarTree R C false k) :
    (rowsFromCol c₀ t).length = k := (length_visit_aux k).2 c₀ t |>.1

@[simp] lemma length_colsFromCol (c₀ : C) {k : ℕ} (t : PlanarTree R C false k) :
    (colsFromCol c₀ t).length = k := (length_visit_aux k).2 c₀ t |>.2.1

@[simp] lemma length_treeEdgesCol (c₀ : C) {k : ℕ} (t : PlanarTree R C false k) :
    (treeEdgesCol c₀ t).length = k := (length_visit_aux k).2 c₀ t |>.2.2

private lemma mem_visit_aux :
    ∀ k : ℕ,
      (∀ (r₀ : R) (t : PlanarTree R C true k) (x : R) (y : C),
        (x ∈ rowsFromRow r₀ t ↔ x ∈ t.newRows ∨ (0 < k ∧ x = r₀)) ∧
        (y ∈ colsFromRow r₀ t ↔ y ∈ t.newCols) ∧
        (∀ e ∈ treeEdgesRow r₀ t, e.1 ∈ r₀ :: t.newRows ∧ e.2 ∈ t.newCols)) ∧
      (∀ (c₀ : C) (t : PlanarTree R C false k) (x : R) (y : C),
        (x ∈ rowsFromCol c₀ t ↔ x ∈ t.newRows) ∧
        (y ∈ colsFromCol c₀ t ↔ y ∈ t.newCols ∨ (0 < k ∧ y = c₀)) ∧
        (∀ e ∈ treeEdgesCol c₀ t, e.1 ∈ t.newRows ∧ e.2 ∈ c₀ :: t.newCols)) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      refine ⟨fun r₀ t x y ↦ by cases t; simp, fun c₀ t x y ↦ by cases t; simp⟩
    | succ m =>
      refine ⟨fun r₀ t x y ↦ ?_, fun c₀ t x y ↦ ?_⟩
      · cases t with | consRow j child sub rest =>
        have hs := (ih j.val j.isLt).2 child sub x y
        have hr := (ih (m - j.val) (by omega)).1 r₀ rest x y
        refine ⟨?_, ?_, fun e he ↦ ?_⟩
        · simp only [rowsFromRow, newRows_consRow, List.mem_append, List.mem_cons, hs.1, hr.1]
          exact ⟨by rintro (h | rfl | h | ⟨_, rfl⟩) <;> simp [*],
            by rintro ((h | h) | ⟨_, rfl⟩) <;> simp [*]⟩
        · simp only [colsFromRow, newCols_consRow, List.mem_cons, List.mem_append, hs.2.1,
            hr.2.1]
          exact ⟨by rintro (rfl | (h | ⟨_, rfl⟩) | h) <;> simp [*],
            by rintro (rfl | h | h) <;> simp [*]⟩
        · rw [treeEdgesRow] at he
          rcases List.mem_cons.mp he with rfl | he'
          · simp
          · rcases List.mem_append.mp he' with hes | her
            · have h := ((ih j.val j.isLt).2 child sub e.1 e.2).2.2 e hes
              simp only [newRows_consRow, newCols_consRow, List.mem_cons, List.mem_append]
              rcases List.mem_cons.mp h.2 with rfl | h2
              · exact ⟨Or.inr (Or.inl h.1), Or.inl rfl⟩
              · exact ⟨Or.inr (Or.inl h.1), Or.inr (Or.inl h2)⟩
            · have h := ((ih (m - j.val) (by omega)).1 r₀ rest e.1 e.2).2.2 e her
              simp only [newRows_consRow, newCols_consRow, List.mem_cons, List.mem_append]
              rcases List.mem_cons.mp h.1 with rfl | h1
              · exact ⟨Or.inl rfl, Or.inr (Or.inr h.2)⟩
              · exact ⟨Or.inr (Or.inr h1), Or.inr (Or.inr h.2)⟩
      · cases t with | consCol j child sub rest =>
        have hs := (ih j.val j.isLt).1 child sub x y
        have hr := (ih (m - j.val) (by omega)).2 c₀ rest x y
        refine ⟨?_, ?_, fun e he ↦ ?_⟩
        · simp only [rowsFromCol, newRows_consCol, List.mem_cons, List.mem_append, hs.1, hr.1]
          exact ⟨by rintro (rfl | (h | ⟨_, rfl⟩) | h) <;> simp [*],
            by rintro (rfl | h | h) <;> simp [*]⟩
        · simp only [colsFromCol, newCols_consCol, List.mem_append, List.mem_cons, hs.2.1, hr.2.1]
          exact ⟨by rintro (h | rfl | h | ⟨_, rfl⟩) <;> simp [*],
            by rintro ((h | h) | ⟨_, rfl⟩) <;> simp [*]⟩
        · rw [treeEdgesCol] at he
          rcases List.mem_cons.mp he with rfl | he'
          · simp
          · rcases List.mem_append.mp he' with hes | her
            · have h := ((ih j.val j.isLt).1 child sub e.1 e.2).2.2 e hes
              simp only [newRows_consCol, newCols_consCol, List.mem_cons, List.mem_append]
              rcases List.mem_cons.mp h.1 with rfl | h1
              · exact ⟨Or.inl rfl, Or.inr (Or.inl h.2)⟩
              · exact ⟨Or.inr (Or.inl h1), Or.inr (Or.inl h.2)⟩
            · have h := ((ih (m - j.val) (by omega)).2 c₀ rest e.1 e.2).2.2 e her
              simp only [newRows_consCol, newCols_consCol, List.mem_cons, List.mem_append]
              rcases List.mem_cons.mp h.2 with rfl | h2
              · exact ⟨Or.inr (Or.inr h.1), Or.inl rfl⟩
              · exact ⟨Or.inr (Or.inr h.1), Or.inr (Or.inr h2)⟩

lemma mem_rowsFromRow_iff (r₀ : R) {k : ℕ} (t : PlanarTree R C true k) (x : R) :
    x ∈ rowsFromRow r₀ t ↔ x ∈ t.newRows ∨ (0 < k ∧ x = r₀) := by
  by_cases hC : Nonempty C
  · exact ((mem_visit_aux k).1 r₀ t x (Classical.arbitrary C)).1
  · cases t with | nil => simp | consRow _ child _ _ => exact False.elim (hC ⟨child⟩)

lemma mem_colsFromCol_iff (c₀ : C) {k : ℕ} (t : PlanarTree R C false k) (y : C) :
    y ∈ colsFromCol c₀ t ↔ y ∈ t.newCols ∨ (0 < k ∧ y = c₀) := by
  by_cases hR : Nonempty R
  · exact ((mem_visit_aux k).2 c₀ t (Classical.arbitrary R) y).2.1
  · cases t with | nil => simp | consCol _ child _ _ => exact False.elim (hR ⟨child⟩)

lemma mem_rowsFromCol_iff (c₀ : C) {k : ℕ} (t : PlanarTree R C false k) (x : R) :
    x ∈ rowsFromCol c₀ t ↔ x ∈ t.newRows := ((mem_visit_aux k).2 c₀ t x c₀).1

lemma mem_colsFromRow_iff (r₀ : R) {k : ℕ} (t : PlanarTree R C true k) (y : C) :
    y ∈ colsFromRow r₀ t ↔ y ∈ t.newCols := ((mem_visit_aux k).1 r₀ t r₀ y).2.1

lemma mem_treeEdgesRow_endpoints (r₀ : R) {k : ℕ} (t : PlanarTree R C true k) {e : R × C}
    (he : e ∈ treeEdgesRow r₀ t) : e.1 ∈ r₀ :: t.newRows ∧ e.2 ∈ t.newCols :=
  ((mem_visit_aux k).1 r₀ t e.1 e.2).2.2 e he

lemma mem_treeEdgesCol_endpoints (c₀ : C) {k : ℕ} (t : PlanarTree R C false k) {e : R × C}
    (he : e ∈ treeEdgesCol c₀ t) : e.1 ∈ t.newRows ∧ e.2 ∈ c₀ :: t.newCols :=
  ((mem_visit_aux k).2 c₀ t e.1 e.2).2.2 e he

private lemma nodup_treeEdges_aux :
    ∀ k : ℕ,
      (∀ (r₀ : R) (t : PlanarTree R C true k),
        t.newRows.Nodup → t.newCols.Nodup → r₀ ∉ t.newRows → (treeEdgesRow r₀ t).Nodup) ∧
      (∀ (c₀ : C) (t : PlanarTree R C false k),
        t.newRows.Nodup → t.newCols.Nodup → c₀ ∉ t.newCols → (treeEdgesCol c₀ t).Nodup) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      refine ⟨fun r₀ t _ _ _ ↦ by cases t; simp, fun c₀ t _ _ _ ↦ by cases t; simp⟩
    | succ m =>
      refine ⟨fun r₀ t hR hC hroot ↦ ?_, fun c₀ t hR hC hroot ↦ ?_⟩
      · cases t with | consRow j child sub rest =>
        rw [newRows_consRow, List.nodup_append] at hR
        rw [newCols_consRow, List.nodup_cons, List.nodup_append] at hC
        rw [newRows_consRow, List.mem_append, not_or] at hroot
        have hsub := (ih j.val j.isLt).2 child sub hR.1 hC.2.1
          (fun h ↦ hC.1 (List.mem_append_left _ h))
        have hrest := (ih (m - j.val) (by omega)).1 r₀ rest hR.2.1 hC.2.2.1 hroot.2
        rw [treeEdgesRow, List.nodup_cons, List.nodup_append]
        refine ⟨?_, hsub, hrest, fun e₁ he₁ e₂ he₂ hab ↦ by
          subst hab
          have h2s := (mem_treeEdgesCol_endpoints child sub he₁).2
          have h2r := (mem_treeEdgesRow_endpoints r₀ rest he₂).2
          rcases List.mem_cons.mp h2s with rfl | hs
          · exact hC.1 (List.mem_append_right _ h2r)
          · exact hC.2.2.2 e₁.2 hs e₁.2 h2r rfl⟩
        · intro hmem; rcases List.mem_append.mp hmem with hs | hr
          · exact hroot.1 (mem_treeEdgesCol_endpoints child sub hs).1
          · exact hC.1 (List.mem_append_right _ (mem_treeEdgesRow_endpoints r₀ rest hr).2)
      · cases t with | consCol j child sub rest =>
        rw [newRows_consCol, List.nodup_cons, List.nodup_append] at hR
        rw [newCols_consCol, List.nodup_append] at hC
        rw [newCols_consCol, List.mem_append, not_or] at hroot
        have hsub := (ih j.val j.isLt).1 child sub hR.2.1 hC.1
          (fun h ↦ hR.1 (List.mem_append_left _ h))
        have hrest := (ih (m - j.val) (by omega)).2 c₀ rest hR.2.2.1 hC.2.1 hroot.2
        rw [treeEdgesCol, List.nodup_cons, List.nodup_append]
        refine ⟨?_, hsub, hrest, fun e₁ he₁ e₂ he₂ hab ↦ by
          subst hab
          have h1s := (mem_treeEdgesRow_endpoints child sub he₁).1
          have h1r := (mem_treeEdgesCol_endpoints c₀ rest he₂).1
          rcases List.mem_cons.mp h1s with rfl | hs
          · exact hR.1 (List.mem_append_right _ h1r)
          · exact hR.2.2.2 e₁.1 hs e₁.1 h1r rfl⟩
        · intro hmem; rcases List.mem_append.mp hmem with hs | hr
          · exact hroot.1 (mem_treeEdgesRow_endpoints child sub hs).2
          · exact hR.1 (List.mem_append_right _ (mem_treeEdgesCol_endpoints c₀ rest hr).1)

lemma nodup_treeEdgesRow (r₀ : R) {k : ℕ} (t : PlanarTree R C true k)
    (hR : t.newRows.Nodup) (hC : t.newCols.Nodup) (hr₀ : r₀ ∉ t.newRows) :
    (treeEdgesRow r₀ t).Nodup := (nodup_treeEdges_aux k).1 r₀ t hR hC hr₀

lemma nodup_treeEdgesCol (c₀ : C) {k : ℕ} (t : PlanarTree R C false k)
    (hR : t.newRows.Nodup) (hC : t.newCols.Nodup) (hc₀ : c₀ ∉ t.newCols) :
    (treeEdgesCol c₀ t).Nodup := (nodup_treeEdges_aux k).2 c₀ t hR hC hc₀

lemma getLast_cons_rowsFromRow (r₀ : R) : ∀ {k : ℕ} (t : PlanarTree R C true k),
    (r₀ :: rowsFromRow r₀ t).getLast (List.cons_ne_nil _ _) = r₀
  | _, .nil _ => by simp
  | _, .consRow _ _ _ rest => by
    simp only [rowsFromRow, ← List.cons_append]
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact getLast_cons_rowsFromRow r₀ rest

lemma getLast_cons_colsFromCol (c₀ : C) : ∀ {k : ℕ} (t : PlanarTree R C false k),
    (c₀ :: colsFromCol c₀ t).getLast (List.cons_ne_nil _ _) = c₀
  | _, .nil _ => by simp
  | _, .consCol _ _ _ rest => by
    simp only [colsFromCol, ← List.cons_append]
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact getLast_cons_colsFromCol c₀ rest

private lemma zip_append_singleton_cons {α β : Type*} (a : List α) (x : α) (y : β)
    (b : List β) (hlen : a.length = b.length) :
    (a ++ [x]).zip (y :: b) =
      a.zip (y :: b) ++ [(x, (y :: b).getLast (List.cons_ne_nil _ _))] := by
  induction a generalizing b y with
  | nil => cases b with | nil => rfl | cons _ _ => simp at hlen
  | cons a₀ as ih =>
    cases b with
    | nil => simp at hlen
    | cons b₀ bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append, List.zip_cons_cons, List.getLast_cons (List.cons_ne_nil b₀ bs)]
      exact congrArg ((a₀, y) :: ·) (ih b₀ bs hlen)

private lemma perm_zip_aux :
    ∀ k : ℕ,
      (∀ (r₀ : R) (t : PlanarTree R C true k),
        List.Perm ((rowsFromRow r₀ t).zip (colsFromRow r₀ t)) (treeEdgesRow r₀ t) ∧
          List.Perm ((r₀ :: rowsFromRow r₀ t).zip (colsFromRow r₀ t)) (treeEdgesRow r₀ t)) ∧
      (∀ (c₀ : C) (t : PlanarTree R C false k),
        List.Perm ((rowsFromCol c₀ t).zip (c₀ :: colsFromCol c₀ t)) (treeEdgesCol c₀ t) ∧
          List.Perm ((rowsFromCol c₀ t).zip (colsFromCol c₀ t)) (treeEdgesCol c₀ t)) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => refine ⟨fun r₀ t ↦ by cases t; simp, fun c₀ t ↦ by cases t; simp⟩
    | succ m =>
      refine ⟨fun r₀ t ↦ ?_, fun c₀ t ↦ ?_⟩
      · cases t with | consRow j child sub rest =>
        have hs := (ih j.val j.isLt).2 child sub; have hr := (ih (m - j.val) (by omega)).1 r₀ rest
        refine ⟨?_, ?_⟩
        · rw [rowsFromRow, colsFromRow, treeEdgesRow]
          have hsplit : (rowsFromCol child sub ++ r₀ :: rowsFromRow r₀ rest).zip
              (child :: (colsFromCol child sub ++ colsFromRow r₀ rest)) =
              ((rowsFromCol child sub ++ [r₀]) ++ rowsFromRow r₀ rest).zip
                ((child :: colsFromCol child sub) ++ colsFromRow r₀ rest) := by
            simp [List.append_assoc]
          rw [hsplit, List.zip_append (by simp),
            zip_append_singleton_cons _ _ _ _ (by simp), getLast_cons_colsFromCol]
          exact ((hs.1.append_right [(r₀, child)]).append hr.1).trans (by
            rw [List.append_assoc]
            exact (List.Perm.append_left _ List.perm_append_comm).trans
              (by rw [← List.append_assoc]; exact List.perm_append_comm))
        · rw [rowsFromRow, colsFromRow, treeEdgesRow, List.zip_cons_cons, List.zip_append (by simp)]
          exact List.Perm.cons _ (hs.2.append hr.2)
      · cases t with | consCol j child sub rest =>
        have hs := (ih j.val j.isLt).1 child sub; have hr := (ih (m - j.val) (by omega)).2 c₀ rest
        refine ⟨?_, ?_⟩
        · rw [rowsFromCol, colsFromCol, treeEdgesCol, List.zip_cons_cons, List.zip_append (by simp)]
          exact List.Perm.cons _ (hs.1.append hr.1)
        · rw [rowsFromCol, colsFromCol, treeEdgesCol]
          have hsplit : (child :: (rowsFromRow child sub ++ rowsFromCol c₀ rest)).zip
              (colsFromRow child sub ++ c₀ :: colsFromCol c₀ rest) =
              ((child :: rowsFromRow child sub) ++ rowsFromCol c₀ rest).zip
                ((colsFromRow child sub ++ [c₀]) ++ colsFromCol c₀ rest) := by
            simp [List.append_assoc]
          rw [hsplit, List.zip_append (by simp)]
          have hzipR : (child :: rowsFromRow child sub).zip (colsFromRow child sub ++ [c₀]) =
              (child :: rowsFromRow child sub).zip (colsFromRow child sub) ++
                [((child :: rowsFromRow child sub).getLast (List.cons_ne_nil _ _), c₀)] := by
            have := zip_append_singleton_cons (colsFromRow child sub) c₀ child
              (rowsFromRow child sub) (by simp)
            simpa [List.zip_swap] using congrArg (List.map Prod.swap) this
          rw [hzipR, getLast_cons_rowsFromRow]
          exact ((hs.2.append_right [(child, c₀)]).append hr.2).trans (by
            rw [List.append_assoc]
            exact (List.Perm.append_left _ List.perm_append_comm).trans
              (by rw [← List.append_assoc]; exact List.perm_append_comm))

lemma perm_zip_rowsFromRow_colsFromRow (r₀ : R) {k : ℕ} (t : PlanarTree R C true k) :
    List.Perm ((rowsFromRow r₀ t).zip (colsFromRow r₀ t)) (treeEdgesRow r₀ t) ∧
      List.Perm ((r₀ :: rowsFromRow r₀ t).zip (colsFromRow r₀ t)) (treeEdgesRow r₀ t) :=
  (perm_zip_aux k).1 r₀ t

lemma perm_zip_rowsFromCol_colsFromCol (c₀ : C) {k : ℕ} (t : PlanarTree R C false k) :
    List.Perm ((rowsFromCol c₀ t).zip (c₀ :: colsFromCol c₀ t)) (treeEdgesCol c₀ t) ∧
      List.Perm ((rowsFromCol c₀ t).zip (colsFromCol c₀ t)) (treeEdgesCol c₀ t) :=
  (perm_zip_aux k).2 c₀ t

mutual
/-- Parse a row-rooted planar tree of `k` edges from `(rows, cols)` anchored at `r₀`. -/
def parseRow [DecidableEq R] [DecidableEq C] (k : ℕ) (r₀ : R) (rows : List R) (cols : List C)
    (hr : rows.length = k) (hc : cols.length = k) : PlanarTree R C true k :=
  match k with
  | 0 => .nil true
  | m + 1 =>
    let jNat := min (rows.idxOf r₀) m
    let j : Fin (m + 1) := ⟨jNat, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    let child : C := cols[0]'(by omega)
    .consRow j child
      (parseCol j.val child (rows.take j.val) (cols.tail.take j.val)
        (by simp [hr, j, jNat]) (by simp [hc, j, jNat]))
      (parseRow (m - j.val) r₀ (rows.drop (j.val + 1)) (cols.tail.drop j.val)
        (by simp [hr]) (by simp [hc]))
termination_by k
decreasing_by all_goals have hj := j.isLt; omega

/-- Parse a column-rooted planar tree of `k` edges from `(rows, cols)` anchored at `c₀`. -/
def parseCol [DecidableEq R] [DecidableEq C] (k : ℕ) (c₀ : C) (rows : List R) (cols : List C)
    (hr : rows.length = k) (hc : cols.length = k) : PlanarTree R C false k :=
  match k with
  | 0 => .nil false
  | m + 1 =>
    let jNat := min (cols.idxOf c₀) m
    let j : Fin (m + 1) := ⟨jNat, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    let child : R := rows[0]'(by omega)
    .consCol j child
      (parseRow j.val child (rows.tail.take j.val) (cols.take j.val)
        (by simp [hr, j, jNat]) (by simp [hc, j, jNat]))
      (parseCol (m - j.val) c₀ (rows.tail.drop j.val) (cols.drop (j.val + 1))
        (by simp [hr]) (by simp [hc]))
termination_by k
decreasing_by all_goals have hj := j.isLt; omega
end

@[simp] lemma parseRow_zero [DecidableEq R] [DecidableEq C] (r₀ : R) (rows : List R)
    (cols : List C) (hr : rows.length = 0) (hc : cols.length = 0) :
    parseRow 0 r₀ rows cols hr hc = .nil true := by rw [parseRow]

lemma parseRow_succ [DecidableEq R] [DecidableEq C] (m : ℕ) (r₀ : R) (rows : List R)
    (cols : List C) (hr : rows.length = m + 1) (hc : cols.length = m + 1) :
    parseRow (m + 1) r₀ rows cols hr hc =
      let jNat := min (rows.idxOf r₀) m
      let j : Fin (m + 1) := ⟨jNat, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
      let child : C := cols[0]'(by omega)
      .consRow j child
        (parseCol j.val child (rows.take j.val) (cols.tail.take j.val)
          (by simp [hr, j, jNat]) (by simp [hc, j, jNat]))
        (parseRow (m - j.val) r₀ (rows.drop (j.val + 1)) (cols.tail.drop j.val)
          (by simp [hr]) (by simp [hc])) := by rw [parseRow]

@[simp] lemma parseCol_zero [DecidableEq R] [DecidableEq C] (c₀ : C) (rows : List R)
    (cols : List C) (hr : rows.length = 0) (hc : cols.length = 0) :
    parseCol 0 c₀ rows cols hr hc = .nil false := by rw [parseCol]

lemma parseCol_succ [DecidableEq R] [DecidableEq C] (m : ℕ) (c₀ : C) (rows : List R)
    (cols : List C) (hr : rows.length = m + 1) (hc : cols.length = m + 1) :
    parseCol (m + 1) c₀ rows cols hr hc =
      let jNat := min (cols.idxOf c₀) m
      let j : Fin (m + 1) := ⟨jNat, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
      let child : R := rows[0]'(by omega)
      .consCol j child
        (parseRow j.val child (rows.tail.take j.val) (cols.take j.val)
          (by simp [hr, j, jNat]) (by simp [hc, j, jNat]))
        (parseCol (m - j.val) c₀ (rows.tail.drop j.val) (cols.drop (j.val + 1))
          (by simp [hr]) (by simp [hc])) := by rw [parseCol]

lemma parseRow_heq [DecidableEq R] [DecidableEq C] {k₁ k₂ : ℕ} (hk : k₁ = k₂) (r₀ : R)
    {rs₁ rs₂ : List R} {cs₁ cs₂ : List C} (hrs : rs₁ = rs₂) (hcs : cs₁ = cs₂)
    (h1 : rs₁.length = k₁) (h2 : cs₁.length = k₁) (h3 : rs₂.length = k₂) (h4 : cs₂.length = k₂) :
    HEq (parseRow k₁ r₀ rs₁ cs₁ h1 h2) (parseRow k₂ r₀ rs₂ cs₂ h3 h4) := by
  subst hk hrs hcs; rfl

lemma parseCol_heq [DecidableEq R] [DecidableEq C] {k₁ k₂ : ℕ} (hk : k₁ = k₂) (c₀ : C)
    {rs₁ rs₂ : List R} {cs₁ cs₂ : List C} (hrs : rs₁ = rs₂) (hcs : cs₁ = cs₂)
    (h1 : rs₁.length = k₁) (h2 : cs₁.length = k₁) (h3 : rs₂.length = k₂) (h4 : cs₂.length = k₂) :
    HEq (parseCol k₁ c₀ rs₁ cs₁ h1 h2) (parseCol k₂ c₀ rs₂ cs₂ h3 h4) := by
  subst hk hrs hcs; rfl

private lemma idxOf_append_cons_self {α : Type*} [DecidableEq α] {a : α} {l₁ l₂ : List α}
    (ha : a ∉ l₁) : (l₁ ++ a :: l₂).idxOf a = l₁.length := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at ha
    rw [List.cons_append, List.idxOf_cons_ne _ (Ne.symm ha.1), ih ha.2, List.length_cons]

private lemma consRow_heq {k : ℕ} {j₁ j₂ : Fin (k + 1)} (hj : j₁ = j₂) (child : C)
    {sub₁ : PlanarTree R C false j₁.val} {sub₂ : PlanarTree R C false j₂.val} (hsub : HEq sub₁ sub₂)
    {rest₁ : PlanarTree R C true (k - j₁.val)} {rest₂ : PlanarTree R C true (k - j₂.val)}
    (hrest : HEq rest₁ rest₂) :
    consRow j₁ child sub₁ rest₁ = consRow j₂ child sub₂ rest₂ := by
  subst hj; cases eq_of_heq hsub; cases eq_of_heq hrest; rfl

private lemma consCol_heq {k : ℕ} {j₁ j₂ : Fin (k + 1)} (hj : j₁ = j₂) (child : R)
    {sub₁ : PlanarTree R C true j₁.val} {sub₂ : PlanarTree R C true j₂.val} (hsub : HEq sub₁ sub₂)
    {rest₁ : PlanarTree R C false (k - j₁.val)} {rest₂ : PlanarTree R C false (k - j₂.val)}
    (hrest : HEq rest₁ rest₂) :
    consCol j₁ child sub₁ rest₁ = consCol j₂ child sub₂ rest₂ := by
  subst hj; cases eq_of_heq hsub; cases eq_of_heq hrest; rfl

private lemma parse_rowsFrom_colsFrom_aux [DecidableEq R] [DecidableEq C] :
    ∀ k : ℕ,
      (∀ (r₀ : R) (t : PlanarTree R C true k),
        t.newRows.Nodup → t.newCols.Nodup → r₀ ∉ t.newRows →
        parseRow k r₀ (rowsFromRow r₀ t) (colsFromRow r₀ t)
          (length_rowsFromRow r₀ t) (length_colsFromRow r₀ t) = t) ∧
      (∀ (c₀ : C) (t : PlanarTree R C false k),
        t.newRows.Nodup → t.newCols.Nodup → c₀ ∉ t.newCols →
        parseCol k c₀ (rowsFromCol c₀ t) (colsFromCol c₀ t)
          (length_rowsFromCol c₀ t) (length_colsFromCol c₀ t) = t) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      refine ⟨fun r₀ t _ _ _ ↦ by cases t; simp, fun c₀ t _ _ _ ↦ by cases t; simp⟩
    | succ m =>
      refine ⟨fun r₀ t hR hC hroot ↦ ?_, fun c₀ t hR hC hroot ↦ ?_⟩
      · cases t with | consRow j child sub rest =>
        rw [newRows_consRow, List.nodup_append] at hR
        rw [newCols_consRow, List.nodup_cons, List.nodup_append] at hC
        rw [newRows_consRow, List.mem_append, not_or] at hroot
        have hidx : (rowsFromCol child sub ++ r₀ :: rowsFromRow r₀ rest).idxOf r₀ = j.val := by
          rw [idxOf_append_cons_self ((mem_rowsFromCol_iff child sub r₀).not.mpr hroot.1),
            length_rowsFromCol]
        have hmin :
            min ((rowsFromCol child sub ++ r₀ :: rowsFromRow r₀ rest).idxOf r₀) m = j.val := by
          rw [hidx]; exact Nat.min_eq_left (Nat.lt_succ_iff.mp j.isLt)
        have hj_eq : (⟨min ((rowsFromCol child sub ++ r₀ :: rowsFromRow r₀ rest).idxOf r₀) m,
            Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (m + 1)) = j := by
          ext; exact hmin
        have hsub_ih := (ih j.val j.isLt).2 child sub hR.1 hC.2.1
          (fun h ↦ hC.1 (List.mem_append_left _ h))
        have hrest_ih := (ih (m - j.val) (by omega)).1 r₀ rest hR.2.1 hC.2.2.1 hroot.2
        simp only [rowsFromRow, colsFromRow]; rw [parseRow]
        refine consRow_heq hj_eq child ?_ ?_
        · exact (parseCol_heq (congrArg Fin.val hj_eq) child
            (rs₂ := rowsFromCol child sub) (cs₂ := colsFromCol child sub)
            (by rw [hj_eq]; exact List.take_left' (length_rowsFromCol child sub))
            (by rw [hj_eq, List.tail_cons]; exact List.take_left' (length_colsFromCol child sub))
            _ _ (length_rowsFromCol child sub) (length_colsFromCol child sub)).trans
            (heq_of_eq hsub_ih)
        · exact (parseRow_heq (by rw [hj_eq]) r₀
            (rs₂ := rowsFromRow r₀ rest) (cs₂ := colsFromRow r₀ rest)
            (by rw [hj_eq, show (rowsFromCol child sub ++ r₀ :: rowsFromRow r₀ rest).drop
                  (j.val + 1) = rowsFromRow r₀ rest by
                rw [show j.val + 1 = (rowsFromCol child sub).length + 1 by simp,
                  ← List.drop_drop, List.drop_left, List.drop_succ_cons, List.drop_zero]])
            (by rw [hj_eq, List.tail_cons]; exact List.drop_left' (length_colsFromCol child sub))
            _ _ (length_rowsFromRow r₀ rest) (length_colsFromRow r₀ rest)).trans
            (heq_of_eq hrest_ih)
      · cases t with | consCol j child sub rest =>
        rw [newRows_consCol, List.nodup_cons, List.nodup_append] at hR
        rw [newCols_consCol, List.nodup_append] at hC
        rw [newCols_consCol, List.mem_append, not_or] at hroot
        have hidx : (colsFromRow child sub ++ c₀ :: colsFromCol c₀ rest).idxOf c₀ = j.val := by
          rw [idxOf_append_cons_self ((mem_colsFromRow_iff child sub c₀).not.mpr hroot.1),
            length_colsFromRow]
        have hmin :
            min ((colsFromRow child sub ++ c₀ :: colsFromCol c₀ rest).idxOf c₀) m = j.val := by
          rw [hidx]; exact Nat.min_eq_left (Nat.lt_succ_iff.mp j.isLt)
        have hj_eq : (⟨min ((colsFromRow child sub ++ c₀ :: colsFromCol c₀ rest).idxOf c₀) m,
            Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (m + 1)) = j := by
          ext; exact hmin
        have hsub_ih := (ih j.val j.isLt).1 child sub hR.2.1 hC.1
          (fun h ↦ hR.1 (List.mem_append_left _ h))
        have hrest_ih := (ih (m - j.val) (by omega)).2 c₀ rest hR.2.2.1 hC.2.1 hroot.2
        simp only [rowsFromCol, colsFromCol]; rw [parseCol]
        refine consCol_heq hj_eq child ?_ ?_
        · exact (parseRow_heq (congrArg Fin.val hj_eq) child
            (rs₂ := rowsFromRow child sub) (cs₂ := colsFromRow child sub)
            (by rw [hj_eq, List.tail_cons]; exact List.take_left' (length_rowsFromRow child sub))
            (by rw [hj_eq]; exact List.take_left' (length_colsFromRow child sub))
            _ _ (length_rowsFromRow child sub) (length_colsFromRow child sub)).trans
            (heq_of_eq hsub_ih)
        · exact (parseCol_heq (by rw [hj_eq]) c₀
            (rs₂ := rowsFromCol c₀ rest) (cs₂ := colsFromCol c₀ rest)
            (by rw [hj_eq, List.tail_cons]; exact List.drop_left' (length_rowsFromRow child sub))
            (by rw [hj_eq, show (colsFromRow child sub ++ c₀ :: colsFromCol c₀ rest).drop
                  (j.val + 1) = colsFromCol c₀ rest by
                rw [show j.val + 1 = (colsFromRow child sub).length + 1 by simp,
                  ← List.drop_drop, List.drop_left, List.drop_succ_cons, List.drop_zero]])
            _ _ (length_rowsFromCol c₀ rest) (length_colsFromCol c₀ rest)).trans
            (heq_of_eq hrest_ih)

lemma parseRow_rowsFrom_colsFrom [DecidableEq R] [DecidableEq C] (r₀ : R) {k : ℕ}
    (t : PlanarTree R C true k) (hR : t.newRows.Nodup) (hC : t.newCols.Nodup)
    (hr₀ : r₀ ∉ t.newRows) :
    parseRow k r₀ (rowsFromRow r₀ t) (colsFromRow r₀ t)
      (length_rowsFromRow r₀ t) (length_colsFromRow r₀ t) = t :=
  (parse_rowsFrom_colsFrom_aux k).1 r₀ t hR hC hr₀

lemma parseCol_rowsFrom_colsFrom [DecidableEq R] [DecidableEq C] (c₀ : C) {k : ℕ}
    (t : PlanarTree R C false k) (hR : t.newRows.Nodup) (hC : t.newCols.Nodup)
    (hc₀ : c₀ ∉ t.newCols) :
    parseCol k c₀ (rowsFromCol c₀ t) (colsFromCol c₀ t)
      (length_rowsFromCol c₀ t) (length_colsFromCol c₀ t) = t :=
  (parse_rowsFrom_colsFrom_aux k).2 c₀ t hR hC hc₀

end PlanarTree

/-- Split `l : List α` into consecutive chunks of lengths `ns : List ℕ`. -/
def splitListBy {α : Type*} : List ℕ → List α → List (List α)
  | [], _ => []
  | n :: ns, l => l.take n :: splitListBy ns (l.drop n)

lemma length_splitListBy {α : Type*} (ns : List ℕ) (l : List α) :
    (splitListBy ns l).length = ns.length := by
  induction ns generalizing l with | nil => rfl | cons _ _ ih => simp [splitListBy, ih]

lemma flatten_splitListBy {α : Type*} (ns : List ℕ) (l : List α) (h : l.length = ns.sum) :
    (splitListBy ns l).flatten = l := by
  induction ns generalizing l with
  | nil => simp only [List.sum_nil] at h; exact (List.length_eq_zero_iff.mp h).symm
  | cons n ns ih =>
    rw [splitListBy, List.flatten_cons, ih _ (by simp [h]), List.take_append_drop]

lemma length_getElem_splitListBy {α : Type*} (ns : List ℕ) (l : List α) (h : ns.sum ≤ l.length)
    (i : ℕ) (hi : i < ns.length) :
    ((splitListBy ns l)[i]'((length_splitListBy ns l).symm ▸ hi)).length = ns[i] := by
  induction ns generalizing l i with
  | nil => simp at hi
  | cons n ns ih =>
    cases i with
    | zero => simp [splitListBy]; simp only [List.sum_cons] at h; omega
    | succ j =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [List.sum_cons] at h
      exact ih (l.drop n) (by simp; omega) j hi

lemma splitListBy_flatten {α : Type*} (ls : List (List α)) :
    splitListBy (ls.map List.length) ls.flatten = ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, splitListBy]
    rw [List.take_left, List.drop_left, ih]

/-- Ordered forest of `r` row-rooted and `r` column-rooted planar bipartite trees of total edge
count `m`. -/
structure CycleTreeForest (R C : Type*) (r m : ℕ) where
  /-- Edge count of the `i`-th row-rooted tree. -/
  rowSize : Fin r → Fin (m + 1)
  /-- Edge count of the `i`-th column-rooted tree. -/
  colSize : Fin r → Fin (m + 1)
  /-- Total edge count across all `2 * r` trees equals `m`. -/
  sum_eq : ∑ i : Fin r, (rowSize i).val + ∑ i : Fin r, (colSize i).val = m
  /-- The `r` row-rooted planar trees. -/
  rowTrees : ∀ i : Fin r, PlanarTree R C true (rowSize i).val
  /-- The `r` column-rooted planar trees. -/
  colTrees : ∀ i : Fin r, PlanarTree R C false (colSize i).val

namespace CycleTreeForest

variable {R C : Type*} {r m : ℕ}

/-- Concatenated list of all non-root row labels across a `CycleTreeForest`. -/
def newRows (f : CycleTreeForest R C r m) : List R :=
  (List.ofFn fun i : Fin r ↦ (f.rowTrees i).newRows).flatten ++
    (List.ofFn fun i : Fin r ↦ (f.colTrees i).newRows).flatten

/-- Concatenated list of all non-root column labels across a `CycleTreeForest`. -/
def newCols (f : CycleTreeForest R C r m) : List C :=
  (List.ofFn fun i : Fin r ↦ (f.rowTrees i).newCols).flatten ++
    (List.ofFn fun i : Fin r ↦ (f.colTrees i).newCols).flatten

lemma newRows_def (f : CycleTreeForest R C r m) :
    f.newRows =
      (List.ofFn fun i : Fin r ↦ (f.rowTrees i).newRows).flatten ++
        (List.ofFn fun i : Fin r ↦ (f.colTrees i).newRows).flatten := rfl

lemma newCols_def (f : CycleTreeForest R C r m) :
    f.newCols =
      (List.ofFn fun i : Fin r ↦ (f.rowTrees i).newCols).flatten ++
        (List.ofFn fun i : Fin r ↦ (f.colTrees i).newCols).flatten := rfl

lemma mem_newRows_of_rowTree {f : CycleTreeForest R C r m} {i : Fin r} {x : R}
    (hx : x ∈ (f.rowTrees i).newRows) : x ∈ f.newRows := by
  rw [newRows_def]; exact List.mem_append_left _ (List.mem_flatten.mpr
    ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hx⟩)

lemma mem_newRows_of_colTree {f : CycleTreeForest R C r m} {i : Fin r} {x : R}
    (hx : x ∈ (f.colTrees i).newRows) : x ∈ f.newRows := by
  rw [newRows_def]; exact List.mem_append_right _ (List.mem_flatten.mpr
    ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hx⟩)

lemma mem_newCols_of_rowTree {f : CycleTreeForest R C r m} {i : Fin r} {y : C}
    (hy : y ∈ (f.rowTrees i).newCols) : y ∈ f.newCols := by
  rw [newCols_def]; exact List.mem_append_left _ (List.mem_flatten.mpr
    ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hy⟩)

lemma mem_newCols_of_colTree {f : CycleTreeForest R C r m} {i : Fin r} {y : C}
    (hy : y ∈ (f.colTrees i).newCols) : y ∈ f.newCols := by
  rw [newCols_def]; exact List.mem_append_right _ (List.mem_flatten.mpr
    ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hy⟩)

lemma length_newRows_add_length_newCols (f : CycleTreeForest R C r m) :
    f.newRows.length + f.newCols.length = m := by
  simp only [newRows, newCols, List.length_append, List.length_flatten, List.map_ofFn,
    Function.comp_def, List.sum_ofFn]
  have h1 : ∑ i : Fin r, ((f.rowTrees i).newRows.length + (f.rowTrees i).newCols.length) =
      ∑ i : Fin r, (f.rowSize i).val :=
    Finset.sum_congr rfl fun i _ ↦ (f.rowTrees i).length_newRows_add_length_newCols
  have h2 : ∑ i : Fin r, ((f.colTrees i).newRows.length + (f.colTrees i).newCols.length) =
      ∑ i : Fin r, (f.colSize i).val :=
    Finset.sum_congr rfl fun i _ ↦ (f.colTrees i).length_newRows_add_length_newCols
  rw [Finset.sum_add_distrib] at h1 h2; have := f.sum_eq; omega

/-- Forget vertex labels to obtain the underlying unlabeled forest shape. -/
def shape (f : CycleTreeForest R C r m) : CycleTreeForest Unit Unit r m where
  rowSize := f.rowSize
  colSize := f.colSize
  sum_eq := f.sum_eq
  rowTrees i := (f.rowTrees i).shape
  colTrees i := (f.colTrees i).shape

@[simp] lemma shape_rowSize (f : CycleTreeForest R C r m) : f.shape.rowSize = f.rowSize := rfl

@[simp] lemma shape_colSize (f : CycleTreeForest R C r m) : f.shape.colSize = f.colSize := rfl

@[simp] lemma length_newRows_shape (f : CycleTreeForest R C r m) :
    f.shape.newRows.length = f.newRows.length := by
  simp [newRows, shape, List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn]

@[simp] lemma length_newCols_shape (f : CycleTreeForest R C r m) :
    f.shape.newCols.length = f.newCols.length := by
  simp [newCols, shape, List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn]

/-- Populate an unlabeled `CycleTreeForest` shape `S` with explicit row and column label lists. -/
def fill (S : CycleTreeForest Unit Unit r m) (rs : List R) (cs : List C)
    (hrs : rs.length = S.newRows.length) (hcs : cs.length = S.newCols.length) :
    CycleTreeForest R C r m :=
  let rL₁ := List.ofFn fun i : Fin r ↦ (S.rowTrees i).newRows.length
  let rL₂ := List.ofFn fun i : Fin r ↦ (S.colTrees i).newRows.length
  let cL₁ := List.ofFn fun i : Fin r ↦ (S.rowTrees i).newCols.length
  let cL₂ := List.ofFn fun i : Fin r ↦ (S.colTrees i).newCols.length
  have hrs_eq : S.newRows.length = rL₁.sum + rL₂.sum := by
    simp [newRows, rL₁, rL₂, List.length_flatten, List.map_ofFn, Function.comp_def]
  have hcs_eq : S.newCols.length = cL₁.sum + cL₂.sum := by
    simp [newCols, cL₁, cL₂, List.length_flatten, List.map_ofFn, Function.comp_def]
  { rowSize := S.rowSize, colSize := S.colSize, sum_eq := S.sum_eq
    rowTrees i := PlanarTree.fill (S.rowTrees i)
      ((splitListBy rL₁ (rs.take rL₁.sum))[i.val]'((length_splitListBy _ _).symm ▸ by simp [rL₁]))
      ((splitListBy cL₁ (cs.take cL₁.sum))[i.val]'((length_splitListBy _ _).symm ▸ by simp [cL₁]))
      (by
        rw [length_getElem_splitListBy _ _ (by simp [hrs, hrs_eq]) i.val (by simp [rL₁])]
        simp [rL₁])
      (by
        rw [length_getElem_splitListBy _ _ (by simp [hcs, hcs_eq]) i.val (by simp [cL₁])]
        simp [cL₁])
    colTrees i := PlanarTree.fill (S.colTrees i)
      ((splitListBy rL₂ (rs.drop rL₁.sum))[i.val]'((length_splitListBy _ _).symm ▸ by simp [rL₂]))
      ((splitListBy cL₂ (cs.drop cL₁.sum))[i.val]'((length_splitListBy _ _).symm ▸ by simp [cL₂]))
      (by
        rw [length_getElem_splitListBy _ _ (by simp [hrs, hrs_eq]) i.val (by simp [rL₂])]
        simp [rL₂])
      (by
        rw [length_getElem_splitListBy _ _ (by simp [hcs, hcs_eq]) i.val (by simp [cL₂])]
        simp [cL₂]) }

lemma fill_congr {S₁ S₂ : CycleTreeForest Unit Unit r m} (hS : S₁ = S₂)
    {rs₁ rs₂ : List R} {cs₁ cs₂ : List C} (hrs : rs₁ = rs₂) (hcs : cs₁ = cs₂)
    (h1 : rs₁.length = S₁.newRows.length) (h2 : cs₁.length = S₁.newCols.length)
    (h3 : rs₂.length = S₂.newRows.length) (h4 : cs₂.length = S₂.newCols.length) :
    fill S₁ rs₁ cs₁ h1 h2 = fill S₂ rs₂ cs₂ h3 h4 := by subst hS hrs hcs; rfl

@[simp]
lemma shape_fill (S : CycleTreeForest Unit Unit r m) (rs : List R) (cs : List C)
    (hrs : rs.length = S.newRows.length) (hcs : cs.length = S.newCols.length) :
    (fill S rs cs hrs hcs).shape = S := by
  rcases S with ⟨rsz, csz, hsum, rt, ct⟩
  dsimp only [shape, fill]; congr 1 <;> funext i <;> exact PlanarTree.shape_fill _ _ _ _ _

private lemma ofFn_getElem_splitListBy {α : Type*} (ns : List ℕ) (hns : ns.length = r)
    (l : List α) (hl : l.length = ns.sum) :
    (List.ofFn fun i : Fin r ↦
      (splitListBy ns l)[i.val]'((length_splitListBy ns l).symm ▸ hns.symm ▸ i.isLt)).flatten =
      l := by
  have heq : (List.ofFn fun i : Fin r ↦
      (splitListBy ns l)[i.val]'((length_splitListBy ns l).symm ▸ hns.symm ▸ i.isLt)) =
      splitListBy ns l := by
    refine List.ext_getElem (by simp [length_splitListBy, hns]) fun i hi _ ↦ by simp
  rw [heq, flatten_splitListBy ns l hl]

@[simp]
lemma newRows_fill (S : CycleTreeForest Unit Unit r m) (rs : List R) (cs : List C)
    (hrs : rs.length = S.newRows.length) (hcs : cs.length = S.newCols.length) :
    (fill S rs cs hrs hcs).newRows = rs := by
  dsimp only [newRows, fill]; simp_rw [PlanarTree.newRows_fill]
  have hrs_eq : S.newRows.length =
      (List.ofFn fun i : Fin r ↦ (S.rowTrees i).newRows.length).sum +
        (List.ofFn fun i : Fin r ↦ (S.colTrees i).newRows.length).sum := by
    simp [newRows, List.length_flatten, List.map_ofFn, Function.comp_def]
  rw [ofFn_getElem_splitListBy _ (by simp) _ (by simp [hrs, hrs_eq]),
    ofFn_getElem_splitListBy _ (by simp) _ (by simp [hrs, hrs_eq]), List.take_append_drop]

@[simp]
lemma newCols_fill (S : CycleTreeForest Unit Unit r m) (rs : List R) (cs : List C)
    (hrs : rs.length = S.newRows.length) (hcs : cs.length = S.newCols.length) :
    (fill S rs cs hrs hcs).newCols = cs := by
  dsimp only [newCols, fill]; simp_rw [PlanarTree.newCols_fill]
  have hcs_eq : S.newCols.length =
      (List.ofFn fun i : Fin r ↦ (S.rowTrees i).newCols.length).sum +
        (List.ofFn fun i : Fin r ↦ (S.colTrees i).newCols.length).sum := by
    simp [newCols, List.length_flatten, List.map_ofFn, Function.comp_def]
  rw [ofFn_getElem_splitListBy _ (by simp) _ (by simp [hcs, hcs_eq]),
    ofFn_getElem_splitListBy _ (by simp) _ (by simp [hcs, hcs_eq]), List.take_append_drop]

private lemma getElem_splitListBy_congr {α : Type*} {i : ℕ} {ns₁ ns₂ : List ℕ}
    {l₁ l₂ : List α} (hns : ns₁ = ns₂) (hl : l₁ = l₂) (h1 : i < (splitListBy ns₁ l₁).length)
    (h2 : i < (splitListBy ns₂ l₂).length) :
    (splitListBy ns₁ l₁)[i]'h1 = (splitListBy ns₂ l₂)[i]'h2 := by subst hns hl; rfl

private lemma getElem_congr_list {α : Type*} {i : ℕ} {l₁ l₂ : List α} (h : l₁ = l₂)
    (h1 : i < l₁.length) (h2 : i < l₂.length) : l₁[i]'h1 = l₂[i]'h2 := by subst h; rfl

private lemma splitListBy_take_ofFn {α : Type*} (g h : Fin r → List α)
    (ns : List ℕ) (hns : ns = List.ofFn fun j : Fin r ↦ (g j).length) (i : Fin r)
    (hi : i.val < (splitListBy ns (((List.ofFn g).flatten ++
      (List.ofFn h).flatten).take ns.sum)).length) :
    (splitListBy ns (((List.ofFn g).flatten ++ (List.ofFn h).flatten).take ns.sum))[i.val]'hi =
      g i := by
  have hlen : ns.sum = (List.ofFn g).flatten.length := by
    rw [hns]; simp [List.length_flatten, List.map_ofFn, Function.comp_def]
  have htk : ((List.ofFn g).flatten ++ (List.ofFn h).flatten).take ns.sum =
      (List.ofFn g).flatten := by rw [hlen, List.take_left]
  have hmap : ns = (List.ofFn g).map List.length := by
    rw [hns]; simp [List.map_ofFn, Function.comp_def]
  have hflat : splitListBy ((List.ofFn g).map List.length) (List.ofFn g).flatten = List.ofFn g :=
    splitListBy_flatten (List.ofFn g)
  exact (getElem_splitListBy_congr hmap htk hi (by rw [hflat]; simp)).trans
    ((getElem_congr_list hflat _ (by simp)).trans (List.getElem_ofFn _))

private lemma splitListBy_drop_ofFn {α : Type*} (g h : Fin r → List α)
    (ns ms : List ℕ) (hns : ns = List.ofFn fun j : Fin r ↦ (g j).length)
    (hms : ms = List.ofFn fun j : Fin r ↦ (h j).length) (i : Fin r)
    (hi : i.val < (splitListBy ms (((List.ofFn g).flatten ++
      (List.ofFn h).flatten).drop ns.sum)).length) :
    (splitListBy ms (((List.ofFn g).flatten ++ (List.ofFn h).flatten).drop ns.sum))[i.val]'hi =
      h i := by
  have hlen : ns.sum = (List.ofFn g).flatten.length := by
    rw [hns]; simp [List.length_flatten, List.map_ofFn, Function.comp_def]
  have hdp : ((List.ofFn g).flatten ++ (List.ofFn h).flatten).drop ns.sum =
      (List.ofFn h).flatten := by rw [hlen, List.drop_left]
  have hmap : ms = (List.ofFn h).map List.length := by
    rw [hms]; simp [List.map_ofFn, Function.comp_def]
  have hflat : splitListBy ((List.ofFn h).map List.length) (List.ofFn h).flatten = List.ofFn h :=
    splitListBy_flatten (List.ofFn h)
  exact (getElem_splitListBy_congr hmap hdp hi (by rw [hflat]; simp)).trans
    ((getElem_congr_list hflat _ (by simp)).trans (List.getElem_ofFn _))

lemma fill_newRows_newCols (f : CycleTreeForest R C r m) :
    fill f.shape f.newRows f.newCols (f.length_newRows_shape).symm
      (f.length_newCols_shape).symm = f := by
  rcases f with ⟨rsz, csz, hsum, rt, ct⟩
  dsimp only [fill, shape, newRows, newCols]; congr 1 <;> funext i
  · exact (PlanarTree.fill_congr (rt i).shape
      (splitListBy_take_ofFn (fun j ↦ (rt j).newRows) (fun j ↦ (ct j).newRows) _
        (by simp only [PlanarTree.length_newRows_shape]) i _)
      (splitListBy_take_ofFn (fun j ↦ (rt j).newCols) (fun j ↦ (ct j).newCols) _
        (by simp only [PlanarTree.length_newCols_shape]) i _) _ _ _ _).trans
      (PlanarTree.fill_newRows_newCols (rt i))
  · exact (PlanarTree.fill_congr (ct i).shape
      (splitListBy_drop_ofFn (fun j ↦ (rt j).newRows) (fun j ↦ (ct j).newRows) _ _
        (by simp only [PlanarTree.length_newRows_shape])
        (by simp only [PlanarTree.length_newRows_shape]) i _)
      (splitListBy_drop_ofFn (fun j ↦ (rt j).newCols) (fun j ↦ (ct j).newCols) _ _
        (by simp only [PlanarTree.length_newCols_shape])
        (by simp only [PlanarTree.length_newCols_shape]) i _) _ _ _ _).trans
      (PlanarTree.fill_newRows_newCols (ct i))

/-- Sigma equivalence decomposing a `CycleTreeForest` by its tree-size pair. -/
def sigmaEquiv (R C : Type*) (r m : ℕ) :
    CycleTreeForest R C r m ≃
      Σ ab : { ab : (Fin r → Fin (m + 1)) × (Fin r → Fin (m + 1)) //
          ∑ i : Fin r, (ab.1 i).val + ∑ i : Fin r, (ab.2 i).val = m },
        (∀ i : Fin r, PlanarTree R C true (ab.val.1 i).val) ×
          (∀ i : Fin r, PlanarTree R C false (ab.val.2 i).val) where
  toFun f := ⟨⟨(f.rowSize, f.colSize), f.sum_eq⟩, (f.rowTrees, f.colTrees)⟩
  invFun x :=
    { rowSize := x.1.val.1, colSize := x.1.val.2, sum_eq := x.1.property
      rowTrees := x.2.1, colTrees := x.2.2 }
  left_inv f := by cases f; rfl
  right_inv x := by rcases x with ⟨⟨⟨a, b⟩, h⟩, ⟨t₁, t₂⟩⟩; rfl

instance instFintypeCycleTreeForest [Fintype R] [Fintype C] (r m : ℕ) :
    Fintype (CycleTreeForest R C r m) :=
  Fintype.ofEquiv _ (sigmaEquiv R C r m).symm

/-- Exact cardinality of `CycleTreeForest R C r (p - r)` equals `narayanaWalkWeight p r |R| |C|`. -/
theorem card_cycleTreeForest_eq_narayanaWalkWeight [Fintype R] [Fintype C] {p r : ℕ}
    (hr : 1 ≤ r) (hrp : r ≤ p) :
    (Fintype.card (CycleTreeForest R C r (p - r)) : ℝ) =
      narayanaWalkWeight p r (Fintype.card R : ℝ) (Fintype.card C : ℝ) := by
  rw [← sum_filter_rootedTreeCount_eq_narayanaWalkWeight (M := Fintype.card R)
    (N := Fintype.card C) hr hrp]
  congr 1
  rw [Fintype.card_congr (sigmaEquiv R C r (p - r)), Fintype.card_sigma,
    Finset.sum_subtype (Finset.univ.filter fun ab : (Fin r → Fin (p - r + 1)) ×
        (Fin r → Fin (p - r + 1)) ↦
        ∑ i : Fin r, (ab.1 i).val + ∑ i : Fin r, (ab.2 i).val = p - r)
      (p := fun ab ↦ ∑ i : Fin r, (ab.1 i).val + ∑ i : Fin r, (ab.2 i).val = p - r) (by simp)]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  simp_rw [PlanarTree.card_planarTree_true, PlanarTree.card_planarTree_false]

/-- Predicate asserting that a `CycleTreeForest` uses pairwise distinct new row and column labels
drawn from pools `R_pool` and `C_pool`. -/
def IsDistinctOn (R_pool : Finset R) (C_pool : Finset C) (f : CycleTreeForest R C r m) : Prop :=
  f.newRows.Nodup ∧ (∀ x ∈ f.newRows, x ∈ R_pool) ∧
    f.newCols.Nodup ∧ (∀ y ∈ f.newCols, y ∈ C_pool)

instance decidableIsDistinctOn [DecidableEq R] [DecidableEq C]
    (R_pool : Finset R) (C_pool : Finset C) (f : CycleTreeForest R C r m) :
    Decidable (f.IsDistinctOn R_pool C_pool) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

lemma isDistinctOn_iff (R_pool : Finset R) (C_pool : Finset C) (f : CycleTreeForest R C r m) :
    f.IsDistinctOn R_pool C_pool ↔
      f.newRows.Nodup ∧ (∀ x ∈ f.newRows, x ∈ R_pool) ∧
        f.newCols.Nodup ∧ (∀ y ∈ f.newCols, y ∈ C_pool) := Iff.rfl

private noncomputable def shapeDistinctEquiv
    (R_pool : Finset R) (C_pool : Finset C) (S : CycleTreeForest Unit Unit r m) :
    { f : CycleTreeForest R C r m // f.shape = S ∧ f.IsDistinctOn R_pool C_pool } ≃
      (Fin S.newRows.length ↪ ↥R_pool) × (Fin S.newCols.length ↪ ↥C_pool) where
  toFun f :=
    let hr : f.val.newRows.length = S.newRows.length := by
      rw [← f.val.length_newRows_shape, f.property.1]
    let hc : f.val.newCols.length = S.newCols.length := by
      rw [← f.val.length_newCols_shape, f.property.1]
    (⟨fun i ↦ ⟨f.val.newRows[i.val]'(hr.symm ▸ i.isLt), f.property.2.2.1 _ (List.getElem_mem _)⟩,
        fun i₁ i₂ h ↦
          Fin.ext ((List.Nodup.getElem_inj_iff f.property.2.1).mp (congrArg Subtype.val h))⟩,
     ⟨fun j ↦ ⟨f.val.newCols[j.val]'(hc.symm ▸ j.isLt),
          f.property.2.2.2.2 _ (List.getElem_mem _)⟩,
        fun j₁ j₂ h ↦
          Fin.ext ((List.Nodup.getElem_inj_iff f.property.2.2.2.1).mp (congrArg Subtype.val h))⟩)
  invFun e :=
    let rs := List.ofFn fun i : Fin S.newRows.length ↦ (e.1 i).val
    let cs := List.ofFn fun j : Fin S.newCols.length ↦ (e.2 j).val
    ⟨fill S rs cs (by simp [rs]) (by simp [cs]), shape_fill S rs cs _ _, by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [newRows_fill]
        exact (List.nodup_ofFn).mpr (fun _ _ h ↦ e.1.injective (Subtype.ext h))
      · intro x hx; rw [newRows_fill, List.mem_ofFn] at hx
        rcases hx with ⟨i, rfl⟩; exact (e.1 i).property
      · rw [newCols_fill]
        exact (List.nodup_ofFn).mpr (fun _ _ h ↦ e.2.injective (Subtype.ext h))
      · intro y hy; rw [newCols_fill, List.mem_ofFn] at hy
        rcases hy with ⟨j, rfl⟩; exact (e.2 j).property⟩
  left_inv f := by
    apply Subtype.ext; dsimp only
    have hr : f.val.newRows.length = S.newRows.length := by
      rw [← f.val.length_newRows_shape, f.property.1]
    have hc : f.val.newCols.length = S.newCols.length := by
      rw [← f.val.length_newCols_shape, f.property.1]
    refine Eq.trans (fill_congr f.property.1.symm ?_ ?_ _ _ _ _)
      (fill_newRows_newCols f.val)
    · refine List.ext_getElem (by simp [hr]) fun i hi _ ↦ by
        rw [List.getElem_ofFn]; rfl
    · refine List.ext_getElem (by simp [hc]) fun i hi _ ↦ by
        rw [List.getElem_ofFn]; rfl
  right_inv e := by ext i <;> simp [newRows_fill, newCols_fill]

/-- Exact falling-factorial enumeration of vertex-distinct excursion forests over pools
`R_pool` and `C_pool`, summed over unlabeled forest shapes. -/
theorem card_filter_isDistinctOn_cycleTreeForest [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] (R_pool : Finset R) (C_pool : Finset C) :
    (Finset.univ.filter fun f : CycleTreeForest R C r m ↦ f.IsDistinctOn R_pool C_pool).card =
      ∑ S : CycleTreeForest Unit Unit r m,
        R_pool.card.descFactorial S.newRows.length *
          C_pool.card.descFactorial S.newCols.length := by
  classical
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun f : CycleTreeForest R C r m ↦ f.IsDistinctOn R_pool C_pool)
    (t := (Finset.univ : Finset (CycleTreeForest Unit Unit r m)))
    (f := CycleTreeForest.shape) (fun _ _ ↦ Finset.mem_univ _)
  rw [hpart]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hcard : ((Finset.univ.filter fun f : CycleTreeForest R C r m ↦
        f.IsDistinctOn R_pool C_pool).filter (fun x : CycleTreeForest R C r m ↦
        x.shape = S)).card =
      Fintype.card { f : CycleTreeForest R C r m //
        f.shape = S ∧ f.IsDistinctOn R_pool C_pool } := by
    rw [Fintype.card_subtype]; congr 1; ext f; simp [and_comm]
  rw [hcard, Fintype.card_congr (shapeDistinctEquiv R_pool C_pool S), Fintype.card_prod,
    Fintype.card_embedding_eq, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_fin, Fintype.card_fin]

private noncomputable def shapeAllEquiv (R C : Type*) (S : CycleTreeForest Unit Unit r m) :
    { f : CycleTreeForest R C r m // f.shape = S } ≃
      (Fin S.newRows.length → R) × (Fin S.newCols.length → C) where
  toFun f :=
    let hr : f.val.newRows.length = S.newRows.length := by
      rw [← f.val.length_newRows_shape, f.property]
    let hc : f.val.newCols.length = S.newCols.length := by
      rw [← f.val.length_newCols_shape, f.property]
    (fun i ↦ f.val.newRows[i.val]'(hr.symm ▸ i.isLt),
     fun j ↦ f.val.newCols[j.val]'(hc.symm ▸ j.isLt))
  invFun e :=
    let rs := List.ofFn e.1
    let cs := List.ofFn e.2
    ⟨fill S rs cs (by simp [rs]) (by simp [cs]), shape_fill S rs cs _ _⟩
  left_inv f := by
    apply Subtype.ext; dsimp only
    have hr : f.val.newRows.length = S.newRows.length := by
      rw [← f.val.length_newRows_shape, f.property]
    have hc : f.val.newCols.length = S.newCols.length := by
      rw [← f.val.length_newCols_shape, f.property]
    refine Eq.trans (fill_congr f.property.symm ?_ ?_ _ _ _ _) (fill_newRows_newCols f.val)
    · refine List.ext_getElem (by simp [hr]) fun i hi _ ↦ by rw [List.getElem_ofFn]
    · refine List.ext_getElem (by simp [hc]) fun i hi _ ↦ by rw [List.getElem_ofFn]
  right_inv e := by ext i <;> simp [newRows_fill, newCols_fill]

/-- Sum of `M ^ S.newRows.length * N ^ S.newCols.length` over unlabeled `CycleTreeForest` shapes
equals `narayanaWalkWeight p r M N`. -/
theorem sum_pow_length_cycleTreeForest_nat {p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p) (M N : ℕ) :
    ((∑ S : CycleTreeForest Unit Unit r (p - r),
        M ^ S.newRows.length * N ^ S.newCols.length : ℕ) : ℝ) =
      narayanaWalkWeight p r (M : ℝ) (N : ℝ) := by
  have hcardW := card_cycleTreeForest_eq_narayanaWalkWeight (R := Fin M) (C := Fin N) hr hrp
  simp only [Fintype.card_fin] at hcardW
  rw [← hcardW]
  congr 1
  classical
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (CycleTreeForest (Fin M) (Fin N) r (p - r))))
    (t := (Finset.univ : Finset (CycleTreeForest Unit Unit r (p - r))))
    (f := CycleTreeForest.shape) (fun _ _ ↦ Finset.mem_univ _)
  rw [← Finset.card_univ, hpart]; symm
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hcard : ((Finset.univ : Finset (CycleTreeForest (Fin M) (Fin N) r (p - r))).filter
      fun f ↦ f.shape = S).card =
      Fintype.card { f : CycleTreeForest (Fin M) (Fin N) r (p - r) // f.shape = S } :=
    (Fintype.card_subtype _).symm
  rw [hcard, Fintype.card_congr (shapeAllEquiv (Fin M) (Fin N) S), Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]

end CycleTreeForest

end ProbabilityTheory
