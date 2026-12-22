module

public import PaperLib.Combinatorics.BoardTiling.RectTiling

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar T-Tetromino Placements, Tilings, and Walkup Admissibility

Planar T-tetromino placements on `ℤ × ℤ`, exact T-tetromino tilings modeled as `Finpartition B`,
transposition and gluing/scaling closures, and Walkup's 16 residue classes modulo `4` with their
`2 × 2`-block majority-minority decomposition.

## Main declarations

- `Combinatorics.Grid.TetrominoDir`, `Combinatorics.Grid.TetrominoDir.swap`,
  `Combinatorics.Grid.Tetromino`, `Combinatorics.Grid.Tetromino.cells`,
  `Combinatorics.Grid.Tetromino.swap`, `Combinatorics.Grid.Tetromino.translate`:
  orientations and lattice-anchored placements of T-tetrominos, their four-cell footprints,
  injectivity, coordinate transposition, and lattice translation.
- `Finpartition.IsTetrominoTiling`, `Combinatorics.Grid.IsTileableByTetromino`:
  exact T-tetromino tilings of finite lattice regions and tileability of rectangular boards,
  including the `4 × 4` construction, transposition symmetry, gluing, and scaling closures.
- `Combinatorics.Grid.Tetromino.IsWalkupValid`, `Combinatorics.Grid.blockCells`,
  `Combinatorics.Grid.Tetromino.majorityBlock`, `Combinatorics.Grid.Tetromino.minorityBlock`:
  the 16 Walkup-admissible residue classes modulo `4`, their translation/transpose invariances,
  and the `3 + 1` decomposition across adjacent `2 × 2` blocks.

## References

* Emily Feller, Robert Hochberg, *T-Tetrominos in Arithmetic Progression*, arXiv:2207.00533
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace Combinatorics.Grid

/-! ### Planar T-Tetromino Placements and Symmetries -/

section TetrominoDef

/-- The four planar orientations of a T-tetromino (pointing down, up, right, or left). -/
inductive TetrominoDir
  /-- Stem pointing in the `+y` direction (`3 × 2` bounding box). -/
  | d
  /-- Stem pointing in the `-y` direction (`3 × 2` bounding box). -/
  | u
  /-- Stem pointing in the `+x` direction (`2 × 3` bounding box). -/
  | r
  /-- Stem pointing in the `-x` direction (`2 × 3` bounding box). -/
  | l
  deriving DecidableEq, Repr, Inhabited

/-- Finiteness of `Combinatorics.Grid.TetrominoDir`. -/
instance instFintypeTetrominoDir : Fintype TetrominoDir where
  elems := {.d, .u, .r, .l}
  complete x := by cases x <;> simp

namespace TetrominoDir

/-- Coordinate transposition on T-tetromino orientations, swapping `d ↔ r` and `u ↔ l`. -/
def swap : TetrominoDir → TetrominoDir
  | .d => .r
  | .u => .l
  | .r => .d
  | .l => .u

/-- Definitional unfolding of `Combinatorics.Grid.TetrominoDir.swap`. -/
theorem swap_def (dir : TetrominoDir) :
    dir.swap = match dir with | .d => .r | .u => .l | .r => .d | .l => .u := rfl

@[simp, grind =]
theorem swap_d : TetrominoDir.d.swap = .r := rfl

@[simp, grind =]
theorem swap_u : TetrominoDir.u.swap = .l := rfl

@[simp, grind =]
theorem swap_r : TetrominoDir.r.swap = .d := rfl

@[simp, grind =]
theorem swap_l : TetrominoDir.l.swap = .u := rfl

@[simp, grind =]
theorem swap_swap (dir : TetrominoDir) : dir.swap.swap = dir := by
  cases dir <;> rfl

/-- Coordinate transposition on `TetrominoDir` is involutive. -/
theorem swap_involutive : Function.Involutive TetrominoDir.swap := swap_swap

end TetrominoDir

/-- A placed planar T-tetromino on `ℤ × ℤ`, specified by its orientation and the top-left corner
`anchor` of its `3 × 2` or `2 × 3` bounding box. -/
@[ext]
structure Tetromino where
  /-- Orientation of the T-tetromino. -/
  dir : TetrominoDir
  /-- Top-left bounding-box lattice anchor `(x₀, y₀) ∈ ℤ × ℤ`. -/
  anchor : ℤ × ℤ
  deriving DecidableEq, Repr

/-- Default inhabitant of `Tetromino`, placed downward at `(0, 0)`. -/
instance instInhabitedTetromino : Inhabited Tetromino :=
  ⟨⟨.d, (0, 0)⟩⟩

/-- Non-vacuity witness: `Tetromino` has distinct placements. -/
instance instNontrivialTetromino : Nontrivial Tetromino :=
  ⟨⟨⟨.d, (0, 0)⟩, ⟨.u, (0, 0)⟩, by decide⟩⟩

namespace Tetromino

/-- The four-cell lattice footprint in `ℤ × ℤ` occupied by a placed T-tetromino `t`. -/
def cells (t : Tetromino) : Finset (ℤ × ℤ) :=
  match t.dir with
  | .d => {t.anchor, (t.anchor.1 + 1, t.anchor.2),
      (t.anchor.1 + 2, t.anchor.2), (t.anchor.1 + 1, t.anchor.2 + 1)}
  | .u => {(t.anchor.1 + 1, t.anchor.2), (t.anchor.1, t.anchor.2 + 1),
      (t.anchor.1 + 1, t.anchor.2 + 1), (t.anchor.1 + 2, t.anchor.2 + 1)}
  | .r => {t.anchor, (t.anchor.1, t.anchor.2 + 1),
      (t.anchor.1, t.anchor.2 + 2), (t.anchor.1 + 1, t.anchor.2 + 1)}
  | .l => {(t.anchor.1 + 1, t.anchor.2), (t.anchor.1, t.anchor.2 + 1),
      (t.anchor.1 + 1, t.anchor.2 + 1), (t.anchor.1 + 1, t.anchor.2 + 2)}

@[simp, grind =]
theorem mem_cells_d {v p : ℤ × ℤ} :
    p ∈ (⟨.d, v⟩ : Tetromino).cells ↔
      p = v ∨ p = (v.1 + 1, v.2) ∨ p = (v.1 + 2, v.2) ∨ p = (v.1 + 1, v.2 + 1) := by
  simp [cells]

@[simp, grind =]
theorem mem_cells_u {v p : ℤ × ℤ} :
    p ∈ (⟨.u, v⟩ : Tetromino).cells ↔
      p = (v.1 + 1, v.2) ∨ p = (v.1, v.2 + 1) ∨
      p = (v.1 + 1, v.2 + 1) ∨ p = (v.1 + 2, v.2 + 1) := by
  simp [cells]

@[simp, grind =]
theorem mem_cells_r {v p : ℤ × ℤ} :
    p ∈ (⟨.r, v⟩ : Tetromino).cells ↔
      p = v ∨ p = (v.1, v.2 + 1) ∨ p = (v.1, v.2 + 2) ∨ p = (v.1 + 1, v.2 + 1) := by
  simp [cells]

@[simp, grind =]
theorem mem_cells_l {v p : ℤ × ℤ} :
    p ∈ (⟨.l, v⟩ : Tetromino).cells ↔
      p = (v.1 + 1, v.2) ∨ p = (v.1, v.2 + 1) ∨
      p = (v.1 + 1, v.2 + 1) ∨ p = (v.1 + 1, v.2 + 2) := by
  simp [cells]

private lemma card_four_distinct {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    #({a, b, c, d} : Finset α) = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]),
    Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]

private lemma sum_four_distinct {α β : Type*} [DecidableEq α] [AddCommMonoid β] (f : α → β)
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : ∑ x ∈ ({a, b, c, d} : Finset α), f x = f a + f b + f c + f d := by
  rw [Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]
  simp only [add_assoc]

@[simp]
theorem card_cells (t : Tetromino) : #(t.cells) = 4 := by
  rcases t with ⟨dir, ⟨x, y⟩⟩
  cases dir <;> dsimp only [cells] <;>
    exact card_four_distinct (by intro h; simp at h) (by intro h; simp at h)
      (by intro h; simp at h) (by intro h; simp at h) (by intro h; simp at h)
      (by intro h; simp at h)

/-- Every placed T-tetromino occupies a nonempty set of lattice cells. -/
theorem cells_nonempty (t : Tetromino) : t.cells.Nonempty := by
  rw [← Finset.card_pos, card_cells]; omega

private lemma sum_coords_cells (t : Tetromino) :
    (∑ p ∈ t.cells, p.1, ∑ p ∈ t.cells, p.2) =
      match t.dir with
      | .d => (4 * t.anchor.1 + 4, 4 * t.anchor.2 + 1)
      | .u => (4 * t.anchor.1 + 4, 4 * t.anchor.2 + 3)
      | .r => (4 * t.anchor.1 + 1, 4 * t.anchor.2 + 4)
      | .l => (4 * t.anchor.1 + 3, 4 * t.anchor.2 + 4) := by
  rcases t with ⟨dir, ⟨x, y⟩⟩
  cases dir <;> dsimp only [cells] <;>
    rw [sum_four_distinct Prod.fst (by intro h; simp at h) (by intro h; simp at h)
      (by intro h; simp at h) (by intro h; simp at h) (by intro h; simp at h)
      (by intro h; simp at h),
      sum_four_distinct Prod.snd (by intro h; simp at h) (by intro h; simp at h)
      (by intro h; simp at h) (by intro h; simp at h) (by intro h; simp at h)
      (by intro h; simp at h)] <;>
    exact Prod.ext (by ring) (by ring)

/-- Different placed T-tetrominos occupy distinct four-cell lattice footprints. -/
theorem cells_injective : Function.Injective Tetromino.cells := by
  intro t₁ t₂ hEq
  have hsum : (∑ p ∈ t₁.cells, p.1, ∑ p ∈ t₁.cells, p.2) =
      (∑ p ∈ t₂.cells, p.1, ∑ p ∈ t₂.cells, p.2) := by rw [hEq]
  rcases t₁ with ⟨d₁, ⟨x₁, y₁⟩⟩
  rcases t₂ with ⟨d₂, ⟨x₂, y₂⟩⟩
  cases d₁ <;> cases d₂ <;> simp only [sum_coords_cells] at hsum <;>
    obtain ⟨hx, hy⟩ := Prod.mk.inj hsum
  all_goals
    first
    | (exfalso; omega)
    | (have hx' : x₁ = x₂ := by omega
       have hy' : y₁ = y₂ := by omega
       subst hx' hy'
       rfl)

/-- Coordinate transposition of a placed T-tetromino, reflecting across the main diagonal. -/
def swap (t : Tetromino) : Tetromino :=
  ⟨t.dir.swap, (t.anchor.2, t.anchor.1)⟩

/-- Definitional unfolding of `Combinatorics.Grid.Tetromino.swap`. -/
theorem swap_def (t : Tetromino) : t.swap = ⟨t.dir.swap, (t.anchor.2, t.anchor.1)⟩ := rfl

@[simp, grind =]
theorem swap_dir (t : Tetromino) : t.swap.dir = t.dir.swap := rfl

@[simp, grind =]
theorem swap_anchor (t : Tetromino) : t.swap.anchor = (t.anchor.2, t.anchor.1) := rfl

@[simp, grind =]
theorem swap_swap (t : Tetromino) : t.swap.swap = t := by
  ext <;> simp

/-- Coordinate transposition on `Tetromino` is involutive. -/
theorem swap_involutive : Function.Involutive Tetromino.swap := swap_swap

@[simp]
theorem cells_swap (t : Tetromino) : t.swap.cells = t.cells.image Prod.swap := by
  rcases t with ⟨dir, ⟨x, y⟩⟩
  cases dir <;> ext ⟨a, b⟩ <;>
    simp only [swap, TetrominoDir.swap, mem_cells_d, mem_cells_u, mem_cells_r, mem_cells_l,
      Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] <;>
    constructor <;> intro h
  all_goals
    first
    | (rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
       [exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩;
        exact ⟨_, _, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl, rfl⟩;
        exact ⟨_, _, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl, rfl⟩;
        exact ⟨_, _, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), rfl, rfl⟩])
    | (rcases h with ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl, rfl⟩ <;>
       simp <;> omega)

/-- Lattice translation of a placed T-tetromino by an integer vector `v : ℤ × ℤ`. -/
def translate (v : ℤ × ℤ) (t : Tetromino) : Tetromino :=
  ⟨t.dir, (t.anchor.1 + v.1, t.anchor.2 + v.2)⟩

/-- Definitional unfolding of `Combinatorics.Grid.Tetromino.translate`. -/
theorem translate_def (v : ℤ × ℤ) (t : Tetromino) :
    t.translate v = ⟨t.dir, (t.anchor.1 + v.1, t.anchor.2 + v.2)⟩ := rfl

@[simp, grind =]
theorem translate_dir (v : ℤ × ℤ) (t : Tetromino) : (t.translate v).dir = t.dir := rfl

@[simp, grind =]
theorem translate_anchor (v : ℤ × ℤ) (t : Tetromino) :
    (t.translate v).anchor = (t.anchor.1 + v.1, t.anchor.2 + v.2) := rfl

@[simp]
theorem cells_translate (v : ℤ × ℤ) (t : Tetromino) :
    (t.translate v).cells = t.cells.image (fun p ↦ (p.1 + v.1, p.2 + v.2)) := by
  rcases t with ⟨dir, ⟨x, y⟩⟩
  rcases v with ⟨vx, vy⟩
  cases dir <;> ext ⟨a, b⟩ <;>
    simp only [translate, mem_cells_d, mem_cells_u, mem_cells_r, mem_cells_l,
      Finset.mem_image, Prod.exists, Prod.mk.injEq] <;>
    constructor <;> intro h
  all_goals
    first
    | (rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
       [exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, by omega, by omega⟩;
        exact ⟨_, _, Or.inr (Or.inl ⟨rfl, rfl⟩), by omega, by omega⟩;
        exact ⟨_, _, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by omega, by omega⟩;
        exact ⟨_, _, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), by omega, by omega⟩])
    | (rcases h with ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h1, h2⟩ <;> omega)

end Tetromino

end TetrominoDef

end Combinatorics.Grid

/-! ### Exact T-Tetromino Tilings and Board Closure Properties -/

namespace Finpartition

open Combinatorics.Grid

/-- A finite partition `P` of a finite lattice region `B ⊆ ℤ × ℤ` is an exact T-tetromino tiling if
every block of `P` is the footprint `t.cells` of a placed T-tetromino `t`. -/
def IsTetrominoTiling {B : Finset (ℤ × ℤ)} (P : Finpartition B) : Prop :=
  ∀ part ∈ P.parts, ∃ t : Tetromino, part = t.cells

/-- Definitional unfolding of `Finpartition.IsTetrominoTiling`. -/
theorem isTetrominoTiling_def {B : Finset (ℤ × ℤ)} (P : Finpartition B) :
    P.IsTetrominoTiling = ∀ part ∈ P.parts, ∃ t : Tetromino, part = t.cells := rfl

@[simp, grind =]
theorem isTetrominoTiling_iff {B : Finset (ℤ × ℤ)} {P : Finpartition B} :
    P.IsTetrominoTiling ↔ ∀ part ∈ P.parts, ∃ t : Tetromino, part = t.cells := Iff.rfl

/-- The empty partition of `∅` is vacuously an exact T-tetromino tiling. -/
theorem isTetrominoTiling_empty : (Finpartition.empty (Finset (ℤ × ℤ))).IsTetrominoTiling := by
  intro part hpart; simp at hpart

end Finpartition

namespace Combinatorics.Grid

section TetrominoClosure

/-- A finite lattice region `B ⊆ ℤ × ℤ` is tileable by T-tetrominos if it admits an exact
T-tetromino tiling. -/
def IsTileableByTetromino (B : Finset (ℤ × ℤ)) : Prop :=
  ∃ P : Finpartition B, P.IsTetrominoTiling

/-- Definitional unfolding of `Combinatorics.Grid.IsTileableByTetromino`. -/
theorem isTileableByTetromino_def (B : Finset (ℤ × ℤ)) :
    IsTileableByTetromino B = ∃ P : Finpartition B, P.IsTetrominoTiling := rfl

@[simp, grind =]
theorem isTileableByTetromino_iff {B : Finset (ℤ × ℤ)} :
    IsTileableByTetromino B ↔ ∃ P : Finpartition B, P.IsTetrominoTiling := Iff.rfl

private def mapTetrominoFinpartition {f : ℤ × ℤ → ℤ × ℤ} (hf : Function.Injective f)
    {B : Finset (ℤ × ℤ)} (P : Finpartition B) : Finpartition (B.image f) where
  parts := P.parts.image (Finset.image f)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA C hC hAC
    rcases Finset.mem_image.mp hA with ⟨A₀, hA₀, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨C₀, hC₀, rfl⟩
    change Disjoint (A₀.image f) (C₀.image f)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨q₂, hq₂, hEq⟩
    exact hAC (by rw [P.eq_of_mem_parts hA₀ hC₀ hq₁ (hf hEq.symm ▸ hq₂)])
  sup_parts := by
    rw [Finset.sup_eq_biUnion]
    ext p
    simp only [Finset.mem_biUnion, id_eq]
    refine ⟨?_, fun hp ↦ ?_⟩
    · rintro ⟨B', hB', hpB'⟩
      rcases Finset.mem_image.mp hB' with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hpB' with ⟨q, hq, rfl⟩
      exact Finset.mem_image.mpr ⟨q, P.subset hA hq, rfl⟩
    · rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      rcases P.exists_mem hq with ⟨A, hA, hqA⟩
      exact ⟨A.image f, Finset.mem_image.mpr ⟨A, hA, rfl⟩, Finset.mem_image.mpr ⟨q, hqA, rfl⟩⟩
  bot_notMem := by
    intro hbot
    rcases Finset.mem_image.mp hbot with ⟨A, hA, hAempty⟩
    exact ((P.nonempty_of_mem_parts hA).image f).ne_empty hAempty

private def disjUnionTetrominoFinpartition {B₁ B₂ : Finset (ℤ × ℤ)} (hdisj : Disjoint B₁ B₂)
    (P₁ : Finpartition B₁) (P₂ : Finpartition B₂) : Finpartition (B₁ ∪ B₂) where
  parts := P₁.parts ∪ P₂.parts
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA C hC hAC
    change Disjoint A C
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hA) with hA₁ | hA₂ <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hC) with hC₁ | hC₂
    · exact P₁.supIndep.pairwiseDisjoint hA₁ hC₁ hAC
    · exact hdisj.mono (P₁.subset hA₁) (P₂.subset hC₂)
    · exact (hdisj.mono (P₁.subset hC₁) (P₂.subset hA₂)).symm
    · exact P₂.supIndep.pairwiseDisjoint hA₂ hC₂ hAC
  sup_parts := by rw [Finset.sup_union, P₁.sup_parts, P₂.sup_parts]
  bot_notMem := by
    rw [Finset.mem_union, not_or]
    exact ⟨P₁.bot_notMem, P₂.bot_notMem⟩

private lemma image_swap_rectBoard_tet (W H : ℕ) :
    (rectBoard W H).image Prod.swap = rectBoard H W := by
  ext ⟨x, y⟩
  simp only [Finset.mem_image, mem_rectBoard, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, ⟨h1, h2, h3, h4⟩, rfl, rfl⟩ ↦ ⟨h3, h4, h1, h2⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨y, x, ⟨h3, h4, h1, h2⟩, rfl, rfl⟩⟩

private lemma image_shift_rectBoard_tet (dx dy : ℤ) (W H : ℕ) :
    (rectBoard W H).image (fun p : ℤ × ℤ ↦ (p.1 + dx, p.2 + dy)) = rectCells (dx, dy) W H := by
  ext ⟨x, y⟩
  simp only [Finset.mem_image, mem_rectBoard, mem_rectCells, Prod.exists, Prod.mk.injEq]
  refine ⟨?_, fun ⟨h1, h2, h3, h4⟩ ↦
    ⟨x - dx, y - dy, ⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩⟩
  rintro ⟨_, _, ⟨h1, h2, h3, h4⟩, hx, hy⟩
  omega

/-- Degenerate `0 × H` boards are vacuously tileable by T-tetrominos. -/
theorem isTileableByTetromino_rectBoard_zero_left (H : ℕ) :
    IsTileableByTetromino (rectBoard 0 H) :=
  ⟨(Finpartition.empty (Finset (ℤ × ℤ))).copy (rectBoard_zero_left H).symm,
    fun part hpart ↦ by simp at hpart⟩

/-- Degenerate `W × 0` boards are vacuously tileable by T-tetrominos. -/
theorem isTileableByTetromino_rectBoard_zero_right (W : ℕ) :
    IsTileableByTetromino (rectBoard W 0) :=
  ⟨(Finpartition.empty (Finset (ℤ × ℤ))).copy (rectBoard_zero_right W).symm,
    fun part hpart ↦ by simp at hpart⟩

/-- The `4 × 4` square board is tileable by four T-tetrominos. -/
theorem isTileableByTetromino_rectBoard_four_four :
    IsTileableByTetromino (rectBoard 4 4) := by
  let P : Finpartition (rectBoard 4 4) := {
    parts := {(⟨.r, (0, 0)⟩ : Tetromino).cells, (⟨.d, (1, 0)⟩ : Tetromino).cells,
      (⟨.u, (0, 2)⟩ : Tetromino).cells, (⟨.l, (2, 1)⟩ : Tetromino).cells}
    supIndep := by decide
    sup_parts := by decide
    bot_notMem := by decide
  }
  refine ⟨P, fun part hpart ↦ ?_⟩
  simp only [P, Finset.mem_insert, Finset.mem_singleton] at hpart
  rcases hpart with rfl | rfl | rfl | rfl
  · exact ⟨⟨.r, (0, 0)⟩, rfl⟩
  · exact ⟨⟨.d, (1, 0)⟩, rfl⟩
  · exact ⟨⟨.u, (0, 2)⟩, rfl⟩
  · exact ⟨⟨.l, (2, 1)⟩, rfl⟩

private lemma isTileableByTetromino_rectBoard_swap_of {W H : ℕ}
    (h : IsTileableByTetromino (rectBoard W H)) :
    IsTileableByTetromino (rectBoard H W) := by
  rcases h with ⟨P, hP⟩
  refine ⟨(mapTetrominoFinpartition Prod.swap_injective P).copy (image_swap_rectBoard_tet W H),
    fun part hpart ↦ ?_⟩
  change part ∈ P.parts.image (Finset.image Prod.swap) at hpart
  rcases Finset.mem_image.mp hpart with ⟨part₀, hpart₀, rfl⟩
  rcases hP part₀ hpart₀ with ⟨t, rfl⟩
  exact ⟨t.swap, t.cells_swap.symm⟩

/-- Transpose symmetry: `rectBoard H W` is tileable by T-tetrominos iff `rectBoard W H` is. -/
theorem isTileableByTetromino_rectBoard_swap_iff {W H : ℕ} :
    IsTileableByTetromino (rectBoard H W) ↔ IsTileableByTetromino (rectBoard W H) :=
  ⟨isTileableByTetromino_rectBoard_swap_of, isTileableByTetromino_rectBoard_swap_of⟩

/-- Horizontal gluing of T-tetromino-tileable rectangular boards. -/
theorem IsTileableByTetromino.add_width {W₁ W₂ H : ℕ}
    (h₁ : IsTileableByTetromino (rectBoard W₁ H))
    (h₂ : IsTileableByTetromino (rectBoard W₂ H)) :
    IsTileableByTetromino (rectBoard (W₁ + W₂) H) := by
  rcases h₁ with ⟨P₁, hP₁⟩
  rcases h₂ with ⟨P₂, hP₂⟩
  let f : ℤ × ℤ → ℤ × ℤ := fun p ↦ (p.1 + (W₁ : ℤ), p.2 + 0)
  have hf : Function.Injective f := fun p q h ↦ by
    rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (by omega) (by omega)
  let P₂' := mapTetrominoFinpartition hf P₂
  have hdisj : Disjoint (rectBoard W₁ H) ((rectBoard W₂ H).image f) := by
    rw [image_shift_rectBoard_tet, Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [mem_rectBoard] at hp₁; rw [mem_rectCells] at hp₂; omega
  have hunion : rectBoard W₁ H ∪ (rectBoard W₂ H).image f = rectBoard (W₁ + W₂) H := by
    rw [image_shift_rectBoard_tet]
    ext p
    simp only [Finset.mem_union, mem_rectBoard, mem_rectCells, Nat.cast_add]
    omega
  refine ⟨(disjUnionTetrominoFinpartition hdisj P₁ P₂').copy hunion, fun part hpart ↦ ?_⟩
  change part ∈ P₁.parts ∪ P₂'.parts at hpart
  rcases Finset.mem_union.mp hpart with hp₁ | hp₂
  · exact hP₁ part hp₁
  · rcases Finset.mem_image.mp hp₂ with ⟨part₀, hpart₀, rfl⟩
    rcases hP₂ part₀ hpart₀ with ⟨t, rfl⟩
    exact ⟨t.translate ((W₁ : ℤ), 0), (t.cells_translate ((W₁ : ℤ), 0)).symm⟩

/-- Vertical gluing of T-tetromino-tileable rectangular boards. -/
theorem IsTileableByTetromino.add_height {W H₁ H₂ : ℕ}
    (h₁ : IsTileableByTetromino (rectBoard W H₁))
    (h₂ : IsTileableByTetromino (rectBoard W H₂)) :
    IsTileableByTetromino (rectBoard W (H₁ + H₂)) :=
  isTileableByTetromino_rectBoard_swap_iff.mp
    ((isTileableByTetromino_rectBoard_swap_iff.mpr h₁).add_width
      (isTileableByTetromino_rectBoard_swap_iff.mpr h₂))

/-- Horizontal scaling of a T-tetromino-tileable rectangular board. -/
theorem IsTileableByTetromino.mul_width {W H : ℕ}
    (h : IsTileableByTetromino (rectBoard W H)) (k : ℕ) :
    IsTileableByTetromino (rectBoard (k * W) H) := by
  induction k with
  | zero => simpa using isTileableByTetromino_rectBoard_zero_left H
  | succ k ih => rw [Nat.succ_mul]; exact ih.add_width h

/-- Vertical scaling of a T-tetromino-tileable rectangular board. -/
theorem IsTileableByTetromino.mul_height {W H : ℕ}
    (h : IsTileableByTetromino (rectBoard W H)) (k : ℕ) :
    IsTileableByTetromino (rectBoard W (k * H)) := by
  induction k with
  | zero => simpa using isTileableByTetromino_rectBoard_zero_right W
  | succ k ih => rw [Nat.succ_mul]; exact ih.add_height h

/-- Sufficiency of divisibility by `4`: every `W × H` board with `4 ∣ W` and `4 ∣ H` is tileable
by T-tetrominos. -/
theorem isTileableByTetromino_rectBoard_of_dvd {W H : ℕ} (hW : 4 ∣ W) (hH : 4 ∣ H) :
    IsTileableByTetromino (rectBoard W H) := by
  rcases hW with ⟨a, rfl⟩
  rcases hH with ⟨b, rfl⟩
  rw [Nat.mul_comm 4 a, Nat.mul_comm 4 b]
  exact (isTileableByTetromino_rectBoard_four_four.mul_width a).mul_height b

end TetrominoClosure

/-! ### Walkup-Admissible Placements and `2 × 2` Block Decomposition -/

section WalkupAdmissible

/-- Walkup admissibility of a placed T-tetromino: its orientation and anchor `(x₀, y₀) mod 4`
belong to the 16 admissible residue classes modulo `4`. -/
def Tetromino.IsWalkupValid (t : Tetromino) : Prop :=
  let rx := t.anchor.1 % 4
  let ry := t.anchor.2 % 4
  match t.dir with
  | .d => (rx = 0 ∧ ry = 0) ∨ (rx = 1 ∧ ry = 0) ∨ (rx = 2 ∧ ry = 2) ∨ (rx = 3 ∧ ry = 2)
  | .u => (rx = 0 ∧ ry = 2) ∨ (rx = 1 ∧ ry = 2) ∨ (rx = 2 ∧ ry = 0) ∨ (rx = 3 ∧ ry = 0)
  | .r => (rx = 0 ∧ ry = 0) ∨ (rx = 0 ∧ ry = 1) ∨ (rx = 2 ∧ ry = 2) ∨ (rx = 2 ∧ ry = 3)
  | .l => (rx = 2 ∧ ry = 0) ∨ (rx = 2 ∧ ry = 1) ∨ (rx = 0 ∧ ry = 2) ∨ (rx = 0 ∧ ry = 3)

/-- Definitional unfolding of `Combinatorics.Grid.Tetromino.IsWalkupValid`. -/
theorem Tetromino.isWalkupValid_def (t : Tetromino) :
    t.IsWalkupValid =
      let rx := t.anchor.1 % 4
      let ry := t.anchor.2 % 4
      match t.dir with
      | .d => (rx = 0 ∧ ry = 0) ∨ (rx = 1 ∧ ry = 0) ∨ (rx = 2 ∧ ry = 2) ∨ (rx = 3 ∧ ry = 2)
      | .u => (rx = 0 ∧ ry = 2) ∨ (rx = 1 ∧ ry = 2) ∨ (rx = 2 ∧ ry = 0) ∨ (rx = 3 ∧ ry = 0)
      | .r => (rx = 0 ∧ ry = 0) ∨ (rx = 0 ∧ ry = 1) ∨ (rx = 2 ∧ ry = 2) ∨ (rx = 2 ∧ ry = 3)
      | .l => (rx = 2 ∧ ry = 0) ∨ (rx = 2 ∧ ry = 1) ∨ (rx = 0 ∧ ry = 2) ∨ (rx = 0 ∧ ry = 3) :=
  rfl

/-- Walkup-admissibility is preserved under coordinate transposition `Tetromino.swap`. -/
theorem Tetromino.isWalkupValid_swap_iff (t : Tetromino) :
    t.swap.IsWalkupValid ↔ t.IsWalkupValid := by
  rcases t with ⟨dir, ⟨x, y⟩⟩
  cases dir <;> simp only [IsWalkupValid, swap, TetrominoDir.swap] <;> omega

/-- Walkup-admissibility is invariant under horizontal lattice shifts by `(4, 0)`. -/
theorem Tetromino.isWalkupValid_translate_four_x (t : Tetromino) :
    (t.translate (4, 0)).IsWalkupValid ↔ t.IsWalkupValid := by
  rcases t with ⟨dir, ⟨x, y⟩⟩
  have hx : (x + 4) % 4 = x % 4 := by omega
  cases dir <;> simp only [IsWalkupValid, translate, add_zero, hx]

/-- Walkup-admissibility is invariant under vertical lattice shifts by `(0, 4)`. -/
theorem Tetromino.isWalkupValid_translate_four_y (t : Tetromino) :
    (t.translate (0, 4)).IsWalkupValid ↔ t.IsWalkupValid := by
  rcases t with ⟨dir, ⟨x, y⟩⟩
  have hy : (y + 4) % 4 = y % 4 := by omega
  cases dir <;> simp only [IsWalkupValid, translate, add_zero, hy]

/-- Walkup-admissibility is invariant under diagonal lattice shifts by `(2, 2)`. -/
theorem Tetromino.isWalkupValid_translate_two_two (t : Tetromino) :
    (t.translate (2, 2)).IsWalkupValid ↔ t.IsWalkupValid := by
  rcases t with ⟨dir, ⟨x, y⟩⟩
  cases dir <;> simp only [IsWalkupValid, translate] <;> omega

/-- The `2 × 2` lattice cell block `[2*b.1, 2*b.1 + 2) × [2*b.2, 2*b.2 + 2)` indexed by
`b : ℤ × ℤ`. -/
def blockCells (b : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  rectCells (2 * b.1, 2 * b.2) 2 2

/-- Definitional unfolding of `Combinatorics.Grid.blockCells`. -/
theorem blockCells_def (b : ℤ × ℤ) :
    blockCells b = rectCells (2 * b.1, 2 * b.2) 2 2 := rfl

@[simp, grind =]
theorem mem_blockCells {b p : ℤ × ℤ} :
    p ∈ blockCells b ↔
      2 * b.1 ≤ p.1 ∧ p.1 < 2 * b.1 + 2 ∧ 2 * b.2 ≤ p.2 ∧ p.2 < 2 * b.2 + 2 :=
  mem_rectCells

@[simp]
theorem card_blockCells (b : ℤ × ℤ) : #(blockCells b) = 4 :=
  card_rectCells (2 * b.1, 2 * b.2) 2 2

/-- The `2 × 2`-block index containing three cells of a Walkup-admissible T-tetromino `t`. -/
def Tetromino.majorityBlock (t : Tetromino) : ℤ × ℤ :=
  match t.dir with
  | .d | .u => ((t.anchor.1 + 1) / 2, t.anchor.2 / 2)
  | .r | .l => (t.anchor.1 / 2, (t.anchor.2 + 1) / 2)

/-- The `2 × 2`-block index containing the unique minority cell of a Walkup-admissible
T-tetromino `t`. -/
def Tetromino.minorityBlock (t : Tetromino) : ℤ × ℤ :=
  match t.dir with
  | .d | .u => (if t.anchor.1 % 2 = 0 then t.anchor.1 / 2 + 1 else t.anchor.1 / 2, t.anchor.2 / 2)
  | .r | .l => (t.anchor.1 / 2, if t.anchor.2 % 2 = 0 then t.anchor.2 / 2 + 1 else t.anchor.2 / 2)

private lemma image_swap_blockCells (b : ℤ × ℤ) :
    (blockCells b).image Prod.swap = blockCells (b.2, b.1) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_image, mem_blockCells, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, ⟨h1, h2, h3, h4⟩, rfl, rfl⟩ ↦ ⟨h3, h4, h1, h2⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨y, x, ⟨h3, h4, h1, h2⟩, rfl, rfl⟩⟩

private lemma minorityBlock_swap (t : Tetromino) :
    t.swap.minorityBlock = (t.minorityBlock.2, t.minorityBlock.1) := by
  rcases t with ⟨dir, ⟨x, y⟩⟩
  cases dir <;> rfl

private lemma card_inter_swap (t : Tetromino) (b : ℤ × ℤ) :
    #(t.swap.cells ∩ blockCells (b.2, b.1)) = #(t.cells ∩ blockCells b) := by
  have hEq : t.swap.cells ∩ blockCells (b.2, b.1) = (t.cells ∩ blockCells b).image Prod.swap := by
    rw [Tetromino.cells_swap, ← image_swap_blockCells,
      Finset.image_inter t.cells (blockCells b) Prod.swap_injective]
  rw [hEq, Finset.card_image_of_injective _ Prod.swap_injective]

private lemma card_inter_minorityBlock_du {dir : TetrominoDir}
    (hdir : dir = .d ∨ dir = .u) {x y : ℤ}
    (ht : (⟨dir, (x, y)⟩ : Tetromino).IsWalkupValid) :
    #((⟨dir, (x, y)⟩ : Tetromino).cells ∩
      blockCells (⟨dir, (x, y)⟩ : Tetromino).minorityBlock) = 1 := by
  rcases hdir with rfl | rfl <;> simp only [Tetromino.IsWalkupValid] at ht <;>
    rcases ht with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    first
    | (have hEq : (⟨.d, (x, y)⟩ : Tetromino).cells ∩
          blockCells (⟨.d, (x, y)⟩ : Tetromino).minorityBlock = {(x + 2, y)} := by
        ext ⟨a, b⟩; simp only [Finset.mem_inter, Tetromino.mem_cells_d, mem_blockCells,
          Tetromino.minorityBlock, Finset.mem_singleton, Prod.mk.injEq]; omega
       rw [hEq, Finset.card_singleton])
    | (have hEq : (⟨.d, (x, y)⟩ : Tetromino).cells ∩
          blockCells (⟨.d, (x, y)⟩ : Tetromino).minorityBlock = {(x, y)} := by
        ext ⟨a, b⟩; simp only [Finset.mem_inter, Tetromino.mem_cells_d, mem_blockCells,
          Tetromino.minorityBlock, Finset.mem_singleton, Prod.mk.injEq]; omega
       rw [hEq, Finset.card_singleton])
    | (have hEq : (⟨.u, (x, y)⟩ : Tetromino).cells ∩
          blockCells (⟨.u, (x, y)⟩ : Tetromino).minorityBlock = {(x + 2, y + 1)} := by
        ext ⟨a, b⟩; simp only [Finset.mem_inter, Tetromino.mem_cells_u, mem_blockCells,
          Tetromino.minorityBlock, Finset.mem_singleton, Prod.mk.injEq]; omega
       rw [hEq, Finset.card_singleton])
    | (have hEq : (⟨.u, (x, y)⟩ : Tetromino).cells ∩
          blockCells (⟨.u, (x, y)⟩ : Tetromino).minorityBlock = {(x, y + 1)} := by
        ext ⟨a, b⟩; simp only [Finset.mem_inter, Tetromino.mem_cells_u, mem_blockCells,
          Tetromino.minorityBlock, Finset.mem_singleton, Prod.mk.injEq]; omega
       rw [hEq, Finset.card_singleton])

/-- Every Walkup-admissible T-tetromino has `1` cell in its `minorityBlock`. -/
theorem Tetromino.IsWalkupValid.card_inter_minorityBlock {t : Tetromino} (ht : t.IsWalkupValid) :
    #(t.cells ∩ blockCells t.minorityBlock) = 1 := by
  rcases t with ⟨dir, ⟨x, y⟩⟩
  cases dir with
  | d => exact card_inter_minorityBlock_du (Or.inl rfl) ht
  | u => exact card_inter_minorityBlock_du (Or.inr rfl) ht
  | r =>
    have hs := card_inter_minorityBlock_du (Or.inl rfl) ((isWalkupValid_swap_iff _).mpr ht)
    rw [← card_inter_swap, ← minorityBlock_swap]; exact hs
  | l =>
    have hs := card_inter_minorityBlock_du (Or.inr rfl) ((isWalkupValid_swap_iff _).mpr ht)
    rw [← card_inter_swap, ← minorityBlock_swap]; exact hs

/-- Every Walkup-admissible T-tetromino is covered by the union of its `majorityBlock` and
`minorityBlock`. -/
theorem Tetromino.IsWalkupValid.cells_subset_majority_union_minority {t : Tetromino}
    (ht : t.IsWalkupValid) :
    t.cells ⊆ blockCells t.majorityBlock ∪ blockCells t.minorityBlock := by
  intro ⟨a, b⟩ hp
  rcases t with ⟨dir, ⟨x, y⟩⟩
  cases dir <;> simp only [IsWalkupValid] at ht <;>
    simp only [mem_cells_d, mem_cells_u, mem_cells_r, mem_cells_l, Finset.mem_union,
      mem_blockCells, majorityBlock, minorityBlock, Prod.mk.injEq] at hp ⊢ <;>
    omega

/-- The `majorityBlock` and `minorityBlock` of a Walkup-admissible T-tetromino are orthogonally
adjacent `2 × 2` blocks. -/
theorem Tetromino.IsWalkupValid.majority_minority_adj {t : Tetromino} (ht : t.IsWalkupValid) :
    |t.majorityBlock.1 - t.minorityBlock.1| + |t.majorityBlock.2 - t.minorityBlock.2| = 1 := by
  rcases t with ⟨dir, ⟨x, y⟩⟩
  cases dir <;> simp only [IsWalkupValid] at ht <;>
    rcases ht with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    simp only [majorityBlock, minorityBlock, abs, max_def] <;> split_ifs <;> omega

/-- Every Walkup-admissible T-tetromino has `3` cells in its `majorityBlock`. -/
theorem Tetromino.IsWalkupValid.card_inter_majorityBlock {t : Tetromino} (ht : t.IsWalkupValid) :
    #(t.cells ∩ blockCells t.majorityBlock) = 3 := by
  have hadj := ht.majority_minority_adj
  have hne : t.majorityBlock.1 ≠ t.minorityBlock.1 ∨ t.majorityBlock.2 ≠ t.minorityBlock.2 := by
    by_contra h
    push Not at h
    simp [h.1, h.2] at hadj
  have hdisj : Disjoint (t.cells ∩ blockCells t.majorityBlock)
      (t.cells ∩ blockCells t.minorityBlock) := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_inter, mem_blockCells] at h1 h2
    rcases hne with hne1 | hne2 <;> omega
  have hunion : (t.cells ∩ blockCells t.majorityBlock) ∪ (t.cells ∩ blockCells t.minorityBlock) =
      t.cells := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr
      ht.cells_subset_majority_union_minority]
  have hcard : #(t.cells ∩ blockCells t.majorityBlock) +
      #(t.cells ∩ blockCells t.minorityBlock) = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, t.card_cells]
  have hmin := ht.card_inter_minorityBlock
  omega

end WalkupAdmissible

end Combinatorics.Grid
