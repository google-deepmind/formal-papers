module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Integer Rectangle Tilings, Primitive Tile Sets, and Asymptotic Tileability

General combinatorial theory of planar integer rectangle tiles on `ℤ × ℤ`, exact rectangle tilings
modeled as `Finpartition B`, closure operations (horizontal/vertical gluing, scaling, and
coordinate transposition), primitive finite rectangle collections with computable decidability and
two-modulus / prime-pair obstructions, and the full equivalence characterizing asymptotic perfect
tileability of all sufficiently large rectangles.

## Main declarations

- `Combinatorics.Grid.RectTile`, `Combinatorics.Grid.RectTile.swap`,
  `Combinatorics.Grid.rectCells`, `Combinatorics.Grid.RectTile.cellsAt`,
  `Combinatorics.Grid.rectBoard`: planar integer rectangle tiles with positive width and height,
  their coordinate transpose, translated lattice footprints, and origin-anchored boards.
- `Finpartition.IsRectTiling`, `Combinatorics.Grid.IsPerfectlyTileableBy`: exact rectangle tilings
  of finite lattice regions and perfect tileability of `W × H` rectangular boards, with
  monotonicity, base-tile, horizontal/vertical gluing, scaling, and transpose-symmetry closure
  properties.
- `Combinatorics.Grid.RectTile.IsPrimitive`, `Combinatorics.Grid.instDecidablePredIsPrimitive`,
  `Combinatorics.Grid.not_isPrimitive_iff_exists_gt_one_dvd`,
  `Combinatorics.Grid.not_isPrimitive_iff_exists_prime_dvd`,
  `Combinatorics.Grid.not_isPrimitive_iff_exists_prime_dvd_le`: primitive finite collections of
  rectangles, computable decidability via subset partitions, and the exact two-modulus and
  bounded prime-pair obstruction characterizations.
- `Combinatorics.Grid.dvd_width_or_dvd_height_of_isPerfectlyTileableBy`: periodic signed-weight
  divisibility obstruction showing that if every tile in `R` has width divisible by `p > 1` or
  height divisible by `q > 1`, then every perfectly tileable `W × H` satisfies `p ∣ W ∨ q ∣ H`.
- `Combinatorics.Grid.exists_forall_gt_isPerfectlyTileableBy_of_isPrimitive`,
  `Combinatorics.Grid.isPrimitive_iff_exists_forall_gt_isPerfectlyTileableBy`: complete
  characterization showing that a finite collection `R` of integer rectangles is primitive iff all
  sufficiently large `W × H` rectangles are perfectly tileable by `R`.

## References

* Johan Wästlund, *Billiards, Checkers, and Quadratic Reciprocity*, arXiv:2401.17135 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

/-! ### Planar Integer Rectangle Tiles and Lattice Footprints -/

namespace Combinatorics.Grid

section RectTileDef

/-- A planar integer rectangle tile with positive natural width and height. -/
@[ext]
structure RectTile where
  /-- Horizontal side length of the rectangle tile. -/
  width : ℕ
  /-- Vertical side length of the rectangle tile. -/
  height : ℕ
  /-- Positivity of the horizontal side length. -/
  width_pos : 0 < width
  /-- Positivity of the vertical side length. -/
  height_pos : 0 < height
  deriving DecidableEq, Repr

/-- Default inhabitant of `RectTile`, given by the `1 × 1` unit square. -/
instance instInhabitedRectTile : Inhabited RectTile :=
  ⟨⟨1, 1, Nat.one_pos, Nat.one_pos⟩⟩

/-- Non-vacuity witness: `RectTile` is nontrivial (e.g. `1 × 1` and `2 × 1` are distinct). -/
instance instNontrivialRectTile : Nontrivial RectTile :=
  ⟨⟨⟨1, 1, Nat.one_pos, Nat.one_pos⟩, ⟨2, 1, by omega, Nat.one_pos⟩, by decide⟩⟩

namespace RectTile

/-- Coordinate transpose of a rectangle tile, exchanging its width and height. -/
def swap (t : RectTile) : RectTile :=
  ⟨t.height, t.width, t.height_pos, t.width_pos⟩

/-- Definitional unfolding of `Combinatorics.Grid.RectTile.swap`. -/
theorem swap_def (t : RectTile) :
    t.swap = ⟨t.height, t.width, t.height_pos, t.width_pos⟩ := rfl

@[simp, grind =]
theorem swap_width (t : RectTile) : t.swap.width = t.height := rfl

@[simp, grind =]
theorem swap_height (t : RectTile) : t.swap.height = t.width := rfl

@[simp, grind =]
theorem swap_swap (t : RectTile) : t.swap.swap = t := by
  ext <;> rfl

/-- Coordinate transposition on `RectTile` is involutive. -/
theorem swap_involutive : Function.Involutive RectTile.swap := swap_swap

/-- Coordinate transposition on `RectTile` is injective. -/
theorem swap_injective : Function.Injective RectTile.swap := swap_involutive.injective

end RectTile

/-- The lattice cell footprint `[v.1, v.1 + w) × [v.2, v.2 + h)` in `ℤ × ℤ` of a `w × h`
rectangle anchored at `v`. -/
def rectCells (v : ℤ × ℤ) (w h : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico v.1 (v.1 + w) ×ˢ Finset.Ico v.2 (v.2 + h)

/-- Definitional unfolding of `Combinatorics.Grid.rectCells`. -/
theorem rectCells_def (v : ℤ × ℤ) (w h : ℕ) :
    rectCells v w h = Finset.Ico v.1 (v.1 + w) ×ˢ Finset.Ico v.2 (v.2 + h) := rfl

@[simp, grind =]
theorem mem_rectCells {v p : ℤ × ℤ} {w h : ℕ} :
    p ∈ rectCells v w h ↔ v.1 ≤ p.1 ∧ p.1 < v.1 + w ∧ v.2 ≤ p.2 ∧ p.2 < v.2 + h := by
  simp only [rectCells_def, Finset.mem_product, Finset.mem_Ico, and_assoc]

@[simp]
theorem card_rectCells (v : ℤ × ℤ) (w h : ℕ) : #(rectCells v w h) = w * h := by
  rw [rectCells_def, Finset.card_product, Int.card_Ico, Int.card_Ico]
  simp only [add_sub_cancel_left, Int.toNat_natCast]

@[simp]
theorem rectCells_zero_left (v : ℤ × ℤ) (h : ℕ) : rectCells v 0 h = ∅ := by
  ext p; simp only [mem_rectCells, Nat.cast_zero, add_zero, Finset.notMem_empty, iff_false]; omega

@[simp]
theorem rectCells_zero_right (v : ℤ × ℤ) (w : ℕ) : rectCells v w 0 = ∅ := by
  ext p; simp only [mem_rectCells, Nat.cast_zero, add_zero, Finset.notMem_empty, iff_false]; omega

/-- A rectangular cell block `rectCells v w h` is nonempty iff both side lengths are positive. -/
theorem rectCells_nonempty_iff {v : ℤ × ℤ} {w h : ℕ} :
    (rectCells v w h).Nonempty ↔ 0 < w ∧ 0 < h := by
  rw [← Finset.card_pos, card_rectCells]
  exact ⟨fun hm ↦ ⟨Nat.pos_of_mul_pos_right hm, Nat.pos_of_mul_pos_left hm⟩,
    fun ⟨hw, hh⟩ ↦ Nat.mul_pos hw hh⟩

/-- The lattice cell footprint of a rectangle tile `t` translated to anchor `v : ℤ × ℤ`. -/
def RectTile.cellsAt (t : RectTile) (v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  rectCells v t.width t.height

/-- Definitional unfolding of `Combinatorics.Grid.RectTile.cellsAt`. -/
theorem RectTile.cellsAt_def (t : RectTile) (v : ℤ × ℤ) :
    t.cellsAt v = rectCells v t.width t.height := rfl

@[simp, grind =]
theorem RectTile.mem_cellsAt {t : RectTile} {v p : ℤ × ℤ} :
    p ∈ t.cellsAt v ↔ v.1 ≤ p.1 ∧ p.1 < v.1 + t.width ∧ v.2 ≤ p.2 ∧ p.2 < v.2 + t.height :=
  mem_rectCells

/-- Every translated rectangle tile occupies a nonempty set of lattice cells. -/
theorem RectTile.cellsAt_nonempty (t : RectTile) (v : ℤ × ℤ) : (t.cellsAt v).Nonempty := by
  have hw := t.width_pos
  have hh := t.height_pos
  exact ⟨v, mem_cellsAt.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩⟩

@[simp]
theorem RectTile.card_cellsAt (t : RectTile) (v : ℤ × ℤ) :
    #(t.cellsAt v) = t.width * t.height :=
  card_rectCells v t.width t.height

/-- The origin-anchored `W × H` rectangular lattice board `[0, W) × [0, H)` in `ℤ × ℤ`. -/
def rectBoard (W H : ℕ) : Finset (ℤ × ℤ) :=
  rectCells (0, 0) W H

/-- Definitional unfolding of `Combinatorics.Grid.rectBoard`. -/
theorem rectBoard_def (W H : ℕ) : rectBoard W H = rectCells (0, 0) W H := rfl

@[simp, grind =]
theorem mem_rectBoard {W H : ℕ} {p : ℤ × ℤ} :
    p ∈ rectBoard W H ↔ 0 ≤ p.1 ∧ p.1 < W ∧ 0 ≤ p.2 ∧ p.2 < H := by
  simp only [rectBoard_def, mem_rectCells, zero_add]

@[simp]
theorem card_rectBoard (W H : ℕ) : #(rectBoard W H) = W * H :=
  card_rectCells (0, 0) W H

@[simp]
theorem rectBoard_zero_left (H : ℕ) : rectBoard 0 H = ∅ :=
  rectCells_zero_left (0, 0) H

@[simp]
theorem rectBoard_zero_right (W : ℕ) : rectBoard W 0 = ∅ :=
  rectCells_zero_right (0, 0) W

/-- Translating a tile `t` to the origin yields `rectBoard t.width t.height`. -/
theorem RectTile.cellsAt_zero (t : RectTile) : t.cellsAt (0, 0) = rectBoard t.width t.height := rfl

end RectTileDef

end Combinatorics.Grid

/-! ### Exact Rectangle Tilings and Closure Properties -/

namespace Finpartition

open Combinatorics.Grid

section RectTilingPred

/-- A finite partition `P` of a finite lattice region `B ⊆ ℤ × ℤ` is an exact rectangle tiling by
`R` if every part of `P` is a lattice translate `t.cellsAt v` of some tile `t ∈ R`. -/
def IsRectTiling (R : Set RectTile) {B : Finset (ℤ × ℤ)} (P : Finpartition B) : Prop :=
  ∀ part ∈ P.parts, ∃ t ∈ R, ∃ v : ℤ × ℤ, part = t.cellsAt v

/-- Definitional unfolding of `Finpartition.IsRectTiling`. -/
theorem isRectTiling_def (R : Set RectTile) {B : Finset (ℤ × ℤ)} (P : Finpartition B) :
    P.IsRectTiling R = ∀ part ∈ P.parts, ∃ t ∈ R, ∃ v : ℤ × ℤ, part = t.cellsAt v := rfl

@[simp, grind =]
theorem isRectTiling_iff {R : Set RectTile} {B : Finset (ℤ × ℤ)} {P : Finpartition B} :
    P.IsRectTiling R ↔ ∀ part ∈ P.parts, ∃ t ∈ R, ∃ v : ℤ × ℤ, part = t.cellsAt v := Iff.rfl

/-- Exact rectangle tilings are monotone in the allowed tile set `R`. -/
theorem IsRectTiling.mono {R₁ R₂ : Set RectTile} (hsub : R₁ ⊆ R₂) {B : Finset (ℤ × ℤ)}
    {P : Finpartition B} (hP : P.IsRectTiling R₁) : P.IsRectTiling R₂ := fun part hpart ↦ by
  rcases hP part hpart with ⟨t, ht, v, rfl⟩
  exact ⟨t, hsub ht, v, rfl⟩

/-- The empty partition of `∅` is vacuously an exact rectangle tiling by any tile set `R`. -/
theorem isRectTiling_empty (R : Set RectTile) :
    (Finpartition.empty (Finset (ℤ × ℤ))).IsRectTiling R := by
  intro part hpart
  simp at hpart

end RectTilingPred

end Finpartition

namespace Combinatorics.Grid

section PerfectTileability

/-- The `W × H` rectangular board `rectBoard W H` is perfectly tileable by `R` if it admits a
`Finpartition` whose blocks are lattice translates of tiles in `R`. -/
def IsPerfectlyTileableBy (R : Set RectTile) (W H : ℕ) : Prop :=
  ∃ P : Finpartition (rectBoard W H), P.IsRectTiling R

/-- Definitional unfolding of `Combinatorics.Grid.IsPerfectlyTileableBy`. -/
theorem isPerfectlyTileableBy_def (R : Set RectTile) (W H : ℕ) :
    IsPerfectlyTileableBy R W H =
      ∃ P : Finpartition (rectBoard W H), P.IsRectTiling R := rfl

@[simp, grind =]
theorem isPerfectlyTileableBy_iff {R : Set RectTile} {W H : ℕ} :
    IsPerfectlyTileableBy R W H ↔ ∃ P : Finpartition (rectBoard W H), P.IsRectTiling R := Iff.rfl

/-- Perfect tileability is monotone in the allowed tile set `R`. -/
theorem IsPerfectlyTileableBy.mono {R₁ R₂ : Set RectTile} (hsub : R₁ ⊆ R₂) {W H : ℕ}
    (h : IsPerfectlyTileableBy R₁ W H) : IsPerfectlyTileableBy R₂ W H := by
  rcases h with ⟨P, hP⟩
  exact ⟨P, hP.mono hsub⟩

/-- Degenerate `0 × H` rectangles are vacuously perfectly tileable by any tile set `R`. -/
theorem isPerfectlyTileableBy_zero_left (R : Set RectTile) (H : ℕ) :
    IsPerfectlyTileableBy R 0 H :=
  ⟨(Finpartition.empty (Finset (ℤ × ℤ))).copy (rectBoard_zero_left H).symm,
    fun part hpart ↦ by simp at hpart⟩

/-- Degenerate `W × 0` rectangles are vacuously perfectly tileable by any tile set `R`. -/
theorem isPerfectlyTileableBy_zero_right (R : Set RectTile) (W : ℕ) :
    IsPerfectlyTileableBy R W 0 :=
  ⟨(Finpartition.empty (Finset (ℤ × ℤ))).copy (rectBoard_zero_right W).symm,
    fun part hpart ↦ by simp at hpart⟩

/-- Every single tile `t ∈ R` perfectly tiles its own `t.width × t.height` rectangle. -/
theorem isPerfectlyTileableBy_of_mem {R : Set RectTile} {t : RectTile} (ht : t ∈ R) :
    IsPerfectlyTileableBy R t.width t.height := by
  have hne : rectBoard t.width t.height ≠ ⊥ := by
    change rectBoard t.width t.height ≠ ∅
    rw [Finset.ne_empty_iff_nonempty]
    exact t.cellsAt_nonempty (0, 0)
  refine ⟨Finpartition.indiscrete hne, fun part hpart ↦ ?_⟩
  rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hpart
  exact ⟨t, ht, (0, 0), hpart⟩

private def mapFinpartition {f : ℤ × ℤ → ℤ × ℤ} (hf : Function.Injective f)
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
    have hq : q₁ = q₂ := hf hEq.symm
    have hPartEq : A₀ = C₀ := P.eq_of_mem_parts hA₀ hC₀ hq₁ (hq ▸ hq₂)
    exact hAC (by rw [hPartEq])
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
    have hne : (A.image f).Nonempty := (P.nonempty_of_mem_parts hA).image f
    exact hne.ne_empty hAempty

private def disjUnionFinpartition {B₁ B₂ : Finset (ℤ × ℤ)} (hdisj : Disjoint B₁ B₂)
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
  sup_parts := by
    rw [Finset.sup_union, P₁.sup_parts, P₂.sup_parts]
  bot_notMem := by
    rw [Finset.mem_union, not_or]
    exact ⟨P₁.bot_notMem, P₂.bot_notMem⟩

private lemma image_shift_cellsAt (dx dy : ℤ) (t : RectTile) (v : ℤ × ℤ) :
    (t.cellsAt v).image (fun p : ℤ × ℤ ↦ (p.1 + dx, p.2 + dy)) =
      t.cellsAt (v.1 + dx, v.2 + dy) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_image, RectTile.mem_cellsAt, Prod.exists, Prod.mk.injEq]
  refine ⟨?_, fun ⟨h1, h2, h3, h4⟩ ↦
    ⟨x - dx, y - dy, ⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩⟩
  rintro ⟨x₀, y₀, ⟨h1, h2, h3, h4⟩, hx, hy⟩
  omega

private lemma image_shift_rectBoard (dx dy : ℤ) (W H : ℕ) :
    (rectBoard W H).image (fun p : ℤ × ℤ ↦ (p.1 + dx, p.2 + dy)) = rectCells (dx, dy) W H := by
  ext ⟨x, y⟩
  simp only [Finset.mem_image, mem_rectBoard, mem_rectCells, Prod.exists, Prod.mk.injEq]
  refine ⟨?_, fun ⟨h1, h2, h3, h4⟩ ↦
    ⟨x - dx, y - dy, ⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩⟩
  rintro ⟨x₀, y₀, ⟨h1, h2, h3, h4⟩, hx, hy⟩
  omega

private lemma image_swap_cellsAt (t : RectTile) (v : ℤ × ℤ) :
    (t.cellsAt v).image Prod.swap = t.swap.cellsAt v.swap := by
  ext ⟨x, y⟩
  simp only [Finset.mem_image, RectTile.mem_cellsAt, RectTile.swap_width, RectTile.swap_height,
    Prod.fst_swap, Prod.snd_swap, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  refine ⟨?_, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨y, x, ⟨h3, h4, h1, h2⟩, rfl, rfl⟩⟩
  rintro ⟨x₀, y₀, ⟨h1, h2, h3, h4⟩, rfl, rfl⟩
  exact ⟨h3, h4, h1, h2⟩

private lemma image_swap_rectBoard (W H : ℕ) :
    (rectBoard W H).image Prod.swap = rectBoard H W := by
  ext ⟨x, y⟩
  simp only [Finset.mem_image, mem_rectBoard, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  refine ⟨?_, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨y, x, ⟨h3, h4, h1, h2⟩, rfl, rfl⟩⟩
  rintro ⟨x₀, y₀, ⟨h1, h2, h3, h4⟩, rfl, rfl⟩
  exact ⟨h3, h4, h1, h2⟩

private lemma isPerfectlyTileableBy_swap_of {R : Set RectTile} {W H : ℕ}
    (h : IsPerfectlyTileableBy R W H) : IsPerfectlyTileableBy (RectTile.swap '' R) H W := by
  rcases h with ⟨P, hP⟩
  refine ⟨(mapFinpartition Prod.swap_injective P).copy (image_swap_rectBoard W H),
    fun part hpart ↦ ?_⟩
  change part ∈ P.parts.image (Finset.image Prod.swap) at hpart
  rcases Finset.mem_image.mp hpart with ⟨part₀, hpart₀, rfl⟩
  rcases hP part₀ hpart₀ with ⟨t, ht, v, rfl⟩
  exact ⟨t.swap, ⟨t, ht, rfl⟩, v.swap, image_swap_cellsAt t v⟩

/-- Transpose symmetry: `RectTile.swap '' R` perfectly tiles `H × W` iff `R` perfectly tiles
`W × H`. -/
theorem isPerfectlyTileableBy_swap_iff {R : Set RectTile} {W H : ℕ} :
    IsPerfectlyTileableBy (RectTile.swap '' R) H W ↔ IsPerfectlyTileableBy R W H := by
  refine ⟨fun h ↦ ?_, isPerfectlyTileableBy_swap_of⟩
  have h' := isPerfectlyTileableBy_swap_of h
  have hEq : RectTile.swap '' (RectTile.swap '' R) = R := by
    ext t
    simp only [Set.mem_image]
    refine ⟨?_, fun ht ↦ ⟨t.swap, ⟨t, ht, rfl⟩, t.swap_swap⟩⟩
    rintro ⟨_, ⟨s, hs, rfl⟩, hst⟩
    rw [RectTile.swap_swap] at hst
    exact hst ▸ hs
  rwa [hEq] at h'

/-- Horizontal gluing: if `R` perfectly tiles `W₁ × H` and `W₂ × H`, then `R` perfectly tiles
`(W₁ + W₂) × H`. -/
theorem IsPerfectlyTileableBy.add_width {R : Set RectTile} {W₁ W₂ H : ℕ}
    (h₁ : IsPerfectlyTileableBy R W₁ H) (h₂ : IsPerfectlyTileableBy R W₂ H) :
    IsPerfectlyTileableBy R (W₁ + W₂) H := by
  rcases h₁ with ⟨P₁, hP₁⟩
  rcases h₂ with ⟨P₂, hP₂⟩
  let f : ℤ × ℤ → ℤ × ℤ := fun p ↦ (p.1 + (W₁ : ℤ), p.2 + 0)
  have hf : Function.Injective f := fun p q h ↦ by
    rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (by omega) (by omega)
  let P₂' : Finpartition ((rectBoard W₂ H).image f) := mapFinpartition hf P₂
  have hdisj : Disjoint (rectBoard W₁ H) ((rectBoard W₂ H).image f) := by
    rw [image_shift_rectBoard, Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [mem_rectBoard] at hp₁; rw [mem_rectCells] at hp₂; omega
  have hunion : rectBoard W₁ H ∪ (rectBoard W₂ H).image f = rectBoard (W₁ + W₂) H := by
    rw [image_shift_rectBoard]
    ext p
    simp only [Finset.mem_union, mem_rectBoard, mem_rectCells, Nat.cast_add]
    omega
  refine ⟨(disjUnionFinpartition hdisj P₁ P₂').copy hunion, fun part hpart ↦ ?_⟩
  change part ∈ P₁.parts ∪ P₂'.parts at hpart
  rcases Finset.mem_union.mp hpart with hp₁ | hp₂
  · exact hP₁ part hp₁
  · rcases Finset.mem_image.mp hp₂ with ⟨part₀, hpart₀, rfl⟩
    rcases hP₂ part₀ hpart₀ with ⟨t, ht, v, rfl⟩
    exact ⟨t, ht, (v.1 + W₁, v.2 + 0), image_shift_cellsAt (W₁ : ℤ) 0 t v⟩

/-- Vertical gluing: if `R` perfectly tiles `W × H₁` and `W × H₂`, then `R` perfectly tiles
`W × (H₁ + H₂)`. -/
theorem IsPerfectlyTileableBy.add_height {R : Set RectTile} {W H₁ H₂ : ℕ}
    (h₁ : IsPerfectlyTileableBy R W H₁) (h₂ : IsPerfectlyTileableBy R W H₂) :
    IsPerfectlyTileableBy R W (H₁ + H₂) :=
  isPerfectlyTileableBy_swap_iff.mp
    ((isPerfectlyTileableBy_swap_iff.mpr h₁).add_width (isPerfectlyTileableBy_swap_iff.mpr h₂))

/-- Horizontal scaling: if `R` perfectly tiles `W × H`, then `R` perfectly tiles `(k * W) × H` for
every `k : ℕ`. -/
theorem IsPerfectlyTileableBy.mul_width {R : Set RectTile} {W H : ℕ}
    (h : IsPerfectlyTileableBy R W H) (k : ℕ) : IsPerfectlyTileableBy R (k * W) H := by
  induction k with
  | zero => simpa using isPerfectlyTileableBy_zero_left R H
  | succ k ih =>
    rw [Nat.succ_mul]
    exact ih.add_width h

/-- Vertical scaling: if `R` perfectly tiles `W × H`, then `R` perfectly tiles `W × (k * H)` for
every `k : ℕ`. -/
theorem IsPerfectlyTileableBy.mul_height {R : Set RectTile} {W H : ℕ}
    (h : IsPerfectlyTileableBy R W H) (k : ℕ) : IsPerfectlyTileableBy R W (k * H) := by
  induction k with
  | zero => simpa using isPerfectlyTileableBy_zero_right R W
  | succ k ih =>
    rw [Nat.succ_mul]
    exact ih.add_height h

end PerfectTileability

/-! ### Primitive Collections of Rectangles and Algorithmic Decidability -/

section PrimitiveCollections

/-- A finite collection `R` of integer rectangle tiles is primitive if for every bipartition
`R = A ⊔ B` (allowing `A` or `B` to be empty), either the horizontal side lengths in `A` have
greatest common divisor `1` or the vertical side lengths in `B` have greatest common divisor `1`. -/
def RectTile.IsPrimitive (R : Finset RectTile) : Prop :=
  ∀ A B : Finset RectTile, Disjoint A B → A ∪ B = R →
    A.gcd RectTile.width = 1 ∨ B.gcd RectTile.height = 1

/-- Definitional unfolding of `Combinatorics.Grid.RectTile.IsPrimitive`. -/
theorem RectTile.isPrimitive_def (R : Finset RectTile) :
    RectTile.IsPrimitive R = ∀ A B : Finset RectTile, Disjoint A B → A ∪ B = R →
      A.gcd RectTile.width = 1 ∨ B.gcd RectTile.height = 1 := rfl

@[simp, grind =]
theorem RectTile.isPrimitive_iff {R : Finset RectTile} :
    RectTile.IsPrimitive R ↔ ∀ A B : Finset RectTile, Disjoint A B → A ∪ B = R →
      A.gcd RectTile.width = 1 ∨ B.gcd RectTile.height = 1 := Iff.rfl

/-- Equivalent characterization of `RectTile.IsPrimitive` quantifying only over subsets
`A ∈ R.powerset` with complement `R \ A`. -/
theorem isPrimitive_iff_forall_powerset {R : Finset RectTile} :
    RectTile.IsPrimitive R ↔ ∀ A ∈ R.powerset,
      A.gcd RectTile.width = 1 ∨ (R \ A).gcd RectTile.height = 1 := by
  refine ⟨fun h A hA ↦ h A (R \ A) disjoint_sdiff_self_right
    (Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hA)), fun h A B hdisj hAB ↦ ?_⟩
  have hsub : A ⊆ R := hAB ▸ Finset.subset_union_left
  have hB : B = R \ A := by
    rw [← hAB, Finset.union_sdiff_cancel_left hdisj]
  rw [hB]
  exact h A (Finset.mem_powerset.mpr hsub)

/-- Computable decidability of `RectTile.IsPrimitive` via finite subset search over `R.powerset`. -/
instance instDecidablePredIsPrimitive : DecidablePred RectTile.IsPrimitive :=
  fun _ ↦ decidable_of_iff _ isPrimitive_iff_forall_powerset.symm

/-- Every primitive collection of rectangles has width gcd equal to `1`. -/
theorem RectTile.IsPrimitive.gcd_width_eq_one {R : Finset RectTile} (hR : RectTile.IsPrimitive R) :
    R.gcd RectTile.width = 1 := by
  rcases hR R ∅ (Finset.disjoint_empty_right R) (Finset.union_empty R) with hw | hh
  · exact hw
  · simp at hh

/-- Every primitive collection of rectangles has height gcd equal to `1`. -/
theorem RectTile.IsPrimitive.gcd_height_eq_one {R : Finset RectTile} (hR : RectTile.IsPrimitive R) :
    R.gcd RectTile.height = 1 := by
  rcases hR ∅ R (Finset.disjoint_empty_left R) (Finset.empty_union R) with hw | hh
  · simp at hw
  · exact hh

/-- Every primitive collection of rectangles is nonempty. -/
theorem RectTile.IsPrimitive.nonempty {R : Finset RectTile} (hR : RectTile.IsPrimitive R) :
    R.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hw := hR.gcd_width_eq_one
  simp [h] at hw

/-- Primitivity is upward-closed under inclusion of finite tile collections. -/
theorem RectTile.IsPrimitive.mono {R₁ R₂ : Finset RectTile} (hsub : R₁ ⊆ R₂)
    (hR₁ : RectTile.IsPrimitive R₁) : RectTile.IsPrimitive R₂ := by
  intro A B hdisj hAB
  have hdisj' : Disjoint (A ∩ R₁) (B ∩ R₁) :=
    hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
  have hunion' : (A ∩ R₁) ∪ (B ∩ R₁) = R₁ := by
    rw [← Finset.union_inter_distrib_right, hAB, Finset.inter_eq_right.mpr hsub]
  rcases hR₁ (A ∩ R₁) (B ∩ R₁) hdisj' hunion' with hw | hh
  · left
    exact Nat.eq_one_of_dvd_one (hw ▸ Finset.gcd_mono Finset.inter_subset_left)
  · right
    exact Nat.eq_one_of_dvd_one (hh ▸ Finset.gcd_mono Finset.inter_subset_left)

/-- Transpose symmetry of primitivity: `R.image RectTile.swap` is primitive iff `R` is primitive. -/
theorem isPrimitive_image_swap_iff {R : Finset RectTile} :
    RectTile.IsPrimitive (R.image RectTile.swap) ↔ RectTile.IsPrimitive R := by
  have himg : ∀ S : Finset RectTile,
      (S.image RectTile.swap).gcd RectTile.width = S.gcd RectTile.height ∧
      (S.image RectTile.swap).gcd RectTile.height = S.gcd RectTile.width := fun S ↦ by
    constructor
    · rw [Finset.gcd_image]; exact Finset.gcd_congr rfl fun _ _ ↦ rfl
    · rw [Finset.gcd_image]; exact Finset.gcd_congr rfl fun _ _ ↦ rfl
  have hdisj_img : ∀ {X Y : Finset RectTile}, Disjoint X Y →
      Disjoint (X.image RectTile.swap) (Y.image RectTile.swap) := by
    intro X Y hXY
    rw [Finset.disjoint_left]
    intro t htX htY
    rcases Finset.mem_image.mp htX with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp htY with ⟨b, hb, hEq⟩
    exact Finset.disjoint_left.mp hXY ha (RectTile.swap_injective hEq ▸ hb)
  refine ⟨fun h A B hdisj hAB ↦ ?_, fun h A B hdisj hAB ↦ ?_⟩
  · have hdisj' : Disjoint (B.image RectTile.swap) (A.image RectTile.swap) := hdisj_img hdisj.symm
    have hAB' : B.image RectTile.swap ∪ A.image RectTile.swap = R.image RectTile.swap := by
      rw [← Finset.image_union, Finset.union_comm, hAB]
    rcases h (B.image RectTile.swap) (A.image RectTile.swap) hdisj' hAB' with hw | hh
    · exact Or.inr ((himg B).1 ▸ hw)
    · exact Or.inl ((himg A).2 ▸ hh)
  · let A' := B.image RectTile.swap
    let B' := A.image RectTile.swap
    have hinv : ∀ S : Finset RectTile, (S.image RectTile.swap).image RectTile.swap = S := fun S ↦ by
      rw [Finset.image_image]
      simpa using Finset.image_congr (f := RectTile.swap ∘ RectTile.swap) (g := id)
        fun t _ ↦ t.swap_swap
    have hdisj' : Disjoint A' B' := hdisj_img hdisj.symm
    have hAB' : A' ∪ B' = R := by
      rw [← Finset.image_union, Finset.union_comm, hAB, hinv]
    rcases h A' B' hdisj' hAB' with hw | hh
    · exact Or.inr ((himg B).1 ▸ hw)
    · exact Or.inl ((himg A).2 ▸ hh)

/-- Two-modulus obstruction characterization: a finite collection `R` fails to be primitive iff
there exist integers `p > 1` and `q > 1` such that every tile in `R` has width divisible by `p`
or height divisible by `q`. -/
theorem not_isPrimitive_iff_exists_gt_one_dvd {R : Finset RectTile} :
    ¬ RectTile.IsPrimitive R ↔ ∃ p > 1, ∃ q > 1, ∀ t ∈ R, p ∣ t.width ∨ q ∣ t.height := by
  constructor
  · intro hnot
    rw [RectTile.isPrimitive_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨A, B, hdisj, hAB, hAw, hBh⟩
    let p : ℕ := if A.gcd RectTile.width = 0 then 2 else A.gcd RectTile.width
    let q : ℕ := if B.gcd RectTile.height = 0 then 2 else B.gcd RectTile.height
    have hp : 1 < p := by dsimp [p]; split_ifs with h0 <;> omega
    have hq : 1 < q := by dsimp [q]; split_ifs with h0 <;> omega
    refine ⟨p, hp, q, hq, fun t ht ↦ ?_⟩
    rw [← hAB, Finset.mem_union] at ht
    rcases ht with htA | htB
    · left
      have hne : A.gcd RectTile.width ≠ 0 := by
        intro h0
        have := Finset.gcd_eq_zero_iff.mp h0 t htA
        have := t.width_pos; omega
      simpa [p, hne] using Finset.gcd_dvd (f := RectTile.width) htA
    · right
      have hne : B.gcd RectTile.height ≠ 0 := by
        intro h0
        have := Finset.gcd_eq_zero_iff.mp h0 t htB
        have := t.height_pos; omega
      simpa [q, hne] using Finset.gcd_dvd (f := RectTile.height) htB
  · rintro ⟨p, hp, q, hq, hdiv⟩ hprim
    let A := R.filter fun t ↦ p ∣ t.width
    let B := R.filter fun t ↦ ¬ p ∣ t.width
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hAB : A ∪ B = R := Finset.filter_union_filter_not_eq (fun t ↦ p ∣ t.width) R
    rcases hprim A B hdisj hAB with hAw | hBh
    · have hp_dvd : p ∣ A.gcd RectTile.width :=
        Finset.dvd_gcd fun t ht ↦ (Finset.mem_filter.mp ht).2
      rw [hAw] at hp_dvd
      exact Nat.ne_of_gt hp (Nat.eq_one_of_dvd_one hp_dvd)
    · have hq_dvd : q ∣ B.gcd RectTile.height := Finset.dvd_gcd fun t ht ↦ by
        rcases Finset.mem_filter.mp ht with ⟨htR, hnotp⟩
        exact (hdiv t htR).resolve_left hnotp
      rw [hBh] at hq_dvd
      exact Nat.ne_of_gt hq (Nat.eq_one_of_dvd_one hq_dvd)

/-- Prime-pair obstruction characterization: a finite collection `R` fails to be primitive iff there
exist primes `p` and `q` such that every tile in `R` has width divisible by `p` or height divisible
by `q`. -/
theorem not_isPrimitive_iff_exists_prime_dvd {R : Finset RectTile} :
    ¬ RectTile.IsPrimitive R ↔ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
      ∀ t ∈ R, p ∣ t.width ∨ q ∣ t.height := by
  rw [not_isPrimitive_iff_exists_gt_one_dvd]
  constructor
  · rintro ⟨p, hp, q, hq, hdiv⟩
    refine ⟨p.minFac, q.minFac, Nat.minFac_prime (by omega), Nat.minFac_prime (by omega),
      fun t ht ↦ ?_⟩
    rcases hdiv t ht with hpw | hqh
    · exact Or.inl ((Nat.minFac_dvd p).trans hpw)
    · exact Or.inr ((Nat.minFac_dvd q).trans hqh)
  · rintro ⟨p, q, hp, hq, hdiv⟩
    exact ⟨p, hp.one_lt, q, hq.one_lt, hdiv⟩

/-- Bounded prime-pair obstruction characterization: obstructing primes `p, q` may always be chosen
within `p ≤ max 2 (R.sup RectTile.width)` and `q ≤ max 2 (R.sup RectTile.height)`. -/
theorem not_isPrimitive_iff_exists_prime_dvd_le {R : Finset RectTile} :
    ¬ RectTile.IsPrimitive R ↔ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
      p ≤ max 2 (R.sup RectTile.width) ∧ q ≤ max 2 (R.sup RectTile.height) ∧
      ∀ t ∈ R, p ∣ t.width ∨ q ∣ t.height := by
  constructor
  · intro hnot
    rcases not_isPrimitive_iff_exists_prime_dvd.mp hnot with ⟨p, q, hp, hq, hdiv⟩
    let p' : ℕ := if ∃ t ∈ R, p ∣ t.width then p else 2
    let q' : ℕ := if ∃ t ∈ R, q ∣ t.height then q else 2
    have hp'_prime : Nat.Prime p' := by dsimp [p']; split_ifs <;> [exact hp; exact Nat.prime_two]
    have hq'_prime : Nat.Prime q' := by dsimp [q']; split_ifs <;> [exact hq; exact Nat.prime_two]
    have hp'_le : p' ≤ max 2 (R.sup RectTile.width) := by
      dsimp [p']
      split_ifs with h
      · rcases h with ⟨t, htR, hpt⟩
        exact le_trans (Nat.le_of_dvd t.width_pos hpt)
          (le_trans (Finset.le_sup (f := RectTile.width) htR) (le_max_right _ _))
      · exact le_max_left _ _
    have hq'_le : q' ≤ max 2 (R.sup RectTile.height) := by
      dsimp [q']
      split_ifs with h
      · rcases h with ⟨t, htR, hqt⟩
        exact le_trans (Nat.le_of_dvd t.height_pos hqt)
          (le_trans (Finset.le_sup (f := RectTile.height) htR) (le_max_right _ _))
      · exact le_max_left _ _
    refine ⟨p', q', hp'_prime, hq'_prime, hp'_le, hq'_le, fun t htR ↦ ?_⟩
    rcases hdiv t htR with hpt | hqt
    · left; simpa [p', show ∃ s ∈ R, p ∣ s.width from ⟨t, htR, hpt⟩] using hpt
    · right; simpa [q', show ∃ s ∈ R, q ∣ s.height from ⟨t, htR, hqt⟩] using hqt
  · rintro ⟨p, q, hp, hq, _, _, hdiv⟩
    exact not_isPrimitive_iff_exists_prime_dvd.mpr ⟨p, q, hp, hq, hdiv⟩

end PrimitiveCollections

/-! ### Periodic Signed-Weight Obstruction -/

section PeriodicObstruction

private def modWeight (p : ℕ) (x : ℤ) : ℤ :=
  if x % (p : ℤ) = 0 then (p : ℤ) - 1 else -1

private lemma sum_Ico_add_nat (f : ℤ → ℤ) (x₀ : ℤ) (n : ℕ) :
    ∑ x ∈ Finset.Ico x₀ (x₀ + (n : ℤ)), f x = ∑ k ∈ Finset.range n, f (x₀ + (k : ℤ)) := by
  symm
  refine Finset.sum_bij (fun k _ ↦ x₀ + (k : ℤ))
    (fun k hk ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun x hx ↦ ?_)
    (fun _ _ ↦ rfl)
  rcases Finset.mem_Ico.mp hx with ⟨h1, h2⟩
  exact ⟨(x - x₀).toNat, Finset.mem_range.mpr (by omega), by omega⟩

private lemma sum_modWeight_Ico_step {p : ℕ} (hp : 0 < p) (x₀ : ℤ) :
    ∑ x ∈ Finset.Ico x₀ (x₀ + (p : ℤ)), modWeight p x = 0 := by
  rw [sum_Ico_add_nat]
  have hpz : (0 : ℤ) < (p : ℤ) := by omega
  have hrem_nn : 0 ≤ x₀ % (p : ℤ) := Int.emod_nonneg x₀ (ne_of_gt hpz)
  have hrem_lt : x₀ % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos x₀ hpz
  let r : ℕ := (x₀ % (p : ℤ)).toNat
  have hr_eq : (r : ℤ) = x₀ % (p : ℤ) := Int.toNat_of_nonneg hrem_nn
  have hr_lt : r < p := by omega
  let k₀ : ℕ := if r = 0 then 0 else p - r
  have hk₀_lt : k₀ < p := by dsimp [k₀]; split_ifs <;> omega
  have hmod_iff : ∀ k ∈ Finset.range p, (x₀ + (k : ℤ)) % (p : ℤ) = 0 ↔ k = k₀ := by
    intro k hk
    have hk_lt : k < p := Finset.mem_range.mp hk
    have hk_mod : (k : ℤ) % (p : ℤ) = (k : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [Int.add_emod, ← hr_eq, hk_mod]
    dsimp [k₀]
    split_ifs with hr0
    · rw [hr0, Nat.cast_zero, zero_add, hk_mod]; omega
    · constructor
      · intro h0
        have hlt2 : (r : ℤ) + (k : ℤ) < 2 * (p : ℤ) := by omega
        have hpos : 0 < (r : ℤ) + (k : ℤ) := by omega
        rcases Int.dvd_of_emod_eq_zero h0 with ⟨m, hm⟩
        have hm1 : m = 1 := by nlinarith
        subst hm1; omega
      · intro hkEq
        rw [hkEq, show (r : ℤ) + ((p - r : ℕ) : ℤ) = (p : ℤ) by omega, Int.emod_self]
  have hcongr : ∑ k ∈ Finset.range p, modWeight p (x₀ + (k : ℤ)) =
      ∑ k ∈ Finset.range p, (if k = k₀ then (p : ℤ) - 1 else -1) :=
    Finset.sum_congr rfl fun k hk ↦ by simp only [modWeight, hmod_iff k hk]
  rw [hcongr, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk₀_lt)]
  simp only [↓reduceIte]
  have herase : ∑ k ∈ (Finset.range p).erase k₀,
      (if k = k₀ then (p : ℤ) - 1 else (-1 : ℤ)) =
      ∑ _ ∈ (Finset.range p).erase k₀, (-1 : ℤ) :=
    Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
  rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hk₀_lt),
    Finset.card_range, nsmul_eq_mul]
  omega

private lemma sum_Ico_split (f : ℤ → ℤ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ x ∈ Finset.Ico a c, f x =
      ∑ x ∈ Finset.Ico a b, f x + ∑ x ∈ Finset.Ico b c, f x := by
  have hunion : Finset.Ico a b ∪ Finset.Ico b c = Finset.Ico a c := by
    ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico a b) (Finset.Ico b c) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    rw [Finset.mem_Ico] at h1 h2; omega
  rw [← hunion, Finset.sum_union hdisj]

private lemma sum_modWeight_Ico_mul {p : ℕ} (hp : 0 < p) (x₀ : ℤ) (m : ℕ) :
    ∑ x ∈ Finset.Ico x₀ (x₀ + ((m * p : ℕ) : ℤ)), modWeight p x = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : x₀ + (((m + 1) * p : ℕ) : ℤ) =
        (x₀ + ((m * p : ℕ) : ℤ)) + (p : ℤ) := by push_cast; ring
    rw [hsplit, sum_Ico_split (modWeight p) (b := x₀ + ((m * p : ℕ) : ℤ)) (by omega) (by omega),
      ih, sum_modWeight_Ico_step hp, zero_add]

private lemma sum_modWeight_Ico_of_dvd {p m : ℕ} (hp : 0 < p) (hdiv : p ∣ m) (x₀ : ℤ) :
    ∑ x ∈ Finset.Ico x₀ (x₀ + (m : ℤ)), modWeight p x = 0 := by
  rcases hdiv with ⟨k, rfl⟩
  rw [Nat.mul_comm]
  exact sum_modWeight_Ico_mul hp x₀ k

private lemma sum_modWeight_Ico_zero_pos {p W : ℕ} (hp : 0 < p) (hndiv : ¬ p ∣ W) :
    0 < ∑ x ∈ Finset.Ico (0 : ℤ) (W : ℤ), modWeight p x := by
  set q := W / p
  set r := W % p
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ hndiv (Nat.dvd_of_mod_eq_zero h0)
  have hr_lt : r < p := Nat.mod_lt W hp
  have hW_int : (W : ℤ) = ((q * p : ℕ) : ℤ) + (r : ℤ) := by
    have hW : W = q * p + r := by rw [Nat.mul_comm]; exact (Nat.div_add_mod W p).symm
    rw [hW]; push_cast; ring
  have hfirst : ∑ x ∈ Finset.Ico (0 : ℤ) ((q * p : ℕ) : ℤ), modWeight p x = 0 := by
    simpa only [zero_add] using sum_modWeight_Ico_mul hp 0 q
  rw [hW_int, sum_Ico_split (modWeight p) (b := ((q * p : ℕ) : ℤ)) (by omega) (by omega),
    hfirst, zero_add, sum_Ico_add_nat]
  have hcongr : ∑ k ∈ Finset.range r, modWeight p (((q * p : ℕ) : ℤ) + (k : ℤ)) =
      ∑ k ∈ Finset.range r, (if k = 0 then (p : ℤ) - 1 else -1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < r := Finset.mem_range.mp hk
    have hmod : (((q * p : ℕ) : ℤ) + (k : ℤ)) % (p : ℤ) = (k : ℤ) := by
      rw [Nat.cast_mul, Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod,
        Int.emod_eq_of_lt (by omega) (by omega)]
    simp only [modWeight, hmod, Nat.cast_eq_zero]
  rw [hcongr, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hr_pos)]
  simp only [↓reduceIte]
  have herase : ∑ k ∈ (Finset.range r).erase 0, (if k = 0 then (p : ℤ) - 1 else (-1 : ℤ)) =
      ∑ _ ∈ (Finset.range r).erase 0, (-1 : ℤ) :=
    Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
  rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hr_pos),
    Finset.card_range, nsmul_eq_mul]
  omega

/-- Periodic signed-weight divisibility obstruction: if integers `p > 1` and `q > 1` satisfy
`p ∣ t.width ∨ q ∣ t.height` for every tile `t ∈ R`, then every rectangle `W × H` perfectly
tileable by `R` satisfies `p ∣ W ∨ q ∣ H`. -/
theorem dvd_width_or_dvd_height_of_isPerfectlyTileableBy {R : Set RectTile} {p q W H : ℕ}
    (hp : 1 < p) (hq : 1 < q) (hR : ∀ t ∈ R, p ∣ t.width ∨ q ∣ t.height)
    (htile : IsPerfectlyTileableBy R W H) : p ∣ W ∨ q ∣ H := by
  by_contra hnot
  rw [not_or] at hnot
  rcases hnot with ⟨hndivW, hndivH⟩
  rcases htile with ⟨P, hP⟩
  let w : ℤ × ℤ → ℤ := fun u ↦ modWeight p u.1 * modWeight q u.2
  have hsum_zero : ∑ u ∈ rectBoard W H, w u = 0 := by
    have hbi : P.parts.biUnion id = rectBoard W H := by
      rw [← Finset.sup_eq_biUnion, P.sup_parts]
    rw [← hbi, Finset.sum_biUnion (Finset.supIndep_iff_pairwiseDisjoint.mp P.supIndep)]
    refine Finset.sum_eq_zero fun part hpart ↦ ?_
    rcases hP part hpart with ⟨t, ht, v, rfl⟩
    simp only [id_eq, RectTile.cellsAt_def, rectCells_def, w, Finset.sum_product,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rcases hR t ht with hpw | hqh
    · rw [sum_modWeight_Ico_of_dvd (by omega) hpw v.1, zero_mul]
    · rw [sum_modWeight_Ico_of_dvd (by omega) hqh v.2, mul_zero]
  have hsum_pos : 0 < ∑ u ∈ rectBoard W H, w u := by
    simp only [rectBoard_def, rectCells_def, zero_add, w, Finset.sum_product,
      ← Finset.mul_sum, ← Finset.sum_mul]
    exact Int.mul_pos (sum_modWeight_Ico_zero_pos (by omega) hndivW)
      (sum_modWeight_Ico_zero_pos (by omega) hndivH)
  omega

end PeriodicObstruction

/-! ### Asymptotic Perfect Tileability Characterization -/

section AsymptoticTileability

private lemma exists_addSubmonoid_diff_eq_gcd (S : Finset ℕ) :
    ∃ a b : ℕ, a ∈ AddSubmonoid.closure (S : Set ℕ) ∧
      b ∈ AddSubmonoid.closure (S : Set ℕ) ∧ b + S.gcd id = a := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, 0, zero_mem _, zero_mem _, by simp⟩
  | @insert x s hxs ih =>
    rcases ih with ⟨a, b, ha, hb, hab⟩
    have hsub : AddSubmonoid.closure (s : Set ℕ) ≤
        AddSubmonoid.closure ((insert x s : Finset ℕ) : Set ℕ) :=
      AddSubmonoid.closure_mono (by intro y hy; exact Finset.mem_insert_of_mem hy)
    have hx : x ∈ AddSubmonoid.closure ((insert x s : Finset ℕ) : Set ℕ) :=
      AddSubmonoid.subset_closure (Finset.mem_insert_self x s)
    have ha' := hsub ha
    have hb' := hsub hb
    set d := s.gcd id
    set u := Nat.gcdA x d
    set v := Nat.gcdB x d
    let u₁ : ℕ := u.toNat
    let u₂ : ℕ := (-u).toNat
    let v₁ : ℕ := v.toNat
    let v₂ : ℕ := (-v).toNat
    have hu : u = (u₁ : ℤ) - (u₂ : ℤ) := by dsimp [u₁, u₂]; omega
    have hv : v = (v₁ : ℤ) - (v₂ : ℤ) := by dsimp [v₁, v₂]; omega
    let A' : ℕ := u₁ * x + v₁ * a + v₂ * b
    let B' : ℕ := u₂ * x + v₂ * a + v₁ * b
    have hA' : A' ∈ AddSubmonoid.closure ((insert x s : Finset ℕ) : Set ℕ) :=
      add_mem (add_mem (by simpa [nsmul_eq_mul] using nsmul_mem hx u₁)
        (by simpa [nsmul_eq_mul] using nsmul_mem ha' v₁))
        (by simpa [nsmul_eq_mul] using nsmul_mem hb' v₂)
    have hB' : B' ∈ AddSubmonoid.closure ((insert x s : Finset ℕ) : Set ℕ) :=
      add_mem (add_mem (by simpa [nsmul_eq_mul] using nsmul_mem hx u₂)
        (by simpa [nsmul_eq_mul] using nsmul_mem ha' v₂))
        (by simpa [nsmul_eq_mul] using nsmul_mem hb' v₁)
    refine ⟨A', B', hA', hB', ?_⟩
    have hbez : ((Nat.gcd x d : ℕ) : ℤ) = (x : ℤ) * u + (d : ℤ) * v := Nat.gcd_eq_gcd_ab x d
    have hd_int : (d : ℤ) = (a : ℤ) - (b : ℤ) := by omega
    have hgcd_eq : (insert x s).gcd id = Nat.gcd x d := by
      rw [Finset.gcd_insert]; rfl
    rw [hgcd_eq]
    have hdiff : ((B' + Nat.gcd x d : ℕ) : ℤ) = (A' : ℤ) := by
      push_cast [A', B']
      rw [hbez, hd_int, hu, hv]
      ring
    exact Int.ofNat.inj hdiff

private lemma exists_forall_ge_mem_closure_of_gcd_eq_one {S : Finset ℕ} (hgcd : S.gcd id = 1) :
    ∃ N : ℕ, ∀ n ≥ N, n ∈ AddSubmonoid.closure (S : Set ℕ) := by
  rcases exists_addSubmonoid_diff_eq_gcd S with ⟨a, b, ha, hb, hab⟩
  rw [hgcd] at hab
  by_cases hb0 : b = 0
  · refine ⟨0, fun n _ ↦ ?_⟩
    have h1 : 1 ∈ AddSubmonoid.closure (S : Set ℕ) := by rwa [hb0, zero_add] at hab ▸ ha
    simpa [nsmul_eq_mul] using nsmul_mem h1 n
  · refine ⟨b * b, fun n hn ↦ ?_⟩
    have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
    set q := n / b
    set r := n % b
    have hr_lt : r < b := Nat.mod_lt n hb_pos
    have hq_ge : b ≤ q := (Nat.le_div_iff_mul_le hb_pos).mpr hn
    have hn_eq : n = (q - r) * b + r * a := by
      have hdiv : q * b + r = n := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod n b
      have hsub_add : (q - r) * b + r * b = q * b := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      calc
        n = q * b + r := hdiv.symm
        _ = (q - r) * b + r * b + r := by rw [hsub_add]
        _ = (q - r) * b + r * (b + 1) := by ring
        _ = (q - r) * b + r * a := by rw [hab]
    rw [hn_eq]
    exact add_mem (by simpa [nsmul_eq_mul] using nsmul_mem hb (q - r))
      (by simpa [nsmul_eq_mul] using nsmul_mem ha r)

private lemma prime_dvd_finset_lcm_iff {α : Type*} {s : Finset α} {f : α → ℕ}
    {q : ℕ} (hq : Nat.Prime q) : q ∣ s.lcm f ↔ ∃ a ∈ s, q ∣ f a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [hq.not_dvd_one]
  | @insert a s has ih =>
    rw [Finset.lcm_insert]
    change q ∣ Nat.lcm (f a) (s.lcm f) ↔ _
    constructor
    · intro hdvd
      have hmul : q ∣ f a * s.lcm f := hdvd.trans (Nat.lcm_dvd_mul (f a) (s.lcm f))
      rcases hq.dvd_mul.mp hmul with hfa | hs
      · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
      · rcases ih.mp hs with ⟨b, hbs, hfb⟩
        exact ⟨b, Finset.mem_insert_of_mem hbs, hfb⟩
    · rintro ⟨b, hb, hfb⟩
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact hfb.trans (Nat.dvd_lcm_left _ _)
      · exact (ih.mpr ⟨b, hbs, hfb⟩).trans (Nat.dvd_lcm_right _ _)

private lemma isPerfectlyTileableBy_of_mem_closure_width {R A : Finset RectTile} (hAR : A ⊆ R)
    {W H : ℕ} (hW : W ∈ AddSubmonoid.closure ((A.image RectTile.width : Finset ℕ) : Set ℕ))
    (hH : A.lcm RectTile.height ∣ H) :
    IsPerfectlyTileableBy (R : Set RectTile) W H := by
  induction hW using AddSubmonoid.closure_induction with
  | mem w hw =>
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨t, htA, rfl⟩
    have htR : t ∈ (R : Set RectTile) := Finset.mem_coe.mpr (hAR htA)
    have htdvd : t.height ∣ H := (Finset.dvd_lcm (f := RectTile.height) htA).trans hH
    rcases htdvd with ⟨k, rfl⟩
    rw [Nat.mul_comm]
    exact (isPerfectlyTileableBy_of_mem htR).mul_height k
  | zero => exact isPerfectlyTileableBy_zero_left (R : Set RectTile) H
  | add w₁ w₂ _ _ ih₁ ih₂ => exact ih₁.add_width ih₂

/-- Sufficiency of primitivity: if `R` is a primitive finite collection of integer rectangle tiles,
then there exists a threshold `l₀ : ℕ` such that every `W × H` rectangle with `W > l₀` and `H > l₀`
is perfectly tileable by `R`. -/
theorem exists_forall_gt_isPerfectlyTileableBy_of_isPrimitive {R : Finset RectTile}
    (hR : RectTile.IsPrimitive R) :
    ∃ l₀ : ℕ, ∀ W > l₀, ∀ H > l₀, IsPerfectlyTileableBy (R : Set RectTile) W H := by
  let F : Finset (Finset RectTile) := R.powerset.filter fun A ↦ A.gcd RectTile.width = 1
  have hRF : R ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hR.gcd_width_eq_one⟩
  have hFgcd : F.gcd (fun A ↦ A.lcm RectTile.height) = 1 := by
    set g := F.gcd fun A ↦ A.lcm RectTile.height
    have hg_ne_zero : g ≠ 0 := by
      intro h0
      have hRlcm0 : R.lcm RectTile.height = 0 := Finset.gcd_eq_zero_iff.mp h0 R hRF
      rcases Finset.lcm_eq_zero_iff.mp hRlcm0 with ⟨t, _, ht0⟩
      have := t.height_pos; omega
    by_contra hg_ne_one
    set q := g.minFac
    have hq_prime : Nat.Prime q := Nat.minFac_prime hg_ne_one
    have hq_dvd : q ∣ g := Nat.minFac_dvd g
    let A₀ := R.filter fun t ↦ ¬ q ∣ t.height
    let B₀ := R.filter fun t ↦ q ∣ t.height
    have hdisj : Disjoint A₀ B₀ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
    have hAB : A₀ ∪ B₀ = R := by
      rw [Finset.union_comm]
      exact Finset.filter_union_filter_not_eq (fun t ↦ q ∣ t.height) R
    rcases hR A₀ B₀ hdisj hAB with hAw | hBh
    · have hA₀F : A₀ ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ R), hAw⟩
      have hq_lcm : q ∣ A₀.lcm RectTile.height :=
        hq_dvd.trans (Finset.gcd_dvd (f := fun A ↦ A.lcm RectTile.height) hA₀F)
      rcases (prime_dvd_finset_lcm_iff hq_prime).mp hq_lcm with ⟨t, htA₀, hqt⟩
      exact (Finset.mem_filter.mp htA₀).2 hqt
    · have hq_B₀ : q ∣ B₀.gcd RectTile.height :=
        Finset.dvd_gcd fun t ht ↦ (Finset.mem_filter.mp ht).2
      rw [hBh] at hq_B₀
      exact hq_prime.not_dvd_one hq_B₀
  have hbound_width : ∀ A ∈ F,
      ∃ N : ℕ, ∀ W ≥ N, IsPerfectlyTileableBy (R : Set RectTile) W (A.lcm RectTile.height) := by
    intro A hAF
    rcases Finset.mem_filter.mp hAF with ⟨hApow, hAgcd⟩
    have hAR : A ⊆ R := Finset.mem_powerset.mp hApow
    have himg_gcd : (A.image RectTile.width).gcd id = 1 := by
      rw [Finset.gcd_image]; exact hAgcd
    rcases exists_forall_ge_mem_closure_of_gcd_eq_one himg_gcd with ⟨N, hN⟩
    exact ⟨N, fun W hW ↦ isPerfectlyTileableBy_of_mem_closure_width hAR (hN W hW) dvd_rfl⟩
  classical
  let N_of : Finset RectTile → ℕ := fun A ↦
    if hA : A ∈ F then Classical.choose (hbound_width A hA) else 0
  have hN_spec : ∀ A ∈ F, ∀ W ≥ N_of A,
      IsPerfectlyTileableBy (R : Set RectTile) W (A.lcm RectTile.height) := by
    intro A hAF W hW
    simp only [N_of, dite_eq_left hAF] at hW
    exact Classical.choose_spec (hbound_width A hAF) W hW
  let N_W : ℕ := F.sup N_of
  let S_H : Finset ℕ := F.image fun A ↦ A.lcm RectTile.height
  have hS_H_gcd : S_H.gcd id = 1 := by
    rw [Finset.gcd_image]; exact hFgcd
  rcases exists_forall_ge_mem_closure_of_gcd_eq_one hS_H_gcd with ⟨N_H, hN_H⟩
  have htile_closure : ∀ W ≥ N_W, ∀ H ∈ AddSubmonoid.closure (S_H : Set ℕ),
      IsPerfectlyTileableBy (R : Set RectTile) W H := by
    intro W hWN H hHmem
    induction hHmem using AddSubmonoid.closure_induction with
    | mem h hh =>
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hh) with ⟨A, hAF, rfl⟩
      exact hN_spec A hAF W (le_trans (Finset.le_sup (f := N_of) hAF) hWN)
    | zero => exact isPerfectlyTileableBy_zero_right (R : Set RectTile) W
    | add h₁ h₂ _ _ ih₁ ih₂ => exact ih₁.add_height ih₂
  refine ⟨max N_W N_H, fun W hW H hH ↦ ?_⟩
  exact htile_closure W (le_trans (le_max_left N_W N_H) (le_of_lt hW)) H
    (hN_H H (le_trans (le_max_right N_W N_H) (le_of_lt hH)))

/-- Asymptotic perfect tileability characterization: a finite collection `R` of integer rectangle
tiles is primitive iff there exists `l₀ : ℕ` such that every `W × H` rectangle with `W > l₀` and
`H > l₀` is perfectly tileable by `R`. -/
theorem isPrimitive_iff_exists_forall_gt_isPerfectlyTileableBy {R : Finset RectTile} :
    RectTile.IsPrimitive R ↔
      ∃ l₀ : ℕ, ∀ W > l₀, ∀ H > l₀, IsPerfectlyTileableBy (R : Set RectTile) W H := by
  refine ⟨exists_forall_gt_isPerfectlyTileableBy_of_isPrimitive, fun ⟨l₀, hl₀⟩ ↦ ?_⟩
  by_contra hnot
  rcases not_isPrimitive_iff_exists_gt_one_dvd.mp hnot with ⟨p, hp, q, hq, hdiv⟩
  let W : ℕ := p * (l₀ + 1) + 1
  let H : ℕ := q * (l₀ + 1) + 1
  have hW_gt : l₀ < W := by
    have : 2 * (l₀ + 1) ≤ p * (l₀ + 1) := Nat.mul_le_mul_right (l₀ + 1) hp
    omega
  have hH_gt : l₀ < H := by
    have : 2 * (l₀ + 1) ≤ q * (l₀ + 1) := Nat.mul_le_mul_right (l₀ + 1) hq
    omega
  have htile := hl₀ W hW_gt H hH_gt
  rcases dvd_width_or_dvd_height_of_isPerfectlyTileableBy hp hq (fun t ht ↦ hdiv t ht) htile with
    hpW | hqH
  · have h1 : p ∣ 1 := (Nat.dvd_add_right (Nat.dvd_mul_right p (l₀ + 1))).mp hpW
    exact Nat.ne_of_gt hp (Nat.eq_one_of_dvd_one h1)
  · have h1 : q ∣ 1 := (Nat.dvd_add_right (Nat.dvd_mul_right q (l₀ + 1))).mp hqH
    exact Nat.ne_of_gt hq (Nat.eq_one_of_dvd_one h1)

end AsymptoticTileability

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: the singleton unit square `{1 × 1}` is primitive. -/
theorem isPrimitive_unitSquare :
    RectTile.IsPrimitive ({⟨1, 1, Nat.one_pos, Nat.one_pos⟩} : Finset RectTile) := by
  decide

/-- Positive witness: the three-tile collection `{2 × 2, 3 × 1, 1 × 3}` is primitive even though
it contains no `1 × 1` tile. -/
theorem isPrimitive_twoTwo_threeOne_oneThree :
    RectTile.IsPrimitive ({⟨2, 2, Nat.zero_lt_succ 1, Nat.zero_lt_succ 1⟩,
      ⟨3, 1, Nat.zero_lt_succ 2, Nat.one_pos⟩,
      ⟨1, 3, Nat.one_pos, Nat.zero_lt_succ 2⟩} : Finset RectTile) := by
  decide

/-- Negative witness: the domino tile set `{2 × 1, 1 × 2}` is not primitive (obstructed by
`p = 2`, `q = 2`). -/
theorem not_isPrimitive_dominoes :
    ¬ RectTile.IsPrimitive ({⟨2, 1, Nat.zero_lt_succ 1, Nat.one_pos⟩,
      ⟨1, 2, Nat.one_pos, Nat.zero_lt_succ 1⟩} : Finset RectTile) := by
  decide

/-- Non-vacuity witness: the subtype of primitive finite rectangle collections is nontrivial. -/
instance instNontrivialPrimitiveRectTiles :
    Nontrivial {R : Finset RectTile // RectTile.IsPrimitive R} :=
  ⟨⟨⟨{⟨1, 1, Nat.one_pos, Nat.one_pos⟩}, isPrimitive_unitSquare⟩,
    ⟨{⟨2, 2, Nat.zero_lt_succ 1, Nat.zero_lt_succ 1⟩,
      ⟨3, 1, Nat.zero_lt_succ 2, Nat.one_pos⟩,
      ⟨1, 3, Nat.one_pos, Nat.zero_lt_succ 2⟩}, isPrimitive_twoTwo_threeOne_oneThree⟩,
    by decide⟩⟩

/-- Concrete tiling obstruction: no odd-by-odd rectangle is perfectly tileable by dominoes
`{2 × 1, 1 × 2}`. -/
theorem not_isPerfectlyTileableBy_dominoes_of_odd {W H : ℕ} (hW : Odd W) (hH : Odd H) :
    ¬ IsPerfectlyTileableBy
      (({⟨2, 1, Nat.zero_lt_succ 1, Nat.one_pos⟩,
        ⟨1, 2, Nat.one_pos, Nat.zero_lt_succ 1⟩} : Finset RectTile) :
        Set RectTile) W H := by
  intro htile
  have hdiv : ∀ t ∈ (({⟨2, 1, Nat.zero_lt_succ 1, Nat.one_pos⟩,
      ⟨1, 2, Nat.one_pos, Nat.zero_lt_succ 1⟩} : Finset RectTile) : Set RectTile),
      2 ∣ t.width ∨ 2 ∣ t.height := by
    intro t ht
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl <;> simp
  rcases dvd_width_or_dvd_height_of_isPerfectlyTileableBy (by omega : 1 < 2) (by omega : 1 < 2)
      hdiv htile with ⟨k, hk⟩ | ⟨k, hk⟩
  · rcases hW with ⟨m, hm⟩; omega
  · rcases hH with ⟨m, hm⟩; omega

end Witnesses

end Combinatorics.Grid
