module

public import PaperLib.Combinatorics.BoardTiling.TetrominoWalkup

import Mathlib.Tactic.Ring

/-!
# Korn--Pak Chain Graphs, Shaded-Arrow Progressions, and the HV Theorem

Directed `2 × 2`-block chain graph of Walkup-admissible T-tetromino tilings, the tile--edge
bijection, Korn--Pak modulo-`4` step congruence and shaded-arrow AP equivalence, the forward and
backward HV theorem on `2m × 2n` boards (`Even m`, `Even n`), and decidable grid/AP checkers.

## References

* Emily Feller, Robert Hochberg, *T-Tetrominos in Arithmetic Progression*, arXiv:2207.00533
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Combinatorics.Grid

/-! ### Block-Graph Directions and Antiblock Shading -/

section BlockDirAndShading
/-- The four cardinal edge directions in the `2 × 2`-block chain graph. -/
inductive BlockDir
  /-- East (`+x`). -/ | e
  /-- West (`-x`). -/ | w
  /-- South (`+y`). -/ | s
  /-- North (`-y`). -/ | n
  deriving DecidableEq, Repr, Inhabited

/-- Finiteness of `Combinatorics.Grid.BlockDir`. -/
instance instFintypeBlockDir : Fintype BlockDir where
  elems := {.e, .w, .s, .n}; complete x := by cases x <;> simp

/-- Non-vacuity witness: `BlockDir` has distinct elements. -/
instance instNontrivialBlockDir : Nontrivial BlockDir := ⟨⟨.e, .w, by decide⟩⟩

namespace BlockDir
/-- Unit lattice displacement `(dx, dy) ∈ ℤ × ℤ` of a `BlockDir`. -/
@[expose] def delta : BlockDir → ℤ × ℤ
  | .e => (1, 0) | .w => (-1, 0) | .s => (0, 1) | .n => (0, -1)

/-- Definitional unfolding of `Combinatorics.Grid.BlockDir.delta`. -/
theorem delta_def (bd : BlockDir) : bd.delta =
    match bd with | .e => (1, 0) | .w => (-1, 0) | .s => (0, 1) | .n => (0, -1) := rfl

@[simp, grind =] theorem delta_e : BlockDir.e.delta = (1, 0) := rfl

@[simp, grind =] theorem delta_w : BlockDir.w.delta = (-1, 0) := rfl

@[simp, grind =] theorem delta_s : BlockDir.s.delta = (0, 1) := rfl

@[simp, grind =] theorem delta_n : BlockDir.n.delta = (0, -1) := rfl

/-- Distinct block directions yield distinct displacement vectors. -/
theorem delta_injective : Function.Injective BlockDir.delta :=
  fun d₁ d₂ h ↦ by cases d₁ <;> cases d₂ <;> simp_all

/-- Every block-direction displacement is nonzero. -/
theorem delta_ne_zero (bd : BlockDir) : bd.delta ≠ (0, 0) := by cases bd <;> decide

/-- Opposite block direction, reversing `e ↔ w` and `s ↔ n`. -/
@[expose] def opp : BlockDir → BlockDir
  | .e => .w | .w => .e | .s => .n | .n => .s

/-- Definitional unfolding of `Combinatorics.Grid.BlockDir.opp`. -/
theorem opp_def (bd : BlockDir) :
    bd.opp = match bd with | .e => .w | .w => .e | .s => .n | .n => .s := rfl

@[simp, grind =] theorem opp_e : BlockDir.e.opp = .w := rfl

@[simp, grind =] theorem opp_w : BlockDir.w.opp = .e := rfl

@[simp, grind =] theorem opp_s : BlockDir.s.opp = .n := rfl

@[simp, grind =] theorem opp_n : BlockDir.n.opp = .s := rfl

@[simp, grind =] theorem opp_opp (bd : BlockDir) : bd.opp.opp = bd := by cases bd <;> rfl

/-- Reversal `BlockDir.opp` is involutive. -/
theorem opp_involutive : Function.Involutive BlockDir.opp := opp_opp

@[simp, grind =] theorem delta_opp (bd : BlockDir) :
    bd.opp.delta = (-bd.delta.1, -bd.delta.2) := by cases bd <;> decide

/-- Coordinate transposition on `BlockDir`, swapping `e ↔ s` and `w ↔ n`. -/
@[expose] def swap : BlockDir → BlockDir
  | .e => .s | .w => .n | .s => .e | .n => .w

/-- Definitional unfolding of `Combinatorics.Grid.BlockDir.swap`. -/
theorem swap_def (bd : BlockDir) :
    bd.swap = match bd with | .e => .s | .w => .n | .s => .e | .n => .w := rfl

@[simp, grind =] theorem swap_e : BlockDir.e.swap = .s := rfl

@[simp, grind =] theorem swap_w : BlockDir.w.swap = .n := rfl

@[simp, grind =] theorem swap_s : BlockDir.s.swap = .e := rfl

@[simp, grind =] theorem swap_n : BlockDir.n.swap = .w := rfl

@[simp, grind =] theorem swap_swap (bd : BlockDir) : bd.swap.swap = bd := by cases bd <;> rfl

/-- Coordinate transposition `BlockDir.swap` is involutive. -/
theorem swap_involutive : Function.Involutive BlockDir.swap := swap_swap

@[simp, grind =] theorem delta_swap (bd : BlockDir) :
    bd.swap.delta = (bd.delta.2, bd.delta.1) := by cases bd <;> decide
end BlockDir

/-- Side of a directed chain-graph edge hosting the adjacent gray antiblock. -/
inductive GraySide
  /-- Gray antiblock lies to the left of the directed edge. -/ | left
  /-- Gray antiblock lies to the right of the directed edge. -/ | right
  deriving DecidableEq, Repr, Inhabited

/-- Finiteness of `Combinatorics.Grid.GraySide`. -/
instance instFintypeGraySide : Fintype GraySide where
  elems := {.left, .right}; complete x := by cases x <;> simp

/-- Non-vacuity witness: `GraySide` has distinct elements. -/
instance instNontrivialGraySide : Nontrivial GraySide := ⟨⟨.left, .right, by decide⟩⟩

/-- Checkerboard parity predicate: antiblock `a = (i, j)` is gray iff `i + j` is even. -/
@[expose] def isGrayAntiblock (a : ℤ × ℤ) : Bool := decide ((a.1 + a.2) % 2 = 0)

/-- Definitional unfolding of `Combinatorics.Grid.isGrayAntiblock`. -/
theorem isGrayAntiblock_def (a : ℤ × ℤ) :
    isGrayAntiblock a = decide ((a.1 + a.2) % 2 = 0) := rfl

@[simp, grind =] theorem isGrayAntiblock_eq_true_iff (a : ℤ × ℤ) :
    isGrayAntiblock a = true ↔ (a.1 + a.2) % 2 = 0 := decide_eq_true_iff

/-- Negated characterization of `isGrayAntiblock`. -/
theorem isGrayAntiblock_eq_false_iff (a : ℤ × ℤ) :
    isGrayAntiblock a = false ↔ (a.1 + a.2) % 2 ≠ 0 := decide_eq_false_iff_not

/-- The `GraySide` of the directed edge starting at `u` in direction `bd`. -/
@[expose] def BlockDir.graySide (bd : BlockDir) (u : ℤ × ℤ) : GraySide := match bd with
  | .e | .w => if (u.1 + u.2) % 2 = 0 then .right else .left
  | .s | .n => if (u.1 + u.2) % 2 = 0 then .left else .right

/-- Definitional unfolding of `Combinatorics.Grid.BlockDir.graySide`. -/
theorem BlockDir.graySide_def (bd : BlockDir) (u : ℤ × ℤ) : bd.graySide u = match bd with
    | .e | .w => if (u.1 + u.2) % 2 = 0 then .right else .left
    | .s | .n => if (u.1 + u.2) % 2 = 0 then .left else .right := rfl

@[simp, grind =] theorem BlockDir.graySide_e (u : ℤ × ℤ) :
    BlockDir.e.graySide u = if (u.1 + u.2) % 2 = 0 then .right else .left := rfl

@[simp, grind =] theorem BlockDir.graySide_w (u : ℤ × ℤ) :
    BlockDir.w.graySide u = if (u.1 + u.2) % 2 = 0 then .right else .left := rfl

@[simp, grind =] theorem BlockDir.graySide_s (u : ℤ × ℤ) :
    BlockDir.s.graySide u = if (u.1 + u.2) % 2 = 0 then .left else .right := rfl

@[simp, grind =] theorem BlockDir.graySide_n (u : ℤ × ℤ) :
    BlockDir.n.graySide u = if (u.1 + u.2) % 2 = 0 then .left else .right := rfl
end BlockDirAndShading

/-! ### Walkup Tile and Directed Chain-Edge Bijection -/

section WalkupEdgeBijection
private lemma majorityBlock_mk (dir : TetrominoDir) (x y : ℤ) :
    (⟨dir, (x, y)⟩ : Tetromino).majorityBlock =
      match dir with | .d | .u => ((x + 1) / 2, y / 2) | .r | .l => (x / 2, (y + 1) / 2) := rfl

private lemma minorityBlock_mk (dir : TetrominoDir) (x y : ℤ) :
    (⟨dir, (x, y)⟩ : Tetromino).minorityBlock = match dir with
      | .d | .u => (if x % 2 = 0 then x / 2 + 1 else x / 2, y / 2)
      | .r | .l => (x / 2, if y % 2 = 0 then y / 2 + 1 else y / 2) := rfl

/-- Unique Walkup-admissible T-tetromino with majority block `u` and chain direction `bd`. -/
@[expose] def tetrominoOfBlockEdge (u : ℤ × ℤ) (bd : BlockDir) : Tetromino :=
  if (u.1 + u.2) % 2 = 0 then match bd with
    | .e => ⟨.d, (2 * u.1, 2 * u.2)⟩ | .w => ⟨.u, (2 * u.1 - 1, 2 * u.2)⟩
    | .s => ⟨.r, (2 * u.1, 2 * u.2)⟩ | .n => ⟨.l, (2 * u.1, 2 * u.2 - 1)⟩
  else match bd with
    | .e => ⟨.u, (2 * u.1, 2 * u.2)⟩ | .w => ⟨.d, (2 * u.1 - 1, 2 * u.2)⟩
    | .s => ⟨.l, (2 * u.1, 2 * u.2)⟩ | .n => ⟨.r, (2 * u.1, 2 * u.2 - 1)⟩

/-- Definitional unfolding of `Combinatorics.Grid.tetrominoOfBlockEdge`. -/
theorem tetrominoOfBlockEdge_def (u : ℤ × ℤ) (bd : BlockDir) :
    tetrominoOfBlockEdge u bd = if (u.1 + u.2) % 2 = 0 then match bd with
        | .e => ⟨.d, (2 * u.1, 2 * u.2)⟩ | .w => ⟨.u, (2 * u.1 - 1, 2 * u.2)⟩
        | .s => ⟨.r, (2 * u.1, 2 * u.2)⟩ | .n => ⟨.l, (2 * u.1, 2 * u.2 - 1)⟩
      else match bd with
        | .e => ⟨.u, (2 * u.1, 2 * u.2)⟩ | .w => ⟨.d, (2 * u.1 - 1, 2 * u.2)⟩
        | .s => ⟨.l, (2 * u.1, 2 * u.2)⟩ | .n => ⟨.r, (2 * u.1, 2 * u.2 - 1)⟩ := rfl

/-- Chain-graph direction of `t`, computed from `t.minorityBlock - t.majorityBlock`. -/
@[expose] def Tetromino.chainDir (t : Tetromino) : BlockDir :=
  let dx := t.minorityBlock.1 - t.majorityBlock.1
  let dy := t.minorityBlock.2 - t.majorityBlock.2
  if dx = 1 then .e else if dx = -1 then .w else if dy = 1 then .s else .n

/-- Definitional unfolding of `Combinatorics.Grid.Tetromino.chainDir`. -/
theorem Tetromino.chainDir_def (t : Tetromino) : t.chainDir =
    let dx := t.minorityBlock.1 - t.majorityBlock.1
    let dy := t.minorityBlock.2 - t.majorityBlock.2
    if dx = 1 then .e else if dx = -1 then .w else if dy = 1 then .s else .n := rfl

/-- Every T-tetromino produced by `tetrominoOfBlockEdge` is Walkup-admissible. -/
theorem isWalkupValid_tetrominoOfBlockEdge (u : ℤ × ℤ) (bd : BlockDir) :
    (tetrominoOfBlockEdge u bd).IsWalkupValid := by
  dsimp [tetrominoOfBlockEdge]
  split_ifs <;> cases bd <;> simp [Tetromino.isWalkupValid_def] <;> omega

@[simp, grind =] theorem majorityBlock_tetrominoOfBlockEdge (u : ℤ × ℤ) (bd : BlockDir) :
    (tetrominoOfBlockEdge u bd).majorityBlock = u := by
  dsimp [tetrominoOfBlockEdge]; split_ifs <;> cases bd <;> rw [majorityBlock_mk] <;>
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)

@[simp, grind =] theorem minorityBlock_tetrominoOfBlockEdge (u : ℤ × ℤ) (bd : BlockDir) :
    (tetrominoOfBlockEdge u bd).minorityBlock = (u.1 + bd.delta.1, u.2 + bd.delta.2) := by
  dsimp [tetrominoOfBlockEdge]; split_ifs <;> cases bd <;> rw [minorityBlock_mk] <;>
    exact Prod.ext (by dsimp [BlockDir.delta]; omega) (by dsimp [BlockDir.delta]; omega)

@[simp, grind =] theorem chainDir_tetrominoOfBlockEdge (u : ℤ × ℤ) (bd : BlockDir) :
    (tetrominoOfBlockEdge u bd).chainDir = bd := by
  simp only [Tetromino.chainDir, minorityBlock_tetrominoOfBlockEdge,
    majorityBlock_tetrominoOfBlockEdge]; cases bd <;> simp

/-- Every Walkup-admissible T-tetromino is recovered from its `majorityBlock` and `chainDir`. -/
theorem tetrominoOfBlockEdge_majorityBlock_chainDir {t : Tetromino} (ht : t.IsWalkupValid) :
    tetrominoOfBlockEdge t.majorityBlock t.chainDir = t := by
  rcases t with ⟨dir, ⟨x, y⟩⟩; cases dir <;> simp only [Tetromino.isWalkupValid_def] at ht <;>
    rcases ht with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rw [majorityBlock_mk, Tetromino.chainDir_def, minorityBlock_mk, majorityBlock_mk] <;>
    dsimp [tetrominoOfBlockEdge] <;> split_ifs <;>
    first | (exfalso; omega) | (ext <;> dsimp <;> omega)

/-- For Walkup-admissible `t`, `t.minorityBlock` equals `t.majorityBlock + t.chainDir.delta`. -/
theorem Tetromino.IsWalkupValid.minorityBlock_eq_majorityBlock_add_delta {t : Tetromino}
    (ht : t.IsWalkupValid) : t.minorityBlock =
      (t.majorityBlock.1 + t.chainDir.delta.1, t.majorityBlock.2 + t.chainDir.delta.2) := by
  conv_lhs => rw [← tetrominoOfBlockEdge_majorityBlock_chainDir ht]
  exact minorityBlock_tetrominoOfBlockEdge _ _

/-- The block-edge construction `tetrominoOfBlockEdge` is injective in `(u, bd)`. -/
theorem tetrominoOfBlockEdge_injective :
    Function.Injective (fun p : (ℤ × ℤ) × BlockDir ↦ tetrominoOfBlockEdge p.1 p.2) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (by simpa using congrArg Tetromino.majorityBlock h)
    (by simpa using congrArg Tetromino.chainDir h)

/-- Two block-edge tiles share orientation and parity iff they share `BlockDir` and `GraySide`. -/
theorem dir_eq_and_parity_iff_shadedArrow (u₁ u₂ : ℤ × ℤ) (d₁ d₂ : BlockDir) :
    (tetrominoOfBlockEdge u₁ d₁).dir = (tetrominoOfBlockEdge u₂ d₂).dir ∧
        (u₁.1 + u₁.2) % 2 = (u₂.1 + u₂.2) % 2 ↔ d₁ = d₂ ∧ d₁.graySide u₁ = d₂.graySide u₂ := by
  dsimp [tetrominoOfBlockEdge, BlockDir.graySide]
  split_ifs <;> cases d₁ <;> cases d₂ <;> simp <;> omega

/-- Two block-edge tiles with the same direction and parity differ by `2 • (u₂ - u₁)`. -/
theorem tetrominoOfBlockEdge_translate_of_eq {u₁ u₂ : ℤ × ℤ} {d₁ d₂ : BlockDir}
    (hd : d₁ = d₂) (hp : (u₁.1 + u₁.2) % 2 = (u₂.1 + u₂.2) % 2) : tetrominoOfBlockEdge u₂ d₂ =
      (tetrominoOfBlockEdge u₁ d₁).translate (2 * (u₂.1 - u₁.1), 2 * (u₂.2 - u₁.2)) := by
  subst hd; rw [Tetromino.translate_def]; dsimp [tetrominoOfBlockEdge]
  split_ifs <;> cases d₁ <;> first | (exfalso; omega) | (ext <;> dsimp <;> omega)
end WalkupEdgeBijection

/-! ### Korn--Pak `dx/dy` Congruence and Shaded-Arrow AP Bijection -/

section KornPakAndAP
private def isWalkupRes (dir : TetrominoDir) (x y : ℤ) : Bool := match dir with
  | .d => (x == 0 && y == 0) || (x == 1 && y == 0) || (x == 2 && y == 2) || (x == 3 && y == 2)
  | .u => (x == 0 && y == 2) || (x == 1 && y == 2) || (x == 2 && y == 0) || (x == 3 && y == 0)
  | .r => (x == 0 && y == 0) || (x == 0 && y == 1) || (x == 2 && y == 2) || (x == 2 && y == 3)
  | .l => (x == 2 && y == 0) || (x == 2 && y == 1) || (x == 0 && y == 2) || (x == 0 && y == 3)

private lemma decide_three_term_mod4 :
    ∀ dir ∈ ([.d, .u, .r, .l] : List TetrominoDir), ∀ rx ∈ [(0 : ℤ), 1, 2, 3],
      ∀ ry ∈ [(0 : ℤ), 1, 2, 3], ∀ vx ∈ [(0 : ℤ), 1, 2, 3], ∀ vy ∈ [(0 : ℤ), 1, 2, 3],
        isWalkupRes dir rx ry = true → isWalkupRes dir ((rx + vx) % 4) ((ry + vy) % 4) = true →
        isWalkupRes dir ((rx + 2 * vx) % 4) ((ry + 2 * vy) % 4) = true →
          (vx = 0 ∧ vy = 0) ∨ (vx = 2 ∧ vy = 2) := by decide

/-- Korn--Pak `dx/dy` congruence: any step `v` supporting a `3`-term AP of Walkup-admissible
T-tetrominos satisfies `v ≡ (0, 0)` or `(2, 2) (mod 4)`. -/
theorem Tetromino.IsWalkupValid.three_term_translate_mod_four {t₀ : Tetromino} {v : ℤ × ℤ}
    (h₀ : t₀.IsWalkupValid) (h₁ : (t₀.translate v).IsWalkupValid)
    (h₂ : (t₀.translate (2 * v.1, 2 * v.2)).IsWalkupValid) :
    (v.1 % 4 = 0 ∧ v.2 % 4 = 0) ∨ (v.1 % 4 = 2 ∧ v.2 % 4 = 2) := by
  have hres (t : Tetromino) : t.IsWalkupValid ↔ isWalkupRes t.dir (t.anchor.1 % 4)
      (t.anchor.2 % 4) = true := by rcases t with ⟨dir, _, _⟩; cases dir <;> simp only
    [isWalkupValid_def, isWalkupRes, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]
  rcases t₀ with ⟨dir, ⟨x, y⟩⟩; rcases v with ⟨vx, vy⟩; rw [hres] at h₀ h₁ h₂
  simp only [Tetromino.translate_dir, Tetromino.translate_anchor] at h₁ h₂
  have hm (k : ℤ) : k % 4 ∈ [(0 : ℤ), 1, 2, 3] := by simp; omega
  rw [show (x + vx) % 4 = (x % 4 + vx % 4) % 4 by omega, show (y + vy) % 4 =
    (y % 4 + vy % 4) % 4 by omega, show (x + 2 * vx) % 4 = (x % 4 + 2 * (vx % 4)) % 4
    by omega, show (y + 2 * vy) % 4 = (y % 4 + 2 * (vy % 4)) % 4 by omega] at *
  exact decide_three_term_mod4 dir (by cases dir <;> simp) _ (hm x) _ (hm y) _ (hm vx) _
    (hm vy) h₀ h₁ h₂

/-- The horizontal step `v.1` of a `3`-term Walkup-admissible T-tetromino AP is even. -/
theorem Tetromino.IsWalkupValid.two_dvd_fst_of_three_term_walkup {t₀ : Tetromino} {v : ℤ × ℤ}
    (h₀ : t₀.IsWalkupValid) (h₁ : (t₀.translate v).IsWalkupValid)
    (h₂ : (t₀.translate (2 * v.1, 2 * v.2)).IsWalkupValid) : (2 : ℤ) ∣ v.1 :=
  ⟨v.1 / 2, by have := h₀.three_term_translate_mod_four h₁ h₂; omega⟩

/-- The vertical step `v.2` of a `3`-term Walkup-admissible T-tetromino AP is even. -/
theorem Tetromino.IsWalkupValid.two_dvd_snd_of_three_term_walkup {t₀ : Tetromino} {v : ℤ × ℤ}
    (h₀ : t₀.IsWalkupValid) (h₁ : (t₀.translate v).IsWalkupValid)
    (h₂ : (t₀.translate (2 * v.1, 2 * v.2)).IsWalkupValid) : (2 : ℤ) ∣ v.2 :=
  ⟨v.2 / 2, by have := h₀.three_term_translate_mod_four h₁ h₂; omega⟩

/-- The half-step sum `(v.1 / 2 + v.2 / 2)` of a `3`-term Walkup-admissible AP is even. -/
theorem Tetromino.IsWalkupValid.half_sum_mod_two_of_three_term_walkup {t₀ : Tetromino}
    {v : ℤ × ℤ} (h₀ : t₀.IsWalkupValid) (h₁ : (t₀.translate v).IsWalkupValid)
    (h₂ : (t₀.translate (2 * v.1, 2 * v.2)).IsWalkupValid) : (v.1 / 2 + v.2 / 2) % 2 = 0 := by
  have := h₀.three_term_translate_mod_four h₁ h₂; omega

/-- Chain-graph direction grid induced by an exact T-tetromino tiling `P` of `(2*m) × (2*n)`. -/
def chainDirGridOfTiling {m n : ℕ} (P : Finpartition (rectBoard (2 * m) (2 * n)))
    (_hP : P.IsTetrominoTiling) (i : Fin m) (j : Fin n) : BlockDir :=
  if (tetrominoOfBlockEdge (i.val, j.val) .e).cells ∈ P.parts then .e
  else if (tetrominoOfBlockEdge (i.val, j.val) .w).cells ∈ P.parts then .w
  else if (tetrominoOfBlockEdge (i.val, j.val) .s).cells ∈ P.parts then .s else .n

private lemma blockCells_coords_in_bounds {m n : ℕ}
    {P : Finpartition (rectBoard (2 * m) (2 * n))} {t : Tetromino}
    (ht : t.cells ∈ P.parts) (hv : t.IsWalkupValid) :
    (0 ≤ t.majorityBlock.1 ∧ t.majorityBlock.1 < m ∧ 0 ≤ t.majorityBlock.2 ∧
      t.majorityBlock.2 < n) ∧ (0 ≤ t.minorityBlock.1 ∧ t.minorityBlock.1 < m ∧
      0 ≤ t.minorityBlock.2 ∧ t.minorityBlock.2 < n) := by
  obtain ⟨_, h₁⟩ := Finset.card_pos.mp (by rw [hv.card_inter_majorityBlock]; omega)
  obtain ⟨_, h₂⟩ := Finset.card_pos.mp (by rw [hv.card_inter_minorityBlock]; omega)
  rw [Finset.mem_inter, mem_blockCells] at h₁ h₂
  have := mem_rectBoard.mp (P.subset ht h₁.1); have := mem_rectBoard.mp (P.subset ht h₂.1); omega

private lemma eq_of_majorityBlock_eq {B : Finset (ℤ × ℤ)} {P : Finpartition B}
    {t₁ t₂ : Tetromino} (ht₁ : t₁.cells ∈ P.parts) (ht₂ : t₂.cells ∈ P.parts)
    (hv₁ : t₁.IsWalkupValid) (hv₂ : t₂.IsWalkupValid)
    (hmaj : t₁.majorityBlock = t₂.majorityBlock) : t₁ = t₂ := by
  by_contra hne
  have hc : #((t₁.cells ∩ blockCells t₁.majorityBlock) ∪ (t₂.cells ∩ blockCells
      t₁.majorityBlock)) ≤ #(blockCells t₁.majorityBlock) :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have hd : Disjoint t₁.cells t₂.cells :=
    P.supIndep.pairwiseDisjoint ht₁ ht₂ fun h ↦ hne (Tetromino.cells_injective h)
  rw [Finset.card_union_of_disjoint (hd.mono Finset.inter_subset_left Finset.inter_subset_left),
    hv₁.card_inter_majorityBlock, hmaj, hv₂.card_inter_majorityBlock, card_blockCells] at hc
  omega

/-- At every block `(i, j)`, `tetrominoOfBlockEdge (i, j) (chainDirGridOfTiling P hP i j)`
belongs to `P.parts`. -/
theorem tetrominoOfBlockEdge_chainDirGridOfTiling_mem {m n : ℕ}
    {P : Finpartition (rectBoard (2 * m) (2 * n))} (hP : P.IsTetrominoTiling) (i : Fin m)
    (j : Fin n) : (tetrominoOfBlockEdge ((i : ℤ), (j : ℤ))
      (chainDirGridOfTiling P hP i j)).cells ∈ P.parts := by
  classical
  obtain ⟨t, ht, hmaj⟩ :
      ∃ t : Tetromino, t.cells ∈ P.parts ∧ t.majorityBlock = ((i : ℤ), (j : ℤ)) := by
    let f (p : Finset (ℤ × ℤ)) : ℤ × ℤ :=
      if h : ∃ t : Tetromino, p = t.cells then h.choose.majorityBlock else (0, 0)
    have hf {p} {t : Tetromino} (hp : p = t.cells) : f p = t.majorityBlock := by
      subst hp; dsimp [f]; split_ifs with h
      exacts [congrArg _ (Tetromino.cells_injective h.choose_spec.symm), False.elim (h ⟨t, rfl⟩)]
    have hbi := Finset.card_biUnion (Finset.supIndep_iff_pairwiseDisjoint.mp P.supIndep)
    simp only [← Finset.sup_eq_biUnion, P.sup_parts, card_rectBoard, id_eq] at hbi
    rw [Finset.sum_const_nat fun _ hp ↦ (hP _ hp).elim fun _ h ↦ h ▸ Tetromino.card_cells _]
      at hbi
    have himg : P.parts.image f = rectBoard m n := Finset.eq_of_subset_of_card_le (fun _ hb ↦ by
      rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩; rcases hP p hp with ⟨_, rfl⟩
      rw [hf rfl, mem_rectBoard]; exact (blockCells_coords_in_bounds hp (hP.walkupValid hp)).1)
      (by rw [Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_, card_rectBoard]
          · rw [show 2 * m * (2 * n) = m * n * 4 by ring] at hbi; omega
          · rcases hP p₁ hp₁ with ⟨_, rfl⟩; rcases hP p₂ hp₂ with ⟨_, rfl⟩
            rw [hf rfl, hf rfl] at hEq
            rw [eq_of_majorityBlock_eq hp₁ hp₂ (hP.walkupValid hp₁) (hP.walkupValid hp₂) hEq])
    obtain ⟨p, hp, hfp⟩ := Finset.mem_image.mp
      (himg ▸ mem_rectBoard.mpr (by omega) : ((i : ℤ), (j : ℤ)) ∈ P.parts.image f)
    rcases hP p hp with ⟨t, rfl⟩; exact ⟨t, hp, (hf rfl).symm.trans hfp⟩
  have hcd : (tetrominoOfBlockEdge ((i : ℤ), (j : ℤ)) t.chainDir).cells ∈ P.parts := by
    rwa [← hmaj, tetrominoOfBlockEdge_majorityBlock_chainDir (hP.walkupValid ht)]
  dsimp [chainDirGridOfTiling]; split_ifs with he hw hs
  exacts [he, hw, hs, by cases hc : t.chainDir <;> simp_all]

/-- For `t ∈ P` with majority block `(i, j)`, `chainDirGridOfTiling P hP i j = t.chainDir`. -/
theorem chainDirGridOfTiling_eq_chainDir {m n : ℕ}
    {P : Finpartition (rectBoard (2 * m) (2 * n))} (hP : P.IsTetrominoTiling)
    {t : Tetromino} (ht : t.cells ∈ P.parts) (i : Fin m) (j : Fin n)
    (hmaj : t.majorityBlock = ((i : ℤ), (j : ℤ))) :
    chainDirGridOfTiling P hP i j = t.chainDir := by
  simpa only [chainDir_tetrominoOfBlockEdge] using congrArg Tetromino.chainDir
    (eq_of_majorityBlock_eq (tetrominoOfBlockEdge_chainDirGridOfTiling_mem hP i j) ht
      (isWalkupValid_tetrominoOfBlockEdge _ _) (hP.walkupValid ht) (by simp [hmaj]))

/-- Every step `(i, j) + (chainDirGridOfTiling P hP i j).delta` stays in `[0, m) × [0, n)`. -/
theorem chainDirGridOfTiling_step_in_bounds {m n : ℕ}
    {P : Finpartition (rectBoard (2 * m) (2 * n))} (hP : P.IsTetrominoTiling)
    (i : Fin m) (j : Fin n) : 0 ≤ (i : ℤ) + (chainDirGridOfTiling P hP i j).delta.1 ∧
    (i : ℤ) + (chainDirGridOfTiling P hP i j).delta.1 < m ∧
    0 ≤ (j : ℤ) + (chainDirGridOfTiling P hP i j).delta.2 ∧
    (j : ℤ) + (chainDirGridOfTiling P hP i j).delta.2 < n := by
  simpa only [minorityBlock_tetrominoOfBlockEdge] using (blockCells_coords_in_bounds
    (tetrominoOfBlockEdge_chainDirGridOfTiling_mem hP i j)
    (isWalkupValid_tetrominoOfBlockEdge _ _)).2
end KornPakAndAP
end Combinatorics.Grid

namespace Finpartition
open Combinatorics.Grid

/-- `P` contains an `l`-term arithmetic progression of T-tetrominos for some nonzero step `v`. -/
def HasTetrominoAP {B : Finset (ℤ × ℤ)} (P : Finpartition B) (l : ℕ) : Prop :=
  ∃ (t₀ : Tetromino) (v : ℤ × ℤ), v ≠ (0, 0) ∧
    ∀ k : ℕ, k < l → (t₀.translate ((k : ℤ) * v.1, (k : ℤ) * v.2)).cells ∈ P.parts

/-- Definitional unfolding of `Finpartition.HasTetrominoAP`. -/
theorem hasTetrominoAP_def {B : Finset (ℤ × ℤ)} (P : Finpartition B) (l : ℕ) :
    P.HasTetrominoAP l = ∃ (t₀ : Tetromino) (v : ℤ × ℤ), v ≠ (0, 0) ∧
      ∀ k : ℕ, k < l → (t₀.translate ((k : ℤ) * v.1, (k : ℤ) * v.2)).cells ∈ P.parts := by rfl

/-- Equivalence characterization of `Finpartition.HasTetrominoAP`. -/
theorem hasTetrominoAP_iff {B : Finset (ℤ × ℤ)} {P : Finpartition B} {l : ℕ} :
    P.HasTetrominoAP l ↔ ∃ (t₀ : Tetromino) (v : ℤ × ℤ), v ≠ (0, 0) ∧
      ∀ k : ℕ, k < l → (t₀.translate ((k : ℤ) * v.1, (k : ℤ) * v.2)).cells ∈ P.parts := by rfl
end Finpartition

namespace Combinatorics.Grid
section ShadedArrowAP
/-- A `BlockDir` grid `g` contains an `l`-term AP of shaded arrows with nonzero step `dv`. -/
@[expose] def HasShadedArrowAP (m n l : ℕ) (g : Fin m → Fin n → BlockDir) : Prop :=
  ∃ (u₀ dv : ℤ × ℤ) (d₀ : BlockDir) (s₀ : GraySide), dv ≠ (0, 0) ∧
    ∀ k : ℕ, k < l → ∃ (i : Fin m) (j : Fin n), (i.val : ℤ) = u₀.1 + (k : ℤ) * dv.1 ∧
      (j.val : ℤ) = u₀.2 + (k : ℤ) * dv.2 ∧ g i j = d₀ ∧ d₀.graySide (i.val, j.val) = s₀

/-- Definitional unfolding of `Combinatorics.Grid.HasShadedArrowAP`. -/
theorem hasShadedArrowAP_def (m n l : ℕ) (g : Fin m → Fin n → BlockDir) :
    HasShadedArrowAP m n l g = ∃ (u₀ dv : ℤ × ℤ) (d₀ : BlockDir) (s₀ : GraySide), dv ≠ (0, 0) ∧
      ∀ k : ℕ, k < l → ∃ (i : Fin m) (j : Fin n), (i.val : ℤ) = u₀.1 + (k : ℤ) * dv.1 ∧
        (j.val : ℤ) = u₀.2 + (k : ℤ) * dv.2 ∧ g i j = d₀ ∧ d₀.graySide (i.val, j.val) = s₀ := rfl

/-- Equivalence characterization of `Combinatorics.Grid.HasShadedArrowAP`. -/
theorem hasShadedArrowAP_iff {m n l : ℕ} {g : Fin m → Fin n → BlockDir} :
    HasShadedArrowAP m n l g ↔ ∃ (u₀ dv : ℤ × ℤ) (d₀ : BlockDir) (s₀ : GraySide), dv ≠ (0, 0) ∧
      ∀ k : ℕ, k < l → ∃ (i : Fin m) (j : Fin n), (i.val : ℤ) = u₀.1 + (k : ℤ) * dv.1 ∧
        (j.val : ℤ) = u₀.2 + (k : ℤ) * dv.2 ∧ g i j = d₀ ∧ d₀.graySide (i.val, j.val) = s₀ :=
  Iff.rfl

private lemma blocks_translate_two (t : Tetromino) (a b : ℤ) :
    (t.translate (2 * a, 2 * b)).majorityBlock = (t.majorityBlock.1 + a, t.majorityBlock.2 + b)
    ∧ (t.translate (2 * a, 2 * b)).minorityBlock =
      (t.minorityBlock.1 + a, t.minorityBlock.2 + b) := by
  rcases t with ⟨dir, ⟨_, _⟩⟩; cases dir <;> simp only [Tetromino.translate_def,
    majorityBlock_mk, minorityBlock_mk] <;> constructor <;> ext <;> dsimp <;> omega

private lemma parity_eq_of_graySide_eq {bd : BlockDir} {u₁ u₂ : ℤ × ℤ}
    (h : bd.graySide u₁ = bd.graySide u₂) : (u₁.1 + u₁.2) % 2 = (u₂.1 + u₂.2) % 2 := by
  cases bd <;> simp only [BlockDir.graySide] at h <;> split_ifs at h <;> omega

private lemma parity_add_mul_step (a b : ℤ) {x y : ℤ} {k : ℕ} (hpar : (x + y) % 2 = 0) :
    (a + (k : ℤ) * x + (b + (k : ℤ) * y)) % 2 = (a + b) % 2 := by
  rw [show a + (k : ℤ) * x + (b + (k : ℤ) * y) = a + b + (k : ℤ) * (x + y) by ring,
    Int.add_emod, Int.mul_emod, hpar]; omega
end ShadedArrowAP
end Combinatorics.Grid

namespace Finpartition
open Combinatorics.Grid

/-- Shaded-arrow AP bijection: for `l ≥ 3`, an exact T-tetromino tiling `P` of
`rectBoard (2 * m) (2 * n)` has an `l`-term tile AP iff `chainDirGridOfTiling P hP` has one. -/
theorem IsTetrominoTiling.hasTetrominoAP_iff_hasShadedArrowAP {m n l : ℕ}
    {P : Finpartition (rectBoard (2 * m) (2 * n))} (hP : P.IsTetrominoTiling) (hl : 3 ≤ l) :
    P.HasTetrominoAP l ↔ HasShadedArrowAP m n l (chainDirGridOfTiling P hP) := by
  constructor
  · rintro ⟨t₀, v, hv_ne, hterms⟩
    have hmod := (by simpa [Tetromino.translate_def] using hP.walkupValid (hterms 0 (by omega)) :
        t₀.IsWalkupValid).three_term_translate_mod_four
      (by simpa [Tetromino.translate_def] using hP.walkupValid (hterms 1 (by omega)))
      (by simpa [Tetromino.translate_def] using hP.walkupValid (hterms 2 (by omega)))
    let dv : ℤ × ℤ := (v.1 / 2, v.2 / 2)
    have hv_eq : v = (2 * dv.1, 2 * dv.2) := by ext <;> dsimp [dv] <;> omega
    refine ⟨t₀.majorityBlock, dv, t₀.chainDir, t₀.chainDir.graySide t₀.majorityBlock,
      fun h0' ↦ hv_ne (by rw [hv_eq, h0']; simp), fun k hk ↦ ?_⟩
    have htk : (t₀.translate (2 * ((k : ℤ) * dv.1), 2 * ((k : ℤ) * dv.2))).cells ∈ P.parts := by
      simpa [hv_eq, mul_left_comm, mul_assoc] using hterms k hk
    obtain ⟨hmaj, hmin⟩ := blocks_translate_two t₀ ((k : ℤ) * dv.1) ((k : ℤ) * dv.2)
    have hb := (blockCells_coords_in_bounds htk (hP.walkupValid htk)).1; rw [hmaj] at hb
    let ik : Fin m := ⟨(t₀.majorityBlock.1 + (k : ℤ) * dv.1).toNat, by omega⟩
    let jk : Fin n := ⟨(t₀.majorityBlock.2 + (k : ℤ) * dv.2).toNat, by omega⟩
    refine ⟨ik, jk, by dsimp [ik]; omega, by dsimp [jk]; omega, ?_, ?_⟩
    · rw [chainDirGridOfTiling_eq_chainDir hP htk ik jk (hmaj.trans (Prod.ext
        (by dsimp [ik]; omega) (by dsimp [jk]; omega)))]
      simp only [Tetromino.chainDir_def, hmin, hmaj, add_sub_add_right_eq_sub]
    · have hcast : ((ik.val : ℤ) + (jk.val : ℤ)) % 2 =
          (t₀.majorityBlock.1 + t₀.majorityBlock.2) % 2 := by
        rw [← parity_add_mul_step t₀.majorityBlock.1 t₀.majorityBlock.2 (x := dv.1) (y := dv.2)
          (k := k) (by dsimp [dv]; omega)]; dsimp [ik, jk]; omega
      cases t₀.chainDir <;> simp only [BlockDir.graySide, hcast]
  · rintro ⟨u₀, dv, d₀, _, hdv_ne, hterms⟩
    obtain ⟨_, _, _, _, _, hs0⟩ := hterms 0 (by omega)
    obtain ⟨_, _, _, _, _, hs1⟩ := hterms 1 (by omega)
    refine ⟨tetrominoOfBlockEdge u₀ d₀, (2 * dv.1, 2 * dv.2), fun h0' ↦ hdv_ne (by
      simp only [Prod.mk.injEq] at h0'; ext <;> omega), fun k hk ↦ ?_⟩
    obtain ⟨ik, jk, hik, hjk, hgk, _⟩ := hterms k hk
    have htr := tetrominoOfBlockEdge_translate_of_eq (d₁ := d₀) (d₂ := d₀) (u₁ := u₀)
      (u₂ := (ik.val, jk.val)) rfl (by rw [hik, hjk]; exact (parity_add_mul_step u₀.1 u₀.2
        (by have := parity_eq_of_graySide_eq (hs0.trans hs1.symm); omega)).symm)
    rw [show (2 * ((ik.val : ℤ) - u₀.1), 2 * ((jk.val : ℤ) - u₀.2)) =
      ((k : ℤ) * (2 * dv.1), (k : ℤ) * (2 * dv.2)) by rw [hik, hjk]; ext <;> ring] at htr
    rw [← htr, ← hgk]; exact tetrominoOfBlockEdge_chainDirGridOfTiling_mem hP ik jk
end Finpartition

namespace Combinatorics.Grid

/-! ### Shared Valid Grid-to-Finpartition Engine & Local Compatibility -/

section GridCompatibility
/-- Local parity-dependent compatibility test between incoming `dIn` and outgoing `dOut` at
block vertex `u`, ensuring disjoint cells inside `blockCells u`. -/
@[expose] def BlockDir.isCompatiblePair (u : ℤ × ℤ) (dIn dOut : BlockDir) : Bool :=
  if (u.1 + u.2) % 2 = 0 then decide ((dIn == .e || dIn == .n) == (dOut == .e || dOut == .n))
  else decide ((dIn == .e || dIn == .s) == (dOut == .e || dOut == .s))

/-- Definitional unfolding of `Combinatorics.Grid.BlockDir.isCompatiblePair`. -/
theorem BlockDir.isCompatiblePair_def (u : ℤ × ℤ) (dIn dOut : BlockDir) :
    BlockDir.isCompatiblePair u dIn dOut =
      if (u.1 + u.2) % 2 = 0 then decide ((dIn == .e || dIn == .n) == (dOut == .e || dOut == .n))
      else decide ((dIn == .e || dIn == .s) == (dOut == .e || dOut == .s)) := rfl

private lemma decide_compatible_blockCells :
    ∀ r ∈ [(0 : ℤ), 1], ∀ dIn ∈ [.e, .w, .s, .n], ∀ dOut ∈ [.e, .w, .s, .n], Disjoint
      ((tetrominoOfBlockEdge (r - dIn.delta.1, -dIn.delta.2) dIn).cells ∩ blockCells (r, 0))
      ((tetrominoOfBlockEdge (r, 0) dOut).cells ∩ blockCells (r, 0)) ↔
      BlockDir.isCompatiblePair (r, 0) dIn dOut = true := by decide

private lemma disjoint_blockCells_iff_isCompatiblePair (u : ℤ × ℤ) (dIn dOut : BlockDir) :
    Disjoint ((tetrominoOfBlockEdge (u.1 - dIn.delta.1, u.2 - dIn.delta.2) dIn).cells ∩
      blockCells u) ((tetrominoOfBlockEdge u dOut).cells ∩ blockCells u) ↔
    BlockDir.isCompatiblePair u dIn dOut = true := by
  let r : ℤ := (u.1 + u.2) % 2; let f (p : ℤ × ℤ) := (p.1 + 2 * (u.1 - r), p.2 + 2 * u.2)
  have hf : Function.Injective f := fun _ _ h ↦ by simp [f] at h; ext <;> omega
  have htr (a b : ℤ) (d : BlockDir) : (tetrominoOfBlockEdge (u.1 + a, u.2 + b) d).cells =
      (tetrominoOfBlockEdge (r + a, b) d).cells.image f := by
    rw [tetrominoOfBlockEdge_translate_of_eq (u₁ := (r + a, b)) rfl (by dsimp [r]; omega),
      Tetromino.cells_translate]
    exact Finset.image_congr fun _ _ ↦ by ext <;> dsimp [f] <;> omega
  have h3 : blockCells u = (blockCells (r, 0)).image f := by
    ext ⟨a, b⟩; simp only [Finset.mem_image, mem_blockCells, f, Prod.exists, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨a - 2 * (u.1 - r), b - 2 * u.2, by omega⟩, fun ⟨_, _, _, _⟩ ↦ by omega⟩
  have h1 := htr 0 0 dOut; have h2 := htr (-dIn.delta.1) (-dIn.delta.2) dIn
  simp only [add_zero, ← sub_eq_add_neg] at h1 h2
  rw [h1, h2, h3, ← Finset.image_inter _ _ hf, ← Finset.image_inter _ _ hf,
    Finset.disjoint_image hf, show BlockDir.isCompatiblePair u dIn dOut =
      BlockDir.isCompatiblePair (r, 0) dIn dOut by simp [BlockDir.isCompatiblePair, r]]
  exact decide_compatible_blockCells r (by simp; omega) dIn (by cases dIn <;> simp)
    dOut (by cases dOut <;> simp)

private def IsValidBlockDirGrid (m n : ℕ) (g : Fin m → Fin n → BlockDir) : Prop :=
  ∃ next : Fin m × Fin n → Fin m × Fin n, (∀ u, ((next u).1 : ℤ) = (u.1 : ℤ) + (g u.1 u.2).delta.1
    ∧ ((next u).2 : ℤ) = (u.2 : ℤ) + (g u.1 u.2).delta.2) ∧ Function.Bijective next ∧
    (∀ w u, next w = u →
      BlockDir.isCompatiblePair ((u.1 : ℤ), (u.2 : ℤ)) (g w.1 w.2) (g u.1 u.2) = true)

private lemma isValidGrid_of_pred {m n : ℕ} {g : Fin m → Fin n → BlockDir}
    (hb : ∀ u : Fin m × Fin n, 0 ≤ (u.1 : ℤ) + (g u.1 u.2).delta.1 ∧
      (u.1 : ℤ) + (g u.1 u.2).delta.1 < m ∧ 0 ≤ (u.2 : ℤ) + (g u.1 u.2).delta.2 ∧
      (u.2 : ℤ) + (g u.1 u.2).delta.2 < n)
    (hp : ∀ u : Fin m × Fin n, ∃ w : Fin m × Fin n,
      (w.1 : ℤ) + (g w.1 w.2).delta.1 = u.1 ∧ (w.2 : ℤ) + (g w.1 w.2).delta.2 = u.2 ∧
      BlockDir.isCompatiblePair ((u.1 : ℤ), (u.2 : ℤ)) (g w.1 w.2) (g u.1 u.2) = true) :
    IsValidBlockDirGrid m n g := by
  let next (u : Fin m × Fin n) : Fin m × Fin n :=
    (⟨((u.1 : ℤ) + (g u.1 u.2).delta.1).toNat, by have := hb u; omega⟩,
     ⟨((u.2 : ℤ) + (g u.1 u.2).delta.2).toNat, by have := hb u; omega⟩)
  have hn (u) : ((next u).1 : ℤ) = (u.1 : ℤ) + (g u.1 u.2).delta.1 ∧ ((next u).2 : ℤ) =
      (u.2 : ℤ) + (g u.1 u.2).delta.2 := by have := hb u; dsimp [next]; omega
  have hs : Function.Surjective next := fun u ↦
    let ⟨w, _⟩ := hp u; have := hn w; ⟨w, by ext <;> omega⟩
  have hi : Function.Injective next := fun a b hab ↦ Finset.injOn_of_surjOn_of_card_le
    (s := Finset.univ ×ˢ Finset.univ) (t := Finset.univ ×ˢ Finset.univ) next (by simp)
    (fun u _ ↦ let ⟨w, hw⟩ := hs u; ⟨w, by simp, hw⟩) le_rfl (by simp) (by simp) hab
  refine ⟨next, hn, ⟨hi, hs⟩, fun w u hnw ↦ ?_⟩; rcases hp u with ⟨w', _, _, hc⟩
  rwa [hi (hnw.trans (show next w' = u by have := hn w'; ext <;> omega).symm)]

private def finpartitionOfValidGrid {m n : ℕ} {g : Fin m → Fin n → BlockDir}
    (hg : IsValidBlockDirGrid m n g) : Finpartition (rectBoard (2 * m) (2 * n)) :=
  let grid : Finset (Fin m × Fin n) := Finset.univ ×ˢ Finset.univ
  let cellFn (u : Fin m × Fin n) :=
    (tetrominoOfBlockEdge ((u.1 : ℤ), (u.2 : ℤ)) (g u.1 u.2)).cells
  have hdisj : (grid.image cellFn : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id := by
    intro _ hA _ hC hAC
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
    obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC)
    have hu_ne : u₁ ≠ u₂ := fun h ↦ hAC (congrArg cellFn h)
    dsimp only [Function.onFun, id_eq]; rw [Finset.disjoint_left]; intro p hp₁ hp₂
    rcases hg with ⟨next, hnext, hbij, hcompat⟩
    let bk (a : Fin m × Fin n) : ℤ × ℤ := ((a.1 : ℤ), (a.2 : ℤ))
    have hsub (a) (ha : p ∈ cellFn a) :
        p ∈ blockCells (bk a) ∨ p ∈ blockCells (bk (next a)) := by
      have hs := (isWalkupValid_tetrominoOfBlockEdge _ _).cells_subset_majority_union_minority ha
      rwa [majorityBlock_tetrominoOfBlockEdge, minorityBlock_tetrominoOfBlockEdge,
        (hnext a).1.symm, (hnext a).2.symm, Finset.mem_union] at hs
    have blk {a b} (ha : p ∈ blockCells (bk a)) (hb : p ∈ blockCells (bk b)) : a = b := by
      rw [mem_blockCells] at ha hb; dsimp [bk] at *; ext <;> omega
    have hmix {a b} (ha : p ∈ cellFn a) (hb : p ∈ cellFn b) (hma : p ∈ blockCells (bk a))
        (hnb : p ∈ blockCells (bk (next b))) : False := by
      have hnw := blk hnb hma
      have hd := (disjoint_blockCells_iff_isCompatiblePair (bk a) (g b.1 b.2) (g a.1 a.2)).mpr
        (hcompat b a hnw)
      rw [show ((bk a).1 - (g b.1 b.2).delta.1, (bk a).2 - (g b.1 b.2).delta.2) = bk b from by
        have := hnext b; rw [hnw] at this; dsimp [bk]; ext <;> omega] at hd
      exact Finset.disjoint_left.mp hd
        (Finset.mem_inter.mpr ⟨hb, hma⟩) (Finset.mem_inter.mpr ⟨ha, hma⟩)
    rcases hsub u₁ hp₁ with h1 | h1 <;> rcases hsub u₂ hp₂ with h2 | h2
    exacts [hu_ne (blk h1 h2), hmix hp₁ hp₂ h1 h2, hmix hp₂ hp₁ h2 h1, hu_ne (hbij.1 (blk h1 h2))]
  { parts := grid.image cellFn, supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr hdisj
    sup_parts := by
      rcases hg with ⟨next, hnext_eq, _, _⟩
      refine Finset.eq_of_subset_of_card_le (fun p hp ↦ ?_) ?_
      · rw [Finset.sup_eq_biUnion, Finset.mem_biUnion] at hp; rcases hp with ⟨_, hp', hpp⟩
        rcases Finset.mem_image.mp hp' with ⟨u, _, rfl⟩
        have hc := (isWalkupValid_tetrominoOfBlockEdge ((u.1 : ℤ), (u.2 : ℤ))
          (g u.1 u.2)).cells_subset_majority_union_minority hpp
        simp only [majorityBlock_tetrominoOfBlockEdge, minorityBlock_tetrominoOfBlockEdge,
          Finset.mem_union, mem_blockCells] at hc
        have := hnext_eq u; rw [mem_rectBoard]; rcases hc with hc | hc <;> omega
      · rw [Finset.sup_eq_biUnion, Finset.card_biUnion hdisj,
          Finset.sum_image fun _ _ _ _ hEq ↦ by
            have hm := congrArg Tetromino.majorityBlock (Tetromino.cells_injective hEq)
            simp only [majorityBlock_tetrominoOfBlockEdge] at hm; ext <;> simp_all,
          card_rectBoard,
          Finset.sum_const_nat fun _ _ ↦ by simpa only [id_eq] using Tetromino.card_cells _,
          show 2 * m * (2 * n) = m * n * 4 by ring]; simp [grid]
    bot_notMem := fun hbot ↦
      (Finset.mem_image.mp hbot).elim fun _ ⟨_, hu⟩ ↦ (Tetromino.cells_nonempty _).ne_empty hu }

private lemma isTetrominoTiling_validGrid {m n : ℕ} {g : Fin m → Fin n → BlockDir}
    (hg : IsValidBlockDirGrid m n g) : (finpartitionOfValidGrid hg).IsTetrominoTiling :=
  fun _ hp ↦ by rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; exact ⟨_, rfl⟩

private lemma mem_parts_validGrid_iff {m n : ℕ} {g : Fin m → Fin n → BlockDir}
    (hg : IsValidBlockDirGrid m n g) (part : Finset (ℤ × ℤ)) :
    part ∈ (finpartitionOfValidGrid hg).parts ↔ ∃ (i : Fin m) (j : Fin n),
      part = (tetrominoOfBlockEdge ((i : ℤ), (j : ℤ)) (g i j)).cells := by
  simp only [finpartitionOfValidGrid, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists, eq_comm]

private lemma chainDirGridOfTiling_validGrid {m n : ℕ} {g : Fin m → Fin n → BlockDir}
    (hg : IsValidBlockDirGrid m n g) : chainDirGridOfTiling (finpartitionOfValidGrid hg)
      (isTetrominoTiling_validGrid hg) = g := by
  funext i j; rw [chainDirGridOfTiling_eq_chainDir (isTetrominoTiling_validGrid hg)
    ((mem_parts_validGrid_iff hg _).mpr ⟨i, j, rfl⟩) i j (majorityBlock_tetrominoOfBlockEdge _ _),
    chainDir_tetrominoOfBlockEdge]
end GridCompatibility

/-! ### The HV Cycle-Orientation Theorem -/

section HVTheorem
/-- Choice of horizontal (`true`) or vertical (`false`) edges on white antiblocks. -/
@[expose] def HVWhiteChoice (m n : ℕ) : Type := Fin (m - 1) → Fin (n - 1) → Bool

/-- Undirected adjacency relation of the HV chain graph on a `2m × 2n` board. -/
@[expose] def hvAdj (m n : ℕ) (h : HVWhiteChoice m n) (u v : Fin m × Fin n) : Prop :=
  let pair (a b : ℕ × ℕ) : Prop :=
    ((u.1.val, u.2.val) = a ∧ (v.1.val, v.2.val) = b) ∨
      ((u.1.val, u.2.val) = b ∧ (v.1.val, v.2.val) = a)
  ∃ (ai : Fin (m - 1)) (aj : Fin (n - 1)), ((ai.val + aj.val) % 2 = 0 ∧
      ((aj.val = 0 ∧ pair (ai.val, 0) (ai.val + 1, 0)) ∨ (aj.val + 2 = n ∧ pair (ai.val, n - 1)
        (ai.val + 1, n - 1)) ∨ (ai.val = 0 ∧ pair (0, aj.val) (0, aj.val + 1)) ∨
        (ai.val + 2 = m ∧ pair (m - 1, aj.val) (m - 1, aj.val + 1)))) ∨
      ((ai.val + aj.val) % 2 = 1 ∧ if h ai aj = true
        then pair (ai.val, aj.val) (ai.val + 1, aj.val) ∨
          pair (ai.val, aj.val + 1) (ai.val + 1, aj.val + 1)
        else pair (ai.val, aj.val) (ai.val, aj.val + 1) ∨
          pair (ai.val + 1, aj.val) (ai.val + 1, aj.val + 1))

/-- Definitional unfolding of `Combinatorics.Grid.hvAdj`. -/
theorem hvAdj_def (m n : ℕ) (h : HVWhiteChoice m n) (u v : Fin m × Fin n) : hvAdj m n h u v =
    let pair (a b : ℕ × ℕ) : Prop :=
      ((u.1.val, u.2.val) = a ∧ (v.1.val, v.2.val) = b) ∨
        ((u.1.val, u.2.val) = b ∧ (v.1.val, v.2.val) = a)
    ∃ (ai : Fin (m - 1)) (aj : Fin (n - 1)), ((ai.val + aj.val) % 2 = 0 ∧
        ((aj.val = 0 ∧ pair (ai.val, 0) (ai.val + 1, 0)) ∨ (aj.val + 2 = n ∧ pair (ai.val, n - 1)
          (ai.val + 1, n - 1)) ∨ (ai.val = 0 ∧ pair (0, aj.val) (0, aj.val + 1)) ∨
          (ai.val + 2 = m ∧ pair (m - 1, aj.val) (m - 1, aj.val + 1)))) ∨
        ((ai.val + aj.val) % 2 = 1 ∧ if h ai aj = true
          then pair (ai.val, aj.val) (ai.val + 1, aj.val) ∨
            pair (ai.val, aj.val + 1) (ai.val + 1, aj.val + 1)
          else pair (ai.val, aj.val) (ai.val, aj.val + 1) ∨
            pair (ai.val + 1, aj.val) (ai.val + 1, aj.val + 1)) := rfl

private lemma fin_mk_eq {k a : ℕ} (ha : a < k) (b : Fin k) (h : a = b.val) :
    (⟨a, ha⟩ : Fin k) = b := Fin.ext h

/-- The HV chain-graph adjacency relation is symmetric. -/
theorem hvAdj_symm {m n : ℕ} {h : HVWhiteChoice m n} {u v : Fin m × Fin n}
    (huv : hvAdj m n h u v) : hvAdj m n h v u := by
  rcases huv with ⟨ai, aj, ⟨hp, hbg⟩ | ⟨hp, hwc⟩⟩
  · refine ⟨ai, aj, .inl ⟨hp, ?_⟩⟩
    rcases hbg with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    exacts [.inl ⟨h1, by tauto⟩, .inr (.inl ⟨h1, by tauto⟩),
      .inr (.inr (.inl ⟨h1, by tauto⟩)), .inr (.inr (.inr ⟨h1, by tauto⟩))]
  · exact ⟨ai, aj, .inr ⟨hp, by split_ifs at hwc ⊢ <;> tauto⟩⟩

/-- The HV chain graph is loopless. -/
theorem hvAdj_irrefl {m n : ℕ} {h : HVWhiteChoice m n} (u : Fin m × Fin n) :
    ¬ hvAdj m n h u u := by
  rintro ⟨_, _, ⟨_, hbg⟩ | ⟨_, hwc⟩⟩
  · rcases hbg with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> (have := a.symm.trans b; simp at this)
  · split_ifs at hwc <;> rcases hwc with h | h <;>
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> (have := a.symm.trans b; simp at this)

private lemma hvAdj_swap_iff {m n : ℕ} (h : HVWhiteChoice m n) (u v : Fin m × Fin n) :
    hvAdj n m (fun aj ai ↦ !(h ai aj)) (u.2, u.1) (v.2, v.1) ↔ hvAdj m n h u v := by
  have swap_of {m n : ℕ} {h : HVWhiteChoice m n} {u v : Fin m × Fin n} (huv : hvAdj m n h u v) :
      hvAdj n m (fun aj ai ↦ !(h ai aj)) (u.2, u.1) (v.2, v.1) := by
    rcases huv with ⟨ai, aj, ⟨hp, hbg⟩ | ⟨hp, hw⟩⟩
    · refine ⟨aj, ai, .inl ⟨by omega, ?_⟩⟩
      rcases hbg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Prod.mk.injEq] at h2 ⊢
      exacts [.inr (.inr (.inl ⟨h1, by tauto⟩)), .inr (.inr (.inr ⟨h1, by tauto⟩)),
        .inl ⟨h1, by tauto⟩, .inr (.inl ⟨h1, by tauto⟩)]
    · refine ⟨aj, ai, .inr ⟨by omega, ?_⟩⟩
      cases hval : h ai aj <;> simp only [hval, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, Prod.mk.injEq] at hw ⊢ <;> tauto
  refine ⟨fun H ↦ ?_, swap_of⟩
  simpa only [show (fun ai aj ↦ !(!(h ai aj))) = h by funext _ _; simp] using swap_of H

/-- Characterization of horizontal edges `(i, j) — (i + 1, j)` in `hvAdj` on a `2m × 2n`
board. -/
theorem hvAdj_horiz_iff {m n : ℕ} (_hm : 0 < m) (hn : 0 < n) (_hme : Even m) (hne : Even n)
    (h : HVWhiteChoice m n) {i : ℕ} (hi : i + 1 < m) (j : Fin n) :
    hvAdj m n h (⟨i, by omega⟩, j) (⟨i + 1, hi⟩, j) ↔
      (i % 2 = 0 ∧ (j.val = 0 ∨ j.val + 1 = n)) ∨
      (∃ hj : j.val < n - 1, (i + j.val) % 2 = 1 ∧ h ⟨i, by omega⟩ ⟨j.val, hj⟩ = true) ∨
      (∃ hj0 : 0 < j.val, (i + j.val) % 2 = 0 ∧ h ⟨i, by omega⟩ ⟨j.val - 1, by omega⟩ = true) := by
  have ⟨_, _⟩ := hne; constructor
  · rintro ⟨ai, aj, ⟨_, hbg⟩ | ⟨_, hwc⟩⟩ <;> have := ai.isLt <;> have := aj.isLt
    · rcases hbg with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;>
        simp only [Prod.mk.injEq] at * <;> first | (exfalso; omega) | (left; omega)
    · split_ifs at hwc <;> rcases hwc with (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩) <;>
        simp only [Prod.mk.injEq] at * <;> first
        | (exfalso; omega)
        | exact .inr (.inl ⟨by omega, by omega,
            by rwa [fin_mk_eq _ ai (by omega), fin_mk_eq _ aj (by omega)]⟩)
        | exact .inr (.inr ⟨by omega, by omega,
            by rwa [fin_mk_eq _ ai (by omega), fin_mk_eq _ aj (by omega)]⟩)
  · rintro (⟨_, hj0 | hj1⟩ | ⟨hj, _, hval⟩ | ⟨hj0, _, hval⟩)
    · exact ⟨⟨i, by omega⟩, ⟨0, by omega⟩, .inl ⟨by dsimp; omega, .inl ⟨rfl, by simp [hj0]⟩⟩⟩
    · exact ⟨⟨i, by omega⟩, ⟨n - 2, by omega⟩, .inl ⟨by dsimp; omega,
        .inr (.inl ⟨by dsimp; omega, .inl (by simp; omega)⟩)⟩⟩
    · exact ⟨⟨i, by omega⟩, ⟨j.val, hj⟩, .inr ⟨by dsimp; omega, by simp [hval]⟩⟩
    · exact ⟨⟨i, by omega⟩, ⟨j.val - 1, by omega⟩, .inr ⟨by dsimp; omega,
        by simp only [hval, ↓reduceIte]; exact .inr (.inl (by simp; omega))⟩⟩

/-- Characterization of vertical edges `(i, j) — (i, j + 1)` in `hvAdj` on a `2m × 2n` board. -/
theorem hvAdj_vert_iff {m n : ℕ} (hm : 0 < m) (_hn : 0 < n) (hme : Even m) (_hne : Even n)
    (h : HVWhiteChoice m n) (i : Fin m) {j : ℕ} (hj : j + 1 < n) :
    hvAdj m n h (i, ⟨j, by omega⟩) (i, ⟨j + 1, hj⟩) ↔
      (j % 2 = 0 ∧ (i.val = 0 ∨ i.val + 1 = m)) ∨
      (∃ hi : i.val < m - 1, (i.val + j) % 2 = 1 ∧ h ⟨i.val, hi⟩ ⟨j, by omega⟩ = false) ∨
      (∃ hi0 : 0 < i.val, (i.val + j) % 2 = 0 ∧ h ⟨i.val - 1, by omega⟩ ⟨j, by omega⟩ = false) := by
  have H := hvAdj_horiz_iff _hn hm _hne hme (fun aj ai ↦ !(h ai aj) : HVWhiteChoice n m) hj i
  rw [← hvAdj_swap_iff]; dsimp only; rw [H]; simp only [Nat.add_comm j, Bool.not_eq_true']

/-- Cycle orientation predicate for `g` on the HV chain graph `hvAdj m n h`. -/
def IsCycleOrientationOfHV (m n : ℕ) (h : HVWhiteChoice m n)
    (g : Fin m → Fin n → BlockDir) : Prop := ∃ next : Fin m × Fin n → Fin m × Fin n,
  (∀ u : Fin m × Fin n, ((next u).1 : ℤ) = (u.1 : ℤ) + (g u.1 u.2).delta.1 ∧
    ((next u).2 : ℤ) = (u.2 : ℤ) + (g u.1 u.2).delta.2) ∧
  (∀ u : Fin m × Fin n, hvAdj m n h u (next u)) ∧ Function.Bijective next ∧
  (∀ u : Fin m × Fin n, next (next u) ≠ u)

/-- Definitional unfolding of `Combinatorics.Grid.IsCycleOrientationOfHV`. -/
theorem isCycleOrientationOfHV_def (m n : ℕ) (h : HVWhiteChoice m n)
    (g : Fin m → Fin n → BlockDir) : IsCycleOrientationOfHV m n h g = ∃ next : Fin m × Fin n →
      Fin m × Fin n, (∀ u : Fin m × Fin n, ((next u).1 : ℤ) = (u.1 : ℤ) + (g u.1 u.2).delta.1 ∧
        ((next u).2 : ℤ) = (u.2 : ℤ) + (g u.1 u.2).delta.2) ∧
      (∀ u : Fin m × Fin n, hvAdj m n h u (next u)) ∧ Function.Bijective next ∧
      (∀ u : Fin m × Fin n, next (next u) ≠ u) := by rfl

/-- Equivalence characterization of `Combinatorics.Grid.IsCycleOrientationOfHV`. -/
theorem isCycleOrientationOfHV_iff {m n : ℕ} {h : HVWhiteChoice m n}
    {g : Fin m → Fin n → BlockDir} : IsCycleOrientationOfHV m n h g ↔ ∃ next : Fin m × Fin n →
      Fin m × Fin n, (∀ u : Fin m × Fin n, ((next u).1 : ℤ) = (u.1 : ℤ) + (g u.1 u.2).delta.1 ∧
        ((next u).2 : ℤ) = (u.2 : ℤ) + (g u.1 u.2).delta.2) ∧
      (∀ u : Fin m × Fin n, hvAdj m n h u (next u)) ∧ Function.Bijective next ∧
      (∀ u : Fin m × Fin n, next (next u) ≠ u) := by rfl

private def hvEdgeDir {m n : ℕ} (h : HVWhiteChoice m n) (u : Fin m × Fin n) (bd : BlockDir) :
    Prop := ∃ v : Fin m × Fin n,
  ((v.1 : ℤ) = (u.1 : ℤ) + bd.delta.1 ∧ (v.2 : ℤ) = (u.2 : ℤ) + bd.delta.2) ∧ hvAdj m n h u v

private lemma hvEdgeDir_h_white {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hme : Even m) (hne : Even n)
    (h : HVWhiteChoice m n) {i j : ℕ} (hi : i < m) (hj : j < n) {d : BlockDir}
    (hd : d = .e ∨ d = .w) (he : hvEdgeDir h (⟨i, hi⟩, ⟨j, hj⟩) d) :
    ∃ ai : Fin (m - 1), (if d = .e then i = ai.val else i = ai.val + 1) ∧ ∀ aj : Fin (n - 1),
      (ai.val + aj.val) % 2 = 1 → (j = aj.val ∨ j = aj.val + 1) → h ai aj = true := by
  rcases he with ⟨⟨vx, vy⟩, ⟨hx, hy⟩, ha⟩; have ⟨_, _⟩ := hne; have := vx.isLt; have := vy.isLt
  have step {a : ℕ} (ha1 : a + 1 < m) (hadj : hvAdj m n h (⟨a, by omega⟩, ⟨j, hj⟩)
      (⟨a + 1, ha1⟩, ⟨j, hj⟩)) : ∃ ai : Fin (m - 1), a = ai.val ∧ ∀ aj : Fin (n - 1),
      (ai.val + aj.val) % 2 = 1 → (j = aj.val ∨ j = aj.val + 1) → h ai aj = true := by
    rw [hvAdj_horiz_iff hm hn hme hne h ha1 ⟨j, hj⟩] at hadj
    refine ⟨⟨a, by omega⟩, rfl, fun aj _ _ ↦ ?_⟩; have := aj.isLt
    rcases hadj with ⟨_, _⟩ | ⟨_, _, ht⟩ | ⟨_, _, ht⟩ <;>
      first | (exfalso; dsimp at *; omega) | rwa [fin_mk_eq _ aj (by dsimp at *; omega)] at ht
  rcases hd with rfl | rfl <;> simp only [BlockDir.delta_e, BlockDir.delta_w] at hx hy
  · exact step (by omega) (by convert ha <;> omega)
  · obtain ⟨ai, _, hh⟩ := step (a := i - 1) (by omega) (by convert hvAdj_symm ha <;> omega)
    exact ⟨ai, by dsimp; omega, hh⟩

/-- Backward HV theorem: a cycle orientation `g` of `hvAdj m n h` on a `2m × 2n` board induces
an exact T-tetromino tiling of `rectBoard (2 * m) (2 * n)`. -/
def finpartitionOfCycleOrientationHV {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hme : Even m) (hne : Even n) (h : HVWhiteChoice m n) (g : Fin m → Fin n → BlockDir)
    (hg : IsCycleOrientationOfHV m n h g) : Finpartition (rectBoard (2 * m) (2 * n)) :=
  finpartitionOfValidGrid <| by
    rcases hg with ⟨next, hnext_eq, hadj, hbij, hno2⟩
    refine ⟨next, hnext_eq, hbij, fun w u hnw ↦ ?_⟩
    have ho : hvEdgeDir h u (g u.1 u.2) := ⟨next u, hnext_eq u, hadj u⟩
    have hi : hvEdgeDir h u (g w.1 w.2).opp := ⟨w, by
      have := hnext_eq w; rw [hnw] at this; simp only [BlockDir.delta_opp]; constructor <;> omega,
      hvAdj_symm (hnw ▸ hadj w)⟩
    have hne_dir : (g w.1 w.2).opp ≠ g u.1 u.2 := fun heq ↦ hno2 w (by
      have h1 := congrArg BlockDir.delta heq; have h2 := hnext_eq w; have h3 := hnext_eq u
      rw [hnw] at *; simp only [BlockDir.delta_opp, Prod.ext_iff] at h1 h2 h3
      ext <;> dsimp at * <;> omega)
    rcases u with ⟨⟨i, hi'⟩, ⟨j, hj'⟩⟩
    have hperp {P : Prop} {dH dV : BlockDir} (hdH : dH = .e ∨ dH = .w) (hdV : dV = .s ∨ dV = .n)
        (hH : hvEdgeDir h (⟨i, hi'⟩, ⟨j, hj'⟩) dH) (hV : hvEdgeDir h (⟨i, hi'⟩, ⟨j, hj'⟩) dV)
        (hpar : ((i : ℤ) + (j : ℤ)) % 2 = if (dH == .e) == (dV == .s) then 1 else 0) : P := by
      obtain ⟨ai, hai, hht⟩ := hvEdgeDir_h_white hm hn hme hne h hi' hj' hdH hH
      rcases hV with ⟨⟨vx, vy⟩, ⟨hx, hy⟩, ha⟩
      obtain ⟨aj, haj, hhf⟩ := hvEdgeDir_h_white hn hm hne hme (fun aj ai ↦ !(h ai aj)) hj' hi'
        (d := dV.swap) (by rcases hdV with rfl | rfl <;> simp)
        ⟨(vy, vx), ⟨by simp [hy], by simp [hx]⟩, (hvAdj_swap_iff h _ _).mpr ha⟩
      rcases hdH with rfl | rfl <;> rcases hdV with rfl | rfl <;> dsimp at hai haj hpar <;>
        · have := hht aj (by omega) (by simp [haj])
          have := hhf ai (by omega) (by simp [hai]); simp_all
    dsimp only [BlockDir.isCompatiblePair]
    cases hw : g w.1 w.2 <;> cases hu : g ⟨i, hi'⟩ ⟨j, hj'⟩ <;>
      simp only [hw, hu, BlockDir.opp] at hi ho hne_dir ⊢ <;> split_ifs <;> first
      | decide | exact absurd rfl hne_dir
      | exact hperp (by decide) (by decide) ho hi (by dsimp at *; omega)
      | exact hperp (by decide) (by decide) hi ho (by dsimp at *; omega)

/-- The partition `finpartitionOfCycleOrientationHV` is an exact T-tetromino tiling. -/
theorem isTetrominoTiling_finpartitionOfCycleOrientationHV {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hme : Even m) (hne : Even n) (h : HVWhiteChoice m n) (g : Fin m → Fin n → BlockDir)
    (hg : IsCycleOrientationOfHV m n h g) :
    (finpartitionOfCycleOrientationHV hm hn hme hne h g hg).IsTetrominoTiling :=
  isTetrominoTiling_validGrid _

/-- Membership characterization for the parts of `finpartitionOfCycleOrientationHV`. -/
theorem mem_parts_finpartitionOfCycleOrientationHV_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hme : Even m) (hne : Even n) (h : HVWhiteChoice m n) (g : Fin m → Fin n → BlockDir)
    (hg : IsCycleOrientationOfHV m n h g) (part : Finset (ℤ × ℤ)) :
    part ∈ (finpartitionOfCycleOrientationHV hm hn hme hne h g hg).parts ↔
      ∃ (i : Fin m) (j : Fin n),
        part = (tetrominoOfBlockEdge ((i : ℤ), (j : ℤ)) (g i j)).cells :=
  mem_parts_validGrid_iff _ part

/-- Extracting the chain graph of `finpartitionOfCycleOrientationHV` recovers `g`. -/
theorem chainDirGridOfTiling_finpartitionOfCycleOrientationHV {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hme : Even m) (hne : Even n) (h : HVWhiteChoice m n) (g : Fin m → Fin n → BlockDir)
    (hg : IsCycleOrientationOfHV m n h g) :
    chainDirGridOfTiling (finpartitionOfCycleOrientationHV hm hn hme hne h g hg)
      (isTetrominoTiling_finpartitionOfCycleOrientationHV hm hn hme hne h g hg) = g :=
  chainDirGridOfTiling_validGrid _

private lemma validGrid_white_compat {m n : ℕ} {g : Fin m → Fin n → BlockDir}
    (hg : IsValidBlockDirGrid m n g) {ai aj : ℕ} (hai : ai + 1 < m) (haj : aj + 1 < n)
    (hp : (ai + aj) % 2 = 1) :
    let h0 := decide (g ⟨ai, by omega⟩ ⟨aj, by omega⟩ = .e ∨ g ⟨ai + 1, hai⟩ ⟨aj, by omega⟩ = .w)
    ((g ⟨ai, by omega⟩ ⟨aj + 1, haj⟩ = .e ∨ g ⟨ai + 1, hai⟩ ⟨aj + 1, haj⟩ = .w) → h0 = true) ∧
    ((g ⟨ai, by omega⟩ ⟨aj, by omega⟩ = .s ∨ g ⟨ai, by omega⟩ ⟨aj + 1, haj⟩ = .n) → h0 = false) ∧
    ((g ⟨ai + 1, hai⟩ ⟨aj, by omega⟩ = .s ∨ g ⟨ai + 1, hai⟩ ⟨aj + 1, haj⟩ = .n) →
      h0 = false) := by
  rcases hg with ⟨next, hnext, hbij, hcompat⟩
  let st (u v : Fin m × Fin n) (d : BlockDir) : Prop :=
    (v.1 : ℤ) = (u.1 : ℤ) + d.delta.1 ∧ (v.2 : ℤ) = (u.2 : ℤ) + d.delta.2
  let q (dx dy : ℕ) (hx : ai + dx < m := by omega) (hy : aj + dy < n := by omega) :
      Fin m × Fin n := (⟨ai + dx, hx⟩, ⟨aj + dy, hy⟩)
  have xor (u v₁ v₂ : Fin m × Fin n) {d₁ d₂ : BlockDir} (hp :
      ((u.1.val + u.2.val) % 2 = 0 ∧ (d₁ = .e ∧ d₂ = .n ∨ d₁ = .w ∧ d₂ = .s)) ∨
      ((u.1.val + u.2.val) % 2 = 1 ∧ (d₁ = .w ∧ d₂ = .n ∨ d₁ = .e ∧ d₂ = .s)))
      (hv₁ : st u v₁ d₁ := by simp [st, q]) (hv₂ : st u v₂ d₂ := by simp [st, q]) :
      (g u.1 u.2 = d₁ ∨ g v₁.1 v₁.2 = d₁.opp) ↔ ¬ (g u.1 u.2 = d₂ ∨ g v₂.1 v₂.2 = d₂.opp) := by
    obtain ⟨w, hw⟩ := hbij.2 u; have hc := hcompat w u hw
    have he (v : Fin m × Fin n) (bd : BlockDir) (hv : st u v bd) :
        (g u.1 u.2 = bd ∨ g v.1 v.2 = bd.opp) ↔ (bd = g u.1 u.2 ∨ bd = (g w.1 w.2).opp) :=
      or_congr eq_comm ⟨fun h2 ↦ by
        have := hnext v; rw [h2, BlockDir.delta_opp] at this
        rw [← hbij.1 ((by ext <;> omega : next v = u).trans hw.symm), h2, BlockDir.opp_opp],
      fun h2 ↦ by
        have := hnext w; rw [hw] at this; have hd := congrArg BlockDir.delta h2
        simp only [BlockDir.delta_opp, Prod.ext_iff] at hd
        rw [← (by ext <;> omega : w = v), h2, BlockDir.opp_opp]⟩
    rw [he v₁ d₁ hv₁, he v₂ d₂ hv₂]; dsimp only [BlockDir.isCompatiblePair] at hc
    rcases hp with ⟨_, h12⟩ | ⟨_, h12⟩ <;> [rw [ite_eq_left_iff.mpr (by omega)] at hc;
      rw [ite_eq_right_iff.mpr (by omega)] at hc] <;> rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      cases hgu : g u.1 u.2 <;> cases hgw : g w.1 w.2 <;> simp_all [BlockDir.opp]
  have h1 := xor (q 0 0) (q 1 0) (q 0 1) (.inr ⟨by dsimp [q]; omega, .inr ⟨rfl, rfl⟩⟩)
  have h2 := xor (q 0 1) (q 1 1) (q 0 0) (.inl ⟨by dsimp [q]; omega, .inl ⟨rfl, rfl⟩⟩)
  have h3 := xor (q 1 0) (q 0 0) (q 1 1) (.inl ⟨by dsimp [q]; omega, .inr ⟨rfl, rfl⟩⟩)
  simp only [q, BlockDir.opp, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 h3 ⊢
  exact ⟨fun hb ↦ h1.mpr (mt Or.symm (h2.mp hb)), fun hs he ↦ h1.mp he hs,
    fun hr ht ↦ h3.mp (.symm ht) hr⟩
end HVTheorem
end Combinatorics.Grid

namespace Finpartition
open Combinatorics.Grid

/-- Forward HV theorem: every exact T-tetromino tiling `P` of `rectBoard (2 * m) (2 * n)`
(`0 < m`, `0 < n`, `Even m`, `Even n`) induces a cycle orientation of `hvAdj m n h` for some
`h : HVWhiteChoice m n`. -/
theorem IsTetrominoTiling.exists_hvWhiteChoice {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hme : Even m) (hne : Even n) {P : Finpartition (rectBoard (2 * m) (2 * n))}
    (hP : P.IsTetrominoTiling) :
    ∃ h : HVWhiteChoice m n, IsCycleOrientationOfHV m n h (chainDirGridOfTiling P hP) := by
  have ⟨_, _⟩ := hme; have ⟨_, _⟩ := hne; let g := chainDirGridOfTiling P hP
  have hg' : IsValidBlockDirGrid m n g := isValidGrid_of_pred
      (fun u ↦ chainDirGridOfTiling_step_in_bounds hP u.1 u.2) fun u ↦ by
    have ht_u := tetrominoOfBlockEdge_chainDirGridOfTiling_mem hP u.1 u.2
    have hv_u := isWalkupValid_tetrominoOfBlockEdge ((u.1 : ℤ), (u.2 : ℤ)) (g u.1 u.2)
    obtain ⟨p, hp1, hp2⟩ := Finset.not_subset.mp fun hs ↦ by
      have := hv_u.card_inter_majorityBlock
      rw [majorityBlock_tetrominoOfBlockEdge, Finset.inter_eq_right.mpr hs,
        card_blockCells] at this; omega
    rw [mem_blockCells] at hp1
    rcases P.exists_mem (mem_rectBoard.mpr (by omega) : p ∈ _) with ⟨_, hpart, hp_part⟩
    rcases hP _ hpart with ⟨t', rfl⟩; have hv' := hP.walkupValid hpart
    have hmin : t'.minorityBlock = ((u.1 : ℤ), (u.2 : ℤ)) := by
      rcases Finset.mem_union.mp (hv'.cells_subset_majority_union_minority hp_part) with hm | hm
      · rw [mem_blockCells] at hm; exact absurd (eq_of_majorityBlock_eq hpart ht_u hv' hv_u (by
          simp only [majorityBlock_tetrominoOfBlockEdge]; ext <;> dsimp <;> omega) ▸ hp_part) hp2
      · rw [mem_blockCells] at hm; ext <;> dsimp <;> omega
    have hb' := (blockCells_coords_in_bounds hpart hv').1
    let w : Fin m × Fin n :=
      (⟨t'.majorityBlock.1.toNat, by omega⟩, ⟨t'.majorityBlock.2.toNat, by omega⟩)
    have hw_eq : ((w.1 : ℤ), (w.2 : ℤ)) = t'.majorityBlock := by ext <;> dsimp [w] <;> omega
    have hcd : g w.1 w.2 = t'.chainDir :=
      chainDirGridOfTiling_eq_chainDir hP hpart w.1 w.2 hw_eq.symm
    have hw_min := hv'.minorityBlock_eq_majorityBlock_add_delta
    rw [hmin, ← hcd, ← hw_eq] at hw_min; rcases Prod.ext_iff.mp hw_min with ⟨h1, h2⟩
    refine ⟨w, h1.symm, h2.symm, (disjoint_blockCells_iff_isCompatiblePair _ _ _).mp ?_⟩
    rw [show ((u.1 : ℤ) - (g w.1 w.2).delta.1, (u.2 : ℤ) - (g w.1 w.2).delta.2) = t'.majorityBlock
        from by rw [← hw_eq]; ext <;> dsimp <;> omega, hcd,
      tetrominoOfBlockEdge_majorityBlock_chainDir hv']
    exact (P.supIndep.pairwiseDisjoint hpart ht_u fun h ↦ hp2 (h ▸ hp_part)).mono
      Finset.inter_subset_left Finset.inter_subset_left
  have ⟨next, hnext_eq, hbij, hcompat⟩ := hg'
  let h : HVWhiteChoice m n := fun ai aj ↦ decide
    (g ⟨ai.val, by omega⟩ ⟨aj.val, by omega⟩ = .e ∨
      g ⟨ai.val + 1, by omega⟩ ⟨aj.val, by omega⟩ = .w)
  refine ⟨h, next, hnext_eq, ?_, hbij, fun u h2 ↦ ?_⟩
  · have hadjH (i : ℕ) (hi : i + 1 < m) (j : Fin n) (hd : g ⟨i, by omega⟩ j = .e ∨
        g ⟨i + 1, hi⟩ j = .w) : hvAdj m n h (⟨i, by omega⟩, j) (⟨i + 1, hi⟩, j) := by
      have := j.isLt; rw [hvAdj_horiz_iff hm hn hme hne h hi j]
      by_cases hbd : i % 2 = 0 ∧ (j.val = 0 ∨ j.val + 1 = n); · exact .inl hbd
      by_cases hpar : (i + j.val) % 2 = 1
      · exact .inr (.inl ⟨by omega, hpar, by simpa [h] using hd⟩)
      · have hjj : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        exact .inr (.inr ⟨by omega, by omega, (validGrid_white_compat hg' (ai := i)
          (aj := j.val - 1) hi (by omega) (by omega)).1 (by rwa [hjj])⟩)
    have hadjV (i : Fin m) (j : ℕ) (hj : j + 1 < n) (hd : g i ⟨j, by omega⟩ = .s ∨
        g i ⟨j + 1, hj⟩ = .n) : hvAdj m n h (i, ⟨j, by omega⟩) (i, ⟨j + 1, hj⟩) := by
      have := i.isLt; rw [hvAdj_vert_iff hm hn hme hne h i hj]
      by_cases hbd : j % 2 = 0 ∧ (i.val = 0 ∨ i.val + 1 = m); · exact .inl hbd
      by_cases hpar : (i.val + j) % 2 = 1
      · exact .inr (.inl ⟨by omega, hpar, (validGrid_white_compat hg' (by omega) hj hpar).2.1 hd⟩)
      · have hii : (⟨i.val - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
        exact .inr (.inr ⟨by omega, by omega, (validGrid_white_compat hg' (ai := i.val - 1)
          (aj := j) (by omega) hj (by omega)).2.2 (by rwa [hii])⟩)
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; have hu := hnext_eq (⟨i, hi⟩, ⟨j, hj⟩); dsimp only at hu
    cases hd : g ⟨i, hi⟩ ⟨j, hj⟩ <;> rw [hd] at hu <;>
      simp only [BlockDir.delta_e, BlockDir.delta_w, BlockDir.delta_s, BlockDir.delta_n] at hu
    · convert hadjH i (by omega) ⟨j, hj⟩ (.inl hd) using 1; ext <;> dsimp <;> omega
    · convert hvAdj_symm (hadjH (i - 1) (by omega) ⟨j, hj⟩
        (.inr (by convert hd; omega))) using 1 <;> ext <;> dsimp <;> omega
    · convert hadjV ⟨i, hi⟩ j (by omega) (.inl hd) using 1; ext <;> dsimp <;> omega
    · convert hvAdj_symm (hadjV ⟨i, hi⟩ (j - 1) (by omega)
        (.inr (by convert hd; omega))) using 1 <;> ext <;> dsimp <;> omega
  · have hdir : g (next u).1 (next u).2 = (g u.1 u.2).opp := BlockDir.delta_injective (by
      have hu1 := hnext_eq u; have hu2 := hnext_eq (next u); rw [h2] at hu2
      rw [BlockDir.delta_opp]; ext <;> dsimp <;> omega)
    have hc := hdir ▸ hcompat (next u) u h2; cases hgu : g u.1 u.2 <;>
      simp only [hgu, BlockDir.isCompatiblePair, BlockDir.opp] at hc <;> split_ifs at hc <;>
      simp at hc

end Finpartition

namespace Combinatorics.Grid

/-! ### Fast Decidable Block-Grid Validator, Shaded-Arrow AP Checker, and Witnesses -/

section DecidableChecker
/-- Linear-time validator for a `BlockDir` grid: checks in-bounds steps, predecessors, and local
`isCompatiblePair` compatibility. -/
@[expose] def checkBlockDirGrid (m n : ℕ) (g : Fin m → Fin n → BlockDir) : Bool :=
  (List.finRange m).all fun i ↦ (List.finRange n).all fun j ↦
    let bd := g i j; let vx := (i : ℤ) + bd.delta.1; let vy := (j : ℤ) + bd.delta.2
    decide (0 ≤ vx ∧ vx < m ∧ 0 ≤ vy ∧ vy < n) && ([BlockDir.e, .w, .s, .n].any fun dIn ↦
      (let wx := (i : ℤ) - dIn.delta.1; let wy := (j : ℤ) - dIn.delta.2
       if _ : 0 ≤ wx ∧ wx < m ∧ 0 ≤ wy ∧ wy < n then
         g ⟨wx.toNat, by omega⟩ ⟨wy.toNat, by omega⟩ == dIn
       else false) && BlockDir.isCompatiblePair (i.val, j.val) dIn bd)

/-- Definitional unfolding of `Combinatorics.Grid.checkBlockDirGrid`. -/
theorem checkBlockDirGrid_def (m n : ℕ) (g : Fin m → Fin n → BlockDir) :
    checkBlockDirGrid m n g = (List.finRange m).all (fun i ↦ (List.finRange n).all fun j ↦
      let bd := g i j; let vx := (i : ℤ) + bd.delta.1; let vy := (j : ℤ) + bd.delta.2
      decide (0 ≤ vx ∧ vx < m ∧ 0 ≤ vy ∧ vy < n) && ([BlockDir.e, .w, .s, .n].any fun dIn ↦
        (let wx := (i : ℤ) - dIn.delta.1; let wy := (j : ℤ) - dIn.delta.2
         if _ : 0 ≤ wx ∧ wx < m ∧ 0 ≤ wy ∧ wy < n then
           g ⟨wx.toNat, by omega⟩ ⟨wy.toNat, by omega⟩ == dIn
         else false) && BlockDir.isCompatiblePair (i.val, j.val) dIn bd)) := rfl

/-- Exact T-tetromino `Finpartition (rectBoard (2 * m) (2 * n))` from a validated `BlockDir`
grid. -/
def finpartitionOfBlockDirGrid (m n : ℕ) (g : Fin m → Fin n → BlockDir)
    (hg : checkBlockDirGrid m n g = true) : Finpartition (rectBoard (2 * m) (2 * n)) :=
  finpartitionOfValidGrid <| by
    simp only [checkBlockDirGrid, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.and_eq_true, decide_eq_true_iff, List.any_eq_true] at hg
    refine isValidGrid_of_pred (fun u ↦ (hg u.1 u.2).1) fun ⟨i, j⟩ ↦ ?_
    rcases (hg i j).2 with ⟨dIn, _, h1, h2⟩; split_ifs at h1; rw [beq_iff_eq] at h1
    exact ⟨⟨⟨((i : ℤ) - dIn.delta.1).toNat, by omega⟩, ⟨((j : ℤ) - dIn.delta.2).toNat,
      by omega⟩⟩, by dsimp; rw [h1]; omega, by dsimp; rw [h1]; omega, by dsimp; rwa [h1]⟩

/-- Soundness of `checkBlockDirGrid`: `finpartitionOfBlockDirGrid` is an exact tiling. -/
theorem checkBlockDirGrid_eq_true_implies {m n : ℕ} {g : Fin m → Fin n → BlockDir}
    (hg : checkBlockDirGrid m n g = true) :
    (finpartitionOfBlockDirGrid m n g hg).IsTetrominoTiling := isTetrominoTiling_validGrid _

/-- Membership characterization for the parts of `finpartitionOfBlockDirGrid`. -/
theorem mem_parts_finpartitionOfBlockDirGrid_iff {m n : ℕ} {g : Fin m → Fin n → BlockDir}
    (hg : checkBlockDirGrid m n g = true) (part : Finset (ℤ × ℤ)) :
    part ∈ (finpartitionOfBlockDirGrid m n g hg).parts ↔ ∃ (i : Fin m) (j : Fin n),
      part = (tetrominoOfBlockEdge ((i : ℤ), (j : ℤ)) (g i j)).cells :=
  mem_parts_validGrid_iff _ part

/-- Extracting the chain graph of `finpartitionOfBlockDirGrid` recovers `g`. -/
theorem chainDirGridOfTiling_finpartitionOfBlockDirGrid {m n : ℕ} {g : Fin m → Fin n → BlockDir}
    (hg : checkBlockDirGrid m n g = true) : chainDirGridOfTiling
      (finpartitionOfBlockDirGrid m n g hg) (checkBlockDirGrid_eq_true_implies hg) = g :=
  chainDirGridOfTiling_validGrid _

/-- Decidable checker returning `true` iff `3 ≤ l` and `g` has no `l`-term shaded-arrow AP. -/
@[expose] def hasNoShadedArrowAP (m n l : ℕ) (g : Fin m → Fin n → BlockDir) : Bool :=
  if l < 3 then false else (List.finRange m).all fun i ↦ (List.finRange n).all fun j ↦
    let d₀ := g i j; let s₀ := d₀.graySide (i.val, j.val)
    let ok (di dj : ℤ) : Bool := if (di == 0 && dj == 0) || ((di + dj) % 2 != 0) then true
      else !((List.range l).all fun k ↦
        let x := (i.val : ℤ) + (k : ℤ) * di; let y := (j.val : ℤ) + (k : ℤ) * dj
        if _ : 0 ≤ x ∧ x < m ∧ 0 ≤ y ∧ y < n then
          g ⟨x.toNat, by omega⟩ ⟨y.toNat, by omega⟩ == d₀ && d₀.graySide (x, y) == s₀
        else false)
    (List.range ((m - 1 - i.val) / (l - 1) + 1)).all fun di ↦
      (List.range ((n - 1 - j.val) / (l - 1) + 1)).all (fun dj ↦ ok di dj) &&
      ((di == 0) || (List.range (j.val / (l - 1))).all fun r ↦ ok di (-((r + 1 : ℕ) : ℤ)))

/-- Definitional unfolding of `Combinatorics.Grid.hasNoShadedArrowAP`. -/
theorem hasNoShadedArrowAP_def (m n l : ℕ) (g : Fin m → Fin n → BlockDir) :
    hasNoShadedArrowAP m n l g = if l < 3 then false else (List.finRange m).all fun i ↦
      (List.finRange n).all fun j ↦ let d₀ := g i j; let s₀ := d₀.graySide (i.val, j.val)
      let ok (di dj : ℤ) : Bool := if (di == 0 && dj == 0) || ((di + dj) % 2 != 0) then true
        else !((List.range l).all fun k ↦
          let x := (i.val : ℤ) + (k : ℤ) * di; let y := (j.val : ℤ) + (k : ℤ) * dj
          if _ : 0 ≤ x ∧ x < m ∧ 0 ≤ y ∧ y < n then
            g ⟨x.toNat, by omega⟩ ⟨y.toNat, by omega⟩ == d₀ && d₀.graySide (x, y) == s₀
          else false)
      (List.range ((m - 1 - i.val) / (l - 1) + 1)).all fun di ↦
        (List.range ((n - 1 - j.val) / (l - 1) + 1)).all (fun dj ↦ ok di dj) &&
        ((di == 0) || (List.range (j.val / (l - 1))).all fun r ↦ ok di (-((r + 1 : ℕ) : ℤ))) :=
  rfl

private def arrowAllTerms (m n l : ℕ) (g : Fin m → Fin n → BlockDir)
    (i : Fin m) (j : Fin n) (di dj : ℤ) : Bool := (List.range l).all fun k ↦
  let x := (i.val : ℤ) + (k : ℤ) * di; let y := (j.val : ℤ) + (k : ℤ) * dj
  if _ : 0 ≤ x ∧ x < m ∧ 0 ≤ y ∧ y < n then g ⟨x.toNat, by omega⟩ ⟨y.toNat, by omega⟩ ==
    g i j && (g i j).graySide (x, y) == (g i j).graySide (i.val, j.val) else false

private def arrowOkStep (m n l : ℕ) (g : Fin m → Fin n → BlockDir) (i : Fin m) (j : Fin n)
    (di dj : ℤ) : Bool := if (di == 0 && dj == 0) || ((di + dj) % 2 != 0) then true
  else !(arrowAllTerms m n l g i j di dj)

private lemma allArrowTerms_eq_true_iff {m n l : ℕ} (g : Fin m → Fin n → BlockDir)
    (i : Fin m) (j : Fin n) (di dj : ℤ) : arrowAllTerms m n l g i j di dj = true ↔
    ∀ k < l, ∃ (ik : Fin m) (jk : Fin n), (ik.val : ℤ) = (i.val : ℤ) + (k : ℤ) * di ∧
      (jk.val : ℤ) = (j.val : ℤ) + (k : ℤ) * dj ∧ g ik jk = g i j ∧
      (g i j).graySide (ik.val, jk.val) = (g i j).graySide (i.val, j.val) := by
  rw [arrowAllTerms, List.all_eq_true]; refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have h' := h k (List.mem_range.mpr hk); dsimp only at h'; split_ifs at h'
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h'
    exact ⟨⟨_, by omega⟩, ⟨_, by omega⟩, by dsimp; omega, by dsimp; omega, h'.1,
      (congrArg (g i j).graySide (Prod.ext (by dsimp; omega) (by dsimp; omega))).trans h'.2⟩
  · obtain ⟨ik, jk, hik, hjk, h1, h2⟩ := h k (List.mem_range.mp hk); dsimp
    rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega, by omega, by omega⟩),
      Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    exact ⟨by convert h1 <;> omega, by convert h2 <;> omega⟩

/-- Soundness and completeness of `hasNoShadedArrowAP` for `l ≥ 3`. -/
theorem hasNoShadedArrowAP_eq_true_iff_not_hasShadedArrowAP {m n l : ℕ} (hl : 3 ≤ l)
    {g : Fin m → Fin n → BlockDir} :
    hasNoShadedArrowAP m n l g = true ↔ ¬ HasShadedArrowAP m n l g := by
  rw [hasNoShadedArrowAP]; split_ifs; · omega
  change ((List.finRange m).all fun i ↦ (List.finRange n).all fun j ↦
    (List.range ((m - 1 - i.val) / (l - 1) + 1)).all fun di ↦ (List.range ((n - 1 - j.val) /
      (l - 1) + 1)).all (fun dj ↦ arrowOkStep m n l g i j di dj) && ((di == 0) ||
      (List.range (j.val / (l - 1))).all fun r ↦ arrowOkStep m n l g i j di
        (-((r + 1 : ℕ) : ℤ)))) = true ↔ _; constructor
  · intro hok ⟨u₀, dv, _, _, hdv_ne, hterms⟩
    obtain ⟨i₀, j₀, _, _, hg₀, hs₀⟩ := hterms 0 (by omega)
    obtain ⟨_, _, _, _, _, hs₁⟩ := hterms 1 (by omega)
    have hpar := parity_eq_of_graySide_eq (hs₀.trans hs₁.symm)
    obtain ⟨i, j, step, hs_pos, hs_par, hterms'⟩ : ∃ (i : Fin m) (j : Fin n) (step : ℤ × ℤ),
        (0 < step.1 ∨ (step.1 = 0 ∧ 0 < step.2)) ∧ (step.1 + step.2) % 2 = 0 ∧
        arrowAllTerms m n l g i j step.1 step.2 = true := by
      by_cases hp : 0 < dv.1 ∨ (dv.1 = 0 ∧ 0 < dv.2)
      · exact ⟨i₀, j₀, dv, hp, by omega, (allArrowTerms_eq_true_iff g i₀ j₀ dv.1 dv.2).mpr
          fun k hk ↦ let ⟨ik, jk, _, _, hgk, hsk⟩ := hterms k hk
          ⟨ik, jk, by omega, by omega, hgk.trans hg₀.symm, by rw [hg₀, hsk, hs₀]⟩⟩
      · obtain ⟨il, jl, hil, hjl, hgl, hsl⟩ := hterms (l - 1) (by omega)
        refine ⟨il, jl, (-dv.1, -dv.2), if _ : dv.1 < 0 then .inl (by omega) else .inr ⟨by omega,
          by have : dv.2 ≠ 0 := fun h0 ↦ hdv_ne (Prod.ext (by omega) h0); omega⟩, by omega,
          (allArrowTerms_eq_true_iff g il jl _ _).mpr fun k hk ↦ ?_⟩
        obtain ⟨ik, jk, hik, hjk, hgk, hsk⟩ := hterms (l - 1 - k) (by omega)
        have hk' : ((l - 1 - k : ℕ) : ℤ) = (l - 1 : ℕ) - k := by omega
        exact ⟨ik, jk, by rw [hik, hil, hk']; ring, by rw [hjk, hjl, hk']; ring,
          hgk.trans hgl.symm, by rw [hgl, hsk, hsl]⟩
    obtain ⟨il, jl, hil, hjl, _, _⟩ :=
      (allArrowTerms_eq_true_iff g i j step.1 step.2).mp hterms' (l - 1) (by omega)
    have hs1_nn : 0 ≤ step.1 := by rcases hs_pos with h | ⟨h, _⟩ <;> omega
    have hdiv {a b : ℕ} {z : ℤ} (hz : 0 ≤ z) (hle : ((l - 1 : ℕ) : ℤ) * z ≤ (a : ℤ) - b)
        (hba : b ≤ a) : z.toNat < (a - b) / (l - 1) + 1 := Nat.lt_succ_of_le <|
      (Nat.le_div_iff_mul_le (by omega)).mpr <| Int.ofNat_le.mp <|
        by rw [Nat.cast_mul, Int.toNat_of_nonneg hz, mul_comm]; omega
    simp only [List.all_eq_true, List.mem_finRange, List.mem_range, true_implies,
      Bool.and_eq_true] at hok
    have hdi := hok i j step.1.toNat (hdiv hs1_nn (by have := il.isLt; omega) (by omega))
    have hsf : arrowOkStep m n l g i j step.1 step.2 = false := by
      dsimp only [arrowOkStep]; split_ifs
      · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at *
        rcases hs_pos with h | ⟨_, h⟩ <;> omega
      · simp [hterms']
    by_cases hdj : 0 ≤ step.2
    · have h2 := hdi.1 step.2.toNat (hdiv hdj (by have := jl.isLt; omega) (by omega))
      rw [Int.toNat_of_nonneg hs1_nn, Int.toNat_of_nonneg hdj, hsf] at h2; cases h2
    · have h1 := hdi.2; rw [Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at h1
      have hlt := Nat.sub_zero j.val ▸ hdiv (a := j.val) (b := 0) (z := -step.2) (by omega)
        (by have := jl.isLt; rw [mul_neg]; omega) (by omega)
      have h2 := h1.resolve_left (by rcases hs_pos with h | ⟨_, h⟩ <;> omega) (-step.2 - 1).toNat
        (List.mem_range.mpr (by omega))
      rw [Int.toNat_of_nonneg hs1_nn, show -(((-step.2 - 1).toNat + 1 : ℕ) : ℤ) = step.2 by omega,
        hsf] at h2; cases h2
  · intro hnot; by_contra hfalse
    simp only [Bool.not_eq_true, List.all_eq_false, List.mem_finRange, List.mem_range,
      true_and, Bool.and_eq_false_iff, Bool.or_eq_false_iff] at hfalse
    rcases hfalse with ⟨i, j, di, _, ⟨dj, _, hd⟩ | ⟨_, r, _, hd⟩⟩ <;> dsimp only [arrowOkStep]
      at hd <;> split_ifs at hd with hskip <;> rw [Bool.not_eq_false'] at hd
    · exact hnot ⟨(i.val, j.val), ((di : ℤ), (dj : ℤ)), g i j, (g i j).graySide (i.val, j.val),
        fun h ↦ hskip (by simp [Prod.mk.inj h]), (allArrowTerms_eq_true_iff g i j _ _).mp hd⟩
    · exact hnot ⟨(i.val, j.val), ((di : ℤ), -((r + 1 : ℕ) : ℤ)), g i j,
        (g i j).graySide (i.val, j.val),
        by simp [Prod.mk.injEq]; omega, (allArrowTerms_eq_true_iff g i j _ _).mp hd⟩

/-- Main AP-avoidance bridge: for `l ≥ 3`, `checkBlockDirGrid m n g = true` and
`hasNoShadedArrowAP m n l g = true` certify `finpartitionOfBlockDirGrid` has no `l`-term AP. -/
theorem not_exists_tileAP_of_hasNoShadedArrowAP {m n l : ℕ} (hl : 3 ≤ l)
    {g : Fin m → Fin n → BlockDir} (hg : checkBlockDirGrid m n g = true)
    (hap : hasNoShadedArrowAP m n l g = true) :
    ∀ (t₀ : Tetromino) (v : ℤ × ℤ), v ≠ (0, 0) → ¬ ∀ k : ℕ, k < l →
      (t₀.translate ((k : ℤ) * v.1, (k : ℤ) * v.2)).cells ∈
        (finpartitionOfBlockDirGrid m n g hg).parts := by
  have hno := (hasNoShadedArrowAP_eq_true_iff_not_hasShadedArrowAP hl).mp hap
  rw [← chainDirGridOfTiling_finpartitionOfBlockDirGrid hg] at hno
  exact fun t₀ v hv hall ↦ hno (((checkBlockDirGrid_eq_true_implies
    hg).hasTetrominoAP_iff_hasShadedArrowAP hl).mp ⟨t₀, v, hv, hall⟩)

/-! ### Concrete `4 × 4` Unit Witnesses -/

/-- `2 × 2` block-direction grid for the `4 × 4` Unit A tiling (counterclockwise `4`-cycle). -/
@[expose] def unitAGrid : Fin 2 → Fin 2 → BlockDir
  | 0, 0 => .s | 0, 1 => .e | 1, 1 => .n | 1, 0 => .w

/-- `2 × 2` block-direction grid for the `4 × 4` Unit B tiling (clockwise `4`-cycle). -/
@[expose] def unitBGrid : Fin 2 → Fin 2 → BlockDir
  | 0, 0 => .e | 1, 0 => .s | 1, 1 => .w | 0, 1 => .n

/-- Concrete witness: `unitAGrid` passes `checkBlockDirGrid 2 2`. -/
theorem checkBlockDirGrid_unitA : checkBlockDirGrid 2 2 unitAGrid = true := by decide

/-- Concrete witness: `unitAGrid` has no `3`-term AP of shaded arrows. -/
theorem hasNoShadedArrowAP_unitA : hasNoShadedArrowAP 2 2 3 unitAGrid = true := by decide

/-- Concrete witness: the `4 × 4` Unit A tiling contains no `3`-term AP of T-tetrominos. -/
theorem not_exists_tileAP_unitA : ∀ (t₀ : Tetromino) (v : ℤ × ℤ), v ≠ (0, 0) → ¬ ∀ k : ℕ, k < 3 →
    (t₀.translate ((k : ℤ) * v.1, (k : ℤ) * v.2)).cells ∈
      (finpartitionOfBlockDirGrid 2 2 unitAGrid checkBlockDirGrid_unitA).parts :=
  not_exists_tileAP_of_hasNoShadedArrowAP le_rfl checkBlockDirGrid_unitA hasNoShadedArrowAP_unitA

/-- Concrete witness: `unitBGrid` passes `checkBlockDirGrid 2 2`. -/
theorem checkBlockDirGrid_unitB : checkBlockDirGrid 2 2 unitBGrid = true := by decide

/-- Concrete witness: `unitBGrid` has no `3`-term AP of shaded arrows. -/
theorem hasNoShadedArrowAP_unitB : hasNoShadedArrowAP 2 2 3 unitBGrid = true := by decide

/-- Concrete witness: the `4 × 4` Unit B tiling contains no `3`-term AP of T-tetrominos. -/
theorem not_exists_tileAP_unitB : ∀ (t₀ : Tetromino) (v : ℤ × ℤ), v ≠ (0, 0) → ¬ ∀ k : ℕ, k < 3 →
    (t₀.translate ((k : ℤ) * v.1, (k : ℤ) * v.2)).cells ∈
      (finpartitionOfBlockDirGrid 2 2 unitBGrid checkBlockDirGrid_unitB).parts :=
  not_exists_tileAP_of_hasNoShadedArrowAP le_rfl checkBlockDirGrid_unitB hasNoShadedArrowAP_unitB
end DecidableChecker
end Combinatorics.Grid
