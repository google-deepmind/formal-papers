module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Multiset.Bind
import Mathlib.Tactic.Linarith

/-!
# Orthogonal Two-Dimensional Guillotine Cutting Trees and Optimal Packings

Foundational carriers and geometric validity theory for two-dimensional orthogonal guillotine
cutting and knapsack problems over an arbitrary finite piece index type `ι : Type*`:

1. **Orientations, positive-dimension plates, and piece specifications**:
   `Optimization.CutOrientation`, `Optimization.Plate` (with coordinatewise inclusion `≤`,
   directional dimension `Plate.dim`, child constructors `Plate.cutChild₁` / `Plate.cutChild₂`,
   and semi-perimeter descent), `Optimization.PieceSpec`, and
   `Optimization.GuillotineProblem`.
2. **Guillotine cutting trees and geometric realization**: `Optimization.GuillotineTree`,
   extracted piece multiset (`Optimization.GuillotineTree.extractedPieces`), total profit
   (`Optimization.GuillotineTree.totalProfit`), demand feasibility
   (`Optimization.GuillotineTree.IsDemandValid`), plate validity
   (`Optimization.GuillotineTree.ValidFor`), monotonicity under plate enlargement (`ValidFor.mono`),
   and explicit pairwise interior-disjoint axis-aligned placement
   (`Optimization.GuillotineTree.placedPieces`, `placedPieces_bounds`,
   `placedPieces_pairwise_disjoint`).
3. **Optimal guillotine profit**: `Optimization.GuillotineProblem.optimalPlateProfit` and
   `Optimization.GuillotineProblem.optimalProfit`, with attainment by a valid demand-abiding tree
   (`exists_optimal_packing`) and monotonicity under plate inclusion (`optimalPlateProfit_mono`).

## Main declarations

- `Optimization.CutOrientation`, `Optimization.Plate`, `Optimization.PieceSpec`,
  `Optimization.GuillotineProblem`, `Optimization.GuillotineTree`, `Optimization.PlacedPiece`.
- `Optimization.GuillotineTree.ValidFor`, `Optimization.GuillotineTree.IsDemandValid`,
  `Optimization.GuillotineTree.IsPackingOf`, `Optimization.GuillotineTree.placedPieces`.
- `Optimization.GuillotineProblem.optimalPlateProfit`,
  `Optimization.GuillotineProblem.optimalProfit`,
  `Optimization.GuillotineProblem.exists_optimal_packing`.

## References

* Henrique Becker, Olinto Araujo, Luciana S. Buriol, *Enhanced Formulation for Guillotine 2D
  Cutting Problems*, arXiv:2111.06348 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### 1. Orientations, positive-dimension plates, and piece specifications -/

/-- Orthogonal guillotine cut orientation: `horizontal` (parallel to length, dividing width)
or `vertical` (parallel to width, dividing length). -/
inductive CutOrientation : Type
  | horizontal
  | vertical
  deriving DecidableEq, Repr

namespace CutOrientation

/-- `Fintype` instance for `CutOrientation`. -/
instance instFintypeCutOrientation : Fintype CutOrientation where
  elems := {.horizontal, .vertical}
  complete x := by cases x <;> simp

/-- Swap horizontal and vertical orientations. -/
def other : CutOrientation → CutOrientation
  | .horizontal => .vertical
  | .vertical => .horizontal

lemma other_def (o : CutOrientation) :
    o.other = match o with | .horizontal => .vertical | .vertical => .horizontal := by
  cases o <;> rfl

@[simp, grind =] lemma other_horizontal : CutOrientation.horizontal.other = .vertical := by
  unfold other; rfl

@[simp, grind =] lemma other_vertical : CutOrientation.vertical.other = .horizontal := by
  unfold other; rfl

@[simp, grind =]
lemma other_other (o : CutOrientation) : o.other.other = o := by cases o <;> simp

@[simp]
lemma other_ne (o : CutOrientation) : o.other ≠ o := by
  cases o <;> simp

end CutOrientation

/-- Rectangular plate with positive integer length and width. -/
@[ext]
structure Plate : Type where
  /-- Length (horizontal span) of the plate. -/
  length : ℕ
  /-- Width (vertical span) of the plate. -/
  width : ℕ
  /-- Positivity of the plate length. -/
  length_pos : 0 < length
  /-- Positivity of the plate width. -/
  width_pos : 0 < width
  deriving DecidableEq

namespace Plate

/-- Coordinatewise inclusion order on plates: `j ≤ k` iff `j.length ≤ k.length` and
`j.width ≤ k.width`. -/
instance instLEPlate : LE Plate where
  le j k := j.length ≤ k.length ∧ j.width ≤ k.width

/-- Partial order on plates by coordinatewise dimension comparison. -/
instance instPartialOrderPlate : PartialOrder Plate where
  le_refl j := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨le_trans h₁.1 h₂.1, le_trans h₁.2 h₂.2⟩
  le_antisymm j k h₁ h₂ := by
    ext
    · exact le_antisymm h₁.1 h₂.1
    · exact le_antisymm h₁.2 h₂.2

lemma le_def (j k : Plate) : j ≤ k ↔ j.length ≤ k.length ∧ j.width ≤ k.width := Iff.rfl

/-- Dimension of plate `j` divided by a cut of orientation `o` (`length` for `vertical`, `width`
for `horizontal`). -/
def dim (j : Plate) (o : CutOrientation) : ℕ :=
  match o with
  | .vertical => j.length
  | .horizontal => j.width

lemma dim_def (j : Plate) (o : CutOrientation) :
    j.dim o = match o with | .vertical => j.length | .horizontal => j.width := by
  cases o <;> rfl

@[simp, grind =] lemma dim_vertical (j : Plate) : j.dim .vertical = j.length := by
  unfold dim; rfl

@[simp, grind =] lemma dim_horizontal (j : Plate) : j.dim .horizontal = j.width := by
  unfold dim; rfl

/-- Every plate dimension along either orientation is positive. -/
lemma dim_pos (j : Plate) (o : CutOrientation) : 0 < j.dim o := by
  cases o <;> [exact j.width_pos; exact j.length_pos]

/-- Semi-perimeter `j.length + j.width` of a plate, used as a strict descent measure under cuts. -/
def semiPerimeter (j : Plate) : ℕ := j.length + j.width

lemma semiPerimeter_def (j : Plate) : j.semiPerimeter = j.length + j.width := by
  unfold semiPerimeter; rfl

@[simp, grind =] lemma semiPerimeter_apply (j : Plate) :
    j.semiPerimeter = j.length + j.width :=
  semiPerimeter_def j

/-- Replace the dimension of plate `j` along orientation `o` by `d > 0`, keeping `o.other`. -/
def withDim (j : Plate) (o : CutOrientation) (d : ℕ) (hd : 0 < d) : Plate :=
  match o with
  | .vertical => ⟨d, j.width, hd, j.width_pos⟩
  | .horizontal => ⟨j.length, d, j.length_pos, hd⟩

lemma withDim_def (j : Plate) (o : CutOrientation) (d : ℕ) (hd : 0 < d) :
    j.withDim o d hd = match o with
      | .vertical => ⟨d, j.width, hd, j.width_pos⟩
      | .horizontal => ⟨j.length, d, j.length_pos, hd⟩ := by
  cases o <;> rfl

@[simp, grind =]
lemma length_withDim_vertical (j : Plate) (d : ℕ) (hd : 0 < d) :
    (j.withDim .vertical d hd).length = d := by unfold withDim; rfl

@[simp, grind =]
lemma width_withDim_vertical (j : Plate) (d : ℕ) (hd : 0 < d) :
    (j.withDim .vertical d hd).width = j.width := by unfold withDim; rfl

@[simp, grind =]
lemma length_withDim_horizontal (j : Plate) (d : ℕ) (hd : 0 < d) :
    (j.withDim .horizontal d hd).length = j.length := by unfold withDim; rfl

@[simp, grind =]
lemma width_withDim_horizontal (j : Plate) (d : ℕ) (hd : 0 < d) :
    (j.withDim .horizontal d hd).width = d := by unfold withDim; rfl

@[simp, grind =]
lemma dim_withDim_same (j : Plate) (o : CutOrientation) (d : ℕ) (hd : 0 < d) :
    (j.withDim o d hd).dim o = d := by cases o <;> simp

@[simp, grind =]
lemma dim_withDim_other (j : Plate) (o : CutOrientation) (d : ℕ) (hd : 0 < d) :
    (j.withDim o d hd).dim o.other = j.dim o.other := by cases o <;> simp

@[simp]
lemma withDim_dim (j : Plate) (o : CutOrientation) :
    j.withDim o (j.dim o) (j.dim_pos o) = j := by cases o <;> ext <;> simp

/-- Coordinatewise order on `Plate` expressed via dimensions in both orientations. -/
lemma le_iff_forall_dim (j k : Plate) : j ≤ k ↔ ∀ o : CutOrientation, j.dim o ≤ k.dim o := by
  rw [le_def]
  exact ⟨fun ⟨hl, hw⟩ o ↦ by cases o <;> assumption, fun h ↦ ⟨h .vertical, h .horizontal⟩⟩

/-- Coordinatewise order expressed along `o` and `o.other`. -/
lemma le_iff_dim_and_other (j k : Plate) (o : CutOrientation) :
    j ≤ k ↔ j.dim o ≤ k.dim o ∧ j.dim o.other ≤ k.dim o.other := by
  rw [le_iff_forall_dim]
  refine ⟨fun h ↦ ⟨h o, h o.other⟩, fun ⟨h1, h2⟩ o' ↦ ?_⟩
  cases o <;> cases o' <;> simp_all

/-- `withDim` preserves coordinatewise order monotonically in both arguments. -/
lemma withDim_le_withDim {j k : Plate} (hjk : j ≤ k) {o : CutOrientation}
    {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd : d₁ ≤ d₂) :
    j.withDim o d₁ hd₁ ≤ k.withDim o d₂ hd₂ := by
  rw [le_iff_dim_and_other _ _ o]
  simp only [dim_withDim_same, dim_withDim_other]
  exact ⟨hd, (le_iff_dim_and_other j k o).mp hjk |>.2⟩

/-- Replacing `j.dim o` by `d ≤ j.dim o` yields a subplate `≤ j`. -/
lemma withDim_le_self (j : Plate) (o : CutOrientation) {d : ℕ} (hd : 0 < d)
    (hle : d ≤ j.dim o) : j.withDim o d hd ≤ j := by
  simpa [withDim_dim] using withDim_le_withDim (le_refl j) (o := o) hd (j.dim_pos o) hle

/-- Strictly reducing `j.dim o` strictly reduces `semiPerimeter`. -/
lemma semiPerimeter_withDim_lt (j : Plate) (o : CutOrientation) {d : ℕ} (hd : 0 < d)
    (hlt : d < j.dim o) : (j.withDim o d hd).semiPerimeter < j.semiPerimeter := by
  cases o <;> simp only [semiPerimeter_apply, dim_horizontal, dim_vertical,
    length_withDim_horizontal, width_withDim_horizontal, length_withDim_vertical,
    width_withDim_vertical] at hlt ⊢ <;> omega

/-- First child of cutting plate `j` along `o` at `0 < q < j.dim o`. -/
def cutChild₁ (j : Plate) (o : CutOrientation) (q : ℕ) (hq₀ : 0 < q) : Plate :=
  j.withDim o q hq₀

/-- Second child of cutting plate `j` along `o` at `0 < q < j.dim o`. -/
def cutChild₂ (j : Plate) (o : CutOrientation) (q : ℕ) (hq : q < j.dim o) : Plate :=
  j.withDim o (j.dim o - q) (Nat.sub_pos_of_lt hq)

lemma cutChild₁_def (j : Plate) (o : CutOrientation) (q : ℕ) (hq₀ : 0 < q) :
    j.cutChild₁ o q hq₀ = j.withDim o q hq₀ := by unfold cutChild₁; rfl

lemma cutChild₂_def (j : Plate) (o : CutOrientation) (q : ℕ) (hq : q < j.dim o) :
    j.cutChild₂ o q hq = j.withDim o (j.dim o - q) (Nat.sub_pos_of_lt hq) := by
  unfold cutChild₂; rfl

@[simp, grind =]
lemma dim_cutChild₁_same (j : Plate) (o : CutOrientation) (q : ℕ) (hq₀ : 0 < q) :
    (j.cutChild₁ o q hq₀).dim o = q := by simp [cutChild₁_def]

@[simp, grind =]
lemma dim_cutChild₁_other (j : Plate) (o : CutOrientation) (q : ℕ) (hq₀ : 0 < q) :
    (j.cutChild₁ o q hq₀).dim o.other = j.dim o.other := by simp [cutChild₁_def]

@[simp, grind =]
lemma dim_cutChild₂_same (j : Plate) (o : CutOrientation) (q : ℕ) (hq : q < j.dim o) :
    (j.cutChild₂ o q hq).dim o = j.dim o - q := by simp [cutChild₂_def]

@[simp, grind =]
lemma dim_cutChild₂_other (j : Plate) (o : CutOrientation) (q : ℕ) (hq : q < j.dim o) :
    (j.cutChild₂ o q hq).dim o.other = j.dim o.other := by simp [cutChild₂_def]

/-- First child semi-perimeter is strictly smaller than the parent plate's semi-perimeter. -/
lemma semiPerimeter_cutChild₁_lt (j : Plate) (o : CutOrientation) (q : ℕ) (hq₀ : 0 < q)
    (hq : q < j.dim o) : (j.cutChild₁ o q hq₀).semiPerimeter < j.semiPerimeter := by
  rw [cutChild₁_def]
  exact j.semiPerimeter_withDim_lt o hq₀ hq

/-- Second child semi-perimeter is strictly smaller than the parent plate's semi-perimeter. -/
lemma semiPerimeter_cutChild₂_lt (j : Plate) (o : CutOrientation) (q : ℕ) (hq₀ : 0 < q)
    (hq : q < j.dim o) : (j.cutChild₂ o q hq).semiPerimeter < j.semiPerimeter := by
  rw [cutChild₂_def]
  exact j.semiPerimeter_withDim_lt o (Nat.sub_pos_of_lt hq) (Nat.sub_lt (j.dim_pos o) hq₀)

/-- First child fits inside the parent plate. -/
lemma cutChild₁_le (j : Plate) (o : CutOrientation) (q : ℕ) (hq₀ : 0 < q)
    (hq : q < j.dim o) : j.cutChild₁ o q hq₀ ≤ j := by
  rw [cutChild₁_def]
  exact j.withDim_le_self o hq₀ (le_of_lt hq)

/-- Second child fits inside the parent plate. -/
lemma cutChild₂_le (j : Plate) (o : CutOrientation) (q : ℕ)
    (hq : q < j.dim o) : j.cutChild₂ o q hq ≤ j := by
  rw [cutChild₂_def]
  exact j.withDim_le_self o (Nat.sub_pos_of_lt hq) (Nat.sub_le _ _)

/-- Strictly larger plate obtained by incrementing dimension `o` by `1`. -/
def bumpDim (j : Plate) (o : CutOrientation) : Plate :=
  j.withDim o (j.dim o + 1) (Nat.succ_pos _)

lemma bumpDim_def (j : Plate) (o : CutOrientation) :
    j.bumpDim o = j.withDim o (j.dim o + 1) (Nat.succ_pos _) := by unfold bumpDim; rfl

@[simp, grind =]
lemma dim_bumpDim_same (j : Plate) (o : CutOrientation) :
    (j.bumpDim o).dim o = j.dim o + 1 := by simp [bumpDim_def]

@[simp, grind =]
lemma dim_bumpDim_other (j : Plate) (o : CutOrientation) :
    (j.bumpDim o).dim o.other = j.dim o.other := by simp [bumpDim_def]

end Plate

/-- Rectangular piece type with positive integer dimensions, profit, and demand. -/
@[ext]
structure PieceSpec : Type where
  /-- Length of the piece. -/
  length : ℕ
  /-- Width of the piece. -/
  width : ℕ
  /-- Profit obtained from selling one copy of the piece. -/
  profit : ℕ
  /-- Maximum allowed copies (constrained demand) of the piece. -/
  demand : ℕ
  /-- Positivity of piece length. -/
  length_pos : 0 < length
  /-- Positivity of piece width. -/
  width_pos : 0 < width
  /-- Positivity of piece profit. -/
  profit_pos : 0 < profit
  /-- Positivity of piece demand. -/
  demand_pos : 0 < demand
  deriving DecidableEq

namespace PieceSpec

/-- Dimension of a piece along cut orientation `o`. -/
def dim (p : PieceSpec) (o : CutOrientation) : ℕ :=
  match o with
  | .vertical => p.length
  | .horizontal => p.width

lemma dim_def (p : PieceSpec) (o : CutOrientation) :
    p.dim o = match o with | .vertical => p.length | .horizontal => p.width := by
  cases o <;> rfl

@[simp, grind =] lemma dim_vertical (p : PieceSpec) : p.dim .vertical = p.length := by
  unfold dim; rfl

@[simp, grind =] lemma dim_horizontal (p : PieceSpec) : p.dim .horizontal = p.width := by
  unfold dim; rfl

/-- Every piece dimension is positive. -/
lemma dim_pos (p : PieceSpec) (o : CutOrientation) : 0 < p.dim o := by
  cases o <;> [exact p.width_pos; exact p.length_pos]

/-- Underlying plate having the exact dimensions of the piece. -/
def toPlate (p : PieceSpec) : Plate :=
  ⟨p.length, p.width, p.length_pos, p.width_pos⟩

lemma toPlate_def (p : PieceSpec) :
    p.toPlate = ⟨p.length, p.width, p.length_pos, p.width_pos⟩ := by unfold toPlate; rfl

@[simp, grind =] lemma length_toPlate (p : PieceSpec) : p.toPlate.length = p.length := by
  rw [toPlate_def]

@[simp, grind =] lemma width_toPlate (p : PieceSpec) : p.toPlate.width = p.width := by
  rw [toPlate_def]

@[simp, grind =] lemma dim_toPlate (p : PieceSpec) (o : CutOrientation) :
    p.toPlate.dim o = p.dim o := by cases o <;> simp

end PieceSpec

/-- Instance of the two-dimensional orthogonal guillotine knapsack problem (`G2KP`) over a piece
index type `ι`, specified by an original plate and piece specifications. -/
@[ext]
structure GuillotineProblem (ι : Type*) : Type _ where
  /-- Initial stock rectangle to be partitioned by orthogonal guillotine cuts. -/
  originalPlate : Plate
  /-- Specifications `(l_i, w_i, p_i, u_i)` of each piece type `i : ι`. -/
  pieces : ι → PieceSpec

namespace GuillotineProblem

/-- Piece `i` fits inside plate `j` iff `l_i ≤ l_j` and `w_i ≤ w_j`. -/
def fitsPlate {ι : Type*} (inst : GuillotineProblem ι) (i : ι) (j : Plate) : Prop :=
  (inst.pieces i).length ≤ j.length ∧ (inst.pieces i).width ≤ j.width

lemma fitsPlate_def {ι : Type*} (inst : GuillotineProblem ι) (i : ι) (j : Plate) :
    inst.fitsPlate i j = ((inst.pieces i).length ≤ j.length ∧ (inst.pieces i).width ≤ j.width) := by
  unfold fitsPlate; rfl

@[simp, grind =]
lemma fitsPlate_iff {ι : Type*} {inst : GuillotineProblem ι} {i : ι} {j : Plate} :
    inst.fitsPlate i j ↔ (inst.pieces i).length ≤ j.length ∧ (inst.pieces i).width ≤ j.width := by
  rw [fitsPlate_def]

/-- Equivalence between `fitsPlate` and plate order `(inst.pieces i).toPlate ≤ j`. -/
lemma fitsPlate_iff_toPlate_le {ι : Type*} {inst : GuillotineProblem ι} {i : ι} {j : Plate} :
    inst.fitsPlate i j ↔ (inst.pieces i).toPlate ≤ j := by
  rw [fitsPlate_iff, Plate.le_def, PieceSpec.length_toPlate, PieceSpec.width_toPlate]

/-- Decidability of `fitsPlate`. -/
instance instDecidableFitsPlate {ι : Type*} (inst : GuillotineProblem ι) (j : Plate) :
    DecidablePred (fun i ↦ inst.fitsPlate i j) := fun i ↦
  decidable_of_iff ((inst.pieces i).length ≤ j.length ∧ (inst.pieces i).width ≤ j.width)
    fitsPlate_iff.symm

/-- `fitsPlate` is monotone in the plate under coordinatewise inclusion. -/
lemma fitsPlate_mono {ι : Type*} {inst : GuillotineProblem ι} {i : ι} {j k : Plate}
    (hjk : j ≤ k) (hfit : inst.fitsPlate i j) : inst.fitsPlate i k := by
  rw [fitsPlate_iff] at hfit ⊢
  exact ⟨le_trans hfit.1 hjk.1, le_trans hfit.2 hjk.2⟩

/-- Finite set `I_j` of all piece types fitting plate `j`. -/
def fittingPieces {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι) (j : Plate) :
    Finset ι :=
  Finset.univ.filter fun i ↦ inst.fitsPlate i j

lemma fittingPieces_def {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι) (j : Plate) :
    inst.fittingPieces j = Finset.univ.filter fun i ↦ inst.fitsPlate i j := by
  unfold fittingPieces; rfl

@[simp, grind =]
lemma mem_fittingPieces_iff {ι : Type*} [Fintype ι] {inst : GuillotineProblem ι} {j : Plate}
    {i : ι} : i ∈ inst.fittingPieces j ↔ inst.fitsPlate i j := by
  simp [fittingPieces_def]

/-- `fittingPieces` is monotone under plate inclusion `j ≤ k`. -/
lemma fittingPieces_mono {ι : Type*} [Fintype ι] {inst : GuillotineProblem ι} {j k : Plate}
    (hjk : j ≤ k) : inst.fittingPieces j ⊆ inst.fittingPieces k := fun _ hi ↦
  mem_fittingPieces_iff.mpr (fitsPlate_mono hjk (mem_fittingPieces_iff.mp hi))

end GuillotineProblem

/-! ### 2. Guillotine packing trees, geometric placement, and optimal profit -/

/-- Recursive binary tree representation of an orthogonal guillotine cutting pattern:
either discarded waste, an extracted single piece `i`, or an orthogonal cut at coordinate `q`
along orientation `o` producing two subtrees. -/
inductive GuillotineTree (ι : Type*) : Type _
  | waste : GuillotineTree ι
  | extract (i : ι) : GuillotineTree ι
  | cut (o : CutOrientation) (q : ℕ) (left right : GuillotineTree ι) : GuillotineTree ι
  deriving DecidableEq

/-- Placed axis-aligned rectangle `[x₀, x₀ + dx] × [y₀, y₀ + dy]` labelled by piece type `i`. -/
@[ext]
structure PlacedPiece (ι : Type*) : Type _ where
  /-- Extracted piece type. -/
  piece : ι
  /-- Left x-coordinate. -/
  x0 : ℕ
  /-- Bottom y-coordinate. -/
  y0 : ℕ
  /-- Right x-coordinate (`x0 + length`). -/
  x1 : ℕ
  /-- Top y-coordinate (`y0 + width`). -/
  y1 : ℕ
  deriving DecidableEq

namespace GuillotineTree

/-- Multiset of piece types extracted at the leaves of a guillotine tree. -/
def extractedPieces {ι : Type*} : GuillotineTree ι → Multiset ι
  | .waste => 0
  | .extract i => {i}
  | .cut _ _ l r => l.extractedPieces + r.extractedPieces

@[simp, grind =] lemma extractedPieces_waste {ι : Type*} :
    (GuillotineTree.waste : GuillotineTree ι).extractedPieces = 0 := by
  unfold extractedPieces; rfl

@[simp, grind =] lemma extractedPieces_extract {ι : Type*} (i : ι) :
    (GuillotineTree.extract i).extractedPieces = {i} := by
  unfold extractedPieces; rfl

@[simp, grind =] lemma extractedPieces_cut {ι : Type*} (o : CutOrientation) (q : ℕ)
    (l r : GuillotineTree ι) :
    (GuillotineTree.cut o q l r).extractedPieces = l.extractedPieces + r.extractedPieces := by
  rw [extractedPieces]

/-- Total profit of all pieces extracted by `t`. -/
def totalProfit {ι : Type*} (inst : GuillotineProblem ι) (t : GuillotineTree ι) : ℕ :=
  (t.extractedPieces.map fun i ↦ (inst.pieces i).profit).sum

lemma totalProfit_def {ι : Type*} (inst : GuillotineProblem ι) (t : GuillotineTree ι) :
    t.totalProfit inst = (t.extractedPieces.map fun i ↦ (inst.pieces i).profit).sum := by
  unfold totalProfit; rfl

@[simp, grind =] lemma totalProfit_waste {ι : Type*} (inst : GuillotineProblem ι) :
    (GuillotineTree.waste : GuillotineTree ι).totalProfit inst = 0 := by
  simp [totalProfit_def]

@[simp, grind =] lemma totalProfit_extract {ι : Type*} (inst : GuillotineProblem ι) (i : ι) :
    (GuillotineTree.extract i).totalProfit inst = (inst.pieces i).profit := by
  simp [totalProfit_def]

@[simp, grind =] lemma totalProfit_cut {ι : Type*} (inst : GuillotineProblem ι)
    (o : CutOrientation) (q : ℕ) (l r : GuillotineTree ι) :
    (GuillotineTree.cut o q l r).totalProfit inst = l.totalProfit inst + r.totalProfit inst := by
  simp [totalProfit_def]

/-- Total profit expressed via the demand-bounded sum of piece counts. -/
lemma totalProfit_eq_sum_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (inst : GuillotineProblem ι) (t : GuillotineTree ι) :
    t.totalProfit inst = ∑ i : ι, t.extractedPieces.count i * (inst.pieces i).profit := by
  induction t with
  | waste => simp
  | extract a =>
    rw [totalProfit_extract, Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      simp [hba]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  | cut o q l r ihl ihr =>
    rw [totalProfit_cut, ihl, ihr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [extractedPieces_cut, Multiset.count_add, add_mul]

/-- Demand feasibility: no piece type is extracted more times than its demand `u_i`. -/
def IsDemandValid {ι : Type*} (inst : GuillotineProblem ι) (t : GuillotineTree ι) : Prop :=
  ∀ i : ι, @Multiset.count ι (Classical.decEq ι) i t.extractedPieces ≤ (inst.pieces i).demand

lemma isDemandValid_def {ι : Type*} (inst : GuillotineProblem ι) (t : GuillotineTree ι) :
    t.IsDemandValid inst =
      ∀ i : ι,
        @Multiset.count ι (Classical.decEq ι) i t.extractedPieces ≤ (inst.pieces i).demand := by
  unfold IsDemandValid; rfl

/-- Demand validity under any decidable equality instance on `ι`. -/
lemma isDemandValid_iff_count {ι : Type*} [instDec : DecidableEq ι] {inst : GuillotineProblem ι}
    {t : GuillotineTree ι} :
    t.IsDemandValid inst ↔ ∀ i : ι, t.extractedPieces.count i ≤ (inst.pieces i).demand := by
  have hdec : Classical.decEq ι = instDec := Subsingleton.elim _ _
  rw [isDemandValid_def, hdec]

@[simp]
lemma isDemandValid_waste {ι : Type*} (inst : GuillotineProblem ι) :
    (GuillotineTree.waste : GuillotineTree ι).IsDemandValid inst := by
  rw [isDemandValid_def]
  intro i
  simp [extractedPieces_waste]

/-- Geometric and dimensional validity of cutting tree `t` inside plate `j`. -/
def ValidFor {ι : Type*} (inst : GuillotineProblem ι) : Plate → GuillotineTree ι → Prop
  | _, .waste => True
  | j, .extract i => inst.fitsPlate i j
  | j, .cut o q l r =>
      ∃ (hq₀ : 0 < q) (hq : q < j.dim o),
        l.ValidFor inst (j.cutChild₁ o q hq₀) ∧ r.ValidFor inst (j.cutChild₂ o q hq)

@[simp, grind =]
lemma validFor_waste {ι : Type*} (inst : GuillotineProblem ι) (j : Plate) :
    (GuillotineTree.waste : GuillotineTree ι).ValidFor inst j ↔ True := by
  rw [ValidFor]

@[simp, grind =]
lemma validFor_extract {ι : Type*} (inst : GuillotineProblem ι) (j : Plate) (i : ι) :
    (GuillotineTree.extract i).ValidFor inst j ↔ inst.fitsPlate i j := by
  rw [ValidFor]

lemma validFor_cut_iff {ι : Type*} {inst : GuillotineProblem ι} {j : Plate}
    {o : CutOrientation} {q : ℕ} {l r : GuillotineTree ι} :
    (GuillotineTree.cut o q l r).ValidFor inst j ↔
      ∃ (hq₀ : 0 < q) (hq : q < j.dim o),
        l.ValidFor inst (j.cutChild₁ o q hq₀) ∧ r.ValidFor inst (j.cutChild₂ o q hq) := by
  rw [ValidFor]

/-- Every piece extracted inside a valid tree fits the root plate `j`. -/
lemma ValidFor.mem_extractedPieces_fitsPlate {ι : Type*} {inst : GuillotineProblem ι} {j : Plate}
    {t : GuillotineTree ι} (ht : t.ValidFor inst j) {i : ι} (hi : i ∈ t.extractedPieces) :
    inst.fitsPlate i j := by
  induction t generalizing j with
  | waste => simp at hi
  | extract a =>
    simp only [extractedPieces_extract, Multiset.mem_singleton] at hi
    subst hi
    exact (validFor_extract inst j i).mp ht
  | cut o q l r ihl ihr =>
    rcases validFor_cut_iff.mp ht with ⟨hq₀, hq, hl, hr⟩
    simp only [extractedPieces_cut, Multiset.mem_add] at hi
    rcases hi with hil | hir
    · exact GuillotineProblem.fitsPlate_mono (j.cutChild₁_le o q hq₀ hq) (ihl hl hil)
    · exact GuillotineProblem.fitsPlate_mono (j.cutChild₂_le o q hq) (ihr hr hir)

/-- Validity of a guillotine cutting tree is monotone under enlarging the plate (`j ≤ k`). -/
lemma ValidFor.mono {ι : Type*} {inst : GuillotineProblem ι} {t : GuillotineTree ι}
    {j k : Plate} (hjk : j ≤ k) (ht : t.ValidFor inst j) : t.ValidFor inst k := by
  induction t generalizing j k with
  | waste => exact (validFor_waste inst k).mpr trivial
  | extract i =>
    exact (validFor_extract inst k i).mpr
      (GuillotineProblem.fitsPlate_mono hjk ((validFor_extract inst j i).mp ht))
  | cut o q l r ihl ihr =>
    rcases validFor_cut_iff.mp ht with ⟨hq₀, hq, hl, hr⟩
    have hdim : j.dim o ≤ k.dim o := ((Plate.le_iff_dim_and_other j k o).mp hjk).1
    have hq' : q < k.dim o := lt_of_lt_of_le hq hdim
    refine validFor_cut_iff.mpr ⟨hq₀, hq', ?_, ?_⟩
    · exact ihl (Plate.withDim_le_withDim hjk hq₀ hq₀ le_rfl) hl
    · exact ihr (Plate.withDim_le_withDim hjk (Nat.sub_pos_of_lt hq) (Nat.sub_pos_of_lt hq')
        (Nat.sub_le_sub_right hdim q)) hr

/-- Explicit 2D axis-aligned placement of all leaves of `t` with origin `(x0, y0)`. -/
def placedPieces {ι : Type*} (inst : GuillotineProblem ι) (x0 y0 : ℕ) :
    GuillotineTree ι → List (PlacedPiece ι)
  | .waste => []
  | .extract i => [⟨i, x0, y0, x0 + (inst.pieces i).length, y0 + (inst.pieces i).width⟩]
  | .cut .vertical q l r =>
      l.placedPieces inst x0 y0 ++ r.placedPieces inst (x0 + q) y0
  | .cut .horizontal q l r =>
      l.placedPieces inst x0 y0 ++ r.placedPieces inst x0 (y0 + q)

/-- Every placed rectangle in a valid tree has the piece's dimensions and lies within the plate
box `[x0, x0 + j.length] × [y0, y0 + j.width]`. -/
lemma placedPieces_bounds {ι : Type*} {inst : GuillotineProblem ι} {j : Plate}
    {t : GuillotineTree ι} (ht : t.ValidFor inst j) (x0 y0 : ℕ) {p : PlacedPiece ι}
    (hp : p ∈ t.placedPieces inst x0 y0) :
    x0 ≤ p.x0 ∧ p.x1 = p.x0 + (inst.pieces p.piece).length ∧ p.x1 ≤ x0 + j.length ∧
      y0 ≤ p.y0 ∧ p.y1 = p.y0 + (inst.pieces p.piece).width ∧ p.y1 ≤ y0 + j.width := by
  induction t generalizing j x0 y0 with
  | waste => simp [placedPieces] at hp
  | extract i =>
    simp only [placedPieces, List.mem_singleton] at hp
    subst hp
    rcases GuillotineProblem.fitsPlate_iff.mp ((validFor_extract inst j i).mp ht) with ⟨hl, hw⟩
    exact ⟨le_rfl, rfl, Nat.add_le_add_left hl x0, le_rfl, rfl, Nat.add_le_add_left hw y0⟩
  | cut o q l r ihl ihr =>
    rcases validFor_cut_iff.mp ht with ⟨hq₀, hq, hl, hr⟩
    cases o with
    | vertical =>
      simp only [placedPieces, List.mem_append] at hp
      rcases hp with hpl | hpr
      · rcases ihl hl x0 y0 hpl with ⟨h1, h2, h3, h4, h5, h6⟩
        simp only [Plate.cutChild₁_def, Plate.length_withDim_vertical,
          Plate.width_withDim_vertical] at h3 h6
        exact ⟨h1, h2, le_trans h3 (Nat.add_le_add_left (le_of_lt hq) x0), h4, h5, h6⟩
      · rcases ihr hr (x0 + q) y0 hpr with ⟨h1, h2, h3, h4, h5, h6⟩
        simp only [Plate.cutChild₂_def, Plate.dim_vertical, Plate.length_withDim_vertical,
          Plate.width_withDim_vertical] at h3 h6
        have hqle : q ≤ j.length := le_of_lt hq
        exact ⟨le_trans (Nat.le_add_right x0 q) h1, h2, by omega, h4, h5, h6⟩
    | horizontal =>
      simp only [placedPieces, List.mem_append] at hp
      rcases hp with hpl | hpr
      · rcases ihl hl x0 y0 hpl with ⟨h1, h2, h3, h4, h5, h6⟩
        simp only [Plate.cutChild₁_def, Plate.length_withDim_horizontal,
          Plate.width_withDim_horizontal] at h3 h6
        exact ⟨h1, h2, h3, h4, h5, le_trans h6 (Nat.add_le_add_left (le_of_lt hq) y0)⟩
      · rcases ihr hr x0 (y0 + q) hpr with ⟨h1, h2, h3, h4, h5, h6⟩
        simp only [Plate.cutChild₂_def, Plate.dim_horizontal, Plate.length_withDim_horizontal,
          Plate.width_withDim_horizontal] at h3 h6
        have hqle : q ≤ j.width := le_of_lt hq
        exact ⟨h1, h2, h3, le_trans (Nat.le_add_right y0 q) h4, h5, by omega⟩

/-- All placed rectangles in a valid guillotine tree are pairwise interior-disjoint. -/
lemma placedPieces_pairwise_disjoint {ι : Type*} {inst : GuillotineProblem ι} {j : Plate}
    {t : GuillotineTree ι} (ht : t.ValidFor inst j) (x0 y0 : ℕ) :
    (t.placedPieces inst x0 y0).Pairwise
      (fun p₁ p₂ ↦ p₁.x1 ≤ p₂.x0 ∨ p₂.x1 ≤ p₁.x0 ∨ p₁.y1 ≤ p₂.y0 ∨ p₂.y1 ≤ p₁.y0) := by
  induction t generalizing j x0 y0 with
  | waste => simp [placedPieces]
  | extract i => simp [placedPieces]
  | cut o q l r ihl ihr =>
    rcases validFor_cut_iff.mp ht with ⟨hq₀, hq, hl, hr⟩
    cases o with
    | vertical =>
      simp only [placedPieces, List.pairwise_append]
      refine ⟨ihl hl x0 y0, ihr hr (x0 + q) y0, fun p₁ hp₁ p₂ hp₂ ↦ Or.inl ?_⟩
      have b₁ := placedPieces_bounds hl x0 y0 hp₁
      have b₂ := placedPieces_bounds hr (x0 + q) y0 hp₂
      simp only [Plate.cutChild₁_def, Plate.length_withDim_vertical] at b₁
      exact le_trans b₁.2.2.1 b₂.1
    | horizontal =>
      simp only [placedPieces, List.pairwise_append]
      refine ⟨ihl hl x0 y0, ihr hr x0 (y0 + q), fun p₁ hp₁ p₂ hp₂ ↦ Or.inr (Or.inr (Or.inl ?_))⟩
      have b₁ := placedPieces_bounds hl x0 y0 hp₁
      have b₂ := placedPieces_bounds hr x0 (y0 + q) hp₂
      simp only [Plate.cutChild₁_def, Plate.width_withDim_horizontal] at b₁
      exact le_trans b₁.2.2.2.2.2 b₂.2.2.2.1

/-- Placed pieces realize the exact multiset `t.extractedPieces`. -/
lemma placedPieces_map_piece {ι : Type*} (inst : GuillotineProblem ι) (x0 y0 : ℕ)
    (t : GuillotineTree ι) :
    ((t.placedPieces inst x0 y0).map PlacedPiece.piece : Multiset ι) = t.extractedPieces := by
  induction t generalizing x0 y0 with
  | waste => rfl
  | extract i => rfl
  | cut o q l r ihl ihr =>
    cases o <;> rw [placedPieces, List.map_append, ← Multiset.coe_add, ihl, ihr,
      extractedPieces_cut]

/-- Complete validity predicate for a guillotine packing of plate `j`: geometric validity together
with demand feasibility. -/
def IsPackingOf {ι : Type*} (inst : GuillotineProblem ι) (j : Plate)
    (t : GuillotineTree ι) : Prop :=
  t.ValidFor inst j ∧ t.IsDemandValid inst

lemma isPackingOf_def {ι : Type*} (inst : GuillotineProblem ι) (j : Plate)
    (t : GuillotineTree ι) :
    t.IsPackingOf inst j = (t.ValidFor inst j ∧ t.IsDemandValid inst) := by
  unfold IsPackingOf; rfl

@[simp, grind =]
lemma isPackingOf_iff {ι : Type*} {inst : GuillotineProblem ι} {j : Plate}
    {t : GuillotineTree ι} :
    t.IsPackingOf inst j ↔ t.ValidFor inst j ∧ t.IsDemandValid inst := by
  rw [isPackingOf_def]

/-- Waste is a valid packing of any plate `j`. -/
lemma isPackingOf_waste {ι : Type*} (inst : GuillotineProblem ι) (j : Plate) :
    (GuillotineTree.waste : GuillotineTree ι).IsPackingOf inst j :=
  isPackingOf_iff.mpr ⟨(validFor_waste inst j).mpr trivial, isDemandValid_waste inst⟩

/-- Profit of any demand-valid packing is bounded above by the sum of demand-weighted piece
profits. -/
lemma totalProfit_le_demandSum {ι : Type*} [Fintype ι] {inst : GuillotineProblem ι}
    {t : GuillotineTree ι} (hd : t.IsDemandValid inst) :
    t.totalProfit inst ≤ ∑ i : ι, (inst.pieces i).demand * (inst.pieces i).profit := by
  classical
  rw [totalProfit_eq_sum_count]
  exact Finset.sum_le_sum fun i _ ↦
    Nat.mul_le_mul_right _ ((isDemandValid_iff_count.mp hd) i)

end GuillotineTree

namespace GuillotineProblem

/-- Set of achievable profits of demand-valid guillotine packings of plate `j`. -/
def achievableProfits {ι : Type*} (inst : GuillotineProblem ι) (j : Plate) : Set ℕ :=
  {p : ℕ | ∃ t : GuillotineTree ι, t.IsPackingOf inst j ∧ t.totalProfit inst = p}

lemma achievableProfits_nonempty {ι : Type*} (inst : GuillotineProblem ι) (j : Plate) :
    (inst.achievableProfits j).Nonempty :=
  ⟨0, .waste, GuillotineTree.isPackingOf_waste inst j, rfl⟩

lemma achievableProfits_bddAbove {ι : Type*} [Finite ι] (inst : GuillotineProblem ι)
    (j : Plate) : BddAbove (inst.achievableProfits j) := by
  let _ := Fintype.ofFinite ι
  exact ⟨∑ i : ι, (inst.pieces i).demand * (inst.pieces i).profit, fun _ ⟨_, ht, hp⟩ ↦
    hp ▸ GuillotineTree.totalProfit_le_demandSum ht.2⟩

/-- Optimal guillotine profit achievable on a given plate `j`. -/
noncomputable def optimalPlateProfit {ι : Type*} (inst : GuillotineProblem ι) (j : Plate) : ℕ :=
  sSup (inst.achievableProfits j)

lemma optimalPlateProfit_def {ι : Type*} (inst : GuillotineProblem ι) (j : Plate) :
    inst.optimalPlateProfit j = sSup (inst.achievableProfits j) := by
  unfold optimalPlateProfit; rfl

/-- Optimal G2KP profit on the original plate. -/
noncomputable def optimalProfit {ι : Type*} (inst : GuillotineProblem ι) : ℕ :=
  inst.optimalPlateProfit inst.originalPlate

lemma optimalProfit_def {ι : Type*} (inst : GuillotineProblem ι) :
    inst.optimalProfit = inst.optimalPlateProfit inst.originalPlate := by
  unfold optimalProfit; rfl

/-- Every demand-valid packing of `j` has profit `≤ optimalPlateProfit inst j`. -/
lemma totalProfit_le_optimalPlateProfit {ι : Type*} [Finite ι] {inst : GuillotineProblem ι}
    {j : Plate} {t : GuillotineTree ι} (ht : t.IsPackingOf inst j) :
    t.totalProfit inst ≤ inst.optimalPlateProfit j := by
  rw [optimalPlateProfit_def]
  exact le_csSup (inst.achievableProfits_bddAbove j) ⟨t, ht, rfl⟩

/-- `optimalPlateProfit` is attained by an actual demand-valid guillotine packing of `j`. -/
lemma exists_optimal_packing {ι : Type*} [Finite ι] (inst : GuillotineProblem ι) (j : Plate) :
    ∃ t : GuillotineTree ι,
      t.IsPackingOf inst j ∧ t.totalProfit inst = inst.optimalPlateProfit j := by
  rw [optimalPlateProfit_def]
  exact Nat.sSup_mem (inst.achievableProfits_nonempty j) (inst.achievableProfits_bddAbove j)

/-- `optimalPlateProfit` is monotone under plate inclusion `j ≤ k`. -/
lemma optimalPlateProfit_mono {ι : Type*} [Finite ι] (inst : GuillotineProblem ι)
    {j k : Plate} (hjk : j ≤ k) :
    inst.optimalPlateProfit j ≤ inst.optimalPlateProfit k := by
  rcases inst.exists_optimal_packing j with ⟨t, ht, hprof⟩
  rw [← hprof]
  exact inst.totalProfit_le_optimalPlateProfit ⟨ht.1.mono hjk, ht.2⟩

end GuillotineProblem

end Optimization
