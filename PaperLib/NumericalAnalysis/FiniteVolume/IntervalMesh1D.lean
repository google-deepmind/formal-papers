module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Finite-Volume Interval Meshes and Staggered Dual Half-Cells

Textbook geometry and integral calculus on one-dimensional finite-volume interval meshes and their
vertex-centered staggered dual half-cells under standard Lean axioms:

1. **Primal interval mesh (`IntervalMesh1D`)**: strictly increasing node coordinates
   $x_0 < x_1 < \dots < x_I$ ($I \ge 1$), primal cell widths $\Delta x_k = x_{k+1} - x_k > 0$,
   telescoping domain length $\sum_k \Delta x_k = x_I - x_0$, strictly increasing cell midpoints
   $x_{k+1/2} = (x_k + x_{k+1}) / 2$, and uniform partitions `IntervalMesh1D.uniform`.
2. **Staggered dual half-cells**: one-sided adjacent cell widths `leftCellWidth` and
   `rightCellWidth`, dual widths `halfCellWidth` ($\Delta x_{i+1/2} = (\Delta x_{i+1} +
   \Delta x_i) / 2$ at interior nodes and half cell widths at $i = 0, I$), and dual endpoints
   `halfCellLeft` and `halfCellRight` with $x_{i-1/2} \le x_i \le x_{i+1/2}$.
3. **Cell averages and extended nodal-plus-cell grid vectors**: extended indexing `cellExtIdx`,
   integral cell averages `intervalCellAvg` (linearity, constant reproduction, nonnegativity,
   positivity, and midpoint exactness for affine functions), and `fvNodeAndAvgGrid`.
4. **Width-weighted dual half-cell averages and piecewise-constant integration**:
   one-sided cell coefficients `leftCellCoeff` and `rightCellCoeff`, width-weighted averages
   `halfCellAvg`, exact integration `integral_piecewiseConst_halfCell`, and a non-degenerate
   witness on the nonuniform two-cell mesh $[0, 1, 3]$.

## Main declarations

* `NumericalAnalysis.FiniteVolume.IntervalMesh1D`, `IntervalMesh1D.cellWidth`,
  `IntervalMesh1D.cellMid`, `IntervalMesh1D.leftCellWidth`, `IntervalMesh1D.rightCellWidth`,
  `IntervalMesh1D.halfCellWidth`, `IntervalMesh1D.halfCellLeft`, `IntervalMesh1D.halfCellRight`,
  `IntervalMesh1D.uniform`.
* `NumericalAnalysis.FiniteVolume.cellExtIdx`, `NumericalAnalysis.FiniteVolume.intervalCellAvg`,
  `NumericalAnalysis.FiniteVolume.fvNodeAndAvgGrid`, `NumericalAnalysis.FiniteVolume.leftCellCoeff`,
  `NumericalAnalysis.FiniteVolume.rightCellCoeff`, `NumericalAnalysis.FiniteVolume.halfCellAvg`,
  `NumericalAnalysis.FiniteVolume.integral_piecewiseConst_halfCell`,
  `NumericalAnalysis.FiniteVolume.exists_intervalMesh1D_halfCellAvg_witness`.

## References

* Caleb A. Shaw, Dmitriy Y. Anistratov, *Hybrid Weight Window Method for Global Time-Dependent
  Monte Carlo Particle Transport Calculations*, arXiv:2512.19925 (2026) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

namespace NumericalAnalysis.FiniteVolume

open MeasureTheory

/-! ### 1. Primal One-Dimensional Interval Mesh -/

/-- One-dimensional finite-volume interval mesh with `I` cells (`I ≥ 1`) defined by strictly
increasing node coordinates `x : Fin (I + 1) → ℝ`. -/
@[ext]
structure IntervalMesh1D (I : ℕ) [NeZero I] where
  /-- Strictly increasing node coordinates `x₀ < x₁ < ... < x_I`. -/
  x : Fin (I + 1) → ℝ
  /-- Node coordinates are strictly increasing. -/
  strictMono_x : StrictMono x

namespace IntervalMesh1D

variable {I : ℕ} [NeZero I]

/-- Width `x_{k+1} - x_k` of primal cell `k : Fin I`. -/
@[expose] def cellWidth (m : IntervalMesh1D I) (k : Fin I) : ℝ := m.x k.succ - m.x k.castSucc

/-- Definitional unfolding of `IntervalMesh1D.cellWidth`. -/
theorem cellWidth_def (m : IntervalMesh1D I) (k : Fin I) :
    m.cellWidth k = m.x k.succ - m.x k.castSucc := rfl

/-- Every primal cell of an `IntervalMesh1D` has strictly positive width. -/
theorem cellWidth_pos (m : IntervalMesh1D I) (k : Fin I) : 0 < m.cellWidth k :=
  sub_pos.mpr (m.strictMono_x Fin.castSucc_lt_succ)

/-- Telescoping sum of primal cell widths equals the total interval length `x_I - x₀`. -/
theorem sum_cellWidth (m : IntervalMesh1D I) :
    ∑ k : Fin I, m.cellWidth k = m.x (Fin.last I) - m.x 0 := by
  simp only [cellWidth_def, Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_succ m.x, Fin.sum_univ_castSucc m.x]

/-- Midpoint `(x_k + x_{k+1}) / 2` of primal cell `k : Fin I`. -/
@[expose] def cellMid (m : IntervalMesh1D I) (k : Fin I) : ℝ := (m.x k.castSucc + m.x k.succ) / 2

/-- Definitional unfolding of `IntervalMesh1D.cellMid`. -/
theorem cellMid_def (m : IntervalMesh1D I) (k : Fin I) :
    m.cellMid k = (m.x k.castSucc + m.x k.succ) / 2 := rfl

/-- Left endpoint `x_k` of cell `k` is strictly less than its midpoint. -/
theorem x_castSucc_lt_cellMid (m : IntervalMesh1D I) (k : Fin I)
    : m.x k.castSucc < m.cellMid k := by
  rw [cellMid_def]; linarith [m.strictMono_x (Fin.castSucc_lt_succ (i := k))]

/-- Midpoint of cell `k` is strictly less than its right endpoint `x_{k+1}`. -/
theorem cellMid_lt_x_succ (m : IntervalMesh1D I) (k : Fin I) : m.cellMid k < m.x k.succ := by
  rw [cellMid_def]; linarith [m.strictMono_x (Fin.castSucc_lt_succ (i := k))]

/-- Cell midpoints are strictly increasing across cells `k : Fin I`. -/
theorem cellMid_strictMono (m : IntervalMesh1D I) : StrictMono m.cellMid := fun a b hab ↦ by
  rw [cellMid_def, cellMid_def]
  linarith [m.strictMono_x (Fin.castSucc_lt_castSucc_iff.mpr hab),
    m.strictMono_x (Fin.succ_lt_succ_iff.mpr hab)]

/-! ### 2. Staggered Dual Half-Cell Widths and Endpoints -/

/-- Width of the cell immediately to the left of node `i : Fin (I + 1)`, or `0` at `i = 0`. -/
@[expose] def leftCellWidth (m : IntervalMesh1D I) (i : Fin (I + 1)) : ℝ :=
  if h : 0 < i.val then m.cellWidth ⟨i.val - 1, by omega⟩ else 0

/-- Definitional unfolding of `IntervalMesh1D.leftCellWidth`. -/
theorem leftCellWidth_def (m : IntervalMesh1D I) (i : Fin (I + 1)) :
    m.leftCellWidth i = if h : 0 < i.val then m.cellWidth ⟨i.val - 1, by omega⟩ else 0 := rfl

/-- At left boundary node `i = 0`, `leftCellWidth` vanishes. -/
@[simp, grind =] theorem leftCellWidth_zero (m : IntervalMesh1D I) : m.leftCellWidth 0 = 0 := by
  simp [leftCellWidth_def]

/-- At successor node `k.succ`, `leftCellWidth` equals the width of cell `k`. -/
@[simp, grind =] theorem leftCellWidth_succ (m : IntervalMesh1D I) (k : Fin I) :
    m.leftCellWidth k.succ = m.cellWidth k := by simp [leftCellWidth_def]

/-- `leftCellWidth` is everywhere nonnegative. -/
theorem leftCellWidth_nonneg (m : IntervalMesh1D I) (i : Fin (I + 1)) : 0 ≤ m.leftCellWidth i := by
  rw [leftCellWidth_def]; split_ifs; exacts [(m.cellWidth_pos _).le, le_rfl]

/-- Width of the cell immediately to the right of node `i : Fin (I + 1)`, or `0` at `i = I`. -/
@[expose] def rightCellWidth (m : IntervalMesh1D I) (i : Fin (I + 1)) : ℝ :=
  if h : i.val < I then m.cellWidth ⟨i.val, h⟩ else 0

/-- Definitional unfolding of `IntervalMesh1D.rightCellWidth`. -/
theorem rightCellWidth_def (m : IntervalMesh1D I) (i : Fin (I + 1)) :
    m.rightCellWidth i = if h : i.val < I then m.cellWidth ⟨i.val, h⟩ else 0 := rfl

/-- At `k.castSucc`, `rightCellWidth` equals the width of cell `k`. -/
@[simp, grind =] theorem rightCellWidth_castSucc (m : IntervalMesh1D I) (k : Fin I) :
    m.rightCellWidth k.castSucc = m.cellWidth k := by simp [rightCellWidth_def, k.isLt]

/-- At right boundary node `Fin.last I`, `rightCellWidth` vanishes. -/
@[simp, grind =] theorem rightCellWidth_last (m : IntervalMesh1D I) :
    m.rightCellWidth (Fin.last I) = 0 := by simp [rightCellWidth_def]

/-- `rightCellWidth` is everywhere nonnegative. -/
theorem rightCellWidth_nonneg (m : IntervalMesh1D I) (i : Fin (I + 1)) : 0 ≤
    m.rightCellWidth i := by
  rw [rightCellWidth_def]; split_ifs; exacts [(m.cellWidth_pos _).le, le_rfl]

/-- Staggered dual half-cell width `(rightCellWidth i + leftCellWidth i) / 2` centered at node
`i : Fin (I + 1)`. -/
@[expose] def halfCellWidth (m : IntervalMesh1D I) (i : Fin (I + 1)) : ℝ :=
  (m.rightCellWidth i + m.leftCellWidth i) / 2

/-- Definitional unfolding of `IntervalMesh1D.halfCellWidth`. -/
theorem halfCellWidth_def (m : IntervalMesh1D I) (i : Fin (I + 1)) :
    m.halfCellWidth i = (m.rightCellWidth i + m.leftCellWidth i) / 2 := rfl

/-- Every dual half-cell has strictly positive width. -/
theorem halfCellWidth_pos (m : IntervalMesh1D I) (i : Fin (I + 1)) : 0 < m.halfCellWidth i := by
  rw [halfCellWidth_def]; have hI : 0 < I := NeZero.pos I
  by_cases hi : i.val < I
  · have hr : 0 < m.rightCellWidth i := by
      rw [rightCellWidth_def]; split_ifs; exact m.cellWidth_pos _
    linarith [m.leftCellWidth_nonneg i]
  · have h0 : 0 < i.val := by omega
    have hl : 0 < m.leftCellWidth i := by
      rw [leftCellWidth_def]; split_ifs; exact m.cellWidth_pos _
    linarith [m.rightCellWidth_nonneg i]

/-- Left boundary half-cell width equals half the width of cell `0`. -/
@[simp, grind =] theorem halfCellWidth_zero (m : IntervalMesh1D I) :
    m.halfCellWidth 0 = m.cellWidth 0 / 2 := by
  have hr : m.rightCellWidth 0 = m.cellWidth 0 := by simpa using m.rightCellWidth_castSucc 0
  rw [halfCellWidth_def, leftCellWidth_zero, hr, add_zero]

/-- Right boundary half-cell width equals half the width of the last cell `I - 1`. -/
@[simp, grind =] theorem halfCellWidth_last (m : IntervalMesh1D I) :
    m.halfCellWidth (Fin.last I) =
      m.cellWidth ⟨I - 1, Nat.sub_lt (NeZero.pos I) one_pos⟩ / 2 := by
  have hpos : 0 < (Fin.last I : Fin (I + 1)).val := by simpa using NeZero.pos I
  rw [halfCellWidth_def, rightCellWidth_last, zero_add, leftCellWidth_def]; split_ifs; rfl

/-- At interior node `0 < i < I`, `halfCellWidth` equals the average of adjacent cell widths. -/
theorem halfCellWidth_interior (m : IntervalMesh1D I) {i : Fin (I + 1)}
    (h0 : 0 < i.val) (hI : i.val < I) :
    m.halfCellWidth i = (m.cellWidth ⟨i.val, hI⟩ + m.cellWidth ⟨i.val - 1, by omega⟩) / 2 := by
  rw [halfCellWidth_def, rightCellWidth_def, leftCellWidth_def]; split_ifs; rfl

/-- Left endpoint of the staggered dual half-cell centered at node `i : Fin (I + 1)`. -/
@[expose] def halfCellLeft (m : IntervalMesh1D I) (i : Fin (I + 1)) : ℝ :=
  if h : 0 < i.val then m.cellMid ⟨i.val - 1, by omega⟩ else m.x 0

/-- Right endpoint of the staggered dual half-cell centered at node `i : Fin (I + 1)`. -/
@[expose] def halfCellRight (m : IntervalMesh1D I) (i : Fin (I + 1)) : ℝ :=
  if h : i.val < I then m.cellMid ⟨i.val, h⟩ else m.x (Fin.last I)

/-- Definitional unfolding of `IntervalMesh1D.halfCellLeft`. -/
theorem halfCellLeft_def (m : IntervalMesh1D I) (i : Fin (I + 1)) :
    m.halfCellLeft i = if h : 0 < i.val then m.cellMid ⟨i.val - 1, by omega⟩ else m.x 0 := rfl

/-- Definitional unfolding of `IntervalMesh1D.halfCellRight`. -/
theorem halfCellRight_def (m : IntervalMesh1D I) (i : Fin (I + 1)) :
    m.halfCellRight i = if h : i.val < I then m.cellMid ⟨i.val, h⟩ else m.x (Fin.last I) := rfl

/-- Left dual half-cell endpoint satisfies `halfCellLeft i ≤ x_i`. -/
theorem halfCellLeft_le_node (m : IntervalMesh1D I) (i : Fin (I + 1)) : m.halfCellLeft i ≤
    m.x i := by
  rw [halfCellLeft_def]; split_ifs with h
  · have hsucc : (⟨i.val - 1, by omega⟩ : Fin I).succ = i := by ext; simp; omega
    exact (hsucc ▸ m.cellMid_lt_x_succ ⟨i.val - 1, by omega⟩).le
  · have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [hi0]

/-- Node `i` satisfies `x_i ≤ halfCellRight i`. -/
theorem node_le_halfCellRight (m : IntervalMesh1D I) (i : Fin (I + 1)) :
    m.x i ≤ m.halfCellRight i := by
  rw [halfCellRight_def]; split_ifs with h
  · have hcs : (⟨i.val, h⟩ : Fin I).castSucc = i := by ext; rfl
    exact (hcs ▸ m.x_castSucc_lt_cellMid ⟨i.val, h⟩).le
  · have hiI : i = Fin.last I := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [hiI]

/-- Distance from `halfCellLeft i` to `x_i` equals `leftCellWidth i / 2`. -/
theorem node_sub_halfCellLeft (m : IntervalMesh1D I) (i : Fin (I + 1)) :
    m.x i - m.halfCellLeft i = m.leftCellWidth i / 2 := by
  rw [halfCellLeft_def, leftCellWidth_def]; split_ifs with h
  · rw [cellMid_def, cellWidth_def]
    have hsucc : (⟨i.val - 1, by omega⟩ : Fin I).succ = i := by ext; simp; omega
    rw [hsucc]; ring
  · have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [hi0]; ring

/-- Distance from `x_i` to `halfCellRight i` equals `rightCellWidth i / 2`. -/
theorem halfCellRight_sub_node (m : IntervalMesh1D I) (i : Fin (I + 1)) :
    m.halfCellRight i - m.x i = m.rightCellWidth i / 2 := by
  rw [halfCellRight_def, rightCellWidth_def]; split_ifs with h
  · rw [cellMid_def, cellWidth_def]
    have hcs : (⟨i.val, h⟩ : Fin I).castSucc = i := by ext; rfl
    rw [hcs]; ring
  · have hiI : i = Fin.last I := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [hiI]; ring

/-- Dual half-cell length `halfCellRight i - halfCellLeft i` equals `halfCellWidth i`. -/
theorem halfCellRight_sub_halfCellLeft (m : IntervalMesh1D I) (i : Fin (I + 1)) :
    m.halfCellRight i - m.halfCellLeft i = m.halfCellWidth i := by
  rw [halfCellWidth_def]; linarith [m.node_sub_halfCellLeft i, m.halfCellRight_sub_node i]

end IntervalMesh1D

namespace IntervalMesh1D

/-- Uniform 1D interval mesh partitioning `[a, b]` (`a < b`) into `I` equal-width cells. -/
def uniform (a b : ℝ) (hab : a < b) (I : ℕ) [NeZero I] : IntervalMesh1D I where
  x i := a + (i.val : ℝ) * ((b - a) / (I : ℝ))
  strictMono_x i j hij := by
    have hdx : 0 < (b - a) / (I : ℝ) :=
      div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (NeZero.pos I))
    linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij : (i.val : ℝ) < j.val) hdx]

/-- Node coordinate formula for `IntervalMesh1D.uniform`. -/
@[simp, grind =] theorem uniform_x (a b : ℝ) (hab : a < b) (I : ℕ) [NeZero I] (i : Fin (I + 1)) :
    (uniform a b hab I).x i = a + (i.val : ℝ) * ((b - a) / (I : ℝ)) := by unfold uniform; rfl

/-- Every cell of `IntervalMesh1D.uniform a b hab I` has constant width `(b - a) / I`. -/
@[simp, grind =] theorem uniform_cellWidth (a b : ℝ) (hab : a < b) (I : ℕ) [NeZero I] (k : Fin I) :
    (uniform a b hab I).cellWidth k = (b - a) / (I : ℝ) := by
  simp only [cellWidth_def, uniform_x, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

end IntervalMesh1D

/-! ### 3. Extended Indexing, Cell Averages, and Node-Plus-Cell Grid Vectors -/

/-- Maps cell index `k : Fin I` into extended boundary-node and cell-center index `Fin (I + 2)`. -/
@[expose] def cellExtIdx {I : ℕ} (k : Fin I) : Fin (I + 2) :=
  ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt k.isLt)⟩

/-- Definitional unfolding of `cellExtIdx`. -/
theorem cellExtIdx_def {I : ℕ} (k : Fin I) :
    cellExtIdx k = ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt k.isLt)⟩ := rfl

/-- Underlying natural-number value of `cellExtIdx k` is `k.1 + 1`. -/
@[simp, grind =] theorem cellExtIdx_val {I : ℕ} (k : Fin I) : (cellExtIdx k).val = k.val + 1 := rfl

/-- Embedding `(k.castSucc : Fin (I + 1)).succ` equals `cellExtIdx k`. -/
@[simp, grind =] theorem cellExtIdx_castSucc {I : ℕ} (k : Fin I) :
    (k.castSucc : Fin (I + 1)).succ = cellExtIdx k := by ext; rfl

/-- Embedding `(k.succ : Fin (I + 1)).castSucc` equals `cellExtIdx k`. -/
theorem cellExtIdx_succ_castSucc {I : ℕ} (k : Fin I) :
    (k.succ : Fin (I + 1)).castSucc = cellExtIdx k := by ext; rfl

/-- Integral cell average `(1 / (x₁ - x₀)) * ∫ x in x₀..x₁, f x` of `f : ℝ → ℝ` over `[x₀, x₁]`.
-/
def intervalCellAvg (x₀ x₁ : ℝ) (f : ℝ → ℝ) : ℝ := (1 / (x₁ - x₀)) * ∫ x in x₀..x₁, f x

/-- Definitional unfolding of `intervalCellAvg`. -/
theorem intervalCellAvg_def (x₀ x₁ : ℝ) (f : ℝ → ℝ) :
    intervalCellAvg x₀ x₁ f = (1 / (x₁ - x₀)) * ∫ x in x₀..x₁, f x := by
  unfold intervalCellAvg; rfl

/-- Additivity of `intervalCellAvg` for interval-integrable functions. -/
theorem intervalCellAvg_add {x₀ x₁ : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume x₀ x₁) (hg : IntervalIntegrable g volume x₀ x₁) :
    intervalCellAvg x₀ x₁ (fun x ↦ f x + g x) =
      intervalCellAvg x₀ x₁ f + intervalCellAvg x₀ x₁ g := by
  rw [intervalCellAvg_def, intervalCellAvg_def, intervalCellAvg_def,
    intervalIntegral.integral_add hf hg, mul_add]

/-- Scalar homogeneity of `intervalCellAvg`. -/
theorem intervalCellAvg_smul (x₀ x₁ c : ℝ) (f : ℝ → ℝ) :
    intervalCellAvg x₀ x₁ (fun x ↦ c * f x) = c * intervalCellAvg x₀ x₁ f := by
  rw [intervalCellAvg_def, intervalCellAvg_def, intervalIntegral.integral_const_mul]; ring

/-- Constant reproduction of `intervalCellAvg` on nondegenerate intervals `x₀ ≠ x₁`. -/
theorem intervalCellAvg_const {x₀ x₁ : ℝ} (h : x₀ ≠ x₁) (c : ℝ) :
    intervalCellAvg x₀ x₁ (fun _ ↦ c) = c := by
  rw [intervalCellAvg_def, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [sub_ne_zero.mpr h.symm]

/-- Nonnegativity of `intervalCellAvg` for nonnegative integrands on `x₀ ≤ x₁`. -/
theorem intervalCellAvg_nonneg {x₀ x₁ : ℝ} (hle : x₀ ≤ x₁) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc x₀ x₁, 0 ≤ f x) : 0 ≤ intervalCellAvg x₀ x₁ f :=
  mul_nonneg (div_nonneg zero_le_one (sub_nonneg.mpr hle)) (intervalIntegral.integral_nonneg hle hf)

/-- Strict positivity of `intervalCellAvg` for strictly positive integrable functions on `x₀ < x₁`.
-/
theorem intervalCellAvg_pos {x₀ x₁ : ℝ} (hlt : x₀ < x₁) {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume x₀ x₁)
    (hf_pos : ∀ x ∈ Set.Ioo x₀ x₁, 0 < f x) : 0 < intervalCellAvg x₀ x₁ f :=
  mul_pos (div_pos one_pos (sub_pos.mpr hlt))
    (intervalIntegral.intervalIntegral_pos_of_pos_on hf_int hf_pos hlt)

/-- Exactness of `intervalCellAvg` for affine functions: `intervalCellAvg x₀ x₁` equals
evaluation at the midpoint `(x₀ + x₁) / 2`. -/
theorem intervalCellAvg_affine {x₀ x₁ : ℝ} (h : x₀ ≠ x₁) (a b : ℝ) :
    intervalCellAvg x₀ x₁ (fun x ↦ a * x + b) = a * ((x₀ + x₁) / 2) + b := by
  have hlin : IntervalIntegrable (fun x : ℝ ↦ a * x) volume x₀ x₁ :=
    (continuous_const.mul continuous_id).intervalIntegrable x₀ x₁
  rw [intervalCellAvg_def, intervalIntegral.integral_add hlin intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [sub_ne_zero.mpr h.symm]; ring

/-- Extended finite-volume grid vector on `Fin (I + 2)` combining boundary point evaluations
`f x₀`, `f x_I` with primal cell averages over `[x_k, x_{k+1}]` at `cellExtIdx k`. -/
def fvNodeAndAvgGrid {I : ℕ} [NeZero I] (m : IntervalMesh1D I) (f : ℝ → ℝ) : Fin (I + 2) → ℝ :=
  fun j ↦ if h0 : j.val = 0 then f (m.x 0)
    else if hI : j.val = I + 1 then f (m.x (Fin.last I))
    else intervalCellAvg (m.x (⟨j.val - 1, by omega⟩ : Fin I).castSucc)
      (m.x (⟨j.val - 1, by omega⟩ : Fin I).succ) f

/-- Definitional unfolding of `fvNodeAndAvgGrid`. -/
theorem fvNodeAndAvgGrid_def {I : ℕ} [NeZero I] (m : IntervalMesh1D I) (f : ℝ → ℝ)
    (j : Fin (I + 2)) :
    fvNodeAndAvgGrid m f j = if h0 : j.val = 0 then f (m.x 0)
      else if hI : j.val = I + 1 then f (m.x (Fin.last I))
      else intervalCellAvg (m.x (⟨j.val - 1, by omega⟩ : Fin I).castSucc)
        (m.x (⟨j.val - 1, by omega⟩ : Fin I).succ) f := by unfold fvNodeAndAvgGrid; rfl

/-- Evaluation of `fvNodeAndAvgGrid` at left boundary index `0`. -/
@[simp, grind =] theorem fvNodeAndAvgGrid_zero {I : ℕ} [NeZero I] (m : IntervalMesh1D I)
    (f : ℝ → ℝ) : fvNodeAndAvgGrid m f 0 = f (m.x 0) := by simp [fvNodeAndAvgGrid_def]

/-- Evaluation of `fvNodeAndAvgGrid` at right boundary index `Fin.last (I + 1)`. -/
@[simp, grind =] theorem fvNodeAndAvgGrid_last {I : ℕ} [NeZero I] (m : IntervalMesh1D I)
    (f : ℝ → ℝ) : fvNodeAndAvgGrid m f (Fin.last (I + 1)) = f (m.x (Fin.last I)) := by
  simp [fvNodeAndAvgGrid_def]

/-- Evaluation of `fvNodeAndAvgGrid` at interior cell index `cellExtIdx k`. -/
@[simp, grind =] theorem fvNodeAndAvgGrid_cell {I : ℕ} [NeZero I] (m : IntervalMesh1D I)
    (f : ℝ → ℝ) (k : Fin I) :
    fvNodeAndAvgGrid m f (cellExtIdx k) = intervalCellAvg (m.x k.castSucc) (m.x k.succ) f := by
  have hk0 : (cellExtIdx k).val ≠ 0 := by simp
  have hkI : (cellExtIdx k).val ≠ I + 1 := by simp; omega
  rw [fvNodeAndAvgGrid_def]; simp only [hk0, ↓reduceDIte, hkI]; rfl

/-- Evaluation of a midpoint-exact function `f` at `m.halfCellLeft i` equals
`fvNodeAndAvgGrid m f i.castSucc`. -/
theorem fvNodeAndAvgGrid_halfCellLeft {I : ℕ} [NeZero I] (m : IntervalMesh1D I) (f : ℝ → ℝ)
    (hmid : ∀ k : Fin I, f (m.cellMid k) = intervalCellAvg (m.x k.castSucc) (m.x k.succ) f)
    (i : Fin (I + 1)) : f (m.halfCellLeft i) = fvNodeAndAvgGrid m f i.castSucc := by
  rw [IntervalMesh1D.halfCellLeft_def]; split_ifs with h0
  · have hext : i.castSucc = cellExtIdx ⟨i.val - 1, by omega⟩ := by
      ext; simp only [Fin.val_castSucc, cellExtIdx_val]; omega
    rw [hext, fvNodeAndAvgGrid_cell, hmid]
  · have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    simp [hi0]

/-- Evaluation of a midpoint-exact function `f` at `m.halfCellRight i` equals
`fvNodeAndAvgGrid m f i.succ`. -/
theorem fvNodeAndAvgGrid_halfCellRight {I : ℕ} [NeZero I] (m : IntervalMesh1D I) (f : ℝ → ℝ)
    (hmid : ∀ k : Fin I, f (m.cellMid k) = intervalCellAvg (m.x k.castSucc) (m.x k.succ) f)
    (i : Fin (I + 1)) : f (m.halfCellRight i) = fvNodeAndAvgGrid m f i.succ := by
  rw [IntervalMesh1D.halfCellRight_def]; split_ifs with hI
  · have hext : i.succ = cellExtIdx ⟨i.val, hI⟩ := by ext; rfl
    rw [hext, fvNodeAndAvgGrid_cell, hmid]
  · have hiI : i = Fin.last I := Fin.ext (by simp only [Fin.val_last]; omega)
    simp [hiI]

/-! ### 4. Width-Weighted Half-Cell Averages and Piecewise-Constant Integration -/

/-- Cell-wise coefficient immediately to the left of node `i : Fin (I + 1)`, or `0` at `i = 0`. -/
@[expose] def leftCellCoeff {I : ℕ} (c : Fin I → ℝ) (i : Fin (I + 1)) : ℝ :=
  if h : 0 < i.val then c ⟨i.val - 1, by omega⟩ else 0

/-- Definitional unfolding of `leftCellCoeff`. -/
theorem leftCellCoeff_def {I : ℕ} (c : Fin I → ℝ) (i : Fin (I + 1)) :
    leftCellCoeff c i = if h : 0 < i.val then c ⟨i.val - 1, by omega⟩ else 0 := rfl

/-- At `i = 0`, `leftCellCoeff` vanishes. -/
@[simp, grind =] theorem leftCellCoeff_zero {I : ℕ} (c : Fin I → ℝ) :
    leftCellCoeff c 0 = 0 := by simp [leftCellCoeff_def]

/-- At successor node `k.succ`, `leftCellCoeff` equals `c k`. -/
@[simp, grind =] theorem leftCellCoeff_succ {I : ℕ} (c : Fin I → ℝ) (k : Fin I) :
    leftCellCoeff c k.succ = c k := by simp [leftCellCoeff_def]

/-- Cell-wise coefficient immediately to the right of node `i : Fin (I + 1)`, or `0` at `i = I`.
-/
@[expose] def rightCellCoeff {I : ℕ} (c : Fin I → ℝ) (i : Fin (I + 1)) : ℝ :=
  if h : i.val < I then c ⟨i.val, h⟩ else 0

/-- Definitional unfolding of `rightCellCoeff`. -/
theorem rightCellCoeff_def {I : ℕ} (c : Fin I → ℝ) (i : Fin (I + 1)) :
    rightCellCoeff c i = if h : i.val < I then c ⟨i.val, h⟩ else 0 := rfl

/-- At `k.castSucc`, `rightCellCoeff` equals `c k`. -/
@[simp, grind =] theorem rightCellCoeff_castSucc {I : ℕ} (c : Fin I → ℝ) (k : Fin I) :
    rightCellCoeff c k.castSucc = c k := by simp [rightCellCoeff_def, k.isLt]

/-- At `i = Fin.last I`, `rightCellCoeff` vanishes. -/
@[simp, grind =] theorem rightCellCoeff_last {I : ℕ} (c : Fin I → ℝ) :
    rightCellCoeff c (Fin.last I) = 0 := by simp [rightCellCoeff_def]

/-- Width-weighted dual half-cell average of cell-wise coefficients `c : Fin I → ℝ` centered at
node `i : Fin (I + 1)`. -/
def halfCellAvg {I : ℕ} [NeZero I] (m : IntervalMesh1D I) (c : Fin I → ℝ) (i : Fin (I + 1)) : ℝ :=
  (rightCellCoeff c i * m.rightCellWidth i + leftCellCoeff c i * m.leftCellWidth i) /
    (m.rightCellWidth i + m.leftCellWidth i)

/-- Definitional unfolding of `halfCellAvg`. -/
theorem halfCellAvg_def {I : ℕ} [NeZero I] (m : IntervalMesh1D I) (c : Fin I → ℝ)
    (i : Fin (I + 1)) :
    halfCellAvg m c i =
      (rightCellCoeff c i * m.rightCellWidth i + leftCellCoeff c i * m.leftCellWidth i) /
        (m.rightCellWidth i + m.leftCellWidth i) := by unfold halfCellAvg; rfl

private lemma rightPlusLeft_pos {I : ℕ} [NeZero I] (m : IntervalMesh1D I) (i : Fin (I + 1)) :
    0 < m.rightCellWidth i + m.leftCellWidth i := by
  have h := m.halfCellWidth_pos i; rw [IntervalMesh1D.halfCellWidth_def] at h; linarith

/-- At interior node `0 < i < I`, `halfCellAvg` reduces to the width-weighted average of `c i`
and `c (i - 1)`. -/
theorem halfCellAvg_interior {I : ℕ} [NeZero I] (m : IntervalMesh1D I) (c : Fin I → ℝ)
    {i : Fin (I + 1)} (h0 : 0 < i.val) (hI : i.val < I) :
    halfCellAvg m c i =
      (c ⟨i.val, hI⟩ * m.cellWidth ⟨i.val, hI⟩ +
        c ⟨i.val - 1, by omega⟩ * m.cellWidth ⟨i.val - 1, by omega⟩) /
        (m.cellWidth ⟨i.val, hI⟩ + m.cellWidth ⟨i.val - 1, by omega⟩) := by
  rw [halfCellAvg_def, rightCellCoeff, leftCellCoeff, IntervalMesh1D.rightCellWidth_def,
    IntervalMesh1D.leftCellWidth_def]
  split_ifs; rfl

/-- At left boundary node `i = 0`, `halfCellAvg` equals the leftmost cell value `c 0`. -/
@[simp, grind =] theorem halfCellAvg_zero {I : ℕ} [NeZero I] (m : IntervalMesh1D I)
    (c : Fin I → ℝ) : halfCellAvg m c 0 = c 0 := by
  have hr : rightCellCoeff c (0 : Fin (I + 1)) = c 0 := by simpa using rightCellCoeff_castSucc c 0
  have hrw : m.rightCellWidth 0 = m.cellWidth 0 := by simpa using m.rightCellWidth_castSucc 0
  rw [halfCellAvg_def, hr, hrw, leftCellCoeff_zero, m.leftCellWidth_zero]
  have hw : m.cellWidth 0 ≠ 0 := (m.cellWidth_pos 0).ne'
  simp only [zero_mul, add_zero]; field_simp [hw]

/-- At right boundary node `i = Fin.last I`, `halfCellAvg` equals `c ⟨I - 1, _⟩`. -/
@[simp, grind =] theorem halfCellAvg_last {I : ℕ} [NeZero I] (m : IntervalMesh1D I)
    (c : Fin I → ℝ) :
    halfCellAvg m c (Fin.last I) = c ⟨I - 1, Nat.sub_lt (NeZero.pos I) one_pos⟩ := by
  have hpos : 0 < (Fin.last I : Fin (I + 1)).val := by simpa using NeZero.pos I
  have hl : leftCellCoeff c (Fin.last I) = c ⟨I - 1, Nat.sub_lt (NeZero.pos I) one_pos⟩ := by
    rw [leftCellCoeff_def]; split_ifs; rfl
  have hlw : m.leftCellWidth (Fin.last I) =
      m.cellWidth ⟨I - 1, Nat.sub_lt (NeZero.pos I) one_pos⟩ := by
    rw [IntervalMesh1D.leftCellWidth_def]; split_ifs; rfl
  rw [halfCellAvg_def, rightCellCoeff_last, m.rightCellWidth_last, hl, hlw]
  have hw : m.cellWidth ⟨I - 1, Nat.sub_lt (NeZero.pos I) one_pos⟩ ≠ 0 :=
    (m.cellWidth_pos _).ne'
  simp only [zero_mul, zero_add]; field_simp [hw]

/-- Nonnegativity of `halfCellAvg` when all cell values `c k` are nonnegative. -/
theorem halfCellAvg_nonneg {I : ℕ} [NeZero I] (m : IntervalMesh1D I) {c : Fin I → ℝ}
    (hc : ∀ k, 0 ≤ c k) (i : Fin (I + 1)) : 0 ≤ halfCellAvg m c i := by
  rw [halfCellAvg_def]
  refine div_nonneg (add_nonneg ?_ ?_) (rightPlusLeft_pos m i).le
  · rw [rightCellCoeff_def, IntervalMesh1D.rightCellWidth_def]; split_ifs
    exacts [mul_nonneg (hc _) (m.cellWidth_pos _).le, by simp]
  · rw [leftCellCoeff_def, IntervalMesh1D.leftCellWidth_def]; split_ifs
    exacts [mul_nonneg (hc _) (m.cellWidth_pos _).le, by simp]

/-- Multiplying `halfCellAvg m c i` by `m.halfCellWidth i` clears the denominator. -/
theorem halfCellAvg_mul_halfCellWidth {I : ℕ} [NeZero I] (m : IntervalMesh1D I)
    (c : Fin I → ℝ) (i : Fin (I + 1)) :
    halfCellAvg m c i * m.halfCellWidth i =
      (rightCellCoeff c i * m.rightCellWidth i + leftCellCoeff c i * m.leftCellWidth i) / 2 := by
  rw [halfCellAvg_def, IntervalMesh1D.halfCellWidth_def]
  field_simp [(rightPlusLeft_pos m i).ne']

/-- Exact integral identity for any piecewise-constant function `f` taking value `c k` on each
open primal cell `(x_k, x_{k+1})` over `[m.halfCellLeft i, m.halfCellRight i]`. -/
theorem integral_piecewiseConst_halfCell {I : ℕ} [NeZero I] (m : IntervalMesh1D I)
    (c : Fin I → ℝ) (f : ℝ → ℝ)
    (hf : ∀ k : Fin I, ∀ x ∈ Set.Ioo (m.x k.castSucc) (m.x k.succ), f x = c k)
    (i : Fin (I + 1)) :
    ∫ x in m.halfCellLeft i..m.halfCellRight i, f x = halfCellAvg m c i * m.halfCellWidth i := by
  have hL_le := m.halfCellLeft_le_node i; have hR_le := m.node_le_halfCellRight i
  have hEqL : ∀ h0 : 0 < i.val,
      Set.EqOn f (fun _ ↦ leftCellCoeff c i) (Set.Ioo (m.halfCellLeft i) (m.x i)) := by
    intro h0 x hx
    have ha : m.x (⟨i.val - 1, by omega⟩ : Fin I).castSucc < m.halfCellLeft i := by
      rw [IntervalMesh1D.halfCellLeft_def]; split_ifs; exact m.x_castSucc_lt_cellMid _
    have hb : (⟨i.val - 1, by omega⟩ : Fin I).succ = i := by ext; simp; omega
    rw [hf ⟨i.val - 1, by omega⟩ x ⟨ha.trans hx.1, by rw [hb]; exact hx.2⟩, leftCellCoeff_def]
    split_ifs; rfl
  have hEqR : ∀ hI : i.val < I,
      Set.EqOn f (fun _ ↦ rightCellCoeff c i) (Set.Ioo (m.x i) (m.halfCellRight i)) := by
    intro hI x hx
    have ha : (⟨i.val, hI⟩ : Fin I).castSucc = i := by ext; rfl
    have hb : m.halfCellRight i < m.x (⟨i.val, hI⟩ : Fin I).succ := by
      rw [IntervalMesh1D.halfCellRight_def]; split_ifs; exact m.cellMid_lt_x_succ _
    rw [hf ⟨i.val, hI⟩ x ⟨by rw [ha]; exact hx.1, hx.2.trans hb⟩, rightCellCoeff_def]
    split_ifs; rfl
  have h_left : ∫ x in m.halfCellLeft i..m.x i, f x =
      leftCellCoeff c i * (m.leftCellWidth i / 2) := by
    by_cases h0 : 0 < i.val
    · rw [intervalIntegral.integral_congr_Ioo_of_le hL_le (hEqL h0),
        intervalIntegral.integral_const, smul_eq_mul, m.node_sub_halfCellLeft i, mul_comm]
    · have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      simp [hi0, IntervalMesh1D.halfCellLeft_def]
  have h_right : ∫ x in m.x i..m.halfCellRight i, f x =
      rightCellCoeff c i * (m.rightCellWidth i / 2) := by
    by_cases hI : i.val < I
    · rw [intervalIntegral.integral_congr_Ioo_of_le hR_le (hEqR hI),
        intervalIntegral.integral_const, smul_eq_mul, m.halfCellRight_sub_node i, mul_comm]
    · have hiI : i = Fin.last I := Fin.ext (by simp only [Fin.val_last]; omega)
      simp [hiI, IntervalMesh1D.halfCellRight_def]
  have hintL : IntervalIntegrable f volume (m.halfCellLeft i) (m.x i) := by
    by_cases h0 : 0 < i.val
    · exact (intervalIntegrable_const (c := leftCellCoeff c i)).congr_uIoo
        (by rw [Set.uIoo_of_le hL_le]; exact (hEqL h0).symm)
    · have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      simp [hi0, IntervalMesh1D.halfCellLeft_def]
  have hintR : IntervalIntegrable f volume (m.x i) (m.halfCellRight i) := by
    by_cases hI : i.val < I
    · exact (intervalIntegrable_const (c := rightCellCoeff c i)).congr_uIoo
        (by rw [Set.uIoo_of_le hR_le]; exact (hEqR hI).symm)
    · have hiI : i = Fin.last I := Fin.ext (by simp only [Fin.val_last]; omega)
      simp [hiI, IntervalMesh1D.halfCellRight_def]
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR, h_left, h_right,
    halfCellAvg_mul_halfCellWidth]
  ring

/-- Non-degenerate witness on the nonuniform two-cell mesh `[0, 1, 3]` with cell values
`![1, 2]`, verifying distinct cell widths, dual half-cell widths, width-weighted half-cell
averages, and exact piecewise-constant integration over `[1/2, 2]`. -/
theorem exists_intervalMesh1D_halfCellAvg_witness :
    ∃ m : IntervalMesh1D 2,
      let c : Fin 2 → ℝ := ![1, 2]
      let f : ℝ → ℝ := fun x ↦ if x < 1 then 1 else 2
      m.x = ![0, 1, 3] ∧ m.cellWidth 0 = 1 ∧ m.cellWidth 1 = 2 ∧ m.cellWidth 0 ≠ m.cellWidth 1 ∧
      m.halfCellWidth 0 = 1 / 2 ∧ m.halfCellWidth 1 = 3 / 2 ∧ m.halfCellWidth (Fin.last 2) = 1 ∧
      halfCellAvg m c 0 = 1 ∧ halfCellAvg m c 1 = 5 / 3 ∧ halfCellAvg m c (Fin.last 2) = 2 ∧
      (∫ x in m.halfCellLeft 1..m.halfCellRight 1, f x) = 5 / 2 := by
  have hmono : StrictMono (![0, 1, 3] : Fin 3 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  let m : IntervalMesh1D 2 := ⟨![0, 1, 3], hmono⟩
  refine ⟨m, ?_⟩
  intro c f
  have hw0 : m.cellWidth 0 = 1 := by rw [IntervalMesh1D.cellWidth_def]; norm_num [m]
  have hw1 : m.cellWidth 1 = 2 := by rw [IntervalMesh1D.cellWidth_def]; norm_num [m]
  have hhw0 : m.halfCellWidth 0 = 1 / 2 := by rw [IntervalMesh1D.halfCellWidth_zero, hw0]
  have hhw1 : m.halfCellWidth 1 = 3 / 2 := by
    rw [IntervalMesh1D.halfCellWidth_interior _ (by norm_num) (by norm_num)]
    have ha : m.cellWidth ⟨(1 : Fin 3).val, by norm_num⟩ = 2 := hw1
    have hb : m.cellWidth ⟨(1 : Fin 3).val - 1, by omega⟩ = 1 := hw0
    rw [ha, hb]; norm_num
  have hhw2 : m.halfCellWidth (Fin.last 2) = 1 := by
    rw [IntervalMesh1D.halfCellWidth_last]; change m.cellWidth 1 / 2 = 1; rw [hw1]; norm_num
  have havg0 : halfCellAvg m c 0 = 1 := by rw [halfCellAvg_zero]; norm_num [c]
  have havg1 : halfCellAvg m c 1 = 5 / 3 := by
    rw [halfCellAvg_interior _ _ (by norm_num) (by norm_num)]
    have ha : m.cellWidth ⟨(1 : Fin 3).val, by norm_num⟩ = 2 := hw1
    have hb : m.cellWidth ⟨(1 : Fin 3).val - 1, by omega⟩ = 1 := hw0
    rw [ha, hb]; norm_num [c]
  have havg2 : halfCellAvg m c (Fin.last 2) = 2 := by
    rw [halfCellAvg_last]; change c 1 = 2; norm_num [c]
  have hint : (∫ x in m.halfCellLeft 1..m.halfCellRight 1, f x) = 5 / 2 := by
    rw [integral_piecewiseConst_halfCell m c f (fun k x hx ↦ ?_) 1, havg1, hhw1]
    · norm_num
    · fin_cases k
      · have : x < 1 := by simpa [m] using hx.2
        simp [f, c, this]
      · have : ¬ x < 1 := by linarith [show (1 : ℝ) < x by simpa [m] using hx.1]
        simp [f, c, this]
  refine ⟨rfl, hw0, hw1, by rw [hw0, hw1]; norm_num, hhw0, hhw1, hhw2, havg0, havg1, havg2, hint⟩

end NumericalAnalysis.FiniteVolume

end
