module

public import PaperLib.Optimization.BigM.IntervalIndicator

import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Disjunctive Big-$M$ Formulations for Two-Dimensional Axis-Aligned Rectangle Packing

Algebraic and geometric theory of non-overlapping two-dimensional axis-aligned half-open rectangle
packing in mixed-integer linear programming (MILP), modeling items of dimensions `(s i, l i)` placed
at lower-left coordinates `(u i, v i)` inside a bounded container `[0, T) × [0, L)` via four-way
disjunctive Big-$M$ linearizations over binary indicator matrices `σ, ψ : ι → ι → ℝ`, together with
sharpness counterexamples for weakened container bounds and specialization to discrete unit-height
parallel strips.

## Main declarations

- **Axis-aligned half-open rectangles and container inscription**: `PaperLib.Optimization.axisRect`,
  `PaperLib.Optimization.mem_axisRect_iff`, `PaperLib.Optimization.axisRect_nonempty_iff`,
  `PaperLib.Optimization.axisRect_eq_empty_of_nonpos_left`,
  `PaperLib.Optimization.axisRect_eq_empty_of_nonpos_right`,
  `PaperLib.Optimization.axisRect_eq_empty_iff`, `PaperLib.Optimization.disjoint_Ico_of_sep`,
  `PaperLib.Optimization.disjoint_Ico_iff`,
  `PaperLib.Optimization.disjoint_axisRect_iff_disjoint_Ico`,
  `PaperLib.Optimization.disjoint_axisRect_of_sep`, `PaperLib.Optimization.disjoint_axisRect_iff`,
  `PaperLib.Optimization.FitsInBox2D`, `PaperLib.Optimization.fitsInBox2D_iff`,
  `PaperLib.Optimization.FitsInBox2D.axisRect_subset`,
  `PaperLib.Optimization.fitsInBox2D_of_axisRect_subset`,
  `PaperLib.Optimization.fitsInBox2D_iff_axisRect_subset`.
- **Four-way disjunctive Big-$M$ rectangle packing system**:
  `PaperLib.Optimization.IsRectPackingBigM`, `PaperLib.Optimization.isRectPackingBigM_iff`,
  `PaperLib.Optimization.IsRectPackingBigM.time_le_of_sigma_eq_one`,
  `PaperLib.Optimization.IsRectPackingBigM.pos_le_of_psi_eq_one`,
  `PaperLib.Optimization.IsRectPackingBigM.sigma_eq_zero_of_lt`,
  `PaperLib.Optimization.IsRectPackingBigM.psi_eq_zero_of_lt`,
  `PaperLib.Optimization.IsRectPackingBigM.not_sigma_both_eq_one`,
  `PaperLib.Optimization.IsRectPackingBigM.not_psi_both_eq_one`,
  `PaperLib.Optimization.IsRectPackingBigM.active_branch_of_ne`,
  `PaperLib.Optimization.isRectPackingBigM_swap_iff`,
  `PaperLib.Optimization.isRectPackingBigM_add_const_iff`,
  `PaperLib.Optimization.IsRectPackingBigM.mono_box`,
  `PaperLib.Optimization.isRectPackingBigM_comp_equiv_iff`,
  `PaperLib.Optimization.not_exists_diagonal_rect_indicators`.
- **Unconditional geometric soundness and exact completeness**:
  `PaperLib.Optimization.IsRectPackingBigM.sep_of_ne`,
  `PaperLib.Optimization.IsRectPackingBigM.disjoint_axisRect`,
  `PaperLib.Optimization.IsRectPackingBigM.pairwise_disjoint_axisRect`,
  `PaperLib.Optimization.exists_isRectPackingBigM_of_sep`,
  `PaperLib.Optimization.exists_isRectPackingBigM_iff_sep`,
  `PaperLib.Optimization.exists_isRectPackingBigM_iff_disjoint`.
- **Boundary-overflow and unbounded-top sharpness**:
  `PaperLib.Optimization.exists_rectPackingBigM_mem_Icc_overflow`,
  `PaperLib.Optimization.exists_disjoint_mem_Icc_not_rectPackingBigM`.
- **Unit-height discrete strip specialization**:
  `PaperLib.Optimization.IsUnitStripPackingBigM`,
  `PaperLib.Optimization.isUnitStripPackingBigM_iff`,
  `PaperLib.Optimization.isUnitStripPackingBigM_iff_isRectPackingBigM`,
  `PaperLib.Optimization.isUnitStripPackingBigM_iff_shifted_isRectPackingBigM`,
  `PaperLib.Optimization.isUnitStripPackingBigM_comp_equiv_iff`,
  `PaperLib.Optimization.unitStrip_space_inactive_of_mem_Icc`,
  `PaperLib.Optimization.IsUnitStripPackingBigM.time_sep_of_eq_strip`,
  `PaperLib.Optimization.IsUnitStripPackingBigM.disjoint_Ico_of_eq_strip`,
  `PaperLib.Optimization.exists_isUnitStripPackingBigM_iff_same_strip_sep`.

## References

- E. Balas, *Disjunctive Programming*, Springer, 2018. DOI: `10.1007/978-3-030-00148-3`.
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in
  Mathematics, vol. 271, Springer, 2014. DOI: `10.1007/978-3-319-11008-0`.
- F. Glover, *Improved Linear Integer Programming Formulations of Nonlinear Integer Problems*,
  Management Science 22(4) (1975), 455–460. DOI: `10.1287/mnsc.22.4.455`.
- G. P. McCormick, *Computability of global solutions to factorable nonconvex programs:
  Part I — Convex underestimating problems*, Mathematical Programming 10 (1976), 147–175.
  DOI: `10.1007/bf01580665`.
* Alexander Brown, Greg Droge, Jacob Gunther, *A Position Allocation Approach to the Scheduling
  of Battery-Electric Bus Charging*, arXiv:2405.11365 (2024) (source licensed under CC BY 4.0).
-/

public section

open Optimization

namespace PaperLib.Optimization

/-! ### 1. Axis-aligned half-open rectangles and container inscription -/

section AxisRect

/-- Two-dimensional axis-aligned half-open rectangle `[u, u + s) × [v, v + l)` with lower-left
corner `(u, v)` and side lengths `(s, l)`. -/
def axisRect (u v s l : ℝ) : Set (ℝ × ℝ) :=
  Set.Ico u (u + s) ×ˢ Set.Ico v (v + l)

lemma axisRect_def (u v s l : ℝ) :
    axisRect u v s l = Set.Ico u (u + s) ×ˢ Set.Ico v (v + l) := by rfl

@[grind =]
lemma mem_axisRect_iff {p : ℝ × ℝ} {u v s l : ℝ} :
    p ∈ axisRect u v s l ↔ u ≤ p.1 ∧ p.1 < u + s ∧ v ≤ p.2 ∧ p.2 < v + l := by
  rw [axisRect_def, Set.mem_prod, Set.mem_Ico, Set.mem_Ico]
  tauto

/-- If the horizontal width `s` is nonpositive, `axisRect u v s l` is empty. -/
theorem axisRect_eq_empty_of_nonpos_left {u v s l : ℝ} (hs : s ≤ 0) :
    axisRect u v s l = ∅ := by
  rw [axisRect_def, Set.Ico_eq_empty (by linarith), Set.empty_prod]

/-- If the vertical height `l` is nonpositive, `axisRect u v s l` is empty. -/
theorem axisRect_eq_empty_of_nonpos_right {u v s l : ℝ} (hl : l ≤ 0) :
    axisRect u v s l = ∅ := by
  rw [axisRect_def, Set.Ico_eq_empty (a := v) (b := v + l) (by linarith), Set.prod_empty]

/-- An axis-aligned half-open rectangle `axisRect u v s l` is nonempty if and only if both side
lengths `s` and `l` are strictly positive. -/
theorem axisRect_nonempty_iff {u v s l : ℝ} :
    (axisRect u v s l).Nonempty ↔ 0 < s ∧ 0 < l := by
  rw [axisRect_def, Set.prod_nonempty_iff, Set.nonempty_Ico, Set.nonempty_Ico]
  exact ⟨fun ⟨hs, hl⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hs, hl⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- An axis-aligned half-open rectangle `axisRect u v s l` is empty if and only if `s ≤ 0` or
`l ≤ 0`. -/
theorem axisRect_eq_empty_iff {u v s l : ℝ} :
    axisRect u v s l = ∅ ↔ s ≤ 0 ∨ l ≤ 0 := by
  rw [← Set.not_nonempty_iff_eq_empty, axisRect_nonempty_iff, not_and_or, not_lt, not_lt]

/-- Unconditional 1D separation soundness: if `u₁ + s₁ ≤ u₂` or `u₂ + s₂ ≤ u₁`, the half-open
intervals `[u₁, u₁ + s₁)` and `[u₂, u₂ + s₂)` are disjoint regardless of the signs of `s₁, s₂`. -/
theorem disjoint_Ico_of_sep {u₁ s₁ u₂ s₂ : ℝ} (h : u₁ + s₁ ≤ u₂ ∨ u₂ + s₂ ≤ u₁) :
    Disjoint (Set.Ico u₁ (u₁ + s₁)) (Set.Ico u₂ (u₂ + s₂)) := by
  rw [Set.disjoint_left]
  intro t ht₁ ht₂
  rcases h with hle | hle <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]

/-- Exact 1D disjointness characterization: for strictly positive lengths `0 < s₁` and `0 < s₂`,
`[u₁, u₁ + s₁)` and `[u₂, u₂ + s₂)` are disjoint if and only if `u₁ + s₁ ≤ u₂ ∨ u₂ + s₂ ≤ u₁`. -/
theorem disjoint_Ico_iff {u₁ s₁ u₂ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    Disjoint (Set.Ico u₁ (u₁ + s₁)) (Set.Ico u₂ (u₂ + s₂)) ↔
      u₁ + s₁ ≤ u₂ ∨ u₂ + s₂ ≤ u₁ := by
  refine ⟨fun hdisj ↦ ?_, disjoint_Ico_of_sep⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h12, h21⟩
  have hm1 : max u₁ u₂ ∈ Set.Ico u₁ (u₁ + s₁) :=
    ⟨le_max_left u₁ u₂, max_lt (by linarith) h12⟩
  have hm2 : max u₁ u₂ ∈ Set.Ico u₂ (u₂ + s₂) :=
    ⟨le_max_right u₁ u₂, max_lt h21 (by linarith)⟩
  exact Set.disjoint_left.mp hdisj hm1 hm2

/-- Two axis-aligned half-open rectangles are disjoint if and only if either their horizontal
projections or their vertical projections are disjoint (for arbitrary real side parameters). -/
theorem disjoint_axisRect_iff_disjoint_Ico {u₁ v₁ s₁ l₁ u₂ v₂ s₂ l₂ : ℝ} :
    Disjoint (axisRect u₁ v₁ s₁ l₁) (axisRect u₂ v₂ s₂ l₂) ↔
      Disjoint (Set.Ico u₁ (u₁ + s₁)) (Set.Ico u₂ (u₂ + s₂)) ∨
        Disjoint (Set.Ico v₁ (v₁ + l₁)) (Set.Ico v₂ (v₂ + l₂)) := by
  constructor
  · intro hdisj
    by_contra hnot
    push Not at hnot
    obtain ⟨x, hx₁, hx₂⟩ := Set.not_disjoint_iff.mp hnot.1
    obtain ⟨y, hy₁, hy₂⟩ := Set.not_disjoint_iff.mp hnot.2
    have hmem₁ : (x, y) ∈ axisRect u₁ v₁ s₁ l₁ := by
      rw [axisRect_def]; exact ⟨hx₁, hy₁⟩
    have hmem₂ : (x, y) ∈ axisRect u₂ v₂ s₂ l₂ := by
      rw [axisRect_def]; exact ⟨hx₂, hy₂⟩
    exact Set.disjoint_left.mp hdisj hmem₁ hmem₂
  · rintro (hu | hv)
    · rw [Set.disjoint_left]
      intro p hp₁ hp₂
      rw [axisRect_def] at hp₁ hp₂
      exact Set.disjoint_left.mp hu hp₁.1 hp₂.1
    · rw [Set.disjoint_left]
      intro p hp₁ hp₂
      rw [axisRect_def] at hp₁ hp₂
      exact Set.disjoint_left.mp hv hp₁.2 hp₂.2

/-- Unconditional 2D separation soundness: if two axis-aligned rectangles are separated along
either coordinate axis, they are disjoint regardless of the signs of `s₁, l₁, s₂, l₂`. -/
theorem disjoint_axisRect_of_sep {u₁ v₁ s₁ l₁ u₂ v₂ s₂ l₂ : ℝ}
    (h : u₁ + s₁ ≤ u₂ ∨ u₂ + s₂ ≤ u₁ ∨ v₁ + l₁ ≤ v₂ ∨ v₂ + l₂ ≤ v₁) :
    Disjoint (axisRect u₁ v₁ s₁ l₁) (axisRect u₂ v₂ s₂ l₂) := by
  rw [disjoint_axisRect_iff_disjoint_Ico]
  rcases h with h1 | h2 | h3 | h4
  · exact Or.inl (disjoint_Ico_of_sep (Or.inl h1))
  · exact Or.inl (disjoint_Ico_of_sep (Or.inr h2))
  · exact Or.inr (disjoint_Ico_of_sep (Or.inl h3))
  · exact Or.inr (disjoint_Ico_of_sep (Or.inr h4))

/-- Exact 2D disjointness characterization: for strictly positive dimensions `0 < s₁`, `0 < l₁`,
`0 < s₂`, `0 < l₂`, `axisRect u₁ v₁ s₁ l₁` and `axisRect u₂ v₂ s₂ l₂` are disjoint if and only if
at least one of the four coordinate separation inequalities holds. -/
theorem disjoint_axisRect_iff {u₁ v₁ s₁ l₁ u₂ v₂ s₂ l₂ : ℝ}
    (hs₁ : 0 < s₁) (hl₁ : 0 < l₁) (hs₂ : 0 < s₂) (hl₂ : 0 < l₂) :
    Disjoint (axisRect u₁ v₁ s₁ l₁) (axisRect u₂ v₂ s₂ l₂) ↔
      u₁ + s₁ ≤ u₂ ∨ u₂ + s₂ ≤ u₁ ∨ v₁ + l₁ ≤ v₂ ∨ v₂ + l₂ ≤ v₁ := by
  rw [disjoint_axisRect_iff_disjoint_Ico, disjoint_Ico_iff hs₁ hs₂, disjoint_Ico_iff hl₁ hl₂,
    or_assoc]

/-- Linear container-inscription constraints placing an item of dimensions `(s, l)` at `(u, v)`
inside `[0, T) × [0, L)`: `0 ≤ u`, `u + s ≤ T`, `0 ≤ v`, and `v + l ≤ L`. -/
def FitsInBox2D (T L u v s l : ℝ) : Prop :=
  0 ≤ u ∧ u + s ≤ T ∧ 0 ≤ v ∧ v + l ≤ L

lemma fitsInBox2D_def (T L u v s l : ℝ) :
    FitsInBox2D T L u v s l = (0 ≤ u ∧ u + s ≤ T ∧ 0 ≤ v ∧ v + l ≤ L) := by rfl

@[grind =]
lemma fitsInBox2D_iff (T L u v s l : ℝ) :
    FitsInBox2D T L u v s l ↔ 0 ≤ u ∧ u + s ≤ T ∧ 0 ≤ v ∧ v + l ≤ L := by rfl

/-- Enlarging the ambient container dimensions `(T, L)` preserves `FitsInBox2D`. -/
theorem FitsInBox2D.mono_box {T L T' L' u v s l : ℝ} (h : FitsInBox2D T L u v s l)
    (hT : T ≤ T') (hL : L ≤ L') : FitsInBox2D T' L' u v s l :=
  ⟨h.1, h.2.1.trans hT, h.2.2.1, h.2.2.2.trans hL⟩

/-- If `FitsInBox2D T L u v s l` holds with `0 ≤ s` and `0 ≤ l`, the container dimensions `T` and
`L` are nonnegative. -/
theorem FitsInBox2D.box_nonneg {T L u v s l : ℝ} (h : FitsInBox2D T L u v s l)
    (hs : 0 ≤ s) (hl : 0 ≤ l) : 0 ≤ T ∧ 0 ≤ L :=
  ⟨by linarith [h.1, h.2.1], by linarith [h.2.2.1, h.2.2.2]⟩

/-- Container inscription soundness: `FitsInBox2D T L u v s l` implies
`axisRect u v s l ⊆ axisRect 0 0 T L` for arbitrary real parameters. -/
theorem FitsInBox2D.axisRect_subset {T L u v s l : ℝ} (h : FitsInBox2D T L u v s l) :
    axisRect u v s l ⊆ axisRect 0 0 T L := by
  intro p hp
  rw [mem_axisRect_iff] at hp ⊢
  rcases h with ⟨hu0, huT, hv0, hvL⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Converse container inscription: when `0 < s` and `0 < l` (so `axisRect u v s l` is nonempty),
`axisRect u v s l ⊆ axisRect 0 0 T L` implies `FitsInBox2D T L u v s l`. -/
theorem fitsInBox2D_of_axisRect_subset {T L u v s l : ℝ} (hs : 0 < s) (hl : 0 < l)
    (hsub : axisRect u v s l ⊆ axisRect 0 0 T L) : FitsInBox2D T L u v s l := by
  have hcorner : (u, v) ∈ axisRect 0 0 T L :=
    hsub (mem_axisRect_iff.mpr ⟨le_rfl, by linarith, le_rfl, by linarith⟩)
  rw [mem_axisRect_iff] at hcorner
  rcases hcorner with ⟨hu0, huT, hv0, hvL⟩
  have hu_le : u + s ≤ T := by
    by_contra hnot
    have hmem : (T, v) ∈ axisRect 0 0 T L :=
      hsub (mem_axisRect_iff.mpr ⟨by linarith, by linarith, le_rfl, by linarith⟩)
    rw [mem_axisRect_iff] at hmem
    linarith [hmem.2.1]
  have hv_le : v + l ≤ L := by
    by_contra hnot
    have hmem : (u, L) ∈ axisRect 0 0 T L :=
      hsub (mem_axisRect_iff.mpr ⟨le_rfl, by linarith, by linarith, by linarith⟩)
    rw [mem_axisRect_iff] at hmem
    linarith [hmem.2.2.2]
  exact ⟨hu0, hu_le, hv0, hv_le⟩

/-- Exact equivalence between linear container bounds `FitsInBox2D T L u v s l` and geometric
set inclusion `axisRect u v s l ⊆ axisRect 0 0 T L` for nonempty rectangles (`0 < s`, `0 < l`). -/
theorem fitsInBox2D_iff_axisRect_subset {T L u v s l : ℝ} (hs : 0 < s) (hl : 0 < l) :
    FitsInBox2D T L u v s l ↔ axisRect u v s l ⊆ axisRect 0 0 T L :=
  ⟨FitsInBox2D.axisRect_subset, fitsInBox2D_of_axisRect_subset hs hl⟩

end AxisRect

/-! ### 2. Four-way disjunctive Big-$M$ rectangle packing system -/

section DisjunctiveBigM

/-- Four-way disjunctive Big-$M$ MILP system for two-dimensional axis-aligned rectangle packing of
items indexed by `ι` with dimensions `(s i, l i)`, lower-left coordinates `(u i, v i)`, container
Big-$M$ constants `(T, L)`, and binary precedence indicators `σ, ψ : ι → ι → ℝ`. -/
def IsRectPackingBigM {ι : Type*} (T L : ℝ) (s l u v : ι → ℝ) (σ ψ : ι → ι → ℝ) : Prop :=
  (∀ i j, IsBinary (σ i j) ∧ IsBinary (ψ i j)) ∧
    ∀ i j, i ≠ j →
      0 ≤ u j - u i - s i - (σ i j - 1) * T ∧
      0 ≤ v j - v i - l i - (ψ i j - 1) * L ∧
      1 ≤ σ i j + σ j i + ψ i j + ψ j i ∧
      σ i j + σ j i ≤ 1 ∧
      ψ i j + ψ j i ≤ 1

lemma isRectPackingBigM_def {ι : Type*} (T L : ℝ) (s l u v : ι → ℝ) (σ ψ : ι → ι → ℝ) :
    IsRectPackingBigM T L s l u v σ ψ =
      ((∀ i j, IsBinary (σ i j) ∧ IsBinary (ψ i j)) ∧
        ∀ i j, i ≠ j →
          0 ≤ u j - u i - s i - (σ i j - 1) * T ∧
          0 ≤ v j - v i - l i - (ψ i j - 1) * L ∧
          1 ≤ σ i j + σ j i + ψ i j + ψ j i ∧
          σ i j + σ j i ≤ 1 ∧
          ψ i j + ψ j i ≤ 1) := by rfl

@[grind =]
lemma isRectPackingBigM_iff {ι : Type*} (T L : ℝ) (s l u v : ι → ℝ) (σ ψ : ι → ι → ℝ) :
    IsRectPackingBigM T L s l u v σ ψ ↔
      (∀ i j, IsBinary (σ i j) ∧ IsBinary (ψ i j)) ∧
        ∀ i j, i ≠ j →
          0 ≤ u j - u i - s i - (σ i j - 1) * T ∧
          0 ≤ v j - v i - l i - (ψ i j - 1) * L ∧
          1 ≤ σ i j + σ j i + ψ i j + ψ j i ∧
          σ i j + σ j i ≤ 1 ∧
          ψ i j + ψ j i ≤ 1 := by rfl

lemma IsRectPackingBigM.isBinary_sigma {ι : Type*} {T L : ℝ} {s l u v : ι → ℝ}
    {σ ψ : ι → ι → ℝ} (h : IsRectPackingBigM T L s l u v σ ψ) (i j : ι) :
    IsBinary (σ i j) :=
  (h.1 i j).1

lemma IsRectPackingBigM.isBinary_psi {ι : Type*} {T L : ℝ} {s l u v : ι → ℝ}
    {σ ψ : ι → ι → ℝ} (h : IsRectPackingBigM T L s l u v σ ψ) (i j : ι) :
    IsBinary (ψ i j) :=
  (h.1 i j).2

/-- Active horizontal precedence: if `i ≠ j` and `σ i j = 1`, item `i` finishes at or before item
`j` starts horizontally (`u i + s i ≤ u j`), regardless of `T`. -/
theorem IsRectPackingBigM.time_le_of_sigma_eq_one {ι : Type*} {T L : ℝ} {s l u v : ι → ℝ}
    {σ ψ : ι → ι → ℝ} (h : IsRectPackingBigM T L s l u v σ ψ) {i j : ι} (hij : i ≠ j)
    (hσ : σ i j = 1) : u i + s i ≤ u j := by
  have h1 := (h.2 i j hij).1
  rw [hσ] at h1
  linarith

/-- Active vertical precedence: if `i ≠ j` and `ψ i j = 1`, item `i` lies at or below item `j`
vertically (`v i + l i ≤ v j`), regardless of `L`. -/
theorem IsRectPackingBigM.pos_le_of_psi_eq_one {ι : Type*} {T L : ℝ} {s l u v : ι → ℝ}
    {σ ψ : ι → ι → ℝ} (h : IsRectPackingBigM T L s l u v σ ψ) {i j : ι} (hij : i ≠ j)
    (hψ : ψ i j = 1) : v i + l i ≤ v j := by
  have h1 := (h.2 i j hij).2.1
  rw [hψ] at h1
  linarith

/-- Contrapositive horizontal forcing: if `i ≠ j` and `u j < u i + s i`, then `σ i j = 0`. -/
theorem IsRectPackingBigM.sigma_eq_zero_of_lt {ι : Type*} {T L : ℝ} {s l u v : ι → ℝ}
    {σ ψ : ι → ι → ℝ} (h : IsRectPackingBigM T L s l u v σ ψ) {i j : ι} (hij : i ≠ j)
    (hlt : u j < u i + s i) : σ i j = 0 :=
  (h.isBinary_sigma i j).eq_zero_of_ne_one fun hσ ↦
    not_le_of_gt hlt (h.time_le_of_sigma_eq_one hij hσ)

/-- Contrapositive vertical forcing: if `i ≠ j` and `v j < v i + l i`, then `ψ i j = 0`. -/
theorem IsRectPackingBigM.psi_eq_zero_of_lt {ι : Type*} {T L : ℝ} {s l u v : ι → ℝ}
    {σ ψ : ι → ι → ℝ} (h : IsRectPackingBigM T L s l u v σ ψ) {i j : ι} (hij : i ≠ j)
    (hlt : v j < v i + l i) : ψ i j = 0 :=
  (h.isBinary_psi i j).eq_zero_of_ne_one fun hψ ↦
    not_le_of_gt hlt (h.pos_le_of_psi_eq_one hij hψ)

/-- Horizontal antisymmetry: for `i ≠ j`, `σ i j` and `σ j i` cannot both equal `1`. -/
theorem IsRectPackingBigM.not_sigma_both_eq_one {ι : Type*} {T L : ℝ} {s l u v : ι → ℝ}
    {σ ψ : ι → ι → ℝ} (h : IsRectPackingBigM T L s l u v σ ψ) {i j : ι} (hij : i ≠ j) :
    ¬ (σ i j = 1 ∧ σ j i = 1) := by
  rintro ⟨h1, h2⟩
  have hle := (h.2 i j hij).2.2.2.1
  linarith

/-- Vertical antisymmetry: for `i ≠ j`, `ψ i j` and `ψ j i` cannot both equal `1`. -/
theorem IsRectPackingBigM.not_psi_both_eq_one {ι : Type*} {T L : ℝ} {s l u v : ι → ℝ}
    {σ ψ : ι → ι → ℝ} (h : IsRectPackingBigM T L s l u v σ ψ) {i j : ι} (hij : i ≠ j) :
    ¬ (ψ i j = 1 ∧ ψ j i = 1) := by
  rintro ⟨h1, h2⟩
  have hle := (h.2 i j hij).2.2.2.2
  linarith

/-- Disjunctive branch activation: for every distinct pair `i ≠ j`, at least one of the four binary
precedence indicators `σ i j`, `σ j i`, `ψ i j`, `ψ j i` equals `1`. -/
theorem IsRectPackingBigM.active_branch_of_ne {ι : Type*} {T L : ℝ} {s l u v : ι → ℝ}
    {σ ψ : ι → ι → ℝ} (h : IsRectPackingBigM T L s l u v σ ψ) {i j : ι} (hij : i ≠ j) :
    σ i j = 1 ∨ σ j i = 1 ∨ ψ i j = 1 ∨ ψ j i = 1 := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hn1, hn2, hn3, hn4⟩
  have hz1 : σ i j = 0 := (h.isBinary_sigma i j).eq_zero_of_ne_one hn1
  have hz2 : σ j i = 0 := (h.isBinary_sigma j i).eq_zero_of_ne_one hn2
  have hz3 : ψ i j = 0 := (h.isBinary_psi i j).eq_zero_of_ne_one hn3
  have hz4 : ψ j i = 0 := (h.isBinary_psi j i).eq_zero_of_ne_one hn4
  have hsum := (h.2 i j hij).2.2.1
  linarith

/-- Coordinate-swap duality: exchanging horizontal data `(T, s, u, σ)` with vertical data
`(L, l, v, ψ)` preserves `IsRectPackingBigM`. -/
theorem isRectPackingBigM_swap_iff {ι : Type*} (T L : ℝ) (s l u v : ι → ℝ) (σ ψ : ι → ι → ℝ) :
    IsRectPackingBigM T L s l u v σ ψ ↔ IsRectPackingBigM L T l s v u ψ σ := by
  simp only [isRectPackingBigM_iff]
  refine and_congr (forall_congr' fun i ↦ forall_congr' fun j ↦ and_comm) ?_
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;>
    exact ⟨h2, h1, by linarith, h5, h4⟩

/-- Translation invariance: shifting all coordinates `(u i, v i)` by any uniform vector `(c₁, c₂)`
leaves `IsRectPackingBigM` unchanged. -/
theorem isRectPackingBigM_add_const_iff {ι : Type*} (T L c₁ c₂ : ℝ) (s l u v : ι → ℝ)
    (σ ψ : ι → ι → ℝ) :
    IsRectPackingBigM T L s l (fun i ↦ u i + c₁) (fun i ↦ v i + c₂) σ ψ ↔
      IsRectPackingBigM T L s l u v σ ψ := by
  simp only [isRectPackingBigM_iff]
  refine and_congr_right' (forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_)
  constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;>
    exact ⟨by linarith, by linarith, h3, h4, h5⟩

/-- Increasing the Big-$M$ constants `(T, L)` preserves `IsRectPackingBigM`. -/
theorem IsRectPackingBigM.mono_box {ι : Type*} {T L T' L' : ℝ} {s l u v : ι → ℝ}
    {σ ψ : ι → ι → ℝ} (h : IsRectPackingBigM T L s l u v σ ψ) (hT : T ≤ T') (hL : L ≤ L') :
    IsRectPackingBigM T' L' s l u v σ ψ := by
  refine ⟨h.1, fun i j hij ↦ ?_⟩
  rcases h.2 i j hij with ⟨hu, hv, hsum, hσ, hψ⟩
  have hσ1 : 0 ≤ 1 - σ i j := sub_nonneg.mpr (h.isBinary_sigma i j).le_one
  have hψ1 : 0 ≤ 1 - ψ i j := sub_nonneg.mpr (h.isBinary_psi i j).le_one
  have hTmul : (1 - σ i j) * T ≤ (1 - σ i j) * T' := mul_le_mul_of_nonneg_left hT hσ1
  have hLmul : (1 - ψ i j) * L ≤ (1 - ψ i j) * L' := mul_le_mul_of_nonneg_left hL hψ1
  exact ⟨by linarith, by linarith, hsum, hσ, hψ⟩

/-- Reindexing invariance of `IsRectPackingBigM` along an equivalence `e : κ ≃ ι`. -/
theorem isRectPackingBigM_comp_equiv_iff {ι κ : Type*} (e : κ ≃ ι) (T L : ℝ) (s l u v : ι → ℝ)
    (σ ψ : ι → ι → ℝ) :
    IsRectPackingBigM T L (s ∘ e) (l ∘ e) (u ∘ e) (v ∘ e)
      (fun i j ↦ σ (e i) (e j)) (fun i j ↦ ψ (e i) (e j)) ↔
      IsRectPackingBigM T L s l u v σ ψ := by
  simp only [isRectPackingBigM_iff, Function.comp_apply]
  constructor
  · rintro ⟨hbin, hsep⟩
    refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hbin (e.symm i) (e.symm j)
    · simpa only [Equiv.apply_symm_apply] using hsep (e.symm i) (e.symm j) (e.symm.injective.ne hij)
  · rintro ⟨hbin, hsep⟩
    exact ⟨fun i j ↦ hbin (e i) (e j), fun i j hij ↦ hsep (e i) (e j) (e.injective.ne hij)⟩

/-- Diagonal irreflexivity: no binary pair `(σ_ii, ψ_ii) ∈ {0, 1}²` can satisfy the unguarded
`j = i` disjunction and antisymmetry constraints `1 ≤ σ_ii + σ_ii + ψ_ii + ψ_ii`,
`σ_ii + σ_ii ≤ 1`, and `ψ_ii + ψ_ii ≤ 1`, explaining why `i ≠ j` is essential in
`IsRectPackingBigM`. -/
theorem not_exists_diagonal_rect_indicators :
    ¬ ∃ σ_ii ψ_ii : ℝ, IsBinary σ_ii ∧ IsBinary ψ_ii ∧
      1 ≤ σ_ii + σ_ii + ψ_ii + ψ_ii ∧ σ_ii + σ_ii ≤ 1 ∧ ψ_ii + ψ_ii ≤ 1 := by
  rintro ⟨σ_ii, ψ_ii, hσ, hψ, hsum, hσ2, hψ2⟩
  rcases isBinary_iff σ_ii |>.mp hσ with rfl | rfl <;>
    rcases isBinary_iff ψ_ii |>.mp hψ with rfl | rfl <;> linarith

end DisjunctiveBigM

/-! ### 3. Unconditional geometric soundness and exact completeness -/

section SoundnessAndCompleteness

/-- Unconditional coordinate-separation soundness: if `IsRectPackingBigM T L s l u v σ ψ` holds,
every distinct pair `i ≠ j` satisfies at least one of the four separation inequalities, with zero
positivity or box-bound assumptions on `T, L, s, l, u, v`. -/
theorem IsRectPackingBigM.sep_of_ne {ι : Type*} {T L : ℝ} {s l u v : ι → ℝ} {σ ψ : ι → ι → ℝ}
    (h : IsRectPackingBigM T L s l u v σ ψ) {i j : ι} (hij : i ≠ j) :
    u i + s i ≤ u j ∨ u j + s j ≤ u i ∨ v i + l i ≤ v j ∨ v j + l j ≤ v i := by
  rcases h.active_branch_of_ne hij with h1 | h2 | h3 | h4
  · exact Or.inl (h.time_le_of_sigma_eq_one hij h1)
  · exact Or.inr (Or.inl (h.time_le_of_sigma_eq_one hij.symm h2))
  · exact Or.inr (Or.inr (Or.inl (h.pos_le_of_psi_eq_one hij h3)))
  · exact Or.inr (Or.inr (Or.inr (h.pos_le_of_psi_eq_one hij.symm h4)))

/-- Unconditional geometric soundness: if `IsRectPackingBigM T L s l u v σ ψ` holds, distinct
half-open rectangles `axisRect (u i) (v i) (s i) (l i)` and `axisRect (u j) (v j) (s j) (l j)` are
disjoint for all `i ≠ j`, with zero extra assumptions on `T, L, s, l, u, v`. -/
theorem IsRectPackingBigM.disjoint_axisRect {ι : Type*} {T L : ℝ} {s l u v : ι → ℝ}
    {σ ψ : ι → ι → ℝ} (h : IsRectPackingBigM T L s l u v σ ψ) {i j : ι} (hij : i ≠ j) :
    Disjoint (axisRect (u i) (v i) (s i) (l i)) (axisRect (u j) (v j) (s j) (l j)) :=
  disjoint_axisRect_of_sep (h.sep_of_ne hij)

/-- Pairwise disjointness form of `IsRectPackingBigM.disjoint_axisRect`. -/
theorem IsRectPackingBigM.pairwise_disjoint_axisRect {ι : Type*} {T L : ℝ} {s l u v : ι → ℝ}
    {σ ψ : ι → ι → ℝ} (h : IsRectPackingBigM T L s l u v σ ψ) :
    Pairwise fun i j ↦
      Disjoint (axisRect (u i) (v i) (s i) (l i)) (axisRect (u j) (v j) (s j) (l j)) :=
  fun _ _ hij ↦ h.disjoint_axisRect hij

/-- One-dimensional asymmetric tie-breaking precedence construction used along both coordinate axes
in `exists_isRectPackingBigM_of_sep`: when `s i = 0 ∧ s j = 0 ∧ u i = u j`, ties are broken via
`WellOrderingRel i j` so antisymmetry `σ i j + σ j i ≤ 1` holds even for zero-length items. -/
private lemma exists_dir_precedence_indicator {ι : Type*} (M : ℝ) (s u : ι → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hu0 : ∀ i, 0 ≤ u i) (huM : ∀ i, u i + s i ≤ M) :
    ∃ σ : ι → ι → ℝ,
      (∀ i j, IsBinary (σ i j)) ∧
      (∀ i j, i ≠ j → 0 ≤ u j - u i - s i - (σ i j - 1) * M) ∧
      (∀ i j, i ≠ j → σ i j + σ j i ≤ 1) ∧
      (∀ i j, i ≠ j → (u i + s i ≤ u j ∨ u j + s j ≤ u i) → 1 ≤ σ i j + σ j i) := by
  classical
  let P : ι → ι → Prop := fun i j ↦
    i ≠ j ∧ u i + s i ≤ u j ∧ ((s i = 0 ∧ s j = 0 ∧ u i = u j) → WellOrderingRel i j)
  refine ⟨fun i j ↦ if P i j then 1 else 0, fun i j ↦ isBinary_ite (P i j), ?_, ?_, ?_⟩
  · intro i j _
    dsimp only
    split_ifs with hP
    · linarith [hP.2.1]
    · linarith [hu0 j, huM i]
  · intro i j _
    dsimp only
    split_ifs with hPij hPji hPji
    · exfalso
      have hs0i : s i = 0 := by linarith [hPij.2.1, hPji.2.1, hs i, hs j]
      have hs0j : s j = 0 := by linarith [hPij.2.1, hPji.2.1, hs i, hs j]
      have hueq : u i = u j := by linarith [hPij.2.1, hPji.2.1, hs0i, hs0j]
      exact asymm (hPij.2.2 ⟨hs0i, hs0j, hueq⟩) (hPji.2.2 ⟨hs0j, hs0i, hueq.symm⟩)
    · norm_num
    · norm_num
    · norm_num
  · intro i j hij hsep
    dsimp only
    have hactive : P i j ∨ P j i := by
      rcases hsep with hle | hle
      · by_cases htie : s i = 0 ∧ s j = 0 ∧ u i = u j
        · rcases trichotomous_of WellOrderingRel i j with hlt | rfl | hgt
          · exact Or.inl ⟨hij, hle, fun _ ↦ hlt⟩
          · exact absurd rfl hij
          · exact Or.inr ⟨hij.symm, by linarith [htie.2.1, htie.2.2], fun _ ↦ hgt⟩
        · exact Or.inl ⟨hij, hle, fun h ↦ absurd h htie⟩
      · by_cases htie : s j = 0 ∧ s i = 0 ∧ u j = u i
        · rcases trichotomous_of WellOrderingRel i j with hlt | rfl | hgt
          · exact Or.inl ⟨hij, by linarith [htie.1, htie.2.2], fun _ ↦ hlt⟩
          · exact absurd rfl hij
          · exact Or.inr ⟨hij.symm, hle, fun _ ↦ hgt⟩
        · exact Or.inr ⟨hij.symm, hle, fun h ↦ absurd h htie⟩
    rcases hactive with hPij | hPji
    · have h0 : 0 ≤ (if P j i then (1 : ℝ) else 0) := (isBinary_ite (P j i)).nonneg
      simp only [hPij, ↓reduceIte]
      linarith
    · have h0 : 0 ≤ (if P i j then (1 : ℝ) else 0) := (isBinary_ite (P i j)).nonneg
      simp only [hPji, ↓reduceIte]
      linarith

/-- General Big-$M$ completeness for nonnegative dimensions: if every item `i` has `0 ≤ s i`,
`0 ≤ l i`, and `FitsInBox2D T L (u i) (v i) (s i) (l i)`, then pairwise coordinate separation
implies the existence of binary indicator matrices `σ, ψ` satisfying `IsRectPackingBigM`. -/
theorem exists_isRectPackingBigM_of_sep {ι : Type*} {T L : ℝ} {s l u v : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hl : ∀ i, 0 ≤ l i)
    (hfit : ∀ i, FitsInBox2D T L (u i) (v i) (s i) (l i))
    (hsep : ∀ i j, i ≠ j →
      u i + s i ≤ u j ∨ u j + s j ≤ u i ∨ v i + l i ≤ v j ∨ v j + l j ≤ v i) :
    ∃ σ ψ : ι → ι → ℝ, IsRectPackingBigM T L s l u v σ ψ := by
  obtain ⟨σ, hσ_bin, hσ_bigM, hσ_anti, hσ_act⟩ :=
    exists_dir_precedence_indicator T s u hs (fun i ↦ (hfit i).1) (fun i ↦ (hfit i).2.1)
  obtain ⟨ψ, hψ_bin, hψ_bigM, hψ_anti, hψ_act⟩ :=
    exists_dir_precedence_indicator L l v hl (fun i ↦ (hfit i).2.2.1) (fun i ↦ (hfit i).2.2.2)
  refine ⟨σ, ψ, fun i j ↦ ⟨hσ_bin i j, hψ_bin i j⟩, fun i j hij ↦ ?_⟩
  refine ⟨hσ_bigM i j hij, hψ_bigM i j hij, ?_, hσ_anti i j hij, hψ_anti i j hij⟩
  have hσ_nn : 0 ≤ σ i j + σ j i := add_nonneg (hσ_bin i j).nonneg (hσ_bin j i).nonneg
  have hψ_nn : 0 ≤ ψ i j + ψ j i := add_nonneg (hψ_bin i j).nonneg (hψ_bin j i).nonneg
  rcases hsep i j hij with h1 | h2 | h3 | h4
  · have hact := hσ_act i j hij (Or.inl h1)
    linarith
  · have hact := hσ_act i j hij (Or.inr h2)
    linarith
  · have hact := hψ_act i j hij (Or.inl h3)
    linarith
  · have hact := hψ_act i j hij (Or.inr h4)
    linarith

/-- Exact algebraic equivalence between `∃ σ ψ, IsRectPackingBigM T L s l u v σ ψ` and pairwise
coordinate separation for arbitrary nonnegative dimensions inscribed in `[0, T) × [0, L)`. -/
theorem exists_isRectPackingBigM_iff_sep {ι : Type*} {T L : ℝ} {s l u v : ι → ℝ}
    (hbox : ∀ i, 0 ≤ s i ∧ 0 ≤ l i ∧ FitsInBox2D T L (u i) (v i) (s i) (l i)) :
    (∃ σ ψ : ι → ι → ℝ, IsRectPackingBigM T L s l u v σ ψ) ↔
      ∀ i j, i ≠ j →
        u i + s i ≤ u j ∨ u j + s j ≤ u i ∨ v i + l i ≤ v j ∨ v j + l j ≤ v i :=
  ⟨fun ⟨_, _, h⟩ _ _ hij ↦ h.sep_of_ne hij,
    exists_isRectPackingBigM_of_sep (fun i ↦ (hbox i).1) (fun i ↦ (hbox i).2.1)
      (fun i ↦ (hbox i).2.2)⟩

/-- Exact geometric equivalence between `∃ σ ψ, IsRectPackingBigM T L s l u v σ ψ` and pairwise
set-theoretic disjointness of `axisRect (u i) (v i) (s i) (l i)` for strictly positive dimensions
inscribed in `[0, T) × [0, L)`. -/
theorem exists_isRectPackingBigM_iff_disjoint {ι : Type*} {T L : ℝ} {s l u v : ι → ℝ}
    (hbox : ∀ i, 0 < s i ∧ 0 < l i ∧ FitsInBox2D T L (u i) (v i) (s i) (l i)) :
    (∃ σ ψ : ι → ι → ℝ, IsRectPackingBigM T L s l u v σ ψ) ↔
      ∀ i j, i ≠ j →
        Disjoint (axisRect (u i) (v i) (s i) (l i)) (axisRect (u j) (v j) (s j) (l j)) := by
  rw [exists_isRectPackingBigM_iff_sep
    (fun i ↦ ⟨(hbox i).1.le, (hbox i).2.1.le, (hbox i).2.2⟩)]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  exact (disjoint_axisRect_iff (hbox i).1 (hbox i).2.1 (hbox j).1 (hbox j).2.1).symm

end SoundnessAndCompleteness

/-! ### 4. Boundary-overflow and unbounded-top sharpness -/

section BoundarySharpness

/-- Boundary-overflow sharpness on `Fin 2` (`T = 10, L = 10`): weakening `v i + l i ≤ 10` in
`FitsInBox2D` to `v i ∈ [0, 10]` admits a feasible `IsRectPackingBigM` solution whose rectangle
`axisRect (u 0) (v 0) (s 0) (l 0)` overflows the ambient container `axisRect 0 0 10 10`. -/
theorem exists_rectPackingBigM_mem_Icc_overflow :
    ∃ (s l u v : Fin 2 → ℝ) (σ ψ : Fin 2 → Fin 2 → ℝ),
      (∀ i, 0 < s i ∧ 0 < l i ∧ 0 ≤ u i ∧ u i + s i ≤ 10 ∧ v i ∈ Set.Icc 0 10) ∧
      IsRectPackingBigM 10 10 s l u v σ ψ ∧
      ¬ axisRect (u 0) (v 0) (s 0) (l 0) ⊆ axisRect 0 0 10 10 := by
  let s : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 2
  let l : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 2
  let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 3
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 8 else 5
  let σ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let ψ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  refine ⟨s, l, u, v, σ, ψ, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [s, l, u, v, Set.mem_Icc]
  · rw [isRectPackingBigM_iff]
    refine ⟨fun i j ↦ ⟨isBinary_ite (i = 0 ∧ j = 1), isBinary_zero⟩, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | norm_num [s, l, u, v, σ, ψ]
  · intro hsub
    have hmem : ((0 : ℝ), (10 : ℝ)) ∈ axisRect (u 0) (v 0) (s 0) (l 0) := by
      rw [mem_axisRect_iff]
      norm_num [u, v, s, l]
    have hout := mem_axisRect_iff.mp (hsub hmem)
    norm_num at hout

/-- Completeness-failure sharpness on `Fin 2` (`T = 10, L = 10`): weakening `v i + l i ≤ 10` in
`FitsInBox2D` to `v i ∈ [0, 10]` admits genuinely disjoint positive-size rectangles for which no
binary matrices `σ, ψ` satisfy `IsRectPackingBigM 10 10 s l u v σ ψ` because `L = 10` under-bounds
`v 0 + l 0 - v 1 = 13`. -/
theorem exists_disjoint_mem_Icc_not_rectPackingBigM :
    ∃ s l u v : Fin 2 → ℝ,
      (∀ i, 0 < s i ∧ 0 < l i ∧ 0 ≤ u i ∧ u i + s i ≤ 10 ∧ v i ∈ Set.Icc 0 10) ∧
      Disjoint (axisRect (u 0) (v 0) (s 0) (l 0)) (axisRect (u 1) (v 1) (s 1) (l 1)) ∧
      ¬ ∃ σ ψ : Fin 2 → Fin 2 → ℝ, IsRectPackingBigM 10 10 s l u v σ ψ := by
  let s : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 2
  let l : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 else 2
  let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 3
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 8 else 0
  refine ⟨s, l, u, v, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [s, l, u, v, Set.mem_Icc]
  · apply disjoint_axisRect_of_sep
    left
    norm_num [s, u]
  · rintro ⟨σ, ψ, h⟩
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hv := (h.2 0 1 h01).2.1
    have hv0 : v 0 = 8 := by norm_num [v]
    have hv1 : v 1 = 0 := by norm_num [v]
    have hl0 : l 0 = 5 := by norm_num [l]
    rw [hv0, hv1, hl0] at hv
    rcases isBinary_iff (ψ 0 1) |>.mp (h.isBinary_psi 0 1) with hψ | hψ <;> rw [hψ] at hv <;>
      linarith

end BoundarySharpness

/-! ### 5. Unit-height discrete strip specialization and benchmark witnesses -/

section UnitStripPacking

/-- Disjunctive Big-$M$ system specialized to unit-height (`l i = 1`) rectangle packing across `m`
discrete parallel strips over time horizon `T`, where the spatial Big-$M$ constraint for `i ≠ j`
takes the form `1 ≤ v j - v i - (ψ i j - 1) * (m : ℝ)`. -/
def IsUnitStripPackingBigM {ι : Type*} (T : ℝ) (m : ℕ) (s u v : ι → ℝ) (σ ψ : ι → ι → ℝ) : Prop :=
  (∀ i j, IsBinary (σ i j) ∧ IsBinary (ψ i j)) ∧
    ∀ i j, i ≠ j →
      0 ≤ u j - u i - s i - (σ i j - 1) * T ∧
      1 ≤ v j - v i - (ψ i j - 1) * (m : ℝ) ∧
      1 ≤ σ i j + σ j i + ψ i j + ψ j i ∧
      σ i j + σ j i ≤ 1 ∧
      ψ i j + ψ j i ≤ 1

lemma isUnitStripPackingBigM_def {ι : Type*} (T : ℝ) (m : ℕ) (s u v : ι → ℝ) (σ ψ : ι → ι → ℝ) :
    IsUnitStripPackingBigM T m s u v σ ψ =
      ((∀ i j, IsBinary (σ i j) ∧ IsBinary (ψ i j)) ∧
        ∀ i j, i ≠ j →
          0 ≤ u j - u i - s i - (σ i j - 1) * T ∧
          1 ≤ v j - v i - (ψ i j - 1) * (m : ℝ) ∧
          1 ≤ σ i j + σ j i + ψ i j + ψ j i ∧
          σ i j + σ j i ≤ 1 ∧
          ψ i j + ψ j i ≤ 1) := by rfl

@[grind =]
lemma isUnitStripPackingBigM_iff {ι : Type*} (T : ℝ) (m : ℕ) (s u v : ι → ℝ) (σ ψ : ι → ι → ℝ) :
    IsUnitStripPackingBigM T m s u v σ ψ ↔
      (∀ i j, IsBinary (σ i j) ∧ IsBinary (ψ i j)) ∧
        ∀ i j, i ≠ j →
          0 ≤ u j - u i - s i - (σ i j - 1) * T ∧
          1 ≤ v j - v i - (ψ i j - 1) * (m : ℝ) ∧
          1 ≤ σ i j + σ j i + ψ i j + ψ j i ∧
          σ i j + σ j i ≤ 1 ∧
          ψ i j + ψ j i ≤ 1 := by rfl

/-- `IsUnitStripPackingBigM T m s u v σ ψ` is algebraically equivalent to the 2D rectangle packing
system `IsRectPackingBigM T (m : ℝ) s (fun _ ↦ 1) u v σ ψ` with constant unit heights. -/
theorem isUnitStripPackingBigM_iff_isRectPackingBigM {ι : Type*} (T : ℝ) (m : ℕ)
    (s u v : ι → ℝ) (σ ψ : ι → ι → ℝ) :
    IsUnitStripPackingBigM T m s u v σ ψ ↔
      IsRectPackingBigM T (m : ℝ) s (fun _ ↦ 1) u v σ ψ := by
  simp only [isUnitStripPackingBigM_iff, isRectPackingBigM_iff]
  refine and_congr_right' (forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_)
  constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;>
    exact ⟨h1, by linarith, h3, h4, h5⟩

/-- Shift-down equivalence: translating 1-indexed strip coordinates `v i` to 0-indexed lower-edge
coordinates `v i - 1` yields an equivalent `IsRectPackingBigM T (m : ℝ) s (fun _ ↦ 1)` system
whose items fit inside `[0, T) × [0, m)`. -/
theorem isUnitStripPackingBigM_iff_shifted_isRectPackingBigM {ι : Type*} (T : ℝ) (m : ℕ)
    (s u v : ι → ℝ) (σ ψ : ι → ι → ℝ) :
    IsUnitStripPackingBigM T m s u v σ ψ ↔
      IsRectPackingBigM T (m : ℝ) s (fun _ ↦ 1) u (fun i ↦ v i - 1) σ ψ := by
  rw [isUnitStripPackingBigM_iff_isRectPackingBigM]
  have hshift := isRectPackingBigM_add_const_iff T (m : ℝ) 0 (-1) s (fun _ ↦ 1) u v σ ψ
  simpa only [add_zero, sub_eq_add_neg] using hshift.symm

/-- Reindexing invariance of `IsUnitStripPackingBigM` along an equivalence `e : κ ≃ ι`. -/
theorem isUnitStripPackingBigM_comp_equiv_iff {ι κ : Type*} (e : κ ≃ ι) (T : ℝ) (m : ℕ)
    (s u v : ι → ℝ) (σ ψ : ι → ι → ℝ) :
    IsUnitStripPackingBigM T m (s ∘ e) (u ∘ e) (v ∘ e)
      (fun i j ↦ σ (e i) (e j)) (fun i j ↦ ψ (e i) (e j)) ↔
      IsUnitStripPackingBigM T m s u v σ ψ := by
  rw [isUnitStripPackingBigM_iff_isRectPackingBigM, isUnitStripPackingBigM_iff_isRectPackingBigM]
  exact isRectPackingBigM_comp_equiv_iff e T (m : ℝ) s (fun _ ↦ 1) u v σ ψ

/-- Inactive spatial Big-$M$ validity on 1-indexed strip coordinates: for any
`v_i, v_j ∈ [1, m]`, setting `ψ_ij = 0` automatically satisfies
`1 ≤ v_j - v_i - (0 - 1) * (m : ℝ)`. -/
theorem unitStrip_space_inactive_of_mem_Icc {m : ℕ} {v_i v_j : ℝ}
    (hv_i : v_i ∈ Set.Icc (1 : ℝ) (m : ℝ)) (hv_j : v_j ∈ Set.Icc (1 : ℝ) (m : ℝ)) :
    1 ≤ v_j - v_i - ((0 : ℝ) - 1) * (m : ℝ) := by
  rcases hv_i with ⟨_, hi_hi⟩
  rcases hv_j with ⟨hj_lo, _⟩
  linarith

/-- Same-strip temporal separation soundness: if `IsUnitStripPackingBigM T m s u v σ ψ` holds,
`i ≠ j`, and `v i = v j`, then items `i` and `j` are temporally separated
(`u i + s i ≤ u j ∨ u j + s j ≤ u i`). -/
theorem IsUnitStripPackingBigM.time_sep_of_eq_strip {ι : Type*} {T : ℝ} {m : ℕ} {s u v : ι → ℝ}
    {σ ψ : ι → ι → ℝ} (h : IsUnitStripPackingBigM T m s u v σ ψ) {i j : ι} (hij : i ≠ j)
    (hv : v i = v j) : u i + s i ≤ u j ∨ u j + s j ≤ u i := by
  have hrect := (isUnitStripPackingBigM_iff_isRectPackingBigM T m s u v σ ψ).mp h
  rcases hrect.sep_of_ne hij with h1 | h2 | h3 | h4
  · exact Or.inl h1
  · exact Or.inr h2
  · exfalso; linarith
  · exfalso; linarith

/-- Same-strip interval disjointness: if `IsUnitStripPackingBigM T m s u v σ ψ` holds, `i ≠ j`, and
`v i = v j`, the processing-time windows `[u i, u i + s i)` and `[u j, u j + s j)` are disjoint. -/
theorem IsUnitStripPackingBigM.disjoint_Ico_of_eq_strip {ι : Type*} {T : ℝ} {m : ℕ}
    {s u v : ι → ℝ} {σ ψ : ι → ι → ℝ} (h : IsUnitStripPackingBigM T m s u v σ ψ) {i j : ι}
    (hij : i ≠ j) (hv : v i = v j) :
    Disjoint (Set.Ico (u i) (u i + s i)) (Set.Ico (u j) (u j + s j)) :=
  disjoint_Ico_of_sep (h.time_sep_of_eq_strip hij hv)

/-- Exact characterization of discrete unit-strip packing: when every item `i` has `0 ≤ s i`,
`0 ≤ u i`, `u i + s i ≤ T`, and 1-indexed strip assignment `v i = (q.val + 1 : ℝ)` for some
`q : Fin m`, `∃ σ ψ, IsUnitStripPackingBigM T m s u v σ ψ` holds if and only if distinct items
assigned to the same strip are temporally separated. -/
theorem exists_isUnitStripPackingBigM_iff_same_strip_sep {ι : Type*} {T : ℝ} {m : ℕ}
    {s u v : ι → ℝ}
    (hdom : ∀ i, 0 ≤ s i ∧ 0 ≤ u i ∧ u i + s i ≤ T ∧ ∃ q : Fin m, v i = (q.val + 1 : ℝ)) :
    (∃ σ ψ : ι → ι → ℝ, IsUnitStripPackingBigM T m s u v σ ψ) ↔
      ∀ i j, i ≠ j → v i = v j → u i + s i ≤ u j ∨ u j + s j ≤ u i := by
  refine ⟨fun ⟨_, _, h⟩ _ _ hij hv ↦ h.time_sep_of_eq_strip hij hv, fun hsep ↦ ?_⟩
  simp_rw [isUnitStripPackingBigM_iff_shifted_isRectPackingBigM]
  refine exists_isRectPackingBigM_of_sep (fun i ↦ (hdom i).1) (fun _ ↦ zero_le_one)
    (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · obtain ⟨hu0, huT, ⟨q, hq⟩⟩ := (hdom i).2
    have hq_lo : 0 ≤ (q.val : ℝ) := Nat.cast_nonneg q.val
    have hq_hi : (q.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast q.isLt
    exact ⟨hu0, huT, by linarith, by linarith⟩
  · obtain ⟨q_i, hqi⟩ := (hdom i).2.2.2
    obtain ⟨q_j, hqj⟩ := (hdom j).2.2.2
    rcases lt_trichotomy q_i.val q_j.val with hlt | heq | hgt
    · have hle : (q_i.val : ℝ) + 1 ≤ (q_j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact Or.inr (Or.inr (Or.inl (by linarith)))
    · have hv : v i = v j := by rw [hqi, hqj, heq]
      rcases hsep i j hij hv with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · have hle : (q_j.val : ℝ) + 1 ≤ (q_i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      exact Or.inr (Or.inr (Or.inr (by linarith)))

/-- Concrete `Fin 3` benchmark packing witness on `m = 2` parallel strips over horizon `T = 6`:
items `0` and `1` abut exactly at `t = 3` (`[0, 3)` and `[3, 6)`) on strip `1`, while item `2`
spans `[1, 5)` on strip `2` (overlapping both `0` and `1` in time), satisfying
`IsUnitStripPackingBigM`, pairwise disjointness of `axisRect`s, and inscription of the shifted
rectangles inside `axisRect 0 0 6 2`. -/
private theorem unitStripPackingBigM_fin3_witness :
    let s : Fin 3 → ℝ := fun i ↦ if i = 0 then 3 else if i = 1 then 3 else 4
    let u : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 3 else 1
    let v : Fin 3 → ℝ := fun i ↦ if i = 2 then 2 else 1
    let σ : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let ψ : Fin 3 → Fin 3 → ℝ := fun i j ↦ if (i = 0 ∨ i = 1) ∧ j = 2 then 1 else 0
    IsUnitStripPackingBigM 6 2 s u v σ ψ ∧
      (∀ i, FitsInBox2D 6 2 (u i) (v i - 1) (s i) 1 ∧
        axisRect (u i) (v i - 1) (s i) 1 ⊆ axisRect 0 0 6 2) ∧
      Pairwise fun i j ↦
        Disjoint (axisRect (u i) (v i) (s i) 1) (axisRect (u j) (v j) (s j) 1) := by
  intro s u v σ ψ
  have hpack : IsUnitStripPackingBigM 6 2 s u v σ ψ := by
    rw [isUnitStripPackingBigM_iff]
    refine ⟨fun i j ↦ ⟨isBinary_ite _, isBinary_ite _⟩, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | norm_num [s, u, v, σ, ψ]
  have hfit : ∀ i, FitsInBox2D 6 2 (u i) (v i - 1) (s i) 1 ∧
      axisRect (u i) (v i - 1) (s i) 1 ⊆ axisRect 0 0 6 2 := by
    intro i
    have hf : FitsInBox2D 6 2 (u i) (v i - 1) (s i) 1 := by
      rw [fitsInBox2D_iff]
      fin_cases i <;> norm_num [s, u, v]
    exact ⟨hf, hf.axisRect_subset⟩
  have hrect := (isUnitStripPackingBigM_iff_isRectPackingBigM 6 2 s u v σ ψ).mp hpack
  exact ⟨hpack, hfit, hrect.pairwise_disjoint_axisRect⟩

/-- Companion negative `Fin 3` witness on `m = 2` strips: shifting item `1` on strip `1` to start
at `u 1 = 2` creates temporal overlap `[2, 3)` with item `0` (`[0, 3)`), making
`IsUnitStripPackingBigM 6 2 s u v` infeasible for all `σ, ψ`. -/
private theorem not_exists_unitStripPackingBigM_fin3_overlap_witness :
    let s : Fin 3 → ℝ := fun i ↦ if i = 0 then 3 else if i = 1 then 3 else 4
    let u : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 2 else 1
    let v : Fin 3 → ℝ := fun i ↦ if i = 2 then 2 else 1
    ¬ ∃ σ ψ : Fin 3 → Fin 3 → ℝ, IsUnitStripPackingBigM 6 2 s u v σ ψ := by
  intro s u v ⟨σ, ψ, h⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hv : v 0 = v 1 := by norm_num [v]
  have hsep := h.time_sep_of_eq_strip h01 hv
  rcases hsep with hle | hle <;> norm_num [s, u] at hle

end UnitStripPacking

end PaperLib.Optimization
