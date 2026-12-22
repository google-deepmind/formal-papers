module

public import PaperLib.Geometry.Packing.SquarePacking.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Axis-Parallel Rectangle Packings

Foundational geometry and measure theory of fixed-orientation and rotatable axis-parallel
rectangle packings in `[0, W] × [0, H]`, including open-interior disjointness
characterizations, the exact bridge to axis-parallel square packings, geometric and
combinatorial invariances, Lebesgue area lower bounds and summability, and concrete
non-vacuity, rotation-essential, and area-obstruction witnesses.

## Main declarations

- `IsAxisParallelRectPacking`, `HasAxisParallelRectPacking`,
  `IsAxisParallelRotatableRectPacking`, `HasAxisParallelRotatableRectPacking`
- `isAxisParallelRectPacking_iff_Icc_disjoint_Ioo`,
  `isAxisParallelRotatableRectPacking_iff_Icc_disjoint_Ioo`
- `isAxisParallelRectPacking_self_iff_square`,
  `hasAxisParallelRectPacking_self_iff_square`,
  `isAxisParallelRotatableRectPacking_self_iff_square`,
  `hasAxisParallelRotatableRectPacking_self_iff_square`
- `IsAxisParallelRectPacking.mono_box`, `IsAxisParallelRectPacking.mono_dims`,
  `IsAxisParallelRectPacking.smul_prod`, `IsAxisParallelRectPacking.smul`,
  `IsAxisParallelRectPacking.reflect_x`, `IsAxisParallelRectPacking.reflect_y`,
  `IsAxisParallelRectPacking.swap_axes`, `IsAxisParallelRectPacking.comp_injective`,
  `HasAxisParallelRectPacking.of_pos_support_equiv`,
  `HasAxisParallelRotatableRectPacking.of_pos_support_equiv_or_swap`,
  `HasAxisParallelRectPacking.of_zero_outside`,
  `hasAxisParallelRectPacking_zero`
  (and corresponding rotatable variants)
- `sum_mul_le_mul_of_isAxisParallelRectPacking`,
  `sum_mul_le_mul_of_isAxisParallelRotatableRectPacking`,
  `summable_mul_and_tsum_le_of_hasAxisParallelRectPacking`,
  `summable_mul_and_tsum_le_of_hasAxisParallelRotatableRectPacking`

## References

- J. W. Moon and L. Moser, *Some packing and covering theorems*,
  Colloquium Mathematicum 17(1) (1967), 103–110, doi:10.4064/cm-17-1-103-110.
- E. Huang and R. E. Korf, *Optimal Rectangle Packing: An Absolute Placement Approach*,
  Journal of Artificial Intelligence Research 46 (2013), 47–87, doi:10.1613/jair.3735.
- Klaus Jansen and Roberto Solis-Oba, *Rectangle packing with one-dimensional resource
  augmentation*, Discrete Optimization 6(3) (2009), 310–323, doi:10.1016/j.disopt.2009.04.001.
- Jiří Matoušek, *Lectures on Discrete Geometry*, Springer New York, 2002,
  doi:10.1007/978-1-4613-0039-7.
- Károly Böröczky, *Finite Packing and Covering*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511546587.
- Pertti Mattila, *Geometry of Sets and Measures in Euclidean Spaces*,
  Cambridge University Press, 1995, doi:10.1017/cbo9780511623813.
* Mingliang Zhu, Antal Joós, *Packing 1.35·10^{11} rectangles into a unit square*,
  arXiv:2211.10356 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.EuclideanGeometry

/-! ### Axis-parallel rectangle packings -/

section BasicPacking

variable {ι κ : Type*}

/-- An assignment `(x, y)` of lower-left corners is a fixed-orientation axis-parallel rectangle
packing of dimensions `(w, h)` inside `[0, W] × [0, H]` if `0 ≤ W`, `0 ≤ H`, every rectangle of
positive width and height lies inside `[0, W] × [0, H]`, and distinct rectangles of positive
dimensions are separated horizontally or vertically. Entries with `w i ≤ 0 ∨ h i ≤ 0` signify
absent or degenerate rectangles. -/
@[expose] def IsAxisParallelRectPacking (w h : ι → ℝ) (W H : ℝ) (x y : ι → ℝ) : Prop :=
  0 ≤ W ∧ 0 ≤ H ∧
    (∀ i, 0 < w i ∧ 0 < h i → 0 ≤ x i ∧ x i + w i ≤ W ∧ 0 ≤ y i ∧ y i + h i ≤ H) ∧
    (∀ i j, i ≠ j → 0 < w i ∧ 0 < h i → 0 < w j ∧ 0 < h j →
      x i + w i ≤ x j ∨ x j + w j ≤ x i ∨ y i + h i ≤ y j ∨ y j + h j ≤ y i)

theorem isAxisParallelRectPacking_def (w h : ι → ℝ) (W H : ℝ) (x y : ι → ℝ) :
    IsAxisParallelRectPacking w h W H x y =
      (0 ≤ W ∧ 0 ≤ H ∧
        (∀ i, 0 < w i ∧ 0 < h i → 0 ≤ x i ∧ x i + w i ≤ W ∧ 0 ≤ y i ∧ y i + h i ≤ H) ∧
        (∀ i j, i ≠ j → 0 < w i ∧ 0 < h i → 0 < w j ∧ 0 < h j →
          x i + w i ≤ x j ∨ x j + w j ≤ x i ∨ y i + h i ≤ y j ∨ y j + h j ≤ y i)) :=
  rfl

@[grind =]
theorem isAxisParallelRectPacking_iff {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ} :
    IsAxisParallelRectPacking w h W H x y ↔
      0 ≤ W ∧ 0 ≤ H ∧
        (∀ i, 0 < w i ∧ 0 < h i → 0 ≤ x i ∧ x i + w i ≤ W ∧ 0 ≤ y i ∧ y i + h i ≤ H) ∧
        (∀ i j, i ≠ j → 0 < w i ∧ 0 < h i → 0 < w j ∧ 0 < h j →
          x i + w i ≤ x j ∨ x j + w j ≤ x i ∨ y i + h i ≤ y j ∨ y j + h j ≤ y i) :=
  Iff.rfl

/-- A family of rectangle dimensions `(w, h)` admits a fixed-orientation axis-parallel rectangle
packing inside `[0, W] × [0, H]` if there exist lower-left corner coordinates `(x, y)` forming an
axis-parallel rectangle packing. -/
@[expose] def HasAxisParallelRectPacking (w h : ι → ℝ) (W H : ℝ) : Prop :=
  ∃ x y, IsAxisParallelRectPacking w h W H x y

theorem hasAxisParallelRectPacking_def (w h : ι → ℝ) (W H : ℝ) :
    HasAxisParallelRectPacking w h W H = (∃ x y, IsAxisParallelRectPacking w h W H x y) :=
  rfl

@[grind =]
theorem hasAxisParallelRectPacking_iff {w h : ι → ℝ} {W H : ℝ} :
    HasAxisParallelRectPacking w h W H ↔ ∃ x y, IsAxisParallelRectPacking w h W H x y :=
  Iff.rfl

/-- An assignment `(x, y, rot)` of lower-left corners and 90-degree rotation flags `rot` is a
rotatable axis-parallel rectangle packing of dimensions `(w, h)` inside `[0, W] × [0, H]` if the
oriented widths and heights form a fixed-orientation axis-parallel rectangle packing at `(x, y)`.
Entries with `w i ≤ 0 ∨ h i ≤ 0` signify absent or degenerate rectangles. -/
@[expose] def IsAxisParallelRotatableRectPacking (w h : ι → ℝ) (W H : ℝ) (x y : ι → ℝ)
    (rot : ι → Bool) : Prop :=
  IsAxisParallelRectPacking (fun i ↦ if rot i then h i else w i)
    (fun i ↦ if rot i then w i else h i) W H x y

theorem isAxisParallelRotatableRectPacking_def (w h : ι → ℝ) (W H : ℝ) (x y : ι → ℝ)
    (rot : ι → Bool) :
    IsAxisParallelRotatableRectPacking w h W H x y rot =
      IsAxisParallelRectPacking (fun i ↦ if rot i then h i else w i)
        (fun i ↦ if rot i then w i else h i) W H x y :=
  rfl

@[simp, grind =]
theorem isAxisParallelRotatableRectPacking_iff {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    {rot : ι → Bool} :
    IsAxisParallelRotatableRectPacking w h W H x y rot ↔
      IsAxisParallelRectPacking (fun i ↦ if rot i then h i else w i)
        (fun i ↦ if rot i then w i else h i) W H x y :=
  Iff.rfl

/-- A family of rectangle dimensions `(w, h)` admits a rotatable axis-parallel rectangle packing
inside `[0, W] × [0, H]` if there exist lower-left corner coordinates `(x, y)` and rotation flags
`rot` forming a rotatable axis-parallel rectangle packing. -/
@[expose] def HasAxisParallelRotatableRectPacking (w h : ι → ℝ) (W H : ℝ) : Prop :=
  ∃ x y rot, IsAxisParallelRotatableRectPacking w h W H x y rot

theorem hasAxisParallelRotatableRectPacking_def (w h : ι → ℝ) (W H : ℝ) :
    HasAxisParallelRotatableRectPacking w h W H =
      (∃ x y rot, IsAxisParallelRotatableRectPacking w h W H x y rot) :=
  rfl

@[grind =]
theorem hasAxisParallelRotatableRectPacking_iff {w h : ι → ℝ} {W H : ℝ} :
    HasAxisParallelRotatableRectPacking w h W H ↔
      ∃ x y rot, IsAxisParallelRotatableRectPacking w h W H x y rot :=
  Iff.rfl

/-- The container width `W` of a fixed-orientation rectangle packing is nonnegative. -/
theorem IsAxisParallelRectPacking.nonneg_width {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    (hp : IsAxisParallelRectPacking w h W H x y) : 0 ≤ W :=
  hp.1

/-- The container height `H` of a fixed-orientation rectangle packing is nonnegative. -/
theorem IsAxisParallelRectPacking.nonneg_height {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    (hp : IsAxisParallelRectPacking w h W H x y) : 0 ≤ H :=
  hp.2.1

/-- The container width `W` of a feasible fixed-orientation rectangle packing is nonnegative. -/
theorem HasAxisParallelRectPacking.nonneg_width {w h : ι → ℝ} {W H : ℝ}
    (hp : HasAxisParallelRectPacking w h W H) : 0 ≤ W :=
  let ⟨_, _, hxy⟩ := hp; hxy.1

/-- The container height `H` of a feasible fixed-orientation rectangle packing is nonnegative. -/
theorem HasAxisParallelRectPacking.nonneg_height {w h : ι → ℝ} {W H : ℝ}
    (hp : HasAxisParallelRectPacking w h W H) : 0 ≤ H :=
  let ⟨_, _, hxy⟩ := hp; hxy.2.1

/-- The container width `W` of a rotatable rectangle packing is nonnegative. -/
theorem IsAxisParallelRotatableRectPacking.nonneg_width {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    {rot : ι → Bool} (hp : IsAxisParallelRotatableRectPacking w h W H x y rot) : 0 ≤ W :=
  hp.1

/-- The container height `H` of a rotatable rectangle packing is nonnegative. -/
theorem IsAxisParallelRotatableRectPacking.nonneg_height {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    {rot : ι → Bool} (hp : IsAxisParallelRotatableRectPacking w h W H x y rot) : 0 ≤ H :=
  hp.2.1

/-- The container width `W` of a feasible rotatable rectangle packing is nonnegative. -/
theorem HasAxisParallelRotatableRectPacking.nonneg_width {w h : ι → ℝ} {W H : ℝ}
    (hp : HasAxisParallelRotatableRectPacking w h W H) : 0 ≤ W :=
  let ⟨_, _, _, hxy⟩ := hp; hxy.1

/-- The container height `H` of a feasible rotatable rectangle packing is nonnegative. -/
theorem HasAxisParallelRotatableRectPacking.nonneg_height {w h : ι → ℝ} {W H : ℝ}
    (hp : HasAxisParallelRotatableRectPacking w h W H) : 0 ≤ H :=
  let ⟨_, _, _, hxy⟩ := hp; hxy.2.1

/-- Every rectangle of positive height in a fixed-orientation packing has width at most `W`. -/
theorem IsAxisParallelRectPacking.le_width {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    (hp : IsAxisParallelRectPacking w h W H x y) {i : ι} (hi : 0 < h i) : w i ≤ W := by
  by_cases hw : 0 < w i
  · obtain ⟨hx0, hxW, _, _⟩ := hp.2.2.1 i ⟨hw, hi⟩; linarith
  · linarith [hp.1]

/-- Every rectangle of positive width in a fixed-orientation packing has height at most `H`. -/
theorem IsAxisParallelRectPacking.le_height {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    (hp : IsAxisParallelRectPacking w h W H x y) {i : ι} (hi : 0 < w i) : h i ≤ H := by
  by_cases hh : 0 < h i
  · obtain ⟨_, _, hy0, hyH⟩ := hp.2.2.1 i ⟨hi, hh⟩; linarith
  · linarith [hp.2.1]

/-- Every rectangle of positive height in a feasible fixed-orientation packing has width at most
`W`. -/
theorem HasAxisParallelRectPacking.le_width {w h : ι → ℝ} {W H : ℝ}
    (hp : HasAxisParallelRectPacking w h W H) {i : ι} (hi : 0 < h i) : w i ≤ W :=
  let ⟨_, _, hxy⟩ := hp; hxy.le_width hi

/-- Every rectangle of positive width in a feasible fixed-orientation packing has height at most
`H`. -/
theorem HasAxisParallelRectPacking.le_height {w h : ι → ℝ} {W H : ℝ}
    (hp : HasAxisParallelRectPacking w h W H) {i : ι} (hi : 0 < w i) : h i ≤ H :=
  let ⟨_, _, hxy⟩ := hp; hxy.le_height hi

/-- Every positive rectangle in a rotatable packing has shorter side at most `min W H`. -/
theorem IsAxisParallelRotatableRectPacking.min_le_min {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    {rot : ι → Bool} (hp : IsAxisParallelRotatableRectPacking w h W H x y rot)
    {i : ι} (hw : 0 < w i) (hh : 0 < h i) : min (w i) (h i) ≤ min W H := by
  have h0 := hp.2.2.1 i
  cases hrot : rot i
  · simp only [hrot, Bool.false_eq_true, ↓reduceIte] at h0
    obtain ⟨hx0, hxW, hy0, hyH⟩ := h0 ⟨hw, hh⟩
    exact le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith))
  · simp only [hrot, ↓reduceIte] at h0
    obtain ⟨hx0, hxW, hy0, hyH⟩ := h0 ⟨hh, hw⟩
    exact le_min ((min_le_right _ _).trans (by linarith)) ((min_le_left _ _).trans (by linarith))

/-- Every positive rectangle in a rotatable packing has longer side at most `max W H`. -/
theorem IsAxisParallelRotatableRectPacking.max_le_max {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    {rot : ι → Bool} (hp : IsAxisParallelRotatableRectPacking w h W H x y rot)
    {i : ι} (hw : 0 < w i) (hh : 0 < h i) : max (w i) (h i) ≤ max W H := by
  have h0 := hp.2.2.1 i
  cases hrot : rot i
  · simp only [hrot, Bool.false_eq_true, ↓reduceIte] at h0
    obtain ⟨hx0, hxW, hy0, hyH⟩ := h0 ⟨hw, hh⟩
    exact max_le ((by linarith : w i ≤ W).trans (le_max_left _ _))
      ((by linarith : h i ≤ H).trans (le_max_right _ _))
  · simp only [hrot, ↓reduceIte] at h0
    obtain ⟨hx0, hxW, hy0, hyH⟩ := h0 ⟨hh, hw⟩
    exact max_le ((by linarith : w i ≤ H).trans (le_max_right _ _))
      ((by linarith : h i ≤ W).trans (le_max_left _ _))

/-- Every positive rectangle in a feasible rotatable packing has shorter side at most `min W H`. -/
theorem HasAxisParallelRotatableRectPacking.min_le_min {w h : ι → ℝ} {W H : ℝ}
    (hp : HasAxisParallelRotatableRectPacking w h W H) {i : ι} (hw : 0 < w i) (hh : 0 < h i) :
    min (w i) (h i) ≤ min W H :=
  let ⟨_, _, _, hxy⟩ := hp; hxy.min_le_min hw hh

/-- Every positive rectangle in a feasible rotatable packing has longer side at most `max W H`. -/
theorem HasAxisParallelRotatableRectPacking.max_le_max {w h : ι → ℝ} {W H : ℝ}
    (hp : HasAxisParallelRotatableRectPacking w h W H) {i : ι} (hw : 0 < w i) (hh : 0 < h i) :
    max (w i) (h i) ≤ max W H :=
  let ⟨_, _, _, hxy⟩ := hp; hxy.max_le_max hw hh

/-- Any fixed-orientation axis-parallel rectangle packing is a rotatable packing with all rotation
flags set to `false`. -/
theorem IsAxisParallelRectPacking.of_nonrot {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    (hp : IsAxisParallelRectPacking w h W H x y) :
    IsAxisParallelRotatableRectPacking w h W H x y (fun _ ↦ false) := by
  simpa [isAxisParallelRotatableRectPacking_iff] using hp

/-- Any feasible fixed-orientation axis-parallel rectangle packing gives a rotatable packing. -/
theorem HasAxisParallelRectPacking.of_nonrot {w h : ι → ℝ} {W H : ℝ}
    (hp : HasAxisParallelRectPacking w h W H) :
    HasAxisParallelRotatableRectPacking w h W H :=
  let ⟨x, y, hxy⟩ := hp; ⟨x, y, fun _ ↦ false, hxy.of_nonrot⟩

/-- For `0 ≤ W` and `0 ≤ H`, a fixed-orientation axis-parallel rectangle packing is equivalent to
closed-rectangle containment in `[0, W] × [0, H]` together with pairwise disjointness of the open
interiors of positive rectangles. -/
theorem isAxisParallelRectPacking_iff_Icc_disjoint_Ioo {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H) :
    IsAxisParallelRectPacking w h W H x y ↔
      (∀ i, 0 < w i ∧ 0 < h i →
        Set.Icc (x i) (x i + w i) ×ˢ Set.Icc (y i) (y i + h i) ⊆
          Set.Icc 0 W ×ˢ Set.Icc 0 H) ∧
      (∀ i j, i ≠ j → 0 < w i ∧ 0 < h i → 0 < w j ∧ 0 < h j →
        Disjoint (Set.Ioo (x i) (x i + w i) ×ˢ Set.Ioo (y i) (y i + h i))
          (Set.Ioo (x j) (x j + w j) ×ˢ Set.Ioo (y j) (y j + h j))) := by
  constructor
  · rintro ⟨_, _, hcont, hsep⟩
    refine ⟨fun i hi p hp ↦ ?_, fun i j hij hi hj ↦ ?_⟩
    · obtain ⟨hx0, hxW, hy0, hyH⟩ := hcont i hi
      exact ⟨⟨hx0.trans hp.1.1, hp.1.2.trans hxW⟩, ⟨hy0.trans hp.2.1, hp.2.2.trans hyH⟩⟩
    · rw [Set.disjoint_left]
      rintro ⟨u, v⟩ ⟨⟨hux1, hux2⟩, ⟨hvy1, hvy2⟩⟩ ⟨⟨hux3, hux4⟩, ⟨hvy3, hvy4⟩⟩
      rcases hsep i j hij hi hj with h1 | h2 | h3 | h4 <;> linarith
  · rintro ⟨hcont, hdisj⟩
    refine ⟨hW, hH, fun i hi ↦ ?_, fun i j hij hi hj ↦ ?_⟩
    · have h1 := hcont i hi (show (x i, y i) ∈ _ from
        ⟨⟨le_rfl, by linarith [hi.1]⟩, ⟨le_rfl, by linarith [hi.2]⟩⟩)
      have h2 := hcont i hi (show (x i + w i, y i + h i) ∈ _ from
        ⟨⟨by linarith [hi.1], le_rfl⟩, ⟨by linarith [hi.2], le_rfl⟩⟩)
      exact ⟨h1.1.1, h2.1.2, h1.2.1, h2.2.2⟩
    · by_contra hnot
      push Not at hnot
      obtain ⟨h1, h2, h3, h4⟩ := hnot
      let ax := max (x i) (x j)
      let bx := min (x i + w i) (x j + w j)
      let ay := max (y i) (y j)
      let by_ := min (y i + h i) (y j + h j)
      have hux : ax < bx := by
        simp only [ax, bx, lt_min_iff, max_lt_iff]
        exact ⟨⟨by linarith [hi.1], h1⟩, ⟨h2, by linarith [hj.1]⟩⟩
      have hvy : ay < by_ := by
        simp only [ay, by_, lt_min_iff, max_lt_iff]
        exact ⟨⟨by linarith [hi.2], h3⟩, ⟨h4, by linarith [hj.2]⟩⟩
      have hpi : ((ax + bx) / 2, (ay + by_) / 2) ∈
          Set.Ioo (x i) (x i + w i) ×ˢ Set.Ioo (y i) (y i + h i) :=
        ⟨⟨by linarith [le_max_left (x i) (x j)], by linarith [min_le_left (x i + w i) (x j + w j)]⟩,
         ⟨by linarith [le_max_left (y i) (y j)], by linarith [min_le_left (y i + h i) (y j + h j)]⟩⟩
      have hpj : ((ax + bx) / 2, (ay + by_) / 2) ∈
          Set.Ioo (x j) (x j + w j) ×ˢ Set.Ioo (y j) (y j + h j) :=
        ⟨⟨by linarith [le_max_right (x i) (x j)],
          by linarith [min_le_right (x i + w i) (x j + w j)]⟩,
         ⟨by linarith [le_max_right (y i) (y j)],
          by linarith [min_le_right (y i + h i) (y j + h j)]⟩⟩
      exact Set.disjoint_left.mp (hdisj i j hij hi hj) hpi hpj

/-- For `0 ≤ W` and `0 ≤ H`, a rotatable axis-parallel rectangle packing is equivalent to
closed-rectangle containment of the oriented rectangles in `[0, W] × [0, H]` together with
pairwise disjointness of the open interiors of positive rectangles. -/
theorem isAxisParallelRotatableRectPacking_iff_Icc_disjoint_Ioo
    {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ} {rot : ι → Bool} (hW : 0 ≤ W) (hH : 0 ≤ H) :
    IsAxisParallelRotatableRectPacking w h W H x y rot ↔
      (∀ i, 0 < w i ∧ 0 < h i →
        Set.Icc (x i) (x i + if rot i then h i else w i) ×ˢ
            Set.Icc (y i) (y i + if rot i then w i else h i) ⊆
          Set.Icc 0 W ×ˢ Set.Icc 0 H) ∧
      (∀ i j, i ≠ j → 0 < w i ∧ 0 < h i → 0 < w j ∧ 0 < h j →
        Disjoint
          (Set.Ioo (x i) (x i + if rot i then h i else w i) ×ˢ
            Set.Ioo (y i) (y i + if rot i then w i else h i))
          (Set.Ioo (x j) (x j + if rot j then h j else w j) ×ˢ
            Set.Ioo (y j) (y j + if rot j then w j else h j))) := by
  have hpos_iff : ∀ i,
      (0 < (if rot i then h i else w i) ∧ 0 < (if rot i then w i else h i)) ↔
        (0 < w i ∧ 0 < h i) := fun i ↦ by cases rot i <;> simp [and_comm]
  rw [isAxisParallelRotatableRectPacking_iff, isAxisParallelRectPacking_iff_Icc_disjoint_Ioo hW hH]
  constructor
  · rintro ⟨hcont, hdisj⟩
    exact ⟨fun i hi ↦ hcont i ((hpos_iff i).mpr hi),
      fun i j hij hi hj ↦ hdisj i j hij ((hpos_iff i).mpr hi) ((hpos_iff j).mpr hj)⟩
  · rintro ⟨hcont, hdisj⟩
    exact ⟨fun i hi ↦ hcont i ((hpos_iff i).mp hi),
      fun i j hij hi hj ↦ hdisj i j hij ((hpos_iff i).mp hi) ((hpos_iff j).mp hj)⟩

end BasicPacking

/-! ### Bridge to square packings -/

section SquareBridge

variable {ι : Type*}

/-- Equal-side axis-parallel rectangle packings in a square container `[0, L]^2` coincide with
axis-parallel square packings. -/
theorem isAxisParallelRectPacking_self_iff_square {s : ι → ℝ} {L : ℝ} {x y : ι → ℝ} :
    IsAxisParallelRectPacking s s L L x y ↔ IsAxisParallelSquarePacking s L x y := by
  simp [isAxisParallelRectPacking_iff, isAxisParallelSquarePacking_iff, and_self]

/-- Existence of a fixed-orientation axis-parallel packing of squares `s` in `[0, L]^2` coincides
with existence of an axis-parallel square packing. -/
theorem hasAxisParallelRectPacking_self_iff_square {s : ι → ℝ} {L : ℝ} :
    HasAxisParallelRectPacking s s L L ↔ HasAxisParallelSquarePacking s L := by
  simp [hasAxisParallelRectPacking_iff, isAxisParallelRectPacking_iff,
    hasAxisParallelSquarePacking_iff, isAxisParallelSquarePacking_iff, and_self]

/-- Rotatable axis-parallel rectangle packings of squares `s` in `[0, L]^2` coincide with
axis-parallel square packings for any rotation assignment. -/
theorem isAxisParallelRotatableRectPacking_self_iff_square {s : ι → ℝ} {L : ℝ} {x y : ι → ℝ}
    {rot : ι → Bool} :
    IsAxisParallelRotatableRectPacking s s L L x y rot ↔ IsAxisParallelSquarePacking s L x y := by
  simp [isAxisParallelRotatableRectPacking_iff, isAxisParallelRectPacking_iff,
    isAxisParallelSquarePacking_iff, and_self]

/-- Existence of a rotatable axis-parallel packing of squares `s` in `[0, L]^2` coincides with
existence of an axis-parallel square packing. -/
theorem hasAxisParallelRotatableRectPacking_self_iff_square {s : ι → ℝ} {L : ℝ} :
    HasAxisParallelRotatableRectPacking s s L L ↔ HasAxisParallelSquarePacking s L := by
  simp only [hasAxisParallelRotatableRectPacking_iff,
    isAxisParallelRotatableRectPacking_self_iff_square, hasAxisParallelSquarePacking_iff]
  exact ⟨fun ⟨x, y, _, hxy⟩ ↦ ⟨x, y, hxy⟩, fun ⟨x, y, hxy⟩ ↦ ⟨x, y, fun _ ↦ false, hxy⟩⟩

end SquareBridge

/-! ### Invariances and zero-padding transfer -/

section Invariances

variable {ι κ : Type*}

/-- Enlarging the container dimensions preserves any fixed-orientation rectangle packing. -/
theorem IsAxisParallelRectPacking.mono_box {w h : ι → ℝ} {W W' H H' : ℝ} {x y : ι → ℝ}
    (hp : IsAxisParallelRectPacking w h W H x y) (hW : W ≤ W') (hH : H ≤ H') :
    IsAxisParallelRectPacking w h W' H' x y :=
  ⟨hp.1.trans hW, hp.2.1.trans hH, fun i hi ↦
    let ⟨h1, h2, h3, h4⟩ := hp.2.2.1 i hi
    ⟨h1, h2.trans hW, h3, h4.trans hH⟩, hp.2.2.2⟩

/-- Enlarging the container dimensions preserves feasibility of a fixed-orientation packing. -/
theorem HasAxisParallelRectPacking.mono_box {w h : ι → ℝ} {W W' H H' : ℝ}
    (hp : HasAxisParallelRectPacking w h W H) (hW : W ≤ W') (hH : H ≤ H') :
    HasAxisParallelRectPacking w h W' H' :=
  let ⟨x, y, hxy⟩ := hp; ⟨x, y, hxy.mono_box hW hH⟩

/-- Enlarging the container dimensions preserves any rotatable rectangle packing. -/
theorem IsAxisParallelRotatableRectPacking.mono_box {w h : ι → ℝ} {W W' H H' : ℝ}
    {x y : ι → ℝ} {rot : ι → Bool}
    (hp : IsAxisParallelRotatableRectPacking w h W H x y rot) (hW : W ≤ W') (hH : H ≤ H') :
    IsAxisParallelRotatableRectPacking w h W' H' x y rot :=
  IsAxisParallelRectPacking.mono_box hp hW hH

/-- Enlarging the container dimensions preserves feasibility of a rotatable packing. -/
theorem HasAxisParallelRotatableRectPacking.mono_box {w h : ι → ℝ} {W W' H H' : ℝ}
    (hp : HasAxisParallelRotatableRectPacking w h W H) (hW : W ≤ W') (hH : H ≤ H') :
    HasAxisParallelRotatableRectPacking w h W' H' :=
  let ⟨x, y, rot, hxy⟩ := hp; ⟨x, y, rot, hxy.mono_box hW hH⟩

/-- Shrinking widths and heights coordinatewise preserves a fixed-orientation rectangle packing at
the same lower-left corners. -/
theorem IsAxisParallelRectPacking.mono_dims {w w' h h' : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    (hp : IsAxisParallelRectPacking w h W H x y)
    (hw : ∀ i, w' i ≤ w i) (hh : ∀ i, h' i ≤ h i) :
    IsAxisParallelRectPacking w' h' W H x y := by
  refine ⟨hp.1, hp.2.1, fun i hi ↦ ?_, fun i j hij hi hj ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hp.2.2.1 i ⟨hi.1.trans_le (hw i), hi.2.trans_le (hh i)⟩
    exact ⟨h1, by linarith [hw i], h3, by linarith [hh i]⟩
  · rcases hp.2.2.2 i j hij ⟨hi.1.trans_le (hw i), hi.2.trans_le (hh i)⟩
        ⟨hj.1.trans_le (hw j), hj.2.trans_le (hh j)⟩ with h1 | h2 | h3 | h4
    · exact Or.inl (by linarith [hw i])
    · exact Or.inr (Or.inl (by linarith [hw j]))
    · exact Or.inr (Or.inr (Or.inl (by linarith [hh i])))
    · exact Or.inr (Or.inr (Or.inr (by linarith [hh j])))

/-- Shrinking widths and heights coordinatewise preserves feasibility of a fixed-orientation
rectangle packing. -/
theorem HasAxisParallelRectPacking.mono_dims {w w' h h' : ι → ℝ} {W H : ℝ}
    (hp : HasAxisParallelRectPacking w h W H) (hw : ∀ i, w' i ≤ w i) (hh : ∀ i, h' i ≤ h i) :
    HasAxisParallelRectPacking w' h' W H :=
  let ⟨x, y, hxy⟩ := hp; ⟨x, y, hxy.mono_dims hw hh⟩

/-- Shrinking widths and heights coordinatewise preserves a rotatable rectangle packing at the
same lower-left corners and rotation flags. -/
theorem IsAxisParallelRotatableRectPacking.mono_dims {w w' h h' : ι → ℝ} {W H : ℝ}
    {x y : ι → ℝ} {rot : ι → Bool}
    (hp : IsAxisParallelRotatableRectPacking w h W H x y rot)
    (hw : ∀ i, w' i ≤ w i) (hh : ∀ i, h' i ≤ h i) :
    IsAxisParallelRotatableRectPacking w' h' W H x y rot :=
  IsAxisParallelRectPacking.mono_dims hp
    (fun i ↦ by cases rot i <;> simp [hw i, hh i])
    (fun i ↦ by cases rot i <;> simp [hw i, hh i])

/-- Shrinking widths and heights coordinatewise preserves feasibility of a rotatable rectangle
packing. -/
theorem HasAxisParallelRotatableRectPacking.mono_dims {w w' h h' : ι → ℝ} {W H : ℝ}
    (hp : HasAxisParallelRotatableRectPacking w h W H)
    (hw : ∀ i, w' i ≤ w i) (hh : ∀ i, h' i ≤ h i) :
    HasAxisParallelRotatableRectPacking w' h' W H :=
  let ⟨x, y, rot, hxy⟩ := hp; ⟨x, y, rot, hxy.mono_dims hw hh⟩

/-- Independent nonnegative horizontal and vertical scaling preserves fixed-orientation
axis-parallel rectangle packings. -/
theorem IsAxisParallelRectPacking.smul_prod {w h : ι → ℝ} {W H c₁ c₂ : ℝ} {x y : ι → ℝ}
    (hp : IsAxisParallelRectPacking w h W H x y) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    IsAxisParallelRectPacking (fun i ↦ c₁ * w i) (fun i ↦ c₂ * h i)
      (c₁ * W) (c₂ * H) (fun i ↦ c₁ * x i) (fun i ↦ c₂ * y i) := by
  rcases hc₁.eq_or_lt with rfl | hc₁pos
  · refine ⟨by simp, mul_nonneg hc₂ hp.2.1, fun i hi ↦ by simp at hi,
      fun i _ _ hi _ ↦ by simp at hi⟩
  rcases hc₂.eq_or_lt with rfl | hc₂pos
  · refine ⟨mul_nonneg hc₁pos.le hp.1, by simp, fun i hi ↦ by simp at hi,
      fun i _ _ hi _ ↦ by simp at hi⟩
  refine ⟨mul_nonneg hc₁pos.le hp.1, mul_nonneg hc₂pos.le hp.2.1, fun i hi ↦ ?_,
      fun i j hij hi hj ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hp.2.2.1 i
      ⟨pos_of_mul_pos_right hi.1 hc₁pos.le, pos_of_mul_pos_right hi.2 hc₂pos.le⟩
    exact ⟨mul_nonneg hc₁pos.le h1, by nlinarith, mul_nonneg hc₂pos.le h3, by nlinarith⟩
  · rcases hp.2.2.2 i j hij
      ⟨pos_of_mul_pos_right hi.1 hc₁pos.le, pos_of_mul_pos_right hi.2 hc₂pos.le⟩
      ⟨pos_of_mul_pos_right hj.1 hc₁pos.le, pos_of_mul_pos_right hj.2 hc₂pos.le⟩
      with h1 | h2 | h3 | h4
    · exact Or.inl (by nlinarith)
    · exact Or.inr (Or.inl (by nlinarith))
    · exact Or.inr (Or.inr (Or.inl (by nlinarith)))
    · exact Or.inr (Or.inr (Or.inr (by nlinarith)))

/-- Independent nonnegative horizontal and vertical scaling preserves feasibility of a
fixed-orientation rectangle packing. -/
theorem HasAxisParallelRectPacking.smul_prod {w h : ι → ℝ} {W H c₁ c₂ : ℝ}
    (hp : HasAxisParallelRectPacking w h W H) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    HasAxisParallelRectPacking (fun i ↦ c₁ * w i) (fun i ↦ c₂ * h i) (c₁ * W) (c₂ * H) :=
  let ⟨_, _, hxy⟩ := hp; ⟨_, _, hxy.smul_prod hc₁ hc₂⟩

/-- Nonnegative scaling of widths, heights, container dimensions, and corner coordinates preserves
fixed-orientation axis-parallel rectangle packings. -/
theorem IsAxisParallelRectPacking.smul {w h : ι → ℝ} {W H c : ℝ} {x y : ι → ℝ}
    (hp : IsAxisParallelRectPacking w h W H x y) (hc : 0 ≤ c) :
    IsAxisParallelRectPacking (fun i ↦ c * w i) (fun i ↦ c * h i)
      (c * W) (c * H) (fun i ↦ c * x i) (fun i ↦ c * y i) :=
  hp.smul_prod hc hc

/-- Nonnegative scaling preserves feasibility of a fixed-orientation rectangle packing. -/
theorem HasAxisParallelRectPacking.smul {w h : ι → ℝ} {W H c : ℝ}
    (hp : HasAxisParallelRectPacking w h W H) (hc : 0 ≤ c) :
    HasAxisParallelRectPacking (fun i ↦ c * w i) (fun i ↦ c * h i) (c * W) (c * H) :=
  let ⟨_, _, hxy⟩ := hp; ⟨_, _, hxy.smul hc⟩

/-- Nonnegative scaling preserves rotatable axis-parallel rectangle packings. -/
theorem IsAxisParallelRotatableRectPacking.smul {w h : ι → ℝ} {W H c : ℝ} {x y : ι → ℝ}
    {rot : ι → Bool} (hp : IsAxisParallelRotatableRectPacking w h W H x y rot) (hc : 0 ≤ c) :
    IsAxisParallelRotatableRectPacking (fun i ↦ c * w i) (fun i ↦ c * h i)
      (c * W) (c * H) (fun i ↦ c * x i) (fun i ↦ c * y i) rot := by
  have h1 : (fun i ↦ if rot i then c * h i else c * w i) =
      fun i ↦ c * (if rot i then h i else w i) := by ext i; cases rot i <;> rfl
  have h2 : (fun i ↦ if rot i then c * w i else c * h i) =
      fun i ↦ c * (if rot i then w i else h i) := by ext i; cases rot i <;> rfl
  rw [isAxisParallelRotatableRectPacking_iff, h1, h2]
  exact IsAxisParallelRectPacking.smul hp hc

/-- Nonnegative scaling preserves feasibility of a rotatable rectangle packing. -/
theorem HasAxisParallelRotatableRectPacking.smul {w h : ι → ℝ} {W H c : ℝ}
    (hp : HasAxisParallelRotatableRectPacking w h W H) (hc : 0 ≤ c) :
    HasAxisParallelRotatableRectPacking (fun i ↦ c * w i) (fun i ↦ c * h i) (c * W) (c * H) :=
  let ⟨_, _, _, hxy⟩ := hp; ⟨_, _, _, hxy.smul hc⟩

/-- Horizontal reflection across `x = W / 2` preserves a fixed-orientation rectangle packing. -/
theorem IsAxisParallelRectPacking.reflect_x {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    (hp : IsAxisParallelRectPacking w h W H x y) :
    IsAxisParallelRectPacking w h W H (fun i ↦ W - x i - w i) y := by
  refine ⟨hp.1, hp.2.1, fun i hi ↦ ?_, fun i j hij hi hj ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hp.2.2.1 i hi
    exact ⟨by linarith, by linarith, h3, h4⟩
  · rcases hp.2.2.2 i j hij hi hj with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))

/-- Vertical reflection across `y = H / 2` preserves a fixed-orientation rectangle packing. -/
theorem IsAxisParallelRectPacking.reflect_y {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    (hp : IsAxisParallelRectPacking w h W H x y) :
    IsAxisParallelRectPacking w h W H x (fun i ↦ H - y i - h i) := by
  refine ⟨hp.1, hp.2.1, fun i hi ↦ ?_, fun i j hij hi hj ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hp.2.2.1 i hi
    exact ⟨h1, h2, by linarith, by linarith⟩
  · rcases hp.2.2.2 i j hij hi hj with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))

/-- Horizontal reflection across `x = W / 2` preserves a rotatable rectangle packing. -/
theorem IsAxisParallelRotatableRectPacking.reflect_x {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    {rot : ι → Bool} (hp : IsAxisParallelRotatableRectPacking w h W H x y rot) :
    IsAxisParallelRotatableRectPacking w h W H
      (fun i ↦ W - x i - if rot i then h i else w i) y rot :=
  IsAxisParallelRectPacking.reflect_x hp

/-- Vertical reflection across `y = H / 2` preserves a rotatable rectangle packing. -/
theorem IsAxisParallelRotatableRectPacking.reflect_y {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    {rot : ι → Bool} (hp : IsAxisParallelRotatableRectPacking w h W H x y rot) :
    IsAxisParallelRotatableRectPacking w h W H x
      (fun i ↦ H - y i - if rot i then w i else h i) rot :=
  IsAxisParallelRectPacking.reflect_y hp

/-- Swapping the horizontal and vertical axes exchanges rectangle widths with heights and container
width with container height. -/
theorem IsAxisParallelRectPacking.swap_axes {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    (hp : IsAxisParallelRectPacking w h W H x y) :
    IsAxisParallelRectPacking h w H W y x := by
  refine ⟨hp.2.1, hp.1, fun i hi ↦ ?_, fun i j hij hi hj ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hp.2.2.1 i ⟨hi.2, hi.1⟩
    exact ⟨h3, h4, h1, h2⟩
  · rcases hp.2.2.2 i j hij ⟨hi.2, hi.1⟩ ⟨hj.2, hj.1⟩ with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr h2))
    · exact Or.inl h3
    · exact Or.inr (Or.inl h4)

/-- Swapping the horizontal and vertical axes preserves feasibility of a fixed-orientation packing
with swapped rectangle and container dimensions. -/
theorem HasAxisParallelRectPacking.swap_axes {w h : ι → ℝ} {W H : ℝ}
    (hp : HasAxisParallelRectPacking w h W H) :
    HasAxisParallelRectPacking h w H W :=
  let ⟨_, _, hxy⟩ := hp; ⟨_, _, hxy.swap_axes⟩

/-- Swapping the horizontal and vertical axes preserves a rotatable rectangle packing of `(w, h)`
in the swapped container `[0, H] × [0, W]` by toggling all rotation flags. -/
theorem IsAxisParallelRotatableRectPacking.swap_axes {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    {rot : ι → Bool} (hp : IsAxisParallelRotatableRectPacking w h W H x y rot) :
    IsAxisParallelRotatableRectPacking w h H W y x (fun i ↦ !rot i) := by
  have h1 : (fun i ↦ if !rot i then h i else w i) = fun i ↦ if rot i then w i else h i := by
    ext i; cases rot i <;> rfl
  have h2 : (fun i ↦ if !rot i then w i else h i) = fun i ↦ if rot i then h i else w i := by
    ext i; cases rot i <;> rfl
  rw [isAxisParallelRotatableRectPacking_iff, h1, h2]
  exact IsAxisParallelRectPacking.swap_axes hp

/-- Swapping the container dimensions `[0, W] × [0, H]` to `[0, H] × [0, W]` preserves feasibility
of a rotatable rectangle packing. -/
theorem HasAxisParallelRotatableRectPacking.swap_axes {w h : ι → ℝ} {W H : ℝ}
    (hp : HasAxisParallelRotatableRectPacking w h W H) :
    HasAxisParallelRotatableRectPacking w h H W :=
  let ⟨_, _, _, hxy⟩ := hp; ⟨_, _, _, hxy.swap_axes⟩

/-- Swapping rectangle widths and heights preserves a rotatable packing in the same container
`[0, W] × [0, H]` by toggling all rotation flags. -/
theorem IsAxisParallelRotatableRectPacking.swap_dims {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    {rot : ι → Bool} (hp : IsAxisParallelRotatableRectPacking w h W H x y rot) :
    IsAxisParallelRotatableRectPacking h w W H x y (fun i ↦ !rot i) := by
  have h1 : (fun i ↦ if !rot i then w i else h i) = fun i ↦ if rot i then h i else w i := by
    ext i; cases rot i <;> rfl
  have h2 : (fun i ↦ if !rot i then h i else w i) = fun i ↦ if rot i then w i else h i := by
    ext i; cases rot i <;> rfl
  rw [isAxisParallelRotatableRectPacking_iff, h1, h2]
  exact hp

/-- Swapping rectangle widths and heights preserves feasibility of a rotatable packing in the same
container. -/
theorem HasAxisParallelRotatableRectPacking.swap_dims {w h : ι → ℝ} {W H : ℝ}
    (hp : HasAxisParallelRotatableRectPacking w h W H) :
    HasAxisParallelRotatableRectPacking h w W H :=
  let ⟨_, _, _, hxy⟩ := hp; ⟨_, _, _, hxy.swap_dims⟩

/-- Reindexing a fixed-orientation rectangle packing along an injective map preserves the packing.
-/
theorem IsAxisParallelRectPacking.comp_injective {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    (hp : IsAxisParallelRectPacking w h W H x y) {f : κ → ι} (hf : Function.Injective f) :
    IsAxisParallelRectPacking (w ∘ f) (h ∘ f) W H (x ∘ f) (y ∘ f) :=
  ⟨hp.1, hp.2.1, fun i hi ↦ hp.2.2.1 (f i) hi,
    fun i j hij hi hj ↦ hp.2.2.2 (f i) (f j) (hf.ne hij) hi hj⟩

/-- Reindexing along an injective map preserves feasibility of a fixed-orientation packing. -/
theorem HasAxisParallelRectPacking.comp_injective {w h : ι → ℝ} {W H : ℝ}
    (hp : HasAxisParallelRectPacking w h W H) {f : κ → ι} (hf : Function.Injective f) :
    HasAxisParallelRectPacking (w ∘ f) (h ∘ f) W H :=
  let ⟨x, y, hxy⟩ := hp; ⟨x ∘ f, y ∘ f, hxy.comp_injective hf⟩

/-- Reindexing a rotatable rectangle packing along an injective map preserves the packing. -/
theorem IsAxisParallelRotatableRectPacking.comp_injective {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    {rot : ι → Bool} (hp : IsAxisParallelRotatableRectPacking w h W H x y rot)
    {f : κ → ι} (hf : Function.Injective f) :
    IsAxisParallelRotatableRectPacking (w ∘ f) (h ∘ f) W H (x ∘ f) (y ∘ f) (rot ∘ f) :=
  IsAxisParallelRectPacking.comp_injective hp hf

/-- Reindexing along an injective map preserves feasibility of a rotatable packing. -/
theorem HasAxisParallelRotatableRectPacking.comp_injective {w h : ι → ℝ} {W H : ℝ}
    (hp : HasAxisParallelRotatableRectPacking w h W H) {f : κ → ι} (hf : Function.Injective f) :
    HasAxisParallelRotatableRectPacking (w ∘ f) (h ∘ f) W H :=
  let ⟨x, y, rot, hxy⟩ := hp; ⟨x ∘ f, y ∘ f, rot ∘ f, hxy.comp_injective hf⟩

/-- Every family with no rectangle of strictly positive width and height packs trivially in
`[0, W] × [0, H]` for any `0 ≤ W` and `0 ≤ H`. -/
theorem isAxisParallelRectPacking_of_nonpos {w h : ι → ℝ} {W H : ℝ}
    (hnonpos : ∀ i, w i ≤ 0 ∨ h i ≤ 0) (hW : 0 ≤ W) (hH : 0 ≤ H) (x y : ι → ℝ) :
    IsAxisParallelRectPacking w h W H x y :=
  ⟨hW, hH, fun i hi ↦ by rcases hnonpos i with hw | hh <;> linarith [hi.1, hi.2],
    fun i _ _ hi _ ↦ by rcases hnonpos i with hw | hh <;> linarith [hi.1, hi.2]⟩

/-- Every family with no rectangle of strictly positive width and height packs trivially with
rotation in `[0, W] × [0, H]` for any `0 ≤ W` and `0 ≤ H`. -/
theorem isAxisParallelRotatableRectPacking_of_nonpos {w h : ι → ℝ} {W H : ℝ}
    (hnonpos : ∀ i, w i ≤ 0 ∨ h i ≤ 0) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (x y : ι → ℝ) (rot : ι → Bool) :
    IsAxisParallelRotatableRectPacking w h W H x y rot :=
  isAxisParallelRectPacking_of_nonpos
    (fun i ↦ by cases rot i <;> simpa [or_comm] using hnonpos i) hW hH x y

/-- Every family of zero dimensions admits a fixed-orientation axis-parallel rectangle packing in
`[0, W] × [0, H]` for `0 ≤ W` and `0 ≤ H`. -/
theorem hasAxisParallelRectPacking_zero {W H : ℝ} (hW : 0 ≤ W) (hH : 0 ≤ H) :
    HasAxisParallelRectPacking (fun _ : ι ↦ (0 : ℝ)) (fun _ : ι ↦ (0 : ℝ)) W H :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, isAxisParallelRectPacking_of_nonpos (fun _ ↦ Or.inl le_rfl) hW hH _ _⟩

/-- Every family of zero dimensions admits a rotatable axis-parallel rectangle packing in
`[0, W] × [0, H]` for `0 ≤ W` and `0 ≤ H`. -/
theorem hasAxisParallelRotatableRectPacking_zero {W H : ℝ} (hW : 0 ≤ W) (hH : 0 ≤ H) :
    HasAxisParallelRotatableRectPacking (fun _ : ι ↦ (0 : ℝ)) (fun _ : ι ↦ (0 : ℝ)) W H :=
  (hasAxisParallelRectPacking_zero hW hH).of_nonrot

/-- Transferring a fixed-orientation rectangle packing across a dimension-preserving bijection
between positive supports. -/
theorem HasAxisParallelRectPacking.of_pos_support_equiv
    {w₁ h₁ : ι → ℝ} {w₂ h₂ : κ → ℝ} {W H : ℝ}
    (e : {i : ι // 0 < w₁ i ∧ 0 < h₁ i} ≃ {j : κ // 0 < w₂ j ∧ 0 < h₂ j})
    (hew : ∀ i, w₂ (e i).val = w₁ i.val) (heh : ∀ i, h₂ (e i).val = h₁ i.val)
    (ht : HasAxisParallelRectPacking w₂ h₂ W H) :
    HasAxisParallelRectPacking w₁ h₁ W H := by
  classical
  obtain ⟨x, y, hxy⟩ := ht
  refine ⟨fun i ↦ if hi : 0 < w₁ i ∧ 0 < h₁ i then x (e ⟨i, hi⟩).val else 0,
    fun i ↦ if hi : 0 < w₁ i ∧ 0 < h₁ i then y (e ⟨i, hi⟩).val else 0, hxy.1, hxy.2.1, ?_, ?_⟩
  · intro i hi
    simp only [dite_eq_left hi]
    rw [← hew ⟨i, hi⟩, ← heh ⟨i, hi⟩]
    exact hxy.2.2.1 (e ⟨i, hi⟩).val (e ⟨i, hi⟩).property
  · intro i j hij hi hj
    simp only [dite_eq_left hi, dite_eq_left hj]
    have hne : (e ⟨i, hi⟩).val ≠ (e ⟨j, hj⟩).val := fun hval ↦
      hij (congrArg Subtype.val (e.injective (Subtype.ext hval)))
    rw [← hew ⟨i, hi⟩, ← heh ⟨i, hi⟩, ← hew ⟨j, hj⟩, ← heh ⟨j, hj⟩]
    exact hxy.2.2.2 (e ⟨i, hi⟩).val (e ⟨j, hj⟩).val hne (e ⟨i, hi⟩).property (e ⟨j, hj⟩).property

/-- Two rectangle families whose positive supports correspond by a dimension-preserving bijection
admit fixed-orientation packings in `[0, W] × [0, H]` for the exact same containers. -/
theorem hasAxisParallelRectPacking_iff_of_pos_support_equiv
    {w₁ h₁ : ι → ℝ} {w₂ h₂ : κ → ℝ} {W H : ℝ}
    (e : {i : ι // 0 < w₁ i ∧ 0 < h₁ i} ≃ {j : κ // 0 < w₂ j ∧ 0 < h₂ j})
    (hew : ∀ i, w₂ (e i).val = w₁ i.val) (heh : ∀ i, h₂ (e i).val = h₁ i.val) :
    HasAxisParallelRectPacking w₁ h₁ W H ↔ HasAxisParallelRectPacking w₂ h₂ W H :=
  ⟨fun hs ↦ hs.of_pos_support_equiv e.symm (fun j ↦ by simpa using (hew (e.symm j)).symm)
      (fun j ↦ by simpa using (heh (e.symm j)).symm),
    fun ht ↦ ht.of_pos_support_equiv e hew heh⟩

/-- Transferring a rotatable rectangle packing across a bijection between positive supports that
preserves each rectangle up to optional 90-degree rotation. -/
theorem HasAxisParallelRotatableRectPacking.of_pos_support_equiv_or_swap
    {w₁ h₁ : ι → ℝ} {w₂ h₂ : κ → ℝ} {W H : ℝ}
    (e : {i : ι // 0 < w₁ i ∧ 0 < h₁ i} ≃ {j : κ // 0 < w₂ j ∧ 0 < h₂ j})
    (hdim : ∀ i, (w₂ (e i).val = w₁ i.val ∧ h₂ (e i).val = h₁ i.val) ∨
      (w₂ (e i).val = h₁ i.val ∧ h₂ (e i).val = w₁ i.val))
    (ht : HasAxisParallelRotatableRectPacking w₂ h₂ W H) :
    HasAxisParallelRotatableRectPacking w₁ h₁ W H := by
  classical
  obtain ⟨x, y, rot, hxy⟩ := ht
  let rot' : ι → Bool := fun i ↦
    if hi : 0 < w₁ i ∧ 0 < h₁ i then
      if w₂ (e ⟨i, hi⟩).val = w₁ i ∧ h₂ (e ⟨i, hi⟩).val = h₁ i then rot (e ⟨i, hi⟩).val
      else !rot (e ⟨i, hi⟩).val
    else false
  let w₁' : ι → ℝ := fun i ↦ if rot' i then h₁ i else w₁ i
  let h₁' : ι → ℝ := fun i ↦ if rot' i then w₁ i else h₁ i
  let w₂' : κ → ℝ := fun j ↦ if rot j then h₂ j else w₂ j
  let h₂' : κ → ℝ := fun j ↦ if rot j then w₂ j else h₂ j
  have hpos₁ : ∀ i, (0 < w₁' i ∧ 0 < h₁' i) ↔ (0 < w₁ i ∧ 0 < h₁ i) := fun i ↦ by
    cases h : rot' i <;> simp [w₁', h₁', h, and_comm]
  have hpos₂ : ∀ j, (0 < w₂' j ∧ 0 < h₂' j) ↔ (0 < w₂ j ∧ 0 < h₂ j) := fun j ↦ by
    cases h : rot j <;> simp [w₂', h₂', h, and_comm]
  let e' : {i : ι // 0 < w₁' i ∧ 0 < h₁' i} ≃ {j : κ // 0 < w₂' j ∧ 0 < h₂' j} :=
    { toFun := fun i ↦ ⟨(e ⟨i.val, (hpos₁ i.val).mp i.property⟩).val,
        (hpos₂ _).mpr (e ⟨i.val, (hpos₁ i.val).mp i.property⟩).property⟩
      invFun := fun j ↦ ⟨(e.symm ⟨j.val, (hpos₂ j.val).mp j.property⟩).val,
        (hpos₁ _).mpr (e.symm ⟨j.val, (hpos₂ j.val).mp j.property⟩).property⟩
      left_inv := fun i ↦ Subtype.ext <| by simp
      right_inv := fun j ↦ Subtype.ext <| by simp }
  have heq : ∀ i : {i : ι // 0 < w₁' i ∧ 0 < h₁' i},
      w₂' (e' i).val = w₁' i.val ∧ h₂' (e' i).val = h₁' i.val := fun i ↦ by
    have hi : 0 < w₁ i.val ∧ 0 < h₁ i.val := (hpos₁ i.val).mp i.property
    have he' : (e' i).val = (e ⟨i.val, hi⟩).val := rfl
    dsimp only [w₂', h₂', w₁', h₁']
    rw [he']
    by_cases hs : w₂ (e ⟨i.val, hi⟩).val = w₁ i.val ∧ h₂ (e ⟨i.val, hi⟩).val = h₁ i.val
    · rw [show rot' i.val =
        rot (e ⟨i.val, hi⟩).val by simp [rot', hi, hs], hs.1, hs.2]; exact ⟨rfl, rfl⟩
    · have hswap := (or_iff_right hs).mp (hdim ⟨i.val, hi⟩)
      rw [show rot' i.val = !rot (e ⟨i.val, hi⟩).val by simp [rot', hi, hs], hswap.1, hswap.2]
      cases rot (e ⟨i.val, hi⟩).val <;> simp
  have hfix : HasAxisParallelRectPacking w₂' h₂' W H := ⟨x, y, hxy⟩
  obtain ⟨x', y', hxy'⟩ := hfix.of_pos_support_equiv e' (fun i ↦ (heq i).1) (fun i ↦ (heq i).2)
  exact ⟨x', y', rot', hxy'⟩

/-- Two rectangle families whose positive supports correspond by a bijection preserving dimensions
up to optional 90-degree rotation admit rotatable packings in the exact same containers. -/
theorem hasAxisParallelRotatableRectPacking_iff_of_pos_support_equiv_or_swap
    {w₁ h₁ : ι → ℝ} {w₂ h₂ : κ → ℝ} {W H : ℝ}
    (e : {i : ι // 0 < w₁ i ∧ 0 < h₁ i} ≃ {j : κ // 0 < w₂ j ∧ 0 < h₂ j})
    (hdim : ∀ i, (w₂ (e i).val = w₁ i.val ∧ h₂ (e i).val = h₁ i.val) ∨
      (w₂ (e i).val = h₁ i.val ∧ h₂ (e i).val = w₁ i.val)) :
    HasAxisParallelRotatableRectPacking w₁ h₁ W H ↔
      HasAxisParallelRotatableRectPacking w₂ h₂ W H :=
  ⟨fun hs ↦ hs.of_pos_support_equiv_or_swap e.symm fun j ↦ by
      rcases hdim (e.symm j) with ⟨hw, hh⟩ | ⟨hw, hh⟩
      · left; exact ⟨by simpa using hw.symm, by simpa using hh.symm⟩
      · right; exact ⟨by simpa using hh.symm, by simpa using hw.symm⟩,
    fun ht ↦ ht.of_pos_support_equiv_or_swap e hdim⟩

/-- Transferring a rotatable rectangle packing across a dimension-preserving bijection between
positive supports. -/
theorem HasAxisParallelRotatableRectPacking.of_pos_support_equiv
    {w₁ h₁ : ι → ℝ} {w₂ h₂ : κ → ℝ} {W H : ℝ}
    (e : {i : ι // 0 < w₁ i ∧ 0 < h₁ i} ≃ {j : κ // 0 < w₂ j ∧ 0 < h₂ j})
    (hew : ∀ i, w₂ (e i).val = w₁ i.val) (heh : ∀ i, h₂ (e i).val = h₁ i.val)
    (ht : HasAxisParallelRotatableRectPacking w₂ h₂ W H) :
    HasAxisParallelRotatableRectPacking w₁ h₁ W H :=
  ht.of_pos_support_equiv_or_swap e (fun i ↦ Or.inl ⟨hew i, heh i⟩)

/-- Two rectangle families whose positive supports correspond by a dimension-preserving bijection
admit rotatable packings in `[0, W] × [0, H]` for the exact same containers. -/
theorem hasAxisParallelRotatableRectPacking_iff_of_pos_support_equiv
    {w₁ h₁ : ι → ℝ} {w₂ h₂ : κ → ℝ} {W H : ℝ}
    (e : {i : ι // 0 < w₁ i ∧ 0 < h₁ i} ≃ {j : κ // 0 < w₂ j ∧ 0 < h₂ j})
    (hew : ∀ i, w₂ (e i).val = w₁ i.val) (heh : ∀ i, h₂ (e i).val = h₁ i.val) :
    HasAxisParallelRotatableRectPacking w₁ h₁ W H ↔
      HasAxisParallelRotatableRectPacking w₂ h₂ W H :=
  hasAxisParallelRotatableRectPacking_iff_of_pos_support_equiv_or_swap e
    (fun i ↦ Or.inl ⟨hew i, heh i⟩)

private noncomputable def posSupportEquivOfZeroOutside {w h : ι → ℝ} {f : κ → ι}
    (hf : Function.Injective f) (hzero : ∀ i, i ∉ Set.range f → w i ≤ 0 ∨ h i ≤ 0) :
    {i : ι // 0 < w i ∧ 0 < h i} ≃ {k : κ // 0 < (w ∘ f) k ∧ 0 < (h ∘ f) k} :=
  let _ := Classical.propDecidable
  have hmem : ∀ i : {i : ι // 0 < w i ∧ 0 < h i}, i.val ∈ Set.range f := fun i ↦ by
    by_contra hnot
    rcases hzero i.val hnot with hw | hh <;> linarith [i.property.1, i.property.2]
  { toFun := fun i ↦ ⟨(hmem i).choose, by
      change 0 < w (f (hmem i).choose) ∧ 0 < h (f (hmem i).choose)
      rw [(hmem i).choose_spec]; exact i.property⟩
    invFun := fun k ↦ ⟨f k.val, k.property⟩
    left_inv := fun i ↦ Subtype.ext (hmem i).choose_spec
    right_inv := fun k ↦ Subtype.ext (hf (hmem ⟨f k.val, k.property⟩).choose_spec) }

/-- Padding a fixed-orientation rectangle packing with zero or degenerate entries outside the
range of an injection preserves packing feasibility. -/
theorem HasAxisParallelRectPacking.of_zero_outside {w h : ι → ℝ} {W H : ℝ}
    {f : κ → ι} (hf : Function.Injective f)
    (hzero : ∀ i, i ∉ Set.range f → w i ≤ 0 ∨ h i ≤ 0)
    (hp : HasAxisParallelRectPacking (w ∘ f) (h ∘ f) W H) :
    HasAxisParallelRectPacking w h W H := by
  let e := posSupportEquivOfZeroOutside hf hzero
  exact hp.of_pos_support_equiv e
    (fun i ↦ congrArg (fun x : {i : ι // 0 < w i ∧ 0 < h i} ↦ w x.val) (e.left_inv i))
    (fun i ↦ congrArg (fun x : {i : ι // 0 < w i ∧ 0 < h i} ↦ h x.val) (e.left_inv i))

/-- Padding a rotatable rectangle packing with zero or degenerate entries outside the range of an
injection preserves packing feasibility. -/
theorem HasAxisParallelRotatableRectPacking.of_zero_outside {w h : ι → ℝ} {W H : ℝ}
    {f : κ → ι} (hf : Function.Injective f)
    (hzero : ∀ i, i ∉ Set.range f → w i ≤ 0 ∨ h i ≤ 0)
    (hp : HasAxisParallelRotatableRectPacking (w ∘ f) (h ∘ f) W H) :
    HasAxisParallelRotatableRectPacking w h W H := by
  let e := posSupportEquivOfZeroOutside hf hzero
  exact hp.of_pos_support_equiv e
    (fun i ↦ congrArg (fun x : {i : ι // 0 < w i ∧ 0 < h i} ↦ w x.val) (e.left_inv i))
    (fun i ↦ congrArg (fun x : {i : ι // 0 < w i ∧ 0 < h i} ↦ h x.val) (e.left_inv i))

end Invariances

/-! ### Lebesgue area lower bound and summability -/

section AreaBounds

variable {ι : Type*}

/-- Finite area lower bound: the sum of areas `w i * h i` over any finite subfamily of
nonnegative rectangles in a fixed-orientation axis-parallel packing in `[0, W] × [0, H]` is at
most `W * H`. -/
theorem sum_mul_le_mul_of_isAxisParallelRectPacking {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ}
    (hp : IsAxisParallelRectPacking w h W H x y) (F : Finset ι)
    (hnn : ∀ i ∈ F, 0 ≤ w i ∧ 0 ≤ h i) :
    ∑ i ∈ F, w i * h i ≤ W * H := by
  classical
  let Fpos : Finset ι := F.filter fun i ↦ 0 < w i ∧ 0 < h i
  have hsum_eq : ∑ i ∈ F, w i * h i = ∑ i ∈ Fpos, w i * h i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases hpos : 0 < w i ∧ 0 < h i
    · simp [hpos]
    · rcases not_and_or.mp hpos with hw | hh
      · have h0 : w i = 0 := le_antisymm (not_lt.mp hw) (hnn i hi).1
        simp [h0]
      · have h0 : h i = 0 := le_antisymm (not_lt.mp hh) (hnn i hi).2
        simp [h0]
  rw [hsum_eq]
  obtain ⟨hcont, hdisj⟩ := (isAxisParallelRectPacking_iff_Icc_disjoint_Ioo hp.1 hp.2.1).mp hp
  let Q : ι → Set (ℝ × ℝ) := fun i ↦ Set.Ioo (x i) (x i + w i) ×ˢ Set.Ioo (y i) (y i + h i)
  let Box : Set (ℝ × ℝ) := Set.Icc 0 W ×ˢ Set.Icc 0 H
  have hmeas : ∀ i ∈ Fpos, MeasurableSet (Q i) := fun _ _ ↦
    measurableSet_Ioo.prod measurableSet_Ioo
  have hpair : (Fpos : Set ι).PairwiseDisjoint Q := fun i hi j hj hij ↦
    hdisj i j hij (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hsub : (⋃ i ∈ Fpos, Q i) ⊆ Box := Set.iUnion₂_subset fun i hi ↦
    (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self).trans
      (hcont i (Finset.mem_filter.mp hi).2)
  have hvolQ : ∀ i ∈ Fpos, MeasureTheory.volume (Q i) = ENNReal.ofReal (w i * h i) := fun i hi ↦ by
    have hpos := (Finset.mem_filter.mp hi).2
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Ioo, Real.volume_Ioo, add_sub_cancel_left, add_sub_cancel_left,
      ← ENNReal.ofReal_mul hpos.1.le]
  have hvolBox : MeasureTheory.volume Box = ENNReal.ofReal (W * H) := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc, sub_zero, sub_zero, ← ENNReal.ofReal_mul hp.1]
  have hineq : ENNReal.ofReal (∑ i ∈ Fpos, w i * h i) ≤ ENNReal.ofReal (W * H) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i hi ↦
      mul_nonneg (hnn i (Finset.mem_filter.mp hi).1).1 (hnn i (Finset.mem_filter.mp hi).1).2),
      ← hvolBox]
    calc
      ∑ i ∈ Fpos, ENNReal.ofReal (w i * h i)
          = ∑ i ∈ Fpos, MeasureTheory.volume (Q i) :=
            Finset.sum_congr rfl fun i hi ↦ (hvolQ i hi).symm
      _ = MeasureTheory.volume (⋃ i ∈ Fpos, Q i) :=
            (MeasureTheory.measure_biUnion_finset hpair hmeas).symm
      _ ≤ MeasureTheory.volume Box := MeasureTheory.measure_mono hsub
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hp.1 hp.2.1)).mp hineq

/-- Finite area lower bound: the sum of areas `w i * h i` over any finite subfamily of
nonnegative rectangles in a rotatable axis-parallel packing in `[0, W] × [0, H]` is at most
`W * H`. -/
theorem sum_mul_le_mul_of_isAxisParallelRotatableRectPacking {w h : ι → ℝ} {W H : ℝ}
    {x y : ι → ℝ} {rot : ι → Bool} (hp : IsAxisParallelRotatableRectPacking w h W H x y rot)
    (F : Finset ι) (hnn : ∀ i ∈ F, 0 ≤ w i ∧ 0 ≤ h i) :
    ∑ i ∈ F, w i * h i ≤ W * H := by
  have hmul : ∑ i ∈ F, w i * h i =
      ∑ i ∈ F, (if rot i then h i else w i) * (if rot i then w i else h i) :=
    Finset.sum_congr rfl fun i _ ↦ by cases rot i <;> simp [mul_comm]
  rw [hmul]
  exact sum_mul_le_mul_of_isAxisParallelRectPacking hp F fun i hi ↦ by
    cases rot i <;> simp [hnn i hi]

/-- Any nonnegative family admitting a fixed-orientation axis-parallel rectangle packing in
`[0, W] × [0, H]` has summable areas, with total area at most `W * H`. -/
theorem summable_mul_and_tsum_le_of_hasAxisParallelRectPacking {w h : ι → ℝ} {W H : ℝ}
    (hnn : ∀ i, 0 ≤ w i ∧ 0 ≤ h i) (hp : HasAxisParallelRectPacking w h W H) :
    Summable (fun i ↦ w i * h i) ∧ ∑' i, w i * h i ≤ W * H := by
  obtain ⟨x, y, hxy⟩ := hp
  have hfin : ∀ F : Finset ι, ∑ i ∈ F, w i * h i ≤ W * H :=
    fun F ↦ sum_mul_le_mul_of_isAxisParallelRectPacking hxy F fun i _ ↦ hnn i
  have hsum : Summable (fun i ↦ w i * h i) :=
    summable_of_sum_le (fun i ↦ mul_nonneg (hnn i).1 (hnn i).2) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- Any nonnegative family admitting a rotatable axis-parallel rectangle packing in
`[0, W] × [0, H]` has summable areas, with total area at most `W * H`. -/
theorem summable_mul_and_tsum_le_of_hasAxisParallelRotatableRectPacking {w h : ι → ℝ} {W H : ℝ}
    (hnn : ∀ i, 0 ≤ w i ∧ 0 ≤ h i) (hp : HasAxisParallelRotatableRectPacking w h W H) :
    Summable (fun i ↦ w i * h i) ∧ ∑' i, w i * h i ≤ W * H := by
  obtain ⟨x, y, rot, hxy⟩ := hp
  have hfin : ∀ F : Finset ι, ∑ i ∈ F, w i * h i ≤ W * H :=
    fun F ↦ sum_mul_le_mul_of_isAxisParallelRotatableRectPacking hxy F fun i _ ↦ hnn i
  have hsum : Summable (fun i ↦ w i * h i) :=
    summable_of_sum_le (fun i ↦ mul_nonneg (hnn i).1 (hnn i).2) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

end AreaBounds

/-! ### Non-vacuity and concrete sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `Fin 2`: two `1 × (1 / 2)` rectangles admit a
fixed-orientation axis-parallel rectangle packing in `[0, 1] × [0, 1]`. -/
private theorem hasAxisParallelRectPacking_two_half_witness :
    HasAxisParallelRectPacking
      (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 1 1 := by
  refine ⟨![0, 0], ![0, 1 / 2], by norm_num, by norm_num, ?_, ?_⟩
  · intro i _; fin_cases i <;> norm_num
  · intro i j hij _ _; fin_cases i <;> fin_cases j <;> simp_all

/-- Concrete non-vacuity witness on `Fin 2`: two `1 × (1 / 2)` rectangles admit a rotatable
axis-parallel rectangle packing in `[0, 1] × [0, 1]`. -/
private theorem hasAxisParallelRotatableRectPacking_two_half_witness :
    HasAxisParallelRotatableRectPacking
      (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 1 1 :=
  hasAxisParallelRectPacking_two_half_witness.of_nonrot

/-- Rotation-essential witness on `Fin 1`: a `(1 / 2) × 1` rectangle packs in
`[0, 1] × [0, 1 / 2]` with rotation, yet fails to pack without rotation. -/
private theorem hasAxisParallelRotatableRectPacking_rotation_essential_witness :
    HasAxisParallelRotatableRectPacking
        (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) 1 (1 / 2) ∧
      ¬ HasAxisParallelRectPacking
        (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) 1 (1 / 2) := by
  constructor
  · refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ true, by norm_num, by norm_num, ?_, ?_⟩
    · intro i _; norm_num
    · intro i j hij _ _; exact (hij (Subsingleton.elim i j)).elim
  · intro hpack
    have hle := hpack.le_height (i := (0 : Fin 1)) (by norm_num)
    norm_num at hle

/-- Rotation-essential witness on `Fin 2`: rectangles `1 × 2` and `2 × 1` each fit inside
`[0, 2]^2` and pack together with rotation, yet admit no fixed-orientation packing together in
`[0, 2]^2`. -/
private theorem hasAxisParallelRotatableRectPacking_two_rect_rotation_witness :
    HasAxisParallelRotatableRectPacking ![1, 2] ![2, 1] 2 2 ∧
      ¬ HasAxisParallelRectPacking ![1, 2] ![2, 1] 2 2 := by
  constructor
  · refine ⟨![0, 1], ![0, 0], ![false, true], by norm_num, by norm_num, ?_, ?_⟩
    · intro i _; fin_cases i <;> norm_num
    · intro i j hij _ _; fin_cases i <;> fin_cases j <;> simp_all
  · rintro ⟨x, y, _, _, hcont, hsep⟩
    obtain ⟨hx0, hx0', hy0, hy0'⟩ := hcont 0 (by norm_num)
    obtain ⟨hx1, hx1', hy1, hy1'⟩ := hcont 1 (by norm_num)
    rcases hsep 0 1 (by decide) (by norm_num) (by norm_num) with h | h | h | h <;>
      dsimp at hx0 hx0' hy0 hy0' hx1 hx1' hy1 hy1' h <;> linarith

/-- Area-obstruction negative witness on `Fin 2`: two `1 × (2 / 3)` rectangles do not admit a
rotatable axis-parallel rectangle packing in `[0, 1] × [0, 1]`. -/
private theorem not_hasAxisParallelRotatableRectPacking_area_witness :
    ¬ HasAxisParallelRotatableRectPacking
      (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (2 / 3 : ℝ)) 1 1 := by
  rintro ⟨x, y, rot, hxy⟩
  have hle := sum_mul_le_mul_of_isAxisParallelRotatableRectPacking hxy Finset.univ
    (fun _ _ ↦ by norm_num)
  norm_num [Fin.sum_univ_two] at hle

end Witnesses

end PaperLib.EuclideanGeometry
