module

public import PaperLib.Geometry.Packing.RectanglePacking.Basic

/-!
# Shifted Box Packings, Region Compositions, and Uniform Grids

Shifted-box rectangle packings, translation equivalences, sub-box monotonicity, empty-box
replacement, disjoint-box two-region composition, and uniform grid packings for fixed-orientation
and rotatable axis-parallel rectangles.

## Main declarations

- Shifted box packings:
  `IsAxisParallelRectPackingInBox`, `HasAxisParallelRectPackingInBox`,
  `IsAxisParallelRotatableRectPackingInBox`, `HasAxisParallelRotatableRectPackingInBox`,
  `isAxisParallelRectPackingInBox_zero`, `isAxisParallelRectPackingInBox_iff_shift`,
  `isAxisParallelRectPackingInBox_add_iff`, `hasAxisParallelRectPackingInBox_iff`,
  `isAxisParallelRotatableRectPackingInBox_zero`,
  `isAxisParallelRotatableRectPackingInBox_iff_shift`,
  `isAxisParallelRotatableRectPackingInBox_add_iff`,
  `hasAxisParallelRotatableRectPackingInBox_iff`,
  `isAxisParallelRectPackingInBox_iff_Icc_disjoint_Ioo`,
  `isAxisParallelRotatableRectPackingInBox_iff_Icc_disjoint_Ioo`,
  `IsAxisParallelRectPackingInBox.mono_subbox`,
  `HasAxisParallelRectPackingInBox.mono_subbox`,
  `IsAxisParallelRotatableRectPackingInBox.mono_subbox`,
  `HasAxisParallelRotatableRectPackingInBox.mono_subbox`
- Two-region composition and empty-box replacement:
  `isAxisParallelRectPacking_emptyBox_replace`, `hasAxisParallelRectPacking_emptyBox_replace`,
  `isAxisParallelRotatableRectPacking_emptyBox_replace`,
  `hasAxisParallelRotatableRectPacking_emptyBox_replace`,
  `isAxisParallelRectPacking_sum_of_disjoint_boxes`,
  `hasAxisParallelRectPacking_sum_of_disjoint_boxes`,
  `isAxisParallelRotatableRectPacking_sum_of_disjoint_boxes`,
  `hasAxisParallelRotatableRectPacking_sum_of_disjoint_boxes`
- Uniform grid packing:
  `isAxisParallelRectPacking_grid`, `hasAxisParallelRectPacking_of_card_le_grid`,
  `hasAxisParallelRotatableRectPacking_of_card_le_grid`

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
* Mingliang Zhu, Antal Joós, *Packing 1.35·10^{11} rectangles into a unit square*,
  arXiv:2211.10356 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.EuclideanGeometry

/-! ### Shifted box packings -/

section BoxPackings

variable {ι κ : Type*}

/-- An assignment `(x, y)` of lower-left corners is a fixed-orientation axis-parallel rectangle
packing of dimensions `(w, h)` in the shifted box `[x₀, x₀ + W] × [y₀, y₀ + H]` if `0 ≤ W`,
`0 ≤ H`, every active rectangle with `0 < w i` and `0 < h i` lies in
`[x₀, x₀ + W] × [y₀, y₀ + H]`, and distinct active rectangles are separated horizontally or
vertically. -/
@[expose] def IsAxisParallelRectPackingInBox (w h : ι → ℝ) (x₀ y₀ W H : ℝ) (x y : ι → ℝ) : Prop :=
  0 ≤ W ∧ 0 ≤ H ∧
    (∀ i, 0 < w i ∧ 0 < h i →
      x₀ ≤ x i ∧ x i + w i ≤ x₀ + W ∧ y₀ ≤ y i ∧ y i + h i ≤ y₀ + H) ∧
    (∀ i j, i ≠ j → 0 < w i ∧ 0 < h i → 0 < w j ∧ 0 < h j →
      x i + w i ≤ x j ∨ x j + w j ≤ x i ∨ y i + h i ≤ y j ∨ y j + h j ≤ y i)

theorem isAxisParallelRectPackingInBox_def (w h : ι → ℝ) (x₀ y₀ W H : ℝ) (x y : ι → ℝ) :
    IsAxisParallelRectPackingInBox w h x₀ y₀ W H x y =
      (0 ≤ W ∧ 0 ≤ H ∧
        (∀ i, 0 < w i ∧ 0 < h i →
          x₀ ≤ x i ∧ x i + w i ≤ x₀ + W ∧ y₀ ≤ y i ∧ y i + h i ≤ y₀ + H) ∧
        (∀ i j, i ≠ j → 0 < w i ∧ 0 < h i → 0 < w j ∧ 0 < h j →
          x i + w i ≤ x j ∨ x j + w j ≤ x i ∨ y i + h i ≤ y j ∨ y j + h j ≤ y i)) :=
  rfl

@[grind =]
theorem isAxisParallelRectPackingInBox_iff {w h : ι → ℝ} {x₀ y₀ W H : ℝ} {x y : ι → ℝ} :
    IsAxisParallelRectPackingInBox w h x₀ y₀ W H x y ↔
      0 ≤ W ∧ 0 ≤ H ∧
        (∀ i, 0 < w i ∧ 0 < h i →
          x₀ ≤ x i ∧ x i + w i ≤ x₀ + W ∧ y₀ ≤ y i ∧ y i + h i ≤ y₀ + H) ∧
        (∀ i j, i ≠ j → 0 < w i ∧ 0 < h i → 0 < w j ∧ 0 < h j →
          x i + w i ≤ x j ∨ x j + w j ≤ x i ∨ y i + h i ≤ y j ∨ y j + h j ≤ y i) :=
  Iff.rfl

/-- A family of dimensions `(w, h)` admits a fixed-orientation axis-parallel rectangle packing in
the shifted box `[x₀, x₀ + W] × [y₀, y₀ + H]` if there exist corner coordinates `(x, y)` forming
such a packing. -/
@[expose] def HasAxisParallelRectPackingInBox (w h : ι → ℝ) (x₀ y₀ W H : ℝ) : Prop :=
  ∃ x y, IsAxisParallelRectPackingInBox w h x₀ y₀ W H x y

theorem hasAxisParallelRectPackingInBox_def (w h : ι → ℝ) (x₀ y₀ W H : ℝ) :
    HasAxisParallelRectPackingInBox w h x₀ y₀ W H =
      (∃ x y, IsAxisParallelRectPackingInBox w h x₀ y₀ W H x y) :=
  rfl

theorem hasAxisParallelRectPackingInBox_iff_exists {w h : ι → ℝ} {x₀ y₀ W H : ℝ} :
    HasAxisParallelRectPackingInBox w h x₀ y₀ W H ↔
      ∃ x y, IsAxisParallelRectPackingInBox w h x₀ y₀ W H x y :=
  Iff.rfl

/-- An assignment `(x, y, rot)` of lower-left corners and 90-degree rotation flags is a rotatable
axis-parallel rectangle packing of `(w, h)` in `[x₀, x₀ + W] × [y₀, y₀ + H]` if `(x, y)` is a
fixed-orientation packing of the oriented dimensions in `[x₀, x₀ + W] × [y₀, y₀ + H]`. -/
@[expose] def IsAxisParallelRotatableRectPackingInBox (w h : ι → ℝ) (x₀ y₀ W H : ℝ)
    (x y : ι → ℝ) (rot : ι → Bool) : Prop :=
  IsAxisParallelRectPackingInBox (fun i ↦ if rot i then h i else w i)
    (fun i ↦ if rot i then w i else h i) x₀ y₀ W H x y

theorem isAxisParallelRotatableRectPackingInBox_def (w h : ι → ℝ) (x₀ y₀ W H : ℝ)
    (x y : ι → ℝ) (rot : ι → Bool) :
    IsAxisParallelRotatableRectPackingInBox w h x₀ y₀ W H x y rot =
      IsAxisParallelRectPackingInBox (fun i ↦ if rot i then h i else w i)
        (fun i ↦ if rot i then w i else h i) x₀ y₀ W H x y :=
  rfl

@[simp, grind =]
theorem isAxisParallelRotatableRectPackingInBox_iff {w h : ι → ℝ} {x₀ y₀ W H : ℝ}
    {x y : ι → ℝ} {rot : ι → Bool} :
    IsAxisParallelRotatableRectPackingInBox w h x₀ y₀ W H x y rot ↔
      IsAxisParallelRectPackingInBox (fun i ↦ if rot i then h i else w i)
        (fun i ↦ if rot i then w i else h i) x₀ y₀ W H x y :=
  Iff.rfl

/-- A family of dimensions `(w, h)` admits a rotatable axis-parallel rectangle packing in the
shifted box `[x₀, x₀ + W] × [y₀, y₀ + H]` if there exist corner coordinates `(x, y)` and
rotation flags `rot` forming such a packing. -/
@[expose] def HasAxisParallelRotatableRectPackingInBox (w h : ι → ℝ) (x₀ y₀ W H : ℝ) : Prop :=
  ∃ x y rot, IsAxisParallelRotatableRectPackingInBox w h x₀ y₀ W H x y rot

theorem hasAxisParallelRotatableRectPackingInBox_def (w h : ι → ℝ) (x₀ y₀ W H : ℝ) :
    HasAxisParallelRotatableRectPackingInBox w h x₀ y₀ W H =
      (∃ x y rot, IsAxisParallelRotatableRectPackingInBox w h x₀ y₀ W H x y rot) :=
  rfl

theorem hasAxisParallelRotatableRectPackingInBox_iff_exists {w h : ι → ℝ} {x₀ y₀ W H : ℝ} :
    HasAxisParallelRotatableRectPackingInBox w h x₀ y₀ W H ↔
      ∃ x y rot, IsAxisParallelRotatableRectPackingInBox w h x₀ y₀ W H x y rot :=
  Iff.rfl

/-- The width `W` of a shifted box packing is nonnegative. -/
theorem IsAxisParallelRectPackingInBox.nonneg_width {w h : ι → ℝ} {x₀ y₀ W H : ℝ}
    {x y : ι → ℝ} (hp : IsAxisParallelRectPackingInBox w h x₀ y₀ W H x y) : 0 ≤ W :=
  hp.1

/-- The height `H` of a shifted box packing is nonnegative. -/
theorem IsAxisParallelRectPackingInBox.nonneg_height {w h : ι → ℝ} {x₀ y₀ W H : ℝ}
    {x y : ι → ℝ} (hp : IsAxisParallelRectPackingInBox w h x₀ y₀ W H x y) : 0 ≤ H :=
  hp.2.1

/-- The width `W` of a rotatable shifted box packing is nonnegative. -/
theorem IsAxisParallelRotatableRectPackingInBox.nonneg_width {w h : ι → ℝ} {x₀ y₀ W H : ℝ}
    {x y : ι → ℝ} {rot : ι → Bool}
    (hp : IsAxisParallelRotatableRectPackingInBox w h x₀ y₀ W H x y rot) : 0 ≤ W :=
  hp.1

/-- The height `H` of a rotatable shifted box packing is nonnegative. -/
theorem IsAxisParallelRotatableRectPackingInBox.nonneg_height {w h : ι → ℝ} {x₀ y₀ W H : ℝ}
    {x y : ι → ℝ} {rot : ι → Bool}
    (hp : IsAxisParallelRotatableRectPackingInBox w h x₀ y₀ W H x y rot) : 0 ≤ H :=
  hp.2.1

/-- Fixed-orientation packings anchored at `(0, 0)` coincide with packings in `[0, W] × [0, H]`.
-/
theorem isAxisParallelRectPackingInBox_zero {w h : ι → ℝ} {W H : ℝ} {x y : ι → ℝ} :
    IsAxisParallelRectPackingInBox w h 0 0 W H x y ↔
      IsAxisParallelRectPacking w h W H x y := by
  simp [isAxisParallelRectPackingInBox_iff, isAxisParallelRectPacking_iff]

/-- Rotatable packings anchored at `(0, 0)` coincide with rotatable packings in
`[0, W] × [0, H]`. -/
theorem isAxisParallelRotatableRectPackingInBox_zero {w h : ι → ℝ} {W H : ℝ}
    {x y : ι → ℝ} {rot : ι → Bool} :
    IsAxisParallelRotatableRectPackingInBox w h 0 0 W H x y rot ↔
      IsAxisParallelRotatableRectPacking w h W H x y rot := by
  simp [isAxisParallelRotatableRectPackingInBox_iff, isAxisParallelRotatableRectPacking_iff,
    isAxisParallelRectPackingInBox_zero]

/-- Translation equivalence: `(x, y)` packs `(w, h)` in `[x₀, x₀ + W] × [y₀, y₀ + H]` if and only
if `(x - x₀, y - y₀)` packs `(w, h)` in `[0, W] × [0, H]`. -/
theorem isAxisParallelRectPackingInBox_iff_shift {w h : ι → ℝ} {x₀ y₀ W H : ℝ} {x y : ι → ℝ} :
    IsAxisParallelRectPackingInBox w h x₀ y₀ W H x y ↔
      IsAxisParallelRectPacking w h W H (fun i ↦ x i - x₀) (fun i ↦ y i - y₀) := by
  rw [isAxisParallelRectPackingInBox_iff, isAxisParallelRectPacking_iff]
  constructor
  · rintro ⟨hW, hH, hcont, hsep⟩
    refine ⟨hW, hH, fun i hi ↦ ?_, fun i j hij hi hj ↦ ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hcont i hi
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rcases hsep i j hij hi hj with h1 | h2 | h3 | h4
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · rintro ⟨hW, hH, hcont, hsep⟩
    refine ⟨hW, hH, fun i hi ↦ ?_, fun i j hij hi hj ↦ ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hcont i hi
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rcases hsep i j hij hi hj with h1 | h2 | h3 | h4
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact Or.inr (Or.inr (Or.inr (by linarith)))

/-- Forward translation equivalence: `(x + x₀, y + y₀)` packs `(w, h)` in
`[x₀, x₀ + W] × [y₀, y₀ + H]` if and only if `(x, y)` packs `(w, h)` in `[0, W] × [0, H]`. -/
theorem isAxisParallelRectPackingInBox_add_iff {w h : ι → ℝ} {x₀ y₀ W H : ℝ} {x y : ι → ℝ} :
    IsAxisParallelRectPackingInBox w h x₀ y₀ W H (fun i ↦ x i + x₀) (fun i ↦ y i + y₀) ↔
      IsAxisParallelRectPacking w h W H x y := by
  simpa [add_sub_cancel_right] using
    (isAxisParallelRectPackingInBox_iff_shift (w := w) (h := h) (x₀ := x₀) (y₀ := y₀)
      (W := W) (H := H) (x := fun i ↦ x i + x₀) (y := fun i ↦ y i + y₀))

/-- Translation equivalence for rotatable packings in shifted boxes. -/
theorem isAxisParallelRotatableRectPackingInBox_iff_shift {w h : ι → ℝ} {x₀ y₀ W H : ℝ}
    {x y : ι → ℝ} {rot : ι → Bool} :
    IsAxisParallelRotatableRectPackingInBox w h x₀ y₀ W H x y rot ↔
      IsAxisParallelRotatableRectPacking w h W H
        (fun i ↦ x i - x₀) (fun i ↦ y i - y₀) rot := by
  rw [isAxisParallelRotatableRectPackingInBox_iff, isAxisParallelRotatableRectPacking_iff,
    isAxisParallelRectPackingInBox_iff_shift]

/-- Forward translation equivalence for rotatable packings in shifted boxes. -/
theorem isAxisParallelRotatableRectPackingInBox_add_iff {w h : ι → ℝ} {x₀ y₀ W H : ℝ}
    {x y : ι → ℝ} {rot : ι → Bool} :
    IsAxisParallelRotatableRectPackingInBox w h x₀ y₀ W H
        (fun i ↦ x i + x₀) (fun i ↦ y i + y₀) rot ↔
      IsAxisParallelRotatableRectPacking w h W H x y rot := by
  rw [isAxisParallelRotatableRectPackingInBox_iff, isAxisParallelRotatableRectPacking_iff,
    isAxisParallelRectPackingInBox_add_iff]

/-- Existence of a fixed-orientation packing in `[x₀, x₀ + W] × [y₀, y₀ + H]` is equivalent to
existence of a fixed-orientation packing in `[0, W] × [0, H]`. -/
@[simp, grind =]
theorem hasAxisParallelRectPackingInBox_iff {w h : ι → ℝ} {x₀ y₀ W H : ℝ} :
    HasAxisParallelRectPackingInBox w h x₀ y₀ W H ↔ HasAxisParallelRectPacking w h W H := by
  rw [hasAxisParallelRectPackingInBox_iff_exists, hasAxisParallelRectPacking_iff]
  constructor
  · rintro ⟨x, y, hxy⟩
    exact ⟨fun i ↦ x i - x₀, fun i ↦ y i - y₀, isAxisParallelRectPackingInBox_iff_shift.mp hxy⟩
  · rintro ⟨x, y, hxy⟩
    exact ⟨fun i ↦ x i + x₀, fun i ↦ y i + y₀, isAxisParallelRectPackingInBox_add_iff.mpr hxy⟩

/-- Existence of a rotatable packing in `[x₀, x₀ + W] × [y₀, y₀ + H]` is equivalent to existence
of a rotatable packing in `[0, W] × [0, H]`. -/
@[simp, grind =]
theorem hasAxisParallelRotatableRectPackingInBox_iff {w h : ι → ℝ} {x₀ y₀ W H : ℝ} :
    HasAxisParallelRotatableRectPackingInBox w h x₀ y₀ W H ↔
      HasAxisParallelRotatableRectPacking w h W H := by
  rw [hasAxisParallelRotatableRectPackingInBox_iff_exists,
    hasAxisParallelRotatableRectPacking_iff]
  constructor
  · rintro ⟨x, y, rot, hxy⟩
    exact ⟨fun i ↦ x i - x₀, fun i ↦ y i - y₀, rot,
      isAxisParallelRotatableRectPackingInBox_iff_shift.mp hxy⟩
  · rintro ⟨x, y, rot, hxy⟩
    exact ⟨fun i ↦ x i + x₀, fun i ↦ y i + y₀, rot,
      isAxisParallelRotatableRectPackingInBox_add_iff.mpr hxy⟩

/-- For `0 ≤ W` and `0 ≤ H`, a fixed-orientation packing in `[x₀, x₀ + W] × [y₀, y₀ + H]` is
equivalent to closed-rectangle containment in `[x₀, x₀ + W] × [y₀, y₀ + H]` together with
pairwise disjointness of the open interiors of active rectangles. -/
theorem isAxisParallelRectPackingInBox_iff_Icc_disjoint_Ioo {w h : ι → ℝ}
    {x₀ y₀ W H : ℝ} {x y : ι → ℝ} (hW : 0 ≤ W) (hH : 0 ≤ H) :
    IsAxisParallelRectPackingInBox w h x₀ y₀ W H x y ↔
      (∀ i, 0 < w i ∧ 0 < h i →
        Set.Icc (x i) (x i + w i) ×ˢ Set.Icc (y i) (y i + h i) ⊆
          Set.Icc x₀ (x₀ + W) ×ˢ Set.Icc y₀ (y₀ + H)) ∧
      (∀ i j, i ≠ j → 0 < w i ∧ 0 < h i → 0 < w j ∧ 0 < h j →
        Disjoint (Set.Ioo (x i) (x i + w i) ×ˢ Set.Ioo (y i) (y i + h i))
          (Set.Ioo (x j) (x j + w j) ×ˢ Set.Ioo (y j) (y j + h j))) := by
  rw [isAxisParallelRectPackingInBox_iff_shift,
    isAxisParallelRectPacking_iff_Icc_disjoint_Ioo hW hH]
  constructor
  · rintro ⟨hcont, hdisj⟩
    refine ⟨fun i hi p hp ↦ ?_, fun i j hij hi hj ↦ ?_⟩
    · have hp' : (p.1 - x₀, p.2 - y₀) ∈
          Set.Icc (x i - x₀) (x i - x₀ + w i) ×ˢ Set.Icc (y i - y₀) (y i - y₀ + h i) :=
        ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
         ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
      have hbox := hcont i hi hp'
      exact ⟨⟨by linarith [hbox.1.1], by linarith [hbox.1.2]⟩,
        ⟨by linarith [hbox.2.1], by linarith [hbox.2.2]⟩⟩
    · rw [Set.disjoint_left]
      rintro ⟨u, v⟩ hu hv
      have hu' : (u - x₀, v - y₀) ∈
          Set.Ioo (x i - x₀) (x i - x₀ + w i) ×ˢ Set.Ioo (y i - y₀) (y i - y₀ + h i) :=
        ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩,
         ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩⟩
      have hv' : (u - x₀, v - y₀) ∈
          Set.Ioo (x j - x₀) (x j - x₀ + w j) ×ˢ Set.Ioo (y j - y₀) (y j - y₀ + h j) :=
        ⟨⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩,
         ⟨by linarith [hv.2.1], by linarith [hv.2.2]⟩⟩
      exact Set.disjoint_left.mp (hdisj i j hij hi hj) hu' hv'
  · rintro ⟨hcont, hdisj⟩
    refine ⟨fun i hi p hp ↦ ?_, fun i j hij hi hj ↦ ?_⟩
    · have hp' : (p.1 + x₀, p.2 + y₀) ∈
          Set.Icc (x i) (x i + w i) ×ˢ Set.Icc (y i) (y i + h i) :=
        ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
         ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
      have hbox := hcont i hi hp'
      exact ⟨⟨by linarith [hbox.1.1], by linarith [hbox.1.2]⟩,
        ⟨by linarith [hbox.2.1], by linarith [hbox.2.2]⟩⟩
    · rw [Set.disjoint_left]
      rintro ⟨u, v⟩ hu hv
      have hu' : (u + x₀, v + y₀) ∈ Set.Ioo (x i) (x i + w i) ×ˢ Set.Ioo (y i) (y i + h i) :=
        ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩,
         ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩⟩
      have hv' : (u + x₀, v + y₀) ∈ Set.Ioo (x j) (x j + w j) ×ˢ Set.Ioo (y j) (y j + h j) :=
        ⟨⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩,
         ⟨by linarith [hv.2.1], by linarith [hv.2.2]⟩⟩
      exact Set.disjoint_left.mp (hdisj i j hij hi hj) hu' hv'

/-- For `0 ≤ W` and `0 ≤ H`, a rotatable packing in `[x₀, x₀ + W] × [y₀, y₀ + H]` is equivalent
to closed-rectangle containment of the oriented rectangles in `[x₀, x₀ + W] × [y₀, y₀ + H]`
together with pairwise disjointness of the open interiors of active rectangles. -/
theorem isAxisParallelRotatableRectPackingInBox_iff_Icc_disjoint_Ioo {w h : ι → ℝ}
    {x₀ y₀ W H : ℝ} {x y : ι → ℝ} {rot : ι → Bool} (hW : 0 ≤ W) (hH : 0 ≤ H) :
    IsAxisParallelRotatableRectPackingInBox w h x₀ y₀ W H x y rot ↔
      (∀ i, 0 < w i ∧ 0 < h i →
        Set.Icc (x i) (x i + if rot i then h i else w i) ×ˢ
            Set.Icc (y i) (y i + if rot i then w i else h i) ⊆
          Set.Icc x₀ (x₀ + W) ×ˢ Set.Icc y₀ (y₀ + H)) ∧
      (∀ i j, i ≠ j → 0 < w i ∧ 0 < h i → 0 < w j ∧ 0 < h j →
        Disjoint
          (Set.Ioo (x i) (x i + if rot i then h i else w i) ×ˢ
            Set.Ioo (y i) (y i + if rot i then w i else h i))
          (Set.Ioo (x j) (x j + if rot j then h j else w j) ×ˢ
            Set.Ioo (y j) (y j + if rot j then w j else h j))) := by
  have hpos_iff : ∀ i,
      (0 < (if rot i then h i else w i) ∧ 0 < (if rot i then w i else h i)) ↔
        (0 < w i ∧ 0 < h i) := fun i ↦ by cases rot i <;> simp [and_comm]
  rw [isAxisParallelRotatableRectPackingInBox_iff,
    isAxisParallelRectPackingInBox_iff_Icc_disjoint_Ioo hW hH]
  constructor
  · rintro ⟨hcont, hdisj⟩
    exact ⟨fun i hi ↦ hcont i ((hpos_iff i).mpr hi),
      fun i j hij hi hj ↦ hdisj i j hij ((hpos_iff i).mpr hi) ((hpos_iff j).mpr hj)⟩
  · rintro ⟨hcont, hdisj⟩
    exact ⟨fun i hi ↦ hcont i ((hpos_iff i).mp hi),
      fun i j hij hi hj ↦ hdisj i j hij ((hpos_iff i).mp hi) ((hpos_iff j).mp hj)⟩

private lemma box_subset_endpoints {x₀ y₀ W H x₁ y₁ W₁ H₁ : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hsub : Set.Icc x₀ (x₀ + W) ×ˢ Set.Icc y₀ (y₀ + H) ⊆
      Set.Icc x₁ (x₁ + W₁) ×ˢ Set.Icc y₁ (y₁ + H₁)) :
    x₁ ≤ x₀ ∧ x₀ + W ≤ x₁ + W₁ ∧ y₁ ≤ y₀ ∧ y₀ + H ≤ y₁ + H₁ ∧ 0 ≤ W₁ ∧ 0 ≤ H₁ := by
  have hlo := hsub (show (x₀, y₀) ∈ Set.Icc x₀ (x₀ + W) ×ˢ Set.Icc y₀ (y₀ + H) from
    ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩)
  have hhi := hsub (show (x₀ + W, y₀ + H) ∈ Set.Icc x₀ (x₀ + W) ×ˢ Set.Icc y₀ (y₀ + H) from
    ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩)
  exact ⟨hlo.1.1, hhi.1.2, hlo.2.1, hhi.2.2, by linarith [hlo.1.1, hhi.1.2],
    by linarith [hlo.2.1, hhi.2.2]⟩

/-- Enlarging a shifted box to any containing box preserves a fixed-orientation rectangle packing.
-/
theorem IsAxisParallelRectPackingInBox.mono_subbox {w h : ι → ℝ}
    {x₀ y₀ W H x₁ y₁ W₁ H₁ : ℝ} {x y : ι → ℝ}
    (hp : IsAxisParallelRectPackingInBox w h x₀ y₀ W H x y)
    (hsub : Set.Icc x₀ (x₀ + W) ×ˢ Set.Icc y₀ (y₀ + H) ⊆
      Set.Icc x₁ (x₁ + W₁) ×ˢ Set.Icc y₁ (y₁ + H₁)) :
    IsAxisParallelRectPackingInBox w h x₁ y₁ W₁ H₁ x y := by
  obtain ⟨hx₁, hx₂, hy₁, hy₂, hW₁, hH₁⟩ :=
    box_subset_endpoints hp.nonneg_width hp.nonneg_height hsub
  obtain ⟨_, _, hcont, hsep⟩ := isAxisParallelRectPackingInBox_iff.mp hp
  refine isAxisParallelRectPackingInBox_iff.mpr ⟨hW₁, hH₁, fun i hi ↦ ?_, hsep⟩
  obtain ⟨h1, h2, h3, h4⟩ := hcont i hi
  exact ⟨hx₁.trans h1, h2.trans hx₂, hy₁.trans h3, h4.trans hy₂⟩

/-- Enlarging a shifted box to any containing box preserves feasibility of a fixed-orientation
packing. -/
theorem HasAxisParallelRectPackingInBox.mono_subbox {w h : ι → ℝ}
    {x₀ y₀ W H x₁ y₁ W₁ H₁ : ℝ}
    (hp : HasAxisParallelRectPackingInBox w h x₀ y₀ W H)
    (hsub : Set.Icc x₀ (x₀ + W) ×ˢ Set.Icc y₀ (y₀ + H) ⊆
      Set.Icc x₁ (x₁ + W₁) ×ˢ Set.Icc y₁ (y₁ + H₁)) :
    HasAxisParallelRectPackingInBox w h x₁ y₁ W₁ H₁ :=
  let ⟨x, y, hxy⟩ := hp; ⟨x, y, hxy.mono_subbox hsub⟩

/-- Enlarging a shifted box to any containing box preserves a rotatable rectangle packing. -/
theorem IsAxisParallelRotatableRectPackingInBox.mono_subbox {w h : ι → ℝ}
    {x₀ y₀ W H x₁ y₁ W₁ H₁ : ℝ} {x y : ι → ℝ} {rot : ι → Bool}
    (hp : IsAxisParallelRotatableRectPackingInBox w h x₀ y₀ W H x y rot)
    (hsub : Set.Icc x₀ (x₀ + W) ×ˢ Set.Icc y₀ (y₀ + H) ⊆
      Set.Icc x₁ (x₁ + W₁) ×ˢ Set.Icc y₁ (y₁ + H₁)) :
    IsAxisParallelRotatableRectPackingInBox w h x₁ y₁ W₁ H₁ x y rot :=
  IsAxisParallelRectPackingInBox.mono_subbox hp hsub

/-- Enlarging a shifted box to any containing box preserves feasibility of a rotatable packing. -/
theorem HasAxisParallelRotatableRectPackingInBox.mono_subbox {w h : ι → ℝ}
    {x₀ y₀ W H x₁ y₁ W₁ H₁ : ℝ}
    (hp : HasAxisParallelRotatableRectPackingInBox w h x₀ y₀ W H)
    (hsub : Set.Icc x₀ (x₀ + W) ×ˢ Set.Icc y₀ (y₀ + H) ⊆
      Set.Icc x₁ (x₁ + W₁) ×ˢ Set.Icc y₁ (y₁ + H₁)) :
    HasAxisParallelRotatableRectPackingInBox w h x₁ y₁ W₁ H₁ :=
  let ⟨x, y, rot, hxy⟩ := hp; ⟨x, y, rot, hxy.mono_subbox hsub⟩

private lemma IsAxisParallelRectPackingInBox.to_rectPacking {w h : ι → ℝ}
    {x₀ y₀ W H W₁ H₁ : ℝ} {x y : ι → ℝ}
    (hp : IsAxisParallelRectPackingInBox w h x₀ y₀ W H x y)
    (hsub : Set.Icc x₀ (x₀ + W) ×ˢ Set.Icc y₀ (y₀ + H) ⊆ Set.Icc 0 W₁ ×ˢ Set.Icc 0 H₁) :
    IsAxisParallelRectPacking w h W₁ H₁ x y :=
  isAxisParallelRectPackingInBox_zero.mp (hp.mono_subbox (by simpa using hsub))

end BoxPackings

/-! ### Two-region composition and empty-box replacement -/

section RegionComposition

variable {ι κ : Type*}

private lemma isAxisParallelRectPacking_emptyBox_replace_inBox
    {w₁ h₁ : ι → ℝ} {w₂ h₂ : κ → ℝ} {W H xE yE wE hE : ℝ}
    {x₁ y₁ : ι → ℝ} {x₂ y₂ : κ → ℝ}
    (hp₁ : IsAxisParallelRectPacking w₁ h₁ W H x₁ y₁)
    (hp₂ : IsAxisParallelRectPackingInBox w₂ h₂ xE yE wE hE x₂ y₂)
    (hE_sub : Set.Icc xE (xE + wE) ×ˢ Set.Icc yE (yE + hE) ⊆ Set.Icc 0 W ×ˢ Set.Icc 0 H)
    (hdisj : ∀ i, 0 < w₁ i ∧ 0 < h₁ i →
      Disjoint (Set.Ioo (x₁ i) (x₁ i + w₁ i) ×ˢ Set.Ioo (y₁ i) (y₁ i + h₁ i))
        (Set.Ioo xE (xE + wE) ×ˢ Set.Ioo yE (yE + hE))) :
    IsAxisParallelRectPacking (Sum.elim w₁ w₂) (Sum.elim h₁ h₂) W H
      (Sum.elim x₁ x₂) (Sum.elim y₁ y₂) := by
  have hW : 0 ≤ W := hp₁.nonneg_width
  have hH : 0 ≤ H := hp₁.nonneg_height
  obtain ⟨hcont₁, hdisj₁⟩ := (isAxisParallelRectPacking_iff_Icc_disjoint_Ioo hW hH).mp hp₁
  obtain ⟨hcont₂, hdisj₂⟩ :=
    (isAxisParallelRectPackingInBox_iff_Icc_disjoint_Ioo hp₂.nonneg_width hp₂.nonneg_height).mp hp₂
  rw [isAxisParallelRectPacking_iff_Icc_disjoint_Ioo hW hH]
  refine ⟨fun p hp ↦ ?_, fun p q hpq hp hq ↦ ?_⟩
  · cases p with
    | inl i => exact hcont₁ i hp
    | inr j => exact (hcont₂ j hp).trans hE_sub
  · have hopen_sub : ∀ j, 0 < w₂ j ∧ 0 < h₂ j →
        Set.Ioo (x₂ j) (x₂ j + w₂ j) ×ˢ Set.Ioo (y₂ j) (y₂ j + h₂ j) ⊆
          Set.Ioo xE (xE + wE) ×ˢ Set.Ioo yE (yE + hE) := fun j hj ↦ by
      obtain ⟨_, _, hbox₂, _⟩ := isAxisParallelRectPackingInBox_iff.mp hp₂
      obtain ⟨hx0, hxW, hy0, hyH⟩ := hbox₂ j hj
      rintro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
      exact ⟨⟨hx0.trans_lt hu1, hu2.trans_le hxW⟩, ⟨hy0.trans_lt hv1, hv2.trans_le hyH⟩⟩
    cases p with
    | inl i =>
      cases q with
      | inl i' => exact hdisj₁ i i' (fun h ↦ hpq (congrArg Sum.inl h)) hp hq
      | inr j => exact (hdisj i hp).mono_right (hopen_sub j hq)
    | inr j =>
      cases q with
      | inl i => exact ((hdisj i hq).mono_right (hopen_sub j hp)).symm
      | inr j' => exact hdisj₂ j j' (fun h ↦ hpq (congrArg Sum.inr h)) hp hq

/-- Empty-box replacement for fixed-orientation packings: given a packing `(x₁, y₁)` of `ι` in
`[0, W] × [0, H]`, an interior-disjoint empty sub-box `E = [xE, xE + wE] × [yE, yE + hE]`, and a
packing `(x₂, y₂)` of `κ` in `[0, wE] × [0, hE]`, shifting `(x₂, y₂)` by `(xE, yE)` yields a
packing of `ι ⊕ κ` in `[0, W] × [0, H]` preserving `(x₁, y₁)` on `ι`. -/
theorem isAxisParallelRectPacking_emptyBox_replace
    {w₁ h₁ : ι → ℝ} {w₂ h₂ : κ → ℝ} {W H xE yE wE hE : ℝ}
    {x₁ y₁ : ι → ℝ} {x₂ y₂ : κ → ℝ}
    (hp₁ : IsAxisParallelRectPacking w₁ h₁ W H x₁ y₁)
    (hp₂ : IsAxisParallelRectPacking w₂ h₂ wE hE x₂ y₂)
    (hE_sub : Set.Icc xE (xE + wE) ×ˢ Set.Icc yE (yE + hE) ⊆ Set.Icc 0 W ×ˢ Set.Icc 0 H)
    (hdisj : ∀ i, 0 < w₁ i ∧ 0 < h₁ i →
      Disjoint (Set.Ioo (x₁ i) (x₁ i + w₁ i) ×ˢ Set.Ioo (y₁ i) (y₁ i + h₁ i))
        (Set.Ioo xE (xE + wE) ×ˢ Set.Ioo yE (yE + hE))) :
    IsAxisParallelRectPacking (Sum.elim w₁ w₂) (Sum.elim h₁ h₂) W H
      (Sum.elim x₁ (fun j ↦ x₂ j + xE)) (Sum.elim y₁ (fun j ↦ y₂ j + yE)) :=
  isAxisParallelRectPacking_emptyBox_replace_inBox hp₁
    (isAxisParallelRectPackingInBox_add_iff.mpr hp₂) hE_sub hdisj

/-- Existence form of empty-box replacement for fixed-orientation packings: produces coordinates
`(x₂, y₂)` for `κ` inside `E` such that `Sum.elim x₁ x₂` and `Sum.elim y₁ y₂` pack `ι ⊕ κ` in
`[0, W] × [0, H]`. -/
theorem hasAxisParallelRectPacking_emptyBox_replace
    {w₁ h₁ : ι → ℝ} {w₂ h₂ : κ → ℝ} {W H xE yE wE hE : ℝ} {x₁ y₁ : ι → ℝ}
    (hp₁ : IsAxisParallelRectPacking w₁ h₁ W H x₁ y₁)
    (hE_sub : Set.Icc xE (xE + wE) ×ˢ Set.Icc yE (yE + hE) ⊆ Set.Icc 0 W ×ˢ Set.Icc 0 H)
    (hdisj : ∀ i, 0 < w₁ i ∧ 0 < h₁ i →
      Disjoint (Set.Ioo (x₁ i) (x₁ i + w₁ i) ×ˢ Set.Ioo (y₁ i) (y₁ i + h₁ i))
        (Set.Ioo xE (xE + wE) ×ˢ Set.Ioo yE (yE + hE)))
    (hp₂ : HasAxisParallelRectPacking w₂ h₂ wE hE) :
    ∃ x₂ y₂,
      IsAxisParallelRectPacking (Sum.elim w₁ w₂) (Sum.elim h₁ h₂) W H
        (Sum.elim x₁ x₂) (Sum.elim y₁ y₂) ∧
      IsAxisParallelRectPackingInBox w₂ h₂ xE yE wE hE x₂ y₂ := by
  obtain ⟨x₂, y₂, hxy₂⟩ := hp₂
  exact ⟨fun j ↦ x₂ j + xE, fun j ↦ y₂ j + yE,
    isAxisParallelRectPacking_emptyBox_replace hp₁ hxy₂ hE_sub hdisj,
    isAxisParallelRectPackingInBox_add_iff.mpr hxy₂⟩

private lemma sum_elim_oriented_width {w₁ h₁ : ι → ℝ} {w₂ h₂ : κ → ℝ}
    (rot₁ : ι → Bool) (rot₂ : κ → Bool) :
    (fun p ↦ if Sum.elim rot₁ rot₂ p then Sum.elim h₁ h₂ p else Sum.elim w₁ w₂ p) =
      Sum.elim (fun i ↦ if rot₁ i then h₁ i else w₁ i)
        (fun j ↦ if rot₂ j then h₂ j else w₂ j) := by
  ext p; cases p <;> rfl

private lemma sum_elim_oriented_height {w₁ h₁ : ι → ℝ} {w₂ h₂ : κ → ℝ}
    (rot₁ : ι → Bool) (rot₂ : κ → Bool) :
    (fun p ↦ if Sum.elim rot₁ rot₂ p then Sum.elim w₁ w₂ p else Sum.elim h₁ h₂ p) =
      Sum.elim (fun i ↦ if rot₁ i then w₁ i else h₁ i)
        (fun j ↦ if rot₂ j then w₂ j else h₂ j) := by
  ext p; cases p <;> rfl

private lemma isAxisParallelRotatableRectPacking_emptyBox_replace_inBox
    {w₁ h₁ : ι → ℝ} {w₂ h₂ : κ → ℝ} {W H xE yE wE hE : ℝ}
    {x₁ y₁ : ι → ℝ} {rot₁ : ι → Bool} {x₂ y₂ : κ → ℝ} {rot₂ : κ → Bool}
    (hp₁ : IsAxisParallelRotatableRectPacking w₁ h₁ W H x₁ y₁ rot₁)
    (hp₂ : IsAxisParallelRotatableRectPackingInBox w₂ h₂ xE yE wE hE x₂ y₂ rot₂)
    (hE_sub : Set.Icc xE (xE + wE) ×ˢ Set.Icc yE (yE + hE) ⊆ Set.Icc 0 W ×ˢ Set.Icc 0 H)
    (hdisj : ∀ i, 0 < w₁ i ∧ 0 < h₁ i →
      Disjoint
        (Set.Ioo (x₁ i) (x₁ i + if rot₁ i then h₁ i else w₁ i) ×ˢ
          Set.Ioo (y₁ i) (y₁ i + if rot₁ i then w₁ i else h₁ i))
        (Set.Ioo xE (xE + wE) ×ˢ Set.Ioo yE (yE + hE))) :
    IsAxisParallelRotatableRectPacking (Sum.elim w₁ w₂) (Sum.elim h₁ h₂) W H
      (Sum.elim x₁ x₂) (Sum.elim y₁ y₂) (Sum.elim rot₁ rot₂) := by
  rw [isAxisParallelRotatableRectPacking_iff, sum_elim_oriented_width, sum_elim_oriented_height]
  refine isAxisParallelRectPacking_emptyBox_replace_inBox
    (isAxisParallelRotatableRectPacking_iff.mp hp₁)
    (isAxisParallelRotatableRectPackingInBox_iff.mp hp₂) hE_sub fun i hi ↦ ?_
  have hi' : 0 < w₁ i ∧ 0 < h₁ i := by cases h : rot₁ i <;> simp_all
  exact hdisj i hi'

/-- Empty-box replacement for rotatable rectangle packings: given a rotatable packing
`(x₁, y₁, rot₁)` of `ι` in `[0, W] × [0, H]`, an interior-disjoint empty sub-box
`E = [xE, xE + wE] × [yE, yE + hE]`, and a rotatable packing `(x₂, y₂, rot₂)` of `κ` in
`[0, wE] × [0, hE]`, shifting `(x₂, y₂)` by `(xE, yE)` yields a rotatable packing of `ι ⊕ κ` in
`[0, W] × [0, H]` preserving `(x₁, y₁, rot₁)` on `ι`. -/
theorem isAxisParallelRotatableRectPacking_emptyBox_replace
    {w₁ h₁ : ι → ℝ} {w₂ h₂ : κ → ℝ} {W H xE yE wE hE : ℝ}
    {x₁ y₁ : ι → ℝ} {rot₁ : ι → Bool} {x₂ y₂ : κ → ℝ} {rot₂ : κ → Bool}
    (hp₁ : IsAxisParallelRotatableRectPacking w₁ h₁ W H x₁ y₁ rot₁)
    (hp₂ : IsAxisParallelRotatableRectPacking w₂ h₂ wE hE x₂ y₂ rot₂)
    (hE_sub : Set.Icc xE (xE + wE) ×ˢ Set.Icc yE (yE + hE) ⊆ Set.Icc 0 W ×ˢ Set.Icc 0 H)
    (hdisj : ∀ i, 0 < w₁ i ∧ 0 < h₁ i →
      Disjoint
        (Set.Ioo (x₁ i) (x₁ i + if rot₁ i then h₁ i else w₁ i) ×ˢ
          Set.Ioo (y₁ i) (y₁ i + if rot₁ i then w₁ i else h₁ i))
        (Set.Ioo xE (xE + wE) ×ˢ Set.Ioo yE (yE + hE))) :
    IsAxisParallelRotatableRectPacking (Sum.elim w₁ w₂) (Sum.elim h₁ h₂) W H
      (Sum.elim x₁ (fun j ↦ x₂ j + xE)) (Sum.elim y₁ (fun j ↦ y₂ j + yE))
      (Sum.elim rot₁ rot₂) :=
  isAxisParallelRotatableRectPacking_emptyBox_replace_inBox hp₁
    (isAxisParallelRotatableRectPackingInBox_add_iff.mpr hp₂) hE_sub hdisj

/-- Existence form of empty-box replacement for rotatable packings: produces `(x₂, y₂, rot₂)` for
`κ` inside `E` such that `Sum.elim x₁ x₂`, `Sum.elim y₁ y₂`, `Sum.elim rot₁ rot₂` pack `ι ⊕ κ`
in `[0, W] × [0, H]`. -/
theorem hasAxisParallelRotatableRectPacking_emptyBox_replace
    {w₁ h₁ : ι → ℝ} {w₂ h₂ : κ → ℝ} {W H xE yE wE hE : ℝ}
    {x₁ y₁ : ι → ℝ} {rot₁ : ι → Bool}
    (hp₁ : IsAxisParallelRotatableRectPacking w₁ h₁ W H x₁ y₁ rot₁)
    (hE_sub : Set.Icc xE (xE + wE) ×ˢ Set.Icc yE (yE + hE) ⊆ Set.Icc 0 W ×ˢ Set.Icc 0 H)
    (hdisj : ∀ i, 0 < w₁ i ∧ 0 < h₁ i →
      Disjoint
        (Set.Ioo (x₁ i) (x₁ i + if rot₁ i then h₁ i else w₁ i) ×ˢ
          Set.Ioo (y₁ i) (y₁ i + if rot₁ i then w₁ i else h₁ i))
        (Set.Ioo xE (xE + wE) ×ˢ Set.Ioo yE (yE + hE)))
    (hp₂ : HasAxisParallelRotatableRectPacking w₂ h₂ wE hE) :
    ∃ x₂ y₂ rot₂,
      IsAxisParallelRotatableRectPacking (Sum.elim w₁ w₂) (Sum.elim h₁ h₂) W H
        (Sum.elim x₁ x₂) (Sum.elim y₁ y₂) (Sum.elim rot₁ rot₂) ∧
      IsAxisParallelRotatableRectPackingInBox w₂ h₂ xE yE wE hE x₂ y₂ rot₂ := by
  obtain ⟨x₂, y₂, rot₂, hxy₂⟩ := hp₂
  exact ⟨fun j ↦ x₂ j + xE, fun j ↦ y₂ j + yE, rot₂,
    isAxisParallelRotatableRectPacking_emptyBox_replace hp₁ hxy₂ hE_sub hdisj,
    isAxisParallelRotatableRectPackingInBox_add_iff.mpr hxy₂⟩

/-- Two-region composition for fixed-orientation packings: given packings in two interior-disjoint
sub-boxes `B₁, B₂ ⊆ [0, W] × [0, H]`, combining their coordinates by `Sum.elim` yields a packing
of `ι ⊕ κ` in `[0, W] × [0, H]`. -/
theorem isAxisParallelRectPacking_sum_of_disjoint_boxes
    {w₁ h₁ : ι → ℝ} {w₂ h₂ : κ → ℝ} {W H x₁ y₁ W₁ H₁ x₂ y₂ W₂ H₂ : ℝ}
    {px₁ py₁ : ι → ℝ} {px₂ py₂ : κ → ℝ}
    (hp₁ : IsAxisParallelRectPackingInBox w₁ h₁ x₁ y₁ W₁ H₁ px₁ py₁)
    (hp₂ : IsAxisParallelRectPackingInBox w₂ h₂ x₂ y₂ W₂ H₂ px₂ py₂)
    (hB₁ : Set.Icc x₁ (x₁ + W₁) ×ˢ Set.Icc y₁ (y₁ + H₁) ⊆ Set.Icc 0 W ×ˢ Set.Icc 0 H)
    (hB₂ : Set.Icc x₂ (x₂ + W₂) ×ˢ Set.Icc y₂ (y₂ + H₂) ⊆ Set.Icc 0 W ×ˢ Set.Icc 0 H)
    (hdisj : Disjoint (Set.Ioo x₁ (x₁ + W₁) ×ˢ Set.Ioo y₁ (y₁ + H₁))
      (Set.Ioo x₂ (x₂ + W₂) ×ˢ Set.Ioo y₂ (y₂ + H₂))) :
    IsAxisParallelRectPacking (Sum.elim w₁ w₂) (Sum.elim h₁ h₂) W H
      (Sum.elim px₁ px₂) (Sum.elim py₁ py₂) := by
  refine isAxisParallelRectPacking_emptyBox_replace_inBox (hp₁.to_rectPacking hB₁) hp₂ hB₂
    fun i hi ↦ hdisj.mono_left ?_
  obtain ⟨_, _, hbox, _⟩ := isAxisParallelRectPackingInBox_iff.mp hp₁
  obtain ⟨hx0, hxW, hy0, hyH⟩ := hbox i hi
  rintro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  exact ⟨⟨hx0.trans_lt hu1, hu2.trans_le hxW⟩, ⟨hy0.trans_lt hv1, hv2.trans_le hyH⟩⟩

/-- Existence form of two-region composition for fixed-orientation packings: packs `ι ⊕ κ` in
`[0, W] × [0, H]` via `Sum.elim` with the restrictions to `ι` and `κ` packed inside `B₁` and `B₂`.
-/
theorem hasAxisParallelRectPacking_sum_of_disjoint_boxes
    {w₁ h₁ : ι → ℝ} {w₂ h₂ : κ → ℝ} {W H x₁ y₁ W₁ H₁ x₂ y₂ W₂ H₂ : ℝ}
    (hB₁ : Set.Icc x₁ (x₁ + W₁) ×ˢ Set.Icc y₁ (y₁ + H₁) ⊆ Set.Icc 0 W ×ˢ Set.Icc 0 H)
    (hB₂ : Set.Icc x₂ (x₂ + W₂) ×ˢ Set.Icc y₂ (y₂ + H₂) ⊆ Set.Icc 0 W ×ˢ Set.Icc 0 H)
    (hdisj : Disjoint (Set.Ioo x₁ (x₁ + W₁) ×ˢ Set.Ioo y₁ (y₁ + H₁))
      (Set.Ioo x₂ (x₂ + W₂) ×ˢ Set.Ioo y₂ (y₂ + H₂)))
    (hp₁ : HasAxisParallelRectPacking w₁ h₁ W₁ H₁)
    (hp₂ : HasAxisParallelRectPacking w₂ h₂ W₂ H₂) :
    ∃ px₁ py₁ px₂ py₂,
      IsAxisParallelRectPacking (Sum.elim w₁ w₂) (Sum.elim h₁ h₂) W H
        (Sum.elim px₁ px₂) (Sum.elim py₁ py₂) ∧
      IsAxisParallelRectPackingInBox w₁ h₁ x₁ y₁ W₁ H₁ px₁ py₁ ∧
      IsAxisParallelRectPackingInBox w₂ h₂ x₂ y₂ W₂ H₂ px₂ py₂ := by
  obtain ⟨px₁, py₁, hxy₁⟩ := hasAxisParallelRectPackingInBox_iff.mpr hp₁
  obtain ⟨px₂, py₂, hxy₂⟩ := hasAxisParallelRectPackingInBox_iff.mpr hp₂
  exact ⟨px₁, py₁, px₂, py₂,
    isAxisParallelRectPacking_sum_of_disjoint_boxes hxy₁ hxy₂ hB₁ hB₂ hdisj, hxy₁, hxy₂⟩

/-- Two-region composition for rotatable packings: given rotatable packings in two
interior-disjoint sub-boxes `B₁, B₂ ⊆ [0, W] × [0, H]`, combining their placements by `Sum.elim`
yields a rotatable packing of `ι ⊕ κ` in `[0, W] × [0, H]`. -/
theorem isAxisParallelRotatableRectPacking_sum_of_disjoint_boxes
    {w₁ h₁ : ι → ℝ} {w₂ h₂ : κ → ℝ} {W H x₁ y₁ W₁ H₁ x₂ y₂ W₂ H₂ : ℝ}
    {px₁ py₁ : ι → ℝ} {rot₁ : ι → Bool} {px₂ py₂ : κ → ℝ} {rot₂ : κ → Bool}
    (hp₁ : IsAxisParallelRotatableRectPackingInBox w₁ h₁ x₁ y₁ W₁ H₁ px₁ py₁ rot₁)
    (hp₂ : IsAxisParallelRotatableRectPackingInBox w₂ h₂ x₂ y₂ W₂ H₂ px₂ py₂ rot₂)
    (hB₁ : Set.Icc x₁ (x₁ + W₁) ×ˢ Set.Icc y₁ (y₁ + H₁) ⊆ Set.Icc 0 W ×ˢ Set.Icc 0 H)
    (hB₂ : Set.Icc x₂ (x₂ + W₂) ×ˢ Set.Icc y₂ (y₂ + H₂) ⊆ Set.Icc 0 W ×ˢ Set.Icc 0 H)
    (hdisj : Disjoint (Set.Ioo x₁ (x₁ + W₁) ×ˢ Set.Ioo y₁ (y₁ + H₁))
      (Set.Ioo x₂ (x₂ + W₂) ×ˢ Set.Ioo y₂ (y₂ + H₂))) :
    IsAxisParallelRotatableRectPacking (Sum.elim w₁ w₂) (Sum.elim h₁ h₂) W H
      (Sum.elim px₁ px₂) (Sum.elim py₁ py₂) (Sum.elim rot₁ rot₂) := by
  rw [isAxisParallelRotatableRectPacking_iff, sum_elim_oriented_width, sum_elim_oriented_height]
  exact isAxisParallelRectPacking_sum_of_disjoint_boxes
    (isAxisParallelRotatableRectPackingInBox_iff.mp hp₁)
    (isAxisParallelRotatableRectPackingInBox_iff.mp hp₂) hB₁ hB₂ hdisj

/-- Existence form of two-region composition for rotatable packings: packs `ι ⊕ κ` in
`[0, W] × [0, H]` via `Sum.elim` with the restrictions to `ι` and `κ` packed inside `B₁` and `B₂`.
-/
theorem hasAxisParallelRotatableRectPacking_sum_of_disjoint_boxes
    {w₁ h₁ : ι → ℝ} {w₂ h₂ : κ → ℝ} {W H x₁ y₁ W₁ H₁ x₂ y₂ W₂ H₂ : ℝ}
    (hB₁ : Set.Icc x₁ (x₁ + W₁) ×ˢ Set.Icc y₁ (y₁ + H₁) ⊆ Set.Icc 0 W ×ˢ Set.Icc 0 H)
    (hB₂ : Set.Icc x₂ (x₂ + W₂) ×ˢ Set.Icc y₂ (y₂ + H₂) ⊆ Set.Icc 0 W ×ˢ Set.Icc 0 H)
    (hdisj : Disjoint (Set.Ioo x₁ (x₁ + W₁) ×ˢ Set.Ioo y₁ (y₁ + H₁))
      (Set.Ioo x₂ (x₂ + W₂) ×ˢ Set.Ioo y₂ (y₂ + H₂)))
    (hp₁ : HasAxisParallelRotatableRectPacking w₁ h₁ W₁ H₁)
    (hp₂ : HasAxisParallelRotatableRectPacking w₂ h₂ W₂ H₂) :
    ∃ px₁ py₁ rot₁ px₂ py₂ rot₂,
      IsAxisParallelRotatableRectPacking (Sum.elim w₁ w₂) (Sum.elim h₁ h₂) W H
        (Sum.elim px₁ px₂) (Sum.elim py₁ py₂) (Sum.elim rot₁ rot₂) ∧
      IsAxisParallelRotatableRectPackingInBox w₁ h₁ x₁ y₁ W₁ H₁ px₁ py₁ rot₁ ∧
      IsAxisParallelRotatableRectPackingInBox w₂ h₂ x₂ y₂ W₂ H₂ px₂ py₂ rot₂ := by
  obtain ⟨px₁, py₁, rot₁, hxy₁⟩ := hasAxisParallelRotatableRectPackingInBox_iff.mpr hp₁
  obtain ⟨px₂, py₂, rot₂, hxy₂⟩ := hasAxisParallelRotatableRectPackingInBox_iff.mpr hp₂
  exact ⟨px₁, py₁, rot₁, px₂, py₂, rot₂,
    isAxisParallelRotatableRectPacking_sum_of_disjoint_boxes hxy₁ hxy₂ hB₁ hB₂ hdisj, hxy₁, hxy₂⟩

end RegionComposition

/-! ### Uniform grid packings -/

section GridPacking

/-- Uniform grid packing: any `M × N` grid of rectangles with widths `≤ w₀` and heights `≤ h₀`
(`w₀, h₀ ≥ 0`) packs into `[0, M * w₀] × [0, N * h₀]` at grid coordinates
`((m : ℝ) * w₀, (n : ℝ) * h₀)`. -/
theorem isAxisParallelRectPacking_grid {M N : ℕ} {w₀ h₀ : ℝ}
    (hw₀ : 0 ≤ w₀) (hh₀ : 0 ≤ h₀) {w h : Fin M × Fin N → ℝ}
    (hw : ∀ p, w p ≤ w₀) (hh : ∀ p, h p ≤ h₀) :
    IsAxisParallelRectPacking w h ((M : ℝ) * w₀) ((N : ℝ) * h₀)
      (fun p ↦ (p.1 : ℝ) * w₀) (fun p ↦ (p.2 : ℝ) * h₀) := by
  rw [isAxisParallelRectPacking_iff]
  refine ⟨mul_nonneg (Nat.cast_nonneg M) hw₀, mul_nonneg (Nat.cast_nonneg N) hh₀,
    fun p _ ↦ ?_, fun p q hpq _ _ ↦ ?_⟩
  · have hm : ((p.1 : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt p.1.isLt
    have hn : ((p.2 : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt p.2.isLt
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hw₀,
      by nlinarith [hw p], mul_nonneg (Nat.cast_nonneg _) hh₀, by nlinarith [hh p]⟩
  · rcases ne_or_eq p.1 q.1 with hm | hm
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hm) with hlt | hlt
      · have hle : ((p.1 : ℕ) : ℝ) + 1 ≤ q.1 := by exact_mod_cast Nat.succ_le_of_lt hlt
        exact Or.inl (by nlinarith [hw p])
      · have hle : ((q.1 : ℕ) : ℝ) + 1 ≤ p.1 := by exact_mod_cast Nat.succ_le_of_lt hlt
        exact Or.inr (Or.inl (by nlinarith [hw q]))
    · have hn : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext hm h2)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hn) with hlt | hlt
      · have hle : ((p.2 : ℕ) : ℝ) + 1 ≤ q.2 := by exact_mod_cast Nat.succ_le_of_lt hlt
        exact Or.inr (Or.inr (Or.inl (by nlinarith [hh p])))
      · have hle : ((q.2 : ℕ) : ℝ) + 1 ≤ p.2 := by exact_mod_cast Nat.succ_le_of_lt hlt
        exact Or.inr (Or.inr (Or.inr (by nlinarith [hh q])))

/-- Any finite family of at most `M * N` rectangles of widths `≤ w₀` and heights `≤ h₀`
(`w₀, h₀ ≥ 0`) admits a fixed-orientation packing in `[0, M * w₀] × [0, N * h₀]` (and hence in any
larger box `[0, W] × [0, H]` via `.mono_box`). -/
theorem hasAxisParallelRectPacking_of_card_le_grid {ι : Type*} [Fintype ι]
    {M N : ℕ} {w₀ h₀ : ℝ} (hw₀ : 0 ≤ w₀) (hh₀ : 0 ≤ h₀)
    (hcard : Fintype.card ι ≤ M * N) {w h : ι → ℝ}
    (hw : ∀ i, w i ≤ w₀) (hh : ∀ i, h i ≤ h₀) :
    HasAxisParallelRectPacking w h ((M : ℝ) * w₀) ((N : ℝ) * h₀) := by
  classical
  have hle : Fintype.card ι ≤ Fintype.card (Fin M × Fin N) := by
    simpa [Fintype.card_prod] using hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  let w' : Fin M × Fin N → ℝ := fun p ↦ if hp : ∃ i, e i = p then w hp.choose else 0
  let h' : Fin M × Fin N → ℝ := fun p ↦ if hp : ∃ i, e i = p then h hp.choose else 0
  have hw' : ∀ p, w' p ≤ w₀ := fun p ↦ by
    dsimp only [w']; split_ifs with hp
    · exact hw hp.choose
    · exact hw₀
  have hh' : ∀ p, h' p ≤ h₀ := fun p ↦ by
    dsimp only [h']; split_ifs with hp
    · exact hh hp.choose
    · exact hh₀
  have hwe : w' ∘ e = w := by
    ext i
    have hex : ∃ j, e j = e i := ⟨i, rfl⟩
    simp only [Function.comp_apply, w', dite_eq_left hex]
    rw [e.injective hex.choose_spec]
  have hhe : h' ∘ e = h := by
    ext i
    have hex : ∃ j, e j = e i := ⟨i, rfl⟩
    simp only [Function.comp_apply, h', dite_eq_left hex]
    rw [e.injective hex.choose_spec]
  have hpack := (isAxisParallelRectPacking_grid hw₀ hh₀ hw' hh').comp_injective e.injective
  rw [hwe, hhe] at hpack
  exact ⟨_, _, hpack⟩

/-- Any finite family of at most `M * N` rectangles each fitting inside `w₀ × h₀` in at least one
90-degree orientation (`w₀, h₀ ≥ 0`) admits a rotatable packing in `[0, M * w₀] × [0, N * h₀]` (and
hence in any larger box via `.mono_box`). -/
theorem hasAxisParallelRotatableRectPacking_of_card_le_grid {ι : Type*} [Fintype ι]
    {M N : ℕ} {w₀ h₀ : ℝ} (hw₀ : 0 ≤ w₀) (hh₀ : 0 ≤ h₀)
    (hcard : Fintype.card ι ≤ M * N) {w h : ι → ℝ}
    (hdims : ∀ i, (w i ≤ w₀ ∧ h i ≤ h₀) ∨ (h i ≤ w₀ ∧ w i ≤ h₀)) :
    HasAxisParallelRotatableRectPacking w h ((M : ℝ) * w₀) ((N : ℝ) * h₀) := by
  classical
  let rot : ι → Bool := fun i ↦ if w i ≤ w₀ ∧ h i ≤ h₀ then false else true
  have hw_rot : ∀ i, (if rot i then h i else w i) ≤ w₀ := fun i ↦ by
    by_cases hi : w i ≤ w₀ ∧ h i ≤ h₀
    · simp only [rot, ite_eq_left hi, Bool.false_eq_true, ↓reduceIte]; exact hi.1
    · simp only [rot, ite_eq_right hi, ↓reduceIte]; exact ((or_iff_right hi).mp (hdims i)).1
  have hh_rot : ∀ i, (if rot i then w i else h i) ≤ h₀ := fun i ↦ by
    by_cases hi : w i ≤ w₀ ∧ h i ≤ h₀
    · simp only [rot, ite_eq_left hi, Bool.false_eq_true, ↓reduceIte]; exact hi.2
    · simp only [rot, ite_eq_right hi, ↓reduceIte]; exact ((or_iff_right hi).mp (hdims i)).2
  obtain ⟨x, y, hxy⟩ := hasAxisParallelRectPacking_of_card_le_grid hw₀ hh₀ hcard hw_rot hh_rot
  exact ⟨x, y, rot, isAxisParallelRotatableRectPacking_iff.mpr hxy⟩

end GridPacking

end PaperLib.EuclideanGeometry
