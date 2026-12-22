module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Axis-Parallel Square Packings and the Optimal Square-Packing Function

Foundational geometry and analysis of axis-parallel square packings in `[0, L]^2`, the Moon–Moser
shelf-packing theorem, the optimal square-packing side function `optSquareSide`, truncation limits,
and the closed convex cone `ell2DecCone` of nonincreasing nonnegative sequences in `ℓ²(ℕ, ℝ)`.

## Main declarations

- `IsAxisParallelSquarePacking`, `HasAxisParallelSquarePacking`,
  `isAxisParallelSquarePacking_iff_Icc_disjoint_Ioo`,
  `IsAxisParallelSquarePacking.mono_side`, `IsAxisParallelSquarePacking.mono_sides`,
  `IsAxisParallelSquarePacking.smul`, `IsAxisParallelSquarePacking.reflect_x`,
  `IsAxisParallelSquarePacking.reflect_y`, `IsAxisParallelSquarePacking.swap_axes`,
  `IsAxisParallelSquarePacking.comp_injective`,
  `HasAxisParallelSquarePacking.of_zero_outside`,
  `hasAxisParallelSquarePacking_iff_of_pos_support_equiv`,
  `sum_sq_le_sq_of_isAxisParallelSquarePacking`
- `exists_isAxisParallelSquarePacking_moonMoser_antitone`,
  `exists_isAxisParallelSquarePacking_moonMoser`,
  `exists_isAxisParallelSquarePacking_moonMoser_fin`
- `optSquareSide`, `truncateSeq`, `ell2DecCone`, `convex_ell2DecCone`, `isClosed_ell2DecCone`,
  `exists_hasAxisParallelSquarePacking_iff_summable_sq`,
  `exists_hasAxisParallelSquarePacking_iff_memℓp`,
  `hasAxisParallelSquarePacking_optSquareSide_of_exists`,
  `hasAxisParallelSquarePacking_optSquareSide_finite`,
  `hasAxisParallelSquarePacking_optSquareSide`,
  `optSquareSide_truncateSeq_eq_fin`, `monotone_optSquareSide_truncateSeq`,
  `optSquareSide_eq_iSup_truncateSeq`, `tendsto_optSquareSide_truncateSeq`,
  `optSquareSide_le_iff`, `optSquareSide_le_iff_of_finite`,
  `optSquareSide_zero`, `optSquareSide_mono`, `optSquareSide_mono_of_finite`,
  `optSquareSide_smul_nonneg`, `optSquareSide_smul_nonneg_of_finite`,
  `sqrt_tsum_sq_le_optSquareSide`, `optSquareSide_le_sqrt_two_mul`,
  `norm_le_optSquareSide`, `optSquareSide_le_sqrt_two_mul_norm`,
  `optSquareSide_sub_truncateSeq_nonneg`, `optSquareSide_sub_truncateSeq_le`
- Examples for `ell2DecCone`: `single_zero_mem_ell2DecCone`,
  `single_one_notMem_ell2DecCone`, `single_zero_neg_notMem_ell2DecCone`

## References

- Peter Brass, William Moser, and János Pach, *Research Problems in Discrete Geometry*,
  Springer New York, 2005, doi:10.1007/0-387-29929-7.
- János Pach and Pankaj K. Agarwal, *Combinatorial Geometry*,
  Wiley, 1995, doi:10.1002/9781118033203.
- J. W. Moon and L. Moser, *Some packing and covering theorems*,
  Colloquium Mathematicum 17(1) (1967), 103–110, doi:10.4064/cm-17-1-103-110.
- A. Meir and L. Moser, *On packing of squares and cubes*,
  Journal of Combinatorial Theory 5(2) (1968), 126–134, doi:10.1016/s0021-9800(68)80047-x.
- Stefan Hougardy, *On packing squares into a rectangle*,
  Computational Geometry 44(8) (2011), 456–463, doi:10.1016/j.comgeo.2011.05.001.
-/

public section

namespace PaperLib.EuclideanGeometry

open Filter Topology

/-! ### Axis-parallel square packings -/

section BasicPacking

variable {ι κ : Type*}

/-- An assignment `(x, y)` of lower-left corners is an axis-parallel square packing of side
lengths `s` inside `[0, L]^2` if `0 ≤ L`, every square of positive side length lies inside
`[0, L]^2`, and distinct squares of positive side length are separated horizontally or vertically.
Entries with `s i ≤ 0` signify absent squares. -/
@[expose] def IsAxisParallelSquarePacking (s : ι → ℝ) (L : ℝ) (x y : ι → ℝ) : Prop :=
  0 ≤ L ∧
    (∀ i, 0 < s i → 0 ≤ x i ∧ x i + s i ≤ L ∧ 0 ≤ y i ∧ y i + s i ≤ L) ∧
    (∀ i j, i ≠ j → 0 < s i → 0 < s j →
      x i + s i ≤ x j ∨ x j + s j ≤ x i ∨ y i + s i ≤ y j ∨ y j + s j ≤ y i)

theorem isAxisParallelSquarePacking_def (s : ι → ℝ) (L : ℝ) (x y : ι → ℝ) :
    IsAxisParallelSquarePacking s L x y =
      (0 ≤ L ∧
        (∀ i, 0 < s i → 0 ≤ x i ∧ x i + s i ≤ L ∧ 0 ≤ y i ∧ y i + s i ≤ L) ∧
        (∀ i j, i ≠ j → 0 < s i → 0 < s j →
          x i + s i ≤ x j ∨ x j + s j ≤ x i ∨ y i + s i ≤ y j ∨ y j + s j ≤ y i)) :=
  rfl

theorem isAxisParallelSquarePacking_iff {s : ι → ℝ} {L : ℝ} {x y : ι → ℝ} :
    IsAxisParallelSquarePacking s L x y ↔
      0 ≤ L ∧
        (∀ i, 0 < s i → 0 ≤ x i ∧ x i + s i ≤ L ∧ 0 ≤ y i ∧ y i + s i ≤ L) ∧
        (∀ i j, i ≠ j → 0 < s i → 0 < s j →
          x i + s i ≤ x j ∨ x j + s j ≤ x i ∨ y i + s i ≤ y j ∨ y j + s j ≤ y i) :=
  Iff.rfl

/-- A family of side lengths `s` admits an axis-parallel square packing inside `[0, L]^2` if there
exist lower-left corner coordinates `(x, y)` forming an axis-parallel square packing. -/
@[expose] def HasAxisParallelSquarePacking (s : ι → ℝ) (L : ℝ) : Prop :=
  ∃ x y, IsAxisParallelSquarePacking s L x y

theorem hasAxisParallelSquarePacking_def (s : ι → ℝ) (L : ℝ) :
    HasAxisParallelSquarePacking s L = (∃ x y, IsAxisParallelSquarePacking s L x y) := rfl

theorem hasAxisParallelSquarePacking_iff {s : ι → ℝ} {L : ℝ} :
    HasAxisParallelSquarePacking s L ↔ ∃ x y, IsAxisParallelSquarePacking s L x y := Iff.rfl

theorem IsAxisParallelSquarePacking.nonneg {s : ι → ℝ} {L : ℝ} {x y : ι → ℝ}
    (h : IsAxisParallelSquarePacking s L x y) : 0 ≤ L := h.1

theorem HasAxisParallelSquarePacking.nonneg {s : ι → ℝ} {L : ℝ}
    (h : HasAxisParallelSquarePacking s L) : 0 ≤ L := let ⟨_, _, hxy⟩ := h; hxy.1

theorem IsAxisParallelSquarePacking.le_side {s : ι → ℝ} {L : ℝ} {x y : ι → ℝ}
    (h : IsAxisParallelSquarePacking s L x y) (i : ι) : s i ≤ L := by
  by_cases hi : 0 < s i
  · obtain ⟨hx0, hxL, _, _⟩ := h.2.1 i hi; linarith
  · linarith [h.1]

/-- For `0 ≤ L`, an axis-parallel square packing is equivalent to closed-square containment in
`[0, L]^2` together with pairwise disjointness of the open interiors of positive squares. -/
theorem isAxisParallelSquarePacking_iff_Icc_disjoint_Ioo {s : ι → ℝ} {L : ℝ} {x y : ι → ℝ}
    (hL : 0 ≤ L) :
    IsAxisParallelSquarePacking s L x y ↔
      (∀ i, 0 < s i →
        Set.Icc (x i) (x i + s i) ×ˢ Set.Icc (y i) (y i + s i) ⊆
          Set.Icc 0 L ×ˢ Set.Icc 0 L) ∧
      (∀ i j, i ≠ j → 0 < s i → 0 < s j →
        Disjoint (Set.Ioo (x i) (x i + s i) ×ˢ Set.Ioo (y i) (y i + s i))
          (Set.Ioo (x j) (x j + s j) ×ˢ Set.Ioo (y j) (y j + s j))) := by
  constructor
  · rintro ⟨_, hcont, hsep⟩
    refine ⟨fun i hi p hp ↦ ?_, fun i j hij hi hj ↦ ?_⟩
    · obtain ⟨hx0, hxL, hy0, hyL⟩ := hcont i hi
      exact ⟨⟨hx0.trans hp.1.1, hp.1.2.trans hxL⟩, ⟨hy0.trans hp.2.1, hp.2.2.trans hyL⟩⟩
    · rw [Set.disjoint_left]
      rintro ⟨u, v⟩ ⟨⟨hux1, hux2⟩, ⟨hvy1, hvy2⟩⟩ ⟨⟨hux3, hux4⟩, ⟨hvy3, hvy4⟩⟩
      rcases hsep i j hij hi hj with h1 | h2 | h3 | h4 <;> linarith
  · rintro ⟨hcont, hdisj⟩
    refine ⟨hL, fun i hi ↦ ?_, fun i j hij hi hj ↦ ?_⟩
    · have h1 := hcont i hi (show (x i, y i) ∈ _ from
        ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩)
      have h2 := hcont i hi (show (x i + s i, y i + s i) ∈ _ from
        ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩)
      exact ⟨h1.1.1, h2.1.2, h1.2.1, h2.2.2⟩
    · by_contra hnot
      push Not at hnot
      obtain ⟨h1, h2, h3, h4⟩ := hnot
      let ax := max (x i) (x j)
      let bx := min (x i + s i) (x j + s j)
      let ay := max (y i) (y j)
      let by_ := min (y i + s i) (y j + s j)
      have hux : ax < bx := by
        simp only [ax, bx, lt_min_iff, max_lt_iff]
        exact ⟨⟨by linarith, h1⟩, ⟨h2, by linarith⟩⟩
      have hvy : ay < by_ := by
        simp only [ay, by_, lt_min_iff, max_lt_iff]
        exact ⟨⟨by linarith, h3⟩, ⟨h4, by linarith⟩⟩
      have hpi : ((ax + bx) / 2, (ay + by_) / 2) ∈
          Set.Ioo (x i) (x i + s i) ×ˢ Set.Ioo (y i) (y i + s i) :=
        ⟨⟨by linarith [le_max_left (x i) (x j)], by linarith [min_le_left (x i + s i) (x j + s j)]⟩,
         ⟨by linarith [le_max_left (y i) (y j)], by linarith [min_le_left (y i + s i) (y j + s j)]⟩⟩
      have hpj : ((ax + bx) / 2, (ay + by_) / 2) ∈
          Set.Ioo (x j) (x j + s j) ×ˢ Set.Ioo (y j) (y j + s j) :=
        ⟨⟨by linarith [le_max_right (x i) (x j)],
          by linarith [min_le_right (x i + s i) (x j + s j)]⟩,
         ⟨by linarith [le_max_right (y i) (y j)],
          by linarith [min_le_right (y i + s i) (y j + s j)]⟩⟩
      exact Set.disjoint_left.mp (hdisj i j hij hi hj) hpi hpj

/-- Enlarging the container side preserves any axis-parallel square packing. -/
theorem IsAxisParallelSquarePacking.mono_side {s : ι → ℝ} {L L' : ℝ} {x y : ι → ℝ}
    (h : IsAxisParallelSquarePacking s L x y) (hL : L ≤ L') :
    IsAxisParallelSquarePacking s L' x y :=
  ⟨h.1.trans hL, fun i hi ↦
    let ⟨h1, h2, h3, h4⟩ := h.2.1 i hi
    ⟨h1, h2.trans hL, h3, h4.trans hL⟩, h.2.2⟩

/-- Enlarging the container side preserves existence of an axis-parallel square packing. -/
theorem HasAxisParallelSquarePacking.mono_side {s : ι → ℝ} {L L' : ℝ}
    (h : HasAxisParallelSquarePacking s L) (hL : L ≤ L') :
    HasAxisParallelSquarePacking s L' :=
  let ⟨x, y, hxy⟩ := h; ⟨x, y, hxy.mono_side hL⟩

/-- Shrinking side lengths coordinatewise preserves an axis-parallel square packing at the same
lower-left corners. -/
theorem IsAxisParallelSquarePacking.mono_sides {s s' : ι → ℝ} {L : ℝ} {x y : ι → ℝ}
    (h : IsAxisParallelSquarePacking s L x y) (hs : ∀ i, s' i ≤ s i) :
    IsAxisParallelSquarePacking s' L x y := by
  refine ⟨h.1, fun i hi ↦ ?_, fun i j hij hi hj ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.2.1 i (hi.trans_le (hs i))
    exact ⟨h1, by linarith [hs i], h3, by linarith [hs i]⟩
  · rcases h.2.2 i j hij (hi.trans_le (hs i)) (hj.trans_le (hs j)) with h1 | h2 | h3 | h4
    · exact Or.inl (by linarith [hs i])
    · exact Or.inr (Or.inl (by linarith [hs j]))
    · exact Or.inr (Or.inr (Or.inl (by linarith [hs i])))
    · exact Or.inr (Or.inr (Or.inr (by linarith [hs j])))

/-- Shrinking side lengths coordinatewise preserves existence of an axis-parallel packing. -/
theorem HasAxisParallelSquarePacking.mono_sides {s s' : ι → ℝ} {L : ℝ}
    (h : HasAxisParallelSquarePacking s L) (hs : ∀ i, s' i ≤ s i) :
    HasAxisParallelSquarePacking s' L :=
  let ⟨x, y, hxy⟩ := h; ⟨x, y, hxy.mono_sides hs⟩

/-- Nonnegative scaling of side lengths, container side, and corner coordinates preserves
axis-parallel square packings. -/
theorem IsAxisParallelSquarePacking.smul {s : ι → ℝ} {L c : ℝ} {x y : ι → ℝ}
    (h : IsAxisParallelSquarePacking s L x y) (hc : 0 ≤ c) :
    IsAxisParallelSquarePacking (fun i ↦ c * s i) (c * L) (fun i ↦ c * x i) (fun i ↦ c * y i) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · refine ⟨by simp, fun i hi ↦ by simp at hi, fun i _ _ hi _ ↦ by simp at hi⟩
  · refine ⟨mul_nonneg hcpos.le h.1, fun i hi ↦ ?_, fun i j hij hi hj ↦ ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := h.2.1 i (pos_of_mul_pos_right hi hcpos.le)
      exact ⟨mul_nonneg hcpos.le h1, by nlinarith, mul_nonneg hcpos.le h3, by nlinarith⟩
    · rcases h.2.2 i j hij (pos_of_mul_pos_right hi hcpos.le)
        (pos_of_mul_pos_right hj hcpos.le) with h1 | h2 | h3 | h4
      · exact Or.inl (by nlinarith)
      · exact Or.inr (Or.inl (by nlinarith))
      · exact Or.inr (Or.inr (Or.inl (by nlinarith)))
      · exact Or.inr (Or.inr (Or.inr (by nlinarith)))

/-- Nonnegative scaling preserves existence of an axis-parallel square packing. -/
theorem HasAxisParallelSquarePacking.smul {s : ι → ℝ} {L c : ℝ}
    (h : HasAxisParallelSquarePacking s L) (hc : 0 ≤ c) :
    HasAxisParallelSquarePacking (fun i ↦ c * s i) (c * L) :=
  let ⟨_, _, hxy⟩ := h; ⟨_, _, hxy.smul hc⟩

/-- Horizontal reflection across the vertical midline of `[0, L]^2` preserves an axis-parallel
square packing. -/
theorem IsAxisParallelSquarePacking.reflect_x {s : ι → ℝ} {L : ℝ} {x y : ι → ℝ}
    (h : IsAxisParallelSquarePacking s L x y) :
    IsAxisParallelSquarePacking s L (fun i ↦ L - x i - s i) y := by
  refine ⟨h.1, fun i hi ↦ ?_, fun i j hij hi hj ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.2.1 i hi
    exact ⟨by linarith, by linarith, h3, h4⟩
  · rcases h.2.2 i j hij hi hj with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))

/-- Vertical reflection across the horizontal midline of `[0, L]^2` preserves an axis-parallel
square packing. -/
theorem IsAxisParallelSquarePacking.reflect_y {s : ι → ℝ} {L : ℝ} {x y : ι → ℝ}
    (h : IsAxisParallelSquarePacking s L x y) :
    IsAxisParallelSquarePacking s L x (fun i ↦ L - y i - s i) := by
  refine ⟨h.1, fun i hi ↦ ?_, fun i j hij hi hj ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.2.1 i hi
    exact ⟨h1, h2, by linarith, by linarith⟩
  · rcases h.2.2 i j hij hi hj with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))

/-- Swapping the horizontal and vertical coordinates preserves an axis-parallel square packing. -/
theorem IsAxisParallelSquarePacking.swap_axes {s : ι → ℝ} {L : ℝ} {x y : ι → ℝ}
    (h : IsAxisParallelSquarePacking s L x y) :
    IsAxisParallelSquarePacking s L y x := by
  refine ⟨h.1, fun i hi ↦ ?_, fun i j hij hi hj ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.2.1 i hi
    exact ⟨h3, h4, h1, h2⟩
  · rcases h.2.2 i j hij hi hj with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr h2))
    · exact Or.inl h3
    · exact Or.inr (Or.inl h4)

/-- Reindexing an axis-parallel square packing along an injective map preserves the packing. -/
theorem IsAxisParallelSquarePacking.comp_injective {s : ι → ℝ} {L : ℝ} {x y : ι → ℝ}
    (h : IsAxisParallelSquarePacking s L x y) {f : κ → ι} (hf : Function.Injective f) :
    IsAxisParallelSquarePacking (s ∘ f) L (x ∘ f) (y ∘ f) :=
  ⟨h.1, fun i hi ↦ h.2.1 (f i) hi, fun i j hij hi hj ↦ h.2.2 (f i) (f j) (hf.ne hij) hi hj⟩

/-- Reindexing along an injective map preserves existence of an axis-parallel square packing. -/
theorem HasAxisParallelSquarePacking.comp_injective {s : ι → ℝ} {L : ℝ}
    (h : HasAxisParallelSquarePacking s L) {f : κ → ι} (hf : Function.Injective f) :
    HasAxisParallelSquarePacking (s ∘ f) L :=
  let ⟨x, y, hxy⟩ := h; ⟨x ∘ f, y ∘ f, hxy.comp_injective hf⟩

/-- Every nonpositive family of side lengths packs trivially in `[0, L]^2` for any `0 ≤ L`. -/
theorem isAxisParallelSquarePacking_of_nonpos {s : ι → ℝ} {L : ℝ}
    (hs : ∀ i, s i ≤ 0) (hL : 0 ≤ L) (x y : ι → ℝ) :
    IsAxisParallelSquarePacking s L x y :=
  ⟨hL, fun i hi ↦ (not_lt_of_ge (hs i) hi).elim,
    fun i _ _ hi _ ↦ (not_lt_of_ge (hs i) hi).elim⟩

/-- Every family of zero side lengths admits an axis-parallel packing in `[0, L]^2` for `0 ≤ L`. -/
theorem hasAxisParallelSquarePacking_zero {L : ℝ} (hL : 0 ≤ L) :
    HasAxisParallelSquarePacking (fun _ : ι ↦ (0 : ℝ)) L :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, isAxisParallelSquarePacking_of_nonpos (fun _ ↦ le_rfl) hL _ _⟩

/-- Transferring an axis-parallel square packing across a bijection between positive supports. -/
theorem HasAxisParallelSquarePacking.of_pos_support_equiv {s : ι → ℝ} {t : κ → ℝ} {L : ℝ}
    (e : {i : ι // 0 < s i} ≃ {j : κ // 0 < t j}) (he : ∀ i, t (e i).val = s i.val)
    (ht : HasAxisParallelSquarePacking t L) :
    HasAxisParallelSquarePacking s L := by
  classical
  obtain ⟨x, y, hxy⟩ := ht
  refine ⟨fun i ↦ if hi : 0 < s i then x (e ⟨i, hi⟩).val else 0,
    fun i ↦ if hi : 0 < s i then y (e ⟨i, hi⟩).val else 0, hxy.1, ?_, ?_⟩
  · intro i hi
    simp only [dite_eq_left hi]
    rw [← he ⟨i, hi⟩]
    exact hxy.2.1 (e ⟨i, hi⟩).val (e ⟨i, hi⟩).property
  · intro i j hij hi hj
    simp only [dite_eq_left hi, dite_eq_left hj]
    have hne : (e ⟨i, hi⟩).val ≠ (e ⟨j, hj⟩).val := fun hval ↦
      hij (congrArg Subtype.val (e.injective (Subtype.ext hval)))
    rw [← he ⟨i, hi⟩, ← he ⟨j, hj⟩]
    exact hxy.2.2 (e ⟨i, hi⟩).val (e ⟨j, hj⟩).val hne (e ⟨i, hi⟩).property (e ⟨j, hj⟩).property

/-- Two side-length families whose positive supports correspond by a value-preserving bijection
admit axis-parallel packings in `[0, L]^2` for the exact same container sides `L`. -/
theorem hasAxisParallelSquarePacking_iff_of_pos_support_equiv {s : ι → ℝ} {t : κ → ℝ} {L : ℝ}
    (e : {i : ι // 0 < s i} ≃ {j : κ // 0 < t j}) (he : ∀ i, t (e i).val = s i.val) :
    HasAxisParallelSquarePacking s L ↔ HasAxisParallelSquarePacking t L :=
  ⟨fun hs ↦ hs.of_pos_support_equiv e.symm (fun j ↦ by simpa using (he (e.symm j)).symm),
    fun ht ↦ ht.of_pos_support_equiv e he⟩

/-- Padding an axis-parallel square packing with zero or nonpositive entries outside the range of
an injection preserves packing existence. -/
theorem HasAxisParallelSquarePacking.of_zero_outside {s : ι → ℝ} {L : ℝ}
    {f : κ → ι} (hf : Function.Injective f) (hzero : ∀ i, i ∉ Set.range f → s i ≤ 0)
    (h : HasAxisParallelSquarePacking (s ∘ f) L) :
    HasAxisParallelSquarePacking s L := by
  classical
  have hmem : ∀ i : {i : ι // 0 < s i}, i.val ∈ Set.range f := fun i ↦ by
    by_contra hnot; exact not_lt_of_ge (hzero i.val hnot) i.property
  let e : {i : ι // 0 < s i} ≃ {k : κ // 0 < (s ∘ f) k} :=
    { toFun := fun i ↦ ⟨(hmem i).choose, by
        change 0 < s (f (hmem i).choose); rw [(hmem i).choose_spec]; exact i.property⟩
      invFun := fun k ↦ ⟨f k.val, k.property⟩
      left_inv := fun i ↦ Subtype.ext (hmem i).choose_spec
      right_inv := fun k ↦ Subtype.ext (hf (hmem ⟨f k.val, k.property⟩).choose_spec) }
  refine h.of_pos_support_equiv e fun i ↦ ?_
  change s (f (hmem i).choose) = s i.val
  rw [(hmem i).choose_spec]

/-- Finite area lower bound: the sum of squared side lengths over any finite subfamily of
nonnegative squares in an axis-parallel packing in `[0, L]^2` is at most `L^2`. -/
theorem sum_sq_le_sq_of_isAxisParallelSquarePacking {s : ι → ℝ} {L : ℝ} {x y : ι → ℝ}
    (h : IsAxisParallelSquarePacking s L x y) (F : Finset ι) (hs : ∀ i ∈ F, 0 ≤ s i) :
    ∑ i ∈ F, (s i) ^ 2 ≤ L ^ 2 := by
  classical
  let Fpos : Finset ι := F.filter fun i ↦ 0 < s i
  have hsum_eq : ∑ i ∈ F, (s i) ^ 2 = ∑ i ∈ Fpos, (s i) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases hpos : 0 < s i
    · simp [hpos]
    · have h0 : s i = 0 := le_antisymm (not_lt.mp hpos) (hs i hi); simp [h0]
  rw [hsum_eq]
  obtain ⟨hcont, hdisj⟩ := (isAxisParallelSquarePacking_iff_Icc_disjoint_Ioo h.1).mp h
  let Q : ι → Set (ℝ × ℝ) := fun i ↦ Set.Ioo (x i) (x i + s i) ×ˢ Set.Ioo (y i) (y i + s i)
  let Box : Set (ℝ × ℝ) := Set.Icc 0 L ×ˢ Set.Icc 0 L
  have hmeas : ∀ i ∈ Fpos, MeasurableSet (Q i) := fun _ _ ↦
    measurableSet_Ioo.prod measurableSet_Ioo
  have hpair : (Fpos : Set ι).PairwiseDisjoint Q := fun i hi j hj hij ↦
    hdisj i j hij (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hsub : (⋃ i ∈ Fpos, Q i) ⊆ Box := Set.iUnion₂_subset fun i hi ↦
    (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self).trans
      (hcont i (Finset.mem_filter.mp hi).2)
  have hvolQ : ∀ i ∈ Fpos, MeasureTheory.volume (Q i) = ENNReal.ofReal ((s i) ^ 2) := fun i hi ↦ by
    have hpos : 0 < s i := (Finset.mem_filter.mp hi).2
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Ioo, Real.volume_Ioo, add_sub_cancel_left, add_sub_cancel_left,
      ← ENNReal.ofReal_mul hpos.le, sq]
  have hvolBox : MeasureTheory.volume Box = ENNReal.ofReal (L ^ 2) := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul h.1, sq]
  have hineq : ENNReal.ofReal (∑ i ∈ Fpos, (s i) ^ 2) ≤ ENNReal.ofReal (L ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), ← hvolBox]
    calc
      ∑ i ∈ Fpos, ENNReal.ofReal ((s i) ^ 2)
          = ∑ i ∈ Fpos, MeasureTheory.volume (Q i) :=
            Finset.sum_congr rfl fun i hi ↦ (hvolQ i hi).symm
      _ = MeasureTheory.volume (⋃ i ∈ Fpos, Q i) :=
            (MeasureTheory.measure_biUnion_finset hpair hmeas).symm
      _ ≤ MeasureTheory.volume Box := MeasureTheory.measure_mono hsub
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg L)).mp hineq

end BasicPacking

/-! ### Moon–Moser shelf-packing theorem -/

section MoonMoser

private structure ShelfState where
  x : ℝ
  y : ℝ
  hCol : ℝ
  yShelf : ℝ
  wShelf : ℝ
  shelfIdx : ℕ

private noncomputable def moonMoserState (s : ℕ → ℝ) (b : ℝ) : ℕ → ShelfState
  | 0 => { x := 0, y := 0, hCol := s 0, yShelf := 0, wShelf := 0, shelfIdx := 0 }
  | k + 1 =>
    let st := moonMoserState s b k
    if st.wShelf + s (k + 1) ≤ b - s 0 then
      { x := s 0 + st.wShelf, y := st.yShelf, hCol := st.hCol,
        yShelf := st.yShelf, wShelf := st.wShelf + s (k + 1), shelfIdx := st.shelfIdx }
    else
      { x := 0, y := st.hCol, hCol := st.hCol + s (k + 1),
        yShelf := st.hCol, wShelf := 0, shelfIdx := st.shelfIdx + 1 }

private lemma moonMoserState_inv {s : ℕ → ℝ} {b : ℝ}
    (hs_anti : Antitone s) (hs_nonneg : ∀ i, 0 ≤ s i) (hb : s 0 < b) :
    ∀ k : ℕ,
      let st := moonMoserState s b k
      0 ≤ st.wShelf ∧ st.wShelf ≤ b - s 0 ∧ 0 ≤ st.yShelf ∧ st.yShelf + s k ≤ st.hCol ∧
      0 ≤ st.x ∧ st.x + s k ≤ s 0 + st.wShelf ∧ st.y = st.yShelf ∧
      (∀ i ≤ k, (moonMoserState s b i).y + s i ≤ st.hCol) ∧
      (∀ i < k, (moonMoserState s b i).shelfIdx ≤ st.shelfIdx) ∧
      (∀ i < k, (moonMoserState s b i).shelfIdx = st.shelfIdx →
        (moonMoserState s b i).x + s i ≤ st.x) ∧
      (∀ i < k, (moonMoserState s b i).shelfIdx < st.shelfIdx →
        (moonMoserState s b i).y + s i ≤ st.yShelf) ∧
      (b - s 0) * (st.hCol - s 0) + st.wShelf * s k ≤
        (∑ i ∈ Finset.range (k + 1), (s i) ^ 2) - (s 0) ^ 2 := by
  intro k
  induction k with
  | zero =>
    dsimp only
    refine ⟨by simp [moonMoserState], by simp [moonMoserState]; linarith,
      by simp [moonMoserState], by simp [moonMoserState], by simp [moonMoserState],
      by simp [moonMoserState], by simp [moonMoserState], ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; obtain rfl := Nat.le_zero.mp hi; simp [moonMoserState]
    · intro i hi; exact (Nat.not_lt_zero i hi).elim
    · intro i hi; exact (Nat.not_lt_zero i hi).elim
    · intro i hi; exact (Nat.not_lt_zero i hi).elim
    · simp [moonMoserState]
  | succ k ih =>
    obtain ⟨hw0, hwb, hy0, hyh, hx0, hxw, hy_eq, htop, hsh_le, hsh_eq, hsh_lt, harea⟩ := ih
    have hsk1_le : s (k + 1) ≤ s k := hs_anti (Nat.le_succ k)
    have hsk1_le0 : s (k + 1) ≤ s 0 := hs_anti (Nat.zero_le (k + 1))
    have hsk1_nn : 0 ≤ s (k + 1) := hs_nonneg (k + 1)
    have hsk_nn : 0 ≤ s k := hs_nonneg k
    have : 0 ≤ s 0 := hs_nonneg 0
    have hsum_succ :
        (∑ i ∈ Finset.range (k + 2), (s i) ^ 2) - (s 0) ^ 2 =
          ((∑ i ∈ Finset.range (k + 1), (s i) ^ 2) - (s 0) ^ 2) + (s (k + 1)) ^ 2 := by
      rw [Finset.sum_range_succ]; ring
    by_cases hfit : (moonMoserState s b k).wShelf + s (k + 1) ≤ b - s 0
    · have hst : moonMoserState s b (k + 1) =
          { x := s 0 + (moonMoserState s b k).wShelf, y := (moonMoserState s b k).yShelf,
            hCol := (moonMoserState s b k).hCol, yShelf := (moonMoserState s b k).yShelf,
            wShelf := (moonMoserState s b k).wShelf + s (k + 1),
            shelfIdx := (moonMoserState s b k).shelfIdx } := by simp [moonMoserState, hfit]
      dsimp only; rw [hst]
      refine ⟨by linarith, hfit, hy0, by linarith, by linarith, by linarith, rfl,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rcases eq_or_lt_of_le hi with rfl | hlt
        · rw [hst]; dsimp only; linarith
        · exact htop i (Nat.lt_succ_iff.mp hlt)
      · intro i hi
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
        · exact le_rfl
        · exact hsh_le i hlt
      · intro i hi heq
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
        · exact hxw
        · linarith [hsh_eq i hlt heq]
      · intro i hi hlt_sh
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
        · exact (lt_irrefl _ hlt_sh).elim
        · exact hsh_lt i hlt hlt_sh
      · rw [hsum_succ]; nlinarith
    · have hfit' : b - s 0 < (moonMoserState s b k).wShelf + s (k + 1) := not_le.mp hfit
      have hst : moonMoserState s b (k + 1) =
          { x := 0, y := (moonMoserState s b k).hCol,
            hCol := (moonMoserState s b k).hCol + s (k + 1),
            yShelf := (moonMoserState s b k).hCol, wShelf := 0,
            shelfIdx := (moonMoserState s b k).shelfIdx + 1 } := by simp [moonMoserState, hfit]
      dsimp only; rw [hst]
      refine ⟨le_rfl, by linarith, by linarith, le_rfl, le_rfl, by linarith, rfl,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rcases eq_or_lt_of_le hi with rfl | hlt
        · rw [hst]
        · linarith [htop i (Nat.lt_succ_iff.mp hlt)]
      · intro i hi
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
        · exact Nat.le_succ _
        · exact (hsh_le i hlt).trans (Nat.le_succ _)
      · intro i hi heq
        dsimp only at heq
        have hle : (moonMoserState s b i).shelfIdx ≤ (moonMoserState s b k).shelfIdx := by
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
          · exact le_rfl
          · exact hsh_le i hlt
        omega
      · intro i hi _; exact htop i (Nat.lt_succ_iff.mp hi)
      · rw [hsum_succ]; nlinarith

/-- Moon–Moser shelf-packing theorem for a nonincreasing nonnegative square-summable sequence:
the squares pack axis-parallel inside a square of side `√(2 * ∑' i, (s i)^2)`. -/
theorem exists_isAxisParallelSquarePacking_moonMoser_antitone {s : ℕ → ℝ}
    (hs_anti : Antitone s) (hs_nonneg : ∀ i, 0 ≤ s i) (hsum : Summable (fun i ↦ (s i) ^ 2)) :
    HasAxisParallelSquarePacking s (Real.sqrt (2 * ∑' i, (s i) ^ 2)) := by
  set A : ℝ := ∑' i, (s i) ^ 2
  have hA_nn : 0 ≤ A := tsum_nonneg fun i ↦ sq_nonneg (s i)
  rcases hA_nn.eq_or_lt with hA0 | hApos
  · have hzero : ∀ i, s i = 0 := fun i ↦ by
      have hle : (s i) ^ 2 ≤ A := hsum.le_tsum i fun j _ ↦ sq_nonneg (s j)
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (s i)])
    exact ⟨fun _ ↦ 0, fun _ ↦ 0,
      isAxisParallelSquarePacking_of_nonpos (fun i ↦ (hzero i).le) (Real.sqrt_nonneg _) _ _⟩
  · have hs0_pos : 0 < s 0 := by
      by_contra hle
      have hs0 : s 0 = 0 := le_antisymm (not_lt.mp hle) (hs_nonneg 0)
      have hall : ∀ i, (s i) ^ 2 = 0 := fun i ↦ by
        have hi0 : s i = 0 := le_antisymm ((hs_anti (Nat.zero_le i)).trans hs0.le) (hs_nonneg i)
        simp [hi0]
      have hA_eq : A = 0 := by simp [A, hall]
      linarith
    have hs0_sq_le : (s 0) ^ 2 ≤ A := hsum.le_tsum 0 fun j _ ↦ sq_nonneg (s j)
    set b : ℝ := Real.sqrt (2 * A)
    have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
    have hb_sq : b ^ 2 = 2 * A := Real.sq_sqrt (by linarith)
    have hs0_lt_b : s 0 < b := by
      have hsq : (s 0) ^ 2 < b ^ 2 := by linarith [sq_pos_of_pos hs0_pos]
      nlinarith [hsq]
    have hinv := moonMoserState_inv hs_anti hs_nonneg hs0_lt_b
    have hcol_le : ∀ k, (moonMoserState s b k).hCol ≤ b := fun k ↦ by
      obtain ⟨hw0, _, _, _, _, _, _, _, _, _, _, harea⟩ := hinv k
      have hfin_le : ∑ i ∈ Finset.range (k + 1), (s i) ^ 2 ≤ A :=
        hsum.sum_le_tsum (Finset.range (k + 1)) fun j _ ↦ sq_nonneg (s j)
      have halg : A - (s 0) ^ 2 ≤ (b - s 0) ^ 2 := by nlinarith [sq_nonneg (b - 2 * s 0)]
      have hprod : (b - s 0) * ((moonMoserState s b k).hCol - s 0) ≤ (b - s 0) ^ 2 := by
        nlinarith [hs_nonneg k]
      nlinarith
    refine ⟨fun k ↦ (moonMoserState s b k).x, fun k ↦ (moonMoserState s b k).y, hb_nn, ?_, ?_⟩
    · intro k _
      obtain ⟨_, hwb, hy0, _, hx0, hxw, hy_eq, htop, _, _, _, _⟩ := hinv k
      exact ⟨hx0, by linarith, by linarith, (htop k le_rfl).trans (hcol_le k)⟩
    · intro i j hij _ _
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · obtain ⟨_, _, _, _, _, _, hy_eq, _, hsh_le, hsh_eq, hsh_lt, _⟩ := hinv j
        rcases eq_or_lt_of_le (hsh_le i hlt) with heq | hsh
        · exact Or.inl (hsh_eq i hlt heq)
        · exact Or.inr (Or.inr (Or.inl (by linarith [hsh_lt i hlt hsh])))
      · obtain ⟨_, _, _, _, _, _, hy_eq, _, hsh_le, hsh_eq, hsh_lt, _⟩ := hinv i
        rcases eq_or_lt_of_le (hsh_le j hgt) with heq | hsh
        · exact Or.inr (Or.inl (hsh_eq j hgt heq))
        · exact Or.inr (Or.inr (Or.inr (by linarith [hsh_lt j hgt hsh])))

private lemma finite_ge_of_summable_sq {ι : Type*} {s : ι → ℝ}
    (hsum : Summable (fun i ↦ (s i) ^ 2)) {r : ℝ} (hr : 0 < r) :
    Set.Finite {i : ι | r ≤ s i} := by
  have hev : {i : ι | (s i) ^ 2 < r ^ 2}ᶜ.Finite :=
    hsum.tendsto_cofinite_zero (Iio_mem_nhds (sq_pos_of_pos hr))
  refine hev.subset fun i hi ↦ ?_
  change ¬ (s i) ^ 2 < r ^ 2
  have hle : r ≤ s i := hi
  nlinarith

private noncomputable def decreasingStep {ι : Type*} (s : ι → ℝ)
    (hsum : Summable (fun i ↦ (s i) ^ 2)) (l : List ι) : List ι :=
  let _ := Classical.decPred fun i : ι ↦ i ∈ l
  have _ := Classical.dec (∃ a : ι, 0 < s a ∧ a ∉ l)
  if h : ∃ a : ι, 0 < s a ∧ a ∉ l then
    let a₀ := h.choose
    have ha₀ := h.choose_spec
    let B : Set ι := {a : ι | a ∉ l ∧ s a₀ ≤ s a}
    have hBfin : B.Finite := (finite_ge_of_summable_sq hsum ha₀.1).subset fun _ hB ↦ hB.2
    have hBne : hBfin.toFinset.Nonempty := ⟨a₀, hBfin.mem_toFinset.mpr ⟨ha₀.2, le_rfl⟩⟩
    l ++ [(hBfin.toFinset.exists_max_image s hBne).choose]
  else l

private lemma decreasingStep_pos {ι : Type*} (s : ι → ℝ)
    (hsum : Summable (fun i ↦ (s i) ^ 2)) (l : List ι) (h : ∃ a, 0 < s a ∧ a ∉ l) :
    ∃ m, 0 < s m ∧ m ∉ l ∧ decreasingStep s hsum l = l ++ [m] ∧
      ∀ a, 0 < s a → a ∉ l → s a ≤ s m := by
  classical
  set a₀ := h.choose
  have ha₀ := h.choose_spec
  set B : Set ι := {a : ι | a ∉ l ∧ s a₀ ≤ s a}
  have hBfin : B.Finite := (finite_ge_of_summable_sq hsum ha₀.1).subset fun _ hB ↦ hB.2
  have hBne : hBfin.toFinset.Nonempty := ⟨a₀, hBfin.mem_toFinset.mpr ⟨ha₀.2, le_rfl⟩⟩
  set m := (hBfin.toFinset.exists_max_image s hBne).choose
  have hm_spec := (hBfin.toFinset.exists_max_image s hBne).choose_spec
  have hmB' : m ∈ B := hBfin.mem_toFinset.mp hm_spec.1
  have heq : decreasingStep s hsum l = l ++ [m] := by
    unfold decreasingStep; simp only [dite_eq_left h]; rfl
  refine ⟨m, ha₀.1.trans_le hmB'.2, hmB'.1, heq, fun a _ hna ↦ ?_⟩
  by_cases hcmp : s a₀ ≤ s a
  · exact hm_spec.2 a (hBfin.mem_toFinset.mpr ⟨hna, hcmp⟩)
  · exact (le_of_not_ge hcmp).trans hmB'.2

private lemma decreasingStep_done {ι : Type*} (s : ι → ℝ)
    (hsum : Summable (fun i ↦ (s i) ^ 2)) (l : List ι) (hall : ∀ a, 0 < s a → a ∈ l) :
    decreasingStep s hsum l = l := by
  classical
  have hnot : ¬ ∃ a : ι, 0 < s a ∧ a ∉ l := fun ⟨a, ha, hna⟩ ↦ hna (hall a ha)
  unfold decreasingStep; simp only [dite_eq_right hnot]

private noncomputable def decreasingSeq {ι : Type*} (s : ι → ℝ)
    (hsum : Summable (fun i ↦ (s i) ^ 2)) : ℕ → List ι
  | 0 => []
  | n + 1 => decreasingStep s hsum (decreasingSeq s hsum n)

private lemma decreasingSeq_len_le {ι : Type*} (s : ι → ℝ)
    (hsum : Summable (fun i ↦ (s i) ^ 2)) (n : ℕ) :
    (decreasingSeq s hsum n).length ≤ n := by
  induction n with
  | zero => simp [decreasingSeq]
  | succ n ih =>
    change (decreasingStep s hsum (decreasingSeq s hsum n)).length ≤ n + 1
    rcases Classical.em (∃ a, 0 < s a ∧ a ∉ decreasingSeq s hsum n) with h | h
    · obtain ⟨_, _, _, heq, _⟩ := decreasingStep_pos s hsum _ h
      rw [heq, List.length_append]; simp; omega
    · push Not at h
      rw [decreasingStep_done s hsum _ h]; omega

private lemma exists_decreasing_enum {ι : Type*} {s : ι → ℝ}
    (hsum : Summable (fun i ↦ (s i) ^ 2)) :
    ∃ (t : ℕ → ℝ) (e : {n : ℕ // 0 < t n} ≃ {i : ι // 0 < s i}),
      Antitone t ∧ (∀ n, 0 ≤ t n) ∧ (∀ n, s (e n).val = t n.val) := by
  classical
  let L : ℕ → List ι := decreasingSeq s hsum
  have hL_succ : ∀ n, L (n + 1) = decreasingStep s hsum (L n) := fun _ ↦ rfl
  have hlen_le : ∀ n, (L n).length ≤ n := decreasingSeq_len_le s hsum
  have hinv : ∀ n, (∀ a ∈ L n, 0 < s a) ∧ ((L n).length < n → ∀ a, 0 < s a → a ∈ L n) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [L, decreasingSeq], by omega⟩
    | succ n ih =>
      obtain ⟨hpos, hshort⟩ := ih
      rw [hL_succ]
      rcases Classical.em (∀ a, 0 < s a → a ∈ L n) with hall | hall
      · rw [decreasingStep_done s hsum (L n) hall]; exact ⟨hpos, fun _ ↦ hall⟩
      · push Not at hall
        obtain ⟨a, ha, hna⟩ := hall
        obtain ⟨m, hmpos, _, heq, _⟩ := decreasingStep_pos s hsum (L n) ⟨a, ha, hna⟩
        have hlen_n : (L n).length = n := by
          have := hlen_le n; by_contra hne; exact hna (hshort (by omega) a ha)
        rw [heq]
        refine ⟨fun b hb ↦ ?_, fun hlt ↦ by rw [List.length_append] at hlt; simp at hlt; omega⟩
        rcases List.mem_append.mp hb with hb' | hb'
        · exact hpos b hb'
        · exact (List.mem_singleton.mp hb').symm ▸ hmpos
  have hlen_eq_of_not : ∀ n a, 0 < s a → a ∉ L n → (L n).length = n := fun n a ha hna ↦ by
    have := hlen_le n; by_contra hne; exact hna ((hinv n).2 (by omega) a ha)
  have hprefix : ∀ m n, m ≤ n → ∀ k < (L m).length, (L m)[k]? = (L n)[k]? := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | @step r hmr ih =>
      intro k hk
      rw [ih k hk, hL_succ]
      have hlen_mr : (L m).length ≤ (L r).length := by
        clear ih hk
        induction hmr with
        | refl => exact le_rfl
        | @step q _ ihq =>
          rw [hL_succ]
          rcases Classical.em (∃ a, 0 < s a ∧ a ∉ L q) with hq | hq
          · obtain ⟨_, _, _, heq, _⟩ := decreasingStep_pos s hsum (L q) hq
            rw [heq, List.length_append]; simp; omega
          · push Not at hq; rw [decreasingStep_done s hsum (L q) hq]; exact ihq
      rcases Classical.em (∃ a, 0 < s a ∧ a ∉ L r) with hr | hr
      · obtain ⟨_, _, _, heq, _⟩ := decreasingStep_pos s hsum (L r) hr
        rw [heq, List.getElem?_append_left (hk.trans_le hlen_mr)]
      · push Not at hr; rw [decreasingStep_done s hsum (L r) hr]
  let g : ℕ → Option ι := fun n ↦ (L (n + 1))[n]?
  let t : ℕ → ℝ := fun n ↦ match g n with | some i => s i | none => 0
  have hg_pos : ∀ n i, g n = some i → 0 < s i := fun n i h ↦
    (hinv (n + 1)).1 i (List.mem_of_getElem? h)
  have hg_not_prev : ∀ n i, g n = some i → i ∉ L n := fun n i hgn ↦ by
    have hlt : n < (L (n + 1)).length := (List.getElem?_eq_some_iff.mp hgn).1
    rcases Classical.em (∀ a, 0 < s a → a ∈ L n) with hall | hall
    · rw [hL_succ, decreasingStep_done s hsum (L n) hall] at hlt
      have := hlen_le n; omega
    · push Not at hall
      obtain ⟨a, ha, hna⟩ := hall
      obtain ⟨m, _, hmnot, heq, _⟩ := decreasingStep_pos s hsum (L n) ⟨a, ha, hna⟩
      have hlen_n := hlen_eq_of_not n a ha hna
      have hgn' : (L n ++ [m])[n]? = some i := by rwa [← heq, ← hL_succ]
      rw [List.getElem?_append_right (by omega), hlen_n, Nat.sub_self] at hgn'
      exact (Option.some.inj (by simpa using hgn')) ▸ hmnot
  have hinj : ∀ m n i j, m ≠ n → g m = some i → g n = some j → i ≠ j := by
    intro m n i j hmn hgm hgn hij; subst hij
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hg_not_prev n i hgn (List.mem_of_getElem?
        ((hprefix (m + 1) n hlt m (List.getElem?_eq_some_iff.mp hgm).1).symm.trans hgm))
    · exact hg_not_prev m i hgm (List.mem_of_getElem?
        ((hprefix (n + 1) m hgt n (List.getElem?_eq_some_iff.mp hgn).1).symm.trans hgn))
  have htnn : ∀ n, 0 ≤ t n := fun n ↦ by
    cases hgn : g n with
    | none => simp [t, hgn]
    | some i => simp only [t, hgn]; exact (hg_pos n i hgn).le
  have hanti : Antitone t := fun m n hmn ↦ by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · cases hgn : g n with
      | none => simp only [t, hgn]; exact htnn m
      | some j =>
        have hjpos : 0 < s j := hg_pos n j hgn
        have hjnot : j ∉ L m := fun hmem ↦ by
          obtain ⟨k, hk, hk_eq⟩ := List.getElem_of_mem hmem
          have hget : (L m)[k]? = some j := by simp [List.getElem?_eq_getElem hk, hk_eq]
          exact hg_not_prev n j hgn
            (List.mem_of_getElem? ((hprefix m n hlt.le k hk).symm.trans hget))
        obtain ⟨i, _, _, heq, hmx⟩ := decreasingStep_pos s hsum (L m) ⟨j, hjpos, hjnot⟩
        have hlen_m := hlen_eq_of_not m j hjpos hjnot
        have hgm : g m = some i := by
          change (L (m + 1))[m]? = some i
          rw [hL_succ, heq, List.getElem?_append_right (by omega), hlen_m, Nat.sub_self]; simp
        simp only [t, hgm, hgn]; exact hmx j hjpos hjnot
  have hsurj : ∀ i, 0 < s i → ∃ n, g n = some i := fun i hi ↦ by
    by_contra hnot; push Not at hnot
    have hnotL : ∀ n, i ∉ L n := fun n ↦ by
      induction n with
      | zero => simp [L, decreasingSeq]
      | succ n ih =>
        rw [hL_succ]
        rcases Classical.em (∀ a, 0 < s a → a ∈ L n) with hall | hall
        · rw [decreasingStep_done s hsum (L n) hall]; exact ih
        · push Not at hall
          obtain ⟨a, ha, hna⟩ := hall
          obtain ⟨m, _, _, heq, _⟩ := decreasingStep_pos s hsum (L n) ⟨a, ha, hna⟩
          have hlen_n := hlen_eq_of_not n a ha hna
          rw [heq]; intro hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · exact ih h1
          · apply hnot n; change (L (n + 1))[n]? = some i
            rw [hL_succ, heq, List.getElem?_append_right (by omega),
              hlen_n, Nat.sub_self, List.mem_singleton.mp h2]; simp
    have hex : ∀ n, ∃ j, g n = some j ∧ s i ≤ s j := fun n ↦ by
      obtain ⟨m, _, _, heq, hmx⟩ := decreasingStep_pos s hsum (L n) ⟨i, hi, hnotL n⟩
      have hlen_n := hlen_eq_of_not n i hi (hnotL n)
      refine ⟨m, ?_, hmx i hi (hnotL n)⟩
      change (L (n + 1))[n]? = some m
      rw [hL_succ, heq, List.getElem?_append_right (by omega), hlen_n, Nat.sub_self]; simp
    have hf_inj : Function.Injective (fun n ↦ (hex n).choose) := fun m n hmn ↦ by
      by_contra hne; exact hinj m n _ _ hne (hex m).choose_spec.1 (hex n).choose_spec.1 hmn
    exact (Set.infinite_range_of_injective hf_inj)
      ((finite_ge_of_summable_sq hsum hi).subset
        (Set.range_subset_iff.mpr fun n ↦ (hex n).choose_spec.2))
  have ht_pos_iff : ∀ n, 0 < t n ↔ ∃ i, g n = some i := fun n ↦ by
    cases hgn : g n with
    | none => simp [t, hgn]
    | some i => simp [t, hgn, hg_pos n i hgn]
  let e : {n : ℕ // 0 < t n} ≃ {i : ι // 0 < s i} :=
    { toFun := fun n ↦
        ⟨((ht_pos_iff n.val).mp n.property).choose,
          hg_pos n.val _ ((ht_pos_iff n.val).mp n.property).choose_spec⟩
      invFun := fun i ↦
        ⟨(hsurj i.val i.property).choose, (ht_pos_iff _).mpr ⟨i.val,
          (hsurj i.val i.property).choose_spec⟩⟩
      left_inv := fun n ↦ Subtype.ext <| by
        set i := ((ht_pos_iff n.val).mp n.property).choose
        have hgn := ((ht_pos_iff n.val).mp n.property).choose_spec
        by_contra hne
        exact hinj _ _ i i hne (hsurj i (hg_pos n.val i hgn)).choose_spec hgn rfl
      right_inv := fun i ↦ Subtype.ext <| by
        set n := (hsurj i.val i.property).choose
        have hgn := (hsurj i.val i.property).choose_spec
        exact Option.some.inj
          (((ht_pos_iff n).mp ((ht_pos_iff n).mpr ⟨i.val, hgn⟩)).choose_spec.symm.trans hgn) }
  refine ⟨t, e, hanti, htnn, fun n ↦ ?_⟩
  have hgn : g n.val = some (e n).val := ((ht_pos_iff n.val).mp n.property).choose_spec
  simp [t, hgn]

/-- Moon–Moser shelf-packing theorem for any family of nonnegative squares with finite total area:
the squares pack axis-parallel inside a square of side `√(2 * ∑' i, (s i)^2)`. -/
theorem exists_isAxisParallelSquarePacking_moonMoser {ι : Type*} {s : ι → ℝ}
    (hs_nonneg : ∀ i, 0 ≤ s i) (hsum : Summable (fun i ↦ (s i) ^ 2)) :
    HasAxisParallelSquarePacking s (Real.sqrt (2 * ∑' i, (s i) ^ 2)) := by
  classical
  obtain ⟨t, e, hanti, htnn, he_val⟩ := exists_decreasing_enum hsum
  have htsum_sub_s : ∑' i : {i : ι // 0 < s i}, (s i.val) ^ 2 = ∑' i : ι, (s i) ^ 2 := by
    refine tsum_subtype_eq_of_support_subset (s := {i : ι | 0 < s i}) (f := fun i ↦ (s i) ^ 2) ?_
    intro i hi
    rcases (hs_nonneg i).eq_or_lt with h0 | hlt
    · simp [Function.mem_support, ← h0] at hi
    · exact hlt
  have hsum_sub_t : Summable (fun n : {n : ℕ // 0 < t n} ↦ (t n.val) ^ 2) := by
    have hcomp : (fun n : {n : ℕ // 0 < t n} ↦ (t n.val) ^ 2) =
        (fun i : {i : ι // 0 < s i} ↦ (s i.val) ^ 2) ∘ e := by ext n; simp [he_val n]
    rw [hcomp]; exact (hsum.subtype _).comp_injective e.injective
  have hsum_t : Summable (fun n : ℕ ↦ (t n) ^ 2) := by
    have hind : Summable (Set.indicator {n : ℕ | 0 < t n} fun n ↦ (t n) ^ 2) :=
      (summable_subtype_iff_indicator (s := {n : ℕ | 0 < t n})
        (f := fun n ↦ (t n) ^ 2)).mp hsum_sub_t
    refine hind.congr fun n ↦ ?_
    by_cases hn : 0 < t n
    · exact Set.indicator_of_mem (show n ∈ {k : ℕ | 0 < t k} from hn) _
    · have h0 : t n = 0 := le_antisymm (not_lt.mp hn) (htnn n)
      rw [Set.indicator_of_notMem (show n ∉ {k : ℕ | 0 < t k} from hn), h0]; norm_num
  have htsum_eq : ∑' n : ℕ, (t n) ^ 2 = ∑' i : ι, (s i) ^ 2 := by
    have htsum_sub_t : ∑' n : {n : ℕ // 0 < t n}, (t n.val) ^ 2 = ∑' n : ℕ, (t n) ^ 2 := by
      refine tsum_subtype_eq_of_support_subset (s := {n : ℕ | 0 < t n}) (f := fun n ↦ (t n) ^ 2) ?_
      intro n hn
      rcases (htnn n).eq_or_lt with h0 | hlt
      · have : t n = 0 := h0.symm; simp [Function.mem_support, this] at hn
      · exact hlt
    rw [← htsum_sub_t, ← htsum_sub_s]
    calc
      ∑' n : {n : ℕ // 0 < t n}, (t n.val) ^ 2
          = ∑' n : {n : ℕ // 0 < t n}, (s (e n).val) ^ 2 := by congr 1; ext n; rw [he_val n]
      _ = ∑' i : {i : ι // 0 < s i}, (s i.val) ^ 2 :=
            e.tsum_eq (fun i : {i : ι // 0 < s i} ↦ (s i.val) ^ 2)
  have hpack_t := exists_isAxisParallelSquarePacking_moonMoser_antitone hanti htnn hsum_t
  rw [htsum_eq] at hpack_t
  exact (hasAxisParallelSquarePacking_iff_of_pos_support_equiv e he_val).mp hpack_t

/-- Moon–Moser shelf-packing theorem for any finite family of nonnegative squares. -/
theorem exists_isAxisParallelSquarePacking_moonMoser_fin {ι : Type*} [Fintype ι] {s : ι → ℝ}
    (hs_nonneg : ∀ i, 0 ≤ s i) :
    HasAxisParallelSquarePacking s (Real.sqrt (2 * ∑ i, (s i) ^ 2)) := by
  simpa [tsum_fintype] using
    exists_isAxisParallelSquarePacking_moonMoser hs_nonneg (hasSum_fintype _).summable

end MoonMoser

/-! ### Optimal square-packing side, truncation, and `ℓ²` decreasing cone -/

section OptimalSide

/-- The optimal side length `L*(s)` of an axis-parallel square containing a packing of squares
with side lengths `s`, defined as the infimum of all feasible container side lengths. -/
@[expose] noncomputable def optSquareSide {ι : Type*} (s : ι → ℝ) : ℝ :=
  sInf {L : ℝ | HasAxisParallelSquarePacking s L}

theorem optSquareSide_def {ι : Type*} (s : ι → ℝ) :
    optSquareSide s = sInf {L : ℝ | HasAxisParallelSquarePacking s L} := rfl

/-- Truncation of a sequence `s : ℕ → ℝ` to its first `n` entries, padded with zeros beyond `n`. -/
@[expose] def truncateSeq (n : ℕ) (s : ℕ → ℝ) : ℕ → ℝ :=
  fun i ↦ if i < n then s i else 0

theorem truncateSeq_def (n : ℕ) (s : ℕ → ℝ) :
    truncateSeq n s = fun i ↦ if i < n then s i else 0 := rfl

@[grind =]
theorem truncateSeq_apply (n : ℕ) (s : ℕ → ℝ) (i : ℕ) :
    truncateSeq n s i = if i < n then s i else 0 := rfl

theorem truncateSeq_of_lt {n i : ℕ} (s : ℕ → ℝ) (h : i < n) :
    truncateSeq n s i = s i := ite_eq_left h

theorem truncateSeq_of_ge {n i : ℕ} (s : ℕ → ℝ) (h : n ≤ i) :
    truncateSeq n s i = 0 := ite_eq_right (not_lt.mpr h)

@[simp]
theorem truncateSeq_zero (s : ℕ → ℝ) : truncateSeq 0 s = fun _ ↦ 0 := by
  ext i; simp [truncateSeq]

theorem truncateSeq_nonneg {n : ℕ} {s : ℕ → ℝ} (hs : ∀ i, 0 ≤ s i) (i : ℕ) :
    0 ≤ truncateSeq n s i := by
  by_cases h : i < n
  · simpa [truncateSeq, h] using hs i
  · simp [truncateSeq, h]

theorem truncateSeq_le {n : ℕ} {s : ℕ → ℝ} (hs : ∀ i, 0 ≤ s i) (i : ℕ) :
    truncateSeq n s i ≤ s i := by
  by_cases h : i < n
  · simp [truncateSeq, h]
  · simpa [truncateSeq, h] using hs i

theorem truncateSeq_le_of_le {m n : ℕ} {s : ℕ → ℝ} (hs : ∀ i, 0 ≤ s i) (hmn : m ≤ n) (i : ℕ) :
    truncateSeq m s i ≤ truncateSeq n s i := by
  by_cases hm : i < m
  · simp [truncateSeq, hm, hm.trans_le hmn]
  · simp only [truncateSeq, hm, ↓reduceIte]
    exact truncateSeq_nonneg hs i

/-- The closed convex cone of nonincreasing nonnegative sequences in `ℓ²(ℕ, ℝ)`. -/
@[expose] def ell2DecCone : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {s | Antitone (s : ℕ → ℝ) ∧ ∀ i, 0 ≤ s i}

theorem ell2DecCone_def :
    ell2DecCone = {s : lp (fun _ : ℕ ↦ ℝ) 2 | Antitone (s : ℕ → ℝ) ∧ ∀ i, 0 ≤ s i} := rfl

theorem mem_ell2DecCone_iff {s : lp (fun _ : ℕ ↦ ℝ) 2} :
    s ∈ ell2DecCone ↔ Antitone (s : ℕ → ℝ) ∧ ∀ i, 0 ≤ s i := Iff.rfl

/-- The zero sequence belongs to `ell2DecCone`. -/
theorem zero_mem_ell2DecCone : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ ell2DecCone :=
  ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- `ell2DecCone` is closed under addition. -/
theorem ell2DecCone_add_mem {s t : lp (fun _ : ℕ ↦ ℝ) 2}
    (hs : s ∈ ell2DecCone) (ht : t ∈ ell2DecCone) : s + t ∈ ell2DecCone :=
  ⟨fun _ _ h ↦ add_le_add (hs.1 h) (ht.1 h), fun i ↦ add_nonneg (hs.2 i) (ht.2 i)⟩

/-- `ell2DecCone` is closed under nonnegative scalar multiplication. -/
theorem ell2DecCone_smul_mem {c : ℝ} (hc : 0 ≤ c) {s : lp (fun _ : ℕ ↦ ℝ) 2}
    (hs : s ∈ ell2DecCone) : c • s ∈ ell2DecCone :=
  ⟨fun _ _ h ↦ mul_le_mul_of_nonneg_left (hs.1 h) hc, fun i ↦ mul_nonneg hc (hs.2 i)⟩

/-- `ell2DecCone` is a convex subset of `ℓ²(ℕ, ℝ)`. -/
theorem convex_ell2DecCone : Convex ℝ ell2DecCone :=
  fun _ hs _ ht _ _ ha hb _ ↦
    ell2DecCone_add_mem (ell2DecCone_smul_mem ha hs) (ell2DecCone_smul_mem hb ht)

/-- `ell2DecCone` is a closed subset of `ℓ²(ℕ, ℝ)`. -/
theorem isClosed_ell2DecCone : IsClosed ell2DecCone := by
  have heval : ∀ i : ℕ, Continuous (fun s : lp (fun _ : ℕ ↦ ℝ) 2 ↦ s i) := fun i ↦
    (lp.lipschitzWith_one_eval 2 i).continuous
  have heq : ell2DecCone =
      (⋂ i : ℕ, ⋂ j : ℕ, ⋂ (_ : i ≤ j), {s : lp (fun _ : ℕ ↦ ℝ) 2 | s j ≤ s i}) ∩
        (⋂ i : ℕ, {s : lp (fun _ : ℕ ↦ ℝ) 2 | 0 ≤ s i}) := by
    ext s
    simp only [mem_ell2DecCone_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Antitone]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (heval j) (heval i)).inter
    (isClosed_iInter fun i ↦ isClosed_le continuous_const (heval i))

/-- The set of feasible container sides for any family `s` is bounded below by `0`. -/
theorem bddBelow_hasAxisParallelSquarePacking {ι : Type*} (s : ι → ℝ) :
    BddBelow {L : ℝ | HasAxisParallelSquarePacking s L} :=
  ⟨0, fun _ h ↦ h.nonneg⟩

/-- The optimal square-packing side is always nonnegative. -/
theorem optSquareSide_nonneg {ι : Type*} (s : ι → ℝ) : 0 ≤ optSquareSide s :=
  Real.sInf_nonneg fun _ h ↦ h.nonneg

/-- Any feasible container side is an upper bound for `optSquareSide s`. -/
theorem optSquareSide_le_of_hasAxisParallelSquarePacking {ι : Type*} {s : ι → ℝ} {L : ℝ}
    (h : HasAxisParallelSquarePacking s L) : optSquareSide s ≤ L :=
  csInf_le (bddBelow_hasAxisParallelSquarePacking s) h

/-- Whenever `s` admits some packing, every container side strictly larger than `optSquareSide s`
also admits a packing. -/
theorem hasAxisParallelSquarePacking_of_optSquareSide_lt {ι : Type*} {s : ι → ℝ} {L : ℝ}
    (hne : ∃ L₀, HasAxisParallelSquarePacking s L₀) (hL : optSquareSide s < L) :
    HasAxisParallelSquarePacking s L := by
  have hne' : {L' : ℝ | HasAxisParallelSquarePacking s L'}.Nonempty := hne
  obtain ⟨L', hL'pack, hL'lt⟩ := exists_lt_of_csInf_lt hne' hL
  exact hL'pack.mono_side hL'lt.le

/-- Any nonnegative family admitting an axis-parallel packing in `[0, L]^2` is square-summable,
with total area at most `L^2`. -/
theorem summable_sq_and_tsum_le_of_hasAxisParallelSquarePacking {ι : Type*} {s : ι → ℝ} {L : ℝ}
    (hs : ∀ i, 0 ≤ s i) (h : HasAxisParallelSquarePacking s L) :
    Summable (fun i ↦ (s i) ^ 2) ∧ ∑' i, (s i) ^ 2 ≤ L ^ 2 := by
  obtain ⟨x, y, hxy⟩ := h
  have hfin : ∀ F : Finset ι, ∑ i ∈ F, (s i) ^ 2 ≤ L ^ 2 :=
    fun F ↦ sum_sq_le_sq_of_isAxisParallelSquarePacking hxy F fun i _ ↦ hs i
  have hsum : Summable (fun i ↦ (s i) ^ 2) := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- A nonnegative family admits an axis-parallel square packing in some finite square if and only
if its squared side lengths are summable. -/
theorem exists_hasAxisParallelSquarePacking_iff_summable_sq {ι : Type*} {s : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) :
    (∃ L, HasAxisParallelSquarePacking s L) ↔ Summable (fun i ↦ (s i) ^ 2) :=
  ⟨fun ⟨_, h⟩ ↦ (summable_sq_and_tsum_le_of_hasAxisParallelSquarePacking hs h).1,
    fun hsum ↦ ⟨_, exists_isAxisParallelSquarePacking_moonMoser hs hsum⟩⟩

/-- A nonnegative family admits an axis-parallel square packing in some finite square if and only
if it belongs to `ℓ²`. -/
theorem exists_hasAxisParallelSquarePacking_iff_memℓp {ι : Type*} {s : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) :
    (∃ L, HasAxisParallelSquarePacking s L) ↔ Memℓp s 2 := by
  rw [exists_hasAxisParallelSquarePacking_iff_summable_sq hs,
    memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hfun : (fun i ↦ ‖s i‖ ^ (2 : ENNReal).toReal) = fun i ↦ (s i) ^ 2 := by
    ext i; simp [Real.norm_eq_abs, sq_abs]
  rw [hfun]

private lemma mem_of_mapClusterPt_eventually {α β : Type*} [TopologicalSpace β]
    {f : α → β} {l : Filter α} {b : β} {S : Set β}
    (hcl : MapClusterPt b l f) (hS : IsClosed S) (hev : ∀ᶠ n in l, f n ∈ S) : b ∈ S := by
  have hle : Filter.map f l ≤ 𝓟 S := Filter.tendsto_principal.mpr hev
  rw [← hS.closure_eq, mem_closure_iff_clusterPt]
  exact ClusterPt.mono hcl hle

private lemma isClosed_containment_set {ι : Type*} (s : ι → ℝ) (i : ι) :
    IsClosed {p : ℝ × (ι → ℝ) × (ι → ℝ) |
      0 ≤ p.2.1 i ∧ p.2.1 i + s i ≤ p.1 ∧ 0 ≤ p.2.2 i ∧ p.2.2 i + s i ≤ p.1} := by
  have hL : Continuous (fun p : ℝ × (ι → ℝ) × (ι → ℝ) ↦ p.1) := continuous_fst
  have hx : Continuous (fun p : ℝ × (ι → ℝ) × (ι → ℝ) ↦ p.2.1 i) :=
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have hy : Continuous (fun p : ℝ × (ι → ℝ) × (ι → ℝ) ↦ p.2.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  exact (isClosed_le continuous_const hx).inter
    ((isClosed_le (hx.add continuous_const) hL).inter
      ((isClosed_le continuous_const hy).inter (isClosed_le (hy.add continuous_const) hL)))

private lemma isClosed_separation_set {ι : Type*} (s : ι → ℝ) (i j : ι) :
    IsClosed {p : ℝ × (ι → ℝ) × (ι → ℝ) |
      p.2.1 i + s i ≤ p.2.1 j ∨ p.2.1 j + s j ≤ p.2.1 i ∨
      p.2.2 i + s i ≤ p.2.2 j ∨ p.2.2 j + s j ≤ p.2.2 i} := by
  have hxi : Continuous (fun p : ℝ × (ι → ℝ) × (ι → ℝ) ↦ p.2.1 i) :=
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have hxj : Continuous (fun p : ℝ × (ι → ℝ) × (ι → ℝ) ↦ p.2.1 j) :=
    (continuous_apply j).comp (continuous_fst.comp continuous_snd)
  have hyi : Continuous (fun p : ℝ × (ι → ℝ) × (ι → ℝ) ↦ p.2.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  have hyj : Continuous (fun p : ℝ × (ι → ℝ) × (ι → ℝ) ↦ p.2.2 j) :=
    (continuous_apply j).comp (continuous_snd.comp continuous_snd)
  exact (isClosed_le (hxi.add continuous_const) hxj).union
    ((isClosed_le (hxj.add continuous_const) hxi).union
      ((isClosed_le (hyi.add continuous_const) hyj).union
        (isClosed_le (hyj.add continuous_const) hyi)))

private lemma exists_bounded_packing {ι : Type*} {s : ι → ℝ} {L B : ℝ}
    (hpack : HasAxisParallelSquarePacking s L) (hLB : L ≤ B) :
    ∃ x y : ι → ℝ, IsAxisParallelSquarePacking s L x y ∧
      (∀ i, x i ∈ Set.Icc 0 B) ∧ (∀ i, y i ∈ Set.Icc 0 B) := by
  classical
  obtain ⟨x, y, hxy⟩ := hpack
  have hB : 0 ≤ B := hxy.1.trans hLB
  refine ⟨fun i ↦ if 0 < s i then x i else 0, fun i ↦ if 0 < s i then y i else 0,
    ⟨hxy.1, fun i hi ↦ by simp only [ite_eq_left hi]; exact hxy.2.1 i hi,
      fun i j hij hi hj ↦ by
        simp only [ite_eq_left hi, ite_eq_left hj]; exact hxy.2.2 i j hij hi hj⟩,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : 0 < s i
    · obtain ⟨hx0, hxL, _, _⟩ := hxy.2.1 i hi
      simp only [ite_eq_left hi, Set.mem_Icc]; exact ⟨hx0, by linarith⟩
    · simp only [ite_eq_right hi, Set.mem_Icc]; exact ⟨le_rfl, hB⟩
  · by_cases hi : 0 < s i
    · obtain ⟨_, _, hy0, hyL⟩ := hxy.2.1 i hi
      simp only [ite_eq_left hi, Set.mem_Icc]; exact ⟨hy0, by linarith⟩
    · simp only [ite_eq_right hi, Set.mem_Icc]; exact ⟨le_rfl, hB⟩

/-- Optimal attainment: whenever a family `s` admits some axis-parallel square packing, the
infimum `optSquareSide s` is attained by a genuine axis-parallel packing. -/
theorem hasAxisParallelSquarePacking_optSquareSide_of_exists {ι : Type*} {s : ι → ℝ}
    (hne : ∃ L, HasAxisParallelSquarePacking s L) :
    HasAxisParallelSquarePacking s (optSquareSide s) := by
  classical
  set Lstar : ℝ := optSquareSide s
  set B : ℝ := Lstar + 1
  have hLstar_nn : 0 ≤ Lstar := optSquareSide_nonneg s
  have hex : ∀ n : ℕ, ∃ x y : ι → ℝ,
      IsAxisParallelSquarePacking s (Lstar + 1 / (n + 1 : ℝ)) x y ∧
      (∀ i, x i ∈ Set.Icc 0 B) ∧ (∀ i, y i ∈ Set.Icc 0 B) := fun n ↦ by
    have hinv_pos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hinv_le : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact exists_bounded_packing
      (hasAxisParallelSquarePacking_of_optSquareSide_lt hne (by linarith)) (by linarith)
  let q : ℕ → ℝ × (ι → ℝ) × (ι → ℝ) :=
    fun n ↦ (Lstar + 1 / (n + 1 : ℝ), (hex n).choose, (hex n).choose_spec.choose)
  let K : Set (ℝ × (ι → ℝ) × (ι → ℝ)) :=
    Set.Icc Lstar B ×ˢ
      ((Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) B) ×ˢ
        (Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) B))
  have hK : IsCompact K :=
    isCompact_Icc.prod ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  have hqK : Filter.map q atTop ≤ 𝓟 K := Filter.tendsto_principal.mpr <|
    Eventually.of_forall fun n : ℕ ↦ by
      have hinv_le : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hinv_nn : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) := by positivity
      exact ⟨⟨by linarith, by linarith⟩,
        fun i _ ↦ (hex n).choose_spec.choose_spec.2.1 i,
        fun i _ ↦ (hex n).choose_spec.choose_spec.2.2 i⟩
  obtain ⟨⟨Llim, x, y⟩, _, hcl⟩ := hK.exists_mapClusterPt hqK
  have hL_tendsto : Tendsto (fun n : ℕ ↦ Lstar + 1 / ((n : ℝ) + 1)) atTop (𝓝 Lstar) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h0
  have hL_eq : Llim = Lstar := by
    have hcl1 : ClusterPt Llim (Filter.map (fun n : ℕ ↦ Lstar + 1 / ((n : ℝ) + 1)) atTop) :=
      hcl.map continuous_fst.continuousAt tendsto_map
    have hne_bot : (𝓝 Llim ⊓ 𝓝 Lstar).NeBot := hcl1.mono hL_tendsto
    exact eq_of_nhds_neBot hne_bot
  subst hL_eq
  refine ⟨x, y, hLstar_nn, ?_, ?_⟩
  · intro i hi
    exact mem_of_mapClusterPt_eventually hcl (isClosed_containment_set s i)
      (Eventually.of_forall fun n ↦ (hex n).choose_spec.choose_spec.1.2.1 i hi)
  · intro i j hij hi hj
    exact mem_of_mapClusterPt_eventually hcl (isClosed_separation_set s i j)
      (Eventually.of_forall fun n ↦ (hex n).choose_spec.choose_spec.1.2.2 i j hij hi hj)

/-- Finite attainment: every finite family of nonnegative squares attains its optimal side length
`optSquareSide s`. -/
theorem hasAxisParallelSquarePacking_optSquareSide_finite {ι : Type*} [Finite ι] {s : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) : HasAxisParallelSquarePacking s (optSquareSide s) := by
  have := Fintype.ofFinite ι
  exact hasAxisParallelSquarePacking_optSquareSide_of_exists
    ⟨_, exists_isAxisParallelSquarePacking_moonMoser_fin hs⟩

/-- Infinite attainment: every nonnegative square-summable sequence attains its optimal side
length `optSquareSide s`. -/
theorem hasAxisParallelSquarePacking_optSquareSide {s : ℕ → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hsum : Summable (fun i ↦ (s i) ^ 2)) :
    HasAxisParallelSquarePacking s (optSquareSide s) :=
  hasAxisParallelSquarePacking_optSquareSide_of_exists
    ⟨_, exists_isAxisParallelSquarePacking_moonMoser hs hsum⟩

/-- Closed-interval characterization of feasible container sides for a nonnegative
square-summable sequence. -/
theorem optSquareSide_le_iff {s : ℕ → ℝ} {L : ℝ}
    (hs : ∀ i, 0 ≤ s i) (hsum : Summable (fun i ↦ (s i) ^ 2)) :
    optSquareSide s ≤ L ↔ HasAxisParallelSquarePacking s L :=
  ⟨fun hL ↦ (hasAxisParallelSquarePacking_optSquareSide hs hsum).mono_side hL,
    optSquareSide_le_of_hasAxisParallelSquarePacking⟩

/-- Closed-interval characterization of feasible container sides for a finite family of
nonnegative squares. -/
theorem optSquareSide_le_iff_of_finite {ι : Type*} [Finite ι] {s : ι → ℝ} {L : ℝ}
    (hs : ∀ i, 0 ≤ s i) :
    optSquareSide s ≤ L ↔ HasAxisParallelSquarePacking s L :=
  ⟨fun hL ↦ (hasAxisParallelSquarePacking_optSquareSide_finite hs).mono_side hL,
    optSquareSide_le_of_hasAxisParallelSquarePacking⟩

private lemma hasAxisParallelSquarePacking_truncateSeq_iff (n : ℕ) (s : ℕ → ℝ) (L : ℝ) :
    HasAxisParallelSquarePacking (truncateSeq n s) L ↔
      HasAxisParallelSquarePacking (fun i : Fin n ↦ s i) L := by
  have hcomp : truncateSeq n s ∘ (Fin.val : Fin n → ℕ) = fun i : Fin n ↦ s i := by
    ext i; simp [truncateSeq, i.isLt]
  constructor
  · intro h; rw [← hcomp]; exact h.comp_injective Fin.val_injective
  · intro h
    refine HasAxisParallelSquarePacking.of_zero_outside Fin.val_injective (fun i hi ↦ ?_)
      (hcomp.symm ▸ h)
    have hge : n ≤ i := by by_contra hlt; exact hi ⟨⟨i, not_le.mp hlt⟩, rfl⟩
    simp [truncateSeq, not_lt.mpr hge]

/-- Truncating a sequence `s : ℕ → ℝ` to its first `n` entries has the exact same optimal side
length as the finite `Fin n`-indexed tuple `fun i : Fin n ↦ s i`. -/
theorem optSquareSide_truncateSeq_eq_fin (n : ℕ) (s : ℕ → ℝ) :
    optSquareSide (truncateSeq n s) = optSquareSide (fun i : Fin n ↦ s i) := by
  have hset :
      {L : ℝ | HasAxisParallelSquarePacking (truncateSeq n s) L} =
        {L : ℝ | HasAxisParallelSquarePacking (fun i : Fin n ↦ s i) L} := by
    ext L; exact hasAxisParallelSquarePacking_truncateSeq_iff n s L
  simp only [optSquareSide, hset]

/-- The optimal side length of the all-zero family is `0`. -/
theorem optSquareSide_zero {ι : Type*} :
    optSquareSide (fun _ : ι ↦ (0 : ℝ)) = 0 :=
  le_antisymm
    (optSquareSide_le_of_hasAxisParallelSquarePacking (hasAxisParallelSquarePacking_zero le_rfl))
    (optSquareSide_nonneg _)

/-- Coordinatewise monotonicity of `optSquareSide` whenever the dominating family admits a
packing. -/
theorem optSquareSide_mono_of_exists {ι : Type*} {s t : ι → ℝ}
    (hst : ∀ i, s i ≤ t i) (ht : ∃ L, HasAxisParallelSquarePacking t L) :
    optSquareSide s ≤ optSquareSide t :=
  optSquareSide_le_of_hasAxisParallelSquarePacking
    ((hasAxisParallelSquarePacking_optSquareSide_of_exists ht).mono_sides hst)

/-- Coordinatewise monotonicity of `optSquareSide` for square-summable nonnegative families. -/
theorem optSquareSide_mono {ι : Type*} {s t : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hst : ∀ i, s i ≤ t i) (ht : Summable (fun i ↦ (t i) ^ 2)) :
    optSquareSide s ≤ optSquareSide t :=
  optSquareSide_mono_of_exists hst
    ⟨_, exists_isAxisParallelSquarePacking_moonMoser (fun i ↦ (hs i).trans (hst i)) ht⟩

/-- Coordinatewise monotonicity of `optSquareSide` for finite families of nonnegative squares. -/
theorem optSquareSide_mono_of_finite {ι : Type*} [Finite ι] {s t : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hst : ∀ i, s i ≤ t i) :
    optSquareSide s ≤ optSquareSide t := by
  have := Fintype.ofFinite ι
  exact optSquareSide_mono_of_exists hst
    ⟨_, exists_isAxisParallelSquarePacking_moonMoser_fin (fun i ↦ (hs i).trans (hst i))⟩

/-- The sequence of truncated optimal side lengths is nondecreasing. -/
theorem monotone_optSquareSide_truncateSeq (s : ℕ → ℝ) (hs : ∀ i, 0 ≤ s i) :
    Monotone (fun n ↦ optSquareSide (truncateSeq n s)) := fun _ n hmn ↦
  optSquareSide_mono_of_exists (truncateSeq_le_of_le hs hmn)
    ⟨_, (hasAxisParallelSquarePacking_truncateSeq_iff n s _).mpr
      (hasAxisParallelSquarePacking_optSquareSide_finite fun i : Fin n ↦ hs i)⟩

/-- The optimal side length of a nonnegative square-summable sequence equals the supremum of the
optimal side lengths of its finite truncations. -/
theorem optSquareSide_eq_iSup_truncateSeq {s : ℕ → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hsum : Summable (fun i ↦ (s i) ^ 2)) :
    optSquareSide s = ⨆ n : ℕ, optSquareSide (truncateSeq n s) := by
  classical
  have hle_each : ∀ n : ℕ, optSquareSide (truncateSeq n s) ≤ optSquareSide s := fun n ↦
    optSquareSide_mono (truncateSeq_nonneg hs) (truncateSeq_le hs) hsum
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ optSquareSide (truncateSeq n s)) :=
    ⟨optSquareSide s, by rintro _ ⟨n, rfl⟩; exact hle_each n⟩
  set B : ℝ := ⨆ n : ℕ, optSquareSide (truncateSeq n s)
  have hB_le : B ≤ optSquareSide s := ciSup_le hle_each
  have hB_nn : 0 ≤ B := (optSquareSide_nonneg (truncateSeq 0 s)).trans (le_ciSup hbdd 0)
  have hex : ∀ n : ℕ, ∃ x y : ℕ → ℝ,
      IsAxisParallelSquarePacking (truncateSeq n s) B x y ∧
      (∀ i, x i ∈ Set.Icc 0 B) ∧ (∀ i, y i ∈ Set.Icc 0 B) := fun n ↦ by
    have hpack_fin : HasAxisParallelSquarePacking (fun i : Fin n ↦ s i)
        (optSquareSide (truncateSeq n s)) := by
      rw [optSquareSide_truncateSeq_eq_fin]
      exact hasAxisParallelSquarePacking_optSquareSide_finite fun i ↦ hs i
    exact exists_bounded_packing
      (((hasAxisParallelSquarePacking_truncateSeq_iff n s _).mpr hpack_fin).mono_side
        (le_ciSup hbdd n)) le_rfl
  let q : ℕ → ℝ × (ℕ → ℝ) × (ℕ → ℝ) :=
    fun n ↦ (B, (hex n).choose, (hex n).choose_spec.choose)
  let K : Set (ℝ × (ℕ → ℝ) × (ℕ → ℝ)) :=
    {B} ×ˢ
      ((Set.pi Set.univ fun _ : ℕ ↦ Set.Icc (0 : ℝ) B) ×ˢ
        (Set.pi Set.univ fun _ : ℕ ↦ Set.Icc (0 : ℝ) B))
  have hK : IsCompact K :=
    isCompact_singleton.prod ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  have hqK : Filter.map q atTop ≤ 𝓟 K := Filter.tendsto_principal.mpr <|
    Eventually.of_forall fun n : ℕ ↦
      ⟨rfl, fun i _ ↦ (hex n).choose_spec.choose_spec.2.1 i,
        fun i _ ↦ (hex n).choose_spec.choose_spec.2.2 i⟩
  obtain ⟨⟨Blim, x, y⟩, hmemK, hcl⟩ := hK.exists_mapClusterPt hqK
  have hBeq : Blim = B := hmemK.1
  subst hBeq
  have hpackB : HasAxisParallelSquarePacking s B := by
    refine ⟨x, y, hB_nn, ?_, ?_⟩
    · intro i hi
      refine mem_of_mapClusterPt_eventually hcl (isClosed_containment_set s i) ?_
      filter_upwards [eventually_ge_atTop (i + 1)] with n hn
      have htr : truncateSeq n s i = s i := truncateSeq_of_lt s (Nat.lt_of_succ_le hn)
      have hcont := (hex n).choose_spec.choose_spec.1.2.1 i (htr.symm ▸ hi)
      rw [htr] at hcont; exact hcont
    · intro i j hij hi hj
      refine mem_of_mapClusterPt_eventually hcl (isClosed_separation_set s i j) ?_
      filter_upwards [eventually_ge_atTop (max i j + 1)] with n hn
      have htri : truncateSeq n s i = s i :=
        truncateSeq_of_lt s ((le_max_left i j).trans_lt (Nat.lt_of_succ_le hn))
      have htrj : truncateSeq n s j = s j :=
        truncateSeq_of_lt s ((le_max_right i j).trans_lt (Nat.lt_of_succ_le hn))
      have hsep := (hex n).choose_spec.choose_spec.1.2.2 i j hij
        (htri.symm ▸ hi) (htrj.symm ▸ hj)
      rw [htri, htrj] at hsep; exact hsep
  exact le_antisymm (optSquareSide_le_of_hasAxisParallelSquarePacking hpackB) hB_le

/-- Truncation limit: the optimal side lengths of the finite truncations converge to
`optSquareSide s` as `n → ∞`. -/
theorem tendsto_optSquareSide_truncateSeq {s : ℕ → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hsum : Summable (fun i ↦ (s i) ^ 2)) :
    Tendsto (fun n ↦ optSquareSide (truncateSeq n s)) atTop (𝓝 (optSquareSide s)) := by
  rw [optSquareSide_eq_iSup_truncateSeq hs hsum]
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ optSquareSide (truncateSeq n s)) :=
    ⟨optSquareSide s, by
      rintro _ ⟨n, rfl⟩
      exact optSquareSide_mono (truncateSeq_nonneg hs) (truncateSeq_le hs) hsum⟩
  exact tendsto_atTop_ciSup (monotone_optSquareSide_truncateSeq s hs) hbdd

/-- Positive homogeneity of `optSquareSide` whenever `s` admits some packing. -/
theorem optSquareSide_smul_of_exists {ι : Type*} {s : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hne : ∃ L, HasAxisParallelSquarePacking s L) :
    optSquareSide (fun i ↦ c * s i) = c * optSquareSide s := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp [optSquareSide_zero]
  · have hpack_s := hasAxisParallelSquarePacking_optSquareSide_of_exists hne
    have hle : optSquareSide (fun i ↦ c * s i) ≤ c * optSquareSide s :=
      optSquareSide_le_of_hasAxisParallelSquarePacking (hpack_s.smul hcpos.le)
    have hpack_cs := hasAxisParallelSquarePacking_optSquareSide_of_exists ⟨_, hpack_s.smul hcpos.le⟩
    have hpack_back : HasAxisParallelSquarePacking s (c⁻¹ * optSquareSide (fun i ↦ c * s i)) := by
      have h := hpack_cs.smul (inv_nonneg.mpr hcpos.le)
      have hfun : (fun i ↦ c⁻¹ * (c * s i)) = s := by ext i; field_simp [hcpos.ne']
      rwa [hfun] at h
    have hge : c * optSquareSide s ≤ optSquareSide (fun i ↦ c * s i) := by
      have h2 := mul_le_mul_of_nonneg_left
        (optSquareSide_le_of_hasAxisParallelSquarePacking hpack_back) hcpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at h2
    exact le_antisymm hle hge

/-- Positive homogeneity of `optSquareSide` for nonnegative square-summable families. -/
theorem optSquareSide_smul_nonneg {ι : Type*} {s : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hs : ∀ i, 0 ≤ s i) (hsum : Summable (fun i ↦ (s i) ^ 2)) :
    optSquareSide (fun i ↦ c * s i) = c * optSquareSide s :=
  optSquareSide_smul_of_exists hc ⟨_, exists_isAxisParallelSquarePacking_moonMoser hs hsum⟩

/-- Positive homogeneity of `optSquareSide` for finite families of nonnegative squares. -/
theorem optSquareSide_smul_nonneg_of_finite {ι : Type*} [Finite ι] {s : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hs : ∀ i, 0 ≤ s i) :
    optSquareSide (fun i ↦ c * s i) = c * optSquareSide s := by
  have := Fintype.ofFinite ι
  exact optSquareSide_smul_of_exists hc ⟨_, exists_isAxisParallelSquarePacking_moonMoser_fin hs⟩

/-- Area lower bound for `optSquareSide`: `√(∑' i, (s i)^2) ≤ optSquareSide s`. -/
theorem sqrt_tsum_sq_le_optSquareSide {ι : Type*} {s : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hsum : Summable (fun i ↦ (s i) ^ 2)) :
    Real.sqrt (∑' i, (s i) ^ 2) ≤ optSquareSide s := by
  have hpack := hasAxisParallelSquarePacking_optSquareSide_of_exists
    ⟨_, exists_isAxisParallelSquarePacking_moonMoser hs hsum⟩
  have hle := (summable_sq_and_tsum_le_of_hasAxisParallelSquarePacking hs hpack).2
  calc
    Real.sqrt (∑' i, (s i) ^ 2) ≤ Real.sqrt ((optSquareSide s) ^ 2) := Real.sqrt_le_sqrt hle
    _ = optSquareSide s := Real.sqrt_sq (optSquareSide_nonneg s)

/-- Moon–Moser upper bound for `optSquareSide`:
`optSquareSide s ≤ √2 * √(∑' i, (s i)^2)`. -/
theorem optSquareSide_le_sqrt_two_mul {ι : Type*} {s : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hsum : Summable (fun i ↦ (s i) ^ 2)) :
    optSquareSide s ≤ Real.sqrt 2 * Real.sqrt (∑' i, (s i) ^ 2) := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact optSquareSide_le_of_hasAxisParallelSquarePacking
    (exists_isAxisParallelSquarePacking_moonMoser hs hsum)

private lemma lp_two_summable_sq {ι : Type*} (s : lp (fun _ : ι ↦ ℝ) 2) :
    Summable (fun i ↦ (s i) ^ 2) := by
  have h := (lp.memℓp s).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  refine h.congr fun i ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

private lemma lp_two_norm_eq_sqrt_tsum_sq {ι : Type*} (s : lp (fun _ : ι ↦ ℝ) 2) :
    ‖s‖ = Real.sqrt (∑' i, (s i) ^ 2) := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal), Real.sqrt_eq_rpow]
  congr 1
  · congr 1; ext i; simp [Real.norm_eq_abs, sq_abs]

/-- For any nonnegative element `s ∈ ℓ²`, the `ℓ²` norm bounds `optSquareSide s` from below. -/
theorem norm_le_optSquareSide {ι : Type*} (s : lp (fun _ : ι ↦ ℝ) 2) (hs : ∀ i, 0 ≤ s i) :
    ‖s‖ ≤ optSquareSide (s : ι → ℝ) := by
  rw [lp_two_norm_eq_sqrt_tsum_sq s]
  exact sqrt_tsum_sq_le_optSquareSide hs (lp_two_summable_sq s)

/-- For any nonnegative element `s ∈ ℓ²`, `optSquareSide s` is bounded above by `√2 * ‖s‖`. -/
theorem optSquareSide_le_sqrt_two_mul_norm {ι : Type*} (s : lp (fun _ : ι ↦ ℝ) 2)
    (hs : ∀ i, 0 ≤ s i) :
    optSquareSide (s : ι → ℝ) ≤ Real.sqrt 2 * ‖s‖ := by
  rw [lp_two_norm_eq_sqrt_tsum_sq s]
  exact optSquareSide_le_sqrt_two_mul hs (lp_two_summable_sq s)

/-- Nonnegativity of the truncation defect `optSquareSide s - optSquareSide (truncateSeq n s)`. -/
theorem optSquareSide_sub_truncateSeq_nonneg {s : ℕ → ℝ} (n : ℕ)
    (hs : ∀ i, 0 ≤ s i) (hsum : Summable (fun i ↦ (s i) ^ 2)) :
    0 ≤ optSquareSide s - optSquareSide (truncateSeq n s) :=
  sub_nonneg.mpr (optSquareSide_mono (truncateSeq_nonneg hs) (truncateSeq_le hs) hsum)

/-- Tail estimate for truncation:
`optSquareSide s - optSquareSide (truncateSeq n s) ≤ √2 * √(∑' i, (s (n + i))^2)`. -/
theorem optSquareSide_sub_truncateSeq_le {s : ℕ → ℝ} (n : ℕ)
    (hs : ∀ i, 0 ≤ s i) (hsum : Summable (fun i ↦ (s i) ^ 2)) :
    optSquareSide s - optSquareSide (truncateSeq n s) ≤
      Real.sqrt 2 * Real.sqrt (∑' i, (s (n + i)) ^ 2) := by
  set a : ℝ := optSquareSide (truncateSeq n s)
  set t : ℕ → ℝ := fun i ↦ s (n + i)
  have ht_nn : ∀ i, 0 ≤ t i := fun i ↦ hs (n + i)
  have ht_sum : Summable (fun i ↦ (t i) ^ 2) := by
    have hshift : Summable (fun i ↦ (s (i + n)) ^ 2) := (summable_nat_add_iff n).mpr hsum
    exact hshift.congr fun i ↦ by simp [t, Nat.add_comm]
  set b : ℝ := Real.sqrt (2 * ∑' i, (t i) ^ 2)
  have hpack_head : HasAxisParallelSquarePacking (truncateSeq n s) a :=
    (hasAxisParallelSquarePacking_truncateSeq_iff n s a).mpr (by
      simpa [a, optSquareSide_truncateSeq_eq_fin] using
        hasAxisParallelSquarePacking_optSquareSide_finite (fun i : Fin n ↦ hs i))
  obtain ⟨x₁, y₁, h₁⟩ := hpack_head
  obtain ⟨x₂, y₂, h₂⟩ := exists_isAxisParallelSquarePacking_moonMoser ht_nn ht_sum
  have hpack_all : HasAxisParallelSquarePacking s (a + b) := by
    refine ⟨fun i ↦ if i < n then x₁ i else a + x₂ (i - n),
      fun i ↦ if i < n then y₁ i else y₂ (i - n),
      add_nonneg (optSquareSide_nonneg _) (Real.sqrt_nonneg _), ?_, ?_⟩
    · intro i hi
      by_cases hin : i < n
      · simp only [hin, ↓reduceIte]
        have hti : truncateSeq n s i = s i := truncateSeq_of_lt s hin
        obtain ⟨h1, h2, h3, h4⟩ := h₁.2.1 i (hti.symm ▸ hi)
        rw [hti] at h2 h4
        exact ⟨h1, by linarith [Real.sqrt_nonneg (2 * ∑' i, (t i) ^ 2)],
          h3, by linarith [Real.sqrt_nonneg (2 * ∑' i, (t i) ^ 2)]⟩
      · simp only [hin, ↓reduceIte]
        have hti : t (i - n) = s i := by simp [t, Nat.add_sub_of_le (not_lt.mp hin)]
        obtain ⟨h1, h2, h3, h4⟩ := h₂.2.1 (i - n) (hti.symm ▸ hi)
        rw [hti] at h2 h4
        exact ⟨by linarith [optSquareSide_nonneg (truncateSeq n s)], by linarith,
          h3, by linarith [optSquareSide_nonneg (truncateSeq n s)]⟩
    · intro i j hij hi hj
      by_cases hin : i < n <;> by_cases hjn : j < n
      · simp only [hin, hjn, ↓reduceIte]
        have hti : truncateSeq n s i = s i := truncateSeq_of_lt s hin
        have htj : truncateSeq n s j = s j := truncateSeq_of_lt s hjn
        have hsep := h₁.2.2 i j hij (hti.symm ▸ hi) (htj.symm ▸ hj)
        rw [hti, htj] at hsep; exact hsep
      · simp only [hin, hjn, ↓reduceIte]
        have hti : truncateSeq n s i = s i := truncateSeq_of_lt s hin
        have htj : t (j - n) = s j := by simp [t, Nat.add_sub_of_le (not_lt.mp hjn)]
        obtain ⟨_, hx1, _, _⟩ := h₁.2.1 i (hti.symm ▸ hi)
        obtain ⟨hx2, _, _, _⟩ := h₂.2.1 (j - n) (htj.symm ▸ hj)
        rw [hti] at hx1; exact Or.inl (by linarith)
      · simp only [hin, hjn, ↓reduceIte]
        have hti : t (i - n) = s i := by simp [t, Nat.add_sub_of_le (not_lt.mp hin)]
        have htj : truncateSeq n s j = s j := truncateSeq_of_lt s hjn
        obtain ⟨hx2, _, _, _⟩ := h₂.2.1 (i - n) (hti.symm ▸ hi)
        obtain ⟨_, hx1, _, _⟩ := h₁.2.1 j (htj.symm ▸ hj)
        rw [htj] at hx1; exact Or.inr (Or.inl (by linarith))
      · simp only [hin, hjn, ↓reduceIte]
        have hgei : n ≤ i := not_lt.mp hin
        have hgej : n ≤ j := not_lt.mp hjn
        have hti : t (i - n) = s i := by simp [t, Nat.add_sub_of_le hgei]
        have htj : t (j - n) = s j := by simp [t, Nat.add_sub_of_le hgej]
        have hsep := h₂.2.2 (i - n) (j - n) (by omega) (hti.symm ▸ hi) (htj.symm ▸ hj)
        rw [hti, htj] at hsep
        rcases hsep with h1 | h2 | h3 | h4
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr h4))
  have hopt_le : optSquareSide s ≤ a + b :=
    optSquareSide_le_of_hasAxisParallelSquarePacking hpack_all
  have hb_eq : b = Real.sqrt 2 * Real.sqrt (∑' i, (s (n + i)) ^ 2) :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) _
  linarith

end OptimalSide

/-! ### Non-vacuity and concrete witnesses -/

section Witnesses

/-- Concrete non-vacuity and sharpness witness on the nontrivial carrier `Fin 2 → ℝ`:
two unit squares pack in `[0, 2]^2` but do not pack in `[0, 3/2]^2`. -/
private theorem hasAxisParallelSquarePacking_two_unit_witness :
    HasAxisParallelSquarePacking (fun _ : Fin 2 ↦ (1 : ℝ)) 2 ∧
      ¬ HasAxisParallelSquarePacking (fun _ : Fin 2 ↦ (1 : ℝ)) (3 / 2) := by
  constructor
  · refine ⟨![0, 1], ![0, 0], by norm_num, ?_, ?_⟩
    · intro i _; fin_cases i <;> norm_num
    · intro i j hij _ _; fin_cases i <;> fin_cases j <;> simp_all
  · rintro ⟨x, y, _, hcont, hsep⟩
    obtain ⟨hx00, hx0L, hy00, hy0L⟩ := hcont 0 (by norm_num)
    obtain ⟨hx10, hx1L, hy10, hy1L⟩ := hcont 1 (by norm_num)
    rcases hsep 0 1 (by decide) (by norm_num) (by norm_num) with h1 | h2 | h3 | h4 <;> linarith

/-- Exact evaluation of `optSquareSide` for two unit squares: `optSquareSide (1, 1) = 2`. -/
private theorem optSquareSide_two_unit_witness :
    optSquareSide (fun _ : Fin 2 ↦ (1 : ℝ)) = 2 := by
  refine le_antisymm
    (optSquareSide_le_of_hasAxisParallelSquarePacking
      hasAxisParallelSquarePacking_two_unit_witness.1) ?_
  refine le_csInf ⟨2, hasAxisParallelSquarePacking_two_unit_witness.1⟩ ?_
  rintro L ⟨x, y, _, hcont, hsep⟩
  obtain ⟨hx00, hx0L, hy00, hy0L⟩ := hcont 0 (by norm_num)
  obtain ⟨hx10, hx1L, hy10, hy1L⟩ := hcont 1 (by norm_num)
  rcases hsep 0 1 (by decide) (by norm_num) (by norm_num) with h1 | h2 | h3 | h4 <;> linarith

/-- Positive membership witness in `ell2DecCone`: the first basis vector `e_0 ∈ ell2DecCone`. -/
theorem single_zero_mem_ell2DecCone :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) ∈ ell2DecCone := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj; exact le_rfl
      · simp [lp.single_apply, Pi.single_eq_of_ne hj]
    · have hj : j ≠ 0 := by omega
      simp [lp.single_apply, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj]
  · by_cases hi : i = 0
    · subst hi; simp [lp.single_apply]
    · simp [lp.single_apply, Pi.single_eq_of_ne hi]

/-- Negative membership witness in `ell2DecCone` (non-monotone): `e_1 ∉ ell2DecCone`. -/
theorem single_one_notMem_ell2DecCone :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ) ∉ ell2DecCone := by
  intro h
  have hle := h.1 (show (0 : ℕ) ≤ 1 by decide)
  have h0 : lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ) 0 = 0 :=
    lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ) (show (0 : ℕ) ≠ 1 by decide)
  have h1 : lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ) 1 = 1 :=
    lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ)
  linarith

/-- Negative membership witness in `ell2DecCone` (negative coordinate): `-e_0 ∉ ell2DecCone`. -/
theorem single_zero_neg_notMem_ell2DecCone :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (-1 : ℝ) ∉ ell2DecCone := by
  intro h
  have h0 := h.2 0
  have hval : lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (-1 : ℝ) 0 = -1 :=
    lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 0 (-1 : ℝ)
  linarith

end Witnesses

end PaperLib.EuclideanGeometry
