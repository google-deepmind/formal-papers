module

public import PaperLib.Combinatorics.FiniteFieldIncidence.Basic

import Mathlib.Tactic.Positivity

/-!
# Point–Line Configurations, Rectangles, Trapezoids, and Regularity Decompositions

This module develops planar configuration counts over finite fields `F` (and general fields where
finiteness is not needed) on top of `PaperLib.Combinatorics.FiniteFieldIncidence.Basic`:
orthogonal corners, rectangles, nondegenerate trapezoids, the bilinear configuration quantity
`B(A, B) = min(T(A, B), |F| (R(A) R(B))^(1/2))`, Cauchy–Schwarz and Vinh upper bounds on
rectangles (together with an isotropic sharpness witness over `ZMod 5`), dyadic
regular/irregular decompositions of planar point sets, refined rectangle and trapezoid bounds on
regular and irregular sets, and the resulting general-field bilinear configuration estimate.

## Main declarations

- `FiniteFieldIncidence.IsCorner`, `FiniteFieldIncidence.IsCorner.symm`,
  `FiniteFieldIncidence.IsCorner.mem_perpLineAt`.
- `FiniteFieldIncidence.IsRectangle`, `FiniteFieldIncidence.rectSwap`,
  `FiniteFieldIncidence.isRectangle_rectSwap`, `FiniteFieldIncidence.eq_add_sub_of_isRectangle`,
  `FiniteFieldIncidence.rectangleFinset`, `FiniteFieldIncidence.rectangleCount`,
  `FiniteFieldIncidence.card_degenerate_rectangles_le`.
- `FiniteFieldIncidence.IsTrapezoid`, `FiniteFieldIncidence.isTrapezoid_iff_dirOfDiff_eq`,
  `FiniteFieldIncidence.trapezoidFinset`, `FiniteFieldIncidence.trapezoidCount`,
  `FiniteFieldIncidence.trapezoidCount_eq_sum_dirPairCount`,
  `FiniteFieldIncidence.trapezoidCount_le_rpow_dirEnergy_mul`.
- `FiniteFieldIncidence.bilinearConfigBound`, `FiniteFieldIncidence.bilinearConfigBound_nonneg`,
  `FiniteFieldIncidence.bilinearConfigBound_comm`,
  `FiniteFieldIncidence.bilinearConfigBound_le_trapezoidCount`,
  `FiniteFieldIncidence.bilinearConfigBound_le_mul_sqrt_rectangleCount`,
  `FiniteFieldIncidence.bilinearConfigBound_mono`.
- `FiniteFieldIncidence.rectangleCount_le_sum_incidences`,
  `FiniteFieldIncidence.rectangleCount_le_cs`, `FiniteFieldIncidence.rectangleCount_le_vinh`,
  `FiniteFieldIncidence.vinh_rectangle_bound_le_cs`.
- `FiniteFieldIncidence.IsIrregularWithConst`, `FiniteFieldIncidence.IsRegularOnFrame`,
  `FiniteFieldIncidence.IsRegularWithConst`,
  `FiniteFieldIncidence.exists_regular_irregular_decomposition`.
- `FiniteFieldIncidence.rectangleCount_le_of_regularOnFrame`,
  `FiniteFieldIncidence.rectangleCount_le_of_irregular`,
  `FiniteFieldIncidence.trapezoidCount_le_of_regularOnFrame`,
  `FiniteFieldIncidence.trapezoidCount_le_of_irregular`,
  `FiniteFieldIncidence.trapezoidCount_le_of_irregular_both`,
  `FiniteFieldIncidence.bilinearConfigBound_le_of_regularOnFrame`,
  `FiniteFieldIncidence.bilinearConfigBound_le_of_irregular`.

## References

* Mark Lewko, *A bilinear approach to the finite field restriction problem, II*,
  arXiv:2606.22882 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FiniteFieldIncidence

/-! ### 1. Corners, rectangles, trapezoids, and the bilinear configuration quantity -/

section CornersAndRectangles

variable {F : Type*}

/-- A triple `(x₀, x₁, x₂)` in `F × F` forms a corner at `x₁` if `(x₁ - x₀) · (x₂ - x₁) = 0`. -/
def IsCorner [Ring F] (x₀ x₁ x₂ : F × F) : Prop :=
  dotProd2 (x₁ - x₀) (x₂ - x₁) = 0

theorem isCorner_iff [Ring F] (x₀ x₁ x₂ : F × F) :
    IsCorner x₀ x₁ x₂ ↔ dotProd2 (x₁ - x₀) (x₂ - x₁) = 0 := Iff.rfl

/-- Decidability of `IsCorner`. -/
instance instDecidableIsCorner [Ring F] [DecidableEq F] (x₀ x₁ x₂ : F × F) :
    Decidable (IsCorner x₀ x₁ x₂) :=
  inferInstanceAs (Decidable (dotProd2 (x₁ - x₀) (x₂ - x₁) = 0))

/-- Reversing the order of a corner preserves orthogonality at the middle vertex. -/
theorem IsCorner.symm [CommRing F] {x₀ x₁ x₂ : F × F} (h : IsCorner x₀ x₁ x₂) :
    IsCorner x₂ x₁ x₀ := by
  rw [isCorner_iff] at h ⊢
  rw [show x₁ - x₂ = -(x₂ - x₁) by abel, show x₀ - x₁ = -(x₁ - x₀) by abel,
    dotProd2_neg_left, dotProd2_neg_right, neg_neg, dotProd2_comm]
  exact h

/-- For `x₀ ≠ x₁`, `(x₀, x₁, x₂)` is a corner iff `x₂` lies on `perpLineAt x₀ x₁`. -/
theorem IsCorner.mem_perpLineAt [Field F] [Fintype F] [DecidableEq F]
    {x₀ x₁ x₂ : F × F} (hne : x₀ ≠ x₁) (h : IsCorner x₀ x₁ x₂) :
    x₂ ∈ lineFinset (perpLineAt x₀ x₁) := by
  rw [mem_perpLineAt_iff hne]
  rw [show x₀ - x₁ = -(x₁ - x₀) by abel, dotProd2_neg_left, neg_eq_zero]
  exact h

/-- A quadruple `(x₀, x₁, x₂, x₃)` in `F × F` is a rectangle if all four cyclically consecutive
triples are corners. -/
def IsRectangle [Ring F] (q : (F × F) × (F × F) × (F × F) × (F × F)) : Prop :=
  IsCorner q.1 q.2.1 q.2.2.1 ∧ IsCorner q.2.1 q.2.2.1 q.2.2.2 ∧
    IsCorner q.2.2.1 q.2.2.2 q.1 ∧ IsCorner q.2.2.2 q.1 q.2.1

theorem isRectangle_iff [Ring F] (q : (F × F) × (F × F) × (F × F) × (F × F)) :
    IsRectangle q ↔
      IsCorner q.1 q.2.1 q.2.2.1 ∧ IsCorner q.2.1 q.2.2.1 q.2.2.2 ∧
        IsCorner q.2.2.1 q.2.2.2 q.1 ∧ IsCorner q.2.2.2 q.1 q.2.1 := Iff.rfl

/-- Decidability of `IsRectangle`. -/
instance instDecidableIsRectangle [Ring F] [DecidableEq F]
    (q : (F × F) × (F × F) × (F × F) × (F × F)) : Decidable (IsRectangle q) :=
  inferInstanceAs (Decidable (IsCorner q.1 q.2.1 q.2.2.1 ∧ IsCorner q.2.1 q.2.2.1 q.2.2.2 ∧
    IsCorner q.2.2.1 q.2.2.2 q.1 ∧ IsCorner q.2.2.2 q.1 q.2.1))

/-- Involution on quadruples swapping the first two and last two vertices
`(x₀, x₁, x₂, x₃) ↦ (x₁, x₀, x₃, x₂)`. -/
def rectSwap (q : (F × F) × (F × F) × (F × F) × (F × F)) :
    (F × F) × (F × F) × (F × F) × (F × F) :=
  (q.2.1, q.1, q.2.2.2, q.2.2.1)

theorem rectSwap_def (q : (F × F) × (F × F) × (F × F) × (F × F)) :
    rectSwap q = (q.2.1, q.1, q.2.2.2, q.2.2.1) := rfl

@[simp]
theorem rectSwap_rectSwap (q : (F × F) × (F × F) × (F × F) × (F × F)) :
    rectSwap (rectSwap q) = q := by
  rcases q with ⟨x₀, x₁, x₂, x₃⟩; rfl

/-- `rectSwap` preserves the rectangle relation. -/
@[simp]
theorem isRectangle_rectSwap [CommRing F] (q : (F × F) × (F × F) × (F × F) × (F × F)) :
    IsRectangle (rectSwap q) ↔ IsRectangle q := by
  rcases q with ⟨x₀, x₁, x₂, x₃⟩
  simp only [rectSwap_def, isRectangle_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h4.symm, h3.symm, h2.symm, h1.symm⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h4.symm, h3.symm, h2.symm, h1.symm⟩⟩

/-- Over a field where `-1` is not a square, the fourth vertex of any nondegenerate rectangle is
uniquely determined as `x₀ + x₂ - x₁`. -/
theorem eq_add_sub_of_isRectangle [Field F] (hns : ¬ IsSquare (-1 : F))
    {q : (F × F) × (F × F) × (F × F) × (F × F)}
    (hq : IsRectangle q) (h01 : q.1 ≠ q.2.1) (h12 : q.2.1 ≠ q.2.2.1) :
    q.2.2.2 = q.1 + q.2.2.1 - q.2.1 := by
  rcases q with ⟨x₀, x₁, x₂, x₃⟩
  rcases hq with ⟨hc1, hc2, _, hc4⟩
  rw [isCorner_iff] at hc1 hc2 hc4
  set u : F × F := x₁ - x₀
  set v : F × F := x₂ - x₁
  set w : F × F := x₃ - (x₀ + x₂ - x₁)
  have hu0 : u ≠ 0 := fun h ↦ h01 (sub_eq_zero.mp h).symm
  have hv0 : v ≠ 0 := fun h ↦ h12 (sub_eq_zero.mp h).symm
  have huu : dotProd2 u u ≠ 0 := fun h ↦ hu0 ((dotProd2_self_eq_zero_iff hns).mp h)
  have hvv : dotProd2 v v ≠ 0 := fun h ↦ hv0 ((dotProd2_self_eq_zero_iff hns).mp h)
  have huv : dotProd2 u v = 0 := hc1
  have hvw : dotProd2 v w = 0 := by
    have hsub : x₃ - x₂ = w - u := by simp [w, u]; abel
    rw [hsub, dotProd2_sub_right, dotProd2_comm v u, huv, sub_zero] at hc2
    exact hc2
  have huw : dotProd2 u w = 0 := by
    have hsub : x₀ - x₃ = -v - w := by simp [w, v]; abel
    rw [hsub, dotProd2_sub_left, dotProd2_neg_left, dotProd2_comm v u, huv, neg_zero, zero_sub,
      neg_eq_zero, dotProd2_comm] at hc4
    exact hc4
  set det : F := u.1 * v.2 - u.2 * v.1
  have hdet_sq : det ^ 2 = dotProd2 u u * dotProd2 v v := by
    have hbf : det ^ 2 + (dotProd2 u v) ^ 2 = dotProd2 u u * dotProd2 v v := by
      simp only [det, dotProd2_def]; ring
    rw [huv, zero_pow two_ne_zero, add_zero] at hbf
    exact hbf
  have hdet : det ≠ 0 := by
    intro h0
    have : dotProd2 u u * dotProd2 v v = 0 := by rw [← hdet_sq, h0, sq, mul_zero]
    exact (mul_ne_zero huu hvv) this
  have hw1 : det * w.1 = 0 := by
    calc det * w.1 = v.2 * dotProd2 u w - u.2 * dotProd2 v w := by
          simp only [det, dotProd2_def]; ring
      _ = 0 := by rw [huw, hvw]; ring
  have hw2 : det * w.2 = 0 := by
    calc det * w.2 = u.1 * dotProd2 v w - v.1 * dotProd2 u w := by
          simp only [det, dotProd2_def]; ring
      _ = 0 := by rw [huw, hvw]; ring
  have hw0 : w = 0 :=
    Prod.ext ((mul_eq_zero.mp hw1).resolve_left hdet) ((mul_eq_zero.mp hw2).resolve_left hdet)
  exact sub_eq_zero.mp hw0

/-- Finite set of all ordered rectangles with vertices in `A`. -/
def rectangleFinset [Ring F] [DecidableEq F] (A : Finset (F × F)) :
    Finset ((F × F) × (F × F) × (F × F) × (F × F)) :=
  (A ×ˢ A ×ˢ A ×ˢ A).filter IsRectangle

theorem rectangleFinset_def [Ring F] [DecidableEq F] (A : Finset (F × F)) :
    rectangleFinset A = (A ×ˢ A ×ˢ A ×ˢ A).filter IsRectangle := rfl

@[simp]
theorem mem_rectangleFinset_iff [Ring F] [DecidableEq F] {A : Finset (F × F)}
    {q : (F × F) × (F × F) × (F × F) × (F × F)} :
    q ∈ rectangleFinset A ↔
      q.1 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2.1 ∈ A ∧ q.2.2.2 ∈ A ∧ IsRectangle q := by
  simp [rectangleFinset_def, and_assoc]

/-- Number of ordered rectangles with vertices in `A`. -/
def rectangleCount [Ring F] [DecidableEq F] (A : Finset (F × F)) : ℕ :=
  (rectangleFinset A).card

theorem rectangleCount_def [Ring F] [DecidableEq F] (A : Finset (F × F)) :
    rectangleCount A = (rectangleFinset A).card := rfl

@[simp]
theorem rectangleCount_empty [Ring F] [DecidableEq F] :
    rectangleCount (∅ : Finset (F × F)) = 0 := by
  simp [rectangleCount_def, rectangleFinset_def]

/-- Monotonicity of `rectangleCount` under set inclusion. -/
theorem rectangleCount_mono [Ring F] [DecidableEq F] {A B : Finset (F × F)} (hAB : A ⊆ B) :
    rectangleCount A ≤ rectangleCount B := by
  rw [rectangleCount_def, rectangleCount_def]
  refine Finset.card_le_card (fun q hq ↦ ?_)
  rw [mem_rectangleFinset_iff] at hq ⊢
  exact ⟨hAB hq.1, hAB hq.2.1, hAB hq.2.2.1, hAB hq.2.2.2.1, hq.2.2.2.2⟩

private lemma eq_of_two_corners [Field F] (hns : ¬ IsSquare (-1 : F)) {x y z : F × F}
    (h1 : IsCorner x y z) (h2 : IsCorner y z x) : y = z := by
  rw [isCorner_iff] at h1 h2
  have hsum : dotProd2 (z - y) (z - y) = 0 := by
    have hadd : dotProd2 (z - y) (x - z) + dotProd2 (z - y) (y - x) = 0 := by
      rw [h2, dotProd2_comm (z - y), h1, add_zero]
    rw [← dotProd2_add_right, show (x - z) + (y - x) = -(z - y) by abel,
      dotProd2_neg_right, neg_eq_zero] at hadd
    exact hadd
  exact (sub_eq_zero.mp ((dotProd2_self_eq_zero_iff hns).mp hsum)).symm

/-- Over a field where `-1` is not a square, at most `2 * |A| ^ 2` rectangles in `A` have a
degenerate first or second side (`x₀ = x₁` or `x₁ = x₂`). -/
theorem card_degenerate_rectangles_le [Field F] [DecidableEq F]
    (hns : ¬ IsSquare (-1 : F)) (A : Finset (F × F)) :
    ((rectangleFinset A).filter fun q ↦ q.1 = q.2.1 ∨ q.2.1 = q.2.2.1).card ≤ 2 * A.card ^ 2 := by
  have hsub :
      (rectangleFinset A).filter (fun q ↦ q.1 = q.2.1 ∨ q.2.1 = q.2.2.1) ⊆
        (rectangleFinset A).filter (fun q ↦ q.1 = q.2.1) ∪
          (rectangleFinset A).filter (fun q ↦ q.2.1 = q.2.2.1) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_union] at hq ⊢
    exact hq.2.elim (fun h ↦ Or.inl ⟨hq.1, h⟩) (fun h ↦ Or.inr ⟨hq.1, h⟩)
  have h1 : ((rectangleFinset A).filter fun q ↦ q.1 = q.2.1).card ≤ A.card ^ 2 := by
    have hcard : A.card ^ 2 = (A ×ˢ A).card := by rw [Finset.card_product, sq]
    rw [hcard]
    refine Finset.card_le_card_of_injOn (fun q ↦ (q.1, q.2.2.1))
      (fun q hq ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, mem_rectangleFinset_iff] at hq
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hq.1.1, hq.1.2.2.1⟩))
      (fun q hq r hr heq ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, mem_rectangleFinset_iff] at hq hr
        have hq23 := eq_of_two_corners hns (hq.2 ▸ hq.1.2.2.2.2.2.1) hq.1.2.2.2.2.2.2.1
        have hr23 := eq_of_two_corners hns (hr.2 ▸ hr.1.2.2.2.2.2.1) hr.1.2.2.2.2.2.2.1
        rcases q with ⟨q0, q1, q2, q3⟩; rcases r with ⟨r0, r1, r2, r3⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        simp only at hq hr hq23 hr23; rw [← hq.2, ← hr.2, ← hq23, ← hr23])
  have h2 : ((rectangleFinset A).filter fun q ↦ q.2.1 = q.2.2.1).card ≤ A.card ^ 2 := by
    have hcard : A.card ^ 2 = (A ×ˢ A).card := by rw [Finset.card_product, sq]
    rw [hcard]
    refine Finset.card_le_card_of_injOn (fun q ↦ (q.1, q.2.1))
      (fun q hq ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, mem_rectangleFinset_iff] at hq
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hq.1.1, hq.1.2.1⟩))
      (fun q hq r hr heq ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, mem_rectangleFinset_iff] at hq hr
        have hq30 := eq_of_two_corners hns (hq.2 ▸ hq.1.2.2.2.2.2.2.1) hq.1.2.2.2.2.2.2.2
        have hr30 := eq_of_two_corners hns (hr.2 ▸ hr.1.2.2.2.2.2.2.1) hr.1.2.2.2.2.2.2.2
        rcases q with ⟨q0, q1, q2, q3⟩; rcases r with ⟨r0, r1, r2, r3⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        simp only at hq hr hq30 hr30; rw [← hq.2, ← hr.2, hq30, hr30])
  calc _ ≤ ((rectangleFinset A).filter (fun q ↦ q.1 = q.2.1) ∪
            (rectangleFinset A).filter (fun q ↦ q.2.1 = q.2.2.1)).card := Finset.card_le_card hsub
    _ ≤ ((rectangleFinset A).filter fun q ↦ q.1 = q.2.1).card +
          ((rectangleFinset A).filter fun q ↦ q.2.1 = q.2.2.1).card := Finset.card_union_le _ _
    _ ≤ A.card ^ 2 + A.card ^ 2 := Nat.add_le_add h1 h2
    _ = 2 * A.card ^ 2 := by ring

end CornersAndRectangles

section TrapezoidsAndBilinear

variable {F : Type*}

/-- A quadruple `(x₁, x₂, y₁, y₂)` in `F × F` is a (nondegenerate) trapezoid if `x₁ ≠ x₂`,
`y₁ ≠ y₂`, and `x₁ - x₂` is a nonzero scalar multiple of `y₁ - y₂`. -/
def IsTrapezoid [Ring F] (q : (F × F) × (F × F) × (F × F) × (F × F)) : Prop :=
  q.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧ ∃ a : F, a ≠ 0 ∧ q.1 - q.2.1 = a • (q.2.2.1 - q.2.2.2)

theorem isTrapezoid_def [Ring F] (q : (F × F) × (F × F) × (F × F) × (F × F)) :
    IsTrapezoid q ↔
      q.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧
        ∃ a : F, a ≠ 0 ∧ q.1 - q.2.1 = a • (q.2.2.1 - q.2.2.2) := Iff.rfl

/-- Characterization of trapezoids via equality of projective displacement directions. -/
theorem isTrapezoid_iff_dirOfDiff_eq [Field F] [DecidableEq F]
    (q : (F × F) × (F × F) × (F × F) × (F × F)) :
    IsTrapezoid q ↔
      q.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧ dirOfDiff q.1 q.2.1 = dirOfDiff q.2.2.1 q.2.2.2 := by
  rw [isTrapezoid_def]
  constructor
  · rintro ⟨h1, h2, a, ha, hsmul⟩
    refine ⟨h1, h2, ?_⟩
    rw [dirOfDiff_symm q.1 q.2.1, dirOfDiff_symm q.2.2.1 q.2.2.2]
    exact (dirOfDiff_eq_iff (Ne.symm h1) (Ne.symm h2)).mpr ⟨a, ha, hsmul⟩
  · rintro ⟨h1, h2, hdir⟩
    rw [dirOfDiff_symm q.1 q.2.1, dirOfDiff_symm q.2.2.1 q.2.2.2] at hdir
    exact ⟨h1, h2, (dirOfDiff_eq_iff (Ne.symm h1) (Ne.symm h2)).mp hdir⟩

/-- Decidability of `IsTrapezoid` over a field with decidable equality. -/
instance instDecidableIsTrapezoid [Field F] [DecidableEq F]
    (q : (F × F) × (F × F) × (F × F) × (F × F)) : Decidable (IsTrapezoid q) :=
  decidable_of_iff _ (isTrapezoid_iff_dirOfDiff_eq q).symm

/-- Finite set of nondegenerate trapezoids `(x₁, x₂, y₁, y₂)` with `x₁, x₂ ∈ A` and `y₁, y₂ ∈ B`. -/
def trapezoidFinset [Field F] [DecidableEq F] (A B : Finset (F × F)) :
    Finset ((F × F) × (F × F) × (F × F) × (F × F)) :=
  (A ×ˢ A ×ˢ B ×ˢ B).filter IsTrapezoid

theorem trapezoidFinset_def [Field F] [DecidableEq F] (A B : Finset (F × F)) :
    trapezoidFinset A B = (A ×ˢ A ×ˢ B ×ˢ B).filter IsTrapezoid := rfl

@[simp]
theorem mem_trapezoidFinset_iff [Field F] [DecidableEq F] {A B : Finset (F × F)}
    {q : (F × F) × (F × F) × (F × F) × (F × F)} :
    q ∈ trapezoidFinset A B ↔
      q.1 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2.1 ∈ B ∧ q.2.2.2 ∈ B ∧ IsTrapezoid q := by
  simp [trapezoidFinset_def, and_assoc]

/-- Number of nondegenerate trapezoids between `A` and `B`. -/
def trapezoidCount [Field F] [DecidableEq F] (A B : Finset (F × F)) : ℕ :=
  (trapezoidFinset A B).card

theorem trapezoidCount_def [Field F] [DecidableEq F] (A B : Finset (F × F)) :
    trapezoidCount A B = (trapezoidFinset A B).card := rfl

@[simp]
theorem trapezoidCount_empty_left [Field F] [DecidableEq F] (B : Finset (F × F)) :
    trapezoidCount ∅ B = 0 := by
  simp [trapezoidCount_def, trapezoidFinset_def]

@[simp]
theorem trapezoidCount_empty_right [Field F] [DecidableEq F] (A : Finset (F × F)) :
    trapezoidCount A ∅ = 0 := by
  simp [trapezoidCount_def, trapezoidFinset_def]

/-- Monotonicity of `trapezoidCount` in both sets. -/
theorem trapezoidCount_mono [Field F] [DecidableEq F]
    {A₁ A₂ B₁ B₂ : Finset (F × F)} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    trapezoidCount A₁ B₁ ≤ trapezoidCount A₂ B₂ := by
  rw [trapezoidCount_def, trapezoidCount_def]
  refine Finset.card_le_card (fun q hq ↦ ?_)
  rw [mem_trapezoidFinset_iff] at hq ⊢
  exact ⟨hA hq.1, hA hq.2.1, hB hq.2.2.1, hB hq.2.2.2.1, hq.2.2.2.2⟩

/-- Symmetry of `trapezoidCount`. -/
theorem trapezoidCount_comm [Field F] [DecidableEq F] (A B : Finset (F × F)) :
    trapezoidCount A B = trapezoidCount B A := by
  rw [trapezoidCount_def, trapezoidCount_def]
  refine Finset.card_bij (fun q _ ↦ (q.2.2.1, q.2.2.2, q.1, q.2.1)) ?_ ?_ ?_
  · intro q hq
    rw [mem_trapezoidFinset_iff, isTrapezoid_iff_dirOfDiff_eq] at hq ⊢
    exact ⟨hq.2.2.1, hq.2.2.2.1, hq.1, hq.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.2.symm⟩
  · intro q₁ _ q₂ _ h
    rcases q₁ with ⟨a1, a2, b1, b2⟩
    rcases q₂ with ⟨c1, c2, d1, d2⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
  · intro q hq
    refine ⟨(q.2.2.1, q.2.2.2, q.1, q.2.1), ?_, by rcases q with ⟨_, _, _, _⟩; rfl⟩
    rw [mem_trapezoidFinset_iff, isTrapezoid_iff_dirOfDiff_eq] at hq ⊢
    exact ⟨hq.2.2.1, hq.2.2.2.1, hq.1, hq.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.2.symm⟩

/-- Exact directional decomposition of the trapezoid count:
`T(A, B) = ∑ θ, dirPairCount A θ * dirPairCount B θ`. -/
theorem trapezoidCount_eq_sum_dirPairCount [Field F] [Fintype F] [DecidableEq F]
    (A B : Finset (F × F)) :
    trapezoidCount A B = ∑ θ : Direction F, dirPairCount A θ * dirPairCount B θ := by
  rw [trapezoidCount_def]
  have hfiber :
      (trapezoidFinset A B).card =
        ∑ θ : Direction F, ((trapezoidFinset A B).filter fun q ↦ dirOfDiff q.1 q.2.1 = θ).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  rw [hfiber]
  refine Finset.sum_congr rfl (fun θ _ ↦ ?_)
  rw [dirPairCount_def, dirPairCount_def, ← Finset.card_product]
  refine Finset.card_bij (fun q _ ↦ ((q.1, q.2.1), (q.2.2.1, q.2.2.2))) ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter, mem_trapezoidFinset_iff, isTrapezoid_iff_dirOfDiff_eq] at hq
    rcases hq with ⟨⟨h1, h2, h3, h4, hne1, hne2, hdir⟩, hθ⟩
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_product.mpr ⟨h1, h2⟩, hne1, hθ⟩,
      ⟨Finset.mem_product.mpr ⟨h3, h4⟩, hne2, hdir.symm.trans hθ⟩⟩
  · intro q₁ _ q₂ _ h
    rcases q₁ with ⟨a1, a2, b1, b2⟩
    rcases q₂ with ⟨c1, c2, d1, d2⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
  · intro p hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
      Finset.mem_product] at hp
    rcases hp with ⟨⟨⟨h1, h2⟩, hne1, hθ1⟩, ⟨⟨h3, h4⟩, hne2, hθ2⟩⟩
    refine ⟨(p.1.1, p.1.2, p.2.1, p.2.2), ?_, rfl⟩
    rw [Finset.mem_filter, mem_trapezoidFinset_iff, isTrapezoid_iff_dirOfDiff_eq]
    exact ⟨⟨h1, h2, h3, h4, hne1, hne2, hθ1.trans hθ2.symm⟩, hθ1⟩

/-- Cauchy–Schwarz bound relating `trapezoidCount A B` to directional energies:
`T(A, B) ≤ (dirEnergy A * dirEnergy B) ^ (1 / 2)`. -/
theorem trapezoidCount_le_rpow_dirEnergy_mul [Field F] [Fintype F] [DecidableEq F]
    (A B : Finset (F × F)) :
    (trapezoidCount A B : ℝ) ≤ ((dirEnergy A : ℝ) * (dirEnergy B : ℝ)) ^ (1 / 2 : ℝ) := by
  have hcs :
      (trapezoidCount A B : ℝ) ^ 2 ≤ (dirEnergy A : ℝ) * (dirEnergy B : ℝ) := by
    rw [trapezoidCount_eq_sum_dirPairCount, dirEnergy_def, dirEnergy_def]
    push_cast
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun θ ↦ (dirPairCount A θ : ℝ)) (fun θ ↦ (dirPairCount B θ : ℝ))
  rw [← Real.sqrt_eq_rpow]
  calc (trapezoidCount A B : ℝ) = Real.sqrt ((trapezoidCount A B : ℝ) ^ 2) :=
        (Real.sqrt_sq (Nat.cast_nonneg _)).symm
    _ ≤ Real.sqrt ((dirEnergy A : ℝ) * (dirEnergy B : ℝ)) := Real.sqrt_le_sqrt hcs

/-- The bilinear configuration quantity `B(A, B) = min(T(A, B), |F| (R(A) R(B)) ^ (1 / 2))`. -/
noncomputable def bilinearConfigBound [Field F] [Fintype F] [DecidableEq F]
    (A B : Finset (F × F)) : ℝ :=
  min (trapezoidCount A B : ℝ)
    ((Fintype.card F : ℝ) * ((rectangleCount A : ℝ) * (rectangleCount B : ℝ)) ^ (1 / 2 : ℝ))

theorem bilinearConfigBound_def [Field F] [Fintype F] [DecidableEq F] (A B : Finset (F × F)) :
    bilinearConfigBound A B =
      min (trapezoidCount A B : ℝ)
        ((Fintype.card F : ℝ) *
          ((rectangleCount A : ℝ) * (rectangleCount B : ℝ)) ^ (1 / 2 : ℝ)) := rfl

/-- `bilinearConfigBound A B` is always nonnegative. -/
theorem bilinearConfigBound_nonneg [Field F] [Fintype F] [DecidableEq F]
    (A B : Finset (F × F)) : 0 ≤ bilinearConfigBound A B := by
  rw [bilinearConfigBound_def]
  exact le_min (Nat.cast_nonneg _) (by positivity)

/-- `bilinearConfigBound` is symmetric in `A` and `B`. -/
theorem bilinearConfigBound_comm [Field F] [Fintype F] [DecidableEq F]
    (A B : Finset (F × F)) : bilinearConfigBound A B = bilinearConfigBound B A := by
  simp only [bilinearConfigBound_def, trapezoidCount_comm A B, mul_comm (rectangleCount A : ℝ)]

/-- `bilinearConfigBound A B` is bounded above by `trapezoidCount A B`. -/
theorem bilinearConfigBound_le_trapezoidCount [Field F] [Fintype F] [DecidableEq F]
    (A B : Finset (F × F)) : bilinearConfigBound A B ≤ (trapezoidCount A B : ℝ) :=
  min_le_left _ _

/-- `bilinearConfigBound A B` is bounded above by `|F| * (R(A) * R(B)) ^ (1 / 2)`. -/
theorem bilinearConfigBound_le_mul_sqrt_rectangleCount [Field F] [Fintype F] [DecidableEq F]
    (A B : Finset (F × F)) :
    bilinearConfigBound A B ≤
      (Fintype.card F : ℝ) * ((rectangleCount A : ℝ) * (rectangleCount B : ℝ)) ^ (1 / 2 : ℝ) :=
  min_le_right _ _

/-- Monotonicity of `bilinearConfigBound` in both point sets. -/
theorem bilinearConfigBound_mono [Field F] [Fintype F] [DecidableEq F]
    {A₁ A₂ B₁ B₂ : Finset (F × F)} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    bilinearConfigBound A₁ B₁ ≤ bilinearConfigBound A₂ B₂ := by
  rw [bilinearConfigBound_def, bilinearConfigBound_def]
  refine min_le_min (Nat.cast_le.mpr (trapezoidCount_mono hA hB)) ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact Real.rpow_le_rpow (by positivity)
    (mul_le_mul (Nat.cast_le.mpr (rectangleCount_mono hA))
      (Nat.cast_le.mpr (rectangleCount_mono hB)) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (by norm_num)

end TrapezoidsAndBilinear

/-! ### 2. General rectangle bounds via perpendicular incidences -/

section RectangleBounds

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Over a field where `-1` is not a square, the rectangle count of `A` is bounded by the
degenerate contribution `2 |A| ^ 2` plus the sum of point–line incidences against perpendicular
line families. -/
theorem rectangleCount_le_sum_incidences (hns : ¬ IsSquare (-1 : F)) (A : Finset (F × F)) :
    rectangleCount A ≤
      2 * A.card ^ 2 + ∑ x₀ ∈ A, pointLineIncidences A (perpLineFamily A x₀) := by
  rw [rectangleCount_def,
    ← Finset.card_filter_add_card_filter_not (s := rectangleFinset A)
      (p := fun q ↦ q.1 = q.2.1 ∨ q.2.1 = q.2.2.1)]
  refine Nat.add_le_add (card_degenerate_rectangles_le hns A) ?_
  let target : Finset (Σ _ : F × F, (F × F) × AffineLine F) :=
    A.sigma fun x₀ ↦ (A ×ˢ perpLineFamily A x₀).filter fun p ↦ AffineLine.mem p.1 p.2
  have htarget_card : target.card = ∑ x₀ ∈ A, pointLineIncidences A (perpLineFamily A x₀) := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun x₀ _ ↦ (pointLineIncidences_eq_card_filter _ _).symm)
  rw [← htarget_card]
  refine Finset.card_le_card_of_injOn
    (fun q ↦ (⟨q.1, (q.2.2.1, perpLineAt q.1 q.2.1)⟩ : Σ _ : F × F, (F × F) × AffineLine F))
    ?_ ?_
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, mem_rectangleFinset_iff, not_or] at hq
    rcases hq with ⟨⟨h0, h1, h2, _, hrect⟩, hne01, _⟩
    refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨h0, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨h2, mem_perpLineFamily_iff.mpr ⟨q.2.1, h1, Ne.symm hne01, rfl⟩⟩,
        mem_lineFinset_iff.mp (hrect.1.mem_perpLineAt hne01)⟩⟩)
  · intro q hq r hr heq
    simp only [Finset.mem_coe, Finset.mem_filter, mem_rectangleFinset_iff, not_or] at hq hr
    have h0 : q.1 = r.1 := congrArg Sigma.fst heq
    rcases q with ⟨q0, q1, q2, q3⟩
    rcases r with ⟨r0, r1, r2, r3⟩
    simp only at h0 hq hr
    subst h0
    have hpair : ((q2, perpLineAt q0 q1) : (F × F) × AffineLine F) = (r2, perpLineAt q0 r1) :=
      eq_of_heq (Sigma.mk.inj heq).2
    have h2 : q2 = r2 := (Prod.mk.inj hpair).1
    have hline : perpLineAt q0 q1 = perpLineAt q0 r1 := (Prod.mk.inj hpair).2
    have h1 : q1 = r1 :=
      perpLineAt_injOn_of_not_isSquare_neg_one hns q0
        (Ne.symm hq.2.1) (Ne.symm hr.2.1) hline
    have hq3 : q3 = q0 + q2 - q1 := eq_add_sub_of_isRectangle hns hq.1.2.2.2.2 hq.2.1 hq.2.2
    have hr3 : r3 = q0 + r2 - r1 := eq_add_sub_of_isRectangle hns hr.1.2.2.2.2 hr.2.1 hr.2.2
    subst h1; subst h2; rw [hq3, hr3]

/-- Vinh-based rectangle bound over fields where `-1` is not a square:
`R(A) ≤ |F|⁻¹ |A| ^ 3 + 3 |F| ^ (1 / 2) |A| ^ 2`. -/
theorem rectangleCount_le_vinh (hns : ¬ IsSquare (-1 : F)) (A : Finset (F × F)) :
    (rectangleCount A : ℝ) ≤
      (Fintype.card F : ℝ)⁻¹ * (A.card : ℝ) ^ 3 +
        3 * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ 2 := by
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hq_sqrt : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow hq1 (by norm_num)
  have hinc : (rectangleCount A : ℝ) ≤
      2 * (A.card : ℝ) ^ 2 + ∑ x₀ ∈ A, (pointLineIncidences A (perpLineFamily A x₀) : ℝ) := by
    exact_mod_cast rectangleCount_le_sum_incidences hns A
  have hsum :
      ∑ x₀ ∈ A, (pointLineIncidences A (perpLineFamily A x₀) : ℝ) ≤
        (Fintype.card F : ℝ)⁻¹ * (A.card : ℝ) ^ 3 +
          (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ 2 := by
    calc _ ≤ ∑ _x₀ ∈ A,
            ((Fintype.card F : ℝ)⁻¹ * (A.card : ℝ) ^ 2 +
              (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ)) := by
          refine Finset.sum_le_sum (fun x₀ _ ↦ ?_)
          have hL : ((perpLineFamily A x₀).card : ℝ) ≤ (A.card : ℝ) := by
            rw [card_perpLineFamily_of_not_isSquare_neg_one hns]
            exact_mod_cast Finset.card_erase_le
          refine (pointLineIncidences_le_vinh A _).trans ?_
          have h1 : (A.card : ℝ) * ((perpLineFamily A x₀).card : ℝ) / (Fintype.card F : ℝ) ≤
              (Fintype.card F : ℝ)⁻¹ * (A.card : ℝ) ^ 2 := by
            rw [div_eq_inv_mul, sq]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)) (by positivity)
          have h2 :
              ((Fintype.card F : ℝ) * (A.card : ℝ) * ((perpLineFamily A x₀).card : ℝ)) ^
                  (1 / 2 : ℝ) ≤
                (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) := by
            calc _ ≤ ((Fintype.card F : ℝ) * (A.card : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
                  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
                  rw [sq, mul_assoc]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)) (by positivity)
              _ = (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * ((A.card : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
                  Real.mul_rpow (by positivity) (by positivity)
              _ = (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) := by
                  rw [← Real.sqrt_eq_rpow ((A.card : ℝ) ^ 2), Real.sqrt_sq (Nat.cast_nonneg _)]
          exact add_le_add h1 h2
      _ = (A.card : ℝ) * ((Fintype.card F : ℝ)⁻¹ * (A.card : ℝ) ^ 2 +
            (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card F : ℝ)⁻¹ * (A.card : ℝ) ^ 3 +
            (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ 2 := by ring
  have hdeg : 2 * (A.card : ℝ) ^ 2 ≤ 2 * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (A.card : ℝ)]
  linarith

end RectangleBounds

/-- Cauchy–Schwarz rectangle bound over finite fields where `-1` is not a square:
`R(A) ≤ 4 |A| ^ (5 / 2)`. -/
theorem rectangleCount_le_cs {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hns : ¬ IsSquare (-1 : F)) (A : Finset (F × F)) :
    (rectangleCount A : ℝ) ≤ 4 * (A.card : ℝ) ^ (5 / 2 : ℝ) := by
  let _ : Fintype F := Fintype.ofFinite F
  by_cases hA0 : A.card = 0
  · rw [Finset.card_eq_zero.mp hA0]; simp
  · have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hA0
    have hinc : (rectangleCount A : ℝ) ≤
        2 * (A.card : ℝ) ^ 2 + ∑ x₀ ∈ A, (pointLineIncidences A (perpLineFamily A x₀) : ℝ) := by
      exact_mod_cast rectangleCount_le_sum_incidences hns A
    have hsum :
        ∑ x₀ ∈ A, (pointLineIncidences A (perpLineFamily A x₀) : ℝ) ≤
          (A.card : ℝ) ^ (5 / 2 : ℝ) + (A.card : ℝ) ^ 2 := by
      calc _ ≤ ∑ _x₀ ∈ A, ((A.card : ℝ) * Real.sqrt (A.card : ℝ) + (A.card : ℝ)) := by
            refine Finset.sum_le_sum (fun x₀ _ ↦ ?_)
            have hL : ((perpLineFamily A x₀).card : ℝ) ≤ (A.card : ℝ) := by
              rw [card_perpLineFamily_of_not_isSquare_neg_one hns]
              exact_mod_cast Finset.card_erase_le
            exact (pointLineIncidences_le_cs_left A _).trans
              (add_le_add (mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg _)) le_rfl)
        _ = (A.card : ℝ) * ((A.card : ℝ) * (A.card : ℝ) ^ (1 / 2 : ℝ) + (A.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Real.sqrt_eq_rpow]
        _ = (A.card : ℝ) ^ (5 / 2 : ℝ) + (A.card : ℝ) ^ 2 := by
            have hpow : (A.card : ℝ) * ((A.card : ℝ) * (A.card : ℝ) ^ (1 / 2 : ℝ)) =
                (A.card : ℝ) ^ (5 / 2 : ℝ) := by
              rw [← mul_assoc, ← sq, ← Real.rpow_natCast (A.card : ℝ) 2,
                ← Real.rpow_add (by positivity)]
              norm_num
            linarith
    have hsq_le : (A.card : ℝ) ^ 2 ≤ (A.card : ℝ) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (A.card : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
    linarith

/-- In the regime `q ≤ n ≤ q ^ 2` (`q > 0`), the Vinh rectangle bound improves on the
Cauchy–Schwarz bound `4 n ^ (5 / 2)`. -/
theorem vinh_rectangle_bound_le_cs {q n : ℝ} (hq : 0 < q) (hlo : q ≤ n) (hhi : n ≤ q ^ 2) :
    q⁻¹ * n ^ 3 + 3 * q ^ (1 / 2 : ℝ) * n ^ 2 ≤ 4 * n ^ (5 / 2 : ℝ) := by
  have hn : 0 < n := lt_of_lt_of_le hq hlo
  have h1 : q⁻¹ * n ^ 3 ≤ n ^ (5 / 2 : ℝ) := by
    have hsqrt : n ^ (1 / 2 : ℝ) ≤ q := by
      rw [← Real.sqrt_eq_rpow]
      calc Real.sqrt n ≤ Real.sqrt (q ^ 2) := Real.sqrt_le_sqrt hhi
        _ = q := Real.sqrt_sq (le_of_lt hq)
    have hmul : q⁻¹ * n ^ (1 / 2 : ℝ) ≤ 1 := by
      rw [inv_mul_le_iff₀ hq, mul_one]; exact hsqrt
    have hsplit : n ^ (3 : ℝ) = n ^ (1 / 2 : ℝ) * n ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_add hn]; norm_num
    have h3 : n ^ (3 : ℕ) = n ^ (1 / 2 : ℝ) * n ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast n 3]; exact hsplit
    calc q⁻¹ * n ^ 3 = (q⁻¹ * n ^ (1 / 2 : ℝ)) * n ^ (5 / 2 : ℝ) := by rw [h3]; ring
      _ ≤ 1 * n ^ (5 / 2 : ℝ) := mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = n ^ (5 / 2 : ℝ) := one_mul _
  have h2 : q ^ (1 / 2 : ℝ) * n ^ 2 ≤ n ^ (5 / 2 : ℝ) := by
    have hsqrt : q ^ (1 / 2 : ℝ) ≤ n ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (le_of_lt hq) hlo (by norm_num)
    have hsplit : n ^ (1 / 2 : ℝ) * n ^ 2 = n ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast n 2, ← Real.rpow_add hn]; norm_num
    calc q ^ (1 / 2 : ℝ) * n ^ 2 ≤ n ^ (1 / 2 : ℝ) * n ^ 2 :=
          mul_le_mul_of_nonneg_right hsqrt (by positivity)
      _ = n ^ (5 / 2 : ℝ) := hsplit
  linarith

/-! ### 3. Regular/irregular decomposition and bilinear configuration bounds -/

section Regularity

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A planar point set `A` is `c`-irregular if every affine line meets `A` in at most
`c * |A| ^ (1 / 2)` points. -/
def IsIrregularWithConst (A : Finset (F × F)) (c : ℝ) : Prop :=
  ∀ ℓ : AffineLine F, ((A ∩ lineFinset ℓ).card : ℝ) ≤ c * (A.card : ℝ) ^ (1 / 2 : ℝ)

theorem isIrregularWithConst_iff (A : Finset (F × F)) (c : ℝ) :
    IsIrregularWithConst A c ↔
      ∀ ℓ : AffineLine F, ((A ∩ lineFinset ℓ).card : ℝ) ≤ c * (A.card : ℝ) ^ (1 / 2 : ℝ) :=
  Iff.rfl

/-- Increasing the constant preserves `IsIrregularWithConst`. -/
theorem IsIrregularWithConst.mono_const {A : Finset (F × F)} {c₁ c₂ : ℝ}
    (hA : IsIrregularWithConst A c₁) (hc : c₁ ≤ c₂) : IsIrregularWithConst A c₂ :=
  fun ℓ ↦ (hA ℓ).trans (mul_le_mul_of_nonneg_right hc (by positivity))

/-- A planar point set `A` is `(k, c)`-regular on a line frame `L` if `0 < k ≤ |A| ^ (1 / 2)`,
`|L| ≤ c * k`, every frame line meets `A` in at most `c * |A| / k` points, every non-frame line
meets `A` in at most `c * k` points, and `A` is covered by `L`. -/
def IsRegularOnFrame (A : Finset (F × F)) (L : Finset (AffineLine F)) (k : ℕ) (c : ℝ) : Prop :=
  0 < k ∧
    (k : ℝ) ≤ (A.card : ℝ) ^ (1 / 2 : ℝ) ∧
    (L.card : ℝ) ≤ c * (k : ℝ) ∧
    (∀ ℓ ∈ L, ((A ∩ lineFinset ℓ).card : ℝ) ≤ c * (A.card : ℝ) / (k : ℝ)) ∧
    (∀ ℓ ∉ L, ((A ∩ lineFinset ℓ).card : ℝ) ≤ c * (k : ℝ)) ∧
    A ⊆ L.biUnion lineFinset

theorem isRegularOnFrame_iff (A : Finset (F × F)) (L : Finset (AffineLine F)) (k : ℕ) (c : ℝ) :
    IsRegularOnFrame A L k c ↔
      0 < k ∧ (k : ℝ) ≤ (A.card : ℝ) ^ (1 / 2 : ℝ) ∧ (L.card : ℝ) ≤ c * (k : ℝ) ∧
        (∀ ℓ ∈ L, ((A ∩ lineFinset ℓ).card : ℝ) ≤ c * (A.card : ℝ) / (k : ℝ)) ∧
        (∀ ℓ ∉ L, ((A ∩ lineFinset ℓ).card : ℝ) ≤ c * (k : ℝ)) ∧
        A ⊆ L.biUnion lineFinset := Iff.rfl

/-- Increasing the constant preserves `IsRegularOnFrame`. -/
theorem IsRegularOnFrame.mono_const {A : Finset (F × F)} {L : Finset (AffineLine F)} {k : ℕ}
    {c₁ c₂ : ℝ} (hA : IsRegularOnFrame A L k c₁) (hc : c₁ ≤ c₂) :
    IsRegularOnFrame A L k c₂ := by
  rcases hA with ⟨hk, hkA, hL, hin, hout, hcov⟩
  refine ⟨hk, hkA, hL.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg k)), ?_, ?_, hcov⟩
  · intro ℓ hℓ
    exact (hin ℓ hℓ).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  · intro ℓ hℓ
    exact (hout ℓ hℓ).trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))

/-- A planar point set `A` is `(k, c)`-regular if there exists a line frame `L` witnessing
`IsRegularOnFrame A L k c`. -/
def IsRegularWithConst (A : Finset (F × F)) (k : ℕ) (c : ℝ) : Prop :=
  ∃ L : Finset (AffineLine F), IsRegularOnFrame A L k c

theorem isRegularWithConst_iff (A : Finset (F × F)) (k : ℕ) (c : ℝ) :
    IsRegularWithConst A k c ↔ ∃ L : Finset (AffineLine F), IsRegularOnFrame A L k c := Iff.rfl

/-- Increasing the constant preserves `IsRegularWithConst`. -/
theorem IsRegularWithConst.mono_const {A : Finset (F × F)} {k : ℕ} {c₁ c₂ : ℝ}
    (hA : IsRegularWithConst A k c₁) (hc : c₁ ≤ c₂) : IsRegularWithConst A k c₂ :=
  let ⟨L, hL⟩ := hA; ⟨L, hL.mono_const hc⟩

private lemma mem_foldr_union_iff {α β : Type*} [DecidableEq α]
    {s : List (β × Finset α)} {x : α} :
    x ∈ s.foldr (fun q acc ↦ q.2 ∪ acc) ∅ ↔ ∃ p ∈ s, x ∈ p.2 := by
  induction s with
  | nil => simp
  | cons hd tl ih => simp [ih]

private lemma exists_greedy_line_extraction (A : Finset (F × F)) :
    ∃ (A_irr : Finset (F × F)) (steps : List (AffineLine F × Finset (F × F))),
      IsIrregularWithConst A_irr 2 ∧
      (∀ p ∈ steps, p.2 ⊆ lineFinset p.1 ∧ 0 < p.2.card) ∧
      (steps.map Prod.fst).Nodup ∧
      steps.Pairwise (fun p q ↦ Disjoint p.2 q.2) ∧
      (∀ p ∈ steps, Disjoint A_irr p.2) ∧
      A_irr ∪ steps.foldr (fun p acc ↦ p.2 ∪ acc) ∅ = A ∧
      ∀ (i : Fin steps.length),
        let rem := A_irr ∪ (steps.drop i.val).foldr (fun p acc ↦ p.2 ∪ acc) ∅
        2 * (rem.card : ℝ) ^ (1 / 2 : ℝ) < ((steps.get i).2.card : ℝ) ∧
        ∀ ℓ : AffineLine F, (rem ∩ lineFinset ℓ).card ≤ (steps.get i).2.card := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases hirr : IsIrregularWithConst A 2
    · exact ⟨A, [], hirr, by simp, by simp, by simp, by simp, by simp, fun i ↦ Fin.elim0 i⟩
    · rw [isIrregularWithConst_iff] at hirr; push Not at hirr
      rcases hirr with ⟨ℓ₁, hℓ₁⟩
      rcases Finset.exists_max_image (Finset.univ : Finset (AffineLine F))
          (fun ℓ ↦ (A ∩ lineFinset ℓ).card) ⟨AffineLine.vertical 0, Finset.mem_univ _⟩ with
        ⟨ℓ₀, _, hmax⟩
      let S₀ := A ∩ lineFinset ℓ₀; let A' := A \ lineFinset ℓ₀
      have hS₀_gt : 2 * (A.card : ℝ) ^ (1 / 2 : ℝ) < (S₀.card : ℝ) :=
        lt_of_lt_of_le hℓ₁ (Nat.cast_le.mpr (hmax ℓ₁ (Finset.mem_univ _)))
      have hS₀_pos : 0 < S₀.card := by
        exact_mod_cast lt_of_le_of_lt (show (0 : ℝ) ≤ _ by positivity) hS₀_gt
      have hunion_eq : S₀ ∪ A' = A := by
        ext x; simp only [S₀, A', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hdisj₀ : Disjoint S₀ A' := Finset.disjoint_left.mpr fun _ hxS hxA' ↦
        (Finset.mem_sdiff.mp hxA').2 (Finset.mem_inter.mp hxS).2
      have hA'_lt : A'.card < n := by
        rw [← hn, ← hunion_eq, Finset.card_union_of_disjoint hdisj₀]; omega
      rcases ih A'.card hA'_lt A' rfl with
        ⟨A_irr, steps', hirr', hsub', hnodup', hpw', hdisj_irr', hunion', hsuf'⟩
      have hrem_eq : A_irr ∪ (S₀ ∪ steps'.foldr (fun p acc ↦ p.2 ∪ acc) ∅) = A := by
        rw [← Finset.union_assoc, Finset.union_comm A_irr S₀, Finset.union_assoc, hunion',
          hunion_eq]
      refine ⟨A_irr, (ℓ₀, S₀) :: steps', hirr', ?_, ?_, ?_, ?_, hrem_eq, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨Finset.inter_subset_right, hS₀_pos⟩
        · exact hsub' p hp'
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem ↦ ?_, hnodup'⟩
        rcases List.mem_map.mp hmem with ⟨q, hq, hq1⟩
        rcases Finset.card_pos.mp (hsub' q hq).2 with ⟨x, hx⟩
        have hxA' : x ∈ A' := hunion'.subset
          (Finset.mem_union_right _ (mem_foldr_union_iff.mpr ⟨q, hq, hx⟩))
        exact (Finset.mem_sdiff.mp hxA').2 ((hq1 ▸ (hsub' q hq).1) hx)
      · rw [List.pairwise_cons]
        refine ⟨fun q hq ↦ hdisj₀.mono_right (fun x hx ↦ hunion'.subset
          (Finset.mem_union_right _ (mem_foldr_union_iff.mpr ⟨q, hq, hx⟩))), hpw'⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact (hdisj₀.mono_right (Finset.subset_union_left.trans hunion'.subset)).symm
        · exact hdisj_irr' p hp'
      · intro i
        refine Fin.cases ?_ (fun j ↦ by
          simpa only [Fin.val_succ, List.drop_succ_cons, List.get_eq_getElem,
            List.getElem_cons_succ] using hsuf' j) i
        simp only [Fin.val_zero, List.drop_zero, List.foldr_cons, List.get_eq_getElem,
          List.getElem_cons_zero]
        rw [hrem_eq]
        exact ⟨hS₀_gt, fun ℓ ↦ hmax ℓ (Finset.mem_univ _)⟩

/-- Dyadic regular/irregular decomposition of any planar point set `A ⊆ F × F`: `A` partitions into
one `2`-irregular subset `A_irr` and at most `Nat.log 2 (|F| ^ 2) + 2` pairwise disjoint nonempty
pieces, each `(2 ^ s, 4)`-regular for a dyadic scale `s ≤ Nat.log 2 |F|`. -/
theorem exists_regular_irregular_decomposition (A : Finset (F × F)) :
    ∃ (A_irr : Finset (F × F)) (pieces : Finset (Finset (F × F))),
      IsIrregularWithConst A_irr 2 ∧
      (pieces : Set (Finset (F × F))).PairwiseDisjoint id ∧
      (∀ B ∈ pieces, Disjoint A_irr B) ∧
      A_irr ∪ pieces.biUnion id = A ∧
      pieces.card ≤ Nat.log 2 (Fintype.card F ^ 2) + 2 ∧
      ∀ B ∈ pieces, B.Nonempty ∧
        ∃ s ≤ Nat.log 2 (Fintype.card F), IsRegularWithConst B (2 ^ s) 4 := by
  rcases exists_greedy_line_extraction A with
    ⟨A_irr, steps, hirr, hsub, hnodup, hpw, hdisj_irr, hunion, hsuf⟩
  let m : ℕ := Nat.log 2 (Fintype.card F) + 1
  let idx : ℕ → Finset (Fin steps.length) :=
    fun j ↦ Finset.univ.filter fun i ↦ Nat.log 2 (steps.get i).2.card = j
  let B : ℕ → Finset (F × F) := fun j ↦ (idx j).biUnion fun i ↦ (steps.get i).2
  let L : ℕ → Finset (AffineLine F) := fun j ↦ (idx j).image fun i ↦ (steps.get i).1
  have hpw_fin : ∀ i₁ i₂ : Fin steps.length, i₁ ≠ i₂ →
      Disjoint (steps.get i₁).2 (steps.get i₂).2 := fun i₁ i₂ hne ↦
    (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
      (List.pairwise_iff_get.mp hpw i₁ i₂) (fun h ↦ (List.pairwise_iff_get.mp hpw i₂ i₁ h).symm)
  have hline_inj : Function.Injective (fun i : Fin steps.length ↦ (steps.get i).1) := by
    intro i₁ i₂ h
    have hget : (steps.map Prod.fst).get (i₁.cast (List.length_map _).symm) =
        (steps.map Prod.fst).get (i₂.cast (List.length_map _).symm) := by
      simpa [List.get_eq_getElem] using h
    exact Fin.ext (by simpa using congrArg Fin.val ((List.nodup_iff_injective_get.mp hnodup) hget))
  have hB_disj : ∀ j₁ j₂ : ℕ, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_biUnion_left]
    intro i₁ hi₁
    rw [Finset.disjoint_biUnion_right]
    intro i₂ hi₂
    exact hpw_fin i₁ i₂ fun h ↦ hne ((Finset.mem_filter.mp hi₁).2.symm.trans
      (h ▸ (Finset.mem_filter.mp hi₂).2))
  have hfold_eq :
      (Finset.range m).biUnion B = steps.foldr (fun p acc ↦ p.2 ∪ acc) ∅ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, B, idx, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_foldr_union_iff]
    refine ⟨fun ⟨_, _, i, _, hx⟩ ↦ ⟨steps.get i, List.get_mem steps i, hx⟩, fun ⟨p, hp, hxp⟩ ↦ ?_⟩
    rcases List.mem_iff_get.mp hp with ⟨i, rfl⟩
    have hle_q : (steps.get i).2.card ≤ Fintype.card F :=
      (Finset.card_le_card (hsub _ (List.get_mem steps i)).1).trans_eq (card_lineFinset _)
    exact ⟨Nat.log 2 (steps.get i).2.card,
      Nat.lt_succ_of_le (Nat.log_mono_right hle_q), i, rfl, hxp⟩
  let pieces : Finset (Finset (F × F)) := ((Finset.range m).image B).filter Finset.Nonempty
  refine ⟨A_irr, pieces, hirr, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX Y hY hne
    simp only [pieces, Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at hX hY
    rcases hX.1 with ⟨j₁, _, rfl⟩; rcases hY.1 with ⟨j₂, _, rfl⟩
    exact hB_disj j₁ j₂ (fun h ↦ hne (congrArg B h))
  · intro X hX
    simp only [pieces, Finset.mem_filter, Finset.mem_image] at hX
    rcases hX.1 with ⟨j, _, rfl⟩
    rw [Finset.disjoint_biUnion_right]
    intro i _
    exact hdisj_irr _ (List.get_mem steps i)
  · have hbi : pieces.biUnion id = (Finset.range m).biUnion B := by
      ext x
      simp only [pieces, Finset.mem_biUnion, id_eq, Finset.mem_filter, Finset.mem_image,
        Finset.mem_range]
      exact ⟨fun ⟨_, ⟨⟨j, hj, rfl⟩, _⟩, hx⟩ ↦ ⟨j, hj, hx⟩,
        fun ⟨j, hj, hx⟩ ↦ ⟨B j, ⟨⟨j, hj, rfl⟩, ⟨x, hx⟩⟩, hx⟩⟩
    rw [hbi, hfold_eq, hunion]
  · calc pieces.card ≤ ((Finset.range m).image B).card := Finset.card_filter_le _ _
      _ ≤ (Finset.range m).card := Finset.card_image_le
      _ = Nat.log 2 (Fintype.card F) + 1 := Finset.card_range m
      _ ≤ Nat.log 2 (Fintype.card F ^ 2) + 2 := by
        have hmono := Nat.log_mono_right (b := 2) (show Fintype.card F ≤ Fintype.card F ^ 2 by
          rw [sq]; exact Nat.le_mul_self _)
        omega
  · intro X hX
    simp only [pieces, Finset.mem_filter, Finset.mem_image] at hX
    rcases hX with ⟨⟨j, _, rfl⟩, hne⟩
    refine ⟨hne, ?_⟩
    have hidx_ne : (idx j).Nonempty := by
      rcases hne with ⟨x, hx⟩; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, _⟩; exact ⟨i, hi⟩
    let i₀ : Fin steps.length := (idx j).min' hidx_ne
    have hlog₀ : Nat.log 2 (steps.get i₀).2.card = j :=
      (Finset.mem_filter.mp (Finset.min'_mem (idx j) hidx_ne)).2
    let rem₀ : Finset (F × F) := A_irr ∪ (steps.drop i₀.val).foldr (fun p acc ↦ p.2 ∪ acc) ∅
    have hB_sub_rem : B j ⊆ rem₀ := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      have hle : i₀.val ≤ i.val := Finset.min'_le (idx j) i hi
      have hmem_drop : steps.get i ∈ steps.drop i₀.val := by
        rw [List.mem_iff_getElem]
        exact ⟨i.val - i₀.val, by simp [List.length_drop]; omega,
          by simp [List.getElem_drop, Nat.add_sub_of_le hle]⟩
      exact Finset.mem_union_right _ (mem_foldr_union_iff.mpr ⟨_, hmem_drop, hxi⟩)
    have hL_card : (L j).card = (idx j).card := Finset.card_image_of_injective _ hline_inj
    have hL_pos : 0 < (L j).card := hL_card ▸ Finset.card_pos.mpr hidx_ne
    have hB_low : (L j).card * 2 ^ j ≤ (B j).card := by
      rw [Finset.card_biUnion (fun i₁ _ i₂ _ hne ↦ hpw_fin i₁ i₂ hne), hL_card,
        ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum (fun i hi ↦ ?_)
      rw [← (Finset.mem_filter.mp hi).2]
      exact Nat.pow_log_le_self 2 (Nat.ne_of_gt (hsub _ (List.get_mem steps i)).2)
    have hstep₀_lt : ((steps.get i₀).2.card : ℝ) < (2 : ℝ) ^ (j + 1) := by
      exact_mod_cast (hlog₀ ▸ Nat.lt_pow_succ_log_self (by norm_num) (steps.get i₀).2.card)
    have hsuf₀ := hsuf i₀
    have hsqrt_lt : ((B j).card : ℝ) ^ (1 / 2 : ℝ) < (2 : ℝ) ^ j := by
      have h1 : 2 * ((B j).card : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * (rem₀.card : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (Finset.card_le_card hB_sub_rem)) (by norm_num)) (by norm_num)
      have hpow : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ, mul_comm]
      linarith [hsuf₀.1]
    have hL_le_sqrt : ((L j).card : ℝ) ≤ ((B j).card : ℝ) ^ (1 / 2 : ℝ) := by
      have hB_pos : (0 : ℝ) < ((B j).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
      have hB_low_r : ((L j).card : ℝ) * (2 : ℝ) ^ j ≤ ((B j).card : ℝ) := by exact_mod_cast hB_low
      have hB_split : ((B j).card : ℝ) =
          ((B j).card : ℝ) ^ (1 / 2 : ℝ) * ((B j).card : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hB_pos]; norm_num
      exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left (le_of_lt hsqrt_lt)
        (Nat.cast_nonneg _)).trans (hB_low_r.trans_eq hB_split)) (Real.rpow_pos_of_pos hB_pos _)
    let s : ℕ := Nat.log 2 (L j).card
    have hk_pos : 0 < 2 ^ s := pow_pos (by norm_num) s
    have hk_le_L : 2 ^ s ≤ (L j).card := Nat.pow_log_le_self 2 (Nat.ne_of_gt hL_pos)
    have hL_lt_2k : (L j).card < 2 * 2 ^ s := by
      simpa [s, pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by norm_num) (L j).card
    have hs_le : s ≤ Nat.log 2 (Fintype.card F) := by
      refine Nat.le_log_of_pow_le (by norm_num) ?_
      have hB_le_q2 : ((B j).card : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := by
        exact_mod_cast (Finset.card_le_card (Finset.subset_univ (B j))).trans_eq
          (by rw [Finset.card_univ, Fintype.card_prod, sq])
      have hk_r : ((2 ^ s : ℕ) : ℝ) ≤ (Fintype.card F : ℝ) :=
        (Nat.cast_le.mpr hk_le_L).trans <| hL_le_sqrt.trans <|
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hB_le_q2 (by norm_num)).trans_eq
            (by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg _)])
      exact_mod_cast hk_r
    refine ⟨s, hs_le, L j, hk_pos, (Nat.cast_le.mpr hk_le_L).trans hL_le_sqrt, ?_, ?_, ?_, ?_⟩
    · have h2k : ((L j).card : ℝ) ≤ 2 * ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast le_of_lt hL_lt_2k
      linarith [Nat.cast_nonneg (α := ℝ) (2 ^ s)]
    · intro ℓ _
      have hcard_le : (B j ∩ lineFinset ℓ).card ≤ (steps.get i₀).2.card :=
        (Finset.card_le_card (Finset.inter_subset_inter_right hB_sub_rem)).trans (hsuf₀.2 ℓ)
      have hk_pos_r : (0 : ℝ) < ((2 ^ s : ℕ) : ℝ) := Nat.cast_pos.mpr hk_pos
      have hB_low_k : ((2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ j ≤ ((B j).card : ℝ) := by
        exact_mod_cast (Nat.mul_le_mul_right _ hk_le_L).trans hB_low
      have hpow2 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ, mul_comm]
      rw [le_div_iff₀ hk_pos_r]
      calc ((B j ∩ lineFinset ℓ).card : ℝ) * ((2 ^ s : ℕ) : ℝ)
          ≤ ((steps.get i₀).2.card : ℝ) * ((2 ^ s : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Nat.cast_nonneg _)
        _ ≤ (2 * (2 : ℝ) ^ j) * ((2 ^ s : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        _ = 2 * (((2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ j) := by ring
        _ ≤ 4 * ((B j).card : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (B j).card]
    · intro ℓ hℓ
      have hsub_u : B j ∩ lineFinset ℓ ⊆ (L j).biUnion fun ℓ' ↦ lineFinset ℓ' ∩ lineFinset ℓ := by
        intro x hx
        rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).1 with ⟨i, hi, hxi⟩
        exact Finset.mem_biUnion.mpr ⟨(steps.get i).1, Finset.mem_image_of_mem _ hi,
          Finset.mem_inter.mpr ⟨(hsub _ (List.get_mem steps i)).1 hxi,
            (Finset.mem_inter.mp hx).2⟩⟩
      have hcard_le : (B j ∩ lineFinset ℓ).card ≤ (L j).card := by
        calc (B j ∩ lineFinset ℓ).card
            ≤ ((L j).biUnion fun ℓ' ↦ lineFinset ℓ' ∩ lineFinset ℓ).card :=
              Finset.card_le_card hsub_u
          _ ≤ ∑ ℓ' ∈ L j, (lineFinset ℓ' ∩ lineFinset ℓ).card := Finset.card_biUnion_le
          _ ≤ ∑ _ℓ' ∈ L j, 1 := Finset.sum_le_sum (fun ℓ' hℓ' ↦
              card_inter_lineFinset_le_one (fun heq ↦ hℓ (heq ▸ hℓ')))
          _ = (L j).card := by simp
      have h2k : ((L j).card : ℝ) ≤ 2 * ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast le_of_lt hL_lt_2k
      have hnat : ((B j ∩ lineFinset ℓ).card : ℝ) ≤ ((L j).card : ℝ) := Nat.cast_le.mpr hcard_le
      linarith [Nat.cast_nonneg (α := ℝ) (2 ^ s)]
    · intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      exact Finset.mem_biUnion.mpr ⟨(steps.get i).1, Finset.mem_image_of_mem _ hi,
        (hsub _ (List.get_mem steps i)).1 hxi⟩

/-- Rectangle upper bound for a `(k, c)`-regular set (`1 ≤ c`, `-1` not a square):
`R(A) ≤ (2 + 2 c + c ^ 4) |A| ^ 2 k`. -/
theorem rectangleCount_le_of_regularOnFrame (hns : ¬ IsSquare (-1 : F))
    {A : Finset (F × F)} {L : Finset (AffineLine F)} {k : ℕ} {c : ℝ}
    (hc : 1 ≤ c) (hA : IsRegularOnFrame A L k c) :
    (rectangleCount A : ℝ) ≤ (2 + 2 * c + c ^ 4) * (A.card : ℝ) ^ 2 * (k : ℝ) := by
  rcases hA with ⟨hk, _, hL_card, hL_in, hL_out, _⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hc0 : (0 : ℝ) ≤ c := by linarith
  have hinc : (rectangleCount A : ℝ) ≤
      2 * (A.card : ℝ) ^ 2 + ∑ x₀ ∈ A, (pointLineIncidences A (perpLineFamily A x₀) : ℝ) := by
    exact_mod_cast rectangleCount_le_sum_incidences hns A
  have hframe_inc : (pointLineIncidences A L : ℝ) ≤ c ^ 2 * (A.card : ℝ) := by
    rw [pointLineIncidences_def, Nat.cast_sum]
    calc ∑ ℓ ∈ L, ((A ∩ lineFinset ℓ).card : ℝ)
        ≤ ∑ _ℓ ∈ L, (c * (A.card : ℝ) / (k : ℝ)) := Finset.sum_le_sum hL_in
      _ = (L.card : ℝ) * (c * (A.card : ℝ) / (k : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (c * (k : ℝ)) * (c * (A.card : ℝ) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hL_card (by positivity)
      _ = c ^ 2 * (A.card : ℝ) := by field_simp [ne_of_gt hk_pos]
  have hsum :
      ∑ x₀ ∈ A, (pointLineIncidences A (perpLineFamily A x₀) : ℝ) ≤
        c ^ 2 * (A.card : ℝ) ^ 2 + c * (A.card : ℝ) ^ 2 * (k : ℝ) := by
    calc _ ≤ ∑ _x₀ ∈ A, (c ^ 2 * (A.card : ℝ) + c * (A.card : ℝ) * (k : ℝ)) := by
          refine Finset.sum_le_sum (fun x₀ _ ↦ ?_)
          have hunion : perpLineFamily A x₀ =
              (perpLineFamily A x₀ ∩ L) ∪ (perpLineFamily A x₀ \ L) := by
            ext ℓ; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
          have hsplit : (pointLineIncidences A (perpLineFamily A x₀) : ℝ) ≤
              (pointLineIncidences A (perpLineFamily A x₀ ∩ L) : ℝ) +
                (pointLineIncidences A (perpLineFamily A x₀ \ L) : ℝ) := by
            exact_mod_cast (hunion ▸ pointLineIncidences_union_right_le A _ _)
          have h1 : (pointLineIncidences A (perpLineFamily A x₀ ∩ L) : ℝ) ≤
              c ^ 2 * (A.card : ℝ) :=
            (Nat.cast_le.mpr (pointLineIncidences_mono Finset.Subset.rfl
              Finset.inter_subset_right)).trans hframe_inc
          have h2 : (pointLineIncidences A (perpLineFamily A x₀ \ L) : ℝ) ≤
              c * (A.card : ℝ) * (k : ℝ) := by
            rw [pointLineIncidences_def, Nat.cast_sum]
            have hcard : ((perpLineFamily A x₀ \ L).card : ℝ) ≤ (A.card : ℝ) := by
              have hle : (perpLineFamily A x₀ \ L).card ≤ A.card := by
                calc (perpLineFamily A x₀ \ L).card ≤ (perpLineFamily A x₀).card :=
                      Finset.card_le_card Finset.sdiff_subset
                  _ = (A.erase x₀).card := card_perpLineFamily_of_not_isSquare_neg_one hns A x₀
                  _ ≤ A.card := Finset.card_erase_le
              exact_mod_cast hle
            calc _ ≤ ∑ _ℓ ∈ perpLineFamily A x₀ \ L, (c * (k : ℝ)) :=
                  Finset.sum_le_sum (fun ℓ hℓ ↦ hL_out ℓ (Finset.mem_sdiff.mp hℓ).2)
              _ = ((perpLineFamily A x₀ \ L).card : ℝ) * (c * (k : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (A.card : ℝ) * (c * (k : ℝ)) :=
                  mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = c * (A.card : ℝ) * (k : ℝ) := by ring
          linarith
      _ = (A.card : ℝ) * (c ^ 2 * (A.card : ℝ) + c * (A.card : ℝ) * (k : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = c ^ 2 * (A.card : ℝ) ^ 2 + c * (A.card : ℝ) ^ 2 * (k : ℝ) := by ring
  have hc2 : c ^ 2 ≤ c ^ 4 := pow_le_pow_right₀ hc (by norm_num)
  have hA2 : (0 : ℝ) ≤ (A.card : ℝ) ^ 2 := sq_nonneg _
  have h1 : (2 + c ^ 2) * (A.card : ℝ) ^ 2 ≤ (2 + c ^ 2) * (A.card : ℝ) ^ 2 * (k : ℝ) :=
    le_mul_of_one_le_right (by positivity) hk1
  have h2 : (2 + c ^ 2 + c) * ((A.card : ℝ) ^ 2 * (k : ℝ)) ≤
      (2 + 2 * c + c ^ 4) * ((A.card : ℝ) ^ 2 * (k : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- Rectangle upper bound for a `c`-irregular set (`0 ≤ c`, `-1` not a square):
`R(A) ≤ (2 + c) |A| ^ (5 / 2)`. -/
theorem rectangleCount_le_of_irregular (hns : ¬ IsSquare (-1 : F))
    {A : Finset (F × F)} {c : ℝ} (hc : 0 ≤ c) (hA : IsIrregularWithConst A c) :
    (rectangleCount A : ℝ) ≤ (2 + c) * (A.card : ℝ) ^ (5 / 2 : ℝ) := by
  by_cases hA0 : A.card = 0
  · rw [Finset.card_eq_zero.mp hA0]; simp
  · have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hA0
    have hinc : (rectangleCount A : ℝ) ≤
        2 * (A.card : ℝ) ^ 2 + ∑ x₀ ∈ A, (pointLineIncidences A (perpLineFamily A x₀) : ℝ) := by
      exact_mod_cast rectangleCount_le_sum_incidences hns A
    have hsum : ∑ x₀ ∈ A, (pointLineIncidences A (perpLineFamily A x₀) : ℝ) ≤
        c * (A.card : ℝ) ^ (5 / 2 : ℝ) := by
      calc _ ≤ ∑ _x₀ ∈ A, ((A.card : ℝ) * (c * (A.card : ℝ) ^ (1 / 2 : ℝ))) := by
            refine Finset.sum_le_sum (fun x₀ _ ↦ ?_)
            rw [pointLineIncidences_def, Nat.cast_sum]
            have hL : ((perpLineFamily A x₀).card : ℝ) ≤ (A.card : ℝ) := by
              rw [card_perpLineFamily_of_not_isSquare_neg_one hns]
              exact_mod_cast Finset.card_erase_le
            calc _ ≤ ∑ _ℓ ∈ perpLineFamily A x₀, (c * (A.card : ℝ) ^ (1 / 2 : ℝ)) :=
                  Finset.sum_le_sum (fun ℓ _ ↦ hA ℓ)
              _ = ((perpLineFamily A x₀).card : ℝ) * (c * (A.card : ℝ) ^ (1 / 2 : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (A.card : ℝ) * (c * (A.card : ℝ) ^ (1 / 2 : ℝ)) :=
                  mul_le_mul_of_nonneg_right hL (by positivity)
        _ = c * ((A.card : ℝ) ^ 2 * (A.card : ℝ) ^ (1 / 2 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ = c * (A.card : ℝ) ^ (5 / 2 : ℝ) := by
            rw [← Real.rpow_natCast (A.card : ℝ) 2, ← Real.rpow_add (by positivity)]; norm_num
    have hsq_le : (A.card : ℝ) ^ 2 ≤ (A.card : ℝ) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (A.card : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
    linarith

private lemma sum_restrictedDirPairCount_frame_le
    {A : Finset (F × F)} {L : Finset (AffineLine F)} {k M : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (hA : IsRegularOnFrame A L k c) (hAM : A.card ≤ M) :
    ∑ θ : Direction F, (restrictedDirPairCount A L θ : ℝ) ≤
      c ^ 3 * (M : ℝ) ^ 2 / (k : ℝ) := by
  rcases hA with ⟨hk, _, hL_card, hL_in, _, _⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hAM_r : (A.card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hAM
  have hsum_nat : ∑ θ : Direction F, restrictedDirPairCount A L θ =
      ∑ ℓ ∈ L, (A ∩ lineFinset ℓ).card * ((A ∩ lineFinset ℓ).card - 1) := by
    simp only [restrictedDirPairCount_def]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [← Nat.cast_sum, hsum_nat, Nat.cast_sum]
  calc ∑ ℓ ∈ L, (((A ∩ lineFinset ℓ).card * ((A ∩ lineFinset ℓ).card - 1) : ℕ) : ℝ)
      ≤ ∑ _ℓ ∈ L, (c * (M : ℝ) / (k : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum (fun ℓ hℓ ↦ ?_)
        have hle : ((A ∩ lineFinset ℓ).card : ℝ) ≤ c * (M : ℝ) / (k : ℝ) :=
          (hL_in ℓ hℓ).trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hAM_r hc) (le_of_lt hk_pos))
        rw [Nat.cast_mul, sq]
        exact mul_le_mul hle ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hle)
          (Nat.cast_nonneg _) (by positivity)
    _ = (L.card : ℝ) * (c * (M : ℝ) / (k : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (c * (k : ℝ)) * (c * (M : ℝ) / (k : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hL_card (sq_nonneg _)
    _ = c ^ 3 * (M : ℝ) ^ 2 / (k : ℝ) := by field_simp [ne_of_gt hk_pos]

/-- Trapezoid upper bound for two `(k, c)`-regular sets (`1 ≤ c`) of cardinality at most `M`:
`T(A, B) ≤ (c + 2 c ^ 4) M ^ 3 k + c ^ 6 M ^ 4 / k ^ 2`. -/
theorem trapezoidCount_le_of_regularOnFrame
    {A B : Finset (F × F)} {L_A L_B : Finset (AffineLine F)} {k M : ℕ} {c : ℝ}
    (hc : 1 ≤ c) (hA : IsRegularOnFrame A L_A k c) (hB : IsRegularOnFrame B L_B k c)
    (hAM : A.card ≤ M) (hBM : B.card ≤ M) :
    (trapezoidCount A B : ℝ) ≤
      (c + 2 * c ^ 4) * (M : ℝ) ^ 3 * (k : ℝ) + c ^ 6 * (M : ℝ) ^ 4 / (k : ℝ) ^ 2 := by
  have hc0 : (0 : ℝ) ≤ c := by linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hA.1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hAM_r : (A.card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hAM
  have hBM_r : (B.card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hBM
  let FA : Direction F → ℝ := fun θ ↦ (restrictedDirPairCount A L_A θ : ℝ)
  let NA : Direction F → ℝ := fun θ ↦ (restrictedDirPairCount A (Finset.univ \ L_A) θ : ℝ)
  let FB : Direction F → ℝ := fun θ ↦ (restrictedDirPairCount B L_B θ : ℝ)
  let NB : Direction F → ℝ := fun θ ↦ (restrictedDirPairCount B (Finset.univ \ L_B) θ : ℝ)
  have hFA_sum : ∑ θ : Direction F, FA θ ≤ c ^ 3 * (M : ℝ) ^ 2 / (k : ℝ) :=
    sum_restrictedDirPairCount_frame_le hc0 hA hAM
  have hFB_sum : ∑ θ : Direction F, FB θ ≤ c ^ 3 * (M : ℝ) ^ 2 / (k : ℝ) :=
    sum_restrictedDirPairCount_frame_le hc0 hB hBM
  have hNA_pt : ∀ θ : Direction F, NA θ ≤ c * (k : ℝ) * (M : ℝ) := fun θ ↦
    (restrictedDirPairCount_le_mul_card_real A (Finset.univ \ L_A) θ (by positivity)
      (fun ℓ hℓ _ ↦ hA.2.2.2.2.1 ℓ (Finset.mem_sdiff.mp hℓ).2)).trans
      (mul_le_mul_of_nonneg_left hAM_r (by positivity))
  have hNB_pt : ∀ θ : Direction F, NB θ ≤ c * (k : ℝ) * (M : ℝ) := fun θ ↦
    (restrictedDirPairCount_le_mul_card_real B (Finset.univ \ L_B) θ (by positivity)
      (fun ℓ hℓ _ ↦ hB.2.2.2.2.1 ℓ (Finset.mem_sdiff.mp hℓ).2)).trans
      (mul_le_mul_of_nonneg_left hBM_r (by positivity))
  have hNB_sum : ∑ θ : Direction F, NB θ ≤ (M : ℝ) ^ 2 := by
    calc ∑ θ : Direction F, NB θ
        ≤ ∑ θ : Direction F, (dirPairCount B θ : ℝ) :=
          Finset.sum_le_sum (fun θ _ ↦ by
            dsimp only [NB]
            exact_mod_cast (restrictedDirPairCount_mono B (Finset.subset_univ _) θ).trans_eq
              (restrictedDirPairCount_univ B θ))
      _ ≤ (B.card : ℝ) ^ 2 := by exact_mod_cast sum_dirPairCount_le_sq B
      _ ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hBM_r 2
  have hsplit : (trapezoidCount A B : ℝ) =
      (∑ θ : Direction F, FA θ * FB θ) + (∑ θ : Direction F, FA θ * NB θ) +
      (∑ θ : Direction F, NA θ * FB θ) + (∑ θ : Direction F, NA θ * NB θ) := by
    rw [trapezoidCount_eq_sum_dirPairCount, Nat.cast_sum]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun θ _ ↦ ?_)
    have h1 : (dirPairCount A θ : ℝ) = FA θ + NA θ := by
      dsimp only [FA, NA]; exact_mod_cast (restrictedDirPairCount_add_compl A L_A θ).symm
    have h2 : (dirPairCount B θ : ℝ) = FB θ + NB θ := by
      dsimp only [FB, NB]; exact_mod_cast (restrictedDirPairCount_add_compl B L_B θ).symm
    rw [Nat.cast_mul, h1, h2]; ring
  have hFF : ∑ θ : Direction F, FA θ * FB θ ≤ c ^ 6 * (M : ℝ) ^ 4 / (k : ℝ) ^ 2 := by
    calc ∑ θ : Direction F, FA θ * FB θ
        ≤ (∑ θ : Direction F, FA θ) * (∑ θ : Direction F, FB θ) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum (fun θ hθ ↦ mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hθ) (Nat.cast_nonneg _))
      _ ≤ (c ^ 3 * (M : ℝ) ^ 2 / (k : ℝ)) * (c ^ 3 * (M : ℝ) ^ 2 / (k : ℝ)) :=
          mul_le_mul hFA_sum hFB_sum (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
      _ = c ^ 6 * (M : ℝ) ^ 4 / (k : ℝ) ^ 2 := by ring
  have hmix : ∀ {f g : Direction F → ℝ}, (∀ θ, 0 ≤ f θ) →
      ∑ θ : Direction F, f θ ≤ c ^ 3 * (M : ℝ) ^ 2 / (k : ℝ) →
      (∀ θ, g θ ≤ c * (k : ℝ) * (M : ℝ)) →
      ∑ θ : Direction F, f θ * g θ ≤ c ^ 4 * (M : ℝ) ^ 3 * (k : ℝ) := by
    intro f g hf hfs hgb
    calc ∑ θ : Direction F, f θ * g θ
        ≤ (∑ θ : Direction F, f θ) * (c * (k : ℝ) * (M : ℝ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum (fun θ _ ↦ mul_le_mul_of_nonneg_left (hgb θ) (hf θ))
      _ ≤ (c ^ 3 * (M : ℝ) ^ 2 / (k : ℝ)) * (c * (k : ℝ) * (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hfs (by positivity)
      _ = c ^ 4 * (M : ℝ) ^ 3 := by field_simp [ne_of_gt hk_pos]
      _ ≤ c ^ 4 * (M : ℝ) ^ 3 * (k : ℝ) := le_mul_of_one_le_right (by positivity) hk1
  have hFN := hmix (fun _ ↦ Nat.cast_nonneg _) hFA_sum hNB_pt
  have hNF : ∑ θ : Direction F, NA θ * FB θ ≤ c ^ 4 * (M : ℝ) ^ 3 * (k : ℝ) := by
    simpa [mul_comm] using hmix (fun _ ↦ Nat.cast_nonneg _) hFB_sum hNA_pt
  have hNN : ∑ θ : Direction F, NA θ * NB θ ≤ c * (M : ℝ) ^ 3 * (k : ℝ) := by
    calc ∑ θ : Direction F, NA θ * NB θ
        ≤ (c * (k : ℝ) * (M : ℝ)) * (∑ θ : Direction F, NB θ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum (fun θ _ ↦ mul_le_mul_of_nonneg_right (hNA_pt θ)
            (Nat.cast_nonneg _))
      _ ≤ (c * (k : ℝ) * (M : ℝ)) * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hNB_sum (by positivity)
      _ = c * (M : ℝ) ^ 3 * (k : ℝ) := by ring
  linarith

/-- Trapezoid upper bound when `A` is `c`-irregular (`0 ≤ c`):
`T(A, B) ≤ c |A| ^ (3 / 2) |B| ^ 2`. -/
theorem trapezoidCount_le_of_irregular {A : Finset (F × F)} {c : ℝ}
    (hc : 0 ≤ c) (hA : IsIrregularWithConst A c) (B : Finset (F × F)) :
    (trapezoidCount A B : ℝ) ≤ c * (A.card : ℝ) ^ (3 / 2 : ℝ) * (B.card : ℝ) ^ 2 := by
  rw [trapezoidCount_eq_sum_dirPairCount, Nat.cast_sum]
  have hA_pt : ∀ θ : Direction F, (dirPairCount A θ : ℝ) ≤ c * (A.card : ℝ) ^ (3 / 2 : ℝ) := by
    intro θ
    rw [← restrictedDirPairCount_univ A θ]
    calc (restrictedDirPairCount A Finset.univ θ : ℝ)
        ≤ (c * (A.card : ℝ) ^ (1 / 2 : ℝ)) * (A.card : ℝ) :=
          restrictedDirPairCount_le_mul_card_real A Finset.univ θ (by positivity) (fun ℓ _ _ ↦ hA ℓ)
      _ = c * (A.card : ℝ) ^ (3 / 2 : ℝ) := by
          by_cases hA0 : A.card = 0
          · simp [hA0]
          · have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0)
            rw [mul_assoc, ← Real.rpow_add_one (ne_of_gt hpos)]; norm_num
  calc ∑ θ : Direction F, ((dirPairCount A θ * dirPairCount B θ : ℕ) : ℝ)
      ≤ (c * (A.card : ℝ) ^ (3 / 2 : ℝ)) * ∑ θ : Direction F, (dirPairCount B θ : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun θ _ ↦ by
          rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right (hA_pt θ) (Nat.cast_nonneg _))
    _ ≤ (c * (A.card : ℝ) ^ (3 / 2 : ℝ)) * (B.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast sum_dirPairCount_le_sq B) (by positivity)

/-- Symmetric Cauchy–Schwarz trapezoid upper bound when both `A` and `B` are `c`-irregular
(`0 ≤ c`): `T(A, B) ≤ c |A| ^ (7 / 4) |B| ^ (7 / 4)`. -/
theorem trapezoidCount_le_of_irregular_both {A B : Finset (F × F)} {c : ℝ}
    (hc : 0 ≤ c) (hA : IsIrregularWithConst A c) (hB : IsIrregularWithConst B c) :
    (trapezoidCount A B : ℝ) ≤
      c * (A.card : ℝ) ^ (7 / 4 : ℝ) * (B.card : ℝ) ^ (7 / 4 : ℝ) := by
  have henergy : ∀ {S : Finset (F × F)}, IsIrregularWithConst S c →
      (dirEnergy S : ℝ) ≤ c * (S.card : ℝ) ^ (7 / 2 : ℝ) := by
    intro S hS
    rw [← restrictedDirEnergy_univ S]
    calc (restrictedDirEnergy S Finset.univ : ℝ)
        ≤ (c * (S.card : ℝ) ^ (1 / 2 : ℝ)) * (S.card : ℝ) ^ 3 :=
          restrictedDirEnergy_le_of_card_inter_le S Finset.univ (by positivity) (fun ℓ _ ↦ hS ℓ)
      _ = c * (S.card : ℝ) ^ (7 / 2 : ℝ) := by
          by_cases hS0 : S.card = 0
          · simp [hS0]
          · have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
            rw [mul_assoc, ← Real.rpow_natCast (S.card : ℝ) 3, ← Real.rpow_add hpos]; norm_num
  calc (trapezoidCount A B : ℝ)
      ≤ ((dirEnergy A : ℝ) * (dirEnergy B : ℝ)) ^ (1 / 2 : ℝ) :=
        trapezoidCount_le_rpow_dirEnergy_mul A B
    _ ≤ ((c * (A.card : ℝ) ^ (7 / 2 : ℝ)) * (c * (B.card : ℝ) ^ (7 / 2 : ℝ))) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity)
          (mul_le_mul (henergy hA) (henergy hB) (Nat.cast_nonneg _) (by positivity)) (by norm_num)
    _ = (c ^ 2 * ((A.card : ℝ) ^ (7 / 2 : ℝ) * (B.card : ℝ) ^ (7 / 2 : ℝ))) ^ (1 / 2 : ℝ) := by
        ring_nf
    _ = c * (A.card : ℝ) ^ (7 / 4 : ℝ) * (B.card : ℝ) ^ (7 / 4 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.sqrt_eq_rpow (c ^ 2), Real.sqrt_sq hc,
          ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num; ring

/-- General-field bilinear configuration bound for two `(k, c)`-regular sets (`1 ≤ c`, `-1` not a
square) of cardinality at most `M`:
`B(A, B) ≤ 5 c ^ 6 (M ^ (8 / 3) |F| ^ (2 / 3) + M ^ (7 / 2))`. -/
theorem bilinearConfigBound_le_of_regularOnFrame (hns : ¬ IsSquare (-1 : F))
    {A B : Finset (F × F)} {L_A L_B : Finset (AffineLine F)} {k M : ℕ} {c : ℝ}
    (hc : 1 ≤ c) (hA : IsRegularOnFrame A L_A k c) (hB : IsRegularOnFrame B L_B k c)
    (hAM : A.card ≤ M) (hBM : B.card ≤ M) :
    bilinearConfigBound A B ≤
      5 * c ^ 6 *
        ((M : ℝ) ^ (8 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) + (M : ℝ) ^ (7 / 2 : ℝ)) := by
  by_cases hM0 : M = 0
  · subst hM0
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hAM)
    subst hA0
    exact (bilinearConfigBound_le_trapezoidCount ∅ B).trans (by simp)
  · have hm : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
    have hq : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hA.1
    have hAM_r : (A.card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hAM
    have hc0 : 1 ≤ c ^ 6 := one_le_pow₀ hc
    have hc1 : c ≤ c ^ 6 := le_self_pow₀ hc (by norm_num)
    have hc4 : c ^ 4 ≤ c ^ 6 := pow_le_pow_right₀ hc (by norm_num)
    by_cases hthr : (k : ℝ) ≤ (M : ℝ) ^ (2 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (-(1 / 3 : ℝ))
    · have hrect : ∀ {S : Finset (F × F)} {L : Finset (AffineLine F)},
          IsRegularOnFrame S L k c → S.card ≤ M →
          (rectangleCount S : ℝ) ≤ (2 + 2 * c + c ^ 4) * (M : ℝ) ^ 2 * (k : ℝ) :=
        fun hS hSM ↦ (rectangleCount_le_of_regularOnFrame hns hc hS).trans <|
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hSM) 2) (by positivity))
            (le_of_lt hk)
      have hprod : ((rectangleCount A : ℝ) * (rectangleCount B : ℝ)) ^ (1 / 2 : ℝ) ≤
          (2 + 2 * c + c ^ 4) * (M : ℝ) ^ 2 * (k : ℝ) := by
        calc _ ≤ (((2 + 2 * c + c ^ 4) * (M : ℝ) ^ 2 * (k : ℝ)) ^ 2) ^ (1 / 2 : ℝ) := by
              rw [sq]; exact Real.rpow_le_rpow (by positivity)
                (mul_le_mul (hrect hA hAM) (hrect hB hBM) (Nat.cast_nonneg _) (by positivity))
                (by norm_num)
          _ = (2 + 2 * c + c ^ 4) * (M : ℝ) ^ 2 * (k : ℝ) := by
              rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
      have hexp : (Fintype.card F : ℝ) * ((M : ℝ) ^ 2 *
            ((M : ℝ) ^ (2 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (-(1 / 3 : ℝ)))) =
          (M : ℝ) ^ (8 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) := by
        have hM : (M : ℝ) ^ 2 * (M : ℝ) ^ (2 / 3 : ℝ) = (M : ℝ) ^ (8 / 3 : ℝ) := by
          rw [← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_add hm]; norm_num
        have hQ : (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (-(1 / 3 : ℝ)) =
            (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_one_add' (le_of_lt hq) (by norm_num)]; norm_num
        calc _ = ((M : ℝ) ^ 2 * (M : ℝ) ^ (2 / 3 : ℝ)) *
                ((Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (-(1 / 3 : ℝ))) := by ring
          _ = _ := by rw [hM, hQ]
      have hstep1 : bilinearConfigBound A B ≤
          (2 + 2 * c + c ^ 4) * ((M : ℝ) ^ (8 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (2 / 3 : ℝ)) := by
        calc bilinearConfigBound A B
            ≤ (Fintype.card F : ℝ) * ((rectangleCount A : ℝ) * (rectangleCount B : ℝ)) ^
                (1 / 2 : ℝ) := bilinearConfigBound_le_mul_sqrt_rectangleCount A B
          _ ≤ (Fintype.card F : ℝ) * ((2 + 2 * c + c ^ 4) * (M : ℝ) ^ 2 * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hprod (le_of_lt hq)
          _ ≤ (2 + 2 * c + c ^ 4) * ((Fintype.card F : ℝ) * ((M : ℝ) ^ 2 *
                ((M : ℝ) ^ (2 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (-(1 / 3 : ℝ))))) := by
              have h := mul_le_mul_of_nonneg_left hthr
                (show (0 : ℝ) ≤ (2 + 2 * c + c ^ 4) * (Fintype.card F : ℝ) * (M : ℝ) ^ 2 by
                  positivity)
              linarith
          _ = _ := by rw [hexp]
      exact hstep1.trans <| (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans <|
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · push Not at hthr
      have hterm1 : (M : ℝ) ^ 3 * (k : ℝ) ≤ (M : ℝ) ^ (7 / 2 : ℝ) := by
        have hk_sqrt : (k : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) :=
          hA.2.1.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hAM_r (by norm_num))
        exact (mul_le_mul_of_nonneg_left hk_sqrt (by positivity)).trans_eq
          (by rw [← Real.rpow_natCast (M : ℝ) 3, ← Real.rpow_add hm]; norm_num)
      have hterm2 : (M : ℝ) ^ 4 / (k : ℝ) ^ 2 ≤
          (M : ℝ) ^ (8 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) := by
        have hksq :
            (M : ℝ) ^ (4 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (-(2 / 3 : ℝ)) ≤ (k : ℝ) ^ 2 := by
          have hpow := pow_le_pow_left₀ (by positivity) (le_of_lt hthr) 2
          rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (2 / 3 : ℝ)) 2,
            ← Real.rpow_mul (le_of_lt hm),
            ← Real.rpow_natCast ((Fintype.card F : ℝ) ^ (-(1 / 3 : ℝ))) 2,
            ← Real.rpow_mul (le_of_lt hq)] at hpow
          norm_num at hpow; exact hpow
        rw [div_le_iff₀ (sq_pos_of_pos hk)]
        have hM4 : (M : ℝ) ^ (8 / 3 : ℝ) * (M : ℝ) ^ (4 / 3 : ℝ) = (M : ℝ) ^ 4 := by
          rw [← Real.rpow_add hm]; norm_num
        have hQ0 : (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) *
            (Fintype.card F : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
          rw [← Real.rpow_add hq]; norm_num
        calc (M : ℝ) ^ 4
            = ((M : ℝ) ^ (8 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (2 / 3 : ℝ)) *
                ((M : ℝ) ^ (4 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (-(2 / 3 : ℝ))) := by
              rw [← mul_one ((M : ℝ) ^ 4), ← hM4, ← hQ0]; ring
          _ ≤ ((M : ℝ) ^ (8 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (2 / 3 : ℝ)) * (k : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hksq (by positivity)
      calc bilinearConfigBound A B
          ≤ (trapezoidCount A B : ℝ) := bilinearConfigBound_le_trapezoidCount A B
        _ ≤ (c + 2 * c ^ 4) * ((M : ℝ) ^ 3 * (k : ℝ)) + c ^ 6 * ((M : ℝ) ^ 4 / (k : ℝ) ^ 2) := by
            have hT := trapezoidCount_le_of_regularOnFrame hc hA hB hAM hBM
            rw [mul_assoc, mul_div_assoc] at hT; exact hT
        _ ≤ (5 * c ^ 6) * (M : ℝ) ^ (7 / 2 : ℝ) +
              (5 * c ^ 6) * ((M : ℝ) ^ (8 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (2 / 3 : ℝ)) :=
            add_le_add (mul_le_mul (by linarith) hterm1 (by positivity) (by positivity))
              (mul_le_mul (by linarith) hterm2 (by positivity) (by positivity))
        _ = 5 * c ^ 6 *
              ((M : ℝ) ^ (8 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) +
                (M : ℝ) ^ (7 / 2 : ℝ)) := by ring

/-- General-field bilinear configuration bound for two `c`-irregular sets (`0 ≤ c`) of cardinality
at most `M`: `B(A, B) ≤ c M ^ (7 / 2)`. -/
theorem bilinearConfigBound_le_of_irregular {A B : Finset (F × F)} {M : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (hA : IsIrregularWithConst A c) (hB : IsIrregularWithConst B c)
    (hAM : A.card ≤ M) (hBM : B.card ≤ M) :
    bilinearConfigBound A B ≤ c * (M : ℝ) ^ (7 / 2 : ℝ) := by
  calc bilinearConfigBound A B
      ≤ (trapezoidCount A B : ℝ) := bilinearConfigBound_le_trapezoidCount A B
    _ ≤ c * (A.card : ℝ) ^ (7 / 4 : ℝ) * (B.card : ℝ) ^ (7 / 4 : ℝ) :=
        trapezoidCount_le_of_irregular_both hc hA hB
    _ ≤ c * (M : ℝ) ^ (7 / 4 : ℝ) * (M : ℝ) ^ (7 / 4 : ℝ) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hAM) (by norm_num))
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hBM) (by norm_num))
          (by positivity) (by positivity)) hc
    _ = c * (M : ℝ) ^ (7 / 2 : ℝ) := by
        by_cases hM0 : M = 0
        · simp [hM0]
        · have hm : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
          rw [mul_assoc, ← Real.rpow_add hm]; norm_num

end Regularity

/-! ### 4. Prime-field witnesses and isotropic sharpness -/

section ConfigWitnesses

/-- Sharpness witness over `ZMod 5`: the isotropic line `y = 2 x` has cardinality `5` and achieves
`rectangleCount A = 5 ^ 4 = 625`, violating the `4 |A| ^ (5 / 2)` bound when `-1` is a square. -/
theorem witness_zmod5_isotropic_line_rectangles :
    let A : Finset (ZMod 5 × ZMod 5) := lineFinset (AffineLine.nonVertical 2 0)
    A.card = 5 ∧ rectangleCount A = 5 ^ 4 := by
  intro A
  have hcard : A.card = 5 := by rw [card_lineFinset, ZMod.card]
  refine ⟨hcard, ?_⟩
  have hcorner : ∀ x y z : ZMod 5 × ZMod 5, x ∈ A → y ∈ A → z ∈ A → IsCorner x y z := by
    intro x y z hx hy hz
    simp only [A, mem_lineFinset_iff, AffineLine.mem_nonVertical, add_zero] at hx hy hz
    rw [isCorner_iff, dotProd2_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.snd_sub,
      hx, hy, hz]
    have h5 : (1 + 2 * 2 : ZMod 5) = 0 := by decide
    calc (y.1 - x.1) * (z.1 - y.1) + (2 * y.1 - 2 * x.1) * (2 * z.1 - 2 * y.1)
        = (1 + 2 * 2) * ((y.1 - x.1) * (z.1 - y.1)) := by ring
      _ = 0 := by rw [h5, zero_mul]
  have hrect_eq : rectangleFinset A = A ×ˢ A ×ˢ A ×ˢ A := by
    ext q
    simp only [mem_rectangleFinset_iff, Finset.mem_product]
    exact ⟨fun ⟨h0, h1, h2, h3, _⟩ ↦ ⟨h0, h1, h2, h3⟩,
      fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h0, h1, h2, h3,
        hcorner _ _ _ h0 h1 h2, hcorner _ _ _ h1 h2 h3,
        hcorner _ _ _ h2 h3 h0, hcorner _ _ _ h3 h0 h1⟩⟩
  rw [rectangleCount_def, hrect_eq, Finset.card_product, Finset.card_product, Finset.card_product,
    hcard]
  norm_num

/-- Nontrivial `ZMod 3` witnesses (positive and negative) for `IsCorner`, `IsRectangle`,
`IsTrapezoid`, `rectangleCount`, `trapezoidCount`, and `bilinearConfigBound`. -/
theorem witness_zmod3_configs :
    let A : Finset (ZMod 3 × ZMod 3) := {(0, 0), (1, 0), (1, 1), (0, 1)}
    IsCorner ((0 : ZMod 3), 0) (1, 0) (1, 1) ∧
    ¬ IsCorner ((0 : ZMod 3), 0) (1, 0) (2, 0) ∧
    IsRectangle (((0 : ZMod 3), 0), (1, 0), (1, 1), (0, 1)) ∧
    ¬ IsRectangle (((0 : ZMod 3), 0), (1, 0), (2, 0), (0, 1)) ∧
    IsTrapezoid (((0 : ZMod 3), 0), (1, 0), (0, 1), (2, 1)) ∧
    ¬ IsTrapezoid (((0 : ZMod 3), 0), (1, 0), (0, 0), (0, 1)) ∧
    0 < rectangleCount A ∧ 0 < trapezoidCount A A ∧ 0 < bilinearConfigBound A A := by
  intro A
  have hc1 : IsCorner ((0 : ZMod 3), 0) (1, 0) (1, 1) := by decide
  have hc2 : ¬ IsCorner ((0 : ZMod 3), 0) (1, 0) (2, 0) := by decide
  have hr1 : IsRectangle (((0 : ZMod 3), 0), (1, 0), (1, 1), (0, 1)) := by decide
  have hr2 : ¬ IsRectangle (((0 : ZMod 3), 0), (1, 0), (2, 0), (0, 1)) := by decide
  have ht1 : IsTrapezoid (((0 : ZMod 3), 0), (1, 0), (0, 1), (2, 1)) := by
    refine ⟨by decide, by decide, 2, by decide, ?_⟩; decide
  have ht2 : ¬ IsTrapezoid (((0 : ZMod 3), 0), (1, 0), (0, 0), (0, 1)) := by
    rw [isTrapezoid_iff_dirOfDiff_eq]
    rintro ⟨_, _, hdir⟩
    rw [dirOfDiff_of_fst_ne (by decide), dirOfDiff_of_fst_eq (by decide)] at hdir
    cases hdir
  have hRpos : 0 < rectangleCount A := by
    rw [rectangleCount_def]
    exact Finset.card_pos.mpr ⟨((0, 0), (1, 0), (1, 1), (0, 1)),
      mem_rectangleFinset_iff.mpr ⟨by simp [A], by simp [A], by simp [A], by simp [A], hr1⟩⟩
  have hTpos : 0 < trapezoidCount A A := by
    rw [trapezoidCount_def]
    refine Finset.card_pos.mpr ⟨((0, 0), (1, 0), (0, 1), (1, 1)),
      mem_trapezoidFinset_iff.mpr ⟨by simp [A], by simp [A], by simp [A], by simp [A], ?_⟩⟩
    exact ⟨by decide, by decide, 1, by decide, by decide⟩
  have hBpos : 0 < bilinearConfigBound A A := by
    rw [bilinearConfigBound_def, lt_min_iff]
    refine ⟨Nat.cast_pos.mpr hTpos, mul_pos (Nat.cast_pos.mpr Fintype.card_pos) ?_⟩
    exact Real.rpow_pos_of_pos (mul_pos (Nat.cast_pos.mpr hRpos) (Nat.cast_pos.mpr hRpos)) _
  exact ⟨hc1, hc2, hr1, hr2, ht1, ht2, hRpos, hTpos, hBpos⟩

/-- Nontrivial `ZMod 3` witnesses (positive and negative) for `IsIrregularWithConst` and
`IsRegularOnFrame`. -/
theorem witness_zmod3_regularity :
    let A : Finset (ZMod 3 × ZMod 3) := {(0, 0), (1, 0), (1, 1), (0, 1)}
    let ℓ₀ : AffineLine (ZMod 3) := AffineLine.nonVertical 0 0
    let B : Finset (ZMod 3 × ZMod 3) := lineFinset ℓ₀
    IsIrregularWithConst A 1 ∧ ¬ IsIrregularWithConst B 1 ∧
    IsRegularOnFrame B {ℓ₀} 1 1 ∧ ¬ IsRegularOnFrame B ∅ 1 1 := by
  intro A ℓ₀ B
  have hAcard : A.card = 4 := by decide
  have hBcard : B.card = 3 := by rw [card_lineFinset, ZMod.card]
  have hirrA : IsIrregularWithConst A 1 := by
    intro ℓ
    have hle : (A ∩ lineFinset ℓ).card ≤ 2 := by
      have hall : ∀ l : AffineLine (ZMod 3), (A ∩ lineFinset l).card ≤ 2 := by decide
      exact hall ℓ
    have hsqrt : ((A.card : ℝ) ^ (1 / 2 : ℝ)) = 2 := by
      rw [hAcard, ← Real.sqrt_eq_rpow]
      have : ((4 : ℕ) : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [hsqrt, one_mul]; exact_mod_cast hle
  have hnotIrrB : ¬ IsIrregularWithConst B 1 := by
    intro h
    have hℓ := h ℓ₀
    have hinter : (B ∩ lineFinset ℓ₀).card = 3 := by rw [Finset.inter_self, hBcard]
    rw [hinter, hBcard, one_mul, ← Real.sqrt_eq_rpow] at hℓ
    have hsq := pow_le_pow_left₀ (by positivity) hℓ 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    norm_num at hsq
  have hregB : IsRegularOnFrame B {ℓ₀} 1 1 := by
    refine ⟨by norm_num, ?_, by simp, ?_, ?_, ?_⟩
    · rw [hBcard, ← Real.sqrt_eq_rpow, Nat.cast_one]
      exact (Real.sqrt_one.symm).trans_le (Real.sqrt_le_sqrt (by norm_num))
    · intro ℓ hℓ
      rw [Finset.mem_singleton.mp hℓ, Finset.inter_self, hBcard]; norm_num
    · intro ℓ hℓ
      have hne : ℓ₀ ≠ ℓ := fun heq ↦ hℓ (Finset.mem_singleton.mpr heq.symm)
      have hle : (B ∩ lineFinset ℓ).card ≤ 1 := card_inter_lineFinset_le_one hne
      simpa using (Nat.cast_le (α := ℝ).mpr hle)
    · intro x hx; exact Finset.mem_biUnion.mpr ⟨ℓ₀, Finset.mem_singleton_self _, hx⟩
  have hnotRegB : ¬ IsRegularOnFrame B ∅ 1 1 := by
    intro h
    have h0 : ((0 : ZMod 3), (0 : ZMod 3)) ∈ B := mem_lineFinset_iff.mpr (by decide)
    simpa using h.2.2.2.2.2 h0
  exact ⟨hirrA, hnotIrrB, hregB, hnotRegB⟩

end ConfigWitnesses

end FiniteFieldIncidence
