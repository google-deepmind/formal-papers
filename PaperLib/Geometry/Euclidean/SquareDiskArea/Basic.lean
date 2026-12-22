module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Planar Squares, $D_4$ Dihedral Symmetries, and Disk--Square Intersection Bounds

This module builds the planar coordinate, square, $D_4$ dihedral symmetry, and disk--square
intersection area infrastructure on `EuclideanSpace ℝ (Fin 2)`:

* **Planar coordinates, squares, clamping, and Lebesgue measure**: `EuclideanGeometry.planarPoint`,
  `EuclideanGeometry.planarMeasurableEquiv`, `EuclideanGeometry.centeredSquare`,
  `EuclideanGeometry.unitCoordSquare`, `EuclideanGeometry.clampToSquare` (non-expansive toward
  points of `centeredSquare L`), and exact planar Lebesgue volumes $L^2$ and $1$.
* **Square corners and $D_4$ symmetries**: the four clockwise corners
  `EuclideanGeometry.squareCorner`, adjacent and opposite inter-corner distances, exact $D_4$
  linear isometries `EuclideanGeometry.squareSymmetryLinearIsometryEquiv` and isometries
  `EuclideanGeometry.squareSymmetry` with inversion/composition index maps, Lebesgue measure
  preservation, invariance of `centeredSquare L`, and exact corner permutation
  `EuclideanGeometry.squareCornerPerm`.
* **Disk--square intersection area and corner/boundary bounds**: `EuclideanGeometry.diskSquareArea`,
  symmetry invariance, upper bound $\pi r^2$, measurability, exact interior value $\pi r^2$,
  exact half-disk and quarter-disk volumes, and all four corner/boundary upper and lower bounds for
  $0 < s \le r < L / 2$.

## Main declarations

* `EuclideanGeometry.planarPoint`, `EuclideanGeometry.planarMeasurableEquiv`,
  `EuclideanGeometry.centeredSquare`, `EuclideanGeometry.unitCoordSquare`,
  `EuclideanGeometry.clampToSquare`, `EuclideanGeometry.dist_clampToSquare_le`,
  `EuclideanGeometry.volume_centeredSquare`, `EuclideanGeometry.volume_unitCoordSquare`.
* `EuclideanGeometry.squareCorner`, `EuclideanGeometry.dist_squareCorner_adjacent`,
  `EuclideanGeometry.dist_squareCorner_opposite`,
  `EuclideanGeometry.squareSymmetryLinearIsometryEquiv`, `EuclideanGeometry.squareSymmetry`,
  `EuclideanGeometry.squareSymmetryInvIdx`, `EuclideanGeometry.squareSymmetryCompIdx`,
  `EuclideanGeometry.squareSymmetry_centeredSquare`,
  `EuclideanGeometry.volume_preserving_squareSymmetry`, `EuclideanGeometry.squareCornerPerm`,
  `EuclideanGeometry.squareSymmetry_squareCorner`.
* `EuclideanGeometry.diskSquareArea`, `EuclideanGeometry.diskSquareArea_squareSymmetry`,
  `EuclideanGeometry.diskSquareArea_le_pi_mul_sq`, `EuclideanGeometry.measurable_diskSquareArea`,
  `EuclideanGeometry.diskSquareArea_eq_pi_mul_sq`,
  `EuclideanGeometry.diskSquareArea_le_quarter_pi_add_sq`,
  `EuclideanGeometry.quarter_pi_add_trapezoid_le_diskSquareArea`,
  `EuclideanGeometry.diskSquareArea_le_half_pi_add_two_mul`,
  `EuclideanGeometry.half_pi_add_two_trapezoid_le_diskSquareArea`.

## Source correspondence

* Subsection:
  - Definition:
    `EuclideanGeometry.planarPoint`, `EuclideanGeometry.centeredSquare`,
    `EuclideanGeometry.unitCoordSquare`, `EuclideanGeometry.clampToSquare`,
    `EuclideanGeometry.squareCorner`, `EuclideanGeometry.squareSymmetryLinearIsometryEquiv`,
    `EuclideanGeometry.squareSymmetry`, `EuclideanGeometry.squareCornerPerm`.
  - Proposition:
    `EuclideanGeometry.dist_clampToSquare_le`, `EuclideanGeometry.volume_centeredSquare`,
    `EuclideanGeometry.volume_unitCoordSquare`, `EuclideanGeometry.dist_squareCorner_adjacent`,
    `EuclideanGeometry.dist_squareCorner_opposite`,
    `EuclideanGeometry.squareSymmetry_centeredSquare`,
    `EuclideanGeometry.volume_preserving_squareSymmetry`,
    `EuclideanGeometry.squareSymmetry_squareCorner`.
  - Theorem:
    `EuclideanGeometry.diskSquareArea`, `EuclideanGeometry.diskSquareArea_squareSymmetry`,
    `EuclideanGeometry.diskSquareArea_le_pi_mul_sq`, `EuclideanGeometry.measurable_diskSquareArea`,
    `EuclideanGeometry.diskSquareArea_eq_pi_mul_sq`,
    `EuclideanGeometry.diskSquareArea_le_quarter_pi_add_sq`,
    `EuclideanGeometry.quarter_pi_add_trapezoid_le_diskSquareArea`,
    `EuclideanGeometry.diskSquareArea_le_half_pi_add_two_mul`,
    `EuclideanGeometry.half_pi_add_two_trapezoid_le_diskSquareArea`.

## References

* Sariel Har-Peled, *On the Expected Complexity of Random Convex Hulls*, arXiv:1111.5340 (2011)
  (source licensed under CC BY 3.0).
-/

public section

namespace EuclideanGeometry

open MeasureTheory Metric Real Set

/-! ### Planar points, centered and unit squares, clamping, and Lebesgue measure -/

section PlanarSquares

/-- Construct a point $(x, y) \in \mathbb{R}^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
def planarPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `EuclideanGeometry.planarPoint`. -/
lemma planarPoint_def (x y : ℝ) : planarPoint x y = WithLp.toLp 2 ![x, y] := by
  rfl

/-- First coordinate of `EuclideanGeometry.planarPoint`. -/
@[simp, grind =]
lemma planarPoint_apply_zero (x y : ℝ) : planarPoint x y 0 = x := by
  rfl

/-- Second coordinate of `EuclideanGeometry.planarPoint`. -/
@[simp, grind =]
lemma planarPoint_apply_one (x y : ℝ) : planarPoint x y 1 = y := by
  rfl

/-- Reconstruct a point of `EuclideanSpace ℝ (Fin 2)` from its two coordinates. -/
@[simp, grind =]
lemma planarPoint_eta (p : EuclideanSpace ℝ (Fin 2)) : planarPoint (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

/-- Injectivity of `EuclideanGeometry.planarPoint` in its two real coordinates. -/
@[simp, grind =]
lemma planarPoint_inj {x₁ y₁ x₂ y₂ : ℝ} :
    planarPoint x₁ y₁ = planarPoint x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h,
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Squared Euclidean distance between two points in `EuclideanSpace ℝ (Fin 2)`. -/
lemma dist_sq_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Euclidean distance between two planar points in coordinates. -/
lemma dist_planarPoint (x₁ y₁ x₂ y₂ : ℝ) :
    dist (planarPoint x₁ y₁) (planarPoint x₂ y₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Continuity of the coordinate constructor `(x, y) ↦ planarPoint x y`. -/
lemma continuous_planarPoint : Continuous (fun q : ℝ × ℝ ↦ planarPoint q.1 q.2) := by
  have h : (fun r : ℝ × ℝ ↦ planarPoint r.1 r.2) =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ∘ fun r : ℝ × ℝ ↦ ![r.1, r.2] := rfl
  rw [h]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

/-- Measurability of the coordinate constructor `(x, y) ↦ planarPoint x y`. -/
lemma measurable_planarPoint : Measurable (fun q : ℝ × ℝ ↦ planarPoint q.1 q.2) :=
  continuous_planarPoint.measurable

/-- Measure-preserving measurable equivalence between `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`. -/
def planarMeasurableEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

/-- Definitional unfolding of `EuclideanGeometry.planarMeasurableEquiv`. -/
lemma planarMeasurableEquiv_def :
    planarMeasurableEquiv =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow := by
  rfl

/-- Evaluation of `EuclideanGeometry.planarMeasurableEquiv`. -/
@[simp, grind =]
lemma planarMeasurableEquiv_apply (p : EuclideanSpace ℝ (Fin 2)) :
    planarMeasurableEquiv p = (p 0, p 1) := by
  rfl

/-- Inverse evaluation of `EuclideanGeometry.planarMeasurableEquiv`. -/
@[simp, grind =]
lemma planarMeasurableEquiv_symm_apply (q : ℝ × ℝ) :
    planarMeasurableEquiv.symm q = planarPoint q.1 q.2 := by
  ext i
  fin_cases i <;> rfl

/-- `EuclideanGeometry.planarMeasurableEquiv` preserves planar Lebesgue measure. -/
theorem volume_preserving_planarMeasurableEquiv :
    MeasurePreserving planarMeasurableEquiv volume (volume.prod volume) :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

/-- Exact planar Lebesgue measure of an axis-aligned closed rectangle $[a, b] \times [c, d]$. -/
lemma volume_box (a b c d : ℝ) :
    volume {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a b ∧ p 1 ∈ Icc c d} =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  have hpre : {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a b ∧ p 1 ∈ Icc c d} =
      planarMeasurableEquiv ⁻¹' (Icc a b ×ˢ Icc c d) := rfl
  rw [hpre, volume_preserving_planarMeasurableEquiv.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]

/-- Vertical lines have zero planar Lebesgue measure. -/
lemma volume_vertical_line (a : ℝ) :
    volume {p : EuclideanSpace ℝ (Fin 2) | p 0 = a} = 0 := by
  have hpre : {p : EuclideanSpace ℝ (Fin 2) | p 0 = a} =
      planarMeasurableEquiv ⁻¹' (({a} : Set ℝ) ×ˢ (univ : Set ℝ)) := by
    ext p
    simp
  rw [hpre, volume_preserving_planarMeasurableEquiv.measure_preimage
      ((measurableSet_singleton a).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- Horizontal lines have zero planar Lebesgue measure. -/
lemma volume_horizontal_line (b : ℝ) :
    volume {p : EuclideanSpace ℝ (Fin 2) | p 1 = b} = 0 := by
  have hpre : {p : EuclideanSpace ℝ (Fin 2) | p 1 = b} =
      planarMeasurableEquiv ⁻¹' ((univ : Set ℝ) ×ˢ ({b} : Set ℝ)) := by
    ext p
    simp
  rw [hpre, volume_preserving_planarMeasurableEquiv.measure_preimage
      (MeasurableSet.univ.prod (measurableSet_singleton b)).nullMeasurableSet,
    Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- The axis-aligned closed square $[-L/2, L/2]^2 \subseteq \mathbb{R}^2$ of side length $L$. -/
def centeredSquare (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Icc (-L / 2) (L / 2) ∧ p 1 ∈ Icc (-L / 2) (L / 2)}

/-- Definitional unfolding of `EuclideanGeometry.centeredSquare`. -/
lemma centeredSquare_def (L : ℝ) :
    centeredSquare L = {p | p 0 ∈ Icc (-L / 2) (L / 2) ∧ p 1 ∈ Icc (-L / 2) (L / 2)} := by
  rfl

/-- Membership characterization for `EuclideanGeometry.centeredSquare`. -/
@[simp, grind =]
lemma mem_centeredSquare_iff {L : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ centeredSquare L ↔ p 0 ∈ Icc (-L / 2) (L / 2) ∧ p 1 ∈ Icc (-L / 2) (L / 2) :=
  Iff.rfl

/-- Absolute-value membership characterization for `EuclideanGeometry.centeredSquare`. -/
lemma mem_centeredSquare_iff_abs {L : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ centeredSquare L ↔ |p 0| ≤ L / 2 ∧ |p 1| ≤ L / 2 := by
  simp only [mem_centeredSquare_iff, mem_Icc, abs_le, neg_div]

/-- `EuclideanGeometry.centeredSquare` is closed. -/
lemma isClosed_centeredSquare (L : ℝ) : IsClosed (centeredSquare L) :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

/-- `EuclideanGeometry.centeredSquare` is Borel measurable. -/
lemma measurableSet_centeredSquare (L : ℝ) : MeasurableSet (centeredSquare L) :=
  (isClosed_centeredSquare L).measurableSet

/-- Exact planar Lebesgue measure of `EuclideanGeometry.centeredSquare` for $L \ge 0$. -/
theorem volume_centeredSquare {L : ℝ} (hL : 0 ≤ L) :
    volume (centeredSquare L) = ENNReal.ofReal (L ^ 2) := by
  rw [centeredSquare_def, volume_box, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

/-- Real-valued planar Lebesgue measure of `EuclideanGeometry.centeredSquare` for $L \ge 0$. -/
theorem volume_real_centeredSquare {L : ℝ} (hL : 0 ≤ L) :
    volume.real (centeredSquare L) = L ^ 2 := by
  rw [measureReal_def, volume_centeredSquare hL, ENNReal.toReal_ofReal (sq_nonneg L)]

/-- The unit coordinate square $[0, 1]^2 \subseteq \mathbb{R}^2$. -/
def unitCoordSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Icc 0 1 ∧ p 1 ∈ Icc 0 1}

/-- Definitional unfolding of `EuclideanGeometry.unitCoordSquare`. -/
lemma unitCoordSquare_def :
    unitCoordSquare = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc 0 1 ∧ p 1 ∈ Icc 0 1} := by
  rfl

/-- Membership characterization for `EuclideanGeometry.unitCoordSquare`. -/
@[simp, grind =]
lemma mem_unitCoordSquare_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ unitCoordSquare ↔ p 0 ∈ Icc 0 1 ∧ p 1 ∈ Icc 0 1 :=
  Iff.rfl

/-- `EuclideanGeometry.unitCoordSquare` is closed. -/
lemma isClosed_unitCoordSquare : IsClosed unitCoordSquare :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

/-- `EuclideanGeometry.unitCoordSquare` is Borel measurable. -/
lemma measurableSet_unitCoordSquare : MeasurableSet unitCoordSquare :=
  isClosed_unitCoordSquare.measurableSet

/-- Exact planar Lebesgue measure of `EuclideanGeometry.unitCoordSquare`. -/
theorem volume_unitCoordSquare : volume unitCoordSquare = 1 := by
  rw [unitCoordSquare_def, volume_box]
  simp

/-- Real-valued planar Lebesgue measure of `EuclideanGeometry.unitCoordSquare`. -/
theorem volume_real_unitCoordSquare : volume.real unitCoordSquare = 1 := by
  rw [measureReal_def, volume_unitCoordSquare, ENNReal.toReal_one]

/-- Coordinatewise nearest-point projection onto `EuclideanGeometry.centeredSquare` $L$. -/
noncomputable def clampToSquare (L : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  planarPoint (max (-L / 2) (min (L / 2) (p 0))) (max (-L / 2) (min (L / 2) (p 1)))

/-- Definitional unfolding of `EuclideanGeometry.clampToSquare`. -/
lemma clampToSquare_def (L : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    clampToSquare L p =
      planarPoint (max (-L / 2) (min (L / 2) (p 0))) (max (-L / 2) (min (L / 2) (p 1))) := by
  rfl

/-- First coordinate of `EuclideanGeometry.clampToSquare`. -/
@[simp, grind =]
lemma clampToSquare_apply_zero (L : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    clampToSquare L p 0 = max (-L / 2) (min (L / 2) (p 0)) := by
  rfl

/-- Second coordinate of `EuclideanGeometry.clampToSquare`. -/
@[simp, grind =]
lemma clampToSquare_apply_one (L : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    clampToSquare L p 1 = max (-L / 2) (min (L / 2) (p 1)) := by
  rfl

/-- For $L \ge 0$, `EuclideanGeometry.clampToSquare` maps every planar point into
`EuclideanGeometry.centeredSquare` $L$. -/
lemma clampToSquare_mem_centeredSquare {L : ℝ} (hL : 0 ≤ L) (p : EuclideanSpace ℝ (Fin 2)) :
    clampToSquare L p ∈ centeredSquare L := by
  simp only [mem_centeredSquare_iff, mem_Icc, clampToSquare_apply_zero, clampToSquare_apply_one]
  exact ⟨⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩

/-- `EuclideanGeometry.clampToSquare` fixes every point already in `centeredSquare` $L$. -/
lemma clampToSquare_eq_self {L : ℝ} {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ centeredSquare L) :
    clampToSquare L p = p := by
  rw [mem_centeredSquare_iff] at hp
  ext i
  fin_cases i
  · simp [min_eq_right hp.1.2, max_eq_right hp.1.1]
  · simp [min_eq_right hp.2.2, max_eq_right hp.2.1]

private lemma abs_clamp_sub_le {a b t x : ℝ} (hx : x ∈ Icc a b) :
    |max a (min b t) - x| ≤ |t - x| := by
  rw [abs_le]
  rcases hx with ⟨hax, hxb⟩
  constructor
  · by_cases h1 : t ≤ a
    · rw [min_eq_right (h1.trans (hax.trans hxb)), max_eq_left h1, abs_of_nonpos (by linarith)]
      linarith
    · push Not at h1
      by_cases h2 : b ≤ t
      · rw [min_eq_left h2, max_eq_right (hax.trans hxb)]
        linarith [abs_nonneg (t - x)]
      · push Not at h2
        rw [min_eq_right h2.le, max_eq_right h1.le]
        exact neg_abs_le (t - x)
  · by_cases h2 : b ≤ t
    · rw [min_eq_left h2, max_eq_right (hax.trans hxb), abs_of_nonneg (by linarith)]
      linarith
    · push Not at h2
      by_cases h1 : t ≤ a
      · rw [min_eq_right h2.le, max_eq_left h1]
        linarith [abs_nonneg (t - x)]
      · push Not at h1
        rw [min_eq_right h2.le, max_eq_right h1.le]
        exact le_abs_self (t - x)

/-- Non-expansiveness of `EuclideanGeometry.clampToSquare` toward any point of
`EuclideanGeometry.centeredSquare` $L$. -/
theorem dist_clampToSquare_le {L : ℝ} (p : EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ centeredSquare L) :
    dist (clampToSquare L p) x ≤ dist p x := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq]
  rw [mem_centeredSquare_iff] at hx
  have h0 : (clampToSquare L p 0 - x 0) ^ 2 ≤ (p 0 - x 0) ^ 2 := by
    rw [← sq_abs (clampToSquare L p 0 - x 0), ← sq_abs (p 0 - x 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_sub_le hx.1) 2
  have h1 : (clampToSquare L p 1 - x 1) ^ 2 ≤ (p 1 - x 1) ^ 2 := by
    rw [← sq_abs (clampToSquare L p 1 - x 1), ← sq_abs (p 1 - x 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_sub_le hx.2) 2
  linarith

end PlanarSquares

/-! ### Square corners and $D_4$ dihedral symmetries -/

section SquareDihedral

/-- The four corners of `EuclideanGeometry.centeredSquare` $L$ indexed clockwise from the
bottom-left corner: `0` $= (-L/2, -L/2)$, `1` $= (-L/2, L/2)$, `2` $= (L/2, L/2)$,
`3` $= (L/2, -L/2)$. -/
noncomputable def squareCorner (L : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarPoint (-L / 2) (-L / 2)
  | 1 => planarPoint (-L / 2) (L / 2)
  | 2 => planarPoint (L / 2) (L / 2)
  | 3 => planarPoint (L / 2) (-L / 2)

/-- Definitional unfolding of `EuclideanGeometry.squareCorner`. -/
lemma squareCorner_def (L : ℝ) (i : Fin 4) :
    squareCorner L i =
      match i with
      | 0 => planarPoint (-L / 2) (-L / 2)
      | 1 => planarPoint (-L / 2) (L / 2)
      | 2 => planarPoint (L / 2) (L / 2)
      | 3 => planarPoint (L / 2) (-L / 2) := by
  rfl

/-- Bottom-left corner `squareCorner L 0`. -/
@[simp, grind =]
lemma squareCorner_zero (L : ℝ) : squareCorner L 0 = planarPoint (-L / 2) (-L / 2) := by rfl

/-- Top-left corner `squareCorner L 1`. -/
@[simp, grind =]
lemma squareCorner_one (L : ℝ) : squareCorner L 1 = planarPoint (-L / 2) (L / 2) := by rfl

/-- Top-right corner `squareCorner L 2`. -/
@[simp, grind =]
lemma squareCorner_two (L : ℝ) : squareCorner L 2 = planarPoint (L / 2) (L / 2) := by rfl

/-- Bottom-right corner `squareCorner L 3`. -/
@[simp, grind =]
lemma squareCorner_three (L : ℝ) : squareCorner L 3 = planarPoint (L / 2) (-L / 2) := by rfl

/-- Every corner of `EuclideanGeometry.centeredSquare` $L$ ($L \ge 0$) lies in the square. -/
lemma squareCorner_mem_centeredSquare {L : ℝ} (hL : 0 ≤ L) (i : Fin 4) :
    squareCorner L i ∈ centeredSquare L := by
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, squareCorner_zero, squareCorner_one,
      squareCorner_two, squareCorner_three, mem_centeredSquare_iff, mem_Icc,
      planarPoint_apply_zero, planarPoint_apply_one] <;>
    constructor <;> constructor <;> linarith

/-- Adjacent corners (`i` and `i + 1`) of `centeredSquare L` ($L \ge 0$) are at distance $L$. -/
theorem dist_squareCorner_adjacent {L : ℝ} (hL : 0 ≤ L) (i : Fin 4) :
    dist (squareCorner L i) (squareCorner L (i + 1)) = L := by
  have hsq : dist (squareCorner L i) (squareCorner L (i + 1)) ^ 2 = L ^ 2 := by
    fin_cases i <;> rw [dist_sq_eq] <;>
      simp [squareCorner_zero, squareCorner_one, squareCorner_two, squareCorner_three] <;> ring
  nlinarith [dist_nonneg (x := squareCorner L i) (y := squareCorner L (i + 1))]

/-- Opposite corners (`i` and `i + 2`) of `centeredSquare L` ($L \ge 0$) are at distance
$\sqrt{2} L$. -/
theorem dist_squareCorner_opposite {L : ℝ} (hL : 0 ≤ L) (i : Fin 4) :
    dist (squareCorner L i) (squareCorner L (i + 2)) = Real.sqrt 2 * L := by
  have hsq : dist (squareCorner L i) (squareCorner L (i + 2)) ^ 2 = (Real.sqrt 2 * L) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    fin_cases i <;> rw [dist_sq_eq] <;>
      simp [squareCorner_zero, squareCorner_one, squareCorner_two, squareCorner_three] <;> ring
  have hnn : 0 ≤ Real.sqrt 2 * L := mul_nonneg (Real.sqrt_nonneg 2) hL
  nlinarith [dist_nonneg (x := squareCorner L i) (y := squareCorner L (i + 2))]

private def squareSymmetryFun : Fin 8 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0, p => planarPoint (p 0) (p 1)
  | 1, p => planarPoint (p 1) (-p 0)
  | 2, p => planarPoint (-p 0) (-p 1)
  | 3, p => planarPoint (-p 1) (p 0)
  | 4, p => planarPoint (p 0) (-p 1)
  | 5, p => planarPoint (p 1) (p 0)
  | 6, p => planarPoint (-p 0) (p 1)
  | 7, p => planarPoint (-p 1) (-p 0)

/-- Inverse index for the $D_4$ dihedral symmetry indexing on `Fin 8`. -/
def squareSymmetryInvIdx : Fin 8 → Fin 8
  | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1
  | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7

/-- Definitional unfolding of `EuclideanGeometry.squareSymmetryInvIdx`. -/
lemma squareSymmetryInvIdx_def (k : Fin 8) :
    squareSymmetryInvIdx k =
      match k with
      | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1
      | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 := by
  rfl

/-- `EuclideanGeometry.squareSymmetryInvIdx` is an involution on `Fin 8`. -/
@[simp, grind =]
lemma squareSymmetryInvIdx_involutive (k : Fin 8) :
    squareSymmetryInvIdx (squareSymmetryInvIdx k) = k := by
  fin_cases k <;> rfl

/-- Composition index $j \cdot k$ for the $D_4$ dihedral symmetry indexing on `Fin 8`. -/
def squareSymmetryCompIdx : Fin 8 → Fin 8 → Fin 8
  | 0, k => k
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 0
  | 1, 4 => 7 | 1, 5 => 4 | 1, 6 => 5 | 1, 7 => 6
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 2, 4 => 6 | 2, 5 => 7 | 2, 6 => 4 | 2, 7 => 5
  | 3, 0 => 3 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 2
  | 3, 4 => 5 | 3, 5 => 6 | 3, 6 => 7 | 3, 7 => 4
  | 4, 0 => 4 | 4, 1 => 5 | 4, 2 => 6 | 4, 3 => 7
  | 4, 4 => 0 | 4, 5 => 1 | 4, 6 => 2 | 4, 7 => 3
  | 5, 0 => 5 | 5, 1 => 6 | 5, 2 => 7 | 5, 3 => 4
  | 5, 4 => 3 | 5, 5 => 0 | 5, 6 => 1 | 5, 7 => 2
  | 6, 0 => 6 | 6, 1 => 7 | 6, 2 => 4 | 6, 3 => 5
  | 6, 4 => 2 | 6, 5 => 3 | 6, 6 => 0 | 6, 7 => 1
  | 7, 0 => 7 | 7, 1 => 4 | 7, 2 => 5 | 7, 3 => 6
  | 7, 4 => 1 | 7, 5 => 2 | 7, 6 => 3 | 7, 7 => 0

/-- Left identity of `EuclideanGeometry.squareSymmetryCompIdx`. -/
@[simp, grind =]
lemma squareSymmetryCompIdx_zero_left (k : Fin 8) : squareSymmetryCompIdx 0 k = k := by rfl

/-- Right identity of `EuclideanGeometry.squareSymmetryCompIdx`. -/
@[simp, grind =]
lemma squareSymmetryCompIdx_zero_right (k : Fin 8) : squareSymmetryCompIdx k 0 = k := by
  fin_cases k <;> rfl

/-- Left inverse law for `EuclideanGeometry.squareSymmetryCompIdx`. -/
@[simp, grind =]
lemma squareSymmetryCompIdx_inv_left (k : Fin 8) :
    squareSymmetryCompIdx (squareSymmetryInvIdx k) k = 0 := by
  fin_cases k <;> rfl

/-- Right inverse law for `EuclideanGeometry.squareSymmetryCompIdx`. -/
@[simp, grind =]
lemma squareSymmetryCompIdx_inv_right (k : Fin 8) :
    squareSymmetryCompIdx k (squareSymmetryInvIdx k) = 0 := by
  fin_cases k <;> rfl

private lemma squareSymmetryFun_left_inv (k : Fin 8) (p : EuclideanSpace ℝ (Fin 2)) :
    squareSymmetryFun (squareSymmetryInvIdx k) (squareSymmetryFun k p) = p := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [squareSymmetryFun, squareSymmetryInvIdx]

private lemma squareSymmetryFun_right_inv (k : Fin 8) (p : EuclideanSpace ℝ (Fin 2)) :
    squareSymmetryFun k (squareSymmetryFun (squareSymmetryInvIdx k) p) = p := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [squareSymmetryFun, squareSymmetryInvIdx]

private lemma squareSymmetryFun_map_add (k : Fin 8) (p q : EuclideanSpace ℝ (Fin 2)) :
    squareSymmetryFun k (p + q) = squareSymmetryFun k p + squareSymmetryFun k q := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [squareSymmetryFun] <;> ring

private lemma squareSymmetryFun_map_smul (k : Fin 8) (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    squareSymmetryFun k (c • p) = c • squareSymmetryFun k p := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [squareSymmetryFun]

private lemma squareSymmetryFun_norm_map (k : Fin 8) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖squareSymmetryFun k p‖ = ‖p‖ := by
  have hsq : ‖squareSymmetryFun k p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases k <;> simp [squareSymmetryFun] <;> ring
  nlinarith [norm_nonneg (squareSymmetryFun k p), norm_nonneg p]

/-- The $k$-th $D_4$ dihedral symmetry of the centered square as a linear isometry equivalence of
`EuclideanSpace ℝ (Fin 2)`. -/
def squareSymmetryLinearIsometryEquiv (k : Fin 8) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := squareSymmetryFun k
  invFun := squareSymmetryFun (squareSymmetryInvIdx k)
  left_inv := squareSymmetryFun_left_inv k
  right_inv := squareSymmetryFun_right_inv k
  map_add' := squareSymmetryFun_map_add k
  map_smul' := squareSymmetryFun_map_smul k
  norm_map' := squareSymmetryFun_norm_map k

/-- The $k$-th $D_4$ dihedral symmetry of the centered square as an `IsometryEquiv` of
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def squareSymmetry (k : Fin 8) :
    EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) :=
  (squareSymmetryLinearIsometryEquiv k).toIsometryEquiv

/-- Definitional unfolding of `EuclideanGeometry.squareSymmetry`. -/
lemma squareSymmetry_def (k : Fin 8) :
    squareSymmetry k = (squareSymmetryLinearIsometryEquiv k).toIsometryEquiv := by
  rfl

/-- Applying `squareSymmetryLinearIsometryEquiv k` agrees with `squareSymmetry k`. -/
@[simp, grind =]
lemma squareSymmetryLinearIsometryEquiv_apply (k : Fin 8) (p : EuclideanSpace ℝ (Fin 2)) :
    squareSymmetryLinearIsometryEquiv k p = squareSymmetry k p := by
  rfl

/-- Symmetry index `0` is the identity on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
lemma squareSymmetry_zero_apply (p : EuclideanSpace ℝ (Fin 2)) : squareSymmetry 0 p = p :=
  planarPoint_eta p

/-- Explicit coordinate formula for `squareSymmetry 1` (clockwise $90^\circ$ rotation). -/
@[simp, grind =]
lemma squareSymmetry_one_apply (p : EuclideanSpace ℝ (Fin 2)) :
    squareSymmetry 1 p = planarPoint (p 1) (-p 0) := by rfl

/-- Explicit coordinate formula for `squareSymmetry 2` ($180^\circ$ rotation). -/
@[simp, grind =]
lemma squareSymmetry_two_apply (p : EuclideanSpace ℝ (Fin 2)) :
    squareSymmetry 2 p = planarPoint (-p 0) (-p 1) := by rfl

/-- Explicit coordinate formula for `squareSymmetry 3` (counter-clockwise $90^\circ$ rotation). -/
@[simp, grind =]
lemma squareSymmetry_three_apply (p : EuclideanSpace ℝ (Fin 2)) :
    squareSymmetry 3 p = planarPoint (-p 1) (p 0) := by rfl

/-- Explicit coordinate formula for `squareSymmetry 4` (reflection across the $x$-axis). -/
@[simp, grind =]
lemma squareSymmetry_four_apply (p : EuclideanSpace ℝ (Fin 2)) :
    squareSymmetry 4 p = planarPoint (p 0) (-p 1) := by rfl

/-- Explicit coordinate formula for `squareSymmetry 5` (reflection across $y = x$). -/
@[simp, grind =]
lemma squareSymmetry_five_apply (p : EuclideanSpace ℝ (Fin 2)) :
    squareSymmetry 5 p = planarPoint (p 1) (p 0) := by rfl

/-- Explicit coordinate formula for `squareSymmetry 6` (reflection across the $y$-axis). -/
@[simp, grind =]
lemma squareSymmetry_six_apply (p : EuclideanSpace ℝ (Fin 2)) :
    squareSymmetry 6 p = planarPoint (-p 0) (p 1) := by rfl

/-- Explicit coordinate formula for `squareSymmetry 7` (reflection across $y = -x$). -/
@[simp, grind =]
lemma squareSymmetry_seven_apply (p : EuclideanSpace ℝ (Fin 2)) :
    squareSymmetry 7 p = planarPoint (-p 1) (-p 0) := by rfl

/-- Inverse of `EuclideanGeometry.squareSymmetry` $k$ is
`squareSymmetry (squareSymmetryInvIdx k)`. -/
@[simp, grind =]
lemma squareSymmetry_symm (k : Fin 8) :
    (squareSymmetry k).symm = squareSymmetry (squareSymmetryInvIdx k) := by
  ext p
  rfl

/-- Composition law for `EuclideanGeometry.squareSymmetry`. -/
@[simp, grind =]
lemma squareSymmetry_comp_apply (j k : Fin 8) (p : EuclideanSpace ℝ (Fin 2)) :
    squareSymmetry j (squareSymmetry k p) = squareSymmetry (squareSymmetryCompIdx j k) p := by
  fin_cases j <;> fin_cases k <;> ext i <;> fin_cases i <;>
    simp [squareSymmetry_def, squareSymmetryLinearIsometryEquiv, squareSymmetryFun,
      squareSymmetryCompIdx]

/-- Every $D_4$ symmetry preserves membership in `EuclideanGeometry.centeredSquare` $L$. -/
lemma squareSymmetry_mem_centeredSquare_iff (k : Fin 8) (L : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    squareSymmetry k p ∈ centeredSquare L ↔ p ∈ centeredSquare L := by
  rw [mem_centeredSquare_iff_abs, mem_centeredSquare_iff_abs]
  fin_cases k <;>
    simp [squareSymmetry_zero_apply, squareSymmetry_one_apply, squareSymmetry_two_apply,
      squareSymmetry_three_apply, squareSymmetry_four_apply, squareSymmetry_five_apply,
      squareSymmetry_six_apply, squareSymmetry_seven_apply, and_comm]

/-- Every $D_4$ symmetry maps `EuclideanGeometry.centeredSquare` $L$ onto itself. -/
theorem squareSymmetry_centeredSquare (k : Fin 8) (L : ℝ) :
    squareSymmetry k '' centeredSquare L = centeredSquare L := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (squareSymmetry_mem_centeredSquare_iff k L q).mpr hq
  · intro hp
    refine ⟨squareSymmetry (squareSymmetryInvIdx k) p,
      (squareSymmetry_mem_centeredSquare_iff _ L p).mpr hp, ?_⟩
    simp

/-- Every $D_4$ symmetry preserves planar Lebesgue measure on `EuclideanSpace ℝ (Fin 2)`. -/
theorem volume_preserving_squareSymmetry (k : Fin 8) :
    MeasurePreserving (squareSymmetry k) volume volume :=
  (squareSymmetryLinearIsometryEquiv k).measurePreserving

private def squareCornerPermFun : Fin 8 → Fin 4 → Fin 4
  | 0, i => i | 1, i => i + 1 | 2, i => i + 2 | 3, i => i + 3
  | 4, 0 => 1 | 4, 1 => 0 | 4, 2 => 3 | 4, 3 => 2
  | 5, 0 => 0 | 5, 1 => 3 | 5, 2 => 2 | 5, 3 => 1
  | 6, 0 => 3 | 6, 1 => 2 | 6, 2 => 1 | 6, 3 => 0
  | 7, 0 => 2 | 7, 1 => 1 | 7, 2 => 0 | 7, 3 => 3

/-- Exact permutation of the four clockwise square corners induced by the $k$-th $D_4$ symmetry. -/
def squareCornerPerm (k : Fin 8) : Equiv.Perm (Fin 4) where
  toFun := squareCornerPermFun k
  invFun := squareCornerPermFun (squareSymmetryInvIdx k)
  left_inv i := by fin_cases k <;> fin_cases i <;> rfl
  right_inv i := by fin_cases k <;> fin_cases i <;> rfl

/-- Explicit action of `EuclideanGeometry.squareCornerPerm` on corner index `i`. -/
lemma squareCornerPerm_def (k : Fin 8) (i : Fin 4) :
    squareCornerPerm k i =
      match k, i with
      | 0, i => i | 1, i => i + 1 | 2, i => i + 2 | 3, i => i + 3
      | 4, 0 => 1 | 4, 1 => 0 | 4, 2 => 3 | 4, 3 => 2
      | 5, 0 => 0 | 5, 1 => 3 | 5, 2 => 2 | 5, 3 => 1
      | 6, 0 => 3 | 6, 1 => 2 | 6, 2 => 1 | 6, 3 => 0
      | 7, 0 => 2 | 7, 1 => 1 | 7, 2 => 0 | 7, 3 => 3 := by
  fin_cases k <;> fin_cases i <;> rfl

/-- Symmetry `0` acts trivially on the four corners. -/
@[simp, grind =]
lemma squareCornerPerm_zero : squareCornerPerm 0 = 1 := by
  ext i
  fin_cases i <;> rfl

/-- Group composition law for `EuclideanGeometry.squareCornerPerm`. -/
@[simp, grind =]
lemma squareCornerPerm_comp (j k : Fin 8) :
    squareCornerPerm (squareSymmetryCompIdx j k) = squareCornerPerm j * squareCornerPerm k := by
  ext i
  fin_cases j <;> fin_cases k <;> fin_cases i <;> decide

/-- Inverse law for `EuclideanGeometry.squareCornerPerm`. -/
@[simp, grind =]
lemma squareCornerPerm_inv (k : Fin 8) :
    squareCornerPerm (squareSymmetryInvIdx k) = (squareCornerPerm k)⁻¹ := by
  ext i
  fin_cases k <;> fin_cases i <;> decide

/-- Every $D_4$ symmetry permutes the four corners of `centeredSquare L` according to
`EuclideanGeometry.squareCornerPerm`. -/
@[simp, grind =]
theorem squareSymmetry_squareCorner (k : Fin 8) (L : ℝ) (i : Fin 4) :
    squareSymmetry k (squareCorner L i) = squareCorner L (squareCornerPerm k i) := by
  fin_cases k <;> fin_cases i <;> ext c <;> fin_cases c <;>
    simp [squareSymmetry_zero_apply, squareSymmetry_one_apply, squareSymmetry_two_apply,
      squareSymmetry_three_apply, squareSymmetry_four_apply, squareSymmetry_five_apply,
      squareSymmetry_six_apply, squareSymmetry_seven_apply, squareCorner_zero, squareCorner_one,
      squareCorner_two, squareCorner_three, squareCornerPerm_def] <;> ring

/-- `EuclideanGeometry.squareCornerPerm` is injective on `Fin 8`. -/
theorem injective_squareCornerPerm : Function.Injective squareCornerPerm := by
  have hdec : ∀ j k : Fin 8,
      (∀ i : Fin 4, squareCornerPermFun j i = squareCornerPermFun k i) → j = k := by decide
  intro j k hjk
  exact hdec j k fun i ↦ congrArg (fun σ ↦ σ i) hjk

/-- Transitivity of `EuclideanGeometry.squareCornerPerm` on the four corners. -/
theorem exists_squareCornerPerm_eq (i j : Fin 4) :
    ∃ k : Fin 8, squareCornerPerm k i = j := by
  have hdec : ∀ a b : Fin 4, ∃ k : Fin 8, squareCornerPermFun k a = b := by decide
  exact hdec i j

end SquareDihedral

/-! ### Disk--square intersection area and corner/boundary bounds -/

section DiskSquareBounds

/-- Real-valued planar area of the intersection of the closed disk `closedBall x r` with
`EuclideanGeometry.centeredSquare` $L$. -/
noncomputable def diskSquareArea (L r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  volume.real (closedBall x r ∩ centeredSquare L)

/-- Definitional unfolding of `EuclideanGeometry.diskSquareArea`. -/
lemma diskSquareArea_def (L r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diskSquareArea L r x = volume.real (closedBall x r ∩ centeredSquare L) := by
  rfl

/-- `EuclideanGeometry.diskSquareArea` is always nonnegative. -/
lemma diskSquareArea_nonneg (L r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ diskSquareArea L r x :=
  measureReal_nonneg

private lemma volume_closedBall_ne_top (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    volume (closedBall x r) ≠ ⊤ := by
  rw [EuclideanSpace.volume_closedBall_fin_two]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

private lemma volume_eq_of_subset_diff_null {A B N : Set (EuclideanSpace ℝ (Fin 2))}
    (hAB : A ⊆ B) (hdiff : B \ A ⊆ N) (hN : volume N = 0) :
    volume A = volume B := by
  refine le_antisymm (measure_mono hAB) ?_
  calc volume B ≤ volume (A ∪ (B \ A)) := measure_mono fun p hp ↦
        (em (p ∈ A)).elim Or.inl fun hna ↦ Or.inr ⟨hp, hna⟩
    _ ≤ volume A + volume (B \ A) := measure_union_le _ _
    _ ≤ volume A + volume N := add_le_add_right (measure_mono hdiff) _
    _ = volume A := by rw [hN, add_zero]

/-- Real-valued area of a closed disk in `EuclideanSpace ℝ (Fin 2)` for $r \ge 0$. -/
lemma volume_real_closedBall_fin_two (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (sq_nonneg r),
    ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg r) Real.pi_pos.le), mul_comm]

/-- $D_4$ dihedral invariance of `EuclideanGeometry.diskSquareArea`. -/
@[simp, grind =]
theorem diskSquareArea_squareSymmetry (k : Fin 8) (L r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diskSquareArea L r (squareSymmetry k x) = diskSquareArea L r x := by
  rw [diskSquareArea_def, diskSquareArea_def, measureReal_def, measureReal_def]
  have hpre : squareSymmetry k ⁻¹' (closedBall (squareSymmetry k x) r ∩ centeredSquare L) =
      closedBall x r ∩ centeredSquare L := by
    ext p
    simp only [mem_preimage, mem_inter_iff, mem_closedBall, IsometryEquiv.dist_eq,
      squareSymmetry_mem_centeredSquare_iff]
  rw [← hpre, (volume_preserving_squareSymmetry k).measure_preimage
    (isClosed_closedBall.inter (isClosed_centeredSquare L)).measurableSet.nullMeasurableSet]

/-- Upper bound `diskSquareArea L r x ≤ π * r^2` for $r \ge 0$. -/
theorem diskSquareArea_le_pi_mul_sq (L : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    diskSquareArea L r x ≤ Real.pi * r ^ 2 := by
  rw [diskSquareArea_def, ← volume_real_closedBall_fin_two x hr]
  exact measureReal_mono inter_subset_left (volume_closedBall_ne_top x r)

/-- Measurability of `EuclideanGeometry.diskSquareArea L r`. -/
theorem measurable_diskSquareArea (L r : ℝ) : Measurable (diskSquareArea L r) := by
  let S : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    {q | dist q.2 q.1 ≤ r ∧ q.2 ∈ centeredSquare L}
  have hS : MeasurableSet S :=
    ((isClosed_le (continuous_snd.dist continuous_fst) continuous_const).inter
      ((isClosed_centeredSquare L).preimage continuous_snd)).measurableSet
  have heq : diskSquareArea L r = fun x ↦
      (∫⁻ y, S.indicator (1 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ENNReal)
        (x, y) ∂volume).toReal := by
    ext x
    rw [diskSquareArea_def, measureReal_def]
    congr 1
    have hind : (fun y ↦ S.indicator
          (1 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ENNReal) (x, y)) =
        (closedBall x r ∩ centeredSquare L).indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ENNReal) := by
      ext y
      by_cases hy : dist y x ≤ r ∧ y ∈ centeredSquare L
      · have h1 : (x, y) ∈ S := hy
        have h2 : y ∈ closedBall x r ∩ centeredSquare L := ⟨mem_closedBall.mpr hy.1, hy.2⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        rfl
      · have h1 : (x, y) ∉ S := hy
        have h2 : y ∉ closedBall x r ∩ centeredSquare L := fun h ↦ hy ⟨mem_closedBall.mp h.1, h.2⟩
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [hind, lintegral_indicator_one
      (isClosed_closedBall.inter (isClosed_centeredSquare L)).measurableSet]
  rw [heq]
  exact (Measurable.lintegral_prod_right' (measurable_const.indicator hS)).ennreal_toReal

/-- Exact interior value: if $x$ lies at distance at least $r \ge 0$ from all four sides of
`centeredSquare L`, then `diskSquareArea L r x = π * r^2`. -/
theorem diskSquareArea_eq_pi_mul_sq {L r : ℝ} (hr : 0 ≤ r) {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : |x 0| + r ≤ L / 2) (hx1 : |x 1| + r ≤ L / 2) :
    diskSquareArea L r x = Real.pi * r ^ 2 := by
  have hsub : closedBall x r ⊆ centeredSquare L := by
    intro p hp
    rw [mem_closedBall] at hp
    have hd0 : |p 0 - x 0| ≤ r := by
      have hsq : (p 0 - x 0) ^ 2 ≤ r ^ 2 := by
        have := dist_sq_eq p x
        nlinarith [sq_nonneg (p 1 - x 1), (sq_le_sq₀ dist_nonneg hr).mpr hp]
      nlinarith [sq_abs (p 0 - x 0), abs_nonneg (p 0 - x 0)]
    have hd1 : |p 1 - x 1| ≤ r := by
      have hsq : (p 1 - x 1) ^ 2 ≤ r ^ 2 := by
        have := dist_sq_eq p x
        nlinarith [sq_nonneg (p 0 - x 0), (sq_le_sq₀ dist_nonneg hr).mpr hp]
      nlinarith [sq_abs (p 1 - x 1), abs_nonneg (p 1 - x 1)]
    rw [mem_centeredSquare_iff_abs]
    constructor
    · calc |p 0| = |(p 0 - x 0) + x 0| := by ring_nf
        _ ≤ |p 0 - x 0| + |x 0| := abs_add_le _ _
        _ ≤ L / 2 := by linarith
    · calc |p 1| = |(p 1 - x 1) + x 1| := by ring_nf
        _ ≤ |p 1 - x 1| + |x 1| := abs_add_le _ _
        _ ≤ L / 2 := by linarith
  rw [diskSquareArea_def, inter_eq_left.mpr hsub, volume_real_closedBall_fin_two x hr]

private lemma squareSymmetry_map_zero (k : Fin 8) : squareSymmetry k 0 = 0 :=
  (squareSymmetryLinearIsometryEquiv k).map_zero

/-- Exact area of the right half of `closedBall c r` for $r \ge 0$. -/
lemma volume_real_closedBall_inter_halfPlane_right (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall c r ∩ {p | c 0 ≤ p 0}) = Real.pi * r ^ 2 / 2 := by
  have htr : volume (closedBall c r ∩ {p | c 0 ≤ p 0}) =
      volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ∩ {p | 0 ≤ p 0}) := by
    have hpre : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + c) ⁻¹'
        (closedBall c r ∩ {p | c 0 ≤ p 0}) =
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ∩ {p | 0 ≤ p 0} := by
      ext p
      simp [mem_closedBall]
    have hm : MeasurableSet (closedBall c r ∩ {p | c 0 ≤ p 0}) :=
      (isClosed_closedBall.inter
        (isClosed_le continuous_const
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))).measurableSet
    rw [← hpre, (measurePreserving_add_right volume c).measure_preimage hm.nullMeasurableSet]
  rw [measureReal_def, htr, ← measureReal_def]
  set A : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 r ∩ {p | 0 ≤ p 0}
  set B : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 r ∩ {p | p 0 < 0}
  have hB_meas : MeasurableSet B :=
    isClosed_closedBall.measurableSet.inter
      (measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable measurable_const)
  have hAB : A ∪ B = closedBall 0 r := by
    ext p
    simp only [A, B, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hp ↦ (le_or_gt 0 (p 0)).imp (⟨hp, ·⟩) (⟨hp, ·⟩)⟩
  have hdisj : Disjoint A B :=
    Set.disjoint_left.mpr fun p h1 h2 ↦
      not_lt_of_ge (mem_ofPred_eq.mp h1.2) (mem_ofPred_eq.mp h2.2)
  have hA_eq_B : volume A = volume B := by
    have hpre : squareSymmetry 6 ⁻¹' B = closedBall 0 r ∩ {p | 0 < p 0} := by
      ext p
      simp [B, mem_closedBall, dist_eq_norm, squareSymmetry_six_apply, squareSymmetry_map_zero]
    rw [← (volume_preserving_squareSymmetry 6).measure_preimage hB_meas.nullMeasurableSet, hpre]
    exact (volume_eq_of_subset_diff_null
      (A := closedBall 0 r ∩ {p | 0 < p 0}) (B := A)
      (fun p hp ↦ ⟨hp.1, (mem_ofPred_eq.mp hp.2).le⟩)
      (fun p hp ↦ le_antisymm (not_lt.mp fun hlt ↦ hp.2 ⟨hp.1.1, hlt⟩) hp.1.2)
      (volume_vertical_line 0)).symm
  have hA_fin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_closedBall_ne_top 0 r) (measure_mono inter_subset_left)
  have hB_fin : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_closedBall_ne_top 0 r) (measure_mono inter_subset_left)
  have hsum : volume.real A + volume.real B = Real.pi * r ^ 2 := by
    rw [← measureReal_union hdisj hB_meas hA_fin hB_fin, hAB, volume_real_closedBall_fin_two 0 hr]
  have heq : volume.real A = volume.real B := by rw [measureReal_def, measureReal_def, hA_eq_B]
  linarith

/-- Exact area of the northeast quarter of `closedBall c r` for $r \ge 0$. -/
lemma volume_real_closedBall_inter_quadrant_ne (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall c r ∩ {p | c 0 ≤ p 0 ∧ c 1 ≤ p 1}) = Real.pi * r ^ 2 / 4 := by
  have htr : volume (closedBall c r ∩ {p | c 0 ≤ p 0 ∧ c 1 ≤ p 1}) =
      volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ∩ {p | 0 ≤ p 0 ∧ 0 ≤ p 1}) := by
    have hpre : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + c) ⁻¹'
        (closedBall c r ∩ {p | c 0 ≤ p 0 ∧ c 1 ≤ p 1}) =
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ∩ {p | 0 ≤ p 0 ∧ 0 ≤ p 1} := by
      ext p
      simp [mem_closedBall]
    have hm : MeasurableSet (closedBall c r ∩ {p | c 0 ≤ p 0 ∧ c 1 ≤ p 1}) :=
      (isClosed_closedBall.inter
        ((isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
          (isClosed_le continuous_const
            (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)))).measurableSet
    rw [← hpre, (measurePreserving_add_right volume c).measure_preimage hm.nullMeasurableSet]
  rw [measureReal_def, htr, ← measureReal_def]
  set Q₁ : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 r ∩ {p | 0 ≤ p 0 ∧ 0 ≤ p 1}
  set Q₂ : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 r ∩ {p | 0 ≤ p 0 ∧ p 1 < 0}
  have hQ₂_meas : MeasurableSet Q₂ :=
    isClosed_closedBall.measurableSet.inter
      ((measurableSet_le measurable_const
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
        (measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
          measurable_const))
  have hQ12 : Q₁ ∪ Q₂ = closedBall 0 r ∩ {p | 0 ≤ p 0} := by
    ext p
    simp only [Q₁, Q₂, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact (le_or_gt 0 (p 1)).imp (fun h ↦ ⟨h1, h2, h⟩) (fun h ↦ ⟨h1, h2, h⟩)
  have hdisj : Disjoint Q₁ Q₂ :=
    Set.disjoint_left.mpr fun p h1 h2 ↦
      not_lt_of_ge (mem_ofPred_eq.mp h1.2).2 (mem_ofPred_eq.mp h2.2).2
  have hQ_eq : volume Q₁ = volume Q₂ := by
    have hpre : squareSymmetry 4 ⁻¹' Q₂ = closedBall 0 r ∩ {p | 0 ≤ p 0 ∧ 0 < p 1} := by
      ext p
      simp [Q₂, mem_closedBall, dist_eq_norm, squareSymmetry_four_apply, squareSymmetry_map_zero]
    rw [← (volume_preserving_squareSymmetry 4).measure_preimage hQ₂_meas.nullMeasurableSet, hpre]
    exact (volume_eq_of_subset_diff_null
      (A := closedBall 0 r ∩ {p | 0 ≤ p 0 ∧ 0 < p 1}) (B := Q₁)
      (fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.le⟩)
      (fun p hp ↦ le_antisymm (not_lt.mp fun hlt ↦ hp.2 ⟨hp.1.1, hp.1.2.1, hlt⟩) hp.1.2.2)
      (volume_horizontal_line 0)).symm
  have hQ₁_fin : volume Q₁ ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_closedBall_ne_top 0 r) (measure_mono inter_subset_left)
  have hQ₂_fin : volume Q₂ ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_closedBall_ne_top 0 r) (measure_mono inter_subset_left)
  have hsum : volume.real Q₁ + volume.real Q₂ = Real.pi * r ^ 2 / 2 := by
    rw [← measureReal_union hdisj hQ₂_meas hQ₁_fin hQ₂_fin, hQ12]
    simpa using volume_real_closedBall_inter_halfPlane_right 0 hr
  have heq : volume.real Q₁ = volume.real Q₂ := by rw [measureReal_def, measureReal_def, hQ_eq]
  linarith

private lemma volume_real_trapezoid_nw (z : EuclideanSpace ℝ (Fin 2)) {a r : ℝ}
    (ha : 0 ≤ a) (har : a ≤ r) :
    volume.real {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Ico (z 0 - a) (z 0) ∧ p 1 ∈ Icc (z 1) (z 1 + r + (p 0 - z 0))} =
      a * (r - a / 2) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Ico (z 0 - a) (z 0) ∧ p 1 ∈ Icc (z 1) (z 1 + r + (p 0 - z 0))}
  let T : Set (ℝ × ℝ) := {q | q.1 ∈ Ico (-a) 0 ∧ q.2 ∈ Icc 0 (r + q.1)}
  have hT_meas : MeasurableSet T :=
    (measurableSet_Ico.preimage measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_const.add measurable_fst)))
  have htr : volume S = volume (planarMeasurableEquiv ⁻¹' T) := by
    have hpre : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + z) ⁻¹' S =
        planarMeasurableEquiv ⁻¹' T := by
      ext p
      simp only [S, T, mem_preimage, mem_ofPred_eq, mem_Ico, mem_Icc,
        planarMeasurableEquiv_apply, PiLp.add_apply]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hS_meas : MeasurableSet S := by
      have hpre' : S = (fun p : EuclideanSpace ℝ (Fin 2) ↦ p - z) ⁻¹'
          (planarMeasurableEquiv ⁻¹' T) := by
        ext p
        simp only [S, T, mem_preimage, mem_ofPred_eq, mem_Ico, mem_Icc,
          planarMeasurableEquiv_apply, PiLp.sub_apply]
        constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      rw [hpre']
      exact (planarMeasurableEquiv.measurable.comp (measurable_id.sub measurable_const)) hT_meas
    rw [← hpre, (measurePreserving_add_right volume z).measure_preimage hS_meas.nullMeasurableSet]
  rw [measureReal_def, htr, volume_preserving_planarMeasurableEquiv.measure_preimage
      hT_meas.nullMeasurableSet, Measure.prod_apply hT_meas]
  have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' T) =
      (Ico (-a) 0).indicator (fun x ↦ ENNReal.ofReal (r + x)) x := by
    intro x
    by_cases hx : x ∈ Ico (-a) 0
    · rw [Set.indicator_of_mem hx]
      have heq : Prod.mk x ⁻¹' T = Icc 0 (r + x) := by
        ext y
        simp only [mem_preimage, T, mem_ofPred_eq, hx, true_and]
      rw [heq, Real.volume_Icc, sub_zero]
    · rw [Set.indicator_of_notMem hx]
      have heq : Prod.mk x ⁻¹' T = ∅ := by
        ext y
        simp only [mem_preimage, T, mem_ofPred_eq, hx, false_and, mem_empty_iff_false]
      rw [heq, measure_empty]
  simp_rw [hsec]
  have hf_int : IntegrableOn (fun x : ℝ ↦ r + x) (Ico (-a) 0) volume :=
    (Continuous.integrableOn_Icc (continuous_const.add continuous_id)).mono_set Ico_subset_Icc_self
  have hf_nn : ∀ᵐ x ∂volume.restrict (Ico (-a) 0), 0 ≤ r + x := by
    rw [ae_restrict_iff' measurableSet_Ico]
    exact Filter.Eventually.of_forall fun x hx ↦ by linarith [hx.1]
  rw [lintegral_indicator measurableSet_Ico, ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
  have hint : ∫ x in Ico (-a) 0, (r + x) = a * (r - a / 2) := by
    rw [MeasureTheory.integral_Ico_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : -a ≤ 0)]
    have hderiv : ∀ x ∈ uIcc (-a) 0,
        HasDerivAt (fun t ↦ r * t + t ^ 2 / 2) (r + x) x := by
      intro x _
      have h1 : HasDerivAt (fun t ↦ r * t) r x := by
        simpa using (hasDerivAt_id x).const_mul r
      have h2 : HasDerivAt (fun t ↦ t ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_pow 2 x).div_const 2)
      exact h1.add h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (continuous_const.add continuous_id) _ _)]
    ring
  rw [hint, ENNReal.toReal_ofReal (mul_nonneg ha (by linarith))]

private lemma trapezoid_nw_subset_closedBall (z : EuclideanSpace ℝ (Fin 2)) {a r : ℝ}
    (har : a ≤ r) :
    {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Ico (z 0 - a) (z 0) ∧ p 1 ∈ Icc (z 1) (z 1 + r + (p 0 - z 0))} ⊆
      closedBall z r := by
  intro p ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
  rw [mem_closedBall]
  have hr : 0 ≤ r := by linarith
  rw [← sq_le_sq₀ dist_nonneg hr, dist_sq_eq]
  have hdx : p 0 - z 0 ≤ 0 := by linarith
  have hrx : 0 ≤ r + (p 0 - z 0) := by linarith
  have hdy : (p 1 - z 1) ^ 2 ≤ (r + (p 0 - z 0)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith

/-- Corner upper bound: if $0 \le r$, $0 \le s$, and $z$ lies within distance $s$ of some corner
of `centeredSquare L`, then $\mathrm{diskSquareArea}(L, r, z) \le \frac{1}{4}\pi(r + s)^2$. -/
theorem diskSquareArea_le_quarter_pi_add_sq {L r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    {z : EuclideanSpace ℝ (Fin 2)} (hcorner : ∃ i : Fin 4, dist z (squareCorner L i) ≤ s) :
    diskSquareArea L r z ≤ 1 / 4 * Real.pi * (r + s) ^ 2 := by
  rcases hcorner with ⟨i, hi⟩
  obtain ⟨k, hk⟩ := exists_squareCornerPerm_eq i 0
  rw [← diskSquareArea_squareSymmetry k L r z]
  set w := squareSymmetry k z
  have hw_dist : dist w (squareCorner L 0) ≤ s := by
    have h0 : squareSymmetry k (squareCorner L i) = squareCorner L 0 := by
      rw [squareSymmetry_squareCorner, hk]
    rw [← h0, IsometryEquiv.dist_eq]
    exact hi
  have hsub : closedBall w r ∩ centeredSquare L ⊆
      closedBall (squareCorner L 0) (r + s) ∩
        {p | squareCorner L 0 0 ≤ p 0 ∧ squareCorner L 0 1 ≤ p 1} := by
    intro p ⟨hball, hsq⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_closedBall] at hball ⊢
      exact (dist_triangle p w (squareCorner L 0)).trans (by linarith)
    · simpa [squareCorner_zero] using (mem_centeredSquare_iff.mp hsq).1.1
    · simpa [squareCorner_zero] using (mem_centeredSquare_iff.mp hsq).2.1
  calc diskSquareArea L r w
      ≤ volume.real (closedBall (squareCorner L 0) (r + s) ∩
          {p | squareCorner L 0 0 ≤ p 0 ∧ squareCorner L 0 1 ≤ p 1}) :=
        measureReal_mono hsub
          (ne_top_of_le_ne_top (volume_closedBall_ne_top _ _) (measure_mono inter_subset_left))
    _ = Real.pi * (r + s) ^ 2 / 4 :=
        volume_real_closedBall_inter_quadrant_ne (squareCorner L 0) (by linarith)
    _ = 1 / 4 * Real.pi * (r + s) ^ 2 := by ring

/-- Corner lower bound: if $0 < s \le r < L / 2$ and $z \in [-L/2, L/2]^2$ lies at distance at
least $s$ from all four corners, then
$\mathrm{diskSquareArea}(L, r, z) \ge \frac{1}{4}\pi r^2 + s(r - s/2)$. -/
theorem quarter_pi_add_trapezoid_le_diskSquareArea {L r s : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hrL : r < L / 2) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ centeredSquare L)
    (hcorner : ∀ i : Fin 4, s ≤ dist z (squareCorner L i)) :
    1 / 4 * Real.pi * r ^ 2 + s * (r - s / 2) ≤ diskSquareArea L r z := by
  obtain ⟨k, hw0, hw1⟩ : ∃ k : Fin 8, squareSymmetry k z 0 ≤ 0 ∧ squareSymmetry k z 1 ≤ 0 := by
    by_cases h0 : z 0 ≤ 0 <;> by_cases h1 : z 1 ≤ 0
    · exact ⟨0, by simpa using h0, by simpa using h1⟩
    · exact ⟨4, by simpa using h0, by simp; linarith⟩
    · exact ⟨6, by simp; linarith, by simpa using h1⟩
    · exact ⟨2, by simp; linarith, by simp; linarith⟩
  rw [← diskSquareArea_squareSymmetry k L r z]
  set w := squareSymmetry k z
  have hw_sq : w ∈ centeredSquare L := (squareSymmetry_mem_centeredSquare_iff k L z).mpr hz
  have hw0_lo : -L / 2 ≤ w 0 := (mem_centeredSquare_iff.mp hw_sq).1.1
  have hw1_lo : -L / 2 ≤ w 1 := (mem_centeredSquare_iff.mp hw_sq).2.1
  have hw_dist : s ≤ dist w (squareCorner L 0) := by
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, squareCornerPerm k j = 0 :=
      ⟨(squareCornerPerm k).symm 0, Equiv.apply_symm_apply _ _⟩
    have h0 : squareSymmetry k (squareCorner L j) = squareCorner L 0 := by
      rw [squareSymmetry_squareCorner, hj]
    rw [← h0, IsometryEquiv.dist_eq]
    exact hcorner j
  set a := w 0 + L / 2 with ha_def
  set b := w 1 + L / 2 with hb_def
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  set d := dist w (squareCorner L 0)
  have hd_pos : 0 < d := lt_of_lt_of_le hs hw_dist
  have hd_sq : d ^ 2 = a ^ 2 + b ^ 2 := by
    rw [dist_sq_eq, squareCorner_zero, planarPoint_apply_zero, planarPoint_apply_one]
    simp only [a, b]
    ring
  set a₁ := a * (s / d)
  set b₁ := b * (s / d)
  have hsd_le : s / d ≤ 1 := (div_le_one hd_pos).mpr hw_dist
  have ha₁_nn : 0 ≤ a₁ := mul_nonneg ha (div_nonneg hs.le hd_pos.le)
  have hb₁_nn : 0 ≤ b₁ := mul_nonneg hb (div_nonneg hs.le hd_pos.le)
  have ha₁_le_a : a₁ ≤ a := mul_le_of_le_one_right ha hsd_le
  have hb₁_le_b : b₁ ≤ b := mul_le_of_le_one_right hb hsd_le
  have hab₁_sq : a₁ ^ 2 + b₁ ^ 2 = s ^ 2 := by
    have : a₁ ^ 2 + b₁ ^ 2 = (a ^ 2 + b ^ 2) * (s / d) ^ 2 := by simp only [a₁, b₁]; ring
    rw [this, ← hd_sq, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hd_pos.ne')]
  have ha₁_le_r : a₁ ≤ r := by nlinarith only [hab₁_sq, ha₁_nn, hs, hsr, sq_nonneg b₁]
  have hb₁_le_r : b₁ ≤ r := by nlinarith only [hab₁_sq, hb₁_nn, hs, hsr, sq_nonneg a₁]
  have hs_le_sum : s ≤ a₁ + b₁ := by
    nlinarith only [hab₁_sq, ha₁_nn, hb₁_nn, hs, mul_nonneg ha₁_nn hb₁_nn]
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := closedBall w r ∩ {p | w 0 ≤ p 0 ∧ w 1 ≤ p 1}
  let T₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Ico (w 0 - a₁) (w 0) ∧ p 1 ∈ Icc (w 1) (w 1 + r + (p 0 - w 0))}
  let T₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 1 ∈ Ico (w 1 - b₁) (w 1) ∧ p 0 ∈ Icc (w 0) (w 0 + r + (p 1 - w 1))}
  have hQ_sub : Q ⊆ closedBall w r ∩ centeredSquare L := by
    intro p ⟨hp, hp0, hp1⟩
    refine ⟨hp, ?_⟩
    have hsq := dist_sq_eq p w
    have hle : dist p w ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hp) 2
    have h0u : p 0 ≤ w 0 + r := by nlinarith only [hsq, hle, hs, hsr, sq_nonneg (p 1 - w 1)]
    have h1u : p 1 ≤ w 1 + r := by nlinarith only [hsq, hle, hs, hsr, sq_nonneg (p 0 - w 0)]
    rw [mem_centeredSquare_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hT₁_sub : T₁ ⊆ closedBall w r ∩ centeredSquare L := fun p hp ↦
    ⟨trapezoid_nw_subset_closedBall w ha₁_le_r hp, by
      rw [mem_centeredSquare_iff]
      exact ⟨⟨by linarith [hp.1.1, ha_def], by linarith [hp.1.2]⟩,
        ⟨by linarith [hp.2.1], by linarith [hp.2.2, hp.1.2]⟩⟩⟩
  have hT₂_sub : T₂ ⊆ closedBall w r ∩ centeredSquare L := by
    intro p ⟨⟨h1l, h1u⟩, ⟨h0l, h0u⟩⟩
    refine ⟨?_, ?_⟩
    · have hsw : squareSymmetry 5 p ∈
          {q : EuclideanSpace ℝ (Fin 2) |
            q 0 ∈ Ico (squareSymmetry 5 w 0 - b₁) (squareSymmetry 5 w 0) ∧
            q 1 ∈ Icc (squareSymmetry 5 w 1)
              (squareSymmetry 5 w 1 + r + (q 0 - squareSymmetry 5 w 0))} :=
        ⟨⟨h1l, h1u⟩, ⟨h0l, h0u⟩⟩
      have hball : dist (squareSymmetry 5 p) (squareSymmetry 5 w) ≤ r :=
        mem_closedBall.mp (trapezoid_nw_subset_closedBall (squareSymmetry 5 w) hb₁_le_r hsw)
      rw [IsometryEquiv.dist_eq] at hball
      exact mem_closedBall.mpr hball
    · rw [mem_centeredSquare_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hb_def], by linarith⟩⟩
  have hT₁_meas : MeasurableSet T₁ :=
    (measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
      ((measurableSet_le measurable_const
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable).inter
        (measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
          (measurable_const.add ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.sub
            measurable_const))))
  have hT₂_meas : MeasurableSet T₂ :=
    (measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable).inter
      ((measurableSet_le measurable_const
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
        (measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
          (measurable_const.add ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.sub
            measurable_const))))
  have hT₂_vol : volume.real T₂ = b₁ * (r - b₁ / 2) := by
    have hpre : squareSymmetry 5 ⁻¹' T₂ =
        {q : EuclideanSpace ℝ (Fin 2) |
          q 0 ∈ Ico (squareSymmetry 5 w 0 - b₁) (squareSymmetry 5 w 0) ∧
          q 1 ∈ Icc (squareSymmetry 5 w 1)
            (squareSymmetry 5 w 1 + r + (q 0 - squareSymmetry 5 w 0))} := by
      ext q
      simp [T₂, squareSymmetry_five_apply]
    rw [measureReal_def, ← (volume_preserving_squareSymmetry 5).measure_preimage
        hT₂_meas.nullMeasurableSet, hpre, ← measureReal_def,
      volume_real_trapezoid_nw (squareSymmetry 5 w) hb₁_nn hb₁_le_r]
  have hd1 : Disjoint Q T₁ := Set.disjoint_left.mpr fun p h1 h2 ↦ not_lt_of_ge h1.2.1 h2.1.2
  have hd2 : Disjoint (Q ∪ T₁) T₂ :=
    Set.disjoint_left.mpr fun p h1 h2 ↦ by
      rcases h1 with hQ | hT
      · exact not_lt_of_ge hQ.2.2 h2.1.2
      · exact not_lt_of_ge hT.2.1 h2.1.2
  have hfin : volume (closedBall w r ∩ centeredSquare L) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_closedBall_ne_top w r) (measure_mono inter_subset_left)
  have hunion_le : volume.real Q + volume.real T₁ + volume.real T₂ ≤ diskSquareArea L r w := by
    have hsub_all : (Q ∪ T₁) ∪ T₂ ⊆ closedBall w r ∩ centeredSquare L :=
      union_subset (union_subset hQ_sub hT₁_sub) hT₂_sub
    have hQ_fin : volume Q ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hQ_sub)
    have hT₁_fin : volume T₁ ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hT₁_sub)
    have hT₂_fin : volume T₂ ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hT₂_sub)
    have hQT₁_fin : volume (Q ∪ T₁) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono (union_subset hQ_sub hT₁_sub))
    rw [← measureReal_union hd1 hT₁_meas hQ_fin hT₁_fin,
      ← measureReal_union hd2 hT₂_meas hQT₁_fin hT₂_fin]
    exact measureReal_mono hsub_all hfin
  rw [volume_real_closedBall_inter_quadrant_ne w (by linarith),
    volume_real_trapezoid_nw w ha₁_nn ha₁_le_r, hT₂_vol] at hunion_le
  have halg : 1 / 4 * Real.pi * r ^ 2 + s * (r - s / 2) ≤
      Real.pi * r ^ 2 / 4 + a₁ * (r - a₁ / 2) + b₁ * (r - b₁ / 2) := by
    have heq : a₁ * (r - a₁ / 2) + b₁ * (r - b₁ / 2) = r * (a₁ + b₁) - s ^ 2 / 2 := by
      calc a₁ * (r - a₁ / 2) + b₁ * (r - b₁ / 2)
          = r * (a₁ + b₁) - (a₁ ^ 2 + b₁ ^ 2) / 2 := by ring
        _ = r * (a₁ + b₁) - s ^ 2 / 2 := by rw [hab₁_sq]
    have hmul : s * r ≤ (a₁ + b₁) * r := mul_le_mul_of_nonneg_right hs_le_sum (by linarith)
    linarith [heq, hmul]
  linarith only [hunion_le, halg]

/-- Boundary upper bound: if $0 \le r$ and $z \in [-L/2, L/2]^2$ lies within distance $s$ of the
square boundary, then $\mathrm{diskSquareArea}(L, r, z) \le \frac{1}{2}\pi r^2 + 2sr$. -/
theorem diskSquareArea_le_half_pi_add_two_mul {L r s : ℝ} (hr : 0 ≤ r)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ centeredSquare L)
    (hbdy : L / 2 - |z 0| ≤ s ∨ L / 2 - |z 1| ≤ s) :
    diskSquareArea L r z ≤ 1 / 2 * Real.pi * r ^ 2 + 2 * s * r := by
  obtain ⟨k, hw_left⟩ : ∃ k : Fin 8, squareSymmetry k z 0 + L / 2 ≤ s := by
    rcases hbdy with h0 | h1
    · by_cases hsgn : z 0 ≤ 0
      · exact ⟨0, by rw [abs_of_nonpos hsgn] at h0; simpa using by linarith⟩
      · exact ⟨6, by rw [abs_of_pos (not_le.mp hsgn)] at h0; simp; linarith⟩
    · by_cases hsgn : z 1 ≤ 0
      · exact ⟨5, by rw [abs_of_nonpos hsgn] at h1; simp; linarith⟩
      · exact ⟨3, by rw [abs_of_pos (not_le.mp hsgn)] at h1; simp; linarith⟩
  rw [← diskSquareArea_squareSymmetry k L r z]
  set w := squareSymmetry k z
  have hw_sq : w ∈ centeredSquare L := (squareSymmetry_mem_centeredSquare_iff k L z).mpr hz
  let R : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Icc (-L / 2) (w 0) ∧ p 1 ∈ Icc (w 1 - r) (w 1 + r)}
  have hsub : closedBall w r ∩ centeredSquare L ⊆ (closedBall w r ∩ {p | w 0 ≤ p 0}) ∪ R := by
    intro p ⟨hp, hsq⟩
    by_cases hp0 : w 0 ≤ p 0
    · exact Or.inl ⟨hp, hp0⟩
    · refine Or.inr ⟨⟨(mem_centeredSquare_iff.mp hsq).1.1, (not_le.mp hp0).le⟩, ?_⟩
      have hsq_d := dist_sq_eq p w
      have hle : dist p w ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hp) 2
      have h1 : |p 1 - w 1| ≤ r := by
        rw [← sq_le_sq₀ (abs_nonneg _) hr, sq_abs]
        nlinarith [sq_nonneg (p 0 - w 0)]
      exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
  have hbox_vol : volume.real R ≤ 2 * s * r := by
    have hnn : 0 ≤ w 0 - -L / 2 := by linarith [(mem_centeredSquare_iff.mp hw_sq).1.1]
    rw [measureReal_def, volume_box, ← ENNReal.ofReal_mul hnn,
      ENNReal.toReal_ofReal (mul_nonneg hnn (by linarith))]
    have : (w 0 - -L / 2) * (w 1 + r - (w 1 - r)) = 2 * (w 0 + L / 2) * r := by ring
    rw [this]
    nlinarith
  have hhalf_fin : volume (closedBall w r ∩ {p | w 0 ≤ p 0}) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_closedBall_ne_top w r) (measure_mono inter_subset_left)
  have hbox_fin : volume R ≠ ⊤ := by
    rw [volume_box]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  calc diskSquareArea L r w
      ≤ volume.real ((closedBall w r ∩ {p | w 0 ≤ p 0}) ∪ R) :=
        measureReal_mono hsub (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hhalf_fin, hbox_fin⟩)
          (measure_union_le _ _))
    _ ≤ volume.real (closedBall w r ∩ {p | w 0 ≤ p 0}) + volume.real R :=
        measureReal_union_le _ _
    _ ≤ Real.pi * r ^ 2 / 2 + 2 * s * r := by
        rw [volume_real_closedBall_inter_halfPlane_right w hr]
        linarith
    _ = 1 / 2 * Real.pi * r ^ 2 + 2 * s * r := by ring

/-- Interior-strip lower bound: if $0 < s \le r < L / 2$, $z \in [-L/2, L/2]^2$ lies at distance
at least $s$ from all four sides, and at distance strictly less than $r$ from at most one side
(equivalently $|z_0| + r \le L / 2$ or $|z_1| + r \le L / 2$), then
$\mathrm{diskSquareArea}(L, r, z) \ge \frac{1}{2}\pi r^2 + 2s(r - s/2)$. -/
theorem half_pi_add_two_trapezoid_le_diskSquareArea {L r s : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hrL : r < L / 2) {z : EuclideanSpace ℝ (Fin 2)}
    (hs0 : |z 0| + s ≤ L / 2) (hs1 : |z 1| + s ≤ L / 2)
    (hone : |z 0| + r ≤ L / 2 ∨ |z 1| + r ≤ L / 2) :
    1 / 2 * Real.pi * r ^ 2 + 2 * s * (r - s / 2) ≤ diskSquareArea L r z := by
  obtain ⟨k, hw0_le, hw1_r, hw0_s⟩ :
      ∃ k : Fin 8, squareSymmetry k z 0 ≤ 0 ∧ |squareSymmetry k z 1| + r ≤ L / 2 ∧
        |squareSymmetry k z 0| + s ≤ L / 2 := by
    rcases hone with h0 | h1
    · by_cases hsgn : z 1 ≤ 0
      · exact ⟨5, by simpa using hsgn, by simpa using h0, by simpa using hs1⟩
      · exact ⟨3, by simp; linarith, by simpa using h0, by simpa using hs1⟩
    · by_cases hsgn : z 0 ≤ 0
      · exact ⟨0, by simpa using hsgn, by simpa using h1, by simpa using hs0⟩
      · exact ⟨6, by simp; linarith, by simpa using h1, by simpa using hs0⟩
  rw [← diskSquareArea_squareSymmetry k L r z]
  set w := squareSymmetry k z
  let H : Set (EuclideanSpace ℝ (Fin 2)) := closedBall w r ∩ {p | w 0 ≤ p 0}
  let T₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Ico (w 0 - s) (w 0) ∧ p 1 ∈ Icc (w 1) (w 1 + r + (p 0 - w 0))}
  let T₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Ico (w 0 - s) (w 0) ∧ p 1 ∈ Ico (w 1 - (r + (p 0 - w 0))) (w 1)}
  have hw_lo : -L / 2 ≤ w 0 - s := by linarith [(abs_le.mp (by linarith : |w 0| ≤ L / 2 - s)).1]
  have hw_y_lo : -L / 2 ≤ w 1 - r := by linarith [(abs_le.mp (by linarith : |w 1| ≤ L / 2 - r)).1]
  have hw_y_hi : w 1 + r ≤ L / 2 := by linarith [(abs_le.mp (by linarith : |w 1| ≤ L / 2 - r)).2]
  have hH_sub : H ⊆ closedBall w r ∩ centeredSquare L := by
    intro p ⟨hp, hp0⟩
    refine ⟨hp, ?_⟩
    have hsq := dist_sq_eq p w
    have hle : dist p w ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hp) 2
    have h0u : p 0 ≤ w 0 + r := by nlinarith [sq_nonneg (p 1 - w 1)]
    have h1 : |p 1 - w 1| ≤ r := by
      rw [← sq_le_sq₀ (abs_nonneg _) (by linarith), sq_abs]
      nlinarith [sq_nonneg (p 0 - w 0)]
    have hp0' : w 0 ≤ p 0 := hp0
    rw [mem_centeredSquare_iff]
    exact ⟨⟨by linarith, by linarith⟩,
      ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩⟩
  have hT₁_sub : T₁ ⊆ closedBall w r ∩ centeredSquare L := fun p hp ↦
    ⟨trapezoid_nw_subset_closedBall w hsr hp, by
      rw [mem_centeredSquare_iff]
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
        ⟨by linarith [hp.2.1], by linarith [hp.2.2, hp.1.2]⟩⟩⟩
  have hT₂_sub : T₂ ⊆ closedBall w r ∩ centeredSquare L := by
    intro p ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg (by linarith), dist_sq_eq]
      have hdy : (p 1 - w 1) ^ 2 ≤ (r + (p 0 - w 0)) ^ 2 := by
        rw [← sq_abs (p 1 - w 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
      nlinarith
    · rw [mem_centeredSquare_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hT₁_meas : MeasurableSet T₁ :=
    (measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
      ((measurableSet_le measurable_const
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable).inter
        (measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
          (measurable_const.add ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.sub
            measurable_const))))
  have hT₂_meas : MeasurableSet T₂ :=
    (measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
      ((measurableSet_le
          (measurable_const.sub (measurable_const.add
            ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.sub measurable_const)))
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable).inter
        (measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
          measurable_const))
  have hT₂_vol : volume.real T₂ = s * (r - s / 2) := by
    let T₂' : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | p 0 ∈ Ico (w 0 - s) (w 0) ∧ p 1 ∈ Icc (w 1 - (r + (p 0 - w 0))) (w 1)}
    have hT₂'_vol : volume.real T₂' = s * (r - s / 2) := by
      have hpre : squareSymmetry 4 ⁻¹' T₂' =
          {q : EuclideanSpace ℝ (Fin 2) |
            q 0 ∈ Ico (squareSymmetry 4 w 0 - s) (squareSymmetry 4 w 0) ∧
            q 1 ∈ Icc (squareSymmetry 4 w 1)
              (squareSymmetry 4 w 1 + r + (q 0 - squareSymmetry 4 w 0))} := by
        ext q
        simp only [T₂', mem_preimage, mem_ofPred_eq, mem_Ico, mem_Icc,
          squareSymmetry_four_apply, planarPoint_apply_zero, planarPoint_apply_one]
        constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hT₂'_meas : MeasurableSet T₂' :=
        (measurableSet_Ico.preimage
            (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
          ((measurableSet_le
              (measurable_const.sub (measurable_const.add
                ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.sub
                  measurable_const)))
              (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable).inter
            (measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
              measurable_const))
      rw [measureReal_def, ← (volume_preserving_squareSymmetry 4).measure_preimage
          hT₂'_meas.nullMeasurableSet, hpre, ← measureReal_def,
        volume_real_trapezoid_nw (squareSymmetry 4 w) hs.le hsr]
    have hae : volume T₂ = volume T₂' :=
      volume_eq_of_subset_diff_null
        (fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.le⟩)
        (fun p hp ↦ le_antisymm hp.1.2.2 (not_lt.mp fun hlt ↦ hp.2 ⟨hp.1.1, hp.1.2.1, hlt⟩))
        (volume_horizontal_line (w 1))
    rw [measureReal_def, hae, ← measureReal_def, hT₂'_vol]
  have hd1 : Disjoint H T₁ := Set.disjoint_left.mpr fun p h1 h2 ↦ not_lt_of_ge h1.2 h2.1.2
  have hd2 : Disjoint (H ∪ T₁) T₂ :=
    Set.disjoint_left.mpr fun p h1 h2 ↦ by
      rcases h1 with hH | hT
      · exact not_lt_of_ge hH.2 h2.1.2
      · exact not_lt_of_ge hT.2.1 h2.2.2
  have hfin : volume (closedBall w r ∩ centeredSquare L) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_closedBall_ne_top w r) (measure_mono inter_subset_left)
  have hH_fin : volume H ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hH_sub)
  have hT₁_fin : volume T₁ ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hT₁_sub)
  have hT₂_fin : volume T₂ ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hT₂_sub)
  have hHT₁_fin : volume (H ∪ T₁) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono (union_subset hH_sub hT₁_sub))
  have hunion_le : volume.real H + volume.real T₁ + volume.real T₂ ≤ diskSquareArea L r w := by
    rw [← measureReal_union hd1 hT₁_meas hH_fin hT₁_fin,
      ← measureReal_union hd2 hT₂_meas hHT₁_fin hT₂_fin]
    exact measureReal_mono (union_subset (union_subset hH_sub hT₁_sub) hT₂_sub) hfin
  rw [volume_real_closedBall_inter_halfPlane_right w (by linarith),
    volume_real_trapezoid_nw w hs.le hsr, hT₂_vol] at hunion_le
  linarith

end DiskSquareBounds

end EuclideanGeometry
