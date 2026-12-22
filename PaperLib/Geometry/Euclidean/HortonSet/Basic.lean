module

public import PaperLib.Geometry.Euclidean.PointVisibility.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Horton Sets: Recursive Construction and General Position

This module formalizes the recursive construction and structural properties of planar Horton sets
(Horton, *Canad. Math. Bull.* **26** (1983), 482–484; Matoušek, *Lectures on Discrete Geometry*,
Section 3.2) under standard Lean axioms:

* **Planar coordinates and non-vertical secants**: Cartesian coordinate projections
  `EuclideanGeometry.xCoord`, `EuclideanGeometry.yCoord`, constructor `EuclideanGeometry.mkPoint2`,
  distinct-$x$-coordinate predicate `EuclideanGeometry.HasDistinctXCoords`, and non-vertical line
  evaluation `EuclideanGeometry.lineHeight`.
* **Mutual secant separation**: `EuclideanGeometry.IsHighAbove` and
  `EuclideanGeometry.IsDeepBelow`, with subset monotonicity, translation invariance, and
  preservation of general position across `P ∪ Q`.
* **Inductive Horton sets and canonical sequence**: `EuclideanGeometry.IsHortonSet` and explicit
  family `EuclideanGeometry.hortonSet : ℕ → Finset (EuclideanSpace ℝ (Fin 2))` of cardinality
  `2 ^ n`, pairwise distinct $x$-coordinates, and no three collinear points.

## Main declarations

* `EuclideanGeometry.xCoord`, `EuclideanGeometry.yCoord`, `EuclideanGeometry.mkPoint2`,
  `EuclideanGeometry.HasDistinctXCoords`, `EuclideanGeometry.lineHeight`.
* `EuclideanGeometry.IsHighAbove`, `EuclideanGeometry.IsDeepBelow`,
  `EuclideanGeometry.IsHighAbove.no_three_collinear_union`.
* `EuclideanGeometry.IsHortonSet`, `EuclideanGeometry.hortonSet`,
  `EuclideanGeometry.isHortonSet_hortonSet`, `EuclideanGeometry.IsHortonSet.card_eq`,
  `EuclideanGeometry.IsHortonSet.hasDistinctXCoords`,
  `EuclideanGeometry.IsHortonSet.no_three_collinear`,
  `EuclideanGeometry.IsHortonSet.not_hasCollinearSubset_three`.

## References

* Sophie Leuchtner, Carlos M. Nicolas, Andrew Suk, *A note on visible islands*, arXiv:2109.00022
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace EuclideanGeometry

/-! ### Planar Cartesian coordinates and constructor -/

/-- First Cartesian ($x$-) coordinate of a point in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def xCoord (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0

/-- Second Cartesian ($y$-) coordinate of a point in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def yCoord (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 1

/-- Constructs `(x, y)` in `EuclideanSpace ℝ (Fin 2)` from its Cartesian coordinates. -/
@[expose] def mkPoint2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

theorem xCoord_def (p : EuclideanSpace ℝ (Fin 2)) : xCoord p = p 0 := rfl

theorem yCoord_def (p : EuclideanSpace ℝ (Fin 2)) : yCoord p = p 1 := rfl

theorem mkPoint2_def (x y : ℝ) : mkPoint2 x y = WithLp.toLp 2 ![x, y] := rfl

@[simp] theorem xCoord_zero : xCoord 0 = 0 := rfl

@[simp] theorem yCoord_zero : yCoord 0 = 0 := rfl

@[simp]
theorem xCoord_add (p q : EuclideanSpace ℝ (Fin 2)) : xCoord (p + q) = xCoord p + xCoord q := rfl

@[simp]
theorem yCoord_add (p q : EuclideanSpace ℝ (Fin 2)) : yCoord (p + q) = yCoord p + yCoord q := rfl

@[simp]
theorem xCoord_sub (p q : EuclideanSpace ℝ (Fin 2)) : xCoord (p - q) = xCoord p - xCoord q := rfl

@[simp]
theorem yCoord_sub (p q : EuclideanSpace ℝ (Fin 2)) : yCoord (p - q) = yCoord p - yCoord q := rfl

@[simp] theorem xCoord_neg (p : EuclideanSpace ℝ (Fin 2)) : xCoord (-p) = -xCoord p := rfl

@[simp] theorem yCoord_neg (p : EuclideanSpace ℝ (Fin 2)) : yCoord (-p) = -yCoord p := rfl

@[simp]
theorem xCoord_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : xCoord (c • p) = c * xCoord p := rfl

@[simp]
theorem yCoord_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : yCoord (c • p) = c * yCoord p := rfl

/-- Two points in `EuclideanSpace ℝ (Fin 2)` are equal whenever their $x$- and $y$-coordinates
coincide. -/
theorem ext_xCoord_yCoord {p q : EuclideanSpace ℝ (Fin 2)}
    (hx : xCoord p = xCoord q) (hy : yCoord p = yCoord q) : p = q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

/-- Coordinatewise equality characterization for points in `EuclideanSpace ℝ (Fin 2)`. -/
theorem point_eq_iff_coords {p q : EuclideanSpace ℝ (Fin 2)} :
    p = q ↔ xCoord p = xCoord q ∧ yCoord p = yCoord q :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hx, hy⟩ ↦ ext_xCoord_yCoord hx hy⟩

@[simp] theorem xCoord_mkPoint2 (x y : ℝ) : xCoord (mkPoint2 x y) = x := rfl

@[simp] theorem yCoord_mkPoint2 (x y : ℝ) : yCoord (mkPoint2 x y) = y := rfl

@[simp]
theorem mkPoint2_xCoord_yCoord (p : EuclideanSpace ℝ (Fin 2)) :
    mkPoint2 (xCoord p) (yCoord p) = p :=
  ext_xCoord_yCoord rfl rfl

@[simp] theorem mkPoint2_zero : mkPoint2 0 0 = 0 := ext_xCoord_yCoord rfl rfl

theorem mkPoint2_add (x₁ y₁ x₂ y₂ : ℝ) :
    mkPoint2 (x₁ + x₂) (y₁ + y₂) = mkPoint2 x₁ y₁ + mkPoint2 x₂ y₂ :=
  ext_xCoord_yCoord rfl rfl

theorem mkPoint2_smul (c x y : ℝ) :
    mkPoint2 (c * x) (c * y) = c • mkPoint2 x y :=
  ext_xCoord_yCoord rfl rfl

/-! ### Point sets with distinct $x$-coordinates -/

/-- A finite planar point set `P` has distinct $x$-coordinates if `xCoord` is injective on `P`. -/
def HasDistinctXCoords (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Set.InjOn xCoord (P : Set (EuclideanSpace ℝ (Fin 2)))

theorem hasDistinctXCoords_def (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    HasDistinctXCoords P ↔ Set.InjOn xCoord (P : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

@[grind =]
theorem hasDistinctXCoords_iff {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    HasDistinctXCoords P ↔ ∀ p ∈ P, ∀ q ∈ P, xCoord p = xCoord q → p = q := by
  simp [HasDistinctXCoords, Set.InjOn]

@[simp]
theorem hasDistinctXCoords_empty : HasDistinctXCoords ∅ := by
  simp [hasDistinctXCoords_iff]

@[simp]
theorem hasDistinctXCoords_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    HasDistinctXCoords {p} := by
  simp [hasDistinctXCoords_iff]

/-- Any subset of a finite planar point set with distinct $x$-coordinates also has distinct
$x$-coordinates. -/
theorem HasDistinctXCoords.mono {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : HasDistinctXCoords P) (hQP : Q ⊆ P) : HasDistinctXCoords Q := by
  exact Set.InjOn.mono (Finset.coe_subset.mpr hQP) hP

/-- Distinct points in a point set satisfying `HasDistinctXCoords` have distinct
$x$-coordinates. -/
theorem HasDistinctXCoords.xCoord_ne_of_ne {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : HasDistinctXCoords P) {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q) : xCoord p ≠ xCoord q :=
  fun hx ↦ hne (hasDistinctXCoords_iff.mp hP p hp q hq hx)

/-- Translating a finite planar point set preserves `HasDistinctXCoords`. -/
theorem HasDistinctXCoords.image_add {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : HasDistinctXCoords P) (v : EuclideanSpace ℝ (Fin 2)) :
    HasDistinctXCoords (P.image (· + v)) := by
  rw [hasDistinctXCoords_iff]
  intro p' hp' q' hq' hx
  rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
  rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
  rw [hasDistinctXCoords_iff.mp hP p hp q hq (by simpa using hx)]

/-! ### Non-vertical secant height and collinearity -/

/-- Vertical coordinate at abscissa `x` of the unique non-vertical line through `p₁` and `p₂`
when `xCoord p₁ ≠ xCoord p₂`. -/
noncomputable def lineHeight (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : ℝ :=
  yCoord p₁ + (yCoord p₂ - yCoord p₁) / (xCoord p₂ - xCoord p₁) * (x - xCoord p₁)

theorem lineHeight_def (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    lineHeight p₁ p₂ x =
      yCoord p₁ + (yCoord p₂ - yCoord p₁) / (xCoord p₂ - xCoord p₁) * (x - xCoord p₁) := by
  rfl

@[simp]
theorem lineHeight_self_left (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    lineHeight p₁ p₂ (xCoord p₁) = yCoord p₁ := by
  simp [lineHeight]

/-- Evaluating `lineHeight p₁ p₂` at `xCoord p₂` recovers `yCoord p₂` when
`xCoord p₁ ≠ xCoord p₂`. -/
theorem lineHeight_self_right {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hx : xCoord p₁ ≠ xCoord p₂) :
    lineHeight p₁ p₂ (xCoord p₂) = yCoord p₂ := by
  have hsub : xCoord p₂ - xCoord p₁ ≠ 0 := sub_ne_zero.mpr hx.symm
  unfold lineHeight
  field_simp [hsub]
  ring

/-- Symmetry of `lineHeight` when `xCoord p₁ ≠ xCoord p₂`. -/
theorem lineHeight_comm {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hx : xCoord p₁ ≠ xCoord p₂) (x : ℝ) :
    lineHeight p₁ p₂ x = lineHeight p₂ p₁ x := by
  have h₁₂ : xCoord p₂ - xCoord p₁ ≠ 0 := sub_ne_zero.mpr hx.symm
  have h₂₁ : xCoord p₁ - xCoord p₂ ≠ 0 := sub_ne_zero.mpr hx
  unfold lineHeight
  field_simp [h₁₂, h₂₁]
  ring

/-- Translation covariance of `lineHeight`. -/
theorem lineHeight_translate (p₁ p₂ v : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    lineHeight (p₁ + v) (p₂ + v) (x + xCoord v) = lineHeight p₁ p₂ x + yCoord v := by
  unfold lineHeight
  simp only [xCoord_add, yCoord_add]
  have hdx : xCoord p₂ + xCoord v - (xCoord p₁ + xCoord v) = xCoord p₂ - xCoord p₁ := by ring
  have hdy : yCoord p₂ + yCoord v - (yCoord p₁ + yCoord v) = yCoord p₂ - yCoord p₁ := by ring
  have hx' : x + xCoord v - (xCoord p₁ + xCoord v) = x - xCoord p₁ := by ring
  rw [hdx, hdy, hx']
  ring

/-- When `xCoord p₁ ≠ xCoord p₂`, a planar point `q` lies on `line[ℝ, p₁, p₂]` if and only if
`yCoord q = lineHeight p₁ p₂ (xCoord q)`. -/
theorem mem_line_iff_yCoord_eq_lineHeight {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hx : xCoord p₁ ≠ xCoord p₂) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ line[ℝ, p₁, p₂] ↔ yCoord q = lineHeight p₁ p₂ (xCoord q) := by
  have hsub : xCoord p₂ - xCoord p₁ ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp only [AffineMap.lineMap_apply_module', lineHeight, xCoord_add, xCoord_smul, xCoord_sub,
      yCoord_add, yCoord_smul, yCoord_sub]
    field_simp [hsub]
    ring
  · intro hy
    refine ⟨(xCoord q - xCoord p₁) / (xCoord p₂ - xCoord p₁), ?_⟩
    rw [AffineMap.lineMap_apply_module']
    apply ext_xCoord_yCoord
    · simp only [xCoord_add, xCoord_smul, xCoord_sub]
      field_simp [hsub]
      ring
    · simp only [yCoord_add, yCoord_smul, yCoord_sub]
      rw [hy, lineHeight_def]
      ring

/-- When `xCoord p₁ ≠ xCoord p₂`, `{p₁, p₂, q}` is collinear if and only if
`yCoord q = lineHeight p₁ p₂ (xCoord q)`. -/
theorem collinear_triple_iff_yCoord_eq_lineHeight {p₁ p₂ q : EuclideanSpace ℝ (Fin 2)}
    (hx : xCoord p₁ ≠ xCoord p₂) :
    Collinear ℝ ({p₁, p₂, q} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      yCoord q = lineHeight p₁ p₂ (xCoord q) := by
  have hne : p₁ ≠ p₂ := fun h ↦ hx (congrArg xCoord h)
  rw [← mem_line_iff_yCoord_eq_lineHeight hx q]
  constructor
  · intro hcol
    exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne
  · intro hmem
    have hcol : Collinear ℝ ({q, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) :=
      collinear_insert_of_mem_affineSpan_pair hmem
    have hset : ({p₁, p₂, q} : Set (EuclideanSpace ℝ (Fin 2))) = {q, p₁, p₂} := by
      ext z; simp [or_comm, or_left_comm]
    rwa [hset]

/-! ### High-above and deep-below separation -/

/-- Given finite planar point sets `P` and `Q` with distinct $x$-coordinates, `P` is *high above*
`Q` if every secant line through two distinct points of `P` lies strictly above every point of `Q`,
and every secant line through two distinct points of `Q` lies strictly below every point of `P`. -/
def IsHighAbove (P Q : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  HasDistinctXCoords P ∧ HasDistinctXCoords Q ∧
    (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ q ∈ Q, yCoord q < lineHeight p₁ p₂ (xCoord q)) ∧
    (∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ p ∈ P, lineHeight q₁ q₂ (xCoord p) < yCoord p)

/-- `Q` is *deep below* `P` if `P` is high above `Q`. -/
def IsDeepBelow (Q P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsHighAbove P Q

theorem isHighAbove_def (P Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsHighAbove P Q ↔
      HasDistinctXCoords P ∧ HasDistinctXCoords Q ∧
        (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ q ∈ Q, yCoord q < lineHeight p₁ p₂ (xCoord q)) ∧
        (∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ p ∈ P, lineHeight q₁ q₂ (xCoord p) < yCoord p) := by
  rfl

theorem isDeepBelow_def (Q P : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsDeepBelow Q P ↔ IsHighAbove P Q := by
  rfl

@[grind =]
theorem isHighAbove_iff {P Q : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsHighAbove P Q ↔
      HasDistinctXCoords P ∧ HasDistinctXCoords Q ∧
        (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ q ∈ Q, yCoord q < lineHeight p₁ p₂ (xCoord q)) ∧
        (∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ p ∈ P, lineHeight q₁ q₂ (xCoord p) < yCoord p) := by
  rfl

@[simp, grind =]
theorem isDeepBelow_iff {Q P : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsDeepBelow Q P ↔ IsHighAbove P Q := by
  rfl

/-- First distinct-$x$-coordinate projection of `IsHighAbove`. -/
theorem IsHighAbove.hasDistinctXCoords_left {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsHighAbove P Q) : HasDistinctXCoords P := by
  exact h.1

/-- Second distinct-$x$-coordinate projection of `IsHighAbove`. -/
theorem IsHighAbove.hasDistinctXCoords_right {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsHighAbove P Q) : HasDistinctXCoords Q := by
  exact h.2.1

/-- Upper-secant separation projection of `IsHighAbove`. -/
theorem IsHighAbove.above_secant {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsHighAbove P Q) {p₁ p₂ q : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hne : p₁ ≠ p₂) (hq : q ∈ Q) :
    yCoord q < lineHeight p₁ p₂ (xCoord q) := by
  exact h.2.2.1 p₁ hp₁ p₂ hp₂ hne q hq

/-- Lower-secant separation projection of `IsHighAbove`. -/
theorem IsHighAbove.below_secant {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsHighAbove P Q) {q₁ q₂ p : EuclideanSpace ℝ (Fin 2)}
    (hq₁ : q₁ ∈ Q) (hq₂ : q₂ ∈ Q) (hne : q₁ ≠ q₂) (hp : p ∈ P) :
    lineHeight q₁ q₂ (xCoord p) < yCoord p := by
  exact h.2.2.2 q₁ hq₁ q₂ hq₂ hne p hp

/-- Subset monotonicity of `IsHighAbove`. -/
theorem IsHighAbove.mono {P Q P' Q' : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsHighAbove P Q) (hP : P' ⊆ P) (hQ : Q' ⊆ Q) : IsHighAbove P' Q' := by
  exact ⟨h.1.mono hP, h.2.1.mono hQ,
    fun p₁ hp₁ p₂ hp₂ hne q hq ↦ h.2.2.1 p₁ (hP hp₁) p₂ (hP hp₂) hne q (hQ hq),
    fun q₁ hq₁ q₂ hq₂ hne p hp ↦ h.2.2.2 q₁ (hQ hq₁) q₂ (hQ hq₂) hne p (hP hp)⟩

/-- Subset monotonicity of `IsDeepBelow`. -/
theorem IsDeepBelow.mono {Q P Q' P' : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsDeepBelow Q P) (hQ : Q' ⊆ Q) (hP : P' ⊆ P) : IsDeepBelow Q' P' := by
  exact IsHighAbove.mono h hP hQ

/-- Simultaneous translation invariance of `IsHighAbove`. -/
theorem IsHighAbove.translate {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsHighAbove P Q) (v : EuclideanSpace ℝ (Fin 2)) :
    IsHighAbove (P.image (· + v)) (Q.image (· + v)) := by
  refine ⟨h.1.image_add v, h.2.1.image_add v, ?_, ?_⟩
  · intro p₁' hp₁' p₂' hp₂' hne' q' hq'
    rcases Finset.mem_image.mp hp₁' with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hp₂' with ⟨p₂, hp₂, rfl⟩
    rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
    have hne : p₁ ≠ p₂ := fun heq ↦ hne' (congrArg (· + v) heq)
    have hlt := h.2.2.1 p₁ hp₁ p₂ hp₂ hne q hq
    have htr := lineHeight_translate p₁ p₂ v (xCoord q)
    simp only [xCoord_add, yCoord_add] at htr ⊢
    linarith
  · intro q₁' hq₁' q₂' hq₂' hne' p' hp'
    rcases Finset.mem_image.mp hq₁' with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp hq₂' with ⟨q₂, hq₂, rfl⟩
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    have hne : q₁ ≠ q₂ := fun heq ↦ hne' (congrArg (· + v) heq)
    have hlt := h.2.2.2 q₁ hq₁ q₂ hq₂ hne p hp
    have htr := lineHeight_translate q₁ q₂ v (xCoord p)
    simp only [xCoord_add, yCoord_add] at htr ⊢
    linarith

/-- Simultaneous translation invariance of `IsDeepBelow`. -/
theorem IsDeepBelow.translate {Q P : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsDeepBelow Q P) (v : EuclideanSpace ℝ (Fin 2)) :
    IsDeepBelow (Q.image (· + v)) (P.image (· + v)) := by
  exact IsHighAbove.translate h v

private lemma not_collinear_of_two_in_high_one_in_low
    {P Q : Finset (EuclideanSpace ℝ (Fin 2))} (hPQ : IsHighAbove P Q)
    {u v w : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ P) (hv : v ∈ P) (huv : u ≠ v) (hw : w ∈ Q) :
    ¬ Collinear ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [collinear_triple_iff_yCoord_eq_lineHeight (hPQ.1.xCoord_ne_of_ne hu hv huv)]
  exact (hPQ.2.2.1 u hu v hv huv w hw).ne

private lemma not_collinear_of_two_in_low_one_in_high
    {P Q : Finset (EuclideanSpace ℝ (Fin 2))} (hPQ : IsHighAbove P Q)
    {u v w : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ Q) (hv : v ∈ Q) (huv : u ≠ v) (hw : w ∈ P) :
    ¬ Collinear ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [collinear_triple_iff_yCoord_eq_lineHeight (hPQ.2.1.xCoord_ne_of_ne hu hv huv)]
  exact (hPQ.2.2.2 u hu v hv huv w hw).ne'

/-- If `P` is high above `Q` and neither `P` nor `Q` contains three collinear points, then `P ∪ Q`
contains no three collinear points. -/
theorem IsHighAbove.no_three_collinear_union
    {P Q : Finset (EuclideanSpace ℝ (Fin 2))} (hPQ : IsHighAbove P Q)
    (hP : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      s ⊆ P → s.card = 3 → ¬ Collinear ℝ (s : Set (EuclideanSpace ℝ (Fin 2))))
    (hQ : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      s ⊆ Q → s.card = 3 → ¬ Collinear ℝ (s : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      s ⊆ P ∪ Q → s.card = 3 → ¬ Collinear ℝ (s : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro s hs hcard
  rcases Finset.card_eq_three.mp hcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have ha : a ∈ P ∨ a ∈ Q := Finset.mem_union.mp (hs (by simp))
  have hb : b ∈ P ∨ b ∈ Q := Finset.mem_union.mp (hs (by simp))
  have hc : c ∈ P ∨ c ∈ Q := Finset.mem_union.mp (hs (by simp))
  have hcoe : (({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) = {a, b, c} := by simp
  rcases ha with haP | haQ <;> rcases hb with hbP | hbQ <;> rcases hc with hcP | hcQ
  · refine hP {a, b, c} ?_ hcard
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [hcoe]; exact not_collinear_of_two_in_high_one_in_low hPQ haP hbP hab hcQ
  · rw [hcoe]; intro hcol
    refine not_collinear_of_two_in_high_one_in_low hPQ haP hcP hac hbQ (hcol.subset ?_)
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
  · rw [hcoe]; intro hcol
    refine not_collinear_of_two_in_low_one_in_high hPQ hbQ hcQ hbc haP (hcol.subset ?_)
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
  · rw [hcoe]; intro hcol
    refine not_collinear_of_two_in_high_one_in_low hPQ hbP hcP hbc haQ (hcol.subset ?_)
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
  · rw [hcoe]; intro hcol
    refine not_collinear_of_two_in_low_one_in_high hPQ haQ hcQ hac hbP (hcol.subset ?_)
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
  · rw [hcoe]; exact not_collinear_of_two_in_low_one_in_high hPQ haQ hbQ hab hcP
  · refine hQ {a, b, c} ?_ hcard
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption

/-! ### Recursive definition and canonical construction of Horton sets -/

/-- `IsHortonSet n H` characterizes planar Horton sets of order `n`: `H₀` is any singleton `{p}`,
and `H_{n+1} = H₁ ∪ (H₁ + (ε, K))` where `H₁` is a Horton set of order `n`, `ε > 0` is strictly
smaller than every $x$-coordinate gap in `H₁`, and `H₁` lies deep below `H₁ + (ε, K)`. -/
inductive IsHortonSet : ℕ → Finset (EuclideanSpace ℝ (Fin 2)) → Prop
  | zero (p : EuclideanSpace ℝ (Fin 2)) : IsHortonSet 0 {p}
  | succ {n : ℕ} {H₁ : Finset (EuclideanSpace ℝ (Fin 2))} {ε K : ℝ}
      (hH₁ : IsHortonSet n H₁)
      (hε_pos : 0 < ε)
      (hε_lt : ∀ p ∈ H₁, ∀ q ∈ H₁, xCoord p < xCoord q → xCoord p + ε < xCoord q)
      (hDeep : IsDeepBelow H₁ (H₁.image (fun p ↦ p + mkPoint2 ε K))) :
      IsHortonSet (n + 1) (H₁ ∪ H₁.image (fun p ↦ p + mkPoint2 ε K))

theorem isHortonSet_zero_iff {H : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsHortonSet 0 H ↔ ∃ p : EuclideanSpace ℝ (Fin 2), H = {p} := by
  constructor
  · rintro ⟨p⟩
    exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩
    exact IsHortonSet.zero p

theorem isHortonSet_succ_iff {n : ℕ} {H : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsHortonSet (n + 1) H ↔
      ∃ (H₁ : Finset (EuclideanSpace ℝ (Fin 2))) (ε K : ℝ),
        IsHortonSet n H₁ ∧ 0 < ε ∧
        (∀ p ∈ H₁, ∀ q ∈ H₁, xCoord p < xCoord q → xCoord p + ε < xCoord q) ∧
        IsDeepBelow H₁ (H₁.image (fun p ↦ p + mkPoint2 ε K)) ∧
        H = H₁ ∪ H₁.image (fun p ↦ p + mkPoint2 ε K) := by
  constructor
  · intro h
    cases h with
    | succ hH₁ hε_pos hε_lt hDeep =>
      exact ⟨_, _, _, hH₁, hε_pos, hε_lt, hDeep, rfl⟩
  · rintro ⟨H₁, ε, K, hH₁, hε_pos, hε_lt, hDeep, rfl⟩
    exact IsHortonSet.succ hH₁ hε_pos hε_lt hDeep

/-- Disjointness of the lower and upper halves in a Horton-set step. -/
theorem disjoint_horton_halves {H₁ : Finset (EuclideanSpace ℝ (Fin 2))} {ε K : ℝ}
    (hε_pos : 0 < ε)
    (hε_lt : ∀ p ∈ H₁, ∀ q ∈ H₁, xCoord p < xCoord q → xCoord p + ε < xCoord q) :
    Disjoint H₁ (H₁.image (fun p ↦ p + mkPoint2 ε K)) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rcases Finset.mem_image.mp hu₂ with ⟨p, hp, rfl⟩
  have hlt : xCoord p < xCoord (p + mkPoint2 ε K) := by
    simp only [xCoord_add, xCoord_mkPoint2]; linarith
  have hgt := hε_lt p hp (p + mkPoint2 ε K) hu₁ hlt
  simp only [xCoord_add, xCoord_mkPoint2] at hgt
  linarith

/-- Every Horton set has pairwise distinct $x$-coordinates. -/
theorem IsHortonSet.hasDistinctXCoords {n : ℕ} {H : Finset (EuclideanSpace ℝ (Fin 2))}
    (hH : IsHortonSet n H) : HasDistinctXCoords H := by
  induction hH with
  | zero p => exact hasDistinctXCoords_singleton p
  | @succ n H₁ ε K _ _ hε_lt _ ih =>
    rw [hasDistinctXCoords_iff]
    intro u hu v hv huv
    rcases Finset.mem_union.mp hu with hu₁ | hu₂ <;>
      rcases Finset.mem_union.mp hv with hv₁ | hv₂
    · exact hasDistinctXCoords_iff.mp ih u hu₁ v hv₁ huv
    · rcases Finset.mem_image.mp hv₂ with ⟨q, hq, rfl⟩
      simp only [xCoord_add, xCoord_mkPoint2] at huv
      linarith [hε_lt q hq u hu₁ (by linarith)]
    · rcases Finset.mem_image.mp hu₂ with ⟨p, hp, rfl⟩
      simp only [xCoord_add, xCoord_mkPoint2] at huv
      linarith [hε_lt p hp v hv₁ (by linarith)]
    · exact hasDistinctXCoords_iff.mp (ih.image_add (mkPoint2 ε K)) u hu₂ v hv₂ huv

/-- Every Horton set of order `n` has cardinality `2 ^ n`. -/
theorem IsHortonSet.card_eq {n : ℕ} {H : Finset (EuclideanSpace ℝ (Fin 2))}
    (hH : IsHortonSet n H) : H.card = 2 ^ n := by
  induction hH with
  | zero p => simp
  | @succ n H₁ ε K _ hε_pos hε_lt _ ih =>
    rw [Finset.card_union_of_disjoint (disjoint_horton_halves (K := K) hε_pos hε_lt),
      Finset.card_image_of_injective _ (add_left_injective (mkPoint2 ε K)), ih]
    ring

/-- Every Horton set is nonempty. -/
theorem IsHortonSet.nonempty {n : ℕ} {H : Finset (EuclideanSpace ℝ (Fin 2))}
    (hH : IsHortonSet n H) : H.Nonempty := by
  rw [← Finset.card_pos, hH.card_eq]
  positivity

/-- Translating a Horton set by any vector preserves `IsHortonSet`. -/
theorem IsHortonSet.translate {n : ℕ} {H : Finset (EuclideanSpace ℝ (Fin 2))}
    (hH : IsHortonSet n H) (v : EuclideanSpace ℝ (Fin 2)) :
    IsHortonSet n (H.image (· + v)) := by
  induction hH with
  | zero p => simpa using IsHortonSet.zero (p + v)
  | @succ n H₁ ε K _ hε_pos hε_lt hDeep ih =>
    have himg :
        (H₁.image (· + v)).image (fun p ↦ p + mkPoint2 ε K) =
          (H₁.image (fun p ↦ p + mkPoint2 ε K)).image (· + v) := by
      ext z; simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x + mkPoint2 ε K, ⟨x, hx, rfl⟩, by abel⟩
      · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x + v, ⟨x, hx, rfl⟩, by abel⟩
    rw [Finset.image_union, ← himg]
    refine IsHortonSet.succ ih hε_pos (fun p' hp' q' hq' hlt ↦ ?_) (himg ▸ hDeep.translate v)
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
    simp only [xCoord_add] at hlt ⊢
    linarith [hε_lt p hp q hq (by linarith)]

/-- No three points of a Horton set are collinear. -/
theorem IsHortonSet.no_three_collinear {n : ℕ} {H : Finset (EuclideanSpace ℝ (Fin 2))}
    (hH : IsHortonSet n H) :
    ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      s ⊆ H → s.card = 3 → ¬ Collinear ℝ (s : Set (EuclideanSpace ℝ (Fin 2))) := by
  induction n generalizing H with
  | zero =>
    rcases isHortonSet_zero_iff.mp hH with ⟨p, rfl⟩
    intro s hs hcard
    have hle := Finset.card_le_card hs
    simp only [Finset.card_singleton] at hle; omega
  | succ n ih =>
    cases hH with
    | @succ _ H₁ ε K hH₁ _ _ hDeep =>
      intro s hs hcard
      refine IsHighAbove.no_three_collinear_union hDeep
        (ih (hH₁.translate (mkPoint2 ε K))) (ih hH₁) s ?_ hcard
      simpa [Finset.union_comm] using hs

/-- No Horton set contains a collinear 3-point subset (`¬ HasCollinearSubset 3 H`). -/
theorem IsHortonSet.not_hasCollinearSubset_three {n : ℕ}
    {H : Finset (EuclideanSpace ℝ (Fin 2))} (hH : IsHortonSet n H) :
    ¬ HasCollinearSubset 3 H := by
  rw [hasCollinearSubset_iff]
  rintro ⟨L, hLH, hcard, hcol⟩
  exact hH.no_three_collinear L hLH hcard hcol

/-- Every subset of size at most `3` of a Horton set is affinely independent over `ℝ`. -/
theorem IsHortonSet.affineIndependent_of_card_le_three
    {n : ℕ} {H s : Finset (EuclideanSpace ℝ (Fin 2))}
    (hH : IsHortonSet n H) (hsH : s ⊆ H) (hscard : s.card ≤ 3) :
    AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 2)) := by
  have hcases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [Finset.card_eq_zero] at h0; subst h0
    exact affineIndependent_of_subsingleton ℝ _
  · rcases Finset.card_eq_one.mp h1 with ⟨_, rfl⟩; exact affineIndependent_of_subsingleton ℝ _
  · let e : Fin 2 ≃ s := (s.equivFinOfCardEq h2).symm
    rw [← affineIndependent_equiv e]
    have hne : ((e 0 : s) : EuclideanSpace ℝ (Fin 2)) ≠ (e 1 : s) :=
      fun heq ↦ Fin.zero_ne_one (e.injective (Subtype.ext heq))
    have hfun : (((↑) : s → EuclideanSpace ℝ (Fin 2)) ∘ e) =
        ![(e 0 : EuclideanSpace ℝ (Fin 2)), (e 1 : _)] := by ext i; fin_cases i <;> rfl
    rw [hfun]; exact affineIndependent_of_ne ℝ hne
  · let e : Fin 3 ≃ s := (s.equivFinOfCardEq h3).symm
    rw [← affineIndependent_equiv e, affineIndependent_iff_not_collinear]
    have hrange : Set.range (((↑) : s → EuclideanSpace ℝ (Fin 2)) ∘ e) =
        (s : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hrange]; exact hH.no_three_collinear s hsH h3

private noncomputable def hortonEps (H : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  let diffs := H.offDiag.image (fun pq ↦ |xCoord pq.1 - xCoord pq.2|)
  if h : diffs.Nonempty then diffs.min' h / 2 else 1

private lemma hortonEps_pos {H : Finset (EuclideanSpace ℝ (Fin 2))}
    (hX : HasDistinctXCoords H) : 0 < hortonEps H := by
  unfold hortonEps; dsimp only; split_ifs with h
  · rcases Finset.mem_image.mp (Finset.min'_mem _ h) with ⟨⟨p, q⟩, hpq, heq⟩
    rcases Finset.mem_offDiag.mp hpq with ⟨hp, hq, hne⟩
    have habs : 0 < |xCoord p - xCoord q| :=
      abs_pos.mpr (sub_ne_zero.mpr (hX.xCoord_ne_of_ne hp hq hne))
    linarith
  · norm_num

private lemma hortonEps_lt_gap {H : Finset (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ H) (hq : q ∈ H) (hlt : xCoord p < xCoord q) :
    xCoord p + hortonEps H < xCoord q := by
  have hne : p ≠ q := fun heq ↦ hlt.ne (congrArg xCoord heq)
  have hoff : (p, q) ∈ H.offDiag := Finset.mem_offDiag.mpr ⟨hp, hq, hne⟩
  have hmem : |xCoord p - xCoord q| ∈
      H.offDiag.image (fun pq ↦ |xCoord pq.1 - xCoord pq.2|) :=
    Finset.mem_image_of_mem _ hoff
  have habs : |xCoord p - xCoord q| = xCoord q - xCoord p := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
  unfold hortonEps; dsimp only; split_ifs with h
  · linarith [Finset.min'_le _ _ hmem]
  · exact False.elim (h ⟨_, hmem⟩)

private noncomputable def hortonShiftBound
    (ε : ℝ) (uvw : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (yCoord uvw.2 - lineHeight uvw.1.1 uvw.1.2 (xCoord uvw.2 - ε))
    (lineHeight uvw.1.1 uvw.1.2 (xCoord uvw.2 + ε) - yCoord uvw.2)

private noncomputable def hortonShiftY (H : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) : ℝ :=
  let vals := (H.offDiag ×ˢ H).image (hortonShiftBound ε)
  if h : vals.Nonempty then vals.max' h + 1 else 0

private lemma lt_hortonShiftY_of_mem {H : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ}
    {p₁ p₂ q : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ H) (hp₂ : p₂ ∈ H) (hne : p₁ ≠ p₂) (hq : q ∈ H) :
    hortonShiftBound ε ((p₁, p₂), q) < hortonShiftY H ε := by
  have hmem : hortonShiftBound ε ((p₁, p₂), q) ∈
      (H.offDiag ×ˢ H).image (hortonShiftBound ε) :=
    Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨Finset.mem_offDiag.mpr ⟨hp₁, hp₂, hne⟩, hq⟩)
  unfold hortonShiftY; dsimp only; split_ifs with h
  · linarith [Finset.le_max' _ _ hmem]
  · exact False.elim (h ⟨_, hmem⟩)

private lemma isDeepBelow_hortonShiftY {H : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ}
    (hX : HasDistinctXCoords H) :
    IsDeepBelow H (H.image (fun p ↦ p + mkPoint2 ε (hortonShiftY H ε))) := by
  set K := hortonShiftY H ε
  refine ⟨hX.image_add (mkPoint2 ε K), hX, ?_, ?_⟩
  · intro p₁' hp₁' p₂' hp₂' hne' q hq
    rcases Finset.mem_image.mp hp₁' with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hp₂' with ⟨p₂, hp₂, rfl⟩
    have hne : p₁ ≠ p₂ := fun heq ↦ hne' (congrArg (· + mkPoint2 ε K) heq)
    have hltK := lt_hortonShiftY_of_mem (ε := ε) hp₁ hp₂ hne hq
    have hle_left :
        yCoord q - lineHeight p₁ p₂ (xCoord q - ε) ≤ hortonShiftBound ε ((p₁, p₂), q) :=
      le_max_left _ _
    have htr := lineHeight_translate p₁ p₂ (mkPoint2 ε K) (xCoord q - ε)
    simp only [xCoord_mkPoint2, yCoord_mkPoint2, sub_add_cancel] at htr
    linarith
  · intro q₁ hq₁ q₂ hq₂ hne p' hp'
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    have hltK := lt_hortonShiftY_of_mem (ε := ε) hq₁ hq₂ hne hp
    have hle_right :
        lineHeight q₁ q₂ (xCoord p + ε) - yCoord p ≤ hortonShiftBound ε ((q₁, q₂), p) :=
      le_max_right _ _
    simp only [xCoord_add, xCoord_mkPoint2, yCoord_add, yCoord_mkPoint2]
    linarith

private noncomputable def hortonStep
    (H : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  H ∪ H.image (fun p ↦ p + mkPoint2 (hortonEps H) (hortonShiftY H (hortonEps H)))

private lemma isHortonSet_hortonStep {n : ℕ} {H : Finset (EuclideanSpace ℝ (Fin 2))}
    (hH : IsHortonSet n H) : IsHortonSet (n + 1) (hortonStep H) := by
  have hX : HasDistinctXCoords H := hH.hasDistinctXCoords
  exact IsHortonSet.succ hH (hortonEps_pos hX)
    (fun _ hp _ hq hlt ↦ hortonEps_lt_gap hp hq hlt) (isDeepBelow_hortonShiftY hX)

/-- Explicit canonical family of planar Horton sets `hortonSet n` starting from `{0}` at
`n = 0`. -/
noncomputable def hortonSet : ℕ → Finset (EuclideanSpace ℝ (Fin 2))
  | 0 => {0}
  | n + 1 => hortonStep (hortonSet n)

@[simp] theorem hortonSet_zero : hortonSet 0 = {0} := by rfl

/-- For every `n : ℕ`, `hortonSet n` is a Horton set of order `n`. -/
theorem isHortonSet_hortonSet (n : ℕ) : IsHortonSet n (hortonSet n) := by
  induction n with
  | zero => exact IsHortonSet.zero 0
  | succ _ ih => exact isHortonSet_hortonStep ih

/-- `hortonSet n` has cardinality `2 ^ n`. -/
@[simp]
theorem hortonSet_card (n : ℕ) : (hortonSet n).card = 2 ^ n :=
  (isHortonSet_hortonSet n).card_eq

/-- `hortonSet n` has pairwise distinct $x$-coordinates. -/
theorem hortonSet_hasDistinctXCoords (n : ℕ) : HasDistinctXCoords (hortonSet n) :=
  (isHortonSet_hortonSet n).hasDistinctXCoords

/-- `hortonSet n` contains no three collinear points. -/
theorem hortonSet_not_hasCollinearSubset_three (n : ℕ) :
    ¬ HasCollinearSubset 3 (hortonSet n) :=
  (isHortonSet_hortonSet n).not_hasCollinearSubset_three

end EuclideanGeometry
