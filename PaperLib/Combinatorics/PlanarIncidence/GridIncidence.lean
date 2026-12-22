module

public import PaperLib.Combinatorics.PlanarIncidence.SzemerediTrotter
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Extremal Grid Configurations for Planar Point–Line Incidences

This module constructs explicit integer-grid point–line configurations in
`EuclideanSpace ℝ (Fin 2)` using `AffineSubspace.innerEqLine` and proves the exact grid incidence
formula together with the sharpness of the `4 / 3` exponent in the Szemerédi–Trotter point–line
incidence theorem under standard Lean axioms.

## Main declarations

- **Planar integer-grid point and line constructors**:
  - `AffineSubspace.gridPoint`, `AffineSubspace.gridPoint_def`,
    `AffineSubspace.gridPoint_apply_zero`, `AffineSubspace.gridPoint_apply_one`,
    `AffineSubspace.gridPoint_injective`, `AffineSubspace.gridPoint_eq_iff`: canonical planar
    integer lattice point `(x, y) ∈ EuclideanSpace ℝ (Fin 2)`.
  - `AffineSubspace.gridNormal`, `AffineSubspace.gridNormal_def`,
    `AffineSubspace.gridNormal_apply_zero`, `AffineSubspace.gridNormal_apply_one`,
    `AffineSubspace.gridNormal_ne_zero`: slope normal `(-a, 1) ∈ EuclideanSpace ℝ (Fin 2)`.
  - `AffineSubspace.gridLine`, `AffineSubspace.gridLine_def`,
    `AffineSubspace.mem_gridLine_iff`, `AffineSubspace.gridPoint_mem_gridLine_iff`,
    `AffineSubspace.gridLine_nonempty`, `AffineSubspace.finrank_direction_gridLine`,
    `AffineSubspace.gridLine_injective`, `AffineSubspace.gridLine_eq_iff`: canonical
    slope–intercept affine line `{(u, v) | v - a u = b}` as an `AffineSubspace.innerEqLine`.
  - `AffineSubspace.rectGridPoints`, `AffineSubspace.rectGridPoints_def`,
    `AffineSubspace.mem_rectGridPoints_iff`, `AffineSubspace.card_rectGridPoints`,
    `AffineSubspace.rectGridPoints_zero_left`, `AffineSubspace.rectGridPoints_zero_right`: finite
    rectangular point grid `{0, …, A - 1} × {0, …, 2 A B - 1}` of cardinality `2 A² B`.
  - `AffineSubspace.slopeGridLines`, `AffineSubspace.slopeGridLines_def`,
    `AffineSubspace.mem_slopeGridLines_iff`, `AffineSubspace.card_slopeGridLines`,
    `AffineSubspace.finrank_direction_of_mem_slopeGridLines`,
    `AffineSubspace.slopeGridLines_zero_left`, `AffineSubspace.slopeGridLines_zero_right`:
    finite slope–intercept line family of `1`-dimensional affine lines with slopes `{0, …, B - 1}`
    and intercepts `{0, …, A B - 1}` of cardinality `A B²`.
- **Exact grid incidence formula**:
  - `AffineSubspace.filter_mem_gridLine_rectGridPoints`,
    `AffineSubspace.card_filter_mem_gridLine_rectGridPoints`,
    `AffineSubspace.pointLineIncidences_rectGridPoints_slopeGridLines`,
    `AffineSubspace.pointLineIncidences_rectGridPoints_slopeGridLines_diag`: exact per-line
    intersection set of size `A` and exact total incidence count `I(P_{A, B}, L_{A, B}) = A² B²`
    (in particular `I(P_{A, A}, L_{A, A}) = A⁴` with `#P_{A, A} = 2 A³` and `#L_{A, A} = A³`).
- **Sharpness of the Szemerédi–Trotter `4 / 3` exponent and concrete witnesses**:
  - `AffineSubspace.exists_szemerediTrotter_extremal_eq`,
    `AffineSubspace.exists_szemerediTrotter_extremal`: for every `m ≥ 1`, explicit `P` and `L` of
    `1`-dimensional affine lines in `EuclideanSpace ℝ (Fin 2)` with `#P = m`, `#L = m` (hence
    `#P ≤ m` and `#L ≤ m`), and `I(P, L) ≥ (1 / 8) * m ^ (4 / 3 : ℝ)`.
  - `AffineSubspace.pointLineIncidences_rectGridPoints_two_two`,
    `AffineSubspace.pointLineIncidences_rectGridPoints_two_one`,
    `AffineSubspace.exists_rectGrid_pointLineIncidences_witness`: concrete finite grid witnesses.

## References

* Zhihan Jin, István Tomon, *Ramsey numbers of semi-algebraic and semi-linear hypergraphs*,
  arXiv:2208.01010 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace AffineSubspace

/-! ### 1. Planar Integer-Grid Points and Slope–Intercept Affine Lines -/

section GridConstructors

/-- Planar lattice point `(x, y) ∈ EuclideanSpace ℝ (Fin 2)` associated with `(x, y) ∈ ℤ × ℤ`. -/
noncomputable def gridPoint (x y : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(x : ℝ), (y : ℝ)]

/-- Definitional expansion of `AffineSubspace.gridPoint`. -/
theorem gridPoint_def (x y : ℤ) :
    gridPoint x y = WithLp.toLp 2 ![(x : ℝ), (y : ℝ)] := rfl

/-- First coordinate of `AffineSubspace.gridPoint x y`. -/
@[simp, grind =]
theorem gridPoint_apply_zero (x y : ℤ) : gridPoint x y 0 = (x : ℝ) := rfl

/-- Second coordinate of `AffineSubspace.gridPoint x y`. -/
@[simp, grind =]
theorem gridPoint_apply_one (x y : ℤ) : gridPoint x y 1 = (y : ℝ) := rfl

/-- The assignment `(x, y) ↦ gridPoint x y` from `ℤ × ℤ` into `EuclideanSpace ℝ (Fin 2)` is
injective. -/
theorem gridPoint_injective : Function.Injective (fun p : ℤ × ℤ ↦ gridPoint p.1 p.2) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have hx : (x₁ : ℝ) = (x₂ : ℝ) := by
    simpa only [gridPoint_apply_zero] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have hy : (y₁ : ℝ) = (y₂ : ℝ) := by
    simpa only [gridPoint_apply_one] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  exact Prod.ext (Int.cast_injective hx) (Int.cast_injective hy)

/-- Equality characterization for `AffineSubspace.gridPoint`. -/
@[simp, grind =]
theorem gridPoint_eq_iff {x₁ y₁ x₂ y₂ : ℤ} :
    gridPoint x₁ y₁ = gridPoint x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    have hinj := @gridPoint_injective (x₁, y₁) (x₂, y₂) h
    exact ⟨congr_arg Prod.fst hinj, congr_arg Prod.snd hinj⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The normal vector `(-a, 1) ∈ EuclideanSpace ℝ (Fin 2)` of a line with integer slope `a`. -/
noncomputable def gridNormal (a : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(a : ℝ), (1 : ℝ)]

/-- Definitional expansion of `AffineSubspace.gridNormal`. -/
theorem gridNormal_def (a : ℤ) :
    gridNormal a = WithLp.toLp 2 ![-(a : ℝ), (1 : ℝ)] := rfl

/-- First coordinate of `AffineSubspace.gridNormal a`. -/
@[simp, grind =]
theorem gridNormal_apply_zero (a : ℤ) : gridNormal a 0 = -(a : ℝ) := rfl

/-- Second coordinate of `AffineSubspace.gridNormal a`. -/
@[simp, grind =]
theorem gridNormal_apply_one (a : ℤ) : gridNormal a 1 = 1 := rfl

/-- Every slope normal `AffineSubspace.gridNormal a` is nonzero as its second coordinate is `1`. -/
theorem gridNormal_ne_zero (a : ℤ) : gridNormal a ≠ 0 := by
  intro h
  have h1 : (1 : ℝ) = 0 := by
    simpa only [gridNormal_apply_one, PiLp.zero_apply] using
      congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  exact one_ne_zero h1

/-- The slope–intercept affine line `ℓ_{a, b} = {(u, v) ∈ ℝ² | v - a u = b}` in
`EuclideanSpace ℝ (Fin 2)`, realized as `AffineSubspace.innerEqLine (gridNormal a) b`. -/
noncomputable def gridLine (a b : ℤ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  innerEqLine (gridNormal a) (b : ℝ)

/-- Definitional expansion of `AffineSubspace.gridLine`. -/
theorem gridLine_def (a b : ℤ) :
    gridLine a b = innerEqLine (gridNormal a) (b : ℝ) := rfl

/-- Membership characterization for `AffineSubspace.gridLine a b`: a vector `v ∈ ℝ²` lies on
`gridLine a b` if and only if `v 1 - a * v 0 = b`. -/
@[simp, grind =]
theorem mem_gridLine_iff {a b : ℤ} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ gridLine a b ↔ v 1 - (a : ℝ) * v 0 = (b : ℝ) := by
  rw [gridLine_def, mem_innerEqLine_iff, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]
  simp only [Pi.star_apply, RCLike.star_def, conj_trivial]
  change v 0 * -(a : ℝ) + v 1 * 1 = (b : ℝ) ↔ v 1 - (a : ℝ) * v 0 = (b : ℝ)
  constructor <;> intro h <;> linarith

/-- Membership of a lattice point `gridPoint x y` on `gridLine a b` reduces to `y - a * x = b` in
`ℤ`. -/
theorem gridPoint_mem_gridLine_iff {x y a b : ℤ} :
    gridPoint x y ∈ gridLine a b ↔ y - a * x = b := by
  rw [mem_gridLine_iff, gridPoint_apply_zero, gridPoint_apply_one]
  exact_mod_cast Iff.rfl

/-- Every slope–intercept line `AffineSubspace.gridLine a b` is nonempty. -/
theorem gridLine_nonempty (a b : ℤ) :
    (gridLine a b : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
  rw [gridLine_def]
  exact innerEqLine_nonempty (gridNormal_ne_zero a) (b : ℝ)

/-- Every slope–intercept line `AffineSubspace.gridLine a b` has `1`-dimensional direction. -/
@[simp]
theorem finrank_direction_gridLine (a b : ℤ) :
    Module.finrank ℝ (gridLine a b).direction = 1 := by
  rw [gridLine_def]
  exact finrank_direction_innerEqLine (gridNormal_ne_zero a) (b : ℝ)

/-- Distinct integer slope–intercept pairs `(a, b) ∈ ℤ × ℤ` determine distinct affine lines
`AffineSubspace.gridLine a b`. -/
theorem gridLine_injective : Function.Injective (fun p : ℤ × ℤ ↦ gridLine p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h' : gridLine a₁ b₁ = gridLine a₂ b₂ := h
  have hp0 : gridPoint 0 b₁ ∈ gridLine a₂ b₂ := by
    have hmem : gridPoint 0 b₁ ∈ gridLine a₁ b₁ := by
      rw [gridPoint_mem_gridLine_iff]
      ring
    exact h' ▸ hmem
  have hb : b₁ = b₂ := by
    rw [gridPoint_mem_gridLine_iff] at hp0
    linarith
  subst hb
  have hp1 : gridPoint 1 (a₁ + b₁) ∈ gridLine a₂ b₁ := by
    have hmem : gridPoint 1 (a₁ + b₁) ∈ gridLine a₁ b₁ := by
      rw [gridPoint_mem_gridLine_iff]
      ring
    exact h' ▸ hmem
  have ha : a₁ = a₂ := by
    rw [gridPoint_mem_gridLine_iff] at hp1
    linarith
  exact Prod.ext ha rfl

/-- Equality characterization for `AffineSubspace.gridLine`. -/
@[simp, grind =]
theorem gridLine_eq_iff {a₁ b₁ a₂ b₂ : ℤ} :
    gridLine a₁ b₁ = gridLine a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    have hinj := @gridLine_injective (a₁, b₁) (a₂, b₂) h
    exact ⟨congr_arg Prod.fst hinj, congr_arg Prod.snd hinj⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end GridConstructors

/-! ### 2. Finite Rectangular Point Grids and Slope–Intercept Line Families -/

section GridFamilies

/-- The finite rectangular integer point grid
`P_{A, B} = {(x, y) ∈ ℝ² | x ∈ {0, …, A - 1}, y ∈ {0, …, 2 A B - 1}}`. -/
noncomputable def rectGridPoints (A B : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  ((Finset.range A ×ˢ Finset.range (2 * A * B)).map
    ⟨fun p : ℕ × ℕ ↦ gridPoint (p.1 : ℤ) (p.2 : ℤ), by
      rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      rw [gridPoint_eq_iff] at h
      exact Prod.ext (Nat.cast_injective h.1) (Nat.cast_injective h.2)⟩)

/-- Definitional expansion of `AffineSubspace.rectGridPoints`. -/
theorem rectGridPoints_def (A B : ℕ) :
    rectGridPoints A B =
      ((Finset.range A ×ˢ Finset.range (2 * A * B)).map
        ⟨fun p : ℕ × ℕ ↦ gridPoint (p.1 : ℤ) (p.2 : ℤ), by
          rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
          rw [gridPoint_eq_iff] at h
          exact Prod.ext (Nat.cast_injective h.1) (Nat.cast_injective h.2)⟩) := rfl

/-- Membership characterization for `AffineSubspace.rectGridPoints A B`. -/
@[simp, grind =]
theorem mem_rectGridPoints_iff {A B : ℕ} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ rectGridPoints A B ↔
      ∃ x < A, ∃ y < 2 * A * B, gridPoint (x : ℤ) (y : ℤ) = v := by
  rw [rectGridPoints_def, Finset.mem_map]
  constructor
  · rintro ⟨⟨x, y⟩, hmem, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmem
    exact ⟨x, hmem.1, y, hmem.2, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨(x, y), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx, Finset.mem_range.mpr hy⟩, rfl⟩

/-- Exact cardinality `#(rectGridPoints A B) = 2 * A ^ 2 * B` of the rectangular integer point
grid. -/
@[simp, grind =]
theorem card_rectGridPoints (A B : ℕ) :
    (rectGridPoints A B).card = 2 * A ^ 2 * B := by
  rw [rectGridPoints_def, Finset.card_map, Finset.card_product, Finset.card_range,
    Finset.card_range]
  ring

/-- Degenerate point grid when `A = 0`. -/
@[simp]
theorem rectGridPoints_zero_left (B : ℕ) : rectGridPoints 0 B = ∅ := by
  rw [← Finset.card_eq_zero, card_rectGridPoints]
  ring

/-- Degenerate point grid when `B = 0`. -/
@[simp]
theorem rectGridPoints_zero_right (A : ℕ) : rectGridPoints A 0 = ∅ := by
  rw [← Finset.card_eq_zero, card_rectGridPoints]
  ring

/-- The finite slope–intercept line family
`L_{A, B} = {gridLine a b | a ∈ {0, …, B - 1}, b ∈ {0, …, A B - 1}}`. -/
noncomputable def slopeGridLines (A B : ℕ) :
    Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  ((Finset.range B ×ˢ Finset.range (A * B)).map
    ⟨fun p : ℕ × ℕ ↦ gridLine (p.1 : ℤ) (p.2 : ℤ), by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      rw [gridLine_eq_iff] at h
      exact Prod.ext (Nat.cast_injective h.1) (Nat.cast_injective h.2)⟩)

/-- Definitional expansion of `AffineSubspace.slopeGridLines`. -/
theorem slopeGridLines_def (A B : ℕ) :
    slopeGridLines A B =
      ((Finset.range B ×ˢ Finset.range (A * B)).map
        ⟨fun p : ℕ × ℕ ↦ gridLine (p.1 : ℤ) (p.2 : ℤ), by
          rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
          rw [gridLine_eq_iff] at h
          exact Prod.ext (Nat.cast_injective h.1) (Nat.cast_injective h.2)⟩) := rfl

/-- Membership characterization for `AffineSubspace.slopeGridLines A B`. -/
@[simp, grind =]
theorem mem_slopeGridLines_iff {A B : ℕ} {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} :
    ℓ ∈ slopeGridLines A B ↔
      ∃ a < B, ∃ b < A * B, gridLine (a : ℤ) (b : ℤ) = ℓ := by
  rw [slopeGridLines_def, Finset.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hmem, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmem
    exact ⟨a, hmem.1, b, hmem.2, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩, rfl⟩

/-- Exact cardinality `#(slopeGridLines A B) = A * B ^ 2` of the slope–intercept line family. -/
@[simp, grind =]
theorem card_slopeGridLines (A B : ℕ) :
    (slopeGridLines A B).card = A * B ^ 2 := by
  rw [slopeGridLines_def, Finset.card_map, Finset.card_product, Finset.card_range,
    Finset.card_range]
  ring

/-- Every line belonging to `AffineSubspace.slopeGridLines A B` has `1`-dimensional direction. -/
theorem finrank_direction_of_mem_slopeGridLines {A B : ℕ}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hℓ : ℓ ∈ slopeGridLines A B) :
    Module.finrank ℝ ℓ.direction = 1 := by
  rcases mem_slopeGridLines_iff.mp hℓ with ⟨a, -, b, -, rfl⟩
  exact finrank_direction_gridLine (a : ℤ) (b : ℤ)

/-- Degenerate line family when `A = 0`. -/
@[simp]
theorem slopeGridLines_zero_left (B : ℕ) : slopeGridLines 0 B = ∅ := by
  rw [← Finset.card_eq_zero, card_slopeGridLines]
  ring

/-- Degenerate line family when `B = 0`. -/
@[simp]
theorem slopeGridLines_zero_right (A : ℕ) : slopeGridLines A 0 = ∅ := by
  rw [← Finset.card_eq_zero, card_slopeGridLines]
  ring

end GridFamilies

/-! ### 3. Exact Per-Line Intersection and Total Grid Incidence Formula -/

section ExactGridIncidences

/-- For every slope `a < B` and intercept `b < A * B`, the points of `rectGridPoints A B` lying
on `gridLine a b` are precisely `{gridPoint x (a * x + b) | x ∈ range A}`. -/
theorem filter_mem_gridLine_rectGridPoints {A B a b : ℕ} (ha : a < B) (hb : b < A * B)
    [DecidablePred fun p : EuclideanSpace ℝ (Fin 2) ↦ p ∈ gridLine (a : ℤ) (b : ℤ)] :
    (rectGridPoints A B).filter (fun p ↦ p ∈ gridLine (a : ℤ) (b : ℤ)) =
      (Finset.range A).image (fun x : ℕ ↦ gridPoint (x : ℤ) ((a * x + b : ℕ) : ℤ)) := by
  classical
  ext v
  simp only [Finset.mem_filter, mem_rectGridPoints_iff, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨x, hx, y, hy, rfl⟩, hline⟩
    rw [gridPoint_mem_gridLine_iff] at hline
    have hy_eq : y = a * x + b := by omega
    subst hy_eq
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hax : a * x < B * A := Nat.mul_lt_mul_of_lt_of_lt ha hx
    have hcomm : B * A = A * B := Nat.mul_comm B A
    have h2 : 2 * A * B = A * B + A * B := by ring
    have hy : a * x + b < 2 * A * B := by omega
    refine ⟨⟨x, hx, a * x + b, hy, rfl⟩, ?_⟩
    rw [gridPoint_mem_gridLine_iff]
    push_cast
    ring

/-- Every line `gridLine a b` with `a < B` and `b < A * B` contains exactly `A` points of
`rectGridPoints A B`. -/
theorem card_filter_mem_gridLine_rectGridPoints {A B a b : ℕ} (ha : a < B) (hb : b < A * B)
    [DecidablePred fun p : EuclideanSpace ℝ (Fin 2) ↦ p ∈ gridLine (a : ℤ) (b : ℤ)] :
    ((rectGridPoints A B).filter (fun p ↦ p ∈ gridLine (a : ℤ) (b : ℤ))).card = A := by
  classical
  rw [filter_mem_gridLine_rectGridPoints ha hb, Finset.card_image_of_injective, Finset.card_range]
  intro x₁ x₂ h
  rw [gridPoint_eq_iff] at h
  exact Nat.cast_injective h.1

/-- Exact point–line incidence count on the rectangular integer grid:
`pointLineIncidences (rectGridPoints A B) (slopeGridLines A B) = A ^ 2 * B ^ 2`. -/
@[simp, grind =]
theorem pointLineIncidences_rectGridPoints_slopeGridLines (A B : ℕ) :
    pointLineIncidences (rectGridPoints A B) (slopeGridLines A B) = A ^ 2 * B ^ 2 := by
  classical
  rw [pointLineIncidences_eq_sum_lines]
  have hcongr :
      ∑ ℓ ∈ slopeGridLines A B, ((rectGridPoints A B).filter (fun p ↦ p ∈ ℓ)).card =
        ∑ _ℓ ∈ slopeGridLines A B, A := by
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rcases mem_slopeGridLines_iff.mp hℓ with ⟨a, ha, b, hb, rfl⟩
    exact card_filter_mem_gridLine_rectGridPoints ha hb
  rw [hcongr, Finset.sum_const, card_slopeGridLines, smul_eq_mul]
  ring

/-- Balanced diagonal specialization `B = A`: `#(rectGridPoints A A) = 2 * A ^ 3`,
`#(slopeGridLines A A) = A ^ 3`, and
`pointLineIncidences (rectGridPoints A A) (slopeGridLines A A) = A ^ 4`. -/
theorem pointLineIncidences_rectGridPoints_slopeGridLines_diag (A : ℕ) :
    pointLineIncidences (rectGridPoints A A) (slopeGridLines A A) = A ^ 4 := by
  rw [pointLineIncidences_rectGridPoints_slopeGridLines]
  ring

end ExactGridIncidences

/-! ### 4. Sharpness of the Szemerédi–Trotter `4 / 3` Exponent -/

section ExtremalLowerBound

/-- Converting a cubic real inequality `x ^ 4 ≤ (8 * y) ^ 3` on nonnegative `x, y` to
`(1 / 8) * x ^ (4 / 3) ≤ y`. -/
private lemma one_eighth_mul_rpow_four_thirds_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hcube : x ^ 4 ≤ (8 * y) ^ 3) :
    (1 / 8 : ℝ) * x ^ ((4 : ℝ) / 3) ≤ y := by
  have h8y : 0 ≤ 8 * y := by positivity
  suffices h : x ^ ((4 : ℝ) / 3) ≤ 8 * y by linarith
  have hpow3 : (x ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) = x ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast (x ^ ((4 : ℝ) / 3)) 3, ← Real.rpow_mul hx]
    norm_num
  by_contra! hlt
  have hstrict : (8 * y) ^ (3 : ℕ) < (x ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) :=
    pow_lt_pow_left₀ hlt h8y (by decide)
  rw [hpow3] at hstrict
  linarith

/-- Padding helper: given `P₀` whose points all have nonnegative first coordinate and `#P₀ ≤ m`,
adding `m - #P₀` points `gridPoint (-(k + 1)) 0` produces a superset `P ⊇ P₀` of exact cardinality
`m`. -/
private noncomputable def padGridPoints (P₀ : Finset (EuclideanSpace ℝ (Fin 2))) (m : ℕ) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  by
    classical
    exact P₀ ∪ ((Finset.range (m - P₀.card)).map
      ⟨fun k : ℕ ↦ gridPoint (-((k : ℤ) + 1)) 0, by
        intro k₁ k₂ h
        rw [gridPoint_eq_iff] at h
        omega⟩)

private lemma subset_padGridPoints (P₀ : Finset (EuclideanSpace ℝ (Fin 2))) (m : ℕ) :
    P₀ ⊆ padGridPoints P₀ m := by
  classical
  exact Finset.subset_union_left

private lemma card_padGridPoints {P₀ : Finset (EuclideanSpace ℝ (Fin 2))} {m : ℕ}
    (hle : P₀.card ≤ m) (hnonneg : ∀ p ∈ P₀, 0 ≤ p 0) :
    (padGridPoints P₀ m).card = m := by
  classical
  rw [padGridPoints, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_range]
  · omega
  · rw [Finset.disjoint_left]
    intro p hp₀ hpad
    rw [Finset.mem_map] at hpad
    rcases hpad with ⟨k, -, rfl⟩
    have h0 : 0 ≤ gridPoint (-((k : ℤ) + 1)) 0 0 := hnonneg _ hp₀
    rw [gridPoint_apply_zero] at h0
    have hneg : ((-((k : ℤ) + 1) : ℤ) : ℝ) < 0 := by
      exact_mod_cast (by omega : -((k : ℤ) + 1) < 0)
    linarith

/-- Padding helper for lines: given `L₀` disjoint from `{gridLine 0 (-(k + 1)) | k ∈ ℕ}` with
`#L₀ ≤ m`, adding `m - #L₀` negative-intercept horizontal lines produces a superset `L ⊇ L₀` of
`1`-dimensional affine lines of exact cardinality `m`. -/
private noncomputable def padGridLines
    (L₀ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) (m : ℕ) :
    Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  by
    classical
    exact L₀ ∪ ((Finset.range (m - L₀.card)).map
      ⟨fun k : ℕ ↦ gridLine 0 (-((k : ℤ) + 1)), by
        intro k₁ k₂ h
        rw [gridLine_eq_iff] at h
        omega⟩)

private lemma subset_padGridLines
    (L₀ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) (m : ℕ) :
    L₀ ⊆ padGridLines L₀ m := by
  classical
  exact Finset.subset_union_left

private lemma finrank_direction_of_mem_padGridLines
    {L₀ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))} {m : ℕ}
    (hL₀ : ∀ ℓ ∈ L₀, Module.finrank ℝ ℓ.direction = 1)
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hℓ : ℓ ∈ padGridLines L₀ m) :
    Module.finrank ℝ ℓ.direction = 1 := by
  classical
  rw [padGridLines, Finset.mem_union] at hℓ
  rcases hℓ with hℓ₀ | hpad
  · exact hL₀ ℓ hℓ₀
  · rw [Finset.mem_map] at hpad
    rcases hpad with ⟨k, -, rfl⟩
    exact finrank_direction_gridLine 0 (-((k : ℤ) + 1))

private lemma card_padGridLines
    {L₀ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))} {m : ℕ}
    (hle : L₀.card ≤ m) (hdisj : ∀ k : ℕ, gridLine 0 (-((k : ℤ) + 1)) ∉ L₀) :
    (padGridLines L₀ m).card = m := by
  classical
  rw [padGridLines, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_range]
  · omega
  · rw [Finset.disjoint_right]
    intro ℓ hpad hℓ₀
    rw [Finset.mem_map] at hpad
    rcases hpad with ⟨k, -, rfl⟩
    exact hdisj k hℓ₀

/-- Small-`m` case (`1 ≤ m < 54`): `m` collinear lattice points on `gridLine 0 0` together with
`m - 1` parallel horizontal lines achieve `#P = m`, `#L = m`, and `I(P, L) ≥ m ≥ (1/8) m^{4/3}`. -/
private lemma exists_extremal_lt_54 {m : ℕ} (hm_pos : 1 ≤ m) (hm_lt : m < 54) :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2)))
      (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
      (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) ∧
      P.card = m ∧ L.card = m ∧
      (1 / 8 : ℝ) * (m : ℝ) ^ ((4 : ℝ) / 3) ≤ (pointLineIncidences P L : ℝ) := by
  classical
  let P : Finset (EuclideanSpace ℝ (Fin 2)) :=
    (Finset.range m).map ⟨fun x : ℕ ↦ gridPoint (x : ℤ) 0, by
      intro x₁ x₂ h
      rw [gridPoint_eq_iff] at h
      exact Nat.cast_injective h.1⟩
  let L₀ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := {gridLine 0 0}
  let L := padGridLines L₀ m
  have hP_card : P.card = m := by
    simp only [P, Finset.card_map, Finset.card_range]
  have hL₀_card : L₀.card ≤ m := by
    simpa only [L₀, Finset.card_singleton] using hm_pos
  have hL_card : L.card = m := by
    refine card_padGridLines hL₀_card fun k hk ↦ ?_
    simp only [L₀, Finset.mem_singleton, gridLine_eq_iff] at hk
    omega
  have hL_dim : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1 :=
    fun ℓ hℓ ↦ finrank_direction_of_mem_padGridLines (fun ℓ₀ hℓ₀ ↦ by
      simp only [L₀, Finset.mem_singleton] at hℓ₀
      subst hℓ₀
      exact finrank_direction_gridLine 0 0) hℓ
  have hinc : m ≤ pointLineIncidences P L := by
    have hsub : L₀ ⊆ L := subset_padGridLines L₀ m
    have hm1 : pointLineIncidences P L₀ ≤ pointLineIncidences P L :=
      pointLineIncidences_mono Finset.Subset.rfl hsub
    have hm0 : pointLineIncidences P L₀ = m := by
      change pointLineIncidences P {gridLine 0 0} = m
      rw [pointLineIncidences_singleton_right]
      have hfilt : P.filter (fun p ↦ p ∈ gridLine 0 0) = P := by
        rw [Finset.filter_eq_self]
        intro p hp
        simp only [P, Finset.mem_map, Finset.mem_range] at hp
        rcases hp with ⟨x, -, rfl⟩
        change gridPoint (x : ℤ) 0 ∈ gridLine 0 0
        rw [gridPoint_mem_gridLine_iff]
        ring
      rw [hfilt, hP_card]
    omega
  refine ⟨P, L, hL_dim, hP_card, hL_card, ?_⟩
  have hcube : (m : ℝ) ^ 4 ≤ (8 * (pointLineIncidences P L : ℝ)) ^ 3 := by
    have hnat : m ^ 4 ≤ (8 * pointLineIncidences P L) ^ 3 := by
      have hm_le_512 : m ≤ 512 := by omega
      calc m ^ 4 = m * m ^ 3 := by ring
        _ ≤ 512 * m ^ 3 := Nat.mul_le_mul_right _ hm_le_512
        _ = (8 * m) ^ 3 := by ring
        _ ≤ (8 * pointLineIncidences P L) ^ 3 :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 hinc) 3
    exact_mod_cast hnat
  exact one_eighth_mul_rpow_four_thirds_le (Nat.cast_nonneg m)
    (Nat.cast_nonneg _) hcube

/-- Existence of the maximal integer scale `A ≥ 3` satisfying `2 * A ^ 3 ≤ m` when `m ≥ 54`. -/
private lemma exists_scale_ge_three {m : ℕ} (hm : 54 ≤ m) :
    ∃ A : ℕ, 3 ≤ A ∧ 2 * A ^ 3 ≤ m ∧ m < 2 * (A + 1) ^ 3 := by
  let S := (Finset.range (m + 1)).filter (fun A : ℕ ↦ 2 * A ^ 3 ≤ m)
  have h3_mem : 3 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    omega
  let A := S.max' ⟨3, h3_mem⟩
  have hA_mem : A ∈ S := Finset.max'_mem S ⟨3, h3_mem⟩
  have h3_le : 3 ≤ A := Finset.le_max' S 3 h3_mem
  have hA_le : 2 * A ^ 3 ≤ m := (Finset.mem_filter.mp hA_mem).2
  have hA_succ_not : A + 1 ∉ S := fun hmem ↦ by
    have hle := Finset.le_max' S (A + 1) hmem
    omega
  have hlt : m < 2 * (A + 1) ^ 3 := by
    by_contra! hle
    apply hA_succ_not
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hle⟩
    have hpow : A + 1 ≤ (A + 1) ^ 3 := Nat.le_self_pow (by decide) (A + 1)
    omega
  exact ⟨A, h3_le, hA_le, hlt⟩

/-- **Sharpness of the Szemerédi–Trotter `4 / 3` Exponent** (exact-cardinality form):
for every integer `m ≥ 1`, there exist a finite point set `P` and a finite family `L` of
`1`-dimensional affine lines in `EuclideanSpace ℝ (Fin 2)` such that `#P = m`, `#L = m`, and
`pointLineIncidences P L ≥ (1 / 8) * m ^ (4 / 3 : ℝ)`. -/
theorem exists_szemerediTrotter_extremal_eq {m : ℕ} (hm : 1 ≤ m) :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2)))
      (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
      (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) ∧
      P.card = m ∧ L.card = m ∧
      (1 / 8 : ℝ) * (m : ℝ) ^ ((4 : ℝ) / 3) ≤ (pointLineIncidences P L : ℝ) := by
  by_cases hm_lt : m < 54
  · exact exists_extremal_lt_54 hm hm_lt
  · push Not at hm_lt
    rcases exists_scale_ge_three hm_lt with ⟨A, hA3, hA_le, hA_gt⟩
    let P₀ := rectGridPoints A A
    let L₀ := slopeGridLines A A
    let P := padGridPoints P₀ m
    let L := padGridLines L₀ m
    have hP₀_card : P₀.card ≤ m := by
      simpa only [P₀, card_rectGridPoints, show 2 * A ^ 2 * A = 2 * A ^ 3 by ring] using hA_le
    have hL₀_card : L₀.card ≤ m := by
      have h1 : A * A ^ 2 ≤ 2 * A ^ 3 := by nlinarith
      rw [show L₀.card = A * A ^ 2 from card_slopeGridLines A A]
      exact h1.trans hA_le
    have hP_card : P.card = m := by
      refine card_padGridPoints hP₀_card fun p hp ↦ ?_
      rcases mem_rectGridPoints_iff.mp hp with ⟨x, -, y, -, rfl⟩
      rw [gridPoint_apply_zero]
      exact Nat.cast_nonneg x
    have hL_card : L.card = m := by
      refine card_padGridLines hL₀_card fun k hk ↦ ?_
      rcases mem_slopeGridLines_iff.mp hk with ⟨a, -, b, -, heq⟩
      rw [gridLine_eq_iff] at heq
      omega
    have hL_dim : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1 :=
      fun ℓ hℓ ↦ finrank_direction_of_mem_padGridLines
        (fun _ hℓ₀ ↦ finrank_direction_of_mem_slopeGridLines hℓ₀) hℓ
    have hinc_ge : A ^ 4 ≤ pointLineIncidences P L := by
      calc A ^ 4 = pointLineIncidences P₀ L₀ :=
            (pointLineIncidences_rectGridPoints_slopeGridLines_diag A).symm
        _ ≤ pointLineIncidences P L :=
            pointLineIncidences_mono (subset_padGridPoints P₀ m) (subset_padGridLines L₀ m)
    refine ⟨P, L, hL_dim, hP_card, hL_card, ?_⟩
    have hcube : (m : ℝ) ^ 4 ≤ (8 * (pointLineIncidences P L : ℝ)) ^ 3 := by
      have h3A1 : 3 * (A + 1) ≤ 4 * A := by omega
      have h27m : 27 * m < 128 * A ^ 3 := by
        have h1 : 27 * m < 27 * (2 * (A + 1) ^ 3) := by omega
        have h2 : 27 * (2 * (A + 1) ^ 3) = 2 * (3 * (A + 1)) ^ 3 := by ring
        have h3 : (3 * (A + 1)) ^ 3 ≤ (4 * A) ^ 3 := Nat.pow_le_pow_left h3A1 3
        have h4 : 2 * (4 * A) ^ 3 = 128 * A ^ 3 := by ring
        omega
      have hnat : m ^ 4 ≤ (8 * pointLineIncidences P L) ^ 3 := by
        have hpow4 : (27 * m) ^ 4 ≤ (128 * A ^ 3) ^ 4 :=
          Nat.pow_le_pow_left h27m.le 4
        have hstep1 : 27 ^ 4 * m ^ 4 ≤ 128 ^ 4 * A ^ 12 := by
          have hL : (27 * m) ^ 4 = 27 ^ 4 * m ^ 4 := by ring
          have hR : (128 * A ^ 3) ^ 4 = 128 ^ 4 * A ^ 12 := by ring
          omega
        have hconst : 128 ^ 4 ≤ 512 * 27 ^ 4 := by decide
        have hstep2 : 128 ^ 4 * A ^ 12 ≤ 512 * 27 ^ 4 * A ^ 12 :=
          Nat.mul_le_mul_right _ hconst
        have hstep3 : 27 ^ 4 * m ^ 4 ≤ 27 ^ 4 * (8 * A ^ 4) ^ 3 := by
          calc 27 ^ 4 * m ^ 4 ≤ 128 ^ 4 * A ^ 12 := hstep1
            _ ≤ 512 * 27 ^ 4 * A ^ 12 := hstep2
            _ = 27 ^ 4 * (8 * A ^ 4) ^ 3 := by ring
        have hm4 : m ^ 4 ≤ (8 * A ^ 4) ^ 3 :=
          Nat.le_of_mul_le_mul_left hstep3 (by decide)
        exact hm4.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 hinc_ge) 3)
      exact_mod_cast hnat
    exact one_eighth_mul_rpow_four_thirds_le (Nat.cast_nonneg m) (Nat.cast_nonneg _) hcube

/-- **Sharpness of the Szemerédi–Trotter `4 / 3` Exponent** (bounded-cardinality form):
for every integer `m ≥ 1`, there exist a finite point set `P` and a finite family `L` of
`1`-dimensional affine lines in `EuclideanSpace ℝ (Fin 2)` with `#P ≤ m`, `#L ≤ m`, and
`pointLineIncidences P L ≥ (1 / 8) * m ^ (4 / 3 : ℝ)`. -/
theorem exists_szemerediTrotter_extremal {m : ℕ} (hm : 1 ≤ m) :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2)))
      (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
      (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) ∧
      P.card ≤ m ∧ L.card ≤ m ∧
      (1 / 8 : ℝ) * (m : ℝ) ^ ((4 : ℝ) / 3) ≤ (pointLineIncidences P L : ℝ) := by
  rcases exists_szemerediTrotter_extremal_eq hm with ⟨P, L, hdim, hP, hL, hinc⟩
  exact ⟨P, L, hdim, hP.le, hL.le, hinc⟩

end ExtremalLowerBound

/-! ### 5. Concrete Small-Grid Witnesses -/

section ConcreteWitnesses

/-- Concrete balanced `A = 2, B = 2` witness: `#(rectGridPoints 2 2) = 16`,
`#(slopeGridLines 2 2) = 8`, and
`pointLineIncidences (rectGridPoints 2 2) (slopeGridLines 2 2) = 16`. -/
theorem pointLineIncidences_rectGridPoints_two_two :
    (rectGridPoints 2 2).card = 16 ∧
      (slopeGridLines 2 2).card = 8 ∧
      pointLineIncidences (rectGridPoints 2 2) (slopeGridLines 2 2) = 16 := by
  simp only [card_rectGridPoints, card_slopeGridLines,
    pointLineIncidences_rectGridPoints_slopeGridLines]
  decide

/-- Concrete `A = 2, B = 1` witness: `#(rectGridPoints 2 1) = 8`, `#(slopeGridLines 2 1) = 2`,
and `pointLineIncidences (rectGridPoints 2 1) (slopeGridLines 2 1) = 4`. -/
theorem pointLineIncidences_rectGridPoints_two_one :
    (rectGridPoints 2 1).card = 8 ∧
      (slopeGridLines 2 1).card = 2 ∧
      pointLineIncidences (rectGridPoints 2 1) (slopeGridLines 2 1) = 4 := by
  simp only [card_rectGridPoints, card_slopeGridLines,
    pointLineIncidences_rectGridPoints_slopeGridLines]
  decide

/-- Non-vacuity witness packaging `rectGridPoints 2 2` and `slopeGridLines 2 2` as a concrete
planar point–line configuration of `1`-dimensional affine lines with `16` incidences. -/
theorem exists_rectGrid_pointLineIncidences_witness :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2)))
      (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
      P.card = 16 ∧ L.card = 8 ∧
      (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) ∧
      pointLineIncidences P L = 16 := by
  refine ⟨rectGridPoints 2 2, slopeGridLines 2 2, ?_, ?_,
    fun _ hℓ ↦ finrank_direction_of_mem_slopeGridLines hℓ, ?_⟩
  · exact pointLineIncidences_rectGridPoints_two_two.1
  · exact pointLineIncidences_rectGridPoints_two_two.2.1
  · exact pointLineIncidences_rectGridPoints_two_two.2.2

end ConcreteWitnesses

end AffineSubspace
