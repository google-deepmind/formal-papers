module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

import Mathlib.Analysis.Convex.Topology

/-!
# Glover Binary-Continuous Product Linearizations and Symmetric Hyperbox Optimization

Reusable polyhedral and convex optimization infrastructure for mixed-integer linear programming
(MILP) reformulations of bilinear binary-continuous products and worst-case affine maximization
over symmetric hyperboxes.

## Main definitions

- `PaperLib.Optimization.IsGloverProd`: Glover's four-inequality polyhedral linearization of
  `w = z * y` with `z ∈ {0, 1}` and `y ∈ [yL, yU]`.
- `PaperLib.Optimization.nonposPartA`, `PaperLib.Optimization.nonposPartB`: canonical orthogonal
  nonpositive-part decomposition `v = (-v⁻) - (-v⁺)` for `[-r, r] = [-r, 0] - [-r, 0]`.
- `PaperLib.Optimization.hyperboxSet`, `PaperLib.Optimization.hyperboxVertex`: symmetric coordinate
  hyperboxes `Set.Icc (center - radius) (center + radius)` and signed-direction vertices
  `center + σ * radius` for `σ : ι → {-1, 1}`.
- `PaperLib.Optimization.optSignDir`: optimal signed direction `fun i ↦ if 0 ≤ c i then 1 else -1`
  for maximizing `ξ ↦ c ⬝ᵥ ξ` over `hyperboxSet center radius`.

## Main results

- `PaperLib.Optimization.isGloverProd_iff_eq_mul`,
  `PaperLib.Optimization.exists_fractional_isGloverProd_ne_mul`,
  `PaperLib.Optimization.isGloverProd_nonpos_iff`,
  `PaperLib.Optimization.IsGloverProd.mem_Icc_prod_of_nonpos`,
  `PaperLib.Optimization.exists_fractional_isGloverProd_nonpos_ne_mul`,
  `PaperLib.Optimization.sub_eq_mul_of_isGloverProd`: exactness at `z ∈ {0, 1}`, fractional
  relaxation gap, nonpositive specialization, and difference linearization for `IsGloverProd`.
- `PaperLib.Optimization.nonposPartA_eq_min`,
  `PaperLib.Optimization.nonposPartB_eq_neg_max`,
  `PaperLib.Optimization.nonposPartA_sub_nonposPartB`,
  `PaperLib.Optimization.nonposPartA_mul_nonposPartB`,
  `PaperLib.Optimization.mem_Icc_neg_iff_exists_nonpos_sub`,
  `PaperLib.Optimization.forall_mem_Icc_neg_iff_exists_nonpos_sub`,
  `PaperLib.Optimization.pi_mem_Icc_neg_iff_exists_nonpos_sub`: signed-to-nonpositive
  interval decomposition `[-r, r] = [-r, 0] - [-r, 0]` via Mathlib `posPart`/`negPart`.
- `PaperLib.Optimization.convex_hyperboxSet`, `PaperLib.Optimization.isCompact_hyperboxSet`,
  `PaperLib.Optimization.isBounded_hyperboxSet`,
  `PaperLib.Optimization.mem_extremePoints_Icc_iff`,
  `PaperLib.Optimization.mem_extremePoints_hyperboxSet_iff`: convexity, compactness, boundedness,
  and extreme-point characterization of `Set.Icc` boxes and `hyperboxSet`.
- `PaperLib.Optimization.isGreatest_affine_hyperboxSet_optSignDir`,
  `PaperLib.Optimization.sSup_affine_hyperboxSet_eq`,
  `PaperLib.Optimization.exists_signDir_isGreatest_affine_hyperboxSet`,
  `PaperLib.Optimization.forall_mem_hyperboxSet_affine_le_iff`: closed-form affine supremum
  `c₀ + c ⬝ᵥ center + ∑ i, radius i * |c i|` and signed-vertex attainment over `hyperboxSet`.

## References

- F. Glover, *Improved Linear Integer Programming Formulations of Nonlinear Integer Problems*,
  Management Science 22 (1975), 455–460, DOI `10.1287/mnsc.22.4.455`.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988,
  DOI `10.1002/9781118627372`.
- H. D. Sherali and W. P. Adams, *A Reformulation-Linearization Technique for Solving Discrete
  and Continuous Nonconvex Problems*, Springer, 1999, DOI `10.1007/978-1-4757-4388-3`.
* Xinyi Zhao, Lei Fan, Fei Ding, Weijia Liu, Chaoyue Zhao, *A Distributionally Robust
  Optimization Framework for Stochastic Assessment of Power System Flexibility in Economic
  Dispatch*, arXiv:2407.14947 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.Optimization

/-! ### General Glover binary-continuous product linearization -/

section GloverProd

/-- Glover's four-inequality polyhedral linearization of the bilinear product `w = z * y` of a
binary scalar `z ∈ {0, 1}` and a bounded continuous scalar `y ∈ [yL, yU]`:
`yL * z ≤ w ≤ yU * z` and `y - yU * (1 - z) ≤ w ≤ y - yL * (1 - z)`. -/
@[expose]
def IsGloverProd (yL yU z y w : ℝ) : Prop :=
  yL * z ≤ w ∧ w ≤ yU * z ∧ y - yU * (1 - z) ≤ w ∧ w ≤ y - yL * (1 - z)

@[grind =]
theorem isGloverProd_iff {yL yU z y w : ℝ} :
    IsGloverProd yL yU z y w ↔
      yL * z ≤ w ∧ w ≤ yU * z ∧ y - yU * (1 - z) ≤ w ∧ w ≤ y - yL * (1 - z) := Iff.rfl

/-- Any tuple satisfying `IsGloverProd yL yU z y w` automatically enforces `y ∈ [yL, yU]`. -/
theorem IsGloverProd.mem_Icc_right {yL yU z y w : ℝ} (h : IsGloverProd yL yU z y w) :
    y ∈ Set.Icc yL yU := by
  rcases h with ⟨h1, h2, h3, h4⟩
  exact ⟨by linarith, by linarith⟩

/-- Feasibility of `IsGloverProd yL yU z y w` implies `yL ≤ yU`. -/
theorem IsGloverProd.bounds_le {yL yU z y w : ℝ} (h : IsGloverProd yL yU z y w) : yL ≤ yU :=
  h.mem_Icc_right.1.trans h.mem_Icc_right.2

/-- When `yL < yU`, `IsGloverProd yL yU z y w` forces `z ∈ [0, 1]`. -/
theorem IsGloverProd.mem_Icc_left_of_lt {yL yU z y w : ℝ} (hlt : yL < yU)
    (h : IsGloverProd yL yU z y w) : z ∈ Set.Icc (0 : ℝ) 1 := by
  rcases h with ⟨h1, h2, h3, h4⟩
  have hz0 : 0 ≤ (yU - yL) * z := by linarith
  have hz1 : 0 ≤ (yU - yL) * (1 - z) := by linarith
  have hsub : 0 < yU - yL := sub_pos.mpr hlt
  exact ⟨nonneg_of_mul_nonneg_right hz0 hsub,
    sub_nonneg.mp (nonneg_of_mul_nonneg_right hz1 hsub)⟩

/-- Negating `(y, w)` reflects a Glover product tuple across `[yL, yU] ↦ [-yU, -yL]`. -/
theorem isGloverProd_neg_iff {yL yU z y w : ℝ} :
    IsGloverProd (-yU) (-yL) z (-y) (-w) ↔ IsGloverProd yL yU z y w := by
  simp only [isGloverProd_iff]
  constructor <;> intro h <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Over the continuous unit interval `z ∈ [0, 1]` and `y ∈ [yL, yU]`, the true product `w = z * y`
satisfies Glover's four inequalities. -/
theorem isGloverProd_mul_of_mem_Icc {yL yU z y : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc yL yU) : IsGloverProd yL yU z y (z * y) := by
  rcases hz with ⟨hz0, hz1⟩
  rcases hy with ⟨hyL, hyU⟩
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Forward exactness of `IsGloverProd`: for binary `z ∈ {0, 1}` and `y ∈ [yL, yU]`, the product
`z * y` satisfies `IsGloverProd yL yU z y (z * y)`. -/
theorem isGloverProd_mul {yL yU z y : ℝ} (hz : z = 0 ∨ z = 1) (hy : y ∈ Set.Icc yL yU) :
    IsGloverProd yL yU z y (z * y) := by
  refine isGloverProd_mul_of_mem_Icc ?_ hy
  rcases hz with rfl | rfl <;> norm_num

/-- Backward exactness of `IsGloverProd`: whenever `z ∈ {0, 1}`, any `w` satisfying
`IsGloverProd yL yU z y w` equals `z * y`. -/
theorem IsGloverProd.eq_mul {yL yU z y w : ℝ} (h : IsGloverProd yL yU z y w)
    (hz : z = 0 ∨ z = 1) : w = z * y := by
  rcases h with ⟨h1, h2, h3, h4⟩
  rcases hz with rfl | rfl <;> linarith

/-- **Exactness of Glover's binary-continuous product linearization**: for `z ∈ {0, 1}` and
`y ∈ [yL, yU]`, `IsGloverProd yL yU z y w` holds if and only if `w = z * y`. -/
theorem isGloverProd_iff_eq_mul {yL yU z y w : ℝ} (hz : z = 0 ∨ z = 1)
    (hy : y ∈ Set.Icc yL yU) : IsGloverProd yL yU z y w ↔ w = z * y :=
  ⟨fun h ↦ h.eq_mul hz, fun h ↦ h ▸ isGloverProd_mul hz hy⟩

/-- Fractional relaxation gap for `IsGloverProd`: whenever `yL < yU`, there exist interior points
`z ∈ (0, 1)` and `y ∈ (yL, yU)` together with `w ≠ z * y` satisfying `IsGloverProd yL yU z y w`. -/
theorem exists_fractional_isGloverProd_ne_mul {yL yU : ℝ} (hlt : yL < yU) :
    ∃ z ∈ Set.Ioo (0 : ℝ) 1, ∃ y ∈ Set.Ioo yL yU, ∃ w : ℝ,
      IsGloverProd yL yU z y w ∧ w ≠ z * y := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, (yL + yU) / 2, ⟨by linarith, by linarith⟩,
    yU / 2, ?_, ?_⟩
  · refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro hEq
    linarith

/-- Expanded four-inequality form of `IsGloverProd (-r) 0 z y w` on the nonpositive interval
`[-r, 0]`: `-r * z ≤ w`, `w ≤ 0`, `y ≤ w`, and `w ≤ y + r * (1 - z)`. -/
theorem isGloverProd_nonpos_iff {r z y w : ℝ} :
    IsGloverProd (-r) 0 z y w ↔ -r * z ≤ w ∧ w ≤ 0 ∧ y ≤ w ∧ w ≤ y + r * (1 - z) := by
  simp only [isGloverProd_iff, zero_mul, sub_zero, neg_mul, sub_neg_eq_add]

/-- Any tuple satisfying `IsGloverProd yL 0 z y w` automatically enforces `w ∈ [yL, 0]`. -/
theorem IsGloverProd.mem_Icc_prod_of_nonpos {yL z y w : ℝ} (h : IsGloverProd yL 0 z y w) :
    w ∈ Set.Icc yL 0 := by
  have hyL : yL ≤ y := h.mem_Icc_right.1
  rcases h with ⟨_, h2, h3, _⟩
  exact ⟨hyL.trans (by linarith), by linarith⟩

/-- Fractional relaxation gap on nonpositive intervals `[-r, 0]` (`0 < r`), derived directly from
`exists_fractional_isGloverProd_ne_mul` on `Set.Ioo`. -/
theorem exists_fractional_isGloverProd_nonpos_ne_mul {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ Set.Ioo (0 : ℝ) 1, ∃ y ∈ Set.Ioo (-r) 0, ∃ w : ℝ,
      IsGloverProd (-r) 0 z y w ∧ w ≠ z * y :=
  exists_fractional_isGloverProd_ne_mul (neg_lt_zero.mpr hr)

/-- Linearizing a signed binary-continuous product `z * v` via two `IsGloverProd` systems on
`v = va - vb`: when `z ∈ {0, 1}`, `wa - wb = z * v`. -/
theorem sub_eq_mul_of_isGloverProd {yLa yUa yLb yUb z v va vb wa wb : ℝ} (hz : z = 0 ∨ z = 1)
    (hva : IsGloverProd yLa yUa z va wa) (hvb : IsGloverProd yLb yUb z vb wb) (hv : v = va - vb) :
    wa - wb = z * v := by
  rw [hva.eq_mul hz, hvb.eq_mul hz, hv, mul_sub]

end GloverProd

/-! ### Signed-to-nonpositive decomposition `[-r, r] = [-r, 0] - [-r, 0]` -/

section NonposDecomposition

/-- First nonpositive component `-v⁻ = min v 0 ∈ (-∞, 0]` in the signed decomposition
`v = (-v⁻) - (-v⁺)`. -/
@[expose]
def nonposPartA (v : ℝ) : ℝ := -v⁻

/-- Second nonpositive component `-v⁺ = -max v 0 ∈ (-∞, 0]` in the signed decomposition
`v = (-v⁻) - (-v⁺)`. -/
@[expose]
def nonposPartB (v : ℝ) : ℝ := -v⁺

/-- Min characterization of `nonposPartA`: `nonposPartA v = min v 0`. -/
theorem nonposPartA_eq_min (v : ℝ) : nonposPartA v = min v 0 := by
  rw [nonposPartA, negPart_def]
  rcases le_total v 0 with hv | hv
  · rw [max_eq_left (neg_nonneg.mpr hv), min_eq_left hv, neg_neg]
  · rw [max_eq_right (neg_nonpos.mpr hv), min_eq_right hv, neg_zero]

/-- Max characterization of `nonposPartB`: `nonposPartB v = -max v 0`. -/
theorem nonposPartB_eq_neg_max (v : ℝ) : nonposPartB v = -max v 0 := rfl

@[simp, grind =]
theorem nonposPartA_zero : nonposPartA 0 = 0 := by
  simp [nonposPartA]

@[simp, grind =]
theorem nonposPartB_zero : nonposPartB 0 = 0 := by
  simp [nonposPartB]

@[simp]
theorem nonposPartA_nonpos (v : ℝ) : nonposPartA v ≤ 0 :=
  neg_nonpos.mpr (negPart_nonneg v)

@[simp]
theorem nonposPartB_nonpos (v : ℝ) : nonposPartB v ≤ 0 :=
  neg_nonpos.mpr (posPart_nonneg v)

/-- When `v ≤ 0`, `nonposPartA v = v`. -/
theorem nonposPartA_of_nonpos {v : ℝ} (hv : v ≤ 0) : nonposPartA v = v := by
  rw [nonposPartA_eq_min, min_eq_left hv]

/-- When `0 ≤ v`, `nonposPartA v = 0`. -/
theorem nonposPartA_of_nonneg {v : ℝ} (hv : 0 ≤ v) : nonposPartA v = 0 := by
  rw [nonposPartA_eq_min, min_eq_right hv]

/-- When `v ≤ 0`, `nonposPartB v = 0`. -/
theorem nonposPartB_of_nonpos {v : ℝ} (hv : v ≤ 0) : nonposPartB v = 0 := by
  rw [nonposPartB_eq_neg_max, max_eq_right hv, neg_zero]

/-- When `0 ≤ v`, `nonposPartB v = -v`. -/
theorem nonposPartB_of_nonneg {v : ℝ} (hv : 0 ≤ v) : nonposPartB v = -v := by
  rw [nonposPartB_eq_neg_max, max_eq_left hv]

/-- Negating `v` swaps `nonposPartA` and `nonposPartB`. -/
theorem nonposPartA_neg (v : ℝ) : nonposPartA (-v) = nonposPartB v := by
  simp [nonposPartA, nonposPartB, negPart_neg]

/-- Negating `v` maps `nonposPartB` to `nonposPartA`. -/
theorem nonposPartB_neg (v : ℝ) : nonposPartB (-v) = nonposPartA v := by
  simp [nonposPartA, nonposPartB, posPart_neg]

/-- **Exact signed reconstruction**: `nonposPartA v - nonposPartB v = v` for every `v : ℝ`. -/
@[simp, grind =]
theorem nonposPartA_sub_nonposPartB (v : ℝ) : nonposPartA v - nonposPartB v = v := by
  rw [nonposPartA, nonposPartB, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, posPart_sub_negPart]

/-- Orthogonality of the nonpositive parts: `nonposPartA v * nonposPartB v = 0` for all `v : ℝ`. -/
@[simp, grind =]
theorem nonposPartA_mul_nonposPartB (v : ℝ) : nonposPartA v * nonposPartB v = 0 := by
  rcases le_total v 0 with hv | hv
  · rw [nonposPartB_of_nonpos hv, mul_zero]
  · rw [nonposPartA_of_nonneg hv, zero_mul]

/-- For `0 ≤ r` and `v ∈ [-r, r]`, `nonposPartA v` lies in `[-r, 0]`. -/
theorem nonposPartA_mem_Icc {r v : ℝ} (hr : 0 ≤ r) (hv : v ∈ Set.Icc (-r) r) :
    nonposPartA v ∈ Set.Icc (-r) 0 := by
  rw [nonposPartA_eq_min]
  exact ⟨le_min hv.1 (neg_nonpos.mpr hr), min_le_right v 0⟩

/-- For `0 ≤ r` and `v ∈ [-r, r]`, `nonposPartB v` lies in `[-r, 0]`. -/
theorem nonposPartB_mem_Icc {r v : ℝ} (hr : 0 ≤ r) (hv : v ∈ Set.Icc (-r) r) :
    nonposPartB v ∈ Set.Icc (-r) 0 := by
  refine ⟨?_, nonposPartB_nonpos v⟩
  rw [nonposPartB_eq_neg_max, neg_le_neg_iff]
  exact max_le hv.2 hr

/-- **Scalar interval decomposition `[-r, r] = [-r, 0] - [-r, 0]`**: for `0 ≤ r`, a real scalar
`v` lies in `[-r, r]` if and only if `v = va - vb` for some `va, vb ∈ [-r, 0]`. -/
theorem mem_Icc_neg_iff_exists_nonpos_sub {r v : ℝ} (hr : 0 ≤ r) :
    v ∈ Set.Icc (-r) r ↔
      ∃ va ∈ Set.Icc (-r) 0, ∃ vb ∈ Set.Icc (-r) 0, v = va - vb := by
  constructor
  · intro hv
    exact ⟨nonposPartA v, nonposPartA_mem_Icc hr hv, nonposPartB v, nonposPartB_mem_Icc hr hv,
      (nonposPartA_sub_nonposPartB v).symm⟩
  · rintro ⟨va, ⟨hva1, hva0⟩, vb, ⟨hvb1, hvb0⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩

/-- **Pointwise vectorized decomposition**: for `∀ j, 0 ≤ r j`, a family `ν : ι → ℝ` satisfies
`∀ j, ν j ∈ [-r j, r j]` if and only if `ν = νa - νb` for two families `νa, νb : ι → ℝ` with
`νa j, νb j ∈ [-r j, 0]`. -/
theorem forall_mem_Icc_neg_iff_exists_nonpos_sub {ι : Type*} {r ν : ι → ℝ}
    (hr : ∀ j, 0 ≤ r j) :
    (∀ j, ν j ∈ Set.Icc (-r j) (r j)) ↔
      ∃ νa νb : ι → ℝ,
        (∀ j, νa j ∈ Set.Icc (-r j) 0) ∧
        (∀ j, νb j ∈ Set.Icc (-r j) 0) ∧
        ν = νa - νb := by
  constructor
  · intro hν
    refine ⟨fun j ↦ nonposPartA (ν j), fun j ↦ nonposPartB (ν j),
      fun j ↦ nonposPartA_mem_Icc (hr j) (hν j), fun j ↦ nonposPartB_mem_Icc (hr j) (hν j), ?_⟩
    ext j
    exact (nonposPartA_sub_nonposPartB (ν j)).symm
  · rintro ⟨νa, νb, hνa, hνb, rfl⟩ j
    exact (mem_Icc_neg_iff_exists_nonpos_sub (hr j)).mpr ⟨νa j, hνa j, νb j, hνb j, rfl⟩

/-- **`Pi`-interval vectorized decomposition**: for `0 ≤ r`, `ν ∈ Set.Icc (-r) r` in `ι → ℝ` if
and only if `ν = νa - νb` for some `νa, νb ∈ Set.Icc (-r) 0`. -/
theorem pi_mem_Icc_neg_iff_exists_nonpos_sub {ι : Type*} {r ν : ι → ℝ} (hr : 0 ≤ r) :
    ν ∈ Set.Icc (-r) r ↔
      ∃ νa ∈ Set.Icc (-r) 0, ∃ νb ∈ Set.Icc (-r) 0, ν = νa - νb := by
  have hIcc : ν ∈ Set.Icc (-r) r ↔ ∀ j, ν j ∈ Set.Icc (-r j) (r j) := by
    simp only [Set.mem_Icc, Pi.le_def, Pi.neg_apply, forall_and]
  rw [hIcc, forall_mem_Icc_neg_iff_exists_nonpos_sub (fun j ↦ hr j)]
  simp only [Set.mem_Icc, Pi.le_def, Pi.neg_apply, Pi.zero_apply, forall_and]
  exact ⟨fun ⟨νa, νb, ha, hb, h⟩ ↦ ⟨νa, ha, νb, hb, h⟩,
    fun ⟨νa, ha, νb, hb, h⟩ ↦ ⟨νa, νb, ha, hb, h⟩⟩

end NonposDecomposition

/-! ### Symmetric hyperboxes and signed-direction vertices -/

section Hyperbox

variable {ι : Type*}

/-- Symmetric hyperbox `Set.Icc (center - radius) (center + radius)` in `ι → ℝ` with center
`center` and coordinatewise half-width `radius`. -/
@[expose]
def hyperboxSet (center radius : ι → ℝ) : Set (ι → ℝ) :=
  Set.Icc (center - radius) (center + radius)

@[grind =]
theorem mem_hyperboxSet_iff {center radius ξ : ι → ℝ} :
    ξ ∈ hyperboxSet center radius ↔
      ∀ i, center i - radius i ≤ ξ i ∧ ξ i ≤ center i + radius i := by
  simp only [hyperboxSet, Set.mem_Icc, Pi.le_def, Pi.sub_apply, Pi.add_apply, forall_and]

/-- For `0 ≤ radius`, the center belongs to `hyperboxSet center radius`. -/
theorem center_mem_hyperboxSet {center radius : ι → ℝ} (hr : 0 ≤ radius) :
    center ∈ hyperboxSet center radius := by
  rw [mem_hyperboxSet_iff]
  intro i
  have hri : 0 ≤ radius i := hr i
  exact ⟨by linarith, by linarith⟩

/-- For `0 ≤ radius`, `hyperboxSet center radius` is nonempty. -/
theorem hyperboxSet_nonempty {center radius : ι → ℝ} (hr : 0 ≤ radius) :
    (hyperboxSet center radius).Nonempty :=
  ⟨center, center_mem_hyperboxSet hr⟩

/-- Exact nonemptiness criterion: `hyperboxSet center radius` is nonempty if and only if
`0 ≤ radius`. -/
theorem hyperboxSet_nonempty_iff {center radius : ι → ℝ} :
    (hyperboxSet center radius).Nonempty ↔ 0 ≤ radius := by
  rw [hyperboxSet, Set.nonempty_Icc]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h i
    simp only [Pi.sub_apply, Pi.add_apply] at hi
    change 0 ≤ radius i
    linarith
  · have hri : 0 ≤ radius i := h i
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith

/-- At zero radius, `hyperboxSet center 0` collapses to `{center}`. -/
@[simp]
theorem hyperboxSet_zero (center : ι → ℝ) : hyperboxSet center 0 = {center} := by
  simp [hyperboxSet]

/-- Monotonicity of `hyperboxSet` in the coordinatewise radius `radius`. -/
theorem hyperboxSet_mono {center radius₁ radius₂ : ι → ℝ} (hr : radius₁ ≤ radius₂) :
    hyperboxSet center radius₁ ⊆ hyperboxSet center radius₂ :=
  Set.Icc_subset_Icc (sub_le_sub_left hr center) (add_le_add_right hr center)

/-- Central symmetry of `hyperboxSet` under reflection `ξ ↦ 2 • center - ξ` across `center`. -/
theorem reflect_mem_hyperboxSet_iff {center radius ξ : ι → ℝ} :
    2 • center - ξ ∈ hyperboxSet center radius ↔ ξ ∈ hyperboxSet center radius := by
  simp only [mem_hyperboxSet_iff, Pi.sub_apply, Pi.add_apply, two_smul]
  exact forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Every symmetric hyperbox `hyperboxSet center radius` is convex over `ℝ`. -/
theorem convex_hyperboxSet (center radius : ι → ℝ) :
    Convex ℝ (hyperboxSet center radius) :=
  convex_Icc (center - radius) (center + radius)

/-- Every symmetric hyperbox `hyperboxSet center radius` is closed in the product topology on
`ι → ℝ`. -/
theorem isClosed_hyperboxSet (center radius : ι → ℝ) :
    IsClosed (hyperboxSet center radius) :=
  isClosed_Icc

/-- Every symmetric hyperbox `hyperboxSet center radius` is compact in the product topology on
`ι → ℝ`. -/
theorem isCompact_hyperboxSet (center radius : ι → ℝ) :
    IsCompact (hyperboxSet center radius) :=
  isCompact_Icc

/-- Over a `[Finite ι]` index type, `hyperboxSet center radius` is bounded. -/
theorem isBounded_hyperboxSet [Finite ι] (center radius : ι → ℝ) :
    Bornology.IsBounded (hyperboxSet center radius) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact (isCompact_hyperboxSet center radius).isBounded

/-- Over a `[Finite ι]` index type, the set of signed direction vectors `σ : ι → {-1, 1}` is
finite. -/
theorem finite_sign_dirs [Finite ι] :
    {σ : ι → ℝ | ∀ i, σ i ∈ ({-1, 1} : Set ℝ)}.Finite := by
  have h11 : ({(-1 : ℝ), 1} : Set ℝ).Finite := (Set.finite_singleton (1 : ℝ)).insert (-1)
  have hpi : (Set.univ.pi fun _ : ι ↦ ({(-1 : ℝ), 1} : Set ℝ)).Finite :=
    Set.Finite.pi fun _ ↦ h11
  exact hpi.subset fun σ hσ i _ ↦ hσ i

/-- Signed-direction vertex `center + σ * radius` of a symmetric hyperbox `hyperboxSet`. -/
@[expose]
def hyperboxVertex (center radius σ : ι → ℝ) : ι → ℝ :=
  center + σ * radius

@[simp, grind =]
theorem hyperboxVertex_apply (center radius σ : ι → ℝ) (i : ι) :
    hyperboxVertex center radius σ i = center i + σ i * radius i := rfl

@[simp]
theorem hyperboxVertex_zero_radius (center σ : ι → ℝ) :
    hyperboxVertex center 0 σ = center := by
  ext i; simp

/-- Negating the signed direction `σ` reflects `hyperboxVertex` across `center`. -/
theorem hyperboxVertex_neg (center radius σ : ι → ℝ) :
    hyperboxVertex center radius (-σ) = 2 • center - hyperboxVertex center radius σ := by
  ext i
  simp only [hyperboxVertex_apply, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, two_smul]
  ring

/-- For `0 ≤ radius` and `∀ i, σ i ∈ ({-1, 1} : Set ℝ)`, the vertex
`hyperboxVertex center radius σ` belongs to `hyperboxSet center radius`. -/
theorem hyperboxVertex_mem_hyperboxSet {center radius σ : ι → ℝ} (hr : 0 ≤ radius)
    (hσ : ∀ i, σ i ∈ ({-1, 1} : Set ℝ)) :
    hyperboxVertex center radius σ ∈ hyperboxSet center radius := by
  rw [mem_hyperboxSet_iff]
  intro i
  have hri : 0 ≤ radius i := hr i
  rcases hσ i with h | h
  · rw [hyperboxVertex_apply, h]
    exact ⟨by linarith, by linarith⟩
  · rw [Set.mem_singleton_iff] at h
    rw [hyperboxVertex_apply, h]
    exact ⟨by linarith, by linarith⟩

private lemma mem_extremePoints_Icc_iff_real {a b x : ℝ} (hab : a ≤ b) :
    x ∈ (Set.Icc a b).extremePoints ℝ ↔ x = a ∨ x = b := by
  rw [mem_extremePoints]
  constructor
  · rintro ⟨hx, hext⟩
    by_contra hne
    push Not at hne
    have hltA : a < x := lt_of_le_of_ne hx.1 hne.1.symm
    have hltB : x < b := lt_of_le_of_ne hx.2 hne.2
    let ε : ℝ := min (x - a) (b - x)
    have hε : 0 < ε := lt_min (sub_pos.mpr hltA) (sub_pos.mpr hltB)
    have hεA : ε ≤ x - a := min_le_left _ _
    have hεB : ε ≤ b - x := min_le_right _ _
    have hx1 : x - ε ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
    have hx2 : x + ε ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
    have hseg : x ∈ openSegment ℝ (x - ε) (x + ε) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ring⟩
    have hEq := (hext (x - ε) hx1 (x + ε) hx2 hseg).1
    linarith
  · rintro (rfl | rfl)
    · refine ⟨⟨le_rfl, hab⟩, fun x₁ hx₁ x₂ hx₂ ⟨u, v, hu, hv, huv, hcomb⟩ ↦ ?_⟩
      simp only [smul_eq_mul] at hcomb
      have hv' : v = 1 - u := by linarith
      subst hv'
      exact ⟨by nlinarith [hx₁.1, hx₂.1], by nlinarith [hx₁.1, hx₂.1]⟩
    · refine ⟨⟨hab, le_rfl⟩, fun x₁ hx₁ x₂ hx₂ ⟨u, v, hu, hv, huv, hcomb⟩ ↦ ?_⟩
      simp only [smul_eq_mul] at hcomb
      have hv' : v = 1 - u := by linarith
      subst hv'
      exact ⟨by nlinarith [hx₁.2, hx₂.2], by nlinarith [hx₁.2, hx₂.2]⟩

/-- **Extreme-point characterization of coordinate boxes `Set.Icc a b`**: for `a ≤ b` in `ι → ℝ`,
`ξ` is an extreme point of `Set.Icc a b` over `ℝ` if and only if `ξ i = a i` or `ξ i = b i` for
every coordinate `i : ι`. -/
theorem mem_extremePoints_Icc_iff {a b ξ : ι → ℝ} (hab : a ≤ b) :
    ξ ∈ (Set.Icc a b).extremePoints ℝ ↔ ∀ i, ξ i = a i ∨ ξ i = b i := by
  have hPi : Set.Icc a b = Set.univ.pi fun i ↦ Set.Icc (a i) (b i) := by
    ext x
    simp only [Set.mem_Icc, Pi.le_def, Set.mem_univ_pi, forall_and]
  rw [hPi, extremePoints_pi]
  simp only [Set.mem_univ_pi]
  exact forall_congr' fun i ↦ mem_extremePoints_Icc_iff_real (hab i)

/-- **Extreme-point characterization of `hyperboxSet`**: for `0 ≤ radius`, a point `ξ : ι → ℝ` is
an extreme point of `hyperboxSet center radius` over `ℝ` if and only if
`ξ = hyperboxVertex center radius σ` for some signed direction `σ : ι → {-1, 1}`. -/
theorem mem_extremePoints_hyperboxSet_iff {center radius : ι → ℝ} (hr : 0 ≤ radius)
    {ξ : ι → ℝ} :
    ξ ∈ (hyperboxSet center radius).extremePoints ℝ ↔
      ∃ σ : ι → ℝ, (∀ i, σ i ∈ ({-1, 1} : Set ℝ)) ∧
        ξ = hyperboxVertex center radius σ := by
  classical
  have hab : center - radius ≤ center + radius := fun i ↦ by
    have hri : 0 ≤ radius i := hr i
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith
  rw [hyperboxSet, mem_extremePoints_Icc_iff hab]
  constructor
  · intro hbd
    refine ⟨fun i ↦ if ξ i = center i + radius i then 1 else -1, fun i ↦ ?_, funext fun i ↦ ?_⟩
    · dsimp only
      split_ifs <;> simp
    · simp only [hyperboxVertex_apply]
      split_ifs with hi
      · rw [hi]; ring
      · have hiL : ξ i = center i - radius i := (hbd i).resolve_right hi
        rw [hiL]; ring
  · rintro ⟨σ, hσ, rfl⟩ i
    rcases hσ i with h | h
    · left; simp [hyperboxVertex_apply, h, sub_eq_add_neg]
    · rw [Set.mem_singleton_iff] at h
      right; simp [hyperboxVertex_apply, h]

/-! ### Optimal signed direction and exact affine maximization over `hyperboxSet` -/

/-- Optimal signed direction vector for maximizing `ξ ↦ c ⬝ᵥ ξ` over a symmetric hyperbox:
`1` on coordinates with `0 ≤ c i` and `-1` where `c i < 0`. -/
@[expose]
noncomputable def optSignDir (c : ι → ℝ) : ι → ℝ :=
  fun i ↦ if 0 ≤ c i then 1 else -1

@[simp, grind =]
theorem optSignDir_apply (c : ι → ℝ) (i : ι) :
    optSignDir c i = if 0 ≤ c i then 1 else -1 := rfl

/-- Every coordinate of `optSignDir c` belongs to `{-1, 1}`. -/
theorem optSignDir_mem (c : ι → ℝ) (i : ι) :
    optSignDir c i ∈ ({-1, 1} : Set ℝ) := by
  simp only [optSignDir_apply]
  split_ifs <;> simp

/-- Pointwise identity `c i * optSignDir c i = |c i|`. -/
theorem mul_optSignDir (c : ι → ℝ) (i : ι) :
    c i * optSignDir c i = |c i| := by
  simp only [optSignDir_apply]
  split_ifs with hc
  · rw [mul_one, abs_of_nonneg hc]
  · push Not at hc
    rw [mul_neg_one, abs_of_neg hc]

end Hyperbox

section HyperboxMaximization

variable {ι : Type*} [Fintype ι]

/-- **Vertex objective identity at `optSignDir c`**: evaluating `c ⬝ᵥ ·` at the optimal signed
vertex yields `c ⬝ᵥ center + ∑ i, radius i * |c i|`. -/
theorem dotProduct_hyperboxVertex_optSignDir (center radius c : ι → ℝ) :
    c ⬝ᵥ hyperboxVertex center radius (optSignDir c) =
      c ⬝ᵥ center + ∑ i, radius i * |c i| := by
  simp only [dotProduct, hyperboxVertex_apply]
  have hterm : ∀ i : ι,
      c i * (center i + optSignDir c i * radius i) = c i * center i + radius i * |c i| :=
    fun i ↦ by
      calc c i * (center i + optSignDir c i * radius i)
          = c i * center i + radius i * (c i * optSignDir c i) := by ring
        _ = c i * center i + radius i * |c i| := by rw [mul_optSignDir]
  simp_rw [hterm, Finset.sum_add_distrib]

/-- **Linear upper bound on `hyperboxSet`**: for every `ξ ∈ hyperboxSet center radius`,
`c ⬝ᵥ ξ ≤ c ⬝ᵥ center + ∑ i, radius i * |c i|`. -/
theorem dotProduct_le_of_mem_hyperboxSet {center radius c ξ : ι → ℝ}
    (hξ : ξ ∈ hyperboxSet center radius) :
    c ⬝ᵥ ξ ≤ c ⬝ᵥ center + ∑ i, radius i * |c i| := by
  rw [mem_hyperboxSet_iff] at hξ
  have hcoord : ∀ i : ι, c i * ξ i ≤ c i * center i + radius i * |c i| := fun i ↦ by
    rcases hξ i with ⟨hL, hU⟩
    rcases le_or_gt 0 (c i) with hc | hc
    · rw [abs_of_nonneg hc]
      have hm : c i * (ξ i - center i) ≤ c i * radius i :=
        mul_le_mul_of_nonneg_left (by linarith) hc
      linarith
    · rw [abs_of_neg hc]
      have hm : (-c i) * (center i - ξ i) ≤ (-c i) * radius i :=
        mul_le_mul_of_nonneg_left (by linarith) (neg_nonneg.mpr hc.le)
      linarith
  calc c ⬝ᵥ ξ = ∑ i, c i * ξ i := rfl
    _ ≤ ∑ i, (c i * center i + radius i * |c i|) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = c ⬝ᵥ center + ∑ i, radius i * |c i| := by
        rw [Finset.sum_add_distrib]; rfl

/-- **Affine upper bound on `hyperboxSet`**: for every `ξ ∈ hyperboxSet center radius`,
`c₀ + c ⬝ᵥ ξ ≤ c₀ + c ⬝ᵥ center + ∑ i, radius i * |c i|`. -/
theorem affine_le_of_mem_hyperboxSet {center radius : ι → ℝ} {c₀ : ℝ} {c ξ : ι → ℝ}
    (hξ : ξ ∈ hyperboxSet center radius) :
    c₀ + c ⬝ᵥ ξ ≤ c₀ + c ⬝ᵥ center + ∑ i, radius i * |c i| := by
  linarith [dotProduct_le_of_mem_hyperboxSet (c := c) hξ]

/-- **Attainment of the affine maximum on `hyperboxSet` at `optSignDir c`**: for `0 ≤ radius`,
the vertex associated with `optSignDir c` attains the greatest value of `ξ ↦ c₀ + c ⬝ᵥ ξ` over
`hyperboxSet center radius`. -/
theorem isGreatest_affine_hyperboxSet_optSignDir {center radius : ι → ℝ} (hr : 0 ≤ radius)
    (c₀ : ℝ) (c : ι → ℝ) :
    IsGreatest ((fun ξ ↦ c₀ + c ⬝ᵥ ξ) '' hyperboxSet center radius)
      (c₀ + c ⬝ᵥ hyperboxVertex center radius (optSignDir c)) := by
  refine ⟨⟨hyperboxVertex center radius (optSignDir c),
    hyperboxVertex_mem_hyperboxSet hr (optSignDir_mem c), rfl⟩, ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  rw [dotProduct_hyperboxVertex_optSignDir]
  exact (affine_le_of_mem_hyperboxSet hξ).trans_eq (add_assoc _ _ _)

/-- **Attainment of the affine maximum on `hyperboxSet` at a signed-direction vertex**: for
`0 ≤ radius`, there exists `σ : ι → {-1, 1}` whose vertex attains the greatest value of
`ξ ↦ c₀ + c ⬝ᵥ ξ` over `hyperboxSet center radius`. -/
theorem exists_signDir_isGreatest_affine_hyperboxSet {center radius : ι → ℝ} (hr : 0 ≤ radius)
    (c₀ : ℝ) (c : ι → ℝ) :
    ∃ σ : ι → ℝ, (∀ i, σ i ∈ ({-1, 1} : Set ℝ)) ∧
      IsGreatest ((fun ξ ↦ c₀ + c ⬝ᵥ ξ) '' hyperboxSet center radius)
        (c₀ + c ⬝ᵥ hyperboxVertex center radius σ) :=
  ⟨optSignDir c, optSignDir_mem c, isGreatest_affine_hyperboxSet_optSignDir hr c₀ c⟩

/-- **Exact `sSup` formula for affine maximization over `hyperboxSet`**: for `0 ≤ radius`, the
supremum of `c₀ + c ⬝ᵥ ξ` over `ξ ∈ hyperboxSet center radius` equals
`c₀ + c ⬝ᵥ center + ∑ i, radius i * |c i|`. -/
theorem sSup_affine_hyperboxSet_eq {center radius : ι → ℝ} (hr : 0 ≤ radius)
    (c₀ : ℝ) (c : ι → ℝ) :
    sSup ((fun ξ ↦ c₀ + c ⬝ᵥ ξ) '' hyperboxSet center radius) =
      c₀ + c ⬝ᵥ center + ∑ i, radius i * |c i| := by
  rw [(isGreatest_affine_hyperboxSet_optSignDir hr c₀ c).csSup_eq,
    dotProduct_hyperboxVertex_optSignDir, add_assoc]

/-- Homogeneous (`c₀ = 0`) specialization of `sSup_affine_hyperboxSet_eq`. -/
theorem sSup_dotProduct_hyperboxSet_eq {center radius : ι → ℝ} (hr : 0 ≤ radius)
    (c : ι → ℝ) :
    sSup ((fun ξ ↦ c ⬝ᵥ ξ) '' hyperboxSet center radius) =
      c ⬝ᵥ center + ∑ i, radius i * |c i| := by
  simpa using sSup_affine_hyperboxSet_eq hr 0 c

/-- **Vertex reduction of semi-infinite affine constraints over `hyperboxSet`**: for `0 ≤ radius`,
`c₀ + c ⬝ᵥ ξ ≤ β` holds for all `ξ ∈ hyperboxSet center radius` if and only if it holds at every
signed-direction vertex `hyperboxVertex center radius σ` with `σ : ι → {-1, 1}`. -/
theorem forall_mem_hyperboxSet_affine_le_iff {center radius : ι → ℝ} (hr : 0 ≤ radius)
    {c₀ β : ℝ} {c : ι → ℝ} :
    (∀ ξ ∈ hyperboxSet center radius, c₀ + c ⬝ᵥ ξ ≤ β) ↔
      ∀ σ : ι → ℝ, (∀ i, σ i ∈ ({-1, 1} : Set ℝ)) →
        c₀ + c ⬝ᵥ hyperboxVertex center radius σ ≤ β := by
  constructor
  · intro h σ hσ
    exact h _ (hyperboxVertex_mem_hyperboxSet hr hσ)
  · intro h ξ hξ
    have hopt := h (optSignDir c) (optSignDir_mem c)
    rw [dotProduct_hyperboxVertex_optSignDir, ← add_assoc] at hopt
    exact (affine_le_of_mem_hyperboxSet hξ).trans hopt

end HyperboxMaximization

section Witnesses

/-- Concrete `Fin 3` benchmark for symmetric hyperbox maximization: with asymmetric center
`center = (1, -2, 4)`, non-uniform coordinate radii `radius = (3 / 2, 5 / 2, 1)`, offset `c₀ = 1`,
and mixed-sign objective `c = (2, -3, 0)`, the optimal vertex `(5 / 2, -9 / 2, 5)` is an extreme
point of `hyperboxSet center radius` attaining supremum `39 / 2`, while `(3, -2, 4)` lies strictly
outside the hyperbox. -/
private theorem fin3_hyperbox_affine_max_witness :
    let center : Fin 3 → ℝ := fun | 0 => 1 | 1 => -2 | 2 => 4
    let radius : Fin 3 → ℝ := fun | 0 => 3 / 2 | 1 => 5 / 2 | 2 => 1
    let c : Fin 3 → ℝ := fun | 0 => 2 | 1 => -3 | 2 => 0
    let ξStar : Fin 3 → ℝ := hyperboxVertex center radius (optSignDir c)
    let ξOut : Fin 3 → ℝ := fun | 0 => 3 | 1 => -2 | 2 => 4
    ξStar ∈ (hyperboxSet center radius).extremePoints ℝ ∧
      ξOut ∉ hyperboxSet center radius ∧
      sSup ((fun ξ ↦ 1 + c ⬝ᵥ ξ) '' hyperboxSet center radius) = 39 / 2 := by
  dsimp only
  have hr : (0 : Fin 3 → ℝ) ≤ (fun | 0 => 3 / 2 | 1 => 5 / 2 | 2 => (1 : ℝ)) := by
    intro i; fin_cases i <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_extremePoints_hyperboxSet_iff hr]
    exact ⟨optSignDir _, optSignDir_mem _, rfl⟩
  · intro hmem
    rw [mem_hyperboxSet_iff] at hmem
    have h0 := (hmem 0).2
    norm_num at h0
  · rw [sSup_affine_hyperboxSet_eq hr]
    simp only [dotProduct, Fin.sum_univ_three]
    norm_num

end Witnesses

end PaperLib.Optimization
