module

public import PaperLib.NumericalAnalysis.FiniteElement.TaylorHood
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Uniform Structured Triangulations of the Unit Square and Zero-Mean Taylor–Hood Subspaces

Reusable Layer 3 finite element mesh infrastructure on `Vec2 = EuclideanSpace ℝ (Fin 2)` over the
unit square `(0, 1)² ⊂ ℝ²`: exact unit-square geometry (open interior, closed square, boundary
decomposition into four closed sides, top lid / wall partition, outward unit normals, and unit
Lebesgue volume), uniform `N × N` structured diagonal-split triangulations (`lowerTri`, `upperTri`,
`uniformTriMesh`, `uniformTriCellFinset`, `uniformTriCells`) with exact triangle count `2 * N ^ 2`,
exact conformity (`IsConformingTriangulation2D`), exact signed area `1 / (2 * N ^ 2)`, exact mesh
diameter `Real.sqrt 2 / N` converging to `0`, nested dyadic refinement `N ↦ 2 * N` with
Taylor–Hood subspace nesting (`V_{h_N} ≤ V_{h_{2N}}`, `V_{h_N, 0} ≤ V_{h_{2N}, 0}`,
`Q_{h_N} ≤ Q_{h_{2N}}`), and zero-mean integrable pressure subspaces `L¹₀(D, μ)` and
`Qʰ₀ = Qʰ ∩ L¹₀(D, μ)` (coinciding with `Qʰ ∩ L²₀(D, μ)` on bounded finite-measure domains) with
unique additive constant normalization and nontrivial witnesses.

## Main declarations

* Unit square geometry: `unitSquareOpen`, `unitSquareClosed`, `unitSquareBoundary`,
  `bottomEdge`, `topEdge`, `leftEdge`, `rightEdge`, `lidWallBoundary`,
  `bottomOutwardNormal`, `topOutwardNormal`, `leftOutwardNormal`, `rightOutwardNormal`,
  `isOpen_unitSquareOpen`, `closure_unitSquareOpen`, `isCompact_unitSquareClosed`,
  `volume_unitSquareOpen`, `volume_unitSquareClosed`, `unitSquareBoundary_eq_union`,
  `unitSquareBoundary_eq_topEdge_union_lidWallBoundary`, `disjoint_topEdge_lidWallBoundary`.
* Uniform `N × N` structured triangulation: `gridPoint`, `lowerTri`, `upperTri`,
  `mem_lowerTri_closedInterior_iff`, `mem_upperTri_closedInterior_iff`,
  `mem_interior_lowerTri_closedInterior_iff`, `mem_interior_upperTri_closedInterior_iff`,
  `triSignedArea2D`, `triSignedArea2D_lowerTri`, `triSignedArea2D_upperTri`,
  `uniformTriMesh`, `uniformTriCellFinset`, `uniformTriCells`, `card_uniformTriMesh`,
  `isConformingTriangulation2D_uniformTriMesh`, `diam_lowerTri_closedInterior`,
  `diam_upperTri_closedInterior`, `meshWidth_uniformTriMesh`, `tendsto_meshWidth_uniformTriMesh`.
* Dyadic refinement & Taylor–Hood nesting: `exists_dyadic_parent_uniformTriMesh`,
  `lagrangeFESubmodule_le_of_refinement`, `lagrangeFESubmodule_uniformTriCells_dyadic_le`,
  `taylorHoodVelocitySubmodule_uniformTriCells_dyadic_le`,
  `taylorHoodZeroBoundarySubmodule_uniformTriCells_dyadic_le`,
  `taylorHoodPressureSubmodule_uniformTriCells_dyadic_le`.
* Zero-mean pressure subspace: `zeroMeanSubmodule`, `taylorHoodZeroMeanPressureSubmodule`,
  `zeroMeanShift`, `zeroMeanShift_mem_zeroMeanSubmodule`,
  `eq_of_sub_eq_const_of_mem_zeroMeanSubmodule`,
  `taylorHoodZeroMeanPressureSubmodule_uniformTriCells_dyadic_le`,
  `centeredCoordZero_mem_taylorHoodZeroMeanPressureSubmodule`,
  `one_mem_taylorHoodPressure_notMem_zeroMean`.

## References

* Dmitri Lomasov, Petr Vabishchevich, *Stability analysis of the steady solution for
  incompressible lid-driven cavity flow*, arXiv:2610.21721 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace FiniteElement.TaylorHood

open PaperLib.FiniteElement.TaylorHood

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

/-! ### 1. Unit Square Geometry, Boundary Partition, Normals, and Volume -/

section UnitSquareGeometry

/-- Open unit square `(0, 1)² ⊂ Vec2`. -/
def unitSquareOpen : Set Vec2 := {x | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1}

theorem unitSquareOpen_def :
    unitSquareOpen = {x : Vec2 | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1} := rfl

@[simp, grind =] theorem mem_unitSquareOpen_iff (x : Vec2) :
    x ∈ unitSquareOpen ↔ x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1 := Iff.rfl

/-- Closed unit square `[0, 1]² ⊂ Vec2`. -/
def unitSquareClosed : Set Vec2 := {x | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1}

theorem unitSquareClosed_def :
    unitSquareClosed = {x : Vec2 | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1} := rfl

@[simp, grind =] theorem mem_unitSquareClosed_iff (x : Vec2) :
    x ∈ unitSquareClosed ↔ x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- Topological boundary `∂((0, 1)²)` of the unit square. -/
def unitSquareBoundary : Set Vec2 := frontier unitSquareOpen

theorem unitSquareBoundary_def : unitSquareBoundary = frontier unitSquareOpen := rfl

/-- Closed bottom side `[0, 1] × {0}` of the unit square. -/
def bottomEdge : Set Vec2 := {x | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 0}

theorem bottomEdge_def : bottomEdge = {x : Vec2 | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 0} := rfl

@[simp, grind =] theorem mem_bottomEdge_iff (x : Vec2) :
    x ∈ bottomEdge ↔ x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 0 := Iff.rfl

/-- Closed top side `[0, 1] × {1}` (lid) of the unit square. -/
def topEdge : Set Vec2 := {x | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 1}

theorem topEdge_def : topEdge = {x : Vec2 | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 1} := rfl

@[simp, grind =] theorem mem_topEdge_iff (x : Vec2) :
    x ∈ topEdge ↔ x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 1 := Iff.rfl

/-- Closed left side `{0} × [0, 1]` of the unit square. -/
def leftEdge : Set Vec2 := {x | x 0 = 0 ∧ x 1 ∈ Icc (0 : ℝ) 1}

theorem leftEdge_def : leftEdge = {x : Vec2 | x 0 = 0 ∧ x 1 ∈ Icc (0 : ℝ) 1} := rfl

@[simp, grind =] theorem mem_leftEdge_iff (x : Vec2) :
    x ∈ leftEdge ↔ x 0 = 0 ∧ x 1 ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- Closed right side `{1} × [0, 1]` of the unit square. -/
def rightEdge : Set Vec2 := {x | x 0 = 1 ∧ x 1 ∈ Icc (0 : ℝ) 1}

theorem rightEdge_def : rightEdge = {x : Vec2 | x 0 = 1 ∧ x 1 ∈ Icc (0 : ℝ) 1} := rfl

@[simp, grind =] theorem mem_rightEdge_iff (x : Vec2) :
    x ∈ rightEdge ↔ x 0 = 1 ∧ x 1 ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- Stationary wall portion `{x ∈ ∂((0, 1)²) | x 1 < 1}` complementing the top lid. -/
def lidWallBoundary : Set Vec2 := {x ∈ unitSquareBoundary | x 1 < 1}

theorem lidWallBoundary_def : lidWallBoundary = {x ∈ unitSquareBoundary | x 1 < 1} := rfl

@[simp, grind =] theorem mem_lidWallBoundary_iff (x : Vec2) :
    x ∈ lidWallBoundary ↔ x ∈ unitSquareBoundary ∧ x 1 < 1 := Iff.rfl

/-- Outward unit normal `(0, -1)` on the bottom edge `y = 0`. -/
def bottomOutwardNormal : Vec2 := vec2 0 (-1)

/-- Outward unit normal `(0, 1)` on the top edge `y = 1`. -/
def topOutwardNormal : Vec2 := vec2 0 1

/-- Outward unit normal `(-1, 0)` on the left edge `x = 0`. -/
def leftOutwardNormal : Vec2 := vec2 (-1) 0

/-- Outward unit normal `(1, 0)` on the right edge `x = 1`. -/
def rightOutwardNormal : Vec2 := vec2 1 0

private lemma norm_eq_one_of_sq {u : Vec2} (h : ‖u‖ ^ 2 = 1) : ‖u‖ = 1 := by
  nlinarith [norm_nonneg u]

@[simp] theorem norm_bottomOutwardNormal : ‖bottomOutwardNormal‖ = 1 :=
  norm_eq_one_of_sq (by rw [bottomOutwardNormal, norm_vec2_sq]; norm_num)

@[simp] theorem norm_topOutwardNormal : ‖topOutwardNormal‖ = 1 :=
  norm_eq_one_of_sq (by rw [topOutwardNormal, norm_vec2_sq]; norm_num)

@[simp] theorem norm_leftOutwardNormal : ‖leftOutwardNormal‖ = 1 :=
  norm_eq_one_of_sq (by rw [leftOutwardNormal, norm_vec2_sq]; norm_num)

@[simp] theorem norm_rightOutwardNormal : ‖rightOutwardNormal‖ = 1 :=
  norm_eq_one_of_sq (by rw [rightOutwardNormal, norm_vec2_sq]; norm_num)

private def vec2HomeoProd : Vec2 ≃ₜ ℝ × ℝ where
  toFun x := (x 0, x 1)
  invFun p := vec2 p.1 p.2
  left_inv x := vec2_eta x
  right_inv _ := rfl
  continuous_toFun := (PiLp.continuous_apply 2 _ (0 : Fin 2)).prodMk
    (PiLp.continuous_apply 2 _ (1 : Fin 2))
  continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_fst, continuous_snd])

/-- The open unit square `(0, 1)²` is open in `Vec2`. -/
theorem isOpen_unitSquareOpen : IsOpen unitSquareOpen :=
  (isOpen_Ioo.prod isOpen_Ioo).preimage vec2HomeoProd.continuous

/-- The open unit square `(0, 1)²` is measurable in `Vec2`. -/
theorem measurableSet_unitSquareOpen : MeasurableSet unitSquareOpen :=
  isOpen_unitSquareOpen.measurableSet

/-- The closure of `(0, 1)²` in `Vec2` is the closed unit square `[0, 1]²`. -/
@[simp] theorem closure_unitSquareOpen : closure unitSquareOpen = unitSquareClosed := by
  change closure (vec2HomeoProd ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) = _
  rw [← vec2HomeoProd.preimage_closure, closure_prod_eq, closure_Ioo (zero_ne_one' ℝ)]; rfl

/-- The closed unit square `[0, 1]²` is compact in `Vec2`. -/
theorem isCompact_unitSquareClosed : IsCompact unitSquareClosed := by
  have heq : unitSquareClosed = vec2HomeoProd.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    ext x; exact ⟨fun hx ↦ ⟨(x 0, x 1), hx, vec2_eta x⟩, fun ⟨_, hp, hpx⟩ ↦ hpx ▸ hp⟩
  rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).image vec2HomeoProd.symm.continuous

/-- The closed unit square `[0, 1]²` is closed in `Vec2`. -/
theorem isClosed_unitSquareClosed : IsClosed unitSquareClosed :=
  isCompact_unitSquareClosed.isClosed

/-- The closed unit square `[0, 1]²` is measurable in `Vec2`. -/
theorem measurableSet_unitSquareClosed : MeasurableSet unitSquareClosed :=
  isClosed_unitSquareClosed.measurableSet

private lemma volume_coord_box (s₀ s₁ : Set ℝ) (hs₀ : MeasurableSet s₀) (hs₁ : MeasurableSet s₁) :
    (volume : Measure Vec2) {x | x 0 ∈ s₀ ∧ x 1 ∈ s₁} = volume s₀ * volume s₁ := by
  let rect : Set (Fin 2 → ℝ) := univ.pi fun i ↦ if i = 0 then s₀ else s₁
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' rect =
      {x : Vec2 | x 0 ∈ s₀ ∧ x 1 ∈ s₁} := by ext x; simp [rect, Fin.forall_fin_two]
  have hm : MeasurableSet rect := MeasurableSet.univ_pi fun i ↦ by split_ifs <;> assumption
  rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    hm.nullMeasurableSet]
  change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) rect = _
  rw [Measure.pi_pi]; simp [Fin.prod_univ_two]

/-- The open unit square `(0, 1)²` has Lebesgue measure `1`. -/
@[simp] theorem volume_unitSquareOpen : (volume : Measure Vec2) unitSquareOpen = 1 := by
  rw [unitSquareOpen_def, volume_coord_box _ _ measurableSet_Ioo measurableSet_Ioo,
    Real.volume_Ioo]; norm_num

/-- The closed unit square `[0, 1]²` has Lebesgue measure `1`. -/
@[simp] theorem volume_unitSquareClosed : (volume : Measure Vec2) unitSquareClosed = 1 := by
  rw [unitSquareClosed_def, volume_coord_box _ _ measurableSet_Icc measurableSet_Icc,
    Real.volume_Icc]; norm_num

/-- Explicit characterization of `∂((0, 1)²)` as the union of its four closed sides. -/
theorem unitSquareBoundary_eq_union :
    unitSquareBoundary = bottomEdge ∪ topEdge ∪ leftEdge ∪ rightEdge := by
  ext x
  rw [unitSquareBoundary_def, frontier, closure_unitSquareOpen, isOpen_unitSquareOpen.interior_eq]
  simp only [Set.mem_sdiff, mem_unitSquareClosed_iff, mem_unitSquareOpen_iff, mem_union,
    mem_bottomEdge_iff, mem_topEdge_iff, mem_leftEdge_iff, mem_rightEdge_iff, mem_Icc, mem_Ioo]
  constructor
  · rintro ⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, hnot⟩
    by_cases hy0 : x 1 = 0
    · exact Or.inl (Or.inl (Or.inl ⟨⟨h0l, h0u⟩, hy0⟩))
    · by_cases hy1 : x 1 = 1
      · exact Or.inl (Or.inl (Or.inr ⟨⟨h0l, h0u⟩, hy1⟩))
      · by_cases hx0 : x 0 = 0
        · exact Or.inl (Or.inr ⟨hx0, ⟨h1l, h1u⟩⟩)
        · by_cases hx1 : x 0 = 1
          · exact Or.inr ⟨hx1, ⟨h1l, h1u⟩⟩
          · exact False.elim (hnot ⟨⟨lt_of_le_of_ne h0l (Ne.symm hx0), lt_of_le_of_ne h0u hx1⟩,
              ⟨lt_of_le_of_ne h1l (Ne.symm hy0), lt_of_le_of_ne h1u hy1⟩⟩)
  · rintro (((⟨⟨h0l, h0u⟩, hy⟩ | ⟨⟨h0l, h0u⟩, hy⟩) | ⟨hx, ⟨h1l, h1u⟩⟩) | ⟨hx, ⟨h1l, h1u⟩⟩) <;>
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, fun h ↦ by linarith⟩

/-- Membership in `unitSquareBoundary` via `[0, 1]²` coordinates with at least one on `{0, 1}`. -/
@[simp, grind =] theorem mem_unitSquareBoundary_iff (x : Vec2) :
    x ∈ unitSquareBoundary ↔
      x ∈ unitSquareClosed ∧ (x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1) := by
  rw [unitSquareBoundary_eq_union]
  simp only [mem_union, mem_bottomEdge_iff, mem_topEdge_iff, mem_leftEdge_iff, mem_rightEdge_iff,
    mem_unitSquareClosed_iff, mem_Icc]
  constructor
  · rintro (((⟨h0, hy⟩ | ⟨h0, hy⟩) | ⟨hx, h1⟩) | ⟨hx, h1⟩)
    · exact ⟨⟨h0, by linarith, by linarith⟩, Or.inr (Or.inr (Or.inl hy))⟩
    · exact ⟨⟨h0, by linarith, by linarith⟩, Or.inr (Or.inr (Or.inr hy))⟩
    · exact ⟨⟨⟨by linarith, by linarith⟩, h1⟩, Or.inl hx⟩
    · exact ⟨⟨⟨by linarith, by linarith⟩, h1⟩, Or.inr (Or.inl hx)⟩
  · rintro ⟨⟨h0, h1⟩, h | h | h | h⟩
    · exact Or.inl (Or.inr ⟨h, h1⟩)
    · exact Or.inr ⟨h, h1⟩
    · exact Or.inl (Or.inl (Or.inl ⟨h0, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨h0, h⟩))

/-- The top edge `topEdge` equals `{x ∈ unitSquareBoundary | x 1 = 1}`. -/
theorem topEdge_eq_boundary_filter : topEdge = {x ∈ unitSquareBoundary | x 1 = 1} := by
  ext x
  simp only [mem_topEdge_iff, mem_ofPred_eq, mem_unitSquareBoundary_iff, mem_unitSquareClosed_iff,
    mem_Icc]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨⟨⟨h0, ⟨by linarith, by linarith⟩⟩, Or.inr (Or.inr (Or.inr h1))⟩, h1⟩,
    fun ⟨⟨⟨h0, _⟩, _⟩, h1⟩ ↦ ⟨h0, h1⟩⟩

/-- Exact partition of `unitSquareBoundary` into the top lid `topEdge` and `lidWallBoundary`. -/
theorem unitSquareBoundary_eq_topEdge_union_lidWallBoundary :
    unitSquareBoundary = topEdge ∪ lidWallBoundary := by
  ext x
  simp only [mem_union, mem_topEdge_iff, mem_lidWallBoundary_iff, mem_unitSquareBoundary_iff,
    mem_unitSquareClosed_iff, mem_Icc]
  constructor
  · rintro ⟨⟨h0, h1l, h1u⟩, hside⟩
    rcases lt_or_eq_of_le h1u with hlt | heq
    · exact Or.inr ⟨⟨⟨h0, h1l, h1u⟩, hside⟩, hlt⟩
    · exact Or.inl ⟨h0, heq⟩
  · rintro (⟨h0, h1⟩ | ⟨hb, _⟩)
    · exact ⟨⟨h0, by linarith, by linarith⟩, Or.inr (Or.inr (Or.inr h1))⟩
    · exact hb

/-- The top lid `topEdge` and the remaining walls `lidWallBoundary` are disjoint. -/
theorem disjoint_topEdge_lidWallBoundary : Disjoint topEdge lidWallBoundary :=
  Set.disjoint_left.mpr fun _ htop hwall ↦ by linarith [htop.2, hwall.2]

end UnitSquareGeometry

/-! ### 2. Uniform `N × N` Structured Triangulation of `[0, 1]²` -/

section UniformTriMesh

/-- Grid vertex `(i / N, j / N) ∈ Vec2` on the uniform `N × N` lattice. -/
noncomputable def gridPoint (N i j : ℕ) : Vec2 := vec2 ((i : ℝ) / N) ((j : ℝ) / N)

theorem gridPoint_def (N i j : ℕ) : gridPoint N i j = vec2 ((i : ℝ) / N) ((j : ℝ) / N) := rfl

@[simp, grind =] theorem gridPoint_zero (N i j : ℕ) : gridPoint N i j 0 = (i : ℝ) / N := rfl

@[simp, grind =] theorem gridPoint_one (N i j : ℕ) : gridPoint N i j 1 = (j : ℝ) / N := rfl

private lemma eq_gridPoint_of_coords {N a b : ℕ} {x : Vec2}
    (h0 : x 0 = (a : ℝ) / N) (h1 : x 1 = (b : ℝ) / N) : x = gridPoint N a b := by
  ext k; fin_cases k <;> simp [gridPoint, h0, h1]

private lemma affineIndependent_gridTri (N : ℕ) (hN : 0 < N) (i j : Fin N) (isUpper : Bool) :
    AffineIndependent ℝ (if isUpper then
      ![gridPoint N i j, gridPoint N (i + 1) (j + 1), gridPoint N i (j + 1)]
      else ![gridPoint N i j, gridPoint N (i + 1) j, gridPoint N (i + 1) (j + 1)]) := by
  have hinv : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_pos.mpr hN).ne'
  have hi : ((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ := by
    field_simp [Nat.cast_ne_zero.mpr hN.ne']; ring
  have hj : ((j : ℝ) + 1) / (N : ℝ) - (j : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ := by
    field_simp [Nat.cast_ne_zero.mpr hN.ne']; ring
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3),
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
  refine Fintype.linearIndependent_iff.mpr fun g hg k ↦ ?_
  have h0 := congrArg (fun u : Vec2 ↦ u 0) hg; have h1 := congrArg (fun u : Vec2 ↦ u 1) hg
  cases isUpper
  · simp only [Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_two, finSuccAboveEquiv_apply,
      Fin.succAbove_zero, Function.comp_apply, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul] at h0 h1
    change g 0 * (gridPoint N (i + 1) j 0 - gridPoint N i j 0) +
      g 1 * (gridPoint N (i + 1) (j + 1) 0 - gridPoint N i j 0) = 0 at h0
    change g 0 * (gridPoint N (i + 1) j 1 - gridPoint N i j 1) +
      g 1 * (gridPoint N (i + 1) (j + 1) 1 - gridPoint N i j 1) = 0 at h1
    simp only [gridPoint_zero, gridPoint_one, Nat.cast_add, Nat.cast_one, sub_self, mul_zero,
      zero_add, hi, hj] at h0 h1
    have hg1 : g 1 = 0 := (mul_eq_zero.mp h1).resolve_right hinv
    have hg0 : g 0 = 0 := (mul_eq_zero.mp (by nlinarith : g 0 * (N : ℝ)⁻¹ = 0)).resolve_right hinv
    fin_cases k <;> assumption
  · simp only [↓reduceIte, Fin.sum_univ_two, finSuccAboveEquiv_apply, Fin.succAbove_zero,
      Function.comp_apply, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      PiLp.zero_apply, smul_eq_mul] at h0 h1
    change g 0 * (gridPoint N (i + 1) (j + 1) 0 - gridPoint N i j 0) +
      g 1 * (gridPoint N i (j + 1) 0 - gridPoint N i j 0) = 0 at h0
    change g 0 * (gridPoint N (i + 1) (j + 1) 1 - gridPoint N i j 1) +
      g 1 * (gridPoint N i (j + 1) 1 - gridPoint N i j 1) = 0 at h1
    simp only [gridPoint_zero, gridPoint_one, Nat.cast_add, Nat.cast_one, sub_self, mul_zero,
      add_zero, hi, hj] at h0 h1
    have hg0 : g 0 = 0 := (mul_eq_zero.mp h0).resolve_right hinv
    have hg1 : g 1 = 0 := (mul_eq_zero.mp (by nlinarith : g 1 * (N : ℝ)⁻¹ = 0)).resolve_right hinv
    fin_cases k <;> assumption

/-- Lower-right triangle of cell `(i, j)` in the uniform `N × N` triangulation, with vertices
`(i/N, j/N)`, `((i+1)/N, j/N)`, and `((i+1)/N, (j+1)/N)`. -/
noncomputable def lowerTri (N : ℕ) (hN : 0 < N) (i j : Fin N) : Affine.Triangle ℝ Vec2 where
  points := ![gridPoint N i j, gridPoint N (i + 1) j, gridPoint N (i + 1) (j + 1)]
  independent := by simpa using affineIndependent_gridTri N hN i j false

/-- Upper-left triangle of cell `(i, j)` in the uniform `N × N` triangulation, with vertices
`(i/N, j/N)`, `((i+1)/N, (j+1)/N)`, and `(i/N, (j+1)/N)`. -/
noncomputable def upperTri (N : ℕ) (hN : 0 < N) (i j : Fin N) : Affine.Triangle ℝ Vec2 where
  points := ![gridPoint N i j, gridPoint N (i + 1) (j + 1), gridPoint N i (j + 1)]
  independent := by simpa using affineIndependent_gridTri N hN i j true

@[simp] theorem lowerTri_points_zero (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    (lowerTri N hN i j).points 0 = gridPoint N i j := rfl

@[simp] theorem lowerTri_points_one (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    (lowerTri N hN i j).points 1 = gridPoint N (i + 1) j := rfl

@[simp] theorem lowerTri_points_two (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    (lowerTri N hN i j).points 2 = gridPoint N (i + 1) (j + 1) := rfl

@[simp] theorem upperTri_points_zero (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    (upperTri N hN i j).points 0 = gridPoint N i j := rfl

@[simp] theorem upperTri_points_one (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    (upperTri N hN i j).points 1 = gridPoint N (i + 1) (j + 1) := rfl

@[simp] theorem upperTri_points_two (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    (upperTri N hN i j).points 2 = gridPoint N i (j + 1) := rfl

/-- Signed area of a planar affine triangle `T : Affine.Triangle ℝ Vec2`: half the `2 × 2`
determinant of `T.points 1 - T.points 0` and `T.points 2 - T.points 0`. -/
noncomputable def triSignedArea2D (T : Affine.Triangle ℝ Vec2) : ℝ :=
  (((T.points 1 0 - T.points 0 0) * (T.points 2 1 - T.points 0 1)) -
   ((T.points 2 0 - T.points 0 0) * (T.points 1 1 - T.points 0 1))) / 2

theorem triSignedArea2D_def (T : Affine.Triangle ℝ Vec2) :
    triSignedArea2D T =
      (((T.points 1 0 - T.points 0 0) * (T.points 2 1 - T.points 0 1)) -
       ((T.points 2 0 - T.points 0 0) * (T.points 1 1 - T.points 0 1))) / 2 := rfl

/-- Every lower-right triangle in `uniformTriMesh N hN` has exact signed area `1 / (2 N²)`. -/
@[simp] theorem triSignedArea2D_lowerTri (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    triSignedArea2D (lowerTri N hN i j) = 1 / (2 * (N : ℝ) ^ 2) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [triSignedArea2D_def, lowerTri_points_zero, lowerTri_points_one, lowerTri_points_two,
    gridPoint_zero, gridPoint_one, Nat.cast_add, Nat.cast_one]
  field_simp [hNne]; ring

/-- Every upper-left triangle in `uniformTriMesh N hN` has exact signed area `1 / (2 N²)`. -/
@[simp] theorem triSignedArea2D_upperTri (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    triSignedArea2D (upperTri N hN i j) = 1 / (2 * (N : ℝ) ^ 2) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [triSignedArea2D_def, upperTri_points_zero, upperTri_points_one, upperTri_points_two,
    gridPoint_zero, gridPoint_one, Nat.cast_add, Nat.cast_one]
  field_simp [hNne]; ring

private lemma affineCombination_fin3_eq {p : Fin 3 → Vec2} {w : Fin 3 → ℝ}
    (hw : ∑ k : Fin 3, w k = 1) :
    Finset.univ.affineCombination ℝ p w = w 0 • p 0 + w 1 • p 1 + w 2 • p 2 := by
  rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw 0,
    Finset.weightedVSubOfPoint_apply]
  simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, Fin.sum_univ_three]

private lemma mem_closedInterior_iff_exists_bary {T : Affine.Triangle ℝ Vec2} {x : Vec2} :
    x ∈ T.closedInterior ↔
      ∃ w : Fin 3 → ℝ, (∀ k, 0 ≤ w k) ∧ (w 0 + w 1 + w 2 = 1) ∧
        w 0 • T.points 0 + w 1 • T.points 1 + w 2 • T.points 2 = x := by
  rw [← T.convexHull_eq_closedInterior, convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hw_nonneg, hw_sum, hcomb⟩
    let w' : Fin 3 → ℝ := fun k ↦ if k ∈ s then w k else 0
    have hw'_nonneg : ∀ k, 0 ≤ w' k := fun k ↦ by
      by_cases hk : k ∈ s
      · simp only [w', hk, ↓reduceIte]; exact hw_nonneg k hk
      · simp only [w', hk, ↓reduceIte, le_rfl]
    have hw'_sum : ∑ k : Fin 3, w' k = 1 := by
      rw [← hw_sum]; simp [w', Finset.sum_ite_mem]
    refine ⟨w', hw'_nonneg, by rwa [Fin.sum_univ_three] at hw'_sum, ?_⟩
    rw [← affineCombination_fin3_eq hw'_sum, ← hcomb,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw'_sum 0,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum 0,
      Finset.weightedVSubOfPoint_apply, Finset.weightedVSubOfPoint_apply]
    simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, w', ite_smul, zero_smul,
      Finset.sum_ite_mem, Finset.univ_inter]
  · rintro ⟨w, hw_nonneg, hw_sum, hcomb⟩
    have hsum : ∑ k : Fin 3, w k = 1 := by rw [Fin.sum_univ_three]; exact hw_sum
    exact ⟨Finset.univ, w, fun k _ ↦ hw_nonneg k, hsum,
      by rw [affineCombination_fin3_eq hsum, hcomb]⟩

private lemma bary_coords_mem_closedInterior {T : Affine.Triangle ℝ Vec2} {x : Vec2}
    (w0 w1 w2 : ℝ) (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (hsum : w0 + w1 + w2 = 1)
    (hx0 : w0 * T.points 0 0 + w1 * T.points 1 0 + w2 * T.points 2 0 = x 0)
    (hx1 : w0 * T.points 0 1 + w1 * T.points 1 1 + w2 * T.points 2 1 = x 1) :
    x ∈ T.closedInterior := by
  refine mem_closedInterior_iff_exists_bary.mpr ⟨![w0, w1, w2], fun k ↦ ?_, hsum, ?_⟩
  · fin_cases k <;> assumption
  · ext k; fin_cases k
    · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hx0
    · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hx1

/-- Coordinate-inequality characterization of the closed interior of `lowerTri N hN i j`. -/
theorem mem_lowerTri_closedInterior_iff {N : ℕ} (hN : 0 < N) (i j : Fin N) (x : Vec2) :
    x ∈ (lowerTri N hN i j).closedInterior ↔
      (i : ℝ) / N ≤ x 0 ∧ x 0 ≤ ((i : ℝ) + 1) / N ∧
      (j : ℝ) / N ≤ x 1 ∧ x 1 ≤ ((j : ℝ) + 1) / N ∧
      x 1 - (j : ℝ) / N ≤ x 0 - (i : ℝ) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  constructor
  · intro hx; obtain ⟨w, hw, hsum, hcomb⟩ := mem_closedInterior_iff_exists_bary.mp hx
    have h0 := congrArg (fun u : Vec2 ↦ u 0) hcomb
    have h1 := congrArg (fun u : Vec2 ↦ u 1) hcomb
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lowerTri_points_zero,
      lowerTri_points_one, lowerTri_points_two, gridPoint_zero, gridPoint_one,
      Nat.cast_add, Nat.cast_one] at h0 h1
    have h0' : x 0 - (i : ℝ) / N = (w 1 + w 2) / N := by
      have hm : (w 0 + w 1 + w 2) * ((i : ℝ) / N) = (i : ℝ) / N := by rw [hsum, one_mul]
      have : w 0 * ((i : ℝ) / N) + w 1 * (((i : ℝ) + 1) / N) + w 2 * (((i : ℝ) + 1) / N) -
          (w 0 + w 1 + w 2) * ((i : ℝ) / N) = (w 1 + w 2) / N := by ring
      linarith
    have h1' : x 1 - (j : ℝ) / N = w 2 / N := by
      have hm : (w 0 + w 1 + w 2) * ((j : ℝ) / N) = (j : ℝ) / N := by rw [hsum, one_mul]
      have : w 0 * ((j : ℝ) / N) + w 1 * ((j : ℝ) / N) + w 2 * (((j : ℝ) + 1) / N) -
          (w 0 + w 1 + w 2) * ((j : ℝ) / N) = w 2 / N := by ring
      linarith
    have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2
    have hdivi := add_div (i : ℝ) 1 N; have hdivj := add_div (j : ℝ) 1 N
    exact ⟨by linarith [div_nonneg (by linarith : 0 ≤ w 1 + w 2) hNpos.le],
      by linarith [div_le_div_of_nonneg_right (by linarith : w 1 + w 2 ≤ 1) hNpos.le],
      by linarith [div_nonneg hw2 hNpos.le],
      by linarith [div_le_div_of_nonneg_right (by linarith : w 2 ≤ 1) hNpos.le],
      by linarith [div_le_div_of_nonneg_right (by linarith : w 2 ≤ w 1 + w 2) hNpos.le]⟩
  · rintro ⟨hx0l, hx0u, hx1l, _, hdiag⟩
    have hle : x 0 - (i : ℝ) / N ≤ 1 / N := by linarith [add_div (i : ℝ) 1 N]
    have hNle : (N : ℝ) * (x 0 - (i : ℝ) / N) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hle hNpos.le).trans (by field_simp [hNpos.ne']; rfl)
    refine bary_coords_mem_closedInterior (1 - N * (x 0 - (i : ℝ) / N))
      (N * ((x 0 - (i : ℝ) / N) - (x 1 - (j : ℝ) / N))) (N * (x 1 - (j : ℝ) / N))
      (by linarith) (mul_nonneg hNpos.le (by linarith)) (mul_nonneg hNpos.le (by linarith))
      (by ring) ?_ ?_ <;>
    · simp only [lowerTri_points_zero, lowerTri_points_one, lowerTri_points_two,
        gridPoint_zero, gridPoint_one, Nat.cast_add, Nat.cast_one]
      field_simp [hNpos.ne']; ring

/-- Coordinate-inequality characterization of the closed interior of `upperTri N hN i j`. -/
theorem mem_upperTri_closedInterior_iff {N : ℕ} (hN : 0 < N) (i j : Fin N) (x : Vec2) :
    x ∈ (upperTri N hN i j).closedInterior ↔
      (i : ℝ) / N ≤ x 0 ∧ x 0 ≤ ((i : ℝ) + 1) / N ∧
      (j : ℝ) / N ≤ x 1 ∧ x 1 ≤ ((j : ℝ) + 1) / N ∧
      x 0 - (i : ℝ) / N ≤ x 1 - (j : ℝ) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  constructor
  · intro hx; obtain ⟨w, hw, hsum, hcomb⟩ := mem_closedInterior_iff_exists_bary.mp hx
    have h0 := congrArg (fun u : Vec2 ↦ u 0) hcomb
    have h1 := congrArg (fun u : Vec2 ↦ u 1) hcomb
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, upperTri_points_zero,
      upperTri_points_one, upperTri_points_two, gridPoint_zero, gridPoint_one,
      Nat.cast_add, Nat.cast_one] at h0 h1
    have h0' : x 0 - (i : ℝ) / N = w 1 / N := by
      have hm : (w 0 + w 1 + w 2) * ((i : ℝ) / N) = (i : ℝ) / N := by rw [hsum, one_mul]
      have : w 0 * ((i : ℝ) / N) + w 1 * (((i : ℝ) + 1) / N) + w 2 * ((i : ℝ) / N) -
          (w 0 + w 1 + w 2) * ((i : ℝ) / N) = w 1 / N := by ring
      linarith
    have h1' : x 1 - (j : ℝ) / N = (w 1 + w 2) / N := by
      have hm : (w 0 + w 1 + w 2) * ((j : ℝ) / N) = (j : ℝ) / N := by rw [hsum, one_mul]
      have : w 0 * ((j : ℝ) / N) + w 1 * (((j : ℝ) + 1) / N) + w 2 * (((j : ℝ) + 1) / N) -
          (w 0 + w 1 + w 2) * ((j : ℝ) / N) = (w 1 + w 2) / N := by ring
      linarith
    have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2
    have hdivi := add_div (i : ℝ) 1 N; have hdivj := add_div (j : ℝ) 1 N
    exact ⟨by linarith [div_nonneg hw1 hNpos.le],
      by linarith [div_le_div_of_nonneg_right (by linarith : w 1 ≤ 1) hNpos.le],
      by linarith [div_nonneg (by linarith : 0 ≤ w 1 + w 2) hNpos.le],
      by linarith [div_le_div_of_nonneg_right (by linarith : w 1 + w 2 ≤ 1) hNpos.le],
      by linarith [div_le_div_of_nonneg_right (by linarith : w 1 ≤ w 1 + w 2) hNpos.le]⟩
  · rintro ⟨hx0l, _, hx1l, hx1u, hdiag⟩
    have hle : x 1 - (j : ℝ) / N ≤ 1 / N := by linarith [add_div (j : ℝ) 1 N]
    have hNle : (N : ℝ) * (x 1 - (j : ℝ) / N) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hle hNpos.le).trans (by field_simp [hNpos.ne']; rfl)
    refine bary_coords_mem_closedInterior (1 - N * (x 1 - (j : ℝ) / N))
      (N * (x 0 - (i : ℝ) / N)) (N * ((x 1 - (j : ℝ) / N) - (x 0 - (i : ℝ) / N)))
      (by linarith) (mul_nonneg hNpos.le (by linarith)) (mul_nonneg hNpos.le (by linarith))
      (by ring) ?_ ?_ <;>
    · simp only [upperTri_points_zero, upperTri_points_one, upperTri_points_two,
        gridPoint_zero, gridPoint_one, Nat.cast_add, Nat.cast_one]
      field_simp [hNpos.ne']; ring

private lemma mem_interior_halfspace_tri_iff {a₀ b₀ a₁ b₁ : ℝ} {s : Set Vec2} (sign : ℝ)
    (hsign : sign ≠ 0)
    (hs : ∀ x, x ∈ s ↔ a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧
      sign * ((x 1 - a₁) - (x 0 - a₀)) ≤ 0) (x : Vec2) :
    x ∈ interior s ↔ a₀ < x 0 ∧ x 0 < b₀ ∧ a₁ < x 1 ∧ x 1 < b₁ ∧
      sign * ((x 1 - a₁) - (x 0 - a₀)) < 0 := by
  constructor
  · intro hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hmem : ∀ δ : Vec2, ‖δ‖ < r → x + δ ∈ s := fun δ hδ ↦
      interior_subset (hball (by simpa [Metric.mem_ball, dist_eq_norm]))
    have hnorm : ∀ a b : ℝ, a ^ 2 + b ^ 2 < r ^ 2 → ‖vec2 a b‖ < r := fun a b h ↦ by
      have hsq : ‖vec2 a b‖ ^ 2 < r ^ 2 := by rwa [norm_vec2_sq]
      nlinarith [norm_nonneg (vec2 a b)]
    have hp0 := (hs _).mp (hmem _ (hnorm (r / 2) 0 (by nlinarith)))
    have hm0 := (hs _).mp (hmem _ (hnorm (-(r / 2)) 0 (by nlinarith)))
    have hp1 := (hs _).mp (hmem _ (hnorm 0 (r / 2) (by nlinarith)))
    have hm1 := (hs _).mp (hmem _ (hnorm 0 (-(r / 2)) (by nlinarith)))
    simp only [PiLp.add_apply, vec2_zero, vec2_one, add_zero] at hp0 hm0 hp1 hm1
    have hstrict : sign * ((x 1 - a₁) - (x 0 - a₀)) < 0 := by
      rcases lt_or_gt_of_ne hsign with hneg | hpos <;> nlinarith [hm1.2.2.2.2, hp1.2.2.2.2]
    exact ⟨by linarith, by linarith, by linarith, by linarith, hstrict⟩
  · intro hx
    let U : Set Vec2 := {y | a₀ < y 0 ∧ y 0 < b₀ ∧ a₁ < y 1 ∧ y 1 < b₁ ∧
      sign * ((y 1 - a₁) - (y 0 - a₀)) < 0}
    have c0 : Continuous (fun y : Vec2 ↦ y 0) := PiLp.continuous_apply 2 _ (0 : Fin 2)
    have c1 : Continuous (fun y : Vec2 ↦ y 1) := PiLp.continuous_apply 2 _ (1 : Fin 2)
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const c0).inter <| (isOpen_lt c0 continuous_const).inter <|
      (isOpen_lt continuous_const c1).inter <| (isOpen_lt c1 continuous_const).inter <|
      isOpen_lt (continuous_const.mul ((c1.sub continuous_const).sub (c0.sub continuous_const)))
        continuous_const
    exact mem_interior.mpr ⟨U, fun y hy ↦ (hs y).mpr
      ⟨hy.1.le, hy.2.1.le, hy.2.2.1.le, hy.2.2.2.1.le, hy.2.2.2.2.le⟩, hU_open, hx⟩

/-- Strict-inequality characterization of the topological interior of `lowerTri N hN i j`. -/
theorem mem_interior_lowerTri_closedInterior_iff {N : ℕ} (hN : 0 < N) (i j : Fin N) (x : Vec2) :
    x ∈ interior (lowerTri N hN i j).closedInterior ↔
      (i : ℝ) / N < x 0 ∧ x 0 < ((i : ℝ) + 1) / N ∧
      (j : ℝ) / N < x 1 ∧ x 1 < ((j : ℝ) + 1) / N ∧
      x 1 - (j : ℝ) / N < x 0 - (i : ℝ) / N := by
  have h := mem_interior_halfspace_tri_iff (a₀ := (i : ℝ) / N) (b₀ := ((i : ℝ) + 1) / N)
    (a₁ := (j : ℝ) / N) (b₁ := ((j : ℝ) + 1) / N) 1 one_ne_zero (fun y ↦ by
      rw [mem_lowerTri_closedInterior_iff hN]
      exact ⟨fun ⟨a, b, c, d, e⟩ ↦ ⟨a, b, c, d, by linarith⟩,
        fun ⟨a, b, c, d, e⟩ ↦ ⟨a, b, c, d, by linarith⟩⟩) x
  rw [h]; exact ⟨fun ⟨a, b, c, d, e⟩ ↦ ⟨a, b, c, d, by linarith⟩,
    fun ⟨a, b, c, d, e⟩ ↦ ⟨a, b, c, d, by linarith⟩⟩

/-- Strict-inequality characterization of the topological interior of `upperTri N hN i j`. -/
theorem mem_interior_upperTri_closedInterior_iff {N : ℕ} (hN : 0 < N) (i j : Fin N) (x : Vec2) :
    x ∈ interior (upperTri N hN i j).closedInterior ↔
      (i : ℝ) / N < x 0 ∧ x 0 < ((i : ℝ) + 1) / N ∧
      (j : ℝ) / N < x 1 ∧ x 1 < ((j : ℝ) + 1) / N ∧
      x 0 - (i : ℝ) / N < x 1 - (j : ℝ) / N := by
  have h := mem_interior_halfspace_tri_iff (a₀ := (i : ℝ) / N) (b₀ := ((i : ℝ) + 1) / N)
    (a₁ := (j : ℝ) / N) (b₁ := ((j : ℝ) + 1) / N) (-1) (by norm_num) (fun y ↦ by
      rw [mem_upperTri_closedInterior_iff hN]
      exact ⟨fun ⟨a, b, c, d, e⟩ ↦ ⟨a, b, c, d, by linarith⟩,
        fun ⟨a, b, c, d, e⟩ ↦ ⟨a, b, c, d, by linarith⟩⟩) x
  rw [h]; exact ⟨fun ⟨a, b, c, d, e⟩ ↦ ⟨a, b, c, d, by linarith⟩,
    fun ⟨a, b, c, d, e⟩ ↦ ⟨a, b, c, d, by linarith⟩⟩

/-- Indexed triangle map `(i, j, b) ↦ upperTri` if `b = true`, else `lowerTri`. -/
noncomputable def meshTriOfIdx (N : ℕ) (hN : 0 < N) (idx : Fin N × Fin N × Bool) :
    Affine.Triangle ℝ Vec2 :=
  if idx.2.2 then upperTri N hN idx.1 idx.2.1 else lowerTri N hN idx.1 idx.2.1

theorem meshTriOfIdx_injective (N : ℕ) (hN : 0 < N) : Function.Injective (meshTriOfIdx N hN) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rintro ⟨i₁, j₁, b₁⟩ ⟨i₂, j₂, b₂⟩ h
  have hp0 := congrArg (fun T : Affine.Triangle ℝ Vec2 ↦ T.points 0) h
  have hp1 := congrArg (fun T : Affine.Triangle ℝ Vec2 ↦ T.points 1) h
  have hi : i₁ = i₂ := by
    have h0 := congrArg (fun u : Vec2 ↦ u 0) hp0
    cases b₁ <;> cases b₂ <;> simp only [meshTriOfIdx, Bool.false_eq_true, ↓reduceIte,
      lowerTri_points_zero, upperTri_points_zero, gridPoint_zero] at h0 <;>
    exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hNpos.ne').mp h0))
  have hj : j₁ = j₂ := by
    have h1 := congrArg (fun u : Vec2 ↦ u 1) hp0
    cases b₁ <;> cases b₂ <;> simp only [meshTriOfIdx, Bool.false_eq_true, ↓reduceIte,
      lowerTri_points_zero, upperTri_points_zero, gridPoint_one] at h1 <;>
    exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hNpos.ne').mp h1))
  subst hi; subst hj
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂ <;> try rfl
    all_goals
      exfalso; have h1 := congrArg (fun u : Vec2 ↦ u 1) hp1
      simp only [meshTriOfIdx, Bool.false_eq_true, ↓reduceIte, lowerTri_points_one,
        upperTri_points_one, gridPoint_one, Nat.cast_add, Nat.cast_one] at h1
      linarith [(div_left_inj₀ hNpos.ne').mp h1]
  subst hb; rfl

/-- The uniform `N × N` structured diagonal-split triangular mesh of `[0, 1]²`, consisting of
`2 N²` affine triangles. -/
noncomputable def uniformTriMesh (N : ℕ) (hN : 0 < N) : Finset (Affine.Triangle ℝ Vec2) := by
  classical
  exact Finset.univ.image (meshTriOfIdx N hN)

/-- Set of closed triangle cells `{T.closedInterior | T ∈ uniformTriMesh N hN}`. -/
noncomputable def uniformTriCells (N : ℕ) (hN : 0 < N) : Set (Set Vec2) :=
  {G | ∃ T ∈ uniformTriMesh N hN, G = T.closedInterior}

theorem uniformTriCells_def (N : ℕ) (hN : 0 < N) :
    uniformTriCells N hN = {G | ∃ T ∈ uniformTriMesh N hN, G = T.closedInterior} := rfl

@[simp, grind =] theorem mem_uniformTriCells_iff {N : ℕ} (hN : 0 < N) {G : Set Vec2} :
    G ∈ uniformTriCells N hN ↔ ∃ T ∈ uniformTriMesh N hN, G = T.closedInterior := Iff.rfl

/-- Finite set of closed triangle cells `{T.closedInterior | T ∈ uniformTriMesh N hN}`. -/
noncomputable def uniformTriCellFinset (N : ℕ) (hN : 0 < N) : Finset (Set Vec2) := by
  classical exact (uniformTriMesh N hN).image (·.closedInterior)

theorem uniformTriCellFinset_def (N : ℕ) (hN : 0 < N) :
    uniformTriCellFinset N hN =
      @Finset.image _ _ (Classical.decEq (Set Vec2)) (·.closedInterior) (uniformTriMesh N hN) :=
  rfl

@[simp, grind =] theorem mem_uniformTriCellFinset_iff {N : ℕ} (hN : 0 < N) {G : Set Vec2} :
    G ∈ uniformTriCellFinset N hN ↔ ∃ T ∈ uniformTriMesh N hN, T.closedInterior = G := by
  classical exact Finset.mem_image

@[simp] theorem coe_uniformTriCellFinset (N : ℕ) (hN : 0 < N) :
    (uniformTriCellFinset N hN : Set (Set Vec2)) = uniformTriCells N hN := by
  ext G; simp [mem_uniformTriCellFinset_iff, eq_comm]

theorem lowerTri_mem_uniformTriMesh {N : ℕ} (hN : 0 < N) (i j : Fin N) :
    lowerTri N hN i j ∈ uniformTriMesh N hN := by
  classical
  exact Finset.mem_image.mpr ⟨(i, j, false), Finset.mem_univ _, rfl⟩

theorem upperTri_mem_uniformTriMesh {N : ℕ} (hN : 0 < N) (i j : Fin N) :
    upperTri N hN i j ∈ uniformTriMesh N hN := by
  classical
  exact Finset.mem_image.mpr ⟨(i, j, true), Finset.mem_univ _, rfl⟩

theorem mem_uniformTriMesh_iff {N : ℕ} (hN : 0 < N) {T : Affine.Triangle ℝ Vec2} :
    T ∈ uniformTriMesh N hN ↔
      ∃ i j : Fin N, T = lowerTri N hN i j ∨ T = upperTri N hN i j := by
  classical
  rw [uniformTriMesh, Finset.mem_image]
  exact ⟨fun ⟨⟨i, j, b⟩, _, h⟩ ↦ by cases b <;> exact ⟨i, j, by simp [meshTriOfIdx, h.symm]⟩,
    fun ⟨i, j, h⟩ ↦ by rcases h with rfl | rfl; exacts [⟨(i, j, false), Finset.mem_univ _, rfl⟩,
      ⟨(i, j, true), Finset.mem_univ _, rfl⟩]⟩

/-- The uniform `N × N` triangular mesh is nonempty whenever `0 < N`. -/
theorem uniformTriMesh_nonempty (N : ℕ) (hN : 0 < N) : (uniformTriMesh N hN).Nonempty :=
  ⟨lowerTri N hN ⟨0, hN⟩ ⟨0, hN⟩, lowerTri_mem_uniformTriMesh hN _ _⟩

/-- The finite set of closed cells of the uniform `N × N` mesh is nonempty whenever `0 < N`. -/
theorem uniformTriCellFinset_nonempty (N : ℕ) (hN : 0 < N) :
    (uniformTriCellFinset N hN).Nonempty :=
  ⟨(lowerTri N hN ⟨0, hN⟩ ⟨0, hN⟩).closedInterior,
    (mem_uniformTriCellFinset_iff hN).mpr ⟨_, lowerTri_mem_uniformTriMesh hN _ _, rfl⟩⟩

/-- Exact triangle count: `uniformTriMesh N hN` contains precisely `2 * N ^ 2` triangles. -/
@[simp] theorem card_uniformTriMesh (N : ℕ) (hN : 0 < N) :
    (uniformTriMesh N hN).card = 2 * N ^ 2 := by
  classical
  rw [uniformTriMesh, Finset.card_image_of_injective _ (meshTriOfIdx_injective N hN),
    Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

private lemma cell_index_of_mem_Icc {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ i : Fin N, (i : ℝ) / N ≤ t ∧ t ≤ ((i : ℝ) + 1) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases h1 : t = 1
  · refine ⟨⟨N - 1, Nat.sub_lt hN one_pos⟩,
      by rw [h1, div_le_one hNpos]; exact_mod_cast Nat.sub_le N 1, ?_⟩
    have hval : (((⟨N - 1, Nat.sub_lt hN one_pos⟩ : Fin N) : ℕ) : ℝ) + 1 = N := by
      change ((N - 1 : ℕ) : ℝ) + 1 = N; rw [Nat.cast_sub hN, Nat.cast_one, sub_add_cancel]
    rw [h1, hval, div_self hNpos.ne']
  · have hmul_nn : 0 ≤ t * N := mul_nonneg ht.1 hNpos.le
    have hmul_lt : t * N < N := by nlinarith [lt_of_le_of_ne ht.2 h1]
    exact ⟨⟨Nat.floor (t * N), by exact_mod_cast (Nat.floor_le hmul_nn).trans_lt hmul_lt⟩,
      (div_le_iff₀ hNpos).mpr (Nat.floor_le hmul_nn),
      (le_div_iff₀ hNpos).mpr (Nat.lt_floor_add_one (t * N)).le⟩

private lemma biUnion_uniformTriMesh_eq_unitSquareClosed (N : ℕ) (hN : 0 < N) :
    (⋃ T ∈ uniformTriMesh N hN, T.closedInterior) = unitSquareClosed := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcell_sub : ∀ (i j : Fin N) (x : Vec2),
      (i : ℝ) / N ≤ x 0 → x 0 ≤ ((i : ℝ) + 1) / N →
      (j : ℝ) / N ≤ x 1 → x 1 ≤ ((j : ℝ) + 1) / N → x ∈ unitSquareClosed :=
    fun i j x h0l h0u h1l h1u ↦
      ⟨⟨(div_nonneg (Nat.cast_nonneg _) hNpos.le).trans h0l,
        h0u.trans ((div_le_one hNpos).mpr (by exact_mod_cast i.isLt))⟩,
       ⟨(div_nonneg (Nat.cast_nonneg _) hNpos.le).trans h1l,
        h1u.trans ((div_le_one hNpos).mpr (by exact_mod_cast j.isLt))⟩⟩
  ext x; simp only [mem_iUnion, exists_prop, mem_uniformTriMesh_iff]
  constructor
  · rintro ⟨T, ⟨i, j, rfl | rfl⟩, hx⟩
    · obtain ⟨a, b, c, d, _⟩ := (mem_lowerTri_closedInterior_iff hN i j x).mp hx
      exact hcell_sub i j x a b c d
    · obtain ⟨a, b, c, d, _⟩ := (mem_upperTri_closedInterior_iff hN i j x).mp hx
      exact hcell_sub i j x a b c d
  · rintro ⟨hx0, hx1⟩
    obtain ⟨i, hi0, hi1⟩ := cell_index_of_mem_Icc hN hx0
    obtain ⟨j, hj0, hj1⟩ := cell_index_of_mem_Icc hN hx1
    rcases le_total (x 1 - (j : ℝ) / N) (x 0 - (i : ℝ) / N) with hdiag | hdiag
    · exact ⟨lowerTri N hN i j, ⟨i, j, Or.inl rfl⟩,
        (mem_lowerTri_closedInterior_iff hN i j x).mpr ⟨hi0, hi1, hj0, hj1, hdiag⟩⟩
    · exact ⟨upperTri N hN i j, ⟨i, j, Or.inr rfl⟩,
        (mem_upperTri_closedInterior_iff hN i j x).mpr ⟨hi0, hi1, hj0, hj1, hdiag⟩⟩

private lemma fin_eq_of_open_overlap {N : ℕ} (hN : 0 < N) {a b : Fin N} {t : ℝ}
    (ha0 : (a : ℝ) / N < t) (ha1 : t < ((a : ℝ) + 1) / N)
    (hb0 : (b : ℝ) / N < t) (hb1 : t < ((b : ℝ) + 1) / N) : a = b := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : a.val < b.val + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hNpos).mp (ha0.trans hb1)
  have h2 : b.val < a.val + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hNpos).mp (hb0.trans ha1)
  exact Fin.ext (by omega)

private lemma disjoint_interiors_uniformTriMesh (N : ℕ) (hN : 0 < N)
    {T₁ T₂ : Affine.Triangle ℝ Vec2} (h₁ : T₁ ∈ uniformTriMesh N hN)
    (h₂ : T₂ ∈ uniformTriMesh N hN) (hne : T₁ ≠ T₂) :
    Disjoint (interior T₁.closedInterior) (interior T₂.closedInterior) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  obtain ⟨i₁, j₁, rfl | rfl⟩ := (mem_uniformTriMesh_iff hN).mp h₁ <;>
  obtain ⟨i₂, j₂, rfl | rfl⟩ := (mem_uniformTriMesh_iff hN).mp h₂
  · obtain ⟨a0, b0, c0, d0, _⟩ := (mem_interior_lowerTri_closedInterior_iff hN i₁ j₁ x).mp hx₁
    obtain ⟨a1, b1, c1, d1, _⟩ := (mem_interior_lowerTri_closedInterior_iff hN i₂ j₂ x).mp hx₂
    rw [fin_eq_of_open_overlap hN a0 b0 a1 b1, fin_eq_of_open_overlap hN c0 d0 c1 d1] at hne
    exact hne rfl
  · obtain ⟨a0, b0, c0, d0, e0⟩ := (mem_interior_lowerTri_closedInterior_iff hN i₁ j₁ x).mp hx₁
    obtain ⟨a1, b1, c1, d1, e1⟩ := (mem_interior_upperTri_closedInterior_iff hN i₂ j₂ x).mp hx₂
    have hi := fin_eq_of_open_overlap hN a0 b0 a1 b1
    have hj := fin_eq_of_open_overlap hN c0 d0 c1 d1
    subst hi; subst hj; linarith
  · obtain ⟨a0, b0, c0, d0, e0⟩ := (mem_interior_upperTri_closedInterior_iff hN i₁ j₁ x).mp hx₁
    obtain ⟨a1, b1, c1, d1, e1⟩ := (mem_interior_lowerTri_closedInterior_iff hN i₂ j₂ x).mp hx₂
    have hi := fin_eq_of_open_overlap hN a0 b0 a1 b1
    have hj := fin_eq_of_open_overlap hN c0 d0 c1 d1
    subst hi; subst hj; linarith
  · obtain ⟨a0, b0, c0, d0, _⟩ := (mem_interior_upperTri_closedInterior_iff hN i₁ j₁ x).mp hx₁
    obtain ⟨a1, b1, c1, d1, _⟩ := (mem_interior_upperTri_closedInterior_iff hN i₂ j₂ x).mp hx₂
    rw [fin_eq_of_open_overlap hN a0 b0 a1 b1, fin_eq_of_open_overlap hN c0 d0 c1 d1] at hne
    exact hne rfl

private lemma mem_segment_gridPoint_aux {p q x : Vec2} (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h0 : (1 - t) * p 0 + t * q 0 = x 0) (h1 : (1 - t) * p 1 + t * q 1 = x 1) :
    x ∈ segment ℝ p q := by
  refine (segment_eq_image ℝ p q).symm ▸ ⟨t, ⟨ht0, ht1⟩, ?_⟩
  ext k; fin_cases k
  · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h0
  · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h1

private lemma grid_param_le_one {N : ℕ} (hN : 0 < N) {k : ℕ} {s : ℝ}
    (hs : s ≤ ((k : ℝ) + 1) / N) : (N : ℝ) * (s - (k : ℝ) / N) ≤ 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hle : s - (k : ℝ) / N ≤ 1 / N := by linarith [add_div (k : ℝ) 1 N]
  exact (mul_le_mul_of_nonneg_left hle hNpos.le).trans (by field_simp [hNpos.ne']; rfl)

private lemma mem_segment_gridPoint_horiz {N : ℕ} (hN : 0 < N) (i j : ℕ) (x : Vec2) :
    x ∈ segment ℝ (gridPoint N i j) (gridPoint N (i + 1) j) ↔
      (i : ℝ) / N ≤ x 0 ∧ x 0 ≤ ((i : ℝ) + 1) / N ∧ x 1 = (j : ℝ) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  constructor
  · rw [segment_eq_image]; rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPoint_zero, gridPoint_one,
      Nat.cast_add, Nat.cast_one]
    have : (1 - t) * ((i : ℝ) / N) + t * (((i : ℝ) + 1) / N) = (i : ℝ) / N + t / N := by ring
    exact ⟨by linarith [div_nonneg ht0 hNpos.le],
      by linarith [div_le_div_of_nonneg_right ht1 hNpos.le, add_div (i : ℝ) 1 N], by ring⟩
  · rintro ⟨h0l, h0u, h1⟩
    refine mem_segment_gridPoint_aux (N * (x 0 - (i : ℝ) / N)) (mul_nonneg hNpos.le (by linarith))
      (grid_param_le_one hN h0u) ?_ ?_
    · simp only [gridPoint_zero, Nat.cast_add, Nat.cast_one]; field_simp [hNpos.ne']; ring
    · simp only [gridPoint_one, h1]; ring

private lemma mem_segment_gridPoint_vert {N : ℕ} (hN : 0 < N) (i j : ℕ) (x : Vec2) :
    x ∈ segment ℝ (gridPoint N i j) (gridPoint N i (j + 1)) ↔
      x 0 = (i : ℝ) / N ∧ (j : ℝ) / N ≤ x 1 ∧ x 1 ≤ ((j : ℝ) + 1) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  constructor
  · rw [segment_eq_image]; rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPoint_zero, gridPoint_one,
      Nat.cast_add, Nat.cast_one]
    have : (1 - t) * ((j : ℝ) / N) + t * (((j : ℝ) + 1) / N) = (j : ℝ) / N + t / N := by ring
    exact ⟨by ring, by linarith [div_nonneg ht0 hNpos.le],
      by linarith [div_le_div_of_nonneg_right ht1 hNpos.le, add_div (j : ℝ) 1 N]⟩
  · rintro ⟨h0, h1l, h1u⟩
    refine mem_segment_gridPoint_aux (N * (x 1 - (j : ℝ) / N)) (mul_nonneg hNpos.le (by linarith))
      (grid_param_le_one hN h1u) ?_ ?_
    · simp only [gridPoint_zero, h0]; ring
    · simp only [gridPoint_one, Nat.cast_add, Nat.cast_one]; field_simp [hNpos.ne']; ring

private lemma mem_segment_gridPoint_diag {N : ℕ} (hN : 0 < N) (i j : ℕ) (x : Vec2) :
    x ∈ segment ℝ (gridPoint N i j) (gridPoint N (i + 1) (j + 1)) ↔
      (i : ℝ) / N ≤ x 0 ∧ x 0 ≤ ((i : ℝ) + 1) / N ∧
      x 1 - (j : ℝ) / N = x 0 - (i : ℝ) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  constructor
  · rw [segment_eq_image]; rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPoint_zero, gridPoint_one,
      Nat.cast_add, Nat.cast_one]
    have : (1 - t) * ((i : ℝ) / N) + t * (((i : ℝ) + 1) / N) = (i : ℝ) / N + t / N := by ring
    exact ⟨by linarith [div_nonneg ht0 hNpos.le],
      by linarith [div_le_div_of_nonneg_right ht1 hNpos.le, add_div (i : ℝ) 1 N], by ring⟩
  · rintro ⟨h0l, h0u, hdiag⟩
    refine mem_segment_gridPoint_aux (N * (x 0 - (i : ℝ) / N)) (mul_nonneg hNpos.le (by linarith))
      (grid_param_le_one hN h0u) ?_ ?_
    · simp only [gridPoint_zero, Nat.cast_add, Nat.cast_one]; field_simp [hNpos.ne']; ring
    · simp only [gridPoint_one, Nat.cast_add, Nat.cast_one]
      rw [show x 1 = (j : ℝ) / N + (x 0 - (i : ℝ) / N) by linarith]; field_simp [hNpos.ne']; ring

private def IsConformingInter (T₁ T₂ : Affine.Triangle ℝ Vec2) : Prop :=
  T₁.closedInterior ∩ T₂.closedInterior = ∅ ∨
  (∃ i j : Fin 3, T₁.points i = T₂.points j ∧
    T₁.closedInterior ∩ T₂.closedInterior = {T₁.points i}) ∨
  (∃ i₁ i₂ j₁ j₂ : Fin 3, i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
    T₁.points i₁ = T₂.points j₁ ∧ T₁.points i₂ = T₂.points j₂ ∧
    T₁.closedInterior ∩ T₂.closedInterior = segment ℝ (T₁.points i₁) (T₁.points i₂))

private lemma isConformingInter_symm {T₁ T₂ : Affine.Triangle ℝ Vec2}
    (h : IsConformingInter T₁ T₂) : IsConformingInter T₂ T₁ := by
  rw [IsConformingInter, Set.inter_comm]
  rcases h with hemp | ⟨i, j, hp, hset⟩ | ⟨i₁, i₂, j₁, j₂, hi, hj, hp₁, hp₂, hset⟩
  · exact Or.inl hemp
  · exact Or.inr (Or.inl ⟨j, i, hp.symm, by rw [hset, hp]⟩)
  · exact Or.inr (Or.inr ⟨j₁, j₂, i₁, i₂, hj, hi, hp₁.symm, hp₂.symm, by rw [hset, hp₁, hp₂]⟩)

private lemma isConformingInter_singleton {T₁ T₂ : Affine.Triangle ℝ Vec2} (a b : Fin 3)
    (hp : T₁.points a = T₂.points b)
    (hsub : ∀ x, x ∈ T₁.closedInterior → x ∈ T₂.closedInterior → x = T₁.points a) :
    IsConformingInter T₁ T₂ :=
  Or.inr (Or.inl ⟨a, b, hp, Subset.antisymm (fun x ⟨h1, h2⟩ ↦ hsub x h1 h2)
    (singleton_subset_iff.mpr ⟨T₁.point_mem_closedInterior a,
      hp ▸ T₂.point_mem_closedInterior b⟩)⟩)

private lemma grid_le_succ_div {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (k : ℝ) / N ≤ ((k : ℝ) + 1) / N :=
  div_le_div_of_nonneg_right (by linarith) (Nat.cast_pos.mpr hN).le

private lemma eq_div_of_succ_eq {N a b : ℕ} (h : a + 1 = b) :
    ((a : ℝ) + 1) / N = (b : ℝ) / N := by
  have : (a : ℝ) + 1 = (b : ℝ) := by exact_mod_cast h
  rw [this]

private lemma cell_overlap_bounds {N : ℕ} (hN : 0 < N) {i₁ j₁ i₂ j₂ : Fin N} {x : Vec2}
    (a0 : (i₁ : ℝ) / N ≤ x 0) (b0 : x 0 ≤ ((i₁ : ℝ) + 1) / N)
    (c0 : (j₁ : ℝ) / N ≤ x 1) (d0 : x 1 ≤ ((j₁ : ℝ) + 1) / N)
    (a1 : (i₂ : ℝ) / N ≤ x 0) (b1 : x 0 ≤ ((i₂ : ℝ) + 1) / N)
    (c1 : (j₂ : ℝ) / N ≤ x 1) (d1 : x 1 ≤ ((j₂ : ℝ) + 1) / N) :
    i₁.val ≤ i₂.val + 1 ∧ i₂.val ≤ i₁.val + 1 ∧ j₁.val ≤ j₂.val + 1 ∧ j₂.val ≤ j₁.val + 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact ⟨by exact_mod_cast (div_le_div_iff_of_pos_right hNpos).mp (a0.trans b1),
    by exact_mod_cast (div_le_div_iff_of_pos_right hNpos).mp (a1.trans b0),
    by exact_mod_cast (div_le_div_iff_of_pos_right hNpos).mp (c0.trans d1),
    by exact_mod_cast (div_le_div_iff_of_pos_right hNpos).mp (c1.trans d0)⟩

private lemma inter_lower_lower {N : ℕ} (hN : 0 < N) {i₁ j₁ i₂ j₂ : Fin N}
    (hne : lowerTri N hN i₁ j₁ ≠ lowerTri N hN i₂ j₂) :
    IsConformingInter (lowerTri N hN i₁ j₁) (lowerTri N hN i₂ j₂) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hright : ∀ {a b c : Fin N}, (a : ℕ) + 1 = b →
      IsConformingInter (lowerTri N hN a c) (lowerTri N hN b c) := fun {a b c} hi ↦ by
    have hiD := eq_div_of_succ_eq (N := N) hi
    exact isConformingInter_singleton 1 0 (by simp [hi]) fun x hx1 hx2 ↦ by
      obtain ⟨_, b0, c0, _, _⟩ := (mem_lowerTri_closedInterior_iff hN a c x).mp hx1
      obtain ⟨a1, _, _, _, e1⟩ := (mem_lowerTri_closedInterior_iff hN b c x).mp hx2
      rw [lowerTri_points_one]
      exact eq_gridPoint_of_coords (by rw [Nat.cast_add, Nat.cast_one]; linarith) (by linarith)
  have hup : ∀ {a b c : Fin N}, (b : ℕ) + 1 = c →
      IsConformingInter (lowerTri N hN a b) (lowerTri N hN a c) := fun {a b c} hj ↦ by
    have hjD := eq_div_of_succ_eq (N := N) hj
    exact isConformingInter_singleton 2 1 (by simp [hj]) fun x hx1 hx2 ↦ by
      obtain ⟨_, b0, _, d0, e0⟩ := (mem_lowerTri_closedInterior_iff hN a b x).mp hx1
      obtain ⟨_, _, c1, _, _⟩ := (mem_lowerTri_closedInterior_iff hN a c x).mp hx2
      have : ((a : ℝ) + 1) / N - (a : ℝ) / N = ((b : ℝ) + 1) / N - (b : ℝ) / N := by ring
      rw [lowerTri_points_two]
      exact eq_gridPoint_of_coords (by rw [Nat.cast_add, Nat.cast_one]; linarith)
        (by rw [Nat.cast_add, Nat.cast_one]; linarith)
  have hdiag : ∀ {a₁ b₁ a₂ b₂ : Fin N}, (a₁ : ℕ) + 1 = a₂ → (b₁ : ℕ) + 1 = b₂ →
      IsConformingInter (lowerTri N hN a₁ b₁) (lowerTri N hN a₂ b₂) := fun {a₁ b₁ a₂ b₂} hi hj ↦ by
    have hiD := eq_div_of_succ_eq (N := N) hi; have hjD := eq_div_of_succ_eq (N := N) hj
    exact isConformingInter_singleton 2 0 (by simp [hi, hj]) fun x hx1 hx2 ↦ by
      obtain ⟨_, b0, _, d0, _⟩ := (mem_lowerTri_closedInterior_iff hN a₁ b₁ x).mp hx1
      obtain ⟨a1, _, c1, _, _⟩ := (mem_lowerTri_closedInterior_iff hN a₂ b₂ x).mp hx2
      rw [lowerTri_points_two]
      exact eq_gridPoint_of_coords (by rw [Nat.cast_add, Nat.cast_one]; linarith)
        (by rw [Nat.cast_add, Nat.cast_one]; linarith)
  by_cases h1 : (i₁ : ℕ) + 1 = i₂ ∧ j₁ = j₂
  · exact h1.2 ▸ hright h1.1
  · by_cases h2 : (i₂ : ℕ) + 1 = i₁ ∧ j₁ = j₂
    · exact isConformingInter_symm (h2.2 ▸ hright h2.1)
    · by_cases h3 : i₁ = i₂ ∧ (j₁ : ℕ) + 1 = j₂
      · exact h3.1 ▸ hup h3.2
      · by_cases h4 : i₁ = i₂ ∧ (j₂ : ℕ) + 1 = j₁
        · exact isConformingInter_symm (h4.1 ▸ hup h4.2)
        · by_cases h5 : (i₁ : ℕ) + 1 = i₂ ∧ (j₁ : ℕ) + 1 = j₂
          · exact hdiag h5.1 h5.2
          · by_cases h6 : (i₂ : ℕ) + 1 = i₁ ∧ (j₂ : ℕ) + 1 = j₁
            · exact isConformingInter_symm (hdiag h6.1 h6.2)
            · refine Or.inl (eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx2⟩ ↦ ?_)
              obtain ⟨a0, b0, c0, d0, e0⟩ := (mem_lowerTri_closedInterior_iff hN i₁ j₁ x).mp hx1
              obtain ⟨a1, b1, c1, d1, e1⟩ := (mem_lowerTri_closedInterior_iff hN i₂ j₂ x).mp hx2
              obtain ⟨hi1, hi2, hj1, hj2⟩ := cell_overlap_bounds hN a0 b0 c0 d0 a1 b1 c1 d1
              by_cases heq : i₁ = i₂ ∧ j₁ = j₂
              · exact hne (by rw [heq.1, heq.2])
              · by_cases hA : (i₁ : ℕ) + 1 = i₂ ∧ (j₂ : ℕ) + 1 = j₁
                · have := eq_div_of_succ_eq (N := N) hA.1
                  have := eq_div_of_succ_eq (N := N) hA.2
                  have : ((j₂ : ℝ) + 1) / N - (j₂ : ℝ) / N = 1 / N := by ring
                  linarith [div_pos one_pos hNpos]
                · by_cases hB : (i₂ : ℕ) + 1 = i₁ ∧ (j₁ : ℕ) + 1 = j₂
                  · have := eq_div_of_succ_eq (N := N) hB.1
                    have := eq_div_of_succ_eq (N := N) hB.2
                    have : ((j₁ : ℝ) + 1) / N - (j₁ : ℝ) / N = 1 / N := by ring
                    linarith [div_pos one_pos hNpos]
                  · omega

private lemma inter_upper_upper {N : ℕ} (hN : 0 < N) {i₁ j₁ i₂ j₂ : Fin N}
    (hne : upperTri N hN i₁ j₁ ≠ upperTri N hN i₂ j₂) :
    IsConformingInter (upperTri N hN i₁ j₁) (upperTri N hN i₂ j₂) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hright : ∀ {a b c : Fin N}, (a : ℕ) + 1 = b →
      IsConformingInter (upperTri N hN a c) (upperTri N hN b c) := fun {a b c} hi ↦ by
    have hiD := eq_div_of_succ_eq (N := N) hi
    exact isConformingInter_singleton 1 2 (by simp [hi]) fun x hx1 hx2 ↦ by
      obtain ⟨_, b0, _, d0, e0⟩ := (mem_upperTri_closedInterior_iff hN a c x).mp hx1
      obtain ⟨a1, _, _, _, _⟩ := (mem_upperTri_closedInterior_iff hN b c x).mp hx2
      have : ((a : ℝ) + 1) / N - (a : ℝ) / N = ((c : ℝ) + 1) / N - (c : ℝ) / N := by ring
      rw [upperTri_points_one]
      exact eq_gridPoint_of_coords (by rw [Nat.cast_add, Nat.cast_one]; linarith)
        (by rw [Nat.cast_add, Nat.cast_one]; linarith)
  have hup : ∀ {a b c : Fin N}, (b : ℕ) + 1 = c →
      IsConformingInter (upperTri N hN a b) (upperTri N hN a c) := fun {a b c} hj ↦ by
    have hjD := eq_div_of_succ_eq (N := N) hj
    exact isConformingInter_singleton 2 0 (by simp [hj]) fun x hx1 hx2 ↦ by
      obtain ⟨a0, _, _, d0, _⟩ := (mem_upperTri_closedInterior_iff hN a b x).mp hx1
      obtain ⟨_, _, c1, _, e1⟩ := (mem_upperTri_closedInterior_iff hN a c x).mp hx2
      rw [upperTri_points_two]
      exact eq_gridPoint_of_coords (by linarith) (by rw [Nat.cast_add, Nat.cast_one]; linarith)
  have hdiag : ∀ {a₁ b₁ a₂ b₂ : Fin N}, (a₁ : ℕ) + 1 = a₂ → (b₁ : ℕ) + 1 = b₂ →
      IsConformingInter (upperTri N hN a₁ b₁) (upperTri N hN a₂ b₂) := fun {a₁ b₁ a₂ b₂} hi hj ↦ by
    have hiD := eq_div_of_succ_eq (N := N) hi; have hjD := eq_div_of_succ_eq (N := N) hj
    exact isConformingInter_singleton 1 0 (by simp [hi, hj]) fun x hx1 hx2 ↦ by
      obtain ⟨_, b0, _, d0, _⟩ := (mem_upperTri_closedInterior_iff hN a₁ b₁ x).mp hx1
      obtain ⟨a1, _, c1, _, _⟩ := (mem_upperTri_closedInterior_iff hN a₂ b₂ x).mp hx2
      rw [upperTri_points_one]
      exact eq_gridPoint_of_coords (by rw [Nat.cast_add, Nat.cast_one]; linarith)
        (by rw [Nat.cast_add, Nat.cast_one]; linarith)
  by_cases h1 : (i₁ : ℕ) + 1 = i₂ ∧ j₁ = j₂
  · exact h1.2 ▸ hright h1.1
  · by_cases h2 : (i₂ : ℕ) + 1 = i₁ ∧ j₁ = j₂
    · exact isConformingInter_symm (h2.2 ▸ hright h2.1)
    · by_cases h3 : i₁ = i₂ ∧ (j₁ : ℕ) + 1 = j₂
      · exact h3.1 ▸ hup h3.2
      · by_cases h4 : i₁ = i₂ ∧ (j₂ : ℕ) + 1 = j₁
        · exact isConformingInter_symm (h4.1 ▸ hup h4.2)
        · by_cases h5 : (i₁ : ℕ) + 1 = i₂ ∧ (j₁ : ℕ) + 1 = j₂
          · exact hdiag h5.1 h5.2
          · by_cases h6 : (i₂ : ℕ) + 1 = i₁ ∧ (j₂ : ℕ) + 1 = j₁
            · exact isConformingInter_symm (hdiag h6.1 h6.2)
            · refine Or.inl (eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx2⟩ ↦ ?_)
              obtain ⟨a0, b0, c0, d0, e0⟩ := (mem_upperTri_closedInterior_iff hN i₁ j₁ x).mp hx1
              obtain ⟨a1, b1, c1, d1, e1⟩ := (mem_upperTri_closedInterior_iff hN i₂ j₂ x).mp hx2
              obtain ⟨hi1, hi2, hj1, hj2⟩ := cell_overlap_bounds hN a0 b0 c0 d0 a1 b1 c1 d1
              by_cases heq : i₁ = i₂ ∧ j₁ = j₂
              · exact hne (by rw [heq.1, heq.2])
              · by_cases hA : (i₁ : ℕ) + 1 = i₂ ∧ (j₂ : ℕ) + 1 = j₁
                · have := eq_div_of_succ_eq (N := N) hA.1
                  have := eq_div_of_succ_eq (N := N) hA.2
                  have : ((i₁ : ℝ) + 1) / N - (i₁ : ℝ) / N = 1 / N := by ring
                  linarith [div_pos one_pos hNpos]
                · by_cases hB : (i₂ : ℕ) + 1 = i₁ ∧ (j₁ : ℕ) + 1 = j₂
                  · have := eq_div_of_succ_eq (N := N) hB.1
                    have := eq_div_of_succ_eq (N := N) hB.2
                    have : ((i₂ : ℝ) + 1) / N - (i₂ : ℝ) / N = 1 / N := by ring
                    linarith [div_pos one_pos hNpos]
                  · omega

private lemma inter_lower_upper {N : ℕ} (hN : 0 < N) (i₁ j₁ i₂ j₂ : Fin N) :
    IsConformingInter (lowerTri N hN i₁ j₁) (upperTri N hN i₂ j₂) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases h1 : i₁ = i₂ ∧ j₁ = j₂
  · rcases h1 with ⟨rfl, rfl⟩
    refine Or.inr (Or.inr ⟨0, 2, 0, 1, by decide, by decide, rfl, rfl, ?_⟩)
    ext x
    simp only [mem_inter_iff, mem_lowerTri_closedInterior_iff hN,
      mem_upperTri_closedInterior_iff hN, lowerTri_points_zero, lowerTri_points_two,
      mem_segment_gridPoint_diag hN]
    refine ⟨fun ⟨⟨a, b, _, _, e⟩, ⟨_, _, _, _, e'⟩⟩ ↦ ⟨a, b, le_antisymm e e'⟩,
      fun ⟨a, b, he⟩ ↦ ?_⟩
    have : ((i₁ : ℝ) + 1) / N - (i₁ : ℝ) / N = ((j₁ : ℝ) + 1) / N - (j₁ : ℝ) / N := by ring
    exact ⟨⟨a, b, by linarith, by linarith, he.le⟩, ⟨a, b, by linarith, by linarith, he.symm.le⟩⟩
  · by_cases h2 : (i₁ : ℕ) + 1 = i₂ ∧ j₁ = j₂
    · rcases h2 with ⟨hi, rfl⟩
      have hiD := eq_div_of_succ_eq (N := N) hi
      refine Or.inr (Or.inr ⟨1, 2, 0, 2, by decide, by decide, by simp [hi], by simp [hi], ?_⟩)
      ext x
      simp only [mem_inter_iff, mem_lowerTri_closedInterior_iff hN,
        mem_upperTri_closedInterior_iff hN, lowerTri_points_one, lowerTri_points_two,
        mem_segment_gridPoint_vert hN, Nat.cast_add, Nat.cast_one]
      refine ⟨fun ⟨⟨_, b0, c0, d0, _⟩, ⟨a1, _, _, _, _⟩⟩ ↦ ⟨by linarith, c0, d0⟩,
        fun ⟨hx0, c0, d0⟩ ↦ ?_⟩
      have : ((i₁ : ℝ) + 1) / N - (i₁ : ℝ) / N = ((j₁ : ℝ) + 1) / N - (j₁ : ℝ) / N := by ring
      have := grid_le_succ_div hN i₁; have := grid_le_succ_div hN i₂
      exact ⟨⟨by linarith, by linarith, c0, d0, by linarith⟩,
        ⟨by linarith, by linarith, c0, d0, by linarith⟩⟩
    · by_cases h3 : i₁ = i₂ ∧ (j₂ : ℕ) + 1 = j₁
      · rcases h3 with ⟨rfl, hj⟩
        have hjD := eq_div_of_succ_eq (N := N) hj
        refine Or.inr (Or.inr ⟨0, 1, 2, 1, by decide, by decide, by simp [hj], by simp [hj], ?_⟩)
        ext x
        simp only [mem_inter_iff, mem_lowerTri_closedInterior_iff hN,
          mem_upperTri_closedInterior_iff hN, lowerTri_points_zero, lowerTri_points_one,
          mem_segment_gridPoint_horiz hN]
        refine ⟨fun ⟨⟨a0, b0, c0, _, _⟩, ⟨_, _, _, d1, _⟩⟩ ↦ ⟨a0, b0, by linarith⟩,
          fun ⟨a0, b0, hx1⟩ ↦ ?_⟩
        have : ((i₁ : ℝ) + 1) / N - (i₁ : ℝ) / N = ((j₂ : ℝ) + 1) / N - (j₂ : ℝ) / N := by ring
        have := grid_le_succ_div hN j₁; have := grid_le_succ_div hN j₂
        exact ⟨⟨a0, b0, by linarith, by linarith, by linarith⟩,
          ⟨a0, b0, by linarith, by linarith, by linarith⟩⟩
      · by_cases h4 : (i₁ : ℕ) + 1 = i₂ ∧ (j₂ : ℕ) + 1 = j₁
        · rcases h4 with ⟨hi, hj⟩
          have := eq_div_of_succ_eq (N := N) hi; have := eq_div_of_succ_eq (N := N) hj
          exact isConformingInter_singleton 1 2 (by simp [hi, hj]) fun x hx1 hx2 ↦ by
            obtain ⟨_, b0, c0, _, _⟩ := (mem_lowerTri_closedInterior_iff hN i₁ j₁ x).mp hx1
            obtain ⟨a1, _, _, d1, _⟩ := (mem_upperTri_closedInterior_iff hN i₂ j₂ x).mp hx2
            rw [lowerTri_points_one]
            exact eq_gridPoint_of_coords
              (by rw [Nat.cast_add, Nat.cast_one]; linarith) (by linarith)
        · by_cases h5 : (i₁ : ℕ) + 1 = i₂ ∧ (j₁ : ℕ) + 1 = j₂
          · rcases h5 with ⟨hi, hj⟩
            have := eq_div_of_succ_eq (N := N) hi; have := eq_div_of_succ_eq (N := N) hj
            exact isConformingInter_singleton 2 0 (by simp [hi, hj]) fun x hx1 hx2 ↦ by
              obtain ⟨_, b0, _, d0, _⟩ := (mem_lowerTri_closedInterior_iff hN i₁ j₁ x).mp hx1
              obtain ⟨a1, _, c1, _, _⟩ := (mem_upperTri_closedInterior_iff hN i₂ j₂ x).mp hx2
              rw [lowerTri_points_two]
              exact eq_gridPoint_of_coords (by rw [Nat.cast_add, Nat.cast_one]; linarith)
                (by rw [Nat.cast_add, Nat.cast_one]; linarith)
          · by_cases h6 : (i₂ : ℕ) + 1 = i₁ ∧ (j₂ : ℕ) + 1 = j₁
            · rcases h6 with ⟨hi, hj⟩
              have := eq_div_of_succ_eq (N := N) hi; have := eq_div_of_succ_eq (N := N) hj
              exact isConformingInter_singleton 0 1 (by simp [hi, hj]) fun x hx1 hx2 ↦ by
                obtain ⟨a0, _, c0, _, _⟩ := (mem_lowerTri_closedInterior_iff hN i₁ j₁ x).mp hx1
                obtain ⟨_, b1, _, d1, _⟩ := (mem_upperTri_closedInterior_iff hN i₂ j₂ x).mp hx2
                rw [lowerTri_points_zero]
                exact eq_gridPoint_of_coords (by linarith) (by linarith)
            · refine Or.inl (eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx2⟩ ↦ ?_)
              obtain ⟨a0, b0, c0, d0, e0⟩ := (mem_lowerTri_closedInterior_iff hN i₁ j₁ x).mp hx1
              obtain ⟨a1, b1, c1, d1, e1⟩ := (mem_upperTri_closedInterior_iff hN i₂ j₂ x).mp hx2
              obtain ⟨hi1, hi2, hj1, hj2⟩ := cell_overlap_bounds hN a0 b0 c0 d0 a1 b1 c1 d1
              by_cases hcA : (i₂ : ℕ) + 1 = i₁ ∧ j₁ = j₂
              · have := eq_div_of_succ_eq (N := N) hcA.1
                have : ((i₂ : ℝ) + 1) / N - (i₂ : ℝ) / N = 1 / N := by ring
                rw [hcA.2] at e0 c0 d0; linarith [div_pos one_pos hNpos]
              · by_cases hcB : i₁ = i₂ ∧ (j₁ : ℕ) + 1 = j₂
                · have := eq_div_of_succ_eq (N := N) hcB.2
                  have : ((j₁ : ℝ) + 1) / N - (j₁ : ℝ) / N = 1 / N := by ring
                  rw [hcB.1] at e0 a0 b0; linarith [div_pos one_pos hNpos]
                · by_cases hcC : (i₂ : ℕ) + 1 = i₁ ∧ (j₁ : ℕ) + 1 = j₂
                  · have := eq_div_of_succ_eq (N := N) hcC.1
                    have := eq_div_of_succ_eq (N := N) hcC.2
                    have : ((j₁ : ℝ) + 1) / N - (j₁ : ℝ) / N = 1 / N := by ring
                    linarith [div_pos one_pos hNpos]
                  · omega

/-- **Conformity Theorem**: `uniformTriMesh N hN` is a conforming triangulation of the open unit
square `(0, 1)²` for every `N ≥ 1`. -/
theorem isConformingTriangulation2D_uniformTriMesh (N : ℕ) (hN : 0 < N) :
    IsConformingTriangulation2D unitSquareOpen (uniformTriMesh N hN) := by
  refine ⟨by rw [closure_unitSquareOpen, biUnion_uniformTriMesh_eq_unitSquareClosed],
    fun T₁ h₁ T₂ h₂ hne ↦ disjoint_interiors_uniformTriMesh N hN h₁ h₂ hne,
    fun T₁ h₁ T₂ h₂ hne ↦ ?_⟩
  obtain ⟨i₁, j₁, rfl | rfl⟩ := (mem_uniformTriMesh_iff hN).mp h₁ <;>
  obtain ⟨i₂, j₂, rfl | rfl⟩ := (mem_uniformTriMesh_iff hN).mp h₂
  · exact inter_lower_lower hN hne
  · exact inter_lower_upper hN i₁ j₁ i₂ j₂
  · exact isConformingInter_symm (inter_lower_upper hN i₂ j₂ i₁ j₁)
  · exact inter_upper_upper hN hne

private lemma dist_le_sqrt_two_div_of_cell {N : ℕ} (hN : 0 < N) (i j : Fin N) {x y : Vec2}
    (hx0 : (i : ℝ) / N ≤ x 0 ∧ x 0 ≤ ((i : ℝ) + 1) / N)
    (hx1 : (j : ℝ) / N ≤ x 1 ∧ x 1 ≤ ((j : ℝ) + 1) / N)
    (hy0 : (i : ℝ) / N ≤ y 0 ∧ y 0 ≤ ((i : ℝ) + 1) / N)
    (hy1 : (j : ℝ) / N ≤ y 1 ∧ y 1 ≤ ((j : ℝ) + 1) / N) :
    dist x y ≤ Real.sqrt 2 / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdx : |x 0 - y 0| ≤ 1 / N :=
    abs_le.mpr ⟨by linarith [add_div (i : ℝ) 1 N], by linarith [add_div (i : ℝ) 1 N]⟩
  have hdy : |x 1 - y 1| ≤ 1 / N :=
    abs_le.mpr ⟨by linarith [add_div (j : ℝ) 1 N], by linarith [add_div (j : ℝ) 1 N]⟩
  have hsq : dist x y ^ 2 ≤ (Real.sqrt 2 / N) ^ 2 := by
    rw [dist_eq_norm, norm_sq_eq_coord_sum, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [PiLp.sub_apply]
    have h0sq : (x 0 - y 0) ^ 2 ≤ (1 / N : ℝ) ^ 2 := by
      rw [← sq_abs (x 0 - y 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hdx 2
    have h1sq : (x 1 - y 1) ^ 2 ≤ (1 / N : ℝ) ^ 2 := by
      rw [← sq_abs (x 1 - y 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hdy 2
    have : (1 / (N : ℝ)) ^ 2 + (1 / (N : ℝ)) ^ 2 = 2 / (N : ℝ) ^ 2 := by ring
    linarith
  nlinarith [dist_nonneg (x := x) (y := y), div_nonneg (Real.sqrt_nonneg 2) hNpos.le]

private lemma dist_diag_gridPoint (N : ℕ) (hN : 0 < N) (i j : ℕ) :
    dist (gridPoint N i j) (gridPoint N (i + 1) (j + 1)) = Real.sqrt 2 / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq : dist (gridPoint N i j) (gridPoint N (i + 1) (j + 1)) ^ 2 = (Real.sqrt 2 / N) ^ 2 := by
    rw [dist_eq_norm, norm_sq_eq_coord_sum, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [PiLp.sub_apply, gridPoint_zero, gridPoint_one, Nat.cast_add, Nat.cast_one]
    field_simp [hNpos.ne']; ring
  nlinarith [dist_nonneg (x := gridPoint N i j) (y := gridPoint N (i + 1) (j + 1)),
    div_nonneg (Real.sqrt_nonneg 2) hNpos.le]

/-- Every lower-right triangle in `uniformTriMesh N hN` has exact Euclidean diameter `√2 / N`. -/
@[simp] theorem diam_lowerTri_closedInterior (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    Metric.diam (lowerTri N hN i j).closedInterior = Real.sqrt 2 / N := by
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le
      (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_pos.mpr hN).le) fun x hx y hy ↦ ?_
    obtain ⟨a0, b0, c0, d0, _⟩ := (mem_lowerTri_closedInterior_iff hN i j x).mp hx
    obtain ⟨a1, b1, c1, d1, _⟩ := (mem_lowerTri_closedInterior_iff hN i j y).mp hy
    exact dist_le_sqrt_two_div_of_cell hN i j ⟨a0, b0⟩ ⟨c0, d0⟩ ⟨a1, b1⟩ ⟨c1, d1⟩
  · rw [← dist_diag_gridPoint N hN i j]
    exact Metric.dist_le_diam_of_mem (lowerTri N hN i j).isCompact_closedInterior.isBounded
      ((lowerTri N hN i j).point_mem_closedInterior 0)
      ((lowerTri N hN i j).point_mem_closedInterior 2)

/-- Every upper-left triangle in `uniformTriMesh N hN` has exact Euclidean diameter `√2 / N`. -/
@[simp] theorem diam_upperTri_closedInterior (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    Metric.diam (upperTri N hN i j).closedInterior = Real.sqrt 2 / N := by
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le
      (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_pos.mpr hN).le) fun x hx y hy ↦ ?_
    obtain ⟨a0, b0, c0, d0, _⟩ := (mem_upperTri_closedInterior_iff hN i j x).mp hx
    obtain ⟨a1, b1, c1, d1, _⟩ := (mem_upperTri_closedInterior_iff hN i j y).mp hy
    exact dist_le_sqrt_two_div_of_cell hN i j ⟨a0, b0⟩ ⟨c0, d0⟩ ⟨a1, b1⟩ ⟨c1, d1⟩
  · rw [← dist_diag_gridPoint N hN i j]
    exact Metric.dist_le_diam_of_mem (upperTri N hN i j).isCompact_closedInterior.isBounded
      ((upperTri N hN i j).point_mem_closedInterior 0)
      ((upperTri N hN i j).point_mem_closedInterior 1)

/-- Exact mesh width of the uniform `N × N` triangular mesh: `h_N = √2 / N`. -/
theorem meshWidth_uniformTriMesh (N : ℕ) (hN : 0 < N)
    (hne : (uniformTriCellFinset N hN).Nonempty := uniformTriCellFinset_nonempty N hN) :
    meshWidth (uniformTriCellFinset N hN) hne = Real.sqrt 2 / N := by
  apply le_antisymm
  · rw [meshWidth_le_iff]; intro G hG
    obtain ⟨T, hT, rfl⟩ := (mem_uniformTriCellFinset_iff hN).mp hG
    obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff hN).mp hT
    · exact (diam_lowerTri_closedInterior N hN i j).le
    · exact (diam_upperTri_closedInterior N hN i j).le
  · rw [← diam_lowerTri_closedInterior N hN ⟨0, hN⟩ ⟨0, hN⟩]
    exact le_meshWidth hne ((mem_uniformTriCellFinset_iff hN).mpr
      ⟨_, lowerTri_mem_uniformTriMesh hN ⟨0, hN⟩ ⟨0, hN⟩, rfl⟩)

/-- The uniform mesh width `h_N = √2 / N` converges to `0` as `N → ∞`. -/
theorem tendsto_meshWidth_uniformTriMesh :
    Tendsto (fun n : ℕ ↦ meshWidth (uniformTriCellFinset (n + 1) (Nat.succ_pos n))
        (uniformTriCellFinset_nonempty (n + 1) (Nat.succ_pos n)))
      atTop (nhds 0) := by
  have hfun : (fun n : ℕ ↦ meshWidth (uniformTriCellFinset (n + 1) (Nat.succ_pos n))
        (uniformTriCellFinset_nonempty (n + 1) (Nat.succ_pos n))) =
      fun n : ℕ ↦ Real.sqrt 2 * (1 / ((n : ℝ) + 1)) := funext fun n ↦ by
    rw [meshWidth_uniformTriMesh (n + 1) (Nat.succ_pos n), Nat.cast_add, Nat.cast_one]; ring
  rw [hfun, show (0 : ℝ) = Real.sqrt 2 * 0 by ring]
  exact tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat

end UniformTriMesh

/-! ### 3. Dyadic Refinement (`N ↦ 2 N`) and Taylor–Hood Subspace Nesting -/

section DyadicRefinement

private lemma dyadic_cell_bounds {N : ℕ} (hN : 0 < N) (i : Fin (2 * N)) {t : ℝ}
    (hl : (i : ℝ) / (2 * N : ℕ) ≤ t) (hu : t ≤ ((i : ℝ) + 1) / (2 * N : ℕ)) :
    ((i.val / 2 : ℕ) : ℝ) / N ≤ t ∧ t ≤ (((i.val / 2 : ℕ) : ℝ) + 1) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlo : ((i.val / 2 : ℕ) : ℝ) / N ≤ (i : ℝ) / (2 * N : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, div_le_div_iff₀ hNpos (by positivity)]
    have h2 : (2 : ℝ) * ((i.val / 2 : ℕ) : ℝ) ≤ (i : ℝ) := by
      exact_mod_cast (by omega : 2 * (i.val / 2) ≤ i.val)
    nlinarith
  have hhi : ((i : ℝ) + 1) / (2 * N : ℕ) ≤ (((i.val / 2 : ℕ) : ℝ) + 1) / N := by
    rw [Nat.cast_mul, Nat.cast_ofNat, div_le_div_iff₀ (by positivity) hNpos]
    have h2 : (i : ℝ) + 1 ≤ 2 * (((i.val / 2 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (by omega : i.val + 1 ≤ 2 * (i.val / 2 + 1))
    nlinarith
  exact ⟨hlo.trans hl, hu.trans hhi⟩

/-- Every triangle in the dyadically refined mesh `uniformTriMesh (2 * N)` is contained in some
parent triangle of `uniformTriMesh N`. -/
theorem exists_dyadic_parent_uniformTriMesh (N : ℕ) (hN : 0 < N)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ uniformTriMesh (2 * N) (by omega)) :
    ∃ P ∈ uniformTriMesh N hN, T.closedInterior ⊆ P.closedInterior := by
  have h2N : 0 < 2 * N := by omega
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h_even : ∀ k m : ℕ, k = 2 * m →
      (k : ℝ) / (2 * N : ℕ) = (m : ℝ) / N ∧
      ((k : ℝ) + 1) / (2 * N : ℕ) = (m : ℝ) / N + 1 / (2 * N) := fun k m hkm ↦ by
    have hk : (k : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hkm
    rw [hk, Nat.cast_mul, Nat.cast_ofNat]; exact ⟨by field_simp [hNne], by field_simp [hNne]⟩
  have h_odd : ∀ k m : ℕ, k = 2 * m + 1 →
      (k : ℝ) / (2 * N : ℕ) = (m : ℝ) / N + 1 / (2 * N) := fun k m hkm ↦ by
    have hk : (k : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hkm
    rw [hk, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hNne]
  have hpar : ∀ k : Fin (2 * N), k.val = 2 * (k.val / 2) ∨ k.val = 2 * (k.val / 2) + 1 :=
    fun k ↦ by omega
  have hlow : ∀ (i j : Fin (2 * N)) (i₀ j₀ : Fin N) (htri : Affine.Triangle ℝ Vec2),
      (∀ x ∈ htri.closedInterior,
        (i : ℝ) / (2 * N : ℕ) ≤ x 0 ∧ x 0 ≤ ((i : ℝ) + 1) / (2 * N : ℕ) ∧
        (j : ℝ) / (2 * N : ℕ) ≤ x 1 ∧ x 1 ≤ ((j : ℝ) + 1) / (2 * N : ℕ) ∧
        x 1 - (j₀ : ℝ) / N ≤ x 0 - (i₀ : ℝ) / N) →
      i₀.val = i.val / 2 → j₀.val = j.val / 2 →
      ∃ P ∈ uniformTriMesh N hN, htri.closedInterior ⊆ P.closedInterior := by
    intro i j i₀ j₀ htri h hi hj
    refine ⟨lowerTri N hN i₀ j₀, lowerTri_mem_uniformTriMesh hN i₀ j₀, fun x hx ↦ ?_⟩
    obtain ⟨a0, b0, c0, d0, e⟩ := h x hx
    obtain ⟨hx0l, hx0u⟩ := dyadic_cell_bounds hN i a0 b0
    obtain ⟨hx1l, hx1u⟩ := dyadic_cell_bounds hN j c0 d0
    exact (mem_lowerTri_closedInterior_iff hN i₀ j₀ x).mpr
      ⟨by rwa [hi], by rwa [hi], by rwa [hj], by rwa [hj], e⟩
  have hup : ∀ (i j : Fin (2 * N)) (i₀ j₀ : Fin N) (htri : Affine.Triangle ℝ Vec2),
      (∀ x ∈ htri.closedInterior,
        (i : ℝ) / (2 * N : ℕ) ≤ x 0 ∧ x 0 ≤ ((i : ℝ) + 1) / (2 * N : ℕ) ∧
        (j : ℝ) / (2 * N : ℕ) ≤ x 1 ∧ x 1 ≤ ((j : ℝ) + 1) / (2 * N : ℕ) ∧
        x 0 - (i₀ : ℝ) / N ≤ x 1 - (j₀ : ℝ) / N) →
      i₀.val = i.val / 2 → j₀.val = j.val / 2 →
      ∃ P ∈ uniformTriMesh N hN, htri.closedInterior ⊆ P.closedInterior := by
    intro i j i₀ j₀ htri h hi hj
    refine ⟨upperTri N hN i₀ j₀, upperTri_mem_uniformTriMesh hN i₀ j₀, fun x hx ↦ ?_⟩
    obtain ⟨a0, b0, c0, d0, e⟩ := h x hx
    obtain ⟨hx0l, hx0u⟩ := dyadic_cell_bounds hN i a0 b0
    obtain ⟨hx1l, hx1u⟩ := dyadic_cell_bounds hN j c0 d0
    exact (mem_upperTri_closedInterior_iff hN i₀ j₀ x).mpr
      ⟨by rwa [hi], by rwa [hi], by rwa [hj], by rwa [hj], e⟩
  obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff h2N).mp hT
  · let i₀ : Fin N := ⟨i.val / 2, by omega⟩; let j₀ : Fin N := ⟨j.val / 2, by omega⟩
    rcases hpar i with hi0 | hi1 <;> rcases hpar j with hj0 | hj1
    · exact hlow i j i₀ j₀ _ (fun x hx ↦ by
        obtain ⟨a, b, c, d, e⟩ := (mem_lowerTri_closedInterior_iff h2N i j x).mp hx
        have := (h_even i i₀ hi0).1; have := (h_even j j₀ hj0).1; exact ⟨a, b, c, d, by linarith⟩)
        rfl rfl
    · exact hup i j i₀ j₀ _ (fun x hx ↦ by
        obtain ⟨a, b, c, d, _⟩ := (mem_lowerTri_closedInterior_iff h2N i j x).mp hx
        have := (h_even i i₀ hi0).2; have := h_odd j j₀ hj1; exact ⟨a, b, c, d, by linarith⟩)
        rfl rfl
    · exact hlow i j i₀ j₀ _ (fun x hx ↦ by
        obtain ⟨a, b, c, d, _⟩ := (mem_lowerTri_closedInterior_iff h2N i j x).mp hx
        have := h_odd i i₀ hi1; have := (h_even j j₀ hj0).2; exact ⟨a, b, c, d, by linarith⟩)
        rfl rfl
    · exact hlow i j i₀ j₀ _ (fun x hx ↦ by
        obtain ⟨a, b, c, d, e⟩ := (mem_lowerTri_closedInterior_iff h2N i j x).mp hx
        have := h_odd i i₀ hi1; have := h_odd j j₀ hj1; exact ⟨a, b, c, d, by linarith⟩)
        rfl rfl
  · let i₀ : Fin N := ⟨i.val / 2, by omega⟩; let j₀ : Fin N := ⟨j.val / 2, by omega⟩
    rcases hpar i with hi0 | hi1 <;> rcases hpar j with hj0 | hj1
    · exact hup i j i₀ j₀ _ (fun x hx ↦ by
        obtain ⟨a, b, c, d, e⟩ := (mem_upperTri_closedInterior_iff h2N i j x).mp hx
        have := (h_even i i₀ hi0).1; have := (h_even j j₀ hj0).1; exact ⟨a, b, c, d, by linarith⟩)
        rfl rfl
    · exact hup i j i₀ j₀ _ (fun x hx ↦ by
        obtain ⟨a, b, c, d, _⟩ := (mem_upperTri_closedInterior_iff h2N i j x).mp hx
        have := (h_even i i₀ hi0).2; have := h_odd j j₀ hj1; exact ⟨a, b, c, d, by linarith⟩)
        rfl rfl
    · exact hlow i j i₀ j₀ _ (fun x hx ↦ by
        obtain ⟨a, b, c, d, _⟩ := (mem_upperTri_closedInterior_iff h2N i j x).mp hx
        have := h_odd i i₀ hi1; have := (h_even j j₀ hj0).2; exact ⟨a, b, c, d, by linarith⟩)
        rfl rfl
    · exact hup i j i₀ j₀ _ (fun x hx ↦ by
        obtain ⟨a, b, c, d, e⟩ := (mem_upperTri_closedInterior_iff h2N i j x).mp hx
        have := h_odd i i₀ hi1; have := h_odd j j₀ hj1; exact ⟨a, b, c, d, by linarith⟩)
        rfl rfl

/-- General refinement monotonicity of `lagrangeFESubmodule`: if every fine cell is contained in
some coarse cell, then the coarse conforming Lagrange space embeds into the fine space. -/
theorem lagrangeFESubmodule_le_of_refinement {D : Set Vec2} {coarse fine : Set (Set Vec2)} {r : ℕ}
    (href : ∀ G ∈ fine, ∃ P ∈ coarse, G ⊆ P) :
    lagrangeFESubmodule D coarse r ≤ lagrangeFESubmodule D fine r := fun _ ⟨hcont, hpoly⟩ ↦
  ⟨hcont, fun G hG ↦ by
    obtain ⟨P, hP, hGP⟩ := href G hG; obtain ⟨p, hp, hqp⟩ := hpoly P hP
    exact ⟨p, hp, hqp.mono hGP⟩⟩

/-- Conforming Lagrange finite element spaces on the uniform unit-square triangulation are nested
under dyadic refinement `N ↦ 2 * N`. -/
theorem lagrangeFESubmodule_uniformTriCells_dyadic_le (N : ℕ) (hN : 0 < N) (r : ℕ) :
    lagrangeFESubmodule unitSquareOpen (uniformTriCells N hN) r ≤
      lagrangeFESubmodule unitSquareOpen (uniformTriCells (2 * N) (by omega)) r :=
  lagrangeFESubmodule_le_of_refinement fun _ ⟨T, hT, hG⟩ ↦ by
    obtain ⟨P, hP, hsub⟩ := exists_dyadic_parent_uniformTriMesh N hN hT
    exact ⟨P.closedInterior, ⟨P, hP, rfl⟩, hG ▸ hsub⟩

/-- Taylor–Hood `P²` velocity spaces are nested under dyadic refinement `N ↦ 2 * N`. -/
theorem taylorHoodVelocitySubmodule_uniformTriCells_dyadic_le (N : ℕ) (hN : 0 < N) :
    taylorHoodVelocitySubmodule unitSquareOpen (uniformTriCells N hN) ≤
      taylorHoodVelocitySubmodule unitSquareOpen (uniformTriCells (2 * N) (by omega)) :=
  fun _ ⟨h0, h1⟩ ↦
    ⟨lagrangeFESubmodule_uniformTriCells_dyadic_le N hN 2 h0,
     lagrangeFESubmodule_uniformTriCells_dyadic_le N hN 2 h1⟩

/-- Homogeneous Dirichlet Taylor–Hood velocity spaces are nested under dyadic refinement
`N ↦ 2 * N`. -/
theorem taylorHoodZeroBoundarySubmodule_uniformTriCells_dyadic_le (Γ_dir : Set Vec2)
    (N : ℕ) (hN : 0 < N) :
    taylorHoodZeroBoundarySubmodule unitSquareOpen Γ_dir (uniformTriCells N hN) ≤
      taylorHoodZeroBoundarySubmodule unitSquareOpen Γ_dir (uniformTriCells (2 * N) (by omega)) :=
  fun _ ⟨hv, hbc⟩ ↦ ⟨taylorHoodVelocitySubmodule_uniformTriCells_dyadic_le N hN hv, hbc⟩

/-- Taylor–Hood `P¹` pressure spaces are nested under dyadic refinement `N ↦ 2 * N`. -/
theorem taylorHoodPressureSubmodule_uniformTriCells_dyadic_le (N : ℕ) (hN : 0 < N) :
    taylorHoodPressureSubmodule unitSquareOpen (uniformTriCells N hN) ≤
      taylorHoodPressureSubmodule unitSquareOpen (uniformTriCells (2 * N) (by omega)) :=
  lagrangeFESubmodule_uniformTriCells_dyadic_le N hN 1

end DyadicRefinement

/-! ### 4. Zero-Mean Pressure Subspace `L¹₀(D, μ)` and Taylor–Hood Subspace `Qʰ₀` -/

section ZeroMeanPressure

/-- Integrable zero-mean scalar subspace `L¹₀(D, μ) = {q : Vec2 → ℝ | IntegrableOn q D μ ∧
∫_D q = 0}` with explicit `IntegrableOn` guard against totalized Bochner integration. -/
noncomputable def zeroMeanSubmodule (D : Set Vec2) (μ : Measure Vec2) :
    Submodule ℝ (Vec2 → ℝ) where
  carrier := {q | IntegrableOn q D μ ∧ ∫ x in D, q x ∂μ = 0}
  zero_mem' := ⟨integrableOn_zero, integral_zero _ _⟩
  add_mem' := fun {f g} ⟨hi₁, h₁⟩ ⟨hi₂, h₂⟩ ↦
    ⟨hi₁.add hi₂, by
      change ∫ x in D, (f x + g x) ∂μ = 0
      rw [integral_add hi₁ hi₂, h₁, h₂, add_zero]⟩
  smul_mem' := fun c {_} ⟨hi, h⟩ ↦
    ⟨hi.smul c, by simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, h, mul_zero]⟩

@[simp, grind =] theorem mem_zeroMeanSubmodule_iff {D : Set Vec2} {μ : Measure Vec2}
    {q : Vec2 → ℝ} :
    q ∈ zeroMeanSubmodule D μ ↔ IntegrableOn q D μ ∧ ∫ x in D, q x ∂μ = 0 := Iff.rfl

/-- Zero-mean Taylor–Hood `P¹` pressure subspace `Qʰ₀ = Qʰ ∩ L¹₀(D, μ)`. On bounded domains of
finite measure, continuous piecewise-linear functions lie in `L^∞ ⊆ L² ⊆ L¹`, so
`Qʰ ∩ L¹₀(D, μ) = Qʰ ∩ L²₀(D, μ)`. -/
noncomputable def taylorHoodZeroMeanPressureSubmodule (D : Set Vec2) (cells : Set (Set Vec2))
    (μ : Measure Vec2) : Submodule ℝ (Vec2 → ℝ) :=
  taylorHoodPressureSubmodule D cells ⊓ zeroMeanSubmodule D μ

theorem taylorHoodZeroMeanPressureSubmodule_def (D : Set Vec2) (cells : Set (Set Vec2))
    (μ : Measure Vec2) :
    taylorHoodZeroMeanPressureSubmodule D cells μ =
      taylorHoodPressureSubmodule D cells ⊓ zeroMeanSubmodule D μ := rfl

@[simp, grind =] theorem mem_taylorHoodZeroMeanPressureSubmodule_iff {D : Set Vec2}
    {cells : Set (Set Vec2)} {μ : Measure Vec2} {q : Vec2 → ℝ} :
    q ∈ taylorHoodZeroMeanPressureSubmodule D cells μ ↔
      q ∈ taylorHoodPressureSubmodule D cells ∧ IntegrableOn q D μ ∧ ∫ x in D, q x ∂μ = 0 :=
  Iff.rfl

/-- Constant-mean normalization shift `q ↦ q - (μ.real D)⁻¹ ∫_D q dμ`. -/
noncomputable def zeroMeanShift (D : Set Vec2) (μ : Measure Vec2) (q : Vec2 → ℝ) : Vec2 → ℝ :=
  fun x ↦ q x - (μ.real D)⁻¹ * ∫ y in D, q y ∂μ

theorem zeroMeanShift_def (D : Set Vec2) (μ : Measure Vec2) (q : Vec2 → ℝ) :
    zeroMeanShift D μ q = fun x ↦ q x - (μ.real D)⁻¹ * ∫ y in D, q y ∂μ := rfl

@[simp, grind =] theorem zeroMeanShift_apply (D : Set Vec2) (μ : Measure Vec2) (q : Vec2 → ℝ)
    (x : Vec2) : zeroMeanShift D μ q x = q x - (μ.real D)⁻¹ * ∫ y in D, q y ∂μ := rfl

/-- Subtracting the spatial mean places any `μ`-integrable pressure on a positive finite-measure
domain `D` into `zeroMeanSubmodule D μ`. -/
theorem zeroMeanShift_mem_zeroMeanSubmodule {D : Set Vec2} {μ : Measure Vec2}
    (hD_pos : 0 < μ.real D) (hD_fin : μ D ≠ ⊤) {q : Vec2 → ℝ} (hq : IntegrableOn q D μ) :
    zeroMeanShift D μ q ∈ zeroMeanSubmodule D μ := by
  have hc : IntegrableOn (fun _ : Vec2 ↦ (μ.real D)⁻¹ * ∫ y in D, q y ∂μ) D μ :=
    integrableOn_const hD_fin
  refine ⟨hq.sub hc, ?_⟩
  rw [zeroMeanShift_def, integral_sub hq hc, setIntegral_const, smul_eq_mul]
  field_simp [hD_pos.ne']; ring

/-- Uniqueness of the additive pressure constant: two zero-mean pressures differing by a constant
on a positive finite-measure domain `D` are equal everywhere. -/
theorem eq_of_sub_eq_const_of_mem_zeroMeanSubmodule {D : Set Vec2} {μ : Measure Vec2}
    (hD_pos : 0 < μ.real D) {q₁ q₂ : Vec2 → ℝ} {c : ℝ}
    (h₁ : q₁ ∈ zeroMeanSubmodule D μ) (h₂ : q₂ ∈ zeroMeanSubmodule D μ)
    (hsub : ∀ x, q₁ x - q₂ x = c) : q₁ = q₂ := by
  have hc_int : ∫ _ in D, c ∂μ = 0 := by
    calc ∫ _ in D, c ∂μ = ∫ x in D, (q₁ x - q₂ x) ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hsub x).symm)
      _ = (∫ x in D, q₁ x ∂μ) - ∫ x in D, q₂ x ∂μ := integral_sub h₁.1 h₂.1
      _ = 0 := by rw [h₁.2, h₂.2, sub_self]
  rw [setIntegral_const, smul_eq_mul] at hc_int
  have hc0 : c = 0 := (mul_eq_zero.mp hc_int).resolve_left hD_pos.ne'
  funext x; linarith [hsub x]

/-- Zero-mean Taylor–Hood pressure spaces on the uniform unit-square triangulation are nested under
dyadic refinement `N ↦ 2 * N`. -/
theorem taylorHoodZeroMeanPressureSubmodule_uniformTriCells_dyadic_le
    (μ : Measure Vec2) (N : ℕ) (hN : 0 < N) :
    taylorHoodZeroMeanPressureSubmodule unitSquareOpen (uniformTriCells N hN) μ ≤
      taylorHoodZeroMeanPressureSubmodule unitSquareOpen (uniformTriCells (2 * N) (by omega)) μ :=
  fun _ ⟨hp, hzm⟩ ↦ ⟨taylorHoodPressureSubmodule_uniformTriCells_dyadic_le N hN hp, hzm⟩

private lemma integral_coordZero_unitSquareOpen :
    ∫ x in unitSquareOpen, x 0 ∂(volume : Measure Vec2) = 1 / 2 := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have he_mp : MeasurePreserving e (volume : Measure Vec2) (volume.prod volume) :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hpre : e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = unitSquareOpen := by
    ext x; simp [e, unitSquareOpen]
  have hpush : ∫ x in e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1), (fun p : ℝ × ℝ ↦ p.1) (e x)
      ∂(volume : Measure Vec2) =
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, p.1 ∂(volume.prod volume) :=
    he_mp.setIntegral_preimage_emb e.measurableEmbedding (fun p : ℝ × ℝ ↦ p.1) _
  rw [show ∫ x in unitSquareOpen, x 0 ∂(volume : Measure Vec2) =
      ∫ x in e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1), (fun p : ℝ × ℝ ↦ p.1) (e x)
        ∂(volume : Measure Vec2) by rw [hpre]; rfl, hpush]
  rw [show (fun p : ℝ × ℝ ↦ p.1) = (fun p : ℝ × ℝ ↦ p.1 * (1 : ℝ)) from
      funext fun _ ↦ (mul_one _).symm,
    setIntegral_prod_mul (f := fun t : ℝ ↦ t) (g := fun _ : ℝ ↦ (1 : ℝ)),
    setIntegral_const, smul_eq_mul, mul_one,
    show (volume : Measure ℝ).real (Ioo (0 : ℝ) 1) = 1 by
      rw [measureReal_def, Real.volume_Ioo]; norm_num,
    mul_one, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  have hpow := @integral_pow (0 : ℝ) 1 1
  simp only [pow_one] at hpow
  rw [hpow]; norm_num

/-- Positive witness: `q(x) = x 0 - 1/2` belongs to `taylorHoodZeroMeanPressureSubmodule` on the
unit square for every uniform `N × N` triangulation (`N ≥ 1`). -/
theorem centeredCoordZero_mem_taylorHoodZeroMeanPressureSubmodule (N : ℕ) (hN : 0 < N) :
    (fun x : Vec2 ↦ x 0 - 1 / 2) ∈
      taylorHoodZeroMeanPressureSubmodule unitSquareOpen (uniformTriCells N hN) volume := by
  have hconst_mem : (fun _ : Vec2 ↦ (1 / 2 : ℝ)) ∈
      taylorHoodPressureSubmodule unitSquareOpen (uniformTriCells N hN) :=
    polyFunSubmodule_le_lagrangeFESubmodule _ _ 1 <|
      Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.C (1 / 2),
        (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 _).mpr
          (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1), fun _ ↦ by simp⟩
  have hP1 : (fun x : Vec2 ↦ x 0 - 1 / 2) ∈
      taylorHoodPressureSubmodule unitSquareOpen (uniformTriCells N hN) :=
    Submodule.sub_mem _ (coordZero_mem_taylorHoodPressureSubmodule _ _) hconst_mem
  have hint0 : IntegrableOn (fun x : Vec2 ↦ x 0) unitSquareOpen volume :=
    ((PiLp.continuous_apply 2 _ (0 : Fin 2)).continuousOn.integrableOn_compact
      isCompact_unitSquareClosed).mono_set (by rw [← closure_unitSquareOpen]; exact subset_closure)
  have hintc : IntegrableOn (fun _ : Vec2 ↦ (1 / 2 : ℝ)) unitSquareOpen volume :=
    integrableOn_const (by rw [volume_unitSquareOpen]; exact ENNReal.one_ne_top)
  refine ⟨hP1, hint0.sub hintc, ?_⟩
  rw [integral_sub hint0 hintc, integral_coordZero_unitSquareOpen, setIntegral_const,
    smul_eq_mul, measureReal_def, volume_unitSquareOpen, ENNReal.toReal_one, one_mul, sub_self]

/-- Negative witness: the constant function `1` lies in `taylorHoodPressureSubmodule` on every
uniform `N × N` triangulation, yet fails membership in `zeroMeanSubmodule unitSquareOpen volume`. -/
theorem one_mem_taylorHoodPressure_notMem_zeroMean (N : ℕ) (hN : 0 < N) :
    (fun _ : Vec2 ↦ (1 : ℝ)) ∈
      taylorHoodPressureSubmodule unitSquareOpen (uniformTriCells N hN) ∧
    (fun _ : Vec2 ↦ (1 : ℝ)) ∉ zeroMeanSubmodule unitSquareOpen volume := by
  refine ⟨polyFunSubmodule_le_lagrangeFESubmodule _ _ 1 ?_, fun hzm ↦ ?_⟩
  · exact Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.C 1,
      (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 _).mpr
        (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1), fun _ ↦ by simp⟩
  · have h1 : ∫ _ in unitSquareOpen, (1 : ℝ) ∂(volume : Measure Vec2) = 1 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, volume_unitSquareOpen,
        ENNReal.toReal_one]
    linarith [hzm.2]

end ZeroMeanPressure

end FiniteElement.TaylorHood
