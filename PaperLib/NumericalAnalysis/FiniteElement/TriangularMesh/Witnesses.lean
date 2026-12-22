module

public import PaperLib.NumericalAnalysis.FiniteElement.TriangularMesh.Basic

import Mathlib.Analysis.Convex.Segment

/-!
# Four-Triangle Unit-Square Cross Mesh Witnesses

Concrete non-vacuity and sharpness witnesses for
`PaperLib.NumericalAnalysis.FiniteElement.TriangularMesh.Basic`:

1. **Four-triangle cross mesh `unitSquareFourTriangulation`**:
   splits `[0, 1]²` by its two diagonals meeting at the interior vertex
   `unitSquareCenter = (1 / 2, 1 / 2)` with verified conformality
   (`isConformalTriangulation_unitSquareFour`).
2. **Interior-vertex and interior/boundary-edge witnesses**:
   `isInteriorVertex_unitSquareCenter`, `isInteriorEdge_unitSquareDiagEdge`,
   `isBoundaryEdge_unitSquareBottomEdge`,
   `sum_vertexOppositeOutwardNormalVec_unitSquareCenter_eq_zero`, and
   `eq_zero_of_forall_inner_unitSquareCenter_eq_zero`.
3. **Boundary-vertex sharpness witnesses**:
   `not_isInteriorVertex_unitSquareOrigin`,
   `sum_vertexOppositeOutwardNormalVec_unitSquareOrigin_ne_zero`, and
   `exists_ne_zero_forall_inner_unitSquareOrigin_eq_zero`.

## Main declarations

* `FiniteElement.unitSquareCenter`, `FiniteElement.unitSquareFourTriangulation`,
  `FiniteElement.isConformalTriangulation_unitSquareFour`,
  `FiniteElement.isInteriorVertex_unitSquareCenter`,
  `FiniteElement.isInteriorEdge_unitSquareDiagEdge`,
  `FiniteElement.sum_vertexOppositeOutwardNormalVec_unitSquareCenter_eq_zero`,
  `FiniteElement.eq_zero_of_forall_inner_unitSquareCenter_eq_zero`,
  `FiniteElement.isBoundaryEdge_unitSquareBottomEdge`,
  `FiniteElement.not_isInteriorVertex_unitSquareOrigin`,
  `FiniteElement.sum_vertexOppositeOutwardNormalVec_unitSquareOrigin_ne_zero`,
  `FiniteElement.exists_ne_zero_forall_inner_unitSquareOrigin_eq_zero`.

## References

* Remi Abgrall, Yongle Liu, Mario Ricchiuto, *On the involution preserving properties of
  semi-discrete Active Flux methods on simplex*, arXiv:2610.04349 (2026) (source licensed under
  CC BY 4.0).
-/

namespace FiniteElement

open Set
open scoped InnerProductSpace

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private abbrev mkV2 (a b : ℝ) : Vec2 := WithLp.toLp 2 ![a, b]

section UnitSquareCrossWitnesses

/-- The center vertex `(1 / 2, 1 / 2)` of the unit square `[0, 1]²`. -/
@[expose] public noncomputable def unitSquareCenter : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 2, 1 / 2]

public theorem unitSquareCenter_def :
    unitSquareCenter = WithLp.toLp 2 ![1 / 2, 1 / 2] := rfl

/-- Vertex triples of the four triangles forming the unit-square diagonal cross mesh. -/
@[expose] public noncomputable def unitSquareCrossPts : Fin 4 → Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], unitSquareCenter]
  | 1 => ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1], unitSquareCenter]
  | 2 => ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1], unitSquareCenter]
  | 3 => ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, 0], unitSquareCenter]

public theorem unitSquareCrossPts_def :
    unitSquareCrossPts = fun
      | 0 => ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], unitSquareCenter]
      | 1 => ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1], unitSquareCenter]
      | 2 => ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1], unitSquareCenter]
      | 3 => ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, 0], unitSquareCenter] := rfl

/-- Linear independence of the edge vectors of each cell of `unitSquareCrossPts`. -/
public theorem linearIndependent_unitSquareCrossPts (t : Fin 4) :
    LinearIndependent ℝ (fun i : Fin 2 ↦
      unitSquareCrossPts t i.succ - unitSquareCrossPts t 0) := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by fin_cases t <;> simp) with
    rfl | rfl | rfl | rfl <;>
    exact SimplexSpline.linearIndependent_sub_zero_fin2 _ (by
      norm_num [unitSquareCrossPts, unitSquareCenter_def])

/-- Four-triangle cross triangulation of `[0, 1]²` formed by splitting along both diagonals
meeting at the unique interior vertex `unitSquareCenter = (1 / 2, 1 / 2)`. -/
@[expose] public noncomputable def unitSquareFourTriangulation :
    Fin 4 → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  fun t ↦ Affine.Simplex.ofLinearIndependentSubZero
    (unitSquareCrossPts t) (linearIndependent_unitSquareCrossPts t)

public theorem unitSquareFourTriangulation_def (t : Fin 4) :
    unitSquareFourTriangulation t =
      Affine.Simplex.ofLinearIndependentSubZero
        (unitSquareCrossPts t) (linearIndependent_unitSquareCrossPts t) := rfl

@[simp, grind =]
public theorem unitSquareFourTriangulation_points (t : Fin 4) :
    (unitSquareFourTriangulation t).points = unitSquareCrossPts t := rfl

@[simp, grind =]
public theorem unitSquareCrossPts_two (t : Fin 4) :
    unitSquareCrossPts t 2 = unitSquareCenter := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by fin_cases t <;> simp) with
    rfl | rfl | rfl | rfl <;> rfl

private def unitSquareHalfplaneProp (t : Fin 4) (x : Vec2) : Prop :=
  match t with
  | 0 => 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 1 ≤ 1 - x 0
  | 1 => x 0 ≤ 1 ∧ 1 - x 0 ≤ x 1 ∧ x 1 ≤ x 0
  | 2 => x 1 ≤ 1 ∧ x 0 ≤ x 1 ∧ 1 - x 0 ≤ x 1
  | 3 => 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 0 ≤ 1 - x 1

private lemma mem_unitSquareFour_halfplanes {t : Fin 4} {x : Vec2}
    (hx : x ∈ (unitSquareFourTriangulation t).closedSimplex) :
    unitSquareHalfplaneProp t x := by
  obtain ⟨w, hw0, hw1, rfl⟩ := (Affine.Simplex.mem_closedSimplex_iff _).mp hx
  rw [Fin.sum_univ_three] at hw1 ⊢
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by fin_cases t <;> simp) with
    rfl | rfl | rfl | rfl
  · dsimp only [unitSquareHalfplaneProp, unitSquareFourTriangulation_points, unitSquareCrossPts]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      unitSquareCenter_def]
    refine ⟨?_, ?_, ?_⟩ <;> linarith [hw0 0, hw0 1, hw0 2]
  · dsimp only [unitSquareHalfplaneProp, unitSquareFourTriangulation_points, unitSquareCrossPts]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      unitSquareCenter_def]
    refine ⟨?_, ?_, ?_⟩ <;> linarith [hw0 0, hw0 1, hw0 2]
  · dsimp only [unitSquareHalfplaneProp, unitSquareFourTriangulation_points, unitSquareCrossPts]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      unitSquareCenter_def]
    refine ⟨?_, ?_, ?_⟩ <;> linarith [hw0 0, hw0 1, hw0 2]
  · dsimp only [unitSquareHalfplaneProp, unitSquareFourTriangulation_points, unitSquareCrossPts]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      unitSquareCenter_def]
    refine ⟨?_, ?_, ?_⟩ <;> linarith [hw0 0, hw0 1, hw0 2]

private def unitSquareLineProp (t : Fin 4) (x : Vec2) : Prop :=
  match t with
  | 0 => (x 1 = x 0 → x ∈ segment ℝ (mkV2 0 0) unitSquareCenter) ∧
      (x 1 = 1 - x 0 → x ∈ segment ℝ (mkV2 1 0) unitSquareCenter)
  | 1 => (x 1 = 1 - x 0 → x ∈ segment ℝ (mkV2 1 0) unitSquareCenter) ∧
      (x 1 = x 0 → x ∈ segment ℝ (mkV2 1 1) unitSquareCenter)
  | 2 => (x 1 = x 0 → x ∈ segment ℝ (mkV2 1 1) unitSquareCenter) ∧
      (x 1 = 1 - x 0 → x ∈ segment ℝ (mkV2 0 1) unitSquareCenter)
  | 3 => (x 1 = 1 - x 0 → x ∈ segment ℝ (mkV2 0 1) unitSquareCenter) ∧
      (x 1 = x 0 → x ∈ segment ℝ (mkV2 0 0) unitSquareCenter)

private lemma mem_unitSquareFour_of_line {t : Fin 4} {x : Vec2}
    (hx : x ∈ (unitSquareFourTriangulation t).closedSimplex) :
    unitSquareLineProp t x := by
  obtain ⟨w, hw0, hw1, rfl⟩ := (Affine.Simplex.mem_closedSimplex_iff _).mp hx
  rw [Fin.sum_univ_three] at hw1
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by fin_cases t <;> simp) with
    rfl | rfl | rfl | rfl
  · dsimp only [unitSquareLineProp]
    constructor <;> intro h
    · rw [Fin.sum_univ_three] at h
      simp only [unitSquareFourTriangulation_points, unitSquareCrossPts, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, unitSquareCenter_def] at h
      rw [segment_eq_image]; refine ⟨w 2, ⟨hw0 2, by linarith [hw0 0, hw0 1]⟩, ?_⟩
      ext m; rcases (show m = 0 ∨ m = 1 by fin_cases m <;> simp) with rfl | rfl <;>
        simp [Fin.sum_univ_three, unitSquareCrossPts, unitSquareCenter_def]; linarith [hw0 1]
    · rw [Fin.sum_univ_three] at h
      simp only [unitSquareFourTriangulation_points, unitSquareCrossPts, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, unitSquareCenter_def] at h
      rw [segment_eq_image]; refine ⟨w 2, ⟨hw0 2, by linarith [hw0 0, hw0 1]⟩, ?_⟩
      ext m; rcases (show m = 0 ∨ m = 1 by fin_cases m <;> simp) with rfl | rfl <;>
        simp [Fin.sum_univ_three, unitSquareCrossPts, unitSquareCenter_def]; linarith [hw0 0]
  · dsimp only [unitSquareLineProp]
    constructor <;> intro h
    · rw [Fin.sum_univ_three] at h
      simp only [unitSquareFourTriangulation_points, unitSquareCrossPts, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, unitSquareCenter_def] at h
      rw [segment_eq_image]; refine ⟨w 2, ⟨hw0 2, by linarith [hw0 0, hw0 1]⟩, ?_⟩
      ext m; rcases (show m = 0 ∨ m = 1 by fin_cases m <;> simp) with rfl | rfl <;>
        simp [Fin.sum_univ_three, unitSquareCrossPts, unitSquareCenter_def] <;> linarith [hw0 1]
    · rw [Fin.sum_univ_three] at h
      simp only [unitSquareFourTriangulation_points, unitSquareCrossPts, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, unitSquareCenter_def] at h
      rw [segment_eq_image]; refine ⟨w 2, ⟨hw0 2, by linarith [hw0 0, hw0 1]⟩, ?_⟩
      ext m; rcases (show m = 0 ∨ m = 1 by fin_cases m <;> simp) with rfl | rfl <;>
        simp [Fin.sum_univ_three, unitSquareCrossPts, unitSquareCenter_def] <;> linarith [hw0 0]
  · dsimp only [unitSquareLineProp]
    constructor <;> intro h
    · rw [Fin.sum_univ_three] at h
      simp only [unitSquareFourTriangulation_points, unitSquareCrossPts, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, unitSquareCenter_def] at h
      rw [segment_eq_image]; refine ⟨w 2, ⟨hw0 2, by linarith [hw0 0, hw0 1]⟩, ?_⟩
      ext m; rcases (show m = 0 ∨ m = 1 by fin_cases m <;> simp) with rfl | rfl <;>
        simp [Fin.sum_univ_three, unitSquareCrossPts, unitSquareCenter_def] <;> linarith [hw0 1]
    · rw [Fin.sum_univ_three] at h
      simp only [unitSquareFourTriangulation_points, unitSquareCrossPts, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, unitSquareCenter_def] at h
      rw [segment_eq_image]; refine ⟨w 2, ⟨hw0 2, by linarith [hw0 0, hw0 1]⟩, ?_⟩
      ext m; rcases (show m = 0 ∨ m = 1 by fin_cases m <;> simp) with rfl | rfl <;>
        simp [Fin.sum_univ_three, unitSquareCrossPts, unitSquareCenter_def] <;> linarith [hw0 0]
  · dsimp only [unitSquareLineProp]
    constructor <;> intro h
    · rw [Fin.sum_univ_three] at h
      simp only [unitSquareFourTriangulation_points, unitSquareCrossPts, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, unitSquareCenter_def] at h
      rw [segment_eq_image]; refine ⟨w 2, ⟨hw0 2, by linarith [hw0 0, hw0 1]⟩, ?_⟩
      ext m; rcases (show m = 0 ∨ m = 1 by fin_cases m <;> simp) with rfl | rfl <;>
        simp [Fin.sum_univ_three, unitSquareCrossPts, unitSquareCenter_def]; linarith [hw0 1]
    · rw [Fin.sum_univ_three] at h
      simp only [unitSquareFourTriangulation_points, unitSquareCrossPts, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, unitSquareCenter_def] at h
      rw [segment_eq_image]; refine ⟨w 2, ⟨hw0 2, by linarith [hw0 0, hw0 1]⟩, ?_⟩
      ext m; rcases (show m = 0 ∨ m = 1 by fin_cases m <;> simp) with rfl | rfl <;>
        simp [Fin.sum_univ_three, unitSquareCrossPts, unitSquareCenter_def]; linarith [hw0 0]

/-- `unitSquareFourTriangulation` is a conformal planar triangulation. -/
public theorem isConformalTriangulation_unitSquareFour :
    SimplexSpline.IsConformalTriangulation unitSquareFourTriangulation := by
  have he : ∀ (t : Fin 4) (u v : Vec2),
      (u = (unitSquareFourTriangulation t).points 0 ∧
          v = (unitSquareFourTriangulation t).points 1) ∨
        (u = (unitSquareFourTriangulation t).points 1 ∧
          v = (unitSquareFourTriangulation t).points 2) ∨
        (u = (unitSquareFourTriangulation t).points 2 ∧
          v = (unitSquareFourTriangulation t).points 0) →
        s(u, v) ∈ SimplexSpline.triEdgeSet (unitSquareFourTriangulation t) := by
    intro t u v h
    rw [SimplexSpline.mem_triEdgeSet_iff]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hv_mem : ∀ (t : Fin 4), unitSquareCenter ∈
      SimplexSpline.triVertexSet (unitSquareFourTriangulation t) := fun t ↦ by
    have h2 : (unitSquareFourTriangulation t).points 2 = unitSquareCenter :=
      unitSquareCrossPts_two t
    exact h2 ▸ SimplexSpline.point_mem_triVertexSet (unitSquareFourTriangulation t) 2
  have hv_closed : ∀ (t : Fin 4), unitSquareCenter ∈
      (unitSquareFourTriangulation t).closedSimplex := fun t ↦ by
    have h2 : (unitSquareFourTriangulation t).points 2 = unitSquareCenter :=
      unitSquareCrossPts_two t
    exact h2 ▸ (unitSquareFourTriangulation t).point_mem_closedSimplex 2
  have hinter_pt : ∀ (t₁ t₂ : Fin 4)
      (h1 : ∀ x ∈ (unitSquareFourTriangulation t₁).closedSimplex ∩
        (unitSquareFourTriangulation t₂).closedSimplex, x = unitSquareCenter),
      (unitSquareFourTriangulation t₁).closedSimplex ∩
        (unitSquareFourTriangulation t₂).closedSimplex = {unitSquareCenter} := fun t₁ t₂ h1 ↦
    Subset.antisymm (fun x hx ↦ Set.mem_singleton_iff.mpr (h1 x hx))
      (Set.singleton_subset_iff.mpr ⟨hv_closed t₁, hv_closed t₂⟩)
  have hinter_seg : ∀ (t₁ t₂ : Fin 4) (u v : Vec2),
      s(u, v) ∈ SimplexSpline.triEdgeSet (unitSquareFourTriangulation t₁) →
      s(u, v) ∈ SimplexSpline.triEdgeSet (unitSquareFourTriangulation t₂) →
      (∀ x ∈ (unitSquareFourTriangulation t₁).closedSimplex ∩
        (unitSquareFourTriangulation t₂).closedSimplex, x ∈ segment ℝ u v) →
      (unitSquareFourTriangulation t₁).closedSimplex ∩
        (unitSquareFourTriangulation t₂).closedSimplex = segment ℝ u v :=
    fun t₁ t₂ u v h1 h2 hsub ↦ Subset.antisymm hsub (Set.subset_inter
      (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ h1).2.2.2
      (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ h2).2.2.2)
  have heq_center : ∀ x : Vec2, x 0 = 1 / 2 → x 1 = 1 / 2 → x = unitSquareCenter := fun x h0 h1 ↦ by
    ext m; rcases (show m = 0 ∨ m = 1 by fin_cases m <;> simp) with rfl | rfl
    · simpa [unitSquareCenter_def] using h0
    · simpa [unitSquareCenter_def] using h1
  intro t₁ t₂ hne
  rcases (show t₁ = 0 ∨ t₁ = 1 ∨ t₁ = 2 ∨ t₁ = 3 by fin_cases t₁ <;> simp) with
      rfl | rfl | rfl | rfl <;>
    rcases (show t₂ = 0 ∨ t₂ = 1 ∨ t₂ = 2 ∨ t₂ = 3 by fin_cases t₂ <;> simp) with
      rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · have he0 := he 0 (mkV2 1 0) unitSquareCenter (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have he1 := he 1 unitSquareCenter (mkV2 1 0) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    rw [Sym2.eq_swap] at he1
    exact Or.inr (Or.inr ⟨mkV2 1 0, unitSquareCenter, he0, he1,
      hinter_seg 0 1 _ _ he0 he1 fun x ⟨hx0, hx1⟩ ↦ by
        have h0 := mem_unitSquareFour_halfplanes (t := 0) hx0
        have h1 := mem_unitSquareFour_halfplanes (t := 1) hx1
        dsimp only [unitSquareHalfplaneProp] at h0 h1
        exact (mem_unitSquareFour_of_line (t := 0) hx0).2 (le_antisymm h0.2.2 h1.2.1)⟩)
  · refine Or.inr (Or.inl ⟨unitSquareCenter, hv_mem 0, hv_mem 2,
      hinter_pt 0 2 fun x ⟨hx0, hx2⟩ ↦ ?_⟩)
    have h0 := mem_unitSquareFour_halfplanes (t := 0) hx0
    have h2 := mem_unitSquareFour_halfplanes (t := 2) hx2
    dsimp only [unitSquareHalfplaneProp] at h0 h2
    exact heq_center x (by linarith) (by linarith)
  · have he0 := he 0 unitSquareCenter (mkV2 0 0) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have he3 := he 3 (mkV2 0 0) unitSquareCenter (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rw [Sym2.eq_swap] at he0
    exact Or.inr (Or.inr ⟨mkV2 0 0, unitSquareCenter, he0, he3,
      hinter_seg 0 3 _ _ he0 he3 fun x ⟨hx0, hx3⟩ ↦ by
        have h0 := mem_unitSquareFour_halfplanes (t := 0) hx0
        have h3 := mem_unitSquareFour_halfplanes (t := 3) hx3
        dsimp only [unitSquareHalfplaneProp] at h0 h3
        exact (mem_unitSquareFour_of_line (t := 0) hx0).1 (le_antisymm h0.2.1 h3.2.1)⟩)
  · have he1 := he 1 unitSquareCenter (mkV2 1 0) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have he0 := he 0 (mkV2 1 0) unitSquareCenter (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rw [Sym2.eq_swap] at he1
    exact Or.inr (Or.inr ⟨mkV2 1 0, unitSquareCenter, he1, he0,
      hinter_seg 1 0 _ _ he1 he0 fun x ⟨hx1, hx0⟩ ↦ by
        have h0 := mem_unitSquareFour_halfplanes (t := 0) hx0
        have h1 := mem_unitSquareFour_halfplanes (t := 1) hx1
        dsimp only [unitSquareHalfplaneProp] at h0 h1
        exact (mem_unitSquareFour_of_line (t := 1) hx1).1 (le_antisymm h0.2.2 h1.2.1)⟩)
  · exact absurd rfl hne
  · have he1 := he 1 (mkV2 1 1) unitSquareCenter (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have he2 := he 2 unitSquareCenter (mkV2 1 1) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    rw [Sym2.eq_swap] at he2
    exact Or.inr (Or.inr ⟨mkV2 1 1, unitSquareCenter, he1, he2,
      hinter_seg 1 2 _ _ he1 he2 fun x ⟨hx1, hx2⟩ ↦ by
        have h1 := mem_unitSquareFour_halfplanes (t := 1) hx1
        have h2 := mem_unitSquareFour_halfplanes (t := 2) hx2
        dsimp only [unitSquareHalfplaneProp] at h1 h2
        exact (mem_unitSquareFour_of_line (t := 1) hx1).2 (le_antisymm h1.2.2 h2.2.1)⟩)
  · refine Or.inr (Or.inl ⟨unitSquareCenter, hv_mem 1, hv_mem 3,
      hinter_pt 1 3 fun x ⟨hx1, hx3⟩ ↦ ?_⟩)
    have h1 := mem_unitSquareFour_halfplanes (t := 1) hx1
    have h3 := mem_unitSquareFour_halfplanes (t := 3) hx3
    dsimp only [unitSquareHalfplaneProp] at h1 h3
    exact heq_center x (by linarith) (by linarith)
  · refine Or.inr (Or.inl ⟨unitSquareCenter, hv_mem 2, hv_mem 0,
      hinter_pt 2 0 fun x ⟨hx2, hx0⟩ ↦ ?_⟩)
    have h0 := mem_unitSquareFour_halfplanes (t := 0) hx0
    have h2 := mem_unitSquareFour_halfplanes (t := 2) hx2
    dsimp only [unitSquareHalfplaneProp] at h0 h2
    exact heq_center x (by linarith) (by linarith)
  · have he2 := he 2 unitSquareCenter (mkV2 1 1) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have he1 := he 1 (mkV2 1 1) unitSquareCenter (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rw [Sym2.eq_swap] at he2
    exact Or.inr (Or.inr ⟨mkV2 1 1, unitSquareCenter, he2, he1,
      hinter_seg 2 1 _ _ he2 he1 fun x ⟨hx2, hx1⟩ ↦ by
        have h1 := mem_unitSquareFour_halfplanes (t := 1) hx1
        have h2 := mem_unitSquareFour_halfplanes (t := 2) hx2
        dsimp only [unitSquareHalfplaneProp] at h1 h2
        exact (mem_unitSquareFour_of_line (t := 2) hx2).1 (le_antisymm h1.2.2 h2.2.1)⟩)
  · exact absurd rfl hne
  · have he2 := he 2 (mkV2 0 1) unitSquareCenter (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have he3 := he 3 unitSquareCenter (mkV2 0 1) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    rw [Sym2.eq_swap] at he3
    exact Or.inr (Or.inr ⟨mkV2 0 1, unitSquareCenter, he2, he3,
      hinter_seg 2 3 _ _ he2 he3 fun x ⟨hx2, hx3⟩ ↦ by
        have h2 := mem_unitSquareFour_halfplanes (t := 2) hx2
        have h3 := mem_unitSquareFour_halfplanes (t := 3) hx3
        dsimp only [unitSquareHalfplaneProp] at h2 h3
        exact (mem_unitSquareFour_of_line (t := 2) hx2).2 (by linarith)⟩)
  · have he3 := he 3 (mkV2 0 0) unitSquareCenter (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have he0 := he 0 unitSquareCenter (mkV2 0 0) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    rw [Sym2.eq_swap] at he0
    exact Or.inr (Or.inr ⟨mkV2 0 0, unitSquareCenter, he3, he0,
      hinter_seg 3 0 _ _ he3 he0 fun x ⟨hx3, hx0⟩ ↦ by
        have h0 := mem_unitSquareFour_halfplanes (t := 0) hx0
        have h3 := mem_unitSquareFour_halfplanes (t := 3) hx3
        dsimp only [unitSquareHalfplaneProp] at h0 h3
        exact (mem_unitSquareFour_of_line (t := 3) hx3).2 (le_antisymm h0.2.1 h3.2.1)⟩)
  · refine Or.inr (Or.inl ⟨unitSquareCenter, hv_mem 3, hv_mem 1,
      hinter_pt 3 1 fun x ⟨hx3, hx1⟩ ↦ ?_⟩)
    have h1 := mem_unitSquareFour_halfplanes (t := 1) hx1
    have h3 := mem_unitSquareFour_halfplanes (t := 3) hx3
    dsimp only [unitSquareHalfplaneProp] at h1 h3
    exact heq_center x (by linarith) (by linarith)
  · have he3 := he 3 unitSquareCenter (mkV2 0 1) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have he2 := he 2 (mkV2 0 1) unitSquareCenter (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rw [Sym2.eq_swap] at he3
    exact Or.inr (Or.inr ⟨mkV2 0 1, unitSquareCenter, he3, he2,
      hinter_seg 3 2 _ _ he3 he2 fun x ⟨hx3, hx2⟩ ↦ by
        have h2 := mem_unitSquareFour_halfplanes (t := 2) hx2
        have h3 := mem_unitSquareFour_halfplanes (t := 3) hx3
        dsimp only [unitSquareHalfplaneProp] at h2 h3
        exact (mem_unitSquareFour_of_line (t := 3) hx3).1 (by linarith)⟩)
  · exact absurd rfl hne

private lemma mkV2_eq_iff (a b c d : ℝ) :
    WithLp.toLp 2 ![a, b] = WithLp.toLp 2 ![c, d] ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun z : Vec2 ↦ z 0) h,
      by simpa using congrArg (fun z : Vec2 ↦ z 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma edgeIncidentTriangles_unitSquareDiag_card :
    (edgeIncidentTriangles unitSquareFourTriangulation
      s(mkV2 0 0, unitSquareCenter)).card = 2 ∧
    (edgeIncidentTriangles unitSquareFourTriangulation
      s(mkV2 1 0, unitSquareCenter)).card = 2 ∧
    (edgeIncidentTriangles unitSquareFourTriangulation
      s(mkV2 1 1, unitSquareCenter)).card = 2 ∧
    (edgeIncidentTriangles unitSquareFourTriangulation
      s(mkV2 0 1, unitSquareCenter)).card = 2 := by
  have hc_eq : unitSquareCenter = WithLp.toLp 2 ![1 / 2, 1 / 2] := rfl
  have hcheck : ∀ (a b : ℝ) (s_set : Finset (Fin 4)),
      (∀ t : Fin 4,
        (s(WithLp.toLp 2 ![a, b], WithLp.toLp 2 ![1 / 2, 1 / 2]) ∈
          SimplexSpline.triEdgeSet (unitSquareFourTriangulation t)) ↔ t ∈ s_set) →
      edgeIncidentTriangles unitSquareFourTriangulation s(mkV2 a b, unitSquareCenter) = s_set := by
    intro a b s_set hiff
    ext t
    change t ∈ edgeIncidentTriangles unitSquareFourTriangulation
      s(WithLp.toLp 2 ![a, b], unitSquareCenter) ↔ t ∈ s_set
    rw [hc_eq, mem_edgeIncidentTriangles_iff, hiff]
  have h00 : edgeIncidentTriangles unitSquareFourTriangulation s(mkV2 0 0, unitSquareCenter) =
      {0, 3} := hcheck 0 0 {0, 3} fun t ↦ by
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by fin_cases t <;> simp) with
        rfl | rfl | rfl | rfl <;>
      simp only [SimplexSpline.mem_triEdgeSet_iff, unitSquareFourTriangulation_points,
        unitSquareCrossPts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hc_eq,
        Sym2.eq_iff, mkV2_eq_iff, Finset.mem_insert, Finset.mem_singleton] <;> norm_num
  have h10 : edgeIncidentTriangles unitSquareFourTriangulation s(mkV2 1 0, unitSquareCenter) =
      {0, 1} := hcheck 1 0 {0, 1} fun t ↦ by
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by fin_cases t <;> simp) with
        rfl | rfl | rfl | rfl <;>
      simp only [SimplexSpline.mem_triEdgeSet_iff, unitSquareFourTriangulation_points,
        unitSquareCrossPts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hc_eq,
        Sym2.eq_iff, mkV2_eq_iff, Finset.mem_insert, Finset.mem_singleton] <;> norm_num
  have h11 : edgeIncidentTriangles unitSquareFourTriangulation s(mkV2 1 1, unitSquareCenter) =
      {1, 2} := hcheck 1 1 {1, 2} fun t ↦ by
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by fin_cases t <;> simp) with
        rfl | rfl | rfl | rfl <;>
      simp only [SimplexSpline.mem_triEdgeSet_iff, unitSquareFourTriangulation_points,
        unitSquareCrossPts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hc_eq,
        Sym2.eq_iff, mkV2_eq_iff, Finset.mem_insert, Finset.mem_singleton] <;> norm_num
  have h01 : edgeIncidentTriangles unitSquareFourTriangulation s(mkV2 0 1, unitSquareCenter) =
      {2, 3} := hcheck 0 1 {2, 3} fun t ↦ by
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by fin_cases t <;> simp) with
        rfl | rfl | rfl | rfl <;>
      simp only [SimplexSpline.mem_triEdgeSet_iff, unitSquareFourTriangulation_points,
        unitSquareCrossPts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hc_eq,
        Sym2.eq_iff, mkV2_eq_iff, Finset.mem_insert, Finset.mem_singleton] <;> norm_num
  rw [h00, h10, h11, h01]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- The center vertex `(1 / 2, 1 / 2)` is an interior vertex of `unitSquareFourTriangulation`. -/
public theorem isInteriorVertex_unitSquareCenter :
    IsInteriorVertex unitSquareFourTriangulation unitSquareCenter := by
  rw [isInteriorVertex_iff]
  have hpt2 : (unitSquareFourTriangulation 0).points 2 = unitSquareCenter := rfl
  refine ⟨(SimplexSpline.mem_triVertices_iff _).mpr
    ⟨0, hpt2 ▸ SimplexSpline.point_mem_triVertexSet (unitSquareFourTriangulation 0) 2⟩,
    fun e he hve ↦ ?_⟩
  obtain ⟨t, het⟩ := (SimplexSpline.mem_triEdges_iff _).mp he
  rw [SimplexSpline.mem_triEdgeSet_iff] at het
  have hc := edgeIncidentTriangles_unitSquareDiag_card
  have hc_eq : unitSquareCenter = WithLp.toLp 2 ![1 / 2, 1 / 2] := rfl
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by fin_cases t <;> simp) with
    rfl | rfl | rfl | rfl
  · simp only [unitSquareFourTriangulation_points, unitSquareCrossPts, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at het
    rcases het with rfl | rfl | rfl
    · exfalso
      rw [hc_eq, Sym2.mem_iff, mkV2_eq_iff, mkV2_eq_iff] at hve; norm_num at hve
    · rw [isInteriorEdge_iff]; exact hc.2.1
    · rw [isInteriorEdge_iff, Sym2.eq_swap]; exact hc.1
  · simp only [unitSquareFourTriangulation_points, unitSquareCrossPts, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at het
    rcases het with rfl | rfl | rfl
    · exfalso
      rw [hc_eq, Sym2.mem_iff, mkV2_eq_iff, mkV2_eq_iff] at hve; norm_num at hve
    · rw [isInteriorEdge_iff]; exact hc.2.2.1
    · rw [isInteriorEdge_iff, Sym2.eq_swap]; exact hc.2.1
  · simp only [unitSquareFourTriangulation_points, unitSquareCrossPts, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at het
    rcases het with rfl | rfl | rfl
    · exfalso
      rw [hc_eq, Sym2.mem_iff, mkV2_eq_iff, mkV2_eq_iff] at hve; norm_num at hve
    · rw [isInteriorEdge_iff]; exact hc.2.2.2
    · rw [isInteriorEdge_iff, Sym2.eq_swap]; exact hc.2.2.1
  · simp only [unitSquareFourTriangulation_points, unitSquareCrossPts, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at het
    rcases het with rfl | rfl | rfl
    · exfalso
      rw [hc_eq, Sym2.mem_iff, mkV2_eq_iff, mkV2_eq_iff] at hve; norm_num at hve
    · rw [isInteriorEdge_iff]; exact hc.1
    · rw [isInteriorEdge_iff, Sym2.eq_swap]; exact hc.2.2.2

/-- The diagonal half-edge `s((0, 0), (1 / 2, 1 / 2))` is an interior edge of
`unitSquareFourTriangulation`. -/
public theorem isInteriorEdge_unitSquareDiagEdge :
    IsInteriorEdge unitSquareFourTriangulation s(WithLp.toLp 2 ![0, 0], unitSquareCenter) :=
  edgeIncidentTriangles_unitSquareDiag_card.1

/-- Opposite-edge normal closure instantiated on `unitSquareCenter` of
`unitSquareFourTriangulation`. -/
public theorem sum_vertexOppositeOutwardNormalVec_unitSquareCenter_eq_zero :
    ∑ t ∈ incidentTriangles unitSquareFourTriangulation unitSquareCenter,
      vertexOppositeOutwardNormalVec (unitSquareFourTriangulation t) unitSquareCenter = 0 :=
  sum_vertexOppositeOutwardNormalVec_eq_zero isConformalTriangulation_unitSquareFour
    isInteriorVertex_unitSquareCenter

/-- Opposite-edge normal spanning instantiated on `unitSquareCenter` of
`unitSquareFourTriangulation`. -/
public theorem eq_zero_of_forall_inner_unitSquareCenter_eq_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ t ∈ incidentTriangles unitSquareFourTriangulation unitSquareCenter,
      ⟪x, vertexOppositeOutwardNormalVec (unitSquareFourTriangulation t) unitSquareCenter⟫_ℝ = 0) :
    x = 0 :=
  eq_zero_of_forall_inner_vertexOppositeOutwardNormalVec_eq_zero
    isConformalTriangulation_unitSquareFour isInteriorVertex_unitSquareCenter hx

/-- The bottom boundary edge `s((0, 0), (1, 0))` is a boundary edge of
`unitSquareFourTriangulation`. -/
public theorem isBoundaryEdge_unitSquareBottomEdge :
    IsBoundaryEdge unitSquareFourTriangulation s(WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]) := by
  have hc_eq : unitSquareCenter = WithLp.toLp 2 ![1 / 2, 1 / 2] := rfl
  have hbot : edgeIncidentTriangles unitSquareFourTriangulation
      s(WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]) = {0} := by
    ext t
    rw [mem_edgeIncidentTriangles_iff, SimplexSpline.mem_triEdgeSet_iff]
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by fin_cases t <;> simp) with
        rfl | rfl | rfl | rfl <;>
      simp only [unitSquareFourTriangulation_points, unitSquareCrossPts, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, hc_eq, Sym2.eq_iff, mkV2_eq_iff,
        Finset.mem_singleton] <;> norm_num
  rw [isBoundaryEdge_iff, hbot, Finset.card_singleton]

/-- Negative witness: the corner `(0, 0)` is NOT an interior vertex of
`unitSquareFourTriangulation`. -/
public theorem not_isInteriorVertex_unitSquareOrigin :
    ¬ IsInteriorVertex unitSquareFourTriangulation (WithLp.toLp 2 ![0, 0]) := fun h ↦
  not_isBoundaryEdge_and_isInteriorEdge unitSquareFourTriangulation
    s(WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0])
    ⟨isBoundaryEdge_unitSquareBottomEdge,
      h.2 s(WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0])
        isBoundaryEdge_unitSquareBottomEdge.mem_triEdges (Sym2.mem_iff.mpr (Or.inl rfl))⟩

/-- Negative witness: vertex-star opposite-edge normal closure FAILS at the boundary corner `(0, 0)`
of `unitSquareFourTriangulation` (the sum equals `(1, 1) ≠ 0`). -/
public theorem sum_vertexOppositeOutwardNormalVec_unitSquareOrigin_ne_zero :
    ∑ t ∈ incidentTriangles unitSquareFourTriangulation (WithLp.toLp 2 ![0, 0]),
      vertexOppositeOutwardNormalVec (unitSquareFourTriangulation t)
        (WithLp.toLp 2 ![0, 0]) ≠ 0 := by
  have hc_eq : unitSquareCenter = WithLp.toLp 2 ![1 / 2, 1 / 2] := rfl
  have hinc : incidentTriangles unitSquareFourTriangulation (WithLp.toLp 2 ![0, 0]) = {0, 3} := by
    ext t
    rw [mem_incidentTriangles_iff, SimplexSpline.mem_triVertexSet_iff]
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by fin_cases t <;> simp) with
        rfl | rfl | rfl | rfl <;>
      simp only [unitSquareFourTriangulation_points, unitSquareCrossPts, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, hc_eq, mkV2_eq_iff, Finset.mem_insert,
        Finset.mem_singleton] <;> norm_num
  have hpos0 : (unitSquareFourTriangulation 0).IsPositivelyOriented := by
    rw [Affine.Simplex.isPositivelyOriented_iff, orientationDet_planarTriangle_eq]
    norm_num [unitSquareCrossPts, unitSquareCenter_def]
  have hpos3 : (unitSquareFourTriangulation 3).IsPositivelyOriented := by
    rw [Affine.Simplex.isPositivelyOriented_iff, orientationDet_planarTriangle_eq]
    norm_num [unitSquareCrossPts, unitSquareCenter_def]
  have hv0 : vertexOppositeOutwardNormalVec (unitSquareFourTriangulation 0)
      (WithLp.toLp 2 ![0, 0]) =
      EuclideanSpace.curl2Dₗᵢ (unitSquareCenter - WithLp.toLp 2 ![1, 0]) := by
    have hpt0 : (unitSquareFourTriangulation 0).points 0 = WithLp.toLp 2 ![0, 0] := rfl
    rw [← hpt0, vertexOppositeOutwardNormalVec_points,
      oppositeOutwardNormalVec_eq_curl2D_of_isPositivelyOriented hpos0]
    rfl
  have hv3 : vertexOppositeOutwardNormalVec (unitSquareFourTriangulation 3)
      (WithLp.toLp 2 ![0, 0]) =
      EuclideanSpace.curl2Dₗᵢ (WithLp.toLp 2 ![0, 1] - unitSquareCenter) := by
    have hpt3 : (unitSquareFourTriangulation 3).points 1 = WithLp.toLp 2 ![0, 0] := rfl
    rw [← hpt3, vertexOppositeOutwardNormalVec_points,
      oppositeOutwardNormalVec_eq_curl2D_of_isPositivelyOriented hpos3]
    rfl
  rw [hinc, Finset.sum_pair (by decide), hv0, hv3]
  intro hzero
  have hcoord := congrArg (fun z : Vec2 ↦ z 0) hzero
  simp only [PiLp.add_apply, PiLp.zero_apply, EuclideanSpace.curl2Dₗᵢ_apply_zero,
    PiLp.sub_apply, unitSquareCenter_def, Matrix.cons_val_zero, Matrix.cons_val_one] at hcoord
  norm_num at hcoord

/-- Negative witness: `ℝ²` spanning of opposite-edge normals can also fail at a boundary vertex
(even on `unitSquareFourTriangulation` at `(0, 0)`, where `x = (1, -1) ≠ 0` is orthogonal to the
opposite-edge outward normals `(1/2, 1/2)` of both incident triangles `0` and `3`). -/
public theorem exists_ne_zero_forall_inner_unitSquareOrigin_eq_zero :
    ∃ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 ∧
      ∀ t ∈ incidentTriangles unitSquareFourTriangulation (WithLp.toLp 2 ![0, 0]),
        ⟪x, vertexOppositeOutwardNormalVec (unitSquareFourTriangulation t)
          (WithLp.toLp 2 ![0, 0])⟫_ℝ = 0 := by
  have hc_eq : unitSquareCenter = WithLp.toLp 2 ![1 / 2, 1 / 2] := rfl
  have hinc : incidentTriangles unitSquareFourTriangulation (WithLp.toLp 2 ![0, 0]) = {0, 3} := by
    ext t
    rw [mem_incidentTriangles_iff, SimplexSpline.mem_triVertexSet_iff]
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by fin_cases t <;> simp) with
        rfl | rfl | rfl | rfl <;>
      simp only [unitSquareFourTriangulation_points, unitSquareCrossPts, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, hc_eq, mkV2_eq_iff, Finset.mem_insert,
        Finset.mem_singleton] <;> norm_num
  have hpos0 : (unitSquareFourTriangulation 0).IsPositivelyOriented := by
    rw [Affine.Simplex.isPositivelyOriented_iff, orientationDet_planarTriangle_eq]
    norm_num [unitSquareCrossPts, unitSquareCenter_def]
  have hpos3 : (unitSquareFourTriangulation 3).IsPositivelyOriented := by
    rw [Affine.Simplex.isPositivelyOriented_iff, orientationDet_planarTriangle_eq]
    norm_num [unitSquareCrossPts, unitSquareCenter_def]
  refine ⟨WithLp.toLp 2 ![1, -1], ?_, fun t ht ↦ ?_⟩
  · intro h0
    have h1 := congrArg (fun z : Vec2 ↦ z 0) h0
    norm_num at h1
  · rw [hinc] at ht
    rcases Finset.mem_insert.mp ht with rfl | ht3
    · have hpt0 : (unitSquareFourTriangulation 0).points 0 = WithLp.toLp 2 ![0, 0] := rfl
      rw [← hpt0, vertexOppositeOutwardNormalVec_points,
        oppositeOutwardNormalVec_eq_curl2D_of_isPositivelyOriented hpos0,
        show (0 + 1 : Fin 3) = 1 from rfl, show (0 + 2 : Fin 3) = 2 from rfl,
        PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, EuclideanSpace.curl2Dₗᵢ_apply_zero,
        EuclideanSpace.curl2Dₗᵢ_apply_one, PiLp.sub_apply, unitSquareFourTriangulation_points,
        unitSquareCrossPts, unitSquareCenter_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      norm_num
    · obtain rfl : t = 3 := Finset.mem_singleton.mp ht3
      have hpt3 : (unitSquareFourTriangulation 3).points 1 = WithLp.toLp 2 ![0, 0] := rfl
      rw [← hpt3, vertexOppositeOutwardNormalVec_points,
        oppositeOutwardNormalVec_eq_curl2D_of_isPositivelyOriented hpos3,
        show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl,
        PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, EuclideanSpace.curl2Dₗᵢ_apply_zero,
        EuclideanSpace.curl2Dₗᵢ_apply_one, PiLp.sub_apply, unitSquareFourTriangulation_points,
        unitSquareCrossPts, unitSquareCenter_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      norm_num

end UnitSquareCrossWitnesses

end FiniteElement
