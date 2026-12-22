module

public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Topology.Dimension.GeneralPosition
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Avoiding Segments, Avoiding Edges, and Collinearity-Safe Perturbation

Planar straight-line geometric graph foundations in `EuclideanSpace ℝ (Fin 2)` for pairs of
*avoiding* segments and edges (opposite sides of a strictly convex quadrilateral):

* **Avoiding segments (`PaperLib.EuclideanGeometry.AreAvoidingSegments`)**: symmetry and
  endpoint-swap invariance, pairwise vertex distinctness, non-collinearity of vertex triples,
  general position of the four endpoints, segment disjointness, the exact open half-plane product
  characterization via `EuclideanGeometry.stdPlaneOrientation.areaForm`
  (`PaperLib.EuclideanGeometry.areAvoidingSegments_iff_areaForm_mul_pos`), and clockwise strictly
  convex quadrilateral extraction with unique interior diagonal intersection.
* **Avoiding edges (`PaperLib.SimpleGraph.AreAvoidingEdges`,
  `PaperLib.SimpleGraph.HasAvoidingEdges`)**: unordered edge characterization, subgraph
  monotonicity, homomorphism and isomorphism transport, and concrete positive and negative
  unit-square benchmarks (opposite edges vs diagonals).
* **Collinearity-safe general-position perturbation
  (`PaperLib.SimpleGraph.exists_inGeneralPosition_not_hasAvoidingEdges`)**: any finite injective
  geometric graph without avoiding edges in which every vertex collinear with an edge lies strictly
  between its endpoints admits a general-position perturbation without avoiding edges, together
  with an exterior-collinearity sharpness counterexample.

## Main declarations

* `PaperLib.EuclideanGeometry.AreAvoidingSegments`,
  `PaperLib.EuclideanGeometry.areAvoidingSegments_def`,
  `PaperLib.EuclideanGeometry.areAvoidingSegments_iff`,
  `PaperLib.EuclideanGeometry.areAvoidingSegments_iff_areaForm_mul_pos`,
  `PaperLib.EuclideanGeometry.AreAvoidingSegments.exists_clockwise_quadrilateral`.
* `PaperLib.SimpleGraph.AreAvoidingEdges`, `PaperLib.SimpleGraph.areAvoidingEdges_def`,
  `PaperLib.SimpleGraph.areAvoidingEdges_iff`, `PaperLib.SimpleGraph.areAvoidingEdges_mk_iff`,
  `PaperLib.SimpleGraph.HasAvoidingEdges`, `PaperLib.SimpleGraph.hasAvoidingEdges_def`,
  `PaperLib.SimpleGraph.hasAvoidingEdges_iff`, `PaperLib.SimpleGraph.not_hasAvoidingEdges_mono`.
* `PaperLib.SimpleGraph.exists_inGeneralPosition_not_hasAvoidingEdges`,
  `PaperLib.SimpleGraph.exists_exterior_collinear_perturbation_hasAvoidingEdges`.

## References

* Rom Pinchasi, *A note on lenses in arrangements of pairwise intersecting circles in the
  plane*, arXiv:2403.05270 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace PaperLib.EuclideanGeometry

open _root_.EuclideanGeometry
open scoped _root_.EuclideanGeometry

/-! ### 1. Avoiding Segments, Half-Plane Characterization, and Convex Quadrilaterals -/

/-- Two segments with endpoints `(a, b)` and `(c, d)` in `EuclideanSpace ℝ (Fin 2)` are
**avoiding** if they occur as opposite edges of a strictly convex planar quadrilateral. -/
def AreAvoidingSegments (a b c d : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ q : Polygon (EuclideanSpace ℝ (Fin 2)) 4,
    (q.IsStrictlyPosConvex stdPlaneOrientation ∨
      q.reverse.IsStrictlyPosConvex stdPlaneOrientation) ∧
    s(q 0, q 1) = s(a, b) ∧ s(q 2, q 3) = s(c, d)

/-- Definitional expansion of `PaperLib.EuclideanGeometry.AreAvoidingSegments`. -/
theorem areAvoidingSegments_def (a b c d : EuclideanSpace ℝ (Fin 2)) :
    AreAvoidingSegments a b c d ↔
      ∃ q : Polygon (EuclideanSpace ℝ (Fin 2)) 4,
        (q.IsStrictlyPosConvex stdPlaneOrientation ∨
          q.reverse.IsStrictlyPosConvex stdPlaneOrientation) ∧
        s(q 0, q 1) = s(a, b) ∧ s(q 2, q 3) = s(c, d) := Iff.rfl

/-- Existential characterization of `PaperLib.EuclideanGeometry.AreAvoidingSegments`. -/
@[grind =]
theorem areAvoidingSegments_iff {a b c d : EuclideanSpace ℝ (Fin 2)} :
    AreAvoidingSegments a b c d ↔
      ∃ q : Polygon (EuclideanSpace ℝ (Fin 2)) 4,
        (q.IsStrictlyPosConvex stdPlaneOrientation ∨
          q.reverse.IsStrictlyPosConvex stdPlaneOrientation) ∧
        s(q 0, q 1) = s(a, b) ∧ s(q 2, q 3) = s(c, d) := Iff.rfl

private lemma areaForm_swap_endpoints (a b x : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (a -ᵥ b) (x -ᵥ b) =
      -stdPlaneOrientation.areaForm (b -ᵥ a) (x -ᵥ a) := by
  simp only [stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply]; ring

private lemma areaForm_mul_swap_left (a b c d : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (a -ᵥ b) (c -ᵥ b) *
        stdPlaneOrientation.areaForm (a -ᵥ b) (d -ᵥ b) =
      stdPlaneOrientation.areaForm (b -ᵥ a) (c -ᵥ a) *
        stdPlaneOrientation.areaForm (b -ᵥ a) (d -ᵥ a) := by
  rw [areaForm_swap_endpoints a b c, areaForm_swap_endpoints a b d, neg_mul_neg]

private lemma areaForm_mul_swap_right (a b c d : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (b -ᵥ a) (d -ᵥ a) *
        stdPlaneOrientation.areaForm (b -ᵥ a) (c -ᵥ a) =
      stdPlaneOrientation.areaForm (b -ᵥ a) (c -ᵥ a) *
        stdPlaneOrientation.areaForm (b -ᵥ a) (d -ᵥ a) := mul_comm _ _

private lemma isStrictlyPosConvex_mk_four_of_areaForm_pos {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h1 : 0 < stdPlaneOrientation.areaForm (b -ᵥ a) (c -ᵥ a))
    (h2 : 0 < stdPlaneOrientation.areaForm (b -ᵥ a) (d -ᵥ a))
    (h3 : 0 < stdPlaneOrientation.areaForm (d -ᵥ c) (a -ᵥ c))
    (h4 : 0 < stdPlaneOrientation.areaForm (d -ᵥ c) (b -ᵥ c)) :
    (⟨![a, b, c, d]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 4).IsStrictlyPosConvex
      stdPlaneOrientation := by
  rw [Polygon.isStrictlyPosConvex_iff]
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
      Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hki hkr ⊢
  all_goals try exact (hki rfl).elim
  all_goals try exact (hkr rfl).elim
  all_goals
    simp only [stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply] at h1 h2 h3 h4 ⊢
    linarith

private lemma areaForm_mul_pos_of_isStrictlyPosConvex_four
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)}
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (hq : q.IsStrictlyPosConvex o) :
    0 < o.areaForm (q 1 -ᵥ q 0) (q 2 -ᵥ q 0) * o.areaForm (q 1 -ᵥ q 0) (q 3 -ᵥ q 0) ∧
      0 < o.areaForm (q 3 -ᵥ q 2) (q 0 -ᵥ q 2) * o.areaForm (q 3 -ᵥ q 2) (q 1 -ᵥ q 2) := by
  have h02 := hq.vertex_mem_openEdgeHalfPlane 0 2 (by decide) (by decide)
  have h03 := hq.vertex_mem_openEdgeHalfPlane 0 3 (by decide) (by decide)
  have h20 := hq.vertex_mem_openEdgeHalfPlane 2 0 (by decide) (by decide)
  have h21 := hq.vertex_mem_openEdgeHalfPlane 2 1 (by decide) (by decide)
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def] at h02 h03 h20 h21
  exact ⟨mul_pos h02 h03, mul_pos h20 h21⟩

/-- **Open half-plane characterization of avoiding segments**: two segments `(a, b)` and `(c, d)`
in `EuclideanSpace ℝ (Fin 2)` are avoiding if and only if `c` and `d` lie in the same open
half-plane determined by the line through `a` and `b`, and `a` and `b` lie in the same open
half-plane determined by the line through `c` and `d`. -/
theorem areAvoidingSegments_iff_areaForm_mul_pos {a b c d : EuclideanSpace ℝ (Fin 2)} :
    AreAvoidingSegments a b c d ↔
      0 < stdPlaneOrientation.areaForm (b -ᵥ a) (c -ᵥ a) *
          stdPlaneOrientation.areaForm (b -ᵥ a) (d -ᵥ a) ∧
        0 < stdPlaneOrientation.areaForm (d -ᵥ c) (a -ᵥ c) *
            stdPlaneOrientation.areaForm (d -ᵥ c) (b -ᵥ c) := by
  constructor
  · rintro ⟨q, hconv, hab, hcd⟩
    have hq_mul :
        0 < stdPlaneOrientation.areaForm (q 1 -ᵥ q 0) (q 2 -ᵥ q 0) *
            stdPlaneOrientation.areaForm (q 1 -ᵥ q 0) (q 3 -ᵥ q 0) ∧
          0 < stdPlaneOrientation.areaForm (q 3 -ᵥ q 2) (q 0 -ᵥ q 2) *
              stdPlaneOrientation.areaForm (q 3 -ᵥ q 2) (q 1 -ᵥ q 2) := by
      rcases hconv with hpos | hrev
      · exact areaForm_mul_pos_of_isStrictlyPosConvex_four hpos
      · have hneg : q.IsStrictlyPosConvex (-stdPlaneOrientation) := by
          have hrr := (Polygon.isStrictlyPosConvex_reverse_neg_orientation_iff
            stdPlaneOrientation q.reverse).mpr hrev
          rwa [Polygon.reverse_reverse] at hrr
        have hm := areaForm_mul_pos_of_isStrictlyPosConvex_four hneg
        simpa only [Orientation.areaForm_neg_orientation, LinearMap.neg_apply, neg_mul_neg] using hm
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.mp hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hq_mul
    · rw [areaForm_mul_swap_right (q 0) (q 1), areaForm_mul_swap_left (q 2) (q 3)]; exact hq_mul
    · rw [areaForm_mul_swap_left (q 0) (q 1), areaForm_mul_swap_right (q 2) (q 3)]; exact hq_mul
    · rw [areaForm_mul_swap_left (q 0) (q 1), areaForm_mul_swap_right (q 0) (q 1),
        areaForm_mul_swap_left (q 2) (q 3), areaForm_mul_swap_right (q 2) (q 3)]; exact hq_mul
  · rintro ⟨h1, h2⟩
    obtain ⟨a₁, a₂, hab_eq, ha12_c, ha12_d⟩ :
        ∃ a₁ a₂, s(a₁, a₂) = s(a, b) ∧
          0 < stdPlaneOrientation.areaForm (a₂ -ᵥ a₁) (c -ᵥ a₁) ∧
          0 < stdPlaneOrientation.areaForm (a₂ -ᵥ a₁) (d -ᵥ a₁) := by
      rcases mul_pos_iff.mp h1 with ⟨hc, hd⟩ | ⟨hc, hd⟩
      · exact ⟨a, b, rfl, hc, hd⟩
      · refine ⟨b, a, Sym2.eq_swap, ?_, ?_⟩ <;> (rw [areaForm_swap_endpoints]; linarith)
    have h2' : 0 < stdPlaneOrientation.areaForm (d -ᵥ c) (a₁ -ᵥ c) *
        stdPlaneOrientation.areaForm (d -ᵥ c) (a₂ -ᵥ c) := by
      rcases Sym2.eq_iff.mp hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h2
      · rwa [mul_comm]
    obtain ⟨a₃, a₄, hcd_eq, ha34_1, ha34_2⟩ :
        ∃ a₃ a₄, s(a₃, a₄) = s(c, d) ∧
          0 < stdPlaneOrientation.areaForm (a₄ -ᵥ a₃) (a₁ -ᵥ a₃) ∧
          0 < stdPlaneOrientation.areaForm (a₄ -ᵥ a₃) (a₂ -ᵥ a₃) := by
      rcases mul_pos_iff.mp h2' with ⟨h1', h2''⟩ | ⟨h1', h2''⟩
      · exact ⟨c, d, rfl, h1', h2''⟩
      · refine ⟨d, c, Sym2.eq_swap, ?_, ?_⟩ <;> (rw [areaForm_swap_endpoints]; linarith)
    have ha12_34 : 0 < stdPlaneOrientation.areaForm (a₂ -ᵥ a₁) (a₃ -ᵥ a₁) ∧
        0 < stdPlaneOrientation.areaForm (a₂ -ᵥ a₁) (a₄ -ᵥ a₁) := by
      rcases Sym2.eq_iff.mp hcd_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha12_c, ha12_d⟩
      · exact ⟨ha12_d, ha12_c⟩
    exact ⟨⟨![a₁, a₂, a₃, a₄]⟩,
      Or.inl (isStrictlyPosConvex_mk_four_of_areaForm_pos ha12_34.1 ha12_34.2 ha34_1 ha34_2),
      hab_eq, hcd_eq⟩

/-- Avoiding segments are symmetric in the two segments. -/
theorem AreAvoidingSegments.symm {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : AreAvoidingSegments a b c d) : AreAvoidingSegments c d a b := by
  rw [areAvoidingSegments_iff_areaForm_mul_pos] at h ⊢; exact ⟨h.2, h.1⟩

/-- Symmetry equivalence for `PaperLib.EuclideanGeometry.AreAvoidingSegments`. -/
theorem areAvoidingSegments_comm {a b c d : EuclideanSpace ℝ (Fin 2)} :
    AreAvoidingSegments c d a b ↔ AreAvoidingSegments a b c d :=
  ⟨AreAvoidingSegments.symm, AreAvoidingSegments.symm⟩

/-- Swapping the endpoints of the first segment preserves `AreAvoidingSegments`. -/
theorem AreAvoidingSegments.swap_left {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : AreAvoidingSegments a b c d) : AreAvoidingSegments b a c d :=
  let ⟨q, hq, hab, hcd⟩ := h; ⟨q, hq, hab.trans Sym2.eq_swap, hcd⟩

/-- Endpoint-swap invariance on the first segment for `AreAvoidingSegments`. -/
theorem areAvoidingSegments_swap_left {a b c d : EuclideanSpace ℝ (Fin 2)} :
    AreAvoidingSegments b a c d ↔ AreAvoidingSegments a b c d :=
  ⟨AreAvoidingSegments.swap_left, AreAvoidingSegments.swap_left⟩

/-- Swapping the endpoints of the second segment preserves `AreAvoidingSegments`. -/
theorem AreAvoidingSegments.swap_right {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : AreAvoidingSegments a b c d) : AreAvoidingSegments a b d c :=
  let ⟨q, hq, hab, hcd⟩ := h; ⟨q, hq, hab, hcd.trans Sym2.eq_swap⟩

/-- Endpoint-swap invariance on the second segment for `AreAvoidingSegments`. -/
theorem areAvoidingSegments_swap_right {a b c d : EuclideanSpace ℝ (Fin 2)} :
    AreAvoidingSegments a b d c ↔ AreAvoidingSegments a b c d :=
  ⟨AreAvoidingSegments.swap_right, AreAvoidingSegments.swap_right⟩

/-- Counterclockwise strictly convex quadrilateral extraction for avoiding segments. -/
theorem AreAvoidingSegments.exists_isStrictlyPosConvex {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : AreAvoidingSegments a b c d) :
    ∃ a₁ a₂ a₃ a₄ : EuclideanSpace ℝ (Fin 2),
      s(a₁, a₂) = s(a, b) ∧ s(a₃, a₄) = s(c, d) ∧
      (⟨![a₁, a₂, a₃, a₄]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 4).IsStrictlyPosConvex
        stdPlaneOrientation := by
  rcases h with ⟨q, hpos | hrev, hab, hcd⟩
  · refine ⟨q 0, q 1, q 2, q 3, hab, hcd, ?_⟩
    have hq : (⟨![q 0, q 1, q 2, q 3]⟩ : Polygon _ 4) = q := by
      apply Polygon.ext; intro i; fin_cases i <;> rfl
    rwa [hq]
  · refine ⟨q 1, q 0, q 3, q 2, (Sym2.eq_swap).trans hab, (Sym2.eq_swap).trans hcd, ?_⟩
    have hrot : (⟨![q 1, q 0, q 3, q 2]⟩ : Polygon _ 4) = q.reverse.rotate.rotate.rotate := by
      apply Polygon.ext; intro i
      fin_cases i <;> simp [Polygon.rotate_apply, Polygon.reverse_apply, finRotate_apply] <;> rfl
    rwa [hrot, Polygon.isStrictlyPosConvex_rotate_iff, Polygon.isStrictlyPosConvex_rotate_iff,
      Polygon.isStrictlyPosConvex_rotate_iff]

private lemma existsUnique_sbtw_diagonals_of_isStrictlyPosConvex
    {p₀ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (hq : (⟨![p₀, p₁, p₂, p₃]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 4).IsStrictlyPosConvex
      stdPlaneOrientation) :
    ∃! m : EuclideanSpace ℝ (Fin 2), Sbtw ℝ p₀ m p₂ ∧ Sbtw ℝ p₁ m p₃ := by
  set ω := stdPlaneOrientation.areaForm
  set A₀ : ℝ := ω (p₁ -ᵥ p₀) (p₂ -ᵥ p₀); set A₁ : ℝ := ω (p₂ -ᵥ p₁) (p₃ -ᵥ p₁)
  set A₂ : ℝ := ω (p₃ -ᵥ p₂) (p₀ -ᵥ p₂); set A₃ : ℝ := ω (p₀ -ᵥ p₃) (p₁ -ᵥ p₃)
  have hA₀ : 0 < A₀ := by
    have h := hq.vertex_mem_openEdgeHalfPlane 0 2 (by decide) (by decide)
    rwa [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def] at h
  have hA₁ : 0 < A₁ := by
    have h := hq.vertex_mem_openEdgeHalfPlane 1 3 (by decide) (by decide)
    rwa [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def] at h
  have hA₂ : 0 < A₂ := by
    have h := hq.vertex_mem_openEdgeHalfPlane 2 0 (by decide) (by decide)
    rwa [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def] at h
  have hA₃ : 0 < A₃ := by
    have h := hq.vertex_mem_openEdgeHalfPlane 3 1 (by decide) (by decide)
    rwa [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def] at h
  have hsum : A₁ + A₃ = A₂ + A₀ := by
    simp only [A₀, A₁, A₂, A₃, ω, stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply]
    ring
  have hS : 0 < A₁ + A₃ := by positivity
  have hS' : 0 < A₂ + A₀ := hsum ▸ hS
  set t₁ : ℝ := A₃ / (A₁ + A₃); set t₂ : ℝ := A₀ / (A₂ + A₀)
  let m : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap p₀ p₂ t₁
  have hm_eq : m = AffineMap.lineMap p₁ p₃ t₂ := by
    have hlin : (A₁ + A₃) • AffineMap.lineMap p₀ p₂ t₁ =
        (A₂ + A₀) • AffineMap.lineMap p₁ p₃ t₂ := by
      have ht₁ : (A₁ + A₃) * t₁ = A₃ := mul_div_cancel₀ A₃ (ne_of_gt hS)
      have ht₂ : (A₂ + A₀) * t₂ = A₀ := mul_div_cancel₀ A₀ (ne_of_gt hS')
      have hcoord : ∀ j : Fin 2, A₁ * p₀ j + A₃ * p₂ j = A₂ * p₁ j + A₀ * p₃ j := fun j ↦ by
        fin_cases j <;>
          (simp only [A₀, A₁, A₂, A₃, ω, stdPlaneOrientation_areaForm_apply, vsub_eq_sub,
             PiLp.sub_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring)
      ext j
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination hcoord j + (p₂ j - p₀ j) * ht₁ - (p₃ j - p₁ j) * ht₂
    rw [← hsum] at hlin
    exact smul_right_injective _ (ne_of_gt hS) hlin
  have hp02 : p₀ ≠ p₂ := fun heq ↦ by
    have h0 := hA₀; dsimp only [A₀, ω] at h0; rw [heq, vsub_self, map_zero] at h0
    exact lt_irrefl 0 h0
  have hp13 : p₁ ≠ p₃ := fun heq ↦ by
    have h1 := hA₁; dsimp only [A₁, ω] at h1; rw [heq, vsub_self, map_zero] at h1
    exact lt_irrefl 0 h1
  refine ⟨m, ⟨sbtw_lineMap_iff.mpr ⟨hp02, div_pos hA₃ hS, (div_lt_one hS).mpr (by linarith)⟩,
    hm_eq ▸ sbtw_lineMap_iff.mpr ⟨hp13, div_pos hA₀ hS', (div_lt_one hS').mpr (by linarith)⟩⟩,
    fun m' ⟨hm'₁, hm'₂⟩ ↦ ?_⟩
  obtain ⟨s₁, _, rfl⟩ := hm'₁.wbtw; obtain ⟨s₂, _, hs₂⟩ := hm'₂.wbtw
  have hr₁ : AffineMap.lineMap p₀ p₂ t₁ = m := rfl
  have hr₂ : AffineMap.lineMap p₁ p₃ t₂ = m := hm_eq.symm
  have hdiag : ω (p₂ -ᵥ p₀) (p₃ -ᵥ p₁) = A₁ + A₃ := by
    simp only [A₁, A₃, ω, stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply]; ring
  have hdiff : (s₁ - t₁) • (p₂ -ᵥ p₀) = (s₂ - t₂) • (p₃ -ᵥ p₁) := by
    calc (s₁ - t₁) • (p₂ -ᵥ p₀)
        = AffineMap.lineMap p₀ p₂ s₁ -ᵥ AffineMap.lineMap p₀ p₂ t₁ := by
            simp [AffineMap.lineMap_apply, sub_smul]
      _ = AffineMap.lineMap p₁ p₃ s₂ -ᵥ AffineMap.lineMap p₁ p₃ t₂ := by rw [hs₂, hr₁, hr₂]
      _ = (s₂ - t₂) • (p₃ -ᵥ p₁) := by simp [AffineMap.lineMap_apply, sub_smul]
  have h := congrArg (fun v ↦ ω v (p₃ -ᵥ p₁)) hdiff
  rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hdiag,
    stdPlaneOrientation.areaForm_apply_self, smul_zero, smul_eq_mul] at h
  rw [sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (ne_of_gt hS)), hr₁]

/-- **Clockwise strictly convex quadrilateral extraction**: if `(a, b)` and `(c, d)` are avoiding
segments in `EuclideanSpace ℝ (Fin 2)`, there exists a vertex ordering `(a₁, a₂, a₃, a₄)` with
`s(a₁, a₂) = s(a, b)` and `s(a₃, a₄) = s(c, d)` in clockwise strictly convex cyclic order
(`reverse.IsStrictlyPosConvex stdPlaneOrientation`) whose diagonals `[a₁, a₃]` and `[a₂, a₄]`
intersect at a unique interior point `m`. -/
theorem AreAvoidingSegments.exists_clockwise_quadrilateral
    {a b c d : EuclideanSpace ℝ (Fin 2)} (h : AreAvoidingSegments a b c d) :
    ∃ a₁ a₂ a₃ a₄ : EuclideanSpace ℝ (Fin 2),
      s(a₁, a₂) = s(a, b) ∧ s(a₃, a₄) = s(c, d) ∧
      (⟨![a₁, a₂, a₃, a₄]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 4).reverse.IsStrictlyPosConvex
        stdPlaneOrientation ∧
      ∃! m : EuclideanSpace ℝ (Fin 2), Sbtw ℝ a₁ m a₃ ∧ Sbtw ℝ a₂ m a₄ := by
  obtain ⟨b₁, b₂, b₃, b₄, hb12, hb34, hccw⟩ := h.exists_isStrictlyPosConvex
  refine ⟨b₂, b₁, b₄, b₃, (Sym2.eq_swap).trans hb12, (Sym2.eq_swap).trans hb34, ?_, ?_⟩
  · have hrev : (⟨![b₂, b₁, b₄, b₃]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 4).reverse =
        (⟨![b₁, b₂, b₃, b₄]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 4).rotate := by
      apply Polygon.ext; intro i
      fin_cases i <;> simp [Polygon.rotate_apply, Polygon.reverse_apply, finRotate_apply]
    rwa [hrev, Polygon.isStrictlyPosConvex_rotate_iff]
  · have hccw_rot :
        (⟨![b₂, b₃, b₄, b₁]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 4).IsStrictlyPosConvex
          stdPlaneOrientation := by
      have heq : (⟨![b₂, b₃, b₄, b₁]⟩ : Polygon _ 4) =
          (⟨![b₁, b₂, b₃, b₄]⟩ : Polygon _ 4).rotate := by
        apply Polygon.ext; intro i; fin_cases i <;> simp [Polygon.rotate_apply, finRotate_apply]
      rwa [heq, Polygon.isStrictlyPosConvex_rotate_iff]
    obtain ⟨m, ⟨hm1, hm2⟩, huniq⟩ := existsUnique_sbtw_diagonals_of_isStrictlyPosConvex hccw_rot
    exact ⟨m, ⟨hm1, hm2.symm⟩, fun m' ⟨hm'1, hm'2⟩ ↦ huniq m' ⟨hm'1, hm'2.symm⟩⟩

/-- If `AreAvoidingSegments a b c d`, the four endpoints `![a, b, c, d]` are pairwise distinct. -/
theorem AreAvoidingSegments.injective_vertices {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : AreAvoidingSegments a b c d) : Function.Injective ![a, b, c, d] := by
  obtain ⟨a₁, a₂, a₃, a₄, hab, hcd, hconv⟩ := h.exists_isStrictlyPosConvex
  have hinj : Function.Injective ![a₁, a₂, a₃, a₄] := hconv.injective
  rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases Sym2.eq_iff.mp hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hinj
  · exact (show ![a₁, a₂, a₄, a₃] = ![a₁, a₂, a₃, a₄] ∘ Equiv.swap 2 3 by
      ext i; fin_cases i <;> rfl) ▸ hinj.comp (Equiv.swap 2 3).injective
  · exact (show ![a₂, a₁, a₃, a₄] = ![a₁, a₂, a₃, a₄] ∘ Equiv.swap 0 1 by
      ext i; fin_cases i <;> rfl) ▸ hinj.comp (Equiv.swap 0 1).injective
  · exact (show ![a₂, a₁, a₄, a₃] = ![a₁, a₂, a₃, a₄] ∘ (Equiv.swap 0 1).trans (Equiv.swap 2 3) by
      ext i; fin_cases i <;> rfl) ▸ hinj.comp ((Equiv.swap 0 1).trans (Equiv.swap 2 3)).injective

/-- A degenerate left segment `(a, a)` never avoids another segment. -/
@[simp]
theorem not_areAvoidingSegments_self_left (a c d : EuclideanSpace ℝ (Fin 2)) :
    ¬ AreAvoidingSegments a a c d := fun h ↦
  (by decide : (0 : Fin 4) ≠ 1) (h.injective_vertices rfl)

/-- A degenerate right segment `(c, c)` never avoids another segment. -/
@[simp]
theorem not_areAvoidingSegments_self_right (a b c : EuclideanSpace ℝ (Fin 2)) :
    ¬ AreAvoidingSegments a b c c := fun h ↦
  (by decide : (2 : Fin 4) ≠ 3) (h.injective_vertices rfl)

/-- No segment avoids itself. -/
@[simp]
theorem not_areAvoidingSegments_self (a b : EuclideanSpace ℝ (Fin 2)) :
    ¬ AreAvoidingSegments a b a b := fun h ↦
  (by decide : (0 : Fin 4) ≠ 2) (h.injective_vertices rfl)

private lemma not_collinear_of_areaForm_ne_zero {x y z : EuclideanSpace ℝ (Fin 2)}
    (h : stdPlaneOrientation.areaForm (y -ᵥ x) (z -ᵥ x) ≠ 0) :
    ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) :=
  (affineIndependent_iff_not_collinear_set (k := ℝ)).mp
    ((stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent x y z).mp h)

/-- For avoiding segments `(a, b)` and `(c, d)`, `{a, b, c}` is not collinear. -/
theorem AreAvoidingSegments.not_collinear_one_two_three {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : AreAvoidingSegments a b c d) :
    ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
  not_collinear_of_areaForm_ne_zero
    (left_ne_zero_of_mul (ne_of_gt (areAvoidingSegments_iff_areaForm_mul_pos.mp h).1))

/-- For avoiding segments `(a, b)` and `(c, d)`, `{a, b, d}` is not collinear. -/
theorem AreAvoidingSegments.not_collinear_one_two_four {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : AreAvoidingSegments a b c d) :
    ¬ Collinear ℝ ({a, b, d} : Set (EuclideanSpace ℝ (Fin 2))) :=
  not_collinear_of_areaForm_ne_zero
    (right_ne_zero_of_mul (ne_of_gt (areAvoidingSegments_iff_areaForm_mul_pos.mp h).1))

/-- For avoiding segments `(a, b)` and `(c, d)`, `{a, c, d}` is not collinear. -/
theorem AreAvoidingSegments.not_collinear_one_three_four {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : AreAvoidingSegments a b c d) :
    ¬ Collinear ℝ ({a, c, d} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hc : ({a, c, d} : Set _) = {c, d, a} := by ext x; simp [or_comm, or_left_comm]
  exact hc ▸ h.symm.not_collinear_one_two_three

/-- For avoiding segments `(a, b)` and `(c, d)`, `{b, c, d}` is not collinear. -/
theorem AreAvoidingSegments.not_collinear_two_three_four {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : AreAvoidingSegments a b c d) :
    ¬ Collinear ℝ ({b, c, d} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hc : ({b, c, d} : Set _) = {c, d, b} := by ext x; simp [or_comm, or_left_comm]
  exact hc ▸ h.symm.not_collinear_one_two_four

/-- The four endpoints `![a, b, c, d]` of avoiding segments are in general position in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem AreAvoidingSegments.inGeneralPosition {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : AreAvoidingSegments a b c d) :
    EuclideanSpace.InGeneralPosition ![a, b, c, d] := by
  let q : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![a, b, c, d]
  rw [EuclideanSpace.inGeneralPosition_iff]
  intro s hs
  have hinj_sub : Function.Injective (fun i : s ↦ q i.val) :=
    h.injective_vertices.comp Subtype.val_injective
  by_cases hcard : s.card ≤ 2
  · interval_cases hc : s.card
    · have : Subsingleton s := Fintype.card_le_one_iff_subsingleton.mp (by simp [hc])
      exact affineIndependent_of_subsingleton ℝ _
    · have : Subsingleton s := Fintype.card_le_one_iff_subsingleton.mp (by simp [hc])
      exact affineIndependent_of_subsingleton ℝ _
    · obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq (show Fintype.card s = 2 by simpa using hc)
      rw [← affineIndependent_equiv e.symm]
      let g : Fin 2 → EuclideanSpace ℝ (Fin 2) := (fun i : s ↦ q i.val) ∘ e.symm
      rw [show ((fun i : s ↦ q i.val) ∘ e.symm) = ![g 0, g 1] by ext k; fin_cases k <;> rfl]
      exact affineIndependent_of_ne ℝ
        ((hinj_sub.comp e.symm.injective).ne (by decide : (0 : Fin 2) ≠ 1))
  · have hs3 : s.card = 3 := by omega
    obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq (show Fintype.card s = 3 by simpa using hs3)
    rw [← affineIndependent_equiv e.symm]
    let u₀ : Fin 4 := (e.symm 0).val; let u₁ : Fin 4 := (e.symm 1).val; let u₂ : Fin 4 :=
        (e.symm 2).val
    rw [show ((fun i : s ↦ q i.val) ∘ e.symm) = ![q u₀, q u₁, q u₂] by ext k; fin_cases k <;> rfl,
      affineIndependent_iff_not_collinear_set]
    intro hcol
    have hu_inj : Function.Injective (fun k : Fin 3 ↦ (e.symm k).val) :=
      Subtype.val_injective.comp e.symm.injective
    have h01 : u₀ ≠ u₁ := hu_inj.ne (by decide)
    have h02 : u₀ ≠ u₂ := hu_inj.ne (by decide)
    have h12 : u₁ ≠ u₂ := hu_inj.ne (by decide)
    let T : Finset (Fin 4) := {u₀, u₁, u₂}
    have hT_card : T.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
    have hsub : ∀ (i₁ i₂ i₃ : Fin 4), i₁ ∈ T → i₂ ∈ T → i₃ ∈ T →
        ¬ Collinear ℝ ({q i₁, q i₂, q i₃} : Set _) → False := by
      intro i₁ i₂ i₃ h1 h2 h3 hnc
      refine hnc (hcol.subset fun y hy ↦ ?_)
      have hm : ∀ x ∈ T, q x ∈ ({q u₀, q u₁, q u₂} : Set _) := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact mem_insert _ _
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact mem_insert_of_mem _ (mem_insert _ _)
          · rw [Finset.mem_singleton.mp hx2]
            exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))
      rcases hy with rfl | rfl | rfl
      exacts [hm i₁ h1, hm i₂ h2, hm i₃ h3]
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, j ∉ T := by
      by_contra hall; push Not at hall
      have h4 : T = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [h4, Finset.card_fin] at hT_card; omega
    fin_cases j
    · have hTeq : T = {1, 2, 3} := Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by fin_cases x <;> first | exact (hj hx).elim | decide)
        (by rw [hT_card]; decide)
      exact hsub 1 2 3 (by rw [hTeq]; decide) (by rw [hTeq]; decide) (by rw [hTeq]; decide)
        h.not_collinear_two_three_four
    · have hTeq : T = {0, 2, 3} := Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by fin_cases x <;> first | exact (hj hx).elim | decide)
        (by rw [hT_card]; decide)
      exact hsub 0 2 3 (by rw [hTeq]; decide) (by rw [hTeq]; decide) (by rw [hTeq]; decide)
        h.not_collinear_one_three_four
    · have hTeq : T = {0, 1, 3} := Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by fin_cases x <;> first | exact (hj hx).elim | decide)
        (by rw [hT_card]; decide)
      exact hsub 0 1 3 (by rw [hTeq]; decide) (by rw [hTeq]; decide) (by rw [hTeq]; decide)
        h.not_collinear_one_two_four
    · have hTeq : T = {0, 1, 2} := Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by fin_cases x <;> first | exact (hj hx).elim | decide)
        (by rw [hT_card]; decide)
      exact hsub 0 1 2 (by rw [hTeq]; decide) (by rw [hTeq]; decide) (by rw [hTeq]; decide)
        h.not_collinear_one_two_three

/-- Avoiding segments have disjoint closed Euclidean line segments. -/
theorem AreAvoidingSegments.disjoint_segment {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : AreAvoidingSegments a b c d) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  have hmul := (areAvoidingSegments_iff_areaForm_mul_pos.mp h).1
  refine Set.disjoint_left.mpr fun x hxab hxcd ↦ ?_
  rw [segment_eq_image_lineMap] at hxab hxcd
  obtain ⟨s, _, rfl⟩ := hxab; obtain ⟨t, ⟨ht0, ht1⟩, hxt⟩ := hxcd
  have hzero : stdPlaneOrientation.areaForm (b -ᵥ a) (AffineMap.lineMap a b s -ᵥ a) = 0 := by
    rw [AffineMap.lineMap_apply, vadd_vsub, map_smul, stdPlaneOrientation.areaForm_apply_self,
      smul_zero]
  have hv : AffineMap.lineMap c d t -ᵥ a = (1 - t) • (c -ᵥ a) + t • (d -ᵥ a) := by
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc]; ext i
    simp only [vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [← hxt, hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hzero
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  rcases mul_pos_iff.mp hmul with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
    (rcases eq_or_lt_of_le ht0 with rfl | htp <;> nlinarith)

/-- **Positive unit-square benchmark**: opposite horizontal edges `[(0, 0), (1, 0)]` and
`[(1, 1), (0, 1)]` of `Polygon.unitSquarePolygon` are avoiding segments. -/
theorem areAvoidingSegments_unitSquare_opposite :
    AreAvoidingSegments (Polygon.unitSquarePolygon 0) (Polygon.unitSquarePolygon 1)
      (Polygon.unitSquarePolygon 2) (Polygon.unitSquarePolygon 3) := by
  rw [areAvoidingSegments_iff_areaForm_mul_pos]; simp

/-- **Negative unit-square benchmark**: the crossing diagonals `[(0, 0), (1, 1)]` and
`[(1, 0), (0, 1)]` of `Polygon.unitSquarePolygon` are not avoiding segments. -/
theorem not_areAvoidingSegments_unitSquare_diagonals :
    ¬ AreAvoidingSegments (Polygon.unitSquarePolygon 0) (Polygon.unitSquarePolygon 2)
        (Polygon.unitSquarePolygon 1) (Polygon.unitSquarePolygon 3) := by
  rw [areAvoidingSegments_iff_areaForm_mul_pos]; simp

end PaperLib.EuclideanGeometry

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph _root_.EuclideanGeometry PaperLib.EuclideanGeometry
open scoped _root_.EuclideanGeometry

/-! ### 2. Avoiding Edges in Planar Straight-Line Geometric Graphs -/

section Defs

variable {V W : Type*}

/-- Two unordered edges `e, f : Sym2 V` of `G` are **avoiding** with respect to a planar vertex
placement `p : V → EuclideanSpace ℝ (Fin 2)` if they are edges of `G` whose straight-line segments
avoid each other (form opposite sides of a strictly convex quadrilateral). -/
def AreAvoidingEdges (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2))
    (e f : Sym2 V) : Prop :=
  ∃ a b c d : V, e = s(a, b) ∧ f = s(c, d) ∧ G.Adj a b ∧ G.Adj c d ∧
    AreAvoidingSegments (p a) (p b) (p c) (p d)

/-- Definitional expansion of `PaperLib.SimpleGraph.AreAvoidingEdges`. -/
theorem areAvoidingEdges_def (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2))
    (e f : Sym2 V) :
    AreAvoidingEdges G p e f ↔
      ∃ a b c d : V, e = s(a, b) ∧ f = s(c, d) ∧ G.Adj a b ∧ G.Adj c d ∧
        AreAvoidingSegments (p a) (p b) (p c) (p d) := Iff.rfl

/-- Existential characterization of `PaperLib.SimpleGraph.AreAvoidingEdges`. -/
@[grind =]
theorem areAvoidingEdges_iff {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    {e f : Sym2 V} :
    AreAvoidingEdges G p e f ↔
      ∃ a b c d : V, e = s(a, b) ∧ f = s(c, d) ∧ G.Adj a b ∧ G.Adj c d ∧
        AreAvoidingSegments (p a) (p b) (p c) (p d) := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.AreAvoidingEdges` on explicit unordered pairs
`s(a, b)` and `s(c, d)`. -/
@[grind =]
theorem areAvoidingEdges_mk_iff {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    {a b c d : V} :
    AreAvoidingEdges G p s(a, b) s(c, d) ↔
      G.Adj a b ∧ G.Adj c d ∧ AreAvoidingSegments (p a) (p b) (p c) (p d) := by
  refine ⟨?_, fun ⟨hab, hcd, hav⟩ ↦ ⟨a, b, c, d, rfl, rfl, hab, hcd, hav⟩⟩
  rintro ⟨a', b', c', d', he, hf, hab', hcd', hav⟩
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases Sym2.eq_iff.mp hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hab', hcd', hav⟩
  · exact ⟨hab', hcd'.symm, hav.swap_right⟩
  · exact ⟨hab'.symm, hcd', hav.swap_left⟩
  · exact ⟨hab'.symm, hcd'.symm, hav.swap_left.swap_right⟩

/-- Symmetry of `PaperLib.SimpleGraph.AreAvoidingEdges`. -/
theorem AreAvoidingEdges.symm {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    {e f : Sym2 V} (h : AreAvoidingEdges G p e f) : AreAvoidingEdges G p f e := by
  rcases h with ⟨a, b, c, d, rfl, rfl, hab, hcd, hav⟩
  exact ⟨c, d, a, b, rfl, rfl, hcd, hab, hav.symm⟩

/-- Avoiding edges are vertex-disjoint. -/
theorem AreAvoidingEdges.disjoint_pair {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    {a b c d : V} (h : AreAvoidingEdges G p s(a, b) s(c, d)) :
    Disjoint ({a, b} : Set V) {c, d} := by
  have hinj := (areAvoidingEdges_mk_iff.mp h).2.2.injective_vertices
  refine Set.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
  rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl
  · exact (by decide : (0 : Fin 4) ≠ 2) (hinj rfl)
  · exact (by decide : (0 : Fin 4) ≠ 3) (hinj rfl)
  · exact (by decide : (1 : Fin 4) ≠ 2) (hinj rfl)
  · exact (by decide : (1 : Fin 4) ≠ 3) (hinj rfl)

/-- No edge avoids itself. -/
@[simp]
theorem not_areAvoidingEdges_self (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2))
    (e : Sym2 V) : ¬ AreAvoidingEdges G p e e := by
  induction e using Sym2.ind with | _ a b => simp [areAvoidingEdges_mk_iff]

/-- The empty graph `⊥` has no avoiding edges. -/
@[simp]
theorem not_areAvoidingEdges_bot (p : V → EuclideanSpace ℝ (Fin 2)) (e f : Sym2 V) :
    ¬ AreAvoidingEdges (⊥ : SimpleGraph V) p e f := by
  rintro ⟨a, b, _, _, _, _, hab, _, _⟩; exact hab

/-- A geometric graph `(G, p)` **has avoiding edges** if some pair of edges of `G` forms avoiding
segments under `p`. -/
def HasAvoidingEdges (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ e f : Sym2 V, AreAvoidingEdges G p e f

/-- Definitional expansion of `PaperLib.SimpleGraph.HasAvoidingEdges`. -/
theorem hasAvoidingEdges_def (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2)) :
    HasAvoidingEdges G p ↔ ∃ e f : Sym2 V, AreAvoidingEdges G p e f := Iff.rfl

/-- Vertex-level characterization of `PaperLib.SimpleGraph.HasAvoidingEdges`. -/
@[grind =]
theorem hasAvoidingEdges_iff {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)} :
    HasAvoidingEdges G p ↔
      ∃ a b c d : V, G.Adj a b ∧ G.Adj c d ∧ AreAvoidingSegments (p a) (p b) (p c) (p d) :=
  ⟨fun ⟨_, _, a, b, c, d, _, _, hab, hcd, hav⟩ ↦ ⟨a, b, c, d, hab, hcd, hav⟩,
    fun ⟨a, b, c, d, hab, hcd, hav⟩ ↦ ⟨s(a, b), s(c, d), a, b, c, d, rfl, rfl, hab, hcd, hav⟩⟩

/-- The empty graph `⊥` has no avoiding edges under any placement. -/
theorem not_hasAvoidingEdges_bot (p : V → EuclideanSpace ℝ (Fin 2)) :
    ¬ HasAvoidingEdges (⊥ : SimpleGraph V) p := by simp [hasAvoidingEdges_iff]

/-- Subgraph monotonicity of `PaperLib.SimpleGraph.HasAvoidingEdges`. -/
theorem HasAvoidingEdges.mono {H G : SimpleGraph V} (hle : H ≤ G)
    {p : V → EuclideanSpace ℝ (Fin 2)} (hH : HasAvoidingEdges H p) :
    HasAvoidingEdges G p :=
  let ⟨a, b, c, d, hab, hcd, hav⟩ := hasAvoidingEdges_iff.mp hH
  hasAvoidingEdges_iff.mpr ⟨a, b, c, d, hle hab, hle hcd, hav⟩

/-- Absence of avoiding edges is hereditary under taking spanning subgraphs `H ≤ G`. -/
theorem not_hasAvoidingEdges_mono {H G : SimpleGraph V} (hle : H ≤ G)
    {p : V → EuclideanSpace ℝ (Fin 2)} (hG : ¬ HasAvoidingEdges G p) :
    ¬ HasAvoidingEdges H p := fun hH ↦ hG (hH.mono hle)

/-- Pushing avoiding edges forward along a graph homomorphism `f : H →g G`. -/
theorem Hom.hasAvoidingEdges {H : SimpleGraph W} {G : SimpleGraph V} (f : H →g G)
    {p : V → EuclideanSpace ℝ (Fin 2)} (hH : HasAvoidingEdges H (p ∘ f)) :
    HasAvoidingEdges G p :=
  let ⟨a, b, c, d, hab, hcd, hav⟩ := hasAvoidingEdges_iff.mp hH
  hasAvoidingEdges_iff.mpr ⟨f a, f b, f c, f d, f.map_adj hab, f.map_adj hcd, hav⟩

/-- Subgraph copies transport `PaperLib.SimpleGraph.HasAvoidingEdges` forward. -/
theorem Copy.hasAvoidingEdges {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G)
    {p : V → EuclideanSpace ℝ (Fin 2)} (hH : HasAvoidingEdges H (p ∘ f)) :
    HasAvoidingEdges G p := Hom.hasAvoidingEdges f.toHom hH

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.HasAvoidingEdges`. -/
theorem Iso.hasAvoidingEdges_iff {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G)
    {p : V → EuclideanSpace ℝ (Fin 2)} :
    HasAvoidingEdges H (p ∘ e) ↔ HasAvoidingEdges G p :=
  ⟨Hom.hasAvoidingEdges e.toHom, fun hG ↦
    Hom.hasAvoidingEdges e.symm.toHom (p := p ∘ e) (by simpa [Function.comp_def] using hG)⟩

private lemma not_hasAvoidingEdges_fromEdgeSet_pair {u v x y : V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hnot : ¬ AreAvoidingSegments (p u) (p v) (p x) (p y)) :
    ¬ HasAvoidingEdges (fromEdgeSet ({s(u, v), s(x, y)} : Set (Sym2 V))) p := by
  rw [hasAvoidingEdges_def]
  rintro ⟨e₁, e₂, h⟩
  obtain ⟨a, b, c, d, rfl, rfl, hab, hcd, hav⟩ := h
  rcases ((fromEdgeSet_adj _).mp hab).1 with he₁ | he₁ <;>
    rcases ((fromEdgeSet_adj _).mp hcd).1 with he₂ | he₂
  · exact not_areAvoidingEdges_self _ p s(u, v)
      (he₁ ▸ he₂ ▸ areAvoidingEdges_mk_iff.mpr ⟨hab, hcd, hav⟩)
  · exact hnot (areAvoidingEdges_mk_iff.mp
      (he₁ ▸ he₂ ▸ areAvoidingEdges_mk_iff.mpr ⟨hab, hcd, hav⟩)).2.2
  · exact hnot (areAvoidingEdges_mk_iff.mp
      (he₁ ▸ he₂ ▸ areAvoidingEdges_mk_iff.mpr ⟨hab, hcd, hav⟩)).2.2.symm
  · exact not_areAvoidingEdges_self _ p s(x, y)
      (he₁ ▸ he₂ ▸ areAvoidingEdges_mk_iff.mpr ⟨hab, hcd, hav⟩)

/-- **Positive graph benchmark**: the 4-cycle `cycleGraph 4` placed at `Polygon.unitSquarePolygon`
has avoiding edges. -/
theorem hasAvoidingEdges_cycleGraph_four_unitSquare :
    HasAvoidingEdges (cycleGraph 4) Polygon.unitSquarePolygon :=
  hasAvoidingEdges_iff.mpr
    ⟨0, 1, 2, 3, by decide, by decide, areAvoidingSegments_unitSquare_opposite⟩

/-- **Negative graph benchmark**: the two crossing diagonals `{0, 2}` and `{1, 3}` of
`Polygon.unitSquarePolygon` form a 2-edge graph with no avoiding edges. -/
theorem not_hasAvoidingEdges_diagonals_unitSquare :
    ¬ HasAvoidingEdges (fromEdgeSet ({s(0, 2), s(1, 3)} : Set (Sym2 (Fin 4))))
        Polygon.unitSquarePolygon :=
  not_hasAvoidingEdges_fromEdgeSet_pair not_areAvoidingSegments_unitSquare_diagonals

end Defs

/-! ### 3. Collinearity-Safe Perturbation into General Position and Sharpness -/

section Perturbation

private lemma collinear_of_areaForm_eq_zero {x y z : EuclideanSpace ℝ (Fin 2)}
    (h : stdPlaneOrientation.areaForm (y -ᵥ x) (z -ᵥ x) = 0) :
    Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) := by
  by_contra hnc
  exact ((stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent x y z).mpr
    ((affineIndependent_iff_not_collinear_set (k := ℝ)).mpr hnc)) h

private lemma not_sbtw_cycle_of_sbtw {a b x y : EuclideanSpace ℝ (Fin 2)}
    (hx : Sbtw ℝ a x b) (hy : Sbtw ℝ a y b) : ¬ Sbtw ℝ x a y := by
  intro ha
  have hab : b -ᵥ a ≠ 0 := vsub_ne_zero.mpr hx.left_ne_right.symm
  obtain ⟨tx, ⟨htx0, _⟩, htx_eq⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp hx |>.1
  obtain ⟨ty, ⟨hty0, _⟩, hty_eq⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp hy |>.1
  obtain ⟨s, ⟨hs0, hs1⟩, hs_eq⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp ha |>.1
  have hv : AffineMap.lineMap x y s -ᵥ a = ((1 - s) * tx + s * ty) • (b -ᵥ a) := by
    rw [← htx_eq, ← hty_eq]; ext i
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hs_eq, vsub_self] at hv
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  exact ne_of_gt (by positivity : 0 < (1 - s) * tx + s * ty)
    ((smul_eq_zero.mp hv.symm).resolve_right hab)

private lemma areaForm_mul_lt_zero_of_disjoint_edges {V : Type*} {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (h_no_avoid : ¬ HasAvoidingEdges G p)
    (h_sbtw : ∀ ⦃u v w : V⦄, G.Adj u v → w ≠ u → w ≠ v →
      Collinear ℝ ({p u, p v, p w} : Set (EuclideanSpace ℝ (Fin 2))) →
        Sbtw ℝ (p u) (p w) (p v))
    {u v x y : V} (huv : G.Adj u v) (hxy : G.Adj x y) (hdisj : Disjoint ({u, v} : Set V) {x, y}) :
    stdPlaneOrientation.areaForm (p v -ᵥ p u) (p x -ᵥ p u) *
        stdPlaneOrientation.areaForm (p v -ᵥ p u) (p y -ᵥ p u) < 0 ∨
      stdPlaneOrientation.areaForm (p y -ᵥ p x) (p u -ᵥ p x) *
          stdPlaneOrientation.areaForm (p y -ᵥ p x) (p v -ᵥ p x) < 0 := by
  set ω := stdPlaneOrientation.areaForm
  by_contra hboth; push Not at hboth; rcases hboth with ⟨h1_ge, h2_ge⟩
  have h_zero_elim : ∀ {a b c d : V}, G.Adj a b → G.Adj c d → Disjoint ({a, b} : Set V) {c, d} →
      ω (p b -ᵥ p a) (p c -ᵥ p a) * ω (p b -ᵥ p a) (p d -ᵥ p a) = 0 →
      0 ≤ ω (p d -ᵥ p c) (p a -ᵥ p c) * ω (p d -ᵥ p c) (p b -ᵥ p c) → False := by
    intro a b c d hab hcd hdisj' hmul0 h2_nonneg
    have hsingle : ∀ {c₀ d₀ : V}, G.Adj c₀ d₀ → Disjoint ({a, b} : Set V) {c₀, d₀} →
        ω (p b -ᵥ p a) (p c₀ -ᵥ p a) = 0 →
        0 ≤ ω (p d₀ -ᵥ p c₀) (p a -ᵥ p c₀) * ω (p d₀ -ᵥ p c₀) (p b -ᵥ p c₀) → False := by
      intro c₀ d₀ hc₀d₀ hdisj₀ hc₀_zero hprod_nonneg
      have hc₀a : c₀ ≠ a := fun h ↦
        Set.disjoint_left.mp hdisj₀ (h ▸ mem_insert a {b}) (mem_insert c₀ {d₀})
      have hc₀b : c₀ ≠ b := fun h ↦
        Set.disjoint_left.mp hdisj₀ (h ▸ mem_insert_of_mem a rfl) (mem_insert c₀ {d₀})
      have hd₀a : d₀ ≠ a := fun h ↦
        Set.disjoint_left.mp hdisj₀ (h ▸ mem_insert a {b}) (mem_insert_of_mem c₀ rfl)
      have hd₀b : d₀ ≠ b := fun h ↦
        Set.disjoint_left.mp hdisj₀ (h ▸ mem_insert_of_mem a rfl) (mem_insert_of_mem c₀ rfl)
      have h_sbtw_c₀ := h_sbtw hab hc₀a hc₀b (collinear_of_areaForm_eq_zero hc₀_zero)
      obtain ⟨t, ⟨ht0, ht1⟩, ht_eq⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp h_sbtw_c₀ |>.1
      have hpa : p a -ᵥ p c₀ = (-t) • (p b -ᵥ p a) := by
        rw [← ht_eq, AffineMap.lineMap_apply]; ext i; simp
      have hpb : p b -ᵥ p c₀ = (1 - t) • (p b -ᵥ p a) := by
        rw [← ht_eq, AffineMap.lineMap_apply]; ext i; simp; ring
      have hprod_eq : ω (p d₀ -ᵥ p c₀) (p a -ᵥ p c₀) * ω (p d₀ -ᵥ p c₀) (p b -ᵥ p c₀) =
          -(t * (1 - t) * ω (p d₀ -ᵥ p c₀) (p b -ᵥ p a) ^ 2) := by
        rw [hpa, hpb, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      rw [hprod_eq] at hprod_nonneg
      have ht_pos : 0 < t * (1 - t) := mul_pos ht0 (sub_pos.mpr ht1)
      have hω_d₀ : ω (p d₀ -ᵥ p c₀) (p b -ᵥ p a) = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))
      have hd₀_zero : ω (p b -ᵥ p a) (p d₀ -ᵥ p a) = 0 := by
        have hv : p d₀ -ᵥ p a = (p d₀ -ᵥ p c₀) - (-t) • (p b -ᵥ p a) := by
          rw [← hpa]; exact (vsub_sub_vsub_cancel_right (p d₀) (p a) (p c₀)).symm
        rw [hv, map_sub, map_smul, stdPlaneOrientation.areaForm_apply_self, smul_zero, sub_zero,
          stdPlaneOrientation.areaForm_swap, hω_d₀, neg_zero]
      have ha_zero : ω (p d₀ -ᵥ p c₀) (p a -ᵥ p c₀) = 0 := by rw [hpa, map_smul, hω_d₀, smul_zero]
      exact not_sbtw_cycle_of_sbtw h_sbtw_c₀
        (h_sbtw hab hd₀a hd₀b (collinear_of_areaForm_eq_zero hd₀_zero))
        (h_sbtw hc₀d₀ hc₀a.symm hd₀a.symm (collinear_of_areaForm_eq_zero ha_zero))
    rcases mul_eq_zero.mp hmul0 with hc0 | hd0
    · exact hsingle hcd hdisj' hc0 h2_nonneg
    · exact hsingle hcd.symm (by rwa [Set.pair_comm c d] at hdisj') hd0
        (by rwa [areaForm_mul_swap_left (p c) (p d)])
  rcases eq_or_lt_of_le h1_ge with h1_eq | h1_pos
  · exact h_zero_elim huv hxy hdisj h1_eq.symm h2_ge
  · rcases eq_or_lt_of_le h2_ge with h2_eq | h2_pos
    · exact h_zero_elim hxy huv hdisj.symm h2_eq.symm h1_ge
    · exact h_no_avoid (hasAvoidingEdges_iff.mpr
        ⟨u, v, x, y, huv, hxy, areAvoidingSegments_iff_areaForm_mul_pos.mpr ⟨h1_pos, h2_pos⟩⟩)

/-- **Collinearity-safe general-position perturbation theorem**: if `(G, p)` is a finite geometric
graph with injective vertex placement `p`, no avoiding edges, and the property that every placed
vertex collinear with an edge lies strictly between its endpoints, then `p` can be perturbed to a
general-position placement `p'` on `V` such that `(G, p')` still has no avoiding edges. -/
theorem exists_inGeneralPosition_not_hasAvoidingEdges {V : Type*} [Finite V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)} (hp_inj : Function.Injective p)
    (h_no_avoid : ¬ HasAvoidingEdges G p)
    (h_sbtw : ∀ ⦃u v w : V⦄, G.Adj u v → w ≠ u → w ≠ v →
      Collinear ℝ ({p u, p v, p w} : Set (EuclideanSpace ℝ (Fin 2))) →
        Sbtw ℝ (p u) (p w) (p v)) :
    ∃ p' : V → EuclideanSpace ℝ (Fin 2),
      EuclideanSpace.InGeneralPosition p' ∧ ¬ HasAvoidingEdges G p' := by
  classical
  cases nonempty_fintype V
  have _ : Function.Injective p := hp_inj
  let Φ : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℝ := fun ⟨a, b, c, d⟩ ↦
    min (stdPlaneOrientation.areaForm (b -ᵥ a) (c -ᵥ a) *
          stdPlaneOrientation.areaForm (b -ᵥ a) (d -ᵥ a))
        (stdPlaneOrientation.areaForm (d -ᵥ c) (a -ᵥ c) *
          stdPlaneOrientation.areaForm (d -ᵥ c) (b -ᵥ c))
  have hΦ_cont : Continuous Φ := by
    have h0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
    have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
    simp only [Φ, stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply]; fun_prop
  have hquad : ∀ q : V × V × V × V, ∃ η : ℝ, 0 < η ∧
      (G.Adj q.1 q.2.1 → G.Adj q.2.2.1 q.2.2.2 →
        Disjoint ({q.1, q.2.1} : Set V) {q.2.2.1, q.2.2.2} →
        ∀ p' : V → EuclideanSpace ℝ (Fin 2), (∀ i : V, dist (p' i) (p i) < η) →
          Φ (p' q.1, p' q.2.1, p' q.2.2.1, p' q.2.2.2) < 0) := by
    rintro ⟨u, v, x, y⟩
    by_cases hcond : G.Adj u v ∧ G.Adj x y ∧ Disjoint ({u, v} : Set V) {x, y}
    · rcases hcond with ⟨huv, hxy, hdisj⟩
      have hmem_pre : (p u, p v, p x, p y) ∈ Φ ⁻¹' Iio 0 :=
        min_lt_iff.mpr (areaForm_mul_lt_zero_of_disjoint_edges h_no_avoid h_sbtw huv hxy hdisj)
      obtain ⟨η, hη_pos, hball⟩ :=
        Metric.mem_nhds_iff.mp ((isOpen_Iio.preimage hΦ_cont).mem_nhds hmem_pre)
      refine ⟨η, hη_pos, fun _ _ _ p' hp' ↦ ?_⟩
      have hmem : (p' u, p' v, p' x, p' y) ∈ Metric.ball (p u, p v, p x, p y) η := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff,
          Prod.dist_eq, max_lt_iff]
        exact ⟨hp' u, hp' v, hp' x, hp' y⟩
      exact hball hmem
    · exact ⟨1, zero_lt_one, fun huv hxy hdisj _ _ ↦ (hcond ⟨huv, hxy, hdisj⟩).elim⟩
  choose η hη_pos hη_neg using hquad
  let η₀ : ℝ :=
    if hne : (Finset.univ : Finset (V × V × V × V)).Nonempty then
      (Finset.univ : Finset (V × V × V × V)).inf' hne η
    else 1
  have hη₀_pos : 0 < η₀ := by
    dsimp [η₀]; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun q _ ↦ hη_pos q
    · exact zero_lt_one
  obtain ⟨p', hp'_gp, hp'_dist⟩ := EuclideanSpace.exists_inGeneralPosition_dist_lt p hη₀_pos
  refine ⟨p', hp'_gp, ?_⟩
  rw [hasAvoidingEdges_iff]
  rintro ⟨u, v, x, y, huv, hxy, hav⟩
  have hdisj := AreAvoidingEdges.disjoint_pair (areAvoidingEdges_mk_iff.mpr ⟨huv, hxy, hav⟩)
  have hne : (Finset.univ : Finset (V × V × V × V)).Nonempty := ⟨(u, v, x, y), Finset.mem_univ _⟩
  have hle : η₀ ≤ η (u, v, x, y) := by
    dsimp [η₀]; rw [dite_eq_left hne]; exact Finset.inf'_le η (Finset.mem_univ (u, v, x, y))
  have hlt := hη_neg (u, v, x, y) huv hxy hdisj p' fun i ↦ (hp'_dist i).trans_le hle
  obtain ⟨hpos1, hpos2⟩ := areAvoidingSegments_iff_areaForm_mul_pos.mp hav
  exact lt_irrefl 0 ((lt_min hpos1 hpos2).trans hlt)

/-- **Sharpness of the interior-betweenness hypothesis (`Sbtw`)**: there exists a 4-vertex
geometric graph `(G, p)` with injective vertex placement and no avoiding edges, containing a vertex
collinear with an edge outside that edge's open interior, such that for every `ε > 0` there exists
an `ε`-perturbation `p'` in general position for which `(G, p')` *does* have avoiding edges. -/
theorem exists_exterior_collinear_perturbation_hasAvoidingEdges :
    ∃ (G : SimpleGraph (Fin 4)) (p : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      Function.Injective p ∧ ¬ HasAvoidingEdges G p ∧
      (∃ u v w : Fin 4, G.Adj u v ∧ w ≠ u ∧ w ≠ v ∧
        Collinear ℝ ({p u, p v, p w} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ¬ Sbtw ℝ (p u) (p w) (p v)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ p' : Fin 4 → EuclideanSpace ℝ (Fin 2),
        EuclideanSpace.InGeneralPosition p' ∧ (∀ i : Fin 4, dist (p' i) (p i) < ε) ∧
          HasAvoidingEdges G p' := by
  let G : SimpleGraph (Fin 4) := fromEdgeSet {s(0, 1), s(2, 3)}
  let p : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 0], !₂[2, 0], !₂[2, 1]]
  refine ⟨G, p, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hij
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hij
    fin_cases i <;> fin_cases j <;> simp [p] at h0 h1 ⊢
  · exact not_hasAvoidingEdges_fromEdgeSet_pair
      (by rw [areAvoidingSegments_iff_areaForm_mul_pos]; simp [p])
  · refine ⟨0, 1, 2, (fromEdgeSet_adj _).mpr ⟨Or.inl rfl, by decide⟩, by decide, by decide,
      collinear_of_areaForm_eq_zero (by simp [p]), fun hsbtw ↦ ?_⟩
    obtain ⟨t, ⟨_, ht1⟩, ht_eq⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp hsbtw |>.1
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) ht_eq
    simp [p, AffineMap.lineMap_apply] at h0; linarith
  · intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hδ_lt_one : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    let p' : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 0], !₂[2, δ], !₂[2, 1]]
    have hav : AreAvoidingSegments (p' 0) (p' 1) (p' 2) (p' 3) := by
      rw [areAvoidingSegments_iff_areaForm_mul_pos]
      simp only [p', Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply]
      have h1d : 0 < 1 - δ := sub_pos.mpr hδ_lt_one
      constructor <;> nlinarith
    have hp'_eq : p' = ![p' 0, p' 1, p' 2, p' 3] := by ext i; fin_cases i <;> rfl
    refine ⟨p', hp'_eq ▸ hav.inGeneralPosition, fun i ↦ ?_,
      hasAvoidingEdges_iff.mpr ⟨0, 1, 2, 3, (fromEdgeSet_adj _).mpr ⟨Or.inl rfl, by decide⟩,
        (fromEdgeSet_adj _).mpr ⟨Or.inr rfl, by decide⟩, hav⟩⟩
    fin_cases i
    · simpa [p', p] using hε
    · simpa [p', p] using hε
    · have hd : dist (!₂[2, δ] : EuclideanSpace ℝ (Fin 2)) !₂[2, 0] = δ := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq (le_of_lt hδ_pos)]
      simpa [p', p, hd] using hδ_lt_ε
    · simpa [p', p] using hε

end Perturbation

end PaperLib.SimpleGraph

end
