module

public import PaperLib.Analysis.MetricGraph.PiecewiseAffine

import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.Compact

/-!
# Graph Laplacian, Potential Theory, and Two-Point Green Kernels on Metric Graphs

Piecewise-affine potential theory on metric multigraphs `MetricGraph V BEdge Ray` under the
**plus-outgoing-slope** convention
($\Delta_\Gamma F = \sum_x (\sum_{v \in T_x \Gamma} \partial_v F(x)) \delta_x$):

1. **Outgoing slopes, graph Laplacian, harmonicity, and Dirichlet form**: `paOutgoingSlope`,
   `paLaplacianCoeff`, finitely supported `paLaplacian : G.Point →₀ ℝ`, `IsPAHarmonicOn`,
   linearity, subdivision invariance (`paLaplacianCoeff_comp_subdivideEdgeFun`,
   `paLaplacian_comp_subdivideEdgeFun`, `mapDomain_paLaplacian_comp_subdivideEdgeFun`), and the
   Dirichlet bilinear form `paDirichletBilinear`.
2. **Integration by parts and total mass zero** on compact metric graphs (`IsEmpty Ray`,
   `[Finite V]`, `[Finite BEdge]`): `pa_integration_by_parts`, `pa_integration_by_parts_symm`, and
   `sum_paLaplacian_eq_zero`.
3. **Dirichlet energy, harmonic constancy, and boundary maximum/minimum principles**:
   `paDirichletBilinear_self_eq_zero_iff`, `pa_eq_const_of_paLaplacian_eq_zero`,
   `pa_eq_const_of_paLaplacian_le_zero`, `pa_eq_const_of_paLaplacian_ge_zero`,
   `exists_mem_boundary_isMinOn_of_paLaplacianCoeff_nonpos`, `pa_nonneg_of_paLaplacianCoeff_nonpos`,
   `exists_mem_boundary_isMaxOn_of_paLaplacianCoeff_nonneg`, and `pa_le_of_paLaplacianCoeff_nonneg`.
4. **Compact Poisson equation**: `exists_paLaplacian_eq_iff` (solvability iff total mass is `0`),
   and uniqueness up to an additive constant (`pa_sub_eq_const_of_paLaplacian_eq`,
   `pa_eq_of_paLaplacian_eq_of_apply_eq`).
5. **Two-point Green kernel** `twoPointGreen`: existence, uniqueness, nonnegativity, maximum at the
   source, Dirichlet energy identity, strict positivity at the source for `a ≠ b`, symmetry, plus
   concrete evaluation on `segmentGraph` and `trivialTree` examples.

## Main declarations

- `MetricGraph.paOutgoingSlope`, `MetricGraph.paLaplacianCoeff`, `MetricGraph.paLaplacian`,
  `MetricGraph.IsPAHarmonicOn`, `MetricGraph.paDirichletBilinear`
- `MetricGraph.paLaplacianCoeff_comp_subdivideEdgeFun`,
  `MetricGraph.paLaplacian_comp_subdivideEdgeFun`,
  `MetricGraph.mapDomain_paLaplacian_comp_subdivideEdgeFun`
- `MetricGraph.pa_integration_by_parts`, `MetricGraph.pa_integration_by_parts_symm`,
  `MetricGraph.sum_paLaplacian_eq_zero`
- `MetricGraph.paDirichletBilinear_self_eq_zero_iff`,
  `MetricGraph.pa_eq_const_of_paLaplacian_eq_zero`,
  `MetricGraph.pa_eq_const_of_paLaplacian_le_zero`,
  `MetricGraph.pa_eq_const_of_paLaplacian_ge_zero`,
  `MetricGraph.exists_mem_boundary_isMinOn_of_paLaplacianCoeff_nonpos`,
  `MetricGraph.pa_nonneg_of_paLaplacianCoeff_nonpos`,
  `MetricGraph.exists_mem_boundary_isMaxOn_of_paLaplacianCoeff_nonneg`,
  `MetricGraph.pa_le_of_paLaplacianCoeff_nonneg`
- `MetricGraph.exists_paLaplacian_eq_iff`, `MetricGraph.pa_sub_eq_const_of_paLaplacian_eq`,
  `MetricGraph.pa_eq_of_paLaplacian_eq_of_apply_eq`
- `MetricGraph.twoPointGreen`, `MetricGraph.isPiecewiseAffine_twoPointGreen`,
  `MetricGraph.paLaplacian_twoPointGreen`, `MetricGraph.twoPointGreen_self_right`,
  `MetricGraph.twoPointGreen_eq_of_spec`, `MetricGraph.twoPointGreen_nonneg`,
  `MetricGraph.twoPointGreen_le_diag`, `MetricGraph.paDirichletBilinear_twoPointGreen_self`,
  `MetricGraph.twoPointGreen_diag_pos`, `MetricGraph.twoPointGreen_symm`
- `MetricGraph.paLaplacian_segmentCoord`, `MetricGraph.twoPointGreen_segmentGraph_false_true`,
  `MetricGraph.paLaplacian_trivialTree`, `MetricGraph.exists_paLaplacian_trivialTree`
-/

@[expose] public section

namespace MetricGraph

/-! ### 1. Outgoing Directional Derivatives, Graph Laplacian, Harmonicity, and Dirichlet Form -/

section LaplacianAndDirichlet

variable {V BEdge Ray : Type*}

/-- Outgoing directional derivative of `F : G.Point → ℝ` along an incident half-edge
`h : G.IncidHalfEdge v` under the plus-outgoing-slope convention. -/
noncomputable def paOutgoingSlope (G : MetricGraph V BEdge Ray) (F : G.Point → ℝ) {v : V}
    (h : G.IncidHalfEdge v) : ℝ :=
  match h with
  | .outEdge e _ => rightSlopeOnIcc 0 (G.edgeLen e) (fun t ↦ F (G.edgeMap e t)) 0
  | .inEdge e _ => -leftSlopeOnIcc 0 (G.edgeLen e) (fun t ↦ F (G.edgeMap e t)) (G.edgeLen e)
  | .ray r _ => rightSlopeOnIci (fun t ↦ F (G.rayMap r t)) 0

lemma paOutgoingSlope_def (G : MetricGraph V BEdge Ray) (F : G.Point → ℝ) {v : V}
    (h : G.IncidHalfEdge v) : G.paOutgoingSlope F h = match h with
      | .outEdge e _ => rightSlopeOnIcc 0 (G.edgeLen e) (fun t ↦ F (G.edgeMap e t)) 0
      | .inEdge e _ => -leftSlopeOnIcc 0 (G.edgeLen e) (fun t ↦ F (G.edgeMap e t)) (G.edgeLen e)
      | .ray r _ => rightSlopeOnIci (fun t ↦ F (G.rayMap r t)) 0 := by cases h <;> rfl

@[simp, grind =] lemma paOutgoingSlope_outEdge (G : MetricGraph V BEdge Ray) (F : G.Point → ℝ)
    {v : V} (e : BEdge) (he : G.src e = v) :
    G.paOutgoingSlope F (.outEdge e he) =
      rightSlopeOnIcc 0 (G.edgeLen e) (fun t ↦ F (G.edgeMap e t)) 0 := rfl

@[simp, grind =] lemma paOutgoingSlope_inEdge (G : MetricGraph V BEdge Ray) (F : G.Point → ℝ)
    {v : V} (e : BEdge) (he : G.tgt e = v) :
    G.paOutgoingSlope F (.inEdge e he) =
      -leftSlopeOnIcc 0 (G.edgeLen e) (fun t ↦ F (G.edgeMap e t)) (G.edgeLen e) := rfl

@[simp, grind =] lemma paOutgoingSlope_ray (G : MetricGraph V BEdge Ray) (F : G.Point → ℝ)
    {v : V} (r : Ray) (hr : G.rayOrigin r = v) :
    G.paOutgoingSlope F (.ray r hr) = rightSlopeOnIci (fun t ↦ F (G.rayMap r t)) 0 := rfl

/-- Pointwise graph Laplacian coefficient `Δ_G F(x)` under the **plus-outgoing-slope** sign
convention: sum of outgoing half-edge slopes at a vertex, and `m₊ - m₋` at interior edge/ray
points. -/
noncomputable def paLaplacianCoeff (G : MetricGraph V BEdge Ray) (F : G.Point → ℝ)
    (x : G.Point) : ℝ :=
  match x with
  | .vertex v => ∑' h : G.IncidHalfEdge v, G.paOutgoingSlope F h
  | .edge e t => rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t.val -
      leftSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t.val
  | .ray r t => rightSlopeOnIci (fun s ↦ F (G.rayMap r s)) t.val -
      leftSlopeOnIci (fun s ↦ F (G.rayMap r s)) t.val

lemma paLaplacianCoeff_def (G : MetricGraph V BEdge Ray) (F : G.Point → ℝ) (x : G.Point) :
    G.paLaplacianCoeff F x = match x with
      | .vertex v => ∑' h : G.IncidHalfEdge v, G.paOutgoingSlope F h
      | .edge e t => rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t.val -
          leftSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t.val
      | .ray r t => rightSlopeOnIci (fun s ↦ F (G.rayMap r s)) t.val -
          leftSlopeOnIci (fun s ↦ F (G.rayMap r s)) t.val := by cases x <;> rfl

@[simp, grind =] lemma paLaplacianCoeff_vertex (G : MetricGraph V BEdge Ray) (F : G.Point → ℝ)
    (v : V) : G.paLaplacianCoeff F (.vertex v) =
      ∑' h : G.IncidHalfEdge v, G.paOutgoingSlope F h := rfl

lemma paLaplacianCoeff_vertex_fintype (G : MetricGraph V BEdge Ray) (F : G.Point → ℝ)
    (v : V) [Fintype (G.IncidHalfEdge v)] :
    G.paLaplacianCoeff F (.vertex v) = ∑ h : G.IncidHalfEdge v, G.paOutgoingSlope F h :=
  tsum_fintype _

@[simp, grind =] lemma paLaplacianCoeff_edge (G : MetricGraph V BEdge Ray) (F : G.Point → ℝ)
    (e : BEdge) (t : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    G.paLaplacianCoeff F (.edge e t) =
      rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t.val -
        leftSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t.val := rfl

@[simp, grind =] lemma paLaplacianCoeff_ray (G : MetricGraph V BEdge Ray) (F : G.Point → ℝ)
    (r : Ray) (t : Set.Ioi (0 : ℝ)) :
    G.paLaplacianCoeff F (.ray r t) =
      rightSlopeOnIci (fun s ↦ F (G.rayMap r s)) t.val -
        leftSlopeOnIci (fun s ↦ F (G.rayMap r s)) t.val := rfl

/-- A function `F : G.Point → ℝ` is *piecewise-affine harmonic on `Ω`* if it is piecewise affine
and `G.paLaplacianCoeff F x = 0` for all `x ∈ Ω`. -/
def IsPAHarmonicOn (G : MetricGraph V BEdge Ray) (Ω : Set G.Point) (F : G.Point → ℝ) : Prop :=
  G.IsPiecewiseAffine F ∧ ∀ x ∈ Ω, G.paLaplacianCoeff F x = 0

lemma isPAHarmonicOn_def (G : MetricGraph V BEdge Ray) (Ω : Set G.Point) (F : G.Point → ℝ) :
    G.IsPAHarmonicOn Ω F = (G.IsPiecewiseAffine F ∧ ∀ x ∈ Ω, G.paLaplacianCoeff F x = 0) := rfl

@[grind =] lemma isPAHarmonicOn_iff (G : MetricGraph V BEdge Ray) (Ω : Set G.Point)
    (F : G.Point → ℝ) :
    G.IsPAHarmonicOn Ω F ↔ G.IsPiecewiseAffine F ∧ ∀ x ∈ Ω, G.paLaplacianCoeff F x = 0 := Iff.rfl

section CoeffLinearity
variable {G : MetricGraph V BEdge Ray}

@[simp] lemma paOutgoingSlope_const (G : MetricGraph V BEdge Ray) (c : ℝ) {v : V}
    (h : G.IncidHalfEdge v) : G.paOutgoingSlope (fun _ ↦ c) h = 0 := by
  cases h with
  | outEdge e _ => exact rightSlopeOnIcc_const c le_rfl (G.edgeLen_pos e)
  | inEdge e _ => simp [leftSlopeOnIcc_const c (G.edgeLen_pos e) le_rfl]
  | ray _ _ => exact rightSlopeOnIci_const c le_rfl

theorem paOutgoingSlope_add {F H : G.Point → ℝ} (hF : G.IsPiecewiseAffine F)
    (hH : G.IsPiecewiseAffine H) {v : V} (h : G.IncidHalfEdge v) :
    G.paOutgoingSlope (fun x ↦ F x + H x) h = G.paOutgoingSlope F h + G.paOutgoingSlope H h := by
  cases h with
  | outEdge e _ => exact rightSlopeOnIcc_add (hF.1 e) (hH.1 e) le_rfl (G.edgeLen_pos e)
  | inEdge e _ =>
    simp only [paOutgoingSlope_inEdge,
      leftSlopeOnIcc_add (hF.1 e) (hH.1 e) (G.edgeLen_pos e) le_rfl]; ring
  | ray r _ => exact rightSlopeOnIci_add (hF.2 r) (hH.2 r) le_rfl

theorem paOutgoingSlope_smul (c : ℝ) {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F) {v : V}
    (h : G.IncidHalfEdge v) :
    G.paOutgoingSlope (fun x ↦ c * F x) h = c * G.paOutgoingSlope F h := by
  cases h with
  | outEdge e _ => exact rightSlopeOnIcc_smul c (hF.1 e) le_rfl (G.edgeLen_pos e)
  | inEdge e _ =>
    simp only [paOutgoingSlope_inEdge, leftSlopeOnIcc_smul c (hF.1 e) (G.edgeLen_pos e) le_rfl]
    ring
  | ray r _ => exact rightSlopeOnIci_smul c (hF.2 r) le_rfl

@[simp] theorem paLaplacianCoeff_const (G : MetricGraph V BEdge Ray) (c : ℝ) (x : G.Point) :
    G.paLaplacianCoeff (fun _ ↦ c) x = 0 := by
  cases x with
  | vertex _ => simp
  | edge _ t =>
    simp [rightSlopeOnIcc_const c t.property.1.le t.property.2,
      leftSlopeOnIcc_const c t.property.1 t.property.2.le]
  | ray _ t => simp [rightSlopeOnIci_const c t.property.le, leftSlopeOnIci_const c t.property]

theorem paLaplacianCoeff_add [Finite BEdge] [Finite Ray] {F H : G.Point → ℝ}
    (hF : G.IsPiecewiseAffine F) (hH : G.IsPiecewiseAffine H) (x : G.Point) :
    G.paLaplacianCoeff (fun y ↦ F y + H y) x =
      G.paLaplacianCoeff F x + G.paLaplacianCoeff H x := by
  cases x with
  | vertex v =>
    cases nonempty_fintype (G.IncidHalfEdge v)
    simp only [paLaplacianCoeff_vertex, tsum_fintype, ← Finset.sum_add_distrib,
      paOutgoingSlope_add hF hH]
  | edge e t =>
    simp only [paLaplacianCoeff_edge,
      rightSlopeOnIcc_add (hF.1 e) (hH.1 e) t.property.1.le t.property.2,
      leftSlopeOnIcc_add (hF.1 e) (hH.1 e) t.property.1 t.property.2.le]; ring
  | ray r t =>
    simp only [paLaplacianCoeff_ray, rightSlopeOnIci_add (hF.2 r) (hH.2 r) t.property.le,
      leftSlopeOnIci_add (hF.2 r) (hH.2 r) t.property]; ring

theorem paLaplacianCoeff_smul (c : ℝ) {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F)
    (x : G.Point) :
    G.paLaplacianCoeff (fun y ↦ c * F y) x = c * G.paLaplacianCoeff F x := by
  cases x with
  | vertex _ => simp only [paLaplacianCoeff_vertex, paOutgoingSlope_smul c hF, tsum_mul_left]
  | edge e t =>
    simp only [paLaplacianCoeff_edge, rightSlopeOnIcc_smul c (hF.1 e) t.property.1.le t.property.2,
      leftSlopeOnIcc_smul c (hF.1 e) t.property.1 t.property.2.le]; ring
  | ray r t =>
    simp only [paLaplacianCoeff_ray, rightSlopeOnIci_smul c (hF.2 r) t.property.le,
      leftSlopeOnIci_smul c (hF.2 r) t.property]; ring

theorem paLaplacianCoeff_neg {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F) (x : G.Point) :
    G.paLaplacianCoeff (fun y ↦ -F y) x = -G.paLaplacianCoeff F x := by
  simpa using paLaplacianCoeff_smul (-1) hF x

theorem paLaplacianCoeff_sub [Finite BEdge] [Finite Ray] {F H : G.Point → ℝ}
    (hF : G.IsPiecewiseAffine F) (hH : G.IsPiecewiseAffine H) (x : G.Point) :
    G.paLaplacianCoeff (fun y ↦ F y - H y) x =
      G.paLaplacianCoeff F x - G.paLaplacianCoeff H x := by
  simpa [sub_eq_add_neg, paLaplacianCoeff_neg hH] using paLaplacianCoeff_add hF hH.neg x

end CoeffLinearity

/-- For a piecewise-affine function `F` on a metric multigraph with finite vertices, bounded
edges, and rays, `G.paLaplacianCoeff F` has finite support. -/
theorem IsPiecewiseAffine.finite_support_paLaplacianCoeff [Finite V] [Finite BEdge] [Finite Ray]
    {G : MetricGraph V BEdge Ray} {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F) :
    (Function.support (G.paLaplacianCoeff F)).Finite := by
  have hV : (Set.range (Point.vertex : V → G.Point)).Finite := Set.finite_range _
  have hE : (⋃ e : BEdge, (Point.edge e : _ → G.Point) '' {t : Set.Ioo (0 : ℝ) (G.edgeLen e) |
      G.paLaplacianCoeff F (.edge e t) ≠ 0}).Finite := by
    refine Set.finite_iUnion fun e ↦ Set.Finite.image _ ?_
    obtain ⟨_, S, _, hS⟩ := hF.1 e
    refine (S.finite_toSet.preimage Subtype.val_injective.injOn).subset fun t ht ↦ ?_
    by_contra htS
    exact ht (sub_eq_zero.mpr
      (IsPiecewiseAffineOnIcc.rightSlope_eq_leftSlope_of_notMem hS t.property htS))
  have hR : (⋃ r : Ray, (Point.ray r : _ → G.Point) '' {t : Set.Ioi (0 : ℝ) |
      G.paLaplacianCoeff F (.ray r t) ≠ 0}).Finite :=
    Set.finite_iUnion fun r ↦ Set.Finite.image _
      (((hF.2 r).finite_slopeBreaks.preimage Subtype.val_injective.injOn).subset
        fun t ht ↦ ⟨t.property, sub_ne_zero.mp ht⟩)
  refine ((hV.union hE).union hR).subset fun x hx ↦ ?_
  cases x with
  | vertex v => exact Or.inl (Or.inl ⟨v, rfl⟩)
  | edge e t => exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨e, t, hx, rfl⟩))
  | ray r t => exact Or.inr (Set.mem_iUnion.mpr ⟨r, t, hx, rfl⟩)

/-- Finitely supported atomic graph Laplacian `Δ_G F : G.Point →₀ ℝ` of `F : G.Point → ℝ` (`0` if
`F` is not piecewise affine). -/
noncomputable def paLaplacian [Finite V] [Finite BEdge] [Finite Ray]
    (G : MetricGraph V BEdge Ray) (F : G.Point → ℝ) : G.Point →₀ ℝ := by
  classical
  exact if hF : G.IsPiecewiseAffine F then
    Finsupp.ofSupportFinite (G.paLaplacianCoeff F) hF.finite_support_paLaplacianCoeff else 0

lemma paLaplacian_def [Finite V] [Finite BEdge] [Finite Ray]
    (G : MetricGraph V BEdge Ray) (F : G.Point → ℝ) : G.paLaplacian F = (by
      classical
      exact if hF : G.IsPiecewiseAffine F then
        Finsupp.ofSupportFinite (G.paLaplacianCoeff F) hF.finite_support_paLaplacianCoeff
      else 0) := rfl

/-- Pointwise evaluation of `G.paLaplacian F` for piecewise-affine `F`. -/
@[simp, grind =] theorem paLaplacian_apply [Finite V] [Finite BEdge] [Finite Ray]
    {G : MetricGraph V BEdge Ray} {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F) (x : G.Point) :
    G.paLaplacian F x = G.paLaplacianCoeff F x := by
  simp [paLaplacian, hF, Finsupp.ofSupportFinite_coe]

/-- Outside `IsPiecewiseAffine`, `G.paLaplacian F` defaults to `0`. -/
theorem paLaplacian_of_not_isPiecewiseAffine [Finite V] [Finite BEdge] [Finite Ray]
    {G : MetricGraph V BEdge Ray} {F : G.Point → ℝ} (hF : ¬ G.IsPiecewiseAffine F) :
    G.paLaplacian F = 0 := by simp [paLaplacian, hF]

@[simp] theorem paLaplacian_const [Finite V] [Finite BEdge] [Finite Ray]
    (G : MetricGraph V BEdge Ray) (c : ℝ) : G.paLaplacian (fun _ ↦ c) = 0 := by
  ext x; simp [paLaplacian_apply (isPiecewiseAffine_const G c)]

theorem paLaplacian_add [Finite V] [Finite BEdge] [Finite Ray] {G : MetricGraph V BEdge Ray}
    {F H : G.Point → ℝ} (hF : G.IsPiecewiseAffine F) (hH : G.IsPiecewiseAffine H) :
    G.paLaplacian (fun x ↦ F x + H x) = G.paLaplacian F + G.paLaplacian H := by
  ext x; simp [paLaplacian_apply (hF.add hH), paLaplacian_apply hF, paLaplacian_apply hH,
    paLaplacianCoeff_add hF hH]

theorem paLaplacian_smul [Finite V] [Finite BEdge] [Finite Ray] {G : MetricGraph V BEdge Ray}
    (c : ℝ) {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F) :
    G.paLaplacian (fun x ↦ c * F x) = c • G.paLaplacian F := by
  ext x; simp [paLaplacian_apply (hF.smul c), paLaplacian_apply hF, paLaplacianCoeff_smul c hF]

theorem paLaplacian_neg [Finite V] [Finite BEdge] [Finite Ray] {G : MetricGraph V BEdge Ray}
    {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F) :
    G.paLaplacian (fun x ↦ -F x) = -G.paLaplacian F := by
  ext x; simp [paLaplacian_apply hF.neg, paLaplacian_apply hF, paLaplacianCoeff_neg hF]

theorem paLaplacian_sub [Finite V] [Finite BEdge] [Finite Ray] {G : MetricGraph V BEdge Ray}
    {F H : G.Point → ℝ} (hF : G.IsPiecewiseAffine F) (hH : G.IsPiecewiseAffine H) :
    G.paLaplacian (fun x ↦ F x - H x) = G.paLaplacian F - G.paLaplacian H := by
  ext x; simp [paLaplacian_apply (hF.sub hH), paLaplacian_apply hF, paLaplacian_apply hH,
    paLaplacianCoeff_sub hF hH]

/-- Global harmonicity `IsPAHarmonicOn Set.univ F` is equivalent to `G.paLaplacian F = 0` for
piecewise-affine `F`. -/
theorem isPAHarmonicOn_univ_iff_paLaplacian_eq_zero [Finite V] [Finite BEdge] [Finite Ray]
    {G : MetricGraph V BEdge Ray} {F : G.Point → ℝ} :
    G.IsPAHarmonicOn Set.univ F ↔ G.IsPiecewiseAffine F ∧ G.paLaplacian F = 0 := by
  refine ⟨fun ⟨hF, h0⟩ ↦ ⟨hF, Finsupp.ext fun x ↦ by
      rw [paLaplacian_apply hF, h0 x (Set.mem_univ x), zero_apply]⟩,
    fun ⟨hF, h0⟩ ↦ ⟨hF, fun x _ ↦ by
      have hx := DFunLike.congr_fun h0 x; rwa [paLaplacian_apply hF, zero_apply] at hx⟩⟩

section SubdivisionInvariance
variable (G : MetricGraph V BEdge Ray) (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀))

private noncomputable def incidHalfEdgeSubdivideSomeEquiv (v : V) :
    (G.subdivideEdge e₀ t₀ ht₀).IncidHalfEdge (some v) ≃ G.IncidHalfEdge v where
  toFun
    | .outEdge (.inl e) h => .outEdge e.val (Option.some.inj h)
    | .outEdge (.inr false) h => .outEdge e₀ (Option.some.inj h)
    | .outEdge (.inr true) h => absurd h (by simp)
    | .inEdge (.inl e) h => .inEdge e.val (Option.some.inj h)
    | .inEdge (.inr false) h => absurd h (by simp)
    | .inEdge (.inr true) h => .inEdge e₀ (Option.some.inj h)
    | .ray r h => .ray r (Option.some.inj h)
  invFun
    | .outEdge e h => by
      classical
      exact if he : e = e₀ then
        .outEdge (.inr false) ((subdivideEdge_src_inr_false G e₀ t₀ ht₀).trans
          (congrArg some (he ▸ h)))
      else .outEdge (.inl ⟨e, he⟩) ((subdivideEdge_src_inl G e₀ t₀ ht₀ ⟨e, he⟩).trans
        (congrArg some h))
    | .inEdge e h => by
      classical
      exact if he : e = e₀ then
        .inEdge (.inr true) ((subdivideEdge_tgt_inr_true G e₀ t₀ ht₀).trans
          (congrArg some (he ▸ h)))
      else .inEdge (.inl ⟨e, he⟩) ((subdivideEdge_tgt_inl G e₀ t₀ ht₀ ⟨e, he⟩).trans
        (congrArg some h))
    | .ray r h =>
      .ray r ((subdivideEdge_rayOrigin G e₀ t₀ ht₀ r).trans (congrArg some h))
  left_inv
    | .outEdge (.inl e) _ | .inEdge (.inl e) _ => by simp [e.property]
    | .outEdge (.inr false) _ | .inEdge (.inr true) _ | .ray _ _ => by simp
    | .outEdge (.inr true) h | .inEdge (.inr false) h => absurd h (by simp)
  right_inv y := by
    classical
    rcases y with (⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _⟩)
    · by_cases he : e = e₀ <;> [subst he; skip] <;> simp [*]
    · by_cases he : e = e₀ <;> [subst he; skip] <;> simp [*]
    · rfl

private def incidHalfEdgeSubdivideNoneEquiv :
    Bool ≃ (G.subdivideEdge e₀ t₀ ht₀).IncidHalfEdge none where
  toFun b := if b then .outEdge (.inr true) (subdivideEdge_src_inr_true G e₀ t₀ ht₀)
    else .inEdge (.inr false) (subdivideEdge_tgt_inr_false G e₀ t₀ ht₀)
  invFun
    | .outEdge (.inl _) h | .outEdge (.inr false) h | .inEdge (.inl _) h
    | .inEdge (.inr true) h | .ray _ h => absurd h (by simp)
    | .outEdge (.inr true) _ => true
    | .inEdge (.inr false) _ => false
  left_inv b := by cases b <;> rfl
  right_inv x := by
    rcases x with (⟨⟨_, _⟩ | (false | true), h⟩ | ⟨⟨_, _⟩ | (false | true), h⟩ | ⟨_, h⟩) <;>
      first | rfl | exact absurd h (by simp)

/-- Subdivision invariance of `paLaplacianCoeff` under `subdivideEdgeFun`. -/
theorem paLaplacianCoeff_comp_subdivideEdgeFun {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F)
    (x : (G.subdivideEdge e₀ t₀ ht₀).Point) :
    (G.subdivideEdge e₀ t₀ ht₀).paLaplacianCoeff (F ∘ G.subdivideEdgeFun e₀ t₀ ht₀) x =
      G.paLaplacianCoeff F (G.subdivideEdgeFun e₀ t₀ ht₀ x) := by
  have hL_eq : ∀ s ∈ Set.Icc 0 t₀,
      (F ∘ G.subdivideEdgeFun e₀ t₀ ht₀) ((G.subdivideEdge e₀ t₀ ht₀).edgeMap (.inr false) s) =
        F (G.edgeMap e₀ s) := fun s hs ↦ by
    dsimp only [Function.comp_apply]; rw [G.subdivideEdgeFun_edgeMap_left e₀ t₀ ht₀ hs]
  have hR_eq : ∀ s ∈ Set.Icc 0 (G.edgeLen e₀ - t₀),
      (F ∘ G.subdivideEdgeFun e₀ t₀ ht₀) ((G.subdivideEdge e₀ t₀ ht₀).edgeMap (.inr true) s) =
        F (G.edgeMap e₀ (s + t₀)) := fun s hs ↦ by
    dsimp only [Function.comp_apply]; rw [G.subdivideEdgeFun_edgeMap_right e₀ t₀ ht₀ hs, add_comm]
  have hInl_eq : ∀ (e : {e : BEdge // e ≠ e₀}) (s : ℝ),
      (F ∘ G.subdivideEdgeFun e₀ t₀ ht₀) ((G.subdivideEdge e₀ t₀ ht₀).edgeMap (.inl e) s) =
        F (G.edgeMap e.val s) := fun e s ↦ by
    dsimp only [Function.comp_apply]; rw [G.subdivideEdgeFun_edgeMap_inl e₀ t₀ ht₀ e s]
  have hRay_eq : ∀ (r : Ray) (s : ℝ),
      (F ∘ G.subdivideEdgeFun e₀ t₀ ht₀) ((G.subdivideEdge e₀ t₀ ht₀).rayMap r s) =
        F (G.rayMap r s) := fun r s ↦ by
    dsimp only [Function.comp_apply]; rw [G.subdivideEdgeFun_rayMap e₀ t₀ ht₀ r s]
  have hR_shift := (isPiecewiseAffineOnIcc_comp_add_right (d := t₀)).mpr
    ((hF.1 e₀).mono ht₀.1.le le_rfl)
  rw [sub_self] at hR_shift
  cases x with
  | vertex o =>
    cases o with
    | none =>
      rw [paLaplacianCoeff_vertex, subdivideEdgeFun_vertex_none, paLaplacianCoeff_edge,
        ← (incidHalfEdgeSubdivideNoneEquiv G e₀ t₀ ht₀).tsum_eq, tsum_fintype, Fintype.sum_bool]
      change (G.subdivideEdge e₀ t₀ ht₀).paOutgoingSlope (F ∘ G.subdivideEdgeFun e₀ t₀ ht₀)
            (.outEdge (.inr true) (subdivideEdge_src_inr_true G e₀ t₀ ht₀)) +
          (G.subdivideEdge e₀ t₀ ht₀).paOutgoingSlope (F ∘ G.subdivideEdgeFun e₀ t₀ ht₀)
            (.inEdge (.inr false) (subdivideEdge_tgt_inr_false G e₀ t₀ ht₀)) = _
      rw [paOutgoingSlope_outEdge, paOutgoingSlope_inEdge, subdivideEdge_edgeLen_inr_true,
        subdivideEdge_edgeLen_inr_false]
      have h1 : rightSlopeOnIcc 0 (G.edgeLen e₀ - t₀)
          (fun s ↦ (F ∘ G.subdivideEdgeFun e₀ t₀ ht₀)
            ((G.subdivideEdge e₀ t₀ ht₀).edgeMap (.inr true) s)) 0 =
          rightSlopeOnIcc 0 (G.edgeLen e₀) (fun s ↦ F (G.edgeMap e₀ s)) t₀ := by
        rw [rightSlopeOnIcc_congr hR_shift hR_eq le_rfl (sub_pos.mpr ht₀.2)]
        have h := rightSlopeOnIcc_comp_add (d := t₀) (t := 0)
          ((hF.1 e₀).mono ht₀.1.le le_rfl) (by linarith) (by linarith [ht₀.2])
        rw [sub_self, zero_add] at h
        exact h.trans (rightSlopeOnIcc_mono (hF.1 e₀) ht₀.1.le le_rfl le_rfl ht₀.2)
      have h2 : leftSlopeOnIcc 0 t₀
          (fun s ↦ (F ∘ G.subdivideEdgeFun e₀ t₀ ht₀)
            ((G.subdivideEdge e₀ t₀ ht₀).edgeMap (.inr false) s)) t₀ =
          leftSlopeOnIcc 0 (G.edgeLen e₀) (fun s ↦ F (G.edgeMap e₀ s)) t₀ := by
        rw [leftSlopeOnIcc_congr ((hF.1 e₀).mono le_rfl ht₀.2.le) hL_eq ht₀.1 le_rfl,
          leftSlopeOnIcc_mono (hF.1 e₀) le_rfl ht₀.2.le ht₀.1 le_rfl]
      rw [h1, h2]; ring
    | some v =>
      rw [paLaplacianCoeff_vertex, subdivideEdgeFun_vertex_some, paLaplacianCoeff_vertex,
        ← (incidHalfEdgeSubdivideSomeEquiv G e₀ t₀ ht₀ v).symm.tsum_eq]
      refine tsum_congr fun h ↦ ?_
      classical
      cases h with
      | outEdge e _ =>
        by_cases he₀ : e = e₀
        · subst he₀
          simp only [incidHalfEdgeSubdivideSomeEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte,
            paOutgoingSlope_outEdge, subdivideEdge_edgeLen_inr_false]
          rw [rightSlopeOnIcc_congr ((hF.1 e).mono le_rfl ht₀.2.le) hL_eq le_rfl ht₀.1,
            rightSlopeOnIcc_mono (hF.1 e) le_rfl ht₀.2.le le_rfl ht₀.1]
        · simp only [incidHalfEdgeSubdivideSomeEquiv, Equiv.coe_fn_symm_mk, he₀, ↓reduceDIte,
            paOutgoingSlope_outEdge, subdivideEdge_edgeLen_inl]
          exact rightSlopeOnIcc_congr (hF.1 e) (fun s _ ↦ hInl_eq ⟨e, he₀⟩ s) le_rfl
            (G.edgeLen_pos e)
      | inEdge e _ =>
        by_cases he₀ : e = e₀
        · subst he₀
          simp only [incidHalfEdgeSubdivideSomeEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte,
            paOutgoingSlope_inEdge, subdivideEdge_edgeLen_inr_true, neg_inj]
          rw [leftSlopeOnIcc_congr hR_shift hR_eq (sub_pos.mpr ht₀.2) le_rfl]
          have h := leftSlopeOnIcc_comp_add (d := t₀) (t := G.edgeLen e - t₀)
            ((hF.1 e).mono ht₀.1.le le_rfl) (by linarith [ht₀.2]) (by linarith)
          rw [sub_self, sub_add_cancel] at h
          exact h.trans (leftSlopeOnIcc_mono (hF.1 e) ht₀.1.le le_rfl (by linarith [ht₀.2]) le_rfl)
        · simp only [incidHalfEdgeSubdivideSomeEquiv, Equiv.coe_fn_symm_mk, he₀, ↓reduceDIte,
            paOutgoingSlope_inEdge, subdivideEdge_edgeLen_inl, neg_inj]
          exact leftSlopeOnIcc_congr (hF.1 e) (fun s _ ↦ hInl_eq ⟨e, he₀⟩ s)
            (G.edgeLen_pos e) le_rfl
      | ray r _ =>
        simp only [incidHalfEdgeSubdivideSomeEquiv, Equiv.coe_fn_symm_mk, paOutgoingSlope_ray]
        exact rightSlopeOnIcc_congr ((hF.2 r).toIcc _) (fun s _ ↦ hRay_eq r s) le_rfl
          (zero_lt_one.trans_le (le_max_left 1 _))
  | edge e s =>
    rcases e with ⟨e', he'⟩ | (false | true)
    · change _ = G.paLaplacianCoeff F (.edge e' ⟨s.val, s.property⟩)
      simp only [paLaplacianCoeff_edge, subdivideEdge_edgeLen_inl]
      rw [rightSlopeOnIcc_congr (hF.1 e') (fun u _ ↦ hInl_eq ⟨e', he'⟩ u)
          s.property.1.le s.property.2,
        leftSlopeOnIcc_congr (hF.1 e') (fun u _ ↦ hInl_eq ⟨e', he'⟩ u) s.property.1 s.property.2.le]
    · have hs₂ : s.val < t₀ := s.property.2
      change _ = G.paLaplacianCoeff F (.edge e₀ ⟨s.val, s.property.1, hs₂.trans ht₀.2⟩)
      simp only [paLaplacianCoeff_edge, subdivideEdge_edgeLen_inr_false]
      rw [rightSlopeOnIcc_congr ((hF.1 e₀).mono le_rfl ht₀.2.le) hL_eq s.property.1.le hs₂,
        rightSlopeOnIcc_mono (hF.1 e₀) le_rfl ht₀.2.le s.property.1.le hs₂,
        leftSlopeOnIcc_congr ((hF.1 e₀).mono le_rfl ht₀.2.le) hL_eq s.property.1 hs₂.le,
        leftSlopeOnIcc_mono (hF.1 e₀) le_rfl ht₀.2.le s.property.1 hs₂.le]
    · have hs₂ : s.val < G.edgeLen e₀ - t₀ := s.property.2
      change _ = G.paLaplacianCoeff F
        (.edge e₀ ⟨t₀ + s.val, add_pos ht₀.1 s.property.1, by linarith⟩)
      simp only [paLaplacianCoeff_edge, subdivideEdge_edgeLen_inr_true]
      rw [rightSlopeOnIcc_congr hR_shift hR_eq s.property.1.le hs₂,
        leftSlopeOnIcc_congr hR_shift hR_eq s.property.1 hs₂.le]
      have h1 := rightSlopeOnIcc_comp_add (d := t₀) (t := s.val)
        ((hF.1 e₀).mono ht₀.1.le le_rfl) (by linarith [s.property.1]) (by linarith)
      have h2 := leftSlopeOnIcc_comp_add (d := t₀) (t := s.val)
        ((hF.1 e₀).mono ht₀.1.le le_rfl) (by linarith [s.property.1]) (by linarith)
      rw [sub_self] at h1 h2
      rw [h1, h2, add_comm s.val t₀,
        rightSlopeOnIcc_mono (hF.1 e₀) ht₀.1.le le_rfl (by linarith [s.property.1]) (by linarith),
        leftSlopeOnIcc_mono (hF.1 e₀) ht₀.1.le le_rfl (by linarith [s.property.1]) (by linarith)]
  | ray r s =>
    change _ = G.paLaplacianCoeff F (.ray r s)
    simp only [paLaplacianCoeff_ray, rightSlopeOnIci_def, leftSlopeOnIci_def]
    rw [rightSlopeOnIcc_congr ((hF.2 r).toIcc _) (fun u _ ↦ hRay_eq r u) s.property.le
        ((by linarith : s.val < s.val + 1).trans_le (le_max_right 1 _)),
      leftSlopeOnIcc_congr ((hF.2 r).toIcc _) (fun u _ ↦ hRay_eq r u) s.property
        ((by linarith : s.val ≤ s.val + 1).trans (le_max_right 1 _))]

/-- Subdivision invariance of the finitely supported measure `paLaplacian`: pushing forward along
`subdivideEdgeFun` recovers `G.paLaplacian F`. -/
theorem paLaplacian_comp_subdivideEdgeFun [Finite V] [Finite BEdge] [Finite Ray]
    (F : G.Point → ℝ) (x : (G.subdivideEdge e₀ t₀ ht₀).Point) :
    (G.subdivideEdge e₀ t₀ ht₀).paLaplacian (F ∘ G.subdivideEdgeFun e₀ t₀ ht₀) x =
      G.paLaplacian F (G.subdivideEdgeFun e₀ t₀ ht₀ x) := by
  by_cases hF : G.IsPiecewiseAffine F
  · rw [paLaplacian_apply ((isPiecewiseAffine_comp_subdivideEdgeFun G e₀ t₀ ht₀ F).mpr hF),
      paLaplacian_apply hF, paLaplacianCoeff_comp_subdivideEdgeFun G e₀ t₀ ht₀ hF x]
  · have hFS : ¬ (G.subdivideEdge e₀ t₀ ht₀).IsPiecewiseAffine
        (F ∘ G.subdivideEdgeFun e₀ t₀ ht₀) := by rwa [isPiecewiseAffine_comp_subdivideEdgeFun]
    rw [paLaplacian_of_not_isPiecewiseAffine hFS, paLaplacian_of_not_isPiecewiseAffine hF,
      zero_apply, zero_apply]

/-- Pushforward identity `Finsupp.mapDomain subdivideEdgeFun (Δ_{Subdiv} (F ∘ φ)) = Δ_G F`. -/
theorem mapDomain_paLaplacian_comp_subdivideEdgeFun [Finite V] [Finite BEdge] [Finite Ray]
    (F : G.Point → ℝ) :
    Finsupp.mapDomain (G.subdivideEdgeFun e₀ t₀ ht₀)
      ((G.subdivideEdge e₀ t₀ ht₀).paLaplacian (F ∘ G.subdivideEdgeFun e₀ t₀ ht₀)) =
      G.paLaplacian F := by
  ext y
  have hinj := Function.LeftInverse.injective (G.subdivideEdgeInv_left_inv e₀ t₀ ht₀)
  rw [← G.subdivideEdgeInv_right_inv e₀ t₀ ht₀ y, Finsupp.mapDomain_apply_of_injective hinj,
    paLaplacian_comp_subdivideEdgeFun]

end SubdivisionInvariance

/-- Dirichlet bilinear form `ℰ_G(F, H) = ∑_{e : BEdge} ∫_0^{ℓ_e} F'_e(t) H'_e(t) dt` on bounded
edges of `G`. -/
noncomputable def paDirichletBilinear (G : MetricGraph V BEdge Ray) (F H : G.Point → ℝ) : ℝ :=
  ∑' e : BEdge, ∫ t in 0..G.edgeLen e,
    rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t *
      rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ H (G.edgeMap e s)) t

lemma paDirichletBilinear_def (G : MetricGraph V BEdge Ray) (F H : G.Point → ℝ) :
    G.paDirichletBilinear F H = ∑' e : BEdge, ∫ t in 0..G.edgeLen e,
      rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t *
        rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ H (G.edgeMap e s)) t := rfl

lemma paDirichletBilinear_fintype (G : MetricGraph V BEdge Ray) [Fintype BEdge]
    (F H : G.Point → ℝ) :
    G.paDirichletBilinear F H = ∑ e : BEdge, ∫ t in 0..G.edgeLen e,
      rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t *
        rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ H (G.edgeMap e s)) t :=
  tsum_fintype _

/-- Symmetry of the Dirichlet bilinear form `G.paDirichletBilinear`. -/
theorem paDirichletBilinear_comm (G : MetricGraph V BEdge Ray) (F H : G.Point → ℝ) :
    G.paDirichletBilinear F H = G.paDirichletBilinear H F := by
  simp only [paDirichletBilinear_def, mul_comm]

/-- Nonnegativity of the Dirichlet energy `0 ≤ G.paDirichletBilinear F F`. -/
theorem paDirichletBilinear_self_nonneg [Finite BEdge] {G : MetricGraph V BEdge Ray}
    {F : G.Point → ℝ} : 0 ≤ G.paDirichletBilinear F F := by
  cases nonempty_fintype BEdge
  rw [paDirichletBilinear_fintype]
  exact Finset.sum_nonneg fun e _ ↦
    intervalIntegral.integral_nonneg (G.edgeLen_pos e).le fun _ _ ↦ mul_self_nonneg _

end LaplacianAndDirichlet

/-! ### 2. Integration by Parts and Total Mass Zero on Compact Metric Graphs -/

section IntegrationByParts

variable {V BEdge Ray : Type*}

private def incidHalfEdgeSigmaEquiv [IsEmpty Ray] (G : MetricGraph V BEdge Ray) :
    (Σ v : V, G.IncidHalfEdge v) ≃ BEdge ⊕ BEdge where
  toFun
    | ⟨_, .outEdge e _⟩ => .inl e
    | ⟨_, .inEdge e _⟩ => .inr e
    | ⟨_, .ray r _⟩ => IsEmpty.elim ‹IsEmpty Ray› r
  invFun
    | .inl e => ⟨G.src e, .outEdge e rfl⟩
    | .inr e => ⟨G.tgt e, .inEdge e rfl⟩
  left_inv := by
    rintro ⟨_, h⟩; cases h with
    | outEdge _ he | inEdge _ he => cases he; rfl
    | ray r _ => exact (IsEmpty.false r).elim
  right_inv := by rintro (e | e) <;> rfl

/-- Integration by parts on a compact metric graph: `∑ x, Δ_G F(x) * H(x) = -ℰ_G(F, H)`. -/
theorem pa_integration_by_parts [Finite V] [Finite BEdge] [IsEmpty Ray]
    {G : MetricGraph V BEdge Ray} {F H : G.Point → ℝ}
    (hF : G.IsPiecewiseAffine F) (hH : G.IsPiecewiseAffine H) :
    ∑ x ∈ (G.paLaplacian F).support, G.paLaplacian F x * H x = -G.paDirichletBilinear F H := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype BEdge
  let : ∀ v : V, Fintype (G.IncidHalfEdge v) := fun _ ↦ Fintype.ofFinite _
  have hibp := fun e : BEdge ↦ oneDim_pa_ibp (G.edgeLen_pos e) (hF.1 e) (hH.1 e)
  let S : BEdge → Finset ℝ := fun e ↦ Classical.choose (hibp e)
  have hSsub : ∀ e, (↑(S e) : Set ℝ) ⊆ Set.Ioo 0 (G.edgeLen e) :=
    fun e ↦ (Classical.choose_spec (hibp e)).1
  have hSfree := fun e ↦ (Classical.choose_spec (hibp e)).2.1
  have hSibp := fun e ↦ (Classical.choose_spec (hibp e)).2.2
  let TV : Finset G.Point := Finset.univ.image Point.vertex
  let TE : BEdge → Finset G.Point := fun e ↦
    (S e).attach.image fun t ↦ Point.edge e ⟨t.val, hSsub e (Finset.mem_coe.mpr t.property)⟩
  let T : Finset G.Point := TV ∪ Finset.univ.biUnion TE
  have hsupp_sub : (G.paLaplacian F).support ⊆ T := fun x hx ↦ by
    have hne : G.paLaplacianCoeff F x ≠ 0 := by
      rwa [Finsupp.mem_support_iff, paLaplacian_apply hF] at hx
    cases x with
    | vertex v => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
    | edge e t =>
      have htS : t.val ∈ S e := by
        by_contra ht; exact hne (sub_eq_zero.mpr (hSfree e t.val t.property ht))
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e,
        Finset.mem_image.mpr ⟨⟨t.val, htS⟩, Finset.mem_attach _ _, rfl⟩⟩)
    | ray r _ => exact (IsEmpty.false r).elim
  have hsum_T : ∑ x ∈ (G.paLaplacian F).support, G.paLaplacian F x * H x =
      ∑ x ∈ T, G.paLaplacian F x * H x :=
    Finset.sum_subset hsupp_sub fun x _ hx ↦ by rw [Finsupp.notMem_support_iff.mp hx, zero_mul]
  have hdisj_VT : Disjoint TV (Finset.univ.biUnion TE) :=
    Finset.disjoint_left.mpr fun _ hxV hxE ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxV
      obtain ⟨_, _, he⟩ := Finset.mem_biUnion.mp hxE
      obtain ⟨_, _, ht⟩ := Finset.mem_image.mp he; cases ht
  have hsum_V : ∑ x ∈ TV, G.paLaplacian F x * H x = ∑ e : BEdge,
      (rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) 0 * H (G.edgeMap e 0) -
        leftSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) (G.edgeLen e) *
          H (G.edgeMap e (G.edgeLen e))) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Point.vertex.inj h)]
    have h1 : ∑ v : V, G.paLaplacian F (.vertex v) * H (.vertex v) =
        ∑ p : Σ v : V, G.IncidHalfEdge v, G.paOutgoingSlope F p.2 * H (.vertex p.1) := by
      rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [paLaplacian_apply hF, paLaplacianCoeff_vertex_fintype, Finset.sum_mul]
    rw [h1, ← (incidHalfEdgeSigmaEquiv G).symm.sum_comp, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [incidHalfEdgeSigmaEquiv, G.edgeMap_zero e, G.edgeMap_edgeLen e, sub_eq_add_neg]
  have hsum_E : ∑ x ∈ Finset.univ.biUnion TE, G.paLaplacian F x * H x =
      ∑ e : BEdge, ∑ t ∈ S e,
        (rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t -
          leftSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t) * H (G.edgeMap e t) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_image]
      · have hrew : ∀ t : {x // x ∈ S e},
            G.paLaplacian F (.edge e ⟨t.val, hSsub e (Finset.mem_coe.mpr t.property)⟩) *
                H (.edge e ⟨t.val, hSsub e (Finset.mem_coe.mpr t.property)⟩) =
              (rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t.val -
                leftSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t.val) *
                H (G.edgeMap e t.val) := fun t ↦ by
          rw [paLaplacian_apply hF, paLaplacianCoeff_edge,
            G.edgeMap_of_mem_Ioo e (hSsub e (Finset.mem_coe.mpr t.property))]
        simp_rw [hrew]
        exact Finset.sum_attach (S e) fun u ↦
          (rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) u -
            leftSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) u) * H (G.edgeMap e u)
      · intro t₁ _ t₂ _ heq
        injection heq with _ h2
        exact Subtype.ext (congrArg (Subtype.val : Set.Ioo (0 : ℝ) (G.edgeLen e) → ℝ) h2)
    · intro e₁ _ e₂ _ hne
      exact Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨_, _, ht₂⟩ := Finset.mem_image.mp hx₂
        injection ht₂ with he; exact hne he.symm
  rw [hsum_T, Finset.sum_union hdisj_VT, hsum_V, hsum_E, ← Finset.sum_add_distrib,
    paDirichletBilinear_fintype, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ hSibp e

/-- Symmetry of integration by parts on a compact metric graph. -/
theorem pa_integration_by_parts_symm [Finite V] [Finite BEdge] [IsEmpty Ray]
    {G : MetricGraph V BEdge Ray} {F H : G.Point → ℝ}
    (hF : G.IsPiecewiseAffine F) (hH : G.IsPiecewiseAffine H) :
    ∑ x ∈ (G.paLaplacian F).support, G.paLaplacian F x * H x =
      ∑ x ∈ (G.paLaplacian H).support, G.paLaplacian H x * F x := by
  rw [pa_integration_by_parts hF hH, paDirichletBilinear_comm, pa_integration_by_parts hH hF]

/-- Total mass of a graph Laplacian on a compact metric graph is zero. -/
theorem sum_paLaplacian_eq_zero [Finite V] [Finite BEdge] [IsEmpty Ray]
    (G : MetricGraph V BEdge Ray) (F : G.Point → ℝ) :
    (G.paLaplacian F).sum (fun _ c ↦ c) = 0 := by
  by_cases hF : G.IsPiecewiseAffine F
  · cases nonempty_fintype BEdge
    have hibp := pa_integration_by_parts hF (isPiecewiseAffine_const G 1)
    have hdir : G.paDirichletBilinear F (fun _ ↦ 1) = 0 := by
      rw [paDirichletBilinear_fintype]; refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ G.edgeLen e := by rw [MeasureTheory.ae_iff]; simp
      have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc 0 (G.edgeLen e) →
          rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t *
            rightSlopeOnIcc 0 (G.edgeLen e) (fun _ ↦ (1 : ℝ)) t = 0 := by
        filter_upwards [hne] with t htn htI
        rw [Set.uIoc_of_le (G.edgeLen_pos e).le] at htI
        rw [rightSlopeOnIcc_const 1 htI.1.le (lt_of_le_of_ne htI.2 htn), mul_zero]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
    rw [hdir, neg_zero] at hibp; simpa [Finsupp.sum] using hibp
  · rw [paLaplacian_of_not_isPiecewiseAffine hF, Finsupp.sum_zero_index]

end IntegrationByParts

/-! ### 3. Dirichlet Energy, Harmonic Constancy, and Maximum/Minimum Principles -/

section MaximumPrinciples

variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}

/-- On a compact connected metric graph, the Dirichlet energy of a piecewise-affine function
vanishes if and only if the function is constant. -/
theorem paDirichletBilinear_self_eq_zero_iff [Finite BEdge] [IsEmpty Ray]
    [Fact G.IsPreconnected] {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F) :
    G.paDirichletBilinear F F = 0 ↔ ∃ c : ℝ, ∀ x : G.Point, F x = c := by
  cases nonempty_fintype BEdge
  constructor
  · intro h0
    rw [paDirichletBilinear_fintype] at h0
    have hedge : ∀ e : BEdge, ∀ t ∈ Set.Icc 0 (G.edgeLen e),
        F (G.edgeMap e t) = F (.vertex (G.src e)) := fun e ↦ by
      have he0 := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
        intervalIntegral.integral_nonneg (G.edgeLen_pos e').le
          fun _ _ ↦ mul_self_nonneg _).mp h0 e (Finset.mem_univ e)
      simpa [G.edgeMap_zero e] using (hF.1 e).eq_const_of_integral_sq_eq_zero (G.edgeLen_pos e) he0
    have hwalk : ∀ {u v : V}, G.Walk u v → F (.vertex u) = F (.vertex v) := by
      intro u v p; induction p with
      | nil _ => rfl
      | consFwd e hs ht _ ih =>
        have hst := hedge e (G.edgeLen e) ⟨(G.edgeLen_pos e).le, le_rfl⟩
        rw [G.edgeMap_edgeLen e, hs, ht] at hst; exact hst.symm.trans ih
      | consBwd e ht hs _ ih =>
        have hst := hedge e (G.edgeLen e) ⟨(G.edgeLen_pos e).le, le_rfl⟩
        rw [G.edgeMap_edgeLen e, hs, ht] at hst; exact hst.trans ih
    by_cases hV : Nonempty V
    · obtain ⟨v₀⟩ := hV
      refine ⟨F (.vertex v₀), fun x ↦ ?_⟩
      cases x with
      | vertex v => obtain ⟨p⟩ := (Fact.out : G.IsPreconnected) v v₀; exact hwalk p
      | edge e t =>
        have ht := hedge e t.val ⟨t.property.1.le, t.property.2.le⟩
        rw [G.edgeMap_coe_Ioo e t] at ht
        obtain ⟨p⟩ := (Fact.out : G.IsPreconnected) (G.src e) v₀; exact ht.trans (hwalk p)
      | ray r _ => exact IsEmpty.elim ‹IsEmpty Ray› r
    · refine ⟨0, fun x ↦ ?_⟩
      cases x with
      | vertex v => exact (hV ⟨v⟩).elim
      | edge e _ => exact (hV ⟨G.src e⟩).elim
      | ray r _ => exact IsEmpty.elim ‹IsEmpty Ray› r
  · rintro ⟨c, hc⟩
    rw [paDirichletBilinear_fintype]; refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ G.edgeLen e := by rw [MeasureTheory.ae_iff]; simp
    have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc 0 (G.edgeLen e) →
        rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t *
          rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t = 0 := by
      filter_upwards [hne] with t htn htI
      rw [Set.uIoc_of_le (G.edgeLen_pos e).le] at htI
      rw [rightSlopeOnIcc_congr (isPiecewiseAffineOnIcc_const 0 (G.edgeLen e) c)
          (fun _ _ ↦ hc _) htI.1.le (lt_of_le_of_ne htI.2 htn),
        rightSlopeOnIcc_const c htI.1.le (lt_of_le_of_ne htI.2 htn), mul_zero]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]

/-- Global maximum principle: every globally harmonic piecewise-affine function on a compact
connected metric graph is constant. -/
theorem pa_eq_const_of_paLaplacian_eq_zero [Finite V] [Finite BEdge] [IsEmpty Ray]
    [Fact G.IsPreconnected] {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F)
    (hΔ : G.paLaplacian F = 0) : ∃ c : ℝ, ∀ x : G.Point, F x = c := by
  have hibp := pa_integration_by_parts hF hF
  rw [hΔ] at hibp; simp only [Finsupp.support_zero, Finset.sum_empty] at hibp
  exact (paDirichletBilinear_self_eq_zero_iff hF).mp (by linarith)

/-- Every globally superharmonic (`Δ_G F ≤ 0`) piecewise-affine function on a compact connected
metric graph is constant. -/
theorem pa_eq_const_of_paLaplacian_le_zero [Finite V] [Finite BEdge] [IsEmpty Ray]
    [Fact G.IsPreconnected] {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F)
    (hΔ : ∀ x : G.Point, G.paLaplacian F x ≤ 0) : ∃ c : ℝ, ∀ x : G.Point, F x = c := by
  have hsum : ∑ x ∈ (G.paLaplacian F).support, G.paLaplacian F x = 0 :=
    G.sum_paLaplacian_eq_zero F
  refine pa_eq_const_of_paLaplacian_eq_zero hF (Finsupp.ext fun x ↦ ?_)
  by_cases hx : x ∈ (G.paLaplacian F).support
  · exact (Finset.sum_eq_zero_iff_of_nonpos fun y _ ↦ hΔ y).mp hsum x hx
  · exact Finsupp.notMem_support_iff.mp hx

/-- Every globally subharmonic (`0 ≤ Δ_G F`) piecewise-affine function on a compact connected
metric graph is constant. -/
theorem pa_eq_const_of_paLaplacian_ge_zero [Finite V] [Finite BEdge] [IsEmpty Ray]
    [Fact G.IsPreconnected] {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F)
    (hΔ : ∀ x : G.Point, 0 ≤ G.paLaplacian F x) : ∃ c : ℝ, ∀ x : G.Point, F x = c := by
  obtain ⟨c, hc⟩ := pa_eq_const_of_paLaplacian_le_zero hF.neg fun x ↦ by
    rw [paLaplacian_neg hF, neg_apply]; linarith [hΔ x]
  exact ⟨-c, fun x ↦ by linarith [hc x]⟩

/-- Boundary minimum principle: if `F` is piecewise affine on a compact connected metric graph
and superharmonic (`paLaplacianCoeff F ≤ 0`) outside a nonempty set `B`, then `F` attains its
global minimum on `B`. -/
theorem exists_mem_boundary_isMinOn_of_paLaplacianCoeff_nonpos [Finite BEdge]
    [IsEmpty Ray] [Fact G.IsPreconnected] {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F)
    {B : Set G.Point} (hB : B.Nonempty)
    (hsub : ∀ x : G.Point, x ∉ B → G.paLaplacianCoeff F x ≤ 0) :
    ∃ b ∈ B, ∀ x : G.Point, F b ≤ F x := by
  obtain ⟨b₀, hb₀B⟩ := hB
  have hV : Nonempty V := by
    cases b₀ with
    | vertex v => exact ⟨v⟩ | edge e _ => exact ⟨G.src e⟩
    | ray r _ => exact IsEmpty.elim ‹IsEmpty Ray› r
  have : Fact G.IsConnected := ⟨⟨hV, Fact.out⟩⟩
  have : Fact G.IsCompactGraph := ⟨⟨‹Finite BEdge›, ‹IsEmpty Ray›⟩⟩
  have : CompactSpace G.Point := G.compactSpace_of_isCompactGraph
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_univ.exists_isMinOn ⟨b₀, Set.mem_univ b₀⟩ hF.continuous.continuousOn
  have hmin : ∀ x : G.Point, F x₀ ≤ F x := fun x ↦ hx₀ (Set.mem_univ x)
  let m : ℝ := F x₀
  by_contra hno; push Not at hno
  have hlap_min : ∀ x : G.Point, F x = m → G.paLaplacianCoeff F x ≤ 0 := fun x _ ↦
    hsub x fun hxB ↦ by obtain ⟨y, hy⟩ := hno x hxB; linarith [hmin y]
  have hright_nonneg : ∀ (e : BEdge) (t : ℝ), 0 ≤ t → t < G.edgeLen e →
      F (G.edgeMap e t) = m →
      0 ≤ rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t := fun e t ht0 htl htm ↦ by
    obtain ⟨ε, hε, haff⟩ := (hF.1 e).exists_right_affine ht0 htl
    let s := min (G.edgeLen e) (t + ε)
    have hts : t < s := lt_min htl (by linarith)
    have hle : m ≤ F (G.edgeMap e s) := hmin _
    rw [haff s ⟨hts.le, le_rfl⟩, htm] at hle
    exact nonneg_of_mul_nonneg_left (by linarith) (sub_pos.mpr hts)
  have hleft_nonpos : ∀ (e : BEdge) (t : ℝ), 0 < t → t ≤ G.edgeLen e →
      F (G.edgeMap e t) = m →
      leftSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t ≤ 0 := fun e t ht0 htl htm ↦ by
    obtain ⟨ε, hε, haff⟩ := (hF.1 e).exists_left_affine ht0 htl
    let s := max 0 (t - ε)
    have hst : s < t := max_lt ht0 (by linarith)
    have hle : m ≤ F (G.edgeMap e s) := hmin _
    rw [haff s ⟨le_rfl, hst.le⟩, htm] at hle
    have hprod : 0 ≤ (-leftSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t) * (t - s) := by
      linarith
    linarith [nonneg_of_mul_nonneg_left hprod (sub_pos.mpr hst)]
  have hout_zero : ∀ {v : V}, F (.vertex v) = m →
      ∀ h : G.IncidHalfEdge v, G.paOutgoingSlope F h = 0 := fun {v} hvm h ↦ by
    cases nonempty_fintype (G.IncidHalfEdge v)
    have hnonneg : ∀ h' : G.IncidHalfEdge v, 0 ≤ G.paOutgoingSlope F h' := fun h' ↦ by
      cases h' with
      | outEdge e he =>
        exact hright_nonneg e 0 le_rfl (G.edgeLen_pos e) (by rw [G.edgeMap_zero e, he, hvm])
      | inEdge e he =>
        have := hleft_nonpos e (G.edgeLen e) (G.edgeLen_pos e) le_rfl
          (by rw [G.edgeMap_edgeLen e, he, hvm])
        simp only [paOutgoingSlope_inEdge]; linarith
      | ray r _ => exact (IsEmpty.false r).elim
    have hsum_le : ∑ h' : G.IncidHalfEdge v, G.paOutgoingSlope F h' ≤ 0 := by
      rw [← paLaplacianCoeff_vertex_fintype]; exact hlap_min (.vertex v) hvm
    exact (Finset.sum_eq_zero_iff_of_nonneg fun h' _ ↦ hnonneg h').mp
      (le_antisymm hsum_le (Finset.sum_nonneg fun h' _ ↦ hnonneg h')) h (Finset.mem_univ h)
  have hedge_prop : ∀ (e : BEdge), (∃ t ∈ Set.Icc 0 (G.edgeLen e), F (G.edgeMap e t) = m) →
      ∀ t ∈ Set.Icc 0 (G.edgeLen e), F (G.edgeMap e t) = m := fun e ⟨t₁, ht₁, hft₁⟩ ↦ by
    let A : Set (Set.Icc (0 : ℝ) (G.edgeLen e)) := {t | F (G.edgeMap e t.val) = m}
    have hA_closed : IsClosed A :=
      isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp (hF.1 e).1)
    have hA_open : IsOpen A := Metric.isOpen_iff.mpr fun t htA ↦ by
      have htm : F (G.edgeMap e t.val) = m := htA
      rcases eq_or_lt_of_le t.property.1 with ht0 | ht0
      · have hv : F (.vertex (G.src e)) = m := by rw [← G.edgeMap_zero e, ht0, htm]
        have hsr : rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) 0 = 0 :=
          hout_zero hv (.outEdge e rfl)
        obtain ⟨ε, hε, haff⟩ := (hF.1 e).exists_right_affine le_rfl (G.edgeLen_pos e)
        refine ⟨min (G.edgeLen e) ε, lt_min (G.edgeLen_pos e) hε, fun s hs ↦ ?_⟩
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, ← ht0, sub_zero,
          abs_of_nonneg s.property.1] at hs
        simpa [A, hsr, G.edgeMap_zero e, hv] using
          haff s.val ⟨s.property.1,
            le_min s.property.2 (by linarith [min_le_right (G.edgeLen e) ε])⟩
      · rcases eq_or_lt_of_le t.property.2 with htl | htl
        · have hv : F (.vertex (G.tgt e)) = m := by rw [← G.edgeMap_edgeLen e, ← htl, htm]
          have hsl :
              leftSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) (G.edgeLen e) = 0 := by
            have := hout_zero hv (.inEdge e rfl); rw [paOutgoingSlope_inEdge] at this; linarith
          obtain ⟨ε, hε, haff⟩ := (hF.1 e).exists_left_affine (G.edgeLen_pos e) le_rfl
          refine ⟨min (G.edgeLen e) ε, lt_min (G.edgeLen_pos e) hε, fun s hs ↦ ?_⟩
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, htl,
            abs_of_nonpos (sub_nonpos.mpr s.property.2)] at hs
          simpa [A, hsl, G.edgeMap_edgeLen e, hv] using
            haff s.val ⟨max_le s.property.1 (by linarith [min_le_right (G.edgeLen e) ε]),
              s.property.2⟩
        · have hlap_t : rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t.val -
              leftSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t.val ≤ 0 :=
            hlap_min (.edge e ⟨t.val, ht0, htl⟩) (by rwa [← G.edgeMap_of_mem_Ioo e ⟨ht0, htl⟩])
          have hr0 := hright_nonneg e t.val ht0.le htl htm
          have hl0 := hleft_nonpos e t.val ht0 htl.le htm
          have hsr : rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t.val = 0 := by
            linarith
          have hsl : leftSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t.val = 0 := by
            linarith
          obtain ⟨εr, hεr, haffR⟩ := (hF.1 e).exists_right_affine ht0.le htl
          obtain ⟨εl, hεl, haffL⟩ := (hF.1 e).exists_left_affine ht0 htl.le
          refine ⟨min εr εl, lt_min hεr hεl, fun s hs ↦ ?_⟩
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hs
          rcases le_total t.val s.val with hts | hst
          · simpa [A, hsr, htm] using
              haffR s.val ⟨hts, le_min s.property.2 (by linarith [min_le_left εr εl])⟩
          · simpa [A, hsl, htm] using
              haffL s.val ⟨max_le s.property.1 (by linarith [min_le_right εr εl]), hst⟩
    have : PreconnectedSpace (Set.Icc (0 : ℝ) (G.edgeLen e)) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    have hA_univ : A = Set.univ := (isClopen_iff.mp ⟨hA_closed, hA_open⟩).resolve_left
      (Set.ne_empty_iff_nonempty.mpr ⟨⟨t₁, ht₁⟩, hft₁⟩)
    exact fun t ht ↦ by
      have hm : (⟨t, ht⟩ : Set.Icc (0 : ℝ) (G.edgeLen e)) ∈ A := hA_univ ▸ Set.mem_univ _
      exact hm
  obtain ⟨v₀, hv₀m⟩ : ∃ v₀ : V, F (.vertex v₀) = m := by
    cases hx : x₀ with
    | vertex v => exact ⟨v, hx ▸ rfl⟩
    | edge e t =>
      have h0 := hedge_prop e
        ⟨t.val, ⟨t.property.1.le, t.property.2.le⟩, by rw [G.edgeMap_coe_Ioo e t, ← hx]⟩
        0 ⟨le_rfl, (G.edgeLen_pos e).le⟩
      rw [G.edgeMap_zero e] at h0; exact ⟨G.src e, h0⟩
    | ray r _ => exact IsEmpty.elim ‹IsEmpty Ray› r
  have hwalk_min : ∀ {u v : V}, G.Walk u v → F (.vertex u) = m → F (.vertex v) = m := by
    intro u v p; induction p with
    | nil _ => exact id
    | consFwd e hs ht _ ih =>
      intro hu
      have h1 := hedge_prop e ⟨0, ⟨le_rfl, (G.edgeLen_pos e).le⟩, by rw [G.edgeMap_zero e, hs, hu]⟩
        (G.edgeLen e) ⟨(G.edgeLen_pos e).le, le_rfl⟩
      rw [G.edgeMap_edgeLen e, ht] at h1; exact ih h1
    | consBwd e ht hs _ ih =>
      intro hu
      have h1 := hedge_prop e ⟨G.edgeLen e, ⟨(G.edgeLen_pos e).le, le_rfl⟩,
        by rw [G.edgeMap_edgeLen e, ht, hu]⟩ 0 ⟨le_rfl, (G.edgeLen_pos e).le⟩
      rw [G.edgeMap_zero e, hs] at h1; exact ih h1
  have hall_min : ∀ x : G.Point, F x = m := fun x ↦ by
    cases x with
    | vertex v => obtain ⟨p⟩ := (Fact.out : G.IsPreconnected) v₀ v; exact hwalk_min p hv₀m
    | edge e t =>
      obtain ⟨p⟩ := (Fact.out : G.IsPreconnected) v₀ (G.src e)
      have h1 := hedge_prop e ⟨0, ⟨le_rfl, (G.edgeLen_pos e).le⟩,
        by rw [G.edgeMap_zero e, hwalk_min p hv₀m]⟩ t.val ⟨t.property.1.le, t.property.2.le⟩
      rwa [G.edgeMap_coe_Ioo e t] at h1
    | ray r _ => exact IsEmpty.elim ‹IsEmpty Ray› r
  obtain ⟨y, hy⟩ := hno b₀ hb₀B; linarith [hall_min b₀, hmin y]

/-- Nonnegativity minimum principle: if `F` is piecewise affine on a compact connected metric
graph, `0 ≤ F` on a nonempty boundary `B`, and `paLaplacianCoeff F ≤ 0` outside `B`, then
`0 ≤ F` everywhere. -/
theorem pa_nonneg_of_paLaplacianCoeff_nonpos [Finite BEdge] [IsEmpty Ray]
    [Fact G.IsPreconnected] {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F)
    {B : Set G.Point} (hB : B.Nonempty) (hbd : ∀ b ∈ B, 0 ≤ F b)
    (hsub : ∀ x : G.Point, x ∉ B → G.paLaplacianCoeff F x ≤ 0) :
    ∀ x : G.Point, 0 ≤ F x := by
  obtain ⟨b, hbB, hmin⟩ := exists_mem_boundary_isMinOn_of_paLaplacianCoeff_nonpos hF hB hsub
  exact fun x ↦ (hbd b hbB).trans (hmin x)

/-- Boundary maximum principle: if `F` is piecewise affine on a compact connected metric graph
and subharmonic (`0 ≤ paLaplacianCoeff F`) outside a nonempty set `B`, then `F` attains its
global maximum on `B`. -/
theorem exists_mem_boundary_isMaxOn_of_paLaplacianCoeff_nonneg [Finite BEdge]
    [IsEmpty Ray] [Fact G.IsPreconnected] {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F)
    {B : Set G.Point} (hB : B.Nonempty)
    (hsup : ∀ x : G.Point, x ∉ B → 0 ≤ G.paLaplacianCoeff F x) :
    ∃ b ∈ B, ∀ x : G.Point, F x ≤ F b := by
  obtain ⟨b, hbB, hmin⟩ := exists_mem_boundary_isMinOn_of_paLaplacianCoeff_nonpos hF.neg hB
    fun x hx ↦ by rw [paLaplacianCoeff_neg hF]; linarith [hsup x hx]
  exact ⟨b, hbB, fun x ↦ by linarith [hmin x]⟩

/-- Upper-bound maximum principle: if `F` is piecewise affine on a compact connected metric graph,
`F ≤ M` on a nonempty boundary `B`, and `0 ≤ paLaplacianCoeff F` outside `B`, then `F ≤ M`
everywhere. -/
theorem pa_le_of_paLaplacianCoeff_nonneg [Finite BEdge] [IsEmpty Ray]
    [Fact G.IsPreconnected] {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F)
    {B : Set G.Point} (hB : B.Nonempty) {M : ℝ} (hbd : ∀ b ∈ B, F b ≤ M)
    (hsup : ∀ x : G.Point, x ∉ B → 0 ≤ G.paLaplacianCoeff F x) :
    ∀ x : G.Point, F x ≤ M := by
  obtain ⟨b, hbB, hmax⟩ := exists_mem_boundary_isMaxOn_of_paLaplacianCoeff_nonneg hF hB hsup
  exact fun x ↦ (hmax x).trans (hbd b hbB)

end MaximumPrinciples

/-! ### 4. Compact Poisson Equation -/

section PoissonEquation

private noncomputable def affineExt {V BEdge Ray : Type*} [IsEmpty Ray]
    (G : MetricGraph V BEdge Ray) (f : V → ℝ) : G.Point → ℝ :=
  G.mkFun f (fun e t ↦ f (G.src e) + (f (G.tgt e) - f (G.src e)) / G.edgeLen e * t)
    (fun r ↦ (IsEmpty.false r).elim)

private lemma affineExt_edgeMap {V BEdge Ray : Type*} [IsEmpty Ray]
    (G : MetricGraph V BEdge Ray) (f : V → ℝ) (e : BEdge) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (G.edgeLen e)) :
    affineExt G f (G.edgeMap e t) =
      f (G.src e) + (f (G.tgt e) - f (G.src e)) / G.edgeLen e * t :=
  G.mkFun_edgeMap f _ _ e (by ring) (by rw [div_mul_cancel₀ _ (G.edgeLen_pos e).ne']; ring) ht

private lemma isPiecewiseAffine_affineExt {V BEdge Ray : Type*} [IsEmpty Ray]
    (G : MetricGraph V BEdge Ray) (f : V → ℝ) : G.IsPiecewiseAffine (affineExt G f) :=
  ⟨fun e ↦ (isPiecewiseAffineOnIcc_affine 0 (G.edgeLen e)
      ((f (G.tgt e) - f (G.src e)) / G.edgeLen e) (f (G.src e))).congr
      fun t ht ↦ by rw [affineExt_edgeMap G f e ht]; ring,
    fun r ↦ (IsEmpty.false r).elim⟩

private lemma paLaplacian_affineExt_edge {V BEdge Ray : Type*} [Finite V] [Finite BEdge]
    [IsEmpty Ray] (G : MetricGraph V BEdge Ray) (f : V → ℝ) (e : BEdge)
    (t : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    G.paLaplacian (affineExt G f) (.edge e t) = 0 := by
  have haff : ∀ s ∈ Set.Icc 0 (G.edgeLen e),
      affineExt G f (G.edgeMap e s) =
        ((f (G.tgt e) - f (G.src e)) / G.edgeLen e) * s + f (G.src e) := fun s hs ↦ by
    rw [affineExt_edgeMap G f e hs]; ring
  rw [paLaplacian_apply (isPiecewiseAffine_affineExt G f), paLaplacianCoeff_edge,
    rightSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl t.property.1.le t.property.2 haff,
    leftSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl t.property.1 t.property.2.le haff, sub_self]

private lemma affineExt_add {V BEdge Ray : Type*} [IsEmpty Ray]
    (G : MetricGraph V BEdge Ray) (f g : V → ℝ) :
    affineExt G (f + g) = fun x ↦ affineExt G f x + affineExt G g x := by
  funext x; cases x with
  | vertex _ => rfl
  | edge _ _ => simp only [affineExt, mkFun_edge, Pi.add_apply]; ring
  | ray r _ => exact (IsEmpty.false r).elim

private lemma affineExt_smul {V BEdge Ray : Type*} [IsEmpty Ray]
    (G : MetricGraph V BEdge Ray) (c : ℝ) (f : V → ℝ) :
    affineExt G (c • f) = fun x ↦ c * affineExt G f x := by
  funext x; cases x with
  | vertex _ => rfl
  | edge _ _ => simp only [affineExt, mkFun_edge, Pi.smul_apply, smul_eq_mul]; ring
  | ray r _ => exact (IsEmpty.false r).elim

private lemma exists_paLaplacian_eq_of_vertex_support {V BEdge Ray : Type*}
    [Finite V] [Finite BEdge] [IsEmpty Ray] (G : MetricGraph V BEdge Ray)
    [Fact G.IsPreconnected] [Nonempty V] (μ : G.Point →₀ ℝ)
    (hsupp : ∀ x ∈ μ.support, ∃ v : V, x = .vertex v)
    (hsum : μ.sum (fun _ c ↦ c) = 0) :
    ∃ F : G.Point → ℝ, G.IsPiecewiseAffine F ∧ G.paLaplacian F = μ := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype BEdge
  let L : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun f v ↦ G.paLaplacian (affineExt G f) (.vertex v)
      map_add' := fun f g ↦ funext fun v ↦ by
        rw [affineExt_add, paLaplacian_add (isPiecewiseAffine_affineExt G f)
          (isPiecewiseAffine_affineExt G g), add_apply, Pi.add_apply]
      map_smul' := fun c f ↦ funext fun v ↦ by
        rw [affineExt_smul, paLaplacian_smul c (isPiecewiseAffine_affineExt G f),
          smul_apply, RingHom.id_apply, Pi.smul_apply] }
  let φ : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ∑ v : V, g v
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  have hrange_le : LinearMap.range L ≤ LinearMap.ker φ := by
    rintro _ ⟨f, rfl⟩
    change ∑ v : V, G.paLaplacian (affineExt G f) (.vertex v) = 0
    have htot := G.sum_paLaplacian_eq_zero (affineExt G f)
    rw [Finsupp.sum] at htot
    have hsub_supp : (G.paLaplacian (affineExt G f)).support ⊆ Finset.univ.image Point.vertex :=
      fun x hx ↦ by
        cases x with
        | vertex v => exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
        | edge e t =>
          exact absurd (paLaplacian_affineExt_edge G f e t) (Finsupp.mem_support_iff.mp hx)
        | ray r _ => exact (IsEmpty.false r).elim
    rw [← Finset.sum_image (f := fun x ↦ G.paLaplacian (affineExt G f) x)
      (fun _ _ _ _ h ↦ Point.vertex.inj h), ← Finset.sum_subset hsub_supp
      (fun _ _ hx ↦ Finsupp.notMem_support_iff.mp hx), htot]
  have hker_eq : LinearMap.ker L = LinearMap.range (LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ)
      (fun _ : V ↦ (1 : ℝ))) := by
    ext f
    simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.smulRight_apply, one_apply_eq_self]
    refine ⟨fun hf0 ↦ ?_, ?_⟩
    · have hlap0 : G.paLaplacian (affineExt G f) = 0 := Finsupp.ext fun x ↦ by
        cases x with
        | vertex v => exact congrFun hf0 v
        | edge e t => exact paLaplacian_affineExt_edge G f e t
        | ray r _ => exact (IsEmpty.false r).elim
      obtain ⟨c, hc⟩ := pa_eq_const_of_paLaplacian_eq_zero (isPiecewiseAffine_affineExt G f) hlap0
      exact ⟨c, funext fun v ↦ by simpa [affineExt] using (hc (.vertex v)).symm⟩
    · rintro ⟨c, rfl⟩; ext v
      have hconst : affineExt G (c • fun _ : V ↦ (1 : ℝ)) = fun _ ↦ c := funext fun x ↦ by
        cases x with
        | vertex _ | edge _ _ => simp [affineExt]
        | ray r _ => exact (IsEmpty.false r).elim
      change G.paLaplacian (affineExt G (c • fun _ : V ↦ (1 : ℝ))) (.vertex v) = 0
      rw [hconst, paLaplacian_const, zero_apply]
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hker_dim : Module.finrank ℝ (LinearMap.ker L) = 1 := by
    rw [hker_eq, LinearMap.finrank_range_of_inj (fun _ _ h ↦ by
      have := congrFun h v₀; simpa using this), Module.finrank_self]
  have hφ_surj : Function.Surjective φ := fun r ↦ ⟨fun v ↦ if v = v₀ then r else 0, by simp [φ]⟩
  have hkerφ_dim : Module.finrank ℝ (LinearMap.ker φ) + 1 = Fintype.card V := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self,
      Module.finrank_pi] at hrk; omega
  have hrange_dim : Module.finrank ℝ (LinearMap.range L) = Module.finrank ℝ (LinearMap.ker φ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    rw [hker_dim, Module.finrank_pi] at hrk; omega
  have hrange_eq := Submodule.eq_of_le_of_finrank_eq hrange_le hrange_dim
  have hg_ker : (fun v ↦ μ (.vertex v)) ∈ LinearMap.ker φ := by
    change ∑ v : V, μ (.vertex v) = 0
    rw [← Finset.sum_image (f := fun x ↦ μ x) (fun _ _ _ _ h ↦ Point.vertex.inj h)]
    have hsub : μ.support ⊆ Finset.univ.image Point.vertex := fun x hx ↦ by
      obtain ⟨v, rfl⟩ := hsupp x hx; exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
    rw [← Finset.sum_subset hsub (fun _ _ hx ↦ Finsupp.notMem_support_iff.mp hx)]
    simpa [Finsupp.sum] using hsum
  obtain ⟨f, hf⟩ := hrange_eq.ge hg_ker
  refine ⟨affineExt G f, isPiecewiseAffine_affineExt G f, Finsupp.ext fun x ↦ ?_⟩
  cases x with
  | vertex v => exact congrFun hf v
  | edge e t =>
    rw [paLaplacian_affineExt_edge]; symm; by_contra hne
    obtain ⟨_, hv⟩ := hsupp _ (Finsupp.mem_support_iff.mpr hne); cases hv
  | ray r _ => exact (IsEmpty.false r).elim

private lemma exists_paLaplacian_eq_aux.{u, v, w} {Ray : Type w} [IsEmpty Ray] :
    ∀ (n : ℕ) {V' : Type u} {BEdge' : Type v} [Finite V'] [Finite BEdge']
      (H : MetricGraph V' BEdge' Ray) [Fact H.IsPreconnected] [Nonempty V'] (ν : H.Point →₀ ℝ),
      {x ∈ (↑ν.support : Set H.Point) | ¬ ∃ v : V', x = Point.vertex v}.ncard = n →
      ν.sum (fun _ c ↦ c) = 0 →
      ∃ F : H.Point → ℝ, H.IsPiecewiseAffine F ∧ H.paLaplacian F = ν
  | 0, V', _, _, _, H, _, _, ν, hcard, hsum => by
    classical
    have hfin : {x ∈ (↑ν.support : Set H.Point) | ¬ ∃ v : V', x = Point.vertex v}.Finite :=
      ν.support.finite_toSet.subset fun _ hx ↦ hx.1
    have hemp := (Set.ncard_eq_zero (hs := hfin)).mp hcard
    refine exists_paLaplacian_eq_of_vertex_support H ν (fun x hx ↦ ?_) hsum
    by_contra hnv; exact Set.notMem_empty x (hemp ▸ ⟨Finset.mem_coe.mpr hx, hnv⟩)
  | n + 1, V', _, _, _, H, _, _, ν, hcard, hsum => by
    classical
    let S : Set H.Point := {x ∈ (↑ν.support : Set H.Point) | ¬ ∃ v : V', x = Point.vertex v}
    have hSfin : S.Finite := ν.support.finite_toSet.subset fun _ hx ↦ hx.1
    obtain ⟨x₀, hx₀_supp, hx₀_nv⟩ := (Set.ncard_pos hSfin).mp (by dsimp [S]; omega)
    cases x₀ with
    | vertex v => exact (hx₀_nv ⟨v, rfl⟩).elim
    | ray r _ => exact (IsEmpty.false r).elim
    | edge e₀ t₀ =>
      let H' := H.subdivideEdge e₀ t₀.val t₀.property
      let ψ := H.subdivideEdgeInv e₀ t₀.val t₀.property
      let φ := H.subdivideEdgeFun e₀ t₀.val t₀.property
      have hψ_inj :=
        Function.LeftInverse.injective (H.subdivideEdgeInv_right_inv e₀ t₀.val t₀.property)
      let ν' : H'.Point →₀ ℝ := Finsupp.mapDomain ψ ν
      have hν'_sum : ν'.sum (fun _ c ↦ c) = 0 := by
        rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; exact hsum
      have hsupp_eq : (↑ν'.support : Set H'.Point) = ψ '' (↑ν.support : Set H.Point) := by
        rw [Finsupp.mapDomain_support_of_injective hψ_inj ν, Finset.coe_image]
      let S' : Set H'.Point :=
        {y ∈ (↑ν'.support : Set H'.Point) | ¬ ∃ v : Option V', y = Point.vertex v}
      have hS'_eq : S' = ψ '' (S \ {.edge e₀ t₀}) := by
        ext y
        simp only [S', S, hsupp_eq, Set.mem_sep_iff, Set.mem_image, Set.mem_sdiff,
          Set.mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨x, hx_supp, rfl⟩, hy_nv⟩
          refine ⟨x, ⟨⟨hx_supp, fun ⟨v, hv⟩ ↦ hy_nv ⟨some v, hv ▸ rfl⟩⟩, ?_⟩, rfl⟩
          rintro rfl; refine hy_nv ⟨none, ?_⟩
          simpa [φ, ψ] using H.subdivideEdgeInv_left_inv e₀ t₀.val t₀.property (.vertex none)
        · rintro ⟨x, ⟨⟨hx_supp, hx_nv⟩, hx_ne⟩, rfl⟩
          refine ⟨⟨x, hx_supp, rfl⟩, fun ⟨o, ho⟩ ↦ ?_⟩
          have hφ : H.subdivideEdgeFun e₀ t₀.val t₀.property
              (H.subdivideEdgeInv e₀ t₀.val t₀.property x) =
              H.subdivideEdgeFun e₀ t₀.val t₀.property (.vertex o) := congrArg φ ho
          rw [H.subdivideEdgeInv_right_inv e₀ t₀.val t₀.property x] at hφ
          cases o with
          | none => exact hx_ne hφ
          | some v => exact hx_nv ⟨v, hφ⟩
      have hmemS : (Point.edge e₀ t₀ : H.Point) ∈ S := ⟨hx₀_supp, hx₀_nv⟩
      have hS'_card : S'.ncard = n := by
        rw [hS'_eq, Set.ncard_image_of_injective _ hψ_inj, Set.ncard_sdiff_singleton_of_mem hmemS]
        dsimp [S]; omega
      obtain ⟨F', hF'PA, hF'lap⟩ := exists_paLaplacian_eq_aux n H' ν' hS'_card hν'_sum
      let F : H.Point → ℝ := F' ∘ ψ
      have hF_comp : F ∘ φ = F' :=
        funext fun y ↦ congrArg F' (H.subdivideEdgeInv_left_inv e₀ t₀.val t₀.property y)
      have hFPA : H.IsPiecewiseAffine F := by
        rwa [← isPiecewiseAffine_comp_subdivideEdgeFun H e₀ t₀.val t₀.property F, hF_comp]
      have hFlap : H.paLaplacian F = ν := by
        rw [← mapDomain_paLaplacian_comp_subdivideEdgeFun H e₀ t₀.val t₀.property F,
          hF_comp, hF'lap,
          ← Finsupp.mapDomain_comp,
          show φ ∘ ψ = id from funext (H.subdivideEdgeInv_right_inv e₀ t₀.val t₀.property),
          Finsupp.mapDomain_id]
      exact ⟨F, hFPA, hFlap⟩

/-- Compact Poisson solvability (`lem:poisson-compact`): on a compact connected metric graph, a
finitely supported atomic measure `μ : G.Point →₀ ℝ` is the graph Laplacian of a piecewise-affine
function if and only if its total mass vanishes (`μ.sum (fun _ c ↦ c) = 0`). -/
theorem exists_paLaplacian_eq_iff {V BEdge Ray : Type*} [Finite V] [Finite BEdge] [IsEmpty Ray]
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] [Nonempty V] (μ : G.Point →₀ ℝ) :
    (∃ F : G.Point → ℝ, G.IsPiecewiseAffine F ∧ G.paLaplacian F = μ) ↔
      μ.sum (fun _ c ↦ c) = 0 :=
  ⟨fun ⟨F, _, hμ⟩ ↦ hμ ▸ G.sum_paLaplacian_eq_zero F, exists_paLaplacian_eq_aux _ G μ rfl⟩

/-- Uniqueness of compact Poisson solutions up to an additive constant (`lem:poisson-compact`). -/
theorem pa_sub_eq_const_of_paLaplacian_eq {V BEdge Ray : Type*} [Finite V] [Finite BEdge]
    [IsEmpty Ray] {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] {F H : G.Point → ℝ}
    (hF : G.IsPiecewiseAffine F) (hH : G.IsPiecewiseAffine H)
    (hΔ : G.paLaplacian F = G.paLaplacian H) :
    ∃ c : ℝ, ∀ x : G.Point, F x = H x + c := by
  obtain ⟨c, hc⟩ := pa_eq_const_of_paLaplacian_eq_zero (hF.sub hH)
    (by rw [paLaplacian_sub hF hH, hΔ, sub_self])
  exact ⟨c, fun x ↦ by linarith [hc x]⟩

/-- Basepoint-normalized uniqueness of compact Poisson solutions: two piecewise-affine functions
with the same graph Laplacian and equal value at one point coincide everywhere. -/
theorem pa_eq_of_paLaplacian_eq_of_apply_eq {V BEdge Ray : Type*} [Finite V] [Finite BEdge]
    [IsEmpty Ray] {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] {F H : G.Point → ℝ}
    (hF : G.IsPiecewiseAffine F) (hH : G.IsPiecewiseAffine H)
    (hΔ : G.paLaplacian F = G.paLaplacian H) {x₀ : G.Point} (hx₀ : F x₀ = H x₀) : F = H := by
  obtain ⟨c, hc⟩ := pa_sub_eq_const_of_paLaplacian_eq hF hH hΔ
  funext x; linarith [hc x₀, hc x]

end PoissonEquation

/-! ### 5. Normalized Two-Point Green Kernel on Compact Metric Graphs -/

section TwoPointGreen

variable {V BEdge Ray : Type*} [Finite V] [Finite BEdge] [IsEmpty Ray]

/-- Existence of the normalized two-point Green kernel on a compact connected metric graph. -/
theorem exists_normalized_twoPointGreen (G : MetricGraph V BEdge Ray)
    [Fact G.IsPreconnected] (a b : G.Point) :
    ∃ g : G.Point → ℝ, G.IsPiecewiseAffine g ∧
      G.paLaplacian g = Finsupp.single b 1 - Finsupp.single a 1 ∧ g b = 0 := by
  have : Nonempty V := by
    cases a with
    | vertex v => exact ⟨v⟩ | edge e _ => exact ⟨G.src e⟩ | ray r _ => exact (IsEmpty.false r).elim
  let μ : G.Point →₀ ℝ := Finsupp.single b 1 - Finsupp.single a 1
  have hsum : μ.sum (fun _ c ↦ c) = 0 := by
    rw [Finsupp.sum_sub_index (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl, sub_self]
  obtain ⟨F, hFPA, hFlap⟩ := (exists_paLaplacian_eq_iff (G := G) μ).mpr hsum
  refine ⟨fun x ↦ F x - F b, hFPA.sub (isPiecewiseAffine_const G (F b)), ?_, sub_self _⟩
  rw [paLaplacian_sub hFPA (isPiecewiseAffine_const G (F b)), paLaplacian_const, sub_zero, hFlap]

/-- Normalized two-point Green kernel $g_{a, b} : G.\mathrm{Point} \to \mathbb{R}$
(`def:two-point-green`, `\eqref{eq:two-point-green}`): for a compact connected metric graph `G`
and points `a, b : G.Point`, the unique piecewise-affine function satisfying
`Δ_G g_{a, b} = δ_b - δ_a` and `g_{a, b}(b) = 0` (`0` if `G` is not walk-preconnected). -/
noncomputable def twoPointGreen (G : MetricGraph V BEdge Ray) (a b : G.Point) : G.Point → ℝ := by
  classical
  exact if h : G.IsPreconnected then
    have : Fact G.IsPreconnected := ⟨h⟩
    Classical.choose (exists_normalized_twoPointGreen G a b) else 0

lemma twoPointGreen_def (G : MetricGraph V BEdge Ray) (a b : G.Point) :
    G.twoPointGreen a b = (by
      classical
      exact if h : G.IsPreconnected then
        have : Fact G.IsPreconnected := ⟨h⟩
        Classical.choose (exists_normalized_twoPointGreen G a b) else 0) := rfl

section ConnectedTwoPointGreen

variable {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected]

private lemma twoPointGreen_spec (a b : G.Point) :
    G.IsPiecewiseAffine (G.twoPointGreen a b) ∧
      G.paLaplacian (G.twoPointGreen a b) = Finsupp.single b 1 - Finsupp.single a 1 ∧
      G.twoPointGreen a b b = 0 := by
  classical
  have hpre : G.IsPreconnected := Fact.out
  simp only [twoPointGreen_def, hpre, ↓reduceDIte]
  exact Classical.choose_spec (exists_normalized_twoPointGreen G a b)

/-- `G.twoPointGreen a b` is piecewise affine. -/
theorem isPiecewiseAffine_twoPointGreen (a b : G.Point) :
    G.IsPiecewiseAffine (G.twoPointGreen a b) := (twoPointGreen_spec a b).1

/-- Defining Poisson equation `Δ_G g_{a, b} = δ_b - δ_a` (`\eqref{eq:two-point-green}`). -/
@[simp, grind =] theorem paLaplacian_twoPointGreen (a b : G.Point) :
    G.paLaplacian (G.twoPointGreen a b) = Finsupp.single b 1 - Finsupp.single a 1 :=
  (twoPointGreen_spec a b).2.1

/-- Basepoint normalization `g_{a, b}(b) = 0` (`\eqref{eq:two-point-green}`). -/
@[simp, grind =] theorem twoPointGreen_self_right (a b : G.Point) :
    G.twoPointGreen a b b = 0 := (twoPointGreen_spec a b).2.2

/-- Uniqueness of the normalized two-point Green kernel. -/
theorem twoPointGreen_eq_of_spec {a b : G.Point} {g : G.Point → ℝ}
    (hg : G.IsPiecewiseAffine g)
    (hΔ : G.paLaplacian g = Finsupp.single b 1 - Finsupp.single a 1) (hb : g b = 0) :
    g = G.twoPointGreen a b :=
  pa_eq_of_paLaplacian_eq_of_apply_eq hg (isPiecewiseAffine_twoPointGreen a b)
    (hΔ.trans (paLaplacian_twoPointGreen a b).symm)
    (hb.trans (twoPointGreen_self_right a b).symm)

/-- At `a = b`, `G.twoPointGreen a a` is identically zero. -/
@[simp, grind =] theorem twoPointGreen_self_left (a : G.Point) :
    G.twoPointGreen a a = 0 :=
  (twoPointGreen_eq_of_spec (isPiecewiseAffine_const G 0) (by simp) rfl).symm

/-- Nonnegativity `0 ≤ g_{a, b}(x)` for all `x : G.Point`. -/
theorem twoPointGreen_nonneg (a b x : G.Point) : 0 ≤ G.twoPointGreen a b x := by
  classical
  refine pa_nonneg_of_paLaplacianCoeff_nonpos (isPiecewiseAffine_twoPointGreen a b)
    (B := {b}) ⟨b, rfl⟩
    (fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy, twoPointGreen_self_right])
    (fun y hy ↦ ?_) x
  have hyb : y ≠ b := fun h ↦ hy (Set.mem_singleton_iff.mpr h)
  rw [← paLaplacian_apply (isPiecewiseAffine_twoPointGreen a b), paLaplacian_twoPointGreen,
    sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [hyb, ↓reduceIte, zero_sub, neg_nonpos]; split_ifs <;> norm_num

/-- Upper bound `g_{a, b}(x) ≤ g_{a, b}(a)`: `g_{a, b}` attains its global maximum at `a`. -/
theorem twoPointGreen_le_diag (a b x : G.Point) :
    G.twoPointGreen a b x ≤ G.twoPointGreen a b a := by
  classical
  refine pa_le_of_paLaplacianCoeff_nonneg (isPiecewiseAffine_twoPointGreen a b)
    (B := {a}) ⟨a, rfl⟩ (fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy])
    (fun y hy ↦ ?_) x
  have hya : y ≠ a := fun h ↦ hy (Set.mem_singleton_iff.mpr h)
  rw [← paLaplacian_apply (isPiecewiseAffine_twoPointGreen a b), paLaplacian_twoPointGreen,
    sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [hya, ↓reduceIte, sub_zero]; split_ifs <;> norm_num

/-- Pairing identity `ℰ_G(g_{a, b}, H) = H(a) - H(b)` for any piecewise-affine `H`. -/
theorem paDirichletBilinear_twoPointGreen_left (a b : G.Point) {H : G.Point → ℝ}
    (hH : G.IsPiecewiseAffine H) :
    G.paDirichletBilinear (G.twoPointGreen a b) H = H a - H b := by
  have hibp := pa_integration_by_parts (isPiecewiseAffine_twoPointGreen a b) hH
  have hlhs : ∑ x ∈ (G.paLaplacian (G.twoPointGreen a b)).support,
      G.paLaplacian (G.twoPointGreen a b) x * H x = H b - H a := by
    change (G.paLaplacian (G.twoPointGreen a b)).sum (fun x c ↦ c * H x) = H b - H a
    rw [paLaplacian_twoPointGreen, Finsupp.sum_sub_index (fun x c₁ c₂ ↦ sub_mul c₁ c₂ (H x)),
      Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _),
      one_mul, one_mul]
  linarith

/-- Self-energy identity `ℰ_G(g_{a, b}, g_{a, b}) = g_{a, b}(a)` (effective resistance between
`a` and `b`). -/
theorem paDirichletBilinear_twoPointGreen_self (a b : G.Point) :
    G.paDirichletBilinear (G.twoPointGreen a b) (G.twoPointGreen a b) =
      G.twoPointGreen a b a := by
  rw [paDirichletBilinear_twoPointGreen_left a b (isPiecewiseAffine_twoPointGreen a b),
    twoPointGreen_self_right, sub_zero]

/-- Strict diagonal positivity `0 < g_{a, b}(a)` for `a ≠ b`. -/
theorem twoPointGreen_diag_pos {a b : G.Point} (hab : a ≠ b) :
    0 < G.twoPointGreen a b a := by
  classical
  refine lt_of_le_of_ne (twoPointGreen_nonneg a b a) fun h0 ↦ ?_
  have henergy : G.paDirichletBilinear (G.twoPointGreen a b) (G.twoPointGreen a b) = 0 := by
    rw [paDirichletBilinear_twoPointGreen_self]; exact h0.symm
  obtain ⟨c, hc⟩ :=
    (paDirichletBilinear_self_eq_zero_iff (isPiecewiseAffine_twoPointGreen a b)).mp henergy
  have hlap0 : G.paLaplacian (G.twoPointGreen a b) = 0 := by
    rw [funext hc, paLaplacian_const]
  rw [paLaplacian_twoPointGreen] at hlap0
  have ha := DFunLike.congr_fun hlap0 a
  rw [sub_apply, Finsupp.single_apply, Finsupp.single_eq_same, zero_apply] at ha
  simp [hab] at ha

/-- Symmetry of diagonal effective resistance: `g_{a, b}(a) = g_{b, a}(b)`. -/
theorem twoPointGreen_symm (a b : G.Point) :
    G.twoPointGreen a b a = G.twoPointGreen b a b := by
  have h1 := paDirichletBilinear_twoPointGreen_left a b (isPiecewiseAffine_twoPointGreen b a)
  have h2 := paDirichletBilinear_twoPointGreen_left b a (isPiecewiseAffine_twoPointGreen a b)
  rw [twoPointGreen_self_right, zero_sub, paDirichletBilinear_comm] at h1
  rw [twoPointGreen_self_right, zero_sub] at h2; linarith

end ConnectedTwoPointGreen

end TwoPointGreen

/-! ### 6. Concrete Evaluations and Non-Vacuity Witnesses on `segmentGraph` and `trivialTree` -/

section ConcreteWitnesses

/-- On `segmentGraph L hL`, `Δ(segmentCoord) = δ_{false} - δ_{true}`. -/
theorem paLaplacian_segmentCoord (L : ℝ) (hL : 0 < L) :
    (segmentGraph L hL).paLaplacian (segmentCoord L hL) =
      Finsupp.single (.vertex false) 1 - Finsupp.single (.vertex true) 1 := by
  classical
  have haff : ∀ s ∈ Set.Icc 0 ((segmentGraph L hL).edgeLen ()),
      segmentCoord L hL ((segmentGraph L hL).edgeMap () s) = 1 * s + 0 := fun s hs ↦ by
    rw [segmentCoord_edgeMap L hL hs]; ring
  ext x; rw [paLaplacian_apply (isPiecewiseAffine_segmentCoord L hL)]
  cases x with
  | ray r _ => exact r.elim
  | edge e t =>
    cases e
    rw [paLaplacianCoeff_edge,
      rightSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl t.property.1.le t.property.2 haff,
      leftSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl t.property.1 t.property.2.le haff, sub_self,
      sub_apply, Finsupp.single_apply, Finsupp.single_apply]; simp
  | vertex b =>
    let : Fintype ((segmentGraph L hL).IncidHalfEdge b) := Fintype.ofFinite _
    cases b with
    | false =>
      have huniq : (Finset.univ : Finset ((segmentGraph L hL).IncidHalfEdge false)) =
          {.outEdge () (segmentGraph_src L hL ())} := by
        ext h; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        cases h with
        | outEdge e _ => cases e; rfl | inEdge _ he => cases he | ray r _ => exact r.elim
      rw [paLaplacianCoeff_vertex_fintype, huniq, Finset.sum_singleton, paOutgoingSlope_outEdge,
        rightSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl le_rfl ((segmentGraph L hL).edgeLen_pos ())
          haff,
        sub_apply, Finsupp.single_eq_same, Finsupp.single_apply]; simp
    | true =>
      have huniq : (Finset.univ : Finset ((segmentGraph L hL).IncidHalfEdge true)) =
          {.inEdge () (segmentGraph_tgt L hL ())} := by
        ext h; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        cases h with
        | outEdge _ he => cases he | inEdge e _ => cases e; rfl | ray r _ => exact r.elim
      rw [paLaplacianCoeff_vertex_fintype, huniq, Finset.sum_singleton, paOutgoingSlope_inEdge,
        leftSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl ((segmentGraph L hL).edgeLen_pos ()) le_rfl
          haff,
        sub_apply, Finsupp.single_apply, Finsupp.single_eq_same]; simp

/-- Concrete evaluation of `twoPointGreen` between the endpoints of `segmentGraph L hL`:
`g_{false, true}(x) = L - segmentCoord x`. -/
theorem twoPointGreen_segmentGraph_false_true (L : ℝ) (hL : 0 < L)
    (x : (segmentGraph L hL).Point) :
    (segmentGraph L hL).twoPointGreen (.vertex false) (.vertex true) x =
      L - segmentCoord L hL x := by
  have : Fact (segmentGraph L hL).IsPreconnected := ⟨isPreconnected_segmentGraph L hL⟩
  have hPA : (segmentGraph L hL).IsPiecewiseAffine (fun y ↦ L - segmentCoord L hL y) :=
    (isPiecewiseAffine_const (segmentGraph L hL) L).sub (isPiecewiseAffine_segmentCoord L hL)
  have hΔ : (segmentGraph L hL).paLaplacian (fun y ↦ L - segmentCoord L hL y) =
      Finsupp.single (.vertex true) 1 - Finsupp.single (.vertex false) 1 := by
    rw [paLaplacian_sub (isPiecewiseAffine_const _ L) (isPiecewiseAffine_segmentCoord L hL),
      paLaplacian_const, zero_sub, paLaplacian_segmentCoord, neg_sub]
  exact (congrFun (twoPointGreen_eq_of_spec hPA hΔ (by simp)) x).symm

/-- Degenerate `BEdge = Empty` witness: on `trivialTree`, every function has zero graph
Laplacian. -/
@[simp] theorem paLaplacian_trivialTree (F : trivialTree.Point → ℝ) :
    trivialTree.paLaplacian F = 0 := by
  ext x
  rw [trivialTree_point_eq_vertex x, paLaplacian_apply ⟨fun e ↦ e.elim, fun r ↦ r.elim⟩,
    paLaplacianCoeff_vertex, zero_apply]
  have : IsEmpty (trivialTree.IncidHalfEdge ()) := ⟨fun h ↦ by
    cases h with | outEdge e _ | inEdge e _ => exact e.elim | ray r _ => exact r.elim⟩
  exact tsum_empty

/-- Degenerate `BEdge = Empty` witness for `exists_paLaplacian_eq_iff` on `trivialTree`. -/
theorem exists_paLaplacian_trivialTree (μ : trivialTree.Point →₀ ℝ) :
    (∃ F : trivialTree.Point → ℝ,
      trivialTree.IsPiecewiseAffine F ∧ trivialTree.paLaplacian F = μ) ↔ μ = 0 := by
  have : Fact trivialTree.IsPreconnected := ⟨isPreconnected_trivialTree⟩
  rw [exists_paLaplacian_eq_iff]
  refine ⟨fun hsum ↦ Finsupp.ext fun x ↦ ?_, fun h0 ↦ by simp [h0]⟩
  rw [trivialTree_point_eq_vertex x, zero_apply]
  by_cases hx : (.vertex () : trivialTree.Point) ∈ μ.support
  · have hsupp : μ.support = {.vertex ()} := by ext y; simp [trivialTree_point_eq_vertex y, hx]
    simpa [Finsupp.sum, hsupp] using hsum
  · exact Finsupp.notMem_support_iff.mp hx

end ConcreteWitnesses

end MetricGraph
