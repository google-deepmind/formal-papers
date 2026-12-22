module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetTrace
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.BoundaryTrace
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Simplicial Sobolev Facet Traces and `L^2`-to-`H^1` Polynomial Inverse Inequality

Simplicial altitude--area--volume identities, shape-regular volume and facet measure bounds,
continuous Sobolev `H^1(T)` facet traces with scaled trace bounds, and the `L^2`-to-`H^1`
simplicial polynomial inverse inequality on `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`), proved
under standard Lean axioms.

## Main declarations

* Measure bounds: `FiniteElement.simplexAltitude_le_diam_closedInterior`,
  `FiniteElement.simplexAltitude_mul_measureReal_simplexFace`,
  `FiniteElement.volume_closedInterior_bounds_of_isShapeRegularSimplex`,
  `FiniteElement.measure_simplexFace_bounds_of_isShapeRegularSimplex`.
* Facet traces: `FiniteElement.simplexOpen`, `FiniteElement.simplexFaceTrace`,
  `FiniteElement.denseRange_restrictL_ofTestFunctionₗ_simplexOpen`,
  `FiniteElement.simplexFaceTrace_ae_eq_of_continuousOn`, `FiniteElement.eq_simplexFaceTrace`,
  `FiniteElement.simplexFaceTrace_eq_zero_of_mem_w1p0Submodule`,
  `FiniteElement.simplexFaceTrace_restrict_eq_of_simplexFace_eq`,
  `FiniteElement.simplexAltitude_mul_norm_simplexFaceTrace_sq_le`,
  `FiniteElement.norm_simplexFaceTrace_sq_le`.
* Inverse inequality: `FiniteElement.exists_simplicial_l2_inverse_ineq`.

## Source correspondence

*
  `FiniteElement.simplexAltitude_le_diam_closedInterior`,
  `FiniteElement.simplexAltitude_mul_measureReal_simplexFace`,
  `FiniteElement.volume_closedInterior_bounds_of_isShapeRegularSimplex`,
  `FiniteElement.measure_simplexFace_bounds_of_isShapeRegularSimplex`.
* `FiniteElement.simplexOpen`,
  `FiniteElement.simplexOpen_def`, `FiniteElement.coe_simplexOpen`,
  `FiniteElement.mem_simplexOpen_iff`, `FiniteElement.simplexFaceTrace`.
*
  `FiniteElement.denseRange_restrictL_ofTestFunctionₗ_simplexOpen`,
  `FiniteElement.simplexFaceTrace_ae_eq_of_continuousOn`, `FiniteElement.eq_simplexFaceTrace`,
  `FiniteElement.simplexFaceTrace_eq_zero_of_mem_w1p0Submodule`,
  `FiniteElement.simplexFaceTrace_restrict_eq_of_simplexFace_eq`,
  `FiniteElement.simplexAltitude_mul_norm_simplexFaceTrace_sq_le`,
  `FiniteElement.norm_simplexFaceTrace_sq_le`.
*
  `FiniteElement.exists_simplicial_l2_inverse_ineq`.

## References

* Petr Vacek, Jan Papež, Zdeněk Strakoš, *A posteriori error estimates based on multilevel
  decompositions with large problems on the coarsest level*, arXiv:2405.06532 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace FiniteElement

open Bornology Filter Function InnerProductSpace MeasureTheory Metric Module
open Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Matrix NNReal RealInnerProductSpace
open scoped Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Simplex Volume and Facet Hausdorff Measure Bounds -/

section MeasureBounds

variable {d : ℕ}

private lemma nontrivial_euc [NeZero d] : Nontrivial Euc[d] :=
  ⟨0, EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ), fun h ↦ by
    simpa using congrArg (fun v : Euc[d] ↦ v.ofLp ⟨0, NeZero.pos d⟩) h⟩

private lemma volume_real_closedBall_euc (x : Euc[d]) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) =
      r ^ d * volume.real (Metric.closedBall (0 : Euc[d]) 1) := by
  rw [Measure.real, Measure.addHaar_closedBall' volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr d), ← Measure.real]

private lemma volume_real_closedBall_unit_pos :
    0 < volume.real (Metric.closedBall (0 : Euc[d]) 1) :=
  ENNReal.toReal_pos ((Metric.measure_ball_pos volume (0 : Euc[d]) zero_lt_one).trans_le
    (measure_mono Metric.ball_subset_closedBall)).ne'
    (isCompact_closedBall (0 : Euc[d]) 1).measure_lt_top.ne

private lemma volume_real_closedInterior_pos [NeZero d] (T : MeshSimplex[d]) :
    0 < volume.real T.closedInterior := by
  have hr := simplexInradius_pos T
  refine lt_of_lt_of_le ?_ (measureReal_mono
    (closedBall_simplexIncenter_subset_closedInterior T)
    (isCompact_closedInterior T).measure_lt_top.ne)
  rw [volume_real_closedBall_euc (simplexIncenter T) hr.le]
  exact mul_pos (pow_pos hr d) volume_real_closedBall_unit_pos

private lemma crFaceBarycenter_mem_simplexFace [NeZero d] (T : MeshSimplex[d])
    (i : Fin (d + 1)) : crFaceBarycenter T i ∈ simplexFace T i := by
  rw [mem_simplexFace_iff, mem_closedInterior_iff_barycentricCoord_nonneg]
  refine ⟨fun j ↦ ?_, (barycentricCoord_apply_crFaceBarycenter T i i).trans (by simp)⟩
  rw [barycentricCoord_apply_crFaceBarycenter]; split_ifs <;> positivity

/-- Every altitude `simplexAltitude T i` is at most `diam(T.closedInterior)`. -/
theorem simplexAltitude_le_diam_closedInterior [NeZero d] (T : MeshSimplex[d])
    (i : Fin (d + 1)) : simplexAltitude T i ≤ Metric.diam T.closedInterior := by
  have hx := crFaceBarycenter_mem_simplexFace T i
  have hid := inner_sub_vertex_simplexOutwardNormal_of_mem_simplexFace T i i hx
  simp only [↓reduceIte] at hid
  refine hid.symm.trans_le ((real_inner_le_norm _ _).trans ?_)
  rw [norm_simplexOutwardNormal, mul_one, ← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem (isBounded_closedInterior T) hx.1
    (T.point_mem_closedInterior i)

/-- **Simplicial altitude--area--volume identity**:
`a_{T,i} * (μHE[d - 1]).real (simplexFace T i) = d * volume.real T.closedInterior`. -/
theorem simplexAltitude_mul_measureReal_simplexFace [NeZero d] (T : MeshSimplex[d])
    (i : Fin (d + 1)) : simplexAltitude T i * (μHE[d - 1]).real (simplexFace T i) =
      (d : ℝ) * volume.real T.closedInterior := by
  have hrad := simplexAltitude_mul_setIntegral_simplexFace_sq_interior T i
    (contDiff_const (c := (1 : ℝ)))
  simp_rw [show ∀ x : Euc[d], fderiv ℝ (fun _ : Euc[d] ↦ (1 : ℝ)) x = 0 from
    fun _ ↦ fderiv_const_apply 1] at hrad
  simp only [one_pow, mul_one, zero_apply, mul_zero, add_zero, setIntegral_const,
    smul_eq_mul] at hrad
  rw [hrad, measureReal_congr (ae_eq_volume_interior_closedInterior T)]; ring

/-- **Two-sided volume bounds on shape-regular simplices** with `(d, σ)`-constants. -/
theorem volume_closedInterior_bounds_of_isShapeRegularSimplex (d : ℕ) [NeZero d] (σ : ℝ) :
    ∃ c_vol > 0, ∃ C_vol > 0, ∀ (T : MeshSimplex[d]), IsShapeRegularSimplex T σ →
      c_vol * Metric.diam T.closedInterior ^ d ≤ volume.real T.closedInterior ∧
        volume.real T.closedInterior ≤ C_vol * Metric.diam T.closedInterior ^ d := by
  let v_ball := volume.real (Metric.closedBall (0 : Euc[d]) 1)
  have hv := volume_real_closedBall_unit_pos (d := d)
  have hσ_pos : 0 < max σ 2 := lt_of_lt_of_le zero_lt_two (le_max_right σ 2)
  refine ⟨v_ball * (max σ 2)⁻¹ ^ d, by positivity, v_ball, hv, fun T hσ ↦ ⟨?_, ?_⟩⟩
  · have hrinv : (max σ 2)⁻¹ * Metric.diam T.closedInterior ≤ simplexInradius T :=
      (inv_mul_le_iff₀ hσ_pos).mpr <| (isShapeRegularSimplex_iff.mp hσ).trans
        (mul_le_mul_of_nonneg_right (le_max_left σ 2) (simplexInradius_pos T).le)
    calc v_ball * (max σ 2)⁻¹ ^ d * Metric.diam T.closedInterior ^ d
        = ((max σ 2)⁻¹ * Metric.diam T.closedInterior) ^ d * v_ball := by ring
      _ ≤ (simplexInradius T) ^ d * v_ball :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hrinv d) hv.le
      _ ≤ volume.real T.closedInterior := by
          rw [← volume_real_closedBall_euc (simplexIncenter T) (simplexInradius_pos T).le]
          exact measureReal_mono (closedBall_simplexIncenter_subset_closedInterior T)
            (isCompact_closedInterior T).measure_lt_top.ne
  · have hsub :
        T.closedInterior ⊆ Metric.closedBall (T.points 0) (Metric.diam T.closedInterior) :=
      fun x hx ↦ Metric.mem_closedBall.mpr
        (Metric.dist_le_diam_of_mem (isBounded_closedInterior T) hx
          (T.point_mem_closedInterior 0))
    refine (measureReal_mono hsub (isCompact_closedBall _ _).measure_lt_top.ne).trans_eq ?_
    rw [volume_real_closedBall_euc (T.points 0) Metric.diam_nonneg, mul_comm]

/-- **Two-sided facet Hausdorff measure bounds on shape-regular simplices**. -/
theorem measure_simplexFace_bounds_of_isShapeRegularSimplex (d : ℕ) [NeZero d] (σ : ℝ) :
    ∃ c_face > 0, ∃ C_face > 0, ∀ (T : MeshSimplex[d]), IsShapeRegularSimplex T σ →
      ∀ i : Fin (d + 1),
        c_face * Metric.diam T.closedInterior ^ (d - 1) ≤ (μHE[d - 1]).real (simplexFace T i) ∧
        (μHE[d - 1]).real (simplexFace T i) ≤
          C_face * Metric.diam T.closedInterior ^ (d - 1) := by
  obtain ⟨c_vol, _, C_vol, _, hvol⟩ := volume_closedInterior_bounds_of_isShapeRegularSimplex d σ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hσ_pos : 0 < max σ 2 := lt_of_lt_of_le zero_lt_two (le_max_right σ 2)
  refine ⟨(d : ℝ) * c_vol, by positivity, max σ 2 * (d : ℝ) * C_vol, by positivity,
    fun T hσ i ↦ ?_⟩
  have hh := diam_closedInterior_pos T
  have hpow : Metric.diam T.closedInterior ^ d =
      Metric.diam T.closedInterior ^ (d - 1) * Metric.diam T.closedInterior := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos d))]
  have hid := simplexAltitude_mul_measureReal_simplexFace T i
  refine ⟨le_of_mul_le_mul_right ?_ hh, le_of_mul_le_mul_left ?_ hh⟩
  · calc (d : ℝ) * c_vol * Metric.diam T.closedInterior ^ (d - 1) * Metric.diam T.closedInterior
        = (d : ℝ) * (c_vol * Metric.diam T.closedInterior ^ d) := by rw [hpow]; ring
      _ ≤ (d : ℝ) * volume.real T.closedInterior :=
          mul_le_mul_of_nonneg_left (hvol T hσ).1 hd_pos.le
      _ ≤ (μHE[d - 1]).real (simplexFace T i) * Metric.diam T.closedInterior := by
          rw [← hid, mul_comm]
          exact mul_le_mul_of_nonneg_left
            (simplexAltitude_le_diam_closedInterior T i) measureReal_nonneg
  · have halt : Metric.diam T.closedInterior ≤ max σ 2 * simplexAltitude T i :=
      (diam_le_mul_simplexAltitude_of_isShapeRegularSimplex hσ i).trans
        (mul_le_mul_of_nonneg_right (le_max_left σ 2) (simplexAltitude_pos T i).le)
    calc Metric.diam T.closedInterior * (μHE[d - 1]).real (simplexFace T i)
        ≤ max σ 2 * (simplexAltitude T i * (μHE[d - 1]).real (simplexFace T i)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right halt measureReal_nonneg
      _ ≤ max σ 2 * ((d : ℝ) * (C_vol * Metric.diam T.closedInterior ^ d)) := by
          rw [hid]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hvol T hσ).2 hd_pos.le) hσ_pos.le
      _ = Metric.diam T.closedInterior *
            (max σ 2 * (d : ℝ) * C_vol * Metric.diam T.closedInterior ^ (d - 1)) := by
          rw [hpow]; ring

end MeasureBounds

/-! ### 2. Continuous Sobolev `H^1(T)` Simplicial Facet Trace and Scaled Trace Inequality -/

section SimplicialTraceH1

variable {d : ℕ}

/-- The open interior of a `d`-simplex `T` bundled as an element of `TopologicalSpace.Opens`. -/
@[expose] def simplexOpen (T : MeshSimplex[d]) : Opens Euc[d] :=
  ⟨interior T.closedInterior, isOpen_interior⟩

theorem simplexOpen_def (T : MeshSimplex[d]) :
    simplexOpen T = ⟨interior T.closedInterior, isOpen_interior⟩ := rfl

@[simp, grind =] theorem coe_simplexOpen (T : MeshSimplex[d]) :
    (simplexOpen T : Set Euc[d]) = interior T.closedInterior := rfl

@[simp, grind =] theorem mem_simplexOpen_iff {T : MeshSimplex[d]} {x : Euc[d]} :
    x ∈ simplexOpen T ↔ x ∈ interior T.closedInterior := Iff.rfl

section WithNeZero

variable [NeZero d]

private lemma simplexOpen_eq_openPolyhedronOpens (T : MeshSimplex[d]) :
    simplexOpen T =
      TauCeti.openPolyhedronOpens (simplexOutwardNormal T) (simplexFacetThreshold T) :=
  Opens.ext (interior_closedInterior_eq_openPolyhedron T)

private lemma isBounded_simplexOpenPolyhedron (T : MeshSimplex[d]) :
    IsBounded (TauCeti.openPolyhedron (simplexOutwardNormal T) (simplexFacetThreshold T)) :=
  interior_closedInterior_eq_openPolyhedron T ▸ isBounded_interior_closedInterior T

/-- Density of smooth compactly supported functions `𝓓(⊤, ℝ)` in `W^{1,2}(simplexOpen T)`. -/
theorem denseRange_restrictL_ofTestFunctionₗ_simplexOpen (T : MeshSimplex[d]) :
    DenseRange fun φ : 𝓓((⊤ : Opens Euc[d]), ℝ) ↦
      TauCeti.W1p.restrictL (le_top : simplexOpen T ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) := by
  let _ : Nontrivial Euc[d] := nontrivial_euc
  have heq := simplexOpen_eq_openPolyhedronOpens T
  have hd := TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_openPolyhedron (p := 2)
    (by norm_num) (isBounded_simplexOpenPolyhedron T)
  have hsurj :
      Function.Surjective (TauCeti.W1p.restrictL (mu := volume) (p := 2) heq.le) := fun u ↦
    ⟨TauCeti.W1p.restrictL heq.symm.le u, by
      rw [TauCeti.W1p.restrictL_restrictL]
      exact TauCeti.W1p.ext (Lp.ext (TauCeti.W1p.value_restrictL_ae (p := 2) le_rfl u))
        (Lp.ext (TauCeti.W1p.gradient_restrictL_ae (p := 2) le_rfl u))⟩
  have hfn : (TauCeti.W1p.restrictL (mu := volume) (p := 2) heq.le) ∘
      (fun φ : 𝓓((⊤ : Opens Euc[d]), ℝ) ↦
        TauCeti.W1p.restrictL le_top (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =
      fun φ : 𝓓((⊤ : Opens Euc[d]), ℝ) ↦
        TauCeti.W1p.restrictL (le_top : simplexOpen T ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) :=
    funext fun φ ↦ TauCeti.W1p.restrictL_restrictL le_top heq.le _
  rw [← hfn]; exact hsurj.denseRange.comp hd (TauCeti.W1p.restrictL heq.le).continuous

private lemma measure_simplexFace_le_polyhedronFacet (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i)) ≤
      (1 : ℝ≥0∞) • ((μHE[finrank ℝ Euc[d] - 1] : Measure Euc[d]).restrict
        (TauCeti.polyhedronFacet (simplexOutwardNormal T) (simplexFacetThreshold T) i)) := by
  rw [one_smul, finrank_euclideanSpace_fin, ← simplexFace_eq_polyhedronFacet T i]

/-- **Continuous Sobolev $H^1(T)$ trace operator** onto `simplexFace T i`. -/
def simplexFaceTrace (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    TauCeti.W1p volume (simplexOpen T) 2 →L[ℝ]
      Lp ℝ 2 ((μHE[d - 1]).restrict (simplexFace T i)) :=
  let _ : Nontrivial Euc[d] := nontrivial_euc
  (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top
    (measure_simplexFace_le_polyhedronFacet T i)).comp <|
    (TauCeti.W1p.polyhedronFacetTrace (p := 2) (by norm_num)
      (isBounded_simplexOpenPolyhedron T) i).comp <|
      TauCeti.W1p.restrictL (simplexOpen_eq_openPolyhedronOpens T).symm.le

/-- **Classical boundary consistency of `simplexFaceTrace`**. -/
theorem simplexFaceTrace_ae_eq_of_continuousOn (T : MeshSimplex[d]) (i : Fin (d + 1))
    {w : TauCeti.W1p volume (simplexOpen T) 2} {f : Euc[d] → ℝ}
    (hf : ContinuousOn f T.closedInterior)
    (hw : TauCeti.W1p.value w =ᵐ[volume.restrict (interior T.closedInterior)] f) :
    simplexFaceTrace T i w =ᵐ[(μHE[d - 1]).restrict (simplexFace T i)] f := by
  let _ : Nontrivial Euc[d] := nontrivial_euc
  have hcl : closure (TauCeti.openPolyhedron (simplexOutwardNormal T)
      (simplexFacetThreshold T)) = T.closedInterior := by
    rw [← interior_closedInterior_eq_openPolyhedron T, closure_interior_closedInterior T]
  have hw' : TauCeti.W1p.value
      (TauCeti.W1p.restrictL (simplexOpen_eq_openPolyhedronOpens T).symm.le w) =ᵐ[
        volume.restrict (TauCeti.openPolyhedron (simplexOutwardNormal T)
          (simplexFacetThreshold T))] f :=
    (TauCeti.W1p.value_restrictL_ae (p := 2)
      (simplexOpen_eq_openPolyhedronOpens T).symm.le w).trans <| by
      simpa [TauCeti.coe_openPolyhedronOpens, ← interior_closedInterior_eq_openPolyhedron T]
        using hw
  have htr := TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) (by norm_num)
    (isBounded_simplexOpenPolyhedron T) i (hcl.symm ▸ hf) hw'
  let tr_w := TauCeti.W1p.polyhedronFacetTrace (p := 2) (by norm_num)
    (isBounded_simplexOpenPolyhedron T) i
    (TauCeti.W1p.restrictL (simplexOpen_eq_openPolyhedronOpens T).symm.le w)
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top
    (measure_simplexFace_le_polyhedronFacet T i) tr_w).trans <| by
    simpa [tr_w, finrank_euclideanSpace_fin, ← simplexFace_eq_polyhedronFacet T i] using htr

/-- **Uniqueness of `simplexFaceTrace`** via test functions `𝓓(⊤, ℝ)`. -/
theorem eq_simplexFaceTrace (T : MeshSimplex[d]) (i : Fin (d + 1))
    (S : TauCeti.W1p volume (simplexOpen T) 2 →L[ℝ]
      Lp ℝ 2 ((μHE[d - 1]).restrict (simplexFace T i)))
    (hS : ∀ φ : 𝓓((⊤ : Opens Euc[d]), ℝ),
      S (TauCeti.W1p.restrictL (le_top : simplexOpen T ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =ᵐ[
            (μHE[d - 1]).restrict (simplexFace T i)] (φ : Euc[d] → ℝ)) :
    S = simplexFaceTrace T i := by
  refine ContinuousLinearMap.ext fun w ↦
    (denseRange_restrictL_ofTestFunctionₗ_simplexOpen T).induction_on w
      (isClosed_eq S.continuous (simplexFaceTrace T i).continuous) fun φ ↦ Lp.ext ?_
  exact (hS φ).trans (simplexFaceTrace_ae_eq_of_continuousOn T i φ.continuous.continuousOn
    (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
      (le_top : simplexOpen T ≤ ⊤) φ)).symm

/-- **Zero boundary facet trace on `w1p0Submodule`**. -/
theorem simplexFaceTrace_eq_zero_of_mem_w1p0Submodule {Ω : Set Euc[d]} (hOpen : IsOpen Ω)
    {T : MeshSimplex[d]} (hsub : interior T.closedInterior ⊆ Ω) {i : Fin (d + 1)}
    (hfr : simplexFace T i ⊆ frontier Ω) {w : TauCeti.W1p volume ⟨Ω, hOpen⟩ 2}
    (hw : w ∈ TauCeti.w1p0Submodule volume ⟨Ω, hOpen⟩ 2) :
    simplexFaceTrace T i
      (TauCeti.W1p.restrictL (Omega := ⟨Ω, hOpen⟩) (U := simplexOpen T) hsub w) = 0 := by
  let L := (simplexFaceTrace T i).comp
    (TauCeti.W1p.restrictL (Omega := ⟨Ω, hOpen⟩) (U := simplexOpen T) hsub)
  change w ∈ LinearMap.ker L.toLinearMap
  refine TauCeti.w1p0Submodule_subset_of_isClosed L.isClosed_ker (fun φ ↦ ?_) hw
  rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    Lp.eq_zero_iff_ae_eq_zero]
  have hval :=
    (TauCeti.W1p.value_restrictL_ae (p := 2) (Omega := ⟨Ω, hOpen⟩) (U := simplexOpen T)
      hsub (TauCeti.W1p.ofTestFunctionₗ volume ⟨Ω, hOpen⟩ 2 φ)).trans
      (ae_restrict_of_ae_restrict_of_subset hsub (TauCeti.W1p.value_ofTestFunctionₗ_ae φ))
  refine (simplexFaceTrace_ae_eq_of_continuousOn T i φ.continuous.continuousOn hval).trans ?_
  filter_upwards [ae_restrict_mem (measurableSet_simplexFace T i)] with x hx
  exact image_eq_zero_of_notMem_tsupport fun hs ↦
    (hOpen.frontier_eq ▸ hfr hx).2 (φ.tsupport_subset hs)

private lemma simplexFaceTrace_contDiffSMul_ae (T : MeshSimplex[d]) (i : Fin (d + 1))
    {ψ : Euc[d] → ℝ} (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ simplexOpen T, |ψ x| ≤ M) (hgM : ∀ x ∈ simplexOpen T, ‖∇ ψ x‖ ≤ M)
    (u : TauCeti.W1p volume (simplexOpen T) 2) :
    simplexFaceTrace T i (TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgM u) =ᵐ[
      (μHE[d - 1]).restrict (simplexFace T i)] fun x ↦ ψ x * simplexFaceTrace T i u x := by
  let μF := (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i)
  have hB : MemLp ψ ∞ μF := memLp_top_of_bound hψ.continuous.aestronglyMeasurable M <|
    (ae_restrict_mem (measurableSet_simplexFace T i)).mono fun x hx ↦
      closure_minimal (fun y hy ↦ (Real.norm_eq_abs _).trans_le (hψM y hy))
        (isClosed_le hψ.continuous.norm continuous_const)
        ((closure_interior_closedInterior T).symm ▸ hx.1)
  let Mult : Lp ℝ 2 μF →L[ℝ] Lp ℝ 2 μF :=
    (ContinuousLinearMap.lsmul ℝ ℝ).holderL μF ∞ 2 2 (hB.toLp ψ)
  have hMult : ∀ f : Lp ℝ 2 μF, Mult f =ᵐ[μF] fun x ↦ ψ x * f x := fun f ↦ by
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) (hB.toLp ψ) f,
      hB.coeFn_toLp] with x hx hψx
    simpa only [Mult, ContinuousLinearMap.holderL_apply_apply, hψx,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hx
  have heq : simplexFaceTrace T i (TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgM u) =
      Mult (simplexFaceTrace T i u) := by
    refine (denseRange_restrictL_ofTestFunctionₗ_simplexOpen T).induction_on u
      (isClosed_eq ?_ (Mult.continuous.comp (simplexFaceTrace T i).continuous))
      fun φ ↦ Lp.ext ?_
    · exact ((simplexFaceTrace T i).continuous.comp
        (TauCeti.W1p.contDiffSMulL ψ hψ hM hψM hgM).continuous).congr fun v ↦
          congrArg _ (TauCeti.W1p.contDiffSMulL_apply hψ hM hψM hgM v)
    · set wφ := TauCeti.W1p.restrictL (le_top : simplexOpen T ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
      have hval := TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
        (le_top : simplexOpen T ≤ ⊤) φ
      have htr_φ := simplexFaceTrace_ae_eq_of_continuousOn T i φ.continuous.continuousOn hval
      have hval_ψφ : TauCeti.W1p.value (TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgM wφ) =ᵐ[
          volume.restrict (interior T.closedInterior)] fun x ↦ ψ x * (φ : Euc[d] → ℝ) x := by
        filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hψ hM hψM hgM wφ, hval] with x h1 h2
        rw [h1, h2, smul_eq_mul]
      exact (simplexFaceTrace_ae_eq_of_continuousOn T i
        (hψ.continuous.mul φ.continuous).continuousOn hval_ψφ).trans
        ((hMult _).trans (EventuallyEq.rfl.mul htr_φ)).symm
  exact (EventuallyEq.of_eq
    (congrArg (fun f : Lp ℝ 2 μF ↦ (f : Euc[d] → ℝ)) heq)).trans (hMult _)

omit [NeZero d] in
private lemma restrictL_contDiffSMul_simplexOpen {Ω : Opens Euc[d]} {T : MeshSimplex[d]}
    (hsub : simplexOpen T ≤ Ω) {ψ : Euc[d] → ℝ} (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (w : TauCeti.W1p volume Ω 2) :
    TauCeti.W1p.restrictL hsub (TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgM w) =
      TauCeti.W1p.contDiffSMul ψ hψ hM (fun x hx ↦ hψM x (hsub hx))
        (fun x hx ↦ hgM x (hsub hx)) (TauCeti.W1p.restrictL hsub w) := by
  refine TauCeti.W1p.ext (Lp.ext ?_) (Lp.ext ?_)
  · filter_upwards [TauCeti.W1p.value_restrictL_ae (p := 2) hsub
        (TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgM w),
      ae_restrict_of_ae_restrict_of_subset hsub
        (TauCeti.W1p.value_contDiffSMul_ae hψ hM hψM hgM w),
      TauCeti.W1p.value_restrictL_ae (p := 2) hsub w,
      TauCeti.W1p.value_contDiffSMul_ae hψ hM (fun x hx ↦ hψM x (hsub hx))
        (fun x hx ↦ hgM x (hsub hx)) (TauCeti.W1p.restrictL hsub w)] with x h1 h2 h3 h4
    rw [h1, h2, h4, h3]
  · filter_upwards [TauCeti.W1p.gradient_restrictL_ae (p := 2) hsub
        (TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgM w),
      ae_restrict_of_ae_restrict_of_subset hsub
        (TauCeti.W1p.gradient_contDiffSMul_ae hψ hM hψM hgM w),
      TauCeti.W1p.value_restrictL_ae (p := 2) hsub w,
      TauCeti.W1p.gradient_restrictL_ae (p := 2) hsub w,
      TauCeti.W1p.gradient_contDiffSMul_ae hψ hM (fun x hx ↦ hψM x (hsub hx))
        (fun x hx ↦ hgM x (hsub hx)) (TauCeti.W1p.restrictL hsub w)] with x h1 h2 hv hg h4
    rw [h1, h2, h4, hv, hg]

private lemma simplexFaceTrace_restrict_eq_of_mem_w1p0Submodule {Ω : Opens Euc[d]}
    {T₁ T₂ : MeshSimplex[d]} (hsub₁ : simplexOpen T₁ ≤ Ω) (hsub₂ : simplexOpen T₂ ≤ Ω)
    {i₁ i₂ : Fin (d + 1)} (hface : simplexFace T₁ i₁ = simplexFace T₂ i₂)
    {u : TauCeti.W1p volume Ω 2} (hu : u ∈ TauCeti.w1p0Submodule volume Ω 2) :
    (simplexFaceTrace T₁ i₁ (TauCeti.W1p.restrictL hsub₁ u) : Euc[d] → ℝ) =ᵐ[
      (μHE[d - 1]).restrict (simplexFace T₁ i₁)]
      (simplexFaceTrace T₂ i₂ (TauCeti.W1p.restrictL hsub₂ u) : Euc[d] → ℝ) := by
  have hμ21 : ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T₁ i₁)) ≤
      (1 : ℝ≥0∞) • ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T₂ i₂)) := by
    rw [one_smul, hface]
  let D := (simplexFaceTrace T₁ i₁).comp (TauCeti.W1p.restrictL hsub₁) -
    (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ21).comp
      ((simplexFaceTrace T₂ i₂).comp (TauCeti.W1p.restrictL hsub₂))
  have hker : u ∈ LinearMap.ker D.toLinearMap := by
    refine TauCeti.w1p0Submodule_subset_of_isClosed D.isClosed_ker (fun φ ↦ ?_) hu
    have htr : ∀ (T : MeshSimplex[d]) (hsub : simplexOpen T ≤ Ω) (i : Fin (d + 1)),
        ((simplexFaceTrace T i).comp (TauCeti.W1p.restrictL hsub)
          (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) : Euc[d] → ℝ) =ᵐ[
            (μHE[d - 1]).restrict (simplexFace T i)] (φ : Euc[d] → ℝ) := fun T hsub i ↦
      simplexFaceTrace_ae_eq_of_continuousOn T i φ.continuous.continuousOn
        ((TauCeti.W1p.value_restrictL_ae (p := 2) hsub _).trans
          (ae_restrict_of_ae_restrict_of_subset hsub (TauCeti.W1p.value_ofTestFunctionₗ_ae φ)))
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact sub_eq_zero.mpr <| Lp.ext <| (htr T₁ hsub₁ i₁).trans
      ((Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ21 _).trans
        (by simpa [← hface] using htr T₂ hsub₂ i₂)).symm
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, sub_eq_zero] at hker
  exact (EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : Euc[d] → ℝ)) hker)).trans
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ21 _)

/-- **Interior-facet trace continuity across a conforming mesh** without global Lipschitz
assumptions on `Ω`. -/
theorem simplexFaceTrace_restrict_eq_of_simplexFace_eq
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {T₁ T₂ : MeshSimplex[d]}
    (hT₁ : T₁ ∈ mesh) (hT₂ : T₂ ∈ mesh) {i₁ i₂ : Fin (d + 1)}
    (hface : simplexFace T₁ i₁ = simplexFace T₂ i₂)
    (w : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) :
    (simplexFaceTrace T₁ i₁ (TauCeti.W1p.restrictL (Omega := ⟨Ω, hmesh.isOpen⟩)
        (U := simplexOpen T₁) (hmesh.interior_subset hT₁) w) : Euc[d] → ℝ) =ᵐ[
          (μHE[d - 1]).restrict (simplexFace T₁ i₁)]
      (simplexFaceTrace T₂ i₂ (TauCeti.W1p.restrictL (Omega := ⟨Ω, hmesh.isOpen⟩)
        (U := simplexOpen T₂) (hmesh.interior_subset hT₂) w) : Euc[d] → ℝ) := by
  by_cases hpair : (T₁, i₁) = (T₂, i₂)
  · cases hpair; exact EventuallyEq.rfl
  · have hnfr : ¬ simplexFace T₁ i₁ ⊆ frontier Ω := fun hfr ↦ by
      have h0 := hmesh.aeDisjoint_boundaryMeshFacets
        ((mem_boundaryMeshFacets_iff (p := (T₁, i₁))).mpr ⟨hT₁, hfr⟩)
        ((mem_boundaryMeshFacets_iff (p := (T₂, i₂))).mpr ⟨hT₂, hface ▸ hfr⟩) hpair
      rw [← hface, Set.inter_self] at h0
      exact (euclideanHausdorffMeasure_simplexFace_pos T₁ i₁).ne' h0
    have hopen_sub : openSimplexFace T₁ i₁ ⊆ Ω :=
      ((hmesh.facet_dichotomy hT₁ i₁).resolve_left hnfr).1
    let Ωo : Opens Euc[d] := ⟨Ω, hmesh.isOpen⟩
    have hsub₁ : simplexOpen T₁ ≤ Ωo := hmesh.interior_subset hT₁
    have hsub₂ : simplexOpen T₂ ≤ Ωo := hmesh.interior_subset hT₂
    let K : ℕ → Set Euc[d] := fun n ↦ simplexFace T₁ i₁ ∩
      {x | ∀ j : Fin (d + 1), j ≠ i₁ → ((n : ℝ) + 1)⁻¹ ≤ barycentricCoord T₁ j x}
    have hK_eq : ∀ n : ℕ, ∀ᵐ x ∂μHE[d - 1], x ∈ K n →
        simplexFaceTrace T₁ i₁ (TauCeti.W1p.restrictL hsub₁ w) x =
          simplexFaceTrace T₂ i₂ (TauCeti.W1p.restrictL hsub₂ w) x := fun n ↦ by
      have hKn_closed : IsClosed (K n) := (isClosed_simplexFace T₁ i₁).inter <| by
        simpa only [Set.ofPred_forall] using isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
          isClosed_le continuous_const
            (AffineMap.continuous_of_finiteDimensional (barycentricCoord T₁ j))
      have hKn_comp :=
        (isCompact_simplexFace T₁ i₁).of_isClosed_subset hKn_closed inter_subset_left
      have hKn_sub : K n ⊆ Ω := fun x ⟨hxF, hxb⟩ ↦ hopen_sub <|
        mem_openSimplexFace_iff.mpr ⟨(mem_simplexFace_iff.mp hxF).2, fun j hj ↦
          lt_of_lt_of_le (by positivity) (hxb j hj)⟩
      obtain ⟨ψ, hψ, _, hψ_one, hcpt, htsupp⟩ :=
        hKn_comp.exists_contDiff_cutoff hmesh.isOpen hKn_sub
      obtain ⟨M₁, hM₁⟩ :=
        hmesh.isCompact_closure.exists_bound_of_continuousOn hψ.continuous.continuousOn
      have hg_cont : Continuous (fun x ↦ ∇ ψ x) :=
        (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
          ((hψ.of_le (by simp)).continuous_fderiv one_ne_zero)
      obtain ⟨M₂, hM₂⟩ :=
        hmesh.isCompact_closure.exists_bound_of_continuousOn hg_cont.continuousOn
      let M := max (max M₁ M₂) 0; have hM0 : 0 ≤ M := le_max_right _ _
      have hψM : ∀ x ∈ Ωo, |ψ x| ≤ M := fun x hx ↦ (Real.norm_eq_abs _).symm.trans_le <|
        (hM₁ x (subset_closure hx)).trans ((le_max_left M₁ M₂).trans (le_max_left _ 0))
      have hgM : ∀ x ∈ Ωo, ‖∇ ψ x‖ ≤ M := fun x hx ↦
        (hM₂ x (subset_closure hx)).trans ((le_max_right M₁ M₂).trans (le_max_left _ 0))
      have huψ_mem := TauCeti.W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (p := 2)
        (by norm_num) hψ hM0 hψM hgM hcpt htsupp w
      have htr1 := (congrArg (simplexFaceTrace T₁ i₁)
        (restrictL_contDiffSMul_simplexOpen hsub₁ hψ hM0 hψM hgM w)).symm ▸
        simplexFaceTrace_contDiffSMul_ae T₁ i₁ hψ hM0 _ _ (TauCeti.W1p.restrictL hsub₁ w)
      have htr2 : simplexFaceTrace T₂ i₂
            (TauCeti.W1p.restrictL hsub₂ (TauCeti.W1p.contDiffSMul ψ hψ hM0 hψM hgM w)) =ᵐ[
              (μHE[d - 1]).restrict (simplexFace T₁ i₁)]
          fun x ↦ ψ x * simplexFaceTrace T₂ i₂ (TauCeti.W1p.restrictL hsub₂ w) x := by
        rw [restrictL_contDiffSMul_simplexOpen hsub₂ hψ hM0 hψM hgM w]
        simpa [← hface] using simplexFaceTrace_contDiffSMul_ae T₂ i₂ hψ hM0
          (fun x hx ↦ hψM x (hsub₂ hx)) (fun x hx ↦ hgM x (hsub₂ hx))
          (TauCeti.W1p.restrictL hsub₂ w)
      have hw0 := simplexFaceTrace_restrict_eq_of_mem_w1p0Submodule hsub₁ hsub₂ hface huψ_mem
      filter_upwards [(ae_restrict_iff' (measurableSet_simplexFace T₁ i₁)).mp
        ((htr1.symm.trans hw0).trans htr2)] with x hx hxK
      simpa [show ψ x = 1 from interior_subset (hψ_one hxK)] using hx hxK.1
    rw [EventuallyEq, ae_restrict_iff' (measurableSet_simplexFace T₁ i₁)]
    filter_upwards [ae_all_iff.mpr hK_eq, compl_mem_ae_iff.mpr
      (euclideanHausdorffMeasure_simplexFace_diff_openSimplexFace_eq_zero T₁ i₁)]
      with x hxall hxdiff hxF
    have hpos := (mem_openSimplexFace_iff.mp (by_contra fun hno ↦ hxdiff ⟨hxF, hno⟩)).2
    have hne_er : (Finset.univ.erase i₁ : Finset (Fin (d + 1))).Nonempty :=
      ⟨if (0 : Fin (d + 1)) = i₁ then 1 else 0, Finset.mem_erase.mpr
        ⟨by split_ifs with h0 <;> [exact h0 ▸ one_ne_zero; exact h0], Finset.mem_univ _⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ((Finset.lt_inf'_iff hne_er).mpr fun j hj ↦
      hpos j (Finset.mem_erase.mp hj).1)
    exact hxall n ⟨hxF, fun j hj ↦ (one_div ((n : ℝ) + 1) ▸ hn.le).trans
      (Finset.inf'_le (fun k ↦ barycentricCoord T₁ k x)
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))⟩

/-- **Altitude-weighted $H^1(T)$ simplicial trace inequality**. -/
theorem simplexAltitude_mul_norm_simplexFaceTrace_sq_le (T : MeshSimplex[d]) (i : Fin (d + 1))
    (w : TauCeti.W1p volume (simplexOpen T) 2) :
    simplexAltitude T i * ‖simplexFaceTrace T i w‖ ^ 2 ≤
      ((d : ℝ) + 1) * ‖TauCeti.W1p.value w‖ ^ 2 +
        Metric.diam T.closedInterior ^ 2 * ‖TauCeti.W1p.gradient w‖ ^ 2 := by
  have hlhs : Continuous fun u : TauCeti.W1p volume (simplexOpen T) 2 ↦
      simplexAltitude T i * ‖simplexFaceTrace T i u‖ ^ 2 :=
    continuous_const.mul (((simplexFaceTrace T i).continuous.norm).pow 2)
  have hrhs : Continuous fun u : TauCeti.W1p volume (simplexOpen T) 2 ↦
      ((d : ℝ) + 1) * ‖TauCeti.W1p.value u‖ ^ 2 +
        Metric.diam T.closedInterior ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 :=
    (continuous_const.mul ((TauCeti.W1p.value.continuous.norm).pow 2)).add
      (continuous_const.mul ((TauCeti.W1p.gradient.continuous.norm).pow 2))
  refine (denseRange_restrictL_ofTestFunctionₗ_simplexOpen T).induction_on w
    (isClosed_le hlhs hrhs) fun φ ↦ ?_
  set wφ := TauCeti.W1p.restrictL (le_top : simplexOpen T ≤ ⊤)
    (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hval := TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
    (le_top : simplexOpen T ≤ ⊤) φ
  have hgrad : TauCeti.W1p.gradient wφ =ᵐ[volume.restrict (interior T.closedInterior)]
      ∇ (φ : Euc[d] → ℝ) :=
    (TauCeti.W1p.gradient_restrictL_ae (p := 2) (le_top : simplexOpen T ≤ ⊤) _).trans
      (ae_restrict_of_ae_restrict_of_subset (subset_univ _)
        (TauCeti.W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) φ ▸
          TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ))
  have hnorm_tr : ‖simplexFaceTrace T i wφ‖ ^ 2 =
      ∫ x in simplexFace T i, ((φ : Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1] := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
    filter_upwards [simplexFaceTrace_ae_eq_of_continuousOn T i φ.continuous.continuousOn hval]
      with x hx; rw [hx, Real.norm_eq_abs, sq_abs]
  have hnorm_val : ‖TauCeti.W1p.value wφ‖ ^ 2 =
      ∫ x in interior T.closedInterior, ((φ : Euc[d] → ℝ) x) ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
    exact integral_congr_ae (hval.mono fun x hx ↦ congrArg (· ^ 2) hx)
  have hnorm_grad : ‖TauCeti.W1p.gradient wφ‖ ^ 2 =
      ∫ x in interior T.closedInterior, ‖∇ (φ : Euc[d] → ℝ) x‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    exact integral_congr_ae (hgrad.mono fun x hx ↦ congrArg (‖·‖ ^ 2) hx)
  have hφ_c1 : ContDiff ℝ 1 (φ : Euc[d] → ℝ) := φ.contDiff.of_le (by simp)
  rw [hnorm_tr, hnorm_val, hnorm_grad,
    simplexAltitude_mul_setIntegral_simplexFace_sq_interior T i hφ_c1]
  have hK := isCompact_closedInterior T
  have hint1 : IntegrableOn (fun x ↦ (d : ℝ) * ((φ : Euc[d] → ℝ) x) ^ 2 +
      2 * (φ : Euc[d] → ℝ) x * fderiv ℝ (φ : Euc[d] → ℝ) x (x - T.points i))
      (interior T.closedInterior) volume :=
    (((continuous_const.mul (hφ_c1.continuous.pow 2)).add
      ((continuous_const.mul hφ_c1.continuous).mul
        ((hφ_c1.continuous_fderiv one_ne_zero).clm_apply
          (continuous_id.sub continuous_const)))).continuousOn.integrableOn_compact
      hK).mono_set interior_subset
  have hint_v :
      IntegrableOn (fun x ↦ ((φ : Euc[d] → ℝ) x) ^ 2) (interior T.closedInterior) volume :=
    ((hφ_c1.continuous.pow 2).continuousOn.integrableOn_compact hK).mono_set interior_subset
  have hint_g :
      IntegrableOn (fun x ↦ ‖∇ (φ : Euc[d] → ℝ) x‖ ^ 2) (interior T.closedInterior) volume :=
    ((((InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
      (hφ_c1.continuous_fderiv one_ne_zero)).norm.pow 2).continuousOn.integrableOn_compact
      hK).mono_set interior_subset
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint_v.const_mul _) (hint_g.const_mul _)]
  refine setIntegral_mono_on hint1 ((hint_v.const_mul _).add (hint_g.const_mul _))
    isOpen_interior.measurableSet fun x hx ↦ ?_
  have hdist : ‖x - T.points i‖ ≤ Metric.diam T.closedInterior := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem (isBounded_closedInterior T) (interior_subset hx)
      (T.point_mem_closedInterior i)
  have hcs : |fderiv ℝ (φ : Euc[d] → ℝ) x (x - T.points i)| ≤
      Metric.diam T.closedInterior * ‖∇ (φ : Euc[d] → ℝ) x‖ := by
    rw [← inner_gradient_left]
    exact (abs_real_inner_le_norm _ _).trans <| by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hdist (norm_nonneg _)
  have habs_prod : |2 * (φ : Euc[d] → ℝ) x * fderiv ℝ (φ : Euc[d] → ℝ) x (x - T.points i)| =
      2 * |(φ : Euc[d] → ℝ) x| * |fderiv ℝ (φ : Euc[d] → ℝ) x (x - T.points i)| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
  nlinarith [sq_nonneg
      (|(φ : Euc[d] → ℝ) x| - Metric.diam T.closedInterior * ‖∇ (φ : Euc[d] → ℝ) x‖),
    sq_abs ((φ : Euc[d] → ℝ) x), habs_prod,
    le_abs_self (2 * (φ : Euc[d] → ℝ) x * fderiv ℝ (φ : Euc[d] → ℝ) x (x - T.points i)),
    mul_le_mul_of_nonneg_left hcs
      (mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (abs_nonneg ((φ : Euc[d] → ℝ) x)))]

/-- **Scaled $H^1(T)$ simplicial facet trace inequality** under `σ`-shape regularity. -/
theorem norm_simplexFaceTrace_sq_le {T : MeshSimplex[d]} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ) (i : Fin (d + 1))
    (w : TauCeti.W1p volume (simplexOpen T) 2) :
    ‖simplexFaceTrace T i w‖ ^ 2 ≤
      max σ 2 * (((d : ℝ) + 1) * (Metric.diam T.closedInterior)⁻¹ * ‖TauCeti.W1p.value w‖ ^ 2 +
        Metric.diam T.closedInterior * ‖TauCeti.W1p.gradient w‖ ^ 2) := by
  have ha := simplexAltitude_pos T i; have hh := diam_closedInterior_pos T
  have hainv : (simplexAltitude T i)⁻¹ ≤ max σ 2 * (Metric.diam T.closedInterior)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ ha]
    have halt := (diam_le_mul_simplexAltitude_of_isShapeRegularSimplex hσ i).trans
      (mul_le_mul_of_nonneg_right (le_max_left σ 2) ha.le)
    calc 1 = (Metric.diam T.closedInterior)⁻¹ * Metric.diam T.closedInterior :=
          (inv_mul_cancel₀ hh.ne').symm
      _ ≤ (Metric.diam T.closedInterior)⁻¹ * (max σ 2 * simplexAltitude T i) :=
          mul_le_mul_of_nonneg_left halt (inv_nonneg.mpr hh.le)
      _ = max σ 2 * (Metric.diam T.closedInterior)⁻¹ * simplexAltitude T i := by ring
  have hbase := simplexAltitude_mul_norm_simplexFaceTrace_sq_le T i w
  set R := ((d : ℝ) + 1) * ‖TauCeti.W1p.value w‖ ^ 2 +
    Metric.diam T.closedInterior ^ 2 * ‖TauCeti.W1p.gradient w‖ ^ 2
  calc ‖simplexFaceTrace T i w‖ ^ 2
      = (simplexAltitude T i)⁻¹ * (simplexAltitude T i * ‖simplexFaceTrace T i w‖ ^ 2) := by
        rw [inv_mul_cancel_left₀ ha.ne']
    _ ≤ (max σ 2 * (Metric.diam T.closedInterior)⁻¹) * R :=
        (mul_le_mul_of_nonneg_left hbase (inv_nonneg.mpr ha.le)).trans
          (mul_le_mul_of_nonneg_right hainv (by positivity))
    _ = max σ 2 * (((d : ℝ) + 1) * (Metric.diam T.closedInterior)⁻¹ *
          ‖TauCeti.W1p.value w‖ ^ 2 +
          Metric.diam T.closedInterior * ‖TauCeti.W1p.gradient w‖ ^ 2) := by
        dsimp only [R]; field_simp [hh.ne']

end WithNeZero

end SimplicialTraceH1

/-! ### 3. `L^2`-to-`H^1` Simplicial Polynomial Inverse Inequality -/

section SimplicialInverseInequality

variable {d : ℕ}

private lemma mul_mem_polyFunSubmodule {k₁ k₂ : ℕ} {p q : Euc[d] → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Euc[d] k₁)
    (hq : q ∈ Module.polyFunSubmodule Euc[d] k₂) :
    (fun x ↦ p x * q x) ∈ Module.polyFunSubmodule Euc[d] (k₁ + k₂) := by
  obtain ⟨r₁, hr₁, hpr₁⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp
  obtain ⟨r₂, hr₂, hqr₂⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hq
  rw [MvPolynomial.mem_restrictTotalDegree] at hr₁ hr₂
  exact Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨r₁ * r₂,
    by rw [MvPolynomial.mem_restrictTotalDegree]
       exact (MvPolynomial.totalDegree_mul r₁ r₂).trans (Nat.add_le_add hr₁ hr₂),
    fun x ↦ by simp [hpr₁ x, hqr₂ x]⟩

private lemma norm_simplexChart_symm_le [NeZero d] (T : MeshSimplex[d]) :
    ‖(simplexChart T).toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear‖ ≤
      Metric.diam (refSimplex d).closedInterior * (simplexInradius T)⁻¹ := by
  let A := simplexChart T
  let B_inv := A.toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear
  have hr := simplexInradius_pos T
  refine ContinuousLinearMap.opNorm_le_bound B_inv (by positivity) fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u := (‖v‖)⁻¹ • v; let x₀ := simplexIncenter T; let x := simplexInradius T • u +ᵥ x₀
    have hnu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_cancel₀ hnv.ne']
    have hx_ball : x ∈ Metric.closedBall x₀ (simplexInradius T) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      change ‖(simplexInradius T • u + x₀) - x₀‖ ≤ simplexInradius T
      rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le, hnu, mul_one]
    obtain ⟨y₀, hy₀, hy₀_eq⟩ : x₀ ∈ A '' (refSimplex d).closedInterior :=
      image_closedInterior_simplexChart T ▸ simplexIncenter_mem_closedInterior T
    obtain ⟨y, hy, hy_eq⟩ : x ∈ A '' (refSimplex d).closedInterior :=
      image_closedInterior_simplexChart T ▸
        closedBall_simplexIncenter_subset_closedInterior T hx_ball
    have hdiff : A.symm x - A.symm x₀ = (simplexInradius T * (‖v‖)⁻¹) • B_inv v := by
      have hm := A.symm.map_vadd x₀ (simplexInradius T • u)
      change A.symm x = A.symm.linear (simplexInradius T • u) +ᵥ A.symm x₀ at hm
      rw [hm, vadd_eq_add, add_sub_cancel_right]
      change B_inv (simplexInradius T • (‖v‖)⁻¹ • v) = _; rw [map_smul, map_smul, smul_smul]
    have hdist : ‖A.symm x - A.symm x₀‖ ≤ Metric.diam (refSimplex d).closedInterior := by
      have hx_mem : A.symm x ∈ (refSimplex d).closedInterior := by
        rw [← hy_eq, A.symm_apply_apply]; exact hy
      have hx₀_mem : A.symm x₀ ∈ (refSimplex d).closedInterior := by
        rw [← hy₀_eq, A.symm_apply_apply]; exact hy₀
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem (isBounded_closedInterior (refSimplex d)) hx_mem hx₀_mem
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)] at hdist
    calc ‖B_inv v‖ = (simplexInradius T)⁻¹ * ‖v‖ * (simplexInradius T * (‖v‖)⁻¹ * ‖B_inv v‖) :=
          by field_simp [hr.ne', hnv.ne']
      _ ≤ (simplexInradius T)⁻¹ * ‖v‖ * Metric.diam (refSimplex d).closedInterior :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = Metric.diam (refSimplex d).closedInterior * (simplexInradius T)⁻¹ * ‖v‖ := by ring

/-- **$L^2$-to-$H^1$ simplicial polynomial inverse inequality** on `σ`-shape-regular simplices.
-/
theorem exists_simplicial_l2_inverse_ineq (d : ℕ) [NeZero d] (k : ℕ) (σ : ℝ) :
    ∃ C_inv > 0, ∀ (T : MeshSimplex[d]), IsShapeRegularSimplex T σ →
      ∀ p ∈ Module.polyFunSubmodule Euc[d] k,
        ∫ x in T.closedInterior, ‖gradient p x‖ ^ 2 ≤
          (C_inv * (Metric.diam T.closedInterior)⁻¹) ^ 2 *
            ∫ x in T.closedInterior, (p x) ^ 2 := by
  let KHat := (refSimplex d).closedInterior
  have hK_comp := isCompact_closedInterior (refSimplex d)
  have hK_int := nonempty_interior_closedInterior (refSimplex d)
  obtain ⟨C_ref, _, hC_ref⟩ :=
    exists_fderiv_norm_le_supNormOn_polyFunSubmodule_affine (E := Euc[d]) k hK_comp hK_int
  obtain ⟨C_L1, _, hC_L1⟩ := exists_supNormOn_le_integral_abs_polyFunSubmodule_affine
    (E := Euc[d]) volume (2 * k) (isClosed_closedInterior _).measurableSet hK_comp hK_int
  have hσ_pos : 0 < max σ 2 := lt_of_lt_of_le zero_lt_two (le_max_right σ 2)
  let C_sq := (C_ref + 1) ^ 2 * (C_L1 + 1) * (Metric.diam KHat * max σ 2) ^ 2
  have hCsq_pos : 0 < C_sq := by
    have hD := diam_closedInterior_pos (refSimplex d); dsimp [C_sq]; positivity
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.mpr hCsq_pos, fun T hσ p hp ↦ ?_⟩
  let A := simplexChart T; have hA_img := image_closedInterior_simplexChart T
  have hp2 : (fun x ↦ (p x) ^ 2) ∈ Module.polyFunSubmodule Euc[d] (2 * k) := by
    simpa [Nat.two_mul, sq] using mul_mem_polyFunSubmodule hp hp
  have hvol_pos := volume_real_closedInterior_pos T
  set M_p := (C_L1 + 1) * (volume.real T.closedInterior)⁻¹ * ∫ x in T.closedInterior, (p x) ^ 2
  have hMp_nn : 0 ≤ M_p := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsup_sq : supNormOn T.closedInterior p ^ 2 ≤ M_p := by
    refine (pow_le_pow_left₀ (supNormOn_nonneg p) (supNormOn_le_of_forall
      ⟨T.points 0, T.point_mem_closedInterior 0⟩ fun y hy ↦ ?_) 2).trans_eq
      (Real.sq_sqrt hMp_nn)
    have hy2 := hC_L1 A (fun x ↦ (p x) ^ 2) hp2 0 y (hA_img.symm ▸ hy)
    have heq_abs : (fun x ↦ |(p x) ^ 2 - 0|) = fun x ↦ (p x) ^ 2 :=
      funext fun x ↦ by rw [sub_zero, abs_of_nonneg (sq_nonneg (p x))]
    rw [hA_img, sub_zero, abs_of_nonneg (sq_nonneg (p y)), heq_abs] at hy2
    exact (Real.le_sqrt (abs_nonneg _) hMp_nn).mpr <| (sq_abs (p y)).trans_le <| hy2.trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
        (inv_nonneg.mpr hvol_pos.le)) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hrinv : (simplexInradius T)⁻¹ ≤ max σ 2 * (Metric.diam T.closedInterior)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ (simplexInradius_pos T)]
    have hd := (isShapeRegularSimplex_iff.mp hσ).trans
      (mul_le_mul_of_nonneg_right (le_max_left σ 2) (simplexInradius_pos T).le)
    calc 1 = (Metric.diam T.closedInterior)⁻¹ * Metric.diam T.closedInterior :=
          (inv_mul_cancel₀ (diam_closedInterior_pos T).ne').symm
      _ ≤ (Metric.diam T.closedInterior)⁻¹ * (max σ 2 * simplexInradius T) :=
          mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr (diam_closedInterior_pos T).le)
      _ = max σ 2 * (Metric.diam T.closedInterior)⁻¹ * simplexInradius T := by ring
  have hB_le := (norm_simplexChart_symm_le T).trans <|
    mul_assoc (Metric.diam KHat) (max σ 2) _ ▸
      mul_le_mul_of_nonneg_left hrinv Metric.diam_nonneg
  let K_g := (C_ref + 1) * (Metric.diam KHat * max σ 2 * (Metric.diam T.closedInterior)⁻¹)
  have hpt : ∀ x ∈ T.closedInterior, ‖gradient p x‖ ^ 2 ≤ K_g ^ 2 * M_p := fun x hx ↦ by
    have h1 : ‖gradient p x‖ ≤ K_g * supNormOn T.closedInterior p := by
      rw [gradient, LinearIsometryEquiv.norm_map]
      have hf := hC_ref A p hp x (hA_img.symm ▸ hx); rw [hA_img] at hf
      exact hf.trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) hB_le (norm_nonneg _) (by positivity)) (supNormOn_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans <|
      (mul_pow K_g _ 2).trans_le (mul_le_mul_of_nonneg_left hsup_sq (sq_nonneg _))
  have hg_cont : Continuous (fun x ↦ ‖gradient p x‖ ^ 2) :=
    (((InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).2).norm.pow 2)
  calc ∫ x in T.closedInterior, ‖gradient p x‖ ^ 2
      ≤ ∫ _ in T.closedInterior, (K_g ^ 2 * M_p) :=
        setIntegral_mono_on
          (hg_cont.continuousOn.integrableOn_compact (isCompact_closedInterior T))
          (integrableOn_const (isCompact_closedInterior T).measure_lt_top.ne)
          (isClosed_closedInterior T).measurableSet hpt
    _ = (Real.sqrt C_sq * (Metric.diam T.closedInterior)⁻¹) ^ 2 *
          ∫ x in T.closedInterior, (p x) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, mul_pow (Real.sqrt C_sq), Real.sq_sqrt hCsq_pos.le]
        dsimp [K_g, M_p, C_sq]; field_simp [hvol_pos.ne']

end SimplicialInverseInequality

end FiniteElement

end
