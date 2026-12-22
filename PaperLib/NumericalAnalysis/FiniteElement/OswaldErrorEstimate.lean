module

public import PaperLib.NumericalAnalysis.FiniteElement.OswaldNodalAveraging

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Oswald Nodal Averaging $L^2$ and $H^1$ Error Estimates

This module establishes the local and global $L^2$ and $H^1$ interpolation error estimates for
the conforming Oswald nodal averaging operator `oswaldDirichletAvg` (`OswaldNodalAveraging`) on
shape-regular conforming simplicial meshes in `EuclideanSpace ℝ (Fin d)`, under standard Lean
axioms:

1. **Facet-connected patches**: `FacetStepAt`, `IsFacetConnectedAt`, `patchNodeFacets`, and
   singleton mesh witnesses.
2. **Nodal-to-face-$L^2$ and cell-$H^1$/nodal bounds**: `exists_node_sq_le_face_sq`,
   `exists_poly_l2_h1_le_sum_principalNode_sq`, and facet-to-cell diameter comparability
   `diam_le_mul_diam_simplexFace` (`2 ≤ d`).
3. **Oswald error estimates**: `exists_oswald_local_error_bound_diam` (`d ≥ 1`),
   `exists_oswald_local_error_bound` (`d ≥ 2`, facet-diameter scaling `h_F^{1 - 2j}`), and
   `exists_oswald_global_error_bound` (`d ≥ 2`), all with constants depending only on
   `(d, k, σ)` and independent of mesh size `h` and quasi-uniformity ratio `Q`.
4. **Concrete witness on `refTriangle2D`**: facet-connectivity and local Oswald error witness.
-/

@[expose] public section

noncomputable section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Facet-Connected Node Patches and Nodal-to-Facet Bounds -/

section FacetBounds

variable {d : ℕ}

/-- One-step adjacency in `nodePatch mesh s` across a shared interior facet containing `s`. -/
def FacetStepAt (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d]) (s : Euc[d])
    (T₁ T₂ : MeshSimplex[d]) : Prop :=
  T₁ ∈ mesh ∧ T₂ ∈ mesh ∧ ∃ i₁ i₂ : Fin (d + 1),
    (T₁, i₁) ∈ interiorMeshFacets Ω mesh ∧ simplexFace T₁ i₁ = simplexFace T₂ i₂ ∧
      s ∈ simplexFace T₁ i₁

/-- Local patch facet-connectivity at `s`: any two cells in `nodePatch mesh s` are connected by
a chain of interior-facet neighbors containing `s`. -/
def IsFacetConnectedAt (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d]) (s : Euc[d]) : Prop :=
  ∀ ⦃T₁ T₂⦄, T₁ ∈ nodePatch mesh s → T₂ ∈ nodePatch mesh s →
    Relation.ReflTransGen (FacetStepAt Ω mesh s) T₁ T₂

/-- Singleton meshes satisfy `IsFacetConnectedAt` at every point `s`. -/
theorem isFacetConnectedAt_singleton (T : MeshSimplex[d]) (s : Euc[d]) :
    IsFacetConnectedAt (interior T.closedInterior) {T} s := by
  intro T₁ T₂ h₁ h₂
  rw [Finset.mem_singleton.mp (mem_nodePatch_iff.mp h₁).1,
    Finset.mem_singleton.mp (mem_nodePatch_iff.mp h₂).1]

/-- All facets of `mesh` containing at least one degree-`k` Lagrange node of `T`. -/
def patchNodeFacets (mesh : Finset MeshSimplex[d]) (k : ℕ) (T : MeshSimplex[d]) :
    Finset (MeshSimplex[d] × Fin (d + 1)) :=
  @Finset.filter _ (fun p ↦ ∃ α : MvPolynomial.PrincipalLattice d k,
      T.principalNode α ∈ simplexFace p.1 p.2) (Classical.decPred _) (mesh ×ˢ Finset.univ)

@[simp, grind =]
theorem mem_patchNodeFacets_iff {mesh : Finset MeshSimplex[d]} {k : ℕ} {T : MeshSimplex[d]}
    {p : MeshSimplex[d] × Fin (d + 1)} :
    p ∈ patchNodeFacets mesh k T ↔
      p.1 ∈ mesh ∧ ∃ α : MvPolynomial.PrincipalLattice d k,
        T.principalNode α ∈ simplexFace p.1 p.2 := by
  classical
  simp [patchNodeFacets]

/-- Nodal evaluation squared on a facet is bounded by `C * diam(T)^{1 - d} * ∫_F r^2` under
`IsShapeRegularSimplex T σ`. -/
theorem exists_node_sq_le_face_sq (d k : ℕ) [NeZero d] (σ : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ {T : MeshSimplex[d]}, IsShapeRegularSimplex T σ →
      ∀ (i : Fin (d + 1)) {r : Euc[d] → ℝ}, r ∈ Module.polyFunSubmodule Euc[d] k →
        ∀ {s : Euc[d]}, s ∈ simplexFace T i →
          (r s) ^ 2 ≤ C * (Metric.diam T.closedInterior) ^ (1 - (d : ℤ)) *
            ∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1] := by
  obtain ⟨C_fmax, hCfmax_nn, hCface⟩ := exists_face_eval_sq_le_l2_ref d k σ
  let c_area : ℝ := (d : ℝ) * volume.real (Metric.ball (0 : Euc[d]) 1) / (max σ 1) ^ d
  have hvol_unit : 0 < volume.real (Metric.ball (0 : Euc[d]) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have hc_area_pos : 0 < c_area := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    positivity
  have hc_area : ∀ {T : MeshSimplex[d]}, IsShapeRegularSimplex T σ → ∀ i : Fin (d + 1),
      c_area * (Metric.diam T.closedInterior) ^ (d - 1) ≤
        (μHE[d - 1] : Measure Euc[d]).real (simplexFace T i) := fun hσ i ↦
    hausdorffMeasure_real_simplexFace_ge hσ i
  let F_max_area : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin (d + 1) ↦
    (μHE[d - 1] : Measure Euc[d]).real (simplexFace (refSimplex d) j)
  have hF_area_nn : 0 ≤ F_max_area := le_trans measureReal_nonneg
    (Finset.le_sup' (fun j ↦ (μHE[d - 1] : Measure Euc[d]).real
      (simplexFace (refSimplex d) j)) (Finset.mem_univ 0))
  refine ⟨C_fmax * F_max_area / c_area, by positivity, fun {T} hσ i r hr s hs ↦ ?_⟩
  let u := (simplexChart T).symm s
  have hu_mem : u ∈ (refSimplex d).closedInterior := by
    have hs_cl : s ∈ T.closedInterior := hs.1
    rw [← image_closedInterior_simplexChart T] at hs_cl
    obtain ⟨u', hu', hu's⟩ := hs_cl
    rw [← (simplexChart T).symm_apply_apply u', hu's] at hu'
    exact hu'
  have hproj : (simplexChart T).symm (faceHyperplaneProj T i (simplexChart T u)) = u := by
    have hf_eq : faceHyperplaneProj T i (simplexChart T u) = s := by
      rw [(simplexChart T).apply_symm_apply s]
      exact faceHyperplaneProj_eqOn_simplexFace T i hs
    rw [hf_eq]
  have h1 := hCface i (r ∘ simplexChart T) ((comp_simplexChart_mem_polyFunSubmodule T).mpr hr)
    u hu_mem hσ
  rw [hproj, comp_apply, show simplexChart T u = s from (simplexChart T).apply_symm_apply s] at h1
  have hcov := setIntegral_simplexFace_simplexChart T i (fun x ↦ (r x) ^ 2)
  have href_pos := hausdorffMeasure_real_simplexFace_pos (refSimplex d) i
  have hface_pos := hausdorffMeasure_real_simplexFace_pos T i
  have hint_eq : ∫ w in simplexFace (refSimplex d) i, (r (simplexChart T w)) ^ 2 ∂μHE[d - 1] =
      ((μHE[d - 1] : Measure Euc[d]).real (simplexFace (refSimplex d) i) /
        (μHE[d - 1] : Measure Euc[d]).real (simplexFace T i)) *
        ∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1] := by
    rw [hcov]; field_simp [href_pos.ne', hface_pos.ne']
  have harea_ge := hc_area hσ i
  have hF_le : (μHE[d - 1] : Measure Euc[d]).real (simplexFace (refSimplex d) i) ≤ F_max_area :=
    Finset.le_sup' (fun j ↦ (μHE[d - 1] : Measure Euc[d]).real
      (simplexFace (refSimplex d) j)) (Finset.mem_univ i)
  have hdiam_pos := diam_closedInterior_pos T
  have hpow_eq : (Metric.diam T.closedInterior) ^ (1 - (d : ℤ)) =
      ((Metric.diam T.closedInterior) ^ (d - 1))⁻¹ := by
    have hd1 : (1 : ℤ) - d = -((d - 1 : ℕ) : ℤ) := by
      have hd_pos : 1 ≤ d := NeZero.pos d; omega
    rw [hd1, zpow_neg, zpow_natCast]
  change (r s) ^ 2 ≤
    C_fmax * ∫ w in simplexFace (refSimplex d) i, (r (simplexChart T w)) ^ 2 ∂μHE[d - 1] at h1
  rw [hint_eq] at h1
  calc (r s) ^ 2
      ≤ C_fmax * (((μHE[d - 1] : Measure Euc[d]).real (simplexFace (refSimplex d) i) /
          (μHE[d - 1] : Measure Euc[d]).real (simplexFace T i)) *
          ∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1]) := h1
    _ ≤ C_fmax * ((F_max_area / (c_area * (Metric.diam T.closedInterior) ^ (d - 1))) *
          ∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1]) := by gcongr
    _ = (C_fmax * F_max_area / c_area) * (Metric.diam T.closedInterior) ^ (1 - (d : ℤ)) *
          ∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1] := by
          rw [hpow_eq]; ring

/-- Control of `L^2(T)` and `H^1(T)` norms of `q ∈ P_k` by the sum of squared principal lattice
nodal values on `T`. -/
theorem exists_poly_l2_h1_le_sum_principalNode_sq (d k : ℕ) [NeZero d] (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {T : MeshSimplex[d]}, IsShapeRegularSimplex T σ →
      ∀ q ∈ Module.polyFunSubmodule Euc[d] k,
        ∫ x in T.closedInterior, (q x) ^ 2 ≤
          C * (Metric.diam T.closedInterior) ^ d *
            ∑ α : MvPolynomial.PrincipalLattice d k, (q (T.principalNode α)) ^ 2 ∧
        ∫ x in T.closedInterior, ‖gradient q x‖ ^ 2 ≤
          C * (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) *
            ∑ α : MvPolynomial.PrincipalLattice d k, (q (T.principalNode α)) ^ 2 := by
  let KHat := (refSimplex d).closedInterior
  have hK_comp : IsCompact KHat := isCompact_closedInterior (refSimplex d)
  have hK_int : (interior KHat).Nonempty := nonempty_interior_closedInterior (refSimplex d)
  let unisolv := (refSimplex d).isUnisolvent_polyFunSubmodule_euclidean_principalNode k
  let C_nodal : ℝ := ∑ α : MvPolynomial.PrincipalLattice d k,
    supNormOn KHat (unisolv.nodalBasis α : Euc[d] → ℝ) ^ 2
  have hCnodal_nn : 0 ≤ C_nodal := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨C_g, hCg_nn, hCg⟩ := exists_closedInterior_gradient_sq_le_supNormOn (d := d) k σ
  let C_vol : ℝ := volume.real (Metric.ball (0 : Euc[d]) 1)
  have hCvol_pos : 0 < C_vol := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 zero_lt_one).ne' Metric.isBounded_ball.measure_lt_top.ne
  let C : ℝ := max 1 (max (C_vol * C_nodal) (C_g ^ 2 * C_vol * C_nodal))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {T} hσ q hq ↦ ?_⟩
  let qHat : Euc[d] → ℝ := q ∘ simplexChart T
  have hqHat : qHat ∈ Module.polyFunSubmodule Euc[d] k :=
    (comp_simplexChart_mem_polyFunSubmodule T).mpr hq
  have hrepr : qHat = ∑ α : MvPolynomial.PrincipalLattice d k,
      qHat ((refSimplex d).principalNode α) • (unisolv.nodalBasis α : Euc[d] → ℝ) := by
    have hni := unisolv.nodalInterpolant_of_mem hqHat
    rw [Submodule.IsUnisolvent.nodalInterpolant_def] at hni
    exact hni.symm
  have hchart_node : ∀ α : MvPolynomial.PrincipalLattice d k,
      simplexChart T ((refSimplex d).principalNode α) = T.principalNode α := fun α ↦ by
    rw [Affine.Simplex.principalNode_eq_sum_smul, Affine.Simplex.principalNode_eq_sum_smul]
    have hsum := Affine.Simplex.sum_principalWeights (d := d) (k := k) α
    have hf := Finset.univ.map_affineCombination (refSimplex d).points
      (Affine.Simplex.principalWeights d k α) hsum (simplexChart T).toAffineMap
    simp only [Finset.affineCombination_eq_linear_combination _ _ _ hsum, comp_apply,
      AffineEquiv.coe_toAffineMap, simplexChart_apply_vertex] at hf
    exact hf
  have hsup_le : supNormOn T.closedInterior q ^ 2 ≤
      C_nodal * ∑ α : MvPolynomial.PrincipalLattice d k, (q (T.principalNode α)) ^ 2 := by
    have hpt : ∀ u ∈ KHat, |qHat u| ≤ Real.sqrt (C_nodal *
        ∑ α : MvPolynomial.PrincipalLattice d k, (q (T.principalNode α)) ^ 2) := fun u hu ↦ by
      have hsum_u : qHat u = ∑ α : MvPolynomial.PrincipalLattice d k,
          q (T.principalNode α) * (unisolv.nodalBasis α : Euc[d] → ℝ) u := by
        conv_lhs => rw [hrepr]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, qHat, comp_apply, hchart_node]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun α ↦ q (T.principalNode α))
        (fun α ↦ (unisolv.nodalBasis α : Euc[d] → ℝ) u)
      have hbasis_le : ∑ α : MvPolynomial.PrincipalLattice d k,
          ((unisolv.nodalBasis α : Euc[d] → ℝ) u) ^ 2 ≤ C_nodal := by
        refine Finset.sum_le_sum fun α _ ↦ ?_
        have hbc : Continuous (unisolv.nodalBasis α : Euc[d] → ℝ) :=
          (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
            (unisolv.nodalBasis α).property).1.continuous
        have hbdd : BddAbove ((fun y ↦ |(unisolv.nodalBasis α : Euc[d] → ℝ) y|) '' KHat) :=
          (hK_comp.image (continuous_abs.comp hbc)).bddAbove
        have h1 := abs_apply_le_supNormOn hbdd hu
        simpa [sq_abs] using sq_le_sq'
          (by linarith [abs_nonneg ((unisolv.nodalBasis α : _ → ℝ) u)]) h1
      have hsq : |qHat u| ^ 2 ≤ C_nodal *
          ∑ α : MvPolynomial.PrincipalLattice d k, (q (T.principalNode α)) ^ 2 := by
        rw [sq_abs, hsum_u]
        calc (∑ α, q (T.principalNode α) * (unisolv.nodalBasis α : Euc[d] → ℝ) u) ^ 2
            ≤ (∑ α, (q (T.principalNode α)) ^ 2) *
                ∑ α, ((unisolv.nodalBasis α : Euc[d] → ℝ) u) ^ 2 := hcs
          _ ≤ (∑ α, (q (T.principalNode α)) ^ 2) * C_nodal :=
                mul_le_mul_of_nonneg_left hbasis_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ = C_nodal * ∑ α, (q (T.principalNode α)) ^ 2 := by ring
      exact Real.le_sqrt_of_sq_le hsq
    have hsup_qhat : supNormOn KHat qHat ≤ Real.sqrt (C_nodal *
        ∑ α : MvPolynomial.PrincipalLattice d k, (q (T.principalNode α)) ^ 2) :=
      supNormOn_le_of_forall (hK_int.mono interior_subset) hpt
    have hsup_eq : supNormOn T.closedInterior q = supNormOn KHat qHat := by
      rw [← image_closedInterior_simplexChart T, supNormOn_image_comp]
    rw [hsup_eq]
    exact (sq_le_sq' (by linarith [supNormOn_nonneg (K := KHat) qHat]) hsup_qhat).trans_eq
      (Real.sq_sqrt (mul_nonneg hCnodal_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  have hvol_le : volume.real T.closedInterior ≤ C_vol * (Metric.diam T.closedInterior) ^ d := by
    let x₀ := simplexIncenter T
    have hx₀ : x₀ ∈ T.closedInterior := simplexIncenter_mem_closedInterior T
    have hsub : T.closedInterior ⊆ Metric.closedBall x₀ (Metric.diam T.closedInterior) :=
      fun x hx ↦ Metric.mem_closedBall.mpr
        (Metric.dist_le_diam_of_mem (isBounded_closedInterior T) hx hx₀)
    have hball_vol : volume.real (Metric.closedBall x₀ (Metric.diam T.closedInterior)) =
        (Metric.diam T.closedInterior) ^ d * C_vol := by
      simpa [C_vol, finrank_euclideanSpace_fin] using
        Measure.addHaar_real_closedBall volume x₀ (diam_closedInterior_pos T).le
    calc volume.real T.closedInterior
        ≤ volume.real (Metric.closedBall x₀ (Metric.diam T.closedInterior)) :=
            measureReal_mono hsub Metric.isBounded_closedBall.measure_lt_top.ne
      _ = C_vol * (Metric.diam T.closedInterior) ^ d := by rw [hball_vol, mul_comm]
  have hq_cont : Continuous q :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq).1.continuous
  have hbdd_q : BddAbove ((fun x ↦ |q x|) '' T.closedInterior) :=
    ((isCompact_closedInterior T).image (continuous_abs.comp hq_cont)).bddAbove
  have hI_l2 : ∫ x in T.closedInterior, (q x) ^ 2 ≤
      volume.real T.closedInterior * supNormOn T.closedInterior q ^ 2 := by
    have hpt : ∀ x ∈ T.closedInterior, (q x) ^ 2 ≤ supNormOn T.closedInterior q ^ 2 := fun x hx ↦ by
      have h1 := abs_apply_le_supNormOn hbdd_q hx
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (q x)]) h1
    calc ∫ x in T.closedInterior, (q x) ^ 2
        ≤ ∫ _ in T.closedInterior, supNormOn T.closedInterior q ^ 2 :=
            setIntegral_mono_on ((hq_cont.pow 2).continuousOn.integrableOn_compact
              (isCompact_closedInterior T))
              (integrableOn_const (isCompact_closedInterior T).measure_lt_top.ne)
              (isClosed_closedInterior T).measurableSet hpt
      _ = volume.real T.closedInterior * supNormOn T.closedInterior q ^ 2 := by
            rw [setIntegral_const, smul_eq_mul]
  have hl2_bound : ∫ x in T.closedInterior, (q x) ^ 2 ≤
      C * (Metric.diam T.closedInterior) ^ d *
        ∑ α : MvPolynomial.PrincipalLattice d k, (q (T.principalNode α)) ^ 2 := by
    have hC1 : C_vol * C_nodal ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    calc ∫ x in T.closedInterior, (q x) ^ 2
        ≤ volume.real T.closedInterior * supNormOn T.closedInterior q ^ 2 := hI_l2
      _ ≤ (C_vol * (Metric.diam T.closedInterior) ^ d) *
            (C_nodal * ∑ α, (q (T.principalNode α)) ^ 2) :=
          mul_le_mul hvol_le hsup_le (sq_nonneg _) (by positivity)
      _ = (C_vol * C_nodal) * (Metric.diam T.closedInterior) ^ d *
            ∑ α, (q (T.principalNode α)) ^ 2 := by ring
      _ ≤ C * (Metric.diam T.closedInterior) ^ d * ∑ α, (q (T.principalNode α)) ^ 2 := by gcongr
  refine ⟨hl2_bound, ?_⟩
  have hC2 : C_g ^ 2 * C_vol * C_nodal ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hdiam_pos := diam_closedInterior_pos T
  have hzpow_eq : (Metric.diam T.closedInterior)⁻¹ ^ 2 * (Metric.diam T.closedInterior) ^ d =
      (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) := by
    rw [← zpow_natCast (Metric.diam T.closedInterior) d,
      show (Metric.diam T.closedInterior)⁻¹ ^ 2 = (Metric.diam T.closedInterior) ^ (-2 : ℤ) by
        rw [zpow_neg, zpow_two, inv_pow, sq],
      ← zpow_add₀ hdiam_pos.ne', add_comm, sub_eq_add_neg]
  calc ∫ x in T.closedInterior, ‖gradient q x‖ ^ 2
      ≤ (C_g * (Metric.diam T.closedInterior)⁻¹) ^ 2 *
          (volume.real T.closedInterior * supNormOn T.closedInterior q ^ 2) := hCg hσ q hq
    _ ≤ (C_g * (Metric.diam T.closedInterior)⁻¹) ^ 2 *
          ((C_vol * (Metric.diam T.closedInterior) ^ d) *
            (C_nodal * ∑ α, (q (T.principalNode α)) ^ 2)) := by gcongr
    _ = (C_g ^ 2 * C_vol * C_nodal) *
          ((Metric.diam T.closedInterior)⁻¹ ^ 2 * (Metric.diam T.closedInterior) ^ d) *
          ∑ α, (q (T.principalNode α)) ^ 2 := by ring
    _ = (C_g ^ 2 * C_vol * C_nodal) * (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) *
          ∑ α, (q (T.principalNode α)) ^ 2 := by rw [hzpow_eq]
    _ ≤ C * (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) *
          ∑ α, (q (T.principalNode α)) ^ 2 := by gcongr

/-- When `2 ≤ d`, shape regularity bounds
`Metric.diam T.closedInterior ≤ C * Metric.diam (simplexFace T i)`. -/
theorem diam_le_mul_diam_simplexFace {d : ℕ} (hd : 2 ≤ d) (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {T : MeshSimplex[d]}, IsShapeRegularSimplex T σ →
      ∀ i : Fin (d + 1), Metric.diam T.closedInterior ≤ C * Metric.diam (simplexFace T i) := by
  have : NeZero d := ⟨by omega⟩
  let c_area : ℝ := (d : ℝ) * volume.real (Metric.ball (0 : Euc[d]) 1) / (max σ 1) ^ d
  have hvol_unit : 0 < volume.real (Metric.ball (0 : Euc[d]) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have hc_area_pos : 0 < c_area := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d); positivity
  let C_sub : ℝ := volume.real (Metric.ball (0 : Euc[d - 1]) 1)
  have hCsub_pos : 0 < C_sub :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  let C : ℝ := (C_sub / c_area) ^ ((1 : ℝ) / (d - 1 : ℕ))
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {T} hσ i ↦ ?_⟩
  let ν := simplexOutwardNormal T i
  let c := simplexFacetThreshold T i
  let H := (ℝ ∙ ν)ᗮ
  have : Fact (Module.finrank ℝ H = d - 1) := ⟨by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ν)
    have hline : Module.finrank ℝ (ℝ ∙ ν) = 1 := finrank_span_singleton
      (norm_ne_zero_iff.mp (by rw [norm_simplexOutwardNormal]; exact one_ne_zero))
    rw [finrank_euclideanSpace_fin] at hsum
    change Module.finrank ℝ (ℝ ∙ ν) + Module.finrank ℝ H = d at hsum
    omega⟩
  let A : H →ᵃ[ℝ] Euc[d] :=
    { toFun := fun y ↦ c • ν + y.val
      linear := H.subtype
      map_vadd' := fun _ _ ↦ by simp [vadd_eq_add]; abel }
  have hA_iso : Isometry A := Isometry.of_dist_eq fun y₁ y₂ ↦ by
    simp [dist_eq_norm, A]
  have hsub_range : simplexFace T i ⊆ Set.range A := fun x hx ↦
    ⟨⟨x - c • ν, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, norm_simplexOutwardNormal]
      have hx_eq : ⟪x, ν⟫ = c := (barycentricCoord_eq_zero_iff_inner_eq T i x).mp hx.2
      change ⟪x, ν⟫ - c * 1 ^ 2 = 0; rw [hx_eq]; ring⟩,
     by simp [A]⟩
  have harea_eq : (μHE[d - 1] : Measure Euc[d]).real (simplexFace T i) =
      volume.real (A ⁻¹' simplexFace T i) := by
    have hm := (isClosed_simplexFace T i).measurableSet
    rw [Measure.real, Measure.real]
    congr 1
    calc (μHE[d - 1] : Measure Euc[d]) (simplexFace T i)
        = (μHE[d - 1] : Measure Euc[d]) (simplexFace T i ∩ Set.range A) := by
            rw [Set.inter_eq_left.mpr hsub_range]
      _ = ((μHE[d - 1] : Measure Euc[d]).restrict (Set.range A)) (simplexFace T i) := by
            rw [Measure.restrict_apply hm]
      _ = ((μHE[d - 1] : Measure H).map A) (simplexFace T i) := by
            rw [hA_iso.map_euclideanHausdorffMeasure]
      _ = (μHE[d - 1] : Measure H) (A ⁻¹' simplexFace T i) :=
            Measure.map_apply hA_iso.continuous.measurable hm
      _ = volume (A ⁻¹' simplexFace T i) := by
            rw [← Fact.out (p := Module.finrank ℝ H = d - 1),
              InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  let j₀ : Fin (d + 1) := i.succAbove 0
  have hj₀ : j₀ ≠ i := Fin.succAbove_ne i 0
  let xb : Euc[d] := T.points j₀
  have hxb : xb ∈ simplexFace T i := mem_simplexFace_vertex_of_ne T hj₀
  have hxb_orth : xb - c • ν ∈ H := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_simplexOutwardNormal]
    have hxb_eq : ⟪xb, ν⟫ = c := (barycentricCoord_eq_zero_iff_inner_eq T i xb).mp hxb.2
    change ⟪xb, ν⟫ - c * 1 ^ 2 = 0; rw [hxb_eq]; ring
  let y₀ : H := ⟨xb - c • ν, hxb_orth⟩
  have hsub_ball :
      A ⁻¹' simplexFace T i ⊆ Metric.closedBall y₀ (Metric.diam (simplexFace T i)) := by
    intro y hy
    rw [Metric.mem_closedBall, ← hA_iso.dist_eq y y₀, show A y₀ = xb by dsimp [A, y₀]; abel]
    exact Metric.dist_le_diam_of_mem (isBounded_closedInterior T |>.subset fun _ h ↦ h.1) hy hxb
  have hball_H : volume.real (Metric.closedBall y₀ (Metric.diam (simplexFace T i))) =
      (Metric.diam (simplexFace T i)) ^ (d - 1) * C_sub := by
    let b : OrthonormalBasis (Fin (d - 1)) ℝ H :=
      (stdOrthonormalBasis ℝ H).reindex (finCongr Fact.out)
    let eH : H ≃ₗᵢ[ℝ] Euc[d - 1] := b.repr
    have hpres : MeasurePreserving eH volume volume := eH.measurePreserving
    have heq_ball : volume.real (Metric.closedBall y₀ (Metric.diam (simplexFace T i))) =
        volume.real (Metric.closedBall (eH y₀) (Metric.diam (simplexFace T i))) := by
      have hpre : eH ⁻¹' Metric.closedBall (eH y₀) (Metric.diam (simplexFace T i)) =
          Metric.closedBall y₀ (Metric.diam (simplexFace T i)) := by
        ext y; simp [Metric.mem_closedBall]
      rw [← hpre,
        hpres.measureReal_preimage Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]
    rw [heq_ball]
    simpa [C_sub, finrank_euclideanSpace_fin] using
      Measure.addHaar_real_closedBall volume (eH y₀) Metric.diam_nonneg
  have hpow_le : c_area * (Metric.diam T.closedInterior) ^ (d - 1) ≤
      C_sub * (Metric.diam (simplexFace T i)) ^ (d - 1) := by
    calc c_area * (Metric.diam T.closedInterior) ^ (d - 1)
        ≤ (μHE[d - 1] : Measure Euc[d]).real (simplexFace T i) :=
            hausdorffMeasure_real_simplexFace_ge hσ i
      _ = volume.real (A ⁻¹' simplexFace T i) := harea_eq
      _ ≤ volume.real (Metric.closedBall y₀ (Metric.diam (simplexFace T i))) :=
            measureReal_mono hsub_ball Metric.isBounded_closedBall.measure_lt_top.ne
      _ = C_sub * (Metric.diam (simplexFace T i)) ^ (d - 1) := by rw [hball_H, mul_comm]
  have hd1_pos : 0 < d - 1 := by omega
  have hpow_diam : (Metric.diam T.closedInterior) ^ (d - 1) ≤
      (C * Metric.diam (simplexFace T i)) ^ (d - 1) := by
    have hC_pow : C ^ (d - 1) = C_sub / c_area := by
      dsimp only [C]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel
        (Nat.cast_ne_zero.mpr hd1_pos.ne'), Real.rpow_one]
    rw [mul_pow, hC_pow, div_mul_eq_mul_div, le_div_iff₀ hc_area_pos, mul_comm]
    exact hpow_le
  have hle_C := le_of_pow_le_pow_left₀ hd1_pos.ne' (by positivity) hpow_diam
  exact hle_C.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) Metric.diam_nonneg)

theorem diam_simplexFace_le_diam (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    Metric.diam (simplexFace T i) ≤ Metric.diam T.closedInterior :=
  Metric.diam_mono (fun _ h ↦ h.1) (isBounded_closedInterior T)

end FacetBounds

/-! ### 2. Local and Global Oswald Error Estimates -/

section OswaldErrorTheorems

variable {d : ℕ}

private lemma exists_nodup_chain_of_reflTransGen {α : Type*}
    {R : α → α → Prop} {a b : α} (h : Relation.ReflTransGen R a b) :
    ∃ l : List α, l.Nodup ∧ l.IsChain R ∧ l.head? = some a ∧ l.getLast? = some b := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[b], List.nodup_singleton b, List.isChain_singleton b, rfl, rfl⟩
  | @head a₀ _ hac _ ih =>
    obtain ⟨l, hl_nd, hl_ch, hl_hd, hl_lt⟩ := ih
    by_cases ha₀ : a₀ ∈ l
    · refine ⟨l.drop (l.idxOf a₀), hl_nd.sublist (List.drop_sublist _ _),
        hl_ch.drop _, ?_, ?_⟩
      · have hidx : l.idxOf a₀ < l.length := List.idxOf_lt_length_iff.mpr ha₀
        rw [List.head?_drop, List.getElem?_eq_getElem hidx, List.getElem_idxOf hidx]
      · have hidx : l.idxOf a₀ < l.length := List.idxOf_lt_length_iff.mpr ha₀
        rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le_of_gt hidx)),
          hl_lt]
    · refine ⟨a₀ :: l, List.nodup_cons.mpr ⟨ha₀, hl_nd⟩, ?_, rfl, ?_⟩
      · cases l with
        | nil => simp at hl_hd
        | cons x xs =>
          simp only [List.head?, Option.some.injEq] at hl_hd
          exact List.isChain_cons_cons.mpr ⟨hl_hd ▸ hac, hl_ch⟩
      · cases l with
        | nil => simp at hl_lt
        | cons x xs => simpa [List.getLast?] using hl_lt

private lemma chain_length_le_card_nodePatch {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (_hmesh : IsConformingMesh Ω mesh σ Q)
    {s : Euc[d]} {l : List MeshSimplex[d]} (hl_nd : l.Nodup)
    (_hl_ch : l.IsChain (FacetStepAt Ω mesh s)) (hl_mem : ∀ T ∈ l, T ∈ nodePatch mesh s) :
    l.length ≤ (nodePatch mesh s).card := by
  classical
  have hsub : l.toFinset ⊆ nodePatch mesh s := fun T hT ↦ hl_mem T (List.mem_toFinset.mp hT)
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hl_nd).symm
    _ ≤ (nodePatch mesh s).card := Finset.card_le_card hsub

private lemma chain_mem_nodePatch {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {s : Euc[d]} : ∀ {l : List MeshSimplex[d]} {a : MeshSimplex[d]},
      l.IsChain (FacetStepAt Ω mesh s) → l.head? = some a → a ∈ nodePatch mesh s →
      ∀ T ∈ l, T ∈ nodePatch mesh s := by
  intro l
  induction l with
  | nil => intro _ _ hh _ _ h; simp at hh
  | cons x xs ih =>
    intro a hl_ch hh ha T hT
    simp only [List.head?, Option.some.injEq] at hh; subst hh
    rcases List.mem_cons.mp hT with rfl | hTxs
    · exact ha
    · cases xs with
      | nil => cases hTxs
      | cons y ys =>
        have hstep := (List.isChain_cons_cons.mp hl_ch).1
        have hy : y ∈ nodePatch mesh s := by
          obtain ⟨_, hy_m, i₁, i₂, _, hfeq, hs⟩ := hstep
          exact mem_nodePatch_iff.mpr ⟨hy_m, (hfeq ▸ hs).1⟩
        exact ih (List.isChain_cons_cons.mp hl_ch).2 rfl hy T hTxs

private lemma abs_sub_le_sum_of_nodup_chain [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {s : Euc[d]} (f : MeshSimplex[d] → ℝ) :
    ∀ (l : List MeshSimplex[d]) {T₁ T₂ : MeshSimplex[d]},
      l.Nodup → l.IsChain (FacetStepAt Ω mesh s) →
      l.head? = some T₁ → l.getLast? = some T₂ →
      |f T₁ - f T₂| ≤ ∑ p ∈ @Finset.filter _
          (fun p : MeshSimplex[d] × Fin (d + 1) ↦ s ∈ simplexFace p.1 p.2)
          (Classical.decPred _) (interiorMeshFacets Ω mesh),
        |f p.1 - f (hmesh.interiorPartner p).1| := by
  classical
  let F_int := (interiorMeshFacets Ω mesh).filter fun p : MeshSimplex[d] × Fin (d + 1) ↦
    s ∈ simplexFace p.1 p.2
  have hchain : ∀ (l : List MeshSimplex[d]) {T₁ T₂ : MeshSimplex[d]},
      l.Nodup → l.IsChain (FacetStepAt Ω mesh s) →
      l.head? = some T₁ → l.getLast? = some T₂ →
      |f T₁ - f T₂| ≤ ∑ x ∈ l.dropLast.toFinset,
        ∑ p ∈ F_int.filter (fun p ↦ p.1 = x),
          |f p.1 - f (hmesh.interiorPartner p).1| := by
    intro l
    induction l with
    | nil => intro _ _ _ _ hh _; simp at hh
    | cons x xs ih =>
      intro T₁ T₂ hl_nd hl_ch hh hl
      simp only [List.head?, Option.some.injEq] at hh; subst hh
      cases xs with
      | nil =>
        rw [List.getLast?_singleton, Option.some.injEq] at hl
        rw [hl, sub_self, abs_zero]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      | cons y ys =>
        have hstep : FacetStepAt Ω mesh s x y := (List.isChain_cons_cons.mp hl_ch).1
        have hch' : (y :: ys).IsChain (FacetStepAt Ω mesh s) := (List.isChain_cons_cons.mp hl_ch).2
        have hnd' : (y :: ys).Nodup := (List.nodup_cons.mp hl_nd).2
        have hx_not : x ∉ (y :: ys) := (List.nodup_cons.mp hl_nd).1
        have hx_ne_y : x ≠ y := fun h ↦ hx_not (h ▸ List.mem_cons_self)
        have hih := ih hnd' hch' rfl (by simpa [List.getLast?] using hl)
        obtain ⟨hx_m, hy_m, i₁, i₂, hp₁, hface_eq, hs_f⟩ := hstep
        have hnorm : simplexOutwardNormal y i₂ = -simplexOutwardNormal x i₁ := by
          have h1 := simplexOutwardNormal_eq_neg_of_simplexFace_eq
            (hmesh.disjoint_interior hx_m hy_m hx_ne_y) hface_eq
          simpa using neg_eq_iff_eq_neg.mp h1.symm
        have hp₂ : (y, i₂) ∈ interiorMeshFacets Ω mesh := by
          rw [mem_interiorMeshFacets_iff] at hp₁ ⊢
          refine ⟨hy_m, fun hsub ↦ hp₁.2 (hface_eq ▸ hsub)⟩
        have hpartner : hmesh.interiorPartner (x, i₁) = (y, i₂) :=
          (hmesh.existsUnique_interiorPartner hp₁).unique
            (hmesh.interiorPartner_spec hp₁) ⟨hp₂, hface_eq, hnorm⟩
        have hmem_F : (x, i₁) ∈ F_int.filter (fun p ↦ p.1 = x) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp₁, hs_f⟩, rfl⟩
        have hsingle : |f x - f y| ≤
            ∑ p ∈ F_int.filter (fun p ↦ p.1 = x), |f p.1 - f (hmesh.interiorPartner p).1| := by
          calc |f x - f y| = |f (x, i₁).1 - f (hmesh.interiorPartner (x, i₁)).1| := by
                rw [hpartner]
            _ ≤ ∑ p ∈ F_int.filter (fun p ↦ p.1 = x), |f p.1 - f (hmesh.interiorPartner p).1| :=
                Finset.single_le_sum (f := fun p ↦ |f p.1 - f (hmesh.interiorPartner p).1|)
                  (fun _ _ ↦ abs_nonneg _) hmem_F
        have hdrop : (x :: y :: ys).dropLast = x :: (y :: ys).dropLast := rfl
        have hx_not_drop : x ∉ (y :: ys).dropLast.toFinset := by
          rw [List.mem_toFinset]
          exact fun hm ↦ hx_not (List.dropLast_sublist _ |>.mem hm)
        have htri : |f x - f T₂| ≤ |f x - f y| + |f y - f T₂| := by
          simpa [sub_eq_add_neg, add_assoc] using abs_sub_le (f x) (f y) (f T₂)
        calc |f x - f T₂| ≤ |f x - f y| + |f y - f T₂| := htri
          _ ≤ (∑ p ∈ F_int.filter (fun p ↦ p.1 = x), |f p.1 - f (hmesh.interiorPartner p).1|) +
                ∑ z ∈ (y :: ys).dropLast.toFinset, ∑ p ∈ F_int.filter (fun p ↦ p.1 = z),
                  |f p.1 - f (hmesh.interiorPartner p).1| := add_le_add hsingle hih
          _ = ∑ z ∈ (x :: y :: ys).dropLast.toFinset, ∑ p ∈ F_int.filter (fun p ↦ p.1 = z),
                |f p.1 - f (hmesh.interiorPartner p).1| := by
                rw [hdrop, List.toFinset_cons, Finset.sum_insert hx_not_drop]
  intro l T₁ T₂ hl_nd hl_ch hl_hd hl_lt
  have h1 := hchain l hl_nd hl_ch hl_hd hl_lt
  have h2 : ∑ x ∈ l.dropLast.toFinset, ∑ p ∈ F_int.filter (fun p ↦ p.1 = x),
        |f p.1 - f (hmesh.interiorPartner p).1| ≤
      ∑ p ∈ F_int, |f p.1 - f (hmesh.interiorPartner p).1| := by
    have hdisj : ∀ x ∈ l.dropLast.toFinset, ∀ y ∈ l.dropLast.toFinset, x ≠ y →
        Disjoint (F_int.filter (fun p ↦ p.1 = x)) (F_int.filter (fun p ↦ p.1 = y)) := by
      intro x _ y _ hxy
      rw [Finset.disjoint_left]; intro p hpx hpy
      simp only [Finset.mem_filter] at hpx hpy
      exact hxy (hpx.2.symm.trans hpy.2)
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
      fun _ _ _ ↦ abs_nonneg _
  exact h1.trans h2

/-- **Local Oswald averaging error bound** (`j = 0, 1` with cell diameter `diam T`, for any
dimension `d ≥ 1` and degree `k ≥ 1`, constant independent of `Q` and `h`). -/
theorem exists_oswald_local_error_bound_diam (d k : ℕ) [NeZero d] (hk : 1 ≤ k) (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
      {Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))}
      (_hΓ : Γ_D ⊆ boundaryMeshFacets Ω mesh)
      (P : MeshSimplex[d] → Module.polyFunSubmodule Euc[d] k) (gD : Euc[d] → ℝ)
      {T : MeshSimplex[d]} (_hT : T ∈ mesh),
      (∀ α : MvPolynomial.PrincipalLattice d k,
        IsFacetConnectedAt Ω mesh (T.principalNode α)) →
      (∀ p ∈ Γ_D, ∃ r ∈ Module.polyFunSubmodule Euc[d] k, EqOn gD r (simplexFace p.1 p.2)) →
      let w : Euc[d] → ℝ := oswaldDirichletAvg hmesh hface hk Γ_D P gD
      let F_int := @Finset.filter _ (fun p ↦ p ∈ interiorMeshFacets Ω mesh)
        (Classical.decPred _) (patchNodeFacets mesh k T)
      let F_D := @Finset.filter _ (fun p ↦ p ∈ Γ_D)
        (Classical.decPred _) (patchNodeFacets mesh k T)
      let rhs := ∑ p ∈ F_int, (Metric.diam p.1.closedInterior) ^ (1 - (d : ℤ)) *
          ∫ x in simplexFace p.1 p.2, ((P p.1).val x - (P (hmesh.interiorPartner p).1).val x) ^ 2
            ∂μHE[d - 1] +
        ∑ p ∈ F_D, (Metric.diam p.1.closedInterior) ^ (1 - (d : ℤ)) *
          ∫ x in simplexFace p.1 p.2, ((P p.1).val x - gD x) ^ 2 ∂μHE[d - 1]
      ∫ x in T.closedInterior, ((P T).val x - w x) ^ 2 ≤
          C * (Metric.diam T.closedInterior) ^ d * rhs ∧
        ∫ x in T.closedInterior, ‖gradient ((P T).val - w) x‖ ^ 2 ≤
          C * (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) * rhs := by
  classical
  obtain ⟨C_tr, hCtr_nn, hCtr⟩ := exists_node_sq_le_face_sq d k σ
  obtain ⟨C_lh, hClh_pos, hClh⟩ := exists_poly_l2_h1_le_sum_principalNode_sq d k σ
  let M : ℕ := Nat.floor ((2 * σ) ^ d)
  let N_nodes : ℕ := Fintype.card (MvPolynomial.PrincipalLattice d k)
  let K_mult : ℝ := 2 * max 1 (C_tr * (((M * (d + 1) : ℕ) : ℝ) + 1)) * (N_nodes : ℝ)
  let C : ℝ := C_lh * max 1 K_mult
  have hN_pos : 0 < N_nodes := Fintype.card_pos
  have hKmult_pos : 0 < K_mult := by positivity
  refine ⟨C, mul_pos hClh_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
    fun {Ω mesh Q} hmesh hface {Γ_D} hΓ P gD {T} hT hconn hgD ↦ ?_⟩
  let w : Euc[d] → ℝ := oswaldDirichletAvg hmesh hface hk Γ_D P gD
  let val : Euc[d] → ℝ := fun s ↦
    @ite _ (∃ p ∈ Γ_D, s ∈ simplexFace p.1 p.2) (Classical.dec _) (gD s)
      (((nodePatch mesh s).card : ℝ)⁻¹ * ∑ T ∈ nodePatch mesh s, (P T).val s)
  let q_T : Euc[d] → ℝ := (P T).val - localLagrangeInterp T k val
  have hqT_mem : q_T ∈ Module.polyFunSubmodule Euc[d] k :=
    Submodule.sub_mem _ (P T).property (localLagrangeInterp_mem T k val)
  have hw_eqOn : EqOn w (localLagrangeInterp T k val) T.closedInterior := by
    change EqOn (assembleConformingLagrangeFE hmesh hface hk val) (localLagrangeInterp T k val)
      T.closedInterior
    exact assembleConformingLagrangeFE_eqOn_cell hmesh hface hk val hT
  have hdiff_eqOn : EqOn ((P T).val - w) q_T T.closedInterior := fun x hx ↦ by
    simp only [Pi.sub_apply, q_T, hw_eqOn hx]
  have hgrad_eqOn : EqOn (gradient ((P T).val - w)) (gradient q_T) (interior T.closedInterior) := by
    intro x hx
    have hev : ((P T).val - w) =ᶠ[𝓝 x] q_T :=
      Filter.eventually_of_mem (isOpen_interior.mem_nhds hx) fun y hy ↦
        hdiff_eqOn (interior_subset hy)
    exact congrArg (InnerProductSpace.toDual ℝ Euc[d]).symm (Filter.EventuallyEq.fderiv_eq hev)
  let F_int := @Finset.filter _ (fun p ↦ p ∈ interiorMeshFacets Ω mesh)
    (Classical.decPred _) (patchNodeFacets mesh k T)
  let F_D := @Finset.filter _ (fun p ↦ p ∈ Γ_D)
    (Classical.decPred _) (patchNodeFacets mesh k T)
  let A_int : ℝ := ∑ p ∈ F_int, (Metric.diam p.1.closedInterior) ^ (1 - (d : ℤ)) *
    ∫ x in simplexFace p.1 p.2, ((P p.1).val x - (P (hmesh.interiorPartner p).1).val x) ^ 2
      ∂μHE[d - 1]
  let B_D : ℝ := ∑ p ∈ F_D, (Metric.diam p.1.closedInterior) ^ (1 - (d : ℤ)) *
    ∫ x in simplexFace p.1 p.2, ((P p.1).val x - gD x) ^ 2 ∂μHE[d - 1]
  let rhs := A_int + B_D
  have hA_nn : 0 ≤ A_int := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (zpow_nonneg (diam_closedInterior_pos _).le _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB_nn : 0 ≤ B_D := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (zpow_nonneg (diam_closedInterior_pos _).le _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hrhs_nn : 0 ≤ rhs := add_nonneg hA_nn hB_nn
  have hnode_sq : ∀ α : MvPolynomial.PrincipalLattice d k,
      (q_T (T.principalNode α)) ^ 2 ≤ K_mult / (N_nodes : ℝ) * rhs := by
    intro α
    let s := T.principalNode α
    have hs_T : s ∈ T.closedInterior := T.principalNode_mem_closedInterior α
    have hT_patch : T ∈ nodePatch mesh s := mem_nodePatch_iff.mpr ⟨hT, hs_T⟩
    let F_int_s := (interiorMeshFacets Ω mesh).filter fun p : MeshSimplex[d] × Fin (d + 1) ↦
      s ∈ simplexFace p.1 p.2
    have hF_int_sub : F_int_s ⊆ F_int := fun p hp ↦ by
      simp only [F_int_s, Finset.mem_filter] at hp
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨mem_patchNodeFacets_iff.mpr ⟨(mem_interiorMeshFacets_iff.mp hp.1).1, α, hp.2⟩, hp.1⟩
    have hF_card : (F_int_s.card : ℝ) ≤ (M * (d + 1) : ℕ) := by
      have hsub_prod : F_int_s ⊆ nodePatch mesh s ×ˢ Finset.univ := fun p hp ↦ by
        simp only [F_int_s, Finset.mem_filter] at hp
        exact Finset.mem_product.mpr ⟨mem_nodePatch_iff.mpr
          ⟨(mem_interiorMeshFacets_iff.mp hp.1).1, hp.2.1⟩, Finset.mem_univ _⟩
      have h1 := Finset.card_le_card hsub_prod
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
      exact_mod_cast h1.trans (Nat.mul_le_mul_right (d + 1) (card_nodePatch_le hmesh s))
    let S_s : ℝ := ∑ p ∈ F_int_s, (Metric.diam p.1.closedInterior) ^ (1 - (d : ℤ)) *
      ∫ x in simplexFace p.1 p.2,
        ((P p.1).val x - (P (hmesh.interiorPartner p).1).val x) ^ 2 ∂μHE[d - 1]
    have hjump_sum : ∀ T' ∈ nodePatch mesh s, ((P T).val s - (P T').val s) ^ 2 ≤
        (M * (d + 1) : ℕ) * C_tr * S_s := fun T' hT' ↦ by
      obtain ⟨l, hl_nd, hl_ch, hl_hd, hl_lt⟩ :=
        exists_nodup_chain_of_reflTransGen (hconn α hT_patch hT')
      have habs : |(P T).val s - (P T').val s| ≤
          ∑ p ∈ F_int_s, |(P p.1).val s - (P (hmesh.interiorPartner p).1).val s| :=
        abs_sub_le_sum_of_nodup_chain hmesh (fun S ↦ (P S).val s) l hl_nd hl_ch hl_hd hl_lt
      have hsq1 : ((P T).val s - (P T').val s) ^ 2 ≤
          (∑ p ∈ F_int_s, |(P p.1).val s - (P (hmesh.interiorPartner p).1).val s|) ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg ((P T).val s - (P T').val s)]) habs
      have hsq2 : (∑ p ∈ F_int_s, |(P p.1).val s - (P (hmesh.interiorPartner p).1).val s|) ^ 2 ≤
          (F_int_s.card : ℝ) * ∑ p ∈ F_int_s,
            ((P p.1).val s - (P (hmesh.interiorPartner p).1).val s) ^ 2 := by
        simpa [sq_abs] using sq_sum_le_card_mul_sum_sq (s := F_int_s)
          (f := fun p ↦ |(P p.1).val s - (P (hmesh.interiorPartner p).1).val s|)
      have hterm : ∀ p ∈ F_int_s, ((P p.1).val s - (P (hmesh.interiorPartner p).1).val s) ^ 2 ≤
          C_tr * ((Metric.diam p.1.closedInterior) ^ (1 - (d : ℤ)) *
            ∫ x in simplexFace p.1 p.2,
              ((P p.1).val x - (P (hmesh.interiorPartner p).1).val x) ^ 2 ∂μHE[d - 1]) :=
                  fun p hp ↦ by
        simp only [F_int_s, Finset.mem_filter] at hp
        have hp_m := (mem_interiorMeshFacets_iff.mp hp.1).1
        rw [← mul_assoc]
        exact hCtr (hmesh.isShapeRegularSimplex hp_m) p.2
          (Submodule.sub_mem _ (P p.1).property (P (hmesh.interiorPartner p).1).property) hp.2
      calc ((P T).val s - (P T').val s) ^ 2
          ≤ (F_int_s.card : ℝ) * ∑ p ∈ F_int_s,
              ((P p.1).val s - (P (hmesh.interiorPartner p).1).val s) ^ 2 := hsq1.trans hsq2
        _ ≤ (M * (d + 1) : ℕ) * ∑ p ∈ F_int_s,
              C_tr * ((Metric.diam p.1.closedInterior) ^ (1 - (d : ℤ)) *
                ∫ x in simplexFace p.1 p.2,
                  ((P p.1).val x - (P (hmesh.interiorPartner p).1).val x) ^ 2 ∂μHE[d - 1]) :=
            mul_le_mul hF_card (Finset.sum_le_sum hterm)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
        _ = (M * (d + 1) : ℕ) * C_tr * S_s := by
            dsimp only [S_s]; rw [← Finset.mul_sum, mul_assoc]
    have hsum_int_le : S_s ≤ A_int :=
      Finset.sum_le_sum_of_subset_of_nonneg hF_int_sub fun _ _ _ ↦
        mul_nonneg (zpow_nonneg (diam_closedInterior_pos _).le _)
          (integral_nonneg fun _ ↦ sq_nonneg _)
    have hqT_val : q_T s = (P T).val s - val s := by
      simp [q_T, localLagrangeInterp_apply_principalNode, s]
    rw [hqT_val]
    have hCmult : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
        2 * (((M * (d + 1) : ℕ) : ℝ) * C_tr * a + C_tr * b) ≤ K_mult / (N_nodes : ℝ) * (a + b) := by
      intro a b ha hb
      have hK_eq : K_mult / (N_nodes : ℝ) = 2 * max 1 (C_tr * (((M * (d + 1) : ℕ) : ℝ) + 1)) := by
        dsimp only [K_mult]
        field_simp [(Nat.cast_ne_zero.mpr hN_pos.ne')]
      have h1 : (((M * (d + 1) : ℕ) : ℝ) * C_tr) ≤
          max 1 (C_tr * (((M * (d + 1) : ℕ) : ℝ) + 1)) :=
        le_trans (by nlinarith [hCtr_nn]) (le_max_right _ _)
      have h2 : C_tr ≤ max 1 (C_tr * (((M * (d + 1) : ℕ) : ℝ) + 1)) :=
        le_trans (by nlinarith [hCtr_nn]) (le_max_right _ _)
      rw [hK_eq]
      nlinarith
    by_cases hD : ∃ p ∈ Γ_D, s ∈ simplexFace p.1 p.2
    · have hvalD : val s = gD s :=
        (@ite_eq_left_iff _ _ (Classical.dec _) _ _).mpr fun h ↦ (h hD).elim
      rw [hvalD]
      obtain ⟨pD, hpD, hsD⟩ := hD
      obtain ⟨rD, hrD, hgD_eq⟩ := hgD pD hpD
      have hpD_mesh : pD.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hΓ hpD)).1
      have hpD_FD : pD ∈ F_D := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨mem_patchNodeFacets_iff.mpr ⟨hpD_mesh, α, hsD⟩, hpD⟩
      have hsq_tri : ((P T).val s - gD s) ^ 2 ≤
          2 * ((P T).val s - (P pD.1).val s) ^ 2 + 2 * ((P pD.1).val s - gD s) ^ 2 := by
        have h : ((P T).val s - gD s) ^ 2 =
            (((P T).val s - (P pD.1).val s) + ((P pD.1).val s - gD s)) ^ 2 := by ring
        rw [h]; nlinarith [sq_nonneg (((P T).val s - (P pD.1).val s) - ((P pD.1).val s - gD s))]
      have hbd1 : ((P T).val s - (P pD.1).val s) ^ 2 ≤ ((M * (d + 1) : ℕ) : ℝ) * C_tr * A_int :=
        (hjump_sum pD.1 (mem_nodePatch_iff.mpr ⟨hpD_mesh, hsD.1⟩)).trans
          (mul_le_mul_of_nonneg_left hsum_int_le (by positivity))
      have hint_eq : ∫ x in simplexFace pD.1 pD.2, ((P pD.1).val x - rD x) ^ 2 ∂μHE[d - 1] =
          ∫ x in simplexFace pD.1 pD.2, ((P pD.1).val x - gD x) ^ 2 ∂μHE[d - 1] :=
        setIntegral_congr_fun (isClosed_simplexFace pD.1 pD.2).measurableSet fun x hx ↦ by
          rw [hgD_eq hx]
      have hbd2 : ((P pD.1).val s - gD s) ^ 2 ≤
          C_tr * ((Metric.diam pD.1.closedInterior) ^ (1 - (d : ℤ)) *
            ∫ x in simplexFace pD.1 pD.2, ((P pD.1).val x - gD x) ^ 2 ∂μHE[d - 1]) := by
        have hrD_pt : rD s = gD s := (hgD_eq hsD).symm
        rw [← hrD_pt, ← hint_eq, ← mul_assoc]
        exact hCtr (hmesh.isShapeRegularSimplex hpD_mesh) pD.2
          (Submodule.sub_mem _ (P pD.1).property hrD) hsD
      have hle_BD : (Metric.diam pD.1.closedInterior) ^ (1 - (d : ℤ)) *
          ∫ x in simplexFace pD.1 pD.2, ((P pD.1).val x - gD x) ^ 2 ∂μHE[d - 1] ≤ B_D :=
        Finset.single_le_sum (f := fun p : MeshSimplex[d] × Fin (d + 1) ↦
          (Metric.diam p.1.closedInterior) ^ (1 - (d : ℤ)) *
            ∫ x in simplexFace p.1 p.2, ((P p.1).val x - gD x) ^ 2 ∂μHE[d - 1])
          (fun _ _ ↦ mul_nonneg (zpow_nonneg (diam_closedInterior_pos _).le _)
            (integral_nonneg fun _ ↦ sq_nonneg _)) hpD_FD
      have hbd2_sum : ((P pD.1).val s - gD s) ^ 2 ≤ C_tr * B_D :=
        hbd2.trans (mul_le_mul_of_nonneg_left hle_BD hCtr_nn)
      calc ((P T).val s - gD s) ^ 2
          ≤ 2 * ((P T).val s - (P pD.1).val s) ^ 2 + 2 * ((P pD.1).val s - gD s) ^ 2 := hsq_tri
        _ ≤ 2 * (((M * (d + 1) : ℕ) : ℝ) * C_tr * A_int) + 2 * (C_tr * B_D) := by gcongr
        _ = 2 * (((M * (d + 1) : ℕ) : ℝ) * C_tr * A_int + C_tr * B_D) := by ring
        _ ≤ K_mult / (N_nodes : ℝ) * rhs := hCmult hA_nn hB_nn
    · have hvalN : val s = ((nodePatch mesh s).card : ℝ)⁻¹ *
          ∑ T' ∈ nodePatch mesh s, (P T').val s :=
        (@ite_eq_right_iff _ _ (Classical.dec _) _ _).mpr fun h ↦ absurd h hD
      rw [hvalN]
      have hne_patch : (nodePatch mesh s).Nonempty := ⟨T, hT_patch⟩
      have hc_pos : (0 : ℝ) < (nodePatch mesh s).card :=
        Nat.cast_pos.mpr hne_patch.card_pos
      have hdiff_avg : (P T).val s - ((nodePatch mesh s).card : ℝ)⁻¹ *
            ∑ T' ∈ nodePatch mesh s, (P T').val s =
          ((nodePatch mesh s).card : ℝ)⁻¹ *
            ∑ T' ∈ nodePatch mesh s, ((P T).val s - (P T').val s) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
          ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      rw [hdiff_avg, mul_pow]
      have hcs := sq_sum_le_card_mul_sum_sq (s := nodePatch mesh s)
        (f := fun T' ↦ (P T).val s - (P T').val s)
      have hsum_sq : ∑ T' ∈ nodePatch mesh s, ((P T).val s - (P T').val s) ^ 2 ≤
          ((nodePatch mesh s).card : ℝ) * (((M * (d + 1) : ℕ) : ℝ) * C_tr * S_s) := by
        calc ∑ T' ∈ nodePatch mesh s, ((P T).val s - (P T').val s) ^ 2
            ≤ ∑ _ ∈ nodePatch mesh s, (((M * (d + 1) : ℕ) : ℝ) * C_tr * S_s) :=
              Finset.sum_le_sum fun T' hT' ↦ hjump_sum T' hT'
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have h1 : (((nodePatch mesh s).card : ℝ)⁻¹) ^ 2 *
            (∑ T' ∈ nodePatch mesh s, ((P T).val s - (P T').val s)) ^ 2 ≤
          ((M * (d + 1) : ℕ) : ℝ) * C_tr * A_int := by
        calc (((nodePatch mesh s).card : ℝ)⁻¹) ^ 2 *
              (∑ T' ∈ nodePatch mesh s, ((P T).val s - (P T').val s)) ^ 2
            ≤ (((nodePatch mesh s).card : ℝ)⁻¹) ^ 2 *
                (((nodePatch mesh s).card : ℝ) *
                  ∑ T' ∈ nodePatch mesh s, ((P T).val s - (P T').val s) ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ ≤ (((nodePatch mesh s).card : ℝ)⁻¹) ^ 2 *
                (((nodePatch mesh s).card : ℝ) *
                  (((nodePatch mesh s).card : ℝ) * (((M * (d + 1) : ℕ) : ℝ) * C_tr * S_s))) := by
                gcongr
          _ = ((M * (d + 1) : ℕ) : ℝ) * C_tr * S_s := by
                field_simp [hc_pos.ne']
          _ ≤ ((M * (d + 1) : ℕ) : ℝ) * C_tr * A_int :=
                mul_le_mul_of_nonneg_left hsum_int_le (by positivity)
      have h2 : ((M * (d + 1) : ℕ) : ℝ) * C_tr * A_int ≤
          2 * (((M * (d + 1) : ℕ) : ℝ) * C_tr * A_int + C_tr * B_D) := by
        have ha : 0 ≤ ((M * (d + 1) : ℕ) : ℝ) * C_tr * A_int := by positivity
        have hb : 0 ≤ C_tr * B_D := mul_nonneg hCtr_nn hB_nn
        linarith
      exact h1.trans (h2.trans (hCmult hA_nn hB_nn))
  have hsum_nodes : ∑ α : MvPolynomial.PrincipalLattice d k, (q_T (T.principalNode α)) ^ 2 ≤
      K_mult * rhs := by
    calc ∑ α : MvPolynomial.PrincipalLattice d k, (q_T (T.principalNode α)) ^ 2
        ≤ ∑ _ : MvPolynomial.PrincipalLattice d k, K_mult / (N_nodes : ℝ) * rhs :=
            Finset.sum_le_sum fun α _ ↦ hnode_sq α
      _ = (N_nodes : ℝ) * (K_mult / (N_nodes : ℝ) * rhs) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = K_mult * rhs := by field_simp [(Nat.cast_ne_zero.mpr hN_pos.ne')]
  obtain ⟨hl2, hh1⟩ := hClh (hmesh.isShapeRegularSimplex hT) q_T hqT_mem
  have hL2_eq : ∫ x in T.closedInterior, ((P T).val x - w x) ^ 2 =
      ∫ x in T.closedInterior, (q_T x) ^ 2 :=
    setIntegral_congr_fun (isClosed_closedInterior T).measurableSet fun x hx ↦ by
      rw [← hdiff_eqOn hx]; rfl
  have hH1_eq : ∫ x in T.closedInterior, ‖gradient ((P T).val - w) x‖ ^ 2 =
      ∫ x in T.closedInterior, ‖gradient q_T x‖ ^ 2 := by
    rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T)]
    exact setIntegral_congr_fun isOpen_interior.measurableSet fun x hx ↦
      congrArg (fun v : Euc[d] ↦ ‖v‖ ^ 2) (hgrad_eqOn hx)
  have hK_le : K_mult ≤ max 1 K_mult := le_max_right 1 K_mult
  have hCK : C_lh * K_mult ≤ C := mul_le_mul_of_nonneg_left hK_le hClh_pos.le
  have hdiam_pos := diam_closedInterior_pos T
  refine ⟨?_, ?_⟩
  · calc ∫ x in T.closedInterior, ((P T).val x - w x) ^ 2
        = ∫ x in T.closedInterior, (q_T x) ^ 2 := hL2_eq
      _ ≤ C_lh * (Metric.diam T.closedInterior) ^ d *
            ∑ α : MvPolynomial.PrincipalLattice d k, (q_T (T.principalNode α)) ^ 2 := hl2
      _ ≤ C_lh * (Metric.diam T.closedInterior) ^ d * (K_mult * rhs) := by gcongr
      _ = (C_lh * K_mult) * (Metric.diam T.closedInterior) ^ d * rhs := by ring
      _ ≤ C * (Metric.diam T.closedInterior) ^ d * rhs := by gcongr
  · calc ∫ x in T.closedInterior, ‖gradient ((P T).val - w) x‖ ^ 2
        = ∫ x in T.closedInterior, ‖gradient q_T x‖ ^ 2 := hH1_eq
      _ ≤ C_lh * (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) *
            ∑ α : MvPolynomial.PrincipalLattice d k, (q_T (T.principalNode α)) ^ 2 := hh1
      _ ≤ C_lh * (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) * (K_mult * rhs) := by gcongr
      _ = (C_lh * K_mult) * (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) * rhs := by ring
      _ ≤ C * (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) * rhs := by gcongr

private lemma diam_ratio_of_chain {d : ℕ} (hd : 2 ≤ d) {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {s : Euc[d]} {C_d : ℝ} (hCd_pos : 0 < C_d) (hCd_ge : 1 ≤ C_d)
    (hCd : ∀ {T : MeshSimplex[d]}, IsShapeRegularSimplex T σ → ∀ i : Fin (d + 1),
      Metric.diam T.closedInterior ≤ C_d * Metric.diam (simplexFace T i)) :
    ∀ (l : List MeshSimplex[d]) {T₁ T₂ : MeshSimplex[d]},
      l.IsChain (FacetStepAt Ω mesh s) → l.head? = some T₁ → l.getLast? = some T₂ →
      Metric.diam T₁.closedInterior ≤ C_d ^ l.length * Metric.diam T₂.closedInterior ∧
        Metric.diam T₂.closedInterior ≤ C_d ^ l.length * Metric.diam T₁.closedInterior := by
  have : NeZero d := ⟨by omega⟩
  intro l
  induction l with
  | nil => intro _ _ _ hh _; simp at hh
  | cons x xs ih =>
    intro T₁ T₂ hl_ch hh hl
    simp only [List.head?, Option.some.injEq] at hh; subst hh
    cases xs with
    | nil =>
      rw [List.getLast?_singleton, Option.some.injEq] at hl
      rw [hl]
      have h1 : 1 ≤ C_d ^ ([T₂].length) := one_le_pow₀ hCd_ge
      exact ⟨le_mul_of_one_le_left Metric.diam_nonneg h1,
        le_mul_of_one_le_left Metric.diam_nonneg h1⟩
    | cons y ys =>
      have hstep : FacetStepAt Ω mesh s x y := (List.isChain_cons_cons.mp hl_ch).1
      have hch' : (y :: ys).IsChain (FacetStepAt Ω mesh s) := (List.isChain_cons_cons.mp hl_ch).2
      obtain ⟨hx_m, hy_m, i₁, i₂, _, hface_eq, _⟩ := hstep
      obtain ⟨ih1, ih2⟩ := ih hch' rfl (by simpa [List.getLast?] using hl)
      have hxy : Metric.diam x.closedInterior ≤ C_d * Metric.diam y.closedInterior := by
        calc Metric.diam x.closedInterior
            ≤ C_d * Metric.diam (simplexFace x i₁) := hCd (hmesh.isShapeRegularSimplex hx_m) i₁
          _ = C_d * Metric.diam (simplexFace y i₂) := by rw [hface_eq]
          _ ≤ C_d * Metric.diam y.closedInterior :=
              mul_le_mul_of_nonneg_left (diam_simplexFace_le_diam y i₂) hCd_pos.le
      have hyx : Metric.diam y.closedInterior ≤ C_d * Metric.diam x.closedInterior := by
        calc Metric.diam y.closedInterior
            ≤ C_d * Metric.diam (simplexFace y i₂) := hCd (hmesh.isShapeRegularSimplex hy_m) i₂
          _ = C_d * Metric.diam (simplexFace x i₁) := by rw [hface_eq]
          _ ≤ C_d * Metric.diam x.closedInterior :=
              mul_le_mul_of_nonneg_left (diam_simplexFace_le_diam x i₁) hCd_pos.le
      have hlen : (x :: y :: ys).length = (y :: ys).length + 1 := rfl
      rw [hlen, pow_succ']
      refine ⟨?_, ?_⟩
      · calc Metric.diam x.closedInterior ≤ C_d * Metric.diam y.closedInterior := hxy
          _ ≤ C_d * (C_d ^ (y :: ys).length * Metric.diam T₂.closedInterior) :=
              mul_le_mul_of_nonneg_left ih1 hCd_pos.le
          _ = C_d * C_d ^ (y :: ys).length * Metric.diam T₂.closedInterior := by ring
      · calc Metric.diam T₂.closedInterior
            ≤ C_d ^ (y :: ys).length * Metric.diam y.closedInterior := ih2
          _ ≤ C_d ^ (y :: ys).length * (C_d * Metric.diam x.closedInterior) :=
              mul_le_mul_of_nonneg_left hyx (pow_nonneg hCd_pos.le _)
          _ = C_d * C_d ^ (y :: ys).length * Metric.diam x.closedInterior := by ring

/-- **Local Oswald averaging error bound with facet diameters** (`j = 0, 1` matching
Ern–Stephansen (3.23)–(3.24) for `2 ≤ d` and `1 ≤ k`, constant independent of `Q` and `h`). -/
theorem exists_oswald_local_error_bound {d k : ℕ} [NeZero d] (hd : 2 ≤ d) (hk : 1 ≤ k) (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
      {Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))}
      (_hΓ : Γ_D ⊆ boundaryMeshFacets Ω mesh)
      (P : MeshSimplex[d] → Module.polyFunSubmodule Euc[d] k) (gD : Euc[d] → ℝ)
      {T : MeshSimplex[d]} (_hT : T ∈ mesh),
      (∀ α : MvPolynomial.PrincipalLattice d k,
        IsFacetConnectedAt Ω mesh (T.principalNode α)) →
      (∀ p ∈ Γ_D, ∃ r ∈ Module.polyFunSubmodule Euc[d] k, EqOn gD r (simplexFace p.1 p.2)) →
      let w : Euc[d] → ℝ := oswaldDirichletAvg hmesh hface hk Γ_D P gD
      let F_int := @Finset.filter _ (fun p ↦ p ∈ interiorMeshFacets Ω mesh)
        (Classical.decPred _) (patchNodeFacets mesh k T)
      let F_D := @Finset.filter _ (fun p ↦ p ∈ Γ_D)
        (Classical.decPred _) (patchNodeFacets mesh k T)
      ∫ x in T.closedInterior, ((P T).val x - w x) ^ 2 ≤
          C * (∑ p ∈ F_int, Metric.diam (simplexFace p.1 p.2) *
              ∫ x in simplexFace p.1 p.2, ((P p.1).val x -
                  (P (hmesh.interiorPartner p).1).val x) ^ 2
                ∂μHE[d - 1] +
            ∑ p ∈ F_D, Metric.diam (simplexFace p.1 p.2) *
              ∫ x in simplexFace p.1 p.2, ((P p.1).val x - gD x) ^ 2 ∂μHE[d - 1]) ∧
        ∫ x in T.closedInterior, ‖gradient ((P T).val - w) x‖ ^ 2 ≤
          C * (∑ p ∈ F_int, (Metric.diam (simplexFace p.1 p.2))⁻¹ *
              ∫ x in simplexFace p.1 p.2, ((P p.1).val x -
                  (P (hmesh.interiorPartner p).1).val x) ^ 2
                ∂μHE[d - 1] +
            ∑ p ∈ F_D, (Metric.diam (simplexFace p.1 p.2))⁻¹ *
              ∫ x in simplexFace p.1 p.2, ((P p.1).val x - gD x) ^ 2 ∂μHE[d - 1]) := by
  classical
  obtain ⟨C_loc, hCloc_pos, hCloc⟩ := exists_oswald_local_error_bound_diam d k hk σ
  obtain ⟨C_d0, hCd0_pos, hCd0⟩ := diam_le_mul_diam_simplexFace hd σ
  let C_d : ℝ := max 1 C_d0
  have hCd_ge : 1 ≤ C_d := le_max_left 1 C_d0
  have hCd_pos : 0 < C_d := lt_of_lt_of_le zero_lt_one hCd_ge
  have hCd : ∀ {T : MeshSimplex[d]}, IsShapeRegularSimplex T σ → ∀ i : Fin (d + 1),
      Metric.diam T.closedInterior ≤ C_d * Metric.diam (simplexFace T i) := fun hσ i ↦
    (hCd0 hσ i).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C_d0) Metric.diam_nonneg)
  let M : ℕ := Nat.floor ((2 * σ) ^ d)
  let K_scale : ℝ := C_d ^ (M * d + 1)
  let C : ℝ := C_loc * K_scale
  refine ⟨C, mul_pos hCloc_pos (pow_pos hCd_pos _),
    fun {Ω mesh Q} hmesh hface {Γ_D} hΓ P gD {T} hT hconn hgD ↦ ?_⟩
  obtain ⟨hl2_diam, hh1_diam⟩ := hCloc hmesh hface hΓ P gD hT hconn hgD
  have hcomp_diam : ∀ p ∈ patchNodeFacets mesh k T, p.1 ∈ mesh →
      Metric.diam T.closedInterior ≤ C_d ^ M * Metric.diam p.1.closedInterior ∧
        Metric.diam p.1.closedInterior ≤ C_d ^ M * Metric.diam T.closedInterior := by
    intro p hp hp_m
    obtain ⟨_, α, hs_f⟩ := mem_patchNodeFacets_iff.mp hp
    let s := T.principalNode α
    have hT_p : T ∈ nodePatch mesh s :=
      mem_nodePatch_iff.mpr ⟨hT, T.principalNode_mem_closedInterior α⟩
    have hp_p : p.1 ∈ nodePatch mesh s := mem_nodePatch_iff.mpr ⟨hp_m, hs_f.1⟩
    obtain ⟨l, hl_nd, hl_ch, hl_hd, hl_lt⟩ := exists_nodup_chain_of_reflTransGen (hconn α hT_p hp_p)
    obtain ⟨h1, h2⟩ := diam_ratio_of_chain hd hmesh hCd_pos hCd_ge hCd l hl_ch hl_hd hl_lt
    have hlen : l.length ≤ M :=
      (chain_length_le_card_nodePatch hmesh hl_nd hl_ch
        (chain_mem_nodePatch hl_ch hl_hd hT_p)).trans (card_nodePatch_le hmesh s)
    have hpow : C_d ^ l.length ≤ C_d ^ M := pow_le_pow_right₀ hCd_ge hlen
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right hpow Metric.diam_nonneg),
      h2.trans (mul_le_mul_of_nonneg_right hpow Metric.diam_nonneg)⟩
  have hweight_l2 : ∀ p ∈ patchNodeFacets mesh k T, p.1 ∈ mesh →
      (Metric.diam T.closedInterior) ^ d * (Metric.diam p.1.closedInterior) ^ (1 - (d : ℤ)) ≤
        K_scale * Metric.diam (simplexFace p.1 p.2) := fun p hp hp_m ↦ by
    obtain ⟨hTp, _⟩ := hcomp_diam p hp hp_m
    have hp_pos := diam_closedInterior_pos p.1
    have hpow1 : (Metric.diam T.closedInterior) ^ d ≤
        (C_d ^ M) ^ d * (Metric.diam p.1.closedInterior) ^ d := by
      simpa [mul_pow] using pow_le_pow_left₀ Metric.diam_nonneg hTp d
    have hpow_simp : (Metric.diam p.1.closedInterior) ^ d *
        (Metric.diam p.1.closedInterior) ^ (1 - (d : ℤ)) = Metric.diam p.1.closedInterior := by
      rw [← zpow_natCast (Metric.diam p.1.closedInterior) d, ← zpow_add₀ hp_pos.ne']
      simp
    have hface_d := hCd (hmesh.isShapeRegularSimplex hp_m) p.2
    calc (Metric.diam T.closedInterior) ^ d * (Metric.diam p.1.closedInterior) ^ (1 - (d : ℤ))
        ≤ ((C_d ^ M) ^ d * (Metric.diam p.1.closedInterior) ^ d) *
            (Metric.diam p.1.closedInterior) ^ (1 - (d : ℤ)) :=
            mul_le_mul_of_nonneg_right hpow1 (zpow_nonneg hp_pos.le _)
      _ = (C_d ^ M) ^ d * Metric.diam p.1.closedInterior := by rw [mul_assoc, hpow_simp]
      _ ≤ (C_d ^ M) ^ d * (C_d * Metric.diam (simplexFace p.1 p.2)) :=
            mul_le_mul_of_nonneg_left hface_d (pow_nonneg (pow_nonneg hCd_pos.le _) _)
      _ = K_scale * Metric.diam (simplexFace p.1 p.2) := by
            dsimp only [K_scale]; rw [← pow_mul, pow_succ]; ring
  have hweight_h1 : ∀ p ∈ patchNodeFacets mesh k T, p.1 ∈ mesh →
      (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) *
          (Metric.diam p.1.closedInterior) ^ (1 - (d : ℤ)) ≤
        K_scale * (Metric.diam (simplexFace p.1 p.2))⁻¹ := fun p hp hp_m ↦ by
    obtain ⟨hTp, _⟩ := hcomp_diam p hp hp_m
    have hp_pos := diam_closedInterior_pos p.1
    have hface_pos : 0 < Metric.diam (simplexFace p.1 p.2) := by
      have h1 := hCd (hmesh.isShapeRegularSimplex hp_m) p.2
      by_contra hle; push Not at hle
      have h0 : Metric.diam (simplexFace p.1 p.2) = 0 := le_antisymm hle Metric.diam_nonneg
      rw [h0, mul_zero] at h1; linarith
    have hd2_eq : ((d : ℤ) - 2) = ((d - 2 : ℕ) : ℤ) := by omega
    have hpow_T : (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) ≤
        (C_d ^ M) ^ (d - 2) * (Metric.diam p.1.closedInterior) ^ ((d : ℤ) - 2) := by
      rw [hd2_eq, zpow_natCast, zpow_natCast]
      simpa [mul_pow] using pow_le_pow_left₀ Metric.diam_nonneg hTp (d - 2)
    have hpow_simp : (Metric.diam p.1.closedInterior) ^ ((d : ℤ) - 2) *
        (Metric.diam p.1.closedInterior) ^ (1 - (d : ℤ)) =
        (Metric.diam p.1.closedInterior)⁻¹ := by
      rw [← zpow_add₀ hp_pos.ne',
        show ((d : ℤ) - 2) + (1 - (d : ℤ)) = -1 by ring, zpow_neg_one]
    have hinv_le : (Metric.diam p.1.closedInterior)⁻¹ ≤ (Metric.diam (simplexFace p.1 p.2))⁻¹ :=
      (inv_le_inv₀ hp_pos hface_pos).mpr (diam_simplexFace_le_diam p.1 p.2)
    have hC_le : (C_d ^ M) ^ (d - 2) ≤ K_scale := by
      dsimp only [K_scale]; rw [← pow_mul]
      exact pow_le_pow_right₀ hCd_ge (by nlinarith)
    calc (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) *
          (Metric.diam p.1.closedInterior) ^ (1 - (d : ℤ))
        ≤ ((C_d ^ M) ^ (d - 2) * (Metric.diam p.1.closedInterior) ^ ((d : ℤ) - 2)) *
            (Metric.diam p.1.closedInterior) ^ (1 - (d : ℤ)) :=
            mul_le_mul_of_nonneg_right hpow_T (zpow_nonneg hp_pos.le _)
      _ = (C_d ^ M) ^ (d - 2) * (Metric.diam p.1.closedInterior)⁻¹ := by rw [mul_assoc, hpow_simp]
      _ ≤ K_scale * (Metric.diam (simplexFace p.1 p.2))⁻¹ :=
            mul_le_mul hC_le hinv_le (inv_nonneg.mpr hp_pos.le) (pow_nonneg hCd_pos.le _)
  let F_int := @Finset.filter _ (fun p ↦ p ∈ interiorMeshFacets Ω mesh)
    (Classical.decPred _) (patchNodeFacets mesh k T)
  let F_D := @Finset.filter _ (fun p ↦ p ∈ Γ_D)
    (Classical.decPred _) (patchNodeFacets mesh k T)
  let A_l2 : ℝ := ∑ p ∈ F_int, Metric.diam (simplexFace p.1 p.2) *
      ∫ x in simplexFace p.1 p.2, ((P p.1).val x - (P (hmesh.interiorPartner p).1).val x) ^ 2
        ∂μHE[d - 1]
  let B_l2 : ℝ := ∑ p ∈ F_D, Metric.diam (simplexFace p.1 p.2) *
      ∫ x in simplexFace p.1 p.2, ((P p.1).val x - gD x) ^ 2 ∂μHE[d - 1]
  let A_h1 : ℝ := ∑ p ∈ F_int, (Metric.diam (simplexFace p.1 p.2))⁻¹ *
      ∫ x in simplexFace p.1 p.2, ((P p.1).val x - (P (hmesh.interiorPartner p).1).val x) ^ 2
        ∂μHE[d - 1]
  let B_h1 : ℝ := ∑ p ∈ F_D, (Metric.diam (simplexFace p.1 p.2))⁻¹ *
      ∫ x in simplexFace p.1 p.2, ((P p.1).val x - gD x) ^ 2 ∂μHE[d - 1]
  refine ⟨?_, ?_⟩
  · refine hl2_diam.trans ?_
    calc C_loc * (Metric.diam T.closedInterior) ^ d * _
        = C_loc * ((Metric.diam T.closedInterior) ^ d * _) := by rw [mul_assoc]
      _ = C_loc * (∑ p ∈ F_int,
            ((Metric.diam T.closedInterior) ^ d *
              (Metric.diam p.1.closedInterior) ^ (1 - (d : ℤ))) *
              ∫ x in simplexFace p.1 p.2,
                ((P p.1).val x - (P (hmesh.interiorPartner p).1).val x) ^ 2 ∂μHE[d - 1] +
          ∑ p ∈ F_D,
            ((Metric.diam T.closedInterior) ^ d *
              (Metric.diam p.1.closedInterior) ^ (1 - (d : ℤ))) *
              ∫ x in simplexFace p.1 p.2, ((P p.1).val x - gD x) ^ 2 ∂μHE[d - 1]) := by
            congr 1
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ ?_ <;> rw [mul_assoc]
      _ ≤ C_loc * (∑ p ∈ F_int,
            (K_scale * Metric.diam (simplexFace p.1 p.2)) *
              ∫ x in simplexFace p.1 p.2,
                ((P p.1).val x - (P (hmesh.interiorPartner p).1).val x) ^ 2 ∂μHE[d - 1] +
          ∑ p ∈ F_D,
            (K_scale * Metric.diam (simplexFace p.1 p.2)) *
              ∫ x in simplexFace p.1 p.2, ((P p.1).val x - gD x) ^ 2 ∂μHE[d - 1]) := by
            refine mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun p hp ↦ ?_)
              (Finset.sum_le_sum fun p hp ↦ ?_)) hCloc_pos.le
            · simp only [F_int, Finset.mem_filter] at hp
              exact mul_le_mul_of_nonneg_right
                (hweight_l2 p hp.1 (mem_patchNodeFacets_iff.mp hp.1).1)
                (integral_nonneg fun _ ↦ sq_nonneg _)
            · simp only [F_D, Finset.mem_filter] at hp
              exact mul_le_mul_of_nonneg_right
                (hweight_l2 p hp.1 (mem_patchNodeFacets_iff.mp hp.1).1)
                (integral_nonneg fun _ ↦ sq_nonneg _)
      _ = C * (A_l2 + B_l2) := by
            dsimp only [C, A_l2, B_l2]
            rw [mul_assoc C_loc K_scale]
            congr 1
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ ?_ <;> rw [mul_assoc]
  · refine hh1_diam.trans ?_
    calc C_loc * (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) * _
        = C_loc * ((Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) * _) := by rw [mul_assoc]
      _ = C_loc * (∑ p ∈ F_int,
            ((Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) *
              (Metric.diam p.1.closedInterior) ^ (1 - (d : ℤ))) *
              ∫ x in simplexFace p.1 p.2,
                ((P p.1).val x - (P (hmesh.interiorPartner p).1).val x) ^ 2 ∂μHE[d - 1] +
          ∑ p ∈ F_D,
            ((Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) *
              (Metric.diam p.1.closedInterior) ^ (1 - (d : ℤ))) *
              ∫ x in simplexFace p.1 p.2, ((P p.1).val x - gD x) ^ 2 ∂μHE[d - 1]) := by
            congr 1
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ ?_ <;> rw [mul_assoc]
      _ ≤ C_loc * (∑ p ∈ F_int,
            (K_scale * (Metric.diam (simplexFace p.1 p.2))⁻¹) *
              ∫ x in simplexFace p.1 p.2,
                ((P p.1).val x - (P (hmesh.interiorPartner p).1).val x) ^ 2 ∂μHE[d - 1] +
          ∑ p ∈ F_D,
            (K_scale * (Metric.diam (simplexFace p.1 p.2))⁻¹) *
              ∫ x in simplexFace p.1 p.2, ((P p.1).val x - gD x) ^ 2 ∂μHE[d - 1]) := by
            refine mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun p hp ↦ ?_)
              (Finset.sum_le_sum fun p hp ↦ ?_)) hCloc_pos.le
            · simp only [F_int, Finset.mem_filter] at hp
              exact mul_le_mul_of_nonneg_right
                (hweight_h1 p hp.1 (mem_patchNodeFacets_iff.mp hp.1).1)
                (integral_nonneg fun _ ↦ sq_nonneg _)
            · simp only [F_D, Finset.mem_filter] at hp
              exact mul_le_mul_of_nonneg_right
                (hweight_h1 p hp.1 (mem_patchNodeFacets_iff.mp hp.1).1)
                (integral_nonneg fun _ ↦ sq_nonneg _)
      _ = C * (A_h1 + B_h1) := by
            dsimp only [C, A_h1, B_h1]
            rw [mul_assoc C_loc K_scale]
            congr 1
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ ?_ <;> rw [mul_assoc]

/-- **Global Oswald averaging error bound** summed over all mesh cells (`2 ≤ d`, `1 ≤ k`), with
constant independent of mesh size `h` and quasi-uniformity ratio `Q`. -/
theorem exists_oswald_global_error_bound {d k : ℕ} [NeZero d] (hd : 2 ≤ d) (hk : 1 ≤ k) (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
      {Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))}
      (_hΓ : Γ_D ⊆ boundaryMeshFacets Ω mesh)
      (P : MeshSimplex[d] → Module.polyFunSubmodule Euc[d] k) (gD : Euc[d] → ℝ),
      (∀ T ∈ mesh, ∀ α : MvPolynomial.PrincipalLattice d k,
        IsFacetConnectedAt Ω mesh (T.principalNode α)) →
      (∀ p ∈ Γ_D, ∃ r ∈ Module.polyFunSubmodule Euc[d] k, EqOn gD r (simplexFace p.1 p.2)) →
      let w : Euc[d] → ℝ := oswaldDirichletAvg hmesh hface hk Γ_D P gD
      ∑ T ∈ mesh, ∫ x in T.closedInterior, ((P T).val x - w x) ^ 2 ≤
          C * (∑ p ∈ interiorMeshFacets Ω mesh, Metric.diam (simplexFace p.1 p.2) *
              ∫ x in simplexFace p.1 p.2, ((P p.1).val x -
                  (P (hmesh.interiorPartner p).1).val x) ^ 2
                ∂μHE[d - 1] +
            ∑ p ∈ Γ_D, Metric.diam (simplexFace p.1 p.2) *
              ∫ x in simplexFace p.1 p.2, ((P p.1).val x - gD x) ^ 2 ∂μHE[d - 1]) ∧
        ∑ T ∈ mesh, ∫ x in T.closedInterior, ‖gradient ((P T).val - w) x‖ ^ 2 ≤
          C * (∑ p ∈ interiorMeshFacets Ω mesh, (Metric.diam (simplexFace p.1 p.2))⁻¹ *
              ∫ x in simplexFace p.1 p.2, ((P p.1).val x -
                  (P (hmesh.interiorPartner p).1).val x) ^ 2
                ∂μHE[d - 1] +
            ∑ p ∈ Γ_D, (Metric.diam (simplexFace p.1 p.2))⁻¹ *
              ∫ x in simplexFace p.1 p.2, ((P p.1).val x - gD x) ^ 2 ∂μHE[d - 1]) := by
  classical
  obtain ⟨C_loc, hCloc_pos, hCloc⟩ := exists_oswald_local_error_bound hd hk σ
  let M : ℕ := Nat.floor ((2 * σ) ^ d)
  let N_nodes : ℕ := Fintype.card (MvPolynomial.PrincipalLattice d k)
  let C_mult : ℕ := max 1 (N_nodes * M)
  refine ⟨C_loc * (C_mult : ℝ), mul_pos hCloc_pos (Nat.cast_pos.mpr (by omega)),
    fun {Ω mesh Q} hmesh hface {Γ_D} hΓ P gD hconn hgD ↦ ?_⟩
  have hsum_patch : ∀ (S : Finset (MeshSimplex[d] × Fin (d + 1)))
      (hS : ∀ p ∈ S, p.1 ∈ mesh) (φ : (MeshSimplex[d] × Fin (d + 1)) → ℝ)
      (hφ : ∀ p ∈ S, 0 ≤ φ p),
      ∑ T ∈ mesh, ∑ p ∈ @Finset.filter _ (fun p ↦ p ∈ S) (Classical.decPred _)
          (patchNodeFacets mesh k T), φ p ≤
        (C_mult : ℝ) * ∑ p ∈ S, φ p := by
    intro S hS φ hφ
    have hfilter_eq : ∀ T ∈ mesh,
        ∑ p ∈ @Finset.filter _ (fun p ↦ p ∈ S) (Classical.decPred _)
            (patchNodeFacets mesh k T), φ p =
          ∑ p ∈ S, if p ∈ patchNodeFacets mesh k T then φ p else 0 := by
      intro T _
      have h_eq : @Finset.filter _ (fun p ↦ p ∈ S) (Classical.decPred _)
          (patchNodeFacets mesh k T) = (patchNodeFacets mesh k T).filter (fun p ↦ p ∈ S) := by
        ext p; simp
      rw [h_eq, Finset.filter_mem_eq_inter, Finset.inter_comm, ← Finset.sum_ite_mem]
    have hswap : ∑ T ∈ mesh, ∑ p ∈ @Finset.filter _ (fun p ↦ p ∈ S) (Classical.decPred _)
          (patchNodeFacets mesh k T), φ p =
        ∑ p ∈ S, ((mesh.filter fun T ↦ p ∈ patchNodeFacets mesh k T).card : ℝ) * φ p := by
      rw [Finset.sum_congr rfl hfilter_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have heq : ∑ T ∈ mesh, (if p ∈ patchNodeFacets mesh k T then φ p else 0) =
          ∑ _ ∈ mesh.filter (fun T ↦ p ∈ patchNodeFacets mesh k T), φ p := by
        rw [Finset.sum_filter]
      rw [heq, Finset.sum_const, nsmul_eq_mul]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right ?_ (hφ p hp)
    have hsub : mesh.filter (fun T ↦ p ∈ patchNodeFacets mesh k T) ⊆
        Finset.univ.biUnion fun β : MvPolynomial.PrincipalLattice d k ↦
          nodePatch mesh (p.1.principalNode β) := by
      intro T hT
      simp only [Finset.mem_filter, mem_patchNodeFacets_iff] at hT
      obtain ⟨hT_m, _, α, hs_f⟩ := hT
      obtain ⟨β, hβ⟩ := exists_principalNode_eq_of_mem_inter hface hk hT_m (hS p hp)
        ⟨T.principalNode_mem_closedInterior α, hs_f.1⟩
      exact Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ _,
        mem_nodePatch_iff.mpr ⟨hT_m, hβ ▸ T.principalNode_mem_closedInterior α⟩⟩
    have hcard : (mesh.filter fun T ↦ p ∈ patchNodeFacets mesh k T).card ≤ C_mult := by
      calc (mesh.filter fun T ↦ p ∈ patchNodeFacets mesh k T).card
          ≤ (Finset.univ.biUnion fun β : MvPolynomial.PrincipalLattice d k ↦
              nodePatch mesh (p.1.principalNode β)).card := Finset.card_le_card hsub
        _ ≤ ∑ β : MvPolynomial.PrincipalLattice d k,
              (nodePatch mesh (p.1.principalNode β)).card := Finset.card_biUnion_le
        _ ≤ ∑ _ : MvPolynomial.PrincipalLattice d k, M :=
              Finset.sum_le_sum fun β _ ↦ card_nodePatch_le hmesh _
        _ = N_nodes * M := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ C_mult := le_max_right _ _
    exact_mod_cast hcard
  have hS_int : ∀ p ∈ interiorMeshFacets Ω mesh, p.1 ∈ mesh :=
    fun p hp ↦ (mem_interiorMeshFacets_iff.mp hp).1
  have hS_D : ∀ p ∈ Γ_D, p.1 ∈ mesh :=
    fun p hp ↦ (mem_boundaryMeshFacets_iff.mp (hΓ hp)).1
  let A_l2 : ℝ := ∑ p ∈ interiorMeshFacets Ω mesh, Metric.diam (simplexFace p.1 p.2) *
    ∫ x in simplexFace p.1 p.2, ((P p.1).val x - (P (hmesh.interiorPartner p).1).val x) ^ 2
      ∂μHE[d - 1]
  let B_l2 : ℝ := ∑ p ∈ Γ_D, Metric.diam (simplexFace p.1 p.2) *
    ∫ x in simplexFace p.1 p.2, ((P p.1).val x - gD x) ^ 2 ∂μHE[d - 1]
  let A_h1 : ℝ := ∑ p ∈ interiorMeshFacets Ω mesh, (Metric.diam (simplexFace p.1 p.2))⁻¹ *
    ∫ x in simplexFace p.1 p.2, ((P p.1).val x - (P (hmesh.interiorPartner p).1).val x) ^ 2
      ∂μHE[d - 1]
  let B_h1 : ℝ := ∑ p ∈ Γ_D, (Metric.diam (simplexFace p.1 p.2))⁻¹ *
    ∫ x in simplexFace p.1 p.2, ((P p.1).val x - gD x) ^ 2 ∂μHE[d - 1]
  have h1 := hsum_patch (interiorMeshFacets Ω mesh) hS_int
    (fun p ↦ Metric.diam (simplexFace p.1 p.2) *
      ∫ x in simplexFace p.1 p.2, ((P p.1).val x - (P (hmesh.interiorPartner p).1).val x) ^ 2
        ∂μHE[d - 1])
    (fun _ _ ↦ mul_nonneg Metric.diam_nonneg (integral_nonneg fun _ ↦ sq_nonneg _))
  have h2 := hsum_patch Γ_D hS_D
    (fun p ↦ Metric.diam (simplexFace p.1 p.2) *
      ∫ x in simplexFace p.1 p.2, ((P p.1).val x - gD x) ^ 2 ∂μHE[d - 1])
    (fun _ _ ↦ mul_nonneg Metric.diam_nonneg (integral_nonneg fun _ ↦ sq_nonneg _))
  have h3 := hsum_patch (interiorMeshFacets Ω mesh) hS_int
    (fun p ↦ (Metric.diam (simplexFace p.1 p.2))⁻¹ *
      ∫ x in simplexFace p.1 p.2, ((P p.1).val x - (P (hmesh.interiorPartner p).1).val x) ^ 2
        ∂μHE[d - 1])
    (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr Metric.diam_nonneg) (integral_nonneg fun _ ↦ sq_nonneg _))
  have h4 := hsum_patch Γ_D hS_D
    (fun p ↦ (Metric.diam (simplexFace p.1 p.2))⁻¹ *
      ∫ x in simplexFace p.1 p.2, ((P p.1).val x - gD x) ^ 2 ∂μHE[d - 1])
    (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr Metric.diam_nonneg) (integral_nonneg fun _ ↦ sq_nonneg _))
  refine ⟨?_, ?_⟩
  · calc ∑ T ∈ mesh, ∫ x in T.closedInterior,
          ((P T).val x - (oswaldDirichletAvg hmesh hface hk Γ_D P gD : Euc[d] → ℝ) x) ^ 2
        ≤ ∑ T ∈ mesh, C_loc *
            (∑ p ∈ @Finset.filter _ (fun p ↦ p ∈ interiorMeshFacets Ω mesh)
                (Classical.decPred _) (patchNodeFacets mesh k T),
              Metric.diam (simplexFace p.1 p.2) *
                ∫ x in simplexFace p.1 p.2, ((P p.1).val x -
                    (P (hmesh.interiorPartner p).1).val x) ^ 2
                  ∂μHE[d - 1] +
            ∑ p ∈ @Finset.filter _ (fun p ↦ p ∈ Γ_D) (Classical.decPred _)
                (patchNodeFacets mesh k T),
              Metric.diam (simplexFace p.1 p.2) *
                ∫ x in simplexFace p.1 p.2, ((P p.1).val x - gD x) ^ 2 ∂μHE[d - 1]) :=
            Finset.sum_le_sum fun T hT ↦ (hCloc hmesh hface hΓ P gD hT (hconn T hT) hgD).1
      _ = C_loc * ((∑ T ∈ mesh,
            ∑ p ∈ @Finset.filter _ (fun p ↦ p ∈ interiorMeshFacets Ω mesh)
                (Classical.decPred _) (patchNodeFacets mesh k T), _) +
            ∑ T ∈ mesh, ∑ p ∈ @Finset.filter _ (fun p ↦ p ∈ Γ_D) (Classical.decPred _)
                (patchNodeFacets mesh k T), _) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ C_loc * ((C_mult : ℝ) * A_l2 + (C_mult : ℝ) * B_l2) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCloc_pos.le
      _ = (C_loc * (C_mult : ℝ)) * (A_l2 + B_l2) := by rw [← mul_add, ← mul_assoc]
  · calc ∑ T ∈ mesh, ∫ x in T.closedInterior,
          ‖gradient ((P T).val - (oswaldDirichletAvg hmesh hface hk Γ_D P gD : Euc[d] → ℝ)) x‖ ^ 2
        ≤ ∑ T ∈ mesh, C_loc *
            (∑ p ∈ @Finset.filter _ (fun p ↦ p ∈ interiorMeshFacets Ω mesh)
                (Classical.decPred _) (patchNodeFacets mesh k T),
              (Metric.diam (simplexFace p.1 p.2))⁻¹ *
                ∫ x in simplexFace p.1 p.2, ((P p.1).val x -
                    (P (hmesh.interiorPartner p).1).val x) ^ 2
                  ∂μHE[d - 1] +
            ∑ p ∈ @Finset.filter _ (fun p ↦ p ∈ Γ_D) (Classical.decPred _)
                (patchNodeFacets mesh k T),
              (Metric.diam (simplexFace p.1 p.2))⁻¹ *
                ∫ x in simplexFace p.1 p.2, ((P p.1).val x - gD x) ^ 2 ∂μHE[d - 1]) :=
            Finset.sum_le_sum fun T hT ↦ (hCloc hmesh hface hΓ P gD hT (hconn T hT) hgD).2
      _ = C_loc * ((∑ T ∈ mesh,
            ∑ p ∈ @Finset.filter _ (fun p ↦ p ∈ interiorMeshFacets Ω mesh)
                (Classical.decPred _) (patchNodeFacets mesh k T), _) +
            ∑ T ∈ mesh, ∑ p ∈ @Finset.filter _ (fun p ↦ p ∈ Γ_D) (Classical.decPred _)
                (patchNodeFacets mesh k T), _) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ C_loc * ((C_mult : ℝ) * A_h1 + (C_mult : ℝ) * B_h1) :=
            mul_le_mul_of_nonneg_left (add_le_add h3 h4) hCloc_pos.le
      _ = (C_loc * (C_mult : ℝ)) * (A_h1 + B_h1) := by rw [← mul_add, ← mul_assoc]

end OswaldErrorTheorems

/-! ### 3. Concrete Witness on `refTriangle2D` -/

section RefTriangleWitness

/-- Instantiation witness on `{refTriangle2D}`: all Lagrange nodes are facet-connected and
`exists_oswald_local_error_bound` yields a concrete `L^2` and `H^1` boundary-clamping bound. -/
theorem exists_oswald_local_error_bound_refTriangle2D :
    ∃ C > (0 : ℝ), ∀ (P : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 →
        Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 1) (gD : EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ p ∈ boundaryMeshFacets (interior refTriangle2D.closedInterior) {refTriangle2D},
        ∃ r ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 1,
          EqOn gD r (simplexFace p.1 p.2)) →
      let Γ_D := boundaryMeshFacets (interior refTriangle2D.closedInterior) {refTriangle2D}
      let w : EuclideanSpace ℝ (Fin 2) → ℝ :=
        oswaldDirichletAvg (isConformingMesh_singleton refTriangle2D)
          (isFaceToFaceMesh_singleton refTriangle2D) le_rfl Γ_D P gD
      ∫ x in refTriangle2D.closedInterior, ((P refTriangle2D).val x - w x) ^ 2 ≤
        C * ∑ p ∈ @Finset.filter _ (fun p ↦ p ∈ Γ_D) (Classical.decPred _)
            (patchNodeFacets {refTriangle2D} 1 refTriangle2D),
          Metric.diam (simplexFace p.1 p.2) *
            ∫ x in simplexFace p.1 p.2, ((P p.1).val x - gD x) ^ 2 ∂μHE[1] := by
  classical
  obtain ⟨C, hC_pos, hC⟩ := exists_oswald_local_error_bound (d := 2) (k := 1) le_rfl le_rfl
    (Metric.diam refTriangle2D.closedInterior / simplexInradius refTriangle2D)
  refine ⟨C, hC_pos, fun P gD hgD ↦ ?_⟩
  have hint_empty :
      interiorMeshFacets (interior refTriangle2D.closedInterior) {refTriangle2D} = ∅ := by
    ext p
    simp only [mem_interiorMeshFacets_iff, Finset.mem_singleton, Finset.notMem_empty, iff_false,
      not_and, not_not]
    intro hp1
    have hp1' : p.1 = refTriangle2D := hp1
    rw [hp1']
    exact (subset_iUnion _ p.2).trans (frontier_closedInterior_eq_iUnion_simplexFace refTriangle2D
      ▸ by rw [frontier, frontier, closure_interior_closedInterior, interior_interior,
          (isClosed_closedInterior refTriangle2D).closure_eq])
  have hloc := (hC (isConformingMesh_singleton refTriangle2D)
    (isFaceToFaceMesh_singleton refTriangle2D) Subset.rfl P gD (Finset.mem_singleton_self _)
    (fun _ ↦ isFacetConnectedAt_singleton refTriangle2D _) hgD).1
  have hfilt : @Finset.filter _
      (fun p ↦ p ∈ interiorMeshFacets (interior refTriangle2D.closedInterior) {refTriangle2D})
      (Classical.decPred _) (patchNodeFacets {refTriangle2D} 1 refTriangle2D) = ∅ := by
    rw [hint_empty]; simp
  rw [hfilt, Finset.sum_empty, zero_add] at hloc
  exact hloc

end RefTriangleWitness

end FiniteElement

end

