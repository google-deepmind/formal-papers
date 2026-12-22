module

public import PaperLib.Analysis.MetricGraph.Sobolev
public import PaperLib.Analysis.Spectral.CompactCoercive
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import TauCeti.Analysis.Normed.Module.Complexification

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Mixed-Dirichlet and $\delta$-Coupled Schrödinger Forms and Variational Spectra on Metric Graphs

This module develops the variational bilinear form, shifted coercivity, compact self-adjoint
resolvent, and Courant--Fischer min--max spectral theory for real Schrödinger operators
$\mathcal{L}(q) = -\frac{d^2}{dx^2} + q$ on a compact rayless metric multigraph
`G : MetricGraph V BEdge Empty` (`[Finite V] [Fintype BEdge] [Nonempty BEdge]`) with
Dirichlet vertex set `D : Set V` and real vertex $\delta$-couplings `α : V → ℝ`
(recovering Kirchhoff boundary conditions when `D = ∅` and `α = 0`):

1. **Schrödinger bilinear form and explicit shifted coercivity**: quantitative coupling weight
   `MetricGraph.schrodingerWeight`, explicit coercivity shift `MetricGraph.schrodingerShift`,
   continuous symmetric bilinear forms `MetricGraph.schrodingerForm` and
   `MetricGraph.shiftedSchrodingerForm`, linear potential perturbation map
   `MetricGraph.potentialFormCLM`, operator norm bound `MetricGraph.abs_schrodingerForm_le`, and
   shifted coercivity `MetricGraph.half_norm_sq_le_shiftedSchrodingerForm` /
   `MetricGraph.isCoercive_shiftedSchrodingerForm`.
2. **Compact self-adjoint shifted resolvent**: Lax--Milgram solution operator
   `MetricGraph.schrodingerResolvent` on `G.GraphL2`, its compactness
   `MetricGraph.isCompactOperator_schrodingerResolvent`, self-adjointness
   `MetricGraph.isSelfAdjoint_schrodingerResolvent`, and action on variational eigenfunctions
   `MetricGraph.schrodingerResolvent_apply_eigvec`.
3. **Courant--Fischer min--max eigenvalues and Hilbert eigenbasis**: variational eigenvalue
   sequence `MetricGraph.schrodingerEigval`, orthonormal Hilbert eigenbasis and min--max
   identification `MetricGraph.exists_schrodinger_eigenbasis`, monotonicity
   `MetricGraph.monotone_schrodingerEigval`, divergence
   `MetricGraph.tendsto_schrodingerEigval_atTop`, shifted positivity
   `MetricGraph.schrodingerEigval_add_shift_pos`, and complex-vs-real Courant--Fischer equivalence
   `MetricGraph.complex_courant_fischer_eq_schrodingerEigval`.

## Main declarations

- `MetricGraph.schrodingerWeight`, `MetricGraph.schrodingerShift`,
  `MetricGraph.schrodingerForm`, `MetricGraph.shiftedSchrodingerForm`,
  `MetricGraph.potentialFormCLM`, `MetricGraph.abs_schrodingerForm_le`,
  `MetricGraph.half_norm_sq_le_shiftedSchrodingerForm`,
  `MetricGraph.isCoercive_shiftedSchrodingerForm`
- `MetricGraph.schrodingerResolvent`, `MetricGraph.isCompactOperator_schrodingerResolvent`,
  `MetricGraph.isSelfAdjoint_schrodingerResolvent`,
  `MetricGraph.schrodingerResolvent_apply_eigvec`
- `MetricGraph.schrodingerEigval`, `MetricGraph.exists_schrodinger_eigenbasis`,
  `MetricGraph.monotone_schrodingerEigval`, `MetricGraph.tendsto_schrodingerEigval_atTop`,
  `MetricGraph.schrodingerEigval_add_shift_pos`,
  `MetricGraph.complex_courant_fischer_eq_schrodingerEigval`
-/

public section

namespace MetricGraph

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace

/-- Normed additive commutative group structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
noncomputable local instance instNormedAddCommGroupFormDomain
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    NormedAddCommGroup (G.FormDomain D) := inferInstance

/-- Real inner-product space structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
noncomputable local instance instInnerProductSpaceFormDomain
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    InnerProductSpace ℝ (G.FormDomain D) := inferInstance

/-! ### 1. Bilinear Schrödinger form, potential CLM, and explicit shifted coercivity -/

/-- Edgewise product-integrability for `q ∈ G.GraphL2` and two form-domain elements `u, w`. -/
lemma integrableOn_mul_edgeRep_mul_edgeRep {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    {D : Set V} (q : G.GraphL2) (u w : G.FormDomain D) (e : BEdge) :
    IntegrableOn (fun x ↦ q e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x)
      (Ioo 0 (G.edgeLen e)) volume := by
  have hq : Integrable (q e) (volume.restrict (Ioo 0 (G.edgeLen e))) := G.integrableOn_graphL2 q e
  have hprod : ContinuousOn (fun x ↦ FormDomain.edgeRep u e x * FormDomain.edgeRep w e x)
      (Icc 0 (G.edgeLen e)) :=
    (FormDomain.continuousOn_edgeRep u e).mul (FormDomain.continuousOn_edgeRep w e)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hprod
  have hbd : ∀ᵐ x ∂volume.restrict (Ioo 0 (G.edgeLen e)),
      ‖FormDomain.edgeRep u e x * FormDomain.edgeRep w e x‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hC x (Ioo_subset_Icc_self hx)
  have hmeas : AEStronglyMeasurable
      (fun x ↦ FormDomain.edgeRep u e x * FormDomain.edgeRep w e x)
      (volume.restrict (Ioo 0 (G.edgeLen e))) :=
    (hprod.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  exact (hq.mul_bdd hmeas hbd).congr (Eventually.of_forall fun _ ↦ by ring)

section SchrodingerForm

variable {V BEdge : Type*} [Fintype BEdge]

/-- Quantitative bilinear potential-and-vertex coupling weight
`A_q = ∑_{v ∉ D} |α v| + √(G.totalLen) * ‖q‖`. -/
noncomputable def schrodingerWeight [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) : ℝ :=
  let _ := Fintype.ofFinite V
  @Finset.sum V ℝ _ (Finset.univ.filter fun v ↦ @decide (v ∉ D) (Classical.dec _))
    (fun v ↦ |α v|) + Real.sqrt G.totalLen * ‖q‖

lemma schrodingerWeight_def [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) :
    G.schrodingerWeight D α q =
      let _ := Fintype.ofFinite V
      @Finset.sum V ℝ _ (Finset.univ.filter fun v ↦ @decide (v ∉ D) (Classical.dec _))
        (fun v ↦ |α v|) + Real.sqrt G.totalLen * ‖q‖ := by
  rfl

lemma schrodingerWeight_nonneg [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) :
    0 ≤ G.schrodingerWeight D α q := by
  let _ := Fintype.ofFinite V
  rw [schrodingerWeight_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg q))

/-- Explicit coercivity shift constant `c(q) = A_q * (max_e ℓ_e⁻¹ + 2(A_q + 1)) + 1`. -/
noncomputable def schrodingerShift [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) : ℝ :=
  G.schrodingerWeight D α q *
    (G.maxInvEdgeLen + 2 * (G.schrodingerWeight D α q + 1)) + 1

lemma schrodingerShift_def [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) :
    G.schrodingerShift D α q =
      G.schrodingerWeight D α q *
        (G.maxInvEdgeLen + 2 * (G.schrodingerWeight D α q + 1)) + 1 := by
  rfl

lemma one_le_schrodingerShift [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) :
    1 ≤ G.schrodingerShift D α q := by
  have hw := G.schrodingerWeight_nonneg D α q
  have hm := G.maxInvEdgeLen_nonneg
  rw [schrodingerShift_def]
  nlinarith

private lemma abs_potential_add_vertex_le [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) (u w : G.FormDomain D) :
    let _ := Fintype.ofFinite V
    |(∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        q e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x) +
      (@Finset.sum V ℝ _ (Finset.univ.filter fun v ↦ @decide (v ∉ D) (Classical.dec _))
        fun v ↦ α v * FormDomain.vertexVal u v * FormDomain.vertexVal w v)| ≤
      G.schrodingerWeight D α q * FormDomain.supNorm u * FormDomain.supNorm w := by
  let _ := Fintype.ofFinite V
  have h1 : |∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
      q e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x| ≤
      Real.sqrt G.totalLen * ‖q‖ * (FormDomain.supNorm u * FormDomain.supNorm w) := by
    have hsum : |∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        q e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x| ≤
        (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), |q e x|) *
          (FormDomain.supNorm u * FormDomain.supNorm w) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
      have hpoint : ∀ᵐ x ∂volume.restrict (Ioo 0 (G.edgeLen e)),
          |q e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x| ≤
            |q e x| * (FormDomain.supNorm u * FormDomain.supNorm w) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [abs_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (FormDomain.abs_edgeRep_le_supNorm u e (Ioo_subset_Icc_self hx))
            (FormDomain.abs_edgeRep_le_supNorm w e (Ioo_subset_Icc_self hx))
            (abs_nonneg _) (FormDomain.supNorm_nonneg u)) (abs_nonneg _)
      calc
        |∫ x in Ioo 0 (G.edgeLen e),
            q e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x|
          ≤ ∫ x in Ioo 0 (G.edgeLen e),
              |q e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x in Ioo 0 (G.edgeLen e),
              |q e x| * (FormDomain.supNorm u * FormDomain.supNorm w) :=
            integral_mono_ae (integrableOn_mul_edgeRep_mul_edgeRep q u w e).abs
              ((G.integrableOn_graphL2 q e).abs.mul_const _) hpoint
        _ = (∫ x in Ioo 0 (G.edgeLen e), |q e x|) *
              (FormDomain.supNorm u * FormDomain.supNorm w) :=
            integral_mul_const _ _
    exact hsum.trans (mul_le_mul_of_nonneg_right (G.sum_integral_abs_le_sqrt_totalLen_mul_norm q)
      (mul_nonneg (FormDomain.supNorm_nonneg u) (FormDomain.supNorm_nonneg w)))
  have h2 : |@Finset.sum V ℝ _
      (Finset.univ.filter fun v ↦ @decide (v ∉ D) (Classical.dec _))
      (fun v ↦ α v * FormDomain.vertexVal u v * FormDomain.vertexVal w v)| ≤
      (@Finset.sum V ℝ _ (Finset.univ.filter fun v ↦ @decide (v ∉ D) (Classical.dec _))
        fun v ↦ |α v|) * (FormDomain.supNorm u * FormDomain.supNorm w) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (FormDomain.abs_vertexVal_le_supNorm u v)
        (FormDomain.abs_vertexVal_le_supNorm w v) (abs_nonneg _) (FormDomain.supNorm_nonneg u))
      (abs_nonneg _)
  calc
    |(∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        q e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x) +
      (@Finset.sum V ℝ _ (Finset.univ.filter fun v ↦ @decide (v ∉ D) (Classical.dec _))
        fun v ↦ α v * FormDomain.vertexVal u v * FormDomain.vertexVal w v)|
      ≤ |∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
          q e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x| +
        |@Finset.sum V ℝ _ (Finset.univ.filter fun v ↦ @decide (v ∉ D) (Classical.dec _))
          (fun v ↦ α v * FormDomain.vertexVal u v * FormDomain.vertexVal w v)| :=
        abs_add_le _ _
    _ ≤ G.schrodingerWeight D α q * FormDomain.supNorm u * FormDomain.supNorm w := by
        rw [schrodingerWeight_def]; linarith

private lemma supNorm_mul_supNorm_le {G : MetricGraph V BEdge Empty} {D : Set V}
    (u w : G.FormDomain D) :
    FormDomain.supNorm u * FormDomain.supNorm w ≤ (G.maxInvEdgeLen + 1) * (‖u‖ * ‖w‖) := by
  have hsu := FormDomain.supNorm_le_mul_norm u
  have hsw := FormDomain.supNorm_le_mul_norm w
  have hsq : Real.sqrt (G.maxInvEdgeLen + 1) * Real.sqrt (G.maxInvEdgeLen + 1) =
      G.maxInvEdgeLen + 1 :=
    Real.mul_self_sqrt (by linarith [G.maxInvEdgeLen_nonneg])
  exact (mul_le_mul hsu hsw (FormDomain.supNorm_nonneg w)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))).trans_eq
    (by linear_combination (‖u‖ * ‖w‖) * hsq)

private noncomputable def potentialBilinearFun (G : MetricGraph V BEdge Empty) (D : Set V)
    (q : G.GraphL2) (u w : G.FormDomain D) : ℝ :=
  ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
    q e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x

private lemma potentialBilinearFun_add_right (G : MetricGraph V BEdge Empty) (D : Set V)
    (q : G.GraphL2) (u w₁ w₂ : G.FormDomain D) :
    potentialBilinearFun G D q u (w₁ + w₂) =
      potentialBilinearFun G D q u w₁ + potentialBilinearFun G D q u w₂ := by
  simp only [potentialBilinearFun, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← integral_add (integrableOn_mul_edgeRep_mul_edgeRep q u w₁ e)
    (integrableOn_mul_edgeRep_mul_edgeRep q u w₂ e)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [FormDomain.edgeRep_add]; ring)

private lemma potentialBilinearFun_smul_right (G : MetricGraph V BEdge Empty) (D : Set V)
    (q : G.GraphL2) (u : G.FormDomain D) (c : ℝ) (w : G.FormDomain D) :
    potentialBilinearFun G D q u (c • w) = c • potentialBilinearFun G D q u w := by
  simp only [potentialBilinearFun, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← integral_const_mul]
  exact integral_congr_ae
    (Eventually.of_forall fun x ↦ by simp only [FormDomain.edgeRep_smul]; ring)

private lemma potentialBilinearFun_symm (G : MetricGraph V BEdge Empty) (D : Set V)
    (q : G.GraphL2) (u w : G.FormDomain D) :
    potentialBilinearFun G D q u w = potentialBilinearFun G D q w u :=
  Finset.sum_congr rfl fun _ _ ↦ integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

private noncomputable def potentialBilinearLinear (G : MetricGraph V BEdge Empty) (D : Set V)
    (q : G.GraphL2) : G.FormDomain D →ₗ[ℝ] G.FormDomain D →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (potentialBilinearFun G D q)
    (fun u₁ u₂ w ↦ by
      rw [potentialBilinearFun_symm, potentialBilinearFun_add_right,
        potentialBilinearFun_symm G D q w u₁, potentialBilinearFun_symm G D q w u₂])
    (fun c u w ↦ by
      rw [potentialBilinearFun_symm, potentialBilinearFun_smul_right,
        potentialBilinearFun_symm G D q w u])
    (potentialBilinearFun_add_right G D q)
    (fun c u w ↦ potentialBilinearFun_smul_right G D q u c w)

private lemma abs_potentialBilinearFun_le [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (q : G.GraphL2) (u w : G.FormDomain D) :
    |potentialBilinearFun G D q u w| ≤
      Real.sqrt G.totalLen * (G.maxInvEdgeLen + 1) * ‖q‖ * ‖u‖ * ‖w‖ := by
  let _ := Fintype.ofFinite V
  have h1 := abs_potential_add_vertex_le G D (fun _ ↦ 0) q u w
  have h0 : G.schrodingerWeight D (fun _ ↦ 0) q = Real.sqrt G.totalLen * ‖q‖ := by
    simp [schrodingerWeight_def]
  rw [h0] at h1
  simp only [zero_mul, Finset.sum_const_zero, add_zero] at h1
  calc
    |potentialBilinearFun G D q u w|
      ≤ Real.sqrt G.totalLen * ‖q‖ * (FormDomain.supNorm u * FormDomain.supNorm w) := by
        simpa only [potentialBilinearFun, mul_assoc] using h1
    _ ≤ Real.sqrt G.totalLen * ‖q‖ * ((G.maxInvEdgeLen + 1) * (‖u‖ * ‖w‖)) :=
        mul_le_mul_of_nonneg_left (supNorm_mul_supNorm_le u w) (by positivity)
    _ = Real.sqrt G.totalLen * (G.maxInvEdgeLen + 1) * ‖q‖ * ‖u‖ * ‖w‖ := by ring

/-- Continuous symmetric bilinear Schrödinger form on `G.FormDomain D` with real potential
`q : G.GraphL2` and real vertex $\delta$-couplings `α : V → ℝ`:
$\mathfrak{a}_q(u, w) = \langle u', w'\rangle_{L^2} + \sum_e \int_0^{\ell_e} q_e u_e w_e\,dx
  + \sum_{v \notin D} \alpha_v u(v) w(v)$. -/
noncomputable def schrodingerForm [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) :
    G.FormDomain D →L[ℝ] G.FormDomain D →L[ℝ] ℝ :=
  let _ := Fintype.ofFinite V
  ((innerSL ℝ (E := G.GraphL2)).bilinearComp
      (FormDomain.toDerivL2 (G := G) (D := D)) (FormDomain.toDerivL2 (G := G) (D := D)) :
      G.FormDomain D →L[ℝ] G.FormDomain D →L[ℝ] ℝ) +
    (potentialBilinearLinear G D q).mkContinuousOfOneSidedBound
      (Real.sqrt G.totalLen * (G.maxInvEdgeLen + 1) * ‖q‖)
      (fun u w ↦ (le_abs_self _).trans (abs_potentialBilinearFun_le G D q u w)) +
    @Finset.sum V (G.FormDomain D →L[ℝ] G.FormDomain D →L[ℝ] ℝ) _
      (Finset.univ.filter fun v ↦ @decide (v ∉ D) (Classical.dec _))
      fun v ↦ α v • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
        (FormDomain.vertexValL (G := G) (D := D) v)
        (FormDomain.vertexValL (G := G) (D := D) v)

private lemma schrodingerForm_apply_raw [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) (u w : G.FormDomain D) :
    let _ := Fintype.ofFinite V
    G.schrodingerForm D α q u w =
      ⟪FormDomain.toDerivL2 u, FormDomain.toDerivL2 w⟫_ℝ +
        (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
          q e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x) +
        @Finset.sum V ℝ _ (Finset.univ.filter fun v ↦ @decide (v ∉ D) (Classical.dec _))
          fun v ↦ α v * FormDomain.vertexVal u v * FormDomain.vertexVal w v := by
  let _ := Fintype.ofFinite V
  simp only [schrodingerForm, add_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, smul_eq_mul, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    LinearMap.mkContinuousOfOneSidedBound_apply, potentialBilinearLinear, LinearMap.mk₂_apply,
    potentialBilinearFun, ContinuousLinearMap.mul_apply', FormDomain.vertexValL_apply, mul_assoc]

/-- Evaluation formula for `G.schrodingerForm D α q u w`. -/
@[simp, grind =]
lemma schrodingerForm_apply [Fintype V] (G : MetricGraph V BEdge Empty) (D : Set V)
    [DecidablePred (· ∈ D)] (α : V → ℝ) (q : G.GraphL2) (u w : G.FormDomain D) :
    G.schrodingerForm D α q u w =
      ⟪FormDomain.toDerivL2 u, FormDomain.toDerivL2 w⟫_ℝ +
        (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
          q e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x) +
        ∑ v ∈ Finset.univ.filter (· ∉ D),
          α v * FormDomain.vertexVal u v * FormDomain.vertexVal w v := by
  have hV : Fintype.ofFinite V = ‹Fintype V› := Subsingleton.elim _ _
  rw [schrodingerForm_apply_raw]
  congr 1
  rw [hV]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext v
  simp

/-- Symmetry of the Schrödinger bilinear form `G.schrodingerForm D α q`. -/
theorem schrodingerForm_symm [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) (u w : G.FormDomain D) :
    G.schrodingerForm D α q u w = G.schrodingerForm D α q w u := by
  let _ := Fintype.ofFinite V
  rw [schrodingerForm_apply_raw, schrodingerForm_apply_raw, real_inner_comm]
  congr 1
  · congr 1
    exact potentialBilinearFun_symm G D q u w
  · refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Difference of two Schrödinger forms cancels both derivative and vertex $\delta$-terms:
`a_{q₁}(u, w) - a_{q₂}(u, w) = ∑ e, ∫ (q₁ - q₂)_e u_e w_e`. -/
theorem schrodingerForm_sub [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q₁ q₂ : G.GraphL2) (u w : G.FormDomain D) :
    G.schrodingerForm D α q₁ u w - G.schrodingerForm D α q₂ u w =
      ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        (q₁ - q₂) e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x := by
  let _ := Fintype.ofFinite V
  rw [schrodingerForm_apply_raw, schrodingerForm_apply_raw]
  have hsub : (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        q₁ e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x) -
      (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        q₂ e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x) =
      ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        (q₁ - q₂) e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← integral_sub (integrableOn_mul_edgeRep_mul_edgeRep q₁ u w e)
      (integrableOn_mul_edgeRep_mul_edgeRep q₂ u w e)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (q₁ e) (q₂ e)] with x hx
    change q₁ e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x -
      q₂ e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x =
      (q₁ e - q₂ e) x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x
    rw [hx, Pi.sub_apply]
    ring
  linarith

/-- On the diagonal, the difference of two Schrödinger forms is the $L^2$ pairing with `sqToL2 u`:
`a_{q₁}(u, u) - a_{q₂}(u, u) = ⟪q₁ - q₂, FormDomain.sqToL2 u⟫_ℝ`. -/
theorem schrodingerForm_sub_self [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q₁ q₂ : G.GraphL2) (u : G.FormDomain D) :
    G.schrodingerForm D α q₁ u u - G.schrodingerForm D α q₂ u u =
      ⟪q₁ - q₂, FormDomain.sqToL2 u⟫_ℝ := by
  rw [G.schrodingerForm_sub D α q₁ q₂ u u, FormDomain.inner_sqToL2_eq_sum (q₁ - q₂) u]
  refine Finset.sum_congr rfl fun e _ ↦
    integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- Shifted continuous symmetric bilinear Schrödinger form
$b_{q,c}(u, w) = \mathfrak{a}_q(u, w) + c \langle u, w\rangle_{L^2}$. -/
noncomputable def shiftedSchrodingerForm [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) (c : ℝ) :
    G.FormDomain D →L[ℝ] G.FormDomain D →L[ℝ] ℝ :=
  G.schrodingerForm D α q +
    c • ((innerSL ℝ (E := G.GraphL2)).bilinearComp
      (FormDomain.toL2 (G := G) (D := D)) (FormDomain.toL2 (G := G) (D := D)) :
      G.FormDomain D →L[ℝ] G.FormDomain D →L[ℝ] ℝ)

lemma shiftedSchrodingerForm_def [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) (c : ℝ) :
    G.shiftedSchrodingerForm D α q c =
      G.schrodingerForm D α q +
        c • ((innerSL ℝ (E := G.GraphL2)).bilinearComp
          (FormDomain.toL2 (G := G) (D := D)) (FormDomain.toL2 (G := G) (D := D)) :
          G.FormDomain D →L[ℝ] G.FormDomain D →L[ℝ] ℝ) := by
  rfl

@[simp, grind =]
lemma shiftedSchrodingerForm_apply [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) (c : ℝ) (u w : G.FormDomain D) :
    G.shiftedSchrodingerForm D α q c u w =
      G.schrodingerForm D α q u w + c * ⟪FormDomain.toL2 u, FormDomain.toL2 w⟫_ℝ := by
  rw [shiftedSchrodingerForm_def]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]

theorem shiftedSchrodingerForm_symm [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) (c : ℝ) (u w : G.FormDomain D) :
    G.shiftedSchrodingerForm D α q c u w = G.shiftedSchrodingerForm D α q c w u := by
  rw [shiftedSchrodingerForm_apply, shiftedSchrodingerForm_apply,
    G.schrodingerForm_symm D α q u w, real_inner_comm]

/-- Quantitative lower bound for the Schrödinger form:
`(1 / 2) * ‖u‖² ≤ shiftedSchrodingerForm G D α q c u u` whenever
`G.schrodingerShift D α q ≤ c`. -/
theorem half_norm_sq_le_shiftedSchrodingerForm [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) (q : G.GraphL2) {c : ℝ}
    (hc : G.schrodingerShift D α q ≤ c) (u : G.FormDomain D) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ G.shiftedSchrodingerForm D α q c u u := by
  let _ := Fintype.ofFinite V
  have hA : 0 ≤ G.schrodingerWeight D α q := G.schrodingerWeight_nonneg D α q
  have hη : 0 < (2 * (G.schrodingerWeight D α q + 1))⁻¹ := by positivity
  have htrace := FormDomain.sq_supNorm_le u hη
  rw [inv_inv] at htrace
  have hbound : -(G.schrodingerWeight D α q * (FormDomain.supNorm u) ^ 2) ≤
      (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        q e x * FormDomain.edgeRep u e x * FormDomain.edgeRep u e x) +
      (@Finset.sum V ℝ _ (Finset.univ.filter fun v ↦ @decide (v ∉ D) (Classical.dec _))
        fun v ↦ α v * FormDomain.vertexVal u v * FormDomain.vertexVal u v) := by
    have h := (abs_le.mp (abs_potential_add_vertex_le G D α q u u)).1
    simpa only [sq, mul_assoc] using h
  have hAη : G.schrodingerWeight D α q * (2 * (G.schrodingerWeight D α q + 1))⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  rw [shiftedSchrodingerForm_apply, schrodingerForm_apply_raw,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, FormDomain.norm_sq_eq_add]
  have hmul := mul_le_mul_of_nonneg_left htrace hA
  have hA_d : G.schrodingerWeight D α q * ((2 * (G.schrodingerWeight D α q + 1))⁻¹ *
      ‖FormDomain.toDerivL2 u‖ ^ 2) ≤ (1 / 2 : ℝ) * ‖FormDomain.toDerivL2 u‖ ^ 2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hAη (sq_nonneg _)
  have hc_ge : G.schrodingerWeight D α q * (G.maxInvEdgeLen +
      2 * (G.schrodingerWeight D α q + 1)) + 1 ≤ c := hc
  have hc_mul : (G.schrodingerWeight D α q * (G.maxInvEdgeLen +
      2 * (G.schrodingerWeight D α q + 1)) + 1) * ‖FormDomain.toL2 u‖ ^ 2 ≤
      c * ‖FormDomain.toL2 u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hc_ge (sq_nonneg _)
  linarith [sq_nonneg ‖FormDomain.toL2 u‖, sq_nonneg ‖FormDomain.toDerivL2 u‖]

/-- **Shifted coercivity**: for every `c ≥ G.schrodingerShift D α q`,
`G.shiftedSchrodingerForm D α q c` is coercive with coercivity constant `1 / 2`. -/
theorem isCoercive_shiftedSchrodingerForm [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) {c : ℝ}
    (hc : G.schrodingerShift D α q ≤ c) :
    IsCoercive (G.shiftedSchrodingerForm D α q c) :=
  ⟨1 / 2, by norm_num, fun u ↦ by
    simpa only [sq, mul_assoc] using G.half_norm_sq_le_shiftedSchrodingerForm D α q hc u⟩

/-- Continuous linear map `q ↦ G.schrodingerForm D α q - G.schrodingerForm D α 0` representing the
potential bilinear perturbation. -/
noncomputable def potentialFormCLM [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) :
    G.GraphL2 →L[ℝ] G.FormDomain D →L[ℝ] G.FormDomain D →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun q ↦ G.schrodingerForm D α q - G.schrodingerForm D α 0
      map_add' := fun q₁ q₂ ↦ by
        ext u w
        change G.schrodingerForm D α (q₁ + q₂) u w - G.schrodingerForm D α 0 u w =
          (G.schrodingerForm D α q₁ u w - G.schrodingerForm D α 0 u w) +
          (G.schrodingerForm D α q₂ u w - G.schrodingerForm D α 0 u w)
        rw [G.schrodingerForm_sub D α (q₁ + q₂) 0 u w,
          G.schrodingerForm_sub D α q₁ 0 u w, G.schrodingerForm_sub D α q₂ 0 u w,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [sub_zero, sub_zero, sub_zero,
          ← integral_add (integrableOn_mul_edgeRep_mul_edgeRep q₁ u w e)
            (integrableOn_mul_edgeRep_mul_edgeRep q₂ u w e)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (q₁ e) (q₂ e)] with x hx
        change (q₁ e + q₂ e) x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x = _
        rw [hx, Pi.add_apply]
        ring
      map_smul' := fun c q ↦ by
        ext u w
        change G.schrodingerForm D α (c • q) u w - G.schrodingerForm D α 0 u w =
          c * (G.schrodingerForm D α q u w - G.schrodingerForm D α 0 u w)
        rw [G.schrodingerForm_sub D α (c • q) 0 u w,
          G.schrodingerForm_sub D α q 0 u w, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [sub_zero, sub_zero, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c (q e)] with x hx
        change (c • q e) x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x = _
        rw [hx, Pi.smul_apply, smul_eq_mul]
        ring }
    (Real.sqrt G.totalLen * (G.maxInvEdgeLen + 1))
    (fun q ↦ by
      have hC0 : 0 ≤ Real.sqrt G.totalLen * (G.maxInvEdgeLen + 1) :=
        mul_nonneg (Real.sqrt_nonneg _) (by linarith [G.maxInvEdgeLen_nonneg])
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (norm_nonneg q)) fun u ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg hC0 (norm_nonneg q)) (norm_nonneg u)) fun w ↦ ?_
      change |G.schrodingerForm D α q u w - G.schrodingerForm D α 0 u w| ≤ _
      rw [G.schrodingerForm_sub D α q 0 u w, sub_zero]
      exact abs_potentialBilinearFun_le G D q u w)

@[simp, grind =]
lemma potentialFormCLM_apply [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ)
    (q : G.GraphL2) (u : G.FormDomain D) (w : G.FormDomain D) :
    G.potentialFormCLM D α q u w =
      G.schrodingerForm D α q u w - G.schrodingerForm D α 0 u w := by
  rw [potentialFormCLM, LinearMap.mkContinuous_apply]
  rfl

lemma schrodingerForm_eq_zero_add_potentialFormCLM [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) (q : G.GraphL2) :
    G.schrodingerForm D α q = G.schrodingerForm D α 0 + G.potentialFormCLM D α q := by
  ext u w
  simp

/-- Continuous norm estimate for the Schrödinger bilinear form. -/
theorem abs_schrodingerForm_le [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) (u w : G.FormDomain D) :
    |G.schrodingerForm D α q u w| ≤
      (1 + G.schrodingerWeight D α q * (G.maxInvEdgeLen + 1)) * ‖u‖ * ‖w‖ := by
  let _ := Fintype.ofFinite V
  rw [schrodingerForm_apply_raw, add_assoc]
  have hd : |⟪FormDomain.toDerivL2 u, FormDomain.toDerivL2 w⟫_ℝ| ≤ ‖u‖ * ‖w‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (FormDomain.norm_toDerivL2_le u) (FormDomain.norm_toDerivL2_le w)
        (norm_nonneg _) (norm_nonneg u))
  have hpv : |(∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        q e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x) +
      (@Finset.sum V ℝ _ (Finset.univ.filter fun v ↦ @decide (v ∉ D) (Classical.dec _))
        fun v ↦ α v * FormDomain.vertexVal u v * FormDomain.vertexVal w v)| ≤
      G.schrodingerWeight D α q * (G.maxInvEdgeLen + 1) * ‖u‖ * ‖w‖ := by
    calc
      |(∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
          q e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x) +
        (@Finset.sum V ℝ _ (Finset.univ.filter fun v ↦ @decide (v ∉ D) (Classical.dec _))
          fun v ↦ α v * FormDomain.vertexVal u v * FormDomain.vertexVal w v)|
        ≤ G.schrodingerWeight D α q * (FormDomain.supNorm u * FormDomain.supNorm w) := by
          simpa only [mul_assoc] using abs_potential_add_vertex_le G D α q u w
      _ ≤ G.schrodingerWeight D α q * ((G.maxInvEdgeLen + 1) * (‖u‖ * ‖w‖)) :=
          mul_le_mul_of_nonneg_left (supNorm_mul_supNorm_le u w)
            (G.schrodingerWeight_nonneg D α q)
      _ = G.schrodingerWeight D α q * (G.maxInvEdgeLen + 1) * ‖u‖ * ‖w‖ := by ring
  exact (abs_add_le _ _).trans (by linarith)

/-! ### 2. Shifted compact self-adjoint Schrödinger resolvent -/

/-- Shifted resolvent operator $(\mathcal{L}(q) + c)^{-1} : L^2(\Gamma) \to L^2(\Gamma)$ for
`c ≥ G.schrodingerShift D α q`, defined via the Lax--Milgram solution operator of
`G.shiftedSchrodingerForm D α q c`. -/
noncomputable def schrodingerResolvent [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) {c : ℝ} (hc : G.schrodingerShift D α q ≤ c) :
    G.GraphL2 →L[ℝ] G.GraphL2 :=
  (G.isCoercive_shiftedSchrodingerForm D α q hc).formSolutionOperator FormDomain.toL2

lemma schrodingerResolvent_def [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) {c : ℝ} (hc : G.schrodingerShift D α q ≤ c) :
    G.schrodingerResolvent D α q hc =
      (G.isCoercive_shiftedSchrodingerForm D α q hc).formSolutionOperator FormDomain.toL2 := by
  rfl

/-- The shifted Schrödinger resolvent `G.schrodingerResolvent D α q hc` is compact on `G.GraphL2`.
-/
theorem isCompactOperator_schrodingerResolvent [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) (q : G.GraphL2) {c : ℝ} (hc : G.schrodingerShift D α q ≤ c) :
    IsCompactOperator (G.schrodingerResolvent D α q hc) :=
  (G.isCoercive_shiftedSchrodingerForm D α q hc).isCompactOperator_formSolutionOperator
    FormDomain.isCompactOperator_toL2

/-- The shifted Schrödinger resolvent `G.schrodingerResolvent D α q hc` is self-adjoint on
`G.GraphL2`. -/
theorem isSelfAdjoint_schrodingerResolvent [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) (q : G.GraphL2) {c : ℝ} (hc : G.schrodingerShift D α q ≤ c) :
    IsSelfAdjoint (G.schrodingerResolvent D α q hc) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    ((G.isCoercive_shiftedSchrodingerForm D α q hc).isSymmetric_formSolutionOperator
      FormDomain.toL2 (G.shiftedSchrodingerForm_symm D α q c))

/-- Action of the shifted resolvent on any variational eigenfunction: if `u ∈ G.FormDomain D`
satisfies `a_q(u, w) = lam * ⟪J u, J w⟫` for all `w`, then
`R_c(J u) = (lam + c)⁻¹ • J u`. -/
theorem schrodingerResolvent_apply_eigvec [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) (q : G.GraphL2) {c : ℝ} (hc : G.schrodingerShift D α q ≤ c)
    {u : G.FormDomain D} {lam : ℝ}
    (hu : ∀ w : G.FormDomain D,
      G.schrodingerForm D α q u w = lam * ⟪FormDomain.toL2 u, FormDomain.toL2 w⟫_ℝ) :
    G.schrodingerResolvent D α q hc (FormDomain.toL2 u) = (lam + c)⁻¹ • FormDomain.toL2 u := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  · have hB := G.isCoercive_shiftedSchrodingerForm D α q hc
    have hcoerc := G.half_norm_sq_le_shiftedSchrodingerForm D α q hc u
    rw [G.shiftedSchrodingerForm_apply, hu u, real_inner_self_eq_norm_sq] at hcoerc
    have hpos_u : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    have hpos_j : 0 < ‖FormDomain.toL2 u‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr fun hJ ↦
        hu0 (FormDomain.injective_toL2
          (hJ.trans (map_zero (FormDomain.toL2 (G := G) (D := D))).symm)))
    have hpos_lc : 0 < lam + c := by
      by_contra hle
      have hnonpos : (lam + c) * ‖FormDomain.toL2 u‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hpos_j.le
      linarith
    have hsol : (lam + c)⁻¹ • u = hB.formSolutionMap FormDomain.toL2 (FormDomain.toL2 u) := by
      refine hB.eq_formSolutionMap FormDomain.toL2 fun w ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul, G.shiftedSchrodingerForm_apply, hu w, ← add_mul,
        inv_mul_cancel_left₀ hpos_lc.ne']
    rw [schrodingerResolvent_def, hB.formSolutionOperator_apply, ← hsol, map_smul]

end SchrodingerForm

/-! ### 3. Courant--Fischer min--max eigenvalues and Hilbert eigenbasis -/

section VariationalSpectrum

variable {V BEdge : Type*} [Fintype BEdge]

/-- Nonzero elements of `G.FormDomain D` have strictly positive squared $L^2$ norm. -/
lemma norm_toL2_sq_pos {G : MetricGraph V BEdge Empty} {D : Set V}
    {u : G.FormDomain D} (hu : u ≠ 0) :
    0 < ‖FormDomain.toL2 u‖ ^ 2 :=
  sq_pos_of_pos (norm_pos_iff.mpr fun hJ ↦
    hu (FormDomain.injective_toL2
      (hJ.trans (map_zero (FormDomain.toL2 (G := G) (D := D))).symm)))

/-- Ordered `0`-indexed variational eigenvalues `λ_0(q) ≤ λ_1(q) ≤ ⋯` of `G.schrodingerForm D α q`
defined directly by the Courant--Fischer min--max formula over `(k + 1)`-dimensional real subspaces
of `G.FormDomain D` (`0` when `BEdge` is empty). -/
noncomputable def schrodingerEigval [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) (k : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ E : Submodule ℝ (G.FormDomain D), Module.finrank ℝ E = k + 1 ∧
    r = sSup { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
      s = G.schrodingerForm D α q u u / ‖FormDomain.toL2 u‖ ^ 2 } }

lemma schrodingerEigval_def [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) (k : ℕ) :
    G.schrodingerEigval D α q k =
      sInf { r : ℝ | ∃ E : Submodule ℝ (G.FormDomain D), Module.finrank ℝ E = k + 1 ∧
        r = sSup { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
          s = G.schrodingerForm D α q u u / ‖FormDomain.toL2 u‖ ^ 2 } } := by
  rfl

/-- The Rayleigh quotient set of `G.schrodingerForm D α q` on any finite-dimensional subspace
`E ⊆ G.FormDomain D` is bounded above. -/
lemma bddAbove_rayleigh_on_finiteDimensional [Finite V]
    {G : MetricGraph V BEdge Empty} {D : Set V} {α : V → ℝ} {q : G.GraphL2}
    (E : Submodule ℝ (G.FormDomain D)) [FiniteDimensional ℝ E] :
    BddAbove { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
      s = G.schrodingerForm D α q u u / ‖FormDomain.toL2 u‖ ^ 2 } := by
  let S : Set E := Metric.sphere 0 1
  have hS_cpt : IsCompact S := isCompact_sphere 0 1
  rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
  · refine ⟨0, ?_⟩
    rintro _ ⟨u, huE, hu0, rfl⟩
    let y : E := ⟨u, huE⟩
    have hy : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr (Subtype.coe_ne_coe.mp hu0)
    have hmem : ‖y‖⁻¹ • y ∈ S := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hy]
    rw [hS_emp] at hmem
    exact hmem.elim
  · have hcont : ContinuousOn
        (fun x : E ↦ ‖x.val‖ ^ 2 * (‖FormDomain.toL2 x.val‖ ^ 2)⁻¹) S := by
      refine ContinuousOn.mul ((continuous_norm.comp continuous_subtypeVal).pow 2).continuousOn ?_
      refine ContinuousOn.inv₀ ?_ ?_
      · exact ((continuous_norm.comp
          (FormDomain.toL2.continuous.comp continuous_subtypeVal)).pow 2).continuousOn
      · intro x hx
        have hx0 : x.val ≠ 0 := by
          intro h0
          have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
          have hx0' : x = 0 := Subtype.ext h0
          rw [hx0', norm_zero] at hx1
          norm_num at hx1
        exact (norm_toL2_sq_pos hx0).ne'
    obtain ⟨x₀, -, hx₀⟩ := hS_cpt.exists_isMaxOn hS_ne hcont
    let C₀ := 1 + G.schrodingerWeight D α q * (G.maxInvEdgeLen + 1)
    have hC₀ : 0 ≤ C₀ :=
      add_nonneg zero_le_one (mul_nonneg (G.schrodingerWeight_nonneg D α q)
        (add_nonneg G.maxInvEdgeLen_nonneg zero_le_one))
    refine ⟨C₀ * (‖x₀.val‖ ^ 2 * (‖FormDomain.toL2 x₀.val‖ ^ 2)⁻¹), ?_⟩
    rintro _ ⟨u, huE, hu0, rfl⟩
    let y : E := ⟨u, huE⟩
    have hy : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr (Subtype.coe_ne_coe.mp hu0)
    let z : E := ‖y‖⁻¹ • y
    have hzS : z ∈ S := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hy]
    have hz1 : z.val = ‖y‖⁻¹ • u := Submodule.coe_smul ‖y‖⁻¹ y
    have hratio : ‖u‖ ^ 2 / ‖FormDomain.toL2 u‖ ^ 2 ≤
        ‖x₀.val‖ ^ 2 * (‖FormDomain.toL2 x₀.val‖ ^ 2)⁻¹ := by
      have hnum : ‖z.val‖ ^ 2 = (‖y‖⁻¹) ^ 2 * ‖u‖ ^ 2 := by
        rw [hz1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hden : ‖FormDomain.toL2 z.val‖ ^ 2 = (‖y‖⁻¹) ^ 2 * ‖FormDomain.toL2 u‖ ^ 2 := by
        rw [hz1, ContinuousLinearMap.map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hinv2 : (‖y‖⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hy)
      have heq : ‖u‖ ^ 2 / ‖FormDomain.toL2 u‖ ^ 2 =
          ‖z.val‖ ^ 2 * (‖FormDomain.toL2 z.val‖ ^ 2)⁻¹ := by
        rw [hnum, hden, ← div_eq_mul_inv, mul_div_mul_left _ _ hinv2]
      rw [heq]
      exact hx₀ hzS
    have hform_u : G.schrodingerForm D α q u u ≤ C₀ * ‖u‖ ^ 2 := by
      have habs := (le_abs_self _).trans (G.abs_schrodingerForm_le D α q u u)
      simpa only [sq, mul_assoc] using habs
    calc
      G.schrodingerForm D α q u u / ‖FormDomain.toL2 u‖ ^ 2
        ≤ (C₀ * ‖u‖ ^ 2) / ‖FormDomain.toL2 u‖ ^ 2 :=
          div_le_div_of_nonneg_right hform_u (sq_nonneg _)
      _ = C₀ * (‖u‖ ^ 2 / ‖FormDomain.toL2 u‖ ^ 2) := mul_div_assoc C₀ _ _
      _ ≤ C₀ * (‖x₀.val‖ ^ 2 * (‖FormDomain.toL2 x₀.val‖ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hratio hC₀

private lemma lower_bound_shiftedForm_of_ortho_basis {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (hsymm : ∀ u v : V, B u v = B v u)
    {J : V →L[ℝ] H} {basis : HilbertBasis ℕ ℝ H} {eigval : ℕ → ℝ}
    (hpos : ∀ n, 0 < eigval n) (hmono : Monotone eigval)
    (hsum : ∀ x : H, HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr x n • basis n)
      (hB.formSolutionOperator J x))
    {k : ℕ} {u : V} (horth : ∀ j < k, ⟪basis j, J u⟫_ℝ = 0) :
    eigval k * ‖J u‖ ^ 2 ≤ B u u := by
  set x : H := J u
  rcases eq_or_ne x 0 with hx0 | hx0
  · rw [hx0, norm_zero, sq, mul_zero, mul_zero]
    obtain ⟨γ, hγ, hcoerc⟩ := hB
    exact (mul_nonneg (mul_nonneg hγ.le (norm_nonneg u)) (norm_nonneg u)).trans (hcoerc u)
  · let w : V := hB.formSolutionMap J x
    have hBwu : B w u = ‖x‖ ^ 2 := by
      rw [hB.apply_formSolutionMap, real_inner_self_eq_norm_sq]
    have hBww : B w w = ⟪x, hB.formSolutionOperator J x⟫_ℝ := by
      rw [hB.apply_formSolutionMap, hB.formSolutionOperator_apply]
    have hBuw : B u w = B w u := hsymm u w
    have hcs : (B w u) ^ 2 ≤ B u u * B w w := by
      obtain ⟨γ, hγ, hcoerc⟩ := hB
      have hquad (t : ℝ) : 0 ≤ B (t • w - u) (t • w - u) :=
        (mul_nonneg (mul_nonneg hγ.le (norm_nonneg _)) (norm_nonneg _)).trans (hcoerc _)
      by_cases hww0 : B w w = 0
      · have h0 : B w u = 0 := by
          by_contra hne
          have hq := hquad ((B u u + 1) / (2 * B w u))
          simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hBuw, hww0,
            mul_zero, zero_sub] at hq
          have hcalc : (B u u + 1) / (2 * B w u) * -B w u -
              ((B u u + 1) / (2 * B w u) * B w u - B u u) = -1 := by
            field_simp [hne]
            ring
          linarith
        rw [h0, hww0]
        simp
      · have hww_pos : 0 < B w w := lt_of_le_of_ne
          ((mul_nonneg (mul_nonneg hγ.le (norm_nonneg w)) (norm_nonneg w)).trans (hcoerc w))
          (Ne.symm hww0)
        have hq := hquad (B w u / B w w)
        simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hBuw] at hq
        have hexp : (B w u / B w w * (B w u / B w w * B w w - B w u) -
            (B w u / B w w * B w u - B u u)) * B w w = B u u * B w w - (B w u) ^ 2 := by
          field_simp [hww_pos.ne']
          ring
        nlinarith [mul_nonneg hq hww_pos.le]
    have hinner_sum : HasSum (fun n ↦ (eigval n)⁻¹ * (basis.repr x n) ^ 2)
        ⟪x, hB.formSolutionOperator J x⟫_ℝ := by
      have h1 := (innerSL ℝ x).hasSum (hsum x)
      refine h1.congr_fun fun n ↦ ?_
      simp only [innerSL_apply_apply, real_inner_smul_right, basis.repr_apply_apply,
        real_inner_comm x (basis n)]
      ring
    have hnorm_sum : HasSum (fun n ↦ (basis.repr x n) ^ 2) (‖x‖ ^ 2) := by
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hlp := lp.hasSum_norm hp (basis.repr x)
      rw [basis.repr.norm_map x] at hlp
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hlp
    have hS_le : ⟪x, hB.formSolutionOperator J x⟫_ℝ ≤ (eigval k)⁻¹ * ‖x‖ ^ 2 := by
      have hrhs : HasSum (fun n ↦ (eigval k)⁻¹ * (basis.repr x n) ^ 2)
          ((eigval k)⁻¹ * ‖x‖ ^ 2) := hnorm_sum.mul_left (eigval k)⁻¹
      refine hasSum_le (fun n ↦ ?_) hinner_sum hrhs
      by_cases hnk : n < k
      · have h0 : basis.repr x n = 0 := by
          rw [basis.repr_apply_apply]
          exact horth n hnk
        simp [h0]
      · exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (hpos k) (hmono (not_lt.mp hnk))) (sq_nonneg _)
    have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    have hBuu_nonneg : 0 ≤ B u u := by
      obtain ⟨γ, hγ, hcoerc⟩ := hB
      exact (mul_nonneg (mul_nonneg hγ.le (norm_nonneg u)) (norm_nonneg u)).trans (hcoerc u)
    have hstep : (‖x‖ ^ 2) ^ 2 ≤ B u u * ((eigval k)⁻¹ * ‖x‖ ^ 2) := by
      calc
        (‖x‖ ^ 2) ^ 2 = (B w u) ^ 2 := by rw [hBwu]
        _ ≤ B u u * B w w := hcs
        _ = B u u * ⟪x, hB.formSolutionOperator J x⟫_ℝ := by rw [hBww]
        _ ≤ B u u * ((eigval k)⁻¹ * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hS_le hBuu_nonneg
    have hdiv : ‖x‖ ^ 2 ≤ B u u * (eigval k)⁻¹ :=
      le_of_mul_le_mul_right (by simpa only [sq] using hstep.trans_eq (by ring)) hx_pos
    have hmul := mul_le_mul_of_nonneg_left hdiv (hpos k).le
    rwa [show eigval k * (B u u * (eigval k)⁻¹) = B u u * (eigval k * (eigval k)⁻¹) by ring,
      mul_inv_cancel₀ (hpos k).ne', mul_one] at hmul

private lemma orthonormal_fin_toL2 {G : MetricGraph V BEdge Empty} {D : Set V}
    {basis : HilbertBasis ℕ ℝ G.GraphL2} {eigvec : ℕ → G.FormDomain D}
    (hJ_eq : ∀ n, FormDomain.toL2 (eigvec n) = basis n) (k : ℕ) :
    Orthonormal ℝ (fun j : Fin (k + 1) ↦ FormDomain.toL2 (eigvec j.val)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [hJ_eq i.val, hJ_eq j.val, orthonormal_iff_ite.mp basis.orthonormal i.val j.val]
  simp [Fin.ext_iff]

private lemma linearIndependent_fin_eigvec {G : MetricGraph V BEdge Empty} {D : Set V}
    {basis : HilbertBasis ℕ ℝ G.GraphL2} {eigvec : ℕ → G.FormDomain D}
    (hJ_eq : ∀ n, FormDomain.toL2 (eigvec n) = basis n) (k : ℕ) :
    LinearIndependent ℝ (fun j : Fin (k + 1) ↦ eigvec j.val) :=
  (orthonormal_fin_toL2 hJ_eq k).linearIndependent.of_comp
    (FormDomain.toL2 (G := G) (D := D)).toLinearMap

private lemma schrodingerForm_sum_eigvec_le [Finite V]
    {G : MetricGraph V BEdge Empty} {D : Set V} {α : V → ℝ} {q : G.GraphL2}
    {basis : HilbertBasis ℕ ℝ G.GraphL2} {eigvec : ℕ → G.FormDomain D} {lam : ℕ → ℝ}
    (hmono : Monotone lam) (hJ_eq : ∀ n, FormDomain.toL2 (eigvec n) = basis n)
    (ha_eig : ∀ (n : ℕ) (w : G.FormDomain D),
      G.schrodingerForm D α q (eigvec n) w =
        lam n * ⟪FormDomain.toL2 (eigvec n), FormDomain.toL2 w⟫_ℝ)
    (k : ℕ) (coeff : Fin (k + 1) → ℝ) :
    G.schrodingerForm D α q (∑ i, coeff i • eigvec i.val) (∑ i, coeff i • eigvec i.val) ≤
      lam k * ‖FormDomain.toL2 (∑ i, coeff i • eigvec i.val)‖ ^ 2 := by
  have horth_J := orthonormal_fin_toL2 hJ_eq k
  have hnorm_sq : ‖FormDomain.toL2 (∑ i : Fin (k + 1), coeff i • eigvec i.val)‖ ^ 2 =
      ∑ i : Fin (k + 1), (coeff i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, map_sum]
    simp only [map_smul]
    rw [horth_J.inner_sum coeff coeff Finset.univ]
    simp [sq]
  have hform_eq : G.schrodingerForm D α q
      (∑ i, coeff i • eigvec i.val) (∑ i, coeff i • eigvec i.val) =
      ∑ i : Fin (k + 1), lam i.val * (coeff i) ^ 2 := by
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    have hterm (i j : Fin (k + 1)) :
        G.schrodingerForm D α q (eigvec i.val) (eigvec j.val) =
          if i = j then lam i.val else 0 := by
      rw [ha_eig i.val (eigvec j.val), hJ_eq, hJ_eq, orthonormal_iff_ite.mp basis.orthonormal
          i.val j.val]
      by_cases hij : i = j
      · subst hij; simp
      · have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        simp [hij, hval]
    simp_rw [hterm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · simp only [↓reduceIte]; ring
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hform_eq, hnorm_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hmono (Nat.lt_succ_iff.mp i.isLt)) (sq_nonneg _)

/-- **Orthonormal Hilbert eigenbasis and Courant--Fischer identification**: on any compact rayless
metric multigraph `G` with `[Finite V] [Fintype BEdge] [Nonempty BEdge]`, there exist an
`ℕ`-indexed Hilbert basis `basis` of `G.GraphL2` and eigenfunctions `eigvec : ℕ → G.FormDomain D`
such that `FormDomain.toL2 (eigvec k) = basis k` and `eigvec k` is a variational eigenfunction with
eigenvalue `G.schrodingerEigval D α q k` for every `k : ℕ`. -/
theorem exists_schrodinger_eigenbasis [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) :
    ∃ (basis : HilbertBasis ℕ ℝ G.GraphL2) (eigvec : ℕ → G.FormDomain D),
      Monotone (G.schrodingerEigval D α q) ∧
      Tendsto (G.schrodingerEigval D α q) atTop atTop ∧
      (∀ k, FormDomain.toL2 (eigvec k) = basis k) ∧
      ∀ (k : ℕ) (w : G.FormDomain D),
        G.schrodingerForm D α q (eigvec k) w =
          G.schrodingerEigval D α q k * ⟪FormDomain.toL2 (eigvec k), FormDomain.toL2 w⟫_ℝ := by
  set c := G.schrodingerShift D α q
  have hB : IsCoercive (G.shiftedSchrodingerForm D α q c) :=
    G.isCoercive_shiftedSchrodingerForm D α q le_rfl
  obtain ⟨basis, mu, eigvec, hmu_mono, hmu_top, hmu_pos, hJ_eq, hB_eig, -, hsum⟩ :=
    hB.exists_hilbertBasis_nat_monotone
      FormDomain.isCompactOperator_toL2 FormDomain.denseRange_toL2
      (G.shiftedSchrodingerForm_symm D α q c) G.not_finiteDimensional_graphL2
  let lam : ℕ → ℝ := fun k ↦ mu k - c
  have hlam_mono : Monotone lam := fun i j hij ↦ sub_le_sub_right (hmu_mono hij) c
  have ha_eig (k : ℕ) (w : G.FormDomain D) :
      G.schrodingerForm D α q (eigvec k) w =
        lam k * ⟪FormDomain.toL2 (eigvec k), FormDomain.toL2 w⟫_ℝ := by
    have h := hB_eig k w
    rw [G.shiftedSchrodingerForm_apply] at h
    dsimp only [lam]
    linarith
  have hid (k : ℕ) : G.schrodingerEigval D α q k = lam k := by
    let S_all : Set ℝ := { r : ℝ | ∃ E : Submodule ℝ (G.FormDomain D),
      Module.finrank ℝ E = k + 1 ∧
      r = sSup { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
        s = G.schrodingerForm D α q u u / ‖FormDomain.toL2 u‖ ^ 2 } }
    let v : Fin (k + 1) → G.FormDomain D := fun j ↦ eigvec j.val
    have horth_J := orthonormal_fin_toL2 hJ_eq k
    have hlin_v := linearIndependent_fin_eigvec hJ_eq k
    let E₀ : Submodule ℝ (G.FormDomain D) := Submodule.span ℝ (Set.range v)
    have hfin_E₀ : Module.finrank ℝ E₀ = k + 1 := by
      rw [finrank_span_eq_card hlin_v, Fintype.card_fin]
    let R₀ : Set ℝ := { s : ℝ | ∃ u ∈ E₀, u ≠ 0 ∧
      s = G.schrodingerForm D α q u u / ‖FormDomain.toL2 u‖ ^ 2 }
    have hv_ne (j : Fin (k + 1)) : v j ≠ 0 := by
      intro h0
      have h1 : ‖FormDomain.toL2 (v j)‖ = 1 := horth_J.1 j
      rw [h0, map_zero, norm_zero] at h1
      norm_num at h1
    have hR₀_att : lam k ∈ R₀ := by
      refine ⟨v ⟨k, Nat.lt_succ_self k⟩, Submodule.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩,
        hv_ne _, ?_⟩
      have h1 := ha_eig k (v ⟨k, Nat.lt_succ_self k⟩)
      have hn : ‖FormDomain.toL2 (v ⟨k, Nat.lt_succ_self k⟩)‖ = 1 := horth_J.1 _
      rw [show v ⟨k, Nat.lt_succ_self k⟩ = eigvec k from rfl] at hn ⊢
      rw [h1, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, div_one]
    have hR₀_upper : ∀ s ∈ R₀, s ≤ lam k := by
      rintro _ ⟨u, huE, hu0, rfl⟩
      obtain ⟨coeff, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huE
      rw [div_le_iff₀ (norm_toL2_sq_pos hu0)]
      exact schrodingerForm_sum_eigvec_le hlam_mono hJ_eq ha_eig k coeff
    have hsSup_E₀ : sSup R₀ = lam k :=
      le_antisymm (csSup_le ⟨lam k, hR₀_att⟩ hR₀_upper)
        (le_csSup ⟨lam k, hR₀_upper⟩ hR₀_att)
    have hlower_all : ∀ r ∈ S_all, lam k ≤ r := by
      rintro _ ⟨E, hfinE, rfl⟩
      have : FiniteDimensional ℝ E :=
        Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
      let π : E →ₗ[ℝ] (Fin k → ℝ) :=
        { toFun := fun u j ↦ ⟪basis j.val, FormDomain.toL2 u.val⟫_ℝ
          map_add' := fun u₁ u₂ ↦ by ext j; simp [inner_add_right]
          map_smul' := fun a u₁ ↦ by ext j; simp [inner_smul_right] }
      have hker : LinearMap.ker π ≠ ⊥ :=
        π.ker_ne_bot_of_finrank_lt (by simp [hfinE])
      obtain ⟨u₀, hu₀_ker, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      have hu₀_val_ne : u₀.val ≠ 0 := Subtype.coe_ne_coe.mpr hu₀_ne
      have horth_u₀ (j : ℕ) (hj : j < k) : ⟪basis j, FormDomain.toL2 u₀.val⟫_ℝ = 0 :=
        congrFun (LinearMap.mem_ker.mp hu₀_ker) ⟨j, hj⟩
      have hB_lb := lower_bound_shiftedForm_of_ortho_basis hB
        (G.shiftedSchrodingerForm_symm D α q c) hmu_pos hmu_mono hsum horth_u₀
      rw [G.shiftedSchrodingerForm_apply, real_inner_self_eq_norm_sq] at hB_lb
      have hquot : lam k ≤
          G.schrodingerForm D α q u₀.val u₀.val / ‖FormDomain.toL2 u₀.val‖ ^ 2 := by
        rw [le_div_iff₀ (norm_toL2_sq_pos hu₀_val_ne)]
        dsimp only [lam]
        linarith
      exact hquot.trans (le_csSup (bddAbove_rayleigh_on_finiteDimensional E)
        ⟨u₀.val, u₀.property, hu₀_val_ne, rfl⟩)
    have hmem_E₀ : lam k ∈ S_all := ⟨E₀, hfin_E₀, hsSup_E₀.symm⟩
    rw [schrodingerEigval_def]
    exact le_antisymm (csInf_le ⟨lam k, hlower_all⟩ hmem_E₀) (le_csInf ⟨lam k, hmem_E₀⟩ hlower_all)
  have hmono_eig : Monotone (G.schrodingerEigval D α q) := fun i j hij ↦ by
    rw [hid i, hid j]
    exact hlam_mono hij
  have htop_eig : Tendsto (G.schrodingerEigval D α q) atTop atTop := by
    have hfun : G.schrodingerEigval D α q = lam := funext hid
    rw [hfun]
    exact Filter.tendsto_atTop_add_const_right atTop (-c) hmu_top
  exact ⟨basis, eigvec, hmono_eig, htop_eig, hJ_eq,
    fun k w ↦ by rw [hid k]; exact ha_eig k w⟩

/-- The `ℕ`-indexed Schrödinger eigenvalue sequence is nondecreasing. -/
theorem monotone_schrodingerEigval [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) :
    Monotone (G.schrodingerEigval D α q) :=
  (G.exists_schrodinger_eigenbasis D α q).choose_spec.choose_spec.1

/-- The `ℕ`-indexed Schrödinger eigenvalue sequence diverges to `+∞`. -/
theorem tendsto_schrodingerEigval_atTop [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) :
    Tendsto (G.schrodingerEigval D α q) atTop atTop :=
  (G.exists_schrodinger_eigenbasis D α q).choose_spec.choose_spec.2.1

/-- Every shifted eigenvalue `schrodingerEigval G D α q k + c` is strictly positive whenever
`c ≥ G.schrodingerShift D α q`. -/
theorem schrodingerEigval_add_shift_pos [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2)
    {c : ℝ} (hc : G.schrodingerShift D α q ≤ c) (k : ℕ) :
    0 < G.schrodingerEigval D α q k + c := by
  obtain ⟨basis, eigvec, -, -, hJ, heig⟩ := G.exists_schrodinger_eigenbasis D α q
  have hnorm1 : ‖FormDomain.toL2 (eigvec k)‖ = 1 := by
    rw [hJ k]; exact basis.orthonormal.1 k
  have hu_pos : 0 < ‖eigvec k‖ ^ 2 := by
    rw [FormDomain.norm_sq_eq_add, hnorm1, one_pow]
    linarith [sq_nonneg ‖FormDomain.toDerivL2 (eigvec k)‖]
  have hcoerc := G.half_norm_sq_le_shiftedSchrodingerForm D α q hc (eigvec k)
  rw [G.shiftedSchrodingerForm_apply, heig k (eigvec k), real_inner_self_eq_norm_sq,
    hnorm1, one_pow, mul_one] at hcoerc
  linarith

private lemma complex_toL2_sq_pos {G : MetricGraph V BEdge Empty} {D : Set V}
    {z : TauCeti.Complexification (G.FormDomain D)} (hz : z ≠ 0) :
    0 < ‖FormDomain.toL2 z.re‖ ^ 2 + ‖FormDomain.toL2 z.im‖ ^ 2 := by
  by_contra hle
  have hre0 : FormDomain.toL2 z.re = 0 := by
    refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
    linarith [sq_nonneg ‖FormDomain.toL2 z.re‖, sq_nonneg ‖FormDomain.toL2 z.im‖]
  have him0 : FormDomain.toL2 z.im = 0 := by
    refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
    linarith [sq_nonneg ‖FormDomain.toL2 z.re‖, sq_nonneg ‖FormDomain.toL2 z.im‖]
  exact hz (TauCeti.Complexification.ext
    (FormDomain.injective_toL2
      (hre0.trans (map_zero (FormDomain.toL2 (G := G) (D := D))).symm))
    (FormDomain.injective_toL2
      (him0.trans (map_zero (FormDomain.toL2 (G := G) (D := D))).symm)))

private lemma complexification_sum_smul_ofReal_re {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    (s : Finset ι) (g : ι → ℂ) (f : ι → X) :
    (∑ i ∈ s, g i • TauCeti.Complexification.ofReal (f i)).re =
      ∑ i ∈ s, (g i).re • f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

private lemma complexification_sum_smul_ofReal_im {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    (s : Finset ι) (g : ι → ℂ) (f : ι → X) :
    (∑ i ∈ s, g i • TauCeti.Complexification.ofReal (f i)).im =
      ∑ i ∈ s, (g i).im • f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

private lemma bddAbove_complex_rayleigh_on_finiteDimensional [Finite V]
    {G : MetricGraph V BEdge Empty} {D : Set V} {α : V → ℝ} {q : G.GraphL2}
    (W : Submodule ℂ (TauCeti.Complexification (G.FormDomain D))) [FiniteDimensional ℂ W] :
    BddAbove { s : ℝ | ∃ z ∈ W, z ≠ 0 ∧
      s = (G.schrodingerForm D α q z.re z.re + G.schrodingerForm D α q z.im z.im) /
        (‖FormDomain.toL2 z.re‖ ^ 2 + ‖FormDomain.toL2 z.im‖ ^ 2) } := by
  have : FiniteDimensional ℝ W := Module.Finite.trans ℂ W
  let pRe : W →ₗ[ℝ] G.FormDomain D :=
    { toFun := fun z ↦ z.val.re
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r z ↦ TauCeti.Complexification.real_smul_re r z.val }
  let pIm : W →ₗ[ℝ] G.FormDomain D :=
    { toFun := fun z ↦ z.val.im
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r z ↦ TauCeti.Complexification.real_smul_im r z.val }
  let E_sum : Submodule ℝ (G.FormDomain D) := LinearMap.range pRe ⊔ LinearMap.range pIm
  have : FiniteDimensional ℝ E_sum := Submodule.finiteDimensional_sup _ _
  obtain ⟨M, hM⟩ := bddAbove_rayleigh_on_finiteDimensional (α := α) (q := q) E_sum
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨z, hzW, hz0, rfl⟩
  have hden_pos := complex_toL2_sq_pos hz0
  have hpart (u : G.FormDomain D) (hu : u ∈ E_sum) :
      G.schrodingerForm D α q u u ≤ max M 0 * ‖FormDomain.toL2 u‖ ^ 2 := by
    rcases eq_or_ne u 0 with rfl | hu0
    · rw [ContinuousLinearMap.map_zero, ContinuousLinearMap.map_zero, norm_zero,
        zero_pow two_ne_zero, mul_zero]
    · exact (div_le_iff₀ (norm_toL2_sq_pos hu0)).mp
        ((hM ⟨u, hu, hu0, rfl⟩).trans (le_max_left M 0))
  rw [div_le_iff₀ hden_pos, mul_add]
  exact add_le_add (hpart z.re (Submodule.mem_sup_left ⟨⟨z, hzW⟩, rfl⟩))
    (hpart z.im (Submodule.mem_sup_right ⟨⟨z, hzW⟩, rfl⟩))

private lemma lower_bound_schrodingerForm_of_ortho_eigenbasis [Finite V] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} {D : Set V} {α : V → ℝ} {q : G.GraphL2}
    {basis : HilbertBasis ℕ ℝ G.GraphL2} {eigvec : ℕ → G.FormDomain D}
    (hmono : Monotone (G.schrodingerEigval D α q))
    (hJ_eq : ∀ n, FormDomain.toL2 (eigvec n) = basis n)
    (ha_eig : ∀ (n : ℕ) (w : G.FormDomain D),
      G.schrodingerForm D α q (eigvec n) w =
        G.schrodingerEigval D α q n * ⟪FormDomain.toL2 (eigvec n), FormDomain.toL2 w⟫_ℝ)
    {k : ℕ} {u : G.FormDomain D} (horth : ∀ j < k, ⟪basis j, FormDomain.toL2 u⟫_ℝ = 0) :
    G.schrodingerEigval D α q k * ‖FormDomain.toL2 u‖ ^ 2 ≤ G.schrodingerForm D α q u u := by
  set lam := G.schrodingerEigval D α q
  set c := G.schrodingerShift D α q
  have hB : IsCoercive (G.shiftedSchrodingerForm D α q c) :=
    G.isCoercive_shiftedSchrodingerForm D α q le_rfl
  let S := G.schrodingerResolvent D α q (le_rfl : G.schrodingerShift D α q ≤ c)
  have hS_eig (n : ℕ) : S (basis n) = (lam n + c)⁻¹ • basis n := by
    rw [← hJ_eq n]
    exact G.schrodingerResolvent_apply_eigvec D α q le_rfl (ha_eig n)
  have hsum_S (x : G.GraphL2) : HasSum
      (fun n ↦ (lam n + c)⁻¹ • basis.repr x n • basis n)
      (hB.formSolutionOperator FormDomain.toL2 x) := by
    have hx := basis.hasSum_repr x
    have hSc := S.hasSum hx
    refine hSc.congr_fun fun n ↦ ?_
    rw [ContinuousLinearMap.map_smul, hS_eig n, smul_comm]
  have hpos_all (n : ℕ) : 0 < lam n + c := G.schrodingerEigval_add_shift_pos D α q le_rfl n
  have hmono_all : Monotone (fun n ↦ lam n + c) := fun i j hij ↦ by linarith [hmono hij]
  have hlb := lower_bound_shiftedForm_of_ortho_basis hB
    (G.shiftedSchrodingerForm_symm D α q c) hpos_all hmono_all hsum_S horth
  rw [G.shiftedSchrodingerForm_apply, real_inner_self_eq_norm_sq] at hlb
  linarith

private lemma complex_subspace_rayleigh_ge [Finite V] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} {D : Set V} {α : V → ℝ} {q : G.GraphL2}
    {basis : HilbertBasis ℕ ℝ G.GraphL2} {eigvec : ℕ → G.FormDomain D}
    (hmono : Monotone (G.schrodingerEigval D α q))
    (hJ_eq : ∀ n, FormDomain.toL2 (eigvec n) = basis n)
    (ha_eig : ∀ (n : ℕ) (w : G.FormDomain D),
      G.schrodingerForm D α q (eigvec n) w =
        G.schrodingerEigval D α q n * ⟪FormDomain.toL2 (eigvec n), FormDomain.toL2 w⟫_ℝ)
    {k : ℕ} (W : Submodule ℂ (TauCeti.Complexification (G.FormDomain D)))
    (hfinW : Module.finrank ℂ W = k + 1) :
    G.schrodingerEigval D α q k ≤
      sSup { s : ℝ | ∃ z ∈ W, z ≠ 0 ∧
        s = (G.schrodingerForm D α q z.re z.re + G.schrodingerForm D α q z.im z.im) /
          (‖FormDomain.toL2 z.re‖ ^ 2 + ‖FormDomain.toL2 z.im‖ ^ 2) } := by
  have : FiniteDimensional ℂ W :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℂ W)
  have : FiniteDimensional ℝ W := Module.Finite.trans ℂ W
  have hfinW_R : Module.finrank ℝ W = 2 * (k + 1) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ W, Complex.finrank_real_complex, hfinW]
  let πC : W →ₗ[ℝ] (Fin k → ℝ) × (Fin k → ℝ) :=
    { toFun := fun z ↦
        (fun j ↦ ⟪basis j.val, FormDomain.toL2 z.val.re⟫_ℝ,
         fun j ↦ ⟪basis j.val, FormDomain.toL2 z.val.im⟫_ℝ)
      map_add' := fun z₁ z₂ ↦ by
        refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
        · change ⟪basis j.val, FormDomain.toL2 (z₁.val.re + z₂.val.re)⟫_ℝ = _
          rw [ContinuousLinearMap.map_add, inner_add_right]; rfl
        · change ⟪basis j.val, FormDomain.toL2 (z₁.val.im + z₂.val.im)⟫_ℝ = _
          rw [ContinuousLinearMap.map_add, inner_add_right]; rfl
      map_smul' := fun a z₁ ↦ by
        refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
        · change ⟪basis j.val, FormDomain.toL2 ((a • z₁.val).re)⟫_ℝ = _
          rw [TauCeti.Complexification.real_smul_re, ContinuousLinearMap.map_smul,
            real_inner_smul_right]; rfl
        · change ⟪basis j.val, FormDomain.toL2 ((a • z₁.val).im)⟫_ℝ = _
          rw [TauCeti.Complexification.real_smul_im, ContinuousLinearMap.map_smul,
            real_inner_smul_right]; rfl }
  have hker : LinearMap.ker πC ≠ ⊥ :=
    πC.ker_ne_bot_of_finrank_lt (by simp [hfinW_R]; omega)
  obtain ⟨z₀, hz₀_ker, hz₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hz₀_val_ne : z₀.val ≠ 0 := Subtype.coe_ne_coe.mpr hz₀_ne
  have hker_eq := LinearMap.mem_ker.mp hz₀_ker
  have horth_re (j : ℕ) (hj : j < k) : ⟪basis j, FormDomain.toL2 z₀.val.re⟫_ℝ = 0 :=
    congrFun (congrArg Prod.fst hker_eq) ⟨j, hj⟩
  have horth_im (j : ℕ) (hj : j < k) : ⟪basis j, FormDomain.toL2 z₀.val.im⟫_ℝ = 0 :=
    congrFun (congrArg Prod.snd hker_eq) ⟨j, hj⟩
  have hquot : G.schrodingerEigval D α q k ≤
      (G.schrodingerForm D α q z₀.val.re z₀.val.re + G.schrodingerForm D α q z₀.val.im z₀.val.im) /
        (‖FormDomain.toL2 z₀.val.re‖ ^ 2 + ‖FormDomain.toL2 z₀.val.im‖ ^ 2) := by
    rw [le_div_iff₀ (complex_toL2_sq_pos hz₀_val_ne), mul_add]
    exact add_le_add
      (lower_bound_schrodingerForm_of_ortho_eigenbasis hmono hJ_eq ha_eig horth_re)
      (lower_bound_schrodingerForm_of_ortho_eigenbasis hmono hJ_eq ha_eig horth_im)
  exact hquot.trans (le_csSup (bddAbove_complex_rayleigh_on_finiteDimensional (α := α) (q := q) W)
    ⟨z₀.val, z₀.property, hz₀_val_ne, rfl⟩)

/-- **Complex-vs-real Courant--Fischer equivalence**: for the real-symmetric Schrödinger form
extended sesquilinearly to the complexified form domain `TauCeti.Complexification (G.FormDomain D)`
via `a_q^ℂ(u + i v, u + i v) = a_q(u, u) + a_q(v, v)` and `‖u + i v‖_{L^2}^2 = ‖u‖_{L^2}^2 +
‖v‖_{L^2}^2`, the min--max value over `(k + 1)`-dimensional complex subspaces is identical to
`G.schrodingerEigval D α q k`. -/
theorem complex_courant_fischer_eq_schrodingerEigval [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) (k : ℕ) :
    sInf { r : ℝ | ∃ W : Submodule ℂ (TauCeti.Complexification (G.FormDomain D)),
      Module.finrank ℂ W = k + 1 ∧
      r = sSup { s : ℝ | ∃ z ∈ W, z ≠ 0 ∧
        s = (G.schrodingerForm D α q z.re z.re + G.schrodingerForm D α q z.im z.im) /
          (‖FormDomain.toL2 z.re‖ ^ 2 + ‖FormDomain.toL2 z.im‖ ^ 2) } } =
      G.schrodingerEigval D α q k := by
  obtain ⟨basis, eigvec, hmono, -, hJ_eq, ha_eig⟩ := G.exists_schrodinger_eigenbasis D α q
  set lam := G.schrodingerEigval D α q
  let SC : Set ℝ := { r : ℝ | ∃ W : Submodule ℂ (TauCeti.Complexification (G.FormDomain D)),
    Module.finrank ℂ W = k + 1 ∧
    r = sSup { s : ℝ | ∃ z ∈ W, z ≠ 0 ∧
      s = (G.schrodingerForm D α q z.re z.re + G.schrodingerForm D α q z.im z.im) /
        (‖FormDomain.toL2 z.re‖ ^ 2 + ‖FormDomain.toL2 z.im‖ ^ 2) } }
  let vC : Fin (k + 1) → TauCeti.Complexification (G.FormDomain D) :=
    fun j ↦ TauCeti.Complexification.ofReal (eigvec j.val)
  have hlin_vC : LinearIndependent ℂ vC := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hre : ∑ i : Fin (k + 1), (g i).re • eigvec i.val = 0 := by
      have h := congrArg TauCeti.Complexification.re hg
      rw [TauCeti.Complexification.zero_re] at h
      rwa [complexification_sum_smul_ofReal_re] at h
    have him : ∑ i : Fin (k + 1), (g i).im • eigvec i.val = 0 := by
      have h := congrArg TauCeti.Complexification.im hg
      rw [TauCeti.Complexification.zero_im] at h
      rwa [complexification_sum_smul_ofReal_im] at h
    have hlin_R := linearIndependent_fin_eigvec hJ_eq k
    intro i
    exact Complex.ext (Fintype.linearIndependent_iff.mp hlin_R (fun j ↦ (g j).re) hre i)
      (Fintype.linearIndependent_iff.mp hlin_R (fun j ↦ (g j).im) him i)
  let W₀ : Submodule ℂ (TauCeti.Complexification (G.FormDomain D)) :=
    Submodule.span ℂ (Set.range vC)
  have hfin_W₀ : Module.finrank ℂ W₀ = k + 1 := by
    rw [finrank_span_eq_card hlin_vC, Fintype.card_fin]
  let RC₀ : Set ℝ := { s : ℝ | ∃ z ∈ W₀, z ≠ 0 ∧
    s = (G.schrodingerForm D α q z.re z.re + G.schrodingerForm D α q z.im z.im) /
      (‖FormDomain.toL2 z.re‖ ^ 2 + ‖FormDomain.toL2 z.im‖ ^ 2) }
  have hRC₀_att : lam k ∈ RC₀ := by
    let z₀ := vC ⟨k, Nat.lt_succ_self k⟩
    have hn : ‖FormDomain.toL2 (eigvec k)‖ = 1 := by rw [hJ_eq k]; exact basis.orthonormal.1 k
    have hzre : z₀.re = eigvec k := TauCeti.Complexification.ofReal_re (eigvec k)
    have hzim : z₀.im = 0 := TauCeti.Complexification.ofReal_im (eigvec k)
    have hz₀_ne : z₀ ≠ 0 := by
      intro h0
      have he0 : eigvec k = 0 := by
        have hre := congrArg TauCeti.Complexification.re h0
        rwa [hzre, TauCeti.Complexification.zero_re] at hre
      rw [he0, ContinuousLinearMap.map_zero, norm_zero] at hn
      norm_num at hn
    refine ⟨z₀, Submodule.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩, hz₀_ne, ?_⟩
    rw [hzre, hzim, ContinuousLinearMap.map_zero, ContinuousLinearMap.map_zero, add_zero,
      norm_zero, sq (0 : ℝ), mul_zero, add_zero, ha_eig k (eigvec k),
      real_inner_self_eq_norm_sq, hn, one_pow, mul_one, div_one]
  have hRC₀_upper : ∀ s ∈ RC₀, s ≤ lam k := by
    rintro _ ⟨z, hzW, hz0, rfl⟩
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hzW
    have hre_eq : (∑ i : Fin (k + 1), g i • vC i).re =
        ∑ i : Fin (k + 1), (g i).re • eigvec i.val :=
      complexification_sum_smul_ofReal_re Finset.univ g (fun i ↦ eigvec i.val)
    have him_eq : (∑ i : Fin (k + 1), g i • vC i).im =
        ∑ i : Fin (k + 1), (g i).im • eigvec i.val :=
      complexification_sum_smul_ofReal_im Finset.univ g (fun i ↦ eigvec i.val)
    rw [div_le_iff₀ (complex_toL2_sq_pos hz0), mul_add, hre_eq, him_eq]
    exact add_le_add (schrodingerForm_sum_eigvec_le hmono hJ_eq ha_eig k _)
      (schrodingerForm_sum_eigvec_le hmono hJ_eq ha_eig k _)
  have hsSup_W₀ : sSup RC₀ = lam k :=
    le_antisymm (csSup_le ⟨lam k, hRC₀_att⟩ hRC₀_upper) (le_csSup ⟨lam k, hRC₀_upper⟩ hRC₀_att)
  have hlower_C : ∀ r ∈ SC, lam k ≤ r := by
    rintro _ ⟨W, hfinW, rfl⟩
    exact complex_subspace_rayleigh_ge hmono hJ_eq ha_eig W hfinW
  have hmem_W₀ : lam k ∈ SC := ⟨W₀, hfin_W₀, hsSup_W₀.symm⟩
  exact le_antisymm (csInf_le ⟨lam k, hlower_C⟩ hmem_W₀) (le_csInf ⟨lam k, hmem_W₀⟩ hlower_C)

end VariationalSpectrum

end MetricGraph
