module

public import PaperLib.Geometry.PseudoRiemannian.Conformal.LanczosIdentity
public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Manifold Weyl Quadratic Contraction, Weyl Scalar, and the 4D Lanczos Identity

Global pseudo-Riemannian manifold bridge connecting the Levi-Civita Weyl curvature tensor
`g.weylTensor g.leviCivitaConnection` on a smooth nondegenerate pseudo-Riemannian manifold `(M, g)`
to `LinearMap.BilinForm.IsAlgebraicWeyl`, `weylQuadContract`, and `weylQuadScalar`:

1. **Manifold quadratic Weyl contraction and scalar**: `g.weylQuadContractBilin x`
   ($W_{u b m p} W_v{}^{b m p}$) and `g.weylScalar x` ($W_{a b m p} W^{a b m p}$), with dual-basis
   expansions, symmetry, and trace identities.
2. **Smoothness of `g.weylScalar`**: global `C^∞` regularity (`contMDiff_weylScalar`) and
   continuity (`continuous_weylScalar`) on any smooth nondegenerate pseudo-Riemannian manifold of
   arbitrary signature.
3. **Four-dimensional manifold Lanczos identity**: on any 4-dimensional smooth pseudo-Riemannian
   manifold `(M, g)`,
   `g.weylQuadContractBilin x = ((1 / 4 : ℝ) * g.weylScalar x) • (g x).toBilinForm` and its
   `metricOp` operator form.

## Main declarations

- `TauCeti.Manifold.ContMDiffNondegenerateMetric.isAlgebraicWeyl_weylTensor`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.weylQuadContractBilin`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.weylQuadContractBilin_eq_sum_dualBasis`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.weylQuadContractBilin_comm`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.weylQuadContractBilin_isSymm`.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.weylScalar`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.weylScalar_eq_metricTrace_weylQuadContractBilin`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.weylScalar_eq_sum_dualBasis`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.contMDiff_weylScalar`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.continuous_weylScalar`.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.weylQuadContractBilin_eq_quarter_weylScalar_smul`,
  `weylQuadContractBilin_apply_eq_quarter_weylScalar_mul`,
  `metricOp_weylQuadContractBilin_eq_quarter_weylScalar_smul_id`.

## References

* Alfonso García-Parrado, *The $\mathcal{C}$-connection and the 4-dimensional Einstein spaces*,
  arXiv:2409.17949 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter LinearMap.BilinForm Manifold
open Riemannian.Tensor Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section ManifoldLanczos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def localChartCoordCLM (a : M) (i : Fin (Module.finrank ℝ E)) (y : M) :
    TangentSpace I y →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)).comp
    ((trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ y)

private lemma localChartCoordCLM_frame (a : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) a).baseSet) (i j : Fin (Module.finrank ℝ E)) :
    localChartCoordCLM (I := I) a i y (chartLocalFrame (I := I) a j y) =
      if i = j then 1 else 0 := by
  rw [localChartCoordCLM, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    chartLocalFrame_def, TauCeti.Manifold.continuousLinearMapAt_localFrame (Module.finBasis ℝ E)
      hy j, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

private def localMetricDualFrame (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a : M)
    (i : Fin (Module.finrank ℝ E)) (y : M) : TangentSpace I y :=
  g.sharp y (localChartCoordCLM (I := I) a i y)

private lemma dualBasis_eq_localMetricDualFrame
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) a).baseSet) :
    ((g y).toBilinForm.dualBasis (g.nondegenerate y)
      ((trivializationAt E (TangentSpace I) a).basisAt (Module.finBasis ℝ E) hy) :
      Fin (Module.finrank ℝ E) → TangentSpace I y) = fun i ↦ g.localMetricDualFrame a i y := by
  have hy' : y ∈ (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  refine (LinearMap.BilinForm.dualBasis_eq_iff (g.nondegenerate y) _ _).2 fun i j ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, ← chartLocalFrame_apply_of_mem_chart_source a hy' j,
    localMetricDualFrame, g.apply_sharp_apply, ContinuousLinearMap.coe_coe,
    localChartCoordCLM_frame a hy i j]
  split_ifs <;> simp_all

private lemma contMDiffOn_localMetricDualFrame
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a : M) (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E y (g.localMetricDualFrame a i y))
      (trivializationAt E (TangentSpace I) a).baseSet := by
  let e := trivializationAt E (TangentSpace I) a
  let e' := trivializationAt ℝ (Bundle.Trivial M ℝ) a
  have hbase : MapsTo (id : M → M) e.baseSet (e.baseSet ∩ e'.baseSet) := fun y hy ↦
    ⟨hy, by simp [e', Bundle.Trivial.eq_trivialization]⟩
  have hΦ : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y
        (localChartCoordCLM (I := I) a i y)) e.baseSet := by
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e')
      (Module.finBasis ℝ E) contMDiffOn_id hbase fun j y hy ↦
      contMDiffWithinAt_totalSpace_iff.2 ⟨contMDiffWithinAt_id, ?_⟩
    exact (contMDiffWithinAt_const (c := if i = j then (1 : ℝ) else 0)).congr
      (fun z hz ↦ by simp [Bundle.Trivial.eq_trivialization, e, ← chartLocalFrame_def,
        localChartCoordCLM_frame a hz i j])
      (by simp [Bundle.Trivial.eq_trivialization, e, ← chartLocalFrame_def,
        localChartCoordCLM_frame a hy i j])
  exact g.contMDiffOn_sharp le_rfl hΦ

section HausdorffLanczos
variable [T2Space M]

/-- For any smooth torsion-free `g`-compatible connection `cov` in dimension `n ≠ 2`,
`g.weylTensor cov x` is an algebraic Weyl tensor with respect to `g x`. -/
theorem IsMetricCompatible.isAlgebraicWeyl_weylTensor
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    (g x).toBilinForm.IsAlgebraicWeyl (g.nondegenerate x) (g.weylTensor cov x) := by
  rw [LinearMap.BilinForm.isAlgebraicWeyl_iff]
  exact ⟨g.weylTensor_antisymm_first cov x, hcov.weylTensor_antisymm_last x,
    hcov.weylTensor_swap_pairs ht x,
    g.metricTrace_weylTensor_eq_zero cov x (by simpa [TauCeti.finrank_tangentSpace] using hn)⟩

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The **three-slot quadratic Weyl contraction** `Q_g(W_g)` at `x ∈ M`, representing
$W_{u b m p} W_v{}^{b m p}$ for the Levi-Civita Weyl curvature tensor. -/
def weylQuadContractBilin (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (g x).toBilinForm.weylQuadContract (g.nondegenerate x) (g.weylTensor g.leviCivitaConnection x)

theorem weylQuadContractBilin_def (x : M) :
    g.weylQuadContractBilin x =
      (g x).toBilinForm.weylQuadContract (g.nondegenerate x)
        (g.weylTensor g.leviCivitaConnection x) := by rfl

/-- Evaluation of `weylQuadContractBilin` in any finite basis `b` of `T_x M` and its `g_x`-dual
basis. -/
theorem weylQuadContractBilin_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    g.weylQuadContractBilin x u v =
      ∑ i, ∑ j, ∑ k,
        g.weylTensor g.leviCivitaConnection x u
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i)
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) b j)
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) b k) *
          g.weylTensor g.leviCivitaConnection x v (b i) (b j) (b k) :=
  LinearMap.BilinForm.weylQuadContract_eq_sum_dualBasis (g x).toBilinForm (g.nondegenerate x)
    (g.weylTensor g.leviCivitaConnection x) b u v

/-- Symmetry of `g.weylQuadContractBilin x`. -/
theorem weylQuadContractBilin_comm (x : M) (u v : TangentSpace I x) :
    g.weylQuadContractBilin x u v = g.weylQuadContractBilin x v u :=
  LinearMap.BilinForm.weylQuadContract_comm (g.symm x) (g.nondegenerate x) _ u v

/-- `g.weylQuadContractBilin x` is a symmetric bilinear form on `T_x M`. -/
theorem weylQuadContractBilin_isSymm (x : M) : (g.weylQuadContractBilin x).IsSymm :=
  LinearMap.BilinForm.weylQuadContract_isSymm (g.symm x) (g.nondegenerate x) _

/-- The **quadratic Weyl curvature scalar** `W_g ·_g W_g` of `g`, representing the full contraction
$W_{a b m p} W^{a b m p}$ of the Levi-Civita Weyl tensor. -/
def weylScalar (x : M) : ℝ :=
  (g x).toBilinForm.weylQuadScalar (g.nondegenerate x) (g.weylTensor g.leviCivitaConnection x)

theorem weylScalar_def (x : M) :
    g.weylScalar x =
      (g x).toBilinForm.weylQuadScalar (g.nondegenerate x)
        (g.weylTensor g.leviCivitaConnection x) := by rfl

/-- `weylScalar` is the metric trace of `weylQuadContractBilin`. -/
theorem weylScalar_eq_metricTrace_weylQuadContractBilin (x : M) :
    g.weylScalar x =
      (g x).toBilinForm.metricTrace (g.nondegenerate x) (g.weylQuadContractBilin x) := by
  rw [weylScalar_def, LinearMap.BilinForm.weylQuadScalar_def, weylQuadContractBilin_def]

/-- Dual-basis expansion of `g.weylScalar x` in any finite basis `b` of `T_x M`. -/
theorem weylScalar_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    g.weylScalar x =
      ∑ a, ∑ i, ∑ j, ∑ k,
        g.weylTensor g.leviCivitaConnection x
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) b a)
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i)
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) b j)
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) b k) *
          g.weylTensor g.leviCivitaConnection x (b a) (b i) (b j) (b k) :=
  LinearMap.BilinForm.weylQuadScalar_eq_sum_dualBasis (g x).toBilinForm (g.nondegenerate x)
    (g.weylTensor g.leviCivitaConnection x) b

/-- Away from dimension `2`, `g.weylTensor g.leviCivitaConnection x` is an algebraic Weyl tensor
with respect to `(g x).toBilinForm`. -/
theorem isAlgebraicWeyl_weylTensor (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    (g x).toBilinForm.IsAlgebraicWeyl (g.nondegenerate x)
      (g.weylTensor g.leviCivitaConnection x) :=
  let hlc := g.isLeviCivitaConnection_leviCivitaConnection
  hlc.isMetricCompatible.isAlgebraicWeyl_weylTensor hlc.torsion hn x

/-- **Four-dimensional manifold Lanczos quadratic identity**: on any 4-dimensional smooth
pseudo-Riemannian manifold `(M, g)` of arbitrary signature,
`g.weylQuadContractBilin x = ((1 / 4) * g.weylScalar x) • (g x).toBilinForm`. -/
theorem weylQuadContractBilin_eq_quarter_weylScalar_smul (hdim : Module.finrank ℝ E = 4) (x : M) :
    g.weylQuadContractBilin x = ((1 / 4 : ℝ) * g.weylScalar x) • (g x).toBilinForm := by
  rw [weylQuadContractBilin_def, weylScalar_def]
  exact LinearMap.BilinForm.weylQuadContract_eq_quarter_weylQuadScalar_smul (g.symm x)
    (g.nondegenerate x) (by rw [TauCeti.finrank_tangentSpace, hdim])
    (g.isAlgebraicWeyl_weylTensor (by omega) x)

/-- Pointwise evaluation form of the four-dimensional manifold Lanczos identity. -/
theorem weylQuadContractBilin_apply_eq_quarter_weylScalar_mul (hdim : Module.finrank ℝ E = 4)
    (x : M) (u v : TangentSpace I x) :
    g.weylQuadContractBilin x u v = (1 / 4 : ℝ) * g.weylScalar x * g x u v := by
  simpa only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul] using
    congr($(g.weylQuadContractBilin_eq_quarter_weylScalar_smul hdim x) u v)

/-- Operator form of the four-dimensional manifold Lanczos identity via `metricOp`. -/
theorem metricOp_weylQuadContractBilin_eq_quarter_weylScalar_smul_id
    (hdim : Module.finrank ℝ E = 4) (x : M) :
    (g x).toBilinForm.metricOp (g.nondegenerate x) (g.weylQuadContractBilin x) =
      ((1 / 4 : ℝ) * g.weylScalar x) • LinearMap.id := by
  rw [weylQuadContractBilin_def, weylScalar_def]
  exact LinearMap.BilinForm.metricOp_weylQuadContract_eq_quarter_weylQuadScalar_smul_id (g.symm x)
    (g.nondegenerate x) (by rw [TauCeti.finrank_tangentSpace, hdim])
    (g.isAlgebraicWeyl_weylTensor (by omega) x)

/-- The quadratic Weyl curvature scalar `g.weylScalar` of any smooth nondegenerate metric `g` is
smooth (`C^∞`) on `M`. -/
theorem contMDiff_weylScalar : ContMDiff I 𝓘(ℝ) ∞ g.weylScalar := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro x
  let F := chartLocalFrame (I := I) x; let D := g.localMetricDualFrame x
  have hnhds := (trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) x)
  have hF (m) : CMDiffAt ∞ (T% (F m)) x :=
    (contMDiffOn_chartLocalFrame (I := I) (n := ∞) x m).contMDiffAt hnhds
  have hD (m) : CMDiffAt ∞ (T% (D m)) x :=
    (g.contMDiffOn_localMetricDualFrame x m).contMDiffAt hnhds
  have hsum : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ ∑ a, ∑ i, ∑ j, ∑ k,
        g.weylTensor g.leviCivitaConnection y (D a y) (D i y) (D j y) (D k y) *
          g.weylTensor g.leviCivitaConnection y (F a y) (F i y) (F j y) (F k y)) x :=
    contMDiffAt_finsetSum fun a _ ↦ contMDiffAt_finsetSum fun i _ ↦
      contMDiffAt_finsetSum fun j _ ↦ contMDiffAt_finsetSum fun k _ ↦
        (g.contMDiffAt_weylTensor_apply g.leviCivitaConnection (hD a) (hD i) (hD j) (hD k)).mul
          (g.contMDiffAt_weylTensor_apply g.leviCivitaConnection (hF a) (hF i) (hF j) (hF k))
  refine hsum.congr_of_eventuallyEq (eventually_of_mem hnhds fun y hy ↦ ?_)
  have hy' : y ∈ (chartAt H x).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  rw [g.weylScalar_eq_sum_dualBasis y
    ((trivializationAt E (TangentSpace I) x).basisAt (Module.finBasis ℝ E) hy)]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hd := g.dualBasis_eq_localMetricDualFrame x hy; dsimp only [F, D]
  rw [congrFun hd a, congrFun hd i, congrFun hd j, congrFun hd k,
    ← chartLocalFrame_apply_of_mem_chart_source x hy' a,
    ← chartLocalFrame_apply_of_mem_chart_source x hy' i,
    ← chartLocalFrame_apply_of_mem_chart_source x hy' j,
    ← chartLocalFrame_apply_of_mem_chart_source x hy' k]

/-- Continuity of the quadratic Weyl curvature scalar `g.weylScalar`. -/
theorem continuous_weylScalar : Continuous g.weylScalar := g.contMDiff_weylScalar.continuous

end HausdorffLanczos
end ManifoldLanczos
end TauCeti.Manifold.ContMDiffNondegenerateMetric

end
