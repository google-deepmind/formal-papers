module

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.RobertsonWalker.Spacetime
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Derivation

/-!
# Einstein Tensor and Friedmann Curvature Operators on Robertson–Walker Spacetimes

Covariant Einstein tensor and index-raised Einstein operator on smooth semi-Riemannian manifolds,
metric-negation laws, O'Neill's vertical Levi-Civita connection formula on semi-Riemannian warped
products, full Ricci/scalar/Einstein curvature of generalized Robertson–Walker spacetimes under
both $(-, +, \dots, +)$ and $(+, -, \dots, -)$ signatures, and the closed $S^3$ specialization.

## Main declarations

- `RobertsonWalker.einsteinTensor`, `RobertsonWalker.einsteinOp`,
  `RobertsonWalker.apply_einsteinOp_eq_einsteinTensor`, `RobertsonWalker.einsteinTensor_comm`,
  `RobertsonWalker.apply_einsteinOp_comm`, `RobertsonWalker.trace_einsteinOp`,
  `RobertsonWalker.leviCivitaConnection_negNondegenerateMetric`,
  `RobertsonWalker.ricciOp_negNondegenerateMetric`,
  `RobertsonWalker.scalarCurvature_negNondegenerateMetric`,
  `RobertsonWalker.einsteinTensor_negNondegenerateMetric`,
  `RobertsonWalker.einsteinOp_negNondegenerateMetric`.
- `RobertsonWalker.leviCivitaConnection_warpedNondegenerateMetric_vertical`,
  `RobertsonWalker.leviCivitaConnection_grwWarpedMetric_vertical`,
  `RobertsonWalker.flrwPlusMinusMetric`,
  `RobertsonWalker.ricciTensor_grwWarpedMetric_unitTime_self`,
  `RobertsonWalker.ricciTensor_grwWarpedMetric_unitTime_vertical`,
  `RobertsonWalker.ricciTensor_grwWarpedMetric_vertical`,
  `RobertsonWalker.ricciTensor_grwWarpedMetric_vertical_of_riemannianBundle`,
  `RobertsonWalker.scalarCurvature_grwWarpedMetric`,
  `RobertsonWalker.scalarCurvature_flrwPlusMinusMetric`,
  `RobertsonWalker.einsteinOp_grwWarpedMetric_unitTime`,
  `RobertsonWalker.einsteinOp_grwWarpedMetric_vertical`,
  `RobertsonWalker.einsteinOp_flrwPlusMinusMetric_unitTime`,
  `RobertsonWalker.einsteinOp_flrwPlusMinusMetric_vertical`.
- `RobertsonWalker.einsteinOp_flrwPlusMinusMetric_sphere3_unitTime`,
  `RobertsonWalker.einsteinOp_flrwPlusMinusMetric_sphere3_vertical`,
  `RobertsonWalker.einsteinTensor_flrwPlusMinusMetric_sphere3_unitTime_vertical`,
  `RobertsonWalker.exists_closedDeSitter_flrwPlusMinusMetric_einsteinOp`.

## References

- B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity*, Academic Press, 1983,
  Ch. 7 (Propositions 35, 42, Corollary 43) and Ch. 12 (§3, Robertson–Walker spacetimes).
* Williams Dhelonga-Biarufu, Dominique Lambert, *Exploring Weak measurements within the
  Einstein-Dirac Cosmological framework*, arXiv:2405.02108 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

namespace RobertsonWalker

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold Metric Module Set TauCeti
  TauCeti.Manifold TopologicalSpace VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

/-! ### 1. Einstein Tensor, Einstein Operator, and Metric Negation -/

section SemiRiemannianEinstein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Scoped smoothness instance for the Levi-Civita connection of a smooth nondegenerate metric. -/
scoped instance instContMDiffCovariantDerivativeLeviCivita
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

omit [FiniteDimensional ℝ E] in
private lemma metric_ext (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    {u v : TangentSpace I x} (h : ∀ z, g x u z = g x v z) : u = v :=
  sub_eq_zero.mp <| (g.nondegenerate x).1 (u - v) fun z ↦ by
    change g x (u - v) z = 0; rw [map_sub, sub_apply, h z, sub_self]

omit [FiniteDimensional ℝ E] in
/-- Metric compatibility is invariant under metric negation `-g`. -/
@[scoped simp, scoped grind =] theorem isMetricCompatible_negNondegenerateMetric_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    (negNondegenerateMetric g).IsMetricCompatible cov ↔ g.IsMetricCompatible cov := by
  have hfn : ∀ Y Z : Π x : M, TangentSpace I x,
      (fun y ↦ negNondegenerateMetric g y (Y y) (Z y)) = -(fun y ↦ g y (Y y) (Z y)) :=
    fun Y Z ↦ funext fun y ↦ negNondegenerateMetric_apply g y (Y y) (Z y)
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_iff,
    ContMDiffNondegenerateMetric.isMetricCompatible_iff]
  refine ⟨fun h x X Y Z hX hY hZ ↦ ?_, fun h x X Y Z hX hY hZ ↦ ?_⟩
  · have hneg := h hX hY hZ
    rw [hfn, mvfderiv_neg] at hneg
    simp only [neg_apply, negNondegenerateMetric_apply] at hneg
    linarith
  · rw [hfn, mvfderiv_neg]
    simp only [neg_apply, negNondegenerateMetric_apply, h hX hY hZ]; ring

/-- Being a Levi-Civita connection is invariant under metric negation `-g`. -/
@[scoped simp] theorem isLeviCivitaConnection_negNondegenerateMetric_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    (negNondegenerateMetric g).IsLeviCivitaConnection cov ↔ g.IsLeviCivitaConnection cov :=
  ⟨fun h ↦ ⟨(isMetricCompatible_negNondegenerateMetric_iff g cov).mp h.isMetricCompatible,
      h.torsion⟩,
   fun h ↦ ⟨(isMetricCompatible_negNondegenerateMetric_iff g cov).mpr h.isMetricCompatible,
      h.torsion⟩⟩

/-- The Levi-Civita connection of `g` is also a Levi-Civita connection of `-g`. -/
theorem isLeviCivitaConnection_negNondegenerateMetric_leviCivitaConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    (negNondegenerateMetric g).IsLeviCivitaConnection g.leviCivitaConnection :=
  (isLeviCivitaConnection_negNondegenerateMetric_iff g _).mpr
    g.isLeviCivitaConnection_leviCivitaConnection

/-- Metric negation preserves the canonical Levi-Civita connection. -/
@[scoped simp] theorem leviCivitaConnection_negNondegenerateMetric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    (negNondegenerateMetric g).leviCivitaConnection = g.leviCivitaConnection := by
  ext Y x v; by_cases hY : MDiffAt (T% Y) x
  · exact (negNondegenerateMetric g).isLeviCivitaConnection_leviCivitaConnection.uniqueness
      (isLeviCivitaConnection_negNondegenerateMetric_leviCivitaConnection g) hY v
  · rw [(negNondegenerateMetric g).leviCivitaConnection_eq_zero_of_not_mdifferentiableAt hY,
      g.leviCivitaConnection_eq_zero_of_not_mdifferentiableAt hY]

section CurvatureEinstein

variable [T2Space M] (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- The **covariant Einstein tensor**
$G_{g,\nabla}(x) = \mathrm{Ric}_\nabla(x) - \tfrac{1}{2} S_{g,\nabla}(x)\,g_x$. -/
def einsteinTensor (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  cov.ricciTensor x - (g.scalarCurvature cov x / 2) • (g x).toBilinForm

theorem einsteinTensor_def (x : M) :
    einsteinTensor g cov x =
      cov.ricciTensor x - (g.scalarCurvature cov x / 2) • (g x).toBilinForm := by rfl

@[simp, grind =] theorem einsteinTensor_apply (x : M) (u v : TangentSpace I x) :
    einsteinTensor g cov x u v =
      cov.ricciTensor x u v - (g.scalarCurvature cov x / 2) * g x u v := by
  simp [einsteinTensor_def]

/-- The **index-raised Einstein operator**
$\mathcal{G}_{g,\nabla}(x) = \mathrm{ricciOp}_{g,\nabla}(x) -
\tfrac{1}{2} S_{g,\nabla}(x)\,\mathrm{id}$. -/
def einsteinOp (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  g.ricciOp cov x - (g.scalarCurvature cov x / 2) • LinearMap.id

theorem einsteinOp_def (x : M) :
    einsteinOp g cov x = g.ricciOp cov x - (g.scalarCurvature cov x / 2) • LinearMap.id := by rfl

@[simp, grind =] theorem einsteinOp_apply (x : M) (u : TangentSpace I x) :
    einsteinOp g cov x u = g.ricciOp cov x u - (g.scalarCurvature cov x / 2) • u := by
  simp [einsteinOp_def]

/-- Metric lowering relates `einsteinOp` to `einsteinTensor`:
`g_x(einsteinOp u, v) = einsteinTensor(u, v)`. -/
@[grind =] theorem apply_einsteinOp_eq_einsteinTensor (x : M) (u v : TangentSpace I x) :
    g x (einsteinOp g cov x u) v = einsteinTensor g cov x u v := by
  rw [einsteinOp_apply, einsteinTensor_apply, map_sub, map_smul, sub_apply, smul_apply,
    smul_eq_mul, g.apply_ricciOp_apply]

/-- `einsteinOp` is the `metricOp` index-raising of `einsteinTensor` with respect to `g`. -/
theorem einsteinOp_eq_metricOp (x : M) :
    einsteinOp g cov x = (g x).toBilinForm.metricOp (g.nondegenerate x) (einsteinTensor g cov x) :=
  (LinearMap.BilinForm.eq_metricOp_iff (g.nondegenerate x) (einsteinTensor g cov x)
    (einsteinOp g cov x)).mpr (apply_einsteinOp_eq_einsteinTensor g cov x)

/-- Trace identity $\mathrm{tr}(\mathcal{G}_{g,\nabla}(x)) = (1 - \tfrac{m}{2}) S_{g,\nabla}(x)$. -/
theorem trace_einsteinOp (x : M) :
    trace ℝ (TangentSpace I x) (einsteinOp g cov x) =
      (1 - (finrank ℝ E : ℝ) / 2) * g.scalarCurvature cov x := by
  have hdim : finrank ℝ (TangentSpace I x) = finrank ℝ E := rfl
  rw [einsteinOp_def, map_sub, map_smul, trace_id, hdim, ← g.scalarCurvature_eq_trace_ricciOp,
    smul_eq_mul]; ring

/-- Negating the metric negates `ricciOp` for any fixed smooth connection `cov`. -/
@[scoped simp, scoped grind =] theorem ricciOp_negNondegenerateMetric (x : M) :
    (negNondegenerateMetric g).ricciOp cov x = -g.ricciOp cov x := by
  rw [ContMDiffNondegenerateMetric.ricciOp_def]
  refine ((LinearMap.BilinForm.eq_metricOp_iff ((negNondegenerateMetric g).nondegenerate x)
    (cov.ricciTensor x) (-g.ricciOp cov x)).mpr fun u v ↦ ?_).symm
  change negNondegenerateMetric g x (-g.ricciOp cov x u) v = cov.ricciTensor x u v
  simp only [map_neg, neg_apply, negNondegenerateMetric_apply,
    ContMDiffNondegenerateMetric.apply_ricciOp_apply, neg_neg]

/-- Negating the metric negates `scalarCurvature` for any fixed smooth connection `cov`. -/
@[scoped simp, scoped grind =] theorem scalarCurvature_negNondegenerateMetric (x : M) :
    (negNondegenerateMetric g).scalarCurvature cov x = -g.scalarCurvature cov x := by
  rw [ContMDiffNondegenerateMetric.scalarCurvature_eq_trace_ricciOp,
    ContMDiffNondegenerateMetric.scalarCurvature_eq_trace_ricciOp,
    ricciOp_negNondegenerateMetric, map_neg]

/-- The covariant `einsteinTensor` is invariant under metric negation `g ↦ -g`. -/
@[simp, grind =] theorem einsteinTensor_negNondegenerateMetric (x : M) :
    einsteinTensor (negNondegenerateMetric g) cov x = einsteinTensor g cov x := by
  ext u v; simp only [einsteinTensor_apply, scalarCurvature_negNondegenerateMetric,
    negNondegenerateMetric_apply]; ring

/-- The index-raised `einsteinOp` changes sign under metric negation `g ↦ -g`. -/
@[simp, grind =] theorem einsteinOp_negNondegenerateMetric (x : M) :
    einsteinOp (negNondegenerateMetric g) cov x = -einsteinOp g cov x := by
  ext u; simp only [einsteinOp_apply, ricciOp_negNondegenerateMetric,
    scalarCurvature_negNondegenerateMetric, LinearMap.neg_apply]; module

section SymmEinstein

variable {g cov}

/-- Symmetry of `einsteinTensor` for any Levi-Civita connection of `g`. -/
theorem einsteinTensor_comm (hcov : g.IsLeviCivitaConnection cov) (x : M)
    (u v : TangentSpace I x) : einsteinTensor g cov x u v = einsteinTensor g cov x v u := by
  rw [einsteinTensor_apply, einsteinTensor_apply, hcov.ricciTensor_comm, g.apply_comm]

/-- `IsSymm` wrapper for `einsteinTensor` of a Levi-Civita connection. -/
theorem einsteinTensor_isSymm (hcov : g.IsLeviCivitaConnection cov) (x : M) :
    (einsteinTensor g cov x).IsSymm := ⟨einsteinTensor_comm hcov x⟩

/-- Self-adjointness of `einsteinOp` with respect to `g` for a Levi-Civita connection. -/
theorem apply_einsteinOp_comm (hcov : g.IsLeviCivitaConnection cov) (x : M)
    (u v : TangentSpace I x) : g x (einsteinOp g cov x u) v = g x u (einsteinOp g cov x v) := by
  rw [apply_einsteinOp_eq_einsteinTensor, g.apply_comm x u, apply_einsteinOp_eq_einsteinTensor,
    einsteinTensor_comm hcov]

end SymmEinstein

private lemma ricciTensor_neg_leviCivita (x : M) :
    (negNondegenerateMetric g).leviCivitaConnection.ricciTensor x =
      g.leviCivitaConnection.ricciTensor x := by
  have hcurv := (negNondegenerateMetric g).leviCivitaConnection.curvatureTensor_congr
    (fun _ _ _ ↦ by rw [leviCivitaConnection_negNondegenerateMetric]) x
  ext u v; simp only [ricciTensor_apply, hcurv]

private lemma scalarCurvature_neg_leviCivita (x : M) :
    (negNondegenerateMetric g).scalarCurvature (negNondegenerateMetric g).leviCivitaConnection x =
      -g.scalarCurvature g.leviCivitaConnection x := by
  rw [scalarCurvature_negNondegenerateMetric, ContMDiffNondegenerateMetric.scalarCurvature_def,
    ContMDiffNondegenerateMetric.scalarCurvature_def, ricciTensor_neg_leviCivita]

private lemma einsteinTensor_neg_leviCivita (x : M) :
    einsteinTensor (negNondegenerateMetric g) (negNondegenerateMetric g).leviCivitaConnection x =
      einsteinTensor g g.leviCivitaConnection x := by
  rw [einsteinTensor_negNondegenerateMetric, einsteinTensor_def, einsteinTensor_def,
    ContMDiffNondegenerateMetric.scalarCurvature_def,
    ContMDiffNondegenerateMetric.scalarCurvature_def, ricciTensor_neg_leviCivita]

private lemma einsteinOp_neg_leviCivita (x : M) :
    einsteinOp (negNondegenerateMetric g) (negNondegenerateMetric g).leviCivitaConnection x =
      -einsteinOp g g.leviCivitaConnection x := by
  rw [einsteinOp_negNondegenerateMetric, einsteinOp_def, einsteinOp_def,
    ContMDiffNondegenerateMetric.ricciOp_def, ContMDiffNondegenerateMetric.ricciOp_def,
    ContMDiffNondegenerateMetric.scalarCurvature_def,
    ContMDiffNondegenerateMetric.scalarCurvature_def, ricciTensor_neg_leviCivita]

end CurvatureEinstein

end SemiRiemannianEinstein

/-! ### 2. O'Neill Vertical Levi-Civita Formula and GRW Curvature Operators -/

section WarpedVertical

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

/-- **O'Neill vertical Levi-Civita formula for semi-Riemannian warped products**: for a vertical
vector field `(0, V)` on `M₁ ×_f M₂` differentiable at `p.2`,
`∇_u (0, V) = (-(f g₂(u₂, V)) • grad_{g₁} f, ∇²_{u₂} V + (df(u₁) / f) • V)`. -/
theorem leviCivitaConnection_warpedNondegenerateMetric_vertical
    (g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    {f : M₁ → ℝ} (hf : ContMDiff I₁ 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    (g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂))
    {V : Π y : M₂, TangentSpace I₂ y} {p : M₁ × M₂}
    (hV : MDiffAt (T% V) p.2) (u : TangentSpace (I₁.prod I₂) p) :
    tangentSpaceProdEquiv p ((warpedNondegenerateMetric g₁ f hf hf₀ g₂).leviCivitaConnection
        (prodVectorField 0 V) p u) =
      (-(f p.1 * g₂ p.2 (tangentSpaceProdEquiv p u).2 (V p.2)) •
          g₁.sharp p.1 (mvfderiv I₁ f p.1).toLinearMap,
        g₂.leviCivitaConnection V p.2 (tangentSpaceProdEquiv p u).2 +
          (mvfderiv I₁ f p.1 (tangentSpaceProdEquiv p u).1 / f p.1) • V p.2) := by
  set gw := warpedNondegenerateMetric g₁ f hf hf₀ g₂
  set e := tangentSpaceProdEquiv (I := I₁) (J := I₂) p
  have h0₁ : MDiffAt (T% (0 : Π x : M₁, TangentSpace I₁ x)) p.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace I₁)).mdifferentiableAt one_ne_zero
  have hext : ∀ w : TangentSpace (I₁.prod I₂) p, prodVectorField
      (extend E₁ (e w).1 : Π x : M₁, TangentSpace I₁ x)
      (extend E₂ (e w).2 : Π y : M₂, TangentSpace I₂ y) p = w := fun w ↦
    e.injective <| by rw [tangentSpaceProdEquiv_prodVectorField, extend_apply_self,
      extend_apply_self]
  have hX₁ := mdifferentiableAt_extend I₁ E₁ (V := TangentSpace I₁) (e u).1
  have hX₂ := mdifferentiableAt_extend I₂ E₂ (V := TangentSpace I₂) (e u).2
  apply e.symm.injective; apply gw.injective_apply_mdifferentiableAt_vectorField p; ext Z hZ
  have hZ₁ := mdifferentiableAt_extend I₁ E₁ (V := TangentSpace I₁) (e (Z p)).1
  have hZ₂ := mdifferentiableAt_extend I₂ E₂ (V := TangentSpace I₂) (e (Z p)).2
  have hkoszul := gw.two_apply_leviCivitaConnection_eq_koszul
    (mdifferentiableAt_prodVectorField hX₁ hX₂) (mdifferentiableAt_prodVectorField h0₁ hV)
    (mdifferentiableAt_prodVectorField hZ₁ hZ₂)
  have hkos₁ : g₁.koszul (extend E₁ (e u).1) 0 (extend E₁ (e (Z p)).1) p.1 = 0 := by
    rw [← g₁.two_apply_leviCivitaConnection_eq_koszul hX₁ h0₁ hZ₁,
      g₁.leviCivitaConnection.isCovariantDerivativeOnUniv.zero]; simp
  rw [koszul_warpedNondegenerateMetric_prodVectorField g₁ hf hf₀ g₂ hX₁ h0₁ hZ₁ hX₂ hV hZ₂,
    hkos₁, ← g₂.two_apply_leviCivitaConnection_eq_koszul hX₂ hV hZ₂, hext u, hext (Z p),
    extend_apply_self, extend_apply_self, extend_apply_self, extend_apply_self] at hkoszul
  rw [e.symm_apply_apply]
  change warpedNondegenerateMetric g₁ f hf hf₀ g₂ p
      (gw.leviCivitaConnection (prodVectorField 0 V) p u) (Z p) =
    warpedNondegenerateMetric g₁ f hf hf₀ g₂ p (e.symm _) (Z p)
  rw [warpedNondegenerateMetric_apply, warpedNondegenerateMetric_apply, e.apply_symm_apply]
  simp only [Pi.zero_apply, map_zero, zero_mul, add_zero, zero_add, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul, mul_add] at hkoszul ⊢
  have hsharp : g₁ p.1 (g₁.sharp p.1 (mvfderiv I₁ f p.1).toLinearMap)
      (tangentSpaceProdEquiv p (Z p)).1 = mvfderiv I₁ f p.1 (e (Z p)).1 :=
    g₁.apply_sharp_apply p.1 (mvfderiv I₁ f p.1).toLinearMap (e (Z p)).1
  have hdiv : f p.1 ^ 2 * (mvfderiv I₁ f p.1 (e u).1 / f p.1 *
      g₂ p.2 (V p.2) (tangentSpaceProdEquiv p (Z p)).2) =
      f p.1 * (mvfderiv I₁ f p.1 (e u).1 * g₂ p.2 (V p.2) (e (Z p)).2) := by
    change f p.1 ^ 2 * (mvfderiv I₁ f p.1 (e u).1 / f p.1 * g₂ p.2 (V p.2) (e (Z p)).2) = _
    have h0 := hf₀ p.1; field_simp [h0]
  rw [hdiv, hsharp]
  have hgw_eval : gw p (gw.leviCivitaConnection (prodVectorField 0 V) p u) (Z p) =
      g₁ p.1 (e (gw.leviCivitaConnection (prodVectorField 0 V) p u)).1 (e (Z p)).1 +
        f p.1 ^ 2 * g₂ p.2 (e (gw.leviCivitaConnection (prodVectorField 0 V) p u)).2 (e (Z p)).2 :=
    warpedNondegenerateMetric_apply g₁ f hf hf₀ g₂ p _ _
  change g₁ p.1 (e (gw.leviCivitaConnection (prodVectorField 0 V) p u)).1 (e (Z p)).1 +
      f p.1 ^ 2 * g₂ p.2 (e (gw.leviCivitaConnection (prodVectorField 0 V) p u)).2 (e (Z p)).2 = _
  linarith

end WarpedVertical

section GRWCurvature

private lemma trace_prod_eq {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂] (L : (V₁ × V₂) →ₗ[ℝ] (V₁ × V₂)) :
    trace ℝ (V₁ × V₂) L = trace ℝ V₁ ((fst ℝ V₁ V₂).comp (L.comp (inl ℝ V₁ V₂))) +
      trace ℝ V₂ ((snd ℝ V₁ V₂).comp (L.comp (inr ℝ V₁ V₂))) := by
  classical
  let b₁ := finBasis ℝ V₁; let b₂ := finBasis ℝ V₂
  rw [trace_eq_matrix_trace ℝ (b₁.prod b₂), trace_eq_matrix_trace ℝ b₁, trace_eq_matrix_trace ℝ b₂]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, toMatrix_apply,
    Basis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, LinearMap.comp_apply,
    Basis.prod_repr_inl, Basis.prod_repr_inr, LinearMap.fst_apply, LinearMap.snd_apply, inl_apply,
    inr_apply]

private lemma sharp_negTimeMetric_mvfderiv (U : Opens ℝ) (f : U → ℝ) (t : U) :
    (negTimeMetric U).sharp t (mvfderiv 𝓘(ℝ, ℝ) f t).toLinearMap =
      (-timeDeriv U f t) • openRealUnitField U t := by
  symm; rw [ContMDiffNondegenerateMetric.eq_sharp_iff]; intro w
  rw [negTimeMetric_apply, map_smul, map_smul, fromTangentSpace_openRealUnitField,
    ContinuousLinearMap.coe_coe, mvfderiv_openReal_eq_mul_timeDeriv]
  simp only [smul_eq_mul, mul_one]; ring

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F]

/-- **Mostly-minus Robertson–Walker warped-product metric**
$g_{+---} = -\bar{g} = +\pi_U^*(dt^2) - f(t)^2 \pi_F^*(g_F)$ on `U × F`. -/
def flrwPlusMinusMetric (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod JF) (M := U × F) :=
  negNondegenerateMetric (grwWarpedMetric U f hf hf_pos gF)

theorem flrwPlusMinusMetric_def (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) :
    flrwPlusMinusMetric U f hf hf_pos gF =
      negNondegenerateMetric (grwWarpedMetric U f hf hf_pos gF) := by rfl

@[simp, grind =] theorem flrwPlusMinusMetric_apply (U : Opens ℝ) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (p : U × F) (v w : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    flrwPlusMinusMetric U f hf hf_pos gF p v w =
      NormedSpace.fromTangentSpace p.1.val
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p v).1) *
        NormedSpace.fromTangentSpace p.1.val
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p w).1) -
        f p.1 ^ 2 * gF.inner p.2 (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
  rw [flrwPlusMinusMetric_def, negNondegenerateMetric_apply, grwWarpedMetric_apply]; ring

variable [FiniteDimensional ℝ EF] (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f)
  (hf_pos : ∀ t : U, 0 < f t)
  (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))

/-- Signature `(1, finrank ℝ EF)` of `flrwPlusMinusMetric` at every point `p : U × F`. -/
@[simp, grind =] theorem signature_flrwPlusMinusMetric (p : U × F) :
    (flrwPlusMinusMetric U f hf hf_pos gF).signature p = (1, finrank ℝ EF) := by
  rw [flrwPlusMinusMetric_def, signature_negNondegenerateMetric, signature_grwWarpedMetric]

/-- `flrwPlusMinusMetric` and `grwWarpedMetric` share the identical Levi-Civita connection. -/
@[simp, grind =] theorem leviCivitaConnection_flrwPlusMinusMetric :
    (flrwPlusMinusMetric U f hf hf_pos gF).leviCivitaConnection =
      (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection :=
  leviCivitaConnection_negNondegenerateMetric _

/-- **Vertical Levi-Civita connection formula on a GRW warped-product spacetime**. -/
theorem leviCivitaConnection_grwWarpedMetric_vertical {V : Π y : F, TangentSpace JF y}
    {p : U × F} (hV : MDiffAt (T% V) p.2) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    tangentSpaceProdEquiv p ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
        (prodVectorField (0 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t) V) p u) =
      ((f p.1 * timeDeriv U f p.1 * gF.inner p.2 (tangentSpaceProdEquiv p u).2 (V p.2)) •
          openRealUnitField U p.1,
        gF.toNondegenerateMetric.leviCivitaConnection V p.2 (tangentSpaceProdEquiv p u).2 +
          (timeDeriv U f p.1 / f p.1) • (NormedSpace.fromTangentSpace p.1.val
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1) • V p.2)) := by
  have hvert := leviCivitaConnection_warpedNondegenerateMetric_vertical (negTimeMetric U) hf
    (fun t ↦ (hf_pos t).ne') gF.toNondegenerateMetric hV u
  rw [grwWarpedMetric_def]
  change tangentSpaceProdEquiv p
      ((warpedNondegenerateMetric (negTimeMetric U) f hf (fun t ↦ (hf_pos t).ne')
        gF.toNondegenerateMetric).leviCivitaConnection (prodVectorField 0 V) p u) = _
  rw [hvert, sharp_negTimeMetric_mvfderiv, ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    mvfderiv_openReal_eq_mul_timeDeriv]
  exact Prod.ext (by dsimp only; rw [smul_smul]; congr 1; ring)
    (by dsimp only; congr 1; rw [smul_smul]; congr 1; ring)

private abbrev vLift (V : Π y : F, TangentSpace JF y) :
    Π p : U × F, TangentSpace (𝓘(ℝ, ℝ).prod JF) p :=
  prodVectorField (0 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t) V

omit [FiniteDimensional ℝ EF] in
private lemma contMDiff_vLift {V : Π y : F, TangentSpace JF y} (hV : CMDiff ∞ (T% V)) :
    CMDiff ∞ (T% (vLift U V)) :=
  contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))) hV

omit [FiniteDimensional ℝ EF] [IsManifold JF ∞ F] in
private def sndBlock (p : U × F)
    (L : TangentSpace (𝓘(ℝ, ℝ).prod JF) p →ₗ[ℝ] TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    TangentSpace JF p.2 →ₗ[ℝ] TangentSpace JF p.2 :=
  (snd ℝ (TangentSpace 𝓘(ℝ, ℝ) p.1) (TangentSpace JF p.2)).comp
    ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).toLinearMap.comp
      (L.comp ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).symm.toLinearMap.comp
        (inr ℝ (TangentSpace 𝓘(ℝ, ℝ) p.1) (TangentSpace JF p.2)))))

omit [IsManifold JF ∞ F] in
private lemma trace_grw_eq (p : U × F)
    (L : TangentSpace (𝓘(ℝ, ℝ).prod JF) p →ₗ[ℝ] TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    trace ℝ (TangentSpace (𝓘(ℝ, ℝ).prod JF) p) L =
      NormedSpace.fromTangentSpace p.1.val (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1
        (tangentSpaceProdEquiv p (L (grwUnitTimeField (JF := JF) U F p))).1) +
      trace ℝ (TangentSpace JF p.2) (sndBlock U p L) := by
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℝ) p.1) := inferInstance
  have : FiniteDimensional ℝ (TangentSpace JF p.2) := ‹FiniteDimensional ℝ EF›
  let e := (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).toLinearEquiv
  rw [← trace_conj' L e, trace_prod_eq]; congr 1
  have h₁ : (fst ℝ _ _).comp ((e.conj L).comp (inl ℝ _ _)) =
      NormedSpace.fromTangentSpace p.1.val (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1
        (tangentSpaceProdEquiv p (L (grwUnitTimeField (JF := JF) U F p))).1) • LinearMap.id :=
    LinearMap.ext fun u₁ ↦ by
      have hu₁ : (tangentSpaceProdEquiv p).symm (u₁, 0) =
          NormedSpace.fromTangentSpace p.1.val (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 u₁) •
            grwUnitTimeField (JF := JF) U F p :=
        (tangentSpaceProdEquiv p).injective (by
          rw [(tangentSpaceProdEquiv p).apply_symm_apply, map_smul,
            tangentSpaceProdEquiv_grwUnitTimeField]
          exact Prod.ext (eq_smul_openRealUnitField U p.1 u₁) (smul_zero _).symm)
      change (tangentSpaceProdEquiv p (L ((tangentSpaceProdEquiv p).symm (u₁, 0)))).1 = _
      rw [hu₁, map_smul, map_smul, Prod.smul_fst, LinearMap.smul_apply, id_apply]
      conv_lhs => rw [eq_smul_openRealUnitField U p.1
        (tangentSpaceProdEquiv p (L (grwUnitTimeField U F p))).1]
      conv_rhs => rw [eq_smul_openRealUnitField U p.1 u₁]
      exact smul_comm _ _ _
  have hdimU : finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) p.1) = 1 := finrank_self ℝ
  rw [h₁, map_smul, trace_id, hdimU, Nat.cast_one, smul_eq_mul, mul_one]

omit [FiniteDimensional ℝ EF] [IsManifold JF ∞ F] in
private lemma eq_unitTime_add_vertical (p : U × F) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    u = NormedSpace.fromTangentSpace p.1.val
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1) •
          grwUnitTimeField (JF := JF) U F p +
        (tangentSpaceProdEquiv p).symm (0, (tangentSpaceProdEquiv p u).2) :=
  (tangentSpaceProdEquiv p).injective <| by
    rw [map_add, map_smul, tangentSpaceProdEquiv_grwUnitTimeField,
      (tangentSpaceProdEquiv p).apply_symm_apply]
    exact Prod.ext ((eq_smul_openRealUnitField U p.1 _).trans (add_zero _).symm) (by simp)

omit [FiniteDimensional ℝ EF] [IsManifold JF ∞ F] in
private lemma vLift_eq_symm (V : Π y : F, TangentSpace JF y) (p : U × F) :
    vLift U V p = (tangentSpaceProdEquiv p).symm (0, V p.2) :=
  (tangentSpaceProdEquiv p).injective (by
    rw [tangentSpaceProdEquiv_prodVectorField, (tangentSpaceProdEquiv p).apply_symm_apply]; rfl)

private lemma grw_nabla_unitTime_vLift (V : Π y : F, TangentSpace JF y) (q : U × F) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
      (grwUnitTimeField (JF := JF) U F) q (vLift U V q) =
    (timeDeriv U f q.1 / f q.1) • vLift U V q :=
  (tangentSpaceProdEquiv q).injective <| by
    rw [leviCivitaConnection_grwUnitTimeField, map_smul, tangentSpaceProdEquiv_prodVectorField]
    exact Prod.ext (smul_zero _).symm rfl

private lemma grw_nabla_vLift_vLift {W V : Π y : F, TangentSpace JF y} (hV : CMDiff ∞ (T% V)) :
    (fun q : U × F ↦ (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
      (vLift U V) q (vLift U W q)) =
    (fun q : U × F ↦ f q.1 * timeDeriv U f q.1 * gF.inner q.2 (W q.2) (V q.2)) •
      grwUnitTimeField (JF := JF) U F +
    vLift U (fun y ↦ gF.toNondegenerateMetric.leviCivitaConnection V y (W y)) := by
  funext q; apply (tangentSpaceProdEquiv q).injective
  change tangentSpaceProdEquiv q (_) = tangentSpaceProdEquiv q
    ((f q.1 * timeDeriv U f q.1 * gF.inner q.2 (W q.2) (V q.2)) • grwUnitTimeField U F q +
      vLift U (fun y ↦ gF.toNondegenerateMetric.leviCivitaConnection V y (W y)) q)
  rw [leviCivitaConnection_grwWarpedMetric_vertical U f hf hf_pos gF
      ((hV q.2).mdifferentiableAt (by simp)),
    tangentSpaceProdEquiv_prodVectorField, map_add, map_smul,
    tangentSpaceProdEquiv_grwUnitTimeField, tangentSpaceProdEquiv_prodVectorField]
  simp [map_zero]

section T2Fiber

variable [T2Space F]

private lemma grw_curvatureTensor_unitTime_right (p : U × F)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p u v
        (grwUnitTimeField (JF := JF) U F p) =
      (f p.1)⁻¹ • (mvfderiv (𝓘(ℝ, ℝ).prod JF) (timeDeriv U f ∘ Prod.fst) p u • v -
        mvfderiv (𝓘(ℝ, ℝ).prod JF) (timeDeriv U f ∘ Prod.fst) p v • u) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq (𝓘(ℝ, ℝ).prod JF) (ℝ × EF) ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq (𝓘(ℝ, ℝ).prod JF) (ℝ × EF) ∞ v
  set gw := grwWarpedMetric U f hf hf_pos gF
  let C := grwCanonicalField (JF := JF) U F f; let μ : U × F → ℝ := timeDeriv U f ∘ Prod.fst
  have hμ : MDiffAt μ p := (((contMDiff_timeDeriv hf).comp contMDiff_fst) p).mdifferentiableAt
    (by simp)
  have hXp : MDiffAt (T% X) p := (hX p).mdifferentiableAt (by simp)
  have hYp : MDiffAt (T% Y) p := (hY p).mdifferentiableAt (by simp)
  have hC : ∀ Z : Π q : U × F, TangentSpace (𝓘(ℝ, ℝ).prod JF) q,
      (fun q ↦ gw.leviCivitaConnection C q (Z q)) = μ • Z :=
    fun Z ↦ funext fun q ↦ leviCivitaConnection_grwCanonicalField U f hf hf_pos gF q (Z q)
  have : IsManifold (𝓘(ℝ, ℝ).prod JF) 2 (U × F) := IsManifold.of_le (n := ∞) (by simp)
  have htf := (gw.leviCivitaConnection.torsion_eq_zero_iff.mp
    gw.isLeviCivitaConnection_leviCivitaConnection.torsion) hXp hYp
  have hRC : gw.leviCivitaConnection.curvatureTensor p (X p) (Y p) (C p) =
      mvfderiv (𝓘(ℝ, ℝ).prod JF) μ p (X p) • Y p - mvfderiv (𝓘(ℝ, ℝ).prod JF) μ p (Y p) • X p := by
    rw [curvatureTensor_apply _ p hX hY (contMDiff_grwCanonicalField U hf),
      curvatureOperator_apply, hC Y, hC X, leviCivitaConnection_grwCanonicalField,
      gw.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hYp hμ trivial,
      gw.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hXp hμ trivial]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    rw [show timeDeriv U f p.1 = μ p from rfl, ← htf]; module
  rw [show C p = f p.1 • grwUnitTimeField U F p from
    grwCanonicalField_eq_smul_grwUnitTimeField U f p, map_smul] at hRC
  rw [← hRC, smul_smul, inv_mul_cancel₀ (hf_pos p.1).ne', one_smul]

private lemma grw_curvatureTensor_unitTime_self (p : U × F) (v₂ : TangentSpace JF p.2) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
        ((tangentSpaceProdEquiv p).symm (0, v₂))
        (grwUnitTimeField (JF := JF) U F p) (grwUnitTimeField (JF := JF) U F p) =
      -(timeDeriv U (timeDeriv U f) p.1 / f p.1) • (tangentSpaceProdEquiv p).symm (0, v₂) := by
  have hfst : ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).symm (0, v₂)).1 =
      (0 : TangentSpace 𝓘(ℝ, ℝ) p.1) := by
    rw [tangentSpaceProdEquiv_symm_apply]
  rw [grw_curvatureTensor_unitTime_right, mvfderiv_comp_fst_apply, mvfderiv_comp_fst_apply, hfst,
    show (grwUnitTimeField (JF := JF) U F p).1 = openRealUnitField U p.1 by
      rw [grwUnitTimeField_def, prodVectorField_fst],
    map_zero, zero_smul, zero_sub, ← timeDeriv_def, smul_neg, smul_smul, inv_mul_eq_div, neg_smul]

private lemma grw_curvatureTensor_unitTime_vertical (p : U × F) (v₂ w₂ : TangentSpace JF p.2) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
        ((tangentSpaceProdEquiv p).symm (0, v₂))
        (grwUnitTimeField (JF := JF) U F p) ((tangentSpaceProdEquiv p).symm (0, w₂)) =
      -(f p.1 * timeDeriv U (timeDeriv U f) p.1 * gF.inner p.2 v₂ w₂) •
        grwUnitTimeField (JF := JF) U F p := by
  have hLC := (grwWarpedMetric U f hf hf_pos gF).isLeviCivitaConnection_leviCivitaConnection
  have hfst : ∀ a : TangentSpace JF p.2,
      ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).symm (0, a)).1 =
        (0 : TangentSpace 𝓘(ℝ, ℝ) p.1) := fun a ↦ by
    rw [tangentSpaceProdEquiv_symm_apply]
  have hvv : ∀ a b : TangentSpace JF p.2,
      (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
        ((tangentSpaceProdEquiv p).symm (0, a)) ((tangentSpaceProdEquiv p).symm (0, b))
        (grwUnitTimeField (JF := JF) U F p) = 0 := fun a b ↦ by
    rw [grw_curvatureTensor_unitTime_right, mvfderiv_comp_fst_apply, mvfderiv_comp_fst_apply,
      hfst a, hfst b]
    simp only [map_zero, zero_smul, sub_self, smul_zero]
  refine metric_ext (grwWarpedMetric U f hf hf_pos gF) fun z ↦ ?_
  rw [eq_unitTime_add_vertical U p z, map_add, map_add, map_smul, map_smul]
  have hE₀ : grwWarpedMetric U f hf hf_pos gF p
      ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
        ((tangentSpaceProdEquiv p).symm (0, v₂)) (grwUnitTimeField U F p)
        ((tangentSpaceProdEquiv p).symm (0, w₂))) (grwUnitTimeField U F p) =
      f p.1 * timeDeriv U (timeDeriv U f) p.1 * gF.inner p.2 v₂ w₂ := by
    rw [hLC.apply_curvatureTensor_eq_neg, grw_curvatureTensor_unitTime_self, map_smul,
      smul_eq_mul, grwWarpedMetric_apply, (tangentSpaceProdEquiv p).apply_symm_apply,
      (tangentSpaceProdEquiv p).apply_symm_apply, ← gF.toNondegenerateMetric_apply,
      gF.toNondegenerateMetric.apply_comm p.2 w₂ v₂, gF.toNondegenerateMetric_apply]
    simp only [map_zero, mul_zero, neg_zero, zero_add]; have hf0 := (hf_pos p.1).ne'
    field_simp [hf0]
  have hZ₂ : grwWarpedMetric U f hf hf_pos gF p
      ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
        ((tangentSpaceProdEquiv p).symm (0, v₂)) (grwUnitTimeField U F p)
        ((tangentSpaceProdEquiv p).symm (0, w₂)))
      ((tangentSpaceProdEquiv p).symm (0, (tangentSpaceProdEquiv p z).2)) = 0 := by
    rw [hLC.apply_curvatureTensor_swap_pairs, hLC.apply_curvatureTensor_eq_neg, hvv, map_zero,
      neg_zero]
  have hg₀ := grwWarpedMetric_grwUnitTimeField_self U f hf hf_pos gF p
  have hg_orth : grwWarpedMetric U f hf hf_pos gF p (grwUnitTimeField U F p)
      ((tangentSpaceProdEquiv p).symm (0, (tangentSpaceProdEquiv p z).2)) = 0 := by
    rw [grwWarpedMetric_apply, tangentSpaceProdEquiv_grwUnitTimeField,
      (tangentSpaceProdEquiv p).apply_symm_apply]; simp [map_zero]
  rw [hE₀, hZ₂, map_smul, smul_apply, smul_apply, hg₀, hg_orth]
  simp only [smul_eq_mul]; ring

private lemma grw_curvatureTensor_vertical_snd (p : U × F) (u₂ v₂ w₂ : TangentSpace JF p.2) :
    (tangentSpaceProdEquiv p
      ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
        ((tangentSpaceProdEquiv p).symm (0, u₂)) ((tangentSpaceProdEquiv p).symm (0, v₂))
        ((tangentSpaceProdEquiv p).symm (0, w₂)))).2 =
      gF.toNondegenerateMetric.leviCivitaConnection.curvatureTensor p.2 u₂ v₂ w₂ +
        (timeDeriv U f p.1) ^ 2 • (gF.inner p.2 v₂ w₂ • u₂ - gF.inner p.2 u₂ w₂ • v₂) := by
  obtain ⟨X₂, hX₂, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ u₂
  obtain ⟨Y₂, hY₂, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ v₂
  obtain ⟨Z₂, hZ₂, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ w₂
  set gw := grwWarpedMetric U f hf hf_pos gF; set E₀ := grwUnitTimeField (JF := JF) U F
  set covF := gF.toNondegenerateMetric.leviCivitaConnection
  have hE₀ := contMDiff_grwUnitTimeField (JF := JF) U (F := F)
  rw [← vLift_eq_symm U X₂ p, ← vLift_eq_symm U Y₂ p, ← vLift_eq_symm U Z₂ p,
    curvatureTensor_apply _ p (contMDiff_vLift U hX₂) (contMDiff_vLift U hY₂)
      (contMDiff_vLift U hZ₂),
    curvatureTensor_apply _ p.2 hX₂ hY₂ hZ₂]
  have hsecond : ∀ {A₂ B₂ : Π y : F, TangentSpace JF y}, CMDiff ∞ (T% A₂) → CMDiff ∞ (T% B₂) →
      (tangentSpaceProdEquiv p (gw.leviCivitaConnection
        (fun q ↦ gw.leviCivitaConnection (vLift U Z₂) q (vLift U B₂ q)) p (vLift U A₂ p))).2 =
      covF (fun y ↦ covF Z₂ y (B₂ y)) p.2 (A₂ p.2) +
        (timeDeriv U f p.1 ^ 2 * gF.inner p.2 (B₂ p.2) (Z₂ p.2)) • A₂ p.2 := by
    intro A₂ B₂ _ hB₂
    let φ : U × F → ℝ := fun q ↦ f q.1 * timeDeriv U f q.1 * gF.inner q.2 (B₂ q.2) (Z₂ q.2)
    have hβ : ContMDiff JF 𝓘(ℝ) ∞ (fun y ↦ gF.inner y (B₂ y) (Z₂ y)) := by
      simpa only [ContMDiffRiemannianMetric.toNondegenerateMetric_apply] using
        contMDiff_metric_apply gF.toNondegenerateMetric hB₂ hZ₂
    have hφ : MDiffAt φ p := ((((hf.mul (contMDiff_timeDeriv hf)).comp contMDiff_fst).mul
      (hβ.comp contMDiff_snd)) p).mdifferentiableAt (by simp)
    have hBZ := contMDiff_vLift U (covF.contMDiff_apply hB₂ hZ₂)
    have hABZ : gw.leviCivitaConnection (vLift U (fun y ↦ covF Z₂ y (B₂ y))) p (vLift U A₂ p) =
        (f p.1 * timeDeriv U f p.1 * gF.inner p.2 (A₂ p.2) (covF Z₂ p.2 (B₂ p.2))) • E₀ p +
          vLift U (fun y ↦ covF (fun z ↦ covF Z₂ z (B₂ z)) y (A₂ y)) p :=
      congr_fun (grw_nabla_vLift_vLift U f hf hf_pos gF (W := A₂) (covF.contMDiff_apply hB₂ hZ₂)) p
    rw [grw_nabla_vLift_vLift U f hf hf_pos gF (W := B₂) hZ₂,
      gw.leviCivitaConnection.isCovariantDerivativeOnUniv.add
        (hφ.smul_section ((hE₀ p).mdifferentiableAt (by simp)))
        ((hBZ p).mdifferentiableAt (by simp)),
      add_apply, gw.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
        ((hE₀ p).mdifferentiableAt (by simp)) hφ trivial,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      grw_nabla_unitTime_vLift U f hf hf_pos gF A₂ p, hABZ]
    simp only [E₀, map_add, map_smul, tangentSpaceProdEquiv_grwUnitTimeField,
      tangentSpaceProdEquiv_prodVectorField, Prod.smul_snd, Prod.snd_add, smul_zero, add_zero,
      zero_add]
    rw [add_comm]; congr 1; rw [smul_smul]; congr 1
    have hf0 : f p.1 ≠ 0 := (hf_pos p.1).ne'; dsimp only [φ]; field_simp [hf0]
  have hbr_snd : (tangentSpaceProdEquiv p (gw.leviCivitaConnection (vLift U Z₂) p
      (mlieBracket (𝓘(ℝ, ℝ).prod JF) (vLift U X₂) (vLift U Y₂) p))).2 =
      covF Z₂ p.2 (mlieBracket JF X₂ Y₂ p.2) := by
    have : IsManifold 𝓘(ℝ, ℝ) (minSmoothness ℝ 2) U := by
      rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold JF (minSmoothness ℝ 2) F := by
      rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
    have h0U : MDiffAt (T% (0 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t)) p.1 :=
      (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))).mdifferentiableAt one_ne_zero
    have hbr := mlieBracket_prodVectorField h0U h0U
      ((hX₂ p.2).mdifferentiableAt (by simp)) ((hY₂ p.2).mdifferentiableAt (by simp))
    have h00 : mlieBracket 𝓘(ℝ, ℝ) (0 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t) 0 p.1 = 0 := by
      rw [mlieBracket_self]; rfl
    rw [vLift, vLift, hbr, leviCivitaConnection_grwWarpedMetric_vertical U f hf hf_pos gF
        ((hZ₂ p.2).mdifferentiableAt (by simp)),
      tangentSpaceProdEquiv_prodVectorField, h00]; simp [covF, map_zero]
  rw [curvatureOperator_apply, map_sub, map_sub, Prod.snd_sub, Prod.snd_sub,
    hsecond hX₂ hY₂, hsecond hY₂ hX₂, hbr_snd, curvatureOperator_apply]; module

/-- **Horizontal–horizontal GRW Ricci component**:
$\overline{\mathrm{Ric}}_p(\partial_t, \partial_t) = -n\,\frac{f''(t)}{f(t)}$. -/
theorem ricciTensor_grwWarpedMetric_unitTime_self (p : U × F) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.ricciTensor p
        (grwUnitTimeField (JF := JF) U F p) (grwUnitTimeField (JF := JF) U F p) =
      -(finrank ℝ EF : ℝ) * (timeDeriv U (timeDeriv U f) p.1 / f p.1) := by
  rw [ricciTensor_apply, trace_grw_eq U p]
  have h₂ : sndBlock U p ((((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor
        p).flip (grwUnitTimeField U F p)).flip (grwUnitTimeField U F p)) =
      -(timeDeriv U (timeDeriv U f) p.1 / f p.1) • LinearMap.id :=
    LinearMap.ext fun u₂ ↦ by
      change (tangentSpaceProdEquiv p
        ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (0, u₂)) (grwUnitTimeField U F p)
          (grwUnitTimeField U F p))).2 = _
      rw [grw_curvatureTensor_unitTime_self, map_smul, (tangentSpaceProdEquiv p).apply_symm_apply]
      rfl
  have hdim : finrank ℝ (TangentSpace JF p.2) = finrank ℝ EF := rfl
  simp only [flip_apply, curvatureTensor_self, LinearMap.zero_apply, map_zero, Prod.fst_zero,
    zero_add, h₂, map_smul, trace_id, hdim, smul_eq_mul]; ring

/-- **Horizontal–vertical GRW Ricci component**:
$\overline{\mathrm{Ric}}_p(\partial_t, (0, w)) = 0$. -/
@[scoped grind =] theorem ricciTensor_grwWarpedMetric_unitTime_vertical (p : U × F)
    (w : TangentSpace JF p.2) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.ricciTensor p
        (grwUnitTimeField (JF := JF) U F p) ((tangentSpaceProdEquiv p).symm (0, w)) = 0 := by
  rw [ricciTensor_apply, trace_grw_eq U p]
  have h₂ : sndBlock U p ((((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor
        p).flip (grwUnitTimeField U F p)).flip ((tangentSpaceProdEquiv p).symm (0, w))) = 0 :=
    LinearMap.ext fun u₂ ↦ by
      change (tangentSpaceProdEquiv p
        ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (0, u₂)) (grwUnitTimeField U F p)
          ((tangentSpaceProdEquiv p).symm (0, w)))).2 = 0
      rw [grw_curvatureTensor_unitTime_vertical, map_smul, tangentSpaceProdEquiv_grwUnitTimeField]
      simp
  rw [h₂, map_zero, add_zero]
  simp only [flip_apply, curvatureTensor_self, LinearMap.zero_apply, map_zero, Prod.fst_zero]

/-- **Vertical–horizontal GRW Ricci component**:
$\overline{\mathrm{Ric}}_p((0, w), \partial_t) = 0$. -/
@[scoped grind =] theorem ricciTensor_grwWarpedMetric_vertical_unitTime (p : U × F)
    (w : TangentSpace JF p.2) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.ricciTensor p
        ((tangentSpaceProdEquiv p).symm (0, w)) (grwUnitTimeField (JF := JF) U F p) = 0 := by
  have hLC := (grwWarpedMetric U f hf hf_pos gF).isLeviCivitaConnection_leviCivitaConnection
  rw [hLC.ricciTensor_comm, ricciTensor_grwWarpedMetric_unitTime_vertical]

/-- **Vertical–vertical GRW Ricci component**:
$\overline{\mathrm{Ric}}_p((0, v), (0, w)) = \mathrm{Ric}^{g_F}_{p_2}(v, w) +
(f f'' + (n - 1)(f')^2)\,g_F(v, w)$. -/
theorem ricciTensor_grwWarpedMetric_vertical (p : U × F) (v w : TangentSpace JF p.2) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.ricciTensor p
        ((tangentSpaceProdEquiv p).symm (0, v)) ((tangentSpaceProdEquiv p).symm (0, w)) =
      gF.toNondegenerateMetric.leviCivitaConnection.ricciTensor p.2 v w +
        (f p.1 * timeDeriv U (timeDeriv U f) p.1 +
          ((finrank ℝ EF : ℝ) - 1) * (timeDeriv U f p.1) ^ 2) * gF.inner p.2 v w := by
  rw [ricciTensor_apply, trace_grw_eq U p]
  let αw : TangentSpace JF p.2 →ₗ[ℝ] ℝ := (gF.toNondegenerateMetric p.2).toBilinForm.flip w
  have hαw : ∀ u₂, αw u₂ = gF.inner p.2 u₂ w :=
    fun u₂ ↦ ContMDiffRiemannianMetric.toNondegenerateMetric_apply gF p.2 u₂ w
  have h₂ : sndBlock U p ((((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor
        p).flip ((tangentSpaceProdEquiv p).symm (0, v))).flip
        ((tangentSpaceProdEquiv p).symm (0, w))) =
      (((gF.toNondegenerateMetric.leviCivitaConnection.curvatureTensor p.2).flip v).flip w) +
        (timeDeriv U f p.1) ^ 2 • (gF.inner p.2 v w • LinearMap.id - αw.smulRight v) :=
    LinearMap.ext fun u₂ ↦ by
      change (tangentSpaceProdEquiv p
        ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (0, u₂)) ((tangentSpaceProdEquiv p).symm (0, v))
          ((tangentSpaceProdEquiv p).symm (0, w)))).2 = _
      rw [grw_curvatureTensor_vertical_snd]; simp [flip_apply, hαw]
  have hdimF : finrank ℝ (TangentSpace JF p.2) = finrank ℝ EF := rfl
  rw [h₂, map_add, ← ricciTensor_apply, map_smul, map_sub, map_smul, trace_id, hdimF,
    trace_smulRight, hαw]
  simp only [flip_apply]
  rw [curvatureTensor_antisymm, LinearMap.neg_apply, grw_curvatureTensor_unitTime_vertical,
    neg_smul, neg_neg, map_smul, tangentSpaceProdEquiv_grwUnitTimeField, Prod.smul_fst, map_smul,
    map_smul, fromTangentSpace_openRealUnitField]; simp only [smul_eq_mul, mul_one]; ring

private lemma ricciTensor_toNondegenerateMetric_eq_riemannianBundle
    [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
    [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)]
    (hgF : ∀ y (v w : TangentSpace JF y), gF.inner y v w = inner ℝ v w)
    (y : F) (v w : TangentSpace JF y) :
    gF.toNondegenerateMetric.leviCivitaConnection.ricciTensor y v w =
      (CovariantDerivative.leviCivitaConnection JF F).ricciTensor y v w := by
  have heq : ∀ (Z : Π z : F, TangentSpace JF z), CMDiff ∞ (T% Z) → ∀ z,
      gF.toNondegenerateMetric.leviCivitaConnection Z z =
        CovariantDerivative.leviCivitaConnection JF F Z z := fun Z hZ z ↦ by
    ext u; exact gF.toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
      (fun q a b ↦ (gF.toNondegenerateMetric_apply q a b).trans (hgF q a b))
      ((hZ z).mdifferentiableAt (by simp)) u
  rw [ricciTensor_apply, ricciTensor_apply,
    gF.toNondegenerateMetric.leviCivitaConnection.curvatureTensor_congr heq y]

/-- **Vertical–vertical GRW Ricci component with `CovariantDerivative.leviCivitaConnection`**:
when `gF` agrees with an installed smooth `RiemannianBundle` on `F`, the fiber Ricci term is
`(CovariantDerivative.leviCivitaConnection JF F).ricciTensor p.2 v w`. -/
theorem ricciTensor_grwWarpedMetric_vertical_of_riemannianBundle
    [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
    [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)]
    (hgF : ∀ y (v w : TangentSpace JF y), gF.inner y v w = inner ℝ v w)
    (p : U × F) (v w : TangentSpace JF p.2) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.ricciTensor p
        ((tangentSpaceProdEquiv p).symm (0, v)) ((tangentSpaceProdEquiv p).symm (0, w)) =
      (CovariantDerivative.leviCivitaConnection JF F).ricciTensor p.2 v w +
        (f p.1 * timeDeriv U (timeDeriv U f) p.1 +
          ((finrank ℝ EF : ℝ) - 1) * (timeDeriv U f p.1) ^ 2) * gF.inner p.2 v w := by
  rw [ricciTensor_grwWarpedMetric_vertical,
    ricciTensor_toNondegenerateMetric_eq_riemannianBundle gF hgF]

/-- **Horizontal GRW Ricci operator eigenvalue**:
$\bar{Q}_p(\partial_t) = \left(n\,\frac{f''(t)}{f(t)}\right)\partial_t$. -/
theorem ricciOp_grwWarpedMetric_unitTime (p : U × F) :
    (grwWarpedMetric U f hf hf_pos gF).ricciOp
        (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection p
        (grwUnitTimeField (JF := JF) U F p) =
      ((finrank ℝ EF : ℝ) * (timeDeriv U (timeDeriv U f) p.1 / f p.1)) •
        grwUnitTimeField (JF := JF) U F p := by
  refine metric_ext (grwWarpedMetric U f hf hf_pos gF) fun z ↦ ?_
  rw [eq_unitTime_add_vertical U p z, (grwWarpedMetric U f hf hf_pos gF).apply_ricciOp_apply]
  simp only [map_add, map_smul, smul_apply, smul_eq_mul,
    ricciTensor_grwWarpedMetric_unitTime_self, ricciTensor_grwWarpedMetric_unitTime_vertical,
    add_zero]
  have hg₀ := grwWarpedMetric_grwUnitTimeField_self U f hf hf_pos gF p
  have hg_orth : grwWarpedMetric U f hf hf_pos gF p (grwUnitTimeField U F p)
      ((tangentSpaceProdEquiv p).symm (0, (tangentSpaceProdEquiv p z).2)) = 0 := by
    rw [grwWarpedMetric_apply, tangentSpaceProdEquiv_grwUnitTimeField,
      (tangentSpaceProdEquiv p).apply_symm_apply]; simp [map_zero]
  rw [hg₀, hg_orth]; ring

/-- **Vertical GRW Ricci operator action**:
$\bar{Q}_p(0, v) = \big(0, f(t)^{-2} Q^{g_F}(v) +
(\frac{f''}{f} + (n-1)\frac{(f')^2}{f^2}) v\big)$. -/
theorem ricciOp_grwWarpedMetric_vertical (p : U × F) (v : TangentSpace JF p.2) :
    (grwWarpedMetric U f hf hf_pos gF).ricciOp
        (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection p
        ((tangentSpaceProdEquiv p).symm (0, v)) =
      (tangentSpaceProdEquiv p).symm (0, (f p.1 ^ 2)⁻¹ •
          gF.toNondegenerateMetric.ricciOp gF.toNondegenerateMetric.leviCivitaConnection p.2 v +
        (timeDeriv U (timeDeriv U f) p.1 / f p.1 +
          ((finrank ℝ EF : ℝ) - 1) * (timeDeriv U f p.1 / f p.1) ^ 2) • v) := by
  refine metric_ext (grwWarpedMetric U f hf hf_pos gF) fun z ↦ ?_
  rw [eq_unitTime_add_vertical U p z, (grwWarpedMetric U f hf hf_pos gF).apply_ricciOp_apply]
  simp only [map_add, map_smul, ricciTensor_grwWarpedMetric_vertical_unitTime,
    ricciTensor_grwWarpedMetric_vertical, smul_eq_mul, mul_zero, zero_add]
  have hg_orth : grwWarpedMetric U f hf hf_pos gF p ((tangentSpaceProdEquiv p).symm
      (0, (f p.1 ^ 2)⁻¹ •
          gF.toNondegenerateMetric.ricciOp gF.toNondegenerateMetric.leviCivitaConnection p.2 v +
        (timeDeriv U (timeDeriv U f) p.1 / f p.1 +
          ((finrank ℝ EF : ℝ) - 1) * (timeDeriv U f p.1 / f p.1) ^ 2) • v))
      (grwUnitTimeField U F p) = 0 := by
    rw [grwWarpedMetric_apply, (tangentSpaceProdEquiv p).apply_symm_apply,
      tangentSpaceProdEquiv_grwUnitTimeField]; simp [map_zero]
  change _ = _ * grwWarpedMetric U f hf hf_pos gF p _ _ + grwWarpedMetric U f hf hf_pos gF p _ _
  rw [hg_orth, mul_zero, zero_add, grwWarpedMetric_apply,
    (tangentSpaceProdEquiv p).apply_symm_apply, (tangentSpaceProdEquiv p).apply_symm_apply]
  simp only [map_zero, mul_zero, neg_zero, zero_add, map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, ← ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    gF.toNondegenerateMetric.apply_ricciOp_apply]
  have hf0 : f p.1 ≠ 0 := (hf_pos p.1).ne'; field_simp [hf0]

/-- **Scalar curvature of a GRW warped-product spacetime** (signature $(-, +, \dots, +)$). -/
theorem scalarCurvature_grwWarpedMetric (p : U × F) :
    (grwWarpedMetric U f hf hf_pos gF).scalarCurvature
        (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection p =
      gF.toNondegenerateMetric.scalarCurvature
          gF.toNondegenerateMetric.leviCivitaConnection p.2 / f p.1 ^ 2 +
        2 * (finrank ℝ EF : ℝ) * (timeDeriv U (timeDeriv U f) p.1 / f p.1) +
        (finrank ℝ EF : ℝ) * ((finrank ℝ EF : ℝ) - 1) * (timeDeriv U f p.1 / f p.1) ^ 2 := by
  rw [ContMDiffNondegenerateMetric.scalarCurvature_eq_trace_ricciOp, trace_grw_eq U p]
  have h₂ : sndBlock U p ((grwWarpedMetric U f hf hf_pos gF).ricciOp
        (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection p) =
      (f p.1 ^ 2)⁻¹ •
        gF.toNondegenerateMetric.ricciOp gF.toNondegenerateMetric.leviCivitaConnection p.2 +
      (timeDeriv U (timeDeriv U f) p.1 / f p.1 +
        ((finrank ℝ EF : ℝ) - 1) * (timeDeriv U f p.1 / f p.1) ^ 2) • LinearMap.id :=
    LinearMap.ext fun u₂ ↦ by
      change (tangentSpaceProdEquiv p ((grwWarpedMetric U f hf hf_pos gF).ricciOp
        (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection p
        ((tangentSpaceProdEquiv p).symm (0, u₂)))).2 = _
      rw [ricciOp_grwWarpedMetric_vertical, (tangentSpaceProdEquiv p).apply_symm_apply]; rfl
  have hdimF : finrank ℝ (TangentSpace JF p.2) = finrank ℝ EF := rfl
  rw [ricciOp_grwWarpedMetric_unitTime, map_smul, tangentSpaceProdEquiv_grwUnitTimeField,
    Prod.smul_fst, map_smul, map_smul, fromTangentSpace_openRealUnitField, h₂, map_add, map_smul,
    ← ContMDiffNondegenerateMetric.scalarCurvature_eq_trace_ricciOp, map_smul, trace_id, hdimF]
  simp only [smul_eq_mul, mul_one]; ring

/-- **Scalar curvature of `flrwPlusMinusMetric`** (signature $(+, -, \dots, -)$). -/
theorem scalarCurvature_flrwPlusMinusMetric (p : U × F) :
    (flrwPlusMinusMetric U f hf hf_pos gF).scalarCurvature
        (flrwPlusMinusMetric U f hf hf_pos gF).leviCivitaConnection p =
      -(gF.toNondegenerateMetric.scalarCurvature
          gF.toNondegenerateMetric.leviCivitaConnection p.2 / f p.1 ^ 2 +
        2 * (finrank ℝ EF : ℝ) * (timeDeriv U (timeDeriv U f) p.1 / f p.1) +
        (finrank ℝ EF : ℝ) * ((finrank ℝ EF : ℝ) - 1) * (timeDeriv U f p.1 / f p.1) ^ 2) := by
  rw [flrwPlusMinusMetric_def, scalarCurvature_neg_leviCivita, scalarCurvature_grwWarpedMetric]

/-- **Temporal eigenvalue of `einsteinOp` on `grwWarpedMetric`**
(signature $(-, +, \dots, +)$). -/
theorem einsteinOp_grwWarpedMetric_unitTime (p : U × F) :
    einsteinOp (grwWarpedMetric U f hf hf_pos gF)
        (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection p
        (grwUnitTimeField (JF := JF) U F p) =
      -(gF.toNondegenerateMetric.scalarCurvature
            gF.toNondegenerateMetric.leviCivitaConnection p.2 / (2 * f p.1 ^ 2) +
          (finrank ℝ EF : ℝ) * ((finrank ℝ EF : ℝ) - 1) / 2 *
            (timeDeriv U f p.1 / f p.1) ^ 2) • grwUnitTimeField (JF := JF) U F p := by
  rw [einsteinOp_apply, ricciOp_grwWarpedMetric_unitTime, scalarCurvature_grwWarpedMetric,
    ← sub_smul]
  congr 1; have hf0 : f p.1 ≠ 0 := (hf_pos p.1).ne'; field_simp [hf0]; ring

/-- **Spatial vertical action of `einsteinOp` on `grwWarpedMetric`**
(signature $(-, +, \dots, +)$). -/
theorem einsteinOp_grwWarpedMetric_vertical (p : U × F) (v : TangentSpace JF p.2) :
    einsteinOp (grwWarpedMetric U f hf hf_pos gF)
        (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection p
        ((tangentSpaceProdEquiv p).symm (0, v)) =
      (tangentSpaceProdEquiv p).symm (0, (f p.1 ^ 2)⁻¹ •
          einsteinOp gF.toNondegenerateMetric gF.toNondegenerateMetric.leviCivitaConnection p.2 v -
        (((finrank ℝ EF : ℝ) - 1) * (timeDeriv U (timeDeriv U f) p.1 / f p.1) +
          ((finrank ℝ EF : ℝ) - 1) * ((finrank ℝ EF : ℝ) - 2) / 2 *
            (timeDeriv U f p.1 / f p.1) ^ 2) • v) := by
  rw [einsteinOp_apply, ricciOp_grwWarpedMetric_vertical, scalarCurvature_grwWarpedMetric]
  apply (tangentSpaceProdEquiv p).injective
  rw [map_sub, map_smul, (tangentSpaceProdEquiv p).apply_symm_apply,
    (tangentSpaceProdEquiv p).apply_symm_apply, (tangentSpaceProdEquiv p).apply_symm_apply]
  refine Prod.ext (by simp) ?_
  simp only [Prod.snd_sub, Prod.smul_snd, einsteinOp_apply, smul_sub]
  rw [add_sub_assoc, ← sub_smul, sub_sub, smul_smul, ← add_smul]
  conv_rhs => rw [sub_eq_add_neg, ← neg_smul]
  congr 2; have hf0 : f p.1 ≠ 0 := (hf_pos p.1).ne'; field_simp [hf0]; ring

/-- **Temporal eigenvalue of `einsteinOp` on `flrwPlusMinusMetric`**
(signature $(+, -, \dots, -)$). -/
theorem einsteinOp_flrwPlusMinusMetric_unitTime (p : U × F) :
    einsteinOp (flrwPlusMinusMetric U f hf hf_pos gF)
        (flrwPlusMinusMetric U f hf hf_pos gF).leviCivitaConnection p
        (grwUnitTimeField (JF := JF) U F p) =
      (gF.toNondegenerateMetric.scalarCurvature
          gF.toNondegenerateMetric.leviCivitaConnection p.2 / (2 * f p.1 ^ 2) +
        (finrank ℝ EF : ℝ) * ((finrank ℝ EF : ℝ) - 1) / 2 *
          (timeDeriv U f p.1 / f p.1) ^ 2) • grwUnitTimeField (JF := JF) U F p := by
  rw [flrwPlusMinusMetric_def, einsteinOp_neg_leviCivita, LinearMap.neg_apply,
    einsteinOp_grwWarpedMetric_unitTime, neg_smul, neg_neg]

/-- **Spatial vertical action of `einsteinOp` on `flrwPlusMinusMetric`**
(signature $(+, -, \dots, -)$). -/
theorem einsteinOp_flrwPlusMinusMetric_vertical (p : U × F) (v : TangentSpace JF p.2) :
    einsteinOp (flrwPlusMinusMetric U f hf hf_pos gF)
        (flrwPlusMinusMetric U f hf hf_pos gF).leviCivitaConnection p
        ((tangentSpaceProdEquiv p).symm (0, v)) =
      (tangentSpaceProdEquiv p).symm (0, -(f p.1 ^ 2)⁻¹ •
          einsteinOp gF.toNondegenerateMetric gF.toNondegenerateMetric.leviCivitaConnection p.2 v +
        (((finrank ℝ EF : ℝ) - 1) * (timeDeriv U (timeDeriv U f) p.1 / f p.1) +
          ((finrank ℝ EF : ℝ) - 1) * ((finrank ℝ EF : ℝ) - 2) / 2 *
            (timeDeriv U f p.1 / f p.1) ^ 2) • v) := by
  rw [flrwPlusMinusMetric_def, einsteinOp_neg_leviCivita, LinearMap.neg_apply,
    einsteinOp_grwWarpedMetric_vertical]
  apply (tangentSpaceProdEquiv p).injective
  rw [map_neg, (tangentSpaceProdEquiv p).apply_symm_apply,
    (tangentSpaceProdEquiv p).apply_symm_apply]
  exact Prod.ext (by simp) (by simp only [Prod.snd_neg]; module)

/-- Mixed horizontal–vertical off-diagonal `einsteinTensor` vanishes on `grwWarpedMetric`. -/
@[grind =] theorem einsteinTensor_grwWarpedMetric_unitTime_vertical (p : U × F)
    (w : TangentSpace JF p.2) :
    einsteinTensor (grwWarpedMetric U f hf hf_pos gF)
        (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection p
        (grwUnitTimeField (JF := JF) U F p) ((tangentSpaceProdEquiv p).symm (0, w)) = 0 := by
  rw [einsteinTensor_apply, ricciTensor_grwWarpedMetric_unitTime_vertical, grwWarpedMetric_apply,
    tangentSpaceProdEquiv_grwUnitTimeField, (tangentSpaceProdEquiv p).apply_symm_apply]
  simp [map_zero]

/-- Mixed horizontal–vertical off-diagonal `einsteinTensor` vanishes on `flrwPlusMinusMetric`. -/
@[grind =] theorem einsteinTensor_flrwPlusMinusMetric_unitTime_vertical (p : U × F)
    (w : TangentSpace JF p.2) :
    einsteinTensor (flrwPlusMinusMetric U f hf hf_pos gF)
        (flrwPlusMinusMetric U f hf hf_pos gF).leviCivitaConnection p
        (grwUnitTimeField (JF := JF) U F p) ((tangentSpaceProdEquiv p).symm (0, w)) = 0 := by
  rw [flrwPlusMinusMetric_def, einsteinTensor_neg_leviCivita,
    einsteinTensor_grwWarpedMetric_unitTime_vertical]

end T2Fiber

end GRWCurvature

/-! ### 3. Closed Robertson–Walker (`S³` Fiber) Einstein Operator Specialization -/

section ClosedSphere3

/-- Scoped dimension witness `finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1` for `S³ ⊂ ℝ⁴`. -/
scoped instance instFactFinrankEuclideanSpaceFin4 :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 3 + 1)]

private lemma sphere3_ricciOp (y : sphere (0 : E) 1) (v : TangentSpace (𝓡 3) y) :
    (((sphereRoundMetric (E := E) (n := 3)).ofLE (m := ∞) le_top).toNondegenerateMetric).ricciOp
      (((sphereRoundMetric (E := E) (n := 3)).ofLE (m := ∞)
        le_top).toNondegenerateMetric).leviCivitaConnection y v = (2 : ℝ) • v := by
  let gS := (sphereRoundMetric (E := E) (n := 3)).ofLE (m := ∞) le_top
  have : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 3) x) := IsContMDiffRiemannianBundle.of_le le_top
  have hgS : ∀ q (a b : TangentSpace (𝓡 3) q), gS.inner q a b = inner ℝ a b := fun q a b ↦ by
    change ((sphereRoundMetric (E := E) (n := 3)).ofLE (m := ∞) le_top).inner q a b = inner ℝ a b
    rw [ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner, ← inner_tangentSpace_sphere]
  refine metric_ext gS.toNondegenerateMetric fun w ↦ ?_
  rw [gS.toNondegenerateMetric.apply_ricciOp_apply,
    ricciTensor_toNondegenerateMetric_eq_riemannianBundle gS hgS, ricciTensor_sphere, map_smul,
    smul_apply, ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hgS, smul_eq_mul]; norm_num

private lemma sphere3_scalarCurvature (y : sphere (0 : E) 1) :
    (((sphereRoundMetric (E := E) (n := 3)).ofLE
        (m := ∞) le_top).toNondegenerateMetric).scalarCurvature
      (((sphereRoundMetric (E := E) (n := 3)).ofLE (m := ∞)
        le_top).toNondegenerateMetric).leviCivitaConnection y = 6 := by
  rw [ContMDiffNondegenerateMetric.scalarCurvature_eq_trace_ricciOp]
  have hQ : (((sphereRoundMetric (E := E) (n := 3)).ofLE
        (m := ∞) le_top).toNondegenerateMetric).ricciOp
      (((sphereRoundMetric (E := E) (n := 3)).ofLE (m := ∞)
        le_top).toNondegenerateMetric).leviCivitaConnection y = (2 : ℝ) • LinearMap.id :=
    LinearMap.ext (sphere3_ricciOp y)
  have hdim : finrank ℝ (TangentSpace (𝓡 3) y) = 3 := finrank_euclideanSpace_fin
  rw [hQ, map_smul, trace_id, hdim]; norm_num

private lemma sphere3_einsteinOp (y : sphere (0 : E) 1) (v : TangentSpace (𝓡 3) y) :
    einsteinOp (((sphereRoundMetric (E := E) (n := 3)).ofLE (m := ∞) le_top).toNondegenerateMetric)
      (((sphereRoundMetric (E := E) (n := 3)).ofLE (m := ∞)
        le_top).toNondegenerateMetric).leviCivitaConnection y v = -v := by
  rw [einsteinOp_apply, sphere3_ricciOp, sphere3_scalarCurvature, ← sub_smul]; norm_num

variable (U : Opens ℝ) (R : U → ℝ) (hR : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ R) (hR_pos : ∀ t : U, 0 < R t)

/-- **Closed $S^3$ Robertson–Walker temporal Friedmann Einstein operator** on
`flrwPlusMinusMetric` ($ds^2 = dt^2 - R(t)^2 d\sigma_{S^3}^2$):
$\mathcal{G}(\partial_t) = \frac{3((R'(t))^2 + 1)}{R(t)^2}\,\partial_t$. -/
theorem einsteinOp_flrwPlusMinusMetric_sphere3_unitTime (p : U × sphere (0 : E) 1) :
    einsteinOp
        (flrwPlusMinusMetric U R hR hR_pos ((sphereRoundMetric (E := E) (n := 3)).ofLE (m := ∞)
          le_top))
        (flrwPlusMinusMetric U R hR hR_pos ((sphereRoundMetric (E := E) (n := 3)).ofLE (m := ∞)
          le_top)).leviCivitaConnection p
        (grwUnitTimeField (JF := 𝓡 3) U (sphere (0 : E) 1) p) =
      (3 * ((timeDeriv U R p.1) ^ 2 + 1) / (R p.1) ^ 2) •
        grwUnitTimeField (JF := 𝓡 3) U (sphere (0 : E) 1) p := by
  rw [einsteinOp_flrwPlusMinusMetric_unitTime, sphere3_scalarCurvature, finrank_euclideanSpace_fin]
  congr 1; have hR0 : R p.1 ≠ 0 := (hR_pos p.1).ne'; field_simp [hR0]; ring

/-- **Closed $S^3$ Robertson–Walker spatial Raychaudhuri Einstein operator** on
`flrwPlusMinusMetric` ($ds^2 = dt^2 - R(t)^2 d\sigma_{S^3}^2$):
$\mathcal{G}(0, w) = \big(\frac{2 R''(t)}{R(t)} + \frac{(R'(t))^2 + 1}{R(t)^2}\big)(0, w)$. -/
theorem einsteinOp_flrwPlusMinusMetric_sphere3_vertical (p : U × sphere (0 : E) 1)
    (w : TangentSpace (𝓡 3) p.2) :
    einsteinOp
        (flrwPlusMinusMetric U R hR hR_pos ((sphereRoundMetric (E := E) (n := 3)).ofLE (m := ∞)
          le_top))
        (flrwPlusMinusMetric U R hR hR_pos ((sphereRoundMetric (E := E) (n := 3)).ofLE (m := ∞)
          le_top)).leviCivitaConnection p ((tangentSpaceProdEquiv p).symm (0, w)) =
      (2 * (timeDeriv U (timeDeriv U R) p.1 / R p.1) +
          ((timeDeriv U R p.1) ^ 2 + 1) / (R p.1) ^ 2) •
        (tangentSpaceProdEquiv p).symm (0, w) := by
  rw [einsteinOp_flrwPlusMinusMetric_vertical, sphere3_einsteinOp, finrank_euclideanSpace_fin]
  apply (tangentSpaceProdEquiv p).injective
  rw [(tangentSpaceProdEquiv p).apply_symm_apply, map_smul,
    (tangentSpaceProdEquiv p).apply_symm_apply]
  refine Prod.ext (by simp) ?_; dsimp only; rw [smul_neg, neg_smul, neg_neg, ← add_smul]
  congr 1; have hR0 : R p.1 ≠ 0 := (hR_pos p.1).ne'; field_simp [hR0]; ring

/-- **Vanishing mixed off-diagonal `einsteinTensor`**
(`unitTime` first, spatial vertical second). -/
@[grind =]
theorem einsteinTensor_flrwPlusMinusMetric_sphere3_unitTime_vertical (p : U × sphere (0 : E) 1)
    (w : TangentSpace (𝓡 3) p.2) :
    einsteinTensor
        (flrwPlusMinusMetric U R hR hR_pos ((sphereRoundMetric (E := E) (n := 3)).ofLE (m := ∞)
          le_top))
        (flrwPlusMinusMetric U R hR hR_pos ((sphereRoundMetric (E := E) (n := 3)).ofLE (m := ∞)
          le_top)).leviCivitaConnection p
        (grwUnitTimeField (JF := 𝓡 3) U (sphere (0 : E) 1) p)
        ((tangentSpaceProdEquiv p).symm (0, w)) = 0 :=
  einsteinTensor_flrwPlusMinusMetric_unitTime_vertical U R hR hR_pos _ p w

/-- **Vanishing mixed off-diagonal `einsteinTensor`**
(spatial vertical first, `unitTime` second). -/
@[grind =]
theorem einsteinTensor_flrwPlusMinusMetric_sphere3_vertical_unitTime (p : U × sphere (0 : E) 1)
    (w : TangentSpace (𝓡 3) p.2) :
    einsteinTensor
        (flrwPlusMinusMetric U R hR hR_pos ((sphereRoundMetric (E := E) (n := 3)).ofLE (m := ∞)
          le_top))
        (flrwPlusMinusMetric U R hR hR_pos ((sphereRoundMetric (E := E) (n := 3)).ofLE (m := ∞)
          le_top)).leviCivitaConnection p ((tangentSpaceProdEquiv p).symm (0, w))
        (grwUnitTimeField (JF := 𝓡 3) U (sphere (0 : E) 1) p) = 0 := by
  have hLC := (flrwPlusMinusMetric U R hR hR_pos ((sphereRoundMetric (E := E) (n := 3)).ofLE
    (m := ∞) le_top)).isLeviCivitaConnection_leviCivitaConnection
  rw [einsteinTensor_comm hLC, einsteinTensor_flrwPlusMinusMetric_sphere3_unitTime_vertical]

end ClosedSphere3

section ClosedDeSitterWitness

/-- **Non-vacuity and de Sitter Einstein-space witness**: on `(⊤ : Opens ℝ) × S³` with
$S^3 \subset \mathbb{R}^4$ and closed de Sitter scale factor $R(t) = \cosh t > 0$, the
Robertson–Walker metric `flrwPlusMinusMetric` has signature `(1, 3)` and satisfies the vacuum
cosmological Einstein equation $\mathcal{G}(u) = 3 u$ identically. -/
theorem exists_closedDeSitter_flrwPlusMinusMetric_einsteinOp :
    ∃ (R : (⊤ : Opens ℝ) → ℝ) (hR : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ R)
      (hR_pos : ∀ t : (⊤ : Opens ℝ), 0 < R t),
      let g := flrwPlusMinusMetric (⊤ : Opens ℝ) R hR hR_pos
        ((sphereRoundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).ofLE (m := ∞) le_top)
      (∀ p, g.signature p = (1, 3)) ∧
      (∀ p (u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p),
        einsteinOp g g.leviCivitaConnection p u = (3 : ℝ) • u) := by
  let R : (⊤ : Opens ℝ) → ℝ := Real.cosh ∘ Subtype.val
  have hR : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ R := Real.contDiff_cosh.contMDiff.comp contMDiff_subtypeVal
  have hR_pos : ∀ t : (⊤ : Opens ℝ), 0 < R t := fun t ↦ Real.cosh_pos t.val
  refine ⟨R, hR, hR_pos, fun p ↦ ?_, fun p u ↦ ?_⟩
  · rw [signature_flrwPlusMinusMetric, finrank_euclideanSpace_fin]
  · have hR' : timeDeriv (⊤ : Opens ℝ) R = Real.sinh ∘ Subtype.val := by
      funext t; rw [timeDeriv_comp_subtypeVal (⊤ : Opens ℝ)
        (Real.hasDerivAt_cosh t.val).differentiableAt, Real.deriv_cosh]; rfl
    have hR'' : ∀ t : (⊤ : Opens ℝ),
        timeDeriv (⊤ : Opens ℝ) (timeDeriv (⊤ : Opens ℝ) R) t = Real.cosh t.val := fun t ↦ by
      rw [hR', timeDeriv_comp_subtypeVal (⊤ : Opens ℝ)
        (Real.hasDerivAt_sinh t.val).differentiableAt, Real.deriv_sinh]
    have hcosh0 : Real.cosh p.1.val ≠ 0 := (Real.cosh_pos p.1.val).ne'
    have hid : Real.sinh p.1.val ^ 2 + 1 = Real.cosh p.1.val ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq p.1.val]
    have h1 : timeDeriv (⊤ : Opens ℝ) R p.1 = Real.sinh p.1.val := congr_fun hR' p.1
    have htemp : 3 * ((timeDeriv (⊤ : Opens ℝ) R p.1) ^ 2 + 1) / (R p.1) ^ 2 = 3 := by
      change 3 * ((timeDeriv (⊤ : Opens ℝ) R p.1) ^ 2 + 1) / (Real.cosh p.1.val) ^ 2 = 3
      rw [h1, hid]; field_simp [hcosh0]
    have hspat : 2 * (timeDeriv (⊤ : Opens ℝ) (timeDeriv (⊤ : Opens ℝ) R) p.1 / R p.1) +
        ((timeDeriv (⊤ : Opens ℝ) R p.1) ^ 2 + 1) / (R p.1) ^ 2 = 3 := by
      change 2 * (timeDeriv (⊤ : Opens ℝ) (timeDeriv (⊤ : Opens ℝ) R) p.1 / Real.cosh p.1.val) +
        ((timeDeriv (⊤ : Opens ℝ) R p.1) ^ 2 + 1) / (Real.cosh p.1.val) ^ 2 = 3
      rw [hR'', h1, hid]; field_simp [hcosh0]; norm_num
    conv_lhs => rw [eq_unitTime_add_vertical (⊤ : Opens ℝ) p u]
    rw [map_add, map_smul, einsteinOp_flrwPlusMinusMetric_sphere3_unitTime,
      einsteinOp_flrwPlusMinusMetric_sphere3_vertical, htemp, hspat, smul_comm, ← smul_add,
      ← eq_unitTime_add_vertical (⊤ : Opens ℝ) p u]

end ClosedDeSitterWitness

end RobertsonWalker
