module

public import PaperLib.Geometry.RobertsonWalker.Spacetime

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorField.Derivation

/-!
# Concircular Vector Fields, Conformality, and Structural Curvature Identities

Building on `PaperLib.Geometry.RobertsonWalker.Spacetime`, this module develops Fialkow's
concircular vector fields ($\nabla_u v = \mu u$) on smooth pseudo-Riemannian manifolds, proving
automatic uniqueness and $C^\infty$ smoothness of the concircular factor $\mu$, Lie-derivative
conformality ($\mathcal{L}_v g = 2\mu g$), closedness of the metric-dual $1$-form, and the full
system of structural differential, geodesic, Weingarten, and mixed sectional-curvature equations for
timelike concircular vector fields.

## Main declarations

- `TauCeti.Manifold.IsConcircularVectorField`,
  `TauCeti.Manifold.IsTimelikeConcircularVectorField`,
  `TauCeti.Manifold.AdmitsTimelikeConcircularVectorField`,
  `TauCeti.Manifold.concircularFactor_unique`,
  `TauCeti.Manifold.contMDiff_concircularFactor`,
  `TauCeti.Manifold.isTimelikeConcircularVectorField_grwCanonicalField`.
- `TauCeti.Manifold.mlieDerivMetric`,
  `TauCeti.Manifold.mlieDerivMetric_eq_two_mul_of_isConcircularVectorField`,
  `TauCeti.Manifold.exteriorDerivDualForm_eq_zero`.
- `TauCeti.Manifold.timelikeSpeed`, `TauCeti.Manifold.unitTimelikeDir`,
  `TauCeti.Manifold.curvatureOperator_concircular`,
  `TauCeti.Manifold.mvfderiv_concircularFactor_eq_zero_of_ortho`,
  `TauCeti.Manifold.sharp_mvfderiv_concircularFactor`,
  `TauCeti.Manifold.mvfderiv_timelikeSpeed`,
  `TauCeti.Manifold.leviCivitaConnection_unitTimelikeDir`,
  `TauCeti.Manifold.leviCivitaConnection_unitTimelikeDir_self`,
  `TauCeti.Manifold.timelikeSpeed_sq_mul_pseudoSectionalCurvature`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold Module Set
  TopologicalSpace VectorField
open scoped Bundle ContDiff Manifold Topology

namespace TauCeti.Manifold

/-! ### 1. Concircular Vector Fields and Automatic Smoothness of the Concircular Factor -/

section ConcircularBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A vector field `v` on `(M, g)` is **concircular** with factor `μ : M → ℝ` if `v` is `C^∞` and
satisfies $\nabla_u v = \mu(x)\,u$ for every `x : M` and `u : TangentSpace I x`. -/
def IsConcircularVectorField
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : Π x : M, TangentSpace I x) (μ : M → ℝ) : Prop :=
  ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) ∧
    ∀ (x : M) (u : TangentSpace I x), g.leviCivitaConnection v x u = μ x • u

/-- Propositional unfolding of `IsConcircularVectorField`. -/
lemma IsConcircularVectorField_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : Π x : M, TangentSpace I x) (μ : M → ℝ) :
    IsConcircularVectorField g v μ =
      (ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) ∧
        ∀ (x : M) (u : TangentSpace I x), g.leviCivitaConnection v x u = μ x • u) := by rfl

/-- Characterization of `IsConcircularVectorField`. -/
@[simp, grind =]
lemma isConcircularVectorField_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : Π x : M, TangentSpace I x) (μ : M → ℝ) :
    IsConcircularVectorField g v μ ↔
      ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) ∧
        ∀ (x : M) (u : TangentSpace I x), g.leviCivitaConnection v x u = μ x • u := by rfl

/-- `v` is a **timelike concircular vector field** with factor `μ` if it is both everywhere
timelike and concircular with factor `μ`. -/
def IsTimelikeConcircularVectorField
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : Π x : M, TangentSpace I x) (μ : M → ℝ) : Prop :=
  IsTimelikeVectorField g v ∧ IsConcircularVectorField g v μ

/-- Propositional unfolding of `IsTimelikeConcircularVectorField`. -/
lemma IsTimelikeConcircularVectorField_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : Π x : M, TangentSpace I x) (μ : M → ℝ) :
    IsTimelikeConcircularVectorField g v μ =
      (IsTimelikeVectorField g v ∧ IsConcircularVectorField g v μ) := by rfl

/-- Characterization of `IsTimelikeConcircularVectorField`. -/
@[simp, grind =]
lemma isTimelikeConcircularVectorField_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : Π x : M, TangentSpace I x) (μ : M → ℝ) :
    IsTimelikeConcircularVectorField g v μ ↔
      IsTimelikeVectorField g v ∧ IsConcircularVectorField g v μ := by rfl

/-- `(M, g)` **admits a timelike concircular vector field** if there exist `v` and `μ` satisfying
`IsTimelikeConcircularVectorField g v μ`. -/
def AdmitsTimelikeConcircularVectorField
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∃ (v : Π x : M, TangentSpace I x) (μ : M → ℝ), IsTimelikeConcircularVectorField g v μ

/-- Propositional unfolding of `AdmitsTimelikeConcircularVectorField`. -/
lemma AdmitsTimelikeConcircularVectorField_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    AdmitsTimelikeConcircularVectorField g =
      (∃ (v : Π x : M, TangentSpace I x) (μ : M → ℝ),
        IsTimelikeConcircularVectorField g v μ) := by rfl

/-- Characterization of `AdmitsTimelikeConcircularVectorField`. -/
@[simp, grind =]
lemma admitsTimelikeConcircularVectorField_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    AdmitsTimelikeConcircularVectorField g ↔
      ∃ (v : Π x : M, TangentSpace I x) (μ : M → ℝ),
        IsTimelikeConcircularVectorField g v μ := by rfl

/-- Explicit quotient formula for the concircular factor `μ` wherever `g x (v x) (v x) ≠ 0`. -/
theorem concircularFactor_eq_div
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} {μ : M → ℝ}
    (hc : IsConcircularVectorField g v μ) {x : M} (hne : g x (v x) (v x) ≠ 0) :
    μ x = g x (g.leviCivitaConnection v x (v x)) (v x) / g x (v x) (v x) := by
  rw [hc.2 x (v x), map_smul, smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hne]

/-- Uniqueness of the concircular factor `μ` for a non-null concircular vector field. -/
theorem concircularFactor_unique
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} {μ₁ μ₂ : M → ℝ}
    (hc₁ : IsConcircularVectorField g v μ₁) (hc₂ : IsConcircularVectorField g v μ₂)
    (hne : ∀ x : M, g x (v x) (v x) ≠ 0) :
    μ₁ = μ₂ :=
  funext fun x ↦ (concircularFactor_eq_div hc₁ (hne x)).trans
    (concircularFactor_eq_div hc₂ (hne x)).symm

/-- **Automatic $C^\infty$ smoothness of the concircular factor**: whenever `v` is concircular and
`g x (v x) (v x) ≠ 0` everywhere (in particular whenever `v` is timelike), `μ` is `C^∞`. -/
theorem contMDiff_concircularFactor
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} {μ : M → ℝ}
    (hc : IsConcircularVectorField g v μ) (hne : ∀ x : M, g x (v x) (v x) ≠ 0) :
    ContMDiff I 𝓘(ℝ) ∞ μ := by
  have : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
    g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  have hnv : CMDiff ∞ (T% (fun x ↦ g.leviCivitaConnection v x (v x))) :=
    g.leviCivitaConnection.contMDiff_apply hc.1 hc.1
  have hnum := contMDiff_metric_apply g hnv hc.1
  have hden := contMDiff_metric_apply g hc.1 hc.1
  have heq : μ = fun x ↦ g x (g.leviCivitaConnection v x (v x)) (v x) / g x (v x) (v x) :=
    funext fun x ↦ concircularFactor_eq_div hc (hne x)
  rw [heq]
  exact hnum.div₀ hden hne

/-- Smoothness of `μ` for any timelike concircular vector field. -/
theorem IsTimelikeConcircularVectorField.contMDiff_factor
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} {μ : M → ℝ}
    (hv : IsTimelikeConcircularVectorField g v μ) :
    ContMDiff I 𝓘(ℝ) ∞ μ :=
  contMDiff_concircularFactor hv.2 fun x ↦ ((isTimelikeVectorField_iff g v).mp hv.1).2 x |>.ne

/-- Pulling back a concircular vector field along a local isometry yields a concircular vector
field with pulled-back factor `μ ∘ φ`. -/
theorem IsConcircularVectorField.mpullback_of_isLocalIsometry
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I') (M := M')}
    {φ : M → M'} (hφ : g.IsLocalIsometry g' φ)
    {v : Π y : M', TangentSpace I' y} {μ : M' → ℝ}
    (hv : IsConcircularVectorField g' v μ) :
    IsConcircularVectorField g (VectorField.mpullback I I' φ v) (μ ∘ φ) := by
  refine ⟨hv.1.mpullback_vectorField hφ.contMDiff hφ.isInvertible_mfderiv le_rfl, fun x u ↦ ?_⟩
  have hnat := hφ.mfderiv_apply_mpullback_of_isLeviCivitaConnection
    g.isLeviCivitaConnection_leviCivitaConnection
    g'.isLeviCivitaConnection_leviCivitaConnection
    ((hv.1 (φ x)).mdifferentiableAt (by simp)) u
  rw [hv.2 (φ x), ← map_smul] at hnat
  obtain ⟨e, he⟩ := hφ.isInvertible_mfderiv x
  apply e.injective
  have h1 := DFunLike.congr_fun he (g.leviCivitaConnection (VectorField.mpullback I I' φ v) x u)
  have h2 := DFunLike.congr_fun he ((μ ∘ φ) x • u)
  exact (h1.trans hnat).trans h2.symm

/-- Pulling back a timelike concircular vector field along a local isometry yields a timelike
concircular vector field. -/
theorem IsTimelikeConcircularVectorField.mpullback_of_isLocalIsometry
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I') (M := M')}
    {φ : M → M'} (hφ : g.IsLocalIsometry g' φ)
    {v : Π y : M', TangentSpace I' y} {μ : M' → ℝ}
    (hv : IsTimelikeConcircularVectorField g' v μ) :
    IsTimelikeConcircularVectorField g (VectorField.mpullback I I' φ v) (μ ∘ φ) :=
  ⟨hv.1.mpullback_of_isLocalIsometry hφ, hv.2.mpullback_of_isLocalIsometry hφ⟩

/-- `AdmitsTimelikeConcircularVectorField` pulls back along any local isometry. -/
theorem AdmitsTimelikeConcircularVectorField.of_isLocalIsometry
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I') (M := M')}
    {φ : M → M'} (hφ : g.IsLocalIsometry g' φ)
    (h : AdmitsTimelikeConcircularVectorField g') :
    AdmitsTimelikeConcircularVectorField g := by
  obtain ⟨v, μ, hv⟩ := h
  exact ⟨VectorField.mpullback I I' φ v, μ ∘ φ, hv.mpullback_of_isLocalIsometry hφ⟩

/-- Restricting a timelike concircular vector field to an open submanifold `U : Opens M` yields a
timelike concircular vector field on `(U, g|_U)`. -/
theorem IsTimelikeConcircularVectorField.restrictOpen
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} {μ : M → ℝ}
    (hv : IsTimelikeConcircularVectorField g v μ) (U : Opens M) :
    IsTimelikeConcircularVectorField (g.restrictOpenTangentSpace U)
      (VectorField.mpullback I I (Subtype.val : U → M) v) (μ ∘ Subtype.val) :=
  hv.mpullback_of_isLocalIsometry (g.isLocalIsometry_subtype_val U)

/-- On any GRW warped-product spacetime `U ×_f F`, `grwCanonicalField U F f` is a smooth timelike
concircular vector field with factor `fun p ↦ timeDeriv U f p.1`. -/
theorem isTimelikeConcircularVectorField_grwCanonicalField
    {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
    {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
    {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F]
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) :
    IsTimelikeConcircularVectorField (grwWarpedMetric U f hf hf_pos gF)
      (grwCanonicalField (JF := JF) U F f) (fun p ↦ timeDeriv U f p.1) :=
  ⟨isTimelikeVectorField_grwCanonicalField U f hf hf_pos gF,
   contMDiff_grwCanonicalField U hf,
   leviCivitaConnection_grwCanonicalField U f hf hf_pos gF⟩

end ConcircularBasic

/-! ### 2. Conformality (`L_v g = 2 μ g`) and Closedness of the Metric-Dual 1-Form -/

section ConformalityAndDualForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Lie derivative $(\mathcal{L}_v g)(X, Y)(x) = v(g(X, Y)) - g([v, X], Y) - g(X, [v, Y])$ of a
smooth nondegenerate metric `g` along `v`. -/
def mlieDerivMetric
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (v X Y : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ g y (X y) (Y y)) x (v x) -
    g x (mlieBracket I v X x) (Y x) -
    g x (X x) (mlieBracket I v Y x)

/-- Propositional unfolding of `mlieDerivMetric`. -/
lemma mlieDerivMetric_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (v X Y : Π x : M, TangentSpace I x) (x : M) :
    mlieDerivMetric g v X Y x =
      mvfderiv I (fun y ↦ g y (X y) (Y y)) x (v x) -
        g x (mlieBracket I v X x) (Y x) -
        g x (X x) (mlieBracket I v Y x) := by rfl

variable [FiniteDimensional ℝ E] in
/-- **Every concircular vector field is conformal**: if $\nabla_u v = \mu u$, then
$(\mathcal{L}_v g)(X, Y)(x) = 2\,\mu(x)\,g_x(X_x, Y_x)$ for all differentiable vector fields
`X, Y`. -/
theorem mlieDerivMetric_eq_two_mul_of_isConcircularVectorField
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} {μ : M → ℝ}
    (hv : IsConcircularVectorField g v μ) {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    mlieDerivMetric g v X Y x = 2 * μ x * g x (X x) (Y x) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hLC := g.isLeviCivitaConnection_leviCivitaConnection
  have hvx : MDiffAt (T% v) x := (hv.1 x).mdifferentiableAt (by simp)
  have hmc := (g.isMetricCompatible_def.mp hLC.isMetricCompatible) hX hY (v x)
  have htfX := (g.leviCivitaConnection.torsion_eq_zero_iff.mp hLC.torsion) hvx hX
  have htfY := (g.leviCivitaConnection.torsion_eq_zero_iff.mp hLC.torsion) hvx hY
  rw [hv.2 x (X x)] at htfX
  rw [hv.2 x (Y x)] at htfY
  rw [mlieDerivMetric_def, hmc, ← htfX, ← htfY]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
  ring

variable [FiniteDimensional ℝ E] in
/-- **Closedness of the metric-dual 1-form $\omega = g(v, \cdot)$**: for any concircular vector
field `v` and vector fields `X, Y` differentiable at `x`,
$X(g(v, Y)) - Y(g(v, X)) - g(v, [X, Y]) = 0$. -/
theorem exteriorDerivDualForm_eq_zero
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} {μ : M → ℝ}
    (hv : IsConcircularVectorField g v μ) {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    mvfderiv I (fun y ↦ g y (v y) (Y y)) x (X x) -
      mvfderiv I (fun y ↦ g y (v y) (X y)) x (Y x) -
      g x (v x) (mlieBracket I X Y x) = 0 := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hLC := g.isLeviCivitaConnection_leviCivitaConnection
  have hmc := g.isMetricCompatible_def.mp hLC.isMetricCompatible
  have hvx : MDiffAt (T% v) x := (hv.1 x).mdifferentiableAt (by simp)
  have h1 := hmc hvx hY (X x)
  have h2 := hmc hvx hX (Y x)
  have htf := (g.leviCivitaConnection.torsion_eq_zero_iff.mp hLC.torsion) hX hY
  rw [h1, h2, ← htf, hv.2 x (X x), hv.2 x (Y x)]
  simp only [map_sub, map_smul, smul_apply, smul_eq_mul]
  rw [g.apply_comm x (Y x) (X x)]
  ring

end ConformalityAndDualForm

/-! ### 3. Speed $\varphi$, Unit Timelike Field $e_1$, and Curvature / Covariant Identities -/

section StructuralEquations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The positive speed function $\varphi(x) = \sqrt{-g_x(v_x, v_x)}$ of a vector field `v`. -/
def timelikeSpeed
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  Real.sqrt (-g x (v x) (v x))

/-- Propositional unfolding of `timelikeSpeed`. -/
lemma timelikeSpeed_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : Π x : M, TangentSpace I x) (x : M) :
    timelikeSpeed g v x = Real.sqrt (-g x (v x) (v x)) := by rfl

/-- Strict positivity $\varphi(x) > 0$ for a timelike vector field `v`. -/
theorem timelikeSpeed_pos
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} (hv : IsTimelikeVectorField g v) (x : M) :
    0 < timelikeSpeed g v x :=
  Real.sqrt_pos.mpr (neg_pos.mpr (((isTimelikeVectorField_iff g v).mp hv).2 x))

/-- Squared speed identity $\varphi(x)^2 = -g_x(v_x, v_x)$ for a timelike vector field `v`. -/
@[grind =]
theorem timelikeSpeed_sq
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} (hv : IsTimelikeVectorField g v) (x : M) :
    timelikeSpeed g v x ^ 2 = -g x (v x) (v x) :=
  Real.sq_sqrt (neg_nonneg.mpr (((isTimelikeVectorField_iff g v).mp hv).2 x).le)

/-- Smoothness (`C^∞`) of `timelikeSpeed g v` for a smooth timelike vector field `v`. -/
theorem contMDiff_timelikeSpeed
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} (hv : IsTimelikeVectorField g v) :
    ContMDiff I 𝓘(ℝ) ∞ (timelikeSpeed g v) := fun x ↦ by
  obtain ⟨hvs, hvt⟩ := (isTimelikeVectorField_iff g v).mp hv
  have hneg : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ -g y (v y) (v y)) x :=
    (contMDiff_metric_apply g hvs hvs x).neg
  have hsqrt : ContDiffAt ℝ ∞ Real.sqrt (-g x (v x) (v x)) :=
    Real.contDiffAt_sqrt (neg_pos.mpr (hvt x)).ne'
  exact hsqrt.contMDiffAt.comp x hneg

/-- The normalized unit timelike vector field $e_1(x) = \varphi(x)^{-1} v(x)$ in the direction of
`v`. -/
def unitTimelikeDir
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  (timelikeSpeed g v x)⁻¹ • v x

/-- Propositional unfolding of `unitTimelikeDir`. -/
lemma unitTimelikeDir_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : Π x : M, TangentSpace I x) (x : M) :
    unitTimelikeDir g v x = (timelikeSpeed g v x)⁻¹ • v x := by rfl

/-- Decomposition $v(x) = \varphi(x)\,e_1(x)$. -/
theorem eq_timelikeSpeed_smul_unitTimelikeDir
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} (hv : IsTimelikeVectorField g v) (x : M) :
    v x = timelikeSpeed g v x • unitTimelikeDir g v x := by
  rw [unitTimelikeDir_def, smul_smul, mul_inv_cancel₀ (timelikeSpeed_pos hv x).ne', one_smul]

/-- Smoothness (`C^∞`) of `unitTimelikeDir g v` for a smooth timelike vector field `v`. -/
theorem contMDiff_unitTimelikeDir
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} (hv : IsTimelikeVectorField g v) :
    ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, unitTimelikeDir g v x⟩ : TangentBundle I M)) :=
  ((contMDiff_timelikeSpeed hv).inv₀ fun x ↦ (timelikeSpeed_pos hv x).ne').smul_section
    ((isTimelikeVectorField_iff g v).mp hv).1

/-- Unit timelike normalization $g_x(e_1(x), e_1(x)) = -1$. -/
@[grind =]
theorem apply_unitTimelikeDir_self
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} (hv : IsTimelikeVectorField g v) (x : M) :
    g x (unitTimelikeDir g v x) (unitTimelikeDir g v x) = -1 := by
  have hne : timelikeSpeed g v x ≠ 0 := (timelikeSpeed_pos hv x).ne'
  have hsq := timelikeSpeed_sq hv x
  rw [unitTimelikeDir_def, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
  have hg : g x (v x) (v x) = -(timelikeSpeed g v x ^ 2) := by linarith
  rw [hg]
  field_simp [hne]

/-- `unitTimelikeDir g v` is itself a smooth timelike vector field. -/
theorem isTimelikeVectorField_unitTimelikeDir
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} (hv : IsTimelikeVectorField g v) :
    IsTimelikeVectorField g (unitTimelikeDir g v) :=
  (isTimelikeVectorField_iff g _).mpr
    ⟨contMDiff_unitTimelikeDir hv, fun x ↦ by simp [apply_unitTimelikeDir_self hv x]⟩

variable [FiniteDimensional ℝ E]

/-- **Curvature action on a concircular vector field**: for vector fields `X, Y` differentiable at
`x` and a concircular vector field `v` with differentiable factor `μ`,
$$R(X, Y) v(x) = (X\mu)(x)\,Y(x) - (Y\mu)(x)\,X(x).$$ -/
theorem curvatureOperator_concircular
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} {μ : M → ℝ}
    (hv : IsConcircularVectorField g v μ) {X Y : Π x : M, TangentSpace I x} {x : M}
    (hμ : MDiffAt μ x) (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    g.leviCivitaConnection.curvatureOperator X Y v x =
      mvfderiv I μ x (X x) • Y x - mvfderiv I μ x (Y x) • X x := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hLC := g.isLeviCivitaConnection_leviCivitaConnection
  have htf := (g.leviCivitaConnection.torsion_eq_zero_iff.mp hLC.torsion) hX hY
  have hnY : (fun y ↦ g.leviCivitaConnection v y (Y y)) = μ • Y :=
    funext fun y ↦ hv.2 y (Y y)
  have hnX : (fun y ↦ g.leviCivitaConnection v y (X y)) = μ • X :=
    funext fun y ↦ hv.2 y (X y)
  rw [CovariantDerivative.curvatureOperator_apply, hnY, hnX, hv.2 x (mlieBracket I X Y x),
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hY hμ trivial,
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hX hμ trivial, ← htf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_sub]
  abel

/-- **Spatial constancy of the concircular factor $\mu$**: for any timelike concircular vector
field `v` (in every dimension `finrank ℝ E ≥ 1`) and any tangent vector `w` orthogonal to `v x`
(`g x w (v x) = 0`), the directional derivative `mvfderiv I μ x w` vanishes. -/
theorem mvfderiv_concircularFactor_eq_zero_of_ortho
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} {μ : M → ℝ}
    (hv : IsTimelikeConcircularVectorField g v μ)
    {x : M} {w : TangentSpace I x} (horth : g x w (v x) = 0) :
    mvfderiv I μ x w = 0 := by
  obtain ⟨u, hu_nhds, hs⟩ := exists_contMDiffOn_extend (k := ∞) I E w
  let U₀ : Opens M := ⟨interior u, isOpen_interior⟩
  let p₀ : U₀ := ⟨x, mem_interior_iff_mem_nhds.mpr hu_nhds⟩
  have hiso := g.isLocalIsometry_subtype_val U₀
  let g₀ := g.restrictOpenTangentSpace U₀
  let v₀ := VectorField.mpullback I I (Subtype.val : U₀ → M) v
  let W₀ := VectorField.mpullback I I (Subtype.val : U₀ → M) (extend E w)
  have hW₀_on : ContMDiffOn I I.tangent ∞ (T% W₀) ((Subtype.val : U₀ → M) ⁻¹' (U₀ : Set M)) :=
    (hs.mono interior_subset).mpullback_vectorField_preimage hiso.contMDiff
      (fun q _ ↦ hiso.isInvertible_mfderiv q) le_rfl
  have hpre : (Subtype.val : U₀ → M) ⁻¹' (U₀ : Set M) = univ := eq_univ_of_forall fun q ↦ q.property
  have hW₀_s : ContMDiff I I.tangent ∞ (T% W₀) := contMDiffOn_univ.mp (hpre ▸ hW₀_on)
  have hv₀ : IsTimelikeConcircularVectorField g₀ v₀ (μ ∘ Subtype.val) := hv.restrictOpen U₀
  have hvs₀ := hv₀.2.1
  have hvt₀ := ((isTimelikeVectorField_iff g₀ v₀).mp hv₀.1).2 p₀
  have hzero := apply_curvatureOperator_self_eq_zero g₀ hW₀_s hvs₀ hvs₀ p₀
  have hμ₀d : MDiffAt (μ ∘ (Subtype.val : U₀ → M)) p₀ :=
    (hv₀.contMDiff_factor p₀).mdifferentiableAt (by simp)
  have hcurv := curvatureOperator_concircular hv₀.2 hμ₀d
    ((hW₀_s p₀).mdifferentiableAt (by simp)) ((hvs₀ p₀).mdifferentiableAt (by simp))
  rw [hcurv] at hzero
  have horth₀ : g₀ p₀ (W₀ p₀) (v₀ p₀) = 0 := by
    rw [← hiso.apply_mfderiv p₀ (W₀ p₀) (v₀ p₀),
      hiso.mfderiv_apply_mpullback (extend E w) p₀, hiso.mfderiv_apply_mpullback v p₀,
      extend_apply_self E w]
    exact horth
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, horth₀, mul_zero, sub_zero]
    at hzero
  have hmv₀ : mvfderiv I (μ ∘ (Subtype.val : U₀ → M)) p₀ (W₀ p₀) = 0 :=
    (mul_eq_zero.mp hzero).resolve_right hvt₀.ne
  have hchain : mvfderiv I (μ ∘ (Subtype.val : U₀ → M)) p₀ (W₀ p₀) = mvfderiv I μ x w := by
    rw [mvfderiv_comp_apply p₀ ((hv.contMDiff_factor x).mdifferentiableAt (by simp))
        ((hiso.contMDiff p₀).mdifferentiableAt (by simp)),
      hiso.mfderiv_apply_mpullback (extend E w) p₀, extend_apply_self E w]
  exact hchain.symm.trans hmv₀

/-- **Gradient of $\mu$ is parallel to $v$**: the metric-sharp gradient of `μ` at `x` equals
$-(e_1(\mu))(x)\,e_1(x)$. -/
theorem sharp_mvfderiv_concircularFactor
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} {μ : M → ℝ}
    (hv : IsTimelikeConcircularVectorField g v μ) (x : M) :
    g.sharp x (mvfderiv I μ x).toLinearMap =
      -mvfderiv I μ x (unitTimelikeDir g v x) • unitTimelikeDir g v x := by
  symm
  rw [g.eq_sharp_iff]
  intro w
  let e₁ := unitTimelikeDir g v x
  let w' := w + g x w e₁ • e₁
  have hw'_ortho : g x w' (v x) = 0 := by
    rw [eq_timelikeSpeed_smul_unitTimelikeDir hv.1 x]
    simp only [w', e₁, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      apply_unitTimelikeDir_self hv.1 x]
    ring
  have h0 := mvfderiv_concircularFactor_eq_zero_of_ortho hv hw'_ortho
  simp only [w', map_add, map_smul, smul_eq_mul] at h0
  dsimp only [e₁] at h0
  simp only [map_smul, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_coe]
  rw [g.apply_comm x (unitTimelikeDir g v x) w]
  linarith

/-- **Master differential identity for the timelike speed $\varphi$**: for every `x : M` and every
tangent vector `u`, $d\varphi_x(u) = -\mu(x)\,g_x(u, e_1(x))$. -/
theorem mvfderiv_timelikeSpeed
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} {μ : M → ℝ}
    (hv : IsTimelikeConcircularVectorField g v μ) (x : M) (u : TangentSpace I x) :
    mvfderiv I (timelikeSpeed g v) x u = -μ x * g x u (unitTimelikeDir g v x) := by
  have hφd : MDiffAt (timelikeSpeed g v) x :=
    ((contMDiff_timelikeSpeed hv.1) x).mdifferentiableAt (by simp)
  have hvd : MDiffAt (T% v) x := (hv.2.1 x).mdifferentiableAt (by simp)
  have hsq_eq : (fun y ↦ timelikeSpeed g v y * timelikeSpeed g v y) =
      -(fun y ↦ g y (v y) (v y)) := by
    funext y; simp only [Pi.neg_apply, ← sq, timelikeSpeed_sq hv.1 y]
  have lhs := congr_arg (fun L ↦ L u) (mvfderiv_fun_mul hφd hφd)
  simp only [add_apply, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul] at lhs
  rw [hsq_eq, mvfderiv_neg, neg_apply,
    (g.isMetricCompatible_def.mp
      g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible) hvd hvd u,
    hv.2.2 x u, g.apply_comm x (v x) (μ x • u)] at lhs
  simp only [map_smul, smul_apply, smul_eq_mul] at lhs
  rw [eq_timelikeSpeed_smul_unitTimelikeDir hv.1 x, map_smul, smul_eq_mul] at lhs
  have hpos : timelikeSpeed g v x ≠ 0 := (timelikeSpeed_pos hv.1 x).ne'
  have hlin : 2 * timelikeSpeed g v x * mvfderiv I (timelikeSpeed g v) x u =
      2 * timelikeSpeed g v x * (-μ x * g x u (unitTimelikeDir g v x)) := by linarith
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hpos) hlin

/-- Directional derivative $e_1(\varphi) = \mu$. -/
theorem mvfderiv_timelikeSpeed_unitTimelikeDir
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} {μ : M → ℝ}
    (hv : IsTimelikeConcircularVectorField g v μ) (x : M) :
    mvfderiv I (timelikeSpeed g v) x (unitTimelikeDir g v x) = μ x := by
  rw [mvfderiv_timelikeSpeed hv x, apply_unitTimelikeDir_self hv.1 x]
  ring

/-- Spatial constancy of $\varphi$: $u(\varphi) = 0$ for every tangent vector $u$ orthogonal to
$e_1(x)$ (or equivalently to $v(x)$). -/
theorem mvfderiv_timelikeSpeed_eq_zero_of_ortho
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} {μ : M → ℝ}
    (hv : IsTimelikeConcircularVectorField g v μ) {x : M} {u : TangentSpace I x}
    (horth : g x u (unitTimelikeDir g v x) = 0) :
    mvfderiv I (timelikeSpeed g v) x u = 0 := by
  rw [mvfderiv_timelikeSpeed hv x u, horth, mul_zero]

/-- **Master covariant-derivative formula for $e_1$**: for every `x : M` and every tangent vector
`u`, $\varphi(x)\,\nabla_u e_1 = \mu(x)\,(u + g_x(u, e_1(x))\,e_1(x))$. -/
theorem timelikeSpeed_smul_leviCivitaConnection_unitTimelikeDir
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} {μ : M → ℝ}
    (hv : IsTimelikeConcircularVectorField g v μ) (x : M) (u : TangentSpace I x) :
    timelikeSpeed g v x • g.leviCivitaConnection (unitTimelikeDir g v) x u =
      μ x • (u + g x u (unitTimelikeDir g v x) • unitTimelikeDir g v x) := by
  have hv_decomp : v = timelikeSpeed g v • unitTimelikeDir g v :=
    funext fun y ↦ eq_timelikeSpeed_smul_unitTimelikeDir hv.1 y
  have he₁_d : MDiffAt (T% (unitTimelikeDir g v)) x :=
    ((contMDiff_unitTimelikeDir hv.1) x).mdifferentiableAt (by simp)
  have hφ_d : MDiffAt (timelikeSpeed g v) x :=
    ((contMDiff_timelikeSpeed hv.1) x).mdifferentiableAt (by simp)
  have hcon := hv.2.2 x u
  conv_lhs at hcon =>
    rw [hv_decomp,
      g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz he₁_d hφ_d trivial]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    mvfderiv_timelikeSpeed hv x u] at hcon
  calc
    timelikeSpeed g v x • g.leviCivitaConnection (unitTimelikeDir g v) x u
        = μ x • u - (-μ x * g x u (unitTimelikeDir g v x)) • unitTimelikeDir g v x :=
          eq_sub_of_add_eq hcon
    _ = μ x • (u + g x u (unitTimelikeDir g v x) • unitTimelikeDir g v x) := by
          module

/-- Explicit formula $\nabla_u e_1 = (\mu(x)/\varphi(x))\,(u + g_x(u, e_1(x))\,e_1(x))$. -/
theorem leviCivitaConnection_unitTimelikeDir
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} {μ : M → ℝ}
    (hv : IsTimelikeConcircularVectorField g v μ) (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection (unitTimelikeDir g v) x u =
      (μ x / timelikeSpeed g v x) •
        (u + g x u (unitTimelikeDir g v x) • unitTimelikeDir g v x) := by
  have hφ := (timelikeSpeed_pos hv.1 x).ne'
  calc
    g.leviCivitaConnection (unitTimelikeDir g v) x u
        = (timelikeSpeed g v x)⁻¹ •
            (timelikeSpeed g v x • g.leviCivitaConnection (unitTimelikeDir g v) x u) := by
          rw [inv_smul_smul₀ hφ]
    _ = (μ x / timelikeSpeed g v x) •
          (u + g x u (unitTimelikeDir g v x) • unitTimelikeDir g v x) := by
          rw [timelikeSpeed_smul_leviCivitaConnection_unitTimelikeDir hv x u, smul_smul,
            div_eq_inv_mul]

/-- **Geodesic equation for $e_1$**: $\nabla_{e_1} e_1 = 0$ everywhere on `M`. -/
theorem leviCivitaConnection_unitTimelikeDir_self
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} {μ : M → ℝ}
    (hv : IsTimelikeConcircularVectorField g v μ) (x : M) :
    g.leviCivitaConnection (unitTimelikeDir g v) x (unitTimelikeDir g v x) = 0 := by
  rw [leviCivitaConnection_unitTimelikeDir hv x, apply_unitTimelikeDir_self hv.1 x,
    neg_one_smul, add_neg_cancel, smul_zero]

/-- **Spatial Weingarten / umbilical equation for $e_1$**: for any tangent vector `u` orthogonal to
$e_1(x)$, $\varphi(x)\,\nabla_u e_1 = \mu(x)\,u$. -/
theorem timelikeSpeed_smul_leviCivitaConnection_unitTimelikeDir_of_ortho
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} {μ : M → ℝ}
    (hv : IsTimelikeConcircularVectorField g v μ) {x : M} {u : TangentSpace I x}
    (horth : g x u (unitTimelikeDir g v x) = 0) :
    timelikeSpeed g v x • g.leviCivitaConnection (unitTimelikeDir g v) x u = μ x • u := by
  rw [timelikeSpeed_smul_leviCivitaConnection_unitTimelikeDir hv x u, horth, zero_smul, add_zero]

/-- **Mixed sectional curvature identity $\varphi^2 K(e_1, X) = v(\mu)$**: for any smooth vector
field `X` everywhere orthogonal to `v` (`∀ y, g y (X y) (v y) = 0`) with `g x (X x) (X x) ≠ 0`,
$$(\varphi(x))^2\,K_g(e_1, X)(x) = (v\mu)(x).$$ -/
theorem timelikeSpeed_sq_mul_pseudoSectionalCurvature
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} {μ : M → ℝ}
    (hv : IsTimelikeConcircularVectorField g v μ)
    {X : Π y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (horth : ∀ y : M, g y (X y) (v y) = 0)
    {x : M} (hX_ne : g x (X x) (X x) ≠ 0) :
    timelikeSpeed g v x ^ 2 * pseudoSectionalCurvature g (unitTimelikeDir g v) X x =
      mvfderiv I μ x (v x) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  set e₁ := unitTimelikeDir g v
  set φ := timelikeSpeed g v
  have he₁_s := contMDiff_unitTimelikeDir hv.1
  have hφ_s := contMDiff_timelikeSpeed hv.1
  have hμ_s := hv.contMDiff_factor
  have horth_e₁ : ∀ y : M, g y (X y) (e₁ y) = 0 := fun y ↦ by
    simp only [e₁, unitTimelikeDir_def, map_smul, smul_eq_mul, horth y, mul_zero]
  let κ : M → ℝ := fun y ↦ μ y / φ y
  have hκ_s : ContMDiff I 𝓘(ℝ) ∞ κ := hμ_s.div₀ hφ_s fun y ↦ (timelikeSpeed_pos hv.1 y).ne'
  have hn_e₁X : (fun y ↦ g.leviCivitaConnection e₁ y (X y)) = κ • X := funext fun y ↦ by
    rw [leviCivitaConnection_unitTimelikeDir hv y (X y), horth_e₁ y, zero_smul, add_zero]
    rfl
  have hn_e₁e₁ : (fun y ↦ g.leviCivitaConnection e₁ y (e₁ y)) = 0 :=
    funext fun y ↦ leviCivitaConnection_unitTimelikeDir_self hv y
  have hskew := apply_curvatureOperator_self_swap g he₁_s hX x
  -- Compute `g x (R(X, e₁) e₁ x) (X x) = -(e₁(κ)(x) + κ(x)²) * g x (X x) (X x)`:
  have hpair : g x (g.leviCivitaConnection.curvatureOperator X e₁ e₁ x) (X x) =
      -(mvfderiv I κ x (e₁ x) + κ x ^ 2) * g x (X x) (X x) := by
    rw [CovariantDerivative.curvatureOperator_apply, hn_e₁e₁,
      g.leviCivitaConnection.isCovariantDerivativeOnUniv.zero, zero_apply, zero_sub,
      hn_e₁X, g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
        ((hX x).mdifferentiableAt (by simp)) ((hκ_s x).mdifferentiableAt (by simp)) trivial,
      leviCivitaConnection_unitTimelikeDir hv x (mlieBracket I X e₁ x)]
    have htf := (g.leviCivitaConnection.torsion_eq_zero_iff.mp
      g.isLeviCivitaConnection_leviCivitaConnection.torsion)
      ((hX x).mdifferentiableAt (by simp)) ((he₁_s x).mdifferentiableAt (by simp))
    have hsum_vec : g.leviCivitaConnection X x (e₁ x) + mlieBracket I X e₁ x = κ x • X x := by
      have h1 : g.leviCivitaConnection e₁ x (X x) = κ x • X x := congr_fun hn_e₁X x
      rw [← htf, h1]
      abel
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, map_sub, map_neg, map_add,
      map_smul, sub_apply, neg_apply, smul_apply, smul_eq_mul]
    have hg_sum : g x (g.leviCivitaConnection X x (e₁ x)) (X x) +
        g x (mlieBracket I X e₁ x) (X x) = κ x * g x (X x) (X x) := by
      calc
        g x (g.leviCivitaConnection X x (e₁ x)) (X x) + g x (mlieBracket I X e₁ x) (X x)
            = g x (g.leviCivitaConnection X x (e₁ x) + mlieBracket I X e₁ x) (X x) := by
              rw [map_add, add_apply]
        _ = κ x * g x (X x) (X x) := by rw [hsum_vec, map_smul, smul_apply, smul_eq_mul]
    have horth' : g x (e₁ x) (X x) = 0 := by rw [g.apply_comm]; exact horth_e₁ x
    rw [horth', mul_zero, add_zero]
    dsimp only [κ, φ, e₁] at hg_sum ⊢
    linear_combination -(μ x / timelikeSpeed g v x) * hg_sum
  -- Relate `φ(x)² * (e₁(κ)(x) + κ(x)²) = v(μ)(x)`:
  have hriccati : φ x ^ 2 * (mvfderiv I κ x (e₁ x) + κ x ^ 2) = mvfderiv I μ x (v x) := by
    have hmul_eq : μ = fun y ↦ κ y * φ y :=
      funext fun y ↦ (div_mul_cancel₀ _ (timelikeSpeed_pos hv.1 y).ne').symm
    have hprod := congr_arg (fun L ↦ L (e₁ x))
      (mvfderiv_fun_mul ((hκ_s x).mdifferentiableAt (by simp))
        ((hφ_s x).mdifferentiableAt (by simp)))
    rw [← hmul_eq] at hprod
    simp only [add_apply, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul] at hprod
    have he₁_φ : mvfderiv I φ x (e₁ x) = μ x := mvfderiv_timelikeSpeed_unitTimelikeDir hv x
    have hv_mu : mvfderiv I μ x (v x) = φ x * mvfderiv I μ x (e₁ x) := by
      rw [eq_timelikeSpeed_smul_unitTimelikeDir hv.1 x, map_smul, smul_eq_mul]
    have hφ0 : φ x ≠ 0 := (timelikeSpeed_pos hv.1 x).ne'
    rw [hv_mu, hprod, he₁_φ]
    dsimp only [κ]
    field_simp [hφ0]
    ring
  rw [pseudoSectionalCurvature_def, hskew, apply_unitTimelikeDir_self hv.1 x,
    show g x (e₁ x) (X x) = 0 by rw [g.apply_comm]; exact horth_e₁ x]
  have hden : (-1 : ℝ) * g x (X x) (X x) - 0 ^ 2 = -g x (X x) (X x) := by ring
  rw [hden, hpair]
  calc
    φ x ^ 2 * (-(mvfderiv I κ x (e₁ x) + κ x ^ 2) * g x (X x) (X x) / -g x (X x) (X x))
        = φ x ^ 2 * (mvfderiv I κ x (e₁ x) + κ x ^ 2) := by
          congr 1
          field_simp [hX_ne]
    _ = mvfderiv I μ x (v x) := hriccati

end StructuralEquations

end TauCeti.Manifold
