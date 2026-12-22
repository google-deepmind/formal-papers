module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Conjugate Connections, Cubic Form, Alpha-Connections, and Dual Curvature Orthogonality

This module develops conjugate (dual) connections, the Amari--Chentsov cubic form, Codazzi and
statistical connection predicates, Amari's $\alpha$-connection family, biduality and the
Levi-Civita midpoint theorem, and dual curvature skew-pairing and dually flat equivalence on smooth
manifolds equipped with a smooth symmetric nondegenerate metric.

## Main declarations

- `CovariantDerivative.IsTorsionFree.affineCombination`: point-dependent affine combinations
  preserve torsion-freeness of connections on the tangent bundle.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.AreConjugateConnections`: conjugacy of two
  connections on $TM$ with respect to a smooth symmetric nondegenerate metric $g$.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.conjugateDiffOneForm`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.conjugateConnection`: the conjugate difference
  $1$-form $A^{g,\nabla}$ and canonical conjugate connection $\nabla^{*,g}$.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.derivBilinearTensor_affineCombination`:
  affineness of the covariant derivative of a nondegenerate metric in the connection.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.cubicForm`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsCodazziPair`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsStatisticalConnection`: the continuous trilinear
  cubic form $C^{g,\nabla}_x(u, v, w) = (\nabla_u g)_x(v, w)$, Codazzi pairs, and statistical
  connections.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.alphaConnection`: Amari's $\alpha$-connection
  $\nabla^{(\alpha)} = \frac{1 + \alpha}{2}\,\nabla + \frac{1 - \alpha}{2}\,\nabla^{*,g}$.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.AreConjugateConnections` curvature lemmas:
  `apply_curvatureOperator_add_eq_zero`, `apply_curvatureTensor_add_eq_zero`,
  `forall_curvatureOperator_eq_zero_iff`, and `forall_curvatureTensor_eq_zero_iff`.

## References

* Taiji Marugame, *The Bonnet theorem for statistical manifolds*, arXiv:2103.10102 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle FiberBundle Set VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace CovariantDerivative

section TorsionFree

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Every point-dependent affine combination of torsion-free covariant derivatives on the tangent
bundle is torsion-free. -/
theorem IsTorsionFree.affineCombination
    {cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (ht : cov.IsTorsionFree) (ht' : cov'.IsTorsionFree) (f : M → 𝕜) :
    (cov.affineCombination cov' f).IsTorsionFree := by
  rw [CovariantDerivative.isTorsionFree_iff]; intro X Y x hX hY
  have h1 := (CovariantDerivative.isTorsionFree_iff cov).mp ht hX hY
  have h2 := (CovariantDerivative.isTorsionFree_iff cov').mp ht' hX hY
  simp only [CovariantDerivative.affineCombination_toFun, Pi.add_apply, Pi.smul_apply',
    Pi.sub_apply, Pi.one_apply, add_apply, smul_apply]
  calc (f x • cov Y x (X x) + (1 - f x) • cov' Y x (X x)) -
        (f x • cov X x (Y x) + (1 - f x) • cov' X x (Y x))
    _ = f x • (cov Y x (X x) - cov X x (Y x)) +
          (1 - f x) • (cov' Y x (X x) - cov' X x (Y x)) := by module
    _ = f x • mlieBracket I X Y x + (1 - f x) • mlieBracket I X Y x := by rw [h1, h2]
    _ = mlieBracket I X Y x := by module

end TorsionFree

end CovariantDerivative

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Additive group structure on cotangent fibers, scoped to prevent diamond timeouts. -/
scoped instance instAddCommGroupCotangentFiber (x : M) :
    AddCommGroup (TangentSpace I x →L[ℝ] ℝ) := inferInstance

/-- Additive group structure on tangent bilinear forms. -/
scoped instance instAddCommGroupBilinearFiber (x : M) :
    AddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := inferInstance

/-- Additive group structure on tangent trilinear forms. -/
scoped instance instAddCommGroupTrilinearFiber (x : M) :
    AddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  inferInstance

/-- Real module structure on tangent trilinear forms. -/
scoped instance instModuleTrilinearFiber (x : M) :
    Module ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  inferInstance

/-- Additive group structure on tangent endomorphisms. -/
scoped instance instAddCommGroupEndFiber (x : M) :
    AddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x) := inferInstance

/-- Additive group structure on endomorphism-valued `1`-forms on `TM`. -/
scoped instance instAddCommGroupOneFormFiber (x : M) :
    AddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) := inferInstance

/-- Real module structure on endomorphism-valued `1`-forms on `TM`. -/
scoped instance instModuleOneFormFiber (x : M) :
    Module ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) := inferInstance

/-- Two connections `cov` and `covDual` on `TM` are conjugate (or dual) with respect to `g` when
`v (g(Y, Z)) = g(∇_v Y, Z) + g(Y, ∇*_v Z)` for all `x : M`, `v : TangentSpace I x`, and vector
fields `Y, Z` differentiable at `x`. -/
def AreConjugateConnections (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov covDual : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : Prop :=
  ∀ ⦃x : M⦄ ⦃Y Z : Π x : M, TangentSpace I x⦄, MDiffAt (T% Y) x → MDiffAt (T% Z) x →
    ∀ v : TangentSpace I x,
      mvfderiv I (fun y ↦ g y (Y y) (Z y)) x v = g x (cov Y x v) (Z x) + g x (Y x) (covDual Z x v)

/-- Characterization of `AreConjugateConnections` via the Leibniz pairing rule along
differentiable vector fields. -/
@[simp, grind =]
theorem areConjugateConnections_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov covDual : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    g.AreConjugateConnections cov covDual ↔
      ∀ ⦃x : M⦄ ⦃Y Z : Π x : M, TangentSpace I x⦄, MDiffAt (T% Y) x → MDiffAt (T% Z) x →
        ∀ v : TangentSpace I x, mvfderiv I (fun y ↦ g y (Y y) (Z y)) x v =
          g x (cov Y x v) (Z x) + g x (Y x) (covDual Z x v) :=
  Iff.rfl

/-- Conjugacy with respect to `g` tested along differentiable vector fields `X`. -/
theorem areConjugateConnections_iff_vectorField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov covDual : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    g.AreConjugateConnections cov covDual ↔
      ∀ ⦃x : M⦄ ⦃X Y Z : Π x : M, TangentSpace I x⦄,
        MDiffAt (T% X) x → MDiffAt (T% Y) x → MDiffAt (T% Z) x →
        mvfderiv I (fun y ↦ g y (Y y) (Z y)) x (X x) =
          g x (cov Y x (X x)) (Z x) + g x (Y x) (covDual Z x (X x)) := by
  refine ⟨fun h _ X _ _ _ hY hZ ↦ h hY hZ (X _), fun h x Y Z hY hZ v ↦ ?_⟩
  simpa only [extend_apply_self] using h (mdifferentiableAt_extend I E v) hY hZ

/-- Conjugacy with respect to `g` is symmetric in the two connections. -/
theorem areConjugateConnections_comm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov covDual : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    g.AreConjugateConnections cov covDual ↔ g.AreConjugateConnections covDual cov := by
  suffices ∀ {c₁ c₂}, g.AreConjugateConnections c₁ c₂ → g.AreConjugateConnections c₂ c₁ from
    ⟨this, this⟩
  intro c₁ c₂ h x Y Z hY hZ v
  have hswap : (fun y ↦ g y (Y y) (Z y)) = fun y ↦ g y (Z y) (Y y) :=
    funext fun y ↦ g.apply_comm y (Y y) (Z y)
  rw [hswap, h hZ hY v, g.apply_comm x (c₁ Z x v) (Y x), g.apply_comm x (Z x) (c₂ Y x v), add_comm]

/-- A connection is conjugate to itself with respect to `g` iff it is compatible with `g`. -/
theorem areConjugateConnections_self_iff_isMetricCompatible
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    g.AreConjugateConnections cov cov ↔ g.IsMetricCompatible cov := by
  rw [areConjugateConnections_iff, g.isMetricCompatible_def]

/-- For any `g`-conjugate pair `(cov, covDual)`, their midpoint affine combination is compatible
with `g`. -/
theorem AreConjugateConnections.isMetricCompatible_midpoint
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covDual : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (h : g.AreConjugateConnections cov covDual) :
    g.IsMetricCompatible (cov.affineCombination covDual (fun _ ↦ 1 / 2)) := by
  have h' := (g.areConjugateConnections_comm cov covDual).mp h
  rw [g.isMetricCompatible_def]; intro x Y Z hY hZ v
  have h1 := h hY hZ v; have h2 := h' hY hZ v
  simp only [CovariantDerivative.affineCombination_toFun, Pi.add_apply, Pi.smul_apply',
    Pi.sub_apply, Pi.one_apply, add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
  linarith

end Basic

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def derivBilinearCovector (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (z v : TangentSpace I x) : TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ cov.derivBilinearTensor g x y z v
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }

/-- The conjugate difference `1`-form `A^{g,∇}_x : T_x M →L[ℝ] T_x M →L[ℝ] T_x M`, characterized by
`g_x(y, A^{g,∇}_x(z)(v)) = (∇_v g)_x(y, z)` for all `y, z, v ∈ T_x M`. -/
def conjugateDiffOneForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun z v ↦ (g x).inverse (g.derivBilinearCovector cov x z v))
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp [derivBilinearCovector])
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp [derivBilinearCovector])
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp [derivBilinearCovector])
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp [derivBilinearCovector])

/-- Metric pairing of `conjugateDiffOneForm` in the second argument recovers
`cov.derivBilinearTensor g`. -/
@[simp, grind =]
theorem apply_conjugateDiffOneForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (y z v : TangentSpace I x) :
    g x y (g.conjugateDiffOneForm cov x z v) = cov.derivBilinearTensor g x y z v := by
  simp only [conjugateDiffOneForm, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply,
    g.inverse_apply, g.apply_apply_sharp]; rfl

/-- Metric pairing of `conjugateDiffOneForm` in the first argument recovers
`cov.derivBilinearTensor g`. -/
@[simp, grind =]
theorem apply_conjugateDiffOneForm_left (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (z v y : TangentSpace I x) :
    g x (g.conjugateDiffOneForm cov x z v) y = cov.derivBilinearTensor g x y z v := by
  rw [g.apply_comm, g.apply_conjugateDiffOneForm]

/-- The conjugate (dual) connection `∇^{*,g} = ∇ + A^{g,∇}` of `cov` with respect to `g`. -/
def conjugateConnection (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  cov.addOneForm (g.conjugateDiffOneForm cov)

/-- Definitional equality for `conjugateConnection`. -/
theorem conjugateConnection_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    g.conjugateConnection cov = cov.addOneForm (g.conjugateDiffOneForm cov) := by
  rw [conjugateConnection]

/-- Pointwise evaluation of `g.conjugateConnection cov` on a vector field `Z` at `x` along `v`. -/
@[simp, grind =]
theorem conjugateConnection_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (Z : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    g.conjugateConnection cov Z x v = cov Z x v + g.conjugateDiffOneForm cov x (Z x) v := by
  rw [conjugateConnection, CovariantDerivative.addOneForm_apply, add_apply]

/-- The cubic form `C^{g,∇}_x(u, v, w) = (∇_u g)_x(v, w)` of `(g, cov)` at `x : M`. -/
def cubicForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun u v ↦ LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ cov.derivBilinearTensor g x v w u
        map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp })
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)

/-- Evaluation of `g.cubicForm cov x` on tangent vectors `(u, v, w)`. -/
@[simp, grind =]
theorem cubicForm_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (u v w : TangentSpace I x) :
    g.cubicForm cov x u v w = cov.derivBilinearTensor g x v w u := by
  simp only [cubicForm, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

/-- The cubic form is always symmetric in its second and third arguments. -/
theorem cubicForm_swap_second_third (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (u v w : TangentSpace I x) :
    g.cubicForm cov x u v w = g.cubicForm cov x u w v := by
  rw [cubicForm_apply, cubicForm_apply, cov.derivBilinearTensor_apply_comm g.apply_comm]

/-- `(g, cov)` is a Codazzi pair if `C^{g,∇}_x(u, v, w) = C^{g,∇}_x(v, u, w)` everywhere. -/
def IsCodazziPair (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x), g.cubicForm cov x u v w = g.cubicForm cov x v u w

/-- Definitional characterization of `IsCodazziPair` in terms of `cubicForm`. -/
theorem isCodazziPair_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    g.IsCodazziPair cov ↔
      ∀ (x : M) (u v w : TangentSpace I x), g.cubicForm cov x u v w = g.cubicForm cov x v u w :=
  Iff.rfl

/-- Characterization of `IsCodazziPair` in terms of `cov.derivBilinearTensor g`. -/
@[simp, grind =]
theorem isCodazziPair_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    g.IsCodazziPair cov ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        cov.derivBilinearTensor g x v w u = cov.derivBilinearTensor g x u w v := by
  simp only [IsCodazziPair, cubicForm_apply]

/-- For a Codazzi pair `(g, cov)`, the cubic form is symmetric in its first two arguments. -/
theorem IsCodazziPair.cubicForm_swap_first_second
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (h : g.IsCodazziPair cov) (x : M) (u v w : TangentSpace I x) :
    g.cubicForm cov x u v w = g.cubicForm cov x v u w :=
  h x u v w

/-- For a Codazzi pair `(g, cov)`, the cubic form is symmetric in its first and third arguments. -/
theorem IsCodazziPair.cubicForm_swap_first_third
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (h : g.IsCodazziPair cov) (x : M) (u v w : TangentSpace I x) :
    g.cubicForm cov x u v w = g.cubicForm cov x w v u := by
  rw [g.cubicForm_swap_second_third cov x u v w, h x u w v,
    g.cubicForm_swap_second_third cov x w u v]

/-- `cov` is a statistical connection for `g` when it is torsion-free and `(g, cov)` is Codazzi. -/
def IsStatisticalConnection (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : Prop :=
  cov.IsTorsionFree ∧ g.IsCodazziPair cov

/-- Characterization of `IsStatisticalConnection` as torsion-free plus Codazzi. -/
@[simp, grind =]
theorem isStatisticalConnection_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    g.IsStatisticalConnection cov ↔ cov.IsTorsionFree ∧ g.IsCodazziPair cov :=
  Iff.rfl

/-- The underlying torsion-freeness of a statistical connection. -/
theorem IsStatisticalConnection.isTorsionFree
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (h : g.IsStatisticalConnection cov) : cov.IsTorsionFree :=
  h.1

/-- The underlying Codazzi condition of a statistical connection. -/
theorem IsStatisticalConnection.isCodazziPair
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (h : g.IsStatisticalConnection cov) : g.IsCodazziPair cov :=
  h.2

/-- Amari's `α`-connection `∇^{(α)} = ((1 + α) / 2) ∇ + ((1 - α) / 2) ∇^{*,g}`. -/
def alphaConnection (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (α : ℝ) :
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  cov.affineCombination (g.conjugateConnection cov) (fun _ ↦ (1 + α) / 2)

/-- Definitional equality for `alphaConnection`. -/
theorem alphaConnection_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (α : ℝ) :
    g.alphaConnection cov α =
      cov.affineCombination (g.conjugateConnection cov) (fun _ ↦ (1 + α) / 2) := by
  rw [alphaConnection]

/-- Pointwise evaluation of `g.alphaConnection cov α` on a vector field `Z` at `x` along `v`. -/
@[simp, grind =]
theorem alphaConnection_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (α : ℝ)
    (Z : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    g.alphaConnection cov α Z x v =
      ((1 + α) / 2) • cov Z x v + ((1 - α) / 2) • g.conjugateConnection cov Z x v := by
  rw [alphaConnection]
  simp only [CovariantDerivative.affineCombination_toFun, Pi.add_apply, Pi.smul_apply',
    Pi.sub_apply, Pi.one_apply, add_apply, smul_apply]
  congr 2; ring

/-- Every connection `cov` on `TM` is conjugate to `g.conjugateConnection cov`. -/
theorem areConjugateConnections_conjugateConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    g.AreConjugateConnections cov (g.conjugateConnection cov) := by
  intro x Y Z hY hZ v
  rw [g.conjugateConnection_apply, map_add, g.apply_conjugateDiffOneForm,
    cov.derivBilinearTensor_apply (fun _ _ ↦ g.mdifferentiableAt_apply (by simp)) hY hZ]; ring

/-- **Uniqueness of the conjugate connection** on vector fields differentiable at `x`. -/
theorem AreConjugateConnections.apply_eq_conjugateConnection
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (h : g.AreConjugateConnections cov cov') {x : M} {Z : Π y : M, TangentSpace I y}
    (hZ : MDiffAt (T% Z) x) (v : TangentSpace I x) :
    cov' Z x v = g.conjugateConnection cov Z x v := by
  refine g.injective_apply_mdifferentiableAt_vectorField x ?_
  ext Y hY; dsimp only
  have h1 := h hY hZ v; have h2 := g.areConjugateConnections_conjugateConnection cov hY hZ v
  rw [g.apply_comm x (cov' Z x v) (Y x), g.apply_comm x (g.conjugateConnection cov Z x v) (Y x)]
  linarith

private theorem derivBilinearTensor_addOneForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (x : M) (y z v : TangentSpace I x) :
    (cov.addOneForm A).derivBilinearTensor g x y z v =
      cov.derivBilinearTensor g x y z v - g x (A x y v) z - g x y (A x z v) := by
  have hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun w ↦ g w (σ w) (τ w)) x := fun _ _ ↦ g.mdifferentiableAt_apply (by simp)
  rw [(cov.addOneForm A).derivBilinearTensor_apply_eq_extend hb,
    cov.derivBilinearTensor_apply_eq_extend hb]
  simp only [CovariantDerivative.addOneForm_apply, add_apply, extend_apply_self, map_add]; ring

/-- The covariant derivative of a smooth nondegenerate metric `g` is affine in the connection,
including for weights depending on the base point. -/
@[simp]
theorem derivBilinearTensor_affineCombination
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : M) (y z v : TangentSpace I x) :
    (cov.affineCombination cov' f).derivBilinearTensor g x y z v =
      f x * cov.derivBilinearTensor g x y z v +
        (1 - f x) * cov'.derivBilinearTensor g x y z v := by
  have hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun w ↦ g w (σ w) (τ w)) x := fun _ _ ↦ g.mdifferentiableAt_apply (by simp)
  rw [(cov.affineCombination cov' f).derivBilinearTensor_apply_eq_extend hb,
    cov.derivBilinearTensor_apply_eq_extend hb, cov'.derivBilinearTensor_apply_eq_extend hb]
  simp only [CovariantDerivative.affineCombination_toFun, Pi.add_apply, Pi.smul_apply',
    Pi.sub_apply, Pi.one_apply, add_apply, smul_apply, map_add, map_smul, smul_eq_mul]; ring

/-- The covariant derivative of `g` along `g.conjugateConnection cov` negates that along `cov`. -/
@[simp]
theorem derivBilinearTensor_conjugateConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    (g.conjugateConnection cov).derivBilinearTensor g x = -cov.derivBilinearTensor g x := by
  ext y z v; rw [conjugateConnection_def, g.derivBilinearTensor_addOneForm]
  simp only [g.apply_conjugateDiffOneForm_left, g.apply_conjugateDiffOneForm, neg_apply]
  linarith [congr($(cov.derivBilinearTensor_apply_comm g.apply_comm y z) v)]

/-- The cubic form of `g.conjugateConnection cov` negates that of `cov`. -/
@[simp]
theorem cubicForm_conjugateConnection (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    g.cubicForm (g.conjugateConnection cov) x = -g.cubicForm cov x := by
  ext u v w; simp only [cubicForm_apply, derivBilinearTensor_conjugateConnection, neg_apply]

/-- The conjugate difference `1`-form of `g.conjugateConnection cov` negates that of `cov`. -/
@[simp]
theorem conjugateDiffOneForm_conjugateConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    g.conjugateDiffOneForm (g.conjugateConnection cov) x = -g.conjugateDiffOneForm cov x := by
  ext z v; rw [← sub_eq_zero]; refine (g.nondegenerate x).2 _ fun y ↦ ?_
  change g x y (g.conjugateDiffOneForm (g.conjugateConnection cov) x z v -
    (-g.conjugateDiffOneForm cov x) z v) = 0
  simp only [map_sub, neg_apply, map_neg, g.apply_conjugateDiffOneForm,
    g.derivBilinearTensor_conjugateConnection]; ring

/-- **Exact biduality of the conjugate connection**: `(∇^{*,g})^{*,g} = ∇` identically. -/
@[simp]
theorem conjugateConnection_conjugateConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    g.conjugateConnection (g.conjugateConnection cov) = cov := by
  ext Z x v; simp

/-- The midpoint `α = 0` connection `g.alphaConnection cov 0` is compatible with `g`. -/
theorem isMetricCompatible_alphaConnection_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    g.IsMetricCompatible (g.alphaConnection cov 0) := by
  rw [alphaConnection_def]
  simpa using (g.areConjugateConnections_conjugateConnection cov).isMetricCompatible_midpoint

/-- If `cov` and `covDual` are `g`-conjugate and both torsion-free, then their midpoint affine
combination is a Levi-Civita connection of `g`. -/
theorem AreConjugateConnections.isLeviCivitaConnection_midpoint
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covDual : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (h : g.AreConjugateConnections cov covDual)
    (ht : cov.IsTorsionFree) (htDual : covDual.IsTorsionFree) :
    g.IsLeviCivitaConnection (cov.affineCombination covDual (fun _ ↦ 1 / 2)) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  exact ⟨h.isMetricCompatible_midpoint,
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mp
      (ht.affineCombination htDual _)⟩

private def conjugateCovectorField (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (X Z : Π x : M, TangentSpace I x) (y : M) : TangentSpace I y →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ g y w (cov Z y (X y)) + cov.derivBilinearTensor g y w (Z y) (X y)
      map_add' := fun _ _ ↦ by simp [add_add_add_comm], map_smul' := fun _ _ ↦ by simp [mul_add] }

/-- On a Hausdorff smooth manifold, the conjugate connection of a smooth connection with respect to
`g` is smooth. -/
instance instContMDiffCovariantDerivativeConjugateConnection [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] :
    (g.conjugateConnection cov).ContMDiffCovariantDerivative ∞ where
  contMDiff.contMDiff {Z} hZ := by
    let _ : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
    let _ : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
    let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
    let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
    rw [contMDiffOn_univ] at hZ ⊢
    have hZ' : CMDiff ∞ (T% Z) := by simpa using hZ
    have hiffE := TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E) (V := TangentSpace I)
      (G := E) (W := TangentSpace I) (fun y : M ↦ g.conjugateConnection cov Z y)
    refine hiffE.2 fun X hX ↦ ?_
    have hiffR := TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E) (V := TangentSpace I)
      (G := ℝ) (W := Bundle.Trivial M ℝ) (fun y : M ↦
        (g.conjugateCovectorField cov X Z y : TangentSpace I y →L[ℝ] Bundle.Trivial M ℝ y))
    have hΦ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (g.conjugateCovectorField cov X Z y)) := by
      refine hiffR.2 fun Y hY ↦ ?_
      have hYZ : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g y (Y y) (Z y)) := fun y ↦ by
        simpa using (contMDiffAt_totalSpace_iff.mp ((g.contMDiff y).clm_bundle_apply₂ (hY y)
          (hZ' y))).2
      have hderiv : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ mvfderiv I (fun z ↦ g z (Y z) (Z z)) y (X y)) :=
        contMDiffOn_univ.mp <|
          hYZ.contMDiffOn.contMDiffOn_mvfderiv_apply isOpen_univ hX.contMDiffOn (by simp)
      have hcovXY : CMDiff ∞ (T% (fun y ↦ cov Y y (X y))) :=
        cov.contMDiff_apply hX (by simpa using hY)
      have hpairCov : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g y (cov Y y (X y)) (Z y)) := fun y ↦ by
        simpa using (contMDiffAt_totalSpace_iff.mp
          ((g.contMDiff y).clm_bundle_apply₂ (hcovXY y) (hZ' y))).2
      intro y; rw [contMDiffAt_totalSpace_iff]
      refine ⟨contMDiffAt_id, ((hderiv.sub hpairCov) y).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ ?_)⟩
      simp only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.trivialization_apply]
      change g z (Y z) (cov Z z (X z)) + cov.derivBilinearTensor g z (Y z) (Z z) (X z) = _
      rw [cov.derivBilinearTensor_apply (fun _ _ ↦ g.mdifferentiableAt_apply (by simp))
        (hY.mdifferentiable (by simp) z) (hZ'.mdifferentiable (by simp) z)]; ring
    refine (g.contMDiff_sharp le_rfl hΦ).congr fun y ↦ congrArg (TotalSpace.mk' E y) ?_
    exact (g.eq_sharp_iff y (g.conjugateConnection cov Z y (X y))
      (g.conjugateCovectorField cov X Z y)).mpr fun w ↦ by
      rw [g.apply_comm y (g.conjugateConnection cov Z y (X y)) w,
        g.conjugateConnection_apply, map_add, g.apply_conjugateDiffOneForm]; rfl

/-- **Dual curvature skew-pairing**: for smooth `g`-conjugate connections `cov` and `covDual` and
smooth vector fields `X, Y, Z, W`, `g_x(R^∇(X, Y)Z(x), W(x)) + g_x(Z(x), R^{∇*}(X, Y)W(x)) = 0`. -/
theorem AreConjugateConnections.apply_curvatureOperator_add_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covDual : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative covDual ∞]
    (h : g.AreConjugateConnections cov covDual) {X Y Z W : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (hW : CMDiff ∞ (T% W))
    (x : M) :
    g x (cov.curvatureOperator X Y Z x) (W x) +
      g x (Z x) (covDual.curvatureOperator X Y W x) = 0 := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hf : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g y (Z y) (W y)) := fun y ↦ by
    simpa using (contMDiffAt_totalSpace_iff.mp ((g.contMDiff y).clm_bundle_apply₂ (hZ y) (hW y))).2
  have hZd := hZ.mdifferentiable (by simp); have hWd := hW.mdifferentiable (by simp)
  have h2 {U V : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) :
      mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ g z (Z z) (W z)) y (V y)) x (U x) =
        g x (cov (fun y ↦ cov Z y (V y)) x (U x)) (W x) +
          g x (cov Z x (V x)) (covDual W x (U x)) +
          (g x (cov Z x (U x)) (covDual W x (V x)) +
            g x (Z x) (covDual (fun y ↦ covDual W y (V y)) x (U x))) := by
    have hVZ := (cov.contMDiff_apply hV (by simpa using hZ)).mdifferentiable (by simp) x
    have hVW := (covDual.contMDiff_apply hV (by simpa using hW)).mdifferentiable (by simp) x
    have hVf : (fun y ↦ mvfderiv I (fun z ↦ g z (Z z) (W z)) y (V y)) =
        fun y ↦ g y (cov Z y (V y)) (W y) + g y (Z y) (covDual W y (V y)) :=
      funext fun y ↦ h (hZd y) (hWd y) (V y)
    rw [hVf, mvfderiv_fun_add (g.mdifferentiableAt_apply (by simp) hVZ (hWd x))
      (g.mdifferentiableAt_apply (by simp) (hZd x) hVW), add_apply,
      h hVZ (hWd x) (U x), h (hZd x) hVW (U x)]
  have hcomm := mvfderiv_mlieBracket hf.contMDiffAt (by simp)
    (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
  rw [h (hZd x) (hWd x) (mlieBracket I X Y x), h2 hX hY, h2 hY hX] at hcomm
  simp only [CovariantDerivative.curvatureOperator_apply, map_sub, sub_apply]; linarith

/-- Pointwise tensor form of dual curvature skew-pairing on a Hausdorff smooth manifold. -/
theorem AreConjugateConnections.apply_curvatureTensor_add_eq_zero [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covDual : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative covDual ∞]
    (h : g.AreConjugateConnections cov covDual) (x : M) (u v z w : TangentSpace I x) :
    g x (cov.curvatureTensor x u v z) w + g x z (covDual.curvatureTensor x u v w) = 0 := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  rw [cov.curvatureTensor_apply x hX hY hZ, covDual.curvatureTensor_apply x hX hY hW]
  exact h.apply_curvatureOperator_add_eq_zero hX hY hZ hW x

/-- **Dually flat equivalence**: on a Hausdorff smooth manifold, a smooth connection `cov` is flat
on smooth vector fields iff its `g`-conjugate smooth connection `covDual` is flat. -/
theorem AreConjugateConnections.forall_curvatureOperator_eq_zero_iff [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covDual : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative covDual ∞]
    (h : g.AreConjugateConnections cov covDual) :
    (∀ X Y Z : Π x : M, TangentSpace I x,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → cov.curvatureOperator X Y Z = 0) ↔
      (∀ X Y W : Π x : M, TangentSpace I x,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% W) →
        covDual.curvatureOperator X Y W = 0) := by
  suffices ∀ {c₁ c₂ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
      [CovariantDerivative.ContMDiffCovariantDerivative c₁ ∞]
      [CovariantDerivative.ContMDiffCovariantDerivative c₂ ∞],
      g.AreConjugateConnections c₁ c₂ →
      (∀ X Y Z : Π x : M, TangentSpace I x,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → c₁.curvatureOperator X Y Z = 0) →
      ∀ X Y W : Π x : M, TangentSpace I x,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% W) → c₂.curvatureOperator X Y W = 0 from
    ⟨this h, this ((g.areConjugateConnections_comm cov covDual).mp h)⟩
  intro c₁ c₂ _ _ hc hflat X Y W hX hY hW; funext x
  refine (g.nondegenerate x).2 _ fun z₀ ↦ ?_
  obtain ⟨Z, hZ, hZx⟩ := exists_contMDiff_section_eq I E ∞ z₀
  have horth := hc.apply_curvatureOperator_add_eq_zero hX hY hZ hW x
  rw [hflat X Y Z hX hY hZ, hZx] at horth
  change g x z₀ (c₂.curvatureOperator X Y W x) = 0; simpa using horth

/-- Pointwise curvature tensor form of the dually flat equivalence on a Hausdorff manifold. -/
theorem AreConjugateConnections.forall_curvatureTensor_eq_zero_iff [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covDual : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative covDual ∞]
    (h : g.AreConjugateConnections cov covDual) :
    (∀ x : M, cov.curvatureTensor x = 0) ↔ ∀ x : M, covDual.curvatureTensor x = 0 := by
  suffices ∀ {c₁ c₂ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
      [CovariantDerivative.ContMDiffCovariantDerivative c₁ ∞]
      [CovariantDerivative.ContMDiffCovariantDerivative c₂ ∞],
      g.AreConjugateConnections c₁ c₂ →
      (∀ x : M, c₁.curvatureTensor x = 0) → ∀ x : M, c₂.curvatureTensor x = 0 from
    ⟨this h, this ((g.areConjugateConnections_comm cov covDual).mp h)⟩
  intro c₁ c₂ _ _ hc hflat x; ext u v w
  refine (g.nondegenerate x).2 _ fun z ↦ ?_
  have horth := hc.apply_curvatureTensor_add_eq_zero x u v z w
  simp only [hflat x, LinearMap.zero_apply, map_zero, zero_apply] at horth
  change g x z (c₂.curvatureTensor x u v w) = 0; linarith

end FiniteDimensional

end TauCeti.Manifold.ContMDiffNondegenerateMetric
