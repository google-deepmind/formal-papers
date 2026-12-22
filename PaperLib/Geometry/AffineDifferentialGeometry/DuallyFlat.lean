module

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Geometry.AffineDifferentialGeometry.StatisticalConnection
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Convex.Strong
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Difference Tensor, Dually Flat Hessian Domains, and Bregman Projections

This module develops the difference tensor $K = -\frac{1}{2} A^{g,\nabla}$ and its identities
for Amari's $\alpha$-connections, conjugate connections, and Levi-Civita connections on smooth
manifolds with a nondegenerate metric; autoparallel and doubly autoparallel subbundles; dually flat
Hessian potentials on open convex domains in real inner product spaces (dual coordinates, Legendre
dual potentials, Hessian metric and cubic forms, dually flat divergences, biorthogonality, the
generalized Pythagorean theorem, and primal/dual projection theorems onto open affine slices);
induced connections on immersed Hessian submanifolds; and explicit quadratic, separable exponential,
and disconnected-slice sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `TauCeti.Manifold.ContMDiffNondegenerateMetric.differenceTensor`,
  `two_smul_alphaConnection_zero_eq_add_conjugate`,
  `IsStatisticalConnection.two_smul_leviCivita_eq_add_conjugate`,
  `differenceTensor_eq_sub_alphaConnection_zero`,
  `IsStatisticalConnection.sub_leviCivita_eq_differenceTensor`,
  `two_smul_differenceTensor_eq_sub_conjugate`, `neg_two_mul_apply_differenceTensor`,
  `neg_two_mul_apply_differenceTensor_eq_cubicForm`,
  `alphaConnection_eq_alphaConnection_zero_add_smul_differenceTensor`,
  `IsStatisticalConnection.alphaConnection_eq_leviCivita_add_smul_differenceTensor`,
  `two_smul_alphaConnection_eq`: difference tensor and $\alpha$-connection identities.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsAutoparallelOn`, `IsDoublyAutoparallelOn`,
  `IsDoublyAutoparallelOn.alphaConnection`, `IsDoublyAutoparallelOn.leviCivita`,
  `apply_alphaConnection_eq_of_cubicForm_eq_zero`: autoparallelism and cubic-form vanishing.
- `TauCeti.Manifold.hessianMetricBilin`, `hessianMetricForm`, `hessianCubicForm`,
  `hessianDualCoord`, `hessianDualPotential`, `duallyFlatDivergence`,
  `duallyFlatDivergence_eq_bregmanDivergence`, `duallyFlatDivergence_nonneg`,
  `duallyFlatDivergence_eq_zero_iff`, `duallyFlatDivergence_three_point`,
  `hessianMetricForm_apply_symm`, `duallyFlatDivergence_pythagorean`,
  `duallyFlatDivergence_pythagorean_of_hessianMetricForm`: Hessian potentials, biorthogonality,
  and generalized Pythagorean theorem.
- `TauCeti.Manifold.IsOpenAffineSlice`, `IsPrimalGeodesicallyClosed`, `IsDualGeodesicallyClosed`,
  `IsDualisticallyAutoparallelOn`, `duallyFlatDivergence_isMinOn_iff_orthogonal_primal`,
  `duallyFlatDivergence_primal_min_unique`, `duallyFlatDivergence_isMinOn_iff_orthogonal_dual`,
  `duallyFlatDivergence_dual_min_unique`: primal ($e$-) and dual ($m$-) projection theorems.
- `TauCeti.Manifold.inducedHessianMetric`, `inducedHessianMetric_deriv_sub_eq_cubicForm`,
  `inducedConnections_eq_of_hessianCubicForm_eq_zero`: induced Hessian submanifold connections.
- `TauCeti.Manifold.quadPotential`, `expSumPotential`,
  `isDualisticallyAutoparallelOn_quadPotential_axis`, `not_isOpenAffineSlice_parallelLines`,
  `parallelLines_projection_sharpness`: quadratic, exponential, and sharpness witnesses.

## References

* Noémie C. Combe, *Learning on hexagonal structures and Monge-Amp\`ere operators*,
  arXiv:2412.04407 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle FiberBundle InnerProductSpace Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section Autoparallel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A subset `S : Set M` with tangent subspaces `T x ≤ TangentSpace I x` is `cov`-autoparallel
when differentiating any differentiable vector field tangent to `T` on `S` along `v ∈ T x` stays
in `T x`. -/
def IsAutoparallelOn (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (S : Set M) (T : Π x : M, Submodule ℝ (TangentSpace I x)) : Prop :=
  ∀ ⦃Y : Π x : M, TangentSpace I x⦄ ⦃x : M⦄, x ∈ S → MDiffAt (T% Y) x →
    (∀ y ∈ S, Y y ∈ T y) → ∀ v ∈ T x, cov Y x v ∈ T x

@[simp, grind =]
theorem isAutoparallelOn_iff (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (S : Set M) (T : Π x : M, Submodule ℝ (TangentSpace I x)) :
    IsAutoparallelOn cov S T ↔
      ∀ ⦃Y : Π x : M, TangentSpace I x⦄ ⦃x : M⦄, x ∈ S → MDiffAt (T% Y) x →
        (∀ y ∈ S, Y y ∈ T y) → ∀ v ∈ T x, cov Y x v ∈ T x :=
  Iff.rfl

end Autoparallel

section DifferenceTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The difference tensor `K_x = -(1 / 2) • A^{g,∇}_x` of `cov` with respect to a smooth symmetric
nondegenerate metric `g`, measuring the deviation `∇ - ∇^{(0)}` from the midpoint connection. -/
def differenceTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  -(1 / 2 : ℝ) • g.conjugateDiffOneForm cov x

/-- Definitional equality for `differenceTensor`. -/
theorem differenceTensor_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    g.differenceTensor cov x = -(1 / 2 : ℝ) • g.conjugateDiffOneForm cov x := by
  rw [differenceTensor]

@[simp, grind =]
theorem differenceTensor_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (y v : TangentSpace I x) :
    g.differenceTensor cov x y v = -(1 / 2 : ℝ) • g.conjugateDiffOneForm cov x y v := by
  rw [differenceTensor_def, smul_apply, smul_apply]

@[simp]
theorem differenceTensor_conjugateConnection (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    g.differenceTensor (g.conjugateConnection cov) x = -g.differenceTensor cov x := by
  ext y v; simp only [differenceTensor_apply, conjugateDiffOneForm_conjugateConnection,
    neg_apply, smul_neg]

@[simp]
theorem differenceTensor_alphaConnection (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (α : ℝ) (x : M) :
    g.differenceTensor (g.alphaConnection cov α) x = α • g.differenceTensor cov x := by
  ext y v
  simp only [differenceTensor_apply, conjugateDiffOneForm_alphaConnection, smul_apply]; module

/-- Twice the midpoint connection `g.alphaConnection cov 0` equals
`cov + g.conjugateConnection cov`. -/
theorem two_smul_alphaConnection_zero_eq_add_conjugate
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (Z : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    (2 : ℝ) • g.alphaConnection cov 0 Z x v = cov Z x v + g.conjugateConnection cov Z x v := by
  rw [g.alphaConnection_apply]; module

/-- For a statistical connection `cov` and a Levi-Civita connection `covLC` of `g`,
`2 • covLC = cov + cov*` on vector fields differentiable at `x`. -/
theorem IsStatisticalConnection.two_smul_leviCivita_eq_add_conjugate
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covLC : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hstat : g.IsStatisticalConnection cov) (hlc : g.IsLeviCivitaConnection covLC)
    {Z : Π x : M, TangentSpace I x} {x : M} (hZ : MDiffAt (T% Z) x) (v : TangentSpace I x) :
    (2 : ℝ) • covLC Z x v = cov Z x v + g.conjugateConnection cov Z x v := by
  rw [hlc.uniqueness hstat.isLeviCivitaConnection_alphaConnection_zero hZ v]
  exact g.two_smul_alphaConnection_zero_eq_add_conjugate cov Z x v

/-- The difference tensor equals the deviation `cov - g.alphaConnection cov 0`. -/
theorem differenceTensor_eq_sub_alphaConnection_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (Z : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    g.differenceTensor cov x (Z x) v = cov Z x v - g.alphaConnection cov 0 Z x v := by
  rw [g.differenceTensor_apply, g.alphaConnection_apply, g.conjugateConnection_apply]; module

/-- For a statistical connection `cov` and a Levi-Civita connection `covLC` of `g`,
`cov - covLC = differenceTensor` on vector fields differentiable at `x`. -/
theorem IsStatisticalConnection.sub_leviCivita_eq_differenceTensor
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covLC : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hstat : g.IsStatisticalConnection cov) (hlc : g.IsLeviCivitaConnection covLC)
    {Z : Π x : M, TangentSpace I x} {x : M} (hZ : MDiffAt (T% Z) x) (v : TangentSpace I x) :
    cov Z x v - covLC Z x v = g.differenceTensor cov x (Z x) v := by
  rw [hlc.uniqueness hstat.isLeviCivitaConnection_alphaConnection_zero hZ v]
  exact (g.differenceTensor_eq_sub_alphaConnection_zero cov Z x v).symm

/-- Twice the difference tensor equals `cov - g.conjugateConnection cov`. -/
theorem two_smul_differenceTensor_eq_sub_conjugate
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (Z : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    (2 : ℝ) • g.differenceTensor cov x (Z x) v = cov Z x v - g.conjugateConnection cov Z x v := by
  rw [g.differenceTensor_apply, g.conjugateConnection_apply]; module

/-- Metric pairing of `differenceTensor`: `-2 * g_x(K_x(y, u), z) = (∇_u g)_x(y, z)`. -/
theorem neg_two_mul_apply_differenceTensor
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (y u z : TangentSpace I x) :
    -2 * g x (g.differenceTensor cov x y u) z = cov.derivBilinearTensor g x y z u := by
  rw [g.differenceTensor_apply, map_smul, smul_apply, smul_eq_mul,
    g.apply_conjugateDiffOneForm_left, cov.derivBilinearTensor_apply_comm g.apply_comm z y]; ring

/-- Metric pairing of `differenceTensor` in terms of `cubicForm`:
`-2 * g_x(K_x(y, u), z) = C^{g,∇}_x(u, y, z)`. -/
theorem neg_two_mul_apply_differenceTensor_eq_cubicForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (y u z : TangentSpace I x) :
    -2 * g x (g.differenceTensor cov x y u) z = g.cubicForm cov x u y z := by
  rw [g.neg_two_mul_apply_differenceTensor, g.cubicForm_apply]

/-- For a Codazzi pair `(g, cov)`, the difference tensor is symmetric in its two arguments. -/
theorem IsCodazziPair.differenceTensor_swap
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcod : g.IsCodazziPair cov) (x : M) (y u : TangentSpace I x) :
    g.differenceTensor cov x y u = g.differenceTensor cov x u y := by
  rw [← sub_eq_zero]; refine (g.nondegenerate x).2 _ fun z ↦ ?_
  change g x z (g.differenceTensor cov x y u - g.differenceTensor cov x u y) = 0
  rw [map_sub, g.apply_comm x z, g.apply_comm x z]
  have h1 := g.neg_two_mul_apply_differenceTensor_eq_cubicForm cov x y u z
  have h2 := g.neg_two_mul_apply_differenceTensor_eq_cubicForm cov x u y z
  linarith [hcod.cubicForm_swap_first_second x u y z]

/-- Decomposition of Amari's `α`-connection: `∇^{(α)} = ∇^{(0)} + α • K`. -/
theorem alphaConnection_eq_alphaConnection_zero_add_smul_differenceTensor
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (α : ℝ)
    (Z : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    g.alphaConnection cov α Z x v =
      g.alphaConnection cov 0 Z x v + α • g.differenceTensor cov x (Z x) v := by
  rw [g.alphaConnection_apply, g.alphaConnection_apply, g.differenceTensor_apply,
    g.conjugateConnection_apply]; module

/-- For a statistical connection `cov` and a Levi-Civita connection `covLC` of `g`,
`∇^{(α)} = covLC + α • K` on vector fields differentiable at `x`. -/
theorem IsStatisticalConnection.alphaConnection_eq_leviCivita_add_smul_differenceTensor
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covLC : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hstat : g.IsStatisticalConnection cov) (hlc : g.IsLeviCivitaConnection covLC) (α : ℝ)
    {Z : Π x : M, TangentSpace I x} {x : M} (hZ : MDiffAt (T% Z) x) (v : TangentSpace I x) :
    g.alphaConnection cov α Z x v = covLC Z x v + α • g.differenceTensor cov x (Z x) v := by
  rw [hlc.uniqueness hstat.isLeviCivitaConnection_alphaConnection_zero hZ v]
  exact g.alphaConnection_eq_alphaConnection_zero_add_smul_differenceTensor cov α Z x v

/-- Cleared-denominator `α`-connection identity: `2 • ∇^{(α)} = (1 + α) • ∇ + (1 - α) • ∇*`. -/
theorem two_smul_alphaConnection_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (α : ℝ)
    (Z : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    (2 : ℝ) • g.alphaConnection cov α Z x v =
      (1 + α) • cov Z x v + (1 - α) • g.conjugateConnection cov Z x v := by
  rw [g.alphaConnection_apply]; module

/-- Pointwise vanishing of `differenceTensor` is equivalent to vanishing of `cubicForm`. -/
theorem differenceTensor_eq_zero_iff_cubicForm_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    g.differenceTensor cov x = 0 ↔ g.cubicForm cov x = 0 := by
  constructor
  · intro hK; ext u y z
    have h0 := g.neg_two_mul_apply_differenceTensor_eq_cubicForm cov x y u z
    rw [hK] at h0; simpa using h0.symm
  · intro hC; ext y u; refine (g.nondegenerate x).2 _ fun z ↦ ?_
    change g x z (g.differenceTensor cov x y u) = 0; rw [g.apply_comm]
    have h0 := g.neg_two_mul_apply_differenceTensor_eq_cubicForm cov x y u z
    rw [hC] at h0; simp only [zero_apply] at h0; linarith

/-- A subset `S : Set M` with tangent subspaces `T` is doubly autoparallel for `(g, cov)` when it is
autoparallel for both `cov` and `g.conjugateConnection cov`. -/
def IsDoublyAutoparallelOn (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (S : Set M) (T : Π x : M, Submodule ℝ (TangentSpace I x)) : Prop :=
  IsAutoparallelOn cov S T ∧ IsAutoparallelOn (g.conjugateConnection cov) S T

@[simp, grind =]
theorem isDoublyAutoparallelOn_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (S : Set M) (T : Π x : M, Submodule ℝ (TangentSpace I x)) :
    g.IsDoublyAutoparallelOn cov S T ↔
      IsAutoparallelOn cov S T ∧ IsAutoparallelOn (g.conjugateConnection cov) S T :=
  Iff.rfl

/-- Every doubly autoparallel subbundle is `∇^{(α)}`-autoparallel for every `α : ℝ`. -/
theorem IsDoublyAutoparallelOn.alphaConnection
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {S : Set M} {T : Π x : M, Submodule ℝ (TangentSpace I x)}
    (h : g.IsDoublyAutoparallelOn cov S T) (α : ℝ) :
    IsAutoparallelOn (g.alphaConnection cov α) S T := fun _ _ hx hY hYT v hv ↦ by
  rw [g.alphaConnection_apply]
  exact (T _).add_mem ((T _).smul_mem _ (h.1 hx hY hYT v hv))
    ((T _).smul_mem _ (h.2 hx hY hYT v hv))

/-- If `cov` is statistical for `g`, every doubly autoparallel subbundle is autoparallel for any
Levi-Civita connection of `g`. -/
theorem IsDoublyAutoparallelOn.leviCivita
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covLC : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {S : Set M} {T : Π x : M, Submodule ℝ (TangentSpace I x)}
    (h : g.IsDoublyAutoparallelOn cov S T) (hstat : g.IsStatisticalConnection cov)
    (hlc : g.IsLeviCivitaConnection covLC) :
    IsAutoparallelOn covLC S T := fun _ _ hx hY hYT v hv ↦ by
  rw [hlc.uniqueness hstat.isLeviCivitaConnection_alphaConnection_zero hY v]
  exact h.alphaConnection 0 hx hY hYT v hv

/-- When `g.cubicForm cov x` vanishes on all triples from `T ≤ T_x M`, the `g`-projections onto `T`
of every `α`-connection (primal, dual, and midpoint) coincide on vectors tangent to `T`. -/
theorem apply_alphaConnection_eq_of_cubicForm_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {x : M} {T : Submodule ℝ (TangentSpace I x)}
    (hC : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, g.cubicForm cov x u v w = 0)
    (α : ℝ) (Z : Π y : M, TangentSpace I y) (hZ : Z x ∈ T)
    {v w : TangentSpace I x} (hv : v ∈ T) (hw : w ∈ T) :
    g x (g.alphaConnection cov α Z x v) w = g x (cov Z x v) w := by
  rw [g.alphaConnection_apply, g.conjugateConnection_apply, map_add, map_smul, map_smul, map_add,
    add_apply, smul_apply, smul_apply, add_apply, smul_eq_mul, smul_eq_mul,
    g.apply_conjugateDiffOneForm_left, ← g.cubicForm_apply, hC v hv w hw (Z x) hZ]; ring

/-- Specialization of `apply_alphaConnection_eq_of_cubicForm_eq_zero` to `α = -1`: the
`g`-projections of `cov` and `g.conjugateConnection cov` onto `T` coincide. -/
theorem apply_conjugateConnection_eq_of_cubicForm_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {x : M} {T : Submodule ℝ (TangentSpace I x)}
    (hC : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, g.cubicForm cov x u v w = 0)
    (Z : Π y : M, TangentSpace I y) (hZ : Z x ∈ T)
    {v w : TangentSpace I x} (hv : v ∈ T) (hw : w ∈ T) :
    g x (g.conjugateConnection cov Z x v) w = g x (cov Z x v) w := by
  simpa only [g.alphaConnection_neg_one] using
    g.apply_alphaConnection_eq_of_cubicForm_eq_zero cov hC (-1) Z hZ hv hw

/-- If `g.cubicForm cov` vanishes everywhere, then `cov` equals its conjugate connection, equals
every `α`-connection, and is metric-compatible with `g`. -/
theorem conjugateConnection_eq_self_of_cubicForm_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hC : ∀ x : M, g.cubicForm cov x = 0) :
    g.conjugateConnection cov = cov ∧
      (∀ α : ℝ, g.alphaConnection cov α = cov) ∧ g.IsMetricCompatible cov := by
  have hdiff : ∀ x : M, g.conjugateDiffOneForm cov x = 0 := fun x ↦ by
    have hK := (g.differenceTensor_eq_zero_iff_cubicForm_eq_zero cov x).mpr (hC x)
    ext y v
    have h0 := congr($hK y v)
    simp only [g.differenceTensor_apply, zero_apply] at h0
    have h1 : (-2 : ℝ) • (-(1 / 2 : ℝ) • g.conjugateDiffOneForm cov x y v) = 0 := by
      rw [h0, smul_zero]
    rwa [smul_smul, show (-2 : ℝ) * -(1 / 2 : ℝ) = 1 by norm_num, one_smul] at h1
  have hconj : g.conjugateConnection cov = cov := by
    ext Z x v; simp [g.conjugateConnection_apply, hdiff x]
  refine ⟨hconj, fun α ↦ ?_, ?_⟩
  · ext Z x v; rw [g.alphaConnection_apply, hconj]; module
  · rw [← g.areConjugateConnections_self_iff_isMetricCompatible]
    simpa [hconj] using g.areConjugateConnections_conjugateConnection cov

end DifferenceTensor

end TauCeti.Manifold.ContMDiffNondegenerateMetric

namespace TauCeti.Manifold

section HessianForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Hessian bilinear form `g_ψ(x) = D(Dψ)(x) : E →L[ℝ] E →L[ℝ] ℝ` of a scalar potential `ψ`. -/
def hessianMetricBilin (ψ : E → ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ ψ) x

/-- Definitional equality for `hessianMetricBilin`. -/
theorem hessianMetricBilin_def (ψ : E → ℝ) (x : E) :
    hessianMetricBilin ψ x = fderiv ℝ (fderiv ℝ ψ) x := by
  rw [hessianMetricBilin]

/-- Evaluation of the Hessian bilinear form of `ψ` at `x` on directions `u, v : E`. -/
def hessianMetricForm (ψ : E → ℝ) (x u v : E) : ℝ :=
  fderiv ℝ (fderiv ℝ ψ) x u v

/-- Definitional equality for `hessianMetricForm`. -/
theorem hessianMetricForm_def (ψ : E → ℝ) (x u v : E) :
    hessianMetricForm ψ x u v = fderiv ℝ (fderiv ℝ ψ) x u v := by
  rw [hessianMetricForm]

@[simp, grind =]
theorem hessianMetricBilin_apply (ψ : E → ℝ) (x u v : E) :
    hessianMetricBilin ψ x u v = hessianMetricForm ψ x u v := by
  rw [hessianMetricBilin_def, hessianMetricForm_def]

/-- Symmetry of `hessianMetricForm` at points where `ψ` is `C^2` (Schwarz's theorem). -/
theorem hessianMetricForm_comm {ψ : E → ℝ} {x : E} (hψ : ContDiffAt ℝ 2 ψ x) (u v : E) :
    hessianMetricForm ψ x u v = hessianMetricForm ψ x v u := by
  rw [hessianMetricForm_def, hessianMetricForm_def]
  exact hψ.isSymmSndFDerivAt (by simp) u v

/-- The Hessian cubic form `C_ψ(x)(u, v, w) = D(D²ψ)(x)(u)(v)(w)` of a scalar potential `ψ`. -/
def hessianCubicForm (ψ : E → ℝ) (x u v w : E) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y) x u v w

/-- Definitional equality for `hessianCubicForm`. -/
theorem hessianCubicForm_def (ψ : E → ℝ) (x u v w : E) :
    hessianCubicForm ψ x u v w = fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y) x u v w := by
  rw [hessianCubicForm]

/-- A subset `S : Set E` is an open affine slice if it is contained in an affine subspace `P` and
open in the subspace topology of `P`. -/
def IsOpenAffineSlice (S : Set E) : Prop :=
  ∃ P : AffineSubspace ℝ E, S ⊆ (P : Set E) ∧ IsOpen (((↑) : P → E) ⁻¹' S)

@[simp, grind =]
theorem isOpenAffineSlice_iff (S : Set E) :
    IsOpenAffineSlice S ↔
      ∃ P : AffineSubspace ℝ E, S ⊆ (P : Set E) ∧ IsOpen (((↑) : P → E) ⁻¹' S) :=
  Iff.rfl

/-- A subset `S : Set E` is primally geodesically closed along tangent subspaces `T` if every
straight-line `θ`-geodesic `t ↦ y + t • v` (`y ∈ S`, `v ∈ T y`) stays in `S` near `t = 0`. -/
def IsPrimalGeodesicallyClosed (S : Set E) (T : E → Submodule ℝ E) : Prop :=
  ∀ y ∈ S, ∀ v ∈ T y, ∀ᶠ t in 𝓝 (0 : ℝ), y + t • v ∈ S

@[simp, grind =]
theorem isPrimalGeodesicallyClosed_iff (S : Set E) (T : E → Submodule ℝ E) :
    IsPrimalGeodesicallyClosed S T ↔
      ∀ y ∈ S, ∀ v ∈ T y, ∀ᶠ t in 𝓝 (0 : ℝ), y + t • v ∈ S :=
  Iff.rfl

/-- Every open slice of an affine subspace `P` is locally closed under straight-line geodesics in
`P.direction`. -/
theorem isPrimalGeodesicallyClosed_of_isOpen_preimage {P : AffineSubspace ℝ E} {S : Set E}
    (hSP : S ⊆ (P : Set E)) (hSopen : IsOpen (((↑) : P → E) ⁻¹' S)) :
    IsPrimalGeodesicallyClosed S (fun _ ↦ P.direction) := fun y hy v hv ↦ by
  have hmem : ∀ t : ℝ, y + t • v ∈ P := fun t ↦ by
    simpa [add_comm] using P.vadd_mem_of_mem_direction (P.direction.smul_mem t hv) (hSP hy)
  let γ : ℝ → P := fun t ↦ ⟨y + t • v, hmem t⟩
  have hγcont : Continuous γ :=
    Continuous.subtype_mk (continuous_const.add (continuous_id.smul continuous_const)) _
  have hγ0 : γ 0 ∈ ((↑) : P → E) ⁻¹' S := by change y + (0 : ℝ) • v ∈ S; simpa using hy
  exact hγcont.continuousAt.preimage_mem_nhds (hSopen.mem_nhds hγ0)

end HessianForms

section DuallyFlatPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The dual (expectation) coordinate `η(x) = ∇ψ(x)` associated with `ψ : E → ℝ`. -/
def hessianDualCoord (ψ : E → ℝ) (x : E) : E := gradient ψ x

/-- Definitional equality for `hessianDualCoord`. -/
theorem hessianDualCoord_def (ψ : E → ℝ) (x : E) :
    hessianDualCoord ψ x = gradient ψ x := by
  rw [hessianDualCoord]

/-- Pairing `hessianDualCoord ψ x` on the left recovers `fderiv ℝ ψ x`. -/
theorem inner_hessianDualCoord_left (ψ : E → ℝ) (x v : E) :
    ⟪hessianDualCoord ψ x, v⟫_ℝ = fderiv ℝ ψ x v := by
  rw [hessianDualCoord_def, inner_gradient_left]

/-- Pairing `hessianDualCoord ψ x` on the right recovers `fderiv ℝ ψ x`. -/
theorem inner_hessianDualCoord_right (ψ : E → ℝ) (x v : E) :
    ⟪v, hessianDualCoord ψ x⟫_ℝ = fderiv ℝ ψ x v := by
  rw [real_inner_comm, inner_hessianDualCoord_left]

/-- The Legendre dual potential `Φ(x) = ⟪x, ∇ψ(x)⟫ - ψ(x)` associated with `ψ : E → ℝ`. -/
def hessianDualPotential (ψ : E → ℝ) (x : E) : ℝ :=
  ⟪x, gradient ψ x⟫_ℝ - ψ x

/-- Definitional equality for `hessianDualPotential`. -/
theorem hessianDualPotential_def (ψ : E → ℝ) (x : E) :
    hessianDualPotential ψ x = ⟪x, gradient ψ x⟫_ℝ - ψ x := by
  rw [hessianDualPotential]

/-- The canonical dually flat divergence `ρ_ψ(x, y) = ψ(y) + Φ(x) - ⟪y, η(x)⟫` generated by `ψ`,
satisfying `duallyFlatDivergence ψ x y = bregmanDivergence ψ y x`. -/
def duallyFlatDivergence (ψ : E → ℝ) (x y : E) : ℝ :=
  ψ y + hessianDualPotential ψ x - ⟪y, hessianDualCoord ψ x⟫_ℝ

/-- Definitional equality for `duallyFlatDivergence`. -/
theorem duallyFlatDivergence_def (ψ : E → ℝ) (x y : E) :
    duallyFlatDivergence ψ x y =
      ψ y + hessianDualPotential ψ x - ⟪y, hessianDualCoord ψ x⟫_ℝ := by
  rw [duallyFlatDivergence]

/-- Identification of the canonical dually flat divergence with `bregmanDivergence`:
`duallyFlatDivergence ψ x y = bregmanDivergence ψ y x`. -/
theorem duallyFlatDivergence_eq_bregmanDivergence (ψ : E → ℝ) (x y : E) :
    duallyFlatDivergence ψ x y = bregmanDivergence ψ y x := by
  rw [duallyFlatDivergence_def, hessianDualPotential_def, ← hessianDualCoord_def,
    bregmanDivergence_def, ← inner_hessianDualCoord_right, inner_sub_left]; ring

@[simp, grind =]
theorem duallyFlatDivergence_self (ψ : E → ℝ) (x : E) :
    duallyFlatDivergence ψ x x = 0 := by
  rw [duallyFlatDivergence_eq_bregmanDivergence, bregmanDivergence_self]

/-- Nonnegativity of `duallyFlatDivergence` for a convex potential `ψ` differentiable at `x`. -/
theorem duallyFlatDivergence_nonneg {Θ : Set E} {ψ : E → ℝ} (hψ : ConvexOn ℝ Θ ψ)
    {x y : E} (hx : x ∈ Θ) (hy : y ∈ Θ) (hdiff : DifferentiableAt ℝ ψ x) :
    0 ≤ duallyFlatDivergence ψ x y := by
  rw [duallyFlatDivergence_eq_bregmanDivergence, bregmanDivergence_def]
  have hle := (strongConvexOn_zero.mpr hψ).add_add_le_of_hasFDerivWithinAt hx hy
    hdiff.hasFDerivAt.hasFDerivWithinAt
  simp only [zero_div, zero_mul, add_zero] at hle; linarith

/-- Strict off-diagonal positivity of `duallyFlatDivergence` for a strictly convex potential `ψ`
differentiable at `x`. -/
theorem duallyFlatDivergence_pos {Θ : Set E} {ψ : E → ℝ} (hψ : StrictConvexOn ℝ Θ ψ)
    {x y : E} (hx : x ∈ Θ) (hy : y ∈ Θ) (hxy : x ≠ y) (hdiff : DifferentiableAt ℝ ψ x) :
    0 < duallyFlatDivergence ψ x y := by
  set z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hz : z ∈ Θ := hψ.1 hx hy hhalf.le hhalf.le hsum
  have hstrict : ψ z < (1 / 2 : ℝ) * ψ x + (1 / 2 : ℝ) * ψ y := by
    simpa only [smul_eq_mul] using hψ.2 hx hy hxy hhalf hhalf hsum
  have hle := duallyFlatDivergence_nonneg hψ.convexOn hx hz hdiff
  rw [duallyFlatDivergence_eq_bregmanDivergence, bregmanDivergence_def] at hle ⊢
  have hzx : z - x = (1 / 2 : ℝ) • (y - x) := by simp only [z]; module
  rw [hzx, map_smul, smul_eq_mul] at hle; linarith

/-- Vanishing of `duallyFlatDivergence` characterizes equality on a strictly convex domain. -/
theorem duallyFlatDivergence_eq_zero_iff {Θ : Set E} {ψ : E → ℝ} (hψ : StrictConvexOn ℝ Θ ψ)
    {x y : E} (hx : x ∈ Θ) (hy : y ∈ Θ) (hdiff : DifferentiableAt ℝ ψ x) :
    duallyFlatDivergence ψ x y = 0 ↔ x = y :=
  ⟨fun h0 ↦ by_contra fun hxy ↦ (duallyFlatDivergence_pos hψ hx hy hxy hdiff).ne' h0,
    fun h ↦ h ▸ duallyFlatDivergence_self ψ x⟩

/-- **Three-point decomposition**:
`ρ_ψ(x, z) = ρ_ψ(x, y) + ρ_ψ(y, z) + ⟪z - y, η(y) - η(x)⟫`. -/
theorem duallyFlatDivergence_three_point (ψ : E → ℝ) (x y z : E) :
    duallyFlatDivergence ψ x z =
      duallyFlatDivergence ψ x y + duallyFlatDivergence ψ y z +
        ⟪z - y, hessianDualCoord ψ y - hessianDualCoord ψ x⟫_ℝ := by
  rw [duallyFlatDivergence_eq_bregmanDivergence, duallyFlatDivergence_eq_bregmanDivergence,
    duallyFlatDivergence_eq_bregmanDivergence, bregmanDivergence_three_point ψ z y x]
  simp only [sub_apply, inner_sub_right, inner_hessianDualCoord_right]; ring

/-- **Symmetrized divergence identity**: `ρ_ψ(x, y) + ρ_ψ(y, x) = ⟪y - x, η(y) - η(x)⟫`. -/
theorem duallyFlatDivergence_add_symm (ψ : E → ℝ) (x y : E) :
    duallyFlatDivergence ψ x y + duallyFlatDivergence ψ y x =
      ⟪y - x, hessianDualCoord ψ y - hessianDualCoord ψ x⟫_ℝ := by
  have h := duallyFlatDivergence_three_point ψ x y x
  rw [duallyFlatDivergence_self, ← neg_sub y x, inner_neg_left] at h; linarith

/-- Pairing formula relating `hessianMetricForm` to the derivative of `hessianDualCoord`:
if `HasFDerivAt (hessianDualCoord ψ) L y`, then `hessianMetricForm ψ y u v = ⟪L u, v⟫`. -/
theorem hessianMetricForm_eq_inner_of_hasFDerivAt {ψ : E → ℝ} {L : E →L[ℝ] E} {y : E}
    (hL : HasFDerivAt (hessianDualCoord ψ) L y) (u v : E) :
    hessianMetricForm ψ y u v = ⟪L u, v⟫_ℝ := by
  let Φ : E →L[ℝ] E →L[ℝ] ℝ := (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : fderiv ℝ ψ = Φ ∘ hessianDualCoord ψ := funext fun z ↦
    (toDual_gradient (f := ψ) (x := z)).symm
  have hd : HasFDerivAt (fderiv ℝ ψ) (Φ.comp L) y := by
    rw [hcomp]; exact Φ.hasFDerivAt.comp y hL
  rw [hessianMetricForm_def, hd.fderiv]; rfl

/-- **Biorthogonality of dual coordinates (`g(∂_θ, ∂_η) = ⟨·, ·⟩`)**: if `hessianDualCoord ψ` has
invertible derivative `L : E ≃L[ℝ] E` at `y` and `ψ` is `C^2` at `y`, then
`hessianMetricForm ψ y u (L.symm v) = ⟪u, v⟫`. -/
theorem hessianMetricForm_apply_symm {ψ : E → ℝ} {L : E ≃L[ℝ] E} {y : E}
    (hL : HasFDerivAt (hessianDualCoord ψ) (L : E →L[ℝ] E) y) (hψ : ContDiffAt ℝ 2 ψ y)
    (u v : E) :
    hessianMetricForm ψ y u (L.symm v) = ⟪u, v⟫_ℝ := by
  rw [hessianMetricForm_comm hψ, hessianMetricForm_eq_inner_of_hasFDerivAt hL]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    real_inner_comm]

/-- **Generalized Pythagorean theorem (Euclidean-pairing form)**: when
`⟪z - y, η(y) - η(x)⟫ = 0`, `ρ_ψ(x, z) = ρ_ψ(x, y) + ρ_ψ(y, z)`. -/
theorem duallyFlatDivergence_pythagorean {ψ : E → ℝ} {x y z : E}
    (horth : ⟪z - y, hessianDualCoord ψ y - hessianDualCoord ψ x⟫_ℝ = 0) :
    duallyFlatDivergence ψ x z = duallyFlatDivergence ψ x y + duallyFlatDivergence ψ y z := by
  rw [duallyFlatDivergence_three_point ψ x y z, horth, add_zero]

/-- **Generalized Pythagorean theorem (Hessian-metric orthogonality form)**: when `ψ` is `C^2` at
`y`, `hessianDualCoord ψ` has invertible derivative `L : E ≃L[ℝ] E` at `y`, and
`g_ψ(y)(z - y, L⁻¹(η(y) - η(x))) = 0`, `ρ_ψ(x, z) = ρ_ψ(x, y) + ρ_ψ(y, z)`. -/
theorem duallyFlatDivergence_pythagorean_of_hessianMetricForm {ψ : E → ℝ} {L : E ≃L[ℝ] E}
    {x y z : E} (hL : HasFDerivAt (hessianDualCoord ψ) (L : E →L[ℝ] E) y)
    (hψ : ContDiffAt ℝ 2 ψ y)
    (horth : hessianMetricForm ψ y (z - y)
      (L.symm (hessianDualCoord ψ y - hessianDualCoord ψ x)) = 0) :
    duallyFlatDivergence ψ x z = duallyFlatDivergence ψ x y + duallyFlatDivergence ψ y z := by
  rw [hessianMetricForm_apply_symm hL hψ] at horth
  exact duallyFlatDivergence_pythagorean horth

/-- A subset `S : Set E` is dually geodesically closed along `Tη` if every straight-line
`η`-geodesic `t ↦ η(y) + t • w` (`y ∈ S`, `w ∈ Tη y`) stays in `η '' S` near `t = 0`. -/
def IsDualGeodesicallyClosed (ψ : E → ℝ) (S : Set E) (Tη : E → Submodule ℝ E) : Prop :=
  ∀ y ∈ S, ∀ w ∈ Tη y, ∀ᶠ t in 𝓝 (0 : ℝ), hessianDualCoord ψ y + t • w ∈ hessianDualCoord ψ '' S

@[simp, grind =]
theorem isDualGeodesicallyClosed_iff (ψ : E → ℝ) (S : Set E) (Tη : E → Submodule ℝ E) :
    IsDualGeodesicallyClosed ψ S Tη ↔
      ∀ y ∈ S, ∀ w ∈ Tη y, ∀ᶠ t in 𝓝 (0 : ℝ),
        hessianDualCoord ψ y + t • w ∈ hessianDualCoord ψ '' S :=
  Iff.rfl

/-- A subset `S : Set E` is dualistically autoparallel for `ψ` when both `S` and
`hessianDualCoord ψ '' S` are open affine slices. -/
def IsDualisticallyAutoparallelOn (ψ : E → ℝ) (S : Set E) : Prop :=
  IsOpenAffineSlice S ∧ IsOpenAffineSlice (hessianDualCoord ψ '' S)

@[simp, grind =]
theorem isDualisticallyAutoparallelOn_iff (ψ : E → ℝ) (S : Set E) :
    IsDualisticallyAutoparallelOn ψ S ↔
      IsOpenAffineSlice S ∧ IsOpenAffineSlice (hessianDualCoord ψ '' S) :=
  Iff.rfl

/-- If `η '' S` is an open slice of an affine subspace `Q`, then `S` is locally closed under
`η`-geodesics in `Q.direction`. -/
theorem isDualGeodesicallyClosed_of_isOpen_preimage {ψ : E → ℝ} {Q : AffineSubspace ℝ E}
    {S : Set E} (hSQ : hessianDualCoord ψ '' S ⊆ (Q : Set E))
    (hQopen : IsOpen (((↑) : Q → E) ⁻¹' (hessianDualCoord ψ '' S))) :
    IsDualGeodesicallyClosed ψ S (fun _ ↦ Q.direction) := fun _ hy w hw ↦
  isPrimalGeodesicallyClosed_of_isOpen_preimage hSQ hQopen _ (mem_image_of_mem _ hy) w hw

/-- Pythagorean decomposition along a primal affine slice `S ⊆ P` when
`η(y) - η(x) ∈ P.directionᗮ`. -/
theorem duallyFlatDivergence_pythagorean_of_mem_orthogonal_primal {ψ : E → ℝ}
    {P : AffineSubspace ℝ E} {S : Set E} (hSP : S ⊆ (P : Set E)) {x y z : E}
    (hy : y ∈ S) (hz : z ∈ S)
    (horth : hessianDualCoord ψ y - hessianDualCoord ψ x ∈ P.directionᗮ) :
    duallyFlatDivergence ψ x z = duallyFlatDivergence ψ x y + duallyFlatDivergence ψ y z :=
  duallyFlatDivergence_pythagorean <| (Submodule.mem_orthogonal P.direction _).mp horth (z - y)
    (AffineSubspace.vsub_mem_direction (hSP hz) (hSP hy))

/-- **Primal ($e$-) projection theorem onto an open affine slice**: for a convex potential `ψ` on
`Θ` differentiable at `y ∈ S` where `S ⊆ Θ` is an open slice of `P`, `y` minimizes
`z ↦ duallyFlatDivergence ψ x z` over `S` iff `η(y) - η(x) ∈ P.directionᗮ`. -/
theorem duallyFlatDivergence_isMinOn_iff_orthogonal_primal {Θ : Set E} {ψ : E → ℝ}
    (hψ : ConvexOn ℝ Θ ψ) {P : AffineSubspace ℝ E} {S : Set E}
    (hSΘ : S ⊆ Θ) (hSP : S ⊆ (P : Set E)) (hSopen : IsOpen (((↑) : P → E) ⁻¹' S))
    {x y : E} (hy : y ∈ S) (hdiff : DifferentiableAt ℝ ψ y) :
    (∀ z ∈ S, duallyFlatDivergence ψ x y ≤ duallyFlatDivergence ψ x z) ↔
      hessianDualCoord ψ y - hessianDualCoord ψ x ∈ P.directionᗮ := by
  constructor
  · intro hmin; rw [Submodule.mem_orthogonal]; intro v hv
    have hloc : IsLocalMin (fun t : ℝ ↦ duallyFlatDivergence ψ x (y + t • v)) 0 := by
      filter_upwards [isPrimalGeodesicallyClosed_of_isOpen_preimage hSP hSopen y hy v hv] with t ht
      simpa using hmin (y + t • v) ht
    have hline : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have hψd : HasDerivAt (fun t : ℝ ↦ ψ (y + t • v)) (fderiv ℝ ψ y v) 0 :=
      (by simpa using hdiff.hasFDerivAt :
        HasFDerivAt ψ (fderiv ℝ ψ y) (y + (0 : ℝ) • v)).comp_hasDerivAt 0 hline
    have hlin : HasDerivAt (fun t : ℝ ↦ ⟪y + t • v, hessianDualCoord ψ x⟫_ℝ)
        ⟪v, hessianDualCoord ψ x⟫_ℝ 0 := by
      have hfun : (fun t : ℝ ↦ ⟪y + t • v, hessianDualCoord ψ x⟫_ℝ) =
          fun t : ℝ ↦ ⟪y, hessianDualCoord ψ x⟫_ℝ + t * ⟪v, hessianDualCoord ψ x⟫_ℝ :=
        funext fun t ↦ by rw [inner_add_left, real_inner_smul_left]
      rw [hfun]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪v, hessianDualCoord ψ x⟫_ℝ).const_add
        ⟪y, hessianDualCoord ψ x⟫_ℝ
    have hd : HasDerivAt (fun t : ℝ ↦ duallyFlatDivergence ψ x (y + t • v))
        (⟪v, hessianDualCoord ψ y - hessianDualCoord ψ x⟫_ℝ) 0 := by
      have hfun : (fun t : ℝ ↦ duallyFlatDivergence ψ x (y + t • v)) =
          fun t : ℝ ↦ ψ (y + t • v) + hessianDualPotential ψ x -
            ⟪y + t • v, hessianDualCoord ψ x⟫_ℝ :=
        funext fun t ↦ duallyFlatDivergence_def ψ x (y + t • v)
      rw [hfun, inner_sub_right, inner_hessianDualCoord_right]
      exact (hψd.add_const (hessianDualPotential ψ x)).sub hlin
    exact hloc.hasDerivAt_eq_zero hd
  · intro horth z hz
    rw [duallyFlatDivergence_pythagorean_of_mem_orthogonal_primal hSP hy hz horth]
    linarith [duallyFlatDivergence_nonneg hψ (hSΘ hy) (hSΘ hz) hdiff]

/-- **Uniqueness of the primal ($e$-) projection** on an open affine slice `S ⊆ Θ` for a strictly
convex potential `ψ`. -/
theorem duallyFlatDivergence_primal_min_unique {Θ : Set E} {ψ : E → ℝ}
    (hψ : StrictConvexOn ℝ Θ ψ) {P : AffineSubspace ℝ E} {S : Set E}
    (hSΘ : S ⊆ Θ) (hSP : S ⊆ (P : Set E)) (hSopen : IsOpen (((↑) : P → E) ⁻¹' S))
    {x y₁ y₂ : E} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) (hdiff₁ : DifferentiableAt ℝ ψ y₁)
    (hmin₁ : ∀ z ∈ S, duallyFlatDivergence ψ x y₁ ≤ duallyFlatDivergence ψ x z)
    (hmin₂ : ∀ z ∈ S, duallyFlatDivergence ψ x y₂ ≤ duallyFlatDivergence ψ x z) :
    y₁ = y₂ := by
  have horth := (duallyFlatDivergence_isMinOn_iff_orthogonal_primal hψ.convexOn hSΘ hSP hSopen
    hy₁ hdiff₁).mp hmin₁
  have hpyth := duallyFlatDivergence_pythagorean_of_mem_orthogonal_primal hSP hy₁ hy₂ horth
  have hle := hmin₂ y₁ hy₁
  have hnn := duallyFlatDivergence_nonneg hψ.convexOn (hSΘ hy₁) (hSΘ hy₂) hdiff₁
  exact (duallyFlatDivergence_eq_zero_iff hψ (hSΘ hy₁) (hSΘ hy₂) hdiff₁).mp (by linarith)

/-- Pythagorean decomposition along a dual affine slice `η '' S ⊆ Q` when `y - x ∈ Q.directionᗮ`.
-/
theorem duallyFlatDivergence_pythagorean_of_mem_orthogonal_dual {ψ : E → ℝ}
    {Q : AffineSubspace ℝ E} {S : Set E} (hSQ : hessianDualCoord ψ '' S ⊆ (Q : Set E))
    {x y z : E} (hy : y ∈ S) (hz : z ∈ S) (horth : y - x ∈ Q.directionᗮ) :
    duallyFlatDivergence ψ z x = duallyFlatDivergence ψ z y + duallyFlatDivergence ψ y x := by
  apply duallyFlatDivergence_pythagorean
  have hη : hessianDualCoord ψ y - hessianDualCoord ψ z ∈ Q.direction :=
    AffineSubspace.vsub_mem_direction (hSQ (mem_image_of_mem _ hy)) (hSQ (mem_image_of_mem _ hz))
  have h0 := (Submodule.mem_orthogonal Q.direction _).mp horth _ hη
  rw [real_inner_comm, ← neg_sub y x, inner_neg_right, neg_eq_zero]; exact h0

end DuallyFlatPotential

section DualProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise continuity of the inverse Legendre map at `y ∈ interior Θ` for a strictly convex
differentiable potential `ψ` on a finite-dimensional real inner product space `E`. -/
theorem exists_norm_sub_lt_of_hessianDualCoord_sub_lt {Θ : Set E} {ψ : E → ℝ}
    (hψ : StrictConvexOn ℝ Θ ψ) (hdiff : ∀ z ∈ Θ, DifferentiableAt ℝ ψ z)
    {y : E} (hy_int : y ∈ interior Θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ Θ, ‖hessianDualCoord ψ z - hessianDualCoord ψ y‖ < δ → ‖z - y‖ < ε := by
  by_cases hsub : Subsingleton E
  · exact ⟨1, zero_lt_one, fun z _ _ ↦ by rw [Subsingleton.elim z y, sub_self, norm_zero]; exact hε⟩
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨r₀, hr₀pos, hr₀sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
    set r := min (ε / 2) (r₀ / 2)
    have hrpos : 0 < r := lt_min (half_pos hε) (half_pos hr₀pos)
    have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hsp_sub : Metric.sphere y r ⊆ Θ := Metric.sphere_subset_closedBall.trans fun u hu ↦
      hr₀sub (lt_of_le_of_lt hu (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₀pos)))
    have hsp_ne : (Metric.sphere y r).Nonempty := by
      obtain ⟨v, hv⟩ := exists_ne (0 : E); have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      refine ⟨y + (r / ‖v‖) • v, ?_⟩
      simp only [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hrpos.le hvpos.le)]
      exact div_mul_cancel₀ r hvpos.ne'
    let f : E → ℝ := fun u ↦ duallyFlatDivergence ψ y u
    have hfcont : ContinuousOn f (Metric.sphere y r) := fun u hu ↦ by
      have hcf : ContinuousAt f u := by
        rw [show f = fun w ↦ ψ w + hessianDualPotential ψ y - ⟪w, hessianDualCoord ψ y⟫_ℝ from
          funext fun w ↦ duallyFlatDivergence_def ψ y w]
        exact ((hdiff u (hsp_sub hu)).continuousAt.add continuousAt_const).sub
          (continuousAt_id.inner continuousAt_const)
      exact hcf.continuousWithinAt
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere y r).exists_isMinOn hsp_ne hfcont
    have hyΘ : y ∈ Θ := interior_subset hy_int
    have hu₀ne : y ≠ u₀ := fun heq ↦ by
      rw [Metric.mem_sphere, ← heq, dist_self] at hu₀; linarith
    have hmpos : 0 < f u₀ := duallyFlatDivergence_pos hψ hyΘ (hsp_sub hu₀) hu₀ne (hdiff y hyΘ)
    refine ⟨f u₀ / r, div_pos hmpos hrpos, fun z hz hη ↦ ?_⟩
    by_contra hge; push Not at hge
    have hzr : r ≤ ‖z - y‖ := le_trans hrε.le hge
    have hzpos : 0 < ‖z - y‖ := lt_of_lt_of_le hrpos hzr
    set t := r / ‖z - y‖
    have htpos : 0 < t := div_pos hrpos hzpos
    have htle : t ≤ 1 := (div_le_one hzpos).mpr hzr
    set u := (1 - t) • y + t • z
    have huy : u - y = t • (z - y) := by simp only [u]; module
    have hu_sp : u ∈ Metric.sphere y r := by
      rw [Metric.mem_sphere, dist_eq_norm, huy, norm_smul, Real.norm_of_nonneg htpos.le]
      exact div_mul_cancel₀ r hzpos.ne'
    have hconv_u : ψ u ≤ (1 - t) * ψ y + t * ψ z := by
      simpa only [smul_eq_mul] using hψ.convexOn.2 hyΘ hz (sub_nonneg.mpr htle) htpos.le (by ring)
    have hfu_le : f u ≤ t * f z := by
      change duallyFlatDivergence ψ y u ≤ t * duallyFlatDivergence ψ y z
      rw [duallyFlatDivergence_eq_bregmanDivergence, duallyFlatDivergence_eq_bregmanDivergence,
        bregmanDivergence_def, bregmanDivergence_def, huy, map_smul, smul_eq_mul]; linarith
    have hfz_le : f z ≤ ‖z - y‖ * ‖hessianDualCoord ψ z - hessianDualCoord ψ y‖ := by
      have hsymm := duallyFlatDivergence_add_symm ψ y z
      have hnn := duallyFlatDivergence_nonneg hψ.convexOn hz hyΘ (hdiff z hz)
      have hcs := real_inner_le_norm (z - y) (hessianDualCoord ψ z - hessianDualCoord ψ y)
      change duallyFlatDivergence ψ y z ≤ _; linarith
    have h1 : f u₀ ≤ t * f z := le_trans (hmin hu_sp) hfu_le
    have h2 : t * f z ≤ t * (‖z - y‖ * ‖hessianDualCoord ψ z - hessianDualCoord ψ y‖) :=
      mul_le_mul_of_nonneg_left hfz_le htpos.le
    have h3 : t * (‖z - y‖ * ‖hessianDualCoord ψ z - hessianDualCoord ψ y‖) =
        r * ‖hessianDualCoord ψ z - hessianDualCoord ψ y‖ := by
      rw [← mul_assoc, div_mul_cancel₀ r hzpos.ne']
    have hcontra : f u₀ / r ≤ ‖hessianDualCoord ψ z - hessianDualCoord ψ y‖ :=
      (div_le_iff₀ hrpos).mpr (by linarith)
    linarith

/-- **Dual ($m$-) projection theorem onto an open dual affine slice**: on a finite-dimensional real
inner product space `E`, if `ψ` is strictly convex and differentiable on `Θ`, `y ∈ S ⊆ Θ` with
`y ∈ interior Θ`, and `hessianDualCoord ψ '' S` is an open slice of `Q`, then `y` minimizes
`z ↦ duallyFlatDivergence ψ z x` over `S` iff `y - x ∈ Q.directionᗮ`. -/
theorem duallyFlatDivergence_isMinOn_iff_orthogonal_dual {Θ : Set E} {ψ : E → ℝ}
    (hψ : StrictConvexOn ℝ Θ ψ) (hdiff : ∀ z ∈ Θ, DifferentiableAt ℝ ψ z)
    {Q : AffineSubspace ℝ E} {S : Set E} (hSΘ : S ⊆ Θ)
    (hSQ : hessianDualCoord ψ '' S ⊆ (Q : Set E))
    (hQopen : IsOpen (((↑) : Q → E) ⁻¹' (hessianDualCoord ψ '' S)))
    {x y : E} (hy : y ∈ S) (hy_int : y ∈ interior Θ) :
    (∀ z ∈ S, duallyFlatDivergence ψ y x ≤ duallyFlatDivergence ψ z x) ↔
      y - x ∈ Q.directionᗮ := by
  constructor
  · intro hmin
    have hnonneg : ∀ w ∈ Q.direction, 0 ≤ ⟪w, y - x⟫_ℝ := fun w hw ↦ by
      by_contra hlt; push Not at hlt
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hlt
      obtain ⟨τ, hτpos, hτ⟩ := Metric.eventually_nhds_iff.mp
        (isDualGeodesicallyClosed_of_isOpen_preimage hSQ hQopen y hy w hw)
      set ε := (-⟪w, y - x⟫_ℝ) / (2 * ‖w‖)
      have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
      obtain ⟨δ, hδpos, hδ⟩ :=
        exists_norm_sub_lt_of_hessianDualCoord_sub_lt hψ hdiff hy_int hεpos
      set t := min (τ / 2) (δ / (2 * ‖w‖))
      have htpos : 0 < t := lt_min (half_pos hτpos) (div_pos hδpos (by positivity))
      have htτ : dist t 0 < τ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos htpos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hτpos)
      obtain ⟨z, hzS, hzη⟩ := hτ htτ
      have hηsub : hessianDualCoord ψ z - hessianDualCoord ψ y = t • w := by
        rw [hzη, add_sub_cancel_left]
      have hηnorm : ‖hessianDualCoord ψ z - hessianDualCoord ψ y‖ < δ := by
        rw [hηsub, norm_smul, Real.norm_of_nonneg htpos.le]
        calc t * ‖w‖ ≤ (δ / (2 * ‖w‖)) * ‖w‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hwpos.le
          _ = δ / 2 := by field_simp [hwpos.ne']
          _ < δ := half_lt_self hδpos
      have hinner_lt : ⟪z - y, w⟫_ℝ < (-⟪w, y - x⟫_ℝ) / 2 := calc
        ⟪z - y, w⟫_ℝ ≤ ‖z - y‖ * ‖w‖ := real_inner_le_norm (z - y) w
        _ < ε * ‖w‖ := mul_lt_mul_of_pos_right (hδ z (hSΘ hzS) hηnorm) hwpos
        _ = (-⟪w, y - x⟫_ℝ) / 2 := by dsimp only [ε]; field_simp [hwpos.ne']
      have h3 := duallyFlatDivergence_three_point ψ z y x
      have hsymm := duallyFlatDivergence_add_symm ψ y z
      have hnn := duallyFlatDivergence_nonneg hψ.convexOn (hSΘ hy) (hSΘ hzS) (hdiff y (hSΘ hy))
      have hle := hmin z hzS
      have hcross : ⟪x - y, hessianDualCoord ψ y - hessianDualCoord ψ z⟫_ℝ = t * ⟪w, y - x⟫_ℝ := by
        rw [← neg_sub y x, ← neg_sub (hessianDualCoord ψ z) (hessianDualCoord ψ y), inner_neg_left,
          inner_neg_right, neg_neg, hηsub, real_inner_smul_right, real_inner_comm]
      have hsymm_eq : ⟪z - y, hessianDualCoord ψ z - hessianDualCoord ψ y⟫_ℝ =
          t * ⟪z - y, w⟫_ℝ := by rw [hηsub, real_inner_smul_right]
      have hsum := nonneg_of_mul_nonneg_right (show 0 ≤ t * (⟪z - y, w⟫_ℝ + ⟪w, y - x⟫_ℝ) by
        linarith) htpos
      linarith
    rw [Submodule.mem_orthogonal]; intro w hw
    have h1 := hnonneg w hw; have h2 := hnonneg (-w) (Q.direction.neg_mem hw)
    rw [inner_neg_left] at h2; linarith
  · intro horth z hz
    rw [duallyFlatDivergence_pythagorean_of_mem_orthogonal_dual hSQ hy hz horth]
    linarith [duallyFlatDivergence_nonneg hψ.convexOn (hSΘ hz) (hSΘ hy) (hdiff z (hSΘ hz))]

/-- **Uniqueness of the dual ($m$-) projection** onto an open dual affine slice `η '' S ⊆ Q`. -/
theorem duallyFlatDivergence_dual_min_unique {Θ : Set E} {ψ : E → ℝ}
    (hψ : StrictConvexOn ℝ Θ ψ) (hdiff : ∀ z ∈ Θ, DifferentiableAt ℝ ψ z)
    {Q : AffineSubspace ℝ E} {S : Set E} (hSΘ : S ⊆ Θ)
    (hSQ : hessianDualCoord ψ '' S ⊆ (Q : Set E))
    (hQopen : IsOpen (((↑) : Q → E) ⁻¹' (hessianDualCoord ψ '' S)))
    {x y₁ y₂ : E} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) (hy₁_int : y₁ ∈ interior Θ)
    (hmin₁ : ∀ z ∈ S, duallyFlatDivergence ψ y₁ x ≤ duallyFlatDivergence ψ z x)
    (hmin₂ : ∀ z ∈ S, duallyFlatDivergence ψ y₂ x ≤ duallyFlatDivergence ψ z x) :
    y₁ = y₂ := by
  have horth := (duallyFlatDivergence_isMinOn_iff_orthogonal_dual hψ hdiff hSΘ hSQ hQopen
    hy₁ hy₁_int).mp hmin₁
  have hpyth := duallyFlatDivergence_pythagorean_of_mem_orthogonal_dual hSQ hy₁ hy₂ horth
  have hle := hmin₂ y₁ hy₁
  have hnn := duallyFlatDivergence_nonneg hψ.convexOn (hSΘ hy₂) (hSΘ hy₁) (hdiff y₂ (hSΘ hy₂))
  exact ((duallyFlatDivergence_eq_zero_iff hψ (hSΘ hy₂) (hSΘ hy₁)
    (hdiff y₂ (hSΘ hy₂))).mp (by linarith)).symm

end DualProjection

section InducedHessianSubmanifold

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pullback (first fundamental form) `h_x(u, v) = g_ψ(ι x)(Dι(x) u, Dι(x) v)` of the Hessian
metric of `ψ : E → ℝ` along `ι : V → E`. -/
def inducedHessianMetric (ψ : E → ℝ) (ι : V → E) (x u v : V) : ℝ :=
  hessianMetricForm ψ (ι x) (fderiv ℝ ι x u) (fderiv ℝ ι x v)

/-- Definitional equality for `inducedHessianMetric`. -/
theorem inducedHessianMetric_def (ψ : E → ℝ) (ι : V → E) (x u v : V) :
    inducedHessianMetric ψ ι x u v =
      hessianMetricForm ψ (ι x) (fderiv ℝ ι x u) (fderiv ℝ ι x v) := by
  rw [inducedHessianMetric]

/-- **Induced metric derivative equals the pullback Hessian cubic form**: for `C^3` potential `ψ`,
`C^2` map `ι : V → E`, and primal Gauss projection `Γ`,
`D_u (h(v, w)) - h(Γ u v, w) - h(v, Γ u w) = C_ψ(ι x)(Dι u, Dι v, Dι w)`. -/
theorem inducedHessianMetric_deriv_sub_eq_cubicForm {ψ : E → ℝ} {ι : V → E} {x : V}
    (hψ : ContDiffAt ℝ 3 ψ (ι x)) (hι : ContDiffAt ℝ 2 ι x) {Γ : V → V → V}
    (hΓ : ∀ u v w : V,
      inducedHessianMetric ψ ι x (Γ u v) w =
        hessianMetricForm ψ (ι x) (fderiv ℝ (fderiv ℝ ι) x u v) (fderiv ℝ ι x w))
    (u v w : V) :
    fderiv ℝ (fun y ↦ inducedHessianMetric ψ ι y v w) x u -
        inducedHessianMetric ψ ι x (Γ u v) w - inducedHessianMetric ψ ι x v (Γ u w) =
      hessianCubicForm ψ (ι x) (fderiv ℝ ι x u) (fderiv ℝ ι x v) (fderiv ℝ ι x w) := by
  have hι1 : DifferentiableAt ℝ ι x := hι.differentiableAt (by norm_num)
  have hι2 : DifferentiableAt ℝ (fderiv ℝ ι) x :=
    (hι.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hψ2 : ContDiffAt ℝ 2 ψ (ι x) := hψ.of_le (by norm_num)
  have hψ3 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (fderiv ℝ ψ) z) (ι x) :=
    ((hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  let G : V → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦ fderiv ℝ (fderiv ℝ ψ) (ι y)
  let A : V → E := fun y ↦ fderiv ℝ ι y v
  let B : V → E := fun y ↦ fderiv ℝ ι y w
  have hGd := hψ3.hasFDerivAt.comp x hι1.hasFDerivAt
  have hAd := (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp x hι2.hasFDerivAt
  have hBd := (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp x hι2.hasFDerivAt
  have hGAB : HasFDerivAt (fun y ↦ G y (A y) (B y)) _ x := (hGd.clm_apply hAd).clm_apply hBd
  have hfun : (fun y ↦ inducedHessianMetric ψ ι y v w) = fun y ↦ G y (A y) (B y) :=
    funext fun y ↦ by rw [inducedHessianMetric_def, hessianMetricForm_def]
  rw [hfun, hGAB.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.apply_apply, Function.comp_apply, B]
  have hsym1 : fderiv ℝ (fderiv ℝ ψ) (ι x) (fderiv ℝ ι x v) (fderiv ℝ (fderiv ℝ ι) x u w) =
      inducedHessianMetric ψ ι x v (Γ u w) := by
    have hc1 := hessianMetricForm_comm hψ2 (fderiv ℝ ι x v) (fderiv ℝ (fderiv ℝ ι) x u w)
    have hc2 : inducedHessianMetric ψ ι x (Γ u w) v = inducedHessianMetric ψ ι x v (Γ u w) :=
      hessianMetricForm_comm hψ2 _ _
    rw [← hc2, hΓ u w v]; exact hc1
  have hsym2 : fderiv ℝ (fderiv ℝ ψ) (ι x) (fderiv ℝ (fderiv ℝ ι) x u v) (fderiv ℝ ι x w) =
      inducedHessianMetric ψ ι x (Γ u v) w := (hΓ u v w).symm
  rw [hsym1, hsym2, ← hessianCubicForm_def]; ring

/-- **Coincidence of induced primal, dual, and Levi-Civita connections**: if `hessianCubicForm ψ`
vanishes on all tangent triples of `ι` at `x` and `inducedHessianMetric ψ ι x` is nondegenerate,
then `∇ h = 0` and `Γ = ΓDual = ΓLC`. -/
theorem inducedConnections_eq_of_hessianCubicForm_eq_zero {ψ : E → ℝ} {ι : V → E} {x : V}
    (hψ : ContDiffAt ℝ 3 ψ (ι x)) (hι : ContDiffAt ℝ 2 ι x)
    (hnd : ∀ a : V, (∀ w : V, inducedHessianMetric ψ ι x a w = 0) → a = 0)
    (hC : ∀ u v w : V,
      hessianCubicForm ψ (ι x) (fderiv ℝ ι x u) (fderiv ℝ ι x v) (fderiv ℝ ι x w) = 0)
    {Γ ΓDual ΓLC : V → V → V}
    (hΓ : ∀ u v w : V,
      inducedHessianMetric ψ ι x (Γ u v) w =
        hessianMetricForm ψ (ι x) (fderiv ℝ (fderiv ℝ ι) x u v) (fderiv ℝ ι x w))
    (hΓDual : ∀ u v w : V,
      inducedHessianMetric ψ ι x (ΓDual u v) w =
        inducedHessianMetric ψ ι x (Γ u v) w +
          hessianCubicForm ψ (ι x) (fderiv ℝ ι x u) (fderiv ℝ ι x v) (fderiv ℝ ι x w))
    (hΓLC : ∀ u v w : V,
      2 * inducedHessianMetric ψ ι x (ΓLC u v) w =
        inducedHessianMetric ψ ι x (Γ u v) w + inducedHessianMetric ψ ι x (ΓDual u v) w) :
    (∀ u v w : V, fderiv ℝ (fun y ↦ inducedHessianMetric ψ ι y v w) x u -
        inducedHessianMetric ψ ι x (Γ u v) w - inducedHessianMetric ψ ι x v (Γ u w) = 0) ∧
      Γ = ΓDual ∧ Γ = ΓLC := by
  have hcomp : ∀ u v w : V, fderiv ℝ (fun y ↦ inducedHessianMetric ψ ι y v w) x u -
      inducedHessianMetric ψ ι x (Γ u v) w - inducedHessianMetric ψ ι x v (Γ u w) = 0 :=
    fun u v w ↦ by rw [inducedHessianMetric_deriv_sub_eq_cubicForm hψ hι hΓ u v w, hC u v w]
  have hsub : ∀ a b w : V, inducedHessianMetric ψ ι x (a - b) w =
      inducedHessianMetric ψ ι x a w - inducedHessianMetric ψ ι x b w := fun a b w ↦ by
    simp only [inducedHessianMetric_def, hessianMetricForm_def, map_sub, sub_apply]
  have hEqDual : Γ = ΓDual := funext fun u ↦ funext fun v ↦ sub_eq_zero.mp <|
    hnd _ fun w ↦ by rw [hsub, hΓDual u v w, hC u v w]; ring
  have hEqLC : Γ = ΓLC := funext fun u ↦ funext fun v ↦ sub_eq_zero.mp <|
    hnd _ fun w ↦ by rw [hsub]; have h2 := hΓLC u v w; rw [← hEqDual] at h2; linarith
  exact ⟨hcomp, hEqDual, hEqLC⟩

end InducedHessianSubmanifold

section Witnesses

open scoped TauCeti.Manifold.ContMDiffNondegenerateMetric

/-- The Euclidean quadratic potential `ψ_quad(x) = (1 / 2) * ‖x‖ ^ 2` on `ℝ²`. -/
def quadPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Definitional equality for `quadPotential`. -/
theorem quadPotential_def (x : EuclideanSpace ℝ (Fin 2)) :
    quadPotential x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rw [quadPotential]

/-- `quadPotential` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_quadPotential : StrictConvexOn ℝ Set.univ quadPotential := by
  have hfun : quadPotential = fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 :=
    funext quadPotential_def
  rw [hfun, strictConvexOn_univ_iff_bregmanDivergence_pos
    (fun x ↦ (hasFDerivAt_half_norm_sq x).differentiableAt)]
  intro x y hxy; rw [bregmanDivergence_half_norm_sq]
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy); positivity

@[simp, grind =]
theorem hessianDualCoord_quadPotential (x : EuclideanSpace ℝ (Fin 2)) :
    hessianDualCoord quadPotential x = x := by
  have hfun : quadPotential = fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 :=
    funext quadPotential_def
  have hd : HasGradientAt quadPotential x x := by
    rw [hfun, hasGradientAt_iff_hasFDerivAt]
    have h1 := hasFDerivAt_half_norm_sq x
    have h2 : toDual ℝ (EuclideanSpace ℝ (Fin 2)) x = innerSL ℝ x := by
      ext v; rfl
    rwa [h2]
  exact hd.gradient

@[simp, grind =]
theorem hessianDualPotential_quadPotential (x : EuclideanSpace ℝ (Fin 2)) :
    hessianDualPotential quadPotential x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rw [hessianDualPotential_def, ← hessianDualCoord_def, hessianDualCoord_quadPotential,
    quadPotential_def, real_inner_self_eq_norm_sq]; ring

@[simp, grind =]
theorem hessianMetricForm_quadPotential (x u v : EuclideanSpace ℝ (Fin 2)) :
    hessianMetricForm quadPotential x u v = ⟪u, v⟫_ℝ := by
  have hL : HasFDerivAt (hessianDualCoord quadPotential) (ContinuousLinearMap.id ℝ _) x := by
    rw [show hessianDualCoord quadPotential = id from funext hessianDualCoord_quadPotential]
    exact hasFDerivAt_id x
  rw [hessianMetricForm_eq_inner_of_hasFDerivAt hL, ContinuousLinearMap.id_apply]

@[simp, grind =]
theorem hessianCubicForm_quadPotential (x u v w : EuclideanSpace ℝ (Fin 2)) :
    hessianCubicForm quadPotential x u v w = 0 := by
  let Φ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearEquiv.toContinuousLinearMap
  have hconst : (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (fderiv ℝ quadPotential) y) =
      fun _ ↦ Φ := funext fun y ↦ by ext a b; exact hessianMetricForm_quadPotential y a b
  rw [hessianCubicForm_def, hconst, fderiv_const_apply]; simp

@[simp, grind =]
theorem duallyFlatDivergence_quadPotential (x y : EuclideanSpace ℝ (Fin 2)) :
    duallyFlatDivergence quadPotential x y = (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
  have hfun : quadPotential = fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 :=
    funext quadPotential_def
  rw [duallyFlatDivergence_eq_bregmanDivergence, hfun, bregmanDivergence_half_norm_sq]

/-- The separable exponential potential `ψ_exp(x) = exp(x 0) + exp(x 1)` on `ℝ²`. -/
def expSumPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.exp (x 0) + Real.exp (x 1)

/-- Definitional equality for `expSumPotential`. -/
theorem expSumPotential_def (x : EuclideanSpace ℝ (Fin 2)) :
    expSumPotential x = Real.exp (x 0) + Real.exp (x 1) := by
  rw [expSumPotential]

private theorem hasFDerivAt_exp_proj (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (y i))
      (Real.exp (x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  simpa [Function.comp_def] using (Real.hasDerivAt_exp (x i)).comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private theorem hasFDerivAt_expSumPotential (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt expSumPotential
      (Real.exp (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        Real.exp (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  rw [show expSumPotential = fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (y 0) + Real.exp (y 1)
    from funext expSumPotential_def]
  exact (hasFDerivAt_exp_proj 0 x).add (hasFDerivAt_exp_proj 1 x)

@[simp, grind =]
theorem hessianDualCoord_expSumPotential_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    hessianDualCoord expSumPotential x i = Real.exp (x i) := by
  have h := inner_hessianDualCoord_left expSumPotential x (EuclideanSpace.single i 1)
  rw [(hasFDerivAt_expSumPotential x).fderiv, EuclideanSpace.inner_single_right] at h
  simp only [one_mul, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply] at h
  fin_cases i <;> simpa using h

/-- `expSumPotential` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_expSumPotential : StrictConvexOn ℝ Set.univ expSumPotential := by
  rw [strictConvexOn_iff_fderiv_strictMono_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (hasFDerivAt_expSumPotential x).hasFDerivWithinAt)]
  intro x _ y _ hxy
  simp only [sub_apply, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, PiLp.sub_apply]
  have hnn (a b : ℝ) : 0 ≤ (Real.exp a - Real.exp b) * (a - b) := by
    rcases le_total a b with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h))
        (sub_nonpos.mpr h)
    · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)) (sub_nonneg.mpr h)
  have hpos {a b : ℝ} (hne : a ≠ b) : 0 < (Real.exp a - Real.exp b) * (a - b) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_exp.mpr h)) (sub_neg.mpr h)
    · exact mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr h)) (sub_pos.mpr h)
  have hne : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
    by_contra! hall; apply hxy; ext i; fin_cases i <;> [exact hall.1; exact hall.2]
  rcases hne with h0 | h1 <;> linarith [hnn (x 0) (y 0), hnn (x 1) (y 1), hpos (by assumption)]

private theorem hasFDerivAt_fderiv_expSumPotential (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fderiv ℝ expSumPotential)
      ((Real.exp (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (Real.exp (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x := by
  have hfun : fderiv ℝ expSumPotential = fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (y 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        Real.exp (y 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :=
    funext fun y ↦ (hasFDerivAt_expSumPotential y).fderiv
  rw [hfun]
  exact ((hasFDerivAt_exp_proj 0 x).smul_const _).add ((hasFDerivAt_exp_proj 1 x).smul_const _)

@[simp, grind =]
theorem hessianMetricForm_expSumPotential (x u v : EuclideanSpace ℝ (Fin 2)) :
    hessianMetricForm expSumPotential x u v =
      Real.exp (x 0) * u 0 * v 0 + Real.exp (x 1) * u 1 * v 1 := by
  rw [hessianMetricForm_def, (hasFDerivAt_fderiv_expSumPotential x).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]

@[simp, grind =]
theorem hessianCubicForm_expSumPotential (x u v w : EuclideanSpace ℝ (Fin 2)) :
    hessianCubicForm expSumPotential x u v w =
      Real.exp (x 0) * u 0 * v 0 * w 0 + Real.exp (x 1) * u 1 * v 1 * w 1 := by
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (fderiv ℝ expSumPotential) y) =
      fun y ↦ Real.exp (y 0) • L₀ + Real.exp (y 1) • L₁ := funext fun y ↦ by
    rw [(hasFDerivAt_fderiv_expSumPotential y).fderiv]; ext a b
    simp [L₀, L₁, ContinuousLinearMap.smulRight_apply]; ring
  have hd : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (y 0) • L₀ + Real.exp (y 1) • L₁) _ x :=
    ((hasFDerivAt_exp_proj 0 x).smul_const L₀).add ((hasFDerivAt_exp_proj 1 x).smul_const L₁)
  rw [hessianCubicForm_def, hfun, hd.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, L₀, L₁]; ring

/-- Nonvanishing witness for `hessianCubicForm expSumPotential` on `ℝ²`. -/
theorem hessianCubicForm_expSumPotential_ne_zero :
    ∃ x u v w : EuclideanSpace ℝ (Fin 2), hessianCubicForm expSumPotential x u v w ≠ 0 := by
  refine ⟨0, EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, ?_⟩
  rw [hessianCubicForm_expSumPotential]; simp

/-- Nonvanishing witness for the difference tensor of `(expHessianMetric, flat)` on `ℝ²`. -/
theorem differenceTensor_expHessianMetric_flat_ne_zero (x : EuclideanSpace ℝ (Fin 2)) :
    expHessianMetric.differenceTensor
      (CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))) x ≠ 0 :=
  fun h0 ↦ cubicForm_expHessianMetric_flat_ne_zero x
    ((expHessianMetric.differenceTensor_eq_zero_iff_cubicForm_eq_zero _ x).mp h0)

/-- Asymmetry witness for `duallyFlatDivergence expSumPotential` on `ℝ²`. -/
theorem exists_duallyFlatDivergence_expSumPotential_asymm :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      duallyFlatDivergence expSumPotential x y ≠ duallyFlatDivergence expSumPotential y x := by
  refine ⟨0, EuclideanSpace.single 0 1, ?_⟩
  rw [duallyFlatDivergence_eq_bregmanDivergence, duallyFlatDivergence_eq_bregmanDivergence,
    bregmanDivergence_def, bregmanDivergence_def,
    (hasFDerivAt_expSumPotential 0).fderiv,
    (hasFDerivAt_expSumPotential (EuclideanSpace.single 0 1)).fderiv]
  simp only [expSumPotential_def, PiLp.zero_apply, Real.exp_zero, EuclideanSpace.single,
    PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, sub_zero, zero_sub, add_apply,
    smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, PiLp.neg_apply, mul_one, mul_zero, add_zero,
    neg_zero, mul_neg]
  intro heq; linarith [Real.exp_one_lt_d9]

/-- Positive witness for `IsOpenAffineSlice` and `IsDualisticallyAutoparallelOn`: the horizontal
axis `{z : ℝ² | z 1 = 0}` is dualistically autoparallel for `quadPotential`. -/
theorem isDualisticallyAutoparallelOn_quadPotential_axis :
    IsDualisticallyAutoparallelOn quadPotential {z : EuclideanSpace ℝ (Fin 2) | z 1 = 0} := by
  let P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap).toAffineSubspace
  have hPeq : (P : Set (EuclideanSpace ℝ (Fin 2))) = {z | z 1 = 0} := by ext z; simp [P]
  have hslice : IsOpenAffineSlice {z : EuclideanSpace ℝ (Fin 2) | z 1 = 0} := by
    refine ⟨P, by rw [hPeq], ?_⟩
    have hpre : ((↑) : P → EuclideanSpace ℝ (Fin 2)) ⁻¹' {z | z 1 = 0} = Set.univ := by
      ext ⟨z, hz⟩
      have hz' : z ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) := hz
      rw [hPeq] at hz'; simpa using hz'
    rw [hpre]; exact isOpen_univ
  have himg : hessianDualCoord quadPotential '' {z : EuclideanSpace ℝ (Fin 2) | z 1 = 0} =
      {z : EuclideanSpace ℝ (Fin 2) | z 1 = 0} := by
    rw [show hessianDualCoord quadPotential = id from funext hessianDualCoord_quadPotential,
      image_id]
  exact ⟨hslice, by rw [himg]; exact hslice⟩

/-- Negative witness for `IsOpenAffineSlice`: the union of two parallel lines in `ℝ²` is not an
open affine slice. -/
theorem not_isOpenAffineSlice_parallelLines :
    ¬ IsOpenAffineSlice
      ({z : EuclideanSpace ℝ (Fin 2) | z 1 = 0} ∪ {z : EuclideanSpace ℝ (Fin 2) | z 1 = 2}) := by
  set U : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 1 = 0} ∪ {z | z 1 = 2}
  rintro ⟨P, hUP, hUopen⟩
  have h0P : (0 : EuclideanSpace ℝ (Fin 2)) ∈ P := hUP (Or.inl (by simp))
  have he0_dir : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ P.direction := by
    simpa using AffineSubspace.vsub_mem_direction (hUP (Or.inl (by simp))) h0P
  have he1_dir : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ P.direction := by
    have h2 : EuclideanSpace.single (1 : Fin 2) (2 : ℝ) ∈ P.direction := by
      simpa using AffineSubspace.vsub_mem_direction (hUP (Or.inr (by simp))) h0P
    convert P.direction.smul_mem (1 / 2 : ℝ) h2 using 1
    ext i; fin_cases i <;> simp
  have htop : P = ⊤ := AffineSubspace.ext fun z ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
    have hz_eq : z = z 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        z 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by ext i; fin_cases i <;> simp
    have hz_dir : z ∈ P.direction := hz_eq ▸ P.direction.add_mem
      (P.direction.smul_mem (z 0) he0_dir) (P.direction.smul_mem (z 1) he1_dir)
    simpa using P.vadd_mem_of_mem_direction hz_dir h0P⟩
  have hUopen_E : IsOpen U := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (⟨z, htop.symm ▸ trivial⟩ : P)) := Continuous.subtype_mk continuous_id _
    simpa [Set.preimage] using hUopen.preimage hcont
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hUopen_E 0 (Or.inl (by simp))
  let δ := min (r / 2) 1
  have hδpos : 0 < δ := lt_min (half_pos hrpos) zero_lt_one
  have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrpos)
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hmem : EuclideanSpace.single (1 : Fin 2) δ ∈ U := hrsub <| by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.single, PiLp.norm_single,
      Real.norm_of_nonneg hδpos.le]; exact hδr
  rcases hmem with h0 | h2 <;>
    (simp only [mem_ofPred_eq, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte] at *; linarith)

/-- **Sharpness witness for the single-slice hypothesis in the projection theorem**: on the
disconnected union `U = L₀ ∪ L₂` of parallel lines `z 1 = 0` and `z 1 = 2` in `ℝ²`, `y = (0, 0)`
satisfies the orthogonal projection condition onto `L₀` from `x = (0, 3)` yet fails global
minimality over `U`. -/
theorem parallelLines_projection_sharpness :
    let L₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap).toAffineSubspace
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      (L₀ : Set (EuclideanSpace ℝ (Fin 2))) ∪ {z | z 1 = 2}
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 3
    let y : EuclideanSpace ℝ (Fin 2) := 0
    (hessianDualCoord quadPotential y - hessianDualCoord quadPotential x ∈ L₀.directionᗮ) ∧
      (∀ z ∈ (L₀ : Set (EuclideanSpace ℝ (Fin 2))),
        duallyFlatDivergence quadPotential x y ≤ duallyFlatDivergence quadPotential x z) ∧
      ¬ (∀ z ∈ U,
        duallyFlatDivergence quadPotential x y ≤ duallyFlatDivergence quadPotential x z) := by
  intro L₀ U x y
  have hL₀eq : (L₀ : Set (EuclideanSpace ℝ (Fin 2))) = {z | z 1 = 0} := by ext z; simp [L₀]
  have hdir : L₀.direction = LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap :=
    Submodule.toAffineSubspace_direction _
  have horth : hessianDualCoord quadPotential y - hessianDualCoord quadPotential x ∈
      L₀.directionᗮ := by
    rw [Submodule.mem_orthogonal]; intro v hv
    rw [hdir, LinearMap.mem_ker] at hv
    rw [hessianDualCoord_quadPotential, hessianDualCoord_quadPotential, zero_sub, inner_neg_right,
      EuclideanSpace.inner_single_right]
    change -(3 * v 1) = 0; have hv1 : v 1 = 0 := hv; rw [hv1, mul_zero, neg_zero]
  have hminL₀ : ∀ z ∈ (L₀ : Set (EuclideanSpace ℝ (Fin 2))),
      duallyFlatDivergence quadPotential x y ≤ duallyFlatDivergence quadPotential x z := by
    have hpre : ((↑) : L₀ → EuclideanSpace ℝ (Fin 2)) ⁻¹' (L₀ : Set _) = Set.univ := by
      ext ⟨z, hz⟩; simp [hz]
    exact (duallyFlatDivergence_isMinOn_iff_orthogonal_primal
      strictConvexOn_quadPotential.convexOn (subset_univ _) subset_rfl
      (hpre ▸ isOpen_univ) (by rw [hL₀eq]; simp [y])
      (hasFDerivAt_half_norm_sq y).differentiableAt).mpr horth
  refine ⟨horth, hminL₀, fun hminU ↦ ?_⟩
  let z : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 2
  have hle := hminU z (Or.inr (by simp [z]))
  rw [duallyFlatDivergence_quadPotential, duallyFlatDivergence_quadPotential] at hle
  have hyx : ‖y - x‖ = 3 := by
    rw [zero_sub, norm_neg]; dsimp only [x]; rw [EuclideanSpace.single, PiLp.norm_single]; norm_num
  have hzx : ‖z - x‖ = 1 := by
    have hsub : z - x = EuclideanSpace.single (1 : Fin 2) (-1 : ℝ) := by
      ext i; fin_cases i <;> simp [z, x]; norm_num
    rw [hsub, EuclideanSpace.single, PiLp.norm_single]; norm_num
  rw [hyx, hzx] at hle; norm_num at hle

/-- Positive witness for `IsDoublyAutoparallelOn`: `T x = ⊤` on `ℝ²` is doubly autoparallel for
`(expHessianMetric, flat)`. -/
theorem isDoublyAutoparallelOn_expHessianMetric_univ_top :
    expHessianMetric.IsDoublyAutoparallelOn
      (CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
      Set.univ (fun _ ↦ ⊤) :=
  ⟨fun _ _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ _ ↦ trivial⟩

/-- Negative witness for `IsAutoparallelOn`: the non-constant line subbundle
`T(x) = span {(1, x 0)}` on `ℝ²` is not autoparallel for the flat directional connection. -/
theorem not_isAutoparallelOn_flat_tiltedLine :
    let flat := CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))
    let dir : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ EuclideanSpace.single 0 1 + x 0 • EuclideanSpace.single 1 1
    let T : Π x : EuclideanSpace ℝ (Fin 2), Submodule ℝ (TangentSpace (𝓡 2) x) :=
      fun x ↦ Submodule.span ℝ {(tangentSpaceCastModel (𝓡 2) x).symm (dir x)}
    ¬ ContMDiffNondegenerateMetric.IsAutoparallelOn flat Set.univ T := by
  intro flat dir T hauto
  let Y : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace (𝓡 2) x :=
    fun x ↦ (tangentSpaceCastModel (𝓡 2) x).symm (dir x)
  have hderiv : HasFDerivAt dir
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single 1 1)) 0 := by
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single 1 1)) 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
        (x := (0 : EuclideanSpace ℝ (Fin 2)))).smul_const _
    simpa [dir] using h1.const_add (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hYdiff : MDiffAt (T% Y) (0 : EuclideanSpace ℝ (Fin 2)) :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hderiv.differentiableAt
  have hYT : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), Y y ∈ T y :=
    fun y _ ↦ Submodule.subset_span (mem_singleton _)
  let v : TangentSpace (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2)) := Y 0
  have hmem := hauto (mem_univ 0) hYdiff hYT v (hYT 0 trivial)
  have hcov : tangentSpaceCastModel (𝓡 2) 0 (flat Y 0 v) = EuclideanSpace.single 1 1 := by
    have hflat_eq := leviCivitaConnection_eq_fderiv_model_space (F := EuclideanSpace ℝ (Fin 2))
      (V := Y) hderiv.differentiableAt (dir 0)
    change tangentSpaceCastModel (𝓡 2) 0 (flat Y 0 v) = fderiv ℝ dir 0 (dir 0) at hflat_eq
    rw [hflat_eq, hderiv.fderiv]; simp [dir, ContinuousLinearMap.smulRight_apply]
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hcast := congrArg (tangentSpaceCastModel (𝓡 2) 0) hc
  rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, hcov] at hcast
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hcast
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hcast
  simp [dir] at h0 h1

end Witnesses

end TauCeti.Manifold
