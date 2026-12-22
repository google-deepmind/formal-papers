module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExteriorDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Conformal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Torse-Forming Vector Fields, Dual One-Forms, and Conformal/Rank-One Metric Calculus

On a finite-dimensional smooth manifold `M` equipped with a bundled smooth Riemannian metric
`g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)`, a smooth vector field
`V` is *torse-forming* with conformal scalar `f : M → ℝ` and generating one-form `θ` if
`∇_u V(x) = f(x) • u + θ_x(u) • V_x` for all `x : M` and `u : TangentSpace I x`, where
`∇ = g.leviCivitaConnection`. Specializations of `(f, θ)` yield proper torse-forming, torqued,
concircular, concurrent, recurrent, geodesic, and parallel vector fields.

This module develops bundled metric operators (`leviCivitaConnection`, `mgradient`, `flat`,
`expRescale`, `addFlatSq`, `orthogonalDistribution`) on `Bundle.ContMDiffRiemannianMetric` together
with the Yano--Chen torse-forming hierarchy, uniqueness of `(f, θ)` in dimension `n ≥ 2` (with a
`1`-dimensional non-uniqueness witness on `ℝ`), covariant and exterior derivatives of `ω = V^♭`,
automatic smoothness of `ρ` when `ω(V) = e^{2ρ}`, the generating-form identity
`θ = dρ - f e^{-2ρ} ω`, the torqued characterization `f = V(ρ)`, and flat Euclidean benchmarks.

## Main declarations

- Bundled metric operators and deformations:
  `Bundle.ContMDiffRiemannianMetric.leviCivitaConnection`,
  `Bundle.ContMDiffRiemannianMetric.leviCivitaConnection_eq_addOneForm_of_symm_of_mvfderiv_inner`,
  `Bundle.ContMDiffRiemannianMetric.mgradient`, `Bundle.ContMDiffRiemannianMetric.flat`,
  `Bundle.ContMDiffRiemannianMetric.contMDiff_mvfderiv_section`,
  `Bundle.ContMDiffRiemannianMetric.hom_leviCivitaConnection_flat_apply`,
  `Bundle.ContMDiffRiemannianMetric.expRescale`,
  `Bundle.ContMDiffRiemannianMetric.mgradient_expRescale`,
  `Bundle.ContMDiffRiemannianMetric.leviCivitaConnection_expRescale_apply`,
  `Bundle.ContMDiffRiemannianMetric.addFlatSq`,
  `Bundle.ContMDiffRiemannianMetric.orthogonalDistribution`,
  `Bundle.ContMDiffRiemannianMetric.finrank_orthogonalDistribution`,
  `Bundle.ContMDiffRiemannianMetric.exists_mem_orthogonalDistribution_ne_zero`,
  `Bundle.ContMDiffRiemannianMetric.flat_eq_inv_one_add_mul_addFlatSq_inner`,
  `Bundle.ContMDiffRiemannianMetric.mgradient_addFlatSq`.
- Torse-forming hierarchy and structural identities:
  `Bundle.ContMDiffRiemannianMetric.IsTorseFormingWith`,
  `Bundle.ContMDiffRiemannianMetric.IsTorseForming`,
  `Bundle.ContMDiffRiemannianMetric.IsProperTorseFormingWith`,
  `Bundle.ContMDiffRiemannianMetric.IsProperTorseForming`,
  `Bundle.ContMDiffRiemannianMetric.IsTorquedWith`, `Bundle.ContMDiffRiemannianMetric.IsTorqued`,
  `Bundle.ContMDiffRiemannianMetric.IsConcircularWith`,
  `Bundle.ContMDiffRiemannianMetric.IsConcircular`,
  `Bundle.ContMDiffRiemannianMetric.IsConcurrent`,
  `Bundle.ContMDiffRiemannianMetric.IsRecurrentWith`,
  `Bundle.ContMDiffRiemannianMetric.IsRecurrent`,
  `Bundle.ContMDiffRiemannianMetric.IsGeodesicVectorField`,
  `Bundle.ContMDiffRiemannianMetric.IsParallelVectorField`,
  `Bundle.ContMDiffRiemannianMetric.IsTorseFormingWith.unique`,
  `Bundle.ContMDiffRiemannianMetric.exists_torseForming_nonunique_real`,
  `Bundle.ContMDiffRiemannianMetric.hom_leviCivitaConnection_flat_of_isTorseFormingWith`,
  `Bundle.ContMDiffRiemannianMetric.mextDeriv_flat_of_isTorseFormingWith`,
  `Bundle.ContMDiffRiemannianMetric.contMDiff_of_flat_self_eq_exp_two_mul`,
  `Bundle.ContMDiffRiemannianMetric.generatingForm_apply_of_isTorseFormingWith`,
  `Bundle.ContMDiffRiemannianMetric.generatingForm_eq_of_isTorseFormingWith`,
  `Bundle.ContMDiffRiemannianMetric.isTorquedWith_iff_eq_mvfderiv`,
  `Bundle.ContMDiffRiemannianMetric.isConcurrent_euclideanId`,
  `Bundle.ContMDiffRiemannianMetric.isParallelVectorField_euclideanConst`,
  `Bundle.ContMDiffRiemannianMetric.isRecurrent_euclideanExp`.

## References

- K. Yano, *Concircular geometry I. Concircular transformations*, Proc. Imp. Acad. Tokyo **16**
  (1940), 195--200; *On the torse-forming directions in Riemannian spaces*, Proc. Imp. Acad. Tokyo
  **20** (1944), 340--345.
- B.-Y. Chen, *Some results on concircular vector fields and their applications to Ricci solitons*,
  Bull. Korean Math. Soc. **52** (2015), 1535--1547; *Rectifying submanifolds of Riemannian
  manifolds and torqued vector fields* and *Classification of torqued vector fields and its
  applications to Ricci solitons*, Kragujevac J. Math. **41** (2017), 93--103 and 239--250.
* Beldjilali Gherici, Benaoumeur Bayour, Habib Bouzir, *Torse-forming vector field with certain
  deformations*, arXiv:2602.00112 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Bornology FiberBundle Set VectorField
open scoped Bundle ContDiff Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

/-! ### 1. Dimension-Free Metric Pairings, Musical Flat, and Deformed Metrics -/

section DimensionFree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem contMDiff_zero_oneForm :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (0 : TangentSpace I x →L[ℝ] ℝ)) :=
  contMDiff_zeroSection ℝ (fun x : M ↦ TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x)

variable (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- Diagonal inner products of a bundled Riemannian metric are nonnegative. -/
theorem inner_self_nonneg (x : M) (v : TangentSpace I x) : 0 ≤ g.inner x v v := by
  by_cases hv : v = 0; · simp [hv]
  exact (g.pos x v hv).le

/-- One plus any diagonal inner product of a bundled Riemannian metric is strictly positive. -/
theorem one_add_inner_self_pos (x : M) (v : TangentSpace I x) : 0 < 1 + g.inner x v v :=
  add_pos_of_pos_of_nonneg one_pos (g.inner_self_nonneg x v)

/-- Pointwise inner product of two vector fields differentiable at `x` is differentiable at `x`. -/
theorem mdifferentiableAt_inner {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    MDiffAt (fun y ↦ g.inner y (X y) (Y y)) x := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  exact TauCeti.Manifold.mdifferentiableAt_inner hX hY

/-- Musical flat isomorphism sending `V` to its metric-dual one-form `ω_x(u) = g_x(V_x, u)`. -/
def flat (V : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x →L[ℝ] ℝ := g.inner x (V x)

/-- Unfolding identity for `flat`. -/
theorem flat_def (V : Π x : M, TangentSpace I x) (x : M) : g.flat V x = g.inner x (V x) := by rfl

/-- Evaluation of `g.flat V x` on a tangent vector `u`. -/
@[simp, grind =]
theorem flat_apply (V : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    g.flat V x u = g.inner x (V x) u := by rfl

/-- Symmetry rewrite identifying `g.inner x u (V x)` with `g.flat V x u`. -/
theorem flat_apply_comm (V : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    g.inner x u (V x) = g.flat V x u := by rw [flat_apply, g.symm x u (V x)]

/-- Smoothness of `g.flat V` as a section of the cotangent `Hom` bundle. -/
theorem contMDiff_flat {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (g.flat V x)) :=
  g.contMDiff.clm_bundle_apply hV

/-- Differentiability at `x` of `g.flat V` as a section of the cotangent `Hom` bundle. -/
theorem mdifferentiableAt_flat {V : Π x : M, TangentSpace I x} {x : M} (hV : MDiffAt (T% V) x) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] Bundle.Trivial M ℝ z) y (g.flat V y)) x :=
  ((g.contMDiff x).mdifferentiableAt (by simp)).clm_bundle_apply hV

/-- Evaluating `g.flat V` on a smooth vector field `X` produces a smooth scalar function. -/
theorem contMDiff_flat_apply {V X : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ g.flat V x (X x)) :=
  g.contMDiff_inner hV hX

/-- Exponential conformal rescaling $\tilde{g} = e^{2\sigma} g$ of `g` by a smooth `σ : M → ℝ`. -/
def expRescale (σ : M → ℝ) (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
  g.rescale (fun x ↦ Real.exp (2 * σ x))
    (Real.contDiff_exp.comp_contMDiff ((contMDiff_const (c := (2 : ℝ))).mul hσ))
    (fun _ ↦ Real.exp_pos _)

/-- Unfolding identity for `expRescale`. -/
theorem expRescale_def (σ : M → ℝ) (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) :
    g.expRescale σ hσ =
      g.rescale (fun x ↦ Real.exp (2 * σ x))
        (Real.contDiff_exp.comp_contMDiff ((contMDiff_const (c := (2 : ℝ))).mul hσ))
        (fun _ ↦ Real.exp_pos _) := by rfl

/-- Fibrewise inner product of `g.expRescale σ hσ`. -/
@[simp, grind =]
theorem expRescale_inner (σ : M → ℝ) (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (x : M) (u w : TangentSpace I x) :
    (g.expRescale σ hσ).inner x u w = Real.exp (2 * σ x) * g.inner x u w := by
  rw [expRescale_def, rescale_inner]

/-- Exponential rescaling by `0` leaves `g` unchanged. -/
@[simp]
theorem expRescale_zero {h0 : ContMDiff I 𝓘(ℝ) ∞ (0 : M → ℝ)} : g.expRescale 0 h0 = g := by
  apply ContMDiffRiemannianMetric.ext; intro x u w
  rw [expRescale_inner, Pi.zero_apply, mul_zero, Real.exp_zero, one_mul]

/-- Rank-one covector ($\mathcal{D}$-isometric) deformation $\bar{g} = g + \omega \otimes \omega$
of `g` along a smooth vector field `V`, where $\omega = V^\flat$. -/
def addFlatSq (V : Π x : M, TangentSpace I x) (hV : CMDiff ∞ (T% V)) :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) where
  inner x := g.inner x + (g.flat V x).smulRight (g.flat V x)
  symm x v w := by
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      g.symm x v w, mul_comm (g.flat V x v)]
  pos x v hv := add_pos_of_pos_of_nonneg (g.pos x v hv) (mul_self_nonneg (g.flat V x v))
  isVonNBounded x := by
    refine (g.isVonNBounded x).subset fun v hv ↦ ?_
    simp only [Set.mem_ofPred_eq, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      smul_eq_mul] at hv ⊢
    linarith [mul_self_nonneg (g.flat V x v)]
  contMDiff := by
    have hω := g.contMDiff_flat hV
    refine g.contMDiff.add_section fun x ↦ ?_
    have hx := hω x
    rw [contMDiffAt_section_iff] at hx ⊢
    have hp := ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E (E →L[ℝ] ℝ)).contDiff.comp_contMDiffAt
      hx).clm_apply hx
    refine hp.congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy
    have hy' : y ∈ (trivializationAt (E →L[ℝ] ℝ)
        (fun z ↦ TangentSpace I z →L[ℝ] Bundle.Trivial M ℝ z) x).baseSet := by
      simp only [TangentBundle.trivializationAt_baseSet] at hy; simp [hy]
    ext u w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      Trivialization.coe_linearMapAt_of_mem _ hy']

/-- Unfolding identity for the inner product of `addFlatSq`. -/
theorem addFlatSq_def (V : Π x : M, TangentSpace I x) (hV : CMDiff ∞ (T% V)) (x : M) :
    (g.addFlatSq V hV).inner x = g.inner x + (g.flat V x).smulRight (g.flat V x) := by rfl

/-- Fibrewise inner product of `g.addFlatSq V hV`. -/
@[simp, grind =]
theorem addFlatSq_inner (V : Π x : M, TangentSpace I x) (hV : CMDiff ∞ (T% V))
    (x : M) (u w : TangentSpace I x) :
    (g.addFlatSq V hV).inner x u w = g.inner x u w + g.flat V x u * g.flat V x w := by rfl

/-- Squared norm of `V` under `addFlatSq`: $\bar{g}(V, V) = g(V, V) + g(V, V)^2$. -/
theorem addFlatSq_inner_self (V : Π x : M, TangentSpace I x) (hV : CMDiff ∞ (T% V)) (x : M) :
    (g.addFlatSq V hV).inner x (V x) (V x) =
      g.inner x (V x) (V x) + g.inner x (V x) (V x) ^ 2 := by simp [sq]

/-- Pointwise orthogonal distribution $\mathcal{D}_x = \ker \omega_x = (V_x)^\perp$ of `V`. -/
def orthogonalDistribution (V : Π x : M, TangentSpace I x) (x : M) :
    Submodule ℝ (TangentSpace I x) :=
  LinearMap.ker (g.flat V x).toLinearMap

/-- Unfolding identity for `orthogonalDistribution`. -/
theorem orthogonalDistribution_def (V : Π x : M, TangentSpace I x) (x : M) :
    g.orthogonalDistribution V x = LinearMap.ker (g.flat V x).toLinearMap := by rfl

/-- Membership characterization for `orthogonalDistribution`. -/
@[simp, grind =]
theorem mem_orthogonalDistribution_iff {V : Π x : M, TangentSpace I x} {x : M}
    {u : TangentSpace I x} :
    u ∈ g.orthogonalDistribution V x ↔ g.flat V x u = 0 := by rfl

/-- `addFlatSq` agrees with `g` whenever the left argument lies in `orthogonalDistribution V x`. -/
theorem addFlatSq_inner_of_mem_orthogonalDistribution_left
    (V : Π x : M, TangentSpace I x) (hV : CMDiff ∞ (T% V))
    {x : M} {u : TangentSpace I x} (hu : u ∈ g.orthogonalDistribution V x)
    (w : TangentSpace I x) :
    (g.addFlatSq V hV).inner x u w = g.inner x u w := by
  rw [addFlatSq_inner, (g.mem_orthogonalDistribution_iff).mp hu, zero_mul, add_zero]

/-- `addFlatSq` agrees with `g` whenever the right argument lies in `orthogonalDistribution V x`. -/
theorem addFlatSq_inner_of_mem_orthogonalDistribution_right
    (V : Π x : M, TangentSpace I x) (hV : CMDiff ∞ (T% V))
    {x : M} (u : TangentSpace I x) {w : TangentSpace I x}
    (hw : w ∈ g.orthogonalDistribution V x) :
    (g.addFlatSq V hV).inner x u w = g.inner x u w := by
  rw [addFlatSq_inner, (g.mem_orthogonalDistribution_iff).mp hw, mul_zero, add_zero]

/-- $\mathcal{D}$-isometry property: $\bar{g}_x(u, u) = g_x(u, u)$ for all $u \in \mathcal{D}_x$. -/
theorem addFlatSq_inner_self_of_mem_orthogonalDistribution
    (V : Π x : M, TangentSpace I x) (hV : CMDiff ∞ (T% V))
    {x : M} {u : TangentSpace I x} (hu : u ∈ g.orthogonalDistribution V x) :
    (g.addFlatSq V hV).inner x u u = g.inner x u u :=
  g.addFlatSq_inner_of_mem_orthogonalDistribution_left V hV hu u

/-- Dual covector scaling under `addFlatSq`:
$\omega_x(z) = (1 + g_x(V_x, V_x))^{-1}\,\bar{g}_x(V_x, z)$. -/
theorem flat_eq_inv_one_add_mul_addFlatSq_inner
    (V : Π x : M, TangentSpace I x) (hV : CMDiff ∞ (T% V)) (x : M) (z : TangentSpace I x) :
    g.flat V x z = (1 + g.inner x (V x) (V x))⁻¹ * (g.addFlatSq V hV).inner x (V x) z := by
  have hpos : (1 + g.inner x (V x) (V x)) ≠ 0 := (g.one_add_inner_self_pos x (V x)).ne'
  rw [addFlatSq_inner, flat_apply, flat_apply,
    show g.inner x (V x) z + g.inner x (V x) (V x) * g.inner x (V x) z =
      (1 + g.inner x (V x) (V x)) * g.inner x (V x) z by ring,
    inv_mul_cancel_left₀ hpos]

/-- If `ω_x(V_x) = e^{2 ρ(x)}` holds everywhere, then `V` is nowhere vanishing on `M`. -/
theorem ne_zero_of_flat_self_eq_exp_two_mul {ρ : M → ℝ} {V : Π x : M, TangentSpace I x}
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x)) (x : M) : V x ≠ 0 := by
  intro h0; have hpos : 0 < Real.exp (2 * ρ x) := Real.exp_pos _; simp [← hρ x, h0] at hpos

/-- Automatic smoothness of `ρ`: if `V` is `C^∞` and `ω_x(V_x) = e^{2 ρ(x)}` on `M`, then `ρ` is
`C^∞` on `M`. -/
theorem contMDiff_of_flat_self_eq_exp_two_mul {ρ : M → ℝ} {V : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x)) :
    ContMDiff I 𝓘(ℝ) ∞ ρ := by
  have hnorm : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ g.flat V x (V x)) := g.contMDiff_flat_apply hV hV
  have hne : ∀ x : M, g.flat V x (V x) ≠ 0 := fun x ↦ by rw [hρ x]; exact (Real.exp_pos _).ne'
  refine ((contMDiff_const (c := (2 : ℝ)⁻¹)).mul (hnorm.log hne)).congr fun x ↦ ?_
  dsimp only [Pi.mul_apply]; rw [hρ x, Real.log_exp]; ring

end DimensionFree

/-! ### 2. Bundled Levi-Civita Connection, Gradient, and Finite-Dimensional Calculus -/

section FiniteDimensionalOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- The Levi-Civita connection associated with a smooth bundled Riemannian metric `g` on `M`. -/
def leviCivitaConnection : CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  CovariantDerivative.leviCivitaConnection I M

/-- Unfolding identity for `leviCivitaConnection`. -/
theorem leviCivitaConnection_def :
    g.leviCivitaConnection =
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
          Bundle.instIsContMDiffRiemannianBundle g;
        CovariantDerivative.leviCivitaConnection I M) := by rfl

/-- `g.leviCivitaConnection` is a Levi-Civita connection when `g` is installed on `TM`. -/
theorem isLeviCivitaConnection_leviCivitaConnection :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
      Bundle.instIsContMDiffRiemannianBundle g
    g.leviCivitaConnection.IsLeviCivitaConnection := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  rw [leviCivitaConnection_def]
  exact CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I

/-- `g.leviCivitaConnection` is metric-compatible when `g` is installed on `TM`. -/
theorem isMetricCompatible_leviCivitaConnection :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
      Bundle.instIsContMDiffRiemannianBundle g
    CovariantDerivative.IsMetricCompatible (M := M) (V := TangentSpace I)
      g.leviCivitaConnection := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  rw [leviCivitaConnection_def]
  exact CovariantDerivative.isMetricCompatible_leviCivitaConnection I

/-- The bundled torsion tensor of `g.leviCivitaConnection` vanishes identically. -/
@[simp]
theorem torsion_leviCivitaConnection : g.leviCivitaConnection.torsion = 0 := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  rw [leviCivitaConnection_def]; exact CovariantDerivative.torsion_leviCivitaConnection_eq_zero I

/-- Torsion-freeness of `g.leviCivitaConnection` on vector fields `X, Y` differentiable at `x`. -/
theorem isTorsionFree_leviCivitaConnection {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    g.leviCivitaConnection Y x (X x) - g.leviCivitaConnection X x (Y x) = mlieBracket I X Y x :=
  (CovariantDerivative.torsion_eq_zero_iff g.leviCivitaConnection).mp
    g.torsion_leviCivitaConnection hX hY

/-- Smoothness (`C^∞`) of the bundled Levi-Civita connection `g.leviCivitaConnection`. -/
instance instContMDiffCovariantDerivativeLeviCivitaConnection :
    CovariantDerivative.ContMDiffCovariantDerivative g.leviCivitaConnection ∞ := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  rw [leviCivitaConnection_def]; infer_instance

/-- Applying `g.leviCivitaConnection` to smooth fields `X, Y` yields a smooth vector field. -/
theorem contMDiff_leviCivitaConnection_apply {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% (fun x ↦ g.leviCivitaConnection Y x (X x))) :=
  g.leviCivitaConnection.contMDiff_apply hX (by simpa using hY)

/-- `g.leviCivitaConnection` sends the zero vector field to zero. -/
theorem leviCivitaConnection_zero (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection 0 x u = 0 := by
  rw [g.leviCivitaConnection.isCovariantDerivativeOnUniv.zero, zero_apply]

/-- Additivity of `g.leviCivitaConnection` on vector fields differentiable at `x`. -/
theorem leviCivitaConnection_add {Y Z : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) (u : TangentSpace I x) :
    g.leviCivitaConnection (Y + Z) x u =
      g.leviCivitaConnection Y x u + g.leviCivitaConnection Z x u := by
  rw [g.leviCivitaConnection.isCovariantDerivativeOnUniv.add hY hZ, add_apply]

/-- Subtraction law of `g.leviCivitaConnection` on vector fields differentiable at `x`. -/
theorem leviCivitaConnection_sub {Y Z : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) (u : TangentSpace I x) :
    g.leviCivitaConnection (Y - Z) x u =
      g.leviCivitaConnection Y x u - g.leviCivitaConnection Z x u := by
  rw [g.leviCivitaConnection.isCovariantDerivativeOnUniv.sub hY hZ, sub_apply]

/-- Negation law of `g.leviCivitaConnection` on a vector field differentiable at `x`. -/
theorem leviCivitaConnection_neg {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    g.leviCivitaConnection (-Y) x u = -g.leviCivitaConnection Y x u := by
  rw [g.leviCivitaConnection.isCovariantDerivativeOnUniv.neg hY, neg_apply]

/-- Leibniz rule for `g.leviCivitaConnection` on `f • Y`. -/
theorem leviCivitaConnection_smul {f : M → ℝ} {Y : Π x : M, TangentSpace I x} {x : M}
    (hf : MDiffAt f x) (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    g.leviCivitaConnection (f • Y) x u =
      mvfderiv I f x u • Y x + f x • g.leviCivitaConnection Y x u := by
  rw [g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz_apply hY hf u, add_comm]

/-- Constant-scalar linearity of `g.leviCivitaConnection` on a field differentiable at `x`. -/
theorem leviCivitaConnection_const_smul (c : ℝ) {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    g.leviCivitaConnection (c • Y) x u = c • g.leviCivitaConnection Y x u := by
  rw [g.leviCivitaConnection.isCovariantDerivativeOnUniv.smul_const c hY, smul_apply]

/-- Finite-sum linearity of `g.leviCivitaConnection` on vector fields differentiable at `x`. -/
theorem leviCivitaConnection_sum {κ : Type*} {s : Finset κ}
    {Y : κ → Π x : M, TangentSpace I x} {x : M}
    (hY : ∀ i ∈ s, MDiffAt (T% (Y i)) x) (u : TangentSpace I x) :
    g.leviCivitaConnection (∑ i ∈ s, Y i) x u = ∑ i ∈ s, g.leviCivitaConnection (Y i) x u := by
  rw [g.leviCivitaConnection.isCovariantDerivativeOnUniv.sum hY,
    FunLike.coe_sum, Finset.sum_apply]

/-- Metric product rule for `g.leviCivitaConnection`: differentiating `g(Y, Z)` along `X`. -/
theorem mvfderiv_inner_eq_leviCivitaConnection {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    mvfderiv I (fun y ↦ g.inner y (Y y) (Z y)) x (X x) =
      g.inner x (g.leviCivitaConnection Y x (X x)) (Z x) +
        g.inner x (Y x) (g.leviCivitaConnection Z x (X x)) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hm : CovariantDerivative.IsMetricCompatible (M := M) (V := TangentSpace I)
      g.leviCivitaConnection := by
    rw [leviCivitaConnection_def]
    exact CovariantDerivative.isMetricCompatible_leviCivitaConnection I
  exact (isMetricCompatible_iff_inner g (by simp) g.leviCivitaConnection).mp hm hX hY hZ

/-- Uniqueness principle comparing the Levi-Civita connections of two smooth metrics `g, g₂`:
if `A` is a pointwise symmetric endomorphism-valued one-form such that `g.leviCivitaConnection + A`
satisfies the metric product rule for `g₂`, then `g₂.leviCivitaConnection` equals
`g.leviCivitaConnection + A` on every vector field differentiable at `x`. -/
theorem leviCivitaConnection_eq_addOneForm_of_symm_of_mvfderiv_inner
    (g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (hAsymm : ∀ (x : M) (v w : TangentSpace I x), A x v w = A x w v)
    (hmetric : ∀ ⦃x : M⦄ ⦃X σ τ : Π x : M, TangentSpace I x⦄,
      MDiffAt (T% X) x → MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      mvfderiv I (fun y ↦ g₂.inner y (σ y) (τ y)) x (X x) =
        g₂.inner x (g.leviCivitaConnection σ x (X x) + A x (σ x) (X x)) (τ x) +
          g₂.inner x (σ x) (g.leviCivitaConnection τ x (X x) + A x (τ x) (X x)))
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    g₂.leviCivitaConnection Y x u = g.leviCivitaConnection Y x u + A x (Y x) u := by
  have ht₀ : g.leviCivitaConnection.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff _).mpr fun hX hZ ↦
      g.isTorsionFree_leviCivitaConnection hX hZ
  have htA : (g.leviCivitaConnection.addOneForm A).torsion = 0 :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mp
      (CovariantDerivative.isTorsionFree_addOneForm ht₀ hAsymm)
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₂.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g₂
  have hmA : CovariantDerivative.IsMetricCompatible (M := M) (V := TangentSpace I)
      (g.leviCivitaConnection.addOneForm A) := by
    rw [isMetricCompatible_iff_inner g₂ (by simp)]
    intro z X σ τ hX hσ hτ
    simpa only [CovariantDerivative.addOneForm_apply, add_apply] using hmetric hX hσ hτ
  have hLC : (g.leviCivitaConnection.addOneForm A).IsLeviCivitaConnection := ⟨hmA, htA⟩
  have hLC₂ : g₂.leviCivitaConnection.IsLeviCivitaConnection := by
    rw [leviCivitaConnection_def]
    exact CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I
  simpa only [CovariantDerivative.addOneForm_apply, add_apply] using hLC₂.uniqueness I hLC hY u

/-- The Riemannian gradient `grad_g φ` of a scalar function `φ : M → ℝ` with respect to `g`. -/
def mgradient (φ : M → ℝ) (x : M) : TangentSpace I x :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  TauCeti.Manifold.mgradient I φ x

/-- Unfolding identity for `mgradient`. -/
theorem mgradient_def (φ : M → ℝ) (x : M) :
    g.mgradient φ x =
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
        TauCeti.Manifold.mgradient I φ x) := by rfl

/-- Defining pairing `g_x(grad_g φ(x), v) = dφ_x(v)` of `mgradient`. -/
@[simp, grind =]
theorem inner_mgradient (φ : M → ℝ) (x : M) (v : TangentSpace I x) :
    g.inner x (g.mgradient φ x) v = mvfderiv I φ x v := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [← inner_riemannianBundle, mgradient_def]; exact TauCeti.Manifold.inner_mgradient v

/-- Symmetric defining pairing `g_x(v, grad_g φ(x)) = dφ_x(v)` of `mgradient`. -/
@[simp, grind =]
theorem inner_mgradient_right (φ : M → ℝ) (x : M) (v : TangentSpace I x) :
    g.inner x v (g.mgradient φ x) = mvfderiv I φ x v := by rw [g.symm, g.inner_mgradient]

/-- Characterization of `g.mgradient φ x` by its `g`-inner products with all tangent vectors. -/
theorem eq_mgradient_iff {φ : M → ℝ} {x : M} {w : TangentSpace I x} :
    w = g.mgradient φ x ↔ ∀ v : TangentSpace I x, g.inner x w v = mvfderiv I φ x v := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  simpa only [mgradient_def, inner_riemannianBundle] using
    (TauCeti.Manifold.eq_mgradient_iff (I := I) (f := φ) (x := x) (w := w))

/-- `g.mgradient φ x` vanishes if and only if `mvfderiv I φ x = 0`. -/
@[simp, grind =]
theorem mgradient_eq_zero_iff (φ : M → ℝ) (x : M) :
    g.mgradient φ x = 0 ↔ mvfderiv I φ x = 0 := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [mgradient_def]; exact TauCeti.Manifold.mgradient_eq_zero_iff (I := I) (f := φ) (x := x)

/-- The Riemannian gradient of a constant function vanishes. -/
@[simp]
theorem mgradient_const (c : ℝ) (x : M) : g.mgradient (fun _ : M ↦ c) x = 0 := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  simpa only [mgradient_def, Pi.zero_apply] using
    congrFun (TauCeti.Manifold.mgradient_const (I := I) (M := M) c) x

/-- Negation law for `mgradient`. -/
@[simp]
theorem mgradient_neg (φ : M → ℝ) (x : M) : g.mgradient (-φ) x = -g.mgradient φ x := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [mgradient_def, mgradient_def]
  exact TauCeti.Manifold.mgradient_neg (I := I) (f := φ) (x := x)

/-- Additivity of `g.mgradient` on functions differentiable at `x`. -/
theorem mgradient_add {φ ψ : M → ℝ} {x : M} (hφ : MDiffAt φ x) (hψ : MDiffAt ψ x) :
    g.mgradient (φ + ψ) x = g.mgradient φ x + g.mgradient ψ x := by
  symm; rw [g.eq_mgradient_iff]; intro v; simp [mvfderiv_add hφ hψ]

/-- Subtraction law of `g.mgradient` on functions differentiable at `x`. -/
theorem mgradient_sub {φ ψ : M → ℝ} {x : M} (hφ : MDiffAt φ x) (hψ : MDiffAt ψ x) :
    g.mgradient (φ - ψ) x = g.mgradient φ x - g.mgradient ψ x := by
  rw [sub_eq_add_neg, g.mgradient_add hφ hψ.neg, g.mgradient_neg, ← sub_eq_add_neg]

/-- Constant-scalar linearity of `mgradient`. -/
@[simp]
theorem mgradient_const_smul (c : ℝ) (φ : M → ℝ) (x : M) :
    g.mgradient (c • φ) x = c • g.mgradient φ x := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  simpa only [mgradient_def, Pi.smul_apply] using
    congrFun (TauCeti.Manifold.mgradient_smul (I := I) (f := φ) c) x

/-- Chain rule for postcomposing `g.mgradient φ` with a scalar function `ψ : ℝ → ℝ`. -/
theorem mgradient_comp_hasDerivAt {φ : M → ℝ} {ψ : ℝ → ℝ} {ψ' : ℝ} {x : M}
    (hψ : HasDerivAt ψ ψ' (φ x)) (hφ : MDiffAt φ x) :
    g.mgradient (ψ ∘ φ) x = ψ' • g.mgradient φ x := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [mgradient_def, mgradient_def]; exact TauCeti.Manifold.mgradient_comp_hasDerivAt hψ hφ

/-- The Riemannian gradient of a `C^∞` function under a `C^∞` metric is a `C^∞` vector field. -/
theorem contMDiff_mgradient {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    CMDiff ∞ (T% (g.mgradient φ)) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  exact TauCeti.Manifold.contMDiff_mgradient (I := I) (n := ∞) (by simpa using hφ)

/-- Musical flat of `g.mgradient φ` recovers `mvfderiv I φ`. -/
@[simp]
theorem flat_mgradient (φ : M → ℝ) (x : M) : g.flat (g.mgradient φ) x = mvfderiv I φ x := by
  ext v; exact g.inner_mgradient φ x v

/-- Induced `Hom` connection on `ω = g.flat V`: `(∇_u ω)_x(w) = g_x(∇_u V(x), w)`. -/
theorem hom_leviCivitaConnection_flat_apply {V : Π x : M, TangentSpace I x} {x : M}
    (hV : MDiffAt (T% V) x) (u w : TangentSpace I x) :
    (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (g.flat V)) x u w =
      g.inner x (g.leviCivitaConnection V x u) w := by
  have hflat := g.mdifferentiableAt_flat hV
  rw [g.leviCivitaConnection.hom_apply_eq_extend (CovariantDerivative.trivial ℝ) hflat u w,
    CovariantDerivative.trivial_apply]
  have hU : MDiffAt (T% (FiberBundle.extend E u : Π y : M, TangentSpace I y)) x :=
    FiberBundle.mdifferentiableAt_extend I E u
  have hW : MDiffAt (T% (FiberBundle.extend E w : Π y : M, TangentSpace I y)) x :=
    FiberBundle.mdifferentiableAt_extend I E w
  have hm := g.mvfderiv_inner_eq_leviCivitaConnection hU hV hW
  simp only [FiberBundle.extend_apply_self] at hm
  simp only [flat_apply, hm, add_sub_cancel_right]

/-- Under $\tilde{g} = e^{2\sigma} g$, the Riemannian gradient scales by $e^{-2\sigma}$. -/
theorem mgradient_expRescale (σ : M → ℝ) (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) (φ : M → ℝ) (x : M) :
    (g.expRescale σ hσ).mgradient φ x = Real.exp (-2 * σ x) • g.mgradient φ x := by
  symm; rw [(g.expRescale σ hσ).eq_mgradient_iff]; intro v
  have h0 : 2 * σ x + -2 * σ x = 0 := by ring
  rw [expRescale_inner, map_smul, smul_apply, smul_eq_mul, g.inner_mgradient, ← mul_assoc,
    ← Real.exp_add, h0, Real.exp_zero, one_mul]

/-- Levi-Civita connection of the conformally rescaled metric $\tilde{g} = e^{2\sigma} g$:
`∇̃_u Y = ∇_u Y + dσ(u) Y + dσ(Y) u - g(u, Y) grad_g σ`. -/
theorem leviCivitaConnection_expRescale_apply (σ : M → ℝ) (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    (g.expRescale σ hσ).leviCivitaConnection Y x u =
      g.leviCivitaConnection Y x u + mvfderiv I σ x u • Y x + mvfderiv I σ x (Y x) • u -
        g.inner x u (Y x) • g.mgradient σ x := by
  have hf : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.exp (2 * σ x)) :=
    Real.contDiff_exp.comp_contMDiff ((contMDiff_const (c := (2 : ℝ))).mul hσ)
  have hresc := g.leviCivitaConnection_rescale_apply (by simp) hf (fun _ ↦ Real.exp_pos _) hY u
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have htensor := TauCeti.Manifold.conformalConnectionTensor_exp_two_mul_apply (I := I)
    (φ := σ) (Y x) u
  calc (g.expRescale σ hσ).leviCivitaConnection Y x u
      = g.leviCivitaConnection Y x u +
          TauCeti.Manifold.conformalConnectionTensor I (fun y ↦ Real.exp (2 * σ y)) x (Y x) u :=
        hresc
    _ = g.leviCivitaConnection Y x u +
          (mvfderiv I σ x u • Y x + mvfderiv I σ x (Y x) • u -
            g.inner x (Y x) u • g.mgradient σ x) := by rw [htensor]; rfl
    _ = g.leviCivitaConnection Y x u + mvfderiv I σ x u • Y x + mvfderiv I σ x (Y x) • u -
          g.inner x u (Y x) • g.mgradient σ x := by rw [g.symm x u (Y x)]; abel

/-- At any point `x` where `V x ≠ 0`, `dim(𝒟_x) + 1 = dim(E)`. -/
theorem finrank_orthogonalDistribution_add_one {V : Π x : M, TangentSpace I x} {x : M}
    (hVx : V x ≠ 0) :
    Module.finrank ℝ (g.orthogonalDistribution V x) + 1 = Module.finrank ℝ E := by
  let e := VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x
  let _ : FiniteDimensional ℝ (TangentSpace I x) := e.toLinearEquiv.symm.finiteDimensional
  have hT : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := e.toLinearEquiv.finrank_eq
  let φ := (g.flat V x).toLinearMap
  have hsurj : Function.Surjective φ := fun r ↦ by
    have hpos : 0 < g.inner x (V x) (V x) := g.pos x (V x) hVx
    refine ⟨(r / g.inner x (V x) (V x)) • V x, ?_⟩
    simp only [φ, ContinuousLinearMap.coe_coe, flat_apply, map_smul, smul_eq_mul]
    exact div_mul_cancel₀ r hpos.ne'
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hT,
    ← orthogonalDistribution_def, add_comm] at hrk
  exact hrk

/-- Codimension-one formula: when `V x ≠ 0`, `dim(𝒟_x) = dim(E) - 1`. -/
theorem finrank_orthogonalDistribution {V : Π x : M, TangentSpace I x} {x : M} (hVx : V x ≠ 0) :
    Module.finrank ℝ (g.orthogonalDistribution V x) = Module.finrank ℝ E - 1 := by
  have h := g.finrank_orthogonalDistribution_add_one hVx; omega

/-- On any manifold of dimension at least `2`, every fibre of `g.orthogonalDistribution V` contains
a nonzero tangent vector (whether or not `V x = 0`). -/
theorem exists_mem_orthogonalDistribution_ne_zero (V : Π x : M, TangentSpace I x)
    (hn : 2 ≤ Module.finrank ℝ E) (x : M) :
    ∃ u ∈ g.orthogonalDistribution V x, u ≠ 0 := by
  let e := VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x
  let _ : FiniteDimensional ℝ (TangentSpace I x) := e.toLinearEquiv.symm.finiteDimensional
  by_cases hVx : V x = 0
  · have hpos : 0 < Module.finrank ℝ (TangentSpace I x) := by rw [e.toLinearEquiv.finrank_eq]; omega
    obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    exact ⟨u, by simp [hVx], hu⟩
  · have hpos : 0 < Module.finrank ℝ (g.orthogonalDistribution V x) := by
      have h := g.finrank_orthogonalDistribution_add_one hVx; omega
    obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    exact ⟨u.val, u.property, fun h0 ↦ hu (Subtype.ext h0)⟩

/-- Gradient shift under the rank-one covector deformation $\bar{g} = g + \omega \otimes \omega$:
$\mathrm{grad}_{\bar{g}} \varphi = \mathrm{grad}_g \varphi - \frac{V(\varphi)}{1 + g(V, V)} V$. -/
theorem mgradient_addFlatSq (V : Π x : M, TangentSpace I x) (hV : CMDiff ∞ (T% V))
    (φ : M → ℝ) (x : M) :
    (g.addFlatSq V hV).mgradient φ x =
      g.mgradient φ x - (mvfderiv I φ x (V x) / (1 + g.inner x (V x) (V x))) • V x := by
  symm; rw [(g.addFlatSq V hV).eq_mgradient_iff]; intro z
  have hpos : (1 + g.inner x (V x) (V x)) ≠ 0 := (g.one_add_inner_self_pos x (V x)).ne'
  simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, addFlatSq_inner, flat_apply,
    g.inner_mgradient, g.inner_mgradient_right]
  calc mvfderiv I φ x z + mvfderiv I φ x (V x) * g.inner x (V x) z -
        mvfderiv I φ x (V x) / (1 + g.inner x (V x) (V x)) *
          (g.inner x (V x) z + g.inner x (V x) (V x) * g.inner x (V x) z)
      = mvfderiv I φ x z + mvfderiv I φ x (V x) * g.inner x (V x) z -
          (mvfderiv I φ x (V x) / (1 + g.inner x (V x) (V x)) *
            (1 + g.inner x (V x) (V x))) * g.inner x (V x) z := by ring
    _ = mvfderiv I φ x z := by rw [div_mul_cancel₀ _ hpos]; ring

end FiniteDimensionalOperators

section MvfderivSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smoothness of the differential `x ↦ mvfderiv I φ x` as a section of the cotangent `Hom` bundle
for a smooth function `φ : M → ℝ`, obtained via `g.flat (g.mgradient φ)`. -/
theorem contMDiff_mvfderiv_section
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (mvfderiv I φ x)) :=
  (g.contMDiff_flat (g.contMDiff_mgradient hφ)).congr fun x ↦ by rw [g.flat_mgradient]

end MvfderivSection

/-! ### 3. Torse-Forming Vector Field Hierarchy and Structural Calculus -/

section TorseForming

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Defs

variable (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- `V` is **torse-forming** on `(M, g)` with conformal scalar `f` and generating one-form `θ` if
`V`, `f`, and `θ` are `C^∞` and `∇_u V(x) = f(x) • u + θ_x(u) • V_x` for all `x` and `u`. -/
def IsTorseFormingWith (f : M → ℝ) (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (V : Π x : M, TangentSpace I x) : Prop :=
  CMDiff ∞ (T% V) ∧ ContMDiff I 𝓘(ℝ) ∞ f ∧
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (θ x)) ∧
    ∀ (x : M) (u : TangentSpace I x), g.leviCivitaConnection V x u = f x • u + θ x u • V x

/-- `V` is **torse-forming** on `(M, g)` if it is torse-forming for some `(f, θ)`. -/
def IsTorseForming (V : Π x : M, TangentSpace I x) : Prop := ∃ f θ, g.IsTorseFormingWith f θ V

/-- `V` is **proper torse-forming** with `(f, θ)` on `(M, g)` if it is torse-forming with `(f, θ)`,
`f ≠ 0`, and `θ` is nowhere zero on a dense open subset `U ⊆ M`. -/
def IsProperTorseFormingWith (f : M → ℝ) (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (V : Π x : M, TangentSpace I x) : Prop :=
  g.IsTorseFormingWith f θ V ∧ f ≠ 0 ∧ ∃ U : Set M, IsOpen U ∧ Dense U ∧ ∀ x ∈ U, θ x ≠ 0

/-- `V` is **proper torse-forming** on `(M, g)` if it is proper torse-forming for some `(f, θ)`. -/
def IsProperTorseForming (V : Π x : M, TangentSpace I x) : Prop :=
  ∃ f θ, g.IsProperTorseFormingWith f θ V

/-- `V` is **torqued** with `(f, θ)` on `(M, g)` if it is torse-forming with `(f, θ)` and
`θ_x(V_x) = 0` everywhere on `M`. -/
def IsTorquedWith (f : M → ℝ) (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (V : Π x : M, TangentSpace I x) : Prop :=
  g.IsTorseFormingWith f θ V ∧ ∀ x : M, θ x (V x) = 0

/-- `V` is **torqued** on `(M, g)` if it is torqued for some `(f, θ)`. -/
def IsTorqued (V : Π x : M, TangentSpace I x) : Prop := ∃ f θ, g.IsTorquedWith f θ V

/-- `V` is **concircular** with factor `f` on `(M, g)` if it is torse-forming with `(f, 0)`. -/
def IsConcircularWith (f : M → ℝ) (V : Π x : M, TangentSpace I x) : Prop :=
  g.IsTorseFormingWith f 0 V

/-- `V` is **concircular** on `(M, g)` if it is concircular for some factor `f`. -/
def IsConcircular (V : Π x : M, TangentSpace I x) : Prop := ∃ f, g.IsConcircularWith f V

/-- `V` is **concurrent** on `(M, g)` if it is torse-forming with `(1, 0)`, i.e., `∇_u V = u`. -/
def IsConcurrent (V : Π x : M, TangentSpace I x) : Prop := g.IsTorseFormingWith (fun _ ↦ 1) 0 V

/-- `V` is **recurrent** with `θ` on `(M, g)` if it is torse-forming with `(0, θ)` and `θ ≠ 0`. -/
def IsRecurrentWith (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (V : Π x : M, TangentSpace I x) : Prop :=
  g.IsTorseFormingWith 0 θ V ∧ θ ≠ 0

/-- `V` is **recurrent** on `(M, g)` if it is recurrent for some nonzero one-form `θ`. -/
def IsRecurrent (V : Π x : M, TangentSpace I x) : Prop := ∃ θ, g.IsRecurrentWith θ V

/-- `V` is a **geodesic vector field** on `(M, g)` if `V` is `C^∞` and `∇_{V_x} V(x) = 0`. -/
def IsGeodesicVectorField (V : Π x : M, TangentSpace I x) : Prop :=
  CMDiff ∞ (T% V) ∧ ∀ x : M, g.leviCivitaConnection V x (V x) = 0

/-- `V` is a **parallel vector field** on `(M, g)` if it is torse-forming with `(0, 0)`. -/
def IsParallelVectorField (V : Π x : M, TangentSpace I x) : Prop := g.IsTorseFormingWith 0 0 V

/-- Propositional unfolding of `IsTorseFormingWith`. -/
theorem isTorseFormingWith_def (f : M → ℝ) (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (V : Π x : M, TangentSpace I x) :
    g.IsTorseFormingWith f θ V =
      (CMDiff ∞ (T% V) ∧ ContMDiff I 𝓘(ℝ) ∞ f ∧
        ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (θ x)) ∧
        ∀ (x : M) (u : TangentSpace I x),
          g.leviCivitaConnection V x u = f x • u + θ x u • V x) := by rfl

/-- Characterization of `IsTorseFormingWith`. -/
@[simp, grind =]
theorem isTorseFormingWith_iff (f : M → ℝ) (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (V : Π x : M, TangentSpace I x) :
    g.IsTorseFormingWith f θ V ↔
      CMDiff ∞ (T% V) ∧ ContMDiff I 𝓘(ℝ) ∞ f ∧
        ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (θ x)) ∧
        ∀ (x : M) (u : TangentSpace I x),
          g.leviCivitaConnection V x u = f x • u + θ x u • V x := by rfl

/-- Propositional unfolding of `IsTorseForming`. -/
theorem isTorseForming_def (V : Π x : M, TangentSpace I x) :
    g.IsTorseForming V = ∃ f θ, g.IsTorseFormingWith f θ V := by rfl

/-- Characterization of `IsTorseForming`. -/
@[simp, grind =]
theorem isTorseForming_iff (V : Π x : M, TangentSpace I x) :
    g.IsTorseForming V ↔ ∃ f θ, g.IsTorseFormingWith f θ V := by rfl

/-- Propositional unfolding of `IsProperTorseFormingWith`. -/
theorem isProperTorseFormingWith_def (f : M → ℝ) (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (V : Π x : M, TangentSpace I x) :
    g.IsProperTorseFormingWith f θ V =
      (g.IsTorseFormingWith f θ V ∧ f ≠ 0 ∧ ∃ U : Set M, IsOpen U ∧ Dense U ∧ ∀ x ∈ U, θ x ≠ 0) :=
  by rfl

/-- Characterization of `IsProperTorseFormingWith`. -/
@[simp, grind =]
theorem isProperTorseFormingWith_iff (f : M → ℝ) (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (V : Π x : M, TangentSpace I x) :
    g.IsProperTorseFormingWith f θ V ↔
      g.IsTorseFormingWith f θ V ∧ f ≠ 0 ∧ ∃ U : Set M, IsOpen U ∧ Dense U ∧ ∀ x ∈ U, θ x ≠ 0 :=
  by rfl

/-- Propositional unfolding of `IsProperTorseForming`. -/
theorem isProperTorseForming_def (V : Π x : M, TangentSpace I x) :
    g.IsProperTorseForming V = ∃ f θ, g.IsProperTorseFormingWith f θ V := by rfl

/-- Characterization of `IsProperTorseForming`. -/
@[simp, grind =]
theorem isProperTorseForming_iff (V : Π x : M, TangentSpace I x) :
    g.IsProperTorseForming V ↔ ∃ f θ, g.IsProperTorseFormingWith f θ V := by rfl

/-- Propositional unfolding of `IsTorquedWith`. -/
theorem isTorquedWith_def (f : M → ℝ) (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (V : Π x : M, TangentSpace I x) :
    g.IsTorquedWith f θ V = (g.IsTorseFormingWith f θ V ∧ ∀ x : M, θ x (V x) = 0) := by rfl

/-- Characterization of `IsTorquedWith`. -/
@[simp, grind =]
theorem isTorquedWith_iff (f : M → ℝ) (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (V : Π x : M, TangentSpace I x) :
    g.IsTorquedWith f θ V ↔ g.IsTorseFormingWith f θ V ∧ ∀ x : M, θ x (V x) = 0 := by rfl

/-- Propositional unfolding of `IsTorqued`. -/
theorem isTorqued_def (V : Π x : M, TangentSpace I x) :
    g.IsTorqued V = ∃ f θ, g.IsTorquedWith f θ V := by rfl

/-- Characterization of `IsTorqued`. -/
@[simp, grind =]
theorem isTorqued_iff (V : Π x : M, TangentSpace I x) :
    g.IsTorqued V ↔ ∃ f θ, g.IsTorquedWith f θ V := by rfl

/-- Propositional unfolding of `IsConcircularWith`. -/
theorem isConcircularWith_def (f : M → ℝ) (V : Π x : M, TangentSpace I x) :
    g.IsConcircularWith f V = g.IsTorseFormingWith f 0 V := by rfl

/-- Characterization of `IsConcircularWith`. -/
@[simp, grind =]
theorem isConcircularWith_iff (f : M → ℝ) (V : Π x : M, TangentSpace I x) :
    g.IsConcircularWith f V ↔
      CMDiff ∞ (T% V) ∧ ContMDiff I 𝓘(ℝ) ∞ f ∧
        ∀ (x : M) (u : TangentSpace I x), g.leviCivitaConnection V x u = f x • u := by
  simp [IsConcircularWith, contMDiff_zero_oneForm]

/-- Propositional unfolding of `IsConcircular`. -/
theorem isConcircular_def (V : Π x : M, TangentSpace I x) :
    g.IsConcircular V = ∃ f, g.IsConcircularWith f V := by rfl

/-- Characterization of `IsConcircular`. -/
@[simp, grind =]
theorem isConcircular_iff (V : Π x : M, TangentSpace I x) :
    g.IsConcircular V ↔ ∃ f, g.IsConcircularWith f V := by rfl

/-- Propositional unfolding of `IsConcurrent`. -/
theorem isConcurrent_def (V : Π x : M, TangentSpace I x) :
    g.IsConcurrent V = g.IsTorseFormingWith (fun _ ↦ 1) 0 V := by rfl

/-- Characterization of `IsConcurrent`. -/
@[simp, grind =]
theorem isConcurrent_iff (V : Π x : M, TangentSpace I x) :
    g.IsConcurrent V ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u : TangentSpace I x), g.leviCivitaConnection V x u = u := by
  simp [IsConcurrent, contMDiff_const, contMDiff_zero_oneForm]

/-- Propositional unfolding of `IsRecurrentWith`. -/
theorem isRecurrentWith_def (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (V : Π x : M, TangentSpace I x) :
    g.IsRecurrentWith θ V = (g.IsTorseFormingWith 0 θ V ∧ θ ≠ 0) := by rfl

/-- Characterization of `IsRecurrentWith`. -/
@[simp, grind =]
theorem isRecurrentWith_iff (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (V : Π x : M, TangentSpace I x) :
    g.IsRecurrentWith θ V ↔
      CMDiff ∞ (T% V) ∧
        ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (θ x)) ∧
        (∀ (x : M) (u : TangentSpace I x), g.leviCivitaConnection V x u = θ x u • V x) ∧
        θ ≠ 0 := by
  have h0 : ContMDiff I 𝓘(ℝ) ∞ (0 : M → ℝ) := contMDiff_const
  simp [IsRecurrentWith, h0, and_assoc]

/-- Propositional unfolding of `IsRecurrent`. -/
theorem isRecurrent_def (V : Π x : M, TangentSpace I x) :
    g.IsRecurrent V = ∃ θ, g.IsRecurrentWith θ V := by rfl

/-- Characterization of `IsRecurrent`. -/
@[simp, grind =]
theorem isRecurrent_iff (V : Π x : M, TangentSpace I x) :
    g.IsRecurrent V ↔ ∃ θ, g.IsRecurrentWith θ V := by rfl

/-- Propositional unfolding of `IsGeodesicVectorField`. -/
theorem isGeodesicVectorField_def (V : Π x : M, TangentSpace I x) :
    g.IsGeodesicVectorField V =
      (CMDiff ∞ (T% V) ∧ ∀ x : M, g.leviCivitaConnection V x (V x) = 0) := by rfl

/-- Characterization of `IsGeodesicVectorField`. -/
@[simp, grind =]
theorem isGeodesicVectorField_iff (V : Π x : M, TangentSpace I x) :
    g.IsGeodesicVectorField V ↔
      CMDiff ∞ (T% V) ∧ ∀ x : M, g.leviCivitaConnection V x (V x) = 0 := by rfl

/-- Propositional unfolding of `IsParallelVectorField`. -/
theorem isParallelVectorField_def (V : Π x : M, TangentSpace I x) :
    g.IsParallelVectorField V = g.IsTorseFormingWith 0 0 V := by rfl

/-- Characterization of `IsParallelVectorField`. -/
@[simp, grind =]
theorem isParallelVectorField_iff (V : Π x : M, TangentSpace I x) :
    g.IsParallelVectorField V ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u : TangentSpace I x), g.leviCivitaConnection V x u = 0 := by
  have h0 : ContMDiff I 𝓘(ℝ) ∞ (0 : M → ℝ) := contMDiff_const
  simp [IsParallelVectorField, h0, contMDiff_zero_oneForm]

end Defs

section ProjectionsAndHierarchy

variable {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {f f₁ f₂ : M → ℝ} {θ θ₁ θ₂ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
  {V V₁ V₂ : Π x : M, TangentSpace I x}

/-- Smoothness of `V` from `IsTorseFormingWith`. -/
theorem IsTorseFormingWith.contMDiff (h : g.IsTorseFormingWith f θ V) : CMDiff ∞ (T% V) := h.1

/-- Differentiability of `V` from `IsTorseFormingWith`. -/
theorem IsTorseFormingWith.mdifferentiable (h : g.IsTorseFormingWith f θ V) : MDiff (T% V) :=
  h.contMDiff.mdifferentiable (by simp)

/-- Pointwise differentiability of `V` at `x` from `IsTorseFormingWith`. -/
theorem IsTorseFormingWith.mdifferentiableAt (h : g.IsTorseFormingWith f θ V) (x : M) :
    MDiffAt (T% V) x := h.mdifferentiable x

/-- Smoothness of the conformal scalar `f` from `IsTorseFormingWith`. -/
theorem IsTorseFormingWith.contMDiff_scalar (h : g.IsTorseFormingWith f θ V) :
    ContMDiff I 𝓘(ℝ) ∞ f := h.2.1

/-- Smoothness of the generating form `θ` from `IsTorseFormingWith`. -/
theorem IsTorseFormingWith.contMDiff_form (h : g.IsTorseFormingWith f θ V) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (θ x)) :=
  h.2.2.1

/-- Covariant derivative equation `∇_u V(x) = f(x) • u + θ_x(u) • V_x` from `IsTorseFormingWith`. -/
theorem IsTorseFormingWith.leviCivitaConnection_eq (h : g.IsTorseFormingWith f θ V)
    (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection V x u = f x • u + θ x u • V x := h.2.2.2 x u

/-- Every `IsTorseFormingWith f θ V` vector field satisfies `IsTorseForming V`. -/
theorem IsTorseFormingWith.isTorseForming (h : g.IsTorseFormingWith f θ V) :
    g.IsTorseForming V := ⟨f, θ, h⟩

/-- Pointwise congruence of `IsTorseFormingWith` in `(f, θ, V)`. -/
theorem IsTorseFormingWith.congr (h : g.IsTorseFormingWith f₁ θ₁ V₁)
    (hf : ∀ x, f₁ x = f₂ x) (hθ : ∀ x u, θ₁ x u = θ₂ x u) (hV : ∀ x, V₁ x = V₂ x) :
    g.IsTorseFormingWith f₂ θ₂ V₂ := by
  rwa [← funext hf, ← funext fun x ↦ ContinuousLinearMap.ext (hθ x), ← funext hV]

/-- Equivalence congruence of `IsTorseFormingWith` in `(f, θ)`. -/
theorem isTorseFormingWith_congr_scalar_form
    (hf : ∀ x, f₁ x = f₂ x) (hθ : ∀ x u, θ₁ x u = θ₂ x u) :
    g.IsTorseFormingWith f₁ θ₁ V ↔ g.IsTorseFormingWith f₂ θ₂ V :=
  ⟨fun h ↦ h.congr hf hθ (fun _ ↦ rfl),
    fun h ↦ h.congr (fun x ↦ (hf x).symm) (fun x u ↦ (hθ x u).symm) (fun _ ↦ rfl)⟩

/-- Every proper torse-forming field with `(f, θ)` is torse-forming with `(f, θ)`. -/
theorem IsProperTorseFormingWith.isTorseFormingWith
    (h : g.IsProperTorseFormingWith f θ V) : g.IsTorseFormingWith f θ V := h.1

/-- Smoothness of `V` from `IsProperTorseFormingWith`. -/
theorem IsProperTorseFormingWith.contMDiff
    (h : g.IsProperTorseFormingWith f θ V) : CMDiff ∞ (T% V) := h.1.contMDiff

/-- Nonvanishing conformal scalar `f ≠ 0` from `IsProperTorseFormingWith`. -/
theorem IsProperTorseFormingWith.scalar_ne_zero
    (h : g.IsProperTorseFormingWith f θ V) : f ≠ 0 := h.2.1

/-- Dense open nonvanishing locus of `θ` from `IsProperTorseFormingWith`. -/
theorem IsProperTorseFormingWith.exists_dense_open_form_ne_zero
    (h : g.IsProperTorseFormingWith f θ V) :
    ∃ U : Set M, IsOpen U ∧ Dense U ∧ ∀ x ∈ U, θ x ≠ 0 := h.2.2

/-- Every proper torse-forming vector field is torse-forming. -/
theorem IsProperTorseForming.isTorseForming (h : g.IsProperTorseForming V) :
    g.IsTorseForming V := let ⟨f, θ, h⟩ := h; ⟨f, θ, h.isTorseFormingWith⟩

/-- Every torqued field with `(f, θ)` is torse-forming with `(f, θ)`. -/
theorem IsTorquedWith.isTorseFormingWith (h : g.IsTorquedWith f θ V) :
    g.IsTorseFormingWith f θ V := h.1

/-- Vanishing of `θ` along `V` for a torqued vector field. -/
theorem IsTorquedWith.apply_self_eq_zero (h : g.IsTorquedWith f θ V) (x : M) : θ x (V x) = 0 :=
  h.2 x

/-- Every torqued vector field is torse-forming. -/
theorem IsTorqued.isTorseForming (h : g.IsTorqued V) : g.IsTorseForming V :=
  let ⟨f, θ, h⟩ := h; ⟨f, θ, h.isTorseFormingWith⟩

/-- Every concircular field with factor `f` is torqued with `(f, 0)`. -/
theorem IsConcircularWith.isTorquedWith (h : g.IsConcircularWith f V) :
    g.IsTorquedWith f 0 V := ⟨h, fun _ ↦ rfl⟩

/-- Every concircular field with factor `f` is torse-forming with `(f, 0)`. -/
theorem IsConcircularWith.isTorseFormingWith (h : g.IsConcircularWith f V) :
    g.IsTorseFormingWith f 0 V := h

/-- Covariant derivative equation `∇_u V(x) = f(x) • u` from `IsConcircularWith`. -/
theorem IsConcircularWith.leviCivitaConnection_eq (h : g.IsConcircularWith f V)
    (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection V x u = f x • u := (isConcircularWith_iff g f V).mp h |>.2.2 x u

/-- Every concircular vector field is torqued. -/
theorem IsConcircular.isTorqued (h : g.IsConcircular V) : g.IsTorqued V :=
  let ⟨f, h⟩ := h; ⟨f, 0, h.isTorquedWith⟩

/-- Every concircular vector field is torse-forming. -/
theorem IsConcircular.isTorseForming (h : g.IsConcircular V) : g.IsTorseForming V :=
  h.isTorqued.isTorseForming

/-- Every concurrent vector field is concircular with constant factor `1`. -/
theorem IsConcurrent.isConcircularWith (h : g.IsConcurrent V) :
    g.IsConcircularWith (fun _ ↦ 1) V := h

/-- Every concurrent vector field is concircular. -/
theorem IsConcurrent.isConcircular (h : g.IsConcurrent V) : g.IsConcircular V := ⟨fun _ ↦ 1, h⟩

/-- Every concurrent vector field is torqued. -/
theorem IsConcurrent.isTorqued (h : g.IsConcurrent V) : g.IsTorqued V := h.isConcircular.isTorqued

/-- Every concurrent vector field is torse-forming. -/
theorem IsConcurrent.isTorseForming (h : g.IsConcurrent V) : g.IsTorseForming V :=
  h.isConcircular.isTorseForming

/-- Every recurrent field with `θ` is torse-forming with `(0, θ)`. -/
theorem IsRecurrentWith.isTorseFormingWith (h : g.IsRecurrentWith θ V) :
    g.IsTorseFormingWith 0 θ V := h.1

/-- Nonvanishing generating form `θ ≠ 0` from `IsRecurrentWith`. -/
theorem IsRecurrentWith.form_ne_zero (h : g.IsRecurrentWith θ V) : θ ≠ 0 := h.2

/-- Covariant derivative equation `∇_u V(x) = θ_x(u) • V_x` from `IsRecurrentWith`. -/
theorem IsRecurrentWith.leviCivitaConnection_eq (h : g.IsRecurrentWith θ V)
    (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection V x u = θ x u • V x :=
  (isRecurrentWith_iff g θ V).mp h |>.2.2.1 x u

/-- Every recurrent vector field is torse-forming. -/
theorem IsRecurrent.isTorseForming (h : g.IsRecurrent V) : g.IsTorseForming V :=
  let ⟨θ, h⟩ := h; ⟨0, θ, h.isTorseFormingWith⟩

/-- Every parallel vector field is concircular with factor `0`. -/
theorem IsParallelVectorField.isConcircularWith (h : g.IsParallelVectorField V) :
    g.IsConcircularWith 0 V := h

/-- Every parallel vector field is concircular. -/
theorem IsParallelVectorField.isConcircular (h : g.IsParallelVectorField V) :
    g.IsConcircular V := ⟨0, h⟩

/-- Every parallel vector field is torqued. -/
theorem IsParallelVectorField.isTorqued (h : g.IsParallelVectorField V) : g.IsTorqued V :=
  h.isConcircular.isTorqued

/-- Every parallel vector field is torse-forming. -/
theorem IsParallelVectorField.isTorseForming (h : g.IsParallelVectorField V) :
    g.IsTorseForming V := h.isConcircular.isTorseForming

/-- Every parallel vector field is a geodesic vector field (`∇_V V = 0`). -/
theorem IsParallelVectorField.isGeodesicVectorField (h : g.IsParallelVectorField V) :
    g.IsGeodesicVectorField V :=
  let ⟨hV, h0⟩ := (isParallelVectorField_iff g V).mp h; ⟨hV, fun x ↦ h0 x (V x)⟩

/-! #### Uniqueness of `(f, θ)` in Dimension `n ≥ 2` and Hierarchy Disjointness -/

/-- Pointwise uniqueness of the conformal scalar and generating form at `x` where `V x ≠ 0` when
`2 ≤ dim E`. -/
theorem torseForming_scalar_form_unique_at
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hn : 2 ≤ Module.finrank ℝ E) {V : Π x : M, TangentSpace I x} {x : M} (hVx : V x ≠ 0)
    {a₁ a₂ : ℝ} {α₁ α₂ : TangentSpace I x →L[ℝ] ℝ}
    (heq : ∀ u : TangentSpace I x, a₁ • u + α₁ u • V x = a₂ • u + α₂ u • V x) :
    a₁ = a₂ ∧ α₁ = α₂ := by
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := g.exists_mem_orthogonalDistribution_ne_zero V hn x
  have hu₀_orth : g.inner x (V x) u₀ = 0 := (g.mem_orthogonalDistribution_iff).mp hu₀_mem
  have hu₀_pos : 0 < g.inner x u₀ u₀ := g.pos x u₀ hu₀_ne
  have ha : a₁ = a₂ := by
    have hpair := congrArg (fun w ↦ g.inner x w u₀) (heq u₀)
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hu₀_orth, mul_zero,
      add_zero] at hpair
    exact mul_right_cancel₀ hu₀_pos.ne' hpair
  refine ⟨ha, ContinuousLinearMap.ext fun u ↦ ?_⟩
  have hu := heq u; rw [ha] at hu
  have hsub : (α₁ u - α₂ u) • V x = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel hu
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hVx)

/-- On a Riemannian manifold of dimension at least `2`, the conformal scalar `f` and generating
one-form `θ` of any nowhere-vanishing torse-forming vector field `V` are uniquely determined. -/
theorem IsTorseFormingWith.unique (hn : 2 ≤ Module.finrank ℝ E) (hV : ∀ x : M, V x ≠ 0)
    (h₁ : g.IsTorseFormingWith f₁ θ₁ V) (h₂ : g.IsTorseFormingWith f₂ θ₂ V) :
    f₁ = f₂ ∧ θ₁ = θ₂ := by
  have hp : ∀ x : M, f₁ x = f₂ x ∧ θ₁ x = θ₂ x := fun x ↦
    g.torseForming_scalar_form_unique_at hn (hV x) fun u ↦
      (h₁.leviCivitaConnection_eq x u).symm.trans (h₂.leviCivitaConnection_eq x u)
  exact ⟨funext fun x ↦ (hp x).1, funext fun x ↦ (hp x).2⟩

/-- No vector field is proper torse-forming with zero conformal scalar. -/
theorem not_isProperTorseFormingWith_zero_scalar
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ) (V : Π x : M, TangentSpace I x) :
    ¬ g.IsProperTorseFormingWith 0 θ V := fun h ↦ h.scalar_ne_zero rfl

/-- On a nonempty manifold, no vector field is proper torse-forming with zero generating form. -/
theorem not_isProperTorseFormingWith_zero_form [Nonempty M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (V : Π x : M, TangentSpace I x) :
    ¬ g.IsProperTorseFormingWith f 0 V := by
  rintro ⟨-, -, U, -, hU_dense, hU_ne⟩
  obtain ⟨x, hx⟩ := hU_dense.nonempty
  exact hU_ne x hx rfl

/-- In dimension at least `2` on a nonempty manifold, a nowhere-vanishing proper torse-forming
vector field is never concircular. -/
theorem IsProperTorseForming.not_isConcircular [Nonempty M]
    (hn : 2 ≤ Module.finrank ℝ E) (hV : ∀ x : M, V x ≠ 0)
    (hp : g.IsProperTorseForming V) : ¬ g.IsConcircular V := by
  rintro ⟨f', hc⟩; rcases hp with ⟨f, θ, hp⟩
  obtain ⟨-, rfl⟩ := hp.isTorseFormingWith.unique hn hV hc
  exact g.not_isProperTorseFormingWith_zero_form f V hp

/-- In dimension at least `2`, a nowhere-vanishing proper torse-forming vector field is never
recurrent. -/
theorem IsProperTorseForming.not_isRecurrent
    (hn : 2 ≤ Module.finrank ℝ E) (hV : ∀ x : M, V x ≠ 0)
    (hp : g.IsProperTorseForming V) : ¬ g.IsRecurrent V := by
  rintro ⟨θ', hr⟩; rcases hp with ⟨f, θ, hp⟩
  obtain ⟨rfl, -⟩ := hp.isTorseFormingWith.unique hn hV hr.isTorseFormingWith
  exact hp.scalar_ne_zero rfl

/-- In dimension at least `2`, a nowhere-vanishing proper torse-forming vector field is never
parallel. -/
theorem IsProperTorseForming.not_isParallelVectorField
    (hn : 2 ≤ Module.finrank ℝ E) (hV : ∀ x : M, V x ≠ 0)
    (hp : g.IsProperTorseForming V) : ¬ g.IsParallelVectorField V := by
  intro hpar; rcases hp with ⟨f, θ, hp⟩
  obtain ⟨rfl, -⟩ := hp.isTorseFormingWith.unique hn hV hpar
  exact hp.scalar_ne_zero rfl

/-- In dimension at least `2`, a nowhere-vanishing recurrent vector field is never concircular. -/
theorem IsRecurrent.not_isConcircular
    (hn : 2 ≤ Module.finrank ℝ E) (hV : ∀ x : M, V x ≠ 0)
    (hr : g.IsRecurrent V) : ¬ g.IsConcircular V := by
  rintro ⟨f, hc⟩; rcases hr with ⟨θ, hr⟩
  obtain ⟨-, rfl⟩ := hr.isTorseFormingWith.unique hn hV hc
  exact hr.form_ne_zero rfl

/-- In dimension at least `2`, a nowhere-vanishing recurrent vector field is never parallel. -/
theorem IsRecurrent.not_isParallelVectorField
    (hn : 2 ≤ Module.finrank ℝ E) (hV : ∀ x : M, V x ≠ 0)
    (hr : g.IsRecurrent V) : ¬ g.IsParallelVectorField V :=
  fun hpar ↦ hr.not_isConcircular hn hV hpar.isConcircular

/-- In dimension at least `2` on a nonempty manifold, a nowhere-vanishing concurrent vector field
is never parallel. -/
theorem IsConcurrent.not_isParallelVectorField [Nonempty M]
    (hn : 2 ≤ Module.finrank ℝ E) (hV : ∀ x : M, V x ≠ 0)
    (hc : g.IsConcurrent V) : ¬ g.IsParallelVectorField V := by
  intro hpar; obtain ⟨hf, -⟩ := hc.unique hn hV hpar
  obtain ⟨x⟩ := ‹Nonempty M›; exact one_ne_zero (congrFun hf x)

end ProjectionsAndHierarchy

section DualAndLogNorm

variable (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- Induced covariant derivative of the dual one-form `ω = g.flat V` of a torse-forming vector
field: `(∇_u ω)_x(w) = f(x) g_x(u, w) + θ_x(u) ω_x(w)`. -/
theorem hom_leviCivitaConnection_flat_of_isTorseFormingWith
    {f : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {V : Π x : M, TangentSpace I x}
    (h : g.IsTorseFormingWith f θ V) (x : M) (u w : TangentSpace I x) :
    (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (g.flat V)) x u w =
      f x * g.inner x u w + θ x u * g.flat V x w := by
  rw [g.hom_leviCivitaConnection_flat_apply (h.mdifferentiableAt x) u w,
    h.leviCivitaConnection_eq x u]
  simp [map_add, map_smul, smul_eq_mul]

/-- Exterior derivative of the dual one-form `ω = g.flat V` of a torse-forming vector field:
`dω_x(u, z) = θ_x(u) ω_x(z) - θ_x(z) ω_x(u)`. -/
theorem mextDeriv_flat_of_isTorseFormingWith
    {f : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {V : Π x : M, TangentSpace I x}
    (h : g.IsTorseFormingWith f θ V) (x : M) (u z : TangentSpace I x) :
    TauCeti.mextDeriv
      (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ
        (0 : Fin 1) (g.flat V y)) x ![u, z] =
      θ x u * g.flat V x z - θ x z * g.flat V x u := by
  have ht : g.leviCivitaConnection.torsion x = 0 := by simp
  rw [g.leviCivitaConnection.mextDeriv_ofSubsingleton_of_torsion_eq_zero ht
      (g.mdifferentiableAt_flat (h.mdifferentiableAt x)) u z,
    g.hom_leviCivitaConnection_flat_of_isTorseFormingWith h x u z,
    g.hom_leviCivitaConnection_flat_of_isTorseFormingWith h x z u, g.symm x z u]
  ring

/-- The metric-dual one-form `ω = g.flat V` of any concircular vector field is closed (`dω = 0`). -/
theorem isClosed_flat_of_isConcircularWith
    {f : M → ℝ} {V : Π x : M, TangentSpace I x} (h : g.IsConcircularWith f V) (x : M) :
    TauCeti.mextDeriv
      (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ
        (0 : Fin 1) (g.flat V y)) x = 0 := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, g.mextDeriv_flat_of_isTorseFormingWith h x (v 0) (v 1)]; simp

/-- Directional derivative of `g(V, V) = e^{2ρ}`: `g_x(∇_u V(x), V_x) = e^{2 ρ(x)} dρ_x(u)`. -/
theorem inner_leviCivitaConnection_self_of_flat_self_eq_exp_two_mul
    {ρ : M → ℝ} {V : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (x : M) (u : TangentSpace I x) :
    g.inner x (g.leviCivitaConnection V x u) (V x) =
      Real.exp (2 * ρ x) * mvfderiv I ρ x u := by
  have hρ_diff : MDiffAt ρ x :=
    ((g.contMDiff_of_flat_self_eq_exp_two_mul hV hρ) x).mdifferentiableAt (by simp)
  have hU : MDiffAt (T% (FiberBundle.extend E u : Π y : M, TangentSpace I y)) x :=
    FiberBundle.mdifferentiableAt_extend I E u
  have hVx : MDiffAt (T% V) x := hV.mdifferentiable (by simp) x
  have hm := g.mvfderiv_inner_eq_leviCivitaConnection hU hVx hVx
  simp only [FiberBundle.extend_apply_self] at hm
  rw [g.symm x (V x) (g.leviCivitaConnection V x u), ← two_mul] at hm
  have hfun : (fun y ↦ g.inner y (V y) (V y)) = (fun t : ℝ ↦ Real.exp (2 * t)) ∘ ρ := funext hρ
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (2 * Real.exp (2 * ρ x)) (ρ x) := by
    simpa [mul_comm] using ((hasDerivAt_id (ρ x)).const_mul 2).exp
  have hgrad := g.mgradient_comp_hasDerivAt hderiv hρ_diff
  have hd : mvfderiv I (fun y ↦ g.inner y (V y) (V y)) x u =
      2 * Real.exp (2 * ρ x) * mvfderiv I ρ x u := by
    rw [hfun, ← g.inner_mgradient, hgrad, map_smul, smul_apply, smul_eq_mul, g.inner_mgradient,
      mul_assoc]
  linarith

/-- Generating-form formula evaluated at `u`: for any torse-forming `V` with `(f, θ)` satisfying
`ω(V) = e^{2ρ}`, `θ_x(u) = dρ_x(u) - f(x) e^{-2 ρ(x)} ω_x(u)`. -/
theorem generatingForm_apply_of_isTorseFormingWith
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {V : Π x : M, TangentSpace I x}
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (x : M) (u : TangentSpace I x) :
    θ x u = mvfderiv I ρ x u - f x * Real.exp (-2 * ρ x) * g.flat V x u := by
  have h₁ := g.inner_leviCivitaConnection_self_of_flat_self_eq_exp_two_mul h.contMDiff hρ x u
  rw [h.leviCivitaConnection_eq x u] at h₁
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul] at h₁
  rw [g.symm x u (V x), show g.inner x (V x) (V x) = Real.exp (2 * ρ x) from hρ x] at h₁
  have hexp : Real.exp (2 * ρ x) * Real.exp (-2 * ρ x) = 1 := by
    rw [← Real.exp_add, show 2 * ρ x + -2 * ρ x = 0 by ring, Real.exp_zero]
  calc θ x u
      = (θ x u * Real.exp (2 * ρ x)) * Real.exp (-2 * ρ x) := by rw [mul_assoc, hexp, mul_one]
    _ = (Real.exp (2 * ρ x) * mvfderiv I ρ x u - f x * g.flat V x u) * Real.exp (-2 * ρ x) := by
          congr 1; rw [flat_apply]; linarith
    _ = mvfderiv I ρ x u * (Real.exp (2 * ρ x) * Real.exp (-2 * ρ x)) -
          f x * Real.exp (-2 * ρ x) * g.flat V x u := by ring
    _ = mvfderiv I ρ x u - f x * Real.exp (-2 * ρ x) * g.flat V x u := by rw [hexp, mul_one]

/-- Generating-form identity in continuous-linear-map form:
`θ_x = dρ_x - (f(x) e^{-2 ρ(x)}) • ω_x`. -/
theorem generatingForm_eq_of_isTorseFormingWith
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {V : Π x : M, TangentSpace I x}
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x)) (x : M) :
    θ x = mvfderiv I ρ x - (f x * Real.exp (-2 * ρ x)) • g.flat V x := by
  ext u
  simpa [sub_apply, smul_apply, smul_eq_mul] using
    g.generatingForm_apply_of_isTorseFormingWith h hρ x u

/-- Torqued characterization under `ω(V) = e^{2ρ}`: a torse-forming vector field `V` with `(f, θ)`
is torqued with `(f, θ)` if and only if `f(x) = dρ_x(V_x)` for every `x : M`. -/
theorem isTorquedWith_iff_eq_mvfderiv
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {V : Π x : M, TangentSpace I x}
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x)) :
    g.IsTorquedWith f θ V ↔ ∀ x : M, f x = mvfderiv I ρ x (V x) := by
  rw [isTorquedWith_iff, and_iff_right h]
  refine forall_congr' fun x ↦ ?_
  rw [g.generatingForm_apply_of_isTorseFormingWith h hρ x (V x), hρ x, mul_assoc,
    ← Real.exp_add, show -2 * ρ x + 2 * ρ x = 0 by ring, Real.exp_zero, mul_one,
    sub_eq_zero, eq_comm]

end DualAndLogNorm

end TorseForming

/-! ### 4. Euclidean Model-Space Benchmarks and One-Dimensional Non-Uniqueness -/

section EuclideanBenchmarks

private theorem leviCivitaConnection_vectorSpace_apply
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {V : Π x : F, TangentSpace 𝓘(ℝ, F) x} {x : F}
    (hV : DifferentiableAt ℝ V x) (u : TangentSpace 𝓘(ℝ, F) x) :
    ((riemannianMetricVectorSpace F).ofLE le_top).leviCivitaConnection V x u =
      (tangentSpaceCastModel 𝓘(ℝ, F) x).symm
        (fderiv ℝ V x (tangentSpaceCastModel 𝓘(ℝ, F) x u)) := by
  set g₀ := (riemannianMetricVectorSpace F).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)
  apply (tangentSpaceCastModel 𝓘(ℝ, F) x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, leviCivitaConnection_def]
  let _ : RiemannianBundle (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y) := ⟨g₀.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y) :=
    Bundle.instIsContMDiffRiemannianBundle g₀
  have hinner : ∀ (y : F) (v w : TangentSpace 𝓘(ℝ, F) y), Inner.inner ℝ v w =
      (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ) (tangentSpaceCastModel 𝓘(ℝ, F) y v)
        (tangentSpaceCastModel 𝓘(ℝ, F) y w) := by
    intro y v w; rw [g₀.inner_riemannianBundle y v w, ofLE_inner]; rfl
  have h := TauCeti.Manifold.leviCivitaConnection_model_space_eq_fderiv_add
    (F := F) (g := fun _ : F ↦ innerSL ℝ) hinner
    hV (tangentSpaceCastModel 𝓘(ℝ, F) x u) 0 (fun _ ↦ by simp)
  simpa only [add_zero, ContinuousLinearEquiv.symm_apply_apply] using h

/-- On any finite-dimensional real inner-product space `F` with its flat Euclidean metric, the
position vector field `x ↦ x` is concurrent (`∇_u V = u`). -/
theorem isConcurrent_euclideanId
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    ((riemannianMetricVectorSpace F).ofLE le_top).IsConcurrent
      (fun x : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) x).symm x) := by
  rw [isConcurrent_iff]
  refine ⟨contMDiff_vectorSpace_iff_contDiff.mpr contDiff_id, fun x u ↦ ?_⟩
  have hV : DifferentiableAt ℝ (fun y : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm y) x :=
    differentiableAt_id
  rw [leviCivitaConnection_vectorSpace_apply hV u]
  have hf : fderiv ℝ (fun y : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm y) x =
      ContinuousLinearMap.id ℝ F := fderiv_fun_id
  rw [hf, ContinuousLinearMap.id_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- On any finite-dimensional real inner-product space `F` with its flat Euclidean metric, every
constant vector field `x ↦ v₀` is parallel (`∇_u V = 0`). -/
theorem isParallelVectorField_euclideanConst
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (v₀ : F) :
    ((riemannianMetricVectorSpace F).ofLE le_top).IsParallelVectorField
      (fun x : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) x).symm v₀) := by
  rw [isParallelVectorField_iff]
  refine ⟨contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const, fun x u ↦ ?_⟩
  have hV : DifferentiableAt ℝ (fun y : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm v₀) x :=
    differentiableAt_const v₀
  rw [leviCivitaConnection_vectorSpace_apply hV u]
  have hf : fderiv ℝ (fun y : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm v₀) x = 0 :=
    fderiv_const_apply v₀
  simp [hf]

/-- On any finite-dimensional real inner-product space `F` with its flat Euclidean metric, for any
nonzero linear functional `α : F →L[ℝ] ℝ` and vector `v₀ : F`, the exponential vector field
`V(x) = e^{α(x)} v₀` is recurrent with generating form `dα`. -/
theorem isRecurrentWith_euclideanExp
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (v₀ : F) {α : F →L[ℝ] ℝ} (hα : α ≠ 0) :
    ((riemannianMetricVectorSpace F).ofLE le_top).IsRecurrentWith
      (fun x : F ↦ mvfderiv 𝓘(ℝ, F) α x)
      (fun x : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) x).symm (Real.exp (α x) • v₀)) := by
  set g₀ := (riemannianMetricVectorSpace F).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)
  rw [isRecurrentWith_iff]
  refine ⟨contMDiff_vectorSpace_iff_contDiff.mpr
      ((Real.contDiff_exp.comp α.contDiff).smul contDiff_const),
    g₀.contMDiff_mvfderiv_section α.contDiff.contMDiff, ?_, ?_⟩
  · intro x u
    have hdiff : HasFDerivAt (fun y : F ↦ Real.exp (α y) • v₀)
        ((Real.exp (α x) • α).smulRight v₀) x := by
      simpa using (α.hasFDerivAt.exp).smul_const (𝕜 := ℝ) v₀
    have hVdiff : DifferentiableAt ℝ
        (fun y : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm (Real.exp (α y) • v₀)) x :=
      hdiff.differentiableAt
    rw [leviCivitaConnection_vectorSpace_apply hVdiff u]
    have hf : fderiv ℝ
        (fun y : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm (Real.exp (α y) • v₀)) x =
        (Real.exp (α x) • α).smulRight v₀ := hdiff.fderiv
    have hcast : NormedSpace.fromTangentSpace (𝕜 := ℝ) x u = tangentSpaceCastModel 𝓘(ℝ, F) x u :=
      rfl
    rw [hf, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      hcast, α.fderiv, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      ← map_smul, smul_smul, mul_comm (Real.exp (α x))]
  · intro h0; apply hα; ext w
    have hw := congrArg (fun θ : Π x : F, TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ ↦
      θ 0 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) 0).symm w)) h0
    simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, α.fderiv, Pi.zero_apply, zero_apply] at hw
    exact hw

/-- Concrete nowhere-vanishing recurrent benchmark on `EuclideanSpace ℝ (Fin (d + 1))`:
`V(x) = e^{x_0} e_0` is recurrent under the flat Euclidean metric. -/
theorem isRecurrent_euclideanExp (d : ℕ) :
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin (d + 1)))).ofLE le_top).IsRecurrent
      (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) x).symm
          (Real.exp (x 0) • EuclideanSpace.single 0 1)) := by
  have hproj : (EuclideanSpace.proj (0 : Fin (d + 1)) :
      EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ ↦
      L (EuclideanSpace.single 0 1)) h0
    simp at h1
  exact ⟨_, isRecurrentWith_euclideanExp (EuclideanSpace.single 0 1) hproj⟩

/-- **One-dimensional non-uniqueness (sharpness of `2 ≤ dim E`).** On `(ℝ, dx²)`, the
nowhere-vanishing smooth vector field `V(x) = e^x ∂_x` is simultaneously concircular with
`(f₁, θ₁) = (exp, 0)` and recurrent with `(f₂, θ₂) = (0, dx)`, showing that uniqueness of `(f, θ)`
and disjointness between concircular and recurrent fields both fail in dimension `1`. -/
theorem exists_torseForming_nonunique_real :
    let g₀ := (riemannianMetricVectorSpace ℝ).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)
    ∃ (V : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x) (f₁ f₂ : ℝ → ℝ)
      (θ₁ θ₂ : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ),
      (∀ x : ℝ, V x ≠ 0) ∧ g₀.IsConcircularWith f₁ V ∧ g₀.IsRecurrentWith θ₂ V ∧
        g₀.IsTorseFormingWith f₁ θ₁ V ∧ g₀.IsTorseFormingWith f₂ θ₂ V ∧ f₁ ≠ f₂ ∧ θ₁ ≠ θ₂ := by
  let g₀ := (riemannianMetricVectorSpace ℝ).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)
  let V : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x :=
    fun x ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).symm (Real.exp x)
  let f₁ : ℝ → ℝ := Real.exp
  let f₂ : ℝ → ℝ := 0
  let θ₁ : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ := 0
  let θ₂ : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ :=
    fun x ↦ mvfderiv 𝓘(ℝ, ℝ) (ContinuousLinearMap.id ℝ ℝ) x
  have hV_ne : ∀ x : ℝ, V x ≠ 0 := fun x h0 ↦ by
    have h1 := congrArg (tangentSpaceCastModel 𝓘(ℝ, ℝ) x) h0
    exact (Real.exp_pos x).ne'
      (by simpa only [V, ContinuousLinearEquiv.apply_symm_apply, map_zero] using h1)
  have hrec : g₀.IsRecurrentWith θ₂ V := by
    simpa [g₀, V, θ₂, smul_eq_mul, mul_one] using
      isRecurrentWith_euclideanExp (F := ℝ) (1 : ℝ) (α := ContinuousLinearMap.id ℝ ℝ)
        (fun h0 ↦ by have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h0; simp at h1)
  have hconc : g₀.IsConcircularWith f₁ V := by
    rw [isConcircularWith_iff]
    refine ⟨hrec.isTorseFormingWith.contMDiff, Real.contDiff_exp.contMDiff, fun x u ↦ ?_⟩
    rw [hrec.leviCivitaConnection_eq x u]
    have hθ : θ₂ x u = tangentSpaceCastModel 𝓘(ℝ, ℝ) x u := by
      have hcast : NormedSpace.fromTangentSpace (𝕜 := ℝ) x u = tangentSpaceCastModel 𝓘(ℝ, ℝ) x u :=
        rfl
      simp only [θ₂, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, hcast, (ContinuousLinearMap.id ℝ ℝ).fderiv,
        ContinuousLinearMap.id_apply]
    rw [hθ]
    apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).injective
    rw [map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul]
    exact mul_comm _ _
  have hf_ne : f₁ ≠ f₂ := fun h ↦ by have h0 := congrFun h 0; simp [f₁, f₂] at h0
  exact ⟨V, f₁, f₂, θ₁, θ₂, hV_ne, hconc, hrec, hconc, hrec.isTorseFormingWith, hf_ne,
    hrec.form_ne_zero.symm⟩

end EuclideanBenchmarks

end Bundle.ContMDiffRiemannianMetric
