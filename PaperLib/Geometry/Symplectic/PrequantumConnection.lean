module

public import PaperLib.Geometry.Symplectic.BiLagrangian
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Topology.Algebra.Module.ComplexSmulI

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Symplectic.Lagrangian.Constructions

/-!
# Prequantum Connections, Real Polarizations, and Leafwise Flatness

Under standard Lean axioms, this module develops complexified tangent distributions, real
polarizations, prequantum connections on complex Hermitian vector bundles, polarized sections,
and the gauge-shift characterization of leafwise flatness:

1. **Complexified distributions and real polarizations**:
   `SymplecticGeometry.complexifyDistribution` extends real tangent distributions by scalars to
   `ℂ ⊗[ℝ] TangentSpace I x`, preserving inclusions, complements, and dimension.
   `SymplecticGeometry.IsRealPolarization` packages Lagrangian foliations as real polarizations,
   proving splitting of the complexified tangent bundle for bi-Lagrangian pairs, half-dimension of
   the complexified leaves, and isotropic vanishing of the complexified symplectic form.
2. **Complex, Hermitian, and prequantum connections; polarized sections**:
   `SymplecticGeometry.IsComplexCovariantDerivative`,
   `SymplecticGeometry.IsHermitianCompatible`, `SymplecticGeometry.IsPrequantumConnection`,
   `SymplecticGeometry.IsLeafwiseFlatAlong`, and the `ℂ`-submodule
   `SymplecticGeometry.polarizedSections` of sections covariantly constant along a distribution.
3. **Hermitian gauge shifts and leafwise flatness**:
   `SymplecticGeometry.hermitianGaugeOneForm` and `SymplecticGeometry.hermitianGaugeConnection`
   shift a complex covariant derivative by `i c β`, preserving complex linearity and Hermitian
   compatibility, shifting curvature by `i c dβ`
   (`SymplecticGeometry.curvatureOperator_hermitianGaugeConnection`), and characterizing leafwise
   flatness along a Lagrangian foliation by `dβ|_F = 0`
   (`SymplecticGeometry.isLeafwiseFlatAlong_hermitianGaugeConnection_iff`).
4. **Darboux and product witnesses**:
   A canonical Hermitian prequantum connection `SymplecticGeometry.darbouxPrequantumConnection` on
   `Bundle.Trivial (ℝ × ℝ) ℂ` for `(stdSymplecticForm.constSmooth, 1)`, closed vs. non-closed
   gauge perturbations along `horizontalProdFoliation` and `verticalProdFoliation`, and a 4D
   Lagrangian foliation witness on `(ℝ × ℝ) × (ℝ × ℝ)`.

## Main declarations

* `SymplecticGeometry.complexifyDistribution`, `SymplecticGeometry.isCompl_complexifyDistribution`,
  `SymplecticGeometry.finrank_complexifyDistribution`
* `SymplecticGeometry.IsRealPolarization`,
  `SymplecticGeometry.IsRealPolarization.isCompl_complexifyDistribution`,
  `SymplecticGeometry.IsRealPolarization.two_mul_finrank_complexifyDistribution`,
  `SymplecticGeometry.IsRealPolarization.baseChange_symplecticForm_eq_zero`
* `SymplecticGeometry.IsComplexCovariantDerivative`,
  `SymplecticGeometry.IsHermitianCompatible`, `SymplecticGeometry.IsPrequantumConnection`,
  `SymplecticGeometry.IsLeafwiseFlatAlong`, `SymplecticGeometry.polarizedSections`
* `SymplecticGeometry.hermitianGaugeOneForm`, `SymplecticGeometry.hermitianGaugeConnection`,
  `SymplecticGeometry.curvatureOperator_hermitianGaugeConnection`,
  `SymplecticGeometry.isLeafwiseFlatAlong_hermitianGaugeConnection_iff`
* `SymplecticGeometry.darbouxPrequantumConnection`,
  `SymplecticGeometry.isPrequantumConnection_darbouxPrequantumConnection`,
  `SymplecticGeometry.isHermitianCompatible_darbouxPrequantumConnection`

## References

* B. Kostant, *Quantization and unitary representations*, Lecture Notes in Math. 170 (1970),
  87–208.
* N. M. J. Woodhouse, *Geometric Quantization*, 2nd ed., Oxford University Press, 1992,
  Chapters 4 and 8.
* I. Vaisman, *Lectures on Symplectic and Poisson Geometry*, Birkhäuser, 1994.
* Prosper Rosaire Mama Assandje, Frédéric Barbaresco, Romain Nimpa Pefoukeu, Michel Bertrand
  Djiadeu Ngaha, Nozah Mba Frankel, *Geometric Dissipation Structures and the Koszul Form*,
  arXiv:2609.30976 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Bundle ContinuousLinearMap FiberBundle Module Set TensorProduct TauCeti
open TauCeti.SmoothTwoForm VectorField
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

/-! ### 1. Complexified tangent distributions and real polarizations -/

section Complexification

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The **complexification** `(D x) ⊗_ℝ ℂ` of a real tangent distribution `D` at `x : M`, viewed
as a `ℂ`-submodule of `ℂ ⊗[ℝ] TangentSpace I x`. -/
def complexifyDistribution (D : Π x : M, Submodule ℝ (TangentSpace I x)) (x : M) :
    Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x) :=
  (D x).baseChange ℂ

/-- Definitional unfolding of `SymplecticGeometry.complexifyDistribution`. -/
theorem complexifyDistribution_def (D : Π x : M, Submodule ℝ (TangentSpace I x)) (x : M) :
    complexifyDistribution D x = (D x).baseChange ℂ := by rfl

/-- Inclusion of complexified tangent distributions at `x` coincides with real inclusion. -/
@[simp, grind =]
theorem complexifyDistribution_le_iff
    {D₁ D₂ : Π x : M, Submodule ℝ (TangentSpace I x)} {x : M} :
    complexifyDistribution D₁ x ≤ complexifyDistribution D₂ x ↔ D₁ x ≤ D₂ x := by
  simpa only [complexifyDistribution] using Submodule.baseChange_le_iff

/-- Complexification of real tangent distributions is injective fiberwise. -/
theorem complexifyDistribution_injective
    {D₁ D₂ : Π x : M, Submodule ℝ (TangentSpace I x)} {x : M}
    (h : complexifyDistribution D₁ x = complexifyDistribution D₂ x) :
    D₁ x = D₂ x :=
  Submodule.baseChange_injective h

/-- Complexification preserves complementary pairs of tangent subspaces at `x`. -/
theorem isCompl_complexifyDistribution
    {D₁ D₂ : Π x : M, Submodule ℝ (TangentSpace I x)} {x : M}
    (h : IsCompl (D₁ x) (D₂ x)) :
    IsCompl (complexifyDistribution D₁ x) (complexifyDistribution D₂ x) := by
  rw [complexifyDistribution, complexifyDistribution, isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨?_, ?_⟩
  · let proj : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (D₁ x).projection (D₂ x) h
    let projℂ : (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x) := proj.baseChange ℂ
    have hleft : ∀ u ∈ (D₁ x).baseChange ℂ, projℂ u = u := by
      intro u hu
      rw [Submodule.baseChange_eq_span] at hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨v, hv, rfl⟩
        change proj.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] v) = (1 : ℂ) ⊗ₜ[ℝ] v
        rw [LinearMap.baseChange_tmul, Submodule.projection_apply_of_mem_left h hv]
      · simp
      · intro a b _ _ ha hb
        rw [map_add, ha, hb]
      · intro z a _ ha
        rw [map_smul, ha]
    have hright : ∀ u ∈ (D₂ x).baseChange ℂ, projℂ u = 0 := by
      intro u hu
      rw [Submodule.baseChange_eq_span] at hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨v, hv, rfl⟩
        change proj.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] v) = 0
        rw [LinearMap.baseChange_tmul, Submodule.projection_apply_of_mem_right h hv,
          TensorProduct.tmul_zero]
      · simp
      · intro a b _ _ ha hb
        rw [map_add, ha, hb, add_zero]
      · intro z a _ ha
        rw [map_smul, ha, smul_zero]
    rw [eq_bot_iff]
    intro u hu
    rw [Submodule.mem_inf] at hu
    rw [Submodule.mem_bot, ← hleft u hu.1, hright u hu.2]
  · rw [← Submodule.baseChange_sup, h.codisjoint.eq_top, Submodule.baseChange_top]

/-- The complex dimension of a complexified tangent subspace equals the real dimension of the
original subspace. -/
theorem finrank_complexifyDistribution
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) (x : M) :
    Module.finrank ℂ (complexifyDistribution D x) = Module.finrank ℝ (D x) := by
  rw [complexifyDistribution, ← (Submodule.toBaseChange.toLinearEquiv ℂ (D x)).finrank_eq,
    Module.finrank_baseChange]

end Complexification

section Polarization

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A **real polarization** of a symplectic manifold `(M, σ)` is a Lagrangian foliation `F`. -/
def IsRealPolarization {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ}
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (F : Foliation I n M k) : Prop :=
  IsLagrangianFoliation hσ F

/-- Definitional unfolding of `SymplecticGeometry.IsRealPolarization`. -/
theorem isRealPolarization_def {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ}
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (F : Foliation I n M k) :
    IsRealPolarization hσ F = IsLagrangianFoliation hσ F := by rfl

/-- Logical characterization of `SymplecticGeometry.IsRealPolarization`. -/
@[simp, grind =]
theorem isRealPolarization_iff {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ}
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (F : Foliation I n M k) :
    IsRealPolarization hσ F ↔ IsLagrangianFoliation hσ F := Iff.rfl

/-- The complexified tangent distributions of a bi-Lagrangian pair `(F₁, F₂)` split every
complexified tangent space `ℂ ⊗[ℝ] TangentSpace I x`. -/
theorem IsRealPolarization.isCompl_complexifyDistribution
    {n₁ n₂ : ℕ∞ω} [IsManifold I (n₁ + 1) M] [IsManifold I (n₂ + 1) M] {k₁ k₂ : ℕ}
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
    {F₁ : Foliation I n₁ M k₁} {F₂ : Foliation I n₂ M k₂}
    (h : IsBiLagrangian hσ F₁ F₂) (x : M) :
    IsCompl (complexifyDistribution F₁.distribution x)
      (complexifyDistribution F₂.distribution x) :=
  SymplecticGeometry.isCompl_complexifyDistribution (h.isCompl x)

/-- The complexified fibers of a real polarization on a finite-dimensional manifold have half the
real dimension of the manifold. -/
theorem IsRealPolarization.two_mul_finrank_complexifyDistribution [FiniteDimensional ℝ E]
    {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ} {σ : SmoothTwoForm I M}
    {hσ : σ.IsNondegenerate} {F : Foliation I n M k}
    (hF : IsRealPolarization hσ F) (x : M) :
    2 * Module.finrank ℂ (complexifyDistribution F.distribution x) = Module.finrank ℝ E := by
  have : Nonempty M := ⟨x⟩
  rw [finrank_complexifyDistribution, F.finrank_distribution x]
  exact hF.two_mul_finrank

/-- The complexified symplectic form vanishes identically on the complexified tangent distribution
of a real polarization. -/
theorem IsRealPolarization.baseChange_symplecticForm_eq_zero
    {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ} {σ : SmoothTwoForm I M}
    {hσ : σ.IsNondegenerate} {F : Foliation I n M k} (hF : IsRealPolarization hσ F)
    {x : M} {u v : ℂ ⊗[ℝ] TangentSpace I x}
    (hu : u ∈ complexifyDistribution F.distribution x)
    (hv : v ∈ complexifyDistribution F.distribution x) :
    (hσ.symplecticFormAt x).toBilinForm.baseChange ℂ u v = 0 := by
  let B := (hσ.symplecticFormAt x).toBilinForm.baseChange ℂ
  change B u v = 0
  rw [complexifyDistribution, Submodule.baseChange_eq_span] at hu hv
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by
      change B _ _ = 0 at ha hb ⊢; rw [map_add, LinearMap.add_apply, ha, hb, add_zero])
    (fun z a _ ha ↦ by
      change B _ _ = 0 at ha ⊢; rw [map_smul, LinearMap.smul_apply, ha, smul_zero]) hu
  rintro _ ⟨u₀, hu₀, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by change B _ _ = 0 at ha hb ⊢; rw [map_add, ha, hb, add_zero])
    (fun z a _ ha ↦ by change B _ _ = 0 at ha ⊢; rw [map_smul, ha, smul_zero]) hv
  rintro _ ⟨v₀, hv₀, rfl⟩
  change B ((1 : ℂ) ⊗ₜ[ℝ] u₀) ((1 : ℂ) ⊗ₜ[ℝ] v₀) = 0
  rw [LinearMap.BilinForm.baseChange_tmul]
  have hzero : (hσ.symplecticFormAt x).toBilinForm u₀ v₀ = 0 := by
    change hσ.symplecticFormAt x u₀ v₀ = 0
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
    exact hF.eval₂_eq_zero hu₀ hv₀
  rw [hzero, zero_smul]

end Polarization

/-! ### 2. Complex, Hermitian, and prequantum connections; polarized sections -/

section Connections

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]

/-- A real covariant derivative `cov` on a complex vector bundle `V → M` is **complex-linear** if
`∇_v (i • σ) = i • ∇_v σ` on sections differentiable at `x`. -/
def IsComplexCovariantDerivative (cov : _root_.CovariantDerivative I F V) : Prop :=
  ∀ (σ : Π x : M, V x) (x : M) (v : TangentSpace I x),
    MDiffAt (T% σ) x → cov (fun y ↦ Complex.I • σ y) x v = Complex.I • cov σ x v

/-- Definitional unfolding of `SymplecticGeometry.IsComplexCovariantDerivative`. -/
theorem isComplexCovariantDerivative_def (cov : _root_.CovariantDerivative I F V) :
    IsComplexCovariantDerivative cov =
      ∀ (σ : Π x : M, V x) (x : M) (v : TangentSpace I x),
        MDiffAt (T% σ) x → cov (fun y ↦ Complex.I • σ y) x v = Complex.I • cov σ x v := by rfl

/-- Logical characterization of `SymplecticGeometry.IsComplexCovariantDerivative`. -/
@[simp, grind =]
theorem isComplexCovariantDerivative_iff {cov : _root_.CovariantDerivative I F V} :
    IsComplexCovariantDerivative cov ↔
      ∀ (σ : Π x : M, V x) (x : M) (v : TangentSpace I x),
        MDiffAt (T% σ) x → cov (fun y ↦ Complex.I • σ y) x v = Complex.I • cov σ x v := Iff.rfl

/-- A complex covariant derivative commutes with multiplication by `i` on differentiable
sections. -/
theorem IsComplexCovariantDerivative.complex_I_smul
    {cov : _root_.CovariantDerivative I F V} (hcov : IsComplexCovariantDerivative cov)
    {σ : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x) (v : TangentSpace I x) :
    cov (fun y ↦ Complex.I • σ y) x v = Complex.I • cov σ x v :=
  hcov σ x v hσ

/-- A complex covariant derivative commutes with every constant complex scalar `z : ℂ`. -/
theorem IsComplexCovariantDerivative.smul_complex_const
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [∀ x, IsScalarTower ℝ ℂ (V x)]
    [VectorBundle ℝ F V] [VectorBundle ℂ F V]
    {cov : _root_.CovariantDerivative I F V} (hcov : IsComplexCovariantDerivative cov)
    (z : ℂ) {σ : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x) (v : TangentSpace I x) :
    cov (fun y ↦ z • σ y) x v = z • cov σ x v := by
  have hdecomp {y : M} (w : V y) : z • w = z.re • w + z.im • (Complex.I • w) := by
    rw [← algebraMap_smul ℂ z.re w, ← algebraMap_smul ℂ z.im (Complex.I • w),
      Complex.coe_algebraMap, smul_smul, ← add_smul, Complex.re_add_im]
  have hIσ : MDiffAt (T% (fun y ↦ Complex.I • σ y)) x := hσ.const_smul_section Complex.I
  have hre : MDiffAt (T% (z.re • σ)) x := hσ.const_smul_section z.re
  have him : MDiffAt (T% (z.im • (fun y ↦ Complex.I • σ y))) x := hIσ.const_smul_section z.im
  have hreal (r : ℝ) {τ : Π y : M, V y} (hτ : MDiffAt (T% τ) x) :
      cov (fun y ↦ r • τ y) x v = r • cov τ x v := by
    have hleib := cov.isCovariantDerivativeOnUniv.leibniz (g := fun _ : M ↦ r) hτ
      mdifferentiableAt_const
    have hpt := congrArg (fun L : TangentSpace I x →L[ℝ] V x ↦ L v) hleib
    change cov (fun y ↦ r • τ y) x v = _ at hpt
    simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_const,
      zero_apply, zero_smul, add_zero] using hpt
  rw [show (fun y ↦ z • σ y) = (z.re • σ) + (z.im • (fun y ↦ Complex.I • σ y)) from
      funext fun y ↦ hdecomp (σ y),
    cov.isCovariantDerivativeOnUniv.add hre him, add_apply]
  change cov (fun y ↦ z.re • σ y) x v + cov (fun y ↦ z.im • (Complex.I • σ y)) x v = _
  rw [hreal z.re hσ, hreal z.im hIσ, hcov.complex_I_smul hσ v, ← hdecomp (cov σ x v)]

/-- A complex covariant derivative `cov` is a **prequantum connection** for `(σ, c)` when its
curvature operator satisfies `R^cov(X, Y) s = (-c * σ(X, Y)) • (i • s)` on `C²` sections and
differentiable vector fields whose inner covariant derivatives are differentiable at `x`. -/
def IsPrequantumConnection [IsManifold I ∞ M] (cov : _root_.CovariantDerivative I F V)
    (σ : SmoothTwoForm I M) (c : ℝ) : Prop :=
  IsComplexCovariantDerivative cov ∧
    ∀ (X Y : Π x : M, TangentSpace I x) (s : Π x : M, V x) (x : M),
      MDiffAt (T% X) x → MDiffAt (T% Y) x →
      ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% s) x →
      MDiffAt (T% (fun y ↦ cov s y (X y))) x →
      MDiffAt (T% (fun y ↦ cov s y (Y y))) x →
      CovariantDerivative.curvatureOperator cov X Y s x =
        (-c * SmoothBundleForm.eval₂ σ x (X x) (Y x)) • (Complex.I • s x)

/-- Definitional unfolding of `SymplecticGeometry.IsPrequantumConnection`. -/
theorem isPrequantumConnection_def [IsManifold I ∞ M]
    (cov : _root_.CovariantDerivative I F V) (σ : SmoothTwoForm I M) (c : ℝ) :
    IsPrequantumConnection cov σ c =
      (IsComplexCovariantDerivative cov ∧
        ∀ (X Y : Π x : M, TangentSpace I x) (s : Π x : M, V x) (x : M),
          MDiffAt (T% X) x → MDiffAt (T% Y) x →
          ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% s) x →
          MDiffAt (T% (fun y ↦ cov s y (X y))) x →
          MDiffAt (T% (fun y ↦ cov s y (Y y))) x →
          CovariantDerivative.curvatureOperator cov X Y s x =
            (-c * SmoothBundleForm.eval₂ σ x (X x) (Y x)) • (Complex.I • s x)) := by rfl

/-- Logical characterization of `SymplecticGeometry.IsPrequantumConnection`. -/
@[simp, grind =]
theorem isPrequantumConnection_iff [IsManifold I ∞ M]
    {cov : _root_.CovariantDerivative I F V} {σ : SmoothTwoForm I M} {c : ℝ} :
    IsPrequantumConnection cov σ c ↔
      IsComplexCovariantDerivative cov ∧
        ∀ (X Y : Π x : M, TangentSpace I x) (s : Π x : M, V x) (x : M),
          MDiffAt (T% X) x → MDiffAt (T% Y) x →
          ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% s) x →
          MDiffAt (T% (fun y ↦ cov s y (X y))) x →
          MDiffAt (T% (fun y ↦ cov s y (Y y))) x →
          CovariantDerivative.curvatureOperator cov X Y s x =
            (-c * SmoothBundleForm.eval₂ σ x (X x) (Y x)) • (Complex.I • s x) := Iff.rfl

/-- The `ℂ`-submodule of smooth **polarized sections** of `V → M` with respect to a complex
covariant derivative `cov` and a tangent distribution `D`: smooth sections covariantly constant
along all directions in `D`. -/
def polarizedSections [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
    (cov : _root_.CovariantDerivative I F V) (hcov : IsComplexCovariantDerivative cov)
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) :
    Submodule ℂ (ContMDiffSection I F ∞ V) where
  carrier := {s | ∀ (x : M) (v : TangentSpace I x), v ∈ D x → cov s x v = 0}
  zero_mem' x v _ := by change cov (0 : Π y : M, V y) x v = 0; rw [cov.zero]; rfl
  add_mem' {s t} hs ht x v hv := by
    have hsd : MDiffAt (T% (s : Π y : M, V y)) x :=
      (s.contMDiff.mdifferentiable (by simp)) x
    have htd : MDiffAt (T% (t : Π y : M, V y)) x :=
      (t.contMDiff.mdifferentiable (by simp)) x
    change cov ((s : Π y : M, V y) + (t : Π y : M, V y)) x v = 0
    rw [cov.isCovariantDerivativeOnUniv.add hsd htd, add_apply, hs x v hv, ht x v hv, add_zero]
  smul_mem' z {s} hs x v hv := by
    have hsd : MDiffAt (T% (s : Π y : M, V y)) x :=
      (s.contMDiff.mdifferentiable (by simp)) x
    have hcoe : ⇑(z • s : ContMDiffSection I F ∞ V) = fun y ↦ z • s y :=
      ContMDiffSection.coe_smul_of_normedAlgebra z s
    change cov ⇑(z • s : ContMDiffSection I F ∞ V) x v = 0
    rw [hcoe, hcov.smul_complex_const z hsd v, hs x v hv, smul_zero]

/-- Membership characterization for `SymplecticGeometry.polarizedSections`. -/
@[simp, grind =]
theorem mem_polarizedSections [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
    {cov : _root_.CovariantDerivative I F V} {hcov : IsComplexCovariantDerivative cov}
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} {s : ContMDiffSection I F ∞ V} :
    s ∈ polarizedSections cov hcov D ↔
      ∀ (x : M) (v : TangentSpace I x), v ∈ D x → cov s x v = 0 := Iff.rfl

end Connections

section HermitianConnections

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle F V]

/-- A covariant derivative `cov` on a Hermitian bundle is **Hermitian-compatible** if
`d ⟪σ, τ⟫ = ⟪∇σ, τ⟫ + ⟪σ, ∇τ⟫` along all differentiable sections. -/
def IsHermitianCompatible (cov : _root_.CovariantDerivative I F V) : Prop :=
  ∀ (σ τ : Π x : M, V x) (x : M) (v : TangentSpace I x),
    MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      mvfderiv I (fun y ↦ inner ℂ (σ y) (τ y)) x v =
        inner ℂ (cov σ x v) (τ x) + inner ℂ (σ x) (cov τ x v)

/-- Definitional unfolding of `SymplecticGeometry.IsHermitianCompatible`. -/
theorem isHermitianCompatible_def (cov : _root_.CovariantDerivative I F V) :
    IsHermitianCompatible cov =
      ∀ (σ τ : Π x : M, V x) (x : M) (v : TangentSpace I x),
        MDiffAt (T% σ) x → MDiffAt (T% τ) x →
          mvfderiv I (fun y ↦ inner ℂ (σ y) (τ y)) x v =
            inner ℂ (cov σ x v) (τ x) + inner ℂ (σ x) (cov τ x v) := by rfl

/-- Logical characterization of `SymplecticGeometry.IsHermitianCompatible`. -/
@[simp, grind =]
theorem isHermitianCompatible_iff {cov : _root_.CovariantDerivative I F V} :
    IsHermitianCompatible cov ↔
      ∀ (σ τ : Π x : M, V x) (x : M) (v : TangentSpace I x),
        MDiffAt (T% σ) x → MDiffAt (T% τ) x →
          mvfderiv I (fun y ↦ inner ℂ (σ y) (τ y)) x v =
            inner ℂ (cov σ x v) (τ x) + inner ℂ (σ x) (cov τ x v) := Iff.rfl

end HermitianConnections

section LeafwiseFlatness

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]

/-- A covariant derivative `cov` is **leafwise flat along** a tangent distribution `D` if its
curvature vanishes at `x` for all differentiable local vector fields tangent to `D` near `x` and
all `C²` sections with differentiable covariant derivatives at `x`. -/
def IsLeafwiseFlatAlong [IsManifold I 1 M] (cov : _root_.CovariantDerivative I F V)
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) : Prop :=
  ∀ (X Y : Π x : M, TangentSpace I x) (s : Π x : M, V x) (x : M),
    MDiffAt (T% X) x → MDiffAt (T% Y) x →
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% s) x →
    MDiffAt (T% (fun y ↦ cov s y (X y))) x →
    MDiffAt (T% (fun y ↦ cov s y (Y y))) x →
    (∀ᶠ y in 𝓝 x, X y ∈ D y ∧ Y y ∈ D y) →
    CovariantDerivative.curvatureOperator cov X Y s x = 0

/-- Definitional unfolding of `SymplecticGeometry.IsLeafwiseFlatAlong`. -/
theorem isLeafwiseFlatAlong_def [IsManifold I 1 M] (cov : _root_.CovariantDerivative I F V)
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) :
    IsLeafwiseFlatAlong cov D =
      ∀ (X Y : Π x : M, TangentSpace I x) (s : Π x : M, V x) (x : M),
        MDiffAt (T% X) x → MDiffAt (T% Y) x →
        ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% s) x →
        MDiffAt (T% (fun y ↦ cov s y (X y))) x →
        MDiffAt (T% (fun y ↦ cov s y (Y y))) x →
        (∀ᶠ y in 𝓝 x, X y ∈ D y ∧ Y y ∈ D y) →
        CovariantDerivative.curvatureOperator cov X Y s x = 0 := by rfl

/-- Logical characterization of `SymplecticGeometry.IsLeafwiseFlatAlong`. -/
@[simp, grind =]
theorem isLeafwiseFlatAlong_iff [IsManifold I 1 M] {cov : _root_.CovariantDerivative I F V}
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} :
    IsLeafwiseFlatAlong cov D ↔
      ∀ (X Y : Π x : M, TangentSpace I x) (s : Π x : M, V x) (x : M),
        MDiffAt (T% X) x → MDiffAt (T% Y) x →
        ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% s) x →
        MDiffAt (T% (fun y ↦ cov s y (X y))) x →
        MDiffAt (T% (fun y ↦ cov s y (Y y))) x →
        (∀ᶠ y in 𝓝 x, X y ∈ D y ∧ Y y ∈ D y) →
        CovariantDerivative.curvatureOperator cov X Y s x = 0 :=
  Iff.rfl

end LeafwiseFlatness

/-! ### 3. Hermitian gauge shifts and leafwise flatness equivalence -/

section GaugeShift

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousConstSMul ℂ (V x)]
  [FiberBundle F V]

/-- The real endomorphism-valued one-form `(s, v) ↦ (c * β_x(v)) • (i • s)` associated to a real
parameter `c` and a smooth real one-form `β`. -/
def hermitianGaugeOneForm (c : ℝ) (β : SmoothForm I M ℝ 1) (x : M) :
    V x →L[ℝ] TangentSpace I x →L[ℝ] V x :=
  (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (TangentSpace I x) (V x)
    (c • SmoothForm.degreeOneEquiv β x)).comp (Complex.smulIEquiv (V x) : V x →L[ℝ] V x)

/-- Definitional unfolding of `SymplecticGeometry.hermitianGaugeOneForm`. -/
theorem hermitianGaugeOneForm_def (c : ℝ) (β : SmoothForm I M ℝ 1) (x : M) :
    hermitianGaugeOneForm (V := V) c β x =
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (TangentSpace I x) (V x)
        (c • SmoothForm.degreeOneEquiv β x)).comp
          (Complex.smulIEquiv (V x) : V x →L[ℝ] V x) := by
  rfl

/-- Pointwise evaluation of `SymplecticGeometry.hermitianGaugeOneForm`. -/
@[simp, grind =]
theorem hermitianGaugeOneForm_apply (c : ℝ) (β : SmoothForm I M ℝ 1) (x : M) (s : V x)
    (v : TangentSpace I x) :
    hermitianGaugeOneForm (V := V) c β x s v = (c * β.val x ![v]) • (Complex.I • s) := by
  simp [hermitianGaugeOneForm, smul_smul]

/-- The gauge-shifted covariant derivative `∇ + i c β` induced by `c : ℝ` and `β : Ω¹(M, ℝ)`. -/
def hermitianGaugeConnection (cov : _root_.CovariantDerivative I F V) (c : ℝ)
    (β : SmoothForm I M ℝ 1) : _root_.CovariantDerivative I F V :=
  cov.addOneForm (hermitianGaugeOneForm c β)

/-- Definitional unfolding of `SymplecticGeometry.hermitianGaugeConnection`. -/
theorem hermitianGaugeConnection_def (cov : _root_.CovariantDerivative I F V) (c : ℝ)
    (β : SmoothForm I M ℝ 1) :
    hermitianGaugeConnection cov c β = cov.addOneForm (hermitianGaugeOneForm c β) := by
  rfl

/-- Pointwise evaluation of `SymplecticGeometry.hermitianGaugeConnection`. -/
@[simp, grind =]
theorem hermitianGaugeConnection_apply (cov : _root_.CovariantDerivative I F V) (c : ℝ)
    (β : SmoothForm I M ℝ 1) (σ : Π x : M, V x) (x : M) (v : TangentSpace I x) :
    hermitianGaugeConnection cov c β σ x v =
      cov σ x v + (c * β.val x ![v]) • (Complex.I • σ x) := by
  rw [hermitianGaugeConnection, CovariantDerivative.addOneForm_apply, add_apply,
    hermitianGaugeOneForm_apply]

/-- Gauge shifting by `i c β` preserves complex linearity of a covariant derivative. -/
theorem isComplexCovariantDerivative_hermitianGaugeConnection
    {cov : _root_.CovariantDerivative I F V} (hcov : IsComplexCovariantDerivative cov)
    (c : ℝ) (β : SmoothForm I M ℝ 1) :
    IsComplexCovariantDerivative (hermitianGaugeConnection cov c β) := by
  intro σ x v hσ
  rw [hermitianGaugeConnection_apply, hermitianGaugeConnection_apply,
    hcov.complex_I_smul hσ v, smul_add, smul_comm Complex.I (c * β.val x ![v])]

private theorem mdifferentiableAt_smoothForm_apply
    {β : SmoothForm I M ℝ 1} {X : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) :
    MDifferentiableAt I 𝓘(ℝ) (fun y : M ↦ β.val y ![X y]) x := by
  have h := (((SmoothForm.degreeOneEquiv β).contMDiff x).mdifferentiableAt
    (by simp)).clm_bundle_apply hX
  rw [mdifferentiableAt_section_iff] at h
  simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply,
    SmoothForm.degreeOneEquiv_apply_apply_vec] using h

private theorem mdifferentiableAt_hermitianGaugeOneForm [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [VectorBundle ℝ F V] [VectorBundle ℂ F V] {c : ℝ} {β : SmoothForm I M ℝ 1}
    {X : Π x : M, TangentSpace I x} {s : Π x : M, V x} {x : M}
    (hX : MDiffAt (T% X) x) (hs : MDiffAt (T% s) x) :
    MDiffAt (T% (fun y ↦ hermitianGaugeOneForm (V := V) c β y (s y) (X y))) x := by
  have hf : MDifferentiableAt I 𝓘(ℝ) (fun y : M ↦ c * β.val y ![X y]) x :=
    (mdifferentiableAt_const (c := c)).mul (mdifferentiableAt_smoothForm_apply hX)
  have hIs : MDiffAt (T% (fun y ↦ Complex.I • s y)) x := hs.const_smul_section Complex.I
  exact (hf.smul_section hIs).congr_of_eventuallyEq <|
    Filter.Eventually.of_forall fun y ↦
      congrArg (TotalSpace.mk' F y) (hermitianGaugeOneForm_apply c β y (s y) (X y))

private theorem mvfderiv_const_mul_smoothForm {c : ℝ} {β : SmoothForm I M ℝ 1}
    {X : Π x : M, TangentSpace I x} {x : M} (hX : MDiffAt (T% X) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ c * (β.val y ![X y] : ℝ)) x v =
      c * mvfderiv I (fun y ↦ (β.val y ![X y] : ℝ)) x v := by
  have hg := mdifferentiableAt_smoothForm_apply (β := β) hX
  exact (c • ContinuousLinearMap.id ℝ ℝ).mvfderiv_comp_apply hg v

/-- **Curvature of a Hermitian gauge-shifted connection.** Under `IsComplexCovariantDerivative cov`,
`R^(∇ + i c β)(X, Y) s = R^∇(X, Y) s + (c * dβ(X, Y)) • (i • s)`. -/
theorem curvatureOperator_hermitianGaugeConnection [IsManifold I 2 M]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
    {cov : _root_.CovariantDerivative I F V} (hcov : IsComplexCovariantDerivative cov)
    (c : ℝ) (β : SmoothForm I M ℝ 1)
    {X Y : Π x : M, TangentSpace I x} {s : Π x : M, V x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hs : MDiffAt (T% s) x)
    (hXσ : MDiffAt (T% (fun y ↦ cov s y (X y))) x)
    (hYσ : MDiffAt (T% (fun y ↦ cov s y (Y y))) x) :
    CovariantDerivative.curvatureOperator (hermitianGaugeConnection cov c β) X Y s x =
      CovariantDerivative.curvatureOperator cov X Y s x +
        (c * SmoothBundleForm.eval₂ (mextDerivₗ I 1 β) x (X x) (Y x)) •
          (Complex.I • s x) := by
  have hAX := mdifferentiableAt_hermitianGaugeOneForm (F := F) (V := V) (c := c) (β := β) hX hs
  have hAY := mdifferentiableAt_hermitianGaugeOneForm (F := F) (V := V) (c := c) (β := β) hY hs
  have hIs : MDiffAt (T% (fun y ↦ Complex.I • s y)) x := hs.const_smul_section Complex.I
  have hcovY :
      cov (fun y ↦ hermitianGaugeOneForm (V := V) c β y (s y) (Y y)) x (X x) =
        (c * β.val x ![Y x]) • (Complex.I • cov s x (X x)) +
          (c * mvfderiv I (fun y ↦ (β.val y ![Y y] : ℝ)) x (X x)) • (Complex.I • s x) := by
    have heq : (fun y ↦ hermitianGaugeOneForm (V := V) c β y (s y) (Y y)) =
        (fun y : M ↦ c * (β.val y ![Y y] : ℝ)) • (fun y ↦ Complex.I • s y) :=
      funext fun y ↦ hermitianGaugeOneForm_apply c β y (s y) (Y y)
    have hfY : MDiffAt (fun y : M ↦ c * (β.val y ![Y y] : ℝ)) x :=
      (mdifferentiableAt_const (c := c)).mul (mdifferentiableAt_smoothForm_apply hY)
    have hleib := cov.isCovariantDerivativeOnUniv.leibniz hIs hfY
    have hpt := congrArg (fun L : TangentSpace I x →L[ℝ] V x ↦ L (X x)) hleib
    rw [heq]
    simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      hcov.complex_I_smul hs (X x), mvfderiv_const_mul_smoothForm hY (X x)] using hpt
  have hcovX :
      cov (fun y ↦ hermitianGaugeOneForm (V := V) c β y (s y) (X y)) x (Y x) =
        (c * β.val x ![X x]) • (Complex.I • cov s x (Y x)) +
          (c * mvfderiv I (fun y ↦ (β.val y ![X y] : ℝ)) x (Y x)) • (Complex.I • s x) := by
    have heq : (fun y ↦ hermitianGaugeOneForm (V := V) c β y (s y) (X y)) =
        (fun y : M ↦ c * (β.val y ![X y] : ℝ)) • (fun y ↦ Complex.I • s y) :=
      funext fun y ↦ hermitianGaugeOneForm_apply c β y (s y) (X y)
    have hfX : MDiffAt (fun y : M ↦ c * (β.val y ![X y] : ℝ)) x :=
      (mdifferentiableAt_const (c := c)).mul (mdifferentiableAt_smoothForm_apply hX)
    have hleib := cov.isCovariantDerivativeOnUniv.leibniz hIs hfX
    have hpt := congrArg (fun L : TangentSpace I x →L[ℝ] V x ↦ L (Y x)) hleib
    rw [heq]
    simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      hcov.complex_I_smul hs (Y x), mvfderiv_const_mul_smoothForm hX (Y x)] using hpt
  have hAA :
      hermitianGaugeOneForm (V := V) c β x
          (hermitianGaugeOneForm (V := V) c β x (s x) (Y x)) (X x) -
        hermitianGaugeOneForm (V := V) c β x
          (hermitianGaugeOneForm (V := V) c β x (s x) (X x)) (Y x) = 0 := by
    simp only [hermitianGaugeOneForm_apply, smul_comm Complex.I, ← mul_smul]
    rw [mul_comm (c * β.val x ![X x]) (c * β.val x ![Y x]), sub_self]
  have hdβ : SmoothBundleForm.eval₂ (mextDerivₗ I 1 β) x (X x) (Y x) =
      mvfderiv I (fun y ↦ (β.val y ![Y y] : ℝ)) x (X x) -
        mvfderiv I (fun y ↦ (β.val y ![X y] : ℝ)) x (Y x) -
        β.val x ![mlieBracket I X Y x] := by
    rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
    exact TauCeti.mextDeriv_apply_one ((β.contMDiff x).mdifferentiableAt (by simp)) hX hY
  rw [hermitianGaugeConnection_def,
    CovariantDerivative.curvatureOperator_addOneForm cov (hermitianGaugeOneForm c β)
      hXσ hYσ hAX hAY,
    hcovY, hcovX, hAA, add_zero, hermitianGaugeOneForm_apply, hermitianGaugeOneForm_apply,
    hermitianGaugeOneForm_apply, hdβ]
  simp only [mul_sub, sub_smul]
  abel

end GaugeShift

section HermitianGaugeShift

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [FiberBundle F V]

/-- Shifting a Hermitian-compatible connection by `i c β` preserves Hermitian compatibility. -/
theorem isHermitianCompatible_hermitianGaugeConnection
    {cov : _root_.CovariantDerivative I F V} (hcov : IsHermitianCompatible cov)
    (c : ℝ) (β : SmoothForm I M ℝ 1) :
    IsHermitianCompatible (hermitianGaugeConnection cov c β) := by
  intro σ τ x v hσ hτ
  rw [hermitianGaugeConnection_apply, hermitianGaugeConnection_apply,
    hcov σ τ x v hσ hτ, inner_add_left, inner_add_right]
  set r : ℝ := c * β.val x ![v]
  have hskew : inner ℂ (r • (Complex.I • σ x)) (τ x) +
      inner ℂ (σ x) (r • (Complex.I • τ x)) = 0 := by
    rw [← algebraMap_smul ℂ r (Complex.I • σ x), ← algebraMap_smul ℂ r (Complex.I • τ x),
      Complex.coe_algebraMap, inner_smul_left, inner_smul_left, inner_smul_right,
      inner_smul_right, Complex.conj_ofReal, Complex.conj_I]
    ring
  linear_combination -hskew

end HermitianGaugeShift

section LeafwiseFlatnessEquiv

private theorem mdifferentiableAt_covariantDerivative_apply
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    (cov : _root_.CovariantDerivative I F V)
    [hcov : _root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {X : Π x : M, TangentSpace I x} {s : Π x : M, V x} {x : M}
    (hX : ContMDiffAt I I.tangent 1 (T% X) x)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% s)) :
    MDiffAt (T% (fun y ↦ cov s y (X y))) x := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hs' : ContMDiffOn I (I.prod 𝓘(ℝ, F)) (∞ + 1) (T% s) univ := by
    simpa using hs.contMDiffOn
  have hcov_hom : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) 1
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) y (cov s y)) x :=
    ((contMDiffOn_univ.mp (hcov.contMDiff.contMDiff hs')).of_le (m := 1) (by simp)).contMDiffAt
  exact (hcov_hom.clm_bundle_apply hX).mdifferentiableAt (by simp)

/-- **Characterization of leafwise flatness under Hermitian gauge shift.** For a prequantum
connection `cov` of nonzero level `c` on a smooth complex vector bundle over a Hausdorff manifold
and a Lagrangian foliation `F_fol`, the shifted connection `∇ + i c β` is leafwise flat along
`F_fol` if and only if `dβ` vanishes on pairs of tangent vectors to `F_fol`. -/
theorem isLeafwiseFlatAlong_hermitianGaugeConnection_iff
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [∀ x, ContinuousConstSMul ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
    [ContMDiffVectorBundle ∞ F V I] [∀ x, Nontrivial (V x)]
    {cov : _root_.CovariantDerivative I F V}
    [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ}
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {F_fol : Foliation I n M k}
    (hF : IsLagrangianFoliation hσ F_fol)
    {c : ℝ} (hc : c ≠ 0) (hcov : IsPrequantumConnection cov σ c)
    (β : SmoothForm I M ℝ 1) :
    IsLeafwiseFlatAlong (hermitianGaugeConnection cov c β) F_fol.distribution ↔
      ∀ (x : M) (v w : TangentSpace I x),
        v ∈ F_fol.distribution x → w ∈ F_fol.distribution x →
          SmoothBundleForm.eval₂ (mextDerivₗ I 1 β) x v w = 0 := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  constructor
  · intro hflat x v w hv hw
    have hD1 : IsContMDiffDistribution I 1 k F_fol.distribution :=
      F_fol.isContMDiffDistribution.of_le F_fol.one_le
    obtain ⟨U₁, hU₁, hxU₁, X, hX_on, hXD₁, hXx⟩ := hD1.exists_contMDiffOn_apply_eq ⟨v, hv⟩
    obtain ⟨U₂, hU₂, hxU₂, Y, hY_on, hYD₂, hYx⟩ := hD1.exists_contMDiffOn_apply_eq ⟨w, hw⟩
    obtain ⟨s₀, hs₀_ne⟩ := exists_ne (0 : V x)
    obtain ⟨s, hs_sm, hsx⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ s₀
    have hX1 : ContMDiffAt I I.tangent 1 (T% X) x := hX_on.contMDiffAt (hU₁.mem_nhds hxU₁)
    have hY1 : ContMDiffAt I I.tangent 1 (T% Y) x := hY_on.contMDiffAt (hU₂.mem_nhds hxU₂)
    have hXd : MDiffAt (T% X) x := hX1.mdifferentiableAt (by simp)
    have hYd : MDiffAt (T% Y) x := hY1.mdifferentiableAt (by simp)
    have hsd : MDiffAt (T% s) x := (hs_sm.mdifferentiable (by simp)) x
    have hs2 : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% s) x :=
      (hs_sm.of_le (m := 2) (by simp)).contMDiffAt
    have hcovX_d := mdifferentiableAt_covariantDerivative_apply cov hX1 hs_sm
    have hcovY_d := mdifferentiableAt_covariantDerivative_apply cov hY1 hs_sm
    have hAX := mdifferentiableAt_hermitianGaugeOneForm (F := F) (V := V) (c := c) (β := β) hXd hsd
    have hAY := mdifferentiableAt_hermitianGaugeOneForm (F := F) (V := V) (c := c) (β := β) hYd hsd
    have hcov'X_d :
        MDiffAt (T% (fun y ↦ hermitianGaugeConnection cov c β s y (X y))) x :=
      (mdifferentiableAt_add_section hcovX_d hAX).congr_of_eventuallyEq <|
        Filter.Eventually.of_forall fun _ ↦ rfl
    have hcov'Y_d :
        MDiffAt (T% (fun y ↦ hermitianGaugeConnection cov c β s y (Y y))) x :=
      (mdifferentiableAt_add_section hcovY_d hAY).congr_of_eventuallyEq <|
        Filter.Eventually.of_forall fun _ ↦ rfl
    have hXY : ∀ᶠ y in 𝓝 x, X y ∈ F_fol.distribution y ∧ Y y ∈ F_fol.distribution y := by
      filter_upwards [hU₁.mem_nhds hxU₁, hU₂.mem_nhds hxU₂] with y hy₁ hy₂
      exact ⟨hXD₁ y hy₁, hYD₂ y hy₂⟩
    have hcurv0 := hflat X Y s x hXd hYd hs2 hcov'X_d hcov'Y_d hXY
    have hcurv_eq := curvatureOperator_hermitianGaugeConnection hcov.1 c β hXd hYd hsd
      hcovX_d hcovY_d
    have hpre := hcov.2 X Y s x hXd hYd hs2 hcovX_d hcovY_d
    have hσ0 : SmoothBundleForm.eval₂ σ x (X x) (Y x) = 0 := by
      rw [hXx, hYx]
      exact hF.eval₂_eq_zero hv hw
    rw [hcurv0, hpre, hσ0, mul_zero, zero_smul, zero_add] at hcurv_eq
    have hsmul0 : (c * SmoothBundleForm.eval₂ (mextDerivₗ I 1 β) x v w) •
        (Complex.I • s x) = 0 := by
      simpa only [hXx, hYx] using hcurv_eq.symm
    have hIs_ne : Complex.I • s x ≠ 0 := by
      rw [hsx]
      exact smul_ne_zero Complex.I_ne_zero hs₀_ne
    rcases smul_eq_zero.mp hsmul0 with hmul0 | hIs0
    · exact (mul_eq_zero.mp hmul0).resolve_left hc
    · exact absurd hIs0 hIs_ne
  · intro hβ X Y s x hXd hYd hs2 hcov'X_d hcov'Y_d hXY
    have hsd : MDiffAt (T% s) x := hs2.mdifferentiableAt (by simp)
    have hAX := mdifferentiableAt_hermitianGaugeOneForm (F := F) (V := V) (c := c) (β := β) hXd hsd
    have hAY := mdifferentiableAt_hermitianGaugeOneForm (F := F) (V := V) (c := c) (β := β) hYd hsd
    have hcovX_d : MDiffAt (T% (fun y ↦ cov s y (X y))) x :=
      (mdifferentiableAt_sub_section hcov'X_d hAX).congr_of_eventuallyEq <|
        Filter.Eventually.of_forall fun y ↦
          TotalSpace.ext rfl (by simp [hermitianGaugeConnection_apply])
    have hcovY_d : MDiffAt (T% (fun y ↦ cov s y (Y y))) x :=
      (mdifferentiableAt_sub_section hcov'Y_d hAY).congr_of_eventuallyEq <|
        Filter.Eventually.of_forall fun y ↦
          TotalSpace.ext rfl (by simp [hermitianGaugeConnection_apply])
    rw [curvatureOperator_hermitianGaugeConnection hcov.1 c β hXd hYd hsd hcovX_d hcovY_d,
      hcov.2 X Y s x hXd hYd hs2 hcovX_d hcovY_d,
      hF.eval₂_eq_zero hXY.self_of_nhds.1 hXY.self_of_nhds.2,
      hβ x (X x) (Y x) hXY.self_of_nhds.1 hXY.self_of_nhds.2]
    simp

end LeafwiseFlatnessEquiv

/-! ### 4. Concrete Darboux and Lagrangian-foliation witnesses -/

section Witnesses

private def modelOneForm {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    (α : E₀ → E₀ →L[ℝ] ℝ) (hα : ContDiff ℝ ∞ α) : SmoothForm 𝓘(ℝ, E₀) E₀ ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm ⟨α, fun _ ↦ (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id,
    hα.contMDiff.contMDiffAt.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun _ ↦ by
      refine ContinuousLinearMap.ext fun _ ↦ ?_
      simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
        TangentBundle.symmL_model_space]
      rfl⟩⟩

private theorem modelOneForm_apply {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    (α : E₀ → E₀ →L[ℝ] ℝ) (hα : ContDiff ℝ ∞ α) (x : E₀)
    (v : TangentSpace 𝓘(ℝ, E₀) x) :
    (modelOneForm α hα).val x ![v] = α x v := by
  rw [modelOneForm, SmoothForm.degreeOneEquiv_symm_apply_apply]
  rfl

private theorem mdifferentiableAt_const_tangent {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] (v : E₀) (p : E₀) :
    MDifferentiableAt 𝓘(ℝ, E₀) 𝓘(ℝ, E₀).tangent
      (fun q : E₀ ↦ TotalSpace.mk' E₀ (E := TangentSpace 𝓘(ℝ, E₀)) q v) p :=
  ((contMDiffAt_vectorSpace_iff_contDiffAt (𝕜 := ℝ) (V := fun _ ↦ v) (x := p) (n := 1)).mpr
    contDiffAt_const).mdifferentiableAt one_ne_zero

private theorem eval₂_mextDerivₗ_modelOneForm {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] (α : E₀ → E₀ →L[ℝ] ℝ) (hα : ContDiff ℝ ∞ α)
    (p : E₀) (v w : TangentSpace 𝓘(ℝ, E₀) p) :
    SmoothBundleForm.eval₂ (mextDerivₗ 𝓘(ℝ, E₀) 1 (modelOneForm α hα)) p v w =
      fderiv ℝ (fun q ↦ α q (w : E₀)) p (v : E₀) -
        fderiv ℝ (fun q ↦ α q (v : E₀)) p (w : E₀) := by
  let v₀ : E₀ := v
  let w₀ : E₀ := w
  let X : Π q : E₀, TangentSpace 𝓘(ℝ, E₀) q := fun _ ↦ v₀
  let Y : Π q : E₀, TangentSpace 𝓘(ℝ, E₀) q := fun _ ↦ w₀
  have hX : MDiffAt (T% X) p := mdifferentiableAt_const_tangent v₀ p
  have hY : MDiffAt (T% Y) p := mdifferentiableAt_const_tangent w₀ p
  rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
  change mextDeriv (modelOneForm α hα).val p ![X p, Y p] = _
  have hform : MDifferentiableAt 𝓘(ℝ, E₀) (𝓘(ℝ, E₀).prod 𝓘(ℝ, E₀ [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E₀ [⋀^Fin 1]→L[ℝ] ℝ) y ((modelOneForm α hα).val y)) p :=
    ((modelOneForm α hα).contMDiff p).mdifferentiableAt (by simp)
  rw [TauCeti.mextDeriv_apply_one hform hX hY,
    mlieBracket_const_model_space (𝕜 := ℝ) (F := E₀) v₀ w₀ p]
  have h1 : (fun q : E₀ ↦ ((modelOneForm α hα).val q ![Y q] : ℝ)) = fun q ↦ α q w₀ :=
    funext fun q ↦ modelOneForm_apply α hα q w₀
  have h2 : (fun q : E₀ ↦ ((modelOneForm α hα).val q ![X q] : ℝ)) = fun q ↦ α q v₀ :=
    funext fun q ↦ modelOneForm_apply α hα q v₀
  have h0 : (modelOneForm α hα).val p ![(0 : TangentSpace 𝓘(ℝ, E₀) p)] = 0 := by
    rw [modelOneForm_apply]
    change α p (0 : E₀) = 0
    exact map_zero (α p)
  change mvfderiv 𝓘(ℝ, E₀) (fun q ↦ ((modelOneForm α hα).val q ![Y q] : ℝ)) p v₀ -
      mvfderiv 𝓘(ℝ, E₀) (fun q ↦ ((modelOneForm α hα).val q ![X q] : ℝ)) p w₀ -
      (modelOneForm α hα).val p ![(0 : TangentSpace 𝓘(ℝ, E₀) p)] = _
  rw [h1, h2, h0, sub_zero, mvfderiv_eq_fderiv_apply, mvfderiv_eq_fderiv_apply]

private theorem isComplexCovariantDerivative_trivial {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] :
    IsComplexCovariantDerivative
      (_root_.CovariantDerivative.trivial (I := 𝓘(ℝ, E₀)) (M := E₀) ℂ) := by
  intro σ x v hσ
  have hσ' : MDifferentiableAt 𝓘(ℝ, E₀) 𝓘(ℝ, ℂ) σ x := by
    simpa only [mdifferentiableAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply] using hσ
  have hclm : (fun y ↦ Complex.I • σ y) =
      ((LinearMap.lsmul ℂ ℂ Complex.I).toContinuousLinearMap.restrictScalars ℝ) ∘ σ := rfl
  rw [_root_.CovariantDerivative.trivial_apply, _root_.CovariantDerivative.trivial_apply, hclm]
  exact ((LinearMap.lsmul ℂ ℂ Complex.I).toContinuousLinearMap.restrictScalars
    ℝ).mvfderiv_comp_apply hσ' v

private theorem isHermitianCompatible_trivial {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] :
    IsHermitianCompatible
      (_root_.CovariantDerivative.trivial (I := 𝓘(ℝ, E₀)) (M := E₀) ℂ) := by
  intro σ τ x v hσ hτ
  have hσ' : MDifferentiableAt 𝓘(ℝ, E₀) 𝓘(ℝ, ℂ) σ x := by
    simpa only [mdifferentiableAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply] using hσ
  have hτ' : MDifferentiableAt 𝓘(ℝ, E₀) 𝓘(ℝ, ℂ) τ x := by
    simpa only [mdifferentiableAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply] using hτ
  rw [_root_.CovariantDerivative.trivial_apply, _root_.CovariantDerivative.trivial_apply]
  exact TauCeti.mvfderiv_inner_apply hσ' hτ' v

private theorem curvatureOperator_trivial_eq_zero {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] {X Y : Π x : E₀, TangentSpace 𝓘(ℝ, E₀) x}
    {s : Π x : E₀, Bundle.Trivial E₀ ℂ x} {x : E₀}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hs : ContMDiffAt 𝓘(ℝ, E₀) (𝓘(ℝ, E₀).prod 𝓘(ℝ, ℂ)) 2 (T% s) x) :
    CovariantDerivative.curvatureOperator
        (_root_.CovariantDerivative.trivial (I := 𝓘(ℝ, E₀)) (M := E₀) ℂ) X Y s x = 0 := by
  have hs' : ContMDiffAt 𝓘(ℝ, E₀) 𝓘(ℝ, ℂ) 2 s x := by
    simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply] using hs
  have hcomm := mvfderiv_mlieBracket (𝕜 := ℝ) (I := 𝓘(ℝ, E₀)) (F := ℂ) (n := 2) hs'
    (by rw [minSmoothness_of_isRCLikeNormedField]) hX hY
  simp only [CovariantDerivative.curvatureOperator_apply, _root_.CovariantDerivative.trivial_apply]
  rw [hcomm]
  abel

private theorem contMDiffCovariantDerivative_hermitianGaugeConnection_trivial {E₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    (c : ℝ) (β : SmoothForm 𝓘(ℝ, E₀) E₀ ℝ 1) :
    _root_.CovariantDerivative.ContMDiffCovariantDerivative
      (hermitianGaugeConnection
        (_root_.CovariantDerivative.trivial (I := 𝓘(ℝ, E₀)) (M := E₀) ℂ) c β) ∞ where
  contMDiff.contMDiff {σ} hσ := by
    rw [contMDiffOn_univ] at hσ ⊢
    have htriv : ContMDiff 𝓘(ℝ, E₀) (𝓘(ℝ, E₀).prod 𝓘(ℝ, E₀ →L[ℝ] ℂ)) ∞
        (fun x ↦ TotalSpace.mk' (E₀ →L[ℝ] ℂ)
          (E := fun y : E₀ ↦ TangentSpace 𝓘(ℝ, E₀) y →L[ℝ] Bundle.Trivial E₀ ℂ y) x
          (_root_.CovariantDerivative.trivial (I := 𝓘(ℝ, E₀)) (M := E₀) ℂ σ x)) :=
      contMDiffOn_univ.mp
        (_root_.CovariantDerivative.ContMDiffCovariantDerivative.contMDiff.contMDiff
          hσ.contMDiffOn)
    have hf : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, ℂ) ∞ σ := fun x ↦ by
      have hx := hσ x
      simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
        Trivial.trivialization_apply] using hx.of_le (by simp)
    have hβ_pt (v : E₀) : ContDiff ℝ ∞ (fun x : E₀ ↦ SmoothForm.degreeOneEquiv β x v) := by
      let v_vf : Π q : E₀, TangentSpace 𝓘(ℝ, E₀) q := fun _ ↦ v
      have hv_const : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, E₀).tangent ∞ (T% v_vf) := fun q ↦
        (contMDiffAt_vectorSpace_iff_contDiffAt (𝕜 := ℝ) (V := fun _ ↦ v) (x := q) (n := ∞)).mpr
          contDiffAt_const
      have hsect : ContMDiff 𝓘(ℝ, E₀) (𝓘(ℝ, E₀).prod 𝓘(ℝ, ℝ)) ∞
          (fun x ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial E₀ ℝ) x
            (SmoothForm.degreeOneEquiv β x (v_vf x))) :=
        ((SmoothForm.degreeOneEquiv β).contMDiff).clm_bundle_apply hv_const
      have hsect' : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, ℝ) ∞
          (fun x : E₀ ↦ SmoothForm.degreeOneEquiv β x v) := fun x ↦ by
        simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
          Trivial.trivialization_apply] using hsect x
      exact hsect'.contDiff
    let Φ : E₀ → (E₀ →L[ℝ] ℂ) := fun x ↦
      hermitianGaugeOneForm (V := Bundle.Trivial E₀ ℂ) c β x (σ x)
    have hΦ : ContDiff ℝ ∞ Φ := contDiff_clm_apply_iff.mpr fun v ↦ by
      have hv : (fun x : E₀ ↦ Φ x v) =
          fun x : E₀ ↦ (c * SmoothForm.degreeOneEquiv β x v) • (Complex.I • σ x) :=
        funext fun x ↦ by
          let vₜ : TangentSpace 𝓘(ℝ, E₀) x := v
          change hermitianGaugeOneForm (V := Bundle.Trivial E₀ ℂ) c β x (σ x) vₜ =
            (c * SmoothForm.degreeOneEquiv β x vₜ) • (Complex.I • σ x)
          rw [hermitianGaugeOneForm_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
      rw [hv]
      exact (contDiff_const.mul (hβ_pt v)).smul (hf.contDiff.const_smul Complex.I)
    exact fun x ↦ (htriv x).add_section <| (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id,
      hΦ.contMDiff.contMDiffAt.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun _ ↦ by
        refine ContinuousLinearMap.ext fun _ ↦ ?_
        simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
          Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
          TangentBundle.symmL_model_space]
        rfl⟩

private theorem isPrequantumConnection_hermitianGaugeConnection_trivial {E₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    (β : SmoothForm 𝓘(ℝ, E₀) E₀ ℝ 1) (σ : SmoothTwoForm 𝓘(ℝ, E₀) E₀) (c : ℝ)
    (hβ : ∀ (x : E₀) (v w : TangentSpace 𝓘(ℝ, E₀) x),
      SmoothBundleForm.eval₂ (mextDerivₗ 𝓘(ℝ, E₀) 1 β) x v w =
        -SmoothBundleForm.eval₂ σ x v w) :
    IsPrequantumConnection
      (hermitianGaugeConnection
        (_root_.CovariantDerivative.trivial (I := 𝓘(ℝ, E₀)) (M := E₀) ℂ) c β)
      σ c := by
  let cov := hermitianGaugeConnection
    (_root_.CovariantDerivative.trivial (I := 𝓘(ℝ, E₀)) (M := E₀) ℂ) c β
  refine ⟨isComplexCovariantDerivative_hermitianGaugeConnection
      isComplexCovariantDerivative_trivial c β, ?_⟩
  intro X Y s p hX hY hs2 hXσ hYσ
  have hsd : MDifferentiableAt 𝓘(ℝ, E₀) (𝓘(ℝ, E₀).prod 𝓘(ℝ, ℂ)) (T% s) p :=
    hs2.mdifferentiableAt (by simp)
  have hAX := mdifferentiableAt_hermitianGaugeOneForm
    (F := ℂ) (V := Bundle.Trivial E₀ ℂ) (c := c) (β := β) hX hsd
  have hAY := mdifferentiableAt_hermitianGaugeOneForm
    (F := ℂ) (V := Bundle.Trivial E₀ ℂ) (c := c) (β := β) hY hsd
  have htrivX : MDifferentiableAt 𝓘(ℝ, E₀) (𝓘(ℝ, E₀).prod 𝓘(ℝ, ℂ))
      (T% (fun y ↦ _root_.CovariantDerivative.trivial (I := 𝓘(ℝ, E₀)) (M := E₀) ℂ s y (X y)))
      p :=
    (mdifferentiableAt_sub_section hXσ hAX).congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun y ↦
        TotalSpace.ext rfl (by simp [hermitianGaugeConnection_apply])
  have htrivY : MDifferentiableAt 𝓘(ℝ, E₀) (𝓘(ℝ, E₀).prod 𝓘(ℝ, ℂ))
      (T% (fun y ↦ _root_.CovariantDerivative.trivial (I := 𝓘(ℝ, E₀)) (M := E₀) ℂ s y (Y y)))
      p :=
    (mdifferentiableAt_sub_section hYσ hAY).congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun y ↦
        TotalSpace.ext rfl (by simp [hermitianGaugeConnection_apply])
  change CovariantDerivative.curvatureOperator cov X Y s p = _
  rw [show cov = hermitianGaugeConnection
      (_root_.CovariantDerivative.trivial (I := 𝓘(ℝ, E₀)) (M := E₀) ℂ) c β from rfl,
    curvatureOperator_hermitianGaugeConnection isComplexCovariantDerivative_trivial c β
      hX hY hsd htrivX htrivY,
    curvatureOperator_trivial_eq_zero hX hY hs2, zero_add, hβ p (X p) (Y p), mul_neg, neg_mul]

/-- The Darboux one-form `y dx` on `ℝ × ℝ`. -/
def darbouxGaugeForm : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 :=
  modelOneForm (fun p : ℝ × ℝ ↦ p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)
    (contDiff_snd.smul contDiff_const)

/-- Evaluation of `SymplecticGeometry.darbouxGaugeForm` on a tangent vector. -/
@[simp, grind =]
theorem darbouxGaugeForm_apply (p : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    darbouxGaugeForm.val p ![v] = p.2 * v.1 := by
  rw [darbouxGaugeForm, modelOneForm_apply]
  rfl

/-- The canonical Hermitian prequantum connection `∇ = d + i y dx` on `Bundle.Trivial (ℝ × ℝ) ℂ`
for `(stdSymplecticForm.constSmooth, 1)`. -/
def darbouxPrequantumConnection :
    _root_.CovariantDerivative 𝓘(ℝ, ℝ × ℝ) ℂ (Bundle.Trivial (ℝ × ℝ) ℂ) :=
  hermitianGaugeConnection
    (_root_.CovariantDerivative.trivial (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) ℂ) 1 darbouxGaugeForm

/-- Definitional unfolding of `SymplecticGeometry.darbouxPrequantumConnection`. -/
theorem darbouxPrequantumConnection_def :
    darbouxPrequantumConnection =
      hermitianGaugeConnection
        (_root_.CovariantDerivative.trivial (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) ℂ)
        1 darbouxGaugeForm := by rfl

/-- Pointwise evaluation of `SymplecticGeometry.darbouxPrequantumConnection`. -/
@[simp, grind =]
theorem darbouxPrequantumConnection_apply (σ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    darbouxPrequantumConnection σ p v =
      mvfderiv 𝓘(ℝ, ℝ × ℝ) σ p v + (p.2 * v.1) • (Complex.I • σ p) := by
  simp [darbouxPrequantumConnection, _root_.CovariantDerivative.trivial_apply]

/-- `SymplecticGeometry.darbouxPrequantumConnection` is a `C^∞` covariant derivative. -/
theorem contMDiffCovariantDerivative_darbouxPrequantumConnection :
    _root_.CovariantDerivative.ContMDiffCovariantDerivative darbouxPrequantumConnection ∞ :=
  contMDiffCovariantDerivative_hermitianGaugeConnection_trivial 1 darbouxGaugeForm

/-- `SymplecticGeometry.darbouxPrequantumConnection` is Hermitian-compatible. -/
theorem isHermitianCompatible_darbouxPrequantumConnection :
    IsHermitianCompatible darbouxPrequantumConnection :=
  isHermitianCompatible_hermitianGaugeConnection isHermitianCompatible_trivial 1 darbouxGaugeForm

/-- The exterior derivative of `darbouxGaugeForm = y dx` is `-stdSymplecticForm.constSmooth`. -/
theorem eval₂_mextDerivₗ_darbouxGaugeForm (p : ℝ × ℝ)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    SmoothBundleForm.eval₂ (mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 darbouxGaugeForm) p v w =
      -SmoothBundleForm.eval₂ (stdSymplecticForm (V := ℝ)).constSmooth p v w := by
  rw [darbouxGaugeForm, eval₂_mextDerivₗ_modelOneForm]
  let v₀ : ℝ × ℝ := v
  let w₀ : ℝ × ℝ := w
  change fderiv ℝ (fun q : ℝ × ℝ ↦ (q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) w₀) p v₀ -
      fderiv ℝ (fun q : ℝ × ℝ ↦ (q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) v₀) p w₀ =
    -SmoothBundleForm.eval₂ (stdSymplecticForm (V := ℝ)).constSmooth p v₀ w₀
  simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
  rw [(hasFDerivAt_snd.mul_const w₀.1).fderiv, (hasFDerivAt_snd.mul_const v₀.1).fderiv,
    SymplecticForm.constSmooth_apply]
  simp [stdSymplecticForm_apply]
  ring

/-- `SymplecticGeometry.darbouxPrequantumConnection` is a level-`1` prequantum connection for
`stdSymplecticForm.constSmooth` on `ℝ × ℝ`. -/
theorem isPrequantumConnection_darbouxPrequantumConnection :
    IsPrequantumConnection darbouxPrequantumConnection
      (stdSymplecticForm (V := ℝ)).constSmooth 1 :=
  isPrequantumConnection_hermitianGaugeConnection_trivial darbouxGaugeForm _ 1
    eval₂_mextDerivₗ_darbouxGaugeForm

/-- The closed exact one-form `x dx` on `ℝ × ℝ`. -/
def darbouxClosedGaugeOneForm : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 :=
  modelOneForm (fun p : ℝ × ℝ ↦ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)
    (contDiff_fst.smul contDiff_const)

/-- Evaluation of `SymplecticGeometry.darbouxClosedGaugeOneForm`. -/
@[simp, grind =]
theorem darbouxClosedGaugeOneForm_apply (p : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    darbouxClosedGaugeOneForm.val p ![v] = p.1 * v.1 := by
  rw [darbouxClosedGaugeOneForm, modelOneForm_apply]
  rfl

/-- `darbouxClosedGaugeOneForm = x dx` is closed: `d(x dx) = 0`. -/
@[simp]
theorem mextDerivₗ_darbouxClosedGaugeOneForm :
    mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 darbouxClosedGaugeOneForm = 0 := by
  ext p v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, ← SmoothBundleForm.eval₂_apply, darbouxClosedGaugeOneForm,
    eval₂_mextDerivₗ_modelOneForm]
  let v₀ : ℝ × ℝ := v 0
  let v₁ : ℝ × ℝ := v 1
  change fderiv ℝ (fun q : ℝ × ℝ ↦ (q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) v₁) p v₀ -
      fderiv ℝ (fun q : ℝ × ℝ ↦ (q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) v₀) p v₁ = 0
  simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
  rw [(hasFDerivAt_fst.mul_const v₁.1).fderiv, (hasFDerivAt_fst.mul_const v₀.1).fderiv]
  simp [mul_comm]

/-- Shifting `darbouxPrequantumConnection` by `darbouxClosedGaugeOneForm` is leafwise flat along
`horizontalProdFoliation`. -/
theorem isLeafwiseFlatAlong_darbouxClosed_horizontal :
    IsLeafwiseFlatAlong
      (hermitianGaugeConnection darbouxPrequantumConnection 1 darbouxClosedGaugeOneForm)
      horizontalProdFoliation.distribution := by
  have := contMDiffCovariantDerivative_darbouxPrequantumConnection
  rw [isLeafwiseFlatAlong_hermitianGaugeConnection_iff isLagrangianFoliation_horizontalProdFoliation
    one_ne_zero isPrequantumConnection_darbouxPrequantumConnection]
  intro p v w _ _
  rw [mextDerivₗ_darbouxClosedGaugeOneForm, SmoothBundleForm.eval₂_apply]
  simp

/-- Shifting `darbouxPrequantumConnection` by `darbouxClosedGaugeOneForm` is leafwise flat along
`verticalProdFoliation`. -/
theorem isLeafwiseFlatAlong_darbouxClosed_vertical :
    IsLeafwiseFlatAlong
      (hermitianGaugeConnection darbouxPrequantumConnection 1 darbouxClosedGaugeOneForm)
      verticalProdFoliation.distribution := by
  have := contMDiffCovariantDerivative_darbouxPrequantumConnection
  rw [isLeafwiseFlatAlong_hermitianGaugeConnection_iff isLagrangianFoliation_verticalProdFoliation
    one_ne_zero isPrequantumConnection_darbouxPrequantumConnection]
  intro p v w _ _
  rw [mextDerivₗ_darbouxClosedGaugeOneForm, SmoothBundleForm.eval₂_apply]
  simp

/-- The non-closed one-form `-x dy` on `ℝ × ℝ`, whose exterior derivative equals `-ω₀`. -/
def darbouxNonClosedGaugeOneForm : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 :=
  modelOneForm (fun p : ℝ × ℝ ↦ (-p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (contDiff_fst.neg.smul contDiff_const)

/-- Evaluation of `SymplecticGeometry.darbouxNonClosedGaugeOneForm`. -/
@[simp, grind =]
theorem darbouxNonClosedGaugeOneForm_apply (p : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    darbouxNonClosedGaugeOneForm.val p ![v] = -(p.1 * v.2) := by
  rw [darbouxNonClosedGaugeOneForm, modelOneForm_apply]
  exact neg_mul p.1 (v : ℝ × ℝ).2

/-- Shifting `darbouxPrequantumConnection` by `darbouxNonClosedGaugeOneForm = -x dy` fails to be
flat along `⊤`: at `(0, 0)` on `((1, 0), (0, 1))`, its curvature evaluates to `-2 i`. -/
theorem not_isLeafwiseFlatAlong_darbouxNonClosed_top :
    ¬ IsLeafwiseFlatAlong
        (hermitianGaugeConnection darbouxPrequantumConnection 1 darbouxNonClosedGaugeOneForm)
        (fun _ : ℝ × ℝ ↦ ⊤) := by
  intro hflat
  let X : Π q : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q := fun _ ↦ (1, 0)
  let Y : Π q : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q := fun _ ↦ (0, 1)
  let s : Π q : ℝ × ℝ, Bundle.Trivial (ℝ × ℝ) ℂ q := fun _ ↦ (1 : ℂ)
  have hX : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent (T% X) (0, 0) :=
    mdifferentiableAt_const_tangent ((1, 0) : ℝ × ℝ) (0, 0)
  have hY : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent (T% Y) (0, 0) :=
    mdifferentiableAt_const_tangent ((0, 1) : ℝ × ℝ) (0, 0)
  have hs2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℂ)) 2 (T% s) (0, 0) := by
    rw [contMDiffAt_section_iff]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply]
    exact contMDiffAt_const
  have hsd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℂ)) (T% s) (0, 0) :=
    hs2.mdifferentiableAt (by simp)
  have hcovX_d : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℂ))
      (T% (fun y ↦ darbouxPrequantumConnection s y (X y))) (0, 0) := by
    have heq : (fun y : ℝ × ℝ ↦ (darbouxPrequantumConnection s y (X y) : ℂ)) =
        fun y : ℝ × ℝ ↦ (y.2 : ℂ) * Complex.I := by
      funext y
      change darbouxPrequantumConnection (fun _ ↦ (1 : ℂ)) y (X y) = _
      rw [darbouxPrequantumConnection_apply, mvfderiv_const, zero_apply, zero_add]
      simp [X, Complex.real_smul]
    rw [mdifferentiableAt_section_iff]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply, heq]
    have hsnd_cd : ContDiff ℝ 1 (fun y : ℝ × ℝ ↦ (y.2 : ℂ) * Complex.I) :=
      ((Complex.ofRealCLM.contDiff (n := 1)).comp contDiff_snd).mul contDiff_const
    exact hsnd_cd.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero
  have hcovY_d : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℂ))
      (T% (fun y ↦ darbouxPrequantumConnection s y (Y y))) (0, 0) := by
    have heq : (fun y : ℝ × ℝ ↦ (darbouxPrequantumConnection s y (Y y) : ℂ)) =
        fun _ ↦ (0 : ℂ) := by
      funext y
      change darbouxPrequantumConnection (fun _ ↦ (1 : ℂ)) y (Y y) = 0
      rw [darbouxPrequantumConnection_apply, mvfderiv_const, zero_apply, zero_add]
      simp [Y]
    rw [mdifferentiableAt_section_iff]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply, heq]
    exact mdifferentiableAt_const
  have hAX := mdifferentiableAt_hermitianGaugeOneForm
    (F := ℂ) (V := Bundle.Trivial (ℝ × ℝ) ℂ) (c := 1) (β := darbouxNonClosedGaugeOneForm) hX hsd
  have hAY := mdifferentiableAt_hermitianGaugeOneForm
    (F := ℂ) (V := Bundle.Trivial (ℝ × ℝ) ℂ) (c := 1) (β := darbouxNonClosedGaugeOneForm) hY hsd
  have hcov'X_d : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℂ))
      (T% (fun y ↦ hermitianGaugeConnection darbouxPrequantumConnection 1
        darbouxNonClosedGaugeOneForm s y (X y))) (0, 0) :=
    (mdifferentiableAt_add_section hcovX_d hAX).congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun _ ↦ rfl
  have hcov'Y_d : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℂ))
      (T% (fun y ↦ hermitianGaugeConnection darbouxPrequantumConnection 1
        darbouxNonClosedGaugeOneForm s y (Y y))) (0, 0) :=
    (mdifferentiableAt_add_section hcovY_d hAY).congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun _ ↦ rfl
  have h0 := hflat X Y s (0, 0) hX hY hs2 hcov'X_d hcov'Y_d
    (Filter.Eventually.of_forall fun _ ↦ ⟨trivial, trivial⟩)
  rw [curvatureOperator_hermitianGaugeConnection
      isPrequantumConnection_darbouxPrequantumConnection.1 1 darbouxNonClosedGaugeOneForm
      hX hY hsd hcovX_d hcovY_d,
    isPrequantumConnection_darbouxPrequantumConnection.2 X Y s (0, 0) hX hY hs2 hcovX_d hcovY_d]
    at h0
  have hd_nc : SmoothBundleForm.eval₂ (mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 darbouxNonClosedGaugeOneForm)
      (0, 0) (X (0, 0)) (Y (0, 0)) = -1 := by
    rw [darbouxNonClosedGaugeOneForm, eval₂_mextDerivₗ_modelOneForm]
    have h1 : (fun q : ℝ × ℝ ↦ ((-q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1)) =
        fun q : ℝ × ℝ ↦ -q.1 := funext fun q ↦ by simp [smul_apply]
    have h2 : (fun q : ℝ × ℝ ↦ ((-q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0)) =
        fun _ ↦ (0 : ℝ) := funext fun q ↦ by simp [smul_apply]
    have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ -q.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_fst.neg
    change fderiv ℝ (fun q : ℝ × ℝ ↦ ((-q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1)) (0, 0)
        (1, 0) -
      fderiv ℝ (fun q : ℝ × ℝ ↦ ((-q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0)) (0, 0)
        (0, 1) = -1
    rw [h1, h2, fderiv_const_apply, zero_apply, sub_zero, hd.fderiv]
    simp
  have hω : SmoothBundleForm.eval₂ (stdSymplecticForm (V := ℝ)).constSmooth (0, 0)
      (X (0, 0)) (Y (0, 0)) = 1 := by
    change SmoothBundleForm.eval₂ (stdSymplecticForm (V := ℝ)).constSmooth (0, 0)
      ((1, 0) : ℝ × ℝ) ((0, 1) : ℝ × ℝ) = 1
    rw [SymplecticForm.constSmooth_apply]
    simp [stdSymplecticForm_apply]
  rw [hd_nc, hω] at h0
  change ((-1 * 1 : ℝ) • (Complex.I • (1 : ℂ)) + (1 * -1 : ℝ) • (Complex.I • (1 : ℂ)) : ℂ) = 0
    at h0
  simp only [mul_one, one_mul, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one,
    smul_eq_mul] at h0
  have hI : (-2 : ℂ) * Complex.I = 0 := by linear_combination h0
  exact (mul_ne_zero (by norm_num) Complex.I_ne_zero) hI

/-- The rank-`2` horizontal Lagrangian foliation of `(ℝ × ℝ) × (ℝ × ℝ)` with leaves spanned by
`∂_{x₁}` and `∂_{x₂}`. -/
def prodHorizontalLagrangianFoliation :
    Foliation 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ∞ ((ℝ × ℝ) × (ℝ × ℝ))
      (Module.finrank ℝ (((⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ)).prod
        ((⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ)))) :=
  Foliation.ofSubmodule
    ((((⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ)).prod
      ((⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ))) : Submodule ℝ ((ℝ × ℝ) × (ℝ × ℝ)))
    (n := ∞) (by simp)

/-- `prodHorizontalLagrangianFoliation` is a real polarization for
`(stdSymplecticForm.prod stdSymplecticForm).constSmooth`. -/
theorem isRealPolarization_prodHorizontalLagrangianFoliation :
    IsRealPolarization (n := ∞)
      (SymplecticForm.isSymplectic_constSmooth
        ((stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ)))).isNondegenerate
      prodHorizontalLagrangianFoliation := by
  rw [isRealPolarization_iff, isLagrangianFoliation_def]
  intro x
  rw [SymplecticForm.isNondegenerate_constSmooth_symplecticFormAt,
    prodHorizontalLagrangianFoliation, Foliation.ofSubmodule_distribution]
  exact (SymplecticForm.isLagrangian_prod_top_bot (V := ℝ)).prod
    (SymplecticForm.isLagrangian_prod_top_bot (V := ℝ))

/-- The Darboux one-form `y₁ dx₁ + y₂ dx₂` on `(ℝ × ℝ) × (ℝ × ℝ)`. -/
def prodDarbouxGaugeForm : SmoothForm 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ((ℝ × ℝ) × (ℝ × ℝ)) ℝ 1 :=
  modelOneForm
    (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      p.1.2 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) +
        p.2.2 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)))
    ((contDiff_fst.snd.smul contDiff_const).add (contDiff_snd.snd.smul contDiff_const))

/-- Evaluation of `SymplecticGeometry.prodDarbouxGaugeForm`. -/
@[simp, grind =]
theorem prodDarbouxGaugeForm_apply (p : (ℝ × ℝ) × (ℝ × ℝ))
    (v : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) p) :
    prodDarbouxGaugeForm.val p ![v] = p.1.2 * v.1.1 + p.2.2 * v.2.1 := by
  rw [prodDarbouxGaugeForm, modelOneForm_apply]
  rfl

/-- The canonical prequantum connection on `Bundle.Trivial ((ℝ × ℝ) × (ℝ × ℝ)) ℂ`. -/
def prodDarbouxPrequantumConnection :
    _root_.CovariantDerivative 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ℂ
      (Bundle.Trivial ((ℝ × ℝ) × (ℝ × ℝ)) ℂ) :=
  hermitianGaugeConnection
    (_root_.CovariantDerivative.trivial (I := 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)))
      (M := (ℝ × ℝ) × (ℝ × ℝ)) ℂ)
    1 prodDarbouxGaugeForm

/-- Definitional unfolding of `SymplecticGeometry.prodDarbouxPrequantumConnection`. -/
theorem prodDarbouxPrequantumConnection_def :
    prodDarbouxPrequantumConnection =
      hermitianGaugeConnection
        (_root_.CovariantDerivative.trivial (I := 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)))
          (M := (ℝ × ℝ) × (ℝ × ℝ)) ℂ)
        1 prodDarbouxGaugeForm := by rfl

/-- `SymplecticGeometry.prodDarbouxPrequantumConnection` is a level-`1` prequantum connection for
`(stdSymplecticForm.prod stdSymplecticForm).constSmooth`. -/
theorem isPrequantumConnection_prodDarbouxPrequantumConnection :
    IsPrequantumConnection prodDarbouxPrequantumConnection
      ((stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ))).constSmooth 1 := by
  refine isPrequantumConnection_hermitianGaugeConnection_trivial prodDarbouxGaugeForm _ 1
    fun p v w ↦ ?_
  rw [prodDarbouxGaugeForm, eval₂_mextDerivₗ_modelOneForm]
  let v₀ : (ℝ × ℝ) × (ℝ × ℝ) := v
  let w₀ : (ℝ × ℝ) × (ℝ × ℝ) := w
  let π₁₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let π₂₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  let π₁₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let π₂₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  have hf (u : (ℝ × ℝ) × (ℝ × ℝ)) :
      fderiv ℝ (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (q.1.2 • π₁₁ + q.2.2 • π₂₁) u) p =
        u.1.1 • π₁₂ + u.2.1 • π₂₂ := by
    have heq : (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (q.1.2 • π₁₁ + q.2.2 • π₂₁) u) =
        fun q ↦ q.1.2 * u.1.1 + q.2.2 * u.2.1 :=
      funext fun q ↦ by simp [π₁₁, π₂₁, add_apply, smul_apply]
    have h1 : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ q.1.2 * u.1.1) (u.1.1 • π₁₂) p :=
      (hasFDerivAt_snd.comp p (hasFDerivAt_fst :
        HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) p)).mul_const u.1.1
    have h2 : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ q.2.2 * u.2.1) (u.2.1 • π₂₂) p :=
      (hasFDerivAt_snd.comp p (hasFDerivAt_snd :
        HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)) p)).mul_const u.2.1
    exact heq ▸ (h1.add h2).fderiv
  change fderiv ℝ (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (q.1.2 • π₁₁ + q.2.2 • π₂₁) w₀) p v₀ -
      fderiv ℝ (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (q.1.2 • π₁₁ + q.2.2 • π₂₁) v₀) p w₀ =
    -SmoothBundleForm.eval₂
      ((stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ))).constSmooth p v₀ w₀
  rw [hf w₀, hf v₀, SymplecticForm.constSmooth_apply]
  simp [π₁₂, π₂₂, SymplecticForm.prod_apply, stdSymplecticForm_apply]
  ring

/-- The cross one-form `x₁ dx₂` on `(ℝ × ℝ) × (ℝ × ℝ)`, which has `d(x₁ dx₂) = dx₁ ∧ dx₂ ≠ 0`
along `prodHorizontalLagrangianFoliation`. -/
def prodCrossGaugeOneForm : SmoothForm 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ((ℝ × ℝ) × (ℝ × ℝ)) ℝ 1 :=
  modelOneForm
    (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      p.1.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)))
    (contDiff_fst.fst.smul contDiff_const)

/-- Evaluation of `SymplecticGeometry.prodCrossGaugeOneForm`. -/
@[simp, grind =]
theorem prodCrossGaugeOneForm_apply (p : (ℝ × ℝ) × (ℝ × ℝ))
    (v : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) p) :
    prodCrossGaugeOneForm.val p ![v] = p.1.1 * v.2.1 := by
  rw [prodCrossGaugeOneForm, modelOneForm_apply]
  rfl

/-- Shifting `prodDarbouxPrequantumConnection` by `x₁ dx₂` breaks leafwise flatness along the
rank-`2` horizontal Lagrangian foliation `prodHorizontalLagrangianFoliation`. -/
theorem not_isLeafwiseFlatAlong_prodDarbouxNonClosed_horizontal :
    ¬ IsLeafwiseFlatAlong
        (hermitianGaugeConnection prodDarbouxPrequantumConnection 1 prodCrossGaugeOneForm)
        prodHorizontalLagrangianFoliation.distribution := by
  have : _root_.CovariantDerivative.ContMDiffCovariantDerivative
      prodDarbouxPrequantumConnection ∞ :=
    contMDiffCovariantDerivative_hermitianGaugeConnection_trivial 1 prodDarbouxGaugeForm
  rw [isLeafwiseFlatAlong_hermitianGaugeConnection_iff
    isRealPolarization_prodHorizontalLagrangianFoliation one_ne_zero
    isPrequantumConnection_prodDarbouxPrequantumConnection]
  intro h
  let p₀ : (ℝ × ℝ) × (ℝ × ℝ) := 0
  let u₁ : (ℝ × ℝ) × (ℝ × ℝ) := ((1, 0), (0, 0))
  let u₃ : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 0), (1, 0))
  let e₁ : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) p₀ := u₁
  let e₃ : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) p₀ := u₃
  have he₁ : e₁ ∈ prodHorizontalLagrangianFoliation.distribution p₀ := by
    rw [prodHorizontalLagrangianFoliation, Foliation.ofSubmodule_distribution]
    exact ⟨⟨trivial, rfl⟩, ⟨trivial, rfl⟩⟩
  have he₃ : e₃ ∈ prodHorizontalLagrangianFoliation.distribution p₀ := by
    rw [prodHorizontalLagrangianFoliation, Foliation.ofSubmodule_distribution]
    exact ⟨⟨trivial, rfl⟩, ⟨trivial, rfl⟩⟩
  have h1 := h p₀ e₁ e₃ he₁ he₃
  rw [prodCrossGaugeOneForm, eval₂_mextDerivₗ_modelOneForm] at h1
  let π₂₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  change fderiv ℝ (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (q.1.1 • π₂₁) u₃) p₀ u₁ -
      fderiv ℝ (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (q.1.1 • π₂₁) u₁) p₀ u₃ = 0 at h1
  have hf1 : (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (q.1.1 • π₂₁) u₃) = fun q ↦ q.1.1 :=
    funext fun q ↦ by simp [π₂₁, u₃, smul_apply]
  have hf2 : (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (q.1.1 • π₂₁) u₁) = fun _ ↦ (0 : ℝ) :=
    funext fun q ↦ by simp [π₂₁, u₁, smul_apply]
  have hd_fst : fderiv ℝ (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ q.1.1) p₀ =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) :=
    (hasFDerivAt_fst.comp p₀ (hasFDerivAt_fst :
      HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) p₀)).fderiv
  rw [hf1, hf2, fderiv_const_apply, zero_apply, sub_zero, hd_fst] at h1
  simp [u₁] at h1

end Witnesses

end SymplecticGeometry
