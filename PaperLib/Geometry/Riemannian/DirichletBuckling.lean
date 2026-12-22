module


public import PaperLib.Analysis.Spectral.FormPerturbation
public import PaperLib.Geometry.Riemannian.IsometryLaplacian
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Bochner.Integral
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Variational Dirichlet and Clamped Buckling Eigenvalues on Riemannian Domains

Canonical variational theory for Dirichlet Laplacian eigenvalues (`λ_{k+1}(Ω)`) and clamped
buckling eigenvalues (`Λ_{k+1}(Ω)`) on an open subset `Ω : TopologicalSpace.Opens M` of a smooth
boundaryless Riemannian manifold `(M, g)`:

1. **Compactly supported smooth test functions** (`SmoothCompactSupport I Ω`):
   submodule `smoothCompactSupport I Ω : Submodule ℝ C^∞⟮I, M; ℝ⟯` of smooth functions with
   `HasCompactSupport u ∧ tsupport u ⊆ (Ω : Set M)`, equipped with the five symmetric bilinear
   forms `massBilinForm`, `dirichletBilinForm`, `bucklingBilinForm`, `ricciGradBilinForm`, and
   `hessianBilinForm := bucklingBilinForm - ricciGradBilinForm`, Green's first identity,
   Cauchy–Schwarz `(D(u, u))² ≤ M(u, u) B(u, u)`, and the integrated Reilly identity
   `hessianBilinForm I Ω u u = ∫ |Hess u|² dV`.
2. **Canonical Sobolev completions** `SobolevH10 I Ω` (`H¹₀(Ω)`) and `SobolevH20 I Ω` (`H²₀(Ω)`):
   built via `UniformSpace.Completion` following `TauCeti.Manifold.SobolevH1` without assuming
   compactness of `M`, with injective value maps `toLp`, `toH10` and continuous bilinear forms
   `massForm`, `dirichletForm`, `bucklingForm`, `ricciGradForm`, and `hessianForm`.
3. **Variational eigenvalues and smooth density reduction** (`dirichletEigenvalue`,
   `bucklingEigenvalue`, `hessianBucklingEigenvalue`, 0-indexed): density reduction to
   `SmoothCompactSupport I Ω` and domain monotonicity. standard Lean axioms `H²` coercivity,
   universal
   comparison, constant-curvature Hessian shift, constant metric rescaling, Riemannian isometry
   invariance, metric-perturbation continuity, and 1D witnesses live in
   `PaperLib.Geometry.Riemannian.DirichletBucklingPerturbation`.

## References

* Davide Buoso, Vladimir Lotoreichik, *A note on the failure of Payne's inequality on manifolds
  with boundary*, arXiv:2610.20097 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative MeasureTheory Set TopologicalSpace
open LinearMap (BilinForm)
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### Section 1: Compactly Supported Smooth Functions and Canonical Bilinear Forms -/

section SmoothCompactSupportDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Smooth real functions on `M` with compact support contained in `Ω : Opens M`. -/
def smoothCompactSupport (Ω : Opens M) : Submodule ℝ C^∞⟮I, M; ℝ⟯ where
  carrier := {u | HasCompactSupport (u : M → ℝ) ∧ tsupport (u : M → ℝ) ⊆ (Ω : Set M)}
  add_mem' {u v} hu hv :=
    ⟨hu.1.add hv.1, (tsupport_add (u : M → ℝ) (v : M → ℝ)).trans (union_subset hu.2 hv.2)⟩
  zero_mem' := ⟨HasCompactSupport.zero, by simp [tsupport_zero]⟩
  smul_mem' c {u} hu :=
    ⟨hu.1.smul_left, (tsupport_smul_subset_right (fun _ : M ↦ c) (u : M → ℝ)).trans hu.2⟩

/-- Type abbreviation for elements of `smoothCompactSupport I Ω`. -/
abbrev SmoothCompactSupport (Ω : Opens M) : Type _ := smoothCompactSupport I Ω

variable {I} {Ω : Opens M}

@[simp] lemma mem_smoothCompactSupport_iff {u : C^∞⟮I, M; ℝ⟯} :
    u ∈ smoothCompactSupport I Ω ↔
      HasCompactSupport (u : M → ℝ) ∧ tsupport (u : M → ℝ) ⊆ (Ω : Set M) := (Iff.rfl)

instance : DFunLike (SmoothCompactSupport I Ω) M (fun _ ↦ ℝ) where
  coe u := (u.val : M → ℝ)
  coe_injective _ _ h := Subtype.ext (DFunLike.ext _ _ (congrFun h))

/-- Construct an element of `SmoothCompactSupport I Ω` from a smooth map and support proofs. -/
def SmoothCompactSupport.mk (f : C^∞⟮I, M; ℝ⟯) (hsupp : HasCompactSupport (f : M → ℝ))
    (htsupp : tsupport (f : M → ℝ) ⊆ (Ω : Set M)) : SmoothCompactSupport I Ω :=
  ⟨f, hsupp, htsupp⟩

@[ext] lemma SmoothCompactSupport.ext {u v : SmoothCompactSupport I Ω} (h : ∀ x, u x = v x) :
    u = v := DFunLike.ext u v h

@[simp] lemma SmoothCompactSupport.coe_zero : ⇑(0 : SmoothCompactSupport I Ω) = 0 := (rfl)
@[simp] lemma SmoothCompactSupport.coe_add (u v : SmoothCompactSupport I Ω) :
    ⇑(u + v) = ⇑u + ⇑v := (rfl)
@[simp] lemma SmoothCompactSupport.coe_neg (u : SmoothCompactSupport I Ω) : ⇑(-u) = -⇑u := (rfl)
@[simp] lemma SmoothCompactSupport.coe_sub (u v : SmoothCompactSupport I Ω) :
    ⇑(u - v) = ⇑u - ⇑v := (rfl)
@[simp] lemma SmoothCompactSupport.coe_smul (c : ℝ) (u : SmoothCompactSupport I Ω) :
    ⇑(c • u) = c • ⇑u := (rfl)
@[simp] lemma SmoothCompactSupport.coe_mk (f : C^∞⟮I, M; ℝ⟯) (hsupp) (htsupp) :
    ⇑(SmoothCompactSupport.mk (I := I) (Ω := Ω) f hsupp htsupp) = (f : M → ℝ) := (rfl)
lemma SmoothCompactSupport.contMDiff (u : SmoothCompactSupport I Ω) :
    ContMDiff I 𝓘(ℝ) ∞ (u : M → ℝ) := u.val.contMDiff
lemma SmoothCompactSupport.continuous (u : SmoothCompactSupport I Ω) :
    Continuous (u : M → ℝ) := u.contMDiff.continuous
@[simp] lemma SmoothCompactSupport.hasCompactSupport (u : SmoothCompactSupport I Ω) :
    HasCompactSupport (u : M → ℝ) := u.property.1
@[simp] lemma SmoothCompactSupport.tsupport_subset (u : SmoothCompactSupport I Ω) :
    tsupport (u : M → ℝ) ⊆ (Ω : Set M) := u.property.2
lemma SmoothCompactSupport.eq_zero_of_notMem (u : SmoothCompactSupport I Ω) {x : M}
    (hx : x ∉ (Ω : Set M)) : u x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx (u.tsupport_subset h)

/-- Monotone inclusion `SmoothCompactSupport I Ω₁ →ₗ[ℝ] SmoothCompactSupport I Ω₂` for `Ω₁ ≤ Ω₂`. -/
def SmoothCompactSupport.inclusion {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂) :
    SmoothCompactSupport I Ω₁ →ₗ[ℝ] SmoothCompactSupport I Ω₂ where
  toFun u := ⟨u.val, u.hasCompactSupport, u.tsupport_subset.trans h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma SmoothCompactSupport.inclusion_apply {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂)
    (u : SmoothCompactSupport I Ω₁) (x : M) : inclusion (I := I) h u x = u x := (rfl)
@[simp] lemma SmoothCompactSupport.inclusion_coe {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂)
    (u : SmoothCompactSupport I Ω₁) :
    ((inclusion (I := I) h u : SmoothCompactSupport I Ω₂) : M → ℝ) = (u : M → ℝ) :=
  funext (inclusion_apply h u)
lemma SmoothCompactSupport.inclusion_injective {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂) :
    Function.Injective (inclusion (I := I) h) := fun _ _ huv ↦ SmoothCompactSupport.ext fun x ↦ by
  simpa only [inclusion_apply] using congrArg (fun w : SmoothCompactSupport I Ω₂ ↦ w x) huv

end SmoothCompactSupportDef

section SmoothBilinForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

lemma integrable_mul_smoothCompact {Ω : Opens M} (u v : SmoothCompactSupport I Ω) :
    Integrable (fun x ↦ u x * v x) (riemannianVolume I M) :=
  (u.continuous.mul v.continuous).integrable_of_hasCompactSupport u.hasCompactSupport.mul_right

lemma integrable_inner_mgradient_smoothCompact {Ω : Opens M} (u v : SmoothCompactSupport I Ω) :
    Integrable (fun x ↦ ⟪mgradient I (u : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ)
      (riemannianVolume I M) :=
  (continuous_inner_mgradient (u.contMDiff.of_le (by simp))
    (v.contMDiff.of_le (by simp))).integrable_of_hasCompactSupport
    (u.hasCompactSupport.inner_mgradient (I := I) (mgradient I (v : M → ℝ)))

/-- The `L²` mass bilinear form `(u, v) ↦ ∫ u v dV` on `SmoothCompactSupport I Ω`. -/
def massBilinForm (Ω : Opens M) : BilinForm ℝ (SmoothCompactSupport I Ω) :=
  LinearMap.mk₂ ℝ (fun u v ↦ ∫ x, u x * v x ∂riemannianVolume I M)
    (fun u v w ↦ by
      simp only [SmoothCompactSupport.coe_add, Pi.add_apply, add_mul]
      exact integral_add (integrable_mul_smoothCompact I u w) (integrable_mul_smoothCompact I v w))
    (fun c u v ↦ by simp [SmoothCompactSupport.coe_smul, mul_assoc, integral_const_mul])
    (fun u v w ↦ by
      simp only [SmoothCompactSupport.coe_add, Pi.add_apply, mul_add]
      exact integral_add (integrable_mul_smoothCompact I u v) (integrable_mul_smoothCompact I u w))
    (fun c u v ↦ by simp [SmoothCompactSupport.coe_smul, mul_left_comm, integral_const_mul])

/-- The Dirichlet energy bilinear form `(u, v) ↦ ∫ ⟪∇u, ∇v⟫ dV` on `SmoothCompactSupport I Ω`. -/
def dirichletBilinForm (Ω : Opens M) : BilinForm ℝ (SmoothCompactSupport I Ω) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ ∂riemannianVolume I M)
    (fun u v w ↦ by
      rw [SmoothCompactSupport.coe_add,
        mgradient_add ((u.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)
          ((v.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)]
      simp only [Pi.add_apply, inner_add_left]
      exact integral_add (integrable_inner_mgradient_smoothCompact I u w)
        (integrable_inner_mgradient_smoothCompact I v w))
    (fun c u v ↦ by
      simp only [SmoothCompactSupport.coe_smul, mgradient_smul, Pi.smul_apply, inner_smul_left,
        conj_trivial, integral_const_mul, smul_eq_mul])
    (fun u v w ↦ by
      rw [SmoothCompactSupport.coe_add,
        mgradient_add ((v.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)
          ((w.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)]
      simp only [Pi.add_apply, inner_add_right]
      exact integral_add (integrable_inner_mgradient_smoothCompact I u v)
        (integrable_inner_mgradient_smoothCompact I u w))
    (fun c u v ↦ by
      simp only [SmoothCompactSupport.coe_smul, mgradient_smul, Pi.smul_apply, inner_smul_right,
        integral_const_mul, smul_eq_mul])

variable {I}

@[simp] lemma massBilinForm_apply (Ω : Opens M) (u v : SmoothCompactSupport I Ω) :
    massBilinForm I Ω u v = ∫ x, u x * v x ∂riemannianVolume I M := (rfl)
@[simp] lemma dirichletBilinForm_apply (Ω : Opens M) (u v : SmoothCompactSupport I Ω) :
    dirichletBilinForm I Ω u v =
      ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ ∂riemannianVolume I M := (rfl)
lemma massBilinForm_comm (Ω : Opens M) (u v : SmoothCompactSupport I Ω) :
    massBilinForm I Ω u v = massBilinForm I Ω v u := by simp only [massBilinForm_apply, mul_comm]
lemma dirichletBilinForm_comm (Ω : Opens M) (u v : SmoothCompactSupport I Ω) :
    dirichletBilinForm I Ω u v = dirichletBilinForm I Ω v u := by
  simp only [dirichletBilinForm_apply, real_inner_comm]
lemma massBilinForm_self_nonneg (Ω : Opens M) (u : SmoothCompactSupport I Ω) :
    0 ≤ massBilinForm I Ω u u := by
  rw [massBilinForm_apply]; exact integral_nonneg fun x ↦ mul_self_nonneg (u x)
lemma dirichletBilinForm_self_nonneg (Ω : Opens M) (u : SmoothCompactSupport I Ω) :
    0 ≤ dirichletBilinForm I Ω u u := by
  rw [dirichletBilinForm_apply]; exact integral_nonneg fun _ ↦ real_inner_self_nonneg
lemma massBilinForm_isNonnegOn (Ω : Opens M) :
    (massBilinForm I Ω).IsNonnegOn ⊤ := fun u _ ↦ massBilinForm_self_nonneg Ω u
lemma dirichletBilinForm_isNonnegOn (Ω : Opens M) :
    (dirichletBilinForm I Ω).IsNonnegOn ⊤ := fun u _ ↦ dirichletBilinForm_self_nonneg Ω u

/-- `massBilinForm I Ω` is strictly positive definite on `SmoothCompactSupport I Ω`. -/
lemma massBilinForm_isPosDefOn (Ω : Opens M) : (massBilinForm I Ω).IsPosDefOn ⊤ := by
  intro u _ hune
  refine lt_of_le_of_ne (massBilinForm_self_nonneg Ω u) (Ne.symm fun h0 ↦ hune ?_)
  rw [massBilinForm_apply] at h0
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg (u x))
    (integrable_mul_smoothCompact I u u)).mp h0
  have heq := (u.continuous.mul u.continuous).ae_eq_iff_eq (riemannianVolume I M)
    continuous_const |>.mp hae
  exact SmoothCompactSupport.ext fun x ↦ mul_self_eq_zero.mp (congrFun heq x)

lemma dirichletBilinForm_isPosDefOn_of_poincare {Ω : Opens M} {C : ℝ} (hC : 0 < C)
    (hP : ∀ u : SmoothCompactSupport I Ω,
      massBilinForm I Ω u u ≤ C * dirichletBilinForm I Ω u u) :
    (dirichletBilinForm I Ω).IsPosDefOn ⊤ := fun u _ hune ↦ by
  nlinarith [massBilinForm_isPosDefOn Ω u trivial hune, hP u]

end SmoothBilinForms

section SecondOrderSmoothForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

lemma integrable_laplaceBeltrami_mul {Ω : Opens M} (u v : SmoothCompactSupport I Ω) :
    (let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    Integrable (fun x ↦ laplaceBeltrami I (u : M → ℝ) x * laplaceBeltrami I (v : M → ℝ) x)
      (riemannianVolume I M)) := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact ((continuous_laplaceBeltrami (u.contMDiff.of_le (by simp))).mul
    (continuous_laplaceBeltrami (v.contMDiff.of_le (by simp)))).integrable_of_hasCompactSupport
    (u.hasCompactSupport.laplaceBeltrami I).mul_right

/-- The buckling bilinear form `(u, v) ↦ ∫ (Δu)(Δv) dV` on `SmoothCompactSupport I Ω`. -/
def bucklingBilinForm (Ω : Opens M) : BilinForm ℝ (SmoothCompactSupport I Ω) :=
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  LinearMap.mk₂ ℝ
    (fun u v ↦ ∫ x, laplaceBeltrami I (u : M → ℝ) x * laplaceBeltrami I (v : M → ℝ) x
      ∂riemannianVolume I M)
    (fun u v w ↦ by
      have hadd : ∀ x, laplaceBeltrami I ((u + v : SmoothCompactSupport I Ω) : M → ℝ) x =
          laplaceBeltrami I (u : M → ℝ) x + laplaceBeltrami I (v : M → ℝ) x :=
        fun x ↦ laplaceBeltrami_add I (u.contMDiff.of_le (by simp)) (v.contMDiff.of_le (by simp)) x
      simp only [hadd, add_mul]
      exact integral_add (integrable_laplaceBeltrami_mul I u w)
        (integrable_laplaceBeltrami_mul I v w))
    (fun c u v ↦ by
      have hsmul : ∀ x, laplaceBeltrami I ((c • u : SmoothCompactSupport I Ω) : M → ℝ) x =
          c * laplaceBeltrami I (u : M → ℝ) x :=
        fun x ↦ laplaceBeltrami_smul I c (u.contMDiff.of_le (by simp)) x
      simp only [hsmul, mul_assoc, integral_const_mul, smul_eq_mul])
    (fun u v w ↦ by
      have hadd : ∀ x, laplaceBeltrami I ((v + w : SmoothCompactSupport I Ω) : M → ℝ) x =
          laplaceBeltrami I (v : M → ℝ) x + laplaceBeltrami I (w : M → ℝ) x :=
        fun x ↦ laplaceBeltrami_add I (v.contMDiff.of_le (by simp)) (w.contMDiff.of_le (by simp)) x
      simp only [hadd, mul_add]
      exact integral_add (integrable_laplaceBeltrami_mul I u v)
        (integrable_laplaceBeltrami_mul I u w))
    (fun c u v ↦ by
      have hsmul : ∀ x, laplaceBeltrami I ((c • v : SmoothCompactSupport I Ω) : M → ℝ) x =
          c * laplaceBeltrami I (v : M → ℝ) x :=
        fun x ↦ laplaceBeltrami_smul I c (v.contMDiff.of_le (by simp)) x
      simp only [hsmul, mul_left_comm, integral_const_mul, smul_eq_mul])

variable {I}

lemma bucklingBilinForm_apply (Ω : Opens M) (u v : SmoothCompactSupport I Ω) :
    bucklingBilinForm I Ω u v =
      (let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      ∫ x, laplaceBeltrami I (u : M → ℝ) x * laplaceBeltrami I (v : M → ℝ) x
        ∂riemannianVolume I M) := (rfl)
lemma bucklingBilinForm_comm (Ω : Opens M) (u v : SmoothCompactSupport I Ω) :
    bucklingBilinForm I Ω u v = bucklingBilinForm I Ω v u := by
  simp only [bucklingBilinForm_apply, mul_comm]
lemma bucklingBilinForm_self_nonneg (Ω : Opens M) (u : SmoothCompactSupport I Ω) :
    0 ≤ bucklingBilinForm I Ω u u := by
  rw [bucklingBilinForm_apply]; exact integral_nonneg fun _ ↦ mul_self_nonneg _
lemma bucklingBilinForm_isNonnegOn (Ω : Opens M) :
    (bucklingBilinForm I Ω).IsNonnegOn ⊤ := fun u _ ↦ bucklingBilinForm_self_nonneg Ω u

end SecondOrderSmoothForms

section GreenAndReillySmooth

/-- Square-integrable Cauchy–Schwarz inequality `(∫ f g dμ)² ≤ (∫ f² dμ) (∫ g² dμ)`. -/
lemma integral_sq_le_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x * f x ∂μ) * ∫ x, g x * g x ∂μ := by
  have hfg : ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_toLp]; refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx; simp [hx, mul_comm]
  have hff : ‖hf.toLp f‖ ^ 2 = ∫ x, f x * f x ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_toLp]; refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx; simp [hx, sq]
  have hgg : ‖hg.toLp g‖ ^ 2 = ∫ x, g x * g x ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_toLp]; refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx; simp [hx, sq]
  have hsq : |∫ x, f x * g x ∂μ| ^ 2 ≤ (‖hf.toLp f‖ * ‖hg.toLp g‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (hfg ▸ abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)) 2
  rwa [sq_abs, mul_pow, hff, hgg] at hsq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [I.Boundaryless] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Green's first identity** on `SmoothCompactSupport I Ω`: `∫ ⟪∇u, ∇v⟫ dV = -∫ u Δv dV`. -/
theorem dirichletBilinForm_eq_neg_integral_mul_laplaceBeltrami {Ω : Opens M}
    (u v : SmoothCompactSupport I Ω) :
    dirichletBilinForm I Ω u v =
      (let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
      -∫ x, u x * laplaceBeltrami I (v : M → ℝ) x ∂riemannianVolume I M) := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [dirichletBilinForm_apply]; dsimp only
  rw [integral_mul_laplaceBeltrami (u.contMDiff.of_le (by simp)) u.hasCompactSupport
    (v.contMDiff.of_le (by simp)), neg_neg]

/-- **Cauchy–Schwarz inequality**: `(∫ ‖∇u‖² dV)² ≤ (∫ u² dV) (∫ (Δu)² dV)`. -/
theorem dirichletBilinForm_sq_le_mass_mul_buckling {Ω : Opens M} (u : SmoothCompactSupport I Ω) :
    dirichletBilinForm I Ω u u ^ 2 ≤ massBilinForm I Ω u u * bucklingBilinForm I Ω u u := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [dirichletBilinForm_eq_neg_integral_mul_laplaceBeltrami, bucklingBilinForm_apply,
    massBilinForm_apply]; dsimp only; rw [neg_sq]
  exact integral_sq_le_of_memLp (u.continuous.memLp_of_hasCompactSupport u.hasCompactSupport)
    ((continuous_laplaceBeltrami (u.contMDiff.of_le (by simp))).memLp_of_hasCompactSupport
      (u.hasCompactSupport.laplaceBeltrami I))

lemma bucklingBilinForm_isPosDefOn_of_poincare {Ω : Opens M} {C : ℝ} (hC : 0 < C)
    (hP : ∀ u : SmoothCompactSupport I Ω,
      massBilinForm I Ω u u ≤ C * dirichletBilinForm I Ω u u) :
    (bucklingBilinForm I Ω).IsPosDefOn ⊤ := fun u _ hune ↦ by
  have hm := massBilinForm_isPosDefOn Ω u trivial hune
  have hd := dirichletBilinForm_isPosDefOn_of_poincare hC hP u trivial hune
  nlinarith [dirichletBilinForm_sq_le_mass_mul_buckling u, sq_pos_of_pos hd]

end GreenAndReillySmooth

section SmoothRicciAndHessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

lemma integrable_ricci_mgradient {Ω : Opens M} (u v : SmoothCompactSupport I Ω) :
    Integrable (fun x ↦ (leviCivitaConnection I M).ricciTensor x
      (mgradient I (u : M → ℝ) x) (mgradient I (v : M → ℝ) x)) (riemannianVolume I M) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hgu := contMDiff_mgradient (n := ∞) (by simpa using u.contMDiff)
  have hgv := contMDiff_mgradient (n := ∞) (by simpa using v.contMDiff)
  have hcont : Continuous (fun x ↦ (leviCivitaConnection I M).ricciTensor x
      (mgradient I (u : M → ℝ) x) (mgradient I (v : M → ℝ) x)) :=
    (show ContMDiff I 𝓘(ℝ) ∞ _ from fun x ↦
      (leviCivitaConnection I M).contMDiffAt_ricciTensor_apply (hgu x) (hgv x)).continuous
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact u.hasCompactSupport.isCompact fun x hx ↦ ?_)
  by_contra hnot; exact hx (by simp [mgradient_eq_zero_of_notMem_tsupport hnot])

/-- The integrated Ricci-gradient bilinear form `(u, v) ↦ ∫ Ric(∇u, ∇v) dV` on
`SmoothCompactSupport I Ω`. -/
def ricciGradBilinForm (Ω : Opens M) : BilinForm ℝ (SmoothCompactSupport I Ω) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ∫ x, (leviCivitaConnection I M).ricciTensor x
      (mgradient I (u : M → ℝ) x) (mgradient I (v : M → ℝ) x) ∂riemannianVolume I M)
    (fun u v w ↦ by
      rw [SmoothCompactSupport.coe_add,
        mgradient_add ((u.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)
          ((v.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)]
      simp only [Pi.add_apply, map_add, LinearMap.add_apply]
      exact integral_add (integrable_ricci_mgradient I u w) (integrable_ricci_mgradient I v w))
    (fun c u v ↦ by simp only [SmoothCompactSupport.coe_smul, mgradient_smul, Pi.smul_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul, integral_const_mul])
    (fun u v w ↦ by
      rw [SmoothCompactSupport.coe_add,
        mgradient_add ((v.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)
          ((w.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)]
      simp only [Pi.add_apply, map_add]
      exact integral_add (integrable_ricci_mgradient I u v) (integrable_ricci_mgradient I u w))
    (fun c u v ↦ by simp only [SmoothCompactSupport.coe_smul, mgradient_smul, Pi.smul_apply,
      map_smul, smul_eq_mul, integral_const_mul])

/-- Basis-independent integrated Hessian bilinear form `bucklingBilinForm - ricciGradBilinForm`. -/
def hessianBilinForm (Ω : Opens M) : BilinForm ℝ (SmoothCompactSupport I Ω) :=
  bucklingBilinForm I Ω - ricciGradBilinForm I Ω

variable {I}

@[simp] lemma ricciGradBilinForm_apply (Ω : Opens M) (u v : SmoothCompactSupport I Ω) :
    ricciGradBilinForm I Ω u v =
      ∫ x, (leviCivitaConnection I M).ricciTensor x
        (mgradient I (u : M → ℝ) x) (mgradient I (v : M → ℝ) x) ∂riemannianVolume I M := (rfl)
@[simp] lemma hessianBilinForm_apply (Ω : Opens M) (u v : SmoothCompactSupport I Ω) :
    hessianBilinForm I Ω u v = bucklingBilinForm I Ω u v - ricciGradBilinForm I Ω u v := (rfl)
lemma ricciGradBilinForm_comm (Ω : Opens M) (u v : SmoothCompactSupport I Ω) :
    ricciGradBilinForm I Ω u v = ricciGradBilinForm I Ω v u := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [ricciGradBilinForm_apply, ricciGradBilinForm_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ IsMetricCompatible.ricciTensor_comm
    (cov := leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection I)
    (torsion_leviCivitaConnection_eq_zero I) x _ _)
lemma hessianBilinForm_comm (Ω : Opens M) (u v : SmoothCompactSupport I Ω) :
    hessianBilinForm I Ω u v = hessianBilinForm I Ω v u := by
  rw [hessianBilinForm_apply, hessianBilinForm_apply, bucklingBilinForm_comm,
    ricciGradBilinForm_comm]

/-- **Reilly identity on `SmoothCompactSupport I Ω`**: for any pointwise orthonormal frame `b`,
`hessianBilinForm I Ω u u = ∫ ∑ i, ∑ j, (Hess u(b_i, b_j))² dV`. -/
theorem reilly_identity_smooth [I.Boundaryless] [SigmaCompactSpace M]
    {Ω : Opens M} {ι : Type*} [Fintype ι] (u : SmoothCompactSupport I Ω)
    (b : ∀ x : M, OrthonormalBasis ι ℝ (TangentSpace I x)) :
    hessianBilinForm I Ω u u =
      ∫ x, (∑ i, ∑ j, hessian I (u : M → ℝ) x (b x i) (b x j) ^ 2) ∂riemannianVolume I M := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hcomb := integrable_sum_hessian_sq_add_ricci (I := I) u.contMDiff u.hasCompactSupport b
  have hric := integrable_ricci_mgradient I u u
  have hhess : Integrable (fun x ↦ ∑ i, ∑ j, hessian I (u : M → ℝ) x (b x i) (b x j) ^ 2)
      (riemannianVolume I M) :=
    (hcomb.sub hric).congr (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hboch := integral_sum_hessian_sq_add_ricci (I := I) u.contMDiff u.hasCompactSupport b
  rw [integral_add hhess hric] at hboch
  rw [hessianBilinForm_apply, bucklingBilinForm_apply, ricciGradBilinForm_apply]
  dsimp only; simp_rw [← sq]; linarith

/-- Polarized **Reilly identity** on `SmoothCompactSupport I Ω`. -/
theorem reilly_identity_smooth_bilin [I.Boundaryless] [SigmaCompactSpace M]
    {Ω : Opens M} {ι : Type*} [Fintype ι] (u v : SmoothCompactSupport I Ω)
    (b : ∀ x : M, OrthonormalBasis ι ℝ (TangentSpace I x)) :
    hessianBilinForm I Ω u v =
      ∫ x, (∑ i, ∑ j, hessian I (u : M → ℝ) x (b x i) (b x j) *
        hessian I (v : M → ℝ) x (b x i) (b x j)) ∂riemannianVolume I M := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hpol : hessianBilinForm I Ω u v =
      (1 / 2 : ℝ) * (hessianBilinForm I Ω (u + v) (u + v) -
        hessianBilinForm I Ω u u - hessianBilinForm I Ω v v) := by
    simp only [map_add, LinearMap.add_apply, hessianBilinForm_comm Ω v u]; ring
  have hInt : ∀ w : SmoothCompactSupport I Ω,
      Integrable (fun x ↦ ∑ i, ∑ j, hessian I (w : M → ℝ) x (b x i) (b x j) ^ 2)
        (riemannianVolume I M) := fun w ↦
    ((integrable_sum_hessian_sq_add_ricci (I := I) w.contMDiff w.hasCompactSupport b).sub
      (integrable_ricci_mgradient I w w)).congr (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hsub2 := integral_sub (f := fun x ↦
      (∑ i, ∑ j, hessian I ((u + v : SmoothCompactSupport I Ω) : M → ℝ) x (b x i) (b x j) ^ 2) -
        ∑ i, ∑ j, hessian I (u : M → ℝ) x (b x i) (b x j) ^ 2)
    (g := fun x ↦ ∑ i, ∑ j, hessian I (v : M → ℝ) x (b x i) (b x j) ^ 2)
    ((hInt (u + v)).sub (hInt u)) (hInt v)
  rw [hpol, reilly_identity_smooth (u + v) b, reilly_identity_smooth u b,
    reilly_identity_smooth v b, ← integral_sub (hInt (u + v)) (hInt u), ← hsub2,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hadd : ∀ i j, hessian I ((u + v : SmoothCompactSupport I Ω) : M → ℝ) x (b x i) (b x j) =
      hessian I (u : M → ℝ) x (b x i) (b x j) + hessian I (v : M → ℝ) x (b x i) (b x j) :=
    fun i j ↦ hessian_add I (u.contMDiff.of_le (by simp)) (v.contMDiff.of_le (by simp)) x
      (b x i) (b x j)
  simp only [hadd, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma hessianBilinForm_self_nonneg [I.Boundaryless] [SigmaCompactSpace M]
    (Ω : Opens M) (u : SmoothCompactSupport I Ω) : 0 ≤ hessianBilinForm I Ω u u := by
  let b : ∀ x : M, OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) := fun x ↦
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
      (finCongr (TauCeti.finrank_tangentSpace (I := I) x))
  rw [reilly_identity_smooth u b]
  exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma hessianBilinForm_isNonnegOn [I.Boundaryless] [SigmaCompactSpace M] (Ω : Opens M) :
    (hessianBilinForm I Ω).IsNonnegOn ⊤ := fun u _ ↦ hessianBilinForm_self_nonneg Ω u

end SmoothRicciAndHessian

/-! ### Section 2: Canonical Sobolev Spaces `SobolevH10 I Ω` and `SobolevH20 I Ω` -/

section SobolevH10Section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Pre-completion inner product space for `H¹₀(Ω)`. -/
def PreSobolevH10 (Ω : Opens M) : Type _ := SmoothCompactSupport I Ω

instance (Ω : Opens M) : AddCommGroup (PreSobolevH10 I Ω) :=
  inferInstanceAs (AddCommGroup (SmoothCompactSupport I Ω))
instance (Ω : Opens M) : Module ℝ (PreSobolevH10 I Ω) :=
  inferInstanceAs (Module ℝ (SmoothCompactSupport I Ω))

namespace PreSobolevH10

variable {I} {Ω : Opens M}

/-- Identification of `SmoothCompactSupport I Ω` with `PreSobolevH10 I Ω`. -/
def toPre : SmoothCompactSupport I Ω ≃ₗ[ℝ] PreSobolevH10 I Ω := LinearEquiv.refl ℝ _
/-- Identification of `PreSobolevH10 I Ω` with `SmoothCompactSupport I Ω`. -/
def ofPre : PreSobolevH10 I Ω ≃ₗ[ℝ] SmoothCompactSupport I Ω := toPre.symm

@[simp] lemma toPre_ofPre (u : PreSobolevH10 I Ω) : toPre (ofPre u) = u := (rfl)
@[simp] lemma ofPre_toPre (u : SmoothCompactSupport I Ω) : ofPre (toPre u) = u := (rfl)

variable [FiniteDimensional ℝ E] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The `H¹` pre-inner product `∫ u v dV + ∫ ⟪∇u, ∇v⟫ dV` on `PreSobolevH10 I Ω`. -/
abbrev preInner : PreInnerProductSpace.Core ℝ (PreSobolevH10 I Ω) where
  inner u v := massBilinForm I Ω (ofPre u) (ofPre v) + dirichletBilinForm I Ω (ofPre u) (ofPre v)
  conj_inner_symm u v := by simp only [conj_trivial, massBilinForm_comm, dirichletBilinForm_comm]
  re_inner_nonneg u := add_nonneg (massBilinForm_self_nonneg Ω _)
    (dirichletBilinForm_self_nonneg Ω _)
  add_left u v w := by simp only [map_add, LinearMap.add_apply]; ring
  smul_left u v r := by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, conj_trivial]; ring

instance : SeminormedAddCommGroup (PreSobolevH10 I Ω) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preInner)
instance : InnerProductSpace ℝ (PreSobolevH10 I Ω) := InnerProductSpace.ofCore preInner

lemma inner_toPre (u v : SmoothCompactSupport I Ω) :
    ⟪toPre u, toPre v⟫_ℝ = massBilinForm I Ω u v + dirichletBilinForm I Ω u v := (rfl)

end PreSobolevH10

variable [FiniteDimensional ℝ E] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The canonical Sobolev space `H¹₀(Ω)` as the Hilbert completion of `PreSobolevH10 I Ω`. -/
abbrev SobolevH10 (Ω : Opens M) := UniformSpace.Completion (PreSobolevH10 I Ω)

namespace SobolevH10

variable {I} {Ω : Opens M}

/-- Canonical linear inclusion `SmoothCompactSupport I Ω →ₗ[ℝ] SobolevH10 I Ω`. -/
def ofSmoothCompact : SmoothCompactSupport I Ω →ₗ[ℝ] SobolevH10 I Ω :=
  UniformSpace.Completion.toComplL.toLinearMap ∘ₗ PreSobolevH10.toPre.toLinearMap

lemma ofSmoothCompact_apply (u : SmoothCompactSupport I Ω) :
    ofSmoothCompact u = ((PreSobolevH10.toPre u : PreSobolevH10 I Ω) : SobolevH10 I Ω) := (rfl)

@[simp] theorem inner_ofSmoothCompact (u v : SmoothCompactSupport I Ω) :
    ⟪ofSmoothCompact u, ofSmoothCompact v⟫_ℝ =
      massBilinForm I Ω u v + dirichletBilinForm I Ω u v := by
  rw [ofSmoothCompact_apply, ofSmoothCompact_apply, UniformSpace.Completion.inner_coe,
    PreSobolevH10.inner_toPre]

theorem norm_ofSmoothCompact_sq (u : SmoothCompactSupport I Ω) :
    ‖ofSmoothCompact u‖ ^ 2 = massBilinForm I Ω u u + dirichletBilinForm I Ω u u := by
  rw [← real_inner_self_eq_norm_sq, inner_ofSmoothCompact]

theorem denseRange_ofSmoothCompact : DenseRange (ofSmoothCompact (I := I) (Ω := Ω)) :=
  UniformSpace.Completion.denseRange_coe.comp PreSobolevH10.toPre.surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

@[elab_as_elim]
theorem induction_on {p : SobolevH10 I Ω → Prop} (w : SobolevH10 I Ω) (hp : IsClosed {w | p w})
    (h : ∀ u : SmoothCompactSupport I Ω, p (ofSmoothCompact u)) : p w :=
  denseRange_ofSmoothCompact.induction_on w hp h

private lemma memLp_smoothCompact (u : SmoothCompactSupport I Ω) :
    MemLp (u : M → ℝ) 2 (riemannianVolume I M) :=
  u.continuous.memLp_of_hasCompactSupport u.hasCompactSupport

private def preToLpLinear : PreSobolevH10 I Ω →ₗ[ℝ] Lp ℝ 2 (riemannianVolume I M) where
  toFun u := (memLp_smoothCompact (PreSobolevH10.ofPre u)).toLp (PreSobolevH10.ofPre u : M → ℝ)
  map_add' u v := by
    have hu := memLp_smoothCompact (PreSobolevH10.ofPre u)
    have hv := memLp_smoothCompact (PreSobolevH10.ofPre v)
    have huv := memLp_smoothCompact (PreSobolevH10.ofPre (u + v))
    apply Lp.ext
    filter_upwards [huv.coeFn_toLp, Lp.coeFn_add (hu.toLp _) (hv.toLp _),
      hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, map_add, SmoothCompactSupport.coe_add, Pi.add_apply]
  map_smul' c u := by
    have hu := memLp_smoothCompact (PreSobolevH10.ofPre u)
    have hcu := memLp_smoothCompact (PreSobolevH10.ofPre (c • u))
    apply Lp.ext
    filter_upwards [hcu.coeFn_toLp, Lp.coeFn_smul c (hu.toLp _), hu.coeFn_toLp] with x h1 h2 h3
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, map_smul, SmoothCompactSupport.coe_smul,
      Pi.smul_apply]

private lemma inner_preToLp (u v : SmoothCompactSupport I Ω) :
    ⟪preToLpLinear (PreSobolevH10.toPre u), preToLpLinear (PreSobolevH10.toPre v)⟫_ℝ =
      massBilinForm I Ω u v := by
  have hu := memLp_smoothCompact u; have hv := memLp_smoothCompact v
  change ⟪hu.toLp _, hv.toLp _⟫_ℝ = _
  rw [L2.inner_toLp, massBilinForm_apply]; refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with x hux; simp [hux, mul_comm]

private def preToLp : PreSobolevH10 I Ω →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  LinearMap.mkContinuous preToLpLinear 1 fun u ↦ by
    obtain ⟨u, rfl⟩ := PreSobolevH10.toPre.surjective u
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_preToLp, PreSobolevH10.inner_toPre]
    exact le_add_of_nonneg_right (dirichletBilinForm_self_nonneg Ω u)

/-- Continuous value map `SobolevH10 I Ω →L[ℝ] L²(M, dV)`. -/
def toLp : SobolevH10 I Ω →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  (preToLp (I := I) (Ω := Ω)).fromCompletion

lemma toLp_ofSmoothCompact_ae_eq (u : SmoothCompactSupport I Ω) :
    toLp (ofSmoothCompact u) =ᵐ[riemannianVolume I M] (u : M → ℝ) := by
  rw [toLp, ofSmoothCompact_apply, ContinuousLinearMap.fromCompletion_apply_coe]
  exact (memLp_smoothCompact u).coeFn_toLp

@[simp] theorem inner_toLp_ofSmoothCompact (u v : SmoothCompactSupport I Ω) :
    ⟪toLp (ofSmoothCompact u), toLp (ofSmoothCompact v)⟫_ℝ = massBilinForm I Ω u v := by
  rw [toLp, ofSmoothCompact_apply, ofSmoothCompact_apply,
    ContinuousLinearMap.fromCompletion_apply_coe, ContinuousLinearMap.fromCompletion_apply_coe]
  exact inner_preToLp u v

/-- Continuous `L²` mass bilinear form on `SobolevH10 I Ω`. -/
def massForm : SobolevH10 I Ω →L[ℝ] SobolevH10 I Ω →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (toLp (I := I) (Ω := Ω)) (toLp (I := I) (Ω := Ω))

/-- Continuous Dirichlet bilinear form on `SobolevH10 I Ω`. -/
def dirichletForm : SobolevH10 I Ω →L[ℝ] SobolevH10 I Ω →L[ℝ] ℝ :=
  innerSL ℝ - (innerSL ℝ).bilinearComp (toLp (I := I) (Ω := Ω)) (toLp (I := I) (Ω := Ω))

@[simp] lemma massForm_apply (w v : SobolevH10 I Ω) : massForm w v = ⟪toLp w, toLp v⟫_ℝ := (rfl)
@[simp] lemma dirichletForm_apply (w v : SobolevH10 I Ω) :
    dirichletForm w v = ⟪w, v⟫_ℝ - ⟪toLp w, toLp v⟫_ℝ := (rfl)

theorem massForm_ofSmoothCompact (u v : SmoothCompactSupport I Ω) :
    massForm (ofSmoothCompact u) (ofSmoothCompact v) = massBilinForm I Ω u v :=
  inner_toLp_ofSmoothCompact u v

theorem dirichletForm_ofSmoothCompact (u v : SmoothCompactSupport I Ω) :
    dirichletForm (ofSmoothCompact u) (ofSmoothCompact v) = dirichletBilinForm I Ω u v := by
  rw [dirichletForm_apply, inner_ofSmoothCompact, inner_toLp_ofSmoothCompact, add_sub_cancel_left]

lemma massForm_self_nonneg (w : SobolevH10 I Ω) : 0 ≤ massForm w w := by
  rw [massForm_apply]; exact real_inner_self_nonneg

lemma dirichletForm_self_nonneg (w : SobolevH10 I Ω) : 0 ≤ dirichletForm w w := by
  induction w using induction_on with
  | hp => exact isClosed_le continuous_const (by fun_prop)
  | h u => rw [dirichletForm_ofSmoothCompact]; exact dirichletBilinForm_self_nonneg Ω u

lemma massForm_isNonnegOn :
    (massForm (I := I) (Ω := Ω)).toBilinForm.IsNonnegOn ⊤ := fun w _ ↦ massForm_self_nonneg w
lemma dirichletForm_isNonnegOn :
    (dirichletForm (I := I) (Ω := Ω)).toBilinForm.IsNonnegOn ⊤ :=
  fun w _ ↦ dirichletForm_self_nonneg w

lemma ofSmoothCompact_injective : Function.Injective (ofSmoothCompact (I := I) (Ω := Ω)) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  have h0 : massBilinForm I Ω u u = 0 := by rw [← massForm_ofSmoothCompact, hu]; simp
  by_contra hune; exact (massBilinForm_isPosDefOn Ω u trivial hune).ne' h0

section GreenH10

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma exists_inner_ofSmoothCompact_right (φ : SmoothCompactSupport I Ω) :
    ∃ ψLp : Lp ℝ 2 (riemannianVolume I M), ∀ w : SobolevH10 I Ω,
      ⟪w, ofSmoothCompact φ⟫_ℝ = ⟪toLp w, ψLp⟫_ℝ := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hφ : MemLp (fun x ↦ φ x - laplaceBeltrami I (φ : M → ℝ) x) 2 (riemannianVolume I M) :=
    (φ.continuous.sub (continuous_laplaceBeltrami (φ.contMDiff.of_le (by simp)))
      ).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.sub (φ.hasCompactSupport.laplaceBeltrami I))
  refine ⟨hφ.toLp _, fun w ↦ ?_⟩
  refine induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  rw [inner_ofSmoothCompact, L2.inner_toLp, massBilinForm_apply,
    dirichletBilinForm_eq_neg_integral_mul_laplaceBeltrami]
  dsimp only
  have h1 := integrable_mul_smoothCompact I u φ
  have h2 : Integrable (fun x ↦ u x * laplaceBeltrami I (φ : M → ℝ) x) (riemannianVolume I M) :=
    (u.continuous.mul (continuous_laplaceBeltrami (φ.contMDiff.of_le (by simp)))
      ).integrable_of_hasCompactSupport u.hasCompactSupport.mul_right
  rw [← sub_eq_add_neg, ← integral_sub h1 h2]
  refine integral_congr_ae ?_
  filter_upwards [toLp_ofSmoothCompact_ae_eq u] with x hu; simp [hu]; ring

/-- **Injectivity of `SobolevH10.toLp`**. -/
theorem toLp_injective : Function.Injective (toLp (I := I) (Ω := Ω)) := by
  refine (injective_iff_map_eq_zero toLp).2 fun w hw ↦ ?_
  refine denseRange_ofSmoothCompact.eq_zero_of_inner_left ℝ fun φ ↦ ?_
  obtain ⟨ψLp, hψ⟩ := exists_inner_ofSmoothCompact_right φ
  rw [hψ w, hw, inner_zero_left]

/-- `SobolevH10.massForm` is strictly positive definite on `H¹₀(Ω)`. -/
theorem isPosDefOn_massForm :
    (massForm (I := I) (Ω := Ω)).toBilinForm.IsPosDefOn ⊤ := fun w _ hwne ↦
  real_inner_self_pos.mpr fun h0 ↦ hwne (toLp_injective (by simpa using h0))

/-- Under a Poincaré inequality, `SobolevH10.dirichletForm` is strictly positive definite on
`H¹₀(Ω)`. -/
theorem isPosDefOn_dirichletForm_of_poincare {C : ℝ} (hC : 0 < C)
    (hP : ∀ u : SmoothCompactSupport I Ω,
      massBilinForm I Ω u u ≤ C * dirichletBilinForm I Ω u u) :
    (dirichletForm (I := I) (Ω := Ω)).toBilinForm.IsPosDefOn ⊤ := by
  have hP_H10 : ∀ w : SobolevH10 I Ω, massForm w w ≤ C * dirichletForm w w := fun w ↦ by
    induction w using induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | h u => simpa only [massForm_ofSmoothCompact, dirichletForm_ofSmoothCompact] using hP u
  intro w _ hwne
  have hm : 0 < massForm w w := isPosDefOn_massForm w trivial hwne
  change 0 < dirichletForm w w; nlinarith [hP_H10 w]

end GreenH10

end SobolevH10

end SobolevH10Section

section SobolevH20Section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Pre-completion inner product space for `H²₀(Ω)`. -/
def PreSobolevH20 (Ω : Opens M) : Type _ := SmoothCompactSupport I Ω

instance (Ω : Opens M) : AddCommGroup (PreSobolevH20 I Ω) :=
  inferInstanceAs (AddCommGroup (SmoothCompactSupport I Ω))
instance (Ω : Opens M) : Module ℝ (PreSobolevH20 I Ω) :=
  inferInstanceAs (Module ℝ (SmoothCompactSupport I Ω))

namespace PreSobolevH20

variable {I} {Ω : Opens M}

/-- Identification of `SmoothCompactSupport I Ω` with `PreSobolevH20 I Ω`. -/
def toPre : SmoothCompactSupport I Ω ≃ₗ[ℝ] PreSobolevH20 I Ω := LinearEquiv.refl ℝ _
/-- Identification of `PreSobolevH20 I Ω` with `SmoothCompactSupport I Ω`. -/
def ofPre : PreSobolevH20 I Ω ≃ₗ[ℝ] SmoothCompactSupport I Ω := toPre.symm

@[simp] lemma toPre_ofPre (u : PreSobolevH20 I Ω) : toPre (ofPre u) = u := (rfl)
@[simp] lemma ofPre_toPre (u : SmoothCompactSupport I Ω) : ofPre (toPre u) = u := (rfl)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The `H²` pre-inner product `∫ u v dV + ∫ ⟪∇u, ∇v⟫ dV + ∫ (Δu)(Δv) dV`. -/
abbrev preInner : PreInnerProductSpace.Core ℝ (PreSobolevH20 I Ω) where
  inner u v := massBilinForm I Ω (ofPre u) (ofPre v) +
    dirichletBilinForm I Ω (ofPre u) (ofPre v) + bucklingBilinForm I Ω (ofPre u) (ofPre v)
  conj_inner_symm u v := by
    simp only [conj_trivial, massBilinForm_comm, dirichletBilinForm_comm, bucklingBilinForm_comm]
  re_inner_nonneg u := add_nonneg (add_nonneg (massBilinForm_self_nonneg Ω _)
    (dirichletBilinForm_self_nonneg Ω _)) (bucklingBilinForm_self_nonneg Ω _)
  add_left u v w := by simp only [map_add, LinearMap.add_apply]; ring
  smul_left u v r := by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, conj_trivial]; ring

instance : SeminormedAddCommGroup (PreSobolevH20 I Ω) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preInner)
instance : InnerProductSpace ℝ (PreSobolevH20 I Ω) := InnerProductSpace.ofCore preInner

lemma inner_toPre (u v : SmoothCompactSupport I Ω) :
    ⟪toPre u, toPre v⟫_ℝ =
      massBilinForm I Ω u v + dirichletBilinForm I Ω u v + bucklingBilinForm I Ω u v := (rfl)

end PreSobolevH20

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The canonical Sobolev space `H²₀(Ω)` as the Hilbert completion of `PreSobolevH20 I Ω`. -/
abbrev SobolevH20 (Ω : Opens M) := UniformSpace.Completion (PreSobolevH20 I Ω)

namespace SobolevH20

variable {I} {Ω : Opens M}

/-- Canonical linear inclusion `SmoothCompactSupport I Ω →ₗ[ℝ] SobolevH20 I Ω`. -/
def ofSmoothCompact : SmoothCompactSupport I Ω →ₗ[ℝ] SobolevH20 I Ω :=
  UniformSpace.Completion.toComplL.toLinearMap ∘ₗ PreSobolevH20.toPre.toLinearMap

lemma ofSmoothCompact_apply (u : SmoothCompactSupport I Ω) :
    ofSmoothCompact u = ((PreSobolevH20.toPre u : PreSobolevH20 I Ω) : SobolevH20 I Ω) := (rfl)

@[simp] theorem inner_ofSmoothCompact (u v : SmoothCompactSupport I Ω) :
    ⟪ofSmoothCompact u, ofSmoothCompact v⟫_ℝ =
      massBilinForm I Ω u v + dirichletBilinForm I Ω u v + bucklingBilinForm I Ω u v := by
  rw [ofSmoothCompact_apply, ofSmoothCompact_apply, UniformSpace.Completion.inner_coe,
    PreSobolevH20.inner_toPre]

theorem norm_ofSmoothCompact_sq (u : SmoothCompactSupport I Ω) :
    ‖ofSmoothCompact u‖ ^ 2 =
      massBilinForm I Ω u u + dirichletBilinForm I Ω u u + bucklingBilinForm I Ω u u := by
  rw [← real_inner_self_eq_norm_sq, inner_ofSmoothCompact]

theorem denseRange_ofSmoothCompact : DenseRange (ofSmoothCompact (I := I) (Ω := Ω)) :=
  UniformSpace.Completion.denseRange_coe.comp PreSobolevH20.toPre.surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

@[elab_as_elim]
theorem induction_on {p : SobolevH20 I Ω → Prop} (w : SobolevH20 I Ω) (hp : IsClosed {w | p w})
    (h : ∀ u : SmoothCompactSupport I Ω, p (ofSmoothCompact u)) : p w :=
  denseRange_ofSmoothCompact.induction_on w hp h

private def preToH10 : PreSobolevH20 I Ω →L[ℝ] SobolevH10 I Ω :=
  LinearMap.mkContinuous (SobolevH10.ofSmoothCompact ∘ₗ PreSobolevH20.ofPre.toLinearMap) 1
    fun u ↦ by
      obtain ⟨u, rfl⟩ := PreSobolevH20.toPre.surjective u
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        PreSobolevH20.ofPre_toPre, SobolevH10.inner_ofSmoothCompact, PreSobolevH20.inner_toPre]
      exact le_add_of_nonneg_right (bucklingBilinForm_self_nonneg Ω u)

/-- Continuous canonical map `SobolevH20 I Ω →L[ℝ] SobolevH10 I Ω`. -/
def toH10 : SobolevH20 I Ω →L[ℝ] SobolevH10 I Ω :=
  (preToH10 (I := I) (Ω := Ω)).fromCompletion

@[simp] theorem toH10_ofSmoothCompact (u : SmoothCompactSupport I Ω) :
    toH10 (ofSmoothCompact u) = SobolevH10.ofSmoothCompact u := by
  rw [toH10, ofSmoothCompact_apply, ContinuousLinearMap.fromCompletion_apply_coe]; rfl

/-- Continuous value map `SobolevH20 I Ω →L[ℝ] L²(M, dV)`. -/
def toLp : SobolevH20 I Ω →L[ℝ] Lp ℝ 2 (riemannianVolume I M) := SobolevH10.toLp.comp toH10

@[simp] lemma toLp_apply (w : SobolevH20 I Ω) : toLp w = SobolevH10.toLp (toH10 w) := (rfl)

lemma toLp_ofSmoothCompact_ae_eq (u : SmoothCompactSupport I Ω) :
    toLp (ofSmoothCompact u) =ᵐ[riemannianVolume I M] (u : M → ℝ) := by
  rw [toLp_apply, toH10_ofSmoothCompact]; exact SobolevH10.toLp_ofSmoothCompact_ae_eq u

/-- Continuous `L²` mass bilinear form on `SobolevH20 I Ω`. -/
def massForm : SobolevH20 I Ω →L[ℝ] SobolevH20 I Ω →L[ℝ] ℝ :=
  (SobolevH10.massForm (I := I) (Ω := Ω)).bilinearComp toH10 toH10

/-- Continuous Dirichlet bilinear form on `SobolevH20 I Ω`. -/
def dirichletForm : SobolevH20 I Ω →L[ℝ] SobolevH20 I Ω →L[ℝ] ℝ :=
  (SobolevH10.dirichletForm (I := I) (Ω := Ω)).bilinearComp toH10 toH10

/-- Continuous buckling bilinear form on `SobolevH20 I Ω`. -/
def bucklingForm : SobolevH20 I Ω →L[ℝ] SobolevH20 I Ω →L[ℝ] ℝ :=
  innerSL ℝ - (innerSL ℝ).bilinearComp (toH10 (I := I) (Ω := Ω)) (toH10 (I := I) (Ω := Ω))

lemma massForm_apply (w v : SobolevH20 I Ω) :
    massForm w v = SobolevH10.massForm (toH10 w) (toH10 v) := (rfl)
lemma dirichletForm_apply (w v : SobolevH20 I Ω) :
    dirichletForm w v = SobolevH10.dirichletForm (toH10 w) (toH10 v) := (rfl)
lemma bucklingForm_apply (w v : SobolevH20 I Ω) :
    bucklingForm w v = ⟪w, v⟫_ℝ - ⟪toH10 w, toH10 v⟫_ℝ := (rfl)

@[simp] theorem massForm_ofSmoothCompact (u v : SmoothCompactSupport I Ω) :
    massForm (ofSmoothCompact u) (ofSmoothCompact v) = massBilinForm I Ω u v := by
  rw [massForm_apply, toH10_ofSmoothCompact, toH10_ofSmoothCompact,
    SobolevH10.massForm_ofSmoothCompact]
@[simp] theorem dirichletForm_ofSmoothCompact (u v : SmoothCompactSupport I Ω) :
    dirichletForm (ofSmoothCompact u) (ofSmoothCompact v) = dirichletBilinForm I Ω u v := by
  rw [dirichletForm_apply, toH10_ofSmoothCompact, toH10_ofSmoothCompact,
    SobolevH10.dirichletForm_ofSmoothCompact]
@[simp] theorem bucklingForm_ofSmoothCompact (u v : SmoothCompactSupport I Ω) :
    bucklingForm (ofSmoothCompact u) (ofSmoothCompact v) = bucklingBilinForm I Ω u v := by
  rw [bucklingForm_apply, inner_ofSmoothCompact, toH10_ofSmoothCompact, toH10_ofSmoothCompact,
    SobolevH10.inner_ofSmoothCompact, add_sub_cancel_left]
lemma massForm_self_nonneg (w : SobolevH20 I Ω) : 0 ≤ massForm w w := by
  rw [massForm_apply]; exact SobolevH10.massForm_self_nonneg (toH10 w)
lemma dirichletForm_self_nonneg (w : SobolevH20 I Ω) : 0 ≤ dirichletForm w w := by
  rw [dirichletForm_apply]; exact SobolevH10.dirichletForm_self_nonneg (toH10 w)
lemma bucklingForm_self_nonneg (w : SobolevH20 I Ω) : 0 ≤ bucklingForm w w := by
  induction w using induction_on with
  | hp => exact isClosed_le continuous_const (by fun_prop)
  | h u => rw [bucklingForm_ofSmoothCompact]; exact bucklingBilinForm_self_nonneg Ω u
lemma massForm_isNonnegOn :
    (massForm (I := I) (Ω := Ω)).toBilinForm.IsNonnegOn ⊤ := fun w _ ↦ massForm_self_nonneg w
lemma dirichletForm_isNonnegOn :
    (dirichletForm (I := I) (Ω := Ω)).toBilinForm.IsNonnegOn ⊤ :=
  fun w _ ↦ dirichletForm_self_nonneg w
lemma bucklingForm_isNonnegOn :
    (bucklingForm (I := I) (Ω := Ω)).toBilinForm.IsNonnegOn ⊤ :=
  fun w _ ↦ bucklingForm_self_nonneg w
lemma ofSmoothCompact_injective : Function.Injective (ofSmoothCompact (I := I) (Ω := Ω)) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  have h0 : massBilinForm I Ω u u = 0 := by rw [← massForm_ofSmoothCompact, hu]; simp
  by_contra hune; exact (massBilinForm_isPosDefOn Ω u trivial hune).ne' h0

section GreenH20

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- Cauchy–Schwarz inequality on `H²₀(Ω)`: `(D(w, w))² ≤ M(w, w) B(w, w)`. -/
theorem dirichletForm_sq_le_mass_mul_buckling (w : SobolevH20 I Ω) :
    dirichletForm w w ^ 2 ≤ massForm w w * bucklingForm w w := by
  induction w using induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | h u =>
    simpa only [dirichletForm_ofSmoothCompact, massForm_ofSmoothCompact,
      bucklingForm_ofSmoothCompact] using dirichletBilinForm_sq_le_mass_mul_buckling u

private lemma exists_inner_ofSmoothCompact_right (φ : SmoothCompactSupport I Ω) :
    ∃ ψLp : Lp ℝ 2 (riemannianVolume I M), ∀ w : SobolevH20 I Ω,
      ⟪w, ofSmoothCompact φ⟫_ℝ = ⟪toLp w, ψLp⟫_ℝ := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hΔφ : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I (φ : M → ℝ)) :=
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) le_rfl φ.contMDiff
  have hΔ2φ : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I (laplaceBeltrami I (φ : M → ℝ))) :=
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) le_rfl hΔφ
  let ψ : M → ℝ := fun x ↦ φ x - laplaceBeltrami I (φ : M → ℝ) x +
    laplaceBeltrami I (laplaceBeltrami I (φ : M → ℝ)) x
  have hψ : MemLp ψ 2 (riemannianVolume I M) :=
    ((φ.continuous.sub hΔφ.continuous).add hΔ2φ.continuous).memLp_of_hasCompactSupport
      ((φ.hasCompactSupport.sub (φ.hasCompactSupport.laplaceBeltrami I)).add
        ((φ.hasCompactSupport.laplaceBeltrami I).laplaceBeltrami I))
  refine ⟨hψ.toLp _, fun w ↦ ?_⟩
  refine induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  rw [inner_ofSmoothCompact, L2.inner_toLp, massBilinForm_apply,
    dirichletBilinForm_eq_neg_integral_mul_laplaceBeltrami, bucklingBilinForm_apply]
  dsimp only
  have hgreen2 : ∫ x, laplaceBeltrami I (u : M → ℝ) x * laplaceBeltrami I (φ : M → ℝ) x
        ∂riemannianVolume I M =
      ∫ x, u x * laplaceBeltrami I (laplaceBeltrami I (φ : M → ℝ)) x ∂riemannianVolume I M :=
    (integral_mul_laplaceBeltrami_right_eq_left (u.contMDiff.of_le (by simp))
      u.hasCompactSupport (hΔφ.of_le (by simp))).symm
  rw [hgreen2]
  have h1 := integrable_mul_smoothCompact I u φ
  have h2 : Integrable (fun x ↦ u x * laplaceBeltrami I (φ : M → ℝ) x) (riemannianVolume I M) :=
    (u.continuous.mul hΔφ.continuous).integrable_of_hasCompactSupport u.hasCompactSupport.mul_right
  have h3 : Integrable (fun x ↦ u x * laplaceBeltrami I (laplaceBeltrami I (φ : M → ℝ)) x)
      (riemannianVolume I M) :=
    (u.continuous.mul hΔ2φ.continuous).integrable_of_hasCompactSupport u.hasCompactSupport.mul_right
  have hadd := integral_add (f := fun x ↦ u x * φ x - u x * laplaceBeltrami I (φ : M → ℝ) x)
    (g := fun x ↦ u x * laplaceBeltrami I (laplaceBeltrami I (φ : M → ℝ)) x) (h1.sub h2) h3
  rw [← sub_eq_add_neg, ← integral_sub h1 h2, ← hadd]
  refine integral_congr_ae ?_
  filter_upwards [SobolevH10.toLp_ofSmoothCompact_ae_eq u] with x hu
  simp only [toLp_apply, toH10_ofSmoothCompact, RCLike.inner_apply, conj_trivial, hu, ψ]; ring

/-- **Injectivity of `SobolevH20.toLp`**. -/
theorem toLp_injective : Function.Injective (toLp (I := I) (Ω := Ω)) := by
  refine (injective_iff_map_eq_zero toLp).2 fun w hw ↦ ?_
  refine denseRange_ofSmoothCompact.eq_zero_of_inner_left ℝ fun φ ↦ ?_
  obtain ⟨ψLp, hψ⟩ := exists_inner_ofSmoothCompact_right φ
  rw [hψ w, hw, inner_zero_left]

/-- **Injectivity of `SobolevH20.toH10`**. -/
theorem toH10_injective : Function.Injective (toH10 (I := I) (Ω := Ω)) := fun _ _ h ↦
  toLp_injective (by rw [toLp_apply, toLp_apply, h])

/-- `SobolevH20.massForm` is strictly positive definite on `H²₀(Ω)`. -/
theorem isPosDefOn_massForm :
    (massForm (I := I) (Ω := Ω)).toBilinForm.IsPosDefOn ⊤ := fun w _ hwne ↦ by
  change 0 < massForm w w; rw [massForm_apply]
  exact SobolevH10.isPosDefOn_massForm (toH10 w) trivial fun h0 ↦
    hwne (toH10_injective (by simpa using h0))

/-- Under a Poincaré inequality, `SobolevH20.dirichletForm` is strictly positive definite on
`H²₀(Ω)`. -/
theorem isPosDefOn_dirichletForm_of_poincare {C : ℝ} (hC : 0 < C)
    (hP : ∀ u : SmoothCompactSupport I Ω,
      massBilinForm I Ω u u ≤ C * dirichletBilinForm I Ω u u) :
    (dirichletForm (I := I) (Ω := Ω)).toBilinForm.IsPosDefOn ⊤ := fun w _ hwne ↦ by
  change 0 < dirichletForm w w; rw [dirichletForm_apply]
  exact SobolevH10.isPosDefOn_dirichletForm_of_poincare hC hP (toH10 w) trivial fun h0 ↦
    hwne (toH10_injective (by simpa using h0))

/-- Under a Poincaré inequality, `SobolevH20.bucklingForm` is strictly positive definite on
`H²₀(Ω)`. -/
theorem isPosDefOn_bucklingForm_of_poincare {C : ℝ} (hC : 0 < C)
    (hP : ∀ u : SmoothCompactSupport I Ω,
      massBilinForm I Ω u u ≤ C * dirichletBilinForm I Ω u u) :
    (bucklingForm (I := I) (Ω := Ω)).toBilinForm.IsPosDefOn ⊤ := fun w _ hwne ↦ by
  have hm : 0 < massForm w w := isPosDefOn_massForm w trivial hwne
  have hd : 0 < dirichletForm w w := isPosDefOn_dirichletForm_of_poincare hC hP w trivial hwne
  change 0 < bucklingForm w w
  nlinarith [dirichletForm_sq_le_mass_mul_buckling w, sq_pos_of_pos hd]

end GreenH20

section HessianFormH20

variable [T2Space M]

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma abs_ricci_apply_le_of_diag_bound {C : ℝ} {x : M}
    (hRic : ∀ v : TangentSpace I x, |(leviCivitaConnection I M).ricciTensor x v v| ≤ C * ‖v‖ ^ 2)
    (v w : TangentSpace I x) :
    |(leviCivitaConnection I M).ricciTensor x v w| ≤ C * ‖v‖ * ‖w‖ := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hmc := isMetricCompatible_leviCivitaConnection I (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  have hsymm : ∀ a b, (leviCivitaConnection I M).ricciTensor x a b =
      (leviCivitaConnection I M).ricciTensor x b a := fun a b ↦
    IsMetricCompatible.ricciTensor_comm (cov := leviCivitaConnection I M) hmc ht x a b
  by_cases hv : v = 0
  · subst hv; simp
  by_cases hw : w = 0
  · subst hw; simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set a := ‖v‖⁻¹ • v; set b := ‖w‖⁻¹ • w
  have ha1 : ‖a‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hvpos.ne']
  have hb1 : ‖b‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwpos), inv_mul_cancel₀ hwpos.ne']
  have hpol : 4 * (leviCivitaConnection I M).ricciTensor x a b =
      (leviCivitaConnection I M).ricciTensor x (a + b) (a + b) -
        (leviCivitaConnection I M).ricciTensor x (a - b) (a - b) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hsymm b a]; ring
  have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 4 := by
    have h := parallelogram_law_with_norm ℝ a b; rw [ha1, hb1] at h; nlinarith
  have hab : |(leviCivitaConnection I M).ricciTensor x a b| ≤ C := by
    have h4 : |4 * (leviCivitaConnection I M).ricciTensor x a b| ≤ 4 * C := by
      rw [hpol]
      exact (abs_sub _ _).trans ((add_le_add (hRic (a + b)) (hRic (a - b))).trans_eq
        (by rw [← mul_add, hpar]; ring))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4; linarith
  have hscale : (leviCivitaConnection I M).ricciTensor x v w =
      ‖v‖ * ‖w‖ * (leviCivitaConnection I M).ricciTensor x a b := by
    simp only [a, b, map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp [hvpos.ne', hwpos.ne']
  rw [hscale, abs_mul, abs_of_pos (mul_pos hvpos hwpos)]
  nlinarith [mul_le_mul_of_nonneg_left hab (mul_pos hvpos hwpos).le]

private lemma abs_ricciGradBilinForm_le {C : ℝ} (hC : 0 ≤ C)
    (hRic : ∀ x ∈ (Ω : Set M), ∀ v : TangentSpace I x,
      |(leviCivitaConnection I M).ricciTensor x v v| ≤ C * ‖v‖ ^ 2)
    (u v : SmoothCompactSupport I Ω) :
    |ricciGradBilinForm I Ω u v| ≤
      C * ‖PreSobolevH20.toPre u‖ * ‖PreSobolevH20.toPre v‖ := by
  have hnorm_supp : ∀ w : SmoothCompactSupport I Ω,
      HasCompactSupport (fun x ↦ ‖mgradient I (w : M → ℝ) x‖) := fun w ↦ by
    refine HasCompactSupport.of_support_subset_isCompact w.hasCompactSupport.isCompact fun x hx ↦ ?_
    by_contra hnot
    exact hx (by simp [mgradient_eq_zero_of_notMem_tsupport hnot])
  have hgu_lp : MemLp (fun x ↦ ‖mgradient I (u : M → ℝ) x‖) 2 (riemannianVolume I M) :=
    (continuous_norm_mgradient (u.contMDiff.of_le (by simp))).memLp_of_hasCompactSupport
      (hnorm_supp u)
  have hgv_lp : MemLp (fun x ↦ ‖mgradient I (v : M → ℝ) x‖) 2 (riemannianVolume I M) :=
    (continuous_norm_mgradient (v.contMDiff.of_le (by simp))).memLp_of_hasCompactSupport
      (hnorm_supp v)
  have hint_prod : Integrable (fun x ↦ ‖mgradient I (u : M → ℝ) x‖ * ‖mgradient I (v : M → ℝ) x‖)
      (riemannianVolume I M) := by
    have h := hgu_lp.integrable_inner (𝕜 := ℝ) hgv_lp
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm (‖mgradient I (v : M → ℝ) _‖)] using h
  have hbound : |ricciGradBilinForm I Ω u v| ≤
      C * ∫ x, ‖mgradient I (u : M → ℝ) x‖ * ‖mgradient I (v : M → ℝ) x‖ ∂riemannianVolume I M := by
    rw [ricciGradBilinForm_apply, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans
      (integral_mono (integrable_ricci_mgradient I u v).abs (hint_prod.const_mul C) fun x ↦ ?_)
    by_cases hx : x ∈ (Ω : Set M)
    · rw [← mul_assoc]; exact abs_ricci_apply_le_of_diag_bound (hRic x hx) _ _
    · simp [mgradient_eq_zero_of_notMem_tsupport fun h ↦ hx (u.tsupport_subset h)]
  have hcs : ∫ x, ‖mgradient I (u : M → ℝ) x‖ * ‖mgradient I (v : M → ℝ) x‖ ∂riemannianVolume I M ≤
      ‖hgu_lp.toLp _‖ * ‖hgv_lp.toLp _‖ := by
    have hinner : ⟪hgu_lp.toLp _, hgv_lp.toLp _⟫_ℝ =
        ∫ x, ‖mgradient I (u : M → ℝ) x‖ * ‖mgradient I (v : M → ℝ) x‖ ∂riemannianVolume I M := by
      rw [L2.inner_toLp]; refine integral_congr_ae ?_
      filter_upwards [hgu_lp.coeFn_toLp] with x hx; simp [hx, mul_comm]
    rw [← hinner]; exact real_inner_le_norm _ _
  have hnorm_le : ∀ (w : SmoothCompactSupport I Ω)
      (hw : MemLp (fun x ↦ ‖mgradient I (w : M → ℝ) x‖) 2 (riemannianVolume I M)),
      ‖hw.toLp _‖ ≤ ‖PreSobolevH20.toPre w‖ := fun w hw ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, PreSobolevH20.inner_toPre]
    have hsq : ⟪hw.toLp _, hw.toLp _⟫_ℝ = dirichletBilinForm I Ω w w := by
      rw [L2.inner_toLp, dirichletBilinForm_apply]; refine integral_congr_ae ?_
      filter_upwards [hw.coeFn_toLp] with x hx; rw [real_inner_self_eq_norm_sq]; simp [hx]
    rw [hsq]; linarith [massBilinForm_self_nonneg Ω w, bucklingBilinForm_self_nonneg Ω w]
  calc |ricciGradBilinForm I Ω u v|
      ≤ C * (‖hgu_lp.toLp _‖ * ‖hgv_lp.toLp _‖) :=
        hbound.trans (mul_le_mul_of_nonneg_left hcs hC)
    _ ≤ C * (‖PreSobolevH20.toPre u‖ * ‖PreSobolevH20.toPre v‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hnorm_le u hgu_lp) (hnorm_le v hgv_lp) (norm_nonneg _) (norm_nonneg _)) hC
    _ = C * ‖PreSobolevH20.toPre u‖ * ‖PreSobolevH20.toPre v‖ := by ring

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
variable (I Ω) in
/-- Bounded Ricci curvature predicate on `Ω`:
`∃ C ≥ 0, ∀ x ∈ Ω, ∀ v, |Ric_x(v, v)| ≤ C * ‖v‖²`. -/
def HasBoundedRicciOn : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ (Ω : Set M), ∀ v : TangentSpace I x,
    |(leviCivitaConnection I M).ricciTensor x v v| ≤ C * ‖v‖ ^ 2

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
lemma hasBoundedRicciOn_iff :
    HasBoundedRicciOn I Ω ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ (Ω : Set M), ∀ v : TangentSpace I x,
        |(leviCivitaConnection I M).ricciTensor x v v| ≤ C * ‖v‖ ^ 2 := (Iff.rfl)

/-- Continuous Ricci-gradient bilinear form on `SobolevH20 I Ω` when Ricci is bounded on `Ω`. -/
def ricciGradForm (hRic : HasBoundedRicciOn I Ω) :
    SobolevH20 I Ω →L[ℝ] SobolevH20 I Ω →L[ℝ] ℝ :=
  let hRic' := hasBoundedRicciOn_iff.mp hRic
  let C := hRic'.choose
  have hC : 0 ≤ C := hRic'.choose_spec.1
  have hB := hRic'.choose_spec.2
  let preBilin : PreSobolevH20 I Ω →L[ℝ] PreSobolevH20 I Ω →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      ((ricciGradBilinForm I Ω).comp PreSobolevH20.ofPre.toLinearMap
        PreSobolevH20.ofPre.toLinearMap) C fun u v ↦ by
      rw [Real.norm_eq_abs]
      exact abs_ricciGradBilinForm_le hC hB (PreSobolevH20.ofPre u) (PreSobolevH20.ofPre v)
  let extR_lin : PreSobolevH20 I Ω →ₗ[ℝ] (SobolevH20 I Ω →L[ℝ] ℝ) :=
    { toFun u := (preBilin u).fromCompletion
      map_add' u v := by
        ext w; refine induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun z ↦ ?_
        simp only [_root_.add_apply, ofSmoothCompact_apply,
          ContinuousLinearMap.fromCompletion_apply_coe, map_add]
      map_smul' c u := by
        ext w; refine induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun z ↦ ?_
        simp only [RingHom.id_apply, _root_.smul_apply, ofSmoothCompact_apply,
          ContinuousLinearMap.fromCompletion_apply_coe, map_smul] }
  let extR : PreSobolevH20 I Ω →L[ℝ] (SobolevH20 I Ω →L[ℝ] ℝ) :=
    LinearMap.mkContinuous extR_lin C fun u ↦
      ContinuousLinearMap.opNorm_le_bound (extR_lin u) (mul_nonneg hC (norm_nonneg u)) fun w ↦ by
        induction w using induction_on with
        | hp => exact isClosed_le (by fun_prop) (by fun_prop)
        | h z =>
          change ‖(preBilin u).fromCompletion (ofSmoothCompact z)‖ ≤ _
          rw [ofSmoothCompact_apply, ContinuousLinearMap.fromCompletion_apply_coe,
            UniformSpace.Completion.norm_coe]
          have hnorm_pre : ‖preBilin‖ ≤ C := LinearMap.mkContinuous₂_norm_le _ hC _
          exact (preBilin.le_opNorm₂ u (PreSobolevH20.toPre z)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm_pre (norm_nonneg u))
              (norm_nonneg _))
  extR.fromCompletion

@[simp] theorem ricciGradForm_ofSmoothCompact (hRic : HasBoundedRicciOn I Ω)
    (u v : SmoothCompactSupport I Ω) :
    ricciGradForm hRic (ofSmoothCompact u) (ofSmoothCompact v) =
      ricciGradBilinForm I Ω u v := by
  dsimp only [ricciGradForm]
  rw [ofSmoothCompact_apply, ofSmoothCompact_apply, ContinuousLinearMap.fromCompletion_apply_coe]
  change ((LinearMap.mkContinuous₂ _ _ _ (PreSobolevH20.toPre u)).fromCompletion)
    (PreSobolevH20.toPre v : SobolevH20 I Ω) = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]; rfl

/-- Continuous integrated Hessian bilinear form `bucklingForm - ricciGradForm hRic` on
`SobolevH20 I Ω`. -/
def hessianForm (hRic : HasBoundedRicciOn I Ω) :
    SobolevH20 I Ω →L[ℝ] SobolevH20 I Ω →L[ℝ] ℝ := bucklingForm - ricciGradForm hRic

@[simp] lemma hessianForm_apply (hRic : HasBoundedRicciOn I Ω) (w v : SobolevH20 I Ω) :
    hessianForm hRic w v = bucklingForm w v - ricciGradForm hRic w v := (rfl)

theorem hessianForm_ofSmoothCompact (hRic : HasBoundedRicciOn I Ω)
    (u v : SmoothCompactSupport I Ω) :
    hessianForm hRic (ofSmoothCompact u) (ofSmoothCompact v) = hessianBilinForm I Ω u v := by
  rw [hessianForm_apply, bucklingForm_ofSmoothCompact, ricciGradForm_ofSmoothCompact,
    hessianBilinForm_apply]

/-- **Reilly identity on `H²₀(Ω)`**: `hessianForm w w + ricciGradForm w w = bucklingForm w w`. -/
theorem hessianForm_apply_self_add_ricciGradForm (hRic : HasBoundedRicciOn I Ω)
    (w : SobolevH20 I Ω) : hessianForm hRic w w + ricciGradForm hRic w w = bucklingForm w w := by
  rw [hessianForm_apply, sub_add_cancel]

theorem hessianForm_self_nonneg [I.Boundaryless] [SigmaCompactSpace M]
    (hRic : HasBoundedRicciOn I Ω) (w : SobolevH20 I Ω) : 0 ≤ hessianForm hRic w w := by
  induction w using induction_on with
  | hp => exact isClosed_le continuous_const (by fun_prop)
  | h u => rw [hessianForm_ofSmoothCompact]; exact hessianBilinForm_self_nonneg Ω u

lemma hessianForm_isNonnegOn [I.Boundaryless] [SigmaCompactSpace M]
    (hRic : HasBoundedRicciOn I Ω) :
    (hessianForm hRic).toBilinForm.IsNonnegOn ⊤ := fun w _ ↦ hessianForm_self_nonneg hRic w
end HessianFormH20
end SobolevH20
end SobolevH20Section

/-! ### Section 3: Variational Eigenvalues and Smooth Density Reduction -/

section VariationalEigenvalues

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The `k`-th (0-indexed) variational Dirichlet Laplacian eigenvalue of `Ω ⊆ M` on `H¹₀(Ω)`. -/
def dirichletEigenvalue (Ω : Opens M) (k : ℕ) : ℝ :=
  (SobolevH10.dirichletForm (I := I) (Ω := Ω)).toBilinForm.courantFischer
    (SobolevH10.massForm (I := I) (Ω := Ω)).toBilinForm ⊤ k

lemma dirichletEigenvalue_def (Ω : Opens M) (k : ℕ) :
    dirichletEigenvalue I Ω k =
      (SobolevH10.dirichletForm (I := I) (Ω := Ω)).toBilinForm.courantFischer
        (SobolevH10.massForm (I := I) (Ω := Ω)).toBilinForm ⊤ k := (rfl)

section SecondOrderEigenvalues

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The `k`-th (0-indexed) variational clamped buckling eigenvalue of `Ω ⊆ M` on `H²₀(Ω)`. -/
def bucklingEigenvalue (Ω : Opens M) (k : ℕ) : ℝ :=
  (SobolevH20.bucklingForm (I := I) (Ω := Ω)).toBilinForm.courantFischer
    (SobolevH20.dirichletForm (I := I) (Ω := Ω)).toBilinForm ⊤ k

lemma bucklingEigenvalue_def (Ω : Opens M) (k : ℕ) :
    bucklingEigenvalue I Ω k =
      (SobolevH20.bucklingForm (I := I) (Ω := Ω)).toBilinForm.courantFischer
        (SobolevH20.dirichletForm (I := I) (Ω := Ω)).toBilinForm ⊤ k := (rfl)

/-- The `k`-th (0-indexed) variational Hessian-buckling eigenvalue of `Ω ⊆ M` on `H²₀(Ω)`. -/
def hessianBucklingEigenvalue [T2Space M]
    (Ω : Opens M) (hRic : SobolevH20.HasBoundedRicciOn I Ω) (k : ℕ) : ℝ :=
  (SobolevH20.hessianForm hRic).toBilinForm.courantFischer
    (SobolevH20.dirichletForm (I := I) (Ω := Ω)).toBilinForm ⊤ k

lemma hessianBucklingEigenvalue_def [T2Space M]
    (Ω : Opens M) (hRic : SobolevH20.HasBoundedRicciOn I Ω) (k : ℕ) :
    hessianBucklingEigenvalue I Ω hRic k =
      (SobolevH20.hessianForm hRic).toBilinForm.courantFischer
        (SobolevH20.dirichletForm (I := I) (Ω := Ω)).toBilinForm ⊤ k := (rfl)
end SecondOrderEigenvalues

section DensityReduction

private lemma dense_range_submodule {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [AddCommGroup X] [Module ℝ X] {f : X →ₗ[ℝ] Y} (hdense : DenseRange f) :
    ∀ x ∈ (⊤ : Submodule ℝ Y), ∀ ε > 0, ∃ y ∈ LinearMap.range f, ‖x - y‖ < ε := fun x _ ε hε ↦ by
  obtain ⟨z, hz⟩ := Metric.denseRange_iff.mp hdense x ε hε
  rw [dist_eq_norm] at hz; exact ⟨f z, ⟨z, rfl⟩, hz⟩

/-- Transport nonemptiness of `courantFischerSet` along an injective linear map. -/
lemma courantFischerSet_nonempty_of_smooth {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {a b : BilinForm ℝ Y} {f : X →ₗ[ℝ] Y}
    (hf : Function.Injective f) {k : ℕ}
    (hne : ((a.comp f f).courantFischerSet (b.comp f f) ⊤ k).Nonempty) :
    (a.courantFischerSet b ⊤ k).Nonempty := by
  obtain ⟨_, W, ⟨_, hFin, hDim⟩, rfl⟩ := hne
  let eW : W ≃ₗ[ℝ] W.map f := Submodule.equivMapOfInjective f hf W
  exact ⟨_, W.map f, ⟨le_top, Module.Finite.equiv eW, by rw [← eW.finrank_eq, hDim]⟩, rfl⟩

variable {I} [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Smooth density reduction for Dirichlet eigenvalues**. -/
theorem dirichletEigenvalue_eq_smooth {Ω : Opens M} {k : ℕ}
    (hne : ((dirichletBilinForm I Ω).courantFischerSet (massBilinForm I Ω) ⊤ k).Nonempty) :
    dirichletEigenvalue I Ω k =
      (dirichletBilinForm I Ω).courantFischer (massBilinForm I Ω) ⊤ k := by
  have hcomp_d : (SobolevH10.dirichletForm (I := I) (Ω := Ω)).toBilinForm.comp
      SobolevH10.ofSmoothCompact SobolevH10.ofSmoothCompact = dirichletBilinForm I Ω := by
    ext u v; exact SobolevH10.dirichletForm_ofSmoothCompact u v
  have hcomp_m : (SobolevH10.massForm (I := I) (Ω := Ω)).toBilinForm.comp
      SobolevH10.ofSmoothCompact SobolevH10.ofSmoothCompact = massBilinForm I Ω := by
    ext u v; exact SobolevH10.massForm_ofSmoothCompact u v
  have hne_H10 := courantFischerSet_nonempty_of_smooth SobolevH10.ofSmoothCompact_injective
    (a := (SobolevH10.dirichletForm (I := I) (Ω := Ω)).toBilinForm)
    (b := (SobolevH10.massForm (I := I) (Ω := Ω)).toBilinForm) (by rwa [hcomp_d, hcomp_m])
  rw [dirichletEigenvalue_def,
    LinearMap.BilinForm.courantFischer_eq_of_dense_submodule
      SobolevH10.dirichletForm SobolevH10.massForm le_top
      (dense_range_submodule SobolevH10.denseRange_ofSmoothCompact)
      SobolevH10.isPosDefOn_massForm SobolevH10.dirichletForm_isNonnegOn hne_H10,
    ← Submodule.map_top, ← LinearMap.BilinForm.courantFischer_comp_of_injective _ _
      SobolevH10.ofSmoothCompact_injective ⊤ k, hcomp_d, hcomp_m]

lemma dirichletEigenvalue_nonneg {Ω : Opens M} (k : ℕ) : 0 ≤ dirichletEigenvalue I Ω k := by
  rw [dirichletEigenvalue_def]
  exact LinearMap.BilinForm.courantFischer_nonneg SobolevH10.dirichletForm_isNonnegOn
    SobolevH10.isPosDefOn_massForm k

/-- **Domain monotonicity for Dirichlet eigenvalues**. -/
theorem dirichletEigenvalue_le_of_le {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂) {k : ℕ}
    (hne₁ : ((dirichletBilinForm I Ω₁).courantFischerSet (massBilinForm I Ω₁) ⊤ k).Nonempty) :
    dirichletEigenvalue I Ω₂ k ≤ dirichletEigenvalue I Ω₁ k := by
  let ι := SmoothCompactSupport.inclusion (I := I) h
  have hcomp_d : (dirichletBilinForm I Ω₂).comp ι ι = dirichletBilinForm I Ω₁ := by
    ext u v
    simp only [LinearMap.BilinForm.comp_apply, dirichletBilinForm_apply, ι,
      SmoothCompactSupport.inclusion_coe]
  have hcomp_m : (massBilinForm I Ω₂).comp ι ι = massBilinForm I Ω₁ := by
    ext u v
    simp only [LinearMap.BilinForm.comp_apply, massBilinForm_apply, ι,
      SmoothCompactSupport.inclusion_apply]
  have hne₂ := courantFischerSet_nonempty_of_smooth
    (a := dirichletBilinForm I Ω₂) (b := massBilinForm I Ω₂)
    (SmoothCompactSupport.inclusion_injective (I := I) h) (by rwa [hcomp_d, hcomp_m])
  rw [dirichletEigenvalue_eq_smooth hne₁, dirichletEigenvalue_eq_smooth hne₂,
    ← hcomp_d, ← hcomp_m,
    LinearMap.BilinForm.courantFischer_comp_of_injective _ _
      (SmoothCompactSupport.inclusion_injective (I := I) h) ⊤ k]
  obtain ⟨_, W, ⟨_, hFin, hDim⟩, rfl⟩ := hne₁
  let eW : W ≃ₗ[ℝ] W.map ι :=
    Submodule.equivMapOfInjective ι (SmoothCompactSupport.inclusion_injective (I := I) h) W
  exact LinearMap.BilinForm.courantFischer_le_of_le le_top
    ⟨_, W.map ι, ⟨Submodule.map_mono le_top, Module.Finite.equiv eW,
      by rw [← eW.finrank_eq, hDim]⟩, rfl⟩
    (LinearMap.BilinForm.bddBelow_courantFischerSet_of_nonneg
      (dirichletBilinForm_isNonnegOn Ω₂) (massBilinForm_isPosDefOn Ω₂) k)

/-- **Smooth density reduction for clamped buckling eigenvalues**. -/
theorem bucklingEigenvalue_eq_smooth {Ω : Opens M} {k : ℕ} {C : ℝ} (hC : 0 < C)
    (hP : ∀ u : SmoothCompactSupport I Ω,
      massBilinForm I Ω u u ≤ C * dirichletBilinForm I Ω u u)
    (hne : ((bucklingBilinForm I Ω).courantFischerSet (dirichletBilinForm I Ω) ⊤ k).Nonempty) :
    bucklingEigenvalue I Ω k =
      (bucklingBilinForm I Ω).courantFischer (dirichletBilinForm I Ω) ⊤ k := by
  have hcomp_b : (SobolevH20.bucklingForm (I := I) (Ω := Ω)).toBilinForm.comp
      SobolevH20.ofSmoothCompact SobolevH20.ofSmoothCompact = bucklingBilinForm I Ω := by
    ext u v; exact SobolevH20.bucklingForm_ofSmoothCompact u v
  have hcomp_d : (SobolevH20.dirichletForm (I := I) (Ω := Ω)).toBilinForm.comp
      SobolevH20.ofSmoothCompact SobolevH20.ofSmoothCompact = dirichletBilinForm I Ω := by
    ext u v; exact SobolevH20.dirichletForm_ofSmoothCompact u v
  have hne_H20 := courantFischerSet_nonempty_of_smooth SobolevH20.ofSmoothCompact_injective
    (a := (SobolevH20.bucklingForm (I := I) (Ω := Ω)).toBilinForm)
    (b := (SobolevH20.dirichletForm (I := I) (Ω := Ω)).toBilinForm)
    (by rwa [hcomp_b, hcomp_d])
  rw [bucklingEigenvalue_def,
    LinearMap.BilinForm.courantFischer_eq_of_dense_submodule
      SobolevH20.bucklingForm SobolevH20.dirichletForm le_top
      (dense_range_submodule SobolevH20.denseRange_ofSmoothCompact)
      (SobolevH20.isPosDefOn_dirichletForm_of_poincare hC hP)
      SobolevH20.bucklingForm_isNonnegOn hne_H20,
    ← Submodule.map_top,
    ← LinearMap.BilinForm.courantFischer_comp_of_injective _ _
      SobolevH20.ofSmoothCompact_injective ⊤ k, hcomp_b, hcomp_d]

/-- **Smooth density reduction for Hessian-buckling eigenvalues**. -/
theorem hessianBucklingEigenvalue_eq_smooth {Ω : Opens M}
    (hRic : SobolevH20.HasBoundedRicciOn I Ω) {k : ℕ} {C : ℝ} (hC : 0 < C)
    (hP : ∀ u : SmoothCompactSupport I Ω,
      massBilinForm I Ω u u ≤ C * dirichletBilinForm I Ω u u)
    (hne : ((hessianBilinForm I Ω).courantFischerSet (dirichletBilinForm I Ω) ⊤ k).Nonempty) :
    hessianBucklingEigenvalue I Ω hRic k =
      (hessianBilinForm I Ω).courantFischer (dirichletBilinForm I Ω) ⊤ k := by
  have hcomp_h : (SobolevH20.hessianForm hRic).toBilinForm.comp
      SobolevH20.ofSmoothCompact SobolevH20.ofSmoothCompact = hessianBilinForm I Ω := by
    ext u v; exact SobolevH20.hessianForm_ofSmoothCompact hRic u v
  have hcomp_d : (SobolevH20.dirichletForm (I := I) (Ω := Ω)).toBilinForm.comp
      SobolevH20.ofSmoothCompact SobolevH20.ofSmoothCompact = dirichletBilinForm I Ω := by
    ext u v; exact SobolevH20.dirichletForm_ofSmoothCompact u v
  have hne_H20 := courantFischerSet_nonempty_of_smooth SobolevH20.ofSmoothCompact_injective
    (a := (SobolevH20.hessianForm hRic).toBilinForm)
    (b := (SobolevH20.dirichletForm (I := I) (Ω := Ω)).toBilinForm)
    (by rwa [hcomp_h, hcomp_d])
  rw [hessianBucklingEigenvalue_def,
    LinearMap.BilinForm.courantFischer_eq_of_dense_submodule
      (SobolevH20.hessianForm hRic) SobolevH20.dirichletForm le_top
      (dense_range_submodule SobolevH20.denseRange_ofSmoothCompact)
      (SobolevH20.isPosDefOn_dirichletForm_of_poincare hC hP)
      (SobolevH20.hessianForm_isNonnegOn hRic) hne_H20,
    ← Submodule.map_top,
    ← LinearMap.BilinForm.courantFischer_comp_of_injective _ _
      SobolevH20.ofSmoothCompact_injective ⊤ k, hcomp_h, hcomp_d]

lemma bucklingEigenvalue_nonneg {Ω : Opens M} {C : ℝ} (hC : 0 < C)
    (hP : ∀ u : SmoothCompactSupport I Ω,
      massBilinForm I Ω u u ≤ C * dirichletBilinForm I Ω u u) (k : ℕ) :
    0 ≤ bucklingEigenvalue I Ω k := by
  rw [bucklingEigenvalue_def]
  exact LinearMap.BilinForm.courantFischer_nonneg SobolevH20.bucklingForm_isNonnegOn
    (SobolevH20.isPosDefOn_dirichletForm_of_poincare hC hP) k

/-- **Domain monotonicity for clamped buckling eigenvalues**. -/
theorem bucklingEigenvalue_le_of_le {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂) {k : ℕ} {C : ℝ} (hC : 0 < C)
    (hP₂ : ∀ u : SmoothCompactSupport I Ω₂,
      massBilinForm I Ω₂ u u ≤ C * dirichletBilinForm I Ω₂ u u)
    (hne₁ : ((bucklingBilinForm I Ω₁).courantFischerSet (dirichletBilinForm I Ω₁) ⊤ k).Nonempty) :
    bucklingEigenvalue I Ω₂ k ≤ bucklingEigenvalue I Ω₁ k := by
  let ι := SmoothCompactSupport.inclusion (I := I) h
  have hcomp_b : (bucklingBilinForm I Ω₂).comp ι ι = bucklingBilinForm I Ω₁ := by
    ext u v
    simp only [LinearMap.BilinForm.comp_apply, bucklingBilinForm_apply, ι,
      SmoothCompactSupport.inclusion_coe]
  have hcomp_d : (dirichletBilinForm I Ω₂).comp ι ι = dirichletBilinForm I Ω₁ := by
    ext u v
    simp only [LinearMap.BilinForm.comp_apply, dirichletBilinForm_apply, ι,
      SmoothCompactSupport.inclusion_coe]
  have hcomp_m : (massBilinForm I Ω₂).comp ι ι = massBilinForm I Ω₁ := by
    ext u v
    simp only [LinearMap.BilinForm.comp_apply, massBilinForm_apply, ι,
      SmoothCompactSupport.inclusion_apply]
  have hP₁ : ∀ u : SmoothCompactSupport I Ω₁,
      massBilinForm I Ω₁ u u ≤ C * dirichletBilinForm I Ω₁ u u := fun u ↦ by
    simpa only [← hcomp_m, ← hcomp_d, LinearMap.BilinForm.comp_apply] using hP₂ (ι u)
  have hne₂ := courantFischerSet_nonempty_of_smooth
    (a := bucklingBilinForm I Ω₂) (b := dirichletBilinForm I Ω₂)
    (SmoothCompactSupport.inclusion_injective (I := I) h) (by rwa [hcomp_b, hcomp_d])
  rw [bucklingEigenvalue_eq_smooth hC hP₁ hne₁, bucklingEigenvalue_eq_smooth hC hP₂ hne₂,
    ← hcomp_b, ← hcomp_d,
    LinearMap.BilinForm.courantFischer_comp_of_injective _ _
      (SmoothCompactSupport.inclusion_injective (I := I) h) ⊤ k]
  obtain ⟨_, W, ⟨_, hFin, hDim⟩, rfl⟩ := hne₁
  let eW : W ≃ₗ[ℝ] W.map ι :=
    Submodule.equivMapOfInjective ι (SmoothCompactSupport.inclusion_injective (I := I) h) W
  exact LinearMap.BilinForm.courantFischer_le_of_le le_top
    ⟨_, W.map ι, ⟨Submodule.map_mono le_top, Module.Finite.equiv eW,
      by rw [← eW.finrank_eq, hDim]⟩, rfl⟩
    (LinearMap.BilinForm.bddBelow_courantFischerSet_of_nonneg
      (bucklingBilinForm_isNonnegOn Ω₂) (dirichletBilinForm_isPosDefOn_of_poincare hC hP₂) k)

end DensityReduction

end VariationalEigenvalues

end TauCeti.Manifold

end
