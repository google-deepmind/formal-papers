module

public import PaperLib.Geometry.Finsler.AlphaBeta
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Legendre.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Pseudo-Finsler Metrics, Model Geodesic Sprays, and Manifold Finsler-Ricci Curvature

Foundational coordinate-free and model-space infrastructure for smooth pseudo-Finsler metrics of
arbitrary signature on smooth manifolds, proved under standard Lean axioms:

1. **Conic subbundles & fiber calculus**: open conic subbundles `A ⊆ TM` with nonempty fibers,
   fiberwise velocity derivative `fiberHalfSqDeriv` via `TauCeti.legendreMap`, fiberwise
   fundamental tensor `fiberFundamentalTensor` via `TauCeti.fiberHessian`, Finsler curve length
   `manifoldCurveLength`, smooth pseudo-Finsler metrics `IsManifoldFinslerMetric`, Euler identities,
   and strict positivity / zero-section exclusion (`IsManifoldFinslerMetric.pos`,
   `IsManifoldFinslerMetric.snd_ne_zero`) when `[Nontrivial E]`.
2. **Model-space spray, nonlinear connection & curvature**: canonical geodesic spray
   `modelGeodesicSpray`, Barthel/Berwald nonlinear connection `modelNonlinearConn`, horizontal
   derivative `modelHorizDeriv`, nonlinear curvature `modelNonlinearCurvature`, model Finsler-Ricci
   scalar `modelFinslerRicciScalar`, pseudo-Riemannian Christoffel specializations, and forward and
   converse horizontal-constancy equivalences.
3. **Manifold Finsler-Ricci scalar & tensor**: preferred-chart local representation
   `inChartFinsler`, manifold Finsler-Ricci scalar `finslerRicciScalar`, Finsler-Ricci tensor
   `finslerRicciTensor`, Schwarz symmetry, Euler inversion, and scalar/tensor vanishing equivalence.

## Main declarations

- **Fiber calculus & metrics**: `FinslerGeometry.manifoldHalfSq`,
  `FinslerGeometry.fiberHalfSqDeriv`, `FinslerGeometry.fiberFundamentalTensor`,
  `FinslerGeometry.manifoldCurveLength`, `FinslerGeometry.IsConicSubbundle`,
  `FinslerGeometry.IsManifoldFinslerMetric`, `FinslerGeometry.IsManifoldFinslerMetric.pos`,
  `FinslerGeometry.IsManifoldFinslerMetric.snd_ne_zero`.
- **Model spray & connection**: `FinslerGeometry.modelGeodesicSpray`,
  `FinslerGeometry.modelNonlinearConn`, `FinslerGeometry.modelHorizDeriv`,
  `FinslerGeometry.modelNonlinearCurvature`, `FinslerGeometry.modelFinslerRicciScalar`,
  `FinslerGeometry.apply_modelGeodesicSpray`,
  `FinslerGeometry.modelGeodesicSpray_of_halfSq_bilin`,
  `FinslerGeometry.modelNonlinearConn_of_halfSq_bilin`,
  `FinslerGeometry.fderiv_halfSq_pos_eq_vel_modelNonlinearConn`,
  `FinslerGeometry.modelGeodesicSpray_eq_of_symmetric_horiz_const`,
  `FinslerGeometry.modelNonlinearConn_eq_of_symmetric_horiz_const`.
- **Manifold Ricci scalar & tensor**: `FinslerGeometry.inChartFinsler`,
  `FinslerGeometry.finslerRicciScalar`, `FinslerGeometry.finslerRicciTensor`,
  `FinslerGeometry.finslerRicciTensor_symm`,
  `FinslerGeometry.finslerRicciTensor_self_of_isPosHomogeneousOn`,
  `FinslerGeometry.finslerRicciScalar_eq_zero_iff_finslerRicciTensor_eq_zero`.

## References

* Sjors Heefer, *Berwald m-Kropina spaces of arbitrary signature: Metrizability and
  Ricci-flatness*, arXiv:2407.00094 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bundle FiberBundle Manifold Module
open PaperLib
open scoped ContDiff Manifold Topology

noncomputable section

namespace FinslerGeometry

/-! ### 1. Conic Subbundles, Fiber Fundamental Tensor, and Manifold Finsler Metrics -/

section FiberCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Squared-energy functional `E_F(p) = ½ F(p)²` on the tangent bundle `TM`. -/
def manifoldHalfSq {I : ModelWithCorners ℝ E H} (F : TangentBundle I M → ℝ)
    (p : TangentBundle I M) : ℝ :=
  (1 / 2 : ℝ) * F p ^ 2

/-- Unapplied definitional equation for `manifoldHalfSq`. -/
theorem manifoldHalfSq_def {I : ModelWithCorners ℝ E H} (F : TangentBundle I M → ℝ) :
    manifoldHalfSq F = fun p ↦ (1 / 2 : ℝ) * F p ^ 2 := by
  rfl

/-- Pointwise evaluation formula `manifoldHalfSq F p = ½ F(p)²`. -/
@[simp, grind =]
theorem manifoldHalfSq_apply {I : ModelWithCorners ℝ E H} (F : TangentBundle I M → ℝ)
    (p : TangentBundle I M) :
    manifoldHalfSq F p = (1 / 2 : ℝ) * F p ^ 2 := by
  rfl

/-- Fiberwise velocity derivative `D_y(½ F(x, ·)²)(y) : T_x M →L[ℝ] ℝ` at `(x, y)`,
realized via `TauCeti.legendreMap` on `manifoldHalfSq F`. -/
def fiberHalfSqDeriv (F : TangentBundle I M → ℝ) (x : M) (y : TangentSpace I x) :
    TangentSpace I x →L[ℝ] ℝ :=
  (TauCeti.legendreMap (manifoldHalfSq F) ⟨x, y⟩).snd

/-- Unapplied definitional equation for `fiberHalfSqDeriv`. -/
theorem fiberHalfSqDeriv_def (F : TangentBundle I M → ℝ) (x : M) (y : TangentSpace I x) :
    fiberHalfSqDeriv I F x y = (TauCeti.legendreMap (manifoldHalfSq F) ⟨x, y⟩).snd := by
  rfl

/-- Evaluation of `fiberHalfSqDeriv` as the fiberwise Fréchet derivative of `½ F(x, ·)²`. -/
@[simp, grind =]
theorem fiberHalfSqDeriv_apply (F : TangentBundle I M → ℝ) (x : M) (y u : TangentSpace I x) :
    fiberHalfSqDeriv I F x y u =
      fderiv ℝ (E := E) (halfSq (fun v : E ↦ F (TotalSpace.mk' E x v))) y u := by
  exact DFunLike.congr_fun (TauCeti.legendreMap_snd (manifoldHalfSq F) ⟨x, y⟩) u

/-- Fiberwise fundamental tensor `g_{(x, y)} = D²_y(½ F(x, ·)²)(y)` on `T_x M`, realized
via `TauCeti.fiberHessian` on `manifoldHalfSq F`. -/
def fiberFundamentalTensor (F : TangentBundle I M → ℝ) (x : M) (y : TangentSpace I x) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  TauCeti.fiberHessian (manifoldHalfSq F) ⟨x, y⟩

/-- Unapplied definitional equation for `fiberFundamentalTensor`. -/
theorem fiberFundamentalTensor_def (F : TangentBundle I M → ℝ) (x : M) (y : TangentSpace I x) :
    fiberFundamentalTensor I F x y = TauCeti.fiberHessian (manifoldHalfSq F) ⟨x, y⟩ := by
  rfl

/-- Evaluation of `fiberFundamentalTensor` via model-space `FinslerGeometry.fundamentalTensor`. -/
@[simp, grind =]
theorem fiberFundamentalTensor_apply (F : TangentBundle I M → ℝ) (x : M)
    (y u v : TangentSpace I x) :
    fiberFundamentalTensor I F x y u v =
      FinslerGeometry.fundamentalTensor (E := E)
        (fun w : E ↦ F (TotalSpace.mk' E x w)) y u v := by
  exact (DFunLike.congr_fun
    (DFunLike.congr_fun (TauCeti.fiberHessian_def (manifoldHalfSq F) ⟨x, y⟩) u) v).trans
    (FinslerGeometry.fundamentalTensor_apply (E := E)
      (fun w : E ↦ F (TotalSpace.mk' E x w)) y u v).symm

/-- The Finsler length `∫ t in a..b, F(γ(t), γ'(t))` of a curve `γ : ℝ → M` over `[a, b]`. -/
def manifoldCurveLength (F : TangentBundle I M → ℝ) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, F ⟨γ t, mfderiv 𝓘(ℝ) I γ t 1⟩

/-- Definitional expansion of `manifoldCurveLength` as an interval integral. -/
theorem manifoldCurveLength_def (F : TangentBundle I M → ℝ) (γ : ℝ → M) (a b : ℝ) :
    manifoldCurveLength I F γ a b = ∫ t in a..b, F ⟨γ t, mfderiv 𝓘(ℝ) I γ t 1⟩ := by
  rfl

/-- Simplification expansion of `manifoldCurveLength` as an interval integral. -/
@[simp, grind =]
theorem manifoldCurveLength_apply (F : TangentBundle I M → ℝ) (γ : ℝ → M) (a b : ℝ) :
    manifoldCurveLength I F γ a b = ∫ t in a..b, F ⟨γ t, mfderiv 𝓘(ℝ) I γ t 1⟩ := by
  rfl

/-- Vanishing of `manifoldCurveLength` over a degenerate interval `[a, a]`. -/
theorem manifoldCurveLength_same (F : TangentBundle I M → ℝ) (γ : ℝ → M) (a : ℝ) :
    manifoldCurveLength I F γ a a = 0 :=
  intervalIntegral.integral_same

end FiberCalculus

section ConicAndMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- An open conic subbundle `A ⊆ TM` with nonempty fibers over every point of `M`. -/
def IsConicSubbundle (A : Set (TangentBundle I M)) : Prop :=
  IsOpen A ∧
    (∀ p ∈ A, ∀ c : ℝ, 0 < c → (⟨p.proj, c • p.snd⟩ : TangentBundle I M) ∈ A) ∧
    ∀ x : M, ∃ v : TangentSpace I x, (⟨x, v⟩ : TangentBundle I M) ∈ A

/-- Definitional equality for `IsConicSubbundle`. -/
theorem isConicSubbundle_def (A : Set (TangentBundle I M)) :
    IsConicSubbundle I A =
      (IsOpen A ∧
        (∀ p ∈ A, ∀ c : ℝ, 0 < c → (⟨p.proj, c • p.snd⟩ : TangentBundle I M) ∈ A) ∧
        ∀ x : M, ∃ v : TangentSpace I x, (⟨x, v⟩ : TangentBundle I M) ∈ A) := by
  rfl

/-- Characterization of `IsConicSubbundle` in terms of openness, positive scaling, and nonempty
fibers. -/
@[simp, grind =]
theorem isConicSubbundle_iff {A : Set (TangentBundle I M)} :
    IsConicSubbundle I A ↔
      IsOpen A ∧
        (∀ p ∈ A, ∀ c : ℝ, 0 < c → (⟨p.proj, c • p.snd⟩ : TangentBundle I M) ∈ A) ∧
        ∀ x : M, ∃ v : TangentSpace I x, (⟨x, v⟩ : TangentBundle I M) ∈ A := by
  rfl

private theorem contMDiff_totalSpaceMk_fiber (x : M) :
    ContMDiff 𝓘(ℝ, E) I.tangent ∞ (fun v : E ↦ TotalSpace.mk' E (E := TangentSpace I) x v) := by
  intro v₀
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_const, ?_⟩
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt' x
  let L : E →L[ℝ] E := (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x
  have hlin : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ L v₀ := L.contMDiffAt
  exact hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
    change ((trivializationAt E (TangentSpace I) x) ⟨x, v⟩).2 =
      (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x v
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx])

section ConicProjections

variable {I}

/-- Openness of `A` in `TM` for a conic subbundle. -/
theorem IsConicSubbundle.isOpen {A : Set (TangentBundle I M)} (hA : IsConicSubbundle I A) :
    IsOpen A :=
  hA.1

/-- Positive scalar invariance of `A` along tangent fibers. -/
theorem IsConicSubbundle.smul_mem {A : Set (TangentBundle I M)} (hA : IsConicSubbundle I A)
    {p : TangentBundle I M} (hp : p ∈ A) {c : ℝ} (hc : 0 < c) :
    (⟨p.proj, c • p.snd⟩ : TangentBundle I M) ∈ A :=
  hA.2.1 p hp c hc

/-- Surjectivity of the bundle projection `A → M`. -/
theorem IsConicSubbundle.exists_mem_fiber {A : Set (TangentBundle I M)}
    (hA : IsConicSubbundle I A) (x : M) :
    ∃ v : TangentSpace I x, (⟨x, v⟩ : TangentBundle I M) ∈ A :=
  hA.2.2 x

/-- Each fiber `A_x = {v ∈ T_x M | (x, v) ∈ A}` of a conic subbundle is open in `T_x M`. -/
theorem IsConicSubbundle.fiberOpen {A : Set (TangentBundle I M)} (hA : IsConicSubbundle I A)
    (x : M) : IsOpen {v : TangentSpace I x | (⟨x, v⟩ : TangentBundle I M) ∈ A} :=
  hA.isOpen.preimage (contMDiff_totalSpaceMk_fiber I x).continuous

/-- Each fiber `A_x` of a conic subbundle is a positive cone in the model space `E`. -/
theorem IsConicSubbundle.isPosCone_fiber {A : Set (TangentBundle I M)}
    (hA : IsConicSubbundle I A) (x : M) :
    LorentzFinsler.IsPosCone {v : E | (⟨x, v⟩ : TangentBundle I M) ∈ A} :=
  fun _ hv _ ht ↦ hA.smul_mem hv ht

/-- Each fiber `A_x` of a conic subbundle is nonempty. -/
theorem IsConicSubbundle.fiberNonempty {A : Set (TangentBundle I M)}
    (hA : IsConicSubbundle I A) (x : M) :
    {v : TangentSpace I x | (⟨x, v⟩ : TangentBundle I M) ∈ A}.Nonempty :=
  hA.exists_mem_fiber x

end ConicProjections

/-- A smooth pseudo-Finsler metric `(A, F)` of arbitrary signature on a smooth manifold `M`:
`A ⊆ TM` is an open conic subbundle with nonempty fibers, `F` is smooth and nonnegative on `A`,
positively `1`-homogeneous along fibers of `A`, and its fiberwise fundamental tensor is
nondegenerate at every point of `A`. -/
def IsManifoldFinslerMetric (A : Set (TangentBundle I M)) (F : TangentBundle I M → ℝ) : Prop :=
  IsConicSubbundle I A ∧
    ContMDiffOn I.tangent 𝓘(ℝ) ∞ F A ∧
    (∀ p ∈ A, 0 ≤ F p) ∧
    (∀ p ∈ A, ∀ c : ℝ, 0 < c → F ⟨p.proj, c • p.snd⟩ = c * F p) ∧
    ∀ p ∈ A, (fiberFundamentalTensor I F p.proj p.snd).toBilinForm.Nondegenerate

/-- Definitional equality for `IsManifoldFinslerMetric`. -/
theorem isManifoldFinslerMetric_def (A : Set (TangentBundle I M)) (F : TangentBundle I M → ℝ) :
    IsManifoldFinslerMetric I A F =
      (IsConicSubbundle I A ∧
        ContMDiffOn I.tangent 𝓘(ℝ) ∞ F A ∧
        (∀ p ∈ A, 0 ≤ F p) ∧
        (∀ p ∈ A, ∀ c : ℝ, 0 < c → F ⟨p.proj, c • p.snd⟩ = c * F p) ∧
        ∀ p ∈ A, (fiberFundamentalTensor I F p.proj p.snd).toBilinForm.Nondegenerate) := by
  rfl

/-- Characterization of `IsManifoldFinslerMetric` in terms of conic subbundle, smoothness,
nonnegativity, positive `1`-homogeneity, and nondegenerate fiber fundamental tensor. -/
@[simp, grind =]
theorem isManifoldFinslerMetric_iff {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ} :
    IsManifoldFinslerMetric I A F ↔
      IsConicSubbundle I A ∧
        ContMDiffOn I.tangent 𝓘(ℝ) ∞ F A ∧
        (∀ p ∈ A, 0 ≤ F p) ∧
        (∀ p ∈ A, ∀ c : ℝ, 0 < c → F ⟨p.proj, c • p.snd⟩ = c * F p) ∧
        ∀ p ∈ A, (fiberFundamentalTensor I F p.proj p.snd).toBilinForm.Nondegenerate := by
  rfl

section MetricProperties

variable {I} {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ}

/-- The underlying conic subbundle of a manifold Finsler metric. -/
theorem IsManifoldFinslerMetric.isConicSubbundle (hF : IsManifoldFinslerMetric I A F) :
    IsConicSubbundle I A :=
  hF.1

/-- Smoothness of `F` on `A`. -/
theorem IsManifoldFinslerMetric.contMDiffOn (hF : IsManifoldFinslerMetric I A F) :
    ContMDiffOn I.tangent 𝓘(ℝ) ∞ F A :=
  hF.2.1

/-- Nonnegativity of `F` on `A`. -/
theorem IsManifoldFinslerMetric.nonneg (hF : IsManifoldFinslerMetric I A F)
    {p : TangentBundle I M} (hp : p ∈ A) : 0 ≤ F p :=
  hF.2.2.1 p hp

/-- Positive `1`-homogeneity of `F` on `A`. -/
theorem IsManifoldFinslerMetric.smul_pos (hF : IsManifoldFinslerMetric I A F)
    {p : TangentBundle I M} (hp : p ∈ A) {c : ℝ} (hc : 0 < c) :
    F ⟨p.proj, c • p.snd⟩ = c * F p :=
  hF.2.2.2.1 p hp c hc

/-- Nondegeneracy of the fiberwise fundamental tensor at every `p ∈ A`. -/
theorem IsManifoldFinslerMetric.nondegenerate (hF : IsManifoldFinslerMetric I A F)
    {p : TangentBundle I M} (hp : p ∈ A) :
    (fiberFundamentalTensor I F p.proj p.snd).toBilinForm.Nondegenerate :=
  hF.2.2.2.2 p hp

/-- Fiberwise positive `1`-homogeneity of `F(x, ·)` on `A_x`. -/
theorem IsManifoldFinslerMetric.isPosHomogeneousOn_fiber (hF : IsManifoldFinslerMetric I A F)
    (x : M) :
    LorentzFinsler.IsPosHomogeneousOn 1 {v : E | (⟨x, v⟩ : TangentBundle I M) ∈ A}
      (fun v : E ↦ F (TotalSpace.mk' E x v)) := by
  intro v hv c hc
  rw [Real.rpow_one, smul_eq_mul]
  exact hF.smul_pos (p := ⟨x, v⟩) hv hc

/-- Fiberwise smoothness of `F(x, ·)` on `A_x`. -/
theorem IsManifoldFinslerMetric.contDiffOn_fiber (hF : IsManifoldFinslerMetric I A F) (x : M) :
    ContDiffOn ℝ ∞ (fun v : E ↦ F (TotalSpace.mk' E x v))
      {v : E | (⟨x, v⟩ : TangentBundle I M) ∈ A} := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact hF.contMDiffOn.comp (contMDiff_totalSpaceMk_fiber I x).contMDiffOn fun _ hv ↦ hv

/-- Fiberwise smoothness of `½ F(x, ·)²` on `A_x`. -/
theorem IsManifoldFinslerMetric.contDiffOn_fiber_halfSq (hF : IsManifoldFinslerMetric I A F)
    (x : M) :
    ContDiffOn ℝ ∞ (halfSq (fun v : E ↦ F (TotalSpace.mk' E x v)))
      {v : E | (⟨x, v⟩ : TangentBundle I M) ∈ A} :=
  contDiffOn_halfSq (hF.contDiffOn_fiber x)

/-- Symmetry of the fiberwise fundamental tensor `g_{(x, y)}(u, v) = g_{(x, y)}(v, u)` on `A`. -/
theorem IsManifoldFinslerMetric.fiberFundamentalTensor_symm (hF : IsManifoldFinslerMetric I A F)
    {x : M} {y : TangentSpace I x} (hy : (⟨x, y⟩ : TangentBundle I M) ∈ A)
    (u v : TangentSpace I x) :
    fiberFundamentalTensor I F x y u v = fiberFundamentalTensor I F x y v u := by
  have hopen : IsOpen {w : E | (⟨x, w⟩ : TangentBundle I M) ∈ A} :=
    hF.isConicSubbundle.fiberOpen x
  have h2 : ContDiffAt ℝ 2 (halfSq (fun w : E ↦ F (TotalSpace.mk' E x w))) y :=
    ((hF.contDiffOn_fiber_halfSq x).contDiffAt (hopen.mem_nhds hy)).of_le (by simp)
  exact (fiberFundamentalTensor_apply I F x y u v).trans
    ((fundamentalTensor_symm h2 u v).trans (fiberFundamentalTensor_apply I F x y v u).symm)

/-- Euler contraction `g_{(x, y)}(y, u) = D_y(½ F(x, ·)²)(y)(u)` on `A`. -/
theorem IsManifoldFinslerMetric.fiberFundamentalTensor_apply_self_left
    (hF : IsManifoldFinslerMetric I A F) {x : M} {y : TangentSpace I x}
    (hy : (⟨x, y⟩ : TangentBundle I M) ∈ A) :
    fiberFundamentalTensor I F x y y = fiberHalfSqDeriv I F x y := by
  have hopen : IsOpen {w : E | (⟨x, w⟩ : TangentBundle I M) ∈ A} :=
    hF.isConicSubbundle.fiberOpen x
  ext u
  refine (fiberFundamentalTensor_apply I F x y y u).trans (Eq.trans ?_
    (fiberHalfSqDeriv_apply I F x y u).symm)
  exact DFunLike.congr_fun
    (LorentzFinsler.fundamentalTensor_apply_self_left hopen
      (hF.isConicSubbundle.isPosCone_fiber x)
      ((hF.contDiffOn_fiber_halfSq x).of_le (by simp))
      (isPosHomogeneousOn_halfSq (hF.isPosHomogeneousOn_fiber x)) hy) u

/-- **Euler Identity for the Fiberwise Fundamental Tensor**: `g_{(x, y)}(y, y) = F(x, y)²` for
every `(x, y) ∈ A`. -/
theorem IsManifoldFinslerMetric.fiberFundamentalTensor_apply_self_self
    (hF : IsManifoldFinslerMetric I A F) {x : M} {y : TangentSpace I x}
    (hy : (⟨x, y⟩ : TangentBundle I M) ∈ A) :
    fiberFundamentalTensor I F x y y y = F ⟨x, y⟩ ^ 2 := by
  have hopen : IsOpen {w : E | (⟨x, w⟩ : TangentBundle I M) ∈ A} :=
    hF.isConicSubbundle.fiberOpen x
  have h := LorentzFinsler.fundamentalTensor_apply_self_self hopen
    (hF.isConicSubbundle.isPosCone_fiber x)
    ((hF.contDiffOn_fiber_halfSq x).of_le (by simp))
    (isPosHomogeneousOn_halfSq (hF.isPosHomogeneousOn_fiber x)) hy
  exact (fiberFundamentalTensor_apply I F x y y y).trans
    (h.trans (two_mul_halfSq (fun w : E ↦ F (TotalSpace.mk' E x w)) y))

/-- On a manifold of positive dimension (`[Nontrivial E]`), a manifold Finsler metric is strictly
positive everywhere on its conic domain `A`. -/
theorem IsManifoldFinslerMetric.pos [Nontrivial E] (hF : IsManifoldFinslerMetric I A F)
    {p : TangentBundle I M} (hp : p ∈ A) : 0 < F p := by
  rcases lt_or_eq_of_le (hF.nonneg hp) with hpos | hzero
  · exact hpos
  · exfalso
    let x := p.proj
    let y : E := p.snd
    let f : E → ℝ := fun w ↦ F (TotalSpace.mk' E x w)
    have hopen : IsOpen {w : E | (⟨x, w⟩ : TangentBundle I M) ∈ A} :=
      hF.isConicSubbundle.fiberOpen x
    have hyA : y ∈ {w : E | (⟨x, w⟩ : TangentBundle I M) ∈ A} := hp
    have hf_smooth : ContDiffAt ℝ ∞ f y :=
      (hF.contDiffOn_fiber x).contDiffAt (hopen.mem_nhds hyA)
    have hf_y : f y = 0 := hzero.symm
    have hmin : IsLocalMin f y := by
      filter_upwards [hopen.mem_nhds hyA] with w hw
      rw [hf_y]
      exact hF.nonneg hw
    have hdf_y : fderiv ℝ f y = 0 := hmin.fderiv_eq_zero
    have hfd_eq : fderiv ℝ (halfSq f) =ᶠ[𝓝 y] fun w ↦ f w • fderiv ℝ f w := by
      obtain ⟨U, hU_sub, hU_open, hyU⟩ := mem_nhds_iff.mp (hopen.mem_nhds hyA)
      filter_upwards [hU_open.mem_nhds hyU] with w hwU
      have hfw : DifferentiableAt ℝ f w :=
        ((hF.contDiffOn_fiber x).contDiffAt (hopen.mem_nhds (hU_sub hwU))).differentiableAt
          (by simp)
      ext u
      have hsq :
          HasFDerivAt (halfSq f) ((1 / 2 : ℝ) • ((2 • f w ^ (2 - 1)) • fderiv ℝ f w)) w := by
        rw [halfSq_def]
        exact (hfw.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)
      rw [hsq.fderiv]
      simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
      ring
    have hhess_zero : fderiv ℝ (fderiv ℝ (halfSq f)) y = 0 := by
      have hd1 : HasFDerivAt f (0 : E →L[ℝ] ℝ) y := by
        rw [← hdf_y]
        exact (hf_smooth.differentiableAt (by simp)).hasFDerivAt
      have hd2 : DifferentiableAt ℝ (fderiv ℝ f) y :=
        (hf_smooth.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
      ext u v
      have hd_eval : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w v) y :=
        (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp y hd2
      have hmul : HasFDerivAt (fun w ↦ f w * fderiv ℝ f w v)
          (f y • fderiv ℝ (fun w ↦ fderiv ℝ f w v) y +
            fderiv ℝ f y v • (0 : E →L[ℝ] ℝ)) y :=
        hd1.mul hd_eval.hasFDerivAt
      have hmul_u := DFunLike.congr_fun hmul.fderiv u
      simp only [hf_y, hdf_y, zero_smul, zero_apply, add_zero] at hmul_u
      have hcongr : (fun w ↦ f w * fderiv ℝ f w v) =ᶠ[𝓝 y] fun w ↦ fderiv ℝ (halfSq f) w v := by
        filter_upwards [hfd_eq] with w hw
        rw [hw, smul_apply, smul_eq_mul]
      rw [hcongr.fderiv_eq] at hmul_u
      have hd_hs : DifferentiableAt ℝ (fderiv ℝ (halfSq f)) y :=
        ((contDiffAt_halfSq hf_smooth).fderiv_right (m := 1) (by simp)).differentiableAt
          one_ne_zero
      have hev2 : fderiv ℝ (fun w ↦ fderiv ℝ (halfSq f) w v) y u =
          fderiv ℝ (fderiv ℝ (halfSq f)) y u v :=
        DFunLike.congr_fun
          (((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y hd_hs.hasFDerivAt).fderiv) u
      exact hev2.symm.trans hmul_u
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    let u' : TangentSpace I p.proj := u
    have hu' : u' = 0 := (hF.nondegenerate hp).1 u' fun w ↦ by
      refine (ContinuousLinearMap.toBilinForm_apply _ u' w).trans ?_
      refine (fiberFundamentalTensor_apply I F p.proj p.snd u' w).trans ?_
      change fderiv ℝ (fderiv ℝ (halfSq f)) y u w = 0
      rw [hhess_zero]
      rfl
    exact hu hu'

/-- On a manifold of positive dimension (`[Nontrivial E]`), `A` excludes the zero section of
`TM`: every `p ∈ A` has `p.snd ≠ 0`. -/
theorem IsManifoldFinslerMetric.snd_ne_zero [Nontrivial E] (hF : IsManifoldFinslerMetric I A F)
    {p : TangentBundle I M} (hp : p ∈ A) : p.snd ≠ 0 := by
  intro h0
  have hp2 := hF.smul_pos hp (c := 2) two_pos
  have h2eq : (⟨p.proj, (2 : ℝ) • p.snd⟩ : TangentBundle I M) = p := by
    rcases p with ⟨x, v⟩
    dsimp only at h0 ⊢
    rw [h0, smul_zero]
  rw [h2eq] at hp2
  linarith [hF.pos hp]

end MetricProperties

end ConicAndMetric

/-! ### 2. Model-Space Geodesic Spray, Nonlinear Connection, and Finsler Curvature -/

section ModelSpray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hasFDerivAt_bilin_diag {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : E →L[ℝ] E →L[ℝ] V) (y : E) :
    HasFDerivAt (fun w : E ↦ B w w) (B y + B.flip y) y := by
  have h := B.hasFDerivAt.clm_apply (hasFDerivAt_id y)
  refine h.congr_fderiv ?_
  ext u
  simp [add_apply, ContinuousLinearMap.flip_apply]

private theorem hasFDerivAt_clm_eval {α : E → E →L[ℝ] ℝ} {g : E → E} {y : E}
    (hα : DifferentiableAt ℝ α y) (hg : DifferentiableAt ℝ g y) :
    HasFDerivAt (fun w : E ↦ α w (g w))
      ((ContinuousLinearMap.apply ℝ ℝ (g y)).comp (fderiv ℝ α y) +
        (α y).comp (fderiv ℝ g y)) y := by
  have h := hα.hasFDerivAt.clm_apply hg.hasFDerivAt
  refine h.congr_fderiv ?_
  ext u
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.apply_apply]
  abel

/-- Canonical geodesic spray `G(z, y)` of a velocity-dependent Lagrangian `½ F₀(z, y)²` on a model
vector space `E`, normalized so that geodesics satisfy `z'' + 2 G(z, z') = 0`. -/
def modelGeodesicSpray (F₀ : E → E → ℝ) (z y : E) : E :=
  (fundamentalTensor (F₀ z) y).inverse ((1 / 2 : ℝ) •
    (fderiv ℝ (fun z' ↦ fderiv ℝ (halfSq (F₀ z')) y) z y -
      fderiv ℝ (fun z' ↦ halfSq (F₀ z') y) z))

/-- Definitional expansion of `modelGeodesicSpray`. -/
theorem modelGeodesicSpray_def (F₀ : E → E → ℝ) (z y : E) :
    modelGeodesicSpray F₀ z y =
      (fundamentalTensor (F₀ z) y).inverse ((1 / 2 : ℝ) •
        (fderiv ℝ (fun z' ↦ fderiv ℝ (halfSq (F₀ z')) y) z y -
          fderiv ℝ (fun z' ↦ halfSq (F₀ z') y) z)) := by
  rfl

/-- Canonical Barthel/Berwald nonlinear connection `N(z, y) = D_y(G(z, ·))(y) : E →L[ℝ] E`. -/
def modelNonlinearConn (F₀ : E → E → ℝ) (z y : E) : E →L[ℝ] E :=
  fderiv ℝ (modelGeodesicSpray F₀ z) y

/-- Unapplied definitional equation for `modelNonlinearConn`. -/
theorem modelNonlinearConn_def (F₀ : E → E → ℝ) (z y : E) :
    modelNonlinearConn F₀ z y = fderiv ℝ (modelGeodesicSpray F₀ z) y := by
  rfl

/-- Pointwise evaluation formula `modelNonlinearConn F₀ z y u = D_y(G(z, ·))(y)(u)`. -/
@[simp, grind =]
theorem modelNonlinearConn_apply (F₀ : E → E → ℝ) (z y u : E) :
    modelNonlinearConn F₀ z y u = fderiv ℝ (modelGeodesicSpray F₀ z) y u := by
  rfl

/-- Horizontal derivative `δ_u Φ(z, y) = D_z Φ(·, y)(z)(u) - D_y Φ(z, ·)(y)(N(z, y) u)` of a
vector-valued field `Φ : E → E → V` with respect to the canonical nonlinear connection of `F₀`. -/
def modelHorizDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F₀ : E → E → ℝ) (z y : E) (Φ : E → E → V) : E →L[ℝ] V :=
  fderiv ℝ (fun z' ↦ Φ z' y) z - (fderiv ℝ (Φ z) y).comp (modelNonlinearConn F₀ z y)

/-- Unapplied definitional equation for `modelHorizDeriv`. -/
theorem modelHorizDeriv_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F₀ : E → E → ℝ) (z y : E) (Φ : E → E → V) :
    modelHorizDeriv F₀ z y Φ =
      fderiv ℝ (fun z' ↦ Φ z' y) z - (fderiv ℝ (Φ z) y).comp (modelNonlinearConn F₀ z y) := by
  rfl

/-- Pointwise evaluation formula for `modelHorizDeriv`. -/
@[simp, grind =]
theorem modelHorizDeriv_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F₀ : E → E → ℝ) (z y : E) (Φ : E → E → V) (u : E) :
    modelHorizDeriv F₀ z y Φ u =
      fderiv ℝ (fun z' ↦ Φ z' y) z u -
        fderiv ℝ (Φ z) y (modelNonlinearConn F₀ z y u) := by
  rfl

/-- Nonlinear curvature `R(z, y)(u, v) = δ_u N(v) - δ_v N(u)` of the canonical nonlinear
connection `N = modelNonlinearConn F₀` at `(z, y)`. -/
def modelNonlinearCurvature (F₀ : E → E → ℝ) (z y : E) : E →L[ℝ] E →L[ℝ] E :=
  modelHorizDeriv F₀ z y (modelNonlinearConn F₀) -
    (modelHorizDeriv F₀ z y (modelNonlinearConn F₀)).flip

/-- Unapplied definitional equation for `modelNonlinearCurvature`. -/
theorem modelNonlinearCurvature_def (F₀ : E → E → ℝ) (z y : E) :
    modelNonlinearCurvature F₀ z y =
      modelHorizDeriv F₀ z y (modelNonlinearConn F₀) -
        (modelHorizDeriv F₀ z y (modelNonlinearConn F₀)).flip := by
  rfl

/-- Pointwise evaluation formula for `modelNonlinearCurvature`. -/
@[simp, grind =]
theorem modelNonlinearCurvature_apply (F₀ : E → E → ℝ) (z y u v : E) :
    modelNonlinearCurvature F₀ z y u v =
      (fderiv ℝ (fun z' ↦ modelNonlinearConn F₀ z' y) z u v -
        fderiv ℝ (modelNonlinearConn F₀ z) y (modelNonlinearConn F₀ z y u) v) -
      (fderiv ℝ (fun z' ↦ modelNonlinearConn F₀ z' y) z v u -
        fderiv ℝ (modelNonlinearConn F₀ z) y (modelNonlinearConn F₀ z y v) u) := by
  rfl

/-- Skew-symmetry `R(z, y)(u, v) = -R(z, y)(v, u)` of `modelNonlinearCurvature`. -/
theorem modelNonlinearCurvature_antisymm (F₀ : E → E → ℝ) (z y u v : E) :
    modelNonlinearCurvature F₀ z y u v = -modelNonlinearCurvature F₀ z y v u := by
  simp only [modelNonlinearCurvature_apply]
  abel

/-- Vanishing of `modelNonlinearCurvature` on equal tangent vectors: `R(z, y)(u, u) = 0`. -/
theorem modelNonlinearCurvature_self (F₀ : E → E → ℝ) (z y u : E) :
    modelNonlinearCurvature F₀ z y u u = 0 := by
  simp only [modelNonlinearCurvature_apply, sub_self]

/-- Pointwise horizontal-derivative formula for `modelNonlinearCurvature` when `N` is
differentiable in position and velocity at `(z, y)`. -/
theorem modelNonlinearCurvature_apply_eq_horizDeriv {F₀ : E → E → ℝ} {z y : E}
    (hz : DifferentiableAt ℝ (fun z' ↦ modelNonlinearConn F₀ z' y) z)
    (hy : DifferentiableAt ℝ (modelNonlinearConn F₀ z) y) (u v : E) :
    modelNonlinearCurvature F₀ z y u v =
      (fderiv ℝ (fun z' ↦ modelNonlinearConn F₀ z' y v) z u -
        fderiv ℝ (fun y' ↦ modelNonlinearConn F₀ z y' v) y (modelNonlinearConn F₀ z y u)) -
      (fderiv ℝ (fun z' ↦ modelNonlinearConn F₀ z' y u) z v -
        fderiv ℝ (fun y' ↦ modelNonlinearConn F₀ z y' u) y (modelNonlinearConn F₀ z y v)) := by
  have hev_z (w a : E) :
      fderiv ℝ (fun z' ↦ modelNonlinearConn F₀ z' y w) z a =
        fderiv ℝ (fun z' ↦ modelNonlinearConn F₀ z' y) z a w :=
    DFunLike.congr_fun
      (((ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp z hz.hasFDerivAt).fderiv) a
  have hev_y (w a : E) :
      fderiv ℝ (fun y' ↦ modelNonlinearConn F₀ z y' w) y a =
        fderiv ℝ (modelNonlinearConn F₀ z) y a w :=
    DFunLike.congr_fun
      (((ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp y hy.hasFDerivAt).fderiv) a
  rw [hev_z v u, hev_y v (modelNonlinearConn F₀ z y u),
    hev_z u v, hev_y u (modelNonlinearConn F₀ z y v)]
  rfl

/-- When `modelNonlinearConn F₀` agrees near `(z, y)` with a linear connection `y' ↦ Γ z' y'`,
`modelNonlinearCurvature F₀ z y u v` coincides with the coordinate Riemann curvature
`dΓ_z(u)(y, v) - dΓ_z(v)(y, u) + Γ_z(Γ_z(y, v), u) - Γ_z(Γ_z(y, u), v)`. -/
theorem modelNonlinearCurvature_eq_of_eventually_linear {F₀ : E → E → ℝ}
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {z y : E}
    (hΓ : DifferentiableAt ℝ Γ z)
    (heq : (fun p : E × E ↦ modelNonlinearConn F₀ p.1 p.2) =ᶠ[𝓝 (z, y)]
      fun p ↦ Γ p.1 p.2)
    (u v : E) :
    modelNonlinearCurvature F₀ z y u v =
      fderiv ℝ Γ z u y v - fderiv ℝ Γ z v y u +
        Γ z (Γ z y v) u - Γ z (Γ z y u) v := by
  rcases mem_nhds_prod_iff.mp heq with ⟨U, hU, V, hV, hUV⟩
  have hz_eq : (fun z' ↦ modelNonlinearConn F₀ z' y) =ᶠ[𝓝 z] fun z' ↦ Γ z' y := by
    filter_upwards [hU] with z' hz'
    exact hUV (Set.mk_mem_prod hz' (mem_of_mem_nhds hV))
  have hy_eq : modelNonlinearConn F₀ z =ᶠ[𝓝 y] Γ z := by
    filter_upwards [hV] with y' hy'
    exact hUV (Set.mk_mem_prod (mem_of_mem_nhds hU) hy')
  have hz_fderiv (a : E) :
      fderiv ℝ (fun z' ↦ modelNonlinearConn F₀ z' y) z a = fderiv ℝ Γ z a y := by
    rw [hz_eq.fderiv_eq]
    exact DFunLike.congr_fun
      (((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) y).hasFDerivAt.comp z hΓ.hasFDerivAt).fderiv) a
  have hy_fderiv : fderiv ℝ (modelNonlinearConn F₀ z) y = Γ z := by
    rw [hy_eq.fderiv_eq]
    exact (Γ z).fderiv
  have hxy : modelNonlinearConn F₀ z y = Γ z y := hy_eq.self_of_nhds
  rw [modelNonlinearCurvature_apply, hz_fderiv u, hz_fderiv v, hy_fderiv, hxy]
  abel

/-- Model-space Finsler-Ricci scalar `Ric(z, y) = tr(u ↦ R(z, y)(u, y))` at `(z, y)`. -/
def modelFinslerRicciScalar (F₀ : E → E → ℝ) (z y : E) : ℝ :=
  LinearMap.trace ℝ E ((modelNonlinearCurvature F₀ z y).flip y).toLinearMap

/-- Definitional expansion of `modelFinslerRicciScalar`. -/
theorem modelFinslerRicciScalar_def (F₀ : E → E → ℝ) (z y : E) :
    modelFinslerRicciScalar F₀ z y =
      LinearMap.trace ℝ E ((modelNonlinearCurvature F₀ z y).flip y).toLinearMap := by
  rfl

private theorem fderiv_uncurry_fst {Φ : E × E → ℝ} {Ω : Set (E × E)} (hΩ : IsOpen Ω)
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) {z y : E} (hzy : (z, y) ∈ Ω) :
    fderiv ℝ (fun z' ↦ Φ (z', y)) z =
      (fderiv ℝ Φ (z, y)).comp (ContinuousLinearMap.inl ℝ E E) := by
  have hd : DifferentiableAt ℝ Φ (z, y) :=
    (hΦ.contDiffAt (hΩ.mem_nhds hzy)).differentiableAt (by simp)
  exact (hd.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk (hasFDerivAt_const y z))).fderiv

private theorem fderiv_uncurry_snd {Φ : E × E → ℝ} {Ω : Set (E × E)} (hΩ : IsOpen Ω)
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) {z y : E} (hzy : (z, y) ∈ Ω) :
    fderiv ℝ (fun y' ↦ Φ (z, y')) y =
      (fderiv ℝ Φ (z, y)).comp (ContinuousLinearMap.inr ℝ E E) := by
  have hd : DifferentiableAt ℝ Φ (z, y) :=
    (hΦ.contDiffAt (hΩ.mem_nhds hzy)).differentiableAt (by simp)
  exact (hd.hasFDerivAt.comp y ((hasFDerivAt_const z y).prodMk (hasFDerivAt_id y))).fderiv

private theorem mixed_fderiv_swap {Φ : E × E → ℝ} {Ω : Set (E × E)} (hΩ : IsOpen Ω)
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) {z y : E} (hzy : (z, y) ∈ Ω) (m w : E) :
    fderiv ℝ (fun z' ↦ fderiv ℝ (fun y' ↦ Φ (z', y')) y) z m w =
      fderiv ℝ (fun y' ↦ fderiv ℝ (fun z' ↦ Φ (z', y')) z m) y w := by
  rcases mem_nhds_prod_iff.mp (hΩ.mem_nhds hzy) with ⟨U, hU, V, hV, hUV⟩
  have hΦ_at : ContDiffAt ℝ ∞ Φ (z, y) := hΦ.contDiffAt (hΩ.mem_nhds hzy)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ Φ) (z, y) :=
    (hΦ_at.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hz_eq : (fun z' ↦ fderiv ℝ (fun y' ↦ Φ (z', y')) y) =ᶠ[𝓝 z]
      fun z' ↦ (fderiv ℝ Φ (z', y)).comp (ContinuousLinearMap.inr ℝ E E) := by
    filter_upwards [hU] with z' hz'
    exact fderiv_uncurry_snd hΩ hΦ (hUV (Set.mk_mem_prod hz' (mem_of_mem_nhds hV)))
  have hy_eq : (fun y' ↦ fderiv ℝ (fun z' ↦ Φ (z', y')) z m) =ᶠ[𝓝 y]
      fun y' ↦ fderiv ℝ Φ (z, y') (m, 0) := by
    filter_upwards [hV] with y' hy'
    rw [fderiv_uncurry_fst hΩ hΦ (hUV (Set.mk_mem_prod (mem_of_mem_nhds hU) hy'))]
    rfl
  let compInr : ((E × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inr ℝ E E)
  have hlhs : fderiv ℝ (fun z' ↦ fderiv ℝ (fun y' ↦ Φ (z', y')) y) z m w =
      fderiv ℝ (fderiv ℝ Φ) (z, y) (m, 0) (0, w) := by
    rw [hz_eq.fderiv_eq]
    have hc := (compInr.hasFDerivAt.comp z
      (hd2.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk (hasFDerivAt_const y z)))).fderiv
    exact DFunLike.congr_fun (DFunLike.congr_fun hc m) w
  have hrhs : fderiv ℝ (fun y' ↦ fderiv ℝ (fun z' ↦ Φ (z', y')) z m) y w =
      fderiv ℝ (fderiv ℝ Φ) (z, y) (0, w) (m, 0) := by
    rw [hy_eq.fderiv_eq]
    have hc := ((ContinuousLinearMap.apply ℝ ℝ ((m, (0 : E)) : E × E)).hasFDerivAt.comp y
      (hd2.hasFDerivAt.comp y ((hasFDerivAt_const z y).prodMk (hasFDerivAt_id y)))).fderiv
    exact DFunLike.congr_fun hc w
  rw [hlhs, hrhs]
  exact ((hΦ_at.of_le (m := 2) (by simp)).isSymmSndFDerivAt (by simp)).eq (m, 0) (0, w)

section FiniteDimModel

variable [FiniteDimensional ℝ E]

/-- Lowering the index of `modelGeodesicSpray` by a nondegenerate fundamental tensor recovers half
the Euler--Lagrange covector. -/
theorem apply_modelGeodesicSpray {F₀ : E → E → ℝ} {z y : E}
    (hnd : (fundamentalTensor (F₀ z) y).toBilinForm.Nondegenerate) (w : E) :
    fundamentalTensor (F₀ z) y (modelGeodesicSpray F₀ z y) w =
      (1 / 2 : ℝ) * (fderiv ℝ (fun z' ↦ fderiv ℝ (halfSq (F₀ z')) y) z y w -
        fderiv ℝ (fun z' ↦ halfSq (F₀ z') y) z w) := by
  rw [modelGeodesicSpray_def,
    (ContinuousLinearMap.isInvertible_of_separatingLeft hnd.1).self_apply_inverse]
  simp only [smul_apply, sub_apply, smul_eq_mul]

/-- **Pseudo-Riemannian Specialization of `modelGeodesicSpray`**: if `½ F₀(z', y')²` agrees near
`(z, y)` with `(c / 2) G(z')(y', y')` for a nonzero constant `c` (e.g. `c = 1` on a spacelike or
Riemannian cone, `c = -1` on a timelike cone) and a differentiable symmetric nondegenerate metric
`G`, then `modelGeodesicSpray F₀ z y = (1 / 2) • christoffelSecondKind G z y y`. -/
theorem modelGeodesicSpray_of_halfSq_bilin {F₀ : E → E → ℝ}
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {c : ℝ} (hc : c ≠ 0) {z y : E}
    (hG_diff : DifferentiableAt ℝ G z)
    (hsymm : ∀ᶠ z' in 𝓝 z, (G z').toBilinForm.IsSymm)
    (hnd : (G z).toBilinForm.Nondegenerate)
    (heq : (fun p : E × E ↦ halfSq (F₀ p.1) p.2) =ᶠ[𝓝 (z, y)]
      fun p ↦ (c / 2) * G p.1 p.2 p.2) :
    modelGeodesicSpray F₀ z y =
      (1 / 2 : ℝ) • TauCeti.Manifold.christoffelSecondKind G z y y := by
  rcases mem_nhds_prod_iff.mp heq with ⟨U₁, hU₁, V, hV, hUV⟩
  obtain ⟨U, hU_sub, hU_open, hzU⟩ := mem_nhds_iff.mp (Filter.inter_mem hU₁ hsymm)
  obtain ⟨W, hW_sub, hW_open, hyW⟩ := mem_nhds_iff.mp hV
  have hvel_deriv : ∀ z' ∈ U, ∀ y' ∈ W,
      fderiv ℝ (halfSq (F₀ z')) y' = c • G z' y' := by
    intro z' hz' y' hy'
    have hloc : halfSq (F₀ z') =ᶠ[𝓝 y'] fun w ↦ (c / 2) * G z' w w := by
      filter_upwards [hW_open.mem_nhds hy'] with w hw
      exact hUV (Set.mk_mem_prod (hU_sub hz').1 (hW_sub hw))
    rw [hloc.fderiv_eq]
    ext u
    have hmul := ((hasFDerivAt_bilin_diag (G z') y').const_mul (c / 2)).fderiv
    rw [DFunLike.congr_fun hmul u]
    simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    have hsymm_z' : G z' u y' = G z' y' u := (hU_sub hz').2.eq u y'
    rw [hsymm_z']
    ring
  have hft : fundamentalTensor (F₀ z) y = c • G z := by
    rw [FinslerGeometry.fundamentalTensor_def, LorentzFinsler.fundamentalTensor_def]
    have hloc : fderiv ℝ (halfSq (F₀ z)) =ᶠ[𝓝 y] fun y' ↦ c • G z y' := by
      filter_upwards [hW_open.mem_nhds hyW] with y' hy'
      exact hvel_deriv z hzU y' hy'
    rw [hloc.fderiv_eq]
    exact ((G z).hasFDerivAt.const_smul c).fderiv
  have hft_nd : (fundamentalTensor (F₀ z) y).toBilinForm.Nondegenerate := by
    rw [hft]
    refine ⟨fun u hu ↦ hnd.1 u fun w ↦ ?_, fun v hv ↦ hnd.2 v fun u ↦ ?_⟩
    · exact (mul_eq_zero.mp (hu w)).resolve_left hc
    · exact (mul_eq_zero.mp (hv u)).resolve_left hc
  have hz_vel : (fun z' ↦ fderiv ℝ (halfSq (F₀ z')) y) =ᶠ[𝓝 z] fun z' ↦ c • G z' y := by
    filter_upwards [hU_open.mem_nhds hzU] with z' hz'
    exact hvel_deriv z' hz' y hyW
  have hz_pos : (fun z' ↦ halfSq (F₀ z') y) =ᶠ[𝓝 z] fun z' ↦ (c / 2) * G z' y y := by
    filter_upwards [hU_open.mem_nhds hzU] with z' hz'
    exact hUV (Set.mk_mem_prod (hU_sub hz').1 (hW_sub hyW))
  refine sub_eq_zero.mp (hnd.1 _ fun w ↦ ?_)
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply, sub_eq_zero]
  have hlhs := apply_modelGeodesicSpray hft_nd w
  rw [hft, smul_apply, smul_apply, smul_eq_mul] at hlhs
  have hd1 : fderiv ℝ (fun z' ↦ fderiv ℝ (halfSq (F₀ z')) y) z y w =
      c * fderiv ℝ G z y y w := by
    rw [hz_vel.fderiv_eq]
    have hgy : HasFDerivAt (fun z' ↦ G z' y)
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) y).comp (fderiv ℝ G z)) z :=
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) y).hasFDerivAt.comp z hG_diff.hasFDerivAt
    have hcgy : HasFDerivAt (fun z' ↦ c • G z' y)
        (c • ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) y).comp (fderiv ℝ G z))) z :=
      hgy.const_smul c
    simpa only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      smul_eq_mul] using DFunLike.congr_fun (DFunLike.congr_fun hcgy.fderiv y) w
  have hd2 : fderiv ℝ (fun z' ↦ halfSq (F₀ z') y) z w =
      (c / 2) * fderiv ℝ G z w y y := by
    rw [hz_pos.fderiv_eq]
    have hgyy : HasFDerivAt (fun z' ↦ G z' y y)
        ((ContinuousLinearMap.apply ℝ ℝ y).comp
          ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) y).comp (fderiv ℝ G z))) z :=
      (ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp z
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) y).hasFDerivAt.comp z hG_diff.hasFDerivAt)
    have hcgyy := (hgyy.const_mul (c / 2)).fderiv
    simpa only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      smul_eq_mul] using DFunLike.congr_fun hcgyy w
  rw [hd1, hd2] at hlhs
  rw [map_smul, smul_apply, smul_eq_mul, TauCeti.Manifold.apply_christoffelSecondKind hnd,
    TauCeti.Manifold.christoffelFirstKind_apply]
  apply mul_left_cancel₀ hc
  linarith

/-- **Pseudo-Riemannian Specialization of `modelNonlinearConn`**: under the hypotheses of
`modelGeodesicSpray_of_halfSq_bilin` on an open neighborhood of `y`, the canonical nonlinear
connection satisfies `modelNonlinearConn F₀ z y u = christoffelSecondKind G z u y`. -/
theorem modelNonlinearConn_of_halfSq_bilin {F₀ : E → E → ℝ}
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {c : ℝ} (hc : c ≠ 0) {z y : E}
    (hG_diff : DifferentiableAt ℝ G z)
    (hsymm : ∀ᶠ z' in 𝓝 z, (G z').toBilinForm.IsSymm)
    (hnd : (G z).toBilinForm.Nondegenerate) {V : Set E} (hV : IsOpen V) (hyV : y ∈ V)
    (heq : ∀ y' ∈ V, (fun p : E × E ↦ halfSq (F₀ p.1) p.2) =ᶠ[𝓝 (z, y')]
      fun p ↦ (c / 2) * G p.1 p.2 p.2)
    (u : E) :
    modelNonlinearConn F₀ z y u =
      TauCeti.Manifold.christoffelSecondKind G z u y := by
  have hloc : modelGeodesicSpray F₀ z =ᶠ[𝓝 y]
      fun y' ↦ (1 / 2 : ℝ) • TauCeti.Manifold.christoffelSecondKind G z y' y' := by
    filter_upwards [hV.mem_nhds hyV] with y' hy'
    exact modelGeodesicSpray_of_halfSq_bilin hc hG_diff hsymm hnd (heq y' hy')
  rw [modelNonlinearConn_apply, hloc.fderiv_eq]
  let Γ := TauCeti.Manifold.christoffelSecondKind G z
  have hsmul := ((hasFDerivAt_bilin_diag Γ y).const_smul (1 / 2 : ℝ)).fderiv
  change fderiv ℝ ((1 / 2 : ℝ) • fun w ↦ Γ w w) y u = Γ u y
  rw [hsmul]
  simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply]
  have hcomm : Γ y u = Γ u y := TauCeti.Manifold.christoffelSecondKind_comm hsymm y u
  rw [hcomm, ← two_smul ℝ (Γ u y), smul_smul]
  norm_num

/-! #### Model-Space Horizontal Constancy Equivalence -/

private theorem contDiffOn_modelGeodesicSpray_uncurry {F₀ : E → E → ℝ} {Ω : Set (E × E)}
    (hΩ : IsOpen Ω)
    (hE : ContDiffOn ℝ ∞ (fun p : E × E ↦ halfSq (F₀ p.1) p.2) Ω)
    (hnd : ∀ p ∈ Ω, (fundamentalTensor (F₀ p.1) p.2).toBilinForm.Nondegenerate) :
    ContDiffOn ℝ ∞ (fun p : E × E ↦ modelGeodesicSpray F₀ p.1 p.2) Ω := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let Φ : E × E → ℝ := fun p ↦ halfSq (F₀ p.1) p.2
  intro p₀ hp₀
  apply ContDiffAt.contDiffWithinAt
  have hd1 : ContDiffOn ℝ ∞ (fderiv ℝ Φ) Ω := hE.fderiv_of_isOpen hΩ (by simp)
  have hd2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ Φ)) Ω := hd1.fderiv_of_isOpen hΩ (by simp)
  have hd1_at : ContDiffAt ℝ ∞ (fderiv ℝ Φ) p₀ := hd1.contDiffAt (hΩ.mem_nhds hp₀)
  have hd2_at : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ Φ)) p₀ := hd2.contDiffAt (hΩ.mem_nhds hp₀)
  let inl := ContinuousLinearMap.inl ℝ E E
  let inr := ContinuousLinearMap.inr ℝ E E
  let compInl : ((E × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip inl
  let compInr : ((E × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip inr
  let compInr2 : ((E × E) →L[ℝ] (E × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ E (E × E) (E →L[ℝ] ℝ)).flip inr).comp
      ((ContinuousLinearMap.compL ℝ (E × E) ((E × E) →L[ℝ] ℝ) (E →L[ℝ] ℝ)) compInr)
  have hg_eq : (fun p : E × E ↦ fundamentalTensor (F₀ p.1) p.2) =ᶠ[𝓝 p₀]
      fun p ↦ compInr2 (fderiv ℝ (fderiv ℝ Φ) p) := by
    filter_upwards [hΩ.mem_nhds hp₀] with p hp
    rcases mem_nhds_prod_iff.mp (hΩ.mem_nhds hp) with ⟨U, hU, V, hV, hUV⟩
    have hloc : (fun y' ↦ fderiv ℝ (halfSq (F₀ p.1)) y') =ᶠ[𝓝 p.2]
        fun y' ↦ compInr (fderiv ℝ Φ (p.1, y')) := by
      filter_upwards [hV] with y' hy'
      exact fderiv_uncurry_snd hΩ hE (hUV (Set.mk_mem_prod (mem_of_mem_nhds hU) hy'))
    rw [FinslerGeometry.fundamentalTensor_def, LorentzFinsler.fundamentalTensor_def,
      hloc.fderiv_eq]
    have hd2_p : DifferentiableAt ℝ (fderiv ℝ Φ) p :=
      (hd1.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
    have hc := (compInr.hasFDerivAt.comp p.2
      (hd2_p.hasFDerivAt.comp p.2
        ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)))).fderiv
    ext u v
    exact DFunLike.congr_fun (DFunLike.congr_fun hc u) v
  have hg_at : ContDiffAt ℝ ∞ (fun p : E × E ↦ fundamentalTensor (F₀ p.1) p.2) p₀ :=
    (compInr2.contDiff.contDiffAt.comp p₀ hd2_at).congr_of_eventuallyEq hg_eq
  have hj : (fundamentalTensor (F₀ p₀.1) p₀.2).IsInvertible :=
    ContinuousLinearMap.isInvertible_of_separatingLeft (hnd p₀ hp₀).1
  have hinv_map : ContDiffAt ℝ ∞
      (ContinuousLinearMap.inverse : (E →L[ℝ] E →L[ℝ] ℝ) → (E →L[ℝ] ℝ) →L[ℝ] E)
      (fundamentalTensor (F₀ p₀.1) p₀.2) :=
    hj.contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞)
  have hinv_at : ContDiffAt ℝ ∞
      (fun p : E × E ↦ (fundamentalTensor (F₀ p.1) p.2).inverse) p₀ :=
    ContDiffAt.comp (f := fun p : E × E ↦ fundamentalTensor (F₀ p.1) p.2)
      (g := ContinuousLinearMap.inverse) p₀ hinv_map hg_at
  have hrhs_eq : (fun p : E × E ↦ (1 / 2 : ℝ) •
      (fderiv ℝ (fun z' ↦ fderiv ℝ (halfSq (F₀ z')) p.2) p.1 p.2 -
        fderiv ℝ (fun z' ↦ halfSq (F₀ z') p.2) p.1)) =ᶠ[𝓝 p₀]
      fun p ↦ (1 / 2 : ℝ) •
        (compInr (fderiv ℝ (fderiv ℝ Φ) p (inl p.2)) - compInl (fderiv ℝ Φ p)) := by
    filter_upwards [hΩ.mem_nhds hp₀] with p hp
    rcases mem_nhds_prod_iff.mp (hΩ.mem_nhds hp) with ⟨U, hU, V, hV, hUV⟩
    have hz_eq : (fun z' ↦ fderiv ℝ (halfSq (F₀ z')) p.2) =ᶠ[𝓝 p.1]
        fun z' ↦ compInr (fderiv ℝ Φ (z', p.2)) := by
      filter_upwards [hU] with z' hz'
      exact fderiv_uncurry_snd hΩ hE (hUV (Set.mk_mem_prod hz' (mem_of_mem_nhds hV)))
    have hd2_p : DifferentiableAt ℝ (fderiv ℝ Φ) p :=
      (hd1.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
    have hc := (compInr.hasFDerivAt.comp p.1
      (hd2_p.hasFDerivAt.comp p.1
        ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)))).fderiv
    ext w
    rw [hz_eq.fderiv_eq, fderiv_uncurry_fst hΩ hE hp]
    simp only [smul_apply, sub_apply]
    congr 2
    exact DFunLike.congr_fun (DFunLike.congr_fun hc p.2) w
  have hinl_snd : ContDiffAt ℝ ∞ (fun p : E × E ↦ inl p.2) p₀ :=
    inl.contDiff.contDiffAt.comp p₀ contDiffAt_snd
  have hrhs_at : ContDiffAt ℝ ∞ (fun p : E × E ↦ (1 / 2 : ℝ) •
      (fderiv ℝ (fun z' ↦ fderiv ℝ (halfSq (F₀ z')) p.2) p.1 p.2 -
        fderiv ℝ (fun z' ↦ halfSq (F₀ z') p.2) p.1)) p₀ :=
    (((compInr.contDiff.contDiffAt.comp p₀ (hd2_at.clm_apply hinl_snd)).sub
      (compInl.contDiff.contDiffAt.comp p₀ hd1_at)).const_smul
        (1 / 2 : ℝ)).congr_of_eventuallyEq hrhs_eq
  exact hinv_at.clm_apply hrhs_at

/-- **Model-Space Forward Horizontal Constancy**: for any smooth positively `2`-homogeneous
Finsler energy `E_half(z, y) = ½ F₀(z, y)²` with nondegenerate fundamental tensor on an open
conic set `Ω ⊆ E × E`, its canonical nonlinear connection satisfies
`D_z(E_half · y)(z)(u) = D_y(E_half z)(y)(N(z, y) u)`. -/
theorem fderiv_halfSq_pos_eq_vel_modelNonlinearConn {F₀ : E → E → ℝ} {Ω : Set (E × E)}
    (hΩ : IsOpen Ω)
    (hcone : ∀ z, LorentzFinsler.IsPosCone {y : E | (z, y) ∈ Ω})
    (hE : ContDiffOn ℝ ∞ (fun p : E × E ↦ halfSq (F₀ p.1) p.2) Ω)
    (hhom : ∀ z, LorentzFinsler.IsPosHomogeneousOn 2 {y : E | (z, y) ∈ Ω} (halfSq (F₀ z)))
    (hnd : ∀ p ∈ Ω, (fundamentalTensor (F₀ p.1) p.2).toBilinForm.Nondegenerate)
    {z y : E} (hzy : (z, y) ∈ Ω) (u : E) :
    fderiv ℝ (fun z' ↦ halfSq (F₀ z') y) z u =
      fderiv ℝ (halfSq (F₀ z)) y (modelNonlinearConn F₀ z y u) := by
  let Φ : E × E → ℝ := fun p ↦ halfSq (F₀ p.1) p.2
  have hC_open (z' : E) : IsOpen {y' : E | (z', y') ∈ Ω} :=
    hΩ.preimage (continuous_const.prodMk continuous_id)
  have hE_z (z' : E) : ContDiffOn ℝ ∞ (halfSq (F₀ z')) {y' : E | (z', y') ∈ Ω} :=
    hE.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy' ↦ hy'
  have henergy : ∀ y', (z, y') ∈ Ω →
      2 * fderiv ℝ (halfSq (F₀ z)) y' (modelGeodesicSpray F₀ z y') =
        fderiv ℝ (fun z' ↦ halfSq (F₀ z') y') z y' := by
    intro y' hy'
    have hself := LorentzFinsler.fundamentalTensor_apply_self_left (hC_open z) (hcone z)
      ((hE_z z).of_le (by simp)) (hhom z) hy'
    have hsymm := LorentzFinsler.fundamentalTensor_symm_on (hC_open z)
      ((hE_z z).of_le (by simp)) hy' (modelGeodesicSpray F₀ z y') y'
    have hlhs : 2 * fderiv ℝ (halfSq (F₀ z)) y' (modelGeodesicSpray F₀ z y') =
        2 * fundamentalTensor (F₀ z) y' (modelGeodesicSpray F₀ z y') y' := by
      rw [FinslerGeometry.fundamentalTensor_def, hsymm, hself]
    rw [hlhs, apply_modelGeodesicSpray (hnd (z, y') hy') y']
    rcases mem_nhds_prod_iff.mp (hΩ.mem_nhds hy') with ⟨U, hU, _, hV, hUV⟩
    have heuler_z : (fun z' ↦ fderiv ℝ (halfSq (F₀ z')) y' y') =ᶠ[𝓝 z]
        fun z' ↦ 2 * halfSq (F₀ z') y' := by
      filter_upwards [hU] with z' hz'
      have hz'y' : y' ∈ {w : E | (z', w) ∈ Ω} := hUV (Set.mk_mem_prod hz' (mem_of_mem_nhds hV))
      exact (hhom z').fderiv_apply_self_real hz'y'
        (((hE_z z').contDiffAt ((hC_open z').mem_nhds hz'y')).differentiableAt (by simp))
    have hd_vel : DifferentiableAt ℝ (fun z' ↦ fderiv ℝ (halfSq (F₀ z')) y') z := by
      have hz_eq : (fun z' ↦ fderiv ℝ (halfSq (F₀ z')) y') =ᶠ[𝓝 z]
          fun z' ↦ (fderiv ℝ Φ (z', y')).comp (ContinuousLinearMap.inr ℝ E E) := by
        filter_upwards [hU] with z' hz'
        exact fderiv_uncurry_snd hΩ hE (hUV (Set.mk_mem_prod hz' (mem_of_mem_nhds hV)))
      have hd2 : DifferentiableAt ℝ (fderiv ℝ Φ) (z, y') :=
        ((hE.contDiffAt (hΩ.mem_nhds hy')).fderiv_right (m := 1) (by simp)).differentiableAt
          one_ne_zero
      let compInr : ((E × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
        (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inr ℝ E E)
      exact (compInr.differentiableAt.comp z
        (hd2.comp z
          (differentiableAt_id.prodMk (differentiableAt_const y')))).congr_of_eventuallyEq
        hz_eq
    have hev : fderiv ℝ (fun z' ↦ fderiv ℝ (halfSq (F₀ z')) y' y') z y' =
        fderiv ℝ (fun z' ↦ fderiv ℝ (halfSq (F₀ z')) y') z y' y' :=
      DFunLike.congr_fun
        (((ContinuousLinearMap.apply ℝ ℝ y').hasFDerivAt.comp z hd_vel.hasFDerivAt).fderiv) y'
    have hd_Φ : DifferentiableAt ℝ Φ (z, y') :=
      (hE.contDiffAt (hΩ.mem_nhds hy')).differentiableAt (by simp)
    have hd_pos : DifferentiableAt ℝ (fun z' ↦ halfSq (F₀ z') y') z :=
      DifferentiableAt.comp (g := Φ) (f := fun z' : E ↦ (z', y')) z hd_Φ
        (differentiableAt_id.prodMk (differentiableAt_const y'))
    have h2pos : fderiv ℝ (fun z' ↦ 2 * halfSq (F₀ z') y') z y' =
        2 * fderiv ℝ (fun z' ↦ halfSq (F₀ z') y') z y' := by
      have hc := (hd_pos.hasFDerivAt.const_mul 2).fderiv
      simpa only [smul_apply, smul_eq_mul] using DFunLike.congr_fun hc y'
    rw [heuler_z.fderiv_eq, h2pos] at hev
    linarith
  have hG_smooth : ContDiffOn ℝ ∞ (modelGeodesicSpray F₀ z) {y' : E | (z, y') ∈ Ω} :=
    (contDiffOn_modelGeodesicSpray_uncurry hΩ hE hnd).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy' ↦ hy'
  have hG_diff : DifferentiableAt ℝ (modelGeodesicSpray F₀ z) y :=
    (hG_smooth.contDiffAt ((hC_open z).mem_nhds hzy)).differentiableAt (by simp)
  have hvel_diff : DifferentiableAt ℝ (fderiv ℝ (halfSq (F₀ z))) y :=
    (((hE_z z).contDiffAt ((hC_open z).mem_nhds hzy)).fderiv_right (m := 1)
      (by simp)).differentiableAt one_ne_zero
  have hlhs_deriv : fderiv ℝ
      (fun y' ↦ 2 * fderiv ℝ (halfSq (F₀ z)) y' (modelGeodesicSpray F₀ z y')) y u =
      2 * fundamentalTensor (F₀ z) y (modelGeodesicSpray F₀ z y) u +
        2 * fderiv ℝ (halfSq (F₀ z)) y (modelNonlinearConn F₀ z y u) := by
    have hmul := ((hasFDerivAt_clm_eval hvel_diff hG_diff).const_mul 2).fderiv
    have hu := DFunLike.congr_fun hmul u
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul] at hu
    have hsymm := LorentzFinsler.fundamentalTensor_symm_on (hC_open z)
      ((hE_z z).of_le (by simp)) hzy u (modelGeodesicSpray F₀ z y)
    rw [LorentzFinsler.fundamentalTensor_apply] at hsymm
    rw [FinslerGeometry.fundamentalTensor_apply, ← LorentzFinsler.fundamentalTensor_apply,
      ← hsymm, modelNonlinearConn_apply]
    linarith
  have hrhs_deriv : fderiv ℝ (fun y' ↦ fderiv ℝ (fun z' ↦ halfSq (F₀ z') y') z y') y u =
      fderiv ℝ (fun z' ↦ fderiv ℝ (halfSq (F₀ z')) y) z y u +
        fderiv ℝ (fun z' ↦ halfSq (F₀ z') y) z u := by
    have hpos_eq : (fun y' ↦ fderiv ℝ (fun z' ↦ halfSq (F₀ z') y') z) =ᶠ[𝓝 y]
        fun y' ↦ (fderiv ℝ Φ (z, y')).comp (ContinuousLinearMap.inl ℝ E E) := by
      filter_upwards [(hC_open z).mem_nhds hzy] with y' hy'
      exact fderiv_uncurry_fst hΩ hE hy'
    let compInl : ((E × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inl ℝ E E)
    have hd_pos_y : DifferentiableAt ℝ (fun y' ↦ fderiv ℝ (fun z' ↦ halfSq (F₀ z') y') z) y := by
      have hd2 : DifferentiableAt ℝ (fderiv ℝ Φ) (z, y) :=
        ((hE.contDiffAt (hΩ.mem_nhds hzy)).fderiv_right (m := 1) (by simp)).differentiableAt
          one_ne_zero
      exact (compInl.differentiableAt.comp y
        (hd2.comp y
          ((differentiableAt_const z).prodMk differentiableAt_id))).congr_of_eventuallyEq
        hpos_eq
    have hpair := DFunLike.congr_fun
      (hasFDerivAt_clm_eval hd_pos_y (hasFDerivAt_id y).differentiableAt).fderiv u
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, (hasFDerivAt_id y).fderiv] at hpair
    change fderiv ℝ (fun w ↦ fderiv ℝ (fun z' ↦ halfSq (F₀ z') w) z w) y u =
      fderiv ℝ (fun y' ↦ fderiv ℝ (fun z' ↦ halfSq (F₀ z') y') z) y u y +
        fderiv ℝ (fun z' ↦ halfSq (F₀ z') y) z u at hpair
    have hev : fderiv ℝ (fun y' ↦ fderiv ℝ (fun z' ↦ halfSq (F₀ z') y') z) y u y =
        fderiv ℝ (fun y' ↦ fderiv ℝ (fun z' ↦ halfSq (F₀ z') y') z y) y u :=
      (DFunLike.congr_fun
        (((ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp y
          hd_pos_y.hasFDerivAt).fderiv) u).symm
    rw [hpair, hev, ← mixed_fderiv_swap hΩ hE hzy y u]
  have heq_nhds : (fun y' ↦ 2 * fderiv ℝ (halfSq (F₀ z)) y' (modelGeodesicSpray F₀ z y')) =ᶠ[𝓝 y]
      fun y' ↦ fderiv ℝ (fun z' ↦ halfSq (F₀ z') y') z y' := by
    filter_upwards [(hC_open z).mem_nhds hzy] with y' hy'
    exact henergy y' hy'
  rw [heq_nhds.fderiv_eq, hrhs_deriv] at hlhs_deriv
  have hspray := apply_modelGeodesicSpray (hnd (z, y) hzy) u
  linarith

/-- **Model-Space Converse Horizontal Constancy (Geodesic Spray)**: if a symmetric bilinear map
`Γ₀ : E →L[ℝ] E →L[ℝ] E` satisfies `D_z(E_half · y')(z)(u) = D_y(E_half z)(y')(Γ₀ y' u)` on an
open neighborhood of `y` in `Ω_z`, then `modelGeodesicSpray F₀ z y = (1 / 2) • Γ₀ y y`. -/
theorem modelGeodesicSpray_eq_of_symmetric_horiz_const {F₀ : E → E → ℝ} {Ω : Set (E × E)}
    (hΩ : IsOpen Ω)
    (hE : ContDiffOn ℝ ∞ (fun p : E × E ↦ halfSq (F₀ p.1) p.2) Ω)
    (hnd : ∀ p ∈ Ω, (fundamentalTensor (F₀ p.1) p.2).toBilinForm.Nondegenerate)
    {z y : E} (hzy : (z, y) ∈ Ω)
    {Γ₀ : E →L[ℝ] E →L[ℝ] E} (hΓ_symm : ∀ u v, Γ₀ u v = Γ₀ v u)
    (hconst : ∀ y', (z, y') ∈ Ω → ∀ u : E,
      fderiv ℝ (fun z' ↦ halfSq (F₀ z') y') z u =
        fderiv ℝ (halfSq (F₀ z)) y' (Γ₀ y' u)) :
    modelGeodesicSpray F₀ z y = (1 / 2 : ℝ) • Γ₀ y y := by
  have hC_open : IsOpen {y' : E | (z, y') ∈ Ω} :=
    hΩ.preimage (continuous_const.prodMk continuous_id)
  have hE_z : ContDiffOn ℝ ∞ (halfSq (F₀ z)) {y' : E | (z, y') ∈ Ω} :=
    hE.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy' ↦ hy'
  refine sub_eq_zero.mp ((hnd (z, y) hzy).1 _ fun w ↦ ?_)
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply, sub_eq_zero]
  have heq_y : (fun y' ↦ fderiv ℝ (fun z' ↦ halfSq (F₀ z') y') z y) =ᶠ[𝓝 y]
      fun y' ↦ fderiv ℝ (halfSq (F₀ z)) y' (Γ₀ y' y) := by
    filter_upwards [hC_open.mem_nhds hzy] with y' hy'
    exact hconst y' hy' y
  have hvel_diff : DifferentiableAt ℝ (fderiv ℝ (halfSq (F₀ z))) y :=
    ((hE_z.contDiffAt (hC_open.mem_nhds hzy)).fderiv_right (m := 1) (by simp)).differentiableAt
      one_ne_zero
  let L_y : E →L[ℝ] E := Γ₀.flip y
  have hrhs_w : fderiv ℝ (fun y' ↦ fderiv ℝ (halfSq (F₀ z)) y' (Γ₀ y' y)) y w =
      fundamentalTensor (F₀ z) y w (Γ₀ y y) + fderiv ℝ (halfSq (F₀ z)) y (Γ₀ w y) := by
    have hpair := DFunLike.congr_fun
      (hasFDerivAt_clm_eval hvel_diff L_y.differentiableAt).fderiv w
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, L_y.fderiv] at hpair
    exact hpair
  have hlhs_w : fderiv ℝ (fun y' ↦ fderiv ℝ (fun z' ↦ halfSq (F₀ z') y') z y) y w =
      fderiv ℝ (fun z' ↦ fderiv ℝ (halfSq (F₀ z')) y) z y w :=
    (mixed_fderiv_swap hΩ hE hzy y w).symm
  have hdiff_eq :
      fderiv ℝ (fun y' ↦ fderiv ℝ (fun z' ↦ halfSq (F₀ z') y') z y) y w =
        fderiv ℝ (fun y' ↦ fderiv ℝ (halfSq (F₀ z)) y' (Γ₀ y' y)) y w :=
    DFunLike.congr_fun heq_y.fderiv_eq w
  rw [hlhs_w, hrhs_w, hΓ_symm w y, ← hconst y hzy w] at hdiff_eq
  have hsymm : fundamentalTensor (F₀ z) y w (Γ₀ y y) = fundamentalTensor (F₀ z) y (Γ₀ y y) w :=
    LorentzFinsler.fundamentalTensor_symm_on hC_open (hE_z.of_le (by simp)) hzy w (Γ₀ y y)
  rw [apply_modelGeodesicSpray (hnd (z, y) hzy) w, map_smul, smul_apply, smul_eq_mul, ← hsymm]
  linarith

/-- **Model-Space Converse Horizontal Constancy (Nonlinear Connection)**: under the hypotheses of
`modelGeodesicSpray_eq_of_symmetric_horiz_const`, `modelNonlinearConn F₀ z y u = Γ₀ y u`. -/
theorem modelNonlinearConn_eq_of_symmetric_horiz_const {F₀ : E → E → ℝ} {Ω : Set (E × E)}
    (hΩ : IsOpen Ω)
    (hE : ContDiffOn ℝ ∞ (fun p : E × E ↦ halfSq (F₀ p.1) p.2) Ω)
    (hnd : ∀ p ∈ Ω, (fundamentalTensor (F₀ p.1) p.2).toBilinForm.Nondegenerate)
    {z y : E} (hzy : (z, y) ∈ Ω)
    {Γ₀ : E →L[ℝ] E →L[ℝ] E} (hΓ_symm : ∀ u v, Γ₀ u v = Γ₀ v u)
    (hconst : ∀ y', (z, y') ∈ Ω → ∀ u : E,
      fderiv ℝ (fun z' ↦ halfSq (F₀ z') y') z u =
        fderiv ℝ (halfSq (F₀ z)) y' (Γ₀ y' u))
    (u : E) :
    modelNonlinearConn F₀ z y u = Γ₀ y u := by
  have hC_open : IsOpen {y' : E | (z, y') ∈ Ω} :=
    hΩ.preimage (continuous_const.prodMk continuous_id)
  have hloc : modelGeodesicSpray F₀ z =ᶠ[𝓝 y] fun y' ↦ (1 / 2 : ℝ) • Γ₀ y' y' := by
    filter_upwards [hC_open.mem_nhds hzy] with y' hy'
    exact modelGeodesicSpray_eq_of_symmetric_horiz_const hΩ hE hnd hy' hΓ_symm hconst
  rw [modelNonlinearConn_apply, hloc.fderiv_eq]
  have hsmul := ((hasFDerivAt_bilin_diag Γ₀ y).const_smul (1 / 2 : ℝ)).fderiv
  change fderiv ℝ ((1 / 2 : ℝ) • fun w ↦ Γ₀ w w) y u = Γ₀ y u
  rw [hsmul]
  simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply]
  rw [hΓ_symm u y, ← two_smul ℝ (Γ₀ y u), smul_smul]
  norm_num

end FiniteDimModel

end ModelSpray

/-! ### 3. Manifold Finsler-Ricci Scalar, Finsler-Ricci Tensor, and Euler Inversion -/

section ManifoldRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Representation of `F : TM → ℝ` in the preferred extended chart `extChartAt I x₀` and canonical
tangent-bundle trivialization `trivializationAt E (TangentSpace I) x₀`. -/
def inChartFinsler (F : TangentBundle I M → ℝ) (x₀ : M) (z y : E) : ℝ :=
  let x := (extChartAt I x₀).symm z
  F ⟨x, (trivializationAt E (TangentSpace I) x₀).symm x y⟩

/-- Definitional expansion of `inChartFinsler`. -/
theorem inChartFinsler_def (F : TangentBundle I M → ℝ) (x₀ : M) (z y : E) :
    inChartFinsler I F x₀ z y =
      F ⟨(extChartAt I x₀).symm z,
        (trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) y⟩ := by
  rfl

/-- Pointwise evaluation formula for `inChartFinsler`. -/
@[simp, grind =]
theorem inChartFinsler_apply (F : TangentBundle I M → ℝ) (x₀ : M) (z y : E) :
    inChartFinsler I F x₀ z y =
      F ⟨(extChartAt I x₀).symm z,
        (trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) y⟩ := by
  rfl

/-- Evaluation of `inChartFinsler` at `extChartAt I x₀ x` for `x ∈ (extChartAt I x₀).source`. -/
theorem inChartFinsler_extChartAt {F : TangentBundle I M → ℝ} {x₀ x : M}
    (hx : x ∈ (extChartAt I x₀).source) (y : E) :
    inChartFinsler I F x₀ (extChartAt I x₀ x) y =
      F ⟨x, (trivializationAt E (TangentSpace I) x₀).symm x y⟩ := by
  rw [inChartFinsler_apply, (extChartAt I x₀).left_inv hx]

/-- Manifold Finsler-Ricci scalar `Ric(x, y)` at `(x, y) ∈ TM`, computed as the trace of the
canonical nonlinear curvature endomorphism in the preferred chart centered at `x`. -/
def finslerRicciScalar (F : TangentBundle I M → ℝ) (x : M) (y : TangentSpace I x) : ℝ :=
  modelFinslerRicciScalar (inChartFinsler I F x) (extChartAt I x x)
    ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x y)

/-- Definitional expansion of `finslerRicciScalar`. -/
theorem finslerRicciScalar_def (F : TangentBundle I M → ℝ) (x : M) (y : TangentSpace I x) :
    finslerRicciScalar I F x y =
      modelFinslerRicciScalar (inChartFinsler I F x) (extChartAt I x x)
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x y) := by
  rfl

/-- Manifold Finsler-Ricci tensor `Ric_{ij}(x, y)(u, v) = ½ D²_y(Ric(x, ·))(y)(u, v)` at `(x, y)`
evaluated on tangent vectors `u, v ∈ T_x M`. -/
def finslerRicciTensor (F : TangentBundle I M → ℝ) (x : M) (y u v : TangentSpace I x) : ℝ :=
  (1 / 2 : ℝ) *
    (TauCeti.fiberHessian (fun p : TangentBundle I M ↦ finslerRicciScalar I F p.proj p.snd)
      ⟨x, y⟩ u v)

/-- Definitional expansion of `finslerRicciTensor`. -/
theorem finslerRicciTensor_def (F : TangentBundle I M → ℝ) (x : M)
    (y u v : TangentSpace I x) :
    finslerRicciTensor I F x y u v =
      (1 / 2 : ℝ) *
        (TauCeti.fiberHessian (fun p : TangentBundle I M ↦ finslerRicciScalar I F p.proj p.snd)
          ⟨x, y⟩ u v) := by
  rfl

/-- Evaluation of `finslerRicciTensor` as half the second vertical Fréchet derivative of
`finslerRicciScalar I F x`. -/
@[simp, grind =]
theorem finslerRicciTensor_apply (F : TangentBundle I M → ℝ) (x : M)
    (y u v : TangentSpace I x) :
    finslerRicciTensor I F x y u v =
      (1 / 2 : ℝ) *
        fderiv ℝ (E := E)
          (fderiv ℝ (E := E) (fun w : E ↦ finslerRicciScalar I F x (TotalSpace.mk' E x w).snd))
          y u v := by
  rw [finslerRicciTensor_def]
  congr 1
  exact DFunLike.congr_fun
    (DFunLike.congr_fun
      (TauCeti.fiberHessian_def
        (fun p : TangentBundle I M ↦ finslerRicciScalar I F p.proj p.snd) ⟨x, y⟩) u) v

/-- Schwarz symmetry `Ric_{ij}(x, y)(u, v) = Ric_{ij}(x, y)(v, u)` when `finslerRicciScalar I F x`
is `C^2` on `A_x`. -/
theorem finslerRicciTensor_symm {A : Set (TangentBundle I M)}
    (hA : IsConicSubbundle I A) {F : TangentBundle I M → ℝ} {x : M}
    (hR_smooth : ContDiffOn ℝ 2 (fun w : E ↦ finslerRicciScalar I F x (TotalSpace.mk' E x w).snd)
      {w : E | (⟨x, w⟩ : TangentBundle I M) ∈ A})
    {y : TangentSpace I x} (hy : (⟨x, y⟩ : TangentBundle I M) ∈ A)
    (u v : TangentSpace I x) :
    finslerRicciTensor I F x y u v = finslerRicciTensor I F x y v u := by
  let r : E → ℝ := fun w ↦ finslerRicciScalar I F x (TotalSpace.mk' E x w).snd
  let y₀ : E := y
  let u₀ : E := u
  let v₀ : E := v
  have hopen : IsOpen {w : E | (⟨x, w⟩ : TangentBundle I M) ∈ A} := hA.fiberOpen x
  have hsymm := (LorentzFinsler.fundamentalTensor_apply r y₀ u₀ v₀).symm.trans
    ((LorentzFinsler.fundamentalTensor_symm_on hopen hR_smooth (v := y₀) hy u₀ v₀).trans
      (LorentzFinsler.fundamentalTensor_apply r y₀ v₀ u₀))
  exact (finslerRicciTensor_apply I F x y u v).trans
    ((congrArg ((1 / 2 : ℝ) * ·) hsymm).trans (finslerRicciTensor_apply I F x y v u).symm)

/-- **Euler Inversion for the Finsler-Ricci Tensor**: when `finslerRicciScalar I F x` is `C^2` and
positively `2`-homogeneous on the open cone fiber `A_x`, contracting `finslerRicciTensor` twice
with `y` recovers `finslerRicciScalar I F x y`. -/
theorem finslerRicciTensor_self_of_isPosHomogeneousOn
    {A : Set (TangentBundle I M)} (hA : IsConicSubbundle I A) {F : TangentBundle I M → ℝ} {x : M}
    (hR_smooth : ContDiffOn ℝ 2 (fun w : E ↦ finslerRicciScalar I F x (TotalSpace.mk' E x w).snd)
      {w : E | (⟨x, w⟩ : TangentBundle I M) ∈ A})
    (hR_hom : LorentzFinsler.IsPosHomogeneousOn 2 {w : E | (⟨x, w⟩ : TangentBundle I M) ∈ A}
      (fun w : E ↦ finslerRicciScalar I F x (TotalSpace.mk' E x w).snd))
    {y : TangentSpace I x} (hy : (⟨x, y⟩ : TangentBundle I M) ∈ A) :
    finslerRicciTensor I F x y y y = finslerRicciScalar I F x y := by
  let r : E → ℝ := fun w ↦ finslerRicciScalar I F x (TotalSpace.mk' E x w).snd
  let y₀ : E := y
  have hopen : IsOpen {w : E | (⟨x, w⟩ : TangentBundle I M) ∈ A} := hA.fiberOpen x
  have heuler := (LorentzFinsler.fundamentalTensor_apply r y₀ y₀ y₀).symm.trans
    (LorentzFinsler.fundamentalTensor_apply_self_self hopen
      (hA.isPosCone_fiber x) hR_smooth hR_hom (v := y₀) hy)
  refine (finslerRicciTensor_apply I F x y y y).trans ?_
  change (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ r) y₀ y₀ y₀ = r y₀
  rw [heuler]
  ring

/-- **Vanishing Equivalence of Finsler-Ricci Scalar and Tensor**: on any open cone fiber `A_x`
where `finslerRicciScalar I F x` is `C^2` and positively `2`-homogeneous, `finslerRicciScalar`
vanishes identically on `A_x` if and only if `finslerRicciTensor` vanishes identically on
`A_x`. -/
theorem finslerRicciScalar_eq_zero_iff_finslerRicciTensor_eq_zero
    {A : Set (TangentBundle I M)} (hA : IsConicSubbundle I A) {F : TangentBundle I M → ℝ} {x : M}
    (hR_smooth : ContDiffOn ℝ 2 (fun w : E ↦ finslerRicciScalar I F x (TotalSpace.mk' E x w).snd)
      {w : E | (⟨x, w⟩ : TangentBundle I M) ∈ A})
    (hR_hom : LorentzFinsler.IsPosHomogeneousOn 2 {w : E | (⟨x, w⟩ : TangentBundle I M) ∈ A}
      (fun w : E ↦ finslerRicciScalar I F x (TotalSpace.mk' E x w).snd)) :
    (∀ y : TangentSpace I x, (⟨x, y⟩ : TangentBundle I M) ∈ A → finslerRicciScalar I F x y = 0) ↔
      ∀ y : TangentSpace I x, (⟨x, y⟩ : TangentBundle I M) ∈ A →
        ∀ u v : TangentSpace I x, finslerRicciTensor I F x y u v = 0 := by
  have hopen : IsOpen {w : E | (⟨x, w⟩ : TangentBundle I M) ∈ A} := hA.fiberOpen x
  constructor
  · intro hzero y hy u v
    let r : E → ℝ := fun w ↦ finslerRicciScalar I F x (TotalSpace.mk' E x w).snd
    let y₀ : E := y
    let u₀ : E := u
    let v₀ : E := v
    have hdf_loc : fderiv ℝ r =ᶠ[𝓝 y₀] fun _ ↦ (0 : E →L[ℝ] ℝ) := by
      obtain ⟨U, hU_sub, hU_open, hyU⟩ := mem_nhds_iff.mp (hopen.mem_nhds hy)
      filter_upwards [hU_open.mem_nhds hyU] with w hwU
      have hw_zero : r =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hU_open.mem_nhds hwU] with z hzU
        exact hzero z (hU_sub hzU)
      exact hw_zero.fderiv_eq.trans (hasFDerivAt_const (0 : ℝ) w).fderiv
    have hdd : fderiv ℝ (fderiv ℝ r) y₀ = 0 :=
      hdf_loc.fderiv_eq.trans (hasFDerivAt_const (0 : E →L[ℝ] ℝ) y₀).fderiv
    refine (finslerRicciTensor_apply I F x y u v).trans ?_
    change (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ r) y₀ u₀ v₀ = 0
    rw [hdd]
    simp
  · intro hzero y hy
    rw [← finslerRicciTensor_self_of_isPosHomogeneousOn I hA hR_smooth hR_hom hy]
    exact hzero y hy y y

end ManifoldRicci

end FinslerGeometry
