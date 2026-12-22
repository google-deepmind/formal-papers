/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Divergence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.SMul
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Second
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Trace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis

/-!
# Covariant Hessian, Second Covariant Derivative, and d'Alembertian

This module defines the covariant scalar Hessian `CovariantDerivative.hessianBilin`, the second
covariant derivative of bilinear tensor fields `CovariantDerivative.secondCovariantBilin`, and the
metric d'Alembertians `ContMDiffNondegenerateMetric.dalembertianScalar` and
`ContMDiffNondegenerateMetric.dalembertianBilin` on smooth manifolds equipped with a nondegenerate
metric `g` and smooth connection `cov`, together with pointwise `C^∞` regularity of scalar
curvature.

## Main declarations

* `CovariantDerivative.ricciContinuousBilin`: continuous bilinear form wrapper for
  `cov.ricciTensor`.
* `CovariantDerivative.hessianBilin`, `CovariantDerivative.hessianBilin_apply_eq`,
  `CovariantDerivative.hessianBilin_comm`: covariant scalar Hessian and its torsion-free symmetry.
* `CovariantDerivative.secondCovariantBilin`, `CovariantDerivative.secondCovariantBilin_apply_eq`,
  `CovariantDerivative.secondCovariantBilin_swap_last`: second covariant derivative of bilinear
  tensor fields.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.contMDiffAt_scalarCurvature`: pointwise `C^∞`
  regularity of scalar curvature via smooth local `g`-dual frames.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.dalembertianScalar`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.dalembertianScalar_eq_sum_of_dual`: covariant
  d'Alembertian of a scalar function.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.dalembertianBilin`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.dalembertianBilin_comm`, and
  `ContMDiffNondegenerateMetric.metricTrace_dalembertianBilin_ricci_eq_dalembertianScalar`:
  covariant d'Alembertian on bilinear tensors and commutation `tr_g(□ Ric) = □ R`.

## References

* Sjors Heefer, Lorens F. Niehof, Andrea Fuster, *New class of non-Einstein pp-wave solutions to
  quadratic gravity*, arXiv:2406.19147 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold Metric Module
  Riemannian.Tensor TauCeti TauCeti.Manifold TopologicalSpace VectorField
open LinearMap (BilinForm)
open scoped ContDiff Manifold Topology

/-! ### 1. Connection-Level Second-Order Bilinear Operators -/

namespace CovariantDerivative

section BilinearOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- Canonical continuous bilinear form wrapper for `cov.ricciTensor x`. -/
def ricciContinuousBilin [ContMDiffCovariantDerivative cov ∞] (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap (cov.ricciTensor x u)
      map_add' := fun u₁ u₂ ↦ by ext v; simp
      map_smul' := fun c u ↦ by ext v; simp }

/-- Defining formula for `CovariantDerivative.ricciContinuousBilin`. -/
theorem ricciContinuousBilin_def [ContMDiffCovariantDerivative cov ∞]
    (x : M) (u v : TangentSpace I x) :
    cov.ricciContinuousBilin x u v = cov.ricciTensor x u v := by rfl

@[simp, grind =]
theorem ricciContinuousBilin_apply [ContMDiffCovariantDerivative cov ∞]
    (x : M) (u v : TangentSpace I x) :
    cov.ricciContinuousBilin x u v = cov.ricciTensor x u v := by rfl

/-- Smoothness (`C^∞`) of evaluating `cov.ricciContinuousBilin` along `C^∞` vector fields. -/
theorem contMDiff_ricciContinuousBilin_apply [ContMDiffCovariantDerivative cov ∞]
    {W Z : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) (hZ : CMDiff ∞ (T% Z)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ cov.ricciContinuousBilin y (W y) (Z y)) := fun x ↦ by
  simpa only [ricciContinuousBilin_apply] using
    CovariantDerivative.contMDiffAt_ricciTensor_apply cov (hW x) (hZ x)

/-- Second covariant derivative `(∇² f)(u, v) = u(df(V)) - df(∇_u V)` of a scalar function
`f : M → ℝ`, using a smooth local extension `V` of `v`. -/
def hessianBilin (f : M → ℝ) (x : M) (u v : TangentSpace I x) : ℝ :=
  let V := Classical.choose (exists_contMDiff_section_eq I E ∞ v)
  mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x u - mvfderiv I f x (cov V x u)

/-- Defining formula for `CovariantDerivative.hessianBilin`. -/
theorem hessianBilin_def (f : M → ℝ) (x : M) (u v : TangentSpace I x) :
    cov.hessianBilin f x u v =
      let V := Classical.choose (exists_contMDiff_section_eq I E ∞ v)
      mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x u - mvfderiv I f x (cov V x u) := by rfl

@[simp]
theorem hessianBilin_const (c : ℝ) (x : M) (u v : TangentSpace I x) :
    cov.hessianBilin (fun _ ↦ c) x u v = 0 := by
  simp [hessianBilin_def, mvfderiv_const]

/-- Tensorial evaluation of `hessianBilin` along any smooth extension `V` of `v`. -/
theorem hessianBilin_apply_eq {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M)
    (u : TangentSpace I x) {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) :
    cov.hessianBilin f x u (V x) =
      mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x u - mvfderiv I f x (cov V x u) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (by norm_num)
  let V₀ := Classical.choose (exists_contMDiff_section_eq I E ∞ (V x))
  have hV₀_sm : CMDiff ∞ (T% V₀) :=
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (V x))).1
  have hV₀_eq : V₀ x = V x :=
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (V x))).2
  let D : (Π y : M, TangentSpace I y) → ℝ := fun W ↦
    mvfderiv I (fun y ↦ mvfderiv I f y (W y)) x u - mvfderiv I f x (cov W x u)
  refine eq_of_contMDiff_tensorial (I := I) D x (fun {W₁ W₂} hW₁ hW₂ ↦ ?_)
    (fun {φ W} hφ hW ↦ ?_) hV₀_sm hV hV₀_eq
  · have hsum : (fun y ↦ mvfderiv I f y ((W₁ + W₂) y)) =
        (fun y ↦ mvfderiv I f y (W₁ y)) + fun y ↦ mvfderiv I f y (W₂ y) := by
      ext y; exact map_add (mvfderiv I f y) (W₁ y) (W₂ y)
    have hd1 : MDiffAt (fun y ↦ mvfderiv I f y (W₁ y)) x :=
      TauCeti.mdifferentiableAt_mvfderiv_apply (hf.contMDiffAt (x := x)) le_rfl
        ((hW₁ x).mdifferentiableAt (by simp))
    have hd2 : MDiffAt (fun y ↦ mvfderiv I f y (W₂ y)) x :=
      TauCeti.mdifferentiableAt_mvfderiv_apply (hf.contMDiffAt (x := x)) le_rfl
        ((hW₂ x).mdifferentiableAt (by simp))
    have hcov_add := cov.isCovariantDerivativeOnUniv.add
      ((hW₁ x).mdifferentiableAt (by simp)) ((hW₂ x).mdifferentiableAt (by simp))
    dsimp only [D]
    rw [hsum, mvfderiv_add hd1 hd2, hcov_add]
    simp only [_root_.add_apply, map_add]
    ring
  · have hprod : (fun y ↦ mvfderiv I f y ((φ • W) y)) = φ * fun y ↦ mvfderiv I f y (W y) := by
      ext y; exact map_smul (mvfderiv I f y) (φ y) (W y)
    have hφd : MDiffAt φ x := (hφ x).mdifferentiableAt (by simp)
    have hWd : MDiffAt (fun y ↦ mvfderiv I f y (W y)) x :=
      TauCeti.mdifferentiableAt_mvfderiv_apply (hf.contMDiffAt (x := x)) le_rfl
        ((hW x).mdifferentiableAt (by simp))
    have hcov_leib := cov.isCovariantDerivativeOnUniv.leibniz
      ((hW x).mdifferentiableAt (by simp)) hφd
    dsimp only [D]
    rw [hprod, mvfderiv_mul hφd hWd, hcov_leib]
    simp only [_root_.add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      map_add, map_smul, smul_eq_mul]
    ring

private def hessianBilinBilin {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) :
    BilinForm ℝ (TangentSpace I x) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (by norm_num)
  exact LinearMap.mk₂ ℝ (cov.hessianBilin f x)
    (fun u₁ u₂ v ↦ by
      obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
      simp only [cov.hessianBilin_apply_eq hf x _ hV, map_add]
      ring)
    (fun c u v ↦ by
      obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
      simp only [cov.hessianBilin_apply_eq hf x _ hV, map_smul, smul_eq_mul]
      ring)
    (fun u v₁ v₂ ↦ by
      obtain ⟨V₁, hV₁, rfl⟩ := exists_contMDiff_section_eq I E ∞ v₁
      obtain ⟨V₂, hV₂, rfl⟩ := exists_contMDiff_section_eq I E ∞ v₂
      have h12 : CMDiff ∞ (T% (V₁ + V₂)) := hV₁.add_section hV₂
      have hsum : (fun y ↦ mvfderiv I f y ((V₁ + V₂) y)) =
          (fun y ↦ mvfderiv I f y (V₁ y)) + fun y ↦ mvfderiv I f y (V₂ y) := by
        ext y; exact map_add (mvfderiv I f y) (V₁ y) (V₂ y)
      have hd1 : MDiffAt (fun y ↦ mvfderiv I f y (V₁ y)) x :=
        TauCeti.mdifferentiableAt_mvfderiv_apply (hf.contMDiffAt (x := x)) le_rfl
          ((hV₁ x).mdifferentiableAt (by simp))
      have hd2 : MDiffAt (fun y ↦ mvfderiv I f y (V₂ y)) x :=
        TauCeti.mdifferentiableAt_mvfderiv_apply (hf.contMDiffAt (x := x)) le_rfl
          ((hV₂ x).mdifferentiableAt (by simp))
      have hcov_add := cov.isCovariantDerivativeOnUniv.add
        ((hV₁ x).mdifferentiableAt (by simp)) ((hV₂ x).mdifferentiableAt (by simp))
      rw [show V₁ x + V₂ x = (V₁ + V₂) x from rfl,
        cov.hessianBilin_apply_eq hf x u h12,
        cov.hessianBilin_apply_eq hf x u hV₁,
        cov.hessianBilin_apply_eq hf x u hV₂,
        hsum, mvfderiv_add hd1 hd2, hcov_add]
      simp only [_root_.add_apply, map_add]
      ring)
    (fun c u v ↦ by
      obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
      have hcV : CMDiff ∞ (T% (c • V)) :=
        (contMDiff_const (c := c)).smul_section hV
      have hsm : (fun y ↦ mvfderiv I f y ((c • V) y)) =
          c • fun y ↦ mvfderiv I f y (V y) := by
        ext y; exact map_smul (mvfderiv I f y) c (V y)
      have hcov_sm : cov (c • V) x u = c • cov V x u := by
        have h1 := cov.isCovariantDerivativeOnUniv.smul_const c
          ((hV x).mdifferentiableAt (by simp))
        simpa only [smul_apply] using congrArg (fun L : TangentSpace I x →L[ℝ] _ ↦ L u) h1
      rw [show c • V x = (c • V) x from rfl,
        cov.hessianBilin_apply_eq hf x u hcV,
        cov.hessianBilin_apply_eq hf x u hV,
        hsm, TauCeti.mvfderiv_const_smul_field, hcov_sm]
      simp only [smul_apply, smul_eq_mul, map_smul]
      ring)

/-- Symmetry of the scalar second covariant derivative `(∇² f)(u, v) = (∇² f)(v, u)` for
a `C²` scalar function `f` and torsion-free connection `cov`. -/
theorem hessianBilin_comm (ht : cov.torsion = 0) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (x : M) (u v : TangentSpace I x) :
    cov.hessianBilin f x u v = cov.hessianBilin f x v u := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (by norm_num)
  have hms2 : minSmoothness ℝ 2 ≤ 2 := by rw [minSmoothness_of_isRCLikeNormedField]
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  rw [cov.hessianBilin_apply_eq hf x (U x) hV, cov.hessianBilin_apply_eq hf x (V x) hU]
  have hU_md : MDiffAt (T% U) x := (hU x).mdifferentiableAt (by simp)
  have hV_md : MDiffAt (T% V) x := (hV x).mdifferentiableAt (by simp)
  have hlie := mvfderiv_mlieBracket (hf.contMDiffAt (x := x)) hms2 hU_md hV_md
  have htor := congrArg (fun z ↦ mvfderiv I f x z)
    ((CovariantDerivative.torsion_eq_zero_iff cov).1 ht hU_md hV_md)
  simp only [map_sub] at htor
  linarith

/-- Second covariant derivative `(∇_u ∇_v B)(w, z)` of a field `B` of continuous bilinear
forms on `M`. -/
def secondCovariantBilin
    (B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (x : M) (u v w z : TangentSpace I x) : ℝ :=
  let V := Classical.choose (exists_contMDiff_section_eq I E ∞ v)
  let W := Classical.choose (exists_contMDiff_section_eq I E ∞ w)
  let Z := Classical.choose (exists_contMDiff_section_eq I E ∞ z)
  mvfderiv I (fun y ↦ cov.derivBilinearTensor B y (W y) (Z y) (V y)) x u -
    cov.derivBilinearTensor B x w z (cov V x u) -
    cov.derivBilinearTensor B x (cov W x u) z v -
    cov.derivBilinearTensor B x w (cov Z x u) v

/-- Defining formula for `CovariantDerivative.secondCovariantBilin`. -/
theorem secondCovariantBilin_def
    (B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (x : M) (u v w z : TangentSpace I x) :
    cov.secondCovariantBilin B x u v w z =
      let V := Classical.choose (exists_contMDiff_section_eq I E ∞ v)
      let W := Classical.choose (exists_contMDiff_section_eq I E ∞ w)
      let Z := Classical.choose (exists_contMDiff_section_eq I E ∞ z)
      mvfderiv I (fun y ↦ cov.derivBilinearTensor B y (W y) (Z y) (V y)) x u -
        cov.derivBilinearTensor B x w z (cov V x u) -
        cov.derivBilinearTensor B x (cov W x u) z v -
        cov.derivBilinearTensor B x w (cov Z x u) v := by rfl

@[simp]
theorem secondCovariantBilin_zero (x : M) (u v w z : TangentSpace I x) :
    cov.secondCovariantBilin 0 x u v w z = 0 := by
  have h0 : ∀ y : M, cov.derivBilinearTensor (0 : Π q : M,
      TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ) y = 0 := fun y ↦ by
    ext a c d
    rw [cov.derivBilinearTensor_apply_eq_extend (fun _ _ _ _ ↦ mdifferentiableAt_const)]
    simp [mvfderiv_const]
  simp [secondCovariantBilin_def, h0, mvfderiv_const]

private lemma bilinear_mdiffAt_of_contMDiff
    (B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (hB : ∀ ⦃W Z : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% W) → CMDiff ∞ (T% Z) → ContMDiff I 𝓘(ℝ) 2 (fun y ↦ B y (W y) (Z y)))
    (y : M) :
    ∀ ⦃σ τ : Π q : M, TangentSpace I q⦄,
      MDiffAt (T% σ) y → MDiffAt (T% τ) y → MDiffAt (fun q ↦ B q (σ q) (τ q)) y := by
  classical
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro σ τ hσ hτ
  let e := trivializationAt E (TangentSpace I : M → Type _) y
  let b := Module.finBasis ℝ E
  have hy : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' y
  obtain ⟨χ, hχ_supp, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (e.open_baseSet.mem_nhds hy)).mem_iff.mp
      (e.open_baseSet.mem_nhds hy)
  let E_loc : Fin (finrank ℝ E) → (Π q : M, TangentSpace I q) := fun i ↦
    (χ : M → ℝ) • chartLocalFrame (I := I) y i
  have hE_sm : ∀ i, CMDiff ∞ (T% (E_loc i)) := fun i ↦
    χ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hχ_supp
      (contMDiffOn_chartLocalFrame (I := I) y i)
  have hsum : MDiffAt (fun q ↦ ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
      e.localFrameCoeff I b i q (σ q) * e.localFrameCoeff I b j q (τ q) *
        B q (E_loc i q) (E_loc j q)) y := by
    have hfn : (fun q ↦ ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
        e.localFrameCoeff I b i q (σ q) * e.localFrameCoeff I b j q (τ q) *
          B q (E_loc i q) (E_loc j q)) =
      ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
        fun q ↦ e.localFrameCoeff I b i q (σ q) * e.localFrameCoeff I b j q (τ q) *
          B q (E_loc i q) (E_loc j q) := by
      ext q; simp
    rw [hfn]
    refine MDifferentiableAt.sum fun i _ ↦ MDifferentiableAt.sum fun j _ ↦ ?_
    have hc1 : MDiffAt (fun q ↦ e.localFrameCoeff I b i q (σ q)) y :=
      mdifferentiableAt_localFrameCoeff (I := I) (b := b) (e := e) hy hσ i
    have hc2 : MDiffAt (fun q ↦ e.localFrameCoeff I b j q (τ q)) y :=
      mdifferentiableAt_localFrameCoeff (I := I) (b := b) (e := e) hy hτ j
    have hBij : MDiffAt (fun q ↦ B q (E_loc i q) (E_loc j q)) y :=
      (hB (hE_sm i) (hE_sm j) y).mdifferentiableAt (by norm_num)
    exact (hc1.mul hc2).mul hBij
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [e.eventually_eq_localFrame_sum_coeff_smul (I := I) b (s := σ) hy,
    e.eventually_eq_localFrame_sum_coeff_smul (I := I) b (s := τ) hy,
    χ.eventuallyEq_one] with q hσq hτq hχq
  have hχq1 : χ q = 1 := hχq
  have hE_eq : ∀ i, e.localFrame b i q = E_loc i q := fun i ↦ by
    dsimp [E_loc]
    rw [hχq1, one_smul, chartLocalFrame_def]
  conv_lhs => rw [hσq, hτq]
  simp_rw [hE_eq]
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma mdiffAt_derivBilinearTensor_eval [ContMDiffCovariantDerivative cov ∞]
    (B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (hB : ∀ ⦃W Z : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% W) → CMDiff ∞ (T% Z) → ContMDiff I 𝓘(ℝ) 2 (fun y ↦ B y (W y) (Z y)))
    {W Z V : Π y : M, TangentSpace I y}
    (hW : CMDiff ∞ (T% W)) (hZ : CMDiff ∞ (T% Z)) (hV : CMDiff ∞ (T% V)) (x : M) :
    MDiffAt (fun y ↦ cov.derivBilinearTensor B y (W y) (Z y) (V y)) x := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (by norm_num)
  have heq : (fun y ↦ cov.derivBilinearTensor B y (W y) (Z y) (V y)) =
      fun y ↦ mvfderiv I (fun q ↦ B q (W q) (Z q)) y (V y) -
        B y (cov W y (V y)) (Z y) - B y (W y) (cov Z y (V y)) := by
    ext y
    exact cov.derivBilinearTensor_apply (bilinear_mdiffAt_of_contMDiff B hB y)
      ((hW y).mdifferentiableAt (by simp)) ((hZ y).mdifferentiableAt (by simp)) (V y)
  rw [heq]
  have h1 : MDiffAt (fun y ↦ mvfderiv I (fun q ↦ B q (W q) (Z q)) y (V y)) x :=
    TauCeti.mdifferentiableAt_mvfderiv_apply ((hB hW hZ).contMDiffAt (x := x)) le_rfl
      ((hV x).mdifferentiableAt (by simp))
  have hVW : CMDiff ∞ (T% (fun y ↦ cov W y (V y))) :=
    cov.contMDiff_apply hV (by simpa using hW)
  have hVZ : CMDiff ∞ (T% (fun y ↦ cov Z y (V y))) :=
    cov.contMDiff_apply hV (by simpa using hZ)
  have h2 : MDiffAt (fun y ↦ B y (cov W y (V y)) (Z y)) x :=
    (hB hVW hZ x).mdifferentiableAt (by norm_num)
  have h3 : MDiffAt (fun y ↦ B y (W y) (cov Z y (V y))) x :=
    (hB hW hVZ x).mdifferentiableAt (by norm_num)
  exact (h1.sub h2).sub h3

/-- Tensorial evaluation of `secondCovariantBilin` along any smooth sections `V, W, Z`. -/
theorem secondCovariantBilin_apply_eq [ContMDiffCovariantDerivative cov ∞]
    (B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (hB : ∀ ⦃W Z : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% W) → CMDiff ∞ (T% Z) → ContMDiff I 𝓘(ℝ) 2 (fun y ↦ B y (W y) (Z y)))
    (x : M) (u : TangentSpace I x) {V W Z : Π y : M, TangentSpace I y}
    (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W)) (hZ : CMDiff ∞ (T% Z)) :
    cov.secondCovariantBilin B x u (V x) (W x) (Z x) =
      mvfderiv I (fun y ↦ cov.derivBilinearTensor B y (W y) (Z y) (V y)) x u -
        cov.derivBilinearTensor B x (W x) (Z x) (cov V x u) -
        cov.derivBilinearTensor B x (cov W x u) (Z x) (V x) -
        cov.derivBilinearTensor B x (W x) (cov Z x u) (V x) := by
  let V₀ := Classical.choose (exists_contMDiff_section_eq I E ∞ (V x))
  have hV₀_sm : CMDiff ∞ (T% V₀) :=
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (V x))).1
  have hV₀_eq : V₀ x = V x :=
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (V x))).2
  let W₀ := Classical.choose (exists_contMDiff_section_eq I E ∞ (W x))
  have hW₀_sm : CMDiff ∞ (T% W₀) :=
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (W x))).1
  have hW₀_eq : W₀ x = W x :=
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (W x))).2
  let Z₀ := Classical.choose (exists_contMDiff_section_eq I E ∞ (Z x))
  have hZ₀_sm : CMDiff ∞ (T% Z₀) :=
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (Z x))).1
  have hZ₀_eq : Z₀ x = Z x :=
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (Z x))).2
  let F : (Π y : M, TangentSpace I y) → (Π y : M, TangentSpace I y) →
      (Π y : M, TangentSpace I y) → ℝ := fun V' W' Z' ↦
    mvfderiv I (fun y ↦ cov.derivBilinearTensor B y (W' y) (Z' y) (V' y)) x u -
      cov.derivBilinearTensor B x (W' x) (Z' x) (cov V' x u) -
      cov.derivBilinearTensor B x (cov W' x u) (Z' x) (V' x) -
      cov.derivBilinearTensor B x (W' x) (cov Z' x u) (V' x)
  have hstepV : F V₀ W₀ Z₀ = F V W₀ Z₀ := by
    refine eq_of_contMDiff_tensorial (I := I) (fun V' ↦ F V' W₀ Z₀) x
      (fun {V₁ V₂} hV₁ hV₂ ↦ ?_) (fun {φ V'} hφ hV' ↦ ?_) hV₀_sm hV hV₀_eq
    · have hsum : (fun y ↦ cov.derivBilinearTensor B y (W₀ y) (Z₀ y) ((V₁ + V₂) y)) =
          (fun y ↦ cov.derivBilinearTensor B y (W₀ y) (Z₀ y) (V₁ y)) +
            fun y ↦ cov.derivBilinearTensor B y (W₀ y) (Z₀ y) (V₂ y) := by
        ext y; simp [Pi.add_apply]
      have hd1 := cov.mdiffAt_derivBilinearTensor_eval B hB hW₀_sm hZ₀_sm hV₁ x
      have hd2 := cov.mdiffAt_derivBilinearTensor_eval B hB hW₀_sm hZ₀_sm hV₂ x
      have hcov_add := cov.isCovariantDerivativeOnUniv.add
        ((hV₁ x).mdifferentiableAt (by simp)) ((hV₂ x).mdifferentiableAt (by simp))
      dsimp only [F]
      rw [hsum, mvfderiv_add hd1 hd2, hcov_add]
      simp only [_root_.add_apply, Pi.add_apply, map_add]
      ring
    · have hprod : (fun y ↦ cov.derivBilinearTensor B y (W₀ y) (Z₀ y) ((φ • V') y)) =
          φ * fun y ↦ cov.derivBilinearTensor B y (W₀ y) (Z₀ y) (V' y) := by
        ext y; simp [smul_eq_mul]
      have hφd := (hφ x).mdifferentiableAt (by simp)
      have hVd := cov.mdiffAt_derivBilinearTensor_eval B hB hW₀_sm hZ₀_sm hV' x
      have hcov_leib := cov.isCovariantDerivativeOnUniv.leibniz
        ((hV' x).mdifferentiableAt (by simp)) hφd
      dsimp only [F]
      rw [hprod, mvfderiv_mul hφd hVd, hcov_leib]
      simp only [_root_.add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        Pi.smul_apply', map_add, map_smul, smul_eq_mul]
      ring
  have hstepW : F V W₀ Z₀ = F V W Z₀ := by
    refine eq_of_contMDiff_tensorial (I := I) (fun W' ↦ F V W' Z₀) x
      (fun {W₁ W₂} hW₁ hW₂ ↦ ?_) (fun {φ W'} hφ hW' ↦ ?_) hW₀_sm hW hW₀_eq
    · have hsum : (fun y ↦ cov.derivBilinearTensor B y ((W₁ + W₂) y) (Z₀ y) (V y)) =
          (fun y ↦ cov.derivBilinearTensor B y (W₁ y) (Z₀ y) (V y)) +
            fun y ↦ cov.derivBilinearTensor B y (W₂ y) (Z₀ y) (V y) := by
        ext y; simp [Pi.add_apply]
      have hd1 := cov.mdiffAt_derivBilinearTensor_eval B hB hW₁ hZ₀_sm hV x
      have hd2 := cov.mdiffAt_derivBilinearTensor_eval B hB hW₂ hZ₀_sm hV x
      have hcov_add := cov.isCovariantDerivativeOnUniv.add
        ((hW₁ x).mdifferentiableAt (by simp)) ((hW₂ x).mdifferentiableAt (by simp))
      dsimp only [F]
      rw [hsum, mvfderiv_add hd1 hd2, hcov_add]
      simp only [_root_.add_apply, Pi.add_apply, map_add]
      ring
    · have hprod : (fun y ↦ cov.derivBilinearTensor B y ((φ • W') y) (Z₀ y) (V y)) =
          φ * fun y ↦ cov.derivBilinearTensor B y (W' y) (Z₀ y) (V y) := by
        ext y; simp [smul_eq_mul]
      have hφd := (hφ x).mdifferentiableAt (by simp)
      have hWd := cov.mdiffAt_derivBilinearTensor_eval B hB hW' hZ₀_sm hV x
      have hcov_leib := cov.isCovariantDerivativeOnUniv.leibniz
        ((hW' x).mdifferentiableAt (by simp)) hφd
      dsimp only [F]
      rw [hprod, mvfderiv_mul hφd hWd, hcov_leib]
      simp only [_root_.add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        Pi.smul_apply', map_add, map_smul, smul_eq_mul]
      ring
  have hstepZ : F V W Z₀ = F V W Z := by
    refine eq_of_contMDiff_tensorial (I := I) (fun Z' ↦ F V W Z') x
      (fun {Z₁ Z₂} hZ₁ hZ₂ ↦ ?_) (fun {φ Z'} hφ hZ' ↦ ?_) hZ₀_sm hZ hZ₀_eq
    · have hsum : (fun y ↦ cov.derivBilinearTensor B y (W y) ((Z₁ + Z₂) y) (V y)) =
          (fun y ↦ cov.derivBilinearTensor B y (W y) (Z₁ y) (V y)) +
            fun y ↦ cov.derivBilinearTensor B y (W y) (Z₂ y) (V y) := by
        ext y; simp [Pi.add_apply]
      have hd1 := cov.mdiffAt_derivBilinearTensor_eval B hB hW hZ₁ hV x
      have hd2 := cov.mdiffAt_derivBilinearTensor_eval B hB hW hZ₂ hV x
      have hcov_add := cov.isCovariantDerivativeOnUniv.add
        ((hZ₁ x).mdifferentiableAt (by simp)) ((hZ₂ x).mdifferentiableAt (by simp))
      dsimp only [F]
      rw [hsum, mvfderiv_add hd1 hd2, hcov_add]
      simp only [_root_.add_apply, Pi.add_apply, map_add]
      ring
    · have hprod : (fun y ↦ cov.derivBilinearTensor B y (W y) ((φ • Z') y) (V y)) =
          φ * fun y ↦ cov.derivBilinearTensor B y (W y) (Z' y) (V y) := by
        ext y; simp [smul_eq_mul]
      have hφd := (hφ x).mdifferentiableAt (by simp)
      have hZd := cov.mdiffAt_derivBilinearTensor_eval B hB hW hZ' hV x
      have hcov_leib := cov.isCovariantDerivativeOnUniv.leibniz
        ((hZ' x).mdifferentiableAt (by simp)) hφd
      dsimp only [F]
      rw [hprod, mvfderiv_mul hφd hZd, hcov_leib]
      simp only [_root_.add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        Pi.smul_apply', map_add, map_smul, smul_eq_mul]
      ring
  have hLHS : cov.secondCovariantBilin B x u (V x) (W x) (Z x) = F V₀ W₀ Z₀ := by
    rw [secondCovariantBilin_def]
    dsimp only [F]
    rw [hV₀_eq, hW₀_eq, hZ₀_eq]
  rw [hLHS, hstepV, hstepW, hstepZ]

private def secondCovariantBilinFirstTwo [ContMDiffCovariantDerivative cov ∞]
    (B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (hB : ∀ ⦃W Z : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% W) → CMDiff ∞ (T% Z) → ContMDiff I 𝓘(ℝ) 2 (fun y ↦ B y (W y) (Z y)))
    (x : M) (w z : TangentSpace I x) :
    BilinForm ℝ (TangentSpace I x) := by
  refine LinearMap.mk₂ ℝ (fun u v ↦ cov.secondCovariantBilin B x u v w z) ?_ ?_ ?_ ?_
  · intro u₁ u₂ v
    obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
    obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
    obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
    simp only [cov.secondCovariantBilin_apply_eq B hB x _ hV hW hZ, map_add, _root_.add_apply]
    ring
  · intro c u v
    obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
    obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
    obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
    simp only [cov.secondCovariantBilin_apply_eq B hB x _ hV hW hZ, map_smul, smul_apply,
      smul_eq_mul]
    ring
  · intro u v₁ v₂
    obtain ⟨V₁, hV₁, rfl⟩ := exists_contMDiff_section_eq I E ∞ v₁
    obtain ⟨V₂, hV₂, rfl⟩ := exists_contMDiff_section_eq I E ∞ v₂
    obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
    obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
    have hV12 : CMDiff ∞ (T% (V₁ + V₂)) := hV₁.add_section hV₂
    rw [show V₁ x + V₂ x = (V₁ + V₂) x from rfl,
      cov.secondCovariantBilin_apply_eq B hB x u hV12 hW hZ,
      cov.secondCovariantBilin_apply_eq B hB x u hV₁ hW hZ,
      cov.secondCovariantBilin_apply_eq B hB x u hV₂ hW hZ]
    have hsum : (fun y ↦ cov.derivBilinearTensor B y (W y) (Z y) ((V₁ + V₂) y)) =
        (fun y ↦ cov.derivBilinearTensor B y (W y) (Z y) (V₁ y)) +
          fun y ↦ cov.derivBilinearTensor B y (W y) (Z y) (V₂ y) := by
      ext y; simp [Pi.add_apply]
    have hd1 := cov.mdiffAt_derivBilinearTensor_eval B hB hW hZ hV₁ x
    have hd2 := cov.mdiffAt_derivBilinearTensor_eval B hB hW hZ hV₂ x
    have hcov_add := cov.isCovariantDerivativeOnUniv.add
      ((hV₁ x).mdifferentiableAt (by simp)) ((hV₂ x).mdifferentiableAt (by simp))
    rw [hsum, mvfderiv_add hd1 hd2, hcov_add]
    simp only [_root_.add_apply, Pi.add_apply, map_add]
    ring
  · intro c u v
    obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
    obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
    obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
    have hcV : CMDiff ∞ (T% (c • V)) := (contMDiff_const (c := c)).smul_section hV
    rw [show c • V x = (c • V) x from rfl,
      cov.secondCovariantBilin_apply_eq B hB x u hcV hW hZ,
      cov.secondCovariantBilin_apply_eq B hB x u hV hW hZ]
    have hsm : (fun y ↦ cov.derivBilinearTensor B y (W y) (Z y) ((c • V) y)) =
        c • fun y ↦ cov.derivBilinearTensor B y (W y) (Z y) (V y) := by
      ext y; simp [Pi.smul_apply, smul_eq_mul]
    have hcov_sm : cov (c • V) x u = c • cov V x u := by
      have h1 := cov.isCovariantDerivativeOnUniv.smul_const c
        ((hV x).mdifferentiableAt (by simp))
      simpa only [smul_apply] using congrArg (fun L : TangentSpace I x →L[ℝ] _ ↦ L u) h1
    rw [hsm, TauCeti.mvfderiv_const_smul_field, hcov_sm]
    simp only [smul_apply, Pi.smul_apply, map_smul, smul_eq_mul]
    ring

/-- Symmetry in the last two tensor arguments of `secondCovariantBilin` whenever `B` is
symmetric. -/
theorem secondCovariantBilin_swap_last
    {B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hsymm : ∀ y (a c : TangentSpace I y), B y a c = B y c a)
    (x : M) (u v w z : TangentSpace I x) :
    cov.secondCovariantBilin B x u v w z = cov.secondCovariantBilin B x u v z w := by
  simp only [secondCovariantBilin_def]
  have h_eval : (fun y ↦ cov.derivBilinearTensor B y
        ((Classical.choose (exists_contMDiff_section_eq I E ∞ w)) y)
        ((Classical.choose (exists_contMDiff_section_eq I E ∞ z)) y)
        ((Classical.choose (exists_contMDiff_section_eq I E ∞ v)) y)) =
      fun y ↦ cov.derivBilinearTensor B y
        ((Classical.choose (exists_contMDiff_section_eq I E ∞ z)) y)
        ((Classical.choose (exists_contMDiff_section_eq I E ∞ w)) y)
        ((Classical.choose (exists_contMDiff_section_eq I E ∞ v)) y) := by
    ext y; rw [cov.derivBilinearTensor_apply_comm hsymm]
  rw [h_eval, cov.derivBilinearTensor_apply_comm hsymm w z,
    cov.derivBilinearTensor_apply_comm hsymm _ z,
    cov.derivBilinearTensor_apply_comm hsymm w _]
  ring

end BilinearOperators

end CovariantDerivative

/-! ### 2. Metric d'Alembertians and Trace--d'Alembertian Commutation -/

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section DualFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Around any point `x₀ : M`, there exist globally smooth vector fields `(E_loc, D_loc)` forming a
`g`-dual pair on an open neighborhood `U` of `x₀` such that `E_loc` agrees with
`chartLocalFrame x₀` on `U`. -/
private theorem exists_local_dual_frame (x₀ : M) :
    ∃ (E_loc D_loc : Fin (finrank ℝ E) → (Π y : M, TangentSpace I y)),
      (∀ i, CMDiff ∞ (T% (E_loc i))) ∧ (∀ i, CMDiff ∞ (T% (D_loc i))) ∧
      ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∀ y ∈ U,
        (∀ i j, g y (E_loc i y) (D_loc j y) = if i = j then 1 else 0) ∧
        (∀ i, E_loc i y = chartLocalFrame (I := I) x₀ i y) ∧
        LinearIndependent ℝ (fun i ↦ E_loc i y) := by
  classical
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let d := finrank ℝ E
  let e := trivializationAt E (TangentSpace I) x₀
  have hbase_eq : e.baseSet = (chartAt H x₀).source := TangentBundle.trivializationAt_baseSet x₀
  have hx₀_src : x₀ ∈ e.baseSet := by rw [hbase_eq]; exact mem_chart_source H x₀
  obtain ⟨χ, hχ_supp, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (e.open_baseSet.mem_nhds hx₀_src)).mem_iff.mp
      (e.open_baseSet.mem_nhds hx₀_src)
  let E_loc : Fin d → (Π y : M, TangentSpace I y) := fun i ↦
    (χ : M → ℝ) • chartLocalFrame (I := I) x₀ i
  have hE_sm : ∀ i, CMDiff ∞ (T% (E_loc i)) := fun i ↦
    χ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hχ_supp
      (contMDiffOn_chartLocalFrame (I := I) x₀ i)
  let A : M → Matrix (Fin d) (Fin d) ℝ := fun y ↦ Matrix.of fun i j ↦ g y (E_loc i y) (E_loc j y)
  have hA_ent : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ A y i j) := fun i j y ↦ by
    simpa [A] using
      (contMDiffAt_totalSpace_iff.mp ((g.contMDiff y).clm_bundle_apply₂ (hE_sm i y) (hE_sm j y))).2
  have hA_det : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ (A y).det) := fun y ↦ by
    have hexp : (fun q ↦ (A q).det) =
        fun q ↦ ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * ∏ i, A q (σ i) i := by
      funext q; rw [Matrix.det_apply]; simp [Units.smul_def]
    rw [hexp]
    refine contMDiffAt_finsetSum fun σ _ ↦ contMDiffAt_const.mul ?_
    exact contMDiffAt_finsetProd fun i _ ↦ hA_ent (σ i) i y
  let U₀ : Set M := {y | y ∈ e.baseSet ∧ (A y).det ≠ 0}
  have hU₀_open : IsOpen U₀ := e.open_baseSet.inter (isOpen_ne.preimage hA_det.continuous)
  have hx₀_U₀ : x₀ ∈ U₀ := by
    refine ⟨hx₀_src, ?_⟩
    have hχ₀ : χ x₀ = 1 := χ.eventuallyEq_one.eq_of_nhds
    have hE₀ : ∀ i, E_loc i x₀ = chartLocalFrame (I := I) x₀ i x₀ := fun i ↦ by
      dsimp [E_loc]
      rw [hχ₀, one_smul]
    let b₀ := e.basisAt (Module.finBasis ℝ E) hx₀_src
    have hEb : ∀ i, E_loc i x₀ = b₀ i := fun i ↦ by
      rw [hE₀ i, chartLocalFrame_apply_of_mem_chart_source x₀ (hbase_eq ▸ hx₀_src)]
    let db₀ := (g x₀).toBilinForm.dualBasis (g.nondegenerate x₀) b₀
    let B : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ b₀.repr (db₀ j) i
    have hmul : A x₀ * B = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      calc ∑ k, A x₀ i k * B k j
          = ∑ k, b₀.repr (db₀ j) k * g x₀ (b₀ i) (b₀ k) :=
            Finset.sum_congr rfl fun k _ ↦ by simp [A, B, hEb, mul_comm]
        _ = g x₀ (b₀ i) (∑ k, b₀.repr (db₀ j) k • b₀ k) := by
            simp only [map_sum, map_smul, smul_eq_mul]
        _ = g x₀ (b₀ i) (db₀ j) := by rw [b₀.sum_repr]
        _ = if i = j then 1 else 0 := by
            rw [g.apply_comm x₀]
            change (g x₀).toBilinForm (db₀ j) (b₀ i) = _
            rw [LinearMap.BilinForm.apply_dualBasis_left]
    exact Matrix.det_ne_zero_of_right_inverse hmul
  obtain ⟨ψ, hψU, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (hU₀_open.mem_nhds hx₀_U₀)).mem_iff.mp
      (hU₀_open.mem_nhds hx₀_U₀)
  let D₀ : Fin d → (Π y : M, TangentSpace I y) := fun i y ↦ ∑ j, (A y)⁻¹ j i • E_loc j y
  have hD₀_on : ∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E y (D₀ i y)) U₀ := by
    intro i y hy
    have hdet_y : (A y).det ≠ 0 := hy.2
    have hA_adj : ∀ j k, ContMDiffAt I 𝓘(ℝ) ∞ (fun q ↦ (A q).adjugate j k) y := fun j k ↦ by
      have hexp : (fun q ↦ (A q).adjugate j k) =
          fun q ↦ ((A q).updateRow k (Pi.single j (1 : ℝ))).det := by
        funext q; exact Matrix.adjugate_apply _ _ _
      rw [hexp]
      have hdet_u : (fun q ↦ ((A q).updateRow k (Pi.single j (1 : ℝ))).det) =
          fun q ↦ ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) *
            ∏ r, ((A q).updateRow k (Pi.single j (1 : ℝ))) (σ r) r := by
        funext q; rw [Matrix.det_apply]; simp [Units.smul_def]
      rw [hdet_u]
      refine contMDiffAt_finsetSum fun σ _ ↦ contMDiffAt_const.mul ?_
      refine contMDiffAt_finsetProd fun r _ ↦ ?_
      by_cases hr : σ r = k
      · subst hr; simpa only [Matrix.updateRow_self] using contMDiffAt_const
      · simpa only [Matrix.updateRow_apply, hr, ↓reduceIte] using hA_ent (σ r) r y
    have hA_inv : ∀ j, ContMDiffAt I 𝓘(ℝ) ∞ (fun q ↦ (A q)⁻¹ j i) y := fun j ↦ by
      have hinveq : ∀ q, (A q)⁻¹ j i = (A q).det⁻¹ * (A q).adjugate j i := fun q ↦ by
        simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
      simp_rw [hinveq]
      exact ((hA_det y).inv₀ hdet_y).mul (hA_adj j i)
    have hsum : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (fun q ↦ TotalSpace.mk' E q (D₀ i q)) y :=
      ContMDiffAt.sum_section fun j _ ↦ (hA_inv j).smul_section (hE_sm j y)
    exact hsum.contMDiffWithinAt
  let D_loc : Fin d → (Π y : M, TangentSpace I y) := fun i ↦ (ψ : M → ℝ) • D₀ i
  have hD_sm : ∀ i, CMDiff ∞ (T% (D_loc i)) := fun i ↦
    ψ.contMDiff.contMDiffOn.smul_section_of_tsupport hU₀_open hψU (hD₀_on i)
  let U := interior (U₀ ∩ {y | χ y = 1} ∩ {y | ψ y = 1})
  refine ⟨E_loc, D_loc, hE_sm, hD_sm, U, isOpen_interior,
    mem_interior_iff_mem_nhds.mpr
      (Filter.inter_mem (Filter.inter_mem (hU₀_open.mem_nhds hx₀_U₀) χ.eventuallyEq_one)
        ψ.eventuallyEq_one), fun y hy ↦ ?_⟩
  have hy_mem := interior_subset hy
  have hyU : y ∈ U₀ := hy_mem.1.1
  have hyχ : χ y = 1 := hy_mem.1.2
  have hyψ : ψ y = 1 := hy_mem.2
  refine ⟨fun i j ↦ ?_, fun i ↦ by dsimp [E_loc]; rw [hyχ, one_smul], ?_⟩
  · have hinv : A y * (A y)⁻¹ = 1 := Matrix.mul_nonsing_inv (A y) (isUnit_iff_ne_zero.mpr hyU.2)
    have hcomp : (A y * (A y)⁻¹) i j = if i = j then 1 else 0 := by rw [hinv, Matrix.one_apply]
    calc g y (E_loc i y) (D_loc j y)
        = ∑ k, (A y)⁻¹ k j * g y (E_loc i y) (E_loc k y) := by
          simp [D_loc, D₀, hyψ, map_sum, map_smul, smul_eq_mul]
      _ = ∑ k, A y i k * (A y)⁻¹ k j := Finset.sum_congr rfl fun k _ ↦ by
          simp [A, mul_comm]
      _ = if i = j then 1 else 0 := by rwa [← Matrix.mul_apply]
  · let byy := e.basisAt (Module.finBasis ℝ E) hyU.1
    have hEby : ∀ i, E_loc i y = byy i := fun i ↦ by
      dsimp [E_loc]
      rw [hyχ, one_smul, chartLocalFrame_apply_of_mem_chart_source x₀ (hbase_eq ▸ hyU.1)]
    simpa only [hEby] using byy.linearIndependent

end DualFrame

section ScalarCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Smoothness (`C^∞`) of the scalar curvature `g.scalarCurvature cov` at every point `x₀ : M`. -/
theorem contMDiffAt_scalarCurvature (x₀ : M) :
    ContMDiffAt I 𝓘(ℝ) ∞ (g.scalarCurvature cov) x₀ := by
  by_cases hd0 : finrank ℝ E = 0
  · have hzero : g.scalarCurvature cov = 0 := by
      ext y
      simp [scalarCurvature_def, cov.ricciTensor_eq_zero_of_finrank_le_one y (by omega)]
    rw [hzero]
    exact contMDiffAt_const
  · have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
    obtain ⟨E_loc, D_loc, hE_sm, hD_sm, U, hU_open, hx₀U, hU_spec⟩ := g.exists_local_dual_frame x₀
    have hev : g.scalarCurvature cov =ᶠ[𝓝 x₀]
        fun y ↦ ∑ i : Fin (finrank ℝ E), cov.ricciTensor y (E_loc i y) (D_loc i y) := by
      filter_upwards [hU_open.mem_nhds hx₀U] with y hy
      obtain ⟨hdual, _, hlin⟩ := hU_spec y hy
      have hdim_y : Fintype.card (Fin (finrank ℝ E)) = finrank ℝ (TangentSpace I y) := by
        rw [Fintype.card_fin, finrank_tangentSpace]
      let byy : Module.Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I y) :=
        basisOfLinearIndependentOfCardEqFinrank hlin hdim_y
      have hdual_b : ∀ i j, (g y).toBilinForm (byy i) (D_loc j y) = if i = j then 1 else 0 :=
        fun i j ↦ by simpa [byy] using hdual i j
      rw [scalarCurvature_def, metricTrace_eq_sum_of_dual (g.symm y) (g.nondegenerate y) _ byy
        (fun j ↦ D_loc j y) hdual_b]
      simp [byy]
    refine (contMDiffAt_finsetSum fun i _ ↦ ?_).congr_of_eventuallyEq hev
    exact CovariantDerivative.contMDiffAt_ricciTensor_apply cov (hE_sm i x₀) (hD_sm i x₀)

end ScalarCurvature

section Dalembertian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The **covariant d'Alembertian** `□ f = g^{μν} ∇_μ ∇_ν f` of a scalar function `f : M → ℝ`
with respect to a nondegenerate metric `g` and connection `cov`. -/
def dalembertianScalar (f : M → ℝ) (x : M) : ℝ :=
  ∑ i : Fin (finrank ℝ (TangentSpace I x)),
    cov.hessianBilin f x (finBasis ℝ (TangentSpace I x) i)
      ((g x).toBilinForm.dualBasis (g.nondegenerate x) (finBasis ℝ (TangentSpace I x)) i)

/-- Defining formula for `ContMDiffNondegenerateMetric.dalembertianScalar`. -/
theorem dalembertianScalar_def (f : M → ℝ) (x : M) :
    g.dalembertianScalar cov f x =
      ∑ i : Fin (finrank ℝ (TangentSpace I x)),
        cov.hessianBilin f x (finBasis ℝ (TangentSpace I x) i)
          ((g x).toBilinForm.dualBasis (g.nondegenerate x) (finBasis ℝ (TangentSpace I x)) i) :=
  by rfl

@[simp]
theorem dalembertianScalar_const (c : ℝ) (x : M) :
    g.dalembertianScalar cov (fun _ ↦ c) x = 0 := by
  simp [dalembertianScalar_def]

/-- Basis-independent dual-pair evaluation of `dalembertianScalar` for any `C²` scalar function
`f : M → ℝ`. -/
theorem dalembertianScalar_eq_sum_of_dual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (d : ι → TangentSpace I x)
    (hd : ∀ i j, g x (b i) (d j) = if i = j then 1 else 0) :
    g.dalembertianScalar cov f x = ∑ i, cov.hessianBilin f x (b i) (d i) := by
  let H := CovariantDerivative.hessianBilinBilin cov hf x
  have h1 : g.dalembertianScalar cov f x = (g x).toBilinForm.metricTrace (g.nondegenerate x) H := by
    rw [dalembertianScalar_def,
      metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) H
        (finBasis ℝ (TangentSpace I x))]
    rfl
  rw [h1, metricTrace_eq_sum_of_dual (g.symm x) (g.nondegenerate x) H b d
    (fun i j ↦ hd i j)]
  rfl

/-- The **covariant d'Alembertian** `(□ B)(w, z) = g^{uv} (∇_u ∇_v B)(w, z)` of a field `B` of
continuous bilinear forms on `M`. -/
def dalembertianBilin
    (B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (x : M) (w z : TangentSpace I x) : ℝ :=
  ∑ i : Fin (finrank ℝ (TangentSpace I x)),
    cov.secondCovariantBilin B x (finBasis ℝ (TangentSpace I x) i)
      ((g x).toBilinForm.dualBasis (g.nondegenerate x) (finBasis ℝ (TangentSpace I x)) i) w z

/-- Defining formula for `ContMDiffNondegenerateMetric.dalembertianBilin`. -/
theorem dalembertianBilin_def
    (B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (x : M) (w z : TangentSpace I x) :
    g.dalembertianBilin cov B x w z =
      ∑ i : Fin (finrank ℝ (TangentSpace I x)),
        cov.secondCovariantBilin B x (finBasis ℝ (TangentSpace I x) i)
          ((g x).toBilinForm.dualBasis (g.nondegenerate x) (finBasis ℝ (TangentSpace I x)) i) w z :=
  by rfl

/-- Symmetry of `(□ B)(w, z)` in `(w, z)` whenever `B` is symmetric. -/
theorem dalembertianBilin_comm
    {B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hsymm : ∀ y (a c : TangentSpace I y), B y a c = B y c a)
    (x : M) (w z : TangentSpace I x) :
    g.dalembertianBilin cov B x w z = g.dalembertianBilin cov B x z w := by
  rw [dalembertianBilin_def, dalembertianBilin_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact cov.secondCovariantBilin_swap_last hsymm x _ _ w z

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma sum_dual_cov_cancel (hcov : g.IsMetricCompatible cov)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E_loc D_loc : ι → (Π y : M, TangentSpace I y)}
    (hE_sm : ∀ i, CMDiff ∞ (T% (E_loc i))) (hD_sm : ∀ i, CMDiff ∞ (T% (D_loc i)))
    {y : M} {U : Set M} (hU : U ∈ 𝓝 y)
    (hdual : ∀ q ∈ U, ∀ i j, g q (E_loc i q) (D_loc j q) = if i = j then 1 else 0)
    (hlin : LinearIndependent ℝ (fun i ↦ E_loc i y))
    (hcard : Fintype.card ι = finrank ℝ (TangentSpace I y))
    (T : TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ)
    (v : TangentSpace I y) :
    (∑ j, (T (cov (E_loc j) y v) (D_loc j y) + T (E_loc j y) (cov (D_loc j) y v))) = 0 := by
  by_cases hι : IsEmpty ι
  · exact Finset.sum_eq_zero fun j _ ↦ (hι.false j).elim
  · have : Nonempty ι := not_isEmpty_iff.mp hι
    let byy : Module.Basis ι ℝ (TangentSpace I y) :=
      basisOfLinearIndependentOfCardEqFinrank hlin hcard
    have hbyy : ∀ k, byy k = E_loc k y := fun k ↦ by
      simp [byy, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hreprE : ∀ w : TangentSpace I y, w = ∑ k, g y w (D_loc k y) • E_loc k y := fun w ↦ by
      have hsum : w = ∑ k, byy.repr w k • E_loc k y := by
        simpa only [hbyy] using (byy.sum_repr w).symm
      refine hsum.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      congr 1
      calc byy.repr w k
          = ∑ m, byy.repr w m * (if m = k then (1 : ℝ) else 0) := by simp
        _ = ∑ m, byy.repr w m * g y (E_loc m y) (D_loc k y) :=
            Finset.sum_congr rfl fun m _ ↦ by rw [hdual y (mem_of_mem_nhds hU) m k]
        _ = g y (∑ m, byy.repr w m • E_loc m y) (D_loc k y) := by
            simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul,
              FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        _ = g y w (D_loc k y) := by rw [← hsum]
    have hd_lin : LinearIndependent ℝ (fun j ↦ D_loc j y) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hzero : g y (E_loc j y) (∑ i, c i • D_loc i y) = 0 := by rw [hc, map_zero]
      simp only [map_sum, map_smul, smul_eq_mul, hdual y (mem_of_mem_nhds hU) j] at hzero
      simpa using hzero
    let dyy : Module.Basis ι ℝ (TangentSpace I y) :=
      basisOfLinearIndependentOfCardEqFinrank hd_lin hcard
    have hdyy : ∀ k, dyy k = D_loc k y := fun k ↦ by
      simp [dyy, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hreprD : ∀ w : TangentSpace I y, w = ∑ k, g y (E_loc k y) w • D_loc k y := fun w ↦ by
      have hsum : w = ∑ k, dyy.repr w k • D_loc k y := by
        simpa only [hdyy] using (dyy.sum_repr w).symm
      refine hsum.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      congr 1
      calc dyy.repr w k
          = ∑ m, dyy.repr w m * (if k = m then (1 : ℝ) else 0) := by simp
        _ = ∑ m, dyy.repr w m * g y (E_loc k y) (D_loc m y) :=
            Finset.sum_congr rfl fun m _ ↦ by rw [hdual y (mem_of_mem_nhds hU) k m]
        _ = g y (E_loc k y) (∑ m, dyy.repr w m • D_loc m y) := by
            simp only [map_sum, map_smul, smul_eq_mul]
        _ = g y (E_loc k y) w := by rw [← hsum]
    have hmetric0 : ∀ j k,
        g y (cov (E_loc j) y v) (D_loc k y) + g y (E_loc j y) (cov (D_loc k) y v) = 0 := by
      intro j k
      have hev : (fun q ↦ g q (E_loc j q) (D_loc k q)) =ᶠ[𝓝 y] fun _ ↦
          if j = k then (1 : ℝ) else 0 := Filter.eventually_of_mem hU fun q hq ↦ hdual q hq j k
      have hderiv0 : mvfderiv I (fun q ↦ g q (E_loc j q) (D_loc k q)) y v = 0 := by
        rw [hev.mvfderiv_eq, mvfderiv_const]; rfl
      rw [hcov.mvfderiv_eq ((hE_sm j y).mdifferentiableAt (by simp))
        ((hD_sm k y).mdifferentiableAt (by simp)) v] at hderiv0
      exact hderiv0
    have hsum1 : (∑ j, T (cov (E_loc j) y v) (D_loc j y)) =
        ∑ j, ∑ k, g y (cov (E_loc j) y v) (D_loc k y) * T (E_loc k y) (D_loc j y) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_lhs => rw [hreprE (cov (E_loc j) y v)]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hsum2 : (∑ j, T (E_loc j y) (cov (D_loc j) y v)) =
        ∑ j, ∑ k, g y (E_loc j y) (cov (D_loc k) y v) * T (E_loc k y) (D_loc j y) := by
      calc (∑ j, T (E_loc j y) (cov (D_loc j) y v))
          = ∑ k, T (E_loc k y) (cov (D_loc k) y v) := rfl
        _ = ∑ k, ∑ j, g y (E_loc j y) (cov (D_loc k) y v) * T (E_loc k y) (D_loc j y) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            conv_lhs => rw [hreprD (cov (D_loc k) y v)]
            simp only [map_sum, map_smul, smul_eq_mul]
        _ = ∑ j, ∑ k, g y (E_loc j y) (cov (D_loc k) y v) * T (E_loc k y) (D_loc j y) :=
            Finset.sum_comm
    rw [Finset.sum_add_distrib, hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← add_mul, hmetric0 j k, zero_mul]

private def dalembertianBilinBilin [ContMDiffCovariantDerivative cov ∞]
    (B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (hB : ∀ ⦃W Z : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% W) → CMDiff ∞ (T% Z) → ContMDiff I 𝓘(ℝ) 2 (fun y ↦ B y (W y) (Z y)))
    (x : M) : BilinForm ℝ (TangentSpace I x) := by
  classical
  let d := finrank ℝ (TangentSpace I x)
  let b := finBasis ℝ (TangentSpace I x)
  let db := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  let U : Fin d → (Π y : M, TangentSpace I y) := fun i ↦
    Classical.choose (exists_contMDiff_section_eq I E ∞ (b i))
  let V : Fin d → (Π y : M, TangentSpace I y) := fun i ↦
    Classical.choose (exists_contMDiff_section_eq I E ∞ (db i))
  have hU_eq : ∀ i, U i x = b i := fun i ↦
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (b i))).2
  have hV_sm : ∀ i, CMDiff ∞ (T% (V i)) := fun i ↦
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (db i))).1
  have hV_eq : ∀ i, V i x = db i := fun i ↦
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (db i))).2
  refine LinearMap.mk₂ ℝ (g.dalembertianBilin cov B x) ?_ ?_ ?_ ?_
  · intro w₁ w₂ z
    obtain ⟨W₁, hW₁, rfl⟩ := exists_contMDiff_section_eq I E ∞ w₁
    obtain ⟨W₂, hW₂, rfl⟩ := exists_contMDiff_section_eq I E ∞ w₂
    obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
    have hW12 : CMDiff ∞ (T% (W₁ + W₂)) := hW₁.add_section hW₂
    simp only [dalembertianBilin_def]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hU_eq i, ← hV_eq i, show (W₁ x + W₂ x) = (W₁ + W₂) x from rfl,
      cov.secondCovariantBilin_apply_eq B hB x (U i x) (hV_sm i) hW12 hZ,
      cov.secondCovariantBilin_apply_eq B hB x (U i x) (hV_sm i) hW₁ hZ,
      cov.secondCovariantBilin_apply_eq B hB x (U i x) (hV_sm i) hW₂ hZ]
    have hsum : (fun y ↦ cov.derivBilinearTensor B y ((W₁ + W₂) y) (Z y) (V i y)) =
        (fun y ↦ cov.derivBilinearTensor B y (W₁ y) (Z y) (V i y)) +
          fun y ↦ cov.derivBilinearTensor B y (W₂ y) (Z y) (V i y) := by
      ext y; simp [Pi.add_apply]
    have hd1 := cov.mdiffAt_derivBilinearTensor_eval B hB hW₁ hZ (hV_sm i) x
    have hd2 := cov.mdiffAt_derivBilinearTensor_eval B hB hW₂ hZ (hV_sm i) x
    have hcov_add := cov.isCovariantDerivativeOnUniv.add
      ((hW₁ x).mdifferentiableAt (by simp)) ((hW₂ x).mdifferentiableAt (by simp))
    rw [hsum, mvfderiv_add hd1 hd2, hcov_add]
    simp only [_root_.add_apply, Pi.add_apply, map_add]
    ring
  · intro c w z
    obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
    obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
    have hcW : CMDiff ∞ (T% (c • W)) := (contMDiff_const (c := c)).smul_section hW
    simp only [dalembertianBilin_def, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hU_eq i, ← hV_eq i, show c • W x = (c • W) x from rfl,
      cov.secondCovariantBilin_apply_eq B hB x (U i x) (hV_sm i) hcW hZ,
      cov.secondCovariantBilin_apply_eq B hB x (U i x) (hV_sm i) hW hZ]
    have hsm : (fun y ↦ cov.derivBilinearTensor B y ((c • W) y) (Z y) (V i y)) =
        c • fun y ↦ cov.derivBilinearTensor B y (W y) (Z y) (V i y) := by
      ext y; simp [Pi.smul_apply, smul_eq_mul]
    have hcov_sm : cov (c • W) x (U i x) = c • cov W x (U i x) := by
      have h1 := cov.isCovariantDerivativeOnUniv.smul_const c
        ((hW x).mdifferentiableAt (by simp))
      simpa only [smul_apply] using congrArg (fun L : TangentSpace I x →L[ℝ] _ ↦ L (U i x)) h1
    rw [hsm, TauCeti.mvfderiv_const_smul_field, hcov_sm]
    simp only [smul_apply, Pi.smul_apply, map_smul, smul_eq_mul]
    ring
  · intro w z₁ z₂
    obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
    obtain ⟨Z₁, hZ₁, rfl⟩ := exists_contMDiff_section_eq I E ∞ z₁
    obtain ⟨Z₂, hZ₂, rfl⟩ := exists_contMDiff_section_eq I E ∞ z₂
    have hZ12 : CMDiff ∞ (T% (Z₁ + Z₂)) := hZ₁.add_section hZ₂
    simp only [dalembertianBilin_def]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hU_eq i, ← hV_eq i, show (Z₁ x + Z₂ x) = (Z₁ + Z₂) x from rfl,
      cov.secondCovariantBilin_apply_eq B hB x (U i x) (hV_sm i) hW hZ12,
      cov.secondCovariantBilin_apply_eq B hB x (U i x) (hV_sm i) hW hZ₁,
      cov.secondCovariantBilin_apply_eq B hB x (U i x) (hV_sm i) hW hZ₂]
    have hsum : (fun y ↦ cov.derivBilinearTensor B y (W y) ((Z₁ + Z₂) y) (V i y)) =
        (fun y ↦ cov.derivBilinearTensor B y (W y) (Z₁ y) (V i y)) +
          fun y ↦ cov.derivBilinearTensor B y (W y) (Z₂ y) (V i y) := by
      ext y; simp [Pi.add_apply]
    have hd1 := cov.mdiffAt_derivBilinearTensor_eval B hB hW hZ₁ (hV_sm i) x
    have hd2 := cov.mdiffAt_derivBilinearTensor_eval B hB hW hZ₂ (hV_sm i) x
    have hcov_add := cov.isCovariantDerivativeOnUniv.add
      ((hZ₁ x).mdifferentiableAt (by simp)) ((hZ₂ x).mdifferentiableAt (by simp))
    rw [hsum, mvfderiv_add hd1 hd2, hcov_add]
    simp only [_root_.add_apply, Pi.add_apply, map_add]
    ring
  · intro c w z
    obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
    obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
    have hcZ : CMDiff ∞ (T% (c • Z)) := (contMDiff_const (c := c)).smul_section hZ
    simp only [dalembertianBilin_def, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hU_eq i, ← hV_eq i, show c • Z x = (c • Z) x from rfl,
      cov.secondCovariantBilin_apply_eq B hB x (U i x) (hV_sm i) hW hcZ,
      cov.secondCovariantBilin_apply_eq B hB x (U i x) (hV_sm i) hW hZ]
    have hsm : (fun y ↦ cov.derivBilinearTensor B y (W y) ((c • Z) y) (V i y)) =
        c • fun y ↦ cov.derivBilinearTensor B y (W y) (Z y) (V i y) := by
      ext y; simp [Pi.smul_apply, smul_eq_mul]
    have hcov_sm : cov (c • Z) x (U i x) = c • cov Z x (U i x) := by
      have h1 := cov.isCovariantDerivativeOnUniv.smul_const c
        ((hZ x).mdifferentiableAt (by simp))
      simpa only [smul_apply] using congrArg (fun L : TangentSpace I x →L[ℝ] _ ↦ L (U i x)) h1
    rw [hsm, TauCeti.mvfderiv_const_smul_field, hcov_sm]
    simp only [smul_apply, Pi.smul_apply, map_smul, smul_eq_mul]
    ring

/-- Commutation of metric trace with the covariant d'Alembertian on the Ricci tensor:
`tr_g(□ Ric) = □(tr_g Ric) = □ R` for every Levi-Civita connection `cov`. -/
theorem metricTrace_dalembertianBilin_ricci_eq_dalembertianScalar
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov) (x₀ : M) :
    (∑ i : Fin (finrank ℝ (TangentSpace I x₀)),
      g.dalembertianBilin cov cov.ricciContinuousBilin x₀
        (finBasis ℝ (TangentSpace I x₀) i)
        ((g x₀).toBilinForm.dualBasis (g.nondegenerate x₀)
          (finBasis ℝ (TangentSpace I x₀)) i)) =
      g.dalembertianScalar cov (g.scalarCurvature cov) x₀ := by
  by_cases hd0 : finrank ℝ E = 0
  · have hd0' : finrank ℝ (TangentSpace I x₀) = 0 := by rw [finrank_tangentSpace, hd0]
    have : IsEmpty (Fin (finrank ℝ (TangentSpace I x₀))) := by
      rw [hd0']; infer_instance
    simp [dalembertianScalar_def]
  · have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
    let B := cov.ricciContinuousBilin
    have hB : ∀ ⦃W Z : Π y : M, TangentSpace I y⦄,
        CMDiff ∞ (T% W) → CMDiff ∞ (T% Z) → ContMDiff I 𝓘(ℝ) 2 (fun y ↦ B y (W y) (Z y)) :=
      fun W Z hW hZ ↦ (cov.contMDiff_ricciContinuousBilin_apply hW hZ).of_le (by norm_num)
    obtain ⟨E_loc, D_loc, hE_sm, hD_sm, U, hU_open, hx₀U, hU_spec⟩ := g.exists_local_dual_frame x₀
    have hdual_U : ∀ q ∈ U, ∀ i j, g q (E_loc i q) (D_loc j q) = if i = j then 1 else 0 :=
      fun q hq ↦ (hU_spec q hq).1
    have hcard : ∀ q : M, Fintype.card (Fin (finrank ℝ E)) = finrank ℝ (TangentSpace I q) :=
      fun q ↦ by rw [Fintype.card_fin, finrank_tangentSpace]
    have hstep1 : ∀ {V : Π y : M, TangentSpace I y}, CMDiff ∞ (T% V) → ∀ y ∈ U,
        mvfderiv I (g.scalarCurvature cov) y (V y) =
          ∑ j, cov.derivBilinearTensor B y (E_loc j y) (D_loc j y) (V y) := by
      intro V _ y hy
      have hev : g.scalarCurvature cov =ᶠ[𝓝 y]
          fun q ↦ ∑ j, B q (E_loc j q) (D_loc j q) := by
        filter_upwards [hU_open.mem_nhds hy] with q hq
        obtain ⟨hdual, _, hlin⟩ := hU_spec q hq
        let bq : Module.Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I q) :=
          basisOfLinearIndependentOfCardEqFinrank hlin (hcard q)
        have hbq : ∀ j, bq j = E_loc j q := fun j ↦ by
          rw [coe_basisOfLinearIndependentOfCardEqFinrank]
        have hdual_b : ∀ i j, (g q).toBilinForm (bq i) (D_loc j q) = if i = j then 1 else 0 :=
          fun i j ↦ by rw [hbq i]; exact hdual i j
        rw [scalarCurvature_def,
          metricTrace_eq_sum_of_dual (g.symm q) (g.nondegenerate q) _ bq
            (fun j ↦ D_loc j q) hdual_b]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [B, hbq j]
      have hd_sum : mvfderiv I (g.scalarCurvature cov) y (V y) =
          ∑ j, mvfderiv I (fun q ↦ B q (E_loc j q) (D_loc j q)) y (V y) := by
        rw [hev.mvfderiv_eq, TauCeti.mvfderiv_fun_sum fun j _ ↦
          (hB (hE_sm j) (hD_sm j) y).mdifferentiableAt (by norm_num)]
        simp
      have hexp : ∀ j, mvfderiv I (fun q ↦ B q (E_loc j q) (D_loc j q)) y (V y) =
          cov.derivBilinearTensor B y (E_loc j y) (D_loc j y) (V y) +
            B y (cov (E_loc j) y (V y)) (D_loc j y) +
            B y (E_loc j y) (cov (D_loc j) y (V y)) := fun j ↦ by
        rw [cov.derivBilinearTensor_apply (bilinear_mdiffAt_of_contMDiff B hB y)
          ((hE_sm j y).mdifferentiableAt (by simp)) ((hD_sm j y).mdifferentiableAt (by simp))
          (V y)]
        ring
      simp only [hd_sum, hexp, Finset.sum_add_distrib]
      have hcancel := g.sum_dual_cov_cancel cov hcov.isMetricCompatible hE_sm hD_sm
        (hU_open.mem_nhds hy) hdual_U (hU_spec y hy).2.2 (hcard y) (B y).toLinearMap₁₂ (V y)
      simp only [ContinuousLinearMap.toLinearMap₁₂_apply, LinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.coeLMₛₗ_apply,
        Finset.sum_add_distrib] at hcancel
      have hcancel' :
          (∑ x, B y (cov (E_loc x) y (V y)) (D_loc x y)) +
              (∑ x, B y (E_loc x y) (cov (D_loc x) y (V y))) = 0 := by
        simpa [Finset.sum_add_distrib] using hcancel
      linarith
    have hscal_c2 : ContMDiff I 𝓘(ℝ) 2 (g.scalarCurvature cov) :=
      ContMDiff.of_le (fun y ↦ g.contMDiffAt_scalarCurvature cov y) (by norm_num)
    have hstep2 : ∀ {V : Π y : M, TangentSpace I y}, CMDiff ∞ (T% V) →
        ∀ u : TangentSpace I x₀,
        cov.hessianBilin (g.scalarCurvature cov) x₀ u (V x₀) =
          ∑ j, cov.secondCovariantBilin B x₀ u (V x₀) (E_loc j x₀) (D_loc j x₀) := by
      intro V hV u
      have hev : (fun y ↦ mvfderiv I (g.scalarCurvature cov) y (V y)) =ᶠ[𝓝 x₀]
          fun y ↦ ∑ j, cov.derivBilinearTensor B y (E_loc j y) (D_loc j y) (V y) :=
        Filter.eventually_of_mem (hU_open.mem_nhds hx₀U) fun y hy ↦ hstep1 hV y hy
      have hd_all : ∀ j,
          MDiffAt (fun y ↦ cov.derivBilinearTensor B y (E_loc j y) (D_loc j y) (V y)) x₀ :=
        fun j ↦ cov.mdiffAt_derivBilinearTensor_eval B hB (hE_sm j) (hD_sm j) hV x₀
      have hderiv_lhs : mvfderiv I (fun y ↦ mvfderiv I (g.scalarCurvature cov) y (V y)) x₀ u =
          ∑ j, mvfderiv I (fun y ↦ cov.derivBilinearTensor B y (E_loc j y) (D_loc j y) (V y))
            x₀ u := by
        rw [hev.mvfderiv_eq, TauCeti.mvfderiv_fun_sum fun j _ ↦ hd_all j]
        simp
      have hV_cov_eq : mvfderiv I (g.scalarCurvature cov) x₀ (cov V x₀ u) =
          ∑ j, cov.derivBilinearTensor B x₀ (E_loc j x₀) (D_loc j x₀) (cov V x₀ u) := by
        let V' := Classical.choose (exists_contMDiff_section_eq I E ∞ (cov V x₀ u))
        have hV'_sm : CMDiff ∞ (T% V') :=
          (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (cov V x₀ u))).1
        have hV'_eq : V' x₀ = cov V x₀ u :=
          (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (cov V x₀ u))).2
        simpa only [hV'_eq] using hstep1 hV'_sm x₀ hx₀U
      have hrhs_term : ∀ j,
          cov.secondCovariantBilin B x₀ u (V x₀) (E_loc j x₀) (D_loc j x₀) =
            mvfderiv I (fun y ↦ cov.derivBilinearTensor B y (E_loc j y) (D_loc j y) (V y)) x₀ u -
              cov.derivBilinearTensor B x₀ (E_loc j x₀) (D_loc j x₀) (cov V x₀ u) -
              cov.derivBilinearTensor B x₀ (cov (E_loc j) x₀ u) (D_loc j x₀) (V x₀) -
              cov.derivBilinearTensor B x₀ (E_loc j x₀) (cov (D_loc j) x₀ u) (V x₀) :=
        fun j ↦ cov.secondCovariantBilin_apply_eq B hB x₀ u hV (hE_sm j) (hD_sm j)
      let T₀ : TangentSpace I x₀ →ₗ[ℝ] TangentSpace I x₀ →ₗ[ℝ] ℝ :=
        LinearMap.mk₂ ℝ (fun a c ↦ cov.derivBilinearTensor B x₀ a c (V x₀))
          (fun a₁ a₂ c ↦ by simp) (fun r a c ↦ by simp)
          (fun a c₁ c₂ ↦ by simp) (fun r a c ↦ by simp)
      have hcancel := g.sum_dual_cov_cancel cov hcov.isMetricCompatible hE_sm hD_sm
        (hU_open.mem_nhds hx₀U) hdual_U (hU_spec x₀ hx₀U).2.2 (hcard x₀) T₀ u
      simp only [T₀, LinearMap.mk₂_apply, Finset.sum_add_distrib] at hcancel
      rw [cov.hessianBilin_apply_eq hscal_c2 x₀ u hV,
        hderiv_lhs, hV_cov_eq]
      simp only [hrhs_term, Finset.sum_sub_distrib]
      linarith
    let bx₀ : Module.Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x₀) :=
      basisOfLinearIndependentOfCardEqFinrank (hU_spec x₀ hx₀U).2.2 (hcard x₀)
    have hbx₀ : ∀ j, bx₀ j = E_loc j x₀ := fun j ↦ by
      rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    have hdual_x₀ : ∀ i j, g x₀ (bx₀ i) (D_loc j x₀) = if i = j then 1 else 0 :=
      fun i j ↦ by rw [hbx₀ i]; exact hdual_U x₀ hx₀U i j
    let DL := g.dalembertianBilinBilin cov B hB x₀
    have hLHS : (∑ i : Fin (finrank ℝ (TangentSpace I x₀)),
          g.dalembertianBilin cov B x₀ (finBasis ℝ (TangentSpace I x₀) i)
            ((g x₀).toBilinForm.dualBasis (g.nondegenerate x₀)
              (finBasis ℝ (TangentSpace I x₀)) i)) =
        ∑ j : Fin (finrank ℝ E), g.dalembertianBilin cov B x₀ (E_loc j x₀) (D_loc j x₀) := by
      calc (∑ i, DL (finBasis ℝ (TangentSpace I x₀) i)
              ((g x₀).toBilinForm.dualBasis (g.nondegenerate x₀)
                (finBasis ℝ (TangentSpace I x₀)) i))
          = (g x₀).toBilinForm.metricTrace (g.nondegenerate x₀) DL := by
            rw [metricTrace_eq_sum_dualBasis_symm (g.symm x₀) (g.nondegenerate x₀) DL
              (finBasis ℝ (TangentSpace I x₀))]
        _ = ∑ j, DL (bx₀ j) (D_loc j x₀) :=
            metricTrace_eq_sum_of_dual (g.symm x₀) (g.nondegenerate x₀) DL bx₀
              (fun j ↦ D_loc j x₀) hdual_x₀
        _ = ∑ j, g.dalembertianBilin cov B x₀ (E_loc j x₀) (D_loc j x₀) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hbx₀ j]; rfl
    have hswap_j : ∀ j,
        g.dalembertianBilin cov B x₀ (E_loc j x₀) (D_loc j x₀) =
          ∑ i : Fin (finrank ℝ E),
            cov.secondCovariantBilin B x₀ (E_loc i x₀) (D_loc i x₀) (E_loc j x₀)
              (D_loc j x₀) := by
      intro j
      let S₂ := cov.secondCovariantBilinFirstTwo B hB x₀ (E_loc j x₀) (D_loc j x₀)
      calc g.dalembertianBilin cov B x₀ (E_loc j x₀) (D_loc j x₀)
          = (g x₀).toBilinForm.metricTrace (g.nondegenerate x₀) S₂ := by
            rw [dalembertianBilin_def,
              metricTrace_eq_sum_dualBasis_symm (g.symm x₀) (g.nondegenerate x₀) S₂
                (finBasis ℝ (TangentSpace I x₀))]
            rfl
        _ = ∑ i, S₂ (bx₀ i) (D_loc i x₀) :=
            metricTrace_eq_sum_of_dual (g.symm x₀) (g.nondegenerate x₀) S₂ bx₀
              (fun i ↦ D_loc i x₀) hdual_x₀
        _ = ∑ i, cov.secondCovariantBilin B x₀ (E_loc i x₀) (D_loc i x₀) (E_loc j x₀)
              (D_loc j x₀) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hbx₀ i]; rfl
    calc (∑ i, g.dalembertianBilin cov B x₀ (finBasis ℝ (TangentSpace I x₀) i)
            ((g x₀).toBilinForm.dualBasis (g.nondegenerate x₀)
              (finBasis ℝ (TangentSpace I x₀)) i))
        = ∑ j, g.dalembertianBilin cov B x₀ (E_loc j x₀) (D_loc j x₀) := hLHS
      _ = ∑ j, ∑ i,
            cov.secondCovariantBilin B x₀ (E_loc i x₀) (D_loc i x₀) (E_loc j x₀) (D_loc j x₀) :=
          Finset.sum_congr rfl fun j _ ↦ hswap_j j
      _ = ∑ i, ∑ j,
            cov.secondCovariantBilin B x₀ (E_loc i x₀) (D_loc i x₀) (E_loc j x₀) (D_loc j x₀) :=
          Finset.sum_comm
      _ = ∑ i, cov.hessianBilin (g.scalarCurvature cov) x₀ (E_loc i x₀) (D_loc i x₀) :=
          Finset.sum_congr rfl fun i _ ↦ (hstep2 (hD_sm i) (E_loc i x₀)).symm
      _ = ∑ i, cov.hessianBilin (g.scalarCurvature cov) x₀ (bx₀ i) (D_loc i x₀) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hbx₀ i]
      _ = g.dalembertianScalar cov (g.scalarCurvature cov) x₀ :=
          (g.dalembertianScalar_eq_sum_of_dual cov hscal_c2 x₀ bx₀
            (fun i ↦ D_loc i x₀) hdual_x₀).symm

end Dalembertian

end TauCeti.Manifold.ContMDiffNondegenerateMetric
