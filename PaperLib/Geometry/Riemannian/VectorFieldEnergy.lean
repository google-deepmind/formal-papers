/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HessianStructuralInequality
public import TauCeti.Geometry.Manifold.Riemannian.Bochner.Integral
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Group

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Vector-Field Dirichlet Energy Functional, Equivariant Criticality, and Gradient Lower Bounds

This module develops the Riemannian theory of the vector-field Dirichlet energy functional
$$F(X) := \frac{\int_M \|\nabla X\|_{\mathrm{HS}}^2 \, dV_g}{\int_M \|X\|^2 \, dV_g}$$
on smooth Riemannian manifolds $(M, g)$:

1. **Dirichlet energy, $L^2$ norm, and Rayleigh quotient $F(X)$**:
   Defines `vectorFieldDirichletEnergy`, `vectorFieldL2NormSq`, and `vectorFieldEnergy` via the
   basis-independent Hilbert–Schmidt norm `tensorSqNorm` of the Levi-Civita covariant derivative
   $\nabla X$, together with scaling invariance, nonnegativity, and positivity on compact manifolds.
2. **Hilbert–Schmidt inner product, isometry invariance, and equivariant criticality**:
   Defines `tensorInner`, `vectorFieldDirichletInner`, `vectorFieldL2Inner`,
   `IsInvariantVectorField`, `IsVectorFieldEnergyCritical`, and
   `IsVectorFieldEnergyCriticalOnInvariant`, proves isometry invariance of the Dirichlet and $L^2$
   pairings under `TauCeti.Isom I M`, and establishes Palais's symmetric criticality principle
   `isVectorFieldEnergyCritical_of_isInvariant` for finite isometric group actions.
3. **Bochner gradient energy inequality and equality rigidity**:
   Proves that for any nonzero smooth gradient field $V = \mathrm{grad}\, h$ on a compact
   boundaryless Riemannian $n$-manifold ($n \ge 2$),
   $$F(\mathrm{grad}\, h) \ge \frac{1}{(n - 1) \int_M \|\mathrm{grad}\, h\|^2 \, dV_g}
     \int_M \mathrm{Ric}_M(\mathrm{grad}\, h, \mathrm{grad}\, h) \, dV_g,$$
   and characterizes equality under $\mathrm{Ric}_M \ge (n - 1) k g$ by the pointwise identities
   $(\Delta h)^2 = n |\mathrm{Hess}\, h|_{\mathrm{HS}}^2$ and
   $\mathrm{Ric}_M(\mathrm{grad}\, h, \mathrm{grad}\, h) = (n - 1) k \|\mathrm{grad}\, h\|^2$.

## Main declarations

* `Riemannian.vectorFieldDirichletEnergy`, `Riemannian.vectorFieldL2NormSq`,
  `Riemannian.vectorFieldEnergy`
* `Riemannian.tensorInner`, `Riemannian.vectorFieldDirichletInner`,
  `Riemannian.vectorFieldL2Inner`
* `Riemannian.IsInvariantVectorField`, `Riemannian.IsVectorFieldEnergyCritical`,
  `Riemannian.IsVectorFieldEnergyCriticalOnInvariant`,
  `Riemannian.vectorFieldDirichletInner_mpullback`,
  `Riemannian.vectorFieldL2Inner_mpullback`,
  `Riemannian.isVectorFieldEnergyCritical_of_isInvariant`
* `Riemannian.vectorFieldEnergy_mgradient_ge`,
  `Riemannian.laplaceBeltrami_sq_eq_of_vectorFieldEnergy_mgradient_eq`

## References

* Giovanni Nunes, Jaime Ripoll, *A lower bound of the energy functional of a class of vector
  fields and a characterization of the sphere*, arXiv:2504.18975 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Function Manifold MeasureTheory Metric Module Set
  TauCeti.Manifold Topology VectorField
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace

noncomputable section

namespace Riemannian

/-! ### 1. Dirichlet energy, $L^2$ norm, and Rayleigh quotient of vector fields -/

section EnergyDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [LindelofSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The Dirichlet (covariant) energy $\int_M \|\nabla X\|_{\mathrm{HS}}^2 \, dV_g$ of a vector
field `X` on `(M, g)`. -/
def vectorFieldDirichletEnergy
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (X : Π x : M, TangentSpace I x) : ℝ :=
  ∫ x, tensorSqNorm I (fun y ↦ ((leviCivitaConnection I M) X y).toLinearMap) x
    ∂TauCeti.riemannianVolume I M

/-- Definitional unfolding of `vectorFieldDirichletEnergy`. -/
theorem vectorFieldDirichletEnergy_def
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (X : Π x : M, TangentSpace I x) :
    vectorFieldDirichletEnergy I X =
      ∫ x, tensorSqNorm I (fun y ↦ ((leviCivitaConnection I M) X y).toLinearMap) x
        ∂TauCeti.riemannianVolume I M :=
  rfl

/-- The squared $L^2$ norm $\int_M \|X(x)\|^2 \, dV_g$ of a vector field `X` on `(M, g)`. -/
def vectorFieldL2NormSq (X : Π x : M, TangentSpace I x) : ℝ :=
  ∫ x, ‖X x‖ ^ 2 ∂TauCeti.riemannianVolume I M

/-- Definitional unfolding of `vectorFieldL2NormSq`. -/
theorem vectorFieldL2NormSq_def (X : Π x : M, TangentSpace I x) :
    vectorFieldL2NormSq I X = ∫ x, ‖X x‖ ^ 2 ∂TauCeti.riemannianVolume I M :=
  rfl

/-- The vector-field energy functional
$F(X) = \int_M \|\nabla X\|_{\mathrm{HS}}^2 \, dV_g / \int_M \|X\|^2 \, dV_g$. -/
def vectorFieldEnergy
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (X : Π x : M, TangentSpace I x) : ℝ :=
  vectorFieldDirichletEnergy I X / vectorFieldL2NormSq I X

/-- Definitional unfolding of `vectorFieldEnergy`. -/
theorem vectorFieldEnergy_def
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (X : Π x : M, TangentSpace I x) :
    vectorFieldEnergy I X = vectorFieldDirichletEnergy I X / vectorFieldL2NormSq I X :=
  rfl

@[simp]
theorem vectorFieldDirichletEnergy_zero
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    vectorFieldDirichletEnergy I (0 : Π x : M, TangentSpace I x) = 0 := by
  simp [vectorFieldDirichletEnergy_def, tensorSqNorm_def]

@[simp]
theorem vectorFieldL2NormSq_zero :
    vectorFieldL2NormSq I (0 : Π x : M, TangentSpace I x) = 0 := by
  simp [vectorFieldL2NormSq_def]

@[simp]
theorem vectorFieldEnergy_zero
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    vectorFieldEnergy I (0 : Π x : M, TangentSpace I x) = 0 := by
  simp [vectorFieldEnergy_def]

theorem vectorFieldDirichletEnergy_nonneg
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (X : Π x : M, TangentSpace I x) :
    0 ≤ vectorFieldDirichletEnergy I X :=
  integral_nonneg fun x ↦ tensorSqNorm_nonneg I _ x

theorem vectorFieldL2NormSq_nonneg (X : Π x : M, TangentSpace I x) :
    0 ≤ vectorFieldL2NormSq I X :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem vectorFieldEnergy_nonneg
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (X : Π x : M, TangentSpace I x) :
    0 ≤ vectorFieldEnergy I X :=
  div_nonneg (vectorFieldDirichletEnergy_nonneg I X) (vectorFieldL2NormSq_nonneg I X)

/-- On a compact manifold, any nonzero continuous vector field has strictly positive $L^2$ norm. -/
theorem vectorFieldL2NormSq_pos [CompactSpace M]
    {X : Π x : M, TangentSpace I x} (hX : Continuous (T% X)) (hne : ∃ x : M, X x ≠ 0) :
    0 < vectorFieldL2NormSq I X := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hnorm_cont : Continuous (fun x : M ↦ ‖X x‖ ^ 2) :=
    (hX.norm_bundle).pow 2
  exact hnorm_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun _ ↦ sq_nonneg _)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₀))

/-- Constant scalar multiples scale `vectorFieldDirichletEnergy` by `c ^ 2`. -/
theorem vectorFieldDirichletEnergy_smul
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (c : ℝ) {X : Π x : M, TangentSpace I x} (hX : MDiff (T% X)) :
    vectorFieldDirichletEnergy I (c • X) = c ^ 2 * vectorFieldDirichletEnergy I X := by
  simp only [vectorFieldDirichletEnergy_def, tensorSqNorm_def]
  have hpt : ∀ x : M,
      (∑ i, ∑ j, inner ℝ ((leviCivitaConnection I M) (c • X) x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i))
        (stdOrthonormalBasis ℝ (TangentSpace I x) j) ^ 2) =
      c ^ 2 * (∑ i, ∑ j, inner ℝ ((leviCivitaConnection I M) X x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i))
        (stdOrthonormalBasis ℝ (TangentSpace I x) j) ^ 2) := by
    intro x
    have hsmul (v : TangentSpace I x) :
        (leviCivitaConnection I M) ((fun _ : M ↦ c) • X) x v =
          c • (leviCivitaConnection I M) X x v := by
      rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz_apply
        (hX x) mdifferentiableAt_const v, mvfderiv_const]
      simp
    change (∑ i, ∑ j, inner ℝ ((leviCivitaConnection I M) ((fun _ : M ↦ c) • X) x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i))
        (stdOrthonormalBasis ℝ (TangentSpace I x) j) ^ 2) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsmul, real_inner_smul_left, mul_pow]
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall hpt)

/-- Constant scalar multiples scale `vectorFieldL2NormSq` by `c ^ 2`. -/
theorem vectorFieldL2NormSq_smul (c : ℝ) (X : Π x : M, TangentSpace I x) :
    vectorFieldL2NormSq I (c • X) = c ^ 2 * vectorFieldL2NormSq I X := by
  simp only [vectorFieldL2NormSq_def, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, integral_const_mul]

/-- The energy functional `vectorFieldEnergy` is invariant under nonzero scalar multiples. -/
theorem vectorFieldEnergy_smul
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {c : ℝ} (hc : c ≠ 0) {X : Π x : M, TangentSpace I x} (hX : MDiff (T% X)) :
    vectorFieldEnergy I (c • X) = vectorFieldEnergy I X := by
  rw [vectorFieldEnergy_def, vectorFieldDirichletEnergy_smul I c hX, vectorFieldL2NormSq_smul,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc), vectorFieldEnergy_def]

end EnergyDefs

/-! ### 2. Hilbert–Schmidt bilinear inner product and first-variation criticality -/

section FirstVariation

/-- The Hilbert–Schmidt inner product of two endomorphisms on a finite-dimensional real inner
product space. -/
def tensorInner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A B : V →ₗ[ℝ] V) : ℝ :=
  ∑ i, ∑ j,
    inner ℝ (A (stdOrthonormalBasis ℝ V i)) (stdOrthonormalBasis ℝ V j) *
      inner ℝ (B (stdOrthonormalBasis ℝ V i)) (stdOrthonormalBasis ℝ V j)

/-- Definitional unfolding of `tensorInner`. -/
theorem tensorInner_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (A B : V →ₗ[ℝ] V) :
    tensorInner A B =
      ∑ i, ∑ j,
        inner ℝ (A (stdOrthonormalBasis ℝ V i)) (stdOrthonormalBasis ℝ V j) *
          inner ℝ (B (stdOrthonormalBasis ℝ V i)) (stdOrthonormalBasis ℝ V j) :=
  rfl

private lemma sum_inner_sq_norm_sq_aux {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ V) (v : V) :
    ∑ i, inner ℝ v (e i) ^ 2 = ‖v‖ ^ 2 := by
  calc
    ∑ i, inner ℝ v (e i) ^ 2
        = ∑ i, inner ℝ v (inner ℝ (e i) v • e i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [real_inner_smul_right, real_inner_comm (e i) v, sq]
    _ = inner ℝ v (∑ i, inner ℝ (e i) v • e i) := (inner_sum _ _ _).symm
    _ = inner ℝ v v := by rw [e.sum_repr' v]
    _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v

private lemma sum_inner_sq_basis_independent_aux {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (C : V →ₗ[ℝ] V)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ V) (b₂ : OrthonormalBasis ι₂ ℝ V) :
    ∑ i, ∑ j, inner ℝ (C (b₁ i)) (b₁ j) ^ 2 = ∑ i, ∑ j, inner ℝ (C (b₂ i)) (b₂ j) ^ 2 := by
  let A : V →L[ℝ] V := C.toContinuousLinearMap
  have hcol (w v : V) : inner ℝ (C v) w = inner ℝ (A.adjoint w) v := by
    change inner ℝ (A v) w = inner ℝ (A.adjoint w) v
    rw [← ContinuousLinearMap.adjoint_inner_right A v w, real_inner_comm (A.adjoint w)]
  calc
    ∑ i, ∑ j, inner ℝ (C (b₁ i)) (b₁ j) ^ 2
        = ∑ i, ∑ j, inner ℝ (C (b₁ i)) (b₂ j) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦
            (sum_inner_sq_norm_sq_aux b₁ (C (b₁ i))).trans
              (sum_inner_sq_norm_sq_aux b₂ (C (b₁ i))).symm
    _ = ∑ j, ∑ i, inner ℝ (C (b₁ i)) (b₂ j) ^ 2 := Finset.sum_comm
    _ = ∑ j, ∑ i, inner ℝ (C (b₂ i)) (b₂ j) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by
            simp_rw [hcol]
            exact (sum_inner_sq_norm_sq_aux b₁ (A.adjoint (b₂ j))).trans
              (sum_inner_sq_norm_sq_aux b₂ (A.adjoint (b₂ j))).symm
    _ = ∑ i, ∑ j, inner ℝ (C (b₂ i)) (b₂ j) ^ 2 := Finset.sum_comm

private lemma sum_inner_mul_inner_eq_polarization {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ V)
    (C D : V →ₗ[ℝ] V) :
    (∑ i, ∑ j, inner ℝ (C (e i)) (e j) * inner ℝ (D (e i)) (e j)) =
      (1 / 2 : ℝ) *
        ((∑ i, ∑ j, inner ℝ ((C + D) (e i)) (e j) ^ 2) -
          (∑ i, ∑ j, inner ℝ (C (e i)) (e j) ^ 2) -
          (∑ i, ∑ j, inner ℝ (D (e i)) (e j) ^ 2)) := by
  have h1 : ∑ i, ∑ j, inner ℝ ((C + D) (e i)) (e j) ^ 2 =
      ∑ i, ∑ j, (inner ℝ (C (e i)) (e j) + inner ℝ (D (e i)) (e j)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.add_apply, inner_add_left]
  rw [h1]
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem tensorInner_eq_sum_of_orthonormalBasis {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (A B : V →ₗ[ℝ] V)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    tensorInner A B =
      ∑ i, ∑ j, inner ℝ (A (b i)) (b j) * inner ℝ (B (b i)) (b j) := by
  rw [tensorInner_def, sum_inner_mul_inner_eq_polarization (stdOrthonormalBasis ℝ V) A B,
    sum_inner_mul_inner_eq_polarization b A B,
    sum_inner_sq_basis_independent_aux (A + B) (stdOrthonormalBasis ℝ V) b,
    sum_inner_sq_basis_independent_aux A (stdOrthonormalBasis ℝ V) b,
    sum_inner_sq_basis_independent_aux B (stdOrthonormalBasis ℝ V) b]

theorem tensorInner_add_right {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (A B C : V →ₗ[ℝ] V) :
    tensorInner A (B + C) = tensorInner A B + tensorInner A C := by
  rw [tensorInner_def, tensorInner_def, tensorInner_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.add_apply, inner_add_left, mul_add]

theorem tensorInner_smul_right {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (c : ℝ) (A B : V →ₗ[ℝ] V) :
    tensorInner A (c • B) = c * tensorInner A B := by
  rw [tensorInner_def, tensorInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.smul_apply, real_inner_smul_left, mul_left_comm]

theorem tensorInner_conj_linearIsometryEquiv {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) (A B : V →ₗ[ℝ] V) (A' B' : W →ₗ[ℝ] W)
    (hA : ∀ v, e (A v) = A' (e v)) (hB : ∀ v, e (B v) = B' (e v)) :
    tensorInner A B = tensorInner A' B' := by
  let b := stdOrthonormalBasis ℝ V
  let b' : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ W := b.map e
  rw [tensorInner_def, tensorInner_eq_sum_of_orthonormalBasis A' B' b']
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change inner ℝ (A (b i)) (b j) * inner ℝ (B (b i)) (b j) =
    inner ℝ (A' (e (b i))) (e (b j)) * inner ℝ (B' (e (b i))) (e (b j))
  rw [← hA (b i), ← hB (b i), e.inner_map_map, e.inner_map_map]

private lemma continuous_tensorInner_leviCivita
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    Continuous (fun x ↦ tensorInner ((leviCivitaConnection I M) X x).toLinearMap
      ((leviCivitaConnection I M) Y x).toLinearMap) := by
  classical
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : ContMDiffVectorBundle 0 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    _root_.IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  rw [continuous_iff_continuousAt]
  intro x
  let e := trivializationAt E (TangentSpace I) x
  let eh := e.continuousLinearMap (RingHom.id ℝ) e
  let c := Module.finBasis ℝ E
  let hb (i : Fin (Module.finrank ℝ E)) (y : M) : TangentSpace I y :=
    if hy : y ∈ e.baseSet then e.orthonormalBasis c ⟨y, hy⟩ i else 0
  have hx_mem : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hb_on (i : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I I.tangent 0 (T% (hb i)) e.baseSet :=
    (e.contMDiffOn_orthonormalBasis (I := I) (n := 0) c i).congr fun y hy ↦ by simp [hb, hy]
  have hb_cd (i : Fin (Module.finrank ℝ E)) : ContMDiffAt I I.tangent 0 (T% (hb i)) x :=
    (hb_on i).contMDiffAt (e.open_baseSet.mem_nhds hx_mem)
  have hAX := contMDiffOn_leviCivitaConnection (I := I) (n := 0) (m := ∞) (k := ∞)
    e.open_baseSet (by simp) (by simp) (hX.contMDiffOn.of_le (by simp))
  have hAY := contMDiffOn_leviCivitaConnection (I := I) (n := 0) (m := ∞) (k := ∞)
    e.open_baseSet (by simp) (by simp) (hY.contMDiffOn.of_le (by simp))
  have hAX_loc : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) 0
      (fun y ↦ (eh ⟨y, leviCivitaConnection I M X y⟩).2) e.baseSet := by
    rw [← eh.contMDiffOn_section_iff e.open_baseSet (by simp [eh])]
    exact hAX
  have hAY_loc : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) 0
      (fun y ↦ (eh ⟨y, leviCivitaConnection I M Y y⟩).2) e.baseSet := by
    rw [← eh.contMDiffOn_section_iff e.open_baseSet (by simp [eh])]
    exact hAY
  have hterm (i j : Fin (Module.finrank ℝ E)) :
      ContinuousAt (fun y ↦
        inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb j y) *
          inner ℝ ((leviCivitaConnection I M) Y y (hb i y)) (hb j y)) x := by
    have hbi_on : ContMDiffOn I 𝓘(ℝ, E) 0 (fun y ↦ (e ⟨y, hb i y⟩).2) e.baseSet :=
      (e.contMDiffOn_section_iff e.open_baseSet (by simp [e])).1 (hb_on i)
    have hXi_triv_on : ContMDiffOn I 𝓘(ℝ, E) 0
        (fun y ↦ (e ⟨y, (leviCivitaConnection I M) X y (hb i y)⟩).2) e.baseSet := by
      refine (hAX_loc.clm_apply hbi_on).congr fun y hy ↦ ?_
      simp only [eh, Bundle.Trivialization.continuousLinearMap_apply,
        ContinuousLinearMap.comp_apply, e.symmL_apply hy,
        e.continuousLinearMapAt_apply_of_mem ℝ hy, e.symm_apply_apply_mk hy (hb i y)]
    have hYi_triv_on : ContMDiffOn I 𝓘(ℝ, E) 0
        (fun y ↦ (e ⟨y, (leviCivitaConnection I M) Y y (hb i y)⟩).2) e.baseSet := by
      refine (hAY_loc.clm_apply hbi_on).congr fun y hy ↦ ?_
      simp only [eh, Bundle.Trivialization.continuousLinearMap_apply,
        ContinuousLinearMap.comp_apply, e.symmL_apply hy,
        e.continuousLinearMapAt_apply_of_mem ℝ hy, e.symm_apply_apply_mk hy (hb i y)]
    have hXi : ContinuousAt (T% (fun y ↦ (leviCivitaConnection I M) X y (hb i y))) x :=
      (((e.contMDiffOn_section_iff e.open_baseSet (by simp [e])).2 hXi_triv_on).contMDiffAt
        (e.open_baseSet.mem_nhds hx_mem)).continuousAt
    have hYi : ContinuousAt (T% (fun y ↦ (leviCivitaConnection I M) Y y (hb i y))) x :=
      (((e.contMDiffOn_section_iff e.open_baseSet (by simp [e])).2 hYi_triv_on).contMDiffAt
        (e.open_baseSet.mem_nhds hx_mem)).continuousAt
    have h1 : ContinuousAt (fun y ↦
        inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb j y)) x :=
      hXi.inner_bundle (hb_cd j).continuousAt
    have h2 : ContinuousAt (fun y ↦
        inner ℝ ((leviCivitaConnection I M) Y y (hb i y)) (hb j y)) x :=
      hYi.inner_bundle (hb_cd j).continuousAt
    exact h1.mul h2
  have hsum_inner (i : Fin (Module.finrank ℝ E)) :
      ContinuousAt (fun y ↦ ∑ j,
        inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb j y) *
          inner ℝ ((leviCivitaConnection I M) Y y (hb i y)) (hb j y)) x := by
    let U : Finset (Fin (Module.finrank ℝ E)) := Finset.univ
    change ContinuousAt (fun y ↦ ∑ j ∈ U,
      inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb j y) *
        inner ℝ ((leviCivitaConnection I M) Y y (hb i y)) (hb j y)) x
    induction U using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert j s hjs ih =>
      have heq : (fun y ↦ ∑ k ∈ insert j s,
            inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb k y) *
              inner ℝ ((leviCivitaConnection I M) Y y (hb i y)) (hb k y)) =
          fun y ↦
            inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb j y) *
              inner ℝ ((leviCivitaConnection I M) Y y (hb i y)) (hb j y) +
            ∑ k ∈ s,
              inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb k y) *
                inner ℝ ((leviCivitaConnection I M) Y y (hb i y)) (hb k y) :=
        funext fun y ↦ Finset.sum_insert hjs
      rw [heq]
      exact (hterm i j).add ih
  have hsum_cont : ContinuousAt
      (fun y ↦ ∑ i, ∑ j,
        inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb j y) *
          inner ℝ ((leviCivitaConnection I M) Y y (hb i y)) (hb j y)) x := by
    let U : Finset (Fin (Module.finrank ℝ E)) := Finset.univ
    change ContinuousAt (fun y ↦ ∑ i ∈ U, ∑ j,
      inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb j y) *
        inner ℝ ((leviCivitaConnection I M) Y y (hb i y)) (hb j y)) x
    induction U using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert i s his ih =>
      have heq : (fun y ↦ ∑ k ∈ insert i s, ∑ j,
            inner ℝ ((leviCivitaConnection I M) X y (hb k y)) (hb j y) *
              inner ℝ ((leviCivitaConnection I M) Y y (hb k y)) (hb j y)) =
          fun y ↦
            (∑ j,
              inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb j y) *
                inner ℝ ((leviCivitaConnection I M) Y y (hb i y)) (hb j y)) +
            ∑ k ∈ s, ∑ j,
              inner ℝ ((leviCivitaConnection I M) X y (hb k y)) (hb j y) *
                inner ℝ ((leviCivitaConnection I M) Y y (hb k y)) (hb j y) :=
        funext fun y ↦ Finset.sum_insert his
      rw [heq]
      exact (hsum_inner i).add ih
  have hev : (fun y ↦ ∑ i, ∑ j,
        inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb j y) *
          inner ℝ ((leviCivitaConnection I M) Y y (hb i y)) (hb j y)) =ᶠ[𝓝 x]
      fun y ↦ tensorInner ((leviCivitaConnection I M) X y).toLinearMap
        ((leviCivitaConnection I M) Y y).toLinearMap := by
    filter_upwards [e.open_baseSet.mem_nhds hx_mem] with y hy
    have hby : ∀ i, hb i y = e.orthonormalBasis c ⟨y, hy⟩ i := fun i ↦ dite_eq_left hy
    simp_rw [hby]
    exact (tensorInner_eq_sum_of_orthonormalBasis _ _ (e.orthonormalBasis c ⟨y, hy⟩)).symm
  exact hsum_cont.congr_of_eventuallyEq hev.symm

private lemma continuous_tensorSqNorm_leviCivita
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    Continuous
      (fun x ↦ tensorSqNorm I (fun y ↦ ((leviCivitaConnection I M) X y).toLinearMap) x) := by
  have heq : (fun x ↦ tensorSqNorm I (fun y ↦ ((leviCivitaConnection I M) X y).toLinearMap) x) =
      fun x ↦ tensorInner ((leviCivitaConnection I M) X x).toLinearMap
        ((leviCivitaConnection I M) X x).toLinearMap := by
    ext x
    simp only [tensorSqNorm_def, tensorInner_def, ContinuousLinearMap.coe_coe, sq]
  rw [heq]
  exact continuous_tensorInner_leviCivita I hX hX

section Pairings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [LindelofSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The Dirichlet bilinear pairing $\int_M \langle \nabla X, \nabla Y \rangle_{\mathrm{HS}} \, dV_g$
of two vector fields on `(M, g)`. -/
def vectorFieldDirichletInner (X Y : Π x : M, TangentSpace I x) : ℝ :=
  ∫ x, tensorInner ((leviCivitaConnection I M) X x).toLinearMap
      ((leviCivitaConnection I M) Y x).toLinearMap
    ∂TauCeti.riemannianVolume I M

/-- Definitional unfolding of `vectorFieldDirichletInner`. -/
theorem vectorFieldDirichletInner_def (X Y : Π x : M, TangentSpace I x) :
    vectorFieldDirichletInner I X Y =
      ∫ x, tensorInner ((leviCivitaConnection I M) X x).toLinearMap
          ((leviCivitaConnection I M) Y x).toLinearMap
        ∂TauCeti.riemannianVolume I M :=
  rfl

/-- The $L^2$ inner product $\int_M \langle X(x), Y(x) \rangle \, dV_g$ of two vector fields on
`(M, g)`. -/
def vectorFieldL2Inner (X Y : Π x : M, TangentSpace I x) : ℝ :=
  ∫ x, inner ℝ (X x) (Y x) ∂TauCeti.riemannianVolume I M

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Definitional unfolding of `vectorFieldL2Inner`. -/
theorem vectorFieldL2Inner_def (X Y : Π x : M, TangentSpace I x) :
    vectorFieldL2Inner I X Y = ∫ x, inner ℝ (X x) (Y x) ∂TauCeti.riemannianVolume I M :=
  rfl

@[simp]
theorem vectorFieldDirichletInner_self (X : Π x : M, TangentSpace I x) :
    vectorFieldDirichletInner I X X = vectorFieldDirichletEnergy I X := by
  simp only [vectorFieldDirichletInner_def, vectorFieldDirichletEnergy_def, tensorInner_def,
    tensorSqNorm_def, ContinuousLinearMap.coe_coe, sq]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem vectorFieldL2Inner_self (X : Π x : M, TangentSpace I x) :
    vectorFieldL2Inner I X X = vectorFieldL2NormSq I X := by
  simp only [vectorFieldL2Inner_def, vectorFieldL2NormSq_def, real_inner_self_eq_norm_sq]

/-- Pulling back smooth vector fields along a Riemannian isometry preserves their Dirichlet
pairing. -/
theorem vectorFieldDirichletInner_mpullback
    (Φ : TauCeti.Isom I M) {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    vectorFieldDirichletInner I (mpullback I I Φ X) (mpullback I I Φ Y) =
      vectorFieldDirichletInner I X Y := by
  rw [vectorFieldDirichletInner_def, vectorFieldDirichletInner_def]
  have hpt : ∀ x : M,
      tensorInner ((leviCivitaConnection I M) (mpullback I I Φ X) x).toLinearMap
        ((leviCivitaConnection I M) (mpullback I I Φ Y) x).toLinearMap =
      tensorInner ((leviCivitaConnection I M) X (Φ x)).toLinearMap
        ((leviCivitaConnection I M) Y (Φ x)).toLinearMap := by
    intro x
    obtain ⟨e, he⟩ := Φ.isLocalRiemannianIsometry.exists_linearIsometryEquiv_eq_mfderiv x
    have hX_md : MDiffAt (T% X) (Φ x) := hX.mdifferentiableAt (by simp)
    have hY_md : MDiffAt (T% Y) (Φ x) := hY.mdifferentiableAt (by simp)
    refine tensorInner_conj_linearIsometryEquiv e _ _ _ _ (fun v ↦ ?_) (fun v ↦ ?_)
    · change e ((leviCivitaConnection I M) (mpullback I I Φ X) x v) =
        (leviCivitaConnection I M) X (Φ x) (e v)
      rw [he, he, Φ.isLocalRiemannianIsometry.mfderiv_leviCivitaConnection_mpullback hX_md v]
    · change e ((leviCivitaConnection I M) (mpullback I I Φ Y) x v) =
        (leviCivitaConnection I M) Y (Φ x) (e v)
      rw [he, he, Φ.isLocalRiemannianIsometry.mfderiv_leviCivitaConnection_mpullback hY_md v]
  simp_rw [hpt]
  exact Φ.measurePreserving_riemannianVolume.integral_comp
    Φ.toHomeomorph.measurableEmbedding
    (fun z ↦ tensorInner ((leviCivitaConnection I M) X z).toLinearMap
      ((leviCivitaConnection I M) Y z).toLinearMap)

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Pulling back vector fields along a Riemannian isometry preserves their $L^2$ inner product. -/
theorem vectorFieldL2Inner_mpullback
    (Φ : TauCeti.Isom I M) (X Y : Π x : M, TangentSpace I x) :
    vectorFieldL2Inner I (mpullback I I Φ X) (mpullback I I Φ Y) =
      vectorFieldL2Inner I X Y := by
  rw [vectorFieldL2Inner_def, vectorFieldL2Inner_def]
  simp_rw [Φ.isLocalRiemannianIsometry.inner_mpullback]
  exact Φ.measurePreserving_riemannianVolume.integral_comp
    Φ.toHomeomorph.measurableEmbedding (fun z ↦ inner ℝ (X z) (Y z))

omit [FiniteDimensional ℝ E] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- A vector field `X` is invariant under an isometric group action `φ : G →* TauCeti.Isom I M` if
$d(\varphi_g)_x(X(x)) = X(\varphi_g(x))$ for all `g : G` and `x : M`. -/
def IsInvariantVectorField {G : Type*} [Group G] (φ : G →* TauCeti.Isom I M)
    (X : Π x : M, TangentSpace I x) : Prop :=
  ∀ (g : G) (x : M), mfderiv I I (φ g) x (X x) = X (φ g x)

omit [FiniteDimensional ℝ E] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Definitional unfolding of `IsInvariantVectorField`. -/
theorem isInvariantVectorField_def {G : Type*} [Group G] (φ : G →* TauCeti.Isom I M)
    (X : Π x : M, TangentSpace I x) :
    IsInvariantVectorField I φ X ↔
      ∀ (g : G) (x : M), mfderiv I I (φ g) x (X x) = X (φ g x) :=
  Iff.rfl

omit [FiniteDimensional ℝ E] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem isInvariantVectorField_iff_mpullback {G : Type*} [Group G] (φ : G →* TauCeti.Isom I M)
    (X : Π x : M, TangentSpace I x) :
    IsInvariantVectorField I φ X ↔ ∀ g : G, mpullback I I (φ g) X = X := by
  refine ⟨fun h g ↦ funext fun x ↦ ?_, fun h g x ↦ ?_⟩
  · exact ((φ g).isLocalRiemannianIsometry.mpullback_apply_eq_iff X (X x)).2 (h g x).symm
  · exact (((φ g).isLocalRiemannianIsometry.mpullback_apply_eq_iff X (X x)).1
      (congrFun (h g) x)).symm

/-- First-variation criticality of a nonzero smooth vector field `X` for the Rayleigh quotient
`vectorFieldEnergy` on all smooth vector fields:
$\int_M \langle \nabla X, \nabla Y \rangle_{\mathrm{HS}} \, dV_g =
  F(X) \int_M \langle X, Y \rangle \, dV_g$ for every $Y \in \Xi(M)$. -/
def IsVectorFieldEnergyCritical (X : Π x : M, TangentSpace I x) : Prop :=
  CMDiff ∞ (T% X) ∧ (∃ x : M, X x ≠ 0) ∧
    ∀ Y : Π x : M, TangentSpace I x, CMDiff ∞ (T% Y) →
      vectorFieldDirichletInner I X Y = vectorFieldEnergy I X * vectorFieldL2Inner I X Y

/-- First-variation criticality of a nonzero $G$-invariant smooth vector field `X` for the
Rayleigh quotient `vectorFieldEnergy` restricted to $G$-invariant smooth vector fields. -/
def IsVectorFieldEnergyCriticalOnInvariant {G : Type*} [Group G]
    (φ : G →* TauCeti.Isom I M) (X : Π x : M, TangentSpace I x) : Prop :=
  CMDiff ∞ (T% X) ∧ IsInvariantVectorField I φ X ∧ (∃ x : M, X x ≠ 0) ∧
    ∀ Y : Π x : M, TangentSpace I x, CMDiff ∞ (T% Y) → IsInvariantVectorField I φ Y →
      vectorFieldDirichletInner I X Y = vectorFieldEnergy I X * vectorFieldL2Inner I X Y

private lemma integrable_finset_sum_aux {α κ : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset κ) (f : κ → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun x : α ↦ ∑ i ∈ (∅ : Finset κ), f i x) = 0 := by ext x; simp
    rw [h0]
    exact integrable_zero α ℝ μ
  | insert a t hat ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf
    simp_rw [Finset.sum_insert hat]
    exact hf.1.add (ih hf.2)

private lemma integral_finset_sum_aux {α κ : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset κ) (f : κ → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf
    simp_rw [Finset.sum_insert hat]
    rw [integral_add hf.1 (integrable_finset_sum_aux μ t f hf.2), ih hf.2]

/-- **Symmetric criticality for vector-field Dirichlet energy (finite group action).**
On a compact boundaryless smooth Riemannian manifold, any $G$-invariant smooth vector field
critical for $F$ on $\Xi(M)^G$ is critical on all of $\Xi(M)$. -/
theorem isVectorFieldEnergyCritical_of_isInvariant [CompactSpace M]
    {G : Type*} [Group G] [Finite G] [Nonempty G] (φ : G →* TauCeti.Isom I M)
    {X : Π x : M, TangentSpace I x}
    (hcrit : IsVectorFieldEnergyCriticalOnInvariant I φ X) :
    IsVectorFieldEnergyCritical I X := by
  classical
  cases nonempty_fintype G
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    convert (inferInstance : IsManifold I ∞ M); simp
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨hX_cd, hX_inv, hX_ne, hX_var⟩ := hcrit
  refine ⟨hX_cd, hX_ne, fun Y hY_cd ↦ ?_⟩
  let c : ℝ := (Fintype.card G : ℝ)⁻¹
  let Y_avg : Π x : M, TangentSpace I x := fun x ↦ c • ∑ g : G, mpullback I I (φ g) Y x
  have hpull_cd (g : G) : CMDiff ∞ (T% (mpullback I I (φ g) Y)) :=
    (φ g).isLocalRiemannianIsometry.contMDiff_mpullback hY_cd
  have hsum_cd : CMDiff ∞ (T% (fun x ↦ ∑ g : G, mpullback I I (φ g) Y x)) := by
    induction (Finset.univ : Finset G) using Finset.induction_on with
    | empty =>
      have h0 :
          (fun x : M ↦ (⟨x, ∑ g ∈ (∅ : Finset G), mpullback I I (φ g) Y x⟩ : TangentBundle I M)) =
          fun x : M ↦ ⟨x, (0 : ℝ) • Y x⟩ := by
        ext x
        · rfl
        · exact heq_of_eq (by simp)
      change ContMDiff I I.tangent ∞
        (fun x : M ↦ (⟨x, ∑ g ∈ (∅ : Finset G), mpullback I I (φ g) Y x⟩ : TangentBundle I M))
      rw [h0]
      exact (contMDiff_const (c := (0 : ℝ))).smul_section hY_cd
    | insert g s hgs ih =>
      have hstep :
          (fun x : M ↦ (⟨x, ∑ k ∈ insert g s, mpullback I I (φ k) Y x⟩ : TangentBundle I M)) =
          fun x : M ↦ ⟨x, mpullback I I (φ g) Y x + ∑ k ∈ s, mpullback I I (φ k) Y x⟩ := by
        ext x
        · rfl
        · exact heq_of_eq (Finset.sum_insert hgs)
      change ContMDiff I I.tangent ∞
        (fun x : M ↦ (⟨x, ∑ k ∈ insert g s, mpullback I I (φ k) Y x⟩ : TangentBundle I M))
      rw [hstep]
      exact (hpull_cd g).add_section ih
  have hY_avg_cd : CMDiff ∞ (T% Y_avg) :=
    (contMDiff_const (c := c)).smul_section hsum_cd
  have hY_avg_inv : IsInvariantVectorField I φ Y_avg := by
    rw [isInvariantVectorField_iff_mpullback]
    intro h
    ext x
    have hpull_smul : mpullback I I (φ h) Y_avg x =
        c • ∑ g : G, mpullback I I (φ h) (mpullback I I (φ g) Y) x := by
      apply (φ h).isLocalRiemannianIsometry.mfderiv_injective x
      rw [(φ h).isLocalRiemannianIsometry.mfderiv_apply_mpullback Y_avg x]
      dsimp only [Y_avg]
      rw [map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [(φ h).isLocalRiemannianIsometry.mfderiv_apply_mpullback
            (mpullback I I (φ g) Y) x]
    have hpull_mul (g : G) :
        mpullback I I (φ h) (mpullback I I (φ g) Y) x = mpullback I I (φ (g * h)) Y x := by
      apply (φ (g * h)).isLocalRiemannianIsometry.mfderiv_injective x
      rw [(φ (g * h)).isLocalRiemannianIsometry.mfderiv_apply_mpullback Y x, map_mul,
        TauCeti.RiemannianIsometry.coe_mul]
      have hcomp := mfderiv_comp_apply x
        ((φ g).isLocalRiemannianIsometry.mdifferentiableAt (φ h x))
        ((φ h).isLocalRiemannianIsometry.mdifferentiableAt x)
        (mpullback I I (φ h) (mpullback I I (φ g) Y) x)
      rw [hcomp,
        (φ h).isLocalRiemannianIsometry.mfderiv_apply_mpullback
          (mpullback I I (φ g) Y) x,
        (φ g).isLocalRiemannianIsometry.mfderiv_apply_mpullback Y (φ h x)]
      rfl
    rw [hpull_smul]
    simp_rw [hpull_mul]
    dsimp only [Y_avg]
    congr 1
    exact Fintype.sum_bijective (fun g : G ↦ g * h) (Group.mulRight_bijective h) _ _ fun _ ↦ rfl
  have hX_pull (g : G) : mpullback I I (φ g) X = X :=
    (isInvariantVectorField_iff_mpullback I φ X).mp hX_inv g
  have hcard_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdir_avg : vectorFieldDirichletInner I X Y_avg = vectorFieldDirichletInner I X Y := by
    have hterm (g : G) :
        vectorFieldDirichletInner I X (mpullback I I (φ g) Y) =
          vectorFieldDirichletInner I X Y := by
      conv_lhs => rw [← hX_pull g]
      exact vectorFieldDirichletInner_mpullback I (φ g) hX_cd hY_cd
    have hint_g (g : G) :
        Integrable (fun x ↦ tensorInner ((leviCivitaConnection I M) X x).toLinearMap
          ((leviCivitaConnection I M) (mpullback I I (φ g) Y) x).toLinearMap)
          (TauCeti.riemannianVolume I M) :=
      (continuous_tensorInner_leviCivita I hX_cd (hpull_cd g)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt_avg (x : M) :
        tensorInner ((leviCivitaConnection I M) X x).toLinearMap
          ((leviCivitaConnection I M) Y_avg x).toLinearMap =
        c * ∑ g : G, tensorInner ((leviCivitaConnection I M) X x).toLinearMap
          ((leviCivitaConnection I M) (mpullback I I (φ g) Y) x).toLinearMap := by
      have hlin : ((leviCivitaConnection I M) Y_avg x).toLinearMap =
          c • ∑ g : G, ((leviCivitaConnection I M) (mpullback I I (φ g) Y) x).toLinearMap := by
        ext v
        have hsum_op : (leviCivitaConnection I M)
            (fun y ↦ ∑ g : G, mpullback I I (φ g) Y y) x =
            ∑ g : G, (leviCivitaConnection I M) (mpullback I I (φ g) Y) x := by
          have heq_fn :
              (fun y ↦ ∑ g : G, mpullback I I (φ g) Y y) =
                ∑ g : G, mpullback I I (φ g) Y :=
            funext fun y ↦ (Finset.sum_apply y Finset.univ _).symm
          rw [heq_fn]
          exact (leviCivitaConnection I M).isCovariantDerivativeOnUniv.sum
            (fun g _ ↦ (hpull_cd g).mdifferentiableAt (by simp))
        have hY_avg_eq :
            Y_avg = (fun _ : M ↦ c) • (fun y ↦ ∑ g : G, mpullback I I (φ g) Y y) :=
          rfl
        rw [show ((leviCivitaConnection I M) Y_avg x).toLinearMap v =
            (leviCivitaConnection I M) Y_avg x v from rfl,
          hY_avg_eq,
          (leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz_apply
            (σ := fun y ↦ ∑ g : G, mpullback I I (φ g) Y y)
            (f := fun _ : M ↦ c)
            (hsum_cd.mdifferentiableAt (by simp)) mdifferentiableAt_const v,
          mvfderiv_const, hsum_op]
        simp
      rw [hlin, tensorInner_smul_right]
      congr 1
      induction (Finset.univ : Finset G) using Finset.induction_on with
      | empty => simp [tensorInner_def]
      | insert g s hgs ih =>
        rw [Finset.sum_insert hgs, Finset.sum_insert hgs, tensorInner_add_right, ih]
    rw [vectorFieldDirichletInner_def]
    simp_rw [hpt_avg]
    rw [integral_const_mul,
      integral_finset_sum_aux (TauCeti.riemannianVolume I M) Finset.univ _ (fun g _ ↦ hint_g g)]
    simp_rw [← vectorFieldDirichletInner_def, hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hcard_ne, one_mul]
  have hL2_avg : vectorFieldL2Inner I X Y_avg = vectorFieldL2Inner I X Y := by
    have hterm (g : G) :
        vectorFieldL2Inner I X (mpullback I I (φ g) Y) = vectorFieldL2Inner I X Y := by
      conv_lhs => rw [← hX_pull g]
      exact vectorFieldL2Inner_mpullback I (φ g) X Y
    have hint_g (g : G) :
        Integrable (fun x ↦ inner ℝ (X x) (mpullback I I (φ g) Y x))
          (TauCeti.riemannianVolume I M) :=
      ((hX_cd.continuous).inner_bundle
        (hpull_cd g).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt_avg (x : M) :
        inner ℝ (X x) (Y_avg x) =
          c * ∑ g : G, inner ℝ (X x) (mpullback I I (φ g) Y x) := by
      dsimp only [Y_avg]
      rw [real_inner_smul_right, inner_sum]
    rw [vectorFieldL2Inner_def]
    simp_rw [hpt_avg]
    rw [integral_const_mul,
      integral_finset_sum_aux (TauCeti.riemannianVolume I M) Finset.univ _ (fun g _ ↦ hint_g g)]
    simp_rw [← vectorFieldL2Inner_def, hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hcard_ne, one_mul]
  rw [← hdir_avg, ← hL2_avg]
  exact hX_var Y_avg hY_avg_cd hY_avg_inv

end Pairings

end FirstVariation

/-! ### 3. Bochner gradient energy inequality and equality rigidity -/

section GradientEnergy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Gradient vector-field energy lower bound.** On a compact boundaryless smooth Riemannian
`n`-manifold (`2 ≤ n`), any smooth function `h` with nonzero gradient satisfies
$$F(\mathrm{grad}\, h) \ge \frac{1}{(n - 1) \int_M \|\mathrm{grad}\, h\|^2 \, dV_g}
  \int_M \mathrm{Ric}_M(\mathrm{grad}\, h, \mathrm{grad}\, h) \, dV_g.$$ -/
theorem vectorFieldEnergy_mgradient_ge (hn : 2 ≤ Module.finrank ℝ E)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hne : ∃ x : M, mgradient I h x ≠ 0) :
    (1 / (((Module.finrank ℝ E : ℝ) - 1) * vectorFieldL2NormSq I (mgradient I h))) *
        ∫ x, (CovariantDerivative.leviCivitaConnection I M).ricciTensor x
          (mgradient I h x) (mgradient I h x) ∂TauCeti.riemannianVolume I M ≤
      vectorFieldEnergy I (mgradient I h) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    convert (inferInstance : IsManifold I ∞ M); simp
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let μ := TauCeti.riemannianVolume I M
  let n : ℝ := Module.finrank ℝ E
  let b : ∀ x : M, OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    fun x ↦ stdOrthonormalBasis ℝ (TangentSpace I x)
  have hh_succ : ContMDiff I 𝓘(ℝ) ((∞ : ℕ∞ω) + 1) h := by simpa using hh
  have hbochner := integral_sum_hessian_sq_add_ricci hh (HasCompactSupport.of_compactSpace h) b
  have hgrad_cd : CMDiff ∞ (T% (mgradient I h)) := contMDiff_mgradient hh_succ
  have hgrad_cont : Continuous (T% (mgradient I h)) := hgrad_cd.continuous
  have hL2_pos : 0 < vectorFieldL2NormSq I (mgradient I h) :=
    vectorFieldL2NormSq_pos I hgrad_cont hne
  have hn1 : 0 < n - 1 := by
    dsimp [n]
    have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
    linarith
  have hhess_eq : ∀ x : M,
      (∑ i, ∑ j, hessian I h x (b x i) (b x j) ^ 2) =
        tensorSqNorm I (fun y ↦ ((leviCivitaConnection I M) (mgradient I h) y).toLinearMap) x := by
    intro x
    rw [← hessianSqNorm_eq_sum_of_orthonormalBasis I h x (b x),
      tensorSqNorm_leviCivita_mgradient_eq_hessianSqNorm]
  have hH_int : Integrable (fun x ↦ tensorSqNorm I
      (fun y ↦ ((leviCivitaConnection I M) (mgradient I h) y).toLinearMap) x) μ :=
    (continuous_tensorSqNorm_leviCivita I hgrad_cd).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hL_cont : Continuous (laplaceBeltrami I h) :=
    (contMDiff_laplaceBeltrami (n := 0) (m := ∞) (k := ∞) (by simp) (by simp)
      (hh.of_le (WithTop.coe_le_coe.mpr le_top))).continuous
  have hL_int : Integrable (fun x ↦ laplaceBeltrami I h x ^ 2) μ :=
    (hL_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRic_int : Integrable (fun x ↦
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x
        (mgradient I h x) (mgradient I h x)) μ := by
    have hcomb := integrable_sum_hessian_sq_add_ricci hh (HasCompactSupport.of_compactSpace h) b
    simp_rw [hhess_eq] at hcomb
    exact (hcomb.sub hH_int).congr (Filter.Eventually.of_forall fun x ↦ add_sub_cancel_left _ _)
  have hpt_le : ∀ x : M, laplaceBeltrami I h x ^ 2 ≤
      n * tensorSqNorm I
        (fun y ↦ ((leviCivitaConnection I M) (mgradient I h) y).toLinearMap) x := by
    intro x
    have h1 := laplaceBeltrami_sq_le_finrank_mul_sum_hessian_sq h x (b x)
    rw [hhess_eq x] at h1
    exact h1
  have hint_le : ∫ x, laplaceBeltrami I h x ^ 2 ∂μ ≤
      n * vectorFieldDirichletEnergy I (mgradient I h) := by
    rw [vectorFieldDirichletEnergy_def, ← integral_const_mul]
    exact integral_mono hL_int (hH_int.const_mul n) hpt_le
  simp_rw [hhess_eq] at hbochner
  rw [integral_add hH_int hRic_int] at hbochner
  have hric_bound : ∫ x, (CovariantDerivative.leviCivitaConnection I M).ricciTensor x
      (mgradient I h x) (mgradient I h x) ∂μ ≤
      (n - 1) * vectorFieldDirichletEnergy I (mgradient I h) := by
    have hE : ∫ x, tensorSqNorm I
        (fun y ↦ ((leviCivitaConnection I M) (mgradient I h) y).toLinearMap) x ∂μ =
        vectorFieldDirichletEnergy I (mgradient I h) := rfl
    linarith
  rw [vectorFieldEnergy_def, one_div, inv_mul_eq_div,
    div_le_div_iff₀ (mul_pos hn1 hL2_pos) hL2_pos]
  nlinarith

/-- **Equality rigidity in the gradient energy bound.** Under $\mathrm{Ric}_M \ge (n - 1) k g$
(`n ≥ 2`), if a smooth gradient vector field $V = \mathrm{grad}\, h \ne 0$ attains $F(V) = k$,
then $(\Delta h)^2 = n |\mathrm{Hess}\, h|_{\mathrm{HS}}^2$ and
$\mathrm{Ric}_M(\mathrm{grad}\, h, \mathrm{grad}\, h) = (n - 1) k \|\mathrm{grad}\, h\|^2$
pointwise on `M`. -/
theorem laplaceBeltrami_sq_eq_of_vectorFieldEnergy_mgradient_eq (hn : 2 ≤ Module.finrank ℝ E)
    {k : ℝ} {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hne : ∃ x : M, mgradient I h x ≠ 0)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v)
    (heq : vectorFieldEnergy I (mgradient I h) = k) :
    (∀ x : M, laplaceBeltrami I h x ^ 2 =
        (Module.finrank ℝ E : ℝ) * hessianSqNorm I h x) ∧
      (∀ x : M, (CovariantDerivative.leviCivitaConnection I M).ricciTensor x
        (mgradient I h x) (mgradient I h x) =
        ((Module.finrank ℝ E : ℝ) - 1) * k * ‖mgradient I h x‖ ^ 2) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    convert (inferInstance : IsManifold I ∞ M); simp
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let μ := TauCeti.riemannianVolume I M
  let n : ℝ := Module.finrank ℝ E
  let b : ∀ x : M, OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    fun x ↦ stdOrthonormalBasis ℝ (TangentSpace I x)
  have hh_succ : ContMDiff I 𝓘(ℝ) ((∞ : ℕ∞ω) + 1) h := by simpa using hh
  have hbochner := integral_sum_hessian_sq_add_ricci hh (HasCompactSupport.of_compactSpace h) b
  have hgrad_cd : CMDiff ∞ (T% (mgradient I h)) := contMDiff_mgradient hh_succ
  have hgrad_cont : Continuous (T% (mgradient I h)) := hgrad_cd.continuous
  have hL2_pos : 0 < vectorFieldL2NormSq I (mgradient I h) :=
    vectorFieldL2NormSq_pos I hgrad_cont hne
  have hE_eq : vectorFieldDirichletEnergy I (mgradient I h) =
      k * vectorFieldL2NormSq I (mgradient I h) := by
    rw [vectorFieldEnergy_def, div_eq_iff hL2_pos.ne'] at heq
    exact heq
  have hn1 : 0 < n - 1 := by
    dsimp [n]
    have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
    linarith
  have hhess_eq : ∀ x : M,
      (∑ i, ∑ j, hessian I h x (b x i) (b x j) ^ 2) = hessianSqNorm I h x := fun x ↦
    (hessianSqNorm_eq_sum_of_orthonormalBasis I h x (b x)).symm
  have hH_cont : Continuous (hessianSqNorm I h) := by
    have hts : hessianSqNorm I h =
        fun x ↦ tensorSqNorm I
          (fun y ↦ ((leviCivitaConnection I M) (mgradient I h) y).toLinearMap) x :=
      funext fun x ↦ (tensorSqNorm_leviCivita_mgradient_eq_hessianSqNorm I h x).symm
    rw [hts]
    exact continuous_tensorSqNorm_leviCivita I hgrad_cd
  have hL_cont : Continuous (laplaceBeltrami I h) :=
    (contMDiff_laplaceBeltrami (n := 0) (m := ∞) (k := ∞) (by simp) (by simp)
      (hh.of_le (WithTop.coe_le_coe.mpr le_top))).continuous
  have hH_int : Integrable (hessianSqNorm I h) μ :=
    hH_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hL_int : Integrable (fun x ↦ laplaceBeltrami I h x ^ 2) μ :=
    (hL_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hN_int : Integrable (fun x ↦ ‖mgradient I h x‖ ^ 2) μ :=
    (hgrad_cont.norm_bundle.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hRic_int : Integrable (fun x ↦
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x
        (mgradient I h x) (mgradient I h x)) μ := by
    have hcomb := integrable_sum_hessian_sq_add_ricci hh (HasCompactSupport.of_compactSpace h) b
    simp_rw [hhess_eq] at hcomb
    exact (hcomb.sub hH_int).congr (Filter.Eventually.of_forall fun x ↦ add_sub_cancel_left _ _)
  have hD1_nonneg : ∀ x : M, 0 ≤ n * hessianSqNorm I h x - laplaceBeltrami I h x ^ 2 := by
    intro x
    have h1 := laplaceBeltrami_sq_le_finrank_mul_sum_hessian_sq h x (b x)
    rw [hhess_eq x] at h1
    dsimp [n]
    linarith
  have hD2_nonneg : ∀ x : M, 0 ≤
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x
        (mgradient I h x) (mgradient I h x) - (n - 1) * k * ‖mgradient I h x‖ ^ 2 := by
    intro x
    have h1 := hRic x (mgradient I h x)
    dsimp [n]
    linarith
  have hD1_cont : Continuous (fun x ↦ n * hessianSqNorm I h x - laplaceBeltrami I h x ^ 2) :=
    (continuous_const.mul hH_cont).sub (hL_cont.pow 2)
  have hD2_cont : Continuous (fun x ↦
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x
        (mgradient I h x) (mgradient I h x) - (n - 1) * k * ‖mgradient I h x‖ ^ 2) := by
    have hcomb : Continuous (fun x ↦ hessianSqNorm I h x +
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x
          (mgradient I h x) (mgradient I h x)) := by
      have : (fun x ↦ hessianSqNorm I h x +
          (CovariantDerivative.leviCivitaConnection I M).ricciTensor x
            (mgradient I h x) (mgradient I h x)) =
          fun x ↦ (1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖mgradient I h y‖ ^ 2) x -
            inner ℝ (mgradient I (laplaceBeltrami I h) x) (mgradient I h x) := by
        ext x
        have hb := laplaceBeltrami_norm_sq_mgradient hh x (b x)
        rw [hhess_eq x, ← inner_mgradient] at hb
        linarith
      rw [this]
      have hN_cd : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ‖mgradient I h y‖ ^ 2) := by
        simpa only [real_inner_self_eq_norm_sq] using
          contMDiff_inner_mgradient (n := ∞) hh_succ hh_succ
      have hL_cd : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I h) :=
        contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hh
      have hL_succ : ContMDiff I 𝓘(ℝ) ((∞ : ℕ∞ω) + 1) (laplaceBeltrami I h) := by
        simpa using hL_cd
      exact (continuous_const.mul
          (contMDiff_laplaceBeltrami (n := 0) (m := ∞) (k := ∞)
            (by simp) (by simp) (hN_cd.of_le (WithTop.coe_le_coe.mpr le_top))).continuous).sub
        (contMDiff_inner_mgradient (n := ∞) hL_succ hh_succ).continuous
    exact ((hcomb.sub hH_cont).sub
      ((continuous_const (y := (n - 1) * k)).mul (hgrad_cont.norm_bundle.pow 2))).congr
      fun x ↦ by dsimp [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; ring
  simp_rw [hhess_eq] at hbochner
  rw [integral_add hH_int hRic_int] at hbochner
  have hH_val : ∫ x, hessianSqNorm I h x ∂μ = vectorFieldDirichletEnergy I (mgradient I h) := by
    rw [vectorFieldDirichletEnergy_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (tensorSqNorm_leviCivita_mgradient_eq_hessianSqNorm I h x).symm
  have hint_D1 : ∫ x, (n * hessianSqNorm I h x - laplaceBeltrami I h x ^ 2) ∂μ =
      n * vectorFieldDirichletEnergy I (mgradient I h) - ∫ x, laplaceBeltrami I h x ^ 2 ∂μ := by
    rw [integral_sub (hH_int.const_mul n) hL_int, integral_const_mul, hH_val]
  have hint_D2 : ∫ x, ((CovariantDerivative.leviCivitaConnection I M).ricciTensor x
        (mgradient I h x) (mgradient I h x) - (n - 1) * k * ‖mgradient I h x‖ ^ 2) ∂μ =
      ∫ x, (CovariantDerivative.leviCivitaConnection I M).ricciTensor x
        (mgradient I h x) (mgradient I h x) ∂μ -
      (n - 1) * k * vectorFieldL2NormSq I (mgradient I h) := by
    rw [integral_sub hRic_int (hN_int.const_mul _), integral_const_mul, vectorFieldL2NormSq_def]
  have hsum_zero : ∫ x, (n * hessianSqNorm I h x - laplaceBeltrami I h x ^ 2) ∂μ +
      ∫ x, ((CovariantDerivative.leviCivitaConnection I M).ricciTensor x
        (mgradient I h x) (mgradient I h x) - (n - 1) * k * ‖mgradient I h x‖ ^ 2) ∂μ = 0 := by
    rw [hint_D1, hint_D2]
    dsimp only [μ] at *
    have hE_mul : n * vectorFieldDirichletEnergy I (mgradient I h) =
        (n - 1) * k * vectorFieldL2NormSq I (mgradient I h) +
          vectorFieldDirichletEnergy I (mgradient I h) := by
      rw [hE_eq]; ring
    linarith [hbochner, hH_val, hE_mul]
  have hD1_int_nonneg : 0 ≤ ∫ x, (n * hessianSqNorm I h x - laplaceBeltrami I h x ^ 2) ∂μ :=
    integral_nonneg hD1_nonneg
  have hD2_int_nonneg : 0 ≤ ∫ x, ((CovariantDerivative.leviCivitaConnection I M).ricciTensor x
        (mgradient I h x) (mgradient I h x) - (n - 1) * k * ‖mgradient I h x‖ ^ 2) ∂μ :=
    integral_nonneg hD2_nonneg
  have hD1_int_zero : ∫ x, (n * hessianSqNorm I h x - laplaceBeltrami I h x ^ 2) ∂μ = 0 := by
    linarith
  have hD2_int_zero : ∫ x, ((CovariantDerivative.leviCivitaConnection I M).ricciTensor x
        (mgradient I h x) (mgradient I h x) - (n - 1) * k * ‖mgradient I h x‖ ^ 2) ∂μ = 0 := by
    linarith
  have hD1_zero := congrFun (Measure.eq_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg hD1_nonneg
      ((hH_int.const_mul n).sub hL_int)).1 hD1_int_zero) hD1_cont continuous_zero)
  have hD2_zero := congrFun (Measure.eq_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg hD2_nonneg
      (hRic_int.sub (hN_int.const_mul _))).1 hD2_int_zero) hD2_cont continuous_zero)
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have hx := hD1_zero x
    dsimp [n] at hx ⊢
    linarith
  · have hx := hD2_zero x
    dsimp [n] at hx ⊢
    linarith

end GradientEnergy

end Riemannian

end
