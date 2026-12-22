/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.ConformalKahler
public import TauCeti.Geometry.Manifold.Riemannian.Bochner.Integral

import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hessian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Kähler Lichnerowicz–Matsushima Identity

Pointwise divergence identity for `∇_{K_f} K_f` (`K_f = J(∇f)`) and the integrated Kähler
Lichnerowicz–Matsushima identity
`∫ (Δ f)² dV = (1/2) ∫ |H⁻(f)|² dV + 2 ∫ Ric(∇f, ∇f) dV`
on compact boundaryless Kähler manifolds, yielding:
1. Triviality of `ker((1/2) Δ_t + t)` when `Ric > t g`.
2. Matsushima characterization `Δ f + 2 f = 0 ↔ J.IsKillingPotential f ∧ ∫ f dV = 0`
   when `Ric = g`.
-/

@[expose] public section
noncomputable section

open Bundle ContMDiffSection CovariantDerivative FiberBundle Filter MeasureTheory Set VectorField
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace TauCeti
namespace BandoMabuchi

/-! ### Part 1: Kähler Lichnerowicz–Matsushima identity -/

section KahlerLichnerowicz

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {J : SmoothAlmostComplexStructure I M}

omit [T2Space M] in
theorem leviCivita_apply_J_local (hJ : J.IsKahlerStructure)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    leviCivitaConnection I M (fun y ↦ J y (Y y)) x u =
      J x (leviCivitaConnection I M Y x u) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hhom := (leviCivitaConnection I M).hom_apply (leviCivitaConnection I M) hJm hY u
  rw [hJ.leviCivita_hom_eq_zero] at hhom
  change (0 : TangentSpace I x) = leviCivitaConnection I M (fun y ↦ J y (Y y)) x u -
    J x (leviCivitaConnection I M Y x u) at hhom
  exact sub_eq_zero.mp hhom.symm

private theorem secondCovariantDerivative_applyField_eq (hJ : J.IsKahlerStructure)
    {S : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} (x : M) (u v : TangentSpace I x) :
    let cov := leviCivitaConnection I M
    cov.secondCovariantDerivative cov (PaperLib.SmoothAlmostComplexStructure.applyField J S) x u v =
      J x (cov.secondCovariantDerivative cov S x u v) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro cov
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hS : CMDiff ∞ (T% ⇑S) := S.contMDiff
  have hJS : CMDiff ∞ (T% ⇑(PaperLib.SmoothAlmostComplexStructure.applyField J S)) :=
    (PaperLib.SmoothAlmostComplexStructure.applyField J S).contMDiff
  rw [cov.secondCovariantDerivative_apply cov hJS x hY u,
    cov.secondCovariantDerivative_apply cov hS x hY u]
  have h1 : (fun y ↦ cov (PaperLib.SmoothAlmostComplexStructure.applyField J S) y (Y y)) =
    fun y ↦ J y (cov S y (Y y)) := by
    funext y
    rw [PaperLib.SmoothAlmostComplexStructure.coe_applyField]
    exact leviCivita_apply_J_local hJ (hS.mdifferentiableAt (by simp)) (Y y)
  have hcovSY : CMDiff ∞ (T% (fun y ↦ cov S y (Y y))) := cov.contMDiff_apply hY hS
  have h2 : cov (PaperLib.SmoothAlmostComplexStructure.applyField J S) x (cov Y x u) =
    J x (cov S x (cov Y x u)) := by
    rw [PaperLib.SmoothAlmostComplexStructure.coe_applyField]
    exact leviCivita_apply_J_local hJ (hS.mdifferentiableAt (by simp)) (cov Y x u)
  rw [h1, leviCivita_apply_J_local hJ (hcovSY.mdifferentiableAt (by simp)) u, h2]
  exact ((J.toEndomorphism x).map_sub _ _).symm

/-- Trace of a symmetric operator composed with skew-adjoint `J` vanishes:
`∑_i ⟪J (∇²(∇f)(w, b_i)), b_i⟫ = 0`. -/
private theorem sum_inner_J_secondCovariantDerivative_mgradient_eq_zero
    (hJ : J.IsKahlerStructure) (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (w : TangentSpace I x) :
    let cov := leviCivitaConnection I M
    ∑ i, ⟪J x (cov.secondCovariantDerivative cov (Manifold.mgradient I f) x w (b i)), b i⟫_ℝ =
      0 := by
  intro cov
  set L : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    cov.secondCovariantDerivative cov (Manifold.mgradient I f) x w
  have hsymm (u v : TangentSpace I x) : ⟪L u, v⟫_ℝ = ⟪L v, u⟫_ℝ :=
    Manifold.inner_secondCovariantDerivative_mgradient_comm f.contMDiff x w u v
  have hexp (i : ι) : ⟪J x (L (b i)), b i⟫_ℝ = -∑ j, ⟪L (b i), b j⟫_ℝ * ⟪b j, J x (b i)⟫_ℝ := by
    rw [hJ.isRiemannianHermitian.inner_apply_left, ← b.sum_inner_mul_inner (L (b i)) (J x (b i))]
  have hS : ∑ i, ⟪J x (L (b i)), b i⟫_ℝ = -∑ i, ⟪J x (L (b i)), b i⟫_ℝ := by
    calc
      ∑ i, ⟪J x (L (b i)), b i⟫_ℝ
        = -∑ i, ∑ j, ⟪L (b i), b j⟫_ℝ * ⟪b j, J x (b i)⟫_ℝ := by
            simp_rw [hexp, Finset.sum_neg_distrib]
      _ = -∑ j, ∑ i, ⟪L (b i), b j⟫_ℝ * ⟪b j, J x (b i)⟫_ℝ := by
            rw [Finset.sum_comm]
      _ = -∑ j, ∑ i, -(⟪L (b j), b i⟫_ℝ * ⟪b i, J x (b j)⟫_ℝ) := by
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hsymm (b i) (b j), hJ.isRiemannianHermitian.inner_apply_right x (b j) (b i),
              real_inner_comm (J x (b j)) (b i)]
            ring
      _ = ∑ j, ∑ i, ⟪L (b j), b i⟫_ℝ * ⟪b i, J x (b j)⟫_ℝ := by
            simp_rw [Finset.sum_neg_distrib, neg_neg]
      _ = -∑ j, ⟪J x (L (b j)), b j⟫_ℝ := by
            simp_rw [hexp, Finset.sum_neg_distrib, neg_neg]
  linarith

omit [T2Space M] in
/-- Pointwise identity for the quadratic Hessian contraction in `div(∇_K K)`:
`∑_i ⟪∇_{∇_{b_i} K} K, b_i⟫ = -∑_{i, j} Hess f(b_i, b_j) * Hess f(J b_i, J b_j)`. -/
private theorem sum_inner_cov_cov_rotatedGradient_eq
    (hJ : J.IsKahlerStructure) (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    let cov := leviCivitaConnection I M
    let K := J.rotatedGradient f
    ∑ i, ⟪cov K x (cov K x (b i)), b i⟫_ℝ =
      -∑ i, ∑ j, Manifold.hessian I f x (b i) (b j) *
        Manifold.hessian I f x (J x (b i)) (J x (b j)) := by
  intro cov K
  set A : TangentSpace I x →L[ℝ] TangentSpace I x := cov (Manifold.mgradient I f) x
  have hK_eq (u : TangentSpace I x) : cov K x u = J x (A u) :=
    J.leviCivitaConnection_rotatedGradient hJ f x u
  have hA_symm (u v : TangentSpace I x) : ⟪A u, v⟫_ℝ = ⟪A v, u⟫_ℝ := by
    simpa only [I.hessian_eq_inner_leviCivitaConnection_mgradient] using
      Manifold.hessian_symm x (f.contMDiff.contMDiffAt.of_le (by simp)) u v
  have hterm (i : ι) : ⟪cov K x (cov K x (b i)), b i⟫_ℝ = -⟪J x (A (b i)), A (J x (b i))⟫_ℝ := by
    rw [hK_eq, hK_eq, hJ.isRiemannianHermitian.inner_apply_left, hA_symm, real_inner_comm]
  have hrhs (i : ι) :
      ∑ j, Manifold.hessian I f x (b i) (b j) *
          Manifold.hessian I f x (J x (b i)) (J x (b j)) =
        ⟪J x (A (b i)), A (J x (b i))⟫_ℝ := by
    calc
      ∑ j, Manifold.hessian I f x (b i) (b j) *
          Manifold.hessian I f x (J x (b i)) (J x (b j))
        = ∑ j, ⟪A (b i), b j⟫_ℝ * ⟪-J x (A (J x (b i))), b j⟫_ℝ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [I.hessian_eq_inner_leviCivitaConnection_mgradient, A]
            rw [hJ.isRiemannianHermitian.inner_apply_right, inner_neg_left]
      _ = ⟪A (b i), -J x (A (J x (b i)))⟫_ℝ := by
            rw [← b.sum_inner_mul_inner (A (b i)) (-J x (A (J x (b i))))]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [real_inner_comm (b j) (-J x (A (J x (b i))))]
      _ = ⟪J x (A (b i)), A (J x (b i))⟫_ℝ := by
            rw [inner_neg_right, hJ.isRiemannianHermitian.inner_apply_right, neg_neg]
  simp_rw [hterm, hrhs, Finset.sum_neg_distrib]

/-- **Pointwise divergence identity for `∇_{K_f} K_f`**: on any Kähler manifold `(M, g, J)` with
`K_f = J(∇f)`, in every orthonormal basis `b` of `T_x M`,
`div(∇_{K_f} K_f)(x) = Ric(∇f, ∇f) - ∑_{i, j} Hess f(b_i, b_j) * Hess f(J b_i, J b_j)`. -/
theorem divergence_leviCivitaConnection_rotatedGradient_self
    (hJ : J.IsKahlerStructure) (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    let cov := leviCivitaConnection I M
    let K := J.rotatedGradient f
    Manifold.divergence I (fun y ↦ cov K y (K y)) x =
      cov.ricciTensor x (Manifold.mgradient I f x) (Manifold.mgradient I f x) -
        ∑ i, ∑ j, Manifold.hessian I f x (b i) (b j) *
          Manifold.hessian I f x (J x (b i)) (J x (b j)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro cov K
  have hG : CMDiff ∞ (T% (Manifold.mgradient I f)) := Manifold.contMDiff_mgradient f.contMDiff
  have hK : CMDiff ∞ (T% ⇑K) := K.contMDiff
  have ht : cov.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero cov).2 (torsion_leviCivitaConnection_eq_zero I)
  rw [Manifold.divergence_eq_sum_inner I _ x b]
  have hsplit (i : ι) :
      ⟪(leviCivitaConnection I M) (fun y ↦ cov K y (K y)) x (b i), b i⟫_ℝ =
        ⟪cov.secondCovariantDerivative cov K x (b i) (K x), b i⟫_ℝ +
          ⟪cov K x (cov K x (b i)), b i⟫_ℝ := by
    have h2 := cov.secondCovariantDerivative_apply cov hK x hK (b i)
    have heq : cov (fun y ↦ cov K y (K y)) x (b i) =
        cov.secondCovariantDerivative cov K x (b i) (K x) + cov K x (cov K x (b i)) :=
      eq_add_of_sub_eq h2.symm
    change ⟪cov (fun y ↦ cov K y (K y)) x (b i), b i⟫_ℝ = _
    rw [heq, inner_add_left]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, sum_inner_cov_cov_rotatedGradient_eq hJ f x b, sub_eq_add_neg]
  congr 1
  have hterm1 (i : ι) :
      ⟪cov.secondCovariantDerivative cov K x (b i) (K x), b i⟫_ℝ =
        ⟪J x (cov.secondCovariantDerivative cov (Manifold.mgradient I f) x (K x) (b i)), b i⟫_ℝ +
          ⟪b i, cov.curvatureTensor x (b i) (K x) (K x)⟫_ℝ := by
    set S := SmoothAlmostComplexStructure.smoothGradientSection (I := I) f
    have hJ2 := secondCovariantDerivative_applyField_eq hJ (S := S) x (b i) (K x)
    have hR := cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov ht hG x (b i) (K x)
    have hswap : cov.secondCovariantDerivative cov (Manifold.mgradient I f) x (b i) (K x) =
        cov.secondCovariantDerivative cov (Manifold.mgradient I f) x (K x) (b i) +
          cov.curvatureTensor x (b i) (K x) (Manifold.mgradient I f x) :=
      eq_add_of_sub_eq' hR
    have hScoe : (⇑S : ∀ y, TangentSpace I y) = Manifold.mgradient I f := rfl
    have hKcoe : K x = J x (Manifold.mgradient I f x) :=
      J.rotatedGradient_apply f x
    have hJS : PaperLib.SmoothAlmostComplexStructure.applyField J S = K := rfl
    rw [hJS] at hJ2
    rw [hJ2, hScoe, hswap]
    dsimp only
    have hcurv := hJ.curvatureTensor_apply_right x (b i) (K x) (Manifold.mgradient I f x)
    dsimp only at hcurv hKcoe
    rw [(J.toEndomorphism x).map_add, inner_add_left, ← hcurv, ← hKcoe, real_inner_comm _ (b i)]
  simp_rw [hterm1]
  rw [Finset.sum_add_distrib,
    sum_inner_J_secondCovariantDerivative_mgradient_eq_zero hJ f x b (K x), zero_add,
    ← cov.ricciTensor_eq_sum_inner x b (K x) (K x), J.rotatedGradient_apply]
  exact hJ.ricciTensor_apply_apply x (Manifold.mgradient I f x) (Manifold.mgradient I f x)

/-- Orthogonal invariance of the Hilbert–Schmidt Hessian norm under `J`:
`∑_{i, j} Hess f(J b_i, J b_j)² = ∑_{i, j} Hess f(b_i, b_j)²`. -/
private theorem sum_hessian_J_sq_eq (hJ : J.IsKahlerStructure) (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, ∑ j, Manifold.hessian I f x (J x (b i)) (J x (b j)) ^ 2 =
      ∑ i, ∑ j, Manifold.hessian I f x (b i) (b j) ^ 2 := by
  let eJ : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I x :=
    { toLinearEquiv :=
        { toFun := fun v ↦ J x v
          map_add' := (J.toEndomorphism x).map_add
          map_smul' := (J.toEndomorphism x).map_smul
          invFun := fun v ↦ -(J x v)
          left_inv := fun v ↦ by simp only [J.apply_apply, _root_.neg_neg]
          right_inv := fun v ↦ by
            change J.toEndomorphism x (-(J.toEndomorphism x v)) = v
            rw [map_neg]; simp only [J.apply_apply, _root_.neg_neg] }
      norm_map' := hJ.isRiemannianHermitian.norm_apply x }
  let bJ : OrthonormalBasis ι ℝ (TangentSpace I x) := b.map eJ
  have hbJ (i : ι) : bJ i = J x (b i) := rfl
  have h1 := Manifold.laplaceBeltrami_norm_sq_mgradient f.contMDiff x b
  have h2 := Manifold.laplaceBeltrami_norm_sq_mgradient f.contMDiff x bJ
  simp_rw [hbJ] at h2
  linarith

/-- Pointwise continuity expression for `(1/2) |H⁻(f)|²` via smooth scalar invariants. -/
private theorem half_sum_hessian_sub_J_sq_eq (hJ : J.IsKahlerStructure)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    let cov := leviCivitaConnection I M
    let K := J.rotatedGradient f
    (2⁻¹ : ℝ) * ∑ i, ∑ j,
        (Manifold.hessian I f x (b i) (b j) -
          Manifold.hessian I f x (J x (b i)) (J x (b j))) ^ 2 =
      ((∑ i, ∑ j, Manifold.hessian I f x (b i) (b j) ^ 2) +
          cov.ricciTensor x (Manifold.mgradient I f x) (Manifold.mgradient I f x)) +
        Manifold.divergence I (fun y ↦ cov K y (K y)) x -
        2 * cov.ricciTensor x (Manifold.mgradient I f x) (Manifold.mgradient I f x) := by
  intro cov K
  have hexp : ∑ i, ∑ j,
      (Manifold.hessian I f x (b i) (b j) -
        Manifold.hessian I f x (J x (b i)) (J x (b j))) ^ 2 =
      (∑ i, ∑ j, Manifold.hessian I f x (b i) (b j) ^ 2) +
        (∑ i, ∑ j, Manifold.hessian I f x (J x (b i)) (J x (b j)) ^ 2) -
        2 * ∑ i, ∑ j, Manifold.hessian I f x (b i) (b j) *
          Manifold.hessian I f x (J x (b i)) (J x (b j)) := by
    have hsub (i j : ι) :
        (Manifold.hessian I f x (b i) (b j) -
          Manifold.hessian I f x (J x (b i)) (J x (b j))) ^ 2 =
        Manifold.hessian I f x (b i) (b j) ^ 2 +
          Manifold.hessian I f x (J x (b i)) (J x (b j)) ^ 2 -
          2 * (Manifold.hessian I f x (b i) (b j) *
            Manifold.hessian I f x (J x (b i)) (J x (b j))) := by ring
    simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, sum_hessian_J_sq_eq hJ f x b,
    divergence_leviCivitaConnection_rotatedGradient_self hJ f x b]
  ring

private theorem contMDiff_ricciTensor_mgradient (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ContMDiff I 𝓘(ℝ) 0 (fun x ↦ (leviCivitaConnection I M).ricciTensor x
      (Manifold.mgradient I f x) (Manifold.mgradient I f x)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (Manifold.mgradient I f)) := Manifold.contMDiff_mgradient f.contMDiff
  exact fun x ↦
    ((leviCivitaConnection I M).contMDiffAt_ricciTensor_apply hG.contMDiffAt hG.contMDiffAt).of_le
      (by simp)

section CompactKahlerLichnerowicz

variable [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Integrated Kähler Lichnerowicz–Matsushima identity**: on any compact boundaryless Kähler
manifold `(M, g, J)` and smooth `f : C^∞(M, ℝ)`, in any family of pointwise orthonormal bases `b`,
`∫ (Δ f)² dV = (1/2) ∫ ∑_{i, j} (Hess f(b_i, b_j) - Hess f(J b_i, J b_j))² dV +
  2 ∫ Ric(∇f, ∇f) dV`. -/
theorem integral_laplaceBeltrami_sq_eq_kahler (hJ : J.IsKahlerStructure)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) {ι : Type*} [Fintype ι]
    (b : ∀ x : M, OrthonormalBasis ι ℝ (TangentSpace I x)) :
    let cov := leviCivitaConnection I M
    ∫ x, Manifold.laplaceBeltrami I f x ^ 2 ∂riemannianVolume I M =
      (2⁻¹ : ℝ) * ∫ x, (∑ i, ∑ j,
        (Manifold.hessian I f x (b x i) (b x j) -
          Manifold.hessian I f x (J x (b x i)) (J x (b x j))) ^ 2) ∂riemannianVolume I M +
        2 * ∫ x, cov.ricciTensor x (Manifold.mgradient I f x) (Manifold.mgradient I f x)
          ∂riemannianVolume I M := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro cov
  set μ := riemannianVolume I M
  set K := J.rotatedGradient f
  set W : Π y : M, TangentSpace I y := fun y ↦ cov K y (K y)
  have hW : CMDiff ∞ (T% W) := cov.contMDiff_apply K.contMDiff K.contMDiff
  have hdiv_zero : ∫ x, Manifold.divergence I W x ∂μ = 0 :=
    Manifold.integral_divergence_eq_zero (hW.of_le (by simp)) (HasCompactSupport.of_compactSpace _)
  have hdiv_int : Integrable (fun x ↦ Manifold.divergence I W x) μ :=
    Manifold.integrable_divergence (hW.of_le (by simp)) (HasCompactSupport.of_compactSpace _)
  have hboch_int : Integrable (fun x ↦ (∑ i, ∑ j, Manifold.hessian I f x (b x i) (b x j) ^ 2) +
      cov.ricciTensor x (Manifold.mgradient I f x) (Manifold.mgradient I f x)) μ :=
    Manifold.integrable_sum_hessian_sq_add_ricci f.contMDiff (HasCompactSupport.of_compactSpace _) b
  have hboch := Manifold.integral_sum_hessian_sq_add_ricci f.contMDiff
    (HasCompactSupport.of_compactSpace _) b
  have hric_int : Integrable (fun x ↦ cov.ricciTensor x (Manifold.mgradient I f x)
      (Manifold.mgradient I f x)) μ :=
    (contMDiff_ricciTensor_mgradient f).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcomb : ∫ x, ((2⁻¹ : ℝ) * ∑ i, ∑ j,
      (Manifold.hessian I f x (b x i) (b x j) -
        Manifold.hessian I f x (J x (b x i)) (J x (b x j))) ^ 2) ∂μ =
      ∫ x, Manifold.laplaceBeltrami I f x ^ 2 ∂μ -
        2 * ∫ x, cov.ricciTensor x (Manifold.mgradient I f x) (Manifold.mgradient I f x) ∂μ := by
    have hpt : (fun x ↦ (2⁻¹ : ℝ) * ∑ i, ∑ j,
        (Manifold.hessian I f x (b x i) (b x j) -
          Manifold.hessian I f x (J x (b x i)) (J x (b x j))) ^ 2) =
        fun x ↦ (((∑ i, ∑ j, Manifold.hessian I f x (b x i) (b x j) ^ 2) +
          cov.ricciTensor x (Manifold.mgradient I f x) (Manifold.mgradient I f x)) +
          Manifold.divergence I W x) -
          2 * cov.ricciTensor x (Manifold.mgradient I f x) (Manifold.mgradient I f x) :=
      funext fun x ↦ half_sum_hessian_sub_J_sq_eq hJ f x (b x)
    have hboch_div_int : Integrable (fun x ↦
        ((∑ i, ∑ j, Manifold.hessian I f x (b x i) (b x j) ^ 2) +
          cov.ricciTensor x (Manifold.mgradient I f x) (Manifold.mgradient I f x)) +
          Manifold.divergence I W x) μ := hboch_int.add hdiv_int
    rw [hpt, integral_sub hboch_div_int (hric_int.const_mul 2),
      integral_add hboch_int hdiv_int, integral_const_mul, hboch, hdiv_zero, add_zero]
  rw [integral_const_mul] at hcomb
  linarith

/-- The Kähler Lichnerowicz inequality: `2 ∫ Ric(∇f, ∇f) dV ≤ ∫ (Δ f)² dV`. -/
theorem two_mul_integral_ricciTensor_mgradient_le_integral_laplaceBeltrami_sq
    (hJ : J.IsKahlerStructure) (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    2 * ∫ x, (leviCivitaConnection I M).ricciTensor x
        (Manifold.mgradient I f x) (Manifold.mgradient I f x) ∂riemannianVolume I M ≤
      ∫ x, Manifold.laplaceBeltrami I f x ^ 2 ∂riemannianVolume I M := by
  let b : ∀ x : M, OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    fun x ↦ stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [integral_laplaceBeltrami_sq_eq_kahler hJ f b]
  have hnn : 0 ≤ ∫ x, (∑ i, ∑ j,
      (Manifold.hessian I f x (b x i) (b x j) -
        Manifold.hessian I f x (J x (b x i)) (J x (b x j))) ^ 2) ∂riemannianVolume I M :=
    integral_nonneg fun x ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  linarith

omit [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem continuous_half_sum_hessian_sub_J_sq (hJ : J.IsKahlerStructure)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) {ι : Type*} [Fintype ι]
    (b : ∀ x : M, OrthonormalBasis ι ℝ (TangentSpace I x)) :
    Continuous (fun x ↦ (2⁻¹ : ℝ) * ∑ i, ∑ j,
      (Manifold.hessian I f x (b x i) (b x j) -
        Manifold.hessian I f x (J x (b x i)) (J x (b x j))) ^ 2) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := leviCivitaConnection I M
  set K := J.rotatedGradient f
  set W : Π y : M, TangentSpace I y := fun y ↦ cov K y (K y)
  have hW : CMDiff ∞ (T% W) := cov.contMDiff_apply K.contMDiff K.contMDiff
  have hN : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ‖Manifold.mgradient I f y‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using
      Manifold.contMDiff_inner_mgradient (n := ∞) f.contMDiff f.contMDiff
  have hL : ContMDiff I 𝓘(ℝ) ∞ (Manifold.laplaceBeltrami I f) :=
    Manifold.contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) f.contMDiff
  have hΔN : Continuous (Manifold.laplaceBeltrami I (fun y ↦ ‖Manifold.mgradient I f y‖ ^ 2)) :=
    (Manifold.contMDiff_laplaceBeltrami (n := 0) (m := ∞) (k := ∞) (by simp) (by simp)
      (hN.of_le (by simp))).continuous
  have hdL : Continuous (fun y ↦ mvfderiv I (Manifold.laplaceBeltrami I f) y
      (Manifold.mgradient I f y)) := by
    simpa only [Manifold.inner_mgradient] using
      (Manifold.contMDiff_inner_mgradient (n := ∞) hL f.contMDiff).continuous
  have hdiv : Continuous (Manifold.divergence I W) :=
    (Manifold.contMDiff_divergence (n := 0) (m := ∞) (k := ∞) (by simp) (by simp)
      (hW.of_le (by simp))).continuous
  have hric : Continuous (fun x ↦ cov.ricciTensor x (Manifold.mgradient I f x)
      (Manifold.mgradient I f x)) :=
    (contMDiff_ricciTensor_mgradient f).continuous
  have heq : (fun x ↦ (2⁻¹ : ℝ) * ∑ i, ∑ j,
      (Manifold.hessian I f x (b x i) (b x j) -
        Manifold.hessian I f x (J x (b x i)) (J x (b x j))) ^ 2) =
      fun x ↦ ((2⁻¹ : ℝ) * Manifold.laplaceBeltrami I (fun y ↦ ‖Manifold.mgradient I f y‖ ^ 2) x -
        mvfderiv I (Manifold.laplaceBeltrami I f) x (Manifold.mgradient I f x)) +
        Manifold.divergence I W x -
        2 * cov.ricciTensor x (Manifold.mgradient I f x) (Manifold.mgradient I f x) := by
    funext x
    have h1 := half_sum_hessian_sub_J_sq_eq hJ f x (b x)
    have h2 := Manifold.laplaceBeltrami_norm_sq_mgradient f.contMDiff x (b x)
    linarith
  rw [heq]
  exact (((continuous_const.mul hΔN).sub hdL).add hdiv).sub (continuous_const.mul hric)

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] in
include E in
private theorem eq_zero_of_continuous_nonneg_integral_eq_zero {g : M → ℝ}
    (hg : Continuous g) (hnn : ∀ x, 0 ≤ g x)
    (hint : ∫ x, g x ∂riemannianVolume I M = 0) (x : M) : g x = 0 := by
  by_contra hne
  have hpos : 0 < g x := lt_of_le_of_ne (hnn x) (Ne.symm hne)
  have hlint : 0 < ∫⁻ y, ENNReal.ofReal (g y) ∂riemannianVolume I M :=
    lintegral_riemannianVolume_pos hg ⟨x, hpos⟩
  have hgint : Integrable g (riemannianVolume I M) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hof : ∫⁻ y, ENNReal.ofReal (g y) ∂riemannianVolume I M =
      ENNReal.ofReal (∫ y, g y ∂riemannianVolume I M) :=
    (ofReal_integral_eq_lintegral_ofReal hgint (Filter.Eventually.of_forall hnn)).symm
  rw [hof, hint, ENNReal.ofReal_zero] at hlint
  exact lt_irrefl _ hlint

/-- **Equality case of Kähler Lichnerowicz**: if `∫ (Δ f)² ≤ 2 ∫ Ric(∇f, ∇f)`, then `Hess f` is
`J`-invariant everywhere, so `f` is a Killing potential (`K_f = J(∇f)` is Killing and
real-holomorphic). -/
theorem isKillingPotential_of_integral_laplaceBeltrami_sq_le
    (hJ : J.IsKahlerStructure) (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hle : ∫ x, Manifold.laplaceBeltrami I f x ^ 2 ∂riemannianVolume I M ≤
      2 * ∫ x, (leviCivitaConnection I M).ricciTensor x
        (Manifold.mgradient I f x) (Manifold.mgradient I f x) ∂riemannianVolume I M) :
    J.IsKillingPotential f := by
  let b : ∀ x : M, OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    fun x ↦ stdOrthonormalBasis ℝ (TangentSpace I x)
  have hId := integral_laplaceBeltrami_sq_eq_kahler hJ f b
  have hnn_int : 0 ≤ ∫ x, (2⁻¹ : ℝ) * (∑ i, ∑ j,
      (Manifold.hessian I f x (b x i) (b x j) -
        Manifold.hessian I f x (J x (b x i)) (J x (b x j))) ^ 2) ∂riemannianVolume I M :=
    integral_nonneg fun x ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have hzero_int : ∫ x, (2⁻¹ : ℝ) * (∑ i, ∑ j,
      (Manifold.hessian I f x (b x i) (b x j) -
        Manifold.hessian I f x (J x (b x i)) (J x (b x j))) ^ 2) ∂riemannianVolume I M = 0 := by
    rw [integral_const_mul] at hnn_int ⊢
    linarith
  have hcont := continuous_half_sum_hessian_sub_J_sq hJ f b
  have hpt : ∀ x, (2⁻¹ : ℝ) * (∑ i, ∑ j,
      (Manifold.hessian I f x (b x i) (b x j) -
        Manifold.hessian I f x (J x (b x i)) (J x (b x j))) ^ 2) = 0 :=
    eq_zero_of_continuous_nonneg_integral_eq_zero hcont
      (fun x ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
      hzero_int
  refine J.isKillingPotential_of_hessian_eq hJ fun x u v ↦ ?_
  have hbasis : ∀ i j, Manifold.hessian I f x (J x (b x i)) (J x (b x j)) =
      Manifold.hessian I f x (b x i) (b x j) := by
    intro i j
    have hs0 : ∑ p, ∑ q, (Manifold.hessian I f x (b x p) (b x q) -
        Manifold.hessian I f x (J x (b x p)) (J x (b x q))) ^ 2 = 0 := by
      have hx := hpt x; linarith
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ sq_nonneg _)).mp hs0 i (Finset.mem_univ i)
    have hij0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun q _ ↦ sq_nonneg _)).mp hi0 j (Finset.mem_univ j)
    linarith [sq_eq_zero_iff.mp hij0]
  have hu : u = ∑ i, ⟪b x i, u⟫_ℝ • b x i := ((b x).sum_repr' u).symm
  have hv : v = ∑ j, ⟪b x j, v⟫_ℝ • b x j := ((b x).sum_repr' v).symm
  have hJu : J x u = ∑ i, ⟪b x i, u⟫_ℝ • J x (b x i) := by
    conv_lhs => rw [hu]
    change J.toEndomorphism x (∑ i, ⟪b x i, u⟫_ℝ • b x i) = _
    simp only [map_sum, map_smul]
  have hJv : J x v = ∑ j, ⟪b x j, v⟫_ℝ • J x (b x j) := by
    conv_lhs => rw [hv]
    change J.toEndomorphism x (∑ j, ⟪b x j, v⟫_ℝ • b x j) = _
    simp only [map_sum, map_smul]
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (Manifold.hessian I f x)
      (fun a₁ a₂ c ↦ Manifold.hessian_add_left I f x a₁ a₂ c)
      (fun r a c ↦ Manifold.hessian_smul_left I f x r a c)
      (fun a c₁ c₂ ↦ Manifold.hessian_add_right I f x a c₁ c₂)
      (fun r a c ↦ Manifold.hessian_smul_right I f x r a c)
  change B (J x u) (J x v) = B u v
  rw [hJu, hJv]
  conv_rhs => rw [hu, hv]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (⟪b x i, v⟫_ℝ * ·) ?_
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (⟪b x j, u⟫_ℝ * ·) ?_
  exact hbasis j i

/-- **Strict vanishing along the continuity path (`0 < t < 1`)**: if `0 < c` and
`Ric(v, v) > c ‖v‖²`
for every nonzero tangent vector `v`, then `Δ f = -2 c f` has only the trivial solution `f = 0`. -/
theorem eq_zero_of_laplaceBeltrami_eq_neg_two_mul_of_ricci_gt
    (hJ : J.IsKahlerStructure) {c : ℝ} (hc : 0 < c)
    (hRic : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      c * ‖v‖ ^ 2 < (leviCivitaConnection I M).ricciTensor x v v)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (heig : ∀ x, Manifold.laplaceBeltrami I f x = -(2 * c) * f x) (x : M) : f x = 0 := by
  set μ := riemannianVolume I M
  have henergy :=
    Manifold.integral_norm_sq_mgradient_eq_mul_integral_sq_of_laplaceBeltrami_eq_neg_mul
    (f.contMDiff.of_le (by simp)) (HasCompactSupport.of_compactSpace _) heig
  have hΔsq : ∫ y, Manifold.laplaceBeltrami I f y ^ 2 ∂μ =
      (2 * c) * ∫ y, ‖Manifold.mgradient I f y‖ ^ 2 ∂μ := by
    have hfun : (fun y ↦ Manifold.laplaceBeltrami I f y ^ 2) =
        fun y ↦ (2 * c) * ((2 * c) * f y ^ 2) := by
      funext y; rw [heig y]; ring
    rw [hfun, integral_const_mul, integral_const_mul, henergy]
  have hle := two_mul_integral_ricciTensor_mgradient_le_integral_laplaceBeltrami_sq hJ f
  have hge (y : M) : 0 ≤ (leviCivitaConnection I M).ricciTensor y
      (Manifold.mgradient I f y) (Manifold.mgradient I f y) -
      c * ‖Manifold.mgradient I f y‖ ^ 2 := by
    by_cases hv : Manifold.mgradient I f y = 0
    · simp [hv]
    · exact sub_nonneg.mpr (le_of_lt (hRic y _ hv))
  have hric_cont : Continuous (fun y ↦ (leviCivitaConnection I M).ricciTensor y
      (Manifold.mgradient I f y) (Manifold.mgradient I f y)) :=
    (contMDiff_ricciTensor_mgradient f).continuous
  have hgrad_cont : Continuous (fun y ↦ ‖Manifold.mgradient I f y‖ ^ 2) := by
    let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    simpa only [real_inner_self_eq_norm_sq] using
      (Manifold.contMDiff_inner_mgradient (n := ∞) f.contMDiff f.contMDiff).continuous
  have hdiff_cont : Continuous (fun y ↦ (leviCivitaConnection I M).ricciTensor y
      (Manifold.mgradient I f y) (Manifold.mgradient I f y) -
      c * ‖Manifold.mgradient I f y‖ ^ 2) :=
    hric_cont.sub (continuous_const.mul hgrad_cont)
  have hric_int : Integrable (fun y ↦ (leviCivitaConnection I M).ricciTensor y
      (Manifold.mgradient I f y) (Manifold.mgradient I f y)) μ :=
    hric_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgrad_int : Integrable (fun y ↦ ‖Manifold.mgradient I f y‖ ^ 2) μ :=
    hgrad_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff_int_le : ∫ y, ((leviCivitaConnection I M).ricciTensor y
      (Manifold.mgradient I f y) (Manifold.mgradient I f y) -
      c * ‖Manifold.mgradient I f y‖ ^ 2) ∂μ ≤ 0 := by
    rw [integral_sub hric_int (hgrad_int.const_mul c), integral_const_mul]
    linarith
  have hdiff_int_eq : ∫ y, ((leviCivitaConnection I M).ricciTensor y
      (Manifold.mgradient I f y) (Manifold.mgradient I f y) -
      c * ‖Manifold.mgradient I f y‖ ^ 2) ∂μ = 0 :=
    le_antisymm hdiff_int_le (integral_nonneg hge)
  have hgrad_zero : ∀ y, Manifold.mgradient I f y = 0 := fun y ↦ by
    by_contra hv
    have h0 := eq_zero_of_continuous_nonneg_integral_eq_zero hdiff_cont hge hdiff_int_eq y
    linarith [hRic y _ hv]
  have hΔ0 : Manifold.laplaceBeltrami I f x = 0 := by
    rw [Manifold.laplaceBeltrami_def, show Manifold.mgradient I f = 0 from funext hgrad_zero]
    simp
  have hx := heig x
  rw [hΔ0] at hx
  nlinarith

/-- **Matsushima characterization at `Ric = g`**: on a compact connected Kähler manifold with
`Ric = g`, a smooth function `f` satisfies `Δ f + 2 f = 0` if and only if `f` is a Killing
potential (`Hess f` is `J`-invariant) with mean zero (`∫ f dV = 0`). -/
theorem laplaceBeltrami_add_two_mul_eq_zero_iff_isKillingPotential [ConnectedSpace M]
    (hJ : J.IsKahlerStructure)
    (hRic : ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v = ⟪u, v⟫_ℝ)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (∀ x, Manifold.laplaceBeltrami I f x + 2 * f x = 0) ↔
      J.IsKillingPotential f ∧ ∫ x, f x ∂riemannianVolume I M = 0 := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set μ := riemannianVolume I M
  constructor
  · intro heig
    have heig' : ∀ x, Manifold.laplaceBeltrami I f x = -2 * f x := fun x ↦ by linarith [heig x]
    have hmean : ∫ x, f x ∂μ = 0 := by
      have hz := Manifold.integral_laplaceBeltrami_eq_zero (f.contMDiff.of_le (by simp))
        (HasCompactSupport.of_compactSpace _)
      have hfun : Manifold.laplaceBeltrami I f = fun x ↦ (-2 : ℝ) * f x := funext heig'
      rw [hfun, integral_const_mul] at hz
      linarith
    have henergy :=
    Manifold.integral_norm_sq_mgradient_eq_mul_integral_sq_of_laplaceBeltrami_eq_neg_mul
      (f.contMDiff.of_le (by simp)) (HasCompactSupport.of_compactSpace _) heig'
    have hΔsq : ∫ x, Manifold.laplaceBeltrami I f x ^ 2 ∂μ =
        2 * ∫ x, (leviCivitaConnection I M).ricciTensor x
          (Manifold.mgradient I f x) (Manifold.mgradient I f x) ∂μ := by
      have hric_eq : (fun x ↦ (leviCivitaConnection I M).ricciTensor x
          (Manifold.mgradient I f x) (Manifold.mgradient I f x)) =
          fun x ↦ ‖Manifold.mgradient I f x‖ ^ 2 :=
        funext fun x ↦ by rw [hRic x, real_inner_self_eq_norm_sq]
      have hfun : (fun x ↦ Manifold.laplaceBeltrami I f x ^ 2) = fun x ↦ 4 * f x ^ 2 := by
        funext x; rw [heig' x]; ring
      rw [hric_eq, hfun, integral_const_mul, henergy]; ring
    exact ⟨isKillingPotential_of_integral_laplaceBeltrami_sq_le hJ f hΔsq.le, hmean⟩
  · rintro ⟨hK, hmean⟩
    have hH := (J.isKillingPotential_iff_hessian_eq hJ f).mp hK
    let b : ∀ x : M, OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
      fun x ↦ stdOrthonormalBasis ℝ (TangentSpace I x)
    have hQf : ∫ x, Manifold.laplaceBeltrami I f x ^ 2 ∂μ =
        2 * ∫ x, ‖Manifold.mgradient I f x‖ ^ 2 ∂μ := by
      have hId := integral_laplaceBeltrami_sq_eq_kahler hJ f b
      have h0 : (fun x ↦ ∑ i, ∑ j,
          (Manifold.hessian I f x (b x i) (b x j) -
            Manifold.hessian I f x (J x (b x i)) (J x (b x j))) ^ 2) = fun _ ↦ 0 := by
        funext x; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hH x (b x i) (b x j), sub_self, sq_eq_zero_iff]
      have hric_eq : (fun x ↦ (leviCivitaConnection I M).ricciTensor x
          (Manifold.mgradient I f x) (Manifold.mgradient I f x)) =
          fun x ↦ ‖Manifold.mgradient I f x‖ ^ 2 :=
        funext fun x ↦ by rw [hRic x, real_inner_self_eq_norm_sq]
      dsimp only at hId
      rw [h0, integral_zero, mul_zero, zero_add, hric_eq] at hId
      exact hId
    let g : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ⟨fun x ↦ Manifold.laplaceBeltrami I f x + 2 * f x,
        (Manifold.contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞)
          (by simp) (by simp) f.contMDiff).add (contMDiff_const.mul f.contMDiff)⟩
    have hQ_nonneg (s : ℝ) :
        0 ≤ ∫ x, Manifold.laplaceBeltrami I (⇑(f + s • g)) x ^ 2 ∂μ -
          2 * ∫ x, ‖Manifold.mgradient I (⇑(f + s • g)) x‖ ^ 2 ∂μ := by
      have hle := two_mul_integral_ricciTensor_mgradient_le_integral_laplaceBeltrami_sq hJ
        (f + s • g)
      have hric_eq : (fun x ↦ (leviCivitaConnection I M).ricciTensor x
          (Manifold.mgradient I (⇑(f + s • g)) x) (Manifold.mgradient I (⇑(f + s • g)) x)) =
          fun x ↦ ‖Manifold.mgradient I (⇑(f + s • g)) x‖ ^ 2 :=
        funext fun x ↦ by rw [hRic x, real_inner_self_eq_norm_sq]
      rw [hric_eq] at hle
      linarith
    have hΔlin (s : ℝ) (x : M) : Manifold.laplaceBeltrami I (⇑(f + s • g)) x =
        Manifold.laplaceBeltrami I f x + s * Manifold.laplaceBeltrami I g x := by
      have hfun : (⇑(f + s • g) : M → ℝ) = (⇑f : M → ℝ) + (⇑(s • g) : M → ℝ) := rfl
      rw [hfun, Manifold.laplaceBeltrami_add I (f.contMDiff.of_le (by simp))
        ((s • g).contMDiff.of_le (by simp)) x]
      congr 1
      change Manifold.laplaceBeltrami I (s • (⇑g : M → ℝ)) x = s * Manifold.laplaceBeltrami I g x
      simpa only [smul_eq_mul] using
        Manifold.laplaceBeltrami_smul I s (g.contMDiff.of_le (by simp)) x
    have hglin (s : ℝ) (x : M) : Manifold.mgradient I (⇑(f + s • g)) x =
        Manifold.mgradient I f x + s • Manifold.mgradient I g x := by
      apply ext_inner_right ℝ; intro v
      rw [Manifold.inner_mgradient, inner_add_left, inner_smul_left,
        Manifold.inner_mgradient, Manifold.inner_mgradient, starRingEnd_apply, star_trivial]
      have hf1 := f.contMDiff.mdifferentiableAt (x := x) (by simp)
      have hg1 := g.contMDiff.mdifferentiableAt (x := x) (by simp)
      have hsg1 := (s • g).contMDiff.mdifferentiableAt (x := x) (by simp)
      have hfun : (⇑(f + s • g) : M → ℝ) = (⇑f : M → ℝ) + (⇑(s • g) : M → ℝ) := rfl
      have hsg : (⇑(s • g) : M → ℝ) = fun y ↦ s • g y := rfl
      rw [hfun, mvfderiv_add hf1 hsg1, hsg, mvfderiv_const_smul hg1]
      rfl
    have hΔf_cont : Continuous (Manifold.laplaceBeltrami I f) :=
      (Manifold.contMDiff_laplaceBeltrami (n := 0) (m := ∞) (k := ∞)
        (by simp) (by simp) (f.contMDiff.of_le (by simp))).continuous
    have hΔg_cont : Continuous (Manifold.laplaceBeltrami I g) :=
      (Manifold.contMDiff_laplaceBeltrami (n := 0) (m := ∞) (k := ∞)
        (by simp) (by simp) (g.contMDiff.of_le (by simp))).continuous
    have hΔf_int : Integrable (fun x ↦ Manifold.laplaceBeltrami I f x ^ 2) μ :=
      (hΔf_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hΔg_int : Integrable (fun x ↦ Manifold.laplaceBeltrami I g x ^ 2) μ :=
      (hΔg_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hΔfg_int : Integrable (fun x ↦ Manifold.laplaceBeltrami I f x *
        Manifold.laplaceBeltrami I g x) μ :=
      (hΔf_cont.mul hΔg_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hgf_int : Integrable (fun x ↦ ‖Manifold.mgradient I f x‖ ^ 2) μ :=
      (by simpa only [real_inner_self_eq_norm_sq] using
        (Manifold.contMDiff_inner_mgradient (n := ∞) f.contMDiff f.contMDiff).continuous :
        Continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hgg_int : Integrable (fun x ↦ ‖Manifold.mgradient I g x‖ ^ 2) μ :=
      (by simpa only [real_inner_self_eq_norm_sq] using
        (Manifold.contMDiff_inner_mgradient (n := ∞) g.contMDiff g.contMDiff).continuous :
        Continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hgfg_int : Integrable (fun x ↦ ⟪Manifold.mgradient I f x,
        Manifold.mgradient I g x⟫_ℝ) μ :=
      (Manifold.contMDiff_inner_mgradient (n := ∞)
        f.contMDiff g.contMDiff).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    set B : ℝ := ∫ x, Manifold.laplaceBeltrami I f x * Manifold.laplaceBeltrami I g x ∂μ -
      2 * ∫ x, ⟪Manifold.mgradient I f x, Manifold.mgradient I g x⟫_ℝ ∂μ
    set Q : ℝ := ∫ x, Manifold.laplaceBeltrami I g x ^ 2 ∂μ -
      2 * ∫ x, ‖Manifold.mgradient I g x‖ ^ 2 ∂μ
    have hquad (s : ℝ) : 0 ≤ 2 * s * B + s ^ 2 * Q := by
      have h1 := hQ_nonneg s
      have hΔ_exp : ∫ x, Manifold.laplaceBeltrami I (⇑(f + s • g)) x ^ 2 ∂μ =
          ∫ x, Manifold.laplaceBeltrami I f x ^ 2 ∂μ +
            2 * s * ∫ x, Manifold.laplaceBeltrami I f x * Manifold.laplaceBeltrami I g x ∂μ +
            s ^ 2 * ∫ x, Manifold.laplaceBeltrami I g x ^ 2 ∂μ := by
        have hfun : (fun x ↦ Manifold.laplaceBeltrami I (⇑(f + s • g)) x ^ 2) =
            fun x ↦ (Manifold.laplaceBeltrami I f x ^ 2 +
              (2 * s) * (Manifold.laplaceBeltrami I f x * Manifold.laplaceBeltrami I g x)) +
              s ^ 2 * Manifold.laplaceBeltrami I g x ^ 2 := by
          funext x; rw [hΔlin s x]; ring
        have h12 : Integrable (fun x ↦ Manifold.laplaceBeltrami I f x ^ 2 +
            (2 * s) * (Manifold.laplaceBeltrami I f x * Manifold.laplaceBeltrami I g x)) μ :=
          hΔf_int.add (hΔfg_int.const_mul _)
        rw [hfun, integral_add h12 (hΔg_int.const_mul _),
          integral_add hΔf_int (hΔfg_int.const_mul _), integral_const_mul, integral_const_mul]
      have hg_exp : ∫ x, ‖Manifold.mgradient I (⇑(f + s • g)) x‖ ^ 2 ∂μ =
          ∫ x, ‖Manifold.mgradient I f x‖ ^ 2 ∂μ +
            2 * s * ∫ x, ⟪Manifold.mgradient I f x, Manifold.mgradient I g x⟫_ℝ ∂μ +
            s ^ 2 * ∫ x, ‖Manifold.mgradient I g x‖ ^ 2 ∂μ := by
        have hfun : (fun x ↦ ‖Manifold.mgradient I (⇑(f + s • g)) x‖ ^ 2) =
            fun x ↦ (‖Manifold.mgradient I f x‖ ^ 2 +
              (2 * s) * ⟪Manifold.mgradient I f x, Manifold.mgradient I g x⟫_ℝ) +
              s ^ 2 * ‖Manifold.mgradient I g x‖ ^ 2 := by
          funext x
          rw [hglin s x, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            real_inner_smul_right]
          ring
        have h12 : Integrable (fun x ↦ ‖Manifold.mgradient I f x‖ ^ 2 +
            (2 * s) * ⟪Manifold.mgradient I f x, Manifold.mgradient I g x⟫_ℝ) μ :=
          hgf_int.add (hgfg_int.const_mul _)
        rw [hfun, integral_add h12 (hgg_int.const_mul _),
          integral_add hgf_int (hgfg_int.const_mul _), integral_const_mul, integral_const_mul]
      rw [hΔ_exp, hg_exp] at h1
      dsimp only [B, Q]
      linarith
    have hB0 : B = 0 := by
      by_contra hne
      have hQnn : 0 ≤ Q := by
        have h := two_mul_integral_ricciTensor_mgradient_le_integral_laplaceBeltrami_sq hJ g
        have hric_eq : (fun x ↦ (leviCivitaConnection I M).ricciTensor x
            (Manifold.mgradient I g x) (Manifold.mgradient I g x)) =
            fun x ↦ ‖Manifold.mgradient I g x‖ ^ 2 :=
          funext fun x ↦ by rw [hRic x, real_inner_self_eq_norm_sq]
        rw [hric_eq] at h
        linarith
      have hs := hquad (-(B / (Q + 1)))
      have hpos : 0 < Q + 1 := by linarith
      have hneg : 2 * (-(B / (Q + 1))) * B + (-(B / (Q + 1))) ^ 2 * Q < 0 := by
        have hB2 : 0 < B ^ 2 := sq_pos_of_ne_zero hne
        have hnum : 2 * (-(B / (Q + 1))) * B + (-(B / (Q + 1))) ^ 2 * Q =
            -(B ^ 2 * (Q + 2)) / (Q + 1) ^ 2 := by field_simp; ring
        rw [hnum]
        exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hpos)
      linarith
    have hgreen_f := Manifold.integral_mul_laplaceBeltrami (f.contMDiff.of_le (by simp))
      (HasCompactSupport.of_compactSpace _) (g.contMDiff.of_le (by simp))
    have hgreen_g := Manifold.integral_mul_laplaceBeltrami (g.contMDiff.of_le (by simp))
      (HasCompactSupport.of_compactSpace _) (g.contMDiff.of_le (by simp))
    have hB_eq : B = -∫ x, ‖Manifold.mgradient I g x‖ ^ 2 ∂μ := by
      have hfΔg_int : Integrable (fun x ↦ f x * Manifold.laplaceBeltrami I g x) μ :=
        (f.contMDiff.continuous.mul hΔg_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hmul : ∫ x, g x * Manifold.laplaceBeltrami I g x ∂μ = B := by
        have hfun : (fun x ↦ g x * Manifold.laplaceBeltrami I g x) =
            fun x ↦ Manifold.laplaceBeltrami I f x * Manifold.laplaceBeltrami I g x +
              2 * (f x * Manifold.laplaceBeltrami I g x) := by
          funext x; change (Manifold.laplaceBeltrami I f x + 2 * f x) * _ = _; ring
        rw [hfun, integral_add hΔfg_int (hfΔg_int.const_mul 2), integral_const_mul, hgreen_f]
        dsimp only [B]; ring
      rw [← hmul, hgreen_g]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      exact real_inner_self_eq_norm_sq _
    have hgrad_g_zero : ∀ x, Manifold.mgradient I g x = 0 := fun x ↦ by
      have hint0 : ∫ y, ‖Manifold.mgradient I g y‖ ^ 2 ∂μ = 0 := by linarith
      have hcont : Continuous (fun y ↦ ‖Manifold.mgradient I g y‖ ^ 2) := by
        simpa only [real_inner_self_eq_norm_sq] using
          (Manifold.contMDiff_inner_mgradient (n := ∞) g.contMDiff g.contMDiff).continuous
      have hsq0 := eq_zero_of_continuous_nonneg_integral_eq_zero hcont
        (fun y ↦ sq_nonneg _) hint0 x
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hΔg0 : ∀ x, Manifold.laplaceBeltrami I g x = 0 := fun x ↦ by
      rw [Manifold.laplaceBeltrami_def, show Manifold.mgradient I g = 0 from funext hgrad_g_zero]
      simp
    have hconst : ∀ x y, g x = g y :=
      Manifold.apply_eq_of_laplaceBeltrami_eq_zero (g.contMDiff.of_le (by simp)) hΔg0
    have hg_mean : ∫ x, g x ∂μ = 0 := by
      have hΔf_int1 : Integrable (Manifold.laplaceBeltrami I f) μ :=
        hΔf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hf_int1 : Integrable f μ :=
        f.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change ∫ x, (Manifold.laplaceBeltrami I f x + 2 * f x) ∂μ = 0
      rw [integral_add hΔf_int1 (hf_int1.const_mul 2), integral_const_mul,
        Manifold.integral_laplaceBeltrami_eq_zero (f.contMDiff.of_le (by simp))
          (HasCompactSupport.of_compactSpace _), hmean]
      ring
    intro x
    have hconst_x : (fun y ↦ g y) = fun _ ↦ g x := funext fun y ↦ hconst y x
    rw [hconst_x, integral_const, smul_eq_mul] at hg_mean
    have hvol : 0 < μ.real univ := by
      have : Nonempty M := ⟨x⟩
      rw [← riemannianTotalVolume_def]
      exact riemannianTotalVolume_pos
    exact (mul_eq_zero.mp hg_mean).resolve_left hvol.ne'

end CompactKahlerLichnerowicz
end KahlerLichnerowicz

end BandoMabuchi
end TauCeti

end
