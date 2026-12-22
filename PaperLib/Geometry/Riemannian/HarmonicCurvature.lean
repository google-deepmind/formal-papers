/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.DifferentialGeometry.RicciSoliton
public import PaperLib.Geometry.GeometricFlowsMinMax.TensorLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.LocallySymmetric
public import TauCeti.Geometry.Manifold.Riemannian.Nil.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureEvolution
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Nil.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Harmonic Curvature, Codazzi Ricci Tensors, and Ricci Laplacians

This module develops the differential-geometric calculus of Riemannian manifolds with harmonic
curvature ($\delta\mathrm{Rm} = 0$), equivalently a Codazzi Ricci tensor
($\nabla_X \mathrm{Ric}(Y, Z) = \nabla_Y \mathrm{Ric}(X, Z)$), together with local isometry and
product invariance, constancy of scalar curvature, the elliptic Laplacian equations for the Ricci
tensor on harmonic-curvature manifolds and gradient Ricci solitons, and positive and negative
witnesses.

## Main declarations

- `TauCeti.Manifold.HasHarmonicCurvature`, `TauCeti.Manifold.HasCodazziRicci`,
  `TauCeti.Manifold.hasHarmonicCurvature_iff_forall_basis`,
  `TauCeti.Manifold.hasHarmonicCurvature_iff_hasCodazziRicci`,
  `TauCeti.Manifold.hasHarmonicCurvature_of_hasParallelCurvature`,
  `TauCeti.Manifold.HasCodazziRicci.derivRicciTensor_swap_first_last`:
  harmonic curvature, Codazzi Ricci tensor, basis independence, and second Bianchi equivalence.
- `TauCeti.Manifold.hasHarmonicCurvature_of_isLocalRiemannianIsometry`,
  `TauCeti.Manifold.hasHarmonicCurvature_iff_of_isLocalRiemannianIsometry_of_surjective`,
  `TauCeti.Manifold.derivRicciTensor_leviCivitaConnection_prod`,
  `TauCeti.Manifold.hasHarmonicCurvature_snd_of_prod`,
  `TauCeti.Manifold.hasHarmonicCurvature_fst_of_prod`,
  `TauCeti.Manifold.hasHarmonicCurvature_prod`,
  `TauCeti.Manifold.hasHarmonicCurvature_prod_iff`:
  local Riemannian isometry invariance and Riemannian product splitting.
- `TauCeti.Manifold.mfderiv_scalarCurvature_eq_zero_of_hasHarmonicCurvature`,
  `TauCeti.Manifold.scalarCurvature_const_of_hasHarmonicCurvature`:
  constancy of scalar curvature on preconnected harmonic-curvature manifolds.
- `TauCeti.Manifold.bilinTensorLaplacian_ricciTensorCLM_of_hasHarmonicCurvature`,
  `TauCeti.Manifold.bilinTensorLaplacian_sub_deriv_ricciTensorCLM_of_isGradientRicciSoliton`:
  elliptic Ricci Laplacian identities on harmonic-curvature manifolds and gradient Ricci solitons.
- `TauCeti.Manifold.hasHarmonicCurvature_sphere`, `TauCeti.Manifold.hasCodazziRicci_sphere`,
  `TauCeti.Manifold.hasHarmonicCurvature_euclideanSpace`,
  `TauCeti.Manifold.not_hasHarmonicCurvature_nil`,
  `TauCeti.Manifold.not_hasCodazziRicci_nil`:
  domain-authentic positive and negative witnesses ($\mathbb{S}^n$, $\mathbb{R}^n$,
  $\mathrm{Nil}^3$).

## References

* Punam Gupta, Sanjay Kumar Singh, *Second Order parallel tensor on generalized f.pk-space form
  and hypersurfaces of generalized f.pk-space form*, arXiv:2010.05548 (2020) (source licensed
  under CC BY 4.0).
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

/-! ### 1. Harmonic Curvature, Codazzi Ricci Tensors, Isometries, and Products -/

section HarmonicAndCodazzi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth Riemannian manifold $(M, g)$ has **harmonic curvature** ($\delta\mathrm{Rm} = 0$) if
the divergence of its Riemann curvature tensor vanishes identically:
$\sum_i \langle (\nabla_{e_i} R)(e_i, u)v, w \rangle = 0$ for the standard orthonormal basis $e_i$
of every tangent space $T_x M$. -/
def HasHarmonicCurvature : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    ∑ i, ⟪(leviCivitaConnection I M).derivCurvatureTensor (leviCivitaConnection I M) x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i)
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) u v, w⟫_ℝ = 0

theorem hasHarmonicCurvature_def :
    HasHarmonicCurvature I M ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        ∑ i, ⟪(leviCivitaConnection I M).derivCurvatureTensor (leviCivitaConnection I M) x
            (stdOrthonormalBasis ℝ (TangentSpace I x) i)
            (stdOrthonormalBasis ℝ (TangentSpace I x) i) u v, w⟫_ℝ = 0 := Iff.rfl

@[simp, grind =]
theorem hasHarmonicCurvature_iff :
    HasHarmonicCurvature I M ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        ∑ i, ⟪(leviCivitaConnection I M).derivCurvatureTensor (leviCivitaConnection I M) x
            (stdOrthonormalBasis ℝ (TangentSpace I x) i)
            (stdOrthonormalBasis ℝ (TangentSpace I x) i) u v, w⟫_ℝ = 0 := Iff.rfl

/-- A smooth Riemannian manifold $(M, g)$ has **Codazzi Ricci tensor** if the Levi-Civita covariant
derivative of its Ricci tensor is symmetric in all arguments:
$(\nabla_w \mathrm{Ric})(u, v) = (\nabla_v \mathrm{Ric})(u, w)$ for all $x \in M$ and
$u, v, w \in T_x M$. -/
def HasCodazziRicci : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    (leviCivitaConnection I M).derivRicciTensor x u v w =
      (leviCivitaConnection I M).derivRicciTensor x u w v

theorem hasCodazziRicci_def :
    HasCodazziRicci I M ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        (leviCivitaConnection I M).derivRicciTensor x u v w =
          (leviCivitaConnection I M).derivRicciTensor x u w v := Iff.rfl

@[simp, grind =]
theorem hasCodazziRicci_iff :
    HasCodazziRicci I M ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        (leviCivitaConnection I M).derivRicciTensor x u v w =
          (leviCivitaConnection I M).derivRicciTensor x u w v := Iff.rfl

variable {I M}

/-- **Contracted second Bianchi equivalence**: $(M, g)$ has harmonic curvature if and only if its
Ricci tensor is a Codazzi tensor. -/
theorem hasHarmonicCurvature_iff_hasCodazziRicci :
    HasHarmonicCurvature I M ↔ HasCodazziRicci I M := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  rw [hasHarmonicCurvature_def, hasCodazziRicci_def]
  refine ⟨fun h x u v w ↦ ?_, fun h x u v w ↦ ?_⟩
  · linarith [h x u v w, hmc.sum_inner_derivCurvatureTensor_self_eq_sub ht x
      (stdOrthonormalBasis ℝ (TangentSpace I x)) u v w]
  · rw [hmc.sum_inner_derivCurvatureTensor_self_eq_sub ht x
      (stdOrthonormalBasis ℝ (TangentSpace I x)) u v w, h x u v w, sub_self]

/-- **Orthonormal-basis independence of harmonic curvature**: `HasHarmonicCurvature I M` holds if
and only if $\sum_i \langle (\nabla_{b_i} R)(b_i, u)v, w \rangle = 0$ in every finite-indexed
orthonormal basis $b$ of every tangent space $T_x M$. -/
theorem hasHarmonicCurvature_iff_forall_basis :
    HasHarmonicCurvature I M ↔
      ∀ (x : M) {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
        (u v w : TangentSpace I x),
        ∑ i, ⟪(leviCivitaConnection I M).derivCurvatureTensor (leviCivitaConnection I M) x
            (b i) (b i) u v, w⟫_ℝ = 0 := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  rw [hasHarmonicCurvature_iff_hasCodazziRicci]
  refine ⟨fun hcod x ι _ b u v w ↦ ?_, fun h ↦ hasHarmonicCurvature_iff_hasCodazziRicci.mp
    fun x u v w ↦ h x (stdOrthonormalBasis ℝ (TangentSpace I x)) u v w⟩
  rw [hmc.sum_inner_derivCurvatureTensor_self_eq_sub ht x b u v w, hcod x u v w, sub_self]

/-- Every manifold with parallel curvature ($\nabla R = 0$) has harmonic curvature. -/
theorem hasHarmonicCurvature_of_hasParallelCurvature
    (h : (leviCivitaConnection I M).HasParallelCurvature) : HasHarmonicCurvature I M := by
  rw [hasParallelCurvature_iff] at h; intro x u v w; rw [h x]; simp

/-- Symmetry of $\nabla\mathrm{Ric}$ in the differentiation and first Ricci argument when
`HasCodazziRicci` holds: $(\nabla_w \mathrm{Ric})(u, v) = (\nabla_u \mathrm{Ric})(w, v)$. -/
theorem HasCodazziRicci.derivRicciTensor_swap_first_last (hcod : HasCodazziRicci I M)
    (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).derivRicciTensor x u v w =
      (leviCivitaConnection I M).derivRicciTensor x w v u := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  rw [hmc.derivRicciTensor_comm ht x u v, hcod x v u w, hmc.derivRicciTensor_comm ht x v w]

end HarmonicAndCodazzi

section IsometryAndProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- Harmonic curvature pulls back along any local Riemannian isometry $f : M \to N$. -/
theorem hasHarmonicCurvature_of_isLocalRiemannianIsometry {f : M → N}
    (hf : TauCeti.IsLocalRiemannianIsometry I J f) (hN : HasHarmonicCurvature J N) :
    HasHarmonicCurvature I M := by
  rw [hasHarmonicCurvature_iff_hasCodazziRicci] at hN ⊢
  intro x u v w
  rw [← hf.derivRicciTensor_mfderiv x u v w, ← hf.derivRicciTensor_mfderiv x u w v]
  exact hN (f x) (mfderiv I J f x u) (mfderiv I J f x v) (mfderiv I J f x w)

/-- Along a surjective local Riemannian isometry $f : M \to N$ (such as a Riemannian covering),
$N$ has harmonic curvature if and only if $M$ has harmonic curvature. -/
theorem hasHarmonicCurvature_iff_of_isLocalRiemannianIsometry_of_surjective {f : M → N}
    (hf : TauCeti.IsLocalRiemannianIsometry I J f) (hs : Surjective f) :
    HasHarmonicCurvature J N ↔ HasHarmonicCurvature I M := by
  refine ⟨hasHarmonicCurvature_of_isLocalRiemannianIsometry hf, fun hM ↦ ?_⟩
  rw [hasHarmonicCurvature_iff_hasCodazziRicci] at hM ⊢
  intro y u' v' w'
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨u, rfl⟩ := hf.mfderiv_surjective x u'
  obtain ⟨v, rfl⟩ := hf.mfderiv_surjective x v'
  obtain ⟨w, rfl⟩ := hf.mfderiv_surjective x w'
  rw [hf.derivRicciTensor_mfderiv, hf.derivRicciTensor_mfderiv]; exact hM x u v w

/-- **Covariant derivative of the Ricci tensor of a Riemannian product**: $\nabla\mathrm{Ric}$
splits additively across the factors. -/
theorem derivRicciTensor_leviCivitaConnection_prod (p : M × N)
    (u v w : TangentSpace (I.prod J) p) :
    (leviCivitaConnection (I.prod J) (M × N)).derivRicciTensor p u v w =
      (leviCivitaConnection I M).derivRicciTensor p.1 (tangentSpaceProdEquiv p u).1
          (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        (leviCivitaConnection J N).derivRicciTensor p.2 (tangentSpaceProdEquiv p u).2
          (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
  set e := tangentSpaceProdEquiv (I := I) (J := J) p
  obtain ⟨U₁, hU₁, hU₁p⟩ := exists_contMDiff_section_eq I E ∞ (V := TangentSpace I) (e u).1
  obtain ⟨U₂, hU₂, hU₂p⟩ := exists_contMDiff_section_eq J F ∞ (V := TangentSpace J) (e u).2
  obtain ⟨V₁, hV₁, hV₁p⟩ := exists_contMDiff_section_eq I E ∞ (V := TangentSpace I) (e v).1
  obtain ⟨V₂, hV₂, hV₂p⟩ := exists_contMDiff_section_eq J F ∞ (V := TangentSpace J) (e v).2
  have hval {W₁ : Π x : M, TangentSpace I x} {W₂ : Π y : N, TangentSpace J y}
      {t : TangentSpace (I.prod J) p} (h₁ : W₁ p.1 = (e t).1) (h₂ : W₂ p.2 = (e t).2) :
      prodVectorField W₁ W₂ p = t :=
    e.injective (by rw [tangentSpaceProdEquiv_prodVectorField, h₁, h₂])
  have hU₁d : MDiffAt (T% U₁) p.1 := (hU₁ p.1).mdifferentiableAt (by simp)
  have hU₂d : MDiffAt (T% U₂) p.2 := (hU₂ p.2).mdifferentiableAt (by simp)
  have hV₁d : MDiffAt (T% V₁) p.1 := (hV₁ p.1).mdifferentiableAt (by simp)
  have hV₂d : MDiffAt (T% V₂) p.2 := (hV₂ p.2).mdifferentiableAt (by simp)
  rw [← hval hU₁p hU₂p, ← hval hV₁p hV₂p,
    (leviCivitaConnection (I.prod J) (M × N)).derivRicciTensor_apply
      ((contMDiff_prodVectorField hU₁ hU₂ p).mdifferentiableAt (by simp))
      ((contMDiff_prodVectorField hV₁ hV₂ p).mdifferentiableAt (by simp)) w]
  have hm_add := congrArg (fun L : TangentSpace (I.prod J) p →L[ℝ] ℝ ↦ L w)
    (mvfderiv_add
      (((leviCivitaConnection I M).mdifferentiableAt_ricciTensor_apply hU₁d hV₁d).comp p
        mdifferentiableAt_fst)
      (((leviCivitaConnection J N).mdifferentiableAt_ricciTensor_apply hU₂d hV₂d).comp p
        mdifferentiableAt_snd))
  simp only [add_apply, TauCeti.mvfderiv_comp_fst_apply, TauCeti.mvfderiv_comp_snd_apply] at hm_add
  rw [show (fun q : M × N ↦ (leviCivitaConnection (I.prod J) (M × N)).ricciTensor q
        (prodVectorField U₁ U₂ q) (prodVectorField V₁ V₂ q)) =
      ((fun x : M ↦ (leviCivitaConnection I M).ricciTensor x (U₁ x) (V₁ x)) ∘ Prod.fst) +
        ((fun y : N ↦ (leviCivitaConnection J N).ricciTensor y (U₂ y) (V₂ y)) ∘ Prod.snd) from
      funext fun q ↦ by
        simp only [Pi.add_apply, Function.comp_apply, ricciTensor_leviCivitaConnection_prod,
          tangentSpaceProdEquiv_prodVectorField],
    hm_add, ricciTensor_leviCivitaConnection_prod, ricciTensor_leviCivitaConnection_prod,
    tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hU₁d hU₂d w,
    tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hV₁d hV₂d w,
    tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]
  have hd1 := (leviCivitaConnection I M).derivRicciTensor_apply hU₁d hV₁d (e w).1
  have hd2 := (leviCivitaConnection J N).derivRicciTensor_apply hU₂d hV₂d (e w).2
  rw [show w.1 = (e w).1 from (tangentSpaceProdEquiv_apply p w).symm ▸ rfl,
    show w.2 = (e w).2 from (tangentSpaceProdEquiv_apply p w).symm ▸ rfl]
  dsimp only [e] at hd1 hd2 ⊢; rw [hd1, hd2]; ring

/-- If a Riemannian product $M \times N$ has harmonic curvature and $M$ is nonempty, then $N$ has
harmonic curvature. -/
theorem hasHarmonicCurvature_snd_of_prod [Nonempty M]
    (hprod : HasHarmonicCurvature (I.prod J) (M × N)) : HasHarmonicCurvature J N := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  rw [hasHarmonicCurvature_iff_hasCodazziRicci] at hprod ⊢
  intro y u₂ v₂ w₂
  let e := tangentSpaceProdEquiv (I := I) (J := J) (x₀, y)
  simpa only [derivRicciTensor_leviCivitaConnection_prod, e,
    ContinuousLinearEquiv.apply_symm_apply, map_zero, zero_add] using
    hprod (x₀, y) (e.symm (0, u₂)) (e.symm (0, v₂)) (e.symm (0, w₂))

/-- If a Riemannian product $M \times N$ has harmonic curvature and $N$ is nonempty, then $M$ has
harmonic curvature. -/
theorem hasHarmonicCurvature_fst_of_prod [Nonempty N]
    (hprod : HasHarmonicCurvature (I.prod J) (M × N)) : HasHarmonicCurvature I M := by
  obtain ⟨y₀⟩ := ‹Nonempty N›
  rw [hasHarmonicCurvature_iff_hasCodazziRicci] at hprod ⊢
  intro x u₁ v₁ w₁
  let e := tangentSpaceProdEquiv (I := I) (J := J) (x, y₀)
  simpa only [derivRicciTensor_leviCivitaConnection_prod, e,
    ContinuousLinearEquiv.apply_symm_apply, map_zero, add_zero] using
    hprod (x, y₀) (e.symm (u₁, 0)) (e.symm (v₁, 0)) (e.symm (w₁, 0))

/-- If both $(M, g_M)$ and $(N, g_N)$ have harmonic curvature, then their Riemannian product
$M \times N$ has harmonic curvature. -/
theorem hasHarmonicCurvature_prod (hM : HasHarmonicCurvature I M) (hN : HasHarmonicCurvature J N) :
    HasHarmonicCurvature (I.prod J) (M × N) := by
  rw [hasHarmonicCurvature_iff_hasCodazziRicci] at hM hN ⊢
  intro p u v w
  rw [derivRicciTensor_leviCivitaConnection_prod, derivRicciTensor_leviCivitaConnection_prod,
    hM p.1, hN p.2]

/-- For nonempty factors $M$ and $N$, the Riemannian product $M \times N$ has harmonic curvature
if and only if both $M$ and $N$ have harmonic curvature. -/
theorem hasHarmonicCurvature_prod_iff [Nonempty M] [Nonempty N] :
    HasHarmonicCurvature (I.prod J) (M × N) ↔
      HasHarmonicCurvature I M ∧ HasHarmonicCurvature J N :=
  ⟨fun h ↦ ⟨hasHarmonicCurvature_fst_of_prod h, hasHarmonicCurvature_snd_of_prod h⟩,
   fun ⟨hM, hN⟩ ↦ hasHarmonicCurvature_prod hM hN⟩

end IsometryAndProduct

/-! ### 2. Constancy of Scalar Curvature under Harmonic Curvature -/

section ScalarCurvatureConstancy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On a Riemannian manifold with harmonic curvature, the differential of the scalar curvature
vanishes identically: $d\,\mathrm{Scal}_x = 0$ at every $x \in M$. -/
theorem mfderiv_scalarCurvature_eq_zero_of_hasHarmonicCurvature
    (hharm : HasHarmonicCurvature I M) (x : M) :
    mfderiv I 𝓘(ℝ) (leviCivitaConnection I M).scalarCurvature x = 0 := by
  have hcod : HasCodazziRicci I M := hasHarmonicCurvature_iff_hasCodazziRicci.mp hharm
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  ext v
  have h1 := hmc.sum_derivRicciTensor_self_eq_mvfderiv_scalarCurvature x b v
  have h2 := hmc.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature ht x b v
  have hsum_eq : ∑ i, (leviCivitaConnection I M).derivRicciTensor x (b i) v (b i) =
      ∑ i, (leviCivitaConnection I M).derivRicciTensor x (b i) (b i) v :=
    Finset.sum_congr rfl fun i _ ↦ hcod x (b i) v (b i)
  have hmv : mvfderiv I (leviCivitaConnection I M).scalarCurvature x v = 0 := by linarith
  simpa [mvfderiv] using hmv

/-- On a preconnected Riemannian manifold with harmonic curvature, the scalar curvature is globally
constant. -/
theorem scalarCurvature_const_of_hasHarmonicCurvature [PreconnectedSpace M]
    (hharm : HasHarmonicCurvature I M) (x y : M) :
    (leviCivitaConnection I M).scalarCurvature x =
      (leviCivitaConnection I M).scalarCurvature y := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact (((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).mdifferentiable
    (by simp)).apply_eq_of_mfderiv_eq_zero
    (mfderiv_scalarCurvature_eq_zero_of_hasHarmonicCurvature hharm) x y

end ScalarCurvatureConstancy

/-! ### 3. Elliptic Ricci Laplacian for Harmonic Curvature and Gradient Ricci Solitons -/

section RicciLaplacians

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local notation "∇" => leviCivitaConnection I M
local notation "∇Ric" => bilinTensorConn I M (ricciTensorCLM I M)
local notation "∇²Ric" =>
  CovariantDerivative.secondCovariantDerivative (bilinTensorConn I M) (leviCivitaConnection I M)
    (ricciTensorCLM I M)

private theorem ricciTensorCLM_comm (y : M) (a c : TangentSpace I y) :
    ricciTensorCLM I M y a c = ricciTensorCLM I M y c a := by
  simpa only [ricciTensorCLM_apply] using IsMetricCompatible.ricciTensor_comm ∇
    (isMetricCompatible_leviCivitaConnection (I := I) (M := M))
    (torsion_leviCivitaConnection_eq_zero (I := I) (M := M)) y a c

private theorem sum_secondCovariantDerivative_ricciTensorCLM_sub_swap {ι : Type*} [Fintype ι]
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    ∑ k, (∇²Ric x (b k) u (b k) v - ∇²Ric x u (b k) (b k) v) =
      (∑ l, ∇.ricciTensor x u (b l) * ∇.ricciTensor x v (b l)) -
        ∑ k, ∑ l, ∇.ricciTensor x (b k) (b l) * ⟪∇.curvatureTensor x (b k) u v, b l⟫_ℝ := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  have hterm (k : ι) := secondCovariantDerivative_bilinTensor_sub_swap I M
    (contMDiff_ricciTensorCLM I M) x (b k) u (b k) v
  simp only [ricciTensorCLM_apply] at hterm
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  congr 1
  · have hexp (k : ι) : ∇.ricciTensor x (∇.curvatureTensor x (b k) u (b k)) v =
        ∑ l, -⟪∇.curvatureTensor x (b k) u (b l), b k⟫_ℝ * ∇.ricciTensor x v (b l) := by
      conv_lhs => rw [← b.sum_repr' (∇.curvatureTensor x (b k) u (b k))]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [IsMetricCompatible.ricciTensor_comm ∇ hmc ht x (b l) v, real_inner_comm _ (b l),
        hmc.inner_curvatureTensor_eq_neg x (b k) u (b k) (b l), real_inner_comm (b k)]
    simp_rw [hexp]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [∇.ricciTensor_eq_sum_inner x b u (b l), Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm (b k)]; ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs => rw [← b.sum_repr' (∇.curvatureTensor x (b k) u v)]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [real_inner_comm (b l)]; ring

private theorem mvfderiv_bilinTensorConn_ricciTensorCLM {x : M} (w : TangentSpace I x)
    (A B C : Π y : M, TangentSpace I y)
    (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) :
    mvfderiv I (fun y ↦ ∇Ric y (A y) (B y) (C y)) x w =
      ∇²Ric x w (A x) (B x) (C x) + ∇Ric x (∇ A x w) (B x) (C x) +
        ∇Ric x (A x) (∇ B x w) (C x) + ∇Ric x (A x) (B x) (∇ C x w) := by
  have hh := contMDiff_ricciTensorCLM I M
  have h1 := bilinTensorConn_apply I M (b := fun y ↦ ∇Ric y (A y))
    (((bilinTensorConn I M).contMDiff_apply hA hh x).mdifferentiableAt (by simp))
    (hB.mdifferentiableAt (by simp)) (hC.mdifferentiableAt (by simp)) w
  have h2 := congrArg (fun T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ T (B x) (C x))
    (CovariantDerivative.secondCovariantDerivative_apply (bilinTensorConn I M) ∇ hh x hA w)
  simp only [sub_apply] at h2; linarith

private theorem bilinTensorConn_ricciTensorCLM_eq_derivRicciTensor (x : M)
    (v u w : TangentSpace I x) :
    ∇Ric x v u w = ∇.derivRicciTensor x u w v := by
  let Y := extend E u
  let Z := extend E w
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E u
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E w
  have h1 := bilinTensorConn_apply I M ((contMDiff_ricciTensorCLM I M).mdifferentiableAt (by simp))
    hY hZ v
  have h2 := ∇.derivRicciTensor_apply hY hZ v
  simp only [Y, Z, extend_apply_self, ricciTensorCLM_apply] at h1 h2
  rw [h1, h2]

private theorem secondCovariantDerivative_ricciTensorCLM_swap_mid_of_hasCodazziRicci
    (hcod : HasCodazziRicci I M) (x : M) (w u v z : TangentSpace I x) :
    ∇²Ric x w u v z = ∇²Ric x w v u z := by
  have hcod_conn (y : M) (a b c : TangentSpace I y) : ∇Ric y a b c = ∇Ric y b a c := by
    rw [bilinTensorConn_ricciTensorCLM_eq_derivRicciTensor,
      bilinTensorConn_ricciTensorCLM_eq_derivRicciTensor]
    exact hcod.derivRicciTensor_swap_first_last y b c a
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have hL := mvfderiv_bilinTensorConn_ricciTensorCLM w U V Z hU hV hZ
  have hR := mvfderiv_bilinTensorConn_ricciTensorCLM w V U Z hV hU hZ
  rw [show (fun y ↦ ∇Ric y (U y) (V y) (Z y)) = fun y ↦ ∇Ric y (V y) (U y) (Z y) from
    funext fun y ↦ hcod_conn y (U y) (V y) (Z y)] at hL
  linarith [hcod_conn x (∇ U x w) (V x) (Z x), hcod_conn x (U x) (∇ V x w) (Z x),
    hcod_conn x (U x) (V x) (∇ Z x w)]

/-- **Elliptic Codazzi Ricci Laplacian identity**: on a Riemannian manifold with harmonic
curvature, for every $x \in M$, every finite-indexed orthonormal basis $b$ of $T_x M$, and all
$u, v \in T_x M$,
$$(\Delta \mathrm{Ric})(u, v) = \sum_l \mathrm{Ric}(u, b_l)\,\mathrm{Ric}(v, b_l)
  - \sum_{k, l} \mathrm{Ric}(b_k, b_l)\,\langle R(b_k, u)v, b_l \rangle.$$ -/
theorem bilinTensorLaplacian_ricciTensorCLM_of_hasHarmonicCurvature {ι : Type*} [Fintype ι]
    (hharm : HasHarmonicCurvature I M) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    bilinTensorLaplacian I M (ricciTensorCLM I M) x u v =
      (∑ l, (leviCivitaConnection I M).ricciTensor x u (b l) *
          (leviCivitaConnection I M).ricciTensor x v (b l)) -
        ∑ k, ∑ l, (leviCivitaConnection I M).ricciTensor x (b k) (b l) *
          ⟪(leviCivitaConnection I M).curvatureTensor x (b k) u v, b l⟫_ℝ := by
  have hcod : HasCodazziRicci I M := hasHarmonicCurvature_iff_hasCodazziRicci.mp hharm
  have hhess_zero : hessian I ∇.scalarCurvature x u v = 0 := by
    obtain ⟨U, _, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
    obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
    have hmv0 (y : M) (w : TangentSpace I y) : mvfderiv I ∇.scalarCurvature y w = 0 := by
      simpa [mvfderiv] using congrArg (fun L ↦ L w)
        (mfderiv_scalarCurvature_eq_zero_of_hasHarmonicCurvature hharm y)
    rw [hessian_apply_eq_mvfderiv_sub x
        (((∇.contMDiff_scalarCurvature (n := ⊤)).of_le (by simp)) x) U V
        (hV.mdifferentiableAt (by simp)),
      show (fun y ↦ mvfderiv I ∇.scalarCurvature y (V y)) = fun _ ↦ (0 : ℝ) from
        funext fun y ↦ hmv0 y (V y), mvfderiv_const, hmv0 x]; simp
  have hdiv_zero : ∑ k, ∇²Ric x u (b k) (b k) v = 0 := by
    have hbi := sum_secondCovariantDerivative_ricciTensorCLM x b u v
    rw [hhess_zero, mul_zero] at hbi; rw [← hbi]
    exact Finset.sum_congr rfl fun k _ ↦ secondCovariantDerivative_bilinTensor_comm_args
      ricciTensorCLM_comm (contMDiff_ricciTensorCLM I M) x u (b k) (b k) v
  rw [bilinTensorLaplacian_eq_sum I M (ricciTensorCLM I M) x b]; simp only [sum_apply]
  rw [Finset.sum_congr rfl fun k _ ↦
    secondCovariantDerivative_ricciTensorCLM_swap_mid_of_hasCodazziRicci hcod x (b k) (b k) u v]
  have hsub := sum_secondCovariantDerivative_ricciTensorCLM_sub_swap x b u v
  rw [Finset.sum_sub_distrib, hdiv_zero, sub_zero] at hsub; exact hsub

private theorem bilinTensorConn_ricciTensorCLM_eq_neg_inner_secondCovariantDerivative_mgradient
    {f : M → ℝ} {lam : ℝ} (hsol : IsGradientRicciSoliton I f lam)
    (x : M) (w u v : TangentSpace I x) :
    ∇Ric x w u v = -⟪∇.secondCovariantDerivative ∇ (mgradient I f) x w u, v⟫_ℝ := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hUd : MDiffAt (T% U) x := hU.mdifferentiableAt (by simp)
  have hVd : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
  have hRic_eq : (fun y ↦ ∇.ricciTensor y (U y) (V y)) =
      (fun y ↦ lam * inner ℝ (U y) (V y)) - fun y ↦ hessian I f y (U y) (V y) := funext fun y ↦ by
    have hy := hsol.bakryEmeryRicci_eq y (U y) (V y)
    rw [bakryEmeryRicci_apply] at hy; dsimp only [Pi.sub_apply]; linarith
  have hUV_sm : CMDiff ∞ fun y ↦ inner ℝ (U y) (V y) :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id) hU hV
  have hlam_d : MDiffAt (fun y ↦ lam * inner ℝ (U y) (V y)) x :=
    mdifferentiableAt_const.mul (hUV_sm.mdifferentiableAt (by simp))
  have hhess_d : MDiffAt (fun y ↦ hessian I f y (U y) (V y)) x := by
    rw [show (fun y ↦ hessian I f y (U y) (V y)) =
        (fun y ↦ lam * inner ℝ (U y) (V y)) - fun y ↦ ∇.ricciTensor y (U y) (V y) from
      funext fun y ↦ by have := congrFun hRic_eq y; dsimp only [Pi.sub_apply] at this ⊢; linarith]
    exact hlam_d.sub (∇.mdifferentiableAt_ricciTensor_apply hUd hVd)
  have hmet : mvfderiv I (fun y ↦ lam * inner ℝ (U y) (V y)) x w =
      lam * (inner ℝ (∇ U x w) (V x) + inner ℝ (U x) (∇ V x w)) := by
    have hm := hmc.mvfderiv_inner_eq (extend E w) hUd hVd; simp only [extend_apply_self] at hm
    change mvfderiv I (lam • fun y ↦ inner ℝ (U y) (V y)) x w = _
    rw [mvfderiv_const_smul_field, smul_apply, smul_eq_mul, hm]
  have hsec := inner_secondCovariantDerivative_mgradient_eq_mvfderiv_hessian hsol.contMDiff hU hVd w
  have hRic1 := hsol.bakryEmeryRicci_eq x (∇ U x w) (V x)
  have hRic2 := hsol.bakryEmeryRicci_eq x (U x) (∇ V x w)
  rw [bakryEmeryRicci_apply] at hRic1 hRic2
  rw [bilinTensorConn_ricciTensorCLM_eq_derivRicciTensor, ∇.derivRicciTensor_apply hUd hVd w,
    hRic_eq, mvfderiv_sub hlam_d hhess_d, sub_apply, hmet]; linarith

private theorem bilinTensorConn_ricciTensorCLM_sub_swap_of_isGradientRicciSoliton
    {f : M → ℝ} {lam : ℝ} (hsol : IsGradientRicciSoliton I f lam)
    (x : M) (w u v : TangentSpace I x) :
    ∇Ric x w u v - ∇Ric x u w v = ⟪∇.curvatureTensor x u w (mgradient I f x), v⟫_ℝ := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hsol.contMDiff
  have ht : ∇.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).mpr (torsion_leviCivitaConnection_eq_zero I)
  have hricci := ∇.secondCovariantDerivative_sub_swap_of_isTorsionFree ∇ ht hG x u w
  rw [bilinTensorConn_ricciTensorCLM_eq_neg_inner_secondCovariantDerivative_mgradient hsol,
    bilinTensorConn_ricciTensorCLM_eq_neg_inner_secondCovariantDerivative_mgradient hsol,
    ← hricci, inner_sub_left]; ring

private theorem half_hessian_scalarCurvature_of_isGradientRicciSoliton {ι : Type*} [Fintype ι]
    {f : M → ℝ} {lam : ℝ} (hsol : IsGradientRicciSoliton I f lam)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    (1 / 2 : ℝ) * hessian I ∇.scalarCurvature x u v =
      ∇Ric x u v (mgradient I f x) + lam * ∇.ricciTensor x u v -
        ∑ l, ∇.ricciTensor x u (b l) * ∇.ricciTensor x v (b l) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hsol.contMDiff
  obtain ⟨U, _, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hVd : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
  have hdrv := ∇.derivRicciTensor_apply hVd (hG.mdifferentiableAt (by simp)) (U x)
  rw [← bilinTensorConn_ricciTensorCLM_eq_derivRicciTensor] at hdrv
  have hhess := hessian_apply_eq_mvfderiv_sub x
    (((∇.contMDiff_scalarCurvature (n := ⊤)).of_le (by simp)) x)
    U V hVd
  rw [show (fun y ↦ mvfderiv I ∇.scalarCurvature y (V y)) =
      (2 : ℝ) • fun y ↦ ∇.ricciTensor y (V y) (mgradient I f y) from
      funext fun y ↦ hsol.mvfderiv_scalarCurvature_eq_two_mul_ricciTensor y (V y),
    mvfderiv_const_smul_field, smul_apply, smul_eq_mul,
    hsol.mvfderiv_scalarCurvature_eq_two_mul_ricciTensor x (∇ V x (U x))] at hhess
  have hnabla_G : ∇.ricciTensor x (V x) (∇ (mgradient I f) x (U x)) =
      lam * ∇.ricciTensor x (U x) (V x) - ∑ l, ∇.ricciTensor x (U x) (b l) *
        ∇.ricciTensor x (V x) (b l) := by
    conv_lhs => rw [← b.sum_repr' (∇ (mgradient I f) x (U x))]
    simp only [map_sum, map_smul, smul_eq_mul]
    have hcoeff (l : ι) : ⟪b l, ∇ (mgradient I f) x (U x)⟫_ℝ =
        lam * ⟪U x, b l⟫_ℝ - ∇.ricciTensor x (U x) (b l) := by
      have hsol_l := hsol.bakryEmeryRicci_eq x (U x) (b l)
      rw [bakryEmeryRicci_apply, I.hessian_eq_inner_leviCivitaConnection_mgradient,
        real_inner_comm (b l)] at hsol_l; linarith
    simp_rw [hcoeff, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    have hrep : ∑ l, ⟪U x, b l⟫_ℝ * ∇.ricciTensor x (V x) (b l) = ∇.ricciTensor x (U x) (V x) := by
      conv_rhs => rw [IsMetricCompatible.ricciTensor_comm ∇ hmc ht, ← b.sum_repr' (U x)]
      simp only [map_sum, map_smul, smul_eq_mul, real_inner_comm (U x)]
    rw [hrep]
  linarith

private theorem secondCovariantDerivative_ricciTensorCLM_sub_swap_mid_of_isGradientRicciSoliton
    {f : M → ℝ} {lam : ℝ} (hsol : IsGradientRicciSoliton I f lam)
    (x : M) (w a c d : TangentSpace I x) :
    ∇²Ric x w a c d - ∇²Ric x w c a d =
      ⟪∇.derivCurvatureTensor ∇ x w c a (mgradient I f x), d⟫_ℝ +
        ⟪∇.curvatureTensor x c a (∇ (mgradient I f) x w), d⟫_ℝ := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hsol.contMDiff
  obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
  obtain ⟨C, hC, rfl⟩ := exists_contMDiff_section_eq I E ∞ c
  obtain ⟨D, hD, rfl⟩ := exists_contMDiff_section_eq I E ∞ d
  have hdh := contMDiff_bilinTensorConn_section (contMDiff_ricciTensorCLM I M)
  have hmd_conn (X₁ X₂ X₃ : Π y : M, TangentSpace I y)
      (h₁ : CMDiff ∞ (T% X₁)) (h₂ : CMDiff ∞ (T% X₂)) (h₃ : CMDiff ∞ (T% X₃)) :
      MDiffAt (fun y ↦ ∇Ric y (X₁ y) (X₂ y) (X₃ y)) x :=
    (contMDiffAt_totalSpace_iff.mp ((((hdh x).clm_bundle_apply (h₁ x)).clm_bundle_apply
      (h₂ x)).clm_bundle_apply (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) (h₃ x))).2.mdifferentiableAt
      (by simp)
  have hL := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L w)
    (mvfderiv_sub (hmd_conn A C D hA hC hD) (hmd_conn C A D hC hA hD))
  rw [sub_apply, show ((fun y ↦ ∇Ric y (A y) (C y) (D y)) - fun y ↦ ∇Ric y (C y) (A y) (D y)) =
      fun y ↦ ⟪∇.curvatureOperator C A (mgradient I f) y, D y⟫_ℝ from funext fun y ↦ by
        rw [Pi.sub_apply, bilinTensorConn_ricciTensorCLM_sub_swap_of_isGradientRicciSoliton hsol,
          ∇.curvatureTensor_apply y hC hA hG]] at hL
  have hR := hmc.mvfderiv_inner_eq (x := x) (extend E w)
    (((∇.contMDiff_curvatureOperator hC hA hG) x).mdifferentiableAt (by simp))
    ((hD x).mdifferentiableAt (by simp))
  simp only [extend_apply_self] at hR
  have hdR := ∇.derivCurvatureTensor_apply ∇ x w hC hA hG
  have h1 := mvfderiv_bilinTensorConn_ricciTensorCLM w A C D hA hC hD
  have h2 := mvfderiv_bilinTensorConn_ricciTensorCLM w C A D hC hA hD
  have hs1 := bilinTensorConn_ricciTensorCLM_sub_swap_of_isGradientRicciSoliton hsol x (∇ A x w)
    (C x) (D x)
  have hs2 := bilinTensorConn_ricciTensorCLM_sub_swap_of_isGradientRicciSoliton hsol x (A x)
    (∇ C x w) (D x)
  have hs3 := bilinTensorConn_ricciTensorCLM_sub_swap_of_isGradientRicciSoliton hsol x (A x) (C x)
    (∇ D x w)
  have hinner_dR : ⟪∇ (∇.curvatureOperator C A (mgradient I f)) x w, D x⟫_ℝ =
      ⟪∇.derivCurvatureTensor ∇ x w (C x) (A x) (mgradient I f x), D x⟫_ℝ +
        ⟪∇.curvatureTensor x (∇ C x w) (A x) (mgradient I f x), D x⟫_ℝ +
        ⟪∇.curvatureTensor x (C x) (∇ A x w) (mgradient I f x), D x⟫_ℝ +
        ⟪∇.curvatureTensor x (C x) (A x) (∇ (mgradient I f) x w), D x⟫_ℝ := by
    rw [hdR]; simp only [inner_sub_left]; ring
  rw [(∇.curvatureTensor_apply x hC hA hG).symm] at hR; linarith

/-- **Weighted Ricci Laplacian identity for gradient Ricci solitons**: if
$\mathrm{Ric} + \mathrm{Hess}\,f = \lambda g$, then for every $x \in M$, every finite-indexed
orthonormal basis $b$ of $T_x M$, and all $u, v \in T_x M$,
$$(\Delta \mathrm{Ric})(u, v) - (\nabla_{\nabla f}\mathrm{Ric})(u, v)
  = 2\lambda\,\mathrm{Ric}(u, v)
    - 2\sum_{k, l} \mathrm{Ric}(b_k, b_l)\,\langle R(b_k, u)v, b_l \rangle.$$ -/
theorem bilinTensorLaplacian_sub_deriv_ricciTensorCLM_of_isGradientRicciSoliton
    {ι : Type*} [Fintype ι] {f : M → ℝ} {lam : ℝ} (hsol : IsGradientRicciSoliton I f lam)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    bilinTensorLaplacian I M (ricciTensorCLM I M) x u v -
        bilinTensorConn I M (ricciTensorCLM I M) x (mgradient I f x) u v =
      2 * lam * (leviCivitaConnection I M).ricciTensor x u v -
        2 * ∑ k, ∑ l, (leviCivitaConnection I M).ricciTensor x (b k) (b l) *
          ⟪(leviCivitaConnection I M).curvatureTensor x (b k) u v, b l⟫_ℝ := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  have hsum_defect : bilinTensorLaplacian I M (ricciTensorCLM I M) x u v -
        ∑ k, ∇²Ric x (b k) u (b k) v =
      (∑ k, ⟪∇.derivCurvatureTensor ∇ x (b k) u (b k) (mgradient I f x), v⟫_ℝ) +
        ∑ k, ⟪∇.curvatureTensor x u (b k) (∇ (mgradient I f) x (b k)), v⟫_ℝ := by
    rw [bilinTensorLaplacian_eq_sum I M (ricciTensorCLM I M) x b]
    simp only [sum_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦
      secondCovariantDerivative_ricciTensorCLM_sub_swap_mid_of_isGradientRicciSoliton hsol x
        (b k) (b k) u v
  have hdiv_curv : ∑ k, ⟪∇.derivCurvatureTensor ∇ x (b k) u (b k) (mgradient I f x), v⟫_ℝ =
      ∇Ric x (mgradient I f x) u v - ∇Ric x v u (mgradient I f x) := by
    have hrew (k : ι) : ⟪∇.derivCurvatureTensor ∇ x (b k) u (b k) (mgradient I f x), v⟫_ℝ =
        -⟪∇.derivCurvatureTensor ∇ x (b k) (b k) u (mgradient I f x), v⟫_ℝ := by
      rw [∇.derivCurvatureTensor_antisymm ∇ x (b k) u (b k), LinearMap.neg_apply, inner_neg_left]
    simp_rw [hrew, Finset.sum_neg_distrib,
      hmc.sum_inner_derivCurvatureTensor_self_eq_sub ht x b u (mgradient I f x) v,
      ← bilinTensorConn_ricciTensorCLM_eq_derivRicciTensor]; ring
  have hcurv_hess : ∑ k, ⟪∇.curvatureTensor x u (b k) (∇ (mgradient I f) x (b k)), v⟫_ℝ =
      lam * ∇.ricciTensor x u v -
        ∑ k, ∑ l, ∇.ricciTensor x (b k) (b l) * ⟪∇.curvatureTensor x (b k) u v, b l⟫_ℝ := by
    have hexp (k : ι) : ⟪∇.curvatureTensor x u (b k) (∇ (mgradient I f) x (b k)), v⟫_ℝ =
        ∑ l, (lam * ⟪b k, b l⟫_ℝ - ∇.ricciTensor x (b k) (b l)) *
          ⟪∇.curvatureTensor x (b k) u v, b l⟫_ℝ := by
      conv_lhs => rw [← b.sum_repr' (∇ (mgradient I f) x (b k))]
      simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hsol_kl := hsol.bakryEmeryRicci_eq x (b k) (b l)
      rw [bakryEmeryRicci_apply, I.hessian_eq_inner_leviCivitaConnection_mgradient,
        real_inner_comm (b l)] at hsol_kl
      have hinner_eq : ⟪∇.curvatureTensor x u (b k) (b l), v⟫_ℝ =
          ⟪∇.curvatureTensor x (b k) u v, b l⟫_ℝ := by
        rw [∇.curvatureTensor_antisymm x u (b k), LinearMap.neg_apply, inner_neg_left,
          hmc.inner_curvatureTensor_eq_neg x (b k) u (b l) v, neg_neg, real_inner_comm (b l)]
      rw [hinner_eq, show ⟪b l, ∇ (mgradient I f) x (b k)⟫_ℝ =
          lam * ⟪b k, b l⟫_ℝ - ∇.ricciTensor x (b k) (b l) by linarith]
    simp_rw [hexp, sub_mul, Finset.sum_sub_distrib]; congr 1
    classical
    rw [∇.ricciTensor_eq_sum_inner x b u v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd (l : ι) : lam * ⟪b k, b l⟫_ℝ * ⟪∇.curvatureTensor x (b k) u v, b l⟫_ℝ =
        if k = l then lam * ⟪b k, ∇.curvatureTensor x (b k) u v⟫_ℝ else 0 := by
      rw [orthonormal_iff_ite.mp b.orthonormal k l]; split_ifs with h
      · subst h; rw [real_inner_comm (b k)]; ring
      · ring
    simp only [hd, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hbi : ∑ k, ∇²Ric x u (b k) (b k) v = (1 / 2 : ℝ) * hessian I ∇.scalarCurvature x u v := by
    rw [← sum_secondCovariantDerivative_ricciTensorCLM x b u v]
    exact Finset.sum_congr rfl fun k _ ↦ secondCovariantDerivative_bilinTensor_comm_args
      ricciTensorCLM_comm (contMDiff_ricciTensorCLM I M) x u (b k) (b k) v
  have hricci_id := sum_secondCovariantDerivative_ricciTensorCLM_sub_swap x b u v
  rw [Finset.sum_sub_distrib, hbi] at hricci_id
  have hhess_u := half_hessian_scalarCurvature_of_isGradientRicciSoliton hsol x b u v
  have hskew_G : ∇Ric x u v (mgradient I f x) = ∇Ric x v u (mgradient I f x) := by
    have hdiff := bilinTensorConn_ricciTensorCLM_sub_swap_of_isGradientRicciSoliton hsol x
      u v (mgradient I f x)
    have hzero : ⟪∇.curvatureTensor x v u (mgradient I f x), mgradient I f x⟫_ℝ = 0 :=
      CharZero.eq_neg_self_iff.mp <| by
        simpa [real_inner_comm] using
          hmc.inner_curvatureTensor_eq_neg x v u (mgradient I f x) (mgradient I f x)
    linarith
  linarith

end RicciLaplacians

/-! ### 4. Domain-Authentic Positive and Negative Witnesses -/

section Witnesses

/-- **Positive witness (round sphere)**: the unit round $n$-sphere
$\mathbb{S}^n \subseteq \mathbb{R}^{n+1}$ has harmonic curvature. -/
theorem hasHarmonicCurvature_sphere (n : ℕ) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    HasHarmonicCurvature (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  intro _
  exact hasHarmonicCurvature_of_hasParallelCurvature <|
    (TauCeti.hasConstantSectionalCurvature_sphere
      (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).hasParallelCurvature
      (torsion_leviCivitaConnection_eq_zero (𝓡 n))

/-- **Positive witness (round sphere, Codazzi form)**: the unit round $n$-sphere
$\mathbb{S}^n \subseteq \mathbb{R}^{n+1}$ has a Codazzi Ricci tensor. -/
theorem hasCodazziRicci_sphere (n : ℕ) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    HasCodazziRicci (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  hasHarmonicCurvature_iff_hasCodazziRicci.mp (hasHarmonicCurvature_sphere n)

/-- **Positive witness (flat Euclidean space)**: flat $\mathbb{R}^n$ has harmonic curvature. -/
theorem hasHarmonicCurvature_euclideanSpace (n : ℕ) :
    HasHarmonicCurvature 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  hasHarmonicCurvature_of_hasParallelCurvature <|
    hasParallelCurvature_of_curvatureTensor_eq_zero _ fun x ↦
      curvatureTensor_leviCivitaConnection_model_space x

/-- **Negative witness ($3$-dimensional Heisenberg group $\mathrm{Nil}^3$)**: Thurston's model
geometry `TauCeti.Nil` with its left-invariant metric $dx^2 + dy^2 + (dz - x\,dy)^2$ does not have
a Codazzi Ricci tensor: on the left-invariant orthonormal frame $E_1, E_2, E_3$ at $1$,
$(\nabla_{E_1}\mathrm{Ric})(E_2, E_3) = 1/2 \neq -1/2 = (\nabla_{E_2}\mathrm{Ric})(E_1, E_3)$. -/
theorem not_hasCodazziRicci_nil :
    ¬ HasCodazziRicci 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil := by
  let _ : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ TauCeti.Nil := IsManifold.of_le (n := ω) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun p : TauCeti.Nil ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let _ : ContMDiffMul 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ TauCeti.Nil := ⟨by
    have h1 : ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        (fun pq : TauCeti.Nil × TauCeti.Nil ↦ TauCeti.Nil.toProdDiffeomorph pq.1) :=
      TauCeti.Nil.toProdDiffeomorph.contMDiff.comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        (fun pq : TauCeti.Nil × TauCeti.Nil ↦ TauCeti.Nil.toProdDiffeomorph pq.2) :=
      TauCeti.Nil.toProdDiffeomorph.contMDiff.comp contMDiff_snd
    have hp1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) ∞ (fun r : ℝ × ℝ × ℝ ↦ r.1) :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).contDiff.contMDiff
    have hp2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) ∞ (fun r : ℝ × ℝ × ℝ ↦ r.2.1) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).contDiff.contMDiff
    have hp3 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) ∞ (fun r : ℝ × ℝ × ℝ ↦ r.2.2) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).contDiff.contMDiff
    have hx := (hp1.comp h1).add (hp1.comp h2)
    have hy := (hp2.comp h1).add (hp2.comp h2)
    have hz := ((hp3.comp h1).add (hp3.comp h2)).add ((hp1.comp h1).mul (hp2.comp h2))
    refine (TauCeti.Nil.toProdDiffeomorph.symm.contMDiff.comp
      (hx.prodMk_space (hy.prodMk_space hz))).congr fun pq ↦ ?_
    ext <;> simp⟩
  intro hcod
  have hX_md (u : ℝ × ℝ × ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent
      (fun q ↦ (mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := TauCeti.Nil) u q :
        TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil)) 1 :=
    (contMDiff_mulInvariantVectorField_infty (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := TauCeti.Nil) u 1
      ).mdifferentiableAt (by simp)
  have hric (u v : ℝ × ℝ × ℝ) (p : TauCeti.Nil) :
      (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil).ricciTensor p
          (mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := TauCeti.Nil) u p)
          (mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := TauCeti.Nil) v p) =
        (-u.1 * v.1 - u.2.1 * v.2.1 + u.2.2 * v.2.2) / 2 := by
    simp only [TauCeti.Nil.ricciTensor_eq,
      TauCeti.Nil.tangentSpaceCastModel_mulInvariantVectorField]
    ring
  let e₁ : ℝ × ℝ × ℝ := (1, 0, 0)
  let e₂ : ℝ × ℝ × ℝ := (0, 1, 0)
  let e₃ : ℝ × ℝ × ℝ := (0, 0, 1)
  have hd1 := (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil).derivRicciTensor_apply
    (hX_md e₂) (hX_md e₃)
    (mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := TauCeti.Nil) e₁ 1)
  have hd2 := (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil).derivRicciTensor_apply
    (hX_md e₁) (hX_md e₃)
    (mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := TauCeti.Nil) e₂ 1)
  rw [show (fun q ↦ (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil).ricciTensor q
        (mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := TauCeti.Nil) e₂ q)
        (mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := TauCeti.Nil) e₃ q)) = fun _ ↦ 0 from
      funext fun q ↦ by rw [hric]; norm_num [e₂, e₃],
    mvfderiv_const, zero_apply,
    TauCeti.Nil.leviCivitaConnection_mulInvariantVectorField e₁ e₂ 1,
    TauCeti.Nil.leviCivitaConnection_mulInvariantVectorField e₁ e₃ 1, hric, hric] at hd1
  rw [show (fun q ↦ (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil).ricciTensor q
        (mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := TauCeti.Nil) e₁ q)
        (mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := TauCeti.Nil) e₃ q)) = fun _ ↦ 0 from
      funext fun q ↦ by rw [hric]; norm_num [e₁, e₃],
    mvfderiv_const, zero_apply,
    TauCeti.Nil.leviCivitaConnection_mulInvariantVectorField e₂ e₁ 1,
    TauCeti.Nil.leviCivitaConnection_mulInvariantVectorField e₂ e₃ 1, hric, hric] at hd2
  have hswap := hcod.derivRicciTensor_swap_first_last 1
    (mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := TauCeti.Nil) e₂ 1)
    (mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := TauCeti.Nil) e₃ 1)
    (mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := TauCeti.Nil) e₁ 1)
  norm_num [e₁, e₂, e₃] at hd1 hd2; linarith

/-- **Negative witness ($3$-dimensional Heisenberg group $\mathrm{Nil}^3$, harmonic curvature)**:
`TauCeti.Nil` with its standard left-invariant metric does not have harmonic curvature. -/
theorem not_hasHarmonicCurvature_nil :
    ¬ HasHarmonicCurvature 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil := by
  let _ : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ TauCeti.Nil := IsManifold.of_le (n := ω) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun p : TauCeti.Nil ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  exact fun hharm ↦ not_hasCodazziRicci_nil (hasHarmonicCurvature_iff_hasCodazziRicci.mp hharm)

end Witnesses

end TauCeti.Manifold
