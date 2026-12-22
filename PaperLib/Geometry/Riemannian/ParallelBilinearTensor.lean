/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HarmonicCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Divergence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.SMul
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Second
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Trace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz

import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Parallel Bilinear Tensors, Ricci Symmetry, and Pseudo-Ricci-Symmetric Manifolds

This module develops the curvature-commutator identity for parallel bilinear forms on smooth
vector bundles and specializes it to the Ricci tensor of Riemannian manifolds, establishing the
classical hierarchy between Ricci-flat, Ricci-symmetric ($\nabla\mathrm{Ric} = 0$), and
Ricci-semisymmetric ($R \cdot \mathrm{Ric} = 0$) manifolds, together with Chaki's contraction lemma
and the Arslan–Deszcz–Ezentaş–Murathan–Özgür (2001) nonexistence theorem for pseudo-Ricci-symmetric
manifolds with harmonic curvature.

## Main declarations

- `CovariantDerivative.SmoothBilinearPair`,
  `CovariantDerivative.curvatureTensor_bilinear_add_comm_eq_zero`:
  any parallel field of continuous bilinear forms $b$ with smooth pairings on a smooth
  finite-rank vector bundle satisfies the curvature skew-symmetry
  $b(R(u, v)w, z) + b(w, R(u, v)z) = 0$.
- `CovariantDerivative.smoothBilinearPair_ricciTensor`,
  `CovariantDerivative.curvatureTensor_ricciTensor_add_comm_eq_zero`:
  specialization to the Ricci tensor of an arbitrary smooth connection on the tangent bundle.
- `CovariantDerivative.IsRicciSymmetric`, `CovariantDerivative.IsRicciSemisymmetric`,
  `CovariantDerivative.IsRicciFlat`, `CovariantDerivative.IsRicciSymmetric.isRicciSemisymmetric`,
  `CovariantDerivative.IsRicciFlat.isRicciSymmetric`,
  `CovariantDerivative.IsRicciSymmetric.hasCodazziRicci`,
  `CovariantDerivative.IsRicciSymmetric.hasHarmonicCurvature`:
  the Riemannian hierarchy $\mathrm{Ric} = 0 \implies \nabla\mathrm{Ric} = 0 \implies
  R \cdot \mathrm{Ric} = 0$ and $\nabla\mathrm{Ric} = 0 \implies \delta\mathrm{Rm} = 0$.
- `CovariantDerivative.SatisfiesPseudoRicciSymmEq`, `CovariantDerivative.IsPseudoRicciSymmetric`,
  `CovariantDerivative.ricciTensor_rieszDual_eq_zero_of_satisfiesPseudoRicciSymmEq`,
  `CovariantDerivative.ricciTensor_sharp_eq_zero_of_satisfiesPseudoRicciSymmEq`,
  `CovariantDerivative.ricciTensor_eq_zero_of_satisfiesPseudoRicciSymmEq_of_hasHarmonicCurvature`,
  `CovariantDerivative.not_isPseudoRicciSymmetric_of_hasHarmonicCurvature_of_forall_ne_zero`:
  Chaki's contraction lemma $\mathrm{Ric}(A, \cdot) = 0$ and Arslan et al. (2001, Theorem 2.2)
  showing that harmonic curvature together with the pseudo-Ricci-symmetric equation forces
  $\mathrm{Ric}_x = 0$ wherever $\alpha_x \neq 0$.
- `CovariantDerivative.isRicciFlat_euclideanSpace`,
  `CovariantDerivative.isRicciSymmetric_euclideanSpace`,
  `CovariantDerivative.isRicciSymmetric_sphere`,
  `CovariantDerivative.not_isRicciFlat_sphere`,
  `CovariantDerivative.not_isRicciSymmetric_nil`:
  domain-authentic witnesses on $\mathbb{R}^n$, $\mathbb{S}^n$ ($n \ge 2$), and $\mathrm{Nil}^3$.

## References

- M. C. Chaki, *On pseudo Ricci symmetric manifolds*, Bulg. J. Phys. **15** (1988), 526–531.
- K. Arslan, R. Deszcz, R. Ezentaş, C. Murathan, and C. Özgür,
  *On pseudosymmetry type curvature conditions*,
  Facta Univ. Ser. Math. Inform. **16** (2001), 71–82.
* Punam Gupta, Sanjay Kumar Singh, *Second Order parallel tensor on generalized f.pk-space form
  and hypersurfaces of generalized f.pk-space form*, arXiv:2010.05548 (2020) (source licensed
  under CC BY 4.0).
-/

public noncomputable section

open Bundle FiberBundle Manifold Module VectorField
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace CovariantDerivative

/-! ### 1. Curvature-Commutator Identity for Parallel Bilinear Forms -/

section ParallelBilinearForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]

/-- A field of continuous bilinear forms `b` on the fibres of `V → M` has **smooth pairings** if
evaluating `b` on any two globally $C^\infty$ sections produces a $C^2$ scalar function
$y \mapsto b_y(\sigma(y), \tau(y))$ on $M$. -/
def SmoothBilinearPair (b : (x : M) → V x →L[ℝ] V x →L[ℝ] ℝ) : Prop :=
  ∀ ⦃σ τ : Π x : M, V x⦄, CMDiff ∞ (T% σ) → CMDiff ∞ (T% τ) →
    ContMDiff I 𝓘(ℝ) 2 (fun y ↦ b y (σ y) (τ y))

/-- Unfolded characterization of `CovariantDerivative.SmoothBilinearPair`. -/
theorem smoothBilinearPair_def (b : (x : M) → V x →L[ℝ] V x →L[ℝ] ℝ) :
    SmoothBilinearPair I F b ↔
      ∀ ⦃σ τ : Π x : M, V x⦄, CMDiff ∞ (T% σ) → CMDiff ∞ (T% τ) →
        ContMDiff I 𝓘(ℝ) 2 (fun y ↦ b y (σ y) (τ y)) :=
  Iff.rfl

/-- Simp characterization of `CovariantDerivative.SmoothBilinearPair`. -/
@[simp, grind =]
theorem smoothBilinearPair_iff (b : (x : M) → V x →L[ℝ] V x →L[ℝ] ℝ) :
    SmoothBilinearPair I F b ↔
      ∀ ⦃σ τ : Π x : M, V x⦄, CMDiff ∞ (T% σ) → CMDiff ∞ (T% τ) →
        ContMDiff I 𝓘(ℝ) 2 (fun y ↦ b y (σ y) (τ y)) :=
  Iff.rfl

variable {I F}

/-- Applying a bilinear form with smooth pairings to two globally smooth sections yields a
$C^2$ scalar function. -/
theorem SmoothBilinearPair.contMDiff {b : (x : M) → V x →L[ℝ] V x →L[ℝ] ℝ}
    (hb : SmoothBilinearPair I F b) {σ τ : Π x : M, V x}
    (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ)) :
    ContMDiff I 𝓘(ℝ) 2 (fun y ↦ b y (σ y) (τ y)) :=
  hb hσ hτ

/-- A bilinear form with smooth pairings pairs any two sections differentiable at `x` to a scalar
function differentiable at `x`. -/
theorem SmoothBilinearPair.mdifferentiableAt_apply
    [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ F]
    [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    {b : (x : M) → V x →L[ℝ] V x →L[ℝ] ℝ}
    (hb : SmoothBilinearPair I F b) {x : M} {σ τ : Π y : M, V y}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ b y (σ y) (τ y)) x := by
  let e := trivializationAt F V x
  let finB := Module.finBasis ℝ F
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  obtain ⟨s, hs, hseq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) finB le_rfl hx
  have hfin {f : Fin (Module.finrank ℝ F) → M → ℝ} (hf : ∀ i, MDiffAt (f i) x) :
      MDiffAt (fun y ↦ ∑ i, f i y) x := by
    simpa only [Finset.sum_fn] using MDifferentiableAt.sum (t := Finset.univ) fun i _ ↦ hf i
  have hsum : MDiffAt (fun y ↦ ∑ i, ∑ j, e.localFrameCoeff I finB i y (σ y) *
      e.localFrameCoeff I finB j y (τ y) * b y (s i y) (s j y)) x :=
    hfin fun i ↦ hfin fun j ↦
      ((mdifferentiableAt_localFrameCoeff finB hx hσ i).mul
        (mdifferentiableAt_localFrameCoeff finB hx hτ j)).mul
        (((hb (hs i) (hs j)) x).mdifferentiableAt (by simp))
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [e.eventually_eq_localFrame_sum_coeff_smul (I := I) finB (s := σ) hx,
    e.eventually_eq_localFrame_sum_coeff_smul (I := I) finB (s := τ) hx,
    hseq] with y hσy hτy hsy
  have hσy' : σ y = ∑ i, e.localFrameCoeff I finB i y (σ y) • s i y := by
    simpa only [hsy] using hσy
  have hτy' : τ y = ∑ j, e.localFrameCoeff I finB j y (τ y) • s j y := by
    simpa only [hsy] using hτy
  conv_lhs => rw [hσy', hτy']
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Curvature-commutator identity for parallel bilinear forms**: if `b` is a parallel field of
continuous bilinear forms ($\nabla b = 0$) with smooth pairings on a smooth finite-rank vector
bundle $V \to M$, then every curvature endomorphism $R(u, v)$ is skew-adjoint with respect to
`b`, i.e., $b_x(R(u, v)w, z) + b_x(w, R(u, v)z) = 0$. -/
theorem curvatureTensor_bilinear_add_comm_eq_zero
    [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
    {b : (x : M) → V x →L[ℝ] V x →L[ℝ] ℝ}
    (hb : SmoothBilinearPair I F b) (hpar : ∀ x : M, cov.derivBilinearTensor b x = 0)
    (x : M) (u v : TangentSpace I x) (w z : V x) :
    b x (cov.curvatureTensor x u v w) z + b x w (cov.curvatureTensor x u v z) = 0 := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I F ∞ w
  obtain ⟨τ, hτ, rfl⟩ := exists_contMDiff_section_eq I F ∞ z
  have hprod : ∀ ⦃y : M⦄ ⦃σ' τ' : Π p : M, V p⦄,
      MDiffAt (T% σ') y → MDiffAt (T% τ') y → ∀ t : TangentSpace I y,
      mvfderiv I (fun p ↦ b p (σ' p) (τ' p)) y t =
        b y (cov σ' y t) (τ' y) + b y (σ' y) (cov τ' y t) :=
    (cov.derivBilinearTensor_eq_zero_iff (fun _ _ _ h₁ h₂ ↦
      hb.mdifferentiableAt_apply h₁ h₂)).mp hpar
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hcomm := mvfderiv_mlieBracket ((hb hσ hτ) x)
    (by rw [minSmoothness_of_isRCLikeNormedField])
    ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))
  have hderiv {W Z : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) (hZ : CMDiff ∞ (T% Z)) :
      mvfderiv I (fun y ↦ mvfderiv I (fun p ↦ b p (σ p) (τ p)) y (Z y)) x (W x) =
        b x (cov (fun y ↦ cov σ y (Z y)) x (W x)) (τ x) +
          b x (cov σ x (Z x)) (cov τ x (W x)) +
          (b x (cov σ x (W x)) (cov τ x (Z x)) +
            b x (σ x) (cov (fun y ↦ cov τ y (Z y)) x (W x))) := by
    have hZσ := cov.contMDiff_apply hZ hσ
    have hZτ := cov.contMDiff_apply hZ hτ
    have hfun : (fun y ↦ mvfderiv I (fun p ↦ b p (σ p) (τ p)) y (Z y)) =
        fun y ↦ b y (cov σ y (Z y)) (τ y) + b y (σ y) (cov τ y (Z y)) :=
      funext fun y ↦ hprod ((hσ y).mdifferentiableAt (by simp))
        ((hτ y).mdifferentiableAt (by simp)) (Z y)
    have hd₁ : MDiffAt (fun y ↦ b y (cov σ y (Z y)) (τ y)) x :=
      hb.mdifferentiableAt_apply ((hZσ x).mdifferentiableAt (by simp))
        ((hτ x).mdifferentiableAt (by simp))
    have hd₂ : MDiffAt (fun y ↦ b y (σ y) (cov τ y (Z y))) x :=
      hb.mdifferentiableAt_apply ((hσ x).mdifferentiableAt (by simp))
        ((hZτ x).mdifferentiableAt (by simp))
    rw [hfun, mvfderiv_fun_add hd₁ hd₂, add_apply,
      hprod ((hZσ x).mdifferentiableAt (by simp)) ((hτ x).mdifferentiableAt (by simp)) (W x),
      hprod ((hσ x).mdifferentiableAt (by simp)) ((hZτ x).mdifferentiableAt (by simp)) (W x)]
  rw [hprod ((hσ x).mdifferentiableAt (by simp)) ((hτ x).mdifferentiableAt (by simp))
      (mlieBracket I X Y x),
    hderiv hX hY, hderiv hY hX] at hcomm
  rw [curvatureTensor_apply cov x hX hY hσ, curvatureTensor_apply cov x hX hY hτ,
    curvatureOperator_apply, curvatureOperator_apply]
  simp only [map_sub, sub_apply]
  linarith

/-- The Ricci tensor of any smooth connection on the tangent bundle has smooth pairings. -/
theorem smoothBilinearPair_ricciTensor
    [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    SmoothBilinearPair I E (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) := by
  intro σ τ hσ hτ x
  simpa only [LinearMap.toContinuousBilinearMap_apply] using
    (cov.contMDiffAt_ricciTensor_apply (hσ x) (hτ x)).of_le (by simp)

/-- For any smooth connection on the tangent bundle with parallel Ricci tensor
($\nabla\mathrm{Ric} = 0$), the curvature endomorphism acts skew-adjointly on $\mathrm{Ric}$:
$\mathrm{Ric}_x(R(u, v)w, z) + \mathrm{Ric}_x(w, R(u, v)z) = 0$. -/
theorem curvatureTensor_ricciTensor_add_comm_eq_zero
    [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞]
    (hpar : ∀ x : M, cov.derivRicciTensor x = 0)
    (x : M) (u v w z : TangentSpace I x) :
    cov.ricciTensor x (cov.curvatureTensor x u v w) z +
      cov.ricciTensor x w (cov.curvatureTensor x u v z) = 0 := by
  have hb : ∀ x : M,
      cov.derivBilinearTensor (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x = 0 := by
    intro y
    rw [← cov.derivRicciTensor_def y]
    exact hpar y
  simpa only [LinearMap.toContinuousBilinearMap_apply] using
    curvatureTensor_bilinear_add_comm_eq_zero (smoothBilinearPair_ricciTensor cov) hb x u v w z

end ParallelBilinearForms

/-! ### 2. Ricci-Symmetric, Ricci-Semisymmetric, and Ricci-Flat Manifolds -/

section RicciSymmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth Riemannian manifold $(M, g)$ is **Ricci-symmetric** if its Ricci tensor is parallel
under the Levi-Civita connection: $\nabla\mathrm{Ric} = 0$ identically on $M$. -/
def IsRicciSymmetric : Prop :=
  ∀ x : M, (leviCivitaConnection I M).derivRicciTensor x = 0

/-- Unfolded characterization of `CovariantDerivative.IsRicciSymmetric`. -/
theorem isRicciSymmetric_def :
    IsRicciSymmetric I M ↔ ∀ x : M, (leviCivitaConnection I M).derivRicciTensor x = 0 :=
  Iff.rfl

/-- Simp characterization of `CovariantDerivative.IsRicciSymmetric`. -/
@[simp, grind =]
theorem isRicciSymmetric_iff :
    IsRicciSymmetric I M ↔ ∀ x : M, (leviCivitaConnection I M).derivRicciTensor x = 0 :=
  Iff.rfl

/-- A smooth Riemannian manifold $(M, g)$ is **Ricci-semisymmetric** if $R \cdot \mathrm{Ric} = 0$,
that is, $\mathrm{Ric}_x(R(u, v)w, z) + \mathrm{Ric}_x(w, R(u, v)z) = 0$ for all $x \in M$ and
$u, v, w, z \in T_x M$. -/
def IsRicciSemisymmetric : Prop :=
  ∀ (x : M) (u v w z : TangentSpace I x),
    (leviCivitaConnection I M).ricciTensor x
        ((leviCivitaConnection I M).curvatureTensor x u v w) z +
      (leviCivitaConnection I M).ricciTensor x w
        ((leviCivitaConnection I M).curvatureTensor x u v z) = 0

/-- Unfolded characterization of `CovariantDerivative.IsRicciSemisymmetric`. -/
theorem isRicciSemisymmetric_def :
    IsRicciSemisymmetric I M ↔
      ∀ (x : M) (u v w z : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x
            ((leviCivitaConnection I M).curvatureTensor x u v w) z +
          (leviCivitaConnection I M).ricciTensor x w
            ((leviCivitaConnection I M).curvatureTensor x u v z) = 0 :=
  Iff.rfl

/-- Characterization of `CovariantDerivative.IsRicciSemisymmetric`. -/
@[grind =]
theorem isRicciSemisymmetric_iff :
    IsRicciSemisymmetric I M ↔
      ∀ (x : M) (u v w z : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x
            ((leviCivitaConnection I M).curvatureTensor x u v w) z +
          (leviCivitaConnection I M).ricciTensor x w
            ((leviCivitaConnection I M).curvatureTensor x u v z) = 0 :=
  Iff.rfl

/-- A smooth Riemannian manifold $(M, g)$ is **Ricci-flat** if its Ricci tensor vanishes
identically: $\mathrm{Ric}_x = 0$ at every $x \in M$. -/
def IsRicciFlat : Prop :=
  ∀ x : M, (leviCivitaConnection I M).ricciTensor x = 0

/-- Unfolded characterization of `CovariantDerivative.IsRicciFlat`. -/
theorem isRicciFlat_def :
    IsRicciFlat I M ↔ ∀ x : M, (leviCivitaConnection I M).ricciTensor x = 0 :=
  Iff.rfl

/-- Simp characterization of `CovariantDerivative.IsRicciFlat`. -/
@[simp, grind =]
theorem isRicciFlat_iff :
    IsRicciFlat I M ↔ ∀ x : M, (leviCivitaConnection I M).ricciTensor x = 0 :=
  Iff.rfl

variable {I M}

/-- Pointwise evaluation characterization of `CovariantDerivative.IsRicciFlat`. -/
theorem isRicciFlat_iff_forall_apply :
    IsRicciFlat I M ↔
      ∀ (x : M) (u v : TangentSpace I x), (leviCivitaConnection I M).ricciTensor x u v = 0 := by
  rw [isRicciFlat_def]
  refine ⟨fun h x u v ↦ by rw [h x]; rfl, fun h x ↦ ?_⟩
  ext u v
  exact h x u v

/-- **Ricci-symmetric implies Ricci-semisymmetric** ($\nabla\mathrm{Ric} = 0 \implies
R \cdot \mathrm{Ric} = 0$). -/
theorem IsRicciSymmetric.isRicciSemisymmetric (h : IsRicciSymmetric I M) :
    IsRicciSemisymmetric I M := by
  rw [isRicciSemisymmetric_def]
  exact curvatureTensor_ricciTensor_add_comm_eq_zero ((isRicciSymmetric_def I M).mp h)

/-- **Ricci-flat implies Ricci-symmetric** ($\mathrm{Ric} = 0 \implies \nabla\mathrm{Ric} = 0$). -/
theorem IsRicciFlat.isRicciSymmetric (h : IsRicciFlat I M) :
    IsRicciSymmetric I M := by
  rw [isRicciSymmetric_def]
  intro x
  ext u v w
  have hU : MDiffAt (T% (extend E u)) x := mdifferentiableAt_extend I E u
  have hV : MDiffAt (T% (extend E v)) x := mdifferentiableAt_extend I E v
  have hdrv := (leviCivitaConnection I M).derivRicciTensor_apply hU hV w
  simp only [extend_apply_self] at hdrv
  have hzero : (fun y ↦ (leviCivitaConnection I M).ricciTensor y
      (extend E u y) (extend E v y)) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ by rw [h y]; rfl
  rw [hdrv, hzero, mvfderiv_const, h x]
  simp

/-- **Ricci-flat implies Ricci-semisymmetric**. -/
theorem IsRicciFlat.isRicciSemisymmetric (h : IsRicciFlat I M) :
    IsRicciSemisymmetric I M :=
  h.isRicciSymmetric.isRicciSemisymmetric

/-- Every Ricci-symmetric Riemannian manifold has a Codazzi Ricci tensor. -/
theorem IsRicciSymmetric.hasCodazziRicci (h : IsRicciSymmetric I M) :
    TauCeti.Manifold.HasCodazziRicci I M := by
  rw [TauCeti.Manifold.hasCodazziRicci_def]
  intro x u v w
  simp [h x]

/-- Every Ricci-symmetric Riemannian manifold has harmonic curvature ($\delta\mathrm{Rm} = 0$). -/
theorem IsRicciSymmetric.hasHarmonicCurvature (h : IsRicciSymmetric I M) :
    TauCeti.Manifold.HasHarmonicCurvature I M :=
  TauCeti.Manifold.hasHarmonicCurvature_iff_hasCodazziRicci.mpr h.hasCodazziRicci

end RicciSymmetry

/-! ### 3. Pseudo-Ricci-Symmetric Manifolds, Chaki's Lemma, and Arslan et al. (2001) -/

section PseudoRicciSymmetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth Riemannian manifold $(M, g)$ satisfies **Chaki's pseudo-Ricci-symmetric equation**
with respect to a $1$-form $\alpha$ if at every $x \in M$ and for all $u, v, w \in T_x M$,
$$(\nabla_u \mathrm{Ric})(v, w) = 2\alpha(u)\,\mathrm{Ric}(v, w) + \alpha(v)\,\mathrm{Ric}(u, w)
  + \alpha(w)\,\mathrm{Ric}(u, v).$$
Since `CovariantDerivative.derivRicciTensor` places the differentiation direction last, this reads
`derivRicciTensor x v w u = ...`. -/
def SatisfiesPseudoRicciSymmEq (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    (leviCivitaConnection I M).derivRicciTensor x v w u =
      2 * α x u * (leviCivitaConnection I M).ricciTensor x v w +
        α x v * (leviCivitaConnection I M).ricciTensor x u w +
        α x w * (leviCivitaConnection I M).ricciTensor x u v

/-- Unfolded characterization of `CovariantDerivative.SatisfiesPseudoRicciSymmEq`. -/
theorem satisfiesPseudoRicciSymmEq_def (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    SatisfiesPseudoRicciSymmEq I M α ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        (leviCivitaConnection I M).derivRicciTensor x v w u =
          2 * α x u * (leviCivitaConnection I M).ricciTensor x v w +
            α x v * (leviCivitaConnection I M).ricciTensor x u w +
            α x w * (leviCivitaConnection I M).ricciTensor x u v :=
  Iff.rfl

/-- Characterization of `CovariantDerivative.SatisfiesPseudoRicciSymmEq`. -/
@[grind =]
theorem satisfiesPseudoRicciSymmEq_iff (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    SatisfiesPseudoRicciSymmEq I M α ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        (leviCivitaConnection I M).derivRicciTensor x v w u =
          2 * α x u * (leviCivitaConnection I M).ricciTensor x v w +
            α x v * (leviCivitaConnection I M).ricciTensor x u w +
            α x w * (leviCivitaConnection I M).ricciTensor x u v :=
  Iff.rfl

/-- A smooth Riemannian manifold $(M, g)$ is **pseudo-Ricci-symmetric** (in the sense of Chaki,
1988) with associated $1$-form $\alpha$ if it is non-flat, non-Ricci-flat, $\alpha$ is nonzero,
and Chaki's pseudo-Ricci-symmetric equation holds on $M$. -/
def IsPseudoRicciSymmetric (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) : Prop :=
  (∃ x : M, (leviCivitaConnection I M).curvatureTensor x ≠ 0) ∧
    (∃ x : M, (leviCivitaConnection I M).ricciTensor x ≠ 0) ∧
    (∃ x : M, α x ≠ 0) ∧
    SatisfiesPseudoRicciSymmEq I M α

/-- Unfolded characterization of `CovariantDerivative.IsPseudoRicciSymmetric`. -/
theorem isPseudoRicciSymmetric_def (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    IsPseudoRicciSymmetric I M α ↔
      (∃ x : M, (leviCivitaConnection I M).curvatureTensor x ≠ 0) ∧
        (∃ x : M, (leviCivitaConnection I M).ricciTensor x ≠ 0) ∧
        (∃ x : M, α x ≠ 0) ∧
        SatisfiesPseudoRicciSymmEq I M α :=
  Iff.rfl

/-- Characterization of `CovariantDerivative.IsPseudoRicciSymmetric`. -/
@[grind =]
theorem isPseudoRicciSymmetric_iff (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    IsPseudoRicciSymmetric I M α ↔
      (∃ x : M, (leviCivitaConnection I M).curvatureTensor x ≠ 0) ∧
        (∃ x : M, (leviCivitaConnection I M).ricciTensor x ≠ 0) ∧
        (∃ x : M, α x ≠ 0) ∧
        SatisfiesPseudoRicciSymmEq I M α :=
  Iff.rfl

variable {I M}

/-- **Chaki's contraction lemma** (Riesz-dual form): if $(M, g)$ satisfies the
pseudo-Ricci-symmetric equation with $1$-form $\alpha$, then at every $x \in M$ the Riesz dual
$A_x = \alpha_x^\sharp$ lies in the kernel of $\mathrm{Ric}_x$:
$\mathrm{Ric}_x(\alpha_x^\sharp, v) = 0$ for all $v \in T_x M$. -/
theorem ricciTensor_rieszDual_eq_zero_of_satisfiesPseudoRicciSymmEq
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hprs : SatisfiesPseudoRicciSymmEq I M α)
    (x : M) (v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x
      (Riemannian.Tensor.rieszDual (I := I) x (α x)) v = 0 := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let A := Riemannian.Tensor.rieszDual (I := I) x (α x)
  have hsum_alpha (w : TangentSpace I x) :
      ∑ i, α x (b i) * (leviCivitaConnection I M).ricciTensor x (b i) w =
        (leviCivitaConnection I M).ricciTensor x A w := by
    have hrep : A = ∑ i, α x (b i) • b i := by
      conv_lhs => rw [← b.sum_repr' A]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm, Riemannian.Tensor.inner_rieszDual]
    conv_rhs => rw [hrep]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hScal : mvfderiv I (leviCivitaConnection I M).scalarCurvature x v =
      2 * α x v * (leviCivitaConnection I M).scalarCurvature x +
        2 * (leviCivitaConnection I M).ricciTensor x A v := by
    rw [← hmc.sum_derivRicciTensor_self_eq_mvfderiv_scalarCurvature x b v]
    have hterm (i) :
        (leviCivitaConnection I M).derivRicciTensor x (b i) (b i) v =
          2 * α x v * (leviCivitaConnection I M).ricciTensor x (b i) (b i) +
            2 * (α x (b i) * (leviCivitaConnection I M).ricciTensor x (b i) v) := by
      have hcomm := IsMetricCompatible.ricciTensor_comm _ hmc ht x v (b i)
      have h1 := hprs x v (b i) (b i)
      rw [hcomm] at h1
      linarith
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← (leviCivitaConnection I M).scalarCurvature_eq_sum x b, hsum_alpha]
  have hDiv : mvfderiv I (leviCivitaConnection I M).scalarCurvature x v =
      2 * (3 * (leviCivitaConnection I M).ricciTensor x A v +
        α x v * (leviCivitaConnection I M).scalarCurvature x) := by
    rw [← hmc.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature ht x b v]
    congr 1
    have hterm (i) :
        (leviCivitaConnection I M).derivRicciTensor x (b i) v (b i) =
          3 * (α x (b i) * (leviCivitaConnection I M).ricciTensor x (b i) v) +
            α x v * (leviCivitaConnection I M).ricciTensor x (b i) (b i) := by
      linarith [hprs x (b i) (b i) v]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← (leviCivitaConnection I M).scalarCurvature_eq_sum x b, hsum_alpha]
  linarith

/-- **Chaki's contraction lemma** (vector-field / sharp witness form): if $(M, g)$ satisfies the
pseudo-Ricci-symmetric equation with $1$-form $\alpha$ and $a \in T_x M$ represents $\alpha_x$
via $\langle a, w\rangle = \alpha_x(w)$ for all $w \in T_x M$, then
$\mathrm{Ric}_x(a, v) = 0$ for all $v \in T_x M$. -/
theorem ricciTensor_sharp_eq_zero_of_satisfiesPseudoRicciSymmEq
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hprs : SatisfiesPseudoRicciSymmEq I M α)
    (x : M) {a : TangentSpace I x} (ha : ∀ w : TangentSpace I x, ⟪a, w⟫_ℝ = α x w)
    (v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x a v = 0 := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hdual : a = Riemannian.Tensor.rieszDual (I := I) x (α x) :=
    Riemannian.Tensor.eq_rieszDual_iff_inner_eq.mpr ha
  rw [hdual]
  exact ricciTensor_rieszDual_eq_zero_of_satisfiesPseudoRicciSymmEq hprs x v

/-- **Arslan–Deszcz–Ezentaş–Murathan–Özgür (2001, Theorem 2.2)**, Codazzi form: if $(M, g)$ has a
Codazzi Ricci tensor and satisfies the pseudo-Ricci-symmetric equation with $1$-form $\alpha$, then
$\mathrm{Ric}_x = 0$ at every point $x \in M$ where $\alpha_x \neq 0$. -/
theorem ricciTensor_eq_zero_of_satisfiesPseudoRicciSymmEq_of_hasCodazziRicci
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hprs : SatisfiesPseudoRicciSymmEq I M α)
    (hcod : TauCeti.Manifold.HasCodazziRicci I M)
    {x : M} (hα : α x ≠ 0) :
    (leviCivitaConnection I M).ricciTensor x = 0 := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  let A := Riemannian.Tensor.rieszDual (I := I) x (α x)
  have hA_ne : A ≠ 0 := by
    intro h0
    apply hα
    ext w
    have hinner := Riemannian.Tensor.inner_rieszDual (I := I) (α x) w
    change ⟪A, w⟫_ℝ = α x w at hinner
    rw [h0, inner_zero_left] at hinner
    simpa only [zero_apply] using hinner.symm
  have hαA_ne : α x A ≠ 0 := by
    have hinner := Riemannian.Tensor.inner_rieszDual (I := I) (α x) A
    change ⟪A, A⟫_ℝ = α x A at hinner
    rw [← hinner]
    exact inner_self_eq_zero.not.mpr hA_ne
  have hswap (u v w : TangentSpace I x) :
      α x u * (leviCivitaConnection I M).ricciTensor x v w =
        α x w * (leviCivitaConnection I M).ricciTensor x v u := by
    have heq1 := hprs x u v w
    have heq2 := hprs x w v u
    have hcod_vwu := (TauCeti.Manifold.hasCodazziRicci_def I M).mp hcod x v w u
    have h1 := IsMetricCompatible.ricciTensor_comm _ hmc ht x u v
    have h2 := IsMetricCompatible.ricciTensor_comm _ hmc ht x u w
    have h3 := IsMetricCompatible.ricciTensor_comm _ hmc ht x w v
    rw [h1] at heq1
    rw [← h2, h3] at heq2
    linarith
  ext v w
  have hkey := hswap A v w
  have hRic_vA : (leviCivitaConnection I M).ricciTensor x v A = 0 := by
    rw [IsMetricCompatible.ricciTensor_comm _ hmc ht x v A]
    exact ricciTensor_rieszDual_eq_zero_of_satisfiesPseudoRicciSymmEq hprs x v
  rw [hRic_vA, mul_zero] at hkey
  exact (mul_eq_zero.mp hkey).resolve_left hαA_ne

/-- **Arslan–Deszcz–Ezentaş–Murathan–Özgür (2001, Theorem 2.2)**: if $(M, g)$ has harmonic
curvature ($\delta\mathrm{Rm} = 0$) and satisfies Chaki's pseudo-Ricci-symmetric equation with
$1$-form $\alpha$, then $\mathrm{Ric}_x = 0$ at every point $x \in M$ where $\alpha_x \neq 0$. -/
theorem ricciTensor_eq_zero_of_satisfiesPseudoRicciSymmEq_of_hasHarmonicCurvature
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hprs : SatisfiesPseudoRicciSymmEq I M α)
    (hharm : TauCeti.Manifold.HasHarmonicCurvature I M)
    {x : M} (hα : α x ≠ 0) :
    (leviCivitaConnection I M).ricciTensor x = 0 :=
  ricciTensor_eq_zero_of_satisfiesPseudoRicciSymmEq_of_hasCodazziRicci hprs
    (TauCeti.Manifold.hasHarmonicCurvature_iff_hasCodazziRicci.mp hharm) hα

/-- Under harmonic curvature and a nowhere-vanishing $1$-form $\alpha$, Chaki's
pseudo-Ricci-symmetric equation forces $(M, g)$ to be Ricci-flat. -/
theorem isRicciFlat_of_satisfiesPseudoRicciSymmEq_of_hasHarmonicCurvature
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hprs : SatisfiesPseudoRicciSymmEq I M α)
    (hharm : TauCeti.Manifold.HasHarmonicCurvature I M)
    (hα : ∀ x : M, α x ≠ 0) :
    IsRicciFlat I M :=
  fun x ↦ ricciTensor_eq_zero_of_satisfiesPseudoRicciSymmEq_of_hasHarmonicCurvature
    hprs hharm (hα x)

/-- **Nonexistence of pseudo-Ricci-symmetric manifolds with harmonic curvature** (Arslan et al.,
2001): no Riemannian manifold with harmonic curvature can be pseudo-Ricci-symmetric with a
nowhere-vanishing associated $1$-form $\alpha$. -/
theorem not_isPseudoRicciSymmetric_of_hasHarmonicCurvature_of_forall_ne_zero
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hharm : TauCeti.Manifold.HasHarmonicCurvature I M)
    (hα : ∀ x : M, α x ≠ 0) :
    ¬ IsPseudoRicciSymmetric I M α := by
  intro ⟨_, ⟨x, hx⟩, _, hprs⟩
  exact hx (ricciTensor_eq_zero_of_satisfiesPseudoRicciSymmEq_of_hasHarmonicCurvature
    hprs hharm (hα x))

end PseudoRicciSymmetric

/-! ### 4. Domain-Authentic Positive and Negative Witnesses -/

section Witnesses

/-- **Flat witness (model inner-product space)**: any finite-dimensional real inner-product space
with its standard Euclidean metric is Ricci-flat. -/
theorem isRicciFlat_model_space
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    IsRicciFlat (modelWithCornersSelf ℝ F) F :=
  fun x ↦ TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space x

/-- **Flat witness (model inner-product space)**: any finite-dimensional real inner-product space
is Ricci-symmetric. -/
theorem isRicciSymmetric_model_space
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    IsRicciSymmetric (modelWithCornersSelf ℝ F) F :=
  (isRicciFlat_model_space F).isRicciSymmetric

/-- **Positive witness (Euclidean space)**: $\mathbb{R}^n$ is Ricci-flat. -/
theorem isRicciFlat_euclideanSpace (n : ℕ) :
    IsRicciFlat 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  isRicciFlat_model_space (EuclideanSpace ℝ (Fin n))

/-- **Positive witness (Euclidean space)**: $\mathbb{R}^n$ is Ricci-symmetric. -/
theorem isRicciSymmetric_euclideanSpace (n : ℕ) :
    IsRicciSymmetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  (isRicciFlat_euclideanSpace n).isRicciSymmetric

/-- **Positive witness (Euclidean space)**: $\mathbb{R}^n$ is Ricci-semisymmetric. -/
theorem isRicciSemisymmetric_euclideanSpace (n : ℕ) :
    IsRicciSemisymmetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  (isRicciSymmetric_euclideanSpace n).isRicciSemisymmetric

/-- **Positive non-Ricci-flat witness (round unit sphere)**: the unit round $n$-sphere
$\mathbb{S}^n \subseteq \mathbb{R}^{n+1}$ is Ricci-symmetric. -/
theorem isRicciSymmetric_sphere (n : ℕ) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    IsRicciSymmetric (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  intro _
  rw [isRicciSymmetric_def]
  intro x
  rw [derivRicciTensor_def]
  exact (isMetricCompatible_leviCivitaConnection (𝓡 n)).derivBilinearTensor_eq_zero_of_eq_mul_inner
    ((n : ℝ) - 1) (fun y u v ↦ by
      simp only [LinearMap.toContinuousBilinearMap_apply, TauCeti.ricciTensor_sphere]) x

/-- **Positive witness (round unit sphere)**: the unit round $n$-sphere
$\mathbb{S}^n \subseteq \mathbb{R}^{n+1}$ is Ricci-semisymmetric. -/
theorem isRicciSemisymmetric_sphere (n : ℕ) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    IsRicciSemisymmetric (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  intro _
  exact (isRicciSymmetric_sphere n).isRicciSemisymmetric

/-- **Strictness witness (round unit sphere, $n \ge 2$)**: for $n \ge 2$ (in particular on
$\mathbb{S}^3$), the unit round $n$-sphere is not Ricci-flat, separating `IsRicciSymmetric` from
`IsRicciFlat`. -/
theorem not_isRicciFlat_sphere {n : ℕ} (hn : 2 ≤ n) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    ¬ IsRicciFlat (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  intro _ hflat
  let p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ), by
      simp [PiLp.norm_single]⟩
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 n) p₀) = n := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  have hpos : 0 < Module.finrank ℝ (TangentSpace (𝓡 n) p₀) := by omega
  have hnt : Nontrivial (TangentSpace (𝓡 n) p₀) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace (𝓡 n) p₀)
  have hric := hflat p₀
  have hval : (leviCivitaConnection (𝓡 n)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).ricciTensor p₀ v v = 0 := by
    rw [hric]; rfl
  rw [TauCeti.ricciTensor_sphere] at hval
  have hinner_pos : 0 < inner ℝ v v := real_inner_self_pos.mpr hv
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  linarith [mul_pos hn1_pos hinner_pos]

/-- **Negative witness ($3$-dimensional Heisenberg group $\mathrm{Nil}^3$)**: `TauCeti.Nil` with
its left-invariant Riemannian metric is not Ricci-symmetric. -/
theorem not_isRicciSymmetric_nil :
    ¬ IsRicciSymmetric 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil := by
  let _ : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ TauCeti.Nil := IsManifold.of_le (n := ω) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun p : TauCeti.Nil ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  exact fun h ↦ TauCeti.Manifold.not_hasCodazziRicci_nil h.hasCodazziRicci

/-- **Negative witness ($\mathrm{Nil}^3$, Ricci-flatness)**: `TauCeti.Nil` is not Ricci-flat. -/
theorem not_isRicciFlat_nil :
    ¬ IsRicciFlat 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil := by
  let _ : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ TauCeti.Nil := IsManifold.of_le (n := ω) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun p : TauCeti.Nil ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  exact fun h ↦ not_isRicciSymmetric_nil h.isRicciSymmetric

end Witnesses

end CovariantDerivative
