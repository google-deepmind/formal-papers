/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.SubmanifoldExt

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# van der Waerden--Bortolotti Derivatives, Gauss--Codazzi Equations, and Lorentzian Slices

Higher-order extrinsic submanifold calculus for smooth pseudo-Riemannian isometric immersions
`f : C^∞⟮I, M; J, N⟯` between arbitrary-signature nondegenerate metrics `gM`, `gN` equipped with any
smooth ambient covariant derivative `cov` on `TN`.

## Main declarations

- `TauCeti.Manifold.covDerivSFF`, `TauCeti.Manifold.covDerivSFF_apply`,
  `TauCeti.Manifold.isNormalAt_covDerivSFF`, `TauCeti.Manifold.covDerivSFF_comm_last`,
  `TauCeti.Manifold.contMDiff_covDerivSFF_apply`,
  `TauCeti.Manifold.covDerivSFF_eq_zero_of_isTotallyGeodesic`: first van der Waerden--Bortolotti
  covariant derivative of `secondFundForm`.
- `TauCeti.Manifold.secondCovDerivSFF`, `TauCeti.Manifold.secondCovDerivSFF_apply`,
  `TauCeti.Manifold.isNormalAt_secondCovDerivSFF`, `TauCeti.Manifold.secondCovDerivSFF_comm_last`,
  `TauCeti.Manifold.secondCovDerivSFF_eq_zero_of_isTotallyGeodesic`: second van der
  Waerden--Bortolotti covariant derivative of `secondFundForm`.
- `TauCeti.Manifold.tanPull_curvatureTensor_eq`, `TauCeti.Manifold.norProj_curvatureTensor_eq`,
  `TauCeti.Manifold.norProj_curvatureTensor_eq_covDerivSFF_sub`: curved-ambient Gauss and Codazzi
  equations for metric-compatible ambient connections (with or without torsion).
- `TauCeti.Manifold.lorentzianSliceImmersion_witness`: concrete Lorentzian product-slice isometric
  immersion witness.

## References

* Shyamal Kumar Hui, Laurian-Ioan Piscoran, Tanumoy Pal, *Invariant submanifolds of
  (LCS)n-Manifolds with respect to quarter symmetric metric connection*, arXiv:1706.09159 (2017)
  (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. van der Waerden--Bortolotti Covariant Derivatives, Gauss, and Codazzi -/

section VanDerWaerdenBortolotti

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]
  (cov : CovariantDerivative J EN (TangentSpace J : N → Type _))
  (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
  (gN : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯)

section PointwiseOps

variable (hf : IsPseudoIsometricImmersion gM gN f)

private def SlotProps (T : Π y : M, TangentSpace I y → TangentSpace J (f y))
    (x : M) (u : TangentSpace I x) : Prop :=
  (∀ {S₁ S₂ : Π y : M, TangentSpace I y}, CMDiff ∞ (T% S₁) → CMDiff ∞ (T% S₂) → S₁ x = S₂ x →
    normalConn cov gM gN f (fun y ↦ T y (S₁ y)) x u - T x (inducedConn cov gM gN f hf S₁ x u) =
      normalConn cov gM gN f (fun y ↦ T y (S₂ y)) x u - T x (inducedConn cov gM gN f hf S₂ x u)) ∧
  (∀ {S₁ S₂ : Π y : M, TangentSpace I y}, CMDiff ∞ (T% S₁) → CMDiff ∞ (T% S₂) →
    normalConn cov gM gN f (fun y ↦ T y ((S₁ + S₂) y)) x u -
        T x (inducedConn cov gM gN f hf (S₁ + S₂) x u) =
      (normalConn cov gM gN f (fun y ↦ T y (S₁ y)) x u - T x (inducedConn cov gM gN f hf S₁ x u)) +
      (normalConn cov gM gN f (fun y ↦ T y (S₂ y)) x u -
        T x (inducedConn cov gM gN f hf S₂ x u))) ∧
  (∀ {S : Π y : M, TangentSpace I y} (c : ℝ), CMDiff ∞ (T% S) →
    normalConn cov gM gN f (fun y ↦ T y (((fun _ : M ↦ c) • S) y)) x u -
        T x (inducedConn cov gM gN f hf ((fun _ : M ↦ c) • S) x u) =
      c • (normalConn cov gM gN f (fun y ↦ T y (S y)) x u -
        T x (inducedConn cov gM gN f hf S x u)))

private lemma normalConn_zero_section (x : M) (u : TangentSpace I x) :
    normalConn cov gM gN f 0 x u = 0 := by
  let Z : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y := 0
  let w : TangentSpace J (f x) := (cov.pullback I f) Z x u
  have hw : w = 0 := by
    change ((cov.pullback I f) Z x u : ((f : M → N) *ᵖ (TangentSpace J)) x) = 0
    rw [(cov.pullback I f).zero]; rfl
  rw [normalConn_def]; change norProj gM gN f x w = 0; rw [hw, norProj_zero]

private def covDerivSFFOp (Y Z : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    TangentSpace J (f x) :=
  normalConn cov gM gN f (fun y ↦ secondFundForm cov gM gN f y (Y y) (Z y)) x u -
    secondFundForm cov gM gN f x (inducedConn cov gM gN f hf Y x u) (Z x) -
    secondFundForm cov gM gN f x (Y x) (inducedConn cov gM gN f hf Z x u)

private lemma isNormalAt_codazziRHS (X Y Z : Π x : M, TangentSpace I x) (x : M) :
    IsNormalAt gN f x
      (secondFundForm cov gM gN f x (X x) (inducedConn cov gM gN f hf Z x (Y x)) -
        secondFundForm cov gM gN f x (Y x) (inducedConn cov gM gN f hf Z x (X x)) +
        normalConn cov gM gN f (fun y ↦ secondFundForm cov gM gN f y (Y y) (Z y)) x (X x) -
        normalConn cov gM gN f (fun y ↦ secondFundForm cov gM gN f y (X y) (Z y)) x (Y x) -
        secondFundForm cov gM gN f x (mlieBracket I X Y x) (Z x)) :=
  isNormalAt_sub gN f (isNormalAt_sub gN f (isNormalAt_add gN f
    (isNormalAt_sub gN f (isNormalAt_secondFundForm cov gM gN f hf x _ _)
      (isNormalAt_secondFundForm cov gM gN f hf x _ _))
    (isNormalAt_normalConn cov gM gN f hf _ x _))
    (isNormalAt_normalConn cov gM gN f hf _ x _))
    (isNormalAt_secondFundForm cov gM gN f hf x _ _)

end PointwiseOps

section T2SubmanifoldDefs

variable [T2Space M] (hf : IsPseudoIsometricImmersion gM gN f)

private lemma normalConn_slot_props (T : Π y : M, TangentSpace I y → TangentSpace J (f y))
    (hT_add : ∀ y a b, T y (a + b) = T y a + T y b)
    (hT_smul : ∀ y (r : ℝ) a, T y (r • a) = r • T y a)
    (hT_nor : ∀ y a, IsNormalAt gN f y (T y a))
    (hT_smooth : ∀ {S : Π y : M, TangentSpace I y}, CMDiff ∞ (T% S) →
      ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
        (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (T y (S y))))
    (x : M) (u : TangentSpace I x) : SlotProps cov gM gN f hf T x u := by
  let Φ : (Π y : M, TangentSpace I y) → TangentSpace J (f x) :=
    fun S ↦ normalConn cov gM gN f (fun y ↦ T y (S y)) x u -
      T x (inducedConn cov gM gN f hf S x u)
  have hadd : ∀ {S₁ S₂ : Π y : M, TangentSpace I y}, CMDiff ∞ (T% S₁) → CMDiff ∞ (T% S₂) →
      Φ (S₁ + S₂) = Φ S₁ + Φ S₂ := fun {S₁ S₂} hS₁ hS₂ ↦ by
    have hsum : (fun y ↦ T y ((S₁ + S₂) y)) = (fun y ↦ T y (S₁ y)) + fun y ↦ T y (S₂ y) :=
      funext fun y ↦ hT_add y (S₁ y) (S₂ y)
    dsimp only [Φ]
    rw [hsum, normalConn_add_section cov gM gN f ((hT_smooth hS₁).mdifferentiable (by simp) x)
        ((hT_smooth hS₂).mdifferentiable (by simp) x) u,
      (inducedConn cov gM gN f hf).isCovariantDerivativeOnUniv.add
        (hS₁.mdifferentiable (by simp) x) (hS₂.mdifferentiable (by simp) x), add_apply, hT_add]
    abel
  have hsmul : ∀ {φ : M → ℝ} {S : Π y : M, TangentSpace I y}, ContMDiff I 𝓘(ℝ) ∞ φ →
      CMDiff ∞ (T% S) → Φ (φ • S) = φ x • Φ S := fun {φ S} hφ hS ↦ by
    have hsm : (fun y ↦ T y ((φ • S) y)) = φ • fun y ↦ T y (S y) :=
      funext fun y ↦ hT_smul y (φ y) (S y)
    dsimp only [Φ]
    rw [hsm, normalConn_smul_section cov gM gN f (hφ.mdifferentiable (by simp) x)
        ((hT_smooth hS).mdifferentiable (by simp) x) (hT_nor x (S x)) u,
      (inducedConn cov gM gN f hf).isCovariantDerivativeOnUniv.leibniz_apply
        (hS.mdifferentiable (by simp) x) (hφ.mdifferentiable (by simp) x) u,
      hT_add, hT_smul, hT_smul, smul_sub]; abel
  exact ⟨fun hS₁ hS₂ hSeq ↦ eq_of_contMDiff_tensorial Φ x hadd hsmul hS₁ hS₂ hSeq,
    hadd, fun c hS ↦ hsmul contMDiff_const hS⟩

private lemma exists_cmdiff2 {x : M} (v w : TangentSpace I x) :
    ∃ Y Z : Π y : M, TangentSpace I y, CMDiff ∞ (T% Y) ∧ CMDiff ∞ (T% Z) ∧ Y x = v ∧ Z x = w := by
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I EM ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I EM ∞ w
  exact ⟨Y, Z, hY, hZ, rfl, rfl⟩

private lemma exists_cmdiff3 {x : M} (v w z : TangentSpace I x) :
    ∃ Y Z W : Π y : M, TangentSpace I y,
      CMDiff ∞ (T% Y) ∧ CMDiff ∞ (T% Z) ∧ CMDiff ∞ (T% W) ∧ Y x = v ∧ Z x = w ∧ W x = z := by
  obtain ⟨Y, Z, hY, hZ, rfl, rfl⟩ := exists_cmdiff2 (I := I) v w
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I EM ∞ z
  exact ⟨Y, Z, W, hY, hZ, hW, rfl, rfl, rfl⟩

/-- The **first van der Waerden--Bortolotti covariant derivative** `(∇_u σ)(v, w)`. -/
def covDerivSFF (x : M) (u v w : TangentSpace I x) : TangentSpace J (f x) :=
  covDerivSFFOp cov gM gN f hf (Classical.choose (exists_contMDiff_section_eq I EM ∞ v))
    (Classical.choose (exists_contMDiff_section_eq I EM ∞ w)) x u

/-- Propositional unfolding of `covDerivSFF`. -/
theorem covDerivSFF_def (x : M) (u v w : TangentSpace I x) :
    covDerivSFF cov gM gN f hf x u v w =
      normalConn cov gM gN f (fun y ↦ secondFundForm cov gM gN f y
          (Classical.choose (exists_contMDiff_section_eq I EM ∞ v) y)
          (Classical.choose (exists_contMDiff_section_eq I EM ∞ w) y)) x u -
        secondFundForm cov gM gN f x (inducedConn cov gM gN f hf
          (Classical.choose (exists_contMDiff_section_eq I EM ∞ v)) x u)
          (Classical.choose (exists_contMDiff_section_eq I EM ∞ w) x) -
        secondFundForm cov gM gN f x (Classical.choose (exists_contMDiff_section_eq I EM ∞ v) x)
          (inducedConn cov gM gN f hf (Classical.choose (exists_contMDiff_section_eq I EM ∞ w)) x u)
    := by rfl

private def secondCovDerivSFFOp (Y Z W : Π x : M, TangentSpace I x) (x : M)
    (u : TangentSpace I x) : TangentSpace J (f x) :=
  normalConn cov gM gN f (fun y ↦ covDerivSFF cov gM gN f hf y (Y y) (Z y) (W y)) x u -
    covDerivSFF cov gM gN f hf x (Y x) (inducedConn cov gM gN f hf Z x u) (W x) -
    covDerivSFF cov gM gN f hf x (Y x) (Z x) (inducedConn cov gM gN f hf W x u) -
    covDerivSFF cov gM gN f hf x (inducedConn cov gM gN f hf Y x u) (Z x) (W x)

/-- The **second van der Waerden--Bortolotti covariant derivative** `(∇_u ∇_v σ)(w, z)`. -/
def secondCovDerivSFF (x : M) (u v w z : TangentSpace I x) : TangentSpace J (f x) :=
  secondCovDerivSFFOp cov gM gN f hf (Classical.choose (exists_contMDiff_section_eq I EM ∞ v))
    (Classical.choose (exists_contMDiff_section_eq I EM ∞ w))
    (Classical.choose (exists_contMDiff_section_eq I EM ∞ z)) x u

/-- Propositional unfolding of `secondCovDerivSFF`. -/
theorem secondCovDerivSFF_def (x : M) (u v w z : TangentSpace I x) :
    secondCovDerivSFF cov gM gN f hf x u v w z =
      normalConn cov gM gN f (fun y ↦ covDerivSFF cov gM gN f hf y
          (Classical.choose (exists_contMDiff_section_eq I EM ∞ v) y)
          (Classical.choose (exists_contMDiff_section_eq I EM ∞ w) y)
          (Classical.choose (exists_contMDiff_section_eq I EM ∞ z) y)) x u -
        covDerivSFF cov gM gN f hf x (Classical.choose (exists_contMDiff_section_eq I EM ∞ v) x)
          (inducedConn cov gM gN f hf
            (Classical.choose (exists_contMDiff_section_eq I EM ∞ w)) x u)
          (Classical.choose (exists_contMDiff_section_eq I EM ∞ z) x) -
        covDerivSFF cov gM gN f hf x (Classical.choose (exists_contMDiff_section_eq I EM ∞ v) x)
          (Classical.choose (exists_contMDiff_section_eq I EM ∞ w) x)
          (inducedConn cov gM gN f hf
            (Classical.choose (exists_contMDiff_section_eq I EM ∞ z)) x u) -
        covDerivSFF cov gM gN f hf x
          (inducedConn cov gM gN f hf
            (Classical.choose (exists_contMDiff_section_eq I EM ∞ v)) x u)
          (Classical.choose (exists_contMDiff_section_eq I EM ∞ w) x)
          (Classical.choose (exists_contMDiff_section_eq I EM ∞ z) x) := by rfl

end T2SubmanifoldDefs

variable [T2Space M] [T2Space N] [ContMDiffCovariantDerivative cov ∞]
  (hf : IsPseudoIsometricImmersion gM gN f)

private lemma sff_slot1 {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) (x : M)
    (u : TangentSpace I x) :
    SlotProps cov gM gN f hf (fun y a ↦ secondFundForm cov gM gN f y a (Z y)) x u :=
  normalConn_slot_props cov gM gN f hf _ (fun y a b ↦ secondFundForm_add_left cov gM gN f y a b _)
    (fun y r a ↦ secondFundForm_smul_left cov gM gN f y r a _)
    (fun y a ↦ isNormalAt_secondFundForm cov gM gN f hf y a _)
    (fun hS ↦ contMDiff_secondFundForm_apply cov gM gN f hf hS hZ) x u

private lemma sff_slot2 {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (x : M)
    (u : TangentSpace I x) :
    SlotProps cov gM gN f hf (fun y a ↦ secondFundForm cov gM gN f y (Y y) a) x u :=
  normalConn_slot_props cov gM gN f hf _
    (fun y a b ↦ secondFundForm_add_right cov gM gN f hf y _ a b)
    (fun y r a ↦ secondFundForm_smul_right cov gM gN f hf y r _ a)
    (fun y a ↦ isNormalAt_secondFundForm cov gM gN f hf y _ a)
    (fun hS ↦ contMDiff_secondFundForm_apply cov gM gN f hf hY hS) x u

private lemma covDerivSFFOp_congr {Y₁ Y₂ Z₁ Z₂ : Π x : M, TangentSpace I x} {x : M}
    (hY₁ : CMDiff ∞ (T% Y₁)) (hY₂ : CMDiff ∞ (T% Y₂)) (hZ₁ : CMDiff ∞ (T% Z₁))
    (hZ₂ : CMDiff ∞ (T% Z₂)) (hYeq : Y₁ x = Y₂ x) (hZeq : Z₁ x = Z₂ x) (u : TangentSpace I x) :
    covDerivSFFOp cov gM gN f hf Y₁ Z₁ x u = covDerivSFFOp cov gM gN f hf Y₂ Z₂ x u := by
  have h1 := (sff_slot1 cov gM gN f hf hZ₁ x u).1 hY₁ hY₂ hYeq
  have h2 := (sff_slot2 cov gM gN f hf hY₂ x u).1 hZ₁ hZ₂ hZeq
  dsimp only at h1 h2
  calc covDerivSFFOp cov gM gN f hf Y₁ Z₁ x u
      = covDerivSFFOp cov gM gN f hf Y₂ Z₁ x u := by simp only [covDerivSFFOp, hYeq, h1]
    _ = covDerivSFFOp cov gM gN f hf Y₂ Z₂ x u := sub_eq_zero.mp (by
          simp only [covDerivSFFOp, hZeq]
          rw [show ∀ a b c d e : TangentSpace J (f x),
            a - b - c - (d - b - e) = (a - c) - (d - e) by intros; abel, h2, sub_self])

/-- Extension-independent evaluation of `covDerivSFF` on smooth vector fields `Y, Z`. -/
theorem covDerivSFF_apply {Y Z : Π y : M, TangentSpace I y}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) (u : TangentSpace I x) :
    covDerivSFF cov gM gN f hf x u (Y x) (Z x) =
      normalConn cov gM gN f (fun y ↦ secondFundForm cov gM gN f y (Y y) (Z y)) x u -
        secondFundForm cov gM gN f x (inducedConn cov gM gN f hf Y x u) (Z x) -
        secondFundForm cov gM gN f x (Y x) (inducedConn cov gM gN f hf Z x u) :=
  covDerivSFFOp_congr cov gM gN f hf
    (Classical.choose_spec (exists_contMDiff_section_eq I EM ∞ (Y x))).1 hY
    (Classical.choose_spec (exists_contMDiff_section_eq I EM ∞ (Z x))).1 hZ
    (Classical.choose_spec (exists_contMDiff_section_eq I EM ∞ (Y x))).2
    (Classical.choose_spec (exists_contMDiff_section_eq I EM ∞ (Z x))).2 u

/-- `covDerivSFF` takes values in the normal space at `x`. -/
theorem isNormalAt_covDerivSFF (x : M) (u v w : TangentSpace I x) :
    IsNormalAt gN f x (covDerivSFF cov gM gN f hf x u v w) := by
  obtain ⟨Y, Z, hY, hZ, rfl, rfl⟩ := exists_cmdiff2 (I := I) v w
  rw [covDerivSFF_apply cov gM gN f hf hY hZ x u]
  exact isNormalAt_sub gN f (isNormalAt_sub gN f (isNormalAt_normalConn cov gM gN f hf _ x u)
    (isNormalAt_secondFundForm cov gM gN f hf x _ _))
    (isNormalAt_secondFundForm cov gM gN f hf x _ _)

/-- Additivity of `covDerivSFF` in the differentiation slot. -/
theorem covDerivSFF_add_first (x : M) (u₁ u₂ v w : TangentSpace I x) :
    covDerivSFF cov gM gN f hf x (u₁ + u₂) v w =
      covDerivSFF cov gM gN f hf x u₁ v w + covDerivSFF cov gM gN f hf x u₂ v w := by
  obtain ⟨Y, Z, hY, hZ, rfl, rfl⟩ := exists_cmdiff2 (I := I) v w
  rw [covDerivSFF_apply cov gM gN f hf hY hZ x (u₁ + u₂),
    covDerivSFF_apply cov gM gN f hf hY hZ x u₁, covDerivSFF_apply cov gM gN f hf hY hZ x u₂,
    normalConn_add_dir, map_add, map_add,
    secondFundForm_add_left, secondFundForm_add_right cov gM gN f hf]; abel

/-- Scalar homogeneity of `covDerivSFF` in the differentiation slot. -/
theorem covDerivSFF_smul_first (x : M) (c : ℝ) (u v w : TangentSpace I x) :
    covDerivSFF cov gM gN f hf x (c • u) v w = c • covDerivSFF cov gM gN f hf x u v w := by
  obtain ⟨Y, Z, hY, hZ, rfl, rfl⟩ := exists_cmdiff2 (I := I) v w
  rw [covDerivSFF_apply cov gM gN f hf hY hZ x (c • u),
    covDerivSFF_apply cov gM gN f hf hY hZ x u, normalConn_smul_dir, map_smul, map_smul,
    secondFundForm_smul_left, secondFundForm_smul_right cov gM gN f hf, smul_sub, smul_sub]

/-- Additivity of `covDerivSFF` in its first tensor slot. -/
theorem covDerivSFF_add_second (x : M) (u v₁ v₂ w : TangentSpace I x) :
    covDerivSFF cov gM gN f hf x u (v₁ + v₂) w =
      covDerivSFF cov gM gN f hf x u v₁ w + covDerivSFF cov gM gN f hf x u v₂ w := by
  obtain ⟨Y₁, Y₂, Z, hY₁, hY₂, hZ, rfl, rfl, rfl⟩ := exists_cmdiff3 (I := I) v₁ v₂ w
  have h1 := covDerivSFF_apply cov gM gN f hf (hY₁.add_section hY₂) hZ x u
  have hlin := (sff_slot1 cov gM gN f hf hZ x u).2.1 hY₁ hY₂; dsimp only at hlin
  rw [show (Y₁ + Y₂) x = Y₁ x + Y₂ x from rfl] at h1
  rw [h1, hlin, covDerivSFF_apply cov gM gN f hf hY₁ hZ x u,
    covDerivSFF_apply cov gM gN f hf hY₂ hZ x u, secondFundForm_add_left]; abel

/-- Scalar homogeneity of `covDerivSFF` in its first tensor slot. -/
theorem covDerivSFF_smul_second (x : M) (c : ℝ) (u v w : TangentSpace I x) :
    covDerivSFF cov gM gN f hf x u (c • v) w = c • covDerivSFF cov gM gN f hf x u v w := by
  obtain ⟨Y, Z, hY, hZ, rfl, rfl⟩ := exists_cmdiff2 (I := I) v w
  have h1 := covDerivSFF_apply cov gM gN f hf ((contMDiff_const (c := c)).smul_section hY) hZ x u
  have hlin := (sff_slot1 cov gM gN f hf hZ x u).2.2 c hY; dsimp only at hlin
  rw [show ((fun _ : M ↦ c) • Y) x = c • Y x from rfl] at h1
  rw [h1, hlin, covDerivSFF_apply cov gM gN f hf hY hZ x u, secondFundForm_smul_left]
  module

/-- Additivity of `covDerivSFF` in its second tensor slot. -/
theorem covDerivSFF_add_third (x : M) (u v w₁ w₂ : TangentSpace I x) :
    covDerivSFF cov gM gN f hf x u v (w₁ + w₂) =
      covDerivSFF cov gM gN f hf x u v w₁ + covDerivSFF cov gM gN f hf x u v w₂ := by
  obtain ⟨Y, Z₁, Z₂, hY, hZ₁, hZ₂, rfl, rfl, rfl⟩ := exists_cmdiff3 (I := I) v w₁ w₂
  have h1 := covDerivSFF_apply cov gM gN f hf hY (hZ₁.add_section hZ₂) x u
  have hlin := (sff_slot2 cov gM gN f hf hY x u).2.1 hZ₁ hZ₂; dsimp only at hlin
  rw [show (Z₁ + Z₂) x = Z₁ x + Z₂ x from rfl] at h1
  rw [h1, covDerivSFF_apply cov gM gN f hf hY hZ₁ x u, covDerivSFF_apply cov gM gN f hf hY hZ₂ x u,
    secondFundForm_add_right cov gM gN f hf,
    show ∀ a b c : TangentSpace J (f x), a - b - c = (a - c) - b by intros; abel, hlin]; abel

/-- Scalar homogeneity of `covDerivSFF` in its second tensor slot. -/
theorem covDerivSFF_smul_third (x : M) (c : ℝ) (u v w : TangentSpace I x) :
    covDerivSFF cov gM gN f hf x u v (c • w) = c • covDerivSFF cov gM gN f hf x u v w := by
  obtain ⟨Y, Z, hY, hZ, rfl, rfl⟩ := exists_cmdiff2 (I := I) v w
  have h1 := covDerivSFF_apply cov gM gN f hf hY ((contMDiff_const (c := c)).smul_section hZ) x u
  have hlin := (sff_slot2 cov gM gN f hf hY x u).2.2 c hZ; dsimp only at hlin
  rw [show ((fun _ : M ↦ c) • Z) x = c • Z x from rfl] at h1
  rw [h1, covDerivSFF_apply cov gM gN f hf hY hZ x u, secondFundForm_smul_right cov gM gN f hf,
    show ∀ a b d : TangentSpace J (f x), a - b - d = (a - d) - b by intros; abel, hlin]
  module

/-- Symmetry of `covDerivSFF` in its last two slots whenever `secondFundForm` is symmetric. -/
theorem covDerivSFF_comm_last (hsym : ∀ x a b, secondFundForm cov gM gN f x a b =
    secondFundForm cov gM gN f x b a) (x : M) (u v w : TangentSpace I x) :
    covDerivSFF cov gM gN f hf x u v w = covDerivSFF cov gM gN f hf x u w v := by
  obtain ⟨Y, Z, hY, hZ, rfl, rfl⟩ := exists_cmdiff2 (I := I) v w
  have hfun : (fun y ↦ secondFundForm cov gM gN f y (Y y) (Z y)) =
      fun y ↦ secondFundForm cov gM gN f y (Z y) (Y y) := funext fun y ↦ hsym y (Y y) (Z y)
  rw [covDerivSFF_apply cov gM gN f hf hY hZ x u, covDerivSFF_apply cov gM gN f hf hZ hY x u,
    hfun, hsym x (inducedConn cov gM gN f hf Y x u) (Z x),
    hsym x (Y x) (inducedConn cov gM gN f hf Z x u)]; abel

/-- Smoothness of `x ↦ covDerivSFF cov gM gN f hf x (X x) (Y x) (Z x)` in `f *ᵖ TN`. -/
theorem contMDiff_covDerivSFF_apply {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x
        (covDerivSFF cov gM gN f hf x (X x) (Y x) (Z x))) := by
  have h1 := contMDiff_normalConn_apply cov gM gN f hX
    (contMDiff_secondFundForm_apply cov gM gN f hf hY hZ)
  have hY' : CMDiff (∞ + 1) (T% Y) := by simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using hY
  have hZ' : CMDiff (∞ + 1) (T% Z) := by simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using hZ
  have h2 := contMDiff_secondFundForm_apply cov gM gN f hf
    ((inducedConn cov gM gN f hf).contMDiff_apply hX hY') hZ
  have h3 := contMDiff_secondFundForm_apply cov gM gN f hf hY
    ((inducedConn cov gM gN f hf).contMDiff_apply hX hZ')
  exact ((h1.sub_section h2).sub_section h3).congr fun x ↦
    congrArg (TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x)
      (covDerivSFF_apply cov gM gN f hf hY hZ x (X x))

/-- On a totally geodesic submanifold, `covDerivSFF` vanishes identically. -/
theorem covDerivSFF_eq_zero_of_isTotallyGeodesic (htg : IsTotallyGeodesic cov gM gN f)
    (x : M) (u v w : TangentSpace I x) : covDerivSFF cov gM gN f hf x u v w = 0 := by
  have htg' := (isTotallyGeodesic_def cov gM gN f).1 htg
  obtain ⟨Y, Z, hY, hZ, rfl, rfl⟩ := exists_cmdiff2 (I := I) v w
  rw [covDerivSFF_apply cov gM gN f hf hY hZ x u,
    show (fun y ↦ secondFundForm cov gM gN f y (Y y) (Z y)) = 0 from funext fun y ↦ htg' y _ _,
    normalConn_zero_section, htg', htg', sub_zero, sub_zero]

private lemma secondCovDerivSFFOp_congr {Y₁ Y₂ Z₁ Z₂ W₁ W₂ : Π x : M, TangentSpace I x} {x : M}
    (hY₁ : CMDiff ∞ (T% Y₁)) (hY₂ : CMDiff ∞ (T% Y₂)) (hZ₁ : CMDiff ∞ (T% Z₁))
    (hZ₂ : CMDiff ∞ (T% Z₂)) (hW₁ : CMDiff ∞ (T% W₁)) (hW₂ : CMDiff ∞ (T% W₂))
    (hYeq : Y₁ x = Y₂ x) (hZeq : Z₁ x = Z₂ x) (hWeq : W₁ x = W₂ x) (u : TangentSpace I x) :
    secondCovDerivSFFOp cov gM gN f hf Y₁ Z₁ W₁ x u =
      secondCovDerivSFFOp cov gM gN f hf Y₂ Z₂ W₂ x u := by
  have h1 := (normalConn_slot_props cov gM gN f hf
    (fun y a ↦ covDerivSFF cov gM gN f hf y a (Z₁ y) (W₁ y))
    (fun y a b ↦ covDerivSFF_add_first cov gM gN f hf y a b _ _)
    (fun y r a ↦ covDerivSFF_smul_first cov gM gN f hf y r a _ _)
    (fun y a ↦ isNormalAt_covDerivSFF cov gM gN f hf y a _ _)
    (fun hS ↦ contMDiff_covDerivSFF_apply cov gM gN f hf hS hZ₁ hW₁) x u).1 hY₁ hY₂ hYeq
  have h2 := (normalConn_slot_props cov gM gN f hf
    (fun y a ↦ covDerivSFF cov gM gN f hf y (Y₂ y) a (W₁ y))
    (fun y a b ↦ covDerivSFF_add_second cov gM gN f hf y _ a b _)
    (fun y r a ↦ covDerivSFF_smul_second cov gM gN f hf y r _ a _)
    (fun y a ↦ isNormalAt_covDerivSFF cov gM gN f hf y _ a _)
    (fun hS ↦ contMDiff_covDerivSFF_apply cov gM gN f hf hY₂ hS hW₁) x u).1 hZ₁ hZ₂ hZeq
  have h3 := (normalConn_slot_props cov gM gN f hf
    (fun y a ↦ covDerivSFF cov gM gN f hf y (Y₂ y) (Z₂ y) a)
    (fun y a b ↦ covDerivSFF_add_third cov gM gN f hf y _ _ a b)
    (fun y r a ↦ covDerivSFF_smul_third cov gM gN f hf y r _ _ a)
    (fun y a ↦ isNormalAt_covDerivSFF cov gM gN f hf y _ _ a)
    (fun hS ↦ contMDiff_covDerivSFF_apply cov gM gN f hf hY₂ hZ₂ hS) x u).1 hW₁ hW₂ hWeq
  dsimp only at h1 h2 h3
  have hstep1 : secondCovDerivSFFOp cov gM gN f hf Y₁ Z₁ W₁ x u =
      secondCovDerivSFFOp cov gM gN f hf Y₂ Z₁ W₁ x u := sub_eq_zero.mp (by
    simp only [secondCovDerivSFFOp, hYeq]
    rw [show ∀ a b c d e f' : TangentSpace J (f x),
      a - b - c - d - (e - b - c - f') = (a - d) - (e - f') by intros; abel, h1, sub_self])
  have hstep2 : secondCovDerivSFFOp cov gM gN f hf Y₂ Z₁ W₁ x u =
      secondCovDerivSFFOp cov gM gN f hf Y₂ Z₂ W₁ x u := by
    simp only [secondCovDerivSFFOp, hZeq, h2]
  have hstep3 : secondCovDerivSFFOp cov gM gN f hf Y₂ Z₂ W₁ x u =
      secondCovDerivSFFOp cov gM gN f hf Y₂ Z₂ W₂ x u := sub_eq_zero.mp (by
    simp only [secondCovDerivSFFOp, hWeq]
    rw [show ∀ a b c d e f' : TangentSpace J (f x),
      a - b - c - d - (e - b - f' - d) = (a - c) - (e - f') by intros; abel, h3, sub_self])
  exact hstep1.trans (hstep2.trans hstep3)

/-- Extension-independent evaluation of `secondCovDerivSFF` on smooth vector fields `Y, Z, W`. -/
theorem secondCovDerivSFF_apply {Y Z W : Π y : M, TangentSpace I y}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (hW : CMDiff ∞ (T% W))
    (x : M) (u : TangentSpace I x) :
    secondCovDerivSFF cov gM gN f hf x u (Y x) (Z x) (W x) =
      normalConn cov gM gN f (fun y ↦ covDerivSFF cov gM gN f hf y (Y y) (Z y) (W y)) x u -
        covDerivSFF cov gM gN f hf x (Y x) (inducedConn cov gM gN f hf Z x u) (W x) -
        covDerivSFF cov gM gN f hf x (Y x) (Z x) (inducedConn cov gM gN f hf W x u) -
        covDerivSFF cov gM gN f hf x (inducedConn cov gM gN f hf Y x u) (Z x) (W x) :=
  secondCovDerivSFFOp_congr cov gM gN f hf
    (Classical.choose_spec (exists_contMDiff_section_eq I EM ∞ (Y x))).1 hY
    (Classical.choose_spec (exists_contMDiff_section_eq I EM ∞ (Z x))).1 hZ
    (Classical.choose_spec (exists_contMDiff_section_eq I EM ∞ (W x))).1 hW
    (Classical.choose_spec (exists_contMDiff_section_eq I EM ∞ (Y x))).2
    (Classical.choose_spec (exists_contMDiff_section_eq I EM ∞ (Z x))).2
    (Classical.choose_spec (exists_contMDiff_section_eq I EM ∞ (W x))).2 u

/-- `secondCovDerivSFF` takes values in the normal space at `x`. -/
theorem isNormalAt_secondCovDerivSFF (x : M) (u v w z : TangentSpace I x) :
    IsNormalAt gN f x (secondCovDerivSFF cov gM gN f hf x u v w z) := by
  obtain ⟨Y, Z, W, hY, hZ, hW, rfl, rfl, rfl⟩ := exists_cmdiff3 (I := I) v w z
  rw [secondCovDerivSFF_apply cov gM gN f hf hY hZ hW x u]
  exact isNormalAt_sub gN f (isNormalAt_sub gN f
    (isNormalAt_sub gN f (isNormalAt_normalConn cov gM gN f hf _ x u)
      (isNormalAt_covDerivSFF cov gM gN f hf x _ _ _))
    (isNormalAt_covDerivSFF cov gM gN f hf x _ _ _))
    (isNormalAt_covDerivSFF cov gM gN f hf x _ _ _)

/-- Additivity of `secondCovDerivSFF` in its outer differentiation slot. -/
theorem secondCovDerivSFF_add_first (x : M) (u₁ u₂ v w z : TangentSpace I x) :
    secondCovDerivSFF cov gM gN f hf x (u₁ + u₂) v w z =
      secondCovDerivSFF cov gM gN f hf x u₁ v w z +
        secondCovDerivSFF cov gM gN f hf x u₂ v w z := by
  obtain ⟨Y, Z, W, hY, hZ, hW, rfl, rfl, rfl⟩ := exists_cmdiff3 (I := I) v w z
  rw [secondCovDerivSFF_apply cov gM gN f hf hY hZ hW x (u₁ + u₂),
    secondCovDerivSFF_apply cov gM gN f hf hY hZ hW x u₁,
    secondCovDerivSFF_apply cov gM gN f hf hY hZ hW x u₂, normalConn_add_dir, map_add, map_add,
    map_add, covDerivSFF_add_first, covDerivSFF_add_second, covDerivSFF_add_third]; abel

/-- Scalar homogeneity of `secondCovDerivSFF` in its outer differentiation slot. -/
theorem secondCovDerivSFF_smul_first (x : M) (c : ℝ) (u v w z : TangentSpace I x) :
    secondCovDerivSFF cov gM gN f hf x (c • u) v w z =
      c • secondCovDerivSFF cov gM gN f hf x u v w z := by
  obtain ⟨Y, Z, W, hY, hZ, hW, rfl, rfl, rfl⟩ := exists_cmdiff3 (I := I) v w z
  rw [secondCovDerivSFF_apply cov gM gN f hf hY hZ hW x (c • u),
    secondCovDerivSFF_apply cov gM gN f hf hY hZ hW x u, normalConn_smul_dir, map_smul, map_smul,
    map_smul, covDerivSFF_smul_first, covDerivSFF_smul_second, covDerivSFF_smul_third,
    smul_sub, smul_sub, smul_sub]

/-- Symmetry of `secondCovDerivSFF` in its last two slots whenever `secondFundForm` is symmetric. -/
theorem secondCovDerivSFF_comm_last (hsym : ∀ x a b, secondFundForm cov gM gN f x a b =
    secondFundForm cov gM gN f x b a) (x : M) (u v w z : TangentSpace I x) :
    secondCovDerivSFF cov gM gN f hf x u v w z =
      secondCovDerivSFF cov gM gN f hf x u v z w := by
  obtain ⟨Y, Z, W, hY, hZ, hW, rfl, rfl, rfl⟩ := exists_cmdiff3 (I := I) v w z
  have hfun : (fun y ↦ covDerivSFF cov gM gN f hf y (Y y) (Z y) (W y)) =
      fun y ↦ covDerivSFF cov gM gN f hf y (Y y) (W y) (Z y) :=
    funext fun y ↦ covDerivSFF_comm_last cov gM gN f hf hsym y (Y y) (Z y) (W y)
  rw [secondCovDerivSFF_apply cov gM gN f hf hY hZ hW x u,
    secondCovDerivSFF_apply cov gM gN f hf hY hW hZ x u, hfun,
    covDerivSFF_comm_last cov gM gN f hf hsym x (Y x) (inducedConn cov gM gN f hf Z x u) (W x),
    covDerivSFF_comm_last cov gM gN f hf hsym x (Y x) (Z x) (inducedConn cov gM gN f hf W x u),
    covDerivSFF_comm_last cov gM gN f hf hsym x (inducedConn cov gM gN f hf Y x u) (Z x) (W x)]
  abel

/-- On a totally geodesic submanifold, `secondCovDerivSFF` vanishes identically. -/
theorem secondCovDerivSFF_eq_zero_of_isTotallyGeodesic (htg : IsTotallyGeodesic cov gM gN f)
    (x : M) (u v w z : TangentSpace I x) : secondCovDerivSFF cov gM gN f hf x u v w z = 0 := by
  obtain ⟨Y, Z, W, hY, hZ, hW, rfl, rfl, rfl⟩ := exists_cmdiff3 (I := I) v w z
  rw [secondCovDerivSFF_apply cov gM gN f hf hY hZ hW x u,
    show (fun y ↦ covDerivSFF cov gM gN f hf y (Y y) (Z y) (W y)) = 0 from
      funext fun y ↦ covDerivSFF_eq_zero_of_isTotallyGeodesic cov gM gN f hf htg y _ _ _,
    normalConn_zero_section, covDerivSFF_eq_zero_of_isTotallyGeodesic cov gM gN f hf htg,
    covDerivSFF_eq_zero_of_isTotallyGeodesic cov gM gN f hf htg,
    covDerivSFF_eq_zero_of_isTotallyGeodesic cov gM gN f hf htg, sub_zero, sub_zero, sub_zero]

private theorem pullback_curvatureOperator_pushforwardVec
    (hcov : gN.IsMetricCompatible cov) {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    cov.curvatureTensor (f x) (mfderiv I J f x (X x)) (mfderiv I J f x (Y x))
        (mfderiv I J f x (Z x)) =
      mfderiv I J f x ((inducedConn cov gM gN f hf).curvatureTensor x (X x) (Y x) (Z x) -
          TauCeti.Manifold.submanifoldShapeOp cov gM gN f hf x
            (secondFundForm cov gM gN f x (Y x) (Z x)) (X x) +
          TauCeti.Manifold.submanifoldShapeOp cov gM gN f hf x
            (secondFundForm cov gM gN f x (X x) (Z x)) (Y x)) +
        (secondFundForm cov gM gN f x (X x) (inducedConn cov gM gN f hf Z x (Y x)) -
          secondFundForm cov gM gN f x (Y x) (inducedConn cov gM gN f hf Z x (X x)) +
          normalConn cov gM gN f (fun y ↦ secondFundForm cov gM gN f y (Y y) (Z y)) x (X x) -
          normalConn cov gM gN f (fun y ↦ secondFundForm cov gM gN f y (X y) (Z y)) x (Y x) -
          secondFundForm cov gM gN f x (mlieBracket I X Y x) (Z x)) := by
  have : ContMDiffVectorBundle ∞ EN ((f : M → N) *ᵖ (TangentSpace J)) I :=
    ContMDiffVectorBundle.pullback EN (TangentSpace J : N → Type _) I f
  have hZ' : CMDiff (∞ + 1) (T% Z) := by simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using hZ
  have hdfZ := contMDiff_pushforwardVec f le_rfl hZ
  have hstep (U V : Π y : M, TangentSpace I y) (hU : CMDiff ∞ (T% U)) :
      ((cov.pullback I f) (fun y ↦ (cov.pullback I f) (pushforwardVec f Z) y (U y)) x
        (V x) : TangentSpace J (f x)) =
      mfderiv I J f x (inducedConn cov gM gN f hf
          (fun y ↦ inducedConn cov gM gN f hf Z y (U y)) x (V x)) +
        secondFundForm cov gM gN f x (V x) (inducedConn cov gM gN f hf Z x (U x)) -
        mfderiv I J f x (TauCeti.Manifold.submanifoldShapeOp cov gM gN f hf x
            (secondFundForm cov gM gN f x (U x) (Z x)) (V x)) +
        normalConn cov gM gN f (fun y ↦ secondFundForm cov gM gN f y (U y) (Z y)) x (V x) := by
    have hDZ_U := (inducedConn cov gM gN f hf).contMDiff_apply hU hZ'
    have hσ_UZ := contMDiff_secondFundForm_apply cov gM gN f hf hU hZ
    let sUZ : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y :=
      fun y ↦ secondFundForm cov gM gN f y (U y) (Z y)
    have hsplit : (fun y ↦ (cov.pullback I f) (pushforwardVec f Z) y (U y)) =
        pushforwardVec f (fun y ↦ inducedConn cov gM gN f hf Z y (U y)) + sUZ :=
      funext fun y ↦ by
        rw [Pi.add_apply, pushforwardVec_def]
        exact pullback_pushforwardVec_eq_add_secondFundForm cov gM gN f hf
          (hZ.mdifferentiable (by simp) y) (U y)
    rw [hsplit, (cov.pullback I f).isCovariantDerivativeOnUniv.add
        (mdifferentiableAt_pushforwardVec f (hDZ_U.mdifferentiable (by simp) x))
        (hσ_UZ.mdifferentiable (by simp) x), add_apply]
    have hg := pullback_pushforwardVec_eq_add_secondFundForm cov gM gN f hf
      (hDZ_U.mdifferentiable (by simp) x) (V x)
    have hw := pullback_normal_eq_neg_submanifoldShapeOp_add_normalConn cov gM gN f hcov hf
      (V := sUZ) ((isNormalSection_def gN f sUZ).2 fun y ↦
        isNormalAt_secondFundForm cov gM gN f hf y (U y) (Z y))
      (hσ_UZ.mdifferentiable (by simp) x) (V x)
    change ((cov.pullback I f) _ x (V x) : TangentSpace J (f x)) +
      ((cov.pullback I f) sUZ x (V x) : TangentSpace J (f x)) = _
    rw [hg, hw]; abel
  have hbr := pullback_pushforwardVec_eq_add_secondFundForm cov gM gN f hf
    (hZ.mdifferentiable (by simp) x) (mlieBracket I X Y x)
  have hR_pb := CovariantDerivative.curvatureTensor_pullback_apply cov f x (X x) (Y x)
    (pushforwardVec f Z x)
  have hR_op := (cov.pullback I f).curvatureTensor_apply x hX hY hdfZ
  have hR_ind := (inducedConn cov gM gN f hf).curvatureTensor_apply x hX hY hZ
  rw [← pushforwardVec_def f Z x, ← hR_pb, hR_op, curvatureOperator_apply, hR_ind,
    curvatureOperator_apply]
  let t1 : TangentSpace J (f x) :=
    (cov.pullback I f) (fun y ↦ (cov.pullback I f) (pushforwardVec f Z) y (Y y)) x (X x)
  let t2 : TangentSpace J (f x) :=
    (cov.pullback I f) (fun y ↦ (cov.pullback I f) (pushforwardVec f Z) y (X y)) x (Y x)
  let t3 : TangentSpace J (f x) := (cov.pullback I f) (pushforwardVec f Z) x (mlieBracket I X Y x)
  change t1 - t2 - t3 = _
  have ht1 : t1 = _ := hstep Y X hY; have ht2 : t2 = _ := hstep X Y hX; have ht3 : t3 = _ := hbr
  rw [ht1, ht2, ht3]; simp only [map_add, map_sub]; abel

/-- **Curved-ambient Gauss equation** for any smooth `gN`-metric-compatible connection `cov`. -/
theorem tanPull_curvatureTensor_eq (hcov : gN.IsMetricCompatible cov)
    (x : M) (u v w : TangentSpace I x) :
    tanPull gM gN f x
        (cov.curvatureTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v) (mfderiv I J f x w)) =
      (inducedConn cov gM gN f hf).curvatureTensor x u v w -
        TauCeti.Manifold.submanifoldShapeOp cov gM gN f hf x
          (secondFundForm cov gM gN f x v w) u +
        TauCeti.Manifold.submanifoldShapeOp cov gM gN f hf x
          (secondFundForm cov gM gN f x u w) v := by
  obtain ⟨X, Y, Z, hX, hY, hZ, rfl, rfl, rfl⟩ := exists_cmdiff3 (I := I) u v w
  rw [pullback_curvatureOperator_pushforwardVec cov gM gN f hf hcov hX hY hZ x,
    tanPull_add, tanPull_mfderiv hf,
    tanPull_of_isNormalAt gM gN f (isNormalAt_codazziRHS cov gM gN f hf X Y Z x), add_zero]

/-- **Curved-ambient Codazzi equation** (vector-field form) for any smooth `gN`-compatible `cov`. -/
theorem norProj_curvatureTensor_eq (hcov : gN.IsMetricCompatible cov)
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    norProj gM gN f x
        (cov.curvatureTensor (f x) (mfderiv I J f x (X x)) (mfderiv I J f x (Y x))
           (mfderiv I J f x (Z x))) =
      secondFundForm cov gM gN f x (X x) (inducedConn cov gM gN f hf Z x (Y x)) -
        secondFundForm cov gM gN f x (Y x) (inducedConn cov gM gN f hf Z x (X x)) +
        normalConn cov gM gN f (fun y ↦ secondFundForm cov gM gN f y (Y y) (Z y)) x (X x) -
        normalConn cov gM gN f (fun y ↦ secondFundForm cov gM gN f y (X y) (Z y)) x (Y x) -
        secondFundForm cov gM gN f x (mlieBracket I X Y x) (Z x) := by
  rw [pullback_curvatureOperator_pushforwardVec cov gM gN f hf hcov hX hY hZ x,
    norProj_add, norProj_mfderiv hf, zero_add,
    norProj_of_isNormalAt gM gN f (isNormalAt_codazziRHS cov gM gN f hf X Y Z x)]

/-- **Curved-ambient Codazzi equation** (tensorial form): when the induced connection is
torsion-free, `(R^N(df u, df v) df w)^⊥ = (∇_u σ)(v, w) - (∇_v σ)(u, w)`. -/
theorem norProj_curvatureTensor_eq_covDerivSFF_sub (hcov : gN.IsMetricCompatible cov)
    (htM : (inducedConn cov gM gN f hf).torsion = 0)
    (x : M) (u v w : TangentSpace I x) :
    norProj gM gN f x
        (cov.curvatureTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v) (mfderiv I J f x w)) =
      covDerivSFF cov gM gN f hf x u v w - covDerivSFF cov gM gN f hf x v u w := by
  obtain ⟨X, Y, Z, hX, hY, hZ, rfl, rfl, rfl⟩ := exists_cmdiff3 (I := I) u v w
  rw [norProj_curvatureTensor_eq cov gM gN f hf hcov hX hY hZ x,
    covDerivSFF_apply cov gM gN f hf hY hZ x (X x),
    covDerivSFF_apply cov gM gN f hf hX hZ x (Y x),
    ← (CovariantDerivative.torsion_eq_zero_iff _).1 htM
      (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)]
  have hsub (a b c : TangentSpace I x) :
      secondFundForm cov gM gN f x (a - b) c =
        secondFundForm cov gM gN f x a c - secondFundForm cov gM gN f x b c := by
    rw [sub_eq_add_neg, secondFundForm_add_left, ← neg_one_smul ℝ b,
      secondFundForm_smul_left, neg_one_smul, ← sub_eq_add_neg]
  rw [hsub]; abel

end VanDerWaerdenBortolotti

/-! ### 2. Concrete Lorentzian Product-Slice Non-Vacuity Witness -/

section Witness

private def lorentzBilin2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun u v : ℝ × ℝ ↦ u.1 * v.1 - u.2 * v.2)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)).toContinuousBilinearMap

private def lorentzBilin3 : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun u v : ℝ × ℝ × ℝ ↦ u.1 * v.1 - u.2.1 * v.2.1 + u.2.2 * v.2.2)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)).toContinuousBilinearMap

private def constMetricOnModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := E) where
  toContMDiffSection :=
    ⟨fun _ ↦ B, by
      refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
        (F₁ := E) (V := TangentSpace 𝓘(ℝ, E)) (F₂ := E →L[ℝ] ℝ)
        (W := fun x : E ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) (c := fun _ ↦ B) fun a x _ hx₂ ↦ ?_
      ext u v
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space]
      let L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ := B u
      change ((trivializationAt (E →L[ℝ] ℝ)
          (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) a).continuousLinearMapAt ℝ x L) v = _
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
      dsimp only; rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]; rfl⟩
  symm _ := hsymm
  nondegenerate _ := hnd

/-- **Concrete Lorentzian product-slice witness**: the linear slice `f(x, y) = (x, y, 0)` from
`(ℝ × ℝ, dx² - dy²)` into `(ℝ × ℝ × ℝ, dx² - dy² + dz²)` is a smooth pseudo-Riemannian isometric
immersion with Lorentzian signature on both manifolds, nontrivial normal vector `(0, 0, 1)`, and
is totally geodesic, minimal, and totally umbilical for the ambient Levi-Civita connection. -/
theorem lorentzianSliceImmersion_witness :
    ∃ (gM : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ))
      (gN : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ))
      (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ × ℝ), ℝ × ℝ × ℝ⟯)
      (hf : IsPseudoIsometricImmersion gM gN f),
      gM (0, 0) (1, 0) (1, 0) = 1 ∧ gM (0, 0) (0, 1) (0, 1) = -1 ∧
      IsNormalAt gN f (0, 0) (0, 0, 1) ∧ IsTotallyGeodesic gN.leviCivitaConnection gM gN f ∧
      IsMinimal gN.leviCivitaConnection gM gN f hf ∧
      IsTotallyUmbilical gN.leviCivitaConnection gM gN f hf := by
  let gM := constMetricOnModel lorentzBilin2
    ⟨fun u v ↦ by change u.1 * v.1 - u.2 * v.2 = v.1 * u.1 - v.2 * u.2; ring⟩
    (LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun u hu ↦ by
      have h1 : u.1 * 1 - u.2 * 0 = 0 := hu (1, 0); have h2 : u.1 * 0 - u.2 * 1 = 0 := hu (0, 1)
      apply Prod.ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> linarith)
  let gN := constMetricOnModel lorentzBilin3
    ⟨fun u v ↦ by
      change u.1 * v.1 - u.2.1 * v.2.1 + u.2.2 * v.2.2 =
        v.1 * u.1 - v.2.1 * u.2.1 + v.2.2 * u.2.2; ring⟩
    (LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun u hu ↦ by
      have h1 : u.1 * 1 - u.2.1 * 0 + u.2.2 * 0 = 0 := hu (1, 0, 0)
      have h2 : u.1 * 0 - u.2.1 * 1 + u.2.2 * 0 = 0 := hu (0, 1, 0)
      have h3 : u.1 * 0 - u.2.1 * 0 + u.2.2 * 1 = 0 := hu (0, 0, 1)
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> linarith)
  let f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ × ℝ), ℝ × ℝ × ℝ⟯ :=
    ⟨fun p ↦ (p.1, p.2, 0),
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contMDiff⟩
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ))
  have hmf (x : ℝ × ℝ) (u : ℝ × ℝ) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) f x u = (u.1, u.2, 0) := by
    rw [mfderiv_eq_fderiv, show (f : (ℝ × ℝ) → (ℝ × ℝ × ℝ)) = L from rfl, L.fderiv]; rfl
  have hf : IsPseudoIsometricImmersion gM gN f := (isPseudoIsometricImmersion_def gM gN f).2
    fun x u v ↦ by
      change lorentzBilin3 (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) f x u)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) f x v) = lorentzBilin2 u v
      rw [hmf x u, hmf x v]; change u.1 * v.1 - u.2 * v.2 + 0 * 0 = u.1 * v.1 - u.2 * v.2; ring
  let cov0 : CovariantDerivative 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)
      (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) → Type _) :=
    { toFun := fun Y z ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ (Y q : ℝ × ℝ × ℝ)) z
      isCovariantDerivativeOnUniv :=
        { add := fun {Y₁ Y₂ z} hY₁ hY₂ _ ↦ by
            have hd₁ : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ (Y₁ q : ℝ × ℝ × ℝ)) z :=
              TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY₁
            have hd₂ : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ (Y₂ q : ℝ × ℝ × ℝ)) z :=
              TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY₂
            exact fderiv_add hd₁ hd₂
          leibniz := fun {Y φ z} hY hφ _ ↦ by
            let Y0 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := Y
            have hdY : DifferentiableAt ℝ Y0 z :=
              TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
            have hdφ : DifferentiableAt ℝ φ z := mdifferentiableAt_iff_differentiableAt.1 hφ
            ext w; let w0 : ℝ × ℝ × ℝ := w
            have hsm := congrArg (fun M ↦ M w0) (hdφ.hasFDerivAt.smul hdY.hasFDerivAt).fderiv
            change fderiv ℝ (φ • Y0) z w0 =
              φ z • fderiv ℝ Y0 z w0 + mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) φ z w0 • Y0 z
            rw [hsm, mvfderiv_eq_fderiv]
            simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]; abel } }
  have hlc0 : gN.IsLeviCivitaConnection cov0 := by
    refine ⟨?_, ?_⟩
    · rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]; intro z Y₁ Z₁ hY₁ hZ₁ w
      have hd := (lorentzBilin3.isBoundedBilinearMap.hasFDerivAt (p := (Y₁ z, Z₁ z))).comp z
        ((TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY₁).hasFDerivAt.prodMk
          (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ₁).hasFDerivAt)
      have hfun : (fun q ↦ gN q (Y₁ q) (Z₁ q)) =
          (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ lorentzBilin3 p.1 p.2) ∘ fun q ↦ (Y₁ q, Z₁ q) := rfl
      rw [mvfderiv_eq_fderiv, hfun, hd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        IsBoundedBilinearMap.deriv_apply]
      change lorentzBilin3 (Y₁ z) (fderiv ℝ Z₁ z w) + lorentzBilin3 (fderiv ℝ Y₁ z w) (Z₁ z) =
        lorentzBilin3 (fderiv ℝ Y₁ z w) (Z₁ z) + lorentzBilin3 (Y₁ z) (fderiv ℝ Z₁ z w); ring
    · rw [CovariantDerivative.torsion_eq_zero_iff]
      intro X Y z _ _; rw [VectorField.mlieBracket_eq_lieBracket]; rfl
  have htg : IsTotallyGeodesic gN.leviCivitaConnection gM gN f :=
    (isTotallyGeodesic_def gN.leviCivitaConnection gM gN f).2 fun x u v ↦ by
      let v₀ : ℝ × ℝ := v; let w₀ : ℝ × ℝ × ℝ := (v₀.1, v₀.2, 0)
      let Y : Π y : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) y := fun _ ↦ v₀
      have hY : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent (T% Y) x :=
        (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (V := Y) (x := x)).2
          (differentiableAt_const (c := v₀))
      have hpush : pushforwardVec f Y = fun _ ↦ w₀ := funext fun y ↦ by
        rw [pushforwardVec_def]; exact hmf y v₀
      let σ : Π z : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) z := fun _ ↦ w₀
      have hσ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent (T% σ) (f x) :=
        (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (V := σ) (x := f x)).2
          (differentiableAt_const (c := w₀))
      change secondFundForm gN.leviCivitaConnection gM gN f x u (Y x) = 0
      rw [secondFundForm_eq_norProj_pullback gN.leviCivitaConnection gM gN f hf hY u, hpush,
        show (fun _ : ℝ × ℝ ↦ (w₀ :
          ((f : (ℝ × ℝ) → (ℝ × ℝ × ℝ)) *ᵖ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ))) _)) =
          fun y ↦ σ (f y) from rfl,
        pullback_comp_apply gN.leviCivitaConnection f
          (f.contMDiff.mdifferentiable (by simp) x) hσ u,
        gN.isLeviCivitaConnection_leviCivitaConnection.uniqueness hlc0 hσ]
      let du : ℝ × ℝ × ℝ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) f x u
      have hf0 : (cov0 σ (f x) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) f x u) :
          TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (f x)) = 0 := by
        change fderiv ℝ (fun _ : ℝ × ℝ × ℝ ↦ w₀) (f x) du = (0 : ℝ × ℝ × ℝ)
        rw [(hasFDerivAt_const w₀ (f x)).fderiv, zero_apply]
      rw [hf0, norProj_zero]
  refine ⟨gM, gN, f, hf, ?_, ?_, ?_, htg,
    isMinimal_of_isTotallyGeodesic gN.leviCivitaConnection gM gN f hf htg,
    isTotallyUmbilical_of_isTotallyGeodesic gN.leviCivitaConnection gM gN f hf htg⟩
  · change (1 : ℝ) * 1 - 0 * 0 = 1; norm_num
  · change (0 : ℝ) * 0 - 1 * 1 = -1; norm_num
  · exact (isNormalAt_def gN f (0, 0) ((0, 0, 1) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (f (0, 0)))).2
      fun v ↦ by
        change lorentzBilin3 (0, 0, 1) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) f (0, 0) v) = 0
        rw [hmf (0, 0) v]; change (0 : ℝ) * v.1 - 0 * v.2 + 1 * 0 = 0; ring

end Witness

end TauCeti.Manifold

end
