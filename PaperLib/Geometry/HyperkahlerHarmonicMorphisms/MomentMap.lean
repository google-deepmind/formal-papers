/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.HorizontalConformality
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Hyperkahler
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.TensionField
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap

import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Tri-Holomorphic Killing Fields and Hyperkähler Moment Map Calculus

Smooth tri-holomorphic and tri-holomorphic Killing vector fields, Lie-algebra and circle
(scalar-triple) hyperkähler moment maps, quaternionic gradient-frame orthogonality, horizontal
weak conformality with dilation `x ↦ ‖X x‖`, Levi-Civita commutation with `(I, J, K)`, and
harmonicity (`τ(μ) = 0`) on hyperkähler manifolds.

## Main declarations

* `TauCeti.SmoothHypercomplexStructure.IsTriholomorphic` and
  `TauCeti.SmoothHypercomplexStructure.IsTriholomorphicKilling`: smooth vector fields commuting
  under `mlieBracket` with `(I, J, K)` (and preserving the Riemannian metric), with two-generator
  criterion `isTriholomorphic_of_structI_structJ`, twistor commutation
  `IsTriholomorphic.twistorSection`, and real vector-space closure.
* `TauCeti.SmoothHypercomplexStructure.IsHyperkahlerMomentMap`,
  `TauCeti.SmoothHypercomplexStructure.IsCircleMomentMap`,
  `TauCeti.InfinitesimalAction.ofVectorField`, and
  `TauCeti.SmoothHypercomplexStructure.isHyperkahlerMomentMap_real_iff_isCircleMomentMap`:
  Lie-algebra hyperkähler moment map triples `(μI, μJ, μK)`, scalar-triple moment maps
  `μ : M → EuclideanSpace ℝ (Fin 3)`, and their exact equivalence for `𝔤 = ℝ`.
* `TauCeti.SmoothHypercomplexStructure.IsCircleMomentMap.mgradient_inner_dir`,
  `TauCeti.SmoothHypercomplexStructure.IsCircleMomentMap.inner_mgradient_coord`,
  `TauCeti.SmoothHypercomplexStructure.IsCircleMomentMap.isHorizontallyWeaklyConformalWith`, and
  `TauCeti.SmoothHypercomplexStructure.IsCircleMomentMap.isHorizontallyConformalWith_of_ne_zero`:
  gradient frame identities `∇ μ_r = J_{e_r} X`, orthogonality `⟪∇ μ_r, ∇ μ_s⟫ = δ_{r s} ‖X‖ ^ 2`,
  and horizontal weak conformality with dilation `x ↦ ‖X x‖`.
* `TauCeti.SmoothHypercomplexStructure.IsTriholomorphic.leviCivita_comm_structI`,
  `TauCeti.SmoothHypercomplexStructure.IsHyperkahler.isTriholomorphic_iff_leviCivita_comm`,
  `TauCeti.SmoothHypercomplexStructure.IsCircleMomentMap.laplaceBeltrami_inner_dir_eq_trace`,
  `TauCeti.SmoothHypercomplexStructure.IsCircleMomentMap.laplaceBeltrami_inner_dir_eq_zero`, and
  `TauCeti.SmoothHypercomplexStructure.IsCircleMomentMap.isHarmonicMap`: commutation of `v ↦ ∇_v X`
  with `(I, J, K)`, trace vanishing `Δ ⟨a, μ⟩ = tr(J_a ∘ ∇ X) = 0`, and harmonicity of `μ`.
* `TauCeti.quatUnitField`, `TauCeti.quatUnitMomentMap`, `TauCeti.quatEulerField`, and
  `TauCeti.quatLeftIField`: `[Nontrivial]` witnesses on `ℍ` separating `IsTriholomorphic`,
  `IsKillingField`, `IsTriholomorphicKilling`, and `IsCircleMomentMap`.
-/

public section
noncomputable section

open Bundle FiberBundle VectorField CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace Topology Quaternion

namespace TauCeti

/-! ### 1. Infinitesimal `ℝ`-action of a single smooth vector field -/
section RealInfinitesimalAction
attribute [local instance 100] LieRing.ofAssociativeRing
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I ∞ M]

private lemma isMomentMap_real_iff {σ : SmoothTwoForm I M} {a : InfinitesimalAction ℝ I M}
    {X : Π x : M, TangentSpace I x} (ha : ∀ t : ℝ, a t = t • X) {f : M → ℝ} :
    σ.IsMomentMap a (fun x ↦ LinearMap.toSpanSingleton ℝ ℝ (f x)) ↔ ContMDiff I 𝓘(ℝ) ∞ f ∧
      ∀ (x : M) (v : TangentSpace I x), mvfderiv I f x v = σ.eval₂ x (X x) v := by
  refine ⟨fun h ↦ ⟨by simpa only [LinearMap.toSpanSingleton_apply, one_smul] using h.contMDiff 1,
      fun x v ↦ ?_⟩, fun ⟨hf, heval⟩ ↦ ⟨fun t ↦
      (contMDiff_const : ContMDiff I 𝓘(ℝ) ∞ fun _ : M ↦ t).mul hf, fun t ↦ ?_⟩⟩
  · have he := h.eval₂_apply 1 x v; rw [ha 1, Pi.smul_apply, one_smul] at he
    simpa only [LinearMap.toSpanSingleton_apply, one_smul] using he.symm
  · refine SmoothTwoForm.isHamiltonianVectorField_iff.mpr fun x v ↦ ?_
    change σ.eval₂ x (a t x) v = mvfderiv I (t • f) x v
    have hsmul : σ.eval₂ x (t • X x) v = t * σ.eval₂ x (X x) v := by
      rw [← SmoothForm.bilinFormAt_apply, ← SmoothForm.bilinFormAt_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul]
    rw [ha t, Pi.smul_apply, hsmul, mvfderiv_const_smul_field, smul_apply, smul_eq_mul, heval x v]

variable [CompleteSpace E]
/-- The infinitesimal `ℝ`-action `t ↦ t • X` generated by a smooth vector field `X` on `M`. -/
@[expose] def InfinitesimalAction.ofVectorField {X : Π x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X)) : InfinitesimalAction ℝ I M where
  toLinearMap := LinearMap.toSpanSingleton ℝ (Π x : M, TangentSpace I x) X
  contMDiff_toLinearMap' t := by
    simpa only [LinearMap.toSpanSingleton_apply] using hX.const_smul_section (a := t)
  toLinearMap_lie' s t := funext fun x ↦ by
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    have hXd : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
    change (s * t - t * s) • X x = -mlieBracket I (s • X) (t • X) x
    rw [show s * t - t * s = 0 by ring, zero_smul, mlieBracket_const_smul_left hXd,
      mlieBracket_const_smul_right hXd, mlieBracket_self, Pi.zero_apply, smul_zero, smul_zero,
      neg_zero]

theorem InfinitesimalAction.ofVectorField_def {X : Π x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X)) : (InfinitesimalAction.ofVectorField hX).toLinearMap =
      LinearMap.toSpanSingleton ℝ (Π x : M, TangentSpace I x) X := rfl

@[simp, grind =] theorem InfinitesimalAction.ofVectorField_apply {X : Π x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (t : ℝ) :
    InfinitesimalAction.ofVectorField hX t = t • X := rfl
end RealInfinitesimalAction

namespace SmoothHypercomplexStructure

/-! ### 2. Tri-holomorphic and tri-holomorphic Killing vector fields -/
section Triholomorphic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {H : SmoothHypercomplexStructure I M} {X X' : Π x : M, TangentSpace I x}

/-- A smooth vector field `X` on `(M, H)` is **tri-holomorphic** if its Lie bracket commutes with
`H.structI`, `H.structJ`, and `H.structK` against every smooth vector field `Y` on `M`. -/
@[expose] def IsTriholomorphic (H : SmoothHypercomplexStructure I M)
    (X : Π x : M, TangentSpace I x) : Prop :=
  CMDiff ∞ (T% X) ∧ ∀ ⦃Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% Y) → ∀ x : M,
    mlieBracket I X (fun y ↦ H.structI y (Y y)) x = H.structI x (mlieBracket I X Y x) ∧
    mlieBracket I X (fun y ↦ H.structJ y (Y y)) x = H.structJ x (mlieBracket I X Y x) ∧
    mlieBracket I X (fun y ↦ H.structK y (Y y)) x = H.structK x (mlieBracket I X Y x)

theorem isTriholomorphic_def (H : SmoothHypercomplexStructure I M)
    (X : Π x : M, TangentSpace I x) : H.IsTriholomorphic X =
      (CMDiff ∞ (T% X) ∧ ∀ ⦃Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% Y) → ∀ x : M,
        mlieBracket I X (fun y ↦ H.structI y (Y y)) x = H.structI x (mlieBracket I X Y x) ∧
        mlieBracket I X (fun y ↦ H.structJ y (Y y)) x = H.structJ x (mlieBracket I X Y x) ∧
        mlieBracket I X (fun y ↦ H.structK y (Y y)) x = H.structK x (mlieBracket I X Y x)) := rfl

@[grind =] theorem isTriholomorphic_iff : H.IsTriholomorphic X ↔ CMDiff ∞ (T% X) ∧
    (∀ ⦃Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% Y) → ∀ x : M,
      mlieBracket I X (fun y ↦ H.structI y (Y y)) x = H.structI x (mlieBracket I X Y x)) ∧
    (∀ ⦃Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% Y) → ∀ x : M,
      mlieBracket I X (fun y ↦ H.structJ y (Y y)) x = H.structJ x (mlieBracket I X Y x)) ∧
    (∀ ⦃Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% Y) → ∀ x : M,
      mlieBracket I X (fun y ↦ H.structK y (Y y)) x = H.structK x (mlieBracket I X Y x)) :=
  ⟨fun ⟨hX, h⟩ ↦ ⟨hX, fun _ hY x ↦ (h hY x).1, fun _ hY x ↦ (h hY x).2.1,
      fun _ hY x ↦ (h hY x).2.2⟩,
    fun ⟨hX, hI, hJ, hK⟩ ↦ ⟨hX, fun _ hY x ↦ ⟨hI hY x, hJ hY x, hK hY x⟩⟩⟩

/-- Smoothness (`CMDiff ∞`) of a tri-holomorphic vector field. -/
theorem IsTriholomorphic.contMDiff (hX : H.IsTriholomorphic X) : CMDiff ∞ (T% X) := hX.1

/-- Lie-bracket commutation `[X, I Y]_x = I_x [X, Y]_x` for a tri-holomorphic vector field. -/
theorem IsTriholomorphic.mlieBracket_structI (hX : H.IsTriholomorphic X)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    mlieBracket I X (fun y ↦ H.structI y (Y y)) x = H.structI x (mlieBracket I X Y x) :=
  (hX.2 hY x).1

/-- Lie-bracket commutation `[X, J Y]_x = J_x [X, Y]_x` for a tri-holomorphic vector field. -/
theorem IsTriholomorphic.mlieBracket_structJ (hX : H.IsTriholomorphic X)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    mlieBracket I X (fun y ↦ H.structJ y (Y y)) x = H.structJ x (mlieBracket I X Y x) :=
  (hX.2 hY x).2.1

/-- Lie-bracket commutation `[X, K Y]_x = K_x [X, Y]_x` for a tri-holomorphic vector field. -/
theorem IsTriholomorphic.mlieBracket_structK (hX : H.IsTriholomorphic X)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    mlieBracket I X (fun y ↦ H.structK y (Y y)) x = H.structK x (mlieBracket I X Y x) :=
  (hX.2 hY x).2.2

/-- Commuting with `structI` and `structJ` forces commutation with `structK = structI ∘ structJ`. -/
theorem isTriholomorphic_of_structI_structJ (hX : CMDiff ∞ (T% X))
    (hI : ∀ ⦃Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% Y) → ∀ x : M,
      mlieBracket I X (fun y ↦ H.structI y (Y y)) x = H.structI x (mlieBracket I X Y x))
    (hJ : ∀ ⦃Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% Y) → ∀ x : M,
      mlieBracket I X (fun y ↦ H.structJ y (Y y)) x = H.structJ x (mlieBracket I X Y x)) :
    H.IsTriholomorphic X := by
  refine ⟨hX, fun Y hY x ↦ ⟨hI hY x, hJ hY x, ?_⟩⟩
  have hKY : (fun y ↦ H.structK y (Y y)) = fun y ↦ H.structI y (H.structJ y (Y y)) :=
    funext fun y ↦ (H.structI_apply_structJ y (Y y)).symm
  rw [hKY, hI (H.structJ.contMDiff_apply hY) x, hJ hY x, H.structI_apply_structJ]

/-- The zero vector field is tri-holomorphic on any hypercomplex manifold. -/
theorem isTriholomorphic_zero (H : SmoothHypercomplexStructure I M) :
    H.IsTriholomorphic (0 : Π x : M, TangentSpace I x) :=
  isTriholomorphic_of_structI_structJ (contMDiff_zeroSection ℝ (TangentSpace I))
    (fun _ _ x ↦ by simp [(H.structI.toEndomorphism x).map_zero])
    (fun _ _ x ↦ by simp [(H.structJ.toEndomorphism x).map_zero])

section CompleteModel
variable [CompleteSpace E]
/-- A tri-holomorphic vector field commutes under `mlieBracket` with `H.twistorSection a`. -/
theorem IsTriholomorphic.twistorSection (hX : H.IsTriholomorphic X) (a : EuclideanSpace ℝ (Fin 3))
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    mlieBracket I X (fun y ↦ H.twistorSection a y (Y y)) x =
      H.twistorSection a x (mlieBracket I X Y x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hId := (H.structI.contMDiff_apply hY x).mdifferentiableAt (by simp)
  have hJd := (H.structJ.contMDiff_apply hY x).mdifferentiableAt (by simp)
  have hKd := (H.structK.contMDiff_apply hY x).mdifferentiableAt (by simp)
  have ha0 := ((H.structI.contMDiff_apply hY).const_smul_section (a := a 0) x).mdifferentiableAt
    (by simp)
  have ha1 := ((H.structJ.contMDiff_apply hY).const_smul_section (a := a 1) x).mdifferentiableAt
    (by simp)
  have ha2 := ((H.structK.contMDiff_apply hY).const_smul_section (a := a 2) x).mdifferentiableAt
    (by simp)
  have hexp : (fun y ↦ H.twistorSection a y (Y y)) = a 0 • (fun y ↦ H.structI y (Y y)) +
      a 1 • (fun y ↦ H.structJ y (Y y)) + a 2 • (fun y ↦ H.structK y (Y y)) := rfl
  rw [hexp, mlieBracket_add_right (mdifferentiableAt_add_section ha0 ha1) ha2,
    mlieBracket_add_right ha0 ha1, mlieBracket_const_smul_right hId,
    mlieBracket_const_smul_right hJd, mlieBracket_const_smul_right hKd,
    hX.mlieBracket_structI hY x, hX.mlieBracket_structJ hY x, hX.mlieBracket_structK hY x,
    twistorSection_apply]

/-- The sum of two tri-holomorphic vector fields is tri-holomorphic. -/
theorem IsTriholomorphic.add (hX : H.IsTriholomorphic X) (hX' : H.IsTriholomorphic X') :
    H.IsTriholomorphic (X + X') := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hcomm (J : SmoothAlmostComplexStructure I M)
      (h1 : ∀ ⦃Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% Y) → ∀ x,
        mlieBracket I X (fun y ↦ J y (Y y)) x = J x (mlieBracket I X Y x))
      (h2 : ∀ ⦃Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% Y) → ∀ x,
        mlieBracket I X' (fun y ↦ J y (Y y)) x = J x (mlieBracket I X' Y x))
      ⦃Y : Π x : M, TangentSpace I x⦄ (hY : CMDiff ∞ (T% Y)) (x : M) :
      mlieBracket I (X + X') (fun y ↦ J y (Y y)) x = J x (mlieBracket I (X + X') Y x) := by
    have hXd := (hX.contMDiff x).mdifferentiableAt (by simp)
    have hX'd := (hX'.contMDiff x).mdifferentiableAt (by simp)
    rw [mlieBracket_add_left hXd hX'd, mlieBracket_add_left hXd hX'd, h1 hY x, h2 hY x,
      ← (J.toEndomorphism x).map_add]
  exact isTriholomorphic_of_structI_structJ (hX.contMDiff.add_section hX'.contMDiff)
    (hcomm H.structI (fun _ ↦ hX.mlieBracket_structI) (fun _ ↦ hX'.mlieBracket_structI))
    (hcomm H.structJ (fun _ ↦ hX.mlieBracket_structJ) (fun _ ↦ hX'.mlieBracket_structJ))

/-- A real scalar multiple of a tri-holomorphic vector field is tri-holomorphic. -/
theorem IsTriholomorphic.const_smul (hX : H.IsTriholomorphic X) (c : ℝ) :
    H.IsTriholomorphic (c • X) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hcomm (J : SmoothAlmostComplexStructure I M)
      (h1 : ∀ ⦃Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% Y) → ∀ x,
        mlieBracket I X (fun y ↦ J y (Y y)) x = J x (mlieBracket I X Y x))
      ⦃Y : Π x : M, TangentSpace I x⦄ (hY : CMDiff ∞ (T% Y)) (x : M) :
      mlieBracket I (c • X) (fun y ↦ J y (Y y)) x = J x (mlieBracket I (c • X) Y x) := by
    have hXd := (hX.contMDiff x).mdifferentiableAt (by simp)
    rw [mlieBracket_const_smul_left hXd, mlieBracket_const_smul_left hXd, h1 hY x,
      ← (J.toEndomorphism x).map_smul]
  exact isTriholomorphic_of_structI_structJ (hX.contMDiff.const_smul_section (a := c))
    (hcomm H.structI fun _ ↦ hX.mlieBracket_structI)
    (hcomm H.structJ fun _ ↦ hX.mlieBracket_structJ)
end CompleteModel
end Triholomorphic

section TriholomorphicKilling
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {H : SmoothHypercomplexStructure I M} {X X' : Π x : M, TangentSpace I x}

/-- A vector field `X` on `(M, g, H)` is a **tri-holomorphic Killing vector field** if `X` is both
tri-holomorphic for `H` and a Killing vector field for `g`. -/
@[expose] def IsTriholomorphicKilling (H : SmoothHypercomplexStructure I M)
    (X : Π x : M, TangentSpace I x) : Prop := H.IsTriholomorphic X ∧ Manifold.IsKillingField I X

theorem isTriholomorphicKilling_def (H : SmoothHypercomplexStructure I M)
    (X : Π x : M, TangentSpace I x) :
    H.IsTriholomorphicKilling X = (H.IsTriholomorphic X ∧ Manifold.IsKillingField I X) := rfl

@[grind =] theorem isTriholomorphicKilling_iff :
    H.IsTriholomorphicKilling X ↔ H.IsTriholomorphic X ∧ Manifold.IsKillingField I X := Iff.rfl

/-- Underlying `IsTriholomorphic` property of a tri-holomorphic Killing field. -/
theorem IsTriholomorphicKilling.isTriholomorphic (hX : H.IsTriholomorphicKilling X) :
    H.IsTriholomorphic X := hX.1

/-- Underlying `Manifold.IsKillingField` property of a tri-holomorphic Killing field. -/
theorem IsTriholomorphicKilling.isKillingField (hX : H.IsTriholomorphicKilling X) :
    Manifold.IsKillingField I X := hX.2

/-- Smoothness (`CMDiff ∞`) of a tri-holomorphic Killing vector field. -/
theorem IsTriholomorphicKilling.contMDiff (hX : H.IsTriholomorphicKilling X) : CMDiff ∞ (T% X) :=
  hX.1.contMDiff

/-- The zero vector field is a tri-holomorphic Killing field. -/
theorem isTriholomorphicKilling_zero (H : SmoothHypercomplexStructure I M) :
    H.IsTriholomorphicKilling (0 : Π x : M, TangentSpace I x) :=
  ⟨H.isTriholomorphic_zero, Manifold.isKillingField_zero⟩

/-- The sum of two tri-holomorphic Killing fields is a tri-holomorphic Killing field. -/
theorem IsTriholomorphicKilling.add [CompleteSpace E] (hX : H.IsTriholomorphicKilling X)
    (hX' : H.IsTriholomorphicKilling X') : H.IsTriholomorphicKilling (X + X') :=
  ⟨hX.1.add hX'.1, hX.2.add hX'.2⟩

/-- A real scalar multiple of a tri-holomorphic Killing field is a tri-holomorphic Killing field. -/
theorem IsTriholomorphicKilling.const_smul [CompleteSpace E] (hX : H.IsTriholomorphicKilling X)
    (c : ℝ) : H.IsTriholomorphicKilling (c • X) := ⟨hX.1.const_smul c, hX.2.const_smul c⟩
end TriholomorphicKilling

/-! ### 3. Lie-algebra and circle hyperkähler moment maps -/
section MomentMapDefs
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A triple `(μI, μJ, μK)` of `𝔤*`-valued maps on `(M, g, H)` is a **hyperkähler moment map** for
`a : InfinitesimalAction 𝔤 I M` if every `a Z` is `IsTriholomorphicKilling` and `μI, μJ, μK` are
moment maps for `ω_I, ω_J, ω_K`. -/
@[expose] def IsHyperkahlerMomentMap {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (H : SmoothHypercomplexStructure I M) (a : InfinitesimalAction 𝔤 I M)
    (μI μJ μK : M → Module.Dual ℝ 𝔤) : Prop :=
  (∀ Z : 𝔤, H.IsTriholomorphicKilling (a Z)) ∧ H.structI.fundamentalTwoForm.IsMomentMap a μI ∧
    H.structJ.fundamentalTwoForm.IsMomentMap a μJ ∧ H.structK.fundamentalTwoForm.IsMomentMap a μK

theorem isHyperkahlerMomentMap_def {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (H : SmoothHypercomplexStructure I M) (a : InfinitesimalAction 𝔤 I M)
    (μI μJ μK : M → Module.Dual ℝ 𝔤) : H.IsHyperkahlerMomentMap a μI μJ μK =
      ((∀ Z : 𝔤, H.IsTriholomorphicKilling (a Z)) ∧ H.structI.fundamentalTwoForm.IsMomentMap a μI ∧
        H.structJ.fundamentalTwoForm.IsMomentMap a μJ ∧
        H.structK.fundamentalTwoForm.IsMomentMap a μK) := rfl

@[grind =] theorem isHyperkahlerMomentMap_iff {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {H : SmoothHypercomplexStructure I M} {a : InfinitesimalAction 𝔤 I M}
    {μI μJ μK : M → Module.Dual ℝ 𝔤} : H.IsHyperkahlerMomentMap a μI μJ μK ↔
      (∀ Z : 𝔤, H.IsTriholomorphicKilling (a Z)) ∧ H.structI.fundamentalTwoForm.IsMomentMap a μI ∧
        H.structJ.fundamentalTwoForm.IsMomentMap a μJ ∧
        H.structK.fundamentalTwoForm.IsMomentMap a μK := Iff.rfl

/-- Adding constants `(νI, νJ, νK)` in `𝔤*` preserves `IsHyperkahlerMomentMap`. -/
theorem IsHyperkahlerMomentMap.add_const {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {H : SmoothHypercomplexStructure I M} {a : InfinitesimalAction 𝔤 I M}
    {μI μJ μK : M → Module.Dual ℝ 𝔤} (h : H.IsHyperkahlerMomentMap a μI μJ μK)
    (νI νJ νK : Module.Dual ℝ 𝔤) :
    H.IsHyperkahlerMomentMap a (fun x ↦ μI x + νI) (fun x ↦ μJ x + νJ) (fun x ↦ μK x + νK) :=
  ⟨h.1, h.2.1.add_const νI, h.2.2.1.add_const νJ, h.2.2.2.add_const νK⟩

/-- Restricting a hyperkähler moment map along a Lie algebra homomorphism `f : 𝔥 →ₗ⁅ℝ⁆ 𝔤`. -/
theorem IsHyperkahlerMomentMap.comp {𝔤 𝔥 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [LieRing 𝔥] [LieAlgebra ℝ 𝔥] {H : SmoothHypercomplexStructure I M}
    {a : InfinitesimalAction 𝔤 I M} {μI μJ μK : M → Module.Dual ℝ 𝔤}
    (h : H.IsHyperkahlerMomentMap a μI μJ μK) (f : 𝔥 →ₗ⁅ℝ⁆ 𝔤) :
    H.IsHyperkahlerMomentMap (a.comp f) (fun x ↦ (μI x).comp (f : 𝔥 →ₗ[ℝ] 𝔤))
      (fun x ↦ (μJ x).comp (f : 𝔥 →ₗ[ℝ] 𝔤)) (fun x ↦ (μK x).comp (f : 𝔥 →ₗ[ℝ] 𝔤)) :=
  ⟨fun Z ↦ by rw [InfinitesimalAction.comp_apply]; exact h.1 (f Z),
    h.2.1.comp f, h.2.2.1.comp f, h.2.2.2.comp f⟩

/-- A smooth map `μ : M → EuclideanSpace ℝ (Fin 3)` is a **circle** (scalar-triple) **hyperkähler
moment map** for `X` on `(M, g, H)` if `d(μ · 0)_x v = ω_I(X_x, v)`, `d(μ · 1)_x v = ω_J(X_x, v)`,
and `d(μ · 2)_x v = ω_K(X_x, v)`. -/
@[expose] def IsCircleMomentMap (H : SmoothHypercomplexStructure I M)
    (X : Π x : M, TangentSpace I x) (μ : M → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ μ ∧ ∀ (x : M) (v : TangentSpace I x),
    mvfderiv I (fun y ↦ μ y 0) x v = H.structI.fundamentalTwoForm.eval₂ x (X x) v ∧
    mvfderiv I (fun y ↦ μ y 1) x v = H.structJ.fundamentalTwoForm.eval₂ x (X x) v ∧
    mvfderiv I (fun y ↦ μ y 2) x v = H.structK.fundamentalTwoForm.eval₂ x (X x) v

theorem isCircleMomentMap_def (H : SmoothHypercomplexStructure I M)
    (X : Π x : M, TangentSpace I x) (μ : M → EuclideanSpace ℝ (Fin 3)) :
    H.IsCircleMomentMap X μ =
      (ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ μ ∧ ∀ (x : M) (v : TangentSpace I x),
        mvfderiv I (fun y ↦ μ y 0) x v = H.structI.fundamentalTwoForm.eval₂ x (X x) v ∧
        mvfderiv I (fun y ↦ μ y 1) x v = H.structJ.fundamentalTwoForm.eval₂ x (X x) v ∧
        mvfderiv I (fun y ↦ μ y 2) x v = H.structK.fundamentalTwoForm.eval₂ x (X x) v) := rfl

@[grind =] theorem isCircleMomentMap_iff {H : SmoothHypercomplexStructure I M}
    {X : Π x : M, TangentSpace I x} {μ : M → EuclideanSpace ℝ (Fin 3)} :
    H.IsCircleMomentMap X μ ↔ ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ μ ∧
      (∀ (x : M) (v : TangentSpace I x),
        mvfderiv I (fun y ↦ μ y 0) x v = H.structI.fundamentalTwoForm.eval₂ x (X x) v) ∧
      (∀ (x : M) (v : TangentSpace I x),
        mvfderiv I (fun y ↦ μ y 1) x v = H.structJ.fundamentalTwoForm.eval₂ x (X x) v) ∧
      (∀ (x : M) (v : TangentSpace I x),
        mvfderiv I (fun y ↦ μ y 2) x v = H.structK.fundamentalTwoForm.eval₂ x (X x) v) :=
  ⟨fun ⟨hμ, h⟩ ↦ ⟨hμ, fun x v ↦ (h x v).1, fun x v ↦ (h x v).2.1, fun x v ↦ (h x v).2.2⟩,
    fun ⟨hμ, h0, h1, h2⟩ ↦ ⟨hμ, fun x v ↦ ⟨h0 x v, h1 x v, h2 x v⟩⟩⟩

namespace IsCircleMomentMap
variable {H : SmoothHypercomplexStructure I M} {X : Π x : M, TangentSpace I x}
  {μ : M → EuclideanSpace ℝ (Fin 3)} (hμ : H.IsCircleMomentMap X μ)
include hμ

/-- Smoothness (`C^∞`) of a circle hyperkähler moment map `μ`. -/
theorem contMDiff : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ μ := hμ.1

/-- Smoothness (`C^∞`) of coordinate `y ↦ μ y r` (`r : Fin 3`). -/
theorem contMDiff_coord (r : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ μ y r) :=
  (EuclideanSpace.proj (𝕜 := ℝ) r).contMDiff.comp hμ.contMDiff

/-- Smoothness (`C^∞`) of the directional projection `y ↦ ⟪a, μ y⟫`. -/
theorem contMDiff_inner_dir (a : EuclideanSpace ℝ (Fin 3)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ⟪a, μ y⟫) := (innerSL ℝ a).contMDiff.comp hμ.contMDiff

/-- Pointwise differentiability of `μ` at `x : M`. -/
theorem mdifferentiableAt (x : M) : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x :=
  (hμ.contMDiff x).mdifferentiableAt (by simp)

/-- Pointwise differentiability of coordinate `r : Fin 3` at `x : M`. -/
theorem mdifferentiableAt_coord (r : Fin 3) (x : M) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ μ y r) x :=
  (hμ.contMDiff_coord r x).mdifferentiableAt (by simp)

/-- First coordinate moment identity `d(μ · 0)_x v = ω_I(X_x, v)`. -/
theorem mvfderiv_coord_zero (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ μ y 0) x v = H.structI.fundamentalTwoForm.eval₂ x (X x) v := (hμ.2 x v).1

/-- Second coordinate moment identity `d(μ · 1)_x v = ω_J(X_x, v)`. -/
theorem mvfderiv_coord_one (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ μ y 1) x v = H.structJ.fundamentalTwoForm.eval₂ x (X x) v := (hμ.2 x v).2.1

/-- Third coordinate moment identity `d(μ · 2)_x v = ω_K(X_x, v)`. -/
theorem mvfderiv_coord_two (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ μ y 2) x v = H.structK.fundamentalTwoForm.eval₂ x (X x) v := (hμ.2 x v).2.2

/-- Shifting a circle hyperkähler moment map by a constant `c : EuclideanSpace ℝ (Fin 3)`. -/
theorem add_const (c : EuclideanSpace ℝ (Fin 3)) : H.IsCircleMomentMap X (fun y ↦ μ y + c) := by
  have hd (r : Fin 3) (x : M) (v : TangentSpace I x) :
      mvfderiv I (fun y ↦ (μ y + c) r) x v = mvfderiv I (fun y ↦ μ y r) x v := by
    simp only [PiLp.add_apply]; rw [mvfderiv_fun_add (hμ.mdifferentiableAt_coord r x)
      mdifferentiableAt_const, mvfderiv_const, add_zero]
  exact isCircleMomentMap_iff.mpr ⟨hμ.contMDiff.add contMDiff_const,
    fun x v ↦ (hd 0 x v).trans (hμ.mvfderiv_coord_zero x v),
    fun x v ↦ (hd 1 x v).trans (hμ.mvfderiv_coord_one x v),
    fun x v ↦ (hd 2 x v).trans (hμ.mvfderiv_coord_two x v)⟩

/-- **Directional differential identity**: `d(y ↦ ⟪a, μ y⟫)_x v = ⟪J_{a, x} X_x, v⟫`. -/
theorem mvfderiv_inner_dir (hH : H.IsHyperhermitian) (a : EuclideanSpace ℝ (Fin 3))
    (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ ⟪a, μ y⟫) x v = ⟪H.twistorSection a x (X x), v⟫ := by
  have hexp : (fun y : M ↦ ⟪a, μ y⟫) =
      a 0 • (fun y ↦ μ y 0) + a 1 • (fun y ↦ μ y 1) + a 2 • (fun y ↦ μ y 2) :=
    funext fun y ↦ by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  have hd0 := (hμ.mdifferentiableAt_coord 0 x).const_smul (a 0)
  have hd1 := (hμ.mdifferentiableAt_coord 1 x).const_smul (a 1)
  have hd2 := (hμ.mdifferentiableAt_coord 2 x).const_smul (a 2)
  rw [hexp, mvfderiv_add (hd0.add hd1) hd2, mvfderiv_add hd0 hd1,
    mvfderiv_const_smul_field, mvfderiv_const_smul_field, mvfderiv_const_smul_field]
  simp only [add_apply, smul_apply, smul_eq_mul, hμ.mvfderiv_coord_zero, hμ.mvfderiv_coord_one,
    hμ.mvfderiv_coord_two, hH.1.fundamentalTwoForm_eval₂_eq, hH.2.1.fundamentalTwoForm_eval₂_eq,
    hH.2.2.fundamentalTwoForm_eval₂_eq, twistorSection_apply, inner_add_left, real_inner_smul_left]
end IsCircleMomentMap

section RealBridge
attribute [local instance 100] LieRing.ofAssociativeRing
/-- **Equivalence between `𝔤 = ℝ` hyperkähler moment maps and circle moment maps**: for any `a`
with `∀ t, a t = t • X`, `(μ · 0, μ · 1, μ · 2)` is a `𝔤 = ℝ` `IsHyperkahlerMomentMap` iff
`H.IsTriholomorphicKilling X ∧ H.IsCircleMomentMap X μ`. -/
theorem isHyperkahlerMomentMap_real_iff_isCircleMomentMap
    {H : SmoothHypercomplexStructure I M} {a : InfinitesimalAction ℝ I M}
    {X : Π x : M, TangentSpace I x} (ha : ∀ t : ℝ, a t = t • X)
    {μ : M → EuclideanSpace ℝ (Fin 3)} :
    H.IsHyperkahlerMomentMap a (fun x ↦ LinearMap.toSpanSingleton ℝ ℝ (μ x 0))
        (fun x ↦ LinearMap.toSpanSingleton ℝ ℝ (μ x 1))
        (fun x ↦ LinearMap.toSpanSingleton ℝ ℝ (μ x 2)) ↔
      H.IsTriholomorphicKilling X ∧ H.IsCircleMomentMap X μ := by
  rw [isHyperkahlerMomentMap_iff, isMomentMap_real_iff ha, isMomentMap_real_iff ha,
    isMomentMap_real_iff ha, isCircleMomentMap_iff]
  refine ⟨fun ⟨hact, ⟨hc0, he0⟩, ⟨hc1, he1⟩, ⟨hc2, he2⟩⟩ ↦ ⟨by simpa [ha 1] using hact 1,
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff.comp
        (contMDiff_pi_module_iff.mpr fun i ↦ by fin_cases i; exacts [hc0, hc1, hc2]),
      he0, he1, he2⟩, fun ⟨hXK, hμ, he0, he1, he2⟩ ↦ ?_⟩
  have hμ' : H.IsCircleMomentMap X μ := isCircleMomentMap_iff.mpr ⟨hμ, he0, he1, he2⟩
  exact ⟨fun t ↦ ha t ▸ hXK.const_smul t,
    ⟨hμ'.contMDiff_coord 0, he0⟩, ⟨hμ'.contMDiff_coord 1, he1⟩, ⟨hμ'.contMDiff_coord 2, he2⟩⟩
end RealBridge

/-! ### 4. Gradient frame and horizontal weak conformality -/
namespace IsCircleMomentMap
variable {H : SmoothHypercomplexStructure I M} {X : Π x : M, TangentSpace I x}
  {μ : M → EuclideanSpace ℝ (Fin 3)} (hμ : H.IsCircleMomentMap X μ)
include hμ

/-- **Directional gradient identity**: `∇ (y ↦ ⟪a, μ y⟫) x = J_{a, x} X_x`. -/
theorem mgradient_inner_dir (hH : H.IsHyperhermitian) (a : EuclideanSpace ℝ (Fin 3)) (x : M) :
    Manifold.mgradient I (fun y ↦ ⟪a, μ y⟫) x = H.twistorSection a x (X x) :=
  (Manifold.eq_mgradient_iff.mpr fun v ↦ (hμ.mvfderiv_inner_dir hH a x v).symm).symm

/-- First component gradient formula: `∇ (μ · 0) x = I_x X_x`. -/
theorem mgradient_coord_zero (hH : H.IsHyperhermitian) (x : M) :
    Manifold.mgradient I (fun y ↦ μ y 0) x = H.structI x (X x) :=
  (Manifold.eq_mgradient_iff.mpr fun v ↦ by
    rw [hμ.mvfderiv_coord_zero, hH.1.fundamentalTwoForm_eval₂_eq]).symm

/-- Second component gradient formula: `∇ (μ · 1) x = J_x X_x`. -/
theorem mgradient_coord_one (hH : H.IsHyperhermitian) (x : M) :
    Manifold.mgradient I (fun y ↦ μ y 1) x = H.structJ x (X x) :=
  (Manifold.eq_mgradient_iff.mpr fun v ↦ by
    rw [hμ.mvfderiv_coord_one, hH.2.1.fundamentalTwoForm_eval₂_eq]).symm

/-- Third component gradient formula: `∇ (μ · 2) x = K_x X_x`. -/
theorem mgradient_coord_two (hH : H.IsHyperhermitian) (x : M) :
    Manifold.mgradient I (fun y ↦ μ y 2) x = H.structK x (X x) :=
  (Manifold.eq_mgradient_iff.mpr fun v ↦ by
    rw [hμ.mvfderiv_coord_two, hH.2.2.fundamentalTwoForm_eval₂_eq]).symm

/-- Applying `I_x` to `∇ (μ · 0) x` recovers `-X_x`. -/
theorem structI_mgradient_coord_zero (hH : H.IsHyperhermitian) (x : M) :
    H.structI x (Manifold.mgradient I (fun y ↦ μ y 0) x) = -X x := by
  rw [hμ.mgradient_coord_zero hH x, H.structI.apply_apply]

/-- Applying `J_x` to `∇ (μ · 1) x` recovers `-X_x`. -/
theorem structJ_mgradient_coord_one (hH : H.IsHyperhermitian) (x : M) :
    H.structJ x (Manifold.mgradient I (fun y ↦ μ y 1) x) = -X x := by
  rw [hμ.mgradient_coord_one hH x, H.structJ.apply_apply]

/-- Applying `K_x` to `∇ (μ · 2) x` recovers `-X_x`. -/
theorem structK_mgradient_coord_two (hH : H.IsHyperhermitian) (x : M) :
    H.structK x (Manifold.mgradient I (fun y ↦ μ y 2) x) = -X x := by
  rw [hμ.mgradient_coord_two hH x, H.structK.apply_apply]

/-- Inner product of directional moment gradients: `⟪∇ ⟨a, μ⟩ x, ∇ ⟨b, μ⟩ x⟫ = ⟪a, b⟫ * ‖X x‖ ^ 2`.
-/
theorem inner_mgradient_inner_dir (hH : H.IsHyperhermitian)
    (a b : EuclideanSpace ℝ (Fin 3)) (x : M) :
    ⟪Manifold.mgradient I (fun y ↦ ⟪a, μ y⟫) x, Manifold.mgradient I (fun y ↦ ⟪b, μ y⟫) x⟫ =
      ⟪a, b⟫ * ‖X x‖ ^ 2 := by
  rw [hμ.mgradient_inner_dir hH, hμ.mgradient_inner_dir hH, H.twistorSection_eq_twistorEndo,
    H.twistorSection_eq_twistorEndo,
    ((H.isHyperhermitian_iff_forall_atPoint).mp hH x).inner_twistorEndo_self]

/-- **Orthogonal gradient-frame identity**:
`⟪∇ (μ · r) x, ∇ (μ · s) x⟫ = (if r = s then 1 else 0) * ‖X x‖ ^ 2`. -/
theorem inner_mgradient_coord (hH : H.IsHyperhermitian) (r s : Fin 3) (x : M) :
    ⟪Manifold.mgradient I (fun y ↦ μ y r) x, Manifold.mgradient I (fun y ↦ μ y s) x⟫ =
      (if r = s then 1 else 0) * ‖X x‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hcoord (k : Fin 3) : (fun y : M ↦ μ y k) = fun y ↦ ⟪b k, μ y⟫ :=
    funext fun y ↦ by rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]
  rw [hcoord r, hcoord s, hμ.inner_mgradient_inner_dir hH, orthonormal_iff_ite.mp b.orthonormal]

/-- Explicit adjoint formula `(dμ_x)† w = J_{w, x} X_x` on a hyperhermitian manifold. -/
theorem adjoint_mfderiv_apply (hH : H.IsHyperhermitian) (x : M)
    (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (μ x)) :
    ContinuousLinearMap.adjoint (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x) w =
      H.twistorSection (NormedSpace.fromTangentSpace (μ x) w) x (X x) := by
  set a : EuclideanSpace ℝ (Fin 3) := NormedSpace.fromTangentSpace (μ x) w
  have hu : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) (innerSL ℝ a) (μ x) :=
    ((innerSL ℝ a).contMDiff (n := ∞)).mdifferentiableAt (by simp)
  have hgrad : Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (innerSL ℝ a) (μ x) = w := by
    refine (Manifold.eq_mgradient_iff.mpr fun z ↦ ?_).symm
    rw [Manifold.inner_tangentSpace_vectorSpace, mvfderiv_eq_fderiv,
      ContinuousLinearMap.comp_apply, (innerSL ℝ a).fderiv, innerSL_apply_apply]; rfl
  have hmc := mgradient_comp_eq_mfderiv_adjoint hu (hμ.mdifferentiableAt x)
  rw [hgrad] at hmc; exact hmc.symm.trans (hμ.mgradient_inner_dir hH a x)

/-- **Horizontal weak conformality of circle moment maps**: on any hyperhermitian manifold, `μ` is
horizontally weakly conformal with dilation `x ↦ ‖X x‖`. -/
theorem isHorizontallyWeaklyConformalWith (hH : H.IsHyperhermitian) :
    IsHorizontallyWeaklyConformalWith I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ (fun x ↦ ‖X x‖) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  refine isHorizontallyWeaklyConformalWith_iff.mpr fun x ↦
    isHorizontallyWeaklyConformalAtWith_iff.mpr ⟨hμ.mdifferentiableAt x, ?_⟩
  let eT : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (μ x) :=
    { (NormedSpace.fromTangentSpace (μ x)).symm.toLinearEquiv with
      norm_map' := fun u ↦ norm_tangentSpace_vectorSpace.trans
        (congrArg norm ((NormedSpace.fromTangentSpace (μ x)).apply_symm_apply u)) }
  let bT := b.map eT
  rw [ContinuousLinearMap.isHorizontallyWeaklyConformalWith_iff_orthonormalBasis_adjoint bT
    (norm_nonneg (X x))]
  have hadj (r : Fin 3) : ContinuousLinearMap.adjoint
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x) (bT r) =
      Manifold.mgradient I (fun y ↦ μ y r) x := by
    have hbt : NormedSpace.fromTangentSpace (μ x) (bT r) = b r :=
      (NormedSpace.fromTangentSpace (μ x)).apply_symm_apply (b r)
    have hcoord : (fun y : M ↦ μ y r) = fun y ↦ ⟪b r, μ y⟫ :=
      funext fun y ↦ by rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]
    rw [hμ.adjoint_mfderiv_apply hH x (bT r), hbt, hcoord, hμ.mgradient_inner_dir hH]
  refine ⟨fun r ↦ ?_, fun r s hrs ↦ ?_⟩
  · rw [hadj r]; have hsq := hμ.inner_mgradient_coord hH r r x
    simp only [↓reduceIte, one_mul, real_inner_self_eq_norm_sq] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · dsimp only; rw [hadj r, hadj s, hμ.inner_mgradient_coord hH r s x,
      ite_eq_right_iff.mpr fun h ↦ (hrs h).elim, zero_mul]

/-- At any point `x : M` where `X x ≠ 0`, `mfderiv μ x` is horizontally conformal with `‖X x‖`. -/
theorem isHorizontallyConformalWith_mfderiv_of_ne_zero (hH : H.IsHyperhermitian) {x : M}
    (hx : X x ≠ 0) :
    (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x).IsHorizontallyConformalWith ‖X x‖ :=
  ContinuousLinearMap.isHorizontallyConformalWith_iff.mpr
    ⟨(hμ.isHorizontallyWeaklyConformalWith hH).isHorizontallyWeaklyConformalWith_mfderiv x,
      norm_pos_iff.mpr hx⟩

/-- When `X` is nowhere vanishing, `μ` is horizontally conformal with dilation `x ↦ ‖X x‖`. -/
theorem isHorizontallyConformalWith_of_ne_zero (hH : H.IsHyperhermitian) (hX0 : ∀ x : M, X x ≠ 0) :
    IsHorizontallyConformalWith I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ (fun x ↦ ‖X x‖) :=
  isHorizontallyConformalWith_iff.mpr
    ⟨hμ.contMDiff, hμ.isHorizontallyWeaklyConformalWith hH, fun x ↦ norm_pos_iff.mpr (hX0 x)⟩
end IsCircleMomentMap

namespace IsHyperkahler
variable {H : SmoothHypercomplexStructure I M} (hHK : H.IsHyperkahler)
  {X : Π x : M, TangentSpace I x} {μ : M → EuclideanSpace ℝ (Fin 3)}
include hHK

/-- Hyperkähler specialization of `IsCircleMomentMap.mgradient_coord_zero`. -/
theorem mgradient_coord_zero (hμ : H.IsCircleMomentMap X μ) (x : M) :
    Manifold.mgradient I (fun y ↦ μ y 0) x = H.structI x (X x) :=
  hμ.mgradient_coord_zero hHK.isHyperhermitian x

/-- Hyperkähler specialization of `IsCircleMomentMap.mgradient_coord_one`. -/
theorem mgradient_coord_one (hμ : H.IsCircleMomentMap X μ) (x : M) :
    Manifold.mgradient I (fun y ↦ μ y 1) x = H.structJ x (X x) :=
  hμ.mgradient_coord_one hHK.isHyperhermitian x

/-- Hyperkähler specialization of `IsCircleMomentMap.mgradient_coord_two`. -/
theorem mgradient_coord_two (hμ : H.IsCircleMomentMap X μ) (x : M) :
    Manifold.mgradient I (fun y ↦ μ y 2) x = H.structK x (X x) :=
  hμ.mgradient_coord_two hHK.isHyperhermitian x

/-- Hyperkähler specialization of `IsCircleMomentMap.mgradient_inner_dir`. -/
theorem mgradient_inner_dir (hμ : H.IsCircleMomentMap X μ) (a : EuclideanSpace ℝ (Fin 3)) (x : M) :
    Manifold.mgradient I (fun y ↦ ⟪a, μ y⟫) x = H.twistorSection a x (X x) :=
  hμ.mgradient_inner_dir hHK.isHyperhermitian a x

/-- Hyperkähler specialization of `IsCircleMomentMap.inner_mgradient_coord`. -/
theorem inner_mgradient_coord (hμ : H.IsCircleMomentMap X μ) (r s : Fin 3) (x : M) :
    ⟪Manifold.mgradient I (fun y ↦ μ y r) x, Manifold.mgradient I (fun y ↦ μ y s) x⟫ =
      (if r = s then 1 else 0) * ‖X x‖ ^ 2 := hμ.inner_mgradient_coord hHK.isHyperhermitian r s x

/-- Hyperkähler specialization of `IsCircleMomentMap.isHorizontallyWeaklyConformalWith`. -/
theorem isHorizontallyWeaklyConformalWith (hμ : H.IsCircleMomentMap X μ) :
    IsHorizontallyWeaklyConformalWith I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ (fun x ↦ ‖X x‖) :=
  hμ.isHorizontallyWeaklyConformalWith hHK.isHyperhermitian

/-- Hyperkähler specialization of `IsCircleMomentMap.isHorizontallyConformalWith_of_ne_zero`. -/
theorem isHorizontallyConformalWith_of_ne_zero (hμ : H.IsCircleMomentMap X μ)
    (hX0 : ∀ x : M, X x ≠ 0) :
    IsHorizontallyConformalWith I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ (fun x ↦ ‖X x‖) :=
  hμ.isHorizontallyConformalWith_of_ne_zero hHK.isHyperhermitian hX0
end IsHyperkahler

/-! ### 5. Levi-Civita commutation and harmonicity of hyperkähler moment maps -/
private lemma leviCivita_apply_of_isKahlerStructure
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsKahlerStructure)
    {X : Π x : M, TangentSpace I x} {x : M} (hXd : MDiffAt (T% X) x) (v : TangentSpace I x) :
    leviCivitaConnection I M (fun y ↦ J y (X y)) x v = J x (leviCivitaConnection I M X x v) := by
  let cov := leviCivitaConnection I M
  have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hpar := hJ.leviCivita_hom_eq_zero x v (X x)
  rw [cov.hom_apply cov hJm hXd v] at hpar; exact sub_eq_zero.mp hpar

private lemma mlieBracket_eq_iff_leviCivita_comm
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsKahlerStructure)
    {X Y : Π x : M, TangentSpace I x} {x : M} (hXd : MDiffAt (T% X) x) (hYd : MDiffAt (T% Y) x) :
    mlieBracket I X (fun y ↦ J y (Y y)) x = J x (mlieBracket I X Y x) ↔
      leviCivitaConnection I M X x (J x (Y x)) = J x (leviCivitaConnection I M X x (Y x)) := by
  let cov := leviCivitaConnection I M
  have htors := torsion_leviCivitaConnection_eq_zero (M := M) I
  have hbr1 := (cov.torsion_eq_zero_iff.mp htors hXd (J.mdifferentiableAt_apply hYd)).symm
  have hbr2 := (cov.torsion_eq_zero_iff.mp htors hXd hYd).symm
  have hJcov := leviCivita_apply_of_isKahlerStructure hJ hYd (X x)
  have hmap_sub (a b : TangentSpace I x) : J x (a - b) = J x a - J x b :=
    (J.toEndomorphism x).map_sub a b
  rw [hbr1, hbr2, hJcov, hmap_sub, sub_eq_add_neg, sub_eq_add_neg, add_left_cancel_iff, neg_inj]

/-- Covariant derivative of the directional moment gradient: `∇_v (∇ ⟨a, μ⟩) = J_{a, x} (∇_v X)`. -/
theorem IsCircleMomentMap.leviCivita_mgradient_inner_dir {H : SmoothHypercomplexStructure I M}
    {X : Π x : M, TangentSpace I x} {μ : M → EuclideanSpace ℝ (Fin 3)}
    (hμ : H.IsCircleMomentMap X μ) (hHK : H.IsHyperkahler) (hX : H.IsTriholomorphic X)
    (a : EuclideanSpace ℝ (Fin 3)) (x : M) (v : TangentSpace I x) :
    leviCivitaConnection I M (Manifold.mgradient I (fun y ↦ ⟪a, μ y⟫)) x v =
      H.twistorSection a x (leviCivitaConnection I M X x v) := by
  let cov := leviCivitaConnection I M
  have hXc := hX.contMDiff; have hXd : MDiffAt (T% X) x := (hXc x).mdifferentiableAt (by simp)
  have hterm (c : ℝ) (J : SmoothAlmostComplexStructure I M) (hJ : J.IsKahlerStructure) :
      MDiffAt (T% (c • fun y ↦ J y (X y))) x ∧
        cov (c • fun y ↦ J y (X y)) x v = c • J x (cov X x v) := by
    have hJc := J.contMDiff_apply hXc; have hJd := (hJc x).mdifferentiableAt (by simp)
    have hl := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L v)
      (cov.isCovariantDerivativeOnUniv.leibniz hJd (mdifferentiableAt_const (c := c)))
    have hfun : (c • fun y ↦ J y (X y)) = (fun _ : M ↦ c) • fun y ↦ J y (X y) := rfl
    refine ⟨(hJc.const_smul_section (a := c) x).mdifferentiableAt (by simp), ?_⟩
    rw [hfun, ← leviCivita_apply_of_isKahlerStructure hJ hXd v]; simpa [mvfderiv_const] using hl
  obtain ⟨ha0, he0⟩ := hterm (a 0) H.structI hHK.1
  obtain ⟨ha1, he1⟩ := hterm (a 1) H.structJ hHK.2.1
  obtain ⟨ha2, he2⟩ := hterm (a 2) H.structK hHK.2.2
  have hgrad : Manifold.mgradient I (fun y ↦ ⟪a, μ y⟫) = a 0 • (fun y ↦ H.structI y (X y)) +
      a 1 • (fun y ↦ H.structJ y (X y)) + a 2 • (fun y ↦ H.structK y (X y)) :=
    funext fun y ↦ hμ.mgradient_inner_dir hHK.isHyperhermitian a y
  have hadd1 := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L v)
    (cov.isCovariantDerivativeOnUniv.add (mdifferentiableAt_add_section ha0 ha1) ha2)
  have hadd2 := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L v)
    (cov.isCovariantDerivativeOnUniv.add ha0 ha1)
  simp only [add_apply] at hadd1 hadd2
  rw [hgrad, hadd1, hadd2, he0, he1, he2, twistorSection_apply]

/-- **Directional Laplace--Beltrami trace identity**:
`Δ_M (y ↦ ⟪a, μ y⟫)(x) = trace (J_{a, x} ∘ ∇_• X)`. -/
theorem IsCircleMomentMap.laplaceBeltrami_inner_dir_eq_trace {H : SmoothHypercomplexStructure I M}
    {X : Π x : M, TangentSpace I x} {μ : M → EuclideanSpace ℝ (Fin 3)}
    (hμ : H.IsCircleMomentMap X μ) (hHK : H.IsHyperkahler) (hX : H.IsTriholomorphic X)
    (a : EuclideanSpace ℝ (Fin 3)) (x : M) :
    Manifold.laplaceBeltrami I (fun y ↦ ⟪a, μ y⟫) x = LinearMap.trace ℝ (TangentSpace I x)
      ((H.atPoint x).twistorEndo a ∘ₗ (leviCivitaConnection I M X x).toLinearMap) := by
  rw [Manifold.laplaceBeltrami_def, Manifold.divergence_def]
  refine congrArg (LinearMap.trace ℝ (TangentSpace I x)) (LinearMap.ext fun v ↦ ?_)
  change leviCivitaConnection I M (Manifold.mgradient I (fun y ↦ ⟪a, μ y⟫)) x v =
    (H.atPoint x).twistorEndo a (leviCivitaConnection I M X x v)
  rw [hμ.leviCivita_mgradient_inner_dir hHK hX a x v, H.twistorSection_eq_twistorEndo]

section CovariantAndHarmonic
variable [T2Space M]

namespace IsTriholomorphic
variable {H : SmoothHypercomplexStructure I M} {X : Π x : M, TangentSpace I x}
  (hX : H.IsTriholomorphic X)
include hX

/-- On a `T2Space` hyperkähler manifold, `∇_{I_x v} X = I_x (∇_v X)`. -/
theorem leviCivita_comm_structI (hHK : H.IsHyperkahler) (x : M) (v : TangentSpace I x) :
    leviCivitaConnection I M X x (H.structI x v) = H.structI x (leviCivitaConnection I M X x v) :=
  let ⟨_, hYc, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  hYv ▸ (mlieBracket_eq_iff_leviCivita_comm hHK.1 ((hX.contMDiff x).mdifferentiableAt (by simp))
    ((hYc x).mdifferentiableAt (by simp))).mp (hX.mlieBracket_structI hYc x)

/-- On a `T2Space` hyperkähler manifold, `∇_{J_x v} X = J_x (∇_v X)`. -/
theorem leviCivita_comm_structJ (hHK : H.IsHyperkahler) (x : M) (v : TangentSpace I x) :
    leviCivitaConnection I M X x (H.structJ x v) = H.structJ x (leviCivitaConnection I M X x v) :=
  let ⟨_, hYc, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  hYv ▸ (mlieBracket_eq_iff_leviCivita_comm hHK.2.1 ((hX.contMDiff x).mdifferentiableAt (by simp))
    ((hYc x).mdifferentiableAt (by simp))).mp (hX.mlieBracket_structJ hYc x)

/-- On a `T2Space` hyperkähler manifold, `∇_{K_x v} X = K_x (∇_v X)`. -/
theorem leviCivita_comm_structK (hHK : H.IsHyperkahler) (x : M) (v : TangentSpace I x) :
    leviCivitaConnection I M X x (H.structK x v) = H.structK x (leviCivitaConnection I M X x v) :=
  let ⟨_, hYc, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  hYv ▸ (mlieBracket_eq_iff_leviCivita_comm hHK.2.2 ((hX.contMDiff x).mdifferentiableAt (by simp))
    ((hYc x).mdifferentiableAt (by simp))).mp (hX.mlieBracket_structK hYc x)

/-- On a `T2Space` hyperkähler manifold, `∇_{J_{a, x} v} X = J_{a, x} (∇_v X)`. -/
theorem leviCivita_comm_twistorSection (hHK : H.IsHyperkahler) (a : EuclideanSpace ℝ (Fin 3))
    (x : M) (v : TangentSpace I x) : leviCivitaConnection I M X x (H.twistorSection a x v) =
      H.twistorSection a x (leviCivitaConnection I M X x v) := by
  simp only [twistorSection_apply, map_add, map_smul, hX.leviCivita_comm_structI hHK x v,
    hX.leviCivita_comm_structJ hHK x v, hX.leviCivita_comm_structK hHK x v]
end IsTriholomorphic

/-- **Levi-Civita characterization of tri-holomorphic fields**: on a `T2Space` hyperkähler manifold,
`X` is tri-holomorphic iff `X` is smooth and `v ↦ ∇_v X` commutes with `I_x` and `J_x`. -/
theorem IsHyperkahler.isTriholomorphic_iff_leviCivita_comm {H : SmoothHypercomplexStructure I M}
    (hHK : H.IsHyperkahler) {X : Π x : M, TangentSpace I x} :
    H.IsTriholomorphic X ↔ CMDiff ∞ (T% X) ∧ (∀ (x : M) (v : TangentSpace I x),
      leviCivitaConnection I M X x (H.structI x v) =
        H.structI x (leviCivitaConnection I M X x v) ∧
      leviCivitaConnection I M X x (H.structJ x v) =
        H.structJ x (leviCivitaConnection I M X x v)) :=
  ⟨fun hX ↦ ⟨hX.contMDiff, fun x v ↦
      ⟨hX.leviCivita_comm_structI hHK x v, hX.leviCivita_comm_structJ hHK x v⟩⟩,
    fun ⟨hXc, hc⟩ ↦ isTriholomorphic_of_structI_structJ hXc
      (fun _ hYc x ↦ (mlieBracket_eq_iff_leviCivita_comm hHK.1
        ((hXc x).mdifferentiableAt (by simp)) ((hYc x).mdifferentiableAt (by simp))).mpr
        (hc x _).1)
      (fun _ hYc x ↦ (mlieBracket_eq_iff_leviCivita_comm hHK.2.1
        ((hXc x).mdifferentiableAt (by simp)) ((hYc x).mdifferentiableAt (by simp))).mpr
        (hc x _).2)⟩

namespace IsTriholomorphicKilling
variable {H : SmoothHypercomplexStructure I M} {X : Π x : M, TangentSpace I x}
  (hXK : H.IsTriholomorphicKilling X)
include hXK

/-- Specialization of `IsTriholomorphic.leviCivita_comm_structI` to `IsTriholomorphicKilling`. -/
theorem leviCivita_comm_structI (hHK : H.IsHyperkahler) (x : M) (v : TangentSpace I x) :
    leviCivitaConnection I M X x (H.structI x v) = H.structI x (leviCivitaConnection I M X x v) :=
  hXK.isTriholomorphic.leviCivita_comm_structI hHK x v

/-- Specialization of `IsTriholomorphic.leviCivita_comm_structJ` to `IsTriholomorphicKilling`. -/
theorem leviCivita_comm_structJ (hHK : H.IsHyperkahler) (x : M) (v : TangentSpace I x) :
    leviCivitaConnection I M X x (H.structJ x v) = H.structJ x (leviCivitaConnection I M X x v) :=
  hXK.isTriholomorphic.leviCivita_comm_structJ hHK x v

/-- Specialization of `IsTriholomorphic.leviCivita_comm_structK` to `IsTriholomorphicKilling`. -/
theorem leviCivita_comm_structK (hHK : H.IsHyperkahler) (x : M) (v : TangentSpace I x) :
    leviCivitaConnection I M X x (H.structK x v) = H.structK x (leviCivitaConnection I M X x v) :=
  hXK.isTriholomorphic.leviCivita_comm_structK hHK x v

/-- Specialization of `IsTriholomorphic.leviCivita_comm_twistorSection` to Killing fields. -/
theorem leviCivita_comm_twistorSection (hHK : H.IsHyperkahler) (a : EuclideanSpace ℝ (Fin 3))
    (x : M) (v : TangentSpace I x) : leviCivitaConnection I M X x (H.twistorSection a x v) =
      H.twistorSection a x (leviCivitaConnection I M X x v) :=
  hXK.isTriholomorphic.leviCivita_comm_twistorSection hHK a x v
end IsTriholomorphicKilling

namespace IsCircleMomentMap
variable {H : SmoothHypercomplexStructure I M} {X : Π x : M, TangentSpace I x}
  {μ : M → EuclideanSpace ℝ (Fin 3)} (hμ : H.IsCircleMomentMap X μ)
include hμ

/-- **Directional harmonicity of hyperkähler moment maps**: `Δ_M (y ↦ ⟪a, μ y⟫)(x) = 0`. -/
theorem laplaceBeltrami_inner_dir_eq_zero (hHK : H.IsHyperkahler) (hX : H.IsTriholomorphic X)
    (a : EuclideanSpace ℝ (Fin 3)) (x : M) :
    Manifold.laplaceBeltrami I (fun y ↦ ⟪a, μ y⟫) x = 0 := by
  rw [hμ.laplaceBeltrami_inner_dir_eq_trace hHK hX a x]
  refine (H.atPoint x).trace_twistorEndo_comp_eq_zero (LinearMap.ext fun v ↦ ?_)
    (LinearMap.ext fun v ↦ ?_) a
  · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, atPoint_structI,
      SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
    exact hX.leviCivita_comm_structI hHK x v
  · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, atPoint_structJ,
      SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
    exact hX.leviCivita_comm_structJ hHK x v

/-- Every coordinate `y ↦ μ y r` (`r : Fin 3`) is harmonic (`Δ_M μ_r = 0`). -/
theorem laplaceBeltrami_coord_eq_zero (hHK : H.IsHyperkahler) (hX : H.IsTriholomorphic X)
    (r : Fin 3) (x : M) : Manifold.laplaceBeltrami I (fun y ↦ μ y r) x = 0 := by
  have hcoord : (fun y : M ↦ μ y r) = fun y ↦ ⟪EuclideanSpace.basisFun (Fin 3) ℝ r, μ y⟫ :=
    funext fun y ↦ by rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]
  rw [hcoord]
  exact hμ.laplaceBeltrami_inner_dir_eq_zero hHK hX (EuclideanSpace.basisFun (Fin 3) ℝ r) x

/-- **Harmonicity of hyperkähler moment maps**: every circle moment map `μ` of a tri-holomorphic
vector field `X` on a `T2Space` hyperkähler manifold is a harmonic map (`τ(μ) = 0`). -/
theorem isHarmonicMap (hHK : H.IsHyperkahler) (hX : H.IsTriholomorphic X) :
    Manifold.IsHarmonicMap I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [Manifold.isHarmonicMap_vectorSpace_iff b]
  refine ⟨hμ.contMDiff.of_le (by simp), fun x r ↦ ?_⟩
  have hcoord : (fun y : M ↦ ⟪μ y, b r⟫) = fun y ↦ μ y r :=
    funext fun y ↦ EuclideanSpace.inner_basisFun_real (Fin 3) (μ y) r
  rw [hcoord]; exact hμ.laplaceBeltrami_coord_eq_zero hHK hX r x

/-- On a `T2Space` hyperkähler manifold, any tri-holomorphic vector field admitting a circle moment
map is automatically a Killing vector field. -/
theorem isKillingField_of_isTriholomorphic (hHK : H.IsHyperkahler) (hX : H.IsTriholomorphic X) :
    Manifold.IsKillingField I X := by
  rw [(isMetricCompatible_leviCivitaConnection (M := M) I).isKillingField_iff_inner_self
    (torsion_leviCivitaConnection_eq_zero (M := M) I)]
  refine ⟨hX.contMDiff, fun x u ↦ ?_⟩
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  have hf : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ⟪e0, μ y⟫) x :=
    (hμ.contMDiff_inner_dir e0 x).of_le (by simp)
  have hsymm := Manifold.hessian_symm x hf u (H.structI x u)
  rw [I.hessian_eq_inner_leviCivitaConnection_mgradient,
    I.hessian_eq_inner_leviCivitaConnection_mgradient,
    hμ.leviCivita_mgradient_inner_dir hHK hX e0 x u,
    hμ.leviCivita_mgradient_inner_dir hHK hX e0 x (H.structI x u)] at hsymm
  have he0 (w : TangentSpace I x) : H.twistorSection e0 x w = H.structI x w := by
    simp [e0, twistorSection_apply]
  rw [he0, he0, hX.leviCivita_comm_structI hHK x u, H.structI.apply_apply, inner_neg_left,
    hHK.1.1.inner_apply] at hsymm
  linarith
end IsCircleMomentMap
end CovariantAndHarmonic
end MomentMapDefs
end SmoothHypercomplexStructure

/-! ### 6. Domain-authentic `[Nontrivial]` witnesses on `ℍ` -/
section QuaternionicWitnesses

private lemma leviCivita_quat_eq (V : Π q : ℍ, TangentSpace 𝓘(ℝ, ℍ) q) {q : ℍ}
    (hV : DifferentiableAt ℝ (V : ℍ → ℍ) q) (u : TangentSpace 𝓘(ℝ, ℍ) q) :
    NormedSpace.fromTangentSpace q (leviCivitaConnection 𝓘(ℝ, ℍ) ℍ V q u) =
      fderiv ℝ (V : ℍ → ℍ) q (NormedSpace.fromTangentSpace q u) := by
  have h := Manifold.leviCivitaConnection_eq_fderiv_model_space (F := ℍ) (V := V) (x := q) hV
    (NormedSpace.fromTangentSpace q u)
  have hu : (tangentSpaceCastModel 𝓘(ℝ, ℍ) q).symm (NormedSpace.fromTangentSpace q u) = u :=
    (tangentSpaceCastModel 𝓘(ℝ, ℍ) q).symm_apply_apply u
  rw [hu] at h; exact h

/-- Constant unit translation vector field `X(q) = 1` on `ℍ`. -/
@[expose] def quatUnitField : Π q : ℍ, TangentSpace 𝓘(ℝ, ℍ) q :=
  fun q ↦ (NormedSpace.fromTangentSpace q).symm 1

theorem quatUnitField_def (q : ℍ) :
    quatUnitField q = (NormedSpace.fromTangentSpace q).symm 1 := rfl

@[simp, grind =] theorem fromTangentSpace_quatUnitField (q : ℍ) :
    NormedSpace.fromTangentSpace q (quatUnitField q) = 1 :=
  (NormedSpace.fromTangentSpace q).apply_symm_apply 1

@[simp, grind =] theorem norm_quatUnitField (q : ℍ) : ‖quatUnitField q‖ = 1 := by
  rw [norm_tangentSpace_vectorSpace, fromTangentSpace_quatUnitField, norm_one]

/-- Explicit linear circle hyperkähler moment map `μ(q) = (q.imI, q.imJ, q.imK)` on `ℍ`. -/
@[expose] def quatUnitMomentMap (q : ℍ) : EuclideanSpace ℝ (Fin 3) :=
  q.imI • EuclideanSpace.single 0 (1 : ℝ) + q.imJ • EuclideanSpace.single 1 (1 : ℝ) +
    q.imK • EuclideanSpace.single 2 (1 : ℝ)

theorem quatUnitMomentMap_def (q : ℍ) : quatUnitMomentMap q =
    q.imI • EuclideanSpace.single 0 (1 : ℝ) + q.imJ • EuclideanSpace.single 1 (1 : ℝ) +
      q.imK • EuclideanSpace.single 2 (1 : ℝ) := rfl

@[simp, grind =] theorem quatUnitMomentMap_apply_zero (q : ℍ) :
    quatUnitMomentMap q 0 = q.imI := by simp [quatUnitMomentMap_def]

@[simp, grind =] theorem quatUnitMomentMap_apply_one (q : ℍ) :
    quatUnitMomentMap q 1 = q.imJ := by simp [quatUnitMomentMap_def]

@[simp, grind =] theorem quatUnitMomentMap_apply_two (q : ℍ) :
    quatUnitMomentMap q 2 = q.imK := by simp [quatUnitMomentMap_def]

private lemma isTriholomorphic_quat_of_fderiv {V : Π q : ℍ, TangentSpace 𝓘(ℝ, ℍ) q}
    (hV : ContDiff ℝ ∞ (V : ℍ → ℍ))
    (hc : ∀ (Jc : AlmostComplexStructure ℍ) (q u : ℍ),
      fderiv ℝ (V : ℍ → ℍ) q (Jc u) = Jc (fderiv ℝ (V : ℍ → ℍ) q u)) :
    quatHypercomplex.constSmooth.IsTriholomorphic V := by
  have hHK := quatHypercomplex_isHyperhermitian.isHyperkahler_constSmooth
  have hcomm (Jc : AlmostComplexStructure ℍ) (q : ℍ) (v : TangentSpace 𝓘(ℝ, ℍ) q) :
      leviCivitaConnection 𝓘(ℝ, ℍ) ℍ V q (Jc.constSmooth q v) =
        Jc.constSmooth q (leviCivitaConnection 𝓘(ℝ, ℍ) ℍ V q v) := by
    have hVd := hV.differentiable (by simp) q
    apply (NormedSpace.fromTangentSpace q).injective
    rw [Jc.fromTangentSpace_constSmooth_apply, leviCivita_quat_eq V hVd,
      leviCivita_quat_eq V hVd, Jc.fromTangentSpace_constSmooth_apply, hc]
  exact hHK.isTriholomorphic_iff_leviCivita_comm.mpr ⟨contMDiff_vectorSpace_iff_contDiff.mpr hV,
    fun q v ↦ ⟨hcomm quatHypercomplex.structI q v, hcomm quatHypercomplex.structJ q v⟩⟩

/-- `quatUnitField` is tri-holomorphic with respect to `quatHypercomplex.constSmooth` on `ℍ`. -/
theorem isTriholomorphic_quatUnitField :
    quatHypercomplex.constSmooth.IsTriholomorphic quatUnitField :=
  isTriholomorphic_quat_of_fderiv contDiff_const fun Jc q u ↦ by
    rw [show fderiv ℝ (quatUnitField : ℍ → ℍ) q = 0 from fderiv_const_apply (1 : ℍ)]; simp

/-- `quatUnitField` is a Killing vector field on flat `ℍ`. -/
theorem isKillingField_quatUnitField : Manifold.IsKillingField 𝓘(ℝ, ℍ) quatUnitField := by
  rw [(isMetricCompatible_leviCivitaConnection (M := ℍ) 𝓘(ℝ, ℍ)).isKillingField_iff_inner_self
    (torsion_leviCivitaConnection_eq_zero (M := ℍ) 𝓘(ℝ, ℍ))]
  refine ⟨contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const, fun q u ↦ ?_⟩
  rw [Manifold.inner_tangentSpace_vectorSpace,
    leviCivita_quat_eq quatUnitField (differentiableAt_const (1 : ℍ)) u,
    show fderiv ℝ (quatUnitField : ℍ → ℍ) q = 0 from fderiv_const_apply (1 : ℍ),
    zero_apply, inner_zero_left]

/-- `quatUnitField` is a tri-holomorphic Killing field on `(ℍ, quatHypercomplex.constSmooth)`. -/
theorem isTriholomorphicKilling_quatUnitField :
    quatHypercomplex.constSmooth.IsTriholomorphicKilling quatUnitField :=
  ⟨isTriholomorphic_quatUnitField, isKillingField_quatUnitField⟩

private lemma mvfderiv_innerSL_eq_constSmooth_eval₂ (Jc : AlmostComplexStructure ℍ)
    (hJc : Jc.constSmooth.IsRiemannianHermitian) (q : ℍ) (v : TangentSpace 𝓘(ℝ, ℍ) q) :
    mvfderiv 𝓘(ℝ, ℍ) (innerSL ℝ (Jc 1)) q v =
      Jc.constSmooth.fundamentalTwoForm.eval₂ q (quatUnitField q) v := by
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, (innerSL ℝ (Jc 1)).fderiv,
    innerSL_apply_apply, hJc.fundamentalTwoForm_eval₂_eq, Manifold.inner_tangentSpace_vectorSpace]
  change ⟪Jc 1, NormedSpace.fromTangentSpace q v⟫ =
    ⟪NormedSpace.fromTangentSpace q (Jc.constSmooth q (quatUnitField q)),
      NormedSpace.fromTangentSpace q v⟫
  rw [Jc.fromTangentSpace_constSmooth_apply, fromTangentSpace_quatUnitField]

/-- `quatUnitMomentMap` is a circle hyperkähler moment map for `quatUnitField` on `ℍ`. -/
theorem isCircleMomentMap_quatUnitMomentMap :
    quatHypercomplex.constSmooth.IsCircleMomentMap quatUnitField quatUnitMomentMap := by
  have hH := quatHypercomplex_isHyperhermitian.isHyperkahler_constSmooth.isHyperhermitian
  have hI : (fun q : ℍ ↦ quatUnitMomentMap q 0) = innerSL ℝ (quatHypercomplex.structI 1) :=
    funext fun q ↦ by simp [Quaternion.inner_def]
  have hJ : (fun q : ℍ ↦ quatUnitMomentMap q 1) = innerSL ℝ (quatHypercomplex.structJ 1) :=
    funext fun q ↦ by simp [Quaternion.inner_def]
  have hK : (fun q : ℍ ↦ quatUnitMomentMap q 2) = innerSL ℝ (quatHypercomplex.structK 1) :=
    funext fun q ↦ by simp [Quaternion.inner_def]
  refine SmoothHypercomplexStructure.isCircleMomentMap_iff.mpr
    ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff.comp
        (contMDiff_pi_module_iff.mpr fun i ↦ by
          fin_cases i
          exacts [hI ▸ (innerSL ℝ _).contMDiff, hJ ▸ (innerSL ℝ _).contMDiff,
            hK ▸ (innerSL ℝ _).contMDiff]),
      fun q v ↦ hI ▸ mvfderiv_innerSL_eq_constSmooth_eval₂ _ hH.1 q v,
      fun q v ↦ hJ ▸ mvfderiv_innerSL_eq_constSmooth_eval₂ _ hH.2.1 q v,
      fun q v ↦ hK ▸ mvfderiv_innerSL_eq_constSmooth_eval₂ _ hH.2.2 q v⟩

/-- `quatUnitMomentMap : ℍ → EuclideanSpace ℝ (Fin 3)` is horizontally conformal with dilation `1`
and a harmonic map. -/
theorem isHorizontallyConformalWith_and_isHarmonicMap_quatUnitMomentMap :
    IsHorizontallyConformalWith 𝓘(ℝ, ℍ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) quatUnitMomentMap 1 ∧
      Manifold.IsHarmonicMap 𝓘(ℝ, ℍ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) quatUnitMomentMap := by
  have hHK := quatHypercomplex_isHyperhermitian.isHyperkahler_constSmooth
  have hne (q : ℍ) : quatUnitField q ≠ 0 := fun h0 ↦ by
    have hn := norm_quatUnitField q; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hconf := isCircleMomentMap_quatUnitMomentMap.isHorizontallyConformalWith_of_ne_zero
    hHK.isHyperhermitian hne
  rw [show (fun q : ℍ ↦ ‖quatUnitField q‖) = 1 from funext norm_quatUnitField] at hconf
  exact ⟨hconf,
    isCircleMomentMap_quatUnitMomentMap.isHarmonicMap hHK isTriholomorphic_quatUnitField⟩

/-- Euler radial vector field `X(q) = q` on `ℍ`. -/
@[expose] def quatEulerField : Π q : ℍ, TangentSpace 𝓘(ℝ, ℍ) q :=
  fun q ↦ (NormedSpace.fromTangentSpace q).symm q

theorem quatEulerField_def (q : ℍ) :
    quatEulerField q = (NormedSpace.fromTangentSpace q).symm q := rfl

@[simp, grind =] theorem fromTangentSpace_quatEulerField (q : ℍ) :
    NormedSpace.fromTangentSpace q (quatEulerField q) = q :=
  (NormedSpace.fromTangentSpace q).apply_symm_apply q

/-- The Euler radial vector field `X(q) = q` on `ℍ` is tri-holomorphic. -/
theorem isTriholomorphic_quatEulerField :
    quatHypercomplex.constSmooth.IsTriholomorphic quatEulerField :=
  isTriholomorphic_quat_of_fderiv contDiff_id fun _ q _ ↦ by
    rw [show fderiv ℝ (quatEulerField : ℍ → ℍ) q = ContinuousLinearMap.id ℝ ℍ from fderiv_fun_id]
    rfl

/-- The Euler radial vector field `X(q) = q` on `ℍ` is **not** a Killing vector field. -/
theorem not_isKillingField_quatEulerField : ¬ Manifold.IsKillingField 𝓘(ℝ, ℍ) quatEulerField := by
  intro hK
  have h0 :=
    (((isMetricCompatible_leviCivitaConnection (M := ℍ) 𝓘(ℝ, ℍ)).isKillingField_iff_inner_self
      (torsion_leviCivitaConnection_eq_zero (M := ℍ) 𝓘(ℝ, ℍ))).mp hK).2 (0 : ℍ) (quatUnitField 0)
  rw [Manifold.inner_tangentSpace_vectorSpace,
    leviCivita_quat_eq quatEulerField differentiableAt_id,
    show fderiv ℝ (quatEulerField : ℍ → ℍ) 0 = ContinuousLinearMap.id ℝ ℍ from fderiv_fun_id,
    fromTangentSpace_quatUnitField, ContinuousLinearMap.id_apply, Quaternion.inner_self] at h0
  norm_num at h0

/-- The Euler radial vector field `X(q) = q` on `ℍ` is **not** `IsTriholomorphicKilling`. -/
theorem not_isTriholomorphicKilling_quatEulerField :
    ¬ quatHypercomplex.constSmooth.IsTriholomorphicKilling quatEulerField :=
  fun h ↦ not_isKillingField_quatEulerField h.isKillingField

/-- The Euler radial vector field `X(q) = q` admits **no** circle hyperkähler moment map on `ℍ`. -/
theorem not_isCircleMomentMap_quatEulerField (μ : ℍ → EuclideanSpace ℝ (Fin 3)) :
    ¬ quatHypercomplex.constSmooth.IsCircleMomentMap quatEulerField μ :=
  fun hμ ↦ not_isKillingField_quatEulerField <| hμ.isKillingField_of_isTriholomorphic
    quatHypercomplex_isHyperhermitian.isHyperkahler_constSmooth isTriholomorphic_quatEulerField

/-- Left-multiplication rotational vector field `X(q) = i * q` on `ℍ` (Killing yet not
tri-holomorphic for left multiplication by `(i, j, k)`). -/
@[expose] def quatLeftIField : Π q : ℍ, TangentSpace 𝓘(ℝ, ℍ) q :=
  fun q ↦ (NormedSpace.fromTangentSpace q).symm ((⟨0, 1, 0, 0⟩ : ℍ) * q)

theorem quatLeftIField_def (q : ℍ) :
    quatLeftIField q = (NormedSpace.fromTangentSpace q).symm ((⟨0, 1, 0, 0⟩ : ℍ) * q) := rfl

@[simp, grind =] theorem fromTangentSpace_quatLeftIField (q : ℍ) :
    NormedSpace.fromTangentSpace q (quatLeftIField q) = (⟨0, 1, 0, 0⟩ : ℍ) * q :=
  (NormedSpace.fromTangentSpace q).apply_symm_apply _

/-- `quatLeftIField` (`X(q) = i * q`) is Killing on `ℍ`, yet fails `IsTriholomorphic`. -/
theorem isKillingField_and_not_isTriholomorphic_quatLeftIField :
    Manifold.IsKillingField 𝓘(ℝ, ℍ) quatLeftIField ∧
      ¬ quatHypercomplex.constSmooth.IsTriholomorphic quatLeftIField := by
  let Li : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap quatHypercomplex.structI.toLinearMap
  have hLi_eq : (quatLeftIField : ℍ → ℍ) = Li := rfl
  refine ⟨?_, fun hTri ↦ ?_⟩
  · rw [(isMetricCompatible_leviCivitaConnection (M := ℍ) 𝓘(ℝ, ℍ)).isKillingField_iff_inner_self
      (torsion_leviCivitaConnection_eq_zero (M := ℍ) 𝓘(ℝ, ℍ))]
    refine ⟨contMDiff_vectorSpace_iff_contDiff.mpr Li.contDiff, fun q u ↦ ?_⟩
    rw [Manifold.inner_tangentSpace_vectorSpace,
      leviCivita_quat_eq quatLeftIField (hLi_eq ▸ Li.differentiableAt),
      show fderiv ℝ (quatLeftIField : ℍ → ℍ) q = Li from hLi_eq ▸ Li.fderiv]
    exact quatHypercomplex_isHyperhermitian.inner_structI_self (NormedSpace.fromTangentSpace q u)
  · have hHK := quatHypercomplex_isHyperhermitian.isHyperkahler_constSmooth
    have hc := congrArg (NormedSpace.fromTangentSpace (0 : ℍ))
      (hTri.leviCivita_comm_structJ hHK 0 (quatUnitField 0))
    change NormedSpace.fromTangentSpace (0 : ℍ)
        (leviCivitaConnection 𝓘(ℝ, ℍ) ℍ quatLeftIField 0
          (quatHypercomplex.structJ.constSmooth 0 (quatUnitField 0))) =
      NormedSpace.fromTangentSpace (0 : ℍ)
        (quatHypercomplex.structJ.constSmooth 0
          (leviCivitaConnection 𝓘(ℝ, ℍ) ℍ quatLeftIField 0 (quatUnitField 0))) at hc
    rw [quatHypercomplex.structJ.fromTangentSpace_constSmooth_apply,
      leviCivita_quat_eq quatLeftIField (hLi_eq ▸ Li.differentiableAt),
      leviCivita_quat_eq quatLeftIField (hLi_eq ▸ Li.differentiableAt),
      show fderiv ℝ (quatLeftIField : ℍ → ℍ) 0 = Li from hLi_eq ▸ Li.fderiv,
      quatHypercomplex.structJ.fromTangentSpace_constSmooth_apply, fromTangentSpace_quatUnitField]
      at hc
    have hre := congrArg QuaternionAlgebra.imK hc
    simp only [Li, LinearMap.coe_toContinuousLinearMap', quatHypercomplex_structI_apply,
      quatHypercomplex_structJ_apply, QuaternionAlgebra.imK_mul] at hre
    norm_num at hre
end QuaternionicWitnesses
end TauCeti
end
