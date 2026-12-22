/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.Automorphism
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Kahler
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.FugledeIshihara
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Conformal Kähler Four-Manifolds, Yamabe Green Sign, and Derdziński Killing Potentials

Linear endomorphism-invariant bilinear forms and their skew-symmetrization criterion under
anti-involutive endomorphisms (`J₀² = -id`), Derdziński's rotated gradients `K_f = J(∇^g f)` and
Killing potentials on smooth Riemannian and Kähler manifolds, automatic real-holomorphicity of
Killing-potential vector fields on Kähler manifolds, non-vacuous positive and negative model
potentials on `ℂ`, and the four-dimensional conformal scalar curvature identity and integrated
Green positivity criterion.

## Main declarations

* `LinearMap.BilinForm.IsEndInvariant`, `LinearMap.BilinForm.endInvariantSubmodule`, and
  `LinearMap.BilinForm.IsSymm.isEndInvariant_iff_add_apply_eq_zero`: endomorphism-invariant
  bilinear forms `∀ u v, B (J₀ u) (J₀ v) = B u v`, their submodule structure, and the
  skew-symmetrization equivalence `B.IsEndInvariant J₀ ↔ ∀ u v, B u (J₀ v) + B v (J₀ u) = 0`
  for symmetric bilinear forms under `∀ u, J₀ (J₀ u) = -u`.
* `TauCeti.SmoothAlmostComplexStructure.rotatedGradient`,
  `TauCeti.SmoothAlmostComplexStructure.IsKillingPotential`, and
  `TauCeti.SmoothAlmostComplexStructure.killingPotentials`: Derdziński's rotated gradient smooth
  vector field `K_f = J(∇^g f)`, the Killing-potential predicate `IsKillingField I K_f`, and the
  submodule of Killing potentials.
* `TauCeti.SmoothAlmostComplexStructure.leviCivitaConnection_rotatedGradient`,
  `TauCeti.SmoothAlmostComplexStructure.isKillingPotential_iff_hessian_eq`,
  `IsKillingPotential.leviCivitaConnection_rotatedGradient_apply`, and
  `IsKillingPotential.isRealHolomorphicField_rotatedGradient`: Derdziński's Hessian--Killing
  equivalence on Kähler manifolds (`K_f` is Killing iff `Hess_g f` is `J`-invariant) and
  automatic `J`-linearity of `∇ K_f` and real-holomorphicity `[K_f, J Y] = J [K_f, Y]`.
* `TauCeti.SmoothAlmostComplexStructure.isKillingPotential_complexNormSqMap` and
  `TauCeti.SmoothAlmostComplexStructure.not_isKillingPotential_complexReSqMap`: positive and
  negative smooth potential witnesses `z ↦ ‖z‖ ^ 2` and `z ↦ z.re ^ 2` on flat Kähler `ℂ`.
* `MeasureTheory.fourDim_conformal_scalar_identity` and
  `MeasureTheory.pos_of_fourDim_conformal_scalar_green`: the four-dimensional conformal scalar
  algebraic identity `s_h * f ^ 4 + 3 * (-2 * f * ℓ_f + 2 * q_f) = 6 * q_f + s_g * f ^ 2` from
  `s_h * f ^ 3 = 6 * ℓ_f + s_g * f` and strict positivity `0 < c` under integrated Green
  annihilation on any positive measure space.
-/

public section
noncomputable section

open Bundle ContMDiffSection CovariantDerivative MeasureTheory VectorField
open LinearMap (BilinForm)
open scoped ContDiff Manifold RealInnerProductSpace TauCeti.ComplexManifold

/-! ### 1. Endomorphism-invariant bilinear forms and linear skew-symmetrization -/

namespace LinearMap.BilinForm

section CommSemiring

variable {R T : Type*} [CommSemiring R] [AddCommMonoid T] [Module R T]

/-- A bilinear form `B : BilinForm R T` is **invariant** under a linear endomorphism
`J₀ : T →ₗ[R] T` if `B (J₀ u) (J₀ v) = B u v` for all `u, v : T`. -/
@[expose] def IsEndInvariant (B : BilinForm R T) (J₀ : T →ₗ[R] T) : Prop :=
  ∀ u v : T, B (J₀ u) (J₀ v) = B u v

/-- Definitional unfolding of `LinearMap.BilinForm.IsEndInvariant`. -/
theorem isEndInvariant_def (B : BilinForm R T) (J₀ : T →ₗ[R] T) :
    B.IsEndInvariant J₀ = ∀ u v : T, B (J₀ u) (J₀ v) = B u v := rfl

/-- Pointwise characterization of `LinearMap.BilinForm.IsEndInvariant`. -/
@[simp, grind =]
theorem isEndInvariant_iff {B : BilinForm R T} {J₀ : T →ₗ[R] T} :
    B.IsEndInvariant J₀ ↔ ∀ u v : T, B (J₀ u) (J₀ v) = B u v := Iff.rfl

/-- Pointwise evaluation of `LinearMap.BilinForm.IsEndInvariant`. -/
theorem IsEndInvariant.eq {B : BilinForm R T} {J₀ : T →ₗ[R] T}
    (hB : B.IsEndInvariant J₀) (u v : T) : B (J₀ u) (J₀ v) = B u v := hB u v

/-- Every bilinear form is invariant under the identity endomorphism. -/
theorem isEndInvariant_id (B : BilinForm R T) :
    B.IsEndInvariant (LinearMap.id : T →ₗ[R] T) := fun _ _ ↦ rfl

/-- The zero bilinear form is invariant under every linear endomorphism. -/
theorem isEndInvariant_zero (J₀ : T →ₗ[R] T) :
    (0 : BilinForm R T).IsEndInvariant J₀ := fun _ _ ↦ rfl

/-- Sum closure for `LinearMap.BilinForm.IsEndInvariant`. -/
theorem IsEndInvariant.add {B₁ B₂ : BilinForm R T} {J₀ : T →ₗ[R] T}
    (h₁ : B₁.IsEndInvariant J₀) (h₂ : B₂.IsEndInvariant J₀) :
    (B₁ + B₂).IsEndInvariant J₀ := fun u v ↦ by simp [h₁.eq u v, h₂.eq u v]

/-- Scalar-multiple closure for `LinearMap.BilinForm.IsEndInvariant`. -/
theorem IsEndInvariant.smul {B : BilinForm R T} {J₀ : T →ₗ[R] T}
    (c : R) (hB : B.IsEndInvariant J₀) :
    (c • B).IsEndInvariant J₀ := fun u v ↦ by simp [hB.eq u v]

/-- Composition closure for endomorphisms preserving a bilinear form `B`. -/
theorem IsEndInvariant.comp {B : BilinForm R T} {J₀ J₁ : T →ₗ[R] T}
    (h₀ : B.IsEndInvariant J₀) (h₁ : B.IsEndInvariant J₁) :
    B.IsEndInvariant (J₀.comp J₁) := fun u v ↦ (h₀ (J₁ u) (J₁ v)).trans (h₁ u v)

/-- The `R`-submodule of bilinear forms on `T` invariant under a fixed endomorphism `J₀`. -/
@[expose] def endInvariantSubmodule (J₀ : T →ₗ[R] T) : Submodule R (BilinForm R T) where
  carrier := {B | B.IsEndInvariant J₀}
  zero_mem' := isEndInvariant_zero J₀
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ hB := hB.smul c

/-- Membership in `endInvariantSubmodule J₀` unfolds to `B.IsEndInvariant J₀`. -/
@[simp, grind =]
theorem mem_endInvariantSubmodule_iff {J₀ : T →ₗ[R] T} {B : BilinForm R T} :
    B ∈ endInvariantSubmodule J₀ ↔ B.IsEndInvariant J₀ := Iff.rfl

end CommSemiring

section CommRing

variable {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]

/-- Negation closure for `LinearMap.BilinForm.IsEndInvariant`. -/
theorem IsEndInvariant.neg {B : BilinForm R T} {J₀ : T →ₗ[R] T}
    (hB : B.IsEndInvariant J₀) : (-B).IsEndInvariant J₀ := fun u v ↦ by simp [hB.eq u v]

/-- Difference closure for `LinearMap.BilinForm.IsEndInvariant`. -/
theorem IsEndInvariant.sub {B₁ B₂ : BilinForm R T} {J₀ : T →ₗ[R] T}
    (h₁ : B₁.IsEndInvariant J₀) (h₂ : B₂.IsEndInvariant J₀) :
    (B₁ - B₂).IsEndInvariant J₀ := fun u v ↦ by simp [h₁.eq u v, h₂.eq u v]

/-- Negating the bilinear form preserves and reflects `IsEndInvariant`. -/
theorem isEndInvariant_neg_left {B : BilinForm R T} {J₀ : T →ₗ[R] T} :
    (-B).IsEndInvariant J₀ ↔ B.IsEndInvariant J₀ :=
  ⟨fun h u v ↦ neg_inj.mp (by simpa using h u v), IsEndInvariant.neg⟩

/-- Negating the endomorphism preserves and reflects `IsEndInvariant`. -/
theorem isEndInvariant_neg_right {B : BilinForm R T} {J₀ : T →ₗ[R] T} :
    B.IsEndInvariant (-J₀) ↔ B.IsEndInvariant J₀ := by simp

/-- Under `J₀ (J₀ u) = -u`, any `J₀`-invariant bilinear form makes `J₀` skew-adjoint:
`B (J₀ u) v = -B u (J₀ v)`. -/
theorem IsEndInvariant.apply_left_of_sq_eq_neg {B : BilinForm R T} {J₀ : T →ₗ[R] T}
    (hB : B.IsEndInvariant J₀) (hJ₀ : ∀ u : T, J₀ (J₀ u) = -u) (u v : T) :
    B (J₀ u) v = -B u (J₀ v) := by
  have h := hB u (J₀ v)
  rw [hJ₀ v, map_neg] at h
  rw [← h, neg_neg]

/-- **Linear skew-symmetrization lemma** (explicit symmetry hypothesis): for an anti-involutive
linear endomorphism `J₀` (`∀ u, J₀ (J₀ u) = -u`) and a symmetric bilinear form `B`,
`B` is `J₀`-invariant iff `(u, v) ↦ B u (J₀ v)` is skew-symmetric
(`B u (J₀ v) + B v (J₀ u) = 0`). -/
theorem isEndInvariant_iff_add_apply_eq_zero {B : BilinForm R T} {J₀ : T →ₗ[R] T}
    (hJ₀ : ∀ u : T, J₀ (J₀ u) = -u) (hB : ∀ u v : T, B u v = B v u) :
    B.IsEndInvariant J₀ ↔ ∀ u v : T, B u (J₀ v) + B v (J₀ u) = 0 := by
  constructor
  · intro hinv u v
    have h := hinv (J₀ u) v
    rw [hJ₀ u, map_neg, LinearMap.neg_apply, hB (J₀ u) v] at h
    rw [← h]; exact add_neg_cancel _
  · intro hskew u v
    have h := hskew (J₀ u) v
    rw [hB v (J₀ (J₀ u)), hJ₀ u, map_neg, LinearMap.neg_apply] at h
    exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])

/-- **Linear skew-symmetrization lemma** (`B.IsSymm` formulation): for an anti-involutive linear
endomorphism `J₀` (`∀ u, J₀ (J₀ u) = -u`) and a symmetric bilinear form `B`,
`B.IsEndInvariant J₀ ↔ ∀ u v, B u (J₀ v) + B v (J₀ u) = 0`. -/
theorem IsSymm.isEndInvariant_iff_add_apply_eq_zero {B : BilinForm R T} {J₀ : T →ₗ[R] T}
    (hB : B.IsSymm) (hJ₀ : ∀ u : T, J₀ (J₀ u) = -u) :
    B.IsEndInvariant J₀ ↔ ∀ u v : T, B u (J₀ v) + B v (J₀ u) = 0 :=
  BilinForm.isEndInvariant_iff_add_apply_eq_zero hJ₀ fun u v ↦ hB.eq u v

/-- Non-vacuity witness on `ℝ × ℝ`: under the standard quarter-turn endomorphism
`J₀ (x, y) = (-y, x)` (`J₀² = -id`), the Euclidean dot-product bilinear form is symmetric,
nonzero, and `J₀`-invariant, whereas `(u, v) ↦ u.1 * v.1` is symmetric and not `J₀`-invariant. -/
theorem exists_symm_isEndInvariant_and_not_isEndInvariant :
    ∃ (J₀ : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) (Bpos Bneg : BilinForm ℝ (ℝ × ℝ)),
      (∀ u, J₀ (J₀ u) = -u) ∧ Bpos.IsSymm ∧ Bpos ≠ 0 ∧ Bpos.IsEndInvariant J₀ ∧
        Bneg.IsSymm ∧ ¬ Bneg.IsEndInvariant J₀ := by
  let J₀ : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ :=
    LinearMap.prod (-LinearMap.snd ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ)
  let Bpos : BilinForm ℝ (ℝ × ℝ) :=
    LinearMap.mk₂ ℝ (fun u v : ℝ × ℝ ↦ u.1 * v.1 + u.2 * v.2)
      (fun a b c ↦ by simp; ring) (fun r a b ↦ by simp; ring)
      (fun a b c ↦ by simp; ring) (fun r a b ↦ by simp; ring)
  let Bneg : BilinForm ℝ (ℝ × ℝ) :=
    LinearMap.mk₂ ℝ (fun u v : ℝ × ℝ ↦ u.1 * v.1)
      (fun a b c ↦ by simp; ring) (fun r a b ↦ by simp; ring)
      (fun a b c ↦ by simp; ring) (fun r a b ↦ by simp; ring)
  refine ⟨J₀, Bpos, Bneg, fun ⟨x, y⟩ ↦ by ext <;> simp [J₀],
    ⟨fun u v ↦ by simp [Bpos]; ring⟩, ?_, fun u v ↦ by simp [Bpos, J₀]; ring,
    ⟨fun u v ↦ by simp [Bneg]; ring⟩, ?_⟩
  · intro h0
    have h1 : Bpos (1, 0) (1, 0) = 0 := by rw [h0]; rfl
    norm_num [Bpos] at h1
  · intro hinv
    have h1 := hinv (1, 0) (1, 0)
    norm_num [Bneg, J₀] at h1

end CommRing

end LinearMap.BilinForm

/-! ### 2. Derdziński rotated gradients and Killing potentials on Kähler manifolds -/

namespace TauCeti.SmoothAlmostComplexStructure

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The fiberwise Riemannian Hessian bilinear form `(I.hessianForm f x).toLinearMap₁₂` of a
smooth function is symmetric. -/
theorem isSymm_toLinearMap₁₂_hessianForm (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    BilinForm.IsSymm ((I.hessianForm f x).toLinearMap₁₂ : BilinForm ℝ (TangentSpace I x)) :=
  ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
      ModelWithCorners.hessianForm_apply]
    exact TauCeti.Manifold.hessian_symm x (f.contMDiff.of_le (by simp)).contMDiffAt u v⟩

/-- The Riemannian gradient `∇^g f` of a smooth real-valued function `f : C^∞(M, ℝ)` bundled as a
smooth tangent vector field `Cₛ^∞(M, TM)`. -/
@[expose] def smoothGradientSection (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  ⟨TauCeti.Manifold.mgradient I f, TauCeti.Manifold.contMDiff_mgradient f.contMDiff⟩

/-- Coercion of `smoothGradientSection f` to a function is `mgradient I f`. -/
@[simp, grind =]
theorem coe_smoothGradientSection (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ⇑(smoothGradientSection (I := I) f) = TauCeti.Manifold.mgradient I f := rfl

/-- Pointwise evaluation of `smoothGradientSection f`. -/
@[grind =]
theorem smoothGradientSection_apply (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    smoothGradientSection (I := I) f x = TauCeti.Manifold.mgradient I f x := rfl

/-- **Derdziński's rotated gradient vector field** `K_f = J(∇^g f)` of a smooth function
`f : C^∞(M, ℝ)` with respect to a smooth almost complex structure `J` on `(M, g)`. -/
@[expose] def rotatedGradient (J : SmoothAlmostComplexStructure I M)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  PaperLib.SmoothAlmostComplexStructure.applyField J (smoothGradientSection (I := I) f)

/-- Definitional unfolding of `rotatedGradient`. -/
theorem rotatedGradient_def (J : SmoothAlmostComplexStructure I M)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    J.rotatedGradient f =
      PaperLib.SmoothAlmostComplexStructure.applyField J (smoothGradientSection (I := I) f) := rfl

/-- Coercion of `J.rotatedGradient f` to a bare vector field. -/
@[simp, grind =]
theorem coe_rotatedGradient (J : SmoothAlmostComplexStructure I M)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ⇑(J.rotatedGradient f) = fun x ↦ J x (TauCeti.Manifold.mgradient I f x) :=
  PaperLib.SmoothAlmostComplexStructure.coe_applyField J (smoothGradientSection (I := I) f)

/-- Pointwise evaluation `J.rotatedGradient f x = J x (mgradient I f x)`. -/
@[grind =]
theorem rotatedGradient_apply (J : SmoothAlmostComplexStructure I M)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    J.rotatedGradient f x = J x (TauCeti.Manifold.mgradient I f x) :=
  PaperLib.SmoothAlmostComplexStructure.applyField_apply J (smoothGradientSection (I := I) f) x

/-- The rotated gradient of a constant smooth function vanishes. -/
@[simp]
theorem rotatedGradient_const (J : SmoothAlmostComplexStructure I M) (c : ℝ) :
    J.rotatedGradient (ContMDiffMap.const c) = 0 := by
  ext x
  rw [rotatedGradient_apply]
  change J.toEndomorphism x (TauCeti.Manifold.mgradient I (fun _ : M ↦ c) x) = 0
  rw [TauCeti.Manifold.mgradient_const (I := I), Pi.zero_apply, map_zero]

/-- Additivity of `J.rotatedGradient` in the potential. -/
@[simp]
theorem rotatedGradient_add (J : SmoothAlmostComplexStructure I M)
    (f g : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    J.rotatedGradient (f + g) = J.rotatedGradient f + J.rotatedGradient g := by
  ext x
  change J.rotatedGradient (f + g) x = J.rotatedGradient f x + J.rotatedGradient g x
  rw [rotatedGradient_apply, rotatedGradient_apply, rotatedGradient_apply]
  change J.toEndomorphism x (TauCeti.Manifold.mgradient I (⇑f + ⇑g) x) =
    J.toEndomorphism x (TauCeti.Manifold.mgradient I f x) +
      J.toEndomorphism x (TauCeti.Manifold.mgradient I g x)
  rw [TauCeti.Manifold.mgradient_add_apply
      (f.contMDiff.mdifferentiableAt (x := x) (by simp))
      (g.contMDiff.mdifferentiableAt (x := x) (by simp)), map_add]

/-- Real-scalar homogeneity of `J.rotatedGradient` in the potential. -/
@[simp]
theorem rotatedGradient_smul (J : SmoothAlmostComplexStructure I M)
    (c : ℝ) (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    J.rotatedGradient (c • f) = c • J.rotatedGradient f := by
  ext x
  change J.rotatedGradient (c • f) x = c • J.rotatedGradient f x
  rw [rotatedGradient_apply, rotatedGradient_apply]
  change J.toEndomorphism x (TauCeti.Manifold.mgradient I (c • ⇑f) x) =
    c • J.toEndomorphism x (TauCeti.Manifold.mgradient I f x)
  rw [TauCeti.Manifold.mgradient_smul, Pi.smul_apply, map_smul]

/-- Negating the almost complex structure negates `rotatedGradient`. -/
@[simp]
theorem rotatedGradient_neg_left (J : SmoothAlmostComplexStructure I M)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (-J).rotatedGradient f = -J.rotatedGradient f := by
  ext x
  change (-J).rotatedGradient f x = -(J.rotatedGradient f x)
  rw [rotatedGradient_apply, rotatedGradient_apply]
  change (-J).toEndomorphism x (TauCeti.Manifold.mgradient I f x) =
    -(J.toEndomorphism x (TauCeti.Manifold.mgradient I f x))
  rw [SmoothAlmostComplexStructure.neg_toEndomorphism]
  rfl

/-- On a Riemannian-Hermitian manifold, `‖K_f(x)‖ = ‖∇^g f(x)‖`. -/
theorem IsRiemannianHermitian.norm_rotatedGradient
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    ‖J.rotatedGradient f x‖ = ‖TauCeti.Manifold.mgradient I f x‖ := by
  rw [rotatedGradient_apply]
  exact hJ.norm_apply x (TauCeti.Manifold.mgradient I f x)

/-- On a Riemannian-Hermitian manifold, `K_f` is pointwise orthogonal to `∇^g f`. -/
theorem IsRiemannianHermitian.inner_rotatedGradient_mgradient
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    ⟪J.rotatedGradient f x, TauCeti.Manifold.mgradient I f x⟫ = 0 := by
  rw [rotatedGradient_apply]
  exact hJ.inner_apply_self x (TauCeti.Manifold.mgradient I f x)

/-- A smooth function `f : C^∞(M, ℝ)` is a **Killing potential** on `(M, g, J)` if its rotated
gradient vector field `K_f = J(∇^g f)` is a Killing vector field on `(M, g)`. -/
@[expose] def IsKillingPotential (J : SmoothAlmostComplexStructure I M)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) : Prop :=
  TauCeti.Manifold.IsKillingField I (J.rotatedGradient f)

/-- Definitional unfolding of `IsKillingPotential`. -/
theorem isKillingPotential_def (J : SmoothAlmostComplexStructure I M)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    J.IsKillingPotential f = TauCeti.Manifold.IsKillingField I (J.rotatedGradient f) := rfl

/-- Characterization of `J.IsKillingPotential f` via `IsKillingField`. -/
@[simp, grind =]
theorem isKillingPotential_iff (J : SmoothAlmostComplexStructure I M)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    J.IsKillingPotential f ↔ TauCeti.Manifold.IsKillingField I (J.rotatedGradient f) := Iff.rfl

/-- Every constant smooth function is a Killing potential. -/
theorem isKillingPotential_const (J : SmoothAlmostComplexStructure I M) (c : ℝ) :
    J.IsKillingPotential (ContMDiffMap.const c) := by
  rw [isKillingPotential_iff, rotatedGradient_const]
  exact TauCeti.Manifold.isKillingField_zero

/-- Sum closure of smooth Killing potentials. -/
theorem IsKillingPotential.add {J : SmoothAlmostComplexStructure I M}
    {f g : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hf : J.IsKillingPotential f) (hg : J.IsKillingPotential g) :
    J.IsKillingPotential (f + g) := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [isKillingPotential_iff, rotatedGradient_add]
  exact TauCeti.Manifold.IsKillingField.add hf hg

/-- Scalar-multiple closure of smooth Killing potentials. -/
theorem IsKillingPotential.const_smul {J : SmoothAlmostComplexStructure I M}
    {f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯} (hf : J.IsKillingPotential f) (c : ℝ) :
    J.IsKillingPotential (c • f) := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [isKillingPotential_iff, rotatedGradient_smul]
  exact TauCeti.Manifold.IsKillingField.const_smul hf c

/-- The real vector space (`Submodule ℝ`) of smooth Killing potentials on `(M, g, J)`. -/
@[expose] def killingPotentials (J : SmoothAlmostComplexStructure I M) :
    Submodule ℝ C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ where
  carrier := {f | J.IsKillingPotential f}
  zero_mem' := isKillingPotential_const J 0
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

/-- Membership in `J.killingPotentials` unfolds to `J.IsKillingPotential`. -/
@[simp, grind =]
theorem mem_killingPotentials_iff {J : SmoothAlmostComplexStructure I M}
    {f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯} :
    f ∈ J.killingPotentials ↔ J.IsKillingPotential f := Iff.rfl

/-- On a Kähler manifold (`∇ J = 0`), the Levi-Civita covariant derivative commutes with `J`
along the rotated gradient: `∇_u (J(∇^g f)) = J_x(∇_u (∇^g f))`. -/
theorem leviCivitaConnection_rotatedGradient
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsKahlerStructure)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M (J.rotatedGradient f) x u =
      J x (leviCivitaConnection I M (TauCeti.Manifold.mgradient I f) x u) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hf_grad : CMDiff ∞ (T% (TauCeti.Manifold.mgradient I f)) :=
    TauCeti.Manifold.contMDiff_mgradient (n := ∞) f.contMDiff
  have hgrad : MDiffAt (T% (TauCeti.Manifold.mgradient I f)) x :=
    hf_grad.mdifferentiableAt (by simp)
  have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hhom := (leviCivitaConnection I M).hom_apply (leviCivitaConnection I M) hJm hgrad u
  rw [hJ.leviCivita_hom_eq_zero] at hhom
  rw [← coe_rotatedGradient J f] at hhom
  change (0 : TangentSpace I x) = leviCivitaConnection I M (J.rotatedGradient f) x u -
    J x (leviCivitaConnection I M (TauCeti.Manifold.mgradient I f) x u) at hhom
  exact sub_eq_zero.mp hhom.symm

/-- Pairing the Levi-Civita derivative of `K_f = J(∇^g f)` against `v` on a Kähler manifold gives
`-Hess_g f(u, J_x v)`. -/
theorem inner_leviCivitaConnection_rotatedGradient
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsKahlerStructure)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) (u v : TangentSpace I x) :
    ⟪leviCivitaConnection I M (J.rotatedGradient f) x u, v⟫ =
      -TauCeti.Manifold.hessian I f x u (J x v) := by
  have h1 := leviCivitaConnection_rotatedGradient hJ f x u
  have h2 := hJ.isRiemannianHermitian.inner_apply_left x
    (leviCivitaConnection I M (TauCeti.Manifold.mgradient I f) x u) v
  rw [h1]
  exact h2.trans
    (congrArg Neg.neg (I.hessian_eq_inner_leviCivitaConnection_mgradient f x u (J x v)).symm)

/-- Sufficiency half of Derdziński's theorem (valid without `T2Space M`): if `Hess_g f` is
pointwise `J`-invariant on a Kähler manifold, then `f` is a Killing potential. -/
theorem isKillingPotential_of_hessian_eq
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsKahlerStructure)
    {f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hH : ∀ (x : M) (u v : TangentSpace I x),
      TauCeti.Manifold.hessian I f x (J x u) (J x v) = TauCeti.Manifold.hessian I f x u v) :
    J.IsKillingPotential f := by
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  rw [isKillingPotential_iff]
  refine ⟨(J.rotatedGradient f).contMDiff, fun Y Z hY hZ x ↦ ?_⟩
  have hLie := hLC.isMetricCompatible.mvfderiv_inner_sub_inner_mlieBracket hLC.torsion
    ((J.rotatedGradient f).contMDiff.mdifferentiable (by simp) x)
    (hY.mdifferentiable (by simp) x) (hZ.mdifferentiable (by simp) x)
  have hskew : ⟪leviCivitaConnection I M (J.rotatedGradient f) x (Y x), Z x⟫ +
      ⟪Y x, leviCivitaConnection I M (J.rotatedGradient f) x (Z x)⟫ = 0 := by
    have hcomm := real_inner_comm (leviCivitaConnection I M (J.rotatedGradient f) x (Z x)) (Y x)
    have h1 := inner_leviCivitaConnection_rotatedGradient hJ f x (Y x) (Z x)
    have h2 := inner_leviCivitaConnection_rotatedGradient hJ f x (Z x) (Y x)
    have hB : BilinForm.IsEndInvariant
        ((I.hessianForm f x).toLinearMap₁₂ : BilinForm ℝ (TangentSpace I x))
        (J.toEndomorphism x).toLinearMap := fun u v ↦ by
      simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
        ModelWithCorners.hessianForm_apply, ContinuousLinearMap.coe_coe]
      exact hH x u v
    have hzero := (BilinForm.IsSymm.isEndInvariant_iff_add_apply_eq_zero
      (isSymm_toLinearMap₁₂_hessianForm f x) (J.apply_apply x)).mp hB (Y x) (Z x)
    simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
      ModelWithCorners.hessianForm_apply, ContinuousLinearMap.coe_coe] at hzero
    change _ = _ at hzero
    linarith
  linarith

/-- **Derdziński's Hessian--Killing equivalence on Kähler manifolds**: on a Hausdorff smooth
Kähler manifold `(M, g, J)`, a smooth function `f` is a Killing potential (`K_f = J(∇^g f)` is a
Killing vector field) if and only if its Riemannian Hessian `Hess_g f` is `J`-invariant at every
point `x : M`. -/
theorem isKillingPotential_iff_hessian_eq [T2Space M]
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsKahlerStructure)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    J.IsKillingPotential f ↔
      ∀ (x : M) (u v : TangentSpace I x),
        TauCeti.Manifold.hessian I f x (J x u) (J x v) =
          TauCeti.Manifold.hessian I f x u v := by
  refine ⟨fun hK x ↦ ?_, isKillingPotential_of_hessian_eq hJ⟩
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  have hkill := ((hLC.isMetricCompatible.isKillingField_iff hLC.torsion).mp hK).2 x
  have hinv : BilinForm.IsEndInvariant
      ((I.hessianForm f x).toLinearMap₁₂ : BilinForm ℝ (TangentSpace I x))
      (J.toEndomorphism x).toLinearMap := by
    refine (BilinForm.IsSymm.isEndInvariant_iff_add_apply_eq_zero
      (isSymm_toLinearMap₁₂_hessianForm f x) (J.apply_apply x)).mpr fun u v ↦ ?_
    simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
      ModelWithCorners.hessianForm_apply, ContinuousLinearMap.coe_coe]
    have hk := hkill u v
    have hcomm := real_inner_comm (leviCivitaConnection I M (J.rotatedGradient f) x v) u
    have h1 := inner_leviCivitaConnection_rotatedGradient hJ f x u v
    have h2 := inner_leviCivitaConnection_rotatedGradient hJ f x v u
    change _ = _ at h1 h2
    linarith
  intro u v
  simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    ModelWithCorners.hessianForm_apply, ContinuousLinearMap.coe_coe] using hinv u v

/-- Bundled bilinear-form formulation of Derdziński's equivalence via
`LinearMap.BilinForm.IsEndInvariant` and `ModelWithCorners.hessianForm`. -/
theorem isKillingPotential_iff_isEndInvariant_hessianForm [T2Space M]
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsKahlerStructure)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    J.IsKillingPotential f ↔
      ∀ x : M, BilinForm.IsEndInvariant
        ((I.hessianForm f x).toLinearMap₁₂ : BilinForm ℝ (TangentSpace I x))
        (J.toEndomorphism x).toLinearMap := by
  simp only [BilinForm.isEndInvariant_iff, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    ModelWithCorners.hessianForm_apply, ContinuousLinearMap.coe_coe]
  exact isKillingPotential_iff_hessian_eq hJ f

/-- **Complex-linearity of `∇ K_f`**: whenever `f` is a Killing potential on a Hausdorff Kähler
manifold `(M, g, J)`, the covariant derivative of `K_f = J(∇^g f)` commutes with `J`:
`∇_{J_x u} K_f = J_x (∇_u K_f)`. -/
theorem IsKillingPotential.leviCivitaConnection_rotatedGradient_apply [T2Space M]
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsKahlerStructure)
    {f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯} (hf : J.IsKillingPotential f)
    (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M (J.rotatedGradient f) x (J x u) =
      J x (leviCivitaConnection I M (J.rotatedGradient f) x u) := by
  have hH := (isKillingPotential_iff_hessian_eq hJ f).mp hf
  refine ext_inner_right ℝ fun v ↦ ?_
  have lhs_eq := inner_leviCivitaConnection_rotatedGradient hJ f x (J x u) v
  have rhs_step1 := hJ.isRiemannianHermitian.inner_apply_left x
    (leviCivitaConnection I M (J.rotatedGradient f) x u) v
  have rhs_step2 := inner_leviCivitaConnection_rotatedGradient hJ f x u (J x v)
  rw [J.apply_apply, ← I.hessianForm_apply, map_neg, I.hessianForm_apply] at rhs_step2
  linarith [hH x u v]

/-- **Automatic real-holomorphicity**: whenever `f` is a Killing potential on a Hausdorff Kähler
manifold `(M, g, J)`, its rotated gradient `K_f = J(∇^g f)` is automatically a real-holomorphic
vector field (`[K_f, J Y] = J [K_f, Y]` for every smooth vector field `Y`). -/
theorem IsKillingPotential.isRealHolomorphicField_rotatedGradient [T2Space M]
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsKahlerStructure)
    {f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯} (hf : J.IsKillingPotential f) :
    PaperLib.SmoothAlmostComplexStructure.IsRealHolomorphicField J (J.rotatedGradient f) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  rw [PaperLib.SmoothAlmostComplexStructure.isRealHolomorphicField_iff]
  intro Y x
  have hK : MDiffAt (T% ⇑(J.rotatedGradient f)) x :=
    (J.rotatedGradient f).contMDiff.mdifferentiableAt (by simp)
  have hY : MDiffAt (T% ⇑Y) x := Y.contMDiff.mdifferentiableAt (by simp)
  have hJY : MDiffAt (T% ⇑(PaperLib.SmoothAlmostComplexStructure.applyField J Y)) x :=
    (PaperLib.SmoothAlmostComplexStructure.applyField J Y).contMDiff.mdifferentiableAt (by simp)
  have hbr1 : mlieBracket I (J.rotatedGradient f)
        (PaperLib.SmoothAlmostComplexStructure.applyField J Y) x =
      leviCivitaConnection I M (PaperLib.SmoothAlmostComplexStructure.applyField J Y) x
          (J.rotatedGradient f x) -
        leviCivitaConnection I M (J.rotatedGradient f) x
          (PaperLib.SmoothAlmostComplexStructure.applyField J Y x) :=
    ((leviCivitaConnection I M).torsion_eq_zero_iff.mp hLC.torsion hK hJY).symm
  have hbr2 : mlieBracket I (J.rotatedGradient f) Y x =
      leviCivitaConnection I M Y x (J.rotatedGradient f x) -
        leviCivitaConnection I M (J.rotatedGradient f) x (Y x) :=
    ((leviCivitaConnection I M).torsion_eq_zero_iff.mp hLC.torsion hK hY).symm
  have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hhom := (leviCivitaConnection I M).hom_apply (leviCivitaConnection I M) hJm hY
    (J.rotatedGradient f x)
  rw [hJ.leviCivita_hom_eq_zero, ← PaperLib.SmoothAlmostComplexStructure.coe_applyField J Y]
    at hhom
  change (0 : TangentSpace I x) =
    leviCivitaConnection I M (PaperLib.SmoothAlmostComplexStructure.applyField J Y) x
      (J.rotatedGradient f x) -
    J x (leviCivitaConnection I M Y x (J.rotatedGradient f x)) at hhom
  have hpar : leviCivitaConnection I M (PaperLib.SmoothAlmostComplexStructure.applyField J Y) x
        (J.rotatedGradient f x) =
      J x (leviCivitaConnection I M Y x (J.rotatedGradient f x)) :=
    sub_eq_zero.mp hhom.symm
  have hcomm := hf.leviCivitaConnection_rotatedGradient_apply hJ x (Y x)
  have hmap_sub : J x (leviCivitaConnection I M Y x (J.rotatedGradient f x) -
      leviCivitaConnection I M (J.rotatedGradient f) x (Y x)) =
    J x (leviCivitaConnection I M Y x (J.rotatedGradient f x)) -
      J x (leviCivitaConnection I M (J.rotatedGradient f) x (Y x)) :=
    (J.toEndomorphism x).map_sub _ _
  change mlieBracket I (J.rotatedGradient f)
      (PaperLib.SmoothAlmostComplexStructure.applyField J Y) x =
    J x (mlieBracket I (J.rotatedGradient f) Y x)
  have hJapp : PaperLib.SmoothAlmostComplexStructure.applyField J Y x = J x (Y x) :=
    PaperLib.SmoothAlmostComplexStructure.applyField_apply J Y x
  rw [hbr1, hbr2, hmap_sub, hpar, hJapp, hcomm]

end General

/-! ### 3. Model Kähler witnesses on `ℂ`: rotational Killing potential vs anisotropic non-example -/

section ComplexWitnesses

/-- The smooth radial squared-norm potential `z ↦ ‖z‖ ^ 2` on `ℂ`. -/
def complexNormSqMap : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z : ℂ ↦ ‖z‖ ^ 2, (contDiff_norm_sq ℝ).contMDiff⟩

/-- Underlying function of `complexNormSqMap`. -/
@[grind =]
theorem coe_complexNormSqMap : (complexNormSqMap : ℂ → ℝ) = fun z : ℂ ↦ ‖z‖ ^ 2 := by rfl

/-- Pointwise evaluation of `complexNormSqMap`. -/
@[simp, grind =]
theorem complexNormSqMap_apply (z : ℂ) : complexNormSqMap z = ‖z‖ ^ 2 := by rfl

/-- The smooth anisotropic real-part-squared function `z ↦ z.re ^ 2` on `ℂ`. -/
def complexReSqMap : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z : ℂ ↦ z.re ^ 2, ((Complex.reCLM.contDiff).pow 2).contMDiff⟩

/-- Underlying function of `complexReSqMap`. -/
@[grind =]
theorem coe_complexReSqMap : (complexReSqMap : ℂ → ℝ) = fun z : ℂ ↦ z.re ^ 2 := by rfl

/-- Pointwise evaluation of `complexReSqMap`. -/
@[simp, grind =]
theorem complexReSqMap_apply (z : ℂ) : complexReSqMap z = z.re ^ 2 := by rfl

/-- The rotated gradient of `z ↦ ‖z‖ ^ 2` on `ℂ` is the infinitesimal rotation field
`z ↦ 2 i z`. -/
theorem rotatedGradient_complexNormSqMap_apply (z : ℂ) :
    NormedSpace.fromTangentSpace z
        ((ofComplexManifold ℂ ℂ).rotatedGradient complexNormSqMap z) =
      (2 : ℝ) • (Complex.I * z) := by
  rw [rotatedGradient_apply, coe_complexNormSqMap, fromTangentSpace_ofComplexManifold,
    TauCeti.Manifold.fromTangentSpace_mgradient_norm_sq_model_space,
    smul_eq_mul, Algebra.smul_def, Algebra.smul_def]
  ring

/-- The non-constant radial potential `z ↦ ‖z‖ ^ 2` on flat Kähler `ℂ` is a Killing potential. -/
theorem isKillingPotential_complexNormSqMap :
    (ofComplexManifold ℂ ℂ).IsKillingPotential complexNormSqMap := by
  have hK := isKahlerStructure_ofComplexManifold_complex
  refine isKillingPotential_of_hessian_eq hK fun z u v ↦ ?_
  rw [coe_complexNormSqMap, TauCeti.Manifold.hessian_norm_sq_model_space,
    TauCeti.Manifold.hessian_norm_sq_model_space,
    ← TauCeti.Manifold.inner_tangentSpace_vectorSpace,
    ← TauCeti.Manifold.inner_tangentSpace_vectorSpace,
    hK.isRiemannianHermitian.inner_apply]

/-- The rotated gradient `z ↦ 2 i z` of `z ↦ ‖z‖ ^ 2` on `ℂ` is real-holomorphic, nonzero, and
comes from a non-constant potential (`complexNormSqMap 1 ≠ complexNormSqMap 0`). -/
theorem isRealHolomorphicField_and_ne_zero_rotatedGradient_complexNormSqMap :
    PaperLib.SmoothAlmostComplexStructure.IsRealHolomorphicField (ofComplexManifold ℂ ℂ)
        ((ofComplexManifold ℂ ℂ).rotatedGradient complexNormSqMap) ∧
      (ofComplexManifold ℂ ℂ).rotatedGradient complexNormSqMap ≠ 0 ∧
      complexNormSqMap 1 ≠ complexNormSqMap 0 := by
  refine ⟨isKillingPotential_complexNormSqMap.isRealHolomorphicField_rotatedGradient
    isKahlerStructure_ofComplexManifold_complex, fun h0 ↦ ?_, by simp⟩
  have h1 : NormedSpace.fromTangentSpace (1 : ℂ)
      ((ofComplexManifold ℂ ℂ).rotatedGradient complexNormSqMap 1) = 0 := by simp [h0]
  rw [rotatedGradient_complexNormSqMap_apply] at h1
  have him := congrArg Complex.im h1
  norm_num at him

/-- The anisotropic smooth function `z ↦ z.re ^ 2` on flat Kähler `ℂ` has non-`J`-invariant
Hessian at `0` and is **not** a Killing potential. -/
theorem not_isKillingPotential_complexReSqMap :
    ¬ (ofComplexManifold ℂ ℂ).IsKillingPotential complexReSqMap := by
  intro hKP
  have hK := isKahlerStructure_ofComplexManifold_complex
  have hH := (isKillingPotential_iff_hessian_eq hK complexReSqMap).mp hKP 0
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm 1)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm 1)
  let A : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  have hA : (A : ℂ →ₗ[ℝ] ℂ).IsSymmetric := fun u v ↦ by
    simp [A, Complex.inner, mul_comm]
  have hfun : (complexReSqMap : ℂ → ℝ) = fun y : ℂ ↦ inner ℝ (A y) y := by
    ext y
    simp [A, Complex.inner, pow_two]
  have hJ1 : (ofComplexManifold ℂ ℂ) 0 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm 1) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm Complex.I := by
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).injective
    rw [fromTangentSpace_ofComplexManifold]
    simp
  rw [hfun, hJ1, hA.hessian_inner_apply_self_model_space,
    hA.hessian_inner_apply_self_model_space] at hH
  simp [A] at hH

end ComplexWitnesses

end TauCeti.SmoothAlmostComplexStructure

/-! ### 4. Four-dimensional conformal scalar identity and integrated Green positivity -/

namespace MeasureTheory

/-- **Four-dimensional conformal scalar curvature algebraic identity**: if `s_h * f ^ 3 = 6 * ℓ_f +
s_g * f` (encoding the 4D conformal scalar curvature equation for `h = f⁻² g` with `ℓ_f = Δ_g f`
and `q_f = |∇^g f|²`), then `s_h * f ^ 4 + 3 * (-2 * f * ℓ_f + 2 * q_f) = 6 * q_f + s_g * f ^ 2`.
Notice `-2 * f * ℓ_f + 2 * q_f = -div_g(f² ∇^g(f⁻¹))` integrates to `0` on closed manifolds. -/
theorem fourDim_conformal_scalar_identity {f s_g s_h ℓ_f q_f : ℝ}
    (hscal : s_h * f ^ 3 = 6 * ℓ_f + s_g * f) :
    s_h * f ^ 4 + 3 * (-2 * f * ℓ_f + 2 * q_f) = 6 * q_f + s_g * f ^ 2 := by
  linear_combination f * hscal

/-- **Four-dimensional conformal scalar Green positivity**: on any positive measure space `(M, μ)`
(`0 < μ Set.univ`), if `f > 0`, `q_f ≥ 0`, `s_g > 0`, and `c * f x ^ 3 = 6 * ℓ_f x + s_g x * f x`
for all `x : M`, with `f ^ 4` and `-2 * f * ℓ_f + 2 * q_f` Bochner-integrable and satisfying the
divergence-annihilation identity `∫ x, (-2 * f x * ℓ_f x + 2 * q_f x) ∂μ = 0`, then `0 < c`.
Note that `μ Set.univ < ⊤` and `Integrable (6 * q_f + s_g * f ^ 2) μ` are not even required as
hypotheses (the latter follows automatically from the algebraic identity). -/
theorem pos_of_fourDim_conformal_scalar_green {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (hμ : 0 < μ Set.univ) {f s_g ℓ_f q_f : M → ℝ} {c : ℝ}
    (hf : ∀ x, 0 < f x) (hq : ∀ x, 0 ≤ q_f x) (hsg : ∀ x, 0 < s_g x)
    (hscal : ∀ x, c * f x ^ 3 = 6 * ℓ_f x + s_g x * f x)
    (hf_int : Integrable (fun x ↦ f x ^ 4) μ)
    (hdiv_int : Integrable (fun x ↦ -2 * f x * ℓ_f x + 2 * q_f x) μ)
    (hgreen : ∫ x, (-2 * f x * ℓ_f x + 2 * q_f x) ∂μ = 0) :
    0 < c := by
  have hid : (fun x ↦ 6 * q_f x + s_g x * f x ^ 2) =
      fun x ↦ c * f x ^ 4 + 3 * (-2 * f x * ℓ_f x + 2 * q_f x) :=
    funext fun x ↦ (fourDim_conformal_scalar_identity (hscal x)).symm
  have hrhs_int : Integrable (fun x ↦ 6 * q_f x + s_g x * f x ^ 2) μ := by
    rw [hid]; exact (hf_int.const_mul c).add (hdiv_int.const_mul 3)
  have hrhs_pos_pt (x : M) : 0 < 6 * q_f x + s_g x * f x ^ 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (hq x))
      (mul_pos (hsg x) (pow_pos (hf x) 2))
  have hf4_pos_pt (x : M) : 0 < f x ^ 4 := pow_pos (hf x) 4
  have hrhs_supp : Function.support (fun x ↦ 6 * q_f x + s_g x * f x ^ 2) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ (hrhs_pos_pt x).ne'
  have hf4_supp : Function.support (fun x ↦ f x ^ 4) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ (hf4_pos_pt x).ne'
  have hrhs_int_pos : 0 < ∫ x, (6 * q_f x + s_g x * f x ^ 2) ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun x ↦ (hrhs_pos_pt x).le) hrhs_int).mpr
      (hrhs_supp.symm ▸ hμ)
  have hf4_int_pos : 0 < ∫ x, f x ^ 4 ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun x ↦ (hf4_pos_pt x).le) hf_int).mpr
      (hf4_supp.symm ▸ hμ)
  have hint_eq : ∫ x, (6 * q_f x + s_g x * f x ^ 2) ∂μ = c * ∫ x, f x ^ 4 ∂μ := by
    rw [hid, integral_add (hf_int.const_mul c) (hdiv_int.const_mul 3),
      integral_const_mul, integral_const_mul, hgreen, mul_zero, add_zero]
  rw [hint_eq] at hrhs_int_pos
  exact pos_of_mul_pos_left hrhs_int_pos hf4_int_pos.le

/-- Non-vacuity witness for `pos_of_fourDim_conformal_scalar_green` on a finite positive measure
space (`Measure.dirac (0 : ℝ)`, where `0 < μ Set.univ` and `μ Set.univ < ⊤`). -/
theorem exists_fourDim_conformal_scalar_green_witness :
    ∃ (μ : Measure ℝ) (f s_g ℓ_f q_f : ℝ → ℝ) (c : ℝ),
      0 < μ Set.univ ∧ μ Set.univ < ⊤ ∧
      (∀ x, 0 < f x) ∧ (∀ x, 0 ≤ q_f x) ∧ (∀ x, 0 < s_g x) ∧
      (∀ x, c * f x ^ 3 = 6 * ℓ_f x + s_g x * f x) ∧
      Integrable (fun x ↦ f x ^ 4) μ ∧
      Integrable (fun x ↦ -2 * f x * ℓ_f x + 2 * q_f x) μ ∧
      (∫ x, (-2 * f x * ℓ_f x + 2 * q_f x) ∂μ = 0) ∧ 0 < c := by
  refine ⟨Measure.dirac 0, fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 1, 8,
    by simp, by simp, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, integrable_const _, integrable_const _, by simp, ?_⟩
  exact pos_of_fourDim_conformal_scalar_green (μ := Measure.dirac (0 : ℝ))
    (by simp) (f := fun _ ↦ 1) (s_g := fun _ ↦ 2) (ℓ_f := fun _ ↦ 1) (q_f := fun _ ↦ 1)
    (c := 8) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (integrable_const _) (integrable_const _) (by simp)

end MeasureTheory

end
