module

public import PaperLib.Geometry.Contact.GeneralizedContact
public import PaperLib.Geometry.Contact.Sasakian
public import TauCeti.Geometry.Contact.Flat
public import TauCeti.Geometry.Manifold.Distribution.Complex

import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Examples of Generalized Contact Structures

Smooth metric-free almost contact structures and Poon--Wade's generalized almost contact structure
`ofAlmostContact S` induced by a smooth almost contact structure `(φ, ξ, η)` with its
`L⁻`-involutivity, `L⁺`-involutivity, and normality characterizations.

## Main declarations

- `PaperLib.GeneralizedContact.SmoothAlmostContactStructure`,
  `PaperLib.GeneralizedContact.toSmoothAlmostContact`: smooth metric-free `(φ, ξ, η)` with
  `etaSmoothForm`, `normalityTensor`, `IsNormal`, `dOneZero`.
- `PaperLib.GeneralizedContact.linearOfAlmostContact`,
  `PaperLib.GeneralizedContact.ofAlmostContact`: Poon--Wade Example 1 with
  `isLMinusClosed_ofAlmostContact_iff`, `isLPlusClosed_ofAlmostContact_iff`,
  `courantBracket_ePlus_eMinus_ofAlmostContact`, `isNormal_ofAlmostContact_iff`, and
  `isStrong_ofAlmostContact_of_isNormal`.
-/

public section

noncomputable section

open Bundle Manifold PaperLib TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold TensorProduct Topology

namespace PaperLib.GeneralizedContact

open SmoothForm (degreeOneEquiv degreeOneEquiv_apply_apply_vec degreeOneEquiv_coe_apply
  mextDeriv_apply_one)
open SmoothBundleForm (eval₂_apply)

private abbrev VSec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] := Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
private abbrev ev1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (γ : SmoothForm I M ℝ 1)
    (W : Π y : M, TangentSpace I y) : M → ℝ := fun y ↦ degreeOneEquiv γ y (W y)

/-! ### Bundle and Courant Helpers -/

section Helpers
private theorem lPlus_def' {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) :
    𝓟.lPlus = (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.ePlus)) ⊔ 𝓟.eigOneZero := rfl
private theorem lMinus_def' {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) :
    𝓟.lMinus = (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.eMinus)) ⊔ 𝓟.eigOneZero := rfl
private theorem split_l_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    {e u v x₁ x₂ : V × Module.Dual ℝ V} {c : ℂ}
    (hz : c • ((1 : ℂ) ⊗ₜ[ℝ] e) + ((1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v) =
      (1 : ℂ) ⊗ₜ[ℝ] x₁ + Complex.I ⊗ₜ[ℝ] x₂) : c.re • e + u = x₁ ∧ c.im • e - v = x₂ :=
  ⟨by simpa [TensorProduct.smul_tmul', smul_eq_mul, mul_one, realPart_tmul] using
      congrArg (realPart (V × Module.Dual ℝ V)) hz,
   by simpa [TensorProduct.smul_tmul', smul_eq_mul, mul_one, imaginaryPart_tmul,
      sub_eq_add_neg] using congrArg (imaginaryPart (V × Module.Dual ℝ V)) hz⟩
private theorem eq_of_split_l {V : Type*} [AddCommGroup V] [Module ℝ V]
    {e u v x₁ x₂ : V × Module.Dual ℝ V} {c : ℂ} (h1 : c.re • e + u = x₁) (h2 : c.im • e - v = x₂) :
    c • ((1 : ℂ) ⊗ₜ[ℝ] e) + ((1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v) =
      (1 : ℂ) ⊗ₜ[ℝ] x₁ + Complex.I ⊗ₜ[ℝ] x₂ := by
  apply complexification_ext
  · simpa [TensorProduct.smul_tmul', smul_eq_mul, mul_one, realPart_tmul] using h1
  · simpa [TensorProduct.smul_tmul', smul_eq_mul, mul_one, imaginaryPart_tmul,
      sub_eq_add_neg] using h2
private theorem contMDiffAt_of_trivialTotalSpace {E' H' N E H M : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {b : N → M} {f : N → ℝ} {p₀ : N} (hf : ContMDiffAt J (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : N ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (b p) (f p)) p₀) :
    ContMDiffAt J 𝓘(ℝ) ∞ f p₀ :=
  ((Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (n := ∞) (TotalSpace.mk' ℝ
    (E := Bundle.Trivial M ℝ) (b p₀) (f p₀))).comp p₀ hf).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by
      simp [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply])

section HelpersBase
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
private theorem contMDiff_form1_apply [IsManifold I ∞ M] (γ : SmoothForm I M ℝ 1)
    {W : Π x : M, TangentSpace I x} (hW : CMDiff ∞ (T% W)) : ContMDiff I 𝓘(ℝ) ∞ (ev1 γ W) :=
  fun y ↦ contMDiffAt_of_trivialTotalSpace
    (((degreeOneEquiv γ).contMDiff y).clm_bundle_apply (hW y))
private theorem mdiffAt_form1 [IsManifold I ∞ M] (γ : SmoothForm I M ℝ 1) (W : VSec I M) (x : M) :
    MDiffAt (ev1 γ W) x :=
  (contMDiff_form1_apply γ W.contMDiff).contMDiffAt.mdifferentiableAt (by simp)
private theorem mdiffAt_sec [IsManifold I ∞ M] (W : VSec I M) (x : M) :
    MDiffAt (T% (W : Π y : M, TangentSpace I y)) x :=
  (W.contMDiff.contMDiffAt (x := x)).mdifferentiableAt (by simp)
private theorem mlieBracket_self (V : Π x : M, TangentSpace I x) (x : M) :
    mlieBracket I V V x = 0 := by
  have h := eq_neg_iff_add_eq_zero.mp (mlieBracket_swap_apply (I := I) (V := V) (W := V) (x := x))
  rw [← two_smul ℝ] at h; exact (smul_eq_zero.mp h).resolve_left two_ne_zero
private theorem evalAt_def' [IsManifold I ∞ M] (s : ComplexGeneralizedSection I M) (x : M) :
    s.evalAt x = (1 : ℂ) ⊗ₜ[ℝ] (s.1.1 x, (degreeOneEquiv s.1.2 x).toLinearMap) +
      Complex.I ⊗ₜ[ℝ] (s.2.1 x, (degreeOneEquiv s.2.2 x).toLinearMap) := rfl
private theorem mvfderiv_add_zero {f g : M → ℝ} {x : M} (hf : MDiffAt f x) (hg : MDiffAt g x)
    (hfg : (fun y ↦ f y + g y) = 0) (v : TangentSpace I x) :
    mvfderiv I f x v + mvfderiv I g x v = 0 := by
  have h := congrArg (· v) (mvfderiv_add hf hg)
  rw [show f + g = 0 from hfg, mvfderiv_zero, zero_apply] at h; simpa using h.symm
private theorem mvfderiv_sub_zero {f g : M → ℝ} {x : M} (hf : MDiffAt f x) (hg : MDiffAt g x)
    (hfg : (fun y ↦ f y - g y) = 0) (v : TangentSpace I x) :
    mvfderiv I f x v - mvfderiv I g x v = 0 := by
  have h := congrArg (· v) (mvfderiv_sub hf hg)
  rw [show f - g = 0 from hfg, mvfderiv_zero, zero_apply] at h; simpa using h.symm
private theorem evalAt_add [IsManifold I ∞ M] (s₁ s₂ : ComplexGeneralizedSection I M) (x : M) :
    (s₁ + s₂).evalAt x = s₁.evalAt x + s₂.evalAt x := by
  have hL (γ₁ γ₂ : SmoothForm I M ℝ 1) : (degreeOneEquiv (γ₁ + γ₂) x).toLinearMap =
      (degreeOneEquiv γ₁ x).toLinearMap + (degreeOneEquiv γ₂ x).toLinearMap :=
    LinearMap.ext fun _ ↦ by simp
  rw [evalAt_def', evalAt_def', evalAt_def']; simp only [Prod.fst_add, Prod.snd_add,
    ContMDiffSection.coe_add, Pi.add_apply, hL, ← Prod.mk_add_mk, TensorProduct.tmul_add]; abel
private theorem evalAt_neg [IsManifold I ∞ M] (s : ComplexGeneralizedSection I M) (x : M) :
    (-s).evalAt x = -s.evalAt x := by
  have hL (γ : SmoothForm I M ℝ 1) : (degreeOneEquiv (-γ) x).toLinearMap =
      -(degreeOneEquiv γ x).toLinearMap := LinearMap.ext fun _ ↦ by simp
  rw [evalAt_def', evalAt_def']; simp only [Prod.fst_neg, Prod.snd_neg, ContMDiffSection.coe_neg,
    Pi.neg_apply, hL, ← Prod.neg_mk, TensorProduct.tmul_neg]; abel
end HelpersBase

section HelpersFD
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
private theorem complexCourantBracket_fst (s₁ s₂ : ComplexGeneralizedSection I M) :
    (complexCourantBracket s₁ s₂).1 = courantBracket s₁.1 s₂.1 - courantBracket s₁.2 s₂.2 := rfl
private theorem complexCourantBracket_snd (s₁ s₂ : ComplexGeneralizedSection I M) :
    (complexCourantBracket s₁ s₂).2 = courantBracket s₁.1 s₂.2 + courantBracket s₁.2 s₂.1 := rfl
private theorem isLPlusClosed_iff' (𝓟 : AlmostGeneralizedContactStructure I M) :
    𝓟.IsLPlusClosed ↔ ∀ ⦃s₁ s₂ : ComplexGeneralizedSection I M⦄,
      (∀ x, s₁.evalAt x ∈ (𝓟.atPoint x).lPlus) → (∀ x, s₂.evalAt x ∈ (𝓟.atPoint x).lPlus) →
      ∀ x, (complexCourantBracket s₁ s₂).evalAt x ∈ (𝓟.atPoint x).lPlus := Iff.rfl
private theorem isLMinusClosed_iff' (𝓟 : AlmostGeneralizedContactStructure I M) :
    𝓟.IsLMinusClosed ↔ ∀ ⦃s₁ s₂ : ComplexGeneralizedSection I M⦄,
      (∀ x, s₁.evalAt x ∈ (𝓟.atPoint x).lMinus) → (∀ x, s₂.evalAt x ∈ (𝓟.atPoint x).lMinus) →
      ∀ x, (complexCourantBracket s₁ s₂).evalAt x ∈ (𝓟.atPoint x).lMinus := Iff.rfl
omit [FiniteDimensional ℝ E] in
private theorem courantDiffLift_zero : courantDiffLift (I := I) (0 : C^∞⟮I, M; ℝ⟯) = 0 := by
  rw [courantDiffLift_def, show SmoothForm.ofFunction (0 : C^∞⟮I, M; ℝ⟯) = 0 from by
    rw [← SmoothForm.ofFunctionLinearMap_apply, map_zero], map_zero]; rfl
private theorem courantBracket_zero_fst (α β : SmoothForm I M ℝ 1) :
    courantBracket (0, α) (0, β) = 0 := by
  have h0 (γ : SmoothForm I M ℝ 1) (y : M) : γ.val y ![0] = 0 := by
    simpa using (γ.val y).map_coord_zero 0 rfl
  have hp : courantPairing ((0 : VSec I M), α) (0, β) = 0 := by
    ext y; simp [courantPairing_apply, h0]
  rw [courantBracket_def, hp, courantDiffLift_zero, smul_zero, sub_zero]
  ext x v <;> simp [dorfmanBracket_def, twistedDorfmanBracket_snd]
private theorem courantBracket_fst_zero (X Y : VSec I M) :
    courantBracket (X, (0 : SmoothForm I M ℝ 1)) (Y, 0) =
      ((LieAlgebroid.tangent I M).bracket X Y, 0) := by
  have hp : courantPairing (X, (0 : SmoothForm I M ℝ 1)) (Y, 0) = 0 := by
    ext y; simp [courantPairing_apply]
  rw [courantBracket_def, hp, courantDiffLift_zero, smul_zero, sub_zero]
  ext x v <;> simp [dorfmanBracket_def, twistedDorfmanBracket_snd]
private theorem courantBracket_fst_snd_snd (X : VSec I M) (γ : SmoothForm I M ℝ 1) (V : VSec I M)
    (x : M) : ev1 (courantBracket (X, (0 : SmoothForm I M ℝ 1)) (0, γ)).2 V x =
      mvfderiv I (ev1 γ V) x (X x) - degreeOneEquiv γ x (mlieBracket I X V x) -
        (2⁻¹ : ℝ) * mvfderiv I (ev1 γ X) x (V x) := by
  have h1 : (courantBracket (X, (0 : SmoothForm I M ℝ 1)) (0, γ)).2 = SmoothForm.lieDeriv X γ -
      (2⁻¹ : ℝ) • mextDerivₗ I 0 (SmoothForm.ofFunction (courantPairing (X, 0) (0, γ))) := by
    rw [courantBracket_def]; simp [dorfmanBracket_snd, courantDiffLift_snd]
  let g : C^∞⟮I, M; ℝ⟯ := ⟨ev1 γ X, contMDiff_form1_apply γ X.contMDiff⟩
  have hp : courantPairing (X, (0 : SmoothForm I M ℝ 1)) (0, γ) = g := by
    ext y; simp [courantPairing_apply, degreeOneEquiv_apply_apply_vec, g]
  have hg : (g : M → ℝ) = ev1 γ X := rfl
  rw [ev1, h1, map_sub, map_smul, ContMDiffSection.coe_sub, ContMDiffSection.coe_smul, Pi.sub_apply,
    Pi.smul_apply, sub_apply, smul_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, hp, hg,
    smul_eq_mul, degreeOneEquiv_apply_apply_vec, SmoothForm.lieDeriv_apply_one,
    degreeOneEquiv_apply_apply_vec, show (fun y ↦ γ.val y ![V y]) = ev1 γ V from
      funext fun y ↦ (degreeOneEquiv_apply_apply_vec γ y (V y)).symm]
private theorem complexCourantBracket_split_mem {x : M}
    {Ssub : Submodule ℂ (ℂ ⊗[ℝ] (TangentSpace I x × Module.Dual ℝ (TangentSpace I x)))}
    (s₁ s₂ : ComplexGeneralizedSection I M)
    (hvv : (complexCourantBracket ((s₁.1.1, 0), (s₁.2.1, 0))
      ((s₂.1.1, 0), (s₂.2.1, 0))).evalAt x ∈ Ssub)
    (hvc : (complexCourantBracket ((s₁.1.1, 0), (s₁.2.1, 0))
      ((0, s₂.1.2), (0, s₂.2.2))).evalAt x ∈ Ssub)
    (hcv : (complexCourantBracket ((s₂.1.1, 0), (s₂.2.1, 0))
      ((0, s₁.1.2), (0, s₁.2.2))).evalAt x ∈ Ssub) :
    (complexCourantBracket s₁ s₂).evalAt x ∈ Ssub := by
  have haddL (a a' b : ComplexGeneralizedSection I M) : complexCourantBracket (a + a') b =
      complexCourantBracket a b + complexCourantBracket a' b := Prod.ext
    (by simp [complexCourantBracket_fst, map_add]; abel)
    (by simp [complexCourantBracket_snd, map_add]; abel)
  have haddR (a b b' : ComplexGeneralizedSection I M) : complexCourantBracket a (b + b') =
      complexCourantBracket a b + complexCourantBracket a b' := Prod.ext
    (by simp [complexCourantBracket_fst, map_add]; abel)
    (by simp [complexCourantBracket_snd, map_add]; abel)
  have hswap (a b : ComplexGeneralizedSection I M) : complexCourantBracket a b =
      -complexCourantBracket b a := Prod.ext
    (by rw [complexCourantBracket_fst, Prod.fst_neg, complexCourantBracket_fst,
      courantBracket_swap a.1 b.1, courantBracket_swap a.2 b.2]; abel)
    (by rw [complexCourantBracket_snd, Prod.snd_neg, complexCourantBracket_snd,
      courantBracket_swap a.1 b.2, courantBracket_swap a.2 b.1]; abel)
  let s₁v : ComplexGeneralizedSection I M := ((s₁.1.1, 0), (s₁.2.1, 0))
  let s₁c : ComplexGeneralizedSection I M := ((0, s₁.1.2), (0, s₁.2.2))
  let s₂v : ComplexGeneralizedSection I M := ((s₂.1.1, 0), (s₂.2.1, 0))
  let s₂c : ComplexGeneralizedSection I M := ((0, s₂.1.2), (0, s₂.2.2))
  have h₁ : s₁ = s₁v + s₁c := by ext y v <;> simp [s₁v, s₁c]
  have h₂ : s₂ = s₂v + s₂c := by ext y v <;> simp [s₂v, s₂c]
  have hcc : complexCourantBracket s₁c s₂c = 0 := Prod.ext
    (by simp [complexCourantBracket_fst, s₁c, s₂c, courantBracket_zero_fst])
    (by simp [complexCourantBracket_snd, s₁c, s₂c, courantBracket_zero_fst])
  rw [show complexCourantBracket s₁ s₂ = complexCourantBracket (s₁v + s₁c) (s₂v + s₂c) by
    rw [← h₁, ← h₂], haddL, haddR, haddR, evalAt_add, evalAt_add, evalAt_add, hcc]
  refine Submodule.add_mem _ (Submodule.add_mem _ hvv hvc) (Submodule.add_mem _
    (by rw [hswap, evalAt_neg]; exact Submodule.neg_mem _ hcv) ?_)
  have h0 : ComplexGeneralizedSection.evalAt (0 : ComplexGeneralizedSection I M) x = 0 := by
    rw [evalAt_def']; apply complexification_ext <;> simp
  rw [h0]; exact Ssub.zero_mem
end HelpersFD
end Helpers

/-! ### Smooth Almost Contact Structures (Metric-Free) -/

section SmoothAlmostContact
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A smooth metric-free almost contact structure `(φ, ξ, η)` on `M`. -/
structure SmoothAlmostContactStructure where
  /-- Pointwise almost contact structure at each point. -/
  toAlmostContact : ∀ x : M, TauCeti.AlmostContactStructure (TangentSpace I x)
  /-- Smoothness of `ξ`. -/
  contMDiff_ξ : CMDiff ∞ (T% fun x : M ↦ (toAlmostContact x).ξ)
  /-- Smoothness of `φ` acting on smooth vector fields. -/
  contMDiff_φ_apply : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ (toAlmostContact x).φ (X x))
  /-- Smoothness of `η` acting on smooth vector fields. -/
  contMDiff_η_apply : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ (toAlmostContact x).η (X x))

namespace SmoothAlmostContactStructure
variable {I M}
/-- The `(1, 1)`-tensor field `φ` at `x : M`. -/
@[expose] def φ (S : SmoothAlmostContactStructure I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x := (S.toAlmostContact x).φ
/-- The characteristic vector field `ξ` at `x : M`. -/
@[expose] def ξ (S : SmoothAlmostContactStructure I M) (x : M) : TangentSpace I x :=
  (S.toAlmostContact x).ξ
/-- The `1`-form `η` at `x : M`. -/
@[expose] def η (S : SmoothAlmostContactStructure I M) (x : M) :
    Module.Dual ℝ (TangentSpace I x) := (S.toAlmostContact x).η
/-- Unfolding lemma for `SmoothAlmostContactStructure.φ`. -/
theorem φ_def (S : SmoothAlmostContactStructure I M) (x : M) :
    S.φ x = (S.toAlmostContact x).φ := by rfl
/-- Unfolding lemma for `SmoothAlmostContactStructure.ξ`. -/
theorem ξ_def (S : SmoothAlmostContactStructure I M) (x : M) :
    S.ξ x = (S.toAlmostContact x).ξ := by rfl
/-- Unfolding lemma for `SmoothAlmostContactStructure.η`. -/
theorem η_def (S : SmoothAlmostContactStructure I M) (x : M) :
    S.η x = (S.toAlmostContact x).η := by rfl
private abbrev Sφ (S : SmoothAlmostContactStructure I M) (X : Π y : M, TangentSpace I y) :
    Π y : M, TangentSpace I y := fun y ↦ S.φ y (X y)
private abbrev Sη (S : SmoothAlmostContactStructure I M) (X : Π y : M, TangentSpace I y) :
    M → ℝ := fun y ↦ S.η y (X y)
private theorem contMDiff_ξ_sec (S : SmoothAlmostContactStructure I M) : CMDiff ∞ (T% S.ξ) :=
  S.contMDiff_ξ
/-- Two smooth almost contact structures with the same pointwise `(φ, ξ, η)` are equal. -/
@[ext] theorem ext {S₁ S₂ : SmoothAlmostContactStructure I M} (hφ : ∀ x u, S₁.φ x u = S₂.φ x u)
    (hξ : ∀ x, S₁.ξ x = S₂.ξ x) (hη : ∀ x u, S₁.η x u = S₂.η x u) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  funext x; exact TauCeti.AlmostContactStructure.ext (hφ x) (hξ x) (hη x)
/-- Defining identity `φ (φ u) = -u + η u • ξ`. -/
@[simp, grind =] theorem φ_apply_φ (S : SmoothAlmostContactStructure I M) (x : M)
    (u : TangentSpace I x) : S.φ x (S.φ x u) = -u + S.η x u • S.ξ x :=
  (S.toAlmostContact x).φ_apply_φ u
/-- Normalization `η ξ = 1`. -/
@[simp, grind =] theorem η_ξ (S : SmoothAlmostContactStructure I M) (x : M) :
    S.η x (S.ξ x) = 1 := (S.toAlmostContact x).η_ξ
/-- Annihilation `φ ξ = 0`. -/
@[simp, grind =] theorem φ_ξ (S : SmoothAlmostContactStructure I M) (x : M) :
    S.φ x (S.ξ x) = 0 := (S.toAlmostContact x).φ_ξ
/-- Annihilation `η (φ u) = 0`. -/
@[simp, grind =] theorem η_φ (S : SmoothAlmostContactStructure I M) (x : M)
    (u : TangentSpace I x) : S.η x (S.φ x u) = 0 := (S.toAlmostContact x).η_φ u
private theorem mdiffAt_φ (S : SmoothAlmostContactStructure I M) {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (x : M) : MDifferentiableAt I I.tangent (T% (Sφ S X)) x :=
  (S.contMDiff_φ_apply hX).contMDiffAt.mdifferentiableAt (by simp)
private theorem mdiffAt_η (S : SmoothAlmostContactStructure I M) {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (x : M) : MDifferentiableAt I 𝓘(ℝ) (Sη S X) x :=
  (S.contMDiff_η_apply hX).contMDiffAt.mdifferentiableAt (by simp)
private theorem mdiffAt_ξ (S : SmoothAlmostContactStructure I M) (x : M) :
    MDifferentiableAt I I.tangent (T% S.ξ) x :=
  S.contMDiff_ξ.contMDiffAt.mdifferentiableAt (by simp)
private theorem contMDiff_eta_clm [FiniteDimensional ℝ E] [T2Space M]
    (S : SmoothAlmostContactStructure I M) : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := CotangentFiber I M) x
        (S.η x).toContinuousLinearMap) := by
  rw [TauCeti.Manifold.contMDiff_hom_iff
    (V := TangentSpace I) (W := Bundle.Trivial M ℝ) (F := E) (G := ℝ)]
  intro s hs x; rw [contMDiffAt_section_iff]
  simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply,
    LinearMap.coe_toContinuousLinearMap', η_def] using S.contMDiff_η_apply hs x
/-- The contact `1`-form `η` of `S` bundled as a `SmoothForm I M ℝ 1`. -/
def etaSmoothForm [FiniteDimensional ℝ E] [T2Space M] (S : SmoothAlmostContactStructure I M) :
    SmoothForm I M ℝ 1 :=
  degreeOneEquiv.symm ⟨fun x ↦ (S.η x).toContinuousLinearMap, S.contMDiff_eta_clm⟩
/-- Pointwise evaluation of `etaSmoothForm` recovers `S.η`. -/
@[simp, grind =] theorem etaSmoothForm_apply [FiniteDimensional ℝ E] [T2Space M]
    (S : SmoothAlmostContactStructure I M) (x : M) (v : TangentSpace I x) :
    S.etaSmoothForm.val x ![v] = S.η x v := by
  rw [etaSmoothForm, SmoothForm.degreeOneEquiv_symm_apply_apply]; rfl
/-- The Nijenhuis torsion `[φ, φ](X, Y)` of `S`. -/
def nijenhuisTorsion (S : SmoothAlmostContactStructure I M) (X Y : Π x : M, TangentSpace I x)
    (x : M) : TangentSpace I x :=
  mlieBracket I (Sφ S X) (Sφ S Y) x + S.φ x (S.φ x (mlieBracket I X Y x)) -
    S.φ x (mlieBracket I (Sφ S X) Y x) - S.φ x (mlieBracket I X (Sφ S Y) x)
/-- Unfolding lemma for `SmoothAlmostContactStructure.nijenhuisTorsion`. -/
theorem nijenhuisTorsion_def (S : SmoothAlmostContactStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) : S.nijenhuisTorsion X Y x =
      mlieBracket I (fun y ↦ S.φ y (X y)) (fun y ↦ S.φ y (Y y)) x +
        S.φ x (S.φ x (mlieBracket I X Y x)) -
        S.φ x (mlieBracket I (fun y ↦ S.φ y (X y)) Y x) -
        S.φ x (mlieBracket I X (fun y ↦ S.φ y (Y y)) x) := by rfl
/-- Twice the exterior derivative `2 dη(X, Y) = X(η Y) - Y(η X) - η([X, Y])`. -/
def twoDEta (S : SmoothAlmostContactStructure I M) (X Y : Π x : M, TangentSpace I x) (x : M) :
    ℝ := mvfderiv I (Sη S Y) x (X x) - mvfderiv I (Sη S X) x (Y x) - S.η x (mlieBracket I X Y x)
/-- Unfolding lemma for `SmoothAlmostContactStructure.twoDEta`. -/
theorem twoDEta_def (S : SmoothAlmostContactStructure I M) (X Y : Π x : M, TangentSpace I x)
    (x : M) : S.twoDEta X Y x =
      mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
        mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) - S.η x (mlieBracket I X Y x) := by rfl
/-- The normality tensor `N^(1)(X, Y) = [φ, φ](X, Y) + 2 dη(X, Y) • ξ`. -/
def normalityTensor (S : SmoothAlmostContactStructure I M) (X Y : Π x : M, TangentSpace I x)
    (x : M) : TangentSpace I x := S.nijenhuisTorsion X Y x + S.twoDEta X Y x • S.ξ x
/-- Unfolding lemma for `SmoothAlmostContactStructure.normalityTensor`. -/
theorem normalityTensor_def (S : SmoothAlmostContactStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.normalityTensor X Y x = S.nijenhuisTorsion X Y x + S.twoDEta X Y x • S.ξ x := by rfl
/-- A smooth almost contact structure is *normal* if `N^(1)` vanishes on smooth vector fields. -/
def IsNormal (S : SmoothAlmostContactStructure I M) : Prop := ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
  CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.normalityTensor X Y x = 0
/-- Unfolding lemma for `SmoothAlmostContactStructure.IsNormal`. -/
theorem isNormal_def (S : SmoothAlmostContactStructure I M) : S.IsNormal ↔
    ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.normalityTensor X Y x = 0 := Iff.rfl
/-- Characterization of normality in terms of `nijenhuisTorsion` and `twoDEta`. -/
theorem isNormal_iff (S : SmoothAlmostContactStructure I M) : S.IsNormal ↔
    ∀ ⦃X Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
      S.nijenhuisTorsion X Y x + S.twoDEta X Y x • S.ξ x = 0 := by
  simp [isNormal_def, normalityTensor_def]
private def n3 (S : SmoothAlmostContactStructure I M) (X : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x := mlieBracket I S.ξ (Sφ S X) x - S.φ x (mlieBracket I S.ξ X x)
private def n4 (S : SmoothAlmostContactStructure I M) (X : Π x : M, TangentSpace I x) (x : M) :
    ℝ := mvfderiv I (Sη S X) x (S.ξ x) - S.η x (mlieBracket I S.ξ X x)
/-- The `+i`-eigenbundle `D^{(1,0)} = ker(φ_ℂ - i id) ∩ ker η_ℂ` in `ℂ ⊗[ℝ] T_x M`. -/
def dOneZero (S : SmoothAlmostContactStructure I M) (x : M) :
    Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x) :=
  LinearMap.ker ((S.φ x).baseChange ℂ - Complex.I • LinearMap.id) ⊓
    LinearMap.ker ((S.η x).baseChange ℂ)
/-- Membership criterion for `SmoothAlmostContactStructure.dOneZero`. -/
@[simp, grind =] theorem mem_dOneZero_iff (S : SmoothAlmostContactStructure I M) (x : M)
    (z : ℂ ⊗[ℝ] TangentSpace I x) : z ∈ S.dOneZero x ↔
      (S.φ x).baseChange ℂ z = Complex.I • z ∧ (S.η x).baseChange ℂ z = 0 := by
  simp only [dOneZero, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
/-- Real-coordinate description of `D^{(1,0)}`:
`z ∈ S.dOneZero x` iff `z = 1 ⊗ₜ u - i ⊗ₜ φ u` for some `u ∈ ker (S.η x)`. -/
theorem mem_dOneZero_iff_exists (S : SmoothAlmostContactStructure I M) (x : M)
    (z : ℂ ⊗[ℝ] TangentSpace I x) : z ∈ S.dOneZero x ↔
      ∃ u : TangentSpace I x, S.η x u = 0 ∧
        z = (1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] (S.φ x u) := by
  rw [mem_dOneZero_iff]; constructor
  · rintro ⟨heig, hη⟩; obtain ⟨u, v, rfl⟩ := exists_one_tmul_add_I_tmul z
    have hre : S.φ x u = -v := by simpa using congrArg (realPart (TangentSpace I x)) heig
    exact ⟨u, by simpa using congrArg (realPart ℝ) hη, by
      rw [show v = -S.φ x u from neg_eq_iff_eq_neg.mp hre.symm, TensorProduct.tmul_neg,
        sub_eq_add_neg]⟩
  · rintro ⟨u, hu, rfl⟩; refine ⟨?_, by simp [hu]⟩
    simp only [map_sub, LinearMap.baseChange_tmul, smul_sub, TensorProduct.smul_tmul',
      smul_eq_mul, _root_.mul_one, Complex.I_mul_I, TensorProduct.neg_tmul, S.φ_apply_φ, hu,
      zero_smul, add_zero, TensorProduct.tmul_neg, sub_neg_eq_add]; exact add_comm _ _
private theorem normalityTensor_ξ_left (S : SmoothAlmostContactStructure I M)
    {Y : Π x : M, TangentSpace I x} (hY : ∀ y, S.η y (Y y) = 0) (x : M) :
    S.normalityTensor S.ξ Y x = -S.φ x (S.n3 Y x) + S.n4 Y x • S.ξ x := by
  rw [normalityTensor_def, nijenhuisTorsion_def, twoDEta_def, n3, n4,
    show (fun y ↦ S.φ y (S.ξ y)) = 0 from funext S.φ_ξ,
    show (fun y ↦ S.η y (S.ξ y)) = fun _ ↦ (1 : ℝ) from funext S.η_ξ,
    show (fun y ↦ S.η y (Y y)) = fun _ ↦ (0 : ℝ) from funext hY,
    show Sη S Y = fun _ ↦ (0 : ℝ) from funext hY,
    mlieBracket_zero_left, mlieBracket_zero_left, mvfderiv_const, mvfderiv_const]
  simp only [zero_apply, Pi.zero_apply, map_zero, sub_zero, zero_sub, map_sub,
    S.φ_apply_φ, neg_smul]; module
private theorem isNormal_n4_eq_zero {S : SmoothAlmostContactStructure I M}
    (h : S.IsNormal) {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    S.n4 X x = 0 := by
  have hN := congrArg (S.η x) (h hX S.contMDiff_ξ_sec x)
  rw [normalityTensor_def, nijenhuisTorsion_def, twoDEta_def,
    show (fun y ↦ S.φ y (S.ξ y)) = 0 from funext S.φ_ξ,
    show (fun y ↦ S.η y (S.ξ y)) = fun _ ↦ (1 : ℝ) from funext S.η_ξ,
    mlieBracket_zero_right, mlieBracket_zero_right, mvfderiv_const, zero_apply,
    mlieBracket_swap_apply (V := X) (W := S.ξ), map_neg] at hN
  simp only [Pi.zero_apply, map_add, map_sub, map_smul, map_neg, map_zero, S.η_φ, S.η_ξ,
    smul_eq_mul, mul_one, sub_zero, zero_sub] at hN; rw [n4]; linarith
end SmoothAlmostContactStructure
end SmoothAlmostContact

open SmoothAlmostContactStructure (Sφ Sη)

section ForgetfulProps
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
/-- Forgetful map from an almost contact metric structure to `SmoothAlmostContactStructure`. -/
def toSmoothAlmostContact (S : AlmostContactMetricStructure I M) :
    SmoothAlmostContactStructure I M where
  toAlmostContact := S.toAlmostContact; contMDiff_ξ := S.contMDiff_ξ
  contMDiff_φ_apply := S.contMDiff_φ_apply; contMDiff_η_apply _ hX := S.contMDiff_η_apply hX
/-- Pointwise agreement of `(toSmoothAlmostContact S).φ` and `S.φ`. -/
@[simp] theorem toSmoothAlmostContact_φ (S : AlmostContactMetricStructure I M) (x : M) :
    (toSmoothAlmostContact S).φ x = S.φ x := by rfl
/-- Pointwise agreement of `(toSmoothAlmostContact S).ξ` and `S.ξ`. -/
@[simp] theorem toSmoothAlmostContact_ξ (S : AlmostContactMetricStructure I M) (x : M) :
    (toSmoothAlmostContact S).ξ x = S.ξ x := by rfl
/-- Pointwise agreement of `(toSmoothAlmostContact S).η` and `S.η`. -/
@[simp] theorem toSmoothAlmostContact_η (S : AlmostContactMetricStructure I M) (x : M) :
    (toSmoothAlmostContact S).η x = S.η x := by rfl
/-- Pointwise agreement of `(toSmoothAlmostContact S).normalityTensor` and `S.normalityTensor`. -/
theorem toSmoothAlmostContact_normalityTensor (S : AlmostContactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    (toSmoothAlmostContact S).normalityTensor X Y x = S.normalityTensor X Y x := by rfl
/-- Normality of `toSmoothAlmostContact S` is equivalent to normality of `S`. -/
theorem toSmoothAlmostContact_isNormal_iff (S : AlmostContactMetricStructure I M) :
    (toSmoothAlmostContact S).IsNormal ↔ S.IsNormal := Iff.rfl
/-- On any contact metric manifold, the `1`-form `η` is a contact form (`η.IsContactForm`). -/
theorem isContactForm_etaSmoothForm_of_isContactMetric [FiniteDimensional ℝ E] [T2Space M]
    {S : AlmostContactMetricStructure I M} (hS : S.IsContactMetric) :
    (toSmoothAlmostContact S).etaSmoothForm.IsContactForm := by
  rw [TauCeti.SmoothForm.isContactForm_iff]; intro x
  refine ⟨⟨S.ξ x, by simp⟩, fun v hv hdeg ↦ ?_⟩
  obtain ⟨V, hV, hVx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v; let φv := S.φ x v
  obtain ⟨W, hW, hWx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ φv
  have hcm := (S.isContactMetric_iff_twoDEta.mp hS) hV hW x
  have hm := mextDeriv_apply_one (x := x) (φ := (toSmoothAlmostContact S).etaSmoothForm)
    (hV.contMDiffAt.mdifferentiableAt (by simp)) (hW.contMDiffAt.mdifferentiableAt (by simp))
  have h2d : S.twoDEta V W x =
      mextDeriv (toSmoothAlmostContact S).etaSmoothForm.val x ![v, φv] := by
    rw [← hVx, ← hWx, hm, S.twoDEta_def]; simp
  rw [h2d, hdeg φv (by simp [φv]), AlmostContactMetricStructure.fundamentalForm_def] at hcm
  have hηv : S.η x v = 0 := by simpa using hv
  have h2 : inner ℝ v (S.φ x (S.φ x v)) = 0 := by
    rw [hVx, hWx] at hcm; simpa only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, φv] using hcm.symm
  rw [S.φ_apply_φ, hηv, zero_smul, add_zero, inner_neg_right, neg_eq_zero] at h2
  exact inner_self_eq_zero.mp h2
end ForgetfulProps

/-! ### Poon--Wade Example 1: Generalized Almost Contact Structure from `(φ, ξ, η)` -/

section ExampleAlmostContact

/-- Pointwise Poon--Wade linear generalized almost contact structure attached to `(φ, ξ, η)`:
`Φ(X, α) = (φ X, -α ∘ φ)`, `E₊ = (ξ, 0)`, `E₋ = (0, η)`. -/
def linearOfAlmostContact {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S₀ : TauCeti.AlmostContactStructure V) : LinearGeneralizedAlmostContact V where
  toLinearMap :=
    { toFun u := (S₀.φ u.1, -(u.2.comp S₀.φ))
      map_add' _ _ := Prod.ext (map_add _ _ _) (LinearMap.ext fun _ ↦ by simp; abel)
      map_smul' _ _ := Prod.ext (map_smul _ _ _) (LinearMap.ext fun _ ↦ by simp) }
  ePlus := (S₀.ξ, 0); eMinus := (0, S₀.η)
  skew_pairing u v := by simp only [LinearMap.coe_mk, AddHom.coe_mk, generalizedPairing_apply,
    LinearMap.neg_apply, LinearMap.comp_apply]; ring
  sq_eq u := by rcases u with ⟨X, α⟩; refine Prod.ext ?_ (LinearMap.ext fun v ↦ ?_) <;>
    simp [S₀.φ_apply_φ]; ring
  pairing_ePlus_self := by simp
  pairing_eMinus_self := by simp
  pairing_ePlus_eMinus := by simp [S₀.η_ξ]

/-- Pointwise evaluation of `linearOfAlmostContact`. -/
@[simp] theorem linearOfAlmostContact_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S₀ : TauCeti.AlmostContactStructure V) (u : V × Module.Dual ℝ V) :
    linearOfAlmostContact S₀ u = (S₀.φ u.1, -(u.2.comp S₀.φ)) := by rfl

/-- `ePlus` of `linearOfAlmostContact`. -/
@[simp] theorem linearOfAlmostContact_ePlus {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S₀ : TauCeti.AlmostContactStructure V) : (linearOfAlmostContact S₀).ePlus = (S₀.ξ, 0) := by
  rfl

/-- `eMinus` of `linearOfAlmostContact`. -/
@[simp] theorem linearOfAlmostContact_eMinus {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S₀ : TauCeti.AlmostContactStructure V) : (linearOfAlmostContact S₀).eMinus = (0, S₀.η) := by
  rfl

private theorem mem_lMinus_linearOfAlmostContact_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S₀ : TauCeti.AlmostContactStructure V) (X₁ X₂ : V) (β₁ β₂ : Module.Dual ℝ V) :
    ((1 : ℂ) ⊗ₜ[ℝ] (X₁, β₁) + Complex.I ⊗ₜ[ℝ] (X₂, β₂)) ∈ (linearOfAlmostContact S₀).lMinus ↔
      (S₀.η X₁ = 0 ∧ X₂ = -S₀.φ X₁) ∧ ∀ v : V, S₀.η v = 0 → β₁ v + β₂ (S₀.φ v) = 0 := by
  rw [lMinus_def', Submodule.mem_sup]; constructor
  · rintro ⟨_, hz₁, _, hz₂, hz⟩; rcases Submodule.mem_span_singleton.mp hz₁ with ⟨c, rfl⟩
    obtain ⟨⟨X, α⟩, hker, rfl⟩ := ((linearOfAlmostContact S₀).mem_eigOneZero_iff_exists _).mp hz₂
    rw [LinearGeneralizedAlmostContact.mem_kerPair_iff] at hker
    simp only [linearOfAlmostContact_ePlus, linearOfAlmostContact_eMinus, generalizedPairing_apply,
      map_zero, LinearMap.zero_apply, zero_add, add_zero] at hker
    obtain ⟨hre, him⟩ := split_l_mem hz
    simp only [linearOfAlmostContact_eMinus, linearOfAlmostContact_apply] at hre him
    have hX₁ : X = X₁ := by simpa using congrArg Prod.fst hre
    have hX₂ : -S₀.φ X = X₂ := by simpa using congrArg Prod.fst him
    have hβ₁ : c.re • S₀.η + α = β₁ := by simpa using congrArg Prod.snd hre
    have hβ₂ : c.im • S₀.η + α.comp S₀.φ = β₂ := by simpa using congrArg Prod.snd him
    refine ⟨⟨hX₁ ▸ hker.2, by rw [← hX₂, hX₁]⟩, fun v hv ↦ ?_⟩
    rw [← hβ₁, ← hβ₂]; simp [hv, S₀.η_φ, S₀.φ_apply_φ]
  · rintro ⟨⟨hηX₁, hX₂⟩, hcov⟩
    let c : ℂ := ⟨β₁ S₀.ξ, β₂ S₀.ξ⟩; let α : Module.Dual ℝ V := β₁ - β₁ S₀.ξ • S₀.η
    have hβ₂_eq : β₂ - β₂ S₀.ξ • S₀.η = α.comp S₀.φ := by
      ext v; have h1 := hcov (S₀.φ v) (S₀.η_φ v)
      simp only [S₀.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul] at h1
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, α,
        S₀.η_φ, mul_zero, sub_zero]; linarith
    refine ⟨c • ((1 : ℂ) ⊗ₜ[ℝ] (linearOfAlmostContact S₀).eMinus),
      Submodule.mem_span_singleton.mpr ⟨c, rfl⟩,
      (1 : ℂ) ⊗ₜ[ℝ] (X₁, α) - Complex.I ⊗ₜ[ℝ] (linearOfAlmostContact S₀ (X₁, α)),
      ((linearOfAlmostContact S₀).mem_eigOneZero_iff_exists _).mpr ⟨(X₁, α), by
        rw [LinearGeneralizedAlmostContact.mem_kerPair_iff]; simp [α, S₀.η_ξ, hηX₁], rfl⟩,
      eq_of_split_l (Prod.ext (by simp) (LinearMap.ext fun v ↦ by simp [α, c]))
        (Prod.ext (by simp [hX₂]) (LinearMap.ext fun v ↦ ?_))⟩
    have hv := DFunLike.congr_fun hβ₂_eq v
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply] at hv
    simp only [Prod.snd_sub, Prod.smul_snd, linearOfAlmostContact_eMinus,
      linearOfAlmostContact_apply, sub_neg_eq_add, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, LinearMap.comp_apply]
    dsimp only [c]; linarith

private theorem mem_lPlus_linearOfAlmostContact_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S₀ : TauCeti.AlmostContactStructure V) (X₁ X₂ : V) (β₁ β₂ : Module.Dual ℝ V) :
    ((1 : ℂ) ⊗ₜ[ℝ] (X₁, β₁) + Complex.I ⊗ₜ[ℝ] (X₂, β₂)) ∈ (linearOfAlmostContact S₀).lPlus ↔
      X₂ + S₀.φ X₁ = S₀.η X₂ • S₀.ξ ∧ β₁ S₀.ξ = 0 ∧ β₂ = β₁.comp S₀.φ := by
  rw [lPlus_def', Submodule.mem_sup]; constructor
  · rintro ⟨_, hz₁, _, hz₂, hz⟩; rcases Submodule.mem_span_singleton.mp hz₁ with ⟨c, rfl⟩
    obtain ⟨⟨X, α⟩, hker, rfl⟩ := ((linearOfAlmostContact S₀).mem_eigOneZero_iff_exists _).mp hz₂
    rw [LinearGeneralizedAlmostContact.mem_kerPair_iff] at hker
    simp only [linearOfAlmostContact_ePlus, linearOfAlmostContact_eMinus, generalizedPairing_apply,
      map_zero, LinearMap.zero_apply, zero_add, add_zero] at hker
    obtain ⟨hre, him⟩ := split_l_mem hz
    simp only [linearOfAlmostContact_ePlus, linearOfAlmostContact_apply] at hre him
    have hX₁ : c.re • S₀.ξ + X = X₁ := by simpa using congrArg Prod.fst hre
    have hX₂ : c.im • S₀.ξ - S₀.φ X = X₂ := by simpa using congrArg Prod.fst him
    have hβ₁ : α = β₁ := by simpa using congrArg Prod.snd hre
    have hβ₂ : α.comp S₀.φ = β₂ := by simpa using congrArg Prod.snd him
    have hηX₂ : c.im = S₀.η X₂ := by rw [← hX₂]; simp [S₀.η_ξ, S₀.η_φ]
    refine ⟨?_, hβ₁ ▸ hker.1, by rw [← hβ₂, hβ₁]⟩
    rw [← hX₁, ← hηX₂, ← hX₂, map_add, map_smul, S₀.φ_ξ, smul_zero, zero_add]; abel
  · rintro ⟨hX, hβ₁ξ, hβ₂⟩
    let c : ℂ := ⟨S₀.η X₁, S₀.η X₂⟩; let X : V := X₁ - S₀.η X₁ • S₀.ξ
    refine ⟨c • ((1 : ℂ) ⊗ₜ[ℝ] (linearOfAlmostContact S₀).ePlus),
      Submodule.mem_span_singleton.mpr ⟨c, rfl⟩,
      (1 : ℂ) ⊗ₜ[ℝ] (X, β₁) - Complex.I ⊗ₜ[ℝ] (linearOfAlmostContact S₀ (X, β₁)),
      ((linearOfAlmostContact S₀).mem_eigOneZero_iff_exists _).mpr ⟨(X, β₁), by
        rw [LinearGeneralizedAlmostContact.mem_kerPair_iff]; simp [X, S₀.η_ξ, hβ₁ξ], rfl⟩,
      eq_of_split_l (Prod.ext (by simp [c, X]) (by simp)) (Prod.ext ?_ (by simp [hβ₂]))⟩
    have hφX : S₀.φ X = S₀.φ X₁ := by simp [X, S₀.φ_ξ]
    simp only [Prod.fst_sub, Prod.smul_fst, linearOfAlmostContact_ePlus,
      linearOfAlmostContact_apply, c]; rw [hφX, ← hX]; abel

section OfAlmostContact
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private abbrev oneSubIφ (S : SmoothAlmostContactStructure I M)
    (X : Π y : M, TangentSpace I y) : Π y : M, ℂ ⊗[ℝ] TangentSpace I y :=
  fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] X y - Complex.I ⊗ₜ[ℝ] (S.φ y (X y))

/-- The Poon--Wade generalized almost contact structure `ofAlmostContact S` induced by a smooth
metric-free almost contact structure `S` on `M`. -/
def ofAlmostContact (S : SmoothAlmostContactStructure I M) :
    AlmostGeneralizedContactStructure I M where
  atPoint x := linearOfAlmostContact (S.toAlmostContact x)
  ePlusSection := (⟨S.ξ, S.contMDiff_ξ⟩, 0); eMinusSection := (0, S.etaSmoothForm)
  ePlus_eq _ := Prod.ext rfl (LinearMap.ext fun _ ↦ by simp)
  eMinus_eq x := Prod.ext rfl (LinearMap.ext fun _ ↦ by
    simp [degreeOneEquiv_apply_apply_vec, SmoothAlmostContactStructure.η_def])
  contMDiff_toEndomorphism := by
    rw [TauCeti.Manifold.contMDiff_hom_iff (V := GeneralizedTangentFiber I M)
      (W := GeneralizedTangentFiber I M) (F := E × (E →L[ℝ] ℝ)) (G := E × (E →L[ℝ] ℝ))]
    intro s hs
    have hst : ∀ x, ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E y (s y).1) x ∧ ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
          (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := CotangentFiber I M) y (s y).2) x :=
      fun x ↦ (Bundle.contMDiffAt_totalSpace_prod_iff
        (E₁ := TangentSpace I) (E₂ := CotangentFiber I M)).mp (hs x)
    let ψ : ∀ x : M, CotangentFiber I M x :=
      fun x ↦ (-((s x).2.toLinearMap.comp (S.φ x))).toContinuousLinearMap
    have hψ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := CotangentFiber I M) x (ψ x)) := by
      rw [TauCeti.Manifold.contMDiff_hom_iff
        (V := TangentSpace I) (W := Bundle.Trivial M ℝ) (F := E) (G := ℝ)]
      intro Y hY x; rw [contMDiffAt_section_iff]
      simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply, ψ,
        LinearMap.coe_toContinuousLinearMap', LinearMap.neg_apply, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, SmoothAlmostContactStructure.φ_def] using
        (fun y ↦ (contMDiffAt_of_trivialTotalSpace
          ((hst y).2.clm_bundle_apply (S.contMDiff_φ_apply hY y))).neg) x
    have hprod : ContMDiff I (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) ∞
        (fun x ↦ TotalSpace.mk' (E × (E →L[ℝ] ℝ)) (E := GeneralizedTangentFiber I M) x
          (S.φ x (s x).1, ψ x)) :=
      fun x ↦ (Bundle.contMDiffAt_totalSpace_prod_iff
        (E₁ := TangentSpace I) (E₂ := CotangentFiber I M)).mpr
        ⟨S.contMDiff_φ_apply (fun y ↦ (hst y).1) x, hψ x⟩
    refine hprod.congr fun x ↦ TotalSpace.ext rfl (heq_of_eq ?_)
    rw [LinearGeneralizedAlmostContact.toContinuousEndomorphism_apply]
    exact Prod.ext rfl (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- Pointwise structure of `ofAlmostContact S`. -/
@[simp] theorem ofAlmostContact_atPoint (S : SmoothAlmostContactStructure I M) (x : M) :
    (ofAlmostContact S).atPoint x = linearOfAlmostContact (S.toAlmostContact x) := by rfl

/-- `ePlusSection` of `ofAlmostContact S`. -/
@[simp] theorem ofAlmostContact_ePlusSection (S : SmoothAlmostContactStructure I M) :
    (ofAlmostContact S).ePlusSection = (⟨S.ξ, S.contMDiff_ξ⟩, 0) := by rfl

/-- `eMinusSection` of `ofAlmostContact S`. -/
@[simp] theorem ofAlmostContact_eMinusSection (S : SmoothAlmostContactStructure I M) :
    (ofAlmostContact S).eMinusSection = (0, S.etaSmoothForm) := by rfl

/-- The associated `1`-form of `ofAlmostContact S` is `S.etaSmoothForm`. -/
theorem ofAlmostContact_etaForm (S : SmoothAlmostContactStructure I M) :
    (ofAlmostContact S).etaForm = S.etaSmoothForm := by
  rw [AlmostGeneralizedContactStructure.etaForm_def, ofAlmostContact_ePlusSection,
    ofAlmostContact_eMinusSection, zero_add]

/-- The Courant bracket of `E₊ = (ξ, 0)` and `E₋ = (0, η)` in `ofAlmostContact S` equals
`(0, ι_ξ dη)`. -/
theorem courantBracket_ePlus_eMinus_ofAlmostContact (S : SmoothAlmostContactStructure I M) :
    courantBracket (ofAlmostContact S).ePlusSection (ofAlmostContact S).eMinusSection =
      (0, (mextDerivₗ I 1 S.etaSmoothForm).interior ⟨S.ξ, S.contMDiff_ξ⟩) := by
  have hpair : courantPairing (ofAlmostContact S).ePlusSection
      (ofAlmostContact S).eMinusSection = 1 := by
    ext x; rw [courantPairing_apply, ofAlmostContact_ePlusSection, ofAlmostContact_eMinusSection]
    change (0 : SmoothForm I M ℝ 1).val x ![0] + S.etaSmoothForm.val x ![S.ξ x] = 1
    have hz0 : ((0 : SmoothForm I M ℝ 1).val x ![0]) = 0 := rfl
    rw [hz0, zero_add, S.etaSmoothForm_apply, S.η_ξ]
  have h1c (y : M) (w : TangentSpace I y) : mvfderiv I (⇑(1 : C^∞⟮I, M; ℝ⟯)) y w = 0 := by
    change mvfderiv I (fun _ ↦ (1 : ℝ)) y w = 0; rw [mvfderiv_const, zero_apply]
  have hm0 (c : C^∞⟮I, M; ℝ⟯) (hc : ∀ y w, mvfderiv I c y w = 0) :
      mextDerivₗ I 0 (SmoothForm.ofFunction c) = 0 := degreeOneEquiv.injective
    (by ext y u; rw [SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, hc]; simp)
  have hdiff : courantDiffLift (I := I) (1 : C^∞⟮I, M; ℝ⟯) = 0 := by
    rw [courantDiffLift_def, hm0 1 h1c]; rfl
  rw [courantBracket_def, hpair, hdiff, smul_zero, sub_zero]; ext x v
  · simp
  · simp only [dorfmanBracket_snd, ofAlmostContact_ePlusSection, ofAlmostContact_eMinusSection,
      map_zero, SmoothForm.interior_zero, sub_zero, SmoothForm.lieDeriv_eq_interior_mextDeriv_add,
      SmoothForm.add_toRoughForm, Pi.add_apply, add_apply]
    have hconst : S.etaSmoothForm.interior ⟨S.ξ, S.contMDiff_ξ⟩ =
        SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯) := by
      ext y u; have hu : Matrix.vecCons (S.ξ y) u = ![S.ξ y] := by ext i; fin_cases i; rfl
      rw [SmoothForm.interior_apply, show (⟨S.ξ, S.contMDiff_ξ⟩ : VSec I M) y = S.ξ y from rfl,
        hu, S.etaSmoothForm_apply, S.η_ξ, Subsingleton.elim u 0]
      exact (congrFun (SmoothForm.ofFunction_apply_zero (1 : C^∞⟮I, M; ℝ⟯)) y).symm
    rw [hconst, hm0 1 h1c]; simp

private theorem courantBracket_ePlus_eMinus_eq_zero_of (S : SmoothAlmostContactStructure I M)
    (h : ∀ (V : VSec I M) (x : M), S.n4 V x = 0) :
    courantBracket (ofAlmostContact S).ePlusSection (ofAlmostContact S).eMinusSection = 0 := by
  rw [courantBracket_ePlus_eMinus_ofAlmostContact]; ext x v
  · simp
  · have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, SmoothForm.interior_apply]
    obtain ⟨V, hV, hVx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 0)
    rw [show (⟨S.ξ, S.contMDiff_ξ⟩ : VSec I M) x = S.ξ x from rfl,
      show Matrix.vecCons (S.ξ x) ![v 0] = ![S.ξ x, V x] from by ext i; fin_cases i <;> simp [hVx],
      mextDerivₗ_apply, SmoothForm.mextDeriv_apply_one (x := x) (S.mdiffAt_ξ x)
        (hV.contMDiffAt.mdifferentiableAt (by simp)),
      show (fun y ↦ S.etaSmoothForm.val y ![S.ξ y]) = fun _ ↦ (1 : ℝ) from
        funext fun y ↦ by simp [S.η_ξ], mvfderiv_const, zero_apply, sub_zero]
    have hV0 := h ⟨V, hV⟩ x
    rw [SmoothAlmostContactStructure.n4] at hV0
    change _ = (0 : SmoothForm I M ℝ 1).val x ![v 0]
    simpa [S.etaSmoothForm_apply] using hV0

private theorem evalAt_ofAlmostContact_lMinus_iff (S : SmoothAlmostContactStructure I M)
    (s : ComplexGeneralizedSection I M) (x : M) :
    s.evalAt x ∈ ((ofAlmostContact S).atPoint x).lMinus ↔
      (S.η x (s.1.1 x) = 0 ∧ s.2.1 x = -S.φ x (s.1.1 x)) ∧ ∀ v : TangentSpace I x,
        S.η x v = 0 → degreeOneEquiv s.1.2 x v + degreeOneEquiv s.2.2 x (S.φ x v) = 0 := by
  rw [evalAt_def', ofAlmostContact_atPoint]
  exact mem_lMinus_linearOfAlmostContact_iff (S.toAlmostContact x) _ _ _ _

private theorem evalAt_ofAlmostContact_lPlus_iff (S : SmoothAlmostContactStructure I M)
    (s : ComplexGeneralizedSection I M) (x : M) :
    s.evalAt x ∈ ((ofAlmostContact S).atPoint x).lPlus ↔
      s.2.1 x + S.φ x (s.1.1 x) = S.η x (s.2.1 x) • S.ξ x ∧
        degreeOneEquiv s.1.2 x (S.ξ x) = 0 ∧
        ∀ v : TangentSpace I x, degreeOneEquiv s.2.2 x v = degreeOneEquiv s.1.2 x (S.φ x v) := by
  rw [evalAt_def', ofAlmostContact_atPoint]
  have h := mem_lPlus_linearOfAlmostContact_iff (S.toAlmostContact x) (s.1.1 x) (s.2.1 x)
    (degreeOneEquiv s.1.2 x).toLinearMap (degreeOneEquiv s.2.2 x).toLinearMap
  simpa only [LinearMap.ext_iff, LinearMap.coe_toContinuousLinearMap',
    ContinuousLinearMap.coe_coe, LinearMap.comp_apply, SmoothAlmostContactStructure.φ_def,
    SmoothAlmostContactStructure.ξ_def, SmoothAlmostContactStructure.η_def] using h

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem complexMlieBracket_one_sub_I_phi (S : SmoothAlmostContactStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    complexMlieBracket I (oneSubIφ S X) (oneSubIφ S Y) x =
      (1 : ℂ) ⊗ₜ[ℝ] (mlieBracket I X Y x - mlieBracket I (Sφ S X) (Sφ S Y) x) -
        Complex.I ⊗ₜ[ℝ] (mlieBracket I X (Sφ S Y) x + mlieBracket I (Sφ S X) Y x) := by
  rw [show oneSubIφ S X = fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] X y + Complex.I ⊗ₜ[ℝ] ((-Sφ S X) y) from
      funext fun y ↦ by simp only [oneSubIφ, sub_eq_add_neg, ← TensorProduct.tmul_neg]; rfl,
    show oneSubIφ S Y = fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] Y y + Complex.I ⊗ₜ[ℝ] ((-Sφ S Y) y) from
      funext fun y ↦ by simp only [oneSubIφ, sub_eq_add_neg, ← TensorProduct.tmul_neg]; rfl,
    complexMlieBracket_one_tmul_add_I_tmul]
  simp only [mlieBracket_neg_left, mlieBracket_neg_right, neg_neg, TensorProduct.tmul_add,
    TensorProduct.tmul_neg]; module

omit [T2Space M] in
private theorem complexMlieBracket_real_smul_left
    {Z₁ W : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {f : M → ℝ} {x : M} (hf : MDiffAt f x)
    (hre₁ : MDiffAt (T% fun y ↦ realPart (TangentSpace I y) (Z₁ y)) x)
    (him₁ : MDiffAt (T% fun y ↦ imaginaryPart (TangentSpace I y) (Z₁ y)) x) :
    complexMlieBracket I (fun y ↦ (f y : ℂ) • Z₁ y) W x = (f x : ℂ) • complexMlieBracket I Z₁ W x
      - ((mvfderiv I f x (realPart (TangentSpace I x) (W x)) : ℂ) + Complex.I *
        (mvfderiv I f x (imaginaryPart (TangentSpace I x) (W x)) : ℂ)) • Z₁ x := by
  have hre : (fun y ↦ realPart (TangentSpace I y) ((f y : ℂ) • Z₁ y)) =
      f • fun y ↦ realPart (TangentSpace I y) (Z₁ y) :=
    funext fun y ↦ by rw [Complex.coe_smul, map_smul]; rfl
  have him : (fun y ↦ imaginaryPart (TangentSpace I y) ((f y : ℂ) • Z₁ y)) =
      f • fun y ↦ imaginaryPart (TangentSpace I y) (Z₁ y) :=
    funext fun y ↦ by rw [Complex.coe_smul, map_smul]; rfl
  have hre_c (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).re = a := by simp
  have him_c (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).im = b := by simp
  apply complexification_ext
  · rw [realPart_complexMlieBracket, hre, him, mlieBracket_smul_left hf hre₁,
      mlieBracket_smul_left hf him₁]
    simp only [map_sub, TauCeti.realPart_smul, Complex.ofReal_re, Complex.ofReal_im, hre_c, him_c,
      zero_smul, sub_zero, realPart_complexMlieBracket]; module
  · rw [imaginaryPart_complexMlieBracket, hre, him, mlieBracket_smul_left hf hre₁,
      mlieBracket_smul_left hf him₁]
    simp only [map_sub, TauCeti.imaginaryPart_smul, Complex.ofReal_re, Complex.ofReal_im, hre_c,
      him_c, zero_smul, imaginaryPart_complexMlieBracket]; module

omit [T2Space M] in
private theorem complexMlieBracket_real_smul_right
    {Z W₁ : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {g : M → ℝ} {x : M} (hg : MDiffAt g x)
    (hre₁ : MDiffAt (T% fun y ↦ realPart (TangentSpace I y) (W₁ y)) x)
    (him₁ : MDiffAt (T% fun y ↦ imaginaryPart (TangentSpace I y) (W₁ y)) x) :
    complexMlieBracket I Z (fun y ↦ (g y : ℂ) • W₁ y) x = (g x : ℂ) • complexMlieBracket I Z W₁ x
      + ((mvfderiv I g x (realPart (TangentSpace I x) (Z x)) : ℂ) + Complex.I *
        (mvfderiv I g x (imaginaryPart (TangentSpace I x) (Z x)) : ℂ)) • W₁ x := by
  rw [complexMlieBracket_swap_apply, complexMlieBracket_real_smul_left hg hre₁ him₁,
    complexMlieBracket_swap_apply (Z := W₁) (W := Z) (x := x)]; module

omit [T2Space M] in
private theorem complexMlieBracket_sum_left {ι : Type*} (s : Finset ι)
    (F : ι → Π y : M, ℂ ⊗[ℝ] TangentSpace I y) (W : Π y : M, ℂ ⊗[ℝ] TangentSpace I y) {x : M}
    (hF : ∀ i ∈ s, MDiffAt (T% fun y ↦ realPart (TangentSpace I y) (F i y)) x ∧
      MDiffAt (T% fun y ↦ imaginaryPart (TangentSpace I y) (F i y)) x) :
    complexMlieBracket I (fun y ↦ ∑ i ∈ s, F i y) W x =
      ∑ i ∈ s, complexMlieBracket I (F i) W x := by
  classical
  have hsum_md (G : ι → Π y : M, TangentSpace I y) (t : Finset ι)
      (hG : ∀ i ∈ t, MDiffAt (T% (G i)) x) : MDiffAt (T% fun y ↦ ∑ i ∈ t, G i y) x := by
    induction t using Finset.induction with
    | empty =>
      have h0 : ContMDiff I I.tangent ∞
          (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) y (0 : TangentSpace I y)) :=
        contMDiff_zeroSection ℝ (IB := I) (fun y : M ↦ TangentSpace I y)
      simpa [Finset.sum_empty] using h0.contMDiffAt.mdifferentiableAt (by simp)
    | @insert a t ha ih =>
      have hfn : (T% fun y ↦ ∑ i ∈ insert a t, G i y) =
          (T% fun y ↦ G a y + ∑ i ∈ t, G i y) :=
        funext fun y ↦ congrArg (TotalSpace.mk' E y) (Finset.sum_insert ha)
      rw [hfn]
      exact mdifferentiableAt_add_section (hG a (Finset.mem_insert_self a t))
        (ih fun i hi ↦ hG i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    apply complexification_ext <;> simp [realPart_complexMlieBracket,
      imaginaryPart_complexMlieBracket, show (fun _ : M ↦ (0 : TangentSpace I _)) = 0 from rfl]
  | @insert a s ha ih =>
    have ha' := hF a (Finset.mem_insert_self a s)
    have hre_md : MDiffAt (T% fun y ↦ realPart (TangentSpace I y) (∑ i ∈ s, F i y)) x := by
      have hfn : (T% fun y ↦ realPart (TangentSpace I y) (∑ i ∈ s, F i y)) =
          (T% fun y ↦ ∑ i ∈ s, realPart (TangentSpace I y) (F i y)) :=
        funext fun y ↦
          congrArg (TotalSpace.mk' E y) (map_sum (TauCeti.realPart (TangentSpace I y)) _ _)
      rw [hfn]
      exact hsum_md (fun i y ↦ realPart (TangentSpace I y) (F i y)) s
        (fun i hi ↦ (hF i (Finset.mem_insert_of_mem hi)).1)
    have him_md : MDiffAt (T% fun y ↦ imaginaryPart (TangentSpace I y) (∑ i ∈ s, F i y)) x := by
      have hfn : (T% fun y ↦ imaginaryPart (TangentSpace I y) (∑ i ∈ s, F i y)) =
          (T% fun y ↦ ∑ i ∈ s, imaginaryPart (TangentSpace I y) (F i y)) :=
        funext fun y ↦
          congrArg (TotalSpace.mk' E y) (map_sum (TauCeti.imaginaryPart (TangentSpace I y)) _ _)
      rw [hfn]
      exact hsum_md (fun i y ↦ imaginaryPart (TangentSpace I y) (F i y)) s
        (fun i hi ↦ (hF i (Finset.mem_insert_of_mem hi)).2)
    rw [show (fun y ↦ ∑ i ∈ insert a s, F i y) = F a + (fun y ↦ ∑ i ∈ s, F i y) from
        funext fun y ↦ Finset.sum_insert ha,
      complexMlieBracket_add_left (I := I) (W := W) (x := x) ha'.1 ha'.2 hre_md him_md,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

omit [T2Space M] in
private theorem complexMlieBracket_sum_right {ι : Type*} (s : Finset ι)
    (Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y) (G : ι → Π y : M, ℂ ⊗[ℝ] TangentSpace I y) {x : M}
    (hG : ∀ j ∈ s, MDiffAt (T% fun y ↦ realPart (TangentSpace I y) (G j y)) x ∧
      MDiffAt (T% fun y ↦ imaginaryPart (TangentSpace I y) (G j y)) x) :
    complexMlieBracket I Z (fun y ↦ ∑ j ∈ s, G j y) x =
      ∑ j ∈ s, complexMlieBracket I Z (G j) x := by
  rw [complexMlieBracket_swap_apply, complexMlieBracket_sum_left s G Z hG, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (complexMlieBracket_swap_apply (Z := Z) (W := G j) x).symm

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem mdifferentiableOn_one_sub_I_phi (S : SmoothAlmostContactStructure I M)
    {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) :
    MDiff[Set.univ] (T% fun y ↦ realPart (TangentSpace I y) (oneSubIφ S X y)) ∧
      MDiff[Set.univ] (T% fun y ↦ imaginaryPart (TangentSpace I y) (oneSubIφ S X y)) := by
  rw [show (T% fun y ↦ realPart (TangentSpace I y) (oneSubIφ S X y)) = T% X from
      funext fun y ↦ congrArg (TotalSpace.mk' E y) (by simp [oneSubIφ]),
    show (T% fun y ↦ imaginaryPart (TangentSpace I y) (oneSubIφ S X y)) =
      (T% fun y ↦ -S.φ y (X y)) from
      funext fun y ↦ congrArg (TotalSpace.mk' E y) (by simp [oneSubIφ])]
  exact ⟨(hX.mdifferentiable (by simp)).mdifferentiableOn,
    ((S.contMDiff_φ_apply hX).neg_section.mdifferentiable (by simp)).mdifferentiableOn⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem dOneZero_bracket_mem (S : SmoothAlmostContactStructure I M)
    (hD : TauCeti.IsInvolutiveComplexDistribution I S.dOneZero)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hηX : ∀ y, S.η y (X y) = 0) (hηY : ∀ y, S.η y (Y y) = 0) (x : M) :
    complexMlieBracket I (oneSubIφ S X) (oneSubIφ S Y) x ∈ S.dOneZero x :=
  (TauCeti.isInvolutiveComplexDistribution_iff.mp hD) isOpen_univ
    (mdifferentiableOn_one_sub_I_phi S hX).1 (mdifferentiableOn_one_sub_I_phi S hX).2
    (mdifferentiableOn_one_sub_I_phi S hY).1 (mdifferentiableOn_one_sub_I_phi S hY).2
    (fun y _ ↦ (S.mem_dOneZero_iff_exists y _).mpr ⟨X y, hηX y, rfl⟩)
    (fun y _ ↦ (S.mem_dOneZero_iff_exists y _).mpr ⟨Y y, hηY y, rfl⟩) x (Set.mem_univ x)

private theorem isInvolutiveComplexDistribution_dOneZero_of_bracket_mem
    (S : SmoothAlmostContactStructure I M)
    (hmem : ∀ ⦃X Y : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
      (∀ y, S.η y (X y) = 0) → (∀ y, S.η y (Y y) = 0) →
      ∀ x, complexMlieBracket I (oneSubIφ S X) (oneSubIφ S Y) x ∈ S.dOneZero x) :
    TauCeti.IsInvolutiveComplexDistribution I S.dOneZero := by
  rw [TauCeti.isInvolutiveComplexDistribution_iff]
  intro U hU Z W hZre _ hWre _ hZD hWD x hxU
  let e := trivializationAt E (TangentSpace I) x; let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b le_rfl hx
  let E₀ : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y :=
    fun i y ↦ F i y - S.η y (F i y) • S.ξ y
  have hE₀ : ∀ i, CMDiff ∞ (T% (E₀ i)) := fun i ↦
    (hF i).sub_section ((S.contMDiff_η_apply (hF i)).smul_section S.contMDiff_ξ)
  have hηE₀ : ∀ i y, S.η y (E₀ i y) = 0 := fun i y ↦ by simp [E₀, S.η_ξ]
  let Zb := fun i ↦ oneSubIφ S (E₀ i)
  have hZb_reg : ∀ i, MDiffAt (T% fun y ↦ realPart (TangentSpace I y) (Zb i y)) x ∧
      MDiffAt (T% fun y ↦ imaginaryPart (TangentSpace I y) (Zb i y)) x := fun i ↦
    ⟨(mdifferentiableOn_one_sub_I_phi S (hE₀ i)).1 x (Set.mem_univ x),
     (mdifferentiableOn_one_sub_I_phi S (hE₀ i)).2 x (Set.mem_univ x)⟩
  have hZb_mem : ∀ i y, Zb i y ∈ S.dOneZero y := fun i y ↦
    (S.mem_dOneZero_iff_exists y _).mpr ⟨E₀ i y, hηE₀ i y, rfl⟩
  have hEv (V : Π y : M, ℂ ⊗[ℝ] TangentSpace I y) (hVD : ∀ y ∈ U, V y ∈ S.dOneZero y) :
      ∀ᶠ y in 𝓝 x, V y = ∑ i, (e.localFrameCoeff I b i y (realPart (TangentSpace I y) (V y)) : ℂ) •
        Zb i y := by
    filter_upwards [hU.mem_nhds hxU, e.open_baseSet.mem_nhds hx, hFeq]
      with y hyU hyb hyF
    obtain ⟨u, hu, hVu⟩ := (S.mem_dOneZero_iff_exists y _).mp (hVD y hyU)
    set X : TangentSpace I y := realPart (TangentSpace I y) (V y)
    have hXu : X = u := by simpa [X] using congrArg (realPart (TangentSpace I y)) hVu
    have hXsum : X = ∑ i, e.localFrameCoeff I b i y X • F i y := by
      dsimp only [X]
      conv_lhs =>
        rw [e.eq_sum_localFrameCoeff_smul (I := I) (b := b)
          (s := fun z ↦ realPart (TangentSpace I z) (V z)) hyb]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hyF i]
    have hX₀ : X = ∑ i, e.localFrameCoeff I b i y X • E₀ i y := by
      have hηX : S.η y X = 0 := hXu ▸ hu
      have hηsum : ∑ i, (e.localFrameCoeff I b i y X * S.η y (F i y)) • S.ξ y = 0 := by
        rw [← Finset.sum_smul]
        have hcoeff : ∑ i, e.localFrameCoeff I b i y X * S.η y (F i y) = 0 := by
          rw [← hηX]; conv_rhs => rw [hXsum, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
        rw [hcoeff, zero_smul]
      simp only [E₀, smul_sub, smul_smul, Finset.sum_sub_distrib, hηsum, sub_zero]
      exact hXsum
    have hφX : S.φ y X = ∑ i, e.localFrameCoeff I b i y X • S.φ y (E₀ i y) := by
      nth_rw 1 [hX₀]; rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (S.φ y).map_smul _ _
    rw [hVu, ← hXu]; nth_rw 1 [hφX]; nth_rw 1 [hX₀]
    simp only [Zb, oneSubIφ, smul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      Finset.sum_sub_distrib, TensorProduct.tmul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← TensorProduct.smul_tmul, Complex.real_smul, mul_one]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← TensorProduct.smul_tmul, Complex.real_smul]
  let f := fun i y ↦ e.localFrameCoeff I b i y (realPart (TangentSpace I y) (Z y))
  let g := fun i y ↦ e.localFrameCoeff I b i y (realPart (TangentSpace I y) (W y))
  have hf (i) : MDiffAt (f i) x :=
    mdifferentiableAt_localFrameCoeff b hx (hZre.mdifferentiableAt (hU.mem_nhds hxU)) i
  have hg (i) : MDiffAt (g i) x :=
    mdifferentiableAt_localFrameCoeff b hx (hWre.mdifferentiableAt (hU.mem_nhds hxU)) i
  have hsc (c : Fin (Module.finrank ℝ E) → M → ℝ) (hc : ∀ i, MDiffAt (c i) x)
      (i : Fin (Module.finrank ℝ E)) (_ : i ∈ Finset.univ) :
      MDiffAt (T% fun y ↦ realPart (TangentSpace I y) ((c i y : ℂ) • Zb i y)) x ∧
        MDiffAt (T% fun y ↦ imaginaryPart (TangentSpace I y) ((c i y : ℂ) • Zb i y)) x :=
    ⟨((hc i).smul_section (hZb_reg i).1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ TotalSpace.ext rfl (heq_of_eq (by
          dsimp only; rw [Complex.coe_smul, map_smul]; rfl))),
     ((hc i).smul_section (hZb_reg i).2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ TotalSpace.ext rfl (heq_of_eq (by
          dsimp only; rw [Complex.coe_smul, map_smul]; rfl)))⟩
  rw [complexMlieBracket_congr (hEv Z hZD) (hEv W hWD)]
  change complexMlieBracket I (fun y ↦ ∑ i, (f i y : ℂ) • Zb i y)
    (fun y ↦ ∑ j, (g j y : ℂ) • Zb j y) x ∈ S.dOneZero x
  rw [complexMlieBracket_sum_left Finset.univ _ _ (hsc f hf)]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [complexMlieBracket_sum_right Finset.univ _ _ (hsc g hg)]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [complexMlieBracket_real_smul_left (hf i) (hZb_reg i).1 (hZb_reg i).2]
  refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ (hZb_mem i x))
  rw [complexMlieBracket_real_smul_right (hg j) (hZb_reg j).1 (hZb_reg j).2]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem (hE₀ i) (hE₀ j) (hηE₀ i) (hηE₀ j) x))
    (Submodule.smul_mem _ _ (hZb_mem j x))

private def negPhiSec (S : SmoothAlmostContactStructure I M)
    (X : Π y : M, TangentSpace I y) (hX : CMDiff ∞ (T% X)) : ComplexGeneralizedSection I M :=
  ((⟨X, hX⟩, 0), (⟨fun y ↦ -S.φ y (X y), (S.contMDiff_φ_apply hX).neg_section⟩, 0))

omit [T2Space M] in
private theorem negPhiSec_bracket_fst (S : SmoothAlmostContactStructure I M)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    (complexCourantBracket (negPhiSec S X hX) (negPhiSec S Y hY)).1.1 x =
      mlieBracket I X Y x - mlieBracket I (Sφ S X) (Sφ S Y) x := by
  simp only [complexCourantBracket_fst, Prod.fst_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    courantBracket_fst, LieAlgebroid.tangent_bracket_apply]
  change mlieBracket I X Y x -
      mlieBracket I (-Sφ S X) (-Sφ S Y) x =
    mlieBracket I X Y x - mlieBracket I (Sφ S X) (Sφ S Y) x
  rw [mlieBracket_neg_left, mlieBracket_neg_right, neg_neg]

omit [T2Space M] in
private theorem negPhiSec_bracket_snd (S : SmoothAlmostContactStructure I M)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    (complexCourantBracket (negPhiSec S X hX) (negPhiSec S Y hY)).2.1 x =
      -(mlieBracket I X (Sφ S Y) x + mlieBracket I (Sφ S X) Y x) := by
  simp only [complexCourantBracket_snd, Prod.fst_add, ContMDiffSection.coe_add, Pi.add_apply,
    courantBracket_fst, LieAlgebroid.tangent_bracket_apply]
  change mlieBracket I X (-Sφ S Y) x + mlieBracket I (-Sφ S X) Y x =
    -(mlieBracket I X (Sφ S Y) x + mlieBracket I (Sφ S X) Y x)
  rw [mlieBracket_neg_right, mlieBracket_neg_left]; abel

private theorem complexMlieBracket_dOneZero_mem_of_isLMinusClosed
    (S : SmoothAlmostContactStructure I M) (hL : (ofAlmostContact S).IsLMinusClosed)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hηX : ∀ y, S.η y (X y) = 0) (hηY : ∀ y, S.η y (Y y) = 0) (x : M) :
    complexMlieBracket I (oneSubIφ S X) (oneSubIφ S Y) x ∈ S.dOneZero x := by
  have hs₁ : ∀ y, (negPhiSec S X hX).evalAt y ∈ ((ofAlmostContact S).atPoint y).lMinus := fun y ↦
    (evalAt_ofAlmostContact_lMinus_iff S _ y).mpr ⟨⟨hηX y, rfl⟩, fun _ _ ↦ by simp [negPhiSec]⟩
  have hs₂ : ∀ y, (negPhiSec S Y hY).evalAt y ∈ ((ofAlmostContact S).atPoint y).lMinus := fun y ↦
    (evalAt_ofAlmostContact_lMinus_iff S _ y).mpr ⟨⟨hηY y, rfl⟩, fun _ _ ↦ by simp [negPhiSec]⟩
  have hbr := (evalAt_ofAlmostContact_lMinus_iff S
    (complexCourantBracket (negPhiSec S X hX) (negPhiSec S Y hY)) x).mp
    ((isLMinusClosed_iff' (ofAlmostContact S)).mp hL hs₁ hs₂ x)
  rw [S.mem_dOneZero_iff_exists, complexMlieBracket_one_sub_I_phi S X Y x]
  refine ⟨(complexCourantBracket (negPhiSec S X hX) (negPhiSec S Y hY)).1.1 x, hbr.1.1, ?_⟩
  have hre := negPhiSec_bracket_fst S hX hY x
  have him := neg_inj.mp ((negPhiSec_bracket_snd S hX hY x).symm.trans hbr.1.2)
  rw [hre] at him; rw [hre, him]

private theorem isLMinusClosed_vec_cov (S : SmoothAlmostContactStructure I M)
    (hD : TauCeti.IsInvolutiveComplexDistribution I S.dOneZero) {X : VSec I M}
    (hηX : ∀ y, S.η y (X y) = 0) (γ₁ γ₂ : SmoothForm I M ℝ 1) (hγ : ∀ y (v : TangentSpace I y),
      S.η y v = 0 → degreeOneEquiv γ₁ y v + degreeOneEquiv γ₂ y (S.φ y v) = 0) :
    let s₁ : ComplexGeneralizedSection I M :=
      ((X, 0), (⟨fun y ↦ -S.φ y (X y), (S.contMDiff_φ_apply X.contMDiff).neg_section⟩, 0))
    let s₂ : ComplexGeneralizedSection I M := ((0, γ₁), (0, γ₂))
    ∀ x, (complexCourantBracket s₁ s₂).evalAt x ∈ ((ofAlmostContact S).atPoint x).lMinus := by
  intro s₁ s₂ x; rw [evalAt_ofAlmostContact_lMinus_iff]
  refine ⟨⟨by simp [s₁, s₂, complexCourantBracket_fst, courantBracket_fst],
    by simp [s₁, s₂, complexCourantBracket_fst, complexCourantBracket_snd, courantBracket_fst]⟩,
    fun v hv ↦ ?_⟩
  obtain ⟨V₀, hV₀, hV₀x⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  let V : VSec I M := ⟨fun y ↦ V₀ y - S.η y (V₀ y) • S.ξ y,
    hV₀.sub_section ((S.contMDiff_η_apply hV₀).smul_section S.contMDiff_ξ)⟩
  let φX : VSec I M := ⟨Sφ S X, S.contMDiff_φ_apply X.contMDiff⟩
  let U : VSec I M := ⟨Sφ S V, S.contMDiff_φ_apply V.contMDiff⟩
  have hφX_coe : (φX : Π y : M, TangentSpace I y) = Sφ S X := rfl
  have hU_coe : (U : Π y : M, TangentSpace I y) = Sφ S V := rfl
  have hVx : V x = v := by simp [V, hV₀x, hv]
  have hηV : ∀ y, S.η y (V y) = 0 := fun y ↦ by simp [V, S.η_ξ]
  have hbr := dOneZero_bracket_mem S hD X.contMDiff V.contMDiff hηX hηV x
  rw [complexMlieBracket_one_sub_I_phi S X V x] at hbr
  obtain ⟨A, hηA, hbr_eq⟩ := (S.mem_dOneZero_iff_exists x _).mp hbr
  have hA_eq : A = mlieBracket I X V x - mlieBracket I φX U x := by
    have hre := congrArg (realPart (TangentSpace I x)) hbr_eq
    rw [hφX_coe, hU_coe]; simpa using hre.symm
  have hφA : S.φ x A = mlieBracket I X U x + mlieBracket I φX V x := by
    have him := congrArg (imaginaryPart (TangentSpace I x)) hbr_eq
    rw [hφX_coe, hU_coe]; exact neg_inj.mp (by simpa using him.symm)
  have h12 (W : VSec I M) (hηW : ∀ y, S.η y (W y) = 0) :
      (fun y ↦ ev1 γ₁ W y + ev1 γ₂ (Sφ S W) y) = 0 := funext fun y ↦ hγ y (W y) (hηW y)
  have h21 (W : VSec I M) (hηW : ∀ y, S.η y (W y) = 0) :
      (fun y ↦ ev1 γ₁ (Sφ S W) y - ev1 γ₂ W y) = 0 := funext fun y ↦ by
    have h := hγ y (S.φ y (W y)) (S.η_φ y (W y))
    dsimp only [ev1, Sφ] at h ⊢
    simp only [S.φ_apply_φ, hηW y, zero_smul, add_zero, map_neg, Pi.zero_apply] at h ⊢; linarith
  have hd1 := mvfderiv_add_zero (mdiffAt_form1 γ₁ V x) (mdiffAt_form1 γ₂ U x) (h12 V hηV) (X x)
  have hd2 := mvfderiv_sub_zero (mdiffAt_form1 γ₁ U x) (mdiffAt_form1 γ₂ V x) (h21 V hηV) (φX x)
  have hd3 := mvfderiv_add_zero (mdiffAt_form1 γ₁ X x) (mdiffAt_form1 γ₂ φX x) (h12 X hηX) (V x)
  have hd4 := mvfderiv_sub_zero (mdiffAt_form1 γ₁ φX x) (mdiffAt_form1 γ₂ X x) (h21 X hηX) (U x)
  have hγA := hγ x A hηA; rw [hφA, hA_eq, map_sub, map_add] at hγA
  have hnegφ : (⟨fun y ↦ -S.φ y (X y), (S.contMDiff_φ_apply X.contMDiff).neg_section⟩ :
      VSec I M) = -φX := rfl
  have h_mf (γ : SmoothForm I M ℝ 1) (W : VSec I M) :
      mvfderiv I (ev1 γ (-φX)) x (W x) = -mvfderiv I (ev1 γ φX) x (W x) := by
    rw [show ev1 γ (-φX) = -ev1 γ φX from funext fun y ↦ by simp, mvfderiv_neg, neg_apply]
  simp only [complexCourantBracket_fst, complexCourantBracket_snd, s₁, s₂, hnegφ, Prod.snd_sub,
    Prod.snd_add, map_sub, map_add, ContMDiffSection.coe_sub, ContMDiffSection.coe_add,
    Pi.sub_apply, Pi.add_apply, sub_apply, add_apply]
  have hc1 := courantBracket_fst_snd_snd X γ₁ V x
  have hc2 := courantBracket_fst_snd_snd (-φX) γ₂ V x
  have hc3 := courantBracket_fst_snd_snd X γ₂ U x
  have hc4 := courantBracket_fst_snd_snd (-φX) γ₁ U x
  dsimp only [ev1] at hc1 hc2 hc3 hc4
  rw [← hVx, show S.φ x (V x) = U x from rfl, hc1, hc2, hc3, hc4]
  simp only [ContMDiffSection.coe_neg, Pi.neg_apply, map_neg, h_mf, mlieBracket_neg_left]; linarith

private theorem isLMinusClosed_vec_vec (S : SmoothAlmostContactStructure I M)
    (hD : TauCeti.IsInvolutiveComplexDistribution I S.dOneZero) {X Y : VSec I M}
    (hηX : ∀ y, S.η y (X y) = 0) (hηY : ∀ y, S.η y (Y y) = 0) (x : M) :
    (complexCourantBracket (negPhiSec S X X.contMDiff) (negPhiSec S Y Y.contMDiff)).evalAt x ∈
      ((ofAlmostContact S).atPoint x).lMinus := by
  have hbr := dOneZero_bracket_mem S hD X.contMDiff Y.contMDiff hηX hηY x
  rw [complexMlieBracket_one_sub_I_phi S X Y x] at hbr
  obtain ⟨A, hηA, hbr_eq⟩ := (S.mem_dOneZero_iff_exists x _).mp hbr
  have hre : mlieBracket I X Y x - mlieBracket I (Sφ S X) (Sφ S Y) x = A := by
    simpa using congrArg (realPart (TangentSpace I x)) hbr_eq
  have him : mlieBracket I X (Sφ S Y) x + mlieBracket I (Sφ S X) Y x = S.φ x A :=
    neg_inj.mp (by simpa using congrArg (imaginaryPart (TangentSpace I x)) hbr_eq)
  rw [evalAt_ofAlmostContact_lMinus_iff]
  have h1 : (complexCourantBracket (negPhiSec S X X.contMDiff)
      (negPhiSec S Y Y.contMDiff)).1.1 x = A := by rw [negPhiSec_bracket_fst, hre]
  have h2 : (complexCourantBracket (negPhiSec S X X.contMDiff)
      (negPhiSec S Y Y.contMDiff)).2.1 x = -S.φ x A := by rw [negPhiSec_bracket_snd, him]
  refine ⟨⟨h1 ▸ hηA, by rw [h1, h2]⟩, fun _ _ ↦ ?_⟩
  simp [complexCourantBracket_fst, complexCourantBracket_snd, negPhiSec, courantBracket_fst_zero]

/-- Characterization of `L⁻`-involutivity for `ofAlmostContact S` (Poon--Wade):
`(ofAlmostContact S).IsLMinusClosed` iff `D^{(1,0)} = S.dOneZero` is involutive. -/
theorem isLMinusClosed_ofAlmostContact_iff (S : SmoothAlmostContactStructure I M) :
    (ofAlmostContact S).IsLMinusClosed ↔ TauCeti.IsInvolutiveComplexDistribution I S.dOneZero := by
  rw [isLMinusClosed_iff']; constructor
  · exact fun hL ↦ isInvolutiveComplexDistribution_dOneZero_of_bracket_mem S fun _ _ hX hY hηX
      hηY x ↦ complexMlieBracket_dOneZero_mem_of_isLMinusClosed S hL hX hY hηX hηY x
  · intro hD s₁ s₂ hs₁ hs₂ x
    have hm1 := fun y ↦ (evalAt_ofAlmostContact_lMinus_iff S s₁ y).mp (hs₁ y)
    have hm2 := fun y ↦ (evalAt_ofAlmostContact_lMinus_iff S s₂ y).mp (hs₂ y)
    have h₁ : s₁.2.1 = (negPhiSec S s₁.1.1 s₁.1.1.contMDiff).2.1 := by ext y; exact (hm1 y).1.2
    have h₂ : s₂.2.1 = (negPhiSec S s₂.1.1 s₂.1.1.contMDiff).2.1 := by ext y; exact (hm2 y).1.2
    refine complexCourantBracket_split_mem s₁ s₂ ?_ ?_ ?_
    · rw [show ((s₁.1.1, 0), (s₁.2.1, 0)) = negPhiSec S s₁.1.1 s₁.1.1.contMDiff from
          Prod.ext (Prod.ext rfl rfl) (Prod.ext h₁ rfl),
        show ((s₂.1.1, 0), (s₂.2.1, 0)) = negPhiSec S s₂.1.1 s₂.1.1.contMDiff from
          Prod.ext (Prod.ext rfl rfl) (Prod.ext h₂ rfl)]
      exact isLMinusClosed_vec_vec S hD (fun y ↦ (hm1 y).1.1) (fun y ↦ (hm2 y).1.1) x
    · rw [h₁]
      exact isLMinusClosed_vec_cov S hD (fun y ↦ (hm1 y).1.1) s₂.1.2 s₂.2.2
        (fun y ↦ (hm2 y).2) x
    · rw [h₂]
      exact isLMinusClosed_vec_cov S hD (fun y ↦ (hm2 y).1.1) s₁.1.2 s₁.2.2
        (fun y ↦ (hm1 y).2) x

omit [T2Space M] in
private theorem n3_proj_eq_zero_of_phi_normality (S : SmoothAlmostContactStructure I M)
    (hφN : ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.φ x (S.normalityTensor X Y x) = 0)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.φ x (S.n3 Y x) = 0 ∧ S.n3 Y x = S.η x (S.n3 Y x) • S.ξ x := by
  let Y₀ := fun y ↦ Y y - S.η y (Y y) • S.ξ y
  have hY₀ : CMDiff ∞ (T% Y₀) :=
    hY.sub_section ((S.contMDiff_η_apply hY).smul_section S.contMDiff_ξ)
  have hηY₀ : ∀ y, S.η y (Y₀ y) = 0 := fun y ↦ by simp [Y₀, S.η_ξ]
  have hN := hφN S.contMDiff_ξ_sec hY₀ x
  rw [S.normalityTensor_ξ_left hηY₀ x, map_add, map_neg, map_smul, S.φ_ξ, smul_zero, add_zero,
    neg_eq_zero, S.φ_apply_φ] at hN
  have hφ0 : S.φ x (S.n3 Y₀ x) = 0 := by
    have h1 := congrArg (S.φ x) hN
    simp only [map_add, map_neg, map_smul, S.φ_ξ, smul_zero, add_zero, neg_eq_zero, map_zero] at h1
    exact h1
  have hφ3 : S.φ x (S.n3 Y x) = 0 := by
    have hY₀_md : MDiffAt (T% Y₀) x := (hY₀.contMDiffAt (x := x)).mdifferentiableAt (by simp)
    have hSηξ_md : MDiffAt (T% (Sη S Y • S.ξ)) x :=
      ((S.contMDiff_η_apply hY).smul_section S.contMDiff_ξ).contMDiffAt.mdifferentiableAt (by simp)
    rw [SmoothAlmostContactStructure.n3,
      show Sφ S Y = Sφ S Y₀ from funext fun y ↦ by simp [Y₀, S.φ_ξ],
      show Y = Y₀ + Sη S Y • S.ξ from funext fun y ↦ by simp [Y₀],
      mlieBracket_add_right hY₀_md hSηξ_md,
      mlieBracket_smul_right (S.mdiffAt_η hY x) (S.mdiffAt_ξ x), mlieBracket_self, smul_zero,
      add_zero]
    simp only [map_sub, map_add, map_smul, S.φ_ξ, smul_zero, add_zero]
    rw [← map_sub]
    change S.φ x (S.n3 Y₀ x) = 0
    exact hφ0
  refine ⟨hφ3, ?_⟩
  have h2 := congrArg (S.φ x) hφ3; rw [S.φ_apply_φ, map_zero, neg_add_eq_zero] at h2; exact h2

omit [T2Space M] in
private theorem phi_mlieBracket_xi_phi (S : SmoothAlmostContactStructure I M)
    (hφN : ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.φ x (S.normalityTensor X Y x) = 0)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    S.φ x (mlieBracket I S.ξ (Sφ S X) x) =
      -mlieBracket I S.ξ X x + S.η x (mlieBracket I S.ξ X x) • S.ξ x := by
  have h := (n3_proj_eq_zero_of_phi_normality S hφN hX x).1
  rw [SmoothAlmostContactStructure.n3, map_sub, S.φ_apply_φ, sub_eq_zero] at h
  exact h

omit [T2Space M] in
private theorem mlieBracket_lPlus_left (S : SmoothAlmostContactStructure I M)
    {X Y W : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    {x : M} (h : ∀ y, Y y = -S.φ y (X y) + S.η y (Y y) • S.ξ y) :
    mlieBracket I Y W x = -mlieBracket I (Sφ S X) W x +
      S.η x (Y x) • mlieBracket I S.ξ W x - mvfderiv I (Sη S Y) x (W x) • S.ξ x := by
  have hneg : MDiffAt (T% (-(Sφ S X))) x := mdifferentiableAt_neg_section (S.mdiffAt_φ hX x)
  conv_lhs => rw [show Y = -(Sφ S X) + (Sη S Y) • S.ξ from funext h]
  rw [mlieBracket_add_left hneg ((S.mdiffAt_η hY x).smul_section (S.mdiffAt_ξ x)),
    mlieBracket_neg_left, mlieBracket_smul_left (S.mdiffAt_η hY x) (S.mdiffAt_ξ x)]
  module

omit [T2Space M] in
private theorem mlieBracket_lPlus_right (S : SmoothAlmostContactStructure I M)
    {Z X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (h : ∀ y, Y y = -S.φ y (X y) + S.η y (Y y) • S.ξ y) :
    mlieBracket I Z Y x = -mlieBracket I Z (Sφ S X) x +
      S.η x (Y x) • mlieBracket I Z S.ξ x + mvfderiv I (Sη S Y) x (Z x) • S.ξ x := by
  rw [mlieBracket_swap_apply, mlieBracket_lPlus_left S hX hY h,
    mlieBracket_swap_apply (V := Sφ S X), mlieBracket_swap_apply (V := S.ξ)]; module

private theorem isLPlusClosed_vec_vec (S : SmoothAlmostContactStructure I M)
    (hφN : ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.φ x (S.normalityTensor X Y x) = 0)
    (s₁ s₂ : ComplexGeneralizedSection I M)
    (hs₁ : ∀ y, s₁.evalAt y ∈ ((ofAlmostContact S).atPoint y).lPlus)
    (hs₂ : ∀ y, s₂.evalAt y ∈ ((ofAlmostContact S).atPoint y).lPlus) :
    let s₁v : ComplexGeneralizedSection I M := ((s₁.1.1, 0), (s₁.2.1, 0))
    let s₂v : ComplexGeneralizedSection I M := ((s₂.1.1, 0), (s₂.2.1, 0))
    ∀ x, (complexCourantBracket s₁v s₂v).evalAt x ∈ ((ofAlmostContact S).atPoint x).lPlus := by
  intro s₁v s₂v x; rw [evalAt_ofAlmostContact_lPlus_iff]
  refine ⟨?_, by simp [complexCourantBracket_fst, s₁v, s₂v, courantBracket_fst_zero], fun v ↦
    by simp [complexCourantBracket_fst, complexCourantBracket_snd, s₁v, s₂v,
      courantBracket_fst_zero]⟩
  let X₁ : Π y : M, TangentSpace I y := s₁.1.1; let X₂ : Π y : M, TangentSpace I y := s₂.1.1
  have hX₁d := s₁.1.1.contMDiff; have hX₂d := s₂.1.1.contMDiff
  have h₁ : ∀ y, s₁.2.1 y = -S.φ y (X₁ y) + S.η y (s₁.2.1 y) • S.ξ y := fun y ↦ by
    have h := ((evalAt_ofAlmostContact_lPlus_iff S s₁ y).mp (hs₁ y)).1; rw [← h]; abel
  have h₂ : ∀ y, s₂.2.1 y = -S.φ y (X₂ y) + S.η y (s₂.2.1 y) • S.ξ y := fun y ↦ by
    have h := ((evalAt_ofAlmostContact_lPlus_iff S s₂ y).mp (hs₂ y)).1; rw [← h]; abel
  have hN1 := hφN hX₁d hX₂d x
  rw [S.normalityTensor_def, S.nijenhuisTorsion_def] at hN1
  simp only [map_add, map_sub, map_neg, map_smul, S.φ_ξ, smul_zero, add_zero,
    S.φ_apply_φ] at hN1
  have htarget : ∃ c : ℝ, (complexCourantBracket s₁v s₂v).2.1 x +
      S.φ x ((complexCourantBracket s₁v s₂v).1.1 x) = c • S.ξ x := by
    simp only [complexCourantBracket_fst, complexCourantBracket_snd, s₁v, s₂v,
      courantBracket_fst_zero, Prod.fst_sub, Prod.fst_add, ContMDiffSection.coe_sub,
      ContMDiffSection.coe_add, Pi.sub_apply, Pi.add_apply, LieAlgebroid.tangent_bracket_apply]
    rw [mlieBracket_lPlus_left S hX₁d s₁.2.1.contMDiff h₁,
      mlieBracket_lPlus_left S hX₁d s₁.2.1.contMDiff h₁,
      mlieBracket_lPlus_right S hX₂d s₂.2.1.contMDiff h₂,
      mlieBracket_lPlus_right S hX₂d s₂.2.1.contMDiff h₂,
      mlieBracket_lPlus_right S hX₂d s₂.2.1.contMDiff h₂,
      mlieBracket_self S.ξ x, mlieBracket_swap_apply (V := Sφ S X₁) (W := S.ξ),
      mlieBracket_swap_apply (V := X₁) (W := S.ξ)]
    simp only [map_add, map_sub, map_neg, map_smul, S.φ_ξ, smul_zero, add_zero, sub_zero]
    rw [phi_mlieBracket_xi_phi S hφN hX₁d x, phi_mlieBracket_xi_phi S hφN hX₂d x]
    refine ⟨S.η x (s₁.2.1 x) * S.η x (mlieBracket I S.ξ X₂ x) -
        S.η x (s₂.2.1 x) * S.η x (mlieBracket I S.ξ X₁ x) +
        (mvfderiv I (Sη S s₂.2.1) x (X₁ x) - mvfderiv I (Sη S s₁.2.1) x (X₂ x)) -
        (S.η x (mlieBracket I (Sφ S X₁) X₂ x) + S.η x (mlieBracket I X₁ (Sφ S X₂) x)), ?_⟩
    rw [← sub_eq_zero, ← neg_zero, ← hN1]; module
  rcases htarget with ⟨c, hc⟩
  have hη_eq : S.η x ((complexCourantBracket s₁v s₂v).2.1 x) = c := by
    simpa [map_add, S.η_φ, add_zero, map_smul, S.η_ξ, smul_eq_mul, mul_one] using
      congrArg (S.η x) hc
  rw [hc, hη_eq]

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma isLPlusClosed_vec_cov_br_V (S : SmoothAlmostContactStructure I M)
    (hφN : ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.φ x (S.normalityTensor X Y x) = 0)
    (X₁ Vs φVs : VSec I M) (hφVs : (φVs : Π y : M, TangentSpace I y) = Sφ S Vs)
    (γ₁ γ₂ : SmoothForm I M ℝ 1) (hγξ : ∀ y, degreeOneEquiv γ₁ y (S.ξ y) = 0)
    (hγφ : ∀ y (w : TangentSpace I y), degreeOneEquiv γ₂ y w = degreeOneEquiv γ₁ y (S.φ y w))
    (x : M) :
    degreeOneEquiv γ₁ x (mlieBracket I (Sφ S X₁) Vs x) +
      degreeOneEquiv γ₁ x (mlieBracket I X₁ φVs x) -
      degreeOneEquiv γ₂ x (mlieBracket I X₁ Vs x) +
      degreeOneEquiv γ₂ x (mlieBracket I (Sφ S X₁) φVs x) = 0 := by
  have hN1 := hφN X₁.contMDiff Vs.contMDiff x
  rw [S.normalityTensor_def, S.nijenhuisTorsion_def, S.twoDEta_def] at hN1
  simp only [map_add, map_sub, map_smul, S.φ_ξ, smul_zero, add_zero, S.φ_apply_φ] at hN1
  have hγN1 := congrArg (degreeOneEquiv γ₁ x) hN1
  simp only [map_zero, map_sub, map_add, map_neg, map_smul, smul_eq_mul, hγξ x, mul_zero,
    add_zero, ← hγφ x] at hγN1
  rw [hφVs]; change degreeOneEquiv γ₁ x (mlieBracket I (fun y ↦ S.φ y (X₁ y)) Vs x) +
    degreeOneEquiv γ₁ x (mlieBracket I X₁ (fun y ↦ S.φ y (Vs y)) x) -
    degreeOneEquiv γ₂ x (mlieBracket I X₁ Vs x) +
    degreeOneEquiv γ₂ x (mlieBracket I (fun y ↦ S.φ y (X₁ y)) (fun y ↦ S.φ y (Vs y)) x) = 0
  linarith

omit [T2Space M] in
private lemma isLPlusClosed_vec_cov_sub_ξ (S : SmoothAlmostContactStructure I M)
    (hφN : ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.φ x (S.normalityTensor X Y x) = 0)
    (Vs φVs : VSec I M) (hφVs : (φVs : Π y : M, TangentSpace I y) = Sφ S Vs)
    (γ₁ γ₂ : SmoothForm I M ℝ 1) (hγξ : ∀ y, degreeOneEquiv γ₁ y (S.ξ y) = 0)
    (hγφ : ∀ y (w : TangentSpace I y), degreeOneEquiv γ₂ y w = degreeOneEquiv γ₁ y (S.φ y w))
    (x : M) :
    degreeOneEquiv γ₁ x (mlieBracket I S.ξ Vs x) +
      degreeOneEquiv γ₂ x (mlieBracket I S.ξ φVs x) = 0 := by
  have hN3 := (n3_proj_eq_zero_of_phi_normality S hφN φVs.contMDiff x).2
  have hbr2 : mlieBracket I S.ξ (Sφ S φVs) x = -mlieBracket I S.ξ Vs x +
      mvfderiv I (Sη S Vs) x (S.ξ x) • S.ξ x := by
    have hSφ2 : (Sφ S φVs : Π y : M, TangentSpace I y) = -Vs + Sη S Vs • S.ξ := funext fun y ↦
      by change S.φ y (φVs y) = _; rw [hφVs]; exact S.φ_apply_φ y (Vs y)
    have hnegV : MDiffAt (T% (-Vs : Π y : M, TangentSpace I y)) x :=
      mdifferentiableAt_neg_section (mdiffAt_sec Vs x)
    rw [hSφ2, mlieBracket_add_right hnegV ((S.mdiffAt_η Vs.contMDiff x).smul_section
        (S.mdiffAt_ξ x)), mlieBracket_neg_right, mlieBracket_smul_right
        (S.mdiffAt_η Vs.contMDiff x) (S.mdiffAt_ξ x), mlieBracket_self, smul_zero, add_zero]
  have hγN3 := congrArg (degreeOneEquiv γ₁ x) hN3
  change degreeOneEquiv γ₁ x (mlieBracket I S.ξ (Sφ S φVs) x -
    S.φ x (mlieBracket I S.ξ φVs x)) = degreeOneEquiv γ₁ x (S.η x _ • S.ξ x) at hγN3
  rw [hbr2] at hγN3
  simp only [map_sub, map_add, map_neg, map_smul, smul_eq_mul, hγξ x, mul_zero, add_zero,
    ← hγφ x] at hγN3; linarith

private lemma isLPlusClosed_vec_cov_apply (S : SmoothAlmostContactStructure I M)
    (hφN : ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.φ x (S.normalityTensor X Y x) = 0)
    (X₁ Y₁ : VSec I M) (γ₁ γ₂ : SmoothForm I M ℝ 1)
    (h₁ : ∀ y, Y₁ y = -S.φ y (X₁ y) + S.η y (Y₁ y) • S.ξ y)
    (hγξ : ∀ y, degreeOneEquiv γ₁ y (S.ξ y) = 0)
    (hγφ : ∀ y (w : TangentSpace I y), degreeOneEquiv γ₂ y w = degreeOneEquiv γ₁ y (S.φ y w))
    (x : M) (v : TangentSpace I x) :
    degreeOneEquiv (courantBracket (X₁, (0 : SmoothForm I M ℝ 1)) (0, γ₂) +
      courantBracket (Y₁, (0 : SmoothForm I M ℝ 1)) (0, γ₁)).2 x v =
    degreeOneEquiv (courantBracket (X₁, (0 : SmoothForm I M ℝ 1)) (0, γ₁) -
      courantBracket (Y₁, (0 : SmoothForm I M ℝ 1)) (0, γ₂)).2 x (S.φ x v) := by
  obtain ⟨V, hV, hVx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  let Vs : VSec I M := ⟨V, hV⟩; let φVs : VSec I M := ⟨Sφ S Vs, S.contMDiff_φ_apply Vs.contMDiff⟩
  have hγ₂ξ : ∀ y, degreeOneEquiv γ₂ y (S.ξ y) = 0 := fun y ↦ by
    rw [hγφ y (S.ξ y), S.φ_ξ, map_zero]
  have hγ₂_pos : ev1 γ₂ Y₁ = ev1 γ₁ X₁ := funext fun y ↦ by
    dsimp only [ev1]; rw [h₁ y, hγφ y]
    simp only [map_add, map_neg, map_smul, map_zero, smul_eq_mul, S.φ_apply_φ, S.φ_ξ,
      hγξ y, mul_zero, neg_neg, add_zero]
  have hγ₁_Y₁ : ev1 γ₁ Y₁ = -ev1 γ₂ X₁ := funext fun y ↦ by
    dsimp only [ev1]; rw [h₁ y]
    simp only [map_add, map_neg, map_smul, smul_eq_mul, hγξ y, mul_zero, add_zero,
      ← hγφ y (X₁ y), Pi.neg_apply]
  have hm_Y₁ (W : VSec I M) : mlieBracket I Y₁ W x = -mlieBracket I (Sφ S X₁) W x +
      Sη S Y₁ x • mlieBracket I S.ξ W x - mvfderiv I (Sη S Y₁) x (W x) • S.ξ x :=
    mlieBracket_lPlus_left S X₁.contMDiff Y₁.contMDiff h₁
  have hV2 : ev1 γ₂ Vs = ev1 γ₁ φVs := funext fun y ↦ hγφ y (Vs y)
  have hφV2 : ev1 γ₂ φVs = -ev1 γ₁ Vs := funext fun y ↦ by
    change degreeOneEquiv γ₂ y (S.φ y (Vs y)) = -degreeOneEquiv γ₁ y (Vs y)
    rw [hγφ y (S.φ y (Vs y)), S.φ_apply_φ]
    simp only [map_add, map_neg, map_smul, smul_eq_mul, hγξ y, mul_zero, add_zero]
  have hbr_V := isLPlusClosed_vec_cov_br_V S hφN X₁ Vs φVs rfl γ₁ γ₂ hγξ hγφ x
  have hsub_ξ := isLPlusClosed_vec_cov_sub_ξ S hφN Vs φVs rfl γ₁ γ₂ hγξ hγφ x
  have hmul_ξ : Sη S Y₁ x * degreeOneEquiv γ₁ x (mlieBracket I S.ξ Vs x) +
      Sη S Y₁ x * degreeOneEquiv γ₂ x (mlieBracket I S.ξ φVs x) = 0 := by
    rw [← mul_add, hsub_ξ, mul_zero]
  have hbr_Y₁_V : degreeOneEquiv γ₁ x (mlieBracket I Y₁ Vs x) = -degreeOneEquiv γ₁ x
      (mlieBracket I (Sφ S X₁) Vs x) + Sη S Y₁ x * degreeOneEquiv γ₁ x (mlieBracket I S.ξ Vs x) :=
    by rw [hm_Y₁ Vs]; simp only [map_sub, map_add, map_neg, map_smul, smul_eq_mul, hγξ x,
      mul_zero, sub_zero]
  have hbr_Y₁_φV : degreeOneEquiv γ₂ x (mlieBracket I Y₁ φVs x) = -degreeOneEquiv γ₂ x
      (mlieBracket I (Sφ S X₁) φVs x) + Sη S Y₁ x * degreeOneEquiv γ₂ x
        (mlieBracket I S.ξ φVs x) :=
    by rw [hm_Y₁ φVs]; simp only [map_sub, map_add, map_neg, map_smul, smul_eq_mul, hγ₂ξ x,
      mul_zero, sub_zero]
  rw [Prod.snd_add, Prod.snd_sub, map_add, map_sub, ContMDiffSection.coe_add,
    ContMDiffSection.coe_sub, Pi.add_apply, Pi.sub_apply, add_apply, sub_apply, ← hVx]
  change (degreeOneEquiv (courantBracket (X₁, 0) (0, γ₂)).2 x) (Vs x) +
      (degreeOneEquiv (courantBracket (Y₁, 0) (0, γ₁)).2 x) (Vs x) =
    (degreeOneEquiv (courantBracket (X₁, 0) (0, γ₁)).2 x) (φVs x) -
      (degreeOneEquiv (courantBracket (Y₁, 0) (0, γ₂)).2 x) (φVs x)
  have hc1 := courantBracket_fst_snd_snd X₁ γ₂ Vs x
  have hc2 := courantBracket_fst_snd_snd Y₁ γ₁ Vs x
  have hc3 := courantBracket_fst_snd_snd X₁ γ₁ φVs x
  have hc4 := courantBracket_fst_snd_snd Y₁ γ₂ φVs x
  dsimp only [ev1] at hc1 hc2 hc3 hc4
  rw [hc1, hc2, hc3, hc4, hV2, hφV2, hγ₁_Y₁, hγ₂_pos, hbr_Y₁_V, hbr_Y₁_φV, mvfderiv_neg,
    mvfderiv_neg, neg_apply, neg_apply,
    show ev1 γ₂ X₁ = ev1 γ₁ (Sφ S X₁) from funext fun y ↦ hγφ y (X₁ y)]; linarith

private theorem isLPlusClosed_vec_cov (S : SmoothAlmostContactStructure I M)
    (hφN : ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.φ x (S.normalityTensor X Y x) = 0)
    (s₁ s₂ : ComplexGeneralizedSection I M)
    (hs₁ : ∀ y, s₁.evalAt y ∈ ((ofAlmostContact S).atPoint y).lPlus)
    (hs₂ : ∀ y, s₂.evalAt y ∈ ((ofAlmostContact S).atPoint y).lPlus) :
    let s₁v : ComplexGeneralizedSection I M := ((s₁.1.1, 0), (s₁.2.1, 0))
    let s₂c : ComplexGeneralizedSection I M := ((0, s₂.1.2), (0, s₂.2.2))
    ∀ x, (complexCourantBracket s₁v s₂c).evalAt x ∈ ((ofAlmostContact S).atPoint x).lPlus := by
  intro s₁v s₂c x; rw [evalAt_ofAlmostContact_lPlus_iff]
  let X₁ := s₁.1.1; let γ₁ := s₂.1.2; let γ₂ := s₂.2.2
  have h₁ : ∀ y, s₁.2.1 y = -S.φ y (X₁ y) + S.η y (s₁.2.1 y) • S.ξ y := fun y ↦ by
    have h := ((evalAt_ofAlmostContact_lPlus_iff S s₁ y).mp (hs₁ y)).1; rw [← h]; abel
  have hγξ : ∀ y, degreeOneEquiv γ₁ y (S.ξ y) = 0 := fun y ↦
    ((evalAt_ofAlmostContact_lPlus_iff S s₂ y).mp (hs₂ y)).2.1
  have hγφ : ∀ y (w : TangentSpace I y), degreeOneEquiv γ₂ y w = degreeOneEquiv γ₁ y (S.φ y w) :=
    fun y w ↦ ((evalAt_ofAlmostContact_lPlus_iff S s₂ y).mp (hs₂ y)).2.2 w
  have hγ₂ξ : ∀ y, degreeOneEquiv γ₂ y (S.ξ y) = 0 := fun y ↦ by
    rw [hγφ y (S.ξ y), S.φ_ξ, map_zero]
  have hγ₂_pos : ev1 γ₂ s₁.2.1 = ev1 γ₁ X₁ := funext fun y ↦ by
    dsimp only [ev1]; rw [h₁ y, hγφ y]
    simp only [map_add, map_neg, map_smul, map_zero, smul_eq_mul, S.φ_apply_φ, S.φ_ξ,
      hγξ y, mul_zero, neg_neg, add_zero]
  have hm_ξ := mlieBracket_lPlus_left S X₁.contMDiff s₁.2.1.contMDiff h₁ (W := S.ξ) (x := x)
  have hξ_coe : (⇑(⟨S.ξ, S.contMDiff_ξ⟩ : VSec I M)) = S.ξ := rfl
  have hbr_ξ : degreeOneEquiv γ₁ x (mlieBracket I X₁ S.ξ x) -
      degreeOneEquiv γ₂ x (mlieBracket I s₁.2.1 S.ξ x) = 0 := by
    rw [hm_ξ, mlieBracket_self, smul_zero, add_zero, hγφ x, map_sub, map_neg, map_smul, S.φ_ξ,
      smul_zero, sub_zero, mlieBracket_swap_apply (V := Sφ S X₁), mlieBracket_swap_apply (V := X₁),
      (S.φ x).map_neg, phi_mlieBracket_xi_phi S hφN X₁.contMDiff x]
    simp only [map_add, map_neg, map_smul, smul_eq_mul, hγξ x, mul_zero, add_zero]; ring
  refine ⟨by simp [s₁v, s₂c, complexCourantBracket_fst, complexCourantBracket_snd,
      courantBracket_fst], ?_, fun v ↦ ?_⟩
  · simp only [complexCourantBracket_fst, s₁v, s₂c, Prod.snd_sub, map_sub,
      ContMDiffSection.coe_sub, Pi.sub_apply, sub_apply]
    have hc1 := courantBracket_fst_snd_snd X₁ γ₁ ⟨S.ξ, S.contMDiff_ξ⟩ x
    have hc2 := courantBracket_fst_snd_snd s₁.2.1 γ₂ ⟨S.ξ, S.contMDiff_ξ⟩ x
    dsimp only [ev1] at hc1 hc2; rw [hξ_coe] at hc1 hc2
    change (degreeOneEquiv (courantBracket (X₁, 0) (0, γ₁)).2 x) (S.ξ x) -
      (degreeOneEquiv (courantBracket (s₁.2.1, 0) (0, γ₂)).2 x) (S.ξ x) = 0
    rw [hc1, hc2, show ev1 γ₁ S.ξ = 0 from funext hγξ,
      show ev1 γ₂ S.ξ = 0 from funext hγ₂ξ, mvfderiv_zero]
    simp only [zero_apply, zero_sub]; rw [hγ₂_pos]; linarith
  · rw [complexCourantBracket_snd, complexCourantBracket_fst]; dsimp only [s₁v, s₂c]
    exact isLPlusClosed_vec_cov_apply S hφN X₁ s₁.2.1 γ₁ γ₂ h₁ hγξ hγφ x v

/-- Characterization of `L⁺`-involutivity for `ofAlmostContact S` (Poon--Wade):
`(ofAlmostContact S).IsLPlusClosed` iff `φ ∘ N^(1) = 0` on all smooth vector fields. -/
theorem isLPlusClosed_ofAlmostContact_iff (S : SmoothAlmostContactStructure I M) :
    (ofAlmostContact S).IsLPlusClosed ↔ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.φ x (S.normalityTensor X Y x) = 0 := by
  rw [isLPlusClosed_iff']; constructor
  · intro hL X Y hX hY x; let s₁ := negPhiSec S X hX; let s₂ := negPhiSec S Y hY
    have hs₁ : ∀ y, s₁.evalAt y ∈ ((ofAlmostContact S).atPoint y).lPlus := fun y ↦
      (evalAt_ofAlmostContact_lPlus_iff S s₁ y).mpr
        ⟨by change -S.φ y (X y) + S.φ y (X y) = S.η y (-S.φ y (X y)) • S.ξ y; simp [S.η_φ],
         by simp [s₁, negPhiSec], fun _ ↦ by simp [s₁, negPhiSec]⟩
    have hs₂ : ∀ y, s₂.evalAt y ∈ ((ofAlmostContact S).atPoint y).lPlus := fun y ↦
      (evalAt_ofAlmostContact_lPlus_iff S s₂ y).mpr
        ⟨by change -S.φ y (Y y) + S.φ y (Y y) = S.η y (-S.φ y (Y y)) • S.ξ y; simp [S.η_φ],
         by simp [s₂, negPhiSec], fun _ ↦ by simp [s₂, negPhiSec]⟩
    have hbr := ((evalAt_ofAlmostContact_lPlus_iff S (complexCourantBracket s₁ s₂) x).mp
      (hL hs₁ hs₂ x)).1
    let A := mlieBracket I X Y x - mlieBracket I (Sφ S X) (Sφ S Y) x
    let B := mlieBracket I X (Sφ S Y) x + mlieBracket I (Sφ S X) Y x
    rw [negPhiSec_bracket_fst S hX hY x, negPhiSec_bracket_snd S hX hY x] at hbr
    have hB : S.φ x B = -A + S.η x A • S.ξ x := by
      have hB0 : B = S.φ x A + S.η x B • S.ξ x := by
        change -B + S.φ x A = S.η x (-B) • S.ξ x at hbr; rw [map_neg, neg_smul] at hbr
        rw [← sub_eq_zero]; linear_combination (norm := module) -hbr
      have hφB := congrArg (S.φ x) hB0
      simp only [map_add, map_smul, S.φ_ξ, smul_zero, add_zero, S.φ_apply_φ] at hφB; exact hφB
    have hN : S.normalityTensor X Y x =
        (S.η x (mlieBracket I X Y x) - S.η x A + S.twoDEta X Y x) • S.ξ x := by
      have hφsum : S.φ x (mlieBracket I (Sφ S X) Y x) + S.φ x (mlieBracket I X (Sφ S Y) x) =
          -A + S.η x A • S.ξ x := by rw [← map_add, add_comm]; exact hB
      rw [S.normalityTensor_def, S.nijenhuisTorsion_def, S.φ_apply_φ, ← sub_eq_zero]
      linear_combination (norm := module) -hφsum
    rw [hN, map_smul, S.φ_ξ, smul_zero]
  · exact fun hφN s₁ s₂ hs₁ hs₂ x ↦ complexCourantBracket_split_mem s₁ s₂
      (isLPlusClosed_vec_vec S hφN s₁ s₂ hs₁ hs₂ x)
      (isLPlusClosed_vec_cov S hφN s₁ s₂ hs₁ hs₂ x)
      (isLPlusClosed_vec_cov S hφN s₂ s₁ hs₂ hs₁ x)

/-- Normality of `ofAlmostContact S` is equivalent to classical normality `S.IsNormal`. -/
theorem isNormal_ofAlmostContact_iff (S : SmoothAlmostContactStructure I M) :
    (ofAlmostContact S).IsNormal ↔ S.IsNormal := by
  rw [AlmostGeneralizedContactStructure.isNormal_iff, isLPlusClosed_ofAlmostContact_iff,
    isLMinusClosed_ofAlmostContact_iff]; constructor
  · rintro ⟨hφN, hD, hE⟩ X Y hX hY x
    have hN_proj : S.normalityTensor X Y x = S.η x (S.normalityTensor X Y x) • S.ξ x := by
      have h := congrArg (S.φ x) (hφN hX hY x); rw [S.φ_apply_φ, map_zero, neg_add_eq_zero] at h
      exact h
    have hηN : S.η x (S.normalityTensor X Y x) =
        S.η x (mlieBracket I (Sφ S X) (Sφ S Y) x) + S.twoDEta X Y x := by
      rw [S.normalityTensor_def, S.nijenhuisTorsion_def]; simp [S.η_φ, S.η_ξ]
    let fX := Sη S X; let fY := Sη S Y
    let X₀ := fun y ↦ X y - fX y • S.ξ y; let Y₀ := fun y ↦ Y y - fY y • S.ξ y
    have hX₀ : CMDiff ∞ (T% X₀) :=
      hX.sub_section ((S.contMDiff_η_apply hX).smul_section S.contMDiff_ξ)
    have hY₀ : CMDiff ∞ (T% Y₀) :=
      hY.sub_section ((S.contMDiff_η_apply hY).smul_section S.contMDiff_ξ)
    have hηX₀ : ∀ y, S.η y (X₀ y) = 0 := fun y ↦ by simp [X₀, fX, S.η_ξ]
    have hηY₀ : ∀ y, S.η y (Y₀ y) = 0 := fun y ↦ by simp [Y₀, fY, S.η_ξ]
    have hφX : Sφ S X = Sφ S X₀ := funext fun y ↦ by simp [X₀, S.φ_ξ]
    have hφY : Sφ S Y = Sφ S Y₀ := funext fun y ↦ by simp [Y₀, S.φ_ξ]
    obtain ⟨A, hηA, hbr_eq⟩ :=
      (S.mem_dOneZero_iff_exists x _).mp (dOneZero_bracket_mem S hD hX₀ hY₀ hηX₀ hηY₀ x)
    have hre := congrArg (realPart (TangentSpace I x)) hbr_eq
    simp only [complexMlieBracket_one_sub_I_phi, map_sub, realPart_tmul, Complex.one_re, one_smul,
      Complex.I_re, zero_smul, sub_zero] at hre
    have hιξ (Z : Π y : M, TangentSpace I y) :
        mextDeriv S.etaSmoothForm.val x ![S.ξ x, Z x] = 0 := by
      rw [courantBracket_ePlus_eMinus_ofAlmostContact S] at hE
      have h := congrArg (fun p : GeneralizedTangentSection I M ↦ p.2.val x ![Z x]) hE
      rw [SmoothForm.interior_apply, mextDerivₗ_apply] at h
      change mextDeriv S.etaSmoothForm.val x ![S.ξ x, Z x] =
        (0 : SmoothForm I M ℝ 1).val x ![Z x] at h
      simpa using h
    have hm (U V : Π y : M, TangentSpace I y) (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) :
        S.twoDEta U V x = mextDeriv S.etaSmoothForm.val x ![U x, V x] := by
      rw [SmoothForm.mextDeriv_apply_one (x := x) (hU.contMDiffAt.mdifferentiableAt (by simp))
        (hV.contMDiffAt.mdifferentiableAt (by simp)), S.twoDEta_def]; simp
    have h2d_eq : mextDeriv S.etaSmoothForm.val x ![X x, Y x] =
        mextDeriv S.etaSmoothForm.val x ![X₀ x, Y₀ x] := by
      let β := (mextDerivₗ I 1 S.etaSmoothForm).bilinFormAt x
      have hbil (u v) : mextDeriv S.etaSmoothForm.val x ![u, v] = β u v := by
        simp [β, SmoothForm.bilinFormAt_apply, eval₂_apply, mextDerivₗ_apply]
      rw [hbil, show X x = X₀ x + fX x • S.ξ x from by simp [X₀],
        show Y x = Y₀ x + fY x • S.ξ x from by simp [Y₀]]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hbil]
      have h1 : β (X₀ x) (S.ξ x) = 0 := by rw [← hbil, mextDeriv_apply_swap]; simp [hιξ X₀]
      simp [h1, (hbil _ _).symm.trans (hιξ Y₀), (hbil _ _).symm.trans (hιξ S.ξ)]
    have h2d₀ : S.twoDEta X₀ Y₀ x = -S.η x (mlieBracket I X₀ Y₀ x) := by
      rw [S.twoDEta_def, show (fun y ↦ S.η y (Y₀ y)) = fun _ ↦ (0 : ℝ) from funext hηY₀,
        show (fun y ↦ S.η y (X₀ y)) = fun _ ↦ (0 : ℝ) from funext hηX₀, mvfderiv_const]; simp
    rw [hN_proj, hηN, hm X Y hX hY, h2d_eq, ← hm X₀ Y₀ hX₀ hY₀, h2d₀, hφX, hφY]
    have hη_sub : S.η x (mlieBracket I (Sφ S X₀) (Sφ S Y₀) x) + -S.η x (mlieBracket I X₀ Y₀ x) =
        0 := by have h := congrArg (S.η x) hre; rw [map_sub, hηA] at h; linarith
    rw [hη_sub, zero_smul]
  · intro h; refine ⟨fun X Y hX hY x ↦ by rw [h hX hY x, map_zero], ?_,
      courantBracket_ePlus_eMinus_eq_zero_of S fun V x ↦
        SmoothAlmostContactStructure.isNormal_n4_eq_zero h V.contMDiff x⟩
    refine isInvolutiveComplexDistribution_dOneZero_of_bracket_mem S fun X Y hX hY hηX hηY x ↦ ?_
    have hN := h hX hY x; have hNφ := congrArg (S.η x) (h hX (S.contMDiff_φ_apply hY) x)
    simp only [← SmoothAlmostContactStructure.φ_def] at hNφ
    have hφ2 : (fun y ↦ S.φ y (S.φ y (Y y))) = -Y := funext fun y ↦ by simp [S.φ_apply_φ, hηY y]
    have hηX' : (fun y ↦ S.η y (X y)) = fun _ ↦ 0 := funext hηX
    have hηY' : (fun y ↦ S.η y (Y y)) = fun _ ↦ 0 := funext hηY
    have hηφY' : (fun y ↦ S.η y (Sφ S Y y)) = fun _ ↦ 0 := funext fun y ↦ S.η_φ y (Y y)
    rw [S.normalityTensor_def, S.nijenhuisTorsion_def, S.twoDEta_def, hφ2, hηX', hηφY',
      mvfderiv_const, mlieBracket_neg_right] at hNφ
    simp only [zero_apply, sub_zero, map_neg, map_sub, map_add, map_smul, smul_eq_mul, S.η_φ,
      S.η_ξ, mul_one, zero_sub, add_zero, map_zero] at hNφ
    have hηB : S.η x (mlieBracket I (Sφ S X) Y x + mlieBracket I X (Sφ S Y) x) = 0 := by
      change -(S.η x (mlieBracket I (Sφ S X) Y x)) + -(S.η x (mlieBracket I X (Sφ S Y) x)) = 0
        at hNφ; rw [map_add]; linarith
    rw [S.normalityTensor_def, S.nijenhuisTorsion_def, S.twoDEta_def, hηX', hηY',
      mvfderiv_const, S.φ_apply_φ] at hN
    simp only [zero_apply, sub_zero, zero_sub] at hN
    let A := mlieBracket I X Y x - mlieBracket I (Sφ S X) (Sφ S Y) x
    let B := mlieBracket I (Sφ S X) Y x + mlieBracket I X (Sφ S Y) x
    have hA_eq : A = -S.φ x B := by
      rw [← sub_eq_zero, ← neg_zero, ← hN]; dsimp only [A, B]; rw [map_add]; module
    rw [S.mem_dOneZero_iff_exists, complexMlieBracket_one_sub_I_phi S X Y x]
    refine ⟨A, by rw [hA_eq, map_neg, S.η_φ, neg_zero], ?_⟩
    rw [show S.φ x A = B by rw [hA_eq, map_neg, S.φ_apply_φ, hηB, zero_smul, add_zero, neg_neg],
      add_comm]

/-- Any normal `ofAlmostContact S` is strong. -/
theorem isStrong_ofAlmostContact_of_isNormal (S : SmoothAlmostContactStructure I M)
    (h : (ofAlmostContact S).IsNormal) : (ofAlmostContact S).IsStrong :=
  (AlmostGeneralizedContactStructure.isStrong_iff _).mpr
    ⟨((AlmostGeneralizedContactStructure.isNormal_iff _).mp h).1,
     ((AlmostGeneralizedContactStructure.isNormal_iff _).mp h).2.1⟩

end OfAlmostContact
end ExampleAlmostContact
end PaperLib.GeneralizedContact
