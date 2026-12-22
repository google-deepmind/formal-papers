module

public import PaperLib.Geometry.Contact.Sasakian
public import TauCeti.Geometry.Contact.Flat
public import TauCeti.Geometry.Contact.Levi
public import TauCeti.Geometry.Manifold.Distribution.Complex
public import TauCeti.Geometry.Manifold.Riemannian.Section
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Module
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Abstract CR Structures, Levi Form, and Induced Contact Metric Structure

This module formalizes abstract almost CR and integrable (smooth) CR structures on smooth
manifolds `M`, the derived real contact distribution `D` with its complex structure `J : D → D`
(realizing `H = D^{(1,0)}`), pseudohermitian `1`-forms `η`, the Levi form
`L_η(u, v) = (1/2) dη(J u, v)`, strict pseudoconvexity, the induced Tanaka--Webster contact
metric structure `(φ, ξ, η, g)` on `WithMetric g`, and degeneracy of `dη`.

Note on normalization: in `TauCeti`, `mextDeriv η.1 x ![X x, Y x]` evaluates the exterior
derivative without a `1/2` factor (`X(η Y) - Y(η X) - η([X, Y])`), matching
`AlmostContactMetricStructure.twoDEta`. Accordingly `leviForm η CR x u v` is defined as
`(1 / 2 : ℝ) * mextDeriv η.1 x ![(CR.J x u).1, v.1] = (1/2) dη(J u, v)`, which agrees with
`AlmostContactMetricStructure.IsContactMetric` (`extDerivEta = ⟨·, φ ·⟩`).

## Main declarations

- `CRGeometry.AlmostCRStructure`, `CRGeometry.SmoothCRStructure`: abstract almost CR and
  involutive CR structures of complex rank `crDim`.
- `CRGeometry.AlmostCRStructure.realSubbundle`, `CRGeometry.AlmostCRStructure.J`: derived real
  subbundle `D` and `AlmostComplexStructure` `J` on `D`, with `finrank_realSubbundle`,
  `isContMDiffDistribution_realSubbundle`, `contMDiff_J_apply`, and `D^{(1,0)} = H`.
- `CRGeometry.IsPseudohermitianForm`, `CRGeometry.leviForm`,
  `CRGeometry.SmoothCRStructure.leviForm_J_J`, `CRGeometry.SmoothCRStructure.leviForm_symm`:
  pseudohermitian `1`-forms, Levi form, Hermitian invariance, and symmetry.
- `CRGeometry.IsStrictlyPseudoconvexForm`, `CRGeometry.IsStrictlyPseudoconvexForm.isContactForm`:
  strict
  pseudoconvexity implies contactness under standard Lean axioms.
- `CRGeometry.SmoothCRStructure.toBilinearSection`,
  `CRGeometry.SmoothCRStructure.toRiemannianMetric`,
  `CRGeometry.SmoothCRStructure.toAlmostContactMetric`,
  `CRGeometry.SmoothCRStructure.isContactMetric_toAlmostContactMetric`: induced Tanaka--Webster
  metric and contact metric structure.
- `CRGeometry.not_bijective_flat_mextDeriv`, `CRGeometry.not_isSymplectic_mextDeriv`: `dη` is
  always degenerate and never symplectic for a contact form.

## References

* Janet Talvacchia, *CR structures, k-contact structures, and generalized Sasakian structures*,
  arXiv:2408.13835 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold TensorProduct Topology

namespace CRGeometry

/-! ### Abstract Almost CR and Smooth CR Structures -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- An **almost CR structure** of complex rank `crDim` on a smooth manifold `M` assigns to each
point `x : M` a complex subspace `H_x ≤ ℂ ⊗[ℝ] T_x M` such that `H_x ∩ \overline{H_x} = {0}` and
`H` admits a smooth local `ℂ`-frame around every point. -/
structure AlmostCRStructure where
  /-- The complex subbundle `H_x ≤ ℂ ⊗[ℝ] T_x M`. -/
  subbundle : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)
  /-- The complex rank (CR dimension) of `subbundle`. -/
  crDim : ℕ
  /-- Reality-disjointness `H_x ∩ \overline{H_x} = {0}`. -/
  disjoint_conj : ∀ (x : M) (z : ℂ ⊗[ℝ] TangentSpace I x),
    z ∈ subbundle x → tmulConj (TangentSpace I x) z ∈ subbundle x → z = 0
  /-- Existence of a smooth local `ℂ`-frame `(Z_1, ..., Z_l)` around every point. -/
  exists_localFrame : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    ∃ Z : Fin crDim → Π y : M, ℂ ⊗[ℝ] TangentSpace I y,
      (∀ i, CMDiff[U] ∞ (T% fun y ↦ TauCeti.realPart (TangentSpace I y) (Z i y))) ∧
      (∀ i, CMDiff[U] ∞ (T% fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (Z i y))) ∧
      (∀ y ∈ U, LinearIndependent ℂ (fun i ↦ Z i y)) ∧
      (∀ y ∈ U, Submodule.span ℂ (Set.range (fun i ↦ Z i y)) = subbundle y)

/-- A **(smooth / integrable) CR structure** is an almost CR structure whose complex subbundle
`H` is involutive under the complexified Lie bracket. -/
structure SmoothCRStructure extends AlmostCRStructure I M where
  /-- Formal integrability `[H, H] ⊆ H`. -/
  involutive : IsInvolutiveComplexDistribution I subbundle

end Definitions

section Ext

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

@[ext]
theorem AlmostCRStructure.ext {CR₁ CR₂ : AlmostCRStructure I M}
    (hsub : ∀ x, CR₁.subbundle x = CR₂.subbundle x) (hdim : CR₁.crDim = CR₂.crDim) :
    CR₁ = CR₂ := by
  cases CR₁; cases CR₂
  simp only [AlmostCRStructure.mk.injEq]
  exact ⟨funext hsub, hdim⟩

@[ext]
theorem SmoothCRStructure.ext {CR₁ CR₂ : SmoothCRStructure I M}
    (h : CR₁.toAlmostCRStructure = CR₂.toAlmostCRStructure) : CR₁ = CR₂ := by
  cases CR₁; cases CR₂
  simp only [SmoothCRStructure.mk.injEq]
  exact h

end Ext

/-! ### Derived Real Subbundle `D`, Complex Structure `J`, and Smoothness -/

namespace AlmostCRStructure

section RealSubbundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (CR : AlmostCRStructure I M)

/-- The derived real subbundle `D_x = Re(H_x) ≤ T_x M`. -/
def realSubbundle (x : M) : Submodule ℝ (TangentSpace I x) :=
  ((CR.subbundle x).restrictScalars ℝ).map (TauCeti.realPart (TangentSpace I x))

/-- Unfolding lemma for `AlmostCRStructure.realSubbundle`. -/
theorem realSubbundle_def (x : M) :
    CR.realSubbundle x =
      ((CR.subbundle x).restrictScalars ℝ).map (TauCeti.realPart (TangentSpace I x)) := by rfl

/-- Characterization of membership in `CR.realSubbundle x` via `TauCeti.realPart`. -/
@[simp, grind =]
theorem mem_realSubbundle_iff {x : M} {X : TangentSpace I x} :
    X ∈ CR.realSubbundle x ↔ ∃ z ∈ CR.subbundle x, TauCeti.realPart (TangentSpace I x) z = X :=
  Iff.rfl

/-- The real part of any vector in `CR.subbundle x` lies in `CR.realSubbundle x`. -/
theorem realPart_mem_realSubbundle {x : M} {z : ℂ ⊗[ℝ] TangentSpace I x}
    (hz : z ∈ CR.subbundle x) : TauCeti.realPart (TangentSpace I x) z ∈ CR.realSubbundle x :=
  ⟨z, hz, rfl⟩

/-- The imaginary part of any vector in `CR.subbundle x` lies in `CR.realSubbundle x`. -/
theorem imaginaryPart_mem_realSubbundle {x : M} {z : ℂ ⊗[ℝ] TangentSpace I x}
    (hz : z ∈ CR.subbundle x) :
    TauCeti.imaginaryPart (TangentSpace I x) z ∈ CR.realSubbundle x :=
  ⟨(-Complex.I) • z, (CR.subbundle x).smul_mem (-Complex.I) hz, by simp⟩

/-- Reality-disjointness forces any element of `CR.subbundle x` with zero real part to vanish. -/
theorem eq_zero_of_realPart_eq_zero {x : M} {z : ℂ ⊗[ℝ] TangentSpace I x}
    (hz : z ∈ CR.subbundle x) (hre : TauCeti.realPart (TangentSpace I x) z = 0) : z = 0 := by
  have hconj : tmulConj (TangentSpace I x) z = -z := by
    apply complexification_ext
    · rw [realPart_tmulConj, map_neg, hre, neg_zero]
    · rw [imaginaryPart_tmulConj, map_neg]
  exact CR.disjoint_conj x z hz (hconj ▸ (CR.subbundle x).neg_mem hz)

/-- Elements of `CR.subbundle x` are uniquely determined by their real parts. -/
theorem eq_of_mem_subbundle_of_realPart_eq {x : M} {z₁ z₂ : ℂ ⊗[ℝ] TangentSpace I x}
    (hz₁ : z₁ ∈ CR.subbundle x) (hz₂ : z₂ ∈ CR.subbundle x)
    (hre : TauCeti.realPart (TangentSpace I x) z₁ = TauCeti.realPart (TangentSpace I x) z₂) :
    z₁ = z₂ :=
  sub_eq_zero.mp <| CR.eq_zero_of_realPart_eq_zero ((CR.subbundle x).sub_mem hz₁ hz₂) <| by
    rw [map_sub, hre, sub_self]

/-- Real-linear isomorphism `CR.subbundle x ≃ₗ[ℝ] CR.realSubbundle x` given by `realPart`. -/
def realSubbundleEquivSubbundle (x : M) : CR.subbundle x ≃ₗ[ℝ] CR.realSubbundle x :=
  LinearEquiv.ofBijective
    (((TauCeti.realPart (TangentSpace I x)).comp
      ((CR.subbundle x).restrictScalars ℝ).subtype).codRestrict
      (CR.realSubbundle x) fun z ↦ CR.realPart_mem_realSubbundle z.property)
    ⟨fun ⟨_, hz₁⟩ ⟨_, hz₂⟩ h ↦ Subtype.ext <|
        CR.eq_of_mem_subbundle_of_realPart_eq hz₁ hz₂ (congrArg Subtype.val h),
      fun ⟨_, z, hz, hzx⟩ ↦ ⟨⟨z, hz⟩, Subtype.ext hzx⟩⟩

@[simp, grind =]
theorem coe_realSubbundleEquivSubbundle_apply (x : M) (z : CR.subbundle x) :
    ((CR.realSubbundleEquivSubbundle x z : CR.realSubbundle x) : TangentSpace I x) =
      TauCeti.realPart (TangentSpace I x) z.val := by rfl

@[simp, grind =]
theorem realPart_coe_realSubbundleEquivSubbundle_symm (x : M) (u : CR.realSubbundle x) :
    TauCeti.realPart (TangentSpace I x) ((CR.realSubbundleEquivSubbundle x).symm u).val = u.val :=
  congrArg Subtype.val ((CR.realSubbundleEquivSubbundle x).apply_symm_apply u)

private def jLinearMap (x : M) : CR.realSubbundle x →ₗ[ℝ] CR.realSubbundle x :=
  (CR.realSubbundleEquivSubbundle x).toLinearMap.comp
    ((LinearMap.lsmul ℂ (CR.subbundle x) Complex.I).restrictScalars ℝ |>.comp
      (CR.realSubbundleEquivSubbundle x).symm.toLinearMap)

private theorem jLinearMap_sq (x : M) (u : CR.realSubbundle x) :
    jLinearMap CR x (jLinearMap CR x u) = -u := by
  simp only [jLinearMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  apply (CR.realSubbundleEquivSubbundle x).symm.injective
  rw [map_neg, LinearEquiv.symm_apply_apply]
  ext1
  change Complex.I • (Complex.I • ((CR.realSubbundleEquivSubbundle x).symm u).val) =
    -((CR.realSubbundleEquivSubbundle x).symm u).val
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

/-- The canonical almost complex structure `J : D_x → D_x` induced by `H_x` via
`1 ⊗ u - i ⊗ J u ∈ H_x`. -/
def J (x : M) : AlmostComplexStructure (CR.realSubbundle x) where
  toLinearMap := jLinearMap CR x
  square_neg := LinearMap.ext (jLinearMap_sq CR x)

@[simp, grind =]
theorem coe_J_apply (x : M) (u : CR.realSubbundle x) :
    (CR.J x u : TangentSpace I x) =
      TauCeti.realPart (TangentSpace I x)
        (Complex.I • ((CR.realSubbundleEquivSubbundle x).symm u).val) := by rfl

@[grind =]
theorem J_apply_J (x : M) (u : CR.realSubbundle x) : CR.J x (CR.J x u) = -u :=
  jLinearMap_sq CR x u

theorem coe_J_apply_J (x : M) (u : CR.realSubbundle x) :
    (CR.J x (CR.J x u) : TangentSpace I x) = -u.val := by
  simp

/-- Every `z ∈ H_x` satisfies `J (Re z) = -Im z`. -/
theorem J_realPart_of_mem_subbundle {x : M} {z : ℂ ⊗[ℝ] TangentSpace I x}
    (hz : z ∈ CR.subbundle x) :
    (CR.J x ⟨TauCeti.realPart (TangentSpace I x) z, CR.realPart_mem_realSubbundle hz⟩ :
      TangentSpace I x) = -TauCeti.imaginaryPart (TangentSpace I x) z := by
  have heq : (CR.realSubbundleEquivSubbundle x).symm
      ⟨TauCeti.realPart (TangentSpace I x) z, CR.realPart_mem_realSubbundle hz⟩ = ⟨z, hz⟩ :=
    (CR.realSubbundleEquivSubbundle x).symm_apply_eq.mpr rfl
  rw [coe_J_apply, heq]; simp

/-- Every `z ∈ H_x` satisfies `J (-Im z) = -Re z`. -/
theorem J_neg_imaginaryPart_of_mem_subbundle {x : M} {z : ℂ ⊗[ℝ] TangentSpace I x}
    (hz : z ∈ CR.subbundle x) :
    (CR.J x ⟨-TauCeti.imaginaryPart (TangentSpace I x) z,
        (CR.realSubbundle x).neg_mem (CR.imaginaryPart_mem_realSubbundle hz)⟩ :
      TangentSpace I x) = -TauCeti.realPart (TangentSpace I x) z := by
  have him : (⟨-TauCeti.imaginaryPart (TangentSpace I x) z,
      (CR.realSubbundle x).neg_mem (CR.imaginaryPart_mem_realSubbundle hz)⟩ :
        CR.realSubbundle x) =
      CR.J x ⟨TauCeti.realPart (TangentSpace I x) z, CR.realPart_mem_realSubbundle hz⟩ :=
    Subtype.ext (CR.J_realPart_of_mem_subbundle hz).symm
  rw [him, coe_J_apply_J]

/-- For every `u ∈ D_x`, the `(1, 0)`-vector `1 ⊗ u - i ⊗ J u` belongs to `H_x`. -/
theorem one_tmul_sub_I_tmul_J_mem_subbundle (x : M) (u : CR.realSubbundle x) :
    (1 : ℂ) ⊗ₜ[ℝ] u.val - Complex.I ⊗ₜ[ℝ] (CR.J x u).val ∈ CR.subbundle x := by
  set z := ((CR.realSubbundleEquivSubbundle x).symm u).val
  have hz : z ∈ CR.subbundle x := ((CR.realSubbundleEquivSubbundle x).symm u).property
  have hre : TauCeti.realPart (TangentSpace I x) z = u.val :=
    CR.realPart_coe_realSubbundleEquivSubbundle_symm x u
  have him : -TauCeti.imaginaryPart (TangentSpace I x) z = (CR.J x u).val := by
    have h := CR.J_realPart_of_mem_subbundle hz
    have hu : (⟨TauCeti.realPart (TangentSpace I x) z, CR.realPart_mem_realSubbundle hz⟩ :
        CR.realSubbundle x) = u := Subtype.ext hre
    exact (hu ▸ h).symm
  have hdecomp : (1 : ℂ) ⊗ₜ[ℝ] u.val - Complex.I ⊗ₜ[ℝ] (CR.J x u).val = z := by
    rw [← hre, ← him, TensorProduct.tmul_neg, sub_neg_eq_add,
      one_tmul_realPart_add_I_tmul_imaginaryPart]
  exact hdecomp ▸ hz

/-- A complex vector `z` lies in `H_x` iff `z = 1 ⊗ u - i ⊗ J u` for some `u ∈ D_x`. -/
theorem mem_subbundle_iff {x : M} {z : ℂ ⊗[ℝ] TangentSpace I x} :
    z ∈ CR.subbundle x ↔
      ∃ u : CR.realSubbundle x, z = (1 : ℂ) ⊗ₜ[ℝ] u.val - Complex.I ⊗ₜ[ℝ] (CR.J x u).val := by
  refine ⟨fun hz ↦ ⟨⟨TauCeti.realPart _ z, CR.realPart_mem_realSubbundle hz⟩, ?_⟩, ?_⟩
  · rw [CR.J_realPart_of_mem_subbundle hz, TensorProduct.tmul_neg, sub_neg_eq_add,
      one_tmul_realPart_add_I_tmul_imaginaryPart]
  · rintro ⟨u, rfl⟩; exact CR.one_tmul_sub_I_tmul_J_mem_subbundle x u

/-- Characterization of `D_x` via `1 ⊗ X - i ⊗ Y ∈ H_x`. -/
theorem mem_realSubbundle_iff_exists {x : M} {X : TangentSpace I x} :
    X ∈ CR.realSubbundle x ↔
      ∃ Y : TangentSpace I x, (1 : ℂ) ⊗ₜ[ℝ] X - Complex.I ⊗ₜ[ℝ] Y ∈ CR.subbundle x :=
  ⟨fun hX ↦ ⟨(CR.J x ⟨X, hX⟩).val, CR.one_tmul_sub_I_tmul_J_mem_subbundle x ⟨X, hX⟩⟩,
    fun ⟨_, hY⟩ ↦ ⟨_, hY, by simp⟩⟩

/-- Characterization `D_x = T_x M ∩ (H_x ⊕ \overline{H_x})`. -/
theorem mem_realSubbundle_iff_exists_add_tmulConj {x : M} {X : TangentSpace I x} :
    X ∈ CR.realSubbundle x ↔
      ∃ z₁ ∈ CR.subbundle x, ∃ z₂ ∈ CR.subbundle x,
        (1 : ℂ) ⊗ₜ[ℝ] X = z₁ + tmulConj (TangentSpace I x) z₂ := by
  refine ⟨fun hX ↦ ?_, ?_⟩
  · set z := (1 : ℂ) ⊗ₜ[ℝ] X - Complex.I ⊗ₜ[ℝ] (CR.J x ⟨X, hX⟩).val
    have hz : z ∈ CR.subbundle x := CR.one_tmul_sub_I_tmul_J_mem_subbundle x ⟨X, hX⟩
    refine ⟨(2⁻¹ : ℂ) • z, (CR.subbundle x).smul_mem _ hz, (2⁻¹ : ℂ) • z,
      (CR.subbundle x).smul_mem _ hz, ?_⟩
    apply complexification_ext
    · simp only [map_add, realPart_tmulConj, TauCeti.realPart_smul, z, map_sub,
        realPart_tmul, imaginaryPart_tmul, Complex.one_re, one_smul, Complex.I_re, zero_smul,
        sub_zero, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat, Complex.inv_im,
        Complex.im_ofNat, neg_zero, zero_div]
      module
    · simp only [imaginaryPart_tmul, Complex.one_im, zero_smul, map_add, imaginaryPart_tmulConj,
        add_neg_cancel]
  · rintro ⟨z₁, hz₁, z₂, hz₂, hX⟩
    refine ⟨z₁ + z₂, (CR.subbundle x).add_mem hz₁ hz₂, ?_⟩
    have hre := congrArg (TauCeti.realPart (TangentSpace I x)) hX
    simp only [realPart_one_tmul, map_add, realPart_tmulConj] at hre
    rw [map_add]; exact hre.symm

/-- If `1 ⊗ u - i ⊗ v ∈ H_x`, then `u ∈ D_x` and `v = J u`. -/
theorem eq_J_of_mem_subbundle {x : M} {u v : TangentSpace I x}
    (h : (1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v ∈ CR.subbundle x) :
    ∃ hu : u ∈ CR.realSubbundle x, (CR.J x ⟨u, hu⟩).val = v := by
  have hu : u ∈ CR.realSubbundle x := CR.mem_realSubbundle_iff_exists.mpr ⟨v, h⟩
  refine ⟨hu, ?_⟩
  have h1 := CR.J_realPart_of_mem_subbundle h
  have hre : TauCeti.realPart (TangentSpace I x) ((1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v) = u := by
    simp
  have him : TauCeti.imaginaryPart (TangentSpace I x)
      ((1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v) = -v := by simp
  have heq : (⟨TauCeti.realPart (TangentSpace I x) ((1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v),
      CR.realPart_mem_realSubbundle h⟩ : CR.realSubbundle x) = ⟨u, hu⟩ := Subtype.ext hre
  rw [heq, him, neg_neg] at h1; exact h1

/-- `1 ⊗ u - i ⊗ J u` is an eigenvector of `J_ℂ` with eigenvalue `+i`. -/
theorem J_baseChange_one_tmul_sub_I_tmul (x : M) (u : CR.realSubbundle x) :
    (CR.J x).toLinearMap.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] CR.J x u) =
      Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] CR.J x u) := by
  have hJ2 : (CR.J x).toLinearMap (CR.J x u) = -u := CR.J_apply_J x u
  simp only [map_sub, LinearMap.baseChange_tmul, hJ2, smul_sub, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one, Complex.I_mul_I, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  change (1 : ℂ) ⊗ₜ[ℝ] CR.J x u - -(Complex.I ⊗ₜ[ℝ] u) =
    Complex.I ⊗ₜ[ℝ] u - -((1 : ℂ) ⊗ₜ[ℝ] CR.J x u)
  abel

/-- The `ℂ`-linear inclusion `ℂ ⊗[ℝ] D_x → ℂ ⊗[ℝ] T_x M` identifies the `+i`-eigenspace
`D^{(1,0)}_x` of `J_ℂ` with `H_x`. -/
theorem map_eigenspace_J_eq_subbundle (x : M) :
    Submodule.map ((CR.realSubbundle x).subtype.baseChange ℂ)
        (LinearMap.ker ((CR.J x).toLinearMap.baseChange ℂ -
          Complex.I • (LinearMap.id : (ℂ ⊗[ℝ] CR.realSubbundle x) →ₗ[ℂ] _))) =
      CR.subbundle x := by
  apply le_antisymm
  · rintro z ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] at hw
    obtain ⟨u₁, u₂, rfl⟩ := exists_one_tmul_add_I_tmul w
    have hre := congrArg (TauCeti.realPart (CR.realSubbundle x)) hw
    simp only [realPart_baseChange, TauCeti.realPart_smul, map_add, realPart_tmul,
      imaginaryPart_tmul, Complex.one_re, one_smul, Complex.I_re, zero_smul, add_zero,
      Complex.I_im, Complex.one_im, zero_add, zero_sub] at hre
    have h2 : u₂ = -CR.J x u₁ := by
      have : -u₂ = CR.J x u₁ := by simpa using hre.symm
      rw [← neg_neg u₂, this]
    subst h2
    simp only [map_add, LinearMap.baseChange_tmul, Submodule.coe_subtype, TensorProduct.tmul_neg]
    exact CR.one_tmul_sub_I_tmul_J_mem_subbundle x u₁
  · intro z hz
    obtain ⟨u, rfl⟩ := CR.mem_subbundle_iff.mp hz
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] CR.J x u, ?_, by simp⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero]
    exact CR.J_baseChange_one_tmul_sub_I_tmul x u

/-! #### Rank and Smooth Distribution Structure of `D` -/

/-- The complex CR subbundle `H_x` has complex dimension `CR.crDim`. -/
theorem finrank_subbundle (x : M) : Module.finrank ℂ (CR.subbundle x) = CR.crDim := by
  obtain ⟨U, -, hxU, Z, -, -, hZind, hZspan⟩ := CR.exists_localFrame x
  let b : Basis (Fin CR.crDim) ℂ (CR.subbundle x) :=
    (Basis.span (hZind x hxU)).map (LinearEquiv.ofEq _ _ (hZspan x hxU))
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- The real subbundle `D_x` has real dimension `2 * CR.crDim`. -/
theorem finrank_realSubbundle (x : M) :
    Module.finrank ℝ (CR.realSubbundle x) = 2 * CR.crDim := by
  obtain ⟨U, -, hxU, Z, -, -, hZind, hZspan⟩ := CR.exists_localFrame x
  let b : Basis (Fin CR.crDim) ℂ (CR.subbundle x) :=
    (Basis.span (hZind x hxU)).map (LinearEquiv.ofEq _ _ (hZspan x hxU))
  have : FiniteDimensional ℂ (CR.subbundle x) := Module.Finite.of_basis b
  have hmul := Module.finrank_mul_finrank ℝ ℂ (CR.subbundle x)
  rw [Complex.finrank_real_complex, CR.finrank_subbundle x] at hmul
  rw [← (CR.realSubbundleEquivSubbundle x).finrank_eq, hmul]

private def realFrameEquiv (l : ℕ) : Fin l ⊕ Fin l ≃ Fin (2 * l) :=
  finSumFinEquiv.trans (Fin.castOrderIso (by omega)).toEquiv

private def realFrameOfComplex {l : ℕ}
    (Z : Fin l → Π y : M, ℂ ⊗[ℝ] TangentSpace I y) :
    Fin (2 * l) → Π y : M, TangentSpace I y :=
  fun k y ↦ match (realFrameEquiv l).symm k with
    | Sum.inl i => TauCeti.realPart (TangentSpace I y) (Z i y)
    | Sum.inr i => -TauCeti.imaginaryPart (TangentSpace I y) (Z i y)

private theorem isDistributionFrameOn_realSubbundle {U : Set M}
    {Z : Fin CR.crDim → Π y : M, ℂ ⊗[ℝ] TangentSpace I y}
    (hZre : ∀ i, CMDiff[U] ∞ (T% fun y ↦ TauCeti.realPart (TangentSpace I y) (Z i y)))
    (hZim : ∀ i, CMDiff[U] ∞ (T% fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (Z i y)))
    (hZind : ∀ y ∈ U, LinearIndependent ℂ (fun i ↦ Z i y))
    (hZspan : ∀ y ∈ U, Submodule.span ℂ (Set.range (fun i ↦ Z i y)) = CR.subbundle y) :
    IsDistributionFrameOn I ∞ CR.realSubbundle (realFrameOfComplex Z) U where
  contMDiffOn k := by
    cases h : (realFrameEquiv CR.crDim).symm k with
    | inl i => exact (hZre i).congr fun y _ ↦ by simp [realFrameOfComplex, h]
    | inr i =>
      exact (ContMDiffOn.neg_section (hZim i)).congr fun y _ ↦ by simp [realFrameOfComplex, h]
  linearIndependent {y} hy := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    let c : Fin CR.crDim → ℂ := fun i ↦
      (g (realFrameEquiv CR.crDim (Sum.inl i)) : ℂ) +
        Complex.I * (g (realFrameEquiv CR.crDim (Sum.inr i)) : ℂ)
    have hsumZ : ∑ i, c i • Z i y ∈ CR.subbundle y :=
      (CR.subbundle y).sum_mem fun i _ ↦
        (CR.subbundle y).smul_mem (c i) (hZspan y hy ▸ Submodule.subset_span (Set.mem_range_self i))
    have hre : TauCeti.realPart (TangentSpace I y) (∑ i, c i • Z i y) = 0 := by
      have hdecomp : TauCeti.realPart (TangentSpace I y) (∑ i, c i • Z i y) =
          ∑ k : Fin (2 * CR.crDim), g k • realFrameOfComplex Z k y := by
        rw [map_sum, ← (realFrameEquiv CR.crDim).sum_comp, Fintype.sum_sum_type]
        simp only [realFrameOfComplex, Equiv.symm_apply_apply, TauCeti.realPart_smul, c,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im, Complex.mul_im,
          Complex.I_im, one_mul, zero_add, smul_neg, sub_eq_add_neg, Finset.sum_add_distrib]
      exact hdecomp.trans hg
    have hc := (Fintype.linearIndependent_iff.mp (hZind y hy)) c
      (CR.eq_zero_of_realPart_eq_zero hsumZ hre)
    intro k; obtain ⟨s, rfl⟩ := (realFrameEquiv CR.crDim).surjective k
    cases s with
    | inl i => simpa [c] using congrArg Complex.re (hc i)
    | inr i => simpa [c] using congrArg Complex.im (hc i)
  span_eq {y} hy := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      dsimp only [realFrameOfComplex]
      cases (realFrameEquiv CR.crDim).symm k with
      | inl i =>
        exact CR.realPart_mem_realSubbundle
          (hZspan y hy ▸ Submodule.subset_span (Set.mem_range_self i))
      | inr i =>
        exact (CR.realSubbundle y).neg_mem <| CR.imaginaryPart_mem_realSubbundle
          (hZspan y hy ▸ Submodule.subset_span (Set.mem_range_self i))
    · rintro v ⟨z, hz, rfl⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp ((hZspan y hy).symm ▸ hz)
      rw [map_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
      have hterm : TauCeti.realPart (TangentSpace I y) (c i • Z i y) =
          (c i).re • realFrameOfComplex Z (realFrameEquiv CR.crDim (Sum.inl i)) y +
            (c i).im • realFrameOfComplex Z (realFrameEquiv CR.crDim (Sum.inr i)) y := by
        simp [realFrameOfComplex, sub_eq_add_neg, smul_neg]
      rw [hterm]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))

/-- The derived real subbundle `CR.realSubbundle` is a `C^∞` distribution of rank `2 * CR.crDim`.
-/
theorem isContMDiffDistribution_realSubbundle :
    IsContMDiffDistribution I ∞ (2 * CR.crDim) CR.realSubbundle :=
  isContMDiffDistribution_iff.2 fun x ↦ by
    obtain ⟨U, hU, hxU, Z, hZre, hZim, hZind, hZspan⟩ := CR.exists_localFrame x
    exact ⟨U, hU, hxU, realFrameOfComplex Z,
      isDistributionFrameOn_realSubbundle CR hZre hZim hZind hZspan⟩

/-- Applying `CR.J` to a vector field `C^n` at `x` and tangent to `CR.realSubbundle` yields a
vector field `C^n` at `x`. -/
theorem contMDiffAt_J_apply {n : ℕ∞ω} [ENat.LEInfty n]
    {X : Π y : M, TangentSpace I y} {x : M}
    (hX : ContMDiffAt I I.tangent n (T% X) x) (hXmem : ∀ y, X y ∈ CR.realSubbundle y) :
    ContMDiffAt I I.tangent n (T% fun y ↦ (CR.J y ⟨X y, hXmem y⟩).val) x := by
  classical
  obtain ⟨U, hU, hxU, Z, hZre, hZim, hZind, hZspan⟩ := CR.exists_localFrame x
  have hF := isDistributionFrameOn_realSubbundle CR hZre hZim hZind hZspan
  let e := trivializationAt E (TangentSpace I) x
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have := TangentBundle.contMDiffVectorBundle (n := ∞) (I := I) (M := M)
  obtain ⟨L, hL, hLinv⟩ := ContMDiffAt.exists_contMDiffAt_leftInverse
    (IsSubbundleFrameOn.contMDiffAt_trivOperator (n := ∞)
      (fun k ↦ (hF.contMDiffOn k).contMDiffAt (hU.mem_nhds hxU)) hxe)
    (.of_injective_of_finiteDimensional_domain (hF.isSubbundleFrameOn.injective_trivOperator hxU))
  let c : M → Fin (2 * CR.crDim) → ℝ := fun y ↦ L y (e ⟨y, X y⟩).2
  have hc : ContMDiffAt I 𝓘(ℝ, Fin (2 * CR.crDim) → ℝ) n c x :=
    (hL.of_le ENat.LEInfty.out).clm_apply ((contMDiffAt_section_iff x).1 hX)
  have hci (k : Fin (2 * CR.crDim)) : ContMDiffAt I 𝓘(ℝ) n (fun y ↦ c y k) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * CR.crDim) ↦ ℝ)
      k).contDiff.contMDiff.contMDiffAt.comp x hc
  let jFrame (k : Fin (2 * CR.crDim)) (y : M) : TangentSpace I y :=
    match (realFrameEquiv CR.crDim).symm k with
    | Sum.inl i => -TauCeti.imaginaryPart (TangentSpace I y) (Z i y)
    | Sum.inr i => -TauCeti.realPart (TangentSpace I y) (Z i y)
  have hjFrame (k : Fin (2 * CR.crDim)) : ContMDiffAt I I.tangent n (T% (jFrame k)) x := by
    cases h : (realFrameEquiv CR.crDim).symm k with
    | inl i =>
      have him : ContMDiffAt I I.tangent n
          (T% fun y ↦ -TauCeti.imaginaryPart (TangentSpace I y) (Z i y)) x :=
        ContMDiffAt.neg_section (((hZim i).contMDiffAt (hU.mem_nhds hxU)).of_le ENat.LEInfty.out)
      exact him.congr_of_eventuallyEq <| Eventually.of_forall fun y ↦
        TotalSpace.ext rfl (heq_of_eq (by simp [jFrame, h]))
    | inr i =>
      have hre : ContMDiffAt I I.tangent n
          (T% fun y ↦ -TauCeti.realPart (TangentSpace I y) (Z i y)) x :=
        ContMDiffAt.neg_section (((hZre i).contMDiffAt (hU.mem_nhds hxU)).of_le ENat.LEInfty.out)
      exact hre.congr_of_eventuallyEq <| Eventually.of_forall fun y ↦
        TotalSpace.ext rfl (heq_of_eq (by simp [jFrame, h]))
  refine (ContMDiffAt.sum_section (s := Finset.univ)
    (t := fun k y ↦ c y k • jFrame k y) fun k _ ↦
    (hci k).smul_section (hjFrame k)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hxU, e.open_baseSet.mem_nhds hxe, hLinv] with y hyU hye hyL
  obtain ⟨a, ha⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp ((hF.span_eq hyU).symm ▸ hXmem y)
  have hca : c y = a := by
    simpa [c, ← ha, IsSubbundleFrameOn.trivOperator_apply hye] using hyL a
  have hXy : X y = ∑ k, c y k • realFrameOfComplex Z k y := by simpa [hca] using ha.symm
  have hJframe (k : Fin (2 * CR.crDim)) :
      (CR.J y ⟨realFrameOfComplex Z k y, hF.isSubbundleFrameOn.apply_mem k hyU⟩ :
        TangentSpace I y) = jFrame k y := by
    have hmemk := hF.isSubbundleFrameOn.apply_mem k hyU
    cases hk : (realFrameEquiv CR.crDim).symm k with
    | inl i =>
      have heq1 : (⟨realFrameOfComplex Z k y, hmemk⟩ : CR.realSubbundle y) =
          ⟨TauCeti.realPart (TangentSpace I y) (Z i y),
            CR.realPart_mem_realSubbundle
              (hZspan y hyU ▸ Submodule.subset_span (Set.mem_range_self i))⟩ := by
        ext1; simp [realFrameOfComplex, hk]
      have hj1 : jFrame k y = -TauCeti.imaginaryPart (TangentSpace I y) (Z i y) := by
        simp [jFrame, hk]
      rw [heq1, hj1]
      exact CR.J_realPart_of_mem_subbundle
        (hZspan y hyU ▸ Submodule.subset_span (Set.mem_range_self i))
    | inr i =>
      have heq2 : (⟨realFrameOfComplex Z k y, hmemk⟩ : CR.realSubbundle y) =
          ⟨-TauCeti.imaginaryPart (TangentSpace I y) (Z i y),
            (CR.realSubbundle y).neg_mem <| CR.imaginaryPart_mem_realSubbundle
              (hZspan y hyU ▸ Submodule.subset_span (Set.mem_range_self i))⟩ := by
        ext1; simp [realFrameOfComplex, hk]
      have hj2 : jFrame k y = -TauCeti.realPart (TangentSpace I y) (Z i y) := by
        simp [jFrame, hk]
      rw [heq2, hj2]
      exact CR.J_neg_imaginaryPart_of_mem_subbundle
        (hZspan y hyU ▸ Submodule.subset_span (Set.mem_range_self i))
  have hvec : (⟨X y, hXmem y⟩ : CR.realSubbundle y) = ∑ k : Fin (2 * CR.crDim),
      c y k • ⟨realFrameOfComplex Z k y, hF.isSubbundleFrameOn.apply_mem k hyU⟩ := by
    ext1; simpa using hXy
  rw [hvec, map_sum]; refine congrArg (TotalSpace.mk' E y) ?_
  simp only [Submodule.coe_sum, map_smul, Submodule.coe_smul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hJframe k]

/-- Applying `CR.J` to a `C^n` section of `CR.realSubbundle` yields a `C^n` vector field. -/
theorem contMDiff_J_apply {n : ℕ∞ω} [ENat.LEInfty n]
    {X : Π y : M, TangentSpace I y}
    (hX : CMDiff n (T% X)) (hXmem : ∀ y, X y ∈ CR.realSubbundle y) :
    CMDiff n (T% fun y ↦ (CR.J y ⟨X y, hXmem y⟩).val) :=
  fun x ↦ CR.contMDiffAt_J_apply (hX x) hXmem

end RealSubbundle

end AlmostCRStructure

/-! ### Pseudohermitian `1`-Forms, Levi Form, and Strict Pseudoconvexity -/

section Pseudohermitian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth `1`-form `η` is a **pseudohermitian `1`-form** for `CR` if `η` vanishes nowhere and
its kernel distribution equals `CR.realSubbundle` pointwise. -/
def IsPseudohermitianForm (η : SmoothForm I M ℝ 1) (CR : AlmostCRStructure I M) : Prop :=
  (∀ x, η.val x ≠ 0) ∧ ∀ x, CR.realSubbundle x = η.kerDistribution x

@[simp, grind =]
theorem isPseudohermitianForm_iff (η : SmoothForm I M ℝ 1) (CR : AlmostCRStructure I M) :
    IsPseudohermitianForm η CR ↔
      (∀ x, η.val x ≠ 0) ∧ ∀ x, CR.realSubbundle x = η.kerDistribution x := Iff.rfl

theorem IsPseudohermitianForm.apply_ne_zero {η : SmoothForm I M ℝ 1}
    {CR : AlmostCRStructure I M} (hη : IsPseudohermitianForm η CR) (x : M) : η.val x ≠ 0 := hη.1 x

theorem IsPseudohermitianForm.realSubbundle_eq {η : SmoothForm I M ℝ 1}
    {CR : AlmostCRStructure I M} (hη : IsPseudohermitianForm η CR) (x : M) :
    CR.realSubbundle x = η.kerDistribution x := hη.2 x

theorem IsPseudohermitianForm.apply_coe_eq_zero {η : SmoothForm I M ℝ 1}
    {CR : AlmostCRStructure I M} (hη : IsPseudohermitianForm η CR) {x : M}
    (u : CR.realSubbundle x) : η.val x ![u.val] = 0 :=
  SmoothForm.mem_kerDistribution.mp ((hη.2 x).le u.property)

/-- A manifold admitting a pseudohermitian `1`-form for an almost CR structure of rank `l` has
real dimension `2 * l + 1`. -/
theorem IsPseudohermitianForm.finrank_model_eq [FiniteDimensional ℝ E] [Nonempty M]
    {η : SmoothForm I M ℝ 1} {CR : AlmostCRStructure I M} (hη : IsPseudohermitianForm η CR) :
    Module.finrank ℝ E = 2 * CR.crDim + 1 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hker := LinearMap.finrank_range_add_finrank_ker
    (SmoothForm.degreeOneEquiv η x : TangentSpace I x →ₗ[ℝ] ℝ)
  have hne : (SmoothForm.degreeOneEquiv η x : TangentSpace I x →ₗ[ℝ] ℝ) ≠ 0 :=
    fun h0 ↦ hη.1 x (SmoothForm.degreeOneEquiv_coe_eq_zero_iff.mp h0)
  have hrange : LinearMap.range (SmoothForm.degreeOneEquiv η x : TangentSpace I x →ₗ[ℝ] ℝ) = ⊤ :=
    Submodule.eq_top_iff'.mpr fun r ↦ by
      obtain ⟨v, hv⟩ :
          ∃ v, (SmoothForm.degreeOneEquiv η x : TangentSpace I x →ₗ[ℝ] ℝ) v ≠ 0 := by
        by_contra h; push Not at h; exact hne (LinearMap.ext h)
      refine ⟨(r / (SmoothForm.degreeOneEquiv η x : TangentSpace I x →ₗ[ℝ] ℝ) v) • v, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  rw [hrange, finrank_top, Module.finrank_self, ← SmoothForm.kerDistribution_def,
    ← hη.2 x, CR.finrank_realSubbundle x] at hker
  change 1 + 2 * CR.crDim = Module.finrank ℝ E at hker; omega

/-- The **Levi form** of a pseudohermitian `1`-form `η` on `CR.realSubbundle x`, normalized as
`L_η(u, v) = (1 / 2) dη(J u, v) = -(1 / 2) dη(u, J v)` so that `dη = ⟨·, φ ·⟩` in the convention
of `AlmostContactMetricStructure.IsContactMetric`. -/
def leviForm (η : SmoothForm I M ℝ 1) (CR : AlmostCRStructure I M) (x : M)
    (u v : CR.realSubbundle x) : ℝ :=
  (1 / 2 : ℝ) * mextDeriv η.val x ![(CR.J x u).val, v.val]

/-- Unfolding lemma for `CRGeometry.leviForm`. -/
theorem leviForm_def (η : SmoothForm I M ℝ 1) (CR : AlmostCRStructure I M) (x : M)
    (u v : CR.realSubbundle x) :
    leviForm η CR x u v = (1 / 2 : ℝ) * mextDeriv η.val x ![(CR.J x u).val, v.val] := by rfl

@[simp, grind =]
theorem leviForm_apply (η : SmoothForm I M ℝ 1) (CR : AlmostCRStructure I M) (x : M)
    (u v : CR.realSubbundle x) :
    leviForm η CR x u v = (1 / 2 : ℝ) * mextDeriv η.val x ![(CR.J x u).val, v.val] := by rfl

theorem leviForm_add_left (η : SmoothForm I M ℝ 1) (CR : AlmostCRStructure I M) (x : M)
    (u₁ u₂ v : CR.realSubbundle x) :
    leviForm η CR x (u₁ + u₂) v = leviForm η CR x u₁ v + leviForm η CR x u₂ v := by
  simp only [leviForm_def, map_add, Submodule.coe_add, SmoothForm.mextDeriv_eq_bilinFormAt,
    LinearMap.add_apply]; ring

theorem leviForm_smul_left (η : SmoothForm I M ℝ 1) (CR : AlmostCRStructure I M) (x : M)
    (c : ℝ) (u v : CR.realSubbundle x) :
    leviForm η CR x (c • u) v = c * leviForm η CR x u v := by
  simp only [leviForm_def, map_smul, Submodule.coe_smul, SmoothForm.mextDeriv_eq_bilinFormAt,
    LinearMap.smul_apply, smul_eq_mul]; ring

theorem leviForm_add_right (η : SmoothForm I M ℝ 1) (CR : AlmostCRStructure I M) (x : M)
    (u v₁ v₂ : CR.realSubbundle x) :
    leviForm η CR x u (v₁ + v₂) = leviForm η CR x u v₁ + leviForm η CR x u v₂ := by
  simp only [leviForm_def, Submodule.coe_add, SmoothForm.mextDeriv_eq_bilinFormAt, map_add]; ring

theorem leviForm_smul_right (η : SmoothForm I M ℝ 1) (CR : AlmostCRStructure I M) (x : M)
    (c : ℝ) (u v : CR.realSubbundle x) :
    leviForm η CR x u (c • v) = c * leviForm η CR x u v := by
  simp only [leviForm_def, Submodule.coe_smul, SmoothForm.mextDeriv_eq_bilinFormAt, map_smul,
    smul_eq_mul]; ring

@[grind =]
theorem leviForm_zero_left (η : SmoothForm I M ℝ 1) (CR : AlmostCRStructure I M) (x : M)
    (v : CR.realSubbundle x) : leviForm η CR x 0 v = 0 := by
  simpa using leviForm_smul_left η CR x 0 0 v

@[grind =]
theorem leviForm_zero_right (η : SmoothForm I M ℝ 1) (CR : AlmostCRStructure I M) (x : M)
    (u : CR.realSubbundle x) : leviForm η CR x u 0 = 0 := by
  simpa using leviForm_smul_right η CR x 0 u 0

private theorem mextDeriv_apply_neg_left (η : SmoothForm I M ℝ 1) (x : M)
    (u v : TangentSpace I x) : mextDeriv η.val x ![-u, v] = -mextDeriv η.val x ![u, v] := by
  rw [SmoothForm.mextDeriv_eq_bilinFormAt, map_neg, LinearMap.neg_apply,
    ← SmoothForm.mextDeriv_eq_bilinFormAt]

private theorem contMDiffOn_realPart_sum {U : Set M} {l : ℕ}
    {Z : Fin l → Π y : M, ℂ ⊗[ℝ] TangentSpace I y}
    (hZre : ∀ i, CMDiff[U] ∞ (T% fun y ↦ TauCeti.realPart (TangentSpace I y) (Z i y)))
    (hZim : ∀ i, CMDiff[U] ∞ (T% fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (Z i y)))
    (c : Fin l → ℂ) :
    CMDiff[U] ∞ (T% fun y ↦ TauCeti.realPart (TangentSpace I y) (∑ i, c i • Z i y)) := by
  refine (ContMDiffOn.sum_section (s := Finset.univ)
    (t := fun i y ↦ (c i).re • TauCeti.realPart (TangentSpace I y) (Z i y) -
      (c i).im • TauCeti.imaginaryPart (TangentSpace I y) (Z i y)) fun i _ ↦
      ((hZre i).const_smul_section (a := (c i).re)).sub_section
        ((hZim i).const_smul_section (a := (c i).im))).congr fun y _ ↦ ?_
  exact TotalSpace.ext rfl (heq_of_eq (by simp [map_sum, sub_eq_add_neg]))

private theorem contMDiffOn_imaginaryPart_sum {U : Set M} {l : ℕ}
    {Z : Fin l → Π y : M, ℂ ⊗[ℝ] TangentSpace I y}
    (hZre : ∀ i, CMDiff[U] ∞ (T% fun y ↦ TauCeti.realPart (TangentSpace I y) (Z i y)))
    (hZim : ∀ i, CMDiff[U] ∞ (T% fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (Z i y)))
    (c : Fin l → ℂ) :
    CMDiff[U] ∞ (T% fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (∑ i, c i • Z i y)) := by
  refine (ContMDiffOn.sum_section (s := Finset.univ)
    (t := fun i y ↦ (c i).re • TauCeti.imaginaryPart (TangentSpace I y) (Z i y) +
      (c i).im • TauCeti.realPart (TangentSpace I y) (Z i y)) fun i _ ↦
      ((hZim i).const_smul_section (a := (c i).re)).add_section
        ((hZre i).const_smul_section (a := (c i).im))).congr fun y _ ↦ ?_
  exact TotalSpace.ext rfl (heq_of_eq (by simp [map_sum]))

private theorem mextDeriv_cr_invariance_aux (CR : SmoothCRStructure I M)
    {η : SmoothForm I M ℝ 1} (hη : IsPseudohermitianForm η CR.toAlmostCRStructure) (x : M)
    (u v : CR.realSubbundle x) :
    mextDeriv η.val x ![(CR.J x u).val, (CR.J x v).val] = mextDeriv η.val x ![u.val, v.val] ∧
      mextDeriv η.val x ![u.val, (CR.J x v).val] + mextDeriv η.val x ![(CR.J x u).val, v.val] =
          0 := by
  obtain ⟨U, hU, hxU, Z, hZre, hZim, -, hZspan⟩ := CR.exists_localFrame x
  have hzu := CR.toAlmostCRStructure.one_tmul_sub_I_tmul_J_mem_subbundle x u
  have hzv := CR.toAlmostCRStructure.one_tmul_sub_I_tmul_J_mem_subbundle x v
  rw [← hZspan x hxU, Submodule.mem_span_range_iff_exists_fun] at hzu hzv
  obtain ⟨cu, hcu⟩ := hzu; obtain ⟨cv, hcv⟩ := hzv
  let ZU : Π y : M, ℂ ⊗[ℝ] TangentSpace I y := fun y ↦ ∑ i, cu i • Z i y
  let ZV : Π y : M, ℂ ⊗[ℝ] TangentSpace I y := fun y ↦ ∑ i, cv i • Z i y
  let U₁ : Π y : M, TangentSpace I y := fun y ↦ TauCeti.realPart (TangentSpace I y) (ZU y)
  let Uim : Π y : M, TangentSpace I y := fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (ZU y)
  let U₂ : Π y : M, TangentSpace I y := fun y ↦ -Uim y
  let V₁ : Π y : M, TangentSpace I y := fun y ↦ TauCeti.realPart (TangentSpace I y) (ZV y)
  let Vim : Π y : M, TangentSpace I y := fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (ZV y)
  let V₂ : Π y : M, TangentSpace I y := fun y ↦ -Vim y
  have hZU_re : CMDiff[U] ∞ (T% U₁) := contMDiffOn_realPart_sum hZre hZim cu
  have hZU_im : CMDiff[U] ∞ (T% Uim) := contMDiffOn_imaginaryPart_sum hZre hZim cu
  have hZV_re : CMDiff[U] ∞ (T% V₁) := contMDiffOn_realPart_sum hZre hZim cv
  have hZV_im : CMDiff[U] ∞ (T% Vim) := contMDiffOn_imaginaryPart_sum hZre hZim cv
  have hZUm : ∀ y ∈ U, ZU y ∈ CR.subbundle y := fun y hy ↦ (CR.subbundle y).sum_mem fun i _ ↦
    (CR.subbundle y).smul_mem _ (hZspan y hy ▸ Submodule.subset_span (Set.mem_range_self i))
  have hZVm : ∀ y ∈ U, ZV y ∈ CR.subbundle y := fun y hy ↦ (CR.subbundle y).sum_mem fun i _ ↦
    (CR.subbundle y).smul_mem _ (hZspan y hy ▸ Submodule.subset_span (Set.mem_range_self i))
  have hbr := CR.involutive.complexMlieBracket_mem hU
    (hZU_re.mdifferentiableOn (by simp)) (hZU_im.mdifferentiableOn (by simp))
    (hZV_re.mdifferentiableOn (by simp)) (hZV_im.mdifferentiableOn (by simp)) hZUm hZVm hxU
  have hU₁x : U₁ x = u.val := by
    change TauCeti.realPart (TangentSpace I x) (∑ i, cu i • Z i x) = u.val; rw [hcu]; simp
  have hU₂x : U₂ x = (CR.J x u).val := by
    change -TauCeti.imaginaryPart (TangentSpace I x) (∑ i, cu i • Z i x) = (CR.J x u).val
    rw [hcu]; simp
  have hV₁x : V₁ x = v.val := by
    change TauCeti.realPart (TangentSpace I x) (∑ i, cv i • Z i x) = v.val; rw [hcv]; simp
  have hV₂x : V₂ x = (CR.J x v).val := by
    change -TauCeti.imaginaryPart (TangentSpace I x) (∑ i, cv i • Z i x) = (CR.J x v).val
    rw [hcv]; simp
  have hKer {W : Π y : M, TangentSpace I y} (hW : ∀ y ∈ U, W y ∈ CR.realSubbundle y) :
      ∀ᶠ y in 𝓝 x, W y ∈ RoughForm.ker η.val y :=
    eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ RoughForm.mem_ker.2 <|
      SmoothForm.mem_kerDistribution.1 <| (hη.2 y).le (hW y hy)
  have hU₁k := hKer fun y hy ↦ CR.toAlmostCRStructure.realPart_mem_realSubbundle (hZUm y hy)
  have hU₂k := hKer fun y hy ↦ (CR.realSubbundle y).neg_mem
    (CR.toAlmostCRStructure.imaginaryPart_mem_realSubbundle (hZUm y hy))
  have hV₁k := hKer fun y hy ↦ CR.toAlmostCRStructure.realPart_mem_realSubbundle (hZVm y hy)
  have hV₂k := hKer fun y hy ↦ (CR.realSubbundle y).neg_mem
    (CR.toAlmostCRStructure.imaginaryPart_mem_realSubbundle (hZVm y hy))
  have hdiff {W : Π y : M, TangentSpace I y} (hW : CMDiff[U] ∞ (T% W)) : MDiffAt (T% W) x :=
    (hW.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
  have hc11 := RoughForm.apply_mlieBracket_eq_neg_mextDeriv (η.mdifferentiableAt x)
    (hdiff hZU_re) (hdiff hZV_re) hU₁k hV₁k
  have hc22 := RoughForm.apply_mlieBracket_eq_neg_mextDeriv (η.mdifferentiableAt x)
    (hdiff hZU_im.neg_section) (hdiff hZV_im.neg_section) hU₂k hV₂k
  have hc12 := RoughForm.apply_mlieBracket_eq_neg_mextDeriv (η.mdifferentiableAt x)
    (hdiff hZU_re) (hdiff hZV_im.neg_section) hU₁k hV₂k
  have hc21 := RoughForm.apply_mlieBracket_eq_neg_mextDeriv (η.mdifferentiableAt x)
    (hdiff hZU_im.neg_section) (hdiff hZV_re) hU₂k hV₁k
  change η.val x ![mlieBracket I U₂ V₂ x] = -mextDeriv η.val x ![U₂ x, V₂ x] at hc22
  change η.val x ![mlieBracket I U₁ V₂ x] = -mextDeriv η.val x ![U₁ x, V₂ x] at hc12
  change η.val x ![mlieBracket I U₂ V₁ x] = -mextDeriv η.val x ![U₂ x, V₁ x] at hc21
  rw [hU₁x, hV₁x] at hc11; rw [hU₂x, hV₂x] at hc22
  rw [hU₁x, hV₂x] at hc12; rw [hU₂x, hV₁x] at hc21
  have himZ : (fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (ZU y)) = -U₂ :=
    funext fun y ↦ by simp [U₂, Uim]
  have himW : (fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (ZV y)) = -V₂ :=
    funext fun y ↦ by simp [V₂, Vim]
  have hre_val : η.val x ![mlieBracket I U₁ V₁ x] - η.val x ![mlieBracket I U₂ V₂ x] = 0 := by
    have h0 := SmoothForm.mem_kerDistribution.1 <|
      (hη.2 x).le (CR.toAlmostCRStructure.realPart_mem_realSubbundle hbr)
    rw [realPart_complexMlieBracket] at h0
    change η.val x ![mlieBracket I U₁ V₁ x - mlieBracket I (fun y ↦ TauCeti.imaginaryPart _ (ZU y))
      (fun y ↦ TauCeti.imaginaryPart _ (ZV y)) x] = 0 at h0
    rw [himZ, himW, mlieBracket_neg_left, mlieBracket_neg_right, neg_neg,
      ← SmoothForm.degreeOneEquiv_coe_apply, map_sub,
      SmoothForm.degreeOneEquiv_coe_apply, SmoothForm.degreeOneEquiv_coe_apply] at h0
    exact h0
  have him_val : -(η.val x ![mlieBracket I U₁ V₂ x] + η.val x ![mlieBracket I U₂ V₁ x]) = 0 := by
    have h0 := SmoothForm.mem_kerDistribution.1 <|
      (hη.2 x).le (CR.toAlmostCRStructure.imaginaryPart_mem_realSubbundle hbr)
    rw [imaginaryPart_complexMlieBracket] at h0
    change η.val x ![mlieBracket I U₁ (fun y ↦ TauCeti.imaginaryPart _ (ZV y)) x +
      mlieBracket I (fun y ↦ TauCeti.imaginaryPart _ (ZU y)) V₁ x] = 0 at h0
    rw [himZ, himW, mlieBracket_neg_right, mlieBracket_neg_left, ← neg_add,
      SmoothForm.apply_neg_vec, ← SmoothForm.degreeOneEquiv_coe_apply, map_add,
      SmoothForm.degreeOneEquiv_coe_apply, SmoothForm.degreeOneEquiv_coe_apply] at h0
    exact h0
  constructor <;> linarith

/-- **Hermitian invariance of `dη` on `D`**: for a smooth CR structure and pseudohermitian
`1`-form `η`, `dη(J u, J v) = dη(u, v)`. -/
theorem SmoothCRStructure.mextDeriv_J_J_of_isPseudohermitianForm (CR : SmoothCRStructure I M)
    {η : SmoothForm I M ℝ 1} (hη : IsPseudohermitianForm η CR.toAlmostCRStructure)
    (x : M) (u v : CR.realSubbundle x) :
    mextDeriv η.val x ![(CR.J x u).val, (CR.J x v).val] = mextDeriv η.val x ![u.val, v.val] :=
  (mextDeriv_cr_invariance_aux CR hη x u v).1

/-- Skew-Hermitian identity `dη(u, J v) + dη(J u, v) = 0` for a smooth CR structure. -/
theorem SmoothCRStructure.mextDeriv_self_J_add_J_self_of_isPseudohermitianForm
    (CR : SmoothCRStructure I M) {η : SmoothForm I M ℝ 1}
    (hη : IsPseudohermitianForm η CR.toAlmostCRStructure)
    (x : M) (u v : CR.realSubbundle x) :
    mextDeriv η.val x ![u.val, (CR.J x v).val] + mextDeriv η.val x ![(CR.J x u).val, v.val] = 0 :=
  (mextDeriv_cr_invariance_aux CR hη x u v).2

/-- `J`-invariance of the Levi form for an integrable CR structure:
`L_η(J u, J v) = L_η(u, v)`. -/
theorem SmoothCRStructure.leviForm_J_J (CR : SmoothCRStructure I M)
    {η : SmoothForm I M ℝ 1} (hη : IsPseudohermitianForm η CR.toAlmostCRStructure)
    (x : M) (u v : CR.realSubbundle x) :
    leviForm η CR.toAlmostCRStructure x (CR.J x u) (CR.J x v) =
      leviForm η CR.toAlmostCRStructure x u v := by
  simp only [leviForm_def, CR.toAlmostCRStructure.J_apply_J, Submodule.coe_neg]
  rw [mextDeriv_apply_neg_left]
  linarith [CR.mextDeriv_self_J_add_J_self_of_isPseudohermitianForm hη x u v]

/-- **Symmetry of the Levi form** for an integrable CR structure: `L_η(u, v) = L_η(v, u)`. -/
theorem SmoothCRStructure.leviForm_symm (CR : SmoothCRStructure I M)
    {η : SmoothForm I M ℝ 1} (hη : IsPseudohermitianForm η CR.toAlmostCRStructure)
    (x : M) (u v : CR.realSubbundle x) :
    leviForm η CR.toAlmostCRStructure x u v = leviForm η CR.toAlmostCRStructure x v u := by
  simp only [leviForm_def]
  have h1 := CR.mextDeriv_self_J_add_J_self_of_isPseudohermitianForm hη x u v
  have h2 := mextDeriv_apply_swap η.val x u.val (CR.J x v).val
  linarith

/-- A pseudohermitian `1`-form `η` is **strictly pseudoconvex** for `CR` if its Levi form is
positive definite on every nonzero vector of `CR.realSubbundle`. -/
def IsStrictlyPseudoconvexForm (η : SmoothForm I M ℝ 1) (CR : AlmostCRStructure I M) : Prop :=
  IsPseudohermitianForm η CR ∧ ∀ x (u : CR.realSubbundle x), u ≠ 0 → 0 < leviForm η CR x u u

@[simp, grind =]
theorem isStrictlyPseudoconvexForm_iff (η : SmoothForm I M ℝ 1) (CR : AlmostCRStructure I M) :
    IsStrictlyPseudoconvexForm η CR ↔
      IsPseudohermitianForm η CR ∧ ∀ x (u : CR.realSubbundle x), u ≠ 0 → 0 < leviForm η CR x u u :=
  Iff.rfl

theorem IsStrictlyPseudoconvexForm.toIsPseudohermitianForm {η : SmoothForm I M ℝ 1}
    {CR : AlmostCRStructure I M} (hη : IsStrictlyPseudoconvexForm η CR) :
    IsPseudohermitianForm η CR := hη.1

theorem IsStrictlyPseudoconvexForm.pos {η : SmoothForm I M ℝ 1} {CR : AlmostCRStructure I M}
    (hη : IsStrictlyPseudoconvexForm η CR) {x : M} {u : CR.realSubbundle x} (hu : u ≠ 0) :
    0 < leviForm η CR x u u := hη.2 x u hu

theorem IsStrictlyPseudoconvexForm.nonneg {η : SmoothForm I M ℝ 1} {CR : AlmostCRStructure I M}
    (hη : IsStrictlyPseudoconvexForm η CR) (x : M) (u : CR.realSubbundle x) :
    0 ≤ leviForm η CR x u u := by
  by_cases hu : u = 0
  · subst hu; rw [leviForm_zero_left]
  · exact (hη.pos hu).le

/-- Every strictly pseudoconvex pseudohermitian `1`-form is a contact form (`η.IsContactForm`). -/
theorem IsStrictlyPseudoconvexForm.isContactForm {η : SmoothForm I M ℝ 1}
    {CR : AlmostCRStructure I M} (hη : IsStrictlyPseudoconvexForm η CR) : η.IsContactForm := by
  rw [SmoothForm.isContactForm_iff]; intro x; refine ⟨?_, fun v hv hperp ↦ ?_⟩
  · by_contra h0; push Not at h0
    exact hη.1.1 x (SmoothForm.degreeOneEquiv_coe_eq_zero_iff.mp (LinearMap.ext fun v ↦ by
      simpa [SmoothForm.degreeOneEquiv_coe_apply] using h0 v))
  · let u : CR.realSubbundle x := ⟨v, (hη.1.2 x).ge (SmoothForm.mem_kerDistribution.mpr hv)⟩
    by_contra hne
    have hswap : mextDeriv η.val x ![(CR.J x u).val, v] = 0 := by
      rw [mextDeriv_apply_swap, hperp _ (hη.1.apply_coe_eq_zero (CR.J x u)), neg_zero]
    have hpos := hη.pos (u := u) (fun h ↦ hne (congrArg Subtype.val h))
    rw [leviForm_def, show u.val = v from rfl, hswap, mul_zero] at hpos
    exact lt_irrefl 0 hpos

end Pseudohermitian

/-! ### Induced Contact Metric Structure (`toAlmostContactMetric`) and Degeneracy of `dη` -/

section ContactMetricBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace AlmostCRStructure

variable (CR : AlmostCRStructure I M)

/-- Pointwise almost contact structure `(φ, ξ, η)` induced on `T_x M` by an almost CR structure
and a contact pseudohermitian form `η`, using the Reeb vector field `ξ = η.reebVectorField` and
`φ v = J (v - η(v) ξ)`. -/
def toAlmostContact {η : SmoothForm I M ℝ 1} (hη : IsPseudohermitianForm η CR)
    (hηc : η.IsContactForm) (x : M) : AlmostContactStructure (TangentSpace I x) :=
  let ηDual : Module.Dual ℝ (TangentSpace I x) := (SmoothForm.degreeOneEquiv η x).toLinearMap
  have hηξ : ηDual (η.reebVectorField x) = 1 := by
    simpa [ηDual, SmoothForm.degreeOneEquiv_coe_apply] using hηc.apply_reebVectorField x
  have hker : CR.realSubbundle x = LinearMap.ker ηDual := by
    rw [hη.realSubbundle_eq x, SmoothForm.kerDistribution_def]
  AlmostContactStructure.ofKerAlmostComplex hηξ
    ((CR.J x).transport (LinearEquiv.ofEq _ _ hker))

@[simp, grind =]
theorem toAlmostContact_ξ {η : SmoothForm I M ℝ 1} (hη : IsPseudohermitianForm η CR)
    (hηc : η.IsContactForm) (x : M) :
    (CR.toAlmostContact hη hηc x).ξ = η.reebVectorField x := by rfl

@[simp, grind =]
theorem toAlmostContact_η_apply {η : SmoothForm I M ℝ 1} (hη : IsPseudohermitianForm η CR)
    (hηc : η.IsContactForm) (x : M) (v : TangentSpace I x) :
    (CR.toAlmostContact hη hηc x).η v = η.val x ![v] := by
  simp [toAlmostContact, SmoothForm.degreeOneEquiv_coe_apply]

/-- Horizontal projection `v ↦ v - η(v) ξ` into `CR.realSubbundle x`. -/
def kerProj {η : SmoothForm I M ℝ 1} (hη : IsPseudohermitianForm η CR)
    (hηc : η.IsContactForm) (x : M) : TangentSpace I x →ₗ[ℝ] CR.realSubbundle x where
  toFun v := ⟨v - η.val x ![v] • η.reebVectorField x,
    (hη.realSubbundle_eq x).ge <| SmoothForm.mem_kerDistribution.mpr <| by
      rw [← SmoothForm.degreeOneEquiv_coe_apply, map_sub, map_smul, smul_eq_mul,
        SmoothForm.degreeOneEquiv_coe_apply, SmoothForm.degreeOneEquiv_coe_apply,
        hηc.apply_reebVectorField x, mul_one, sub_self]⟩
  map_add' u v := by
    ext1; change u + v - η.val x ![u + v] • η.reebVectorField x =
      (u - η.val x ![u] • η.reebVectorField x) + (v - η.val x ![v] • η.reebVectorField x)
    rw [← SmoothForm.degreeOneEquiv_coe_apply, map_add,
      SmoothForm.degreeOneEquiv_coe_apply, SmoothForm.degreeOneEquiv_coe_apply, add_smul]; abel
  map_smul' c v := by
    ext1; change c • v - η.val x ![c • v] • η.reebVectorField x =
      c • (v - η.val x ![v] • η.reebVectorField x)
    rw [← SmoothForm.degreeOneEquiv_coe_apply, map_smul,
      SmoothForm.degreeOneEquiv_coe_apply, smul_eq_mul, smul_sub, smul_smul]

@[simp, grind =]
theorem coe_kerProj_apply {η : SmoothForm I M ℝ 1} (hη : IsPseudohermitianForm η CR)
    (hηc : η.IsContactForm) (x : M) (v : TangentSpace I x) :
    (CR.kerProj hη hηc x v : TangentSpace I x) = v - η.val x ![v] • η.reebVectorField x := by rfl

@[simp, grind =]
theorem toAlmostContact_φ_apply {η : SmoothForm I M ℝ 1} (hη : IsPseudohermitianForm η CR)
    (hηc : η.IsContactForm) (x : M) (v : TangentSpace I x) :
    (CR.toAlmostContact hη hηc x).φ v = (CR.J x (CR.kerProj hη hηc x v)).val := by
  rw [toAlmostContact, AlmostContactStructure.ofKerAlmostComplex_φ_apply,
    AlmostComplexStructure.transport_apply]
  change ((CR.J x ((LinearEquiv.ofEq _ _ _).symm _)).val) = _
  congr 1; apply congrArg (CR.J x); ext1; simp [SmoothForm.degreeOneEquiv_coe_apply]

/-- Smooth Hom-bundle section representing `φ = J ∘ π_D`. -/
def phiSection {η : SmoothForm I M ℝ 1} (hη : IsPseudohermitianForm η CR)
    (hηc : η.IsContactForm) :
    Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯ where
  toFun x := (CR.toAlmostContact hη hηc x).φ.toContinuousLinearMap
  contMDiff_toFun x₀ := by
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, TauCeti.contMDiffAt_clm_apply.2 fun w ↦ ?_⟩
    let e := trivializationAt E (TangentSpace I) x₀
    have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    let W : Π y : M, TangentSpace I y := fun y ↦ e.symm y w
    have hW : ContMDiffAt I I.tangent ∞ (T% W) x₀ :=
      (e.contMDiffOn_section_symm Subset.rfl contMDiffOn_const).contMDiffAt
        (e.open_baseSet.mem_nhds hx₀)
    let V : Π y : M, TangentSpace I y := fun y ↦ W y - η.val y ![W y] • η.reebVectorField y
    have hηW : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ η.val y ![W y]) x₀ := by
      have hdeg := (SmoothForm.degreeOneEquiv η).contMDiff.contMDiffAt.clm_bundle_apply hW
      exact (contMDiffAt_totalSpace_iff.1 hdeg).2.congr_of_eventuallyEq <|
        Eventually.of_forall fun y ↦ by simp
    have hV : ContMDiffAt I I.tangent ∞ (T% V) x₀ :=
      hW.sub_section (hηW.smul_section (hηc.contMDiff_reebVectorField x₀))
    have hVmem : ∀ y, V y ∈ CR.realSubbundle y := fun y ↦ (CR.kerProj hη hηc y (W y)).property
    have heJV := (contMDiffAt_section_iff (IB := I) (F := E) (E := TangentSpace I)
      (s := fun y ↦ (CR.J y ⟨V y, hVmem y⟩).val) x₀).1 (CR.contMDiffAt_J_apply hV hVmem)
    refine heJV.congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with y hy
    rw [ContinuousLinearMap.inCoordinates_eq (F := E) (E := TangentSpace I) (F' := E)
        (E' := TangentSpace I) (x₀ := x₀) (x := y) (y₀ := x₀) (y := y) hy hy]
    change ((e.continuousLinearEquivAt ℝ y hy)
        ((CR.toAlmostContact hη hηc y).φ ((e.continuousLinearEquivAt ℝ y hy).symm w))) =
      (e ⟨y, (CR.J y ⟨V y, hVmem y⟩).val⟩).2
    rw [Trivialization.symm_continuousLinearEquivAt_eq, Trivialization.symmL_apply e hy]
    have hφeq : (CR.toAlmostContact hη hηc y).φ (e.symm y w) = (CR.J y ⟨V y, hVmem y⟩).val := by
      rw [CR.toAlmostContact_φ_apply]; congr 1
    rw [hφeq, Trivialization.coe_continuousLinearEquivAt_eq,
      e.continuousLinearMapAt_apply_of_mem ℝ hy]

@[simp, grind =]
theorem phiSection_apply {η : SmoothForm I M ℝ 1} (hη : IsPseudohermitianForm η CR)
    (hηc : η.IsContactForm) (x : M) (v : TangentSpace I x) :
    CR.phiSection hη hηc x v = (CR.toAlmostContact hη hηc x).φ v := by rfl

end AlmostCRStructure

namespace SmoothCRStructure

variable (CR : SmoothCRStructure I M)

private def contactFlatSection (η : SmoothForm I M ℝ 1) :
    BilinearSection I E (fun x : M ↦ TangentSpace I x) ℝ ∞ :=
  ⟨η.contactFlat, η.contMDiff_contactFlat⟩

private def dEtaFlatSection (η : SmoothForm I M ℝ 1) :
    BilinearSection I E (fun x : M ↦ TangentSpace I x) ℝ ∞ :=
  ⟨SmoothTwoForm.flat (mextDerivₗ I 1 η), SmoothTwoForm.contMDiff_flat (mextDerivₗ I 1 η)⟩

/-- The smooth **Tanaka--Webster bilinear metric section**
`g_x(u, v) = (1/2) dη_x(φ_x u, v) + η_x(u) η_x(v)` associated with a strictly pseudoconvex
pseudohermitian `1`-form `η` on a smooth CR manifold. -/
def toBilinearSection {η : SmoothForm I M ℝ 1}
    (hη : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure) :
    BilinearSection I E (fun x : M ↦ TangentSpace I x) ℝ ∞ :=
  have : ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) := fun _ ↦ inferInstance
  (1 / 2 : ℝ) • (SmoothTwoForm.flatComp (mextDerivₗ I 1 η)
      (CR.toAlmostCRStructure.phiSection hη.toIsPseudohermitianForm hη.isContactForm)) +
    (contactFlatSection η - dEtaFlatSection η)

@[simp, grind =]
theorem toBilinearSection_apply {η : SmoothForm I M ℝ 1}
    (hη : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure) (x : M) (u v : TangentSpace I x) :
    CR.toBilinearSection hη x u v =
      (1 / 2 : ℝ) * mextDeriv η.val x
          ![(CR.toAlmostCRStructure.toAlmostContact hη.toIsPseudohermitianForm
            hη.isContactForm x).φ u, v] +
        η.val x ![u] * η.val x ![v] := by
  have : ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) := fun _ ↦ inferInstance
  have hdef : CR.toBilinearSection hη =
      (1 / 2 : ℝ) • (SmoothTwoForm.flatComp (mextDerivₗ I 1 η)
          (CR.toAlmostCRStructure.phiSection hη.toIsPseudohermitianForm hη.isContactForm)) +
        (contactFlatSection η - dEtaFlatSection η) := rfl
  rw [hdef]
  simp only [ContMDiffSection.coe_add, ContMDiffSection.coe_smul, ContMDiffSection.coe_sub,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, add_apply, smul_apply, sub_apply,
    SmoothTwoForm.flatComp_apply, ContinuousLinearMap.comp_apply,
    AlmostCRStructure.phiSection_apply, SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply,
    mextDerivₗ_apply, smul_eq_mul]
  change (1 / 2 : ℝ) * mextDeriv η.val x
      ![(CR.toAlmostCRStructure.toAlmostContact hη.toIsPseudohermitianForm
        hη.isContactForm x).φ u, v] +
      ((contactFlatSection η x) u v - (dEtaFlatSection η x) u v) = _
  have h1 : (contactFlatSection η x) u v =
      mextDeriv η.val x ![u, v] + η.val x ![u] * η.val x ![v] :=
    η.contactFlat_apply x u v
  have h2 : (dEtaFlatSection η x) u v = mextDeriv η.val x ![u, v] := by
    simp [dEtaFlatSection, SmoothTwoForm.flat_apply]
  rw [h1, h2]; ring

private theorem mextDeriv_phi_apply_eq {η : SmoothForm I M ℝ 1}
    (hη : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure) (x : M) (u v : TangentSpace I x) :
    mextDeriv η.val x
        ![(CR.toAlmostCRStructure.toAlmostContact hη.toIsPseudohermitianForm
          hη.isContactForm x).φ u, v] =
      2 * leviForm η CR.toAlmostCRStructure x
        (CR.toAlmostCRStructure.kerProj hη.toIsPseudohermitianForm hη.isContactForm x u)
        (CR.toAlmostCRStructure.kerProj hη.toIsPseudohermitianForm hη.isContactForm x v) := by
  set vD := CR.toAlmostCRStructure.kerProj hη.toIsPseudohermitianForm hη.isContactForm x v
  have hv : v = vD.val + η.val x ![v] • η.reebVectorField x := by
    simp [vD, AlmostCRStructure.coe_kerProj_apply]
  rw [AlmostCRStructure.toAlmostContact_φ_apply]
  conv_lhs => rw [hv]
  rw [SmoothForm.mextDeriv_eq_bilinFormAt, map_add, map_smul, smul_eq_mul,
    ← SmoothForm.mextDeriv_eq_bilinFormAt, ← SmoothForm.mextDeriv_eq_bilinFormAt,
    hη.isContactForm.mextDeriv_reebVectorField_right, mul_zero, add_zero, leviForm_def]
  ring

/-- The Tanaka--Webster bilinear section is symmetric and strictly positive definite. -/
theorem toBilinearSection_mem {η : SmoothForm I M ℝ 1}
    (hη : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure) :
    CR.toBilinearSection hη ∈
      positiveDefiniteBilinearSections I ∞ E (fun x : M ↦ TangentSpace I x) := by
  rw [mem_positiveDefiniteBilinearSections, mem_symmetricBilinearSections]
  refine ⟨fun x u v ↦ ?_, fun x v hv ↦ ?_⟩
  · rw [toBilinearSection_apply, toBilinearSection_apply, mextDeriv_phi_apply_eq CR hη,
      mextDeriv_phi_apply_eq CR hη, CR.leviForm_symm hη.toIsPseudohermitianForm]; ring
  · set vD := CR.toAlmostCRStructure.kerProj hη.toIsPseudohermitianForm hη.isContactForm x v
    have heq : CR.toBilinearSection hη x v v =
        leviForm η CR.toAlmostCRStructure x vD vD + η.val x ![v] * η.val x ![v] := by
      rw [toBilinearSection_apply, mextDeriv_phi_apply_eq CR hη]; ring
    have hsum : leviForm η CR.toAlmostCRStructure x vD vD + η.val x ![v] * η.val x ![v] = 0 →
        False := fun h0 ↦ by
      have hl0 : leviForm η CR.toAlmostCRStructure x vD vD = 0 := by
        linarith [hη.nonneg x vD, mul_self_nonneg (η.val x ![v])]
      have he0 : η.val x ![v] = 0 := mul_self_eq_zero.mp <| by
        linarith [hη.nonneg x vD, mul_self_nonneg (η.val x ![v])]
      have hvD0 : vD = 0 := by by_contra hne; exact (hη.pos hne).ne' hl0
      apply hv
      have hvv : v = vD.val + η.val x ![v] • η.reebVectorField x := by
        simp [vD, AlmostCRStructure.coe_kerProj_apply]
      rw [hvv, hvD0, he0, Submodule.coe_zero, zero_smul, add_zero]
    rw [heq]
    exact lt_of_le_of_ne (add_nonneg (hη.nonneg x vD) (mul_self_nonneg _)) (Ne.symm hsum)

/-- The smooth **Tanaka--Webster Riemannian metric** induced by `(CR, η)`. -/
def toRiemannianMetric {η : SmoothForm I M ℝ 1}
    (hη : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure) :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
  ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    (CR.toBilinearSection hη) (CR.toBilinearSection_mem hη)

@[simp, grind =]
theorem toRiemannianMetric_inner {η : SmoothForm I M ℝ 1}
    (hη : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure) (x : M) (u v : TangentSpace I x) :
    (CR.toRiemannianMetric hη).inner x u v =
      (1 / 2 : ℝ) * mextDeriv η.val x
          ![(CR.toAlmostCRStructure.toAlmostContact hη.toIsPseudohermitianForm
            hη.isContactForm x).φ u, v] +
        η.val x ![u] * η.val x ![v] := by
  rw [toRiemannianMetric, ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner,
    CR.toBilinearSection_apply]

private def tangentSpaceOfWithMetric {g : ContMDiffRiemannianMetric I ∞ E
    (fun x : M ↦ TangentSpace I x)} (x : WithMetric g) :
    TangentSpace I x ≃ₗ[ℝ] TangentSpace I x.ofWithMetric where
  toFun := mfderiv I I WithMetric.ofWithMetric x
  invFun := mfderiv I I (WithMetric.toWithMetric g) x.ofWithMetric
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  left_inv v := WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric x v
  right_inv v := by
    have h := WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g) x.ofWithMetric v
    rw [WithMetric.toWithMetric_ofWithMetric] at h; exact h

private def withMetricPointwiseAlmostContact {η : SmoothForm I M ℝ 1}
    (hη : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure)
    (x : WithMetric (CR.toRiemannianMetric hη)) :
    AlmostContactStructure (TangentSpace I x) :=
  let e : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x.ofWithMetric := tangentSpaceOfWithMetric x
  let S := CR.toAlmostCRStructure.toAlmostContact hη.toIsPseudohermitianForm
    hη.isContactForm x.ofWithMetric
  { φ := e.symm.toLinearMap.comp (S.φ.comp e.toLinearMap)
    ξ := e.symm S.ξ
    η := S.η.comp e.toLinearMap
    η_ξ := by simp [S.η_ξ]
    φ_apply_φ := fun v ↦ by simp [S.φ_apply_φ] }

private theorem withMetricPointwiseAlmostContact_φ_apply {η : SmoothForm I M ℝ 1}
    (hη : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure)
    (x : WithMetric (CR.toRiemannianMetric hη)) (v : TangentSpace I x) :
    mfderiv I I WithMetric.ofWithMetric x
        ((CR.withMetricPointwiseAlmostContact hη x).φ v) =
      (CR.toAlmostCRStructure.toAlmostContact hη.toIsPseudohermitianForm
        hη.isContactForm x.ofWithMetric).φ (mfderiv I I WithMetric.ofWithMetric x v) := by
  change (tangentSpaceOfWithMetric x) ((tangentSpaceOfWithMetric x).symm _) = _
  exact (tangentSpaceOfWithMetric x).apply_symm_apply _

private theorem withMetricPointwiseAlmostContact_ξ {η : SmoothForm I M ℝ 1}
    (hη : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure)
    (x : WithMetric (CR.toRiemannianMetric hη)) :
    mfderiv I I WithMetric.ofWithMetric x (CR.withMetricPointwiseAlmostContact hη x).ξ =
      η.reebVectorField x.ofWithMetric := by
  change (tangentSpaceOfWithMetric x) ((tangentSpaceOfWithMetric x).symm _) = _
  rw [(tangentSpaceOfWithMetric x).apply_symm_apply]; rfl

private theorem withMetricPointwiseAlmostContact_η_apply {η : SmoothForm I M ℝ 1}
    (hη : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure)
    (x : WithMetric (CR.toRiemannianMetric hη)) (v : TangentSpace I x) :
    (CR.withMetricPointwiseAlmostContact hη x).η v =
      η.val x.ofWithMetric ![mfderiv I I WithMetric.ofWithMetric x v] := by
  change (CR.toAlmostCRStructure.toAlmostContact hη.toIsPseudohermitianForm
    hη.isContactForm x.ofWithMetric).η (mfderiv I I WithMetric.ofWithMetric x v) = _
  exact AlmostCRStructure.toAlmostContact_η_apply ..

omit [FiniteDimensional ℝ E] in
private theorem isInvertible_mfderiv_ofWithMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : WithMetric g) :
    (mfderiv I I (WithMetric.ofWithMetric : WithMetric g → M) x).IsInvertible := by
  rw [WithMetric.mfderiv_ofWithMetric]
  exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ _)

omit [FiniteDimensional ℝ E] in
private theorem isInvertible_mfderiv_toWithMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (y : M) :
    (mfderiv I I (WithMetric.toWithMetric g) y).IsInvertible := by
  rw [WithMetric.mfderiv_toWithMetric]
  exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ _)

omit [FiniteDimensional ℝ E] in
private theorem mpullback_ofWithMetric_apply
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (W : Π y : M, TangentSpace I y) (x : WithMetric g) :
    VectorField.mpullback I I WithMetric.ofWithMetric W x =
      mfderiv I I (WithMetric.toWithMetric g) x.ofWithMetric (W x.ofWithMetric) := by
  have hinv : (mfderiv I I (WithMetric.ofWithMetric : WithMetric g → M) x).inverse =
      mfderiv I I (WithMetric.toWithMetric g) x.ofWithMetric :=
    ContinuousLinearMap.inverse_eq
      (ContinuousLinearMap.ext fun v ↦
        WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g) x.ofWithMetric v)
      (ContinuousLinearMap.ext fun v ↦
        WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric x v)
  rw [VectorField.mpullback_apply, hinv]

omit [FiniteDimensional ℝ E] in
private theorem mpullback_toWithMetric_apply
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (V : Π z : WithMetric g, TangentSpace I z) (z : WithMetric g) :
    VectorField.mpullback I I (WithMetric.toWithMetric g) V z.ofWithMetric =
      mfderiv I I WithMetric.ofWithMetric z (V z) := by
  have hinv : (mfderiv I I (WithMetric.toWithMetric g) z.ofWithMetric).inverse =
      mfderiv I I WithMetric.ofWithMetric z :=
    ContinuousLinearMap.inverse_eq
      (ContinuousLinearMap.ext fun v ↦ WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric z v)
      (ContinuousLinearMap.ext fun v ↦
        WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g) z.ofWithMetric v)
  rw [VectorField.mpullback_apply, hinv]

/-- The **induced almost contact metric structure** `(φ, ξ, η, g)` on `WithMetric g` constructed
from a strictly pseudoconvex smooth CR manifold `(M, CR, η)`. -/
def toAlmostContactMetric {η : SmoothForm I M ℝ 1}
    (hη : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure) :
    AlmostContactMetricStructure I (WithMetric (CR.toRiemannianMetric hη)) where
  toAlmostContact := CR.withMetricPointwiseAlmostContact hη
  contMDiff_ξ := by
    let g := CR.toRiemannianMetric hη
    refine (hη.isContactForm.contMDiff_reebVectorField.mpullback_vectorField
      (WithMetric.contMDiff_ofWithMetric (g := g)) (isInvertible_mfderiv_ofWithMetric g)
      le_rfl).congr fun x ↦ TotalSpace.ext rfl (heq_of_eq ?_)
    exact (mpullback_ofWithMetric_apply g η.reebVectorField x).symm
  contMDiff_φ_apply X hX := by
    let g := CR.toRiemannianMetric hη
    let X' := VectorField.mpullback I I (WithMetric.toWithMetric g) X
    have hX' : CMDiff ∞ (T% X') :=
      hX.mpullback_vectorField (WithMetric.contMDiff_toWithMetric (g := g))
        (isInvertible_mfderiv_toWithMetric g) le_rfl
    have hφX' : CMDiff ∞ (T% fun y : M ↦
        (CR.toAlmostCRStructure.toAlmostContact hη.toIsPseudohermitianForm
          hη.isContactForm y).φ (X' y)) := fun y ↦
      ((CR.toAlmostCRStructure.phiSection hη.toIsPseudohermitianForm
        hη.isContactForm).contMDiff.contMDiffAt).clm_bundle_apply (hX' y)
    refine (hφX'.mpullback_vectorField (WithMetric.contMDiff_ofWithMetric (g := g))
      (isInvertible_mfderiv_ofWithMetric g) le_rfl).congr fun x ↦
        TotalSpace.ext rfl (heq_of_eq ?_)
    rw [mpullback_ofWithMetric_apply]
    have hX'x : X' x.ofWithMetric = mfderiv I I WithMetric.ofWithMetric x (X x) :=
      mpullback_toWithMetric_apply g X x
    rw [hX'x]; rfl
  inner_φ_φ x u v := by
    rw [WithMetric.inner_def, WithMetric.inner_def, withMetricPointwiseAlmostContact_φ_apply,
      withMetricPointwiseAlmostContact_φ_apply, withMetricPointwiseAlmostContact_η_apply,
      withMetricPointwiseAlmostContact_η_apply]
    set S := CR.toAlmostCRStructure.toAlmostContact hη.toIsPseudohermitianForm
      hη.isContactForm x.ofWithMetric
    set uM := mfderiv I I WithMetric.ofWithMetric x u
    set vM := mfderiv I I WithMetric.ofWithMetric x v
    rw [toRiemannianMetric_inner, toRiemannianMetric_inner]
    have hηu : η.val x.ofWithMetric ![S.φ uM] = 0 := by simpa [S] using S.η_φ uM
    have hηv : η.val x.ofWithMetric ![S.φ vM] = 0 := by simpa [S] using S.η_φ vM
    rw [hηu, hηv, mul_zero, add_zero]
    set uD := CR.toAlmostCRStructure.kerProj hη.toIsPseudohermitianForm hη.isContactForm
      x.ofWithMetric uM
    set vD := CR.toAlmostCRStructure.kerProj hη.toIsPseudohermitianForm hη.isContactForm
      x.ofWithMetric vM
    have hφφu : S.φ (S.φ uM) = -uD.val := by
      rw [S.φ_apply_φ]; simp [S, uD, AlmostCRStructure.coe_kerProj_apply]; abel
    rw [hφφu, mextDeriv_apply_neg_left,
      show S.φ vM = (CR.J x.ofWithMetric vD).val from AlmostCRStructure.toAlmostContact_φ_apply ..,
      mextDeriv_apply_swap, neg_neg]
    have hsym := CR.leviForm_symm hη.toIsPseudohermitianForm x.ofWithMetric vD uD
    have hphi := mextDeriv_phi_apply_eq CR hη x.ofWithMetric uM vM
    rw [leviForm_def, leviForm_def] at hsym
    rw [show (1 / 2 : ℝ) * mextDeriv η.val x.ofWithMetric ![S.φ uM, vM] =
      leviForm η CR.toAlmostCRStructure x.ofWithMetric uD vD by rw [hphi]; ring, leviForm_def]
    linarith

@[simp, grind =]
theorem toAlmostContactMetric_φ_apply {η : SmoothForm I M ℝ 1}
    (hη : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure)
    (x : WithMetric (CR.toRiemannianMetric hη)) (v : TangentSpace I x) :
    mfderiv I I WithMetric.ofWithMetric x ((CR.toAlmostContactMetric hη).φ x v) =
      (CR.toAlmostCRStructure.toAlmostContact hη.toIsPseudohermitianForm
        hη.isContactForm x.ofWithMetric).φ (mfderiv I I WithMetric.ofWithMetric x v) :=
  CR.withMetricPointwiseAlmostContact_φ_apply hη x v

@[simp, grind =]
theorem toAlmostContactMetric_ξ {η : SmoothForm I M ℝ 1}
    (hη : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure)
    (x : WithMetric (CR.toRiemannianMetric hη)) :
    mfderiv I I WithMetric.ofWithMetric x ((CR.toAlmostContactMetric hη).ξ x) =
      η.reebVectorField x.ofWithMetric :=
  CR.withMetricPointwiseAlmostContact_ξ hη x

@[simp, grind =]
theorem toAlmostContactMetric_η_apply {η : SmoothForm I M ℝ 1}
    (hη : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure)
    (x : WithMetric (CR.toRiemannianMetric hη)) (v : TangentSpace I x) :
    (CR.toAlmostContactMetric hη).η x v =
      η.val x.ofWithMetric ![mfderiv I I WithMetric.ofWithMetric x v] :=
  CR.withMetricPointwiseAlmostContact_η_apply hη x v

/-- **The induced almost contact metric structure is contact metric** (`dη = Φ`). -/
theorem isContactMetric_toAlmostContactMetric {η : SmoothForm I M ℝ 1}
    (hη : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure) :
    (CR.toAlmostContactMetric hη).IsContactMetric := by
  rw [AlmostContactMetricStructure.isContactMetric_iff]
  intro X Y hX hY x
  let g := CR.toRiemannianMetric hη
  let X' := VectorField.mpullback I I (WithMetric.toWithMetric g) X
  let Y' := VectorField.mpullback I I (WithMetric.toWithMetric g) Y
  have hX' : CMDiff ∞ (T% X') :=
    hX.mpullback_vectorField (WithMetric.contMDiff_toWithMetric (g := g))
      (isInvertible_mfderiv_toWithMetric g) le_rfl
  have hY' : CMDiff ∞ (T% Y') :=
    hY.mpullback_vectorField (WithMetric.contMDiff_toWithMetric (g := g))
      (isInvertible_mfderiv_toWithMetric g) le_rfl
  have hpbX := fun z : WithMetric g ↦ mpullback_toWithMetric_apply g X z
  have hpbY := fun z : WithMetric g ↦ mpullback_toWithMetric_apply g Y z
  have hηY : (fun z : WithMetric g ↦ (CR.toAlmostContactMetric hη).η z (Y z)) =
      (fun y : M ↦ η.val y ![Y' y]) ∘ WithMetric.ofWithMetric := funext fun z ↦ by
    rw [toAlmostContactMetric_η_apply, Function.comp_apply, ← hpbY z]
  have hηX : (fun z : WithMetric g ↦ (CR.toAlmostContactMetric hη).η z (X z)) =
      (fun y : M ↦ η.val y ![X' y]) ∘ WithMetric.ofWithMetric := funext fun z ↦ by
    rw [toAlmostContactMetric_η_apply, Function.comp_apply, ← hpbX z]
  have hbr : mfderiv I I WithMetric.ofWithMetric x (mlieBracket I X Y x) =
      mlieBracket I X' Y' x.ofWithMetric := by
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold I (minSmoothness ℝ 2) (WithMetric g) := IsManifold.of_le (n := ∞) (by simp)
    have hpbBr := VectorField.mpullback_mlieBracket (I := I) (I' := I)
      (f := WithMetric.toWithMetric g) (V := X) (W := Y) (x₀ := x.ofWithMetric)
      (by simpa using (hX x).mdifferentiableAt (by simp))
      (by simpa using (hY x).mdifferentiableAt (by simp))
      (WithMetric.contMDiff_toWithMetric (g := g) x.ofWithMetric) (le_rfl : minSmoothness ℝ 2 ≤ _)
    exact (mpullback_toWithMetric_apply g (mlieBracket I X Y) x).symm.trans hpbBr
  have h2d : (CR.toAlmostContactMetric hη).twoDEta X Y x =
      mextDeriv η.val x.ofWithMetric ![X' x.ofWithMetric, Y' x.ofWithMetric] := by
    rw [AlmostContactMetricStructure.twoDEta_def, hηY, hηX,
      WithMetric.mvfderiv_comp_ofWithMetric_apply, WithMetric.mvfderiv_comp_ofWithMetric_apply,
      toAlmostContactMetric_η_apply, hbr, SmoothForm.mextDeriv_apply_one
        ((hX' x.ofWithMetric).mdifferentiableAt (by simp))
        ((hY' x.ofWithMetric).mdifferentiableAt (by simp)),
      ← hpbX x, ← hpbY x]
  rw [AlmostContactMetricStructure.extDerivEta_def, h2d, WithMetric.inner_def,
    toRiemannianMetric_inner, toAlmostContactMetric_φ_apply]
  set S := CR.toAlmostCRStructure.toAlmostContact hη.toIsPseudohermitianForm
    hη.isContactForm x.ofWithMetric
  set Xx := mfderiv I I WithMetric.ofWithMetric x (X x)
  set Yx := mfderiv I I WithMetric.ofWithMetric x (Y x)
  have hηφ : η.val x.ofWithMetric ![S.φ Yx] = 0 := by simpa [S] using S.η_φ Yx
  rw [hηφ, mul_zero, add_zero]
  set uD := CR.toAlmostCRStructure.kerProj hη.toIsPseudohermitianForm hη.isContactForm
    x.ofWithMetric Xx
  set vD := CR.toAlmostCRStructure.kerProj hη.toIsPseudohermitianForm hη.isContactForm
    x.ofWithMetric Yx
  have hXeq : Xx = uD.val + η.val x.ofWithMetric ![Xx] • η.reebVectorField x.ofWithMetric := by
    simp [uD, AlmostCRStructure.coe_kerProj_apply]
  have hYeq : Yx = vD.val + η.val x.ofWithMetric ![Yx] • η.reebVectorField x.ofWithMetric := by
    simp [vD, AlmostCRStructure.coe_kerProj_apply]
  have hXY : mextDeriv η.val x.ofWithMetric ![X' x.ofWithMetric, Y' x.ofWithMetric] =
      mextDeriv η.val x.ofWithMetric ![uD.val, vD.val] := by
    let B := (mextDerivₗ I 1 η).bilinFormAt x.ofWithMetric
    rw [show X' x.ofWithMetric = Xx from hpbX x, show Y' x.ofWithMetric = Yx from hpbY x,
      SmoothForm.mextDeriv_eq_bilinFormAt, SmoothForm.mextDeriv_eq_bilinFormAt]
    change B Xx Yx = B uD.val vD.val
    have hl : B (η.reebVectorField x.ofWithMetric) vD.val = 0 := by
      change ((mextDerivₗ I 1 η).bilinFormAt x.ofWithMetric) _ vD.val = 0
      rw [← SmoothForm.mextDeriv_eq_bilinFormAt]
      exact hη.isContactForm.mextDeriv_reebVectorField_left _ _
    have hr1 : B uD.val (η.reebVectorField x.ofWithMetric) = 0 := by
      change ((mextDerivₗ I 1 η).bilinFormAt x.ofWithMetric) uD.val _ = 0
      rw [← SmoothForm.mextDeriv_eq_bilinFormAt]
      exact hη.isContactForm.mextDeriv_reebVectorField_right _ _
    have hr2 : B (η.reebVectorField x.ofWithMetric) (η.reebVectorField x.ofWithMetric) = 0 := by
      change ((mextDerivₗ I 1 η).bilinFormAt x.ofWithMetric) _ _ = 0
      rw [← SmoothForm.mextDeriv_eq_bilinFormAt]
      exact hη.isContactForm.mextDeriv_reebVectorField_left _ _
    rw [hXeq, hYeq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hl, hr1, hr2, mul_zero, add_zero]
  rw [hXY, ← CR.mextDeriv_J_J_of_isPseudohermitianForm hη.toIsPseudohermitianForm
      x.ofWithMetric uD vD,
    show S.φ Xx = (CR.J x.ofWithMetric uD).val from AlmostCRStructure.toAlmostContact_φ_apply ..,
    show S.φ Yx = (CR.J x.ofWithMetric vD).val from AlmostCRStructure.toAlmostContact_φ_apply ..]

end SmoothCRStructure

end ContactMetricBridge

/-! ### Degeneracy of `dη` for Contact Forms -/

section Degeneracy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- For any contact `1`-form `η`, the flat map `(dη)_x♭ : T_x M → T_x^* M` is never bijective
(the Reeb vector field `R_η(x) ≠ 0` lies in its kernel). -/
theorem not_bijective_flat_mextDeriv {η : SmoothForm I M ℝ 1} (hη : η.IsContactForm) (x : M) :
    ¬ Bijective (SmoothTwoForm.flat (mextDerivₗ I 1 η) x) := by
  intro hbij
  have hzero : SmoothTwoForm.flat (mextDerivₗ I 1 η) x (η.reebVectorField x) = 0 := by
    ext w
    rw [SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply, zero_apply]
    exact hη.mextDeriv_reebVectorField_left x w
  exact hη.reebVectorField_ne_zero x (hbij.injective (hzero.trans (map_zero _).symm))

/-- For any contact `1`-form `η` on a nonempty finite-dimensional manifold, `dη` is never a
symplectic `2`-form. -/
theorem not_isSymplectic_mextDeriv {η : SmoothForm I M ℝ 1} (hη : η.IsContactForm)
    [Nonempty M] : ¬ SmoothTwoForm.IsSymplectic (mextDerivₗ I 1 η) := by
  intro hsymp
  obtain ⟨x⟩ := ‹Nonempty M›
  exact not_bijective_flat_mextDeriv hη x (hsymp.isNondegenerate.isInvertible_flat x).bijective

end Degeneracy

end CRGeometry
