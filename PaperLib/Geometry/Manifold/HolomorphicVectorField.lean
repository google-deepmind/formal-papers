module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars
public import TauCeti.Geometry.Symplectic.Complex.Complexification
public import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis
public import TauCeti.LinearAlgebra.Complex.Conjugation

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Realification of $(1,0)$-Vector Fields and Holomorphic Lie Brackets

Canonical identification between $(1,0)$-vector fields on a complex manifold $M$ and real vector
fields on $M$, the fiberwise $\mathbb{C}$-linear isomorphism with the $+i$-eigenspace of the
complexified almost complex structure $J_M$, preservation of regularity, and compatibility of the
holomorphic Lie bracket with $J_M$. All results are proved under standard Lean axioms.

## Main declarations

- `Manifold.realVectorField`, `Manifold.realVectorField_def`, `Manifold.realVectorField_apply`:
  real vector field $V^\circ$ associated to a $(1,0)$-vector field $V$.
- `Manifold.ofRealVectorField`, `Manifold.ofRealVectorField_def`,
  `Manifold.ofRealVectorField_apply`: inverse map $X \mapsto X^\#$ from real to $(1,0)$-vector
  fields.
- `Manifold.realVectorField_ofRealVectorField`, `Manifold.ofRealVectorField_realVectorField`,
  `Manifold.realVectorField_add`, `Manifold.realVectorField_smul_real`,
  `Manifold.realVectorField_I_smul`: algebraic identities and $J_M$-intertwining.
- `Manifold.holomorphicTangentSpaceEquiv`, `Manifold.holomorphicTangentSpaceEquiv_apply`,
  `Manifold.holomorphicTangentSpaceEquiv_symm_apply`: $\mathbb{C}$-linear isomorphism
  $T^{1,0}_x M \simeq_{\mathbb{C}} \ker(J_{M, x} \otimes \mathbb{C} - i\,\mathrm{id})$.
- `Manifold.contMDiff_realVectorField`, `Manifold.mdifferentiable_realVectorField`: regularity
  preservation under realification.
- `Manifold.realVectorField_mlieBracket`, `Manifold.mlieBracket_ofComplexManifold_left`,
  `Manifold.mlieBracket_ofComplexManifold_right`: Lie bracket realification $[U, V]^\circ =
  [U^\circ, V^\circ]$ and $J_M$-bilinearity for holomorphic vector fields.

## References

- K. Yano and S. Ishihara, *Tangent and Cotangent Bundles: Differential Geometry*, Marcel Dekker,
  1973, Chapter I.
- M. Abate and G. Patrizio, *Finsler Metrics — A Global Approach*, Lecture Notes in Mathematics
  1591, Springer, 1994, Chapter 2.
* Xiyun Xu, Ming Xu, *Left invariant complex Finsler metrics on a complex Lie group*,
  arXiv:2512.19353 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bundle Filter Function Set Topology VectorField
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold TensorProduct

noncomputable section

namespace Manifold

section RealificationBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The real vector field $V^\circ$ on $M$ corresponding to a complex vector field $V$ of type
$(1,0)$ under the canonical identification $T^{1,0}M \cong TM$. -/
def realVectorField (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x)
    (x : M) : TangentSpace 𝓘(ℝ, E) x :=
  (tangentSpaceCastModel 𝓘(ℝ, E) x).symm (tangentSpaceCastModel 𝓘(ℂ, E) x (V x))

/-- Definitional formula for `Manifold.realVectorField`. -/
theorem realVectorField_def (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x) (x : M) :
    realVectorField V x =
      (tangentSpaceCastModel 𝓘(ℝ, E) x).symm (tangentSpaceCastModel 𝓘(ℂ, E) x (V x)) :=
  rfl

/-- Pointwise evaluation of `Manifold.realVectorField`. -/
@[simp, grind =]
theorem realVectorField_apply (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x) (x : M) :
    realVectorField V x =
      (tangentSpaceCastModel 𝓘(ℝ, E) x).symm (tangentSpaceCastModel 𝓘(ℂ, E) x (V x)) :=
  rfl

/-- The complex vector field of type $(1,0)$ corresponding to a real vector field $X$ on $M$. -/
def ofRealVectorField (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x)
    (x : M) : TangentSpace 𝓘(ℂ, E) x :=
  (tangentSpaceCastModel 𝓘(ℂ, E) x).symm (tangentSpaceCastModel 𝓘(ℝ, E) x (X x))

/-- Definitional formula for `Manifold.ofRealVectorField`. -/
theorem ofRealVectorField_def (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (x : M) :
    ofRealVectorField X x =
      (tangentSpaceCastModel 𝓘(ℂ, E) x).symm (tangentSpaceCastModel 𝓘(ℝ, E) x (X x)) :=
  rfl

/-- Pointwise evaluation of `Manifold.ofRealVectorField`. -/
@[simp, grind =]
theorem ofRealVectorField_apply (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (x : M) :
    ofRealVectorField X x =
      (tangentSpaceCastModel 𝓘(ℂ, E) x).symm (tangentSpaceCastModel 𝓘(ℝ, E) x (X x)) :=
  rfl

/-- `realVectorField` is a left inverse to `ofRealVectorField`. -/
@[simp, grind =]
theorem realVectorField_ofRealVectorField (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) :
    realVectorField (ofRealVectorField X) = X := by
  funext x
  simp

/-- `ofRealVectorField` is a left inverse to `realVectorField`. -/
@[simp, grind =]
theorem ofRealVectorField_realVectorField (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x) :
    ofRealVectorField (realVectorField V) = V := by
  funext x
  simp

/-- Additivity of `Manifold.realVectorField`. -/
theorem realVectorField_add (U V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x) :
    realVectorField (U + V) = realVectorField U + realVectorField V := by
  funext x
  simp [map_add]

/-- Real scalar homogeneity of `Manifold.realVectorField`. -/
theorem realVectorField_smul_real (c : ℝ) (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x) :
    realVectorField (c • V) = c • realVectorField V := by
  funext x
  rfl

end RealificationBasic

section Realification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Multiplication by $i$ on a $(1,0)$-vector field corresponds under $\cdot^\circ$ to applying
the canonical almost complex structure $J_M$ on $TM$. -/
@[grind =]
theorem realVectorField_I_smul (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x) (x : M) :
    realVectorField (Complex.I • V) x =
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x (realVectorField V x) :=
  (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x
    (realVectorField V x)).symm

/-- The canonical $\mathbb{C}$-linear isomorphism between the holomorphic tangent space
`TangentSpace 𝓘(ℂ, E) x` and the $+i$-eigenspace
$T^{1,0}_x M \subset \mathbb{C} \otimes_{\mathbb{R}} T_x M$
of the complexified almost complex structure. -/
def holomorphicTangentSpaceEquiv (x : M) :
    TangentSpace 𝓘(ℂ, E) x ≃ₗ[ℂ]
      Module.End.eigenspace
        (((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt
          x).toLinearMap.baseChange ℂ) Complex.I where
  toFun v :=
    ⟨TauCeti.AlmostComplexStructure.holomorphicPart
        ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt x)
        ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm (tangentSpaceCastModel 𝓘(ℂ, E) x v)),
      TauCeti.AlmostComplexStructure.holomorphicPart_mem_eigenspace_baseChange_I _ _⟩
  invFun w :=
    (tangentSpaceCastModel 𝓘(ℂ, E) x).symm
      (tangentSpaceCastModel 𝓘(ℝ, E) x
        ((2 : ℝ) • TauCeti.realPart (TangentSpace 𝓘(ℝ, E) x) w))
  left_inv v := by
    simp [TauCeti.AlmostComplexStructure.realPart_holomorphicPart, smul_smul]
  right_inv w := by
    ext1
    have hw : (w : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, E) x) ∈
        Module.End.eigenspace (((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
          E M).almostComplexStructureAt x).toLinearMap.baseChange ℂ) Complex.I := w.property
    rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart
        (TangentSpace 𝓘(ℝ, E) x) (w : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, E) x),
      TauCeti.AlmostComplexStructure.one_tmul_add_I_tmul_mem_eigenspace_baseChange_I_iff] at hw
    apply TauCeti.complexification_ext
    · simp [TauCeti.AlmostComplexStructure.realPart_holomorphicPart, smul_smul]
    · simp [TauCeti.AlmostComplexStructure.imaginaryPart_holomorphicPart, smul_smul, hw]
  map_add' u v := by
    ext1
    simp [map_add]
  map_smul' c v := by
    ext1
    set J :=
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt x
    let u : TangentSpace 𝓘(ℝ, E) x :=
      (tangentSpaceCastModel 𝓘(ℝ, E) x).symm (tangentSpaceCastModel 𝓘(ℂ, E) x v)
    have hre : (tangentSpaceCastModel 𝓘(ℝ, E) x).symm
        (tangentSpaceCastModel 𝓘(ℂ, E) x ((c.re : ℂ) • v)) = c.re • u := rfl
    have him : (tangentSpaceCastModel 𝓘(ℝ, E) x).symm
        (tangentSpaceCastModel 𝓘(ℂ, E) x (((c.im : ℂ) * Complex.I) • v)) = c.im • J u := by
      have h1 : ((c.im : ℂ) * Complex.I) • v = c.im • (Complex.I • v) := by
        rw [mul_smul]
        rfl
      have hJu : J u = (tangentSpaceCastModel 𝓘(ℝ, E) x).symm
          (tangentSpaceCastModel 𝓘(ℂ, E) x (Complex.I • v)) := by
        rw [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
        exact (realVectorField_I_smul (fun _ ↦ v) x).symm
      rw [h1, hJu]
      rfl
    change J.holomorphicPart
        ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm (tangentSpaceCastModel 𝓘(ℂ, E) x (c • v))) =
      c • J.holomorphicPart u
    nth_rw 1 [← Complex.re_add_im c]
    rw [add_smul, map_add, map_add, hre, him, map_add, map_smul, map_smul,
      TauCeti.AlmostComplexStructure.holomorphicPart_apply_apply]
    (conv_rhs => rw [← Complex.re_add_im c])
    simp only [add_smul, mul_smul]
    rfl

/-- Pointwise evaluation of `Manifold.holomorphicTangentSpaceEquiv`. -/
@[simp, grind =]
theorem holomorphicTangentSpaceEquiv_apply (x : M) (v : TangentSpace 𝓘(ℂ, E) x) :
    (holomorphicTangentSpaceEquiv x v : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, E) x) =
      TauCeti.AlmostComplexStructure.holomorphicPart
        ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt x)
        ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm (tangentSpaceCastModel 𝓘(ℂ, E) x v)) :=
  rfl

/-- Pointwise evaluation of the inverse of `Manifold.holomorphicTangentSpaceEquiv`. -/
@[simp, grind =]
theorem holomorphicTangentSpaceEquiv_symm_apply (x : M)
    (w : Module.End.eigenspace
      (((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt
        x).toLinearMap.baseChange ℂ) Complex.I) :
    (holomorphicTangentSpaceEquiv x).symm w =
      (tangentSpaceCastModel 𝓘(ℂ, E) x).symm
        (tangentSpaceCastModel 𝓘(ℝ, E) x
          ((2 : ℝ) • TauCeti.realPart (TangentSpace 𝓘(ℝ, E) x) w)) :=
  rfl

private lemma mpullback_realVectorField_eventuallyEq
    (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x) (x₀ x : M) (hx : x ∈ (chartAt E x₀).source) :
    (fun z : E ↦ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E)
        (extChartAt 𝓘(ℝ, E) x₀).symm (realVectorField V) z : E)) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, E) x₀ x)]
      fun z : E ↦ (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E)
        (extChartAt 𝓘(ℂ, E) x₀).symm V z : E) := by
  set eC := extChartAt 𝓘(ℂ, E) x₀
  filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds (by
    change eC x ∈ eC.target
    exact eC.map_source (by rw [extChartAt_source]; exact hx))] with z hz
  obtain ⟨y, hyC, rfl⟩ : ∃ y ∈ (extChartAt 𝓘(ℂ, E) x₀).source, extChartAt 𝓘(ℂ, E) x₀ y = z :=
    ⟨eC.symm z, eC.map_target hz, eC.right_inv hz⟩
  have hyR : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source := hyC
  have hL :=
    VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv (realVectorField V) hyR (by simp)
  have hR := VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv V hyC (by simp)
  have heC_m : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x₀) y :=
    mdifferentiableAt_extChartAt (by simpa using hyC)
  have hmf : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y (realVectorField V y) : E) =
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x₀) y (V y) : E) := by
    have h := (heC_m.mfderiv_restrictScalarsSelf_apply ℝ
      ((RestrictScalars.addEquiv ℝ ℂ _).symm (V y))).symm
    simp only [TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv_apply,
      AddEquiv.apply_symm_apply] at h
    exact h
  change @Eq E
    (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (realVectorField V)
      (extChartAt 𝓘(ℝ, E) x₀ y))
    (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x₀).symm V
      (extChartAt 𝓘(ℂ, E) x₀ y))
  have hL' : @Eq E
      (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (realVectorField V)
        (extChartAt 𝓘(ℝ, E) x₀ y))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y (realVectorField V y)) := hL
  have hR' : @Eq E
      (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x₀).symm V
        (extChartAt 𝓘(ℂ, E) x₀ y))
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x₀) y (V y)) := hR
  rw [hL', hR', hmf]

/-- Realification preserves `ContMDiff` regularity (from $\mathbb{C}$-smoothness to
$\mathbb{R}$-smoothness). -/
theorem contMDiff_realVectorField {n : ℕ∞ω} {V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent n
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M))) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent n
      (fun y ↦ (⟨y, realVectorField V y⟩ : TangentBundle 𝓘(ℝ, E) M)) := by
  have hV_real : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) n
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M)) := by
    have h := hV.restrictScalars ℝ
    have hsrc : 𝓘(ℂ, E).restrictScalars ℝ = 𝓘(ℝ, E) :=
      modelWithCornersSelf_restrictScalars ℝ
    have htgt : 𝓘(ℂ, E).tangent.restrictScalars ℝ = 𝓘(ℝ, E).prod 𝓘(ℝ, E) := by
      change (𝓘(ℂ, E).prod 𝓘(ℂ, E)).restrictScalars ℝ = 𝓘(ℝ, E).prod 𝓘(ℝ, E)
      rw [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars ℝ]
    rwa [hsrc, htgt] at h
  have h1 := (TangentBundle.contMDiff_restrictScalarsHomeomorph ℝ (𝕜' := ℂ) (E := E) M n).comp
    hV_real
  convert h1 using 1
  funext y
  simp

/-- Realification preserves differentiability on finite-dimensional complex manifolds. -/
theorem mdifferentiable_realVectorField [FiniteDimensional ℂ E]
    {V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hV : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M))) :
    MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun y ↦ (⟨y, realVectorField V y⟩ : TangentBundle 𝓘(ℝ, E) M)) := by
  have : IsManifold 𝓘(ℂ, E) 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact (contMDiff_realVectorField (n := ∞) hV.contMDiff).mdifferentiable (by simp)

/-- **Realification of holomorphic Lie brackets**: for any two holomorphic vector fields $U, V$
on $M$, $[U, V]^\circ = [U^\circ, V^\circ]$. -/
theorem realVectorField_mlieBracket [FiniteDimensional ℂ E]
    {U V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hU : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun y ↦ (⟨y, U y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (hV : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M))) :
    realVectorField (VectorField.mlieBracket 𝓘(ℂ, E) U V) =
      VectorField.mlieBracket 𝓘(ℝ, E) (realVectorField U) (realVectorField V) := by
  have : IsManifold 𝓘(ℂ, E) 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hU_inf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, U y⟩ : TangentBundle 𝓘(ℂ, E) M)) := hU.contMDiff
  have hV_inf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M)) := hV.contMDiff
  funext x
  set eC := extChartAt 𝓘(ℂ, E) x
  set eR := extChartAt 𝓘(ℝ, E) x
  let U_hol : E → E := fun z ↦ VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) eC.symm U z
  let V_hol : E → E := fun z ↦ VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) eC.symm V z
  let U_real : E → E :=
    fun z ↦ VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) eR.symm (realVectorField U) z
  let V_real : E → E :=
    fun z ↦ VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) eR.symm (realVectorField V) z
  have hU_hol_smooth : ContDiffAt ℂ ∞ U_hol (eC x) := by
    have h := (hU_inf.contMDiffOn (s := univ)).contDiffOn_mpullback_extChartAt_symm
      (n := ∞) (x := x) (by simp)
    rw [preimage_univ, inter_univ] at h
    exact h.contDiffAt (interior_mem_nhds.mpr (extChartAt_target_mem_nhds x))
  have hV_hol_smooth : ContDiffAt ℂ ∞ V_hol (eC x) := by
    have h := (hV_inf.contMDiffOn (s := univ)).contDiffOn_mpullback_extChartAt_symm
      (n := ∞) (x := x) (by simp)
    rw [preimage_univ, inter_univ] at h
    exact h.contDiffAt (interior_mem_nhds.mpr (extChartAt_target_mem_nhds x))
  have hU_eq : U_real =ᶠ[𝓝 (eR x)] U_hol :=
    mpullback_realVectorField_eventuallyEq U x x (mem_chart_source E x)
  have hV_eq : V_real =ᶠ[𝓝 (eR x)] V_hol :=
    mpullback_realVectorField_eventuallyEq V x x (mem_chart_source E x)
  have hbrC : @Eq E (VectorField.mlieBracket 𝓘(ℂ, E) U V x)
      (lieBracket ℂ U_hol V_hol (eC x)) := by
    have h := lieBracketWithin_mpullbackWithin_extChartAt_symm (𝕜 := ℂ) U V univ x
    rw [preimage_univ, univ_inter, mlieBracketWithin_univ, ModelWithCorners.range_eq_univ,
      VectorField.mpullbackWithin_univ, VectorField.mpullbackWithin_univ] at h
    change @Eq E (lieBracketWithin ℂ U_hol V_hol univ (eC x))
      (VectorField.mlieBracket 𝓘(ℂ, E) U V x) at h
    rw [lieBracketWithin_univ] at h
    exact h.symm
  have hbrR : @Eq E (VectorField.mlieBracket 𝓘(ℝ, E) (realVectorField U) (realVectorField V) x)
      (lieBracket ℝ U_real V_real (eR x)) := by
    have h := lieBracketWithin_mpullbackWithin_extChartAt_symm (𝕜 := ℝ)
      (realVectorField U) (realVectorField V) univ x
    rw [preimage_univ, univ_inter, mlieBracketWithin_univ, ModelWithCorners.range_eq_univ,
      VectorField.mpullbackWithin_univ, VectorField.mpullbackWithin_univ] at h
    change @Eq E (lieBracketWithin ℝ U_real V_real univ (eR x))
      (VectorField.mlieBracket 𝓘(ℝ, E) (realVectorField U) (realVectorField V) x) at h
    rw [lieBracketWithin_univ] at h
    exact h.symm
  change @Eq E (VectorField.mlieBracket 𝓘(ℂ, E) U V x)
    (VectorField.mlieBracket 𝓘(ℝ, E) (realVectorField U) (realVectorField V) x)
  rw [hbrC, hbrR, ← congrFun (lieBracketWithin_univ (𝕜 := ℝ)) (eR x),
    Filter.EventuallyEq.lieBracketWithin_vectorField_eq_nhds hU_eq hV_eq,
    congrFun (lieBracketWithin_univ (𝕜 := ℝ)) (eR x), lieBracket_eq, lieBracket_eq]
  have hpt : eR x = eC x := rfl
  rw [hpt]
  dsimp only
  have hdU : fderiv ℝ U_hol (eC x) =
      (fderiv ℂ U_hol (eC x)).restrictScalars ℝ :=
    ((hU_hol_smooth.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv
  have hdV : fderiv ℝ V_hol (eC x) =
      (fderiv ℂ V_hol (eC x)).restrictScalars ℝ :=
    ((hV_hol_smooth.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv
  rw [hdU, hdV]
  rfl

/-- Compatibility of the real Lie bracket with $J_M$ on the left for holomorphic vector fields:
$[J_M(U^\circ), V^\circ] = J_M([U, V]^\circ)$. -/
theorem mlieBracket_ofComplexManifold_left [FiniteDimensional ℂ E]
    {U V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hU : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun y ↦ (⟨y, U y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (hV : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M))) :
    VectorField.mlieBracket 𝓘(ℝ, E)
        (fun x ↦
          TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x (realVectorField U x))
        (realVectorField V) =
      fun x ↦
        TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x
          (realVectorField (VectorField.mlieBracket 𝓘(ℂ, E) U V) x) := by
  have : IsManifold 𝓘(ℂ, E) 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hU_inf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, U y⟩ : TangentBundle 𝓘(ℂ, E) M)) := hU.contMDiff
  have hIU : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun y ↦ (⟨y, (Complex.I • U) y⟩ : TangentBundle 𝓘(ℂ, E) M)) :=
    (contMDiff_const.smul_section hU_inf).mdifferentiable (by simp)
  have h_eq : (fun x ↦
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x (realVectorField U x)) =
      realVectorField (Complex.I • U) := by
    funext x
    exact (realVectorField_I_smul U x).symm
  have hbr : VectorField.mlieBracket 𝓘(ℂ, E) (Complex.I • U) V =
      Complex.I • VectorField.mlieBracket 𝓘(ℂ, E) U V :=
    funext fun x ↦ VectorField.mlieBracket_const_smul_left (hU x)
  rw [h_eq, ← realVectorField_mlieBracket hIU hV, hbr]
  funext x
  exact realVectorField_I_smul (VectorField.mlieBracket 𝓘(ℂ, E) U V) x

/-- Compatibility of the real Lie bracket with $J_M$ on the right for holomorphic vector fields:
$[U^\circ, J_M(V^\circ)] = J_M([U, V]^\circ)$. -/
theorem mlieBracket_ofComplexManifold_right [FiniteDimensional ℂ E]
    {U V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hU : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun y ↦ (⟨y, U y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (hV : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M))) :
    VectorField.mlieBracket 𝓘(ℝ, E) (realVectorField U)
        (fun x ↦
          TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x (realVectorField V x)) =
      fun x ↦
        TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x
          (realVectorField (VectorField.mlieBracket 𝓘(ℂ, E) U V) x) := by
  have : IsManifold 𝓘(ℂ, E) 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hV_inf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M)) := hV.contMDiff
  have hIV : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun y ↦ (⟨y, (Complex.I • V) y⟩ : TangentBundle 𝓘(ℂ, E) M)) :=
    (contMDiff_const.smul_section hV_inf).mdifferentiable (by simp)
  have h_eq : (fun x ↦
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x (realVectorField V x)) =
      realVectorField (Complex.I • V) := by
    funext x
    exact (realVectorField_I_smul V x).symm
  have hbr : VectorField.mlieBracket 𝓘(ℂ, E) U (Complex.I • V) =
      Complex.I • VectorField.mlieBracket 𝓘(ℂ, E) U V :=
    funext fun x ↦ VectorField.mlieBracket_const_smul_right (hV x)
  rw [h_eq, ← realVectorField_mlieBracket hU hIV, hbr]
  funext x
  exact realVectorField_I_smul (VectorField.mlieBracket 𝓘(ℂ, E) U V) x

end Realification

end Manifold

end
