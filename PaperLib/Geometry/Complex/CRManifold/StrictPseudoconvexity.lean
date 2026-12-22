module

public import PaperLib.Geometry.Complex.CRManifold.Morphisms
public import TauCeti.Geometry.Contact.Standard
public import TauCeti.Geometry.Contact.Volume

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# CR Functions, Contact CR Structures, and Strict Pseudoconvexity

Function-theoretic and contact-geometric theory for Cauchy–Riemann (CR) manifolds: algebraic and
holomorphic-composition rules for `complexDirDeriv`, local and global CR functions `IsCRFunctionOn`
and `IsCRFunction` with their ring, pullback, and holomorphic post-composition closure, contact
(Levi-nondegenerate) CR structures `CRStructure.IsContactCR` on `(2n + 1)`-manifolds with contact
`1`-form and volume (`α ∧ (dα)^n ≠ 0`) characterizations, strictly pseudoconvex 3-dimensional CR
structures `CRStructure.IsStrictlyPseudoconvex` (CR dimension `n = 1`, where definiteness of the
1-dimensional Hermitian Levi form coincides with contactness), and concrete positive and negative
smooth 3-manifold witnesses on `ℝ × ℝ × ℝ` (`standardContactCRStructureR3` and
`flatCRStructureR3`).

## Main declarations

- `CRManifold.complexDirDeriv_const`, `CRManifold.complexDirDeriv_add`,
  `CRManifold.complexDirDeriv_neg`, `CRManifold.complexDirDeriv_sub`,
  `CRManifold.complexDirDeriv_const_smul`, `CRManifold.complexDirDeriv_mul`,
  `CRManifold.complexDirDeriv_comp_complex`.
- `CRManifold.IsCRFunctionOn`, `CRManifold.IsCRFunction`, `CRManifold.isCRFunctionOn_const`,
  `CRManifold.isCRFunction_const`, `CRManifold.IsCRFunctionOn.add`, `CRManifold.IsCRFunctionOn.neg`,
  `CRManifold.IsCRFunctionOn.sub`, `CRManifold.IsCRFunctionOn.const_smul`,
  `CRManifold.IsCRFunctionOn.mul`, `CRManifold.IsCRFunctionOn.comp_isCRMapOn`,
  `CRManifold.IsCRFunctionOn.comp_differentiableOn`.
- `CRManifold.CRStructure.IsContactCR`, `CRManifold.CRStructure.isContactCR_iff_isContactForm`,
  `CRManifold.CRStructure.isContactCR_iff_wedge_wedgePow_ne_zero`,
  `CRManifold.CRStructure.isContactCR_iff_pairedWedge_wedgePow_ne_zero`.
- `CRManifold.CRStructure.IsStrictlyPseudoconvex`,
  `CRManifold.CRStructure.isStrictlyPseudoconvex_iff_isContactCR`,
  `CRManifold.CRStructure.isStrictlyPseudoconvex_iff_isContactForm`,
  `CRManifold.CRStructure.isStrictlyPseudoconvex_iff_wedge_wedgePow_ne_zero`,
  `CRManifold.CRStructure.isStrictlyPseudoconvex_iff_pairedWedge_wedgePow_ne_zero`.
- `CRManifold.flatCRStructureR3`, `CRManifold.not_isStrictlyPseudoconvex_flatCRStructureR3`,
  `CRManifold.standardContactCRStructureR3`,
  `CRManifold.realDistribution_standardContactCRStructureR3`,
  `CRManifold.isStrictlyPseudoconvex_standardContactCRStructureR3`.

## References

* Robin Timsit, *Moduli of Legendrian foliations and quadratic differentials in the Heisenberg
  group*, arXiv:2012.02694 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti
open scoped ContDiff Manifold TensorProduct Topology

namespace CRManifold

/-! ### 1. CR functions and closure properties -/

section CRFunctions

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']

/-- The complex directional derivative of a constant function vanishes. -/
@[simp] theorem complexDirDeriv_const (I : ModelWithCorners ℝ E H) {x : M}
    (w : ℂ ⊗[ℝ] TangentSpace I x) (c : ℂ) : complexDirDeriv I w (fun _ ↦ c) = 0 := by
  induction w using TensorProduct.inductionOn with
  | tmul a v => simp [mvfderiv_const]
  | add u v ih₁ ih₂ => rw [complexDirDeriv_add_left, ih₁, ih₂, add_zero]

/-- Additivity of `complexDirDeriv` in the function argument. -/
theorem complexDirDeriv_add (I : ModelWithCorners ℝ E H) {x : M}
    (w : ℂ ⊗[ℝ] TangentSpace I x) {h₁ h₂ : M → ℂ}
    (hh₁ : MDifferentiableAt I 𝓘(ℝ, ℂ) h₁ x) (hh₂ : MDifferentiableAt I 𝓘(ℝ, ℂ) h₂ x) :
    complexDirDeriv I w (h₁ + h₂) = complexDirDeriv I w h₁ + complexDirDeriv I w h₂ := by
  induction w using TensorProduct.inductionOn with
  | tmul c v =>
    rw [complexDirDeriv_tmul, complexDirDeriv_tmul, complexDirDeriv_tmul, mvfderiv_add hh₁ hh₂,
      add_apply, mul_add]
  | add u v ih₁ ih₂ =>
    rw [complexDirDeriv_add_left, complexDirDeriv_add_left, complexDirDeriv_add_left, ih₁, ih₂]
    ring

/-- Negation of `complexDirDeriv` in the function argument. -/
@[simp] theorem complexDirDeriv_neg (I : ModelWithCorners ℝ E H) {x : M}
    (w : ℂ ⊗[ℝ] TangentSpace I x) (h : M → ℂ) :
    complexDirDeriv I w (-h) = -complexDirDeriv I w h := by
  induction w using TensorProduct.inductionOn with
  | tmul c v => rw [complexDirDeriv_tmul, complexDirDeriv_tmul, mvfderiv_neg, neg_apply, mul_neg]
  | add u v ih₁ ih₂ => rw [complexDirDeriv_add_left, complexDirDeriv_add_left, ih₁, ih₂, neg_add]

/-- Subtraction of `complexDirDeriv` in the function argument. -/
theorem complexDirDeriv_sub (I : ModelWithCorners ℝ E H) {x : M}
    (w : ℂ ⊗[ℝ] TangentSpace I x) {h₁ h₂ : M → ℂ}
    (hh₁ : MDifferentiableAt I 𝓘(ℝ, ℂ) h₁ x) (hh₂ : MDifferentiableAt I 𝓘(ℝ, ℂ) h₂ x) :
    complexDirDeriv I w (h₁ - h₂) = complexDirDeriv I w h₁ - complexDirDeriv I w h₂ := by
  rw [sub_eq_add_neg, complexDirDeriv_add I w hh₁ hh₂.neg, complexDirDeriv_neg, ← sub_eq_add_neg]

/-- Scalar-multiple rule for `complexDirDeriv` in the function argument. -/
theorem complexDirDeriv_const_smul (I : ModelWithCorners ℝ E H) {x : M}
    (w : ℂ ⊗[ℝ] TangentSpace I x) (c : ℂ) {h : M → ℂ} (hh : MDifferentiableAt I 𝓘(ℝ, ℂ) h x) :
    complexDirDeriv I w (c • h) = c * complexDirDeriv I w h := by
  induction w using TensorProduct.inductionOn with
  | tmul a v =>
    rw [complexDirDeriv_tmul, complexDirDeriv_tmul, show c • h = fun y ↦ c • h y from rfl,
      mvfderiv_const_smul hh c, smul_apply, smul_eq_mul, mul_left_comm]
  | add u v ih₁ ih₂ => rw [complexDirDeriv_add_left, complexDirDeriv_add_left, ih₁, ih₂, mul_add]

/-- **Leibniz product rule for `complexDirDeriv`**:
`(w · (h₁ h₂))(x) = h₁(x) (w · h₂)(x) + h₂(x) (w · h₁)(x)`. -/
theorem complexDirDeriv_mul (I : ModelWithCorners ℝ E H) {x : M}
    (w : ℂ ⊗[ℝ] TangentSpace I x) {h₁ h₂ : M → ℂ}
    (hh₁ : MDifferentiableAt I 𝓘(ℝ, ℂ) h₁ x) (hh₂ : MDifferentiableAt I 𝓘(ℝ, ℂ) h₂ x) :
    complexDirDeriv I w (h₁ * h₂) =
      h₁ x * complexDirDeriv I w h₂ + h₂ x * complexDirDeriv I w h₁ := by
  have hmul : ∀ v : TangentSpace I x,
      mvfderiv I (h₁ * h₂) x v = h₁ x * mvfderiv I h₂ x v + h₂ x * mvfderiv I h₁ x v := fun v ↦ by
    have hm := congrArg (fun L : TangentSpace I x →L[ℝ] ℂ ↦ L v)
      (hh₁.hasMFDerivAt.mul hh₂.hasMFDerivAt).mfderiv
    simp only [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      NormedSpace.fromTangentSpace_apply, add_apply] at hm ⊢
    exact hm
  induction w using TensorProduct.inductionOn with
  | tmul c v => rw [complexDirDeriv_tmul, complexDirDeriv_tmul, complexDirDeriv_tmul, hmul v]; ring
  | add u v ih₁ ih₂ =>
    rw [complexDirDeriv_add_left, complexDirDeriv_add_left, complexDirDeriv_add_left, ih₁, ih₂]
    ring

/-- **Holomorphic post-composition rule for `complexDirDeriv`**: if `F : ℂ → ℂ` is
`ℂ`-differentiable at `h x`, then `(w · (F ∘ h))(x) = F'(h x) · (w · h)(x)`. -/
theorem complexDirDeriv_comp_complex (I : ModelWithCorners ℝ E H) {x : M}
    (w : ℂ ⊗[ℝ] TangentSpace I x) {F : ℂ → ℂ} {h : M → ℂ}
    (hF : DifferentiableAt ℂ F (h x)) (hh : MDifferentiableAt I 𝓘(ℝ, ℂ) h x) :
    complexDirDeriv I w (F ∘ h) = deriv F (h x) * complexDirDeriv I w h := by
  have hFR := hF.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hchain : ∀ v : TangentSpace I x,
      mvfderiv I (F ∘ h) x v = deriv F (h x) * mvfderiv I h x v := fun v ↦ by
    rw [mvfderiv_comp_apply_of_differentiableAt hFR.differentiableAt hh v, hFR.fderiv,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_comm]
  induction w using TensorProduct.inductionOn with
  | tmul c v => rw [complexDirDeriv_tmul, complexDirDeriv_tmul, hchain v, mul_left_comm]
  | add u v ih₁ ih₂ => rw [complexDirDeriv_add_left, complexDirDeriv_add_left, ih₁, ih₂, mul_add]

section WithCRStructure

variable [IsManifold I 1 M] [IsManifold I' 1 M'] {k k' : ℕ∞ω} {n n' : ℕ}

variable (I) in
/-- A function `h : M → ℂ` is a **CR function on `U ⊆ M`** with respect to `V` when `h` is `C^1` on
`U` and `(w · h)(x) = 0` for all `x ∈ U` and `w ∈ V.conjDist x`. -/
def IsCRFunctionOn (V : CRStructure I M k n) (U : Set M) (h : M → ℂ) : Prop :=
  ContMDiffOn I 𝓘(ℝ, ℂ) 1 h U ∧ ∀ x ∈ U, ∀ w ∈ V.conjDist x, complexDirDeriv I w h = 0

/-- Definitional formula for `CRManifold.IsCRFunctionOn`. -/
theorem isCRFunctionOn_def (V : CRStructure I M k n) (U : Set M) (h : M → ℂ) :
    IsCRFunctionOn I V U h = (ContMDiffOn I 𝓘(ℝ, ℂ) 1 h U ∧
      ∀ x ∈ U, ∀ w ∈ V.conjDist x, complexDirDeriv I w h = 0) := (rfl)

@[simp, grind =]
theorem isCRFunctionOn_iff {V : CRStructure I M k n} {U : Set M} {h : M → ℂ} :
    IsCRFunctionOn I V U h ↔ ContMDiffOn I 𝓘(ℝ, ℂ) 1 h U ∧
      ∀ x ∈ U, ∀ w ∈ V.conjDist x, complexDirDeriv I w h = 0 := Iff.rfl

variable (I) in
/-- A function `h : M → ℂ` is a **global CR function** on `(M, V)` when `h` is `C^1` and
`(w · h)(x) = 0` for all `x : M` and `w ∈ V.conjDist x`. -/
def IsCRFunction (V : CRStructure I M k n) (h : M → ℂ) : Prop :=
  ContMDiff I 𝓘(ℝ, ℂ) 1 h ∧ ∀ x : M, ∀ w ∈ V.conjDist x, complexDirDeriv I w h = 0

/-- Definitional formula for `CRManifold.IsCRFunction`. -/
theorem isCRFunction_def (V : CRStructure I M k n) (h : M → ℂ) :
    IsCRFunction I V h =
      (ContMDiff I 𝓘(ℝ, ℂ) 1 h ∧ ∀ x : M, ∀ w ∈ V.conjDist x, complexDirDeriv I w h = 0) := (rfl)

@[simp, grind =]
theorem isCRFunction_iff {V : CRStructure I M k n} {h : M → ℂ} :
    IsCRFunction I V h ↔
      ContMDiff I 𝓘(ℝ, ℂ) 1 h ∧ ∀ x : M, ∀ w ∈ V.conjDist x, complexDirDeriv I w h = 0 := Iff.rfl

/-- `IsCRFunctionOn` on `Set.univ` is equivalent to `IsCRFunction`. -/
theorem isCRFunctionOn_univ {V : CRStructure I M k n} {h : M → ℂ} :
    IsCRFunctionOn I V Set.univ h ↔ IsCRFunction I V h := by
  simp [isCRFunctionOn_iff, isCRFunction_iff, contMDiffOn_univ]

/-- Subset monotonicity of `IsCRFunctionOn`. -/
theorem IsCRFunctionOn.mono {V : CRStructure I M k n} {U₁ U₂ : Set M} {h : M → ℂ}
    (hh : IsCRFunctionOn I V U₂ h) (hU : U₁ ⊆ U₂) : IsCRFunctionOn I V U₁ h :=
  ⟨hh.1.mono hU, fun x hx ↦ hh.2 x (hU hx)⟩

/-- Every global CR function is a CR function on any subset `U ⊆ M`. -/
theorem IsCRFunction.isCRFunctionOn {V : CRStructure I M k n} {h : M → ℂ}
    (hh : IsCRFunction I V h) (U : Set M) : IsCRFunctionOn I V U h :=
  (isCRFunctionOn_univ.mpr hh).mono (subset_univ U)

/-- Constant complex functions are CR functions on every subset `U ⊆ M`. -/
theorem isCRFunctionOn_const (V : CRStructure I M k n) (U : Set M) (c : ℂ) :
    IsCRFunctionOn I V U (fun _ ↦ c) :=
  ⟨contMDiffOn_const, fun _ _ w _ ↦ complexDirDeriv_const I w c⟩

/-- Constant complex functions are global CR functions. -/
theorem isCRFunction_const (V : CRStructure I M k n) (c : ℂ) :
    IsCRFunction I V (fun _ ↦ c) := ⟨contMDiff_const, fun _ w _ ↦ complexDirDeriv_const I w c⟩

/-- Sums of CR functions on an open set `U` are CR functions on `U`. -/
theorem IsCRFunctionOn.add {V : CRStructure I M k n} {U : Set M} {h₁ h₂ : M → ℂ}
    (hh₁ : IsCRFunctionOn I V U h₁) (hh₂ : IsCRFunctionOn I V U h₂) (hU : IsOpen U) :
    IsCRFunctionOn I V U (h₁ + h₂) := by
  refine ⟨hh₁.1.add hh₂.1, fun x hx w hw ↦ ?_⟩
  have hd₁ := ((hh₁.1 x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero
  have hd₂ := ((hh₂.1 x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero
  rw [complexDirDeriv_add I w hd₁ hd₂, hh₁.2 x hx w hw, hh₂.2 x hx w hw, add_zero]

/-- Negation preserves CR functions on any subset `U ⊆ M`. -/
theorem IsCRFunctionOn.neg {V : CRStructure I M k n} {U : Set M} {h : M → ℂ}
    (hh : IsCRFunctionOn I V U h) : IsCRFunctionOn I V U (-h) :=
  ⟨hh.1.neg, fun x hx w hw ↦ by rw [complexDirDeriv_neg, hh.2 x hx w hw, neg_zero]⟩

/-- Differences of CR functions on an open set `U` are CR functions on `U`. -/
theorem IsCRFunctionOn.sub {V : CRStructure I M k n} {U : Set M} {h₁ h₂ : M → ℂ}
    (hh₁ : IsCRFunctionOn I V U h₁) (hh₂ : IsCRFunctionOn I V U h₂) (hU : IsOpen U) :
    IsCRFunctionOn I V U (h₁ - h₂) := by simpa [sub_eq_add_neg] using hh₁.add hh₂.neg hU

/-- Constant complex scalar multiples of CR functions on an open set `U` are CR functions on `U`. -/
theorem IsCRFunctionOn.const_smul {V : CRStructure I M k n} {U : Set M} {h : M → ℂ}
    (hh : IsCRFunctionOn I V U h) (hU : IsOpen U) (c : ℂ) : IsCRFunctionOn I V U (c • h) := by
  refine ⟨((c • ContinuousLinearMap.id ℝ ℂ).contMDiff).comp_contMDiffOn hh.1, fun x hx w hw ↦ ?_⟩
  have hd := ((hh.1 x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero
  rw [complexDirDeriv_const_smul I w c hd, hh.2 x hx w hw, mul_zero]

/-- Products of CR functions on an open set `U` are CR functions on `U`. -/
theorem IsCRFunctionOn.mul {V : CRStructure I M k n} {U : Set M} {h₁ h₂ : M → ℂ}
    (hh₁ : IsCRFunctionOn I V U h₁) (hh₂ : IsCRFunctionOn I V U h₂) (hU : IsOpen U) :
    IsCRFunctionOn I V U (h₁ * h₂) := by
  refine ⟨contDiff_mul.contMDiff.comp_contMDiffOn (hh₁.1.prodMk_space hh₂.1), fun x hx w hw ↦ ?_⟩
  have hd₁ := ((hh₁.1 x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero
  have hd₂ := ((hh₂.1 x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero
  rw [complexDirDeriv_mul I w hd₁ hd₂, hh₁.2 x hx w hw, hh₂.2 x hx w hw, mul_zero, mul_zero,
    add_zero]

/-- **Pullback of CR functions along CR maps**: if `f : M → M'` is a CR map on an open set `U`
mapping `U` into an open set `U'`, and `h : M' → ℂ` is a CR function on `U'`, then `h ∘ f` is a CR
function on `U`. -/
theorem IsCRFunctionOn.comp_isCRMapOn {V : CRStructure I M k n} {V' : CRStructure I' M' k' n'}
    {U : Set M} {U' : Set M'} {f : M → M'} {h : M' → ℂ}
    (hh : IsCRFunctionOn I' V' U' h) (hf : IsCRMapOn I I' V V' U f)
    (hU : IsOpen U) (hU' : IsOpen U') (hmaps : MapsTo f U U') :
    IsCRFunctionOn I V U (h ∘ f) := by
  have hfc := (isCRMapOn_iff.mp hf).1
  refine ⟨hh.1.comp hfc hmaps, fun x hx w hw ↦ ?_⟩
  have hfd := ((hfc x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero
  have hhd := ((hh.1 (f x) (hmaps hx)).contMDiffAt (hU'.mem_nhds (hmaps hx))).mdifferentiableAt
    one_ne_zero
  rw [complexDirDeriv_comp I I' hhd hfd w]
  exact hh.2 (f x) (hmaps hx) _ (hf.map_conjDist_le hx (Submodule.mem_map_of_mem hw))

/-- **Post-composition of CR functions with holomorphic functions**: if `h : M → ℂ` is a CR
function on an open set `U` mapping into an open set `W ⊆ ℂ`, and `F : ℂ → ℂ` is `ℂ`-differentiable
on `W`, then `F ∘ h` is a CR function on `U`. -/
theorem IsCRFunctionOn.comp_differentiableOn {V : CRStructure I M k n} {U : Set M} {W : Set ℂ}
    {h : M → ℂ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F W) (hW : IsOpen W)
    (hh : IsCRFunctionOn I V U h) (hU : IsOpen U) (hmaps : MapsTo h U W) :
    IsCRFunctionOn I V U (F ∘ h) := by
  have hFC1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F W :=
    contMDiffOn_iff_contDiffOn.mpr ((hF.contDiffOn (n := 1) hW).restrict_scalars ℝ)
  refine ⟨hFC1.comp hh.1 hmaps, fun x hx w hw ↦ ?_⟩
  have hhd := ((hh.1 x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero
  have hFd := (hF (h x) (hmaps hx)).differentiableAt (hW.mem_nhds (hmaps hx))
  rw [complexDirDeriv_comp_complex I w hFd hhd, hh.2 x hx w hw, mul_zero]

end WithCRStructure

end CRFunctions

/-! ### 2. Contact CR structures, 3D strict pseudoconvexity, and contact criteria -/

section StrictlyPseudoconvex

namespace CRStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A `C^k` CR structure `V` of CR dimension `n` on a `C^2` real manifold `M` is a **contact
(Levi-nondegenerate) CR structure** when `dim_ℝ M = 2 * n + 1` and `V.realDistribution` is a
`C^k` contact distribution. -/
def IsContactCR [IsManifold I 2 M] {k : ℕ∞ω} {n : ℕ} (V : CRStructure I M k n) : Prop :=
  Module.finrank ℝ E = 2 * n + 1 ∧ IsContactDistribution I k V.realDistribution

/-- Definitional formula for `CRManifold.CRStructure.IsContactCR`. -/
theorem isContactCR_def [IsManifold I 2 M] {k : ℕ∞ω} {n : ℕ} (V : CRStructure I M k n) :
    V.IsContactCR =
      (Module.finrank ℝ E = 2 * n + 1 ∧ IsContactDistribution I k V.realDistribution) := (rfl)

@[simp, grind =]
theorem isContactCR_iff [IsManifold I 2 M] {k : ℕ∞ω} {n : ℕ} {V : CRStructure I M k n} :
    V.IsContactCR ↔
      Module.finrank ℝ E = 2 * n + 1 ∧ IsContactDistribution I k V.realDistribution := Iff.rfl

/-- **Contact-form criterion for contact CR structures**: on a smooth `(2n + 1)`-manifold, if a
smooth real `1`-form `α` has `α.kerDistribution = V.realDistribution`, then `V` is a contact CR
structure if and only if `α` is a contact form. -/
theorem isContactCR_iff_isContactForm [IsManifold I ∞ M] {k : ℕ∞ω} [ENat.LEInfty k] {n : ℕ}
    (V : CRStructure I M k n) (hdim : Module.finrank ℝ E = 2 * n + 1)
    {α : SmoothForm I M ℝ 1} (hker : α.kerDistribution = V.realDistribution) :
    V.IsContactCR ↔ α.IsContactForm := by
  have : ENat.LEInfty (k + 1) :=
    ⟨by simpa using add_le_add_left (ENat.LEInfty.out (m := k)) (1 : ℕ∞ω)⟩
  rw [isContactCR_iff, and_iff_right hdim, ← hker,
    SmoothForm.isContactForm_iff_isContactDistribution_kerDistribution (n := k)]

/-- **Contact volume criterion for contact CR structures (`SmoothForm.wedge` form)**: `V` is a
contact CR structure if and only if `α ∧ (dα)^n` vanishes nowhere on `M`. -/
theorem isContactCR_iff_wedge_wedgePow_ne_zero [IsManifold I ∞ M] {k : ℕ∞ω} [ENat.LEInfty k]
    {n : ℕ} (V : CRStructure I M k n) (hdim : Module.finrank ℝ E = 2 * n + 1)
    {α : SmoothForm I M ℝ 1} (hker : α.kerDistribution = V.realDistribution) :
    V.IsContactCR ↔
      ∀ x : M, (SmoothForm.wedge α ((mextDerivₗ I 1 α).wedgePow n)).val x ≠ 0 := by
  rw [V.isContactCR_iff_isContactForm hdim hker,
    SmoothForm.isContactForm_iff_wedge_wedgePow_apply_ne_zero hdim α]

/-- **Contact volume criterion for contact CR structures (`pairedWedge` form)**: pointwise
formulation of `α ∧ (dα)^n ≠ 0` via `ContinuousAlternatingMap.pairedWedge`. -/
theorem isContactCR_iff_pairedWedge_wedgePow_ne_zero [IsManifold I ∞ M] {k : ℕ∞ω}
    [ENat.LEInfty k] {n : ℕ} (V : CRStructure I M k n) (hdim : Module.finrank ℝ E = 2 * n + 1)
    {α : SmoothForm I M ℝ 1} (hker : α.kerDistribution = V.realDistribution) :
    V.IsContactCR ↔
      ∀ x : M,
        ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (α.val x)
          (((mextDerivₗ I 1 α).val x).wedgePow n) ≠ 0 := by
  rw [V.isContactCR_iff_wedge_wedgePow_ne_zero hdim hker]
  refine forall_congr' fun x ↦ ?_
  rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    SmoothForm.wedgePow_apply]

/-- A `C^k` CR structure `V` of CR dimension `1` on a `C^2` real `3`-manifold `M` is **strictly
pseudoconvex** when it is a contact CR structure (`dim_ℝ M = 3` and `V.realDistribution` is a
contact distribution); in CR dimension `1`, a nondegenerate `1 × 1` Hermitian Levi form is
automatically definite. -/
def IsStrictlyPseudoconvex [IsManifold I 2 M] {k : ℕ∞ω} (V : CRStructure I M k 1) : Prop :=
  V.IsContactCR

/-- Definitional formula for `CRManifold.CRStructure.IsStrictlyPseudoconvex`. -/
theorem isStrictlyPseudoconvex_def [IsManifold I 2 M] {k : ℕ∞ω} (V : CRStructure I M k 1) :
    V.IsStrictlyPseudoconvex =
      (Module.finrank ℝ E = 3 ∧ IsContactDistribution I k V.realDistribution) := (rfl)

/-- In CR dimension `1`, strict pseudoconvexity is equivalent to being a contact CR structure. -/
theorem isStrictlyPseudoconvex_iff_isContactCR [IsManifold I 2 M] {k : ℕ∞ω}
    {V : CRStructure I M k 1} : V.IsStrictlyPseudoconvex ↔ V.IsContactCR := Iff.rfl

@[simp, grind =]
theorem isStrictlyPseudoconvex_iff [IsManifold I 2 M] {k : ℕ∞ω} {V : CRStructure I M k 1} :
    V.IsStrictlyPseudoconvex ↔
      Module.finrank ℝ E = 3 ∧ IsContactDistribution I k V.realDistribution := Iff.rfl

/-- **Contact-form criterion for 3D strict pseudoconvexity**: on a smooth `3`-manifold, if a
smooth real `1`-form `α` has `α.kerDistribution = V.realDistribution`, then `V` is strictly
pseudoconvex if and only if `α` is a contact form. -/
theorem isStrictlyPseudoconvex_iff_isContactForm [IsManifold I ∞ M] {k : ℕ∞ω} [ENat.LEInfty k]
    (V : CRStructure I M k 1) (hdim : Module.finrank ℝ E = 3)
    {α : SmoothForm I M ℝ 1} (hker : α.kerDistribution = V.realDistribution) :
    V.IsStrictlyPseudoconvex ↔ α.IsContactForm :=
  V.isContactCR_iff_isContactForm hdim hker

/-- **Contact volume criterion for 3D strict pseudoconvexity (`SmoothForm.wedge` form)**: `V` is
strictly pseudoconvex if and only if `α ∧ dα` vanishes nowhere on `M`. -/
theorem isStrictlyPseudoconvex_iff_wedge_wedgePow_ne_zero [IsManifold I ∞ M] {k : ℕ∞ω}
    [ENat.LEInfty k] (V : CRStructure I M k 1) (hdim : Module.finrank ℝ E = 3)
    {α : SmoothForm I M ℝ 1} (hker : α.kerDistribution = V.realDistribution) :
    V.IsStrictlyPseudoconvex ↔
      ∀ x : M, (SmoothForm.wedge α ((mextDerivₗ I 1 α).wedgePow 1)).val x ≠ 0 :=
  V.isContactCR_iff_wedge_wedgePow_ne_zero hdim hker

/-- **Contact volume criterion for 3D strict pseudoconvexity (`pairedWedge` form)**: pointwise
formulation of `α ∧ dα ≠ 0` via `ContinuousAlternatingMap.pairedWedge`. -/
theorem isStrictlyPseudoconvex_iff_pairedWedge_wedgePow_ne_zero [IsManifold I ∞ M] {k : ℕ∞ω}
    [ENat.LEInfty k] (V : CRStructure I M k 1) (hdim : Module.finrank ℝ E = 3)
    {α : SmoothForm I M ℝ 1} (hker : α.kerDistribution = V.realDistribution) :
    V.IsStrictlyPseudoconvex ↔
      ∀ x : M,
        ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (α.val x)
          (((mextDerivₗ I 1 α).val x).wedgePow 1) ≠ 0 :=
  V.isContactCR_iff_pairedWedge_wedgePow_ne_zero hdim hker

end CRStructure

/-! ### 3. Concrete 3-manifold strict pseudoconvexity witnesses on `ℝ × ℝ × ℝ` -/

private def crGenR3 (s : ℝ) : ℂ ⊗[ℝ] (ℝ × ℝ × ℝ) :=
  (2⁻¹ : ℝ) • ((1 : ℂ) ⊗ₜ[ℝ] ((1, 0, 0) : ℝ × ℝ × ℝ) - Complex.I ⊗ₜ[ℝ] ((0, 1, s) : ℝ × ℝ × ℝ))

private theorem crGenR3_ne_zero (s : ℝ) : crGenR3 s ≠ 0 := fun h ↦ by
  have hre : (realPart (ℝ × ℝ × ℝ) (crGenR3 s)).1 = 2⁻¹ := by simp [crGenR3]
  rw [h, map_zero] at hre; norm_num at hre

private theorem disjoint_span_crGenR3 (s : ℝ) :
    Disjoint (Submodule.span ℂ {crGenR3 s}) (conjSubmodule (Submodule.span ℂ {crGenR3 s})) := by
  rw [Submodule.disjoint_def]; intro u hu hconj
  rw [Submodule.mem_span_singleton] at hu
  rw [mem_conjSubmodule_iff, Submodule.mem_span_singleton] at hconj
  obtain ⟨c, rfl⟩ := hu; obtain ⟨d, hd⟩ := hconj
  have hre := congrArg (realPart (ℝ × ℝ × ℝ)) hd.symm
  have him := congrArg (imaginaryPart (ℝ × ℝ × ℝ)) hd.symm
  have h1 := congrArg Prod.fst hre; have h2 := congrArg (Prod.fst ∘ Prod.snd) hre
  have h3 := congrArg Prod.fst him; have h4 := congrArg (Prod.fst ∘ Prod.snd) him
  simp only [Function.comp_apply, realPart_tmulConj, imaginaryPart_tmulConj, realPart_smul,
    imaginaryPart_smul, crGenR3, map_smul, map_sub, realPart_tmul,
    imaginaryPart_tmul] at h1 h2 h3 h4
  simp at h1 h2 h3 h4
  have hcre : c.re = 0 := by linarith
  have hcim : c.im = 0 := by linarith
  rw [show c = 0 from Complex.ext (by simp [hcre]) (by simp [hcim]), zero_smul]

private def crGenTangent (p : ℝ × ℝ × ℝ) (s : ℝ) : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p :=
  crGenR3 s

/-- The **flat (Levi-degenerate) CR structure** of CR dimension `1` on `ℝ × ℝ × ℝ`, spanned
globally by `Z = (1/2)(∂_x - i ∂_y)`. -/
def flatCRStructureR3 : CRStructure 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞ 1 :=
  CRStructure.mkOfRankOne (by simp) (fun p ↦ Submodule.span ℂ {crGenTangent p 0})
    (fun p ↦ show Module.finrank ℂ ↥(Submodule.span ℂ {crGenTangent p 0}) = 1 from
      finrank_span_singleton (crGenR3_ne_zero 0))
    (fun p ↦ show Disjoint (Submodule.span ℂ {crGenTangent p 0})
        (conjSubmodule (Submodule.span ℂ {crGenTangent p 0})) from disjoint_span_crGenR3 0)
    (fun p ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ p, fun _ q ↦ crGenTangent q 0,
      fun _ ↦ contMDiffOn_vectorSpace_iff_contDiffOn
        (V := fun _ : ℝ × ℝ × ℝ ↦ realPart (ℝ × ℝ × ℝ) (crGenR3 0)).mpr contDiffOn_const,
      fun _ ↦ contMDiffOn_vectorSpace_iff_contDiffOn
        (V := fun _ : ℝ × ℝ × ℝ ↦ imaginaryPart (ℝ × ℝ × ℝ) (crGenR3 0)).mpr contDiffOn_const,
      fun _ _ ↦ linearIndependent_unique_iff.mpr (crGenR3_ne_zero 0),
      fun _ _ ↦ by rw [Set.range_const]⟩)

/-- Negative witness: the flat CR structure `Z = (1/2)(∂_x - i ∂_y)` on `ℝ × ℝ × ℝ` is **not**
strictly pseudoconvex (its underlying real distribution is involutive). -/
theorem not_isStrictlyPseudoconvex_flatCRStructureR3 :
    ¬ flatCRStructureR3.IsStrictlyPseudoconvex := by
  intro hsp
  have hfin : 1 < Module.finrank ℝ (ℝ × ℝ × ℝ) := by rw [hsp.1]; omega
  let S : Submodule ℝ (ℝ × ℝ × ℝ) := realDistributionSubmodule (Submodule.span ℂ {crGenR3 0})
  have hconst : flatCRStructureR3.realDistribution = fun _ : ℝ × ℝ × ℝ ↦ S := by
    funext p; rw [CRStructure.realDistribution_def]; unfold flatCRStructureR3
    rw [CRStructure.mkOfRankOne_dist (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ)]; rfl
  refine hsp.2.not_isInvolutiveDistribution hfin ?_
  rw [hconst]; exact isInvolutiveDistribution_const (Submodule.isClosed_of_finiteDimensional S)

/-- The **standard contact CR structure** of CR dimension `1` on `ℝ × ℝ × ℝ`, spanned at
`p = (x, y, z)` by `Z(p) = (1/2)(∂_x - i (∂_y + x ∂_z))`, whose real distribution is
`ker(dz - x dy)`. -/
def standardContactCRStructureR3 : CRStructure 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞ 1 :=
  CRStructure.mkOfRankOne (by simp) (fun p ↦ Submodule.span ℂ {crGenTangent p p.1})
    (fun p ↦ show Module.finrank ℂ ↥(Submodule.span ℂ {crGenTangent p p.1}) = 1 from
      finrank_span_singleton (crGenR3_ne_zero p.1))
    (fun p ↦ show Disjoint (Submodule.span ℂ {crGenTangent p p.1})
        (conjSubmodule (Submodule.span ℂ {crGenTangent p p.1})) from disjoint_span_crGenR3 p.1)
    (fun p ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ p, fun _ q ↦ crGenTangent q q.1,
      fun _ ↦ by
        refine contMDiffOn_vectorSpace_iff_contDiffOn
          (V := fun q : ℝ × ℝ × ℝ ↦ realPart (ℝ × ℝ × ℝ) (crGenR3 q.1)).mpr ?_
        have heq : (fun q : ℝ × ℝ × ℝ ↦ realPart (ℝ × ℝ × ℝ) (crGenR3 q.1)) =
            fun _ ↦ ((2⁻¹ : ℝ), (0 : ℝ), (0 : ℝ)) := by ext q <;> simp [crGenR3]
        rw [heq]; exact contDiffOn_const,
      fun _ ↦ by
        refine contMDiffOn_vectorSpace_iff_contDiffOn
          (V := fun q : ℝ × ℝ × ℝ ↦ imaginaryPart (ℝ × ℝ × ℝ) (crGenR3 q.1)).mpr ?_
        have heq : (fun q : ℝ × ℝ × ℝ ↦ imaginaryPart (ℝ × ℝ × ℝ) (crGenR3 q.1)) =
            fun q ↦ ((0 : ℝ), -(2⁻¹ : ℝ), -(2⁻¹ : ℝ) * q.1) := by ext q <;> simp [crGenR3]
        rw [heq]
        exact (contDiff_const.prodMk
          (contDiff_const.prodMk (contDiff_const.mul contDiff_fst))).contDiffOn,
      fun q _ ↦ linearIndependent_unique_iff.mpr (crGenR3_ne_zero q.1),
      fun _ _ ↦ by rw [Set.range_const]⟩)

/-- The underlying real distribution of `standardContactCRStructureR3` equals the kernel
distribution of `TauCeti.standardContactForm` (`dz - x dy`). -/
theorem realDistribution_standardContactCRStructureR3 :
    standardContactCRStructureR3.realDistribution = standardContactForm.kerDistribution := by
  rw [kerDistribution_standardContactForm]; funext p
  rw [CRStructure.realDistribution_def]; unfold standardContactCRStructureR3
  rw [CRStructure.mkOfRankOne_dist (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ)]
  set P : Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
    realDistributionSubmodule (Submodule.span ℂ {crGenTangent p p.1})
  have he₁ : ((1, 0, 0) : ℝ × ℝ × ℝ) ∈ P := by
    have h := two_smul_realPart_mem_realDistributionSubmodule
      (Submodule.mem_span_singleton_self (crGenR3 p.1))
    have hval : (2 : ℝ) • realPart (ℝ × ℝ × ℝ) (crGenR3 p.1) = (1, 0, 0) := by
      ext <;> simp [crGenR3]
    rwa [hval] at h
  have he₂ : ((0, 1, p.1) : ℝ × ℝ × ℝ) ∈ P := by
    have h : (-2 : ℝ) • imaginaryPart (ℝ × ℝ × ℝ) (crGenR3 p.1) ∈
        realDistributionSubmodule (Submodule.span ℂ {crGenR3 p.1}) :=
      Submodule.smul_mem _ (-2 : ℝ) (imaginaryPart_mem_realDistributionSubmodule
        (Submodule.mem_span_singleton_self (crGenR3 p.1)))
    have hval : (-2 : ℝ) • imaginaryPart (ℝ × ℝ × ℝ) (crGenR3 p.1) = (0, 1, p.1) := by
      ext <;> simp [crGenR3]
    rwa [hval] at h
  have hle : (standardContactDistribution ℝ :
      Π q : ℝ × ℝ × ℝ, Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q)) p ≤ P := fun v hv ↦ by
    have hv' : (v : ℝ × ℝ × ℝ).2.2 = p.1 * (v : ℝ × ℝ × ℝ).2.1 :=
      mem_standardContactDistribution.mp hv
    have hv_eq : (v : ℝ × ℝ × ℝ) =
        (v : ℝ × ℝ × ℝ).1 • ((1, 0, 0) : ℝ × ℝ × ℝ) +
          (v : ℝ × ℝ × ℝ).2.1 • ((0, 1, p.1) : ℝ × ℝ × ℝ) := by ext <;> simp [hv', mul_comm]
    rw [hv_eq]; exact P.add_mem (P.smul_mem _ he₁) (P.smul_mem _ he₂)
  have hP_finrank : Module.finrank ℝ ↥P = 2 := by
    change Module.finrank ℝ ↥(realDistributionSubmodule (Submodule.span ℂ {crGenR3 p.1})) = 2
    rw [finrank_realDistributionSubmodule (disjoint_span_crGenR3 p.1),
      finrank_span_singleton (crGenR3_ne_zero p.1)]
  have hfinP : FiniteDimensional ℝ ↥P := Module.finite_of_finrank_pos (by omega)
  refine (@Submodule.eq_of_le_of_finrank_eq _ _ _ _ _ _ _ hfinP hle ?_).symm
  rw [(isContMDiffDistribution_standardContactDistribution (𝕜 := ℝ) 1).finrank_eq p, hP_finrank]

/-- Positive witness: `standardContactCRStructureR3` is strictly pseudoconvex on `ℝ × ℝ × ℝ`. -/
theorem isStrictlyPseudoconvex_standardContactCRStructureR3 :
    standardContactCRStructureR3.IsStrictlyPseudoconvex := by
  have hdim : Module.finrank ℝ (ℝ × ℝ × ℝ) = 2 * 1 + 1 := by simp
  rw [standardContactCRStructureR3.isStrictlyPseudoconvex_iff_isContactForm hdim
    realDistribution_standardContactCRStructureR3.symm]
  exact isContactForm_standardContactForm

end StrictlyPseudoconvex

end CRManifold
