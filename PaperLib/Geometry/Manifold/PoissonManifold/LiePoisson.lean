module

public import PaperLib.Algebra.Lie.Normed
public import PaperLib.Geometry.Manifold.PoissonManifold.Symplectic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Algebra.Lie.Coadjoint

import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Hadamard

/-!
# Smooth Lie–Poisson Manifolds, Basis-Free Dual Gradients, and Momentum Maps

Let `L` be a finite-dimensional real normed Lie algebra (`[NormedLieRing L] [NormedLieAlgebra ℝ L]
[FiniteDimensional ℝ L]`) with continuous dual `L⋆ = L →L[ℝ] ℝ` modeled on `𝓘(ℝ, L →L[ℝ] ℝ)`. We
construct the basis-free dual gradient `LieAlgebra.dualGrad` via `LieAlgebra.doubleDualEquiv`, the
smooth Kirillov–Kostant–Souriau bracket `LieAlgebra.liePoissonBracket`, its Poisson structure and
uniqueness from `LieAlgebra.dualCoord`, smooth momentum maps with Casimir pullback invariance, and
abelian / center characterizations with `𝔤𝔩₂(ℝ)` separation witnesses.

## Main declarations

- `LieAlgebra.dualCoord`, `LieAlgebra.dualCoordLinearMap`, `LieAlgebra.doubleDualEquiv`,
  `LieAlgebra.dualGrad`, `LieAlgebra.apply_dualGrad`, `LieAlgebra.contDiff_infty_dualGrad`.
- `LieAlgebra.liePoissonBracket`, `LieAlgebra.isPoissonBracket_liePoissonBracket`,
  `LieAlgebra.eq_liePoissonBracket_of_dualCoord`, `LieAlgebra.dualCoordLieHom`,
  `LieAlgebra.liePoissonBracket_eq_zero_iff`, `LieAlgebra.dualCoord_mem_poissonCenter_iff`.
- `LinearMap.IsPoissonBracket.liePoissonMomentumMap`,
  `LinearMap.IsPoissonBracket.isPoissonSmoothMap_liePoissonMomentumMap`,
  `LinearMap.IsPoissonBracket.apply_comp_liePoissonMomentumMap_eq_zero_of_mem_poissonCenter`.

## References

* E. Fernández-Saiz, J. de Lucas, X. Rivas, M. Zajac, *Hamiltonian stochastic Lie systems and
  applications*, arXiv:2307.06232 (2023) (source licensed under CC BY 4.0).
-/

public section

open Manifold NormedSpace TauCeti
open PaperLib (NormedLieRing NormedLieAlgebra)
open scoped ContDiff Manifold Topology

namespace LieAlgebra

/-! ### Linear coordinate functions and basis-free dual gradients -/

section DualCoord
variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- Smooth linear coordinate function `μ ↦ μ x` on `L →L[ℝ] ℝ` associated to `x : L`. -/
noncomputable def dualCoord (x : L) : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯ :=
  ⟨fun μ ↦ μ x, (inclusionInDoubleDual ℝ L x).contDiff.contMDiff⟩

/-- Unapplied function formula for `LieAlgebra.dualCoord`. -/
theorem dualCoord_def (x : L) : (dualCoord x : (L →L[ℝ] ℝ) → ℝ) = fun μ ↦ μ x := by rfl

/-- Evaluating `dualCoord x` at `μ : L →L[ℝ] ℝ` yields `μ x`. -/
@[simp, grind =] theorem dualCoord_apply (x : L) (μ : L →L[ℝ] ℝ) : dualCoord x μ = μ x := by rfl

/-- The linear coordinate of `0 : L` is `0`. -/
@[simp] theorem dualCoord_zero : dualCoord (0 : L) = 0 := by ext μ; simp

/-- Additivity `dualCoord (x + y) = dualCoord x + dualCoord y` in `x : L`. -/
theorem dualCoord_add (x y : L) : dualCoord (x + y) = dualCoord x + dualCoord y := by ext μ; simp

/-- Scalar linearity `dualCoord (r • x) = r • dualCoord x` in `x : L`. -/
theorem dualCoord_smul (r : ℝ) (x : L) : dualCoord (r • x) = r • dualCoord x := by ext μ; simp

variable (L) in
/-- `ℝ`-linear embedding `x ↦ dualCoord x` from `L` into smooth scalar functions on `L →L[ℝ] ℝ`. -/
noncomputable def dualCoordLinearMap : L →ₗ[ℝ] C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯ :=
  { toFun := dualCoord, map_add' := dualCoord_add, map_smul' := dualCoord_smul }

variable (L) in
/-- Definitional function formula for `LieAlgebra.dualCoordLinearMap`. -/
theorem dualCoordLinearMap_def :
    (dualCoordLinearMap L : L → C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯) = dualCoord := by rfl

/-- Evaluating `dualCoordLinearMap L` at `x : L` yields `dualCoord x`. -/
@[simp, grind =] theorem dualCoordLinearMap_apply (x : L) : dualCoordLinearMap L x = dualCoord x :=
  by rfl

/-- By Hahn–Banach separation (`inclusionInDoubleDualLi`), `dualCoord` is injective on `L`. -/
theorem dualCoord_injective :
    Function.Injective (dualCoord : L → C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯) := fun _ _ h ↦
  (inclusionInDoubleDualLi ℝ (E := L)).injective (ContinuousLinearMap.ext fun μ ↦ congrArg (· μ) h)

/-- A linear coordinate `dualCoord x` vanishes iff `x = 0`. -/
@[simp] theorem dualCoord_eq_zero_iff {x : L} : dualCoord x = 0 ↔ x = 0 :=
  ⟨fun h ↦ dualCoord_injective (h.trans dualCoord_zero.symm), fun h ↦ h ▸ dualCoord_zero⟩

/-- A linear coordinate function `dualCoord x` is constant iff `x = 0`. -/
theorem dualCoord_mem_range_algebraMap_iff {x : L} :
    dualCoord x ∈ Set.range (algebraMap ℝ C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯) ↔ x = 0 := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hx ↦ ⟨0, by rw [hx, dualCoord_zero, map_zero]⟩⟩
  have hr0 : r = 0 := by simpa using congrArg (· (0 : L →L[ℝ] ℝ)) hr
  rw [← dualCoord_eq_zero_iff, ← hr, hr0, map_zero]

/-- Directional Fréchet derivative of `dualCoord x` at `μ` in direction `ν` equals `ν x`. -/
@[simp, grind =] theorem fderiv_dualCoord_apply (x : L) (μ ν : L →L[ℝ] ℝ) :
    fderiv ℝ (dualCoord x) μ ν = ν x := by
  change fderiv ℝ (inclusionInDoubleDual ℝ L x) μ ν = ν x
  rw [(inclusionInDoubleDual ℝ L x).fderiv, dual_def]

end DualCoord

section DualGrad
variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

variable (L) in
/-- Reflexive continuous linear equivalence `L ≃L[ℝ] ((L →L[ℝ] ℝ) →L[ℝ] ℝ)` identifying a
finite-dimensional real normed space `L` with its continuous bidual. -/
noncomputable def doubleDualEquiv : L ≃L[ℝ] ((L →L[ℝ] ℝ) →L[ℝ] ℝ) :=
  (LinearEquiv.ofBijective (inclusionInDoubleDual ℝ L).toLinearMap
    ⟨(inclusionInDoubleDualLi ℝ (E := L)).injective,
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional⟩).toContinuousLinearEquiv

/-- Evaluating `doubleDualEquiv L x` at `μ : L →L[ℝ] ℝ` yields `μ x`. -/
@[simp, grind =] theorem doubleDualEquiv_apply (x : L) (μ : L →L[ℝ] ℝ) :
    doubleDualEquiv L x μ = μ x := by rfl

/-- Pairing `(doubleDualEquiv L).symm Φ` with `ν : L →L[ℝ] ℝ` evaluates `Φ ν`. -/
@[simp, grind =] theorem apply_doubleDualEquiv_symm (Φ : (L →L[ℝ] ℝ) →L[ℝ] ℝ) (ν : L →L[ℝ] ℝ) :
    ν ((doubleDualEquiv L).symm Φ) = Φ ν := by
  change doubleDualEquiv L ((doubleDualEquiv L).symm Φ) ν = Φ ν
  rw [(doubleDualEquiv L).apply_symm_apply]

/-- Basis-free dual gradient `dualGrad F μ : L` of `F : (L →L[ℝ] ℝ) → ℝ` at `μ : L →L[ℝ] ℝ`,
uniquely characterized by `∀ ν : L →L[ℝ] ℝ, ν (dualGrad F μ) = fderiv ℝ F μ ν`. -/
noncomputable def dualGrad (F : (L →L[ℝ] ℝ) → ℝ) (μ : L →L[ℝ] ℝ) : L :=
  (doubleDualEquiv L).symm (fderiv ℝ F μ)

/-- Definitional formula for `LieAlgebra.dualGrad` via `doubleDualEquiv` and `fderiv`. -/
theorem dualGrad_def (F : (L →L[ℝ] ℝ) → ℝ) (μ : L →L[ℝ] ℝ) :
    dualGrad F μ = (doubleDualEquiv L).symm (fderiv ℝ F μ) := by rfl

/-- Evaluating any functional `ν : L →L[ℝ] ℝ` on `dualGrad F μ` yields `fderiv ℝ F μ ν`. -/
@[simp, grind =] theorem apply_dualGrad (F : (L →L[ℝ] ℝ) → ℝ) (μ ν : L →L[ℝ] ℝ) :
    ν (dualGrad F μ) = fderiv ℝ F μ ν := apply_doubleDualEquiv_symm (fderiv ℝ F μ) ν

/-- Uniqueness characterization of `dualGrad F μ` by pairing against all `ν : L →L[ℝ] ℝ`. -/
theorem eq_dualGrad_iff {F : (L →L[ℝ] ℝ) → ℝ} {μ : L →L[ℝ] ℝ} {x : L} :
    x = dualGrad F μ ↔ ∀ ν : L →L[ℝ] ℝ, ν x = fderiv ℝ F μ ν :=
  ⟨fun h ν ↦ h ▸ apply_dualGrad F μ ν, fun h ↦ (doubleDualEquiv L).injective <|
    ContinuousLinearMap.ext fun ν ↦ (h ν).trans (apply_dualGrad F μ ν).symm⟩

/-- Symmetric uniqueness characterization `dualGrad F μ = x ↔ ∀ ν, ν x = fderiv ℝ F μ ν`. -/
theorem dualGrad_eq_iff {F : (L →L[ℝ] ℝ) → ℝ} {μ : L →L[ℝ] ℝ} {x : L} :
    dualGrad F μ = x ↔ ∀ ν : L →L[ℝ] ℝ, ν x = fderiv ℝ F μ ν := eq_comm.trans eq_dualGrad_iff

/-- If `F` is `C^{n+1}` on `L →L[ℝ] ℝ`, then `μ ↦ dualGrad F μ` is `C^n`. -/
theorem contDiff_dualGrad {n : WithTop ℕ∞} {F : (L →L[ℝ] ℝ) → ℝ} (hF : ContDiff ℝ (n + 1) F) :
    ContDiff ℝ n (dualGrad F) := (doubleDualEquiv L).symm.contDiff.comp (hF.fderiv_right le_rfl)

/-- For every smooth `F : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯`, `dualGrad F` is `C^∞`. -/
theorem contDiff_infty_dualGrad (F : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯) :
    ContDiff ℝ ∞ (dualGrad F) := contDiff_dualGrad (n := ∞) (by simpa using F.contMDiff.contDiff)

/-- The dual gradient of a constant function vanishes. -/
@[simp] theorem dualGrad_const (c : ℝ) (μ : L →L[ℝ] ℝ) :
    dualGrad (fun _ : L →L[ℝ] ℝ ↦ c) μ = 0 := by rw [dualGrad_eq_iff]; intro ν; simp

/-- The dual gradient of `dualCoord x` at every `μ` equals `x`. -/
@[simp, grind =] theorem dualGrad_dualCoord (x : L) (μ : L →L[ℝ] ℝ) :
    dualGrad (dualCoord x) μ = x := by rw [dualGrad_eq_iff]; intro ν; rw [fderiv_dualCoord_apply]

/-- Additivity of `dualGrad` for functions differentiable at `μ`. -/
theorem dualGrad_add {F G : (L →L[ℝ] ℝ) → ℝ} {μ : L →L[ℝ] ℝ}
    (hF : DifferentiableAt ℝ F μ) (hG : DifferentiableAt ℝ G μ) :
    dualGrad (F + G) μ = dualGrad F μ + dualGrad G μ := by
  rw [dualGrad_def, fderiv_add hF hG, map_add, ← dualGrad_def, ← dualGrad_def]

/-- Scalar homogeneity `dualGrad (c • F) μ = c • dualGrad F μ`. -/
theorem dualGrad_const_smul (c : ℝ) (F : (L →L[ℝ] ℝ) → ℝ) (μ : L →L[ℝ] ℝ) :
    dualGrad (c • F) μ = c • dualGrad F μ := by
  rw [dualGrad_def, fderiv_const_smul_field, Pi.smul_apply, map_smul, ← dualGrad_def]

/-- Leibniz product rule `dualGrad (F * G) μ = F μ • dualGrad G μ + G μ • dualGrad F μ`. -/
theorem dualGrad_mul {F G : (L →L[ℝ] ℝ) → ℝ} {μ : L →L[ℝ] ℝ}
    (hF : DifferentiableAt ℝ F μ) (hG : DifferentiableAt ℝ G μ) :
    dualGrad (F * G) μ = F μ • dualGrad G μ + G μ • dualGrad F μ := by
  rw [dualGrad_def, fderiv_mul hF hG, map_add, map_smul, map_smul, ← dualGrad_def, ← dualGrad_def]

/-- Scalar chain rule `dualGrad (φ ∘ F) μ = deriv φ (F μ) • dualGrad F μ`. -/
theorem dualGrad_comp_scalar {φ : ℝ → ℝ} {F : (L →L[ℝ] ℝ) → ℝ} {μ : L →L[ℝ] ℝ}
    (hφ : DifferentiableAt ℝ φ (F μ)) (hF : DifferentiableAt ℝ F μ) :
    dualGrad (φ ∘ F) μ = deriv φ (F μ) • dualGrad F μ := by
  rw [dualGrad_eq_iff]; intro ν
  rw [(hφ.hasDerivAt.comp_hasFDerivAt μ hF.hasFDerivAt).fderiv, smul_apply,
    map_smul, apply_dualGrad, smul_eq_mul]

/-- General chain rule for `dualGrad` under pullback along a differentiable map `Ψ`. -/
theorem apply_dualGrad_comp {L' : Type*} [NormedAddCommGroup L'] [NormedSpace ℝ L']
    [FiniteDimensional ℝ L'] {F : (L' →L[ℝ] ℝ) → ℝ} {Ψ : (L →L[ℝ] ℝ) → (L' →L[ℝ] ℝ)}
    {μ : L →L[ℝ] ℝ} (hF : DifferentiableAt ℝ F (Ψ μ)) (hΨ : DifferentiableAt ℝ Ψ μ)
    (ν : L →L[ℝ] ℝ) : ν (dualGrad (F ∘ Ψ) μ) = (fderiv ℝ Ψ μ ν) (dualGrad F (Ψ μ)) := by
  rw [apply_dualGrad, fderiv_comp μ hF hΨ, ContinuousLinearMap.comp_apply, apply_dualGrad]

end DualGrad

/-! ### Smooth Kirillov–Kostant–Souriau (Lie–Poisson) bracket -/

section LiePoissonBracket
variable {L : Type*} [NormedLieRing L] [NormedLieAlgebra ℝ L] [FiniteDimensional ℝ L]

variable (L) in
private noncomputable def lieBracketCLM : L →L[ℝ] L →L[ℝ] L :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (L →ₗ[ℝ] L) ≃ₗ[ℝ] (L →L[ℝ] L)).toLinearMap ∘ₗ
      { toFun := fun x ↦
          { toFun := fun y ↦ ⁅x, y⁆, map_add' := lie_add x, map_smul' := fun r y ↦ lie_smul r x y }
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ add_lie x₁ x₂ y
        map_smul' := fun r x ↦ LinearMap.ext fun y ↦ smul_lie r x y })

@[simp] private theorem lieBracketCLM_apply (x y : L) : lieBracketCLM L x y = ⁅x, y⁆ := by
  simp [lieBracketCLM]

private theorem contMDiff_liePoissonBracket_raw (F G : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯) :
    ContMDiff 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, ℝ) ∞ (fun μ : L →L[ℝ] ℝ ↦ μ ⁅dualGrad F μ, dualGrad G μ⁆) := by
  have heq : (fun μ : L →L[ℝ] ℝ ↦ ⁅dualGrad F μ, dualGrad G μ⁆) =
      fun μ ↦ lieBracketCLM L (dualGrad F μ) (dualGrad G μ) := funext fun _ ↦ by simp
  exact (contDiff_id.clm_apply (heq ▸ ((lieBracketCLM L).contDiff.comp
    (contDiff_infty_dualGrad F)).clm_apply (contDiff_infty_dualGrad G))).contMDiff

variable (L) in
/-- Smooth **Kirillov–Kostant–Souriau (Lie–Poisson) bracket** on
`C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯`, given by
`liePoissonBracket L F G μ = μ ⁅dualGrad F μ, dualGrad G μ⁆`. -/
noncomputable def liePoissonBracket :
    C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯ where
  toFun F :=
    { toFun := fun G ↦ ⟨fun μ ↦ μ ⁅dualGrad F μ, dualGrad G μ⁆, contMDiff_liePoissonBracket_raw F G⟩
      map_add' := fun G₁ G₂ ↦ ContMDiffMap.ext fun μ ↦ by
        change μ ⁅dualGrad F μ, dualGrad (⇑G₁ + ⇑G₂) μ⁆ =
          μ ⁅dualGrad F μ, dualGrad G₁ μ⁆ + μ ⁅dualGrad F μ, dualGrad G₂ μ⁆
        rw [dualGrad_add (G₁.contMDiff.contDiff.differentiable (by simp) μ)
          (G₂.contMDiff.contDiff.differentiable (by simp) μ), lie_add, map_add]
      map_smul' := fun r G ↦ ContMDiffMap.ext fun μ ↦ by
        change μ ⁅dualGrad F μ, dualGrad (r • ⇑G) μ⁆ = r * μ ⁅dualGrad F μ, dualGrad G μ⁆
        rw [dualGrad_const_smul, lie_smul, map_smul, smul_eq_mul] }
  map_add' F₁ F₂ := LinearMap.ext fun G ↦ ContMDiffMap.ext fun μ ↦ by
    change μ ⁅dualGrad (⇑F₁ + ⇑F₂) μ, dualGrad G μ⁆ =
      μ ⁅dualGrad F₁ μ, dualGrad G μ⁆ + μ ⁅dualGrad F₂ μ, dualGrad G μ⁆
    rw [dualGrad_add (F₁.contMDiff.contDiff.differentiable (by simp) μ)
      (F₂.contMDiff.contDiff.differentiable (by simp) μ), add_lie, map_add]
  map_smul' r F := LinearMap.ext fun G ↦ ContMDiffMap.ext fun μ ↦ by
    change μ ⁅dualGrad (r • ⇑F) μ, dualGrad G μ⁆ = r * μ ⁅dualGrad F μ, dualGrad G μ⁆
    rw [dualGrad_const_smul, smul_lie, map_smul, smul_eq_mul]

/-- Pointwise evaluation formula for `LieAlgebra.liePoissonBracket`. -/
@[simp, grind =] theorem liePoissonBracket_apply
    (F G : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯) (μ : L →L[ℝ] ℝ) :
    liePoissonBracket L F G μ = μ ⁅dualGrad F μ, dualGrad G μ⁆ := by rfl

/-- Pointwise bridge between `liePoissonBracket` and `Module.Dual.kirillovForm` on `L`. -/
theorem liePoissonBracket_eq_kirillovForm
    (F G : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯) (μ : L →L[ℝ] ℝ) :
    liePoissonBracket L F G μ =
      Module.Dual.kirillovForm μ.toLinearMap (dualGrad F μ) (dualGrad G μ) := by
  rw [liePoissonBracket_apply, Module.Dual.kirillovForm_apply]; rfl

/-- At `0 : L →L[ℝ] ℝ`, the Lie–Poisson bracket of any two smooth functions vanishes. -/
theorem liePoissonBracket_zero_apply (F G : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯) :
    liePoissonBracket L F G 0 = 0 := by simp

/-- On linear coordinate functions, `liePoissonBracket` reproduces the Lie bracket of `L`. -/
@[simp, grind =] theorem liePoissonBracket_dualCoord (x y : L) :
    liePoissonBracket L (dualCoord x) (dualCoord y) = dualCoord ⁅x, y⁆ := by
  ext μ; simp [liePoissonBracket_apply]

/-- Left evaluation of `liePoissonBracket` on a linear coordinate `dualCoord x`. -/
theorem liePoissonBracket_dualCoord_left (x : L)
    (G : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯) (μ : L →L[ℝ] ℝ) :
    liePoissonBracket L (dualCoord x) G μ = μ ⁅x, dualGrad G μ⁆ := by simp [liePoissonBracket_apply]

private theorem apply_fderiv_dualGrad_comm (G : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯)
    (μ τ ν : L →L[ℝ] ℝ) : ν (fderiv ℝ (dualGrad G) μ τ) = τ (fderiv ℝ (dualGrad G) μ ν) := by
  have hG2 : ContDiffAt ℝ 2 G μ := (G.contMDiff.contDiff.of_le (by simp)).contDiffAt
  have hd : fderiv ℝ (dualGrad G) μ =
      ((doubleDualEquiv L).symm : ((L →L[ℝ] ℝ) →L[ℝ] ℝ) →L[ℝ] L).comp (fderiv ℝ (fderiv ℝ G) μ) :=
    ((doubleDualEquiv L).symm.hasFDerivAt.comp μ (hG2.hasFDerivAt_fderiv le_rfl)).fderiv
  rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearEquiv.coe_coe, apply_doubleDualEquiv_symm]
  exact (hG2.isSymmSndFDerivAt (by simp)).eq τ ν

private theorem fderiv_liePoissonBracket_apply
    (G H : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯) (μ τ : L →L[ℝ] ℝ) :
    fderiv ℝ (liePoissonBracket L G H) μ τ =
      τ ⁅dualGrad G μ, dualGrad H μ⁆ + μ ⁅dualGrad G μ, fderiv ℝ (dualGrad H) μ τ⁆ +
        μ ⁅fderiv ℝ (dualGrad G) μ τ, dualGrad H μ⁆ := by
  have hdG := ((contDiff_infty_dualGrad G).differentiable (by simp) μ).hasFDerivAt
  have hdH := ((contDiff_infty_dualGrad H).differentiable (by simp) μ).hasFDerivAt
  have hlie1 : HasFDerivAt (fun ν ↦ lieBracketCLM L (dualGrad G ν))
      ((lieBracketCLM L).comp (fderiv ℝ (dualGrad G) μ)) μ :=
    (lieBracketCLM L).hasFDerivAt.comp μ hdG
  have hfull := (hasFDerivAt_id μ).clm_apply (hlie1.clm_apply hdH)
  have heq : (liePoissonBracket L G H : (L →L[ℝ] ℝ) → ℝ) =
      fun y ↦ (id y) (lieBracketCLM L (dualGrad G y) (dualGrad H y)) :=
    funext fun _ ↦ by simp [liePoissonBracket_apply]
  rw [heq, hfull.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply, id_eq, lieBracketCLM_apply, map_add]
  abel

variable (L) in
/-- **Kirillov–Kostant–Souriau Theorem**: `liePoissonBracket L` is an algebraic (and smooth)
Poisson bracket on `C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯`. -/
theorem isPoissonBracket_liePoissonBracket : (liePoissonBracket L).IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun F ↦ ContMDiffMap.ext fun μ ↦ by simp [liePoissonBracket_apply],
    fun F G H ↦ ContMDiffMap.ext fun μ ↦ ?_, fun F G H ↦ ContMDiffMap.ext fun μ ↦ ?_⟩
  · let α (K : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯) : L →L[ℝ] ℝ :=
      μ.comp (lieBracketCLM L (dualGrad K μ))
    have hα (K : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯) (w : L) : α K w = μ ⁅dualGrad K μ, w⁆ := by
      simp [α]
    have hnest (A B C : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯) :
        liePoissonBracket L A (liePoissonBracket L B C) μ =
          μ ⁅dualGrad A μ, ⁅dualGrad B μ, dualGrad C μ⁆⁆ +
            α B (fderiv ℝ (dualGrad C) μ (α A)) - α C (fderiv ℝ (dualGrad B) μ (α A)) := by
      calc liePoissonBracket L A (liePoissonBracket L B C) μ
          = α A (dualGrad (liePoissonBracket L B C) μ) := (hα A _).symm
        _ = fderiv ℝ (liePoissonBracket L B C) μ (α A) := apply_dualGrad _ μ (α A)
        _ = α A ⁅dualGrad B μ, dualGrad C μ⁆ + μ ⁅dualGrad B μ, fderiv ℝ (dualGrad C) μ (α A)⁆ +
              μ ⁅fderiv ℝ (dualGrad B) μ (α A), dualGrad C μ⁆ :=
            fderiv_liePoissonBracket_apply B C μ (α A)
        _ = _ := by rw [hα, hα, hα, ← lie_skew (fderiv ℝ (dualGrad B) μ (α A)), map_neg]; ring
    rw [ContMDiffMap.coe_add, ContMDiffMap.coe_add, Pi.add_apply, Pi.add_apply,
      ContMDiffMap.coe_zero, Pi.zero_apply, hnest F G H, hnest G H F, hnest H F G,
      apply_fderiv_dualGrad_comm H μ (α F) (α G), apply_fderiv_dualGrad_comm F μ (α G) (α H),
      apply_fderiv_dualGrad_comm G μ (α H) (α F)]
    have hμjac : μ ⁅dualGrad F μ, ⁅dualGrad G μ, dualGrad H μ⁆⁆ +
        μ ⁅dualGrad G μ, ⁅dualGrad H μ, dualGrad F μ⁆⁆ +
          μ ⁅dualGrad H μ, ⁅dualGrad F μ, dualGrad G μ⁆⁆ = 0 := by
      rw [← map_add, ← map_add, lie_jacobi, map_zero]
    linarith
  · rw [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.add_apply,
      Pi.mul_apply, Pi.mul_apply, liePoissonBracket_apply, liePoissonBracket_apply,
      liePoissonBracket_apply]
    change μ ⁅dualGrad F μ, dualGrad (⇑G * ⇑H) μ⁆ =
      μ ⁅dualGrad F μ, dualGrad G μ⁆ * H μ + G μ * μ ⁅dualGrad F μ, dualGrad H μ⁆
    rw [dualGrad_mul (G.contMDiff.contDiff.differentiable (by simp) μ)
      (H.contMDiff.contDiff.differentiable (by simp) μ), lie_add, lie_smul, lie_smul, map_add,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring

private theorem exists_hadamard_dualCoord {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ L)
    (F : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯) (μ : L →L[ℝ] ℝ) :
    ∃ a : ι → C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯, (∀ i, a i μ = b.coord i (dualGrad F μ)) ∧
      F - algebraMap ℝ C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯ (F μ) = ∑ i, a i * (dualCoord (b i) -
        algebraMap ℝ C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯ (μ (b i))) := by
  classical
  let bDual : Module.Basis ι ℝ (L →L[ℝ] ℝ) := b.dualBasis.map LinearMap.toContinuousLinearMap
  have hbDual_apply (i : ι) (x : L) : bDual i x = b.coord i x := by
    change LinearMap.toContinuousLinearMap (b.dualBasis i) x = b.coord i x
    rw [LinearMap.coe_toContinuousLinearMap', b.dualBasis_apply, b.coord_apply]
  have hbDual_coord (i : ι) (ν : L →L[ℝ] ℝ) : bDual.coord i ν = ν (b i) := by
    have hν : ν = ∑ j, ν (b j) • bDual j := ContinuousLinearMap.ext fun x ↦ by
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, hbDual_apply,
        smul_eq_mul, mul_comm (ν (b _))]
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, b.coord_apply]
    conv_lhs => rw [hν]
    rw [bDual.coord_apply, map_sum]; simp [Finsupp.single_apply]
  obtain ⟨a, haμ, ha⟩ := ContMDiffMap.exists_hadamard_coords F μ bDual
  refine ⟨a, fun i ↦ by rw [haμ i, ← apply_dualGrad F μ (bDual i), hbDual_apply],
    TauCeti.sub_algebraMap_eq_sum_mul_sub_algebraMap μ F a (fun i ↦ dualCoord (b i)) fun ν ↦ ?_⟩
  simpa only [hbDual_coord, dualCoord_apply] using ha ν

private theorem derivation_comp_eq_of_dualCoord {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] (D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯)
    (φ : C^∞⟮I, M; 𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ⟯) (ψ : L →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (hφψ : ∀ x : L, (dualCoord x).comp φ = ψ x)
    (F : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯) (m : M) :
    D (F.comp φ) m = D (ψ (dualGrad F (φ m))) m := by
  let b := Module.Basis.ofVectorSpace ℝ L
  obtain ⟨a, haμ, hF⟩ := exists_hadamard_dualCoord b F (φ m)
  have hpull := congrArg (ContMDiffMap.compRightAlgHom ℝ ℝ φ) hF
  simp only [map_sub, AlgHom.commutes, map_sum, map_mul,
    ContMDiffMap.compRightAlgHom_apply, hφψ] at hpull
  have hD := congrArg (fun g ↦ D g m) hpull
  simp only [map_sub, Derivation.map_algebraMap, sub_zero, map_sum,
    ContMDiffMap.coe_sum, Finset.sum_apply] at hD
  have hterm (i : Module.Basis.ofVectorSpaceIndex ℝ L) :
      D ((a i).comp φ * (ψ (b i) - algebraMap ℝ C^∞⟮I, M; ℝ⟯ (φ m (b i)))) m =
        b.coord i (dualGrad F (φ m)) * D (ψ (b i)) m := by
    have hzero : (ψ (b i) - algebraMap ℝ C^∞⟮I, M; ℝ⟯ (φ m (b i))) m = 0 := by
      have heval := congrArg (· m) (hφψ (b i))
      simp [ContMDiffMap.algebraMap_apply, ← heval]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ContMDiffMap.coe_add, Pi.add_apply,
      ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply, hzero, zero_mul,
      add_zero, map_sub, Derivation.map_algebraMap, sub_zero, ContMDiffMap.comp_apply, haμ i]
  rw [hD]; simp_rw [hterm]
  conv_rhs => rw [← b.sum_repr (dualGrad F (φ m))]
  rw [map_sum, map_sum D, ContMDiffMap.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [ψ.map_smul, D.map_smul, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, b.coord_apply]

/-- **Uniqueness of the Lie–Poisson bracket**: any Poisson bracket `B'` on
`C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯` satisfying `B' (dualCoord x) (dualCoord y) = dualCoord ⁅x, y⁆`
for all `x, y : L` equals `liePoissonBracket L`. -/
theorem eq_liePoissonBracket_of_dualCoord
    {B' : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯}
    (hB' : B'.IsPoissonBracket) (h : ∀ x y : L, B' (dualCoord x) (dualCoord y) = dualCoord ⁅x, y⁆) :
    B' = liePoissonBracket L := by
  have hid : ∀ x : L, (dualCoord x).comp ContMDiffMap.id = dualCoordLinearMap L x :=
    fun _ ↦ ContMDiffMap.ext fun _ ↦ rfl
  have hcomp (K : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯) : K.comp ContMDiffMap.id = K :=
    ContMDiffMap.ext fun _ ↦ rfl
  ext F G μ
  have hidμ : (ContMDiffMap.id : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; 𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ⟯) μ =
      μ := rfl
  have h1 : B' F G μ = B' F (dualCoord (dualGrad G μ)) μ := by
    simpa [hcomp, hidμ] using derivation_comp_eq_of_dualCoord (hB'.hamiltonianDerivation F)
      ContMDiffMap.id (dualCoordLinearMap L) hid G μ
  have h2 : B' (dualCoord (dualGrad G μ)) F μ =
      B' (dualCoord (dualGrad G μ)) (dualCoord (dualGrad F μ)) μ := by
    simpa [hcomp, hidμ] using derivation_comp_eq_of_dualCoord
      (hB'.hamiltonianDerivation (dualCoord (dualGrad G μ))) ContMDiffMap.id
      (dualCoordLinearMap L) hid F μ
  have hs₁ := congrArg (· μ) (hB'.skew F (dualCoord (dualGrad G μ)))
  have hs₂ := congrArg (· μ) (hB'.skew (dualCoord (dualGrad F μ)) (dualCoord (dualGrad G μ)))
  simp only [ContMDiffMap.coe_neg, Pi.neg_apply] at hs₁ hs₂
  rw [h1, hs₁, h2, ← hs₂, h, dualCoord_apply, liePoissonBracket_apply]

variable (L) in
/-- Canonical Lie algebra homomorphism
`L →ₗ⁅ℝ⁆ (isPoissonBracket_liePoissonBracket L).PoissonLieAlgebra` sending `x ↦ dualCoord x`. -/
noncomputable def dualCoordLieHom :
    L →ₗ⁅ℝ⁆ (isPoissonBracket_liePoissonBracket L).PoissonLieAlgebra where
  toLinearMap := (isPoissonBracket_liePoissonBracket L).poissonLieAlgebraEquiv.symm.toLinearMap ∘ₗ
    dualCoordLinearMap L
  map_lie' :=
    LinearMap.IsPoissonBracket.PoissonLieAlgebra.ext (by simp [liePoissonBracket_dualCoord])

/-- Evaluating `poissonLieAlgebraEquiv` on `dualCoordLieHom L x` recovers `dualCoord x`. -/
@[simp, grind =] theorem poissonLieAlgebraEquiv_dualCoordLieHom (x : L) :
    (isPoissonBracket_liePoissonBracket L).poissonLieAlgebraEquiv (dualCoordLieHom L x) =
      dualCoord x :=
  (isPoissonBracket_liePoissonBracket L).poissonLieAlgebraEquiv.apply_symm_apply (dualCoord x)

/-- At `0 : L →L[ℝ] ℝ`, the characteristic distribution of `liePoissonBracket L` vanishes. -/
theorem characteristicDist_liePoissonBracket_zero :
    (isPoissonBracket_liePoissonBracket L).characteristicDist 0 = ⊥ := by
  rw [eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]
  obtain ⟨F, rfl⟩ :=
    ((isPoissonBracket_liePoissonBracket L).mem_characteristicDist_iff_exists_hamiltonianVectorField
      (x := (0 : L →L[ℝ] ℝ)) (v := v)).mp hv
  apply tangentToPointDerivation_injective (I := 𝓘(ℝ, L →L[ℝ] ℝ)) (0 : L →L[ℝ] ℝ)
  ext (G : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply, map_zero,
    (isPoissonBracket_liePoissonBracket L).mvfderiv_hamiltonianVectorField,
    liePoissonBracket_zero_apply]

variable (L) in
/-- `liePoissonBracket L` vanishes identically if and only if `L` is abelian (`IsLieAbelian L`). -/
theorem liePoissonBracket_eq_zero_iff : liePoissonBracket L = 0 ↔ IsLieAbelian L := by
  refine ⟨fun h0 ↦ ⟨fun x y ↦ dualCoord_injective ?_⟩, fun _ ↦ ?_⟩
  · rw [← liePoissonBracket_dualCoord, h0, LinearMap.zero_apply, LinearMap.zero_apply,
      dualCoord_zero]
  · ext F G μ; simp [liePoissonBracket_apply, LieModule.IsTrivial.trivial]

/-- `dualCoord x` belongs to `poissonCenter` of `liePoissonBracket L` iff `x ∈ center ℝ L`. -/
@[grind =] theorem dualCoord_mem_poissonCenter_iff {x : L} :
    dualCoord x ∈ (isPoissonBracket_liePoissonBracket L).poissonCenter ↔
      x ∈ LieAlgebra.center ℝ L := by
  rw [(isPoissonBracket_liePoissonBracket L).mem_poissonCenter_iff, LieModule.mem_maxTrivSubmodule]
  refine ⟨fun hx y ↦ ?_, fun hx G ↦ ContMDiffMap.ext fun μ ↦ ?_⟩
  · have hxy : dualCoord ⁅x, y⁆ = 0 := by rw [← liePoissonBracket_dualCoord]; exact hx (dualCoord y)
    rw [← lie_skew y x, dualCoord_eq_zero_iff.mp hxy, neg_zero]
  · rw [liePoissonBracket_dualCoord_left, ← lie_skew x (dualGrad G μ), hx (dualGrad G μ),
      neg_zero, map_zero, ContMDiffMap.coe_zero, Pi.zero_apply]

end LiePoissonBracket

/-! ### `𝔤𝔩₂(ℝ)` non-vacuity and Casimir separation witnesses -/

section MatrixWitness

/-- Frobenius normed Lie ring instance on `Matrix (Fin 2) (Fin 2) ℝ` with commutator bracket. -/
@[instance_reducible] noncomputable local instance instNormedLieRingMatrixFinTwo :
    NormedLieRing (Matrix (Fin 2) (Fin 2) ℝ) :=
  @PaperLib.NormedLieRing.ofNormedRing (Matrix (Fin 2) (Fin 2) ℝ) Matrix.frobeniusNormedRing

/-- Frobenius normed real Lie algebra instance on `Matrix (Fin 2) (Fin 2) ℝ`. -/
@[instance_reducible] noncomputable local instance instNormedLieAlgebraMatrixFinTwo :
    NormedLieAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  @PaperLib.NormedLieAlgebra.ofNormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) _
    Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra

/-- Non-vacuity witness: on `𝔤𝔩₂(ℝ) = Matrix (Fin 2) (Fin 2) ℝ`, `liePoissonBracket` is nonzero. -/
theorem liePoissonBracket_matrix_fin_two_ne_zero :
    liePoissonBracket (Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
  rw [ne_eq, liePoissonBracket_eq_zero_iff]; intro _
  have h01 := LieModule.IsTrivial.trivial
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ)) (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℝ))
  change Matrix.single (0 : Fin 2) 1 (1 : ℝ) * Matrix.single 1 0 1 -
    Matrix.single 1 0 1 * Matrix.single 0 1 1 = 0 at h01
  simp only [Matrix.single_mul_single_same] at h01
  have hentry := congrFun (congrFun h01 0) 0
  simp at hentry

/-- The trace Casimir coordinate `dualCoord 1` on `Matrix (Fin 2) (Fin 2) ℝ` lies in
`poissonCenter`. -/
theorem dualCoord_one_matrix_fin_two_mem_poissonCenter :
    dualCoord (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈
      (isPoissonBracket_liePoissonBracket (Matrix (Fin 2) (Fin 2) ℝ)).poissonCenter := by
  rw [dualCoord_mem_poissonCenter_iff, LieModule.mem_maxTrivSubmodule]
  intro A; change A * 1 - 1 * A = 0; simp

/-- The trace Casimir coordinate `dualCoord 1` on `Matrix (Fin 2) (Fin 2) ℝ` is nonconstant. -/
theorem dualCoord_one_matrix_fin_two_notMem_range_algebraMap :
    dualCoord (1 : Matrix (Fin 2) (Fin 2) ℝ) ∉ Set.range (algebraMap ℝ _) := by
  rw [dualCoord_mem_range_algebraMap_iff]; exact one_ne_zero

/-- Separation witness: the off-diagonal coordinate `dualCoord (Matrix.single 0 1 1)` on
`Matrix (Fin 2) (Fin 2) ℝ` does not belong to `poissonCenter`. -/
theorem dualCoord_single_matrix_fin_two_notMem_poissonCenter :
    dualCoord (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ)) ∉
      (isPoissonBracket_liePoissonBracket (Matrix (Fin 2) (Fin 2) ℝ)).poissonCenter := by
  rw [dualCoord_mem_poissonCenter_iff, LieModule.mem_maxTrivSubmodule]; intro h
  have h10 := h (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℝ))
  change Matrix.single (1 : Fin 2) 0 (1 : ℝ) * Matrix.single 0 1 1 -
    Matrix.single 0 1 1 * Matrix.single 1 0 1 = 0 at h10
  simp only [Matrix.single_mul_single_same] at h10
  have hentry := congrFun (congrFun h10 1) 1
  simp at hentry

end MatrixWitness

end LieAlgebra

/-! ### Lie–Poisson momentum maps and Casimir pullback -/

namespace LinearMap
variable {E H M L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedLieRing L] [NormedLieAlgebra ℝ L] [FiniteDimensional ℝ L]
  {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

private noncomputable def momentumEvalCLM (hB : B.IsPoissonBracket)
    (Φ : L →ₗ⁅ℝ⁆ hB.PoissonLieAlgebra) (m : M) : L →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((ContMDiffMap.evalAlgHom m : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ).toLinearMap ∘ₗ
      hB.poissonLieAlgebraEquiv.toLinearMap ∘ₗ Φ.toLinearMap)

private theorem contMDiff_momentumEvalCLM (hB : B.IsPoissonBracket)
    (Φ : L →ₗ⁅ℝ⁆ hB.PoissonLieAlgebra) :
    ContMDiff I 𝓘(ℝ, L →L[ℝ] ℝ) ∞ (momentumEvalCLM hB Φ) := by
  let b := Module.Basis.ofVectorSpace ℝ L
  have hsum : momentumEvalCLM hB Φ = fun m ↦ ∑ i, (hB.poissonLieAlgebraEquiv (Φ (b i)) m) •
      LinearMap.toContinuousLinearMap (b.coord i) := funext fun m ↦ ContinuousLinearMap.ext fun x ↦
    by
      simp only [momentumEvalCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, LinearEquiv.coe_toLinearMap, LieHom.coe_toLinearMap,
        ContMDiffMap.evalAlgHom_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum, map_sum, ContMDiffMap.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, map_smul, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, b.coord_apply,
          mul_comm]
  exact hsum ▸ ContMDiff.sum fun i _ ↦
    (hB.poissonLieAlgebraEquiv (Φ (b i))).contMDiff.smul contMDiff_const

/-- Smooth **Lie–Poisson momentum map** `M → (L →L[ℝ] ℝ)` associated to a Poisson bracket `B` on
`C^∞⟮I, M; ℝ⟯` and `Φ : L →ₗ⁅ℝ⁆ hB.PoissonLieAlgebra`. -/
noncomputable def IsPoissonBracket.liePoissonMomentumMap (hB : B.IsPoissonBracket)
    (Φ : L →ₗ⁅ℝ⁆ hB.PoissonLieAlgebra) : C^∞⟮I, M; 𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ⟯ :=
  ⟨momentumEvalCLM hB Φ, contMDiff_momentumEvalCLM hB Φ⟩

/-- Pointwise evaluation formula for `IsPoissonBracket.liePoissonMomentumMap`. -/
@[simp, grind =] theorem IsPoissonBracket.liePoissonMomentumMap_apply (hB : B.IsPoissonBracket)
    (Φ : L →ₗ⁅ℝ⁆ hB.PoissonLieAlgebra) (m : M) (x : L) :
    hB.liePoissonMomentumMap Φ m x = hB.poissonLieAlgebraEquiv (Φ x) m := by
  simp [IsPoissonBracket.liePoissonMomentumMap, momentumEvalCLM]

/-- Definitional pointwise evaluation formula for `IsPoissonBracket.liePoissonMomentumMap`. -/
theorem IsPoissonBracket.liePoissonMomentumMap_def (hB : B.IsPoissonBracket)
    (Φ : L →ₗ⁅ℝ⁆ hB.PoissonLieAlgebra) (m : M) :
    (hB.liePoissonMomentumMap Φ m : L → ℝ) = fun x ↦ hB.poissonLieAlgebraEquiv (Φ x) m :=
  funext (hB.liePoissonMomentumMap_apply Φ m)

/-- Pulling back `LieAlgebra.dualCoord x` along `hB.liePoissonMomentumMap Φ` recovers
`hB.poissonLieAlgebraEquiv (Φ x)`. -/
@[simp, grind =] theorem IsPoissonBracket.dualCoord_comp_liePoissonMomentumMap
    (hB : B.IsPoissonBracket) (Φ : L →ₗ⁅ℝ⁆ hB.PoissonLieAlgebra) (x : L) :
    (LieAlgebra.dualCoord x).comp (hB.liePoissonMomentumMap Φ) = hB.poissonLieAlgebraEquiv (Φ x) :=
  ContMDiffMap.ext fun m ↦ hB.liePoissonMomentumMap_apply Φ m x

/-- **Momentum Map Poisson Theorem**: for every Poisson bracket `B` on `C^∞⟮I, M; ℝ⟯` and every
`Φ : L →ₗ⁅ℝ⁆ hB.PoissonLieAlgebra`, `hB.liePoissonMomentumMap Φ` is a smooth Poisson map. -/
theorem IsPoissonBracket.isPoissonSmoothMap_liePoissonMomentumMap (hB : B.IsPoissonBracket)
    (Φ : L →ₗ⁅ℝ⁆ hB.PoissonLieAlgebra) :
    IsPoissonSmoothMap (LieAlgebra.liePoissonBracket L) B (hB.liePoissonMomentumMap Φ) := by
  rw [isPoissonSmoothMap_iff]; intro F G; ext m
  let J := hB.liePoissonMomentumMap Φ
  let ψ : L →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ := hB.poissonLieAlgebraEquiv.toLinearMap ∘ₗ Φ.toLinearMap
  have hJψ : ∀ x : L, (LieAlgebra.dualCoord x).comp J = ψ x :=
    hB.dualCoord_comp_liePoissonMomentumMap Φ
  have h1 : B (F.comp J) (G.comp J) m = B (F.comp J) (ψ (LieAlgebra.dualGrad G (J m))) m := by
    simpa using LieAlgebra.derivation_comp_eq_of_dualCoord
      (hB.hamiltonianDerivation (F.comp J)) J ψ hJψ G m
  have h2 : B (ψ (LieAlgebra.dualGrad G (J m))) (F.comp J) m =
      B (ψ (LieAlgebra.dualGrad G (J m))) (ψ (LieAlgebra.dualGrad F (J m))) m := by
    simpa using LieAlgebra.derivation_comp_eq_of_dualCoord
      (hB.hamiltonianDerivation (ψ (LieAlgebra.dualGrad G (J m)))) J ψ hJψ F m
  have hs₁ := congrArg (· m) (hB.skew (F.comp J) (ψ (LieAlgebra.dualGrad G (J m))))
  have hs₂ := congrArg (· m)
    (hB.skew (ψ (LieAlgebra.dualGrad F (J m))) (ψ (LieAlgebra.dualGrad G (J m))))
  simp only [ContMDiffMap.coe_neg, Pi.neg_apply] at hs₁ hs₂
  have hlie : B (ψ (LieAlgebra.dualGrad F (J m))) (ψ (LieAlgebra.dualGrad G (J m))) =
      ψ ⁅LieAlgebra.dualGrad F (J m), LieAlgebra.dualGrad G (J m)⁆ := by
    simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LieHom.coe_toLinearMap,
      ← hB.poissonLieAlgebraEquiv_lie, Φ.map_lie]
  rw [h1, hs₁, h2, ← hs₂, hlie]; simp [ψ, J, LieAlgebra.liePoissonBracket_apply]

/-- **Casimir Pullback Theorem**: for every Casimir `C` in `poissonCenter` of
`LieAlgebra.liePoissonBracket L` and `x : L`, `C.comp (hB.liePoissonMomentumMap Φ)` commutes
with `hB.poissonLieAlgebraEquiv (Φ x)`. -/
theorem IsPoissonBracket.apply_comp_liePoissonMomentumMap_eq_zero_of_mem_poissonCenter
    (hB : B.IsPoissonBracket) (Φ : L →ₗ⁅ℝ⁆ hB.PoissonLieAlgebra)
    {C : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯}
    (hC : C ∈ (LieAlgebra.isPoissonBracket_liePoissonBracket L).poissonCenter) (x : L) :
    B (hB.poissonLieAlgebraEquiv (Φ x)) (C.comp (hB.liePoissonMomentumMap Φ)) = 0 := by
  rw [← hB.dualCoord_comp_liePoissonMomentumMap Φ x,
    (isPoissonSmoothMap_iff _ _ _).mp (hB.isPoissonSmoothMap_liePoissonMomentumMap Φ)]
  have hC0 : LieAlgebra.liePoissonBracket L (LieAlgebra.dualCoord x) C = 0 := by
    rw [(LieAlgebra.isPoissonBracket_liePoissonBracket L).skew,
      ((LieAlgebra.isPoissonBracket_liePoissonBracket L).mem_poissonCenter_iff.mp hC)
        (LieAlgebra.dualCoord x), neg_zero]
  rw [hC0]; ext m; rfl

/-- The momentum map of `LieAlgebra.dualCoordLieHom L` is the identity map. -/
@[simp] theorem IsPoissonBracket.liePoissonMomentumMap_dualCoordLieHom :
    (LieAlgebra.isPoissonBracket_liePoissonBracket L).liePoissonMomentumMap
      (LieAlgebra.dualCoordLieHom L) = ContMDiffMap.id := by
  ext μ x; simp [LieAlgebra.poissonLieAlgebraEquiv_dualCoordLieHom]; rfl

end LinearMap
