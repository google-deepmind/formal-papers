module

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Plane
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations

import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Planar Differential Forms, Cartan Structure Equations, and Coframe Fundamental Forms

This module develops the coordinate, exterior-algebraic, and geometric theory of planar
differential one-forms and two-forms on `ℝ × ℝ` (`(ℝ × ℝ) → (ℝ × ℝ) [⋀^Fin k]→L[ℝ] ℝ`), intrinsic
and extrinsic Cartan surface structure equations, `𝔰𝔩(2, ℝ)` zero-curvature connection matrices for
pseudospherical triads, and coframe fundamental forms bridged directly to
`ParametricSurface.firstFundForm`, `ParametricSurface.secondFundFormMat`, and
`ParametricSurface.gaussCurvature`:

1. **Planar one-forms, coordinate extraction, and exterior derivative**: `MovingFrame.planeOneForm`,
   `MovingFrame.coeffDx`, `MovingFrame.coeffDy`, reconstruction
   `MovingFrame.planeOneForm_coeffDx_coeffDy`, `C^r` regularity equivalence
   `MovingFrame.contDiffOn_planeOneForm_iff`, wedge determinant formula
   `MovingFrame.wedge_eq_smul_realPlaneDx_wedge_realPlaneDy`, nonvanishing and linear-independence
   criteria, and exterior derivative `MovingFrame.extDeriv_planeOneForm_of_differentiableAt`.
2. **Intrinsic Cartan equations, Levi-Civita uniqueness, and `𝔰𝔩(2, ℝ)` zero curvature**:
   `MovingFrame.IsCoframeOn`, `MovingFrame.IsIntrinsicSurfaceTriadOn`, `MovingFrame.leviCivitaForm`,
   uniqueness of connection and curvature (`MovingFrame.IsIntrinsicSurfaceTriadOn.conn_unique`,
   `MovingFrame.IsIntrinsicSurfaceTriadOn.curvature_unique`),
   `MovingFrame.IsPseudosphericalTriadOn`, `MovingFrame.pseudosphericalConnMatrix`, and
   `MovingFrame.isPseudosphericalTriadOn_iff_zero_curvature`.
3. **Extrinsic Cartan structure equations, fundamental forms, and `ParametricSurface` bridges**:
   `MovingFrame.IsSurfaceFrameFormsOn`, `MovingFrame.coframeFirstFundForm`,
   `MovingFrame.coframeFirstFundFormMat`, `MovingFrame.coframeSecondFundForm`,
   `MovingFrame.coframeSecondFundFormMat`, positive-definiteness and symmetry equivalences, and
   exact bridges to `ParametricSurface.firstFundForm`, `ParametricSurface.secondFundFormMat`, and
   `ParametricSurface.gaussCurvature`.

## Main declarations

- `MovingFrame.planeOneForm`, `MovingFrame.coeffDx`, `MovingFrame.coeffDy`,
  `MovingFrame.planeOneForm_coeffDx_coeffDy`, `MovingFrame.contDiffOn_planeOneForm_iff`.
- `MovingFrame.wedge_eq_smul_realPlaneDx_wedge_realPlaneDy`, `MovingFrame.wedge_comm_one_one`,
  `MovingFrame.wedge_ne_zero_iff_det_ne_zero`,
  `MovingFrame.wedge_ne_zero_iff_linearIndependent`.
- `MovingFrame.extDeriv_planeOneForm_of_differentiableAt`,
  `MovingFrame.extDeriv_planeOneForm_of_contDiffOn`,
  `MovingFrame.extDeriv_eq_smul_realPlaneDx_wedge_realPlaneDy`.
- `MovingFrame.IsCoframeOn`, `MovingFrame.IsIntrinsicSurfaceTriadOn`, `MovingFrame.leviCivitaForm`,
  `MovingFrame.leviCivitaForm_unique_at`, `MovingFrame.IsIntrinsicSurfaceTriadOn.conn_unique`,
  `MovingFrame.IsIntrinsicSurfaceTriadOn.curvature_unique`.
- `MovingFrame.IsPseudosphericalTriadOn`, `MovingFrame.pseudosphericalConnMatrix`,
  `MovingFrame.trace_pseudosphericalConnMatrix_eq_zero`,
  `MovingFrame.isPseudosphericalTriadOn_iff_zero_curvature`.
- `MovingFrame.IsSurfaceFrameFormsOn`, `MovingFrame.coframeFirstFundForm`,
  `MovingFrame.coframeFirstFundFormMat`, `MovingFrame.coframeSecondFundForm`,
  `MovingFrame.coframeSecondFundFormMat`, `MovingFrame.coframeFirstFundForm_pos_iff_wedge_ne_zero`,
  `MovingFrame.coframeFirstFundFormMat_posDef_iff`,
  `MovingFrame.coframeSecondFundFormBilin_symm_iff`,
  `MovingFrame.coframeSecondFundFormMat_isSymm_iff`,
  `MovingFrame.coframeFirstFundFormMat_eq_firstFundForm`,
  `MovingFrame.coframeSecondFundFormMat_eq_secondFundFormMat_of_pos`,
  `MovingFrame.gaussCurvature_eq_of_adaptedFrame`.

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *Existence and uniqueness of periodic pseudospherical
  surfaces emanating from Cauchy problems*, arXiv:2309.06291 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open ContinuousAlternatingMap Function Matrix Set WithLp
open scoped Matrix RealInnerProductSpace Topology

noncomputable section

namespace MovingFrame

local notation "Ω¹" => (ℝ × ℝ) → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ
local notation "Λ¹" => (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ
local notation "Λ²" => (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ

/-! ### Planar one-forms, coordinate extraction, and reconstruction -/

section PlanarForms

/-- The planar differential one-form `P dx + Q dt` on `ℝ × ℝ` built from scalar coefficient
functions `P, Q : ℝ × ℝ → ℝ` and `Prod.realPlaneDx`, `Prod.realPlaneDy`. -/
def planeOneForm (P Q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Λ¹ :=
  P p • Prod.realPlaneDx p + Q p • Prod.realPlaneDy p

/-- Defining formula for `MovingFrame.planeOneForm`. -/
theorem planeOneForm_def (P Q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    planeOneForm P Q p = P p • Prod.realPlaneDx p + Q p • Prod.realPlaneDy p := by rfl

/-- Pointwise evaluation of `MovingFrame.planeOneForm`. -/
@[simp, grind =]
theorem planeOneForm_apply (P Q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (v : Fin 1 → ℝ × ℝ) :
    planeOneForm P Q p v = P p * (v 0).1 + Q p * (v 0).2 := by simp [planeOneForm_def]

/-- The first (`dx`) coordinate coefficient `ω_p(1, 0)` of a planar differential one-form `ω`. -/
def coeffDx (ω : Ω¹) (p : ℝ × ℝ) : ℝ := ω p (fun _ ↦ (1, 0))

/-- Defining formula for `MovingFrame.coeffDx`. -/
theorem coeffDx_def (ω : Ω¹) (p : ℝ × ℝ) : coeffDx ω p = ω p (fun _ ↦ (1, 0)) := by rfl

/-- The second (`dt` / `dy`) coordinate coefficient `ω_p(0, 1)` of a planar differential
one-form `ω`. -/
def coeffDy (ω : Ω¹) (p : ℝ × ℝ) : ℝ := ω p (fun _ ↦ (0, 1))

/-- Defining formula for `MovingFrame.coeffDy`. -/
theorem coeffDy_def (ω : Ω¹) (p : ℝ × ℝ) : coeffDy ω p = ω p (fun _ ↦ (0, 1)) := by rfl

@[simp, grind =]
theorem coeffDx_planeOneForm (P Q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    coeffDx (planeOneForm P Q) p = P p := by simp [coeffDx_def]

@[simp, grind =]
theorem coeffDy_planeOneForm (P Q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    coeffDy (planeOneForm P Q) p = Q p := by simp [coeffDy_def]

@[simp] theorem coeffDx_realPlaneDx (p : ℝ × ℝ) : coeffDx Prod.realPlaneDx p = 1 := by
  simp [coeffDx_def]

@[simp] theorem coeffDy_realPlaneDx (p : ℝ × ℝ) : coeffDy Prod.realPlaneDx p = 0 := by
  simp [coeffDy_def]

@[simp] theorem coeffDx_realPlaneDy (p : ℝ × ℝ) : coeffDx Prod.realPlaneDy p = 0 := by
  simp [coeffDx_def]

@[simp] theorem coeffDy_realPlaneDy (p : ℝ × ℝ) : coeffDy Prod.realPlaneDy p = 1 := by
  simp [coeffDy_def]

@[simp] theorem coeffDx_zero (p : ℝ × ℝ) : coeffDx (0 : Ω¹) p = 0 := by simp [coeffDx_def]

@[simp] theorem coeffDy_zero (p : ℝ × ℝ) : coeffDy (0 : Ω¹) p = 0 := by simp [coeffDy_def]

@[simp] theorem coeffDx_add (ω₁ ω₂ : Ω¹) (p : ℝ × ℝ) :
    coeffDx (ω₁ + ω₂) p = coeffDx ω₁ p + coeffDx ω₂ p := by simp [coeffDx_def]

@[simp] theorem coeffDy_add (ω₁ ω₂ : Ω¹) (p : ℝ × ℝ) :
    coeffDy (ω₁ + ω₂) p = coeffDy ω₁ p + coeffDy ω₂ p := by simp [coeffDy_def]

@[simp] theorem coeffDx_neg (ω : Ω¹) (p : ℝ × ℝ) : coeffDx (-ω) p = -coeffDx ω p := by
  simp [coeffDx_def]

@[simp] theorem coeffDy_neg (ω : Ω¹) (p : ℝ × ℝ) : coeffDy (-ω) p = -coeffDy ω p := by
  simp [coeffDy_def]

@[simp] theorem coeffDx_sub (ω₁ ω₂ : Ω¹) (p : ℝ × ℝ) :
    coeffDx (ω₁ - ω₂) p = coeffDx ω₁ p - coeffDx ω₂ p := by simp [coeffDx_def]

@[simp] theorem coeffDy_sub (ω₁ ω₂ : Ω¹) (p : ℝ × ℝ) :
    coeffDy (ω₁ - ω₂) p = coeffDy ω₁ p - coeffDy ω₂ p := by simp [coeffDy_def]

@[simp] theorem coeffDx_smul (f : ℝ × ℝ → ℝ) (ω : Ω¹) (p : ℝ × ℝ) :
    coeffDx (f • ω) p = f p * coeffDx ω p := by simp [coeffDx_def]

@[simp] theorem coeffDy_smul (f : ℝ × ℝ → ℝ) (ω : Ω¹) (p : ℝ × ℝ) :
    coeffDy (f • ω) p = f p * coeffDy ω p := by simp [coeffDy_def]

@[simp] theorem coeffDx_const_smul (c : ℝ) (ω : Ω¹) (p : ℝ × ℝ) :
    coeffDx (c • ω) p = c * coeffDx ω p := by simp [coeffDx_def]

@[simp] theorem coeffDy_const_smul (c : ℝ) (ω : Ω¹) (p : ℝ × ℝ) :
    coeffDy (c • ω) p = c * coeffDy ω p := by simp [coeffDy_def]

/-- Every planar covector evaluates as a linear combination of its values on `(1, 0)` and
`(0, 1)`. -/
theorem covector_apply_eq (α : Λ¹) (v : Fin 1 → ℝ × ℝ) :
    α v = α (fun _ ↦ (1, 0)) * (v 0).1 + α (fun _ ↦ (0, 1)) * (v 0).2 := by
  let L : (ℝ × ℝ) →L[ℝ] ℝ := (ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)).symm α
  have hv : v = fun _ ↦ v 0 := by funext i; fin_cases i; rfl
  have hdecomp : v 0 = (v 0).1 • ((1, 0) : ℝ × ℝ) + (v 0).2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have hL : ∀ u : ℝ × ℝ, α (fun _ ↦ u) = L u := fun u ↦ by simp [L]
  rw [hv, hL, hdecomp, map_add, map_smul, map_smul, ← hL, ← hL]
  simp [mul_comm]

/-- Pointwise coordinate expansion of any planar one-form `ω` in terms of `coeffDx` and
`coeffDy`. -/
theorem apply_eq_coeffDx_mul_add_coeffDy_mul (ω : Ω¹) (p : ℝ × ℝ) (v : Fin 1 → ℝ × ℝ) :
    ω p v = coeffDx ω p * (v 0).1 + coeffDy ω p * (v 0).2 := by
  rw [coeffDx_def, coeffDy_def, covector_apply_eq]

/-- **Coordinate reconstruction for planar one-forms.** Every planar differential one-form `ω`
equals `planeOneForm (coeffDx ω) (coeffDy ω)`. -/
@[simp]
theorem planeOneForm_coeffDx_coeffDy (ω : Ω¹) : planeOneForm (coeffDx ω) (coeffDy ω) = ω := by
  funext p; ext v; rw [planeOneForm_apply, apply_eq_coeffDx_mul_add_coeffDy_mul]

/-- Two planar one-forms agree at `p` if and only if their `dx` and `dt` coefficients agree at
`p`. -/
theorem planeOneForm_eq_iff {ω₁ ω₂ : Ω¹} {p : ℝ × ℝ} :
    ω₁ p = ω₂ p ↔ coeffDx ω₁ p = coeffDx ω₂ p ∧ coeffDy ω₁ p = coeffDy ω₂ p := by
  refine ⟨fun h ↦ ⟨by simp [coeffDx_def, h], by simp [coeffDy_def, h]⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  ext v
  rw [apply_eq_coeffDx_mul_add_coeffDy_mul, apply_eq_coeffDx_mul_add_coeffDy_mul, hx, hy]

end PlanarForms

/-! ### Wedge product of planar one-forms, basis two-form, and linear independence -/

section PlanarWedge

/-- Skew-symmetry of `ContinuousAlternatingMap.wedge` on real one-forms: `φ ∧ ψ = -(ψ ∧ φ)`. -/
theorem wedge_comm_one_one {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ ψ : E [⋀^Fin 1]→L[ℝ] ℝ) : φ.wedge ψ = -(ψ.wedge φ) := by
  ext v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv, _root_.neg_apply, wedge_apply_one_one, wedge_apply_one_one]
  ring

@[simp] theorem wedge_neg_left {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {k l : ℕ} (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ) :
    (-φ).wedge ψ = -(φ.wedge ψ) := by simpa using wedge_smul_left (-1 : ℝ) φ ψ

@[simp] theorem wedge_neg_right {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {k l : ℕ} (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ) :
    φ.wedge (-ψ) = -(φ.wedge ψ) := by simpa using wedge_smul_right (-1 : ℝ) φ ψ

theorem wedge_sub_left {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {k l : ℕ} (φ₁ φ₂ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ) :
    (φ₁ - φ₂).wedge ψ = φ₁.wedge ψ - φ₂.wedge ψ := by
  rw [sub_eq_add_neg, wedge_add_left, wedge_neg_left, ← sub_eq_add_neg]

theorem wedge_sub_right {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {k l : ℕ} (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ₁ ψ₂ : E [⋀^Fin l]→L[ℝ] ℝ) :
    φ.wedge (ψ₁ - ψ₂) = φ.wedge ψ₁ - φ.wedge ψ₂ := by
  rw [sub_eq_add_neg, wedge_add_right, wedge_neg_right, ← sub_eq_add_neg]

private theorem wedge_realPlaneDx_realPlaneDy_apply (p v w : ℝ × ℝ) :
    ((Prod.realPlaneDx p).wedge (Prod.realPlaneDy p)) ![v, w] = v.1 * w.2 - w.1 * v.2 := by
  simp [wedge_apply_one_one]

/-- Evaluation of the standard planar area two-form `dx ∧ dt` on `((1, 0), (0, 1))` equals `1`. -/
theorem wedge_realPlaneDx_realPlaneDy_std (p : ℝ × ℝ) :
    ((Prod.realPlaneDx p).wedge (Prod.realPlaneDy p)) ![(1, 0), (0, 1)] = 1 := by simp

/-- The standard planar area two-form `dx ∧ dt` is nowhere zero. -/
theorem wedge_realPlaneDx_realPlaneDy_ne_zero (p : ℝ × ℝ) :
    (Prod.realPlaneDx p).wedge (Prod.realPlaneDy p) ≠ 0 := by
  intro h
  have h1 := congrArg (fun η : Λ² ↦ η ![(1, 0), (0, 1)]) h
  simp at h1

/-- Every planar two-form `η : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ` equals its evaluation on
`((1, 0), (0, 1))` times `dx ∧ dt`. -/
theorem planeTwoForm_eq_smul_wedge_dx_dy (η : Λ²) (p : ℝ × ℝ) :
    η = (η ![(1, 0), (0, 1)]) • ((Prod.realPlaneDx p).wedge (Prod.realPlaneDy p)) := by
  ext v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv, _root_.smul_apply, wedge_realPlaneDx_realPlaneDy_apply]
  have h0 : v 0 = (v 0).1 • ((1, 0) : ℝ × ℝ) + (v 0).2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  have h1 : v 1 = (v 1).1 • ((1, 0) : ℝ × ℝ) + (v 1).2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  have h_alt (u : ℝ × ℝ) : η ![u, u] = 0 :=
    η.map_eq_zero_of_eq _ (by simp) (by decide : (0 : Fin 2) ≠ 1)
  have h_swap : η ![(0, 1), (1, 0)] = -η ![(1, 0), (0, 1)] := by
    have hs := η.map_swap ![(1, 0), (0, 1)] (by decide : (0 : Fin 2) ≠ 1)
    have hsw : ![(1, 0), (0, 1)] ∘ Equiv.swap (0 : Fin 2) 1 = ![(0, 1), (1, 0)] := by
      funext i; fin_cases i <;> rfl
    simpa [hsw] using hs
  have h_lin0 (a b : ℝ) (w : ℝ × ℝ) :
      η ![a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ), w] =
        a * η ![(1, 0), w] + b * η ![(0, 1), w] := by
    have hu : ![a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ), w] =
        Function.update ![(0, 0), w] 0 (a • (1, 0) + b • (0, 1)) := by funext i; fin_cases i <;> rfl
    have hu1 : ![(1, 0), w] = Function.update ![(0, 0), w] 0 (1, 0) := by
      funext i; fin_cases i <;> rfl
    have hu2 : ![(0, 1), w] = Function.update ![(0, 0), w] 0 (0, 1) := by
      funext i; fin_cases i <;> rfl
    rw [hu, η.map_update_add, η.map_update_smul, η.map_update_smul, ← hu1, ← hu2]; simp
  have h_lin1 (u : ℝ × ℝ) (a b : ℝ) :
      η ![u, a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ)] =
        a * η ![u, (1, 0)] + b * η ![u, (0, 1)] := by
    have hu : ![u, a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ)] =
        Function.update ![u, (0, 0)] 1 (a • (1, 0) + b • (0, 1)) := by funext i; fin_cases i <;> rfl
    have hu1 : ![u, (1, 0)] = Function.update ![u, (0, 0)] 1 (1, 0) := by
      funext i; fin_cases i <;> rfl
    have hu2 : ![u, (0, 1)] = Function.update ![u, (0, 0)] 1 (0, 1) := by
      funext i; fin_cases i <;> rfl
    rw [hu, η.map_update_add, η.map_update_smul, η.map_update_smul, ← hu1, ← hu2]; simp
  conv_lhs => rw [h0, h1]
  rw [h_lin0, h_lin1, h_lin1, h_alt, h_alt, h_swap]
  ring

/-- Two planar two-forms are equal if and only if they agree on `((1, 0), (0, 1))`. -/
theorem planeTwoForm_ext_iff {η₁ η₂ : Λ²} :
    η₁ = η₂ ↔ η₁ ![(1, 0), (0, 1)] = η₂ ![(1, 0), (0, 1)] := by
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  rw [planeTwoForm_eq_smul_wedge_dx_dy η₁ (0, 0), planeTwoForm_eq_smul_wedge_dx_dy η₂ (0, 0), h]

/-- A scalar multiple of `dx ∧ dt` vanishes if and only if the scalar vanishes. -/
theorem smul_wedge_realPlaneDx_realPlaneDy_eq_zero_iff (c : ℝ) (p : ℝ × ℝ) :
    c • ((Prod.realPlaneDx p).wedge (Prod.realPlaneDy p)) = 0 ↔ c = 0 :=
  smul_eq_zero_iff_left (wedge_realPlaneDx_realPlaneDy_ne_zero p)

/-- **Planar wedge determinant formula.** For any two planar one-forms `ω₁, ω₂`, their wedge
product at `p` equals `(coeffDx ω₁ p * coeffDy ω₂ p - coeffDy ω₁ p * coeffDx ω₂ p) • (dx ∧ dt)`. -/
theorem wedge_eq_smul_realPlaneDx_wedge_realPlaneDy (ω₁ ω₂ : Ω¹) (p : ℝ × ℝ) :
    (ω₁ p).wedge (ω₂ p) =
      (coeffDx ω₁ p * coeffDy ω₂ p - coeffDy ω₁ p * coeffDx ω₂ p) •
        ((Prod.realPlaneDx p).wedge (Prod.realPlaneDy p)) := by
  rw [planeTwoForm_ext_iff, _root_.smul_apply,
    wedge_realPlaneDx_realPlaneDy_std, smul_eq_mul, mul_one, wedge_apply_one_one]
  have h10 : (![(1, 0)] : Fin 1 → ℝ × ℝ) = fun _ ↦ (1, 0) := by funext i; fin_cases i; rfl
  have h01 : (![(0, 1)] : Fin 1 → ℝ × ℝ) = fun _ ↦ (0, 1) := by funext i; fin_cases i; rfl
  rw [h10, h01, ← coeffDx_def, ← coeffDy_def, ← coeffDy_def, ← coeffDx_def]

/-- Evaluation of `(ω₁ p).wedge (ω₂ p)` on `((1, 0), (0, 1))` equals the `2 × 2` coefficient
determinant. -/
theorem wedge_apply_std_basis (ω₁ ω₂ : Ω¹) (p : ℝ × ℝ) :
    ((ω₁ p).wedge (ω₂ p)) ![(1, 0), (0, 1)] =
      coeffDx ω₁ p * coeffDy ω₂ p - coeffDy ω₁ p * coeffDx ω₂ p := by
  rw [wedge_eq_smul_realPlaneDx_wedge_realPlaneDy, _root_.smul_apply,
    wedge_realPlaneDx_realPlaneDy_std, smul_eq_mul, mul_one]

/-- Nonvanishing of `(ω₁ p).wedge (ω₂ p)` is equivalent to nonvanishing of the `2 × 2` coefficient
determinant `coeffDx ω₁ p * coeffDy ω₂ p - coeffDy ω₁ p * coeffDx ω₂ p`. -/
theorem wedge_ne_zero_iff_det_ne_zero (ω₁ ω₂ : Ω¹) (p : ℝ × ℝ) :
    (ω₁ p).wedge (ω₂ p) ≠ 0 ↔
      coeffDx ω₁ p * coeffDy ω₂ p - coeffDy ω₁ p * coeffDx ω₂ p ≠ 0 := by
  rw [wedge_eq_smul_realPlaneDx_wedge_realPlaneDy, ne_eq,
    smul_wedge_realPlaneDx_realPlaneDy_eq_zero_iff]

/-- Linear independence of `![ω₁ p, ω₂ p]` over `ℝ` is equivalent to nonvanishing of the `2 × 2`
coefficient determinant. -/
theorem linearIndependent_iff_det_ne_zero (ω₁ ω₂ : Ω¹) (p : ℝ × ℝ) :
    LinearIndependent ℝ ![ω₁ p, ω₂ p] ↔
      coeffDx ω₁ p * coeffDy ω₂ p - coeffDy ω₁ p * coeffDx ω₂ p ≠ 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli hdet
    set a : ℝ := coeffDx ω₁ p; set b : ℝ := coeffDy ω₁ p
    set c : ℝ := coeffDx ω₂ p; set d : ℝ := coeffDy ω₂ p
    by_cases hc : c ≠ 0
    · have hrel : ∑ i : Fin 2, (![-c, a] i) • (![ω₁ p, ω₂ p] i) = 0 := by
        rw [Fin.sum_univ_two]; ext v
        change (-c) * (ω₁ p v) + a * (ω₂ p v) = 0
        rw [apply_eq_coeffDx_mul_add_coeffDy_mul, apply_eq_coeffDx_mul_add_coeffDy_mul]
        linear_combination (v 0).2 * hdet
      exact hc (neg_eq_zero.mp (hli ![-c, a] hrel 0))
    · push Not at hc
      by_cases hd : d ≠ 0
      · have hrel : ∑ i : Fin 2, (![-d, b] i) • (![ω₁ p, ω₂ p] i) = 0 := by
          rw [Fin.sum_univ_two]; ext v
          change (-d) * (ω₁ p v) + b * (ω₂ p v) = 0
          rw [apply_eq_coeffDx_mul_add_coeffDy_mul, apply_eq_coeffDx_mul_add_coeffDy_mul]
          linear_combination -(v 0).1 * hdet
        exact hd (neg_eq_zero.mp (hli ![-d, b] hrel 0))
      · push Not at hd
        have hω₂ : ω₂ p = 0 := by
          ext v
          simp [apply_eq_coeffDx_mul_add_coeffDy_mul, show coeffDx ω₂ p = 0 from hc,
            show coeffDy ω₂ p = 0 from hd]
        exact one_ne_zero (hli ![0, 1] (by simp [Fin.sum_univ_two, hω₂]) 1)
  · intro hdet g hg i
    have hg' : g 0 • ω₁ p + g 1 • ω₂ p = 0 := by simpa [Fin.sum_univ_two] using hg
    have hx : g 0 * coeffDx ω₁ p + g 1 * coeffDx ω₂ p = 0 := by
      simpa [coeffDx_def] using congrArg (fun α : Λ¹ ↦ α (fun _ ↦ (1, 0))) hg'
    have hy : g 0 * coeffDy ω₁ p + g 1 * coeffDy ω₂ p = 0 := by
      simpa [coeffDy_def] using congrArg (fun α : Λ¹ ↦ α (fun _ ↦ (0, 1))) hg'
    have hg0 : (coeffDx ω₁ p * coeffDy ω₂ p - coeffDy ω₁ p * coeffDx ω₂ p) * g 0 = 0 := by
      linear_combination coeffDy ω₂ p * hx - coeffDx ω₂ p * hy
    have hg1 : (coeffDx ω₁ p * coeffDy ω₂ p - coeffDy ω₁ p * coeffDx ω₂ p) * g 1 = 0 := by
      linear_combination -coeffDy ω₁ p * hx + coeffDx ω₁ p * hy
    fin_cases i
    · exact (mul_eq_zero.mp hg0).resolve_left hdet
    · exact (mul_eq_zero.mp hg1).resolve_left hdet

/-- Nonvanishing of `(ω₁ p).wedge (ω₂ p)` is equivalent to linear independence of
`![ω₁ p, ω₂ p]` over `ℝ`. -/
theorem wedge_ne_zero_iff_linearIndependent (ω₁ ω₂ : Ω¹) (p : ℝ × ℝ) :
    (ω₁ p).wedge (ω₂ p) ≠ 0 ↔ LinearIndependent ℝ ![ω₁ p, ω₂ p] :=
  (wedge_ne_zero_iff_det_ne_zero ω₁ ω₂ p).trans (linearIndependent_iff_det_ne_zero ω₁ ω₂ p).symm

/-- **Cramer's rule for planar covectors.** When `(ω₁ p).wedge (ω₂ p) ≠ 0`, every planar covector
`α` expands uniquely in the basis `(ω₁ p, ω₂ p)` via wedge ratios on `((1, 0), (0, 1))`. -/
theorem covector_eq_cramer_of_wedge_ne_zero {ω₁ ω₂ : Ω¹} {p : ℝ × ℝ}
    (hω : (ω₁ p).wedge (ω₂ p) ≠ 0) (α : Λ¹) :
    α = ((α.wedge (ω₂ p)) ![(1, 0), (0, 1)] / (((ω₁ p).wedge (ω₂ p)) ![(1, 0), (0, 1)])) •
          ω₁ p +
        ((((ω₁ p).wedge α) ![(1, 0), (0, 1)]) / (((ω₁ p).wedge (ω₂ p)) ![(1, 0), (0, 1)])) •
          ω₂ p := by
  have hdet : coeffDx ω₁ p * coeffDy ω₂ p - coeffDy ω₁ p * coeffDx ω₂ p ≠ 0 :=
    (wedge_ne_zero_iff_det_ne_zero ω₁ ω₂ p).mp hω
  set Δ : ℝ := coeffDx ω₁ p * coeffDy ω₂ p - coeffDy ω₁ p * coeffDx ω₂ p
  have hΔ_eq : Δ = coeffDx ω₁ p * coeffDy ω₂ p - coeffDy ω₁ p * coeffDx ω₂ p := rfl
  have h10 : (![(1, 0)] : Fin 1 → ℝ × ℝ) = fun _ ↦ (1, 0) := by funext i; fin_cases i; rfl
  have h01 : (![(0, 1)] : Fin 1 → ℝ × ℝ) = fun _ ↦ (0, 1) := by funext i; fin_cases i; rfl
  ext v
  rw [covector_apply_eq α v, _root_.add_apply,
    _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
    smul_eq_mul, apply_eq_coeffDx_mul_add_coeffDy_mul, apply_eq_coeffDx_mul_add_coeffDy_mul,
    wedge_apply_std_basis, ← hΔ_eq, wedge_apply_one_one, wedge_apply_one_one, h10, h01,
    ← coeffDx_def, ← coeffDy_def, ← coeffDx_def, ← coeffDy_def]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet, hΔ_eq]
  ring

end PlanarWedge

/-! ### Smoothness and planar exterior derivative formula -/

section PlanarRegularityAndExtDeriv

/-- Differentiability of a planar one-form `ω` at `p` is equivalent to differentiability of both
coordinate coefficients `coeffDx ω` and `coeffDy ω` at `p`. -/
theorem differentiableAt_planeOneForm_iff {ω : Ω¹} {p : ℝ × ℝ} :
    DifferentiableAt ℝ ω p ↔
      DifferentiableAt ℝ (coeffDx ω) p ∧ DifferentiableAt ℝ (coeffDy ω) p := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  · exact (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ (fun _ ↦ (1, 0))).differentiableAt.comp p h
  · exact (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ (fun _ ↦ (0, 1))).differentiableAt.comp p h
  · rw [← planeOneForm_coeffDx_coeffDy ω]
    have hdx : DifferentiableAt ℝ Prod.realPlaneDx p :=
      (Prod.contDiff_realPlaneDx (n := 1)).contDiffAt.differentiableAt one_ne_zero
    have hdy : DifferentiableAt ℝ Prod.realPlaneDy p :=
      (Prod.contDiff_realPlaneDy (n := 1)).contDiffAt.differentiableAt one_ne_zero
    exact (hx.smul hdx).add (hy.smul hdy)

/-- `C^r` regularity of a planar one-form `ω` at `p` is equivalent to `C^r` regularity of both
coordinate coefficients `coeffDx ω` and `coeffDy ω` at `p`. -/
theorem contDiffAt_planeOneForm_iff {r : WithTop ℕ∞} {ω : Ω¹} {p : ℝ × ℝ} :
    ContDiffAt ℝ r ω p ↔ ContDiffAt ℝ r (coeffDx ω) p ∧ ContDiffAt ℝ r (coeffDy ω) p := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  · exact (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ
      (fun _ ↦ (1, 0))).contDiff.contDiffAt.comp p h
  · exact (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ
      (fun _ ↦ (0, 1))).contDiff.contDiffAt.comp p h
  · rw [← planeOneForm_coeffDx_coeffDy ω]
    exact (hx.smul Prod.contDiff_realPlaneDx.contDiffAt).add
      (hy.smul Prod.contDiff_realPlaneDy.contDiffAt)

/-- `C^r` regularity of a planar one-form `ω` on a set `U ⊆ ℝ × ℝ` is equivalent to `C^r`
regularity of both coordinate coefficients `coeffDx ω` and `coeffDy ω` on `U`. -/
theorem contDiffOn_planeOneForm_iff {r : WithTop ℕ∞} {ω : Ω¹} {U : Set (ℝ × ℝ)} :
    ContDiffOn ℝ r ω U ↔ ContDiffOn ℝ r (coeffDx ω) U ∧ ContDiffOn ℝ r (coeffDy ω) U := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  · exact (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ (fun _ ↦ (1, 0))).contDiff.comp_contDiffOn h
  · exact (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ (fun _ ↦ (0, 1))).contDiff.comp_contDiffOn h
  · rw [← planeOneForm_coeffDx_coeffDy ω]
    exact (hx.smul Prod.contDiff_realPlaneDx.contDiffOn).add
      (hy.smul Prod.contDiff_realPlaneDy.contDiffOn)

/-- Global `C^r` regularity of a planar one-form `ω` is equivalent to global `C^r` regularity of
both coordinate coefficients `coeffDx ω` and `coeffDy ω`. -/
theorem contDiff_planeOneForm_iff {r : WithTop ℕ∞} {ω : Ω¹} :
    ContDiff ℝ r ω ↔ ContDiff ℝ r (coeffDx ω) ∧ ContDiff ℝ r (coeffDy ω) := by
  simp only [← contDiffOn_univ, contDiffOn_planeOneForm_iff]

/-- **Planar exterior derivative formula** for a differentiable one-form `ω`:
`extDeriv ω p = (∂_x (coeffDy ω)(p) - ∂_t (coeffDx ω)(p)) • (dx ∧ dt)`. -/
theorem extDeriv_eq_smul_realPlaneDx_wedge_realPlaneDy {ω : Ω¹} {p : ℝ × ℝ}
    (hω : DifferentiableAt ℝ ω p) :
    extDeriv ω p =
      (deriv (fun x ↦ coeffDy ω (x, p.2)) p.1 - deriv (fun y ↦ coeffDx ω (p.1, y)) p.2) •
        ((Prod.realPlaneDx p).wedge (Prod.realPlaneDy p)) := by
  obtain ⟨hP, hQ⟩ := differentiableAt_planeOneForm_iff.mp hω
  rw [planeTwoForm_ext_iff, _root_.smul_apply,
    wedge_realPlaneDx_realPlaneDy_std, smul_eq_mul, mul_one,
    TauCeti.extDeriv_apply_pair_of_differentiableAt hω (1, 0) (0, 1)]
  change fderiv ℝ (coeffDy ω) p (1, 0) - fderiv ℝ (coeffDx ω) p (0, 1) = _
  rw [TauCeti.fderiv_apply_mk_one_zero hQ,
    (TauCeti.hasDerivAt_slice_right (a := p.1) (t := p.2) hP).deriv.symm]

/-- **Planar exterior derivative formula** for `planeOneForm P Q` when `P` and `Q` are
differentiable at `p`: `d(P dx + Q dt)_p = (∂_x Q(p) - ∂_t P(p)) • (dx ∧ dt)_p`. -/
theorem extDeriv_planeOneForm_of_differentiableAt {P Q : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hP : DifferentiableAt ℝ P p) (hQ : DifferentiableAt ℝ Q p) :
    extDeriv (planeOneForm P Q) p =
      (deriv (fun x ↦ Q (x, p.2)) p.1 - deriv (fun y ↦ P (p.1, y)) p.2) •
        ((Prod.realPlaneDx p).wedge (Prod.realPlaneDy p)) := by
  have hx : coeffDx (planeOneForm P Q) = P := funext (coeffDx_planeOneForm P Q)
  have hy : coeffDy (planeOneForm P Q) = Q := funext (coeffDy_planeOneForm P Q)
  have hω : DifferentiableAt ℝ (planeOneForm P Q) p := by
    rw [differentiableAt_planeOneForm_iff, hx, hy]; exact ⟨hP, hQ⟩
  simpa [hx, hy] using extDeriv_eq_smul_realPlaneDx_wedge_realPlaneDy hω

/-- **Planar exterior derivative formula on open sets** for a `C¹` planar one-form
`planeOneForm P Q`. -/
theorem extDeriv_planeOneForm_of_contDiffOn {P Q : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hω : ContDiffOn ℝ 1 (planeOneForm P Q) U) {p : ℝ × ℝ} (hp : p ∈ U) :
    extDeriv (planeOneForm P Q) p =
      (deriv (fun x ↦ Q (x, p.2)) p.1 - deriv (fun y ↦ P (p.1, y)) p.2) •
        ((Prod.realPlaneDx p).wedge (Prod.realPlaneDy p)) := by
  have hdiff : DifferentiableAt ℝ (planeOneForm P Q) p :=
    (hω.differentiableOn one_ne_zero p hp).differentiableAt (hU.mem_nhds hp)
  simpa using extDeriv_eq_smul_realPlaneDx_wedge_realPlaneDy hdiff

end PlanarRegularityAndExtDeriv

/-! ### Intrinsic and extrinsic Cartan structure equations and `𝔰𝔩(2, ℝ)` zero curvature -/

section CartanStructureEquations

/-- A pair `(ω₁, ω₂)` of planar one-forms is a **coframe** on `U ⊆ ℝ × ℝ` if `(ω₁ ∧ ω₂)_p ≠ 0`
at every point `p ∈ U`. -/
def IsCoframeOn (U : Set (ℝ × ℝ)) (ω₁ ω₂ : Ω¹) : Prop :=
  ∀ p ∈ U, (ω₁ p).wedge (ω₂ p) ≠ 0

theorem isCoframeOn_def (U : Set (ℝ × ℝ)) (ω₁ ω₂ : Ω¹) :
    IsCoframeOn U ω₁ ω₂ ↔ ∀ p ∈ U, (ω₁ p).wedge (ω₂ p) ≠ 0 := by rfl

@[simp, grind =]
theorem isCoframeOn_iff {U : Set (ℝ × ℝ)} {ω₁ ω₂ : Ω¹} :
    IsCoframeOn U ω₁ ω₂ ↔ ∀ p ∈ U, (ω₁ p).wedge (ω₂ p) ≠ 0 := by rfl

/-- Intrinsic Cartan surface structure equations on `U ⊆ ℝ × ℝ`:
`dω₁ = ω₃ ∧ ω₂`, `dω₂ = ω₁ ∧ ω₃`, and the intrinsic Gauss equation `dω₃ = -K • (ω₁ ∧ ω₂)`. -/
def IsIntrinsicSurfaceTriadOn (U : Set (ℝ × ℝ)) (ω₁ ω₂ ω₃ : Ω¹) (K : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ U,
    extDeriv ω₁ p = (ω₃ p).wedge (ω₂ p) ∧
    extDeriv ω₂ p = (ω₁ p).wedge (ω₃ p) ∧
    extDeriv ω₃ p = -(K p) • ((ω₁ p).wedge (ω₂ p))

theorem isIntrinsicSurfaceTriadOn_def (U : Set (ℝ × ℝ)) (ω₁ ω₂ ω₃ : Ω¹) (K : ℝ × ℝ → ℝ) :
    IsIntrinsicSurfaceTriadOn U ω₁ ω₂ ω₃ K ↔
      ∀ p ∈ U,
        extDeriv ω₁ p = (ω₃ p).wedge (ω₂ p) ∧
        extDeriv ω₂ p = (ω₁ p).wedge (ω₃ p) ∧
        extDeriv ω₃ p = -(K p) • ((ω₁ p).wedge (ω₂ p)) := by rfl

@[simp, grind =]
theorem isIntrinsicSurfaceTriadOn_iff {U : Set (ℝ × ℝ)} {ω₁ ω₂ ω₃ : Ω¹} {K : ℝ × ℝ → ℝ} :
    IsIntrinsicSurfaceTriadOn U ω₁ ω₂ ω₃ K ↔
      ∀ p ∈ U,
        extDeriv ω₁ p = (ω₃ p).wedge (ω₂ p) ∧
        extDeriv ω₂ p = (ω₁ p).wedge (ω₃ p) ∧
        extDeriv ω₃ p = -(K p) • ((ω₁ p).wedge (ω₂ p)) := by rfl

/-- The explicit **Levi-Civita connection one-form** determined by a planar coframe `(ω₁, ω₂)`:
`ω^{\mathrm{LC}}_p = (dω₁(e_x, e_t) / (ω₁ ∧ ω₂)(e_x, e_t)) • ω₁_p +
(dω₂(e_x, e_t) / (ω₁ ∧ ω₂)(e_x, e_t)) • ω₂_p`. When `(ω₁ p).wedge (ω₂ p) = 0`, division by `0`
yields `0`. -/
def leviCivitaForm (ω₁ ω₂ : Ω¹) (p : ℝ × ℝ) : Λ¹ :=
  ((extDeriv ω₁ p ![(1, 0), (0, 1)]) / (((ω₁ p).wedge (ω₂ p)) ![(1, 0), (0, 1)])) • ω₁ p +
    ((extDeriv ω₂ p ![(1, 0), (0, 1)]) / (((ω₁ p).wedge (ω₂ p)) ![(1, 0), (0, 1)])) • ω₂ p

theorem leviCivitaForm_def (ω₁ ω₂ : Ω¹) (p : ℝ × ℝ) :
    leviCivitaForm ω₁ ω₂ p =
      ((extDeriv ω₁ p ![(1, 0), (0, 1)]) / (((ω₁ p).wedge (ω₂ p)) ![(1, 0), (0, 1)])) • ω₁ p +
        ((extDeriv ω₂ p ![(1, 0), (0, 1)]) / (((ω₁ p).wedge (ω₂ p)) ![(1, 0), (0, 1)])) • ω₂ p :=
  by rfl

/-- **Pointwise existence and uniqueness of the Levi-Civita connection covector.** Wherever
`(ω₁ p).wedge (ω₂ p) ≠ 0`, `leviCivitaForm ω₁ ω₂ p` is the unique covector `α` satisfying
`extDeriv ω₁ p = α.wedge (ω₂ p)` and `extDeriv ω₂ p = (ω₁ p).wedge α`. -/
theorem leviCivitaForm_unique_at {ω₁ ω₂ : Ω¹} {p : ℝ × ℝ} (hω : (ω₁ p).wedge (ω₂ p) ≠ 0) :
    (extDeriv ω₁ p = (leviCivitaForm ω₁ ω₂ p).wedge (ω₂ p) ∧
      extDeriv ω₂ p = (ω₁ p).wedge (leviCivitaForm ω₁ ω₂ p)) ∧
    ∀ α : Λ¹,
      extDeriv ω₁ p = α.wedge (ω₂ p) ∧ extDeriv ω₂ p = (ω₁ p).wedge α →
        α = leviCivitaForm ω₁ ω₂ p := by
  have hJ : ((ω₁ p).wedge (ω₂ p)) ![(1, 0), (0, 1)] ≠ 0 := by
    rw [wedge_apply_std_basis]
    exact (wedge_ne_zero_iff_det_ne_zero ω₁ ω₂ p).mp hω
  refine ⟨⟨?_, ?_⟩, fun α ⟨h1, h2⟩ ↦ ?_⟩
  · rw [leviCivitaForm_def, wedge_add_left, wedge_smul_left, wedge_smul_left,
      wedge_self_of_odd (by decide), smul_zero, add_zero, planeTwoForm_ext_iff, _root_.smul_apply,
      smul_eq_mul, div_mul_cancel₀ _ hJ]
  · rw [leviCivitaForm_def, wedge_add_right, wedge_smul_right, wedge_smul_right,
      wedge_self_of_odd (by decide), smul_zero, zero_add, planeTwoForm_ext_iff, _root_.smul_apply,
      smul_eq_mul, div_mul_cancel₀ _ hJ]
  · rw [covector_eq_cramer_of_wedge_ne_zero hω α, ← h1, ← h2, leviCivitaForm_def]

/-- Any intrinsic surface triad on `U` with `(ω₁ p).wedge (ω₂ p) ≠ 0` has `ω₃ p =
leviCivitaForm ω₁ ω₂ p`. -/
theorem IsIntrinsicSurfaceTriadOn.conn_eq_leviCivitaForm {U : Set (ℝ × ℝ)} {ω₁ ω₂ ω₃ : Ω¹}
    {K : ℝ × ℝ → ℝ} (htriad : IsIntrinsicSurfaceTriadOn U ω₁ ω₂ ω₃ K) {p : ℝ × ℝ} (hp : p ∈ U)
    (hω : (ω₁ p).wedge (ω₂ p) ≠ 0) :
    ω₃ p = leviCivitaForm ω₁ ω₂ p :=
  (leviCivitaForm_unique_at hω).2 (ω₃ p) ⟨(htriad p hp).1, (htriad p hp).2.1⟩

/-- **Uniqueness of the Levi-Civita connection one-form** for a planar coframe `(ω₁, ω₂)` on
`U`. -/
theorem IsIntrinsicSurfaceTriadOn.conn_unique {U : Set (ℝ × ℝ)} {ω₁ ω₂ ω₃ ω₃' : Ω¹}
    {K K' : ℝ × ℝ → ℝ} (hcof : IsCoframeOn U ω₁ ω₂)
    (h : IsIntrinsicSurfaceTriadOn U ω₁ ω₂ ω₃ K)
    (h' : IsIntrinsicSurfaceTriadOn U ω₁ ω₂ ω₃' K') {p : ℝ × ℝ} (hp : p ∈ U) :
    ω₃ p = ω₃' p := by
  rw [h.conn_eq_leviCivitaForm hp (hcof p hp), h'.conn_eq_leviCivitaForm hp (hcof p hp)]

/-- **Uniqueness of Gaussian curvature** for a planar coframe `(ω₁, ω₂)` on an open set `U`. -/
theorem IsIntrinsicSurfaceTriadOn.curvature_unique {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {ω₁ ω₂ ω₃ ω₃' : Ω¹} {K K' : ℝ × ℝ → ℝ} (hcof : IsCoframeOn U ω₁ ω₂)
    (h : IsIntrinsicSurfaceTriadOn U ω₁ ω₂ ω₃ K)
    (h' : IsIntrinsicSurfaceTriadOn U ω₁ ω₂ ω₃' K') {p : ℝ × ℝ} (hp : p ∈ U) :
    K p = K' p := by
  have hev : ω₃ =ᶠ[𝓝 p] ω₃' := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact h.conn_unique hcof h' hq
  have hd : extDeriv ω₃ p = extDeriv ω₃' p := by
    rw [← extDerivWithin_univ, ← extDerivWithin_univ]
    exact Filter.EventuallyEq.extDerivWithin_eq
      (hev.filter_mono nhdsWithin_le_nhds) hev.eq_of_nhds
  have hgauss : -(K p) • ((ω₁ p).wedge (ω₂ p)) = -(K' p) • ((ω₁ p).wedge (ω₂ p)) := by
    rw [← (h p hp).2.2, ← (h' p hp).2.2, hd]
  have hsub : (K' p - K p) • ((ω₁ p).wedge (ω₂ p)) = 0 := by
    rw [sub_smul, sub_eq_zero]
    simpa [neg_smul] using hgauss.symm
  have hzero : K' p - K p = 0 := (smul_eq_zero.mp hsub).resolve_right (hcof p hp)
  linarith

/-- Pseudospherical surface triad on `U ⊆ ℝ × ℝ` (constant Gaussian curvature `K = -1`):
`dω₁ = ω₃ ∧ ω₂`, `dω₂ = ω₁ ∧ ω₃`, and `dω₃ = ω₁ ∧ ω₂`. -/
def IsPseudosphericalTriadOn (U : Set (ℝ × ℝ)) (ω₁ ω₂ ω₃ : Ω¹) : Prop :=
  ∀ p ∈ U,
    extDeriv ω₁ p = (ω₃ p).wedge (ω₂ p) ∧
    extDeriv ω₂ p = (ω₁ p).wedge (ω₃ p) ∧
    extDeriv ω₃ p = (ω₁ p).wedge (ω₂ p)

theorem isPseudosphericalTriadOn_def (U : Set (ℝ × ℝ)) (ω₁ ω₂ ω₃ : Ω¹) :
    IsPseudosphericalTriadOn U ω₁ ω₂ ω₃ ↔
      ∀ p ∈ U,
        extDeriv ω₁ p = (ω₃ p).wedge (ω₂ p) ∧
        extDeriv ω₂ p = (ω₁ p).wedge (ω₃ p) ∧
        extDeriv ω₃ p = (ω₁ p).wedge (ω₂ p) := by rfl

@[simp, grind =]
theorem isPseudosphericalTriadOn_iff {U : Set (ℝ × ℝ)} {ω₁ ω₂ ω₃ : Ω¹} :
    IsPseudosphericalTriadOn U ω₁ ω₂ ω₃ ↔
      ∀ p ∈ U,
        extDeriv ω₁ p = (ω₃ p).wedge (ω₂ p) ∧
        extDeriv ω₂ p = (ω₁ p).wedge (ω₃ p) ∧
        extDeriv ω₃ p = (ω₁ p).wedge (ω₂ p) := by rfl

/-- `IsPseudosphericalTriadOn U ω₁ ω₂ ω₃` is equivalent to `IsIntrinsicSurfaceTriadOn` with
constant Gaussian curvature `K ≡ -1`. -/
theorem isPseudosphericalTriadOn_iff_isIntrinsicSurfaceTriadOn
    {U : Set (ℝ × ℝ)} {ω₁ ω₂ ω₃ : Ω¹} :
    IsPseudosphericalTriadOn U ω₁ ω₂ ω₃ ↔
      IsIntrinsicSurfaceTriadOn U ω₁ ω₂ ω₃ (fun _ ↦ -1) := by
  simp [isPseudosphericalTriadOn_iff, isIntrinsicSurfaceTriadOn_iff]

/-- The `2 × 2` traceless (`𝔰𝔩(2, ℝ)`-valued) connection one-form matrix
`Ω = (1/2) [[ω₂, ω₁ - ω₃], [ω₁ + ω₃, -ω₂]]` associated to a triad `(ω₁, ω₂, ω₃)`. -/
def pseudosphericalConnMatrix (ω₁ ω₂ ω₃ : Ω¹) : Matrix (Fin 2) (Fin 2) Ω¹ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (1 / 2 : ℝ) • ω₂
    | 0, 1 => (1 / 2 : ℝ) • (ω₁ - ω₃)
    | 1, 0 => (1 / 2 : ℝ) • (ω₁ + ω₃)
    | 1, 1 => -((1 / 2 : ℝ) • ω₂)

theorem pseudosphericalConnMatrix_def (ω₁ ω₂ ω₃ : Ω¹) :
    pseudosphericalConnMatrix ω₁ ω₂ ω₃ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => (1 / 2 : ℝ) • ω₂
        | 0, 1 => (1 / 2 : ℝ) • (ω₁ - ω₃)
        | 1, 0 => (1 / 2 : ℝ) • (ω₁ + ω₃)
        | 1, 1 => -((1 / 2 : ℝ) • ω₂) := by rfl

@[simp] theorem pseudosphericalConnMatrix_zero_zero (ω₁ ω₂ ω₃ : Ω¹) :
    pseudosphericalConnMatrix ω₁ ω₂ ω₃ 0 0 = (1 / 2 : ℝ) • ω₂ := by rfl

@[simp] theorem pseudosphericalConnMatrix_zero_one (ω₁ ω₂ ω₃ : Ω¹) :
    pseudosphericalConnMatrix ω₁ ω₂ ω₃ 0 1 = (1 / 2 : ℝ) • (ω₁ - ω₃) := by rfl

@[simp] theorem pseudosphericalConnMatrix_one_zero (ω₁ ω₂ ω₃ : Ω¹) :
    pseudosphericalConnMatrix ω₁ ω₂ ω₃ 1 0 = (1 / 2 : ℝ) • (ω₁ + ω₃) := by rfl

@[simp] theorem pseudosphericalConnMatrix_one_one (ω₁ ω₂ ω₃ : Ω¹) :
    pseudosphericalConnMatrix ω₁ ω₂ ω₃ 1 1 = -((1 / 2 : ℝ) • ω₂) := by rfl

/-- The connection matrix `pseudosphericalConnMatrix ω₁ ω₂ ω₃` has identically zero trace
(`𝔰𝔩(2, ℝ)`-valued). -/
@[simp]
theorem trace_pseudosphericalConnMatrix_eq_zero (ω₁ ω₂ ω₃ : Ω¹) :
    (pseudosphericalConnMatrix ω₁ ω₂ ω₃).trace = 0 := by
  rw [Matrix.trace_fin_two, pseudosphericalConnMatrix_zero_zero,
    pseudosphericalConnMatrix_one_one, add_neg_cancel]

/-- **Pointwise `𝔰𝔩(2, ℝ)` zero-curvature equivalence.** At any point `p` where `ω₁` and `ω₃` are
differentiable, the entrywise Maurer–Cartan equation `dΩ = Ω ∧ Ω` holds if and only if
`dω₁ = ω₃ ∧ ω₂`, `dω₂ = ω₁ ∧ ω₃`, and `dω₃ = ω₁ ∧ ω₂` hold at `p`. -/
theorem extDeriv_pseudosphericalConnMatrix_eq_wedge_iff {ω₁ ω₂ ω₃ : Ω¹} {p : ℝ × ℝ}
    (hω₁ : DifferentiableAt ℝ ω₁ p) (hω₃ : DifferentiableAt ℝ ω₃ p) :
    (∀ i j : Fin 2,
      extDeriv (pseudosphericalConnMatrix ω₁ ω₂ ω₃ i j) p =
        ∑ k : Fin 2,
          (pseudosphericalConnMatrix ω₁ ω₂ ω₃ i k p).wedge
            (pseudosphericalConnMatrix ω₁ ω₂ ω₃ k j p)) ↔
      extDeriv ω₁ p = (ω₃ p).wedge (ω₂ p) ∧
      extDeriv ω₂ p = (ω₁ p).wedge (ω₃ p) ∧
      extDeriv ω₃ p = (ω₁ p).wedge (ω₂ p) := by
  have hd00 : extDeriv (pseudosphericalConnMatrix ω₁ ω₂ ω₃ 0 0) p =
      (1 / 2 : ℝ) • extDeriv ω₂ p := by
    rw [pseudosphericalConnMatrix_zero_zero, TauCeti.extDeriv_smul_field]
  have hd11 : extDeriv (pseudosphericalConnMatrix ω₁ ω₂ ω₃ 1 1) p =
      -((1 / 2 : ℝ) • extDeriv ω₂ p) := by
    have hneg : -((1 / 2 : ℝ) • ω₂) = (-1 / 2 : ℝ) • ω₂ := by ext q v; simp; ring
    rw [pseudosphericalConnMatrix_one_one, hneg, TauCeti.extDeriv_smul_field]
    ext v; simp; ring
  have hd01 : extDeriv (pseudosphericalConnMatrix ω₁ ω₂ ω₃ 0 1) p =
      (1 / 2 : ℝ) • (extDeriv ω₁ p - extDeriv ω₃ p) := by
    rw [pseudosphericalConnMatrix_zero_one, TauCeti.extDeriv_smul_field,
      TauCeti.extDeriv_sub hω₁ hω₃]
  have hd10 : extDeriv (pseudosphericalConnMatrix ω₁ ω₂ ω₃ 1 0) p =
      (1 / 2 : ℝ) • (extDeriv ω₁ p + extDeriv ω₃ p) := by
    rw [pseudosphericalConnMatrix_one_zero, TauCeti.extDeriv_smul_field, extDeriv_add hω₁ hω₃]
  have hw00 : (∑ k : Fin 2,
      (pseudosphericalConnMatrix ω₁ ω₂ ω₃ 0 k p).wedge
        (pseudosphericalConnMatrix ω₁ ω₂ ω₃ k 0 p)) =
      (1 / 2 : ℝ) • ((ω₁ p).wedge (ω₃ p)) := by
    ext v; have hv : v = ![v 0, v 1] := by funext m; fin_cases m <;> rfl
    rw [hv]; simp [Fin.sum_univ_two, wedge_apply_one_one]; ring
  have hw11 : (∑ k : Fin 2,
      (pseudosphericalConnMatrix ω₁ ω₂ ω₃ 1 k p).wedge
        (pseudosphericalConnMatrix ω₁ ω₂ ω₃ k 1 p)) =
      -((1 / 2 : ℝ) • ((ω₁ p).wedge (ω₃ p))) := by
    ext v; have hv : v = ![v 0, v 1] := by funext m; fin_cases m <;> rfl
    rw [hv]; simp [Fin.sum_univ_two, wedge_apply_one_one]; ring
  have hw01 : (∑ k : Fin 2,
      (pseudosphericalConnMatrix ω₁ ω₂ ω₃ 0 k p).wedge
        (pseudosphericalConnMatrix ω₁ ω₂ ω₃ k 1 p)) =
      (1 / 2 : ℝ) • ((ω₃ p).wedge (ω₂ p) - (ω₁ p).wedge (ω₂ p)) := by
    ext v; have hv : v = ![v 0, v 1] := by funext m; fin_cases m <;> rfl
    rw [hv]; simp [Fin.sum_univ_two, wedge_apply_one_one]; ring
  have hw10 : (∑ k : Fin 2,
      (pseudosphericalConnMatrix ω₁ ω₂ ω₃ 1 k p).wedge
        (pseudosphericalConnMatrix ω₁ ω₂ ω₃ k 0 p)) =
      (1 / 2 : ℝ) • ((ω₃ p).wedge (ω₂ p) + (ω₁ p).wedge (ω₂ p)) := by
    ext v; have hv : v = ![v 0, v 1] := by funext m; fin_cases m <;> rfl
    rw [hv]; simp [Fin.sum_univ_two, wedge_apply_one_one]; ring
  constructor
  · intro h
    have h00 := h 0 0; rw [hd00, hw00] at h00
    have h01 := h 0 1; rw [hd01, hw01] at h01
    have h10 := h 1 0; rw [hd10, hw10] at h10
    refine ⟨?_, ?_, ?_⟩
    · ext v
      have hv01 := congrArg (fun η : Λ² ↦ η v) h01
      have hv10 := congrArg (fun η : Λ² ↦ η v) h10
      simp only [_root_.smul_apply, _root_.sub_apply,
        _root_.add_apply, smul_eq_mul] at hv01 hv10
      linarith
    · ext v
      have hv00 := congrArg (fun η : Λ² ↦ η v) h00
      simp only [_root_.smul_apply, smul_eq_mul] at hv00
      linarith
    · ext v
      have hv01 := congrArg (fun η : Λ² ↦ η v) h01
      have hv10 := congrArg (fun η : Λ² ↦ η v) h10
      simp only [_root_.smul_apply, _root_.sub_apply,
        _root_.add_apply, smul_eq_mul] at hv01 hv10
      linarith
  · rintro ⟨heq1, heq2, heq3⟩ i j
    fin_cases i <;> fin_cases j <;> dsimp
    · rw [hd00, hw00, heq2]
    · rw [hd01, hw01, heq1, heq3]
    · rw [hd10, hw10, heq1, heq3]
    · rw [hd11, hw11, heq2]

/-- **`𝔰𝔩(2, ℝ)` zero-curvature characterization of pseudospherical triads on a domain `U`.**
For one-forms `ω₁, ω₂, ω₃` with `ω₁, ω₃` differentiable at each point of `U`,
`IsPseudosphericalTriadOn U ω₁ ω₂ ω₃` holds if and only if `dΩ = Ω ∧ Ω` holds on `U` for
`Ω = pseudosphericalConnMatrix ω₁ ω₂ ω₃`. -/
theorem isPseudosphericalTriadOn_iff_zero_curvature {U : Set (ℝ × ℝ)} {ω₁ ω₂ ω₃ : Ω¹}
    (hω₁ : ∀ p ∈ U, DifferentiableAt ℝ ω₁ p) (hω₃ : ∀ p ∈ U, DifferentiableAt ℝ ω₃ p) :
    IsPseudosphericalTriadOn U ω₁ ω₂ ω₃ ↔
      ∀ p ∈ U, ∀ i j : Fin 2,
        extDeriv (pseudosphericalConnMatrix ω₁ ω₂ ω₃ i j) p =
          ∑ k : Fin 2,
            (pseudosphericalConnMatrix ω₁ ω₂ ω₃ i k p).wedge
              (pseudosphericalConnMatrix ω₁ ω₂ ω₃ k j p) := by
  rw [isPseudosphericalTriadOn_iff]
  exact forall₂_congr fun p hp ↦
    (extDeriv_pseudosphericalConnMatrix_eq_wedge_iff (hω₁ p hp) (hω₃ p hp)).symm

/-- Extrinsic Cartan surface structure equations on `U ⊆ ℝ × ℝ` for coframe forms `(ω₁, ω₂)` and
connection forms `(ω₁₂, ω₁₃, ω₂₃)` (with `ω₂₁ = -ω₁₂` and `ω₃₂ = -ω₂₃`):
`dω₁ = ω₂ ∧ (-ω₁₂)`, `dω₂ = ω₁ ∧ ω₁₂`, `ω₁ ∧ ω₁₃ + ω₂ ∧ ω₂₃ = 0`, `dω₁₂ = -(ω₁₃ ∧ ω₂₃)`,
`dω₁₃ = ω₁₂ ∧ ω₂₃`, and `dω₂₃ = (-ω₁₂) ∧ ω₁₃`. -/
def IsSurfaceFrameFormsOn (U : Set (ℝ × ℝ)) (ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹) : Prop :=
  ∀ p ∈ U,
    extDeriv ω₁ p = (ω₂ p).wedge (-ω₁₂ p) ∧
    extDeriv ω₂ p = (ω₁ p).wedge (ω₁₂ p) ∧
    (ω₁ p).wedge (ω₁₃ p) + (ω₂ p).wedge (ω₂₃ p) = 0 ∧
    extDeriv ω₁₂ p = -((ω₁₃ p).wedge (ω₂₃ p)) ∧
    extDeriv ω₁₃ p = (ω₁₂ p).wedge (ω₂₃ p) ∧
    extDeriv ω₂₃ p = (-ω₁₂ p).wedge (ω₁₃ p)

theorem isSurfaceFrameFormsOn_def (U : Set (ℝ × ℝ)) (ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹) :
    IsSurfaceFrameFormsOn U ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ ↔
      ∀ p ∈ U,
        extDeriv ω₁ p = (ω₂ p).wedge (-ω₁₂ p) ∧
        extDeriv ω₂ p = (ω₁ p).wedge (ω₁₂ p) ∧
        (ω₁ p).wedge (ω₁₃ p) + (ω₂ p).wedge (ω₂₃ p) = 0 ∧
        extDeriv ω₁₂ p = -((ω₁₃ p).wedge (ω₂₃ p)) ∧
        extDeriv ω₁₃ p = (ω₁₂ p).wedge (ω₂₃ p) ∧
        extDeriv ω₂₃ p = (-ω₁₂ p).wedge (ω₁₃ p) := by rfl

@[simp, grind =]
theorem isSurfaceFrameFormsOn_iff {U : Set (ℝ × ℝ)} {ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹} :
    IsSurfaceFrameFormsOn U ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ ↔
      ∀ p ∈ U,
        extDeriv ω₁ p = (ω₂ p).wedge (-ω₁₂ p) ∧
        extDeriv ω₂ p = (ω₁ p).wedge (ω₁₂ p) ∧
        (ω₁ p).wedge (ω₁₃ p) + (ω₂ p).wedge (ω₂₃ p) = 0 ∧
        extDeriv ω₁₂ p = -((ω₁₃ p).wedge (ω₂₃ p)) ∧
        extDeriv ω₁₃ p = (ω₁₂ p).wedge (ω₂₃ p) ∧
        extDeriv ω₂₃ p = (-ω₁₂ p).wedge (ω₁₃ p) := by rfl

/-- Skew-symmetry identity `α.wedge (-β) = β.wedge α` for real one-forms. -/
theorem wedge_neg_right_eq_wedge_comm (α β : Λ¹) : α.wedge (-β) = β.wedge α := by
  rw [wedge_neg_right, wedge_comm_one_one α β, neg_neg]

/-- Extrinsic surface frame forms with `ω₁₃ ∧ ω₂₃ = K • (ω₁ ∧ ω₂)` induce an intrinsic surface
triad `(ω₁, ω₂, ω₁₂, K)` on `U`. -/
theorem IsSurfaceFrameFormsOn.isIntrinsicSurfaceTriadOn
    {U : Set (ℝ × ℝ)} {ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹} {K : ℝ × ℝ → ℝ}
    (h : IsSurfaceFrameFormsOn U ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃)
    (hK : ∀ p ∈ U, (ω₁₃ p).wedge (ω₂₃ p) = K p • ((ω₁ p).wedge (ω₂ p))) :
    IsIntrinsicSurfaceTriadOn U ω₁ ω₂ ω₁₂ K := by
  intro p hp
  rcases h p hp with ⟨h1, h2, _, h12, _, _⟩
  refine ⟨?_, h2, ?_⟩
  · rwa [wedge_neg_right_eq_wedge_comm] at h1
  · rw [h12, hK p hp, neg_smul]

end CartanStructureEquations

/-! ### Coframe fundamental forms and bridges to `ParametricSurface` -/

section FundamentalFormsAndParametricBridge

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The canonical continuous linear equivalence between `ℝ × ℝ` and `EuclideanSpace ℝ (Fin 2)`. -/
def planeEquivEuclidean : (ℝ × ℝ) ≃L[ℝ] ℝ² :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ toLp 2 ![p.1, p.2]
      invFun := fun q ↦ (q 0, q 1)
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun q ↦ by ext i; fin_cases i <;> simp }

@[simp] theorem planeEquivEuclidean_apply_zero (p : ℝ × ℝ) :
    (planeEquivEuclidean p) 0 = p.1 := by rfl

@[simp] theorem planeEquivEuclidean_apply_one (p : ℝ × ℝ) :
    (planeEquivEuclidean p) 1 = p.2 := by rfl

@[simp] theorem planeEquivEuclidean_symm_apply (q : ℝ²) :
    planeEquivEuclidean.symm q = (q 0, q 1) := by rfl

private theorem planeEquivEuclidean_symm_single_zero :
    planeEquivEuclidean.symm (EuclideanSpace.single 0 1) = (1, 0) := by ext <;> simp

private theorem planeEquivEuclidean_symm_single_one :
    planeEquivEuclidean.symm (EuclideanSpace.single 1 1) = (0, 1) := by ext <;> simp

/-- Standard planar basis vector indexed by `Fin 2`: `0 ↦ (1, 0)` and `1 ↦ (0, 1)`. -/
def planeBasisVec (i : Fin 2) : ℝ × ℝ :=
  match i with
  | 0 => (1, 0)
  | 1 => (0, 1)

@[simp] theorem planeBasisVec_zero : planeBasisVec 0 = (1, 0) := by rfl

@[simp] theorem planeBasisVec_one : planeBasisVec 1 = (0, 1) := by rfl

/-- The **coframe first fundamental form** `I(v) = ω₁(v)² + ω₂(v)²` of `(ω₁, ω₂)` at `p`. -/
def coframeFirstFundForm (ω₁ ω₂ : Ω¹) (p v : ℝ × ℝ) : ℝ :=
  (ω₁ p (fun _ ↦ v)) ^ 2 + (ω₂ p (fun _ ↦ v)) ^ 2

theorem coframeFirstFundForm_def (ω₁ ω₂ : Ω¹) (p v : ℝ × ℝ) :
    coframeFirstFundForm ω₁ ω₂ p v = (ω₁ p (fun _ ↦ v)) ^ 2 + (ω₂ p (fun _ ↦ v)) ^ 2 := by rfl

@[simp, grind =]
theorem coframeFirstFundForm_apply (ω₁ ω₂ : Ω¹) (p v : ℝ × ℝ) :
    coframeFirstFundForm ω₁ ω₂ p v = (ω₁ p (fun _ ↦ v)) ^ 2 + (ω₂ p (fun _ ↦ v)) ^ 2 := by rfl

/-- The bilinear metric pairing `ω₁(v) ω₁(w) + ω₂(v) ω₂(w)` associated to `(ω₁, ω₂)` at `p`. -/
def coframeFirstFundFormBilin (ω₁ ω₂ : Ω¹) (p v w : ℝ × ℝ) : ℝ :=
  (ω₁ p (fun _ ↦ v)) * (ω₁ p (fun _ ↦ w)) + (ω₂ p (fun _ ↦ v)) * (ω₂ p (fun _ ↦ w))

theorem coframeFirstFundFormBilin_def (ω₁ ω₂ : Ω¹) (p v w : ℝ × ℝ) :
    coframeFirstFundFormBilin ω₁ ω₂ p v w =
      (ω₁ p (fun _ ↦ v)) * (ω₁ p (fun _ ↦ w)) + (ω₂ p (fun _ ↦ v)) * (ω₂ p (fun _ ↦ w)) := by rfl

@[simp, grind =]
theorem coframeFirstFundFormBilin_apply (ω₁ ω₂ : Ω¹) (p v w : ℝ × ℝ) :
    coframeFirstFundFormBilin ω₁ ω₂ p v w =
      (ω₁ p (fun _ ↦ v)) * (ω₁ p (fun _ ↦ w)) + (ω₂ p (fun _ ↦ v)) * (ω₂ p (fun _ ↦ w)) := by rfl

/-- The `2 × 2` coordinate matrix of `coframeFirstFundFormBilin` with respect to `((1, 0),
(0, 1))`. -/
def coframeFirstFundFormMat (ω₁ ω₂ : Ω¹) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ coframeFirstFundFormBilin ω₁ ω₂ p (planeBasisVec i) (planeBasisVec j)

theorem coframeFirstFundFormMat_def (ω₁ ω₂ : Ω¹) (p : ℝ × ℝ) :
    coframeFirstFundFormMat ω₁ ω₂ p =
      Matrix.of fun i j ↦ coframeFirstFundFormBilin ω₁ ω₂ p (planeBasisVec i) (planeBasisVec j) :=
  by rfl

@[simp, grind =]
theorem coframeFirstFundFormMat_apply (ω₁ ω₂ : Ω¹) (p : ℝ × ℝ) (i j : Fin 2) :
    coframeFirstFundFormMat ω₁ ω₂ p i j =
      coframeFirstFundFormBilin ω₁ ω₂ p (planeBasisVec i) (planeBasisVec j) := by rfl

/-- Quadratic evaluation of `coframeFirstFundFormMat` recovers `coframeFirstFundForm`. -/
theorem dotProduct_coframeFirstFundFormMat_mulVec (ω₁ ω₂ : Ω¹) (p v : ℝ × ℝ) :
    ![v.1, v.2] ⬝ᵥ (coframeFirstFundFormMat ω₁ ω₂ p *ᵥ ![v.1, v.2]) =
      coframeFirstFundForm ω₁ ω₂ p v := by
  simp only [coframeFirstFundForm_apply, apply_eq_coeffDx_mul_add_coeffDy_mul,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, coframeFirstFundFormMat_apply,
    coframeFirstFundFormBilin_apply, planeBasisVec_zero, planeBasisVec_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- The determinant of `coframeFirstFundFormMat ω₁ ω₂ p` equals the squared wedge determinant
`(((ω₁ p).wedge (ω₂ p)) ![(1, 0), (0, 1)]) ^ 2`. -/
theorem det_coframeFirstFundFormMat (ω₁ ω₂ : Ω¹) (p : ℝ × ℝ) :
    (coframeFirstFundFormMat ω₁ ω₂ p).det =
      (((ω₁ p).wedge (ω₂ p)) ![(1, 0), (0, 1)]) ^ 2 := by
  rw [Matrix.det_fin_two, wedge_apply_std_basis]
  simp only [coframeFirstFundFormMat_apply, coframeFirstFundFormBilin_apply,
    planeBasisVec_zero, planeBasisVec_one, ← coeffDx_def, ← coeffDy_def]
  ring

/-- **Positive definiteness of `coframeFirstFundForm`.** `coframeFirstFundForm ω₁ ω₂ p v > 0` for
every nonzero `v ∈ ℝ × ℝ` if and only if `(ω₁ p).wedge (ω₂ p) ≠ 0`. -/
theorem coframeFirstFundForm_pos_iff_wedge_ne_zero (ω₁ ω₂ : Ω¹) (p : ℝ × ℝ) :
    (∀ v : ℝ × ℝ, v ≠ 0 → 0 < coframeFirstFundForm ω₁ ω₂ p v) ↔
      (ω₁ p).wedge (ω₂ p) ≠ 0 := by
  rw [wedge_ne_zero_iff_det_ne_zero]
  constructor
  · intro hpos hdet
    set a : ℝ := coeffDx ω₁ p; set b : ℝ := coeffDy ω₁ p
    set c : ℝ := coeffDx ω₂ p; set d : ℝ := coeffDy ω₂ p
    by_cases hab : b = 0 ∧ d = 0
    · have h0 := hpos (0, 1) (by simp)
      simp [coframeFirstFundForm_apply, apply_eq_coeffDx_mul_add_coeffDy_mul,
        show coeffDy ω₁ p = 0 from hab.1, show coeffDy ω₂ p = 0 from hab.2] at h0
    · push Not at hab
      by_cases hb : b ≠ 0
      · have h0 := hpos (-b, a) (fun h ↦ hb (neg_eq_zero.mp (Prod.ext_iff.mp h).1))
        have hval : coframeFirstFundForm ω₁ ω₂ p (-b, a) = 0 := by
          rw [coframeFirstFundForm_apply, apply_eq_coeffDx_mul_add_coeffDy_mul,
            apply_eq_coeffDx_mul_add_coeffDy_mul]; dsimp only
          have hcb : coeffDx ω₂ p * (-b) + coeffDy ω₂ p * a = 0 := by linear_combination hdet
          have hab0 : coeffDx ω₁ p * (-b) + coeffDy ω₁ p * a = 0 := by ring
          rw [hab0, hcb]; norm_num
        linarith
      · push Not at hb
        have hd : d ≠ 0 := hab hb
        have h0 := hpos (-d, c) (fun h ↦ hd (neg_eq_zero.mp (Prod.ext_iff.mp h).1))
        have hval : coframeFirstFundForm ω₁ ω₂ p (-d, c) = 0 := by
          rw [coframeFirstFundForm_apply, apply_eq_coeffDx_mul_add_coeffDy_mul,
            apply_eq_coeffDx_mul_add_coeffDy_mul]; dsimp only
          have had : coeffDx ω₁ p * (-d) + coeffDy ω₁ p * c = 0 := by linear_combination -hdet
          have hcd0 : coeffDx ω₂ p * (-d) + coeffDy ω₂ p * c = 0 := by ring
          rw [had, hcd0]; norm_num
        linarith
  · intro hdet v hv
    have hnonneg : 0 ≤ coframeFirstFundForm ω₁ ω₂ p v := by
      rw [coframeFirstFundForm_apply]; positivity
    refine lt_of_le_of_ne hnonneg fun hzero ↦ hv ?_
    have hsum : (ω₁ p (fun _ ↦ v)) ^ 2 + (ω₂ p (fun _ ↦ v)) ^ 2 = 0 := hzero.symm
    have hsq1 := sq_nonneg (ω₁ p (fun _ ↦ v))
    have hsq2 := sq_nonneg (ω₂ p (fun _ ↦ v))
    have h1 : ω₁ p (fun _ ↦ v) = 0 := by nlinarith
    have h2 : ω₂ p (fun _ ↦ v) = 0 := by nlinarith
    rw [apply_eq_coeffDx_mul_add_coeffDy_mul] at h1 h2
    have hv1 : (coeffDx ω₁ p * coeffDy ω₂ p - coeffDy ω₁ p * coeffDx ω₂ p) * v.1 = 0 := by
      linear_combination coeffDy ω₂ p * h1 - coeffDy ω₁ p * h2
    have hv2 : (coeffDx ω₁ p * coeffDy ω₂ p - coeffDy ω₁ p * coeffDx ω₂ p) * v.2 = 0 := by
      linear_combination -coeffDx ω₂ p * h1 + coeffDx ω₁ p * h2
    exact Prod.ext ((mul_eq_zero.mp hv1).resolve_left hdet)
      ((mul_eq_zero.mp hv2).resolve_left hdet)

/-- **Matrix positive definiteness of `coframeFirstFundFormMat`.** `(coframeFirstFundFormMat ω₁ ω₂
p).PosDef` holds if and only if `(ω₁ p).wedge (ω₂ p) ≠ 0`. -/
theorem coframeFirstFundFormMat_posDef_iff (ω₁ ω₂ : Ω¹) (p : ℝ × ℝ) :
    (coframeFirstFundFormMat ω₁ ω₂ p).PosDef ↔ (ω₁ p).wedge (ω₂ p) ≠ 0 := by
  rw [← coframeFirstFundForm_pos_iff_wedge_ne_zero]
  have hsymm : (coframeFirstFundFormMat ω₁ ω₂ p).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j
    simp [coframeFirstFundFormMat_apply, coframeFirstFundFormBilin_apply, mul_comm]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ v hv ↦ ?_, fun hpos ↦ ⟨hsymm, fun x hx ↦ ?_⟩⟩
  · have hx : (![v.1, v.2] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦
      hv (Prod.ext (congrFun h0 0) (congrFun h0 1))
    have h := hpos hx
    rwa [star_trivial, dotProduct_coframeFirstFundFormMat_mulVec] at h
  · have hv : ((x 0, x 1) : ℝ × ℝ) ≠ 0 := fun h0 ↦
      hx (by ext i; fin_cases i <;> [exact (Prod.ext_iff.mp h0).1; exact (Prod.ext_iff.mp h0).2])
    have hx_eq : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx_eq, star_trivial, dotProduct_coframeFirstFundFormMat_mulVec ω₁ ω₂ p (x 0, x 1)]
    exact hpos (x 0, x 1) hv

/-- The **coframe second fundamental form** `II(v) = ω₁₃(v) ω₁(v) + ω₂₃(v) ω₂(v)` of
`(ω₁, ω₂, ω₁₃, ω₂₃)` at `p`. -/
def coframeSecondFundForm (ω₁ ω₂ ω₁₃ ω₂₃ : Ω¹) (p v : ℝ × ℝ) : ℝ :=
  (ω₁₃ p (fun _ ↦ v)) * (ω₁ p (fun _ ↦ v)) + (ω₂₃ p (fun _ ↦ v)) * (ω₂ p (fun _ ↦ v))

theorem coframeSecondFundForm_def (ω₁ ω₂ ω₁₃ ω₂₃ : Ω¹) (p v : ℝ × ℝ) :
    coframeSecondFundForm ω₁ ω₂ ω₁₃ ω₂₃ p v =
      (ω₁₃ p (fun _ ↦ v)) * (ω₁ p (fun _ ↦ v)) + (ω₂₃ p (fun _ ↦ v)) * (ω₂ p (fun _ ↦ v)) := by rfl

@[simp, grind =]
theorem coframeSecondFundForm_apply (ω₁ ω₂ ω₁₃ ω₂₃ : Ω¹) (p v : ℝ × ℝ) :
    coframeSecondFundForm ω₁ ω₂ ω₁₃ ω₂₃ p v =
      (ω₁₃ p (fun _ ↦ v)) * (ω₁ p (fun _ ↦ v)) + (ω₂₃ p (fun _ ↦ v)) * (ω₂ p (fun _ ↦ v)) := by rfl

/-- The bilinear tensor `ω₁₃(v) ω₁(w) + ω₂₃(v) ω₂(w)` associated to the coframe second fundamental
form at `p`. -/
def coframeSecondFundFormBilin (ω₁ ω₂ ω₁₃ ω₂₃ : Ω¹) (p v w : ℝ × ℝ) : ℝ :=
  (ω₁₃ p (fun _ ↦ v)) * (ω₁ p (fun _ ↦ w)) + (ω₂₃ p (fun _ ↦ v)) * (ω₂ p (fun _ ↦ w))

theorem coframeSecondFundFormBilin_def (ω₁ ω₂ ω₁₃ ω₂₃ : Ω¹) (p v w : ℝ × ℝ) :
    coframeSecondFundFormBilin ω₁ ω₂ ω₁₃ ω₂₃ p v w =
      (ω₁₃ p (fun _ ↦ v)) * (ω₁ p (fun _ ↦ w)) + (ω₂₃ p (fun _ ↦ v)) * (ω₂ p (fun _ ↦ w)) := by rfl

@[simp, grind =]
theorem coframeSecondFundFormBilin_apply (ω₁ ω₂ ω₁₃ ω₂₃ : Ω¹) (p v w : ℝ × ℝ) :
    coframeSecondFundFormBilin ω₁ ω₂ ω₁₃ ω₂₃ p v w =
      (ω₁₃ p (fun _ ↦ v)) * (ω₁ p (fun _ ↦ w)) + (ω₂₃ p (fun _ ↦ v)) * (ω₂ p (fun _ ↦ w)) := by rfl

/-- The `2 × 2` coordinate matrix of `coframeSecondFundFormBilin` with respect to `((1, 0),
(0, 1))`. -/
def coframeSecondFundFormMat (ω₁ ω₂ ω₁₃ ω₂₃ : Ω¹) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    coframeSecondFundFormBilin ω₁ ω₂ ω₁₃ ω₂₃ p (planeBasisVec i) (planeBasisVec j)

theorem coframeSecondFundFormMat_def (ω₁ ω₂ ω₁₃ ω₂₃ : Ω¹) (p : ℝ × ℝ) :
    coframeSecondFundFormMat ω₁ ω₂ ω₁₃ ω₂₃ p =
      Matrix.of fun i j ↦
        coframeSecondFundFormBilin ω₁ ω₂ ω₁₃ ω₂₃ p (planeBasisVec i) (planeBasisVec j) := by rfl

@[simp, grind =]
theorem coframeSecondFundFormMat_apply (ω₁ ω₂ ω₁₃ ω₂₃ : Ω¹) (p : ℝ × ℝ) (i j : Fin 2) :
    coframeSecondFundFormMat ω₁ ω₂ ω₁₃ ω₂₃ p i j =
      coframeSecondFundFormBilin ω₁ ω₂ ω₁₃ ω₂₃ p (planeBasisVec i) (planeBasisVec j) := by rfl

/-- Quadratic evaluation of `coframeSecondFundFormMat` recovers `coframeSecondFundForm`. -/
theorem dotProduct_coframeSecondFundFormMat_mulVec (ω₁ ω₂ ω₁₃ ω₂₃ : Ω¹) (p v : ℝ × ℝ) :
    ![v.1, v.2] ⬝ᵥ (coframeSecondFundFormMat ω₁ ω₂ ω₁₃ ω₂₃ p *ᵥ ![v.1, v.2]) =
      coframeSecondFundForm ω₁ ω₂ ω₁₃ ω₂₃ p v := by
  simp only [coframeSecondFundForm_apply, apply_eq_coeffDx_mul_add_coeffDy_mul,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, coframeSecondFundFormMat_apply,
    coframeSecondFundFormBilin_apply, planeBasisVec_zero, planeBasisVec_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- The skew-symmetric part of `coframeSecondFundFormBilin` equals
`-((ω₁ p).wedge (ω₁₃ p) + (ω₂ p).wedge (ω₂₃ p)) ![v, w]`. -/
theorem coframeSecondFundFormBilin_sub_swap (ω₁ ω₂ ω₁₃ ω₂₃ : Ω¹) (p v w : ℝ × ℝ) :
    coframeSecondFundFormBilin ω₁ ω₂ ω₁₃ ω₂₃ p v w -
        coframeSecondFundFormBilin ω₁ ω₂ ω₁₃ ω₂₃ p w v =
      -(((ω₁ p).wedge (ω₁₃ p) + (ω₂ p).wedge (ω₂₃ p)) ![v, w]) := by
  have hv : (![v] : Fin 1 → ℝ × ℝ) = fun _ ↦ v := by funext i; fin_cases i; rfl
  have hw : (![w] : Fin 1 → ℝ × ℝ) = fun _ ↦ w := by funext i; fin_cases i; rfl
  rw [_root_.add_apply, wedge_apply_one_one, wedge_apply_one_one, hv, hw,
    coframeSecondFundFormBilin_apply, coframeSecondFundFormBilin_apply]
  ring

/-- **Symmetry criterion for the coframe second fundamental form.** `coframeSecondFundFormBilin` is
symmetric at `p` if and only if `(ω₁ p).wedge (ω₁₃ p) + (ω₂ p).wedge (ω₂₃ p) = 0`. -/
theorem coframeSecondFundFormBilin_symm_iff (ω₁ ω₂ ω₁₃ ω₂₃ : Ω¹) (p : ℝ × ℝ) :
    (∀ v w : ℝ × ℝ,
      coframeSecondFundFormBilin ω₁ ω₂ ω₁₃ ω₂₃ p v w =
        coframeSecondFundFormBilin ω₁ ω₂ ω₁₃ ω₂₃ p w v) ↔
      (ω₁ p).wedge (ω₁₃ p) + (ω₂ p).wedge (ω₂₃ p) = 0 := by
  constructor
  · intro hsymm
    rw [planeTwoForm_ext_iff]
    change _ = 0
    have h := coframeSecondFundFormBilin_sub_swap ω₁ ω₂ ω₁₃ ω₂₃ p (1, 0) (0, 1)
    rw [hsymm (1, 0) (0, 1), sub_self] at h
    linarith
  · intro hw v w
    have h := coframeSecondFundFormBilin_sub_swap ω₁ ω₂ ω₁₃ ω₂₃ p v w
    rw [hw] at h
    change _ - _ = -(0 : ℝ) at h
    linarith

/-- **Matrix symmetry criterion for `coframeSecondFundFormMat`.** `(coframeSecondFundFormMat ω₁ ω₂
ω₁₃ ω₂₃ p).IsSymm` holds if and only if `(ω₁ p).wedge (ω₁₃ p) + (ω₂ p).wedge (ω₂₃ p) = 0`. -/
theorem coframeSecondFundFormMat_isSymm_iff (ω₁ ω₂ ω₁₃ ω₂₃ : Ω¹) (p : ℝ × ℝ) :
    (coframeSecondFundFormMat ω₁ ω₂ ω₁₃ ω₂₃ p).IsSymm ↔
      (ω₁ p).wedge (ω₁₃ p) + (ω₂ p).wedge (ω₂₃ p) = 0 := by
  constructor
  · intro hsymm
    rw [planeTwoForm_ext_iff]
    change _ = 0
    have h01 : coframeSecondFundFormMat ω₁ ω₂ ω₁₃ ω₂₃ p 0 1 =
        coframeSecondFundFormMat ω₁ ω₂ ω₁₃ ω₂₃ p 1 0 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm.eq 1) 0
    simp only [coframeSecondFundFormMat_apply, planeBasisVec_zero, planeBasisVec_one] at h01
    have h := coframeSecondFundFormBilin_sub_swap ω₁ ω₂ ω₁₃ ω₂₃ p (1, 0) (0, 1)
    rw [h01, sub_self] at h
    linarith
  · intro hw
    ext i j
    simp only [Matrix.transpose_apply, coframeSecondFundFormMat_apply]
    exact (coframeSecondFundFormBilin_symm_iff ω₁ ω₂ ω₁₃ ω₂₃ p).mpr hw _ _

/-- Determinant factorization of `coframeSecondFundFormMat` as the product of the wedge determinants
`(ω₁₃ ∧ ω₂₃)((1, 0), (0, 1)) * (ω₁ ∧ ω₂)((1, 0), (0, 1))`. -/
theorem det_coframeSecondFundFormMat (ω₁ ω₂ ω₁₃ ω₂₃ : Ω¹) (p : ℝ × ℝ) :
    (coframeSecondFundFormMat ω₁ ω₂ ω₁₃ ω₂₃ p).det =
      (((ω₁₃ p).wedge (ω₂₃ p)) ![(1, 0), (0, 1)]) *
        (((ω₁ p).wedge (ω₂ p)) ![(1, 0), (0, 1)]) := by
  rw [Matrix.det_fin_two, wedge_apply_std_basis, wedge_apply_std_basis]
  simp only [coframeSecondFundFormMat_apply, coframeSecondFundFormBilin_apply,
    planeBasisVec_zero, planeBasisVec_one, ← coeffDx_def, ← coeffDy_def]
  ring

private lemma paramTangent_comp_planeEquivEuclidean_symm
    {σ : ℝ × ℝ → ℝ³} {p : ℝ × ℝ} (hσ : DifferentiableAt ℝ σ p) (i : Fin 2) :
    ParametricSurface.paramTangent (σ ∘ planeEquivEuclidean.symm) (planeEquivEuclidean p) i =
      fderiv ℝ σ p (planeBasisVec i) := by
  rw [ParametricSurface.paramTangent_def]
  have hd : HasFDerivAt (σ ∘ planeEquivEuclidean.symm)
      ((fderiv ℝ σ p).comp planeEquivEuclidean.symm.toContinuousLinearMap)
      (planeEquivEuclidean p) := by
    have hp : planeEquivEuclidean.symm (planeEquivEuclidean p) = p :=
      planeEquivEuclidean.symm_apply_apply p
    exact (hp ▸ hσ.hasFDerivAt).comp (planeEquivEuclidean p)
      planeEquivEuclidean.symm.hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  fin_cases i <;> simp [planeBasisVec]

/-- **Bridge to `ParametricSurface.firstFundForm`.** When `σ : ℝ × ℝ → ℝ³` is differentiable at `p`
with adapted orthonormal tangent vectors `(e₁ p, e₂ p)` and dual coframe `(ω₁, ω₂)`,
`coframeFirstFundFormMat ω₁ ω₂ p` coincides with
`ParametricSurface.firstFundForm (σ ∘ planeEquivEuclidean.symm) (planeEquivEuclidean p)`. -/
theorem coframeFirstFundFormMat_eq_firstFundForm {σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³} {ω₁ ω₂ : Ω¹}
    {p : ℝ × ℝ} (hσ : DifferentiableAt ℝ σ p)
    (hframe : InnerProductGeometry.IsRightHandedFrame3 (e₁ p) (e₂ p) (e₃ p))
    (hdσ : ∀ v : ℝ × ℝ, fderiv ℝ σ p v = (ω₁ p (fun _ ↦ v)) • e₁ p + (ω₂ p (fun _ ↦ v)) • e₂ p) :
    coframeFirstFundFormMat ω₁ ω₂ p =
      ParametricSurface.firstFundForm (σ ∘ planeEquivEuclidean.symm) (planeEquivEuclidean p) := by
  ext i j
  rw [ParametricSurface.firstFundForm_apply,
    paramTangent_comp_planeEquivEuclidean_symm hσ i,
    paramTangent_comp_planeEquivEuclidean_symm hσ j,
    hdσ (planeBasisVec i), hdσ (planeBasisVec j),
    coframeFirstFundFormMat_apply, coframeFirstFundFormBilin_apply]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hframe.inner_t_t, hframe.inner_n_n, hframe.inner_t_n, hframe.inner_n_t]
  ring

/-- Quadratic agreement between `coframeFirstFundForm` and `ParametricSurface.firstFundForm`. -/
theorem coframeFirstFundForm_eq_dotProduct_firstFundForm {σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³} {ω₁ ω₂ : Ω¹}
    {p : ℝ × ℝ} (hσ : DifferentiableAt ℝ σ p)
    (hframe : InnerProductGeometry.IsRightHandedFrame3 (e₁ p) (e₂ p) (e₃ p))
    (hdσ : ∀ v : ℝ × ℝ, fderiv ℝ σ p v = (ω₁ p (fun _ ↦ v)) • e₁ p + (ω₂ p (fun _ ↦ v)) • e₂ p)
    (v : ℝ × ℝ) :
    coframeFirstFundForm ω₁ ω₂ p v =
      ![v.1, v.2] ⬝ᵥ
        (ParametricSurface.firstFundForm (σ ∘ planeEquivEuclidean.symm) (planeEquivEuclidean p) *ᵥ
          ![v.1, v.2]) := by
  rw [← coframeFirstFundFormMat_eq_firstFundForm hσ hframe hdσ,
    dotProduct_coframeFirstFundFormMat_mulVec]

/-- Along an adapted right-handed frame `(e₁, e₂, e₃)`, `ParametricSurface.normalCross` equals
`((ω₁ p).wedge (ω₂ p) ![(1, 0), (0, 1)]) • e₃ p`. -/
theorem normalCross_eq_wedge_smul_e3 {σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³} {ω₁ ω₂ : Ω¹} {p : ℝ × ℝ}
    (hσ : DifferentiableAt ℝ σ p)
    (hframe : InnerProductGeometry.IsRightHandedFrame3 (e₁ p) (e₂ p) (e₃ p))
    (hdσ : ∀ v : ℝ × ℝ, fderiv ℝ σ p v = (ω₁ p (fun _ ↦ v)) • e₁ p + (ω₂ p (fun _ ↦ v)) • e₂ p) :
    ParametricSurface.normalCross (σ ∘ planeEquivEuclidean.symm) (planeEquivEuclidean p) =
      (((ω₁ p).wedge (ω₂ p)) ![(1, 0), (0, 1)]) • e₃ p := by
  rw [ParametricSurface.normalCross_def, ← InnerProductGeometry.cross3_def,
    paramTangent_comp_planeEquivEuclidean_symm hσ 0,
    paramTangent_comp_planeEquivEuclidean_symm hσ 1,
    hdσ (planeBasisVec 0), hdσ (planeBasisVec 1),
    planeBasisVec_zero, planeBasisVec_one, wedge_apply_std_basis,
    coeffDx_def, coeffDy_def, coeffDx_def, coeffDy_def]
  rw [InnerProductGeometry.cross3_add_left, InnerProductGeometry.cross3_add_right,
    InnerProductGeometry.cross3_add_right, InnerProductGeometry.cross3_smul_left,
    InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_smul_left,
    InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_smul_left,
    InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_smul_left,
    InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_self,
    InnerProductGeometry.cross3_self, hframe.cross3_t_n, hframe.cross3_n_t]
  ext k; simp; ring

private lemma inner_paramSecondDeriv_e3_eq_coframeSecondFundFormMat
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) {σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³} {ω₁ ω₂ ω₁₃ ω₂₃ : Ω¹}
    {p : ℝ × ℝ} (hp : p ∈ W) (hσ : ContDiffOn ℝ 2 σ W)
    (he₁ : DifferentiableAt ℝ e₁ p) (he₂ : DifferentiableAt ℝ e₂ p)
    (hω₁ : DifferentiableAt ℝ ω₁ p) (hω₂ : DifferentiableAt ℝ ω₂ p)
    (hframe : InnerProductGeometry.IsRightHandedFrame3 (e₁ p) (e₂ p) (e₃ p))
    (hdσ : ∀ q ∈ W, ∀ v : ℝ × ℝ,
      fderiv ℝ σ q v = (ω₁ q (fun _ ↦ v)) • e₁ q + (ω₂ q (fun _ ↦ v)) • e₂ q)
    (hconn : ∀ v : ℝ × ℝ,
      ⟪fderiv ℝ e₁ p v, e₃ p⟫ = ω₁₃ p (fun _ ↦ v) ∧
      ⟪fderiv ℝ e₂ p v, e₃ p⟫ = ω₂₃ p (fun _ ↦ v))
    (i j : Fin 2) :
    ⟪ParametricSurface.paramSecondDeriv (σ ∘ planeEquivEuclidean.symm)
        (planeEquivEuclidean p) i j, e₃ p⟫ =
      coframeSecondFundFormMat ω₁ ω₂ ω₁₃ ω₂₃ p i j := by
  rw [ParametricSurface.paramSecondDeriv_def]
  have hmem : planeEquivEuclidean.symm ⁻¹' W ∈ 𝓝 (planeEquivEuclidean p) :=
    (hW.preimage planeEquivEuclidean.symm.continuous).mem_nhds (by simpa using hp)
  let G : ℝ × ℝ → ℝ³ := fun q ↦
    (ω₁ q (fun _ ↦ planeBasisVec j)) • e₁ q + (ω₂ q (fun _ ↦ planeBasisVec j)) • e₂ q
  have hev : (fun q' ↦ ParametricSurface.paramTangent (σ ∘ planeEquivEuclidean.symm) q' j) =ᶠ[
      𝓝 (planeEquivEuclidean p)] (G ∘ planeEquivEuclidean.symm) := by
    filter_upwards [hmem] with q' hq'
    have hdiff : DifferentiableAt ℝ σ (planeEquivEuclidean.symm q') :=
      (hσ.differentiableOn (by norm_num) _ hq').differentiableAt (hW.mem_nhds hq')
    have hpt := paramTangent_comp_planeEquivEuclidean_symm hdiff j
    rw [planeEquivEuclidean.apply_symm_apply q'] at hpt
    rw [hpt, hdσ _ hq' (planeBasisVec j)]
    rfl
  have hc1 : DifferentiableAt ℝ (fun q ↦ ω₁ q (fun _ ↦ planeBasisVec j)) p := by
    simpa [Function.comp_def] using
      (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ (fun _ ↦ planeBasisVec j)).differentiableAt.comp
        p hω₁
  have hc2 : DifferentiableAt ℝ (fun q ↦ ω₂ q (fun _ ↦ planeBasisVec j)) p := by
    simpa [Function.comp_def] using
      (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ (fun _ ↦ planeBasisVec j)).differentiableAt.comp
        p hω₂
  let G' : (ℝ × ℝ) →L[ℝ] ℝ³ :=
    (ω₁ p (fun _ ↦ planeBasisVec j)) • fderiv ℝ e₁ p +
      (fderiv ℝ (fun q ↦ ω₁ q (fun _ ↦ planeBasisVec j)) p).smulRight (e₁ p) +
      ((ω₂ p (fun _ ↦ planeBasisVec j)) • fderiv ℝ e₂ p +
        (fderiv ℝ (fun q ↦ ω₂ q (fun _ ↦ planeBasisVec j)) p).smulRight (e₂ p))
  have hG : HasFDerivAt G G' p :=
    (hc1.hasFDerivAt.smul he₁.hasFDerivAt).add (hc2.hasFDerivAt.smul he₂.hasFDerivAt)
  have hG_symm : HasFDerivAt G G' (planeEquivEuclidean.symm (planeEquivEuclidean p)) := by
    rwa [planeEquivEuclidean.symm_apply_apply]
  have hcomp : HasFDerivAt (G ∘ planeEquivEuclidean.symm)
      (G'.comp planeEquivEuclidean.symm.toContinuousLinearMap) (planeEquivEuclidean p) :=
    hG_symm.comp (planeEquivEuclidean p) planeEquivEuclidean.symm.hasFDerivAt
  have hvec : planeEquivEuclidean.symm (EuclideanSpace.single i 1) = planeBasisVec i := by
    fin_cases i <;> simp [planeBasisVec]
  rw [Filter.EventuallyEq.fderiv_eq hev, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, hvec]
  simp only [G', _root_.add_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
    inner_add_left, real_inner_smul_left, hframe.inner_t_b, hframe.inner_n_b,
    (hconn (planeBasisVec i)).1, (hconn (planeBasisVec i)).2,
    coframeSecondFundFormMat_apply, coframeSecondFundFormBilin_apply]
  ring

/-- **Signed bridge to `ParametricSurface.secondFundFormMat`.** Along an adapted right-handed frame
`(e₁, e₂, e₃)` on an open neighborhood `W` of `p` with `J := (ω₁ ∧ ω₂)_p((1, 0), (0, 1))`,
`ParametricSurface.secondFundFormMat` equals `(|J|⁻¹ * J) • coframeSecondFundFormMat`. -/
theorem secondFundFormMat_eq_sign_smul_coframeSecondFundFormMat
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) {σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³} {ω₁ ω₂ ω₁₃ ω₂₃ : Ω¹}
    {p : ℝ × ℝ} (hp : p ∈ W) (hσ : ContDiffOn ℝ 2 σ W)
    (he₁ : DifferentiableAt ℝ e₁ p) (he₂ : DifferentiableAt ℝ e₂ p)
    (hω₁ : DifferentiableAt ℝ ω₁ p) (hω₂ : DifferentiableAt ℝ ω₂ p)
    (hframe : InnerProductGeometry.IsRightHandedFrame3 (e₁ p) (e₂ p) (e₃ p))
    (hdσ : ∀ q ∈ W, ∀ v : ℝ × ℝ,
      fderiv ℝ σ q v = (ω₁ q (fun _ ↦ v)) • e₁ q + (ω₂ q (fun _ ↦ v)) • e₂ q)
    (hconn : ∀ v : ℝ × ℝ,
      ⟪fderiv ℝ e₁ p v, e₃ p⟫ = ω₁₃ p (fun _ ↦ v) ∧
      ⟪fderiv ℝ e₂ p v, e₃ p⟫ = ω₂₃ p (fun _ ↦ v)) :
    let J := ((ω₁ p).wedge (ω₂ p)) ![(1, 0), (0, 1)]
    ParametricSurface.secondFundFormMat (σ ∘ planeEquivEuclidean.symm) (planeEquivEuclidean p) =
      (|J|⁻¹ * J) • coframeSecondFundFormMat ω₁ ω₂ ω₁₃ ω₂₃ p := by
  intro J
  have hσ_p : DifferentiableAt ℝ σ p :=
    (hσ.differentiableOn (by norm_num) p hp).differentiableAt (hW.mem_nhds hp)
  have hnc : ParametricSurface.normalCross (σ ∘ planeEquivEuclidean.symm)
      (planeEquivEuclidean p) = J • e₃ p :=
    normalCross_eq_wedge_smul_e3 hσ_p hframe (hdσ p hp)
  have hun : ParametricSurface.unitNormal (σ ∘ planeEquivEuclidean.symm)
      (planeEquivEuclidean p) = (|J|⁻¹ * J) • e₃ p := by
    rw [ParametricSurface.unitNormal_def, hnc, norm_smul, hframe.norm_b, mul_one,
      Real.norm_eq_abs, smul_smul]
  ext i j
  rw [ParametricSurface.secondFundFormMat_apply, hun, real_inner_smul_right,
    inner_paramSecondDeriv_e3_eq_coframeSecondFundFormMat hW hp hσ he₁ he₂ hω₁ hω₂ hframe hdσ hconn,
    Matrix.smul_apply, smul_eq_mul]

/-- **Exact bridge to `ParametricSurface.secondFundFormMat` for positively oriented coframes.**
When `0 < ((ω₁ p).wedge (ω₂ p)) ![(1, 0), (0, 1)]`, `coframeSecondFundFormMat` coincides identically
with `ParametricSurface.secondFundFormMat`. -/
theorem coframeSecondFundFormMat_eq_secondFundFormMat_of_pos
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) {σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³} {ω₁ ω₂ ω₁₃ ω₂₃ : Ω¹}
    {p : ℝ × ℝ} (hp : p ∈ W) (hσ : ContDiffOn ℝ 2 σ W)
    (he₁ : DifferentiableAt ℝ e₁ p) (he₂ : DifferentiableAt ℝ e₂ p)
    (hω₁ : DifferentiableAt ℝ ω₁ p) (hω₂ : DifferentiableAt ℝ ω₂ p)
    (hframe : InnerProductGeometry.IsRightHandedFrame3 (e₁ p) (e₂ p) (e₃ p))
    (hdσ : ∀ q ∈ W, ∀ v : ℝ × ℝ,
      fderiv ℝ σ q v = (ω₁ q (fun _ ↦ v)) • e₁ q + (ω₂ q (fun _ ↦ v)) • e₂ q)
    (hconn : ∀ v : ℝ × ℝ,
      ⟪fderiv ℝ e₁ p v, e₃ p⟫ = ω₁₃ p (fun _ ↦ v) ∧
      ⟪fderiv ℝ e₂ p v, e₃ p⟫ = ω₂₃ p (fun _ ↦ v))
    (hpos : 0 < ((ω₁ p).wedge (ω₂ p)) ![(1, 0), (0, 1)]) :
    coframeSecondFundFormMat ω₁ ω₂ ω₁₃ ω₂₃ p =
      ParametricSurface.secondFundFormMat (σ ∘ planeEquivEuclidean.symm)
        (planeEquivEuclidean p) := by
  rw [secondFundFormMat_eq_sign_smul_coframeSecondFundFormMat hW hp hσ he₁ he₂ hω₁ hω₂ hframe hdσ
    hconn, abs_of_pos hpos, inv_mul_cancel₀ (ne_of_gt hpos), one_smul]

/-- **Exact bridge to `ParametricSurface.gaussCurvature`.** Along any adapted right-handed frame
`(e₁, e₂, e₃)` of a `C²` immersion `σ` on open `W` (`(ω₁ p).wedge (ω₂ p) ≠ 0`, regardless of
coframe orientation sign), if `extDeriv ω₁₂ p = -((ω₁₃ p).wedge (ω₂₃ p))` and
`extDeriv ω₁₂ p = -(K p) • ((ω₁ p).wedge (ω₂ p))`, then `ParametricSurface.gaussCurvature` equals
`K p`. -/
theorem gaussCurvature_eq_of_adaptedFrame
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) {σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³} {ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹}
    {K : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ W) (hσ : ContDiffOn ℝ 2 σ W)
    (he₁ : DifferentiableAt ℝ e₁ p) (he₂ : DifferentiableAt ℝ e₂ p)
    (hω₁ : DifferentiableAt ℝ ω₁ p) (hω₂ : DifferentiableAt ℝ ω₂ p)
    (hframe : InnerProductGeometry.IsRightHandedFrame3 (e₁ p) (e₂ p) (e₃ p))
    (hdσ : ∀ q ∈ W, ∀ v : ℝ × ℝ,
      fderiv ℝ σ q v = (ω₁ q (fun _ ↦ v)) • e₁ q + (ω₂ q (fun _ ↦ v)) • e₂ q)
    (hconn : ∀ v : ℝ × ℝ,
      ⟪fderiv ℝ e₁ p v, e₃ p⟫ = ω₁₃ p (fun _ ↦ v) ∧
      ⟪fderiv ℝ e₂ p v, e₃ p⟫ = ω₂₃ p (fun _ ↦ v))
    (hω : (ω₁ p).wedge (ω₂ p) ≠ 0)
    (hgauss_ext : extDeriv ω₁₂ p = -((ω₁₃ p).wedge (ω₂₃ p)))
    (hgauss_int : extDeriv ω₁₂ p = -(K p) • ((ω₁ p).wedge (ω₂ p))) :
    ParametricSurface.gaussCurvature (σ ∘ planeEquivEuclidean.symm) (planeEquivEuclidean p) =
      K p := by
  have hJ : ((ω₁ p).wedge (ω₂ p)) ![(1, 0), (0, 1)] ≠ 0 := by
    rw [wedge_apply_std_basis]
    exact (wedge_ne_zero_iff_det_ne_zero ω₁ ω₂ p).mp hω
  set J := ((ω₁ p).wedge (ω₂ p)) ![(1, 0), (0, 1)]
  have hσ_p : DifferentiableAt ℝ σ p :=
    (hσ.differentiableOn (by norm_num) p hp).differentiableAt (hW.mem_nhds hp)
  have hnc_ne : ParametricSurface.normalCross (σ ∘ planeEquivEuclidean.symm)
      (planeEquivEuclidean p) ≠ 0 := by
    rw [normalCross_eq_wedge_smul_e3 hσ_p hframe (hdσ p hp)]
    intro h0
    have hnorm := congrArg norm h0
    rw [norm_smul, hframe.norm_b, mul_one, norm_zero, norm_eq_zero] at hnorm
    exact hJ hnorm
  rw [ParametricSurface.gaussCurvature_eq_det_div hnc_ne,
    ← coframeFirstFundFormMat_eq_firstFundForm hσ_p hframe (hdσ p hp),
    secondFundFormMat_eq_sign_smul_coframeSecondFundFormMat hW hp hσ he₁ he₂ hω₁ hω₂ hframe hdσ
      hconn,
    Matrix.det_smul, Fintype.card_fin, det_coframeFirstFundFormMat, det_coframeSecondFundFormMat]
  have hwedge_eq : ((ω₁₃ p).wedge (ω₂₃ p)) ![(1, 0), (0, 1)] = K p * J := by
    have heq : -((ω₁₃ p).wedge (ω₂₃ p)) = -(K p) • ((ω₁ p).wedge (ω₂ p)) :=
      hgauss_ext.symm.trans hgauss_int
    have heval := congrArg (fun η : Λ² ↦ η ![(1, 0), (0, 1)]) heq
    simp only [_root_.neg_apply, _root_.smul_apply,
      smul_eq_mul, neg_smul] at heval
    linarith
  have hsign_sq : (|J|⁻¹ * J) ^ 2 = 1 := by
    rw [mul_pow, inv_pow, sq_abs, inv_mul_cancel₀ (pow_ne_zero 2 hJ)]
  change (|J|⁻¹ * J) ^ 2 * (((ω₁₃ p).wedge (ω₂₃ p)) ![(1, 0), (0, 1)] * J) / J ^ 2 = K p
  rw [hsign_sq, one_mul, hwedge_eq]
  field_simp [hJ]

end FundamentalFormsAndParametricBridge

end MovingFrame

end
