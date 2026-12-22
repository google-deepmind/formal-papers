module

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.PrincipalDirections
public import PaperLib.Geometry.WaveFront.Defs

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Tangent Moving Bases and Relative Curvatures on Frontals (`WaveFront.MovingBase`)

Develops the theory of **tangent moving bases** (TMBs) $\Omega = (\mathbf{w}_1, \mathbf{w}_2)$ on
smooth frontals $\mathbf{x} : U \to \mathbb{R}^3$, their fundamental matrices
$(I_\Omega, I\!I_\Omega, \mu_\Omega, \Lambda_\Omega, \alpha_\Omega)$, the $\Omega$-relative
curvatures $(\lambda_\Omega, K_\Omega, H_\Omega, k_{1\Omega}, k_{2\Omega})$, and pullback frames
$\Omega^h = (\Omega \circ h) Dh$:

1. **Tangent moving bases & induced normal**: `WaveFront.IsTangentMovingBaseOn`, `tmbCross`,
   `tmbNormal`, `tmbFirstForm`, `tmbSecondForm`, `tmbMu`, `tmbLambda`, `tmbWeingarten`,
   `tmbDensity`, `tmbRelCurv`, `tmbRelMeanCurv`, `tmbRelPrincipalCurv1`,
   `tmbRelPrincipalCurv2`, `tmbPrincipalCurv1`, `tmbPrincipalCurv2`, `tmbPullback`.
2. **Decomposition & metric/Weingarten formulas**:
   $\mathrm{d}\mathbf{x} = \Omega \Lambda_\Omega^\top$,
   $\mathrm{d}\mathbf{n} = \Omega \mu_\Omega^\top$,
   $I = \Lambda_\Omega I_\Omega \Lambda_\Omega^\top$,
   $I\!I_\Omega^{\mathrm{surf}} = \Lambda_\Omega I\!I_\Omega$, the $I$-self-adjointness
   $\alpha_\Omega I = I \alpha_\Omega^\top = -\lambda_\Omega I\!I$ on $U$, nonnegativity
   $H_\Omega^2 - \lambda_\Omega K_\Omega \ge 0$, and the regular-point bridges
   $K_\Omega = \lambda_\Omega K$, $H_\Omega = \lambda_\Omega H$,
   $k_{i\Omega} = \lambda_\Omega k_i$.
3. **Front characterization & parallel-surface determinant trace formula**:
   $\det(\Lambda_\Omega^\top + t \mu_\Omega^\top) = \lambda_\Omega - 2t H_\Omega + t^2 K_\Omega$
   and the pointwise Legendrian immersion criterion $(K_\Omega, H_\Omega) \neq (0, 0)$ along
   $\Sigma(\mathbf{x})$.

## Main declarations

* `WaveFront.IsTangentMovingBaseOn`, `WaveFront.tmbCross`, `WaveFront.tmbNormal`,
  `WaveFront.tmbFirstForm`, `WaveFront.tmbSecondForm`, `WaveFront.tmbMu`, `WaveFront.tmbLambda`,
  `WaveFront.tmbWeingarten`, `WaveFront.tmbDensity`, `WaveFront.tmbRelCurv`,
  `WaveFront.tmbRelMeanCurv`, `WaveFront.tmbRelPrincipalCurv1`, `WaveFront.tmbRelPrincipalCurv2`,
  `WaveFront.tmbPrincipalCurv1`, `WaveFront.tmbPrincipalCurv2`, `WaveFront.tmbPullback`.
* `WaveFront.IsTangentMovingBaseOn.firstFundForm_eq`,
  `WaveFront.IsTangentMovingBaseOn.secondFundForm_eq`,
  `WaveFront.IsTangentMovingBaseOn.tmbWeingarten_mul_firstFundForm_eq`,
  `WaveFront.IsTangentMovingBaseOn.tmbWeingarten_mul_firstFundForm_isSymm`,
  `WaveFront.IsTangentMovingBaseOn.tmbWeingarten_eq_smul_of_tmbDensity_ne_zero`,
  `WaveFront.IsTangentMovingBaseOn.sq_tmbRelMeanCurv_sub_nonneg`,
  `WaveFront.IsTangentMovingBaseOn.tmbRelPrincipalCurv_eq_mul`.
* `WaveFront.det_add_smul_tmbMu`,
  `WaveFront.IsTangentMovingBaseOn.legendrian_at_iff_of_tmbDensity_eq_zero`.

## References

* Tito Alexandro Medina Tejeda, *Extendibility and boundedness of invariants on singularities of
  wavefronts*, arXiv:2011.09511 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function InnerProductGeometry Matrix Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace WaveFront

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Tangent moving bases, matrices, and relative curvatures -/

section CoreDefs

/-- A smooth map `w : ℝ² → (Fin 2 → ℝ³)` is a **tangent moving base** (tmb) for `x : ℝ² → ℝ³`
on an open set `U ⊆ ℝ²` if `x` and `w` are $C^\infty$ on `U`, and at every `q ∈ U`,
`w q 0` and `w q 1` are linearly independent and span a subspace containing both coordinate
tangents `∂_u x(q)` and `∂_v x(q)`. -/
def IsTangentMovingBaseOn (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (U : Set ℝ²) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ ∞ x U ∧ ContDiffOn ℝ ∞ w U ∧
    ∀ q ∈ U, LinearIndependent ℝ (w q) ∧
      partialU x q ∈ Submodule.span ℝ (Set.range (w q)) ∧
      partialV x q ∈ Submodule.span ℝ (Set.range (w q))

/-- Definitional unfolding of `WaveFront.IsTangentMovingBaseOn`. -/
theorem isTangentMovingBaseOn_def (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (U : Set ℝ²) :
    IsTangentMovingBaseOn x w U ↔
      IsOpen U ∧ ContDiffOn ℝ ∞ x U ∧ ContDiffOn ℝ ∞ w U ∧
        ∀ q ∈ U, LinearIndependent ℝ (w q) ∧
          partialU x q ∈ Submodule.span ℝ (Set.range (w q)) ∧
          partialV x q ∈ Submodule.span ℝ (Set.range (w q)) := Iff.rfl

/-- Unnormalized normal vector `w₀ × w₁` of a moving frame `w`. -/
def tmbCross (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) : ℝ³ :=
  cross3 (w q 0) (w q 1)

/-- Induced unit normal vector `n = (w₀ × w₁) / ‖w₀ × w₁‖` of a moving frame `w`. -/
def tmbNormal (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) : ℝ³ :=
  ‖tmbCross w q‖⁻¹ • tmbCross w q

/-- The $2 \times 2$ **frame first fundamental form** `I_Ω(q) = (⟨w_i(q), w_j(q)⟩)_{i,j}`. -/
def tmbFirstForm (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ inner ℝ (w q i) (w q j)

/-- The $2 \times 2$ **frame second fundamental form**
`II_Ω(q) = (-⟨w_i(q), ∂_j n(q)⟩)_{i,j}` with `n = tmbNormal w`. -/
def tmbSecondForm (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ -inner ℝ (w q i) (ParametricSurface.paramTangent (tmbNormal w) q j)

/-- The **frame Weingarten coordinate matrix** `μ_Ω = -II_Ωᵀ I_Ω⁻¹` satisfying
`Dn = Ω μ_Ωᵀ`. -/
def tmbMu (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  -(tmbSecondForm w q)ᵀ * (tmbFirstForm w q)⁻¹

/-- The **tangent coordinate matrix** `Λ_Ω = Dxᵀ Ω I_Ω⁻¹` satisfying `Dx = Ω Λ_Ωᵀ`. -/
def tmbLambda (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Matrix.of fun i j ↦ inner ℝ (ParametricSurface.paramTangent x q i) (w q j)) *
    (tmbFirstForm w q)⁻¹

/-- The **$\Omega$-relative Weingarten matrix** `α_Ω = μ_Ω adj(Λ_Ω)`. -/
def tmbWeingarten (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  tmbMu w q * (tmbLambda x w q).adjugate

/-- The **$\Omega$-relative signed area density** `λ_Ω = det Λ_Ω`. -/
def tmbDensity (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) : ℝ :=
  (tmbLambda x w q).det

/-- The **$\Omega$-relative Gaussian curvature** `K_Ω = det μ_Ω`. -/
def tmbRelCurv (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) : ℝ :=
  (tmbMu w q).det

/-- The **$\Omega$-relative mean curvature** `H_Ω = -(1/2) tr(α_Ω)`. -/
def tmbRelMeanCurv (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) : ℝ :=
  -(1 / 2 : ℝ) * (tmbWeingarten x w q).trace

/-- The **second fundamental form** `II(q) = (-⟨∂_i x(q), ∂_j n(q)⟩)_{i,j}` with respect to the
TMB-induced normal `n = tmbNormal w`. -/
def tmbSurfaceSecondForm (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    -inner ℝ (ParametricSurface.paramTangent x q i)
      (ParametricSurface.paramTangent (tmbNormal w) q j)

/-- The **Weingarten matrix** `α = -IIᵀ I⁻¹` relative to `n = tmbNormal w` on regular points. -/
def tmbSurfaceWeingarten (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  -(tmbSurfaceSecondForm x w q)ᵀ * (ParametricSurface.firstFundForm x q)⁻¹

/-- The **mean curvature** `H(q)` of `(x, w)` oriented by `tmbNormal w`. -/
def tmbMeanCurv (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) : ℝ :=
  -(1 / 2 : ℝ) * (tmbSurfaceWeingarten x w q).trace

/-- The **Gaussian curvature** `K(q)` of `(x, w)` (independent of orientation). -/
def tmbGaussCurv (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) : ℝ :=
  (tmbSurfaceWeingarten x w q).det

/-- First **$\Omega$-relative principal curvature**
`k_{1Ω} = H_Ω - √(H_Ω² - λ_Ω K_Ω)`. -/
def tmbRelPrincipalCurv1 (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) : ℝ :=
  tmbRelMeanCurv x w q - √(tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q)

/-- Second **$\Omega$-relative principal curvature**
`k_{2Ω} = H_Ω + √(H_Ω² - λ_Ω K_Ω)`. -/
def tmbRelPrincipalCurv2 (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) : ℝ :=
  tmbRelMeanCurv x w q + √(tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q)

/-- First **signed principal curvature** `k₁` relative to `w` on regular points: agrees with
`κ₋ = H - √(H² - K)` when `λ_Ω > 0` and with `κ₊ = H + √(H² - K)` when `λ_Ω < 0`. -/
def tmbPrincipalCurv1 (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) : ℝ :=
  if 0 < tmbDensity x w q then
    tmbMeanCurv x w q - √(tmbMeanCurv x w q ^ 2 - tmbGaussCurv x w q)
  else
    tmbMeanCurv x w q + √(tmbMeanCurv x w q ^ 2 - tmbGaussCurv x w q)

/-- Second **signed principal curvature** `k₂` relative to `w` on regular points: agrees with
`κ₊ = H + √(H² - K)` when `λ_Ω > 0` and with `κ₋ = H - √(H² - K)` when `λ_Ω < 0`. -/
def tmbPrincipalCurv2 (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) : ℝ :=
  if 0 < tmbDensity x w q then
    tmbMeanCurv x w q + √(tmbMeanCurv x w q ^ 2 - tmbGaussCurv x w q)
  else
    tmbMeanCurv x w q - √(tmbMeanCurv x w q ^ 2 - tmbGaussCurv x w q)

@[simp] theorem tmbCross_def (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) :
    tmbCross w q = cross3 (w q 0) (w q 1) := rfl

@[simp] theorem tmbNormal_def (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) :
    tmbNormal w q = ‖tmbCross w q‖⁻¹ • tmbCross w q := rfl

@[simp] theorem tmbFirstForm_apply (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) (i j : Fin 2) :
    tmbFirstForm w q i j = inner ℝ (w q i) (w q j) := rfl

@[simp] theorem tmbSecondForm_apply (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) (i j : Fin 2) :
    tmbSecondForm w q i j =
      -inner ℝ (w q i) (ParametricSurface.paramTangent (tmbNormal w) q j) := rfl

theorem tmbMu_def (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) :
    tmbMu w q = -(tmbSecondForm w q)ᵀ * (tmbFirstForm w q)⁻¹ := rfl

theorem tmbLambda_def (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) :
    tmbLambda x w q =
      (Matrix.of fun i j ↦ inner ℝ (ParametricSurface.paramTangent x q i) (w q j)) *
        (tmbFirstForm w q)⁻¹ := rfl

theorem tmbWeingarten_def (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) :
    tmbWeingarten x w q = tmbMu w q * (tmbLambda x w q).adjugate := rfl

theorem tmbDensity_def (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) :
    tmbDensity x w q = (tmbLambda x w q).det := rfl

theorem tmbRelCurv_def (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) :
    tmbRelCurv w q = (tmbMu w q).det := rfl

theorem tmbRelMeanCurv_def (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) :
    tmbRelMeanCurv x w q = -(1 / 2 : ℝ) * (tmbWeingarten x w q).trace := rfl

theorem tmbRelPrincipalCurv1_def (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) :
    tmbRelPrincipalCurv1 x w q =
      tmbRelMeanCurv x w q - √(tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q) :=
  rfl

theorem tmbRelPrincipalCurv2_def (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) :
    tmbRelPrincipalCurv2 x w q =
      tmbRelMeanCurv x w q + √(tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q) :=
  rfl

/-- Pullback of a tangent moving base `w` under a smooth reparametrization `h : ℝ² → ℝ²`:
columns of `Ω^h = (Ω ∘ h) Dh`. -/
def tmbPullback (w : ℝ² → (Fin 2 → ℝ³)) (h : ℝ² → ℝ²) : ℝ² → (Fin 2 → ℝ³) :=
  fun q i ↦
    let J := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ h q)
    J 0 i • w (h q) 0 + J 1 i • w (h q) 1

theorem tmbPullback_apply (w : ℝ² → (Fin 2 → ℝ³)) (h : ℝ² → ℝ²) (q : ℝ²) (i : Fin 2) :
    tmbPullback w h q i =
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ h q) 0 i) • w (h q) 0 +
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ h q) 1 i) • w (h q) 1 := rfl

end CoreDefs

/-! ### 2. Decomposition equations, smoothness, and curvature identities -/

section FundamentalIdentities

lemma IsTangentMovingBaseOn.isOpen {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hw : IsTangentMovingBaseOn x w U) : IsOpen U := hw.1

lemma IsTangentMovingBaseOn.contDiffOn_surface {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hw : IsTangentMovingBaseOn x w U) : ContDiffOn ℝ ∞ x U := hw.2.1

lemma IsTangentMovingBaseOn.contDiffOn_base {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hw : IsTangentMovingBaseOn x w U) : ContDiffOn ℝ ∞ w U := hw.2.2.1

lemma IsTangentMovingBaseOn.linearIndependent {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U) :
    LinearIndependent ℝ (w q) := (hw.2.2.2 q hq).1

lemma IsTangentMovingBaseOn.tmbCross_ne_zero {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U) :
    tmbCross w q ≠ 0 := by
  have hli := hw.linearIndependent hq
  have hpos : (Matrix.gram ℝ (w q)).PosDef := Matrix.posDef_gram_iff_linearIndependent.mpr hli
  have hdet : 0 < (tmbFirstForm w q).det := by
    change 0 < (Matrix.gram ℝ (w q)).det
    exact hpos.det_pos
  have hsq : (tmbFirstForm w q).det = ‖tmbCross w q‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, tmbCross_def, cross3_def,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, cross_dot_cross, Matrix.det_fin_two]
    simp only [tmbFirstForm_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    ring
  rw [hsq, sq_pos_iff, norm_ne_zero_iff] at hdet
  exact hdet

lemma IsTangentMovingBaseOn.norm_tmbNormal_eq_one {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U) :
    ‖tmbNormal w q‖ = 1 := by
  have hne := hw.tmbCross_ne_zero hq
  rw [tmbNormal_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

lemma inner_base_tmbNormal (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) (i : Fin 2) :
    inner ℝ (w q i) (tmbNormal w q) = 0 := by
  rw [tmbNormal_def, real_inner_smul_right, tmbCross_def, cross3_def]
  fin_cases i
  · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dot_self_cross]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dot_cross_self]

lemma tmbFirstForm_isSymm (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) :
    (tmbFirstForm w q).IsSymm := by
  ext i j; simp [real_inner_comm]

lemma IsTangentMovingBaseOn.tmbFirstForm_posDef {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U) :
    (tmbFirstForm w q).PosDef :=
  Matrix.posDef_gram_iff_linearIndependent.mpr (hw.linearIndependent hq)

lemma IsTangentMovingBaseOn.isUnit_tmbFirstForm_det {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U) :
    IsUnit (tmbFirstForm w q).det :=
  (hw.tmbFirstForm_posDef hq).det_pos.ne'.isUnit

private lemma contDiffAt_eval_base {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} {q : ℝ²}
    (hopen : IsOpen U) (hq : q ∈ U) (hwc : ContDiffOn ℝ ∞ w U) (i : Fin 2) :
    ContDiffAt ℝ ∞ (fun r ↦ w r i) q :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ³) i).contDiff.contDiffAt.comp q
    (hwc.contDiffAt (hopen.mem_nhds hq))

private lemma contDiffAt_cross3_tmb {f g : ℝ² → ℝ³} {p : ℝ²}
    (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (fun q ↦ cross3 (f q) (g q)) p := by
  have hcomp : (fun q ↦ cross3 (f q) (g q)) =
      fun q ↦ (f q 1 * g q 2 - f q 2 * g q 1) • EuclideanSpace.single 0 (1 : ℝ) +
        (f q 2 * g q 0 - f q 0 * g q 2) • EuclideanSpace.single 1 (1 : ℝ) +
        (f q 0 * g q 1 - f q 1 * g q 0) • EuclideanSpace.single 2 (1 : ℝ) := by
    funext q; ext k; fin_cases k <;> simp [cross3_def, cross_apply]
  have hc1 (k : Fin 3) : ContDiffAt ℝ ∞ (fun q ↦ f q k) p :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) k).contDiff.contDiffAt.comp p hf
  have hc2 (k : Fin 3) : ContDiffAt ℝ ∞ (fun q ↦ g q k) p :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) k).contDiff.contDiffAt.comp p hg
  rw [hcomp]
  exact ((((hc1 1).mul (hc2 2)).sub ((hc1 2).mul (hc2 1))).smul contDiffAt_const).add
    ((((hc1 2).mul (hc2 0)).sub ((hc1 0).mul (hc2 2))).smul contDiffAt_const) |>.add
    ((((hc1 0).mul (hc2 1)).sub ((hc1 1).mul (hc2 0))).smul contDiffAt_const)

lemma IsTangentMovingBaseOn.contDiffOn_tmbNormal {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) :
    ContDiffOn ℝ ∞ (tmbNormal w) U := by
  intro q hq
  have h0 := contDiffAt_eval_base hw.isOpen hq hw.contDiffOn_base 0
  have h1 := contDiffAt_eval_base hw.isOpen hq hw.contDiffOn_base 1
  have hcr : ContDiffAt ℝ ∞ (tmbCross w) q := contDiffAt_cross3_tmb h0 h1
  have hne := hw.tmbCross_ne_zero hq
  have hnsq : ContDiffAt ℝ ∞ (fun r ↦ ‖tmbCross w r‖ ^ 2) q := by
    have heq : (fun r ↦ ‖tmbCross w r‖ ^ 2) = fun r ↦ inner ℝ (tmbCross w r) (tmbCross w r) :=
      funext fun r ↦ (real_inner_self_eq_norm_sq _).symm
    rw [heq]; exact hcr.inner ℝ hcr
  have hinv : ContDiffAt ℝ ∞ (fun r ↦ (√(‖tmbCross w r‖ ^ 2))⁻¹) q :=
    (hnsq.sqrt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)).ne').inv
      (by
        simp only [tmbCross_def, Fin.isValue, norm_nonneg, Real.sqrt_sq, ne_eq, norm_eq_zero]
        exact hne)
  have heq : tmbNormal w = fun r ↦ (√(‖tmbCross w r‖ ^ 2))⁻¹ • tmbCross w r := by
    funext r; simp [tmbNormal_def, Real.sqrt_sq (norm_nonneg _)]
  exact ((hinv.smul hcr).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦
    congrFun heq r)).contDiffWithinAt

lemma IsTangentMovingBaseOn.isFrontalOn {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hw : IsTangentMovingBaseOn x w U) :
    IsFrontalOn x (tmbNormal w) U := by
  refine ⟨hw.isOpen, hw.contDiffOn_surface, hw.contDiffOn_tmbNormal, fun q hq ↦ ?_⟩
  have hzero : ∀ v ∈ Submodule.span ℝ (Set.range (w q)), inner ℝ v (tmbNormal w q) = 0 :=
    fun v hv ↦ Submodule.span_induction
      (fun _ hm ↦ by rcases hm with ⟨i, rfl⟩; exact inner_base_tmbNormal w q i)
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hv
  exact ⟨hw.norm_tmbNormal_eq_one hq,
    hzero _ (hw.2.2.2 q hq).2.1, hzero _ (hw.2.2.2 q hq).2.2⟩

private lemma tmbFirstForm_inv_isSymm (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) :
    ((tmbFirstForm w q)⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (tmbFirstForm_isSymm w q).eq]

private lemma eq_coord_expansion_of_mem_span {w : Fin 2 → ℝ³} (hli : LinearIndependent ℝ w)
    (I : Matrix (Fin 2) (Fin 2) ℝ) (hI : ∀ i j, I i j = inner ℝ (w i) (w j))
    (hIsym : I.IsSymm) {v : ℝ³} (hv : v ∈ Submodule.span ℝ (Set.range w)) :
    let c : Fin 2 → ℝ := I⁻¹ *ᵥ fun j ↦ inner ℝ v (w j)
    v = c 0 • w 0 + c 1 • w 1 := by
  intro c
  rcases (Finsupp.mem_span_range_iff_exists_finsupp).mp hv with ⟨a, ha⟩
  have ha' : a 0 • w 0 + a 1 • w 1 = v := by simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using ha
  have hdet : IsUnit I.det := by
    have hIeq : I = Matrix.gram ℝ w := by ext i j; exact hI i j
    rw [hIeq]
    exact (Matrix.posDef_gram_iff_linearIndependent.mpr hli).det_pos.ne'.isUnit
  have hmul : I *ᵥ (fun i ↦ a i) = fun j ↦ inner ℝ v (w j) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hIsym.apply 0 j, hIsym.apply 1 j, hI 0 j, hI 1 j, ← ha']
    simp only [inner_add_left, real_inner_smul_left]
    ring
  have hca : c = fun i ↦ a i := by
    change I⁻¹ *ᵥ (fun j ↦ inner ℝ v (w j)) = fun i ↦ a i
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [hca, ha']

/-- Frame expansion `∂_i x(q) = ∑_j Λ_Ω(i, j) w_j(q)` on a tangent moving base. -/
theorem IsTangentMovingBaseOn.paramTangent_eq_sum_base {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U) (i : Fin 2) :
    ParametricSurface.paramTangent x q i =
      tmbLambda x w q i 0 • w q 0 + tmbLambda x w q i 1 • w q 1 := by
  have hmem : ParametricSurface.paramTangent x q i ∈ Submodule.span ℝ (Set.range (w q)) := by
    fin_cases i
    · exact (hw.2.2.2 q hq).2.1
    · exact (hw.2.2.2 q hq).2.2
  have hexp := eq_coord_expansion_of_mem_span (hw.linearIndependent hq) (tmbFirstForm w q)
    (fun _ _ ↦ rfl) (tmbFirstForm_isSymm w q) hmem
  have hinv_sym := tmbFirstForm_inv_isSymm w q
  have h0 : (tmbFirstForm w q)⁻¹ 0 0 * inner ℝ (ParametricSurface.paramTangent x q i) (w q 0) +
      (tmbFirstForm w q)⁻¹ 0 1 * inner ℝ (ParametricSurface.paramTangent x q i) (w q 1) =
      tmbLambda x w q i 0 := by
    simp only [tmbLambda_def, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
    rw [hinv_sym.apply 0 0, hinv_sym.apply 1 0]
    ring
  have h1 : (tmbFirstForm w q)⁻¹ 1 0 * inner ℝ (ParametricSurface.paramTangent x q i) (w q 0) +
      (tmbFirstForm w q)⁻¹ 1 1 * inner ℝ (ParametricSurface.paramTangent x q i) (w q 1) =
      tmbLambda x w q i 1 := by
    simp only [tmbLambda_def, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
    rw [hinv_sym.apply 0 1, hinv_sym.apply 1 1]
    ring
  simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1] using hexp

/-- Frame expansion `∂_i n(q) = ∑_j μ_Ω(i, j) w_j(q)` on a tangent moving base. -/
theorem IsTangentMovingBaseOn.paramTangent_tmbNormal_eq_sum_base {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²}
    (hq : q ∈ U) (i : Fin 2) :
    ParametricSurface.paramTangent (tmbNormal w) q i =
      tmbMu w q i 0 • w q 0 + tmbMu w q i 1 • w q 1 := by
  have hnd : DifferentiableAt ℝ (tmbNormal w) q :=
    (hw.contDiffOn_tmbNormal.contDiffAt (hw.isOpen.mem_nhds hq)).differentiableAt (by simp)
  have horth : inner ℝ (ParametricSurface.paramTangent (tmbNormal w) q i) (tmbNormal w q) = 0 := by
    have hnorm : (fun r ↦ inner ℝ (tmbNormal w r) (tmbNormal w r)) =ᶠ[𝓝 q] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (hw.isOpen.mem_nhds hq) fun r hr ↦ by
        dsimp only; rw [real_inner_self_eq_norm_sq, hw.norm_tmbNormal_eq_one hr, one_pow]
    have h0 : fderiv ℝ (fun r ↦ inner ℝ (tmbNormal w r) (tmbNormal w r)) q
        (EuclideanSpace.single i 1) = 0 := by rw [hnorm.fderiv_eq]; simp
    have h1 : fderiv ℝ (fun r ↦ inner ℝ (tmbNormal w r) (tmbNormal w r)) q
        (EuclideanSpace.single i 1) =
        inner ℝ (tmbNormal w q) (ParametricSurface.paramTangent (tmbNormal w) q i) +
          inner ℝ (ParametricSurface.paramTangent (tmbNormal w) q i) (tmbNormal w q) := by
      rw [(hnd.hasFDerivAt.inner ℝ hnd.hasFDerivAt).fderiv]; rfl
    rw [h1,
      real_inner_comm (ParametricSurface.paramTangent (tmbNormal w) q i) (tmbNormal w q)] at h0
    linarith
  have hn0 : inner ℝ (tmbNormal w q) (w q 0) = 0 := by
    rw [real_inner_comm]; exact inner_base_tmbNormal w q 0
  have hn1 : inner ℝ (tmbNormal w q) (w q 1) = 0 := by
    rw [real_inner_comm]; exact inner_base_tmbNormal w q 1
  have hspan : Submodule.span ℝ (Set.range ![w q 0, w q 1, tmbNormal w q]) = ⊤ := by
    have hli3 : LinearIndependent ℝ ![w q 0, w q 1, tmbNormal w q] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hce : c 0 • w q 0 + c 1 • w q 1 + c 2 • tmbNormal w q = 0 := by
        simpa [Fin.sum_univ_three] using hc
      have hc2 : c 2 = 0 := by
        have hcn := congrArg (inner ℝ (tmbNormal w q)) hce
        rw [inner_zero_right, inner_add_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_right, hn0, hn1,
          real_inner_self_eq_norm_sq, hw.norm_tmbNormal_eq_one hq, one_pow] at hcn
        linarith
      have hc01 := Fintype.linearIndependent_iff.mp (hw.linearIndependent hq) ![c 0, c 1] (by
        simpa [Fin.sum_univ_two, hc2] using hce)
      intro k; fin_cases k <;> [exact hc01 0; exact hc01 1; exact hc2]
    exact hli3.span_eq_top_of_card_eq_finrank (by simp)
  have hmem :
      ParametricSurface.paramTangent (tmbNormal w) q i ∈ Submodule.span ℝ (Set.range (w q)) := by
    have hin : ParametricSurface.paramTangent (tmbNormal w) q i ∈
        Submodule.span ℝ (Set.range ![w q 0, w q 1, tmbNormal w q]) := by rw [hspan]; trivial
    rcases (Finsupp.mem_span_range_iff_exists_finsupp).mp hin with ⟨c, hc⟩
    have hce : c 0 • w q 0 + c 1 • w q 1 + c 2 • tmbNormal w q =
        ParametricSurface.paramTangent (tmbNormal w) q i := by
      simpa [Finsupp.sum_fintype, Fin.sum_univ_three] using hc
    have hc2 : c 2 = 0 := by
      have horth' : inner ℝ (tmbNormal w q) (ParametricSurface.paramTangent (tmbNormal w) q i) =
          0 := by rw [real_inner_comm]; exact horth
      have hcn := congrArg (inner ℝ (tmbNormal w q)) hce
      rw [inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, hn0, hn1, horth',
        real_inner_self_eq_norm_sq, hw.norm_tmbNormal_eq_one hq, one_pow] at hcn
      linarith
    rw [hc2, zero_smul, add_zero] at hce
    exact Finsupp.mem_span_range_iff_exists_finsupp.mpr
      ⟨Finsupp.equivFunOnFinite.symm ![c 0, c 1], by
        simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hce⟩
  have hexp := eq_coord_expansion_of_mem_span (hw.linearIndependent hq) (tmbFirstForm w q)
    (fun _ _ ↦ rfl) (tmbFirstForm_isSymm w q) hmem
  have hinv_sym := tmbFirstForm_inv_isSymm w q
  have h0 : (tmbFirstForm w q)⁻¹ 0 0 *
        inner ℝ (ParametricSurface.paramTangent (tmbNormal w) q i) (w q 0) +
      (tmbFirstForm w q)⁻¹ 0 1 *
        inner ℝ (ParametricSurface.paramTangent (tmbNormal w) q i) (w q 1) =
      tmbMu w q i 0 := by
    simp only [tmbMu_def, tmbSecondForm_apply, Matrix.mul_apply, Matrix.neg_apply,
      Matrix.transpose_apply, Fin.sum_univ_two]
    rw [hinv_sym.apply 0 0, hinv_sym.apply 1 0, real_inner_comm (w q 0), real_inner_comm (w q 1)]
    ring
  have h1 : (tmbFirstForm w q)⁻¹ 1 0 *
        inner ℝ (ParametricSurface.paramTangent (tmbNormal w) q i) (w q 0) +
      (tmbFirstForm w q)⁻¹ 1 1 *
        inner ℝ (ParametricSurface.paramTangent (tmbNormal w) q i) (w q 1) =
      tmbMu w q i 1 := by
    simp only [tmbMu_def, tmbSecondForm_apply, Matrix.mul_apply, Matrix.neg_apply,
      Matrix.transpose_apply, Fin.sum_univ_two]
    rw [hinv_sym.apply 0 1, hinv_sym.apply 1 1, real_inner_comm (w q 0), real_inner_comm (w q 1)]
    ring
  simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1] using hexp

/-- **Fundamental form decomposition**: `I = Λ_Ω I_Ω Λ_Ωᵀ` and `II = Λ_Ω II_Ω`. -/
theorem IsTangentMovingBaseOn.firstFundForm_eq {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U) :
    ParametricSurface.firstFundForm x q =
      tmbLambda x w q * tmbFirstForm w q * (tmbLambda x w q)ᵀ := by
  ext i j
  rw [ParametricSurface.firstFundForm_apply, hw.paramTangent_eq_sum_base hq i,
    hw.paramTangent_eq_sum_base hq j]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, tmbFirstForm_apply, Fin.sum_univ_two,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

theorem IsTangentMovingBaseOn.secondFundForm_eq {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U) :
    tmbSurfaceSecondForm x w q = tmbLambda x w q * tmbSecondForm w q := by
  ext i j
  rw [tmbSurfaceSecondForm, Matrix.of_apply, hw.paramTangent_eq_sum_base hq i]
  simp only [Matrix.mul_apply, tmbSecondForm_apply, Fin.sum_univ_two, inner_add_left,
    real_inner_smul_left]
  ring

/-- Frame identity `I_Ω * μ_Ωᵀ = -II_Ω`, following from `μ_Ω = -II_Ωᵀ I_Ω⁻¹` and symmetry of
`I_Ω`. -/
theorem IsTangentMovingBaseOn.tmbFirstForm_mul_tmbMu_transpose {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²}
    (hq : q ∈ U) :
    tmbFirstForm w q * (tmbMu w q)ᵀ = -tmbSecondForm w q := by
  have hdet := hw.isUnit_tmbFirstForm_det hq
  rw [tmbMu_def, Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, (tmbFirstForm_isSymm w q).eq, ← Matrix.mul_assoc,
    Matrix.mul_neg, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- The surface second fundamental form `tmbSurfaceSecondForm x w q` is symmetric on `C²` points. -/
theorem IsTangentMovingBaseOn.tmbSurfaceSecondForm_isSymm {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U) :
    (tmbSurfaceSecondForm x w q).IsSymm := by
  have hxd := (hw.contDiffOn_surface.contDiffAt (hw.isOpen.mem_nhds hq)).of_le (m := 2) (by simp)
  have hnd : ContDiffAt ℝ 1 (tmbNormal w) q :=
    (hw.contDiffOn_tmbNormal.contDiffAt (hw.isOpen.mem_nhds hq)).of_le (by simp)
  have hfn := hw.isFrontalOn
  ext i j
  simp only [Matrix.transpose_apply, tmbSurfaceSecondForm, Matrix.of_apply]
  have horth_eq (a b : Fin 2) :
      inner ℝ (ParametricSurface.paramTangent x q b)
        (ParametricSurface.paramTangent (tmbNormal w) q a) =
        -inner ℝ (ParametricSurface.paramSecondDeriv x q a b) (tmbNormal w q) := by
    have hzero : (fun r ↦ inner ℝ (ParametricSurface.paramTangent x r b) (tmbNormal w r)) =ᶠ[𝓝 q]
        fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hw.isOpen.mem_nhds hq) fun r hr ↦ by
        fin_cases b
        · simpa [partialU_eq_paramTangent] using hfn.inner_partialU_normal hr
        · simpa [partialV_eq_paramTangent] using hfn.inner_partialV_normal hr
    have hpd : DifferentiableAt ℝ (fun r ↦ ParametricSurface.paramTangent x r b) q :=
      ((hw.contDiffOn_surface.contDiffAt (hw.isOpen.mem_nhds hq)).fderiv_right (m := 1)
        (by simp) |>.clm_apply contDiffAt_const).differentiableAt (by simp)
    have hnd1 : DifferentiableAt ℝ (tmbNormal w) q := hnd.differentiableAt (by simp)
    have h0 : fderiv ℝ (fun r ↦ inner ℝ (ParametricSurface.paramTangent x r b) (tmbNormal w r)) q
        (EuclideanSpace.single a 1) = 0 := by rw [hzero.fderiv_eq]; simp
    have h1 : fderiv ℝ (fun r ↦ inner ℝ (ParametricSurface.paramTangent x r b) (tmbNormal w r)) q
        (EuclideanSpace.single a 1) =
        inner ℝ (ParametricSurface.paramTangent x q b)
          (ParametricSurface.paramTangent (tmbNormal w) q a) +
        inner ℝ (ParametricSurface.paramSecondDeriv x q a b) (tmbNormal w q) := by
      rw [(hpd.hasFDerivAt.inner ℝ hnd1.hasFDerivAt).fderiv]; rfl
    linarith
  rw [horth_eq i j, horth_eq j i, ParametricSurface.paramSecondDeriv_comm hxd j i]

/-- **Normal cross-product factorization**: `∂_0 x × ∂_1 x = λ_Ω • (w₀ × w₁)` on `U`. -/
theorem IsTangentMovingBaseOn.normalCross_eq_tmbDensity_smul {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²}
    (hq : q ∈ U) :
    ParametricSurface.normalCross x q = tmbDensity x w q • tmbCross w q := by
  rw [ParametricSurface.normalCross_def, hw.paramTangent_eq_sum_base hq 0,
    hw.paramTangent_eq_sum_base hq 1, tmbCross_def, cross3_def, tmbDensity_def, Matrix.det_fin_two]
  ext k; fin_cases k <;> simp [cross_apply] <;> ring

/-- **Area density bridge**: `signedAreaDensity x (tmbNormal w) q = λ_Ω(q) * ‖w₀ × w₁‖`. -/
theorem IsTangentMovingBaseOn.signedAreaDensity_eq {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U) :
    signedAreaDensity x (tmbNormal w) q = tmbDensity x w q * ‖tmbCross w q‖ := by
  have hnc : cross3 (partialU x q) (partialV x q) = tmbDensity x w q • tmbCross w q := by
    rw [partialU_eq_paramTangent, partialV_eq_paramTangent, cross3_def,
      ← ParametricSurface.normalCross_def]
    exact hw.normalCross_eq_tmbDensity_smul hq
  rw [signedAreaDensity_def, tripleProduct3_eq_inner_cross3_left, hnc, tmbNormal_def,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hne : ‖tmbCross w q‖ ≠ 0 := norm_ne_zero_iff.mpr (hw.tmbCross_ne_zero hq)
  field_simp [hne]

/-- `signedAreaDensity x (tmbNormal w) q = 0` iff `tmbDensity x w q = 0`, and they have the same
strict sign on `U`. -/
theorem IsTangentMovingBaseOn.signedAreaDensity_eq_zero_iff {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²}
    (hq : q ∈ U) :
    signedAreaDensity x (tmbNormal w) q = 0 ↔ tmbDensity x w q = 0 := by
  rw [hw.signedAreaDensity_eq hq, mul_eq_zero, norm_eq_zero, or_iff_left (hw.tmbCross_ne_zero hq)]

/-- Bridge to `ParametricSurface.unitNormal`: when `λ_Ω > 0`, `unitNormal x q = tmbNormal w q`;
when `λ_Ω < 0`, `unitNormal x q = -tmbNormal w q`. -/
theorem IsTangentMovingBaseOn.unitNormal_eq_of_tmbDensity_pos {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²}
    (hq : q ∈ U) (hpos : 0 < tmbDensity x w q) :
    ParametricSurface.unitNormal x q = tmbNormal w q := by
  rw [ParametricSurface.unitNormal_def, hw.normalCross_eq_tmbDensity_smul hq, tmbNormal_def,
    norm_smul, Real.norm_eq_abs, abs_of_pos hpos, mul_inv, smul_smul, mul_assoc,
    mul_comm ‖tmbCross w q‖⁻¹, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

theorem IsTangentMovingBaseOn.unitNormal_eq_neg_of_tmbDensity_neg {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²}
    (hq : q ∈ U) (hneg : tmbDensity x w q < 0) :
    ParametricSurface.unitNormal x q = -tmbNormal w q := by
  rw [ParametricSurface.unitNormal_def, hw.normalCross_eq_tmbDensity_smul hq, tmbNormal_def,
    norm_smul, Real.norm_eq_abs, abs_of_neg hneg, mul_inv, inv_neg, neg_mul, neg_smul,
    smul_smul, mul_assoc, mul_comm ‖tmbCross w q‖⁻¹, ← mul_assoc, inv_mul_cancel₀ hneg.ne, one_mul]

/-- Smoothness of `tmbFirstForm`, `tmbSecondForm`, `tmbLambda`, `tmbMu`, `tmbWeingarten`,
`tmbDensity`, `tmbRelCurv`, `tmbRelMeanCurv` on `U`. -/
theorem IsTangentMovingBaseOn.contDiffOn_tmbFirstForm_entry {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun q ↦ tmbFirstForm w q i j) U := fun _ hq ↦
  ((contDiffAt_eval_base hw.isOpen hq hw.contDiffOn_base i).inner ℝ
    (contDiffAt_eval_base hw.isOpen hq hw.contDiffOn_base j)).contDiffWithinAt

theorem IsTangentMovingBaseOn.contDiffOn_tmbSecondForm_entry {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun q ↦ tmbSecondForm w q i j) U := fun q hq ↦ by
  have hi := contDiffAt_eval_base hw.isOpen hq hw.contDiffOn_base i
  have hdn : ContDiffAt ℝ ∞ (fun r ↦ ParametricSurface.paramTangent (tmbNormal w) r j) q :=
    ((hw.contDiffOn_tmbNormal.contDiffAt (hw.isOpen.mem_nhds hq)).fderiv_right
      (by simp)).clm_apply contDiffAt_const
  exact (hi.inner ℝ hdn).neg.contDiffWithinAt

private lemma contDiffAt_inv_fin2_entry {A : ℝ² → Matrix (Fin 2) (Fin 2) ℝ} {q : ℝ²}
    (hA : ∀ a b : Fin 2, ContDiffAt ℝ ∞ (fun r ↦ A r a b) q) (hdet : (A q).det ≠ 0)
    (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun r ↦ (A r)⁻¹ i j) q := by
  have hD : ContDiffAt ℝ ∞ (fun r ↦ (A r).det) q := by
    simp_rw [Matrix.det_fin_two]
    exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))
  have hadj (a b : Fin 2) : ContDiffAt ℝ ∞ (fun r ↦ (A r).adjugate a b) q := by
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one]
    · exact hA 1 1
    · exact (hA 0 1).neg
    · exact (hA 1 0).neg
    · exact hA 0 0
  have heq : (fun r ↦ (A r)⁻¹ i j) = fun r ↦ ((A r).det)⁻¹ * (A r).adjugate i j := by
    funext r
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact (hD.inv hdet).mul (hadj i j)

theorem IsTangentMovingBaseOn.contDiffOn_tmbLambda_entry {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun q ↦ tmbLambda x w q i j) U := fun q hq ↦ by
  have hI : ∀ a b : Fin 2, ContDiffAt ℝ ∞ (fun r ↦ tmbFirstForm w r a b) q :=
    fun a b ↦ (hw.contDiffOn_tmbFirstForm_entry a b).contDiffAt (hw.isOpen.mem_nhds hq)
  have hinv := contDiffAt_inv_fin2_entry hI (hw.isUnit_tmbFirstForm_det hq).ne_zero
  have hdx (a b : Fin 2) : ContDiffAt ℝ ∞ (fun r ↦
      inner ℝ (ParametricSurface.paramTangent x r a) (w r b)) q :=
    (((hw.contDiffOn_surface.contDiffAt (hw.isOpen.mem_nhds hq)).fderiv_right
      (by simp)).clm_apply contDiffAt_const).inner ℝ
      (contDiffAt_eval_base hw.isOpen hq hw.contDiffOn_base b)
  simp only [tmbLambda_def, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
  exact (((hdx i 0).mul (hinv 0 j)).add ((hdx i 1).mul (hinv 1 j))).contDiffWithinAt

theorem IsTangentMovingBaseOn.contDiffOn_tmbMu_entry {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun q ↦ tmbMu w q i j) U := fun q hq ↦ by
  have hI : ∀ a b : Fin 2, ContDiffAt ℝ ∞ (fun r ↦ tmbFirstForm w r a b) q :=
    fun a b ↦ (hw.contDiffOn_tmbFirstForm_entry a b).contDiffAt (hw.isOpen.mem_nhds hq)
  have hII : ∀ a b : Fin 2, ContDiffAt ℝ ∞ (fun r ↦ tmbSecondForm w r a b) q :=
    fun a b ↦ (hw.contDiffOn_tmbSecondForm_entry a b).contDiffAt (hw.isOpen.mem_nhds hq)
  have hinv := contDiffAt_inv_fin2_entry hI (hw.isUnit_tmbFirstForm_det hq).ne_zero
  simp only [tmbMu_def, Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply,
    Fin.sum_univ_two]
  exact (((hII 0 i).neg.mul (hinv 0 j)).add ((hII 1 i).neg.mul (hinv 1 j))).contDiffWithinAt

theorem IsTangentMovingBaseOn.contDiffOn_tmbDensity {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) :
    ContDiffOn ℝ ∞ (tmbDensity x w) U := by
  have heq : tmbDensity x w = fun q ↦
      tmbLambda x w q 0 0 * tmbLambda x w q 1 1 -
        tmbLambda x w q 0 1 * tmbLambda x w q 1 0 := by
    funext q; simp [tmbDensity_def, Matrix.det_fin_two]
  rw [heq]
  exact ((hw.contDiffOn_tmbLambda_entry 0 0).mul (hw.contDiffOn_tmbLambda_entry 1 1)).sub
    ((hw.contDiffOn_tmbLambda_entry 0 1).mul (hw.contDiffOn_tmbLambda_entry 1 0))

theorem IsTangentMovingBaseOn.contDiffOn_tmbRelCurv {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) :
    ContDiffOn ℝ ∞ (tmbRelCurv w) U := by
  have heq : tmbRelCurv w = fun q ↦
      tmbMu w q 0 0 * tmbMu w q 1 1 - tmbMu w q 0 1 * tmbMu w q 1 0 := by
    funext q; simp [tmbRelCurv_def, Matrix.det_fin_two]
  rw [heq]
  exact ((hw.contDiffOn_tmbMu_entry 0 0).mul (hw.contDiffOn_tmbMu_entry 1 1)).sub
    ((hw.contDiffOn_tmbMu_entry 0 1).mul (hw.contDiffOn_tmbMu_entry 1 0))

theorem IsTangentMovingBaseOn.contDiffOn_tmbWeingarten_entry {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun q ↦ tmbWeingarten x w q i j) U := fun q hq ↦ by
  have hM : ∀ a b : Fin 2, ContDiffAt ℝ ∞ (fun r ↦ tmbMu w r a b) q :=
    fun a b ↦ (hw.contDiffOn_tmbMu_entry a b).contDiffAt (hw.isOpen.mem_nhds hq)
  have hL : ∀ a b : Fin 2, ContDiffAt ℝ ∞ (fun r ↦ tmbLambda x w r a b) q :=
    fun a b ↦ (hw.contDiffOn_tmbLambda_entry a b).contDiffAt (hw.isOpen.mem_nhds hq)
  have hadj (a b : Fin 2) : ContDiffAt ℝ ∞ (fun r ↦ (tmbLambda x w r).adjugate a b) q := by
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one]
    · exact hL 1 1
    · exact (hL 0 1).neg
    · exact (hL 1 0).neg
    · exact hL 0 0
  simp only [tmbWeingarten_def, Matrix.mul_apply, Fin.sum_univ_two]
  exact (((hM i 0).mul (hadj 0 j)).add ((hM i 1).mul (hadj 1 j))).contDiffWithinAt

theorem IsTangentMovingBaseOn.contDiffOn_tmbRelMeanCurv {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) :
    ContDiffOn ℝ ∞ (tmbRelMeanCurv x w) U := by
  have heq : tmbRelMeanCurv x w = fun q ↦
      -(1 / 2 : ℝ) * (tmbWeingarten x w q 0 0 + tmbWeingarten x w q 1 1) := by
    funext q; simp [tmbRelMeanCurv_def, Matrix.trace_fin_two]
  rw [heq]
  exact contDiffOn_const.mul
    ((hw.contDiffOn_tmbWeingarten_entry 0 0).add (hw.contDiffOn_tmbWeingarten_entry 1 1))

/-- Global `$I$-self-adjointness` identity on `U`: `α_Ω * I = -λ_Ω • II`, valid at both regular
and singular points. -/
theorem IsTangentMovingBaseOn.tmbWeingarten_mul_firstFundForm_eq {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²}
    (hq : q ∈ U) :
    tmbWeingarten x w q * ParametricSurface.firstFundForm x q =
      -(tmbDensity x w q) • tmbSurfaceSecondForm x w q := by
  have hIΩ : IsUnit (tmbFirstForm w q).det := hw.isUnit_tmbFirstForm_det hq
  have hLadj : (tmbLambda x w q).adjugate * tmbLambda x w q =
      tmbDensity x w q • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [tmbDensity_def, Matrix.adjugate_mul]
  rw [tmbWeingarten_def, tmbMu_def, hw.firstFundForm_eq hq]
  calc
    -(tmbSecondForm w q)ᵀ * (tmbFirstForm w q)⁻¹ * (tmbLambda x w q).adjugate *
        (tmbLambda x w q * tmbFirstForm w q * (tmbLambda x w q)ᵀ)
      = -(tmbSecondForm w q)ᵀ * ((tmbFirstForm w q)⁻¹ *
          (((tmbLambda x w q).adjugate * tmbLambda x w q) * tmbFirstForm w q)) *
          (tmbLambda x w q)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = -(tmbDensity x w q) • ((tmbSecondForm w q)ᵀ * (tmbLambda x w q)ᵀ) := by
        rw [hLadj]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
          Matrix.nonsing_inv_mul _ hIΩ, neg_mul, neg_smul]
    _ = -(tmbDensity x w q) • tmbSurfaceSecondForm x w q := by
        rw [← Matrix.transpose_mul, ← hw.secondFundForm_eq hq,
          (hw.tmbSurfaceSecondForm_isSymm hq).eq]

/-- The relative Weingarten matrix `α_Ω` is `I`-self-adjoint everywhere on `U`:
`(α_Ω * I).IsSymm` (equivalently `α_Ω * I = I * α_Ωᵀ`). -/
theorem IsTangentMovingBaseOn.tmbWeingarten_mul_firstFundForm_isSymm {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²}
    (hq : q ∈ U) :
    (tmbWeingarten x w q * ParametricSurface.firstFundForm x q).IsSymm := by
  rw [hw.tmbWeingarten_mul_firstFundForm_eq hq]
  exact (hw.tmbSurfaceSecondForm_isSymm hq).smul (-tmbDensity x w q)

/-- **Regular-point Weingarten identity**: when `tmbDensity x w q ≠ 0`,
`α_Ω = λ_Ω • α`, `K_Ω = λ_Ω * K`, and `H_Ω = λ_Ω * H`.
Note: in general `α_Ω` itself is `I`-self-adjoint (so `(α_Ω * I).IsSymm`), not symmetric in
matrix entries when `I` and `II` do not commute. -/
theorem IsTangentMovingBaseOn.tmbWeingarten_eq_smul_of_tmbDensity_ne_zero {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²}
    (hq : q ∈ U) (hlam : tmbDensity x w q ≠ 0) :
    tmbWeingarten x w q = tmbDensity x w q • tmbSurfaceWeingarten x w q := by
  have hL : IsUnit (tmbLambda x w q).det := hlam.isUnit
  have hLT : IsUnit (tmbLambda x w q)ᵀ.det := by rwa [Matrix.det_transpose]
  have hIΩ : IsUnit (tmbFirstForm w q).det := hw.isUnit_tmbFirstForm_det hq
  have hIs : ParametricSurface.firstFundForm x q =
      tmbLambda x w q * tmbFirstForm w q * (tmbLambda x w q)ᵀ := hw.firstFundForm_eq hq
  have hIIs : tmbSurfaceSecondForm x w q = tmbLambda x w q * tmbSecondForm w q :=
    hw.secondFundForm_eq hq
  have hIinv : (ParametricSurface.firstFundForm x q)⁻¹ =
      (tmbLambda x w q)ᵀ⁻¹ * (tmbFirstForm w q)⁻¹ * (tmbLambda x w q)⁻¹ := by
    rw [hIs]
    refine Matrix.inv_eq_left_inv ?_
    calc
      ((tmbLambda x w q)ᵀ⁻¹ * (tmbFirstForm w q)⁻¹ * (tmbLambda x w q)⁻¹) *
          (tmbLambda x w q * tmbFirstForm w q * (tmbLambda x w q)ᵀ)
        = (tmbLambda x w q)ᵀ⁻¹ * ((tmbFirstForm w q)⁻¹ *
            (((tmbLambda x w q)⁻¹ * tmbLambda x w q) * tmbFirstForm w q)) * (tmbLambda x w q)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = (tmbLambda x w q)ᵀ⁻¹ * ((tmbFirstForm w q)⁻¹ * tmbFirstForm w q) *
            (tmbLambda x w q)ᵀ := by
          rw [Matrix.nonsing_inv_mul _ hL, Matrix.one_mul]
      _ = (tmbLambda x w q)ᵀ⁻¹ * (tmbLambda x w q)ᵀ := by
          rw [Matrix.nonsing_inv_mul _ hIΩ, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul _ hLT
  have hW : tmbSurfaceWeingarten x w q = tmbMu w q * (tmbLambda x w q)⁻¹ := by
    rw [tmbSurfaceWeingarten, hIIs, Matrix.transpose_mul, Matrix.neg_mul, hIinv, tmbMu_def]
    calc
      -((tmbSecondForm w q)ᵀ * (tmbLambda x w q)ᵀ *
          ((tmbLambda x w q)ᵀ⁻¹ * (tmbFirstForm w q)⁻¹ * (tmbLambda x w q)⁻¹))
        = -(tmbSecondForm w q)ᵀ * (((tmbLambda x w q)ᵀ * (tmbLambda x w q)ᵀ⁻¹) *
            (tmbFirstForm w q)⁻¹) * (tmbLambda x w q)⁻¹ := by
          simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(tmbSecondForm w q)ᵀ * (tmbFirstForm w q)⁻¹ * (tmbLambda x w q)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hLT, Matrix.one_mul]
  rw [hW, tmbWeingarten_def, Matrix.inv_def, Ring.inverse_eq_inv,
    Matrix.mul_smul, smul_smul, ← tmbDensity_def, mul_inv_cancel₀ hlam, one_smul]

theorem IsTangentMovingBaseOn.tmbRelCurv_eq_mul_of_tmbDensity_ne_zero {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²}
    (hq : q ∈ U) (hlam : tmbDensity x w q ≠ 0) :
    tmbRelCurv w q = tmbDensity x w q * tmbGaussCurv x w q := by
  have heq := congrArg Matrix.det (hw.tmbWeingarten_eq_smul_of_tmbDensity_ne_zero hq hlam)
  rw [tmbWeingarten_def, Matrix.det_mul, Matrix.det_adjugate, Fintype.card_fin, pow_one,
    ← tmbDensity_def, ← tmbRelCurv_def, Matrix.det_smul, Fintype.card_fin, ← tmbGaussCurv,
    sq] at heq
  exact mul_left_cancel₀ hlam (by linear_combination heq)

theorem IsTangentMovingBaseOn.tmbRelMeanCurv_eq_mul_of_tmbDensity_ne_zero {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²}
    (hq : q ∈ U) (hlam : tmbDensity x w q ≠ 0) :
    tmbRelMeanCurv x w q = tmbDensity x w q * tmbMeanCurv x w q := by
  rw [tmbRelMeanCurv_def, tmbMeanCurv, hw.tmbWeingarten_eq_smul_of_tmbDensity_ne_zero hq hlam,
    Matrix.trace_smul, smul_eq_mul]
  ring

/-- On any regular point `q ∈ U` (`λ_Ω(q) ≠ 0`), `tmbGaussCurv` and `tmbMeanCurv` match
`ParametricSurface.gaussCurvature` and `ParametricSurface.meanCurvature` (up to `sgn λ_Ω`). -/
theorem IsTangentMovingBaseOn.tmbMeanCurv_eq_unitNormal {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U)
    (hlam : tmbDensity x w q ≠ 0) :
    tmbGaussCurv x w q = ParametricSurface.gaussCurvature x q ∧
      tmbMeanCurv x w q =
        if 0 < tmbDensity x w q then ParametricSurface.meanCurvature x q
        else -ParametricSurface.meanCurvature x q := by
  have hσ2 : ContDiffAt ℝ 2 x q :=
    (hw.contDiffOn_surface.contDiffAt (hw.isOpen.mem_nhds hq)).of_le (by simp)
  have hII_eq (s : ℝ) (hs : ParametricSurface.unitNormal x =ᶠ[𝓝 q] fun r ↦ s • tmbNormal w r) :
      ParametricSurface.secondFundFormMat x q = s • tmbSurfaceSecondForm x w q := by
    ext i j
    rw [ParametricSurface.secondFundFormMat_apply, Matrix.smul_apply, tmbSurfaceSecondForm,
      Matrix.of_apply, smul_eq_mul]
    have horth : (fun r ↦ inner ℝ (ParametricSurface.paramTangent x r i)
        (ParametricSurface.unitNormal x r)) =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) :=
      Eventually.of_forall fun r ↦ ParametricSurface.inner_paramTangent_unitNormal x r i
    have hpd : DifferentiableAt ℝ (fun r ↦ ParametricSurface.paramTangent x r i) q :=
      ((hw.contDiffOn_surface.contDiffAt (hw.isOpen.mem_nhds hq)).fderiv_right (m := 1)
        (by simp) |>.clm_apply contDiffAt_const).differentiableAt (by simp)
    have hnd : DifferentiableAt ℝ (ParametricSurface.unitNormal x) q := by
      have hnc : ParametricSurface.normalCross x q ≠ 0 := by
        rw [hw.normalCross_eq_tmbDensity_smul hq]; exact smul_ne_zero hlam (hw.tmbCross_ne_zero hq)
      have hcr : ContDiffAt ℝ ∞ (ParametricSurface.normalCross x) q := by
        have h0 : ContDiffAt ℝ ∞ (fun r ↦ ParametricSurface.paramTangent x r 0) q :=
          ((hw.contDiffOn_surface.contDiffAt (hw.isOpen.mem_nhds hq)).fderiv_right
            (by simp)).clm_apply contDiffAt_const
        have h1 : ContDiffAt ℝ ∞ (fun r ↦ ParametricSurface.paramTangent x r 1) q :=
          ((hw.contDiffOn_surface.contDiffAt (hw.isOpen.mem_nhds hq)).fderiv_right
            (by simp)).clm_apply contDiffAt_const
        have hnc_eq : ParametricSurface.normalCross x = fun r ↦
            cross3 (ParametricSurface.paramTangent x r 0)
              (ParametricSurface.paramTangent x r 1) :=
          funext fun r ↦ by rw [ParametricSurface.normalCross_def, cross3_def]
        rw [hnc_eq]
        exact contDiffAt_cross3_tmb h0 h1
      have hnsq : ContDiffAt ℝ ∞ (fun r ↦ ‖ParametricSurface.normalCross x r‖ ^ 2) q := by
        have heq : (fun r ↦ ‖ParametricSurface.normalCross x r‖ ^ 2) = fun r ↦
            inner ℝ (ParametricSurface.normalCross x r) (ParametricSurface.normalCross x r) :=
          funext fun r ↦ (real_inner_self_eq_norm_sq _).symm
        rw [heq]; exact hcr.inner ℝ hcr
      have hinv : ContDiffAt ℝ ∞ (fun r ↦ (√(‖ParametricSurface.normalCross x r‖ ^ 2))⁻¹) q :=
        (hnsq.sqrt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hnc)).ne').inv (by
          simp only [norm_nonneg, Real.sqrt_sq, ne_eq, norm_eq_zero]; exact hnc)
      have heq : ParametricSurface.unitNormal x = fun r ↦
          (√(‖ParametricSurface.normalCross x r‖ ^ 2))⁻¹ • ParametricSurface.normalCross x r := by
        funext r; simp [ParametricSurface.unitNormal_def, Real.sqrt_sq (norm_nonneg _)]
      exact ((hinv.smul hcr).congr_of_eventuallyEq (Eventually.of_forall fun r ↦
        congrFun heq r)).differentiableAt (by simp)
    have h0 : fderiv ℝ (fun r ↦ inner ℝ (ParametricSurface.paramTangent x r i)
        (ParametricSurface.unitNormal x r)) q (EuclideanSpace.single j 1) = 0 := by
      rw [horth.fderiv_eq]; simp
    have h1 : fderiv ℝ (fun r ↦ inner ℝ (ParametricSurface.paramTangent x r i)
        (ParametricSurface.unitNormal x r)) q (EuclideanSpace.single j 1) =
        inner ℝ (ParametricSurface.paramTangent x q i)
          (ParametricSurface.paramTangent (ParametricSurface.unitNormal x) q j) +
        inner ℝ (ParametricSurface.paramSecondDeriv x q j i)
          (ParametricSurface.unitNormal x q) := by
      rw [(hpd.hasFDerivAt.inner ℝ hnd.hasFDerivAt).fderiv]; rfl
    have hpt : ParametricSurface.paramTangent (ParametricSurface.unitNormal x) q j =
        s • ParametricSurface.paramTangent (tmbNormal w) q j := by
      rw [ParametricSurface.paramTangent_def, hs.fderiv_eq]
      have htnd : DifferentiableAt ℝ (tmbNormal w) q :=
        (hw.contDiffOn_tmbNormal.contDiffAt (hw.isOpen.mem_nhds hq)).differentiableAt (by simp)
      have hfd : fderiv ℝ (fun r ↦ s • tmbNormal w r) q = s • fderiv ℝ (tmbNormal w) q :=
        fderiv_const_smul htnd s
      rw [hfd]; rfl
    rw [ParametricSurface.paramSecondDeriv_comm hσ2 j i, hpt, real_inner_smul_right] at h1
    linarith
  have hcont_lam : ContinuousAt (tmbDensity x w) q :=
    (hw.contDiffOn_tmbDensity.contDiffAt (hw.isOpen.mem_nhds hq)).continuousAt
  rcases lt_or_gt_of_ne hlam with hneg | hpos
  · have hev : ParametricSurface.unitNormal x =ᶠ[𝓝 q] fun r ↦ (-1 : ℝ) • tmbNormal w r := by
      filter_upwards [hw.isOpen.mem_nhds hq, hcont_lam.eventually (gt_mem_nhds hneg)] with r hr hrn
      simp [hw.unitNormal_eq_neg_of_tmbDensity_neg hr hrn]
    have hII := hII_eq (-1) hev
    have hW : tmbSurfaceWeingarten x w q = -(ParametricSurface.weingartenMatrix x q)ᵀ := by
      rw [ParametricSurface.weingartenMatrix_def, Matrix.transpose_mul, Matrix.transpose_neg,
        Matrix.transpose_nonsing_inv, (ParametricSurface.firstFundForm_isSymm x q).eq,
        (ParametricSurface.secondFundFormMat_isSymm hσ2).eq, hII, neg_one_smul,
        Matrix.neg_mul, Matrix.mul_neg, neg_neg, tmbSurfaceWeingarten,
        (hw.tmbSurfaceSecondForm_isSymm hq).eq, Matrix.neg_mul]
    refine ⟨?_, ?_⟩
    · rw [tmbGaussCurv, ParametricSurface.gaussCurvature_def, hW, Matrix.det_neg, Fintype.card_fin,
        Matrix.det_transpose]
      simp
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_lt.mpr hneg.le), tmbMeanCurv,
        ParametricSurface.meanCurvature_def, hW, Matrix.trace_neg, Matrix.trace_transpose]
      ring
  · have hev : ParametricSurface.unitNormal x =ᶠ[𝓝 q] fun r ↦ (1 : ℝ) • tmbNormal w r := by
      filter_upwards [hw.isOpen.mem_nhds hq, hcont_lam.eventually (lt_mem_nhds hpos)] with r hr hrp
      simp [hw.unitNormal_eq_of_tmbDensity_pos hr hrp]
    have hII := hII_eq 1 hev
    have hW : tmbSurfaceWeingarten x w q = (ParametricSurface.weingartenMatrix x q)ᵀ := by
      rw [ParametricSurface.weingartenMatrix_def, Matrix.transpose_mul, Matrix.transpose_neg,
        Matrix.transpose_nonsing_inv, (ParametricSurface.firstFundForm_isSymm x q).eq,
        (ParametricSurface.secondFundFormMat_isSymm hσ2).eq, hII, one_smul, tmbSurfaceWeingarten,
        (hw.tmbSurfaceSecondForm_isSymm hq).eq, Matrix.mul_neg, Matrix.neg_mul]
    refine ⟨?_, ?_⟩
    · rw [tmbGaussCurv, ParametricSurface.gaussCurvature_def, hW, Matrix.det_transpose]
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hpos hn, tmbMeanCurv,
        ParametricSurface.meanCurvature_def, hW, Matrix.trace_transpose]

/-- **Unconditional nonnegativity of the relative discriminant**: `H_Ω(q)² - λ_Ω(q) K_Ω(q) ≥ 0`
at every point `q ∈ U` (even along the singular locus!). -/
theorem IsTangentMovingBaseOn.sq_tmbRelMeanCurv_sub_nonneg {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²}
    (hq : q ∈ U) :
    0 ≤ tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q := by
  by_cases hlam : tmbDensity x w q = 0
  · rw [hlam, zero_mul, sub_zero]; exact sq_nonneg _
  · have hK : tmbRelCurv w q = tmbDensity x w q * tmbGaussCurv x w q :=
      hw.tmbRelCurv_eq_mul_of_tmbDensity_ne_zero hq hlam
    have hH : tmbRelMeanCurv x w q = tmbDensity x w q * tmbMeanCurv x w q :=
      hw.tmbRelMeanCurv_eq_mul_of_tmbDensity_ne_zero hq hlam
    obtain ⟨hKeq, hHeq⟩ := hw.tmbMeanCurv_eq_unitNormal hq hlam
    have hσ2 : ContDiffAt ℝ 2 x q :=
      (hw.contDiffOn_surface.contDiffAt (hw.isOpen.mem_nhds hq)).of_le (by simp)
    have hdisc := ParametricSurface.sq_meanCurvature_sub_gaussCurvature_nonneg hσ2
    have hsq : tmbMeanCurv x w q ^ 2 = ParametricSurface.meanCurvature x q ^ 2 := by
      rw [hHeq]; split_ifs <;> ring
    rw [hH, hK, show (tmbDensity x w q * tmbMeanCurv x w q) ^ 2 -
        tmbDensity x w q * (tmbDensity x w q * tmbGaussCurv x w q) =
        tmbDensity x w q ^ 2 * (tmbMeanCurv x w q ^ 2 - tmbGaussCurv x w q) by ring,
      hsq, hKeq]
    exact mul_nonneg (sq_nonneg _) hdisc

/-- On regular points `q ∈ U` (`λ_Ω(q) ≠ 0`), `tmbRelPrincipalCurv1/2 = λ_Ω * tmbPrincipalCurv1/2`
and `tmbRelPrincipalCurv1/2` are roots of `k² - 2 H_Ω k + λ_Ω K_Ω = 0`. -/
theorem IsTangentMovingBaseOn.tmbRelPrincipalCurv_eq_mul {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²}
    (hq : q ∈ U) (hlam : tmbDensity x w q ≠ 0) :
    tmbRelPrincipalCurv1 x w q = tmbDensity x w q * tmbPrincipalCurv1 x w q ∧
      tmbRelPrincipalCurv2 x w q = tmbDensity x w q * tmbPrincipalCurv2 x w q := by
  have hK := hw.tmbRelCurv_eq_mul_of_tmbDensity_ne_zero hq hlam
  have hH := hw.tmbRelMeanCurv_eq_mul_of_tmbDensity_ne_zero hq hlam
  have hsq : √(tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q) =
      |tmbDensity x w q| * √(tmbMeanCurv x w q ^ 2 - tmbGaussCurv x w q) := by
    rw [hH, hK, show (tmbDensity x w q * tmbMeanCurv x w q) ^ 2 -
        tmbDensity x w q * (tmbDensity x w q * tmbGaussCurv x w q) =
        tmbDensity x w q ^ 2 * (tmbMeanCurv x w q ^ 2 - tmbGaussCurv x w q) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rw [tmbRelPrincipalCurv1_def, tmbRelPrincipalCurv2_def, tmbPrincipalCurv1, tmbPrincipalCurv2,
    hsq, hH]
  rcases lt_or_gt_of_ne hlam with hneg | hpos
  · rw [abs_of_neg hneg, ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_lt.mpr hneg.le),
      ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_lt.mpr hneg.le)]
    constructor <;> ring
  · rw [abs_of_pos hpos, ite_eq_left_iff.mpr fun hn ↦ absurd hpos hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd hpos hn]
    constructor <;> ring

/-- **Regular-point bridge to `ParametricSurface.principalCurvMin/Max`**:
at regular points where `λ_Ω > 0`, `tmbNormal w = unitNormal x` so `tmbPrincipalCurv1 = κ₋` and
`tmbPrincipalCurv2 = κ₊`; where `λ_Ω < 0`, `tmbNormal w = -unitNormal x` so the TMB mean curvature
is negated and `tmbPrincipalCurv1 = -κ₋`, `tmbPrincipalCurv2 = -κ₊`. -/
theorem IsTangentMovingBaseOn.tmbPrincipalCurv_eq_parametric {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²}
    (hq : q ∈ U) (hlam : tmbDensity x w q ≠ 0) :
    (0 < tmbDensity x w q →
      tmbPrincipalCurv1 x w q = ParametricSurface.principalCurvMin x q ∧
      tmbPrincipalCurv2 x w q = ParametricSurface.principalCurvMax x q) ∧
    (tmbDensity x w q < 0 →
      tmbPrincipalCurv1 x w q = -ParametricSurface.principalCurvMin x q ∧
      tmbPrincipalCurv2 x w q = -ParametricSurface.principalCurvMax x q) := by
  obtain ⟨hK, hH⟩ := hw.tmbMeanCurv_eq_unitNormal hq hlam
  rw [tmbPrincipalCurv1, tmbPrincipalCurv2, ParametricSurface.principalCurvMin_def,
    ParametricSurface.principalCurvMax_def]
  refine ⟨fun hp ↦ ?_, fun hn ↦ ?_⟩
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hp hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd hp hn, hK, hH,
      ite_eq_left_iff.mpr fun hn ↦ absurd hp hn]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_lt.mpr hn.le),
      ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_lt.mpr hn.le), hK, hH,
      ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_lt.mpr hn.le), neg_sq]
    constructor <;> ring

end FundamentalIdentities

/-! ### 3. Wave front rank characterization (`H_Ω ≠ 0` vs `H_Ω = 0, K_Ω ≠ 0`) -/

section FrontCharacterization

/-- **Kernel equality on a TMB**: for `w : ℝ²` and `q ∈ U`,
`fderiv ℝ x q v = 0 ↔ (tmbLambda x w q)ᵀ *ᵥ ofLp v = 0` and
`fderiv ℝ (tmbNormal w) q v = 0 ↔ (tmbMu w q)ᵀ *ᵥ ofLp v = 0`. -/
theorem IsTangentMovingBaseOn.fderiv_eq_zero_iff_transpose_mulVec {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²}
    (hq : q ∈ U) (v : ℝ²) :
    fderiv ℝ x q v = 0 ↔ (tmbLambda x w q)ᵀ *ᵥ ofLp v = 0 := by
  have hfx : fderiv ℝ x q v =
      ((tmbLambda x w q)ᵀ *ᵥ ofLp v) 0 • w q 0 +
      ((tmbLambda x w q)ᵀ *ᵥ ofLp v) 1 • w q 1 := by
    rw [ParametricSurface.fderiv_apply_fin_two, hw.paramTangent_eq_sum_base hq 0,
      hw.paramTangent_eq_sum_base hq 1]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two]
    module
  rw [hfx]
  refine ⟨fun h0 ↦ ?_, fun hv ↦ by simp [congrFun hv 0, congrFun hv 1]⟩
  have hcoeff := Fintype.linearIndependent_iff.mp (hw.linearIndependent hq)
    ((tmbLambda x w q)ᵀ *ᵥ ofLp v) (by simpa [Fin.sum_univ_two] using h0)
  ext i; exact hcoeff i

theorem IsTangentMovingBaseOn.fderiv_tmbNormal_eq_zero_iff_transpose_mulVec {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²}
    (hq : q ∈ U) (v : ℝ²) :
    fderiv ℝ (tmbNormal w) q v = 0 ↔ (tmbMu w q)ᵀ *ᵥ ofLp v = 0 := by
  have hfn : fderiv ℝ (tmbNormal w) q v =
      ((tmbMu w q)ᵀ *ᵥ ofLp v) 0 • w q 0 +
      ((tmbMu w q)ᵀ *ᵥ ofLp v) 1 • w q 1 := by
    rw [ParametricSurface.fderiv_apply_fin_two, hw.paramTangent_tmbNormal_eq_sum_base hq 0,
      hw.paramTangent_tmbNormal_eq_sum_base hq 1]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two]
    module
  rw [hfn]
  refine ⟨fun h0 ↦ ?_, fun hv ↦ by simp [congrFun hv 0, congrFun hv 1]⟩
  have hcoeff := Fintype.linearIndependent_iff.mp (hw.linearIndependent hq)
    ((tmbMu w q)ᵀ *ᵥ ofLp v) (by simpa [Fin.sum_univ_two] using h0)
  ext i; exact hcoeff i

/-- Trace formula for `det(Λᵀ + t μᵀ) = λ_Ω - 2 t H_Ω + t² K_Ω`. -/
theorem det_add_smul_tmbMu (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) (t : ℝ) :
    ((tmbLambda x w q)ᵀ + t • (tmbMu w q)ᵀ).det =
      tmbDensity x w q - 2 * t * tmbRelMeanCurv x w q + t ^ 2 * tmbRelCurv w q := by
  rw [← Matrix.det_transpose, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_transpose, Matrix.transpose_transpose]
  rw [tmbDensity_def, tmbRelMeanCurv_def, tmbRelCurv_def, tmbWeingarten_def]
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace_fin_two, Matrix.mul_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.sum_univ_two]
  ring

private lemma det_eq_zero_of_mulVec_eq_zero_fin2 {M : Matrix (Fin 2) (Fin 2) ℝ}
    {v : Fin 2 → ℝ} (hv : v ≠ 0) (hmv : M *ᵥ v = 0) : M.det = 0 :=
  (Matrix.exists_mulVec_eq_zero_iff).mp ⟨v, hv, hmv⟩

private lemma rank_one_front_core {A B G : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : G.PosDef) (hsym : (A * G * Bᵀ).IsSymm) (c : Fin 2 → ℝ) (hc0 : c ≠ 0)
    (hAc : Aᵀ *ᵥ c = 0) (hkerA : ∀ v : Fin 2 → ℝ, Aᵀ *ᵥ v = 0 → ∃ t : ℝ, v = t • c)
    (hAGu_zero : ∀ w : Fin 2 → ℝ, A *ᵥ w = 0 → (B * A.adjugate).trace = 0 →
      (Bᵀ *ᵥ c) ⬝ᵥ w = 0)
    (htr_zero_of_u : Bᵀ *ᵥ c = 0 → (B * A.adjugate).trace = 0) :
    ((∀ v : Fin 2 → ℝ, Aᵀ *ᵥ v = 0 → Bᵀ *ᵥ v = 0 → v = 0) ↔ (B * A.adjugate).trace ≠ 0) ∧
      ((B * A.adjugate).trace = 0 → B.det = 0) := by
  let u := Bᵀ *ᵥ c
  let w := G *ᵥ u
  have hsym_eq : A * G * Bᵀ = B * G * Aᵀ := by
    have ht := hsym.eq
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (hG.isHermitian.isSymm).eq] at ht
    simpa only [Matrix.mul_assoc] using ht.symm
  have hAGu : A *ᵥ w = 0 := by
    change A *ᵥ (G *ᵥ (Bᵀ *ᵥ c)) = 0
    have hmul : A *ᵥ (G *ᵥ (Bᵀ *ᵥ c)) = B *ᵥ (G *ᵥ (Aᵀ *ᵥ c)) := by
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hsym_eq]
    rw [hmul, hAc, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hu_iff : u = 0 ↔ (B * A.adjugate).trace = 0 := by
    refine ⟨fun hu ↦ htr_zero_of_u hu, fun htr0 ↦ ?_⟩
    have hdot0 : u ⬝ᵥ w = 0 := hAGu_zero w hAGu htr0
    by_contra hu_ne
    have hpos : 0 < dotProduct (star u) (G *ᵥ u) := Matrix.PosDef.dotProduct_mulVec_pos hG hu_ne
    simp only [star_trivial] at hpos
    change 0 < u ⬝ᵥ w at hpos
    linarith
  refine ⟨⟨fun himm htr0 ↦ hc0 (himm c hAc (hu_iff.mpr htr0)), fun htrne v hAv hBv ↦ ?_⟩,
    fun htr0 ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := hkerA v hAv
    have htu : t • u = 0 := by simpa [u, Matrix.mulVec_smul] using hBv
    rcases smul_eq_zero.mp htu with rfl | hu0
    · simp
    · exact absurd (hu_iff.mp hu0) htrne
  · rw [← Matrix.det_transpose]
    exact det_eq_zero_of_mulVec_eq_zero_fin2 hc0 (hu_iff.mpr htr0)

private lemma rank_one_front_aux_row0 {A B G : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : G.PosDef) (hsym : (A * G * Bᵀ).IsSymm) (hp0 : A 0 0 ≠ 0 ∨ A 0 1 ≠ 0)
    (s : ℝ) (hs0 : A 1 0 = s * A 0 0) (hs1 : A 1 1 = s * A 0 1) :
    ((∀ v : Fin 2 → ℝ, Aᵀ *ᵥ v = 0 → Bᵀ *ᵥ v = 0 → v = 0) ↔ (B * A.adjugate).trace ≠ 0) ∧
      ((B * A.adjugate).trace = 0 → B.det = 0) := by
  let p := A 0 0
  let q := A 0 1
  let c : Fin 2 → ℝ := ![-s, 1]
  have hc0 : c ≠ 0 := fun h ↦ by have := congrFun h 1; norm_num [c] at this
  have hAc : Aᵀ *ᵥ c = 0 := by
    ext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c, hs0, hs1] <;> ring
  have hkerA : ∀ v : Fin 2 → ℝ, Aᵀ *ᵥ v = 0 → ∃ t : ℝ, v = t • c := fun v hv ↦ by
    refine ⟨v 1, funext fun i ↦ ?_⟩
    have hv0 : A 0 0 * v 0 + A 1 0 * v 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0
    have hv1 : A 0 1 * v 0 + A 1 1 * v 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1
    rw [hs0] at hv0; rw [hs1] at hv1
    fin_cases i
    · rcases hp0 with hp | hq
      · have hzero : p * (v 0 + s * v 1) = 0 := by linear_combination hv0
        have hlin : v 0 + s * v 1 = 0 := (mul_eq_zero.mp hzero).resolve_left hp
        simp [c]; linarith
      · have hzero : q * (v 0 + s * v 1) = 0 := by linear_combination hv1
        have hlin : v 0 + s * v 1 = 0 := (mul_eq_zero.mp hzero).resolve_left hq
        simp [c]; linarith
    · simp [c]
  let u := Bᵀ *ᵥ c
  have htr : (B * A.adjugate).trace = -q * u 0 + p * u 1 := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.sum_univ_two, u, Matrix.mulVec, dotProduct, Matrix.transpose_apply, c]
    rw [hs0, hs1]; ring
  refine rank_one_front_core hG hsym c hc0 hAc hkerA (fun w hw htr0 ↦ ?_) (fun hu ↦ ?_)
  · have hw_orth : p * w 0 + q * w 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p, q] using congrFun hw 0
    have hdot : u ⬝ᵥ w = u 0 * w 0 + u 1 * w 1 := by simp [dotProduct, Fin.sum_univ_two]
    have htr' : -q * u 0 + p * u 1 = 0 := htr ▸ htr0
    rcases hp0 with hp | hq
    · have hu1 : p * u 1 = q * u 0 := by linarith
      have hpw : p * (u ⬝ᵥ w) = 0 := by
        rw [hdot]; linear_combination u 0 * hw_orth + w 1 * hu1
      exact (mul_eq_zero.mp hpw).resolve_left hp
    · have hu0 : q * u 0 = p * u 1 := by linarith
      have hqw : q * (u ⬝ᵥ w) = 0 := by
        rw [hdot]; linear_combination u 1 * hw_orth + w 0 * hu0
      exact (mul_eq_zero.mp hqw).resolve_left hq
  · rw [htr]; simp [u, hu]

private lemma rank_one_front_aux_row1 {A B G : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : G.PosDef) (hsym : (A * G * Bᵀ).IsSymm)
    (hr0 : A 0 0 = 0 ∧ A 0 1 = 0) (hr1 : A 1 0 ≠ 0 ∨ A 1 1 ≠ 0) :
    ((∀ v : Fin 2 → ℝ, Aᵀ *ᵥ v = 0 → Bᵀ *ᵥ v = 0 → v = 0) ↔ (B * A.adjugate).trace ≠ 0) ∧
      ((B * A.adjugate).trace = 0 → B.det = 0) := by
  let p := A 1 0
  let q := A 1 1
  let c : Fin 2 → ℝ := ![1, 0]
  have hc0 : c ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [c] at this
  have hAc : Aᵀ *ᵥ c = 0 := by
    ext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c, hr0.1, hr0.2]
  have hkerA : ∀ v : Fin 2 → ℝ, Aᵀ *ᵥ v = 0 → ∃ t : ℝ, v = t • c := fun v hv ↦ by
    refine ⟨v 0, funext fun i ↦ ?_⟩
    have hv0 : A 0 0 * v 0 + A 1 0 * v 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0
    have hv1 : A 0 1 * v 0 + A 1 1 * v 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1
    rw [hr0.1, zero_mul, zero_add] at hv0
    rw [hr0.2, zero_mul, zero_add] at hv1
    have hv10 : v 1 = 0 := by
      rcases hr1 with hp | hq
      · exact (mul_eq_zero.mp hv0).resolve_left hp
      · exact (mul_eq_zero.mp hv1).resolve_left hq
    fin_cases i <;> simp [c, hv10]
  let u := Bᵀ *ᵥ c
  have htr : (B * A.adjugate).trace = q * u 0 - p * u 1 := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.sum_univ_two, u, Matrix.mulVec, dotProduct, Matrix.transpose_apply, c, hr0.1, hr0.2]
    ring
  refine rank_one_front_core hG hsym c hc0 hAc hkerA (fun w hw htr0 ↦ ?_) (fun hu ↦ ?_)
  · have hw_orth : p * w 0 + q * w 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p, q] using congrFun hw 1
    have hdot : u ⬝ᵥ w = u 0 * w 0 + u 1 * w 1 := by simp [dotProduct, Fin.sum_univ_two]
    have htr' : q * u 0 - p * u 1 = 0 := htr ▸ htr0
    rcases hr1 with hp | hq
    · have hu1 : p * u 1 = q * u 0 := by linarith
      have hpw : p * (u ⬝ᵥ w) = 0 := by
        rw [hdot]; linear_combination u 0 * hw_orth + w 1 * hu1
      exact (mul_eq_zero.mp hpw).resolve_left hp
    · have hu0 : q * u 0 = p * u 1 := by linarith
      have hqw : q * (u ⬝ᵥ w) = 0 := by
        rw [hdot]; linear_combination u 1 * hw_orth + w 0 * hu0
      exact (mul_eq_zero.mp hqw).resolve_left hq
  · rw [htr]; simp [u, hu]

private lemma rank_one_front_equiv {A B G : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : G.PosDef) (hA0 : A ≠ 0) (hdA : A.det = 0) (hsym : (A * G * Bᵀ).IsSymm) :
    ((∀ v : Fin 2 → ℝ, Aᵀ *ᵥ v = 0 → Bᵀ *ᵥ v = 0 → v = 0) ↔ (B * A.adjugate).trace ≠ 0) ∧
      ((B * A.adjugate).trace = 0 → B.det = 0) := by
  by_cases hr0 : A 0 0 ≠ 0 ∨ A 0 1 ≠ 0
  · rw [Matrix.det_fin_two] at hdA
    rcases hr0 with h0 | h1
    · refine rank_one_front_aux_row0 hG hsym (Or.inl h0) (A 1 0 / A 0 0)
        (by field_simp [h0]) ?_
      field_simp [h0]; linarith
    · refine rank_one_front_aux_row0 hG hsym (Or.inr h1) (A 1 1 / A 0 1)
        ?_ (by field_simp [h1])
      field_simp [h1]; linarith
  · push Not at hr0
    have hr1 : A 1 0 ≠ 0 ∨ A 1 1 ≠ 0 := by
      by_contra h1; push Not at h1; apply hA0
      ext i j; fin_cases i <;> fin_cases j <;> [exact hr0.1; exact hr0.2; exact h1.1; exact h1.2]
    exact rank_one_front_aux_row1 hG hsym hr0 hr1

/-- **Pointwise front condition equivalence** at a singular point `q ∈ U` (`λ_Ω(q) = 0`):
1. If `fderiv ℝ x q = 0` (`Λ_Ω = 0`), then `(x, n)` is immersive at `q` iff `K_Ω(q) ≠ 0`
   (and here `H_Ω(q) = 0`).
2. If `fderiv ℝ x q ≠ 0` (rank 1), then `(x, n)` is immersive at `q` iff `H_Ω(q) ≠ 0`. -/
theorem IsTangentMovingBaseOn.legendrian_at_iff_of_tmbDensity_eq_zero {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²}
    (hq : q ∈ U) (hlam0 : tmbDensity x w q = 0) :
    (∀ v : ℝ², fderiv ℝ x q v = 0 → fderiv ℝ (tmbNormal w) q v = 0 → v = 0) ↔
      (tmbRelCurv w q ≠ 0 ∨ tmbRelMeanCurv x w q ≠ 0) := by
  by_cases hL0 : tmbLambda x w q = 0
  · have hH0 : tmbRelMeanCurv x w q = 0 := by
      simp [tmbRelMeanCurv_def, tmbWeingarten_def, hL0]
    have hfx0 : ∀ v : ℝ², fderiv ℝ x q v = 0 := fun v ↦ by
      rw [hw.fderiv_eq_zero_iff_transpose_mulVec hq v, hL0, Matrix.transpose_zero,
        Matrix.zero_mulVec]
    rw [hH0, ne_self_iff_false, or_false]
    refine ⟨fun himm hK0 ↦ ?_, fun hK0 v _ hfn ↦ ?_⟩
    · have hdet0 : (tmbMu w q)ᵀ.det = 0 := by rwa [Matrix.det_transpose, ← tmbRelCurv_def]
      obtain ⟨v0, hv0_ne, hv0_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hv0' : toLp 2 v0 ≠ 0 := fun hz ↦ hv0_ne (funext fun i ↦ congrArg (fun z : ℝ² ↦ z i) hz)
      exact hv0' (himm (toLp 2 v0) (hfx0 _)
        ((hw.fderiv_tmbNormal_eq_zero_iff_transpose_mulVec hq _).mpr hv0_mul))
    · have hdet : (tmbMu w q)ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose, ← tmbRelCurv_def]
      have hmv := Matrix.eq_zero_of_mulVec_eq_zero hdet
        ((hw.fderiv_tmbNormal_eq_zero_iff_transpose_mulVec hq v).mp hfn)
      ext i; exact congrFun hmv i
  · have hII_sym : (tmbLambda x w q * tmbFirstForm w q * (tmbMu w q)ᵀ).IsSymm := by
      rw [Matrix.mul_assoc, hw.tmbFirstForm_mul_tmbMu_transpose hq, Matrix.mul_neg,
        ← hw.secondFundForm_eq hq]
      exact (hw.tmbSurfaceSecondForm_isSymm hq).neg
    obtain ⟨heq1, hdet0⟩ := rank_one_front_equiv (hw.tmbFirstForm_posDef hq) hL0 hlam0 hII_sym
    have himm_iff : (∀ v : ℝ², fderiv ℝ x q v = 0 → fderiv ℝ (tmbNormal w) q v = 0 → v = 0) ↔
        (∀ v : Fin 2 → ℝ, (tmbLambda x w q)ᵀ *ᵥ v = 0 → (tmbMu w q)ᵀ *ᵥ v = 0 → v = 0) := by
      refine ⟨fun h v h1 h2 ↦ ?_, fun h v h1 h2 ↦ ?_⟩
      · have h0 := h (toLp 2 v) ((hw.fderiv_eq_zero_iff_transpose_mulVec hq _).mpr h1)
          ((hw.fderiv_tmbNormal_eq_zero_iff_transpose_mulVec hq _).mpr h2)
        ext i; exact congrArg (fun z : ℝ² ↦ z i) h0
      · have h0 := h (ofLp v) ((hw.fderiv_eq_zero_iff_transpose_mulVec hq v).mp h1)
          ((hw.fderiv_tmbNormal_eq_zero_iff_transpose_mulVec hq v).mp h2)
        ext i; exact congrFun h0 i
    have hH_iff : tmbRelMeanCurv x w q ≠ 0 ↔
        (tmbMu w q * (tmbLambda x w q).adjugate).trace ≠ 0 := by
      rw [tmbRelMeanCurv_def, tmbWeingarten_def, mul_ne_zero_iff]
      simp
    rw [himm_iff, heq1]
    exact ⟨fun h ↦ Or.inr (hH_iff.mpr h), fun h ↦ by
      rcases h with hK | hH
      · exact fun htr ↦ hK (hdet0 htr)
      · exact hH_iff.mp hH⟩

end FrontCharacterization

end

end WaveFront

end

