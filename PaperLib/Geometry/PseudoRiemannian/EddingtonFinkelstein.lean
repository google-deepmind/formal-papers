module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spherically Symmetric Eddington–Finkelstein Geometry and Round $S^2$ Killing Integration

Four-dimensional spherically symmetric Eddington–Finkelstein Lorentzian geometry on $\mathbb{R}^4$
with coordinates $(t, r, \theta, \varphi) = (x_0, x_1, x_2, x_3)$ and line element
$ds^2 = -f(t, r)\,dt^2 + 2\kappa\,dt\,dr + r^2(d\theta^2 + \sin^2\theta\,d\varphi^2)$ for
$\kappa \neq 0$ ($\kappa = -1$ advanced/ingoing, $\kappa = 1$ retarded/outgoing) and arbitrary
lapse $f$, plus the exact integration theorem classifying differentiable round $2$-sphere Killing
fields via `TauCeti.soThreeEquiv`.

## Main declarations

- **Chart & domains**: `mkEfPt`, `efCot`, `hasDerivAt_efCot`, `contDiffAt_efCot`,
  `efRegularChart`, `efExteriorDomain` (open, convex, connected, subset of `efRegularChart`).
- **Metric & signature**: `efMetric`, `efInvMetric`, `det_efMetric`, `efMetric_mul_efInvMetric`,
  `efInvMetric_mul_efMetric`, `efBilin`, `efBilinForm`, `efQuadraticForm`, `efLorentzFrame`,
  `efLorentzFrameMatrix_mul_efMetric_mul_transpose`, `exists_lorentz_basis_efQuadraticForm`.
- **Connection & geodesics**: `efMetricDeriv`, `hasDerivAt_efMetric_coord`, `efChristoffel`,
  `two_mul_sum_efMetric_mul_efChristoffel`, `two_mul_sum_efMetric_mul_efChristoffel_eq_deriv`,
  `efGeodesicAccel`, `efGeodesicResidual`, `efEulerLagrangeCovector`,
  `efEulerLagrangeCovector_eq_two_smul_mulVec`, `efLagrangian`, `hasDerivAt_efLagrangian`,
  `hasDerivAt_efLagrangian_eq_zero_of_geodesic`.
- **Killing fields & $S^2$ integration**: `efRotPhiVec`, `efRot2Vec`, `efRot3Vec`, `efSo3Vec`,
  `contDiffOn_efSo3Vec`, `efVecBracket_efSo3Vec`, `efLieDerivMetric_efSo3Vec`, `IsSphereKilling`,
  `exists_efCot_combo_of_sphere_killing`, `existsUnique_so3_of_sphere_killing`.

## References

* Davood Farrokhi, Rohollah Bakhshandeh-Chamazkoti, Mehdi Nadjafikhah, *On the invariance
  properties of Vaidya-Bonner geodesics via symmetry operators*, arXiv:2103.03838 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix Topology

namespace Lorentzian

private theorem forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by fin_cases i <;> assumption

section CoordinatesAndDomains

/-- Construct a coordinate point `(t, r, θ, φ)` in `Fin 4 → ℝ`. -/
def mkEfPt (t r θ φ : ℝ) : Fin 4 → ℝ := ![t, r, θ, φ]

theorem mkEfPt_def (t r θ φ : ℝ) : mkEfPt t r θ φ = ![t, r, θ, φ] := rfl

@[simp, grind =] theorem mkEfPt_zero (t r θ φ : ℝ) : mkEfPt t r θ φ 0 = t := rfl

@[simp, grind =] theorem mkEfPt_one (t r θ φ : ℝ) : mkEfPt t r θ φ 1 = r := rfl

@[simp, grind =] theorem mkEfPt_two (t r θ φ : ℝ) : mkEfPt t r θ φ 2 = θ := rfl

@[simp, grind =] theorem mkEfPt_three (t r θ φ : ℝ) : mkEfPt t r θ φ 3 = φ := rfl

@[simp] theorem mkEfPt_eta (x : Fin 4 → ℝ) : mkEfPt (x 0) (x 1) (x 2) (x 3) = x := by
  ext i; fin_cases i <;> rfl

/-- Real cotangent function `cos θ / sin θ` used in spherical coordinate geometry. -/
noncomputable def efCot (θ : ℝ) : ℝ := Real.cos θ / Real.sin θ

theorem efCot_def (θ : ℝ) : efCot θ = Real.cos θ / Real.sin θ := rfl

@[simp, grind =] theorem efCot_pi_div_two : efCot (Real.pi / 2) = 0 := by
  simp [efCot_def, Real.cos_pi_div_two]

@[simp, grind =] theorem efCot_pi_div_four : efCot (Real.pi / 4) = 1 := by
  rw [efCot_def, Real.cos_pi_div_four, Real.sin_pi_div_four]; exact div_self (by positivity)

theorem efCot_neg (θ : ℝ) : efCot (-θ) = -efCot θ := by
  simp [efCot_def, Real.cos_neg, Real.sin_neg, div_neg]

theorem efCot_mul_sin {θ : ℝ} (hθ : Real.sin θ ≠ 0) : efCot θ * Real.sin θ = Real.cos θ := by
  rw [efCot_def, div_mul_cancel₀ _ hθ]

/-- Derivative of `efCot` wherever `sin θ ≠ 0`: `(d/dθ) cot θ = -1 / sin² θ`. -/
theorem hasDerivAt_efCot {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    HasDerivAt efCot (-1 / Real.sin θ ^ 2) θ := by
  have h := (Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hθ
  rwa [show -Real.sin θ * Real.sin θ - Real.cos θ * Real.cos θ = -1 by
    linear_combination -Real.sin_sq_add_cos_sq θ] at h

/-- Smoothness (`C^∞`) of `efCot` at any angle `θ` with `sin θ ≠ 0`. -/
theorem contDiffAt_efCot {θ : ℝ} (hθ : Real.sin θ ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n efCot θ :=
  Real.contDiff_cos.contDiffAt.div Real.contDiff_sin.contDiffAt hθ

/-- Regular coordinate chart `{x | x 1 ≠ 0 ∧ sin (x 2) ≠ 0}` avoiding `r = 0` and poles. -/
def efRegularChart : Set (Fin 4 → ℝ) := {x | x 1 ≠ 0 ∧ Real.sin (x 2) ≠ 0}

@[simp, grind =] theorem mem_efRegularChart_iff {x : Fin 4 → ℝ} :
    x ∈ efRegularChart ↔ x 1 ≠ 0 ∧ Real.sin (x 2) ≠ 0 := Iff.rfl

theorem isOpen_efRegularChart : IsOpen efRegularChart :=
  (isOpen_ne.preimage (continuous_apply 1)).inter
    (isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply 2)))

theorem mem_efRegularChart_witness : ![0, 1, Real.pi / 2, 0] ∈ efRegularChart := by
  simp [Real.sin_pi_div_two]

theorem zero_notMem_efRegularChart : (0 : Fin 4 → ℝ) ∉ efRegularChart := by simp

/-- Connected exterior coordinate domain `{x | 0 < x 1 ∧ x 2 ∈ (0, π)}`. -/
def efExteriorDomain : Set (Fin 4 → ℝ) := {x | 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi}

@[simp, grind =] theorem mem_efExteriorDomain_iff {x : Fin 4 → ℝ} :
    x ∈ efExteriorDomain ↔ 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi := Iff.rfl

theorem mem_efExteriorDomain_mk {t r θ φ : ℝ} :
    mkEfPt t r θ φ ∈ efExteriorDomain ↔ 0 < r ∧ θ ∈ Set.Ioo 0 Real.pi := by
  simp [efExteriorDomain]

theorem isOpen_efExteriorDomain : IsOpen efExteriorDomain :=
  (isOpen_Ioi.preimage (continuous_apply 1)).inter (isOpen_Ioo.preimage (continuous_apply 2))

theorem mem_efExteriorDomain_equator {t r φ : ℝ} (hr : 0 < r) :
    mkEfPt t r (Real.pi / 2) φ ∈ efExteriorDomain := by
  rw [mem_efExteriorDomain_mk]; exact ⟨hr, half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩

theorem mem_efExteriorDomain_witness : mkEfPt 0 1 (Real.pi / 2) 0 ∈ efExteriorDomain :=
  mem_efExteriorDomain_equator one_pos

theorem zero_notMem_efExteriorDomain : (0 : Fin 4 → ℝ) ∉ efExteriorDomain := by simp

theorem convex_efExteriorDomain : Convex ℝ efExteriorDomain :=
  fun _ hx _ hy _ _ ha hb hab ↦
    ⟨convex_Ioi (0 : ℝ) hx.1 hy.1 ha hb hab, convex_Ioo 0 Real.pi hx.2 hy.2 ha hb hab⟩

theorem isConnected_efExteriorDomain : IsConnected efExteriorDomain :=
  ⟨⟨mkEfPt 0 1 (Real.pi / 2) 0, mem_efExteriorDomain_witness⟩,
    convex_efExteriorDomain.isPreconnected⟩

theorem efExteriorDomain_subset_efRegularChart : efExteriorDomain ⊆ efRegularChart :=
  fun _ hx ↦ ⟨ne_of_gt hx.1, ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2)⟩

end CoordinatesAndDomains

section MetricAndSignature

variable (κ : ℝ) (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ)

/-- Coordinate matrix of `ds² = -f(t, r) dt² + 2κ dt dr + r² (dθ² + sin² θ dφ²)` at `x`. -/
noncomputable def efMetric : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![-f (x 0) (x 1), κ, 0, 0], ![κ, 0, 0, 0], ![0, 0, (x 1) ^ 2, 0],
    ![0, 0, 0, (x 1) ^ 2 * Real.sin (x 2) ^ 2]]

theorem efMetric_def : efMetric κ f x = Matrix.of ![![-f (x 0) (x 1), κ, 0, 0], ![κ, 0, 0, 0],
    ![0, 0, (x 1) ^ 2, 0], ![0, 0, 0, (x 1) ^ 2 * Real.sin (x 2) ^ 2]] := rfl

@[simp, grind =] theorem efMetric_00 : efMetric κ f x 0 0 = -f (x 0) (x 1) := rfl

@[simp, grind =] theorem efMetric_01 : efMetric κ f x 0 1 = κ := rfl

@[simp, grind =] theorem efMetric_10 : efMetric κ f x 1 0 = κ := rfl

@[simp, grind =] theorem efMetric_11 : efMetric κ f x 1 1 = 0 := rfl

@[simp, grind =] theorem efMetric_22 : efMetric κ f x 2 2 = (x 1) ^ 2 := rfl

@[simp, grind =] theorem efMetric_33 : efMetric κ f x 3 3 = (x 1) ^ 2 * Real.sin (x 2) ^ 2 := rfl

theorem isSymm_efMetric : (efMetric κ f x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Inverse coordinate matrix `g^{μν}` of `efMetric κ f x` for arbitrary `κ ≠ 0` on
`efRegularChart` (when `κ² = 1`, `g^{01} = g^{10} = κ` and `g^{11} = f(t, r)`). -/
noncomputable def efInvMetric : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1 / κ, 0, 0], ![1 / κ, f (x 0) (x 1) / κ ^ 2, 0, 0],
    ![0, 0, 1 / (x 1) ^ 2, 0], ![0, 0, 0, 1 / ((x 1) ^ 2 * Real.sin (x 2) ^ 2)]]

theorem efInvMetric_def : efInvMetric κ f x = Matrix.of ![![0, 1 / κ, 0, 0],
    ![1 / κ, f (x 0) (x 1) / κ ^ 2, 0, 0], ![0, 0, 1 / (x 1) ^ 2, 0],
    ![0, 0, 0, 1 / ((x 1) ^ 2 * Real.sin (x 2) ^ 2)]] := rfl

@[simp, grind =] theorem efInvMetric_01 : efInvMetric κ f x 0 1 = 1 / κ := rfl

@[simp, grind =] theorem efInvMetric_10 : efInvMetric κ f x 1 0 = 1 / κ := rfl

@[simp, grind =] theorem efInvMetric_11 : efInvMetric κ f x 1 1 = f (x 0) (x 1) / κ ^ 2 := rfl

@[simp, grind =] theorem efInvMetric_22 : efInvMetric κ f x 2 2 = 1 / (x 1) ^ 2 := rfl

@[simp, grind =] theorem efInvMetric_33 :
    efInvMetric κ f x 3 3 = 1 / ((x 1) ^ 2 * Real.sin (x 2) ^ 2) := rfl

theorem isSymm_efInvMetric : (efInvMetric κ f x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Exact determinant of `efMetric κ f x`: `det(g) = -(κ² r⁴ sin² θ)`, independent of `f`. -/
theorem det_efMetric : (efMetric κ f x).det = -(κ ^ 2 * (x 1) ^ 4 * Real.sin (x 2) ^ 2) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Matrix.det_fin_zero, efMetric_def, Matrix.of_apply, Fin.succAbove,
    Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]; ring

theorem det_efMetric_ne_zero {κ : ℝ} (hκ : κ ≠ 0) (f : ℝ → ℝ → ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ efRegularChart) : (efMetric κ f x).det ≠ 0 := by
  rw [det_efMetric]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hκ) (pow_ne_zero 4 hx.1))
    (pow_ne_zero 2 hx.2))

/-- Right- and left-inverse identities `g * g⁻¹ = I` and `g⁻¹ * g = I` on `efRegularChart`. -/
theorem efMetric_mul_efInvMetric {κ : ℝ} (hκ : κ ≠ 0) (f : ℝ → ℝ → ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ efRegularChart) : efMetric κ f x * efInvMetric κ f x = 1 := by
  have hr : x 1 ≠ 0 := hx.1; have hs : Real.sin (x 2) ≠ 0 := hx.2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, efMetric, efInvMetric] <;>
    field_simp [hκ, hr, hs]; ring

theorem efInvMetric_mul_efMetric {κ : ℝ} (hκ : κ ≠ 0) (f : ℝ → ℝ → ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ efRegularChart) : efInvMetric κ f x * efMetric κ f x = 1 := by
  have h := congrArg Matrix.transpose (efMetric_mul_efInvMetric hκ f hx)
  rwa [Matrix.transpose_mul, Matrix.transpose_one, (isSymm_efInvMetric κ f x).eq,
    (isSymm_efMetric κ f x).eq] at h

/-- Symmetric bilinear pairing `g_x(u, w) = u ⬝ᵥ (efMetric κ f x *ᵥ w)`. -/
noncomputable def efBilin (u w : Fin 4 → ℝ) : ℝ := u ⬝ᵥ (efMetric κ f x *ᵥ w)

/-- Bundled `LinearMap.BilinForm` associated to `efMetric κ f x` via `Matrix.toBilin'`. -/
noncomputable def efBilinForm : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  Matrix.toBilin' (efMetric κ f x)

theorem efBilinForm_apply (u w : Fin 4 → ℝ) : efBilinForm κ f x u w = efBilin κ f x u w := by
  rw [efBilinForm, Matrix.toBilin'_apply', efBilin]

theorem efBilin_eq (u w : Fin 4 → ℝ) :
    efBilin κ f x u w = -f (x 0) (x 1) * (u 0 * w 0) + κ * (u 0 * w 1 + u 1 * w 0) +
      (x 1) ^ 2 * (u 2 * w 2 + Real.sin (x 2) ^ 2 * (u 3 * w 3)) := by
  simp [efBilin, dotProduct, Matrix.mulVec, Fin.sum_univ_four, efMetric]; ring

theorem efBilin_comm (u w : Fin 4 → ℝ) : efBilin κ f x u w = efBilin κ f x w u := by
  rw [efBilin_eq, efBilin_eq]; ring

/-- Nondegeneracy of `efMetric κ f x *ᵥ ·` and `efBilin` on `efRegularChart` for `κ ≠ 0`. -/
theorem efMetric_mulVec_eq_zero_iff {κ : ℝ} (hκ : κ ≠ 0) (f : ℝ → ℝ → ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ efRegularChart) (u : Fin 4 → ℝ) : efMetric κ f x *ᵥ u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hmul : efInvMetric κ f x *ᵥ (efMetric κ f x *ᵥ u) = 0 := by simp [h]
  rwa [Matrix.mulVec_mulVec, efInvMetric_mul_efMetric hκ f hx, Matrix.one_mulVec] at hmul

theorem efBilin_eq_zero_of_forall {κ : ℝ} (hκ : κ ≠ 0) (f : ℝ → ℝ → ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ efRegularChart) {u : Fin 4 → ℝ} (hu : ∀ w, efBilin κ f x u w = 0) : u = 0 := by
  refine (efMetric_mulVec_eq_zero_iff hκ f hx u).mp ?_
  ext i; have hi := hu (Pi.single i 1); rw [efBilin_comm] at hi
  simpa [efBilin, dotProduct_single] using hi

/-- Quadratic form `g_x(v, v) = v ⬝ᵥ (efMetric κ f x *ᵥ v)` of the Eddington–Finkelstein metric. -/
noncomputable def efQuadraticForm (v : Fin 4 → ℝ) : ℝ := v ⬝ᵥ (efMetric κ f x *ᵥ v)

theorem efQuadraticForm_eq_efBilin (v : Fin 4 → ℝ) :
    efQuadraticForm κ f x v = efBilin κ f x v v := rfl

theorem efQuadraticForm_eq (v : Fin 4 → ℝ) :
    efQuadraticForm κ f x v = -f (x 0) (x 1) * v 0 ^ 2 + 2 * κ * v 0 * v 1 +
      (x 1) ^ 2 * (v 2 ^ 2 + Real.sin (x 2) ^ 2 * v 3 ^ 2) := by
  rw [efQuadraticForm_eq_efBilin, efBilin_eq]; ring

theorem efQuadraticForm_radial_null : efQuadraticForm κ f x ![0, 1, 0, 0] = 0 := by
  simp [efQuadraticForm_eq]

/-- Explicit `efMetric`-orthonormal Lorentzian frame at `x` with signature `(-, +, +, +)`. -/
noncomputable def efLorentzFrame : Fin 4 → Fin 4 → ℝ
  | 0 => ![1, (f (x 0) (x 1) - 1) / (2 * κ), 0, 0]
  | 1 => ![1, (f (x 0) (x 1) + 1) / (2 * κ), 0, 0]
  | 2 => ![0, 0, 1 / x 1, 0]
  | 3 => ![0, 0, 0, 1 / (x 1 * Real.sin (x 2))]

/-- Matrix whose rows are the four Lorentzian frame vectors `efLorentzFrame κ f x`. -/
noncomputable def efLorentzFrameMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (efLorentzFrame κ f x)

theorem det_efLorentzFrameMatrix {κ : ℝ} (hκ : κ ≠ 0) (f : ℝ → ℝ → ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ efRegularChart) :
    (efLorentzFrameMatrix κ f x).det = 1 / (κ * (x 1) ^ 2 * Real.sin (x 2)) := by
  have hr : x 1 ≠ 0 := hx.1; have hs : Real.sin (x 2) ≠ 0 := hx.2
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Matrix.det_fin_zero, efLorentzFrameMatrix, Matrix.of_apply,
    efLorentzFrame, Fin.succAbove, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]; field_simp [hκ, hr, hs]; ring

theorem efBilin_efLorentzFrame {κ : ℝ} (hκ : κ ≠ 0) (f : ℝ → ℝ → ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ efRegularChart) (i j : Fin 4) :
    efBilin κ f x (efLorentzFrame κ f x i) (efLorentzFrame κ f x j) =
      Matrix.diagonal ![-1, 1, 1, 1] i j := by
  have hr : x 1 ≠ 0 := hx.1; have hs : Real.sin (x 2) ≠ 0 := hx.2
  fin_cases i <;> fin_cases j <;>
    simp [efBilin_eq, efLorentzFrame, Matrix.diagonal] <;> field_simp [hκ, hr, hs] <;> ring

/-- Congruence diagonalization `E * g * Eᵀ = diag(-1, 1, 1, 1)` establishing signature `(1, 3)`. -/
theorem efLorentzFrameMatrix_mul_efMetric_mul_transpose {κ : ℝ} (hκ : κ ≠ 0) (f : ℝ → ℝ → ℝ)
    {x : Fin 4 → ℝ} (hx : x ∈ efRegularChart) :
    efLorentzFrameMatrix κ f x * efMetric κ f x * (efLorentzFrameMatrix κ f x)ᵀ =
      Matrix.diagonal ![-1, 1, 1, 1] := by
  ext i j; rw [← efBilin_efLorentzFrame hκ f hx i j, efBilin, Matrix.mul_apply]
  simp only [efLorentzFrameMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring

theorem linearIndependent_efLorentzFrame {κ : ℝ} (hκ : κ ≠ 0) (f : ℝ → ℝ → ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ efRegularChart) : LinearIndependent ℝ (efLorentzFrame κ f x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hzero : efBilinForm κ f x (∑ j, c j • efLorentzFrame κ f x j)
      (efLorentzFrame κ f x i) = 0 := by simp [hc]
  have hsum : ∑ j, c j * efBilin κ f x (efLorentzFrame κ f x j) (efLorentzFrame κ f x i) = 0 := by
    simpa [map_sum, map_smul, LinearMap.sum_apply, efBilinForm_apply] using hzero
  simp only [efBilin_efLorentzFrame hκ f hx, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  fin_cases i <;> simpa using hsum

/-- **Lorentzian Signature `(1, 3)`**: on `efRegularChart` for `κ ≠ 0`, `efMetric κ f x` admits a
linearly independent basis with Gram matrix `Matrix.diagonal ![-1, 1, 1, 1]`. -/
theorem exists_lorentz_basis_efQuadraticForm {κ : ℝ} (hκ : κ ≠ 0) (f : ℝ → ℝ → ℝ)
    {x : Fin 4 → ℝ} (hx : x ∈ efRegularChart) :
    ∃ e : Fin 4 → Fin 4 → ℝ, LinearIndependent ℝ e ∧
      Matrix.of (fun i j ↦ efBilin κ f x (e i) (e j)) = Matrix.diagonal ![-1, 1, 1, 1] :=
  ⟨efLorentzFrame κ f x, linearIndependent_efLorentzFrame hκ f hx, by
    ext i j; exact efBilin_efLorentzFrame hκ f hx i j⟩

end MetricAndSignature

section ChristoffelAndGeodesics

/-- Coordinate partial derivatives `∂_ρ g_{μν}` of `efMetric κ f` at `x` (`ft = ∂_t f`,
`fr = ∂_r f`). -/
noncomputable def efMetricDeriv (ft fr : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![-ft (x 0) (x 1), 0, 0, 0], 0, 0, 0],
    ![![-fr (x 0) (x 1), 0, 0, 0], 0, ![0, 0, 2 * x 1, 0],
      ![0, 0, 0, 2 * x 1 * Real.sin (x 2) ^ 2]],
    ![0, 0, 0, ![0, 0, 0, 2 * (x 1) ^ 2 * Real.sin (x 2) * Real.cos (x 2)]], 0]

theorem efMetricDeriv_symm (ft fr : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) (ρ μ ν : Fin 4) :
    efMetricDeriv ft fr x ρ μ ν = efMetricDeriv ft fr x ρ ν μ := by
  fin_cases ρ <;> fin_cases μ <;> fin_cases ν <;> rfl

private theorem hasDerivAt_shift {g : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt g d a) :
    HasDerivAt (fun τ ↦ g (a + τ)) d 0 := by
  simpa [Function.comp_def, mul_one] using HasDerivAt.comp (0 : ℝ) (by simpa [add_zero] using h)
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_add a : HasDerivAt (fun τ : ℝ ↦ a + τ) 1 0)

/-- Analytic check that `efMetricDeriv ft fr x ρ μ ν` equals the coordinate partial derivative
`∂/∂x^ρ g_{μν}` at `x` whenever `f` has partial derivatives `ft` and `fr`. -/
theorem hasDerivAt_efMetric_coord (κ : ℝ) {f ft fr : ℝ → ℝ → ℝ} {x : Fin 4 → ℝ}
    (hft : HasDerivAt (fun t ↦ f t (x 1)) (ft (x 0) (x 1)) (x 0))
    (hfr : HasDerivAt (fun r ↦ f (x 0) r) (fr (x 0) (x 1)) (x 1)) (ρ μ ν : Fin 4) :
    HasDerivAt (fun s ↦ efMetric κ f (Function.update x ρ (x ρ + s)) μ ν)
      (efMetricDeriv ft fr x ρ μ ν) 0 := by
  fin_cases ρ <;> fin_cases μ <;> fin_cases ν <;>
    simp only [efMetric, efMetricDeriv, Matrix.of_apply, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Fin.reduceFinMk, Function.update_self, Function.update_of_ne, ne_eq,
      zero_ne_one, one_ne_zero, Fin.reduceEq, not_false_eq_true, Pi.zero_apply] <;>
    try exact hasDerivAt_const 0 _
  · exact (hasDerivAt_shift hft).neg
  · exact (hasDerivAt_shift hfr).neg
  · simpa [pow_one] using hasDerivAt_shift ((hasDerivAt_id (x 1)).pow 2)
  · simpa [pow_one, mul_assoc] using
      (hasDerivAt_shift ((hasDerivAt_id (x 1)).pow 2)).mul_const (Real.sin (x 2) ^ 2)
  · have hsin := hasDerivAt_shift (Real.hasDerivAt_sin (x 2))
    rw [show (fun s ↦ (x 1) ^ 2 * Real.sin (x 2 + s) ^ 2) =
        fun s ↦ (x 1) ^ 2 * (Real.sin (x 2 + s) * Real.sin (x 2 + s)) from funext fun _ ↦ by ring]
    convert (hsin.mul hsin).const_mul ((x 1) ^ 2) using 1; simp only [add_zero]; ring

/-- Levi-Civita Christoffel symbols `Γ^α_{μν}` of `efMetric κ f` for `κ ≠ 0`. -/
noncomputable def efChristoffel (κ : ℝ) (f ft fr : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![fr (x 0) (x 1) / (2 * κ), 0, 0, 0], 0, ![0, 0, -x 1 / κ, 0],
      ![0, 0, 0, -x 1 * Real.sin (x 2) ^ 2 / κ]],
    ![![-ft (x 0) (x 1) / (2 * κ) + f (x 0) (x 1) * fr (x 0) (x 1) / (2 * κ ^ 2),
        -fr (x 0) (x 1) / (2 * κ), 0, 0], ![-fr (x 0) (x 1) / (2 * κ), 0, 0, 0],
      ![0, 0, -x 1 * f (x 0) (x 1) / κ ^ 2, 0],
      ![0, 0, 0, -x 1 * f (x 0) (x 1) * Real.sin (x 2) ^ 2 / κ ^ 2]],
    ![0, ![0, 0, 1 / x 1, 0], ![0, 1 / x 1, 0, 0],
      ![0, 0, 0, -(Real.sin (x 2) * Real.cos (x 2))]],
    ![0, ![0, 0, 0, 1 / x 1], ![0, 0, 0, efCot (x 2)], ![0, 1 / x 1, efCot (x 2), 0]]]

theorem efChristoffel_symm (κ : ℝ) (f ft fr : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) (α μ ν : Fin 4) :
    efChristoffel κ f ft fr x α μ ν = efChristoffel κ f ft fr x α ν μ := by
  fin_cases α <;> fin_cases μ <;> fin_cases ν <;> rfl

/-- Exact Koszul identity `2 ∑_γ g_{αγ} Γ^γ_{μν} = ∂_μ g_{να} + ∂_ν g_{μα} - ∂_α g_{μν}`. -/
theorem two_mul_sum_efMetric_mul_efChristoffel {κ : ℝ} (hκ : κ ≠ 0) (f ft fr : ℝ → ℝ → ℝ)
    {x : Fin 4 → ℝ} (hx : x ∈ efRegularChart) (α μ ν : Fin 4) :
    2 * ∑ γ : Fin 4, efMetric κ f x α γ * efChristoffel κ f ft fr x γ μ ν =
      efMetricDeriv ft fr x μ ν α + efMetricDeriv ft fr x ν μ α -
        efMetricDeriv ft fr x α μ ν := by
  have hr : x 1 ≠ 0 := hx.1; have hs : Real.sin (x 2) ≠ 0 := hx.2
  fin_cases α <;> fin_cases μ <;> fin_cases ν <;>
    simp [Fin.sum_univ_four, efMetric, efChristoffel, efMetricDeriv, efCot_def] <;>
    field_simp [hκ, hr, hs] <;> ring

/-- Analytic Koszul identity in terms of coordinate `deriv`s of `efMetric κ f`. -/
theorem two_mul_sum_efMetric_mul_efChristoffel_eq_deriv {κ : ℝ} (hκ : κ ≠ 0)
    {f ft fr : ℝ → ℝ → ℝ} {x : Fin 4 → ℝ} (hx : x ∈ efRegularChart)
    (hft : HasDerivAt (fun t ↦ f t (x 1)) (ft (x 0) (x 1)) (x 0))
    (hfr : HasDerivAt (fun r ↦ f (x 0) r) (fr (x 0) (x 1)) (x 1)) (α μ ν : Fin 4) :
    2 * ∑ γ : Fin 4, efMetric κ f x α γ * efChristoffel κ f ft fr x γ μ ν =
      deriv (fun s ↦ efMetric κ f (Function.update x μ (x μ + s)) ν α) 0 +
        deriv (fun s ↦ efMetric κ f (Function.update x ν (x ν + s)) μ α) 0 -
        deriv (fun s ↦ efMetric κ f (Function.update x α (x α + s)) μ ν) 0 := by
  rw [(hasDerivAt_efMetric_coord κ hft hfr μ ν α).deriv,
    (hasDerivAt_efMetric_coord κ hft hfr ν μ α).deriv,
    (hasDerivAt_efMetric_coord κ hft hfr α μ ν).deriv]
  exact two_mul_sum_efMetric_mul_efChristoffel hκ f ft fr hx α μ ν

variable (κ : ℝ) (f ft fr : ℝ → ℝ → ℝ) (x v a : Fin 4 → ℝ)

/-- Geodesic acceleration `-∑_{μ,ν} Γ^α_{μν} v^μ v^ν`. -/
noncomputable def efGeodesicAccel (α : Fin 4) : ℝ :=
  -(∑ μ : Fin 4, ∑ ν : Fin 4, efChristoffel κ f ft fr x α μ ν * v μ * v ν)

theorem efGeodesicAccel_zero : efGeodesicAccel κ f ft fr x v 0 =
    -(fr (x 0) (x 1) / (2 * κ)) * v 0 ^ 2 +
      (x 1 / κ) * (v 2 ^ 2 + Real.sin (x 2) ^ 2 * v 3 ^ 2) := by
  simp [efGeodesicAccel, Fin.sum_univ_four, efChristoffel]; ring

theorem efGeodesicAccel_one : efGeodesicAccel κ f ft fr x v 1 =
    (ft (x 0) (x 1) / (2 * κ) - f (x 0) (x 1) * fr (x 0) (x 1) / (2 * κ ^ 2)) * v 0 ^ 2 +
      (fr (x 0) (x 1) / κ) * v 0 * v 1 +
      (x 1 * f (x 0) (x 1) / κ ^ 2) * (v 2 ^ 2 + Real.sin (x 2) ^ 2 * v 3 ^ 2) := by
  simp [efGeodesicAccel, Fin.sum_univ_four, efChristoffel]; ring

theorem efGeodesicAccel_two : efGeodesicAccel κ f ft fr x v 2 =
    -(2 / x 1) * v 1 * v 2 + Real.sin (x 2) * Real.cos (x 2) * v 3 ^ 2 := by
  simp [efGeodesicAccel, Fin.sum_univ_four, efChristoffel]; ring

theorem efGeodesicAccel_three : efGeodesicAccel κ f ft fr x v 3 =
    -(2 / x 1) * v 1 * v 3 - 2 * efCot (x 2) * v 2 * v 3 := by
  simp [efGeodesicAccel, Fin.sum_univ_four, efChristoffel]; ring

/-- Geodesic equation residual `a^α + ∑_{μ,ν} Γ^α_{μν} v^μ v^ν`. -/
noncomputable def efGeodesicResidual (α : Fin 4) : ℝ := a α - efGeodesicAccel κ f ft fr x v α

theorem efGeodesicResidual_def (α : Fin 4) :
    efGeodesicResidual κ f ft fr x v a α = a α - efGeodesicAccel κ f ft fr x v α := rfl

/-- Euler–Lagrange covector `d/ds (∂L/∂v^β) - ∂L/∂x^β` for `L(x, v) = g_{μν}(x) v^μ v^ν`. -/
noncomputable def efEulerLagrangeCovector (β : Fin 4) : ℝ :=
  2 * (∑ γ : Fin 4, efMetric κ f x β γ * a γ) +
    2 * (∑ μ : Fin 4, ∑ ν : Fin 4, efMetricDeriv ft fr x μ β ν * v μ * v ν) -
    (∑ μ : Fin 4, ∑ ν : Fin 4, efMetricDeriv ft fr x β μ ν * v μ * v ν)

theorem efEulerLagrangeCovector_zero : efEulerLagrangeCovector κ f ft fr x v a 0 =
    2 * (-f (x 0) (x 1) * a 0 + κ * a 1) - ft (x 0) (x 1) * v 0 ^ 2 -
      2 * fr (x 0) (x 1) * v 0 * v 1 := by
  simp [efEulerLagrangeCovector, Fin.sum_univ_four, efMetric, efMetricDeriv]; ring

theorem efEulerLagrangeCovector_one : efEulerLagrangeCovector κ f ft fr x v a 1 =
    2 * κ * a 0 + fr (x 0) (x 1) * v 0 ^ 2 -
      2 * x 1 * (v 2 ^ 2 + Real.sin (x 2) ^ 2 * v 3 ^ 2) := by
  simp [efEulerLagrangeCovector, Fin.sum_univ_four, efMetric, efMetricDeriv]; ring

theorem efEulerLagrangeCovector_two : efEulerLagrangeCovector κ f ft fr x v a 2 =
    2 * (x 1) ^ 2 * a 2 + 4 * x 1 * v 1 * v 2 -
      2 * (x 1) ^ 2 * Real.sin (x 2) * Real.cos (x 2) * v 3 ^ 2 := by
  simp [efEulerLagrangeCovector, Fin.sum_univ_four, efMetric, efMetricDeriv]; ring

theorem efEulerLagrangeCovector_three : efEulerLagrangeCovector κ f ft fr x v a 3 =
    2 * (x 1) ^ 2 * Real.sin (x 2) ^ 2 * a 3 + 4 * x 1 * Real.sin (x 2) ^ 2 * v 1 * v 3 +
      4 * (x 1) ^ 2 * Real.sin (x 2) * Real.cos (x 2) * v 2 * v 3 := by
  simp [efEulerLagrangeCovector, Fin.sum_univ_four, efMetric, efMetricDeriv]; ring

/-- Metric lowering identity `EL = 2 • (g *ᵥ R)` on `efRegularChart`, proved via Koszul. -/
theorem efEulerLagrangeCovector_eq_two_smul_mulVec {κ : ℝ} (hκ : κ ≠ 0)
    (f ft fr : ℝ → ℝ → ℝ) {x : Fin 4 → ℝ} (hx : x ∈ efRegularChart) (v a : Fin 4 → ℝ) :
    efEulerLagrangeCovector κ f ft fr x v a =
      (2 : ℝ) • (efMetric κ f x *ᵥ efGeodesicResidual κ f ft fr x v a) := by
  ext β
  have hswap : ∑ μ : Fin 4, ∑ ν : Fin 4, efMetricDeriv ft fr x ν μ β * v μ * v ν =
      ∑ μ : Fin 4, ∑ ν : Fin 4, efMetricDeriv ft fr x μ β ν * v μ * v ν := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by
      rw [efMetricDeriv_symm ft fr x μ ν β]; ring
  have hsym1 : ∑ μ : Fin 4, ∑ ν : Fin 4, efMetricDeriv ft fr x μ ν β * v μ * v ν =
      ∑ μ : Fin 4, ∑ ν : Fin 4, efMetricDeriv ft fr x μ β ν * v μ * v ν :=
    Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by
      rw [efMetricDeriv_symm ft fr x μ ν β]
  have hsum : 2 * ∑ γ : Fin 4, efMetric κ f x β γ *
      (∑ μ : Fin 4, ∑ ν : Fin 4, efChristoffel κ f ft fr x γ μ ν * v μ * v ν) =
      2 * (∑ μ : Fin 4, ∑ ν : Fin 4, efMetricDeriv ft fr x μ β ν * v μ * v ν) -
        ∑ μ : Fin 4, ∑ ν : Fin 4, efMetricDeriv ft fr x β μ ν * v μ * v ν := by
    calc _ = ∑ μ, ∑ ν, (2 * ∑ γ, efMetric κ f x β γ * efChristoffel κ f ft fr x γ μ ν) *
              v μ * v ν := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun μ _ ↦ by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring
      _ = ∑ μ, ∑ ν, (efMetricDeriv ft fr x μ ν β + efMetricDeriv ft fr x ν μ β -
            efMetricDeriv ft fr x β μ ν) * v μ * v ν :=
          Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by
            rw [two_mul_sum_efMetric_mul_efChristoffel hκ f ft fr hx β μ ν]
      _ = _ := by
          simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          rw [hsym1, hswap]; ring
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, efGeodesicResidual,
    efGeodesicAccel, sub_neg_eq_add, mul_add, Finset.sum_add_distrib, efEulerLagrangeCovector]
  linarith [hsum]

theorem efEulerLagrangeCovector_eq_zero_iff {κ : ℝ} (hκ : κ ≠ 0)
    (f ft fr : ℝ → ℝ → ℝ) {x : Fin 4 → ℝ} (hx : x ∈ efRegularChart) (v a : Fin 4 → ℝ) :
    efEulerLagrangeCovector κ f ft fr x v a = 0 ↔ efGeodesicResidual κ f ft fr x v a = 0 := by
  rw [efEulerLagrangeCovector_eq_two_smul_mulVec hκ f ft fr hx v a, smul_eq_zero]
  simp only [OfNat.ofNat_ne_zero, false_or]; exact efMetric_mulVec_eq_zero_iff hκ f hx _

/-- Metric Lagrangian `L(s, x, v) = g_x(v, v)` along the tangent bundle. -/
noncomputable def efLagrangian (κ : ℝ) (f : ℝ → ℝ → ℝ)
    (q : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ := efQuadraticForm κ f q.2.1 q.2.2

theorem efLagrangian_def (κ : ℝ) (f : ℝ → ℝ → ℝ) (q : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    efLagrangian κ f q = efQuadraticForm κ f q.2.1 q.2.2 := rfl

/-- Time derivative of the metric Lagrangian along any `C^2` curve equals `v(s) ⬝ᵥ EL(s)`. -/
theorem hasDerivAt_efLagrangian (κ : ℝ) {f ft fr : ℝ → ℝ → ℝ}
    {γ v : ℝ → Fin 4 → ℝ} {a : Fin 4 → ℝ} {s : ℝ}
    (hγ : HasDerivAt γ (v s) s) (hv : HasDerivAt v a s)
    (hf : HasDerivAt (fun τ ↦ f (γ τ 0) (γ τ 1))
      (ft (γ s 0) (γ s 1) * v s 0 + fr (γ s 0) (γ s 1) * v s 1) s) :
    HasDerivAt (fun τ ↦ efLagrangian κ f (τ, γ τ, v τ))
      (v s ⬝ᵥ efEulerLagrangeCovector κ f ft fr (γ s) (v s) a) s := by
  have hγc := hasDerivAt_pi.mp hγ; have hvc := hasDerivAt_pi.mp hv
  have hsin : HasDerivAt (fun τ ↦ Real.sin (γ τ 2)) (Real.cos (γ s 2) * v s 2) s := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (γ s 2)).comp s (hγc 2)
  rw [show (fun τ ↦ efLagrangian κ f (τ, γ τ, v τ)) =
      fun τ ↦ -f (γ τ 0) (γ τ 1) * v τ 0 ^ 2 + 2 * κ * v τ 0 * v τ 1 +
        γ τ 1 ^ 2 * (v τ 2 ^ 2 + Real.sin (γ τ 2) ^ 2 * v τ 3 ^ 2)
    from funext fun τ ↦ efQuadraticForm_eq κ f (γ τ) (v τ)]
  convert ((hf.neg.mul ((hvc 0).pow 2)).add (((hvc 0).const_mul (2 * κ)).mul (hvc 1))).add
    (((hγc 1).pow 2).mul (((hvc 2).pow 2).add ((hsin.pow 2).mul ((hvc 3).pow 2)))) using 1
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, dotProduct, Fin.sum_univ_four,
    efEulerLagrangeCovector_zero, efEulerLagrangeCovector_one, efEulerLagrangeCovector_two,
    efEulerLagrangeCovector_three, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring

/-- **Geodesic energy conservation**: along any `C^2` geodesic in `efRegularChart`, `dL/ds = 0`. -/
theorem hasDerivAt_efLagrangian_eq_zero_of_geodesic {κ : ℝ} (hκ : κ ≠ 0)
    {f ft fr : ℝ → ℝ → ℝ} {γ v : ℝ → Fin 4 → ℝ} {a : Fin 4 → ℝ} {s : ℝ}
    (hx : γ s ∈ efRegularChart) (hγ : HasDerivAt γ (v s) s) (hv : HasDerivAt v a s)
    (hf : HasDerivAt (fun τ ↦ f (γ τ 0) (γ τ 1))
      (ft (γ s 0) (γ s 1) * v s 0 + fr (γ s 0) (γ s 1) * v s 1) s)
    (hgeo : efGeodesicResidual κ f ft fr (γ s) (v s) a = 0) :
    HasDerivAt (fun τ ↦ efLagrangian κ f (τ, γ τ, v τ)) 0 s := by
  simpa [(efEulerLagrangeCovector_eq_zero_iff hκ f ft fr hx (v s) a).mpr hgeo] using
    hasDerivAt_efLagrangian κ hγ hv hf

theorem radial_null_geodesic_witness (s : ℝ) :
    efGeodesicResidual (-1) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (mkEfPt 0 (1 + s) (Real.pi / 2) 0) ![0, 1, 0, 0] 0 = 0 := by
  ext α; fin_cases α <;> simp [efGeodesicResidual_def, efGeodesicAccel_zero,
    efGeodesicAccel_one, efGeodesicAccel_two, efGeodesicAccel_three]

end ChristoffelAndGeodesics

section SphericalKillingFields

/-- First spherical Killing generator `∂_φ = (0, 0, 0, 1)`. -/
def efRotPhiVec (_ : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, 0, 0, 1]

/-- Second spherical Killing generator `-cos φ ∂_θ + cot θ sin φ ∂_φ`. -/
noncomputable def efRot2Vec (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, 0, -Real.cos (x 3), efCot (x 2) * Real.sin (x 3)]

/-- Third spherical Killing generator `sin φ ∂_θ + cot θ cos φ ∂_φ`. -/
noncomputable def efRot3Vec (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, 0, Real.sin (x 3), efCot (x 2) * Real.cos (x 3)]

theorem efRotPhiVec_def (x : Fin 4 → ℝ) : efRotPhiVec x = ![0, 0, 0, 1] := rfl

theorem efRot2Vec_def (x : Fin 4 → ℝ) :
    efRot2Vec x = ![0, 0, -Real.cos (x 3), efCot (x 2) * Real.sin (x 3)] := rfl

theorem efRot3Vec_def (x : Fin 4 → ℝ) :
    efRot3Vec x = ![0, 0, Real.sin (x 3), efCot (x 2) * Real.cos (x 3)] := rfl

@[simp] theorem efRotPhiVec_apply_three (x : Fin 4 → ℝ) : efRotPhiVec x 3 = 1 := rfl

@[simp] theorem efRot2Vec_apply_two (x : Fin 4 → ℝ) : efRot2Vec x 2 = -Real.cos (x 3) := rfl

@[simp] theorem efRot2Vec_apply_three (x : Fin 4 → ℝ) :
    efRot2Vec x 3 = efCot (x 2) * Real.sin (x 3) := rfl

@[simp] theorem efRot3Vec_apply_two (x : Fin 4 → ℝ) : efRot3Vec x 2 = Real.sin (x 3) := rfl

@[simp] theorem efRot3Vec_apply_three (x : Fin 4 → ℝ) :
    efRot3Vec x 3 = efCot (x 2) * Real.cos (x 3) := rfl

/-- Canonical realization of `u ∈ so(3)` as a spherical Killing field via `TauCeti.soThreeEquiv`. -/
noncomputable def efSo3Vec (u : LieAlgebra.Orthogonal.so (Fin 3) ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let c := (TauCeti.soThreeEquiv ℝ).symm u
  c 0 • efRot2Vec x + c 1 • efRot3Vec x + c 2 • efRotPhiVec x

theorem efSo3Vec_def (u : LieAlgebra.Orthogonal.so (Fin 3) ℝ) (x : Fin 4 → ℝ) :
    efSo3Vec u x = ((TauCeti.soThreeEquiv ℝ).symm u 0) • efRot2Vec x +
      ((TauCeti.soThreeEquiv ℝ).symm u 1) • efRot3Vec x +
      ((TauCeti.soThreeEquiv ℝ).symm u 2) • efRotPhiVec x := rfl

@[simp] theorem efSo3Vec_zero (x : Fin 4 → ℝ) : efSo3Vec 0 x = 0 := by simp [efSo3Vec_def]

theorem efSo3Vec_add (u v : LieAlgebra.Orthogonal.so (Fin 3) ℝ) (x : Fin 4 → ℝ) :
    efSo3Vec (u + v) x = efSo3Vec u x + efSo3Vec v x := by
  simp only [efSo3Vec_def, map_add, Pi.add_apply, add_smul]; abel

theorem efSo3Vec_smul (r : ℝ) (u : LieAlgebra.Orthogonal.so (Fin 3) ℝ) (x : Fin 4 → ℝ) :
    efSo3Vec (r • u) x = r • efSo3Vec u x := by
  simp only [efSo3Vec_def, map_smul, Pi.smul_apply, smul_eq_mul, smul_add, mul_smul]

@[simp] theorem efSo3Vec_apply_zero (u : LieAlgebra.Orthogonal.so (Fin 3) ℝ) (x : Fin 4 → ℝ) :
    efSo3Vec u x 0 = 0 := by simp [efSo3Vec_def, efRot2Vec_def, efRot3Vec_def, efRotPhiVec_def]

@[simp] theorem efSo3Vec_apply_one (u : LieAlgebra.Orthogonal.so (Fin 3) ℝ) (x : Fin 4 → ℝ) :
    efSo3Vec u x 1 = 0 := by simp [efSo3Vec_def, efRot2Vec_def, efRot3Vec_def, efRotPhiVec_def]

theorem efSo3Vec_apply_two (u : LieAlgebra.Orthogonal.so (Fin 3) ℝ) (x : Fin 4 → ℝ) :
    efSo3Vec u x 2 = -(TauCeti.soThreeEquiv ℝ).symm u 0 * Real.cos (x 3) +
      (TauCeti.soThreeEquiv ℝ).symm u 1 * Real.sin (x 3) := by
  simp [efSo3Vec_def, efRot2Vec_def, efRot3Vec_def, efRotPhiVec_def]

theorem efSo3Vec_apply_three (u : LieAlgebra.Orthogonal.so (Fin 3) ℝ) (x : Fin 4 → ℝ) :
    efSo3Vec u x 3 = (TauCeti.soThreeEquiv ℝ).symm u 2 + efCot (x 2) *
      ((TauCeti.soThreeEquiv ℝ).symm u 0 * Real.sin (x 3) +
        (TauCeti.soThreeEquiv ℝ).symm u 1 * Real.cos (x 3)) := by
  simp only [efSo3Vec_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    efRot2Vec_apply_three, efRot3Vec_apply_three, efRotPhiVec_apply_three]; ring

theorem efSo3Vec_soThreeEquiv (c : Fin 3 → ℝ) (x : Fin 4 → ℝ) :
    efSo3Vec (TauCeti.soThreeEquiv ℝ c) x =
      c 0 • efRot2Vec x + c 1 • efRot3Vec x + c 2 • efRotPhiVec x := by simp [efSo3Vec_def]

private theorem contDiffAt_efCot_proj2 {x : Fin 4 → ℝ} (hx : Real.sin (x 2) ≠ 0) :
    ContDiffAt ℝ ⊤ (fun y : Fin 4 → ℝ ↦ efCot (y 2)) x :=
  (Real.contDiff_cos.contDiffAt.comp x (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2).contDiffAt).div
    (Real.contDiff_sin.contDiffAt.comp x (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2).contDiffAt) hx

theorem contDiffOn_efRotPhiVec : ContDiffOn ℝ ⊤ efRotPhiVec efRegularChart := contDiffOn_const

theorem contDiffOn_efRot2Vec : ContDiffOn ℝ ⊤ efRot2Vec efRegularChart := fun x hx ↦
  (contDiffAt_pi.mpr (forall_fin4 (contDiffAt_const (c := (0 : ℝ)))
    (contDiffAt_const (c := (0 : ℝ)))
    (Real.contDiff_cos.contDiffAt.comp x (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 3).contDiffAt).neg
    ((contDiffAt_efCot_proj2 hx.2).mul (Real.contDiff_sin.contDiffAt.comp x
      (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 3).contDiffAt)))).contDiffWithinAt

theorem contDiffOn_efRot3Vec : ContDiffOn ℝ ⊤ efRot3Vec efRegularChart := fun x hx ↦
  (contDiffAt_pi.mpr (forall_fin4 (contDiffAt_const (c := (0 : ℝ)))
    (contDiffAt_const (c := (0 : ℝ)))
    (Real.contDiff_sin.contDiffAt.comp x (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 3).contDiffAt)
    ((contDiffAt_efCot_proj2 hx.2).mul (Real.contDiff_cos.contDiffAt.comp x
      (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 3).contDiffAt)))).contDiffWithinAt

/-- Every `so(3)` Killing generator `efSo3Vec u` is smooth (`C^∞`) on `efRegularChart`. -/
theorem contDiffOn_efSo3Vec (u : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    ContDiffOn ℝ ⊤ (efSo3Vec u) efRegularChart :=
  ((contDiffOn_efRot2Vec.const_smul _).add (contDiffOn_efRot3Vec.const_smul _)).add
    (contDiffOn_efRotPhiVec.const_smul _)

theorem contDiffOn_efSo3Vec_exterior (u : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    ContDiffOn ℝ ⊤ (efSo3Vec u) efExteriorDomain :=
  (contDiffOn_efSo3Vec u).mono efExteriorDomain_subset_efRegularChart

private theorem hasFDerivAt_eq {f : (Fin 4 → ℝ) → ℝ} {D₁ D₂ : (Fin 4 → ℝ) →L[ℝ] ℝ} {x : Fin 4 → ℝ}
    (h : HasFDerivAt f D₁ x) (heq : ∀ w, D₁ w = D₂ w) : HasFDerivAt f D₂ x := by
  rwa [ContinuousLinearMap.ext heq] at h

private theorem fderiv_efSo3Vec_apply (u : LieAlgebra.Orthogonal.so (Fin 3) ℝ) {x : Fin 4 → ℝ}
    (hx : Real.sin (x 2) ≠ 0) (v : Fin 4 → ℝ) :
    fderiv ℝ (efSo3Vec u) x v =
      let c := (TauCeti.soThreeEquiv ℝ).symm u
      ![0, 0, (c 0 * Real.sin (x 3) + c 1 * Real.cos (x 3)) * v 3,
        (-1 / Real.sin (x 2) ^ 2) * (c 0 * Real.sin (x 3) + c 1 * Real.cos (x 3)) * v 2 +
          efCot (x 2) * (c 0 * Real.cos (x 3) - c 1 * Real.sin (x 3)) * v 3] := by
  set c := (TauCeti.soThreeEquiv ℝ).symm u
  let p2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (2 : Fin 4)
  let p3 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (3 : Fin 4)
  let L2 : (Fin 4 → ℝ) →L[ℝ] ℝ := (c 0 * Real.sin (x 3) + c 1 * Real.cos (x 3)) • p3
  let L3 : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    ((-1 / Real.sin (x 2) ^ 2) * (c 0 * Real.sin (x 3) + c 1 * Real.cos (x 3))) • p2 +
      (efCot (x 2) * (c 0 * Real.cos (x 3) - c 1 * Real.sin (x 3))) • p3
  let L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := ContinuousLinearMap.pi ![0, 0, L2, L3]
  have hcot := (hasDerivAt_efCot hx).comp_hasFDerivAt x p2.hasFDerivAt
  have hsin := (Real.hasDerivAt_sin (x 3)).comp_hasFDerivAt x p3.hasFDerivAt
  have hcos := (Real.hasDerivAt_cos (x 3)).comp_hasFDerivAt x p3.hasFDerivAt
  have hd : HasFDerivAt (efSo3Vec u) L x := by
    rw [hasFDerivAt_pi]; refine forall_fin4 ?_ ?_ ?_ ?_
    · exact (funext (efSo3Vec_apply_zero u)).symm ▸ hasFDerivAt_const (0 : ℝ) x
    · exact (funext (efSo3Vec_apply_one u)).symm ▸ hasFDerivAt_const (0 : ℝ) x
    · exact (funext (efSo3Vec_apply_two u)).symm ▸
        hasFDerivAt_eq ((hcos.const_mul (-c 0)).add (hsin.const_mul (c 1))) fun w ↦ by
          simp [L2, p3]; ring
    · exact (funext (efSo3Vec_apply_three u)).symm ▸
        hasFDerivAt_eq ((hasFDerivAt_const (c 2) x).add
          (hcot.mul ((hsin.const_mul (c 0)).add (hcos.const_mul (c 1))))) fun w ↦ by
          simp [L3, p2, p3]; ring
  rw [hd.fderiv]; ext i; revert i; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [L, L2, L3, p2, p3]

/-- Coordinate Lie bracket `[X, Y](x) = dY_x(X x) - dX_x(Y x)` of vector fields on `Fin 4 → ℝ`. -/
noncomputable def efVecBracket (X Y : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)

theorem efVecBracket_def (X Y : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ) :
    efVecBracket X Y x = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := rfl

/-- `u ↦ efSo3Vec u` is a Lie algebra homomorphism on `efRegularChart`: `[X_u, X_v] = X_{⁅u,v⁆}`. -/
theorem efVecBracket_efSo3Vec (u v : LieAlgebra.Orthogonal.so (Fin 3) ℝ) {x : Fin 4 → ℝ}
    (hx : Real.sin (x 2) ≠ 0) :
    efVecBracket (efSo3Vec u) (efSo3Vec v) x = efSo3Vec ⁅u, v⁆ x := by
  obtain ⟨c, rfl⟩ := (TauCeti.soThreeEquiv ℝ).surjective u
  obtain ⟨d, rfl⟩ := (TauCeti.soThreeEquiv ℝ).surjective v
  rw [TauCeti.lie_soThreeEquiv, efVecBracket_def, fderiv_efSo3Vec_apply _ hx,
    fderiv_efSo3Vec_apply _ hx]
  have hsc := Real.sin_sq_add_cos_sq (x 2); have hsc3 := Real.sin_sq_add_cos_sq (x 3)
  ext i; revert i; refine forall_fin4 ?_ ?_ ?_ ?_
  · simp [efSo3Vec_apply_zero]
  · simp [efSo3Vec_apply_one]
  · simp [efSo3Vec_apply_two, efSo3Vec_apply_three, cross_apply]; ring
  · simp [efSo3Vec_apply_two, efSo3Vec_apply_three, cross_apply, efCot_def]; field_simp [hx]
    linear_combination (c 0 * d 1 - c 1 * d 0) * Real.sin (x 2) ^ 2 * hsc3 -
      (c 0 * d 1 - c 1 * d 0) * (Real.sin (x 3) ^ 2 + Real.cos (x 3) ^ 2) * hsc

/-- Coordinate Lie derivative `(ℒ_X g)_{αβ}` of `efMetric κ f` along a vector field `X`. -/
noncomputable def efLieDerivMetric (κ : ℝ) (f ft fr : ℝ → ℝ → ℝ)
    (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ) (α β : Fin 4) : ℝ :=
  (∑ ρ : Fin 4, X x ρ * efMetricDeriv ft fr x ρ α β) +
    (∑ ρ : Fin 4, efMetric κ f x α ρ * fderiv ℝ X x (Pi.single β 1) ρ) +
    (∑ ρ : Fin 4, efMetric κ f x β ρ * fderiv ℝ X x (Pi.single α 1) ρ)

/-- Every `efSo3Vec u` is a Killing field of `efMetric κ f` wherever `sin (x 2) ≠ 0`. -/
theorem efLieDerivMetric_efSo3Vec (κ : ℝ) (f ft fr : ℝ → ℝ → ℝ)
    (u : LieAlgebra.Orthogonal.so (Fin 3) ℝ) {x : Fin 4 → ℝ} (hx : Real.sin (x 2) ≠ 0)
    (α β : Fin 4) : efLieDerivMetric κ f ft fr (efSo3Vec u) x α β = 0 := by
  simp only [efLieDerivMetric, Fin.sum_univ_four, fderiv_efSo3Vec_apply u hx,
    efSo3Vec_apply_zero, efSo3Vec_apply_one, efSo3Vec_apply_two, efSo3Vec_apply_three]
  fin_cases α <;> fin_cases β <;>
    simp [efMetric, efMetricDeriv, efCot_def] <;> field_simp [hx] <;> ring

end SphericalKillingFields

section SphereKillingIntegration

/-- The round `2`-sphere Killing PDE system on `(0, π) × ℝ` for `(U₂, U₃) : ℝ × ℝ → ℝ`:
`∂_θ U₂ = 0`, `∂_φ U₂ + sin² θ ∂_θ U₃ = 0`, `cos θ U₂ + sin θ ∂_φ U₃ = 0`. -/
def IsSphereKilling (U₂ U₃ : ℝ × ℝ → ℝ) : Prop :=
  ∀ θ ∈ Set.Ioo 0 Real.pi, ∀ φ : ℝ,
    deriv (fun τ ↦ U₂ (θ + τ, φ)) 0 = 0 ∧
      deriv (fun τ ↦ U₂ (θ, φ + τ)) 0 +
        Real.sin θ ^ 2 * deriv (fun τ ↦ U₃ (θ + τ, φ)) 0 = 0 ∧
      Real.cos θ * U₂ (θ, φ) + Real.sin θ * deriv (fun τ ↦ U₃ (θ, φ + τ)) 0 = 0

@[simp] theorem isSphereKilling_iff {U₂ U₃ : ℝ × ℝ → ℝ} :
    IsSphereKilling U₂ U₃ ↔ ∀ θ ∈ Set.Ioo 0 Real.pi, ∀ φ : ℝ,
      deriv (fun τ ↦ U₂ (θ + τ, φ)) 0 = 0 ∧
        deriv (fun τ ↦ U₂ (θ, φ + τ)) 0 +
          Real.sin θ ^ 2 * deriv (fun τ ↦ U₃ (θ + τ, φ)) 0 = 0 ∧
        Real.cos θ * U₂ (θ, φ) + Real.sin θ * deriv (fun τ ↦ U₃ (θ, φ + τ)) 0 = 0 := Iff.rfl

private theorem deriv_shift_eq {g : ℝ → ℝ} {a : ℝ} (h : DifferentiableAt ℝ g a) :
    deriv (fun τ ↦ g (a + τ)) 0 = deriv g a := (hasDerivAt_shift h.hasDerivAt).deriv

/-- Every linear combination of the three spherical Killing generators satisfies
`IsSphereKilling`. -/
theorem isSphereKilling_efCot_combo (c₀ c₁ c₂ : ℝ) :
    IsSphereKilling (fun p ↦ -c₁ * Real.cos p.2 + c₂ * Real.sin p.2)
      (fun p ↦ c₀ + efCot p.1 * (c₁ * Real.sin p.2 + c₂ * Real.cos p.2)) := fun θ hθ φ ↦ by
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have h2a : HasDerivAt (fun ψ ↦ -c₁ * Real.cos ψ + c₂ * Real.sin ψ)
      (c₁ * Real.sin φ + c₂ * Real.cos φ) φ := by
    convert ((Real.hasDerivAt_cos φ).const_mul (-c₁)).add
      ((Real.hasDerivAt_sin φ).const_mul c₂) using 1; ring
  have h2b : HasDerivAt (fun τ ↦ c₀ + efCot τ * (c₁ * Real.sin φ + c₂ * Real.cos φ))
      ((-1 / Real.sin θ ^ 2) * (c₁ * Real.sin φ + c₂ * Real.cos φ)) θ := by
    simpa [zero_add] using ((hasDerivAt_efCot hsin).mul_const
      (c₁ * Real.sin φ + c₂ * Real.cos φ)).const_add c₀
  have h3 : HasDerivAt (fun ψ ↦ c₀ + efCot θ * (c₁ * Real.sin ψ + c₂ * Real.cos ψ))
      (efCot θ * (c₁ * Real.cos φ - c₂ * Real.sin φ)) φ := by
    convert ((((Real.hasDerivAt_sin φ).const_mul c₁).add
      ((Real.hasDerivAt_cos φ).const_mul c₂)).const_mul (efCot θ)).const_add c₀ using 1; ring
  refine ⟨deriv_const (0 : ℝ) (-c₁ * Real.cos φ + c₂ * Real.sin φ), ?_, ?_⟩
  · rw [(hasDerivAt_shift h2a).deriv, (hasDerivAt_shift h2b).deriv]; field_simp [hsin]; ring
  · rw [(hasDerivAt_shift h3).deriv, efCot_def]; field_simp [hsin]; ring

/-- Every `efSo3Vec u` satisfies the round `2`-sphere Killing equations. -/
theorem isSphereKilling_efSo3Vec (u : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    IsSphereKilling (fun p ↦ efSo3Vec u (mkEfPt 0 1 p.1 p.2) 2)
      (fun p ↦ efSo3Vec u (mkEfPt 0 1 p.1 p.2) 3) := by
  convert isSphereKilling_efCot_combo ((TauCeti.soThreeEquiv ℝ).symm u 2)
    ((TauCeti.soThreeEquiv ℝ).symm u 0) ((TauCeti.soThreeEquiv ℝ).symm u 1) using 1 <;>
    funext ⟨θ, φ⟩ <;> simp [efSo3Vec_apply_two, efSo3Vec_apply_three]

theorem isSphereKilling_rotPhi : IsSphereKilling (fun _ ↦ 0) (fun _ ↦ 1) := by
  convert isSphereKilling_efCot_combo 1 0 0 using 1 <;> funext p <;> simp

theorem not_isSphereKilling_const_one_zero : ¬ IsSphereKilling (fun _ ↦ 1) (fun _ ↦ 0) := by
  intro h; have h3 := (h (Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩ 0).2.2
  simp only [deriv_const, mul_zero, add_zero, mul_one, Real.cos_pi_div_four] at h3
  linarith [show (0 : ℝ) < Real.sqrt 2 / 2 by positivity]

/-- Uniqueness of the coefficients `(c₀, c₁, c₂)` in the `efCot` combination on `(0, π) × ℝ`. -/
theorem efCot_combo_unique {c₀ c₁ c₂ d₀ d₁ d₂ : ℝ}
    (h : ∀ θ ∈ Set.Ioo 0 Real.pi, ∀ φ : ℝ,
      -c₁ * Real.cos φ + c₂ * Real.sin φ = -d₁ * Real.cos φ + d₂ * Real.sin φ ∧
        c₀ + efCot θ * (c₁ * Real.sin φ + c₂ * Real.cos φ) =
          d₀ + efCot θ * (d₁ * Real.sin φ + d₂ * Real.cos φ)) :
    c₀ = d₀ ∧ c₁ = d₁ ∧ c₂ = d₂ := by
  have hpi2 : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have h0 := h (Real.pi / 2) hpi2 0; have h1 := h (Real.pi / 2) hpi2 (Real.pi / 2)
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    efCot_pi_div_two, mul_one, mul_zero, add_zero, zero_mul] at h0 h1
  exact ⟨h0.2, by linarith [h0.1], by linarith [h1.1]⟩

private theorem harmonic_oscillator_solution {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (hode : ∀ φ : ℝ, deriv (deriv g) φ = -g φ) (φ : ℝ) :
    g φ = -(-g 0) * Real.cos φ + deriv g 0 * Real.sin φ ∧
      deriv g φ = (-g 0) * Real.sin φ + deriv g 0 * Real.cos φ := by
  have ha_d : ∀ ψ, HasDerivAt (fun t ↦ -g t * Real.cos t + deriv g t * Real.sin t) 0 ψ := fun ψ ↦ by
    convert ((hg ψ).hasDerivAt.neg.mul (Real.hasDerivAt_cos ψ)).add
      ((hg' ψ).hasDerivAt.mul (Real.hasDerivAt_sin ψ)) using 1
    simp only [Pi.neg_apply, hode ψ]; ring
  have hb_d : ∀ ψ, HasDerivAt (fun t ↦ g t * Real.sin t + deriv g t * Real.cos t) 0 ψ := fun ψ ↦ by
    convert ((hg ψ).hasDerivAt.mul (Real.hasDerivAt_sin ψ)).add
      ((hg' ψ).hasDerivAt.mul (Real.hasDerivAt_cos ψ)) using 1; rw [hode ψ]; ring
  have ha := is_const_of_deriv_eq_zero (fun x ↦ (ha_d x).differentiableAt)
    (fun x ↦ (ha_d x).deriv) φ 0
  have hb := is_const_of_deriv_eq_zero (fun x ↦ (hb_d x).differentiableAt)
    (fun x ↦ (hb_d x).deriv) φ 0
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, zero_add] at ha hb
  have hsc := Real.sin_sq_add_cos_sq φ
  exact ⟨by linear_combination -Real.cos φ * ha + Real.sin φ * hb - g φ * hsc,
    by linear_combination Real.sin φ * ha + Real.cos φ * hb - deriv g φ * hsc⟩

/-- **Exact Round `2`-Sphere Killing PDE Integration Theorem**: every pair of differentiable
functions `U₂, U₃ : ℝ × ℝ → ℝ` on `(0, π) × ℝ` satisfying the three round `S²` Killing equations
equals a linear combination of the three spherical rotation generators (`C²` regularity is
bootstrapped at `θ = π/4`). -/
theorem exists_efCot_combo_of_sphere_killing {U₂ U₃ : ℝ × ℝ → ℝ}
    (hU₂ : DifferentiableOn ℝ U₂ (Set.Ioo 0 Real.pi ×ˢ Set.univ))
    (hU₃ : DifferentiableOn ℝ U₃ (Set.Ioo 0 Real.pi ×ˢ Set.univ))
    (hk : IsSphereKilling U₂ U₃) :
    ∃ c₀ c₁ c₂ : ℝ, ∀ θ ∈ Set.Ioo 0 Real.pi, ∀ φ : ℝ,
      U₂ (θ, φ) = -c₁ * Real.cos φ + c₂ * Real.sin φ ∧
        U₃ (θ, φ) = c₀ + efCot θ * (c₁ * Real.sin φ + c₂ * Real.cos φ) := by
  have hopen : IsOpen (Set.Ioo (0 : ℝ) Real.pi ×ˢ (Set.univ : Set ℝ)) :=
    isOpen_Ioo.prod isOpen_univ
  have hpi2 : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have hpi4 : Real.pi / 4 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hθd : ∀ {F : ℝ × ℝ → ℝ}, DifferentiableOn ℝ F (Set.Ioo 0 Real.pi ×ˢ Set.univ) →
      ∀ θ ∈ Set.Ioo 0 Real.pi, ∀ φ, DifferentiableAt ℝ (fun τ ↦ F (τ, φ)) θ :=
    fun hF θ hθ φ ↦ (hF.differentiableAt (hopen.mem_nhds ⟨hθ, trivial⟩)).comp θ
      (differentiableAt_id.prodMk (differentiableAt_const φ))
  have hφd : ∀ {F : ℝ × ℝ → ℝ}, DifferentiableOn ℝ F (Set.Ioo 0 Real.pi ×ˢ Set.univ) →
      ∀ θ ∈ Set.Ioo 0 Real.pi, ∀ φ, DifferentiableAt ℝ (fun ψ ↦ F (θ, ψ)) φ :=
    fun hF θ hθ φ ↦ (hF.differentiableAt (hopen.mem_nhds ⟨hθ, trivial⟩)).comp φ
      ((differentiableAt_const θ).prodMk differentiableAt_id)
  let g : ℝ → ℝ := fun φ ↦ U₂ (Real.pi / 2, φ); let h : ℝ → ℝ := fun φ ↦ U₃ (Real.pi / 2, φ)
  have hg_diff : Differentiable ℝ g := fun φ ↦ hφd hU₂ (Real.pi / 2) hpi2 φ
  have hh_diff : Differentiable ℝ h := fun φ ↦ hφd hU₃ (Real.pi / 2) hpi2 φ
  have hU₂_eq : ∀ θ ∈ Set.Ioo 0 Real.pi, ∀ φ, U₂ (θ, φ) = g φ := fun θ hθ φ ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 Real.pi).isPreconnected
      (fun τ hτ ↦ (hθd hU₂ τ hτ φ).differentiableWithinAt)
      (fun τ hτ ↦ by rw [← deriv_shift_eq (hθd hU₂ τ hτ φ)]; exact (hk τ hτ φ).1) hθ hpi2
  have hU₃_eq_h : ∀ θ ∈ Set.Ioo 0 Real.pi, ∀ φ, U₃ (θ, φ) = h φ + deriv g φ * efCot θ :=
    fun θ hθ φ ↦ by
      have hFd : ∀ τ ∈ Set.Ioo 0 Real.pi,
          HasDerivAt (fun t ↦ U₃ (t, φ) - deriv g φ * efCot t) 0 τ := fun τ hτ ↦ by
        have hsin : Real.sin τ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hτ.1 hτ.2)
        have h2 := (hk τ hτ φ).2.1
        rw [show (fun s ↦ U₂ (τ, φ + s)) = fun s ↦ g (φ + s) from
            funext fun s ↦ hU₂_eq τ hτ (φ + s),
          deriv_shift_eq (hg_diff φ), deriv_shift_eq (hθd hU₃ τ hτ φ)] at h2
        have hU₃v : deriv (fun t ↦ U₃ (t, φ)) τ = -(deriv g φ) / Real.sin τ ^ 2 := by
          have hs2 : Real.sin τ ^ 2 ≠ 0 := pow_ne_zero 2 hsin; field_simp [hs2]; linarith
        convert (hθd hU₃ τ hτ φ).hasDerivAt.sub
          ((hasDerivAt_efCot hsin).const_mul (deriv g φ)) using 1; rw [hU₃v]; ring
      have hFc := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 Real.pi).isPreconnected
        (fun τ hτ ↦ (hFd τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ ↦ (hFd τ hτ).deriv) hθ hpi2
      simp only [efCot_pi_div_two, mul_zero, sub_zero] at hFc; linarith
  have hh_const : ∀ φ, h φ = h 0 := fun φ ↦ is_const_of_deriv_eq_zero hh_diff (fun ψ ↦ by
    have h3 := (hk (Real.pi / 2) hpi2 ψ).2.2
    simp only [Real.cos_pi_div_two, zero_mul, zero_add, Real.sin_pi_div_two, one_mul] at h3
    rwa [← deriv_shift_eq (hh_diff ψ)]) φ 0
  set c₀ : ℝ := h 0
  have hU₃_eq : ∀ θ ∈ Set.Ioo 0 Real.pi, ∀ φ, U₃ (θ, φ) = c₀ + deriv g φ * efCot θ :=
    fun θ hθ φ ↦ by rw [hU₃_eq_h θ hθ φ, hh_const φ]
  have hg'_eq : deriv g = fun φ ↦ U₃ (Real.pi / 4, φ) - c₀ := funext fun φ ↦ by
    have h4 := hU₃_eq (Real.pi / 4) hpi4 φ; simp only [efCot_pi_div_four, mul_one] at h4; linarith
  have hg'_diff : Differentiable ℝ (deriv g) := by
    rw [hg'_eq]; exact fun φ ↦ (hφd hU₃ (Real.pi / 4) hpi4 φ).sub (differentiableAt_const c₀)
  have hode : ∀ φ, deriv (deriv g) φ = -g φ := fun φ ↦ by
    have h3 := (hk (Real.pi / 4) hpi4 φ).2.2
    have hder : deriv (fun ψ ↦ U₃ (Real.pi / 4, ψ)) φ = deriv (deriv g) φ := by
      rw [hg'_eq]; exact ((hφd hU₃ (Real.pi / 4) hpi4 φ).hasDerivAt.sub_const c₀).deriv.symm
    rw [hU₂_eq (Real.pi / 4) hpi4 φ, Real.cos_pi_div_four, Real.sin_pi_div_four,
      deriv_shift_eq (hφd hU₃ (Real.pi / 4) hpi4 φ), hder] at h3
    have hpos : Real.sqrt 2 / 2 ≠ 0 := by positivity
    linarith [mul_left_cancel₀ hpos (show Real.sqrt 2 / 2 * (g φ + deriv (deriv g) φ) =
      Real.sqrt 2 / 2 * 0 by linarith)]
  exact ⟨c₀, -g 0, deriv g 0, fun θ hθ φ ↦
    ⟨by rw [hU₂_eq θ hθ φ, (harmonic_oscillator_solution hg_diff hg'_diff hode φ).1],
     by rw [hU₃_eq θ hθ φ, (harmonic_oscillator_solution hg_diff hg'_diff hode φ).2]; ring⟩⟩

/-- **Lie-Algebraic Reformulation**: every differentiable solution `(U₂, U₃)` of the round `S²`
Killing equations on `(0, π) × ℝ` is induced by a unique `u ∈ so(3)` via `efSo3Vec u`. -/
theorem existsUnique_so3_of_sphere_killing {U₂ U₃ : ℝ × ℝ → ℝ}
    (hU₂ : DifferentiableOn ℝ U₂ (Set.Ioo 0 Real.pi ×ˢ Set.univ))
    (hU₃ : DifferentiableOn ℝ U₃ (Set.Ioo 0 Real.pi ×ˢ Set.univ))
    (hk : IsSphereKilling U₂ U₃) :
    ∃! u : LieAlgebra.Orthogonal.so (Fin 3) ℝ,
      ∀ x ∈ efExteriorDomain, ![0, 0, U₂ (x 2, x 3), U₃ (x 2, x 3)] = efSo3Vec u x := by
  obtain ⟨c₀, c₁, c₂, hc⟩ := exists_efCot_combo_of_sphere_killing hU₂ hU₃ hk
  refine ⟨TauCeti.soThreeEquiv ℝ ![c₁, c₂, c₀], fun x hx ↦ ?_, fun u hu ↦ ?_⟩
  · have hpair := hc (x 2) hx.2 (x 3)
    ext i; fin_cases i <;> simp [efSo3Vec_apply_zero, efSo3Vec_apply_one,
      efSo3Vec_apply_two, efSo3Vec_apply_three, hpair.1, hpair.2]
  · apply (TauCeti.soThreeEquiv ℝ).symm.injective; set d := (TauCeti.soThreeEquiv ℝ).symm u
    obtain ⟨h0, h1, h2⟩ := efCot_combo_unique (c₀ := c₀) (c₁ := c₁) (c₂ := c₂)
      (d₀ := d 2) (d₁ := d 0) (d₂ := d 1) fun θ hθ φ ↦ by
      have hx := hu (mkEfPt 0 1 θ φ) ⟨one_pos, hθ⟩; have hpair := hc θ hθ φ
      have h2 := congrFun hx 2; have h3 := congrFun hx 3
      simp only [mkEfPt_two, mkEfPt_three, Matrix.cons_val, efSo3Vec_apply_two,
        efSo3Vec_apply_three] at h2 h3
      exact ⟨by linarith [hpair.1, h2], by linarith [hpair.2, h3]⟩
    ext i; fin_cases i <;> simp [d, h0, h1, h2]

end SphereKillingIntegration

end Lorentzian
