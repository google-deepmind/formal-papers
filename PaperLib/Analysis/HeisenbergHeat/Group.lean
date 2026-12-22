module

public import PaperLib.Analysis.HomogeneousGroup.Defs
public import PaperLib.Analysis.MetricMeasure.AhlforsRegular
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The $n$-Dimensional Heisenberg Group, Korányi Metric, and Sub-Laplacian

This module develops the $n$-dimensional real Heisenberg group $\mathbf{H}_n = \mathbb{R}^{2n+1}$
(`HeisenbergGroupN n`), its Carnot dilations, the Korányi–Cygan gauge and left-invariant metric,
bi-invariant Lebesgue Haar measure, `SmoothHomogeneousGroup` and Ahlfors $(2n + 2)$-regular metric
measure space structures, left-invariant horizontal vector fields, and sub-Laplacian
$\Delta_{\mathrm{H}}$.

## Main declarations

- `HeisenbergGroupN`, `equivProd`, `mulEquivTauCeti`, `swapXY`, `homDimNat`, `dilation`,
  `dilationMulAut`
- `koranyiNorm`, `koranyiNorm_mul_le`, `abs_koranyiNorm_sub_le`, `koranyiNorm_sq_le_sum`,
  `sum_le_sqrt_two_mul_koranyiNorm_sq`, `instMetricSpace`, `isometry_mul_left`, `dist_dilation`
- `homeomorphProd`, `instIsTopologicalGroup`, `measurableEquivProd`, `instMeasureSpace`,
  `instSmoothHomogeneousGroup`, `map_dilation_volume`, `lintegral_comp_dilation`,
  `integral_comp_dilation`
- `unitKoranyiBallVol`, `volume_closedBall_eq`, `isUpperAhlforsRegularWith_volume`,
  `isAhlforsRegularWith_volume`, `instIsAhlforsRegularVolume`
- `leftFieldX`, `leftFieldY`, `centralDeriv`, `subLaplacian`,
  `leftFieldX_leftFieldY_sub_leftFieldY_leftFieldX`, `subLaplacian_eq_fderiv`,
  `subLaplacian_comp_dilation`, `subLaplacian_nonneg_of_isLocalMin`
- `nontrivial_heisenbergGroupN`, `exists_mul_ne_mul_comm`, `mul_comm_zero`,
  `homDim_heisenbergGroupN_one`
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-- The **$n$-dimensional real Heisenberg group** $\mathbf{H}_n = \mathbb{R}^{2n+1}$ in balanced
symplectic coordinates `(x, y, τ)` with multiplication
`(x, y, τ) * (x', y', τ') = (x + x', y + y', τ + τ' + 2 * (⟪x, y'⟫ - ⟪x', y⟫))`. -/
@[ext]
structure HeisenbergGroupN (n : ℕ) where
  /-- First horizontal Euclidean coordinate $x \in \mathbb{R}^n$. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Second horizontal Euclidean coordinate $y \in \mathbb{R}^n$. -/
  y : EuclideanSpace ℝ (Fin n)
  /-- Central vertical coordinate $\tau \in \mathbb{R}$. -/
  τ : ℝ

namespace HeisenbergGroupN

/-! ### 1. Group Structure, Product Equivalence, and Isomorphism with `TauCeti.HeisenbergGroup ℝ` -/

section GroupStructure
variable {n : ℕ}

private theorem inner_eq_sum (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u v = ∑ j : Fin n, u j * v j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- Balanced symplectic multiplication on `HeisenbergGroupN n`. -/
noncomputable instance instMul : Mul (HeisenbergGroupN n) :=
  ⟨fun η ζ ↦ ⟨η.x + ζ.x, η.y + ζ.y, η.τ + ζ.τ + 2 * (inner ℝ η.x ζ.y - inner ℝ ζ.x η.y)⟩⟩

/-- Identity element `⟨0, 0, 0⟩` of `HeisenbergGroupN n`. -/
instance instOne : One (HeisenbergGroupN n) := ⟨⟨0, 0, 0⟩⟩

/-- Inversion `⟨-η.x, -η.y, -η.τ⟩` on `HeisenbergGroupN n`. -/
instance instInv : Inv (HeisenbergGroupN n) := ⟨fun η ↦ ⟨-η.x, -η.y, -η.τ⟩⟩

@[simp, grind =] theorem mul_x (η ζ : HeisenbergGroupN n) : (η * ζ).x = η.x + ζ.x := rfl

@[simp, grind =] theorem mul_y (η ζ : HeisenbergGroupN n) : (η * ζ).y = η.y + ζ.y := rfl

@[simp, grind =] theorem mul_τ (η ζ : HeisenbergGroupN n) :
    (η * ζ).τ = η.τ + ζ.τ + 2 * (inner ℝ η.x ζ.y - inner ℝ ζ.x η.y) := rfl

@[simp, grind =] theorem one_x : (1 : HeisenbergGroupN n).x = 0 := rfl

@[simp, grind =] theorem one_y : (1 : HeisenbergGroupN n).y = 0 := rfl

@[simp, grind =] theorem one_τ : (1 : HeisenbergGroupN n).τ = 0 := rfl

@[simp, grind =] theorem inv_x (η : HeisenbergGroupN n) : η⁻¹.x = -η.x := rfl

@[simp, grind =] theorem inv_y (η : HeisenbergGroupN n) : η⁻¹.y = -η.y := rfl

@[simp, grind =] theorem inv_τ (η : HeisenbergGroupN n) : η⁻¹.τ = -η.τ := rfl

/-- `HeisenbergGroupN n` is a group under balanced symplectic multiplication. -/
noncomputable instance instGroup : Group (HeisenbergGroupN n) where
  mul_assoc η ζ ξ := by
    ext <;> [simp [add_assoc]; simp [add_assoc];
      (simp only [mul_x, mul_y, mul_τ, inner_add_left, inner_add_right]; ring)]
  one_mul η := by ext <;> simp
  mul_one η := by ext <;> simp
  inv_mul_cancel η := by
    ext <;> [simp; simp;
      (simp only [mul_τ, inv_x, inv_y, inv_τ, inner_neg_left, inner_neg_right, one_τ]; ring)]

/-- Underlying equivalence
`HeisenbergGroupN n ≃ EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ`. -/
def equivProd :
    HeisenbergGroupN n ≃ EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ where
  toFun η := (η.x, η.y, η.τ)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivProd_apply (η : HeisenbergGroupN n) :
    equivProd η = (η.x, η.y, η.τ) := rfl

@[simp, grind =] theorem equivProd_symm_apply
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    equivProd.symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

/-- Explicit group isomorphism `HeisenbergGroupN 1 ≃* TauCeti.HeisenbergGroup ℝ` sending
`(x, y, τ) ↦ ⟨x 0, y 0, (τ + 2 * x 0 * y 0) / 4⟩`. -/
noncomputable def mulEquivTauCeti : HeisenbergGroupN 1 ≃* TauCeti.HeisenbergGroup ℝ where
  toFun η := ⟨η.x 0, η.y 0, (η.τ + 2 * η.x 0 * η.y 0) / 4⟩
  invFun g := ⟨EuclideanSpace.single 0 g.x, EuclideanSpace.single 0 g.y, 4 * g.z - 2 * g.x * g.y⟩
  left_inv η := by ext i <;> [(fin_cases i; simp); (fin_cases i; simp); (dsimp; ring)]
  right_inv g := by ext <;> simp only [PiLp.single_apply, ↓reduceIte]; ring
  map_mul' η ζ := by
    ext <;> [simp; simp;
      (simp only [mul_x, mul_y, mul_τ, PiLp.add_apply, TauCeti.HeisenbergGroup.mul_z,
        inner_eq_sum, Fin.sum_univ_one]; ring)]

@[simp, grind =] theorem mulEquivTauCeti_apply (η : HeisenbergGroupN 1) :
    mulEquivTauCeti η = ⟨η.x 0, η.y 0, (η.τ + 2 * η.x 0 * η.y 0) / 4⟩ := rfl

@[simp, grind =] theorem mulEquivTauCeti_symm_apply (g : TauCeti.HeisenbergGroup ℝ) :
    mulEquivTauCeti.symm g =
      ⟨EuclideanSpace.single 0 g.x, EuclideanSpace.single 0 g.y, 4 * g.z - 2 * g.x * g.y⟩ := rfl

/-- The involutive group automorphism `(x, y, τ) ↦ (y, x, -τ)` of `HeisenbergGroupN n`,
conjugating left-invariant coordinate signs between opposite symplectic conventions. -/
noncomputable def swapXY : HeisenbergGroupN n ≃* HeisenbergGroupN n where
  toFun η := ⟨η.y, η.x, -η.τ⟩
  invFun η := ⟨η.y, η.x, -η.τ⟩
  left_inv η := by ext <;> simp
  right_inv η := by ext <;> simp
  map_mul' η ζ := by
    ext <;> [simp; simp;
      (simp only [mul_τ, real_inner_comm η.y ζ.x, real_inner_comm ζ.y η.x]; ring)]

@[simp, grind =] theorem swapXY_x (η : HeisenbergGroupN n) : (swapXY η).x = η.y := rfl

@[simp, grind =] theorem swapXY_y (η : HeisenbergGroupN n) : (swapXY η).y = η.x := rfl

@[simp, grind =] theorem swapXY_τ (η : HeisenbergGroupN n) : (swapXY η).τ = -η.τ := rfl

@[simp, grind =] theorem swapXY_symm : (swapXY (n := n)).symm = swapXY := rfl

@[simp, grind =] theorem swapXY_swapXY (η : HeisenbergGroupN n) : swapXY (swapXY η) = η := by
  ext <;> simp

end GroupStructure

/-! ### 2. Homogeneous Dimension and Anisotropic Dilations -/

section Dilation
variable {n : ℕ}

/-- The homogeneous dimension $Q = 2n + 2$ of $\mathbf{H}_n$ as a natural number. -/
abbrev homDimNat (n : ℕ) : ℕ := 2 * n + 2

/-- Anisotropic parabolic dilation $\delta_r(x, y, \tau) = (r x, r y, r^2 \tau)$. -/
def dilation (r : ℝ) (η : HeisenbergGroupN n) : HeisenbergGroupN n :=
  ⟨r • η.x, r • η.y, r ^ 2 * η.τ⟩

/-- Definitional unfolding of `HeisenbergGroupN.dilation`. -/
theorem dilation_def (r : ℝ) (η : HeisenbergGroupN n) :
    dilation r η = ⟨r • η.x, r • η.y, r ^ 2 * η.τ⟩ := rfl

@[simp, grind =] theorem dilation_x (r : ℝ) (η : HeisenbergGroupN n) :
    (dilation r η).x = r • η.x := rfl

@[simp, grind =] theorem dilation_y (r : ℝ) (η : HeisenbergGroupN n) :
    (dilation r η).y = r • η.y := rfl

@[simp, grind =] theorem dilation_τ (r : ℝ) (η : HeisenbergGroupN n) :
    (dilation r η).τ = r ^ 2 * η.τ := rfl

@[simp, grind =] theorem dilation_one (η : HeisenbergGroupN n) : dilation 1 η = η := by ext <;> simp

@[simp, grind =] theorem dilation_zero (η : HeisenbergGroupN n) : dilation 0 η = 1 := by
  ext <;> simp

@[simp, grind =] theorem dilation_apply_one (r : ℝ) :
    dilation r (1 : HeisenbergGroupN n) = 1 := by ext <;> simp

@[simp, grind =] theorem dilation_inv (r : ℝ) (η : HeisenbergGroupN n) :
    dilation r η⁻¹ = (dilation r η)⁻¹ := by ext <;> simp

/-- Anisotropic dilation preserves group multiplication for every $r \in \mathbb{R}$. -/
theorem dilation_mul (r : ℝ) (η ζ : HeisenbergGroupN n) :
    dilation r (η * ζ) = dilation r η * dilation r ζ := by
  ext <;> [simp [smul_add]; simp [smul_add];
    (simp only [dilation_x, dilation_y, dilation_τ, mul_τ, real_inner_smul_left,
      real_inner_smul_right]; ring)]

/-- Composition law $\delta_r(\delta_s(\eta)) = \delta_{rs}(\eta)$. -/
theorem dilation_dilation (r s : ℝ) (η : HeisenbergGroupN n) :
    dilation r (dilation s η) = dilation (r * s) η := by
  ext <;> [simp [mul_smul]; simp [mul_smul]; (simp only [dilation_τ]; ring)]

/-- For $r > 0$, anisotropic dilation $\delta_r$ as a group automorphism of `HeisenbergGroupN n`. -/
noncomputable def dilationMulAut (r : ℝ) (hr : 0 < r) :
    HeisenbergGroupN n ≃* HeisenbergGroupN n where
  toFun := dilation r
  invFun := dilation r⁻¹
  left_inv η := by rw [dilation_dilation, inv_mul_cancel₀ hr.ne', dilation_one]
  right_inv η := by rw [dilation_dilation, mul_inv_cancel₀ hr.ne', dilation_one]
  map_mul' := dilation_mul r

@[simp, grind =] theorem dilationMulAut_apply (r : ℝ) (hr : 0 < r) (η : HeisenbergGroupN n) :
    dilationMulAut r hr η = dilation r η := rfl

@[simp, grind =] theorem dilationMulAut_symm_apply (r : ℝ) (hr : 0 < r) (η : HeisenbergGroupN n) :
    (dilationMulAut r hr).symm η = dilation r⁻¹ η := rfl

end Dilation

/-! ### 3. Korányi–Cygan Homogeneous Gauge, Cygan Triangle Inequality, and Metric Space -/

section KoranyiMetric
variable {n : ℕ}

/-- The **Korányi–Cygan homogeneous gauge**
$|(x, y, \tau)|_{\mathbf{H}_n} = ((|x|^2 + |y|^2)^2 + \tau^2)^{1/4}$ on `HeisenbergGroupN n`. -/
noncomputable def koranyiNorm (η : HeisenbergGroupN n) : ℝ :=
  Real.sqrt (Real.sqrt ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ 2 + η.τ ^ 2))

/-- Definitional unfolding of `HeisenbergGroupN.koranyiNorm`. -/
theorem koranyiNorm_def (η : HeisenbergGroupN n) :
    koranyiNorm η = Real.sqrt (Real.sqrt ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ 2 + η.τ ^ 2)) := rfl

/-- Quarter-power formula `koranyiNorm η = ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ 2 + η.τ ^ 2) ^ (1 / 4)`. -/
theorem koranyiNorm_eq_rpow (η : HeisenbergGroupN n) :
    koranyiNorm η = ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ 2 + η.τ ^ 2) ^ ((1 : ℝ) / 4) := by
  rw [koranyiNorm_def, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  norm_num

/-- Nonnegativity of `koranyiNorm`. -/
theorem koranyiNorm_nonneg (η : HeisenbergGroupN n) : 0 ≤ koranyiNorm η := Real.sqrt_nonneg _

/-- Square formula `koranyiNorm η ^ 2 = √((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ 2 + η.τ ^ 2)`. -/
theorem koranyiNorm_sq_eq (η : HeisenbergGroupN n) :
    koranyiNorm η ^ 2 = Real.sqrt ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ 2 + η.τ ^ 2) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

/-- Fourth-power formula `koranyiNorm η ^ 4 = (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ 2 + η.τ ^ 2`. -/
theorem koranyiNorm_pow_four (η : HeisenbergGroupN n) :
    koranyiNorm η ^ 4 = (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ 2 + η.τ ^ 2 := by
  rw [show koranyiNorm η ^ 4 = (koranyiNorm η ^ 2) ^ 2 by ring, koranyiNorm_sq_eq,
    Real.sq_sqrt (by positivity)]

@[simp, grind =] theorem koranyiNorm_one : koranyiNorm (1 : HeisenbergGroupN n) = 0 := by
  simp [koranyiNorm_def]

@[simp, grind =] theorem koranyiNorm_eq_zero_iff {η : HeisenbergGroupN n} :
    koranyiNorm η = 0 ↔ η = 1 := by
  refine ⟨fun h ↦ ?_, fun hη ↦ hη ▸ koranyiNorm_one⟩
  have h4 : (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ 2 + η.τ ^ 2 = 0 := by rw [← koranyiNorm_pow_four, h]; norm_num
  have hxy : ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg η.τ, sq_nonneg (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2)]
  apply HeisenbergGroupN.ext
  · exact norm_eq_zero.mp (by nlinarith [norm_nonneg η.x, norm_nonneg η.y])
  · exact norm_eq_zero.mp (by nlinarith [norm_nonneg η.x, norm_nonneg η.y])
  · rw [one_τ]; nlinarith [sq_nonneg η.τ, sq_nonneg (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2)]

@[simp, grind =] theorem koranyiNorm_inv (η : HeisenbergGroupN n) :
    koranyiNorm η⁻¹ = koranyiNorm η := by simp [koranyiNorm_def]

/-- Degree-one homogeneity `koranyiNorm (dilation r η) = |r| * koranyiNorm η`. -/
theorem koranyiNorm_dilation (r : ℝ) (η : HeisenbergGroupN n) :
    koranyiNorm (dilation r η) = |r| * koranyiNorm η := by
  have h1 : (‖r • η.x‖ ^ 2 + ‖r • η.y‖ ^ 2) ^ 2 + (r ^ 2 * η.τ) ^ 2 =
      r ^ 4 * ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ 2 + η.τ ^ 2) := by
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [koranyiNorm_def, dilation_x, dilation_y, dilation_τ, h1, Real.sqrt_mul (by positivity),
    show Real.sqrt (r ^ 4) = r ^ 2 by
      rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg r)],
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, ← koranyiNorm_def]

/-- Horizontal quadratic bound `‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 ≤ koranyiNorm η ^ 2`. -/
theorem norm_sq_add_norm_sq_le_koranyiNorm_sq (η : HeisenbergGroupN n) :
    ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 ≤ koranyiNorm η ^ 2 := by
  rw [koranyiNorm_sq_eq]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg η.τ])

/-- First horizontal bound `‖η.x‖ ≤ koranyiNorm η`. -/
theorem norm_x_le_koranyiNorm (η : HeisenbergGroupN n) : ‖η.x‖ ≤ koranyiNorm η :=
  le_of_sq_le_sq (by linarith [norm_sq_add_norm_sq_le_koranyiNorm_sq η, sq_nonneg ‖η.y‖])
    (koranyiNorm_nonneg η)

/-- Second horizontal bound `‖η.y‖ ≤ koranyiNorm η`. -/
theorem norm_y_le_koranyiNorm (η : HeisenbergGroupN n) : ‖η.y‖ ≤ koranyiNorm η :=
  le_of_sq_le_sq (by linarith [norm_sq_add_norm_sq_le_koranyiNorm_sq η, sq_nonneg ‖η.x‖])
    (koranyiNorm_nonneg η)

/-- Vertical bound `|η.τ| ≤ koranyiNorm η ^ 2`. -/
theorem abs_τ_le_koranyiNorm_sq (η : HeisenbergGroupN n) : |η.τ| ≤ koranyiNorm η ^ 2 := by
  rw [koranyiNorm_sq_eq]; refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]; linarith [sq_nonneg (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2)]

/-- Upper coordinate equivalence `koranyiNorm η ^ 2 ≤ ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 + |η.τ|`. -/
theorem koranyiNorm_sq_le_sum (η : HeisenbergGroupN n) :
    koranyiNorm η ^ 2 ≤ ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 + |η.τ| := by
  rw [koranyiNorm_sq_eq]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [sq_abs η.τ, mul_nonneg (show 0 ≤ ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 by positivity) (abs_nonneg η.τ)]

/-- Lower coordinate equivalence `‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 + |η.τ| ≤ √2 * koranyiNorm η ^ 2`. -/
theorem sum_le_sqrt_two_mul_koranyiNorm_sq (η : HeisenbergGroupN n) :
    ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 + |η.τ| ≤ Real.sqrt 2 * koranyiNorm η ^ 2 := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt zero_le_two, show (koranyiNorm η ^ 2) ^ 2 = koranyiNorm η ^ 4 by ring,
    koranyiNorm_pow_four]
  nlinarith [sq_abs η.τ, sq_nonneg (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 - |η.τ|)]

/-- **Cygan's exact triangle inequality**: `koranyiNorm (η * ζ) ≤ koranyiNorm η + koranyiNorm ζ`. -/
theorem koranyiNorm_mul_le (η ζ : HeisenbergGroupN n) :
    koranyiNorm (η * ζ) ≤ koranyiNorm η + koranyiNorm ζ := by
  let w : HeisenbergGroupN n → ℂ := fun ξ ↦ ⟨‖ξ.x‖ ^ 2 + ‖ξ.y‖ ^ 2, ξ.τ⟩
  let z : HeisenbergGroupN n → EuclideanSpace ℂ (Fin n) :=
    fun ξ ↦ WithLp.toLp 2 fun j ↦ (⟨ξ.x j, ξ.y j⟩ : ℂ)
  have hw_norm : ∀ ξ, ‖w ξ‖ = koranyiNorm ξ ^ 2 := fun ξ ↦ by
    rw [Complex.norm_eq_sqrt_sq_add_sq, koranyiNorm_sq_eq]
  have hz_le : ∀ ξ, ‖z ξ‖ ≤ koranyiNorm ξ := fun ξ ↦ by
    refine le_of_sq_le_sq ?_ (koranyiNorm_nonneg ξ)
    have hsq : ‖z ξ‖ ^ 2 = ‖ξ.x‖ ^ 2 + ‖ξ.y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [z, Complex.norm_eq_sqrt_sq_add_sq, Real.norm_eq_abs, sq_abs]
        exact Real.sq_sqrt (by positivity)
    rw [hsq]; exact norm_sq_add_norm_sq_le_koranyiNorm_sq ξ
  have hinner_z : inner ℂ (z η) (z ζ) =
      ⟨inner ℝ η.x ζ.x + inner ℝ η.y ζ.y, inner ℝ η.x ζ.y - inner ℝ ζ.x η.y⟩ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; apply Complex.ext
    · simp only [Complex.re_sum, z, Pi.star_apply, Complex.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, inner_eq_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [Complex.im_sum, z, Pi.star_apply, Complex.star_def, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, inner_eq_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hw_mul : w (η * ζ) = w η + w ζ + 2 * inner ℂ (z η) (z ζ) := by
    apply Complex.ext
    · simp only [w, mul_x, mul_y, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, hinner_z, norm_add_sq_real]; ring
    · simp only [w, mul_τ, Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        hinner_z]; ring
  have htri := (norm_add_le (w η + w ζ) (2 * inner ℂ (z η) (z ζ))).trans
    (add_le_add_left (norm_add_le (w η) (w ζ)) _)
  rw [← hw_mul, hw_norm (η * ζ), hw_norm η, hw_norm ζ, norm_mul,
    show ‖(2 : ℂ)‖ = 2 by norm_num] at htri
  have hcs := (@norm_inner_le_norm ℂ _ _ _ _ (z η) (z ζ)).trans
    (mul_le_mul (hz_le η) (hz_le ζ) (norm_nonneg _) (koranyiNorm_nonneg η))
  exact le_of_sq_le_sq (by linarith) (add_nonneg (koranyiNorm_nonneg η) (koranyiNorm_nonneg ζ))

/-- Reverse triangle inequality `|koranyiNorm η - koranyiNorm ζ| ≤ koranyiNorm (ζ⁻¹ * η)`. -/
theorem abs_koranyiNorm_sub_le (η ζ : HeisenbergGroupN n) :
    |koranyiNorm η - koranyiNorm ζ| ≤ koranyiNorm (ζ⁻¹ * η) := by
  rw [abs_sub_le_iff]
  have h1 : koranyiNorm η ≤ koranyiNorm ζ + koranyiNorm (ζ⁻¹ * η) := by
    simpa [mul_inv_cancel_left] using koranyiNorm_mul_le ζ (ζ⁻¹ * η)
  have h2 : koranyiNorm ζ ≤ koranyiNorm η + koranyiNorm (ζ⁻¹ * η) := by
    have := koranyiNorm_mul_le η (η⁻¹ * ζ)
    rw [mul_inv_cancel_left, ← koranyiNorm_inv (η⁻¹ * ζ), mul_inv_rev, inv_inv] at this; exact this
  exact ⟨by linarith, by linarith⟩

/-- Left-invariant Korányi–Cygan `MetricSpace` on `HeisenbergGroupN n` with
`dist η ζ = koranyiNorm (ζ⁻¹ * η)`. -/
noncomputable instance instMetricSpace : MetricSpace (HeisenbergGroupN n) where
  dist η ζ := koranyiNorm (ζ⁻¹ * η)
  dist_self η := by simp
  dist_comm η ζ := by rw [← koranyiNorm_inv (ζ⁻¹ * η), mul_inv_rev, inv_inv]
  dist_triangle η ζ ξ := by
    rw [show ξ⁻¹ * η = (ξ⁻¹ * ζ) * (ζ⁻¹ * η) by group, add_comm]
    exact koranyiNorm_mul_le (ξ⁻¹ * ζ) (ζ⁻¹ * η)
  eq_of_dist_eq_zero {η ζ} h := (inv_mul_eq_one.mp (koranyiNorm_eq_zero_iff.mp h)).symm

/-- Formula for the Korányi distance: `dist η ζ = koranyiNorm (ζ⁻¹ * η)`. -/
theorem dist_eq (η ζ : HeisenbergGroupN n) : dist η ζ = koranyiNorm (ζ⁻¹ * η) := rfl

@[simp, grind =] theorem dist_one_right (η : HeisenbergGroupN n) : dist η 1 = koranyiNorm η := by
  simp [dist_eq]

@[simp, grind =] theorem dist_one_left (η : HeisenbergGroupN n) : dist 1 η = koranyiNorm η := by
  simp [dist_eq]

/-- Left multiplication on `HeisenbergGroupN n` is an isometry for the Korányi metric. -/
theorem isometry_mul_left (g : HeisenbergGroupN n) :
    Isometry (fun η : HeisenbergGroupN n ↦ g * η) :=
  Isometry.of_dist_eq fun η ζ ↦ by simp [dist_eq, mul_assoc]

/-- Anisotropic dilation scales Korányi distances by `|r|`. -/
theorem dist_dilation (r : ℝ) (η ζ : HeisenbergGroupN n) :
    dist (dilation r η) (dilation r ζ) = |r| * dist η ζ := by
  rw [dist_eq, dist_eq, ← dilation_inv, ← dilation_mul, koranyiNorm_dilation]

end KoranyiMetric

/-! ### 4. Product Homeomorphism, Topological Group, Borel Structure, and Haar Measure -/

section TopologyAndMeasure
variable {n : ℕ}

private abbrev ProdSpace (n : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ

private theorem lipschitzWith_x : LipschitzWith 1 (fun η : HeisenbergGroupN n ↦ η.x) :=
  LipschitzWith.of_dist_le_mul fun η ζ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm,
      show η.x - ζ.x = (ζ⁻¹ * η).x by simp [sub_eq_add_neg, add_comm], dist_eq]
    exact norm_x_le_koranyiNorm _

private theorem lipschitzWith_y : LipschitzWith 1 (fun η : HeisenbergGroupN n ↦ η.y) :=
  LipschitzWith.of_dist_le_mul fun η ζ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm,
      show η.y - ζ.y = (ζ⁻¹ * η).y by simp [sub_eq_add_neg, add_comm], dist_eq]
    exact norm_y_le_koranyiNorm _

private theorem abs_sub_τ_le_dist (η ζ : HeisenbergGroupN n) :
    |η.τ - ζ.τ| ≤ dist η ζ ^ 2 + 2 * (‖ζ.x‖ + ‖ζ.y‖) * dist η ζ := by
  let u := ζ⁻¹ * η
  have hux : u.x = η.x - ζ.x := by simp [u, sub_eq_add_neg, add_comm]
  have huy : u.y = η.y - ζ.y := by simp [u, sub_eq_add_neg, add_comm]
  have huτ : η.τ - ζ.τ = u.τ + 2 * (inner ℝ ζ.x u.y - inner ℝ u.x ζ.y) := by
    simp only [u, mul_τ, inv_x, inv_y, inv_τ, hux, huy, inner_neg_left, inner_neg_right,
      inner_sub_left, inner_sub_right]; ring
  have h1 : |u.τ| ≤ dist η ζ ^ 2 := abs_τ_le_koranyiNorm_sq u
  have h2 : |inner ℝ ζ.x u.y| ≤ ‖ζ.x‖ * dist η ζ := (abs_real_inner_le_norm ζ.x u.y).trans
    (mul_le_mul_of_nonneg_left (norm_y_le_koranyiNorm u) (norm_nonneg _))
  have h3 : |inner ℝ u.x ζ.y| ≤ ‖ζ.y‖ * dist η ζ := (abs_real_inner_le_norm u.x ζ.y).trans <| by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (norm_x_le_koranyiNorm u) (norm_nonneg _)
  have ha := abs_add_le u.τ (2 * (inner ℝ ζ.x u.y - inner ℝ u.x ζ.y))
  have hb : |2 * (inner ℝ ζ.x u.y - inner ℝ u.x ζ.y)| =
      2 * |inner ℝ ζ.x u.y - inner ℝ u.x ζ.y| := by rw [abs_mul, abs_of_pos zero_lt_two]
  have hc := abs_sub (inner ℝ ζ.x u.y) (inner ℝ u.x ζ.y)
  rw [huτ]; linarith

/-- Global coordinate homeomorphism
`HeisenbergGroupN n ≃ₜ EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ`. -/
noncomputable def homeomorphProd :
    HeisenbergGroupN n ≃ₜ EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ where
  toEquiv := equivProd
  continuous_toFun := by
    have hτ : Continuous (fun η : HeisenbergGroupN n ↦ η.τ) := by
      rw [Metric.continuous_iff]; intro ζ ε hε
      let M : ℝ := 1 + 2 * (‖ζ.x‖ + ‖ζ.y‖); have hM : 0 < M := by positivity
      refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun η hη ↦ ?_⟩
      have h1 : dist η ζ < 1 := lt_of_lt_of_le hη (min_le_left _ _)
      have h2 : dist η ζ < ε / M := lt_of_lt_of_le hη (min_le_right _ _)
      have hsq : dist η ζ ^ 2 ≤ dist η ζ := by nlinarith [dist_nonneg (x := η) (y := ζ)]
      rw [Real.dist_eq]
      calc |η.τ - ζ.τ| ≤ dist η ζ ^ 2 + 2 * (‖ζ.x‖ + ‖ζ.y‖) * dist η ζ := abs_sub_τ_le_dist η ζ
        _ ≤ M * dist η ζ := by dsimp [M]; nlinarith
        _ < M * (ε / M) := mul_lt_mul_of_pos_left h2 hM
        _ = ε := mul_div_cancel₀ ε hM.ne'
    exact lipschitzWith_x.continuous.prodMk (lipschitzWith_y.continuous.prodMk hτ)
  continuous_invFun := by
    rw [Metric.continuous_iff]; intro a ε hε
    let f : ProdSpace n → ℝ := fun b ↦ koranyiNorm ((equivProd.symm a)⁻¹ * equivProd.symm b)
    have hf_cont : Continuous f := by
      dsimp only [f, koranyiNorm]
      simp only [mul_x, mul_y, mul_τ, inv_x, inv_y, inv_τ, equivProd_symm_apply]; fun_prop
    have hfa : f a = 0 := by simp [f]
    have hcont : Tendsto f (𝓝 a) (𝓝 0) := by
      have h := hf_cont.continuousAt (x := a)
      rwa [ContinuousAt, hfa] at h
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp hcont ε hε
    refine ⟨δ, hδ, fun b hb ↦ ?_⟩
    have hfb := hball hb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (koranyiNorm_nonneg _)] at hfb
    exact hfb

@[simp, grind =] theorem homeomorphProd_apply (η : HeisenbergGroupN n) :
    homeomorphProd η = (η.x, η.y, η.τ) := rfl

@[simp, grind =] theorem homeomorphProd_symm_apply
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    homeomorphProd.symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

/-- `HeisenbergGroupN n` is a topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup (HeisenbergGroupN n) where
  continuous_mul := by
    rw [← homeomorphProd.comp_continuous_iff]
    exact (by fun_prop : Continuous fun q : ProdSpace n × ProdSpace n ↦
        (q.1.1 + q.2.1, q.1.2.1 + q.2.2.1,
          q.1.2.2 + q.2.2.2 + 2 * (inner ℝ q.1.1 q.2.2.1 - inner ℝ q.2.1 q.1.2.1))).comp
      (homeomorphProd.continuous.prodMap homeomorphProd.continuous)
  continuous_inv := by
    rw [← homeomorphProd.comp_continuous_iff]
    exact (by fun_prop : Continuous fun q : ProdSpace n ↦ (-q.1, -q.2.1, -q.2.2)).comp
      homeomorphProd.continuous

/-- `HeisenbergGroupN n` is second countable via `homeomorphProd`. -/
instance instSecondCountableTopology : SecondCountableTopology (HeisenbergGroupN n) :=
  homeomorphProd.isInducing.secondCountableTopology

/-- `HeisenbergGroupN n` is locally compact via `homeomorphProd`. -/
instance instLocallyCompactSpace : LocallyCompactSpace (HeisenbergGroupN n) :=
  homeomorphProd.isClosedEmbedding.locallyCompactSpace

/-- Canonical Borel `MeasureSpace` on `HeisenbergGroupN n` pushing forward Lebesgue measure. -/
noncomputable instance instMeasureSpace : MeasureSpace (HeisenbergGroupN n) where
  toMeasurableSpace := borel _
  volume := @Measure.map _ _ _ (borel _) homeomorphProd.symm volume

/-- `HeisenbergGroupN n` is a Borel space. -/
instance instBorelSpace : BorelSpace (HeisenbergGroupN n) := ⟨rfl⟩

/-- Measurable equivalence
`HeisenbergGroupN n ≃ᵐ EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ`. -/
noncomputable def measurableEquivProd :
    HeisenbergGroupN n ≃ᵐ EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ :=
  homeomorphProd.toMeasurableEquiv

@[simp, grind =] theorem measurableEquivProd_apply (η : HeisenbergGroupN n) :
    measurableEquivProd η = (η.x, η.y, η.τ) := rfl

@[simp, grind =] theorem measurableEquivProd_symm_apply
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    measurableEquivProd.symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

/-- Definitional formula for `volume` on `HeisenbergGroupN n`. -/
theorem volume_def :
    (volume : Measure (HeisenbergGroupN n)) = Measure.map measurableEquivProd.symm volume := rfl

private theorem measurePreserving_shear
    {fx fy : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hfx : MeasurePreserving fx volume volume) (hfy : MeasurePreserving fy volume volume)
    (hφ : Continuous φ) :
    MeasurePreserving (fun p : ProdSpace n ↦ (fx p.1, fy p.2.1, p.2.2 + φ (p.1, p.2.1)))
      volume volume := by
  have hskew : MeasurePreserving
      (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
        ((fx q.1.1, fy q.1.2), q.2 + φ q.1)) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact MeasurePreserving.skew_product (μc := volume) (μd := volume) (g := fun p τ ↦ τ + φ p)
      (hfx.prod hfy) (continuous_snd.add (hφ.comp continuous_fst)).measurable
      (Eventually.of_forall fun p ↦ (measurePreserving_add_right volume (φ p)).map_eq)
  exact volume_preserving_prodAssoc.comp (hskew.comp volume_preserving_prodAssoc.symm)

private theorem map_volume_eq_self {f : HeisenbergGroupN n → HeisenbergGroupN n}
    {F : ProdSpace n → ProdSpace n} (hf : Measurable f) (hF : MeasurePreserving F volume volume)
    (hconj : f ∘ measurableEquivProd.symm = measurableEquivProd.symm ∘ F) :
    Measure.map f (volume : Measure (HeisenbergGroupN n)) = volume := by
  rw [volume_def, Measure.map_map hf measurableEquivProd.symm.measurable, hconj,
    ← Measure.map_map measurableEquivProd.symm.measurable hF.measurable, hF.map_eq]

/-- Lebesgue pushforward `volume` on `HeisenbergGroupN n` is left-invariant. -/
instance instIsMulLeftInvariantVolume :
    (volume : Measure (HeisenbergGroupN n)).IsMulLeftInvariant where
  map_mul_left_eq_self g := map_volume_eq_self (by fun_prop)
    (measurePreserving_shear (measurePreserving_add_left volume g.x)
      (measurePreserving_add_left volume g.y)
      (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        g.τ + 2 * (inner ℝ g.x p.2 - inner ℝ p.1 g.y)))
    (by ext p <;> [simp; simp;
      (simp only [Function.comp_apply, mul_τ, measurableEquivProd_symm_apply]; ring)])

/-- Lebesgue pushforward `volume` on `HeisenbergGroupN n` is right-invariant. -/
instance instIsMulRightInvariantVolume :
    (volume : Measure (HeisenbergGroupN n)).IsMulRightInvariant where
  map_mul_right_eq_self g := map_volume_eq_self (by fun_prop)
    (measurePreserving_shear (measurePreserving_add_right volume g.x)
      (measurePreserving_add_right volume g.y)
      (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        g.τ + 2 * (inner ℝ p.1 g.y - inner ℝ g.x p.2)))
    (by ext p <;> [simp; simp;
      (simp only [Function.comp_apply, mul_τ, measurableEquivProd_symm_apply]; ring)])

/-- Lebesgue pushforward `volume` on `HeisenbergGroupN n` is inversion-invariant. -/
instance instIsInvInvariantVolume :
    (volume : Measure (HeisenbergGroupN n)).IsInvInvariant where
  inv_eq_self := by
    rw [Measure.inv_def]
    exact map_volume_eq_self continuous_inv.measurable
      ((Measure.measurePreserving_neg volume).prod
        ((Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)))
      (by ext p <;> simp)

/-- Every singleton in `HeisenbergGroupN n` has zero Lebesgue volume. -/
instance instNullSingletonClassVolume :
    MeasureTheory.NullSingletonClass (volume : Measure (HeisenbergGroupN n)) where
  measure_singleton η := by
    rw [volume_def,
      Measure.map_apply measurableEquivProd.symm.measurable (measurableSet_singleton η),
      show measurableEquivProd.symm ⁻¹' {η} = ({η.x} ×ˢ ({η.y} ×ˢ {η.τ})) by
        ext ⟨x, y, τ⟩; simp [HeisenbergGroupN.ext_iff],
      Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
      Real.volume_singleton, mul_zero, mul_zero]

end TopologyAndMeasure

/-! ### 5. `SmoothHomogeneousGroup` Instance and Dilation Scaling of `volume` -/

section SmoothHomogeneous
variable {n : ℕ}

/-- Global coordinate homeomorphism `HeisenbergGroupN n ≃ₜ (Fin (2 * n + 1) → ℝ)`. -/
noncomputable def coords : HeisenbergGroupN n ≃ₜ (Fin (2 * n + 1) → ℝ) where
  toFun η i :=
    if h1 : i.val < n then η.x ⟨i.val, h1⟩
    else if h2 : i.val < 2 * n then η.y ⟨i.val - n, by omega⟩
    else η.τ
  invFun u :=
    ⟨WithLp.toLp 2 (fun j : Fin n ↦ u ⟨j.val, by omega⟩),
     WithLp.toLp 2 (fun j : Fin n ↦ u ⟨n + j.val, by omega⟩),
     u ⟨2 * n, by omega⟩⟩
  left_inv η := by
    ext j
    · simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
    · simp only [show ¬ n + j.val < n by omega, show n + j.val < 2 * n by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left, Fin.eta]
    · simp only [show ¬ 2 * n < n by omega, show ¬ 2 * n < 2 * n by omega, ↓reduceDIte]
  right_inv u := by
    ext i; dsimp only; split_ifs with h1 h2
    · simp only [Fin.eta]
    · congr 1; ext; dsimp; omega
    · congr 1; ext; dsimp; omega
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_; dsimp only; split_ifs with h1 h2
    · exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨i.val, h1⟩).comp
        (continuous_fst.comp homeomorphProd.continuous)
    · exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨i.val - n, by omega⟩).comp
        (continuous_fst.comp (continuous_snd.comp homeomorphProd.continuous))
    · exact continuous_snd.comp (continuous_snd.comp homeomorphProd.continuous)
  continuous_invFun := by
    rw [← homeomorphProd.comp_continuous_iff]
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_
      (continuous_apply (⟨2 * n, by omega⟩ : Fin (2 * n + 1))))
    · exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
        (continuous_pi fun j ↦ continuous_apply (⟨j.val, by omega⟩ : Fin (2 * n + 1)))
    · exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
        (continuous_pi fun j ↦ continuous_apply (⟨n + j.val, by omega⟩ : Fin (2 * n + 1)))

@[simp] private theorem coords_symm_x (u : Fin (2 * n + 1) → ℝ) (j : Fin n) :
    (coords.symm u).x j = u ⟨j.val, by omega⟩ := rfl

@[simp] private theorem coords_symm_y (u : Fin (2 * n + 1) → ℝ) (j : Fin n) :
    (coords.symm u).y j = u ⟨n + j.val, by omega⟩ := rfl

@[simp] private theorem coords_symm_τ (u : Fin (2 * n + 1) → ℝ) :
    (coords.symm u).τ = u ⟨2 * n, by omega⟩ := rfl

@[simp] private theorem coords_apply_lt (η : HeisenbergGroupN n) (j : Fin n) :
    coords η ⟨j.val, by omega⟩ = η.x j := by
  change (if h1 : j.val < n then η.x ⟨j.val, h1⟩ else _) = η.x j; simp [j.isLt]

@[simp] private theorem coords_apply_add (η : HeisenbergGroupN n) (j : Fin n) :
    coords η ⟨n + j.val, by omega⟩ = η.y j := by
  change (if h1 : n + j.val < n then _ else if h2 : n + j.val < 2 * n then _ else _) = η.y j
  simp [show ¬ n + j.val < n by omega, show n + j.val < 2 * n by omega]

@[simp] private theorem coords_apply_last (η : HeisenbergGroupN n) :
    coords η ⟨2 * n, by omega⟩ = η.τ := by
  change (if h1 : 2 * n < n then _ else if h2 : 2 * n < 2 * n then _ else η.τ) = η.τ
  simp [show ¬ 2 * n < n by omega]

private theorem map_coords_symm_volume :
    Measure.map (coords (n := n)).symm volume = (volume : Measure (HeisenbergGroupN n)) := by
  let eL : Fin n ≃ {i : Fin (2 * n) // i.val < n} :=
    ⟨fun j ↦ ⟨⟨j.val, by omega⟩, j.isLt⟩, fun i ↦ ⟨i.val.val, i.property⟩,
      fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩
  let eR : Fin n ≃ {i : Fin (2 * n) // ¬ i.val < n} :=
    ⟨fun j ↦ ⟨⟨n + j.val, by omega⟩, by dsimp; omega⟩,
      fun i ↦ ⟨i.val.val - n, by have := i.val.isLt; have := i.property; omega⟩,
      fun _ ↦ by ext; dsimp; omega, fun i ↦ by ext; dsimp; have := i.property; omega⟩
  let eSplit :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (2 * n) ↦ ℝ) (fun i ↦ i.val < n)
  let eFull : (Fin (2 * n + 1) → ℝ) ≃ᵐ ProdSpace n :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2 * n + 1) ↦ ℝ) (Fin.last (2 * n))).trans <|
      (MeasurableEquiv.prodCongr (.refl ℝ) <| eSplit.trans <| MeasurableEquiv.prodCongr
        ((MeasurableEquiv.arrowCongr' eL.symm (.refl ℝ)).trans (MeasurableEquiv.toLp 2 (Fin n → ℝ)))
        ((MeasurableEquiv.arrowCongr' eR.symm (.refl ℝ)).trans (MeasurableEquiv.toLp 2 (Fin n → ℝ)))
      ).trans <| (MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc
  have heFull_mp : MeasurePreserving eFull volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (2 * n + 1) ↦ ℝ) (Fin.last (2 * n))).trans <|
      ((MeasurePreserving.id volume).prod <|
        (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin (2 * n) ↦ ℝ)
            (fun i ↦ i.val < n)).trans <|
          ((volume_preserving_arrowCongr' eL.symm (.refl ℝ) (MeasurePreserving.id volume)).trans
              (PiLp.volume_preserving_toLp (Fin n))).prod
            ((volume_preserving_arrowCongr' eR.symm (.refl ℝ) (MeasurePreserving.id volume)).trans
              (PiLp.volume_preserving_toLp (Fin n)))).trans <|
      (Measure.measurePreserving_swap).trans volume_preserving_prodAssoc
  have hcomp : ((coords (n := n)).symm : (Fin (2 * n + 1) → ℝ) → HeisenbergGroupN n) =
      measurableEquivProd.symm ∘ eFull := by
    ext u j
    · change u ⟨j.val, by omega⟩ = u ((Fin.last (2 * n)).succAbove ⟨j.val, by omega⟩)
      rw [Fin.succAbove_last]; rfl
    · change u ⟨n + j.val, by omega⟩ = u ((Fin.last (2 * n)).succAbove ⟨n + j.val, by omega⟩)
      rw [Fin.succAbove_last]; rfl
    · rfl
  rw [volume_def, hcomp, ← Measure.map_map measurableEquivProd.symm.measurable eFull.measurable,
    heFull_mp.map_eq]

/-- `HeisenbergGroupN n` is a smooth homogeneous Lie group (`SmoothHomogeneousGroup`) of
topological dimension `2 * n + 1`, weights `(1, ..., 1, 2)`, and homogeneous dimension
`2 * n + 2`. -/
noncomputable instance instSmoothHomogeneousGroup :
    SmoothHomogeneousGroup (HeisenbergGroupN n) where
  dim := 2 * n + 1
  coords := coords
  coords_one := by
    ext i; change (if h : i.val < n then _ else if h' : i.val < 2 * n then _ else _) = 0
    split_ifs <;> simp
  weights := fun i ↦ if i.val < 2 * n then 1 else 2
  weights_pos i := by split_ifs <;> norm_num
  dilation_mul_raw {r} _ η ζ := by
    ext j
    · simp only [mul_x, PiLp.add_apply, coords_symm_x, coords_apply_lt,
        show j.val < 2 * n by omega, ↓reduceIte, Real.rpow_one]; ring
    · simp only [mul_y, PiLp.add_apply, coords_symm_y, coords_apply_add,
        show n + j.val < 2 * n by omega, ↓reduceIte, Real.rpow_one]; ring
    · simp only [mul_τ, coords_symm_τ, coords_apply_last, show ¬ 2 * n < 2 * n by omega,
        ↓reduceIte, Real.rpow_two, inner_eq_sum, coords_symm_x, coords_symm_y,
        coords_apply_lt, coords_apply_add, show ∀ k : Fin n, k.val < 2 * n from fun k ↦ by omega,
        show ∀ k : Fin n, n + k.val < 2 * n from fun k ↦ by omega, Real.rpow_one]
      have hmul : ∀ f g : Fin n → ℝ, ∑ k : Fin n, r * f k * (r * g k) =
          r ^ 2 * ∑ k : Fin n, f k * g k := fun f g ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmul, hmul]; ring
  isLeftInvariant_haarMeasure := by
    rw [map_coords_symm_volume]; exact instIsMulLeftInvariantVolume
  isRightInvariant_haarMeasure := by
    rw [map_coords_symm_volume]; exact instIsMulRightInvariantVolume
  contDiff_mul_coords := by
    refine contDiff_pi.mpr fun i ↦ ?_
    have hfst : ∀ k : Fin (2 * n + 1),
        ContDiff ℝ ⊤ (fun p : (Fin (2 * n + 1) → ℝ) × (Fin (2 * n + 1) → ℝ) ↦ p.1 k) := fun k ↦
      (contDiff_apply ℝ (fun _ : Fin (2 * n + 1) ↦ ℝ) k).comp contDiff_fst
    have hsnd : ∀ k : Fin (2 * n + 1),
        ContDiff ℝ ⊤ (fun p : (Fin (2 * n + 1) → ℝ) × (Fin (2 * n + 1) → ℝ) ↦ p.2 k) := fun k ↦
      (contDiff_apply ℝ (fun _ : Fin (2 * n + 1) ↦ ℝ) k).comp contDiff_snd
    by_cases h1 : i.val < n
    · have hi : i = ⟨(⟨i.val, h1⟩ : Fin n).val, by omega⟩ := by ext; rfl
      rw [show (fun p : (Fin (2 * n + 1) → ℝ) × (Fin (2 * n + 1) → ℝ) ↦
          coords (coords.symm p.1 * coords.symm p.2) i) = fun p ↦ p.1 i + p.2 i by
        ext p; rw [hi, coords_apply_lt]; simp]
      exact (hfst i).add (hsnd i)
    · by_cases h2 : i.val < 2 * n
      · have hi : i = ⟨n + (⟨i.val - n, by omega⟩ : Fin n).val, by omega⟩ := by ext; dsimp; omega
        rw [show (fun p : (Fin (2 * n + 1) → ℝ) × (Fin (2 * n + 1) → ℝ) ↦
            coords (coords.symm p.1 * coords.symm p.2) i) = fun p ↦ p.1 i + p.2 i by
          ext p; rw [hi, coords_apply_add]; simp]
        exact (hfst i).add (hsnd i)
      · have hi : i = ⟨2 * n, by omega⟩ := by ext; dsimp; omega
        rw [show (fun p : (Fin (2 * n + 1) → ℝ) × (Fin (2 * n + 1) → ℝ) ↦
            coords (coords.symm p.1 * coords.symm p.2) i) = fun p ↦
              p.1 ⟨2 * n, by omega⟩ + p.2 ⟨2 * n, by omega⟩ +
                2 * ((∑ j : Fin n, p.1 ⟨j.val, by omega⟩ * p.2 ⟨n + j.val, by omega⟩) -
                  (∑ j : Fin n, p.2 ⟨j.val, by omega⟩ * p.1 ⟨n + j.val, by omega⟩)) by
          ext p; rw [hi]; simp [inner_eq_sum]]
        exact ((hfst _).add (hsnd _)).add <| contDiff_const.mul <|
          (ContDiff.sum fun _ _ ↦ (hfst _).mul (hsnd _)).sub
            (ContDiff.sum fun _ _ ↦ (hsnd _).mul (hfst _))
  contDiff_inv_coords := by
    refine contDiff_pi.mpr fun i ↦ ?_
    rw [show (fun u : Fin (2 * n + 1) → ℝ ↦ coords (coords.symm u)⁻¹ i) = fun u ↦ -u i by
      ext u; by_cases h1 : i.val < n
      · have hi : i = ⟨(⟨i.val, h1⟩ : Fin n).val, by omega⟩ := by ext; rfl
        rw [hi, coords_apply_lt]; simp
      · by_cases h2 : i.val < 2 * n
        · have hi : i = ⟨n + (⟨i.val - n, by omega⟩ : Fin n).val, by omega⟩ := by ext; dsimp; omega
          rw [hi, coords_apply_add]; simp
        · have hi : i = ⟨2 * n, by omega⟩ := by ext; dsimp; omega
          rw [hi]; simp]
    exact (contDiff_apply ℝ (fun _ : Fin (2 * n + 1) ↦ ℝ) i).neg

@[simp] theorem dim_eq : HomogeneousGroup.dim (HeisenbergGroupN n) = 2 * n + 1 := rfl

@[simp] theorem homDim_eq : HomogeneousGroup.homDim (HeisenbergGroupN n) = 2 * n + 2 := by
  change ∑ i : Fin (2 * n + 1), (if i.val < 2 * n then (1 : ℝ) else 2) = 2 * n + 2
  rw [Fin.sum_univ_castSucc]
  simp only [show ¬ (Fin.last (2 * n)).val < 2 * n by simp,
    show ∀ i : Fin (2 * n), (i.castSucc : Fin (2 * n + 1)).val < 2 * n from fun i ↦ i.isLt,
    ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_mul, Nat.cast_ofNat]

/-- The homogeneous-group Haar measure on `HeisenbergGroupN n` equals `volume`. -/
theorem haarMeasure_eq_volume : HomogeneousGroup.haarMeasure (HeisenbergGroupN n) = volume :=
  map_coords_symm_volume

/-- The homogeneous-group dilation agrees with `HeisenbergGroupN.dilation` for all
$r \in \mathbb{R}$. -/
theorem homogeneousGroup_dilation_eq (r : ℝ) (η : HeisenbergGroupN n) :
    HomogeneousGroup.dilation r η = dilation r η := by
  ext j
  · simp [HomogeneousGroup.dilation_def, HomogeneousGroup.coords, HomogeneousGroup.weights,
      show j.val < 2 * n by omega]
  · simp [HomogeneousGroup.dilation_def, HomogeneousGroup.coords, HomogeneousGroup.weights,
      show n + j.val < 2 * n by omega]
  · simp [HomogeneousGroup.dilation_def, HomogeneousGroup.coords, HomogeneousGroup.weights]

/-- Pushforward of `volume` under a positive dilation $\delta_r$ scales by $r^{-(2n+2)}$. -/
theorem map_dilation_volume {r : ℝ} (hr : 0 < r) :
    Measure.map (dilation r) (volume : Measure (HeisenbergGroupN n)) =
      ENNReal.ofReal (r ^ (-(2 * n + 2 : ℝ))) • volume := by
  rw [show (dilation r : HeisenbergGroupN n → HeisenbergGroupN n) = HomogeneousGroup.dilation r from
    funext fun η ↦ (homogeneousGroup_dilation_eq r η).symm,
    ← haarMeasure_eq_volume, HomogeneousGroup.map_dilation_haarMeasure hr, homDim_eq]

/-- Image of any set $s \subseteq \mathbf{H}_n$ under $\delta_r$ ($r > 0$) has volume
$r^{2n+2} \cdot \mathrm{vol}(s)$. -/
theorem volume_image_dilation {r : ℝ} (hr : 0 < r) (s : Set (HeisenbergGroupN n)) :
    volume (dilation r '' s) = ENNReal.ofReal (r ^ (2 * n + 2 : ℝ)) * volume s := by
  rw [show (dilation r : HeisenbergGroupN n → HeisenbergGroupN n) = HomogeneousGroup.dilation r from
    funext fun η ↦ (homogeneousGroup_dilation_eq r η).symm,
    ← haarMeasure_eq_volume, HomogeneousGroup.haarMeasure_image_dilation hr, homDim_eq]

/-- Change of variables in the Lebesgue integral under a positive dilation $\delta_r$. -/
theorem lintegral_comp_dilation {r : ℝ} (hr : 0 < r) (f : HeisenbergGroupN n → ℝ≥0∞) :
    ∫⁻ η : HeisenbergGroupN n, f (dilation r η) =
      ENNReal.ofReal (r ^ (-(2 * n + 2 : ℝ))) * ∫⁻ η : HeisenbergGroupN n, f η := by
  simp_rw [← homogeneousGroup_dilation_eq, ← haarMeasure_eq_volume]
  rw [HomogeneousGroup.lintegral_comp_dilation hr, homDim_eq]

/-- Change of variables in the Bochner integral under a positive dilation $\delta_r$. -/
theorem integral_comp_dilation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (f : HeisenbergGroupN n → E) :
    ∫ η : HeisenbergGroupN n, f (dilation r η) =
      r ^ (-(2 * n + 2 : ℝ)) • ∫ η : HeisenbergGroupN n, f η := by
  simp_rw [← homogeneousGroup_dilation_eq, ← haarMeasure_eq_volume]
  rw [HomogeneousGroup.integral_comp_dilation hr, homDim_eq]

/-- Real-valued specialization of `integral_comp_dilation`. -/
theorem integral_comp_dilation_real {r : ℝ} (hr : 0 < r) (f : HeisenbergGroupN n → ℝ) :
    ∫ η : HeisenbergGroupN n, f (dilation r η) =
      r ^ (-(2 * n + 2 : ℝ)) * ∫ η : HeisenbergGroupN n, f η := by
  simpa [smul_eq_mul] using integral_comp_dilation hr f

end SmoothHomogeneous

/-! ### 6. Exact Korányi Ball Volume Scaling and Ahlfors $(2n + 2)$-Regularity -/

section AhlforsRegularity
variable {n : ℕ}

/-- Volume of the closed unit Korányi ball $\overline{B}(1, 1) \subseteq \mathbf{H}_n$. -/
noncomputable def unitKoranyiBallVol (n : ℕ) : ℝ≥0∞ :=
  volume (Metric.closedBall (1 : HeisenbergGroupN n) 1)

/-- Definitional unfolding of `HeisenbergGroupN.unitKoranyiBallVol`. -/
theorem unitKoranyiBallVol_def (n : ℕ) :
    unitKoranyiBallVol n = volume (Metric.closedBall (1 : HeisenbergGroupN n) 1) := rfl

/-- The closed unit Korányi ball has strictly positive Haar volume. -/
theorem unitKoranyiBallVol_pos (n : ℕ) : 0 < unitKoranyiBallVol n := by
  rw [unitKoranyiBallVol_def, ← haarMeasure_eq_volume]
  exact (Metric.isOpen_ball.measure_pos (HomogeneousGroup.haarMeasure (HeisenbergGroupN n))
    ⟨1, Metric.mem_ball_self zero_lt_one⟩).trans_le (measure_mono Metric.ball_subset_closedBall)

/-- The closed unit Korányi ball has finite Haar volume. -/
theorem unitKoranyiBallVol_lt_top (n : ℕ) : unitKoranyiBallVol n < ⊤ := by
  rw [unitKoranyiBallVol_def, ← haarMeasure_eq_volume]
  have hK : IsCompact (homeomorphProd.symm ''
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ×ˢ
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ×ˢ
        Metric.closedBall (0 : ℝ) 1)) :=
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _))).image homeomorphProd.symm.continuous
  refine (measure_mono fun η hη ↦ ?_).trans_lt hK.measure_lt_top
  have hnorm : koranyiNorm η ≤ 1 := by simpa [Metric.mem_closedBall] using hη
  refine ⟨homeomorphProd η, ⟨?_, ?_, ?_⟩, homeomorphProd.symm_apply_apply η⟩
  · rw [Metric.mem_closedBall, dist_zero_right]; exact (norm_x_le_koranyiNorm η).trans hnorm
  · rw [Metric.mem_closedBall, dist_zero_right]; exact (norm_y_le_koranyiNorm η).trans hnorm
  · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact (abs_τ_le_koranyiNorm_sq η).trans (by nlinarith [koranyiNorm_nonneg η])

/-- **Exact Korányi closed-ball volume scaling**: for all $\eta \in \mathbf{H}_n$ and $r \ge 0$,
$\mathrm{vol}(\overline{B}(\eta, r)) = \mathrm{vol}(\overline{B}(1, 1)) \cdot r^{2n+2}$. -/
theorem volume_closedBall_eq (η : HeisenbergGroupN n) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall η r) = unitKoranyiBallVol n * ENNReal.ofReal (r ^ (2 * n + 2)) := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp [zero_pow (by omega : 2 * n + 2 ≠ 0)]
  · have himg : Metric.closedBall η r =
        (fun ζ ↦ η⁻¹ * ζ) ⁻¹' (dilation r '' Metric.closedBall (1 : HeisenbergGroupN n) 1) := by
      ext ζ; constructor
      · intro hζ
        refine ⟨dilation r⁻¹ (η⁻¹ * ζ), ?_, by
          dsimp only; rw [dilation_dilation, mul_inv_cancel₀ hpos.ne', dilation_one]⟩
        rw [Metric.mem_closedBall, dist_one_right, koranyiNorm_dilation,
          abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos, mul_one]
        simpa [Metric.mem_closedBall, dist_eq] using hζ
      · rintro ⟨ξ, hξ, hξeq⟩
        have hξ' : koranyiNorm ξ ≤ 1 := by simpa [Metric.mem_closedBall] using hξ
        dsimp only at hξeq
        rw [Metric.mem_closedBall, dist_eq, ← hξeq, koranyiNorm_dilation, abs_of_pos hpos]
        nlinarith
    rw [himg, measure_preimage_mul, volume_image_dilation hpos,
      show (r ^ (2 * n + 2 : ℝ)) = r ^ (2 * n + 2) by
        rw [show (2 * n + 2 : ℝ) = ((2 * n + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast],
      mul_comm, unitKoranyiBallVol_def]

private theorem volume_closedBall_eq_toNNReal (η : HeisenbergGroupN n) {r : ℝ} (hr : 0 < r) :
    volume (Metric.closedBall η r) =
      (unitKoranyiBallVol n).toNNReal * ENNReal.ofReal r ^ (2 * n + 2 : ℝ) := by
  rw [volume_closedBall_eq η hr.le, ENNReal.coe_toNNReal (unitKoranyiBallVol_lt_top n).ne,
    ENNReal.ofReal_rpow_of_pos hr,
    show (2 * n + 2 : ℝ) = ((2 * n + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

/-- `volume` on `HeisenbergGroupN n` is upper Ahlfors $(2n + 2)$-regular with sharp constant
`(unitKoranyiBallVol n).toNNReal`. -/
theorem isUpperAhlforsRegularWith_volume (n : ℕ) :
    MeasureTheory.IsUpperAhlforsRegularWith (2 * n + 2 : ℝ)
      (unitKoranyiBallVol n).toNNReal (volume : Measure (HeisenbergGroupN n)) :=
  ⟨ENNReal.toNNReal_pos (unitKoranyiBallVol_pos n).ne' (unitKoranyiBallVol_lt_top n).ne,
    fun η _ hr ↦ (volume_closedBall_eq_toNNReal η hr).le⟩

/-- `volume` on `HeisenbergGroupN n` is two-sided Ahlfors $(2n + 2)$-regular with sharp constants
`C₁ = C₂ = (unitKoranyiBallVol n).toNNReal`. -/
theorem isAhlforsRegularWith_volume (n : ℕ) :
    MeasureTheory.IsAhlforsRegularWith (2 * n + 2 : ℝ)
      (unitKoranyiBallVol n).toNNReal (unitKoranyiBallVol n).toNNReal
      (volume : Measure (HeisenbergGroupN n)) :=
  ⟨⟨ENNReal.toNNReal_pos (unitKoranyiBallVol_pos n).ne' (unitKoranyiBallVol_lt_top n).ne,
      fun η _ hr _ ↦ (volume_closedBall_eq_toNNReal η hr).ge⟩,
    isUpperAhlforsRegularWith_volume n⟩

/-- Typeclass instance witnessing that `volume` on `HeisenbergGroupN n` is Ahlfors
$(2n + 2)$-regular. -/
instance instIsAhlforsRegularVolume (n : ℕ) :
    MeasureTheory.IsAhlforsRegular (2 * n + 2 : ℝ) (volume : Measure (HeisenbergGroupN n)) :=
  (isAhlforsRegularWith_volume n).isAhlforsRegular

end AhlforsRegularity

/-! ### 7. Left-Invariant Horizontal Vector Fields, Commutation Relations, and Sub-Laplacian -/

section SubLaplacian
variable {n : ℕ}

/-- The $j$-th left-invariant horizontal vector field $X_j$ on `HeisenbergGroupN n`. -/
noncomputable def leftFieldX (j : Fin n) (f : HeisenbergGroupN n → ℝ)
    (η : HeisenbergGroupN n) : ℝ :=
  deriv (fun s : ℝ ↦ f (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) 0

/-- Definitional unfolding of `HeisenbergGroupN.leftFieldX`. -/
theorem leftFieldX_def (j : Fin n) (f : HeisenbergGroupN n → ℝ) (η : HeisenbergGroupN n) :
    leftFieldX j f η = deriv (fun s : ℝ ↦ f (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) 0 := rfl

/-- The $j$-th left-invariant horizontal vector field $Y_j$ on `HeisenbergGroupN n`. -/
noncomputable def leftFieldY (j : Fin n) (f : HeisenbergGroupN n → ℝ)
    (η : HeisenbergGroupN n) : ℝ :=
  deriv (fun s : ℝ ↦ f (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) 0

/-- Definitional unfolding of `HeisenbergGroupN.leftFieldY`. -/
theorem leftFieldY_def (j : Fin n) (f : HeisenbergGroupN n → ℝ) (η : HeisenbergGroupN n) :
    leftFieldY j f η = deriv (fun s : ℝ ↦ f (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) 0 := rfl

/-- The central vertical derivative $T = \partial_\tau$ on `HeisenbergGroupN n`. -/
noncomputable def centralDeriv (f : HeisenbergGroupN n → ℝ) (η : HeisenbergGroupN n) : ℝ :=
  deriv (fun s : ℝ ↦ f (η * ⟨0, 0, s⟩)) 0

/-- Definitional unfolding of `HeisenbergGroupN.centralDeriv`. -/
theorem centralDeriv_def (f : HeisenbergGroupN n → ℝ) (η : HeisenbergGroupN n) :
    centralDeriv f η = deriv (fun s : ℝ ↦ f (η * ⟨0, 0, s⟩)) 0 := rfl

/-- The **sub-Laplacian** $\Delta_{\mathrm{H}} f = \sum_{j = 1}^n (X_j^2 f + Y_j^2 f)$. -/
noncomputable def subLaplacian (f : HeisenbergGroupN n → ℝ) (η : HeisenbergGroupN n) : ℝ :=
  ∑ j : Fin n, (leftFieldX j (leftFieldX j f) η + leftFieldY j (leftFieldY j f) η)

/-- Definitional unfolding of `HeisenbergGroupN.subLaplacian`. -/
theorem subLaplacian_def (f : HeisenbergGroupN n → ℝ) (η : HeisenbergGroupN n) :
    subLaplacian f η =
      ∑ j : Fin n, (leftFieldX j (leftFieldX j f) η + leftFieldY j (leftFieldY j f) η) := rfl

/-- Left-invariance of `leftFieldX`. -/
theorem leftFieldX_comp_mul_left (j : Fin n) (f : HeisenbergGroupN n → ℝ)
    (g η : HeisenbergGroupN n) : leftFieldX j (fun ξ ↦ f (g * ξ)) η = leftFieldX j f (g * η) := by
  simp only [leftFieldX_def, mul_assoc]

/-- Left-invariance of `leftFieldY`. -/
theorem leftFieldY_comp_mul_left (j : Fin n) (f : HeisenbergGroupN n → ℝ)
    (g η : HeisenbergGroupN n) : leftFieldY j (fun ξ ↦ f (g * ξ)) η = leftFieldY j f (g * η) := by
  simp only [leftFieldY_def, mul_assoc]

/-- Left-invariance of `centralDeriv`. -/
theorem centralDeriv_comp_mul_left (f : HeisenbergGroupN n → ℝ) (g η : HeisenbergGroupN n) :
    centralDeriv (fun ξ ↦ f (g * ξ)) η = centralDeriv f (g * η) := by
  simp only [centralDeriv_def, mul_assoc]

/-- Left-invariance of `subLaplacian`. -/
theorem subLaplacian_comp_mul_left (f : HeisenbergGroupN n → ℝ) (g η : HeisenbergGroupN n) :
    subLaplacian (fun ξ ↦ f (g * ξ)) η = subLaplacian f (g * η) := by
  simp only [subLaplacian_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hx : leftFieldX j (fun ξ ↦ f (g * ξ)) = fun ξ ↦ leftFieldX j f (g * ξ) :=
    funext fun ξ ↦ leftFieldX_comp_mul_left j f g ξ
  have hy : leftFieldY j (fun ξ ↦ f (g * ξ)) = fun ξ ↦ leftFieldY j f (g * ξ) :=
    funext fun ξ ↦ leftFieldY_comp_mul_left j f g ξ
  rw [hx, hy, leftFieldX_comp_mul_left, leftFieldY_comp_mul_left]

private theorem deriv_dilation_curve {r c : ℝ} (f : HeisenbergGroupN n → ℝ)
    (η : HeisenbergGroupN n) (γ : ℝ → HeisenbergGroupN n)
    (hγ : ∀ s, dilation r (γ s) = γ (c * s)) :
    deriv (fun s : ℝ ↦ f (dilation r (η * γ s))) 0 =
      c * deriv (fun u : ℝ ↦ f (dilation r η * γ u)) 0 := by
  rw [show (fun s : ℝ ↦ f (dilation r (η * γ s))) =
      fun s ↦ (fun u : ℝ ↦ f (dilation r η * γ u)) (c * s) by ext s; rw [dilation_mul, hγ]]
  simpa [smul_eq_mul] using deriv_comp_mul_left c (fun u : ℝ ↦ f (dilation r η * γ u)) 0

/-- Dilation scaling of `leftFieldX`: $X_j (f \circ \delta_r)(\eta) = r (X_j f)(\delta_r \eta)$. -/
theorem leftFieldX_comp_dilation (j : Fin n) (r : ℝ) (f : HeisenbergGroupN n → ℝ)
    (η : HeisenbergGroupN n) :
    leftFieldX j (fun ξ ↦ f (dilation r ξ)) η = r * leftFieldX j f (dilation r η) :=
  deriv_dilation_curve f η (fun s ↦ ⟨s • EuclideanSpace.single j 1, 0, 0⟩)
    fun _ ↦ by ext <;> simp [smul_smul]

/-- Dilation scaling of `leftFieldY`: $Y_j (f \circ \delta_r)(\eta) = r (Y_j f)(\delta_r \eta)$. -/
theorem leftFieldY_comp_dilation (j : Fin n) (r : ℝ) (f : HeisenbergGroupN n → ℝ)
    (η : HeisenbergGroupN n) :
    leftFieldY j (fun ξ ↦ f (dilation r ξ)) η = r * leftFieldY j f (dilation r η) :=
  deriv_dilation_curve f η (fun s ↦ ⟨0, s • EuclideanSpace.single j 1, 0⟩)
    fun _ ↦ by ext <;> simp [smul_smul]

/-- Dilation scaling of `centralDeriv`: $T (f \circ \delta_r)(\eta) = r^2 (T f)(\delta_r \eta)$. -/
theorem centralDeriv_comp_dilation (r : ℝ) (f : HeisenbergGroupN n → ℝ) (η : HeisenbergGroupN n) :
    centralDeriv (fun ξ ↦ f (dilation r ξ)) η = r ^ 2 * centralDeriv f (dilation r η) :=
  deriv_dilation_curve f η (fun s ↦ ⟨0, 0, s⟩) fun _ ↦ by ext <;> simp

/-- Dilation scaling of `subLaplacian`:
$\Delta_{\mathrm{H}}(f \circ \delta_r)(\eta) = r^2 (\Delta_{\mathrm{H}} f)(\delta_r \eta)$. -/
theorem subLaplacian_comp_dilation (r : ℝ) (f : HeisenbergGroupN n → ℝ) (η : HeisenbergGroupN n) :
    subLaplacian (fun ξ ↦ f (dilation r ξ)) η = r ^ 2 * subLaplacian f (dilation r η) := by
  rw [subLaplacian_def, subLaplacian_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show leftFieldX j (fun ξ ↦ f (dilation r ξ)) = fun ζ ↦ r * leftFieldX j f (dilation r ζ) from
      funext fun ζ ↦ leftFieldX_comp_dilation j r f ζ,
    show leftFieldY j (fun ξ ↦ f (dilation r ξ)) = fun ζ ↦ r * leftFieldY j f (dilation r ζ) from
      funext fun ζ ↦ leftFieldY_comp_dilation j r f ζ,
    leftFieldX_def, leftFieldY_def, deriv_const_mul_field, deriv_const_mul_field]
  change r * leftFieldX j (fun ζ ↦ leftFieldX j f (dilation r ζ)) η +
      r * leftFieldY j (fun ζ ↦ leftFieldY j f (dilation r ζ)) η = _
  rw [leftFieldX_comp_dilation, leftFieldY_comp_dilation]; ring

private noncomputable def dirX (j : Fin n) (p : ProdSpace n) : ProdSpace n :=
  (EuclideanSpace.single j 1, 0, -2 * p.2.1 j)

private noncomputable def dirY (j : Fin n) (p : ProdSpace n) : ProdSpace n :=
  (0, EuclideanSpace.single j 1, 2 * p.1 j)

private theorem equivProd_mul_singleX (j : Fin n) (η : HeisenbergGroupN n) (s : ℝ) :
    equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) =
      equivProd η + s • dirX j (equivProd η) := by
  have hinner : inner ℝ (s • EuclideanSpace.single j (1 : ℝ)) η.y = s * η.y j := by
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left]; simp
  ext <;> [simp [dirX]; simp [dirX];
    (simp only [equivProd_apply, mul_τ, inner_zero_right, zero_sub, hinner, dirX,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)]

private theorem equivProd_mul_singleY (j : Fin n) (η : HeisenbergGroupN n) (s : ℝ) :
    equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) =
      equivProd η + s • dirY j (equivProd η) := by
  have hinner : inner ℝ η.x (s • EuclideanSpace.single j (1 : ℝ)) = s * η.x j := by
    rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
  ext <;> [simp [dirY]; simp [dirY];
    (simp only [equivProd_apply, mul_τ, inner_zero_left, sub_zero, hinner, dirY,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)]

private theorem deriv_along_line {f : HeisenbergGroupN n → ℝ} {η : HeisenbergGroupN n}
    (hf : DifferentiableAt ℝ (f ∘ equivProd.symm) (equivProd η))
    {v : ProdSpace n} {γ : ℝ → HeisenbergGroupN n}
    (hγ : ∀ s, equivProd (γ s) = equivProd η + s • v) :
    deriv (fun s : ℝ ↦ f (γ s)) 0 = fderiv ℝ (f ∘ equivProd.symm) (equivProd η) v := by
  rw [show (fun s : ℝ ↦ f (γ s)) = fun s ↦ (f ∘ equivProd.symm) (equivProd η + s • v) by
    ext s; simp only [Function.comp_apply, ← hγ s, equivProd.symm_apply_apply]]
  have hline : HasDerivAt (fun s : ℝ ↦ equivProd η + s • v) v 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (equivProd η)
  exact ((by simpa using hf.hasFDerivAt :
    HasFDerivAt (f ∘ equivProd.symm) (fderiv ℝ (f ∘ equivProd.symm) (equivProd η))
      (equivProd η + (0 : ℝ) • v)).comp_hasDerivAt (0 : ℝ) hline).deriv

/-- Coordinate formula for `centralDeriv` on functions differentiable at `equivProd η`. -/
theorem centralDeriv_eq_fderiv {f : HeisenbergGroupN n → ℝ} {η : HeisenbergGroupN n}
    (hf : DifferentiableAt ℝ (f ∘ equivProd.symm) (equivProd η)) :
    centralDeriv f η = fderiv ℝ (f ∘ equivProd.symm) (equivProd η) (0, 0, 1) :=
  deriv_along_line hf (v := (0, 0, 1)) fun _ ↦ by ext <;> simp

private theorem leftFieldX_eq_fderiv_dirX {f : HeisenbergGroupN n → ℝ} {η : HeisenbergGroupN n}
    (hf : DifferentiableAt ℝ (f ∘ equivProd.symm) (equivProd η)) (j : Fin n) :
    leftFieldX j f η = fderiv ℝ (f ∘ equivProd.symm) (equivProd η) (dirX j (equivProd η)) :=
  deriv_along_line hf (equivProd_mul_singleX j η)

private theorem leftFieldY_eq_fderiv_dirY {f : HeisenbergGroupN n → ℝ} {η : HeisenbergGroupN n}
    (hf : DifferentiableAt ℝ (f ∘ equivProd.symm) (equivProd η)) (j : Fin n) :
    leftFieldY j f η = fderiv ℝ (f ∘ equivProd.symm) (equivProd η) (dirY j (equivProd η)) :=
  deriv_along_line hf (equivProd_mul_singleY j η)

private theorem dirX_eq_add (j : Fin n) (η : HeisenbergGroupN n) :
    dirX j (equivProd η) =
      (EuclideanSpace.single j 1, 0, 0) + (-2 * η.y j) • ((0, 0, 1) : ProdSpace n) := by
  ext <;> simp [dirX]

private theorem dirY_eq_add (j : Fin n) (η : HeisenbergGroupN n) :
    dirY j (equivProd η) =
      (0, EuclideanSpace.single j 1, 0) + (2 * η.x j) • ((0, 0, 1) : ProdSpace n) := by
  ext <;> simp [dirY]

/-- Coordinate formula for `leftFieldX`:
$X_j f(\eta) = \partial_{x_j} F(\eta) - 2 y_j \partial_\tau F(\eta)$. -/
theorem leftFieldX_eq_fderiv (j : Fin n) {f : HeisenbergGroupN n → ℝ} {η : HeisenbergGroupN n}
    (hf : DifferentiableAt ℝ (f ∘ equivProd.symm) (equivProd η)) :
    leftFieldX j f η =
      fderiv ℝ (f ∘ equivProd.symm) (equivProd η) (EuclideanSpace.single j 1, 0, 0) -
        2 * η.y j * centralDeriv f η := by
  rw [leftFieldX_eq_fderiv_dirX hf j, centralDeriv_eq_fderiv hf, dirX_eq_add,
    map_add, map_smul, smul_eq_mul]; ring

/-- Coordinate formula for `leftFieldY`:
$Y_j f(\eta) = \partial_{y_j} F(\eta) + 2 x_j \partial_\tau F(\eta)$. -/
theorem leftFieldY_eq_fderiv (j : Fin n) {f : HeisenbergGroupN n → ℝ} {η : HeisenbergGroupN n}
    (hf : DifferentiableAt ℝ (f ∘ equivProd.symm) (equivProd η)) :
    leftFieldY j f η =
      fderiv ℝ (f ∘ equivProd.symm) (equivProd η) (0, EuclideanSpace.single j 1, 0) +
        2 * η.x j * centralDeriv f η := by
  rw [leftFieldY_eq_fderiv_dirY hf j, centralDeriv_eq_fderiv hf, dirY_eq_add,
    map_add, map_smul, smul_eq_mul]

private noncomputable def linDirX (j : Fin n) : ProdSpace n →L[ℝ] ProdSpace n :=
  (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((0, 0, 1) : ProdSpace n)).comp
    ((-2 : ℝ) • ((EuclideanSpace.proj j).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))

private noncomputable def linDirY (j : Fin n) : ProdSpace n →L[ℝ] ProdSpace n :=
  (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((0, 0, 1) : ProdSpace n)).comp
    ((2 : ℝ) • ((EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ _ _)))

private theorem hasFDerivAt_dirX (j : Fin n) (p : ProdSpace n) :
    HasFDerivAt (dirX j) (linDirX j) p := by
  rw [show dirX j = fun q : ProdSpace n ↦ ((EuclideanSpace.single j 1, 0, 0) : ProdSpace n) +
    linDirX j q by ext q <;> simp [dirX, linDirX]]
  exact (linDirX j).hasFDerivAt.const_add _

private theorem hasFDerivAt_dirY (j : Fin n) (p : ProdSpace n) :
    HasFDerivAt (dirY j) (linDirY j) p := by
  rw [show dirY j = fun q : ProdSpace n ↦ ((0, EuclideanSpace.single j 1, 0) : ProdSpace n) +
    linDirY j q by ext q <;> simp [dirY, linDirY]]
  exact (linDirY j).hasFDerivAt.const_add _

private theorem eventually_differentiableAt_of_contDiffAt_two
    {F : ProdSpace n → ℝ} {p : ProdSpace n} (hF : ContDiffAt ℝ 2 F p) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q := by
  obtain ⟨u, hu, h'u⟩ := hF.contDiffOn (m := 2) le_rfl (by simp)
  rcases _root_.mem_nhds_iff.mp hu with ⟨v, hv, hv_open, hpv⟩
  filter_upwards [hv_open.mem_nhds hpv] with q hq
  exact ((h'u.mono hv q hq).contDiffAt (hv_open.mem_nhds hq)).differentiableAt two_ne_zero

private theorem deriv_along_dir {f : HeisenbergGroupN n → ℝ} {η : HeisenbergGroupN n}
    (hf : ContDiffAt ℝ 2 (f ∘ equivProd.symm) (equivProd η))
    (D : HeisenbergGroupN n → ℝ) (V : ProdSpace n → ProdSpace n)
    (L : ProdSpace n →L[ℝ] ProdSpace n) (hV : HasFDerivAt V L (equivProd η))
    (hD : ∀ ξ, DifferentiableAt ℝ (f ∘ equivProd.symm) (equivProd ξ) →
      D ξ = fderiv ℝ (f ∘ equivProd.symm) (equivProd ξ) (V (equivProd ξ)))
    (w : ProdSpace n) (g : ℝ → HeisenbergGroupN n)
    (hg : ∀ s, equivProd (g s) = equivProd η + s • w) :
    deriv (fun s : ℝ ↦ D (g s)) 0 =
      fderiv ℝ (fderiv ℝ (f ∘ equivProd.symm)) (equivProd η) w (V (equivProd η)) +
        fderiv ℝ (f ∘ equivProd.symm) (equivProd η) (L w) := by
  have hev_s : (fun s : ℝ ↦ D (g s)) =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ fderiv ℝ (f ∘ equivProd.symm) (equivProd η + s • w) (V (equivProd η + s • w)) := by
    filter_upwards [(by fun_prop : Continuous fun s : ℝ ↦ equivProd η + s • w).continuousAt
      |>.eventually (by simpa using eventually_differentiableAt_of_contDiffAt_two hf)] with s hs
    have hgs := hg s; rw [hD (g s) (hgs ▸ hs), hgs]
  rw [hev_s.deriv_eq]
  have hF'_diff : DifferentiableAt ℝ (fderiv ℝ (f ∘ equivProd.symm)) (equivProd η) :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hprod : HasFDerivAt (fun q : ProdSpace n ↦ fderiv ℝ (f ∘ equivProd.symm) q (V q))
      ((fderiv ℝ (f ∘ equivProd.symm) (equivProd η)).comp L +
        (fderiv ℝ (fderiv ℝ (f ∘ equivProd.symm)) (equivProd η)).flip (V (equivProd η)))
      (equivProd η + (0 : ℝ) • w) := by simpa using hF'_diff.hasFDerivAt.clm_apply hV
  have hline : HasDerivAt (fun s : ℝ ↦ equivProd η + s • w) w 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (equivProd η)
  simpa [Function.comp_def, add_comm] using (hprod.comp_hasDerivAt (0 : ℝ) hline).deriv

/-- **Heisenberg commutation relation** for $C^2$ functions:
$[X_j, Y_k] f(\eta) = 4 \delta_{jk} \partial_\tau f(\eta)$. -/
theorem leftFieldX_leftFieldY_sub_leftFieldY_leftFieldX (j k : Fin n)
    {f : HeisenbergGroupN n → ℝ} {η : HeisenbergGroupN n}
    (hf : ContDiffAt ℝ 2 (f ∘ equivProd.symm) (equivProd η)) :
    leftFieldX j (leftFieldY k f) η - leftFieldY k (leftFieldX j f) η =
      if j = k then 4 * centralDeriv f η else 0 := by
  have hXY := deriv_along_dir hf (leftFieldY k f) (dirY k) (linDirY k) (hasFDerivAt_dirY k _)
    (fun _ h ↦ leftFieldY_eq_fderiv_dirY h k) (dirX j (equivProd η))
    (fun s ↦ η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) (equivProd_mul_singleX j η)
  have hYX := deriv_along_dir hf (leftFieldX j f) (dirX j) (linDirX j) (hasFDerivAt_dirX j _)
    (fun _ h ↦ leftFieldX_eq_fderiv_dirX h j) (dirY k (equivProd η))
    (fun s ↦ η * ⟨0, s • EuclideanSpace.single k 1, 0⟩) (equivProd_mul_singleY k η)
  rw [leftFieldX_def, hXY, leftFieldY_def, hYX,
    hf.isSymmSndFDerivAt (by simp) (dirX j (equivProd η)) (dirY k (equivProd η)),
    centralDeriv_eq_fderiv (hf.differentiableAt two_ne_zero),
    show linDirY k (dirX j (equivProd η)) =
        (if j = k then (2 : ℝ) else 0) • ((0, 0, 1) : ProdSpace n) by
      by_cases hjk : j = k <;> ext <;> simp [linDirY, dirX, hjk, eq_comm],
    show linDirX j (dirY k (equivProd η)) =
        (if j = k then (-2 : ℝ) else 0) • ((0, 0, 1) : ProdSpace n) by
      by_cases hjk : j = k <;> ext <;> simp [linDirX, dirY, hjk],
    map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  split_ifs <;> ring

private theorem leftFieldX_sq_eq_hessian {f : HeisenbergGroupN n → ℝ} {η : HeisenbergGroupN n}
    (hf : ContDiffAt ℝ 2 (f ∘ equivProd.symm) (equivProd η)) (j : Fin n) :
    leftFieldX j (leftFieldX j f) η =
      fderiv ℝ (fderiv ℝ (f ∘ equivProd.symm)) (equivProd η)
        (dirX j (equivProd η)) (dirX j (equivProd η)) := by
  have h := deriv_along_dir hf (leftFieldX j f) (dirX j) (linDirX j) (hasFDerivAt_dirX j _)
    (fun _ hd ↦ leftFieldX_eq_fderiv_dirX hd j) (dirX j (equivProd η))
    (fun s ↦ η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) (equivProd_mul_singleX j η)
  rw [leftFieldX_def, h, show linDirX j (dirX j (equivProd η)) = 0 by ext <;> simp [linDirX, dirX],
    map_zero, add_zero]

private theorem leftFieldY_sq_eq_hessian {f : HeisenbergGroupN n → ℝ} {η : HeisenbergGroupN n}
    (hf : ContDiffAt ℝ 2 (f ∘ equivProd.symm) (equivProd η)) (j : Fin n) :
    leftFieldY j (leftFieldY j f) η =
      fderiv ℝ (fderiv ℝ (f ∘ equivProd.symm)) (equivProd η)
        (dirY j (equivProd η)) (dirY j (equivProd η)) := by
  have h := deriv_along_dir hf (leftFieldY j f) (dirY j) (linDirY j) (hasFDerivAt_dirY j _)
    (fun _ hd ↦ leftFieldY_eq_fderiv_dirY hd j) (dirY j (equivProd η))
    (fun s ↦ η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) (equivProd_mul_singleY j η)
  rw [leftFieldY_def, h, show linDirY j (dirY j (equivProd η)) = 0 by ext <;> simp [linDirY, dirY],
    map_zero, add_zero]

/-- **Expanded coordinate formula for the sub-Laplacian** on $C^2$ functions:
$$\Delta_{\mathrm{H}} f(\eta) = \sum_{j=1}^n (\partial_{x_j}^2 F + \partial_{y_j}^2 F)
  + 4(|x|^2 + |y|^2)\partial_\tau^2 F
  + 4\sum_{j=1}^n (x_j \partial_{y_j \tau}^2 F - y_j \partial_{x_j \tau}^2 F).$$ -/
theorem subLaplacian_eq_fderiv {f : HeisenbergGroupN n → ℝ} {η : HeisenbergGroupN n}
    (hf : ContDiffAt ℝ 2 (f ∘ equivProd.symm) (equivProd η)) :
    let F := f ∘ equivProd.symm
    let H := fderiv ℝ (fderiv ℝ F) (equivProd η)
    subLaplacian f η =
      (∑ j : Fin n, (H (EuclideanSpace.single j 1, 0, 0) (EuclideanSpace.single j 1, 0, 0) +
        H (0, EuclideanSpace.single j 1, 0) (0, EuclideanSpace.single j 1, 0))) +
      4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) * H (0, 0, 1) (0, 0, 1) +
      4 * ∑ j : Fin n, (η.x j * H (0, EuclideanSpace.single j 1, 0) (0, 0, 1) -
        η.y j * H (EuclideanSpace.single j 1, 0, 0) (0, 0, 1)) := by
  intro F H
  have hsymm : ∀ u v : ProdSpace n, H u v = H v u := fun u v ↦ hf.isSymmSndFDerivAt (by simp) u v
  have hnorm_sq : ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 = ∑ j : Fin n, (η.x j ^ 2 + η.y j ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [subLaplacian_def, hnorm_sq, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [leftFieldX_sq_eq_hessian hf j, leftFieldY_sq_eq_hessian hf j, dirX_eq_add, dirY_eq_add]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [hsymm (0, 0, 1) (EuclideanSpace.single j 1, 0, 0),
    hsymm (0, 0, 1) (0, EuclideanSpace.single j 1, 0)]; ring

private theorem second_deriv_nonneg_of_isLocalMin_real {g : ℝ → ℝ}
    (hmin : IsLocalMin g 0) (hdiff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ g s)
    (hdiff' : DifferentiableAt ℝ (deriv g) 0) : 0 ≤ deriv (deriv g) 0 := by
  by_contra hlt; push Not at hlt
  have hslope : Tendsto (fun s : ℝ ↦ (deriv g s - deriv g 0) / s) (𝓝[>] 0)
      (𝓝 (deriv (deriv g) 0)) :=
    ((hasDerivAt_iff_tendsto_slope.mp hdiff'.hasDerivAt).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr fun s ↦ by simp [slope_def_field]
  have hneg_ev : ∀ᶠ s : ℝ in 𝓝[>] 0, deriv g s < 0 := by
    filter_upwards [hslope.eventually (gt_mem_nhds hlt), self_mem_nhdsWithin] with s hs hpos
    rw [hmin.deriv_eq_zero, sub_zero] at hs
    exact (div_neg_iff.mp hs).resolve_left (fun h ↦ by linarith [mem_Ioi.mp hpos, h.2]) |>.1
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.mp (hmin.and hdiff)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hneg_ev)
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := by positivity
  have hlt1 : ∀ {t : ℝ}, 0 ≤ t → t ≤ δ → dist t 0 < δ₁ := fun ht0 htδ ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]
    dsimp only [δ] at htδ; linarith [min_le_left δ₁ δ₂]
  have hlt2 : ∀ {t : ℝ}, 0 ≤ t → t < δ → dist t 0 < δ₂ := fun ht0 htδ ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]
    dsimp only [δ] at htδ; linarith [min_le_right δ₁ δ₂]
  obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope g hδ
    (fun t ht ↦ (h1 (hlt1 ht.1 ht.2)).2.continuousAt.continuousWithinAt)
    (fun t ht ↦ (h1 (hlt1 ht.1.le ht.2.le)).2.differentiableWithinAt)
  have hc_neg : deriv g c < 0 := h2 (hlt2 hc.1.le hc.2) hc.1
  have hslope_nn : 0 ≤ (g δ - g 0) / (δ - 0) :=
    div_nonneg (sub_nonneg.mpr (h1 (hlt1 hδ.le le_rfl)).1) (by linarith)
  linarith

/-- **Second-derivative nonnegativity at a local minimum**: if $f$ is $C^2$ at $\eta_0$ and
attains a local minimum at $\eta_0$, then $\Delta_{\mathrm{H}} f(\eta_0) \ge 0$. -/
theorem subLaplacian_nonneg_of_isLocalMin {f : HeisenbergGroupN n → ℝ} {η₀ : HeisenbergGroupN n}
    (hf : ContDiffAt ℝ 2 (f ∘ equivProd.symm) (equivProd η₀)) (hmin : IsLocalMin f η₀) :
    0 ≤ subLaplacian f η₀ := by
  have hev_diff := eventually_differentiableAt_of_contDiffAt_two hf
  have hF'_diff : DifferentiableAt ℝ (fderiv ℝ (f ∘ equivProd.symm)) (equivProd η₀) :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hF_min : IsLocalMin (f ∘ equivProd.symm) (equivProd η₀) := by
    change ∀ᶠ p in 𝓝 (equivProd η₀), f η₀ ≤ f (homeomorphProd.symm p)
    have hcont : Tendsto homeomorphProd.symm (𝓝 (equivProd η₀)) (𝓝 η₀) := by
      simpa using (homeomorphProd.symm.continuous.continuousAt (x := equivProd η₀)).tendsto
    exact hcont.eventually hmin
  have hdir_nonneg : ∀ v : ProdSpace n,
      0 ≤ fderiv ℝ (fderiv ℝ (f ∘ equivProd.symm)) (equivProd η₀) v v := fun v ↦ by
    let g : ℝ → ℝ := fun s ↦ (f ∘ equivProd.symm) (equivProd η₀ + s • v)
    have hline_at : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ equivProd η₀ + t • v) v s := fun s ↦ by
      simpa [one_smul] using ((hasDerivAt_id s).smul_const v).const_add (equivProd η₀)
    have htend : Tendsto (fun s : ℝ ↦ equivProd η₀ + s • v) (𝓝 (0 : ℝ)) (𝓝 (equivProd η₀)) := by
      simpa using (by fun_prop : Continuous fun s : ℝ ↦ equivProd η₀ + s • v).continuousAt
        (x := (0 : ℝ)) |>.tendsto
    have hg_min : IsLocalMin g 0 := by
      change ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), (f ∘ equivProd.symm) (equivProd η₀ + (0 : ℝ) • v) ≤ g s
      simpa [g] using htend.eventually hF_min
    have hpre := htend.eventually hev_diff
    have hg_diff : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ g s := by
      filter_upwards [hpre] with s hs
      exact (hs.hasFDerivAt.comp_hasDerivAt s (hline_at s)).differentiableAt
    have hderiv_ev : deriv g =ᶠ[𝓝 (0 : ℝ)]
        fun s ↦ fderiv ℝ (f ∘ equivProd.symm) (equivProd η₀ + s • v) v := by
      filter_upwards [hpre] with s hs
      exact (hs.hasFDerivAt.comp_hasDerivAt s (hline_at s)).deriv
    have heval : HasFDerivAt (fun q : ProdSpace n ↦ fderiv ℝ (f ∘ equivProd.symm) q v)
        ((fderiv ℝ (fderiv ℝ (f ∘ equivProd.symm)) (equivProd η₀)).flip v)
        (equivProd η₀ + (0 : ℝ) • v) := by
      simpa using hF'_diff.hasFDerivAt.clm_apply (hasFDerivAt_const v (equivProd η₀))
    have hdg' : HasDerivAt (fun s : ℝ ↦ fderiv ℝ (f ∘ equivProd.symm) (equivProd η₀ + s • v) v)
        (fderiv ℝ (fderiv ℝ (f ∘ equivProd.symm)) (equivProd η₀) v v) 0 := by
      simpa [Function.comp_def] using heval.comp_hasDerivAt (0 : ℝ) (hline_at 0)
    have hdg := hdg'.congr_of_eventuallyEq hderiv_ev
    rw [← hdg.deriv]
    exact second_deriv_nonneg_of_isLocalMin_real hg_min hg_diff hdg.differentiableAt
  rw [subLaplacian_def]
  refine Finset.sum_nonneg fun j _ ↦ add_nonneg ?_ ?_
  · rw [leftFieldX_sq_eq_hessian hf j]; exact hdir_nonneg _
  · rw [leftFieldY_sq_eq_hessian hf j]; exact hdir_nonneg _

end SubLaplacian

/-! ### 8. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- `HeisenbergGroupN n` is nontrivial for every $n \in \mathbb{N}$. -/
instance instNontrivial (n : ℕ) : Nontrivial (HeisenbergGroupN n) :=
  ⟨1, ⟨0, 0, 1⟩, fun h ↦ by have hτ := congrArg HeisenbergGroupN.τ h; norm_num at hτ⟩

/-- Explicit nontriviality witness for `HeisenbergGroupN n` for every $n \in \mathbb{N}$. -/
theorem nontrivial_heisenbergGroupN (n : ℕ) : Nontrivial (HeisenbergGroupN n) := inferInstance

/-- For every $n \ge 1$, `HeisenbergGroupN n` is non-abelian. -/
theorem exists_mul_ne_mul_comm {n : ℕ} (hn : 1 ≤ n) :
    ∃ η ζ : HeisenbergGroupN n, η * ζ ≠ ζ * η := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨⟨EuclideanSpace.single i₀ 1, 0, 0⟩, ⟨0, EuclideanSpace.single i₀ 1, 0⟩, fun h ↦ ?_⟩
  have hτ := congrArg HeisenbergGroupN.τ h
  simp only [mul_τ, inner_zero_right, EuclideanSpace.inner_single_left, PiLp.single_apply,
    ↓reduceIte] at hτ
  norm_num at hτ

/-- Sharp negative witness: at $n = 0$, `HeisenbergGroupN 0` is commutative. -/
theorem mul_comm_zero (η ζ : HeisenbergGroupN 0) : η * ζ = ζ * η := by
  ext i
  · exact Fin.elim0 i
  · exact Fin.elim0 i
  · simp [inner_eq_sum, add_comm]

/-- Exact homogeneous dimension witness at $n = 1$: $Q(\mathbf{H}_1) = 4$. -/
theorem homDim_heisenbergGroupN_one : HomogeneousGroup.homDim (HeisenbergGroupN 1) = 4 := by
  rw [homDim_eq]; norm_num

end Witnesses

end HeisenbergGroupN
