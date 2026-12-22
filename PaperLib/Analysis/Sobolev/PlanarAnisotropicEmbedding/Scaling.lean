module

public import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.LpEmbedding

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Anisotropic Scaling, Homogeneous $L^6$ Sobolev Inequality, and Gagliardo--Nirenberg for KP-II

Anisotropic scaling symmetry on `TauCeti.PlanarKPEnergy`, homogeneous energy seminorm, homogeneous
$L^6(\mathbb{R}^2)$ Sobolev embedding, and KP-II Gagliardo--Nirenberg inequalities for `2 ≤ q ≤ 6`
on `E₂ := EuclideanSpace ℝ (Fin 2)` (cf. Willem, *Minimax Theorems*, Chapter 7):

1. **Homogeneous energy form and seminorm**:
   `homoInner u v = ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ` and
   `homoNormSq u = ‖u.dx‖ ^ 2 + ‖u.antiderivDy‖ ^ 2`, decomposing `‖u‖ ^ 2 = ‖u.val‖ ^ 2 +
   homoNormSq u` (`norm_sq_eq_val_add_homoNormSq`).
2. **Anisotropic spatial dilation**:
   `kpDilateEquiv t : E₂ ≃L[ℝ] E₂` sending `(x, y) ↦ (exp (2 / 3 * t) * x, exp (4 / 3 * t) * y)`
   with inverse `kpDilateEquiv (-t)`, determinant `exp (2 * t)`, and Lebesgue change of variables
   `∫ z, f (kpDilateEquiv t z) = Real.exp (-2 * t) * ∫ z, f z`.
3. **Anisotropic scaling flow on `PlanarKPEnergy`**:
   `kpScaleCLE t : PlanarKPEnergy ≃L[ℝ] PlanarKPEnergy` and `kpScale u t = kpScaleCLE t u`,
   acting on values by `exp t * u (kpDilateEquiv t z)` (preserving `‖u.val‖`) and on `dx` and
   `antiderivDy` by `exp (5 / 3 * t) * (·) (kpDilateEquiv t z)` (scaling `homoNormSq` by
   `exp (4 / 3 * t)` and `∫ |u.val| ^ q` by `exp ((q - 2) * t)`), jointly continuous in `(u, t)`.
4. **Homogeneous $L^6$ Sobolev inequality**:
   Letting `t → +∞` in `exists_norm_lpSix_le` applied to `kpScale u t` yields
   `∃ S > 0, ∀ u, ‖lpSixCLM u‖ ≤ S * Real.sqrt (homoNormSq u)` (`exists_norm_lpSix_le_homoNorm`),
   together with `integral_abs_rpow_six_le` and `homoNormSq_pos_of_ne_zero`.
5. **KP-II Gagliardo--Nirenberg inequality**:
   Hölder interpolation between `L²` and `L⁶` yields `kp_gagliardo_nirenberg`: for `q ∈ [2, 6]` and
   `β = 3 / 2 - 3 / q`, `∫ z, |u.val z| ^ q ≤ S ^ (q * β) * ‖u.val‖ ^ ((1 - β) * q) *
   (homoNormSq u) ^ (q * β / 2)`, together with a strictly positive witness
   (`kp_gagliardo_nirenberg_witness`).

## Main declarations

* `PlanarKP.homoInner`, `PlanarKP.homoNormSq`, `PlanarKP.norm_sq_eq_val_add_homoNormSq`,
  `PlanarKP.continuous_homoNormSq`
* `PlanarKP.kpDilateEquiv`, `PlanarKP.det_kpDilateEquiv`, `PlanarKP.integral_comp_kpDilateEquiv`
* `PlanarKP.kpScaleCLE`, `PlanarKP.kpScale`, `PlanarKP.coeFn_kpScale_val_ae`,
  `PlanarKP.coeFn_kpScale_dx_ae`, `PlanarKP.coeFn_kpScale_antiderivDy_ae`,
  `PlanarKP.norm_kpScale_val`, `PlanarKP.homoNormSq_kpScale`, `PlanarKP.integral_abs_rpow_kpScale`,
  `PlanarKP.integral_abs_rpow_val_pos`, `PlanarKP.continuous_kpScale`
* `PlanarKP.exists_norm_lpSix_le_homoNorm`, `PlanarKP.integral_abs_rpow_six_le`,
  `PlanarKP.homoNormSq_pos_of_ne_zero`, `PlanarKP.tendsto_homoNormSq_kpScale_atTop`,
  `PlanarKP.tendsto_homoNormSq_kpScale_atBot`
* `PlanarKP.kp_gagliardo_nirenberg`, `PlanarKP.kp_gagliardo_nirenberg_witness`

## References

* Claudianor O. Alves, Rui Ding, Chao Ji, *Existence and multiplicity of normalized solutions
  for the generalized Kadomtsev-Petviashvili equation in $\mathbb{R}^2$*, arXiv:2506.04967
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PlanarKP

open Filter MeasureTheory Metric Set TauCeti TauCeti.PlanarKPEnergy Topology
open scoped ENNReal InnerProductSpace NNReal Real

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "F₃" => EuclideanSpace ℝ (Fin 3)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

local instance instFactOneLeOfRealSix_Scaling : Fact (1 ≤ ENNReal.ofReal (6 : ℝ)) :=
  PaperLib.Analysis.Fourier.fact_one_le_ofReal (by norm_num)

/-! ### Section 1: Homogeneous Energy Bilinear Form and Seminorm -/

section HomogeneousEnergy

/-- Homogeneous KP-II energy bilinear form `⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ`.
-/
def homoInner (u v : PlanarKPEnergy) : ℝ :=
  ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ

/-- Definitional unfolding lemma for `homoInner`. -/
theorem homoInner_def (u v : PlanarKPEnergy) :
    homoInner u v = ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ := by rfl

/-- Homogeneous KP-II energy seminorm squared `‖u.dx‖ ^ 2 + ‖u.antiderivDy‖ ^ 2`. -/
def homoNormSq (u : PlanarKPEnergy) : ℝ := ‖u.dx‖ ^ 2 + ‖u.antiderivDy‖ ^ 2

/-- Definitional unfolding lemma for `homoNormSq`. -/
theorem homoNormSq_def (u : PlanarKPEnergy) :
    homoNormSq u = ‖u.dx‖ ^ 2 + ‖u.antiderivDy‖ ^ 2 := by rfl

/-- Self-pairing under `homoInner` equals `homoNormSq`. -/
@[simp] theorem homoInner_self (u : PlanarKPEnergy) : homoInner u u = homoNormSq u := by
  rw [homoInner_def, homoNormSq_def, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- The homogeneous seminorm squared vanishes at `0`. -/
@[simp] theorem homoNormSq_zero : homoNormSq 0 = 0 := by simp [homoNormSq_def]

/-- Negation preserves the homogeneous seminorm squared. -/
@[simp] theorem homoNormSq_neg (u : PlanarKPEnergy) : homoNormSq (-u) = homoNormSq u := by
  simp [homoNormSq_def]

/-- Quadratic scaling of `homoNormSq` under scalar multiplication. -/
@[simp] theorem homoNormSq_smul (c : ℝ) (u : PlanarKPEnergy) :
    homoNormSq (c • u) = c ^ 2 * homoNormSq u := by
  simp only [homoNormSq_def, dx_smul, antiderivDy_smul, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  ring

/-- Nonnegativity of `homoNormSq`. -/
@[simp] theorem homoNormSq_nonneg (u : PlanarKPEnergy) : 0 ≤ homoNormSq u := by
  rw [homoNormSq_def]; positivity

/-- Decomposition of the full squared energy norm into value `L²` norm squared and `homoNormSq`.
-/
theorem norm_sq_eq_val_add_homoNormSq (u : PlanarKPEnergy) :
    ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + homoNormSq u := by
  rw [norm_sq_eq, homoNormSq_def, add_assoc]

/-- The homogeneous seminorm squared is bounded by the full squared energy norm. -/
theorem homoNormSq_le_norm_sq (u : PlanarKPEnergy) : homoNormSq u ≤ ‖u‖ ^ 2 := by
  linarith [norm_sq_eq_val_add_homoNormSq u, sq_nonneg ‖u.val‖]

/-- Symmetry of the homogeneous bilinear form `homoInner`. -/
theorem homoInner_symm (u v : PlanarKPEnergy) : homoInner u v = homoInner v u := by
  rw [homoInner_def, homoInner_def, real_inner_comm u.dx v.dx,
    real_inner_comm u.antiderivDy v.antiderivDy]

/-- Left vanishing of `homoInner` at `0`. -/
@[simp] theorem homoInner_zero_left (v : PlanarKPEnergy) : homoInner 0 v = 0 := by
  simp [homoInner_def]

/-- Right vanishing of `homoInner` at `0`. -/
@[simp] theorem homoInner_zero_right (u : PlanarKPEnergy) : homoInner u 0 = 0 := by
  simp [homoInner_def]

/-- Left additivity of `homoInner`. -/
theorem homoInner_add_left (u₁ u₂ v : PlanarKPEnergy) :
    homoInner (u₁ + u₂) v = homoInner u₁ v + homoInner u₂ v := by
  simp only [homoInner_def, dx_add, antiderivDy_add, inner_add_left]; ring

/-- Right additivity of `homoInner`. -/
theorem homoInner_add_right (u v₁ v₂ : PlanarKPEnergy) :
    homoInner u (v₁ + v₂) = homoInner u v₁ + homoInner u v₂ := by
  rw [homoInner_symm, homoInner_add_left, homoInner_symm v₁ u, homoInner_symm v₂ u]

/-- Left scalar homogeneity of `homoInner`. -/
theorem homoInner_smul_left (c : ℝ) (u v : PlanarKPEnergy) :
    homoInner (c • u) v = c * homoInner u v := by
  simp only [homoInner_def, dx_smul, antiderivDy_smul, inner_smul_left, conj_trivial]; ring

/-- Right scalar homogeneity of `homoInner`. -/
theorem homoInner_smul_right (c : ℝ) (u v : PlanarKPEnergy) :
    homoInner u (c • v) = c * homoInner u v := by
  rw [homoInner_symm, homoInner_smul_left, homoInner_symm]

/-- Left negation identity for `homoInner`. -/
theorem homoInner_neg_left (u v : PlanarKPEnergy) : homoInner (-u) v = -homoInner u v := by
  simpa using homoInner_smul_left (-1) u v

/-- Right negation identity for `homoInner`. -/
theorem homoInner_neg_right (u v : PlanarKPEnergy) : homoInner u (-v) = -homoInner u v := by
  simpa using homoInner_smul_right (-1) u v

/-- Left subtraction identity for `homoInner`. -/
theorem homoInner_sub_left (u₁ u₂ v : PlanarKPEnergy) :
    homoInner (u₁ - u₂) v = homoInner u₁ v - homoInner u₂ v := by
  rw [sub_eq_add_neg, homoInner_add_left, homoInner_neg_left, ← sub_eq_add_neg]

/-- Right subtraction identity for `homoInner`. -/
theorem homoInner_sub_right (u v₁ v₂ : PlanarKPEnergy) :
    homoInner u (v₁ - v₂) = homoInner u v₁ - homoInner u v₂ := by
  rw [sub_eq_add_neg, homoInner_add_right, homoInner_neg_right, ← sub_eq_add_neg]

/-- Identification of `homoInner` with `weightedInner 0`. -/
theorem homoInner_eq_weightedInner_zero (u v : PlanarKPEnergy) :
    homoInner u v = weightedInner 0 u v := by
  rw [homoInner_def, weightedInner_def]; simp

/-- Identification of `homoNormSq` with `weightedNormSq 0`. -/
theorem homoNormSq_eq_weightedNormSq_zero (u : PlanarKPEnergy) :
    homoNormSq u = weightedNormSq 0 u := by
  rw [← homoInner_self, weightedNormSq_def, homoInner_eq_weightedInner_zero]

/-- Cauchy--Schwarz inequality for the homogeneous bilinear form `homoInner`. -/
theorem abs_homoInner_le (u v : PlanarKPEnergy) :
    |homoInner u v| ≤ Real.sqrt (homoNormSq u) * Real.sqrt (homoNormSq v) := by
  have hquad : ∀ s : ℝ, 0 ≤ homoNormSq u * s ^ 2 + 2 * homoInner u v * s + homoNormSq v := by
    intro s
    have h0 := homoNormSq_nonneg (s • u + v)
    rw [← homoInner_self, homoInner_add_left, homoInner_add_right, homoInner_add_right] at h0
    simp only [homoInner_smul_left, homoInner_smul_right, homoInner_symm v u] at h0
    rw [homoInner_self, homoInner_self] at h0
    linarith
  rcases eq_or_lt_of_le (homoNormSq_nonneg u) with hu0 | hu_pos
  · have hlin : ∀ s : ℝ, 0 ≤ 2 * homoInner u v * s + homoNormSq v := fun s ↦ by
      simpa [← hu0] using hquad s
    have hi0 : homoInner u v = 0 := by
      by_contra hne
      have hbad := hlin (-(homoNormSq v + 1) / (2 * homoInner u v))
      rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)] at hbad
      linarith
    simpa [hi0] using mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · have hmin := hquad (-(homoInner u v) / homoNormSq u)
    have hsq : homoInner u v ^ 2 ≤ homoNormSq u * homoNormSq v := by
      have hmul := mul_le_mul_of_nonneg_left hmin hu_pos.le
      have hsimp : homoNormSq u * (homoNormSq u * (-(homoInner u v) / homoNormSq u) ^ 2 +
          2 * homoInner u v * (-(homoInner u v) / homoNormSq u) + homoNormSq v) =
          homoNormSq u * homoNormSq v - homoInner u v ^ 2 := by
        field_simp [hu_pos.ne']; ring
      rw [mul_zero, hsimp] at hmul; linarith
    rw [← Real.sqrt_sq (abs_nonneg (homoInner u v)), sq_abs,
      ← Real.sqrt_mul (homoNormSq_nonneg u)]
    exact Real.sqrt_le_sqrt hsq

/-- Boundedness of `homoInner` by the full `PlanarKPEnergy` norm. -/
theorem abs_homoInner_le_norm (u v : PlanarKPEnergy) : |homoInner u v| ≤ ‖u‖ * ‖v‖ := by
  refine (abs_homoInner_le u v).trans ?_
  exact mul_le_mul ((Real.sqrt_le_left (norm_nonneg u)).mpr (homoNormSq_le_norm_sq u))
    ((Real.sqrt_le_left (norm_nonneg v)).mpr (homoNormSq_le_norm_sq v))
    (Real.sqrt_nonneg _) (norm_nonneg u)

/-- Joint continuity of `homoInner`. -/
theorem continuous_homoInner :
    Continuous (fun p : PlanarKPEnergy × PlanarKPEnergy ↦ homoInner p.1 p.2) := by
  simp_rw [homoInner_def, ← dxCLM_apply, ← antiderivDyCLM_apply]; fun_prop

/-- Continuity of `homoNormSq`. -/
theorem continuous_homoNormSq : Continuous homoNormSq := by
  have h : homoNormSq = fun u ↦ ‖dxCLM u‖ ^ 2 + ‖antiderivDyCLM u‖ ^ 2 :=
    funext fun u ↦ by simp [homoNormSq_def]
  rw [h]; fun_prop

end HomogeneousEnergy

/-! ### Section 2: Anisotropic Spatial Dilation and Change of Variables -/

section SpatialDilation

private def kpDilateLinear (t : ℝ) : E₂ →ₗ[ℝ] E₂ where
  toFun z := WithLp.toLp 2 ![Real.exp (2 / 3 * t) * z 0, Real.exp (4 / 3 * t) * z 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_left_comm]

/-- Anisotropic spatial dilation `(x, y) ↦ (exp (2 / 3 * t) * x, exp (4 / 3 * t) * y)` on
`EuclideanSpace ℝ (Fin 2)` as a continuous linear equivalence. -/
def kpDilateEquiv (t : ℝ) : E₂ ≃L[ℝ] E₂ where
  toLinearMap := kpDilateLinear t
  invFun := kpDilateLinear (-t)
  left_inv _ := by ext i; fin_cases i <;> simp [kpDilateLinear, ← mul_assoc, ← Real.exp_add]
  right_inv _ := by ext i; fin_cases i <;> simp [kpDilateLinear, ← mul_assoc, ← Real.exp_add]
  continuous_toFun := (kpDilateLinear t).continuous_of_finiteDimensional
  continuous_invFun := (kpDilateLinear (-t)).continuous_of_finiteDimensional

/-- Explicit coordinate formula for `kpDilateEquiv`. -/
theorem kpDilateEquiv_apply (t : ℝ) (z : E₂) :
    kpDilateEquiv t z =
      WithLp.toLp 2 ![Real.exp (2 / 3 * t) * z 0, Real.exp (4 / 3 * t) * z 1] := by rfl

/-- First coordinate of `kpDilateEquiv t z`. -/
@[simp] theorem kpDilateEquiv_apply_zero (t : ℝ) (z : E₂) :
    kpDilateEquiv t z 0 = Real.exp (2 / 3 * t) * z 0 := by rfl

/-- Second coordinate of `kpDilateEquiv t z`. -/
@[simp] theorem kpDilateEquiv_apply_one (t : ℝ) (z : E₂) :
    kpDilateEquiv t z 1 = Real.exp (4 / 3 * t) * z 1 := by rfl

/-- Action of `kpDilateEquiv t` on the first standard basis vector `e₀`. -/
@[simp] theorem kpDilateEquiv_e₀ (t : ℝ) :
    kpDilateEquiv t e₀ = Real.exp (2 / 3 * t) • e₀ := by
  ext i; fin_cases i <;> simp [kpDilateEquiv_apply]

/-- Action of `kpDilateEquiv t` on the second standard basis vector `e₁`. -/
@[simp] theorem kpDilateEquiv_e₁ (t : ℝ) :
    kpDilateEquiv t e₁ = Real.exp (4 / 3 * t) • e₁ := by
  ext i; fin_cases i <;> simp [kpDilateEquiv_apply]

/-- At `t = 0`, `kpDilateEquiv 0` is the identity equivalence. -/
@[simp] theorem kpDilateEquiv_zero : kpDilateEquiv 0 = ContinuousLinearEquiv.refl ℝ E₂ := by
  ext z i; fin_cases i <;> simp [kpDilateEquiv_apply]

/-- The inverse of `kpDilateEquiv t` is `kpDilateEquiv (-t)`. -/
@[simp] theorem kpDilateEquiv_symm (t : ℝ) : (kpDilateEquiv t).symm = kpDilateEquiv (-t) := by
  ext z i; rfl

/-- Group composition law `kpDilateEquiv (s + t) z = kpDilateEquiv s (kpDilateEquiv t z)`. -/
theorem kpDilateEquiv_add (s t : ℝ) (z : E₂) :
    kpDilateEquiv (s + t) z = kpDilateEquiv s (kpDilateEquiv t z) := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · change kpDilateEquiv (s + t) z 0 = kpDilateEquiv s (kpDilateEquiv t z) 0
    simp only [kpDilateEquiv_apply_zero, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  · change kpDilateEquiv (s + t) z 1 = kpDilateEquiv s (kpDilateEquiv t z) 1
    simp only [kpDilateEquiv_apply_one, ← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Equivalence composition form of `kpDilateEquiv_add`. -/
theorem kpDilateEquiv_trans (s t : ℝ) :
    (kpDilateEquiv t).trans (kpDilateEquiv s) = kpDilateEquiv (s + t) :=
  ContinuousLinearEquiv.ext (funext fun z ↦ (kpDilateEquiv_add s t z).symm)

/-- Determinant of the anisotropic dilation `kpDilateEquiv t` is `exp (2 * t)`. -/
theorem det_kpDilateEquiv (t : ℝ) :
    LinearMap.det (kpDilateEquiv t : E₂ →ₗ[ℝ] E₂) = Real.exp (2 * t) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = e₀ := by ext i; fin_cases i <;> simp [b]
  have hb1 : b 1 = e₁ := by ext i; fin_cases i <;> simp [b]
  have h00 : LinearMap.toMatrix b b (kpDilateEquiv t : E₂ →ₗ[ℝ] E₂) 0 0 = Real.exp (2 / 3 * t) := by
    simp [LinearMap.toMatrix_apply, hb0, b]
  have h10 : LinearMap.toMatrix b b (kpDilateEquiv t : E₂ →ₗ[ℝ] E₂) 1 0 = 0 := by
    simp [LinearMap.toMatrix_apply, hb0, b]
  have h01 : LinearMap.toMatrix b b (kpDilateEquiv t : E₂ →ₗ[ℝ] E₂) 0 1 = 0 := by
    simp [LinearMap.toMatrix_apply, hb1, b]
  have h11 : LinearMap.toMatrix b b (kpDilateEquiv t : E₂ →ₗ[ℝ] E₂) 1 1 = Real.exp (4 / 3 * t) := by
    simp [LinearMap.toMatrix_apply, hb1, b]
  rw [h00, h11, h01, h10, mul_zero, sub_zero, ← Real.exp_add]
  congr 1; ring

/-- Pushforward of planar Lebesgue measure under `kpDilateEquiv t`. -/
theorem map_volume_kpDilateEquiv (t : ℝ) :
    Measure.map (kpDilateEquiv t) (volume : Measure E₂) =
      ENNReal.ofReal (Real.exp (-2 * t)) • (volume : Measure E₂) := by
  have hdet : LinearMap.det (kpDilateEquiv t : E₂ →ₗ[ℝ] E₂) ≠ 0 := by
    rw [det_kpDilateEquiv]; exact (Real.exp_pos _).ne'
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E₂) hdet
  rw [det_kpDilateEquiv, ← Real.exp_neg, abs_of_pos (Real.exp_pos _),
    show -(2 * t) = -2 * t by ring] at hmap
  exact hmap

private lemma qmp_kpDilateEquiv (t : ℝ) :
    QuasiMeasurePreserving (kpDilateEquiv t) (volume : Measure E₂) volume :=
  QuasiMeasurePreserving.of_map_le_smul (kpDilateEquiv t).continuous.aemeasurable
    (map_volume_kpDilateEquiv t).le

/-- Vector-valued Bochner integral change of variables under `kpDilateEquiv t`. -/
theorem integral_smul_comp_kpDilateEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E₂ → F) (t : ℝ) :
    ∫ z, f (kpDilateEquiv t z) = Real.exp (-2 * t) • ∫ z, f z := by
  have hcov := integral_map_equiv (μ := (volume : Measure E₂))
    (kpDilateEquiv t).toHomeomorph.toMeasurableEquiv f
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
    map_volume_kpDilateEquiv, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at hcov
  simpa [Function.comp_def] using hcov.symm

/-- Real-valued Lebesgue integral change of variables under `kpDilateEquiv t`. -/
theorem integral_comp_kpDilateEquiv (f : E₂ → ℝ) (t : ℝ) :
    ∫ z, f (kpDilateEquiv t z) = Real.exp (-2 * t) * ∫ z, f z := by
  simpa [smul_eq_mul] using integral_smul_comp_kpDilateEquiv f t

/-- Scaling of the `Lᵖ` seminorm under precomposition by `kpDilateEquiv t`. -/
theorem eLpNorm_comp_kpDilateEquiv {G : Type*} [TopologicalSpace G] [ContinuousENorm G]
    (f : E₂ → G) (t : ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun z ↦ f (kpDilateEquiv t z)) p (volume : Measure E₂) =
      ENNReal.ofReal (Real.exp (-2 / p.toReal * t)) * eLpNorm f p (volume : Measure E₂) := by
  have h := Measure.eLpNorm_comp_continuousLinearEquiv (volume : Measure E₂) f (kpDilateEquiv t) p
  simp only [Function.comp_def, det_kpDilateEquiv, ← Real.exp_neg,
    abs_of_pos (Real.exp_pos _), one_div, ENNReal.toReal_inv,
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul] at h
  refine h.trans ?_
  congr 3; ring

/-- Integrability is preserved under precomposition by `kpDilateEquiv t`. -/
theorem integrable_comp_kpDilateEquiv_iff {F : Type*} [NormedAddCommGroup F]
    (f : E₂ → F) (t : ℝ) :
    Integrable (fun z ↦ f (kpDilateEquiv t z)) (volume : Measure E₂) ↔
      Integrable f (volume : Measure E₂) := by
  let e : E₂ ≃ᵐ E₂ := (kpDilateEquiv t).toHomeomorph.toMeasurableEquiv
  have he : (fun z ↦ f (kpDilateEquiv t z)) = f ∘ e := rfl
  rw [he, ← integrable_map_equiv e f]
  change Integrable f (Measure.map (kpDilateEquiv t) volume) ↔ Integrable f volume
  have hne : ENNReal.ofReal (Real.exp (-2 * t)) ≠ 0 := by simp [Real.exp_pos]
  rw [map_volume_kpDilateEquiv, integrable_smul_measure hne ENNReal.ofReal_ne_top]

/-- `MemLp` is preserved under precomposition by `kpDilateEquiv t`. -/
theorem memLp_comp_kpDilateEquiv_iff {F : Type*} [NormedAddCommGroup F]
    (f : E₂ → F) (t : ℝ) (p : ℝ≥0∞) :
    MemLp (fun z ↦ f (kpDilateEquiv t z)) p (volume : Measure E₂) ↔
      MemLp f p (volume : Measure E₂) :=
  ⟨fun h ↦ by simpa [← kpDilateEquiv_add] using h.comp_continuousLinearEquiv (kpDilateEquiv (-t)),
   fun h ↦ h.comp_continuousLinearEquiv (kpDilateEquiv t)⟩

private lemma norm_kpDilateEquiv_le (t : ℝ) (z : E₂) :
    ‖kpDilateEquiv t z‖ ≤ max (Real.exp (2 / 3 * t)) (Real.exp (4 / 3 * t)) * ‖z‖ := by
  let M : ℝ := max (Real.exp (2 / 3 * t)) (Real.exp (4 / 3 * t))
  have hM0 : 0 ≤ M := le_trans (Real.exp_pos _).le (le_max_left _ _)
  refine le_of_sq_le_sq ?_ (mul_nonneg hM0 (norm_nonneg z))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [kpDilateEquiv_apply_zero, kpDilateEquiv_apply_one, Real.norm_eq_abs, sq_abs]
  have h0 : (Real.exp (2 / 3 * t) * z 0) ^ 2 ≤ M ^ 2 * z 0 ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq' (by linarith [Real.exp_pos (2 / 3 * t)]) (le_max_left _ _)) (sq_nonneg _)
  have h1 : (Real.exp (4 / 3 * t) * z 1) ^ 2 ≤ M ^ 2 * z 1 ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq' (by linarith [Real.exp_pos (4 / 3 * t)]) (le_max_right _ _)) (sq_nonneg _)
  linarith

end SpatialDilation

/-! ### Section 3: Anisotropic Scaling Operator on `PlanarKPEnergy` -/

section ScalingOperator

private def kpScaleFiberLinear (t : ℝ) : F₃ →ₗ[ℝ] F₃ where
  toFun v :=
    WithLp.toLp 2 ![Real.exp t * v 0, Real.exp (5 / 3 * t) * v 1, Real.exp (5 / 3 * t) * v 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_left_comm]

private def kpScaleFiber (t : ℝ) : F₃ ≃L[ℝ] F₃ where
  toLinearMap := kpScaleFiberLinear t
  invFun := kpScaleFiberLinear (-t)
  left_inv _ := by ext i; fin_cases i <;> simp [kpScaleFiberLinear, ← mul_assoc, ← Real.exp_add]
  right_inv _ := by ext i; fin_cases i <;> simp [kpScaleFiberLinear, ← mul_assoc, ← Real.exp_add]
  continuous_toFun := (kpScaleFiberLinear t).continuous_of_finiteDimensional
  continuous_invFun := (kpScaleFiberLinear (-t)).continuous_of_finiteDimensional

private lemma kpScaleFiber_apply (t : ℝ) (v : F₃) :
    kpScaleFiber t v =
      WithLp.toLp 2
        ![Real.exp t * v 0, Real.exp (5 / 3 * t) * v 1, Real.exp (5 / 3 * t) * v 2] := rfl

private lemma kpScaleFiber_norm_le (t : ℝ) (v : F₃) :
    ‖kpScaleFiber t v‖ ≤ max (Real.exp t) (Real.exp (5 / 3 * t)) * ‖v‖ := by
  let M : ℝ := max (Real.exp t) (Real.exp (5 / 3 * t))
  have hM0 : 0 ≤ M := le_trans (Real.exp_pos t).le (le_max_left _ _)
  refine le_of_sq_le_sq ?_ (mul_nonneg hM0 (norm_nonneg v))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [kpScaleFiber_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have h0 : (Real.exp t * v 0) ^ 2 ≤ M ^ 2 * v 0 ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq' (by linarith [Real.exp_pos t]) (le_max_left _ _)) (sq_nonneg _)
  have h1 : (Real.exp (5 / 3 * t) * v 1) ^ 2 ≤ M ^ 2 * v 1 ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq' (by linarith [Real.exp_pos (5 / 3 * t)]) (le_max_right _ _)) (sq_nonneg _)
  have h2 : (Real.exp (5 / 3 * t) * v 2) ^ 2 ≤ M ^ 2 * v 2 ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq' (by linarith [Real.exp_pos (5 / 3 * t)]) (le_max_right _ _)) (sq_nonneg _)
  linarith

private def kpDilateLpCLM (t : ℝ) :
    Lp F₃ 2 (volume : Measure E₂) →L[ℝ] Lp F₃ 2 (volume : Measure E₂) :=
  Lp.compOfMapLeSmul ℝ (kpDilateEquiv t).continuous.aemeasurable ENNReal.ofReal_ne_top
    (map_volume_kpDilateEquiv t).le

private def kpScaleLpCLM (t : ℝ) :
    Lp F₃ 2 (volume : Measure E₂) →L[ℝ] Lp F₃ 2 (volume : Measure E₂) :=
  ((kpScaleFiber t : F₃ →L[ℝ] F₃).compLpL 2 (volume : Measure E₂)).comp (kpDilateLpCLM t)

private lemma kpScaleLpCLM_coeFn (t : ℝ) (f : Lp F₃ 2 (volume : Measure E₂)) :
    (kpScaleLpCLM t f : E₂ → F₃) =ᵐ[volume] fun z ↦ kpScaleFiber t (f (kpDilateEquiv t z)) := by
  filter_upwards [(kpScaleFiber t : F₃ →L[ℝ] F₃).coeFn_compLp (kpDilateLpCLM t f),
    Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (kpDilateEquiv t).continuous.aemeasurable
      ENNReal.ofReal_ne_top (map_volume_kpDilateEquiv t).le f] with z h1 h2
  change ((kpScaleFiber t : F₃ →L[ℝ] F₃).compLp (kpDilateLpCLM t f) : E₂ → F₃) z = _
  rw [h1]
  simp only [kpDilateLpCLM, Function.comp_apply] at h2 ⊢
  rw [h2]; rfl

private lemma kpScaleLpCLM_comp_neg (t : ℝ) (f : Lp F₃ 2 (volume : Measure E₂)) :
    kpScaleLpCLM (-t) (kpScaleLpCLM t f) = f := by
  refine Lp.ext ?_
  filter_upwards [kpScaleLpCLM_coeFn (-t) (kpScaleLpCLM t f),
    (qmp_kpDilateEquiv (-t)).ae_eq_comp (kpScaleLpCLM_coeFn t f)] with z h1 h2
  simp only [Function.comp_apply] at h2
  have hinv : kpDilateEquiv t (kpDilateEquiv (-t) z) = z := by
    rw [← kpDilateEquiv_add, add_neg_cancel, kpDilateEquiv_zero]; rfl
  rw [h1, h2, hinv]
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp [kpScaleFiber_apply, ← mul_assoc, ← Real.exp_add]

private def kpScaleLpCLE (t : ℝ) :
    Lp F₃ 2 (volume : Measure E₂) ≃L[ℝ] Lp F₃ 2 (volume : Measure E₂) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (kpScaleLpCLM t) (kpScaleLpCLM (-t))
    (ContinuousLinearMap.ext fun f ↦ by simpa [neg_neg] using kpScaleLpCLM_comp_neg (-t) f)
    (ContinuousLinearMap.ext (kpScaleLpCLM_comp_neg t))

private lemma fderiv_const_mul_comp_kpDilateEquiv {h : E₂ → ℝ} (hd : Differentiable ℝ h)
    (c t : ℝ) (z v : E₂) :
    fderiv ℝ (fun w ↦ c * h (kpDilateEquiv t w)) z v =
      c * fderiv ℝ h (kpDilateEquiv t z) (kpDilateEquiv t v) := by
  have h1 : HasFDerivAt (fun w ↦ h (kpDilateEquiv t w))
      ((fderiv ℝ h (kpDilateEquiv t z)).comp (kpDilateEquiv t : E₂ →L[ℝ] E₂)) z :=
    (hd (kpDilateEquiv t z)).hasFDerivAt.comp z (kpDilateEquiv t).hasFDerivAt
  have h2 : HasFDerivAt (fun w ↦ c * h (kpDilateEquiv t w))
      (c • ((fderiv ℝ h (kpDilateEquiv t z)).comp (kpDilateEquiv t : E₂ →L[ℝ] E₂))) z :=
    h1.const_mul c
  rw [h2.fderiv]; simp [smul_eq_mul]

private lemma kpTriple_scaled_eq {g : E₂ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (t : ℝ) (z : E₂) :
    kpTriple (fun w ↦ Real.exp (1 / 3 * t) * g (kpDilateEquiv t w)) z =
      kpScaleFiber t (kpTriple g (kpDilateEquiv t z)) := by
  have hg0 : Differentiable ℝ g := hg.differentiable (by simp)
  have hg1 : Differentiable ℝ (fun w ↦ fderiv ℝ g w e₀) :=
    ((hg.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable (by simp)
  have hdx : (fun w ↦ fderiv ℝ (fun y ↦ Real.exp (1 / 3 * t) * g (kpDilateEquiv t y)) w e₀) =
      fun w ↦ Real.exp t * fderiv ℝ g (kpDilateEquiv t w) e₀ := by
    ext w
    rw [fderiv_const_mul_comp_kpDilateEquiv hg0, kpDilateEquiv_e₀, map_smul, smul_eq_mul,
      ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · change kpTriple (fun w ↦ Real.exp (1 / 3 * t) * g (kpDilateEquiv t w)) z 0 =
      kpScaleFiber t (kpTriple g (kpDilateEquiv t z)) 0
    simp only [kpTriple_apply_zero, kpScaleFiber_apply, Matrix.cons_val_zero]
    exact congrFun hdx z
  · change kpTriple (fun w ↦ Real.exp (1 / 3 * t) * g (kpDilateEquiv t w)) z 1 =
      kpScaleFiber t (kpTriple g (kpDilateEquiv t z)) 1
    simp only [kpTriple_apply_one, kpScaleFiber_apply, Matrix.cons_val_one]
    rw [hdx, fderiv_const_mul_comp_kpDilateEquiv hg1, kpDilateEquiv_e₀, map_smul, smul_eq_mul,
      ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  · change kpTriple (fun w ↦ Real.exp (1 / 3 * t) * g (kpDilateEquiv t w)) z 2 =
      kpScaleFiber t (kpTriple g (kpDilateEquiv t z)) 2
    simp only [kpTriple_apply_two, kpScaleFiber_apply, Matrix.cons_val]
    rw [fderiv_const_mul_comp_kpDilateEquiv hg0, kpDilateEquiv_e₁, map_smul, smul_eq_mul,
      ← mul_assoc, ← Real.exp_add]
    congr 2; ring

private lemma toLp_coeFn_ae (u : PlanarKPEnergy) :
    (u.toLp : E₂ → F₃) =ᵐ[volume] fun z ↦
      WithLp.toLp 2 ![u.val z, u.dx z, u.antiderivDy z] := by
  have h0 : (u.val : E₂ → ℝ) =ᵐ[volume] fun z ↦ u.toLp z 0 := by
    rw [val_def]; exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).coeFn_compLp u.toLp
  have h1 : (u.dx : E₂ → ℝ) =ᵐ[volume] fun z ↦ u.toLp z 1 := by
    rw [dx_def]; exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).coeFn_compLp u.toLp
  have h2 : (u.antiderivDy : E₂ → ℝ) =ᵐ[volume] fun z ↦ u.toLp z 2 := by
    rw [antiderivDy_def]; exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).coeFn_compLp u.toLp
  filter_upwards [h0, h1, h2] with z hz0 hz1 hz2
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> [exact hz0.symm; exact hz1.symm; exact hz2.symm]

private lemma ofCompactSupport_toLp_ae {g : E₂ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) :
    ((ofCompactSupport hg hc).toLp : E₂ → F₃) =ᵐ[volume] kpTriple g := by
  filter_upwards [toLp_coeFn_ae (ofCompactSupport hg hc), ofCompactSupport_val_ae hg hc,
    ofCompactSupport_dx_ae hg hc, ofCompactSupport_antiderivDy_ae hg hc] with z hz h0 h1 h2
  rw [hz]
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp [h0, h1, h2]

private lemma kpScaleLpCLE_ofCompactSupport (t : ℝ) {g : E₂ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) :
    let g_t : E₂ → ℝ := fun z ↦ Real.exp (1 / 3 * t) * g (kpDilateEquiv t z)
    have hg_t : ContDiff ℝ (⊤ : ℕ∞) g_t := contDiff_const.mul (hg.comp (kpDilateEquiv t).contDiff)
    have hc_t : HasCompactSupport g_t :=
      (hc.comp_homeomorph (kpDilateEquiv t).toHomeomorph).comp_left (mul_zero _)
    kpScaleLpCLE t (ofCompactSupport hg hc).toLp = (ofCompactSupport hg_t hc_t).toLp := by
  intro g_t hg_t hc_t
  refine Lp.ext ?_
  filter_upwards [kpScaleLpCLM_coeFn t (ofCompactSupport hg hc).toLp,
    (qmp_kpDilateEquiv t).ae_eq_comp (ofCompactSupport_toLp_ae hg hc),
    ofCompactSupport_toLp_ae hg_t hc_t] with z h1 h2 h3
  simp only [Function.comp_apply] at h2
  change (kpScaleLpCLM t (ofCompactSupport hg hc).toLp : E₂ → F₃) z = _
  rw [h1, h2, h3, ← kpTriple_scaled_eq hg t z]

private lemma continuous_toLp : Continuous (fun v : PlanarKPEnergy ↦ v.toLp) := by
  have heq : (fun v : PlanarKPEnergy ↦ v.toLp) =
      fun v ↦ (toClosedSubmoduleEquiv v : Lp F₃ 2 (volume : Measure E₂)) :=
    funext fun v ↦ (toClosedSubmoduleEquiv_apply v).symm
  rw [heq]
  exact (continuous_subtypeVal (p := (· ∈ kpGeneratorSubmodule))).comp
    toClosedSubmoduleEquiv.continuous

private lemma kpScaleLpCLE_mem (t : ℝ) (u : PlanarKPEnergy) :
    kpScaleLpCLE t u.toLp ∈ kpGeneratorSubmodule := by
  let S : Set PlanarKPEnergy := {v | kpScaleLpCLE t v.toLp ∈ kpGeneratorSubmodule}
  have hclosed : IsClosed S :=
    kpGeneratorSubmodule.isClosed.preimage ((kpScaleLpCLE t).continuous.comp continuous_toLp)
  have hsub : Set.range (fun g : {g : E₂ → ℝ // ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g} ↦
      ofCompactSupport g.property.1 g.property.2) ⊆ S := by
    rintro _ ⟨⟨g, hg, hc⟩, rfl⟩
    change kpScaleLpCLE t (ofCompactSupport hg hc).toLp ∈ kpGeneratorSubmodule
    rw [kpScaleLpCLE_ofCompactSupport t hg hc]
    exact (ofCompactSupport _ _).mem_kpGeneratorSubmodule
  have huniv := hclosed.closure_subset_iff.mpr hsub
  rw [denseRange_ofCompactSupport.closure_eq] at huniv
  exact huniv (Set.mem_univ u)

/-- Anisotropic scaling automorphism on `PlanarKPEnergy` at scale parameter `t : ℝ`, acting by
`u(x, y) ↦ exp t * u(exp (2 / 3 * t) * x, exp (4 / 3 * t) * y)` on values and by
`exp (5 / 3 * t) * (·)(exp (2 / 3 * t) * x, exp (4 / 3 * t) * y)` on derivatives. -/
def kpScaleCLE (t : ℝ) : PlanarKPEnergy ≃L[ℝ] PlanarKPEnergy where
  toFun u := ⟨kpScaleLpCLE t u.toLp, kpScaleLpCLE_mem t u⟩
  invFun u := ⟨kpScaleLpCLE (-t) u.toLp, kpScaleLpCLE_mem (-t) u⟩
  left_inv u := toLp_injective ((kpScaleLpCLE t).symm_apply_apply u.toLp)
  right_inv u := toLp_injective ((kpScaleLpCLE t).apply_symm_apply u.toLp)
  map_add' u v := toLp_injective (map_add (kpScaleLpCLE t) u.toLp v.toLp)
  map_smul' c u := toLp_injective (map_smul (kpScaleLpCLE t) c u.toLp)
  continuous_toFun := by
    have heq : (fun u : PlanarKPEnergy ↦
          ({ toLp := kpScaleLpCLE t u.toLp,
             mem_kpGeneratorSubmodule := kpScaleLpCLE_mem t u } : PlanarKPEnergy)) =
        fun u ↦ toClosedSubmoduleEquiv.symm ⟨kpScaleLpCLE t u.toLp, kpScaleLpCLE_mem t u⟩ :=
      funext fun u ↦ toLp_injective
        (toClosedSubmoduleEquiv_symm_apply ⟨kpScaleLpCLE t u.toLp, kpScaleLpCLE_mem t u⟩).symm
    rw [heq]
    exact toClosedSubmoduleEquiv.symm.continuous.comp
      (Continuous.subtype_mk ((kpScaleLpCLE t).continuous.comp continuous_toLp) _)
  continuous_invFun := by
    have heq : (fun u : PlanarKPEnergy ↦
          ({ toLp := kpScaleLpCLE (-t) u.toLp,
             mem_kpGeneratorSubmodule := kpScaleLpCLE_mem (-t) u } : PlanarKPEnergy)) =
        fun u ↦ toClosedSubmoduleEquiv.symm
          ⟨kpScaleLpCLE (-t) u.toLp, kpScaleLpCLE_mem (-t) u⟩ :=
      funext fun u ↦ toLp_injective
        (toClosedSubmoduleEquiv_symm_apply
          ⟨kpScaleLpCLE (-t) u.toLp, kpScaleLpCLE_mem (-t) u⟩).symm
    rw [heq]
    exact toClosedSubmoduleEquiv.symm.continuous.comp
      (Continuous.subtype_mk ((kpScaleLpCLE (-t)).continuous.comp continuous_toLp) _)

/-- Anisotropic scaling map `kpScale u t := kpScaleCLE t u` on `PlanarKPEnergy`. -/
def kpScale (u : PlanarKPEnergy) (t : ℝ) : PlanarKPEnergy := kpScaleCLE t u

/-- Definitional unfolding lemma for `kpScale`. -/
theorem kpScale_def (u : PlanarKPEnergy) (t : ℝ) : kpScale u t = kpScaleCLE t u := by rfl

/-- Action of `kpScale` on smooth compactly supported generators `ofCompactSupport`. -/
theorem kpScale_ofCompactSupport (t : ℝ) {g : E₂ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) :
    let g_t : E₂ → ℝ := fun z ↦ Real.exp (1 / 3 * t) * g (kpDilateEquiv t z)
    have hg_t : ContDiff ℝ (⊤ : ℕ∞) g_t := contDiff_const.mul (hg.comp (kpDilateEquiv t).contDiff)
    have hc_t : HasCompactSupport g_t :=
      (hc.comp_homeomorph (kpDilateEquiv t).toHomeomorph).comp_left (mul_zero _)
    kpScale (ofCompactSupport hg hc) t = ofCompactSupport hg_t hc_t := by
  intro g_t hg_t hc_t
  exact toLp_injective (kpScaleLpCLE_ofCompactSupport t hg hc)

end ScalingOperator

/-! ### Section 4: Full API for `kpScale` -/

section ScalingAPI

private lemma coeFn_kpScale_proj_ae (u : PlanarKPEnergy) (t : ℝ) (i : Fin 3) :
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).compLp (kpScale u t).toLp : E₂ → ℝ) =ᵐ[volume]
      fun z ↦ kpScaleFiber t (u.toLp (kpDilateEquiv t z)) i := by
  filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).coeFn_compLp (kpScale u t).toLp,
    kpScaleLpCLM_coeFn t u.toLp] with z h1 h2
  rw [h1]
  change ((kpScaleLpCLM t u.toLp : E₂ → F₃) z) i = _
  rw [h2]

/-- Almost-everywhere formula for `(kpScale u t).val`. -/
theorem coeFn_kpScale_val_ae (u : PlanarKPEnergy) (t : ℝ) :
    ((kpScale u t).val : E₂ → ℝ) =ᵐ[volume]
      fun z ↦ Real.exp t * u.val (kpDilateEquiv t z) := by
  have hval : (u.val : E₂ → ℝ) =ᵐ[volume] fun z ↦ u.toLp z 0 := by
    rw [val_def]; exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).coeFn_compLp u.toLp
  rw [val_def]
  filter_upwards [coeFn_kpScale_proj_ae u t 0, (qmp_kpDilateEquiv t).ae_eq_comp hval]
    with z hz h2
  simp only [Function.comp_apply] at h2
  rw [hz, h2]; simp [kpScaleFiber_apply]

/-- Almost-everywhere formula for `(kpScale u t).dx`. -/
theorem coeFn_kpScale_dx_ae (u : PlanarKPEnergy) (t : ℝ) :
    ((kpScale u t).dx : E₂ → ℝ) =ᵐ[volume]
      fun z ↦ Real.exp (5 / 3 * t) * u.dx (kpDilateEquiv t z) := by
  have hdx : (u.dx : E₂ → ℝ) =ᵐ[volume] fun z ↦ u.toLp z 1 := by
    rw [dx_def]; exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).coeFn_compLp u.toLp
  rw [dx_def]
  filter_upwards [coeFn_kpScale_proj_ae u t 1, (qmp_kpDilateEquiv t).ae_eq_comp hdx]
    with z hz h2
  simp only [Function.comp_apply] at h2
  rw [hz, h2]; simp [kpScaleFiber_apply]

/-- Almost-everywhere formula for `(kpScale u t).antiderivDy`. -/
theorem coeFn_kpScale_antiderivDy_ae (u : PlanarKPEnergy) (t : ℝ) :
    ((kpScale u t).antiderivDy : E₂ → ℝ) =ᵐ[volume]
      fun z ↦ Real.exp (5 / 3 * t) * u.antiderivDy (kpDilateEquiv t z) := by
  have hady : (u.antiderivDy : E₂ → ℝ) =ᵐ[volume] fun z ↦ u.toLp z 2 := by
    rw [antiderivDy_def]; exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).coeFn_compLp u.toLp
  rw [antiderivDy_def]
  filter_upwards [coeFn_kpScale_proj_ae u t 2, (qmp_kpDilateEquiv t).ae_eq_comp hady]
    with z hz h2
  simp only [Function.comp_apply] at h2
  rw [hz, h2]; simp [kpScaleFiber_apply]

/-- Scaling by `t = 0` is the identity on `PlanarKPEnergy`. -/
@[simp] theorem kpScale_zero (u : PlanarKPEnergy) : kpScale u 0 = u := by
  refine ext_val (Lp.ext ?_)
  filter_upwards [coeFn_kpScale_val_ae u 0] with z hz; simp [hz]

/-- Scaling `0` gives `0`. -/
@[simp] theorem kpScale_zero_left (t : ℝ) : kpScale 0 t = 0 := map_zero (kpScaleCLE t)

/-- Group composition law `kpScale (kpScale u s) t = kpScale u (s + t)`. -/
@[simp] theorem kpScale_kpScale (u : PlanarKPEnergy) (s t : ℝ) :
    kpScale (kpScale u s) t = kpScale u (s + t) := by
  refine ext_val (Lp.ext ?_)
  filter_upwards [coeFn_kpScale_val_ae (kpScale u s) t,
    (qmp_kpDilateEquiv t).ae_eq_comp (coeFn_kpScale_val_ae u s),
    coeFn_kpScale_val_ae u (s + t)] with z h1 h2 h3
  simp only [Function.comp_apply] at h2
  rw [h1, h2, h3, ← mul_assoc, mul_comm (Real.exp t) (Real.exp s), ← Real.exp_add,
    ← kpDilateEquiv_add s t z]

/-- Additive form of the scaling group law `kpScale u (s + t) = kpScale (kpScale u s) t`. -/
theorem kpScale_add (u : PlanarKPEnergy) (s t : ℝ) :
    kpScale u (s + t) = kpScale (kpScale u s) t :=
  (kpScale_kpScale u s t).symm

/-- At `t = 0`, `kpScaleCLE 0` is the identity equivalence. -/
@[simp] theorem kpScaleCLE_zero : kpScaleCLE 0 = ContinuousLinearEquiv.refl ℝ PlanarKPEnergy :=
  ContinuousLinearEquiv.ext (funext fun u ↦ kpScale_zero u)

/-- The inverse of `kpScaleCLE t` is `kpScaleCLE (-t)`. -/
@[simp] theorem kpScaleCLE_symm (t : ℝ) : (kpScaleCLE t).symm = kpScaleCLE (-t) :=
  ContinuousLinearEquiv.ext (funext fun _ ↦ rfl)

/-- Composition of `kpScaleCLE` along `s` and `t` equals `kpScaleCLE (s + t)`. -/
theorem kpScaleCLE_trans (s t : ℝ) :
    (kpScaleCLE s).trans (kpScaleCLE t) = kpScaleCLE (s + t) :=
  ContinuousLinearEquiv.ext (funext fun u ↦ kpScale_kpScale u s t)

/-- Negation commutes with `kpScale`. -/
@[simp] theorem kpScale_neg (u : PlanarKPEnergy) (t : ℝ) : kpScale (-u) t = -kpScale u t :=
  map_neg (kpScaleCLE t) u

/-- Scalar multiplication commutes with `kpScale`. -/
@[simp] theorem kpScale_smul (c : ℝ) (u : PlanarKPEnergy) (t : ℝ) :
    kpScale (c • u) t = c • kpScale u t :=
  map_smul (kpScaleCLE t) c u

/-- Addition in `PlanarKPEnergy` commutes with `kpScale`. -/
@[simp] theorem kpScale_add_left (u v : PlanarKPEnergy) (t : ℝ) :
    kpScale (u + v) t = kpScale u t + kpScale v t :=
  map_add (kpScaleCLE t) u v

/-- Subtraction in `PlanarKPEnergy` commutes with `kpScale`. -/
@[simp] theorem kpScale_sub_left (u v : PlanarKPEnergy) (t : ℝ) :
    kpScale (u - v) t = kpScale u t - kpScale v t :=
  map_sub (kpScaleCLE t) u v

/-- Scaling at a fixed parameter `t` is injective on `PlanarKPEnergy`. -/
theorem kpScale_injective (t : ℝ) : Function.Injective (fun u ↦ kpScale u t) :=
  (kpScaleCLE t).injective

/-- Scaling by `t` and `-t` cancels on `PlanarKPEnergy`. -/
theorem kpScale_kpScale_neg (u : PlanarKPEnergy) (t : ℝ) :
    kpScale (kpScale u t) (-t) = u := by
  rw [kpScale_kpScale, add_neg_cancel, kpScale_zero]

/-- Scaling by `-t` and `t` cancels on `PlanarKPEnergy`. -/
theorem kpScale_neg_kpScale (u : PlanarKPEnergy) (t : ℝ) :
    kpScale (kpScale u (-t)) t = u := by
  rw [kpScale_kpScale, neg_add_cancel, kpScale_zero]

/-- Scaling of the `Lᵖ` seminorm of `(kpScale u t).val` for any `p : ℝ≥0∞`. -/
theorem eLpNorm_kpScale_val (u : PlanarKPEnergy) (t : ℝ) (p : ℝ≥0∞) :
    eLpNorm ((kpScale u t).val : E₂ → ℝ) p (volume : Measure E₂) =
      ENNReal.ofReal (Real.exp ((1 - 2 / p.toReal) * t)) *
        eLpNorm (u.val : E₂ → ℝ) p (volume : Measure E₂) := by
  rw [eLpNorm_congr_ae (coeFn_kpScale_val_ae u t)]
  change eLpNorm (Real.exp t • fun z ↦ u.val (kpDilateEquiv t z)) p volume = _
  rw [eLpNorm_const_smul, eLpNorm_comp_kpDilateEquiv, ← mul_assoc, Real.eNorm_eq_ofReal_abs,
    abs_of_pos (Real.exp_pos t), ← ENNReal.ofReal_mul (Real.exp_pos t).le, ← Real.exp_add]
  congr 3; ring

/-- `kpScale` preserves the `L²` norm of the value component: `‖(kpScale u t).val‖ = ‖u.val‖`. -/
theorem norm_kpScale_val (u : PlanarKPEnergy) (t : ℝ) : ‖(kpScale u t).val‖ = ‖u.val‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_kpScale_val u t 2]; simp

/-- Scaling of the `L²` norm of the `dx` component under `kpScale`. -/
theorem norm_kpScale_dx (u : PlanarKPEnergy) (t : ℝ) :
    ‖(kpScale u t).dx‖ = Real.exp (2 / 3 * t) * ‖u.dx‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_kpScale_dx_ae u t)]
  change (eLpNorm (Real.exp (5 / 3 * t) • fun z ↦ u.dx (kpDilateEquiv t z)) 2 volume).toReal = _
  rw [eLpNorm_const_smul, eLpNorm_comp_kpDilateEquiv, ← mul_assoc, Real.eNorm_eq_ofReal_abs,
    abs_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofNat]
  congr 2; ring

/-- Scaling of the `L²` norm of the `antiderivDy` component under `kpScale`. -/
theorem norm_kpScale_antiderivDy (u : PlanarKPEnergy) (t : ℝ) :
    ‖(kpScale u t).antiderivDy‖ = Real.exp (2 / 3 * t) * ‖u.antiderivDy‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_kpScale_antiderivDy_ae u t)]
  change (eLpNorm (Real.exp (5 / 3 * t) • fun z ↦ u.antiderivDy (kpDilateEquiv t z)) 2
    volume).toReal = _
  rw [eLpNorm_const_smul, eLpNorm_comp_kpDilateEquiv, ← mul_assoc, Real.eNorm_eq_ofReal_abs,
    abs_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofNat]
  congr 2; ring

/-- Scaling law for the homogeneous seminorm squared:
`homoNormSq (kpScale u t) = Real.exp (4 / 3 * t) * homoNormSq u`. -/
theorem homoNormSq_kpScale (u : PlanarKPEnergy) (t : ℝ) :
    homoNormSq (kpScale u t) = Real.exp (4 / 3 * t) * homoNormSq u := by
  rw [homoNormSq_def, homoNormSq_def, norm_kpScale_dx, norm_kpScale_antiderivDy, mul_pow, mul_pow,
    ← Real.exp_natCast_mul]
  rw [show (2 : ℕ) * (2 / 3 * t) = 4 / 3 * t by push_cast; ring]
  ring

/-- Squared energy norm formula for `kpScale u t`. -/
theorem norm_sq_kpScale (u : PlanarKPEnergy) (t : ℝ) :
    ‖kpScale u t‖ ^ 2 = ‖u.val‖ ^ 2 + Real.exp (4 / 3 * t) * homoNormSq u := by
  rw [norm_sq_eq_val_add_homoNormSq, norm_kpScale_val, homoNormSq_kpScale]

/-- Operator norm bound for `kpScale u t`: `‖kpScale u t‖ ≤ max 1 (Real.exp (2 / 3 * t)) * ‖u‖`.
-/
theorem norm_kpScale_le (u : PlanarKPEnergy) (t : ℝ) :
    ‖kpScale u t‖ ≤ max 1 (Real.exp (2 / 3 * t)) * ‖u‖ := by
  have hmax : 0 ≤ max 1 (Real.exp (2 / 3 * t)) := le_trans zero_le_one (le_max_left _ _)
  refine le_of_sq_le_sq ?_ (mul_nonneg hmax (norm_nonneg u))
  rw [norm_sq_kpScale, mul_pow, norm_sq_eq_val_add_homoNormSq]
  have h1 : (1 : ℝ) ≤ (max 1 (Real.exp (2 / 3 * t))) ^ 2 := by
    have := le_max_left (1 : ℝ) (Real.exp (2 / 3 * t)); nlinarith
  have h2 : Real.exp (4 / 3 * t) ≤ (max 1 (Real.exp (2 / 3 * t))) ^ 2 := by
    have hle := le_max_right (1 : ℝ) (Real.exp (2 / 3 * t))
    have hexp : Real.exp (4 / 3 * t) = (Real.exp (2 / 3 * t)) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hexp]; exact sq_le_sq' (by linarith [Real.exp_pos (2 / 3 * t)]) hle
  calc ‖u.val‖ ^ 2 + Real.exp (4 / 3 * t) * homoNormSq u
      ≤ (max 1 (Real.exp (2 / 3 * t))) ^ 2 * ‖u.val‖ ^ 2 +
          (max 1 (Real.exp (2 / 3 * t))) ^ 2 * homoNormSq u :=
        add_le_add (by nlinarith [sq_nonneg ‖u.val‖])
          (mul_le_mul_of_nonneg_right h2 (homoNormSq_nonneg u))
    _ = (max 1 (Real.exp (2 / 3 * t))) ^ 2 * (‖u.val‖ ^ 2 + homoNormSq u) := by ring

/-- Scaling of `∫ z, |u.val z| ^ q` under `kpScale` for any real exponent `q`. -/
theorem integral_abs_rpow_kpScale_eq (q : ℝ) (u : PlanarKPEnergy) (t : ℝ) :
    ∫ z, |(kpScale u t).val z| ^ q = Real.exp ((q - 2) * t) * ∫ z, |u.val z| ^ q := by
  have hae : (fun z ↦ |(kpScale u t).val z| ^ q) =ᵐ[volume]
      fun z ↦ Real.exp (q * t) * |u.val (kpDilateEquiv t z)| ^ q := by
    filter_upwards [coeFn_kpScale_val_ae u t] with z hz
    rw [hz, abs_mul, abs_of_pos (Real.exp_pos t),
      Real.mul_rpow (Real.exp_pos t).le (abs_nonneg _), ← Real.exp_mul, mul_comm t q]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_comp_kpDilateEquiv (fun z ↦ |u.val z| ^ q) t, ← mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Scaling of `∫ z, |u.val z| ^ q` under `kpScale` for `2 ≤ q ≤ 6`. -/
theorem integral_abs_rpow_kpScale {q : ℝ} (hq2 : 2 ≤ q) (hq6 : q ≤ 6) (u : PlanarKPEnergy)
    (t : ℝ) :
    ∫ z, |(kpScale u t).val z| ^ q = Real.exp ((q - 2) * t) * ∫ z, |u.val z| ^ q := by
  have hq0 : 0 < q := by linarith
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := by simp [hq0]
  have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpow : ∀ v : PlanarKPEnergy,
      MemLp (v.val : E₂ → ℝ) (ENNReal.ofReal q) (volume : Measure E₂) →
      ENNReal.ofReal (∫ z, |v.val z| ^ q) =
        (eLpNorm (v.val : E₂ → ℝ) (ENNReal.ofReal q) volume) ^ q := fun v hv ↦ by
    have hint : Integrable (fun z ↦ |v.val z| ^ q) volume := by
      have h := (integrable_norm_rpow_iff (Lp.aestronglyMeasurable v.val) hq_ne0 hq_top).mpr hv
      simpa only [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs] using h
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_top (Lp.aestronglyMeasurable v.val),
      ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
      ENNReal.rpow_one]
    refine lintegral_congr fun z ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
  have hofReal : ENNReal.ofReal (∫ z, |(kpScale u t).val z| ^ q) =
      ENNReal.ofReal (Real.exp ((q - 2) * t) * ∫ z, |u.val z| ^ q) := by
    rw [hpow (kpScale u t) (memLp_val_of_two_le_le_six hq2 hq6 (kpScale u t)),
      eLpNorm_kpScale_val, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      ← hpow u (memLp_val_of_two_le_le_six hq2 hq6 u), ENNReal.toReal_ofReal hq0.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq0.le,
      ← Real.exp_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2; field_simp [hq0.ne']
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ by positivity)
    (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ by positivity))).mp hofReal

/-- Positivity of `∫ z, |u.val z| ^ q` for nonzero `u : PlanarKPEnergy` and `2 ≤ q ≤ 6`. -/
theorem integral_abs_rpow_val_pos {u : PlanarKPEnergy} (hu : u ≠ 0) {q : ℝ} (hq2 : 2 ≤ q)
    (hq6 : q ≤ 6) :
    0 < ∫ z, |u.val z| ^ q := by
  have hint : Integrable (fun z ↦ |u.val z| ^ q) (volume : Measure E₂) :=
    ((exists_integral_abs_rpow_le_of_two_le_le_six hq2 hq6).choose_spec.2 u).1
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ by positivity) fun heq ↦ ?_
  have hae0 : (fun z ↦ |u.val z| ^ q) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hint).mp heq.symm
  have hu0 : u.val = 0 := Lp.ext <| by
    filter_upwards [hae0, Lp.coeFn_zero ℝ 2 (volume : Measure E₂)] with z hz h0
    have hpow : |u.val z| ^ q = 0 := hz
    rw [Real.rpow_eq_zero (abs_nonneg _) (by linarith)] at hpow
    rw [abs_eq_zero.mp hpow, h0, Pi.zero_apply]
  exact hu (val_injective (hu0.trans val_zero.symm))

private lemma continuous_kpDilateEquiv_apply (z : E₂) :
    Continuous (fun t : ℝ ↦ kpDilateEquiv t z) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const

private lemma continuous_kpScaleFiber_apply :
    Continuous (fun p : ℝ × F₃ ↦ kpScaleFiber p.1 p.2) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · exact (Real.continuous_exp.comp continuous_fst).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp continuous_snd)
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous.comp continuous_snd)
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp continuous_snd)

private lemma continuous_kpTriple {g : E₂ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    Continuous (kpTriple g) := by
  have h2top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hg2 : ContDiff ℝ 2 g := hg.of_le h2top
  have hfd := hg2.continuous_fderiv (by norm_num)
  have h0 : Continuous (fun z ↦ fderiv ℝ g z e₀) := hfd.clm_apply continuous_const
  have h1 : Continuous (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ g w e₀) z e₀) :=
    (((hg.fderiv_right (m := 1) (by simp)).clm_apply
      (contDiff_const (c := e₀))).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h2 : Continuous (fun z ↦ fderiv ℝ g z e₁) := hfd.clm_apply continuous_const
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · simpa [kpTriple_def] using h0
  · simpa [kpTriple_def] using h1
  · simpa [kpTriple_def] using h2

private lemma hasCompactSupport_kpTriple {g : E₂ → ℝ} (hc : HasCompactSupport g) :
    HasCompactSupport (kpTriple g) := by
  have h0 := hc.fderiv_apply (𝕜 := ℝ) e₀; have h1 := h0.fderiv_apply (𝕜 := ℝ) e₀
  refine HasCompactSupport.of_support_subset_isCompact ((h0.isCompact.union h1.isCompact).union
    (hc.fderiv_apply (𝕜 := ℝ) e₁).isCompact) fun z hz ↦ ?_
  by_contra hn
  have h0z : fderiv ℝ g z e₀ = 0 := by_contra fun h ↦ hn (.inl (.inl (subset_tsupport _ h)))
  have h1z : fderiv ℝ (fun w ↦ fderiv ℝ g w e₀) z e₀ = 0 :=
    by_contra fun h ↦ hn (.inl (.inr (subset_tsupport _ h)))
  have h2z : fderiv ℝ g z e₁ = 0 := by_contra fun h ↦ hn (.inr (subset_tsupport _ h))
  apply Function.mem_support.mp hz
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp [kpTriple_def, h0z, h1z, h2z]

private lemma tendsto_kpScale_ofCompactSupport_zero {g : E₂ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) :
    Tendsto (fun t : ℝ ↦ kpScale (ofCompactSupport hg hc) t) (𝓝 0)
      (𝓝 (ofCompactSupport hg hc)) := by
  let u := ofCompactSupport hg hc
  let F : ℝ → E₂ → F₃ := fun t z ↦ kpScaleFiber t (kpTriple g (kpDilateEquiv t z))
  have hcT := continuous_kpTriple hg
  have hsuppT := hasCompactSupport_kpTriple hc
  obtain ⟨R, hRpos, hRsub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport (kpTriple g) ⊆ closedBall (0 : E₂) R := by
    obtain ⟨R, hR⟩ := hsuppT.isCompact.isBounded.subset_closedBall (0 : E₂)
    exact ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ w : E₂, ‖kpTriple g w‖ ≤ M := by
    obtain ⟨M, hM⟩ := hsuppT.isCompact.bddAbove_image hcT.norm.continuousOn
    refine ⟨max M 0, fun w ↦ ?_⟩
    by_cases hw : w ∈ tsupport (kpTriple g)
    · exact (hM ⟨w, hw, rfl⟩).trans (le_max_left _ _)
    · simp [image_eq_zero_of_notMem_tsupport hw]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let R' : ℝ := Real.exp (4 / 3) * R
  let bound : E₂ → ℝ :=
    (closedBall (0 : E₂) R').indicator fun _ ↦ ((Real.exp (5 / 3) + 1) * M) ^ 2
  have hbound_int : Integrable bound (volume : Measure E₂) :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun z ↦ ‖F t z - kpTriple g z‖ ^ 2) volume :=
    .of_forall fun t ↦ by
      have hcFt : Continuous (F t) :=
        (kpScaleFiber t).continuous.comp (hcT.comp (kpDilateEquiv t).continuous)
      exact ((hcFt.sub hcT).norm.pow 2).aestronglyMeasurable
  have hF_dom : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᵐ z ∂(volume : Measure E₂),
      ‖‖F t z - kpTriple g z‖ ^ 2‖ ≤ bound z := by
    refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun t ht ↦
      .of_forall fun z ↦ ?_
    rw [Real.dist_eq, sub_zero] at ht
    have ht_lo : -1 ≤ t := (abs_le.mp ht.le).1
    have ht_hi : t ≤ 1 := (abs_le.mp ht.le).2
    have hnorm_F : ‖F t z‖ ≤ Real.exp (5 / 3) * M :=
      (kpScaleFiber_norm_le t (kpTriple g (kpDilateEquiv t z))).trans (mul_le_mul
        (max_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by linarith)))
        (hM _) (norm_nonneg _) (Real.exp_pos _).le)
    have hnorm_sub : ‖F t z - kpTriple g z‖ ≤ (Real.exp (5 / 3) + 1) * M := by
      calc ‖F t z - kpTriple g z‖ ≤ ‖F t z‖ + ‖kpTriple g z‖ := norm_sub_le _ _
        _ ≤ Real.exp (5 / 3) * M + M := add_le_add hnorm_F (hM z)
        _ = (Real.exp (5 / 3) + 1) * M := by ring
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [bound]
    by_cases hz : z ∈ closedBall (0 : E₂) R'
    · rw [indicator_of_mem hz]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm_sub 2
    · rw [indicator_of_notMem hz]
      have hz_out : R' < ‖z‖ := by simpa [mem_closedBall_zero_iff] using hz
      have hzT : z ∉ tsupport (kpTriple g) := fun hmem ↦ by
        have hle := mem_closedBall_zero_iff.mp (hRsub hmem)
        have hR1 : R ≤ R' := le_mul_of_one_le_left hRpos.le (Real.one_le_exp (by norm_num))
        linarith
      have hDz_out : kpDilateEquiv t z ∉ tsupport (kpTriple g) := fun hmem ↦ by
        have hle := mem_closedBall_zero_iff.mp (hRsub hmem)
        have hinv : z = kpDilateEquiv (-t) (kpDilateEquiv t z) := by
          rw [← kpDilateEquiv_add, neg_add_cancel, kpDilateEquiv_zero]; rfl
        have hmax : max (Real.exp (2 / 3 * (-t))) (Real.exp (4 / 3 * (-t))) ≤
            Real.exp (4 / 3) :=
          max_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by linarith))
        have hzle : ‖z‖ ≤ R' := by
          calc ‖z‖ = ‖kpDilateEquiv (-t) (kpDilateEquiv t z)‖ := congrArg norm hinv
            _ ≤ max (Real.exp (2 / 3 * (-t))) (Real.exp (4 / 3 * (-t))) *
                  ‖kpDilateEquiv t z‖ := norm_kpDilateEquiv_le (-t) _
            _ ≤ Real.exp (4 / 3) * R := mul_le_mul hmax hle (norm_nonneg _) (Real.exp_pos _).le
        linarith
      simp [F, image_eq_zero_of_notMem_tsupport hzT, image_eq_zero_of_notMem_tsupport hDz_out]
  have hF_lim : ∀ᵐ z ∂(volume : Measure E₂),
      Tendsto (fun t : ℝ ↦ ‖F t z - kpTriple g z‖ ^ 2) (𝓝 0) (𝓝 0) :=
    .of_forall fun z ↦ by
      have hFt : Continuous (fun t : ℝ ↦ F t z) :=
        continuous_kpScaleFiber_apply.comp
          (continuous_id.prodMk (hcT.comp (continuous_kpDilateEquiv_apply z)))
      have h0 : F 0 z = kpTriple g z := PiLp.ext fun i ↦ by
        fin_cases i <;> simp [F, kpScaleFiber_apply]
      have hc0 : Continuous (fun t : ℝ ↦ ‖F t z - kpTriple g z‖ ^ 2) :=
        (hFt.sub continuous_const).norm.pow 2
      simpa [h0] using (hc0.continuousAt (x := 0)).tendsto
  have htend_int : Tendsto (fun t : ℝ ↦ ∫ z, ‖F t z - kpTriple g z‖ ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_dom
      hbound_int hF_lim
  have hnorm_eq : ∀ t : ℝ, ‖kpScale u t - u‖ ^ 2 = ∫ z, ‖F t z - kpTriple g z‖ ^ 2 := fun t ↦ by
    rw [← norm_toLp, toLp_sub, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (kpScale u t).toLp u.toLp, kpScaleLpCLM_coeFn t u.toLp,
      (qmp_kpDilateEquiv t).ae_eq_comp (ofCompactSupport_toLp_ae hg hc),
      ofCompactSupport_toLp_ae hg hc] with z hsub h1 h2 h3
    simp only [Function.comp_apply] at h2
    have hsc : ((kpScale u t).toLp : E₂ → F₃) z = F t z := by
      change (kpScaleLpCLM t u.toLp : E₂ → F₃) z = F t z; rw [h1, h2]
    rw [hsub, Pi.sub_apply, hsc, h3]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_int
  simp only [Function.comp_def, Real.sqrt_zero] at hsqrt
  simpa only [← hnorm_eq, Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma continuousAt_kpScale_right_zero (u : PlanarKPEnergy) :
    ContinuousAt (kpScale u) 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := max 1 (Real.exp (2 / 3))
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨g, hg, hc, hlt⟩ := exists_ofCompactSupport_norm_sub_lt u (by positivity : 0 < ε / (4 * M))
  let v := ofCompactSupport hg hc
  obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhds_nhds.mp
    (tendsto_kpScale_ofCompactSupport_zero hg hc) (ε / 2) (half_pos hε)
  refine ⟨min δ 1, lt_min hδpos one_pos, fun {t} ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  have ht_le : t ≤ 1 := (abs_lt.mp (ht.trans_le (min_le_right _ _))).2.le
  have hscale_err : ‖kpScale (u - v) t‖ ≤ M * ‖u - v‖ :=
    (norm_kpScale_le (u - v) t).trans (mul_le_mul_of_nonneg_right
      (max_le_max le_rfl (Real.exp_le_exp.mpr (by linarith))) (norm_nonneg _))
  have hv_err : ‖kpScale v t - v‖ < ε / 2 := by
    simpa [dist_eq_norm, kpScale_zero] using hδ (by
      simpa [Real.dist_eq] using ht.trans_le (min_le_left _ _))
  have huv_err : ‖v - u‖ < ε / (4 * M) := by simpa [norm_sub_rev] using hlt
  have h1 : M * ‖u - v‖ < ε / 4 := by
    calc M * ‖u - v‖ < M * (ε / (4 * M)) := mul_lt_mul_of_pos_left hlt hM0
      _ = ε / 4 := by field_simp [hM0.ne']
  have h2 : ‖v - u‖ < ε / 4 := by
    have hM1 : 1 ≤ M := le_max_left _ _
    calc ‖v - u‖ < ε / (4 * M) := huv_err
      _ ≤ ε / (4 * 1) := div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)
      _ = ε / 4 := by ring
  rw [dist_eq_norm, kpScale_zero]
  calc ‖kpScale u t - u‖
      = ‖kpScale (u - v) t + (kpScale v t - v) + (v - u)‖ := by
        congr 1; simp only [kpScale_sub_left]; abel
    _ ≤ ‖kpScale (u - v) t + (kpScale v t - v)‖ + ‖v - u‖ := norm_add_le _ _
    _ ≤ (‖kpScale (u - v) t‖ + ‖kpScale v t - v‖) + ‖v - u‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 4 + ε / 2 + ε / 4 := by linarith [hscale_err]
    _ = ε := by ring

/-- Continuity in `t` of `kpScale u t` for each fixed `u : PlanarKPEnergy`. -/
theorem continuous_kpScale_right (u : PlanarKPEnergy) : Continuous (kpScale u) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hfun : kpScale u = fun t ↦ kpScaleCLE t₀ (kpScale u (t - t₀)) := by
    funext t
    exact toLp_injective (by
      change (kpScale u t).toLp = (kpScale (kpScale u (t - t₀)) t₀).toLp
      rw [kpScale_kpScale, sub_add_cancel])
  rw [hfun]
  have h0 : ContinuousAt (fun t ↦ kpScale u (t - t₀)) t₀ :=
    (continuousAt_kpScale_right_zero u).comp_of_eq
      (continuous_id.sub continuous_const).continuousAt (sub_self t₀)
  exact (kpScaleCLE t₀).continuous.continuousAt.comp h0

/-- Joint continuity of `(u, t) ↦ kpScale u t` on `PlanarKPEnergy × ℝ`. -/
theorem continuous_kpScale :
    Continuous (fun p : PlanarKPEnergy × ℝ ↦ kpScale p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u₀, t₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := max 1 (Real.exp (2 / 3 * (t₀ + 1)))
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp
    (continuous_kpScale_right u₀).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min (min δ 1) (ε / (2 * M)), lt_min (lt_min hδpos one_pos) (by positivity), ?_⟩
  rintro ⟨u, t⟩ hp
  have hu : dist u u₀ < ε / (2 * M) := (le_max_left _ _ |>.trans_lt hp).trans_le (min_le_right _ _)
  have ht : dist t t₀ < min δ 1 := (le_max_right _ _ |>.trans_lt hp).trans_le (min_le_left _ _)
  have ht1 : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht.trans_le (min_le_right _ _)
  have ht_le : t ≤ t₀ + 1 := by linarith [(abs_lt.mp ht1).2]
  have h1 : ‖kpScale (u - u₀) t‖ ≤ M * ‖u - u₀‖ :=
    (norm_kpScale_le (u - u₀) t).trans (mul_le_mul_of_nonneg_right
      (max_le_max le_rfl (Real.exp_le_exp.mpr (by linarith))) (norm_nonneg _))
  have h2 : M * ‖u - u₀‖ < ε / 2 := by
    rw [dist_eq_norm] at hu
    calc M * ‖u - u₀‖ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hu hM0
      _ = ε / 2 := by field_simp [hM0.ne']
  have h3 : ‖kpScale u₀ t - kpScale u₀ t₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using hδ (ht.trans_le (min_le_left _ _))
  rw [dist_eq_norm]
  calc ‖kpScale u t - kpScale u₀ t₀‖
      = ‖kpScale (u - u₀) t + (kpScale u₀ t - kpScale u₀ t₀)‖ := by
        congr 1; simp only [kpScale_sub_left]; abel
    _ ≤ ‖kpScale (u - u₀) t‖ + ‖kpScale u₀ t - kpScale u₀ t₀‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith [h1]
    _ = ε := by ring

/-- As `t → -∞`, `homoNormSq (kpScale u t) → 0`. -/
theorem tendsto_homoNormSq_kpScale_atBot (u : PlanarKPEnergy) :
    Tendsto (fun t : ℝ ↦ homoNormSq (kpScale u t)) atBot (𝓝 0) := by
  simp_rw [homoNormSq_kpScale]
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (4 / 3 * t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num))
  simpa using hexp.mul tendsto_const_nhds

end ScalingAPI

/-! ### Section 5: Homogeneous $L^6$ Sobolev Inequality -/

section HomogeneousL6

/-- Identity relating `∫ z, |u.val z| ^ (6 : ℝ)` and `‖lpSixCLM u‖ ^ 6`. -/
theorem integral_abs_rpow_six_eq_norm_lpSixCLM (u : PlanarKPEnergy) :
    ∫ z, |u.val z| ^ (6 : ℝ) = ‖lpSixCLM u‖ ^ 6 := by
  have hint : Integrable (fun z ↦ |u.val z| ^ (6 : ℝ)) (volume : Measure E₂) :=
    ((exists_integral_abs_rpow_le_of_two_le_le_six (q := 6) (by norm_num) le_rfl).choose_spec.2
      u).1
  have h6_ne0 : ENNReal.ofReal (6 : ℝ) ≠ 0 := by norm_num
  have h6_top : ENNReal.ofReal (6 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have heq_ofReal : ENNReal.ofReal (∫ z, |u.val z| ^ (6 : ℝ)) =
      ENNReal.ofReal (‖lpSixCLM u‖ ^ (6 : ℝ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)]
    have hlin : (∫⁻ z, ENNReal.ofReal (|u.val z| ^ (6 : ℝ))) =
        (eLpNorm (u.val : E₂ → ℝ) (ENNReal.ofReal 6) volume) ^ (6 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h6_ne0 h6_top (Lp.aestronglyMeasurable u.val),
        ENNReal.toReal_ofReal (by norm_num), ← ENNReal.rpow_mul,
        one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
      refine lintegral_congr fun z ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    rw [hlin, ← eLpNorm_congr_ae (coeFn_lpSixCLM_ae u),
      ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (lpSixCLM u)), ← Lp.norm_def,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  have hcast : ‖lpSixCLM u‖ ^ (6 : ℝ) = ‖lpSixCLM u‖ ^ (6 : ℕ) := by norm_cast
  rw [← hcast]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ by positivity)
    (by positivity)).mp heq_ofReal

/-- Homogeneous $L^6(\mathbb{R}^2)$ Sobolev inequality on `PlanarKPEnergy`:
there exists `S > 0` such that `‖lpSixCLM u‖ ≤ S * Real.sqrt (homoNormSq u)` for all `u`. -/
theorem exists_norm_lpSix_le_homoNorm :
    ∃ S > 0, ∀ u : PlanarKPEnergy, ‖lpSixCLM u‖ ≤ S * Real.sqrt (homoNormSq u) := by
  obtain ⟨S, hSpos, hbd⟩ := exists_norm_lpSix_le
  refine ⟨S, hSpos, fun u ↦ ?_⟩
  have h6 : (ENNReal.ofReal 6 : ℝ≥0∞) = 6 := ENNReal.ofReal_ofNat (n := 6)
  have hscale_norm : ∀ t : ℝ, ‖lpSixCLM (kpScale u t)‖ = Real.exp (2 / 3 * t) * ‖lpSixCLM u‖ :=
    fun t ↦ by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_lpSixCLM_ae (kpScale u t)),
        eLpNorm_congr_ae (coeFn_lpSixCLM_ae u), h6, eLpNorm_kpScale_val u t 6,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofNat]
      congr 2; ring
  have hbound_t : ∀ t : ℝ,
      ‖lpSixCLM u‖ ≤ S * Real.sqrt (Real.exp (-(4 / 3 * t)) * ‖u.val‖ ^ 2 + homoNormSq u) :=
    fun t ↦ by
      have ht := hbd (kpScale u t)
      rw [← h6, ← eLpNorm_congr_ae (coeFn_lpSixCLM_ae (kpScale u t)),
        ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (lpSixCLM (kpScale u t))), ← Lp.norm_def] at ht
      have hle : ‖lpSixCLM (kpScale u t)‖ ≤ S * ‖kpScale u t‖ :=
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hSpos.le (norm_nonneg _))).mp ht
      rw [hscale_norm t] at hle
      have hdiv : ‖lpSixCLM u‖ ≤ S * (‖kpScale u t‖ / Real.exp (2 / 3 * t)) := by
        rw [← mul_div_assoc, le_div_iff₀ (Real.exp_pos (2 / 3 * t))]; linarith
      refine hdiv.trans_eq ?_
      congr 1
      have hsqrt_pos : Real.exp (2 / 3 * t) = Real.sqrt (Real.exp (4 / 3 * t)) :=
        ((Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le).mpr (by
          rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring)).symm
      rw [← Real.sqrt_sq (norm_nonneg (kpScale u t)), hsqrt_pos,
        ← Real.sqrt_div (sq_nonneg _), norm_sq_kpScale, add_div,
        mul_div_cancel_left₀ _ (Real.exp_pos _).ne', div_eq_mul_inv, ← Real.exp_neg,
        mul_comm (‖u.val‖ ^ 2)]
  have htend : Tendsto (fun t : ℝ ↦
        S * Real.sqrt (Real.exp (-(4 / 3 * t)) * ‖u.val‖ ^ 2 + homoNormSq u))
      atTop (𝓝 (S * Real.sqrt (homoNormSq u))) := by
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-(4 / 3 * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (by norm_num)))
    have hrad : Tendsto (fun t : ℝ ↦ Real.exp (-(4 / 3 * t)) * ‖u.val‖ ^ 2 + homoNormSq u)
        atTop (𝓝 (0 * ‖u.val‖ ^ 2 + homoNormSq u)) :=
      (hexp0.mul tendsto_const_nhds).add tendsto_const_nhds
    simpa only [Function.comp_def, zero_mul, zero_add] using
      tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hrad)
  exact ge_of_tendsto htend (.of_forall hbound_t)

/-- Homogeneous $L^6$ integral bound: `∫ z, |u.val z| ^ (6 : ℝ) ≤ S ^ 6 * (homoNormSq u) ^ 3`.
-/
theorem integral_abs_rpow_six_le {S : ℝ}
    (hS : ∀ u : PlanarKPEnergy, ‖lpSixCLM u‖ ≤ S * Real.sqrt (homoNormSq u))
    (u : PlanarKPEnergy) :
    ∫ z, |u.val z| ^ (6 : ℝ) ≤ S ^ 6 * (homoNormSq u) ^ 3 := by
  rw [integral_abs_rpow_six_eq_norm_lpSixCLM]
  calc ‖lpSixCLM u‖ ^ 6 ≤ (S * Real.sqrt (homoNormSq u)) ^ 6 :=
        pow_le_pow_left₀ (norm_nonneg _) (hS u) 6
    _ = S ^ 6 * (Real.sqrt (homoNormSq u)) ^ (2 * 3) := by rw [mul_pow]
    _ = S ^ 6 * (homoNormSq u) ^ 3 := by
        rw [pow_mul, Real.sq_sqrt (homoNormSq_nonneg u)]

/-- Existential form of the homogeneous $L^6$ integral bound. -/
theorem exists_integral_abs_rpow_six_le_homoNorm :
    ∃ C > 0, ∀ u : PlanarKPEnergy, ∫ z, |u.val z| ^ (6 : ℝ) ≤ C * (homoNormSq u) ^ 3 := by
  obtain ⟨S, hS0, hS⟩ := exists_norm_lpSix_le_homoNorm
  exact ⟨S ^ 6, pow_pos hS0 6, integral_abs_rpow_six_le hS⟩

/-- Strict positivity of `homoNormSq u` for nonzero `u : PlanarKPEnergy`. -/
theorem homoNormSq_pos_of_ne_zero {u : PlanarKPEnergy} (hu : u ≠ 0) : 0 < homoNormSq u := by
  refine lt_of_le_of_ne (homoNormSq_nonneg u) fun h0 ↦ ?_
  obtain ⟨S, _, hS⟩ := exists_norm_lpSix_le_homoNorm
  have hle := hS u
  rw [← h0, Real.sqrt_zero, mul_zero] at hle
  have hl6 : lpSixCLM u = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  exact hu (lpSixCLM_injective (hl6.trans (map_zero lpSixCLM).symm))

/-- `homoNormSq u = 0` if and only if `u = 0`. -/
@[simp] theorem homoNormSq_eq_zero_iff (u : PlanarKPEnergy) : homoNormSq u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ by_contra fun hu ↦ (homoNormSq_pos_of_ne_zero hu).ne' h, ?_⟩
  rintro rfl; exact homoNormSq_zero

/-- As `t → +∞`, `homoNormSq (kpScale u t) → +∞` for any nonzero `u : PlanarKPEnergy`. -/
theorem tendsto_homoNormSq_kpScale_atTop {u : PlanarKPEnergy} (hu : u ≠ 0) :
    Tendsto (fun t : ℝ ↦ homoNormSq (kpScale u t)) atTop atTop := by
  simp_rw [homoNormSq_kpScale]
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (4 / 3 * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  exact hexp.atTop_mul_const (homoNormSq_pos_of_ne_zero hu)

end HomogeneousL6

/-! ### Section 6: KP-II Gagliardo--Nirenberg Inequality -/

section GagliardoNirenberg

/-- **KP-II Gagliardo--Nirenberg inequality**: for any `S > 0` satisfying the homogeneous $L^6$
Sobolev inequality `‖lpSixCLM u‖ ≤ S * √(homoNormSq u)` and any exponent `q ∈ [2, 6]`, setting
`β = 3 / 2 - 3 / q` and `C_q = S ^ (q * β) > 0`, every `u : PlanarKPEnergy` satisfies
`∫ z, |u.val z| ^ q ≤ C_q * ‖u.val‖ ^ ((1 - β) * q) * (homoNormSq u) ^ (q * β / 2)`. -/
theorem kp_gagliardo_nirenberg {S : ℝ} (hS0 : 0 < S)
    (hS : ∀ u : PlanarKPEnergy, ‖lpSixCLM u‖ ≤ S * Real.sqrt (homoNormSq u))
    {q : ℝ} (hq : q ∈ Set.Icc (2 : ℝ) 6) :
    let β : ℝ := 3 / 2 - 3 / q
    let Cq : ℝ := S ^ (q * β)
    0 < Cq ∧ ∀ u : PlanarKPEnergy,
      ∫ z, |u.val z| ^ q ≤ Cq * ‖u.val‖ ^ ((1 - β) * q) * (homoNormSq u) ^ (q * β / 2) := by
  intro β Cq
  have hCq : 0 < Cq := Real.rpow_pos_of_pos hS0 _
  refine ⟨hCq, fun u ↦ ?_⟩
  rcases hq.1.eq_or_lt with rfl | hq2
  · have hβ0 : β = 0 := by dsimp [β]; norm_num
    have hCq1 : Cq = 1 := by dsimp [Cq]; rw [hβ0, mul_zero, Real.rpow_zero]
    rw [hβ0, sub_zero, one_mul, mul_zero, zero_div, Real.rpow_zero, mul_one, hCq1, one_mul]
    have h2 : (fun z : E₂ ↦ |u.val z| ^ (2 : ℝ)) = fun z ↦ ‖u.val z‖ ^ 2 := funext fun z ↦ by
      rw [Real.norm_eq_abs, Real.rpow_two]
    have hr2 : ‖u.val‖ ^ (2 : ℝ) = ‖u.val‖ ^ (2 : ℕ) := by norm_cast
    rw [h2, Lp.integral_norm_sq_eq_norm_sq u.val, hr2]
  rcases hq.2.eq_or_lt with rfl | hq6
  · have hβ1 : β = 1 := by dsimp [β]; norm_num
    have hCq6 : Cq = S ^ 6 := by dsimp [Cq]; rw [hβ1, mul_one]; norm_cast
    rw [hβ1, sub_self, zero_mul, Real.rpow_zero, mul_one, mul_one, hCq6,
      show (6 : ℝ) / 2 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    exact integral_abs_rpow_six_le hS u
  have hq0 : 0 < q := by linarith
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := by simp [hq0]
  have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hβ_mem : β ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [β]
    constructor
    · rw [sub_nonneg, div_le_div_iff₀ hq0 two_pos]; linarith
    · have hle : 1 / 2 ≤ 3 / q := by rw [div_le_div_iff₀ two_pos hq0]; linarith
      linarith
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ_mem.2
  have hp : (ENNReal.ofReal q)⁻¹ =
      ENNReal.ofReal (1 - β) * (2 : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal β * (ENNReal.ofReal 6)⁻¹ := by
    have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat (n := 2)).symm
    rw [h2eq, ← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos two_pos,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 6),
      ← ENNReal.ofReal_mul h1β, ← ENNReal.ofReal_mul hβ_mem.1,
      ← ENNReal.ofReal_add (mul_nonneg h1β (by norm_num)) (mul_nonneg hβ_mem.1 (by norm_num))]
    congr 1; dsimp [β]; field_simp [hq0.ne']; ring
  have hinterp := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (f := (u.val : E₂ → ℝ))
    (μ := (volume : Measure E₂)) hβ_mem hp
  have hint_q : Integrable (fun z ↦ |u.val z| ^ q) (volume : Measure E₂) := by
    have h := (integrable_norm_rpow_iff (Lp.aestronglyMeasurable u.val) hq_ne0 hq_top).mpr
      (memLp_val_of_two_le_le_six hq.1 hq.2 u)
    simpa only [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs] using h
  have hlin : (∫⁻ z : E₂, ‖u.val z‖ₑ ^ q) = ENNReal.ofReal (∫ z, |u.val z| ^ q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_q (.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr fun z ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
  have hLHS : eLpNorm (u.val : E₂ → ℝ) (ENNReal.ofReal q) volume =
      ENNReal.ofReal ((∫ z, |u.val z| ^ q) ^ q⁻¹) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_top (Lp.aestronglyMeasurable u.val),
      ENNReal.toReal_ofReal hq0.le, hlin, one_div,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)]
  have h2eq : eLpNorm (u.val : E₂ → ℝ) 2 volume = ENNReal.ofReal ‖u.val‖ := by
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u.val), ← Lp.norm_def]
  have h6eq : eLpNorm (u.val : E₂ → ℝ) (ENNReal.ofReal 6) volume = ENNReal.ofReal ‖lpSixCLM u‖ := by
    rw [← eLpNorm_congr_ae (coeFn_lpSixCLM_ae u),
      ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (lpSixCLM u)), ← Lp.norm_def]
  rw [hLHS, h2eq, h6eq,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg u.val) h1β,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (lpSixCLM u)) hβ_mem.1,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg u.val) _)] at hinterp
  have hrhs_le : (∫ z, |u.val z| ^ q) ^ q⁻¹ ≤ ‖u.val‖ ^ (1 - β) * ‖lpSixCLM u‖ ^ β :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _))).mp hinterp
  have hint_pow : ∫ z, |u.val z| ^ q ≤ (‖u.val‖ ^ (1 - β) * ‖lpSixCLM u‖ ^ β) ^ q := by
    calc ∫ z, |u.val z| ^ q = ((∫ z, |u.val z| ^ q) ^ q⁻¹) ^ q := by
          rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), inv_mul_cancel₀ hq0.ne',
            Real.rpow_one]
      _ ≤ (‖u.val‖ ^ (1 - β) * ‖lpSixCLM u‖ ^ β) ^ q :=
          Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
            hrhs_le hq0.le
  rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _), mul_comm β q] at hint_pow
  have hS_pow : ‖lpSixCLM u‖ ^ (q * β) ≤ Cq * (homoNormSq u) ^ (q * β / 2) := by
    have hqβ0 : 0 ≤ q * β := mul_nonneg hq0.le hβ_mem.1
    calc ‖lpSixCLM u‖ ^ (q * β) ≤ (S * Real.sqrt (homoNormSq u)) ^ (q * β) :=
          Real.rpow_le_rpow (norm_nonneg _) (hS u) hqβ0
      _ = S ^ (q * β) * (Real.sqrt (homoNormSq u)) ^ (q * β) :=
          Real.mul_rpow hS0.le (Real.sqrt_nonneg _)
      _ = Cq * (homoNormSq u) ^ (q * β / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (homoNormSq_nonneg u)]; congr 2; ring
  calc ∫ z, |u.val z| ^ q ≤ ‖u.val‖ ^ ((1 - β) * q) * ‖lpSixCLM u‖ ^ (q * β) := hint_pow
    _ ≤ ‖u.val‖ ^ ((1 - β) * q) * (Cq * (homoNormSq u) ^ (q * β / 2)) :=
        mul_le_mul_of_nonneg_left hS_pow (Real.rpow_nonneg (norm_nonneg _) _)
    _ = Cq * ‖u.val‖ ^ ((1 - β) * q) * (homoNormSq u) ^ (q * β / 2) := by ring

/-- Existential form of the KP-II Gagliardo--Nirenberg inequality for `q ∈ [2, 6]`. -/
theorem exists_kp_gagliardo_nirenberg {q : ℝ} (hq : q ∈ Set.Icc (2 : ℝ) 6) :
    let β : ℝ := 3 / 2 - 3 / q
    ∃ C > 0, ∀ u : PlanarKPEnergy,
      ∫ z, |u.val z| ^ q ≤ C * ‖u.val‖ ^ ((1 - β) * q) * (homoNormSq u) ^ (q * β / 2) := by
  obtain ⟨S, hS0, hS⟩ := exists_norm_lpSix_le_homoNorm
  exact ⟨S ^ (q * (3 / 2 - 3 / q)), (kp_gagliardo_nirenberg hS0 hS hq).1,
    (kp_gagliardo_nirenberg hS0 hS hq).2⟩

/-- Positive non-vacuity witness for the KP-II Gagliardo--Nirenberg inequality: there exists
`u : PlanarKPEnergy` with strictly positive `‖u.val‖`, `homoNormSq u`, and `∫ z, |u.val z| ^ q`
for every `q ∈ [2, 6]`. -/
theorem kp_gagliardo_nirenberg_witness :
    ∃ u : PlanarKPEnergy, 0 < ‖u.val‖ ∧ 0 < homoNormSq u ∧
      ∀ q ∈ Set.Icc (2 : ℝ) 6, 0 < ∫ z, |u.val z| ^ q := by
  obtain ⟨u, hu, hval_pos, _⟩ := exists_nonzero_ofCompactSupport
  exact ⟨u, hval_pos, homoNormSq_pos_of_ne_zero hu,
    fun q hq ↦ integral_abs_rpow_val_pos hu hq.1 hq.2⟩

end GagliardoNirenberg

end PlanarKP
