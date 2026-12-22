module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.MaximalDuality.PositiveOperator
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Weak (Riesz--Pettis) Hilbert-Space Integrals and Positive Operator Invertibility

This file provides the weak (Riesz--Pettis) Hilbert-space integral and the positive self-adjoint
operator norm bound and Loewner two-sided invertibility lemmas over any `RCLike` scalar field
`𝕜 ∈ {ℝ, ℂ}`, without separability or finite-dimensionality assumptions:

1. **Weakly integrable maps and weak integral (`InnerProductSpace`)**:
   A map `g : Ω → H` is *weakly integrable with bound `C`*
   (`InnerProductSpace.WeaklyIntegrableWithBound`) if `0 ≤ C`, every scalar pairing
   `ω ↦ ⟪g ω, h⟫_𝕜` is `μ`-integrable, and `‖∫ ω, ⟪g ω, h⟫_𝕜 ∂μ‖ ≤ C * ‖h‖` for all `h : H`.
   When `H` is complete and `g` is weakly integrable (`InnerProductSpace.WeaklyIntegrable`), the
   Fréchet--Riesz equivalence `InnerProductSpace.toDual 𝕜 H` produces the unique weak integral
   `InnerProductSpace.weakIntegral 𝕜 μ g : H` satisfying
   `⟪weakIntegral 𝕜 μ g, h⟫_𝕜 = ∫ ω, ⟪g ω, h⟫_𝕜 ∂μ` for all `h : H` (and `0` outside weak
   integrability). We prove uniqueness, the norm bound `‖weakIntegral 𝕜 μ g‖ ≤ C`, linearity,
   commutation with bounded linear maps (`ContinuousLinearMap.map_weakIntegral`), almost-everywhere
   invariance, and agreement with the Bochner integral on Bochner-integrable maps.
2. **Positive self-adjoint norm bound and Loewner two-sided invertibility**:
   Using positive-form Cauchy--Schwarz (`ContinuousLinearMap.IsPositive.norm_inner_sq_le`), we
   prove the quadratic-form norm bound `‖T‖ ≤ M` from `0 ≤ RCLike.re ⟪T x, x⟫_𝕜 ≤ M * ‖x‖ ^ 2`.
   For self-adjoint `S` with two-sided bounds `0 < A ≤ B` (`A ‖x‖² ≤ re ⟪S x, x⟫ ≤ B ‖x‖²` or
   Loewner `A • 1 ≤ S ≤ B • 1`), a Neumann-series contraction `1 - (B⁻¹ : 𝕜) • S` yields
   `IsUnit S`, self-adjointness and positivity of `Ring.inverse S`, `‖Ring.inverse S‖ ≤ A⁻¹`, and
   the two-sided bounds `B⁻¹ ≤ Ring.inverse S ≤ A⁻¹`.
3. **Non-vacuity and sharpness witnesses**:
   Explicit witnesses on `(Fin 2, Measure.count)`, `(ℕ, Measure.count)`, and
   `EuclideanSpace ℝ (Fin 2)` verify exact weak integrals, strict sharpness over `L¹` norm bounds,
   non-integrability default behavior, non-scalar two-sided Loewner invertibility on `diag(1, 4)`,
   and failure of invertibility at `A = 0` on `diag(0, 1)`.

## Main declarations

* `InnerProductSpace.WeaklyIntegrableWithBound`,
  `InnerProductSpace.weaklyIntegrableWithBound_def`,
  `InnerProductSpace.weaklyIntegrableWithBound_iff`,
  `InnerProductSpace.WeaklyIntegrableWithBound.nonneg`,
  `InnerProductSpace.WeaklyIntegrableWithBound.integrable`,
  `InnerProductSpace.WeaklyIntegrableWithBound.norm_integral_le`,
  `InnerProductSpace.WeaklyIntegrableWithBound.mono`,
  `InnerProductSpace.WeaklyIntegrableWithBound.weaklyIntegrable`.
* `InnerProductSpace.WeaklyIntegrable`, `InnerProductSpace.weaklyIntegrable_def`,
  `InnerProductSpace.weaklyIntegrable_iff`, `InnerProductSpace.WeaklyIntegrable.exists_bound`,
  `InnerProductSpace.WeaklyIntegrable.integrable`,
  `InnerProductSpace.WeaklyIntegrable.of_weakIntegral_ne_zero`.
* `InnerProductSpace.weakIntegral`,
  `InnerProductSpace.weakIntegral_of_not_weaklyIntegrable`,
  `InnerProductSpace.inner_weakIntegral_right`,
  `InnerProductSpace.inner_weakIntegral_left`,
  `InnerProductSpace.eq_weakIntegral_of_forall_inner_eq`,
  `InnerProductSpace.eq_weakIntegral_iff`,
  `InnerProductSpace.norm_weakIntegral_le`,
  `InnerProductSpace.weakIntegral_zero`, `InnerProductSpace.weakIntegral_neg`,
  `InnerProductSpace.weakIntegral_smul`, `InnerProductSpace.weakIntegral_add`,
  `InnerProductSpace.weakIntegral_sub`, `InnerProductSpace.weakIntegral_smul_add_smul`,
  `ContinuousLinearMap.weaklyIntegrableWithBound_comp`,
  `ContinuousLinearMap.weaklyIntegrable_comp`,
  `ContinuousLinearMap.map_weakIntegral`,
  `InnerProductSpace.weakIntegral_congr_ae`,
  `InnerProductSpace.weaklyIntegrableWithBound_of_integrable`,
  `InnerProductSpace.weaklyIntegrable_of_integrable`,
  `InnerProductSpace.weakIntegral_eq_integral`.
* `ContinuousLinearMap.opNorm_le_of_isPositive_of_re_inner_le`,
  `IsSelfAdjoint.opNorm_le_of_nonneg_re_inner_le`,
  `ContinuousLinearMap.opNorm_le_of_nonneg_of_le_ofReal_smul_one`,
  `ContinuousLinearMap.opNorm_le_of_nonneg_of_le_smul_one`.
* `ContinuousLinearMap.ofReal_smul_one_le_iff_re_inner`,
  `ContinuousLinearMap.le_ofReal_smul_one_iff_re_inner`,
  `ContinuousLinearMap.smul_one_le_iff_re_inner`,
  `ContinuousLinearMap.le_smul_one_iff_re_inner`,
  `ContinuousLinearMap.isUnit_of_re_inner_bounds`,
  `ContinuousLinearMap.ringInverse_eq_smul_tsum_pow_of_re_inner_bounds`,
  `ContinuousLinearMap.isSelfAdjoint_ringInverse`,
  `ContinuousLinearMap.isPositive_ringInverse_of_re_inner_bounds`,
  `ContinuousLinearMap.ringInverse_nonneg_of_re_inner_bounds`,
  `ContinuousLinearMap.opNorm_ringInverse_le_of_re_inner_bounds`,
  `ContinuousLinearMap.ringInverse_re_inner_bounds_of_re_inner_bounds`,
  `ContinuousLinearMap.isUnit_of_ofReal_smul_one_le_of_le_ofReal_smul_one`,
  `ContinuousLinearMap.ofReal_smul_one_le_ringInverse`,
  `ContinuousLinearMap.ringInverse_le_ofReal_smul_one`,
  `ContinuousLinearMap.isUnit_of_smul_one_le_and_le_smul_one`,
  `ContinuousLinearMap.inv_smul_one_le_ringInverse`,
  `ContinuousLinearMap.ringInverse_le_inv_smul_one`,
  `ContinuousLinearMap.opNorm_ringInverse_le_of_smul_one_bounds`.
* `InnerProductSpace.witness_weakIntegral_finTwo`,
  `InnerProductSpace.witness_not_weaklyIntegrable_const_real`,
  `ContinuousLinearMap.witness_posForm_invertible_finTwo`,
  `ContinuousLinearMap.witness_posForm_degenerate_finTwo`.

## References

* Fakhr-dine Nhari, Mohamed Rossafi, *Continuous relay fusion frame in Hilbert spaces*,
  arXiv:2212.14708 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace InnerProductSpace

/-! ### Weakly Integrable Maps and the Weak (Riesz--Pettis) Integral -/

section WeakIntegrable

variable (𝕜 : Type*) {Ω H : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A map `g : Ω → H` is **weakly integrable with bound `C`** with respect to `μ` over `𝕜`
if `0 ≤ C`, every scalar pairing `ω ↦ ⟪g ω, h⟫_𝕜` is `μ`-integrable, and
`‖∫ ω, ⟪g ω, h⟫_𝕜 ∂μ‖ ≤ C * ‖h‖` for all `h : H`. -/
@[expose]
def WeaklyIntegrableWithBound (μ : Measure Ω) (g : Ω → H) (C : ℝ) : Prop :=
  0 ≤ C ∧ (∀ h : H, Integrable (fun ω ↦ ⟪g ω, h⟫_𝕜) μ) ∧
    ∀ h : H, ‖∫ ω, ⟪g ω, h⟫_𝕜 ∂μ‖ ≤ C * ‖h‖

/-- Definitional unfolding of `WeaklyIntegrableWithBound`. -/
theorem weaklyIntegrableWithBound_def {μ : Measure Ω} {g : Ω → H} {C : ℝ} :
    WeaklyIntegrableWithBound 𝕜 μ g C ↔
      0 ≤ C ∧ (∀ h : H, Integrable (fun ω ↦ ⟪g ω, h⟫_𝕜) μ) ∧
        ∀ h : H, ‖∫ ω, ⟪g ω, h⟫_𝕜 ∂μ‖ ≤ C * ‖h‖ :=
  Iff.rfl

/-- Characterization of `WeaklyIntegrableWithBound`. -/
theorem weaklyIntegrableWithBound_iff {μ : Measure Ω} {g : Ω → H} {C : ℝ} :
    WeaklyIntegrableWithBound 𝕜 μ g C ↔
      0 ≤ C ∧ (∀ h : H, Integrable (fun ω ↦ ⟪g ω, h⟫_𝕜) μ) ∧
        ∀ h : H, ‖∫ ω, ⟪g ω, h⟫_𝕜 ∂μ‖ ≤ C * ‖h‖ :=
  Iff.rfl

/-- A map `g : Ω → H` is **weakly integrable** (Riesz--Pettis integrable) with respect to `μ`
over `𝕜` if it is weakly integrable with some bound `C ≥ 0`. -/
@[expose]
def WeaklyIntegrable (μ : Measure Ω) (g : Ω → H) : Prop :=
  ∃ C : ℝ, WeaklyIntegrableWithBound 𝕜 μ g C

/-- Definitional unfolding of `WeaklyIntegrable`. -/
theorem weaklyIntegrable_def {μ : Measure Ω} {g : Ω → H} :
    WeaklyIntegrable 𝕜 μ g ↔ ∃ C : ℝ, WeaklyIntegrableWithBound 𝕜 μ g C :=
  Iff.rfl

/-- Characterization of `WeaklyIntegrable`. -/
theorem weaklyIntegrable_iff {μ : Measure Ω} {g : Ω → H} :
    WeaklyIntegrable 𝕜 μ g ↔ ∃ C : ℝ, WeaklyIntegrableWithBound 𝕜 μ g C :=
  Iff.rfl

variable {𝕜}

/-- The bound constant of a weakly integrable map is nonnegative. -/
theorem WeaklyIntegrableWithBound.nonneg {μ : Measure Ω} {g : Ω → H} {C : ℝ}
    (hg : WeaklyIntegrableWithBound 𝕜 μ g C) : 0 ≤ C :=
  hg.1

/-- Each scalar pairing `ω ↦ ⟪g ω, h⟫_𝕜` of a weakly integrable map is `μ`-integrable. -/
theorem WeaklyIntegrableWithBound.integrable {μ : Measure Ω} {g : Ω → H} {C : ℝ}
    (hg : WeaklyIntegrableWithBound 𝕜 μ g C) (h : H) :
    Integrable (fun ω ↦ ⟪g ω, h⟫_𝕜) μ :=
  hg.2.1 h

/-- The integral of each scalar pairing `ω ↦ ⟪g ω, h⟫_𝕜` is bounded by `C * ‖h‖`. -/
theorem WeaklyIntegrableWithBound.norm_integral_le {μ : Measure Ω} {g : Ω → H} {C : ℝ}
    (hg : WeaklyIntegrableWithBound 𝕜 μ g C) (h : H) :
    ‖∫ ω, ⟪g ω, h⟫_𝕜 ∂μ‖ ≤ C * ‖h‖ :=
  hg.2.2 h

/-- Monotonicity of weak integrability bounds in `C`. -/
theorem WeaklyIntegrableWithBound.mono {μ : Measure Ω} {g : Ω → H} {C C' : ℝ}
    (hg : WeaklyIntegrableWithBound 𝕜 μ g C) (hCC' : C ≤ C') :
    WeaklyIntegrableWithBound 𝕜 μ g C' :=
  ⟨hg.nonneg.trans hCC', hg.integrable, fun h ↦
    (hg.norm_integral_le h).trans (mul_le_mul_of_nonneg_right hCC' (norm_nonneg h))⟩

/-- A map weakly integrable with an explicit bound is weakly integrable. -/
theorem WeaklyIntegrableWithBound.weaklyIntegrable {μ : Measure Ω} {g : Ω → H} {C : ℝ}
    (hg : WeaklyIntegrableWithBound 𝕜 μ g C) : WeaklyIntegrable 𝕜 μ g :=
  ⟨C, hg⟩

/-- Extract an explicit bound from `WeaklyIntegrable`. -/
theorem WeaklyIntegrable.exists_bound {μ : Measure Ω} {g : Ω → H}
    (hg : WeaklyIntegrable 𝕜 μ g) : ∃ C : ℝ, WeaklyIntegrableWithBound 𝕜 μ g C :=
  hg

/-- Every scalar pairing `ω ↦ ⟪g ω, h⟫_𝕜` of a weakly integrable map is `μ`-integrable. -/
theorem WeaklyIntegrable.integrable {μ : Measure Ω} {g : Ω → H}
    (hg : WeaklyIntegrable 𝕜 μ g) (h : H) : Integrable (fun ω ↦ ⟪g ω, h⟫_𝕜) μ :=
  let ⟨_, hC⟩ := hg
  hC.integrable h

end WeakIntegrable

section WeakIntegralDef

variable (𝕜 : Type*) {Ω H : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The **weak (Riesz--Pettis) Hilbert-space integral** of `g : Ω → H` with respect to `μ` over
`𝕜`, constructed via the Fréchet--Riesz representation `InnerProductSpace.toDual 𝕜 H` when `g` is
weakly integrable, and defaulting to `0` otherwise. -/
def weakIntegral (μ : Measure Ω) (g : Ω → H) : H := by
  classical
  exact if hg : WeaklyIntegrable 𝕜 μ g then
    (toDual 𝕜 H).symm
      (LinearMap.mkContinuous
        { toFun := fun h ↦ ∫ ω, ⟪g ω, h⟫_𝕜 ∂μ
          map_add' := fun x y ↦ by
            simp only [inner_add_right]
            exact integral_add (hg.integrable x) (hg.integrable y)
          map_smul' := fun c x ↦ by
            simp only [inner_smul_right, RingHom.id_apply, integral_const_mul, smul_eq_mul] }
        (Classical.choose hg)
        (fun h ↦ (Classical.choose_spec hg).norm_integral_le h))
  else 0

/-- Outside `WeaklyIntegrable`, `weakIntegral` takes the default value `0`. -/
theorem weakIntegral_of_not_weaklyIntegrable {μ : Measure Ω} {g : Ω → H}
    (hg : ¬ WeaklyIntegrable 𝕜 μ g) : weakIntegral 𝕜 μ g = 0 := by
  classical
  rw [weakIntegral]
  split_ifs
  rfl

/-- If `weakIntegral 𝕜 μ g ≠ 0`, then `g` is weakly integrable. -/
theorem WeaklyIntegrable.of_weakIntegral_ne_zero {μ : Measure Ω} {g : Ω → H}
    (h : weakIntegral 𝕜 μ g ≠ 0) : WeaklyIntegrable 𝕜 μ g :=
  Not.imp_symm (weakIntegral_of_not_weaklyIntegrable 𝕜) h

/-- Defining Fréchet--Riesz identity for `weakIntegral`:
`⟪weakIntegral 𝕜 μ g, h⟫_𝕜 = ∫ ω, ⟪g ω, h⟫_𝕜 ∂μ` for every `h : H`. -/
theorem inner_weakIntegral_right {μ : Measure Ω} {g : Ω → H}
    (hg : WeaklyIntegrable 𝕜 μ g) (h : H) :
    ⟪weakIntegral 𝕜 μ g, h⟫_𝕜 = ∫ ω, ⟪g ω, h⟫_𝕜 ∂μ := by
  classical
  rw [weakIntegral]
  split_ifs
  rw [toDual_symm_apply]
  rfl

/-- Conjugate defining identity for `weakIntegral` in the second slot:
`⟪h, weakIntegral 𝕜 μ g⟫_𝕜 = ∫ ω, ⟪h, g ω⟫_𝕜 ∂μ` for every `h : H`. -/
theorem inner_weakIntegral_left {μ : Measure Ω} {g : Ω → H}
    (hg : WeaklyIntegrable 𝕜 μ g) (h : H) :
    ⟪h, weakIntegral 𝕜 μ g⟫_𝕜 = ∫ ω, ⟪h, g ω⟫_𝕜 ∂μ := by
  calc
    ⟪h, weakIntegral 𝕜 μ g⟫_𝕜
        = starRingEnd 𝕜 ⟪weakIntegral 𝕜 μ g, h⟫_𝕜 := (inner_conj_symm _ _).symm
    _ = starRingEnd 𝕜 (∫ ω, ⟪g ω, h⟫_𝕜 ∂μ) := by rw [inner_weakIntegral_right 𝕜 hg h]
    _ = ∫ ω, starRingEnd 𝕜 ⟪g ω, h⟫_𝕜 ∂μ := integral_conj.symm
    _ = ∫ ω, ⟪h, g ω⟫_𝕜 ∂μ := by simp_rw [inner_conj_symm]

/-- Uniqueness of the weak integral: any vector `v : H` representing `h ↦ ∫ ω, ⟪g ω, h⟫_𝕜 ∂μ`
equals `weakIntegral 𝕜 μ g`. -/
theorem eq_weakIntegral_of_forall_inner_eq {μ : Measure Ω} {g : Ω → H}
    (hg : WeaklyIntegrable 𝕜 μ g) {v : H}
    (hv : ∀ h : H, ⟪v, h⟫_𝕜 = ∫ ω, ⟪g ω, h⟫_𝕜 ∂μ) :
    v = weakIntegral 𝕜 μ g :=
  ext_inner_right 𝕜 fun h ↦ (hv h).trans (inner_weakIntegral_right 𝕜 hg h).symm

/-- Equivalence characterization of `v = weakIntegral 𝕜 μ g`. -/
theorem eq_weakIntegral_iff {μ : Measure Ω} {g : Ω → H}
    (hg : WeaklyIntegrable 𝕜 μ g) {v : H} :
    v = weakIntegral 𝕜 μ g ↔ ∀ h : H, ⟪v, h⟫_𝕜 = ∫ ω, ⟪g ω, h⟫_𝕜 ∂μ :=
  ⟨fun h0 h ↦ h0 ▸ inner_weakIntegral_right 𝕜 hg h,
    eq_weakIntegral_of_forall_inner_eq 𝕜 hg⟩

/-- Norm bound for the weak integral: `‖weakIntegral 𝕜 μ g‖ ≤ C`. -/
theorem norm_weakIntegral_le {μ : Measure Ω} {g : Ω → H} {C : ℝ}
    (hC : WeaklyIntegrableWithBound 𝕜 μ g C) :
    ‖weakIntegral 𝕜 μ g‖ ≤ C := by
  set w : H := weakIntegral 𝕜 μ g
  have hnorm_sq : ‖w‖ ^ 2 ≤ C * ‖w‖ := by
    calc
      ‖w‖ ^ 2 = ‖(‖w‖ : 𝕜) ^ 2‖ := by
        rw [norm_pow, RCLike.norm_ofReal, abs_norm]
      _ = ‖⟪w, w⟫_𝕜‖ := by rw [← inner_self_eq_norm_sq_to_K]
      _ = ‖∫ ω, ⟪g ω, w⟫_𝕜 ∂μ‖ := by rw [inner_weakIntegral_right 𝕜 hC.weaklyIntegrable w]
      _ ≤ C * ‖w‖ := hC.norm_integral_le w
  by_cases hw : ‖w‖ = 0
  · rw [hw]
    exact hC.nonneg
  · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    exact (mul_le_mul_iff_left₀ hwpos).mp (by simpa [sq] using hnorm_sq)

end WeakIntegralDef

/-! ### Linearity, Operator Commutation, Invariance, and Bochner Comparison -/

section WeakIntegralProps

variable (𝕜 : Type*) {Ω H H₁ H₂ : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- The zero map is weakly integrable with bound `0`. -/
theorem weaklyIntegrableWithBound_zero (μ : Measure Ω) :
    WeaklyIntegrableWithBound 𝕜 μ (fun _ : Ω ↦ (0 : H)) 0 := by
  refine ⟨le_rfl, fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [inner_zero_left]
    exact integrable_zero Ω 𝕜 μ
  · simp

/-- The zero map is weakly integrable. -/
theorem weaklyIntegrable_zero (μ : Measure Ω) :
    WeaklyIntegrable 𝕜 μ (fun _ : Ω ↦ (0 : H)) :=
  ⟨0, weaklyIntegrableWithBound_zero 𝕜 μ⟩

/-- The weak integral of the zero map is `0`. -/
@[simp]
theorem weakIntegral_zero [CompleteSpace H] (μ : Measure Ω) :
    weakIntegral 𝕜 μ (fun _ : Ω ↦ (0 : H)) = 0 := by
  refine (eq_weakIntegral_of_forall_inner_eq 𝕜 (weaklyIntegrable_zero 𝕜 μ) fun h ↦ ?_).symm
  simp

/-- The weak integral of `0 : Ω → H` is `0`. -/
theorem weakIntegral_zero' [CompleteSpace H] (μ : Measure Ω) :
    weakIntegral 𝕜 μ (0 : Ω → H) = 0 :=
  weakIntegral_zero 𝕜 μ

variable {𝕜}

/-- Negation preserves `WeaklyIntegrableWithBound` with the same bound `C`. -/
theorem WeaklyIntegrableWithBound.neg {μ : Measure Ω} {g : Ω → H} {C : ℝ}
    (hg : WeaklyIntegrableWithBound 𝕜 μ g C) :
    WeaklyIntegrableWithBound 𝕜 μ (fun ω ↦ -g ω) C := by
  refine ⟨hg.nonneg, fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [inner_neg_left]
    exact (hg.integrable h).neg
  · simp only [inner_neg_left, integral_neg, norm_neg]
    exact hg.norm_integral_le h

/-- `WeaklyIntegrableWithBound` is invariant under negation. -/
theorem weaklyIntegrableWithBound_neg_iff {μ : Measure Ω} {g : Ω → H} {C : ℝ} :
    WeaklyIntegrableWithBound 𝕜 μ (fun ω ↦ -g ω) C ↔
      WeaklyIntegrableWithBound 𝕜 μ g C :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, WeaklyIntegrableWithBound.neg⟩

/-- Negation preserves `WeaklyIntegrable`. -/
theorem WeaklyIntegrable.neg {μ : Measure Ω} {g : Ω → H}
    (hg : WeaklyIntegrable 𝕜 μ g) : WeaklyIntegrable 𝕜 μ (fun ω ↦ -g ω) :=
  let ⟨C, hC⟩ := hg
  ⟨C, hC.neg⟩

/-- `WeaklyIntegrable` is invariant under negation. -/
theorem weaklyIntegrable_neg_iff {μ : Measure Ω} {g : Ω → H} :
    WeaklyIntegrable 𝕜 μ (fun ω ↦ -g ω) ↔ WeaklyIntegrable 𝕜 μ g :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, WeaklyIntegrable.neg⟩

/-- The weak integral commutes with negation unconditionally. -/
@[simp]
theorem weakIntegral_neg [CompleteSpace H] (μ : Measure Ω) (g : Ω → H) :
    weakIntegral 𝕜 μ (fun ω ↦ -g ω) = -weakIntegral 𝕜 μ g := by
  by_cases hg : WeaklyIntegrable 𝕜 μ g
  · refine (eq_weakIntegral_of_forall_inner_eq 𝕜 hg.neg fun h ↦ ?_).symm
    simp only [inner_neg_left, integral_neg, inner_weakIntegral_right 𝕜 hg h]
  · have hng : ¬ WeaklyIntegrable 𝕜 μ (fun ω ↦ -g ω) := by rwa [weaklyIntegrable_neg_iff]
    rw [weakIntegral_of_not_weaklyIntegrable 𝕜 hng, weakIntegral_of_not_weaklyIntegrable 𝕜 hg,
      neg_zero]

/-- Scaling by `c : 𝕜` preserves `WeaklyIntegrableWithBound`, scaling the bound by `‖c‖`. -/
theorem WeaklyIntegrableWithBound.smul {μ : Measure Ω} {g : Ω → H} {C : ℝ}
    (hg : WeaklyIntegrableWithBound 𝕜 μ g C) (c : 𝕜) :
    WeaklyIntegrableWithBound 𝕜 μ (fun ω ↦ c • g ω) (‖c‖ * C) := by
  refine ⟨mul_nonneg (norm_nonneg c) hg.nonneg, fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [inner_smul_left] using (hg.integrable h).const_mul (starRingEnd 𝕜 c)
  · simp only [inner_smul_left, integral_const_mul, norm_mul, RCLike.norm_conj]
    calc
      ‖c‖ * ‖∫ ω, ⟪g ω, h⟫_𝕜 ∂μ‖ ≤ ‖c‖ * (C * ‖h‖) :=
        mul_le_mul_of_nonneg_left (hg.norm_integral_le h) (norm_nonneg c)
      _ = ‖c‖ * C * ‖h‖ := (mul_assoc _ _ _).symm

/-- Scaling by `c : 𝕜` preserves `WeaklyIntegrable`. -/
theorem WeaklyIntegrable.smul {μ : Measure Ω} {g : Ω → H}
    (hg : WeaklyIntegrable 𝕜 μ g) (c : 𝕜) :
    WeaklyIntegrable 𝕜 μ (fun ω ↦ c • g ω) :=
  let ⟨C, hC⟩ := hg
  ⟨‖c‖ * C, hC.smul c⟩

/-- Scaling by a nonzero scalar preserves `WeaklyIntegrable` in both directions. -/
theorem weaklyIntegrable_smul_iff {μ : Measure Ω} {g : Ω → H} {c : 𝕜} (hc : c ≠ 0) :
    WeaklyIntegrable 𝕜 μ (fun ω ↦ c • g ω) ↔ WeaklyIntegrable 𝕜 μ g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul c⟩
  have hinv := h.smul c⁻¹
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hinv

/-- The weak integral commutes with scalar multiplication unconditionally. -/
@[simp]
theorem weakIntegral_smul [CompleteSpace H] (μ : Measure Ω) (c : 𝕜) (g : Ω → H) :
    weakIntegral 𝕜 μ (fun ω ↦ c • g ω) = c • weakIntegral 𝕜 μ g := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hg : WeaklyIntegrable 𝕜 μ g
    · refine (eq_weakIntegral_of_forall_inner_eq 𝕜 (hg.smul c) fun h ↦ ?_).symm
      simp only [inner_smul_left, inner_weakIntegral_right 𝕜 hg h, integral_const_mul]
    · have hcg : ¬ WeaklyIntegrable 𝕜 μ (fun ω ↦ c • g ω) := by
        simpa only [weaklyIntegrable_smul_iff hc] using hg
      rw [weakIntegral_of_not_weaklyIntegrable 𝕜 hcg, weakIntegral_of_not_weaklyIntegrable 𝕜 hg,
        smul_zero]

/-- Addition preserves `WeaklyIntegrableWithBound`, adding the bounds. -/
theorem WeaklyIntegrableWithBound.add {μ : Measure Ω} {g₁ g₂ : Ω → H} {C₁ C₂ : ℝ}
    (hg₁ : WeaklyIntegrableWithBound 𝕜 μ g₁ C₁)
    (hg₂ : WeaklyIntegrableWithBound 𝕜 μ g₂ C₂) :
    WeaklyIntegrableWithBound 𝕜 μ (fun ω ↦ g₁ ω + g₂ ω) (C₁ + C₂) := by
  refine ⟨add_nonneg hg₁.nonneg hg₂.nonneg, fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [inner_add_left]
    exact (hg₁.integrable h).add (hg₂.integrable h)
  · simp only [inner_add_left]
    rw [integral_add (hg₁.integrable h) (hg₂.integrable h)]
    calc
      ‖∫ ω, ⟪g₁ ω, h⟫_𝕜 ∂μ + ∫ ω, ⟪g₂ ω, h⟫_𝕜 ∂μ‖
          ≤ ‖∫ ω, ⟪g₁ ω, h⟫_𝕜 ∂μ‖ + ‖∫ ω, ⟪g₂ ω, h⟫_𝕜 ∂μ‖ := norm_add_le _ _
      _ ≤ C₁ * ‖h‖ + C₂ * ‖h‖ := add_le_add (hg₁.norm_integral_le h) (hg₂.norm_integral_le h)
      _ = (C₁ + C₂) * ‖h‖ := (add_mul C₁ C₂ ‖h‖).symm

/-- Addition preserves `WeaklyIntegrable`. -/
theorem WeaklyIntegrable.add {μ : Measure Ω} {g₁ g₂ : Ω → H}
    (hg₁ : WeaklyIntegrable 𝕜 μ g₁) (hg₂ : WeaklyIntegrable 𝕜 μ g₂) :
    WeaklyIntegrable 𝕜 μ (fun ω ↦ g₁ ω + g₂ ω) :=
  let ⟨C₁, hC₁⟩ := hg₁
  let ⟨C₂, hC₂⟩ := hg₂
  ⟨C₁ + C₂, hC₁.add hC₂⟩

/-- Additivity of the weak integral. -/
theorem weakIntegral_add [CompleteSpace H] {μ : Measure Ω} {g₁ g₂ : Ω → H}
    (hg₁ : WeaklyIntegrable 𝕜 μ g₁) (hg₂ : WeaklyIntegrable 𝕜 μ g₂) :
    weakIntegral 𝕜 μ (fun ω ↦ g₁ ω + g₂ ω) =
      weakIntegral 𝕜 μ g₁ + weakIntegral 𝕜 μ g₂ := by
  refine (eq_weakIntegral_of_forall_inner_eq 𝕜 (hg₁.add hg₂) fun h ↦ ?_).symm
  simp only [inner_add_left, inner_weakIntegral_right 𝕜 hg₁ h,
    inner_weakIntegral_right 𝕜 hg₂ h, integral_add (hg₁.integrable h) (hg₂.integrable h)]

/-- Subtraction preserves `WeaklyIntegrableWithBound`, adding the bounds. -/
theorem WeaklyIntegrableWithBound.sub {μ : Measure Ω} {g₁ g₂ : Ω → H} {C₁ C₂ : ℝ}
    (hg₁ : WeaklyIntegrableWithBound 𝕜 μ g₁ C₁)
    (hg₂ : WeaklyIntegrableWithBound 𝕜 μ g₂ C₂) :
    WeaklyIntegrableWithBound 𝕜 μ (fun ω ↦ g₁ ω - g₂ ω) (C₁ + C₂) := by
  simpa only [sub_eq_add_neg] using hg₁.add hg₂.neg

/-- Subtraction preserves `WeaklyIntegrable`. -/
theorem WeaklyIntegrable.sub {μ : Measure Ω} {g₁ g₂ : Ω → H}
    (hg₁ : WeaklyIntegrable 𝕜 μ g₁) (hg₂ : WeaklyIntegrable 𝕜 μ g₂) :
    WeaklyIntegrable 𝕜 μ (fun ω ↦ g₁ ω - g₂ ω) := by
  simpa only [sub_eq_add_neg] using hg₁.add hg₂.neg

/-- Subtraction of weak integrals. -/
theorem weakIntegral_sub [CompleteSpace H] {μ : Measure Ω} {g₁ g₂ : Ω → H}
    (hg₁ : WeaklyIntegrable 𝕜 μ g₁) (hg₂ : WeaklyIntegrable 𝕜 μ g₂) :
    weakIntegral 𝕜 μ (fun ω ↦ g₁ ω - g₂ ω) =
      weakIntegral 𝕜 μ g₁ - weakIntegral 𝕜 μ g₂ := by
  simpa only [sub_eq_add_neg, weakIntegral_neg] using weakIntegral_add hg₁ hg₂.neg

/-- Linear combinations preserve `WeaklyIntegrableWithBound`. -/
theorem WeaklyIntegrableWithBound.smul_add_smul {μ : Measure Ω} {g₁ g₂ : Ω → H}
    {C₁ C₂ : ℝ} (hg₁ : WeaklyIntegrableWithBound 𝕜 μ g₁ C₁)
    (hg₂ : WeaklyIntegrableWithBound 𝕜 μ g₂ C₂) (α β : 𝕜) :
    WeaklyIntegrableWithBound 𝕜 μ (fun ω ↦ α • g₁ ω + β • g₂ ω)
      (‖α‖ * C₁ + ‖β‖ * C₂) :=
  (hg₁.smul α).add (hg₂.smul β)

/-- Linear combinations preserve `WeaklyIntegrable`. -/
theorem WeaklyIntegrable.smul_add_smul {μ : Measure Ω} {g₁ g₂ : Ω → H}
    (hg₁ : WeaklyIntegrable 𝕜 μ g₁) (hg₂ : WeaklyIntegrable 𝕜 μ g₂) (α β : 𝕜) :
    WeaklyIntegrable 𝕜 μ (fun ω ↦ α • g₁ ω + β • g₂ ω) :=
  (hg₁.smul α).add (hg₂.smul β)

/-- Linearity of the weak integral. -/
theorem weakIntegral_smul_add_smul [CompleteSpace H] {μ : Measure Ω} {g₁ g₂ : Ω → H}
    (hg₁ : WeaklyIntegrable 𝕜 μ g₁) (hg₂ : WeaklyIntegrable 𝕜 μ g₂) (α β : 𝕜) :
    weakIntegral 𝕜 μ (fun ω ↦ α • g₁ ω + β • g₂ ω) =
      α • weakIntegral 𝕜 μ g₁ + β • weakIntegral 𝕜 μ g₂ := by
  rw [weakIntegral_add (hg₁.smul α) (hg₂.smul β), weakIntegral_smul, weakIntegral_smul]

/-- Postcomposition with a bounded linear operator `T : H₁ →L[𝕜] H₂` preserves
`WeaklyIntegrableWithBound`, scaling the bound by `‖T‖`. -/
theorem WeaklyIntegrableWithBound.comp_continuousLinearMap
    [CompleteSpace H₁] [CompleteSpace H₂]
    {μ : Measure Ω} {g : Ω → H₁} {C : ℝ} (hg : WeaklyIntegrableWithBound 𝕜 μ g C)
    (T : H₁ →L[𝕜] H₂) :
    WeaklyIntegrableWithBound 𝕜 μ (fun ω ↦ T (g ω)) (C * ‖T‖) := by
  refine ⟨mul_nonneg hg.nonneg (norm_nonneg T), fun y ↦ ?_, fun y ↦ ?_⟩
  · simp only [← T.adjoint_inner_right]
    exact hg.integrable (T.adjoint y)
  · simp only [← T.adjoint_inner_right]
    calc
      ‖∫ ω, ⟪g ω, T.adjoint y⟫_𝕜 ∂μ‖ ≤ C * ‖T.adjoint y‖ :=
        hg.norm_integral_le (T.adjoint y)
      _ ≤ C * (‖T.adjoint‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (T.adjoint.le_opNorm y) hg.nonneg
      _ = C * ‖T‖ * ‖y‖ := by
        rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint T, mul_assoc]

/-- Postcomposition with a bounded linear operator preserves `WeaklyIntegrable`. -/
theorem WeaklyIntegrable.comp_continuousLinearMap
    [CompleteSpace H₁] [CompleteSpace H₂]
    {μ : Measure Ω} {g : Ω → H₁} (hg : WeaklyIntegrable 𝕜 μ g) (T : H₁ →L[𝕜] H₂) :
    WeaklyIntegrable 𝕜 μ (fun ω ↦ T (g ω)) :=
  let ⟨C, hC⟩ := hg
  ⟨C * ‖T‖, hC.comp_continuousLinearMap T⟩

/-- Almost-everywhere equality preserves `WeaklyIntegrableWithBound`. -/
theorem WeaklyIntegrableWithBound.congr_ae {μ : Measure Ω} {g₁ g₂ : Ω → H} {C : ℝ}
    (hg₁ : WeaklyIntegrableWithBound 𝕜 μ g₁ C) (h_ae : g₁ =ᵐ[μ] g₂) :
    WeaklyIntegrableWithBound 𝕜 μ g₂ C := by
  refine ⟨hg₁.nonneg, fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (hg₁.integrable h).congr (h_ae.mono fun ω hω ↦ congrArg (fun x ↦ ⟪x, h⟫_𝕜) hω)
  · rw [← integral_congr_ae (h_ae.mono fun ω hω ↦ congrArg (fun x ↦ ⟪x, h⟫_𝕜) hω)]
    exact hg₁.norm_integral_le h

/-- Almost-everywhere invariance of `WeaklyIntegrableWithBound`. -/
theorem weaklyIntegrableWithBound_congr_ae {μ : Measure Ω} {g₁ g₂ : Ω → H} {C : ℝ}
    (h_ae : g₁ =ᵐ[μ] g₂) :
    WeaklyIntegrableWithBound 𝕜 μ g₁ C ↔ WeaklyIntegrableWithBound 𝕜 μ g₂ C :=
  ⟨fun h ↦ h.congr_ae h_ae, fun h ↦ h.congr_ae h_ae.symm⟩

/-- Almost-everywhere equality preserves `WeaklyIntegrable`. -/
theorem WeaklyIntegrable.congr_ae {μ : Measure Ω} {g₁ g₂ : Ω → H}
    (hg₁ : WeaklyIntegrable 𝕜 μ g₁) (h_ae : g₁ =ᵐ[μ] g₂) :
    WeaklyIntegrable 𝕜 μ g₂ :=
  let ⟨C, hC⟩ := hg₁
  ⟨C, hC.congr_ae h_ae⟩

/-- Almost-everywhere invariance of `WeaklyIntegrable`. -/
theorem weaklyIntegrable_congr_ae {μ : Measure Ω} {g₁ g₂ : Ω → H}
    (h_ae : g₁ =ᵐ[μ] g₂) :
    WeaklyIntegrable 𝕜 μ g₁ ↔ WeaklyIntegrable 𝕜 μ g₂ :=
  ⟨fun h ↦ h.congr_ae h_ae, fun h ↦ h.congr_ae h_ae.symm⟩

/-- Almost-everywhere equality preserves `weakIntegral` unconditionally. -/
theorem weakIntegral_congr_ae [CompleteSpace H] {μ : Measure Ω} {g₁ g₂ : Ω → H}
    (h_ae : g₁ =ᵐ[μ] g₂) : weakIntegral 𝕜 μ g₁ = weakIntegral 𝕜 μ g₂ := by
  by_cases hg₁ : WeaklyIntegrable 𝕜 μ g₁
  · have hg₂ : WeaklyIntegrable 𝕜 μ g₂ := hg₁.congr_ae h_ae
    refine eq_weakIntegral_of_forall_inner_eq 𝕜 hg₂ fun h ↦ ?_
    rw [inner_weakIntegral_right 𝕜 hg₁ h]
    exact integral_congr_ae (h_ae.mono fun ω hω ↦ congrArg (fun x ↦ ⟪x, h⟫_𝕜) hω)
  · have hg₂ : ¬ WeaklyIntegrable 𝕜 μ g₂ := by rwa [← weaklyIntegrable_congr_ae h_ae]
    rw [weakIntegral_of_not_weaklyIntegrable 𝕜 hg₁,
      weakIntegral_of_not_weaklyIntegrable 𝕜 hg₂]

/-- Any Bochner-integrable map `g : Ω → H` is weakly integrable with bound `∫ ω, ‖g ω‖ ∂μ`. -/
theorem weaklyIntegrableWithBound_of_integrable {μ : Measure Ω} {g : Ω → H}
    (hg : Integrable g μ) :
    WeaklyIntegrableWithBound 𝕜 μ g (∫ ω, ‖g ω‖ ∂μ) := by
  refine ⟨integral_nonneg fun _ ↦ norm_nonneg _, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hright : Integrable (fun ω ↦ ⟪h, g ω⟫_𝕜) μ := (innerSL 𝕜 h).integrable_comp hg
    have hconj : Integrable (fun ω ↦ starRingEnd 𝕜 ⟪h, g ω⟫_𝕜) μ :=
      RCLike.conjLIE.toContinuousLinearMap.integrable_comp hright
    simpa only [inner_conj_symm] using hconj
  · calc
      ‖∫ ω, ⟪g ω, h⟫_𝕜 ∂μ‖ ≤ ∫ ω, ‖⟪g ω, h⟫_𝕜‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ‖g ω‖ * ‖h‖ ∂μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hg.norm.mul_const ‖h‖)
            (Filter.Eventually.of_forall fun ω ↦ norm_inner_le_norm (g ω) h)
      _ = (∫ ω, ‖g ω‖ ∂μ) * ‖h‖ := integral_mul_const ‖h‖ (fun ω ↦ ‖g ω‖)

/-- Any Bochner-integrable map is weakly integrable. -/
theorem weaklyIntegrable_of_integrable {μ : Measure Ω} {g : Ω → H}
    (hg : Integrable g μ) : WeaklyIntegrable 𝕜 μ g :=
  ⟨∫ ω, ‖g ω‖ ∂μ, weaklyIntegrableWithBound_of_integrable hg⟩

/-- On Bochner-integrable maps, the weak (Riesz--Pettis) integral coincides with the Bochner
integral. -/
theorem weakIntegral_eq_integral [CompleteSpace H] [NormedSpace ℝ H]
    {μ : Measure Ω} {g : Ω → H} (hg : Integrable g μ) :
    weakIntegral 𝕜 μ g = ∫ ω, g ω ∂μ := by
  symm
  refine eq_weakIntegral_of_forall_inner_eq 𝕜 (weaklyIntegrable_of_integrable hg) fun h ↦ ?_
  have h1 : ∫ ω, ⟪h, g ω⟫_𝕜 ∂μ = ⟪h, ∫ ω, g ω ∂μ⟫_𝕜 := (innerSL 𝕜 h).integral_comp_comm hg
  calc
    ⟪∫ ω, g ω ∂μ, h⟫_𝕜 = starRingEnd 𝕜 ⟪h, ∫ ω, g ω ∂μ⟫_𝕜 := (inner_conj_symm _ _).symm
    _ = starRingEnd 𝕜 (∫ ω, ⟪h, g ω⟫_𝕜 ∂μ) := by rw [h1]
    _ = ∫ ω, starRingEnd 𝕜 ⟪h, g ω⟫_𝕜 ∂μ := integral_conj.symm
    _ = ∫ ω, ⟪g ω, h⟫_𝕜 ∂μ := by simp_rw [inner_conj_symm]

end WeakIntegralProps

end InnerProductSpace

namespace ContinuousLinearMap

section WeakIntegralComp

open InnerProductSpace

variable {𝕜 Ω H₁ H₂ : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- Postcomposition with a bounded linear operator `T : H₁ →L[𝕜] H₂` preserves
`WeaklyIntegrableWithBound`, scaling the bound by `‖T‖`. -/
theorem weaklyIntegrableWithBound_comp (T : H₁ →L[𝕜] H₂)
    {μ : Measure Ω} {g : Ω → H₁} {C : ℝ} (hg : WeaklyIntegrableWithBound 𝕜 μ g C) :
    WeaklyIntegrableWithBound 𝕜 μ (fun ω ↦ T (g ω)) (C * ‖T‖) :=
  hg.comp_continuousLinearMap T

/-- Postcomposition with a bounded linear operator preserves `WeaklyIntegrable`. -/
theorem weaklyIntegrable_comp (T : H₁ →L[𝕜] H₂)
    {μ : Measure Ω} {g : Ω → H₁} (hg : WeaklyIntegrable 𝕜 μ g) :
    WeaklyIntegrable 𝕜 μ (fun ω ↦ T (g ω)) :=
  hg.comp_continuousLinearMap T

/-- Bounded linear operators commute with the weak integral:
`T (weakIntegral 𝕜 μ g) = weakIntegral 𝕜 μ (fun ω ↦ T (g ω))`. -/
theorem map_weakIntegral (T : H₁ →L[𝕜] H₂)
    {μ : Measure Ω} {g : Ω → H₁} (hg : WeaklyIntegrable 𝕜 μ g) :
    T (weakIntegral 𝕜 μ g) = weakIntegral 𝕜 μ (fun ω ↦ T (g ω)) := by
  refine eq_weakIntegral_of_forall_inner_eq 𝕜 (hg.comp_continuousLinearMap T) fun y ↦ ?_
  calc
    ⟪T (weakIntegral 𝕜 μ g), y⟫_𝕜
        = ⟪weakIntegral 𝕜 μ g, T.adjoint y⟫_𝕜 := (T.adjoint_inner_right _ _).symm
    _ = ∫ ω, ⟪g ω, T.adjoint y⟫_𝕜 ∂μ := inner_weakIntegral_right 𝕜 hg (T.adjoint y)
    _ = ∫ ω, ⟪T (g ω), y⟫_𝕜 ∂μ := by simp_rw [T.adjoint_inner_right]

end WeakIntegralComp

/-! ### Positive Self-Adjoint Norm Bound and Loewner Two-Sided Invertibility -/

section PositiveFormBounds

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Norm bound from a positive quadratic form**: if `T : H →L[𝕜] H` is positive and
`RCLike.re ⟪T x, x⟫_𝕜 ≤ M * ‖x‖ ^ 2` for all `x : H` with `0 ≤ M`, then `‖T‖ ≤ M`. -/
theorem opNorm_le_of_isPositive_of_re_inner_le {T : H →L[𝕜] H} (hT : T.IsPositive)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x : H, RCLike.re ⟪T x, x⟫_𝕜 ≤ M * ‖x‖ ^ 2) :
    ‖T‖ ≤ M := by
  refine T.opNorm_le_bound hM0 fun x ↦ ?_
  by_cases hTx : T x = 0
  · simp [hTx, mul_nonneg hM0 (norm_nonneg x)]
  · have hTx_pos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
    have hcs := hT.norm_inner_sq_le x (T x)
    have hnorm4 : ‖⟪T x, T x⟫_𝕜‖ ^ 2 = (‖T x‖ ^ 2) ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
    rw [hnorm4] at hcs
    have hbound : (‖T x‖ ^ 2) ^ 2 ≤ (M * ‖x‖) ^ 2 * ‖T x‖ ^ 2 := by
      calc
        (‖T x‖ ^ 2) ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜 * RCLike.re ⟪T (T x), T x⟫_𝕜 := hcs
        _ ≤ (M * ‖x‖ ^ 2) * (M * ‖T x‖ ^ 2) :=
          mul_le_mul (hM x) (hM (T x)) (hT.re_inner_nonneg_left (T x))
            (mul_nonneg hM0 (sq_nonneg ‖x‖))
        _ = (M * ‖x‖) ^ 2 * ‖T x‖ ^ 2 := by ring
    have hsq_pos : 0 < ‖T x‖ ^ 2 := sq_pos_of_pos hTx_pos
    have hsq : ‖T x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by nlinarith
    exact (sq_le_sq₀ (norm_nonneg (T x)) (mul_nonneg hM0 (norm_nonneg x))).mp hsq

/-- Loewner-order norm bound for `0 ≤ T ≤ (M : 𝕜) • 1`. -/
theorem opNorm_le_of_nonneg_of_le_ofReal_smul_one {T : H →L[𝕜] H} (hT : 0 ≤ T)
    {M : ℝ} (hM0 : 0 ≤ M) (hTM : T ≤ (M : 𝕜) • (1 : H →L[𝕜] H)) :
    ‖T‖ ≤ M := by
  have hTpos : T.IsPositive := nonneg_iff_isPositive.mp hT
  refine opNorm_le_of_isPositive_of_re_inner_le hTpos hM0 fun x ↦ ?_
  have hdiff := (le_def.mp hTM).re_inner_nonneg_left x
  simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
    RCLike.conj_ofReal, map_sub, RCLike.re_ofReal_mul, inner_self_eq_norm_sq] at hdiff
  linarith

/-- Loewner-order norm bound for `0 ≤ T ≤ M • 1`. -/
theorem opNorm_le_of_nonneg_of_le_smul_one [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] {T : H →L[𝕜] H} (hT : 0 ≤ T)
    {M : ℝ} (hM0 : 0 ≤ M) (hTM : T ≤ M • (1 : H →L[𝕜] H)) :
    ‖T‖ ≤ M := by
  rw [← Algebra.algebraMap_eq_smul_one,
    IsScalarTower.algebraMap_apply ℝ 𝕜 (H →L[𝕜] H),
    Algebra.algebraMap_eq_smul_one, RCLike.algebraMap_eq_ofReal] at hTM
  exact opNorm_le_of_nonneg_of_le_ofReal_smul_one hT hM0 hTM

end PositiveFormBounds

end ContinuousLinearMap

namespace IsSelfAdjoint

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Self-adjoint version of `ContinuousLinearMap.opNorm_le_of_isPositive_of_re_inner_le`. -/
theorem opNorm_le_of_nonneg_re_inner_le [CompleteSpace H]
    {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) {M : ℝ} (hM0 : 0 ≤ M)
    (hpos : ∀ x : H, 0 ≤ RCLike.re ⟪T x, x⟫_𝕜)
    (hM : ∀ x : H, RCLike.re ⟪T x, x⟫_𝕜 ≤ M * ‖x‖ ^ 2) :
    ‖T‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_of_isPositive_of_re_inner_le
    (ContinuousLinearMap.isPositive_def'.mpr ⟨hT, hpos⟩) hM0 hM

end IsSelfAdjoint

namespace ContinuousLinearMap

/-! ### Loewner Bridges and Two-Sided Invertibility -/

section LoewnerInvertibility

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma isSymmetric_ofReal_smul_one (c : ℝ) :
    (((c : 𝕜) • (1 : H →L[𝕜] H)) : H →ₗ[𝕜] H).IsSymmetric := by
  intro x y
  simp [inner_smul_left, inner_smul_right, RCLike.conj_ofReal]

private lemma real_smul_one_eq_ofReal [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] (c : ℝ) :
    c • (1 : H →L[𝕜] H) = (c : 𝕜) • (1 : H →L[𝕜] H) := by
  rw [← Algebra.algebraMap_eq_smul_one, IsScalarTower.algebraMap_apply ℝ 𝕜 (H →L[𝕜] H),
    Algebra.algebraMap_eq_smul_one, RCLike.algebraMap_eq_ofReal]

variable [CompleteSpace H]

/-- A real scalar multiple `(c : 𝕜) • 1` is self-adjoint. -/
theorem isSelfAdjoint_ofReal_smul_one (c : ℝ) :
    IsSelfAdjoint ((c : 𝕜) • (1 : H →L[𝕜] H)) :=
  isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_ofReal_smul_one c)

/-- A Loewner lower bound `(c : 𝕜) • 1 ≤ S` forces `S` to be self-adjoint. -/
theorem isSelfAdjoint_of_ofReal_smul_one_le {S : H →L[𝕜] H} {c : ℝ}
    (h : (c : 𝕜) • (1 : H →L[𝕜] H) ≤ S) : IsSelfAdjoint S := by
  have hsub : IsSelfAdjoint (S - (c : 𝕜) • (1 : H →L[𝕜] H)) :=
    (le_def.mp h).isSelfAdjoint
  simpa only [sub_add_cancel] using hsub.add (isSelfAdjoint_ofReal_smul_one c)

/-- A Loewner upper bound `S ≤ (c : 𝕜) • 1` forces `S` to be self-adjoint. -/
theorem isSelfAdjoint_of_le_ofReal_smul_one {S : H →L[𝕜] H} {c : ℝ}
    (h : S ≤ (c : 𝕜) • (1 : H →L[𝕜] H)) : IsSelfAdjoint S := by
  have hsub : IsSelfAdjoint ((c : 𝕜) • (1 : H →L[𝕜] H) - S) :=
    (le_def.mp h).isSelfAdjoint
  simpa only [sub_sub_cancel] using (isSelfAdjoint_ofReal_smul_one c).sub hsub

/-- Characterization of `(c : 𝕜) • 1 ≤ S` via the quadratic form of self-adjoint `S`. -/
theorem ofReal_smul_one_le_iff_re_inner {S : H →L[𝕜] H} (hS : IsSelfAdjoint S) (c : ℝ) :
    (c : 𝕜) • (1 : H →L[𝕜] H) ≤ S ↔ ∀ x : H, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜 := by
  have hsa : IsSelfAdjoint (S - (c : 𝕜) • (1 : H →L[𝕜] H)) :=
    hS.sub (isSelfAdjoint_ofReal_smul_one c)
  rw [le_def, isPositive_def', and_iff_right hsa]
  refine forall_congr' fun x ↦ ?_
  simp only [reApplyInnerSelf_apply, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left,
    inner_smul_left, RCLike.conj_ofReal, map_sub, RCLike.re_ofReal_mul, inner_self_eq_norm_sq,
    sub_nonneg]

/-- Characterization of `S ≤ (c : 𝕜) • 1` via the quadratic form of self-adjoint `S`. -/
theorem le_ofReal_smul_one_iff_re_inner {S : H →L[𝕜] H} (hS : IsSelfAdjoint S) (c : ℝ) :
    S ≤ (c : 𝕜) • (1 : H →L[𝕜] H) ↔ ∀ x : H, RCLike.re ⟪S x, x⟫_𝕜 ≤ c * ‖x‖ ^ 2 := by
  have hsa : IsSelfAdjoint ((c : 𝕜) • (1 : H →L[𝕜] H) - S) :=
    (isSelfAdjoint_ofReal_smul_one c).sub hS
  rw [le_def, isPositive_def', and_iff_right hsa]
  refine forall_congr' fun x ↦ ?_
  simp only [reApplyInnerSelf_apply, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left,
    inner_smul_left, RCLike.conj_ofReal, map_sub, RCLike.re_ofReal_mul, inner_self_eq_norm_sq,
    sub_nonneg]

section RealAlgebraBridges

variable [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

/-- Characterization of `c • 1 ≤ S` via the quadratic form of self-adjoint `S`. -/
theorem smul_one_le_iff_re_inner {S : H →L[𝕜] H} (hS : IsSelfAdjoint S) (c : ℝ) :
    c • (1 : H →L[𝕜] H) ≤ S ↔ ∀ x : H, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜 := by
  rw [real_smul_one_eq_ofReal, ofReal_smul_one_le_iff_re_inner hS]

/-- Characterization of `S ≤ c • 1` via the quadratic form of self-adjoint `S`. -/
theorem le_smul_one_iff_re_inner {S : H →L[𝕜] H} (hS : IsSelfAdjoint S) (c : ℝ) :
    S ≤ c • (1 : H →L[𝕜] H) ↔ ∀ x : H, RCLike.re ⟪S x, x⟫_𝕜 ≤ c * ‖x‖ ^ 2 := by
  rw [real_smul_one_eq_ofReal, le_ofReal_smul_one_iff_re_inner hS]

/-- A Loewner lower bound `c • 1 ≤ S` forces `S` to be self-adjoint. -/
theorem isSelfAdjoint_of_smul_one_le {S : H →L[𝕜] H} {c : ℝ}
    (h : c • (1 : H →L[𝕜] H) ≤ S) : IsSelfAdjoint S := by
  rw [real_smul_one_eq_ofReal] at h
  exact isSelfAdjoint_of_ofReal_smul_one_le h

/-- A Loewner upper bound `S ≤ c • 1` forces `S` to be self-adjoint. -/
theorem isSelfAdjoint_of_le_smul_one {S : H →L[𝕜] H} {c : ℝ}
    (h : S ≤ c • (1 : H →L[𝕜] H)) : IsSelfAdjoint S := by
  rw [real_smul_one_eq_ofReal] at h
  exact isSelfAdjoint_of_le_ofReal_smul_one h

end RealAlgebraBridges

private lemma norm_one_sub_inv_smul_lt_one {S : H →L[𝕜] H} (hS : IsSelfAdjoint S)
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hlo : ∀ x : H, A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜)
    (hhi : ∀ x : H, RCLike.re ⟪S x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2) :
    ‖1 - ((B : 𝕜)⁻¹) • S‖ < 1 := by
  have hB : 0 < B := hA.trans_le hAB
  set R : H →L[𝕜] H := 1 - ((B : 𝕜)⁻¹) • S
  have hRsa : IsSelfAdjoint R := by
    rw [IsSelfAdjoint, star_sub, star_one, star_smul, RCLike.star_def, map_inv₀,
      RCLike.conj_ofReal, hS.star_eq]
  have hRre : ∀ x : H, RCLike.re ⟪R x, x⟫_𝕜 = ‖x‖ ^ 2 - B⁻¹ * RCLike.re ⟪S x, x⟫_𝕜 := by
    intro x
    simp only [R, sub_apply, one_apply_eq_self, smul_apply, inner_sub_left, inner_smul_left,
      ← RCLike.ofReal_inv, RCLike.conj_ofReal, map_sub, RCLike.re_ofReal_mul,
      inner_self_eq_norm_sq]
  have hRpos : ∀ x : H, 0 ≤ RCLike.re ⟪R x, x⟫_𝕜 := fun x ↦ by
    rw [hRre x, sub_nonneg]
    calc
      B⁻¹ * RCLike.re ⟪S x, x⟫_𝕜 ≤ B⁻¹ * (B * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hhi x) (inv_nonneg.mpr hB.le)
      _ = ‖x‖ ^ 2 := by field_simp [hB.ne']
  have hRup : ∀ x : H, RCLike.re ⟪R x, x⟫_𝕜 ≤ (1 - A / B) * ‖x‖ ^ 2 := fun x ↦ by
    rw [hRre x]
    have hmul : A / B * ‖x‖ ^ 2 ≤ B⁻¹ * RCLike.re ⟪S x, x⟫_𝕜 := by
      calc
        A / B * ‖x‖ ^ 2 = B⁻¹ * (A * ‖x‖ ^ 2) := by ring
        _ ≤ B⁻¹ * RCLike.re ⟪S x, x⟫_𝕜 :=
          mul_le_mul_of_nonneg_left (hlo x) (inv_nonneg.mpr hB.le)
    linarith
  have h1AB0 : 0 ≤ 1 - A / B := sub_nonneg.mpr ((div_le_one hB).mpr hAB)
  have hRnorm : ‖R‖ ≤ 1 - A / B := hRsa.opNorm_le_of_nonneg_re_inner_le h1AB0 hRpos hRup
  have hABpos : 0 < A / B := div_pos hA hB
  exact hRnorm.trans_lt (by linarith)

private noncomputable def unitRealSmulOne (c : ℝ) (hc : c ≠ 0) : (H →L[𝕜] H)ˣ :=
  let hcK : (c : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hc
  ⟨(c : 𝕜) • (1 : H →L[𝕜] H), ((c : 𝕜)⁻¹) • (1 : H →L[𝕜] H),
    by rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, mul_inv_cancel₀ hcK, one_smul],
    by rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, inv_mul_cancel₀ hcK, one_smul]⟩

/-- **Neumann-series invertibility under two-sided quadratic-form bounds**: if `S : H →L[𝕜] H`
is self-adjoint and `A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2` for all `x : H` with
`0 < A ≤ B`, then `S` is a unit in `H →L[𝕜] H`. -/
theorem isUnit_of_re_inner_bounds {S : H →L[𝕜] H} (hS : IsSelfAdjoint S)
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hlo : ∀ x : H, A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜)
    (hhi : ∀ x : H, RCLike.re ⟪S x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2) :
    IsUnit S := by
  have hB : 0 < B := hA.trans_le hAB
  have hB0 : (B : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hB.ne'
  set R : H →L[𝕜] H := 1 - ((B : 𝕜)⁻¹) • S
  have hR : ‖R‖ < 1 := norm_one_sub_inv_smul_lt_one hS hA hAB hlo hhi
  have h1R : IsUnit (1 - R) := IsUnit.one_sub_of_norm_lt_one hR
  have hBu : IsUnit ((B : 𝕜) • (1 : H →L[𝕜] H)) := (unitRealSmulOne B hB.ne').isUnit
  have hS_eq : S = ((B : 𝕜) • (1 : H →L[𝕜] H)) * (1 - R) := by
    simp only [R, smul_mul_assoc, one_mul, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hB0,
      one_smul]
  rw [hS_eq]
  exact hBu.mul h1R

/-- Explicit Neumann series representation of `Ring.inverse S` under two-sided bounds
`A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2` (`0 < A ≤ B`). -/
theorem ringInverse_eq_smul_tsum_pow_of_re_inner_bounds {S : H →L[𝕜] H} (hS : IsSelfAdjoint S)
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hlo : ∀ x : H, A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜)
    (hhi : ∀ x : H, RCLike.re ⟪S x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2) :
    Ring.inverse S = ((B : 𝕜)⁻¹) • ∑' k : ℕ, (1 - ((B : 𝕜)⁻¹) • S) ^ k := by
  have hB : 0 < B := hA.trans_le hAB
  have hB0 : (B : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hB.ne'
  set R : H →L[𝕜] H := 1 - ((B : 𝕜)⁻¹) • S
  have hR : ‖R‖ < 1 := norm_one_sub_inv_smul_lt_one hS hA hAB hlo hhi
  let uB : (H →L[𝕜] H)ˣ := unitRealSmulOne (𝕜 := 𝕜) (H := H) B hB.ne'
  have hS_eq : S = (uB : H →L[𝕜] H) * (1 - R) := by
    simp only [uB, unitRealSmulOne, R, smul_mul_assoc, one_mul, sub_sub_cancel, smul_smul,
      mul_inv_cancel₀ hB0, one_smul]
  have hBinv : Ring.inverse (uB : H →L[𝕜] H) = ((B : 𝕜)⁻¹) • (1 : H →L[𝕜] H) := by
    rw [Ring.inverse_unit]
    rfl
  rw [hS_eq, Ring.inverse_mul (Or.inl uB.isUnit), hBinv, ← geom_series_eq_inverse R hR,
    mul_smul_comm, mul_one]

/-- The ring inverse of a self-adjoint operator is self-adjoint. -/
theorem isSelfAdjoint_ringInverse {S : H →L[𝕜] H} (hS : IsSelfAdjoint S) :
    IsSelfAdjoint (Ring.inverse S) := by
  rw [IsSelfAdjoint, ← Ring.inverse_star, hS.star_eq]

/-- Under a positive uniform lower form bound on an invertible self-adjoint operator `S`,
`Ring.inverse S` has operator norm at most `A⁻¹`. -/
theorem opNorm_ringInverse_le_of_re_inner_bounds {S : H →L[𝕜] H} (hS : IsSelfAdjoint S)
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hlo : ∀ x : H, A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜)
    (hhi : ∀ x : H, RCLike.re ⟪S x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2) :
    ‖Ring.inverse S‖ ≤ A⁻¹ := by
  have hunit := isUnit_of_re_inner_bounds hS hA hAB hlo hhi
  refine opNorm_le_bound _ (inv_nonneg.mpr hA.le) fun f ↦ ?_
  set u : H := Ring.inverse S f
  have hSu : S u = f := by
    dsimp only [u]
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel S hunit, one_apply_eq_self]
  have hle : A * ‖u‖ ^ 2 ≤ ‖f‖ * ‖u‖ := by
    calc
      A * ‖u‖ ^ 2 ≤ RCLike.re ⟪S u, u⟫_𝕜 := hlo u
      _ = RCLike.re ⟪f, u⟫_𝕜 := by rw [hSu]
      _ ≤ ‖f‖ * ‖u‖ := re_inner_le_norm f u
  by_cases hu : u = 0
  · simp [u, hu, mul_nonneg (inv_nonneg.mpr hA.le) (norm_nonneg f)]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hAu : A * ‖u‖ ≤ ‖f‖ :=
      (mul_le_mul_iff_left₀ hu_pos).mp (by simpa [sq, mul_assoc] using hle)
    rw [le_inv_mul_iff₀ hA]
    simpa [u] using hAu

/-- Under two-sided quadratic-form bounds `A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2`
(`0 < A ≤ B`), `Ring.inverse S` is positive. -/
theorem isPositive_ringInverse_of_re_inner_bounds {S : H →L[𝕜] H} (hS : IsSelfAdjoint S)
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hlo : ∀ x : H, A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜)
    (hhi : ∀ x : H, RCLike.re ⟪S x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2) :
    (Ring.inverse S).IsPositive := by
  have hunit := isUnit_of_re_inner_bounds hS hA hAB hlo hhi
  refine isPositive_def'.mpr ⟨isSelfAdjoint_ringInverse hS, fun f ↦ ?_⟩
  set u : H := Ring.inverse S f
  have hSu : S u = f := by
    dsimp only [u]
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel S hunit, one_apply_eq_self]
  rw [reApplyInnerSelf_apply, inner_re_symm]
  change 0 ≤ RCLike.re ⟪f, u⟫_𝕜
  rw [← hSu]
  exact (mul_nonneg hA.le (sq_nonneg ‖u‖)).trans (hlo u)

/-- Under two-sided quadratic-form bounds (`0 < A ≤ B`), `0 ≤ Ring.inverse S` in the Loewner
order. -/
theorem ringInverse_nonneg_of_re_inner_bounds {S : H →L[𝕜] H} (hS : IsSelfAdjoint S)
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hlo : ∀ x : H, A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜)
    (hhi : ∀ x : H, RCLike.re ⟪S x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2) :
    0 ≤ Ring.inverse S :=
  nonneg_iff_isPositive.mpr (isPositive_ringInverse_of_re_inner_bounds hS hA hAB hlo hhi)

/-- Two-sided quadratic-form bounds for `Ring.inverse S`:
`B⁻¹ * ‖f‖ ^ 2 ≤ RCLike.re ⟪Ring.inverse S f, f⟫_𝕜 ≤ A⁻¹ * ‖f‖ ^ 2`. -/
theorem ringInverse_re_inner_bounds_of_re_inner_bounds {S : H →L[𝕜] H} (hS : IsSelfAdjoint S)
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hlo : ∀ x : H, A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜)
    (hhi : ∀ x : H, RCLike.re ⟪S x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2) (f : H) :
    B⁻¹ * ‖f‖ ^ 2 ≤ RCLike.re ⟪Ring.inverse S f, f⟫_𝕜 ∧
      RCLike.re ⟪Ring.inverse S f, f⟫_𝕜 ≤ A⁻¹ * ‖f‖ ^ 2 := by
  have hB : 0 < B := hA.trans_le hAB
  have hunit := isUnit_of_re_inner_bounds hS hA hAB hlo hhi
  have hnorm := opNorm_ringInverse_le_of_re_inner_bounds hS hA hAB hlo hhi
  have hSpos : S.IsPositive :=
    isPositive_def'.mpr ⟨hS, fun x ↦ (mul_nonneg hA.le (sq_nonneg ‖x‖)).trans (hlo x)⟩
  have hinv_pos : 0 ≤ RCLike.re ⟪Ring.inverse S f, f⟫_𝕜 :=
    (isPositive_ringInverse_of_re_inner_bounds hS hA hAB hlo hhi).re_inner_nonneg_left f
  have hup : RCLike.re ⟪Ring.inverse S f, f⟫_𝕜 ≤ A⁻¹ * ‖f‖ ^ 2 := by
    calc
      RCLike.re ⟪Ring.inverse S f, f⟫_𝕜 ≤ ‖Ring.inverse S f‖ * ‖f‖ := re_inner_le_norm _ _
      _ ≤ (‖Ring.inverse S‖ * ‖f‖) * ‖f‖ :=
        mul_le_mul_of_nonneg_right ((Ring.inverse S).le_opNorm f) (norm_nonneg f)
      _ ≤ (A⁻¹ * ‖f‖) * ‖f‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnorm (norm_nonneg f)) (norm_nonneg f)
      _ = A⁻¹ * ‖f‖ ^ 2 := by ring
  have hSu : S (Ring.inverse S f) = f := by
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel S hunit, one_apply_eq_self]
  have hlow : B⁻¹ * ‖f‖ ^ 2 ≤ RCLike.re ⟪Ring.inverse S f, f⟫_𝕜 := by
    by_cases hf : f = 0
    · simp [hf]
    · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
      have hcs := hSpos.norm_inner_sq_le (Ring.inverse S f) f
      have hlhs : ‖⟪S (Ring.inverse S f), f⟫_𝕜‖ ^ 2 = (‖f‖ ^ 2) ^ 2 := by
        rw [hSu, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
      have hre_eq : RCLike.re ⟪S (Ring.inverse S f), Ring.inverse S f⟫_𝕜 =
          RCLike.re ⟪Ring.inverse S f, f⟫_𝕜 := by
        rw [hSu, inner_re_symm]
      rw [hlhs, hre_eq] at hcs
      have hmul : (‖f‖ ^ 2) ^ 2 ≤ RCLike.re ⟪Ring.inverse S f, f⟫_𝕜 * (B * ‖f‖ ^ 2) :=
        hcs.trans (mul_le_mul_of_nonneg_left (hhi f) hinv_pos)
      have hf2_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos hf_pos
      have hstep : ‖f‖ ^ 2 ≤ RCLike.re ⟪Ring.inverse S f, f⟫_𝕜 * B := by nlinarith
      exact (inv_mul_le_iff₀ hB).mpr (by linarith)
  exact ⟨hlow, hup⟩

/-- Invertibility under two-sided Loewner bounds `(A : 𝕜) • 1 ≤ S ≤ (B : 𝕜) • 1` (`0 < A ≤ B`). -/
theorem isUnit_of_ofReal_smul_one_le_of_le_ofReal_smul_one {S : H →L[𝕜] H}
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hlo : (A : 𝕜) • (1 : H →L[𝕜] H) ≤ S)
    (hhi : S ≤ (B : 𝕜) • (1 : H →L[𝕜] H)) :
    IsUnit S := by
  have hS := isSelfAdjoint_of_ofReal_smul_one_le hlo
  exact isUnit_of_re_inner_bounds hS hA hAB
    ((ofReal_smul_one_le_iff_re_inner hS A).mp hlo)
    ((le_ofReal_smul_one_iff_re_inner hS B).mp hhi)

/-- Lower Loewner bound `(B⁻¹ : 𝕜) • 1 ≤ Ring.inverse S` under `(A : 𝕜) • 1 ≤ S ≤ (B : 𝕜) • 1`
with `0 < A ≤ B`. -/
theorem ofReal_smul_one_le_ringInverse {S : H →L[𝕜] H}
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hlo : (A : 𝕜) • (1 : H →L[𝕜] H) ≤ S)
    (hhi : S ≤ (B : 𝕜) • (1 : H →L[𝕜] H)) :
    ((B⁻¹ : ℝ) : 𝕜) • (1 : H →L[𝕜] H) ≤ Ring.inverse S := by
  have hS := isSelfAdjoint_of_ofReal_smul_one_le hlo
  rw [ofReal_smul_one_le_iff_re_inner (isSelfAdjoint_ringInverse hS)]
  intro f
  exact (ringInverse_re_inner_bounds_of_re_inner_bounds hS hA hAB
    ((ofReal_smul_one_le_iff_re_inner hS A).mp hlo)
    ((le_ofReal_smul_one_iff_re_inner hS B).mp hhi) f).1

/-- Upper Loewner bound `Ring.inverse S ≤ (A⁻¹ : 𝕜) • 1` under `(A : 𝕜) • 1 ≤ S ≤ (B : 𝕜) • 1`
with `0 < A ≤ B`. -/
theorem ringInverse_le_ofReal_smul_one {S : H →L[𝕜] H}
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hlo : (A : 𝕜) • (1 : H →L[𝕜] H) ≤ S)
    (hhi : S ≤ (B : 𝕜) • (1 : H →L[𝕜] H)) :
    Ring.inverse S ≤ ((A⁻¹ : ℝ) : 𝕜) • (1 : H →L[𝕜] H) := by
  have hS := isSelfAdjoint_of_ofReal_smul_one_le hlo
  rw [le_ofReal_smul_one_iff_re_inner (isSelfAdjoint_ringInverse hS)]
  intro f
  exact (ringInverse_re_inner_bounds_of_re_inner_bounds hS hA hAB
    ((ofReal_smul_one_le_iff_re_inner hS A).mp hlo)
    ((le_ofReal_smul_one_iff_re_inner hS B).mp hhi) f).2

section RealAlgebraLoewner

variable [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

/-- **Invertibility under two-sided Loewner bounds** `A • 1 ≤ S ≤ B • 1` (`0 < A ≤ B`). -/
theorem isUnit_of_smul_one_le_and_le_smul_one {S : H →L[𝕜] H}
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hlo : A • (1 : H →L[𝕜] H) ≤ S) (hhi : S ≤ B • (1 : H →L[𝕜] H)) :
    IsUnit S := by
  rw [real_smul_one_eq_ofReal] at hlo hhi
  exact isUnit_of_ofReal_smul_one_le_of_le_ofReal_smul_one hA hAB hlo hhi

/-- Lower Loewner bound `B⁻¹ • 1 ≤ Ring.inverse S` under `A • 1 ≤ S ≤ B • 1` (`0 < A ≤ B`). -/
theorem inv_smul_one_le_ringInverse {S : H →L[𝕜] H}
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hlo : A • (1 : H →L[𝕜] H) ≤ S) (hhi : S ≤ B • (1 : H →L[𝕜] H)) :
    B⁻¹ • (1 : H →L[𝕜] H) ≤ Ring.inverse S := by
  rw [real_smul_one_eq_ofReal] at hlo hhi ⊢
  exact ofReal_smul_one_le_ringInverse hA hAB hlo hhi

/-- Upper Loewner bound `Ring.inverse S ≤ A⁻¹ • 1` under `A • 1 ≤ S ≤ B • 1` (`0 < A ≤ B`). -/
theorem ringInverse_le_inv_smul_one {S : H →L[𝕜] H}
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hlo : A • (1 : H →L[𝕜] H) ≤ S) (hhi : S ≤ B • (1 : H →L[𝕜] H)) :
    Ring.inverse S ≤ A⁻¹ • (1 : H →L[𝕜] H) := by
  rw [real_smul_one_eq_ofReal] at hlo hhi ⊢
  exact ringInverse_le_ofReal_smul_one hA hAB hlo hhi

/-- Operator norm bound `‖Ring.inverse S‖ ≤ A⁻¹` under `A • 1 ≤ S ≤ B • 1` (`0 < A ≤ B`). -/
theorem opNorm_ringInverse_le_of_smul_one_bounds {S : H →L[𝕜] H}
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hlo : A • (1 : H →L[𝕜] H) ≤ S) (hhi : S ≤ B • (1 : H →L[𝕜] H)) :
    ‖Ring.inverse S‖ ≤ A⁻¹ := by
  have hS := isSelfAdjoint_of_smul_one_le hlo
  exact opNorm_ringInverse_le_of_re_inner_bounds hS hA hAB
    ((smul_one_le_iff_re_inner hS A).mp hlo)
    ((le_smul_one_iff_re_inner hS B).mp hhi)

end RealAlgebraLoewner

end LoewnerInvertibility

end ContinuousLinearMap

/-! ### Non-Vacuity and Sharpness Witnesses -/

namespace InnerProductSpace

/-- Non-vacuity and sharpness witness for `weakIntegral`: on `Fin 2` with `Measure.count`,
`g 0 = (3, 0)` and `g 1 = (0, 4)` is weakly integrable with sharp bound `5` (strictly sharper than
the `L¹` norm integral `7`) and has `weakIntegral ℝ Measure.count g = (3, 4)`. -/
theorem witness_weakIntegral_finTwo :
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ if i = 0 then WithLp.toLp 2 ![3, 0] else WithLp.toLp 2 ![0, 4]
    WeaklyIntegrableWithBound ℝ Measure.count g 5 ∧
      (∫ i, ‖g i‖ ∂Measure.count) = 7 ∧
      weakIntegral ℝ Measure.count g = WithLp.toLp 2 ![3, 4] := by
  intro g
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
  have hw_norm : ‖w‖ = 5 := by
    rw [← sq_eq_sq₀ (norm_nonneg w) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [w]
  have hinner : ∀ h : EuclideanSpace ℝ (Fin 2),
      ∫ i, ⟪g i, h⟫_ℝ ∂Measure.count = ⟪w, h⟫_ℝ := fun h ↦ by
    rw [integral_count, Fin.sum_univ_two]
    simp only [g, w, ↓reduceIte, Fin.isValue, one_ne_zero,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hbound : WeaklyIntegrableWithBound ℝ Measure.count g 5 := by
    refine ⟨by norm_num, fun h ↦ Integrable.of_finite, fun h ↦ ?_⟩
    rw [hinner h, ← hw_norm]
    exact abs_real_inner_le_norm w h
  have hL1 : (∫ i, ‖g i‖ ∂Measure.count) = 7 := by
    rw [integral_count, Fin.sum_univ_two]
    have h0 : ‖g 0‖ = 3 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [g]
    have h1 : ‖g 1‖ = 4 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [g]
    rw [h0, h1]
    norm_num
  have hval : weakIntegral ℝ Measure.count g = w :=
    (eq_weakIntegral_of_forall_inner_eq ℝ hbound.weaklyIntegrable fun h ↦
      (hinner h).symm).symm
  exact ⟨hbound, hL1, hval⟩

/-- Negative non-vacuity witness: on `(ℕ, Measure.count)`, the nonzero constant map `n ↦ (1 : ℝ)`
is not weakly integrable, and `weakIntegral` returns the default value `0`. -/
theorem witness_not_weaklyIntegrable_const_real :
    ¬ WeaklyIntegrable ℝ (Measure.count : Measure ℕ) (fun _ : ℕ ↦ (1 : ℝ)) ∧
      weakIntegral ℝ (Measure.count : Measure ℕ) (fun _ : ℕ ↦ (1 : ℝ)) = 0 := by
  have hnot : ¬ WeaklyIntegrable ℝ (Measure.count : Measure ℕ) (fun _ : ℕ ↦ (1 : ℝ)) := by
    rintro ⟨C, hC⟩
    have hint : Integrable (fun _ : ℕ ↦ (1 : ℝ)) (Measure.count : Measure ℕ) := by
      simpa only [Real.inner_apply, mul_one] using hC.integrable (1 : ℝ)
    have hsum : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
      simpa only [Real.norm_eq_abs, abs_one] using integrable_count_iff.mp hint
    have htend : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) :=
      hsum.tendsto_atTop_zero
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)
  exact ⟨hnot, weakIntegral_of_not_weaklyIntegrable ℝ hnot⟩

end InnerProductSpace

namespace ContinuousLinearMap

private def diagFinTwo (d₀ d₁ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![d₀ * x 0, d₁ * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

@[simp]
private lemma diagFinTwo_apply (d₀ d₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diagFinTwo d₀ d₁ x = WithLp.toLp 2 ![d₀ * x 0, d₁ * x 1] := rfl

private lemma isSelfAdjoint_diagFinTwo (d₀ d₁ : ℝ) :
    IsSelfAdjoint (diagFinTwo d₀ d₁) := by
  refine isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_
  simp only [coe_coe, diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma re_inner_diagFinTwo (d₀ d₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    RCLike.re ⟪diagFinTwo d₀ d₁ x, x⟫_ℝ = d₀ * x 0 ^ 2 + d₁ * x 1 ^ 2 := by
  simp only [RCLike.re_to_real, diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Non-scalar two-sided Loewner invertibility witness on `EuclideanSpace ℝ (Fin 2)`:
`S = diag(1, 4)` satisfies `1 • 1 ≤ S ≤ 4 • 1`, `IsUnit S`, `Ring.inverse S = diag(1, 4⁻¹)`,
`4⁻¹ • 1 ≤ Ring.inverse S ≤ 1⁻¹ • 1`, and `‖Ring.inverse S‖ ≤ 1⁻¹`. -/
theorem witness_posForm_invertible_finTwo :
    ∃ S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ x, S x = WithLp.toLp 2 ![x 0, 4 * x 1]) ∧
        (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ≤ S ∧
        S ≤ (4 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ∧
        IsUnit S ∧
        (∀ f, Ring.inverse S f = WithLp.toLp 2 ![f 0, 4⁻¹ * f 1]) ∧
        (4⁻¹ : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ≤ Ring.inverse S ∧
        Ring.inverse S ≤ (1⁻¹ : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ∧
        ‖Ring.inverse S‖ ≤ (1⁻¹ : ℝ) := by
  let S := diagFinTwo 1 4
  have hS : IsSelfAdjoint S := isSelfAdjoint_diagFinTwo 1 4
  have hS_app : ∀ x, S x = WithLp.toLp 2 ![x 0, 4 * x 1] := fun x ↦ by
    simp [S]
  have hlo : (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ≤ S := by
    rw [smul_one_le_iff_re_inner hS]
    intro x
    rw [re_inner_diagFinTwo, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 1)]
  have hhi : S ≤ (4 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) := by
    rw [le_smul_one_iff_re_inner hS]
    intro x
    rw [re_inner_diagFinTwo, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 0)]
  have hunit : IsUnit S :=
    isUnit_of_smul_one_le_and_le_smul_one zero_lt_one (by norm_num) hlo hhi
  have hinv_eq : Ring.inverse S = diagFinTwo 1 4⁻¹ := by
    rw [← mul_one (Ring.inverse S)]
    refine (Ring.inverse_mul_eq_iff_eq_mul S 1 (diagFinTwo 1 4⁻¹) hunit).mpr ?_
    ext x i
    fin_cases i <;> simp [S, mul_def]
  have hinv_app : ∀ f, Ring.inverse S f = WithLp.toLp 2 ![f 0, 4⁻¹ * f 1] := fun f ↦ by
    rw [hinv_eq]
    simp
  exact ⟨S, hS_app, hlo, hhi, hunit, hinv_app,
    inv_smul_one_le_ringInverse zero_lt_one (by norm_num) hlo hhi,
    ringInverse_le_inv_smul_one zero_lt_one (by norm_num) hlo hhi,
    opNorm_ringInverse_le_of_smul_one_bounds zero_lt_one (by norm_num) hlo hhi⟩

/-- Sharpness witness for `0 < A` in two-sided Loewner invertibility:
`T = diag(0, 1)` satisfies `0 ≤ T ≤ 1 • 1` and `‖T‖ ≤ 1`, yet `¬ IsUnit T`. -/
theorem witness_posForm_degenerate_finTwo :
    ∃ T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ x, T x = WithLp.toLp 2 ![0, x 1]) ∧
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ≤ T ∧
        T ≤ (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ∧
        ‖T‖ ≤ 1 ∧
        ¬ IsUnit T := by
  let T := diagFinTwo 0 1
  have hT : IsSelfAdjoint T := isSelfAdjoint_diagFinTwo 0 1
  have hT_app : ∀ x, T x = WithLp.toLp 2 ![0, x 1] := fun x ↦ by
    simp [T]
  have hnonneg : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ≤ T := by
    rw [← zero_smul ℝ (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _), smul_one_le_iff_re_inner hT]
    intro x
    rw [re_inner_diagFinTwo]
    simp only [zero_mul, zero_add, one_mul]
    exact sq_nonneg (x 1)
  have hhi : T ≤ (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) := by
    rw [le_smul_one_iff_re_inner hT]
    intro x
    rw [re_inner_diagFinTwo, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 0)]
  have hnorm : ‖T‖ ≤ 1 := opNorm_le_of_nonneg_of_le_smul_one hnonneg zero_le_one hhi
  have hnot : ¬ IsUnit T := by
    intro hu
    have hzero : T (WithLp.toLp 2 ![1, 0]) = 0 := by
      ext i
      fin_cases i <;> simp [T]
    have h10 : WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ) = 0 :=
      (isUnit_iff_bijective.mp hu).injective (hzero.trans (map_zero T).symm)
    have hcontra : (1 : ℝ) = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h10
    norm_num at hcontra
  exact ⟨T, hT_app, hnonneg, hhi, hnorm, hnot⟩

end ContinuousLinearMap
