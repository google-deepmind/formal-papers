module

public import PaperLib.Analysis.NonlinearKineticDecoupling.CurveL6Decoupling

import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Smooth Parabolic Cap Multipliers and Endpoint Bounds for $C^2$ Planar Curves

Constructs a smooth, compactly supported base frequency bump `curveBaseSymbol M`, its Schwartz
inverse Fourier kernel `curveBaseKernel M`, and the parabolically transported $K$-adic cap
kernels `curveCapKernel` and convolution multipliers `curveCapOp`.

## Main declarations

* Base smooth bump and Schwartz kernel:
  `MeasureTheory.curveBaseBump`, `MeasureTheory.curveBaseScaleCLE`,
  `MeasureTheory.curveBaseSymbol`, `MeasureTheory.curveBaseKernel`,
  `MeasureTheory.curveBaseL1Norm`, `MeasureTheory.curveBaseL1NN`,
  `MeasureTheory.fourier_curveBaseKernel`.
* Parabolically transported $K$-adic cap kernels and multipliers:
  `MeasureTheory.curveCapKernel`, `MeasureTheory.curveCapOp`,
  `MeasureTheory.eLpNorm_curveCapKernel_one`, `MeasureTheory.fourier_curveCapKernel`,
  `MeasureTheory.eLpNorm_curveCapOp_le`, `MeasureTheory.isCurvePacket_curveCapOp`,
  `MeasureTheory.curveCapOp_eq_self`.
* Endpoint bounds on simple-function families:
  `MeasureTheory.eLpNorm_sum_curveCapOp_two_le`,
  `MeasureTheory.curveCapOverlap`,
  `MeasureTheory.eLpNorm_sum_curveCapOp_six_le`.

## Source correspondence

*
  `MeasureTheory.curveBaseSymbol`, `MeasureTheory.curveBaseKernel`,
  `MeasureTheory.curveCapKernel`, `MeasureTheory.curveCapOp`,
  `MeasureTheory.eLpNorm_sum_curveCapOp_two_le`,
  `MeasureTheory.eLpNorm_sum_curveCapOp_six_le`
*
  `MeasureTheory.curveBaseBump`, `MeasureTheory.curveBaseScaleCLE`,
  `MeasureTheory.curveBaseSymbol`, `MeasureTheory.curveBaseKernel`,
  `MeasureTheory.curveBaseL1Norm`, `MeasureTheory.curveCapKernel`,
  `MeasureTheory.curveCapOp`, `MeasureTheory.eLpNorm_curveCapKernel_one`,
  `MeasureTheory.fourier_curveCapKernel`
*
  `MeasureTheory.eLpNorm_curveCapOp_le`, `MeasureTheory.isCurvePacket_curveCapOp`,
  `MeasureTheory.curveCapOp_eq_self`, `MeasureTheory.eLpNorm_sum_curveCapOp_two_le`,
  `MeasureTheory.curveCapOverlap`, `MeasureTheory.eLpNorm_sum_curveCapOp_six_le`
-/

@[expose] public section

open Set Function Filter MeasureTheory
open scoped ENNReal NNReal FourierTransform ContDiff SchwartzMap Convolution InnerProductSpace

namespace MeasureTheory

/-! ### Base Smooth Bump and Schwartz Kernel -/

section BaseMultiplier

/-- Smooth radial bump on $\mathbb{R}^2$ equal to $1$ on $\overline{B(0, 2)}$ and supported in
$B(0, 3)$. -/
noncomputable def curveBaseBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) where
  rIn := 2
  rOut := 3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Inner plateau radius of `curveBaseBump`, equal to $2$. -/
@[simp]
lemma curveBaseBump_rIn : curveBaseBump.rIn = 2 := rfl

/-- Outer support radius of `curveBaseBump`, equal to $3$. -/
@[simp]
lemma curveBaseBump_rOut : curveBaseBump.rOut = 3 := rfl

/-- Anisotropic vertical rescaling $(u, v) \mapsto (u, v / (M_+ / 2 + 1))$ on $\mathbb{R}^2$. -/
noncomputable def curveBaseScaleCLE (M : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let α : ℝ := max M 0 / 2 + 1
  have hα : α ≠ 0 := by positivity
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ζ ↦ WithLp.toLp 2 ![ζ 0, ζ 1 / α]
      invFun := fun ζ ↦ WithLp.toLp 2 ![ζ 0, α * ζ 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_div]
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [mul_div_assoc]
      left_inv := fun x ↦ by
        ext i; fin_cases i
        · simp
        · simp [mul_div_cancel₀ _ hα]
      right_inv := fun x ↦ by
        ext i; fin_cases i
        · simp
        · simp [mul_div_cancel_left₀ _ hα] }

/-- First-coordinate evaluation of the anisotropic rescaling `curveBaseScaleCLE`. -/
@[simp]
lemma curveBaseScaleCLE_apply_zero (M : ℝ) (ζ : EuclideanSpace ℝ (Fin 2)) :
    curveBaseScaleCLE M ζ 0 = ζ 0 := rfl

/-- Second-coordinate evaluation of the anisotropic rescaling `curveBaseScaleCLE`. -/
@[simp]
lemma curveBaseScaleCLE_apply_one (M : ℝ) (ζ : EuclideanSpace ℝ (Fin 2)) :
    curveBaseScaleCLE M ζ 1 = ζ 1 / (max M 0 / 2 + 1) := rfl

/-- Smooth compactly supported base frequency symbol equal to $1$ on
$[-1, 1] \times [-(M_+ / 2 + 1), M_+ / 2 + 1]$ and vanishing outside
$[-3, 3] \times [-3 (M_+ / 2 + 1), 3 (M_+ / 2 + 1)]$. -/
noncomputable def curveBaseSymbol (M : ℝ) (ζ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((curveBaseBump (curveBaseScaleCLE M ζ) : ℝ) : ℂ)

/-- Definitional unfolding of `curveBaseSymbol`. -/
lemma curveBaseSymbol_def (M : ℝ) (ζ : EuclideanSpace ℝ (Fin 2)) :
    curveBaseSymbol M ζ = ((curveBaseBump (curveBaseScaleCLE M ζ) : ℝ) : ℂ) := rfl

/-- The base frequency symbol `curveBaseSymbol M` has compact support on $\mathbb{R}^2$. -/
lemma hasCompactSupport_curveBaseSymbol (M : ℝ) :
    HasCompactSupport (curveBaseSymbol M) := by
  have h := (curveBaseBump.hasCompactSupport.comp_homeomorph
    (curveBaseScaleCLE M).toHomeomorph).comp_left Complex.ofReal_zero
  exact h

/-- The base frequency symbol `curveBaseSymbol M` is smooth ($C^\infty$) on $\mathbb{R}^2$. -/
lemma contDiff_curveBaseSymbol (M : ℝ) : ContDiff ℝ ∞ (curveBaseSymbol M) :=
  Complex.ofRealCLM.contDiff.comp
    ((curveBaseBump.contDiff (n := (⊤ : ℕ∞))).comp (curveBaseScaleCLE M).contDiff)

/-- Schwartz inverse Fourier kernel of `curveBaseSymbol M`. -/
noncomputable def curveBaseKernel (M : ℝ) : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
  𝓕⁻ ((hasCompactSupport_curveBaseSymbol M).toSchwartzMap (contDiff_curveBaseSymbol M))

/-- Definitional unfolding of `curveBaseKernel` as the inverse Fourier transform of
`curveBaseSymbol`. -/
lemma curveBaseKernel_def (M : ℝ) :
    curveBaseKernel M =
      𝓕⁻ ((hasCompactSupport_curveBaseSymbol M).toSchwartzMap (contDiff_curveBaseSymbol M)) := rfl

/-- $L^1(\mathbb{R}^2)$ norm of the base multiplier kernel `curveBaseKernel M`. -/
noncomputable def curveBaseL1Norm (M : ℝ) : ℝ≥0∞ :=
  eLpNorm (curveBaseKernel M : EuclideanSpace ℝ (Fin 2) → ℂ) 1 volume

/-- Definitional unfolding of `curveBaseL1Norm`. -/
lemma curveBaseL1Norm_def (M : ℝ) :
    curveBaseL1Norm M = eLpNorm (curveBaseKernel M : EuclideanSpace ℝ (Fin 2) → ℂ) 1 volume := rfl

/-- Strictly positive `ℝ≥0` upper bound on `curveBaseL1Norm M`. -/
noncomputable def curveBaseL1NN (M : ℝ) : ℝ≥0 :=
  max 1 (curveBaseL1Norm M).toNNReal

/-- Definitional unfolding of `curveBaseL1NN`. -/
lemma curveBaseL1NN_def (M : ℝ) :
    curveBaseL1NN M = max 1 (curveBaseL1Norm M).toNNReal := rfl

/-- Finiteness of the $L^1(\mathbb{R}^2)$ norm `curveBaseL1Norm M` of the Schwartz base kernel. -/
lemma curveBaseL1Norm_lt_top (M : ℝ) : curveBaseL1Norm M < ⊤ :=
  (memLp_one_iff_integrable.mpr (curveBaseKernel M).integrable).eLpNorm_lt_top

/-- Strict positivity of the finite upper bound `curveBaseL1NN M`. -/
lemma curveBaseL1NN_pos (M : ℝ) : (0 : ℝ≥0) < curveBaseL1NN M :=
  lt_of_lt_of_le zero_lt_one (le_max_left 1 _)

/-- Comparison bound `curveBaseL1Norm M ≤ (curveBaseL1NN M : ℝ≥0∞)`. -/
lemma curveBaseL1Norm_le_coe (M : ℝ) : curveBaseL1Norm M ≤ (curveBaseL1NN M : ℝ≥0∞) := by
  calc curveBaseL1Norm M = ((curveBaseL1Norm M).toNNReal : ℝ≥0∞) :=
        (ENNReal.coe_toNNReal (curveBaseL1Norm_lt_top M).ne).symm
    _ ≤ (curveBaseL1NN M : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (le_max_right 1 _)

/-- Fourier inversion identity recovering `curveBaseSymbol M` from `curveBaseKernel M`. -/
@[simp]
lemma fourier_curveBaseKernel (M : ℝ) (ζ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (curveBaseKernel M : EuclideanSpace ℝ (Fin 2) → ℂ) ζ = curveBaseSymbol M ζ := by
  rw [← SchwartzMap.fourier_coe]
  change (𝓕 (curveBaseKernel M) : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) ζ = curveBaseSymbol M ζ
  rw [curveBaseKernel_def, FourierTransform.fourier_fourierInv_eq]
  rfl

private lemma curveBaseSymbol_eq_one {M : ℝ} {ζ : EuclideanSpace ℝ (Fin 2)}
    (h0 : |ζ 0| ≤ 1) (h1 : |ζ 1| ≤ max M 0 / 2 + 1) :
    curveBaseSymbol M ζ = 1 := by
  have hα : (0 : ℝ) < max M 0 / 2 + 1 := by positivity
  have hmem : curveBaseScaleCLE M ζ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
      curveBaseBump.rIn := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖curveBaseScaleCLE M ζ‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, curveBaseScaleCLE_apply_zero,
        curveBaseScaleCLE_apply_one, Real.norm_eq_abs, Real.norm_eq_abs]
      have hs0 : |ζ 0| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (ζ 0)]
      have hd1 : |ζ 1 / (max M 0 / 2 + 1)| ≤ 1 := by
        rw [abs_div, abs_of_pos hα]
        exact (div_le_one hα).mpr h1
      have hs1 : |ζ 1 / (max M 0 / 2 + 1)| ^ 2 ≤ 1 := by
        nlinarith [abs_nonneg (ζ 1 / (max M 0 / 2 + 1))]
      nlinarith
    rw [curveBaseBump_rIn]
    nlinarith [norm_nonneg (curveBaseScaleCLE M ζ)]
  rw [curveBaseSymbol_def, curveBaseBump.one_of_mem_closedBall hmem, Complex.ofReal_one]

private lemma curveBaseSymbol_eq_zero_of_not_mem {M : ℝ} {ζ : EuclideanSpace ℝ (Fin 2)}
    (h : ¬ (|ζ 0| ≤ 3 ∧ |ζ 1| ≤ 3 * (max M 0 / 2 + 1))) :
    curveBaseSymbol M ζ = 0 := by
  have hα : (0 : ℝ) < max M 0 / 2 + 1 := by positivity
  by_contra hne
  apply h
  have hne' : curveBaseBump (curveBaseScaleCLE M ζ) ≠ 0 := fun h0 ↦
    hne (by rw [curveBaseSymbol_def, h0, Complex.ofReal_zero])
  have hmem : curveBaseScaleCLE M ζ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
    have hsupp := curveBaseBump.support_eq
    rw [curveBaseBump_rOut] at hsupp
    rw [← hsupp]
    exact hne'
  rw [Metric.mem_ball, dist_zero_right] at hmem
  have h0 : |ζ 0| ≤ 3 := by
    have := PiLp.norm_apply_le (curveBaseScaleCLE M ζ) 0
    rw [curveBaseScaleCLE_apply_zero, Real.norm_eq_abs] at this
    exact this.trans hmem.le
  have h1 : |ζ 1| ≤ 3 * (max M 0 / 2 + 1) := by
    have := PiLp.norm_apply_le (curveBaseScaleCLE M ζ) 1
    rw [curveBaseScaleCLE_apply_one, Real.norm_eq_abs, abs_div, abs_of_pos hα] at this
    exact (div_le_iff₀ hα).mp (this.trans hmem.le)
  exact ⟨h0, h1⟩

private lemma bddAbove_range_norm_curveBaseKernel (M : ℝ) :
    BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖curveBaseKernel M x‖) := by
  obtain ⟨C, hC⟩ := (curveBaseKernel M).decay' 0 0
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx := hC x
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hx
  exact hx

end BaseMultiplier

/-! ### Parabolically Transported $K$-adic Cap Kernel and Multiplier -/

section CapMultiplier

private lemma parabolicCLE_symm_det (s σ : ℝ) (hσ : σ ≠ 0) :
    (parabolicCLE s σ hσ).symm.toLinearEquiv.toLinearMap.det = σ ^ 3 := by
  have hmul : (parabolicCLE s σ hσ).symm.toLinearEquiv.toLinearMap.det *
      (parabolicCLE s σ hσ).toLinearEquiv.toLinearMap.det = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : (parabolicCLE s σ hσ).symm.toLinearEquiv.toLinearMap.comp
        (parabolicCLE s σ hσ).toLinearEquiv.toLinearMap = LinearMap.id := by
      ext x i
      simp
    rw [hcomp, LinearMap.det_id]
  rw [parabolicCLE_det s σ hσ] at hmul
  have h3 : σ ^ 3 ≠ 0 := pow_ne_zero 3 hσ
  calc (parabolicCLE s σ hσ).symm.toLinearEquiv.toLinearMap.det
      = (parabolicCLE s σ hσ).symm.toLinearEquiv.toLinearMap.det * (σ ^ 3)⁻¹ * σ ^ 3 := by
        rw [mul_assoc, inv_mul_cancel₀ h3, mul_one]
    _ = 1 * σ ^ 3 := by rw [hmul]
    _ = σ ^ 3 := one_mul _

private lemma parabolicCLE_adjoint (s σ : ℝ) (hσ : σ ≠ 0) (ζ : EuclideanSpace ℝ (Fin 2)) :
    ContinuousLinearMap.adjoint (parabolicCLE s σ hσ : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ζ =
      WithLp.toLp 2 ![σ⁻¹ * ζ 0, (σ ^ 2)⁻¹ * (ζ 1 - s * ζ 0)] := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    ContinuousLinearEquiv.coe_coe, parabolicCLE_apply_zero, parabolicCLE_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma map_parabolicCLE_symm_volume (s σ : ℝ) (hσ : σ ≠ 0) :
    Measure.map (parabolicCLE s σ hσ).symm (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal |σ ^ 3|⁻¹ • volume := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (f := (parabolicCLE s σ hσ).symm.toLinearEquiv.toLinearMap)
    (by rw [parabolicCLE_symm_det]; exact pow_ne_zero 3 hσ)
  rw [parabolicCLE_symm_det] at h
  simpa using h

/-- Parabolically transported $L^1$-normalized kernel for the $j$-th $K$-adic cap along $\eta$. -/
noncomputable def curveCapKernel (M : ℝ) (η : ℝ → ℝ) (K n : ℕ) (hK : 1 ≤ K)
    (j : Fin (K ^ n)) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  let m : ℝ := kAdicMid K n j
  let σ : ℝ := ((K : ℝ) ^ n)⁻¹
  let hσ : σ ≠ 0 := inv_ne_zero (pow_ne_zero n (by exact_mod_cast (by omega : K ≠ 0)))
  |σ ^ 3| • (𝐞 ⟪x, WithLp.toLp 2 ![m, η m]⟫_ℝ •
    (curveBaseKernel M) ((parabolicCLE (deriv η m) σ hσ).symm x))

/-- Definitional unfolding of the parabolically transported cap kernel `curveCapKernel`. -/
lemma curveCapKernel_def (M : ℝ) (η : ℝ → ℝ) (K n : ℕ) (hK : 1 ≤ K)
    (j : Fin (K ^ n)) (x : EuclideanSpace ℝ (Fin 2)) :
    curveCapKernel M η K n hK j x =
      let m : ℝ := kAdicMid K n j
      let σ : ℝ := ((K : ℝ) ^ n)⁻¹
      let hσ : σ ≠ 0 := inv_ne_zero (pow_ne_zero n (by exact_mod_cast (by omega : K ≠ 0)))
      |σ ^ 3| • (𝐞 ⟪x, WithLp.toLp 2 ![m, η m]⟫_ℝ •
        (curveBaseKernel M) ((parabolicCLE (deriv η m) σ hσ).symm x)) := rfl

/-- Convolution multiplier operator associated with the $j$-th $K$-adic cap kernel. -/
noncomputable def curveCapOp (M : ℝ) (η : ℝ → ℝ) (K n : ℕ) (hK : 1 ≤ K)
    (j : Fin (K ^ n)) (g : EuclideanSpace ℝ (Fin 2) → ℂ) : EuclideanSpace ℝ (Fin 2) → ℂ :=
  curveCapKernel M η K n hK j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g

/-- Definitional unfolding of `curveCapOp` as convolution against `curveCapKernel`. -/
lemma curveCapOp_def (M : ℝ) (η : ℝ → ℝ) (K n : ℕ) (hK : 1 ≤ K)
    (j : Fin (K ^ n)) (g : EuclideanSpace ℝ (Fin 2) → ℂ) :
    curveCapOp M η K n hK j g =
      curveCapKernel M η K n hK j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g := rfl

/-- Continuity of the parabolically transported cap kernel `curveCapKernel`. -/
lemma continuous_curveCapKernel (M : ℝ) (η : ℝ → ℝ) (K n : ℕ) (hK : 1 ≤ K) (j : Fin (K ^ n)) :
    Continuous (curveCapKernel M η K n hK j) := by
  let m : ℝ := kAdicMid K n j
  let σ : ℝ := ((K : ℝ) ^ n)⁻¹
  let hσ : σ ≠ 0 := inv_ne_zero (pow_ne_zero n (by exact_mod_cast (by omega : K ≠ 0)))
  let A := (parabolicCLE (deriv η m) σ hσ).symm
  have hchar : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      𝐞 ⟪x, WithLp.toLp 2 ![m, η m]⟫_ℝ :=
    Real.continuous_fourierChar.comp (Continuous.inner continuous_id continuous_const)
  exact (continuous_const (y := |σ ^ 3|)).smul
    (hchar.smul ((curveBaseKernel M).continuous.comp A.continuous))

/-- Uniform boundedness of the pointwise norm of `curveCapKernel`. -/
lemma bddAbove_range_norm_curveCapKernel (M : ℝ) (η : ℝ → ℝ) (K n : ℕ) (hK : 1 ≤ K)
    (j : Fin (K ^ n)) :
    BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖curveCapKernel M η K n hK j x‖) := by
  obtain ⟨C, hC⟩ := bddAbove_range_norm_curveBaseKernel M
  let σ : ℝ := ((K : ℝ) ^ n)⁻¹
  refine ⟨|σ ^ 3| * C, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [curveCapKernel_def]
  simp only [norm_smul, Real.norm_eq_abs, abs_abs, Circle.norm_smul]
  exact mul_le_mul_of_nonneg_left (hC ⟨_, rfl⟩) (abs_nonneg _)

/-- Exact scale-invariant $L^1$ norm of `curveCapKernel`. -/
@[simp]
theorem eLpNorm_curveCapKernel_one (M : ℝ) (η : ℝ → ℝ) (K n : ℕ) (hK : 1 ≤ K)
    (j : Fin (K ^ n)) :
    eLpNorm (curveCapKernel M η K n hK j) 1 volume = curveBaseL1Norm M := by
  let m : ℝ := kAdicMid K n j
  let σ : ℝ := ((K : ℝ) ^ n)⁻¹
  let hσ : σ ≠ 0 := inv_ne_zero (pow_ne_zero n (by exact_mod_cast (by omega : K ≠ 0)))
  let A := (parabolicCLE (deriv η m) σ hσ).symm
  have hσ3_pos : 0 < |σ ^ 3| := abs_pos.mpr (pow_ne_zero 3 hσ)
  let baseComp : EuclideanSpace ℝ (Fin 2) → ℂ :=
    (curveBaseKernel M : EuclideanSpace ℝ (Fin 2) → ℂ) ∘ A
  have hnorm : eLpNorm (curveCapKernel M η K n hK j) 1 volume =
      eLpNorm (|σ ^ 3| • baseComp) 1 volume := by
    refine eLpNorm_congr_norm_ae (continuous_curveCapKernel M η K n hK j).aestronglyMeasurable
      (continuous_const.smul
        ((curveBaseKernel M).continuous.comp A.continuous)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    simp [curveCapKernel_def, baseComp, A, m, σ]
  rw [hnorm, eLpNorm_const_smul]
  have hc0 : ENNReal.ofReal |σ ^ 3|⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hσ3_pos)).ne'
  have hmap : Measure.map A.toHomeomorph.toMeasurableEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) = ENNReal.ofReal |σ ^ 3|⁻¹ • volume :=
    map_parabolicCLE_symm_volume (deriv η m) σ hσ
  have hcomp := eLpNorm_comp_measurableEquiv_of_map_eq_smul
    A.toHomeomorph.toMeasurableEquiv hc0 ENNReal.ofReal_ne_top hmap 1
    (curveBaseKernel M : EuclideanSpace ℝ (Fin 2) → ℂ)
  rw [show eLpNorm baseComp 1 volume =
      (ENNReal.ofReal |σ ^ 3|⁻¹) ^ (1 / (1 : ℝ≥0∞).toReal) *
        eLpNorm (curveBaseKernel M : EuclideanSpace ℝ (Fin 2) → ℂ) 1 volume from hcomp,
    ENNReal.toReal_one, div_one, ENNReal.rpow_one, ← mul_assoc,
    show ‖|σ ^ 3|‖ₑ = ENNReal.ofReal |σ ^ 3| by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_abs],
    ENNReal.ofReal_inv_of_pos hσ3_pos,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hσ3_pos).ne' ENNReal.ofReal_ne_top, one_mul,
    curveBaseL1Norm_def]

/-- Integrability of the parabolically transported cap kernel `curveCapKernel` on
$\mathbb{R}^2$. -/
lemma integrable_curveCapKernel (M : ℝ) (η : ℝ → ℝ) (K n : ℕ) (hK : 1 ≤ K) (j : Fin (K ^ n)) :
    Integrable (curveCapKernel M η K n hK j) volume := by
  rw [← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_ne_zero one_ne_zero,
    eLpNorm_curveCapKernel_one]
  exact curveBaseL1Norm_lt_top M

/-- Exact Fourier transform of `curveCapKernel` in parabolic frequency coordinates around
$(m, \eta(m))$. -/
theorem fourier_curveCapKernel (M : ℝ) (η : ℝ → ℝ) (K n : ℕ) (hK : 1 ≤ K)
    (j : Fin (K ^ n)) (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (curveCapKernel M η K n hK j) ξ =
      curveBaseSymbol M (WithLp.toLp 2
        ![(K : ℝ) ^ n * (ξ 0 - kAdicMid K n j),
          (K : ℝ) ^ (2 * n) * (ξ 1 - η (kAdicMid K n j) -
            deriv η (kAdicMid K n j) * (ξ 0 - kAdicMid K n j))]) := by
  let m : ℝ := kAdicMid K n j
  let σ : ℝ := ((K : ℝ) ^ n)⁻¹
  let hσ : σ ≠ 0 := inv_ne_zero (pow_ne_zero n (by exact_mod_cast (by omega : K ≠ 0)))
  let ξ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![m, η m]
  let A := (parabolicCLE (deriv η m) σ hσ).symm
  have hfun : curveCapKernel M η K n hK j =
      fun x ↦ 𝐞 ⟪x, ξ₀⟫_ℝ • (|σ ^ 3| • (curveBaseKernel M) (A x)) := by
    ext x
    rw [curveCapKernel_def, smul_comm]
  rw [hfun, TauCeti.fourier_fourierChar_smul]
  have hsmul : 𝓕 (fun x ↦ |σ ^ 3| • (curveBaseKernel M : EuclideanSpace ℝ (Fin 2) → ℂ) (A x))
      (ξ - ξ₀) = |σ ^ 3| • 𝓕 ((curveBaseKernel M : EuclideanSpace ℝ (Fin 2) → ℂ) ∘ A) (ξ - ξ₀) := by
    simp only [Real.fourier_eq, Function.comp_apply]
    simp_rw [smul_comm (𝐞 (-⟪_, ξ - ξ₀⟫_ℝ)) |σ ^ 3|]
    exact integral_smul |σ ^ 3| _
  rw [hsmul, A.fourier_comp]
  have hdet : |A.toLinearEquiv.toLinearMap.det| = |σ ^ 3| := by
    rw [parabolicCLE_symm_det]
  rw [hdet, smul_smul, mul_inv_cancel₀ (abs_ne_zero.mpr (pow_ne_zero 3 hσ)), one_smul,
    ContinuousLinearEquiv.symm_symm, parabolicCLE_adjoint, fourier_curveBaseKernel]
  congr 1
  ext i
  fin_cases i
  · simp [σ, ξ₀, m]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.sub_apply, ξ₀, m, σ]
    rw [inv_pow, inv_inv, ← pow_mul, mul_comm n 2]
    simp only [inv_inv]

/-- Young's $L^p$ inequality for `curveCapOp` ($1 \le p \le \infty$). -/
theorem eLpNorm_curveCapOp_le (M : ℝ) (η : ℝ → ℝ) (K n : ℕ) (hK : 1 ≤ K) (j : Fin (K ^ n))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (curveCapOp M η K n hK j g) p volume ≤ curveBaseL1Norm M * eLpNorm g p volume := by
  rw [curveCapOp_def]
  have h := eLpNorm_convolution_le (ContinuousLinearMap.mul ℂ ℂ)
    (continuous_curveCapKernel M η K n hK j).aestronglyMeasurable hg hp
  have hmul : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1 := by
    rw [← ENNReal.ofReal_one, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
  rw [eLpNorm_curveCapKernel_one] at h
  calc eLpNorm (curveCapKernel M η K n hK j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) p volume
      ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * curveBaseL1Norm M * eLpNorm g p volume := h
    _ ≤ 1 * curveBaseL1Norm M * eLpNorm g p volume := by gcongr
    _ = curveBaseL1Norm M * eLpNorm g p volume := by rw [one_mul]

/-- Every integrable input is mapped by `curveCapOp` to a curve packet localized to the $3$-dilate
interval of the $j$-th $K$-adic cap and vertical thickness $(6 M + 3) / K^{2n}$. -/
theorem isCurvePacket_curveCapOp {c_eta M : ℝ} {η : ℝ → ℝ} (hη : IsCurvedPhase η c_eta M)
    (hc : 0 ≤ c_eta) (hM : 0 ≤ M) {K n : ℕ} (hK : 1 ≤ K) (j : Fin (K ^ n))
    {g : EuclideanSpace ℝ (Fin 2) → ℂ} (hg : Integrable g volume) :
    IsCurvePacket
      (curveNbhd η ((6 * M + 3) / (K : ℝ) ^ (2 * n))
        (Icc (kAdicMid K n j - 3 / (K : ℝ) ^ n) (kAdicMid K n j + 3 / (K : ℝ) ^ n)))
      (curveCapOp M η K n hK j g) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKn : (0 : ℝ) < (K : ℝ) ^ n := pow_pos hKpos n
  have hK2n : (0 : ℝ) < (K : ℝ) ^ (2 * n) := pow_pos hKpos (2 * n)
  have hcont : Continuous (curveCapOp M η K n hK j g) :=
    (bddAbove_range_norm_curveCapKernel M η K n hK j).continuous_convolution_left_of_integrable
      (ContinuousLinearMap.mul ℂ ℂ) (continuous_curveCapKernel M η K n hK j) hg
  have hint : Integrable (curveCapOp M η K n hK j g) volume :=
    (integrable_curveCapKernel M η K n hK j).integrable_convolution
      (ContinuousLinearMap.mul ℂ ℂ) hg
  refine ⟨hcont, hint, fun ξ hξ ↦ ?_⟩
  rw [curveCapOp_def, Real.fourier_mul_convolution_eq (integrable_curveCapKernel M η K n hK j) hg,
    fourier_curveCapKernel]
  have hzero : curveBaseSymbol M (WithLp.toLp 2
      ![(K : ℝ) ^ n * (ξ 0 - kAdicMid K n j),
        (K : ℝ) ^ (2 * n) * (ξ 1 - η (kAdicMid K n j) -
          deriv η (kAdicMid K n j) * (ξ 0 - kAdicMid K n j))]) = 0 := by
    refine curveBaseSymbol_eq_zero_of_not_mem fun ⟨h0, h1⟩ ↦ hξ ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, max_eq_left hM] at h0 h1
    rw [abs_mul, abs_of_pos hKn] at h0
    rw [abs_mul, abs_of_pos hK2n] at h1
    have hdx : |ξ 0 - kAdicMid K n j| ≤ 3 / (K : ℝ) ^ n := (le_div_iff₀' hKn).mpr h0
    have hmemI : ξ 0 ∈ Icc (kAdicMid K n j - 3 / (K : ℝ) ^ n)
        (kAdicMid K n j + 3 / (K : ℝ) ^ n) := by
      rw [abs_le] at hdx
      exact ⟨by linarith, by linarith⟩
    have hrem : |ξ 1 - η (kAdicMid K n j) - deriv η (kAdicMid K n j) * (ξ 0 - kAdicMid K n j)| ≤
        3 * (M / 2 + 1) / (K : ℝ) ^ (2 * n) := (le_div_iff₀' hK2n).mpr h1
    have htay := hη.abs_taylor_sub_le hc (kAdicMid K n j) (ξ 0)
    have hsq : (ξ 0 - kAdicMid K n j) ^ 2 ≤ 9 / (K : ℝ) ^ (2 * n) := by
      calc (ξ 0 - kAdicMid K n j) ^ 2 = |ξ 0 - kAdicMid K n j| ^ 2 := (sq_abs _).symm
        _ ≤ (3 / (K : ℝ) ^ n) ^ 2 := by nlinarith [abs_nonneg (ξ 0 - kAdicMid K n j)]
        _ = 9 / (K : ℝ) ^ (2 * n) := by rw [div_pow, ← pow_mul, mul_comm n 2]; norm_num
    have hdiff : ξ 1 - η (ξ 0) =
        (ξ 1 - η (kAdicMid K n j) - deriv η (kAdicMid K n j) * (ξ 0 - kAdicMid K n j)) -
          (η (ξ 0) - η (kAdicMid K n j) - deriv η (kAdicMid K n j) * (ξ 0 - kAdicMid K n j)) := by
      ring
    have hvert : |ξ 1 - η (ξ 0)| ≤ (6 * M + 3) / (K : ℝ) ^ (2 * n) := by
      calc |ξ 1 - η (ξ 0)|
          ≤ |ξ 1 - η (kAdicMid K n j) - deriv η (kAdicMid K n j) * (ξ 0 - kAdicMid K n j)| +
              |η (ξ 0) - η (kAdicMid K n j) - deriv η (kAdicMid K n j) * (ξ 0 - kAdicMid K n j)| :=
            by rw [hdiff]; exact abs_sub _ _
        _ ≤ 3 * (M / 2 + 1) / (K : ℝ) ^ (2 * n) + (M / 2) * (9 / (K : ℝ) ^ (2 * n)) :=
            add_le_add hrem (htay.trans (mul_le_mul_of_nonneg_left hsq (by linarith)))
        _ = (6 * M + 3) / (K : ℝ) ^ (2 * n) := by ring
    exact ⟨hmemI, hvert⟩
  rw [hzero, zero_mul]

/-- Exact reproduction: `curveCapOp` acts as the identity on any curve packet supported in the
$j$-th $K$-adic cap neighborhood. -/
theorem curveCapOp_eq_self {c_eta M : ℝ} {η : ℝ → ℝ} (hη : IsCurvedPhase η c_eta M)
    (hc : 0 ≤ c_eta) (hM : 0 ≤ M) {K n : ℕ} (hK : 1 ≤ K) (j : Fin (K ^ n))
    {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : IsCurvePacket (curveNbhd η ((K : ℝ) ^ (2 * n))⁻¹ (kAdicInterval K n j)) f) :
    curveCapOp M η K n hK j f = f := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKn : (0 : ℝ) < (K : ℝ) ^ n := pow_pos hKpos n
  have hK2n : (0 : ℝ) < (K : ℝ) ^ (2 * n) := pow_pos hKpos (2 * n)
  have hop := isCurvePacket_curveCapOp hη hc hM hK j hf.2.1
  have hdiff_zero : curveCapOp M η K n hK j f - f = 0 := by
    refine (hop.1.sub hf.1).eq_zero_of_fourier_eq_zero (hop.2.1.sub hf.2.1) ?_
    ext ξ
    have hsub : 𝓕 (curveCapOp M η K n hK j f - f) ξ =
        𝓕 (curveCapOp M η K n hK j f) ξ - 𝓕 f ξ := by
      simp only [Real.fourier_eq, Pi.sub_apply, smul_sub]
      exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hop.2.1)
        ((Real.fourierIntegral_convergent_iff ξ).2 hf.2.1)
    rw [hsub, Pi.zero_apply, curveCapOp_def,
      Real.fourier_mul_convolution_eq (integrable_curveCapKernel M η K n hK j) hf.2.1,
      fourier_curveCapKernel]
    by_cases hmem : ξ ∈ curveNbhd η ((K : ℝ) ^ (2 * n))⁻¹ (kAdicInterval K n j)
    · rw [mem_curveNbhd_iff] at hmem
      have hdx : |ξ 0 - kAdicMid K n j| ≤ ((K : ℝ) ^ n)⁻¹ := abs_sub_kAdicMid_le hK hmem.1
      have h0 : |(K : ℝ) ^ n * (ξ 0 - kAdicMid K n j)| ≤ 1 := by
        rw [abs_mul, abs_of_pos hKn]
        calc (K : ℝ) ^ n * |ξ 0 - kAdicMid K n j| ≤ (K : ℝ) ^ n * ((K : ℝ) ^ n)⁻¹ :=
              mul_le_mul_of_nonneg_left hdx hKn.le
          _ = 1 := mul_inv_cancel₀ hKn.ne'
      have htay := hη.abs_taylor_sub_le hc (kAdicMid K n j) (ξ 0)
      have hsq : (ξ 0 - kAdicMid K n j) ^ 2 ≤ ((K : ℝ) ^ (2 * n))⁻¹ := by
        calc (ξ 0 - kAdicMid K n j) ^ 2 = |ξ 0 - kAdicMid K n j| ^ 2 := (sq_abs _).symm
          _ ≤ (((K : ℝ) ^ n)⁻¹) ^ 2 := by nlinarith [abs_nonneg (ξ 0 - kAdicMid K n j)]
          _ = ((K : ℝ) ^ (2 * n))⁻¹ := by rw [inv_pow, ← pow_mul, mul_comm n 2]
      have hdecomp : ξ 1 - η (kAdicMid K n j) - deriv η (kAdicMid K n j) * (ξ 0 - kAdicMid K n j) =
          (ξ 1 - η (ξ 0)) +
            (η (ξ 0) - η (kAdicMid K n j) - deriv η (kAdicMid K n j) * (ξ 0 - kAdicMid K n j)) := by
        ring
      have h1 : |(K : ℝ) ^ (2 * n) * (ξ 1 - η (kAdicMid K n j) -
          deriv η (kAdicMid K n j) * (ξ 0 - kAdicMid K n j))| ≤ max M 0 / 2 + 1 := by
        rw [abs_mul, abs_of_pos hK2n, max_eq_left hM]
        have hrem : |ξ 1 - η (kAdicMid K n j) -
            deriv η (kAdicMid K n j) * (ξ 0 - kAdicMid K n j)| ≤
            (M / 2 + 1) * ((K : ℝ) ^ (2 * n))⁻¹ := by
          calc |ξ 1 - η (kAdicMid K n j) - deriv η (kAdicMid K n j) * (ξ 0 - kAdicMid K n j)|
              ≤ |ξ 1 - η (ξ 0)| +
                  |η (ξ 0) - η (kAdicMid K n j) -
                    deriv η (kAdicMid K n j) * (ξ 0 - kAdicMid K n j)| := by
                rw [hdecomp]; exact abs_add_le _ _
            _ ≤ ((K : ℝ) ^ (2 * n))⁻¹ + (M / 2) * ((K : ℝ) ^ (2 * n))⁻¹ :=
                add_le_add hmem.2 (htay.trans (mul_le_mul_of_nonneg_left hsq (by linarith)))
            _ = (M / 2 + 1) * ((K : ℝ) ^ (2 * n))⁻¹ := by ring
        calc (K : ℝ) ^ (2 * n) *
              |ξ 1 - η (kAdicMid K n j) - deriv η (kAdicMid K n j) * (ξ 0 - kAdicMid K n j)|
            ≤ (K : ℝ) ^ (2 * n) * ((M / 2 + 1) * ((K : ℝ) ^ (2 * n))⁻¹) :=
              mul_le_mul_of_nonneg_left hrem hK2n.le
          _ = M / 2 + 1 := by field_simp [hK2n.ne']
      rw [curveBaseSymbol_eq_one (by simpa using h0) (by simpa using h1), one_mul, sub_self]
    · rw [hf.2.2 ξ hmem, mul_zero, sub_self]
  exact sub_eq_zero.mp hdiff_zero

/-- The cap multiplier `curveCapOp` maps the zero function to zero. -/
lemma curveCapOp_zero (M : ℝ) (η : ℝ → ℝ) (K n : ℕ) (hK : 1 ≤ K) (j : Fin (K ^ n)) :
    curveCapOp M η K n hK j 0 = 0 := by
  ext x
  simp [curveCapOp_def, convolution]

/-- Complex scalar homogeneity of the cap multiplier `curveCapOp`. -/
lemma curveCapOp_smul (M : ℝ) (η : ℝ → ℝ) (K n : ℕ) (hK : 1 ≤ K) (j : Fin (K ^ n))
    (c : ℂ) (g : EuclideanSpace ℝ (Fin 2) → ℂ) :
    curveCapOp M η K n hK j (c • g) = c • curveCapOp M η K n hK j g := by
  ext x
  simp only [curveCapOp_def, convolution, Pi.smul_apply, ContinuousLinearMap.mul_apply',
    smul_eq_mul, mul_left_comm _ c]
  exact integral_const_mul c _

/-- Additivity of the cap multiplier `curveCapOp` on integrable inputs. -/
lemma curveCapOp_add (M : ℝ) (η : ℝ → ℝ) (K n : ℕ) (hK : 1 ≤ K) (j : Fin (K ^ n))
    {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ} (hg₁ : Integrable g₁ volume)
    (hg₂ : Integrable g₂ volume) :
    curveCapOp M η K n hK j (g₁ + g₂) =
      curveCapOp M η K n hK j g₁ + curveCapOp M η K n hK j g₂ := by
  obtain ⟨C, hC⟩ := bddAbove_range_norm_curveCapKernel M η K n hK j
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ⟨0, rfl⟩)
  have hprod : ∀ {g : EuclideanSpace ℝ (Fin 2) → ℂ} (hg : Integrable g volume)
      (x : EuclideanSpace ℝ (Fin 2)),
      Integrable (fun t ↦ curveCapKernel M η K n hK j t * g (x - t)) volume := fun {g} hg x ↦ by
    refine ((hg.comp_sub_left x).norm.const_mul C).mono
      ((continuous_curveCapKernel M η K n hK j).aestronglyMeasurable.mul
        (hg.comp_sub_left x).aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hC0 (norm_nonneg _)), norm_mul]
    exact mul_le_mul_of_nonneg_right (hC ⟨t, rfl⟩) (norm_nonneg _)
  ext x
  simp only [curveCapOp_def, convolution, Pi.add_apply, ContinuousLinearMap.mul_apply', mul_add]
  exact integral_add (hprod hg₁ x) (hprod hg₂ x)

/-- Subtraction preservation of the cap multiplier `curveCapOp` on integrable inputs. -/
lemma curveCapOp_sub (M : ℝ) (η : ℝ → ℝ) (K n : ℕ) (hK : 1 ≤ K) (j : Fin (K ^ n))
    {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ} (hg₁ : Integrable g₁ volume)
    (hg₂ : Integrable g₂ volume) :
    curveCapOp M η K n hK j (g₁ - g₂) =
      curveCapOp M η K n hK j g₁ - curveCapOp M η K n hK j g₂ := by
  have hneg : g₁ - g₂ = g₁ + (-1 : ℂ) • g₂ := by ext x; simp [sub_eq_add_neg]
  rw [hneg, curveCapOp_add M η K n hK j hg₁ (hg₂.smul (-1)), curveCapOp_smul]
  ext x; simp [sub_eq_add_neg]

end CapMultiplier

/-! ### Endpoint Bounds on Simple-Function Families -/

section EndpointBounds

private lemma finsetLpMixedNorm_two_le_of_mul {ι : Type*} (s : Finset ι) {p : ℝ≥0∞}
    {C : ℝ≥0∞} {f g : ι → EuclideanSpace ℝ (Fin 2) → ℂ}
    (hfg : ∀ i ∈ s, eLpNorm (f i) p volume ≤ C * eLpNorm (g i) p volume) :
    finsetLpMixedNorm s 2 p f volume ≤ C * finsetLpMixedNorm s 2 p g volume := by
  rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
    finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
    show (2 : ℝ≥0∞).toReal = 2 by simp]
  calc (∑ i ∈ s, eLpNorm (f i) p volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
      ≤ (∑ i ∈ s, (C * eLpNorm (g i) p volume) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i hi ↦ ?_) (by positivity)
        exact ENNReal.rpow_le_rpow (hfg i hi) (by positivity)
    _ = (∑ i ∈ s, C ^ (2 : ℝ) * eLpNorm (g i) p volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = C * (∑ i ∈ s, eLpNorm (g i) p volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]

/-- **$\ell^2(L^2) \to L^2$ endpoint bound** for the summed parabolic cap multiplier on simple
families, proved by splitting `Fin (K ^ n)` into $4$ residue classes modulo $4$ with pairwise
disjoint $3$-dilated $K$-adic intervals. -/
theorem eLpNorm_sum_curveCapOp_two_le {c_eta M : ℝ} {η : ℝ → ℝ} (hη : IsCurvedPhase η c_eta M)
    (hc : 0 < c_eta) (hM : 0 ≤ M) {K n : ℕ} (hK : 1 ≤ K)
    (g : Fin (K ^ n) → SimpleFunc (EuclideanSpace ℝ (Fin 2)) ℂ) :
    eLpNorm (∑ j : Fin (K ^ n), curveCapOp M η K n hK j (g j)) 2 volume ≤
      ((4 * curveBaseL1NN M : ℝ≥0) : ℝ≥0∞) *
        finsetLpMixedNorm Finset.univ 2 2
          (fun j ↦ (g j : EuclideanSpace ℝ (Fin 2) → ℂ)) volume := by
  classical
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKn : (0 : ℝ) < (K : ℝ) ^ n := pow_pos hKpos n
  by_cases htop : finsetLpMixedNorm Finset.univ 2 2
      (fun j ↦ (g j : EuclideanSpace ℝ (Fin 2) → ℂ)) volume = ⊤
  · rw [htop, ENNReal.mul_top]
    · exact le_top
    · exact_mod_cast (mul_pos (by norm_num : (0 : ℝ≥0) < 4) (curveBaseL1NN_pos M)).ne'
  have hg_int : ∀ j : Fin (K ^ n), Integrable (g j : EuclideanSpace ℝ (Fin 2) → ℂ) volume := by
    intro j
    have hj_lt : eLpNorm (g j : EuclideanSpace ℝ (Fin 2) → ℂ) 2 volume < ⊤ := by
      have hle : eLpNorm (g j : EuclideanSpace ℝ (Fin 2) → ℂ) 2 volume ≤
          finsetLpMixedNorm Finset.univ 2 2
            (fun i ↦ (g i : EuclideanSpace ℝ (Fin 2) → ℂ)) volume := by
        rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
          show (2 : ℝ≥0∞).toReal = 2 by simp]
        calc eLpNorm (g j : EuclideanSpace ℝ (Fin 2) → ℂ) 2 volume
            = (eLpNorm (g j : EuclideanSpace ℝ (Fin 2) → ℂ) 2 volume ^ (2 : ℝ)) ^
                (1 / (2 : ℝ)) := by
              rw [← ENNReal.rpow_mul]; norm_num
          _ ≤ (∑ i : Fin (K ^ n),
                eLpNorm (g i : EuclideanSpace ℝ (Fin 2) → ℂ) 2 volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
              ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun i ↦
                eLpNorm (g i : EuclideanSpace ℝ (Fin 2) → ℂ) 2 volume ^ (2 : ℝ))
                (fun _ _ ↦ zero_le) (Finset.mem_univ j)) (by positivity)
      exact lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr htop)
    exact (SimpleFunc.memLp_iff_integrable ENNReal.ofNat_ne_top).mp
      ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr hj_lt)
  let I : Fin (K ^ n) → Set ℝ := fun j ↦
    Icc (kAdicMid K n j - 3 / (K : ℝ) ^ n) (kAdicMid K n j + 3 / (K : ℝ) ^ n)
  let S : Fin (K ^ n) → Set (EuclideanSpace ℝ (Fin 2)) := fun j ↦
    curveNbhd η ((6 * M + 3) / (K : ℝ) ^ (2 * n)) (I j)
  have hS_bdd : ∀ j, Bornology.IsBounded (S j) := fun j ↦
    isBounded_curveNbhd hη.1.continuous _ (Metric.isBounded_Icc _ _)
  have hop_pkt : ∀ j, IsCurvePacket (S j) (curveCapOp M η K n hK j (g j)) := fun j ↦
    isCurvePacket_curveCapOp hη hc.le hM hK j (hg_int j)
  let cls : Fin 4 → Finset (Fin (K ^ n)) := fun r ↦
    Finset.univ.filter fun j : Fin (K ^ n) ↦ j.val % 4 = r.val
  have hpart : (Finset.univ : Finset (Fin 4)).biUnion cls = Finset.univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cls, Finset.mem_filter]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨j.val % 4, Nat.mod_lt _ (by norm_num)⟩, rfl⟩⟩
  have hdisj_cls : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 4)) cls := by
    intro r₁ _ r₂ _ hne
    change Disjoint (cls r₁) (cls r₂)
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [cls, Finset.mem_filter] at hj₁ hj₂
    exact hne (Fin.ext (hj₁.2.symm.trans hj₂.2))
  have hsum_split : ∑ j : Fin (K ^ n), curveCapOp M η K n hK j (g j) =
      ∑ r : Fin 4, ∑ j ∈ cls r, curveCapOp M η K n hK j (g j) := by
    rw [← hpart, Finset.sum_biUnion hdisj_cls]
  have hcls_bound : ∀ r : Fin 4,
      eLpNorm (∑ j ∈ cls r, curveCapOp M η K n hK j (g j)) 2 volume ≤
        (curveBaseL1NN M : ℝ≥0∞) *
          finsetLpMixedNorm Finset.univ 2 2
            (fun j ↦ (g j : EuclideanSpace ℝ (Fin 2) → ℂ)) volume := by
    intro r
    have heq := eLpNorm_sum_eq_finsetLpMixedNorm_two_of_inner_eq_zero (𝕜 := ℂ) (s := cls r)
      (f := fun j ↦ curveCapOp M η K n hK j (g j))
      (fun j _ ↦ (hop_pkt j).memLp (hS_bdd j) (by norm_num))
      fun j₁ hj₁ j₂ hj₂ hne ↦ by
        simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have hdisjS : Disjoint (S j₂) (S j₁) := by
          rw [Set.disjoint_left]
          intro ξ h₂ h₁
          have hm₁ : |ξ 0 - kAdicMid K n j₁| ≤ 3 / (K : ℝ) ^ n := by
            rw [abs_le]; exact ⟨by linarith [h₁.1.1], by linarith [h₁.1.2]⟩
          have hm₂ : |ξ 0 - kAdicMid K n j₂| ≤ 3 / (K : ℝ) ^ n := by
            rw [abs_le]; exact ⟨by linarith [h₂.1.1], by linarith [h₂.1.2]⟩
          have hmid_le : |kAdicMid K n j₁ - kAdicMid K n j₂| ≤ 6 / (K : ℝ) ^ n := by
            calc |kAdicMid K n j₁ - kAdicMid K n j₂|
                = |(ξ 0 - kAdicMid K n j₂) - (ξ 0 - kAdicMid K n j₁)| := by ring_nf
              _ ≤ |ξ 0 - kAdicMid K n j₂| + |ξ 0 - kAdicMid K n j₁| := abs_sub _ _
              _ ≤ 3 / (K : ℝ) ^ n + 3 / (K : ℝ) ^ n := add_le_add hm₂ hm₁
              _ = 6 / (K : ℝ) ^ n := by ring
          have hgap_nat : 4 ≤ Int.natAbs ((j₁.val : ℤ) - (j₂.val : ℤ)) := by
            have hne_val : j₁.val ≠ j₂.val := fun h ↦ hne (Fin.ext h)
            omega
          have hgap_real : (4 : ℝ) ≤ |(j₁ : ℝ) - (j₂ : ℝ)| := by
            have hcast :
                |(j₁ : ℝ) - (j₂ : ℝ)| = (Int.natAbs ((j₁.val : ℤ) - (j₂.val : ℤ)) : ℝ) := by
              have hsub_z : ((j₁ : ℝ) - (j₂ : ℝ)) = (((j₁.val : ℤ) - (j₂.val : ℤ) : ℤ) : ℝ) := by
                push_cast; rfl
              rw [hsub_z, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            rw [hcast]
            exact_mod_cast hgap_nat
          have hmid_ge : 8 / (K : ℝ) ^ n ≤ |kAdicMid K n j₁ - kAdicMid K n j₂| := by
            have hdiff : kAdicMid K n j₁ - kAdicMid K n j₂ =
                2 * ((j₁ : ℝ) - (j₂ : ℝ)) / (K : ℝ) ^ n := by
              simp only [kAdicMid_def]; ring
            rw [hdiff, abs_div, abs_of_pos hKn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact div_le_div_of_nonneg_right (by linarith) hKn.le
          have h86 : (8 : ℝ) ≤ 6 := (div_le_div_iff_of_pos_right hKn).mp (hmid_ge.trans hmid_le)
          linarith
        have horth := (hop_pkt j₂).integral_mul_conj_eq_zero (hS_bdd j₂) (hS_bdd j₁)
          (hop_pkt j₁) hdisjS
        simpa only [RCLike.inner_apply, Complex.star_def, mul_comm] using horth
    rw [heq]
    calc finsetLpMixedNorm (cls r) 2 2 (fun j ↦ curveCapOp M η K n hK j (g j)) volume
        ≤ (curveBaseL1NN M : ℝ≥0∞) *
            finsetLpMixedNorm (cls r) 2 2
              (fun j ↦ (g j : EuclideanSpace ℝ (Fin 2) → ℂ)) volume :=
          finsetLpMixedNorm_two_le_of_mul (cls r) fun j _ ↦ by
            refine (eLpNorm_curveCapOp_le M η K n hK j (by norm_num)
              (g j).aestronglyMeasurable).trans ?_
            gcongr
            exact curveBaseL1Norm_le_coe M
      _ ≤ (curveBaseL1NN M : ℝ≥0∞) *
            finsetLpMixedNorm Finset.univ 2 2
              (fun j ↦ (g j : EuclideanSpace ℝ (Fin 2) → ℂ)) volume := by
          gcongr
          exact finsetLpMixedNorm_mono_finset (Finset.subset_univ _) 2 2 _ volume
  rw [hsum_split]
  calc eLpNorm (∑ r : Fin 4, ∑ j ∈ cls r, curveCapOp M η K n hK j (g j)) 2 volume
      ≤ ∑ r : Fin 4, eLpNorm (∑ j ∈ cls r, curveCapOp M η K n hK j (g j)) 2 volume :=
        eLpNorm_sum_le (by norm_num)
    _ ≤ ∑ _r : Fin 4, (curveBaseL1NN M : ℝ≥0∞) *
          finsetLpMixedNorm Finset.univ 2 2
            (fun j ↦ (g j : EuclideanSpace ℝ (Fin 2) → ℂ)) volume :=
        Finset.sum_le_sum fun r _ ↦ hcls_bound r
    _ = ((4 * curveBaseL1NN M : ℝ≥0) : ℝ≥0∞) *
          finsetLpMixedNorm Finset.univ 2 2
            (fun j ↦ (g j : EuclideanSpace ℝ (Fin 2) → ℂ)) volume := by
        simp [Finset.sum_const, Finset.card_univ, mul_assoc]

/-- Overlap multiplicity constant for the $3$-dilated $K$-adic intervals at curvature bound $M$. -/
noncomputable def curveCapOverlap (M : ℝ) : ℕ :=
  ⌊max 6 (Real.sqrt (6 * M + 3))⌋₊ + 1

/-- Definitional unfolding of the cap-overlap multiplicity constant `curveCapOverlap`. -/
lemma curveCapOverlap_def (M : ℝ) :
    curveCapOverlap M = ⌊max 6 (Real.sqrt (6 * M + 3))⌋₊ + 1 := rfl

/-- Positivity bound `1 ≤ curveCapOverlap M` for every $M \in \mathbb{R}$. -/
lemma one_le_curveCapOverlap (M : ℝ) : 1 ≤ curveCapOverlap M :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- **$\ell^2(L^6) \to L^6$ endpoint bound** for the summed parabolic cap multiplier on simple
families, proved from `decoupling_of_covered_intervals` and `curveDec6`. -/
theorem eLpNorm_sum_curveCapOp_six_le {c_eta M : ℝ} {η : ℝ → ℝ} (hη : IsCurvedPhase η c_eta M)
    (hc : 0 < c_eta) (hM : 0 ≤ M) {K n : ℕ} (hK : 1 ≤ K) {D : ℝ≥0} (hD_pos : 0 < D)
    (hD : curveDec6 c_eta M K n ≤ (D : ℝ≥0∞))
    (g : Fin (K ^ n) → SimpleFunc (EuclideanSpace ℝ (Fin 2)) ℂ) :
    eLpNorm (∑ j : Fin (K ^ n), curveCapOp M η K n hK j (g j)) 6 volume ≤
      ((2 * (curveCapOverlap M : ℝ≥0) * D * curveBaseL1NN M : ℝ≥0) : ℝ≥0∞) *
        finsetLpMixedNorm Finset.univ 2 6
          (fun j ↦ (g j : EuclideanSpace ℝ (Fin 2) → ℂ)) volume := by
  classical
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKn : (0 : ℝ) < (K : ℝ) ^ n := pow_pos hKpos n
  have hB1 : 1 ≤ curveCapOverlap M := one_le_curveCapOverlap M
  have hM1_pos : (0 : ℝ≥0) < 2 * (curveCapOverlap M : ℝ≥0) * D * curveBaseL1NN M := by
    have hBpos : (0 : ℝ≥0) < (curveCapOverlap M : ℝ≥0) := by
      exact_mod_cast (by omega : 0 < curveCapOverlap M)
    exact mul_pos (mul_pos (mul_pos (by norm_num) hBpos) hD_pos) (curveBaseL1NN_pos M)
  by_cases htop : finsetLpMixedNorm Finset.univ 2 6
      (fun j ↦ (g j : EuclideanSpace ℝ (Fin 2) → ℂ)) volume = ⊤
  · rw [htop, ENNReal.mul_top]
    · exact le_top
    · exact_mod_cast hM1_pos.ne'
  have hg_int : ∀ j : Fin (K ^ n), Integrable (g j : EuclideanSpace ℝ (Fin 2) → ℂ) volume := by
    intro j
    have hj_lt : eLpNorm (g j : EuclideanSpace ℝ (Fin 2) → ℂ) 6 volume < ⊤ := by
      have hle : eLpNorm (g j : EuclideanSpace ℝ (Fin 2) → ℂ) 6 volume ≤
          finsetLpMixedNorm Finset.univ 2 6
            (fun i ↦ (g i : EuclideanSpace ℝ (Fin 2) → ℂ)) volume := by
        rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
          show (2 : ℝ≥0∞).toReal = 2 by simp]
        calc eLpNorm (g j : EuclideanSpace ℝ (Fin 2) → ℂ) 6 volume
            = (eLpNorm (g j : EuclideanSpace ℝ (Fin 2) → ℂ) 6 volume ^ (2 : ℝ)) ^
                (1 / (2 : ℝ)) := by
              rw [← ENNReal.rpow_mul]; norm_num
          _ ≤ (∑ i : Fin (K ^ n),
                eLpNorm (g i : EuclideanSpace ℝ (Fin 2) → ℂ) 6 volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
              ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun i ↦
                eLpNorm (g i : EuclideanSpace ℝ (Fin 2) → ℂ) 6 volume ^ (2 : ℝ))
                (fun _ _ ↦ zero_le) (Finset.mem_univ j)) (by positivity)
      exact lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr htop)
    exact (SimpleFunc.memLp_iff_integrable ENNReal.ofNat_ne_top).mp
      ((memLp_iff_eLpNorm_of_ne_zero (by norm_num : (6 : ℝ≥0∞) ≠ 0)).mpr hj_lt)
  let R : ℝ := max 6 (Real.sqrt (6 * M + 3))
  have hR6 : 6 ≤ R := le_max_left 6 _
  have hR_pos : 0 < R := by linarith
  have hR_sq : 6 * M + 3 ≤ R ^ 2 := by
    have h1 : Real.sqrt (6 * M + 3) ≤ R := le_max_right 6 _
    have h2 : (Real.sqrt (6 * M + 3)) ^ 2 ≤ R ^ 2 := by
      nlinarith [Real.sqrt_nonneg (6 * M + 3)]
    rwa [Real.sq_sqrt (by linarith)] at h2
  let I : Fin (K ^ n) → Set ℝ := fun j ↦
    Icc (kAdicMid K n j - 3 / (K : ℝ) ^ n) (kAdicMid K n j + 3 / (K : ℝ) ^ n)
  have hDec : ∀ η' : ℝ → ℝ, IsCurvedPhase η' c_eta M →
      ∀ f : Fin (K ^ n) → EuclideanSpace ℝ (Fin 2) → ℂ, IsKAdicSupported K η' n f →
        eLpNorm (∑ j : Fin (K ^ n), f j) 6 volume ≤
          (D : ℝ≥0∞) * finsetLpMixedNorm Finset.univ 2 6 f volume := fun η' hη' f hf ↦
    (curveDec6_le_iff.mp hD) η' hη' f hf
  have hcov := decoupling_of_covered_intervals (p := 6) (R := R) (B := curveCapOverlap M)
    (by norm_num) hK hR_pos hDec hη Finset.univ I
    (fun j ↦ curveCapOp M η K n hK j (g j))
    (fun j _ ↦ by
      refine (isCurvePacket_curveCapOp hη hc.le hM hK j (hg_int j)).mono
        (curveNbhd_mono ?_ subset_rfl)
      rw [div_pow, ← pow_mul, mul_comm n 2]
      exact div_le_div_of_nonneg_right hR_sq (pow_nonneg hKpos.le _))
    (fun j _ ↦ by
      refine ⟨kAdicMid K n j - 3 / (K : ℝ) ^ n, kAdicMid K n j + 3 / (K : ℝ) ^ n,
        subset_rfl, ?_, ?_, ?_⟩
      · have hmid := kAdicInterval_subset_unit hK n j (kAdicMid_mem hK n j)
        have h1Kn : (1 : ℝ) ≤ (K : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hK)
        have h3Kn : 3 / (K : ℝ) ^ n ≤ 3 := (div_le_iff₀ hKn).mpr (by linarith)
        linarith [hmid.1]
      · have hmid := kAdicInterval_subset_unit hK n j (kAdicMid_mem hK n j)
        have h1Kn : (1 : ℝ) ≤ (K : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hK)
        have h3Kn : 3 / (K : ℝ) ^ n ≤ 3 := (div_le_iff₀ hKn).mpr (by linarith)
        linarith [hmid.2]
      · have : kAdicMid K n j + 3 / (K : ℝ) ^ n - (kAdicMid K n j - 3 / (K : ℝ) ^ n) =
            6 / (K : ℝ) ^ n := by ring
        rw [this]
        exact div_le_div_of_nonneg_right hR6 hKn.le)
    (fun m t _ ht ↦ by
      rcases t.eq_empty_or_nonempty with rfl | hne
      · simp
      · let jmin : Fin (K ^ n) := t.min' hne
        have hjmin_mem : jmin ∈ t := Finset.min'_mem t hne
        have hsub : t.image Fin.val ⊆ Finset.Icc jmin.val (jmin.val + ⌊R⌋₊) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          rw [Finset.mem_Icc]
          have hge : jmin.val ≤ j.val := Finset.min'_le t j hj
          have hmid_min : kAdicMid K n jmin ∈ Icc m (m + 2 * R / (K : ℝ) ^ n) :=
            ht jmin hjmin_mem ⟨by linarith [show (0 : ℝ) ≤ 3 / (K : ℝ) ^ n by positivity],
              by linarith [show (0 : ℝ) ≤ 3 / (K : ℝ) ^ n by positivity]⟩
          have hmid_j : kAdicMid K n j ∈ Icc m (m + 2 * R / (K : ℝ) ^ n) :=
            ht j hj ⟨by linarith [show (0 : ℝ) ≤ 3 / (K : ℝ) ^ n by positivity],
              by linarith [show (0 : ℝ) ≤ 3 / (K : ℝ) ^ n by positivity]⟩
          have hdiff : kAdicMid K n j - kAdicMid K n jmin =
              2 * ((j : ℝ) - (jmin : ℝ)) / (K : ℝ) ^ n := by
            simp only [kAdicMid_def]; ring
          have hle_R : (j : ℝ) - (jmin : ℝ) ≤ R := by
            have h1 : 2 * ((j : ℝ) - (jmin : ℝ)) / (K : ℝ) ^ n ≤ 2 * R / (K : ℝ) ^ n := by
              linarith [hdiff, hmid_min.1, hmid_j.2]
            have h2 := (div_le_div_iff_of_pos_right hKn).mp h1
            linarith
          have hnat_le : j.val - jmin.val ≤ ⌊R⌋₊ := by
            refine Nat.le_floor ?_
            rw [Nat.cast_sub hge]
            exact hle_R
          exact ⟨hge, by omega⟩
        have hcard_eq : (t.image Fin.val).card = t.card :=
          Finset.card_image_of_injective t Fin.val_injective
        calc t.card = (t.image Fin.val).card := hcard_eq.symm
          _ ≤ (Finset.Icc jmin.val (jmin.val + ⌊R⌋₊)).card := Finset.card_le_card hsub
          _ = ⌊R⌋₊ + 1 := by rw [Nat.card_Icc]; omega
          _ = curveCapOverlap M := rfl)
  have hB_rpow : (curveCapOverlap M : ℝ≥0∞) ^ (1 / (2 : ℝ)) ≤ (curveCapOverlap M : ℝ≥0∞) := by
    have hge1 : (1 : ℝ≥0∞) ≤ (curveCapOverlap M : ℝ≥0∞) := by exact_mod_cast hB1
    calc (curveCapOverlap M : ℝ≥0∞) ^ (1 / (2 : ℝ))
        ≤ (curveCapOverlap M : ℝ≥0∞) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
      _ = (curveCapOverlap M : ℝ≥0∞) := ENNReal.rpow_one _
  have hyoung : finsetLpMixedNorm Finset.univ 2 6
      (fun j ↦ curveCapOp M η K n hK j (g j)) volume ≤
      (curveBaseL1NN M : ℝ≥0∞) *
        finsetLpMixedNorm Finset.univ 2 6
          (fun j ↦ (g j : EuclideanSpace ℝ (Fin 2) → ℂ)) volume :=
    finsetLpMixedNorm_two_le_of_mul Finset.univ fun j _ ↦ by
      refine (eLpNorm_curveCapOp_le M η K n hK j (by norm_num)
        (g j).aestronglyMeasurable).trans ?_
      gcongr
      exact curveBaseL1Norm_le_coe M
  calc eLpNorm (∑ j : Fin (K ^ n), curveCapOp M η K n hK j (g j)) 6 volume
      ≤ 2 * (curveCapOverlap M : ℝ≥0∞) ^ (1 / (2 : ℝ)) * (D : ℝ≥0∞) *
          finsetLpMixedNorm Finset.univ 2 6
            (fun j ↦ curveCapOp M η K n hK j (g j)) volume := hcov
    _ ≤ 2 * (curveCapOverlap M : ℝ≥0∞) * (D : ℝ≥0∞) *
          ((curveBaseL1NN M : ℝ≥0∞) *
            finsetLpMixedNorm Finset.univ 2 6
              (fun j ↦ (g j : EuclideanSpace ℝ (Fin 2) → ℂ)) volume) := by gcongr
    _ = ((2 * (curveCapOverlap M : ℝ≥0) * D * curveBaseL1NN M : ℝ≥0) : ℝ≥0∞) *
          finsetLpMixedNorm Finset.univ 2 6
            (fun j ↦ (g j : EuclideanSpace ℝ (Fin 2) → ℂ)) volume := by
        push_cast; ring

end EndpointBounds

end MeasureTheory
