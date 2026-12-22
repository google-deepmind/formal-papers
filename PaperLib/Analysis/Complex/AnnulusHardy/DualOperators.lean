module

public import PaperLib.Analysis.Complex.AnnulusHardy.DualSpace
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Complex.Laurent.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

/-!
# Circle Embeddings, Finite-Rank Projections, and Hilbert–Schmidt Operators on $H^2(A_r^c)$

Building on `PaperLib.Analysis.Complex.AnnulusHardy.DualSpace`, this module supplies the
boundary $L^2(\mathbb{T})$ / continuous-function embeddings into `Complex.AnnulusDualHardySpace r`,
the orthogonal Laurent truncation projections $P_n$, Hilbert–Schmidt matrix-entry formulas, finite
matrix operators, and concrete benchmark witnesses.

## Main declarations

* `Complex.AnnulusDualHardySpace.lpRadialWeightOp`: radial contraction `x ↦ (r ^ |k| * x_k)` on
  `ℓ²(ℤ, ℂ)` for `0 < r ≤ 1`.
* `Complex.AnnulusDualHardySpace.ofCircleLp`, `Complex.AnnulusDualHardySpace.ofCircleContinuous`,
  `Complex.AnnulusDualHardySpace.ofCircleFun`: bounded embeddings from $L^2(\mathbb{T})$,
  $C(\mathbb{T})$, and functions continuous on `Metric.sphere 0 1` into `AnnulusDualHardySpace r`
  for `0 < r ≤ 1`, identifying `coeffCLM r l (ofCircleFun ...)` with
  `TauCeti.circleLaurentCoeff f 0 1 l`.
* `Complex.AnnulusDualHardySpace.finiteModeSubmodule`,
  `Complex.AnnulusDualHardySpace.projFinite`: finite-rank orthogonal projection onto `{|k| < n}`
  with strong convergence, idempotency, self-adjointness, and dimension `2 * n - 1` (`n ≥ 1`).
* `Complex.AnnulusDualHardySpace.hilbertSchmidtEnergy_onb_eq_tsum_tsum`,
  `Complex.AnnulusDualHardySpace.sq_hilbertSchmidtNorm_sub_projFinite_eq_tsum`,
  `Complex.AnnulusDualHardySpace.opNorm_sq_sub_projFinite_le`: Hilbert–Schmidt matrix-entry
  formulas and Galerkin tail norm bounds.
* `Complex.AnnulusDualHardySpace.matrixToDualHardyOp`: finite-rank operator built from an
  `(Ioo (-n) n) × (Ioo (-n) n)` complex matrix, with algebraic homomorphisms, compactness, and
  Frobenius error identities.

## References

* Oscar F. Bandtlow, Wolfram Just, Julia Slipantschuk, *EDMD for expanding circle maps and their
  complex perturbations*, arXiv:2308.01467 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric TopologicalSpace Topology InnerProductSpace
open scoped ENNReal Real

namespace Complex

namespace AnnulusDualHardySpace

/-- Normalized `2 * π` period positivity fact scoped inside `AnnulusDualHardySpace`. -/
scoped instance instFactZeroLtTwoPi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Canonical `L²(𝕋)` and Continuous-Function Embeddings (`0 < r ≤ 1`) -/

/-- Multiplying an `ℓ²(ℤ, ℂ)` sequence by `r ^ |k|` (`0 < r ≤ 1`) preserves `Memℓp · 2`. -/
theorem memℓp_rpow_mul_lp {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (x : lp (fun _ : ℤ ↦ ℂ) 2) :
    Memℓp (fun k : ℤ ↦ (r : ℂ) ^ k.natAbs * x k) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hx : Summable fun k : ℤ ↦ ‖x k‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hx
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hr0.le, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (pow_nonneg hr0.le _) (pow_le_one₀ hr0.le hr1))

/-- Diagonal radial weight contraction `x ↦ (r ^ |k| * x_k)` on `ℓ²(ℤ, ℂ)` for `0 < r ≤ 1`. -/
def lpRadialWeightOp {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun x := ⟨fun k ↦ (r : ℂ) ^ k.natAbs * x k, memℓp_rpow_mul_lp hr0 hr1 x⟩
      map_add' x y := by ext k; exact mul_add ((r : ℂ) ^ k.natAbs) (x k) (y k)
      map_smul' c x := by ext k; simp [mul_left_comm] }
    1
    (fun x ↦ by
      rw [one_mul]
      have hs1 : Summable fun k : ℤ ↦ ‖(r : ℂ) ^ k.natAbs * x k‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (memℓp_rpow_mul_lp hr0 hr1 x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      have hs2 : Summable fun k : ℤ ↦ ‖x k‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      have hsq : ‖(⟨fun k ↦ (r : ℂ) ^ k.natAbs * x k,
          memℓp_rpow_mul_lp hr0 hr1 x⟩ : lp (fun _ : ℤ ↦ ℂ) 2)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
          (⟨fun k ↦ (r : ℂ) ^ k.natAbs * x k, memℓp_rpow_mul_lp hr0 hr1 x⟩ : lp (fun _ : ℤ ↦ ℂ) 2)
        have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
        rw [h1, h2]
        refine hs1.tsum_le_tsum (fun k ↦ ?_) hs2
        rw [lp.coe_mk, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ (pow_nonneg hr0.le _) (pow_le_one₀ hr0.le hr1))
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)

@[simp]
theorem lpRadialWeightOp_apply {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (x : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    lpRadialWeightOp hr0 hr1 x k = (r : ℂ) ^ k.natAbs * x k := rfl

/-- Canonical bounded linear embedding of $L^2(\mathbb{T})$ (`Lp ℂ 2 haarAddCircle` with period
`2 * π`) into `AnnulusDualHardySpace r` for `0 < r ≤ 1`. -/
def ofCircleLp {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) →L[ℂ] AnnulusDualHardySpace r :=
  (toWeightedL2 hr0).symm.toLinearIsometry.toContinuousLinearMap ∘L lpRadialWeightOp hr0 hr1 ∘L
    AddCircle.fourierBasis.repr.toLinearIsometry.toContinuousLinearMap

/-- Definitional unfolding of `ofCircleLp`. -/
theorem ofCircleLp_def {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ofCircleLp hr0 hr1 =
      (toWeightedL2 hr0).symm.toLinearIsometry.toContinuousLinearMap ∘L
        lpRadialWeightOp hr0 hr1 ∘L
        AddCircle.fourierBasis.repr.toLinearIsometry.toContinuousLinearMap := rfl

/-- The embedding `ofCircleLp hr0 hr1` is a contraction (`‖ofCircleLp hr0 hr1‖ ≤ 1`). -/
theorem ofCircleLp_norm_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ‖ofCircleLp hr0 hr1‖ ≤ 1 := by
  refine (ofCircleLp hr0 hr1).opNorm_le_bound zero_le_one fun f ↦ ?_
  rw [one_mul, ofCircleLp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.norm_map]
  calc
    ‖lpRadialWeightOp hr0 hr1 (AddCircle.fourierBasis.repr f)‖
        ≤ ‖lpRadialWeightOp hr0 hr1‖ * ‖AddCircle.fourierBasis.repr f‖ :=
      (lpRadialWeightOp hr0 hr1).le_opNorm _
    _ ≤ 1 * ‖f‖ := by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _)
        (norm_nonneg _)
    _ = ‖f‖ := one_mul _

@[simp]
theorem coeffCLM_ofCircleLp {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))) (k : ℤ) :
    coeffCLM r k (ofCircleLp hr0 hr1 f) = AddCircle.fourierCoeff f k := by
  rw [ofCircleLp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    coeffCLM_toWeightedL2_symm, lpRadialWeightOp_apply, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr0.ne')), one_mul,
    AddCircle.fourierBasis_repr]

/-- Inner product of `onb hr0 k` with `ofCircleLp hr0 hr1 f` equals `r ^ |k| * fourierCoeff f k`. -/
theorem inner_onb_ofCircleLp {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))) (k : ℤ) :
    ⟪onb hr0 k, ofCircleLp hr0 hr1 f⟫_ℂ = (r : ℂ) ^ k.natAbs * AddCircle.fourierCoeff f k := by
  rw [inner_onb_left hr0, coeffCLM_ofCircleLp]

@[simp]
theorem ofCircleLp_fourierLp {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (k : ℤ) :
    ofCircleLp hr0 hr1 (AddCircle.fourierLp (T := 2 * Real.pi) 2 k) =
      ofLaurentPolynomial r (LaurentPolynomial.T k) := by
  apply ext_coeffCLM hr0
  intro l
  rw [coeffCLM_ofCircleLp, coeffCLM_ofLaurentPolynomial_T,
    ← AddCircle.fourierBasis_repr, ← AddCircle.coe_fourierBasis, AddCircle.fourierBasis.repr_self k]
  simp [lp.single_apply, Pi.single_apply, eq_comm]

/-- The operator norm of `ofCircleLp hr0 hr1` is exactly `1`. -/
theorem ofCircleLp_norm {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ‖ofCircleLp hr0 hr1‖ = 1 := by
  refine le_antisymm (ofCircleLp_norm_le hr0 hr1) ?_
  have h0 : ‖AddCircle.fourierLp (T := 2 * Real.pi) 2 0‖ = 1 := by
    rw [← AddCircle.coe_fourierBasis]
    exact (AddCircle.fourierBasis (T := 2 * Real.pi)).orthonormal.norm_eq_one 0
  have hle := (ofCircleLp hr0 hr1).le_opNorm (AddCircle.fourierLp (T := 2 * Real.pi) 2 0)
  rw [ofCircleLp_fourierLp, norm_ofLaurentPolynomial_T, dualHardyWeight_zero, h0, mul_one] at hle
  exact hle

/-- The canonical embedding `ofCircleLp hr0 hr1` is injective. -/
theorem ofCircleLp_injective {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Function.Injective (ofCircleLp hr0 hr1) := by
  intro f g hfg
  apply AddCircle.fourierBasis.repr.injective
  ext k
  rw [AddCircle.fourierBasis_repr, AddCircle.fourierBasis_repr, ← coeffCLM_ofCircleLp hr0 hr1 f,
    ← coeffCLM_ofCircleLp hr0 hr1 g, hfg]

/-- Canonical continuous linear embedding of `C(AddCircle (2 * π), ℂ)` into
`AnnulusDualHardySpace r` for `0 < r ≤ 1`. -/
def ofCircleContinuous {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    C(AddCircle (2 * Real.pi), ℂ) →L[ℂ] AnnulusDualHardySpace r :=
  (ofCircleLp hr0 hr1).comp
    (ContinuousMap.toLp (α := AddCircle (2 * Real.pi)) (E := ℂ) 2 AddCircle.haarAddCircle ℂ)

/-- Definitional unfolding of `ofCircleContinuous`. -/
theorem ofCircleContinuous_def {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ofCircleContinuous hr0 hr1 =
      (ofCircleLp hr0 hr1).comp
        (ContinuousMap.toLp (α := AddCircle (2 * Real.pi)) (E := ℂ) 2 AddCircle.haarAddCircle ℂ) :=
  rfl

/-- The embedding `ofCircleContinuous hr0 hr1` has operator norm at most `1`. -/
theorem ofCircleContinuous_norm_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ‖ofCircleContinuous hr0 hr1‖ ≤ 1 := by
  rw [ofCircleContinuous_def]
  calc
    ‖(ofCircleLp hr0 hr1).comp
        (ContinuousMap.toLp (α := AddCircle (2 * Real.pi)) (E := ℂ) 2 AddCircle.haarAddCircle ℂ)‖
        ≤ ‖ofCircleLp hr0 hr1‖ *
            ‖ContinuousMap.toLp (α := AddCircle (2 * Real.pi)) (E := ℂ) 2
              AddCircle.haarAddCircle ℂ‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := by
      refine mul_le_mul (ofCircleLp_norm_le hr0 hr1) ?_ (norm_nonneg _) zero_le_one
      have hle := ContinuousMap.toLp_norm_le
        (α := AddCircle (2 * Real.pi)) (E := ℂ) (p := 2) AddCircle.haarAddCircle (𝕜 := ℂ)
      simpa [measureUnivNNReal] using hle
    _ = 1 := one_mul 1

@[simp]
theorem coeffCLM_ofCircleContinuous {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (f : C(AddCircle (2 * Real.pi), ℂ)) (k : ℤ) :
    coeffCLM r k (ofCircleContinuous hr0 hr1 f) = AddCircle.fourierCoeff f k := by
  rw [ofCircleContinuous_def, ContinuousLinearMap.comp_apply, coeffCLM_ofCircleLp,
    AddCircle.fourierCoeff_toLp]

/-- Inner product of `onb hr0 k` with `ofCircleContinuous hr0 hr1 f` equals
`r ^ |k| * fourierCoeff f k`. -/
theorem inner_onb_ofCircleContinuous {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (f : C(AddCircle (2 * Real.pi), ℂ)) (k : ℤ) :
    ⟪onb hr0 k, ofCircleContinuous hr0 hr1 f⟫_ℂ =
      (r : ℂ) ^ k.natAbs * AddCircle.fourierCoeff f k := by
  rw [inner_onb_left hr0, coeffCLM_ofCircleContinuous]

/-- Continuous map on `AddCircle (2 * π)` obtained by pulling back a function continuous on
`Metric.sphere 0 1` along `AddCircle.homeomorphCircle'`. -/
def circleContinuousOfContinuousOn (f : ℂ → ℂ)
    (hf : ContinuousOn f (Metric.sphere 0 1)) : C(AddCircle (2 * Real.pi), ℂ) where
  toFun t := f (AddCircle.homeomorphCircle' t : ℂ)
  continuous_toFun :=
    hf.comp_continuous (continuous_subtypeVal.comp AddCircle.homeomorphCircle'.continuous)
      fun t ↦ by simp

@[simp]
theorem circleContinuousOfContinuousOn_apply (f : ℂ → ℂ)
    (hf : ContinuousOn f (Metric.sphere 0 1)) (t : AddCircle (2 * Real.pi)) :
    circleContinuousOfContinuousOn f hf t = f (AddCircle.homeomorphCircle' t : ℂ) := rfl

/-- Fourier coefficients of `circleContinuousOfContinuousOn f hf` coincide with
`TauCeti.circleLaurentCoeff f 0 1 l`. -/
theorem fourierCoeff_circleContinuousOfContinuousOn (f : ℂ → ℂ)
    (hf : ContinuousOn f (Metric.sphere 0 1)) (l : ℤ) :
    AddCircle.fourierCoeff (circleContinuousOfContinuousOn f hf) l =
      TauCeti.circleLaurentCoeff f 0 1 l := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ l 0, zero_add,
    TauCeti.circleLaurentCoeff_def, circleIntegral]
  simp only [one_div, smul_eq_mul, sub_zero, deriv_circleMap, circleMap, zero_add, ofReal_one,
    one_mul]
  have hcongr : ∀ θ : ℝ,
      AddCircle.fourier (-l) (θ : AddCircle (2 * Real.pi)) *
        circleContinuousOfContinuousOn f hf (θ : AddCircle (2 * Real.pi)) =
        (Complex.exp (θ * I) * I) *
          (Complex.exp (θ * I) ^ (-l - 1) * f (Complex.exp (θ * I))) * I⁻¹ := by
    intro θ
    rw [AddCircle.fourier_coe_apply, circleContinuousOfContinuousOn_apply]
    have hhc : (AddCircle.homeomorphCircle' (θ : AddCircle (2 * Real.pi)) : ℂ) =
        Complex.exp (θ * I) := by
      change (Circle.exp θ : ℂ) = Complex.exp (θ * I); rw [Circle.coe_exp]
    rw [hhc]
    have hexp : Complex.exp ((θ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
    have hf1 : Complex.exp (2 * Real.pi * I * ((-l : ℤ) : ℂ) * θ / (2 * Real.pi)) =
        Complex.exp ((θ : ℂ) * I) ^ (-l : ℤ) := by
      rw [← exp_intCast_mul]; congr 1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi]
    push_cast at hf1 ⊢
    rw [hf1, show (-l - 1 : ℤ) = -l + (-1 : ℤ) by ring, zpow_add₀ hexp, zpow_neg_one]
    have hI : I * I⁻¹ = 1 := mul_inv_cancel₀ Complex.I_ne_zero
    calc
      Complex.exp ((θ : ℂ) * I) ^ (-l) * f (Complex.exp ((θ : ℂ) * I))
          = (Complex.exp ((θ : ℂ) * I) * (Complex.exp ((θ : ℂ) * I))⁻¹) *
              (I * I⁻¹) * (Complex.exp ((θ : ℂ) * I) ^ (-l) * f (Complex.exp ((θ : ℂ) * I))) := by
            rw [mul_inv_cancel₀ hexp, hI, one_mul, one_mul]
      _ = (Complex.exp ((θ : ℂ) * I) * I) *
            (Complex.exp ((θ : ℂ) * I) ^ (-l) * (Complex.exp ((θ : ℂ) * I))⁻¹ *
              f (Complex.exp ((θ : ℂ) * I))) * I⁻¹ := by ring
  let J : ℂ := ∫ θ in (0 : ℝ)..2 * Real.pi,
    Complex.exp ((θ : ℂ) * I) * I *
      (Complex.exp ((θ : ℂ) * I) ^ (-l - 1) * f (Complex.exp ((θ : ℂ) * I)))
  have hint :
      (∫ x in (0 : ℝ)..2 * Real.pi,
          AddCircle.fourier (-l) (x : AddCircle (2 * Real.pi)) *
            circleContinuousOfContinuousOn f hf (x : AddCircle (2 * Real.pi))) = J * I⁻¹ := by
    simp_rw [hcongr, intervalIntegral.integral_mul_const]; rfl
  rw [Complex.real_smul, hint]
  push_cast
  calc
    (2 * (Real.pi : ℂ))⁻¹ * (J * I⁻¹) = ((2 * (Real.pi : ℂ))⁻¹ * I⁻¹) * J := by ring
    _ = (2 * (Real.pi : ℂ) * I)⁻¹ * J := by rw [← mul_inv_rev, mul_comm I (2 * (Real.pi : ℂ))]

/-- Embed a function continuous on `Metric.sphere 0 1` into `AnnulusDualHardySpace r`
(`0 < r ≤ 1`). -/
def ofCircleFun {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (f : ℂ → ℂ)
    (hf : ContinuousOn f (Metric.sphere 0 1)) : AnnulusDualHardySpace r :=
  ofCircleContinuous hr0 hr1 (circleContinuousOfContinuousOn f hf)

/-- Definitional unfolding of `ofCircleFun`. -/
theorem ofCircleFun_def {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (f : ℂ → ℂ)
    (hf : ContinuousOn f (Metric.sphere 0 1)) :
    ofCircleFun hr0 hr1 f hf =
      ofCircleContinuous hr0 hr1 (circleContinuousOfContinuousOn f hf) := rfl

@[simp]
theorem coeffCLM_ofCircleFun {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (f : ℂ → ℂ)
    (hf : ContinuousOn f (Metric.sphere 0 1)) (l : ℤ) :
    coeffCLM r l (ofCircleFun hr0 hr1 f hf) = TauCeti.circleLaurentCoeff f 0 1 l := by
  rw [ofCircleFun_def, coeffCLM_ofCircleContinuous,
    fourierCoeff_circleContinuousOfContinuousOn]

/-- Inner product of `onb hr0 l` with `ofCircleFun hr0 hr1 f hf` equals
`r ^ |l| * TauCeti.circleLaurentCoeff f 0 1 l`. -/
theorem inner_onb_ofCircleFun {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (f : ℂ → ℂ)
    (hf : ContinuousOn f (Metric.sphere 0 1)) (l : ℤ) :
    ⟪onb hr0 l, ofCircleFun hr0 hr1 f hf⟫_ℂ =
      (r : ℂ) ^ l.natAbs * TauCeti.circleLaurentCoeff f 0 1 l := by
  rw [inner_onb_left hr0, coeffCLM_ofCircleFun]

/-- Congruence of `ofCircleFun` under agreement on `Metric.sphere 0 1`. -/
theorem ofCircleFun_congr {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere 0 1)) (hg : ContinuousOn g (Metric.sphere 0 1))
    (hfg : Set.EqOn f g (Metric.sphere 0 1)) :
    ofCircleFun hr0 hr1 f hf = ofCircleFun hr0 hr1 g hg := by
  rw [ofCircleFun_def, ofCircleFun_def]
  congr 1; ext t
  exact hfg (by simp)

/-- Additivity of `ofCircleFun` in the boundary function. -/
theorem ofCircleFun_add {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere 0 1)) (hg : ContinuousOn g (Metric.sphere 0 1)) :
    ofCircleFun hr0 hr1 (fun z ↦ f z + g z) (hf.add hg) =
      ofCircleFun hr0 hr1 f hf + ofCircleFun hr0 hr1 g hg := by
  rw [ofCircleFun_def, ofCircleFun_def, ofCircleFun_def, ← map_add]; congr 1

/-- Homogeneity of `ofCircleFun` under complex scalar multiplication. -/
theorem ofCircleFun_smul {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (c : ℂ) {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere 0 1)) :
    ofCircleFun hr0 hr1 (fun z ↦ c * f z) (continuousOn_const.mul hf) =
      c • ofCircleFun hr0 hr1 f hf := by
  rw [ofCircleFun_def, ofCircleFun_def, ← map_smul]; congr 1

/-- Uniform sup-norm bound on `Metric.sphere 0 1` controls `‖ofCircleFun hr0 hr1 f hf‖`. -/
theorem norm_ofCircleFun_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere 0 1)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖f z‖ ≤ M) :
    ‖ofCircleFun hr0 hr1 f hf‖ ≤ M := by
  rw [ofCircleFun_def]
  have hcont : ‖circleContinuousOfContinuousOn f hf‖ ≤ M :=
    (ContinuousMap.norm_le _ hM0).2 fun t ↦ hM _ (by simp)
  calc
    ‖ofCircleContinuous hr0 hr1 (circleContinuousOfContinuousOn f hf)‖
        ≤ ‖ofCircleContinuous hr0 hr1‖ * ‖circleContinuousOfContinuousOn f hf‖ :=
      (ofCircleContinuous hr0 hr1).le_opNorm _
    _ ≤ 1 * M := mul_le_mul (ofCircleContinuous_norm_le hr0 hr1) hcont (norm_nonneg _) zero_le_one
    _ = M := one_mul M

/-- Embedding a Laurent monomial `z ↦ z ^ k` via `ofCircleFun` recovers `ofLaurentPolynomial`. -/
theorem ofCircleFun_zpow {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (k : ℤ) :
    ofCircleFun hr0 hr1 (fun z ↦ z ^ k)
        (continuousOn_id.zpow₀ k fun z hz ↦ Or.inl (by
          simpa [Metric.mem_sphere, dist_zero_right, norm_eq_zero] using
            (ne_of_eq_of_ne (Metric.mem_sphere.mp hz) one_ne_zero))) =
      ofLaurentPolynomial r (LaurentPolynomial.T k) := by
  apply ext_coeffCLM hr0
  intro l
  rw [coeffCLM_ofCircleFun, coeffCLM_ofLaurentPolynomial_T]
  have h := TauCeti.circleLaurentCoeff_sub_zpow_smul (1 : ℂ) 0 zero_lt_one k l
  simpa only [sub_zero, smul_eq_mul, mul_one] using h

/-! ### 2. Finite-Rank Laurent Truncation Projection and Hilbert–Schmidt Matrix API -/

/-- The finite-dimensional subspace spanned by Laurent modes `z^k` with `|k| < n`. -/
def finiteModeSubmodule (r : ℝ) (n : ℕ) : Submodule ℂ (AnnulusDualHardySpace r) :=
  Submodule.span ℂ
    ((fun k : ℤ ↦ ofLaurentPolynomial r (LaurentPolynomial.T k)) ''
      (Finset.Ioo (-(n : ℤ)) (n : ℤ) : Set ℤ))

/-- `finiteModeSubmodule r n` is finite-dimensional over `ℂ`. -/
instance finiteDimensional_finiteModeSubmodule (r : ℝ) (n : ℕ) :
    FiniteDimensional ℂ (finiteModeSubmodule r n) :=
  FiniteDimensional.span_of_finite _
    ((Finset.finite_toSet _).image (fun k : ℤ ↦ ofLaurentPolynomial r (LaurentPolynomial.T k)))

/-- For `0 < r`, `finiteModeSubmodule r n` is spanned by `onb hr0 k` for `k ∈ Ioo (-n) n`. -/
theorem finiteModeSubmodule_eq_span_onb {r : ℝ} (hr0 : 0 < r) (n : ℕ) :
    finiteModeSubmodule r n =
      Submodule.span ℂ ((onb hr0) '' (Finset.Ioo (-(n : ℤ)) (n : ℤ) : Set ℤ)) := by
  apply le_antisymm
  · rw [finiteModeSubmodule, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    change ofLaurentPolynomial r (LaurentPolynomial.T k) ∈ _
    rw [ofLaurentPolynomial_T_eq_smul_onb hr0]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    rw [show (onb hr0 k) = ((r : ℂ) ^ k.natAbs)⁻¹ •
      ofLaurentPolynomial r (LaurentPolynomial.T k) from onb_apply hr0 k]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)

private lemma mem_Ioo_neg_nat_iff (n : ℕ) (k : ℤ) :
    k ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ) ↔ k.natAbs < n := by
  simp only [Finset.mem_Ioo]; omega

/-- Orthogonal projection $P_n$ onto Laurent polynomials with frequencies `|k| < n`, given by
`P_n f = ∑ k ∈ Finset.Ioo (-n) n, ⟪e_k^c, f⟫_ℂ • e_k^c`. -/
def projFinite {r : ℝ} (_hr0 : 0 < r) (n : ℕ) :
    AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r :=
  (finiteModeSubmodule r n).starProjection

/-- Definitional unfolding of `projFinite`. -/
theorem projFinite_def {r : ℝ} (hr0 : 0 < r) (n : ℕ) :
    projFinite hr0 n = (finiteModeSubmodule r n).starProjection := rfl

/-- Explicit Fourier-truncation formula for `projFinite hr0 n f`. -/
theorem projFinite_apply {r : ℝ} (hr0 : 0 < r) (n : ℕ) (f : AnnulusDualHardySpace r) :
    projFinite hr0 n f =
      ∑ k ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), ⟪onb hr0 k, f⟫_ℂ • onb hr0 k := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun v hv ↦ ?_
  · rw [finiteModeSubmodule_eq_span_onb hr0]
    exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  · rw [finiteModeSubmodule_eq_span_onb hr0] at hv
    refine Submodule.span_induction (p := fun v _ ↦
        ⟪f - ∑ k ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), ⟪onb hr0 k, f⟫_ℂ • onb hr0 k, v⟫_ℂ = 0)
      ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by simp only [inner_add_right, h1, h2, add_zero])
      (fun c _ _ h1 ↦ by simp only [inner_smul_right, h1, mul_zero]) hv
    rintro _ ⟨m, hm, rfl⟩
    rw [inner_sub_left, sum_inner]
    simp_rw [inner_smul_left, inner_onb_onb]
    rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte, mul_one, inner_conj_symm, sub_self]
    · intro k _ hkm; simp [hkm]
    · intro hm'; exact (hm' hm).elim

@[simp]
theorem projFinite_zero {r : ℝ} (hr0 : 0 < r) : projFinite hr0 0 = 0 := by
  ext f; simp [projFinite_apply]

@[simp]
theorem projFinite_onb {r : ℝ} (hr0 : 0 < r) (n : ℕ) (k : ℤ) :
    projFinite hr0 n (onb hr0 k) = if k.natAbs < n then onb hr0 k else 0 := by
  rw [projFinite_apply]
  by_cases hk : k.natAbs < n
  · have hk' : k ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ) := (mem_Ioo_neg_nat_iff n k).mpr hk
    simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp only [inner_onb_onb, ↓reduceIte, one_smul]
    · intro m _ hmk; simp only [inner_onb_onb, hmk, ↓reduceIte, zero_smul]
    · intro hk''; exact (hk'' hk').elim
  · have hk' : k ∉ Finset.Ioo (-(n : ℤ)) (n : ℤ) := mt (mem_Ioo_neg_nat_iff n k).mp hk
    simp only [hk, ↓reduceIte]
    exact Finset.sum_eq_zero fun m hm ↦ by
      have hmk : m ≠ k := fun h ↦ hk' (h ▸ hm)
      simp only [inner_onb_onb, hmk, ↓reduceIte, zero_smul]

@[simp]
theorem isIdempotentElem_projFinite {r : ℝ} (hr0 : 0 < r) (n : ℕ) :
    IsIdempotentElem (projFinite hr0 n) :=
  Submodule.isIdempotentElem_starProjection (finiteModeSubmodule r n)

/-- The truncation projection `projFinite hr0 n` is self-adjoint. -/
theorem isSelfAdjoint_projFinite {r : ℝ} (hr0 : 0 < r) (n : ℕ) :
    IsSelfAdjoint (projFinite hr0 n) :=
  isSelfAdjoint_starProjection (finiteModeSubmodule r n)

/-- Symmetry of `projFinite hr0 n` in the inner product. -/
theorem inner_projFinite_left {r : ℝ} (hr0 : 0 < r) (n : ℕ) (u v : AnnulusDualHardySpace r) :
    ⟪projFinite hr0 n u, v⟫_ℂ = ⟪u, projFinite hr0 n v⟫_ℂ :=
  Submodule.inner_starProjection_left_eq_right (finiteModeSubmodule r n) u v

@[simp]
theorem projFinite_comp_projFinite {r : ℝ} (hr0 : 0 < r) (m n : ℕ) :
    projFinite hr0 m ∘L projFinite hr0 n = projFinite hr0 (min m n) := by
  apply clm_ext_onb hr0
  intro k
  rw [ContinuousLinearMap.comp_apply, projFinite_onb, projFinite_onb]
  by_cases hn : k.natAbs < n <;> by_cases hm : k.natAbs < m <;>
    simp [hn, hm, lt_min_iff]

/-- The truncation projection `projFinite hr0 n` has operator norm at most `1`. -/
theorem norm_projFinite_le {r : ℝ} (hr0 : 0 < r) (n : ℕ) : ‖projFinite hr0 n‖ ≤ 1 :=
  Submodule.starProjection_norm_le (finiteModeSubmodule r n)

/-- The range of `projFinite hr0 n` is `finiteModeSubmodule r n`. -/
theorem range_projFinite_eq_finiteModeSubmodule {r : ℝ} (hr0 : 0 < r) (n : ℕ) :
    LinearMap.range (projFinite hr0 n : AnnulusDualHardySpace r →ₗ[ℂ] AnnulusDualHardySpace r) =
      finiteModeSubmodule r n :=
  Submodule.range_starProjection (finiteModeSubmodule r n)

/-- The range of `projFinite hr0 n` is finite-dimensional. -/
theorem finiteDimensional_range_projFinite {r : ℝ} (hr0 : 0 < r) (n : ℕ) :
    FiniteDimensional ℂ
      (LinearMap.range (projFinite hr0 n :
        AnnulusDualHardySpace r →ₗ[ℂ] AnnulusDualHardySpace r)) := by
  rw [range_projFinite_eq_finiteModeSubmodule hr0 n]; infer_instance

/-- Characterization of the range of `projFinite hr0 n` as the span of `z^k` (`|k| < n`). -/
theorem range_projFinite_eq_span_laurentPolynomial {r : ℝ} (hr0 : 0 < r) (n : ℕ) :
    LinearMap.range (projFinite hr0 n : AnnulusDualHardySpace r →ₗ[ℂ] AnnulusDualHardySpace r) =
      Submodule.span ℂ
        ((fun k : ℤ ↦ ofLaurentPolynomial r (LaurentPolynomial.T k)) ''
          {k : ℤ | k.natAbs < n}) := by
  rw [range_projFinite_eq_finiteModeSubmodule hr0 n, finiteModeSubmodule]
  congr 2; ext k; exact mem_Ioo_neg_nat_iff n k

/-- Membership in the range of `projFinite hr0 n` as a finite linear combination of Laurent
monomials with frequencies in `Finset.Ioo (-n) n`. -/
theorem mem_range_projFinite_iff {r : ℝ} (hr0 : 0 < r) (n : ℕ) (f : AnnulusDualHardySpace r) :
    f ∈ LinearMap.range
        (projFinite hr0 n : AnnulusDualHardySpace r →ₗ[ℂ] AnnulusDualHardySpace r) ↔
      ∃ c : ℤ → ℂ, f = ∑ k ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ),
        c k • ofLaurentPolynomial r (LaurentPolynomial.T k) := by
  rw [range_projFinite_eq_finiteModeSubmodule hr0 n, finiteModeSubmodule]
  constructor
  · intro hf
    refine ⟨fun k ↦ coeffCLM r k f, ?_⟩
    have hproj : projFinite hr0 n f = f := by
      rwa [projFinite_def, Submodule.starProjection_eq_self_iff]
    nth_rw 1 [← hproj]
    rw [projFinite_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_onb_left hr0, onb_apply hr0, smul_smul,
      mul_right_comm ((r : ℂ) ^ k.natAbs) (coeffCLM r k f) ((r : ℂ) ^ k.natAbs)⁻¹,
      mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr0.ne')), one_mul]
  · rintro ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)

/-- Dimension of `finiteModeSubmodule r n`: `0` when `n = 0` and `2 * n - 1` when `n ≥ 1`. -/
theorem finrank_finiteModeSubmodule {r : ℝ} (hr0 : 0 < r) (n : ℕ) :
    Module.finrank ℂ (finiteModeSubmodule r n) = if n = 0 then 0 else 2 * n - 1 := by
  let s := Finset.Ioo (-(n : ℤ)) (n : ℤ)
  have hcard : Fintype.card s = if n = 0 then 0 else 2 * n - 1 := by
    rw [Fintype.card_coe, Int.card_Ioo]
    rcases n with _ | m <;> [simp; (simp only [Nat.succ_ne_zero, ↓reduceIte]; omega)]
  rw [← hcard]
  let bvec : s → finiteModeSubmodule r n := fun k ↦ ⟨onb hr0 k.val, by
    rw [finiteModeSubmodule_eq_span_onb hr0]
    exact Submodule.subset_span ⟨k.val, k.property, rfl⟩⟩
  have hli : LinearIndependent ℂ bvec :=
    ((onb hr0).orthonormal.linearIndependent.comp _ Subtype.coe_injective).of_comp
      (finiteModeSubmodule r n).subtype
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range bvec) := by
    rintro ⟨x, hx⟩ _
    rw [finiteModeSubmodule_eq_span_onb hr0] at hx
    have hset : (onb hr0 '' (s : Set ℤ)) = Set.range (fun k : s ↦ onb hr0 k.val) := by
      ext y; simp [s]
    rw [hset, Finsupp.mem_span_range_iff_exists_finsupp] at hx
    rcases hx with ⟨c, hc⟩
    rw [Finsupp.mem_span_range_iff_exists_finsupp]
    refine ⟨c, Subtype.ext ?_⟩
    simpa [bvec, Finsupp.linearCombination_apply, Finsupp.sum] using hc
  exact Module.finrank_eq_card_basis (Module.Basis.mk hli hspan)

/-- Strong convergence `projFinite hr0 n f → f` as `n → ∞`. -/
theorem tendsto_projFinite_self {r : ℝ} (hr0 : 0 < r) (f : AnnulusDualHardySpace r) :
    Tendsto (fun n : ℕ ↦ projFinite hr0 n f) atTop (𝓝 f) := by
  refine Submodule.starProjection_tendsto_self (finiteModeSubmodule r) (fun m n hmn ↦ ?_) f ?_
  · rw [finiteModeSubmodule_eq_span_onb hr0, finiteModeSubmodule_eq_span_onb hr0]
    exact Submodule.span_mono (Set.image_mono (Finset.Ioo_subset_Ioo (by omega) (by omega)))
  · rw [top_le_iff]
    refine le_antisymm le_top ?_
    calc
      (⊤ : Submodule ℂ (AnnulusDualHardySpace r))
          = (Submodule.span ℂ (Set.range (onb hr0))).topologicalClosure :=
        (onb hr0).dense_span.symm
      _ ≤ (⨆ n : ℕ, finiteModeSubmodule r n).topologicalClosure := by
        apply Submodule.topologicalClosure_mono
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        refine Submodule.mem_iSup_of_mem (k.natAbs + 1) ?_
        rw [finiteModeSubmodule_eq_span_onb hr0]
        exact Submodule.subset_span ⟨k, (mem_Ioo_neg_nat_iff (k.natAbs + 1) k).mpr (by omega), rfl⟩

/-- Hilbert–Schmidt energy of `T` as the iterated sum of squared matrix entries in `onb hr0`. -/
theorem hilbertSchmidtEnergy_onb_eq_tsum_tsum {r : ℝ} (hr0 : 0 < r)
    (T : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r) :
    T.hilbertSchmidtEnergy (onb hr0) =
      ∑' k : ℤ, ∑' l : ℤ, ‖⟪onb hr0 l, T (onb hr0 k)⟫_ℂ‖ₑ ^ 2 :=
  T.hilbertSchmidtEnergy_eq_tsum_tsum (onb hr0) (onb hr0)

/-- Hilbert–Schmidt energy of `T` over `ℤ × ℤ` in the orthonormal basis `onb hr0`. -/
theorem hilbertSchmidtEnergy_onb_eq_tsum_prod {r : ℝ} (hr0 : 0 < r)
    (T : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r) :
    T.hilbertSchmidtEnergy (onb hr0) =
      ∑' p : ℤ × ℤ, ‖⟪onb hr0 p.2, T (onb hr0 p.1)⟫_ℂ‖ₑ ^ 2 := by
  rw [hilbertSchmidtEnergy_onb_eq_tsum_tsum hr0 T, tsum_prod']

/-- Finiteness of `T.hilbertSchmidtEnergy (onb hr0)` is equivalent to square-summability of its
matrix entries. -/
theorem hilbertSchmidtEnergy_onb_ne_top_iff_summable {r : ℝ} (hr0 : 0 < r)
    (T : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r) :
    T.hilbertSchmidtEnergy (onb hr0) ≠ ∞ ↔
      Summable fun p : ℤ × ℤ ↦ ‖⟪onb hr0 p.2, T (onb hr0 p.1)⟫_ℂ‖ ^ 2 := by
  rw [hilbertSchmidtEnergy_onb_eq_tsum_prod hr0 T]
  convert tsum_eNorm_ne_top_iff_summable_norm
    (f := fun p : ℤ × ℤ ↦ ‖⟪onb hr0 p.2, T (onb hr0 p.1)⟫_ℂ‖ ^ 2) using 2 <;>
    simp [eNorm_pow, eNorm_norm]

/-- Squared Hilbert–Schmidt norm expressed as the `ℤ × ℤ` series of squared matrix entries. -/
theorem sq_hilbertSchmidtNorm_eq_tsum_prod {r : ℝ} (hr0 : 0 < r)
    {T : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r}
    (hT : Summable fun p : ℤ × ℤ ↦ ‖⟪onb hr0 p.2, T (onb hr0 p.1)⟫_ℂ‖ ^ 2) :
    T.hilbertSchmidtNorm ^ 2 = ∑' p : ℤ × ℤ, ‖⟪onb hr0 p.2, T (onb hr0 p.1)⟫_ℂ‖ ^ 2 := by
  rw [T.sq_hilbertSchmidtNorm (onb hr0), hilbertSchmidtEnergy_onb_eq_tsum_prod hr0 T]
  have hreal : (∑' p : ℤ × ℤ, ‖⟪onb hr0 p.2, T (onb hr0 p.1)⟫_ℂ‖ₑ ^ 2) =
      ENNReal.ofReal (∑' p : ℤ × ℤ, ‖⟪onb hr0 p.2, T (onb hr0 p.1)⟫_ℂ‖ ^ 2) := by
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hT).symm
  rw [hreal, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)]

private lemma inner_sub_projFinite_onb {r : ℝ} (hr0 : 0 < r) (n : ℕ)
    (T : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r) (l k : ℤ) :
    ⟪onb hr0 l, (T - projFinite hr0 n ∘L T ∘L projFinite hr0 n) (onb hr0 k)⟫_ℂ =
      if k.natAbs < n ∧ l.natAbs < n then 0 else ⟪onb hr0 l, T (onb hr0 k)⟫_ℂ := by
  rw [sub_apply, inner_sub_right, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← inner_projFinite_left hr0 n, projFinite_onb, projFinite_onb]
  by_cases hk : k.natAbs < n <;> by_cases hl : l.natAbs < n <;> simp [hk, hl]

/-- Hilbert–Schmidt energy of the Galerkin tail `T - P_n T P_n` in `onb hr0`. -/
theorem hilbertSchmidtEnergy_sub_projFinite {r : ℝ} (hr0 : 0 < r) (n : ℕ)
    (T : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r) :
    (T - projFinite hr0 n ∘L T ∘L projFinite hr0 n).hilbertSchmidtEnergy (onb hr0) =
      ∑' k : ℤ, ∑' l : ℤ,
        if k.natAbs < n ∧ l.natAbs < n then 0 else ‖⟪onb hr0 l, T (onb hr0 k)⟫_ℂ‖ₑ ^ 2 := by
  rw [hilbertSchmidtEnergy_onb_eq_tsum_tsum hr0]
  refine tsum_congr fun k ↦ tsum_congr fun l ↦ ?_
  rw [inner_sub_projFinite_onb]
  split_ifs <;> simp

/-- Real squared Hilbert–Schmidt norm of the Galerkin tail `T - P_n T P_n`. -/
theorem sq_hilbertSchmidtNorm_sub_projFinite_eq_tsum {r : ℝ} (hr0 : 0 < r) (n : ℕ)
    {T : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r}
    (hT : Summable fun p : ℤ × ℤ ↦ ‖⟪onb hr0 p.2, T (onb hr0 p.1)⟫_ℂ‖ ^ 2) :
    (T - projFinite hr0 n ∘L T ∘L projFinite hr0 n).hilbertSchmidtNorm ^ 2 =
      ∑' p : ℤ × ℤ,
        if p.1.natAbs < n ∧ p.2.natAbs < n then 0
        else ‖⟪onb hr0 p.2, T (onb hr0 p.1)⟫_ℂ‖ ^ 2 := by
  have hs : Summable fun p : ℤ × ℤ ↦
      ‖⟪onb hr0 p.2, (T - projFinite hr0 n ∘L T ∘L projFinite hr0 n) (onb hr0 p.1)⟫_ℂ‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hT
    rw [inner_sub_projFinite_onb]
    split_ifs <;> simp
  rw [sq_hilbertSchmidtNorm_eq_tsum_prod hr0 hs]
  refine tsum_congr fun p ↦ ?_
  rw [inner_sub_projFinite_onb]
  split_ifs <;> simp

/-- Operator norm squared bound for the Galerkin tail `‖T - P_n T P_n‖^2` via its Hilbert–Schmidt
tail series. -/
theorem opNorm_sq_sub_projFinite_le {r : ℝ} (hr0 : 0 < r) (n : ℕ)
    {T : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r}
    (hT : Summable fun p : ℤ × ℤ ↦ ‖⟪onb hr0 p.2, T (onb hr0 p.1)⟫_ℂ‖ ^ 2) :
    ‖T - projFinite hr0 n ∘L T ∘L projFinite hr0 n‖ ^ 2 ≤
      ∑' p : ℤ × ℤ,
        if p.1.natAbs < n ∧ p.2.natAbs < n then 0
        else ‖⟪onb hr0 p.2, T (onb hr0 p.1)⟫_ℂ‖ ^ 2 := by
  have hs : Summable fun p : ℤ × ℤ ↦
      ‖⟪onb hr0 p.2, (T - projFinite hr0 n ∘L T ∘L projFinite hr0 n) (onb hr0 p.1)⟫_ℂ‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hT
    rw [inner_sub_projFinite_onb]
    split_ifs <;> simp
  have hfin : (T - projFinite hr0 n ∘L T ∘L projFinite hr0 n).hilbertSchmidtEnergy (onb hr0) ≠ ∞ :=
    (hilbertSchmidtEnergy_onb_ne_top_iff_summable hr0 _).mpr hs
  have hle := ContinuousLinearMap.norm_le_hilbertSchmidtNorm _ (onb hr0) hfin
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq
    (sq_hilbertSchmidtNorm_sub_projFinite_eq_tsum hr0 n hT)

/-- Finite-rank operator on `AnnulusDualHardySpace r` (`0 < r`) whose matrix entries in `onb hr0`
on `Finset.Ioo (-n) n` are `A l k = ⟪onb hr0 l, T (onb hr0 k)⟫`. -/
def matrixToDualHardyOp {r : ℝ} (hr0 : 0 < r) (n : ℕ)
    (A : Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ) :
    AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r :=
  ∑ k : Finset.Ioo (-(n : ℤ)) (n : ℤ), ∑ l : Finset.Ioo (-(n : ℤ)) (n : ℤ),
    A l k • ((innerSL ℂ (onb hr0 k.val)).smulRight (onb hr0 l.val))

/-- Pointwise evaluation formula for `matrixToDualHardyOp hr0 n A`. -/
theorem matrixToDualHardyOp_apply {r : ℝ} (hr0 : 0 < r) (n : ℕ)
    (A : Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ)
    (f : AnnulusDualHardySpace r) :
    matrixToDualHardyOp hr0 n A f =
      ∑ k : Finset.Ioo (-(n : ℤ)) (n : ℤ), ∑ l : Finset.Ioo (-(n : ℤ)) (n : ℤ),
        (A l k * ⟪onb hr0 k.val, f⟫_ℂ) • onb hr0 l.val := by
  simp only [matrixToDualHardyOp, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, mul_smul]

/-- Action of `matrixToDualHardyOp hr0 n A` on the basis vector `onb hr0 k`. -/
theorem matrixToDualHardyOp_onb {r : ℝ} (hr0 : 0 < r) (n : ℕ)
    (A : Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ) (k : ℤ) :
    matrixToDualHardyOp hr0 n A (onb hr0 k) =
      if hk : k ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ) then
        ∑ l : Finset.Ioo (-(n : ℤ)) (n : ℤ), A l ⟨k, hk⟩ • onb hr0 l.val
      else 0 := by
  rw [matrixToDualHardyOp_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Finset.Ioo (-(n : ℤ)) (n : ℤ))]
    · exact Finset.sum_congr rfl fun l _ ↦ by simp only [inner_onb_onb, ↓reduceIte, mul_one]
    · intro j _ hjk
      have hjne : j.val ≠ k := fun h ↦ hjk (Subtype.ext h)
      exact Finset.sum_eq_zero fun l _ ↦ by
        simp only [inner_onb_onb, hjne, ↓reduceIte, mul_zero, zero_smul]
    · intro hk'; exact (hk' (Finset.mem_univ _)).elim
  · exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ by
      have hjne : j.val ≠ k := fun h ↦ hk (h ▸ j.property)
      simp only [inner_onb_onb, hjne, ↓reduceIte, mul_zero, zero_smul]

@[simp]
theorem inner_onb_matrixToDualHardyOp_onb {r : ℝ} (hr0 : 0 < r) (n : ℕ)
    (A : Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ) (l k : ℤ) :
    ⟪onb hr0 l, matrixToDualHardyOp hr0 n A (onb hr0 k)⟫_ℂ =
      if hl : l ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ) then
        if hk : k ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ) then A ⟨l, hl⟩ ⟨k, hk⟩ else 0
      else 0 := by
  rw [matrixToDualHardyOp_onb]
  split_ifs with hk hl hl'
  · rw [inner_sum, Finset.sum_eq_single (⟨l, hl⟩ : Finset.Ioo (-(n : ℤ)) (n : ℤ))]
    · simp only [inner_smul_right, inner_onb_onb, ↓reduceIte, mul_one]
    · intro j _ hjl
      have hjne : l ≠ j.val := fun h ↦ hjl (Subtype.ext h.symm)
      simp only [inner_smul_right, inner_onb_onb, hjne, ↓reduceIte, mul_zero]
    · intro hl''; exact (hl'' (Finset.mem_univ _)).elim
  · rw [inner_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have hjne : l ≠ j.val := fun h ↦ hl (h ▸ j.property)
      simp only [inner_smul_right, inner_onb_onb, hjne, ↓reduceIte, mul_zero]
  · simp
  · simp

/-- Additivity of `matrixToDualHardyOp`. -/
theorem matrixToDualHardyOp_add {r : ℝ} (hr0 : 0 < r) (n : ℕ)
    (A B : Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ) :
    matrixToDualHardyOp hr0 n (A + B) =
      matrixToDualHardyOp hr0 n A + matrixToDualHardyOp hr0 n B := by
  simp only [matrixToDualHardyOp, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

/-- Subtractivity of `matrixToDualHardyOp`. -/
theorem matrixToDualHardyOp_sub {r : ℝ} (hr0 : 0 < r) (n : ℕ)
    (A B : Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ) :
    matrixToDualHardyOp hr0 n (A - B) =
      matrixToDualHardyOp hr0 n A - matrixToDualHardyOp hr0 n B := by
  simp only [matrixToDualHardyOp, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `matrixToDualHardyOp`. -/
theorem matrixToDualHardyOp_smul {r : ℝ} (hr0 : 0 < r) (n : ℕ) (c : ℂ)
    (A : Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ) :
    matrixToDualHardyOp hr0 n (c • A) = c • matrixToDualHardyOp hr0 n A := by
  simp only [matrixToDualHardyOp, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

@[simp]
theorem matrixToDualHardyOp_one {r : ℝ} (hr0 : 0 < r) (n : ℕ) :
    matrixToDualHardyOp hr0 n 1 = projFinite hr0 n := by
  apply clm_ext_onb hr0
  intro k
  apply (onb hr0).repr.injective
  ext l
  simp only [HilbertBasis.repr_apply_apply, inner_onb_matrixToDualHardyOp_onb, projFinite_onb]
  by_cases hk : k.natAbs < n
  · have hk' : k ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ) := (mem_Ioo_neg_nat_iff n k).mpr hk
    by_cases hl : l ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ)
    · simp only [hk, ↓reduceIte, hl, ↓reduceDIte, hk', Matrix.one_apply]
      by_cases hlk : l = k
      · subst hlk; simp only [↓reduceIte, inner_onb_onb]
      · have hne : (⟨l, hl⟩ : Finset.Ioo (-(n : ℤ)) (n : ℤ)) ≠ ⟨k, hk'⟩ :=
          fun h ↦ hlk (congrArg Subtype.val h)
        simp only [hne, ↓reduceIte, inner_onb_onb, hlk]
    · have hlk : l ≠ k := fun h ↦ hl (h ▸ hk')
      simp only [hk, ↓reduceIte, hl, ↓reduceDIte, inner_onb_onb, hlk]
  · have hk' : k ∉ Finset.Ioo (-(n : ℤ)) (n : ℤ) := mt (mem_Ioo_neg_nat_iff n k).mp hk
    simp [hk, hk']

/-- Multiplicativity of `matrixToDualHardyOp`. -/
theorem matrixToDualHardyOp_mul {r : ℝ} (hr0 : 0 < r) (n : ℕ)
    (A B : Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ) :
    matrixToDualHardyOp hr0 n (A * B) =
      matrixToDualHardyOp hr0 n A ∘L matrixToDualHardyOp hr0 n B := by
  apply clm_ext_onb hr0
  intro k
  rw [ContinuousLinearMap.comp_apply]
  apply (onb hr0).repr.injective
  ext l
  simp only [HilbertBasis.repr_apply_apply, inner_onb_matrixToDualHardyOp_onb]
  by_cases hk : k ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ)
  · rw [matrixToDualHardyOp_onb]; simp only [hk, ↓reduceDIte, map_sum, inner_sum]
    simp_rw [map_smul, inner_smul_right, inner_onb_matrixToDualHardyOp_onb]
    by_cases hl : l ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ)
    · simp only [hl, ↓reduceDIte, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [j.property, mul_comm]
    · simp [hl]
  · rw [matrixToDualHardyOp_onb]; simp [hk]

/-- Galerkin truncation `P_n T P_n` equals `matrixToDualHardyOp` applied to the `(Ioo (-n) n)`
Gram matrix of `T`. -/
theorem projFinite_comp_comp_projFinite_eq_matrixToDualHardyOp {r : ℝ} (hr0 : 0 < r) (n : ℕ)
    (T : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r) :
    projFinite hr0 n ∘L T ∘L projFinite hr0 n =
      matrixToDualHardyOp hr0 n
        (Matrix.of fun l k : Finset.Ioo (-(n : ℤ)) (n : ℤ) ↦ ⟪onb hr0 l.val,
          T (onb hr0 k.val)⟫_ℂ) := by
  apply clm_ext_onb hr0
  intro k
  apply (onb hr0).repr.injective
  ext l
  simp only [HilbertBasis.repr_apply_apply, ContinuousLinearMap.comp_apply,
    inner_onb_matrixToDualHardyOp_onb, Matrix.of_apply]
  rw [← inner_projFinite_left hr0 n, projFinite_onb, projFinite_onb]
  by_cases hk : k.natAbs < n <;> by_cases hl : l.natAbs < n
  · simp [hk, hl, (mem_Ioo_neg_nat_iff n k).mpr hk, (mem_Ioo_neg_nat_iff n l).mpr hl]
  · simp [hk, hl, mt (mem_Ioo_neg_nat_iff n l).mp hl]
  · simp [hk, hl, mt (mem_Ioo_neg_nat_iff n k).mp hk]
  · simp [hk, hl, mt (mem_Ioo_neg_nat_iff n l).mp hl]

/-- Hilbert–Schmidt energy of `matrixToDualHardyOp hr0 n A` equals the Frobenius energy of `A`. -/
theorem hilbertSchmidtEnergy_matrixToDualHardyOp {r : ℝ} (hr0 : 0 < r) (n : ℕ)
    (A : Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ) :
    (matrixToDualHardyOp hr0 n A).hilbertSchmidtEnergy (onb hr0) =
      ∑ k : Finset.Ioo (-(n : ℤ)) (n : ℤ), ∑ l : Finset.Ioo (-(n : ℤ)) (n : ℤ), ‖A l k‖ₑ ^ 2 := by
  rw [hilbertSchmidtEnergy_onb_eq_tsum_tsum hr0]
  have houter (k : ℤ) :
      (∑' l : ℤ, ‖⟪onb hr0 l, matrixToDualHardyOp hr0 n A (onb hr0 k)⟫_ℂ‖ₑ ^ 2) =
        if hk : k ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ) then
          ∑ l : Finset.Ioo (-(n : ℤ)) (n : ℤ), ‖A l ⟨k, hk⟩‖ₑ ^ 2
        else 0 := by
    by_cases hk : k ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ)
    · simp only [hk, ↓reduceDIte]
      have hsub :
          (∑' l : ℤ, ‖⟪onb hr0 l, matrixToDualHardyOp hr0 n A (onb hr0 k)⟫_ℂ‖ₑ ^ 2) =
          ∑ l ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ),
            ‖⟪onb hr0 l, matrixToDualHardyOp hr0 n A (onb hr0 k)⟫_ℂ‖ₑ ^ 2 :=
        tsum_eq_sum fun l hl ↦ by simp [hl]
      rw [hsub, ← Finset.sum_coe_sort (Finset.Ioo (-(n : ℤ)) (n : ℤ))]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [l.property, hk]
    · simp [hk]
  simp_rw [houter]
  rw [tsum_eq_sum (s := Finset.Ioo (-(n : ℤ)) (n : ℤ)) fun k hk ↦ by simp [hk],
    ← Finset.sum_coe_sort (Finset.Ioo (-(n : ℤ)) (n : ℤ))]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [k.property]

/-- Squared Hilbert–Schmidt norm of `matrixToDualHardyOp hr0 n A` equals `∑ k l, ‖A l k‖ ^ 2`. -/
theorem sq_hilbertSchmidtNorm_matrixToDualHardyOp {r : ℝ} (hr0 : 0 < r) (n : ℕ)
    (A : Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ) :
    (matrixToDualHardyOp hr0 n A).hilbertSchmidtNorm ^ 2 =
      ∑ k : Finset.Ioo (-(n : ℤ)) (n : ℤ), ∑ l : Finset.Ioo (-(n : ℤ)) (n : ℤ), ‖A l k‖ ^ 2 := by
  rw [(matrixToDualHardyOp hr0 n A).sq_hilbertSchmidtNorm (onb hr0),
    hilbertSchmidtEnergy_matrixToDualHardyOp hr0 n A]
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [Finset.sum_congr rfl fun k _ ↦
      (ENNReal.ofReal_sum_of_nonneg fun l _ ↦ sq_nonneg (‖A l k‖)).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg (‖A l k‖)]
  exact ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Squared Hilbert–Schmidt norm of `P_n T P_n - matrixToDualHardyOp hr0 n A`. -/
theorem sq_hilbertSchmidtNorm_projFinite_comp_sub_matrixToDualHardyOp {r : ℝ} (hr0 : 0 < r)
    (n : ℕ) (T : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r)
    (A : Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ) :
    (projFinite hr0 n ∘L T ∘L projFinite hr0 n -
        matrixToDualHardyOp hr0 n A).hilbertSchmidtNorm ^ 2 =
      ∑ k : Finset.Ioo (-(n : ℤ)) (n : ℤ), ∑ l : Finset.Ioo (-(n : ℤ)) (n : ℤ),
        ‖⟪onb hr0 l.val, T (onb hr0 k.val)⟫_ℂ - A l k‖ ^ 2 := by
  rw [projFinite_comp_comp_projFinite_eq_matrixToDualHardyOp hr0 n T,
    ← matrixToDualHardyOp_sub hr0 n, sq_hilbertSchmidtNorm_matrixToDualHardyOp hr0 n]
  rfl

/-- Every finite-matrix operator `matrixToDualHardyOp hr0 n A` is compact. -/
theorem isCompactOperator_matrixToDualHardyOp {r : ℝ} (hr0 : 0 < r) (n : ℕ)
    (A : Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ) :
    IsCompactOperator (matrixToDualHardyOp hr0 n A) := by
  rw [matrixToDualHardyOp, FunLike.coe_sum]
  refine Finset.sum_induction _ (fun (f : AnnulusDualHardySpace r → AnnulusDualHardySpace r) ↦
      IsCompactOperator f) (fun _ _ ha hb ↦ ha.add hb) isCompactOperator_zero fun k _ ↦ ?_
  rw [FunLike.coe_sum]
  refine Finset.sum_induction _ (fun (f : AnnulusDualHardySpace r → AnnulusDualHardySpace r) ↦
      IsCompactOperator f) (fun _ _ ha hb ↦ ha.add hb) isCompactOperator_zero fun l _ ↦ ?_
  rw [FunLike.coe_smul]
  exact ((isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (onb hr0 k.val))).clm_comp
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (onb hr0 l.val))).smul (A l k)

/-! ### 3. Concrete Non-Vacuity and Benchmark Witnesses -/

/-- The dual Hardy–Hilbert space $H^2(A_{1/2}^c)$ is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_half :
    ¬ FiniteDimensional ℂ (AnnulusDualHardySpace (1 / 2 : ℝ)) :=
  not_finiteDimensional (by norm_num)

/-- Norm benchmark on $H^2(A_{1/2}^c)$: `‖z^k‖ = (1/2) ^ |k|`. -/
theorem norm_ofLaurentPolynomial_half_T (k : ℤ) :
    ‖ofLaurentPolynomial (1 / 2 : ℝ) (LaurentPolynomial.T k)‖ = (1 / 2 : ℝ) ^ k.natAbs := by
  rw [norm_ofLaurentPolynomial_T, dualHardyWeight_of_pos (by norm_num)]

/-- Benchmark identification on $H^2(A_{1/2}^c)$: embedding `z ↦ z⁻¹` from `Metric.sphere 0 1`
recovers `ofLaurentPolynomial (1 / 2) (LaurentPolynomial.T (-1))`. -/
theorem ofCircleFun_inv_half_eq :
    ofCircleFun (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (fun z ↦ z⁻¹)
        (continuousOn_inv₀.mono fun z hz ↦ by
          simpa [Metric.mem_sphere, dist_zero_right, norm_eq_zero] using
            ne_of_eq_of_ne (Metric.mem_sphere.mp hz) one_ne_zero) =
      ofLaurentPolynomial (1 / 2 : ℝ) (LaurentPolynomial.T (-1)) := by
  simpa [zpow_neg_one] using
    ofCircleFun_zpow (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (-1)

end AnnulusDualHardySpace

end Complex
