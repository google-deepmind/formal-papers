module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.BesselCommutator
public import PaperLib.Analysis.PseudodifferentialHyperbolic.SmoothMatrix

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.LaplacianResolvent
public import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Friedrichs Mollifiers, Global Linear Banach ODEs, and Hermitian IBP

This module supplies the regularization, ODE, and integration-by-parts infrastructure for the
Friedrichs–Kato theorem on linear symmetric hyperbolic systems:

1. **Friedrichs mollifiers `J_ε`**: self-adjoint contractions `mollifierL2 ε`, `mollifierCLM s ε`,
   and smoothing lifts `mollifierLiftCLM s hε : H^s →L[ℂ] H^{s + 2}` with symbol
   `(ε² ‖ξ‖² + 1)⁻¹`, `O(|ε|)` approximation rate on `H^{s + 1}`, strong convergence on `H^s`,
   and uniform convergence on continuous trajectories `[0, T] → H^s`.
2. **Global linear Banach-space ODEs**: Picard iteration on `C([0, T], X)` yielding global `C¹`
   solutions to `∂_t u = L(t) u + g(t)`, `u(0) = u₀`.
3. **Hermitian integration by parts on `H^{r + 1}`** for arbitrary real `r`.

## Main declarations

* `TauCeti.mollifierL2`, `TauCeti.mollifierCLM`, `TauCeti.mollifierLiftCLM`,
  `TauCeti.norm_sub_mollifierCLM_le_of_inclusion`, `TauCeti.tendsto_mollifierCLM_zero`,
  `TauCeti.uniform_tendsto_mollifierCLM_on_Icc`
* `TauCeti.hasDerivWithinAt_integral_Icc`, `TauCeti.exists_linear_ode_solution_Icc`
* `TauCeti.hermitian_ibp_bessel`
-/

public section

noncomputable section

open MeasureTheory Filter Real FourierTransform Set
open BesselPotentialSpace (inclusion besselLineDerivCLM toLpₗᵢ)
open EuclideanSpace (single)
open scoped ENNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace InnerProductSpace
  LineDeriv ContDiff Topology

namespace TauCeti

/-! ### Section 3: Friedrichs mollifiers on `L²` and `H^s` -/

section Mollifier

variable {d : ℕ}

private def mollSym (ε : ℝ) (ξ : CoordinateSpace d) : ℂ :=
  (((ε ^ 2 * ‖ξ‖ ^ 2 + 1)⁻¹ : ℝ) : ℂ)

private lemma continuous_mollSym (ε : ℝ) : Continuous (mollSym (d := d) ε) :=
  Complex.continuous_ofReal.comp <|
    Continuous.inv₀ (by fun_prop) fun ξ ↦ by positivity

private lemma norm_mollSym_le_one (ε : ℝ) (ξ : CoordinateSpace d) :
    ‖mollSym ε ξ‖ ≤ 1 := by
  rw [mollSym, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ε, sq_nonneg ‖ξ‖])

/-- Friedrichs mollifier `J_ε` on `L²(ℝ^d, ℂ)` with Fourier symbol `(ε² ‖ξ‖² + 1)⁻¹`. -/
def mollifierL2 (ε : ℝ) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
  (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).symm.toLinearIsometry.toContinuousLinearMap ∘L
    scalarMulL2 (mollSym ε) (continuous_mollSym ε) ⟨1, norm_mollSym_le_one ε⟩ ∘L
    (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).toLinearIsometry.toContinuousLinearMap

/-- Friedrichs mollifier `J_ε` on `H^s(ℝ^d, ℂ)` for arbitrary real order `s`. -/
def mollifierCLM (s ε : ℝ) :
    H^{s}(CoordinateSpace d, ℂ) →L[ℂ] H^{s}(CoordinateSpace d, ℂ) :=
  (toLpₗᵢ (CoordinateSpace d) ℂ s 2).symm.toLinearIsometry.toContinuousLinearMap ∘L
    mollifierL2 ε ∘L
    (toLpₗᵢ (CoordinateSpace d) ℂ s 2).toLinearIsometry.toContinuousLinearMap

private def mollLiftSym (ε : ℝ) (ξ : CoordinateSpace d) : ℂ :=
  ((((1 + ‖ξ‖ ^ 2) * (ε ^ 2 * ‖ξ‖ ^ 2 + 1)⁻¹ : ℝ) : ℂ))

private lemma continuous_mollLiftSym (ε : ℝ) : Continuous (mollLiftSym (d := d) ε) :=
  Complex.continuous_ofReal.comp <|
    (by fun_prop : Continuous fun ξ : CoordinateSpace d ↦ 1 + ‖ξ‖ ^ 2).mul
      (Continuous.inv₀ (by fun_prop) fun ξ ↦ by positivity)

private lemma norm_mollLiftSym_le {ε : ℝ} (hε : 0 < ε) (ξ : CoordinateSpace d) :
    ‖mollLiftSym ε ξ‖ ≤ max 1 (ε ^ 2)⁻¹ := by
  rw [mollLiftSym, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < ε ^ 2 * ‖ξ‖ ^ 2 + 1)]
  have h1 : (1 : ℝ) ≤ max 1 (ε ^ 2)⁻¹ := le_max_left _ _
  have h2 : (ε ^ 2)⁻¹ ≤ max 1 (ε ^ 2)⁻¹ := le_max_right _ _
  have h3 : ‖ξ‖ ^ 2 ≤ max 1 (ε ^ 2)⁻¹ * (ε ^ 2 * ‖ξ‖ ^ 2) := by
    calc ‖ξ‖ ^ 2 = (ε ^ 2)⁻¹ * (ε ^ 2 * ‖ξ‖ ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε.ne'), one_mul]
      _ ≤ max 1 (ε ^ 2)⁻¹ * (ε ^ 2 * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
  linarith

/-- Smoothing lift of the Friedrichs mollifier `J_ε : H^s(ℝ^d, ℂ) →L[ℂ] H^{s + 2}(ℝ^d, ℂ)` for
`ε > 0`. -/
def mollifierLiftCLM (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    H^{s}(CoordinateSpace d, ℂ) →L[ℂ] H^{s + 2}(CoordinateSpace d, ℂ) :=
  (toLpₗᵢ (CoordinateSpace d) ℂ (s + 2) 2).symm.toLinearIsometry.toContinuousLinearMap ∘L
    (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).symm.toLinearIsometry.toContinuousLinearMap ∘L
    scalarMulL2 (mollLiftSym ε) (continuous_mollLiftSym ε)
      ⟨max 1 (ε ^ 2)⁻¹, norm_mollLiftSym_le hε⟩ ∘L
    (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).toLinearIsometry.toContinuousLinearMap ∘L
    (toLpₗᵢ (CoordinateSpace d) ℂ s 2).toLinearIsometry.toContinuousLinearMap

private lemma scalarMulL2_congr_apply {a b : CoordinateSpace d → ℂ}
    (ha : Continuous a) (hb : Continuous b)
    (hba : ∃ C, ∀ x, ‖a x‖ ≤ C) (hbb : ∃ C, ∀ x, ‖b x‖ ≤ C) (hab : ∀ x, a x = b x)
    (f : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    scalarMulL2 a ha hba f = scalarMulL2 b hb hbb f := by
  rw [scalarMulL2_eq_iff]
  filter_upwards [coeFn_scalarMulL2 b hb hbb f] with x hx
  rw [hx, hab x]

@[simp]
theorem toLp_mollifierCLM (s ε : ℝ) (u : H^{s}(CoordinateSpace d, ℂ)) :
    (mollifierCLM s ε u).toLp = mollifierL2 ε u.toLp := by
  simp [mollifierCLM]

@[simp]
theorem mollifierL2_zero :
    mollifierL2 (d := d) 0 = ContinuousLinearMap.id ℂ _ := by
  ext1 u
  simp only [mollifierL2, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, ContinuousLinearMap.id_apply]
  rw [scalarMulL2_congr_apply (b := fun _ ↦ (1 : ℂ)) (continuous_mollSym 0) continuous_const
    ⟨1, norm_mollSym_le_one 0⟩ ⟨1, fun _ ↦ by simp⟩ (fun ξ ↦ by simp [mollSym]),
    scalarMulL2_one, ContinuousLinearMap.id_apply, LinearIsometryEquiv.symm_apply_apply]

@[simp]
theorem mollifierCLM_zero (s : ℝ) :
    mollifierCLM (d := d) s 0 = ContinuousLinearMap.id ℂ _ := by
  ext1 u
  apply BesselPotentialSpace.injective_toLp _ _ _ _
  simp [toLp_mollifierCLM]

theorem norm_mollifierL2_le_one (ε : ℝ) : ‖mollifierL2 (d := d) ε‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  simp only [mollifierL2, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map, one_mul]
  have h := (scalarMulL2 (mollSym ε) (continuous_mollSym ε)
    ⟨1, norm_mollSym_le_one ε⟩).le_of_opNorm_le
    (norm_scalarMulL2_le _ _ zero_le_one (norm_mollSym_le_one ε))
    ((Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ) u)
  simpa [LinearIsometryEquiv.norm_map] using h

theorem norm_mollifierCLM_le_one (s ε : ℝ) : ‖mollifierCLM (d := d) s ε‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [← BesselPotentialSpace.norm_toLp_eq, toLp_mollifierCLM, one_mul,
    ← BesselPotentialSpace.norm_toLp_eq]
  simpa using (mollifierL2 ε).le_of_opNorm_le (norm_mollifierL2_le_one ε) u.toLp

theorem adjoint_mollifierL2 (ε : ℝ)
    (f g : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    ⟪mollifierL2 ε f, g⟫_ℂ = ⟪f, mollifierL2 ε g⟫_ℂ := by
  let F := Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ
  have h1 : ⟪mollifierL2 ε f, g⟫_ℂ = ⟪F (mollifierL2 ε f), F g⟫_ℂ :=
    (F.inner_map_map _ _).symm
  have h2 : ⟪f, mollifierL2 ε g⟫_ℂ = ⟪F f, F (mollifierL2 ε g)⟫_ℂ :=
    (F.inner_map_map _ _).symm
  rw [h1, h2]
  simp only [mollifierL2, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply, F]
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_scalarMulL2]
  congr 1
  exact scalarMulL2_congr_apply _ _ _ _
    (fun ξ ↦ by rw [mollSym, Complex.star_def, Complex.conj_ofReal]) _

/-- Fourier characterization of `BesselPotentialSpace.inclusion h` for all real `s₁ ≤ s₂`. -/
theorem fourier_inclusion_toLp_eq {s₁ s₂ : ℝ} (h : s₁ ≤ s₂)
    (u : H^{s₂}(CoordinateSpace d, ℂ)) :
    (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ) (inclusion h u).toLp =
      scalarMulL2 (fun ξ : CoordinateSpace d ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2) : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp <|
          Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity))
        ⟨1, fun ξ ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _))
            (by linarith)⟩
        ((Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ) u.toLp) := by
  let w : CoordinateSpace d → ℂ :=
    fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2) : ℝ) : ℂ)
  have hw_cont : Continuous w := Complex.continuous_ofReal.comp <|
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
  have hw_bd : ∃ C, ∀ ξ, ‖w ξ‖ ≤ C := ⟨1, fun ξ ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _))
      (by linarith)⟩
  let L₁ : H^{s₂}(CoordinateSpace d, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
    (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).toLinearIsometry.toContinuousLinearMap ∘L
      (toLpₗᵢ (CoordinateSpace d) ℂ s₁ 2).toLinearIsometry.toContinuousLinearMap ∘L inclusion h
  let L₂ : H^{s₂}(CoordinateSpace d, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
    scalarMulL2 w hw_cont hw_bd ∘L
      (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).toLinearIsometry.toContinuousLinearMap ∘L
      (toLpₗᵢ (CoordinateSpace d) ℂ s₂ 2).toLinearIsometry.toContinuousLinearMap
  have hF_lp : ∀ ψ : 𝓢(CoordinateSpace d, ℂ),
      (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ) (ψ.toLp 2 volume) = (𝓕 ψ).toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq
  have hEq : L₁ = L₂ :=
    BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun φ ↦ by
      simp only [L₁, L₂, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, BesselPotentialSpace.toLpₗᵢ_apply,
        BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
        SchwartzMap.toLp_toBesselPotentialSpaceCLM]
      rw [hF_lp, hF_lp]
      have hw_tg : w.HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth.comp
        (Function.hasTemperateGrowth_one_add_norm_sq_rpow (CoordinateSpace d) ((s₁ - s₂) / 2))
      rw [scalarMulL2_toLp_schwartz hw_tg hw_bd]
      congr 1
      refine SchwartzMap.ext fun ξ ↦ ?_
      have htg₁ : (fun η : CoordinateSpace d ↦
          (((1 + ‖η‖ ^ 2) ^ (s₁ / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
        Complex.ofRealCLM.hasTemperateGrowth.comp
          (Function.hasTemperateGrowth_one_add_norm_sq_rpow (CoordinateSpace d) (s₁ / 2))
      have htg₂ : (fun η : CoordinateSpace d ↦
          (((1 + ‖η‖ ^ 2) ^ (s₂ / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
        Complex.ofRealCLM.hasTemperateGrowth.comp
          (Function.hasTemperateGrowth_one_add_norm_sq_rpow (CoordinateSpace d) (s₂ / 2))
      rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
        SchwartzMap.smulLeftCLM_apply_apply htg₁, SchwartzMap.smulLeftCLM_apply_apply hw_tg,
        SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
        SchwartzMap.smulLeftCLM_apply_apply htg₂, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc]
      congr 1
      simp only [w, ← Complex.ofReal_mul,
        ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
      congr 2
      ring
  simpa only [L₁, L₂, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, BesselPotentialSpace.toLpₗᵢ_apply] using
    congrArg (fun T ↦ T u) hEq

theorem inclusion_mollifierCLM {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (ε : ℝ)
    (u : H^{s₂}(CoordinateSpace d, ℂ)) :
    inclusion h (mollifierCLM s₂ ε u) = mollifierCLM s₁ ε (inclusion h u) := by
  apply BesselPotentialSpace.injective_toLp _ _ _ _
  apply (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).injective
  rw [fourier_inclusion_toLp_eq h, toLp_mollifierCLM, toLp_mollifierCLM]
  simp only [mollifierL2, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
  rw [fourier_inclusion_toLp_eq h, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply, scalarMulL2_comp, scalarMulL2_comp]
  exact scalarMulL2_congr_apply _ _ _ _ (fun ξ ↦ by ring) _

theorem inclusion_mollifierLiftCLM (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (u : H^{s}(CoordinateSpace d, ℂ)) :
    inclusion (show s ≤ s + 2 by linarith) (mollifierLiftCLM s hε u) = mollifierCLM s ε u := by
  apply BesselPotentialSpace.injective_toLp _ _ _ _
  apply (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).injective
  rw [fourier_inclusion_toLp_eq, toLp_mollifierCLM, ← BesselPotentialSpace.toLpₗᵢ_apply]
  simp only [mollifierLiftCLM, mollifierL2, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply]
  rw [BesselPotentialSpace.toLpₗᵢ_apply, ← ContinuousLinearMap.comp_apply, scalarMulL2_comp]
  refine scalarMulL2_congr_apply _ _ _ _ (fun ξ ↦ ?_) _
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  simp only [mollLiftSym, mollSym, show (s - (s + 2)) / 2 = -1 by ring, Real.rpow_neg_one,
    ← Complex.ofReal_mul]
  congr 1
  rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

theorem mollifierLiftCLM_inclusion (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (v : H^{s + 2}(CoordinateSpace d, ℂ)) :
    mollifierLiftCLM s hε (inclusion (show s ≤ s + 2 by linarith) v) =
      mollifierCLM (s + 2) ε v := by
  apply BesselPotentialSpace.injective_toLp _ _ _ _
  apply (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).injective
  rw [toLp_mollifierCLM, ← BesselPotentialSpace.toLpₗᵢ_apply]
  simp only [mollifierLiftCLM, mollifierL2, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply]
  rw [BesselPotentialSpace.toLpₗᵢ_apply, fourier_inclusion_toLp_eq,
    ← ContinuousLinearMap.comp_apply, scalarMulL2_comp]
  refine scalarMulL2_congr_apply _ _ _ _ (fun ξ ↦ ?_) _
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  simp only [mollLiftSym, mollSym, show (s - (s + 2)) / 2 = -1 by ring, Real.rpow_neg_one,
    ← Complex.ofReal_mul]
  congr 1
  rw [mul_right_comm, mul_inv_cancel₀ hpos.ne', one_mul]

theorem besselLineDerivCLM_mollifierCLM (s ε : ℝ) (v : CoordinateSpace d)
    (u : H^{s}(CoordinateSpace d, ℂ)) :
    besselLineDerivCLM s v (mollifierCLM s ε u) =
      mollifierCLM (s - 1) ε (besselLineDerivCLM s v u) := by
  let L₁ : H^{s}(CoordinateSpace d, ℂ) →L[ℂ] H^{s - 1}(CoordinateSpace d, ℂ) :=
    besselLineDerivCLM s v ∘L mollifierCLM s ε
  let L₂ : H^{s}(CoordinateSpace d, ℂ) →L[ℂ] H^{s - 1}(CoordinateSpace d, ℂ) :=
    mollifierCLM (s - 1) ε ∘L besselLineDerivCLM s v
  have hmoll_tg : (mollSym (d := d) ε).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      (TauCeti.hasTemperateGrowth_inv_mul_norm_sq_add (sq_nonneg ε) zero_lt_one)
  have hF_lp : ∀ ψ : 𝓢(CoordinateSpace d, ℂ),
      (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ) (ψ.toLp 2 volume) = (𝓕 ψ).toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq
  have hmoll_schwartz : ∀ (r : ℝ) (φ : 𝓢(CoordinateSpace d, ℂ)),
      mollifierCLM r ε (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ) =
        SchwartzMap.toBesselPotentialSpaceCLM r 2
          (SchwartzMap.fourierMultiplierCLM ℂ (mollSym ε) φ) := fun r φ ↦ by
    apply BesselPotentialSpace.injective_toLp _ _ _ _
    apply (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).injective
    rw [toLp_mollifierCLM, SchwartzMap.toLp_toBesselPotentialSpaceCLM,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM]
    simp only [mollifierL2, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.apply_symm_apply]
    rw [hF_lp, hF_lp, scalarMulL2_toLp_schwartz hmoll_tg _]
    congr 1
    refine SchwartzMap.ext fun ξ ↦ ?_
    have htg : (fun η : CoordinateSpace d ↦
        (((1 + ‖η‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
      Complex.ofRealCLM.hasTemperateGrowth.comp
        (Function.hasTemperateGrowth_one_add_norm_sq_rpow (CoordinateSpace d) (r / 2))
    rw [SchwartzMap.smulLeftCLM_apply_apply hmoll_tg, SchwartzMap.fourierMultiplierCLM_apply,
      FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply htg,
      SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply htg, SchwartzMap.fourierMultiplierCLM_apply,
      FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply hmoll_tg,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hF : ∀ ψ : 𝓢(CoordinateSpace d, ℂ), 𝓕⁻ (𝓕 ψ : 𝓢(CoordinateSpace d, ℂ)) = ψ :=
    FourierTransform.fourierInv_fourier_eq
  have hEq : L₁ = L₂ :=
    BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun φ ↦ by
      simp only [L₁, L₂, ContinuousLinearMap.comp_apply, hmoll_schwartz,
        BesselPotentialSpace.besselLineDerivCLM_toBesselPotentialSpaceCLM]
      congr 1
      rw [← hF (∂_{v} (SchwartzMap.fourierMultiplierCLM ℂ (mollSym ε) φ)),
        ← hF (SchwartzMap.fourierMultiplierCLM ℂ (mollSym ε) (∂_{v} φ))]
      congr 1
      refine SchwartzMap.ext fun ξ ↦ ?_
      rw [SchwartzMap.fourier_lineDerivOp_apply, SchwartzMap.fourierMultiplierCLM_apply,
        FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply hmoll_tg,
        SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
        SchwartzMap.smulLeftCLM_apply_apply hmoll_tg, SchwartzMap.fourier_lineDerivOp_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
  exact congrArg (fun T ↦ T u) hEq

/-- `O(|ε|)` approximation rate of `J_ε` on `H^{s + 1}` measured in `H^s`. -/
theorem norm_sub_mollifierCLM_le_of_inclusion (s ε : ℝ) (v : H^{s + 1}(CoordinateSpace d, ℂ)) :
    ‖inclusion (show s ≤ s + 1 by linarith) v -
        mollifierCLM s ε (inclusion (show s ≤ s + 1 by linarith) v)‖ ≤
      (|ε| / 2) * ‖v‖ := by
  let F := Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ
  rw [← BesselPotentialSpace.norm_toLp_eq, ← BesselPotentialSpace.norm_toLp_eq (f := v),
    ← F.norm_map, ← F.norm_map v.toLp, ← BesselPotentialSpace.toLpₗᵢ_apply, map_sub, map_sub,
    BesselPotentialSpace.toLpₗᵢ_apply, BesselPotentialSpace.toLpₗᵢ_apply, toLp_mollifierCLM]
  simp only [mollifierL2, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply, F]
  rw [fourier_inclusion_toLp_eq]
  let w₁ : CoordinateSpace d → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - (s + 1)) / 2) : ℝ) : ℂ)
  let w_diff : CoordinateSpace d → ℂ := fun ξ ↦ (1 - mollSym ε ξ) * w₁ ξ
  have hw_cont : Continuous w_diff :=
    (continuous_const.sub (continuous_mollSym ε)).mul
      (Complex.continuous_ofReal.comp <|
        Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity))
  have hw_pt : ∀ ξ : CoordinateSpace d, ‖w_diff ξ‖ ≤ |ε| / 2 := fun ξ ↦ by
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    have hden : (0 : ℝ) < ε ^ 2 * ‖ξ‖ ^ 2 + 1 := by positivity
    have h1 : 1 - mollSym ε ξ =
        (((ε ^ 2 * ‖ξ‖ ^ 2 * (ε ^ 2 * ‖ξ‖ ^ 2 + 1)⁻¹ : ℝ) : ℂ)) := by
      simp only [mollSym, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      congr 1
      field_simp [hden.ne']
      ring
    have h2 : w₁ ξ = (((√(1 + ‖ξ‖ ^ 2))⁻¹ : ℝ) : ℂ) := by
      simp only [w₁, show (s - (s + 1)) / 2 = -(1 / 2) by ring, Real.rpow_neg hpos.le,
        ← Real.sqrt_eq_rpow]
    rw [show w_diff ξ = (1 - mollSym ε ξ) * w₁ ξ from rfl, h1, h2, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hamgm : 2 * (|ε| * ‖ξ‖) ≤ ε ^ 2 * ‖ξ‖ ^ 2 + 1 := by
      have hsq : 0 ≤ (|ε| * ‖ξ‖ - 1) ^ 2 := sq_nonneg _
      have habs : (|ε| * ‖ξ‖) ^ 2 = ε ^ 2 * ‖ξ‖ ^ 2 := by rw [mul_pow, sq_abs]
      nlinarith
    have hsqrt_le : ‖ξ‖ ≤ √(1 + ‖ξ‖ ^ 2) :=
      calc ‖ξ‖ = √(‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ξ)).symm
        _ ≤ √(1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hstep1 : ε ^ 2 * ‖ξ‖ ^ 2 * (ε ^ 2 * ‖ξ‖ ^ 2 + 1)⁻¹ ≤ |ε| * ‖ξ‖ / 2 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hden zero_lt_two]
      have hsq : ε ^ 2 * ‖ξ‖ ^ 2 = (|ε| * ‖ξ‖) * (|ε| * ‖ξ‖) := by rw [← sq, mul_pow, sq_abs]
      rw [hsq]
      nlinarith [mul_nonneg (abs_nonneg ε) (norm_nonneg ξ)]
    have hstep2 : ‖ξ‖ * (√(1 + ‖ξ‖ ^ 2))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (Real.sqrt_pos.mpr hpos)]
      exact hsqrt_le
    calc ε ^ 2 * ‖ξ‖ ^ 2 * (ε ^ 2 * ‖ξ‖ ^ 2 + 1)⁻¹ * (√(1 + ‖ξ‖ ^ 2))⁻¹
        ≤ (|ε| * ‖ξ‖ / 2) * (√(1 + ‖ξ‖ ^ 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hstep1 (by positivity)
      _ = (|ε| / 2) * (‖ξ‖ * (√(1 + ‖ξ‖ ^ 2))⁻¹) := by ring
      _ ≤ (|ε| / 2) * 1 := mul_le_mul_of_nonneg_left hstep2 (by positivity)
      _ = |ε| / 2 := mul_one _
  have hw₁_cont : Continuous w₁ :=
    Complex.continuous_ofReal.comp <|
      Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
  have hw₁_bd : ∃ C, ∀ ξ, ‖w₁ ξ‖ ≤ C := ⟨1, fun ξ ↦ by
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    simp only [w₁, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖]) (by linarith)⟩
  have hsub : scalarMulL2 w₁ hw₁_cont hw₁_bd (F v.toLp) -
      scalarMulL2 (mollSym ε) (continuous_mollSym ε) ⟨1, norm_mollSym_le_one ε⟩
        (scalarMulL2 w₁ hw₁_cont hw₁_bd (F v.toLp)) =
      scalarMulL2 w_diff hw_cont ⟨|ε| / 2, hw_pt⟩ (F v.toLp) := by
    have hcomp := scalarMulL2_comp (continuous_mollSym ε) hw₁_cont
      ⟨1, norm_mollSym_le_one ε⟩ hw₁_bd
    rw [← ContinuousLinearMap.comp_apply, hcomp, ← sub_apply, ← scalarMulL2_sub]
    exact scalarMulL2_congr_apply _ _ _ _ (fun ξ ↦ by dsimp only [w_diff]; ring) _
  change ‖scalarMulL2 w₁ hw₁_cont hw₁_bd (F v.toLp) -
      scalarMulL2 (mollSym ε) (continuous_mollSym ε) ⟨1, norm_mollSym_le_one ε⟩
        (scalarMulL2 w₁ hw₁_cont hw₁_bd (F v.toLp))‖ ≤ _
  rw [hsub]
  exact (scalarMulL2 w_diff hw_cont ⟨|ε| / 2, hw_pt⟩).le_of_opNorm_le
    (norm_scalarMulL2_le hw_cont _ (by positivity) hw_pt) _

/-- Strong convergence `J_ε u → u` in `H^s(ℝ^d, ℂ)` as `ε → 0`. -/
theorem tendsto_mollifierCLM_zero (s : ℝ) (u : H^{s}(CoordinateSpace d, ℂ)) :
    Tendsto (fun ε : ℝ ↦ mollifierCLM s ε u) (𝓝 0) (𝓝 u) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM
    (E := CoordinateSpace d) (F := ℂ) (p := 2) s ENNReal.ofNat_ne_top
  rw [Metric.denseRange_iff] at hdense
  obtain ⟨φ, hφ⟩ := hdense u (η / 3) (by linarith)
  let v : H^{s + 1}(CoordinateSpace d, ℂ) := SchwartzMap.toBesselPotentialSpaceCLM (s + 1) 2 φ
  have hv_inc : inclusion (show s ≤ s + 1 by linarith) v =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 φ :=
    BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM _ φ
  let δ : ℝ := (η / 3) / (‖v‖ + 1)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ε hε
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
  rw [dist_eq_norm]
  have h1 : ‖mollifierCLM s ε u - mollifierCLM s ε (inclusion (show s ≤ s + 1 by linarith) v)‖ ≤
      η / 3 := by
    rw [← map_sub, hv_inc]
    have hnorm := (mollifierCLM s ε).le_of_opNorm_le (norm_mollifierCLM_le_one s ε)
      (u - SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)
    rw [one_mul, ← dist_eq_norm] at hnorm
    exact hnorm.trans hφ.le
  have h2 : ‖mollifierCLM s ε (inclusion (show s ≤ s + 1 by linarith) v) -
      inclusion (show s ≤ s + 1 by linarith) v‖ < η / 3 := by
    rw [norm_sub_rev]
    refine (norm_sub_mollifierCLM_le_of_inclusion s ε v).trans_lt ?_
    have hmul : |ε| * (‖v‖ + 1) < η / 3 := (lt_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).mp hε
    nlinarith [abs_nonneg ε, norm_nonneg v]
  have h3 : ‖inclusion (show s ≤ s + 1 by linarith) v - u‖ < η / 3 := by
    rw [hv_inc, ← dist_eq_norm, dist_comm]; exact hφ
  have htri : ‖mollifierCLM s ε u - u‖ ≤
      ‖mollifierCLM s ε u - mollifierCLM s ε (inclusion (show s ≤ s + 1 by linarith) v)‖ +
        ‖mollifierCLM s ε (inclusion (show s ≤ s + 1 by linarith) v) -
          inclusion (show s ≤ s + 1 by linarith) v‖ +
        ‖inclusion (show s ≤ s + 1 by linarith) v - u‖ := by
    have heq : mollifierCLM s ε u - u =
        (mollifierCLM s ε u - mollifierCLM s ε (inclusion (show s ≤ s + 1 by linarith) v)) +
          (mollifierCLM s ε (inclusion (show s ≤ s + 1 by linarith) v) -
            inclusion (show s ≤ s + 1 by linarith) v) +
          (inclusion (show s ≤ s + 1 by linarith) v - u) := by abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- Uniform convergence `sup_{t ∈ [0, T]} ‖J_ε (f t) - f t‖_{H^s} → 0` for any continuous
trajectory `f : [0, T] → H^s(ℝ^d, ℂ)`. -/
theorem uniform_tendsto_mollifierCLM_on_Icc {T s : ℝ} {f : ℝ → H^{s}(CoordinateSpace d, ℂ)}
    (hf : ContinuousOn f (Icc 0 T)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ε : ℝ, |ε| < δ → ∀ t ∈ Icc 0 T, ‖mollifierCLM s ε (f t) - f t‖ < η := by
  classical
  have hcomp : IsCompact (f '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hf
  have hcov : f '' Icc 0 T ⊆ ⋃ y ∈ f '' Icc 0 T, Metric.ball y (η / 3) :=
    fun y hy ↦ Set.mem_biUnion hy (Metric.mem_ball_self (by linarith))
  obtain ⟨S, -, hS_fin, hS_cov⟩ :=
    hcomp.elim_finite_subcover_image (fun y _ ↦ Metric.isOpen_ball) hcov
  have hδ_each :
      ∀ y : S, ∃ δ > 0, ∀ ε : ℝ, |ε| < δ → ‖mollifierCLM s ε y.val - y.val‖ < η / 3 :=
    fun y ↦ by
      have ht := Metric.tendsto_nhds.mp (tendsto_mollifierCLM_zero s y.val) (η / 3) (by linarith)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ht
      exact ⟨δ, hδ, fun ε hε ↦ by
        simpa [dist_eq_norm] using hball (by simpa [dist_zero_right] using hε)⟩
  choose δy hδy_pos hδy using hδ_each
  have hfin_aux : ∀ F : Finset (H^{s}(CoordinateSpace d, ℂ)), (∀ y ∈ F, y ∈ S) →
      ∃ δ > 0, ∀ y ∈ F, ∀ ε : ℝ, |ε| < δ → ‖mollifierCLM s ε y - y‖ < η / 3 := fun F ↦ by
    induction F using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨1, one_pos, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | insert a t ha ih =>
      intro hsub
      obtain ⟨δ₁, hδ₁, h₁⟩ := ih fun y hy ↦ hsub y (Finset.mem_insert_of_mem hy)
      have ha_mem : a ∈ S := hsub a (Finset.mem_insert_self a t)
      have hδa := hδy_pos ⟨a, ha_mem⟩
      refine ⟨min δ₁ (δy ⟨a, ha_mem⟩), lt_min hδ₁ hδa, fun y hy ε hε ↦ ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hyt
      · exact hδy ⟨y, ha_mem⟩ ε (lt_of_lt_of_le hε (min_le_right _ _))
      · exact h₁ y hyt ε (lt_of_lt_of_le hε (min_le_left _ _))
  have hfin := hfin_aux hS_fin.toFinset fun y hy ↦ hS_fin.mem_toFinset.mp hy
  obtain ⟨δ, hδ, hδ_all⟩ := hfin
  refine ⟨δ, hδ, fun ε hε t ht ↦ ?_⟩
  have hmem : f t ∈ ⋃ y ∈ S, Metric.ball y (η / 3) := hS_cov (Set.mem_image_of_mem f ht)
  obtain ⟨y, hyS, hyt⟩ := Set.mem_iUnion₂.mp hmem
  rw [Metric.mem_ball, dist_eq_norm] at hyt
  have h1 : ‖mollifierCLM s ε (f t) - mollifierCLM s ε y‖ < η / 3 := by
    rw [← map_sub]
    have hnorm := (mollifierCLM s ε).le_of_opNorm_le (norm_mollifierCLM_le_one s ε) (f t - y)
    rw [one_mul] at hnorm
    exact hnorm.trans_lt hyt
  have h2 : ‖mollifierCLM s ε y - y‖ < η / 3 :=
    hδ_all y (hS_fin.mem_toFinset.mpr hyS) ε hε
  have htri : ‖mollifierCLM s ε (f t) - f t‖ ≤
      ‖mollifierCLM s ε (f t) - mollifierCLM s ε y‖ + ‖mollifierCLM s ε y - y‖ + ‖y - f t‖ := by
    have heq : mollifierCLM s ε (f t) - f t =
        (mollifierCLM s ε (f t) - mollifierCLM s ε y) + (mollifierCLM s ε y - y) + (y - f t) := by
      abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_sub_rev] at hyt
  linarith

end Mollifier

/-! ### Section 4: Global linear Banach-space ODEs on `[0, T]` -/

section LinearODE

/-- Fundamental theorem of calculus on `[0, T]` for continuous Banach-valued integrands
(specialized from `TauCeti.intervalIntegral.hasDerivWithinAt_integral`). -/
theorem hasDerivWithinAt_integral_Icc {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {T : ℝ} {f : ℝ → X} (hf : ContinuousOn f (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..τ, f s) (f t) (Icc 0 T) t :=
  TauCeti.intervalIntegral.hasDerivWithinAt_integral hf ⟨le_rfl, ht.1.trans ht.2⟩ ht

/-- **Global linear Banach-space ODE existence on `[0, T]`**: if `L : ℝ → (X →L[ℂ] X)` and
`g : ℝ → X` are continuous on `[0, T]`, then for every `u₀ : X` there exists a `C¹` solution `u`
on `[0, T]` of `∂_t u = L(t) u + g(t)` with `u 0 = u₀`. -/
theorem exists_linear_ode_solution_Icc {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {T : ℝ} (hT : 0 < T) (L : ℝ → X →L[ℂ] X) (g : ℝ → X)
    (hL : ContinuousOn L (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) (u₀ : X) :
    ∃ u : ℝ → X, ContinuousOn u (Icc 0 T) ∧ u 0 = u₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt u (L t (u t) + g t) (Icc 0 T) t := by
  let I : Type := Icc (0 : ℝ) T
  let clampI : ℝ → I := Set.projIcc (0 : ℝ) T hT.le
  have hclamp : Continuous clampI := continuous_projIcc
  have hclamp_mem : ∀ {τ : ℝ}, τ ∈ Icc 0 T → (clampI τ : ℝ) = τ := fun hτ ↦
    congrArg Subtype.val (Set.projIcc_of_mem hT.le hτ)
  have hint_of_cont : ∀ z : C(I, X),
      ContinuousOn (fun τ : ℝ ↦ L τ (z (clampI τ)) + g τ) (Icc 0 T) := fun z ↦
    (hL.clm_apply (z.continuous.comp hclamp).continuousOn).add hg
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  set M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hL_bd : ∀ t ∈ Icc 0 T, ‖L t‖ ≤ M₀ := fun t ht ↦ (hM t ht).trans (le_max_left M 0)
  let step : C(I, X) → C(I, X) := fun u ↦
    ⟨fun t ↦ u₀ + ∫ τ in (0 : ℝ)..t.val, (L τ (u (clampI τ)) + g τ), by
      have hcont_F : ContinuousOn
          (fun t : ℝ ↦ u₀ + ∫ τ in (0 : ℝ)..t, (L τ (u (clampI τ)) + g τ)) (Icc 0 T) :=
        fun t ht ↦ continuousWithinAt_const.add
          (TauCeti.intervalIntegral.hasDerivWithinAt_integral
            (hint_of_cont u) ⟨le_rfl, hT.le⟩ ht).continuousWithinAt
      exact continuousOn_iff_continuous_domRestrict.mp hcont_F⟩
  let u0 : C(I, X) := ContinuousMap.const I u₀
  let seq : ℕ → C(I, X) := fun n ↦ step^[n] u0
  set B : ℝ := ‖seq 1 - seq 0‖
  have hB0 : 0 ≤ B := norm_nonneg _
  have hdiff_bound : ∀ (n : ℕ) (t : I),
      ‖seq (n + 1) t - seq n t‖ ≤ B * (M₀ * t.val) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro t
      simpa [B] using ContinuousMap.norm_coe_le_norm (seq 1 - seq 0) t
    | succ n ih =>
      intro t
      have hseq_succ : ∀ k (s : I),
          seq (k + 1) s = u₀ + ∫ τ in (0 : ℝ)..s.val, (L τ (seq k (clampI τ)) + g τ) :=
        fun k s ↦ by simp only [seq, Function.iterate_succ_apply', step]; rfl
      rw [hseq_succ (n + 1) t, hseq_succ n t, add_sub_add_left_eq_sub]
      have hsub_int :
          (∫ τ in (0 : ℝ)..t.val, (L τ (seq (n + 1) (clampI τ)) + g τ)) -
          (∫ τ in (0 : ℝ)..t.val, (L τ (seq n (clampI τ)) + g τ)) =
          ∫ τ in (0 : ℝ)..t.val, L τ (seq (n + 1) (clampI τ) - seq n (clampI τ)) := by
        rw [← intervalIntegral.integral_sub
          (((hint_of_cont (seq (n + 1))).mono
            (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ t.property)).intervalIntegrable)
          (((hint_of_cont (seq n)).mono
            (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ t.property)).intervalIntegrable)]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        rw [map_sub]
        abel
      rw [hsub_int]
      have hpt : ∀ τ ∈ Icc (0 : ℝ) t.val,
          ‖L τ (seq (n + 1) (clampI τ) - seq n (clampI τ))‖ ≤
            (B * M₀ ^ (n + 1) / (n.factorial : ℝ)) * τ ^ n := fun τ hτ ↦ by
        have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans t.property.2⟩
        have hLτ := (L τ).le_of_opNorm_le (hL_bd τ hτT)
          (seq (n + 1) (clampI τ) - seq n (clampI τ))
        have hih := ih (clampI τ)
        have hval : (clampI τ).val = τ := hclamp_mem hτT
        rw [hval] at hih
        calc ‖L τ _‖ ≤ M₀ * ‖seq (n + 1) (clampI τ) - seq n (clampI τ)‖ := hLτ
          _ ≤ M₀ * (B * (M₀ * τ) ^ n / (n.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hih hM₀_nn
          _ = (B * M₀ ^ (n + 1) / (n.factorial : ℝ)) * τ ^ n := by
              rw [mul_pow, pow_succ]; ring
      have hint_rhs : IntervalIntegrable
          (fun τ : ℝ ↦ (B * M₀ ^ (n + 1) / (n.factorial : ℝ)) * τ ^ n) volume 0 t.val :=
        (continuous_const.mul (continuous_pow n)).intervalIntegrable 0 t.val
      have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le t.property.1
        (Filter.Eventually.of_forall fun τ hτ ↦ hpt τ ⟨hτ.1.le, hτ.2⟩) hint_rhs
      refine hnorm_le.trans ?_
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
        sub_zero]
      have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac, mul_pow]
      have hne1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hne2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hne1, hne2]
      rw [Nat.cast_succ]
  have hcauchy : CauchySeq seq := by
    refine cauchySeq_of_dist_le_of_summable (fun n ↦ B * (M₀ * T) ^ n / (n.factorial : ℝ))
      (fun n ↦ ?_) ?_
    · rw [dist_comm, dist_eq_norm]
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
      refine (hdiff_bound n t).trans ?_
      have ht_le : M₀ * t.val ≤ M₀ * T := mul_le_mul_of_nonneg_left t.property.2 hM₀_nn
      have hnn : 0 ≤ M₀ * t.val := mul_nonneg hM₀_nn t.property.1
      gcongr
    · simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (M₀ * T)).mul_left B
  obtain ⟨uC, huC⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfixed : step uC = uC := by
    have hstep_cont : Continuous step := by
      refine Metric.continuous_iff.mpr fun v ε hε ↦ ?_
      refine ⟨ε / (M₀ * T + 1), div_pos hε (by positivity), fun w hdist ↦ ?_⟩
      rw [dist_eq_norm] at hdist ⊢
      have hbound : ‖step w - step v‖ ≤ M₀ * T * ‖w - v‖ :=
        (ContinuousMap.norm_le (step w - step v) (by positivity : 0 ≤ M₀ * T * ‖w - v‖)).mpr
          fun t ↦ by
            change ‖(u₀ + ∫ τ in (0 : ℝ)..t.val, (L τ (w (clampI τ)) + g τ)) -
                (u₀ + ∫ τ in (0 : ℝ)..t.val, (L τ (v (clampI τ)) + g τ))‖ ≤
                M₀ * T * ‖w - v‖
            rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
              (((hint_of_cont w).mono
                (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ t.property)).intervalIntegrable)
              (((hint_of_cont v).mono
                (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ t.property)).intervalIntegrable)]
            have hsub : ∀ τ, (L τ (w (clampI τ)) + g τ) - (L τ (v (clampI τ)) + g τ) =
                L τ ((w - v) (clampI τ)) := fun τ ↦ by
              change _ = L τ (w _ - v _)
              rw [map_sub]; abel
            simp_rw [hsub]
            have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
              (f := fun τ ↦ L τ ((w - v) (clampI τ))) (C := M₀ * ‖w - v‖)
              (a := (0 : ℝ)) (b := t.val) fun τ hτ ↦ by
                rw [uIoc_of_le t.property.1] at hτ
                have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans t.property.2⟩
                refine ((L τ).le_of_opNorm_le (hL_bd τ hτT) _).trans ?_
                exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (w - v) _) hM₀_nn
            refine hbd.trans ?_
            rw [sub_zero, abs_of_nonneg t.property.1]
            have htT : t.val ≤ T := t.property.2
            have hprod : 0 ≤ M₀ * ‖w - v‖ := mul_nonneg hM₀_nn (norm_nonneg (w - v))
            nlinarith
      refine lt_of_le_of_lt hbound ?_
      have h1 : (M₀ * T + 1) * ‖w - v‖ < ε := (lt_div_iff₀' (by positivity)).mp hdist
      nlinarith [norm_nonneg (w - v)]
    have h1 : Tendsto (fun n ↦ step (seq n)) atTop (𝓝 (step uC)) :=
      (hstep_cont.tendsto uC).comp huC
    have h2 : Tendsto (fun n ↦ step (seq n)) atTop (𝓝 uC) := by
      have heq : (fun n ↦ step (seq n)) = seq ∘ (· + 1) :=
        funext fun n ↦ (Function.iterate_succ_apply' step n u0).symm
      rw [heq]
      exact huC.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1 h2
  let u : ℝ → X := fun t ↦ uC (clampI t)
  have hu_cont : ContinuousOn u (Icc 0 T) := (uC.continuous.comp hclamp).continuousOn
  have hu_int : ∀ t ∈ Icc 0 T, u t = u₀ + ∫ τ in (0 : ℝ)..t, (L τ (u τ) + g τ) := fun t ht ↦ by
    have hpt := congrArg (fun f : C(I, X) ↦ f ⟨t, ht⟩) hfixed
    have hcl : clampI t = ⟨t, ht⟩ := Set.projIcc_of_mem hT.le ht
    change uC (clampI t) = u₀ + ∫ τ in (0 : ℝ)..t, (L τ (uC (clampI τ)) + g τ)
    rw [hcl]
    exact hpt.symm
  refine ⟨u, hu_cont, by rw [hu_int 0 ⟨le_rfl, hT.le⟩]; simp, fun t ht ↦ ?_⟩
  have hF_deriv : HasDerivWithinAt (fun s : ℝ ↦ u₀ + ∫ τ in (0 : ℝ)..s, (L τ (u τ) + g τ))
      (L t (u t) + g t) (Icc 0 T) t := by
    have hcont_rhs : ContinuousOn (fun τ : ℝ ↦ L τ (u τ) + g τ) (Icc 0 T) :=
      (hL.clm_apply hu_cont).add hg
    have hadd := (hasDerivWithinAt_const t (Icc 0 T) u₀).add
      (TauCeti.intervalIntegral.hasDerivWithinAt_integral hcont_rhs ⟨le_rfl, hT.le⟩ ht)
    rw [zero_add] at hadd
    exact hadd.congr (fun _ _ ↦ rfl) rfl
  exact hF_deriv.congr (fun s hs ↦ hu_int s hs) (hu_int t ht)

end LinearODE

/-! ### Section 5: Hermitian integration by parts on `H^{r + 1}` -/

section HermitianIBP

variable {d M : ℕ}

/-- Scalar integration by parts at arbitrary real Sobolev order `r`: for `a` of temperate growth
with bounded `0, 1` derivatives and `u, v ∈ H^{r + 1}`,
`⟪Λ^r u, a Λ^r ∂_j v⟫ + ⟪Λ^r ∂_j u, a Λ^r v⟫ = -⟪Λ^r u, (∂_j a) Λ^r v⟫`. -/
private lemma scalar_ibp_bessel (r : ℝ) (j : Fin d) {a : CoordinateSpace d → ℂ}
    (ha : a.HasTemperateGrowth)
    (hbd0 : ∃ C, ∀ x, ‖a x‖ ≤ C)
    (hbd1 : ∃ C, ∀ x, ‖fderiv ℝ a x (single j (1 : ℝ))‖ ≤ C)
    (u v : H^{r + 1}(CoordinateSpace d, ℂ)) :
    ⟪(inclusion (show r ≤ r + 1 by linarith) u).toLp,
        scalarMulL2 a ha.1.continuous hbd0
          ((inclusion (show r ≤ r + 1 - 1 by linarith)
            (besselLineDerivCLM (r + 1) (single j (1 : ℝ)) v)).toLp)⟫_ℂ +
      ⟪(inclusion (show r ≤ r + 1 - 1 by linarith)
            (besselLineDerivCLM (r + 1) (single j (1 : ℝ)) u)).toLp,
        scalarMulL2 a ha.1.continuous hbd0
          ((inclusion (show r ≤ r + 1 by linarith) v).toLp)⟫_ℂ =
    -⟪(inclusion (show r ≤ r + 1 by linarith) u).toLp,
        scalarMulL2 (fun x ↦ fderiv ℝ a x (single j (1 : ℝ)))
          (Function.HasTemperateGrowth.fderiv_apply ha (single j (1 : ℝ))).1.continuous hbd1
          ((inclusion (show r ≤ r + 1 by linarith) v).toLp)⟫_ℂ := by
  have hda_tg : (fun x ↦ fderiv ℝ a x (single j (1 : ℝ))).HasTemperateGrowth :=
    Function.HasTemperateGrowth.fderiv_apply ha (single j (1 : ℝ))
  let inc0 : H^{r + 1}(CoordinateSpace d, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
    (toLpₗᵢ (CoordinateSpace d) ℂ r 2).toLinearIsometry.toContinuousLinearMap ∘L
      inclusion (show r ≤ r + 1 by linarith)
  let incD : H^{r + 1}(CoordinateSpace d, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
    (toLpₗᵢ (CoordinateSpace d) ℂ r 2).toLinearIsometry.toContinuousLinearMap ∘L
      inclusion (show r ≤ r + 1 - 1 by linarith) ∘L besselLineDerivCLM (r + 1) (single j (1 : ℝ))
  let Ma := scalarMulL2 a ha.1.continuous hbd0
  let Mda := scalarMulL2 (fun x ↦ fderiv ℝ a x (single j (1 : ℝ))) hda_tg.1.continuous hbd1
  have hschwartz : ∀ (φ ψ : 𝓢(CoordinateSpace d, ℂ)),
      ⟪inc0 (SchwartzMap.toBesselPotentialSpaceCLM (r + 1) 2 φ),
          Ma (incD (SchwartzMap.toBesselPotentialSpaceCLM (r + 1) 2 ψ))⟫_ℂ +
        ⟪incD (SchwartzMap.toBesselPotentialSpaceCLM (r + 1) 2 φ),
          Ma (inc0 (SchwartzMap.toBesselPotentialSpaceCLM (r + 1) 2 ψ))⟫_ℂ =
      -⟪inc0 (SchwartzMap.toBesselPotentialSpaceCLM (r + 1) 2 φ),
          Mda (inc0 (SchwartzMap.toBesselPotentialSpaceCLM (r + 1) 2 ψ))⟫_ℂ := fun φ ψ ↦ by
    let w : CoordinateSpace d → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)
    have hw : w.HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow (CoordinateSpace d) (r / 2))
    let Φ : 𝓢(CoordinateSpace d, ℂ) := SchwartzMap.fourierMultiplierCLM ℂ w φ
    let Ψ : 𝓢(CoordinateSpace d, ℂ) := SchwartzMap.fourierMultiplierCLM ℂ w ψ
    have hF : ∀ χ : 𝓢(CoordinateSpace d, ℂ), 𝓕⁻ (𝓕 χ : 𝓢(CoordinateSpace d, ℂ)) = χ :=
      FourierTransform.fourierInv_fourier_eq
    have hcomm_d : ∀ χ : 𝓢(CoordinateSpace d, ℂ),
        SchwartzMap.fourierMultiplierCLM ℂ w (∂_{single j (1 : ℝ)} χ) =
          ∂_{single j (1 : ℝ)} (SchwartzMap.fourierMultiplierCLM ℂ w χ) := fun χ ↦ by
      rw [← hF (SchwartzMap.fourierMultiplierCLM ℂ w (∂_{single j (1 : ℝ)} χ)),
        ← hF (∂_{single j (1 : ℝ)} (SchwartzMap.fourierMultiplierCLM ℂ w χ))]
      congr 1
      refine SchwartzMap.ext fun ξ ↦ ?_
      rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
        SchwartzMap.smulLeftCLM_apply_apply hw, SchwartzMap.fourier_lineDerivOp_apply,
        SchwartzMap.fourier_lineDerivOp_apply, SchwartzMap.fourierMultiplierCLM_apply,
        FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply hw,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    have hinc0_eq : ∀ χ : 𝓢(CoordinateSpace d, ℂ),
        inc0 (SchwartzMap.toBesselPotentialSpaceCLM (r + 1) 2 χ) =
          (SchwartzMap.fourierMultiplierCLM ℂ w χ).toLp 2 := fun χ ↦ by
      simp [inc0, BesselPotentialSpace.toLpₗᵢ_apply,
        BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
        SchwartzMap.toLp_toBesselPotentialSpaceCLM, w]
    have hincD_eq : ∀ χ : 𝓢(CoordinateSpace d, ℂ),
        incD (SchwartzMap.toBesselPotentialSpaceCLM (r + 1) 2 χ) =
          (∂_{single j (1 : ℝ)} (SchwartzMap.fourierMultiplierCLM ℂ w χ)).toLp 2 := fun χ ↦ by
      simp [incD, BesselPotentialSpace.toLpₗᵢ_apply,
        BesselPotentialSpace.besselLineDerivCLM_toBesselPotentialSpaceCLM,
        BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
        SchwartzMap.toLp_toBesselPotentialSpaceCLM, w, hcomm_d]
    rw [hinc0_eq φ, hinc0_eq ψ, hincD_eq φ, hincD_eq ψ,
      scalarMulL2_toLp_schwartz ha hbd0 (∂_{single j (1 : ℝ)} Ψ),
      scalarMulL2_toLp_schwartz ha hbd0 Ψ,
      scalarMulL2_toLp_schwartz hda_tg hbd1 Ψ]
    have hpair : ∀ (f g : 𝓢(CoordinateSpace d, ℂ)),
        ⟪f.toLp 2, g.toLp 2⟫_ℂ = ∫ x : CoordinateSpace d, star (f x) * g x := fun f g ↦ by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [f.coeFn_toLp (p := 2) (by norm_num) volume,
        g.coeFn_toLp (p := 2) (by norm_num) volume] with x hf hg
      rw [hf, hg, RCLike.inner_apply, mul_comm, starRingEnd_apply]
    rw [hpair, hpair, hpair]
    let Φc : 𝓢(CoordinateSpace d, ℂ) := Φ.postcompCLM Complex.conjCLE.toContinuousLinearMap
    have hderiv_Φc : ∂_{single j (1 : ℝ)} Φc =
        (∂_{single j (1 : ℝ)} Φ).postcompCLM Complex.conjCLE.toContinuousLinearMap :=
      SchwartzMap.lineDerivOp_postcompCLM Φ Complex.conjCLE.toContinuousLinearMap
        (single j (1 : ℝ))
    have hibp := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left
      (μ := (volume : Measure (CoordinateSpace d)))
      Φc (SchwartzMap.smulLeftCLM ℂ a Ψ) (ContinuousLinearMap.mul ℝ ℂ) (single j (1 : ℝ))
    have hleib := SchwartzMap.lineDerivOp_smulLeftCLM Ψ ha (single j (1 : ℝ))
    have hLHS : ∫ x : CoordinateSpace d,
        Φc x * (∂_{single j (1 : ℝ)} (SchwartzMap.smulLeftCLM ℂ a Ψ)) x =
      (∫ x : CoordinateSpace d, star (Φ x) * (SchwartzMap.smulLeftCLM ℂ
          (fun y ↦ fderiv ℝ a y (single j (1 : ℝ))) Ψ) x) +
        ∫ x : CoordinateSpace d, star (Φ x) *
          (SchwartzMap.smulLeftCLM ℂ a (∂_{single j (1 : ℝ)} Ψ)) x := by
      have hint1 : Integrable (fun x : CoordinateSpace d ↦ Φc x *
          (SchwartzMap.smulLeftCLM ℂ (fun y ↦ fderiv ℝ a y (single j (1 : ℝ))) Ψ) x) volume :=
        (Φc.memLp 2 (by norm_num) volume).integrable_mul
          ((SchwartzMap.smulLeftCLM ℂ (fun y ↦ fderiv ℝ a y (single j (1 : ℝ))) Ψ).memLp 2
            (by norm_num) volume)
      have hint2 : Integrable (fun x : CoordinateSpace d ↦ Φc x *
          (SchwartzMap.smulLeftCLM ℂ a (∂_{single j (1 : ℝ)} Ψ)) x) volume :=
        (Φc.memLp 2 (by norm_num) volume).integrable_mul
          ((SchwartzMap.smulLeftCLM ℂ a (∂_{single j (1 : ℝ)} Ψ)).memLp 2 (by norm_num) volume)
      simp_rw [hleib, add_apply, mul_add]
      rw [integral_add hint1 hint2]
      rfl
    have hRHS : -(∫ x : CoordinateSpace d,
        (∂_{single j (1 : ℝ)} Φc) x * (SchwartzMap.smulLeftCLM ℂ a Ψ) x) =
      -(∫ x : CoordinateSpace d, star ((∂_{single j (1 : ℝ)} Φ) x) *
        (SchwartzMap.smulLeftCLM ℂ a Ψ) x) := by
      congr 1
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      rw [hderiv_Φc]
      simp only [SchwartzMap.postcompCLM_apply, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply, Complex.star_def]
    have hibp' : ∫ x : CoordinateSpace d,
        Φc x * (∂_{single j (1 : ℝ)} (SchwartzMap.smulLeftCLM ℂ a Ψ)) x =
      -(∫ x : CoordinateSpace d,
        (∂_{single j (1 : ℝ)} Φc) x * (SchwartzMap.smulLeftCLM ℂ a Ψ) x) := hibp
    rw [hLHS, hRHS] at hibp'
    linear_combination hibp'
  have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM
    (E := CoordinateSpace d) (F := ℂ) (p := 2) (r + 1) ENNReal.ofNat_ne_top
  have hfix_v : ∀ (ψ : 𝓢(CoordinateSpace d, ℂ)),
      ⟪inc0 u, Ma (incD (SchwartzMap.toBesselPotentialSpaceCLM (r + 1) 2 ψ))⟫_ℂ +
        ⟪incD u, Ma (inc0 (SchwartzMap.toBesselPotentialSpaceCLM (r + 1) 2 ψ))⟫_ℂ =
      -⟪inc0 u, Mda (inc0 (SchwartzMap.toBesselPotentialSpaceCLM (r + 1) 2 ψ))⟫_ℂ := fun ψ ↦ by
    have hclosed : IsClosed {w : H^{r + 1}(CoordinateSpace d, ℂ) |
        ⟪inc0 w, Ma (incD (SchwartzMap.toBesselPotentialSpaceCLM (r + 1) 2 ψ))⟫_ℂ +
          ⟪incD w, Ma (inc0 (SchwartzMap.toBesselPotentialSpaceCLM (r + 1) 2 ψ))⟫_ℂ =
        -⟪inc0 w, Mda (inc0 (SchwartzMap.toBesselPotentialSpaceCLM (r + 1) 2 ψ))⟫_ℂ} :=
      isClosed_eq
        ((inc0.continuous.inner continuous_const).add (incD.continuous.inner continuous_const))
        (inc0.continuous.inner continuous_const).neg
    exact hdense.induction_on u hclosed fun φ ↦ hschwartz φ ψ
  have hclosed_v : IsClosed {w : H^{r + 1}(CoordinateSpace d, ℂ) |
      ⟪inc0 u, Ma (incD w)⟫_ℂ + ⟪incD u, Ma (inc0 w)⟫_ℂ = -⟪inc0 u, Mda (inc0 w)⟫_ℂ} :=
    isClosed_eq
      ((continuous_const.inner (Ma.continuous.comp incD.continuous)).add
        (continuous_const.inner (Ma.continuous.comp inc0.continuous)))
      (continuous_const.inner (Mda.continuous.comp inc0.continuous)).neg
  have hres : ⟪inc0 u, Ma (incD v)⟫_ℂ + ⟪incD u, Ma (inc0 v)⟫_ℂ = -⟪inc0 u, Mda (inc0 v)⟫_ℂ :=
    hdense.induction_on v hclosed_v hfix_v
  simpa [inc0, incD, Ma, Mda, BesselPotentialSpace.toLpₗᵢ_apply] using hres

/-- **Hermitian integration by parts on `H^{r + 1}(ℝ^d, ℂ)^M`** for arbitrary real `r` and any
Hermitian `C^∞_b` matrix field `A : ℝ^d → Matrix (Fin M) (Fin M) ℂ`. -/
theorem hermitian_ibp_bessel (r : ℝ) (j : Fin d)
    {A : CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
    (hHerm : ∀ x, (A x).IsHermitian)
    (h_tg : ∀ α β, (fun x ↦ A x α β).HasTemperateGrowth)
    (hbd0 : ∀ α β, ∃ C, ∀ x, ‖A x α β‖ ≤ C)
    (hbd1 : ∀ α β, ∃ C, ∀ x, ‖fderiv ℝ (fun y ↦ A y α β) x (single j (1 : ℝ))‖ ≤ C)
    (w : Fin M → H^{r + 1}(CoordinateSpace d, ℂ)) :
    2 * ∑ α : Fin M, ∑ β : Fin M,
        (⟪(inclusion (show r ≤ r + 1 by linarith) (w α)).toLp,
          scalarMulL2 (fun x ↦ A x α β) (h_tg α β).1.continuous (hbd0 α β)
            ((inclusion (show r ≤ r + 1 - 1 by linarith)
              (besselLineDerivCLM (r + 1) (single j (1 : ℝ)) (w β))).toLp)⟫_ℂ).re =
      -(∑ α : Fin M, ∑ β : Fin M,
        (⟪(inclusion (show r ≤ r + 1 by linarith) (w α)).toLp,
          scalarMulL2 (fun x ↦ fderiv ℝ (fun y ↦ A y α β) x (single j (1 : ℝ)))
            (Function.HasTemperateGrowth.fderiv_apply (h_tg α β) (single j (1 : ℝ))).1.continuous
            (hbd1 α β)
            ((inclusion (show r ≤ r + 1 by linarith) (w β)).toLp)⟫_ℂ).re) := by
  have hsum : (∑ α : Fin M, ∑ β : Fin M,
        (⟪(inclusion (show r ≤ r + 1 by linarith) (w α)).toLp,
          scalarMulL2 (fun x ↦ A x α β) (h_tg α β).1.continuous (hbd0 α β)
            ((inclusion (show r ≤ r + 1 - 1 by linarith)
              (besselLineDerivCLM (r + 1) (single j (1 : ℝ)) (w β))).toLp)⟫_ℂ).re) +
      (∑ α : Fin M, ∑ β : Fin M,
        (⟪(inclusion (show r ≤ r + 1 - 1 by linarith)
              (besselLineDerivCLM (r + 1) (single j (1 : ℝ)) (w α))).toLp,
          scalarMulL2 (fun x ↦ A x α β) (h_tg α β).1.continuous (hbd0 α β)
            ((inclusion (show r ≤ r + 1 by linarith) (w β)).toLp)⟫_ℂ).re) =
      -(∑ α : Fin M, ∑ β : Fin M,
        (⟪(inclusion (show r ≤ r + 1 by linarith) (w α)).toLp,
          scalarMulL2 (fun x ↦ fderiv ℝ (fun y ↦ A y α β) x (single j (1 : ℝ)))
            (Function.HasTemperateGrowth.fderiv_apply (h_tg α β) (single j (1 : ℝ))).1.continuous
            (hbd1 α β)
            ((inclusion (show r ≤ r + 1 by linarith) (w β)).toLp)⟫_ℂ).re) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hsc := congrArg Complex.re
      (scalar_ibp_bessel r j (h_tg α β) (hbd0 α β) (hbd1 α β) (w α) (w β))
    simpa [Complex.add_re, Complex.neg_re] using hsc
  have hswap : (∑ α : Fin M, ∑ β : Fin M,
        (⟪(inclusion (show r ≤ r + 1 - 1 by linarith)
              (besselLineDerivCLM (r + 1) (single j (1 : ℝ)) (w α))).toLp,
          scalarMulL2 (fun x ↦ A x α β) (h_tg α β).1.continuous (hbd0 α β)
            ((inclusion (show r ≤ r + 1 by linarith) (w β)).toLp)⟫_ℂ).re) =
      ∑ α : Fin M, ∑ β : Fin M,
        (⟪(inclusion (show r ≤ r + 1 by linarith) (w α)).toLp,
          scalarMulL2 (fun x ↦ A x α β) (h_tg α β).1.continuous (hbd0 α β)
            ((inclusion (show r ≤ r + 1 - 1 by linarith)
              (besselLineDerivCLM (r + 1) (single j (1 : ℝ)) (w β))).toLp)⟫_ℂ).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_scalarMulL2,
      ← Complex.conj_re, inner_conj_symm]
    congr 2
    refine scalarMulL2_congr_apply _ _ _ _ (fun x ↦ ?_) _
    have hh := congrArg (fun m : Matrix (Fin M) (Fin M) ℂ ↦ m α β) (hHerm x).eq
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using hh
  rw [hswap, ← two_mul] at hsum
  exact hsum

end HermitianIBP

end TauCeti
