module

public import PaperLib.Analysis.FractionalSobolev.PoissonKernel
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Fractional Heat Kernel, Slowly Increasing Space, and Master Operator

For a finite-dimensional real inner product space `E` of dimension `n = Module.finrank ℝ E` and
fractional exponent `s ∈ (0, 1)`, this module develops the space-time Riesz--heat kernel, the
parabolic weighted tail space of slowly increasing functions on `E × ℝ`, and the pointwise
singular integral operator `(∂_t - Δ)^s` under standard Lean axioms, following M. Riesz,
*Acta Math.* 81 (1949), 1--223 (announcing 1938) and P. R. Stinga & J. L. Torrea,
*SIAM J. Math. Anal.* 49 (2017), 3893--3924:

1. **Normalization constant `masterConst` and Riesz--heat kernel `masterKernel`**:
   `masterConst n s = 1 / ((4π)^{n / 2} |Γ(-s)|)` and
   `masterKernel s δ z = exp(-‖z‖² / (4δ)) / δ^{n / 2 + 1 + s}`. We prove positivity, radial and
   orthogonal invariance, the exact subordination identity relating `masterKernel` to
   `TauCeti.heatKernel`, spatial Gaussian mass and `‖z‖^β` moment scaling, and the exact
   time-integrated subordination identity recovering the elliptic Riesz--Gagliardo kernel
   `MeasureTheory.fractionalKernelConst n (2s) / ‖z‖^{n + 2s}`.
2. **Slowly increasing space `MemSlowlyIncreasing s u`**:
   consists of locally integrable space-time functions `u : E × ℝ → ℝ` satisfying finite
   Gaussian-weighted past-tail integrability on `E × (-∞, t)` for every `t ∈ ℝ`. We prove the
   Tonelli iterated-lintegral characterization, vector-space and order closure, inclusion of
   bounded measurable functions and compactly supported continuous functions, invariance under
   space-time translations, spatial linear isometries, and parabolic dilations
   `(x, t) ↦ (r x, r² t)`, and absolute integrability against `masterKernel` outside every
   backward parabolic cylinder.
3. **Master operator `masterOperator s u` and geometric symmetries**:
   `masterOperator s u (x, t) = c_{n, s} ∫_{-∞}^t ∫_E (u(x, t) - u(y, τ)) K_s(t - τ, x - y) dy dτ`
   together with unconditional equivariance under space-time translations, spatial linear
   isometries, and parabolic scaling of order `2s`.

## Main declarations

* `FractionalHeat.masterConst`, `FractionalHeat.masterConst_pos`,
  `FractionalHeat.masterConst_mul_four_rpow_mul_gamma`:
  normalization constant `c_{n, s}` and Gamma bridge to `MeasureTheory.fractionalKernelConst`.
* `FractionalHeat.masterKernel`, `FractionalHeat.masterKernel_eq_mul_heatKernel`,
  `FractionalHeat.masterConst_mul_masterKernel_eq`, `FractionalHeat.integral_masterKernel`,
  `FractionalHeat.integrable_norm_rpow_mul_masterKernel`,
  `FractionalHeat.integral_norm_rpow_mul_masterKernel`,
  `FractionalHeat.integrableOn_masterKernel_Ioi`, `FractionalHeat.integral_Ioi_masterKernel`,
  `FractionalHeat.masterConst_mul_integral_Ioi_masterKernel`:
  space-time Riesz--heat kernel, bridge to `TauCeti.heatKernel`, spatial moments, and time
  subordination to the fractional Laplacian kernel.
* `FractionalHeat.MemSlowlyIncreasing`, `FractionalHeat.memSlowlyIncreasing_iff_lintegral`,
  `FractionalHeat.MemSlowlyIncreasing.of_bounded`,
  `FractionalHeat.MemSlowlyIncreasing.of_hasCompactSupport`,
  `FractionalHeat.MemSlowlyIncreasing.comp_add_right`,
  `FractionalHeat.MemSlowlyIncreasing.comp_linearIsometryEquiv_fst`,
  `FractionalHeat.MemSlowlyIncreasing.parabolicScale`,
  `FractionalHeat.MemSlowlyIncreasing.integrableOn_exterior_cylinder`,
  `FractionalHeat.MemSlowlyIncreasing.integrableOn_Iic_sub_sq`,
  `FractionalHeat.MemSlowlyIncreasing.integrableOn_Iio_sub_sq`:
  slowly increasing space, invariance group, and exterior parabolic cylinder integrability.
* `FractionalHeat.masterOperator`, `FractionalHeat.masterOperator_eq_div_exp`,
  `FractionalHeat.masterOperator_comp_add_right`,
  `FractionalHeat.masterOperator_comp_linearIsometryEquiv_fst`,
  `FractionalHeat.masterOperator_parabolicScale`:
  fractional heat operator `(∂_t - Δ)^s` and unconditional translation, orthogonal, and
  parabolic scaling symmetries.

## References

* Wenxiong Chen, Lingwei Ma, *Gibbons' conjecture for entire solutions of master equations*,
  arXiv:2304.07888 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace FractionalHeat

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Real Topology

section AnalyticHelpers

private theorem exp_neg_div_div_rpow_le {c α : ℝ} (hc : 0 < c) (hα : 0 ≤ α) {δ : ℝ}
    (hδ : 0 < δ) :
    Real.exp (-c / δ) / δ ^ α ≤ c ^ (-α) * (1 + (Nat.ceil α).factorial) := by
  set u := c / δ
  have hu : 0 < u := div_pos hc hδ
  have hδ_eq : δ = c / u := by rw [div_div_cancel₀ hc.ne']
  have hrew : Real.exp (-c / δ) / δ ^ α = c ^ (-α) * (u ^ α * Real.exp (-u)) := by
    have hneg : -c / δ = -u := by simp only [u]; ring
    rw [hneg, hδ_eq, Real.div_rpow hc.le hu.le, div_div_eq_mul_div, Real.rpow_neg hc.le]
    ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hc.le (-α))
  have hfac_nn : (0 : ℝ) ≤ (Nat.ceil α).factorial := Nat.cast_nonneg _
  by_cases hu1 : u ≤ 1
  · have h1 : u ^ α ≤ 1 := Real.rpow_le_one hu.le hu1 hα
    have h2 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_nonneg (-u)]
  · push Not at hu1
    set k := Nat.ceil α
    have huk : u ^ α ≤ u ^ k :=
      (Real.rpow_le_rpow_of_exponent_le hu1.le (Nat.le_ceil α)).trans_eq (Real.rpow_natCast u k)
    have hexp : u ^ k / k.factorial ≤ Real.exp u := Real.pow_div_factorial_le_exp u hu.le k
    have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hbound : u ^ k * Real.exp (-u) ≤ k.factorial := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
      exact (div_le_iff₀ hfac_pos).mp hexp |>.trans_eq (mul_comm _ _)
    linarith [mul_le_mul_of_nonneg_right huk (Real.exp_nonneg (-u))]

private theorem continuous_norm_rpow {F : Type*} [SeminormedAddCommGroup F] {β : ℝ}
    (hβ : 0 ≤ β) : Continuous (fun z : F ↦ ‖z‖ ^ β) := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp [Real.rpow_zero, continuous_const]
  · exact continuous_norm.rpow_const fun _ ↦ Or.inr hβ_pos.le

private theorem one_add_add_one_rpow_le {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 < δ) :
    1 + (δ + 1) ^ α ≤ (1 + (2 : ℝ) ^ α) * (1 + δ ^ α) := by
  have hδ_pow : 0 ≤ δ ^ α := Real.rpow_nonneg hδ.le α
  have h2_pow : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg zero_le_two α
  by_cases h1 : δ ≤ 1
  · have hle : (δ + 1) ^ α ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow (by linarith) (by linarith) hα
    nlinarith
  · push Not at h1
    have hle : (δ + 1) ^ α ≤ 2 ^ α * δ ^ α :=
      (Real.rpow_le_rpow (by linarith) (by linarith) hα).trans_eq
        (Real.mul_rpow zero_le_two hδ.le)
    nlinarith

private theorem norm_sq_div_four_add_one_le {F : Type*} [SeminormedAddCommGroup F] (y x₀ : F)
    {δ : ℝ} (hδ : 0 < δ) :
    ‖y‖ ^ 2 / (4 * (δ + 1)) ≤ ‖y - x₀‖ ^ 2 / (4 * δ) + ‖x₀‖ ^ 2 / 4 := by
  set a := ‖y - x₀‖
  set b := ‖x₀‖
  have htri : ‖y‖ ≤ a + b := by
    calc ‖y‖ = ‖y - x₀ + x₀‖ := by abel_nf
      _ ≤ a + b := norm_add_le _ _
  have hsq : ‖y‖ ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) htri 2
  have hdiv : (a + b) ^ 2 / (4 * (δ + 1)) ≤ a ^ 2 / (4 * δ) + b ^ 2 / 4 := by
    rw [div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (a - δ * b)]
  exact (div_le_div_of_nonneg_right hsq (by positivity)).trans hdiv

private def parabolicScaleHomeomorph (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ} (hr : 0 < r) : F × ℝ ≃ₜ F × ℝ where
  toFun p := (r • p.1, r ^ 2 * p.2)
  invFun q := (r⁻¹ • q.1, (r ^ 2)⁻¹ * q.2)
  left_inv p := by
    ext <;> simp [inv_smul_smul₀ hr.ne', inv_mul_cancel_left₀ (sq_pos_of_pos hr).ne']
  right_inv q := by
    ext <;> simp [smul_inv_smul₀ hr.ne', mul_inv_cancel_left₀ (sq_pos_of_pos hr).ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end AnalyticHelpers

section MasterConst

/-- Normalization constant `c_{n, s} = 1 / ((4π)^{n / 2} |Γ(-s)|)` of the fractional heat
operator `(∂_t - Δ)^s` in spatial dimension `n`. -/
def masterConst (n : ℕ) (s : ℝ) : ℝ :=
  1 / ((4 * Real.pi) ^ ((n : ℝ) / 2) * |Real.Gamma (-s)|)

theorem masterConst_def :
    masterConst = fun (n : ℕ) (s : ℝ) ↦
      1 / ((4 * Real.pi) ^ ((n : ℝ) / 2) * |Real.Gamma (-s)|) := by
  rfl

@[simp]
theorem masterConst_apply (n : ℕ) (s : ℝ) :
    masterConst n s = 1 / ((4 * Real.pi) ^ ((n : ℝ) / 2) * |Real.Gamma (-s)|) := by
  rfl

/-- Nonnegativity of `masterConst n s` for all `n : ℕ` and `s : ℝ`. -/
theorem masterConst_nonneg (n : ℕ) (s : ℝ) : 0 ≤ masterConst n s := by
  rw [masterConst_apply]
  positivity

/-- Strict positivity of `masterConst n s` for `n : ℕ` and `s ∈ (0, 1)`. -/
theorem masterConst_pos (n : ℕ) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    0 < masterConst n s := by
  rw [masterConst_apply]
  have hrec : Real.Gamma (1 - s) = -s * Real.Gamma (-s) := by
    simpa [sub_eq_add_neg, add_comm] using Real.Gamma_add_one (neg_ne_zero.mpr hs₀.ne')
  have hg_pos : 0 < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos (sub_pos.mpr hs₁)
  have hg_ne : Real.Gamma (-s) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hrec; linarith
  have habs_pos : 0 < |Real.Gamma (-s)| := abs_pos.mpr hg_ne
  have h4pi : 0 < (4 * Real.pi) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  positivity

/-- Exact Gamma identity linking `masterConst n s` to the elliptic Riesz--Gagliardo constant
`MeasureTheory.fractionalKernelConst n (2 * s)` for `s ∈ (0, 1)`. -/
theorem masterConst_mul_four_rpow_mul_gamma (n : ℕ) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    masterConst n s * (4 ^ ((n : ℝ) / 2 + s) * Real.Gamma ((n : ℝ) / 2 + s)) =
      MeasureTheory.fractionalKernelConst n (2 * s) := by
  rw [TauCeti.RealFracSobolev.fractionalKernelConst_two_mul_eq_paper_const n hs₀ hs₁,
    masterConst_apply, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le,
    Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
  have h4 : (4 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _).ne'
  field_simp [h4]

end MasterConst

section MasterKernelBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unnormalized space-time Riesz--heat kernel
`K_s(δ, z) = exp(-‖z‖² / (4δ)) / δ^{dim E / 2 + 1 + s}` on `E` for `δ > 0`. -/
def masterKernel (s δ : ℝ) (z : E) : ℝ :=
  Real.exp (-‖z‖ ^ 2 / (4 * δ)) / δ ^ ((Module.finrank ℝ E : ℝ) / 2 + 1 + s)

theorem masterKernel_def :
    masterKernel (E := E) = fun s δ z ↦
      Real.exp (-‖z‖ ^ 2 / (4 * δ)) / δ ^ ((Module.finrank ℝ E : ℝ) / 2 + 1 + s) := by
  rfl

theorem masterKernel_apply (s δ : ℝ) (z : E) :
    masterKernel s δ z =
      Real.exp (-‖z‖ ^ 2 / (4 * δ)) / δ ^ ((Module.finrank ℝ E : ℝ) / 2 + 1 + s) := by
  rfl

/-- Strict positivity of `masterKernel s δ z` for every positive elapsed time `δ > 0`. -/
theorem masterKernel_pos {s δ : ℝ} (hδ : 0 < δ) (z : E) : 0 < masterKernel s δ z := by
  rw [masterKernel_apply]
  exact div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hδ _)

/-- Nonnegativity of `masterKernel s δ z` for `δ ≥ 0`. -/
theorem masterKernel_nonneg {s δ : ℝ} (hδ : 0 ≤ δ) (z : E) : 0 ≤ masterKernel s δ z := by
  rw [masterKernel_apply]
  exact div_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hδ _)

@[simp]
theorem masterKernel_neg (s δ : ℝ) (z : E) : masterKernel s δ (-z) = masterKernel s δ z := by
  simp [masterKernel_apply]

@[simp]
theorem masterKernel_comp_lie (s δ : ℝ) (Q : E ≃ₗᵢ[ℝ] E) (z : E) :
    masterKernel s δ (Q z) = masterKernel s δ z := by
  simp [masterKernel_apply]

/-- Continuity of `z ↦ masterKernel s δ z` on `E` for fixed `s, δ : ℝ`. -/
theorem continuous_masterKernel (s δ : ℝ) : Continuous (masterKernel (E := E) s δ) := by
  rw [masterKernel_def]
  fun_prop

/-- Exact subordination factorization expressing `masterKernel s δ z` as a time-weighted multiple
of the Gauss--Weierstrass kernel `TauCeti.heatKernel δ z` for `δ > 0`. -/
theorem masterKernel_eq_mul_heatKernel {s δ : ℝ} (hδ : 0 < δ) (z : E) :
    masterKernel s δ z =
      (4 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) * δ ^ (-(1 + s)) *
        TauCeti.heatKernel δ z := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  rw [masterKernel_apply, TauCeti.heatKernel_apply]
  have h4pi_pos : (0 : ℝ) < 4 * Real.pi := by positivity
  have hsplit : (4 * Real.pi * δ) ^ (-n / 2) = (4 * Real.pi) ^ (-n / 2) * δ ^ (-n / 2) :=
    Real.mul_rpow h4pi_pos.le hδ.le
  have hcancel : (4 * Real.pi) ^ (n / 2) * (4 * Real.pi) ^ (-n / 2) = 1 := by
    rw [← Real.rpow_add h4pi_pos, show n / 2 + -n / 2 = 0 by ring, Real.rpow_zero]
  have hδ_pow : δ ^ (-(1 + s)) * δ ^ (-n / 2) = (δ ^ (n / 2 + 1 + s))⁻¹ := by
    rw [← Real.rpow_add hδ, ← Real.rpow_neg hδ.le]
    congr 1; ring
  rw [hsplit]
  calc
    Real.exp (-‖z‖ ^ 2 / (4 * δ)) / δ ^ (n / 2 + 1 + s)
      = 1 * (δ ^ (-(1 + s)) * δ ^ (-n / 2)) * Real.exp (-‖z‖ ^ 2 / (4 * δ)) := by
          rw [hδ_pow]; ring
    _ = (4 * Real.pi) ^ (n / 2) * δ ^ (-(1 + s)) *
          ((4 * Real.pi) ^ (-n / 2) * δ ^ (-n / 2) * Real.exp (-‖z‖ ^ 2 / (4 * δ))) := by
          rw [← hcancel]; ring

/-- Normalized subordination identity relating `masterConst (Module.finrank ℝ E) s * masterKernel`
directly to `|Γ(-s)|⁻¹ δ^{-(1 + s)} TauCeti.heatKernel δ z` for `δ > 0`. -/
theorem masterConst_mul_masterKernel_eq {s δ : ℝ} (hδ : 0 < δ) (z : E) :
    masterConst (Module.finrank ℝ E) s * masterKernel s δ z =
      |Real.Gamma (-s)|⁻¹ * δ ^ (-(1 + s)) * TauCeti.heatKernel δ z := by
  rw [masterKernel_eq_mul_heatKernel hδ, masterConst_apply, one_div, mul_inv]
  set A : ℝ := (4 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hA : A ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  calc
    A⁻¹ * |Real.Gamma (-s)|⁻¹ * (A * δ ^ (-(1 + s)) * TauCeti.heatKernel δ z)
      = (A⁻¹ * A) * (|Real.Gamma (-s)|⁻¹ * δ ^ (-(1 + s)) * TauCeti.heatKernel δ z) := by ring
    _ = |Real.Gamma (-s)|⁻¹ * δ ^ (-(1 + s)) * TauCeti.heatKernel δ z := by
          rw [inv_mul_cancel₀ hA, one_mul]

/-- Exact time-subordination integral of `δ ↦ masterKernel s δ z` over `(0, ∞)` for `s > 0` and
`z ≠ 0`, yielding the elliptic Riesz kernel `4^{n / 2 + s} Γ(n / 2 + s) / ‖z‖^{n + 2s}`. -/
theorem integral_Ioi_masterKernel {s : ℝ} (hs : 0 < s) {z : E} (hz : z ≠ 0) :
    ∫ δ in Set.Ioi (0 : ℝ), masterKernel s δ z =
      4 ^ ((Module.finrank ℝ E : ℝ) / 2 + s) *
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + s) /
          ‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set a : ℝ := n / 2 + s
  have ha : 0 < a := by positivity
  set r : ℝ := ‖z‖ ^ 2 / 4
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hr : 0 < r := by positivity
  have himg : (fun v : ℝ ↦ v⁻¹) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext x
    exact ⟨fun ⟨v, hv, hvx⟩ ↦ hvx ▸ inv_pos.mpr hv,
      fun hx ↦ ⟨x⁻¹, inv_pos.mpr hx, inv_inv x⟩⟩
  have hderiv : ∀ v ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ u⁻¹) (-(v ^ 2)⁻¹) (Ioi (0 : ℝ)) v :=
    fun v hv ↦ (hasDerivAt_inv (mem_Ioi.mp hv).ne').hasDerivWithinAt
  have hjac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv
    inv_injective.injOn (fun δ : ℝ ↦ masterKernel s δ z)
  rw [himg] at hjac
  rw [hjac]
  have hcongr : EqOn (fun v : ℝ ↦ |-(v ^ 2)⁻¹| • masterKernel s v⁻¹ z)
      (fun v : ℝ ↦ v ^ (a - 1) * Real.exp (-(r * v))) (Ioi (0 : ℝ)) := by
    intro v hv
    have hv_pos : 0 < v := mem_Ioi.mp hv
    simp only [smul_eq_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos hv_pos),
      masterKernel_apply]
    have hexp : -‖z‖ ^ 2 / (4 * v⁻¹) = -(r * v) := by
      rw [div_eq_mul_inv, mul_inv, inv_inv]; simp only [r]; ring
    have hrpow : (v ^ 2)⁻¹ * ((v⁻¹) ^ (n / 2 + 1 + s))⁻¹ = v ^ (a - 1) := by
      rw [Real.inv_rpow hv_pos.le, inv_inv, show (v ^ 2)⁻¹ = v ^ (-2 : ℝ) by
        rw [← Real.rpow_natCast, ← Real.rpow_neg hv_pos.le]; norm_num, ← Real.rpow_add hv_pos]
      congr 1; simp only [a]; ring
    rw [hexp, div_eq_mul_inv, ← mul_assoc, mul_comm (v ^ 2)⁻¹, mul_assoc]
    change Real.exp (-(r * v)) * ((v ^ 2)⁻¹ * ((v⁻¹) ^ (n / 2 + 1 + s))⁻¹) =
      v ^ (a - 1) * Real.exp (-(r * v))
    rw [hrpow, mul_comm]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]
  have h1r : (1 / r) ^ a = 4 ^ a / ‖z‖ ^ (n + 2 * s) := by
    have hdiv : 1 / r = 4 / ‖z‖ ^ 2 := by simp only [r]; field_simp [hz_pos.ne']
    rw [hdiv, Real.div_rpow (by norm_num) (sq_nonneg ‖z‖),
      show ‖z‖ ^ 2 = ‖z‖ ^ (2 : ℝ) by simp, ← Real.rpow_mul hz_pos.le]
    congr 2; simp only [a]; ring
  rw [h1r]
  ring

/-- Integrability of `δ ↦ masterKernel s δ z` on `(0, ∞)` for `s > 0` and `z ≠ 0`. -/
theorem integrableOn_masterKernel_Ioi {s : ℝ} (hs : 0 < s) {z : E} (hz : z ≠ 0) :
    IntegrableOn (fun δ : ℝ ↦ masterKernel s δ z) (Set.Ioi 0) volume := by
  by_contra h
  have h0 : ∫ δ in Set.Ioi (0 : ℝ), masterKernel s δ z = 0 := integral_undef h
  have hval := integral_Ioi_masterKernel hs hz
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have ha : 0 < (Module.finrank ℝ E : ℝ) / 2 + s := by positivity
  have hpos : 0 < 4 ^ ((Module.finrank ℝ E : ℝ) / 2 + s) *
      Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + s) /
        ‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) :=
    div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos ha))
      (Real.rpow_pos_of_pos hz_pos _)
  linarith

/-- Normalized time-subordination identity: for `s ∈ (0, 1)` and `z ≠ 0`, integrating
`c_{n, s} K_s(δ, z)` over `δ ∈ (0, ∞)` recovers the elliptic fractional Laplacian kernel
`MeasureTheory.fractionalKernelConst n (2s) / ‖z‖^{n + 2s}`. -/
theorem masterConst_mul_integral_Ioi_masterKernel {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {z : E}
    (hz : z ≠ 0) :
    masterConst (Module.finrank ℝ E) s * ∫ δ in Set.Ioi (0 : ℝ), masterKernel s δ z =
      MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) /
        ‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by
  rw [integral_Ioi_masterKernel hs₀ hz, mul_div_assoc',
    masterConst_mul_four_rpow_mul_gamma (Module.finrank ℝ E) hs₀ hs₁]

end MasterKernelBasic

section MasterKernelIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Spatial integrability of `masterKernel s δ` over `E` for `δ > 0`. -/
theorem integrable_masterKernel (s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (masterKernel (E := E) s δ) volume := by
  have hrew : masterKernel (E := E) s δ =
      fun z : E ↦ (4 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) * δ ^ (-(1 + s)) *
        TauCeti.heatKernel δ z := funext (masterKernel_eq_mul_heatKernel hδ)
  rw [hrew]
  exact (TauCeti.integrable_heatKernel hδ).const_mul _

/-- Exact spatial integral of `masterKernel s δ` over `E` for `δ > 0`. -/
theorem integral_masterKernel (s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ z : E, masterKernel s δ z =
      (4 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) * δ ^ (-(1 + s)) := by
  simp_rw [masterKernel_eq_mul_heatKernel hδ]
  rw [integral_const_mul, TauCeti.integral_heatKernel hδ, mul_one]

/-- Spatial integrability of the power-weighted moment `z ↦ ‖z‖^β * masterKernel s δ z` over `E`
for `β ≥ 0` and `δ > 0`. -/
theorem integrable_norm_rpow_mul_masterKernel (s : ℝ) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) :
    Integrable (fun z : E ↦ ‖z‖ ^ β * masterKernel s δ z) volume := by
  set k := Nat.ceil β
  set α : ℝ := (Module.finrank ℝ E : ℝ) / 2 + 1 + s
  have h2δ : 0 < 2 * δ := by positivity
  set C : ℝ := (1 + (8 * δ) ^ k * k.factorial) * (2 : ℝ) ^ α
  have hdom : Integrable (fun z : E ↦ C * masterKernel s (2 * δ) z) volume :=
    (integrable_masterKernel s h2δ).const_mul C
  have hmeas : AEStronglyMeasurable (fun z : E ↦ ‖z‖ ^ β * masterKernel s δ z) volume :=
    ((continuous_norm_rpow hβ).mul (continuous_masterKernel s δ)).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg z) β) (masterKernel_nonneg hδ.le z))]
  have h8δ_nn : 0 ≤ (8 * δ) ^ k * (k.factorial : ℝ) := by positivity
  have hpow_z : ‖z‖ ^ β * Real.exp (-‖z‖ ^ 2 / (4 * δ)) ≤
      (1 + (8 * δ) ^ k * k.factorial) * Real.exp (-‖z‖ ^ 2 / (8 * δ)) := by
    by_cases hz1 : ‖z‖ ≤ 1
    · have h1 : ‖z‖ ^ β ≤ 1 := Real.rpow_le_one (norm_nonneg z) hz1 hβ
      have hexp : Real.exp (-‖z‖ ^ 2 / (4 * δ)) ≤ Real.exp (-‖z‖ ^ 2 / (8 * δ)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg ‖z‖) (by positivity) (by linarith)
      calc
        ‖z‖ ^ β * Real.exp (-‖z‖ ^ 2 / (4 * δ))
          ≤ 1 * Real.exp (-‖z‖ ^ 2 / (8 * δ)) :=
            mul_le_mul h1 hexp (Real.exp_nonneg _) zero_le_one
        _ ≤ (1 + (8 * δ) ^ k * k.factorial) * Real.exp (-‖z‖ ^ 2 / (8 * δ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    · push Not at hz1
      have hβk : β ≤ 2 * (k : ℝ) := by linarith [Nat.le_ceil β]
      have hzk : ‖z‖ ^ β ≤ (‖z‖ ^ 2) ^ k := by
        calc ‖z‖ ^ β ≤ ‖z‖ ^ (2 * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hz1.le hβk
          _ = (‖z‖ ^ (2 : ℝ)) ^ (k : ℝ) := Real.rpow_mul (norm_nonneg z) 2 k
          _ = (‖z‖ ^ 2) ^ k := by simp
      set u := ‖z‖ ^ 2 / (8 * δ)
      have hu : 0 ≤ u := by positivity
      have hz2 : ‖z‖ ^ 2 = 8 * δ * u := by simp only [u]; field_simp [hδ.ne']
      have hexp_split : Real.exp (-‖z‖ ^ 2 / (4 * δ)) = Real.exp (-u) * Real.exp (-u) := by
        rw [← Real.exp_add]; congr 1; simp only [u]; ring
      have huk : u ^ k * Real.exp (-u) ≤ k.factorial := by
        have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
        exact (div_le_iff₀ hfac_pos).mp (Real.pow_div_factorial_le_exp u hu k) |>.trans_eq
          (mul_comm _ _)
      have hneg_u : -u = -‖z‖ ^ 2 / (8 * δ) := by simp only [u]; ring
      calc
        ‖z‖ ^ β * Real.exp (-‖z‖ ^ 2 / (4 * δ))
          ≤ (‖z‖ ^ 2) ^ k * (Real.exp (-u) * Real.exp (-u)) := by
            rw [← hexp_split]; exact mul_le_mul_of_nonneg_right hzk (Real.exp_nonneg _)
        _ = (8 * δ) ^ k * (u ^ k * Real.exp (-u)) * Real.exp (-u) := by rw [hz2, mul_pow]; ring
        _ ≤ (8 * δ) ^ k * k.factorial * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huk (by positivity))
              (Real.exp_nonneg _)
        _ ≤ (1 + (8 * δ) ^ k * k.factorial) * Real.exp (-‖z‖ ^ 2 / (8 * δ)) := by
            rw [← hneg_u]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  rw [masterKernel_apply, masterKernel_apply]
  have h2δ_pow : (2 * δ) ^ α = (2 : ℝ) ^ α * δ ^ α := Real.mul_rpow zero_le_two hδ.le
  have hδ_pos : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
  have h2_pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
  calc
    ‖z‖ ^ β * (Real.exp (-‖z‖ ^ 2 / (4 * δ)) / δ ^ α)
      = (‖z‖ ^ β * Real.exp (-‖z‖ ^ 2 / (4 * δ))) / δ ^ α := by ring
    _ ≤ ((1 + (8 * δ) ^ k * k.factorial) * Real.exp (-‖z‖ ^ 2 / (8 * δ))) / δ ^ α :=
        div_le_div_of_nonneg_right hpow_z hδ_pos.le
    _ = C * (Real.exp (-‖z‖ ^ 2 / (4 * (2 * δ))) / (2 * δ) ^ α) := by
        simp only [C, h2δ_pow, show 4 * (2 * δ) = 8 * δ by ring]
        field_simp [hδ_pos.ne', h2_pos.ne']

/-- Parabolic spatial moment scaling identity for `z ↦ ‖z‖^β * masterKernel s δ z` (`β ≥ 0`,
`δ > 0`) obtained by the Haar dilation `z = √δ • w`. -/
theorem integral_norm_rpow_mul_masterKernel (s : ℝ) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) :
    ∫ z : E, ‖z‖ ^ β * masterKernel s δ z =
      δ ^ (β / 2 - 1 - s) * ∫ w : E, ‖w‖ ^ β * masterKernel s 1 w := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp only [Real.rpow_zero, one_mul, zero_div, zero_sub]
    rw [integral_masterKernel s hδ, integral_masterKernel s zero_lt_one, Real.one_rpow, mul_one,
      show -1 - s = -(1 + s) by ring]
    ring
  · set n : ℝ := (Module.finrank ℝ E : ℝ)
    set R : ℝ := (Real.sqrt δ)⁻¹
    have hsqrt : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
    have hR : 0 < R := inv_pos.mpr hsqrt
    have hsmul := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
      (fun w : E ↦ ‖w‖ ^ β * masterKernel s 1 w) R (hR := hR.le)
    have hRn : (R ^ Module.finrank ℝ E)⁻¹ = δ ^ (n / 2) := by
      simp only [R, inv_pow, inv_inv]
      rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hδ.le]
      congr 1; simp only [n]; ring
    have hpt : ∀ z : E, ‖z‖ ^ β * masterKernel s δ z =
        (δ ^ (β / 2) / δ ^ (n / 2 + 1 + s)) * (‖R • z‖ ^ β * masterKernel s 1 (R • z)) := by
      intro z
      by_cases hz : z = 0
      · simp [hz, Real.zero_rpow hβ_pos.ne']
      · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have hnorm : ‖R • z‖ = R * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hR.le]
        have hnorm_sq : -‖R • z‖ ^ 2 / (4 * 1) = -‖z‖ ^ 2 / (4 * δ) := by
          rw [hnorm, mul_pow]; simp only [R, inv_pow, Real.sq_sqrt hδ.le]; ring
        have hnorm_rpow : δ ^ (β / 2) * (R * ‖z‖) ^ β = ‖z‖ ^ β := by
          rw [Real.mul_rpow hR.le hz_pos.le, ← mul_assoc]
          have hcancel : δ ^ (β / 2) * R ^ β = 1 := by
            simp only [R]
            rw [Real.inv_rpow hsqrt.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hδ.le,
              show (1 : ℝ) / 2 * β = β / 2 by ring,
              mul_inv_cancel₀ (Real.rpow_pos_of_pos hδ _).ne']
          rw [hcancel, one_mul]
        rw [masterKernel_apply, masterKernel_apply, hnorm_sq, Real.one_rpow, div_one, hnorm]
        calc
          ‖z‖ ^ β * (Real.exp (-‖z‖ ^ 2 / (4 * δ)) / δ ^ (n / 2 + 1 + s))
            = (δ ^ (β / 2) * (R * ‖z‖) ^ β) * Real.exp (-‖z‖ ^ 2 / (4 * δ)) /
                δ ^ (n / 2 + 1 + s) := by rw [hnorm_rpow]; ring
          _ = δ ^ (β / 2) / δ ^ (n / 2 + 1 + s) *
                ((R * ‖z‖) ^ β * Real.exp (-‖z‖ ^ 2 / (4 * δ))) := by ring
    simp_rw [hpt]
    rw [integral_const_mul, hsmul, smul_eq_mul, hRn, ← mul_assoc]
    congr 1
    rw [div_eq_mul_inv, ← Real.rpow_neg hδ.le, mul_assoc, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
    congr 1; ring

end MasterKernelIntegral

section SlowlyIncreasing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A space-time function `u : E × ℝ → ℝ` is **slowly increasing** of fractional order `s` if it
is locally integrable on `E × ℝ` and for every terminal time `t : ℝ`, the Gaussian-weighted tail
`|u(y, τ)| exp(-‖y‖² / (4(t - τ))) / (1 + (t - τ)^{dim E / 2 + 1 + s})` is integrable over the
open past half-space `E × (-∞, t)`. -/
def MemSlowlyIncreasing (s : ℝ) (u : E × ℝ → ℝ) : Prop :=
  MeasureTheory.LocallyIntegrable u volume ∧
    ∀ t : ℝ, MeasureTheory.IntegrableOn
      (fun p : E × ℝ ↦ |u p| * Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) /
        (1 + (t - p.2) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1 + s)))
      (Set.univ ×ˢ Set.Iio t) volume

theorem memSlowlyIncreasing_def :
    MemSlowlyIncreasing (E := E) = fun s u ↦
      MeasureTheory.LocallyIntegrable u volume ∧
        ∀ t : ℝ, MeasureTheory.IntegrableOn
          (fun p : E × ℝ ↦ |u p| * Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) /
            (1 + (t - p.2) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1 + s)))
          (Set.univ ×ˢ Set.Iio t) volume := by rfl

@[simp]
theorem memSlowlyIncreasing_iff (s : ℝ) (u : E × ℝ → ℝ) :
    MemSlowlyIncreasing s u ↔
      MeasureTheory.LocallyIntegrable u volume ∧
        ∀ t : ℝ, MeasureTheory.IntegrableOn
          (fun p : E × ℝ ↦ |u p| * Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) /
            (1 + (t - p.2) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1 + s)))
          (Set.univ ×ˢ Set.Iio t) volume := by rfl

/-- Local integrability projection for `MemSlowlyIncreasing s u`. -/
theorem MemSlowlyIncreasing.locallyIntegrable {s : ℝ} {u : E × ℝ → ℝ}
    (hu : MemSlowlyIncreasing s u) : LocallyIntegrable u volume := hu.1

/-- Past-half-space weighted integrability projection for `MemSlowlyIncreasing s u`. -/
theorem MemSlowlyIncreasing.integrableOn {s : ℝ} {u : E × ℝ → ℝ}
    (hu : MemSlowlyIncreasing s u) (t : ℝ) :
    IntegrableOn
      (fun p : E × ℝ ↦ |u p| * Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) /
        (1 + (t - p.2) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1 + s)))
      (Set.univ ×ˢ Set.Iio t) volume := hu.2 t

private theorem aestronglyMeasurable_slowWeight {s : ℝ} {u : E × ℝ → ℝ}
    (hu : AEStronglyMeasurable u volume) (t : ℝ) :
    AEStronglyMeasurable
      (fun p : E × ℝ ↦ |u p| * Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) /
        (1 + (t - p.2) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1 + s)))
      (volume.restrict (Set.univ ×ˢ Set.Iio t)) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) / 2 + 1 + s
  have hcont : ContinuousOn
      (fun p : E × ℝ ↦ Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) / (1 + (t - p.2) ^ α))
      (Set.univ ×ˢ Set.Iio t) := by
    refine ContinuousOn.div (Real.continuous_exp.comp_continuousOn (ContinuousOn.div
      (continuous_fst.norm.pow 2).neg.continuousOn
      (continuous_const.mul (continuous_const.sub continuous_snd)).continuousOn
      fun p hp ↦ by have := sub_pos.mpr hp.2; positivity))
      (continuousOn_const.add ((continuous_const.sub continuous_snd).continuousOn.rpow_const
        fun p hp ↦ Or.inl (sub_pos.mpr hp.2).ne'))
      fun p hp ↦ by have := Real.rpow_nonneg (sub_pos.mpr hp.2).le α; linarith
  exact (hu.norm.restrict.mul
    (hcont.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Iio))).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv, mul_assoc])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem slowWeight_nonneg {s : ℝ} (u : E × ℝ → ℝ) {t : ℝ} {p : E × ℝ}
    (hp : p ∈ (Set.univ ×ˢ Set.Iio t : Set (E × ℝ))) :
    0 ≤ |u p| * Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) /
      (1 + (t - p.2) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1 + s)) :=
  div_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
    (add_nonneg zero_le_one (Real.rpow_nonneg (sub_pos.mpr hp.2).le _))

/-- Tonelli characterization of `MemSlowlyIncreasing s u` via finiteness of the iterated past
lintegral `∫⁻ τ in (-∞, t), ∫⁻ x : E, ENNReal.ofReal (...) < ⊤` for every `t : ℝ`. -/
theorem memSlowlyIncreasing_iff_lintegral (s : ℝ) (u : E × ℝ → ℝ) :
    MemSlowlyIncreasing s u ↔
      LocallyIntegrable u volume ∧
        ∀ t : ℝ, ∫⁻ τ in Set.Iio t, ∫⁻ x : E, ENNReal.ofReal
          (|u (x, τ)| * Real.exp (-‖x‖ ^ 2 / (4 * (t - τ))) /
            (1 + (t - τ) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1 + s))) < ⊤ := by
  rw [memSlowlyIncreasing_iff]
  refine and_congr_right fun hu_loc ↦ forall_congr' fun t ↦ ?_
  set F : E × ℝ → ℝ := fun p ↦
    |u p| * Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) /
      (1 + (t - p.2) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1 + s))
  set S : Set (E × ℝ) := Set.univ ×ˢ Set.Iio t
  have hmS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Iio
  have hmeas : AEStronglyMeasurable F (volume.restrict S) :=
    aestronglyMeasurable_slowWeight hu_loc.aestronglyMeasurable t
  have haemeas : AEMeasurable (fun p ↦ ENNReal.ofReal (F p)) (volume.restrict S) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hmeas.aemeasurable
  have hfin : HasFiniteIntegral F (volume.restrict S) ↔ ∫⁻ p in S, ENNReal.ofReal (F p) < ⊤ :=
    hasFiniteIntegral_iff_ofReal
      ((ae_restrict_iff' hmS).mpr (Filter.Eventually.of_forall fun p hp ↦ slowWeight_nonneg u hp))
  have hprod : (volume : Measure (E × ℝ)) = (volume : Measure E).prod (volume : Measure ℝ) := rfl
  have htonelli : ∫⁻ p in S, ENNReal.ofReal (F p) =
      ∫⁻ τ in Set.Iio t, ∫⁻ x : E, ENNReal.ofReal (F (x, τ)) := by
    rw [hprod, setLIntegral_prod_symm _ haemeas]
    simp
  exact ⟨fun h ↦ htonelli ▸ hfin.mp h.2, fun h ↦ ⟨hmeas, hfin.mpr (htonelli.symm ▸ h)⟩⟩

/-- The zero function belongs to `MemSlowlyIncreasing s`. -/
theorem MemSlowlyIncreasing.zero (s : ℝ) : MemSlowlyIncreasing s (0 : E × ℝ → ℝ) :=
  ⟨locallyIntegrable_const 0, fun _ ↦ by simp⟩

/-- Order domination closure: if `v` is locally integrable and `|v| ≤ |u|` pointwise, then
`MemSlowlyIncreasing s u` implies `MemSlowlyIncreasing s v`. -/
theorem MemSlowlyIncreasing.of_le {s : ℝ} {u v : E × ℝ → ℝ} (hu : MemSlowlyIncreasing s u)
    (hv_loc : LocallyIntegrable v volume) (huv : ∀ p, |v p| ≤ |u p|) :
    MemSlowlyIncreasing s v := by
  refine ⟨hv_loc, fun t ↦ ?_⟩
  have hmS : MeasurableSet (Set.univ ×ˢ Set.Iio t : Set (E × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Iio
  refine (hu.integrableOn t).mono' (aestronglyMeasurable_slowWeight hv_loc.aestronglyMeasurable t)
    ((ae_restrict_iff' hmS).mpr (Filter.Eventually.of_forall fun p hp ↦ ?_))
  rw [Real.norm_of_nonneg (slowWeight_nonneg v hp)]
  have ht : 0 < t - p.2 := sub_pos.mpr hp.2
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (huv p) (Real.exp_nonneg _))
    (add_nonneg zero_le_one (Real.rpow_nonneg ht.le _))

/-- Almost-everywhere congruence invariance of `MemSlowlyIncreasing s`. -/
theorem MemSlowlyIncreasing.congr_ae {s : ℝ} {u v : E × ℝ → ℝ} (hu : MemSlowlyIncreasing s u)
    (huv : u =ᵐ[volume] v) : MemSlowlyIncreasing s v := by
  refine ⟨hu.locallyIntegrable.congr huv, fun t ↦ (hu.integrableOn t).congr_fun_ae ?_⟩
  filter_upwards [ae_restrict_of_ae huv] with p hp
  simp [hp]

/-- Closure of `MemSlowlyIncreasing s` under pointwise absolute value. -/
theorem MemSlowlyIncreasing.abs {s : ℝ} {u : E × ℝ → ℝ} (hu : MemSlowlyIncreasing s u) :
    MemSlowlyIncreasing s (fun p ↦ |u p|) :=
  hu.of_le
    (hu.locallyIntegrable.mono hu.locallyIntegrable.aestronglyMeasurable.norm
      (Filter.Eventually.of_forall fun _ ↦ by simp))
    fun _ ↦ by simp

/-- Closure of `MemSlowlyIncreasing s` under negation. -/
theorem MemSlowlyIncreasing.neg {s : ℝ} {u : E × ℝ → ℝ} (hu : MemSlowlyIncreasing s u) :
    MemSlowlyIncreasing s (-u) :=
  hu.of_le hu.locallyIntegrable.neg fun _ ↦ by simp

/-- Closure of `MemSlowlyIncreasing s` under scalar multiplication. -/
theorem MemSlowlyIncreasing.smul {s : ℝ} (c : ℝ) {u : E × ℝ → ℝ}
    (hu : MemSlowlyIncreasing s u) : MemSlowlyIncreasing s (c • u) := by
  refine ⟨hu.locallyIntegrable.smul c, fun t ↦ ?_⟩
  have hrew : (fun p : E × ℝ ↦
      |(c • u) p| * Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) /
        (1 + (t - p.2) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1 + s))) =
      fun p : E × ℝ ↦ |c| *
        (|u p| * Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) /
          (1 + (t - p.2) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1 + s))) := by
    ext p; simp only [Pi.smul_apply, smul_eq_mul, abs_mul]; ring
  rw [hrew]
  exact (hu.integrableOn t).const_mul |c|

/-- Closure of `MemSlowlyIncreasing s` under addition. -/
theorem MemSlowlyIncreasing.add {s : ℝ} {u v : E × ℝ → ℝ} (hu : MemSlowlyIncreasing s u)
    (hv : MemSlowlyIncreasing s v) : MemSlowlyIncreasing s (u + v) := by
  have hloc := hu.locallyIntegrable.add hv.locallyIntegrable
  refine ⟨hloc, fun t ↦ ?_⟩
  have hmS : MeasurableSet (Set.univ ×ˢ Set.Iio t : Set (E × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Iio
  refine ((hu.integrableOn t).add (hv.integrableOn t)).mono'
    (aestronglyMeasurable_slowWeight hloc.aestronglyMeasurable t)
    ((ae_restrict_iff' hmS).mpr (Filter.Eventually.of_forall fun p hp ↦ ?_))
  rw [Real.norm_of_nonneg (slowWeight_nonneg (u + v) hp)]
  have ht : 0 < t - p.2 := sub_pos.mpr hp.2
  simp only [Pi.add_apply]
  rw [← add_div, ← add_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (abs_add_le (u p) (v p)) (Real.exp_nonneg _))
    (add_nonneg zero_le_one (Real.rpow_nonneg ht.le _))

/-- Closure of `MemSlowlyIncreasing s` under subtraction. -/
theorem MemSlowlyIncreasing.sub {s : ℝ} {u v : E × ℝ → ℝ} (hu : MemSlowlyIncreasing s u)
    (hv : MemSlowlyIncreasing s v) : MemSlowlyIncreasing s (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

private theorem integrableOn_rpow_div_one_add_rpow_Ioi {n : ℝ} {s : ℝ} (hn : 0 ≤ n)
    (hs : 0 < s) :
    IntegrableOn (fun δ : ℝ ↦ δ ^ (n / 2) / (1 + δ ^ (n / 2 + 1 + s))) (Set.Ioi 0) volume := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  have hcont :
      ContinuousOn (fun δ : ℝ ↦ δ ^ (n / 2) / (1 + δ ^ (n / 2 + 1 + s))) (Set.Ioi 0) := by
    refine ContinuousOn.div (continuousOn_id.rpow_const fun δ hδ ↦ Or.inl (mem_Ioi.mp hδ).ne')
      (continuousOn_const.add (continuousOn_id.rpow_const fun δ hδ ↦ Or.inl (mem_Ioi.mp hδ).ne'))
      fun δ hδ ↦ by have := Real.rpow_nonneg (mem_Ioi.mp hδ).le (n / 2 + 1 + s); linarith
  refine IntegrableOn.union ?_ ?_
  · have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc 0 1) volume :=
      integrableOn_const (by simp)
    refine hconst.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun δ hδ ↦ ?_))
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hδ.1.le _)
      (add_nonneg zero_le_one (Real.rpow_nonneg hδ.1.le _)))]
    have hnum : δ ^ (n / 2) ≤ 1 := Real.rpow_le_one hδ.1.le hδ.2 (by positivity)
    have hden : 1 ≤ 1 + δ ^ (n / 2 + 1 + s) :=
      le_add_of_nonneg_right (Real.rpow_nonneg hδ.1.le _)
    exact div_le_one_of_le₀ (hnum.trans hden) (by positivity)
  · refine (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + s) < -1) zero_lt_one).mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun δ hδ ↦ ?_))
    have hδ_pos : 0 < δ := zero_lt_one.trans (mem_Ioi.mp hδ)
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hδ_pos.le _)
      (add_nonneg zero_le_one (Real.rpow_nonneg hδ_pos.le _)))]
    calc
      δ ^ (n / 2) / (1 + δ ^ (n / 2 + 1 + s))
        ≤ δ ^ (n / 2) / δ ^ (n / 2 + 1 + s) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hδ_pos.le _)
            (Real.rpow_pos_of_pos hδ_pos _) (by linarith)
      _ = δ ^ (-(1 + s)) := by rw [← Real.rpow_sub hδ_pos]; congr 1; ring

/-- Constant functions belong to `MemSlowlyIncreasing s` for every `s > 0`. -/
theorem MemSlowlyIncreasing.const {s : ℝ} (hs : 0 < s) (c : ℝ) :
    MemSlowlyIncreasing s (fun _ : E × ℝ ↦ c) := by
  suffices h1 : MemSlowlyIncreasing s (fun _ : E × ℝ ↦ (1 : ℝ)) by
    simpa [Pi.smul_def] using h1.smul c
  rw [memSlowlyIncreasing_iff_lintegral]
  refine ⟨locallyIntegrable_const 1, fun t ↦ ?_⟩
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set α : ℝ := n / 2 + 1 + s
  have hspatial : ∀ τ ∈ Set.Iio t,
      (∫⁻ x : E,
        ENNReal.ofReal
          (|(1 : ℝ)| * Real.exp (-‖x‖ ^ 2 / (4 * (t - τ))) / (1 + (t - τ) ^ α))) =
        ENNReal.ofReal
          ((4 * Real.pi) ^ (n / 2) * ((t - τ) ^ (n / 2) / (1 + (t - τ) ^ α))) := by
    intro τ hτ
    have hδ : 0 < t - τ := sub_pos.mpr hτ
    have hpt : ∀ x : E,
        |(1 : ℝ)| * Real.exp (-‖x‖ ^ 2 / (4 * (t - τ))) / (1 + (t - τ) ^ α) =
          ((t - τ) ^ α / (1 + (t - τ) ^ α)) * masterKernel s (t - τ) x := by
      intro x
      rw [abs_one, one_mul, masterKernel_apply]
      change Real.exp (-‖x‖ ^ 2 / (4 * (t - τ))) / (1 + (t - τ) ^ α) =
        (t - τ) ^ α / (1 + (t - τ) ^ α) *
          (Real.exp (-‖x‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ α)
      have hpos : (t - τ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hδ α).ne'
      field_simp [hpos]
    simp_rw [hpt]
    have hc_nn : 0 ≤ (t - τ) ^ α / (1 + (t - τ) ^ α) :=
      div_nonneg (Real.rpow_nonneg hδ.le α) (add_nonneg zero_le_one (Real.rpow_nonneg hδ.le α))
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_masterKernel s hδ).const_mul _)
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg hc_nn (masterKernel_nonneg hδ.le x)),
      integral_const_mul, integral_masterKernel s hδ]
    congr 1
    have hpow : (t - τ) ^ α * (t - τ) ^ (-(1 + s)) = (t - τ) ^ (n / 2) := by
      rw [← Real.rpow_add hδ]; congr 1; simp only [α]; ring
    calc
      (t - τ) ^ α / (1 + (t - τ) ^ α) * ((4 * Real.pi) ^ (n / 2) * (t - τ) ^ (-(1 + s)))
        = (4 * Real.pi) ^ (n / 2) *
            (((t - τ) ^ α * (t - τ) ^ (-(1 + s))) / (1 + (t - τ) ^ α)) := by ring
      _ = (4 * Real.pi) ^ (n / 2) * ((t - τ) ^ (n / 2) / (1 + (t - τ) ^ α)) := by rw [hpow]
  rw [setLIntegral_congr_fun measurableSet_Iio hspatial]
  let φ : ℝ ≃ₜ ℝ := (Homeomorph.neg ℝ).trans (Homeomorph.addRight t)
  have hφ_apply : ∀ τ : ℝ, φ τ = t - τ := fun τ ↦ by simp [φ, sub_eq_add_neg, add_comm]
  have hmp : MeasurePreserving φ (volume.restrict (Set.Iio t)) (volume.restrict (Set.Ioi 0)) := by
    have h1 : MeasurePreserving φ volume volume :=
      (measurePreserving_add_right volume t).comp (Measure.measurePreserving_neg volume)
    have hpre : φ ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio t := by ext τ; simp [hφ_apply, sub_pos]
    simpa [hpre] using h1.restrict_preimage (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
  set g : ℝ → ℝ := fun δ ↦ (4 * Real.pi) ^ (n / 2) * (δ ^ (n / 2) / (1 + δ ^ α))
  have hg_int : IntegrableOn g (Set.Ioi 0) volume :=
    (integrableOn_rpow_div_one_add_rpow_Ioi (Nat.cast_nonneg _) hs).const_mul _
  have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] g :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun δ hδ ↦
      mul_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg (mem_Ioi.mp hδ).le _)
        (add_nonneg zero_le_one (Real.rpow_nonneg (mem_Ioi.mp hδ).le _))))
  have hcomp_eq : (fun τ : ℝ ↦ ENNReal.ofReal (g (t - τ))) =
      fun τ ↦ ENNReal.ofReal (g (φ τ)) := by ext τ; rw [hφ_apply]
  change ∫⁻ τ in Set.Iio t, ENNReal.ofReal (g (t - τ)) < ⊤
  rw [hcomp_eq, hmp.lintegral_comp_emb φ.measurableEmbedding (fun δ ↦ ENNReal.ofReal (g δ))]
  exact (hasFiniteIntegral_iff_ofReal hg_nn).mp hg_int.2

/-- Every globally bounded measurable function on `E × ℝ` belongs to `MemSlowlyIncreasing s` for
`s > 0`. -/
theorem MemSlowlyIncreasing.of_bounded {s : ℝ} (hs : 0 < s) {u : E × ℝ → ℝ}
    (hu_meas : AEStronglyMeasurable u volume) {M : ℝ} (hu_bdd : ∀ p, |u p| ≤ M) :
    MemSlowlyIncreasing s u := by
  have hM : ∀ p, |u p| ≤ max M 0 := fun p ↦ (hu_bdd p).trans (le_max_left M 0)
  have hloc : LocallyIntegrable u volume :=
    locallyIntegrable_iff.mpr fun K hK ↦
      (integrableOn_const (C := max M 0) hK.measure_lt_top.ne).mono' hu_meas.restrict
        (Filter.Eventually.of_forall fun p ↦ by simpa using hM p)
  exact (MemSlowlyIncreasing.const hs (max M 0)).of_le hloc fun p ↦ by
    simpa [abs_of_nonneg (le_max_right M 0)] using hM p

/-- Every compactly supported continuous function on `E × ℝ` belongs to `MemSlowlyIncreasing s`
for arbitrary `s : ℝ`. -/
theorem MemSlowlyIncreasing.of_hasCompactSupport {s : ℝ} {u : E × ℝ → ℝ} (hu : Continuous u)
    (hc : HasCompactSupport u) : MemSlowlyIncreasing s u := by
  refine ⟨hu.locallyIntegrable, fun t ↦ ?_⟩
  have hint : IntegrableOn (fun p : E × ℝ ↦ |u p|) (Set.univ ×ˢ Set.Iio t) volume :=
    (hu.integrable_of_hasCompactSupport hc).norm.integrableOn
  have hmS : MeasurableSet (Set.univ ×ˢ Set.Iio t : Set (E × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Iio
  refine hint.mono' (aestronglyMeasurable_slowWeight hu.aestronglyMeasurable t)
    ((ae_restrict_iff' hmS).mpr (Filter.Eventually.of_forall fun p hp ↦ ?_))
  rw [Real.norm_of_nonneg (slowWeight_nonneg u hp)]
  have ht : 0 < t - p.2 := sub_pos.mpr hp.2
  have hexp : Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  have hden : 1 ≤ 1 + (t - p.2) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1 + s) :=
    le_add_of_nonneg_right (Real.rpow_nonneg ht.le _)
  refine div_le_of_le_mul₀ (by positivity) (abs_nonneg _) ?_
  calc
    |u p| * Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2)))
      ≤ |u p| * 1 := mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
    _ ≤ |u p| * (1 + (t - p.2) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1 + s)) :=
        mul_le_mul_of_nonneg_left hden (abs_nonneg _)

/-- Space-time translation invariance of `MemSlowlyIncreasing s` for `s > 0`. -/
theorem MemSlowlyIncreasing.comp_add_right {s : ℝ} (hs : 0 < s) (x₀ : E) (t₀ : ℝ)
    {u : E × ℝ → ℝ} (hu : MemSlowlyIncreasing s u) :
    MemSlowlyIncreasing s (fun p ↦ u (p.1 + x₀, p.2 + t₀)) := by
  let Φ : E × ℝ ≃ₜ E × ℝ := (Homeomorph.addRight x₀).prodCongr (Homeomorph.addRight t₀)
  have hmp : MeasurePreserving Φ volume volume :=
    (measurePreserving_add_right volume x₀).prod (measurePreserving_add_right volume t₀)
  have hemb : MeasurableEmbedding Φ := Φ.measurableEmbedding
  have hloc : LocallyIntegrable (fun p : E × ℝ ↦ u (p.1 + x₀, p.2 + t₀)) volume := by
    refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
    have hcomp := ((hmp.integrableOn_comp_preimage hemb).mpr
      (locallyIntegrable_iff.mp hu.locallyIntegrable _ (hK.image Φ.continuous))).mono_set
        (subset_preimage_image Φ K)
    exact hcomp.congr_fun (fun _ _ ↦ rfl) hK.isClosed.measurableSet
  refine ⟨hloc, fun t ↦ ?_⟩
  set T₀ : ℝ := t + t₀
  set α : ℝ := (Module.finrank ℝ E : ℝ) / 2 + 1 + s
  have hα : 0 ≤ α := by positivity
  have hpre : Φ ⁻¹' (Set.univ ×ˢ Set.Iio T₀) = Set.univ ×ˢ Set.Iio t := by
    ext p; simp [Φ, T₀]
  suffices hdom : IntegrableOn
      (fun q : E × ℝ ↦
        |u q| * Real.exp (-‖q.1 - x₀‖ ^ 2 / (4 * (T₀ - q.2))) / (1 + (T₀ - q.2) ^ α))
      (Set.univ ×ˢ Set.Iio T₀) volume by
    have hcomp := (hmp.integrableOn_comp_preimage hemb).mpr hdom
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun p _ ↦ ?_) (MeasurableSet.univ.prod measurableSet_Iio)
    change |u (p.1 + x₀, p.2 + t₀)| *
        Real.exp (-‖p.1 + x₀ - x₀‖ ^ 2 / (4 * (t + t₀ - (p.2 + t₀)))) /
          (1 + (t + t₀ - (p.2 + t₀)) ^ α) =
      |u (p.1 + x₀, p.2 + t₀)| * Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) / (1 + (t - p.2) ^ α)
    rw [add_sub_cancel_right, add_sub_add_right_eq_sub]
  set C : ℝ := Real.exp (‖x₀‖ ^ 2 / 4) * (1 + (2 : ℝ) ^ α)
  have hsub : (Set.univ ×ˢ Set.Iio T₀ : Set (E × ℝ)) ⊆ Set.univ ×ˢ Set.Iio (T₀ + 1) :=
    prod_mono Subset.rfl (Iio_subset_Iio (by linarith))
  have hmS : MeasurableSet (Set.univ ×ˢ Set.Iio T₀ : Set (E × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Iio
  have hmeas_shift : AEStronglyMeasurable
      (fun q : E × ℝ ↦
        |u q| * Real.exp (-‖q.1 - x₀‖ ^ 2 / (4 * (T₀ - q.2))) / (1 + (T₀ - q.2) ^ α))
      (volume.restrict (Set.univ ×ˢ Set.Iio T₀)) := by
    have hcont : ContinuousOn
        (fun q : E × ℝ ↦
          Real.exp (-‖q.1 - x₀‖ ^ 2 / (4 * (T₀ - q.2))) / (1 + (T₀ - q.2) ^ α))
        (Set.univ ×ˢ Set.Iio T₀) := by
      refine ContinuousOn.div ?_ ?_ ?_
      · refine Real.continuous_exp.comp_continuousOn (ContinuousOn.div ?_ ?_ ?_)
        · exact ((continuous_fst.sub continuous_const).norm.pow 2).neg.continuousOn
        · exact (continuous_const.mul (continuous_const.sub continuous_snd)).continuousOn
        · intro q hq; have := sub_pos.mpr hq.2; positivity
      · exact continuousOn_const.add
          ((continuous_const.sub continuous_snd).continuousOn.rpow_const
            fun q hq ↦ Or.inl (sub_pos.mpr hq.2).ne')
      · intro q hq
        have : 0 ≤ (T₀ - q.2) ^ α := Real.rpow_nonneg (sub_pos.mpr hq.2).le α
        linarith
    exact (hu.locallyIntegrable.aestronglyMeasurable.norm.restrict.mul
      (hcont.aestronglyMeasurable hmS)).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv, mul_assoc])
  refine (((hu.integrableOn (T₀ + 1)).mono_set hsub).const_mul C).mono' hmeas_shift
    ((ae_restrict_iff' hmS).mpr (Filter.Eventually.of_forall fun q hq ↦ ?_))
  set δ := T₀ - q.2
  have hδ : 0 < δ := sub_pos.mpr hq.2
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
    (add_nonneg zero_le_one (Real.rpow_nonneg hδ.le α)))]
  have hexp_le : Real.exp (-‖q.1 - x₀‖ ^ 2 / (4 * δ)) ≤
      Real.exp (‖x₀‖ ^ 2 / 4) * Real.exp (-‖q.1‖ ^ 2 / (4 * (δ + 1))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hnsq := norm_sq_div_four_add_one_le q.1 x₀ hδ
    rw [neg_div, neg_div]
    linarith
  have hden_le : (1 + δ ^ α)⁻¹ ≤ (1 + (2 : ℝ) ^ α) / (1 + (δ + 1) ^ α) := by
    rw [inv_eq_one_div, div_le_div_iff₀
      (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hδ.le α))
      (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg (by positivity) α))]
    simpa using one_add_add_one_rpow_le hα hδ
  rw [show T₀ + 1 - q.2 = δ + 1 by simp only [δ]; ring]
  calc
    |u q| * Real.exp (-‖q.1 - x₀‖ ^ 2 / (4 * δ)) / (1 + δ ^ α)
      = |u q| * (Real.exp (-‖q.1 - x₀‖ ^ 2 / (4 * δ)) * (1 + δ ^ α)⁻¹) := by ring
    _ ≤ |u q| * ((Real.exp (‖x₀‖ ^ 2 / 4) * Real.exp (-‖q.1‖ ^ 2 / (4 * (δ + 1)))) *
          ((1 + (2 : ℝ) ^ α) / (1 + (δ + 1) ^ α))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hexp_le hden_le
            (inv_nonneg.mpr (add_nonneg zero_le_one (Real.rpow_nonneg hδ.le α))) (by positivity))
          (abs_nonneg _)
    _ = C * (|u q| * Real.exp (-‖q.1‖ ^ 2 / (4 * (δ + 1))) / (1 + (δ + 1) ^ α)) := by
        simp only [C]; ring

/-- Spatial linear-isometry invariance of `MemSlowlyIncreasing s`. -/
theorem MemSlowlyIncreasing.comp_linearIsometryEquiv_fst {s : ℝ} (Q : E ≃ₗᵢ[ℝ] E)
    {u : E × ℝ → ℝ} (hu : MemSlowlyIncreasing s u) :
    MemSlowlyIncreasing s (fun p ↦ u (Q p.1, p.2)) := by
  let Φ : E × ℝ ≃ₜ E × ℝ := Q.toHomeomorph.prodCongr (Homeomorph.refl ℝ)
  have hmp : MeasurePreserving Φ volume volume :=
    Q.measurePreserving.prod (MeasurePreserving.id volume)
  have hemb : MeasurableEmbedding Φ := Φ.measurableEmbedding
  have hloc : LocallyIntegrable (fun p : E × ℝ ↦ u (Q p.1, p.2)) volume := by
    refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
    have hcomp := ((hmp.integrableOn_comp_preimage hemb).mpr
      (locallyIntegrable_iff.mp hu.locallyIntegrable _ (hK.image Φ.continuous))).mono_set
        (subset_preimage_image Φ K)
    exact hcomp.congr_fun (fun _ _ ↦ rfl) hK.isClosed.measurableSet
  refine ⟨hloc, fun t ↦ ?_⟩
  have hpre : Φ ⁻¹' (Set.univ ×ˢ Set.Iio t) = Set.univ ×ˢ Set.Iio t := by ext p; simp [Φ]
  have hcomp := (hmp.integrableOn_comp_preimage hemb).mpr (hu.integrableOn t)
  rw [hpre] at hcomp
  refine hcomp.congr_fun (fun p _ ↦ ?_) (MeasurableSet.univ.prod measurableSet_Iio)
  change |u (Q p.1, p.2)| * Real.exp (-‖Q p.1‖ ^ 2 / (4 * (t - p.2))) /
      (1 + (t - p.2) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1 + s)) =
    |u (Q p.1, p.2)| * Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) /
      (1 + (t - p.2) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1 + s))
  rw [Q.norm_map]

private theorem measure_map_parabolicScale {r : ℝ} (hr : 0 < r) :
    Measure.map (fun p : E × ℝ ↦ (r • p.1, r ^ 2 * p.2)) volume =
      ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹ * (r ^ 2)⁻¹) • (volume : Measure (E × ℝ)) := by
  have hprod : (volume : Measure (E × ℝ)) = (volume : Measure E).prod (volume : Measure ℝ) := rfl
  have hmap1 : Measure.map (r • · : E → E) volume =
      ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) • (volume : Measure E) := by
    rw [Measure.map_addHaar_smul volume hr.ne', abs_of_pos (inv_pos.mpr (pow_pos hr _))]
  have hmap2 : Measure.map (fun τ : ℝ ↦ r ^ 2 * τ) volume =
      ENNReal.ofReal ((r ^ 2)⁻¹) • (volume : Measure ℝ) := by
    have hsmul : (fun τ : ℝ ↦ r ^ 2 * τ) = ((r ^ 2) • · : ℝ → ℝ) := rfl
    rw [hsmul, Measure.map_addHaar_smul volume (sq_pos_of_pos hr).ne', Module.finrank_self,
      pow_one, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hr))]
  have hf : (fun p : E × ℝ ↦ (r • p.1, r ^ 2 * p.2)) =
      Prod.map (r • · : E → E) (fun τ : ℝ ↦ r ^ 2 * τ) := rfl
  rw [hprod, hf, ← Measure.map_prod_map _ _ (measurable_const_smul r) (measurable_const_mul _),
    hmap1, hmap2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hr.le _))]

private theorem integrableOn_comp_parabolicScale {r : ℝ} (hr : 0 < r) {g : E × ℝ → ℝ}
    {A : Set (E × ℝ)} (hg : IntegrableOn g ((parabolicScaleHomeomorph E hr) '' A) volume) :
    IntegrableOn (fun p : E × ℝ ↦ g (r • p.1, r ^ 2 * p.2)) A volume := by
  let Ψ := parabolicScaleHomeomorph E hr
  set c : ℝ≥0∞ := ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹ * (r ^ 2)⁻¹)
  have hpre : Ψ ⁻¹' (Ψ '' A) = A := Ψ.injective.preimage_image A
  have hmap_res : Measure.map Ψ (volume.restrict A) = c • (volume.restrict (Ψ '' A)) := by
    conv_lhs => rw [← hpre]
    rw [← Ψ.measurableEmbedding.restrict_map volume (Ψ '' A),
      show (⇑Ψ : E × ℝ → E × ℝ) = fun p ↦ (r • p.1, r ^ 2 * p.2) from rfl,
      measure_map_parabolicScale hr, Measure.restrict_smul]
  have hint_smul : Integrable g (c • (volume.restrict (Ψ '' A))) :=
    Integrable.smul_measure hg ENNReal.ofReal_ne_top
  rw [← hmap_res] at hint_smul
  exact Ψ.measurableEmbedding.integrable_map_iff.mp hint_smul

/-- Parabolic dilation invariance `(x, t) ↦ (r • x, r² * t)` of `MemSlowlyIncreasing s` for
`s > 0` and `r > 0`. -/
theorem MemSlowlyIncreasing.parabolicScale {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    {u : E × ℝ → ℝ} (hu : MemSlowlyIncreasing s u) :
    MemSlowlyIncreasing s (fun p ↦ u (r • p.1, r ^ 2 * p.2)) := by
  let Ψ := parabolicScaleHomeomorph E hr
  have hloc : LocallyIntegrable (fun p : E × ℝ ↦ u (r • p.1, r ^ 2 * p.2)) volume :=
    locallyIntegrable_iff.mpr fun K hK ↦
      integrableOn_comp_parabolicScale hr
        (locallyIntegrable_iff.mp hu.locallyIntegrable _ (hK.image Ψ.continuous))
  refine ⟨hloc, fun t ↦ ?_⟩
  set T : ℝ := r ^ 2 * t
  set α : ℝ := (Module.finrank ℝ E : ℝ) / 2 + 1 + s
  have hα : 0 < α := by positivity
  have himg : Ψ '' (Set.univ ×ˢ Set.Iio t) = Set.univ ×ˢ Set.Iio T := by
    ext q
    simp only [mem_image, mem_prod, mem_univ, true_and, mem_Iio, T]
    exact ⟨fun ⟨p, hp, hpq⟩ ↦ hpq ▸ mul_lt_mul_of_pos_left hp (sq_pos_of_pos hr),
      fun hq ↦ ⟨Ψ.symm q, (inv_mul_lt_iff₀ (sq_pos_of_pos hr)).mpr hq, Ψ.apply_symm_apply q⟩⟩
  have hmS : MeasurableSet (Set.univ ×ˢ Set.Iio t : Set (E × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Iio
  have h1 : IntegrableOn
      (fun p : E × ℝ ↦
        |u (r • p.1, r ^ 2 * p.2)| *
          Real.exp (-‖r • p.1‖ ^ 2 / (4 * (T - r ^ 2 * p.2))) /
            (1 + (T - r ^ 2 * p.2) ^ α))
      (Set.univ ×ˢ Set.Iio t) volume :=
    integrableOn_comp_parabolicScale
      (g := fun q : E × ℝ ↦
        |u q| * Real.exp (-‖q.1‖ ^ 2 / (4 * (T - q.2))) / (1 + (T - q.2) ^ α))
      hr (himg.symm ▸ hu.integrableOn T)
  refine (h1.const_mul (max 1 (r ^ (2 * α)))).mono'
    (aestronglyMeasurable_slowWeight hloc.aestronglyMeasurable t)
    ((ae_restrict_iff' hmS).mpr (Filter.Eventually.of_forall fun p hp ↦ ?_))
  set δ := t - p.2
  have hδ : 0 < δ := sub_pos.mpr hp.2
  rw [Real.norm_of_nonneg (slowWeight_nonneg (fun q ↦ u (r • q.1, r ^ 2 * q.2)) hp)]
  have hexp_eq : -‖r • p.1‖ ^ 2 / (4 * (T - r ^ 2 * p.2)) = -‖p.1‖ ^ 2 / (4 * δ) := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
    have hr2 : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
    simp only [T, δ]; field_simp [hr2]
  have hT_sub : T - r ^ 2 * p.2 = r ^ 2 * δ := by simp only [T, δ]; ring
  have hden_le : 1 + (r ^ 2 * δ) ^ α ≤ max 1 (r ^ (2 * α)) * (1 + δ ^ α) := by
    rw [Real.mul_rpow (sq_nonneg r) hδ.le, show (r ^ 2) ^ α = r ^ (2 * α) by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; norm_num]
    nlinarith [le_max_left 1 (r ^ (2 * α)), le_max_right 1 (r ^ (2 * α)),
      Real.rpow_nonneg hδ.le α]
  rw [hexp_eq, hT_sub, mul_div_assoc']
  refine (div_le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hδ.le α))
    (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg (by positivity) α))).mpr ?_
  have hnum_nn : 0 ≤ |u (r • p.1, r ^ 2 * p.2)| * Real.exp (-‖p.1‖ ^ 2 / (4 * δ)) :=
    mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
  nlinarith

private theorem integrableOn_exterior_cylinder_zero {s : ℝ} (hs : 0 < s) {u : E × ℝ → ℝ}
    (hu : MemSlowlyIncreasing s u) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun q : E × ℝ ↦ u q * masterKernel s (-q.2) (-q.1))
      ((Set.univ ×ˢ Set.Iio (0 : ℝ)) \ (Metric.ball (0 : E) r ×ˢ Set.Icc (-r ^ 2) 0)) volume := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) / 2 + 1 + s
  have hα : 0 ≤ α := by positivity
  set S₀ : Set (E × ℝ) := Set.univ ×ˢ Set.Iio (0 : ℝ)
  set S₁ : Set (E × ℝ) := Set.univ ×ˢ Set.Iic (-r ^ 2)
  set S₂ : Set (E × ℝ) :=
    (Metric.closedBall (0 : E) (2 * r) \ Metric.ball (0 : E) r) ×ˢ Set.Ioo (-r ^ 2) 0
  set S₃ : Set (E × ℝ) := (Metric.closedBall (0 : E) (2 * r))ᶜ ×ˢ Set.Ioo (-r ^ 2) 0
  have hm₀ : MeasurableSet S₀ := MeasurableSet.univ.prod measurableSet_Iio
  have hm₁ : MeasurableSet S₁ := MeasurableSet.univ.prod measurableSet_Iic
  have hm₂ : MeasurableSet S₂ :=
    (measurableSet_closedBall.diff measurableSet_ball).prod measurableSet_Ioo
  have hm₃ : MeasurableSet S₃ := measurableSet_closedBall.compl.prod measurableSet_Ioo
  have hmeas₀ : AEStronglyMeasurable
      (fun q : E × ℝ ↦ u q * masterKernel s (-q.2) (-q.1)) (volume.restrict S₀) := by
    have hcont : ContinuousOn (fun q : E × ℝ ↦ masterKernel s (-q.2) (-q.1)) S₀ := by
      refine ContinuousOn.div ?_ ?_ ?_
      · refine Real.continuous_exp.comp_continuousOn (ContinuousOn.div ?_ ?_ ?_)
        · exact (continuous_fst.neg.norm.pow 2).neg.continuousOn
        · exact (continuous_const.mul continuous_snd.neg).continuousOn
        · intro q hq; have : 0 < -q.2 := neg_pos.mpr hq.2; positivity
      · exact continuous_snd.neg.continuousOn.rpow_const
          fun q hq ↦ Or.inl (neg_pos.mpr hq.2).ne'
      · intro q hq; exact (Real.rpow_pos_of_pos (neg_pos.mpr hq.2) α).ne'
    exact hu.locallyIntegrable.aestronglyMeasurable.restrict.mul (hcont.aestronglyMeasurable hm₀)
  -- Region 1: q.2 ≤ -r^2
  have hS₁_sub : S₁ ⊆ S₀ := prod_mono Subset.rfl fun _ hτ ↦
    lt_of_le_of_lt hτ (neg_lt_zero.mpr (sq_pos_of_pos hr))
  have hint₁ : IntegrableOn (fun q : E × ℝ ↦ u q * masterKernel s (-q.2) (-q.1)) S₁ volume := by
    set C₁ : ℝ := r ^ (-2 * α) + 1
    refine (((hu.integrableOn 0).mono_set hS₁_sub).const_mul C₁).mono' (hmeas₀.mono_set hS₁_sub)
      ((ae_restrict_iff' hm₁).mpr (Filter.Eventually.of_forall fun q hq ↦ ?_))
    set δ := -q.2
    have hq2 : q.2 ≤ -r ^ 2 := hq.2
    have hr2_le : r ^ 2 ≤ δ := by simp only [δ]; linarith
    have hδ : 0 < δ := (sq_pos_of_pos hr).trans_le hr2_le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (masterKernel_pos hδ (-q.1)),
      masterKernel_neg, masterKernel_apply, zero_sub]
    have hr_pow : r ^ (2 * α) ≤ δ ^ α := by
      rw [show r ^ (2 * α) = (r ^ 2) ^ α by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; norm_num]
      exact Real.rpow_le_rpow (by positivity) hr2_le hα
    have h1_le : 1 ≤ r ^ (-2 * α) * δ ^ α := by
      calc (1 : ℝ) = r ^ (-2 * α) * r ^ (2 * α) := by
            rw [← Real.rpow_add hr, show -2 * α + 2 * α = 0 by ring, Real.rpow_zero]
        _ ≤ r ^ (-2 * α) * δ ^ α := mul_le_mul_of_nonneg_left hr_pow (Real.rpow_nonneg hr.le _)
    have hfrac : (δ ^ α)⁻¹ ≤ C₁ / (1 + δ ^ α) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hδ α) (by positivity)]
      simp only [C₁]; linarith
    calc
      |u q| * (Real.exp (-‖q.1‖ ^ 2 / (4 * δ)) / δ ^ α)
        = |u q| * Real.exp (-‖q.1‖ ^ 2 / (4 * δ)) * (δ ^ α)⁻¹ := by ring
      _ ≤ |u q| * Real.exp (-‖q.1‖ ^ 2 / (4 * δ)) * (C₁ / (1 + δ ^ α)) :=
          mul_le_mul_of_nonneg_left hfrac (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
      _ = C₁ * (|u q| * Real.exp (-‖q.1‖ ^ 2 / (4 * δ)) / (1 + δ ^ α)) := by ring
  -- Region 2: r ≤ ‖q.1‖ ≤ 2r and -r^2 < q.2 < 0
  have hS₂_sub : S₂ ⊆ S₀ := prod_mono (subset_univ _) Ioo_subset_Iio_self
  have hint₂ : IntegrableOn (fun q : E × ℝ ↦ u q * masterKernel s (-q.2) (-q.1)) S₂ volume := by
    set c₂ : ℝ := r ^ 2 / 4
    have hc₂ : 0 < c₂ := by positivity
    set C₂ : ℝ := c₂ ^ (-α) * (1 + (Nat.ceil α).factorial)
    have hK_compact : IsCompact (Metric.closedBall (0 : E) (2 * r) ×ˢ Set.Icc (-r ^ 2) 0) :=
      (isCompact_closedBall (0 : E) (2 * r)).prod isCompact_Icc
    have hS₂_K : S₂ ⊆ Metric.closedBall (0 : E) (2 * r) ×ˢ Set.Icc (-r ^ 2) 0 :=
      prod_mono sdiff_subset Ioo_subset_Icc_self
    have hloc_K := (locallyIntegrable_iff.mp hu.locallyIntegrable _ hK_compact).mono_set hS₂_K
    have hdom₂ : IntegrableOn (fun q : E × ℝ ↦ C₂ * |u q|) S₂ volume :=
      (Integrable.norm hloc_K).const_mul C₂
    refine hdom₂.mono' (hmeas₀.mono_set hS₂_sub)
      ((ae_restrict_iff' hm₂).mpr (Filter.Eventually.of_forall fun q hq ↦ ?_))
    set δ := -q.2
    have hδ : 0 < δ := neg_pos.mpr hq.2.2
    have hr_norm : r ≤ ‖q.1‖ := by
      have hnot : q.1 ∉ Metric.ball (0 : E) r := hq.1.2
      simpa [Metric.mem_ball, dist_zero_right] using hnot
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (masterKernel_pos hδ (-q.1)),
      masterKernel_neg, masterKernel_apply]
    have hexp_le : Real.exp (-‖q.1‖ ^ 2 / (4 * δ)) ≤ Real.exp (-c₂ / δ) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : r ^ 2 ≤ ‖q.1‖ ^ 2 := pow_le_pow_left₀ hr.le hr_norm 2
      have : -‖q.1‖ ^ 2 / (4 * δ) ≤ -r ^ 2 / (4 * δ) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right hsq (by positivity)
      exact this.trans_eq (by simp only [c₂]; ring)
    have hkern_le : Real.exp (-‖q.1‖ ^ 2 / (4 * δ)) / δ ^ α ≤ C₂ :=
      (div_le_div_of_nonneg_right hexp_le (Real.rpow_nonneg hδ.le α)).trans
        (exp_neg_div_div_rpow_le hc₂ hα hδ)
    exact (mul_le_mul_of_nonneg_left hkern_le (abs_nonneg _)).trans_eq (mul_comm _ _)
  -- Region 3: ‖q.1‖ > 2r and -r^2 < q.2 < 0
  have hS₃_sub : S₃ ⊆ S₀ := prod_mono (subset_univ _) Ioo_subset_Iio_self
  have hint₃ : IntegrableOn (fun q : E × ℝ ↦ u q * masterKernel s (-q.2) (-q.1)) S₃ volume := by
    set c₃ : ℝ := r ^ 2 / 2
    have hc₃ : 0 < c₃ := by positivity
    set T₃ : ℝ := 2 * r ^ 2
    set C₃ : ℝ := c₃ ^ (-α) * (1 + (Nat.ceil α).factorial) * (1 + (3 * r ^ 2) ^ α)
    have hS₃_T₃ : S₃ ⊆ Set.univ ×ˢ Set.Iio T₃ :=
      prod_mono (subset_univ _) fun _ hτ ↦ hτ.2.trans (by positivity)
    refine (((hu.integrableOn T₃).mono_set hS₃_T₃).const_mul C₃).mono' (hmeas₀.mono_set hS₃_sub)
      ((ae_restrict_iff' hm₃).mpr (Filter.Eventually.of_forall fun q hq ↦ ?_))
    set δ := -q.2
    have hq_gt : -r ^ 2 < q.2 := hq.2.1
    have hq_lt : q.2 < 0 := hq.2.2
    have hδ : 0 < δ := neg_pos.mpr hq_lt
    have h2r_norm : 2 * r < ‖q.1‖ := by
      have hnot : q.1 ∉ Metric.closedBall (0 : E) (2 * r) := hq.1
      simpa [Metric.mem_closedBall, dist_zero_right] using hnot
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (masterKernel_pos hδ (-q.1)),
      masterKernel_neg, masterKernel_apply]
    have hexp1 : -‖q.1‖ ^ 2 / (8 * δ) ≤ -c₃ / δ := by
      have hsq : (2 * r) ^ 2 ≤ ‖q.1‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2r_norm.le 2
      have : -‖q.1‖ ^ 2 / (8 * δ) ≤ -(2 * r) ^ 2 / (8 * δ) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right hsq (by positivity)
      exact this.trans_eq (by simp only [c₃]; ring)
    have hexp2 : -‖q.1‖ ^ 2 / (8 * δ) ≤ -‖q.1‖ ^ 2 / (4 * (T₃ - q.2)) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
      simp only [T₃, δ]; linarith
    have hexp_prod : Real.exp (-‖q.1‖ ^ 2 / (4 * δ)) ≤
        Real.exp (-c₃ / δ) * Real.exp (-‖q.1‖ ^ 2 / (4 * (T₃ - q.2))) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have : -‖q.1‖ ^ 2 / (4 * δ) = -‖q.1‖ ^ 2 / (8 * δ) + -‖q.1‖ ^ 2 / (8 * δ) := by ring
      linarith
    have hkern1 := exp_neg_div_div_rpow_le hc₃ hα hδ
    have hT₃_pos : 0 < T₃ - q.2 := by simp only [T₃]; linarith [sq_pos_of_pos hr]
    have hT₃_le : T₃ - q.2 ≤ 3 * r ^ 2 := by simp only [T₃]; linarith
    have hone_le : 1 ≤ (1 + (3 * r ^ 2) ^ α) / (1 + (T₃ - q.2) ^ α) :=
      (one_le_div (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hT₃_pos.le α))).mpr
        (add_le_add_right (Real.rpow_le_rpow hT₃_pos.le hT₃_le hα) 1)
    calc
      |u q| * (Real.exp (-‖q.1‖ ^ 2 / (4 * δ)) / δ ^ α)
        ≤ |u q| * ((Real.exp (-c₃ / δ) / δ ^ α) *
            Real.exp (-‖q.1‖ ^ 2 / (4 * (T₃ - q.2)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hexp_prod (Real.rpow_nonneg hδ.le α)
      _ ≤ |u q| * ((c₃ ^ (-α) * (1 + (Nat.ceil α).factorial)) *
            Real.exp (-‖q.1‖ ^ 2 / (4 * (T₃ - q.2))) *
            ((1 + (3 * r ^ 2) ^ α) / (1 + (T₃ - q.2) ^ α))) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc
            (Real.exp (-c₃ / δ) / δ ^ α) * Real.exp (-‖q.1‖ ^ 2 / (4 * (T₃ - q.2)))
              ≤ (c₃ ^ (-α) * (1 + (Nat.ceil α).factorial)) *
                  Real.exp (-‖q.1‖ ^ 2 / (4 * (T₃ - q.2))) * 1 := by
                rw [mul_one]; exact mul_le_mul_of_nonneg_right hkern1 (Real.exp_nonneg _)
            _ ≤ (c₃ ^ (-α) * (1 + (Nat.ceil α).factorial)) *
                  Real.exp (-‖q.1‖ ^ 2 / (4 * (T₃ - q.2))) *
                  ((1 + (3 * r ^ 2) ^ α) / (1 + (T₃ - q.2) ^ α)) :=
                mul_le_mul_of_nonneg_left hone_le (by positivity)
      _ = C₃ * (|u q| * Real.exp (-‖q.1‖ ^ 2 / (4 * (T₃ - q.2))) / (1 + (T₃ - q.2) ^ α)) := by
          simp only [C₃]; ring
  refine ((hint₁.union hint₂).union hint₃).mono_set fun q hq ↦ ?_
  rcases le_or_gt q.2 (-r ^ 2) with hτ_le | hτ_gt
  · exact Or.inl (Or.inl ⟨trivial, hτ_le⟩)
  · have hτ_Ioo : q.2 ∈ Set.Ioo (-r ^ 2) 0 := ⟨hτ_gt, hq.1.2⟩
    have hnot_ball : q.1 ∉ Metric.ball (0 : E) r := fun hb ↦ hq.2 ⟨hb, ⟨hτ_gt.le, hq.1.2.le⟩⟩
    by_cases hcb : q.1 ∈ Metric.closedBall (0 : E) (2 * r)
    · exact Or.inl (Or.inr ⟨⟨hcb, hnot_ball⟩, hτ_Ioo⟩)
    · exact Or.inr ⟨hcb, hτ_Ioo⟩

/-- **Exterior parabolic cylinder integrability**: for `s > 0`, `u ∈ MemSlowlyIncreasing s`, any
base point `p = (x, t) ∈ E × ℝ`, and any radius `r > 0`, the product
`q ↦ u q * masterKernel s (t - q.2) (x - q.1)` is Lebesgue integrable on the complement in
`E × (-∞, t)` of the backward parabolic cylinder `B_r(x) × [t - r², t]`. -/
theorem MemSlowlyIncreasing.integrableOn_exterior_cylinder {s : ℝ} (hs : 0 < s) {u : E × ℝ → ℝ}
    (hu : MemSlowlyIncreasing s u) (p : E × ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun q : E × ℝ ↦ u q * masterKernel s (p.2 - q.2) (p.1 - q.1))
      ((Set.univ ×ˢ Set.Iio p.2) \ (Metric.ball p.1 r ×ˢ Set.Icc (p.2 - r ^ 2) p.2)) volume := by
  have hv : MemSlowlyIncreasing s (fun q : E × ℝ ↦ u (q.1 + p.1, q.2 + p.2)) :=
    hu.comp_add_right hs p.1 p.2
  have h0 := integrableOn_exterior_cylinder_zero hs hv hr
  let Φ : E × ℝ ≃ₜ E × ℝ := (Homeomorph.subRight p.1).prodCongr (Homeomorph.subRight p.2)
  have hmp : MeasurePreserving Φ volume volume :=
    (measurePreserving_sub_right volume p.1).prod (measurePreserving_sub_right volume p.2)
  have hemb : MeasurableEmbedding Φ := Φ.measurableEmbedding
  set A₀ : Set (E × ℝ) :=
    (Set.univ ×ˢ Set.Iio (0 : ℝ)) \ (Metric.ball (0 : E) r ×ˢ Set.Icc (-r ^ 2) 0)
  set A_p : Set (E × ℝ) :=
    (Set.univ ×ˢ Set.Iio p.2) \ (Metric.ball p.1 r ×ˢ Set.Icc (p.2 - r ^ 2) p.2)
  have hpre : Φ ⁻¹' A₀ = A_p := by
    ext q
    change (q.1 - p.1, q.2 - p.2) ∈ A₀ ↔ q ∈ A_p
    simp only [A₀, A_p, Set.mem_sdiff, mem_prod, mem_univ, true_and, mem_Iio, Metric.mem_ball,
      mem_Icc, sub_lt_zero, dist_eq_norm, sub_zero]
    refine and_congr_right fun _ ↦ not_congr (and_congr_right fun _ ↦ ?_)
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hcomp := (hmp.integrableOn_comp_preimage hemb).mpr h0
  rw [hpre] at hcomp
  refine hcomp.congr_fun (fun q _ ↦ ?_)
    ((MeasurableSet.univ.prod measurableSet_Iio).diff (measurableSet_ball.prod measurableSet_Icc))
  change u (q.1 - p.1 + p.1, q.2 - p.2 + p.2) * masterKernel s (-(q.2 - p.2)) (-(q.1 - p.1)) =
    u q * masterKernel s (p.2 - q.2) (p.1 - q.1)
  rw [sub_add_cancel, sub_add_cancel, neg_sub, neg_sub, Prod.mk.eta]

/-- Past-slab integrability on `E × (-∞, p.2 - r²]` (`s > 0`, `r > 0`) for
`u ∈ MemSlowlyIncreasing s`. -/
theorem MemSlowlyIncreasing.integrableOn_Iic_sub_sq {s : ℝ} (hs : 0 < s) {u : E × ℝ → ℝ}
    (hu : MemSlowlyIncreasing s u) (p : E × ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun q : E × ℝ ↦ u q * masterKernel s (p.2 - q.2) (p.1 - q.1))
      (Set.univ ×ˢ Set.Iic (p.2 - r ^ 2)) volume := by
  refine (hu.integrableOn_exterior_cylinder hs p (r := r / 2) (half_pos hr)).mono_set
    fun q hq ↦ ?_
  have hq2 : q.2 ≤ p.2 - r ^ 2 := hq.2
  have hr_sq : 0 < r ^ 2 := sq_pos_of_pos hr
  have hr2 : (r / 2) ^ 2 < r ^ 2 := by nlinarith
  refine ⟨⟨trivial, mem_Iio.mpr (by linarith)⟩, fun hcyl ↦ ?_⟩
  have hc1 : p.2 - (r / 2) ^ 2 ≤ q.2 := hcyl.2.1
  linarith

/-- Strict past-slab integrability on `E × (-∞, p.2 - r²)` (`s > 0`, `r > 0`) for
`u ∈ MemSlowlyIncreasing s`. -/
theorem MemSlowlyIncreasing.integrableOn_Iio_sub_sq {s : ℝ} (hs : 0 < s) {u : E × ℝ → ℝ}
    (hu : MemSlowlyIncreasing s u) (p : E × ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun q : E × ℝ ↦ u q * masterKernel s (p.2 - q.2) (p.1 - q.1))
      (Set.univ ×ˢ Set.Iio (p.2 - r ^ 2)) volume :=
  (hu.integrableOn_Iic_sub_sq hs p hr).mono_set (prod_mono Subset.rfl Iio_subset_Iic_self)

end SlowlyIncreasing

section MasterOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise singular integral representation of the fractional heat (master) operator
`(∂_t - Δ)^s u(x, t) = c_{n, s} ∫_{-∞}^t ∫_E (u(x, t) - u(y, τ)) K_s(t - τ, x - y) dy dτ`. -/
def masterOperator (s : ℝ) (u : E × ℝ → ℝ) (p : E × ℝ) : ℝ :=
  masterConst (Module.finrank ℝ E) s *
    ∫ τ in Set.Iio p.2, ∫ y : E, (u p - u (y, τ)) * masterKernel s (p.2 - τ) (p.1 - y)

theorem masterOperator_def :
    masterOperator (E := E) = fun s u p ↦ masterConst (Module.finrank ℝ E) s *
      ∫ τ in Set.Iio p.2, ∫ y : E, (u p - u (y, τ)) * masterKernel s (p.2 - τ) (p.1 - y) := by rfl

theorem masterOperator_apply (s : ℝ) (u : E × ℝ → ℝ) (p : E × ℝ) :
    masterOperator s u p = masterConst (Module.finrank ℝ E) s *
      ∫ τ in Set.Iio p.2, ∫ y : E, (u p - u (y, τ)) * masterKernel s (p.2 - τ) (p.1 - y) := by rfl

/-- Explicit Gaussian-quotient syntactic form of `masterOperator s u p`. -/
theorem masterOperator_eq_div_exp (s : ℝ) (u : E × ℝ → ℝ) (p : E × ℝ) :
    masterOperator s u p = masterConst (Module.finrank ℝ E) s *
      ∫ τ in Set.Iio p.2, ∫ y : E,
        (u p - u (y, τ)) / (p.2 - τ) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1 + s) *
          Real.exp (-‖p.1 - y‖ ^ 2 / (4 * (p.2 - τ))) := by
  rw [masterOperator_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Iio fun τ _ ↦
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [masterKernel_apply]; ring

@[simp]
theorem masterOperator_zero (s : ℝ) (p : E × ℝ) :
    masterOperator s (0 : E × ℝ → ℝ) p = 0 := by simp [masterOperator_apply]

@[simp]
theorem masterOperator_const (s c : ℝ) (p : E × ℝ) :
    masterOperator s (fun _ : E × ℝ ↦ c) p = 0 := by simp [masterOperator_apply]

/-- Unconditional space-time translation equivariance of `masterOperator s`. -/
theorem masterOperator_comp_add_right (s : ℝ) (x₀ : E) (t₀ : ℝ) (u : E × ℝ → ℝ) (p : E × ℝ) :
    masterOperator s (fun q ↦ u (q.1 + x₀, q.2 + t₀)) p =
      masterOperator s u (p.1 + x₀, p.2 + t₀) := by
  rw [masterOperator_apply, masterOperator_apply]
  congr 1
  set H : ℝ → ℝ := fun τ' ↦ ∫ y' : E,
    (u (p.1 + x₀, p.2 + t₀) - u (y', τ')) * masterKernel s (p.2 + t₀ - τ') (p.1 + x₀ - y')
  have hinner : ∀ τ : ℝ,
      (∫ y : E, (u (p.1 + x₀, p.2 + t₀) - u (y + x₀, τ + t₀)) *
        masterKernel s (p.2 - τ) (p.1 - y)) = H (τ + t₀) := fun τ ↦ by
    have hpt : ∀ y : E,
        (u (p.1 + x₀, p.2 + t₀) - u (y + x₀, τ + t₀)) * masterKernel s (p.2 - τ) (p.1 - y) =
        (u (p.1 + x₀, p.2 + t₀) - u (y + x₀, τ + t₀)) *
          masterKernel s (p.2 + t₀ - (τ + t₀)) (p.1 + x₀ - (y + x₀)) := fun y ↦ by
      rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
    simp_rw [hpt]
    exact integral_add_right_eq_self
      (fun y' : E ↦ (u (p.1 + x₀, p.2 + t₀) - u (y', τ + t₀)) *
        masterKernel s (p.2 + t₀ - (τ + t₀)) (p.1 + x₀ - y')) x₀
  simp_rw [hinner]
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Iio]
  have hind : (fun τ : ℝ ↦ (Set.Iio p.2).indicator (fun τ ↦ H (τ + t₀)) τ) =
      fun τ : ℝ ↦ (Set.Iio (p.2 + t₀)).indicator H (τ + t₀) := by
    ext τ
    by_cases hτ : τ < p.2
    · simp [Set.indicator_of_mem, hτ, show τ + t₀ < p.2 + t₀ by linarith]
    · simp [Set.indicator_of_notMem, hτ, show ¬ (τ + t₀ < p.2 + t₀) from fun h ↦ hτ (by linarith)]
  rw [hind]
  exact integral_add_right_eq_self (fun τ' : ℝ ↦ (Set.Iio (p.2 + t₀)).indicator H τ') t₀

/-- Unconditional spatial linear-isometry equivariance of `masterOperator s`. -/
theorem masterOperator_comp_linearIsometryEquiv_fst (s : ℝ) (Q : E ≃ₗᵢ[ℝ] E) (u : E × ℝ → ℝ)
    (p : E × ℝ) :
    masterOperator s (fun q ↦ u (Q q.1, q.2)) p = masterOperator s u (Q p.1, p.2) := by
  rw [masterOperator_apply, masterOperator_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Iio fun τ _ ↦ ?_
  have hpt : ∀ y : E,
      (u (Q p.1, p.2) - u (Q y, τ)) * masterKernel s (p.2 - τ) (p.1 - y) =
      (u (Q p.1, p.2) - u (Q y, τ)) * masterKernel s (p.2 - τ) (Q p.1 - Q y) := fun y ↦ by
    rw [← map_sub Q, masterKernel_comp_lie]
  simp_rw [hpt]
  exact Q.measurePreserving.integral_comp Q.toHomeomorph.measurableEmbedding
    (fun z : E ↦ (u (Q p.1, p.2) - u (z, τ)) * masterKernel s (p.2 - τ) (Q p.1 - z))

/-- Unconditional parabolic scaling covariance of order `2s` for `masterOperator s` (`r > 0`):
`masterOperator s (fun q ↦ u (r • q.1, r² * q.2)) p`
`= r^{2s} * masterOperator s u (r • p.1, r² * p.2)`. -/
theorem masterOperator_parabolicScale (s : ℝ) {r : ℝ} (hr : 0 < r) (u : E × ℝ → ℝ)
    (p : E × ℝ) :
    masterOperator s (fun q ↦ u (r • q.1, r ^ 2 * q.2)) p =
      r ^ (2 * s) * masterOperator s u (r • p.1, r ^ 2 * p.2) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set α : ℝ := n / 2 + 1 + s
  rw [masterOperator_apply, masterOperator_apply]
  set H : ℝ → ℝ := fun τ' ↦ ∫ y' : E,
    (u (r • p.1, r ^ 2 * p.2) - u (y', τ')) * masterKernel s (r ^ 2 * p.2 - τ') (r • p.1 - y')
  have hinner : ∀ τ ∈ Set.Iio p.2,
      (∫ y : E, (u (r • p.1, r ^ 2 * p.2) - u (r • y, r ^ 2 * τ)) *
        masterKernel s (p.2 - τ) (p.1 - y)) = r ^ (2 + 2 * s) * H (r ^ 2 * τ) := by
    intro τ hτ
    have hδ : 0 < p.2 - τ := sub_pos.mpr hτ
    have hkern : ∀ y : E, masterKernel s (p.2 - τ) (p.1 - y) =
        r ^ (n + 2 + 2 * s) * masterKernel s (r ^ 2 * p.2 - r ^ 2 * τ) (r • p.1 - r • y) := by
      intro y
      rw [masterKernel_apply, masterKernel_apply]
      change Real.exp (-‖p.1 - y‖ ^ 2 / (4 * (p.2 - τ))) / (p.2 - τ) ^ α =
        r ^ (n + 2 + 2 * s) *
          (Real.exp (-‖r • p.1 - r • y‖ ^ 2 / (4 * (r ^ 2 * p.2 - r ^ 2 * τ))) /
            (r ^ 2 * p.2 - r ^ 2 * τ) ^ α)
      have hexp : -‖r • p.1 - r • y‖ ^ 2 / (4 * (r ^ 2 * p.2 - r ^ 2 * τ)) =
          -‖p.1 - y‖ ^ 2 / (4 * (p.2 - τ)) := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
        have hr2 : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
        field_simp [hr2]
      have hden : (r ^ 2 * p.2 - r ^ 2 * τ) ^ α = r ^ (n + 2 + 2 * s) * (p.2 - τ) ^ α := by
        rw [← mul_sub, Real.mul_rpow (sq_nonneg r) hδ.le,
          show (r ^ 2) ^ α = r ^ (n + 2 + 2 * s) by
            rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; congr 1; simp only [α]; ring]
      rw [hexp, hden]
      have hr_pow : r ^ (n + 2 + 2 * s) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      field_simp [hr_pow]
    have hpt : ∀ y : E,
        (u (r • p.1, r ^ 2 * p.2) - u (r • y, r ^ 2 * τ)) * masterKernel s (p.2 - τ) (p.1 - y) =
        r ^ (n + 2 + 2 * s) * ((u (r • p.1, r ^ 2 * p.2) - u (r • y, r ^ 2 * τ)) *
          masterKernel s (r ^ 2 * p.2 - r ^ 2 * τ) (r • p.1 - r • y)) := fun y ↦ by
      rw [hkern y]; ring
    simp_rw [hpt]
    rw [integral_const_mul,
      Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
        (fun y' : E ↦ (u (r • p.1, r ^ 2 * p.2) - u (y', r ^ 2 * τ)) *
          masterKernel s (r ^ 2 * p.2 - r ^ 2 * τ) (r • p.1 - y')) r (hR := hr.le),
      smul_eq_mul, ← mul_assoc]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
    congr 1; simp only [n]; ring
  rw [setIntegral_congr_fun measurableSet_Iio hinner, integral_const_mul]
  have htime : (∫ τ in Set.Iio p.2, H (r ^ 2 * τ)) =
      (r ^ 2)⁻¹ * ∫ τ' in Set.Iio (r ^ 2 * p.2), H τ' := by
    have hsmul := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure ℝ))
      H (Set.Iio p.2) (sq_pos_of_pos hr)
    have himg : (r ^ 2 : ℝ) • Set.Iio p.2 = Set.Iio (r ^ 2 * p.2) := by
      ext τ'; simp only [mem_smul_set, smul_eq_mul, mem_Iio]
      exact ⟨fun ⟨τ, hτ, h⟩ ↦ h ▸ mul_lt_mul_of_pos_left hτ (sq_pos_of_pos hr),
        fun hτ' ↦ ⟨(r ^ 2)⁻¹ * τ', (inv_mul_lt_iff₀ (sq_pos_of_pos hr)).mpr hτ',
          mul_inv_cancel_left₀ (sq_pos_of_pos hr).ne' τ'⟩⟩
    rw [himg] at hsmul
    simpa [Module.finrank_self, pow_one, smul_eq_mul] using hsmul
  rw [htime]
  have hr_cancel : r ^ (2 + 2 * s) * (r ^ 2)⁻¹ = r ^ (2 * s) := by
    rw [show (r ^ 2)⁻¹ = r ^ (-2 : ℝ) by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_neg hr.le]; norm_num, ← Real.rpow_add hr]
    congr 1; ring
  calc
    masterConst (Module.finrank ℝ E) s *
        (r ^ (2 + 2 * s) * ((r ^ 2)⁻¹ * ∫ τ' in Set.Iio (r ^ 2 * p.2), H τ'))
      = (r ^ (2 + 2 * s) * (r ^ 2)⁻¹) *
          (masterConst (Module.finrank ℝ E) s * ∫ τ' in Set.Iio (r ^ 2 * p.2), H τ') := by ring
    _ = r ^ (2 * s) *
          (masterConst (Module.finrank ℝ E) s * ∫ τ' in Set.Iio (r ^ 2 * p.2), H τ') := by
          rw [hr_cancel]

end MasterOperator

end FractionalHeat
