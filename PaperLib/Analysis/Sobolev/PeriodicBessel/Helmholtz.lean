module

public import PaperLib.Analysis.Sobolev.PeriodicBessel.BesselSpace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Helmholtz Operator, Bessel Potential Isometries, and Green Kernel on the Circle

For period `T : ℝ` (`0 < T`) and nonzero length scale `a : ℝ`, this module develops the
Bessel potential linear isometries `besselPotential T r s : H^s ≃ₗᵢ[ℝ] H^(s-r)`, the periodic
Helmholtz differential operator `1 - a² ∂ₓ²` (`helmholtzOp T a s : H^(s+2) →L[ℝ] H^s`) and its
continuous linear inverse `helmholtzInv T a s ha : H^s ≃L[ℝ] H^(s+2)`, together with the
periodic Helmholtz Green kernel `helmholtzGreenKernel T a`, its $L^1$ and $L^2$ norms, its
Fourier series, the exact integral convolution representation for $(1 - a^2 \partial_x^2)^{-1}$,
positivity preservation, and explicit $L^\infty$-by-$L^1$ and $L^\infty$-by-$L^2$ bounds.

## Main declarations

* `PeriodicBessel.besselPotential`: linear isometric equivalence
  `CircleBesselSobolev T s ≃ₗᵢ[ℝ] CircleBesselSobolev T (s - r)` multiplying mode `n` by
  `besselWeight T r n`, preserving inner products and commuting with inclusions and derivatives.
* `PeriodicBessel.helmholtzOp`, `PeriodicBessel.helmholtzInv`: the differential operator
  `1 - a² ∂ₓ² : H^(s+2) →L[ℝ] H^s` and its bounded inverse `H^s ≃L[ℝ] H^(s+2)`, their Fourier
  symbols (`coeff_helmholtzOp`, `coeff_helmholtzInv`), the identity `∂ₓ² Λ⁻² u = Λ⁻² u - u`
  (`iterDerivCLM_two_helmholtzInv_one`), the mixed identity `∂ₓ Λ⁻² ∂ₓ u = Λ⁻² u - u`
  (`derivCLM_helmholtzInv_one_derivCLM`), and the classical ODE identity `v - a² v'' = f`
  (`toPeriodicFun_helmholtzInv_sub_deriv`).
* `PeriodicBessel.helmholtzGreenKernel`: the `T`-periodic Green kernel
  `cosh((T * fract(x / T) - T / 2) / a) / (2 * a * sinh(T / (2 * a)))`, its exact `[0, T]`
  $L^1$ and $L^2$ integrals (including unit-period specialization `T = 1, a = 1`), and its exact
  Fourier coefficients (`fourierCoeff_helmholtzGreenKernel`).
* `PeriodicBessel.toPeriodicFun_helmholtzInv_Lp_eq_integral`,
  `PeriodicBessel.toPeriodicFun_helmholtzInv_eq_integral`: integral convolution representation
  of `(1 - a² ∂ₓ²)⁻¹ f`.
* `PeriodicBessel.toPeriodicFun_helmholtzInv_nonneg`,
  `PeriodicBessel.toPeriodicFun_helmholtzInv_pos`,
  `PeriodicBessel.abs_toPeriodicFun_helmholtzInv_le_l1`,
  `PeriodicBessel.abs_toPeriodicFun_helmholtzInv_le_l2`: positivity and explicit $L^\infty$
  bounds in terms of $L^1$ and $L^2$ norms.

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *Existence and uniqueness of periodic pseudospherical
  surfaces emanating from Cauchy problems*, arXiv:2309.06291 (2023) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section
open Filter MeasureTheory Topology
open scoped ContDiff InnerProductSpace Real
namespace PeriodicBessel

/-! ### 1. Bessel Potential Isometries -/

section BesselPotential

private lemma besselWeight_neg_mul_self (T s : ℝ) (n : ℤ) :
    besselWeight T (-s) n * besselWeight T s n = 1 := by
  rw [← besselWeight_add, neg_add_cancel, besselWeight_zero_left]

private lemma besselWeight_self_mul_neg (T s : ℝ) (n : ℤ) :
    besselWeight T s n * besselWeight T (-s) n = 1 := by
  rw [← besselWeight_add, add_neg_cancel, besselWeight_zero_left]

private lemma summable_besselPotential (T r s : ℝ) (u : CircleBesselSobolev T s) :
    Summable fun n : ℤ ↦
      (1 + besselFreq T n ^ 2) ^ (s - r) * ‖besselWeight T r n • u.coeff n‖ ^ 2 := by
  refine u.summable_bessel.congr fun n ↦ ?_
  rw [norm_smul, norm_besselWeight, mul_pow, besselWeight_sq,
    ← mul_assoc, ← Real.rpow_add (by positivity : 0 < 1 + besselFreq T n ^ 2),
    sub_add_cancel]

private def besselPotentialFun (T r s : ℝ) (u : CircleBesselSobolev T s) :
    CircleBesselSobolev T (s - r) where
  coeff n := besselWeight T r n • u.coeff n
  coeff_neg n := by
    simp [besselWeight_neg_freq, u.coeff_neg n, Complex.real_smul]
  summable_bessel := summable_besselPotential T r s u

private def besselPotentialInvFun (T r s : ℝ) (v : CircleBesselSobolev T (s - r)) :
    CircleBesselSobolev T s where
  coeff n := besselWeight T (-r) n • v.coeff n
  coeff_neg n := by
    simp [besselWeight_neg_freq, v.coeff_neg n, Complex.real_smul]
  summable_bessel := by
    refine v.summable_bessel.congr fun n ↦ ?_
    rw [norm_smul, norm_besselWeight, mul_pow, besselWeight_sq,
      ← mul_assoc, ← Real.rpow_add (by positivity : 0 < 1 + besselFreq T n ^ 2)]
    ring_nf

/-- The Bessel potential operator `Λʳ : H^s → H^(s-r)` multiplying Fourier mode `n` by
`besselWeight T r n`, realized as a real linear isometric equivalence. -/
def besselPotential (T r s : ℝ) :
    CircleBesselSobolev T s ≃ₗᵢ[ℝ] CircleBesselSobolev T (s - r) where
  toFun := besselPotentialFun T r s
  map_add' u v := by ext n; simp [besselPotentialFun, smul_add]
  map_smul' c u := by
    ext n; simp [besselPotentialFun, Complex.real_smul]; ring
  invFun := besselPotentialInvFun T r s
  left_inv u := by
    ext n
    change besselWeight T (-r) n • (besselWeight T r n • u.coeff n) = u.coeff n
    rw [smul_smul, besselWeight_neg_mul_self, one_smul]
  right_inv v := by
    ext n
    change besselWeight T r n • (besselWeight T (-r) n • v.coeff n) = v.coeff n
    rw [smul_smul, besselWeight_self_mul_neg, one_smul]
  norm_map' u := by
    dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    simp only [besselPotentialFun, norm_smul, norm_besselWeight, mul_pow, besselWeight_sq]
    rw [← mul_assoc, ← Real.rpow_add (by positivity : 0 < 1 + besselFreq T n ^ 2),
      sub_add_cancel]

/-- Fourier coefficient formula for `besselPotential T r s`. -/
@[simp] theorem coeff_besselPotential (T r s : ℝ) (u : CircleBesselSobolev T s) (n : ℤ) :
    (besselPotential T r s u).coeff n = besselWeight T r n • u.coeff n := by rfl

/-- Fourier coefficient formula for `(besselPotential T r s).symm`. -/
@[simp] theorem coeff_besselPotential_symm (T r s : ℝ) (v : CircleBesselSobolev T (s - r))
    (n : ℤ) : ((besselPotential T r s).symm v).coeff n = besselWeight T (-r) n • v.coeff n := by
  rfl

/-- Explicit description of `(besselPotential T r s).symm` via
`besselPotential T (-r) (s - r)`. -/
theorem besselPotential_symm_apply (T r s : ℝ) (v : CircleBesselSobolev T (s - r)) :
    (besselPotential T r s).symm v =
      inclusion (by linarith : s ≤ (s - r) - (-r)) (besselPotential T (-r) (s - r) v) := by
  ext n; simp

/-- At order `r = 0`, `besselPotential T 0 s` acts as the identity up to `s - 0 = s`. -/
theorem besselPotential_zero (T s : ℝ) (u : CircleBesselSobolev T s) :
    inclusion (by linarith : s ≤ s - 0) (besselPotential T 0 s u) = u := by
  ext n; simp

/-- Group law `Λ^{r₂} ∘ Λ^{r₁} = Λ^{r₁ + r₂}` for `besselPotential`. -/
theorem besselPotential_besselPotential (T r₁ r₂ s : ℝ) (u : CircleBesselSobolev T s) :
    besselPotential T r₂ (s - r₁) (besselPotential T r₁ s u) =
      inclusion (by linarith : (s - r₁) - r₂ ≤ s - (r₁ + r₂))
        (besselPotential T (r₁ + r₂) s u) := by
  ext n
  simp only [coeff_besselPotential, coeff_inclusion, smul_smul, ← besselWeight_add]
  ring_nf

/-- Operator-composition form of the group law `Λ^{r₂} ∘ Λ^{r₁} = Λ^{r₁ + r₂}`. -/
theorem besselPotential_comp (T r₁ r₂ s : ℝ) :
    (besselPotential T r₂ (s - r₁)).toLinearIsometry.toContinuousLinearMap.comp
        (besselPotential T r₁ s).toLinearIsometry.toContinuousLinearMap =
      (inclusion (by linarith : (s - r₁) - r₂ ≤ s - (r₁ + r₂))).comp
        (besselPotential T (r₁ + r₂) s).toLinearIsometry.toContinuousLinearMap := by
  ext u n
  simpa using congrArg (fun w : CircleBesselSobolev T ((s - r₁) - r₂) ↦ w.coeff n)
    (besselPotential_besselPotential T r₁ r₂ s u)

/-- Commutativity of `besselPotential` with scale `inclusion`. -/
theorem besselPotential_inclusion (T r : ℝ) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂)
    (u : CircleBesselSobolev T s₂) :
    besselPotential T r s₁ (inclusion h u) =
      inclusion (by linarith : s₁ - r ≤ s₂ - r) (besselPotential T r s₂ u) := by
  ext n; simp

/-- Commutativity of `besselPotential` with first-order differentiation `derivCLM`. -/
theorem besselPotential_derivCLM (T : ℝ) [Fact (0 < T)] (r : ℝ) {s t : ℝ} (h : s + 1 ≤ t)
    (u : CircleBesselSobolev T t) :
    besselPotential T r s (derivCLM T h u) =
      derivCLM T (by linarith : (s - r) + 1 ≤ t - r) (besselPotential T r t u) := by
  ext n; simp [Complex.real_smul]; ring

/-- Commutativity of `besselPotential` with `k`-th order differentiation `iterDerivCLM`. -/
theorem besselPotential_iterDerivCLM (T : ℝ) [Fact (0 < T)] (r : ℝ) (k : ℕ) {s t : ℝ}
    (h : s + (k : ℝ) ≤ t) (u : CircleBesselSobolev T t) :
    besselPotential T r s (iterDerivCLM T k h u) =
      iterDerivCLM T k (by linarith : (s - r) + (k : ℝ) ≤ t - r) (besselPotential T r t u) := by
  ext n; simp [Complex.real_smul]; ring

/-- `besselPotential T r s` preserves real inner products between `H^s` and `H^(s-r)`. -/
theorem inner_besselPotential_eq_inner (T r s : ℝ) (u v : CircleBesselSobolev T s) :
    ⟪besselPotential T r s u, besselPotential T r s v⟫_ℝ = ⟪u, v⟫_ℝ :=
  (besselPotential T r s).inner_map_map u v

end BesselPotential

/-! ### 2. Differential Helmholtz Operator and Inverse `(1 - a² ∂ₓ²)⁻¹` -/

section HelmholtzOperator

private lemma one_add_freq_sq_pos (T : ℝ) (n : ℤ) : 0 < 1 + besselFreq T n ^ 2 :=
  zero_lt_one.trans_le (le_add_of_nonneg_right (sq_nonneg _))

private lemma one_add_a_mul_freq_sq_pos (T a : ℝ) (n : ℤ) :
    0 < 1 + (a * besselFreq T n) ^ 2 :=
  zero_lt_one.trans_le (le_add_of_nonneg_right (sq_nonneg _))

private lemma norm_le_of_forall_weight_le {T₁ s₁ T₂ s₂ : ℝ} {u : CircleBesselSobolev T₁ s₁}
    {v : CircleBesselSobolev T₂ s₂} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n : ℤ, besselWeight T₂ s₂ n * ‖v.coeff n‖ ≤
      C * (besselWeight T₁ s₁ n * ‖u.coeff n‖)) : ‖v‖ ≤ C * ‖u‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow]; refine hasSum_le (fun n ↦ ?_) (hasSum_norm_sq v) ((hasSum_norm_sq u).mul_left _)
  have hp := pow_le_pow_left₀ (mul_nonneg (besselWeight_nonneg T₂ s₂ n) (norm_nonneg _)) (h n) 2
  simpa only [mul_pow, besselWeight_sq] using hp

/-- The periodic Helmholtz differential operator `1 - a² ∂ₓ² : H^(s+2) →L[ℝ] H^s`. -/
def helmholtzOp (T a s : ℝ) [Fact (0 < T)] :
    CircleBesselSobolev T (s + 2) →L[ℝ] CircleBesselSobolev T s :=
  inclusion (by linarith : s ≤ s + 2) -
    a ^ 2 • iterDerivCLM T 2 (by push_cast; linarith : s + (2 : ℕ) ≤ s + 2)

/-- Unfolding formula `helmholtzOp T a s u = inclusion u - a ^ 2 • iterDerivCLM T 2 u`. -/
theorem helmholtzOp_eq_sub_iterDerivCLM (T a s : ℝ) [Fact (0 < T)]
    (u : CircleBesselSobolev T (s + 2)) :
    helmholtzOp T a s u =
      inclusion (by linarith : s ≤ s + 2) u -
        a ^ 2 • iterDerivCLM T 2 (by push_cast; linarith : s + (2 : ℕ) ≤ s + 2) u := by rfl

/-- Fourier multiplier formula for `helmholtzOp T a s`: mode `n` is scaled by
`1 + (a * besselFreq T n) ^ 2`. -/
@[simp] theorem coeff_helmholtzOp (T a s : ℝ) [Fact (0 < T)]
    (u : CircleBesselSobolev T (s + 2)) (n : ℤ) :
    (helmholtzOp T a s u).coeff n = (1 + (a * besselFreq T n) ^ 2) • u.coeff n := by
  rw [helmholtzOp_eq_sub_iterDerivCLM, coeff_sub, coeff_inclusion, coeff_smul, coeff_iterDerivCLM]
  simp only [Complex.real_smul, besselFreq_def]
  push_cast
  have hsq : ((2 * π * Complex.I * (n : ℂ) / (T : ℂ)) ^ 2) =
      -((2 * π * (n : ℂ) / (T : ℂ)) ^ 2) := by
    calc (2 * π * Complex.I * (n : ℂ) / (T : ℂ)) ^ 2
        = Complex.I ^ 2 * (2 * π * (n : ℂ) / (T : ℂ)) ^ 2 := by ring
      _ = -((2 * π * (n : ℂ) / (T : ℂ)) ^ 2) := by rw [Complex.I_sq]; ring
  rw [hsq]; ring

private lemma one_add_sq_le_max_inv_mul (a x : ℝ) (ha : a ≠ 0) (hx : 0 ≤ x) :
    1 + x ≤ max 1 (a ^ 2)⁻¹ * (1 + a ^ 2 * x) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have h1 : 1 ≤ max 1 (a ^ 2)⁻¹ := le_max_left _ _
  have h2 : (a ^ 2)⁻¹ ≤ max 1 (a ^ 2)⁻¹ := le_max_right _ _
  calc 1 + x = 1 * 1 + (a ^ 2)⁻¹ * (a ^ 2 * x) := by field_simp [ha]
    _ ≤ max 1 (a ^ 2)⁻¹ * 1 + max 1 (a ^ 2)⁻¹ * (a ^ 2 * x) :=
        add_le_add (mul_le_mul_of_nonneg_right h1 zero_le_one)
          (mul_le_mul_of_nonneg_right h2 (mul_nonneg ha2.le hx))
    _ = max 1 (a ^ 2)⁻¹ * (1 + a ^ 2 * x) := by ring

private lemma besselWeight_add_two (T s : ℝ) (n : ℤ) :
    besselWeight T (s + 2) n = (1 + besselFreq T n ^ 2) * besselWeight T s n := by
  rw [add_comm s 2, besselWeight_add, besselWeight_def, div_self two_ne_zero, Real.rpow_one]

private lemma besselWeight_helmholtzInv_bound (T a s : ℝ) (ha : a ≠ 0) (c : ℤ → ℂ) (n : ℤ) :
    besselWeight T (s + 2) n * ‖(1 + (a * besselFreq T n) ^ 2)⁻¹ • c n‖ ≤
      max 1 (a ^ 2)⁻¹ * (besselWeight T s n * ‖c n‖) := by
  have hpos := one_add_a_mul_freq_sq_pos T a n
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), besselWeight_add_two]
  have hbound : (1 + besselFreq T n ^ 2) * (1 + (a * besselFreq T n) ^ 2)⁻¹ ≤
      max 1 (a ^ 2)⁻¹ := by
    rw [mul_inv_le_iff₀ hpos]
    simpa only [mul_pow, mul_comm (max 1 (a ^ 2)⁻¹)] using
      one_add_sq_le_max_inv_mul a (besselFreq T n ^ 2) ha (sq_nonneg _)
  calc (1 + besselFreq T n ^ 2) * besselWeight T s n *
        ((1 + (a * besselFreq T n) ^ 2)⁻¹ * ‖c n‖)
      = ((1 + besselFreq T n ^ 2) * (1 + (a * besselFreq T n) ^ 2)⁻¹) *
          (besselWeight T s n * ‖c n‖) := by ring
    _ ≤ max 1 (a ^ 2)⁻¹ * (besselWeight T s n * ‖c n‖) :=
        mul_le_mul_of_nonneg_right hbound (mul_nonneg (besselWeight_nonneg T s n) (norm_nonneg _))

private def helmholtzInvCLM (T a s : ℝ) (ha : a ≠ 0) :
    CircleBesselSobolev T s →L[ℝ] CircleBesselSobolev T (s + 2) :=
  LinearMap.mkContinuous
    { toFun u :=
        ⟨fun n ↦ (1 + (a * besselFreq T n) ^ 2)⁻¹ • u.coeff n,
          fun n ↦ by simp [u.coeff_neg n, Complex.real_smul],
          Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
            have hp := pow_le_pow_left₀
              (mul_nonneg (besselWeight_nonneg T (s + 2) n) (norm_nonneg _))
              (besselWeight_helmholtzInv_bound T a s ha u.coeff n) 2
            simpa only [mul_pow, besselWeight_sq] using hp)
            (u.summable_bessel.mul_left _)⟩
      map_add' u v := by ext n; simp [smul_add]
      map_smul' c u := by ext n; simp [Complex.real_smul]; ring }
    (max 1 (a ^ 2)⁻¹) fun u ↦
      norm_le_of_forall_weight_le (le_max_of_le_left zero_le_one)
        (besselWeight_helmholtzInv_bound T a s ha u.coeff)

private lemma coeff_helmholtzInvCLM (T a s : ℝ) (ha : a ≠ 0)
    (u : CircleBesselSobolev T s) (n : ℤ) :
    (helmholtzInvCLM T a s ha u).coeff n = (1 + (a * besselFreq T n) ^ 2)⁻¹ • u.coeff n := rfl

/-- Bounded linear equivalence `(1 - a² ∂ₓ²)⁻¹ : H^s ≃L[ℝ] H^(s+2)` for `0 < T` and `a ≠ 0`. -/
def helmholtzInv (T a s : ℝ) [Fact (0 < T)] (ha : a ≠ 0) :
    CircleBesselSobolev T s ≃L[ℝ] CircleBesselSobolev T (s + 2) where
  toLinearMap := (helmholtzInvCLM T a s ha).toLinearMap
  invFun := helmholtzOp T a s
  left_inv u := by
    ext n
    change (helmholtzOp T a s (helmholtzInvCLM T a s ha u)).coeff n = u.coeff n
    rw [coeff_helmholtzOp, coeff_helmholtzInvCLM, smul_smul,
      mul_inv_cancel₀ (one_add_a_mul_freq_sq_pos T a n).ne', one_smul]
  right_inv v := by
    ext n
    change (helmholtzInvCLM T a s ha (helmholtzOp T a s v)).coeff n = v.coeff n
    rw [coeff_helmholtzInvCLM, coeff_helmholtzOp, smul_smul,
      inv_mul_cancel₀ (one_add_a_mul_freq_sq_pos T a n).ne', one_smul]
  continuous_toFun := (helmholtzInvCLM T a s ha).continuous
  continuous_invFun := (helmholtzOp T a s).continuous

/-- Fourier multiplier formula for `helmholtzInv T a s ha`: mode `n` is scaled by
`(1 + (a * besselFreq T n) ^ 2)⁻¹`. -/
@[simp] theorem coeff_helmholtzInv (T a s : ℝ) [Fact (0 < T)] (ha : a ≠ 0)
    (u : CircleBesselSobolev T s) (n : ℤ) :
    (helmholtzInv T a s ha u).coeff n = (1 + (a * besselFreq T n) ^ 2)⁻¹ • u.coeff n := by rfl

/-- Right-inverse identity `helmholtzOp T a s (helmholtzInv T a s ha u) = u`. -/
@[simp] theorem helmholtzOp_helmholtzInv (T a s : ℝ) [Fact (0 < T)] (ha : a ≠ 0)
    (u : CircleBesselSobolev T s) :
    helmholtzOp T a s (helmholtzInv T a s ha u) = u :=
  (helmholtzInv T a s ha).symm_apply_apply u

/-- Left-inverse identity `helmholtzInv T a s ha (helmholtzOp T a s u) = u`. -/
@[simp] theorem helmholtzInv_helmholtzOp (T a s : ℝ) [Fact (0 < T)] (ha : a ≠ 0)
    (u : CircleBesselSobolev T (s + 2)) :
    helmholtzInv T a s ha (helmholtzOp T a s u) = u :=
  (helmholtzInv T a s ha).apply_symm_apply u

/-- The inverse of `helmholtzInv T a s ha` is `helmholtzOp T a s`. -/
theorem helmholtzInv_symm_apply (T a s : ℝ) [Fact (0 < T)] (ha : a ≠ 0)
    (u : CircleBesselSobolev T (s + 2)) :
    (helmholtzInv T a s ha).symm u = helmholtzOp T a s u := by rfl

/-- Operator norm bound `‖helmholtzInv T a s ha u‖ ≤ max 1 (a ^ 2)⁻¹ * ‖u‖`. -/
theorem norm_helmholtzInv_le (T a s : ℝ) [Fact (0 < T)] (ha : a ≠ 0)
    (u : CircleBesselSobolev T s) :
    ‖helmholtzInv T a s ha u‖ ≤ max 1 (a ^ 2)⁻¹ * ‖u‖ :=
  norm_le_of_forall_weight_le (v := helmholtzInv T a s ha u)
    (le_max_of_le_left zero_le_one) fun n ↦ by
      rw [coeff_helmholtzInv]
      exact besselWeight_helmholtzInv_bound T a s ha u.coeff n

/-- At `a = 1`, `helmholtzInv T 1 s` agrees with the Bessel potential `Λ⁻²`. -/
theorem helmholtzInv_one_eq_besselPotential (T s : ℝ) [Fact (0 < T)]
    (u : CircleBesselSobolev T s) :
    helmholtzInv T 1 s one_ne_zero u =
      inclusion (by linarith : s + 2 ≤ s - (-2)) (besselPotential T (-2) s u) := by
  ext n
  simp only [coeff_helmholtzInv, one_mul, coeff_inclusion, coeff_besselPotential,
    besselWeight_def]
  congr 1
  rw [show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]

/-- At `a = 1`, `helmholtzInv T 1 s` is an isometry `H^s → H^(s+2)`. -/
theorem norm_helmholtzInv_one (T s : ℝ) [Fact (0 < T)] (u : CircleBesselSobolev T s) :
    ‖helmholtzInv T 1 s one_ne_zero u‖ = ‖u‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  have hpos : 0 < 1 + besselFreq T n ^ 2 := one_add_freq_sq_pos T n
  simp only [coeff_helmholtzInv, one_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
    mul_pow, Real.rpow_add hpos, Real.rpow_two]
  field_simp [hpos.ne']

/-- Commutativity of `helmholtzInv` with scale `inclusion`. -/
theorem inclusion_helmholtzInv (T a : ℝ) [Fact (0 < T)] (ha : a ≠ 0) {r s : ℝ} (hrs : r ≤ s)
    (u : CircleBesselSobolev T s) :
    inclusion (by linarith : r + 2 ≤ s + 2) (helmholtzInv T a s ha u) =
      helmholtzInv T a r ha (inclusion hrs u) := by
  ext n; simp

/-- Commutativity of `helmholtzInv` with first-order differentiation `derivCLM`. -/
theorem derivCLM_helmholtzInv (T a : ℝ) [Fact (0 < T)] (ha : a ≠ 0) {s t : ℝ} (h : s + 1 ≤ t)
    (u : CircleBesselSobolev T t) :
    derivCLM T (by linarith : (s + 2) + 1 ≤ t + 2) (helmholtzInv T a t ha u) =
      helmholtzInv T a s ha (derivCLM T h u) := by
  ext n; simp [Complex.real_smul]; ring

/-- Second-order Helmholtz identity `a² ∂ₓ² (1 - a² ∂ₓ²)⁻¹ u = (1 - a² ∂ₓ²)⁻¹ u - u`. -/
theorem smul_iterDerivCLM_two_helmholtzInv (T a s : ℝ) [Fact (0 < T)] (ha : a ≠ 0)
    (u : CircleBesselSobolev T s) :
    a ^ 2 • iterDerivCLM T 2 (by push_cast; linarith : s + (2 : ℕ) ≤ s + 2)
        (helmholtzInv T a s ha u) =
      inclusion (by linarith : s ≤ s + 2) (helmholtzInv T a s ha u) - u := by
  have h := helmholtzOp_helmholtzInv T a s ha u
  rw [helmholtzOp_eq_sub_iterDerivCLM] at h
  exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp h).symm

/-- Unit-scale second-order identity `∂ₓ² Λ⁻² u = Λ⁻² u - u` in `H^s`. -/
theorem iterDerivCLM_two_helmholtzInv_one (T s : ℝ) [Fact (0 < T)]
    (u : CircleBesselSobolev T s) :
    iterDerivCLM T 2 (by push_cast; linarith : s + (2 : ℕ) ≤ s + 2)
        (helmholtzInv T 1 s one_ne_zero u) =
      inclusion (by linarith : s ≤ s + 2) (helmholtzInv T 1 s one_ne_zero u) - u := by
  simpa using smul_iterDerivCLM_two_helmholtzInv T 1 s one_ne_zero u

/-- Mixed first-order identity `a² ∂ₓ (1 - a² ∂ₓ²)⁻¹ ∂ₓ u = (1 - a² ∂ₓ²)⁻¹ u - u` in `H^s`. -/
theorem smul_derivCLM_helmholtzInv_derivCLM (T a s : ℝ) [Fact (0 < T)] (ha : a ≠ 0)
    (u : CircleBesselSobolev T s) :
    a ^ 2 • derivCLM T (by linarith : s + 1 ≤ (s - 1) + 2)
        (helmholtzInv T a (s - 1) ha (derivCLM T (by linarith : (s - 1) + 1 ≤ s) u)) =
      inclusion (by linarith : s ≤ s + 2) (helmholtzInv T a s ha u) - u := by
  have h1 : derivCLM T (by linarith : s + 1 ≤ (s - 1) + 2)
      (helmholtzInv T a (s - 1) ha (derivCLM T (by linarith : (s - 1) + 1 ≤ s) u)) =
      iterDerivCLM T 2 (by push_cast; linarith : s + (2 : ℕ) ≤ s + 2)
        (helmholtzInv T a s ha u) := by
    ext n
    simp [Complex.real_smul]
    ring
  rw [h1]
  exact smul_iterDerivCLM_two_helmholtzInv T a s ha u

/-- Unit-scale mixed identity `∂ₓ Λ⁻² ∂ₓ u = Λ⁻² u - u` in `H^s`. -/
theorem derivCLM_helmholtzInv_one_derivCLM (T s : ℝ) [Fact (0 < T)]
    (u : CircleBesselSobolev T s) :
    derivCLM T (by linarith : s + 1 ≤ (s - 1) + 2)
        (helmholtzInv T 1 (s - 1) one_ne_zero
          (derivCLM T (by linarith : (s - 1) + 1 ≤ s) u)) =
      inclusion (by linarith : s ≤ s + 2) (helmholtzInv T 1 s one_ne_zero u) - u := by
  simpa using smul_derivCLM_helmholtzInv_derivCLM T 1 s one_ne_zero u

/-- Pointwise classical ODE identity `v(x) - a² v''(x) = f(x)` for `v = (1 - a² ∂ₓ²)⁻¹ f`
when `s > 1 / 2`. -/
theorem toPeriodicFun_helmholtzInv_sub_deriv (T a : ℝ) [Fact (0 < T)] {s : ℝ} (hs : 1 / 2 < s)
    (ha : a ≠ 0) (f : CircleBesselSobolev T s) (x : ℝ) :
    toPeriodicFun T (by linarith : 1 / 2 < s + 2) (helmholtzInv T a s ha f) x -
        a ^ 2 * iteratedDeriv 2
          (toPeriodicFun T (by linarith : 1 / 2 < s + 2) (helmholtzInv T a s ha f)) x =
      toPeriodicFun T hs f x := by
  rw [iteratedDeriv_toPeriodicFun T 2 hs (by push_cast; linarith : s + (2 : ℕ) ≤ s + 2)
      (helmholtzInv T a s ha f)]
  rw [← toPeriodicFun_inclusion T hs (by linarith : s ≤ s + 2) (helmholtzInv T a s ha f),
    ← toPeriodicFun_smul T hs (a ^ 2), ← toPeriodicFun_sub T hs,
    ← helmholtzOp_eq_sub_iterDerivCLM, helmholtzOp_helmholtzInv]

end HelmholtzOperator

/-! ### 3. Helmholtz Green Kernel, Integrals, and Fourier Coefficients -/

section GreenKernel

/-- Periodic Helmholtz Green kernel on `ℝ` for `(1 - a² ∂ₓ²)⁻¹` with period `T`:
`cosh((T * fract(x / T) - T / 2) / a) / (2 * a * sinh(T / (2 * a)))`. -/
def helmholtzGreenKernel (T a x : ℝ) : ℝ :=
  Real.cosh ((T * Int.fract (x / T) - T / 2) / a) / (2 * a * Real.sinh (T / (2 * a)))

/-- Unfolding identity for `PeriodicBessel.helmholtzGreenKernel`. -/
theorem helmholtzGreenKernel_def (T a x : ℝ) :
    helmholtzGreenKernel T a x =
      Real.cosh ((T * Int.fract (x / T) - T / 2) / a) / (2 * a * Real.sinh (T / (2 * a))) := by
  rfl

/-- Specialization of `helmholtzGreenKernel` at `T = 1` and `a = 1`. -/
theorem helmholtzGreenKernel_apply_unit (x : ℝ) :
    helmholtzGreenKernel 1 1 x = Real.cosh (x - ⌊x⌋ - 1 / 2) / (2 * Real.sinh (1 / 2)) := by
  rw [helmholtzGreenKernel_def, Int.fract]
  norm_num

/-- `helmholtzGreenKernel T a` is `T`-periodic on `ℝ`. -/
theorem periodic_helmholtzGreenKernel (T a : ℝ) :
    Function.Periodic (helmholtzGreenKernel T a) T := by
  intro x
  by_cases hT : T = 0
  · subst hT; simp
  · rw [helmholtzGreenKernel_def, helmholtzGreenKernel_def, add_div, div_self hT,
      Int.fract_add_one]

/-- `helmholtzGreenKernel T a` is even on `ℝ`. -/
theorem helmholtzGreenKernel_even (T a x : ℝ) :
    helmholtzGreenKernel T a (-x) = helmholtzGreenKernel T a x := by
  by_cases hT : T = 0
  · subst hT; simp [helmholtzGreenKernel_def]
  · simp only [helmholtzGreenKernel_def, neg_div]
    by_cases hfrac : Int.fract (x / T) = 0
    · have hfrac_neg : Int.fract (-(x / T)) = 0 := by
        rw [Int.fract_eq_iff]
        refine ⟨le_rfl, zero_lt_one, ?_⟩
        obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.mp hfrac
        exact ⟨-k, by push_cast; linarith⟩
      rw [hfrac, hfrac_neg]
    · have hfrac_neg : Int.fract (-(x / T)) = 1 - Int.fract (x / T) := Int.fract_neg hfrac
      rw [hfrac_neg]
      have harg : (T * (1 - Int.fract (x / T)) - T / 2) / a =
          -((T * Int.fract (x / T) - T / 2) / a) := by ring
      rw [harg, Real.cosh_neg]

private def helmholtzKernelAux (T a x : ℝ) : ℝ :=
  Real.cosh ((x - T / 2) / a) / (2 * a * Real.sinh (T / (2 * a)))

private lemma helmholtzGreenKernel_eqOn_Icc {T : ℝ} (a : ℝ) (hT : 0 < T) :
    Set.EqOn (helmholtzGreenKernel T a) (helmholtzKernelAux T a) (Set.Icc 0 T) := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with hx_eq | hx_lt
  · rw [hx_eq]
    simp only [helmholtzGreenKernel_def, helmholtzKernelAux, div_self hT.ne', Int.fract_one,
      mul_zero, zero_sub]
    rw [show (-(T / 2)) / a = -((T - T / 2) / a) by ring, Real.cosh_neg]
  · have hfrac : Int.fract (x / T) = x / T :=
      Int.fract_eq_self.mpr ⟨div_nonneg hx.1 hT.le, (div_lt_one hT).mpr hx_lt⟩
    simp only [helmholtzGreenKernel_def, helmholtzKernelAux, hfrac]
    rw [mul_div_cancel₀ _ hT.ne']

/-- `helmholtzGreenKernel T a` is continuous on `ℝ` whenever `0 < T`. -/
theorem continuous_helmholtzGreenKernel {T : ℝ} (hT : 0 < T) (a : ℝ) :
    Continuous (helmholtzGreenKernel T a) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set k : ℤ := ⌊x₀ / T⌋
  have hk1 : (k : ℝ) * T ≤ x₀ := by
    rw [← le_div_iff₀ hT]; exact Int.floor_le _
  have hk2 : x₀ < ((k + 1 : ℤ) : ℝ) * T := by
    rw [← div_lt_iff₀ hT]; push_cast; exact Int.lt_floor_add_one _
  have hmem : x₀ ∈ Set.Ioo (((k - 1 : ℤ) : ℝ) * T) (((k + 1 : ℤ) : ℝ) * T) := by
    refine ⟨?_, hk2⟩
    calc (((k - 1 : ℤ) : ℝ) * T) < (k : ℝ) * T := by push_cast; nlinarith
      _ ≤ x₀ := hk1
  have hcont_aux : Continuous (helmholtzKernelAux T a) :=
    ((Real.continuous_cosh.comp ((continuous_id.sub continuous_const).div_const a))).div_const _
  have hpiece1 : ContinuousOn (helmholtzGreenKernel T a)
      (Set.Icc (((k - 1 : ℤ) : ℝ) * T) ((k : ℝ) * T)) := by
    have hc1 : Continuous (fun y : ℝ ↦ helmholtzKernelAux T a (y - ((k - 1 : ℤ) : ℝ) * T)) :=
      hcont_aux.comp (continuous_id.sub continuous_const)
    refine hc1.continuousOn.congr fun y hy ↦ ?_
    have hshift : y - ((k - 1 : ℤ) : ℝ) * T ∈ Set.Icc 0 T := by
      refine ⟨by linarith [hy.1], ?_⟩
      push_cast at hy ⊢; linarith [hy.2]
    have hper : helmholtzGreenKernel T a y =
        helmholtzGreenKernel T a (y - ((k - 1 : ℤ) : ℝ) * T) := by
      have hp := (periodic_helmholtzGreenKernel T a).zsmul (-(k - 1)) y
      simpa only [neg_zsmul, zsmul_eq_mul, Int.cast_neg, neg_mul, ← sub_eq_add_neg] using hp.symm
    rw [hper, helmholtzGreenKernel_eqOn_Icc a hT hshift]
  have hpiece2 : ContinuousOn (helmholtzGreenKernel T a)
      (Set.Icc ((k : ℝ) * T) (((k + 1 : ℤ) : ℝ) * T)) := by
    have hc2 : Continuous (fun y : ℝ ↦ helmholtzKernelAux T a (y - (k : ℝ) * T)) :=
      hcont_aux.comp (continuous_id.sub continuous_const)
    refine hc2.continuousOn.congr fun y hy ↦ ?_
    have hshift : y - (k : ℝ) * T ∈ Set.Icc 0 T := by
      refine ⟨by linarith [hy.1], ?_⟩
      push_cast at hy ⊢; linarith [hy.2]
    have hper : helmholtzGreenKernel T a y =
        helmholtzGreenKernel T a (y - (k : ℝ) * T) := by
      have hp := (periodic_helmholtzGreenKernel T a).zsmul (-k) y
      simpa only [neg_zsmul, zsmul_eq_mul, Int.cast_neg, neg_mul, ← sub_eq_add_neg] using hp.symm
    rw [hper, helmholtzGreenKernel_eqOn_Icc a hT hshift]
  have hunion : ContinuousOn (helmholtzGreenKernel T a)
      (Set.Icc (((k - 1 : ℤ) : ℝ) * T) (((k + 1 : ℤ) : ℝ) * T)) := by
    have heq : Set.Icc (((k - 1 : ℤ) : ℝ) * T) (((k + 1 : ℤ) : ℝ) * T) =
        Set.Icc (((k - 1 : ℤ) : ℝ) * T) ((k : ℝ) * T) ∪
          Set.Icc ((k : ℝ) * T) (((k + 1 : ℤ) : ℝ) * T) :=
      (Set.Icc_union_Icc_eq_Icc (by push_cast; nlinarith) (by push_cast; nlinarith)).symm
    rw [heq]
    exact hpiece1.union_of_isClosed hpiece2 isClosed_Icc isClosed_Icc
  exact hunion.continuousAt (Icc_mem_nhds hmem.1 hmem.2)

/-- Strict positivity of `helmholtzGreenKernel T a x` for `0 < T` and `0 < a`. -/
theorem helmholtzGreenKernel_pos {T a : ℝ} (hT : 0 < T) (ha : 0 < a) (x : ℝ) :
    0 < helmholtzGreenKernel T a x := by
  have hsinh : 0 < Real.sinh (T / (2 * a)) := Real.sinh_pos_iff.mpr (by positivity)
  exact div_pos (Real.cosh_pos _) (by positivity)

/-- Lower bound `(2 * a * sinh(T / (2 * a)))⁻¹ ≤ helmholtzGreenKernel T a x`. -/
theorem helmholtzGreenKernel_lower_le {T a : ℝ} (hT : 0 < T) (ha : 0 < a) (x : ℝ) :
    (2 * a * Real.sinh (T / (2 * a)))⁻¹ ≤ helmholtzGreenKernel T a x := by
  have hsinh : 0 < Real.sinh (T / (2 * a)) := Real.sinh_pos_iff.mpr (by positivity)
  have hden : 0 < 2 * a * Real.sinh (T / (2 * a)) := by positivity
  rw [helmholtzGreenKernel_def, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (Real.one_le_cosh _) hden.le

/-- Upper bound `helmholtzGreenKernel T a x ≤ cosh(T / (2 * a)) / (2 * a * sinh(T / (2 * a)))`. -/
theorem helmholtzGreenKernel_le {T a : ℝ} (hT : 0 < T) (ha : 0 < a) (x : ℝ) :
    helmholtzGreenKernel T a x ≤
      Real.cosh (T / (2 * a)) / (2 * a * Real.sinh (T / (2 * a))) := by
  have hsinh : 0 < Real.sinh (T / (2 * a)) := Real.sinh_pos_iff.mpr (by positivity)
  have hden : 0 < 2 * a * Real.sinh (T / (2 * a)) := by positivity
  have hfr0 : 0 ≤ Int.fract (x / T) := Int.fract_nonneg _
  have hfr1 : Int.fract (x / T) < 1 := Int.fract_lt_one _
  have h1 : -(T / 2) ≤ T * Int.fract (x / T) - T / 2 := by nlinarith
  have h2 : T * Int.fract (x / T) - T / 2 ≤ T / 2 := by nlinarith
  have habs : |(T * Int.fract (x / T) - T / 2) / a| ≤ T / (2 * a) := by
    rw [abs_le]
    constructor
    · calc -(T / (2 * a)) = -(T / 2) / a := by ring
        _ ≤ (T * Int.fract (x / T) - T / 2) / a := div_le_div_of_nonneg_right h1 ha.le
    · calc (T * Int.fract (x / T) - T / 2) / a ≤ (T / 2) / a :=
            div_le_div_of_nonneg_right h2 ha.le
        _ = T / (2 * a) := by ring
  have hcosh : Real.cosh ((T * Int.fract (x / T) - T / 2) / a) ≤ Real.cosh (T / (2 * a)) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (div_nonneg hT.le (by positivity))]
    exact habs
  exact div_le_div_of_nonneg_right hcosh hden.le

/-- Explicit upper bound at `T = 1, a = 1`: `(e + 1) / (2 * (e - 1))`. -/
theorem helmholtzGreenKernel_one_le (x : ℝ) :
    helmholtzGreenKernel 1 1 x ≤ (Real.exp 1 + 1) / (2 * (Real.exp 1 - 1)) := by
  refine (helmholtzGreenKernel_le zero_lt_one zero_lt_one x).trans_eq ?_
  set y : ℝ := Real.exp (1 / 2)
  have hy : 0 < y := Real.exp_pos _
  have hy1 : 1 < y := Real.one_lt_exp_iff.mpr (by norm_num)
  have hy2 : y ^ 2 = Real.exp 1 := by
    dsimp [y]; rw [← Real.exp_natCast_mul]; norm_num
  have hneg : Real.exp (-1 / 2 : ℝ) = y⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.exp_neg]
  rw [show (1 : ℝ) / (2 * 1) = 1 / 2 by norm_num, Real.cosh_eq, Real.sinh_eq,
    show -(1 / 2 : ℝ) = -1 / 2 by norm_num, hneg, ← hy2, show Real.exp (1 / 2) = y from rfl]
  have h1 : y - y⁻¹ ≠ 0 := by
    have : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy1
    linarith
  have h2 : y ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [hy.ne', h1, h2]

/-- Unit integral `∫ x in (0 : ℝ)..T, helmholtzGreenKernel T a x = 1`. -/
theorem integral_helmholtzGreenKernel {T a : ℝ} (hT : 0 < T) (ha : 0 < a) :
    ∫ x in (0 : ℝ)..T, helmholtzGreenKernel T a x = 1 := by
  have hcongr : ∫ x in (0 : ℝ)..T, helmholtzGreenKernel T a x =
      ∫ x in (0 : ℝ)..T, helmholtzKernelAux T a x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hT.le] at hx
    exact helmholtzGreenKernel_eqOn_Icc a hT hx
  rw [hcongr]
  have hsinh : 0 < Real.sinh (T / (2 * a)) := Real.sinh_pos_iff.mpr (by positivity)
  set C : ℝ := 2 * a * Real.sinh (T / (2 * a))
  have hC : C ≠ 0 := by positivity
  let F : ℝ → ℝ := fun x ↦ a * Real.sinh ((x - T / 2) / a) / C
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F (helmholtzKernelAux T a x) x := by
    intro x _
    have hinner : HasDerivAt (fun y : ℝ ↦ (y - T / 2) / a) a⁻¹ x := by
      simpa using ((hasDerivAt_id x).sub_const (T / 2)).div_const a
    have h1 := (Real.hasDerivAt_sinh ((x - T / 2) / a)).comp x hinner
    have h2 : HasDerivAt F (a * (Real.cosh ((x - T / 2) / a) * a⁻¹) / C) x :=
      (h1.const_mul a).div_const C
    refine h2.congr_deriv ?_
    simp only [helmholtzKernelAux, C]; field_simp [ha.ne']
  have hint : IntervalIntegrable (helmholtzKernelAux T a) volume 0 T :=
    ((Real.continuous_cosh.comp ((continuous_id.sub continuous_const).div_const a)).div_const
      C).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  rw [show (T - T / 2) / a = T / (2 * a) by ring,
    show (0 - T / 2) / a = -(T / (2 * a)) by ring, Real.sinh_neg]
  simp only [C]; field_simp [hC]; ring

/-- Exact $L^2$ integral of `helmholtzGreenKernel T a` over `[0, T]`. -/
theorem integral_sq_helmholtzGreenKernel {T a : ℝ} (hT : 0 < T) (ha : 0 < a) :
    ∫ x in (0 : ℝ)..T, helmholtzGreenKernel T a x ^ 2 =
      (T + 2 * a * Real.sinh (T / (2 * a)) * Real.cosh (T / (2 * a))) /
        (8 * a ^ 2 * Real.sinh (T / (2 * a)) ^ 2) := by
  have hcongr : ∫ x in (0 : ℝ)..T, helmholtzGreenKernel T a x ^ 2 =
      ∫ x in (0 : ℝ)..T, helmholtzKernelAux T a x ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hT.le] at hx
    rw [helmholtzGreenKernel_eqOn_Icc a hT hx]
  rw [hcongr]
  have hsinh : 0 < Real.sinh (T / (2 * a)) := Real.sinh_pos_iff.mpr (by positivity)
  set C : ℝ := 2 * a * Real.sinh (T / (2 * a))
  have hC : C ≠ 0 := by positivity
  let F : ℝ → ℝ := fun x ↦
    (x + a * Real.sinh ((x - T / 2) / a) * Real.cosh ((x - T / 2) / a)) / (2 * C ^ 2)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F (helmholtzKernelAux T a x ^ 2) x := by
    intro x _
    have hinner : HasDerivAt (fun y : ℝ ↦ (y - T / 2) / a) a⁻¹ x := by
      simpa using ((hasDerivAt_id x).sub_const (T / 2)).div_const a
    have hs := (Real.hasDerivAt_sinh ((x - T / 2) / a)).comp x hinner
    have hc := (Real.hasDerivAt_cosh ((x - T / 2) / a)).comp x hinner
    have hmul := (hs.const_mul a).mul hc
    have hsum := ((hasDerivAt_id x).add hmul).div_const (2 * C ^ 2)
    refine hsum.congr_deriv ?_
    have hid : Real.cosh ((x - T / 2) / a) ^ 2 - Real.sinh ((x - T / 2) / a) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq _
    set c := Real.cosh ((x - T / 2) / a)
    set s := Real.sinh ((x - T / 2) / a)
    have hnum : 1 + (a * (c * a⁻¹) * c + a * s * (s * a⁻¹)) = 2 * c ^ 2 := by
      field_simp [ha.ne']
      linarith [hid]
    simp only [Function.comp_apply, helmholtzKernelAux, C]
    rw [hnum, div_pow]
    change 2 * c ^ 2 / (2 * C ^ 2) = c ^ 2 / C ^ 2
    ring
  have hint : IntervalIntegrable (fun x ↦ helmholtzKernelAux T a x ^ 2) volume 0 T :=
    (((Real.continuous_cosh.comp ((continuous_id.sub continuous_const).div_const a)).div_const
      C).pow 2).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  rw [show (T - T / 2) / a = T / (2 * a) by ring,
    show (0 - T / 2) / a = -(T / (2 * a)) by ring, Real.sinh_neg, Real.cosh_neg]
  simp only [C]; field_simp [hC]; ring

/-- Exact unit-period $L^2$ integral of `helmholtzGreenKernel 1 1` over `[0, 1]`:
`((e² + 2e - 1) / (e² - 2e + 1)) / 4`. -/
theorem integral_sq_helmholtzGreenKernel_one :
    ∫ x in (0 : ℝ)..1, helmholtzGreenKernel 1 1 x ^ 2 =
      ((Real.exp 1 ^ 2 + 2 * Real.exp 1 - 1) / (Real.exp 1 ^ 2 - 2 * Real.exp 1 + 1)) / 4 := by
  rw [integral_sq_helmholtzGreenKernel zero_lt_one zero_lt_one]
  set y : ℝ := Real.exp (1 / 2)
  have hy : 0 < y := Real.exp_pos _
  have hy1 : 1 < y := Real.one_lt_exp_iff.mpr (by norm_num)
  have hy2 : y ^ 2 = Real.exp 1 := by
    dsimp [y]; rw [← Real.exp_natCast_mul]; norm_num
  have hneg : Real.exp (-1 / 2 : ℝ) = y⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.exp_neg]
  rw [show (1 : ℝ) / (2 * 1) = 1 / 2 by norm_num, Real.cosh_eq, Real.sinh_eq,
    show -(1 / 2 : ℝ) = -1 / 2 by norm_num, hneg, ← hy2, show Real.exp (1 / 2) = y from rfl]
  have h1 : y - y⁻¹ ≠ 0 := by
    have : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy1
    linarith
  have h2 : y ^ 4 - 2 * y ^ 2 + 1 ≠ 0 := by
    have : y ^ 4 - 2 * y ^ 2 + 1 = (y ^ 2 - 1) ^ 2 := by ring
    rw [this]; exact pow_ne_zero 2 (by nlinarith)
  field_simp [hy.ne', h1, h2]
  ring

private lemma fourierCoeffOn_zero_helmholtzKernelAux {T a : ℝ} (hT : 0 < T) (ha : 0 < a)
    (n : ℤ) :
    ∫ u in (0 : ℝ)..T, AddCircle.fourier n (u : AddCircle T) * (helmholtzKernelAux T a u : ℂ) =
      (1 + ((a * besselFreq T n : ℝ) : ℂ) ^ 2)⁻¹ := by
  have : Fact (0 < T) := ⟨hT⟩
  have hsinh : 0 < Real.sinh (T / (2 * a)) := Real.sinh_pos_iff.mpr (by positivity)
  set C : ℝ := 2 * a * Real.sinh (T / (2 * a))
  have hC : C ≠ 0 := by positivity
  set g₀ : ℝ → ℂ := fun u ↦ (helmholtzKernelAux T a u : ℂ)
  set g₁ : ℝ → ℂ := fun u ↦ ((Real.sinh ((u - T / 2) / a) / (a * C) : ℝ) : ℂ)
  set g₂ : ℝ → ℂ := fun u ↦ ((a : ℂ) ^ 2)⁻¹ * g₀ u
  set e : ℝ → ℂ := fun u ↦ AddCircle.fourier n (u : AddCircle T)
  set lam : ℂ := 2 * π * Complex.I * n / T
  have he_deriv : ∀ u : ℝ, HasDerivAt e (lam * e u) u := fun u ↦ AddCircle.hasDerivAt_fourier T n u
  have hg₀_deriv : ∀ u : ℝ, HasDerivAt g₀ (g₁ u) u := by
    intro u
    have hinner : HasDerivAt (fun y : ℝ ↦ (y - T / 2) / a) a⁻¹ u := by
      simpa using ((hasDerivAt_id u).sub_const (T / 2)).div_const a
    have hreal : HasDerivAt (helmholtzKernelAux T a)
        (Real.sinh ((u - T / 2) / a) / (a * C)) u := by
      refine (((Real.hasDerivAt_cosh ((u - T / 2) / a)).comp u hinner).div_const C).congr_deriv ?_
      field_simp [ha.ne', hC]
    exact hreal.ofReal_comp
  have hg₁_deriv : ∀ u : ℝ, HasDerivAt g₁ (g₂ u) u := by
    intro u
    have hinner : HasDerivAt (fun y : ℝ ↦ (y - T / 2) / a) a⁻¹ u := by
      simpa using ((hasDerivAt_id u).sub_const (T / 2)).div_const a
    have hreal : HasDerivAt (fun y : ℝ ↦ Real.sinh ((y - T / 2) / a) / (a * C))
        ((a ^ 2)⁻¹ * helmholtzKernelAux T a u) u := by
      refine (((Real.hasDerivAt_sinh ((u - T / 2) / a)).comp u hinner).div_const
        (a * C)).congr_deriv ?_
      simp only [helmholtzKernelAux, C]; field_simp [ha.ne', hC]
    exact hreal.ofReal_comp.congr_deriv (by simp [g₂, g₀])
  have he_int : IntervalIntegrable (fun u ↦ lam * e u) volume 0 T :=
    ((continuous_const.mul ((AddCircle.fourier n).continuous.comp
      (AddCircle.continuous_mk' T)))).intervalIntegrable 0 T
  have hg₀_int : IntervalIntegrable g₁ volume 0 T :=
    (Complex.continuous_ofReal.comp
      ((Real.continuous_sinh.comp ((continuous_id.sub continuous_const).div_const a)).div_const
        (a * C))).intervalIntegrable 0 T
  have hg₁_int : IntervalIntegrable g₂ volume 0 T :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((Real.continuous_cosh.comp ((continuous_id.sub continuous_const).div_const a)).div_const
        C))).intervalIntegrable 0 T
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun u _ ↦ he_deriv u) (fun u _ ↦ hg₁_deriv u) he_int hg₁_int
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun u _ ↦ he_deriv u) (fun u _ ↦ hg₀_deriv u) he_int hg₀_int
  have he0 : e 0 = 1 := by simp [e]
  have heT : e T = 1 := by dsimp [e]; rw [AddCircle.coe_period]; simp
  have hg₀_eq : g₀ T = g₀ 0 := by
    dsimp [g₀, helmholtzKernelAux]
    rw [show (T - T / 2) / a = -((0 - T / 2) / a) by ring, Real.cosh_neg]
  have hg₁_sub_real : Real.sinh ((T - T / 2) / a) / (a * C) -
      Real.sinh ((0 - T / 2) / a) / (a * C) = (a ^ 2)⁻¹ := by
    rw [show (T - T / 2) / a = T / (2 * a) by ring,
      show (0 - T / 2) / a = -(T / (2 * a)) by ring, Real.sinh_neg]
    simp only [C]; field_simp [ha.ne', hsinh.ne']; ring
  have hg₁_sub : g₁ T - g₁ 0 = ((a : ℂ) ^ 2)⁻¹ := by
    dsimp [g₁]
    rw [← Complex.ofReal_sub, hg₁_sub_real, Complex.ofReal_inv, Complex.ofReal_pow]
  set I0 : ℂ := ∫ u in (0 : ℝ)..T, e u * g₀ u
  set I1 : ℂ := ∫ u in (0 : ℝ)..T, e u * g₁ u
  have hI0_g2 : ∫ u in (0 : ℝ)..T, e u * g₂ u = ((a : ℂ) ^ 2)⁻¹ * I0 := by
    simp only [g₂, I0, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ by ring
  have hI1_eq : ∫ u in (0 : ℝ)..T, lam * e u * g₁ u = lam * I1 := by
    simp only [I1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ by ring
  have hI0_eq : ∫ u in (0 : ℝ)..T, lam * e u * g₀ u = lam * I0 := by
    simp only [I0, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [hI0_g2, hI1_eq, heT, he0, one_mul, one_mul, hg₁_sub] at hibp1
  rw [hI0_eq, heT, he0, one_mul, one_mul, hg₀_eq, sub_self] at hibp2
  have hI1_sol : I1 = -lam * I0 := by linear_combination hibp2
  have hmul : (1 + ((a * besselFreq T n : ℝ) : ℂ) ^ 2) * I0 = 1 := by
    have ha2 : (a : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ha.ne')
    have hlam2 : -(a : ℂ) ^ 2 * lam ^ 2 = ((a * besselFreq T n : ℝ) : ℂ) ^ 2 := by
      dsimp [lam]; simp only [besselFreq_def]; push_cast
      linear_combination -(a : ℂ) ^ 2 * (2 * π * (n : ℂ) / (T : ℂ)) ^ 2 * Complex.I_sq
    have hstep : ((a : ℂ) ^ 2)⁻¹ * I0 = ((a : ℂ) ^ 2)⁻¹ - lam * (-lam * I0) := by
      rw [← hI1_sol]; linear_combination hibp1
    have hstep2 : I0 = 1 + ((a : ℂ) ^ 2 * lam ^ 2) * I0 := by
      have h := congrArg (fun z : ℂ ↦ (a : ℂ) ^ 2 * z) hstep
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ ha2, one_mul] at h
      linear_combination h
    linear_combination hstep2 - I0 * hlam2
  exact eq_inv_of_mul_eq_one_right hmul

/-- Exact Fourier coefficients of the shifted Helmholtz Green kernel `y ↦ g(x - y)` on
`AddCircle T`: `T⁻¹ * AddCircle.fourier (-n) x / (1 + (a * ξ_T(n))²)`. -/
theorem fourierCoeff_helmholtzGreenKernel {T a : ℝ} [hT : Fact (0 < T)] (ha : 0 < a)
    (x : ℝ) (n : ℤ) :
    AddCircle.fourierCoeff (fun y : AddCircle T ↦
      ((periodic_helmholtzGreenKernel T a).lift ((x : AddCircle T) - y) : ℂ)) n =
      (T⁻¹ : ℂ) * AddCircle.fourier (-n) (x : AddCircle T) /
        ((1 + (a * besselFreq T n) ^ 2 : ℝ) : ℂ) := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ n 0, zero_add]
  have hcoe : (∫ y in (0 : ℝ)..T, @AddCircle.fourier T (-n) (y : AddCircle T) •
      ((periodic_helmholtzGreenKernel T a).lift ((x : AddCircle T) - (y : AddCircle T)) : ℂ)) =
      ∫ y in (0 : ℝ)..T,
        AddCircle.fourier (-n) (y : AddCircle T) * (helmholtzGreenKernel T a (x - y) : ℂ) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [← QuotientAddGroup.mk_sub, Function.Periodic.lift_coe, smul_eq_mul]
  rw [hcoe]
  have hsub : (∫ y in (0 : ℝ)..T,
      AddCircle.fourier (-n) (y : AddCircle T) * (helmholtzGreenKernel T a (x - y) : ℂ)) =
      AddCircle.fourier (-n) (x : AddCircle T) *
        ∫ u in (0 : ℝ)..T,
          AddCircle.fourier n (u : AddCircle T) * (helmholtzGreenKernel T a u : ℂ) := by
    have h1 : ∫ y in (0 : ℝ)..T,
        AddCircle.fourier (-n) (y : AddCircle T) * (helmholtzGreenKernel T a (x - y) : ℂ) =
        ∫ u in (x - T)..x,
          AddCircle.fourier (-n) ((x - u : ℝ) : AddCircle T) *
            (helmholtzGreenKernel T a u : ℂ) := by
      have hc := intervalIntegral.integral_comp_sub_left
        (fun u ↦ AddCircle.fourier (-n) ((x - u : ℝ) : AddCircle T) *
          (helmholtzGreenKernel T a u : ℂ))
        x (a := 0) (b := T)
      simpa only [sub_sub_cancel, sub_zero] using hc
    rw [h1]
    have hsplit : (fun u : ℝ ↦
        AddCircle.fourier (-n) ((x - u : ℝ) : AddCircle T) *
          (helmholtzGreenKernel T a u : ℂ)) =
        fun u : ℝ ↦ AddCircle.fourier (-n) (x : AddCircle T) *
          (AddCircle.fourier n (u : AddCircle T) * (helmholtzGreenKernel T a u : ℂ)) := by
      ext u
      have hf : AddCircle.fourier (-n) ((x - u : ℝ) : AddCircle T) =
          AddCircle.fourier (-n) (x : AddCircle T) * AddCircle.fourier n (u : AddCircle T) := by
        rw [QuotientAddGroup.mk_sub, sub_eq_add_neg, TauCeti.fourier_apply_add,
          AddCircle.fourier_apply, AddCircle.fourier_apply, AddCircle.fourier_apply]
        simp only [smul_neg, neg_smul, neg_neg]
      rw [hf, mul_assoc]
    rw [hsplit, intervalIntegral.integral_const_mul]
    congr 1
    have hper : Function.Periodic
        (fun u : ℝ ↦ AddCircle.fourier n (u : AddCircle T) *
          (helmholtzGreenKernel T a u : ℂ)) T := by
      intro u
      simp only [AddCircle.coe_add_period, (periodic_helmholtzGreenKernel T a) u]
    have hp := hper.intervalIntegral_add_eq (x - T) 0
    simpa only [sub_add_cancel, zero_add] using hp
  rw [hsub]
  have hker : ∫ u in (0 : ℝ)..T,
        AddCircle.fourier n (u : AddCircle T) * (helmholtzGreenKernel T a u : ℂ) =
      ∫ u in (0 : ℝ)..T,
        AddCircle.fourier n (u : AddCircle T) * (helmholtzKernelAux T a u : ℂ) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hT.out.le] at hu
    rw [helmholtzGreenKernel_eqOn_Icc a hT.out hu]
  rw [hker, fourierCoeffOn_zero_helmholtzKernelAux hT.out ha n]
  simp only [Complex.real_smul, div_eq_mul_inv]
  push_cast; ring

end GreenKernel

/-! ### 4. Convolution Representation, Positivity, and $L^\infty$ Bounds -/

section ConvolutionAndBounds

private def helmholtzGreenCircle {T : ℝ} (hT : 0 < T) (a : ℝ) : C(AddCircle T, ℝ) where
  toFun := (periodic_helmholtzGreenKernel T a).lift
  continuous_toFun := continuous_coinduced_dom.2 (by
    convert continuous_helmholtzGreenKernel hT a using 1
    ext x; exact (periodic_helmholtzGreenKernel T a).lift_coe x)

private def helmholtzGreenShiftedCircle {T : ℝ} (hT : 0 < T) (a x : ℝ) : C(AddCircle T, ℝ) where
  toFun y := helmholtzGreenCircle hT a ((x : AddCircle T) - y)
  continuous_toFun :=
    (helmholtzGreenCircle hT a).continuous.comp
      ((continuous_const (y := (x : AddCircle T))).sub continuous_id)

private lemma helmholtzGreenShiftedCircle_apply {T : ℝ} (hT : 0 < T) (a x y : ℝ) :
    helmholtzGreenShiftedCircle hT a x (y : AddCircle T) = helmholtzGreenKernel T a (x - y) := by
  change (periodic_helmholtzGreenKernel T a).lift ((x : AddCircle T) - (y : AddCircle T)) = _
  rw [← QuotientAddGroup.mk_sub, Function.Periodic.lift_coe]

private lemma star_fourier_neg (T : ℝ) (n : ℤ) (z : AddCircle T) :
    star (AddCircle.fourier (-n) z) = AddCircle.fourier n z := by
  have hmul : AddCircle.fourier (-n) z * AddCircle.fourier n z = 1 :=
    TauCeti.fourier_neg_mul_fourier n z
  have hnorm : ‖AddCircle.fourier (-n) z‖ = 1 := by simp [AddCircle.fourier_apply]
  rw [Complex.star_def, ← Complex.inv_eq_conj hnorm, inv_eq_of_mul_eq_one_right hmul]

private lemma intervalIntegral_addCircle_eq_haar {T : ℝ} [hT : Fact (0 < T)]
    (h : AddCircle T → ℝ) :
    ∫ y in (0 : ℝ)..T, h (y : AddCircle T) =
      T * ∫ y : AddCircle T, h y ∂AddCircle.haarAddCircle := by
  have hfc := AddCircle.fourierCoeff_eq_intervalIntegral (fun y : AddCircle T ↦ (h y : ℂ)) 0 0
  have h0 : AddCircle.fourierCoeff (fun y : AddCircle T ↦ (h y : ℂ)) 0 =
      ((∫ y : AddCircle T, h y ∂AddCircle.haarAddCircle : ℝ) : ℂ) := by
    simp only [AddCircle.fourierCoeff, neg_zero, AddCircle.fourier_zero, one_smul]
    exact integral_ofReal
  rw [h0] at hfc
  simp only [neg_zero, AddCircle.fourier_zero, one_smul, zero_add, one_div, Complex.real_smul,
    intervalIntegral.integral_ofReal] at hfc
  rw [← Complex.ofReal_mul] at hfc
  have hre := Complex.ofReal_injective hfc
  rw [hre, ← mul_assoc, mul_inv_cancel₀ hT.out.ne', one_mul]

private lemma intervalIntegral_helmholtzGreenKernel_mul_lp {T a : ℝ} [hT : Fact (0 < T)]
    (f : CircleBesselSobolev T 0) (x : ℝ) :
    ∫ y in (0 : ℝ)..T,
        helmholtzGreenKernel T a (x - y) * toRealLpₗᵢ T f (y : AddCircle T) =
      T * ∫ y : AddCircle T,
        helmholtzGreenShiftedCircle hT.out a x y * toRealLpₗᵢ T f y ∂AddCircle.haarAddCircle := by
  rw [← intervalIntegral_addCircle_eq_haar
    (fun y : AddCircle T ↦ helmholtzGreenShiftedCircle hT.out a x y * toRealLpₗᵢ T f y)]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [helmholtzGreenShiftedCircle_apply]

/-- Exact convolution representation of `(1 - a² ∂ₓ²)⁻¹ f` for `f ∈ H⁰(ℝ/Tℤ; ℝ)`. -/
theorem toPeriodicFun_helmholtzInv_Lp_eq_integral {T a : ℝ} [hT : Fact (0 < T)] (ha : 0 < a)
    (f : CircleBesselSobolev T 0) (x : ℝ) :
    toPeriodicFun T (by norm_num : (1 / 2 : ℝ) < 0 + 2) (helmholtzInv T a 0 ha.ne' f) x =
      ∫ y in (0 : ℝ)..T, helmholtzGreenKernel T a (x - y) * toRealLpₗᵢ T f (y : AddCircle T) := by
  let μ := AddCircle.haarAddCircle (T := T)
  let gx := helmholtzGreenShiftedCircle hT.out a x
  let gxLp : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ gx
  let Gx : CircleBesselSobolev T 0 := (toRealLpₗᵢ T).symm gxLp
  have hGx_coeff (n : ℤ) : Gx.coeff n =
      (T⁻¹ : ℂ) * AddCircle.fourier (-n) (x : AddCircle T) /
        ((1 + (a * besselFreq T n) ^ 2 : ℝ) : ℂ) := by
    rw [coeff_toRealLpₗᵢ_symm]
    have hae : (fun y : AddCircle T ↦ (gxLp y : ℂ)) =ᵐ[μ] (fun y : AddCircle T ↦ (gx y : ℂ)) := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) gx] with y hy
      rw [hy]
    rw [AddCircle.fourierCoeff_congr_ae hae]
    exact fourierCoeff_helmholtzGreenKernel ha x n
  have hinner_spec : ((⟪f, Gx⟫_ℝ : ℝ) : ℂ) =
      (T⁻¹ : ℂ) * ((toPeriodicFun T (by norm_num : (1 / 2 : ℝ) < 0 + 2)
        (helmholtzInv T a 0 ha.ne' f) x : ℝ) : ℂ) := by
    rw [← tsum_ofReal_weight_mul_conj_eq_inner f Gx,
      toPeriodicFun_def, ofReal_toContinuousMap_apply,
      TauCeti.CircleSobolev.toContinuousMap_apply (T := T) (s := 0 + 2)
        (by norm_num : (1 / 2 : ℝ) < 0 + 2)
        (toCircleSobolevCLM T (0 + 2) (helmholtzInv T a 0 ha.ne' f)) (x : AddCircle T)]
    have hsum_eq : (∑' n : ℤ,
        (((1 + besselFreq T n ^ 2) ^ (0 : ℝ) : ℝ) : ℂ) * f.coeff n * star (Gx.coeff n)) =
        ∑' n : ℤ, (T⁻¹ : ℂ) *
          ((toCircleSobolevCLM T (0 + 2) (helmholtzInv T a 0 ha.ne' f)).coeff n •
            AddCircle.fourier n (x : AddCircle T)) := by
      refine tsum_congr fun n ↦ ?_
      rw [hGx_coeff n, Real.rpow_zero, Complex.ofReal_one, one_mul,
        coeff_toCircleSobolevCLM, coeff_helmholtzInv, smul_eq_mul, Complex.real_smul,
        star_div₀, star_mul', star_fourier_neg]
      simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]
      rw [div_eq_mul_inv]; push_cast; ring
    rw [hsum_eq, tsum_mul_left]
    congr 1
    refine tsum_congr fun n ↦ ?_
    simp only [smul_eq_mul, mul_comm]
  have hinner_int : ⟪f, Gx⟫_ℝ =
      T⁻¹ * ∫ y in (0 : ℝ)..T, helmholtzGreenKernel T a (x - y) *
        toRealLpₗᵢ T f (y : AddCircle T) := by
    rw [inner_eq_integral_toRealLp T f Gx]
    have hGx_eq : toRealLpₗᵢ T Gx = gxLp := (toRealLpₗᵢ T).apply_symm_apply gxLp
    have hae : (fun y : AddCircle T ↦ toRealLpₗᵢ T f y * toRealLpₗᵢ T Gx y) =ᵐ[μ]
        (fun y : AddCircle T ↦ gx y * toRealLpₗᵢ T f y) := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) gx] with y hy
      rw [hGx_eq, hy, mul_comm]
    rw [integral_congr_ae hae]
    have hint := intervalIntegral_addCircle_eq_haar
      (fun y : AddCircle T ↦ gx y * toRealLpₗᵢ T f y)
    have hcongr : ∫ y in (0 : ℝ)..T, gx (y : AddCircle T) * toRealLpₗᵢ T f (y : AddCircle T) =
        ∫ y in (0 : ℝ)..T,
          helmholtzGreenKernel T a (x - y) * toRealLpₗᵢ T f (y : AddCircle T) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [helmholtzGreenShiftedCircle_apply]
    rw [← hcongr, hint, ← mul_assoc, inv_mul_cancel₀ hT.out.ne', one_mul]
  have hspec_re := congrArg Complex.re hinner_spec
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.inv_re, Complex.normSq_ofReal,
    Complex.ofReal_im, mul_zero, sub_zero] at hspec_re
  have hinv_re : T / (T * T) = T⁻¹ := by field_simp [hT.out.ne']
  rw [hinv_re] at hspec_re
  exact mul_left_cancel₀ (inv_ne_zero hT.out.ne') (hspec_re.symm.trans hinner_int)

/-- Exact convolution representation of `(1 - a² ∂ₓ²)⁻¹ f` for `f ∈ H^s(ℝ/Tℤ; ℝ)`
with `s > 1 / 2`. -/
theorem toPeriodicFun_helmholtzInv_eq_integral {T a : ℝ} [hT : Fact (0 < T)] (ha : 0 < a)
    {s : ℝ} (hs : 1 / 2 < s) (f : CircleBesselSobolev T s) (x : ℝ) :
    toPeriodicFun T (by linarith : 1 / 2 < s + 2) (helmholtzInv T a s ha.ne' f) x =
      ∫ y in (0 : ℝ)..T, helmholtzGreenKernel T a (x - y) * toPeriodicFun T hs f y := by
  let f₀ := inclusion (by linarith : 0 ≤ s) f
  have hinc : helmholtzInv T a 0 ha.ne' f₀ =
      inclusion (by linarith : (0 : ℝ) + 2 ≤ s + 2) (helmholtzInv T a s ha.ne' f) :=
    (inclusion_helmholtzInv T a ha.ne' (by linarith : 0 ≤ s) f).symm
  rw [← toPeriodicFun_inclusion T (by norm_num : (1 / 2 : ℝ) < 0 + 2)
      (by linarith : (0 : ℝ) + 2 ≤ s + 2) (helmholtzInv T a s ha.ne' f),
    ← hinc, toPeriodicFun_helmholtzInv_Lp_eq_integral ha f₀ x]
  let μ := AddCircle.haarAddCircle (T := T)
  let gx := helmholtzGreenShiftedCircle hT.out a x
  have hae : (fun y : AddCircle T ↦ gx y * toRealLpₗᵢ T f₀ y) =ᵐ[μ]
      (fun y : AddCircle T ↦ gx y * toContinuousMap T hs f y) := by
    have hflp := toRealLpₗᵢ_inclusion_eq_toLp_toContinuousMap T hs f
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)
      (toContinuousMap T hs f)] with y hy
    rw [show f₀ = inclusion (by linarith : 0 ≤ s) f from rfl, hflp, hy]
  have hint : ∫ y : AddCircle T, gx y * toRealLpₗᵢ T f₀ y ∂μ =
      ∫ y : AddCircle T, gx y * toContinuousMap T hs f y ∂μ := integral_congr_ae hae
  have h1 := intervalIntegral_addCircle_eq_haar
    (fun y : AddCircle T ↦ gx y * toRealLpₗᵢ T f₀ y)
  have h2 := intervalIntegral_addCircle_eq_haar
    (fun y : AddCircle T ↦ gx y * toContinuousMap T hs f y)
  have hlhs : ∫ y in (0 : ℝ)..T, gx (y : AddCircle T) * toRealLpₗᵢ T f₀ (y : AddCircle T) =
      ∫ y in (0 : ℝ)..T,
        helmholtzGreenKernel T a (x - y) * toRealLpₗᵢ T f₀ (y : AddCircle T) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [helmholtzGreenShiftedCircle_apply]
  have hrhs : ∫ y in (0 : ℝ)..T, gx (y : AddCircle T) * toContinuousMap T hs f (y : AddCircle T) =
      ∫ y in (0 : ℝ)..T, helmholtzGreenKernel T a (x - y) * toPeriodicFun T hs f y := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [helmholtzGreenShiftedCircle_apply, toPeriodicFun_def]
  rw [← hlhs, h1, hint, ← h2, hrhs]

/-- Positivity preservation for `(1 - a² ∂ₓ²)⁻¹` on `H⁰`: if `0 ≤ f` a.e., then
`(1 - a² ∂ₓ²)⁻¹ f ≥ 0` everywhere. -/
theorem toPeriodicFun_helmholtzInv_Lp_nonneg {T a : ℝ} [hT : Fact (0 < T)] (ha : 0 < a)
    (f : CircleBesselSobolev T 0)
    (hf : ∀ᵐ y ∂AddCircle.haarAddCircle (T := T), 0 ≤ toRealLpₗᵢ T f y) (x : ℝ) :
    0 ≤ toPeriodicFun T (by norm_num : (1 / 2 : ℝ) < 0 + 2) (helmholtzInv T a 0 ha.ne' f) x := by
  rw [toPeriodicFun_helmholtzInv_Lp_eq_integral ha f x,
    intervalIntegral_helmholtzGreenKernel_mul_lp f x]
  refine mul_nonneg hT.out.le (integral_nonneg_of_ae ?_)
  filter_upwards [hf] with y hy
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [helmholtzGreenShiftedCircle_apply]
  exact mul_nonneg (helmholtzGreenKernel_pos hT.out ha _).le hy

/-- Strict positivity preservation for `(1 - a² ∂ₓ²)⁻¹` on `H⁰`: if `0 ≤ f` a.e. and `f ≠ 0`,
then `(1 - a² ∂ₓ²)⁻¹ f > 0` everywhere. -/
theorem toPeriodicFun_helmholtzInv_Lp_pos {T a : ℝ} [hT : Fact (0 < T)] (ha : 0 < a)
    (f : CircleBesselSobolev T 0)
    (hf : ∀ᵐ y ∂AddCircle.haarAddCircle (T := T), 0 ≤ toRealLpₗᵢ T f y)
    (hf0 : f ≠ 0) (x : ℝ) :
    0 < toPeriodicFun T (by norm_num : (1 / 2 : ℝ) < 0 + 2) (helmholtzInv T a 0 ha.ne' f) x := by
  rw [toPeriodicFun_helmholtzInv_Lp_eq_integral ha f x,
    intervalIntegral_helmholtzGreenKernel_mul_lp f x]
  let μ := AddCircle.haarAddCircle (T := T)
  let gx := helmholtzGreenShiftedCircle hT.out a x
  refine mul_pos hT.out ?_
  have hgx_pos (y : AddCircle T) : 0 < gx y := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [helmholtzGreenShiftedCircle_apply]
    exact helmholtzGreenKernel_pos hT.out ha _
  have hnonneg : (0 : AddCircle T → ℝ) ≤ᵐ[μ] fun y ↦ gx y * toRealLpₗᵢ T f y := by
    filter_upwards [hf] with y hy
    exact mul_nonneg (hgx_pos y).le hy
  have hint : Integrable (fun y : AddCircle T ↦ gx y * toRealLpₗᵢ T f y) μ := by
    have hfl1 : Integrable (toRealLpₗᵢ T f) μ := (Lp.memLp _).integrable one_le_two
    have hgbdd : ∀ᵐ y ∂μ, ‖gx y‖ ≤
        Real.cosh (T / (2 * a)) / (2 * a * Real.sinh (T / (2 * a))) := by
      filter_upwards with y
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [helmholtzGreenShiftedCircle_apply,
        Real.norm_of_nonneg (helmholtzGreenKernel_pos hT.out ha _).le]
      exact helmholtzGreenKernel_le hT.out ha _
    exact hfl1.bdd_mul gx.continuous.aestronglyMeasurable hgbdd
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hsupp : Function.support (fun y : AddCircle T ↦ gx y * toRealLpₗᵢ T f y) =
      Function.support (toRealLpₗᵢ T f) := by
    ext y; simp [(hgx_pos y).ne']
  rw [hsupp]
  by_contra hzero
  have hle : μ (Function.support (toRealLpₗᵢ T f)) ≤ 0 := le_of_not_gt hzero
  have hae0 : (toRealLpₗᵢ T f : AddCircle T → ℝ) =ᵐ[μ] (0 : AddCircle T → ℝ) :=
    MeasureTheory.ae_iff.mpr (by simpa [Function.support] using nonpos_iff_eq_zero.mp hle)
  have hlp0 : toRealLpₗᵢ T f = 0 := Lp.ext (hae0.trans (Lp.coeFn_zero ℝ 2 μ).symm)
  exact hf0 ((toRealLpₗᵢ T).injective (hlp0.trans (map_zero _).symm))

/-- Positivity preservation for `(1 - a² ∂ₓ²)⁻¹` on `H^s` (`s > 1 / 2`). -/
theorem toPeriodicFun_helmholtzInv_nonneg {T a : ℝ} [hT : Fact (0 < T)] (ha : 0 < a)
    {s : ℝ} (hs : 1 / 2 < s) (f : CircleBesselSobolev T s)
    (hf : ∀ y : ℝ, 0 ≤ toPeriodicFun T hs f y) (x : ℝ) :
    0 ≤ toPeriodicFun T (by linarith : 1 / 2 < s + 2) (helmholtzInv T a s ha.ne' f) x := by
  rw [toPeriodicFun_helmholtzInv_eq_integral ha hs f x]
  exact intervalIntegral.integral_nonneg hT.out.le fun y _ ↦
    mul_nonneg (helmholtzGreenKernel_pos hT.out ha _).le (hf y)

/-- Strict positivity preservation for `(1 - a² ∂ₓ²)⁻¹` on `H^s` (`s > 1 / 2`) when `0 ≤ f`
and `f` is positive at some point. -/
theorem toPeriodicFun_helmholtzInv_pos {T a : ℝ} [hT : Fact (0 < T)] (ha : 0 < a)
    {s : ℝ} (hs : 1 / 2 < s) (f : CircleBesselSobolev T s)
    (hf : ∀ y : ℝ, 0 ≤ toPeriodicFun T hs f y) (hfpos : ∃ y₀ : ℝ, 0 < toPeriodicFun T hs f y₀)
    (x : ℝ) :
    0 < toPeriodicFun T (by linarith : 1 / 2 < s + 2) (helmholtzInv T a s ha.ne' f) x := by
  let f₀ := inclusion (by linarith : 0 ≤ s) f
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    have hf_eq0 : f = 0 := inclusion_injective (by linarith : 0 ≤ s) (h0.trans (map_zero _).symm)
    obtain ⟨y₀, hy₀⟩ := hfpos
    simp [hf_eq0] at hy₀
  have hae : ∀ᵐ y ∂AddCircle.haarAddCircle (T := T), 0 ≤ toRealLpₗᵢ T f₀ y := by
    have hflp := toRealLpₗᵢ_inclusion_eq_toLp_toContinuousMap T hs f
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := AddCircle.haarAddCircle (T := T))
      (𝕜 := ℝ) (toContinuousMap T hs f)] with z hz
    rw [show f₀ = inclusion (by linarith : 0 ≤ s) f from rfl, hflp, hz]
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [← toPeriodicFun_def]
    exact hf y
  have hpos := toPeriodicFun_helmholtzInv_Lp_pos ha f₀ hae hf₀_ne x
  have hinc : helmholtzInv T a 0 ha.ne' f₀ =
      inclusion (by linarith : (0 : ℝ) + 2 ≤ s + 2) (helmholtzInv T a s ha.ne' f) :=
    (inclusion_helmholtzInv T a ha.ne' (by linarith : 0 ≤ s) f).symm
  rwa [hinc, toPeriodicFun_inclusion] at hpos

/-- Strict positivity preservation for `(1 - a² ∂ₓ²)⁻¹` on `H^s` (`s > 1 / 2`) when `f > 0`. -/
theorem toPeriodicFun_helmholtzInv_pos_of_pos {T a : ℝ} [hT : Fact (0 < T)] (ha : 0 < a)
    {s : ℝ} (hs : 1 / 2 < s) (f : CircleBesselSobolev T s)
    (hf : ∀ y : ℝ, 0 < toPeriodicFun T hs f y) (x : ℝ) :
    0 < toPeriodicFun T (by linarith : 1 / 2 < s + 2) (helmholtzInv T a s ha.ne' f) x :=
  toPeriodicFun_helmholtzInv_pos ha hs f (fun y ↦ (hf y).le) ⟨0, hf 0⟩ x

/-- Pointwise $L^\infty$ bound by the $L^1$ integral for `(1 - a² ∂ₓ²)⁻¹ f` (`f ∈ H⁰`). -/
theorem abs_toPeriodicFun_helmholtzInv_Lp_le_l1 {T a : ℝ} [hT : Fact (0 < T)] (ha : 0 < a)
    (f : CircleBesselSobolev T 0) (x : ℝ) :
    |toPeriodicFun T (by norm_num : (1 / 2 : ℝ) < 0 + 2) (helmholtzInv T a 0 ha.ne' f) x| ≤
      (Real.cosh (T / (2 * a)) / (2 * a * Real.sinh (T / (2 * a)))) *
        ∫ y in (0 : ℝ)..T, |toRealLpₗᵢ T f (y : AddCircle T)| := by
  rw [toPeriodicFun_helmholtzInv_Lp_eq_integral ha f x,
    intervalIntegral_helmholtzGreenKernel_mul_lp f x]
  let μ := AddCircle.haarAddCircle (T := T)
  let gx := helmholtzGreenShiftedCircle hT.out a x
  set M : ℝ := Real.cosh (T / (2 * a)) / (2 * a * Real.sinh (T / (2 * a)))
  have h2 : ∫ y in (0 : ℝ)..T, |toRealLpₗᵢ T f (y : AddCircle T)| =
      T * ∫ y : AddCircle T, |toRealLpₗᵢ T f y| ∂μ :=
    intervalIntegral_addCircle_eq_haar (fun y : AddCircle T ↦ |toRealLpₗᵢ T f y|)
  rw [h2, abs_mul, abs_of_pos hT.out]
  have hfl1 : Integrable (fun y : AddCircle T ↦ |toRealLpₗᵢ T f y|) μ :=
    ((Lp.memLp _).integrable one_le_two).abs
  have hnorm : |∫ y : AddCircle T, gx y * toRealLpₗᵢ T f y ∂μ| ≤
      ∫ y : AddCircle T, M * |toRealLpₗᵢ T f y| ∂μ := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ y : AddCircle T, gx y * toRealLpₗᵢ T f y ∂μ‖
        ≤ ∫ y : AddCircle T, ‖gx y * toRealLpₗᵢ T f y‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : AddCircle T, M * |toRealLpₗᵢ T f y| ∂μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hfl1.const_mul M) (Filter.Eventually.of_forall fun y ↦ ?_)
          obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, helmholtzGreenShiftedCircle_apply,
            abs_of_pos (helmholtzGreenKernel_pos hT.out ha _)]
          exact mul_le_mul_of_nonneg_right (helmholtzGreenKernel_le hT.out ha _) (abs_nonneg _)
  rw [integral_const_mul] at hnorm
  calc T * |∫ y : AddCircle T, gx y * toRealLpₗᵢ T f y ∂μ|
      ≤ T * (M * ∫ y : AddCircle T, |toRealLpₗᵢ T f y| ∂μ) :=
        mul_le_mul_of_nonneg_left hnorm hT.out.le
    _ = M * (T * ∫ y : AddCircle T, |toRealLpₗᵢ T f y| ∂μ) := by ring

/-- Pointwise $L^\infty$ bound by the $L^1$ integral for `(1 - a² ∂ₓ²)⁻¹ f`
(`f ∈ H^s`, `s > 1 / 2`). -/
theorem abs_toPeriodicFun_helmholtzInv_le_l1 {T a : ℝ} [hT : Fact (0 < T)] (ha : 0 < a)
    {s : ℝ} (hs : 1 / 2 < s) (f : CircleBesselSobolev T s) (x : ℝ) :
    |toPeriodicFun T (by linarith : 1 / 2 < s + 2) (helmholtzInv T a s ha.ne' f) x| ≤
      (Real.cosh (T / (2 * a)) / (2 * a * Real.sinh (T / (2 * a)))) *
        ∫ y in (0 : ℝ)..T, |toPeriodicFun T hs f y| := by
  rw [toPeriodicFun_helmholtzInv_eq_integral ha hs f x]
  set M : ℝ := Real.cosh (T / (2 * a)) / (2 * a * Real.sinh (T / (2 * a)))
  have hfcont : Continuous (fun y : ℝ ↦ |toPeriodicFun T hs f y|) :=
    (continuous_toPeriodicFun T hs f).abs
  have hprodcont : Continuous (fun y : ℝ ↦
      |helmholtzGreenKernel T a (x - y) * toPeriodicFun T hs f y|) :=
    (((continuous_helmholtzGreenKernel hT.out a).comp
      (continuous_const.sub continuous_id)).mul (continuous_toPeriodicFun T hs f)).abs
  calc |∫ y in (0 : ℝ)..T, helmholtzGreenKernel T a (x - y) * toPeriodicFun T hs f y|
      ≤ ∫ y in (0 : ℝ)..T, |helmholtzGreenKernel T a (x - y) * toPeriodicFun T hs f y| :=
        intervalIntegral.abs_integral_le_integral_abs hT.out.le
    _ ≤ ∫ y in (0 : ℝ)..T, M * |toPeriodicFun T hs f y| := by
        refine intervalIntegral.integral_mono_on hT.out.le (hprodcont.intervalIntegrable 0 T)
          ((hfcont.const_mul M).intervalIntegrable 0 T) fun y _ ↦ ?_
        rw [abs_mul, abs_of_pos (helmholtzGreenKernel_pos hT.out ha _)]
        exact mul_le_mul_of_nonneg_right (helmholtzGreenKernel_le hT.out ha _) (abs_nonneg _)
    _ = M * ∫ y in (0 : ℝ)..T, |toPeriodicFun T hs f y| := intervalIntegral.integral_const_mul _ _

/-- Pointwise $L^\infty$ bound by the $L^2$ norm for `(1 - a² ∂ₓ²)⁻¹ f` (`f ∈ H⁰`). -/
theorem abs_toPeriodicFun_helmholtzInv_Lp_le_l2 {T a : ℝ} [hT : Fact (0 < T)] (ha : 0 < a)
    (f : CircleBesselSobolev T 0) (x : ℝ) :
    |toPeriodicFun T (by norm_num : (1 / 2 : ℝ) < 0 + 2) (helmholtzInv T a 0 ha.ne' f) x| ≤
      √(∫ y in (0 : ℝ)..T, helmholtzGreenKernel T a y ^ 2) * √T * ‖f‖ := by
  rw [toPeriodicFun_helmholtzInv_Lp_eq_integral ha f x]
  let μ := AddCircle.haarAddCircle (T := T)
  let gx := helmholtzGreenShiftedCircle hT.out a x
  let gxLp : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ gx
  have h1 : ∫ y in (0 : ℝ)..T,
        helmholtzGreenKernel T a (x - y) * toRealLpₗᵢ T f (y : AddCircle T) =
      T * ⟪gxLp, toRealLpₗᵢ T f⟫_ℝ := by
    have hae : (fun y : AddCircle T ↦ gxLp y * toRealLpₗᵢ T f y) =ᵐ[μ]
        (fun y : AddCircle T ↦ gx y * toRealLpₗᵢ T f y) := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) gx] with y hy
      rw [hy]
    rw [MeasureTheory.L2.inner_def]
    have hcomm : (∫ y : AddCircle T, inner ℝ (gxLp y) (toRealLpₗᵢ T f y) ∂μ) =
        ∫ y : AddCircle T, gx y * toRealLpₗᵢ T f y ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with y hy
      simpa [mul_comm] using hy
    rw [hcomm, ← intervalIntegral_addCircle_eq_haar
      (fun y : AddCircle T ↦ gx y * toRealLpₗᵢ T f y)]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [helmholtzGreenShiftedCircle_apply]
  have hgx_norm_sq : ‖gxLp‖ ^ 2 = T⁻¹ * ∫ y in (0 : ℝ)..T, helmholtzGreenKernel T a y ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have hae : (fun y : AddCircle T ↦ inner ℝ (gxLp y) (gxLp y)) =ᵐ[μ]
        (fun y : AddCircle T ↦ gx y ^ 2) := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) gx] with y hy
      simpa [gxLp, sq] using congrArg (fun z : ℝ ↦ z * z) hy
    rw [integral_congr_ae hae]
    have hshift : ∫ y in (0 : ℝ)..T, gx (y : AddCircle T) ^ 2 =
        ∫ y in (0 : ℝ)..T, helmholtzGreenKernel T a y ^ 2 := by
      have hcongr : ∫ y in (0 : ℝ)..T, gx (y : AddCircle T) ^ 2 =
          ∫ y in (0 : ℝ)..T, helmholtzGreenKernel T a (x - y) ^ 2 := by
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        rw [helmholtzGreenShiftedCircle_apply]
      rw [hcongr]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ helmholtzGreenKernel T a u ^ 2) x (a := 0) (b := T)
      simp only [sub_zero] at hsub
      rw [hsub]
      have hper : Function.Periodic (fun u : ℝ ↦ helmholtzGreenKernel T a u ^ 2) T := fun u ↦ by
        simp only [(periodic_helmholtzGreenKernel T a) u]
      simpa only [sub_add_cancel, zero_add] using hper.intervalIntegral_add_eq (x - T) 0
    have hint := intervalIntegral_addCircle_eq_haar (fun y : AddCircle T ↦ gx y ^ 2)
    rw [hshift] at hint
    have hmul := congrArg (fun z : ℝ ↦ T⁻¹ * z) hint
    rw [← mul_assoc, inv_mul_cancel₀ hT.out.ne', one_mul] at hmul
    exact hmul.symm
  have hgx_norm : ‖gxLp‖ = √(T⁻¹ * ∫ y in (0 : ℝ)..T, helmholtzGreenKernel T a y ^ 2) := by
    rw [← hgx_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [h1, abs_mul, abs_of_pos hT.out]
  calc T * |⟪gxLp, toRealLpₗᵢ T f⟫_ℝ|
      ≤ T * (‖gxLp‖ * ‖toRealLpₗᵢ T f‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hT.out.le
    _ = T * (√(T⁻¹ * ∫ y in (0 : ℝ)..T, helmholtzGreenKernel T a y ^ 2) * ‖f‖) := by
        rw [hgx_norm, (toRealLpₗᵢ T).norm_map]
    _ = (T * √(T⁻¹)) * √(∫ y in (0 : ℝ)..T, helmholtzGreenKernel T a y ^ 2) * ‖f‖ := by
        rw [Real.sqrt_mul (inv_nonneg.2 hT.out.le)]; ring
    _ = √(∫ y in (0 : ℝ)..T, helmholtzGreenKernel T a y ^ 2) * √T * ‖f‖ := by
        have hTsqrt : T * √(T⁻¹) = √T := by
          rw [Real.sqrt_inv, ← div_eq_mul_inv, div_eq_iff (Real.sqrt_ne_zero'.2 hT.out),
            Real.mul_self_sqrt hT.out.le]
        rw [hTsqrt, mul_comm (√T)]

/-- Pointwise $L^\infty$ bound by the $H^s$ norm (`0 ≤ s`) via the $L^2$ norm of
the Green kernel. -/
theorem abs_toPeriodicFun_helmholtzInv_le_l2 {T a : ℝ} [hT : Fact (0 < T)] (ha : 0 < a)
    {s : ℝ} (hs : 0 ≤ s) (f : CircleBesselSobolev T s) (x : ℝ) :
    |toPeriodicFun T (by linarith : 1 / 2 < s + 2) (helmholtzInv T a s ha.ne' f) x| ≤
      √(∫ y in (0 : ℝ)..T, helmholtzGreenKernel T a y ^ 2) * √T * ‖f‖ := by
  let f₀ := inclusion hs f
  have hinc : helmholtzInv T a 0 ha.ne' f₀ =
      inclusion (by linarith : (0 : ℝ) + 2 ≤ s + 2) (helmholtzInv T a s ha.ne' f) :=
    (inclusion_helmholtzInv T a ha.ne' hs f).symm
  rw [← toPeriodicFun_inclusion T (by norm_num : (1 / 2 : ℝ) < 0 + 2)
      (by linarith : (0 : ℝ) + 2 ≤ s + 2) (helmholtzInv T a s ha.ne' f), ← hinc]
  have hle := abs_toPeriodicFun_helmholtzInv_Lp_le_l2 ha f₀ x
  have hnorm : ‖f₀‖ ≤ ‖f‖ := norm_inclusion_le hs f
  have hsqrt : 0 ≤ √(∫ y in (0 : ℝ)..T, helmholtzGreenKernel T a y ^ 2) * √T := by positivity
  exact hle.trans (mul_le_mul_of_nonneg_left hnorm hsqrt)

/-- Explicit unit-period $L^\infty$-by-$H^s$ bound at `T = 1, a = 1` (`0 ≤ s`). -/
theorem abs_toPeriodicFun_helmholtzInv_one_le_l2 {s : ℝ} (hs : 0 ≤ s)
    (f : CircleBesselSobolev 1 s) (x : ℝ) :
    |toPeriodicFun 1 (by linarith : 1 / 2 < s + 2) (helmholtzInv 1 1 s one_ne_zero f) x| ≤
      (√((Real.exp 1 ^ 2 + 2 * Real.exp 1 - 1) /
        (Real.exp 1 ^ 2 - 2 * Real.exp 1 + 1)) / 2) * ‖f‖ := by
  have h := abs_toPeriodicFun_helmholtzInv_le_l2 zero_lt_one hs f x
  have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hnum : 0 ≤ Real.exp 1 ^ 2 + 2 * Real.exp 1 - 1 := by nlinarith
  have hden : 0 ≤ Real.exp 1 ^ 2 - 2 * Real.exp 1 + 1 := by nlinarith
  rw [Real.sqrt_one, mul_one, integral_sq_helmholtzGreenKernel_one,
    Real.sqrt_div (div_nonneg hnum hden), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq zero_le_two] at h
  exact h

end ConvolutionAndBounds

end PeriodicBessel
