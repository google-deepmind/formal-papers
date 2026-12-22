module

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.EntropyScaling
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Modal Polynomial Bases, Weighted Vandermonde–QR, and Pointwise Positivity Limiters

Reusable Layer 3 infrastructure for modal discontinuous Galerkin (DG) methods on reference and
physical elements: volume-normalized continuous and discrete $L^2$ inner products and cell-average
modal recovery, bivariate total-degree ($P_p$) versus tensor-degree ($Q_p$) dimension formulas and
the $[0, 1]^2$ orthonormal $P_1$ modal basis, quadrature-weighted Vandermonde–QR modal
orthonormalization with constant-mode preservation and chain-rule gradient transformations, and
Zhang–Shu pointwise positivity-preserving scaling limiters for concave functionals.

## Main declarations

* `normalizedL2Inner`, `normalizedL2Inner_comm`, `normalizedL2Inner_add_left`,
  `normalizedL2Inner_add_right`, `normalizedL2Inner_smul_left`, `normalizedL2Inner_smul_right`,
  `normalizedL2Inner_self_nonneg`, `normalizedL2Inner_const_one`,
  `abs_eq_inv_sqrt_of_unnormalized_unit`, `modalExpansion`, `modalExpansion_zero`,
  `modalExpansion_add`, `modalExpansion_smul`, `modalExpansion_pi_apply`,
  `setAverage_modalExpansion_eq`, `discreteNormalizedInner`, `discreteNormalizedInner_comm`,
  `discreteNormalizedInner_add_left`, `discreteNormalizedInner_add_right`,
  `discreteNormalizedInner_smul_left`, `discreteNormalizedInner_smul_right`,
  `discreteNormalizedInner_self_nonneg`, `discreteNormalizedInner_const_one`,
  `discreteNormalizedInner_eq_normalizedL2Inner`.
* `finrank_restrictTotalDegree_fin2`, `finrank_restrictDegree_fin2`,
  `finrank_restrictTotalDegree_fin2_lt_restrictDegree_fin2`, `unitSqBasis`, `unitSqMvBasis`,
  `intervalIntegral_unitSqBasis_mul`, `linearIndependent_unitSqBasis`,
  `linearIndependent_unitSqMvBasis`, `unitSqRestrictTotalDegreeBasis`.
* `vandermondeMatrix`, `sqrtWeightDiag`, `invSqrtWeightDiag`, `invSqrtWeightDiag_mul_eq_mul_inv`,
  `transpose_mul_diagonal_mul_eq_one`, `sum_weight_mul_nodalModal_eq_ite`,
  `vandermonde_qr_diag_const_eq_one`, `vandermonde_qr_const_mode_eq_one`,
  `exists_weighted_vandermonde_qr`, `qrModalBasis`, `vandermondeMatrix_qrModalBasis`,
  `vandermondeMatrix_qrModalBasis_eq_nodal`, `bboxMap`, `bboxMap_mem_Icc`,
  `derivX_qrModalBasis_bboxMap`, `derivY_qrModalBasis_bboxMap`,
  `derivX_qrModalBasis_bboxMap_of_mem_Icc`, `derivY_qrModalBasis_bboxMap_of_mem_Icc`.
* `singlePositivityParam`, `pointwisePositivityParam`, `pointwisePositivityParam_mem_Icc`,
  `entropyScalingPath_pointwisePositivityParam_mem`, `le_pointwisePositivity_entropyScalingPath`,
  `setAverage_entropyScalingPath_pointwisePositivityParam`,
  `pointwisePositivityParam_eq_one_of_forall_le`, `pointwisePositivityLimiter_spec`,
  `pointwisePositivityParam_witness_fin2`, `pointwisePositivityParam_unactivated_witness_fin2`,
  `pointwisePositivityParam_nonconcave_counterexample`, `vandermonde_qr_witness_fin2`.

## References

* Andrew Giuliani, *A two-dimensional stabilized discontinuous Galerkin method on curvilinear
  embedded boundary grids*, arXiv:2102.01857 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix

namespace NumericalAnalysis.DiscontinuousGalerkin

/-! ### 1. Volume-normalized continuous and discrete $L^2$ inner products -/

section NormalizedInner
variable {X : Type*} [MeasurableSpace X]

/-- Volume-normalized continuous $L^2$ inner product `(μ.real K)⁻¹ * ∫ x in K, f x * g x ∂μ`. -/
noncomputable def normalizedL2Inner (μ : Measure X) (K : Set X) (f g : X → ℝ) : ℝ :=
  (μ.real K)⁻¹ * ∫ x in K, f x * g x ∂μ

theorem normalizedL2Inner_def (μ : Measure X) (K : Set X) :
    normalizedL2Inner μ K = fun f g ↦ (μ.real K)⁻¹ * ∫ x in K, f x * g x ∂μ := rfl

@[simp, grind =] theorem normalizedL2Inner_apply (μ : Measure X) (K : Set X) (f g : X → ℝ) :
    normalizedL2Inner μ K f g = (μ.real K)⁻¹ * ∫ x in K, f x * g x ∂μ := rfl

/-- `normalizedL2Inner` coincides with the set average `⨍ x in K, f x * g x ∂μ`. -/
theorem normalizedL2Inner_eq_setAverage (μ : Measure X) (K : Set X) (f g : X → ℝ) :
    normalizedL2Inner μ K f g = ⨍ x in K, f x * g x ∂μ := by
  rw [setAverage_eq, smul_eq_mul, normalizedL2Inner_apply]

/-- Symmetry of the volume-normalized continuous $L^2$ inner product. -/
theorem normalizedL2Inner_comm (μ : Measure X) (K : Set X) (f g : X → ℝ) :
    normalizedL2Inner μ K f g = normalizedL2Inner μ K g f := by
  simp only [normalizedL2Inner_apply, mul_comm]

/-- Left scalar linearity of `normalizedL2Inner`. -/
theorem normalizedL2Inner_smul_left (μ : Measure X) (K : Set X) (a : ℝ) (f g : X → ℝ) :
    normalizedL2Inner μ K (fun x ↦ a * f x) g = a * normalizedL2Inner μ K f g := by
  simp only [normalizedL2Inner_apply, mul_assoc, integral_const_mul]; ring

/-- Right scalar linearity of `normalizedL2Inner`. -/
theorem normalizedL2Inner_smul_right (μ : Measure X) (K : Set X) (a : ℝ) (f g : X → ℝ) :
    normalizedL2Inner μ K f (fun x ↦ a * g x) = a * normalizedL2Inner μ K f g := by
  rw [normalizedL2Inner_comm, normalizedL2Inner_smul_left, normalizedL2Inner_comm]

/-- Left additivity of `normalizedL2Inner` for integrable products on `K`. -/
theorem normalizedL2Inner_add_left {μ : Measure X} {K : Set X} {f₁ f₂ g : X → ℝ}
    (hf₁ : IntegrableOn (fun x ↦ f₁ x * g x) K μ) (hf₂ : IntegrableOn (fun x ↦ f₂ x * g x) K μ) :
    normalizedL2Inner μ K (fun x ↦ f₁ x + f₂ x) g =
      normalizedL2Inner μ K f₁ g + normalizedL2Inner μ K f₂ g := by
  simp only [normalizedL2Inner_apply, add_mul]; rw [integral_add hf₁ hf₂, mul_add]

/-- Right additivity of `normalizedL2Inner` for integrable products on `K`. -/
theorem normalizedL2Inner_add_right {μ : Measure X} {K : Set X} {f g₁ g₂ : X → ℝ}
    (hg₁ : IntegrableOn (fun x ↦ f x * g₁ x) K μ) (hg₂ : IntegrableOn (fun x ↦ f x * g₂ x) K μ) :
    normalizedL2Inner μ K f (fun x ↦ g₁ x + g₂ x) =
      normalizedL2Inner μ K f g₁ + normalizedL2Inner μ K f g₂ := by
  simp only [normalizedL2Inner_apply, mul_add]; rw [integral_add hg₁ hg₂, mul_add]

/-- Self-nonnegativity `0 ≤ normalizedL2Inner μ K f f`. -/
theorem normalizedL2Inner_self_nonneg (μ : Measure X) (K : Set X) (f : X → ℝ) :
    0 ≤ normalizedL2Inner μ K f f :=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (integral_nonneg fun x ↦ mul_self_nonneg (f x))

/-- Under volume normalization, `1` has unit norm on every cell `K` with `0 < μ.real K`. -/
theorem normalizedL2Inner_const_one {μ : Measure X} {K : Set X} (hK : 0 < μ.real K) :
    normalizedL2Inner μ K (fun _ ↦ 1) (fun _ ↦ 1) = 1 := by
  simp only [normalizedL2Inner_apply, mul_one, setIntegral_const, smul_eq_mul]
  exact inv_mul_cancel₀ hK.ne'

/-- Under the unnormalized $L^2$ integral on `K` (`0 < μ.real K`), `∫ _ in K, c ^ 2 ∂μ = 1` iff
`|c| = (Real.sqrt (μ.real K))⁻¹`. -/
theorem abs_eq_inv_sqrt_of_unnormalized_unit {μ : Measure X} {K : Set X} (hK : 0 < μ.real K)
    (c : ℝ) : (∫ _ in K, c ^ 2 ∂μ = 1) ↔ |c| = (Real.sqrt (μ.real K))⁻¹ := by
  rw [setIntegral_const, smul_eq_mul]
  set s := Real.sqrt (μ.real K)
  have hs : 0 < s := Real.sqrt_pos.mpr hK
  rw [show μ.real K * c ^ 2 = (s * |c|) ^ 2 by rw [mul_pow, Real.sq_sqrt hK.le, sq_abs]]
  refine ⟨fun h ↦ eq_inv_of_mul_eq_one_right ?_,
    fun h ↦ by rw [h, mul_inv_cancel₀ hs.ne', one_pow]⟩
  have hnn : 0 ≤ s * |c| := mul_nonneg hs.le (abs_nonneg c)
  nlinarith
end NormalizedInner

section ModalExpansion
/-- Modal basis expansion `x ↦ ∑ k, φ k x • c k` with scalar modes `φ` and coefficients `c`. -/
def modalExpansion {ι X E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (φ : ι → X → ℝ) (c : ι → E) (x : X) : E := ∑ k, φ k x • c k

theorem modalExpansion_def {ι X E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (φ : ι → X → ℝ) (c : ι → E) : modalExpansion φ c = fun x ↦ ∑ k, φ k x • c k := rfl

@[simp, grind =] theorem modalExpansion_apply {ι X E : Type*} [Fintype ι] [AddCommMonoid E]
    [Module ℝ E] (φ : ι → X → ℝ) (c : ι → E) (x : X) :
    modalExpansion φ c x = ∑ k, φ k x • c k := rfl

/-- Zero modal coefficients yield the zero expansion. -/
theorem modalExpansion_zero {ι X E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (φ : ι → X → ℝ) : modalExpansion φ (0 : ι → E) = 0 := by
  ext x; simp

/-- Additivity of `modalExpansion` in the modal coefficient vector. -/
theorem modalExpansion_add {ι X E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (φ : ι → X → ℝ) (c₁ c₂ : ι → E) :
    modalExpansion φ (c₁ + c₂) = modalExpansion φ c₁ + modalExpansion φ c₂ := by
  ext x; simp [smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `modalExpansion` in the modal coefficient vector. -/
theorem modalExpansion_smul {ι X E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (φ : ι → X → ℝ) (a : ℝ) (c : ι → E) :
    modalExpansion φ (a • c) = a • modalExpansion φ c := by
  ext x; simp only [modalExpansion_apply, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ smul_comm (φ k x) a (c k)

/-- Componentwise evaluation of a `Pi`-valued `modalExpansion`. -/
theorem modalExpansion_pi_apply {ι X α : Type*} {E : α → Type*} [Fintype ι]
    [∀ a, AddCommMonoid (E a)] [∀ a, Module ℝ (E a)]
    (φ : ι → X → ℝ) (c : ι → ∀ a, E a) (x : X) (a : α) :
    modalExpansion φ c x a = modalExpansion φ (fun k ↦ c k a) x := by
  simp [modalExpansion_apply, Finset.sum_apply]

/-- **Cell-average recovery for volume-normalized modal bases**: in a real Banach space `E`, if
`φ k₀ = 1` on `K` and every `k ≠ k₀` is orthogonal to `1` in `normalizedL2Inner μ K`, then
`⨍ x in K, modalExpansion φ c x ∂μ = c k₀`. -/
theorem setAverage_modalExpansion_eq {ι X E : Type*} [Fintype ι] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure X} {K : Set X}
    {φ : ι → X → ℝ} {c : ι → E} {k₀ : ι} (hK : 0 < μ.real K) (hK_meas : MeasurableSet K)
    (hφ_int : ∀ k, IntegrableOn (φ k) K μ) (hφ₀ : EqOn (φ k₀) (fun _ ↦ 1) K)
    (horth : ∀ k, k ≠ k₀ → normalizedL2Inner μ K (φ k) (fun _ ↦ 1) = 0) :
    ⨍ x in K, modalExpansion φ c x ∂μ = c k₀ := by
  rw [setAverage_eq]; simp only [modalExpansion_apply]
  rw [integral_finsetSum Finset.univ fun k _ ↦ (hφ_int k).smul_const (c k)]
  simp_rw [integral_smul_const]; rw [Finset.sum_eq_single k₀]
  · rw [setIntegral_congr_fun hK_meas hφ₀, setIntegral_const, smul_eq_mul, mul_one, smul_smul,
      inv_mul_cancel₀ hK.ne', one_smul]
  · intro k _ hk
    have h0 := horth k hk
    simp only [normalizedL2Inner_apply, mul_one, mul_eq_zero, inv_eq_zero, hK.ne', false_or] at h0
    rw [h0, zero_smul]
  · intro hk₀; exact False.elim (hk₀ (Finset.mem_univ k₀))
end ModalExpansion

section DiscreteNormalizedInner
variable {Q X : Type*} [Fintype Q]

/-- Discrete quadrature approximation `vol⁻¹ * ∑ q, w q * f (pts q) * g (pts q)` to the
volume-normalized $L^2$ inner product over a cell of volume `vol`. -/
noncomputable def discreteNormalizedInner (vol : ℝ) (w : Q → ℝ) (pts : Q → X)
    (f g : X → ℝ) : ℝ := vol⁻¹ * ∑ q, w q * f (pts q) * g (pts q)

theorem discreteNormalizedInner_def (vol : ℝ) (w : Q → ℝ) (pts : Q → X) :
    discreteNormalizedInner vol w pts =
      fun f g ↦ vol⁻¹ * ∑ q, w q * f (pts q) * g (pts q) := rfl

@[simp, grind =] theorem discreteNormalizedInner_apply (vol : ℝ) (w : Q → ℝ) (pts : Q → X)
    (f g : X → ℝ) :
    discreteNormalizedInner vol w pts f g = vol⁻¹ * ∑ q, w q * f (pts q) * g (pts q) := rfl

/-- Symmetry of `discreteNormalizedInner`. -/
theorem discreteNormalizedInner_comm (vol : ℝ) (w : Q → ℝ) (pts : Q → X) (f g : X → ℝ) :
    discreteNormalizedInner vol w pts f g = discreteNormalizedInner vol w pts g f :=
  congrArg (vol⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Left additivity of `discreteNormalizedInner`. -/
theorem discreteNormalizedInner_add_left (vol : ℝ) (w : Q → ℝ) (pts : Q → X) (f₁ f₂ g : X → ℝ) :
    discreteNormalizedInner vol w pts (fun x ↦ f₁ x + f₂ x) g =
      discreteNormalizedInner vol w pts f₁ g + discreteNormalizedInner vol w pts f₂ g := by
  simp only [discreteNormalizedInner_apply, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg (vol⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Right additivity of `discreteNormalizedInner`. -/
theorem discreteNormalizedInner_add_right (vol : ℝ) (w : Q → ℝ) (pts : Q → X) (f g₁ g₂ : X → ℝ) :
    discreteNormalizedInner vol w pts f (fun x ↦ g₁ x + g₂ x) =
      discreteNormalizedInner vol w pts f g₁ + discreteNormalizedInner vol w pts f g₂ := by
  rw [discreteNormalizedInner_comm, discreteNormalizedInner_add_left,
    discreteNormalizedInner_comm vol w pts g₁, discreteNormalizedInner_comm vol w pts g₂]

/-- Left scalar linearity of `discreteNormalizedInner`. -/
theorem discreteNormalizedInner_smul_left (vol : ℝ) (w : Q → ℝ) (pts : Q → X) (a : ℝ)
    (f g : X → ℝ) :
    discreteNormalizedInner vol w pts (fun x ↦ a * f x) g =
      a * discreteNormalizedInner vol w pts f g := by
  simp only [discreteNormalizedInner_apply]
  calc vol⁻¹ * ∑ q, w q * (a * f (pts q)) * g (pts q)
      = vol⁻¹ * ∑ q, a * (w q * f (pts q) * g (pts q)) :=
        congrArg (vol⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    _ = a * (vol⁻¹ * ∑ q, w q * f (pts q) * g (pts q)) := by rw [← Finset.mul_sum]; ring

/-- Right scalar linearity of `discreteNormalizedInner`. -/
theorem discreteNormalizedInner_smul_right (vol : ℝ) (w : Q → ℝ) (pts : Q → X) (a : ℝ)
    (f g : X → ℝ) :
    discreteNormalizedInner vol w pts f (fun x ↦ a * g x) =
      a * discreteNormalizedInner vol w pts f g := by
  rw [discreteNormalizedInner_comm, discreteNormalizedInner_smul_left, discreteNormalizedInner_comm]

/-- Self-nonnegativity of `discreteNormalizedInner` for nonnegative volume and weights. -/
theorem discreteNormalizedInner_self_nonneg {vol : ℝ} {w : Q → ℝ} (hvol : 0 ≤ vol)
    (hw : ∀ q, 0 ≤ w q) (pts : Q → X) (f : X → ℝ) :
    0 ≤ discreteNormalizedInner vol w pts f f := by
  refine mul_nonneg (inv_nonneg.mpr hvol) (Finset.sum_nonneg fun q _ ↦ ?_)
  rw [mul_assoc]; exact mul_nonneg (hw q) (mul_self_nonneg (f (pts q)))

/-- When `0 < vol` and `∑ q, w q = vol`, the constant function `1` has unit discrete norm. -/
theorem discreteNormalizedInner_const_one {vol : ℝ} {w : Q → ℝ} (hvol : 0 < vol)
    (hw : ∑ q, w q = vol) (pts : Q → X) :
    discreteNormalizedInner vol w pts (fun _ ↦ 1) (fun _ ↦ 1) = 1 := by
  simp only [discreteNormalizedInner_apply, mul_one, hw]; exact inv_mul_cancel₀ hvol.ne'

/-- Under quadrature exactness on `f * g`, `discreteNormalizedInner` equals `normalizedL2Inner`. -/
theorem discreteNormalizedInner_eq_normalizedL2Inner [MeasurableSpace X] {μ : Measure X}
    {K : Set X} {w : Q → ℝ} {pts : Q → X} {f g : X → ℝ}
    (hexact : ∑ q, w q * (f (pts q) * g (pts q)) = ∫ x in K, f x * g x ∂μ) :
    discreteNormalizedInner (μ.real K) w pts f g = normalizedL2Inner μ K f g := by
  simp only [discreteNormalizedInner_apply, normalizedL2Inner_apply, mul_assoc, hexact]
end DiscreteNormalizedInner

/-! ### 2. Bivariate polynomial space dimensions and $[0, 1]^2$ orthonormal $P_1$ basis -/

section BivariatePolynomials
/-- The real bivariate total-degree space $P_p$ (`MvPolynomial.restrictTotalDegree (Fin 2) ℝ p`)
has dimension `(p + 1) * (p + 2) / 2`. -/
theorem finrank_restrictTotalDegree_fin2 (p : ℕ) :
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ p) = (p + 1) * (p + 2) / 2 := by
  rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin, Nat.choose_two_right]
  simp [Nat.mul_comm]

/-- The real bivariate tensor-product space $Q_p$ (`MvPolynomial.restrictDegree (Fin 2) ℝ p`) has
dimension `(p + 1) ^ 2`. -/
theorem finrank_restrictDegree_fin2 (p : ℕ) :
    Module.finrank ℝ (MvPolynomial.restrictDegree (Fin 2) ℝ p) = (p + 1) ^ 2 := by
  let s : Set (Fin 2 →₀ ℕ) := {n | ∀ i, n i ≤ p}
  change Module.finrank ℝ (MvPolynomial.restrictSupport ℝ s) = (p + 1) ^ 2
  rw [Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport ℝ s)]
  let e : s ≃ Fin (p + 1) × Fin (p + 1) :=
    { toFun := fun n ↦ (⟨n.val 0, Nat.lt_succ_of_le (n.property 0)⟩, ⟨n.val 1, Nat.lt_succ_of_le
        (n.property 1)⟩)
      invFun := fun ab ↦ ⟨Finsupp.single 0 ab.1.val + Finsupp.single 1 ab.2.val,
        fun i ↦ by fin_cases i <;> simp <;> omega⟩
      left_inv := fun n ↦ Subtype.ext <| Finsupp.ext fun i ↦ by fin_cases i <;> simp
      right_inv := fun ab ↦ by ext <;> simp }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fin, sq]

/-- For `p ≥ 1`, $\dim P_p < \dim Q_p$ in two variables. -/
theorem finrank_restrictTotalDegree_fin2_lt_restrictDegree_fin2 {p : ℕ} (hp : 1 ≤ p) :
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ p) <
      Module.finrank ℝ (MvPolynomial.restrictDegree (Fin 2) ℝ p) := by
  rw [finrank_restrictTotalDegree_fin2, finrank_restrictDegree_fin2, sq]
  exact Nat.div_lt_of_lt_mul (by nlinarith)

/-- Orthonormal $P_1$ modal basis on $[0, 1]^2$: $P_0 = 1$, $P_1(\xi, \eta) = 2\sqrt{3}(\xi - 1/2)$,
and $P_2(\xi, \eta) = 2\sqrt{3}(\eta - 1/2)$. -/
noncomputable def unitSqBasis (k : Fin 3) (y : Fin 2 → ℝ) : ℝ :=
  match k with
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 * Real.sqrt 3 * (y 0 - 1 / 2)
  | ⟨_ + 2, _⟩ => 2 * Real.sqrt 3 * (y 1 - 1 / 2)

theorem unitSqBasis_def (k : Fin 3) (y : Fin 2 → ℝ) :
    unitSqBasis k y = match k with
      | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 * Real.sqrt 3 * (y 0 - 1 / 2)
      | ⟨_ + 2, _⟩ => 2 * Real.sqrt 3 * (y 1 - 1 / 2) := rfl

@[simp, grind =] theorem unitSqBasis_zero (y : Fin 2 → ℝ) : unitSqBasis 0 y = 1 := rfl

@[simp, grind =] theorem unitSqBasis_one (y : Fin 2 → ℝ) :
    unitSqBasis 1 y = 2 * Real.sqrt 3 * (y 0 - 1 / 2) := rfl

@[simp, grind =] theorem unitSqBasis_two (y : Fin 2 → ℝ) :
    unitSqBasis 2 y = 2 * Real.sqrt 3 * (y 1 - 1 / 2) := rfl

/-- Formal `MvPolynomial (Fin 2) ℝ` lifts of the $[0, 1]^2$ orthonormal $P_1$ basis. -/
noncomputable def unitSqMvBasis (k : Fin 3) : MvPolynomial (Fin 2) ℝ :=
  match k with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => MvPolynomial.C (2 * Real.sqrt 3) * (MvPolynomial.X 0 - MvPolynomial.C (1 / 2))
  | ⟨_ + 2, _⟩ => MvPolynomial.C (2 * Real.sqrt 3) * (MvPolynomial.X 1 - MvPolynomial.C (1 / 2))

theorem unitSqMvBasis_def (k : Fin 3) :
    unitSqMvBasis k = match k with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => MvPolynomial.C (2 * Real.sqrt 3) * (MvPolynomial.X 0 - MvPolynomial.C (1 / 2))
      | ⟨_ + 2, _⟩ =>
          MvPolynomial.C (2 * Real.sqrt 3) * (MvPolynomial.X 1 - MvPolynomial.C (1 / 2)) := rfl

@[simp, grind =] theorem unitSqMvBasis_zero : unitSqMvBasis 0 = 1 := rfl

@[simp, grind =] theorem unitSqMvBasis_one : unitSqMvBasis 1 =
    MvPolynomial.C (2 * Real.sqrt 3) * (MvPolynomial.X 0 - MvPolynomial.C (1 / 2)) := rfl

@[simp, grind =] theorem unitSqMvBasis_two : unitSqMvBasis 2 =
    MvPolynomial.C (2 * Real.sqrt 3) * (MvPolynomial.X 1 - MvPolynomial.C (1 / 2)) := rfl

/-- Evaluating `unitSqMvBasis k` at `y : Fin 2 → ℝ` recovers `unitSqBasis k y`. -/
@[grind =] theorem eval_unitSqMvBasis (k : Fin 3) (y : Fin 2 → ℝ) :
    MvPolynomial.eval y (unitSqMvBasis k) = unitSqBasis k y := by fin_cases k <;> simp

private lemma integral_unit_sub_half : ∫ t in (0 : ℝ)..1, (t - 1 / 2) = 0 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (x - 1 / 2) ^ 2 / 2) (t - 1 / 2) t := fun t _ ↦
    ((((hasDerivAt_id' t).sub_const (1 / 2)).pow 2).div_const 2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num

private lemma integral_unit_sub_half_sq : ∫ t in (0 : ℝ)..1, (t - 1 / 2) ^ 2 = 1 / 12 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (x - 1 / 2) ^ 3 / 3) ((t - 1 / 2) ^ 2) t := fun t _ ↦
    ((((hasDerivAt_id' t).sub_const (1 / 2)).pow 3).div_const 3).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num

private lemma sq_two_sqrt_three_mul (t : ℝ) :
    2 * Real.sqrt 3 * (t - 1 / 2) * (2 * Real.sqrt 3 * (t - 1 / 2)) = 12 * (t - 1 / 2) ^ 2 := by
  calc 2 * Real.sqrt 3 * (t - 1 / 2) * (2 * Real.sqrt 3 * (t - 1 / 2))
      = 4 * (Real.sqrt 3 * Real.sqrt 3) * (t - 1 / 2) ^ 2 := by ring
    _ = 12 * (t - 1 / 2) ^ 2 := by rw [Real.mul_self_sqrt (by norm_num)]; ring

/-- **Exact $L^2([0, 1]^2)$ orthonormality of `unitSqBasis`**: the iterated interval integral over
`[0, 1]^2` of `unitSqBasis a ![ξ, η] * unitSqBasis b ![ξ, η]` equals the Kronecker delta. -/
theorem intervalIntegral_unitSqBasis_mul (a b : Fin 3) :
    (∫ η in (0 : ℝ)..1, ∫ ξ in (0 : ℝ)..1, unitSqBasis a ![ξ, η] * unitSqBasis b ![ξ, η]) =
      if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b
  · simp
  · simp only [Fin.zero_eta, Fin.mk_one, unitSqBasis_zero, unitSqBasis_one, one_mul,
      Matrix.cons_val_zero, intervalIntegral.integral_const_mul, integral_unit_sub_half, mul_zero,
      intervalIntegral.integral_zero]; norm_num
  · simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, unitSqBasis_zero,
      unitSqBasis_two, one_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
      intervalIntegral.integral_const, sub_zero, one_smul, intervalIntegral.integral_const_mul,
      integral_unit_sub_half, mul_zero]
  · simp only [Fin.mk_one, Fin.zero_eta, unitSqBasis_one, unitSqBasis_zero, mul_one,
      Matrix.cons_val_zero, intervalIntegral.integral_const_mul, integral_unit_sub_half, mul_zero,
      intervalIntegral.integral_zero]; norm_num
  · simp only [Fin.mk_one, ↓reduceIte, unitSqBasis_one, Matrix.cons_val_zero]
    simp_rw [sq_two_sqrt_three_mul, intervalIntegral.integral_const_mul, integral_unit_sub_half_sq]
    norm_num
  · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, unitSqBasis_one,
      unitSqBasis_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [show ∀ η ξ : ℝ, 2 * Real.sqrt 3 * (ξ - 1 / 2) * (2 * Real.sqrt 3 * (η - 1 / 2)) =
      (4 * (Real.sqrt 3 * Real.sqrt 3) * (η - 1 / 2)) * (ξ - 1 / 2) from fun _ _ ↦ by ring,
      intervalIntegral.integral_const_mul, integral_unit_sub_half, mul_zero,
      intervalIntegral.integral_zero]
  · simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.reduceEq, ↓reduceIte, unitSqBasis_two,
      unitSqBasis_zero, mul_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      intervalIntegral.integral_const, sub_zero, one_smul, intervalIntegral.integral_const_mul,
      integral_unit_sub_half, mul_zero]
  · simp only [Fin.reduceFinMk, Fin.mk_one, Fin.reduceEq, ↓reduceIte, unitSqBasis_two,
      unitSqBasis_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    simp_rw [show ∀ η ξ : ℝ, 2 * Real.sqrt 3 * (η - 1 / 2) * (2 * Real.sqrt 3 * (ξ - 1 / 2)) =
      (4 * (Real.sqrt 3 * Real.sqrt 3) * (η - 1 / 2)) * (ξ - 1 / 2) from fun _ _ ↦ by ring,
      intervalIntegral.integral_const_mul, integral_unit_sub_half, mul_zero,
      intervalIntegral.integral_zero]
  · simp only [Fin.reduceFinMk, ↓reduceIte, unitSqBasis_two, Matrix.cons_val_one,
      Matrix.cons_val_zero, intervalIntegral.integral_const, sub_zero, one_smul]
    simp_rw [sq_two_sqrt_three_mul, intervalIntegral.integral_const_mul, integral_unit_sub_half_sq]
    norm_num

/-- Each `unitSqMvBasis k` belongs to `MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1`. -/
theorem unitSqMvBasis_mem_restrictTotalDegree (k : Fin 3) :
    unitSqMvBasis k ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := by
  have h1 : (1 : MvPolynomial (Fin 2) ℝ) ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp)
  have hC : ∀ c : ℝ, MvPolynomial.C c ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := fun c ↦
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp)
  have hX : ∀ i : Fin 2, MvPolynomial.X i ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 :=
    fun i ↦ (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp)
  fin_cases k
  · exact h1
  · rw [Fin.mk_one, unitSqMvBasis_one, ← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hX 0) (hC _))
  · rw [show (⟨2, _⟩ : Fin 3) = 2 from rfl, unitSqMvBasis_two, ← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hX 1) (hC _))

/-- The three reference basis functions `unitSqBasis` are linearly independent over `ℝ`. -/
theorem linearIndependent_unitSqBasis : LinearIndependent ℝ unitSqBasis := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hval : ∀ y : Fin 2 → ℝ, ∑ k : Fin 3, c k * unitSqBasis k y = 0 := fun y ↦ by
    simpa [Fin.sum_univ_three] using congrFun hc y
  have hc0 : c 0 = 0 := by
    have h0 := hval ![1 / 2, 1 / 2]; rw [Fin.sum_univ_three] at h0; simpa using h0
  have hc1 : c 1 = 0 := by
    have h1 := hval ![3 / 2, 1 / 2]; rw [Fin.sum_univ_three, hc0] at h1
    simp only [unitSqBasis_zero, mul_one, zero_add, unitSqBasis_one, Matrix.cons_val_zero,
      unitSqBasis_two, Matrix.cons_val_one, sub_self, mul_zero, add_zero] at h1
    norm_num at h1; exact h1
  have hc2 : c 2 = 0 := by
    have h2 := hval ![1 / 2, 3 / 2]; rw [Fin.sum_univ_three, hc0, hc1] at h2
    simp only [unitSqBasis_zero, mul_one, unitSqBasis_one, Matrix.cons_val_zero, sub_self,
      mul_zero, add_zero, zero_add, unitSqBasis_two, Matrix.cons_val_one] at h2
    norm_num at h2; exact h2
  intro k; fin_cases k <;> assumption

/-- The formal polynomial lifts `unitSqMvBasis` are linearly independent over `ℝ`. -/
theorem linearIndependent_unitSqMvBasis : LinearIndependent ℝ unitSqMvBasis := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  refine Fintype.linearIndependent_iff.mp linearIndependent_unitSqBasis c (funext fun y ↦ ?_)
  simpa [map_sum, eval_unitSqMvBasis] using congrArg (MvPolynomial.eval y) hc

/-- Linear independence of `unitSqMvBasis` inside `MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1`. -/
theorem linearIndependent_unitSqMvBasis_subtype :
    LinearIndependent ℝ (fun k : Fin 3 ↦
      (⟨unitSqMvBasis k, unitSqMvBasis_mem_restrictTotalDegree k⟩ :
        MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  apply Fintype.linearIndependent_iff.mp linearIndependent_unitSqMvBasis c
  have hval := congrArg Subtype.val hc
  simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero] at hval; exact hval

/-- Module basis of `MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1` given by `unitSqMvBasis`. -/
noncomputable def unitSqRestrictTotalDegreeBasis :
    Module.Basis (Fin 3) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1) :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_unitSqMvBasis_subtype
    (by rw [finrank_restrictTotalDegree_fin2, Fintype.card_fin])

@[simp] theorem coe_unitSqRestrictTotalDegreeBasis_apply (k : Fin 3) :
    ((unitSqRestrictTotalDegreeBasis k : MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1) :
      MvPolynomial (Fin 2) ℝ) = unitSqMvBasis k := by simp [unitSqRestrictTotalDegreeBasis]
end BivariatePolynomials

/-! ### 3. Weighted Vandermonde–QR modal orthonormalization and chain-rule gradients -/

section VandermondeQR
/-- Generalized Vandermonde matrix `V_{q, k} = P k (ξ q)` evaluating `P` at nodes `ξ`. -/
def vandermondeMatrix {Q B Y : Type*} (P : B → Y → ℝ) (ξ : Q → Y) : Matrix Q B ℝ :=
  Matrix.of fun q k ↦ P k (ξ q)

theorem vandermondeMatrix_def {Q B Y : Type*} (P : B → Y → ℝ) (ξ : Q → Y) :
    vandermondeMatrix P ξ = Matrix.of fun q k ↦ P k (ξ q) := rfl

@[simp, grind =] theorem vandermondeMatrix_apply {Q B Y : Type*} (P : B → Y → ℝ) (ξ : Q → Y)
    (q : Q) (k : B) : vandermondeMatrix P ξ q k = P k (ξ q) := rfl

/-- Diagonal square-root quadrature weight matrix `diag(√(ω_q))`. -/
noncomputable def sqrtWeightDiag {Q : Type*} [DecidableEq Q] (ω : Q → ℝ) : Matrix Q Q ℝ :=
  Matrix.diagonal fun q ↦ Real.sqrt (ω q)

theorem sqrtWeightDiag_def {Q : Type*} [DecidableEq Q] (ω : Q → ℝ) :
    sqrtWeightDiag ω = Matrix.diagonal fun q ↦ Real.sqrt (ω q) := rfl

@[simp, grind =] theorem sqrtWeightDiag_apply {Q : Type*} [DecidableEq Q] (ω : Q → ℝ) (q r : Q) :
    sqrtWeightDiag ω q r = if q = r then Real.sqrt (ω q) else 0 := Matrix.diagonal_apply _ q r

/-- Diagonal inverse square-root quadrature weight matrix `diag((√(ω_q))⁻¹)`. -/
noncomputable def invSqrtWeightDiag {Q : Type*} [DecidableEq Q] (ω : Q → ℝ) : Matrix Q Q ℝ :=
  Matrix.diagonal fun q ↦ (Real.sqrt (ω q))⁻¹

theorem invSqrtWeightDiag_def {Q : Type*} [DecidableEq Q] (ω : Q → ℝ) :
    invSqrtWeightDiag ω = Matrix.diagonal fun q ↦ (Real.sqrt (ω q))⁻¹ := rfl

@[simp, grind =] theorem invSqrtWeightDiag_apply {Q : Type*} [DecidableEq Q] (ω : Q → ℝ)
    (q r : Q) : invSqrtWeightDiag ω q r = if q = r then (Real.sqrt (ω q))⁻¹ else 0 :=
  Matrix.diagonal_apply _ q r

/-- Left-multiplying `sqrtWeightDiag ω` by `invSqrtWeightDiag ω` yields `1` when `0 < ω q`. -/
theorem invSqrtWeightDiag_mul_sqrtWeightDiag {Q : Type*} [Fintype Q] [DecidableEq Q]
    {ω : Q → ℝ} (hω : ∀ q, 0 < ω q) : invSqrtWeightDiag ω * sqrtWeightDiag ω = 1 := by
  rw [invSqrtWeightDiag_def, sqrtWeightDiag_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Q) (α := ℝ) with q
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hω q)).ne'

/-- Right-multiplying `sqrtWeightDiag ω` by `invSqrtWeightDiag ω` yields `1` when `0 < ω q`. -/
theorem sqrtWeightDiag_mul_invSqrtWeightDiag {Q : Type*} [Fintype Q] [DecidableEq Q]
    {ω : Q → ℝ} (hω : ∀ q, 0 < ω q) : sqrtWeightDiag ω * invSqrtWeightDiag ω = 1 := by
  rw [invSqrtWeightDiag_def, sqrtWeightDiag_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Q) (α := ℝ) with q
  exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hω q)).ne'

private lemma transpose_invSqrtWeightDiag_mul_diagonal_mul_self {Q : Type*} [Fintype Q]
    [DecidableEq Q] {ω : Q → ℝ} (hω : ∀ q, 0 < ω q) :
    (invSqrtWeightDiag ω)ᵀ * Matrix.diagonal ω * invSqrtWeightDiag ω = 1 := by
  rw [invSqrtWeightDiag_def, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Q) (α := ℝ) with q
  have hs : Real.sqrt (ω q) ≠ 0 := (Real.sqrt_pos.mpr (hω q)).ne'
  calc (Real.sqrt (ω q))⁻¹ * ω q * (Real.sqrt (ω q))⁻¹
      = (Real.sqrt (ω q))⁻¹ * (Real.sqrt (ω q) * Real.sqrt (ω q)) * (Real.sqrt (ω q))⁻¹ := by
        rw [Real.mul_self_sqrt (hω q).le]
    _ = 1 := by field_simp

section WeightedIdentities
variable {Q B : Type*} [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B]

/-- **Weighted Vandermonde–QR inversion identity**: if `sqrtWeightDiag ω * V = Qmat * Rmat` with
`0 < ω q` and invertible `Rmat`, then `invSqrtWeightDiag ω * Qmat = V * Rmat⁻¹`. -/
theorem invSqrtWeightDiag_mul_eq_mul_inv {ω : Q → ℝ} {V Qmat : Matrix Q B ℝ}
    {Rmat : Matrix B B ℝ} (hω : ∀ q, 0 < ω q) (hQR : sqrtWeightDiag ω * V = Qmat * Rmat)
    (hR : IsUnit Rmat.det) : invSqrtWeightDiag ω * Qmat = V * Rmat⁻¹ := by
  have hV : V = (invSqrtWeightDiag ω * Qmat) * Rmat := by
    calc V = (invSqrtWeightDiag ω * sqrtWeightDiag ω) * V := by
          rw [invSqrtWeightDiag_mul_sqrtWeightDiag hω, Matrix.one_mul]
      _ = invSqrtWeightDiag ω * (sqrtWeightDiag ω * V) := by rw [Matrix.mul_assoc]
      _ = (invSqrtWeightDiag ω * Qmat) * Rmat := by rw [hQR, Matrix.mul_assoc]
  rw [hV, Matrix.mul_assoc, Matrix.mul_nonsing_inv Rmat hR, Matrix.mul_one]

omit [Fintype B] in
/-- **Discrete weight-matrix orthonormality**: for `0 < ω q` and `Qmat.IsUnitaryCols`, the nodal
modal matrix `Φ := invSqrtWeightDiag ω * Qmat` satisfies `Φᵀ * Matrix.diagonal ω * Φ = 1`. -/
theorem transpose_mul_diagonal_mul_eq_one {ω : Q → ℝ} {Qmat : Matrix Q B ℝ}
    (hω : ∀ q, 0 < ω q) (hQ : Qmat.IsUnitaryCols) :
    (invSqrtWeightDiag ω * Qmat)ᵀ * Matrix.diagonal ω * (invSqrtWeightDiag ω * Qmat) = 1 := by
  have hQtQ : Qmatᵀ * Qmat = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hQ
  calc (invSqrtWeightDiag ω * Qmat)ᵀ * Matrix.diagonal ω * (invSqrtWeightDiag ω * Qmat)
      = Qmatᵀ * ((invSqrtWeightDiag ω)ᵀ * Matrix.diagonal ω * invSqrtWeightDiag ω) * Qmat := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Qmatᵀ * Qmat := by rw [transpose_invSqrtWeightDiag_mul_diagonal_mul_self hω, Matrix.mul_one]
    _ = 1 := hQtQ

omit [Fintype B] in
/-- Entrywise quadrature-orthonormality `∑ q, ω q * Φ q k * Φ q l = δ_{k, l}` for
`Φ := invSqrtWeightDiag ω * Qmat`. -/
theorem sum_weight_mul_nodalModal_eq_ite {ω : Q → ℝ} {Qmat : Matrix Q B ℝ}
    (hω : ∀ q, 0 < ω q) (hQ : Qmat.IsUnitaryCols) (k l : B) :
    ∑ q, ω q * (invSqrtWeightDiag ω * Qmat) q k * (invSqrtWeightDiag ω * Qmat) q l =
      if k = l then 1 else 0 := by
  have hmat := congrFun (congrFun (transpose_mul_diagonal_mul_eq_one hω hQ) k) l
  rw [Matrix.one_apply] at hmat; rw [← hmat, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring

/-- **Constant-mode diagonal normalization**: if `ω` has positive unit-sum weights,
`sqrtWeightDiag ω * V = Qmat * Rmat` with `Qmat.IsUnitaryCols`, and column `k₀` of `V` is `1` with
`Rmat j k₀ = 0` (`j ≠ k₀`) and `0 < Rmat k₀ k₀`, then `Rmat k₀ k₀ = 1`. -/
theorem vandermonde_qr_diag_const_eq_one {ω : Q → ℝ} {V Qmat : Matrix Q B ℝ}
    {Rmat : Matrix B B ℝ} {k₀ : B} (hω : ∀ q, 0 < ω q) (hsum : ∑ q, ω q = 1)
    (hQR : sqrtWeightDiag ω * V = Qmat * Rmat) (hQ : Qmat.IsUnitaryCols)
    (hV₀ : ∀ q, V q k₀ = 1) (hR_off : ∀ j, j ≠ k₀ → Rmat j k₀ = 0)
    (hR_pos : 0 < Rmat k₀ k₀) : Rmat k₀ k₀ = 1 := by
  have hcol : ∀ q, Real.sqrt (ω q) = Qmat q k₀ * Rmat k₀ k₀ := fun q ↦ by
    have hq := congrFun (congrFun hQR q) k₀
    have hlhs : (sqrtWeightDiag ω * V) q k₀ = Real.sqrt (ω q) := by
      rw [sqrtWeightDiag_def, Matrix.diagonal_mul, hV₀ q, mul_one]
    have hrhs : (Qmat * Rmat) q k₀ = Qmat q k₀ * Rmat k₀ k₀ := by
      rw [Matrix.mul_apply, Finset.sum_eq_single k₀]
      · intro j _ hj; rw [hR_off j hj, mul_zero]
      · intro hk; exact False.elim (hk (Finset.mem_univ k₀))
    exact hlhs.symm.trans (hq.trans hrhs)
  have hQtQ : ∑ q, Qmat q k₀ * Qmat q k₀ = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrFun (congrFun (Matrix.isUnitaryCols_iff.mp hQ) k₀) k₀
  have hsq : Rmat k₀ k₀ ^ 2 = 1 := by
    calc Rmat k₀ k₀ ^ 2 = (∑ q, Qmat q k₀ * Qmat q k₀) * Rmat k₀ k₀ ^ 2 := by rw [hQtQ, one_mul]
      _ = ∑ q, (Qmat q k₀ * Rmat k₀ k₀) ^ 2 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ q, ω q := Finset.sum_congr rfl fun q _ ↦ by rw [← hcol q, Real.sq_sqrt (hω q).le]
      _ = 1 := hsum
  nlinarith

/-- **Constant-mode preservation**: under the hypotheses of `vandermonde_qr_diag_const_eq_one`,
column `k₀` of `Φ := invSqrtWeightDiag ω * Qmat` is identically `1`. -/
theorem vandermonde_qr_const_mode_eq_one {ω : Q → ℝ} {V Qmat : Matrix Q B ℝ}
    {Rmat : Matrix B B ℝ} {k₀ : B} (hω : ∀ q, 0 < ω q) (hsum : ∑ q, ω q = 1)
    (hQR : sqrtWeightDiag ω * V = Qmat * Rmat) (hQ : Qmat.IsUnitaryCols)
    (hV₀ : ∀ q, V q k₀ = 1) (hR_off : ∀ j, j ≠ k₀ → Rmat j k₀ = 0)
    (hR_pos : 0 < Rmat k₀ k₀) (q : Q) : (invSqrtWeightDiag ω * Qmat) q k₀ = 1 := by
  have hR1 := vandermonde_qr_diag_const_eq_one hω hsum hQR hQ hV₀ hR_off hR_pos
  have hq := congrFun (congrFun hQR q) k₀
  have hlhs : (sqrtWeightDiag ω * V) q k₀ = Real.sqrt (ω q) := by
    rw [sqrtWeightDiag_def, Matrix.diagonal_mul, hV₀ q, mul_one]
  have hrhs : (Qmat * Rmat) q k₀ = Qmat q k₀ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k₀]
    · rw [hR1, mul_one]
    · intro j _ hj; rw [hR_off j hj, mul_zero]
    · intro hk; exact False.elim (hk (Finset.mem_univ k₀))
  rw [invSqrtWeightDiag_def, Matrix.diagonal_mul, (hlhs.symm.trans (hq.trans hrhs)).symm]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hω q)).ne'
end WeightedIdentities

/-- **Existence of thin weighted Vandermonde–QR factorization**: when `n ≤ m`, every weighted
Vandermonde matrix `sqrtWeightDiag ω * vandermondeMatrix P ξ` admits a thin QR factorization
`Qmat * Rmat`; when `∀ q, 0 < ω q` and `(vandermondeMatrix P ξ).rank = n`, `Rmat` has strictly
positive diagonal and invertible determinant. -/
theorem exists_weighted_vandermonde_qr {m n : ℕ} {Y : Type*} (hmn : n ≤ m)
    (ω : Fin m → ℝ) (P : Fin n → Y → ℝ) (ξ : Fin m → Y) :
    ∃ (Qmat : Matrix (Fin m) (Fin n) ℝ) (Rmat : Matrix (Fin n) (Fin n) ℝ),
      Qmat.IsUnitaryCols ∧ Rmat.IsUpperTriangular ∧ (∀ j : Fin n, 0 ≤ Rmat j j) ∧
      sqrtWeightDiag ω * vandermondeMatrix P ξ = Qmat * Rmat ∧
      ((∀ q, 0 < ω q) → (vandermondeMatrix P ξ).rank = n →
        (∀ j : Fin n, 0 < Rmat j j) ∧ IsUnit Rmat.det) := by
  obtain ⟨Qmat, Rmat, hQ, hR_tri, hR_nn, hQR, hfull⟩ :=
    Matrix.exists_thin_qr_factorization hmn (sqrtWeightDiag ω * vandermondeMatrix P ξ)
  refine ⟨Qmat, Rmat, hQ, hR_tri, hR_nn, hQR, fun hω hrank ↦ ?_⟩
  have hrank_eq : (sqrtWeightDiag ω * vandermondeMatrix P ξ).rank = n := by
    have hle1 := Matrix.rank_mul_le_right (sqrtWeightDiag ω) (vandermondeMatrix P ξ)
    have hV_eq : vandermondeMatrix P ξ =
        invSqrtWeightDiag ω * (sqrtWeightDiag ω * vandermondeMatrix P ξ) := by
      rw [← Matrix.mul_assoc, invSqrtWeightDiag_mul_sqrtWeightDiag hω, Matrix.one_mul]
    have hle2 : (vandermondeMatrix P ξ).rank ≤
        (sqrtWeightDiag ω * vandermondeMatrix P ξ).rank := by
      conv_lhs => rw [hV_eq]
      exact Matrix.rank_mul_le_right _ _
    omega
  have hpos := hfull hrank_eq
  refine ⟨hpos, isUnit_iff_ne_zero.mpr ?_⟩
  rw [Matrix.det_of_isUpperTriangular hR_tri]
  exact (Finset.prod_pos fun j _ ↦ hpos j).ne'

/-- QR-orthonormalized modal basis `φ_k(y) = ∑ j, P j y * Rmat⁻¹ j k`. -/
noncomputable def qrModalBasis {B Y : Type*} [Fintype B] [DecidableEq B]
    (P : B → Y → ℝ) (Rmat : Matrix B B ℝ) (k : B) (y : Y) : ℝ := ∑ j, P j y * Rmat⁻¹ j k

theorem qrModalBasis_def {B Y : Type*} [Fintype B] [DecidableEq B]
    (P : B → Y → ℝ) (Rmat : Matrix B B ℝ) (k : B) :
    qrModalBasis P Rmat k = fun y ↦ ∑ j, P j y * Rmat⁻¹ j k := rfl

@[simp, grind =] theorem qrModalBasis_apply {B Y : Type*} [Fintype B] [DecidableEq B]
    (P : B → Y → ℝ) (Rmat : Matrix B B ℝ) (k : B) (y : Y) :
    qrModalBasis P Rmat k y = ∑ j, P j y * Rmat⁻¹ j k := rfl

/-- **Surface and arbitrary-node Vandermonde transformation**: for any family `ζ : S → Y`, the
Vandermonde matrix of `qrModalBasis P Rmat` equals `vandermondeMatrix P ζ * Rmat⁻¹`. -/
theorem vandermondeMatrix_qrModalBasis {S B Y : Type*} [Fintype B] [DecidableEq B]
    (P : B → Y → ℝ) (Rmat : Matrix B B ℝ) (ζ : S → Y) :
    vandermondeMatrix (qrModalBasis P Rmat) ζ = vandermondeMatrix P ζ * Rmat⁻¹ := by
  ext s k; simp [Matrix.mul_apply]

/-- **Volume nodal modal matrix recovery**: when `sqrtWeightDiag ω * vandermondeMatrix P ξ =
Qmat * Rmat` with `0 < ω q` and `IsUnit Rmat.det`, `vandermondeMatrix (qrModalBasis P Rmat) ξ`
equals `invSqrtWeightDiag ω * Qmat`. -/
theorem vandermondeMatrix_qrModalBasis_eq_nodal {Q B Y : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype B] [DecidableEq B] {ω : Q → ℝ} {P : B → Y → ℝ} {ξ : Q → Y}
    {Qmat : Matrix Q B ℝ} {Rmat : Matrix B B ℝ} (hω : ∀ q, 0 < ω q)
    (hQR : sqrtWeightDiag ω * vandermondeMatrix P ξ = Qmat * Rmat) (hR : IsUnit Rmat.det) :
    vandermondeMatrix (qrModalBasis P Rmat) ξ = invSqrtWeightDiag ω * Qmat := by
  rw [vandermondeMatrix_qrModalBasis, invSqrtWeightDiag_mul_eq_mul_inv hω hQR hR]

/-- Reference bounding-box affine coordinate map `(x, y) ↦ ![(x - xMin) / dx, (y - yMin) / dy]`. -/
noncomputable def bboxMap (xMin yMin dx dy : ℝ) (p : ℝ × ℝ) : Fin 2 → ℝ :=
  ![(p.1 - xMin) / dx, (p.2 - yMin) / dy]

theorem bboxMap_def (xMin yMin dx dy : ℝ) :
    bboxMap xMin yMin dx dy = fun p ↦ ![(p.1 - xMin) / dx, (p.2 - yMin) / dy] := rfl

@[simp, grind =] theorem bboxMap_apply (xMin yMin dx dy : ℝ) (p : ℝ × ℝ) :
    bboxMap xMin yMin dx dy p = ![(p.1 - xMin) / dx, (p.2 - yMin) / dy] := rfl

/-- When `0 < dx` and `0 < dy`, `bboxMap` maps `[xMin, xMin + dx] × [yMin, yMin + dy]` into
`[0, 1]^2`. -/
theorem bboxMap_mem_Icc {xMin yMin dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) {p : ℝ × ℝ}
    (hx : p.1 ∈ Icc xMin (xMin + dx)) (hy : p.2 ∈ Icc yMin (yMin + dy)) (i : Fin 2) :
    bboxMap xMin yMin dx dy p i ∈ Icc (0 : ℝ) 1 := by
  fin_cases i
  · simp only [Fin.zero_eta, bboxMap_apply, Matrix.cons_val_zero, mem_Icc]
    exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hdx.le, (div_le_one hdx).mpr (by linarith [hx.2])⟩
  · simp only [Fin.mk_one, bboxMap_apply, Matrix.cons_val_one, Matrix.cons_val_zero, mem_Icc]
    exact ⟨div_nonneg (sub_nonneg.mpr hy.1) hdy.le, (div_le_one hdy).mpr (by linarith [hy.2])⟩

/-- **Chain-rule horizontal partial derivative matrix for `qrModalBasis` under `bboxMap`**. -/
theorem derivX_qrModalBasis_bboxMap {Q B : Type*} [Fintype B] [DecidableEq B]
    (P : B → (Fin 2 → ℝ) → ℝ) (Rmat : Matrix B B ℝ) (xMin yMin dx dy : ℝ) (pts : Q → ℝ × ℝ)
    (dVdξ : Matrix Q B ℝ)
    (hdξ : ∀ q j, HasDerivAt (fun ξ ↦ P j ![ξ, bboxMap xMin yMin dx dy (pts q) 1])
      (dVdξ q j) (bboxMap xMin yMin dx dy (pts q) 0)) :
    Matrix.of (fun q k ↦ deriv
      (fun x' ↦ qrModalBasis P Rmat k (bboxMap xMin yMin dx dy (x', (pts q).2))) (pts q).1) =
      (dx⁻¹ • dVdξ) * Rmat⁻¹ := by
  ext q k
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, qrModalBasis_apply]
  have hinner : HasDerivAt (fun x' : ℝ ↦ (x' - xMin) / dx) dx⁻¹ (pts q).1 :=
    (((hasDerivAt_id' (pts q).1).sub_const xMin).div_const dx).congr_deriv (by ring)
  have hterm : ∀ j ∈ (Finset.univ : Finset B),
      HasDerivAt (fun x' ↦ P j (bboxMap xMin yMin dx dy (x', (pts q).2)) * Rmat⁻¹ j k)
        (dx⁻¹ * dVdξ q j * Rmat⁻¹ j k) (pts q).1 := fun j _ ↦ by
    have hcomp := HasDerivAt.comp (pts q).1 (hdξ q j) hinner
    change HasDerivAt (fun x' ↦ P j (bboxMap xMin yMin dx dy (x', (pts q).2)))
      (dVdξ q j * dx⁻¹) (pts q).1 at hcomp
    exact (hcomp.mul_const (Rmat⁻¹ j k)).congr_deriv (by ring)
  exact (HasDerivAt.fun_sum hterm).deriv

/-- **Chain-rule vertical partial derivative matrix for `qrModalBasis` under `bboxMap`**. -/
theorem derivY_qrModalBasis_bboxMap {Q B : Type*} [Fintype B] [DecidableEq B]
    (P : B → (Fin 2 → ℝ) → ℝ) (Rmat : Matrix B B ℝ) (xMin yMin dx dy : ℝ) (pts : Q → ℝ × ℝ)
    (dVdη : Matrix Q B ℝ)
    (hdη : ∀ q j, HasDerivAt (fun η ↦ P j ![bboxMap xMin yMin dx dy (pts q) 0, η])
      (dVdη q j) (bboxMap xMin yMin dx dy (pts q) 1)) :
    Matrix.of (fun q k ↦ deriv
      (fun y' ↦ qrModalBasis P Rmat k (bboxMap xMin yMin dx dy ((pts q).1, y'))) (pts q).2) =
      (dy⁻¹ • dVdη) * Rmat⁻¹ := by
  ext q k
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, qrModalBasis_apply]
  have hinner : HasDerivAt (fun y' : ℝ ↦ (y' - yMin) / dy) dy⁻¹ (pts q).2 :=
    (((hasDerivAt_id' (pts q).2).sub_const yMin).div_const dy).congr_deriv (by ring)
  have hterm : ∀ j ∈ (Finset.univ : Finset B),
      HasDerivAt (fun y' ↦ P j (bboxMap xMin yMin dx dy ((pts q).1, y')) * Rmat⁻¹ j k)
        (dy⁻¹ * dVdη q j * Rmat⁻¹ j k) (pts q).2 := fun j _ ↦ by
    have hcomp := HasDerivAt.comp (pts q).2 (hdη q j) hinner
    change HasDerivAt (fun y' ↦ P j (bboxMap xMin yMin dx dy ((pts q).1, y')))
      (dVdη q j * dy⁻¹) (pts q).2 at hcomp
    exact (hcomp.mul_const (Rmat⁻¹ j k)).congr_deriv (by ring)
  exact (HasDerivAt.fun_sum hterm).deriv

/-- Element-restricted horizontal chain-rule derivative matrix on `[xMin, xMin + dx] ×
[yMin, yMin + dy]` (`0 < dx`, `0 < dy`). -/
theorem derivX_qrModalBasis_bboxMap_of_mem_Icc {Q B : Type*} [Fintype B] [DecidableEq B]
    {P : B → (Fin 2 → ℝ) → ℝ} {Rmat : Matrix B B ℝ} {xMin yMin dx dy : ℝ} {pts : Q → ℝ × ℝ}
    {dPξ : B → (Fin 2 → ℝ) → ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hpts : ∀ q, (pts q).1 ∈ Icc xMin (xMin + dx) ∧ (pts q).2 ∈ Icc yMin (yMin + dy))
    (hdξ : ∀ j y, (∀ i, y i ∈ Icc (0 : ℝ) 1) →
      HasDerivAt (fun ξ ↦ P j ![ξ, y 1]) (dPξ j y) (y 0)) :
    Matrix.of (fun q k ↦ deriv
      (fun x' ↦ qrModalBasis P Rmat k (bboxMap xMin yMin dx dy (x', (pts q).2))) (pts q).1) =
      (dx⁻¹ • vandermondeMatrix dPξ (fun q ↦ bboxMap xMin yMin dx dy (pts q))) * Rmat⁻¹ :=
  derivX_qrModalBasis_bboxMap P Rmat xMin yMin dx dy pts _ fun q j ↦
    hdξ j _ (bboxMap_mem_Icc hdx hdy (hpts q).1 (hpts q).2)

/-- Element-restricted vertical chain-rule derivative matrix on `[xMin, xMin + dx] ×
[yMin, yMin + dy]` (`0 < dx`, `0 < dy`). -/
theorem derivY_qrModalBasis_bboxMap_of_mem_Icc {Q B : Type*} [Fintype B] [DecidableEq B]
    {P : B → (Fin 2 → ℝ) → ℝ} {Rmat : Matrix B B ℝ} {xMin yMin dx dy : ℝ} {pts : Q → ℝ × ℝ}
    {dPη : B → (Fin 2 → ℝ) → ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hpts : ∀ q, (pts q).1 ∈ Icc xMin (xMin + dx) ∧ (pts q).2 ∈ Icc yMin (yMin + dy))
    (hdη : ∀ j y, (∀ i, y i ∈ Icc (0 : ℝ) 1) →
      HasDerivAt (fun η ↦ P j ![y 0, η]) (dPη j y) (y 1)) :
    Matrix.of (fun q k ↦ deriv
      (fun y' ↦ qrModalBasis P Rmat k (bboxMap xMin yMin dx dy ((pts q).1, y'))) (pts q).2) =
      (dy⁻¹ • vandermondeMatrix dPη (fun q ↦ bboxMap xMin yMin dx dy (pts q))) * Rmat⁻¹ :=
  derivY_qrModalBasis_bboxMap P Rmat xMin yMin dx dy pts _ fun q j ↦
    hdη j _ (bboxMap_mem_Icc hdx hdy (hpts q).1 (hpts q).2)
end VandermondeQR

/-! ### 4. Pointwise concave positivity-preserving scaling limiter -/

section PointwisePositivityLimiter
/-- Single-point positivity-preserving scaling ratio for `g : E → ℝ` toward `ubar` at threshold `ε`:
equals `1` if `ε ≤ g v`, and `(g ubar - ε) / (g ubar - g v)` otherwise. -/
noncomputable def singlePositivityParam {E : Type*} (g : E → ℝ) (ubar : E) (ε : ℝ) (v : E) : ℝ :=
  if ε ≤ g v then 1 else (g ubar - ε) / (g ubar - g v)

theorem singlePositivityParam_def {E : Type*} (g : E → ℝ) (ubar : E) (ε : ℝ) (v : E) :
    singlePositivityParam g ubar ε v = if ε ≤ g v then 1 else (g ubar - ε) / (g ubar - g v) := rfl

private lemma singlePositivityParam_mem_Icc {E : Type*} {g : E → ℝ} {ubar : E} {ε : ℝ}
    (hε : ε ≤ g ubar) (v : E) : singlePositivityParam g ubar ε v ∈ Icc (0 : ℝ) 1 := by
  rw [singlePositivityParam_def]; split_ifs with hv
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at hv; have hden : 0 < g ubar - g v := by linarith
    exact ⟨div_nonneg (sub_nonneg.mpr hε) hden.le, (div_le_one hden).mpr (by linarith)⟩

/-- **Zhang–Shu pointwise positivity-preserving scaling limiter parameter** over an evaluation-point
family `pts : Q → X`, defined as `⨅ q : Q, singlePositivityParam g ubar ε (u (pts q))` when `Q` is
nonempty and `1` when `Q` is empty. -/
noncomputable def pointwisePositivityParam {Q X E : Type*} (g : E → ℝ) (ubar : E) (ε : ℝ)
    (pts : Q → X) (u : X → E) : ℝ :=
  have := Classical.propDecidable (Nonempty Q)
  if Nonempty Q then ⨅ q : Q, singlePositivityParam g ubar ε (u (pts q)) else 1

theorem pointwisePositivityParam_def {Q X E : Type*} (g : E → ℝ) (ubar : E) (ε : ℝ)
    (pts : Q → X) (u : X → E) :
    pointwisePositivityParam g ubar ε pts u =
      have := Classical.propDecidable (Nonempty Q)
      if Nonempty Q then ⨅ q : Q, singlePositivityParam g ubar ε (u (pts q)) else 1 := rfl

/-- When `Q` is nonempty, `pointwisePositivityParam` equals the infimum of single-point ratios. -/
theorem pointwisePositivityParam_eq_iInf {Q X E : Type*} [Nonempty Q] (g : E → ℝ) (ubar : E)
    (ε : ℝ) (pts : Q → X) (u : X → E) :
    pointwisePositivityParam g ubar ε pts u =
      ⨅ q : Q, singlePositivityParam g ubar ε (u (pts q)) := by
  simp only [pointwisePositivityParam_def, ‹Nonempty Q›, ↓reduceIte]

@[simp, grind =] theorem pointwisePositivityParam_of_isEmpty {Q X E : Type*} [IsEmpty Q]
    (g : E → ℝ) (ubar : E) (ε : ℝ) (pts : Q → X) (u : X → E) :
    pointwisePositivityParam g ubar ε pts u = 1 := by
  simp only [pointwisePositivityParam_def, not_nonempty_iff.mpr ‹IsEmpty Q›, ↓reduceIte]

private lemma pointwisePositivityParam_le_single {Q X E : Type*} {g : E → ℝ} {ubar : E} {ε : ℝ}
    (hε : ε ≤ g ubar) (pts : Q → X) (u : X → E) (q : Q) :
    pointwisePositivityParam g ubar ε pts u ≤ singlePositivityParam g ubar ε (u (pts q)) := by
  have : Nonempty Q := ⟨q⟩; rw [pointwisePositivityParam_eq_iInf]
  exact ciInf_le
    ⟨0, forall_mem_range.mpr fun r ↦ (singlePositivityParam_mem_Icc hε (u (pts r))).1⟩ q

/-- **(1) Unit-interval bound**: when `ε ≤ g ubar`, `pointwisePositivityParam` lies in `[0, 1]`. -/
theorem pointwisePositivityParam_mem_Icc {Q X E : Type*} {g : E → ℝ} {ubar : E} {ε : ℝ}
    (hε : ε ≤ g ubar) (pts : Q → X) (u : X → E) :
    pointwisePositivityParam g ubar ε pts u ∈ Icc (0 : ℝ) 1 := by
  by_cases hQ : Nonempty Q
  · obtain ⟨q₀⟩ := hQ; have : Nonempty Q := ⟨q₀⟩
    refine ⟨?_, (pointwisePositivityParam_le_single hε pts u q₀).trans
      (singlePositivityParam_mem_Icc hε (u (pts q₀))).2⟩
    rw [pointwisePositivityParam_eq_iInf]
    exact le_ciInf fun q ↦ (singlePositivityParam_mem_Icc hε (u (pts q))).1
  · have : IsEmpty Q := not_nonempty_iff.mp hQ
    rw [pointwisePositivityParam_of_isEmpty]; exact ⟨zero_le_one, le_rfl⟩

/-- **(2) Convex invariant-domain preservation** along `entropyScalingPath` at `pts q`. -/
theorem entropyScalingPath_pointwisePositivityParam_mem {Q X E : Type*} [AddCommGroup E]
    [Module ℝ E] {B : Set E} {g : E → ℝ} {ubar : E} {ε : ℝ} {pts : Q → X} {u : X → E}
    (hB : Convex ℝ B) (hubar : ubar ∈ B) (hu : ∀ q, u (pts q) ∈ B) (hε : ε ≤ g ubar) (q : Q) :
    entropyScalingPath ubar u (pointwisePositivityParam g ubar ε pts u) (pts q) ∈ B :=
  entropyScalingPath_mem hB hubar (hu q) (pointwisePositivityParam_mem_Icc hε pts u)

/-- **(3) Pointwise concave positivity**: `ε ≤ g (entropyScalingPath ubar u θ (pts q))`. -/
theorem le_pointwisePositivity_entropyScalingPath {Q X E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : Set E} {g : E → ℝ} {ubar : E} {ε : ℝ} {pts : Q → X} {u : X → E}
    (hg : ConcaveOn ℝ B g) (hubar : ubar ∈ B) (hu : ∀ q, u (pts q) ∈ B)
    (hε : ε ≤ g ubar) (q : Q) :
    ε ≤ g (entropyScalingPath ubar u (pointwisePositivityParam g ubar ε pts u) (pts q)) := by
  set θ := pointwisePositivityParam g ubar ε pts u
  have hθ_mem := pointwisePositivityParam_mem_Icc hε pts u
  have hθ_le := pointwisePositivityParam_le_single hε pts u q
  have hconc : (1 - θ) * g ubar + θ * g (u (pts q)) ≤
      g (entropyScalingPath ubar u θ (pts q)) := by
    rw [entropyScalingPath_eq_convex_comb]
    simpa only [smul_eq_mul] using
      hg.2 hubar (hu q) (sub_nonneg.mpr hθ_mem.2) hθ_mem.1 (sub_add_cancel 1 θ)
  refine le_trans ?_ hconc; rw [singlePositivityParam_def] at hθ_le; split_ifs at hθ_le with hv
  · linarith [mul_le_mul_of_nonneg_left hε (sub_nonneg.mpr hθ_mem.2),
      mul_le_mul_of_nonneg_left hv hθ_mem.1]
  · push Not at hv; linarith [(le_div_iff₀ (show 0 < g ubar - g (u (pts q)) by linarith)).mp hθ_le]

/-- **(4) Exact cell-average conservation** under `pointwisePositivityParam`. -/
theorem setAverage_entropyScalingPath_pointwisePositivityParam {Q X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} {K : Set X} {g : E → ℝ} {ubar : E} {ε : ℝ} {pts : Q → X} {u : X → E}
    (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤) (hu : IntegrableOn u K μ)
    (hubar : ⨍ y in K, u y ∂μ = ubar) :
    ⨍ x in K, entropyScalingPath ubar u
      (pointwisePositivityParam g ubar ε pts u) x ∂μ = ubar := by
  rw [← hubar]; exact setAverage_entropyScalingPath hK0 hKtop hu _

/-- **(5) Consistency / non-activation**: if `∀ q, ε ≤ g (u (pts q))`, then `θ = 1`. -/
theorem pointwisePositivityParam_eq_one_of_forall_le {Q X E : Type*} {g : E → ℝ} {ubar : E}
    {ε : ℝ} {pts : Q → X} {u : X → E} (h : ∀ q, ε ≤ g (u (pts q))) :
    pointwisePositivityParam g ubar ε pts u = 1 := by
  by_cases hQ : Nonempty Q
  · have : Nonempty Q := hQ; rw [pointwisePositivityParam_eq_iInf]
    have heq : (fun q : Q ↦ singlePositivityParam g ubar ε (u (pts q))) = fun _ ↦ 1 :=
      funext fun q ↦ by simp [singlePositivityParam_def, h q]
    rw [heq, ciInf_const]
  · have : IsEmpty Q := not_nonempty_iff.mp hQ
    exact pointwisePositivityParam_of_isEmpty g ubar ε pts u

/-- **Combined specification of the Zhang–Shu pointwise concave positivity limiter**. -/
theorem pointwisePositivityLimiter_spec {Q X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} {K : Set X} {B : Set E} {g : E → ℝ} {ubar : E} {ε : ℝ}
    {pts : Q → X} {u : X → E} (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤) (hu_int : IntegrableOn u K μ)
    (hubar_eq : ⨍ y in K, u y ∂μ = ubar) (hB : Convex ℝ B) (hg : ConcaveOn ℝ B g)
    (hubar : ubar ∈ B) (hu : ∀ q, u (pts q) ∈ B) (hε : ε ≤ g ubar) :
    let θ := pointwisePositivityParam g ubar ε pts u
    θ ∈ Icc (0 : ℝ) 1 ∧ (∀ q, entropyScalingPath ubar u θ (pts q) ∈ B) ∧
      (∀ q, ε ≤ g (entropyScalingPath ubar u θ (pts q))) ∧
      (⨍ x in K, entropyScalingPath ubar u θ x ∂μ = ubar) ∧
      ((∀ q, ε ≤ g (u (pts q))) → θ = 1) :=
  ⟨pointwisePositivityParam_mem_Icc hε pts u,
    entropyScalingPath_pointwisePositivityParam_mem hB hubar hu hε,
    le_pointwisePositivity_entropyScalingPath hg hubar hu hε,
    setAverage_entropyScalingPath_pointwisePositivityParam hK0 hKtop hu_int hubar_eq,
    pointwisePositivityParam_eq_one_of_forall_le⟩
end PointwisePositivityLimiter

/-! ### 5. Nontrivial positive and negative witnesses -/

section Witnesses
private lemma setAverage_count_univ_fin2_prod (f : Fin 2 → ℝ × ℝ) :
    ⨍ x in (univ : Set (Fin 2)), f x ∂Measure.count = (2 : ℝ)⁻¹ • (f 0 + f 1) := by
  rw [Measure.restrict_univ, average_count, Finset.expect_univ, Fin.sum_univ_two, Fintype.card_fin]
  ext <;> simp [NNRat.smul_def]

private lemma concaveOn_kineticPressureProxy :
    ConcaveOn ℝ (univ : Set (ℝ × ℝ)) (fun z : ℝ × ℝ ↦ z.1 - z.2 ^ 2 / 2) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  have hb' : 1 - a = b := by linarith
  have ha' : 1 - b = a := by linarith
  have hdiff : (a * z₁.1 + b * z₂.1 - (a * z₁.2 + b * z₂.2) ^ 2 / 2) -
      (a * (z₁.1 - z₁.2 ^ 2 / 2) + b * (z₂.1 - z₂.2 ^ 2 / 2)) =
      a * b * (z₁.2 - z₂.2) ^ 2 / 2 := by
    calc (a * z₁.1 + b * z₂.1 - (a * z₁.2 + b * z₂.2) ^ 2 / 2) -
          (a * (z₁.1 - z₁.2 ^ 2 / 2) + b * (z₂.1 - z₂.2 ^ 2 / 2))
        = (a * (1 - a) * z₁.2 ^ 2 + b * (1 - b) * z₂.2 ^ 2 - 2 * a * b * z₁.2 * z₂.2) / 2 := by
          ring
      _ = a * b * (z₁.2 - z₂.2) ^ 2 / 2 := by rw [hb', ha']; ring
  linarith [show 0 ≤ a * b * (z₁.2 - z₂.2) ^ 2 / 2 by positivity]

/-- **Active `[Nontrivial]` witness for `pointwisePositivityParam` on `ℝ × ℝ`**: for concave
`g(ρ, m) = ρ - m^2 / 2`, `u = ![(1, -2), (1, 2)]` has average `(1, 0)` and `g = -1 < 1 / 2`, and is
actively scaled by `θ = 1 / 4 ∈ (0, 1)` to `g = 7 / 8 ≥ 1 / 2` while preserving `(1, 0)`. -/
theorem pointwisePositivityParam_witness_fin2 :
    let g : ℝ × ℝ → ℝ := fun z ↦ z.1 - z.2 ^ 2 / 2
    let ubar : ℝ × ℝ := (1, 0); let u : Fin 2 → ℝ × ℝ := ![(1, -2), (1, 2)]
    let θ := pointwisePositivityParam g ubar (1 / 2) id u
    ConcaveOn ℝ (univ : Set (ℝ × ℝ)) g ∧ (∀ q, g (u q) < 1 / 2) ∧
      θ = 1 / 4 ∧ θ ∈ Ioo (0 : ℝ) 1 ∧ (∀ q, 1 / 2 ≤ g (entropyScalingPath ubar u θ q)) ∧
      ⨍ x in (univ : Set (Fin 2)), entropyScalingPath ubar u θ x ∂Measure.count = ubar := by
  intro g ubar u θ
  have hθ : θ = 1 / 4 := by
    dsimp only [θ]; rw [pointwisePositivityParam_eq_iInf]
    have hconst : (fun q : Fin 2 ↦ singlePositivityParam g ubar (1 / 2) (u (id q))) =
        fun _ ↦ (1 / 4 : ℝ) := funext fun q ↦ by
      fin_cases q <;> norm_num [singlePositivityParam_def, g, ubar, u]
    rw [hconst, ciInf_const]
  refine ⟨concaveOn_kineticPressureProxy, fun q ↦ by fin_cases q <;> norm_num [g, u],
    hθ, ⟨by linarith, by linarith⟩, fun q ↦ ?_, ?_⟩
  · rw [hθ]; fin_cases q <;> norm_num [entropyScalingPath_apply, g, ubar, u]
  · rw [hθ, setAverage_count_univ_fin2_prod]; ext <;> norm_num [entropyScalingPath_apply, ubar, u]

/-- **Unactivated `[Nontrivial]` witness for `pointwisePositivityParam` on `ℝ × ℝ`**. -/
theorem pointwisePositivityParam_unactivated_witness_fin2 :
    let g : ℝ × ℝ → ℝ := fun z ↦ z.1 - z.2 ^ 2 / 2
    pointwisePositivityParam g (1, 0) (1 / 2) id ![(1, -1 / 2), (1, 1 / 2)] = 1 :=
  pointwisePositivityParam_eq_one_of_forall_le fun q ↦ by fin_cases q <;> norm_num

/-- **Negative witness (concavity is essential)**: for convex `g(x) = x ^ 2` on `ℝ` with `ubar = 1`,
`ε = 1 / 2 ≤ g ubar`, and `u = ![-1/2, 5/2]`, `θ = 2 / 3` gives `g (u^θ 0) = 0 < 1 / 2`. -/
theorem pointwisePositivityParam_nonconcave_counterexample :
    let g : ℝ → ℝ := fun x ↦ x ^ 2; let u : Fin 2 → ℝ := ![-1 / 2, 5 / 2]
    let θ := pointwisePositivityParam g 1 (1 / 2) id u
    (1 / 2 : ℝ) ≤ g 1 ∧ θ = 2 / 3 ∧ g (entropyScalingPath 1 u θ 0) < 1 / 2 := by
  intro g u θ
  have h0 : singlePositivityParam g 1 (1 / 2) (u (id 0)) = 2 / 3 := by
    norm_num [singlePositivityParam_def, g, u]
  have h1 : singlePositivityParam g 1 (1 / 2) (u (id 1)) = 1 := by
    norm_num [singlePositivityParam_def, g, u]
  have hθ : θ = 2 / 3 := by
    dsimp only [θ]; rw [pointwisePositivityParam_eq_iInf]
    refine le_antisymm ((ciInf_le ⟨0, forall_mem_range.mpr fun q ↦ ?_⟩ 0).trans_eq h0)
      (le_ciInf fun q ↦ ?_) <;>
      (fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one, h0, h1] <;> norm_num)
  exact ⟨by norm_num [g], hθ, by rw [hθ]; norm_num [entropyScalingPath_apply, g, u]⟩

/-- **Concrete `[Nontrivial]` witness for weighted Vandermonde–QR on `Fin 2`**. -/
theorem vandermonde_qr_witness_fin2 :
    let ω : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let P : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun x ↦ x]
    let ξ : Fin 2 → ℝ := ![0, 1]; let s : ℝ := (Real.sqrt 2)⁻¹
    let Qmat : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then -s else s
    let Rmat : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 1 else 1 / 2)
        else (if j = 0 then 0 else 1 / 2)
    Qmat.IsUnitaryCols ∧ IsUnit Rmat.det ∧
      sqrtWeightDiag ω * vandermondeMatrix P ξ = Qmat * Rmat ∧
      (∀ q, (invSqrtWeightDiag ω * Qmat) q 0 = 1) ∧
      (invSqrtWeightDiag ω * Qmat)ᵀ * Matrix.diagonal ω * (invSqrtWeightDiag ω * Qmat) = 1 := by
  intro ω P ξ s Qmat Rmat
  have hs2 : s * s = 1 / 2 := by
    dsimp only [s]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have hsqrt_half : Real.sqrt 2⁻¹ = s := by dsimp only [s]; rw [Real.sqrt_inv]
  have hω : ∀ q : Fin 2, 0 < ω q := fun q ↦ by fin_cases q <;> norm_num [ω]
  have hsum : ∑ q : Fin 2, ω q = 1 := by rw [Fin.sum_univ_two]; norm_num [ω]
  have hQ : Qmat.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Qmat, hs2] <;> ring
  have hR : IsUnit Rmat.det := by rw [Matrix.det_fin_two]; norm_num [Rmat]
  have hQR : sqrtWeightDiag ω * vandermondeMatrix P ξ = Qmat * Rmat := by
    ext i j; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [ω, P, ξ, Qmat, Rmat, hsqrt_half]; ring
  refine ⟨hQ, hR, hQR, fun q ↦ vandermonde_qr_const_mode_eq_one hω hsum hQR hQ
    (fun r ↦ by fin_cases r <;> rfl)
    (fun j hj ↦ by have hj1 : j = 1 := (by omega); rw [hj1]; simp [Rmat])
    (by norm_num [Rmat]) q, transpose_mul_diagonal_mul_eq_one hω hQ⟩
end Witnesses
end NumericalAnalysis.DiscontinuousGalerkin
