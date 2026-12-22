module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Continuous Four-Function and Karlin–Rinott Inequalities

This module develops the continuous four-function inequality of Karlin and Rinott for nonnegative
measurable and integrable functions on linearly ordered measure spaces, binary and finite product
measure spaces, Euclidean coordinate spaces `EuclideanSpace ℝ ι`, and the standard multivariate
Gaussian distribution `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)`, together with
algebraic closure properties and sharpness witnesses.

## Main declarations

- `MeasureTheory.HasFourFunctions`, `MeasureTheory.hasFourFunctions_def`,
  `MeasureTheory.hasFourFunctions_iff`: the lattice four-function predicate
  `∀ x y, f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y)` and its unfolding lemmas.
- `MeasureTheory.HasFourFunctions.apply`, `MeasureTheory.HasFourFunctions.symm`,
  `MeasureTheory.HasFourFunctions.mul`, `MeasureTheory.HasFourFunctions.mul_of_nonneg`,
  `MeasureTheory.HasFourFunctions.comp`, `MeasureTheory.HasFourFunctions.ennreal_ofReal`,
  `MeasureTheory.HasFourFunctions.indicator`: algebraic, composition, `ℝ → ℝ≥0∞`, and indicator
  closure properties.
- `MeasureTheory.HasFourFunctions.mul_add_mul_le`,
  `MeasureTheory.HasFourFunctions.lintegral_mul_le_of_linearOrder`,
  `MeasureTheory.HasFourFunctions.integral_mul_le_of_linearOrder`,
  `MeasureTheory.measure_mul_le_of_linearOrder_of_sup_inf_mem`: pointwise symmetrization in `ℝ≥0∞`
  and one-dimensional four-function inequalities on arbitrary linearly ordered measure spaces
  (requiring neither `SFinite` nor topological hypotheses).
- `MeasureTheory.HasFourFunctions.lintegral_prod_right`,
  `MeasureTheory.HasFourFunctions.lintegral_prod_mul_le`,
  `MeasureTheory.HasFourFunctions.lintegral_pi_mul_le`,
  `MeasureTheory.HasFourFunctions.integral_pi_mul_le`,
  `MeasureTheory.measure_pi_mul_le_of_sup_inf_mem`: product marginal preservation, binary product
  inequality, and the finite-product Karlin–Rinott theorem in `ℝ≥0∞`, Bochner `ℝ`, and set-measure
  forms.
- `MeasureTheory.HasFourFunctions.lintegral_map_euclideanSpace_pi_mul_le`,
  `MeasureTheory.HasFourFunctions.integral_map_euclideanSpace_pi_mul_le`,
  `MeasureTheory.measure_map_euclideanSpace_pi_mul_le_of_sup_inf_mem`,
  `MeasureTheory.HasFourFunctions.lintegral_stdGaussian_mul_le`,
  `MeasureTheory.HasFourFunctions.integral_stdGaussian_mul_le`,
  `MeasureTheory.stdGaussian_mul_le_of_sup_inf_mem`,
  `MeasureTheory.stdGaussian_real_mul_le_of_sup_inf_mem`: specializations to product pushforwards
  on `EuclideanSpace ℝ ι` (equipped with its coordinatewise lattice structure) and to
  `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)`.
- `MeasureTheory.karlinRinott_Icc_witness`,
  `MeasureTheory.karlinRinott_not_prod_counterexample`,
  `MeasureTheory.karlinRinott_bochner_not_integrable_counterexample`: strict-positivity witness on
  `ℝ`, anti-diagonal non-product probability measure counterexample on `ℝ × ℝ`, and Bochner
  non-integrability counterexample on `(ℝ, volume)`.

## References

* Rotem Assouline, Arnon Chor, Shay Sadovsky, *A refinement of the \v{S}id\'ak-Khatri inequality
  and a strong Gaussian correlation conjecture*, arXiv:2407.15684 (2024) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Set
open scoped ENNReal

namespace MeasureTheory

/-! ### Four-function predicate and algebraic closure -/

section Lattice

variable {α β : Type*} [Lattice α]

/-- Four functions `f₁, f₂, f₃, f₄ : α → β` on a lattice `α` satisfy the four-function inequality
if `f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y)` for all `x, y : α`. -/
def HasFourFunctions [Mul β] [LE β] (f₁ f₂ f₃ f₄ : α → β) : Prop :=
  ∀ x y : α, f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y)

/-- Unfolding equivalence for `HasFourFunctions`. -/
theorem hasFourFunctions_def [Mul β] [LE β] (f₁ f₂ f₃ f₄ : α → β) :
    HasFourFunctions f₁ f₂ f₃ f₄ ↔ ∀ x y : α, f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y) :=
  Iff.rfl

/-- Characterization of `HasFourFunctions` by its pointwise join-meet inequality. -/
@[simp, grind =]
theorem hasFourFunctions_iff [Mul β] [LE β] {f₁ f₂ f₃ f₄ : α → β} :
    HasFourFunctions f₁ f₂ f₃ f₄ ↔ ∀ x y : α, f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y) :=
  Iff.rfl

/-- Pointwise evaluation of `HasFourFunctions` at `x, y : α`. -/
theorem HasFourFunctions.apply [Mul β] [LE β] {f₁ f₂ f₃ f₄ : α → β}
    (h : HasFourFunctions f₁ f₂ f₃ f₄) (x y : α) :
    f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y) :=
  h x y

/-- Over a commutative magma, `HasFourFunctions` is symmetric in its first two arguments. -/
theorem HasFourFunctions.symm [CommMagma β] [LE β] {f₁ f₂ f₃ f₄ : α → β}
    (h : HasFourFunctions f₁ f₂ f₃ f₄) :
    HasFourFunctions f₂ f₁ f₃ f₄ :=
  fun x y ↦ by simpa only [mul_comm, sup_comm, inf_comm] using h y x

/-- Pointwise product of two four-function tuples in a commutative semigroup with monotone
multiplication (such as `ℝ≥0∞`, `ℝ≥0`, or `ℕ`). -/
theorem HasFourFunctions.mul [CommSemigroup β] [Preorder β] [MulLeftMono β]
    {f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ : α → β}
    (hf : HasFourFunctions f₁ f₂ f₃ f₄) (hg : HasFourFunctions g₁ g₂ g₃ g₄) :
    HasFourFunctions (fun x ↦ f₁ x * g₁ x) (fun x ↦ f₂ x * g₂ x)
      (fun x ↦ f₃ x * g₃ x) (fun x ↦ f₄ x * g₄ x) := by
  intro x y
  calc
    (f₁ x * g₁ x) * (f₂ y * g₂ y) = (f₁ x * f₂ y) * (g₁ x * g₂ y) := mul_mul_mul_comm ..
    _ ≤ (f₃ (x ⊔ y) * f₄ (x ⊓ y)) * (g₁ x * g₂ y) := by
      rw [mul_comm (f₁ x * f₂ y), mul_comm (f₃ (x ⊔ y) * f₄ (x ⊓ y))]
      exact mul_le_mul_right (hf x y) _
    _ ≤ (f₃ (x ⊔ y) * f₄ (x ⊓ y)) * (g₃ (x ⊔ y) * g₄ (x ⊓ y)) :=
      mul_le_mul_right (hg x y) _
    _ = (f₃ (x ⊔ y) * g₃ (x ⊔ y)) * (f₄ (x ⊓ y) * g₄ (x ⊓ y)) := mul_mul_mul_comm ..

/-- Pointwise product of two four-function tuples in a commutative monoid with zero and monotone
nonnegative multiplication (such as `ℝ`). -/
theorem HasFourFunctions.mul_of_nonneg [CommMonoidWithZero β] [Preorder β]
    [PosMulMono β] [MulPosMono β] {f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ : α → β}
    (hf : HasFourFunctions f₁ f₂ f₃ f₄) (hg : HasFourFunctions g₁ g₂ g₃ g₄)
    (hf₃ : ∀ x, 0 ≤ f₃ x) (hf₄ : ∀ x, 0 ≤ f₄ x)
    (hg₁ : ∀ x, 0 ≤ g₁ x) (hg₂ : ∀ x, 0 ≤ g₂ x) :
    HasFourFunctions (fun x ↦ f₁ x * g₁ x) (fun x ↦ f₂ x * g₂ x)
      (fun x ↦ f₃ x * g₃ x) (fun x ↦ f₄ x * g₄ x) := fun x y ↦ by
  calc
    (f₁ x * g₁ x) * (f₂ y * g₂ y) = (f₁ x * f₂ y) * (g₁ x * g₂ y) := mul_mul_mul_comm ..
    _ ≤ (f₃ (x ⊔ y) * f₄ (x ⊓ y)) * (g₃ (x ⊔ y) * g₄ (x ⊓ y)) :=
      mul_le_mul (hf x y) (hg x y) (mul_nonneg (hg₁ x) (hg₂ y))
        (mul_nonneg (hf₃ (x ⊔ y)) (hf₄ (x ⊓ y)))
    _ = (f₃ (x ⊔ y) * g₃ (x ⊔ y)) * (f₄ (x ⊓ y) * g₄ (x ⊓ y)) := mul_mul_mul_comm ..

/-- Precomposition of a four-function tuple with any lattice-homomorphic map `φ : γ → α`
preserving binary joins and meets. -/
theorem HasFourFunctions.comp {γ : Type*} [Lattice γ] [Mul β] [LE β]
    {f₁ f₂ f₃ f₄ : α → β} (h : HasFourFunctions f₁ f₂ f₃ f₄) {φ : γ → α}
    (hsup : ∀ x y : γ, φ (x ⊔ y) = φ x ⊔ φ y) (hinf : ∀ x y : γ, φ (x ⊓ y) = φ x ⊓ φ y) :
    HasFourFunctions (fun x ↦ f₁ (φ x)) (fun x ↦ f₂ (φ x))
      (fun x ↦ f₃ (φ x)) (fun x ↦ f₄ (φ x)) :=
  fun x y ↦ by simpa only [hsup, hinf] using h (φ x) (φ y)

/-- Passing from real-valued functions to `ENNReal.ofReal` preserves `HasFourFunctions` whenever
`f₃` is nonnegative. -/
theorem HasFourFunctions.ennreal_ofReal {f₁ f₂ f₃ f₄ : α → ℝ}
    (h : HasFourFunctions f₁ f₂ f₃ f₄) (hf₃ : ∀ x, 0 ≤ f₃ x) :
    HasFourFunctions (fun x ↦ ENNReal.ofReal (f₁ x)) (fun x ↦ ENNReal.ofReal (f₂ x))
      (fun x ↦ ENNReal.ofReal (f₃ x)) (fun x ↦ ENNReal.ofReal (f₄ x)) := by
  intro x y
  rcases le_or_gt 0 (f₁ x) with hx | hx
  · rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_mul (hf₃ (x ⊔ y))]
    exact ENNReal.ofReal_le_ofReal (h x y)
  · simp [ENNReal.ofReal_of_nonpos hx.le]

/-- Indicator functions of value `1` on subsets `A, B, C, D ⊆ α` satisfy `HasFourFunctions` in any
preordered type with `0 ≤ 1` and `0`-absorbing multiplication (including `ℝ≥0∞` and `ℝ`) whenever
`x ∈ A` and `y ∈ B` imply `x ⊔ y ∈ C` and `x ⊓ y ∈ D`. -/
theorem HasFourFunctions.indicator [MulZeroOneClass β] [Preorder β] [ZeroLEOneClass β]
    {A B C D : Set α} (h : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → x ⊔ y ∈ C ∧ x ⊓ y ∈ D) :
    HasFourFunctions (A.indicator (1 : α → β)) (B.indicator (1 : α → β))
      (C.indicator (1 : α → β)) (D.indicator (1 : α → β)) := by
  intro x y
  have hCD : (0 : β) ≤ C.indicator (1 : α → β) (x ⊔ y) * D.indicator (1 : α → β) (x ⊓ y) := by
    by_cases hC : x ⊔ y ∈ C <;> by_cases hD : x ⊓ y ∈ D <;> simp [hC, hD]
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ B
    · obtain ⟨hC, hD⟩ := h hx hy
      simp [hx, hy, hC, hD]
    · simpa [hy] using hCD
  · simpa [hx] using hCD

end Lattice

/-! ### One-dimensional base case on linear orders -/

section LinearOrder

variable {α : Type*} [LinearOrder α]

private lemma mul_add_mul_le_aux {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ≥0∞}
    (h₁₁ : a₁ * b₁ ≤ c₁ * d₁) (h₂₂ : a₂ * b₂ ≤ c₂ * d₂)
    (h₁₂ : a₁ * b₂ ≤ c₂ * d₁) (h₂₁ : a₂ * b₁ ≤ c₂ * d₁) :
    a₁ * b₂ + a₂ * b₁ ≤ c₁ * d₂ + c₂ * d₁ := by
  set u := a₁ * b₂
  set v := a₂ * b₁
  set z := c₁ * d₂
  set w := c₂ * d₁
  rcases eq_or_ne w 0 with hw0 | hw0
  · have hu0 : u = 0 := nonpos_iff_eq_zero.mp (h₁₂.trans_eq hw0)
    have hv0 : v = 0 := nonpos_iff_eq_zero.mp (h₂₁.trans_eq hw0)
    simp [hu0, hv0]
  rcases eq_or_ne w ⊤ with hwt | hwt
  · simp [hwt]
  rcases eq_or_ne z ⊤ with hzt | hzt
  · simp [hzt]
  have hut : u ≠ ⊤ := ne_top_of_le_ne_top hwt h₁₂
  have hvt : v ≠ ⊤ := ne_top_of_le_ne_top hwt h₂₁
  have huv : u * v ≤ z * w := by
    calc
      (a₁ * b₂) * (a₂ * b₁) = (a₁ * b₁) * (a₂ * b₂) := by ring
      _ ≤ (c₁ * d₁) * (c₂ * d₂) := mul_le_mul' h₁₁ h₂₂
      _ = (c₁ * d₂) * (c₂ * d₁) := by ring
  have hw_pos : 0 < w.toReal := ENNReal.toReal_pos hw0 hwt
  have hur : u.toReal ≤ w.toReal := (ENNReal.toReal_le_toReal hut hwt).2 h₁₂
  have hvr : v.toReal ≤ w.toReal := (ENNReal.toReal_le_toReal hvt hwt).2 h₂₁
  have huvr : u.toReal * v.toReal ≤ z.toReal * w.toReal := by
    simpa only [ENNReal.toReal_mul] using
      (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hut hvt) (ENNReal.mul_ne_top hzt hwt)).2 huv
  have hquad : w.toReal * (u.toReal + v.toReal) ≤ w.toReal * (z.toReal + w.toReal) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hur) (sub_nonneg.2 hvr)]
  have hsum_real : u.toReal + v.toReal ≤ z.toReal + w.toReal :=
    le_of_mul_le_mul_left hquad hw_pos
  rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨hut, hvt⟩)
    (ENNReal.add_ne_top.2 ⟨hzt, hwt⟩), ENNReal.toReal_add hut hvt, ENNReal.toReal_add hzt hwt]
  exact hsum_real

/-- Pointwise symmetrized `ℝ≥0∞` four-function inequality on any linear order:
`f₁ x * f₂ y + f₁ y * f₂ x ≤ f₃ x * f₄ y + f₃ y * f₄ x` for all `x, y : α`. -/
theorem HasFourFunctions.mul_add_mul_le {f₁ f₂ f₃ f₄ : α → ℝ≥0∞}
    (h : HasFourFunctions f₁ f₂ f₃ f₄) (x y : α) :
    f₁ x * f₂ y + f₁ y * f₂ x ≤ f₃ x * f₄ y + f₃ y * f₄ x := by
  rcases le_total x y with hxy | hyx
  · have h11 : f₁ x * f₂ x ≤ f₃ x * f₄ x := by simpa using h x x
    have h22 : f₁ y * f₂ y ≤ f₃ y * f₄ y := by simpa using h y y
    have h12 : f₁ x * f₂ y ≤ f₃ y * f₄ x := by
      simpa [sup_eq_right.2 hxy, inf_eq_left.2 hxy] using h x y
    have h21 : f₁ y * f₂ x ≤ f₃ y * f₄ x := by
      simpa [sup_eq_left.2 hxy, inf_eq_right.2 hxy] using h y x
    exact mul_add_mul_le_aux h11 h22 h12 h21
  · have h11 : f₁ y * f₂ y ≤ f₃ y * f₄ y := by simpa using h y y
    have h22 : f₁ x * f₂ x ≤ f₃ x * f₄ x := by simpa using h x x
    have h12 : f₁ y * f₂ x ≤ f₃ x * f₄ y := by
      simpa [sup_eq_right.2 hyx, inf_eq_left.2 hyx] using h y x
    have h21 : f₁ x * f₂ y ≤ f₃ x * f₄ y := by
      simpa [sup_eq_left.2 hyx, inf_eq_right.2 hyx] using h x y
    simpa only [add_comm] using mul_add_mul_le_aux h11 h22 h12 h21

/-- One-dimensional `ℝ≥0∞` four-function inequality on an arbitrary linearly ordered measurable
space `(α, μ)` (without `SFinite` or topological assumptions). -/
theorem HasFourFunctions.lintegral_mul_le_of_linearOrder [MeasurableSpace α] (μ : Measure α)
    {f₁ f₂ f₃ f₄ : α → ℝ≥0∞}
    (hf₁ : AEMeasurable f₁ μ) (hf₂ : AEMeasurable f₂ μ)
    (hf₃ : AEMeasurable f₃ μ) (hf₄ : AEMeasurable f₄ μ)
    (h : HasFourFunctions f₁ f₂ f₃ f₄) :
    (∫⁻ x, f₁ x ∂μ) * (∫⁻ x, f₂ x ∂μ) ≤ (∫⁻ x, f₃ x ∂μ) * (∫⁻ x, f₄ x ∂μ) := by
  set I₁ := ∫⁻ x, f₁ x ∂μ
  set I₂ := ∫⁻ x, f₂ x ∂μ
  set I₃ := ∫⁻ x, f₃ x ∂μ
  set I₄ := ∫⁻ x, f₄ x ∂μ
  have hstep1 : ∀ y : α, I₁ * f₂ y + f₁ y * I₂ ≤ I₃ * f₄ y + f₃ y * I₄ := fun y ↦ by
    have hmono : ∫⁻ x, (f₁ x * f₂ y + f₁ y * f₂ x) ∂μ ≤
        ∫⁻ x, (f₃ x * f₄ y + f₃ y * f₄ x) ∂μ :=
      lintegral_mono fun x ↦ h.mul_add_mul_le x y
    rwa [lintegral_add_left' (hf₁.mul_const _), lintegral_mul_const'' _ hf₁,
      lintegral_const_mul'' _ hf₂, lintegral_add_left' (hf₃.mul_const _),
      lintegral_mul_const'' _ hf₃, lintegral_const_mul'' _ hf₄] at hmono
  have hstep2 : ∫⁻ y, (I₁ * f₂ y + f₁ y * I₂) ∂μ ≤ ∫⁻ y, (I₃ * f₄ y + f₃ y * I₄) ∂μ :=
    lintegral_mono hstep1
  rw [lintegral_add_left' (hf₂.const_mul _), lintegral_const_mul'' _ hf₂,
    lintegral_mul_const'' _ hf₁, lintegral_add_left' (hf₄.const_mul _),
    lintegral_const_mul'' _ hf₄, lintegral_mul_const'' _ hf₃, ← two_mul, ← two_mul] at hstep2
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) ENNReal.ofNat_ne_top).mp hstep2

/-- One-dimensional real Bochner four-function inequality on an arbitrary linearly ordered
measurable space `(α, μ)` for nonnegative `μ`-almost-everywhere measurable functions with `f₃` and
`f₄` integrable. -/
theorem HasFourFunctions.integral_mul_le_of_linearOrder [MeasurableSpace α] (μ : Measure α)
    {f₁ f₂ f₃ f₄ : α → ℝ}
    (hf₁ : AEMeasurable f₁ μ) (hf₂ : AEMeasurable f₂ μ)
    (hf₃ : AEMeasurable f₃ μ) (hf₄ : AEMeasurable f₄ μ)
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x)
    (hf₃_nn : ∀ x, 0 ≤ f₃ x) (hf₄_nn : ∀ x, 0 ≤ f₄ x)
    (hf₃_int : Integrable f₃ μ) (hf₄_int : Integrable f₄ μ)
    (h : HasFourFunctions f₁ f₂ f₃ f₄) :
    (∫ x, f₁ x ∂μ) * (∫ x, f₂ x ∂μ) ≤ (∫ x, f₃ x ∂μ) * (∫ x, f₄ x ∂μ) := by
  have hL : (∫⁻ x, ENNReal.ofReal (f₁ x) ∂μ) * (∫⁻ x, ENNReal.ofReal (f₂ x) ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (f₃ x) ∂μ) * (∫⁻ x, ENNReal.ofReal (f₄ x) ∂μ) :=
    (h.ennreal_ofReal hf₃_nn).lintegral_mul_le_of_linearOrder μ
      hf₁.ennreal_ofReal hf₂.ennreal_ofReal hf₃.ennreal_ofReal hf₄.ennreal_ofReal
  have hL₃ : (∫⁻ x, ENNReal.ofReal (f₃ x) ∂μ) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf₃_int (Eventually.of_forall hf₃_nn)]
    exact ENNReal.ofReal_ne_top
  have hL₄ : (∫⁻ x, ENNReal.ofReal (f₄ x) ∂μ) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf₄_int (Eventually.of_forall hf₄_nn)]
    exact ENNReal.ofReal_ne_top
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf₁_nn) hf₁.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf₂_nn) hf₂.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf₃_nn) hf₃.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf₄_nn) hf₄.aestronglyMeasurable,
    ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hL₃ hL₄) hL

/-- Set-measure four-function inequality on an arbitrary linearly ordered measurable space
`(α, μ)`. -/
theorem measure_mul_le_of_linearOrder_of_sup_inf_mem [MeasurableSpace α] (μ : Measure α)
    {A B C D : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hD : MeasurableSet D)
    (h : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → x ⊔ y ∈ C ∧ x ⊓ y ∈ D) :
    μ A * μ B ≤ μ C * μ D := by
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hB,
    ← lintegral_indicator_one hC, ← lintegral_indicator_one hD]
  exact (HasFourFunctions.indicator (β := ℝ≥0∞) h).lintegral_mul_le_of_linearOrder μ
    (measurable_one.indicator hA).aemeasurable
    (measurable_one.indicator hB).aemeasurable
    (measurable_one.indicator hC).aemeasurable
    (measurable_one.indicator hD).aemeasurable

end LinearOrder

/-! ### Product tensorization and finite-product Karlin–Rinott theorem -/

/-- Integrating out a linearly ordered right factor `(β, ν)` preserves `HasFourFunctions` on an
arbitrary lattice `α` (without `SFinite` assumptions on `ν`). -/
theorem HasFourFunctions.lintegral_prod_right {α β : Type*} [Lattice α] [LinearOrder β]
    [MeasurableSpace α] [MeasurableSpace β] (ν : Measure β)
    {f₁ f₂ f₃ f₄ : α × β → ℝ≥0∞}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₃ : Measurable f₃) (hf₄ : Measurable f₄)
    (h : HasFourFunctions f₁ f₂ f₃ f₄) :
    HasFourFunctions (fun x ↦ ∫⁻ y, f₁ (x, y) ∂ν) (fun x ↦ ∫⁻ y, f₂ (x, y) ∂ν)
      (fun x ↦ ∫⁻ y, f₃ (x, y) ∂ν) (fun x ↦ ∫⁻ y, f₄ (x, y) ∂ν) := by
  intro x₁ x₂
  have hslice : HasFourFunctions (fun y ↦ f₁ (x₁, y)) (fun y ↦ f₂ (x₂, y))
      (fun y ↦ f₃ (x₁ ⊔ x₂, y)) (fun y ↦ f₄ (x₁ ⊓ x₂, y)) :=
    fun y₁ y₂ ↦ h (x₁, y₁) (x₂, y₂)
  exact hslice.lintegral_mul_le_of_linearOrder ν
    (hf₁.comp measurable_prodMk_left).aemeasurable
    (hf₂.comp measurable_prodMk_left).aemeasurable
    (hf₃.comp measurable_prodMk_left).aemeasurable
    (hf₄.comp measurable_prodMk_left).aemeasurable

/-- Binary product four-function inequality in `ℝ≥0∞` on `α × β` for linearly ordered spaces `α`
and `β` with `[SFinite ν]`. -/
theorem HasFourFunctions.lintegral_prod_mul_le {α β : Type*} [LinearOrder α] [LinearOrder β]
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite ν]
    {f₁ f₂ f₃ f₄ : α × β → ℝ≥0∞}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₃ : Measurable f₃) (hf₄ : Measurable f₄)
    (h : HasFourFunctions f₁ f₂ f₃ f₄) :
    (∫⁻ z, f₁ z ∂μ.prod ν) * (∫⁻ z, f₂ z ∂μ.prod ν) ≤
      (∫⁻ z, f₃ z ∂μ.prod ν) * (∫⁻ z, f₄ z ∂μ.prod ν) := by
  rw [lintegral_prod f₁ hf₁.aemeasurable, lintegral_prod f₂ hf₂.aemeasurable,
    lintegral_prod f₃ hf₃.aemeasurable, lintegral_prod f₄ hf₄.aemeasurable]
  exact (h.lintegral_prod_right ν hf₁ hf₂ hf₃ hf₄).lintegral_mul_le_of_linearOrder μ
    hf₁.lintegral_prod_right'.aemeasurable
    hf₂.lintegral_prod_right'.aemeasurable
    hf₃.lintegral_prod_right'.aemeasurable
    hf₄.lintegral_prod_right'.aemeasurable

private lemma lintegral_pi_fin_mul_le :
    ∀ (n : ℕ) {α : Fin n → Type*} [∀ i, LinearOrder (α i)] [∀ i, MeasurableSpace (α i)]
      (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
      {f₁ f₂ f₃ f₄ : (∀ i, α i) → ℝ≥0∞},
      Measurable f₁ → Measurable f₂ → Measurable f₃ → Measurable f₄ →
      HasFourFunctions f₁ f₂ f₃ f₄ →
      (∫⁻ x, f₁ x ∂Measure.pi μ) * (∫⁻ x, f₂ x ∂Measure.pi μ) ≤
        (∫⁻ x, f₃ x ∂Measure.pi μ) * (∫⁻ x, f₄ x ∂Measure.pi μ)
  | 0, α, _, _, μ, _, f₁, f₂, f₃, f₄, _, _, _, _, h => by
    let x₀ : ∀ i : Fin 0, α i := isEmptyElim
    have hx : ∀ y : ∀ i : Fin 0, α i, y = x₀ := fun y ↦ funext isEmptyElim
    rw [Measure.pi_of_empty μ x₀, lintegral_dirac' x₀ Subsingleton.measurable,
      lintegral_dirac' x₀ Subsingleton.measurable, lintegral_dirac' x₀ Subsingleton.measurable,
      lintegral_dirac' x₀ Subsingleton.measurable]
    simpa only [hx (x₀ ⊔ x₀), hx (x₀ ⊓ x₀)] using h x₀ x₀
  | n + 1, α, _, _, μ, _, f₁, f₂, f₃, f₄, hf₁, hf₂, hf₃, hf₄, h => by
    let μ' : ∀ j : Fin n, Measure (α j.succ) := fun j ↦ μ j.succ
    let e : (∀ j : Fin n, α j.succ) × α 0 ≃ᵐ (∀ i : Fin (n + 1), α i) :=
      MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove α 0).symm
    have he_mp : MeasurePreserving e ((Measure.pi μ').prod (μ 0)) (Measure.pi μ) :=
      ((measurePreserving_piFinSuccAbove μ 0).symm).comp Measure.measurePreserving_swap
    have he_sup : ∀ u v : (∀ j : Fin n, α j.succ) × α 0, e (u ⊔ v) = e u ⊔ e v := by
      intro u v
      ext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl
    have he_inf : ∀ u v : (∀ j : Fin n, α j.succ) × α 0, e (u ⊓ v) = e u ⊓ e v := by
      intro u v
      ext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl
    have hcomp : HasFourFunctions (f₁ ∘ e) (f₂ ∘ e) (f₃ ∘ e) (f₄ ∘ e) := h.comp he_sup he_inf
    have hm₁ : Measurable (f₁ ∘ e) := hf₁.comp e.measurable
    have hm₂ : Measurable (f₂ ∘ e) := hf₂.comp e.measurable
    have hm₃ : Measurable (f₃ ∘ e) := hf₃.comp e.measurable
    have hm₄ : Measurable (f₄ ∘ e) := hf₄.comp e.measurable
    rw [← he_mp.lintegral_comp_emb e.measurableEmbedding f₁,
      ← he_mp.lintegral_comp_emb e.measurableEmbedding f₂,
      ← he_mp.lintegral_comp_emb e.measurableEmbedding f₃,
      ← he_mp.lintegral_comp_emb e.measurableEmbedding f₄,
      lintegral_prod (fun a ↦ f₁ (e a)) hm₁.aemeasurable,
      lintegral_prod (fun a ↦ f₂ (e a)) hm₂.aemeasurable,
      lintegral_prod (fun a ↦ f₃ (e a)) hm₃.aemeasurable,
      lintegral_prod (fun a ↦ f₄ (e a)) hm₄.aemeasurable]
    exact lintegral_pi_fin_mul_le n μ'
      hm₁.lintegral_prod_right' hm₂.lintegral_prod_right'
      hm₃.lintegral_prod_right' hm₄.lintegral_prod_right'
      (hcomp.lintegral_prod_right (μ 0) hm₁ hm₂ hm₃ hm₄)

/-- Finite-product Karlin–Rinott inequality in `ℝ≥0∞` on `Measure.pi μ` for any finite family of
σ-finite measures on linearly ordered measurable spaces. -/
theorem HasFourFunctions.lintegral_pi_mul_le {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, LinearOrder (α i)] [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    {f₁ f₂ f₃ f₄ : (∀ i, α i) → ℝ≥0∞}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₃ : Measurable f₃) (hf₄ : Measurable f₄)
    (h : HasFourFunctions f₁ f₂ f₃ f₄) :
    (∫⁻ x, f₁ x ∂Measure.pi μ) * (∫⁻ x, f₂ x ∂Measure.pi μ) ≤
      (∫⁻ x, f₃ x ∂Measure.pi μ) * (∫⁻ x, f₄ x ∂Measure.pi μ) := by
  let e := (Fintype.equivFin ι).symm
  let Φ : (∀ j : Fin (Fintype.card ι), α (e j)) ≃ᵐ (∀ i, α i) :=
    MeasurableEquiv.piCongrLeft α e
  have hmp : MeasurePreserving Φ (Measure.pi fun j ↦ μ (e j)) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ e
  have hsup : ∀ u v : ∀ j : Fin (Fintype.card ι), α (e j), Φ (u ⊔ v) = Φ u ⊔ Φ v := by
    intro u v
    ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp [Φ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  have hinf : ∀ u v : ∀ j : Fin (Fintype.card ι), α (e j), Φ (u ⊓ v) = Φ u ⊓ Φ v := by
    intro u v
    ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp [Φ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [← hmp.lintegral_comp_emb Φ.measurableEmbedding f₁,
    ← hmp.lintegral_comp_emb Φ.measurableEmbedding f₂,
    ← hmp.lintegral_comp_emb Φ.measurableEmbedding f₃,
    ← hmp.lintegral_comp_emb Φ.measurableEmbedding f₄]
  exact lintegral_pi_fin_mul_le (Fintype.card ι) (fun j ↦ μ (e j))
    (hf₁.comp Φ.measurable) (hf₂.comp Φ.measurable)
    (hf₃.comp Φ.measurable) (hf₄.comp Φ.measurable)
    (h.comp hsup hinf)

/-- Real Bochner finite-product Karlin–Rinott inequality on `Measure.pi μ` for nonnegative
measurable functions `f₁, f₂, f₃, f₄ : (∀ i, α i) → ℝ` with `f₃` and `f₄` integrable (without
assuming `f₁` or `f₂` integrable a priori). -/
theorem HasFourFunctions.integral_pi_mul_le {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, LinearOrder (α i)] [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    {f₁ f₂ f₃ f₄ : (∀ i, α i) → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₃ : Measurable f₃) (hf₄ : Measurable f₄)
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x)
    (hf₃_nn : ∀ x, 0 ≤ f₃ x) (hf₄_nn : ∀ x, 0 ≤ f₄ x)
    (hf₃_int : Integrable f₃ (Measure.pi μ)) (hf₄_int : Integrable f₄ (Measure.pi μ))
    (h : HasFourFunctions f₁ f₂ f₃ f₄) :
    (∫ x, f₁ x ∂Measure.pi μ) * (∫ x, f₂ x ∂Measure.pi μ) ≤
      (∫ x, f₃ x ∂Measure.pi μ) * (∫ x, f₄ x ∂Measure.pi μ) := by
  have hL : (∫⁻ x, ENNReal.ofReal (f₁ x) ∂Measure.pi μ) *
        (∫⁻ x, ENNReal.ofReal (f₂ x) ∂Measure.pi μ) ≤
      (∫⁻ x, ENNReal.ofReal (f₃ x) ∂Measure.pi μ) *
        (∫⁻ x, ENNReal.ofReal (f₄ x) ∂Measure.pi μ) :=
    (h.ennreal_ofReal hf₃_nn).lintegral_pi_mul_le μ
      hf₁.ennreal_ofReal hf₂.ennreal_ofReal hf₃.ennreal_ofReal hf₄.ennreal_ofReal
  have hL₃ : (∫⁻ x, ENNReal.ofReal (f₃ x) ∂Measure.pi μ) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf₃_int (Eventually.of_forall hf₃_nn)]
    exact ENNReal.ofReal_ne_top
  have hL₄ : (∫⁻ x, ENNReal.ofReal (f₄ x) ∂Measure.pi μ) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf₄_int (Eventually.of_forall hf₄_nn)]
    exact ENNReal.ofReal_ne_top
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf₁_nn) hf₁.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf₂_nn) hf₂.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf₃_nn) hf₃.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf₄_nn) hf₄.aestronglyMeasurable,
    ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hL₃ hL₄) hL

/-- Set-measure finite-product Karlin–Rinott inequality on `Measure.pi μ` for measurable subsets
`A, B, C, D ⊆ ∀ i, α i` satisfying `x ⊔ y ∈ C ∧ x ⊓ y ∈ D` for all `x ∈ A` and `y ∈ B`. -/
theorem measure_pi_mul_le_of_sup_inf_mem {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, LinearOrder (α i)] [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    {A B C D : Set (∀ i, α i)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hD : MeasurableSet D)
    (h : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → x ⊔ y ∈ C ∧ x ⊓ y ∈ D) :
    Measure.pi μ A * Measure.pi μ B ≤ Measure.pi μ C * Measure.pi μ D := by
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hB,
    ← lintegral_indicator_one hC, ← lintegral_indicator_one hD]
  exact (HasFourFunctions.indicator (β := ℝ≥0∞) h).lintegral_pi_mul_le μ
    (measurable_one.indicator hA) (measurable_one.indicator hB)
    (measurable_one.indicator hC) (measurable_one.indicator hD)

/-! ### Euclidean product pushforward and standard Gaussian specializations -/

section EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- Karlin–Rinott `ℝ≥0∞` inequality on `EuclideanSpace ℝ ι` (with its coordinatewise lattice
structure) for the pushforward of a finite product measure `Measure.pi μ` along
`(EuclideanSpace.equiv ι ℝ).symm`. -/
theorem HasFourFunctions.lintegral_map_euclideanSpace_pi_mul_le
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    {f₁ f₂ f₃ f₄ : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₃ : Measurable f₃) (hf₄ : Measurable f₄)
    (h : HasFourFunctions f₁ f₂ f₃ f₄) :
    (∫⁻ x, f₁ x ∂(Measure.pi μ).map (EuclideanSpace.equiv ι ℝ).symm) *
      (∫⁻ x, f₂ x ∂(Measure.pi μ).map (EuclideanSpace.equiv ι ℝ).symm) ≤
    (∫⁻ x, f₃ x ∂(Measure.pi μ).map (EuclideanSpace.equiv ι ℝ).symm) *
      (∫⁻ x, f₄ x ∂(Measure.pi μ).map (EuclideanSpace.equiv ι ℝ).symm) := by
  have hm : Measurable (EuclideanSpace.equiv ι ℝ).symm := WithLp.measurable_toLp 2 (ι → ℝ)
  rw [lintegral_map hf₁ hm, lintegral_map hf₂ hm, lintegral_map hf₃ hm, lintegral_map hf₄ hm]
  exact (h.comp (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).lintegral_pi_mul_le μ
    (hf₁.comp hm) (hf₂.comp hm) (hf₃.comp hm) (hf₄.comp hm)

/-- Real Bochner Karlin–Rinott inequality on `EuclideanSpace ℝ ι` for the pushforward of
`Measure.pi μ` along `(EuclideanSpace.equiv ι ℝ).symm`. -/
theorem HasFourFunctions.integral_map_euclideanSpace_pi_mul_le
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    {f₁ f₂ f₃ f₄ : EuclideanSpace ℝ ι → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₃ : Measurable f₃) (hf₄ : Measurable f₄)
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x)
    (hf₃_nn : ∀ x, 0 ≤ f₃ x) (hf₄_nn : ∀ x, 0 ≤ f₄ x)
    (hf₃_int : Integrable f₃ ((Measure.pi μ).map (EuclideanSpace.equiv ι ℝ).symm))
    (hf₄_int : Integrable f₄ ((Measure.pi μ).map (EuclideanSpace.equiv ι ℝ).symm))
    (h : HasFourFunctions f₁ f₂ f₃ f₄) :
    (∫ x, f₁ x ∂(Measure.pi μ).map (EuclideanSpace.equiv ι ℝ).symm) *
      (∫ x, f₂ x ∂(Measure.pi μ).map (EuclideanSpace.equiv ι ℝ).symm) ≤
    (∫ x, f₃ x ∂(Measure.pi μ).map (EuclideanSpace.equiv ι ℝ).symm) *
      (∫ x, f₄ x ∂(Measure.pi μ).map (EuclideanSpace.equiv ι ℝ).symm) := by
  let e : (ι → ℝ) ≃ᵐ EuclideanSpace ℝ ι := MeasurableEquiv.toLp 2 (ι → ℝ)
  have he : ⇑(EuclideanSpace.equiv ι ℝ).symm = ⇑e := rfl
  rw [he] at hf₃_int hf₄_int ⊢
  rw [e.measurableEmbedding.integral_map, e.measurableEmbedding.integral_map,
    e.measurableEmbedding.integral_map, e.measurableEmbedding.integral_map]
  exact (h.comp (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).integral_pi_mul_le μ
    (hf₁.comp e.measurable) (hf₂.comp e.measurable)
    (hf₃.comp e.measurable) (hf₄.comp e.measurable)
    (fun u ↦ hf₁_nn (e u)) (fun u ↦ hf₂_nn (e u))
    (fun u ↦ hf₃_nn (e u)) (fun u ↦ hf₄_nn (e u))
    (e.measurableEmbedding.integrable_map_iff.mp hf₃_int)
    (e.measurableEmbedding.integrable_map_iff.mp hf₄_int)

/-- Set-measure Karlin–Rinott inequality on `EuclideanSpace ℝ ι` for the pushforward of
`Measure.pi μ` along `(EuclideanSpace.equiv ι ℝ).symm`. -/
theorem measure_map_euclideanSpace_pi_mul_le_of_sup_inf_mem
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    {A B C D : Set (EuclideanSpace ℝ ι)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hD : MeasurableSet D)
    (h : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → x ⊔ y ∈ C ∧ x ⊓ y ∈ D) :
    (Measure.pi μ).map (EuclideanSpace.equiv ι ℝ).symm A *
      (Measure.pi μ).map (EuclideanSpace.equiv ι ℝ).symm B ≤
    (Measure.pi μ).map (EuclideanSpace.equiv ι ℝ).symm C *
      (Measure.pi μ).map (EuclideanSpace.equiv ι ℝ).symm D := by
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hB,
    ← lintegral_indicator_one hC, ← lintegral_indicator_one hD]
  exact (HasFourFunctions.indicator (β := ℝ≥0∞) h).lintegral_map_euclideanSpace_pi_mul_le μ
    (measurable_one.indicator hA) (measurable_one.indicator hB)
    (measurable_one.indicator hC) (measurable_one.indicator hD)

/-- Karlin–Rinott `ℝ≥0∞` inequality for the standard multivariate Gaussian measure
`ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem HasFourFunctions.lintegral_stdGaussian_mul_le
    {f₁ f₂ f₃ f₄ : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₃ : Measurable f₃) (hf₄ : Measurable f₄)
    (h : HasFourFunctions f₁ f₂ f₃ f₄) :
    (∫⁻ x, f₁ x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) *
      (∫⁻ x, f₂ x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) ≤
    (∫⁻ x, f₃ x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) *
      (∫⁻ x, f₄ x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian]
  exact h.lintegral_map_euclideanSpace_pi_mul_le _ hf₁ hf₂ hf₃ hf₄

/-- Real Bochner Karlin–Rinott inequality for the standard multivariate Gaussian measure
`ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem HasFourFunctions.integral_stdGaussian_mul_le
    {f₁ f₂ f₃ f₄ : EuclideanSpace ℝ ι → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₃ : Measurable f₃) (hf₄ : Measurable f₄)
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x)
    (hf₃_nn : ∀ x, 0 ≤ f₃ x) (hf₄_nn : ∀ x, 0 ≤ f₄ x)
    (hf₃_int : Integrable f₃ (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)))
    (hf₄_int : Integrable f₄ (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)))
    (h : HasFourFunctions f₁ f₂ f₃ f₄) :
    (∫ x, f₁ x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) *
      (∫ x, f₂ x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) ≤
    (∫ x, f₃ x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) *
      (∫ x, f₄ x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian] at hf₃_int hf₄_int ⊢
  exact h.integral_map_euclideanSpace_pi_mul_le _ hf₁ hf₂ hf₃ hf₄
    hf₁_nn hf₂_nn hf₃_nn hf₄_nn hf₃_int hf₄_int

/-- Set-measure Karlin–Rinott inequality in `ℝ≥0∞` for the standard multivariate Gaussian measure
`ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem stdGaussian_mul_le_of_sup_inf_mem
    {A B C D : Set (EuclideanSpace ℝ ι)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hD : MeasurableSet D)
    (h : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → x ⊔ y ∈ C ∧ x ⊓ y ∈ D) :
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι) A *
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι) B ≤
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι) C *
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι) D := by
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian]
  exact measure_map_euclideanSpace_pi_mul_le_of_sup_inf_mem _ hA hB hC hD h

/-- Real-valued probability Karlin–Rinott inequality for the standard multivariate Gaussian measure
`ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem stdGaussian_real_mul_le_of_sup_inf_mem
    {A B C D : Set (EuclideanSpace ℝ ι)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hD : MeasurableSet D)
    (h : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → x ⊔ y ∈ C ∧ x ⊓ y ∈ D) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).real A *
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).real B ≤
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).real C *
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).real D := by
  simp only [measureReal_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (stdGaussian_mul_le_of_sup_inf_mem hA hB hC hD h)

end EuclideanSpace

/-! ### Non-vacuity witnesses and hypothesis sharpness counterexamples -/

/-- Positive interval witness on `(ℝ, volume)`: the indicator functions of `A = [0, 1]`,
`B = [1, 2]`, `C = [1, 3]`, and `D = [0, 1]` satisfy `HasFourFunctions` with strictly positive
product of integrals `0 < 1 = (∫ f₁) * (∫ f₂) < 2 = (∫ f₃) * (∫ f₄)`. -/
theorem karlinRinott_Icc_witness :
    let A : Set ℝ := Set.Icc 0 1
    let B : Set ℝ := Set.Icc 1 2
    let C : Set ℝ := Set.Icc 1 3
    let D : Set ℝ := Set.Icc 0 1
    HasFourFunctions (A.indicator (1 : ℝ → ℝ)) (B.indicator (1 : ℝ → ℝ))
      (C.indicator (1 : ℝ → ℝ)) (D.indicator (1 : ℝ → ℝ)) ∧
    0 < (∫ x, A.indicator (1 : ℝ → ℝ) x) * (∫ x, B.indicator (1 : ℝ → ℝ) x) ∧
    (∫ x, A.indicator (1 : ℝ → ℝ) x) * (∫ x, B.indicator (1 : ℝ → ℝ) x) <
      (∫ x, C.indicator (1 : ℝ → ℝ) x) * (∫ x, D.indicator (1 : ℝ → ℝ) x) := by
  dsimp only
  have hfour : HasFourFunctions ((Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ))
      ((Set.Icc (1 : ℝ) 2).indicator (1 : ℝ → ℝ))
      ((Set.Icc (1 : ℝ) 3).indicator (1 : ℝ → ℝ))
      ((Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) := by
    refine HasFourFunctions.indicator fun x hx y hy ↦ ?_
    simp only [Set.mem_Icc] at hx hy ⊢
    exact ⟨⟨by linarith [le_max_right x y], max_le (by linarith) (by linarith)⟩,
      ⟨le_min hx.1 (by linarith), by linarith [min_le_left x y]⟩⟩
  have hint01 : ∫ x : ℝ, (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x = 1 := by
    rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hint12 : ∫ x : ℝ, (Set.Icc (1 : ℝ) 2).indicator (1 : ℝ → ℝ) x = 1 := by
    rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hint13 : ∫ x : ℝ, (Set.Icc (1 : ℝ) 3).indicator (1 : ℝ → ℝ) x = 2 := by
    rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  refine ⟨hfour, ?_, ?_⟩ <;> rw [hint01, hint12] <;> norm_num [hint13]

/-- Non-product measure counterexample: on `ℝ × ℝ` equipped with the anti-diagonal probability
measure `μ = (1 / 2) • dirac (0, 1) + (1 / 2) • dirac (1, 0)`, the singleton indicators of
`A = {(0, 1)}`, `B = {(1, 0)}`, `C = {(1, 1)}`, and `D = {(0, 0)}` are measurable and satisfy
`HasFourFunctions`, yet `μ C * μ D = 0 < 1 / 4 = μ A * μ B`. -/
theorem karlinRinott_not_prod_counterexample :
    let μ : Measure (ℝ × ℝ) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (1 : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), (0 : ℝ))
    let A : Set (ℝ × ℝ) := {((0 : ℝ), (1 : ℝ))}
    let B : Set (ℝ × ℝ) := {((1 : ℝ), (0 : ℝ))}
    let C : Set (ℝ × ℝ) := {((1 : ℝ), (1 : ℝ))}
    let D : Set (ℝ × ℝ) := {((0 : ℝ), (0 : ℝ))}
    IsProbabilityMeasure μ ∧
    HasFourFunctions (A.indicator (1 : ℝ × ℝ → ℝ≥0∞)) (B.indicator (1 : ℝ × ℝ → ℝ≥0∞))
      (C.indicator (1 : ℝ × ℝ → ℝ≥0∞)) (D.indicator (1 : ℝ × ℝ → ℝ≥0∞)) ∧
    μ C * μ D < μ A * μ B := by
  dsimp only
  set μ : Measure (ℝ × ℝ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (1 : ℝ)) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), (0 : ℝ))
  set A : Set (ℝ × ℝ) := {((0 : ℝ), (1 : ℝ))}
  set B : Set (ℝ × ℝ) := {((1 : ℝ), (0 : ℝ))}
  set C : Set (ℝ × ℝ) := {((1 : ℝ), (1 : ℝ))}
  set D : Set (ℝ × ℝ) := {((0 : ℝ), (0 : ℝ))}
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, FunLike.coe_add, smul_apply, Pi.add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
      smul_eq_mul, mul_one, ← two_mul, one_div]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hfour : HasFourFunctions (A.indicator (1 : ℝ × ℝ → ℝ≥0∞))
      (B.indicator (1 : ℝ × ℝ → ℝ≥0∞))
      (C.indicator (1 : ℝ × ℝ → ℝ≥0∞))
      (D.indicator (1 : ℝ × ℝ → ℝ≥0∞)) := by
    refine HasFourFunctions.indicator fun x hx y hy ↦ ?_
    rcases Set.mem_singleton_iff.mp hx with rfl
    rcases Set.mem_singleton_iff.mp hy with rfl
    simp [C, D]
  have hA : μ A = 1 / 2 := by
    simp [μ, A, Prod.ext_iff]
  have hB : μ B = 1 / 2 := by
    simp [μ, B, Prod.ext_iff]
  have hC : μ C = 0 := by
    simp [μ, C, Prod.ext_iff]
  have hD : μ D = 0 := by
    simp [μ, D, Prod.ext_iff]
  refine ⟨hprob, hfour, ?_⟩
  rw [hA, hB, hC, hD]
  norm_num

/-- Sharpness of `Integrable f₃` in the real Bochner Karlin–Rinott inequality: on `(ℝ, volume)`,
the nonnegative measurable functions `f₁ = f₂ = f₄ = (Set.Icc 0 1).indicator 1` and `f₃ = 1`
satisfy `HasFourFunctions f₁ f₂ f₃ f₄` and `Integrable f₄ volume`, but `f₃` is not Lebesgue
integrable (so `∫ x, f₃ x = 0` by totalization) and
`(∫ x, f₃ x) * (∫ x, f₄ x) = 0 < 1 = (∫ x, f₁ x) * (∫ x, f₂ x)`. -/
theorem karlinRinott_bochner_not_integrable_counterexample :
    let f₁ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator 1
    let f₃ : ℝ → ℝ := 1
    Measurable f₁ ∧ Measurable f₃ ∧
    (∀ x, 0 ≤ f₁ x) ∧ (∀ x, 0 ≤ f₃ x) ∧
    Integrable f₁ volume ∧ ¬ Integrable f₃ volume ∧
    HasFourFunctions f₁ f₁ f₃ f₁ ∧
    (∫ x, f₃ x) * (∫ x, f₁ x) < (∫ x, f₁ x) * (∫ x, f₁ x) := by
  dsimp only
  set f₁ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator 1
  set f₃ : ℝ → ℝ := 1
  have hf₁_meas : Measurable f₁ := measurable_const.indicator measurableSet_Icc
  have hf₃_meas : Measurable f₃ := measurable_const
  have hf₁_nn : ∀ x, 0 ≤ f₁ x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hf₃_nn : ∀ x, 0 ≤ f₃ x := fun _ ↦ zero_le_one
  have hf₁_int : Integrable f₁ volume :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have hf₃_nint : ¬ Integrable f₃ volume := by
    change ¬ Integrable (fun _ : ℝ ↦ (1 : ℝ)) volume
    simp [integrable_const_iff, isFiniteMeasure_iff]
  have hfour : HasFourFunctions f₁ f₁ f₃ f₁ := by
    have hf₃_eq : f₃ = (Set.univ : Set ℝ).indicator (1 : ℝ → ℝ) := by ext; simp [f₃]
    rw [hf₃_eq]
    refine HasFourFunctions.indicator fun x hx y hy ↦ ⟨trivial, ?_⟩
    simp only [Set.mem_Icc] at hx hy ⊢
    exact ⟨le_min hx.1 hy.1, (min_le_left x y).trans hx.2⟩
  have hint₁ : ∫ x : ℝ, f₁ x = 1 := by
    change ∫ x : ℝ, (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x = 1
    rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hint₃ : ∫ x : ℝ, f₃ x = 0 := integral_undef hf₃_nint
  refine ⟨hf₁_meas, hf₃_meas, hf₁_nn, hf₃_nn, hf₁_int, hf₃_nint, hfour, ?_⟩
  rw [hint₁, hint₃]
  norm_num

end MeasureTheory
