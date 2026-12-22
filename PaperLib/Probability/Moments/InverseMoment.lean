module

public import PaperLib.LinearAlgebra.Matrix.BlockBorder
public import PaperLib.Probability.Moments.Hamburger
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Probability.Moments.Determinacy

/-!
# Inverse-Moment Determinacy, Bordered Hankel Recursion, and Lognormal Orthogonalization

Three connected components of inverse-moment analysis and orthogonalization under standard Lean
axioms:

1. **Govindarajulu inverse-moment determinacy**: exponential-series integrability from summable
   absolute inverse moments and uniqueness of measures and CDFs supported away from zero.
2. **Bordered Hankel Schur-complement recursion and Gram–Schmidt orthonormalization**: bordering
   `MeasureTheory.hankelMatrix` via `Matrix.blockBorder`, recursive Schur complements
   `MeasureTheory.hankelSchur`, orthonormal vectors `MeasureTheory.hankelOrthoVec`, determinant &
   positive-definiteness criteria, outer-product inverse recurrences, and `L²(μ)`-orthonormality.
3. **Lognormal inverse moments and Vandermonde closed form**: exact lognormal inverse moments,
   Hankel–Vandermonde factorization, Schur complements, and the closed-form coefficients.

## References

* Zheng Shi, Haichuan Ding, Shaodan Ma, Kam-Weng Tam, Su Pan, *Inverse Moment Matching Based
  Analysis of Cooperative HARQ-IR over Time-Correlated Nakagami Fading Channels*,
  arXiv:2209.10946 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped BigOperators ENNReal NNReal Matrix InnerProductSpace Polynomial

/-! ### 1. Govindarajulu Inverse-Moment Uniqueness -/

namespace ProbabilityTheory

/-- **Exponential integrability of `|x⁻¹|` from summable absolute inverse moments**: if
`s ≥ 0`, every `|x|⁻¹ ^ n` is `μ`-integrable, and `∑ (∫ |x|⁻¹ ^ n dμ) * s ^ n / n!`
converges, then `x ↦ Real.exp (s * |x⁻¹|)` is `μ`-integrable. -/
theorem integrable_exp_mul_abs_inv_of_summable {μ : Measure ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x|⁻¹ ^ n) μ)
    (hsum : Summable fun n : ℕ ↦ (∫ x : ℝ, |x|⁻¹ ^ n ∂μ) * s ^ n / (n.factorial : ℝ)) :
    Integrable (fun x : ℝ ↦ Real.exp (s * |x⁻¹|)) μ := by
  have hmeas_ai : Measurable (fun x : ℝ ↦ |x⁻¹|) :=
    continuous_abs.measurable.comp measurable_id.inv
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (s * |x⁻¹|)) μ :=
    (Real.measurable_exp.comp (measurable_const.mul hmeas_ai)).aestronglyMeasurable
  have hterm_nn : ∀ (n : ℕ) (x : ℝ), 0 ≤ (s * |x⁻¹|) ^ n / (n.factorial : ℝ) := fun n x ↦
    div_nonneg (pow_nonneg (mul_nonneg hs (abs_nonneg _)) n) (Nat.cast_nonneg _)
  have hexp_tsum : ∀ x : ℝ, ENNReal.ofReal (Real.exp (s * |x⁻¹|)) =
      ∑' n : ℕ, ENNReal.ofReal ((s * |x⁻¹|) ^ n / (n.factorial : ℝ)) := fun x ↦ by
    have hsum_x : Summable fun n : ℕ ↦ (s * |x⁻¹|) ^ n / (n.factorial : ℝ) := by
      simpa [div_eq_inv_mul] using
        (NormedSpace.expSeries_summable' (𝕂 := ℝ) (𝔸 := ℝ) (s * |x⁻¹|))
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hterm_nn n x) hsum_x
  have hlint_term : ∀ n : ℕ,
      ∫⁻ x, ENNReal.ofReal ((s * |x⁻¹|) ^ n / (n.factorial : ℝ)) ∂μ =
        ENNReal.ofReal ((∫ x : ℝ, |x|⁻¹ ^ n ∂μ) * s ^ n / (n.factorial : ℝ)) := fun n ↦ by
    have hrew : (fun x : ℝ ↦ (s * |x⁻¹|) ^ n / (n.factorial : ℝ)) =
        fun x : ℝ ↦ |x|⁻¹ ^ n * (s ^ n / (n.factorial : ℝ)) := by
      ext x; rw [mul_pow, abs_inv]; ring
    have hint_lhs : Integrable (fun x : ℝ ↦ (s * |x⁻¹|) ^ n / (n.factorial : ℝ)) μ := by
      rw [hrew]; exact (hint n).mul_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs (Filter.Eventually.of_forall (hterm_nn n)),
      hrew, integral_mul_const, mul_div_assoc']
  have hsum_nn : ∀ n : ℕ, 0 ≤ (∫ x : ℝ, |x|⁻¹ ^ n ∂μ) * s ^ n / (n.factorial : ℝ) := fun n ↦
    div_nonneg (mul_nonneg (integral_nonneg fun _ ↦ pow_nonneg (inv_nonneg.mpr (abs_nonneg _)) n)
      (pow_nonneg hs n)) (Nat.cast_nonneg _)
  have hlint_lt : ∫⁻ x, ENNReal.ofReal (Real.exp (s * |x⁻¹|)) ∂μ < ⊤ := by
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (s * |x⁻¹|)) ∂μ
      _ = ∫⁻ x, ∑' n : ℕ, ENNReal.ofReal ((s * |x⁻¹|) ^ n / (n.factorial : ℝ)) ∂μ :=
          lintegral_congr hexp_tsum
      _ = ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal ((s * |x⁻¹|) ^ n / (n.factorial : ℝ)) ∂μ :=
          lintegral_tsum fun n ↦
            (((measurable_const.mul hmeas_ai).pow_const n).div_const _).ennreal_ofReal.aemeasurable
      _ = ∑' n : ℕ, ENNReal.ofReal ((∫ x : ℝ, |x|⁻¹ ^ n ∂μ) * s ^ n / (n.factorial : ℝ)) :=
          tsum_congr hlint_term
      _ = ENNReal.ofReal (∑' n : ℕ, (∫ x : ℝ, |x|⁻¹ ^ n ∂μ) * s ^ n / (n.factorial : ℝ)) :=
          (ENNReal.ofReal_tsum_of_nonneg hsum_nn hsum).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact ⟨hmeas, hasFiniteIntegral_iff_eNorm.mpr (by
    simpa [Real.eNorm_eq_ofReal (Real.exp_pos _).le] using hlint_lt)⟩

/-- **Inverse-moment determinacy under exponential integrability of `|x⁻¹|`**: two Borel measures on
`ℝ` giving zero mass to `{0}`, having finite exponential moments `∫ exp (s * |x⁻¹|) dμ` for some
`s > 0`, and sharing all inverse moments `∫ (x⁻¹) ^ n` are equal. -/
theorem eq_of_forall_integral_inv_pow_eq_of_exists_integrable_exp {μ ν : Measure ℝ}
    (hμ0 : ∀ᵐ x ∂μ, x ≠ 0) (hν0 : ∀ᵐ x ∂ν, x ≠ 0)
    (hμ : ∃ s : ℝ, 0 < s ∧ Integrable (fun x : ℝ ↦ Real.exp (s * |x⁻¹|)) μ)
    (hν : ∃ s : ℝ, 0 < s ∧ Integrable (fun x : ℝ ↦ Real.exp (s * |x⁻¹|)) ν)
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x⁻¹ ^ n ∂μ = ∫ x : ℝ, x⁻¹ ^ n ∂ν) : μ = ν := by
  have hmeas_inv : Measurable (fun x : ℝ ↦ x⁻¹) := measurable_id.inv
  obtain ⟨s₁, hs₁, hint₁⟩ := hμ; obtain ⟨s₂, hs₂, hint₂⟩ := hν
  have hexp_meas : ∀ (s : ℝ) (ρ : Measure ℝ),
      AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (s * |y|)) ρ := fun s _ ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
  have hμ' : ∃ s : ℝ, 0 < s ∧ Integrable (fun y : ℝ ↦ Real.exp (s * |y|)) (μ.map (·⁻¹)) :=
    ⟨s₁, hs₁,
      (integrable_map_measure (hexp_meas s₁ (μ.map (·⁻¹))) hmeas_inv.aemeasurable).mpr hint₁⟩
  have hν' : ∃ s : ℝ, 0 < s ∧ Integrable (fun y : ℝ ↦ Real.exp (s * |y|)) (ν.map (·⁻¹)) :=
    ⟨s₂, hs₂,
      (integrable_map_measure (hexp_meas s₂ (ν.map (·⁻¹))) hmeas_inv.aemeasurable).mpr hint₂⟩
  have hmom' : ∀ n : ℕ, ∫ y : ℝ, y ^ n ∂(μ.map (·⁻¹)) = ∫ y : ℝ, y ^ n ∂(ν.map (·⁻¹)) :=
    fun n ↦ by
      rw [integral_map hmeas_inv.aemeasurable (continuous_pow n).aestronglyMeasurable,
        integral_map hmeas_inv.aemeasurable (continuous_pow n).aestronglyMeasurable]; exact hmom n
  have hmap : μ.map (·⁻¹) = ν.map (·⁻¹) :=
    TauCeti.Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp hμ' hν' hmom'
  have hrecover : ∀ ρ : Measure ℝ, (∀ᵐ x ∂ρ, x ≠ 0) → (ρ.map (·⁻¹)).map (·⁻¹) = ρ := fun ρ hρ0 ↦ by
    rw [Measure.map_map hmeas_inv hmeas_inv]
    exact (Measure.map_congr (hρ0.mono fun x _ ↦ inv_inv x)).trans Measure.map_id
  rw [← hrecover μ hμ0, ← hrecover ν hν0, hmap]

/-- **Two-sided Govindarajulu inverse-moment uniqueness**: two measures supported on `ℝ \ {0}`
with summable absolute inverse-moment generating series and matching inverse moments are equal. -/
theorem eq_of_forall_integral_inv_pow_eq_of_abs_summable {μ ν : Measure ℝ}
    (hμ0 : ∀ᵐ x ∂μ, x ≠ 0) (hν0 : ∀ᵐ x ∂ν, x ≠ 0) {s : ℝ} (hs : 0 < s)
    (hint_μ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x|⁻¹ ^ n) μ)
    (hint_ν : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x|⁻¹ ^ n) ν)
    (hsum_μ : Summable fun n : ℕ ↦ (∫ x : ℝ, |x|⁻¹ ^ n ∂μ) * s ^ n / (n.factorial : ℝ))
    (hsum_ν : Summable fun n : ℕ ↦ (∫ x : ℝ, |x|⁻¹ ^ n ∂ν) * s ^ n / (n.factorial : ℝ))
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x⁻¹ ^ n ∂μ = ∫ x : ℝ, x⁻¹ ^ n ∂ν) : μ = ν :=
  eq_of_forall_integral_inv_pow_eq_of_exists_integrable_exp hμ0 hν0
    ⟨s, hs, integrable_exp_mul_abs_inv_of_summable hs.le hint_μ hsum_μ⟩
    ⟨s, hs, integrable_exp_mul_abs_inv_of_summable hs.le hint_ν hsum_ν⟩ hmom

/-- **Govindarajulu (1962) inverse-moment uniqueness on `(0, ∞)`**: if `μ` and `ν` are supported
on `(0, ∞)`, all inverse powers `(x⁻¹) ^ n` are integrable for both,
`∑ (∫ x⁻¹ ^ n dμ) * s ^ n / n!` converges for some `s > 0`, and `∫ x⁻¹ ^ n dμ = ∫ x⁻¹ ^ n dν`
for every `n`, then `μ = ν`. -/
theorem eq_of_forall_integral_inv_pow_eq_of_summable {μ ν : Measure ℝ}
    (hμ_pos : ∀ᵐ x ∂μ, 0 < x) (hν_pos : ∀ᵐ x ∂ν, 0 < x) {s : ℝ} (hs : 0 < s)
    (hint_μ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x⁻¹ ^ n) μ)
    (hint_ν : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x⁻¹ ^ n) ν)
    (hsum : Summable fun n : ℕ ↦ (∫ x : ℝ, x⁻¹ ^ n ∂μ) * s ^ n / (n.factorial : ℝ))
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x⁻¹ ^ n ∂μ = ∫ x : ℝ, x⁻¹ ^ n ∂ν) : μ = ν := by
  have hμ_abs : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x|⁻¹ ^ n) μ := fun n ↦
    (hint_μ n).congr (hμ_pos.mono fun x hx ↦ by simp [abs_of_pos hx])
  have hν_abs : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x|⁻¹ ^ n) ν := fun n ↦
    (hint_ν n).congr (hν_pos.mono fun x hx ↦ by simp [abs_of_pos hx])
  have heq_μ : ∀ n : ℕ, ∫ x : ℝ, |x|⁻¹ ^ n ∂μ = ∫ x : ℝ, x⁻¹ ^ n ∂μ := fun n ↦
    integral_congr_ae (hμ_pos.mono fun x hx ↦ by simp [abs_of_pos hx])
  have heq_ν : ∀ n : ℕ, ∫ x : ℝ, |x|⁻¹ ^ n ∂ν = ∫ x : ℝ, x⁻¹ ^ n ∂ν := fun n ↦
    integral_congr_ae (hν_pos.mono fun x hx ↦ by simp [abs_of_pos hx])
  exact eq_of_forall_integral_inv_pow_eq_of_abs_summable
    (hμ_pos.mono fun _ hx ↦ hx.ne') (hν_pos.mono fun _ hx ↦ hx.ne') hs hμ_abs hν_abs
    (by simpa only [heq_μ] using hsum) (by simpa only [heq_ν, ← hmom] using hsum) hmom

/-- **Govindarajulu CDF uniqueness on `(0, ∞)`**: under the hypotheses of
`eq_of_forall_integral_inv_pow_eq_of_summable`, the cumulative distribution functions coincide. -/
theorem cdf_eq_of_forall_integral_inv_pow_eq_of_summable {μ ν : Measure ℝ}
    (hμ_pos : ∀ᵐ x ∂μ, 0 < x) (hν_pos : ∀ᵐ x ∂ν, 0 < x) {s : ℝ} (hs : 0 < s)
    (hint_μ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x⁻¹ ^ n) μ)
    (hint_ν : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x⁻¹ ^ n) ν)
    (hsum : Summable fun n : ℕ ↦ (∫ x : ℝ, x⁻¹ ^ n ∂μ) * s ^ n / (n.factorial : ℝ))
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x⁻¹ ^ n ∂μ = ∫ x : ℝ, x⁻¹ ^ n ∂ν) : cdf μ = cdf ν :=
  congrArg cdf (eq_of_forall_integral_inv_pow_eq_of_summable hμ_pos hν_pos hs hint_μ hint_ν hsum
    hmom)

end ProbabilityTheory

/-! ### 2. Bordered Hankel Schur-Complement Recursion and Orthonormalization -/

namespace MeasureTheory

section HankelPad

/-- Zero-padding (or truncation) of a finite vector `v : Fin m → R` to `Fin n → R`. -/
def hankelPadVec {R : Type*} [Zero R] {m n : ℕ} (v : Fin m → R) (i : Fin n) : R :=
  if h : (i : ℕ) < m then v ⟨i.val, h⟩ else 0

/-- Definitional equation for `MeasureTheory.hankelPadVec`. -/
theorem hankelPadVec_def {R : Type*} [Zero R] {m n : ℕ} (v : Fin m → R) :
    (hankelPadVec (n := n) v) =
      fun i : Fin n ↦ if h : (i : ℕ) < m then v ⟨i.val, h⟩ else 0 := by rfl

@[simp, grind =]
theorem hankelPadVec_apply_of_lt {R : Type*} [Zero R] {m n : ℕ} (v : Fin m → R) {i : Fin n}
    (hi : (i : ℕ) < m) : hankelPadVec v i = v ⟨i.val, hi⟩ := by
  rw [hankelPadVec_def]; dsimp only; split_ifs; rfl

@[simp, grind =]
theorem hankelPadVec_apply_of_le {R : Type*} [Zero R] {m n : ℕ} (v : Fin m → R) {i : Fin n}
    (hi : m ≤ (i : ℕ)) : hankelPadVec v i = 0 := by
  rw [hankelPadVec_def]; dsimp only; split_ifs with h
  · exact absurd h (not_lt.mpr hi)
  · rfl

@[simp] theorem hankelPadVec_self {R : Type*} [Zero R] {n : ℕ} (v : Fin n → R) :
    hankelPadVec (n := n) v = v := by ext i; simp

theorem hankelPadVec_castLE {R : Type*} [Zero R] {m n : ℕ} (hmn : m ≤ n) (v : Fin m → R)
    (j : Fin m) : hankelPadVec v (Fin.castLE hmn j) = v j := by
  simp

@[simp] theorem hankelPadVec_snoc_zero {R : Type*} [Zero R] {m : ℕ} (v : Fin m → R) :
    hankelPadVec (n := m + 1) v = Fin.snoc v 0 := by
  ext i; induction i using Fin.lastCases <;> simp

@[simp] theorem hankelPadVec_hankelPadVec {R : Type*} [Zero R] {l m n : ℕ} (hlm : l ≤ m)
    (v : Fin l → R) : hankelPadVec (n := n) (hankelPadVec (n := m) v) = hankelPadVec v := by
  ext i; by_cases hil : (i : ℕ) < l
  · rw [hankelPadVec_apply_of_lt _ hil, hankelPadVec_apply_of_lt _ (lt_of_lt_of_le hil hlm),
      hankelPadVec_apply_of_lt]
  · by_cases him : (i : ℕ) < m
    · simp [not_lt.mp hil, him]
    · simp [not_lt.mp hil, not_lt.mp him]

private theorem hankelPadVec_dotProduct {R : Type*} [Semiring R] {m n : ℕ} (hmn : m ≤ n)
    (u : Fin m → R) (w : Fin n → R) :
    hankelPadVec u ⬝ᵥ w = u ⬝ᵥ (fun i : Fin m ↦ w (Fin.castLE hmn i)) := by
  simp only [dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hmn)))
    fun i _ hi ↦ by
      have hm : m ≤ (i : ℕ) := Nat.le_of_not_lt fun h ↦
        hi (Finset.mem_image.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [hankelPadVec_apply_of_le _ hm, zero_mul],
    Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hmn hab]
  simp

end HankelPad

section HankelSchurRecursion

/-- The `(l + 1)`-element border column `(ν (l + 1 + i))_{0 ≤ i ≤ l}` bordering
`hankelMatrix ν (l + 1)` inside `hankelMatrix ν (l + 2)`. -/
def hankelBorderVec (ν : ℕ → ℝ) (l : ℕ) : Fin (l + 1) → ℝ :=
  fun i ↦ ν (l + 1 + (i : ℕ))

/-- Definitional equation for `MeasureTheory.hankelBorderVec`. -/
theorem hankelBorderVec_def (ν : ℕ → ℝ) (l : ℕ) :
    hankelBorderVec ν l = fun i : Fin (l + 1) ↦ ν (l + 1 + (i : ℕ)) := by rfl

@[simp, grind =] theorem hankelBorderVec_apply (ν : ℕ → ℝ) (l : ℕ) (i : Fin (l + 1)) :
    hankelBorderVec ν l i = ν (l + 1 + (i : ℕ)) := by rfl

/-- Reindexing `hankelMatrix ν (l + 2)` by `TauCeti.finSumUnitEquiv (l + 1)` recovers
`Matrix.blockBorder (hankelMatrix ν (l + 1)) (hankelBorderVec ν l) (ν (2 * (l + 1)))`. -/
theorem submatrix_hankelMatrix_finSumUnitEquiv (ν : ℕ → ℝ) (l : ℕ) :
    (hankelMatrix ν (l + 2)).submatrix (TauCeti.finSumUnitEquiv (l + 1))
        (TauCeti.finSumUnitEquiv (l + 1)) =
      Matrix.blockBorder (hankelMatrix ν (l + 1)) (hankelBorderVec ν l) (ν (2 * (l + 1))) := by
  ext (i | _) (j | _) <;> simp [hankelMatrix_apply, add_comm, two_mul]

/-- Bordered block representation of `hankelMatrix ν (l + 2)`. -/
theorem hankelMatrix_succ_eq_submatrix_blockBorder (ν : ℕ → ℝ) (l : ℕ) :
    hankelMatrix ν (l + 2) =
      (Matrix.blockBorder (hankelMatrix ν (l + 1)) (hankelBorderVec ν l)
        (ν (2 * (l + 1)))).submatrix
          (TauCeti.finSumUnitEquiv (l + 1)).symm (TauCeti.finSumUnitEquiv (l + 1)).symm := by
  rw [← submatrix_hankelMatrix_finSumUnitEquiv, Matrix.submatrix_submatrix]; ext i j; simp

/-- Leading-block submatrix property: `hankelMatrix ν m` embeds as the top-left `m × m` block of
`hankelMatrix ν n` whenever `m ≤ n`. -/
theorem submatrix_castLE_hankelMatrix (ν : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    (hankelMatrix ν n).submatrix (Fin.castLE hmn) (Fin.castLE hmn) = hankelMatrix ν m := by
  ext i j; simp [hankelMatrix_apply]

/-- Leading principal Hankel submatrices preserve positive definiteness. -/
theorem posDef_hankelMatrix_of_le {ν : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hn : (hankelMatrix ν n).PosDef) : (hankelMatrix ν m).PosDef := by
  rw [← submatrix_castLE_hankelMatrix ν hmn]; exact hn.submatrix (Fin.castLE_injective hmn)

/-- Recursive Schur complement `s_l` of `hankelMatrix ν (l + 1)`: `s₀ = ν 0` and
`s_{l+1} = ν (2*(l+1)) - v_l ⬝ᵥ (A_l⁻¹ *ᵥ v_l)`. -/
def hankelSchur (ν : ℕ → ℝ) : ℕ → ℝ
  | 0 => ν 0
  | l + 1 => Matrix.schurComplementScalar (hankelMatrix ν (l + 1)) (hankelBorderVec ν l)
      (ν (2 * (l + 1)))

@[simp, grind =] theorem hankelSchur_zero (ν : ℕ → ℝ) : hankelSchur ν 0 = ν 0 := by rfl

@[simp, grind =] theorem hankelSchur_succ (ν : ℕ → ℝ) (l : ℕ) :
    hankelSchur ν (l + 1) = Matrix.schurComplementScalar (hankelMatrix ν (l + 1))
      (hankelBorderVec ν l) (ν (2 * (l + 1))) := by rfl

/-- **Hankel determinant Schur factorization**:
`det (hankelMatrix ν (l + 2)) = det (hankelMatrix ν (l + 1)) * hankelSchur ν (l + 1)`. -/
theorem det_hankelMatrix_succ {ν : ℕ → ℝ} {l : ℕ} (hdet : (hankelMatrix ν (l + 1)).det ≠ 0) :
    (hankelMatrix ν (l + 2)).det = (hankelMatrix ν (l + 1)).det * hankelSchur ν (l + 1) := by
  rw [← Matrix.det_submatrix_equiv_self (TauCeti.finSumUnitEquiv (l + 1)),
    submatrix_hankelMatrix_finSumUnitEquiv, hankelSchur_succ]
  exact Matrix.det_blockBorder (Ne.isUnit hdet) _ _

/-- **Positivity of recursive Hankel Schur complements** from positive definiteness of
`hankelMatrix ν (l + 1)`. -/
theorem hankelSchur_pos_of_posDef {ν : ℕ → ℝ} :
    ∀ {l : ℕ}, (hankelMatrix ν (l + 1)).PosDef → 0 < hankelSchur ν l
  | 0, h => by simpa [hankelSchur_zero, hankelMatrix_apply] using h.diag_pos (i := (0 : Fin 1))
  | l + 1, h => (Matrix.posDef_blockBorder_iff.mp (by
      rw [← submatrix_hankelMatrix_finSumUnitEquiv]
      exact h.submatrix (TauCeti.finSumUnitEquiv (l + 1)).injective)).2

/-- Quotient formula `hankelSchur ν (l + 1) = det A_{l+1} / det A_l`. -/
theorem hankelSchur_eq_det_div {ν : ℕ → ℝ} {l : ℕ} (hdet : (hankelMatrix ν (l + 1)).det ≠ 0) :
    hankelSchur ν (l + 1) = (hankelMatrix ν (l + 2)).det / (hankelMatrix ν (l + 1)).det := by
  rw [det_hankelMatrix_succ hdet, mul_div_cancel_left₀ _ hdet]

/-- Hankel Gram–Schmidt orthogonal polynomial coefficient vector `c_l : Fin (l + 1) → ℝ`:
`c₀ = [1 / √(ν 0)]` and `c_{l+1} = (-√s_{l+1})⁻¹ (A_l⁻¹ *ᵥ v_l)` bordered by `(√s_{l+1})⁻¹`. -/
def hankelOrthoVec (ν : ℕ → ℝ) : (l : ℕ) → Fin (l + 1) → ℝ
  | 0 => fun _ ↦ (Real.sqrt (ν 0))⁻¹
  | l + 1 => Fin.snoc (-(Real.sqrt (hankelSchur ν (l + 1)))⁻¹ •
      ((hankelMatrix ν (l + 1))⁻¹ *ᵥ hankelBorderVec ν l))
      (Real.sqrt (hankelSchur ν (l + 1)))⁻¹

/-- Definitional equation for `MeasureTheory.hankelOrthoVec` at `l = 0`. -/
theorem hankelOrthoVec_zero_def (ν : ℕ → ℝ) :
    hankelOrthoVec ν 0 = fun _ ↦ (Real.sqrt (ν 0))⁻¹ := by rfl

@[simp, grind =] theorem hankelOrthoVec_zero_apply (ν : ℕ → ℝ) (i : Fin 1) :
    hankelOrthoVec ν 0 i = (Real.sqrt (ν 0))⁻¹ := by rfl

/-- Definitional equation for `MeasureTheory.hankelOrthoVec` at `l + 1`. -/
theorem hankelOrthoVec_succ_def (ν : ℕ → ℝ) (l : ℕ) :
    hankelOrthoVec ν (l + 1) = Fin.snoc (-(Real.sqrt (hankelSchur ν (l + 1)))⁻¹ •
      ((hankelMatrix ν (l + 1))⁻¹ *ᵥ hankelBorderVec ν l))
      (Real.sqrt (hankelSchur ν (l + 1)))⁻¹ := by rfl

@[simp, grind =] theorem hankelOrthoVec_succ_castSucc (ν : ℕ → ℝ) (l : ℕ) (i : Fin (l + 1)) :
    hankelOrthoVec ν (l + 1) i.castSucc = -(Real.sqrt (hankelSchur ν (l + 1)))⁻¹ *
      (((hankelMatrix ν (l + 1))⁻¹ *ᵥ hankelBorderVec ν l) i) := by
  rw [hankelOrthoVec_succ_def, Fin.snoc_castSucc]; simp [smul_eq_mul]

@[simp, grind =] theorem hankelOrthoVec_succ_last (ν : ℕ → ℝ) (l : ℕ) :
    hankelOrthoVec ν (l + 1) (Fin.last (l + 1)) = (Real.sqrt (hankelSchur ν (l + 1)))⁻¹ := by
  rw [hankelOrthoVec_succ_def, Fin.snoc_last]

/-- Normalization `c_0 = [1]` when `ν 0 = 1`. -/
theorem hankelOrthoVec_zero_of_one {ν : ℕ → ℝ} (h0 : ν 0 = 1) (i : Fin 1) :
    hankelOrthoVec ν 0 i = 1 := by simp [h0]

/-- Action of `hankelMatrix ν (l + 1)` on `hankelOrthoVec ν l`: all rows `< l` vanish and row `l`
equals `√(hankelSchur ν l)`. -/
theorem hankelMatrix_mulVec_hankelOrthoVec {ν : ℕ → ℝ} :
    ∀ {l : ℕ}, (hankelMatrix ν (l + 1)).PosDef →
      hankelMatrix ν (l + 1) *ᵥ hankelOrthoVec ν l =
        fun i : Fin (l + 1) ↦ if (i : ℕ) = l then Real.sqrt (hankelSchur ν l) else 0
  | 0, hpos => by
    have h0 : 0 < ν 0 := hankelSchur_pos_of_posDef hpos
    ext i; fin_cases i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, hankelMatrix_apply, hankelOrthoVec_zero_apply,
      hankelSchur_zero, ite_true, Finset.univ_eq_empty, Finset.sum_empty]
    exact (mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr h0).ne').mpr (Real.mul_self_sqrt h0.le).symm
  | l + 1, hpos => by
    have hpos_l : (hankelMatrix ν (l + 1)).PosDef := posDef_hankelMatrix_of_le (by omega) hpos
    have hdet : IsUnit (hankelMatrix ν (l + 1)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hpos_l.isUnit
    have hs : 0 < hankelSchur ν (l + 1) := hankelSchur_pos_of_posDef hpos
    set e := TauCeti.finSumUnitEquiv (l + 1)
    set s := hankelSchur ν (l + 1)
    set w := (hankelMatrix ν (l + 1))⁻¹ *ᵥ hankelBorderVec ν l
    have hAw : hankelMatrix ν (l + 1) *ᵥ w = hankelBorderVec ν l := by
      dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hc_comp : hankelOrthoVec ν (l + 1) ∘ e =
        Sum.elim (-(Real.sqrt s)⁻¹ • w) (fun _ ↦ (Real.sqrt s)⁻¹) := by
      ext (j | _) <;> simp [e, w, s]
    have hmul : (hankelMatrix ν (l + 2) *ᵥ hankelOrthoVec ν (l + 1)) ∘ e =
        Matrix.blockBorder (hankelMatrix ν (l + 1)) (hankelBorderVec ν l) (ν (2 * (l + 1))) *ᵥ
          Sum.elim (-(Real.sqrt s)⁻¹ • w) (fun _ ↦ (Real.sqrt s)⁻¹) := by
      rw [← submatrix_hankelMatrix_finSumUnitEquiv, ← hc_comp]; ext x
      simp only [Function.comp_apply, Matrix.mulVec, Matrix.submatrix_apply, dotProduct]
      exact (e.sum_comp fun j ↦ hankelMatrix ν (l + 2) (e x) j * hankelOrthoVec ν (l + 1) j).symm
    rw [Matrix.blockBorder_mulVec] at hmul; ext i
    have hi := congrFun hmul (e.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hi
    rw [hi]; induction i using Fin.lastCases with
    | last =>
      simp only [Fin.val_last, e, TauCeti.finSumUnitEquiv_symm_last, Sum.elim_inr, ite_true]
      have hschur_eq : ν (2 * (l + 1)) - hankelBorderVec ν l ⬝ᵥ w = s :=
        (Matrix.schurComplementScalar_def _ _ _).symm
      calc hankelBorderVec ν l ⬝ᵥ (-(Real.sqrt s)⁻¹ • w) + (Real.sqrt s)⁻¹ * ν (2 * (l + 1))
        _ = (Real.sqrt s)⁻¹ * (ν (2 * (l + 1)) - hankelBorderVec ν l ⬝ᵥ w) := by
            rw [dotProduct_smul, smul_eq_mul]; ring
        _ = (Real.sqrt s)⁻¹ * s := by rw [hschur_eq]
        _ = Real.sqrt s :=
            (inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hs).ne').mpr
              (Real.mul_self_sqrt hs.le).symm
    | cast j =>
      simp only [Fin.val_castSucc, e, TauCeti.finSumUnitEquiv_symm_castSucc, Sum.elim_inl,
        Pi.add_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hAw, j.isLt.ne, ite_false]
      ring

/-- Unit quadratic norm `c_l ⬝ᵥ (A_l *ᵥ c_l) = 1`. -/
theorem hankelOrthoVec_dot_hankelMatrix_mulVec_self {ν : ℕ → ℝ} {l : ℕ}
    (hpos : (hankelMatrix ν (l + 1)).PosDef) :
    hankelOrthoVec ν l ⬝ᵥ (hankelMatrix ν (l + 1) *ᵥ hankelOrthoVec ν l) = 1 := by
  rw [hankelMatrix_mulVec_hankelOrthoVec hpos, dotProduct, Finset.sum_eq_single (Fin.last l)
      (fun i _ hi ↦ by simp [show (i : ℕ) ≠ l from fun h ↦ hi (Fin.ext h)]) (by simp)]
  simp only [Fin.val_last, ite_true]
  have hs : 0 < hankelSchur ν l := hankelSchur_pos_of_posDef hpos
  cases l with
  | zero => rw [hankelSchur_zero] at hs ⊢; simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr hs).ne']
  | succ m => rw [hankelOrthoVec_succ_last, inv_mul_cancel₀ (Real.sqrt_pos.mpr hs).ne']

/-- **Direct Hankel orthogonality** for `l ≤ k` (without dividing by any moment):
`(pad c_l) ⬝ᵥ (A_k *ᵥ c_k) = δ_{l,k}`. -/
theorem hankelOrthoVec_dot_hankelMatrix_mulVec {ν : ℕ → ℝ} {l k : ℕ}
    (hpos : (hankelMatrix ν (k + 1)).PosDef) (hlk : l ≤ k) :
    (hankelPadVec (hankelOrthoVec ν l) : Fin (k + 1) → ℝ) ⬝ᵥ
        (hankelMatrix ν (k + 1) *ᵥ hankelOrthoVec ν k) =
      if l = k then 1 else 0 := by
  rcases eq_or_lt_of_le hlk with rfl | hlt
  · simp [hankelOrthoVec_dot_hankelMatrix_mulVec_self hpos]
  · simp only [hlt.ne, ite_false, hankelMatrix_mulVec_hankelOrthoVec hpos, dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : (i : ℕ) = k
    · rw [hankelPadVec_apply_of_le _ (by omega), zero_mul]
    · simp [hi]

/-- Symmetric Hankel orthogonality inside `hankelMatrix ν (N + 1)` for all `l, k ≤ N`. -/
theorem hankelOrthoVec_dot_hankelMatrix_mulVec_of_le {ν : ℕ → ℝ} {l k N : ℕ}
    (hpos : (hankelMatrix ν (N + 1)).PosDef) (hlN : l ≤ N) (hkN : k ≤ N) :
    (hankelPadVec (hankelOrthoVec ν l) : Fin (N + 1) → ℝ) ⬝ᵥ
        (hankelMatrix ν (N + 1) *ᵥ
          (hankelPadVec (hankelOrthoVec ν k) : Fin (N + 1) → ℝ)) =
      if l = k then 1 else 0 := by
  have hred : ∀ {a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N),
      (hankelPadVec (hankelOrthoVec ν a) : Fin (N + 1) → ℝ) ⬝ᵥ
        (hankelMatrix ν (N + 1) *ᵥ
          (hankelPadVec (hankelOrthoVec ν b) : Fin (N + 1) → ℝ)) =
        if a = b then 1 else 0 := fun {a b} hab hbN ↦ by
    have hpos_b : (hankelMatrix ν (b + 1)).PosDef := posDef_hankelMatrix_of_le (by omega) hpos
    have hmul : ∀ i : Fin (b + 1),
        (hankelMatrix ν (N + 1) *ᵥ
          (hankelPadVec (hankelOrthoVec ν b) : Fin (N + 1) → ℝ)) (Fin.castLE (by omega) i) =
          (hankelMatrix ν (b + 1) *ᵥ hankelOrthoVec ν b) i := fun i ↦ by
      simp only [Matrix.mulVec]
      rw [dotProduct_comm, hankelPadVec_dotProduct (by omega), dotProduct_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [hankelMatrix_apply]
    rw [← hankelPadVec_hankelPadVec (m := b + 1) (by omega) (hankelOrthoVec ν a),
      hankelPadVec_dotProduct (by omega)]
    simp_rw [hmul]; exact hankelOrthoVec_dot_hankelMatrix_mulVec hpos_b hab
  rcases le_total l k with hlk | hkl
  · exact hred hlk hkN
  · have hsymm :
        (hankelPadVec (hankelOrthoVec ν l) : Fin (N + 1) → ℝ) ⬝ᵥ
          (hankelMatrix ν (N + 1) *ᵥ (hankelPadVec (hankelOrthoVec ν k) : Fin (N + 1) → ℝ)) =
          (hankelPadVec (hankelOrthoVec ν k) : Fin (N + 1) → ℝ) ⬝ᵥ
            (hankelMatrix ν (N + 1) *ᵥ (hankelPadVec (hankelOrthoVec ν l) : Fin (N + 1) → ℝ)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        (isSymm_hankelMatrix ν (N + 1)).eq, dotProduct_comm]
    rw [hsymm, hred hkl hlN]; by_cases h : l = k <;> simp [h, eq_comm]

/-- **Block-inverse Schur recurrence for Hankel matrices**:
`(hankelMatrix ν (l + 2))⁻¹ = pad (hankelMatrix ν (l + 1))⁻¹ + c_{l+1} c_{l+1}ᵀ`. -/
theorem inv_hankelMatrix_succ {ν : ℕ → ℝ} {l : ℕ} (hpos : (hankelMatrix ν (l + 2)).PosDef) :
    (hankelMatrix ν (l + 2))⁻¹ =
      (Matrix.fromBlocks (hankelMatrix ν (l + 1))⁻¹
        (0 : Matrix (Fin (l + 1)) Unit ℝ) (0 : Matrix Unit (Fin (l + 1)) ℝ)
        (0 : Matrix Unit Unit ℝ)).submatrix
          (TauCeti.finSumUnitEquiv (l + 1)).symm (TauCeti.finSumUnitEquiv (l + 1)).symm +
        Matrix.vecMulVec (hankelOrthoVec ν (l + 1)) (hankelOrthoVec ν (l + 1)) := by
  have hpos_l : (hankelMatrix ν (l + 1)).PosDef := posDef_hankelMatrix_of_le (by omega) hpos
  have hdet : IsUnit (hankelMatrix ν (l + 1)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpos_l.isUnit
  have hs : 0 < hankelSchur ν (l + 1) := hankelSchur_pos_of_posDef hpos
  set e := TauCeti.finSumUnitEquiv (l + 1); set s := hankelSchur ν (l + 1)
  set w := (hankelMatrix ν (l + 1))⁻¹ *ᵥ hankelBorderVec ν l
  have hinv_b : (Matrix.blockBorder (hankelMatrix ν (l + 1)) (hankelBorderVec ν l)
      (ν (2 * (l + 1))))⁻¹ = Matrix.blockBorder ((hankelMatrix ν (l + 1))⁻¹ +
        s⁻¹ • Matrix.vecMulVec w w) (-(s⁻¹ • w)) s⁻¹ :=
    Matrix.inv_blockBorder_of_isSymm (isSymm_hankelMatrix ν (l + 1)) hdet
      (hankelBorderVec ν l) hs.ne'
  rw [hankelMatrix_succ_eq_submatrix_blockBorder, Matrix.inv_submatrix_equiv, hinv_b]
  have hr2 : (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ = s⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hs.le]
  have houter : (Matrix.vecMulVec (hankelOrthoVec ν (l + 1))
      (hankelOrthoVec ν (l + 1))).submatrix e e =
      Matrix.blockBorder (s⁻¹ • Matrix.vecMulVec w w) (-(s⁻¹ • w)) s⁻¹ := by
    ext (i | _) (j | _) <;>
      simp only [Matrix.submatrix_apply, Matrix.vecMulVec_apply, e, TauCeti.finSumUnitEquiv_inl,
        TauCeti.finSumUnitEquiv_inr, hankelOrthoVec_succ_castSucc, hankelOrthoVec_succ_last,
        Matrix.blockBorder_apply_inl_inl, Matrix.blockBorder_apply_inl_inr,
        Matrix.blockBorder_apply_inr_inl, Matrix.blockBorder_apply_inr_inr, Matrix.smul_apply,
        Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    · rw [show -(Real.sqrt s)⁻¹ * w i * (-(Real.sqrt s)⁻¹ * w j) =
        ((Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹) * (w i * w j) by ring, hr2]
    · rw [show -(Real.sqrt s)⁻¹ * w i * (Real.sqrt s)⁻¹ =
        -(((Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹) * w i) by ring, hr2]
    · rw [show (Real.sqrt s)⁻¹ * (-(Real.sqrt s)⁻¹ * w j) =
        -(((Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹) * w j) by ring, hr2]
    · exact hr2
  have hsum_blk : Matrix.blockBorder ((hankelMatrix ν (l + 1))⁻¹ + s⁻¹ • Matrix.vecMulVec w w)
      (-(s⁻¹ • w)) s⁻¹ =
      Matrix.fromBlocks (hankelMatrix ν (l + 1))⁻¹ 0 0 0 +
        (Matrix.vecMulVec (hankelOrthoVec ν (l + 1)) (hankelOrthoVec ν (l + 1))).submatrix e e := by
    rw [houter]; ext (i | _) (j | _) <;> simp [Matrix.blockBorder_def]
  rw [hsum_blk]; ext i j; simp [e]

/-- **Outer-product expansion of the inverse Hankel matrix**:
`(hankelMatrix ν (N + 1))⁻¹ = ∑ l : Fin (N + 1), (pad c_l) (pad c_l)ᵀ`. -/
theorem inv_hankelMatrix_eq_sum_vecMulVec {ν : ℕ → ℝ} :
    ∀ {N : ℕ}, (hankelMatrix ν (N + 1)).PosDef →
      (hankelMatrix ν (N + 1))⁻¹ =
        ∑ l : Fin (N + 1),
          Matrix.vecMulVec
            (hankelPadVec (n := N + 1) (hankelOrthoVec ν l.val))
            (hankelPadVec (n := N + 1) (hankelOrthoVec ν l.val))
  | 0, hpos => by
    have h0 : 0 < ν 0 := hankelSchur_pos_of_posDef hpos
    rw [Fin.sum_univ_one]
    ext i j; fin_cases i; fin_cases j
    have hinv0 : (hankelMatrix ν 1)⁻¹ 0 0 = (ν 0)⁻¹ := by
      have hmul : hankelMatrix ν 1 * (Matrix.of fun _ _ : Fin 1 ↦ (ν 0)⁻¹) = 1 := by
        ext a b; fin_cases a; fin_cases b
        simp [Matrix.mul_apply, hankelMatrix_apply, mul_inv_cancel₀ h0.ne']
      rw [Matrix.inv_eq_right_inv hmul]; simp
    change (hankelMatrix ν 1)⁻¹ 0 0 = _; rw [hinv0]
    simp only [Fin.val_zero, hankelPadVec_self, Matrix.vecMulVec_apply, hankelOrthoVec_zero_apply]
    rw [← mul_inv, Real.mul_self_sqrt h0.le]
  | N + 1, hpos => by
    have hpos_N : (hankelMatrix ν (N + 1)).PosDef := posDef_hankelMatrix_of_le (by omega) hpos
    rw [inv_hankelMatrix_succ hpos, inv_hankelMatrix_eq_sum_vecMulVec hpos_N,
      Fin.sum_univ_castSucc (n := N + 1), Fin.val_last, hankelPadVec_self]
    congr 1; set e := TauCeti.finSumUnitEquiv (N + 1); ext i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases <;> simp [e, Matrix.sum_apply, Matrix.vecMulVec_apply,
        fun l : Fin (N + 1) ↦ hankelPadVec_apply_of_le (n := N + 2)
          (hankelOrthoVec ν l.val) (i := Fin.last (N + 1)) (by simp [Nat.succ_le_of_lt l.isLt])]
    | cast i' =>
      induction j using Fin.lastCases with
      | last =>
        simp [e, Matrix.sum_apply, Matrix.vecMulVec_apply, fun l : Fin (N + 1) ↦
          hankelPadVec_apply_of_le (n := N + 2) (hankelOrthoVec ν l.val)
            (i := Fin.last (N + 1)) (by simp [Nat.succ_le_of_lt l.isLt])]
      | cast j' =>
        simp only [Matrix.submatrix_apply, e, TauCeti.finSumUnitEquiv_symm_castSucc,
          Matrix.fromBlocks_apply₁₁, Matrix.sum_apply, Fin.val_castSucc, Matrix.vecMulVec_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hcast : ∀ a : Fin (N + 1),
            hankelPadVec (n := N + 2) (hankelOrthoVec ν l.val) a.castSucc =
              hankelPadVec (n := N + 1) (hankelOrthoVec ν l.val) a := fun a ↦ by
          rw [← hankelPadVec_hankelPadVec (m := N + 1) (by omega) (hankelOrthoVec ν l.val)]; simp
        rw [hcast i', hcast j']

/-- **Gram–Schmidt inverse linear-system expansion**:
`(hankelMatrix ν (N + 1))⁻¹ *ᵥ α = ∑ l, (c_l ⬝ᵥ α_l) • pad c_l`, avoiding division by
moment norms. -/
theorem inv_hankelMatrix_mulVec_eq_sum_hankelOrthoVec {ν : ℕ → ℝ} {N : ℕ}
    (hpos : (hankelMatrix ν (N + 1)).PosDef) (α : Fin (N + 1) → ℝ) :
    (hankelMatrix ν (N + 1))⁻¹ *ᵥ α =
      ∑ l : Fin (N + 1),
        (hankelOrthoVec ν l.val ⬝ᵥ (fun i : Fin (l.val + 1) ↦ α (Fin.castLE (by omega) i))) •
          hankelPadVec (n := N + 1) (hankelOrthoVec ν l.val) := by
  rw [inv_hankelMatrix_eq_sum_vecMulVec hpos, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hvmv : Matrix.vecMulVec (hankelPadVec (n := N + 1) (hankelOrthoVec ν l.val))
      (hankelPadVec (n := N + 1) (hankelOrthoVec ν l.val)) *ᵥ α =
      (hankelPadVec (n := N + 1) (hankelOrthoVec ν l.val) ⬝ᵥ α) •
        hankelPadVec (n := N + 1) (hankelOrthoVec ν l.val) := by
    ext i; simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hvmv, hankelPadVec_dotProduct (by omega)]

end HankelSchurRecursion

section HankelL2Orthonormal

private lemma integral_mul_hankelSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} {N : ℕ} (hmem : ∀ i : Fin N, MemLp (fun ω ↦ g ω ^ (i : ℕ)) 2 μ)
    (a b : Fin N → ℝ) :
    ∫ ω, (∑ i : Fin N, a i * g ω ^ (i : ℕ)) * (∑ j : Fin N, b j * g ω ^ (j : ℕ)) ∂μ =
      a ⬝ᵥ (hankelMatrix (fun n ↦ ∫ ω, g ω ^ n ∂μ) N *ᵥ b) := by
  have hint : ∀ i j : Fin N, Integrable (fun ω ↦ g ω ^ ((i : ℕ) + (j : ℕ))) μ :=
    fun i j ↦ ((hmem i).integrable_mul (hmem j)).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp [pow_add])
  have hexp : ∀ ω : Ω,
      (∑ i : Fin N, a i * g ω ^ (i : ℕ)) * (∑ j : Fin N, b j * g ω ^ (j : ℕ)) =
        ∑ i : Fin N, ∑ j : Fin N, (a i * b j) * g ω ^ ((i : ℕ) + (j : ℕ)) := fun ω ↦ by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_add]; ring
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul _]
  simp only [dotProduct, Matrix.mulVec, hankelMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [integral_const_mul]; ring

/-- **Positive definiteness of sample/measure Hankel matrices**: if `(g ω) ^ i ∈ L^2(μ)` for
`i < N` and `g` is not almost surely supported on any finite set of cardinality `< N`, then
`hankelMatrix (fun n ↦ ∫ ω, g ω ^ n ∂μ) N` is positive definite. -/
theorem posDef_hankelMatrix_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} {N : ℕ} (hmem : ∀ i : Fin N, MemLp (fun ω ↦ g ω ^ (i : ℕ)) 2 μ)
    (hsupp : ∀ S : Finset ℝ, S.card < N → ¬ (∀ᵐ ω ∂μ, g ω ∈ S)) :
    (hankelMatrix (fun n ↦ ∫ ω, g ω ^ n ∂μ) N).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_hankelMatrix _ _) fun c hc ↦ ?_
  rw [star_trivial]
  have hN_pos : 0 < N := by
    by_contra hN; have h0 : N = 0 := by omega
    subst h0; exact hc (Subsingleton.elim c 0)
  let f : Ω → ℝ := fun ω ↦ ∑ i : Fin N, c i * g ω ^ (i : ℕ)
  have hf_sum : MemLp (∑ i : Fin N, fun ω ↦ c i * g ω ^ (i : ℕ)) 2 μ :=
    Finset.sum_induction _ (fun fn ↦ MemLp fn 2 μ) (fun _ _ ↦ MemLp.add)
      MemLp.zero fun i _ ↦ (hmem i).const_mul (c i)
  have hf_mem : MemLp f 2 μ := hf_sum.ae_eq (Filter.Eventually.of_forall fun ω ↦ by simp [f])
  have hquad : c ⬝ᵥ (hankelMatrix (fun n ↦ ∫ ω, g ω ^ n ∂μ) N *ᵥ c) = ∫ ω, f ω ^ 2 ∂μ := by
    rw [← integral_mul_hankelSum hmem c c]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [f, sq])
  rw [hquad]
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm fun hzero ↦ ?_)
  have hae0 : (fun ω ↦ f ω ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hf_mem.integrable_sq).mp hzero
  let P : ℝ[X] := ∑ i : Fin N, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  have hP_coeff : ∀ i : Fin N, P.coeff (i : ℕ) = c i := fun i ↦ by
    change (Polynomial.lcoeff ℝ (i : ℕ)) P = c i; dsimp only [P]
    rw [map_sum, Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm (Fin.val_ne_of_ne hj)])
      (by simp)]
    simp
  have hP_ne : P ≠ 0 := fun hP0 ↦ hc (funext fun i ↦ by simpa [hP0] using (hP_coeff i).symm)
  have hP_deg : P.natDegree < N := (Polynomial.natDegree_sum_le _ _).trans_lt
    ((Finset.fold_max_lt N).mpr ⟨hN_pos, fun i _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le (c i) (i : ℕ)).trans_lt i.isLt⟩)
  have hae_root : ∀ᵐ ω ∂μ, g ω ∈ P.roots.toFinset := by
    refine hae0.mono fun ω hω ↦ ?_
    have hPeval : P.eval (g ω) = 0 := by
      change (Polynomial.evalRingHom (g ω)) P = 0; dsimp only [P]; rw [map_sum]
      simpa [f] using sq_eq_zero_iff.mp hω
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hPeval)
  exact hsupp P.roots.toFinset
    ((Multiset.toFinset_card_le _).trans_lt ((Polynomial.card_roots' P).trans_lt hP_deg)) hae_root

/-- The degree-`l` Hankel orthogonal polynomial function `ω ↦ ∑ i, c_{l,i} (g ω)^i`. -/
def hankelOrthoFun {Ω : Type*} (ν : ℕ → ℝ) (g : Ω → ℝ) (l : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin (l + 1), hankelOrthoVec ν l i * g ω ^ (i : ℕ)

/-- Definitional equation for `MeasureTheory.hankelOrthoFun`. -/
theorem hankelOrthoFun_def {Ω : Type*} (ν : ℕ → ℝ) (g : Ω → ℝ) (l : ℕ) :
    hankelOrthoFun ν g l =
      fun ω ↦ ∑ i : Fin (l + 1), hankelOrthoVec ν l i * g ω ^ (i : ℕ) := by rfl

@[simp, grind =] theorem hankelOrthoFun_apply {Ω : Type*} (ν : ℕ → ℝ) (g : Ω → ℝ) (l : ℕ)
    (ω : Ω) : hankelOrthoFun ν g l ω =
      ∑ i : Fin (l + 1), hankelOrthoVec ν l i * g ω ^ (i : ℕ) := by rfl

/-- `hankelOrthoFun ν g l` lies in `L^2(μ)` whenever `(g ·)^i ∈ L^2(μ)` for `i ≤ l`. -/
theorem memLp_hankelOrthoFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (ν : ℕ → ℝ)
    {g : Ω → ℝ} {l : ℕ} (hmem : ∀ i : Fin (l + 1), MemLp (fun ω ↦ g ω ^ (i : ℕ)) 2 μ) :
    MemLp (hankelOrthoFun ν g l) 2 μ := by
  have hsum : MemLp (∑ i : Fin (l + 1), fun ω ↦ hankelOrthoVec ν l i * g ω ^ (i : ℕ)) 2 μ :=
    Finset.sum_induction _ (fun fn ↦ MemLp fn 2 μ) (fun _ _ ↦ MemLp.add) MemLp.zero
      fun i _ ↦ (hmem i).const_mul (hankelOrthoVec ν l i)
  exact hsum.ae_eq (Filter.Eventually.of_forall fun ω ↦ by simp [hankelOrthoFun_apply])

/-- Canonical `L^2(μ)` element corresponding to `hankelOrthoFun ν g l`. -/
def hankelOrthoLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (ν : ℕ → ℝ)
    {g : Ω → ℝ} (l : ℕ) (hmem : ∀ i : Fin (l + 1), MemLp (fun ω ↦ g ω ^ (i : ℕ)) 2 μ) :
    Lp ℝ 2 μ := (memLp_hankelOrthoFun ν hmem).toLp (hankelOrthoFun ν g l)

/-- Definitional equation for `MeasureTheory.hankelOrthoLp`. -/
theorem hankelOrthoLp_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (ν : ℕ → ℝ)
    {g : Ω → ℝ} (l : ℕ) (hmem : ∀ i : Fin (l + 1), MemLp (fun ω ↦ g ω ^ (i : ℕ)) 2 μ) :
    hankelOrthoLp ν l hmem = (memLp_hankelOrthoFun ν hmem).toLp (hankelOrthoFun ν g l) := by rfl

theorem coeFn_hankelOrthoLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (ν : ℕ → ℝ)
    {g : Ω → ℝ} (l : ℕ) (hmem : ∀ i : Fin (l + 1), MemLp (fun ω ↦ g ω ^ (i : ℕ)) 2 μ) :
    (hankelOrthoLp ν l hmem : Ω → ℝ) =ᵐ[μ] hankelOrthoFun ν g l := by
  rw [hankelOrthoLp_def]; exact (memLp_hankelOrthoFun ν hmem).coeFn_toLp

/-- **Orthonormality of Hankel polynomials in `Lp ℝ 2 μ`**: when `ν n = ∫ g^n dμ` and
`hankelMatrix ν (N + 1)` is positive definite, the classes `hankelOrthoLp ν l` for `l ≤ N`
form an orthonormal family in `L^2(μ)`. -/
theorem orthonormal_hankelOrthoFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} {N : ℕ} (hmem : ∀ i : Fin (N + 1), MemLp (fun ω ↦ g ω ^ (i : ℕ)) 2 μ)
    (hpos : (hankelMatrix (fun n ↦ ∫ ω, g ω ^ n ∂μ) (N + 1)).PosDef) :
    Orthonormal ℝ fun l : Fin (N + 1) ↦ hankelOrthoLp (fun n ↦ ∫ ω, g ω ^ n ∂μ) l.val
        (fun i ↦ hmem (Fin.castLE (by omega) i)) := by
  rw [orthonormal_iff_ite]; intro l k
  set ν : ℕ → ℝ := fun n ↦ ∫ ω, g ω ^ n ∂μ
  have hpad : ∀ (m : ℕ) (hm : m ≤ N) (ω : Ω), hankelOrthoFun ν g m ω =
      ∑ i : Fin (N + 1), hankelPadVec (n := N + 1) (hankelOrthoVec ν m) i * g ω ^ (i : ℕ) :=
    fun m hm ω ↦ by
      simpa [dotProduct, hankelOrthoFun_apply] using
        (hankelPadVec_dotProduct (Nat.succ_le_succ hm) (hankelOrthoVec ν m)
          (fun i : Fin (N + 1) ↦ g ω ^ (i : ℕ))).symm
  have hinner : ⟪hankelOrthoLp ν l.val (fun i ↦ hmem (Fin.castLE (by omega) i)),
      hankelOrthoLp ν k.val (fun i ↦ hmem (Fin.castLE (by omega) i))⟫_ℝ =
      ∫ ω, hankelOrthoFun ν g l.val ω * hankelOrthoFun ν g k.val ω ∂μ := by
    rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_hankelOrthoLp ν l.val _, coeFn_hankelOrthoLp ν k.val _] with ω hω₁ hω₂
    rw [RCLike.inner_apply, conj_trivial, hω₁, hω₂, mul_comm]
  rw [hinner]
  have hcongr : ∫ ω, hankelOrthoFun ν g l.val ω * hankelOrthoFun ν g k.val ω ∂μ =
      ∫ ω, (∑ i : Fin (N + 1), hankelPadVec (n := N + 1) (hankelOrthoVec ν l.val) i *
          g ω ^ (i : ℕ)) *
        (∑ j : Fin (N + 1), hankelPadVec (n := N + 1) (hankelOrthoVec ν k.val) j *
          g ω ^ (j : ℕ)) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [hpad l.val (Nat.lt_succ_iff.mp l.isLt), hpad k.val
          (Nat.lt_succ_iff.mp k.isLt)])
  rw [hcongr, integral_mul_hankelSum hmem, hankelOrthoVec_dot_hankelMatrix_mulVec_of_le hpos
    (Nat.lt_succ_iff.mp l.isLt) (Nat.lt_succ_iff.mp k.isLt)]
  by_cases hlk : l = k
  · subst hlk; simp
  · simp [hlk, Fin.val_ne_of_ne hlk]

end HankelL2Orthonormal

end MeasureTheory

/-! ### 3. Lognormal Inverse Moments and Vandermonde Closed Form -/

namespace ProbabilityTheory

open TauCeti.Probability

/-- The `k`-th inverse moment `𝔼[X⁻ᵏ] = exp (k² σ² / 2 - k μ)` of a lognormal distribution
`logNormalMeasure μ (σ²)`. -/
def logNormalInvMoment (μ σ : ℝ) (k : ℕ) : ℝ :=
  Real.exp ((k : ℝ) ^ 2 * σ ^ 2 / 2 - (k : ℝ) * μ)

/-- Definitional equation for `ProbabilityTheory.logNormalInvMoment`. -/
theorem logNormalInvMoment_def (μ σ : ℝ) (k : ℕ) :
    logNormalInvMoment μ σ k = Real.exp ((k : ℝ) ^ 2 * σ ^ 2 / 2 - (k : ℝ) * μ) := by rfl

@[simp, grind =] theorem logNormalInvMoment_zero (μ σ : ℝ) :
    logNormalInvMoment μ σ 0 = 1 := by simp [logNormalInvMoment_def]

theorem logNormalInvMoment_pos (μ σ : ℝ) (k : ℕ) : 0 < logNormalInvMoment μ σ k :=
  logNormalInvMoment_def μ σ k ▸ Real.exp_pos _

/-- Every natural inverse power `x ↦ x⁻¹ ^ k` is integrable under `logNormalMeasure μ v`. -/
theorem integrable_inv_pow_logNormalMeasure (μ : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x⁻¹ ^ k) (logNormalMeasure μ v) :=
  (integrable_rpow_logNormalMeasure μ v (-(k : ℝ))).congr
    ((ae_pos_logNormalMeasure μ v).mono fun x hx ↦ by
      dsimp only; rw [Real.rpow_neg hx.le, Real.rpow_natCast, inv_pow])

/-- Exact formula for the `k`-th inverse moment of `logNormalMeasure μ v`. -/
theorem integral_inv_pow_logNormalMeasure (μ : ℝ) (v : ℝ≥0) (k : ℕ) :
    ∫ x : ℝ, x⁻¹ ^ k ∂(logNormalMeasure μ v) =
      Real.exp ((k : ℝ) ^ 2 * (v : ℝ) / 2 - (k : ℝ) * μ) := by
  have hcongr : ∫ x : ℝ, x⁻¹ ^ k ∂(logNormalMeasure μ v) =
      ∫ x : ℝ, x ^ (-(k : ℝ)) ∂(logNormalMeasure μ v) :=
    integral_congr_ae ((ae_pos_logNormalMeasure μ v).mono fun x hx ↦ by
      dsimp only; rw [Real.rpow_neg hx.le, Real.rpow_natCast, inv_pow])
  rw [hcongr, integral_rpow_logNormalMeasure]; congr 1; ring

/-- Specialization of `integral_inv_pow_logNormalMeasure` to variance `v = σ ^ 2`. -/
theorem integral_inv_pow_logNormalMeasure_sq (μ σ : ℝ) (k : ℕ) :
    ∫ x : ℝ, x⁻¹ ^ k ∂(logNormalMeasure μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) =
      logNormalInvMoment μ σ k :=
  (integral_inv_pow_logNormalMeasure μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) k).trans
    (by rw [logNormalInvMoment_def]; rfl)

/-- **Hankel–Vandermonde factorization**:
`hankelMatrix (logNormalInvMoment μ σ) N = D * vandermonde (fun i ↦ exp (σ²) ^ i) * D` with
diagonal `D = diagonal (logNormalInvMoment μ σ)`. -/
theorem hankelMatrix_logNormalInvMoment_eq (μ σ : ℝ) (N : ℕ) :
    hankelMatrix (logNormalInvMoment μ σ) N =
      Matrix.diagonal (fun i : Fin N ↦ logNormalInvMoment μ σ i) *
        Matrix.vandermonde (fun i : Fin N ↦ (Real.exp (σ ^ 2)) ^ (i : ℕ)) *
        Matrix.diagonal (fun i : Fin N ↦ logNormalInvMoment μ σ i) := by
  ext i j; simp only [hankelMatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.vandermonde_apply, logNormalInvMoment_def]
  rw [← exp_natCast_mul, ← exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1; push_cast; ring

/-- **Determinant of the lognormal inverse-moment Hankel matrix** via Vandermonde factorization. -/
theorem det_hankelMatrix_logNormalInvMoment (μ σ : ℝ) (N : ℕ) :
    (hankelMatrix (logNormalInvMoment μ σ) N).det =
      (∏ i : Fin N, Real.exp ((i : ℝ) ^ 2 * σ ^ 2 - 2 * (i : ℝ) * μ)) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
          (Real.exp (σ ^ 2) ^ (j : ℕ) - Real.exp (σ ^ 2) ^ (i : ℕ)) := by
  rw [hankelMatrix_logNormalInvMoment_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_vandermonde, mul_right_comm]
  congr 1; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [logNormalInvMoment_def, ← Real.exp_add]; congr 1; ring

/-- **Positive definiteness of lognormal inverse-moment Hankel matrices** when `σ ≠ 0`. -/
theorem posDef_hankelMatrix_logNormalInvMoment (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (N : ℕ) :
    (hankelMatrix (logNormalInvMoment μ σ) N).PosDef := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ hσ (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  let ρ : Measure ℝ := logNormalMeasure μ v
  have hmem : ∀ i : Fin N, MemLp (fun x : ℝ ↦ x⁻¹ ^ (i : ℕ)) 2 ρ := fun i ↦ by
    refine (memLp_two_iff_integrable_sq
      (measurable_inv.pow_const (i : ℕ)).aestronglyMeasurable).mpr ?_
    rw [show (fun x : ℝ ↦ (x⁻¹ ^ (i : ℕ)) ^ 2) = fun x : ℝ ↦ x⁻¹ ^ (2 * (i : ℕ)) by
      ext x; rw [← pow_mul, mul_comm]]
    exact integrable_inv_pow_logNormalMeasure μ v (2 * (i : ℕ))
  have hsupp : ∀ S : Finset ℝ, S.card < N → ¬ (∀ᵐ x ∂ρ, x⁻¹ ∈ S) := fun S _ hae ↦ by
    let S' : Finset ℝ := S.image Inv.inv
    have hρ0 : ρ (S' : Set ℝ) = 0 := by
      rw [show ρ = volume.withDensity (logNormalPDF μ v) from logNormalMeasure_eq_withDensity μ hv]
      exact withDensity_absolutelyContinuous volume (logNormalPDF μ v)
        (S'.finite_toSet.measure_zero volume)
    have hnot : ∀ᵐ x ∂ρ, x ∉ (S' : Set ℝ) := ae_iff.mpr (by simpa using hρ0)
    have hfalse : ∀ᵐ x ∂ρ, False := by
      filter_upwards [ae_pos_logNormalMeasure μ v, hae, hnot] with x _ hxS hxnot
      exact hxnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x⁻¹, hxS, inv_inv x⟩))
    have huniv : ρ Set.univ = 0 := by simpa using ae_iff.mp hfalse
    simp [measure_univ] at huniv
  have hpos := posDef_hankelMatrix_of_memLp hmem hsupp
  rwa [show (fun n : ℕ ↦ ∫ x : ℝ, x⁻¹ ^ n ∂ρ) = logNormalInvMoment μ σ from
    funext (integral_inv_pow_logNormalMeasure_sq μ σ)] at hpos

/-- Sharpness witness: when `σ = 0`, the lognormal distribution collapses to a Dirac mass and
`hankelMatrix (logNormalInvMoment μ 0) 2` has zero determinant and fails positive definiteness. -/
theorem not_posDef_hankelMatrix_logNormalInvMoment_zero (μ : ℝ) :
    ¬ (hankelMatrix (logNormalInvMoment μ 0) 2).PosDef := fun hpos ↦
  hpos.det_pos.ne' (by rw [det_hankelMatrix_logNormalInvMoment]; simp [Fin.prod_univ_two])

private lemma sum_Ioo_nat_mul_two (k l : ℕ) (hkl : k ≤ l) :
    2 * (∑ t ∈ Finset.Ioo k (l + 1), t) + k * (k + 1) = l * (l + 1) := by
  induction l, hkl using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsplit : Finset.Ioo k (m + 2) = insert (m + 1) (Finset.Ioo k (m + 1)) := by
      ext t; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]; linarith

private lemma prod_varsigma_sub_eq (σ : ℝ) {l : ℕ} (k : Fin (l + 1)) :
    let ς := Real.exp (σ ^ 2)
    ∏ t ∈ Finset.univ.erase k, (ς ^ (k : ℕ) - ς ^ (t : ℕ)) =
      (-1 : ℝ) ^ (l - (k : ℕ)) *
        Real.exp (((k : ℝ) ^ 2 + ((l : ℝ) * (l + 1) - (k : ℝ) * (k + 1)) / 2) * σ ^ 2) *
        ∏ t ∈ (Finset.range (l + 1)).erase (k : ℕ),
          (1 - ς ^ (-|(t : ℝ) - (k : ℝ)|)) := by
  intro ς; let k₀ : ℕ := k.val; have hk₀_le : k₀ ≤ l := Nat.lt_succ_iff.mp k.isLt
  have hbij : (∏ t ∈ Finset.univ.erase k, (ς ^ k₀ - ς ^ (t : ℕ))) =
      ∏ t ∈ (Finset.range (l + 1)).erase k₀, (ς ^ k₀ - ς ^ t) :=
    Finset.prod_nbij Fin.val (fun t ht ↦ Finset.mem_erase.mpr
        ⟨Fin.val_ne_of_ne (Finset.mem_erase.mp ht).1, Finset.mem_range.mpr t.isLt⟩)
      (fun _ _ _ _ hab ↦ Fin.ext hab) (fun t ht ↦ by
        rcases Finset.mem_erase.mp ht with ⟨hne, hlt⟩
        exact ⟨⟨t, Finset.mem_range.mp hlt⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg Fin.val h), Finset.mem_univ _⟩, rfl⟩)
      fun _ _ ↦ rfl
  have hdisj : Disjoint (Finset.range k₀) (Finset.Ioo k₀ (l + 1)) :=
    Finset.disjoint_left.mpr fun t h1 h2 ↦ by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ioo] at h2; omega
  have hunion : (Finset.range (l + 1)).erase k₀ = Finset.range k₀ ∪ Finset.Ioo k₀ (l + 1) := by
    ext t; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioo]; omega
  have hleft : ∀ t ∈ Finset.range k₀,
      ς ^ k₀ - ς ^ t = ς ^ k₀ * (1 - ς ^ (-|(t : ℝ) - (k₀ : ℝ)|)) := fun t ht ↦ by
    have hlt : (t : ℝ) - (k₀ : ℝ) < 0 := sub_neg.mpr (Nat.cast_lt.mpr (Finset.mem_range.mp ht))
    rw [show -|(t : ℝ) - (k₀ : ℝ)| = (t : ℝ) - (k₀ : ℝ) by rw [abs_of_neg hlt]; ring,
      Real.rpow_sub (Real.exp_pos _), ← Real.rpow_natCast ς t, ← Real.rpow_natCast ς k₀]
    field_simp [(Real.rpow_pos_of_pos (Real.exp_pos _) _).ne']; ring
  have hright : ∀ t ∈ Finset.Ioo k₀ (l + 1),
      ς ^ k₀ - ς ^ t = (-1 : ℝ) * ς ^ t * (1 - ς ^ (-|(t : ℝ) - (k₀ : ℝ)|)) := fun t ht ↦ by
    rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr (Finset.mem_Ioo.mp ht).1)), neg_sub,
      Real.rpow_sub (Real.exp_pos _), ← Real.rpow_natCast ς t, ← Real.rpow_natCast ς k₀]
    field_simp [(Real.rpow_pos_of_pos (Real.exp_pos _) _).ne']; ring
  rw [hbij, hunion, Finset.prod_union hdisj, Finset.prod_congr rfl hleft,
    Finset.prod_congr rfl hright, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_range,
    Nat.card_Ioo, show l + 1 - k₀ - 1 = l - k₀ by omega, Finset.prod_pow_eq_pow_sum]
  have hpow_prod : (ς ^ k₀) ^ k₀ * ς ^ (∑ t ∈ Finset.Ioo k₀ (l + 1), t) =
      ς ^ (k₀ * k₀ + ∑ t ∈ Finset.Ioo k₀ (l + 1), t) := by rw [← pow_mul, ← pow_add]
  have hsum_cast : ((k₀ * k₀ + ∑ t ∈ Finset.Ioo k₀ (l + 1), t : ℕ) : ℝ) =
      (k₀ : ℝ) ^ 2 + ((l : ℝ) * (l + 1) - (k₀ : ℝ) * (k₀ + 1)) / 2 := by
    have hnat : ((2 * ∑ t ∈ Finset.Ioo k₀ (l + 1), t + k₀ * (k₀ + 1) : ℕ) : ℝ) =
        ((l * (l + 1) : ℕ) : ℝ) := congrArg Nat.cast (sum_Ioo_nat_mul_two k₀ l hk₀_le)
    push_cast at hnat ⊢; linarith
  have hexp_eq : ς ^ (k₀ * k₀ + ∑ t ∈ Finset.Ioo k₀ (l + 1), t) =
      Real.exp (((k₀ : ℝ) ^ 2 + ((l : ℝ) * (l + 1) - (k₀ : ℝ) * (k₀ + 1)) / 2) * σ ^ 2) := by
    dsimp only [ς]; rw [← exp_natCast_mul, hsum_cast]
  calc ((ς ^ k₀) ^ k₀ * ∏ x ∈ Finset.range k₀, (1 - ς ^ (-|(x : ℝ) - (k₀ : ℝ)|))) *
        (((-1) ^ (l - k₀) * ς ^ ∑ x ∈ Finset.Ioo k₀ (l + 1), x) *
          ∏ x ∈ Finset.Ioo k₀ (l + 1), (1 - ς ^ (-|(x : ℝ) - (k₀ : ℝ)|)))
    _ = (-1) ^ (l - k₀) * ((ς ^ k₀) ^ k₀ * ς ^ ∑ x ∈ Finset.Ioo k₀ (l + 1), x) *
          ((∏ x ∈ Finset.range k₀, (1 - ς ^ (-|(x : ℝ) - (k₀ : ℝ)|))) *
            ∏ x ∈ Finset.Ioo k₀ (l + 1), (1 - ς ^ (-|(x : ℝ) - (k₀ : ℝ)|))) := by ring
    _ = _ := by rw [hpow_prod, hexp_eq, ← Finset.prod_union hdisj]

private lemma prod_one_sub_varsigma_pos {σ : ℝ} (hσ : σ ≠ 0) (l : ℕ) :
    0 < ∏ t ∈ Finset.range l, (1 - Real.exp (σ ^ 2) ^ ((t : ℝ) - (l : ℝ))) :=
  Finset.prod_pos fun _ ht ↦ sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (Real.one_lt_exp_iff.mpr (sq_pos_of_ne_zero hσ))
    (sub_neg.mpr (Nat.cast_lt.mpr (Finset.mem_range.mp ht))))

private lemma sqrt_logNormalSchur_eq (μ σ : ℝ) (l : ℕ) :
    Real.sqrt (Real.exp (-2 * (l : ℝ) * μ) * Real.exp (σ ^ 2) ^ (2 * l ^ 2) *
        ∏ t ∈ Finset.range l, (1 - Real.exp (σ ^ 2) ^ ((t : ℝ) - (l : ℝ)))) =
      Real.exp (-(l : ℝ) * μ) * Real.exp (σ ^ 2) ^ (l ^ 2) *
        Real.sqrt (∏ t ∈ Finset.range l, (1 - Real.exp (σ ^ 2) ^ ((t : ℝ) - (l : ℝ)))) := by
  rw [Real.sqrt_mul (mul_pos (Real.exp_pos _) (pow_pos (Real.exp_pos _) _)).le,
    Real.sqrt_mul (Real.exp_pos _).le,
    show Real.sqrt (Real.exp (-2 * (l : ℝ) * μ)) = Real.exp (-(l : ℝ) * μ) from by
      rw [show -2 * (l : ℝ) * μ = (-(l : ℝ) * μ) + (-(l : ℝ) * μ) by ring, Real.exp_add,
        Real.sqrt_mul_self (Real.exp_pos _).le],
    show Real.sqrt (Real.exp (σ ^ 2) ^ (2 * l ^ 2)) = Real.exp (σ ^ 2) ^ (l ^ 2) from by
      rw [mul_comm 2 (l ^ 2), pow_mul, Real.sqrt_sq (pow_nonneg (Real.exp_pos _).le _)]]

private lemma lagrange_vandermonde_col_eq {l : ℕ} {x : Fin (l + 1) → ℝ}
    (hx : Function.Injective x) (i : Fin (l + 1)) :
    ∑ k : Fin (l + 1), (x k) ^ (i : ℕ) / ∏ t ∈ Finset.univ.erase k, (x k - x t) =
      if (i : ℕ) = l then 1 else 0 := by
  have hcard : (Finset.univ : Finset (Fin (l + 1))).card - 1 = l := by simp
  have hdeg : (Polynomial.X ^ (i : ℕ) : ℝ[X]).degree <
      (Finset.univ : Finset (Fin (l + 1))).card := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]; exact_mod_cast i.isLt
  have hlag := Lagrange.coeff_eq_sum (s := Finset.univ) (v := x) (fun a _ b _ hab ↦ hx hab) hdeg
  rw [hcard, Polynomial.coeff_X_pow] at hlag
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hlag
  rw [← hlag]; by_cases hi : l = (i : ℕ) <;> simp [hi, Ne.symm]

private def logNormalOrthoAux (μ σ : ℝ) (l : ℕ) (k : Fin (l + 1)) : ℝ :=
  (-1 : ℝ) ^ (l + (k : ℕ)) * Real.exp ((k : ℝ) * μ) *
    Real.exp (σ ^ 2) ^ (((k : ℝ) - (l : ℝ) - 2 * (k : ℝ) ^ 2) / 2) *
    Real.sqrt (∏ t ∈ Finset.range l, (1 - Real.exp (σ ^ 2) ^ ((t : ℝ) - (l : ℝ)))) /
    ∏ t ∈ (Finset.range (l + 1)).erase (k : ℕ),
      (1 - Real.exp (σ ^ 2) ^ (-|(t : ℝ) - (k : ℝ)|))

private lemma hankelMatrix_mulVec_logNormalOrthoAux (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (l : ℕ) :
    hankelMatrix (logNormalInvMoment μ σ) (l + 1) *ᵥ logNormalOrthoAux μ σ l =
      fun i : Fin (l + 1) ↦
        if (i : ℕ) = l then
          Real.sqrt (Real.exp (-2 * (l : ℝ) * μ) * Real.exp (σ ^ 2) ^ (2 * l ^ 2) *
            ∏ t ∈ Finset.range l, (1 - Real.exp (σ ^ 2) ^ ((t : ℝ) - (l : ℝ))))
        else 0 := by
  set ς : ℝ := Real.exp (σ ^ 2)
  set P_l : ℝ := Real.sqrt (∏ t ∈ Finset.range l, (1 - ς ^ ((t : ℝ) - (l : ℝ))))
  have hQ_eq : ∀ k : Fin (l + 1), logNormalInvMoment μ σ k * logNormalOrthoAux μ σ l k =
      (ς ^ ((l : ℝ) ^ 2 / 2) * P_l) /
        ∏ t ∈ Finset.univ.erase k, (ς ^ (k : ℕ) - ς ^ (t : ℕ)) := fun k ↦ by
    have hprod := prod_varsigma_sub_eq σ k; dsimp only at hprod; rw [hprod]
    have hsign : (-1 : ℝ) ^ (l + (k : ℕ)) * (-1 : ℝ) ^ (l - (k : ℕ)) = 1 := by
      rw [← pow_add, show l + (k : ℕ) + (l - (k : ℕ)) = 2 * l by omega, pow_mul, neg_one_sq,
        one_pow]
    have hexp_all :
        Real.exp ((k : ℝ) * μ) * ς ^ (((k : ℝ) - (l : ℝ) - 2 * (k : ℝ) ^ 2) / 2) *
          Real.exp (((k : ℝ) ^ 2 + ((l : ℝ) * (l + 1) - (k : ℝ) * (k + 1)) / 2) * σ ^ 2) *
          logNormalInvMoment μ σ k = ς ^ ((l : ℝ) ^ 2 / 2) := by
      rw [logNormalInvMoment_def]; dsimp only [ς]
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
        Real.log_exp, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hne : (-1 : ℝ) ^ (l - (k : ℕ)) *
        Real.exp (((k : ℝ) ^ 2 + ((l : ℝ) * (l + 1) - (k : ℝ) * (k + 1)) / 2) * σ ^ 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (Real.exp_ne_zero _)
    dsimp only [logNormalOrthoAux]; rw [mul_div_assoc', ← mul_div_mul_right _ _ hne]; congr 1
    · calc _ = ((-1 : ℝ) ^ (l + (k : ℕ)) * (-1 : ℝ) ^ (l - (k : ℕ))) *
            (Real.exp ((k : ℝ) * μ) * ς ^ (((k : ℝ) - (l : ℝ) - 2 * (k : ℝ) ^ 2) / 2) *
              Real.exp (((k : ℝ) ^ 2 + ((l : ℝ) * (l + 1) - (k : ℝ) * (k + 1)) / 2) * σ ^ 2) *
              logNormalInvMoment μ σ k) * P_l := by ring
        _ = ς ^ ((l : ℝ) ^ 2 / 2) * P_l := by rw [hsign, hexp_all, one_mul]
    · ring
  have hς_inj : Function.Injective fun i : Fin (l + 1) ↦ ς ^ (i : ℕ) := by
    have h1 : 1 < ς := Real.one_lt_exp_iff.mpr (sq_pos_of_ne_zero hσ)
    intro a b hab; by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact (pow_lt_pow_right₀ h1 hlt).ne hab
    · exact (pow_lt_pow_right₀ h1 hgt).ne' hab
  ext i; rw [hankelMatrix_logNormalInvMoment_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal]
  have hdiag_in : (Matrix.diagonal (fun j : Fin (l + 1) ↦ logNormalInvMoment μ σ j) *ᵥ
      logNormalOrthoAux μ σ l) =
      fun k : Fin (l + 1) ↦ logNormalInvMoment μ σ k * logNormalOrthoAux μ σ l k :=
    funext fun k ↦ Matrix.mulVec_diagonal _ _ k
  have hrow : (Matrix.vandermonde (fun a : Fin (l + 1) ↦ ς ^ (a : ℕ)) *ᵥ
      (fun k : Fin (l + 1) ↦ logNormalInvMoment μ σ k * logNormalOrthoAux μ σ l k)) i =
      (ς ^ ((l : ℝ) ^ 2 / 2) * P_l) * ∑ k : Fin (l + 1), (ς ^ (k : ℕ)) ^ (i : ℕ) /
        ∏ t ∈ Finset.univ.erase k, (ς ^ (k : ℕ) - ς ^ (t : ℕ)) := by
    simp only [Matrix.mulVec, Matrix.vandermonde_apply, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hQ_eq k, ← pow_mul, mul_comm (i : ℕ) (k : ℕ), pow_mul]; ring
  rw [hdiag_in, hrow, lagrange_vandermonde_col_eq hς_inj i]
  by_cases hi : (i : ℕ) = l
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      mul_one, logNormalInvMoment_def, hi, sqrt_logNormalSchur_eq]
    dsimp only [ς]
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← exp_natCast_mul, ← mul_assoc,
      ← Real.exp_add, ← Real.exp_add]
    congr 2; push_cast; ring
  · simp only [hi, ite_false, mul_zero]

/-- **Closed form for the lognormal recursive Hankel Schur complement** when `σ ≠ 0`:
`hankelSchur (logNormalInvMoment μ σ) l = exp (-2 * l * μ) * exp (σ²) ^ (2 * l²) * ∏ t < l, ...`.
-/
theorem hankelSchur_logNormalInvMoment (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (l : ℕ) :
    hankelSchur (logNormalInvMoment μ σ) l =
      Real.exp (-2 * (l : ℝ) * μ) * Real.exp (σ ^ 2) ^ (2 * l ^ 2) *
        ∏ t ∈ Finset.range l, (1 - Real.exp (σ ^ 2) ^ ((t : ℝ) - (l : ℝ))) := by
  set ς : ℝ := Real.exp (σ ^ 2)
  set P_l : ℝ := Real.sqrt (∏ t ∈ Finset.range l, (1 - ς ^ ((t : ℝ) - (l : ℝ))))
  set s' : ℝ := Real.exp (-2 * (l : ℝ) * μ) * ς ^ (2 * l ^ 2) *
    ∏ t ∈ Finset.range l, (1 - ς ^ ((t : ℝ) - (l : ℝ)))
  have hs'_pos : 0 < s' :=
    mul_pos (mul_pos (Real.exp_pos _) (pow_pos (Real.exp_pos _) _))
      (prod_one_sub_varsigma_pos hσ l)
  have hP_pos : 0 < P_l := Real.sqrt_pos.mpr (prod_one_sub_varsigma_pos hσ l)
  have hcl_last : logNormalOrthoAux μ σ l (Fin.last l) = (Real.sqrt s')⁻¹ := by
    dsimp only [logNormalOrthoAux]
    have hden_eq : ∏ t ∈ (Finset.range (l + 1)).erase l, (1 - ς ^ (-|(t : ℝ) - (l : ℝ)|)) =
        ∏ t ∈ Finset.range l, (1 - ς ^ ((t : ℝ) - (l : ℝ))) := by
      rw [show (Finset.range (l + 1)).erase l = Finset.range l from by
        ext t; simp only [Finset.mem_erase, Finset.mem_range]; omega]
      refine Finset.prod_congr rfl fun t ht ↦ ?_
      rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr (Finset.mem_range.mp ht))), neg_neg]
    simp only [Fin.val_last]
    rw [show l + l = 2 * l by ring, pow_mul, neg_one_sq, one_pow, one_mul, hden_eq,
      sqrt_logNormalSchur_eq,
      show (((l : ℝ) - (l : ℝ) - 2 * (l : ℝ) ^ 2) / 2) = -((l : ℝ) ^ 2) by ring,
      Real.rpow_neg (Real.exp_pos _).le, ← Nat.cast_pow, Real.rpow_natCast,
      show ∏ t ∈ Finset.range l, (1 - ς ^ ((t : ℝ) - (l : ℝ))) = P_l * P_l from
        (Real.mul_self_sqrt (prod_one_sub_varsigma_pos hσ l).le).symm,
      show P_l * P_l = P_l ^ 2 from (sq P_l).symm, Real.sqrt_sq hP_pos.le,
      show Real.exp (-(l : ℝ) * μ) = (Real.exp ((l : ℝ) * μ))⁻¹ from by
        rw [← Real.exp_neg]; ring_nf]
    field_simp [hP_pos.ne', (pow_pos (Real.exp_pos _) _).ne', (Real.exp_pos _).ne']
  have hc'_dot : logNormalOrthoAux μ σ l ⬝ᵥ
      (hankelMatrix (logNormalInvMoment μ σ) (l + 1) *ᵥ logNormalOrthoAux μ σ l) = 1 := by
    rw [hankelMatrix_mulVec_logNormalOrthoAux μ hσ l, dotProduct,
      Finset.sum_eq_single (Fin.last l)
        (fun i _ hi ↦ by simp [show (i : ℕ) ≠ l from fun h ↦ hi (Fin.ext h)]) (by simp)]
    simp only [Fin.val_last, ite_true, hcl_last]
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr hs'_pos).ne'
  have hpos := posDef_hankelMatrix_logNormalInvMoment μ hσ (l + 1)
  have hs_pos : 0 < hankelSchur (logNormalInvMoment μ σ) l := hankelSchur_pos_of_posDef hpos
  let ratio : ℝ := Real.sqrt s' / Real.sqrt (hankelSchur (logNormalInvMoment μ σ) l)
  have hratio_mul : hankelMatrix (logNormalInvMoment μ σ) (l + 1) *ᵥ logNormalOrthoAux μ σ l =
      hankelMatrix (logNormalInvMoment μ σ) (l + 1) *ᵥ
        (ratio • hankelOrthoVec (logNormalInvMoment μ σ) l) := by
    rw [Matrix.mulVec_smul, hankelMatrix_mulVec_hankelOrthoVec hpos,
      hankelMatrix_mulVec_logNormalOrthoAux μ hσ l]
    ext i; by_cases hi : (i : ℕ) = l
    · simp only [hi, ite_true, Pi.smul_apply, smul_eq_mul]
      dsimp only [ratio]; rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hs_pos).ne']
    · simp only [hi, ite_false, Pi.smul_apply, smul_eq_mul, mul_zero]
  have hc'_eq := hpos.mulVec_injective hratio_mul
  have hratio_sq : ratio ^ 2 = 1 := by
    have h1 := hc'_dot
    rw [hc'_eq, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      hankelOrthoVec_dot_hankelMatrix_mulVec_self hpos] at h1; nlinarith
  have hratio_pos : 0 < ratio := div_pos (Real.sqrt_pos.mpr hs'_pos) (Real.sqrt_pos.mpr hs_pos)
  exact ((Real.sqrt_inj hs'_pos.le hs_pos.le).mp
    ((div_eq_one_iff_eq (Real.sqrt_pos.mpr hs_pos).ne').mp (by nlinarith))).symm

/-- **Exact closed form for lognormal Hankel Gram–Schmidt orthogonal vectors** when `σ ≠ 0`:
`c_{l,k} = (-1)^(l+k) exp(kμ) ς^((k-l-2k²)/2) √(∏_{t<l} (1 - ς^{t-l})) / ∏_{t≠k} (1 - ς^{-|t-k|})`.
-/
theorem hankelOrthoVec_logNormalInvMoment_apply (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (l : ℕ)
    (k : Fin (l + 1)) :
    hankelOrthoVec (logNormalInvMoment μ σ) l k =
      (-1 : ℝ) ^ (l + (k : ℕ)) * Real.exp ((k : ℝ) * μ) *
        Real.exp (σ ^ 2) ^ (((k : ℝ) - (l : ℝ) - 2 * (k : ℝ) ^ 2) / 2) *
        Real.sqrt (∏ t ∈ Finset.range l, (1 - Real.exp (σ ^ 2) ^ ((t : ℝ) - (l : ℝ)))) /
        ∏ t ∈ (Finset.range (l + 1)).erase (k : ℕ),
          (1 - Real.exp (σ ^ 2) ^ (-|(t : ℝ) - (k : ℝ)|)) := by
  have hpos := posDef_hankelMatrix_logNormalInvMoment μ hσ (l + 1)
  have hAmul : hankelMatrix (logNormalInvMoment μ σ) (l + 1) *ᵥ logNormalOrthoAux μ σ l =
      hankelMatrix (logNormalInvMoment μ σ) (l + 1) *ᵥ
        hankelOrthoVec (logNormalInvMoment μ σ) l := by
    rw [hankelMatrix_mulVec_logNormalOrthoAux μ hσ l, hankelMatrix_mulVec_hankelOrthoVec hpos,
      hankelSchur_logNormalInvMoment μ hσ l]
  exact congrFun (hpos.mulVec_injective hAmul).symm k

end ProbabilityTheory
