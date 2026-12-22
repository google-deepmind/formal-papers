module

public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.Probability.Concentration.EfronStein

/-!
# Quenouille–Tukey Delete-One Jackknife, Bias Reduction, and Efron–Stein Variance Bounds

Formalizes delete-one jackknife operators, Quenouille bias reduction, Tukey pseudo-values, Bessel
variance recovery, real/leave-one-out Efron–Stein bounds, and conservative jackknife bounds.

## Main declarations

- `ProbabilityTheory.jackknifeReplicate`, `ProbabilityTheory.jackknifeMean`,
  `ProbabilityTheory.jackknifeBias`, `ProbabilityTheory.jackknifeBiasCorrected`,
  `ProbabilityTheory.jackknifePseudoValue`, `ProbabilityTheory.jackknifeVariance`,
  `ProbabilityTheory.plugInVariance`: delete-one jackknife operators and sample variances.
- `ProbabilityTheory.integral_variance_update_eq_half_integral_sq_sub`,
  `ProbabilityTheory.variance_pi_le_sum_integral_sq_sub_of_update_eq`: real and leave-one-out
  Efron–Stein bounds on `Measure.pi μ`.
- `ProbabilityTheory.IsSymmetricStatistic`, `ProbabilityTheory.rademacherPairProd`,
  `ProbabilityTheory.integral_sum_sq_jackknifeReplicate_sub_eq`,
  `ProbabilityTheory.variance_le_succ_div_mul_integral_jackknifeVariance`,
  `ProbabilityTheory.variance_jackknifeMean_le_integral_jackknifeVariance`: symmetric jackknife
  variance bounds and strict upward-bias witness.
-/

@[expose] public section

open Filter MeasureTheory Finset
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Delete-one jackknife replicates, bias estimators, pseudo-values, and variance -/

section Operators
variable {n : ℕ} {α : Type*}

/-- The `i`-th delete-one jackknife replicate `T (i.removeNth x)`. -/
def jackknifeReplicate {E : Type*} (T : (Fin n → α) → E) (x : Fin (n + 1) → α) (i : Fin (n + 1)) :
    E := T (i.removeNth x)

/-- Definitional equality for `jackknifeReplicate`. -/
theorem jackknifeReplicate_def {E : Type*} (T : (Fin n → α) → E) (x : Fin (n + 1) → α) :
    jackknifeReplicate T x = fun i ↦ T (i.removeNth x) := rfl

/-- Pointwise evaluation of `jackknifeReplicate T x` at index `i`. -/
@[simp, grind =] theorem jackknifeReplicate_apply {E : Type*} (T : (Fin n → α) → E)
    (x : Fin (n + 1) → α) (i : Fin (n + 1)) : jackknifeReplicate T x i = T (i.removeNth x) := rfl

/-- The delete-one jackknife replicate mean `((n + 1 : ℝ))⁻¹ • ∑ i, jackknifeReplicate T x i`. -/
noncomputable def jackknifeMean {E : Type*} [AddCommMonoid E] [Module ℝ E] (T : (Fin n → α) → E)
    (x : Fin (n + 1) → α) : E := ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (n + 1), jackknifeReplicate T x i

/-- Definitional equality for `jackknifeMean`. -/
theorem jackknifeMean_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (T : (Fin n → α) → E)
    (x : Fin (n + 1) → α) :
    jackknifeMean T x = ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (n + 1), jackknifeReplicate T x i := rfl

/-- The jackknife replicate mean of a constant statistic equals that constant. -/
@[simp] theorem jackknifeMean_const {E : Type*} [AddCommMonoid E] [Module ℝ E] (c : E)
    (x : Fin (n + 1) → α) : jackknifeMean (fun _ : Fin n → α ↦ c) x = c := by
  have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [jackknifeMean_def]
  simp only [jackknifeReplicate_apply, sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hpos, one_smul]

section GroupOperators
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma sum_sub_jackknifeMean (T : (Fin n → α) → E) (x : Fin (n + 1) → α) :
    ∑ i : Fin (n + 1), (T (i.removeNth x) - jackknifeMean T x) = 0 := by
  have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    jackknifeMean_def, smul_smul, mul_inv_cancel₀ hpos, one_smul]
  simp only [jackknifeReplicate_apply, sub_self]

/-- The Quenouille delete-one jackknife bias estimator `n • (jackknifeMean T x - S x)`. -/
noncomputable def jackknifeBias (S : (Fin (n + 1) → α) → E) (T : (Fin n → α) → E)
    (x : Fin (n + 1) → α) : E := (n : ℝ) • (jackknifeMean T x - S x)

/-- Definitional equality for `jackknifeBias`. -/
theorem jackknifeBias_def (S : (Fin (n + 1) → α) → E) (T : (Fin n → α) → E)
    (x : Fin (n + 1) → α) : jackknifeBias S T x = (n : ℝ) • (jackknifeMean T x - S x) := rfl

/-- At sample size `1` (`n = 0`), the jackknife bias estimator vanishes identically. -/
@[simp, grind =] theorem jackknifeBias_zero_left (S : (Fin 1 → α) → E) (T : (Fin 0 → α) → E)
    (x : Fin 1 → α) : jackknifeBias S T x = 0 := by simp [jackknifeBias_def]

/-- The Quenouille bias-corrected jackknife estimator `(n + 1) • S x - n • jackknifeMean T x`. -/
noncomputable def jackknifeBiasCorrected (S : (Fin (n + 1) → α) → E) (T : (Fin n → α) → E)
    (x : Fin (n + 1) → α) : E := ((n + 1 : ℕ) : ℝ) • S x - (n : ℝ) • jackknifeMean T x

/-- Definitional equality for `jackknifeBiasCorrected`. -/
theorem jackknifeBiasCorrected_def (S : (Fin (n + 1) → α) → E) (T : (Fin n → α) → E)
    (x : Fin (n + 1) → α) :
    jackknifeBiasCorrected S T x = ((n + 1 : ℕ) : ℝ) • S x - (n : ℝ) • jackknifeMean T x := rfl

/-- At sample size `1` (`n = 0`), the bias-corrected jackknife estimator reduces to `S x`. -/
@[simp, grind =] theorem jackknifeBiasCorrected_zero_left (S : (Fin 1 → α) → E)
    (T : (Fin 0 → α) → E) (x : Fin 1 → α) : jackknifeBiasCorrected S T x = S x := by
  simp [jackknifeBiasCorrected_def]

/-- The Quenouille bias-corrected estimator equals `S x - jackknifeBias S T x`. -/
@[grind =] theorem jackknifeBiasCorrected_eq_sub_jackknifeBias (S : (Fin (n + 1) → α) → E)
    (T : (Fin n → α) → E) (x : Fin (n + 1) → α) :
    jackknifeBiasCorrected S T x = S x - jackknifeBias S T x := by
  rw [jackknifeBiasCorrected_def, jackknifeBias_def, Nat.cast_add, Nat.cast_one, add_smul,
    one_smul, smul_sub]; abel

/-- The `i`-th Tukey jackknife pseudo-value `(n + 1) • S x - n • jackknifeReplicate T x i`. -/
noncomputable def jackknifePseudoValue (S : (Fin (n + 1) → α) → E) (T : (Fin n → α) → E)
    (x : Fin (n + 1) → α) (i : Fin (n + 1)) : E :=
  ((n + 1 : ℕ) : ℝ) • S x - (n : ℝ) • jackknifeReplicate T x i

/-- Definitional equality for `jackknifePseudoValue`. -/
theorem jackknifePseudoValue_def (S : (Fin (n + 1) → α) → E) (T : (Fin n → α) → E)
    (x : Fin (n + 1) → α) (i : Fin (n + 1)) : jackknifePseudoValue S T x i =
      ((n + 1 : ℕ) : ℝ) • S x - (n : ℝ) • jackknifeReplicate T x i := rfl

/-- At sample size `1` (`n = 0`), the sole Tukey pseudo-value reduces to `S x`. -/
@[simp, grind =] theorem jackknifePseudoValue_zero_left (S : (Fin 1 → α) → E)
    (T : (Fin 0 → α) → E) (x : Fin 1 → α) (i : Fin 1) : jackknifePseudoValue S T x i = S x := by
  simp [jackknifePseudoValue_def]

/-- Centered Tukey pseudo-value deviations equal `-(n : ℝ) • (T_{(-i)} x - jackknifeMean T x)`. -/
@[grind =] theorem jackknifePseudoValue_sub_jackknifeBiasCorrected (S : (Fin (n + 1) → α) → E)
    (T : (Fin n → α) → E) (x : Fin (n + 1) → α) (i : Fin (n + 1)) :
    jackknifePseudoValue S T x i - jackknifeBiasCorrected S T x =
      -((n : ℝ) • (jackknifeReplicate T x i - jackknifeMean T x)) := by
  rw [jackknifePseudoValue_def, jackknifeBiasCorrected_def, smul_sub]; abel

/-- Averaging the Tukey pseudo-values recovers the Quenouille bias-corrected estimator. -/
theorem avg_jackknifePseudoValue_eq_jackknifeBiasCorrected (S : (Fin (n + 1) → α) → E)
    (T : (Fin n → α) → E) (x : Fin (n + 1) → α) :
    ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (n + 1), jackknifePseudoValue S T x i =
      jackknifeBiasCorrected S T x := by
  have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simp_rw [jackknifePseudoValue_def, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, ← smul_sum]
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hpos, one_smul, smul_comm ((n + 1 : ℕ) : ℝ)⁻¹ (n : ℝ),
    ← jackknifeMean_def, ← jackknifeBiasCorrected_def]

end GroupOperators

/-- The Tukey–Efron delete-one jackknife variance estimator. -/
noncomputable def jackknifeVariance (T : (Fin n → α) → ℝ) (x : Fin (n + 1) → α) : ℝ :=
  ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ i, (jackknifeReplicate T x i - jackknifeMean T x) ^ 2

/-- Definitional equality for `jackknifeVariance`. -/
theorem jackknifeVariance_def (T : (Fin n → α) → ℝ) (x : Fin (n + 1) → α) : jackknifeVariance T x =
    ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ i, (jackknifeReplicate T x i - jackknifeMean T x) ^ 2 := rfl

/-- The delete-one jackknife variance estimator is always nonnegative. -/
@[simp] theorem jackknifeVariance_nonneg (T : (Fin n → α) → ℝ) (x : Fin (n + 1) → α) :
    0 ≤ jackknifeVariance T x :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg (n + 1)))
    (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- At sample size `1` (`n = 0`), the delete-one jackknife variance vanishes identically. -/
@[simp, grind =] theorem jackknifeVariance_zero_left (T : (Fin 0 → α) → ℝ) (x : Fin 1 → α) :
    jackknifeVariance T x = 0 := by simp [jackknifeVariance_def]

/-- The delete-one jackknife variance of a constant statistic is `0`. -/
@[simp] theorem jackknifeVariance_const (c : ℝ) (x : Fin (n + 1) → α) :
    jackknifeVariance (fun _ : Fin n → α ↦ c) x = 0 := by simp [jackknifeVariance_def]

/-- Adding a constant `c` to a statistic leaves its delete-one jackknife variance unchanged. -/
@[simp] theorem jackknifeVariance_add_const (T : (Fin n → α) → ℝ) (c : ℝ) (x : Fin (n + 1) → α) :
    jackknifeVariance (fun y ↦ T y + c) x = jackknifeVariance T x := by
  have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hmean : jackknifeMean (fun y ↦ T y + c) x = jackknifeMean T x + c := by
    simp only [jackknifeMean_def, jackknifeReplicate_apply, sum_add_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  simp only [jackknifeVariance_def, jackknifeReplicate_apply, hmean, add_sub_add_right_eq_sub]

/-- Scaling a statistic by `c` scales its delete-one jackknife variance by `c ^ 2`. -/
@[simp] theorem jackknifeVariance_const_mul (c : ℝ) (T : (Fin n → α) → ℝ) (x : Fin (n + 1) → α) :
    jackknifeVariance (fun y ↦ c * T y) x = c ^ 2 * jackknifeVariance T x := by
  have hmean : jackknifeMean (fun y ↦ c * T y) x = c * jackknifeMean T x := by
    simp only [jackknifeMean_def, jackknifeReplicate_apply, ← mul_sum, smul_eq_mul]; ring
  simp only [jackknifeVariance_def, jackknifeReplicate_apply, hmean]
  simp_rw [show ∀ i : Fin (n + 1), (c * T (i.removeNth x) - c * jackknifeMean T x) ^ 2 =
    c ^ 2 * (T (i.removeNth x) - jackknifeMean T x) ^ 2 from fun _ ↦ by ring, ← mul_sum]; ring

end Operators

/-! ### Tukey pseudo-value variance identity, Quenouille bias elimination, and Bessel correction -/

section BiasAndPseudoValues
variable {n : ℕ} {α : Type*}

private lemma sum_sq_jackknifeReplicate_sub_jackknifeMean (T : (Fin n → α) → ℝ)
    (x : Fin (n + 1) → α) :
    ∑ i : Fin (n + 1), (jackknifeReplicate T x i - jackknifeMean T x) ^ 2 =
      (2 * ((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (jackknifeReplicate T x i - jackknifeReplicate T x j) ^ 2 := by
  have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hinner : ∀ i : Fin (n + 1),
      ∑ j : Fin (n + 1), (jackknifeReplicate T x i - jackknifeReplicate T x j) ^ 2 =
        ((n + 1 : ℕ) : ℝ) * (T (i.removeNth x) - jackknifeMean T x) ^ 2 +
          ∑ j : Fin (n + 1), (T (j.removeNth x) - jackknifeMean T x) ^ 2 := fun i ↦ by
    have hpair : ∀ j : Fin (n + 1), (jackknifeReplicate T x i - jackknifeReplicate T x j) ^ 2 =
        (T (i.removeNth x) - jackknifeMean T x) ^ 2 - 2 * ((T (i.removeNth x) - jackknifeMean T x) *
          (T (j.removeNth x) - jackknifeMean T x)) +
          (T (j.removeNth x) - jackknifeMean T x) ^ 2 := fun _ ↦ by
      simp only [jackknifeReplicate_apply]; ring
    simp_rw [hpair, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_sub_jackknifeMean T x,
      mul_zero, sub_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    jackknifeReplicate_apply]; field_simp; ring

/-- Pairwise squared-difference representation of `jackknifeVariance`. -/
theorem jackknifeVariance_eq_sum_sq_sub (T : (Fin n → α) → ℝ) (x : Fin (n + 1) → α) :
    jackknifeVariance T x = ((n : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) ^ 2)) *
      ∑ i, ∑ j, (jackknifeReplicate T x i - jackknifeReplicate T x j) ^ 2 := by
  rw [jackknifeVariance_def, sum_sq_jackknifeReplicate_sub_jackknifeMean]; ring

/-- Tukey's pseudo-value sample variance equals `jackknifeVariance T x` for every `S` (`0 < n`). -/
theorem pseudoValue_variance_eq_jackknifeVariance (hn : 0 < n) (S : (Fin (n + 1) → α) → ℝ)
    (T : (Fin n → α) → ℝ) (x : Fin (n + 1) → α) :
    ((n : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹ *
        ∑ i : Fin (n + 1), (jackknifePseudoValue S T x i - jackknifeBiasCorrected S T x) ^ 2 =
      jackknifeVariance T x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simp_rw [jackknifePseudoValue_sub_jackknifeBiasCorrected, smul_eq_mul, neg_sq, mul_pow, ← mul_sum,
    jackknifeVariance_def]; field_simp

section BochnerBias
variable {E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure (Fin (n + 1) → α)} {S : (Fin (n + 1) → α) → E} {T : (Fin n → α) → E}

private lemma integrable_jackknifeMean_of_forall
    (hT_int : ∀ i : Fin (n + 1), Integrable (fun x ↦ jackknifeReplicate T x i) μ) :
    Integrable (jackknifeMean T) μ :=
  (integrable_finsetSum univ fun i _ ↦ hT_int i).smul (((n + 1 : ℕ) : ℝ)⁻¹)

/-- `jackknifeBiasCorrected` eliminates `O(n⁻¹)` bias, leaving `-(n * (n + 1))⁻¹ • a₂`. -/
theorem integral_jackknifeBiasCorrected_sub_eq_of_second_order_bias {θ a₁ a₂ : E} (hn : 0 < n)
    (hS_int : Integrable S μ)
    (hT_int : ∀ i : Fin (n + 1), Integrable (fun x ↦ jackknifeReplicate T x i) μ)
    (hS : ∫ x, S x ∂μ = θ + ((n + 1 : ℕ) : ℝ)⁻¹ • a₁ + (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ • a₂)
    (hT : ∀ i : Fin (n + 1),
      ∫ x, jackknifeReplicate T x i ∂μ = θ + (n : ℝ)⁻¹ • a₁ + ((n : ℝ) ^ 2)⁻¹ • a₂) :
    ∫ x, jackknifeBiasCorrected S T x ∂μ - θ = -(((n : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹ • a₂) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hmean : ∫ x, jackknifeMean T x ∂μ = θ + (n : ℝ)⁻¹ • a₁ + ((n : ℝ) ^ 2)⁻¹ • a₂ := by
    simp_rw [jackknifeMean_def]; rw [integral_smul, integral_finsetSum univ fun i _ ↦ hT_int i]
    simp only [hT, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hpos, one_smul]
  have hint_sub : ∫ x, jackknifeBiasCorrected S T x ∂μ =
      ((n + 1 : ℕ) : ℝ) • (∫ x, S x ∂μ) - (n : ℝ) • ∫ x, jackknifeMean T x ∂μ := by
    change ∫ x, (((n + 1 : ℕ) : ℝ) • S) x - ((n : ℝ) • jackknifeMean T) x ∂μ = _
    rw [integral_sub (hS_int.smul _) ((integrable_jackknifeMean_of_forall hT_int).smul _)]
    simp only [Pi.smul_apply, integral_smul]
  rw [hint_sub, hS, hmean, smul_add, smul_add, smul_add, smul_add, smul_smul, smul_smul,
    smul_smul, smul_smul, mul_inv_cancel₀ hpos, mul_inv_cancel₀ hn0]
  simp only [one_smul]
  have hc₂ : ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ - (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ =
      -(((n : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹) := by field_simp; push_cast; ring
  have hθ : ((n + 1 : ℕ) : ℝ) • θ - (n : ℝ) • θ = θ := by
    rw [← sub_smul, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_smul]
  rw [show (((n + 1 : ℕ) : ℝ) • θ + a₁ + (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) • a₂ -
      ((n : ℝ) • θ + a₁ + ((n : ℝ) * ((n : ℝ) ^ 2)⁻¹) • a₂)) - θ =
      (((n + 1 : ℕ) : ℝ) • θ - (n : ℝ) • θ) - θ +
        ((((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ - (n : ℝ) * ((n : ℝ) ^ 2)⁻¹) • a₂)
    by rw [sub_smul]; abel, hθ, sub_self, zero_add, hc₂, neg_smul]

/-- Exact unbiasedness of `jackknifeBiasCorrected S T` under purely first-order `n⁻¹` bias. -/
theorem integral_jackknifeBiasCorrected_eq_of_first_order_bias {θ a₁ : E} (hn : 0 < n)
    (hS_int : Integrable S μ)
    (hT_int : ∀ i : Fin (n + 1), Integrable (fun x ↦ jackknifeReplicate T x i) μ)
    (hS : ∫ x, S x ∂μ = θ + ((n + 1 : ℕ) : ℝ)⁻¹ • a₁)
    (hT : ∀ i : Fin (n + 1), ∫ x, jackknifeReplicate T x i ∂μ = θ + (n : ℝ)⁻¹ • a₁) :
    ∫ x, jackknifeBiasCorrected S T x ∂μ = θ := by
  simpa only [smul_zero, neg_zero, sub_eq_zero] using
    integral_jackknifeBiasCorrected_sub_eq_of_second_order_bias (θ := θ) (a₁ := a₁) (a₂ := 0) hn
      hS_int hT_int (by rw [hS, smul_zero, add_zero]) (fun i ↦ by rw [hT i, smul_zero, add_zero])

/-- Exact unbiasedness of `jackknifeBias S T` for `((n + 1)⁻¹) • a₁` under `O(n⁻¹)` bias. -/
theorem integral_jackknifeBias_eq_of_first_order_bias {θ a₁ : E} (hn : 0 < n)
    (hS_int : Integrable S μ)
    (hT_int : ∀ i : Fin (n + 1), Integrable (fun x ↦ jackknifeReplicate T x i) μ)
    (hS : ∫ x, S x ∂μ = θ + ((n + 1 : ℕ) : ℝ)⁻¹ • a₁)
    (hT : ∀ i : Fin (n + 1), ∫ x, jackknifeReplicate T x i ∂μ = θ + (n : ℝ)⁻¹ • a₁) :
    ∫ x, jackknifeBias S T x ∂μ = ((n + 1 : ℕ) : ℝ)⁻¹ • a₁ := by
  have hbc := integral_jackknifeBiasCorrected_eq_of_first_order_bias hn hS_int hT_int hS hT
  have hbc_int : Integrable (jackknifeBiasCorrected S T) μ :=
    (hS_int.smul ((n + 1 : ℕ) : ℝ)).sub ((integrable_jackknifeMean_of_forall hT_int).smul (n : ℝ))
  rw [show jackknifeBias S T = fun x ↦ S x - jackknifeBiasCorrected S T x from funext fun x ↦ by
    rw [jackknifeBiasCorrected_eq_sub_jackknifeBias, sub_sub_cancel],
    integral_sub hS_int hbc_int, hS, hbc, add_sub_cancel_left]

end BochnerBias

private lemma sum_removeNth_apply {M : Type*} [AddCommGroup M] (f : α → M) (x : Fin (n + 1) → α)
    (i : Fin (n + 1)) : ∑ j : Fin n, f (i.removeNth x j) = (∑ k : Fin (n + 1), f (x k)) - f (x i) :=
  by rw [Fin.sum_univ_succAbove (fun k ↦ f (x k)) i, add_sub_cancel_left]; rfl

/-- For a sample-mean statistic, `jackknifeMean` coincides with the full sample mean. -/
theorem jackknifeMean_sampleMean (hn : 0 < n) (ψ : α → ℝ) (x : Fin (n + 1) → α) :
    jackknifeMean (fun y : Fin n → α ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, ψ (y j)) x =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ψ (x i) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [jackknifeMean_def]
  simp only [jackknifeReplicate_apply, sum_removeNth_apply, smul_eq_mul, ← mul_sum,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show ((n + 1 : ℕ) : ℝ) * (∑ k, ψ (x k)) - ∑ k, ψ (x k) = (n : ℝ) * ∑ k, ψ (x k) by
    rw [Nat.cast_add, Nat.cast_one]; ring, ← mul_assoc ((n : ℝ)⁻¹), inv_mul_cancel₀ hn0, one_mul]

/-- For a sample-mean statistic, the Quenouille jackknife bias estimator vanishes identically. -/
theorem jackknifeBias_sampleMean (hn : 0 < n) (ψ : α → ℝ) (x : Fin (n + 1) → α) :
    jackknifeBias (fun z : Fin (n + 1) → α ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ψ (z i))
      (fun y : Fin n → α ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, ψ (y j)) x = 0 := by
  rw [jackknifeBias_def, jackknifeMean_sampleMean hn, sub_self, smul_zero]

/-- For a sample-mean statistic, the `i`-th Tukey jackknife pseudo-value equals `ψ (x i)`. -/
theorem jackknifePseudoValue_sampleMean (hn : 0 < n) (ψ : α → ℝ) (x : Fin (n + 1) → α)
    (i : Fin (n + 1)) :
    jackknifePseudoValue
      (fun z : Fin (n + 1) → α ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (n + 1), ψ (z k))
      (fun y : Fin n → α ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, ψ (y j)) x i = ψ (x i) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [jackknifePseudoValue_def]
  simp only [jackknifeReplicate_apply, sum_removeNth_apply, smul_eq_mul]
  rw [← mul_assoc ((n + 1 : ℕ) : ℝ), mul_inv_cancel₀ hpos, one_mul,
    ← mul_assoc (n : ℝ), mul_inv_cancel₀ hn0, one_mul, sub_sub_cancel]

/-- Sample-mean `jackknifeVariance` equals `(n * (n + 1))⁻¹` times squared sample deviations. -/
theorem jackknifeVariance_sampleMean (hn : 0 < n) (ψ : α → ℝ) (x : Fin (n + 1) → α) :
    jackknifeVariance (fun y : Fin n → α ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, ψ (y j)) x =
      ((n : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹ *
        ∑ k : Fin (n + 1), (ψ (x k) - ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ψ (x i)) ^ 2 := by
  rw [← pseudoValue_variance_eq_jackknifeVariance hn
    (fun z : Fin (n + 1) → α ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ψ (z i)) _ x]
  simp_rw [jackknifeBiasCorrected_eq_sub_jackknifeBias, jackknifeBias_sampleMean hn, sub_zero,
    jackknifePseudoValue_sampleMean hn]

/-- The empirical plug-in sample variance `m⁻¹ * ∑ k, (z k - m⁻¹ * ∑ l, z l) ^ 2` on `Fin m → ℝ`. -/
noncomputable def plugInVariance {m : ℕ} (z : Fin m → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ k : Fin m, (z k - (m : ℝ)⁻¹ * ∑ l : Fin m, z l) ^ 2

/-- Definitional equality for `plugInVariance`. -/
theorem plugInVariance_def {m : ℕ} (z : Fin m → ℝ) :
    plugInVariance z = (m : ℝ)⁻¹ * ∑ k : Fin m, (z k - (m : ℝ)⁻¹ * ∑ l : Fin m, z l) ^ 2 := rfl

/-- On an empty sample (`m = 0`), the plug-in variance equals `0`. -/
@[simp, grind =] theorem plugInVariance_zero (z : Fin 0 → ℝ) : plugInVariance z = 0 := by
  simp [plugInVariance_def]

/-- The plug-in empirical variance `plugInVariance z` is always nonnegative. -/
@[simp] theorem plugInVariance_nonneg {m : ℕ} (z : Fin m → ℝ) : 0 ≤ plugInVariance z :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Quenouille's bias-corrected jackknife of `plugInVariance` recovers Bessel sample variance. -/
theorem jackknifeBiasCorrected_plugInVariance (hn : 0 < n) (x : Fin (n + 1) → ℝ) :
    jackknifeBiasCorrected plugInVariance plugInVariance x =
      (n : ℝ)⁻¹ * ∑ i : Fin (n + 1), (x i - ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n + 1), x j) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  set xbar : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n + 1), x j
  set Q : ℝ := ∑ k : Fin (n + 1), (x k - xbar) ^ 2
  have hsum_dev : ∑ k : Fin (n + 1), (x k - xbar) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hpos, one_mul, sub_self]
  have hrep : ∀ i : Fin (n + 1), plugInVariance (i.removeNth x) =
      (n : ℝ)⁻¹ * Q - (((n + 1 : ℕ) : ℝ) / (n : ℝ) ^ 2) * (x i - xbar) ^ 2 := fun i ↦ by
    set ybar : ℝ := (n : ℝ)⁻¹ * ∑ j : Fin n, i.removeNth x j
    have hy_dev : ∑ j : Fin n, (i.removeNth x j - xbar) = -(x i - xbar) := by
      have := sum_removeNth_apply (fun t ↦ t - xbar) x i; rwa [hsum_dev, zero_sub] at this
    have hybar : ybar - xbar = -(n : ℝ)⁻¹ * (x i - xbar) := by
      have h1 : (n : ℝ)⁻¹ * ∑ j : Fin n, (i.removeNth x j - xbar) = ybar - xbar := by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
          ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
      linarith [h1, congrArg ((n : ℝ)⁻¹ * ·) hy_dev]
    rw [plugInVariance_def]; change (n : ℝ)⁻¹ * ∑ j : Fin n, (i.removeNth x j - ybar) ^ 2 = _
    simp_rw [show ∀ j, (i.removeNth x j - ybar) ^ 2 = (i.removeNth x j - xbar) ^ 2 -
        2 * (ybar - xbar) * (i.removeNth x j - xbar) + (ybar - xbar) ^ 2 from fun _ ↦ by ring,
      sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_removeNth_apply (fun t ↦ (t - xbar) ^ 2) x i,
      hy_dev, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hybar]
    rw [Nat.cast_add, Nat.cast_one]; field_simp; ring
  rw [jackknifeBiasCorrected_def, jackknifeMean_def]
  simp only [jackknifeReplicate_apply, hrep, plugInVariance_def, smul_eq_mul]
  change ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹ * Q) - (n : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹ *
    ∑ i : Fin (n + 1), ((n : ℝ)⁻¹ * Q - (((n + 1 : ℕ) : ℝ) / (n : ℝ) ^ 2) * (x i - xbar) ^ 2)) =
    (n : ℝ)⁻¹ * Q
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  change ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹ * Q) - (n : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹ *
    (((n + 1 : ℕ) : ℝ) * ((n : ℝ)⁻¹ * Q) - (((n + 1 : ℕ) : ℝ) / (n : ℝ) ^ 2) * Q)) = (n : ℝ)⁻¹ * Q
  field_simp; ring

end BiasAndPseudoValues

/-! ### Real-valued Efron–Stein inequality and leave-one-out proxy bound -/

section EfronSteinReal

private lemma integral_comp_measurePreserving {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {φ : Ω₁ → Ω₂}
    (hφ : MeasurePreserving φ μ₁ μ₂) {g : Ω₂ → ℝ} (hg : AEStronglyMeasurable g μ₂) :
    ∫ x, g (φ x) ∂μ₁ = ∫ y, g y ∂μ₂ := by
  rw [← hφ.map_eq, integral_map hφ.aemeasurable (hφ.map_eq.symm ▸ hg)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]

private theorem measurePreserving_update_prod (i : ι) :
    MeasurePreserving (fun p : (∀ j, α j) × α i ↦ Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) where
  measurable := measurable_update'
  map_eq := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
    have hpre : (fun p : (∀ j, α j) × α i ↦ Function.update p.1 i p.2) ⁻¹' Set.univ.pi s =
        (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
      ext ⟨x, y⟩; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
      refine ⟨fun h ↦ ⟨fun j ↦ ?_, by simpa using h i⟩, fun ⟨hx, hy⟩ j ↦ ?_⟩
      · rcases eq_or_ne j i with rfl | hji <;> [simp; simpa [hji] using h j]
      · rcases eq_or_ne j i with rfl | hji <;> [simpa using hy; simpa [hji] using hx j]
    rw [hpre, Measure.prod_prod, Measure.pi_pi, ← mul_prod_erase univ _ (mem_univ i)]
    simp only [Function.update_self, measure_univ, one_mul]
    rw [mul_comm _ (μ i (s i)), ← mul_prod_erase univ _ (mem_univ i)]
    exact congrArg (_ * ·) (prod_congr rfl fun j hj ↦
      by rw [Function.update_of_ne (ne_of_mem_erase hj)])

/-- `(x, y) ↦ (f x - f (Function.update x i y)) ^ 2` is integrable for `f ∈ L²(Measure.pi μ)`. -/
theorem integrable_sq_sub_update_prod {f : (∀ i, α i) → ℝ} (hL : MemLp f 2 (Measure.pi μ))
    (i : ι) : Integrable (fun p : (∀ j, α j) × α i ↦ (f p.1 - f (Function.update p.1 i p.2)) ^ 2)
      ((Measure.pi μ).prod (μ i)) :=
  ((hL.comp_fst (μ i)).sub
    (hL.comp_measurePreserving (measurePreserving_update_prod μ i))).integrable_sq

private theorem integrable_two_mul_variance_update_and_eq {f : (∀ i, α i) → ℝ}
    (hL : MemLp f 2 (Measure.pi μ)) (i : ι) :
    Integrable (fun x ↦ 2 * Var[fun y ↦ f (Function.update x i y); μ i]) (Measure.pi μ) ∧
      ∫ x, 2 * Var[fun y ↦ f (Function.update x i y); μ i] ∂Measure.pi μ =
        ∫ x, ∫ y, (f x - f (Function.update x i y)) ^ 2 ∂μ i ∂Measure.pi μ := by
  let d : (∀ j, α j) × α i → ℝ := fun p ↦ f p.1 - f (Function.update p.1 i p.2)
  have hd : MemLp d 2 ((Measure.pi μ).prod (μ i)) :=
    (hL.comp_fst (μ i)).sub (hL.comp_measurePreserving (measurePreserving_update_prod μ i))
  let Φ : (∀ j, α j) × (α i × α i) → (∀ j, α j) × α i :=
    fun q ↦ (Function.update q.1 i q.2.1, q.2.2)
  have hΦ_mp : MeasurePreserving Φ ((Measure.pi μ).prod ((μ i).prod (μ i)))
      ((Measure.pi μ).prod (μ i)) :=
    ((measurePreserving_update_prod μ i).prod (MeasurePreserving.id (μ i))).comp
      ((MeasureTheory.measurePreserving_prodAssoc (Measure.pi μ) (μ i) (μ i)).symm
        MeasurableEquiv.prodAssoc)
  have hHΦ : Integrable (fun q ↦ (d (Φ q)) ^ 2) ((Measure.pi μ).prod ((μ i).prod (μ i))) :=
    (hd.comp_measurePreserving hΦ_mp).integrable_sq
  have hae : (fun x ↦ ∫ z : α i × α i, (d (Φ (x, z))) ^ 2 ∂(μ i).prod (μ i)) =ᵐ[Measure.pi μ]
      fun x ↦ 2 * Var[fun y ↦ f (Function.update x i y); μ i] := by
    filter_upwards [MeasureTheory.MemLp.ae_memLp_prod_right
      (hL.comp_measurePreserving (measurePreserving_update_prod μ i))] with x hx
    have hx' : MemLp (fun y ↦ f (Function.update x i y)) 2 (μ i) := hx
    rw [show (fun z : α i × α i ↦ (d (Φ (x, z))) ^ 2) =
        fun z ↦ ‖f (Function.update x i z.1) - f (Function.update x i z.2)‖ ^ 2 from funext fun _ ↦
        by simp only [Φ, d, Function.update_idem, Real.norm_eq_abs, sq_abs],
      TauCeti.integral_norm_sub_sq_prod hx', probReal_univ, one_mul, variance_eq_sub hx']
    simp only [Real.norm_eq_abs, sq_abs, Pi.pow_apply]
  refine ⟨hHΦ.integral_prod_left.congr hae, ?_⟩
  rw [← integral_congr_ae hae, ← integral_prod _ hHΦ, integral_comp_measurePreserving hΦ_mp
    (g := fun p ↦ (d p) ^ 2) hd.integrable_sq.1, integral_prod _ hd.integrable_sq]

/-- For `f ∈ L²(Measure.pi μ)`, `x ↦ Var[fun y ↦ f (Function.update x i y); μ i]` is integrable. -/
theorem integrable_variance_update {f : (∀ i, α i) → ℝ} (hL : MemLp f 2 (Measure.pi μ)) (i : ι) :
    Integrable (fun x ↦ Var[fun y ↦ f (Function.update x i y); μ i]) (Measure.pi μ) := by
  simpa only [← mul_assoc, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_mul] using
    (integrable_two_mul_variance_update_and_eq μ hL i).1.const_mul (2 : ℝ)⁻¹

/-- Expected coordinate variance equals half the expected squared replacement difference. -/
theorem integral_variance_update_eq_half_integral_sq_sub {f : (∀ i, α i) → ℝ}
    (hL : MemLp f 2 (Measure.pi μ)) (i : ι) :
    ∫ x, Var[fun y ↦ f (Function.update x i y); μ i] ∂Measure.pi μ =
      (1 / 2 : ℝ) * ∫ x, ∫ y, (f x - f (Function.update x i y)) ^ 2 ∂μ i ∂Measure.pi μ := by
  have h := (integrable_two_mul_variance_update_and_eq μ hL i).2
  rw [integral_const_mul] at h; linarith

/-- **Leave-one-out proxy Efron–Stein inequality**: if each `g i ∈ L²(Measure.pi μ)` is invariant
under updating coordinate `i`, then `Var[f; Measure.pi μ] ≤ ∑ i, ∫ x, (f x - g i x) ^ 2`. -/
theorem variance_pi_le_sum_integral_sq_sub_of_update_eq {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    (hL : MemLp f 2 (Measure.pi μ)) {g : ι → (∀ j, α j) → ℝ}
    (hg : ∀ i, MemLp (g i) 2 (Measure.pi μ))
    (hupd : ∀ i x y, g i (Function.update x i y) = g i x) :
    Var[f; Measure.pi μ] ≤ ∑ i : ι, ∫ x, (f x - g i x) ^ 2 ∂Measure.pi μ := by
  refine (TauCeti.Probability.variance_pi_le_sum_integral_variance μ hf hL).trans
    (sum_le_sum fun i _ ↦ ?_)
  have hfg : Integrable (fun x ↦ (f x - g i x) ^ 2) (Measure.pi μ) := (hL.sub (hg i)).integrable_sq
  have hfg_prod : Integrable (fun p : (∀ j, α j) × α i ↦
      (f (Function.update p.1 i p.2) - g i (Function.update p.1 i p.2)) ^ 2)
      ((Measure.pi μ).prod (μ i)) :=
    ((hL.sub (hg i)).comp_measurePreserving (measurePreserving_update_prod μ i)).integrable_sq
  have hae : ∀ᵐ x ∂Measure.pi μ, Var[fun y ↦ f (Function.update x i y); μ i] ≤
      ∫ y, (f (Function.update x i y) - g i (Function.update x i y)) ^ 2 ∂μ i := by
    filter_upwards [MeasureTheory.MemLp.ae_memLp_prod_right
      (hL.comp_measurePreserving (measurePreserving_update_prod μ i))] with x hx
    have hx' : MemLp (fun y ↦ f (Function.update x i y)) 2 (μ i) := hx
    calc Var[fun y ↦ f (Function.update x i y); μ i]
        = Var[fun y ↦ f (Function.update x i y) - g i x; μ i] :=
          (variance_sub_const hx'.aestronglyMeasurable (g i x)).symm
      _ ≤ ∫ y, (f (Function.update x i y) - g i x) ^ 2 ∂μ i :=
          variance_le_expectation_sq (hx'.aestronglyMeasurable.sub aestronglyMeasurable_const)
      _ = ∫ y, (f (Function.update x i y) - g i (Function.update x i y)) ^ 2 ∂μ i := by
          simp_rw [hupd i x]
  refine (integral_mono_ae (integrable_variance_update μ hL i)
    hfg_prod.integral_prod_left hae).trans_eq ?_
  exact (integral_prod _ hfg_prod).symm.trans (integral_comp_measurePreserving
    (measurePreserving_update_prod μ i) (g := fun x ↦ (f x - g i x) ^ 2) hfg.1)

end EfronSteinReal

/-! ### Permutation symmetry and Efron–Stein conservative jackknife variance bounds -/

section SymmetricJackknife

/-- Permutation symmetry of `T : (Fin n → α) → β` under `σ : Equiv.Perm (Fin n)`. -/
def IsSymmetricStatistic {n : ℕ} {α β : Type*} (T : (Fin n → α) → β) : Prop :=
  ∀ (w : Fin n → α) (σ : Equiv.Perm (Fin n)), T (w ∘ σ) = T w

/-- Definitional equality for `IsSymmetricStatistic`. -/
theorem isSymmetricStatistic_def {n : ℕ} {α β : Type*} (T : (Fin n → α) → β) :
    IsSymmetricStatistic T = ∀ (w : Fin n → α) (σ : Equiv.Perm (Fin n)), T (w ∘ σ) = T w := rfl

/-- Characterization of `IsSymmetricStatistic T` by invariance under all permutations of `Fin n`.
-/
@[simp, grind =] theorem isSymmetricStatistic_iff {n : ℕ} {α β : Type*} {T : (Fin n → α) → β} :
    IsSymmetricStatistic T ↔ ∀ (w : Fin n → α) (σ : Equiv.Perm (Fin n)), T (w ∘ σ) = T w := Iff.rfl

/-- Coordinate sums `w ↦ ∑ i, f (w i)` are permutation-symmetric statistics. -/
theorem isSymmetricStatistic_sum {n : ℕ} {α E : Type*} [AddCommMonoid E] (f : α → E) :
    IsSymmetricStatistic (fun w : Fin n → α ↦ ∑ i, f (w i)) :=
  fun w σ ↦ Equiv.sum_comp σ fun i ↦ f (w i)

private lemma IsSymmetricStatistic.jackknifeReplicate_comp_perm {n : ℕ} {α E : Type*}
    {T : (Fin n → α) → E} (hT : IsSymmetricStatistic T) (x : Fin (n + 1) → α)
    (π : Equiv.Perm (Fin (n + 1))) (p : Fin (n + 1)) :
    jackknifeReplicate T (x ∘ π) p = jackknifeReplicate T x (π p) := by
  have hex : ∀ r : Fin n, ∃ s : Fin n, π (p.succAbove r) = (π p).succAbove s := fun r ↦
    (Fin.eq_self_or_eq_succAbove (π p) (π (p.succAbove r))).resolve_left
      (π.injective.ne (Fin.succAbove_ne p r))
  let g : Fin n → Fin n := fun r ↦ Classical.choose (hex r)
  have hg_spec : ∀ r : Fin n, π (p.succAbove r) = (π p).succAbove (g r) :=
    fun r ↦ Classical.choose_spec (hex r)
  have hg_inj : Function.Injective g := fun r₁ r₂ h ↦
    Fin.succAbove_right_injective (π.injective (by rw [hg_spec r₁, h, ← hg_spec r₂]))
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  have hrem : p.removeNth (x ∘ π) = ((π p).removeNth x) ∘ σ := by
    ext r; change x (π (p.succAbove r)) = x ((π p).succAbove (g r)); rw [hg_spec r]
  rw [jackknifeReplicate_apply, jackknifeReplicate_apply, hrem, hT _ σ]

/-- Pairwise product statistic `w ↦ w 0 * w 1` on `Fin 2 → ℝ` with strict jackknife upward bias. -/
def rademacherPairProd (w : Fin 2 → ℝ) : ℝ := w 0 * w 1

/-- Definitional equality for `rademacherPairProd`. -/
theorem rademacherPairProd_def : rademacherPairProd = fun w : Fin 2 → ℝ ↦ w 0 * w 1 := rfl

/-- Pointwise evaluation of `rademacherPairProd` at `w : Fin 2 → ℝ`. -/
@[simp, grind =] theorem rademacherPairProd_apply (w : Fin 2 → ℝ) :
    rademacherPairProd w = w 0 * w 1 := rfl

/-- The two-sample product statistic `rademacherPairProd` is permutation-symmetric. -/
theorem isSymmetricStatistic_rademacherPairProd : IsSymmetricStatistic rademacherPairProd := by
  intro w σ
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h1 | h1 <;>
    simp_all [rademacherPairProd, mul_comm]

/-- First-coordinate projection on `Fin (n + 2) → α` is not symmetric on nontrivial `α`. -/
theorem not_isSymmetricStatistic_eval_zero {n : ℕ} {α : Type*} [Nontrivial α] :
    ¬ IsSymmetricStatistic (fun w : Fin (n + 2) → α ↦ w 0) := by
  intro hsymm
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have heq := hsymm (Function.update (fun _ ↦ a) 0 b) (Equiv.swap 0 1)
  simp only [Function.comp_apply, Equiv.swap_apply_left,
    Function.update_of_ne (by simp : (1 : Fin (n + 2)) ≠ 0), Function.update_self] at heq
  exact hab heq

/-- Non-vacuity and non-tautology witness for `IsSymmetricStatistic` on `(Fin 2 → ℝ) → ℝ`. -/
theorem exists_isSymmetricStatistic_and_not :
    (∃ T : (Fin 2 → ℝ) → ℝ, IsSymmetricStatistic T) ∧
      (∃ T : (Fin 2 → ℝ) → ℝ, ¬ IsSymmetricStatistic T) :=
  ⟨⟨rademacherPairProd, isSymmetricStatistic_rademacherPairProd⟩,
    ⟨fun w ↦ w 0, not_isSymmetricStatistic_eval_zero (n := 0)⟩⟩

section IIDBounds
variable {n : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

private theorem measurable_removeNth (i : Fin (n + 1)) :
    Measurable (fun x : Fin (n + 1) → α ↦ i.removeNth x) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i.succAbove j)

private theorem measurePreserving_removeNth_pi (i : Fin (n + 1)) :
    MeasurePreserving (fun x : Fin (n + 1) → α ↦ i.removeNth x)
      (Measure.pi fun _ : Fin (n + 1) ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) :=
  measurePreserving_snd.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) i)

private theorem measurable_jackknifeMean_of_measurable {T : (Fin n → α) → ℝ} (hT : Measurable T) :
    Measurable (jackknifeMean T : (Fin (n + 1) → α) → ℝ) :=
  (Finset.measurable_sum univ fun i _ ↦ hT.comp (measurable_removeNth (α := α) i)).const_mul _

private theorem memLp_jackknifeReplicate {T : (Fin n → α) → ℝ}
    (hT_Lp : MemLp T 2 (Measure.pi fun _ : Fin n ↦ μ)) (i : Fin (n + 1)) :
    MemLp (fun x ↦ jackknifeReplicate T x i) 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
  hT_Lp.comp_measurePreserving (measurePreserving_removeNth_pi i)

private theorem memLp_jackknifeMean {T : (Fin n → α) → ℝ}
    (hT_Lp : MemLp T 2 (Measure.pi fun _ : Fin n ↦ μ)) :
    MemLp (jackknifeMean T) 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
  have heq : (fun x : Fin (n + 1) → α ↦ ∑ i : Fin (n + 1), jackknifeReplicate T x i) =
      ∑ i : Fin (n + 1), fun x : Fin (n + 1) → α ↦ jackknifeReplicate T x i := by
    ext x; simp only [Finset.sum_apply]
  exact (heq ▸ memLp_finsetSum' univ fun i _ ↦
    memLp_jackknifeReplicate hT_Lp i).const_smul (((n + 1 : ℕ) : ℝ)⁻¹)

private theorem integral_variance_update_congr_symm {T : (Fin n → α) → ℝ}
    (hT_symm : IsSymmetricStatistic T) (k₁ k₂ : Fin n) :
    ∫ w, Var[fun y ↦ T (Function.update w k₁ y); μ] ∂Measure.pi (fun _ : Fin n ↦ μ) =
      ∫ w, Var[fun y ↦ T (Function.update w k₂ y); μ] ∂Measure.pi (fun _ : Fin n ↦ μ) := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap k₁ k₂
  let Φ := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ α) σ
  have mp := measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ
  have hupd_eq : ∀ (w : Fin n → α) (y : α),
      T (Function.update w k₁ y) = T (Function.update (Φ w) k₂ y) := fun w y ↦ by
    have hΦ : Φ w = w ∘ σ := by ext r; simp [Φ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, σ]
    rw [← hT_symm (Function.update w k₁ y) σ, hΦ]; congr 1; ext r
    rcases eq_or_ne r k₂ with rfl | hr
    · simp [σ]
    · have hσr : σ r ≠ k₁ := fun hc ↦ hr (by simpa [σ] using congrArg σ hc)
      simp [Function.update_of_ne hr, Function.update_of_ne hσr]
  simp_rw [hupd_eq]
  exact mp.integral_comp Φ.measurableEmbedding fun z ↦ Var[fun y ↦ T (Function.update z k₂ y); μ]

/-- **Jackknife–Efron–Stein identity**: expected sum of squared centered jackknife replicates on
`μ^⊗(n+1)` equals the Efron–Stein coordinate-variance sum on `μ^⊗n` for symmetric `T ∈ L²`. -/
theorem integral_sum_sq_jackknifeReplicate_sub_eq {T : (Fin n → α) → ℝ}
    (hT_symm : IsSymmetricStatistic T) (hT_Lp : MemLp T 2 (Measure.pi fun _ : Fin n ↦ μ)) :
    ∫ x, (∑ i : Fin (n + 1), (jackknifeReplicate T x i - jackknifeMean T x) ^ 2)
        ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) =
      ∑ k : Fin n,
        ∫ w, Var[fun y ↦ T (Function.update w k y); μ] ∂Measure.pi (fun _ : Fin n ↦ μ) := by
  rcases n with _ | m
  · simp_rw [show ∀ x : Fin 1 → α,
      (∑ i : Fin 1, (jackknifeReplicate T x i - jackknifeMean T x) ^ 2) = 0 from fun x ↦ by
      rw [Fin.sum_univ_one, jackknifeMean_def, Fin.sum_univ_one]; norm_num]; simp
  · set μn := Measure.pi (fun _ : Fin (m + 1) ↦ μ)
    set μn1 := Measure.pi (fun _ : Fin (m + 2) ↦ μ)
    set v : ℝ := ∫ w, Var[fun y ↦ T (Function.update w 0 y); μ] ∂μn
    have hrhs : (∑ k : Fin (m + 1), ∫ w, Var[fun y ↦ T (Function.update w k y); μ] ∂μn) =
        ((m + 1 : ℕ) : ℝ) * v := by
      rw [sum_congr rfl fun k _ ↦ integral_variance_update_congr_symm (μ := μ) hT_symm k 0,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h01 : ∫ x, (jackknifeReplicate T x 0 - jackknifeReplicate T x 1) ^ 2 ∂μn1 = 2 * v := by
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ α) 0).symm
      have mpe : MeasurePreserving e (μ.prod μn) μn1 :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ μ) 0).symm _
      have he1 : ∀ p : α × (Fin (m + 1) → α),
          (1 : Fin (m + 2)).removeNth (e p) = Function.update p.2 0 p.1 := by
        rintro ⟨y, w⟩; ext r; cases r using Fin.cases with
        | zero => simp [e, Fin.removeNth_apply]
        | succ s =>
          have hidx : (1 : Fin (m + 2)).succAbove s.succ = (0 : Fin (m + 2)).succAbove s.succ := by
            rw [Fin.succAbove_of_le_castSucc 1 s.succ (by simp [Fin.le_iff_val_le_val]),
              Fin.succAbove_of_le_castSucc 0 s.succ (Fin.zero_le _)]
          simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
            Fin.removeNth_apply, hidx, Fin.insertNth_apply_succAbove,
            Function.update_of_ne (Fin.succ_ne_zero s)]
      have hswap_int : Integrable (fun p : α × (Fin (m + 1) → α) ↦
          (T p.2 - T (Function.update p.2 0 p.1)) ^ 2) (μ.prod μn) :=
        ((hT_Lp.comp_snd μ).sub (hT_Lp.comp_measurePreserving
          ((measurePreserving_update_prod (fun _ : Fin (m + 1) ↦ μ) 0).comp
            Measure.measurePreserving_swap))).integrable_sq
      rw [← mpe.integral_comp e.measurableEmbedding
        (fun x ↦ (jackknifeReplicate T x 0 - jackknifeReplicate T x 1) ^ 2)]
      simp_rw [jackknifeReplicate_apply, show ∀ p, (0 : Fin (m + 2)).removeNth (e p) = p.2
        from fun _ ↦ by simp [e], he1]
      rw [integral_prod_symm _ hswap_int]
      linarith [integral_variance_update_eq_half_integral_sq_sub (fun _ : Fin (m + 1) ↦ μ) hT_Lp 0]
    have hpair_eq : ∀ {i j : Fin (m + 2)}, i ≠ j →
        ∫ x, (jackknifeReplicate T x i - jackknifeReplicate T x j) ^ 2 ∂μn1 = 2 * v := by
      intro i j hij
      let τ₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 i
      have h0_ne : (0 : Fin (m + 2)) ≠ τ₁ j := fun hc ↦
        hij.symm (by simpa [τ₁] using congrArg τ₁ hc.symm)
      let π : Equiv.Perm (Fin (m + 2)) := (Equiv.swap 1 (τ₁ j)).trans τ₁
      have hπ0 : π 0 = i := by
        change τ₁ (Equiv.swap 1 (τ₁ j) 0) = i
        rw [Equiv.swap_apply_of_ne_of_ne (by simp : (0 : Fin (m + 2)) ≠ 1) h0_ne,
          Equiv.swap_apply_left]
      let Ψ := MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 2) ↦ α) π.symm
      rw [← h01, ← (measurePreserving_piCongrLeft (fun _ : Fin (m + 2) ↦ μ) π.symm).integral_comp
        Ψ.measurableEmbedding (fun z ↦ (jackknifeReplicate T z 0 - jackknifeReplicate T z 1) ^ 2)]
      congr 1 with x
      have hΨ : Ψ x = x ∘ π := by ext r; simp [Ψ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      rw [hΨ, hT_symm.jackknifeReplicate_comp_perm x π 0,
        hT_symm.jackknifeReplicate_comp_perm x π 1, hπ0, show π 1 = j by simp [π, τ₁]]
    have hpair_int : ∀ i j : Fin (m + 2),
        Integrable (fun x ↦ (jackknifeReplicate T x i - jackknifeReplicate T x j) ^ 2) μn1 :=
      fun i j ↦ ((memLp_jackknifeReplicate hT_Lp i).sub
        (memLp_jackknifeReplicate hT_Lp j)).integrable_sq
    simp_rw [sum_sq_jackknifeReplicate_sub_jackknifeMean]
    rw [integral_const_mul, integral_finsetSum univ fun i _ ↦
      integrable_finsetSum univ fun j _ ↦ hpair_int i j]
    have hrow : ∀ i : Fin (m + 2), ∫ x, (∑ j : Fin (m + 2),
        (jackknifeReplicate T x i - jackknifeReplicate T x j) ^ 2) ∂μn1 =
        ((m + 1 : ℕ) : ℝ) * (2 * v) := fun i ↦ by
      rw [integral_finsetSum univ fun j _ ↦ hpair_int i j, ← sum_erase_add univ _ (mem_univ i),
        show ∫ x, (jackknifeReplicate T x i - jackknifeReplicate T x i) ^ 2 ∂μn1 = 0 by simp,
        add_zero, sum_congr rfl fun j hj ↦ hpair_eq (ne_of_mem_erase hj).symm, sum_const,
        card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.succ_sub_one, nsmul_eq_mul]
    simp_rw [hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hrhs]
    have : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp

/-- **Efron–Stein sample-size-`n` jackknife variance bound** (`0 < n`, symmetric `T ∈ L²(μ^⊗n)`). -/
theorem variance_le_succ_div_mul_integral_jackknifeVariance {T : (Fin n → α) → ℝ} (hn : 0 < n)
    (hT_meas : Measurable T) (hT_symm : IsSymmetricStatistic T)
    (hT_Lp : MemLp T 2 (Measure.pi fun _ : Fin n ↦ μ)) :
    Var[T; Measure.pi (fun _ : Fin n ↦ μ)] ≤
      (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
        ∫ x, jackknifeVariance T x ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  refine (TauCeti.Probability.variance_pi_le_sum_integral_variance
    (fun _ : Fin n ↦ μ) hT_meas hT_Lp).trans_eq ?_
  rw [← integral_sum_sq_jackknifeReplicate_sub_eq hT_symm hT_Lp]
  simp_rw [jackknifeVariance_def]; rw [integral_const_mul]; field_simp

/-- **Efron–Stein sample-size-`(n + 1)` jackknife replicate-mean variance bound** for symmetric
`T ∈ L²(μ^⊗n)`. -/
theorem variance_jackknifeMean_le_integral_jackknifeVariance {T : (Fin n → α) → ℝ}
    (hT_meas : Measurable T) (hT_symm : IsSymmetricStatistic T)
    (hT_Lp : MemLp T 2 (Measure.pi fun _ : Fin n ↦ μ)) :
    Var[jackknifeMean T; Measure.pi (fun _ : Fin (n + 1) ↦ μ)] ≤
      ∫ x, jackknifeVariance T x ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) := by
  set μn := Measure.pi (fun _ : Fin n ↦ μ)
  set μn1 := Measure.pi (fun _ : Fin (n + 1) ↦ μ)
  have hM_Lp : MemLp (jackknifeMean T) 2 μn1 := memLp_jackknifeMean hT_Lp
  have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hpt : ∀ (i : Fin (n + 1)) (x : Fin (n + 1) → α) (y : α),
      (jackknifeMean T x - jackknifeMean T (Function.update x i y)) ^ 2 ≤
        ((n : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) * ∑ j : Fin (n + 1),
          (jackknifeReplicate T x j - jackknifeReplicate T (Function.update x i y) j) ^ 2 := by
    intro i x y
    have hdiff : jackknifeMean T x - jackknifeMean T (Function.update x i y) =
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ univ.erase i,
          (jackknifeReplicate T x j - jackknifeReplicate T (Function.update x i y) j) := by
      rw [jackknifeMean_def, jackknifeMean_def, smul_eq_mul, smul_eq_mul, ← mul_sub,
        ← sum_sub_distrib, ← sum_erase_add univ _ (mem_univ i)]
      simp only [jackknifeReplicate_apply, Fin.removeNth_update, sub_self, add_zero]
    have hcs : (∑ j ∈ univ.erase i,
        (jackknifeReplicate T x j - jackknifeReplicate T (Function.update x i y) j)) ^ 2 ≤
        (n : ℝ) * ∑ j : Fin (n + 1),
          (jackknifeReplicate T x j - jackknifeReplicate T (Function.update x i y) j) ^ 2 := by
      refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.add_sub_cancel,
        ← sum_erase_add univ _ (mem_univ i)]
      simp only [jackknifeReplicate_apply, Fin.removeNth_update, sub_self, sq, mul_zero, add_zero]
    rw [hdiff, mul_pow]
    exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq (by ring)
  have hterm_int : ∀ i j : Fin (n + 1), Integrable (fun p : (Fin (n + 1) → α) × α ↦
      (jackknifeReplicate T p.1 j - jackknifeReplicate T (Function.update p.1 i p.2) j) ^ 2)
      (μn1.prod μ) := fun i j ↦
    integrable_sq_sub_update_prod (fun _ : Fin (n + 1) ↦ μ) (memLp_jackknifeReplicate hT_Lp j) i
  have hbound_i : ∀ i : Fin (n + 1),
      ∫ x, Var[fun y ↦ jackknifeMean T (Function.update x i y); μ] ∂μn1 ≤
        (1 / 2 : ℝ) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) * ∑ j : Fin (n + 1), ∫ x, ∫ y,
          (jackknifeReplicate T x j - jackknifeReplicate T (Function.update x i y) j) ^ 2
            ∂μ ∂μn1 := fun i ↦ by
    have hM_prod := integrable_sq_sub_update_prod (fun _ : Fin (n + 1) ↦ μ) hM_Lp i
    have hle := integral_mono hM_prod
      ((integrable_finsetSum univ fun j _ ↦ hterm_int i j).const_mul _) fun p ↦ hpt i p.1 p.2
    rw [integral_variance_update_eq_half_integral_sq_sub (fun _ : Fin (n + 1) ↦ μ) hM_Lp i,
      ← integral_prod _ hM_prod]
    rw [integral_const_mul, integral_finsetSum univ fun j _ ↦ hterm_int i j] at hle
    simp_rw [integral_prod _ (hterm_int i _)] at hle; linarith
  have hinner_j : ∀ j : Fin (n + 1), ∑ i : Fin (n + 1), ∫ x, ∫ y,
        (jackknifeReplicate T x j - jackknifeReplicate T (Function.update x i y) j) ^ 2 ∂μ ∂μn1 =
      2 * ∑ r : Fin n, ∫ w, Var[fun y ↦ T (Function.update w r y); μ] ∂μn := fun j ↦ by
    rw [Fin.sum_univ_succAbove _ j, show ∫ x, ∫ y,
      (jackknifeReplicate T x j - jackknifeReplicate T (Function.update x j y) j) ^ 2 ∂μ ∂μn1 = 0
      by simp, zero_add, mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    simp_rw [jackknifeReplicate_apply, Fin.removeNth_update_succAbove]
    have mp_prod : MeasurePreserving (Prod.map (fun x : Fin (n + 1) → α ↦ j.removeNth x) id)
        (μn1.prod μ) (μn.prod μ) :=
      (measurePreserving_removeNth_pi (μ := μ) j).prod (MeasurePreserving.id μ)
    have hT_prod := integrable_sq_sub_update_prod (fun _ : Fin n ↦ μ) hT_Lp r
    have hcomp_prod : Integrable (fun p : (Fin (n + 1) → α) × α ↦
        (T (j.removeNth p.1) - T (Function.update (j.removeNth p.1) r p.2)) ^ 2) (μn1.prod μ) :=
      (((hT_Lp.comp_fst μ).sub (hT_Lp.comp_measurePreserving
        (measurePreserving_update_prod (fun _ : Fin n ↦ μ) r))).comp_measurePreserving
        mp_prod).integrable_sq
    have hmap_eq : ∫ z, (T (j.removeNth z.1) - T (Function.update (j.removeNth z.1) r z.2)) ^ 2
        ∂(μn1.prod μ) = ∫ q, (T q.1 - T (Function.update q.1 r q.2)) ^ 2 ∂(μn.prod μ) :=
      integral_comp_measurePreserving mp_prod
        (g := fun q : (Fin n → α) × α ↦ (T q.1 - T (Function.update q.1 r q.2)) ^ 2) hT_prod.1
    rw [← integral_prod _ hcomp_prod, hmap_eq, integral_prod _ hT_prod]
    linarith [integral_variance_update_eq_half_integral_sq_sub (fun _ : Fin n ↦ μ) hT_Lp r]
  refine ((TauCeti.Probability.variance_pi_le_sum_integral_variance (fun _ : Fin (n + 1) ↦ μ)
    (measurable_jackknifeMean_of_measurable hT_meas) hM_Lp).trans
    (sum_le_sum fun i _ ↦ hbound_i i)).trans_eq ?_
  simp_rw [jackknifeVariance_def]
  rw [integral_const_mul, integral_sum_sq_jackknifeReplicate_sub_eq hT_symm hT_Lp, ← mul_sum,
    sum_comm]
  simp_rw [hinner_j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp [μn]; field_simp

end IIDBounds

/-! ### Strict upward-bias witness under the Rademacher law -/

section RademacherWitness
open TauCeti.Probability

private lemma measurable_rademacherPairProd : Measurable rademacherPairProd :=
  (measurable_pi_apply 0).mul (measurable_pi_apply 1)

private lemma memLp_prod_rademacherMeasure :
    MemLp (fun p : ℝ × ℝ ↦ p.1 * p.2) 2 (rademacherMeasure.prod rademacherMeasure) := by
  have heq : (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ 2) = fun p ↦ p.1 ^ 2 * p.2 ^ 2 := by ext p; ring
  exact (memLp_two_iff_integrable_sq (by fun_prop)).mpr (heq ▸
    (integrable_rademacherMeasure fun u : ℝ ↦ u ^ 2).mul_prod
      (integrable_rademacherMeasure fun u : ℝ ↦ u ^ 2))

private lemma memLp_rademacherPairProd :
    MemLp rademacherPairProd 2 (Measure.pi fun _ : Fin 2 ↦ rademacherMeasure) :=
  memLp_prod_rademacherMeasure.comp_measurePreserving
    (measurePreserving_piFinTwo fun _ : Fin 2 ↦ rademacherMeasure)

/-- `rademacherPairProd` has variance `1` under `Measure.pi (fun _ : Fin 2 ↦ rademacherMeasure)`. -/
theorem variance_rademacherPairProd :
    Var[rademacherPairProd; Measure.pi fun _ : Fin 2 ↦ rademacherMeasure] = 1 := by
  let mp := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ rademacherMeasure)
  rw [show rademacherPairProd =
      fun w ↦ (fun p : ℝ × ℝ ↦ p.1 * p.2) (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ) w) from rfl,
    mp.variance_fun_comp memLp_prod_rademacherMeasure.aemeasurable,
    variance_eq_sub memLp_prod_rademacherMeasure]
  have hm1 : ∫ p : ℝ × ℝ, p.1 * p.2 ∂(rademacherMeasure.prod rademacherMeasure) = 0 := by
    rw [integral_prod_mul (f := fun u ↦ u) (g := fun u ↦ u), integral_id_rademacherMeasure,
      zero_mul]
  have hm2 : ∫ p : ℝ × ℝ, (p.1 * p.2) ^ 2 ∂(rademacherMeasure.prod rademacherMeasure) = 1 := by
    rw [show (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ 2) = fun p ↦ p.1 ^ 2 * p.2 ^ 2 from
      funext fun _ ↦ by ring, integral_prod_mul (f := fun u : ℝ ↦ u ^ 2) (g := fun u : ℝ ↦ u ^ 2),
      integral_pow_rademacherMeasure 2]; norm_num
  simp only [Pi.pow_apply, hm2, hm1]; norm_num

private def exp3 (a b c : ℕ) : Fin 3 → ℕ := ![a, b, c]

private lemma integrable_exp3_rademacher (a b c : ℕ) :
    Integrable (fun x : Fin 3 → ℝ ↦ x 0 ^ a * x 1 ^ b * x 2 ^ c)
      (Measure.pi fun _ : Fin 3 ↦ rademacherMeasure) := by
  have heq : (fun x : Fin 3 → ℝ ↦ x 0 ^ a * x 1 ^ b * x 2 ^ c) =
      fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3, x i ^ exp3 a b c i := by ext x; rw [Fin.prod_univ_three]; rfl
  exact heq ▸ Integrable.fintype_prod_dep (f := fun i u ↦ u ^ exp3 a b c i)
    fun i ↦ integrable_pow_rademacherMeasure (exp3 a b c i)

private lemma integral_exp3_rademacher (a b c : ℕ) :
    ∫ x : Fin 3 → ℝ, x 0 ^ a * x 1 ^ b * x 2 ^ c
        ∂Measure.pi (fun _ : Fin 3 ↦ rademacherMeasure) =
      (if Even a then 1 else 0) * (if Even b then 1 else 0) * (if Even c then 1 else 0) := by
  have heq : (fun x : Fin 3 → ℝ ↦ x 0 ^ a * x 1 ^ b * x 2 ^ c) =
      fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3, x i ^ exp3 a b c i := by ext x; rw [Fin.prod_univ_three]; rfl
  rw [heq, integral_fintype_prod_eq_prod (fun i (u : ℝ) ↦ u ^ exp3 a b c i), Fin.prod_univ_three]
  simp only [exp3, Matrix.cons_val_zero, Matrix.cons_val_one, integral_pow_rademacherMeasure]; rfl

/-- `jackknifeMean rademacherPairProd` has variance `1 / 3` under three i.i.d. Rademacher draws. -/
theorem variance_jackknifeMean_rademacherPairProd :
    Var[jackknifeMean rademacherPairProd; Measure.pi fun _ : Fin 3 ↦ rademacherMeasure] =
      1 / 3 := by
  set μ₃ := Measure.pi (fun _ : Fin 3 ↦ rademacherMeasure)
  let term₁ : Fin 3 → (Fin 3 → ℝ) → ℝ
    | 0 => fun x ↦ x 0 ^ 0 * x 1 ^ 1 * x 2 ^ 1 | 1 => fun x ↦ x 0 ^ 1 * x 1 ^ 0 * x 2 ^ 1
    | 2 => fun x ↦ x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0
  have hform : ∀ x : Fin 3 → ℝ,
      jackknifeMean rademacherPairProd x = (1 / 3 : ℝ) * ∑ k : Fin 3, term₁ k x := fun x ↦ by
    rw [jackknifeMean_def, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [jackknifeReplicate_apply, rademacherPairProd_apply, Fin.removeNth_apply,
      Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (1 : Fin 3).succAbove 0 = 0 from rfl, show (1 : Fin 3).succAbove 1 = 2 from rfl,
      show (2 : Fin 3).succAbove 0 = 0 from rfl, show (2 : Fin 3).succAbove 1 = 1 from rfl,
      smul_eq_mul, term₁]; ring
  have hmean0 : ∫ x, jackknifeMean rademacherPairProd x ∂μ₃ = 0 := by
    simp_rw [hform]; rw [integral_const_mul, integral_finsetSum univ fun k _ ↦ by
      fin_cases k <;> exact integrable_exp3_rademacher _ _ _]
    simp [show ∀ k, ∫ x, term₁ k x ∂μ₃ = 0 from fun k ↦ by
      fin_cases k <;> (dsimp only [term₁]; rw [integral_exp3_rademacher]; norm_num)]
  rw [variance_of_integral_eq_zero
    (measurable_jackknifeMean_of_measurable measurable_rademacherPairProd).aemeasurable hmean0]
  let term₂ : Fin 6 → (Fin 3 → ℝ) → ℝ
    | 0 => fun x ↦ x 0 ^ 0 * x 1 ^ 2 * x 2 ^ 2 | 1 => fun x ↦ x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 2
    | 2 => fun x ↦ x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 0 | 3 => fun x ↦ 2 * (x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 2)
    | 4 => fun x ↦ 2 * (x 0 ^ 1 * x 1 ^ 2 * x 2 ^ 1)
    | 5 => fun x ↦ 2 * (x 0 ^ 2 * x 1 ^ 1 * x 2 ^ 1)
  have hsq : ∀ x : Fin 3 → ℝ,
      (jackknifeMean rademacherPairProd x) ^ 2 = (1 / 9 : ℝ) * ∑ k : Fin 6, term₂ k x := fun x ↦ by
    rw [hform x, Fin.sum_univ_three, show ∑ k : Fin 6, term₂ k x =
      term₂ 0 x + term₂ 1 x + term₂ 2 x + term₂ 3 x + term₂ 4 x + term₂ 5 x by
      simp [Fin.sum_univ_succ]; ring]
    dsimp only [term₁, term₂]; ring
  have ht2_int : ∀ k : Fin 6, Integrable (term₂ k) μ₃ := fun k ↦ by
    fin_cases k <;> first
      | exact integrable_exp3_rademacher _ _ _
      | exact (integrable_exp3_rademacher _ _ _).const_mul 2
  have ht2_val : ∀ k : Fin 6, ∫ x, term₂ k x ∂μ₃ = if (k : ℕ) < 3 then 1 else 0 := fun k ↦ by
    fin_cases k <;> (dsimp only [term₂]; try rw [integral_const_mul]) <;>
      (rw [integral_exp3_rademacher]; norm_num)
  simp_rw [hsq]; rw [integral_const_mul, integral_finsetSum univ fun k _ ↦ ht2_int k]
  simp_rw [ht2_val, Fin.sum_univ_succ]; norm_num

/-- Expected jackknife variance of `rademacherPairProd` under Rademacher draws is `4 / 3`. -/
theorem integral_jackknifeVariance_rademacherPairProd :
    ∫ x, jackknifeVariance rademacherPairProd x
        ∂Measure.pi (fun _ : Fin 3 ↦ rademacherMeasure) = 4 / 3 := by
  simp_rw [jackknifeVariance_def]
  rw [integral_const_mul, integral_sum_sq_jackknifeReplicate_sub_eq
    isSymmetricStatistic_rademacherPairProd memLp_rademacherPairProd, Fin.sum_univ_two]
  have hcoord : ∀ j : Fin 2,
      ∫ w : Fin 2 → ℝ, w j ^ 2 ∂Measure.pi (fun _ : Fin 2 ↦ rademacherMeasure) = 1 := fun j ↦ by
    have mp := measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) j
    rw [integral_comp_measurePreserving mp (g := fun u : ℝ ↦ u ^ 2) (by fun_prop),
      integral_pow_rademacherMeasure 2]; norm_num
  have hk0 : ∀ w : Fin 2 → ℝ,
      Var[fun y ↦ rademacherPairProd (Function.update w 0 y); rademacherMeasure] = w 1 ^ 2 :=
    fun w ↦ by
      rw [show (fun y ↦ rademacherPairProd (Function.update w 0 y)) = fun y ↦ w 1 * id y
        from funext fun _ ↦ by simp [mul_comm], variance_const_mul, variance_id_rademacherMeasure,
        mul_one]
  have hk1 : ∀ w : Fin 2 → ℝ,
      Var[fun y ↦ rademacherPairProd (Function.update w 1 y); rademacherMeasure] = w 0 ^ 2 :=
    fun w ↦ by
      rw [show (fun y ↦ rademacherPairProd (Function.update w 1 y)) = fun y ↦ w 0 * id y
        from funext fun _ ↦ by simp, variance_const_mul, variance_id_rademacherMeasure, mul_one]
  simp_rw [hk0, hk1, hcoord]; norm_num

/-- Strict conservative upward-bias witness for both Efron–Stein jackknife variance bounds under
`TauCeti.Probability.rademacherMeasure`: `1 / 3 < 4 / 3` and `1 < (3 / 2) * (4 / 3) = 2`. -/
theorem variance_jackknifeMean_lt_integral_jackknifeVariance_rademacherPairProd :
    Measurable rademacherPairProd ∧ IsSymmetricStatistic rademacherPairProd ∧
      MemLp rademacherPairProd 2 (Measure.pi fun _ : Fin 2 ↦ rademacherMeasure) ∧
      Var[jackknifeMean rademacherPairProd; Measure.pi fun _ : Fin 3 ↦ rademacherMeasure] <
        ∫ x, jackknifeVariance rademacherPairProd x ∂Measure.pi (fun _ ↦ rademacherMeasure) ∧
      Var[rademacherPairProd; Measure.pi fun _ : Fin 2 ↦ rademacherMeasure] <
        (((2 + 1 : ℕ) : ℝ) / (2 : ℝ)) *
          ∫ x, jackknifeVariance rademacherPairProd x ∂Measure.pi (fun _ ↦ rademacherMeasure) := by
  refine ⟨measurable_rademacherPairProd, isSymmetricStatistic_rademacherPairProd,
    memLp_rademacherPairProd, ?_, ?_⟩
  · rw [variance_jackknifeMean_rademacherPairProd,
      integral_jackknifeVariance_rademacherPairProd]; norm_num
  · rw [variance_rademacherPairProd, integral_jackknifeVariance_rademacherPairProd]; norm_num

end RademacherWitness
end SymmetricJackknife
end ProbabilityTheory
