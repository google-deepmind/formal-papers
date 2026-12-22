module

public import PaperLib.NumericalAnalysis.Approximation.MultipointPade.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Finite-Point Thiele Reductions for Multi-Point Padé Approximation

Algebraic and formal-series theory of finite-point Thiele linear fractional transformations over an
arbitrary field `F`:

* `RatFunc.thieleStep`, `RatFunc.thieleStepInv`, `RatFunc.thieleStepInv_thieleStep`,
  `RatFunc.thieleStep_thieleStepInv`: forward and inverse Thiele fractional transformations.
* `RatFunc.isCoprime_thieleStep_num_denom`, `RatFunc.not_hasPoleAt_thieleStep_iff`,
  `RatFunc.not_hasPoleAt_thieleStep_self`, `RatFunc.evalAt_thieleStep_self`,
  `RatFunc.not_hasPoleAt_and_evalAt_thieleStep_of_hasPoleAt`,
  `RatFunc.not_hasPoleAt_thieleStep_of_ne_iff`, `RatFunc.not_hasPoleAt_thieleStep_iff_of_ne`,
  `RatFunc.evalAt_thieleStep_of_ne`, `RatFunc.thieleStep_interp_iff`: reduced coprimality, pole
  characterization and earlier-node pole avoidance, and single-point interpolation reduction.
* `RatFunc.inftySeries_thieleStep_mul_eq`, `RatFunc.thieleCase1Coeff`,
  `RatFunc.coeff_inftySeries_thieleStep_case1_iff`, `RatFunc.hasExactDegree_thieleStep_of_case1`,
  `RatFunc.thieleCase2Coeff`, `RatFunc.coeff_inftySeries_thieleStep_case2_iff`,
  `RatFunc.hasExactDegree_thieleStep_of_case2`: asymptotic power-series recurrence at `∞` and
  exact degree propagation `[d / d] ↦ [d / (d + 1)]` and `[(d - 1) / d] ↦ [d / d]`.

All results are proved over arbitrary fields under standard Lean axioms.

## References

* Alexey Kuznetsov, Armin Mohammadioroojeh, *Approximating functions on ${\mathbb R}^+$ by
  exponential sums*, arXiv:2508.19095 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial PowerSeries

namespace RatFunc

/-! ### 1. Finite-point Thiele step, pole behavior, and interpolation reduction -/

section ThieleStep

variable {F : Type*} [Field F]

/-- Forward finite-point Thiele fractional step `C a₁ / (1 + (X - C z₁) * R₁)`. -/
noncomputable def thieleStep (z₁ a₁ : F) (R₁ : RatFunc F) : RatFunc F :=
  C a₁ / (1 + (X - C z₁) * R₁)

theorem thieleStep_def (z₁ a₁ : F) (R₁ : RatFunc F) :
    thieleStep z₁ a₁ R₁ = C a₁ / (1 + (X - C z₁) * R₁) := by rfl

/-- Inverse finite-point Thiele fractional step `(X - C z₁)⁻¹ * (C a₁ / R - 1)`. -/
noncomputable def thieleStepInv (z₁ a₁ : F) (R : RatFunc F) : RatFunc F :=
  (X - C z₁)⁻¹ * (C a₁ / R - 1)

theorem thieleStepInv_def (z₁ a₁ : F) (R : RatFunc F) :
    thieleStepInv z₁ a₁ R = (X - C z₁)⁻¹ * (C a₁ / R - 1) := by rfl

private lemma X_sub_C_poly_ne_zero (z₁ : F) :
    (Polynomial.X - Polynomial.C z₁ : F[X]) ≠ 0 :=
  Polynomial.X_sub_C_ne_zero z₁

private lemma algebraMap_X_sub_C (z₁ : F) :
    algebraMap F[X] (RatFunc F) (Polynomial.X - Polynomial.C z₁) = X - C z₁ := by
  rw [map_sub, algebraMap_X, algebraMap_C]

private lemma X_sub_C_ne_zero (z₁ : F) : (X - C z₁ : RatFunc F) ≠ 0 := by
  rw [← algebraMap_X_sub_C]
  exact algebraMap_ne_zero (X_sub_C_poly_ne_zero z₁)

private lemma C_ne_zero_of_ne_zero {a : F} (ha : a ≠ 0) : (C a : RatFunc F) ≠ 0 := by
  rw [← algebraMap_C]
  exact algebraMap_ne_zero (Polynomial.C_ne_zero.mpr ha)

private lemma num_ne_zero_of_ne_zero {R : RatFunc F} (hR : R ≠ 0) : R.num ≠ 0 :=
  fun h0 ↦ hR (by rw [← num_div_denom R, h0, map_zero, zero_div])

/-- If `R₁` has no pole at `z₁`, then `1 + (X - C z₁) * R₁` is nonzero in `RatFunc F`. -/
theorem one_add_X_sub_C_mul_ne_zero_of_not_hasPoleAt {z₁ : F} {R₁ : RatFunc F}
    (hpole : ¬ R₁.HasPoleAt z₁) : 1 + (X - C z₁) * R₁ ≠ 0 := by
  intro h0
  have hR₁_eq : R₁ = algebraMap F[X] (RatFunc F) (-1) /
      algebraMap F[X] (RatFunc F) (Polynomial.X - Polynomial.C z₁) := by
    have hmul : (X - C z₁) * R₁ = -1 := eq_neg_of_add_eq_zero_right h0
    rw [algebraMap_X_sub_C, eq_div_iff (X_sub_C_ne_zero z₁), map_neg, map_one, mul_comm, hmul]
  have hcop : IsCoprime (-1 : F[X]) (Polynomial.X - Polynomial.C z₁) :=
    ⟨-1, 0, by ring⟩
  have hp : R₁.HasPoleAt z₁ := by
    rw [hR₁_eq, hasPoleAt_div_algebraMap_iff_of_isCoprime hcop (X_sub_C_poly_ne_zero z₁)]
    simp
  exact hpole hp

/-- Left inverse property `thieleStepInv z₁ a₁ (thieleStep z₁ a₁ R₁) = R₁` when `a₁ ≠ 0`. -/
theorem thieleStepInv_thieleStep {z₁ a₁ : F} {R₁ : RatFunc F} (ha₁ : a₁ ≠ 0) :
    thieleStepInv z₁ a₁ (thieleStep z₁ a₁ R₁) = R₁ := by
  rw [thieleStepInv_def, thieleStep_def]
  field_simp [C_ne_zero_of_ne_zero ha₁, X_sub_C_ne_zero z₁]
  ring

/-- Right inverse property `thieleStep z₁ a₁ (thieleStepInv z₁ a₁ R) = R` when `a₁ ≠ 0` and
`R ≠ 0`. -/
theorem thieleStep_thieleStepInv {z₁ a₁ : F} {R : RatFunc F}
    (ha₁ : a₁ ≠ 0) (hR : R ≠ 0) :
    thieleStep z₁ a₁ (thieleStepInv z₁ a₁ R) = R := by
  rw [thieleStep_def, thieleStepInv_def]
  field_simp [C_ne_zero_of_ne_zero ha₁, hR, X_sub_C_ne_zero z₁]
  ring

private lemma thieleStep_eq_div_algebraMap (z₁ a₁ : F) (R₁ : RatFunc F) :
    thieleStep z₁ a₁ R₁ =
      algebraMap F[X] (RatFunc F) (Polynomial.C a₁ * R₁.denom) /
        algebraMap F[X] (RatFunc F)
          (R₁.denom + (Polynomial.X - Polynomial.C z₁) * R₁.num) := by
  rw [thieleStep_def]
  have hQ₁ : algebraMap F[X] (RatFunc F) R₁.denom ≠ 0 := algebraMap_ne_zero R₁.denom_ne_zero
  have hden : 1 + (X - C z₁) * R₁ =
      algebraMap F[X] (RatFunc F) (R₁.denom + (Polynomial.X - Polynomial.C z₁) * R₁.num) /
        algebraMap F[X] (RatFunc F) R₁.denom := by
    conv_lhs => rw [← num_div_denom R₁, ← mul_div_assoc, one_add_div hQ₁]
    rw [← algebraMap_X_sub_C, ← map_mul, ← map_add]
  rw [hden, ← algebraMap_C, map_mul (algebraMap F[X] (RatFunc F)), div_div_eq_mul_div]

private lemma thieleDenomPoly_ne_zero {z₁ : F} {R₁ : RatFunc F}
    (hden : 1 + (X - C z₁) * R₁ ≠ 0) :
    R₁.denom + (Polynomial.X - Polynomial.C z₁) * R₁.num ≠ 0 := by
  intro h0
  apply hden
  have hQ₁ : algebraMap F[X] (RatFunc F) R₁.denom ≠ 0 := algebraMap_ne_zero R₁.denom_ne_zero
  conv_lhs => rw [← num_div_denom R₁, ← mul_div_assoc, one_add_div hQ₁]
  rw [← algebraMap_X_sub_C, ← map_mul, ← map_add, h0, map_zero, zero_div]

private lemma isCoprime_X_sub_C_of_eval_ne_zero {P : F[X]} {z : F} (hP : P.eval z ≠ 0) :
    IsCoprime P (Polynomial.X - Polynomial.C z) := by
  have hmod : P % (Polynomial.X - Polynomial.C z) = Polynomial.C (P.eval z) :=
    Polynomial.mod_X_sub_C_eq_C_eval P z
  have hdiv := EuclideanDomain.div_add_mod P (Polynomial.X - Polynomial.C z)
  refine ⟨Polynomial.C (P.eval z)⁻¹,
    -(Polynomial.C (P.eval z)⁻¹ * (P / (Polynomial.X - Polynomial.C z))), ?_⟩
  calc
    Polynomial.C (P.eval z)⁻¹ * P +
        -(Polynomial.C (P.eval z)⁻¹ * (P / (Polynomial.X - Polynomial.C z))) *
          (Polynomial.X - Polynomial.C z)
      = Polynomial.C (P.eval z)⁻¹ *
          (P - (Polynomial.X - Polynomial.C z) * (P / (Polynomial.X - Polynomial.C z))) := by ring
    _ = Polynomial.C (P.eval z)⁻¹ * (P % (Polynomial.X - Polynomial.C z)) := by
          congr 1; linear_combination -hdiv
    _ = 1 := by rw [hmod, ← Polynomial.C_mul, inv_mul_cancel₀ hP, Polynomial.C_1]

/-- When `a₁ ≠ 0` and `¬ R₁.HasPoleAt z₁`, the unreduced numerator `C a₁ * R₁.denom` and
denominator `R₁.denom + (X - C z₁) * R₁.num` of `thieleStep z₁ a₁ R₁` are coprime. -/
theorem isCoprime_thieleStep_num_denom {z₁ a₁ : F} {R₁ : RatFunc F}
    (ha₁ : a₁ ≠ 0) (hpole : ¬ R₁.HasPoleAt z₁) :
    IsCoprime (Polynomial.C a₁ * R₁.denom)
      (R₁.denom + (Polynomial.X - Polynomial.C z₁) * R₁.num) := by
  have hQz : R₁.denom.eval z₁ ≠ 0 := by rwa [hasPoleAt_iff] at hpole
  have hcop₁ : IsCoprime R₁.denom ((Polynomial.X - Polynomial.C z₁) * R₁.num) :=
    (isCoprime_X_sub_C_of_eval_ne_zero hQz).mul_right (isCoprime_num_denom R₁).symm
  have hcop₂ : IsCoprime R₁.denom (R₁.denom + (Polynomial.X - Polynomial.C z₁) * R₁.num) := by
    rcases hcop₁ with ⟨u, v, huv⟩
    exact ⟨u - v, v, by linear_combination huv⟩
  rcases hcop₂ with ⟨u, v, huv⟩
  refine ⟨Polynomial.C a₁⁻¹ * u, v, ?_⟩
  calc
    Polynomial.C a₁⁻¹ * u * (Polynomial.C a₁ * R₁.denom) +
        v * (R₁.denom + (Polynomial.X - Polynomial.C z₁) * R₁.num)
      = (Polynomial.C a₁⁻¹ * Polynomial.C a₁) * (u * R₁.denom) +
          v * (R₁.denom + (Polynomial.X - Polynomial.C z₁) * R₁.num) := by ring
    _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ ha₁, Polynomial.C_1, one_mul, huv]

/-- When `a₁ ≠ 0` and `¬ R₁.HasPoleAt z₁`, `thieleStep z₁ a₁ R₁` has no pole at `z` iff
`R₁.denom + (X - C z₁) * R₁.num` does not vanish at `z`. -/
theorem not_hasPoleAt_thieleStep_iff {z₁ a₁ : F} {R₁ : RatFunc F}
    (ha₁ : a₁ ≠ 0) (hpole : ¬ R₁.HasPoleAt z₁) (z : F) :
    ¬ (thieleStep z₁ a₁ R₁).HasPoleAt z ↔
      (R₁.denom + (Polynomial.X - Polynomial.C z₁) * R₁.num).eval z ≠ 0 := by
  have hden := thieleDenomPoly_ne_zero (one_add_X_sub_C_mul_ne_zero_of_not_hasPoleAt hpole)
  rw [thieleStep_eq_div_algebraMap,
    hasPoleAt_div_algebraMap_iff_of_isCoprime (isCoprime_thieleStep_num_denom ha₁ hpole) hden]

/-- If `R₁` has no pole at `z₁`, then `thieleStep z₁ a₁ R₁` has no pole at `z₁`. -/
theorem not_hasPoleAt_thieleStep_self {z₁ : F} (a₁ : F) {R₁ : RatFunc F}
    (hpole : ¬ R₁.HasPoleAt z₁) : ¬ (thieleStep z₁ a₁ R₁).HasPoleAt z₁ := by
  rw [thieleStep_eq_div_algebraMap]
  refine not_hasPoleAt_div_algebraMap ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero]
  rwa [hasPoleAt_iff] at hpole

/-- If `R₁` has no pole at `z₁`, then `evalAt z₁ (thieleStep z₁ a₁ R₁) = a₁`. -/
theorem evalAt_thieleStep_self {z₁ : F} (a₁ : F) {R₁ : RatFunc F}
    (hpole : ¬ R₁.HasPoleAt z₁) : evalAt z₁ (thieleStep z₁ a₁ R₁) = a₁ := by
  have hQz : R₁.denom.eval z₁ ≠ 0 := by rwa [hasPoleAt_iff] at hpole
  have hDz : (R₁.denom + (Polynomial.X - Polynomial.C z₁) * R₁.num).eval z₁ ≠ 0 := by
    simpa using hQz
  rw [thieleStep_eq_div_algebraMap, evalAt_div_algebraMap hDz]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, sub_self, zero_mul, add_zero]
  exact mul_div_cancel_right₀ a₁ hQz

/-- If `a₁ ≠ 0` and `R₁` has a pole at `z₁`, then `thieleStep z₁ a₁ R₁` cannot simultaneously be
pole-free at `z₁` and evaluate to `a₁`. -/
theorem not_hasPoleAt_and_evalAt_thieleStep_of_hasPoleAt {z₁ a₁ : F} {R₁ : RatFunc F}
    (ha₁ : a₁ ≠ 0) (hpole : R₁.HasPoleAt z₁) :
    ¬ (¬ (thieleStep z₁ a₁ R₁).HasPoleAt z₁ ∧ evalAt z₁ (thieleStep z₁ a₁ R₁) = a₁) := by
  rintro ⟨hnotpole, heval⟩
  rw [hasPoleAt_iff] at hpole
  rcases Polynomial.dvd_iff_isRoot.mpr hpole with ⟨Qtilde, hQtilde⟩
  have hcop_PQtilde : IsCoprime R₁.num Qtilde :=
    IsCoprime.of_mul_right_right (hQtilde ▸ isCoprime_num_denom R₁)
  have hcop_PX : IsCoprime R₁.num (Polynomial.X - Polynomial.C z₁) :=
    IsCoprime.of_mul_right_left (hQtilde ▸ isCoprime_num_denom R₁)
  have hPz_ne : R₁.num.eval z₁ ≠ 0 := by
    intro hPz
    rcases Polynomial.dvd_iff_isRoot.mpr hPz with ⟨Ptilde, hPtilde⟩
    rcases hcop_PX with ⟨u, v, huv⟩
    have hdvd : (Polynomial.X - Polynomial.C z₁) ∣ (1 : F[X]) := by
      refine ⟨u * Ptilde + v, ?_⟩
      calc
        1 = u * R₁.num + v * (Polynomial.X - Polynomial.C z₁) := huv.symm
        _ = (Polynomial.X - Polynomial.C z₁) * (u * Ptilde + v) := by rw [hPtilde]; ring
    exact Polynomial.not_isUnit_X_sub_C z₁ (isUnit_of_dvd_one hdvd)
  have hstep_eq : thieleStep z₁ a₁ R₁ =
      algebraMap F[X] (RatFunc F) (Polynomial.C a₁ * Qtilde) /
        algebraMap F[X] (RatFunc F) (Qtilde + R₁.num) := by
    rw [thieleStep_eq_div_algebraMap, hQtilde,
      show Polynomial.C a₁ * ((Polynomial.X - Polynomial.C z₁) * Qtilde) =
        (Polynomial.X - Polynomial.C z₁) * (Polynomial.C a₁ * Qtilde) by ring,
      show (Polynomial.X - Polynomial.C z₁) * Qtilde +
        (Polynomial.X - Polynomial.C z₁) * R₁.num =
        (Polynomial.X - Polynomial.C z₁) * (Qtilde + R₁.num) by ring,
      map_mul (algebraMap F[X] (RatFunc F)) (Polynomial.X - Polynomial.C z₁),
      map_mul (algebraMap F[X] (RatFunc F)) (Polynomial.X - Polynomial.C z₁),
      mul_div_mul_left _ _ (algebraMap_ne_zero (X_sub_C_poly_ne_zero z₁))]
  by_cases hD_ne : Qtilde + R₁.num = 0
  · rw [hstep_eq, hD_ne, map_zero, div_zero, evalAt_def] at heval
    simp only [num_zero, Polynomial.eval_zero, zero_div] at heval
    exact ha₁ heval.symm
  · have hcop_step : IsCoprime (Polynomial.C a₁ * Qtilde) (Qtilde + R₁.num) := by
      rcases hcop_PQtilde with ⟨u, v, huv⟩
      refine ⟨Polynomial.C a₁⁻¹ * (v - u), u, ?_⟩
      calc
        Polynomial.C a₁⁻¹ * (v - u) * (Polynomial.C a₁ * Qtilde) + u * (Qtilde + R₁.num)
          = (Polynomial.C a₁⁻¹ * Polynomial.C a₁) * ((v - u) * Qtilde) +
              u * (Qtilde + R₁.num) := by ring
        _ = 1 := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ ha₁, Polynomial.C_1, one_mul]
          linear_combination huv
    by_cases hDz : (Qtilde + R₁.num).eval z₁ = 0
    · exact hnotpole
        ((hstep_eq ▸ hasPoleAt_div_algebraMap_iff_of_isCoprime hcop_step hD_ne z₁).mpr hDz)
    · rw [hstep_eq, evalAt_div_algebraMap hDz] at heval
      have hDz' : Qtilde.eval z₁ + R₁.num.eval z₁ ≠ 0 := by simpa [Polynomial.eval_add] using hDz
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add] at heval
      have hmul := (div_eq_iff hDz').mp heval
      exact hPz_ne (mul_left_cancel₀ ha₁ (by linear_combination -hmul))

/-- At a point `z` where `R₁` has no pole, assuming `a₁ ≠ 0` and `1 + (X - C z₁) * R₁ ≠ 0`,
`thieleStep z₁ a₁ R₁` has no pole at `z` iff `1 + (z - z₁) * evalAt z R₁ ≠ 0`. -/
theorem not_hasPoleAt_thieleStep_of_ne_iff {z₁ a₁ z : F} {R₁ : RatFunc F}
    (ha₁ : a₁ ≠ 0) (hden : 1 + (X - C z₁) * R₁ ≠ 0) (hR₁ : ¬ R₁.HasPoleAt z) :
    ¬ (thieleStep z₁ a₁ R₁).HasPoleAt z ↔ 1 + (z - z₁) * evalAt z R₁ ≠ 0 := by
  have hQz : R₁.denom.eval z ≠ 0 := by rwa [hasPoleAt_iff] at hR₁
  have hval : 1 + (z - z₁) * evalAt z R₁ =
      (R₁.denom + (Polynomial.X - Polynomial.C z₁) * R₁.num).eval z / R₁.denom.eval z := by
    rw [evalAt_def]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    field_simp
  rw [hval, div_ne_zero_iff, and_iff_left hQz]
  refine ⟨fun hnotpole hDz ↦ ?_, fun hDz ↦ ?_⟩
  · have hD_ne := thieleDenomPoly_ne_zero hden
    have hmul := (num_mul_eq_mul_denom_iff
      (x := thieleStep z₁ a₁ R₁) (p := Polynomial.C a₁ * R₁.denom) hD_ne).mpr
      (thieleStep_eq_div_algebraMap z₁ a₁ R₁)
    have hev := congrArg (Polynomial.eval z) hmul
    simp only [Polynomial.eval_mul, Polynomial.eval_C, hDz, mul_zero] at hev
    rw [hasPoleAt_iff] at hnotpole
    exact mul_ne_zero (mul_ne_zero ha₁ hQz) hnotpole hev.symm
  · rw [thieleStep_eq_div_algebraMap]
    exact not_hasPoleAt_div_algebraMap hDz

/-- At any earlier node `z₀ ≠ z₁`, assuming `a₁ ≠ 0` and `¬ R₂.HasPoleAt z₁`, `thieleStep z₁ a₁ R₂`
has no pole at `z₀` iff it is not the case that `R₂` is pole-free at `z₀` with
`evalAt z₀ R₂ = (z₁ - z₀)⁻¹`. -/
theorem not_hasPoleAt_thieleStep_iff_of_ne {z₁ a₁ z₀ : F} {R₂ : RatFunc F}
    (ha₁ : a₁ ≠ 0) (hpole₁ : ¬ R₂.HasPoleAt z₁) (hz : z₀ ≠ z₁) :
    ¬ (thieleStep z₁ a₁ R₂).HasPoleAt z₀ ↔
      ¬ (¬ R₂.HasPoleAt z₀ ∧ evalAt z₀ R₂ = (z₁ - z₀)⁻¹) := by
  by_cases hpole₀ : R₂.HasPoleAt z₀
  · simp only [hpole₀, not_true_eq_false, false_and, not_false_eq_true, iff_true]
    rw [not_hasPoleAt_thieleStep_iff ha₁ hpole₁ z₀]
    have hQz₀ : R₂.denom.eval z₀ = 0 := (hasPoleAt_iff R₂ z₀).mp hpole₀
    have hPz₀ : R₂.num.eval z₀ ≠ 0 := by
      intro h0
      rcases isCoprime_num_denom R₂ with ⟨u, v, huv⟩
      have hev := congrArg (Polynomial.eval z₀) huv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, h0, hQz₀,
        mul_zero, add_zero] at hev
      exact zero_ne_one hev
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, hQz₀, zero_add]
    exact mul_ne_zero (sub_ne_zero.mpr hz) hPz₀
  · have hden := one_add_X_sub_C_mul_ne_zero_of_not_hasPoleAt hpole₁
    rw [not_hasPoleAt_thieleStep_of_ne_iff ha₁ hden hpole₀]
    simp only [hpole₀, not_false_eq_true, true_and]
    refine not_congr ⟨fun h0 ↦ ?_, fun heq ↦ ?_⟩
    · have hmul : (z₁ - z₀) * evalAt z₀ R₂ = 1 := by linear_combination -h0
      exact eq_inv_of_mul_eq_one_right hmul
    · rw [heq]
      have hne : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr hz.symm
      calc
        1 + (z₀ - z₁) * (z₁ - z₀)⁻¹ = 1 - (z₁ - z₀) * (z₁ - z₀)⁻¹ := by ring
        _ = 0 := by rw [mul_inv_cancel₀ hne, sub_self]

/-- Evaluation of `thieleStep z₁ a₁ R₁` at `z` when `¬ R₁.HasPoleAt z` and
`1 + (z - z₁) * evalAt z R₁ ≠ 0`. -/
theorem evalAt_thieleStep_of_ne {z₁ a₁ z : F} {R₁ : RatFunc F}
    (hR₁ : ¬ R₁.HasPoleAt z) (hden : 1 + (z - z₁) * evalAt z R₁ ≠ 0) :
    evalAt z (thieleStep z₁ a₁ R₁) = a₁ / (1 + (z - z₁) * evalAt z R₁) := by
  have hlin : ¬ (X - C z₁ : RatFunc F).HasPoleAt z :=
    not_hasPoleAt_sub (not_hasPoleAt_X z) (not_hasPoleAt_C z₁ z)
  have hprod : ¬ ((X - C z₁) * R₁).HasPoleAt z := not_hasPoleAt_mul hlin hR₁
  have hsum : ¬ (1 + (X - C z₁) * R₁).HasPoleAt z :=
    not_hasPoleAt_add (not_hasPoleAt_one z) hprod
  have hev_lin : evalAt z (X - C z₁) = z - z₁ := by
    rw [evalAt_sub (not_hasPoleAt_X z) (not_hasPoleAt_C z₁ z), evalAt_X, evalAt_C]
  have hev_sum : evalAt z (1 + (X - C z₁) * R₁) = 1 + (z - z₁) * evalAt z R₁ := by
    rw [evalAt_add (not_hasPoleAt_one z) hprod, evalAt_one, evalAt_mul hlin hR₁, hev_lin]
  rw [thieleStep_def, evalAt_div (not_hasPoleAt_C a₁ z) hsum (hev_sum ▸ hden), evalAt_C, hev_sum]

/-- **Single-point Thiele interpolation reduction**: for pairwise distinct nodes
`z : Fin (p + 1) → F` and nonzero values `a : Fin (p + 1) → F`, `thieleStep (z 0) (a 0) R₁`
interpolates `a` at `z` without poles iff `R₁` has no pole at `z 0` and interpolates
`a' j = (z j.succ - z 0)⁻¹ * (a 0 / a j.succ - 1)` at `z j.succ` (`j : Fin p`) without poles. -/
theorem thieleStep_interp_iff {p : ℕ} {z a : Fin (p + 1) → F} {R₁ : RatFunc F}
    (hz : Function.Injective z) (ha : ∀ j : Fin (p + 1), a j ≠ 0) :
    (∀ j : Fin (p + 1), ¬ (thieleStep (z 0) (a 0) R₁).HasPoleAt (z j) ∧
        evalAt (z j) (thieleStep (z 0) (a 0) R₁) = a j) ↔
      ¬ R₁.HasPoleAt (z 0) ∧
        ∀ j : Fin p, ¬ R₁.HasPoleAt (z j.succ) ∧
          evalAt (z j.succ) R₁ = (z j.succ - z 0)⁻¹ * (a 0 / a j.succ - 1) := by
  set R := thieleStep (z 0) (a 0) R₁
  constructor
  · intro h
    have h0 : ¬ R₁.HasPoleAt (z 0) := by
      by_contra hpole0
      exact not_hasPoleAt_and_evalAt_thieleStep_of_hasPoleAt (ha 0) hpole0 (h 0)
    refine ⟨h0, fun j ↦ ?_⟩
    have hne : z j.succ ≠ z 0 := fun heq ↦ Fin.succ_ne_zero j (hz heq)
    have hR₁_eq : R₁ = thieleStepInv (z 0) (a 0) R := (thieleStepInv_thieleStep (ha 0)).symm
    obtain ⟨hnotpole_j, hev_j⟩ := h j.succ
    have hlin : ¬ (X - C (z 0) : RatFunc F).HasPoleAt (z j.succ) :=
      not_hasPoleAt_sub (not_hasPoleAt_X _) (not_hasPoleAt_C _ _)
    have hev_lin : evalAt (z j.succ) (X - C (z 0)) = z j.succ - z 0 := by
      rw [evalAt_sub (not_hasPoleAt_X _) (not_hasPoleAt_C _ _), evalAt_X, evalAt_C]
    have hlin_ne : evalAt (z j.succ) (X - C (z 0)) ≠ 0 := by
      rw [hev_lin]; exact sub_ne_zero.mpr hne
    have hR_ne : evalAt (z j.succ) R ≠ 0 := by rw [hev_j]; exact ha j.succ
    have hquo : ¬ (C (a 0) / R - 1).HasPoleAt (z j.succ) :=
      not_hasPoleAt_sub (not_hasPoleAt_div (not_hasPoleAt_C _ _) hnotpole_j hR_ne)
        (not_hasPoleAt_one _)
    rw [hR₁_eq, thieleStepInv_def]
    refine ⟨not_hasPoleAt_mul (not_hasPoleAt_inv hlin hlin_ne) hquo, ?_⟩
    rw [evalAt_mul (not_hasPoleAt_inv hlin hlin_ne) hquo, evalAt_inv hlin hlin_ne, hev_lin,
      evalAt_sub (not_hasPoleAt_div (not_hasPoleAt_C _ _) hnotpole_j hR_ne)
        (not_hasPoleAt_one _),
      evalAt_div (not_hasPoleAt_C _ _) hnotpole_j hR_ne, evalAt_C, evalAt_one, hev_j]
  · rintro ⟨h0, hsucc⟩ j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · exact ⟨not_hasPoleAt_thieleStep_self (a 0) h0, evalAt_thieleStep_self (a 0) h0⟩
    · have hne : z k.succ ≠ z 0 := fun heq ↦ Fin.succ_ne_zero k (hz heq)
      obtain ⟨hnotpole_k, hev_k⟩ := hsucc k
      have hden_val : 1 + (z k.succ - z 0) * evalAt (z k.succ) R₁ = a 0 / a k.succ := by
        rw [hev_k, mul_inv_cancel_left₀ (sub_ne_zero.mpr hne), add_sub_cancel]
      have hden_ne : 1 + (z k.succ - z 0) * evalAt (z k.succ) R₁ ≠ 0 := by
        rw [hden_val]; exact div_ne_zero (ha 0) (ha k.succ)
      have hden := one_add_X_sub_C_mul_ne_zero_of_not_hasPoleAt h0
      refine ⟨(not_hasPoleAt_thieleStep_of_ne_iff (ha 0) hden hnotpole_k).mpr hden_ne, ?_⟩
      rw [evalAt_thieleStep_of_ne hnotpole_k hden_ne, hden_val, div_div_cancel₀ (ha 0)]

end ThieleStep

/-! ### 2. Asymptotic expansion recurrence at infinity and exact degree propagation -/

section InftyRecurrence

variable {F : Type*} [Field F]

private lemma revPoly_one_C (c : F) :
    revPoly 1 (Polynomial.C c) = Polynomial.C c * Polynomial.X := by
  ext k
  rcases k with _ | _ | k <;>
    simp [coeff_revPoly, Polynomial.coeff_C, Polynomial.coeff_X]

private lemma revPoly_one_one : revPoly 1 (1 : F[X]) = Polynomial.X := by
  ext k
  rcases k with _ | _ | k <;>
    simp [coeff_revPoly, Polynomial.coeff_one, Polynomial.coeff_X]

private lemma revPoly_one_X_sub_C (z₁ : F) :
    revPoly 1 (Polynomial.X - Polynomial.C z₁) = 1 - Polynomial.C z₁ * Polynomial.X := by
  ext k
  rcases k with _ | _ | k <;>
    simp [coeff_revPoly, Polynomial.coeff_one, Polynomial.coeff_C, Polynomial.coeff_X]

private lemma eq_of_mul_left_eq_of_constantCoeff_one_ps {u f g : F⟦X⟧}
    (hu : PowerSeries.constantCoeff u = (1 : Fˣ)) (h : u * f = u * g) : f = g := by
  have hc := congrArg (PowerSeries.invOfUnit u 1 * ·) h
  rwa [← mul_assoc, ← mul_assoc, PowerSeries.invOfUnit_mul u 1 hu, one_mul, one_mul] at hc

/-- Power-series identity at `∞` relating `R = thieleStep z₁ a₁ R₁` and `R₁` when both are proper
and `1 + (X - C z₁) * R₁ ≠ 0`. -/
theorem inftySeries_thieleStep_mul_eq {z₁ a₁ : F} {R₁ : RatFunc F}
    (hden : 1 + (X - C z₁) * R₁ ≠ 0)
    (hR : (thieleStep z₁ a₁ R₁).num.degree ≤ (thieleStep z₁ a₁ R₁).denom.degree)
    (hR₁ : R₁.num.degree ≤ R₁.denom.degree) :
    (1 - PowerSeries.C z₁ * PowerSeries.X) *
        (thieleStep z₁ a₁ R₁).inftySeries * R₁.inftySeries +
      PowerSeries.X * (thieleStep z₁ a₁ R₁).inftySeries =
    PowerSeries.C a₁ * PowerSeries.X := by
  set d₁ := R₁.denom.natDegree
  have hQ₁_deg : R₁.denom.degree = (d₁ : WithBot ℕ) :=
    Polynomial.degree_eq_natDegree R₁.denom_ne_zero
  set P₀ := Polynomial.C a₁ * R₁.denom
  set Q₀ := R₁.denom + (Polynomial.X - Polynomial.C z₁) * R₁.num
  have hQ₀_ne : Q₀ ≠ 0 := thieleDenomPoly_ne_zero hden
  have hP₀_deg : P₀.degree ≤ ((d₁ + 1 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_mul_le _ _).trans <| by
      have h0 : (Polynomial.C a₁).degree + R₁.denom.degree ≤ 0 + (d₁ : WithBot ℕ) :=
        add_le_add Polynomial.degree_C_le hQ₁_deg.le
      exact h0.trans (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.le_succ d₁))
  have hlin_deg : (Polynomial.X - Polynomial.C z₁ : F[X]).degree ≤ ((1 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_sub_le _ _).trans (max_le Polynomial.degree_X_le
      (Polynomial.degree_C_le.trans (Nat.cast_le.mpr (Nat.zero_le 1))))
  have hQ₀_deg : Q₀.degree ≤ ((d₁ + 1 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_add_le _ _).trans <| max_le
      (hQ₁_deg.le.trans (Nat.cast_le.mpr (Nat.le_succ d₁)))
      ((Polynomial.degree_mul_le _ _).trans <| by
        rw [add_comm d₁ 1, Nat.cast_add]
        exact add_le_add hlin_deg (hQ₁_deg ▸ hR₁))
  have hmul := coe_revPoly_mul_inftySeries_of_eq_div hQ₀_ne
    (thieleStep_eq_div_algebraMap z₁ a₁ R₁) hR hP₀_deg hQ₀_deg
  have hrevP₀ : revPoly (d₁ + 1) P₀ =
      (Polynomial.C a₁ * Polynomial.X) * revPoly d₁ R₁.denom := by
    rw [add_comm d₁ 1]
    exact (revPoly_mul (Polynomial.degree_C_le.trans (Nat.cast_le.mpr (Nat.zero_le 1)))
      hQ₁_deg.le).trans (by rw [revPoly_one_C])
  have hrevQ₀ : revPoly (d₁ + 1) Q₀ =
      Polynomial.X * revPoly d₁ R₁.denom +
        (1 - Polynomial.C z₁ * Polynomial.X) * revPoly d₁ R₁.num := by
    rw [add_comm d₁ 1, revPoly_add]
    have h1 : revPoly (1 + d₁) R₁.denom = Polynomial.X * revPoly d₁ R₁.denom := by
      conv_lhs => rw [← one_mul R₁.denom]
      exact (revPoly_mul (d₁ := 1) (by simp) hQ₁_deg.le).trans (by rw [revPoly_one_one])
    have h2 : revPoly (1 + d₁) ((Polynomial.X - Polynomial.C z₁) * R₁.num) =
        (1 - Polynomial.C z₁ * Polynomial.X) * revPoly d₁ R₁.num :=
      (revPoly_mul (d₁ := 1) hlin_deg (hQ₁_deg ▸ hR₁)).trans (by rw [revPoly_one_X_sub_C])
    rw [h1, h2]
  have hsub_poly : ((revPoly (d₁ + 1) Q₀ : F[X]) : F⟦X⟧) =
      PowerSeries.X * ((revPoly d₁ R₁.denom : F[X]) : F⟦X⟧) +
        (1 - PowerSeries.C z₁ * PowerSeries.X) * ((revPoly d₁ R₁.num : F[X]) : F⟦X⟧) := by
    rw [hrevQ₀, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_X,
      Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X]
  have hsub_rhs : ((revPoly (d₁ + 1) P₀ : F[X]) : F⟦X⟧) =
      PowerSeries.C a₁ * PowerSeries.X * ((revPoly d₁ R₁.denom : F[X]) : F⟦X⟧) := by
    rw [hrevP₀, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  have hconst : PowerSeries.constantCoeff ((revPoly d₁ R₁.denom : F[X]) : F⟦X⟧) = (1 : Fˣ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, eval_zero_revPoly_of_monic R₁.monic_denom,
      Units.val_one]
  refine eq_of_mul_left_eq_of_constantCoeff_one_ps hconst ?_
  calc
    ((revPoly d₁ R₁.denom : F[X]) : F⟦X⟧) *
        ((1 - PowerSeries.C z₁ * PowerSeries.X) *
            (thieleStep z₁ a₁ R₁).inftySeries * R₁.inftySeries +
          PowerSeries.X * (thieleStep z₁ a₁ R₁).inftySeries)
      = (PowerSeries.X * ((revPoly d₁ R₁.denom : F[X]) : F⟦X⟧) +
          (1 - PowerSeries.C z₁ * PowerSeries.X) *
            (((revPoly d₁ R₁.denom : F[X]) : F⟦X⟧) * R₁.inftySeries)) *
          (thieleStep z₁ a₁ R₁).inftySeries := by ring
    _ = ((revPoly (d₁ + 1) Q₀ : F[X]) : F⟦X⟧) * (thieleStep z₁ a₁ R₁).inftySeries := by
          rw [coe_revPoly_denom_mul_inftySeries, ← hsub_poly]
    _ = ((revPoly (d₁ + 1) P₀ : F[X]) : F⟦X⟧) := hmul
    _ = ((revPoly d₁ R₁.denom : F[X]) : F⟦X⟧) * (PowerSeries.C a₁ * PowerSeries.X) := by
          rw [hsub_rhs]; ring

private lemma coeff_zero_of_thiele_ps_eq {z₁ a₁ : F} {f g : F⟦X⟧}
    (h : (1 - PowerSeries.C z₁ * PowerSeries.X) * f * g + PowerSeries.X * f =
      PowerSeries.C a₁ * PowerSeries.X) :
    f.coeff 0 * g.coeff 0 = 0 := by
  have h0 := congrArg (PowerSeries.coeff 0) h
  simpa [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero] using h0

private lemma coeff_one_of_thiele_ps_eq {z₁ a₁ : F} {f g : F⟦X⟧}
    (h : (1 - PowerSeries.C z₁ * PowerSeries.X) * f * g + PowerSeries.X * f =
      PowerSeries.C a₁ * PowerSeries.X) :
    f.coeff 0 + (f.coeff 1 - z₁ * f.coeff 0) * g.coeff 0 + f.coeff 0 * g.coeff 1 = a₁ := by
  have h1 := congrArg (PowerSeries.coeff 1) h
  have hexp : (1 - PowerSeries.C z₁ * PowerSeries.X) * f * g =
      f * g - PowerSeries.C z₁ * (PowerSeries.X * (f * g)) := by ring
  rw [hexp, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one, PowerSeries.coeff_mul,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h1
  simp only [Nat.sub_zero, Nat.sub_self, PowerSeries.coeff_X, reduceIte, mul_one] at h1
  linear_combination h1

private lemma coeff_add_two_of_thiele_ps_eq {z₁ a₁ : F} {f g : F⟦X⟧}
    (h : (1 - PowerSeries.C z₁ * PowerSeries.X) * f * g + PowerSeries.X * f =
      PowerSeries.C a₁ * PowerSeries.X) (n : ℕ) :
    f.coeff (n + 1) + f.coeff 0 * g.coeff (n + 2) +
        (f.coeff 1 - z₁ * f.coeff 0) * g.coeff (n + 1) +
        ∑ i ∈ Finset.range (n + 1),
          (f.coeff (n + 2 - i) - z₁ * f.coeff (n + 1 - i)) * g.coeff i = 0 := by
  have h2 := congrArg (PowerSeries.coeff (n + 2)) h
  have hexp : (1 - PowerSeries.C z₁ * PowerSeries.X) * f * g =
      f * g - PowerSeries.C z₁ * (PowerSeries.X * (f * g)) := by ring
  rw [hexp, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    ite_eq_right_iff.mpr (by omega), mul_zero,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_reflect (fun i ↦ f.coeff i * g.coeff (n + 2 - i)) (n + 3),
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_reflect (fun i ↦ f.coeff i * g.coeff (n + 1 - i)) (n + 2)] at h2
  have href1 : ∀ i ∈ Finset.range (n + 3),
      f.coeff (n + 3 - 1 - i) * g.coeff (n + 2 - (n + 3 - 1 - i)) =
        f.coeff (n + 2 - i) * g.coeff i := fun i hi ↦ by
    have hi' := Finset.mem_range.mp hi
    rw [show n + 3 - 1 - i = n + 2 - i by omega, show n + 2 - (n + 2 - i) = i by omega]
  have href2 : ∀ i ∈ Finset.range (n + 2),
      f.coeff (n + 2 - 1 - i) * g.coeff (n + 1 - (n + 2 - 1 - i)) =
        f.coeff (n + 1 - i) * g.coeff i := fun i hi ↦ by
    have hi' := Finset.mem_range.mp hi
    rw [show n + 2 - 1 - i = n + 1 - i by omega, show n + 1 - (n + 1 - i) = i by omega]
  rw [Finset.sum_congr rfl href1, Finset.sum_congr rfl href2,
    Finset.sum_range_succ (fun i ↦ f.coeff (n + 2 - i) * g.coeff i) (n + 2),
    Finset.sum_range_succ (fun i ↦ f.coeff (n + 2 - i) * g.coeff i) (n + 1),
    Finset.sum_range_succ (fun i ↦ f.coeff (n + 1 - i) * g.coeff i) (n + 1)] at h2
  simp only [Nat.sub_self, show n + 2 - (n + 1) = 1 by omega] at h2
  have hsum_sub :
      (∑ i ∈ Finset.range (n + 1), f.coeff (n + 2 - i) * g.coeff i) -
        z₁ * ∑ i ∈ Finset.range (n + 1), f.coeff (n + 1 - i) * g.coeff i =
      ∑ i ∈ Finset.range (n + 1),
        (f.coeff (n + 2 - i) - z₁ * f.coeff (n + 1 - i)) * g.coeff i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linear_combination h2 - hsum_sub

/-- Case 1 (`b 0 = 0`, `b 1 ≠ 0`) recursive asymptotic coefficients at `∞` for
`R₁ = thieleStepInv z₁ a₁ R`. -/
def thieleCase1Coeff (z₁ a₁ : F) (b : ℕ → F) : ℕ → F
  | 0 => a₁ / b 1
  | m + 1 => -(b 1)⁻¹ * (b (m + 1) +
      ∑ i : Fin (m + 1),
        thieleCase1Coeff z₁ a₁ b i.val * (b (m + 2 - i.val) - z₁ * b (m + 1 - i.val)))

@[simp, grind =]
theorem thieleCase1Coeff_zero (z₁ a₁ : F) (b : ℕ → F) :
    thieleCase1Coeff z₁ a₁ b 0 = a₁ / b 1 := by
  rw [thieleCase1Coeff]

@[simp, grind =]
theorem thieleCase1Coeff_succ (z₁ a₁ : F) (b : ℕ → F) (n : ℕ) :
    thieleCase1Coeff z₁ a₁ b (n + 1) = -(b 1)⁻¹ * (b (n + 1) +
      ∑ i ∈ Finset.range (n + 1),
        thieleCase1Coeff z₁ a₁ b i * (b (n + 2 - i) - z₁ * b (n + 1 - i))) := by
  rw [thieleCase1Coeff,
    Fin.sum_univ_eq_sum_range
      (fun i ↦ thieleCase1Coeff z₁ a₁ b i * (b (n + 2 - i) - z₁ * b (n + 1 - i))) (n + 1)]

/-- **Case 1 asymptotic equivalence at `∞`**: when `a₁ ≠ 0`, `b 0 = 0`, `b 1 ≠ 0`, and `R` and `R₁`
are proper with `R = thieleStep z₁ a₁ R₁`, matching `(R.inftySeries).coeff k = b k` for `k ≤ K + 1`
is equivalent to matching `(R₁.inftySeries).coeff m = thieleCase1Coeff z₁ a₁ b m` for `m ≤ K`. -/
theorem coeff_inftySeries_thieleStep_case1_iff {z₁ a₁ : F} {R₁ : RatFunc F}
    (ha₁ : a₁ ≠ 0) (hden : 1 + (X - C z₁) * R₁ ≠ 0)
    (hR : (thieleStep z₁ a₁ R₁).num.degree ≤ (thieleStep z₁ a₁ R₁).denom.degree)
    (hR₁ : R₁.num.degree ≤ R₁.denom.degree)
    {b : ℕ → F} (hb0 : b 0 = 0) (hb1 : b 1 ≠ 0) (K : ℕ) :
    (∀ k ≤ K + 1, ((thieleStep z₁ a₁ R₁).inftySeries).coeff k = b k) ↔
      (∀ m ≤ K, (R₁.inftySeries).coeff m = thieleCase1Coeff z₁ a₁ b m) := by
  have hps := inftySeries_thieleStep_mul_eq hden hR hR₁
  set f := (thieleStep z₁ a₁ R₁).inftySeries
  set g := R₁.inftySeries
  constructor
  · intro hr m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hmK
      rcases m with _ | n
      · have h1 := coeff_one_of_thiele_ps_eq hps
        have hr0 : f.coeff 0 = 0 := (hr 0 (Nat.zero_le _)).trans hb0
        have hr1 : f.coeff 1 = b 1 := hr 1 (by omega)
        rw [hr0, hr1] at h1
        rw [thieleCase1Coeff_zero, eq_div_iff hb1]
        linear_combination h1
      · have h2 := coeff_add_two_of_thiele_ps_eq hps n
        have hr0 : f.coeff 0 = 0 := (hr 0 (Nat.zero_le _)).trans hb0
        have hr1 : f.coeff 1 = b 1 := hr 1 (by omega)
        have hsum_eq :
            ∑ i ∈ Finset.range (n + 1), (f.coeff (n + 2 - i) - z₁ * f.coeff (n + 1 - i)) *
              g.coeff i =
            ∑ i ∈ Finset.range (n + 1),
              thieleCase1Coeff z₁ a₁ b i * (b (n + 2 - i) - z₁ * b (n + 1 - i)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' := Finset.mem_range.mp hi
          rw [hr (n + 2 - i) (by omega), hr (n + 1 - i) (by omega), ih i (by omega) (by omega),
            mul_comm]
        rw [hsum_eq, hr0, hr1, hr (n + 1) (by omega)] at h2
        rw [thieleCase1Coeff_succ]
        refine mul_left_cancel₀ hb1 ?_
        rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hb1, neg_one_mul]
        linear_combination h2
  · intro hr₁ k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hkK
      have hg0 : g.coeff 0 = a₁ / b 1 :=
        (hr₁ 0 (Nat.zero_le _)).trans (thieleCase1Coeff_zero z₁ a₁ b)
      have hg0_ne : g.coeff 0 ≠ 0 := by rw [hg0]; exact div_ne_zero ha₁ hb1
      rcases k with _ | _ | n
      · have h0 := coeff_zero_of_thiele_ps_eq hps
        rw [hb0]
        exact (mul_eq_zero.mp h0).resolve_right hg0_ne
      · have h1 := coeff_one_of_thiele_ps_eq hps
        have hr0 : f.coeff 0 = 0 := (ih 0 (by omega) (by omega)).trans hb0
        rw [hr0, hg0] at h1
        have hmul : f.coeff 1 * (a₁ / b 1) = b 1 * (a₁ / b 1) := by
          rw [show f.coeff 1 * (a₁ / b 1) = a₁ by linear_combination h1, mul_comm (b 1),
            div_mul_cancel₀ a₁ hb1]
        exact mul_right_cancel₀ (div_ne_zero ha₁ hb1) hmul
      · have h2 := coeff_add_two_of_thiele_ps_eq hps n
        have hr0 : f.coeff 0 = 0 := (ih 0 (by omega) (by omega)).trans hb0
        have hr1 : f.coeff 1 = b 1 := ih 1 (by omega) (by omega)
        have hrn1 : f.coeff (n + 1) = b (n + 1) := ih (n + 1) (by omega) (by omega)
        have hrec := hr₁ (n + 1) (by omega)
        rw [thieleCase1Coeff_succ] at hrec
        have hrec_mul : b (n + 1) +
            ∑ i ∈ Finset.range (n + 1),
              thieleCase1Coeff z₁ a₁ b i * (b (n + 2 - i) - z₁ * b (n + 1 - i)) +
            b 1 * g.coeff (n + 1) = 0 := by
          have h' : b 1 * g.coeff (n + 1) = -(b (n + 1) +
              ∑ i ∈ Finset.range (n + 1),
                thieleCase1Coeff z₁ a₁ b i * (b (n + 2 - i) - z₁ * b (n + 1 - i))) := by
            rw [hrec, ← mul_assoc, mul_neg, mul_inv_cancel₀ hb1, neg_one_mul]
          linear_combination h'
        rw [Finset.sum_range_succ'] at h2 hrec_mul
        have htail_eq :
            ∑ j ∈ Finset.range n,
              (f.coeff (n + 2 - (j + 1)) - z₁ * f.coeff (n + 1 - (j + 1))) * g.coeff (j + 1) =
            ∑ j ∈ Finset.range n,
              thieleCase1Coeff z₁ a₁ b (j + 1) *
                (b (n + 2 - (j + 1)) - z₁ * b (n + 1 - (j + 1))) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj' := Finset.mem_range.mp hj
          rw [ih (n + 2 - (j + 1)) (by omega) (by omega),
            ih (n + 1 - (j + 1)) (by omega) (by omega), hr₁ (j + 1) (by omega), mul_comm]
        simp only [Nat.sub_zero] at h2 hrec_mul
        rw [htail_eq, hr0, hr1, hrn1] at h2
        rw [← hr₁ 0 (Nat.zero_le _)] at hrec_mul
        have hdiff : (f.coeff (n + 2) - b (n + 2)) * g.coeff 0 = 0 := by
          linear_combination h2 - hrec_mul
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hg0_ne)

/-- **Case 1 exact degree propagation**: if `a₁ ≠ 0`, `¬ R₁.HasPoleAt z₁`, and `R₁` has exact
degree `[d / d]`, then `thieleStep z₁ a₁ R₁` has exact degree `[d / (d + 1)]`. -/
theorem hasExactDegree_thieleStep_of_case1 {z₁ a₁ : F} {R₁ : RatFunc F} {d : ℕ}
    (ha₁ : a₁ ≠ 0) (hpole : ¬ R₁.HasPoleAt z₁) (hdeg₁ : R₁.HasExactDegree d d) :
    (thieleStep z₁ a₁ R₁).HasExactDegree d (d + 1) := by
  rcases hdeg₁ with ⟨hR₁_ne, hP₁_deg, hQ₁_deg⟩
  have hP₁_ne : R₁.num ≠ 0 := num_ne_zero_of_ne_zero hR₁_ne
  set P₀ := Polynomial.C a₁ * R₁.denom
  set Q₀ := R₁.denom + (Polynomial.X - Polynomial.C z₁) * R₁.num
  have hP₀_ne : P₀ ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr ha₁) R₁.denom_ne_zero
  have hP₀_deg : P₀.natDegree = d := by rw [Polynomial.natDegree_C_mul ha₁, hQ₁_deg]
  have hlin_monic : (Polynomial.X - Polynomial.C z₁ : F[X]).Monic := Polynomial.monic_X_sub_C z₁
  have hprod_deg : ((Polynomial.X - Polynomial.C z₁) * R₁.num).natDegree = d + 1 := by
    rw [Polynomial.natDegree_mul hlin_monic.ne_zero hP₁_ne, Polynomial.natDegree_X_sub_C, hP₁_deg,
      add_comm]
  have hQ₀_ne : Q₀ ≠ 0 :=
    thieleDenomPoly_ne_zero (one_add_X_sub_C_mul_ne_zero_of_not_hasPoleAt hpole)
  have hQ₀_deg : Q₀.natDegree = d + 1 := by
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hprod_deg]
  rw [thieleStep_eq_div_algebraMap]
  exact hasExactDegree_of_isCoprime hP₀_ne hQ₀_ne (isCoprime_thieleStep_num_denom ha₁ hpole)
    hP₀_deg hQ₀_deg

/-- Case 2 (`b 0 ≠ 0`) recursive asymptotic coefficients at `∞` for `R₁ = thieleStepInv z₁ a₁ R`.
-/
def thieleCase2Coeff (z₁ a₁ : F) (b : ℕ → F) : ℕ → F
  | 0 => 0
  | 1 => a₁ / b 0 - 1
  | m + 2 => -(b 0)⁻¹ * (b (m + 1) +
      ∑ j : Fin (m + 1),
        thieleCase2Coeff z₁ a₁ b (j.val + 1) *
          (b (m + 2 - (j.val + 1)) - z₁ * b (m + 1 - (j.val + 1))))

@[simp, grind =]
theorem thieleCase2Coeff_zero (z₁ a₁ : F) (b : ℕ → F) :
    thieleCase2Coeff z₁ a₁ b 0 = 0 := by
  rw [thieleCase2Coeff]

@[simp, grind =]
theorem thieleCase2Coeff_one (z₁ a₁ : F) (b : ℕ → F) :
    thieleCase2Coeff z₁ a₁ b 1 = a₁ / b 0 - 1 := by
  rw [thieleCase2Coeff]

private lemma sum_Icc_one_eq_sum_fin_succ (g : ℕ → F) (m : ℕ) :
    (∑ i ∈ Finset.Icc 1 (m + 1), g i) = ∑ j : Fin (m + 1), g (j.val + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ g (j + 1)) (m + 1)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2), Finset.sum_range_succ, ih]

@[simp, grind =]
theorem thieleCase2Coeff_add_two (z₁ a₁ : F) (b : ℕ → F) (m : ℕ) :
    thieleCase2Coeff z₁ a₁ b (m + 2) = -(b 0)⁻¹ * (b (m + 1) +
      ∑ i ∈ Finset.Icc 1 (m + 1),
        thieleCase2Coeff z₁ a₁ b i * (b (m + 2 - i) - z₁ * b (m + 1 - i))) := by
  rw [thieleCase2Coeff, sum_Icc_one_eq_sum_fin_succ]

private lemma sum_Icc_one_eq_sum_range_add (g : ℕ → F) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 (n + 1), g i) =
      (∑ i ∈ Finset.range (n + 1), g i) - g 0 + g (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 2),
      Finset.sum_range_succ g (n + 1), ih]
    ring

/-- **Case 2 asymptotic equivalence at `∞`**: when `a₁ ≠ 0`, `b 0 ≠ 0`, and `R` and `R₁` are
proper with `R = thieleStep z₁ a₁ R₁`, matching `(R.inftySeries).coeff k = b k` for `k ≤ K` is
equivalent to matching `(R₁.inftySeries).coeff m = thieleCase2Coeff z₁ a₁ b m` for `m ≤ K + 1`. -/
theorem coeff_inftySeries_thieleStep_case2_iff {z₁ a₁ : F} {R₁ : RatFunc F}
    (ha₁ : a₁ ≠ 0) (hden : 1 + (X - C z₁) * R₁ ≠ 0)
    (hR : (thieleStep z₁ a₁ R₁).num.degree ≤ (thieleStep z₁ a₁ R₁).denom.degree)
    (hR₁ : R₁.num.degree ≤ R₁.denom.degree)
    {b : ℕ → F} (hb0 : b 0 ≠ 0) (K : ℕ) :
    (∀ k ≤ K, ((thieleStep z₁ a₁ R₁).inftySeries).coeff k = b k) ↔
      (∀ m ≤ K + 1, (R₁.inftySeries).coeff m = thieleCase2Coeff z₁ a₁ b m) := by
  have hps := inftySeries_thieleStep_mul_eq hden hR hR₁
  set f := (thieleStep z₁ a₁ R₁).inftySeries
  set g := R₁.inftySeries
  constructor
  · intro hr m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hmK
      rcases m with _ | _ | n
      · have h0 := coeff_zero_of_thiele_ps_eq hps
        rw [hr 0 (Nat.zero_le _)] at h0
        rw [thieleCase2Coeff_zero]
        exact (mul_eq_zero.mp h0).resolve_left hb0
      · have h1 := coeff_one_of_thiele_ps_eq hps
        have hr₁0 : g.coeff 0 = 0 :=
          (ih 0 (by omega) (by omega)).trans (thieleCase2Coeff_zero z₁ a₁ b)
        rw [hr 0 (Nat.zero_le _), hr₁0] at h1
        rw [thieleCase2Coeff_one, eq_sub_iff_add_eq, eq_div_iff hb0]
        linear_combination h1
      · have h2 := coeff_add_two_of_thiele_ps_eq hps n
        have hr₁0 : g.coeff 0 = 0 :=
          (ih 0 (by omega) (by omega)).trans (thieleCase2Coeff_zero z₁ a₁ b)
        have hsum_Icc :
            (f.coeff 1 - z₁ * f.coeff 0) * g.coeff (n + 1) +
              ∑ i ∈ Finset.range (n + 1),
                (f.coeff (n + 2 - i) - z₁ * f.coeff (n + 1 - i)) * g.coeff i =
            ∑ i ∈ Finset.Icc 1 (n + 1),
              thieleCase2Coeff z₁ a₁ b i * (b (n + 2 - i) - z₁ * b (n + 1 - i)) := by
          rw [sum_Icc_one_eq_sum_range_add (fun i ↦
              thieleCase2Coeff z₁ a₁ b i * (b (n + 2 - i) - z₁ * b (n + 1 - i))) n]
          have htop :
              thieleCase2Coeff z₁ a₁ b (n + 1) *
                  (b (n + 2 - (n + 1)) - z₁ * b (n + 1 - (n + 1))) =
                (f.coeff 1 - z₁ * f.coeff 0) * g.coeff (n + 1) := by
            rw [show n + 2 - (n + 1) = 1 by omega, Nat.sub_self, hr 0 (by omega),
              hr 1 (by omega), ih (n + 1) (by omega) (by omega), mul_comm]
          have hsub :
              ∑ i ∈ Finset.range (n + 1),
                (f.coeff (n + 2 - i) - z₁ * f.coeff (n + 1 - i)) * g.coeff i =
              ∑ i ∈ Finset.range (n + 1),
                thieleCase2Coeff z₁ a₁ b i * (b (n + 2 - i) - z₁ * b (n + 1 - i)) := by
            rw [Finset.sum_range_succ', Finset.sum_range_succ']
            simp only [hr₁0, thieleCase2Coeff_zero, mul_zero, zero_mul, add_zero]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj' := Finset.mem_range.mp hj
            rw [hr (n + 2 - (j + 1)) (by omega), hr (n + 1 - (j + 1)) (by omega),
              ih (j + 1) (by omega) (by omega), mul_comm]
          simp only [thieleCase2Coeff_zero, zero_mul, sub_zero]
          rw [hsub, htop]; ring
        rw [add_assoc (f.coeff (n + 1) + f.coeff 0 * g.coeff (n + 2)), hsum_Icc,
          hr 0 (by omega), hr (n + 1) (by omega)] at h2
        rw [thieleCase2Coeff_add_two]
        refine mul_left_cancel₀ hb0 ?_
        rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hb0, neg_one_mul]
        linear_combination h2
  · intro hr₁ k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hkK
      have hr₁0 : g.coeff 0 = 0 :=
        (hr₁ 0 (Nat.zero_le _)).trans (thieleCase2Coeff_zero z₁ a₁ b)
      have hr₁1 : g.coeff 1 = a₁ / b 0 - 1 :=
        (hr₁ 1 (by omega)).trans (thieleCase2Coeff_one z₁ a₁ b)
      have ha₁_div_ne : a₁ / b 0 ≠ 0 := div_ne_zero ha₁ hb0
      rcases k with _ | n
      · have h1 := coeff_one_of_thiele_ps_eq hps
        rw [hr₁0, hr₁1] at h1
        have hmul : f.coeff 0 * (a₁ / b 0) = a₁ := by linear_combination h1
        exact mul_right_cancel₀ ha₁_div_ne (hmul.trans (mul_div_cancel₀ a₁ hb0).symm)
      · have h2 := coeff_add_two_of_thiele_ps_eq hps n
        have hr0 : f.coeff 0 = b 0 := ih 0 (by omega) (by omega)
        have hrec := hr₁ (n + 2) (by omega)
        rw [thieleCase2Coeff_add_two] at hrec
        have hrec_mul : b (n + 1) +
            ∑ i ∈ Finset.Icc 1 (n + 1),
              thieleCase2Coeff z₁ a₁ b i * (b (n + 2 - i) - z₁ * b (n + 1 - i)) +
            b 0 * g.coeff (n + 2) = 0 := by
          have h' : b 0 * g.coeff (n + 2) = -(b (n + 1) +
              ∑ i ∈ Finset.Icc 1 (n + 1),
                thieleCase2Coeff z₁ a₁ b i * (b (n + 2 - i) - z₁ * b (n + 1 - i))) := by
            rw [hrec, ← mul_assoc, mul_neg, mul_inv_cancel₀ hb0, neg_one_mul]
          linear_combination h'
        have hIcc_r :
            (f.coeff 1 - z₁ * f.coeff 0) * g.coeff (n + 1) +
              ∑ i ∈ Finset.range (n + 1),
                (f.coeff (n + 2 - i) - z₁ * f.coeff (n + 1 - i)) * g.coeff i =
            ∑ i ∈ Finset.Icc 1 (n + 1),
              thieleCase2Coeff z₁ a₁ b i * (f.coeff (n + 2 - i) - z₁ * f.coeff (n + 1 - i)) := by
          rw [sum_Icc_one_eq_sum_range_add (fun i ↦
              thieleCase2Coeff z₁ a₁ b i * (f.coeff (n + 2 - i) - z₁ * f.coeff (n + 1 - i))) n]
          have htop :
              thieleCase2Coeff z₁ a₁ b (n + 1) *
                  (f.coeff (n + 2 - (n + 1)) - z₁ * f.coeff (n + 1 - (n + 1))) =
                (f.coeff 1 - z₁ * f.coeff 0) * g.coeff (n + 1) := by
            rw [show n + 2 - (n + 1) = 1 by omega, Nat.sub_self, hr₁ (n + 1) (by omega),
              mul_comm]
          have hsub :
              ∑ i ∈ Finset.range (n + 1),
                (f.coeff (n + 2 - i) - z₁ * f.coeff (n + 1 - i)) * g.coeff i =
              ∑ i ∈ Finset.range (n + 1),
                thieleCase2Coeff z₁ a₁ b i *
                  (f.coeff (n + 2 - i) - z₁ * f.coeff (n + 1 - i)) := by
            rw [Finset.sum_range_succ', Finset.sum_range_succ']
            simp only [hr₁0, thieleCase2Coeff_zero, mul_zero, zero_mul, add_zero]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj' := Finset.mem_range.mp hj
            rw [hr₁ (j + 1) (by omega), mul_comm]
          simp only [thieleCase2Coeff_zero, zero_mul, sub_zero]
          rw [hsub, htop]; ring
        rw [add_assoc (f.coeff (n + 1) + f.coeff 0 * g.coeff (n + 2)), hIcc_r, hr0] at h2
        have hIcc_split : ∀ h : ℕ → F,
            (∑ i ∈ Finset.Icc 1 (n + 1),
              thieleCase2Coeff z₁ a₁ b i * (h (n + 2 - i) - z₁ * h (n + 1 - i))) =
            (a₁ / b 0 - 1) * (h (n + 1) - z₁ * h n) +
              ∑ i ∈ Finset.Icc 2 (n + 1),
                thieleCase2Coeff z₁ a₁ b i * (h (n + 2 - i) - z₁ * h (n + 1 - i)) := fun h ↦ by
          have hIcc1 : Finset.Icc 1 (n + 1) = Finset.Ico 1 (n + 2) := rfl
          have hIcc2 : Finset.Icc 2 (n + 1) = Finset.Ico 2 (n + 2) := rfl
          rw [hIcc1, hIcc2, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n + 2)]
          simp [thieleCase2Coeff_one]
        rw [hIcc_split (fun m ↦ f.coeff m)] at h2
        rw [hIcc_split b] at hrec_mul
        have htail_eq :
            ∑ i ∈ Finset.Icc 2 (n + 1),
              thieleCase2Coeff z₁ a₁ b i * (f.coeff (n + 2 - i) - z₁ * f.coeff (n + 1 - i)) =
            ∑ i ∈ Finset.Icc 2 (n + 1),
              thieleCase2Coeff z₁ a₁ b i * (b (n + 2 - i) - z₁ * b (n + 1 - i)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' := Finset.mem_Icc.mp hi
          rw [ih (n + 2 - i) (by omega) (by omega), ih (n + 1 - i) (by omega) (by omega)]
        rw [htail_eq, ih n (by omega) (by omega)] at h2
        have hdiff : (f.coeff (n + 1) - b (n + 1)) * (a₁ / b 0) = 0 := by
          linear_combination h2 - hrec_mul
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right ha₁_div_ne)

/-- **Case 2 exact degree propagation**: if `a₁ ≠ 0`, `¬ R₁.HasPoleAt z₁`, `1 ≤ d`, `R₁` has
exact degree `[(d - 1) / d]`, and `(R₁.inftySeries).coeff 1 ≠ -1`, then `thieleStep z₁ a₁ R₁` has
exact degree `[d / d]`. -/
theorem hasExactDegree_thieleStep_of_case2 {z₁ a₁ : F} {R₁ : RatFunc F} {d : ℕ}
    (ha₁ : a₁ ≠ 0) (hpole : ¬ R₁.HasPoleAt z₁) (hd : 1 ≤ d)
    (hdeg₁ : R₁.HasExactDegree (d - 1) d) (hc1 : (R₁.inftySeries).coeff 1 ≠ -1) :
    (thieleStep z₁ a₁ R₁).HasExactDegree d d := by
  rcases hdeg₁ with ⟨hR₁_ne, hP₁_deg, hQ₁_deg⟩
  have hP₁_ne : R₁.num ≠ 0 := num_ne_zero_of_ne_zero hR₁_ne
  set P₀ := Polynomial.C a₁ * R₁.denom
  set Q₀ := R₁.denom + (Polynomial.X - Polynomial.C z₁) * R₁.num
  have hP₀_ne : P₀ ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr ha₁) R₁.denom_ne_zero
  have hP₀_deg : P₀.natDegree = d := by rw [Polynomial.natDegree_C_mul ha₁, hQ₁_deg]
  have hlin_monic : (Polynomial.X - Polynomial.C z₁ : F[X]).Monic := Polynomial.monic_X_sub_C z₁
  have hprod_deg : ((Polynomial.X - Polynomial.C z₁) * R₁.num).natDegree = d := by
    rw [Polynomial.natDegree_mul hlin_monic.ne_zero hP₁_ne, Polynomial.natDegree_X_sub_C, hP₁_deg]
    omega
  have hQ₀_le : Q₀.natDegree ≤ d :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hQ₁_deg.le hprod_deg.le)
  have hQ₁_deg_bot : R₁.denom.degree = (d : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree R₁.denom_ne_zero, hQ₁_deg]
  have hlt₁ : R₁.num.degree < R₁.denom.degree := by
    rw [Polynomial.degree_eq_natDegree hP₁_ne, hP₁_deg, hQ₁_deg_bot]
    exact_mod_cast (by omega : d - 1 < d)
  have hcoeff1 : (R₁.inftySeries).coeff 1 = R₁.num.coeff (d - 1) := by
    rw [coeff_one_inftySeries_of_degree_lt hlt₁, hQ₁_deg, ite_eq_right_iff.mpr (by omega)]
  have hQ₀_coeff_d : Q₀.coeff d = 1 + (R₁.inftySeries).coeff 1 := by
    have hd_sub : d = (d - 1) + 1 := by omega
    have hmul_coeff :
        ((Polynomial.X - Polynomial.C z₁) * R₁.num).coeff d = R₁.num.coeff (d - 1) := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R₁.num.natDegree < d)]
      conv_lhs => rw [hd_sub, Polynomial.coeff_X_mul]
      ring
    have hQ₁_coeff : R₁.denom.coeff d = 1 := by
      rw [← hQ₁_deg, ← Polynomial.leadingCoeff, R₁.monic_denom.leadingCoeff]
    rw [Polynomial.coeff_add, hQ₁_coeff, hmul_coeff, hcoeff1]
  have hQ₀_coeff_ne : Q₀.coeff d ≠ 0 := by
    rw [hQ₀_coeff_d]
    intro h0
    exact hc1 (eq_neg_of_add_eq_zero_right h0)
  have hQ₀_deg : Q₀.natDegree = d :=
    le_antisymm hQ₀_le (Polynomial.le_natDegree_of_ne_zero hQ₀_coeff_ne)
  rw [thieleStep_eq_div_algebraMap]
  exact hasExactDegree_of_isCoprime hP₀_ne
    (thieleDenomPoly_ne_zero (one_add_X_sub_C_mul_ne_zero_of_not_hasPoleAt hpole))
    (isCoprime_thieleStep_num_denom ha₁ hpole) hP₀_deg hQ₀_deg

end InftyRecurrence

end RatFunc
