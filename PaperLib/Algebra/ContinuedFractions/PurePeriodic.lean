module

public import PaperLib.Algebra.ContinuedFractions.QuadraticPeriodic
public import PaperLib.NumberTheory.Real.QuadraticSubfield
public import Mathlib.NumberTheory.NumberField.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Purely Periodic Continued Fractions and Galois's Theorem

Develops the theory of quadratic conjugates and purely periodic regular continued fractions in
`PaperLib`, building on `Real.IsQuadraticIrrational`
(`PaperLib.Algebra.ContinuedFractions.QuadraticPeriodic`) and the complete-quotient /
convergent sequence API (`Dynamics.cfIter`, `Dynamics.cfPartQuot`, `PaperLib.Dynamics.convNum`,
`Dynamics.convDen`) from `PaperLib.Dynamics.Circle.ConvergentError`:

1. **Quadratic conjugate (`Real.IsQuadraticIrrational.conj`)**: canonical second root of any
   nontrivial integer quadratic satisfied by a real quadratic irrational `α`, with Vieta sum and
   product formulas, involutivity, invariance under negation, integer translation, and inversion,
   compatibility with `Dynamics.cfIter`, and identification with `Real.IsRatSqrt.conj`.
2. **Purely periodic continued fractions (`Real.IsPurelyPeriodicWith`, `Real.IsPurelyPeriodic`)**:
   `0`-indexed periodic partial quotients `Dynamics.cfPartQuot α (n + N) = Dynamics.cfPartQuot α n`,
   periodicity of complete quotients (`Dynamics.cfIter α N = α`), Möbius fixed-point relation,
   primitive period `Real.IsPurelyPeriodic.minPeriod` with divisibility, and characterization via
   `GenContFract.infEval`.
3. **Galois's Theorem (`Real.isPurelyPeriodic_iff_gt_one_and_conj_mem_Ioo`)**: a real quadratic
   irrational `α` has a purely periodic regular continued fraction if and only if `α > 1` and its
   quadratic conjugate lies strictly in `(-1, 0)`.

## Main declarations

- **Quadratic conjugate**: `Real.IsQuadraticIrrational.conj`,
  `Real.IsQuadraticIrrational.conj_def`, `Real.IsQuadraticIrrational.conj_eq_neg_div_sub`,
  `Real.IsQuadraticIrrational.add_conj`, `Real.IsQuadraticIrrational.mul_conj`,
  `Real.IsQuadraticIrrational.quad_eq_zero_conj`, `Real.IsQuadraticIrrational.conj_ne_self`,
  `Real.IsQuadraticIrrational.isQuadraticIrrational_conj`,
  `Real.IsQuadraticIrrational.conj_conj`, `Real.IsQuadraticIrrational.conj_neg`,
  `Real.IsQuadraticIrrational.conj_add_intCast`, `Real.IsQuadraticIrrational.conj_sub_intCast`,
  `Real.IsQuadraticIrrational.conj_inv`, `Real.IsQuadraticIrrational.cfIter`,
  `Real.IsQuadraticIrrational.conj_cfIter_step`,
  `Real.IsQuadraticIrrational.conj_eq_ratSqrt_conj`.
- **Complete-quotient Möbius identity and pure periodicity**:
  `Dynamics.cfIter_add`, `Dynamics.cfPartQuot_add`, `Dynamics.self_eq_mobius_cfIter`,
  `Real.IsPurelyPeriodicWith`, `Real.isPurelyPeriodicWith_def`,
  `Real.IsPurelyPeriodic`, `Real.isPurelyPeriodic_def`, `Real.isPurelyPeriodic_iff`,
  `Real.IsPurelyPeriodicWith.one_le_cfPartQuot`, `Real.IsPurelyPeriodicWith.one_lt`,
  `Real.IsPurelyPeriodicWith.cfIter_eq_self`, `Real.isPurelyPeriodicWith_iff_cfIter_eq`,
  `Real.isPurelyPeriodicWith_iff_infEval`, `Real.IsPurelyPeriodicWith.mobius_eq`,
  `Real.IsPurelyPeriodicWith.quad_eq_zero`, `Real.IsPurelyPeriodic.minPeriod`,
  `Real.IsPrimitivePeriod`, `Real.IsPurelyPeriodicWith.minPeriod_dvd`.
- **Galois's theorem and witnesses**:
  `Real.isPurelyPeriodic_iff_gt_one_and_conj_mem_Ioo`,
  `Real.IsPurelyPeriodic.conj_mem_Ioo`, `Real.goldenRatio_isPurelyPeriodicWith_one`,
  `Real.one_add_sqrt_two_isPurelyPeriodicWith_one`, `Real.sqrt_two_not_isPurelyPeriodic`.

## References

* Kevin Calderon, Nikita Kalinin, *Weighted error-sum identities for periodic continued
  fractions and their generalizations*, arXiv:2601.07862 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Topology

/-! ### Complete-Quotient Shift and Möbius Identities -/

namespace Dynamics

open PaperLib.Dynamics

/-- Shifting complete quotients: `cfIter α (m + n) = cfIter (cfIter α m) n`. -/
theorem cfIter_add (α : ℝ) (m n : ℕ) : cfIter α (m + n) = cfIter (cfIter α m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, cfIter_succ, ih, cfIter_succ]

/-- Shifting integer partial quotients: `cfPartQuot α (m + n) = cfPartQuot (cfIter α m) n`. -/
theorem cfPartQuot_add (α : ℝ) (m n : ℕ) :
    cfPartQuot α (m + n) = cfPartQuot (cfIter α m) n := by
  rw [cfPartQuot_def, cfPartQuot_def, cfIter_add]

private lemma cfPartQuotNat_cast_of_irrational {α : ℝ} (hα : Irrational α) (k : ℕ) :
    ((cfPartQuotNat α (k + 1) : ℕ) : ℝ) = (cfPartQuot α (k + 1) : ℝ) := by
  rw [cfPartQuotNat_def, ← Int.cast_natCast,
    Int.toNat_of_nonneg (by linarith [one_le_cfPartQuot_succ hα k])]

/-- Two irrational real numbers with identical integer partial quotients `cfPartQuot` are equal. -/
theorem eq_of_cfPartQuot_eq {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq : ∀ k : ℕ, cfPartQuot α k = cfPartQuot β k) : α = β := by
  have hdig : ∀ k : ℕ, 1 ≤ k →
      GenContFract.cfDigit (Int.fract α) k = GenContFract.cfDigit (Int.fract β) k := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [GenContFract.cfDigit_succ, ← Dynamics.cfPartQuotNat_succ,
      GenContFract.cfDigit_succ, ← Dynamics.cfPartQuotNat_succ,
      cfPartQuotNat_def, cfPartQuotNat_def, heq (m + 1)]
  have hfl : ⌊α⌋ = ⌊β⌋ := by simpa [cfPartQuot_zero] using heq 0
  rw [← GenContFract.infEvalInt_floor_cfDigit_fract_eq hα,
    ← GenContFract.infEvalInt_floor_cfDigit_fract_eq hβ, hfl]
  exact GenContFract.infEvalInt_congr_pos ⌊β⌋ hdig

/-- For every irrational `α : ℝ` and `n : ℕ`,
`α = (α_{n+1} * p_n + p_{n-1}) / (α_{n+1} * q_n + q_{n-1})`. -/
theorem self_eq_mobius_cfIter {α : ℝ} (hα : Irrational α) (n : ℕ) :
    α = (cfIter α (n + 1) * (convNum α n : ℝ) + (convNumPred α n : ℝ)) /
      (cfIter α (n + 1) * (convDen α n : ℝ) + (convDenPred α n : ℝ)) := by
  have hden_pos : ∀ k : ℕ,
      0 < cfIter α (k + 1) * (convDen α k : ℝ) + (convDenPred α k : ℝ) := fun k ↦ by
    have h1 : 0 < cfIter α (k + 1) := zero_lt_one.trans (one_lt_cfIter_succ hα k)
    have h2 : (0 : ℝ) < convDen α k := by exact_mod_cast one_le_convDen hα k
    positivity
  induction n with
  | zero =>
    have hfr : Int.fract α ≠ 0 := fun h0 ↦
      hα ⟨⌊α⌋, by push_cast; linarith [Int.floor_add_fract α]⟩
    have hden : cfIter α 1 ≠ 0 := by rw [cfIter_succ, cfIter_zero]; exact inv_ne_zero hfr
    rw [convNum_zero, convNumPred_zero, convDen_zero, convDenPred_zero, cfPartQuot_zero]
    push_cast
    rw [cfIter_succ, cfIter_zero]
    have hf : (⌊α⌋ : ℝ) + Int.fract α = α := Int.floor_add_fract α
    field_simp [hden, hfr]
    linarith
  | succ n ih =>
    have hstep : cfIter α (n + 1) = (cfPartQuot α (n + 1) : ℝ) + (cfIter α (n + 2))⁻¹ := by
      have h2 : cfIter α (n + 2) = (Int.fract (cfIter α (n + 1)))⁻¹ := cfIter_succ α (n + 1)
      rw [h2, inv_inv, cfPartQuot_def]
      exact (Int.floor_add_fract _).symm
    have h2_ne : cfIter α (n + 2) ≠ 0 := (zero_lt_one.trans (one_lt_cfIter_succ hα (n + 1))).ne'
    have hnum_rec : (convNum α (n + 1) : ℝ) =
        (cfPartQuot α (n + 1) : ℝ) * (convNum α n : ℝ) + (convNumPred α n : ℝ) := by
      exact_mod_cast convNum_succ_eq α n
    have hden_rec : (convDen α (n + 1) : ℝ) =
        (cfPartQuot α (n + 1) : ℝ) * (convDen α n : ℝ) + (convDenPred α n : ℝ) := by
      rw [convDen_succ_eq]; push_cast
      rw [cfPartQuotNat_cast_of_irrational hα n]
    have hq_prev := hden_pos n
    have hq_cur := hden_pos (n + 1)
    have hmob : (cfIter α (n + 1) * (convNum α n : ℝ) + (convNumPred α n : ℝ)) /
        (cfIter α (n + 1) * (convDen α n : ℝ) + (convDenPred α n : ℝ)) =
        (cfIter α (n + 2) * (convNum α (n + 1) : ℝ) + (convNumPred α (n + 1) : ℝ)) /
        (cfIter α (n + 2) * (convDen α (n + 1) : ℝ) + (convDenPred α (n + 1) : ℝ)) := by
      rw [convNumPred_succ, convDenPred_succ]
      have hnum1 : cfIter α (n + 1) * (convNum α n : ℝ) + (convNumPred α n : ℝ) =
          (convNum α (n + 1) : ℝ) + (cfIter α (n + 2))⁻¹ * (convNum α n : ℝ) := by
        rw [hstep, add_mul, hnum_rec]; ring
      have hden1 : cfIter α (n + 1) * (convDen α n : ℝ) + (convDenPred α n : ℝ) =
          (convDen α (n + 1) : ℝ) + (cfIter α (n + 2))⁻¹ * (convDen α n : ℝ) := by
        rw [hstep, add_mul, hden_rec]; ring
      have hq_prev' :
          0 < (convDen α (n + 1) : ℝ) + (cfIter α (n + 2))⁻¹ * (convDen α n : ℝ) := by
        rw [← hden1]; exact hq_prev
      have hq_cur' :
          0 < cfIter α (n + 2) * (convDen α (n + 1) : ℝ) + (convDen α n : ℝ) := by
        simpa [convDenPred_succ] using hq_cur
      rw [hnum1, hden1, div_eq_div_iff hq_prev'.ne' hq_cur'.ne']
      field_simp [h2_ne]
    exact ih.trans hmob

end Dynamics

/-! ### Quadratic Conjugate and Pure Periodicity -/

namespace Real

section QuadraticConjugate

/-- The **quadratic conjugate** `ᾱ` of a real quadratic irrational `h : IsQuadraticIrrational α`,
defined as `-(b : ℝ) / a - α` for an integer quadratic `a α² + b α + c = 0` (`a ≠ 0`) and shown
below to be independent of the chosen quadratic equation. -/
noncomputable def IsQuadraticIrrational.conj {α : ℝ} (h : IsQuadraticIrrational α) : ℝ :=
  -(h.2.choose_spec.choose : ℝ) / (h.2.choose : ℝ) - α

/-- Definitional formula for `Real.IsQuadraticIrrational.conj`. -/
theorem IsQuadraticIrrational.conj_def {α : ℝ} (h : IsQuadraticIrrational α) :
    h.conj = -(h.2.choose_spec.choose : ℝ) / (h.2.choose : ℝ) - α := rfl

private lemma quad_coeffs_unique_ratio {α : ℝ} (hα : Irrational α) {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (ha₁ : a₁ ≠ 0) (heq₁ : (a₁ : ℝ) * α ^ 2 + b₁ * α + c₁ = 0)
    (ha₂ : a₂ ≠ 0) (heq₂ : (a₂ : ℝ) * α ^ 2 + b₂ * α + c₂ = 0) :
    (b₁ : ℝ) / a₁ = (b₂ : ℝ) / a₂ ∧ (c₁ : ℝ) / a₁ = (c₂ : ℝ) / a₂ := by
  have ha₁R : (a₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha₁
  have ha₂R : (a₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha₂
  have hlin : ((a₂ * b₁ - a₁ * b₂ : ℤ) : ℝ) * α + ((a₂ * c₁ - a₁ * c₂ : ℤ) : ℝ) = 0 := by
    push_cast
    linear_combination (a₂ : ℝ) * heq₁ - (a₁ : ℝ) * heq₂
  have hb : a₂ * b₁ - a₁ * b₂ = 0 := by
    by_contra hne
    have h0 : (a₂ : ℝ) * b₁ - a₁ * b₂ ≠ 0 := by exact_mod_cast hne
    push_cast at hlin
    exact hα ⟨-(a₂ * c₁ - a₁ * c₂ : ℚ) / (a₂ * b₁ - a₁ * b₂), by
      push_cast; field_simp [h0]; linarith⟩
  have hc : (a₂ : ℝ) * c₁ - a₁ * c₂ = 0 := by
    have : ((a₂ * b₁ - a₁ * b₂ : ℤ) : ℝ) = 0 := by exact_mod_cast hb
    rw [this, zero_mul, zero_add] at hlin
    push_cast at hlin
    exact hlin
  have hbR : (a₂ : ℝ) * b₁ - (a₁ : ℝ) * b₂ = 0 := by exact_mod_cast hb
  refine ⟨?_, ?_⟩
  · field_simp [ha₁R, ha₂R]; linarith
  · field_simp [ha₁R, ha₂R]; linarith

/-- **Canonical formula for the quadratic conjugate**: for *any* integer quadratic
`a α² + b α + c = 0` (`a ≠ 0`), `h.conj = -(b : ℝ) / a - α`. -/
theorem IsQuadraticIrrational.conj_eq_neg_div_sub {α : ℝ} (h : IsQuadraticIrrational α)
    {a b c : ℤ} (ha : a ≠ 0) (heq : (a : ℝ) * α ^ 2 + b * α + c = 0) :
    h.conj = -(b : ℝ) / a - α := by
  have hspec := h.2.choose_spec.choose_spec
  obtain ⟨hb, _⟩ := quad_coeffs_unique_ratio h.irrational hspec.choose_spec.1
    hspec.choose_spec.2 ha heq
  rw [conj_def, neg_div, neg_div, hb]

/-- Congruence of `IsQuadraticIrrational.conj` under equality of real values. -/
theorem IsQuadraticIrrational.conj_eq_of_eq {α β : ℝ} (hα : IsQuadraticIrrational α)
    (hβ : IsQuadraticIrrational β) (heq : α = β) : hα.conj = hβ.conj := by
  subst heq; rfl

/-- Vieta sum relation `α + h.conj = -(b : ℝ) / a` for any integer quadratic satisfied by `α`. -/
theorem IsQuadraticIrrational.add_conj {α : ℝ} (h : IsQuadraticIrrational α)
    {a b c : ℤ} (ha : a ≠ 0) (heq : (a : ℝ) * α ^ 2 + b * α + c = 0) :
    α + h.conj = -(b : ℝ) / a := by
  rw [h.conj_eq_neg_div_sub ha heq]; ring

/-- Vieta product relation `α * h.conj = (c : ℝ) / a` for any integer quadratic satisfied by `α`. -/
theorem IsQuadraticIrrational.mul_conj {α : ℝ} (h : IsQuadraticIrrational α)
    {a b c : ℤ} (ha : a ≠ 0) (heq : (a : ℝ) * α ^ 2 + b * α + c = 0) :
    α * h.conj = (c : ℝ) / a := by
  have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  rw [h.conj_eq_neg_div_sub ha heq]
  field_simp [haR]; linear_combination -heq

/-- The conjugate `h.conj` satisfies every integer quadratic equation satisfied by `α`. -/
theorem IsQuadraticIrrational.quad_eq_zero_conj {α : ℝ} (h : IsQuadraticIrrational α)
    {a b c : ℤ} (ha : a ≠ 0) (heq : (a : ℝ) * α ^ 2 + b * α + c = 0) :
    (a : ℝ) * h.conj ^ 2 + b * h.conj + c = 0 := by
  have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  rw [h.conj_eq_neg_div_sub ha heq]
  field_simp [haR]; linear_combination (a : ℝ) * heq

/-- A quadratic irrational is never equal to its conjugate. -/
theorem IsQuadraticIrrational.conj_ne_self {α : ℝ} (h : IsQuadraticIrrational α) :
    h.conj ≠ α := by
  obtain ⟨a, b, c, ha, heq⟩ := h.2
  have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  intro heq_c
  have hsum := h.add_conj ha heq
  rw [heq_c] at hsum
  have hsum' : 2 * (a : ℝ) * α = -b := by field_simp [haR] at hsum; linarith
  exact h.irrational ⟨-(b : ℚ) / (2 * a), by push_cast; field_simp [haR]; linarith⟩

/-- The quadratic conjugate of a quadratic irrational is quadratic irrational. -/
theorem IsQuadraticIrrational.isQuadraticIrrational_conj {α : ℝ} (h : IsQuadraticIrrational α) :
    IsQuadraticIrrational h.conj := by
  obtain ⟨a, b, c, ha, heq⟩ := h.2
  refine ⟨fun ⟨q, hq⟩ ↦ h.irrational ⟨-(b : ℚ) / a - q, ?_⟩, a, b, c, ha,
    h.quad_eq_zero_conj ha heq⟩
  push_cast; rw [hq, h.conj_eq_neg_div_sub ha heq]; ring

/-- Double conjugation returns `α`. -/
theorem IsQuadraticIrrational.conj_conj {α : ℝ} (h : IsQuadraticIrrational α) :
    h.isQuadraticIrrational_conj.conj = α := by
  obtain ⟨a, b, c, ha, heq⟩ := h.2
  rw [h.isQuadraticIrrational_conj.conj_eq_neg_div_sub ha (h.quad_eq_zero_conj ha heq),
    h.conj_eq_neg_div_sub ha heq]
  ring

/-- Conjugation commutes with negation. -/
theorem IsQuadraticIrrational.conj_neg {α : ℝ} (h : IsQuadraticIrrational α) :
    h.neg.conj = -h.conj := by
  obtain ⟨a, b, c, ha, heq⟩ := h.2
  have heqn : (a : ℝ) * (-α) ^ 2 + (-b : ℤ) * (-α) + c = 0 := by push_cast; linear_combination heq
  rw [h.neg.conj_eq_neg_div_sub ha heqn, h.conj_eq_neg_div_sub ha heq]
  push_cast; ring

/-- Conjugation commutes with integer translation. -/
theorem IsQuadraticIrrational.conj_add_intCast {α : ℝ} (h : IsQuadraticIrrational α) (m : ℤ) :
    (h.add_intCast m).conj = h.conj + m := by
  obtain ⟨a, b, c, ha, heq⟩ := h.2
  have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have heqm : (a : ℝ) * (α + m) ^ 2 + ((b - 2 * a * m : ℤ) : ℝ) * (α + m) +
      ((a * m ^ 2 - b * m + c : ℤ) : ℝ) = 0 := by push_cast; linear_combination heq
  rw [(h.add_intCast m).conj_eq_neg_div_sub ha heqm, h.conj_eq_neg_div_sub ha heq]
  push_cast; field_simp [haR]; ring

/-- Conjugation commutes with integer subtraction. -/
theorem IsQuadraticIrrational.conj_sub_intCast {α : ℝ} (h : IsQuadraticIrrational α) (m : ℤ) :
    (h.sub_intCast m).conj = h.conj - m := by
  have heq : (h.sub_intCast m).conj = (h.add_intCast (-m)).conj :=
    IsQuadraticIrrational.conj_eq_of_eq _ _ (by push_cast; ring)
  rw [heq, h.conj_add_intCast (-m)]
  push_cast; ring

/-- Conjugation commutes with multiplicative inversion. -/
theorem IsQuadraticIrrational.conj_inv {α : ℝ} (h : IsQuadraticIrrational α) :
    h.inv.conj = h.conj⁻¹ := by
  obtain ⟨a, b, c, ha, heq⟩ := h.2
  have hc : c ≠ 0 := by
    rintro rfl
    have hlin : (a : ℝ) * α + b = 0 :=
      (mul_eq_zero.mp (by linear_combination heq : α * ((a : ℝ) * α + b) = 0)).resolve_left
        h.ne_zero
    exact h.irrational ⟨-(b : ℚ) / a, by push_cast; field_simp [Int.cast_ne_zero.mpr ha]; linarith⟩
  have heqi : (c : ℝ) * (α⁻¹) ^ 2 + b * α⁻¹ + a = 0 := by
    field_simp [h.ne_zero]; linear_combination heq
  have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hconj_ne : h.conj ≠ 0 := h.isQuadraticIrrational_conj.ne_zero
  rw [h.inv.conj_eq_neg_div_sub hc heqi]
  have hsum := h.add_conj ha heq
  have hprod := h.mul_conj ha heq
  have h1 : (c : ℝ) = α * h.conj * a := by
    rw [hprod, div_mul_cancel₀ _ (Int.cast_ne_zero.mpr ha)]
  have h2 : (b : ℝ) = -(α + h.conj) * a := by
    have h2' : (α + h.conj) * a = -b := by
      rw [hsum, div_mul_cancel₀ _ (Int.cast_ne_zero.mpr ha)]
    linarith
  have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  field_simp [hcR, hconj_ne, h.ne_zero]
  rw [h1, h2]; ring

/-- Every complete quotient `Dynamics.cfIter α k` of a quadratic irrational is quadratic irrational.
-/
theorem IsQuadraticIrrational.cfIter {α : ℝ} (h : IsQuadraticIrrational α) (k : ℕ) :
    IsQuadraticIrrational (Dynamics.cfIter α k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Dynamics.cfIter_succ, Int.fract]
    exact (ih.sub_intCast _).inv

/-- Conjugation step along complete quotients:
`(h.cfIter (k + 1)).conj = 1 / ((h.cfIter k).conj - cfPartQuot α k)`. -/
theorem IsQuadraticIrrational.conj_cfIter_step {α : ℝ} (h : IsQuadraticIrrational α) (k : ℕ) :
    (h.cfIter (k + 1)).conj = 1 / ((h.cfIter k).conj - (Dynamics.cfPartQuot α k : ℝ)) := by
  have h1 : (h.cfIter (k + 1)).conj =
      ((h.cfIter k).sub_intCast (Dynamics.cfPartQuot α k)).inv.conj :=
    IsQuadraticIrrational.conj_eq_of_eq _ _ (by rw [Dynamics.cfIter_succ, Int.fract]; rfl)
  rw [h1, ((h.cfIter k).sub_intCast (Dynamics.cfPartQuot α k)).conj_inv,
    (h.cfIter k).conj_sub_intCast, one_div]

/-- Compatibility with `Real.IsRatSqrt.conj`: if `¬ IsSquare d` and `hx : IsRatSqrt d α` has
nonzero square-root coordinate `hx.sqrtPart ≠ 0`, then `α` is quadratic irrational and its
conjugate agrees with `hx.conj`. -/
theorem IsQuadraticIrrational.conj_eq_ratSqrt_conj {d : ℕ} (hd : ¬ IsSquare d) {α : ℝ}
    (hx : IsRatSqrt d α) (hsq : hx.sqrtPart ≠ 0) :
    ∃ h : IsQuadraticIrrational α, h.conj = hx.conj := by
  have hirr : Irrational α := (hx.irrational_iff hd).mpr hsq
  let a : ℚ := hx.ratPart
  let b : ℚ := hx.sqrtPart
  let A : ℤ := (a.den : ℤ) ^ 2 * (b.den : ℤ) ^ 2
  let B : ℤ := -2 * a.num * (a.den : ℤ) * (b.den : ℤ) ^ 2
  let C : ℤ := a.num ^ 2 * (b.den : ℤ) ^ 2 - (d : ℤ) * (a.den : ℤ) ^ 2 * b.num ^ 2
  have hA : A ≠ 0 := by
    have ha0 : (a.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr a.pos.ne'
    have hb0 : (b.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr b.pos.ne'
    positivity
  have hα_eq : α = (a : ℝ) + (b : ℝ) * √(d : ℝ) := hx.ratPart_add_sqrtPart_mul_sqrt.symm
  have hquad : (A : ℝ) * α ^ 2 + B * α + C = 0 := by
    have haR : (a : ℝ) = (a.num : ℝ) / a.den := by exact_mod_cast (Rat.num_div_den a).symm
    have hbR : (b : ℝ) = (b.num : ℝ) / b.den := by exact_mod_cast (Rat.num_div_den b).symm
    have hsq_d : √(d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt d.cast_nonneg
    have hdiff_sq : (α - (a : ℝ)) ^ 2 = (b : ℝ) ^ 2 * (d : ℝ) := by
      rw [hα_eq]; ring_nf; rw [hsq_d]
    have ha_ne : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
    have hb_ne : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.pos.ne'
    rw [haR, hbR] at hdiff_sq
    dsimp only [A, B, C]; push_cast
    have hcleared := congrArg (· * ((a.den : ℝ) ^ 2 * (b.den : ℝ) ^ 2)) hdiff_sq
    field_simp [ha_ne, hb_ne] at hcleared
    linear_combination hcleared
  have hqi : IsQuadraticIrrational α := ⟨hirr, A, B, C, hA, hquad⟩
  refine ⟨hqi, ?_⟩
  have hAR : (A : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA
  have ha_ne : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
  have hb_ne : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.pos.ne'
  have haR : (hx.ratPart : ℝ) = (a.num : ℝ) / a.den := by
    exact_mod_cast (Rat.num_div_den a).symm
  have hbR : (hx.sqrtPart : ℝ) = (b.num : ℝ) / b.den := by
    exact_mod_cast (Rat.num_div_den b).symm
  have hlhs : hqi.conj =
      -(B : ℝ) / A - ((a.num : ℝ) / a.den + ((b.num : ℝ) / b.den) * √(d : ℝ)) := by
    rw [hqi.conj_eq_neg_div_sub hA hquad, hα_eq]
    rw [show (a : ℝ) = (a.num : ℝ) / a.den from haR,
      show (b : ℝ) = (b.num : ℝ) / b.den from hbR]
  rw [hlhs, hx.conj_def, haR, hbR]
  dsimp only [A, B]; push_cast
  field_simp [hAR, ha_ne, hb_ne]; ring

end QuadraticConjugate

/-! ### Purely Periodic Continued Fractions -/

section PurelyPeriodic

/-- Predicate asserting that `α : ℝ` is irrational and has a purely `N`-periodic regular continued
fraction (`1 ≤ N` and `cfPartQuot α (n + N) = cfPartQuot α n` for all `n : ℕ`). -/
def IsPurelyPeriodicWith (α : ℝ) (N : ℕ) : Prop :=
  Irrational α ∧ 1 ≤ N ∧ ∀ n : ℕ, Dynamics.cfPartQuot α (n + N) = Dynamics.cfPartQuot α n

/-- Definitional characterization of `Real.IsPurelyPeriodicWith`. -/
theorem isPurelyPeriodicWith_def (α : ℝ) (N : ℕ) :
    IsPurelyPeriodicWith α N ↔
      Irrational α ∧ 1 ≤ N ∧ ∀ n : ℕ, Dynamics.cfPartQuot α (n + N) = Dynamics.cfPartQuot α n :=
  Iff.rfl

/-- Predicate asserting that `α : ℝ` has a purely periodic regular continued fraction. -/
def IsPurelyPeriodic (α : ℝ) : Prop := ∃ N : ℕ, IsPurelyPeriodicWith α N

/-- Definitional characterization of `Real.IsPurelyPeriodic`. -/
theorem isPurelyPeriodic_def (α : ℝ) :
    IsPurelyPeriodic α ↔ ∃ N : ℕ, IsPurelyPeriodicWith α N := Iff.rfl

@[simp, grind =]
theorem isPurelyPeriodic_iff (α : ℝ) :
    IsPurelyPeriodic α ↔ ∃ N : ℕ, IsPurelyPeriodicWith α N := Iff.rfl

/-- A purely periodic continued fraction is irrational. -/
theorem IsPurelyPeriodicWith.irrational {α : ℝ} {N : ℕ} (h : IsPurelyPeriodicWith α N) :
    Irrational α := h.1

/-- The pure period length `N` is at least `1`. -/
theorem IsPurelyPeriodicWith.period_pos {α : ℝ} {N : ℕ} (h : IsPurelyPeriodicWith α N) :
    1 ≤ N := h.2.1

/-- Periodicity shift for a single period: `cfPartQuot α (n + N) = cfPartQuot α n`. -/
theorem IsPurelyPeriodicWith.period_eq {α : ℝ} {N : ℕ} (h : IsPurelyPeriodicWith α N) (n : ℕ) :
    Dynamics.cfPartQuot α (n + N) = Dynamics.cfPartQuot α n := h.2.2 n

/-- Periodicity shift for multiple periods: `cfPartQuot α (n + m * N) = cfPartQuot α n`. -/
theorem IsPurelyPeriodicWith.add_mul {α : ℝ} {N : ℕ} (h : IsPurelyPeriodicWith α N)
    (m n : ℕ) : Dynamics.cfPartQuot α (n + m * N) = Dynamics.cfPartQuot α n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.add_mul, one_mul, ← Nat.add_assoc, h.period_eq, ih]

/-- Every partial quotient `Dynamics.cfPartQuot α n` (`n ≥ 0`) of a purely periodic continued
fraction is at least `1`. -/
theorem IsPurelyPeriodicWith.one_le_cfPartQuot {α : ℝ} {N : ℕ}
    (h : IsPurelyPeriodicWith α N) (n : ℕ) : 1 ≤ Dynamics.cfPartQuot α n := by
  rw [← h.period_eq n]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by have := h.period_pos; omega : 1 ≤ n + N)
  rw [hk]
  exact Dynamics.one_le_cfPartQuot_succ h.irrational k

/-- Every purely periodic continued fraction strictly exceeds `1`. -/
theorem IsPurelyPeriodicWith.one_lt {α : ℝ} {N : ℕ} (h : IsPurelyPeriodicWith α N) : 1 < α := by
  have h0 : 1 ≤ ⌊α⌋ := by simpa [Dynamics.cfPartQuot_zero] using h.one_le_cfPartQuot 0
  have hfr_pos : 0 < Int.fract α :=
    lt_of_le_of_ne (Int.fract_nonneg α) fun h0' ↦
      h.irrational ⟨⌊α⌋, by push_cast; linarith [Int.floor_add_fract α]⟩
  have := Int.floor_add_fract α
  have h0R : (1 : ℝ) ≤ ⌊α⌋ := by exact_mod_cast h0
  linarith

/-- For `IsPurelyPeriodicWith α N`, the `N`-th complete quotient equals `α`. -/
theorem IsPurelyPeriodicWith.cfIter_eq_self {α : ℝ} {N : ℕ}
    (h : IsPurelyPeriodicWith α N) : Dynamics.cfIter α N = α := by
  refine Dynamics.eq_of_cfPartQuot_eq (Dynamics.irrational_cfIter h.irrational N) h.irrational
    fun k ↦ ?_
  rw [← Dynamics.cfPartQuot_add α N k, Nat.add_comm N k]
  exact h.period_eq k

/-- For `IsPurelyPeriodicWith α N`, complete quotients are `N`-periodic for all `n : ℕ`. -/
theorem IsPurelyPeriodicWith.cfIter_add_period {α : ℝ} {N : ℕ}
    (h : IsPurelyPeriodicWith α N) (n : ℕ) : Dynamics.cfIter α (n + N) = Dynamics.cfIter α n := by
  rw [Nat.add_comm n N, Dynamics.cfIter_add, h.cfIter_eq_self]

/-- Characterization of pure periodicity by `Dynamics.cfIter α N = α`. -/
theorem isPurelyPeriodicWith_iff_cfIter_eq {α : ℝ} (hα : Irrational α) {N : ℕ} (hN : 1 ≤ N) :
    IsPurelyPeriodicWith α N ↔ Dynamics.cfIter α N = α := by
  refine ⟨IsPurelyPeriodicWith.cfIter_eq_self, fun heq ↦ ⟨hα, hN, fun n ↦ ?_⟩⟩
  rw [Nat.add_comm n N, Dynamics.cfPartQuot_add, heq]

/-- Characterization of pure periodicity via infinite evaluation `GenContFract.infEval` of a
periodic positive integer sequence. -/
theorem isPurelyPeriodicWith_iff_infEval {α : ℝ} {N : ℕ} :
    IsPurelyPeriodicWith α N ↔
      1 ≤ N ∧ ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ (∀ n, a (n + N) = a n) ∧
        α = GenContFract.infEval a := by
  constructor
  · intro h
    refine ⟨h.period_pos, fun n ↦ Dynamics.cfPartQuotNat α n, fun n ↦ ?_, fun n ↦ ?_, ?_⟩
    · dsimp only
      have := h.one_le_cfPartQuot n
      rw [Dynamics.cfPartQuotNat_def]; omega
    · dsimp only
      rw [Dynamics.cfPartQuotNat_def, Dynamics.cfPartQuotNat_def, h.period_eq]
    · have hfl : (Dynamics.cfPartQuotNat α 0 : ℤ) = ⌊α⌋ := by
        rw [Dynamics.cfPartQuotNat_zero]
        exact Int.toNat_of_nonneg
          (le_trans zero_le_one (by simpa [Dynamics.cfPartQuot_zero] using h.one_le_cfPartQuot 0))
      rw [GenContFract.infEval_def, hfl]
      change α = GenContFract.infEvalInt ⌊α⌋ (Dynamics.cfPartQuotNat α)
      calc α = GenContFract.infEvalInt ⌊α⌋ (GenContFract.cfDigit (Int.fract α)) :=
            (GenContFract.infEvalInt_floor_cfDigit_fract_eq h.irrational).symm
        _ = GenContFract.infEvalInt ⌊α⌋ (Dynamics.cfPartQuotNat α) := by
            refine GenContFract.infEvalInt_congr_pos ⌊α⌋ fun k hk ↦ ?_
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
            exact (GenContFract.cfDigit_succ (Int.fract α) m).trans
              (Dynamics.cfPartQuotNat_succ α m).symm
  · rintro ⟨hN, a, hpos, hper, rfl⟩
    have ha1 : ∀ i, 1 ≤ i → 1 ≤ a i := fun i _ ↦ hpos i
    have hirr : Irrational (GenContFract.infEval a) := GenContFract.irrational_infEval ha1
    refine ⟨hirr, hN, fun n ↦ ?_⟩
    have hdig : ∀ k : ℕ, Dynamics.cfPartQuot (GenContFract.infEval a) k = (a k : ℤ) := by
      intro k
      cases k with
      | zero =>
        rw [Dynamics.cfPartQuot_zero, GenContFract.infEval_def, GenContFract.infEvalInt_eq_add]
        · exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith [GenContFract.infEvalInt_zero_pos ha1],
            by push_cast; linarith [GenContFract.infEvalInt_zero_lt_one ha1]⟩
        · exact ha1
      | succ k =>
        have hfl_eq : Int.fract (GenContFract.infEval a) = GenContFract.infEvalInt 0 a := by
          rw [GenContFract.infEval_def, GenContFract.infEvalInt_eq_add _ ha1, Int.fract_intCast_add]
          exact Int.fract_eq_self.mpr
            ⟨(GenContFract.infEvalInt_zero_pos ha1).le, GenContFract.infEvalInt_zero_lt_one ha1⟩
        have hnat : Dynamics.cfPartQuotNat (GenContFract.infEval a) (k + 1) = a (k + 1) := by
          rw [Dynamics.cfPartQuotNat_succ, hfl_eq, ← GenContFract.cfDigit_succ]
          exact GenContFract.cfDigit_infEvalInt_zero ha1 (by omega)
        rw [Dynamics.cfPartQuotNat_def] at hnat
        have hle := Dynamics.one_le_cfPartQuot_succ hirr k
        omega
    rw [hdig, hdig, hper]

/-- **Möbius fixed-point identity** for purely `N`-periodic continued fractions:
`α = (p_{N-1} α + p_{N-2}) / (q_{N-1} α + q_{N-2})`. -/
theorem IsPurelyPeriodicWith.mobius_eq {α : ℝ} {N : ℕ} (h : IsPurelyPeriodicWith α N) :
    α = (α * (PaperLib.Dynamics.convNumPred α N : ℝ) +
          (PaperLib.Dynamics.convNumPred α (N - 1) : ℝ)) /
      (α * (Dynamics.convDenPred α N : ℝ) + (Dynamics.convDenPred α (N - 1) : ℝ)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h.period_pos
  have hmob := Dynamics.self_eq_mobius_cfIter h.irrational m
  rw [show m + 1 = N by omega, h.cfIter_eq_self] at hmob
  rw [show N = m + 1 by omega, show m + 1 - 1 = m by omega,
    PaperLib.Dynamics.convNumPred_succ, Dynamics.convDenPred_succ]
  exact hmob

/-- **Characteristic quadratic equation** for a purely `N`-periodic continued fraction:
`q_{N-1} α² + (q_{N-2} - p_{N-1}) α - p_{N-2} = 0`. -/
theorem IsPurelyPeriodicWith.quad_eq_zero {α : ℝ} {N : ℕ} (h : IsPurelyPeriodicWith α N) :
    (Dynamics.convDenPred α N : ℝ) * α ^ 2 +
        ((Dynamics.convDenPred α (N - 1) : ℤ) - PaperLib.Dynamics.convNumPred α N : ℝ) * α -
        (PaperLib.Dynamics.convNumPred α (N - 1) : ℝ) = 0 := by
  have hq : 1 ≤ Dynamics.convDenPred α N := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h.period_pos
    rw [hm, Dynamics.convDenPred_succ]
    exact Dynamics.one_le_convDen h.irrational m
  have hden_pos : 0 < α * (Dynamics.convDenPred α N : ℝ) +
      (Dynamics.convDenPred α (N - 1) : ℝ) := by
    have hα : 1 < α := h.one_lt
    have hq1 : (1 : ℝ) ≤ Dynamics.convDenPred α N := by exact_mod_cast hq
    have hq2 : (0 : ℝ) ≤ Dynamics.convDenPred α (N - 1) := Nat.cast_nonneg _
    positivity
  have hcross := congrArg (· * (α * (Dynamics.convDenPred α N : ℝ) +
      (Dynamics.convDenPred α (N - 1) : ℝ))) h.mobius_eq
  rw [div_mul_cancel₀ _ hden_pos.ne'] at hcross
  linear_combination hcross

/-- Every purely periodic continued fraction is a real quadratic irrational. -/
theorem IsPurelyPeriodic.isQuadraticIrrational {α : ℝ} (h : IsPurelyPeriodic α) :
    IsQuadraticIrrational α := by
  obtain ⟨N, hN⟩ := h
  refine ⟨hN.irrational, (Dynamics.convDenPred α N : ℤ),
    (Dynamics.convDenPred α (N - 1) : ℤ) - PaperLib.Dynamics.convNumPred α N,
    -PaperLib.Dynamics.convNumPred α (N - 1), ?_, ?_⟩
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hN.period_pos
    rw [hm, Dynamics.convDenPred_succ]
    exact_mod_cast Nat.ne_of_gt (Dynamics.one_le_convDen hN.irrational m)
  · push_cast
    linear_combination hN.quad_eq_zero

/-- Primitive (minimal positive) period of a purely periodic continued fraction `α`. -/
noncomputable def IsPurelyPeriodic.minPeriod {α : ℝ} (h : IsPurelyPeriodic α) : ℕ := by
  classical exact Nat.find h

/-- The primitive period `h.minPeriod` is at least `1`. -/
theorem IsPurelyPeriodic.minPeriod_pos {α : ℝ} (h : IsPurelyPeriodic α) : 1 ≤ h.minPeriod := by
  classical exact (Nat.find_spec h).period_pos

/-- `α` is purely `h.minPeriod`-periodic. -/
theorem IsPurelyPeriodic.isPurelyPeriodicWith_minPeriod {α : ℝ} (h : IsPurelyPeriodic α) :
    IsPurelyPeriodicWith α h.minPeriod := by
  classical exact Nat.find_spec h

/-- Predicate asserting that `N` is the primitive (minimal positive) pure period of `α`. -/
def IsPrimitivePeriod (α : ℝ) (N : ℕ) : Prop :=
  IsPurelyPeriodicWith α N ∧ ∀ M, IsPurelyPeriodicWith α M → N ≤ M

/-- Definitional characterization of `Real.IsPrimitivePeriod`. -/
theorem isPrimitivePeriod_def (α : ℝ) (N : ℕ) :
    IsPrimitivePeriod α N ↔ IsPurelyPeriodicWith α N ∧ ∀ M, IsPurelyPeriodicWith α M → N ≤ M :=
  Iff.rfl

/-- The minimal period `h.minPeriod` satisfies `Real.IsPrimitivePeriod α h.minPeriod`. -/
theorem IsPurelyPeriodic.isPrimitivePeriod_minPeriod {α : ℝ} (h : IsPurelyPeriodic α) :
    IsPrimitivePeriod α h.minPeriod := by
  classical
  refine ⟨Nat.find_spec h, fun M hM ↦ Nat.find_min' h hM⟩

private lemma periodic_sub_period {f : ℕ → ℤ} {a b : ℕ} (ha : ∀ n, f (n + a) = f n)
    (hb : ∀ n, f (n + b) = f n) (hab : a ≤ b) : ∀ n, f (n + (b - a)) = f n := by
  intro n
  have h1 := hb n
  rw [← Nat.sub_add_cancel hab, ← Nat.add_assoc, ha (n + (b - a))] at h1
  exact h1

private lemma periodic_mod {f : ℕ → ℤ} {a b : ℕ} (ha : 0 < a) (hfa : ∀ n, f (n + a) = f n)
    (hfb : ∀ n, f (n + b) = f n) : ∀ n, f (n + b % a) = f n := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_cases hlt : b < a
    · rwa [Nat.mod_eq_of_lt hlt]
    · have hle : a ≤ b := not_lt.mp hlt
      have hsub := periodic_sub_period hfa hfb hle
      have hih := ih (b - a) (by omega) ha hfa hsub
      rwa [Nat.mod_eq_sub_mod hle]

/-- Every pure period `M` of `α` is a multiple of the primitive period `h.minPeriod`. -/
theorem IsPurelyPeriodicWith.minPeriod_dvd {α : ℝ} {M : ℕ} (hM : IsPurelyPeriodicWith α M) :
    IsPurelyPeriodic.minPeriod ⟨M, hM⟩ ∣ M := by
  let h : IsPurelyPeriodic α := ⟨M, hM⟩
  let N := h.minPeriod
  have hN := h.isPurelyPeriodicWith_minPeriod
  have hprim := h.isPrimitivePeriod_minPeriod
  by_contra hndvd
  have hpos : 0 < M % N := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hper_mod : IsPurelyPeriodicWith α (M % N) :=
    ⟨hM.irrational, hpos, periodic_mod hN.period_pos hN.period_eq hM.period_eq⟩
  have hle : N ≤ M % N := hprim.2 (M % N) hper_mod
  have hlt : M % N < N := Nat.mod_lt M hN.period_pos
  omega

/-- Every primitive period `N` divides every pure period `M` of `α`. -/
theorem IsPrimitivePeriod.dvd_of_isPurelyPeriodicWith {α : ℝ} {N M : ℕ}
    (hN : IsPrimitivePeriod α N) (hM : IsPurelyPeriodicWith α M) : N ∣ M := by
  have h : IsPurelyPeriodic α := ⟨M, hM⟩
  have hmin : h.minPeriod = N := le_antisymm
    (h.isPrimitivePeriod_minPeriod.2 N hN.1) (hN.2 h.minPeriod h.isPurelyPeriodicWith_minPeriod)
  rw [← hmin]; exact hM.minPeriod_dvd

end PurelyPeriodic

/-! ### Galois's Theorem -/

section GaloisTheorem

private lemma convNum_pos_of_one_le_zero {α : ℝ} (hα0 : 1 ≤ Dynamics.cfPartQuot α 0)
    (hirr : Irrational α) (k : ℕ) : 1 ≤ PaperLib.Dynamics.convNum α k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simpa
    · have h1 := Dynamics.one_le_cfPartQuot_succ hirr 0
      rw [PaperLib.Dynamics.convNum_one]; nlinarith
    · have hk2 := Dynamics.one_le_cfPartQuot_succ hirr (k + 1)
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      rw [PaperLib.Dynamics.convNum_add_two]; nlinarith

private lemma convNumPred_pos_of_one_le_zero {α : ℝ} (hα0 : 1 ≤ Dynamics.cfPartQuot α 0)
    (hirr : Irrational α) (k : ℕ) : 1 ≤ PaperLib.Dynamics.convNumPred α k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [PaperLib.Dynamics.convNumPred_succ]
    exact convNum_pos_of_one_le_zero hα0 hirr k

private lemma convNum_strictMono_of_one_le_zero {α : ℝ} (hα0 : 1 ≤ Dynamics.cfPartQuot α 0)
    (hirr : Irrational α) (k : ℕ) :
    PaperLib.Dynamics.convNum α k < PaperLib.Dynamics.convNum α (k + 1) := by
  cases k with
  | zero =>
    have h1 := Dynamics.one_le_cfPartQuot_succ hirr 0
    rw [PaperLib.Dynamics.convNum_zero, PaperLib.Dynamics.convNum_one]; nlinarith
  | succ k =>
    have h2 := Dynamics.one_le_cfPartQuot_succ hirr (k + 1)
    have hk1 := convNum_pos_of_one_le_zero hα0 hirr (k + 1)
    have hk0 := convNum_pos_of_one_le_zero hα0 hirr k
    rw [PaperLib.Dynamics.convNum_add_two]; nlinarith

/-- Forward direction of Galois's theorem: any purely periodic continued fraction satisfies
`1 < α` and `-1 < h.conj < 0`. -/
theorem IsPurelyPeriodic.conj_mem_Ioo {α : ℝ} (hp : IsPurelyPeriodic α)
    (h : IsQuadraticIrrational α) : 1 < α ∧ -1 < h.conj ∧ h.conj < 0 := by
  obtain ⟨N, hN⟩ := hp
  refine ⟨hN.one_lt, ?_⟩
  have hquad := hN.quad_eq_zero
  set A : ℤ := (Dynamics.convDenPred α N : ℤ)
  set B : ℤ := (Dynamics.convDenPred α (N - 1) : ℤ) - PaperLib.Dynamics.convNumPred α N
  set C : ℤ := -PaperLib.Dynamics.convNumPred α (N - 1)
  have hA_pos : 0 < A := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hN.period_pos
    dsimp only [A]; rw [hm, Dynamics.convDenPred_succ]
    exact_mod_cast Dynamics.one_le_convDen hN.irrational m
  have hC_neg : C < 0 := by
    dsimp only [C]
    linarith [convNumPred_pos_of_one_le_zero (hN.one_le_cfPartQuot 0) hN.irrational (N - 1)]
  have hA_ne : A ≠ 0 := hA_pos.ne'
  have hAR : (0 : ℝ) < A := Int.cast_pos.mpr hA_pos
  have hCR : (C : ℝ) < 0 := Int.cast_lt_zero.mpr hC_neg
  have hquad' : (A : ℝ) * α ^ 2 + B * α + C = 0 := by
    dsimp only [A, B, C]; push_cast; linear_combination hquad
  have hmul : α * h.conj = (C : ℝ) / A := h.mul_conj hA_ne hquad'
  have hconj_neg : h.conj < 0 := by
    have hα_pos : 0 < α := zero_lt_one.trans hN.one_lt
    nlinarith [div_neg_of_neg_of_pos hCR hAR]
  have hsum : α + h.conj = -(B : ℝ) / A := h.add_conj hA_ne hquad'
  have hABC_pos : 0 < A - B + C := by
    dsimp only [A, B, C]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hN.period_pos
    rw [hm, Nat.add_sub_cancel]
    cases m with
    | zero =>
      simp only [Nat.zero_add, Dynamics.convDenPred_succ, Dynamics.convDen_zero,
        Dynamics.convDenPred_zero, Nat.cast_one, Nat.cast_zero,
        PaperLib.Dynamics.convNumPred_succ, PaperLib.Dynamics.convNum_zero,
        PaperLib.Dynamics.convNumPred_zero]
      linarith [hN.one_le_cfPartQuot 0]
    | succ k =>
      rw [Dynamics.convDenPred_succ, Dynamics.convDenPred_succ,
        PaperLib.Dynamics.convNumPred_succ, PaperLib.Dynamics.convNumPred_succ]
      have hden_le : Dynamics.convDen α k ≤ Dynamics.convDen α (k + 1) := by
        rw [Dynamics.convDen_succ_eq]
        have ha1 := Dynamics.one_le_cfPartQuotNat_succ hN.irrational k
        nlinarith [Nat.zero_le (Dynamics.convDenPred α k)]
      have hnum_lt :
          PaperLib.Dynamics.convNum α k < PaperLib.Dynamics.convNum α (k + 1) :=
        convNum_strictMono_of_one_le_zero (hN.one_le_cfPartQuot 0) hN.irrational k
      have hden_leZ : (Dynamics.convDen α k : ℤ) ≤ Dynamics.convDen α (k + 1) := by
        exact_mod_cast hden_le
      omega
  have hprod_m1 : (1 + α) * (1 + h.conj) = ((A - B + C : ℤ) : ℝ) / A := by
    have heq : (1 + α) * (1 + h.conj) = 1 + (α + h.conj) + α * h.conj := by ring
    rw [heq, hsum, hmul]
    push_cast; field_simp [hAR.ne']; ring
  have h1c_pos : 0 < 1 + h.conj := by
    have hpos_div : 0 < ((A - B + C : ℤ) : ℝ) / A :=
      div_pos (Int.cast_pos.mpr hABC_pos) hAR
    have h1a_pos : 0 < 1 + α := by linarith [hN.one_lt]
    nlinarith
  exact ⟨by linarith, hconj_neg⟩

private lemma one_lt_cfIter_of_gt_one {α : ℝ} (hirr : Irrational α) (h1 : 1 < α) (k : ℕ) :
    1 < Dynamics.cfIter α k := by
  cases k with
  | zero => exact h1
  | succ k => exact Dynamics.one_lt_cfIter_succ hirr k

private lemma conj_cfIter_mem_Ioo {α : ℝ} (h : IsQuadraticIrrational α)
    (h1 : 1 < α) (hlo : -1 < h.conj) (hhi : h.conj < 0) (k : ℕ) :
    -1 < (h.cfIter k).conj ∧ (h.cfIter k).conj < 0 := by
  induction k with
  | zero => exact ⟨hlo, hhi⟩
  | succ k ih =>
    have h_step := h.conj_cfIter_step k
    have hak : (1 : ℝ) ≤ (Dynamics.cfPartQuot α k : ℝ) := by
      have hk1 : 1 < Dynamics.cfIter α k := one_lt_cfIter_of_gt_one h.irrational h1 k
      rw [Dynamics.cfPartQuot_def]
      exact_mod_cast Int.le_floor.mpr (by exact_mod_cast hk1.le)
    have hsub_lt : (h.cfIter k).conj - (Dynamics.cfPartQuot α k : ℝ) < -1 := by linarith [ih.2]
    have hsub_neg : (h.cfIter k).conj - (Dynamics.cfPartQuot α k : ℝ) < 0 := by linarith
    rw [h_step, one_div]
    refine ⟨?_, inv_lt_zero.mpr hsub_neg⟩
    rw [← neg_lt_neg_iff, neg_inv, neg_neg]
    exact inv_lt_one_of_one_lt₀ (by linarith)

private lemma cfPartQuot_eq_floor_neg_inv_conj {α : ℝ} (h : IsQuadraticIrrational α)
    (h1 : 1 < α) (hlo : -1 < h.conj) (hhi : h.conj < 0) (k : ℕ) :
    Dynamics.cfPartQuot α k = ⌊-(((h.cfIter (k + 1)).conj)⁻¹)⌋ := by
  have hyk := conj_cfIter_mem_Ioo h h1 hlo hhi k
  have hstep := h.conj_cfIter_step k
  have hinv_eq : -((h.cfIter (k + 1)).conj)⁻¹ =
      (Dynamics.cfPartQuot α k : ℝ) - (h.cfIter k).conj := by
    rw [hstep, one_div, inv_inv]; ring
  rw [hinv_eq]
  exact (Int.floor_eq_iff.mpr ⟨by linarith [hyk.2], by linarith [hyk.1]⟩).symm

/-- **Galois's Theorem (1828)**: a real quadratic irrational `α` has a purely periodic regular
continued fraction if and only if `α > 1` and `-1 < ᾱ < 0`. -/
theorem isPurelyPeriodic_iff_gt_one_and_conj_mem_Ioo {α : ℝ} (h : IsQuadraticIrrational α) :
    IsPurelyPeriodic α ↔ 1 < α ∧ -1 < h.conj ∧ h.conj < 0 := by
  refine ⟨fun hp ↦ hp.conj_mem_Ioo h, fun ⟨h1, hlo, hhi⟩ ↦ ?_⟩
  obtain ⟨s, m, hm0, _, hper⟩ := h.exists_eventuallyPeriodic_cfDigit
  have hiter_eq : Dynamics.cfIter α (s + 1) = Dynamics.cfIter α (s + 1 + m) := by
    refine Dynamics.eq_of_cfPartQuot_eq (Dynamics.irrational_cfIter h.irrational _)
      (Dynamics.irrational_cfIter h.irrational _) fun k ↦ ?_
    rw [← Dynamics.cfPartQuot_add, ← Dynamics.cfPartQuot_add]
    have hpos1 := Dynamics.one_le_cfPartQuot_succ h.irrational (s + k)
    have hpos2 := Dynamics.one_le_cfPartQuot_succ h.irrational (s + k + m)
    have hs1 : Dynamics.cfPartQuotNat α (s + k + 1) =
        Dynamics.cfPartQuotNat α (s + k + m + 1) := by
      rw [Dynamics.cfPartQuotNat_succ, Dynamics.cfPartQuotNat_succ,
        ← GenContFract.cfDigit_succ, ← GenContFract.cfDigit_succ]
      exact (hper (s + k) (by omega)).symm
    rw [Dynamics.cfPartQuotNat_def, Dynamics.cfPartQuotNat_def] at hs1
    rw [show s + 1 + k = s + k + 1 by omega, show s + 1 + m + k = s + k + m + 1 by omega]
    omega
  have hback : ∀ j ≤ s + 1,
      Dynamics.cfIter α (s + 1 - j) = Dynamics.cfIter α (s + 1 - j + m) := by
    intro j hj
    induction j with
    | zero => simpa using hiter_eq
    | succ j ih =>
      set t : ℕ := s + 1 - (j + 1)
      have ht_succ : t + 1 = s + 1 - j := by omega
      have hih : Dynamics.cfIter α (t + 1) = Dynamics.cfIter α (t + m + 1) := by
        simpa [ht_succ, show s + 1 - j + m = t + m + 1 by omega] using ih (by omega)
      have hconj_eq : (h.cfIter (t + 1)).conj = (h.cfIter (t + m + 1)).conj :=
        IsQuadraticIrrational.conj_eq_of_eq _ _ hih
      have ha_eq : Dynamics.cfPartQuot α t = Dynamics.cfPartQuot α (t + m) := by
        rw [cfPartQuot_eq_floor_neg_inv_conj h h1 hlo hhi t,
          cfPartQuot_eq_floor_neg_inv_conj h h1 hlo hhi (t + m), hconj_eq]
      have hrec1 : Dynamics.cfIter α t =
          (Dynamics.cfPartQuot α t : ℝ) + (Dynamics.cfIter α (t + 1))⁻¹ := by
        rw [Dynamics.cfIter_succ, inv_inv, Dynamics.cfPartQuot_def]
        exact (Int.floor_add_fract _).symm
      have hrec2 : Dynamics.cfIter α (t + m) =
          (Dynamics.cfPartQuot α (t + m) : ℝ) + (Dynamics.cfIter α (t + m + 1))⁻¹ := by
        rw [Dynamics.cfIter_succ, inv_inv, Dynamics.cfPartQuot_def]
        exact (Int.floor_add_fract _).symm
      rw [hrec1, hrec2, ha_eq, hih]
  have h0_eq : α = Dynamics.cfIter α m := by
    simpa using hback (s + 1) le_rfl
  exact ⟨m, (isPurelyPeriodicWith_iff_cfIter_eq h.irrational hm0).mpr h0_eq.symm⟩

end GaloisTheorem

/-! ### Domain-Authentic Witnesses -/

section Witnesses

/-- Positive witness: `(1 + √5) / 2 = [\overline{1}]` is purely periodic with period `1`
(and primitive period `1`). -/
theorem goldenRatio_isPurelyPeriodicWith_one :
    IsPurelyPeriodicWith ((1 + √5) / 2) 1 ∧ IsPrimitivePeriod ((1 + √5) / 2) 1 := by
  have hsq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2lt : (2 : ℝ) < √5 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt3 : √5 < 3 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set φ : ℝ := (1 + √5) / 2
  have hirr : Irrational φ := by
    have hirr5 : Irrational √5 := (Nat.Prime.irrational_sqrt (by decide))
    rintro ⟨q, hq⟩
    dsimp only [φ] at hq
    exact hirr5 ⟨2 * q - 1, by push_cast; linarith⟩
  have hfl : ⌊φ⌋ = 1 := Int.floor_eq_iff.mpr ⟨by dsimp only [φ]; linarith,
    by dsimp only [φ]; linarith⟩
  have hcf1 : Dynamics.cfIter φ 1 = φ := by
    rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero, Int.fract, hfl, inv_eq_iff_eq_inv]
    have hmul : (φ - ((1 : ℤ) : ℝ)) * φ = 1 := by
      dsimp only [φ]; push_cast; nlinarith [hsq]
    exact eq_inv_of_mul_eq_one_left hmul
  have hp1 : IsPurelyPeriodicWith φ 1 :=
    (isPurelyPeriodicWith_iff_cfIter_eq hirr le_rfl).mpr hcf1
  exact ⟨hp1, hp1, fun M hM ↦ hM.period_pos⟩

/-- Positive witness: `1 + √2 = [\overline{2}]` is purely periodic with period `1`. -/
theorem one_add_sqrt_two_isPurelyPeriodicWith_one :
    IsPurelyPeriodicWith (1 + √2) 1 := by
  have hirr : Irrational (1 + √2) := by
    simpa [add_comm] using irrational_sqrt_two.add_intCast 1
  have h1lt : (1 : ℝ) < √2 :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hlt2 : √2 < 2 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hfl : ⌊1 + √2⌋ = 2 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith,
    by push_cast; linarith⟩
  have hcf1 : Dynamics.cfIter (1 + √2) 1 = 1 + √2 := by
    rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero, Int.fract, hfl, inv_eq_iff_eq_inv]
    push_cast
    exact eq_inv_of_mul_eq_one_left (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  exact (isPurelyPeriodicWith_iff_cfIter_eq hirr le_rfl).mpr hcf1

/-- Negative witness: `√2` exceeds `1`, yet is not purely periodic because its conjugate `-√2 < -1`.
-/
theorem sqrt_two_not_isPurelyPeriodic : ¬ IsPurelyPeriodic √2 := by
  have hqi := isQuadraticIrrational_sqrt_two
  rw [isPurelyPeriodic_iff_gt_one_and_conj_mem_Ioo hqi]
  have hconj : hqi.conj = -√2 := by
    rw [hqi.conj_eq_neg_div_sub (a := 1) (b := 0) (c := -2) one_ne_zero
      (by push_cast; norm_num [Real.sq_sqrt])]
    norm_num
  rintro ⟨_, hlo, _⟩; linarith

end Witnesses

end Real
