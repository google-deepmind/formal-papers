module

public import PaperLib.Algebra.ContinuedFractions.PeriodicAsymptotics

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Quadratic Irrationals, Lagrange's Periodicity Theorem, and Periodic Asymptotics Bridge

Develops the theory of real quadratic irrationals, Lagrange's theorem on the eventual periodicity
of regular continued fractions of quadratic irrationals, and the direct bridge to the
transfer-matrix and Binet asymptotics of `PaperLib.Algebra.ContinuedFractions.PeriodicBinet`:

1. **Quadratic irrationals (`Real.IsQuadraticIrrational`)**: canonical predicate for irrational
   roots of nonzero integer quadratics `a * α ^ 2 + b * α + c = 0`, together with `_def` / `_iff`
   APIs, negation, integer shift, fractional-part, reciprocal, and Gauss-map invariance, explicit
   discriminant representation `(P + √D) / Q`, and `[Nontrivial]` positive (`√2`, `√3`) and
   negative (`1 / 2`, `0`) witnesses.
2. **Lagrange's periodicity theorem
   (`Real.IsQuadraticIrrational.exists_eventuallyPeriodic_cfDigit`)**:
   finite-state pigeonhole proof on reduced quadratic complete quotients `(P_k + √D) / Q_k`,
   doubled to produce a positive even period `m`.
3. **Bridge to `PeriodicBinet`**: identifies `infEvalInt ⌊α⌋ (cfDigit (Int.fract α)) = α` for
   irrational `α`, lifts Lagrange periodicity to `GenContFract.IsEventuallyPeriodicFrom`, proves
   uniform partial-quotient boundedness (`TauCeti.BadlyApproximable`) and shifted-product error
   decay (`GenContFract.cfDenSeq_mul_distInt_sub_le`), and packages the full exponential Binet
   representation in `Real.IsQuadraticIrrational.exists_periodic_exp_rep`.

## Main declarations

- **Quadratic irrationals**: `Real.IsQuadraticIrrational`, `Real.isQuadraticIrrational_def`,
  `Real.isQuadraticIrrational_iff`, `Real.IsQuadraticIrrational.irrational`,
  `Real.IsQuadraticIrrational.ne_zero`, `Real.IsQuadraticIrrational.neg`,
  `Real.isQuadraticIrrational_neg_iff`, `Real.IsQuadraticIrrational.add_intCast`,
  `Real.isQuadraticIrrational_add_intCast_iff`, `Real.IsQuadraticIrrational.sub_intCast`,
  `Real.isQuadraticIrrational_sub_intCast_iff`, `Real.IsQuadraticIrrational.fract`,
  `Real.isQuadraticIrrational_fract_iff`, `Real.IsQuadraticIrrational.inv`,
  `Real.isQuadraticIrrational_inv_iff`, `Real.IsQuadraticIrrational.gaussMap`,
  `Real.IsQuadraticIrrational.iterate_gaussMap`, `Real.IsQuadraticIrrational.exists_sqrt_form`,
  `Real.isQuadraticIrrational_sqrt_two`, `Real.isQuadraticIrrational_sqrt_three`,
  `Real.not_isQuadraticIrrational_one_half`, `Real.not_isQuadraticIrrational_zero`.
- **Lagrange's theorem and `PeriodicBinet` bridge**:
  `Real.IsQuadraticIrrational.exists_eventuallyPeriodic_cfDigit`,
  `Real.IsQuadraticIrrational.exists_isEventuallyPeriodicFrom_cfDigit`,
  `Real.IsQuadraticIrrational.badlyApproximable`,
  `GenContFract.infEvalInt_floor_cfDigit_fract_eq`,
  `GenContFract.exists_cfDigit_le_of_isEventuallyPeriodicFrom`,
  `GenContFract.cfDenSeq_mul_distInt_sub_le`,
  `Real.IsQuadraticIrrational.exists_periodic_exp_rep`.

## References

* Ciprian Demeter, Ruixiang Zhang, *On the $N$-set occupancy problem*, arXiv:2403.10678 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix

namespace Real

/-! ### Quadratic Irrationals -/

/-- A real number `α` is a **quadratic irrational** if it is irrational and satisfies a nontrivial
integer quadratic equation `a * α ^ 2 + b * α + c = 0` (`a ≠ 0`). -/
def IsQuadraticIrrational (α : ℝ) : Prop :=
  Irrational α ∧ ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * α ^ 2 + b * α + c = 0

/-- Definitional equality for `Real.IsQuadraticIrrational`. -/
theorem isQuadraticIrrational_def (α : ℝ) :
    IsQuadraticIrrational α =
      (Irrational α ∧ ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * α ^ 2 + b * α + c = 0) :=
  rfl

/-- Characterization of `Real.IsQuadraticIrrational`. -/
theorem isQuadraticIrrational_iff {α : ℝ} :
    IsQuadraticIrrational α ↔
      Irrational α ∧ ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * α ^ 2 + b * α + c = 0 :=
  Iff.rfl

/-- A quadratic irrational is irrational. -/
theorem IsQuadraticIrrational.irrational {α : ℝ} (h : IsQuadraticIrrational α) : Irrational α :=
  h.1

/-- A quadratic irrational is nonzero. -/
theorem IsQuadraticIrrational.ne_zero {α : ℝ} (h : IsQuadraticIrrational α) : α ≠ 0 :=
  h.irrational.ne_zero

/-- Negation preserves quadratic irrationality. -/
theorem IsQuadraticIrrational.neg {α : ℝ} (h : IsQuadraticIrrational α) :
    IsQuadraticIrrational (-α) := by
  obtain ⟨hirr, a, b, c, ha, heq⟩ := h
  refine ⟨hirr.neg, a, -b, c, ha, ?_⟩
  push_cast; linear_combination heq

/-- Negation invariance `IsQuadraticIrrational (-α) ↔ IsQuadraticIrrational α`. -/
@[simp]
theorem isQuadraticIrrational_neg_iff {α : ℝ} :
    IsQuadraticIrrational (-α) ↔ IsQuadraticIrrational α :=
  ⟨fun h ↦ by simpa using h.neg, IsQuadraticIrrational.neg⟩

/-- Integer shift preserves quadratic irrationality. -/
theorem IsQuadraticIrrational.add_intCast {α : ℝ} (h : IsQuadraticIrrational α) (m : ℤ) :
    IsQuadraticIrrational (α + m) := by
  obtain ⟨hirr, a, b, c, ha, heq⟩ := h
  refine ⟨hirr.add_intCast m, a, b - 2 * a * m, a * m ^ 2 - b * m + c, ha, ?_⟩
  push_cast; linear_combination heq

/-- Integer shift invariance `IsQuadraticIrrational (α + m) ↔ IsQuadraticIrrational α`. -/
@[simp]
theorem isQuadraticIrrational_add_intCast_iff {α : ℝ} (m : ℤ) :
    IsQuadraticIrrational (α + m) ↔ IsQuadraticIrrational α :=
  ⟨fun h ↦ by simpa using h.add_intCast (-m), fun h ↦ h.add_intCast m⟩

/-- Integer subtraction preserves quadratic irrationality. -/
theorem IsQuadraticIrrational.sub_intCast {α : ℝ} (h : IsQuadraticIrrational α) (m : ℤ) :
    IsQuadraticIrrational (α - m) := by
  simpa [sub_eq_add_neg] using h.add_intCast (-m)

/-- Integer subtraction invariance `IsQuadraticIrrational (α - m) ↔ IsQuadraticIrrational α`. -/
@[simp]
theorem isQuadraticIrrational_sub_intCast_iff {α : ℝ} (m : ℤ) :
    IsQuadraticIrrational (α - m) ↔ IsQuadraticIrrational α := by
  simpa [sub_eq_add_neg] using isQuadraticIrrational_add_intCast_iff (α := α) (-m)

/-- The fractional part `Int.fract α` of a quadratic irrational is quadratic irrational. -/
theorem IsQuadraticIrrational.fract {α : ℝ} (h : IsQuadraticIrrational α) :
    IsQuadraticIrrational (Int.fract α) :=
  h.sub_intCast ⌊α⌋

/-- Fractional-part invariance `IsQuadraticIrrational (Int.fract α) ↔ IsQuadraticIrrational α`. -/
@[simp]
theorem isQuadraticIrrational_fract_iff {α : ℝ} :
    IsQuadraticIrrational (Int.fract α) ↔ IsQuadraticIrrational α :=
  isQuadraticIrrational_sub_intCast_iff ⌊α⌋

/-- Reciprocal preserves quadratic irrationality. -/
theorem IsQuadraticIrrational.inv {α : ℝ} (h : IsQuadraticIrrational α) :
    IsQuadraticIrrational α⁻¹ := by
  obtain ⟨hirr, a, b, c, ha, heq⟩ := h
  have hc : c ≠ 0 := by
    rintro rfl
    have hlin : (a : ℝ) * α + b = 0 :=
      (mul_eq_zero.mp (by linear_combination heq : α * ((a : ℝ) * α + b) = 0)).resolve_left
        hirr.ne_zero
    have ha_real : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
    exact hirr ⟨(-b : ℚ) / a, by push_cast; field_simp; linarith⟩
  refine ⟨hirr.inv, c, b, a, hc, ?_⟩
  have hne : α ≠ 0 := hirr.ne_zero
  field_simp [hne]; linear_combination heq

/-- Reciprocal invariance `IsQuadraticIrrational α⁻¹ ↔ IsQuadraticIrrational α`. -/
@[simp]
theorem isQuadraticIrrational_inv_iff {α : ℝ} :
    IsQuadraticIrrational α⁻¹ ↔ IsQuadraticIrrational α :=
  ⟨fun h ↦ by simpa using h.inv, IsQuadraticIrrational.inv⟩

/-- The Gauss map `GenContFract.gaussMap` preserves quadratic irrationality. -/
theorem IsQuadraticIrrational.gaussMap {α : ℝ} (h : IsQuadraticIrrational α) :
    IsQuadraticIrrational (GenContFract.gaussMap α) := by
  rw [GenContFract.gaussMap_eq_fract_inv]; exact h.inv.fract

/-- Iterates of `GenContFract.gaussMap` preserve quadratic irrationality. -/
theorem IsQuadraticIrrational.iterate_gaussMap {α : ℝ} (h : IsQuadraticIrrational α) (k : ℕ) :
    IsQuadraticIrrational (GenContFract.gaussMap^[k] α) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.gaussMap

/-- `√2` is a quadratic irrational. -/
theorem isQuadraticIrrational_sqrt_two : IsQuadraticIrrational √2 := by
  refine ⟨irrational_sqrt_two, 1, 0, -2, one_ne_zero, ?_⟩
  norm_num [Real.sq_sqrt]

/-- `√3` is a quadratic irrational. -/
theorem isQuadraticIrrational_sqrt_three : IsQuadraticIrrational √3 := by
  refine ⟨Nat.Prime.irrational_sqrt (by decide), 1, 0, -3, one_ne_zero, ?_⟩
  norm_num [Real.sq_sqrt]

/-- `1 / 2` is not a quadratic irrational. -/
theorem not_isQuadraticIrrational_one_half : ¬ IsQuadraticIrrational ((1 : ℝ) / 2) :=
  fun h ↦ h.irrational ⟨1 / 2, by norm_num⟩

/-- `0` is not a quadratic irrational. -/
theorem not_isQuadraticIrrational_zero : ¬ IsQuadraticIrrational 0 :=
  fun h ↦ h.irrational ⟨0, by norm_num⟩

/-- Representation of any quadratic irrational in standard discriminant form
`(P + √D) / Q` with `Q ≠ 0`, `0 < D`, `¬ IsSquare D`, and `Q ∣ D - P ^ 2`. -/
theorem IsQuadraticIrrational.exists_sqrt_form {α : ℝ} (h : IsQuadraticIrrational α) :
    ∃ P Q D : ℤ, Q ≠ 0 ∧ 0 < D ∧ ¬ IsSquare D ∧ Q ∣ D - P ^ 2 ∧
      α = ((P : ℝ) + √(D : ℝ)) / Q := by
  obtain ⟨hirr, a, b, c, ha, heq⟩ := h
  have hlin_ne : (2 * a : ℝ) * α + b ≠ 0 := fun h0 ↦
    have ha2 : (2 * a : ℝ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero ha
    hirr ⟨(-b : ℚ) / (2 * a), by push_cast; field_simp; linarith⟩
  obtain ⟨a', b', c', ha', heq', hpos⟩ :
      ∃ a' b' c' : ℤ, a' ≠ 0 ∧ (a' : ℝ) * α ^ 2 + b' * α + c' = 0 ∧
        0 < (2 * a' : ℝ) * α + b' := by
    rcases lt_or_gt_of_ne hlin_ne with hlt | hgt
    · exact ⟨-a, -b, -c, neg_ne_zero.mpr ha, by push_cast; linear_combination -heq,
        by push_cast; linarith⟩
    · exact ⟨a, b, c, ha, heq, hgt⟩
  set D : ℤ := b' ^ 2 - 4 * a' * c'
  have hsq : ((2 * a' : ℝ) * α + b') ^ 2 = (D : ℝ) := by
    push_cast [D]; linear_combination 4 * (a' : ℝ) * heq'
  have hD_nonneg : 0 ≤ D := by exact_mod_cast (hsq ▸ sq_nonneg _ : (0 : ℝ) ≤ D)
  have hD_nsq : ¬ IsSquare D := by
    rintro ⟨s, hs⟩
    have hs_real : (D : ℝ) = (s : ℝ) ^ 2 := by exact_mod_cast (by rw [hs]; ring : D = s ^ 2)
    have hfac : ((2 * a' : ℝ) * α + b' - s) * ((2 * a' : ℝ) * α + b' + s) = 0 := by
      calc ((2 * a' : ℝ) * α + b' - s) * ((2 * a' : ℝ) * α + b' + s)
          = ((2 * a' : ℝ) * α + b') ^ 2 - (s : ℝ) ^ 2 := by ring
        _ = (D : ℝ) - (D : ℝ) := by rw [hsq, ← hs_real]
        _ = 0 := sub_self _
    have ha2 : (2 * a' : ℝ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero ha'
    rcases mul_eq_zero.mp hfac with hm | hp
    · exact hirr ⟨(s - b' : ℚ) / (2 * a'), by push_cast; field_simp; linarith⟩
    · exact hirr ⟨(-s - b' : ℚ) / (2 * a'), by push_cast; field_simp; linarith⟩
  have hD_pos : 0 < D := lt_of_le_of_ne hD_nonneg fun h0 ↦ hD_nsq ⟨0, by simp [← h0]⟩
  have hsqrt : (2 * a' : ℝ) * α + b' = √(D : ℝ) := by rw [← Real.sqrt_sq hpos.le, hsq]
  refine ⟨-b', 2 * a', D, mul_ne_zero two_ne_zero ha', hD_pos, hD_nsq,
    ⟨-2 * c', by simp [D]; ring⟩, ?_⟩
  have hQ : (2 * a' : ℝ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero ha'
  push_cast; field_simp [hQ]; linarith

/-! ### Lagrange's Periodicity Theorem -/

private lemma irrational_fract {α : ℝ} (hα : Irrational α) : Irrational (Int.fract α) :=
  hα.sub_intCast ⌊α⌋

private lemma irrational_sub_sqrt_div_of_nsq {P Q D : ℤ} (hQ : Q ≠ 0) (hD : 0 ≤ D)
    (hnsq : ¬ IsSquare D) : Irrational (((P : ℝ) - √(D : ℝ)) / Q) := by
  intro ⟨q, hq⟩
  have hQ_real : (Q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQ
  have hsqrt_eq : √(D : ℝ) = ((P : ℚ) - (Q : ℚ) * q : ℚ) := by
    push_cast
    have hmul : (P : ℝ) - √(D : ℝ) = (Q : ℝ) * q := by
      calc (P : ℝ) - √(D : ℝ) = (((P : ℝ) - √(D : ℝ)) / Q) * Q := by field_simp [hQ_real]
        _ = (q : ℝ) * Q := by rw [hq]
        _ = (Q : ℝ) * q := mul_comm _ _
    linarith
  exact ((irrational_sqrt_intCast_iff_of_nonneg hD).mpr hnsq) ⟨_, hsqrt_eq.symm⟩

private lemma quadratic_step_aux {P Q D : ℤ} {x : ℝ} (hQ : Q ≠ 0) (hD : 0 < D)
    (hnsq : ¬ IsSquare D) (hdvd : Q ∣ D - P ^ 2) (hx : x = ((P : ℝ) + √(D : ℝ)) / Q) :
    let a : ℤ := ⌊x⌋
    let P' : ℤ := a * Q - P
    let Q' : ℤ := (D - P' ^ 2) / Q
    Q' ≠ 0 ∧ Q' ∣ D - P' ^ 2 ∧
      (Int.fract x)⁻¹ = ((P' : ℝ) + √(D : ℝ)) / Q' ∧
      ((P' : ℝ) - √(D : ℝ)) / Q' = 1 / (((P : ℝ) - √(D : ℝ)) / Q - a) := by
  intro a P' Q'
  have hsqrt_sq : √(D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast hD.le)
  have hdvd' : Q ∣ D - P' ^ 2 := by
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨a * (2 * P - a * Q) + k, ?_⟩
    dsimp only [P']; linear_combination hk
  have hQQ' : Q * Q' = D - P' ^ 2 := Int.mul_ediv_cancel' hdvd'
  have hQ'_ne : Q' ≠ 0 := fun h0 ↦
    hnsq ⟨P', by rw [h0, mul_zero] at hQQ'; linear_combination -hQQ'⟩
  have hQ_real : (Q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQ
  have hQ'_real : (Q' : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQ'_ne
  have hQQ'_real : (Q : ℝ) * Q' = D - (P' : ℝ) ^ 2 := by exact_mod_cast hQQ'
  have hdiff_ne : √(D : ℝ) - P' ≠ 0 := fun h0 ↦
    hnsq ⟨P', by exact_mod_cast (by linear_combination -hsqrt_sq + (√(D : ℝ) + P') * h0 :
      (D : ℝ) = (P' : ℝ) * P')⟩
  have hsum_ne : (P' : ℝ) + √(D : ℝ) ≠ 0 := fun h0 ↦
    hnsq ⟨P', by exact_mod_cast (by linear_combination -hsqrt_sq + (√(D : ℝ) - P') * h0 :
      (D : ℝ) = (P' : ℝ) * P')⟩
  have hfr : Int.fract x = (√(D : ℝ) - P') / Q := by
    rw [Int.fract]; nth_rw 1 [hx]; push_cast [P']; field_simp [hQ_real]; ring
  refine ⟨hQ'_ne, ⟨Q, by rw [← hQQ', mul_comm]⟩, ?_, ?_⟩
  · rw [hfr, inv_div]; field_simp [hdiff_ne, hQ'_real]
    rw [show (√(D : ℝ) - P') * ((P' : ℝ) + √(D : ℝ)) = √(D : ℝ) ^ 2 - (P' : ℝ) ^ 2 by ring,
      hsqrt_sq, ← hQQ'_real]
  · have hsub : ((P : ℝ) - √(D : ℝ)) / Q - a = -((P' : ℝ) + √(D : ℝ)) / Q := by
      push_cast [P']; field_simp [hQ_real]; ring
    rw [hsub, one_div, inv_div]; field_simp [hQ'_real, hsum_ne]
    rw [show ((P' : ℝ) - √(D : ℝ)) * ((P' : ℝ) + √(D : ℝ)) = (P' : ℝ) ^ 2 - √(D : ℝ) ^ 2 by ring,
      hsqrt_sq, show (P' : ℝ) ^ 2 - D = -(D - (P' : ℝ) ^ 2) by ring, ← hQQ'_real]; ring

private lemma galois_conj_eventually_reduced {α : ℝ} (hirr : Irrational α) {y : ℕ → ℝ}
    (hy0_ne : y 0 ≠ α) (hy_irr : ∀ k, Irrational (y k))
    (hy_step : ∀ k, y (k + 1) = 1 / (y k - ⌊Dynamics.cfIter α k⌋)) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ k ≥ N₀, -1 < y k ∧ y k < 0 := by
  let a₀ : ℤ := ⌊α⌋
  let a : ℕ → ℕ := GenContFract.cfDigit (Int.fract α)
  have ha_pos : ∀ j, 1 ≤ j → 1 ≤ a j :=
    (GenContFract.irrational_iff_forall_one_le_cfDigit
      ⟨Int.fract_nonneg α, Int.fract_lt_one α⟩).mp (irrational_fract hirr)
  have ha_eq : ∀ k : ℕ, (a (k + 1) : ℤ) = ⌊Dynamics.cfIter α (k + 1)⌋ := fun k ↦ by
    have h1 : a (k + 1) = Dynamics.cfPartQuotNat α (k + 1) := by
      dsimp only [a]; rw [Dynamics.cfPartQuotNat_succ, GenContFract.cfDigit_succ]
    rw [h1, Dynamics.cfPartQuotNat_def,
      Int.toNat_of_nonneg (by linarith [Dynamics.one_le_cfPartQuot_succ hirr k]),
      Dynamics.cfPartQuot_def]
  have hy_inv : ∀ k : ℕ, y k = ⌊Dynamics.cfIter α k⌋ + (y (k + 1))⁻¹ := fun k ↦ by
    have hne : y k - ⌊Dynamics.cfIter α k⌋ ≠ 0 :=
      fun h0 ↦ hy_irr k ⟨⌊Dynamics.cfIter α k⌋, by push_cast; linarith⟩
    rw [hy_step k, one_div, inv_inv]; ring
  have hy1 : y 1 * y 0 = (a₀ : ℝ) * y 1 + 1 := by
    have hs := hy_step 0
    rw [Dynamics.cfIter_zero] at hs
    have hne : y 0 - ↑⌊α⌋ ≠ 0 := fun h0 ↦ hy_irr 0 ⟨⌊α⌋, by push_cast; linarith⟩
    rw [hs, one_div]; field_simp [hne]; push_cast [a₀]; ring
  have hmob : ∀ m : ℕ,
      ((GenContFract.cfDenSeq a (m + 1) : ℝ) * y (m + 2) + (GenContFract.cfDenSeq a m : ℝ)) *
        y 0 = (GenContFract.cfNumSeqInt a₀ a (m + 1) : ℝ) * y (m + 2) +
          (GenContFract.cfNumSeqInt a₀ a m : ℝ) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.zero_add, GenContFract.cfDenSeq_one, GenContFract.cfDenSeq_zero,
        Nat.cast_one, GenContFract.cfNumSeqInt_one, GenContFract.cfNumSeqInt_zero]
      have hy2_ne : y 2 ≠ 0 := (hy_irr 2).ne_zero
      have ha1 : (a 1 : ℝ) = ⌊Dynamics.cfIter α 1⌋ := by exact_mod_cast ha_eq 0
      have hmul := congrArg (· * y 2) hy1
      rw [hy_inv 1, ← ha1] at hmul
      field_simp [hy2_ne] at hmul; push_cast; linear_combination hmul
    | succ m ih =>
      have hy3_ne : y (m + 3) ≠ 0 := (hy_irr (m + 3)).ne_zero
      have ha_m2 : (a (m + 2) : ℝ) = ⌊Dynamics.cfIter α (m + 2)⌋ := by
        exact_mod_cast ha_eq (m + 1)
      have hmul := congrArg (· * y (m + 3)) ih
      rw [hy_inv (m + 2), ← ha_m2] at hmul
      field_simp [hy3_ne] at hmul
      rw [show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = m + 3 by omega,
        GenContFract.cfDenSeq_add_two, GenContFract.cfNumSeqInt_add_two]
      push_cast; linear_combination hmul
  have hinf_eq_α : GenContFract.infEvalInt a₀ a = α := by
    rw [GenContFract.infEvalInt_eq_add a₀ ha_pos,
      ← GenContFract.eq_infEvalInt_of_one_le_cfDigit ⟨Int.fract_nonneg α, Int.fract_lt_one α⟩
        ha_pos]
    push_cast [a₀]; exact Int.floor_add_fract α
  have htend : Tendsto (fun k ↦ (GenContFract.cfNumSeqInt a₀ a k : ℝ) / GenContFract.cfDenSeq a k)
      atTop (𝓝 α) := by
    have h1 := GenContFract.tendsto_finEvalInt a₀ ha_pos
    rw [hinf_eq_α] at h1
    exact h1.congr fun k ↦ GenContFract.finEvalInt_eq_div a₀ fun j hj _ ↦ ha_pos j hj
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htend |y 0 - α|
    (abs_pos.mpr (sub_ne_zero.mpr hy0_ne))
  have hy_neg : ∀ m ≥ K₀, y (m + 2) < 0 := fun m hm ↦ by
    have h1 := hK₀ (m + 1) (by omega)
    have h2 := hK₀ m hm
    rw [Real.dist_eq, abs_sub_comm] at h1 h2
    have hq1 : (0 : ℝ) < GenContFract.cfDenSeq a (m + 1) :=
      Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun j hj _ ↦ ha_pos j hj)
    have hq2 : (0 : ℝ) < GenContFract.cfDenSeq a m :=
      Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun j hj _ ↦ ha_pos j hj)
    have hdiff1 : y 0 - (GenContFract.cfNumSeqInt a₀ a (m + 1) : ℝ) /
        GenContFract.cfDenSeq a (m + 1) ≠ 0 := fun h0 ↦
      hy_irr 0 ⟨(GenContFract.cfNumSeqInt a₀ a (m + 1) : ℚ) / GenContFract.cfDenSeq a (m + 1),
        by push_cast; linarith⟩
    have hprod_pos : 0 < (y 0 - (GenContFract.cfNumSeqInt a₀ a (m + 1) : ℝ) /
        GenContFract.cfDenSeq a (m + 1)) *
        (y 0 - (GenContFract.cfNumSeqInt a₀ a m : ℝ) / GenContFract.cfDenSeq a m) := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hy0_ne) with hy_lt | hy_gt
      · have hδ : |y 0 - α| = α - y 0 := by rw [abs_of_neg hy_lt]; ring
        exact mul_pos_of_neg_of_neg (by linarith [(abs_lt.mp h1).2])
          (by linarith [(abs_lt.mp h2).2])
      · have hδ : |y 0 - α| = y 0 - α := abs_of_pos hy_gt
        exact mul_pos (by linarith [(abs_lt.mp h1).1]) (by linarith [(abs_lt.mp h2).1])
    have hlin : y (m + 2) * ((GenContFract.cfDenSeq a (m + 1) : ℝ) * y 0 -
        GenContFract.cfNumSeqInt a₀ a (m + 1)) =
        -((GenContFract.cfDenSeq a m : ℝ) * y 0 - GenContFract.cfNumSeqInt a₀ a m) := by
      linear_combination hmob m
    have hd1 : (GenContFract.cfDenSeq a (m + 1) : ℝ) * y 0 -
        GenContFract.cfNumSeqInt a₀ a (m + 1) = (GenContFract.cfDenSeq a (m + 1) : ℝ) *
          (y 0 - (GenContFract.cfNumSeqInt a₀ a (m + 1) : ℝ) /
            GenContFract.cfDenSeq a (m + 1)) := by field_simp [hq1.ne']
    have hd2 : (GenContFract.cfDenSeq a m : ℝ) * y 0 - GenContFract.cfNumSeqInt a₀ a m =
        (GenContFract.cfDenSeq a m : ℝ) *
          (y 0 - (GenContFract.cfNumSeqInt a₀ a m : ℝ) / GenContFract.cfDenSeq a m) := by
      field_simp [hq2.ne']
    have hmul_neg : y (m + 2) * ((GenContFract.cfDenSeq a (m + 1) : ℝ) * y 0 -
        GenContFract.cfNumSeqInt a₀ a (m + 1)) ^ 2 < 0 := by
      calc y (m + 2) * ((GenContFract.cfDenSeq a (m + 1) : ℝ) * y 0 -
            GenContFract.cfNumSeqInt a₀ a (m + 1)) ^ 2
          = -(((GenContFract.cfDenSeq a m : ℝ) * y 0 - GenContFract.cfNumSeqInt a₀ a m) *
              ((GenContFract.cfDenSeq a (m + 1) : ℝ) * y 0 -
                GenContFract.cfNumSeqInt a₀ a (m + 1))) := by linear_combination hlin *
            ((GenContFract.cfDenSeq a (m + 1) : ℝ) * y 0 - GenContFract.cfNumSeqInt a₀ a (m + 1))
        _ = -((GenContFract.cfDenSeq a m : ℝ) * (GenContFract.cfDenSeq a (m + 1) : ℝ) *
              ((y 0 - (GenContFract.cfNumSeqInt a₀ a (m + 1) : ℝ) /
                  GenContFract.cfDenSeq a (m + 1)) *
                (y 0 - (GenContFract.cfNumSeqInt a₀ a m : ℝ) /
                  GenContFract.cfDenSeq a m))) := by rw [hd1, hd2]; ring
        _ < 0 := neg_neg_of_pos (mul_pos (mul_pos hq2 hq1) hprod_pos)
    have hsq_pos : 0 < ((GenContFract.cfDenSeq a (m + 1) : ℝ) * y 0 -
        GenContFract.cfNumSeqInt a₀ a (m + 1)) ^ 2 := by
      rw [hd1]; exact sq_pos_of_ne_zero (mul_ne_zero hq1.ne' hdiff1)
    exact neg_of_mul_neg_left hmul_neg hsq_pos.le
  refine ⟨K₀ + 3, by omega, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hy_prev : y (K₀ + m + 2) < 0 := hy_neg (K₀ + m) (by omega)
  have hfl : (1 : ℝ) ≤ ⌊Dynamics.cfIter α (K₀ + m + 2)⌋ := by
    have hlt := Dynamics.one_lt_cfIter_succ hirr (K₀ + m + 1)
    rw [show K₀ + m + 1 + 1 = K₀ + m + 2 by omega] at hlt
    exact_mod_cast Int.le_floor.mpr (by exact_mod_cast hlt.le)
  have hstep := hy_step (K₀ + m + 2)
  rw [show K₀ + m + 2 + 1 = m + (K₀ + 3) by omega] at hstep
  rw [hstep, one_div]
  refine ⟨?_, inv_lt_zero.mpr (by linarith)⟩
  rw [← neg_lt_neg_iff, neg_inv, neg_neg]
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- **Lagrange's Theorem**: every quadratic irrational `α : ℝ` has an eventually periodic
continued-fraction partial-quotient sequence `GenContFract.cfDigit (Int.fract α)` with a
positive even period `m`. -/
theorem IsQuadraticIrrational.exists_eventuallyPeriodic_cfDigit {α : ℝ}
    (h : IsQuadraticIrrational α) :
    ∃ s m : ℕ, 0 < m ∧ Even m ∧
      ∀ n ≥ s, GenContFract.cfDigit (Int.fract α) (n + m + 1) =
        GenContFract.cfDigit (Int.fract α) (n + 1) := by
  obtain ⟨P₀, Q₀, D, hQ₀, hD, hnsq, hdvd₀, hα₀⟩ := h.exists_sqrt_form
  have hD_pos : (0 : ℝ) < √(D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  let step : ℕ × ℤ × ℤ → ℤ × ℤ := fun ⟨k, P, Q⟩ ↦
    let P' : ℤ := ⌊Dynamics.cfIter α k⌋ * Q - P
    (P', (D - P' ^ 2) / Q)
  let seq : ℕ → ℤ × ℤ := Nat.rec (P₀, Q₀) fun k pq ↦ step (k, pq.1, pq.2)
  let P : ℕ → ℤ := fun k ↦ (seq k).1
  let Q : ℕ → ℤ := fun k ↦ (seq k).2
  have hseq : ∀ k : ℕ, Q k ≠ 0 ∧ Q k ∣ D - P k ^ 2 ∧
      Dynamics.cfIter α k = ((P k : ℝ) + √(D : ℝ)) / Q k := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨hQ₀, hdvd₀, ?_⟩
      dsimp only [P, Q, seq]; rw [Dynamics.cfIter_zero]; exact hα₀
    | succ k ih =>
      have hs := quadratic_step_aux ih.1 hD hnsq ih.2.1 ih.2.2
      refine ⟨hs.1, hs.2.1, ?_⟩
      rw [Dynamics.cfIter_succ]; exact hs.2.2.1
  let y : ℕ → ℝ := fun k ↦ ((P k : ℝ) - √(D : ℝ)) / Q k
  have hy0_ne : y 0 ≠ α := by
    rw [hα₀]; intro heq
    have hQ₀_real : (Q₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQ₀
    have h1 := congrArg (· * (Q₀ : ℝ)) heq
    change (((P₀ : ℝ) - √(D : ℝ)) / Q₀) * Q₀ = ((P₀ : ℝ) + √(D : ℝ)) / Q₀ * Q₀ at h1
    rw [div_mul_cancel₀ _ hQ₀_real, div_mul_cancel₀ _ hQ₀_real] at h1
    linarith
  obtain ⟨N₀, hN₀, hy_red⟩ := galois_conj_eventually_reduced h.irrational hy0_ne
    (fun k ↦ irrational_sub_sqrt_div_of_nsq (hseq k).1 hD.le hnsq)
    (fun k ↦ (quadratic_step_aux (hseq k).1 hD hnsq (hseq k).2.1 (hseq k).2.2).2.2.2)
  let B : ℤ := Nat.ceil (2 * √(D : ℝ)) + 1
  have hB : ∀ k ≥ N₀, seq k ∈ Finset.Ioo 0 B ×ˢ Finset.Ioo 0 B := fun k hk ↦ by
    obtain ⟨_, hy_hi⟩ := hy_red k hk
    have hx_gt : 1 < Dynamics.cfIter α k := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
      simpa [add_comm] using Dynamics.one_lt_cfIter_succ h.irrational m
    have hx_eq := (hseq k).2.2
    have hQ_ne := (hseq k).1
    have hdiff_gt : 1 < 2 * √(D : ℝ) / Q k := by
      have : Dynamics.cfIter α k - y k = 2 * √(D : ℝ) / Q k := by rw [hx_eq]; dsimp only [y]; ring
      linarith
    have hQ_pos : 0 < Q k := by
      by_contra hle
      have hQ_neg : (Q k : ℝ) < 0 := by exact_mod_cast lt_of_le_of_ne (not_lt.mp hle) hQ_ne
      have : 2 * √(D : ℝ) / Q k < 0 := div_neg_of_pos_of_neg (by positivity) hQ_neg
      linarith
    have hQ_pos_real : (0 : ℝ) < Q k := Int.cast_pos.mpr hQ_pos
    have hsum_gt : 0 < 2 * (P k : ℝ) / Q k := by
      have : Dynamics.cfIter α k + y k = 2 * (P k : ℝ) / Q k := by rw [hx_eq]; dsimp only [y]; ring
      linarith
    have hP_pos : 0 < P k := by
      have : 0 < 2 * (P k : ℝ) := (div_pos_iff_of_pos_right hQ_pos_real).mp hsum_gt
      exact_mod_cast (by linarith : (0 : ℝ) < P k)
    have hP_lt : (P k : ℝ) < √(D : ℝ) := by
      have : (P k : ℝ) - √(D : ℝ) < 0 := ((div_neg_iff.mp hy_hi).elim
        (fun ⟨_, h2⟩ ↦ by linarith) (fun ⟨h1, _⟩ ↦ h1))
      linarith
    have hQ_lt : (Q k : ℝ) < 2 * √(D : ℝ) := by
      have : 1 < ((P k : ℝ) + √(D : ℝ)) / Q k := hx_eq ▸ hx_gt
      have : 1 * (Q k : ℝ) < (P k : ℝ) + √(D : ℝ) := (lt_div_iff₀ hQ_pos_real).mp this
      linarith
    have hB_lt : 2 * √(D : ℝ) < B := by
      have := Nat.le_ceil (2 * √(D : ℝ)); push_cast [B]; linarith
    exact Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr ⟨hP_pos, by exact_mod_cast (by linarith :
      (P k : ℝ) < B)⟩, Finset.mem_Ioo.mpr ⟨hQ_pos, by exact_mod_cast (by linarith : (Q k : ℝ) < B)⟩⟩
  let S := Finset.Ioo 0 B ×ˢ Finset.Ioo 0 B
  have hinj_fail : ¬ Set.InjOn seq ((Finset.range (S.card + 1)).image (N₀ + ·) : Set ℕ) := by
    intro hinj
    have hsub : Set.MapsTo seq ↑((Finset.range (S.card + 1)).image (N₀ + ·)) ↑S := by
      intro k hk
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
        Finset.mem_coe] at hk ⊢
      obtain ⟨j, _, rfl⟩ := hk
      exact hB (N₀ + j) (by omega)
    have hcard := Finset.card_le_card_of_injOn seq hsub hinj
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range] at hcard
    omega
  simp only [Set.InjOn, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
    not_forall, exists_prop] at hinj_fail
  obtain ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, heq, hne⟩ := hinj_fail
  wlog hij : i < j generalizing i j with H
  · exact H j hj i hi heq.symm (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.mp hij) fun h ↦ hne (by rw [h]))
  set s : ℕ := N₀ + i - 1
  set m₀ : ℕ := j - i
  have hm₀ : 0 < m₀ := by omega
  have hiter_eq : Dynamics.cfIter α (s + 1) = Dynamics.cfIter α (s + m₀ + 1) := by
    rw [show s + 1 = N₀ + i by omega, show s + m₀ + 1 = N₀ + j by omega,
      (hseq (N₀ + i)).2.2, (hseq (N₀ + j)).2.2,
      show P (N₀ + i) = P (N₀ + j) from congrArg Prod.fst heq,
      show Q (N₀ + i) = Q (N₀ + j) from congrArg Prod.snd heq]
  have hiter_per : ∀ k : ℕ, Dynamics.cfIter α (s + 1 + k) =
      Dynamics.cfIter α (s + m₀ + 1 + k) := fun k ↦ by
    induction k with
    | zero => simpa using hiter_eq
    | succ k ih =>
      rw [show s + 1 + (k + 1) = (s + 1 + k) + 1 by omega,
        show s + m₀ + 1 + (k + 1) = (s + m₀ + 1 + k) + 1 by omega,
        Dynamics.cfIter_succ, Dynamics.cfIter_succ, ih]
  have hper_m₀ : ∀ n ≥ s, GenContFract.cfDigit (Int.fract α) (n + m₀ + 1) =
      GenContFract.cfDigit (Int.fract α) (n + 1) := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hstep : ∀ t : ℕ, (GenContFract.cfDigit (Int.fract α) (t + 1) : ℤ) =
        ⌊Dynamics.cfIter α (t + 1)⌋ := fun t ↦ by
      rw [GenContFract.cfDigit_succ, ← Dynamics.cfPartQuotNat_succ, Dynamics.cfPartQuotNat_def,
        Int.toNat_of_nonneg (by linarith [Dynamics.one_le_cfPartQuot_succ h.irrational t]),
        Dynamics.cfPartQuot_def]
    have h1 := hstep (k + s)
    have h2 := hstep (k + s + m₀)
    have heq_it : Dynamics.cfIter α (k + s + 1) = Dynamics.cfIter α (k + s + m₀ + 1) := by
      simpa [add_assoc, add_comm, add_left_comm] using hiter_per k
    rw [heq_it] at h1
    exact_mod_cast (by rw [h2, h1] :
      (GenContFract.cfDigit (Int.fract α) (k + s + m₀ + 1) : ℤ) =
        (GenContFract.cfDigit (Int.fract α) (k + s + 1) : ℤ))
  refine ⟨s, 2 * m₀, by omega, ⟨m₀, by ring⟩, fun n hn ↦ ?_⟩
  calc GenContFract.cfDigit (Int.fract α) (n + 2 * m₀ + 1)
      = GenContFract.cfDigit (Int.fract α) ((n + m₀) + m₀ + 1) := by ring_nf
    _ = GenContFract.cfDigit (Int.fract α) ((n + m₀) + 1) := hper_m₀ (n + m₀) (by omega)
    _ = GenContFract.cfDigit (Int.fract α) (n + 1) := hper_m₀ n hn

end Real

/-! ### Bridge to `PeriodicBinet` and Exponential Asymptotics -/

namespace GenContFract

private lemma cfDigit_fract_one_le {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ cfDigit (Int.fract α) n :=
  (irrational_iff_forall_one_le_cfDigit ⟨Int.fract_nonneg α, Int.fract_lt_one α⟩).mp
    (hα.sub_intCast ⌊α⌋) n hn

/-- For every irrational `α : ℝ`, `infEvalInt ⌊α⌋ (cfDigit (Int.fract α)) = α`. -/
theorem infEvalInt_floor_cfDigit_fract_eq {α : ℝ} (hα : Irrational α) :
    infEvalInt ⌊α⌋ (cfDigit (Int.fract α)) = α := by
  have ha : ∀ n, 1 ≤ n → 1 ≤ cfDigit (Int.fract α) n := fun _ hn ↦ cfDigit_fract_one_le hα hn
  rw [infEvalInt_eq_add ⌊α⌋ ha,
    ← eq_infEvalInt_of_one_le_cfDigit ⟨Int.fract_nonneg α, Int.fract_lt_one α⟩ ha]
  exact Int.floor_add_fract α

/-- Any eventually periodic partial-quotient sequence `IsEventuallyPeriodicFrom a s m` is
uniformly bounded. -/
theorem exists_cfDigit_le_of_isEventuallyPeriodicFrom {a : ℕ → ℕ} {s m : ℕ}
    (hper : IsEventuallyPeriodicFrom a s m) :
    ∃ M_a : ℕ, ∀ n, a n ≤ M_a := by
  refine ⟨(Finset.range (s + m + 1)).sup a, fun n ↦ ?_⟩
  by_cases hn : n ≤ s
  · exact Finset.le_sup (Finset.mem_range.mpr (by omega))
  · let t : ℕ := n - (s + 1)
    let k : ℕ := t / m
    let r : ℕ := t % m
    have hdiv : m * k + r = t := Nat.div_add_mod t m
    have hr_lt : r < m := Nat.mod_lt t hper.1
    have hn_eq : n = (s + 1 + r) + k * m := by dsimp only [t] at hdiv; rw [mul_comm] at hdiv; omega
    rw [hn_eq, hper.add_mul k (s + 1 + r) (by omega)]
    exact Finset.le_sup (Finset.mem_range.mpr (by omega))

private lemma cfDenSeq_mul_distInt_le_one {α : ℝ} (hα : Irrational α) (n : ℕ) :
    (cfDenSeq (cfDigit (Int.fract α)) n : ℝ) *
        Real.distInt ((cfDenSeq (cfDigit (Int.fract α)) n : ℝ) * α) ≤ 1 := by
  have ha : ∀ j, 1 ≤ j → 1 ≤ cfDigit (Int.fract α) j := fun _ hj ↦ cfDigit_fract_one_le hα hj
  have hconv : cfDenSeq (cfDigit (Int.fract α)) n = Dynamics.convDen α n :=
    (convDen_infEvalInt ⌊α⌋ ha n).symm.trans
      (congrArg (fun x ↦ Dynamics.convDen x n) (infEvalInt_floor_cfDigit_fract_eq hα))
  rw [hconv]
  have hq : (0 : ℝ) < Dynamics.convDen α n := by
    exact_mod_cast Dynamics.one_le_convDen hα n
  have hq1 : (1 : ℝ) ≤ Dynamics.convDen α (n + 1) := by
    exact_mod_cast Dynamics.one_le_convDen hα (n + 1)
  have hlt := PaperLib.Dynamics.distInt_convDen_lt_one_div hα n
  calc (Dynamics.convDen α n : ℝ) * Real.distInt ((Dynamics.convDen α n : ℝ) * α)
      ≤ (Dynamics.convDen α n : ℝ) * (1 / (Dynamics.convDen α (n + 1) : ℝ)) := by gcongr
    _ ≤ (Dynamics.convDen α n : ℝ) * (1 / (Dynamics.convDen α n : ℝ)) := by
      gcongr; exact_mod_cast PaperLib.Dynamics.convDen_le_succ hα n
    _ = 1 := mul_one_div_cancel hq.ne'

/-- **Shifted product error decay** along an even period `m`:
`|q_{j + i * m} ‖q_{ℓ + i * m} α‖ - q_j ‖q_ℓ α‖| ≤ C * η ^ (-(j + ℓ) / m)` for all `i ≥ 1`
and `s ≤ j ≤ ℓ`. -/
theorem cfDenSeq_mul_distInt_sub_le {α : ℝ} (hα : Irrational α) {s m : ℕ}
    (hper : IsEventuallyPeriodicFrom (cfDigit (Int.fract α)) s m) (hme : Even m) :
    let a := cfDigit (Int.fract α)
    ∃ C > 0, ∀ i ≥ 1, ∀ j ℓ, s ≤ j → j ≤ ℓ →
      |(cfDenSeq a (j + i * m) : ℝ) * Real.distInt ((cfDenSeq a (ℓ + i * m) : ℝ) * α) -
        (cfDenSeq a j : ℝ) * Real.distInt ((cfDenSeq a ℓ : ℝ) * α)| ≤
        C * (periodEigenvalue (periodMatrix a s m)) ^ (-(((j + ℓ : ℕ) : ℝ) / m)) := by
  intro a
  set η := periodEigenvalue (periodMatrix a s m)
  have ha : ∀ n, 1 ≤ n → 1 ≤ a n := fun _ hn ↦ cfDigit_fract_one_le hα hn
  have hα_eq : infEvalInt ⌊α⌋ a = α := infEvalInt_floor_cfDigit_fract_eq hα
  have hη : 1 < η := one_lt_periodEigenvalue ha s hper.1
  have hη_pos : 0 < η := zero_lt_one.trans hη
  let M_F : ℝ := (Finset.range m).sup' ⟨0, Finset.mem_range.mpr hper.1⟩
    fun r ↦ |binetConjCoeff a s m r|
  let M_G : ℝ := (Finset.range m).sup' ⟨0, Finset.mem_range.mpr hper.1⟩
    fun r ↦ binetErrCoeff ⌊α⌋ a s r
  let M_FG : ℝ := M_F * M_G
  let C₀ : ℝ := max (M_FG * η ^ (((2 * s + 2 * m : ℕ) : ℝ) / m)) 2
  refine ⟨C₀, by positivity, fun i hi j ℓ hjs hjℓ ↦ ?_⟩
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0; obtain rfl : j = 0 := by omega
    simp only [Nat.cast_zero, add_zero, zero_div, neg_zero, Real.rpow_zero, mul_one]
    have h1 := cfDenSeq_mul_distInt_le_one hα (0 + i * m)
    have h2 := cfDenSeq_mul_distInt_le_one hα 0
    have h1nn : 0 ≤ (cfDenSeq a (0 + i * m) : ℝ) *
        Real.distInt ((cfDenSeq a (0 + i * m) : ℝ) * α) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.distInt_nonneg _)
    have h2nn : 0 ≤ (cfDenSeq a 0 : ℝ) * Real.distInt ((cfDenSeq a 0 : ℝ) * α) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.distInt_nonneg _)
    exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans (le_max_right _ _)
  · have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr hℓ0
    let k₁ : ℕ := (j - s) / m; let r₁ : ℕ := (j - s) % m
    let k₂ : ℕ := (ℓ - s) / m; let r₂ : ℕ := (ℓ - s) % m
    have hr₁_lt : r₁ < m := Nat.mod_lt _ hper.1
    have hr₂_lt : r₂ < m := Nat.mod_lt _ hper.1
    have hdiv1 : m * k₁ + r₁ = j - s := Nat.div_add_mod (j - s) m
    have hdiv2 : m * k₂ + r₂ = ℓ - s := Nat.div_add_mod (ℓ - s) m
    have hj_eq : j = s + k₁ * m + r₁ := by rw [mul_comm] at hdiv1; omega
    have hℓ_eq : ℓ = s + k₂ * m + r₂ := by rw [mul_comm] at hdiv2; omega
    have hji_eq : j + i * m = s + (k₁ + i) * m + r₁ := by rw [hj_eq]; ring
    have hℓi_eq : ℓ + i * m = s + (k₂ + i) * m + r₂ := by rw [hℓ_eq]; ring
    have hqj := cfDenSeq_periodic_eq_of_even ha hper hme k₁ r₁
    have hqji := cfDenSeq_periodic_eq_of_even ha hper hme (k₁ + i) r₁
    have hdℓ := distInt_cfDenSeq_periodic_eq ⌊α⌋ ha hper (hℓ_eq ▸ hℓ1)
    have hdℓi := distInt_cfDenSeq_periodic_eq ⌊α⌋ ha hper
      (by have : 1 ≤ i * m := Nat.mul_pos hi hper.1; rw [← hℓi_eq]; omega)
    rw [hα_eq] at hdℓ hdℓi
    rw [hji_eq, hℓi_eq, hj_eq, hℓ_eq, hqj, hqji, hdℓ, hdℓi]
    set E₁ := binetMainCoeff a s m r₁; set F₁ := binetConjCoeff a s m r₁
    set G₂ := binetErrCoeff ⌊α⌋ a s r₂
    have hcancel :
        (E₁ * η ^ (k₁ + i) + F₁ * η ^ (-((k₁ + i : ℕ) : ℤ))) * (G₂ * η ^ (-((k₂ + i : ℕ) : ℤ))) -
          (E₁ * η ^ k₁ + F₁ * η ^ (-(k₁ : ℤ))) * (G₂ * η ^ (-(k₂ : ℤ))) =
        F₁ * G₂ *
          (η ^ (-((k₁ + i : ℕ) : ℤ) + -((k₂ + i : ℕ) : ℤ)) - η ^ (-(k₁ : ℤ) + -(k₂ : ℤ))) := by
      have hE : η ^ (k₁ + i) * η ^ (-((k₂ + i : ℕ) : ℤ)) = η ^ k₁ * η ^ (-(k₂ : ℤ)) := by
        rw [← zpow_natCast η (k₁ + i), ← zpow_natCast η k₁, ← zpow_add₀ hη_pos.ne',
          ← zpow_add₀ hη_pos.ne']
        congr 1; push_cast; ring
      have hF1 := (zpow_add₀ hη_pos.ne' (-((k₁ + i : ℕ) : ℤ)) (-((k₂ + i : ℕ) : ℤ))).symm
      have hF2 := (zpow_add₀ hη_pos.ne' (-(k₁ : ℤ)) (-(k₂ : ℤ))).symm
      linear_combination (E₁ * G₂) * hE + (F₁ * G₂) * (hF1 - hF2)
    rw [hcancel, abs_mul, abs_mul]
    have hpow_diff : |η ^ (-((k₁ + i : ℕ) : ℤ) + -((k₂ + i : ℕ) : ℤ)) -
        η ^ (-(k₁ : ℤ) + -(k₂ : ℤ))| ≤ η ^ (-(k₁ : ℤ) + -(k₂ : ℤ)) := by
      have h1 : 0 < η ^ (-((k₁ + i : ℕ) : ℤ) + -((k₂ + i : ℕ) : ℤ)) := zpow_pos hη_pos _
      have h2 : η ^ (-((k₁ + i : ℕ) : ℤ) + -((k₂ + i : ℕ) : ℤ)) ≤
          η ^ (-(k₁ : ℤ) + -(k₂ : ℤ)) := zpow_le_zpow_right₀ hη.le (by push_cast; linarith)
      rw [abs_of_nonpos (sub_nonpos.mpr h2)]; linarith
    have hG₂_pos : 0 < G₂ := binetErrCoeff_pos ⌊α⌋ ha s r₂
    have hF_le : |F₁| ≤ M_F :=
      Finset.le_sup' (f := fun r ↦ |binetConjCoeff a s m r|) (Finset.mem_range.mpr hr₁_lt)
    have hG_le : |G₂| ≤ M_G := by
      rw [abs_of_pos hG₂_pos]
      exact Finset.le_sup' (f := fun r ↦ binetErrCoeff ⌊α⌋ a s r) (Finset.mem_range.mpr hr₂_lt)
    have hFG_le : |F₁| * |G₂| ≤ M_FG :=
      mul_le_mul hF_le hG_le (abs_nonneg _) (le_trans (abs_nonneg _) hF_le)
    have hM_nn : 0 ≤ M_FG := (mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans hFG_le
    have hexp_le : η ^ (-(k₁ : ℤ) + -(k₂ : ℤ)) ≤
        η ^ (((2 * s + 2 * m : ℕ) : ℝ) / m) *
          η ^ (-(((s + k₁ * m + r₁ + (s + k₂ * m + r₂) : ℕ) : ℝ) / m)) := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hper.1
      rw [← Real.rpow_intCast η, ← Real.rpow_add hη_pos]
      refine Real.rpow_le_rpow_of_exponent_le hη.le ?_
      have hr₁ : (r₁ : ℝ) ≤ m := by exact_mod_cast hr₁_lt.le
      have hr₂ : (r₂ : ℝ) ≤ m := by exact_mod_cast hr₂_lt.le
      rw [le_add_neg_iff_add_le]; push_cast
      rw [← mul_le_mul_iff_right₀ hm_pos, mul_add, mul_div_cancel₀ _ hm_pos.ne',
        mul_div_cancel₀ _ hm_pos.ne']
      linarith
    calc |F₁| * |G₂| * |η ^ (-((k₁ + i : ℕ) : ℤ) + -((k₂ + i : ℕ) : ℤ)) -
            η ^ (-(k₁ : ℤ) + -(k₂ : ℤ))|
        ≤ M_FG * η ^ (-(k₁ : ℤ) + -(k₂ : ℤ)) :=
          mul_le_mul hFG_le hpow_diff (abs_nonneg _) hM_nn
      _ ≤ M_FG * (η ^ (((2 * s + 2 * m : ℕ) : ℝ) / m) *
            η ^ (-(((s + k₁ * m + r₁ + (s + k₂ * m + r₂) : ℕ) : ℝ) / m))) :=
          mul_le_mul_of_nonneg_left hexp_le hM_nn
      _ ≤ C₀ * η ^ (-(((s + k₁ * m + r₁ + (s + k₂ * m + r₂) : ℕ) : ℝ) / m)) := by
          rw [← mul_assoc]; gcongr; exact le_max_left _ _

end GenContFract

namespace Real

/-- Every quadratic irrational `α : ℝ` has an eventually periodic partial-quotient sequence
`IsEventuallyPeriodicFrom (GenContFract.cfDigit (Int.fract α)) s m` with positive even period `m`.
-/
theorem IsQuadraticIrrational.exists_isEventuallyPeriodicFrom_cfDigit {α : ℝ}
    (h : IsQuadraticIrrational α) :
    ∃ s m : ℕ, 0 < m ∧ Even m ∧
      GenContFract.IsEventuallyPeriodicFrom (GenContFract.cfDigit (Int.fract α)) s m := by
  obtain ⟨s, m, hm0, hme, hper⟩ := h.exists_eventuallyPeriodic_cfDigit
  refine ⟨s, m, hm0, hme, hm0, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [Nat.add_assoc, Nat.add_comm 1 m] using hper (k + s) (by omega)

/-- Every quadratic irrational is badly approximable (`TauCeti.BadlyApproximable`). -/
theorem IsQuadraticIrrational.badlyApproximable {α : ℝ} (h : IsQuadraticIrrational α) :
    TauCeti.BadlyApproximable α := by
  obtain ⟨s, m, _, _, hper⟩ := h.exists_isEventuallyPeriodicFrom_cfDigit
  obtain ⟨M_a, hM⟩ := GenContFract.exists_cfDigit_le_of_isEventuallyPeriodicFrom hper
  rw [PaperLib.Dynamics.badlyApproximable_iff_exists_cfPartQuot_bound]
  refine ⟨h.irrational, M_a, fun k hk ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 : (Dynamics.cfPartQuotNat α (j + 1) : ℤ) = Dynamics.cfPartQuot α (j + 1) := by
    rw [Dynamics.cfPartQuotNat_def,
      Int.toNat_of_nonneg (by linarith [Dynamics.one_le_cfPartQuot_succ h.irrational j])]
  rw [← h1, Dynamics.cfPartQuotNat_succ, ← GenContFract.cfDigit_succ]
  exact_mod_cast hM (j + 1)

/-- **Periodic Binet representation and asymptotics for quadratic irrationals**: every quadratic
irrational `α : ℝ` admits a preperiod `s`, positive even period `m`, period transfer matrix
eigenvalue `η > 1`, positive Binet coefficients `binetMainCoeff` and `binetErrCoeff`, exact
Binet denominator and nearest-integer error formulas, shifted-product error decay, `O(1)`
logarithmic denominator asymptotics, and uniform partial-quotient boundedness. -/
theorem IsQuadraticIrrational.exists_periodic_exp_rep {α : ℝ} (h : IsQuadraticIrrational α) :
    let a := GenContFract.cfDigit (Int.fract α)
    ∃ s m : ℕ, 0 < m ∧ Even m ∧ GenContFract.IsEventuallyPeriodicFrom a s m ∧
      let η := GenContFract.periodEigenvalue (GenContFract.periodMatrix a s m)
      1 < η ∧
      (∀ r : ℕ, 0 < GenContFract.binetMainCoeff a s m r) ∧
      (∀ r : ℕ, 0 < GenContFract.binetErrCoeff ⌊α⌋ a s r) ∧
      (∀ k r : ℕ, (GenContFract.cfDenSeq a (s + k * m + r) : ℝ) =
        GenContFract.binetMainCoeff a s m r * η ^ k +
          GenContFract.binetConjCoeff a s m r * η ^ (-(k : ℤ))) ∧
      (∀ k r : ℕ, 1 ≤ s + k * m + r →
        Real.distInt ((GenContFract.cfDenSeq a (s + k * m + r) : ℝ) * α) =
          GenContFract.binetErrCoeff ⌊α⌋ a s r * η ^ (-(k : ℤ))) ∧
      (∃ C > 0, ∀ i ≥ 1, ∀ j ℓ, s ≤ j → j ≤ ℓ →
        |(GenContFract.cfDenSeq a (j + i * m) : ℝ) *
            Real.distInt ((GenContFract.cfDenSeq a (ℓ + i * m) : ℝ) * α) -
          (GenContFract.cfDenSeq a j : ℝ) *
            Real.distInt ((GenContFract.cfDenSeq a ℓ : ℝ) * α)| ≤
          C * η ^ (-(((j + ℓ : ℕ) : ℝ) / m))) ∧
      (∃ C : ℝ, ∀ k : ℕ,
        |Real.log (GenContFract.cfDenSeq a (s + k * m) : ℝ) - (k : ℝ) * Real.log η| ≤ C) ∧
      (∃ M_a : ℕ, ∀ n, a n ≤ M_a) := by
  intro a
  obtain ⟨s, m, hm0, hme, hper⟩ := h.exists_isEventuallyPeriodicFrom_cfDigit
  have ha : ∀ n, 1 ≤ n → 1 ≤ a n :=
    (GenContFract.irrational_iff_forall_one_le_cfDigit
      ⟨Int.fract_nonneg α, Int.fract_lt_one α⟩).mp (h.irrational.sub_intCast ⌊α⌋)
  have hα_eq : GenContFract.infEvalInt ⌊α⌋ a = α :=
    GenContFract.infEvalInt_floor_cfDigit_fract_eq h.irrational
  refine ⟨s, m, hm0, hme, hper,
    GenContFract.one_lt_periodEigenvalue ha s hper.1,
    fun r ↦ GenContFract.binetMainCoeff_pos ha hper r,
    fun r ↦ GenContFract.binetErrCoeff_pos ⌊α⌋ ha s r,
    fun k r ↦ GenContFract.cfDenSeq_periodic_eq_of_even ha hper hme k r,
    fun k r hpos ↦ ?_,
    GenContFract.cfDenSeq_mul_distInt_sub_le h.irrational hper hme,
    GenContFract.log_cfDenSeq_periodic_sub_mul_bound ha hper,
    GenContFract.exists_cfDigit_le_of_isEventuallyPeriodicFrom hper⟩
  have hd := GenContFract.distInt_cfDenSeq_periodic_eq ⌊α⌋ ha hper hpos
  rwa [hα_eq] at hd

end Real
