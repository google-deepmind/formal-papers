module

public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subtraction Cancellation Ratios and Submultiplicative Product Perturbations

This module develops foundational conditioning and forward-perturbation bounds for subtraction
cancellation and noncommutative/matrix multiplication under standard Lean axioms:

1. **Subtraction cancellation ratio (`cancellationRatio`)**: for `a, b : ℝ`, the normalized ratio
   `ρ_⊖(a, b) = |a - b| / (|a| + |b|) ∈ [0, 1]` whose reciprocal governs relative error
   amplification in `(a + Δa) - (b + Δb)` (`rel_sub_perturbation_le_div_cancellationRatio`),
   together with symmetry, nonzero scaling invariance, positivity and vanishing characterizations,
   extremal characterization `cancellationRatio_eq_one_iff` (`a * b ≤ 0` on nonzero pairs),
   strict-cancellation characterization `cancellationRatio_lt_one_iff`, and large-offset
   subtraction estimates (`cancellationRatio_add_left_of_nonneg`, `cancellationRatio_add_left_le`).
2. **Submultiplicative product perturbations**: absolute and relative forward perturbation bounds
   `submultiplicative_mul_perturbation_le` and `rel_mul_perturbation_le` in any `NormedRing`,
   paired with rectangular conformable matrix analogues in `namespace Matrix` under both the
   spectral `ℓ₂` operator norm (`Matrix.Norms.L2Operator`) and the Frobenius norm
   (`Matrix.Norms.Frobenius`).
3. **Non-vacuity witnesses**: an explicit large-offset subtraction witness
   `cancellationRatio_large_offset_witness` and a rectangular `2 × 3` by `3 × 2` Frobenius-norm
   product perturbation witness `Matrix.frobenius_rel_mul_perturbation_witness`.

## Main declarations

- `NumericalAnalysis.cancellationRatio`, `NumericalAnalysis.cancellationRatio_def`,
  `NumericalAnalysis.cancellationRatio_nonneg`, `NumericalAnalysis.cancellationRatio_le_one`,
  `NumericalAnalysis.cancellationRatio_symm`, `NumericalAnalysis.cancellationRatio_self`,
  `NumericalAnalysis.cancellationRatio_neg_neg`, `NumericalAnalysis.cancellationRatio_zero_left`,
  `NumericalAnalysis.cancellationRatio_zero_right`, `NumericalAnalysis.cancellationRatio_pos_iff`,
  `NumericalAnalysis.cancellationRatio_eq_zero_iff`,
  `NumericalAnalysis.cancellationRatio_neg_self`,
  `NumericalAnalysis.cancellationRatio_eq_one_iff`,
  `NumericalAnalysis.cancellationRatio_lt_one_iff`,
  `NumericalAnalysis.cancellationRatio_const_mul`,
  `NumericalAnalysis.cancellationRatio_add_left_of_nonneg`,
  `NumericalAnalysis.cancellationRatio_add_left_le`,
  `NumericalAnalysis.rel_sub_perturbation_le_div_cancellationRatio`.
- `NumericalAnalysis.submultiplicative_mul_perturbation_le`,
  `NumericalAnalysis.rel_mul_perturbation_le`.
- `Matrix.l2_opNorm_mul_perturbation_le`, `Matrix.l2_opNorm_rel_mul_perturbation_le`,
  `Matrix.frobenius_mul_perturbation_le`, `Matrix.frobenius_rel_mul_perturbation_le`.
- `NumericalAnalysis.cancellationRatio_large_offset_witness`,
  `Matrix.frobenius_rel_mul_perturbation_witness`.

## References

* Xinye Chen, *Automated Numerical Stability Analysis of Deep Learning Operators*,
  arXiv:2607.25494 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

/-! ### Subtraction cancellation ratio -/

section CancellationRatio

/-- Cancellation ratio `ρ_⊖(a, b) = |a - b| / (|a| + |b|)` measuring relative cancellation loss
in subtracting `b` from `a` (totalized to `0` when `a = 0` and `b = 0`). -/
noncomputable def cancellationRatio (a b : ℝ) : ℝ := |a - b| / (|a| + |b|)

/-- Unfolding formula for `NumericalAnalysis.cancellationRatio`. -/
theorem cancellationRatio_def (a b : ℝ) :
    cancellationRatio a b = |a - b| / (|a| + |b|) := by rfl

/-- Nonnegativity of `NumericalAnalysis.cancellationRatio`. -/
theorem cancellationRatio_nonneg (a b : ℝ) : 0 ≤ cancellationRatio a b :=
  div_nonneg (abs_nonneg _) (by positivity)

/-- Upper bound `cancellationRatio a b ≤ 1`. -/
theorem cancellationRatio_le_one (a b : ℝ) : cancellationRatio a b ≤ 1 :=
  div_le_one_of_le₀ (abs_sub a b) (by positivity)

/-- Symmetry of `NumericalAnalysis.cancellationRatio`. -/
theorem cancellationRatio_symm (a b : ℝ) : cancellationRatio a b = cancellationRatio b a := by
  rw [cancellationRatio_def, cancellationRatio_def, abs_sub_comm, add_comm]

/-- Subtracting an operand from itself yields cancellation ratio `0`. -/
@[simp, grind =]
theorem cancellationRatio_self (a : ℝ) : cancellationRatio a a = 0 := by
  simp [cancellationRatio_def]

/-- Simultaneous negation of both operands preserves `NumericalAnalysis.cancellationRatio`. -/
@[simp, grind =]
theorem cancellationRatio_neg_neg (a b : ℝ) :
    cancellationRatio (-a) (-b) = cancellationRatio a b := by
  simp [cancellationRatio_def, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]

/-- Subtracting a nonzero operand `b ≠ 0` from `0` incurs no cancellation (`ρ_⊖(0, b) = 1`). -/
theorem cancellationRatio_zero_left {b : ℝ} (hb : b ≠ 0) : cancellationRatio 0 b = 1 := by
  rw [cancellationRatio_def, zero_sub, abs_neg, abs_zero, zero_add, div_self (abs_ne_zero.mpr hb)]

/-- Subtracting `0` from a nonzero operand `a ≠ 0` incurs no cancellation (`ρ_⊖(a, 0) = 1`). -/
theorem cancellationRatio_zero_right {a : ℝ} (ha : a ≠ 0) : cancellationRatio a 0 = 1 := by
  rw [cancellationRatio_symm, cancellationRatio_zero_left ha]

/-- The cancellation ratio is strictly positive if and only if the operands are distinct. -/
theorem cancellationRatio_pos_iff {a b : ℝ} : 0 < cancellationRatio a b ↔ a ≠ b := by
  refine ⟨?_, fun hne ↦ ?_⟩
  · rintro hpos rfl
    simp at hpos
  · have hsub : 0 < |a - b| := abs_sub_pos.mpr hne
    exact div_pos hsub (lt_of_lt_of_le hsub (abs_sub a b))

/-- For `(a, b) ≠ (0, 0)`, `cancellationRatio a b = 0 ↔ a = b`. -/
theorem cancellationRatio_eq_zero_iff {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    cancellationRatio a b = 0 ↔ a = b := by
  have hden : 0 < |a| + |b| := by
    rcases h with ha | hb
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr ha) (abs_nonneg b)
    · exact add_pos_of_nonneg_of_pos (abs_nonneg a) (abs_pos.mpr hb)
  rw [cancellationRatio_def, div_eq_zero_iff, or_iff_left hden.ne', abs_eq_zero, sub_eq_zero]

/-- Opposing nonzero operands attain the maximal cancellation ratio `1`. -/
theorem cancellationRatio_neg_self {a : ℝ} (ha : a ≠ 0) : cancellationRatio a (-a) = 1 := by
  have h2a : 2 * |a| ≠ 0 := mul_ne_zero two_ne_zero (abs_ne_zero.mpr ha)
  rw [cancellationRatio_def, sub_neg_eq_add, abs_neg, ← two_mul, ← two_mul, abs_mul,
    abs_of_pos zero_lt_two, div_self h2a]

/-- Maximal cancellation ratio characterization: `cancellationRatio a b = 1` holds if and only if
`a * b ≤ 0` (the operands do not share a strict sign) and `(a, b) ≠ (0, 0)`. -/
theorem cancellationRatio_eq_one_iff {a b : ℝ} :
    cancellationRatio a b = 1 ↔ a * b ≤ 0 ∧ (a ≠ 0 ∨ b ≠ 0) := by
  refine ⟨fun heq ↦ ?_, fun ⟨hmul, hne0⟩ ↦ ?_⟩
  · have hne0 : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h0
      push Not at h0
      rcases h0 with ⟨rfl, rfl⟩
      simp at heq
    have hden : 0 < |a| + |b| := by
      rcases hne0 with ha | hb
      · exact add_pos_of_pos_of_nonneg (abs_pos.mpr ha) (abs_nonneg b)
      · exact add_pos_of_nonneg_of_pos (abs_nonneg a) (abs_pos.mpr hb)
    rw [cancellationRatio_def, div_eq_one_iff_eq hden.ne'] at heq
    have hsq : |a - b| ^ 2 = (|a| + |b|) ^ 2 := by rw [heq]
    have hexp : (|a| + |b|) ^ 2 = a ^ 2 + 2 * |a * b| + b ^ 2 := by
      calc (|a| + |b|) ^ 2 = |a| ^ 2 + 2 * (|a| * |b|) + |b| ^ 2 := by ring
        _ = a ^ 2 + 2 * |a * b| + b ^ 2 := by rw [sq_abs, sq_abs, ← abs_mul]
    rw [sq_abs, hexp] at hsq
    have habs_nonneg : 0 ≤ |a * b| := abs_nonneg (a * b)
    exact ⟨by nlinarith, hne0⟩
  · have hden : 0 < |a| + |b| := by
      rcases hne0 with ha | hb
      · exact add_pos_of_pos_of_nonneg (abs_pos.mpr ha) (abs_nonneg b)
      · exact add_pos_of_nonneg_of_pos (abs_nonneg a) (abs_pos.mpr hb)
    have hsq : |a - b| ^ 2 = (|a| + |b|) ^ 2 := by
      calc |a - b| ^ 2 = a ^ 2 - 2 * (a * b) + b ^ 2 := by rw [sq_abs]; ring
        _ = a ^ 2 + 2 * |a * b| + b ^ 2 := by rw [abs_of_nonpos hmul]; ring
        _ = |a| ^ 2 + 2 * (|a| * |b|) + |b| ^ 2 := by rw [sq_abs, sq_abs, ← abs_mul]
        _ = (|a| + |b|) ^ 2 := by ring
    have habs_eq : |a - b| = |a| + |b| := (sq_eq_sq₀ (abs_nonneg _) hden.le).mp hsq
    rw [cancellationRatio_def, habs_eq, div_self hden.ne']

/-- Strict cancellation characterization: `cancellationRatio a b < 1` holds if and only if either
`a = 0 ∧ b = 0` or `a` and `b` share the same strict sign (`0 < a * b`). -/
theorem cancellationRatio_lt_one_iff {a b : ℝ} :
    cancellationRatio a b < 1 ↔ (a = 0 ∧ b = 0) ∨ 0 < a * b := by
  rw [lt_iff_le_and_ne, and_iff_right (cancellationRatio_le_one a b), ne_eq,
    cancellationRatio_eq_one_iff]
  by_cases h0 : a = 0 ∧ b = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp
  · have hne0 : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hneg
      push Not at hneg
      exact h0 hneg
    simp [h0, hne0]

/-- Scale invariance of `NumericalAnalysis.cancellationRatio` under any nonzero factor `c ≠ 0`. -/
theorem cancellationRatio_const_mul {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    cancellationRatio (c * a) (c * b) = cancellationRatio a b := by
  have hc_abs : |c| ≠ 0 := abs_ne_zero.mpr hc
  rw [cancellationRatio_def, ← mul_sub, abs_mul, abs_mul, abs_mul, ← mul_add,
    mul_div_mul_left _ _ hc_abs, cancellationRatio_def]

/-- Exact cancellation ratio for large-offset subtraction `(M + δ) - M` with `0 ≤ M`, `0 ≤ δ`. -/
theorem cancellationRatio_add_left_of_nonneg {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) :
    cancellationRatio (M + δ) M = δ / (2 * M + δ) := by
  rw [cancellationRatio_def, add_sub_cancel_left, abs_of_nonneg hδ, abs_of_nonneg (by linarith),
    abs_of_nonneg hM]
  ring_nf

/-- Sharp upper bound `cancellationRatio (M + δ) M ≤ δ / (2 * M)` for `0 < M` and `0 ≤ δ`. -/
theorem cancellationRatio_add_left_le {M δ : ℝ} (hM : 0 < M) (hδ : 0 ≤ δ) :
    cancellationRatio (M + δ) M ≤ δ / (2 * M) := by
  rw [cancellationRatio_add_left_of_nonneg hM.le hδ]
  exact div_le_div_of_nonneg_left hδ (by linarith) (by linarith)

/-- **Relative subtraction perturbation bound**: whenever `a ≠ b`, `|Δa| ≤ η * |a|`, and
`|Δb| ≤ η * |b|`, the relative error in `(a + Δa) - (b + Δb)` is amplified by at most the
reciprocal cancellation ratio `1 / cancellationRatio a b`. -/
theorem rel_sub_perturbation_le_div_cancellationRatio {a b Δa Δb η : ℝ} (hab : a ≠ b)
    (ha : |Δa| ≤ η * |a|) (hb : |Δb| ≤ η * |b|) :
    |((a + Δa) - (b + Δb)) - (a - b)| / |a - b| ≤ η / cancellationRatio a b := by
  have hsub_pos : 0 < |a - b| := abs_sub_pos.mpr hab
  have hdiff : ((a + Δa) - (b + Δb)) - (a - b) = Δa - Δb := by ring
  have htri : |Δa - Δb| ≤ η * (|a| + |b|) := by
    have h1 := abs_sub Δa Δb
    linarith
  rw [hdiff, cancellationRatio_def, div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right htri hsub_pos.le

end CancellationRatio

/-! ### Submultiplicative product perturbation bounds -/

section SubmultiplicativePerturbation

private lemma norm_div_le_of_mul_perturbation {nProd nDiff nA nB nΔA nΔB η χA χB : ℝ}
    (hnProd : 0 < nProd) (hnA : 0 ≤ nA) (hnB : 0 ≤ nB) (hnΔA : 0 ≤ nΔA) (hnΔB : 0 ≤ nΔB)
    (hdiff : nDiff ≤ nA * nΔB + nΔA * nB + nΔA * nΔB)
    (hA : nΔA ≤ η * χA * nA) (hB : nΔB ≤ η * χB * nB) :
    nDiff / nProd ≤ (nA * nB / nProd) * (η * (χA + χB + η * χA * χB)) := by
  have h1 : nA * nΔB ≤ nA * (η * χB * nB) := mul_le_mul_of_nonneg_left hB hnA
  have h2 : nΔA * nB ≤ (η * χA * nA) * nB := mul_le_mul_of_nonneg_right hA hnB
  have h3 : nΔA * nΔB ≤ (η * χA * nA) * (η * χB * nB) :=
    mul_le_mul hA hB hnΔB (hnΔA.trans hA)
  have hsum : nDiff ≤ (nA * nB) * (η * (χA + χB + η * χA * χB)) := by
    calc nDiff ≤ nA * nΔB + nΔA * nB + nΔA * nΔB := hdiff
      _ ≤ nA * (η * χB * nB) + (η * χA * nA) * nB + (η * χA * nA) * (η * χB * nB) := by linarith
      _ = (nA * nB) * (η * (χA + χB + η * χA * χB)) := by ring
  calc nDiff / nProd
      ≤ (nA * nB) * (η * (χA + χB + η * χA * χB)) / nProd :=
        div_le_div_of_nonneg_right hsum hnProd.le
    _ = (nA * nB / nProd) * (η * (χA + χB + η * χA * χB)) := by ring

/-- **Absolute submultiplicative product perturbation bound**: in any `NormedRing R`,
`‖(A + ΔA) * (B + ΔB) - A * B‖ ≤ ‖A‖ * ‖ΔB‖ + ‖ΔA‖ * ‖B‖ + ‖ΔA‖ * ‖ΔB‖`. -/
theorem submultiplicative_mul_perturbation_le {R : Type*} [NormedRing R] (A ΔA B ΔB : R) :
    ‖(A + ΔA) * (B + ΔB) - A * B‖ ≤ ‖A‖ * ‖ΔB‖ + ‖ΔA‖ * ‖B‖ + ‖ΔA‖ * ‖ΔB‖ := by
  have hexp : (A + ΔA) * (B + ΔB) - A * B = A * ΔB + ΔA * B + ΔA * ΔB := by
    rw [add_mul, mul_add, mul_add]
    abel
  rw [hexp]
  calc ‖A * ΔB + ΔA * B + ΔA * ΔB‖
      ≤ ‖A * ΔB + ΔA * B‖ + ‖ΔA * ΔB‖ := norm_add_le _ _
    _ ≤ ‖A * ΔB‖ + ‖ΔA * B‖ + ‖ΔA * ΔB‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖A‖ * ‖ΔB‖ + ‖ΔA‖ * ‖B‖ + ‖ΔA‖ * ‖ΔB‖ :=
        add_le_add (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) (norm_mul_le _ _)

/-- **Relative submultiplicative product perturbation bound**: in any `NormedRing R`, if
`A * B ≠ 0`, `‖ΔA‖ ≤ η * χA * ‖A‖`, and `‖ΔB‖ ≤ η * χB * ‖B‖`, then
`‖(A + ΔA) * (B + ΔB) - A * B‖ / ‖A * B‖ ≤ (‖A‖ * ‖B‖ / ‖A * B‖) * (η * (χA + χB + η * χA * χB))`.
-/
theorem rel_mul_perturbation_le {R : Type*} [NormedRing R] {A ΔA B ΔB : R} {η χA χB : ℝ}
    (hAB : A * B ≠ 0) (hA : ‖ΔA‖ ≤ η * χA * ‖A‖) (hB : ‖ΔB‖ ≤ η * χB * ‖B‖) :
    ‖(A + ΔA) * (B + ΔB) - A * B‖ / ‖A * B‖ ≤
      (‖A‖ * ‖B‖ / ‖A * B‖) * (η * (χA + χB + η * χA * χB)) :=
  norm_div_le_of_mul_perturbation (norm_pos_iff.mpr hAB) (norm_nonneg A) (norm_nonneg B)
    (norm_nonneg ΔA) (norm_nonneg ΔB) (submultiplicative_mul_perturbation_le A ΔA B ΔB) hA hB

end SubmultiplicativePerturbation

/-! ### Large-offset cancellation witness -/

section Witnesses

/-- Non-vacuity witness for large-offset cancellation: `(10^8 + 1) - 10^8` has strictly positive
cancellation ratio `1 / (2 * 10^8 + 1) ≤ 1 / (2 * 10^8)`. -/
theorem cancellationRatio_large_offset_witness :
    0 < cancellationRatio (10 ^ 8 + 1) (10 ^ 8) ∧
      cancellationRatio (10 ^ 8 + 1) (10 ^ 8) = 1 / (2 * 10 ^ 8 + 1) ∧
      cancellationRatio (10 ^ 8 + 1) (10 ^ 8) ≤ 1 / (2 * 10 ^ 8) := by
  have heq := cancellationRatio_add_left_of_nonneg (M := (10 ^ 8 : ℝ)) (δ := 1)
    (by norm_num) (by norm_num)
  have hle := cancellationRatio_add_left_le (M := (10 ^ 8 : ℝ)) (δ := 1)
    (by norm_num) (by norm_num)
  refine ⟨?_, heq, hle⟩
  rw [heq]
  norm_num

end Witnesses

end NumericalAnalysis

namespace Matrix

/-! ### Rectangular matrix product perturbation bounds -/

private lemma mul_perturbation_eq {l m n 𝕜 : Type*} [Fintype m] [Ring 𝕜]
    (A ΔA : Matrix l m 𝕜) (B ΔB : Matrix m n 𝕜) :
    (A + ΔA) * (B + ΔB) - A * B = A * ΔB + ΔA * B + ΔA * ΔB := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  abel

section L2OpNormPerturbation

open scoped Matrix.Norms.L2Operator

variable {l m n 𝕜 : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

/-- **Rectangular `ℓ₂` operator-norm product perturbation bound**: for conformable matrices
`A, ΔA : Matrix l m 𝕜` and `B, ΔB : Matrix m n 𝕜` equipped with `Matrix.Norms.L2Operator`,
`‖(A + ΔA) * (B + ΔB) - A * B‖ ≤ ‖A‖ * ‖ΔB‖ + ‖ΔA‖ * ‖B‖ + ‖ΔA‖ * ‖ΔB‖`. -/
theorem l2_opNorm_mul_perturbation_le (A ΔA : Matrix l m 𝕜) (B ΔB : Matrix m n 𝕜) :
    ‖(A + ΔA) * (B + ΔB) - A * B‖ ≤ ‖A‖ * ‖ΔB‖ + ‖ΔA‖ * ‖B‖ + ‖ΔA‖ * ‖ΔB‖ := by
  rw [mul_perturbation_eq]
  calc ‖A * ΔB + ΔA * B + ΔA * ΔB‖
      ≤ ‖A * ΔB + ΔA * B‖ + ‖ΔA * ΔB‖ := norm_add_le _ _
    _ ≤ ‖A * ΔB‖ + ‖ΔA * B‖ + ‖ΔA * ΔB‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖A‖ * ‖ΔB‖ + ‖ΔA‖ * ‖B‖ + ‖ΔA‖ * ‖ΔB‖ :=
        add_le_add (add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _)) (l2_opNorm_mul _ _)

/-- **Relative rectangular `ℓ₂` operator-norm product perturbation bound**: for conformable
matrices `A, ΔA : Matrix l m 𝕜` and `B, ΔB : Matrix m n 𝕜` with `A * B ≠ 0`,
`‖ΔA‖ ≤ η * χA * ‖A‖`, and `‖ΔB‖ ≤ η * χB * ‖B‖` under `Matrix.Norms.L2Operator`,
`‖(A + ΔA) * (B + ΔB) - A * B‖ / ‖A * B‖ ≤ (‖A‖ * ‖B‖ / ‖A * B‖) * (η * (χA + χB + η * χA * χB))`.
-/
theorem l2_opNorm_rel_mul_perturbation_le {A ΔA : Matrix l m 𝕜} {B ΔB : Matrix m n 𝕜}
    {η χA χB : ℝ} (hAB : A * B ≠ 0) (hA : ‖ΔA‖ ≤ η * χA * ‖A‖) (hB : ‖ΔB‖ ≤ η * χB * ‖B‖) :
    ‖(A + ΔA) * (B + ΔB) - A * B‖ / ‖A * B‖ ≤
      (‖A‖ * ‖B‖ / ‖A * B‖) * (η * (χA + χB + η * χA * χB)) :=
  NumericalAnalysis.norm_div_le_of_mul_perturbation (norm_pos_iff.mpr hAB) (norm_nonneg A)
    (norm_nonneg B) (norm_nonneg ΔA) (norm_nonneg ΔB)
    (l2_opNorm_mul_perturbation_le A ΔA B ΔB) hA hB

end L2OpNormPerturbation

section FrobeniusPerturbation

open scoped Matrix.Norms.Frobenius

variable {l m n 𝕜 : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n]

/-- **Rectangular Frobenius-norm product perturbation bound**: for conformable matrices
`A, ΔA : Matrix l m 𝕜` and `B, ΔB : Matrix m n 𝕜` equipped with `Matrix.Norms.Frobenius`,
`‖(A + ΔA) * (B + ΔB) - A * B‖ ≤ ‖A‖ * ‖ΔB‖ + ‖ΔA‖ * ‖B‖ + ‖ΔA‖ * ‖ΔB‖`. -/
theorem frobenius_mul_perturbation_le (A ΔA : Matrix l m 𝕜) (B ΔB : Matrix m n 𝕜) :
    ‖(A + ΔA) * (B + ΔB) - A * B‖ ≤ ‖A‖ * ‖ΔB‖ + ‖ΔA‖ * ‖B‖ + ‖ΔA‖ * ‖ΔB‖ := by
  rw [mul_perturbation_eq]
  calc ‖A * ΔB + ΔA * B + ΔA * ΔB‖
      ≤ ‖A * ΔB + ΔA * B‖ + ‖ΔA * ΔB‖ := norm_add_le _ _
    _ ≤ ‖A * ΔB‖ + ‖ΔA * B‖ + ‖ΔA * ΔB‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖A‖ * ‖ΔB‖ + ‖ΔA‖ * ‖B‖ + ‖ΔA‖ * ‖ΔB‖ :=
        add_le_add (add_le_add (frobenius_norm_mul _ _) (frobenius_norm_mul _ _))
          (frobenius_norm_mul _ _)

/-- **Relative rectangular Frobenius-norm product perturbation bound**: for conformable
matrices `A, ΔA : Matrix l m 𝕜` and `B, ΔB : Matrix m n 𝕜` with `A * B ≠ 0`,
`‖ΔA‖ ≤ η * χA * ‖A‖`, and `‖ΔB‖ ≤ η * χB * ‖B‖` under `Matrix.Norms.Frobenius`,
`‖(A + ΔA) * (B + ΔB) - A * B‖ / ‖A * B‖ ≤ (‖A‖ * ‖B‖ / ‖A * B‖) * (η * (χA + χB + η * χA * χB))`.
-/
theorem frobenius_rel_mul_perturbation_le {A ΔA : Matrix l m 𝕜} {B ΔB : Matrix m n 𝕜}
    {η χA χB : ℝ} (hAB : A * B ≠ 0) (hA : ‖ΔA‖ ≤ η * χA * ‖A‖) (hB : ‖ΔB‖ ≤ η * χB * ‖B‖) :
    ‖(A + ΔA) * (B + ΔB) - A * B‖ / ‖A * B‖ ≤
      (‖A‖ * ‖B‖ / ‖A * B‖) * (η * (χA + χB + η * χA * χB)) :=
  NumericalAnalysis.norm_div_le_of_mul_perturbation (norm_pos_iff.mpr hAB) (norm_nonneg A)
    (norm_nonneg B) (norm_nonneg ΔA) (norm_nonneg ΔB)
    (frobenius_mul_perturbation_le A ΔA B ΔB) hA hB

end FrobeniusPerturbation

section Witnesses

open scoped Matrix.Norms.Frobenius

/-- Non-vacuity witness for rectangular Frobenius-norm product perturbation on `Fin 2 × Fin 3` and
`Fin 3 × Fin 2` real matrices with nontrivial perturbations attaining equality in the input bounds.
-/
theorem frobenius_rel_mul_perturbation_witness :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 0]]
    let B : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    let ΔA : Matrix (Fin 2) (Fin 3) ℝ := (1 / 10 : ℝ) • A
    let ΔB : Matrix (Fin 3) (Fin 2) ℝ := (1 / 10 : ℝ) • B
    A * B ≠ 0 ∧
      ‖ΔA‖ = (1 / 10 : ℝ) * 1 * ‖A‖ ∧
      ‖ΔB‖ = (1 / 10 : ℝ) * 1 * ‖B‖ ∧
      0 < ‖(A + ΔA) * (B + ΔB) - A * B‖ / ‖A * B‖ ∧
      ‖(A + ΔA) * (B + ΔB) - A * B‖ / ‖A * B‖ ≤
        (‖A‖ * ‖B‖ / ‖A * B‖) * ((1 / 10 : ℝ) * (1 + 1 + (1 / 10 : ℝ) * 1 * 1)) := by
  intro A B ΔA ΔB
  have hAB_eq : A * B = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_three]
  have hAB_ne : A * B ≠ 0 := by
    rw [hAB_eq]
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp at h00
  have hΔA : ‖ΔA‖ = (1 / 10 : ℝ) * 1 * ‖A‖ := by simp [ΔA, norm_smul]
  have hΔB : ‖ΔB‖ = (1 / 10 : ℝ) * 1 * ‖B‖ := by simp [ΔB, norm_smul]
  have hdiff_ne : (A + ΔA) * (B + ΔB) - A * B ≠ 0 := by
    have hsum : (A + ΔA) * (B + ΔB) - A * B = (21 / 100 : ℝ) • (A * B) := by
      have hΔA' : ΔA = (1 / 10 : ℝ) • A := rfl
      have hΔB' : ΔB = (1 / 10 : ℝ) • B := rfl
      rw [mul_perturbation_eq, hΔA', hΔB', Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      ext i j
      simp [Matrix.add_apply]
      ring
    rw [hsum, hAB_eq]
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp at h00
  exact ⟨hAB_ne, hΔA, hΔB,
    div_pos (norm_pos_iff.mpr hdiff_ne) (norm_pos_iff.mpr hAB_ne),
    frobenius_rel_mul_perturbation_le hAB_ne hΔA.le hΔB.le⟩

end Witnesses

end Matrix
